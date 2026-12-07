# Main results of the core library

This page states the main theorems of the core library, by topic. The core library is the set of
modules imported by `LeanDLRA.lean`. The second library of the repository, the catalogue of paper
files (`LeanDLRACatalogue.lean`), is not covered: a result is listed here only if it is stated in
the definitions of the core. Where the core has no result on a topic, the page says so. The two
libraries are described in [STRUCTURE.md](STRUCTURE.md).

If you are new to the library, read [GETTING_STARTED.md](GETTING_STARTED.md) first. All
definitions of the core are listed in [DEFINITIONS.md](DEFINITIONS.md); how they relate to each
other is the subject of [CONCEPTS.md](CONCEPTS.md).

**How to read an entry.** Each entry gives the full Lean name, a link to the file and the lines,
the statement, one paragraph in words, and the source. The statements are copied from the source
files and were compared with them at commit 7fef8ff (2026-12-07). A theorem is quoted from its
keyword to the `:=` that starts its proof; a definition or structure is quoted completely.
Arguments that a file declares once for a whole section (with the keyword `variable`), for example
the field `F`, the constants `L B ε` or the index types `m n` of matrices, are not repeated in the
quoted block. All names live in the namespace `LeanDLRA`, which is omitted.

**Sources.** A paper is cited by its key in square brackets where the source file uses a key, and
otherwise in the form the docstring of the declaration uses (authors and arXiv number). The keys
are resolved in the last section. A result without a source line has no paper cited in its
docstring.

## Contents

1. [Terms and notation](#1-terms-and-notation)
2. [Low-rank linear algebra](#2-low-rank-linear-algebra)
3. [The DLRA problem and its bundles](#3-the-dlra-problem-and-its-bundles)
4. [Steps, runs and the global error](#4-steps-runs-and-the-global-error)
5. [The BUG integrator](#5-the-bug-integrator)
6. [Projector splitting and variants of the BUG integrator](#6-projector-splitting-and-variants-of-the-bug-integrator)
7. [Stiff problems and the primal–dual error representation](#7-stiff-problems-and-the-primaldual-error-representation)
8. [Tensors](#8-tensors)
9. [Kinetic equations: vocabulary](#9-kinetic-equations-vocabulary)
10. [Training, filtering, control](#10-training-filtering-control)
11. [Results of single papers in the core](#11-results-of-single-papers-in-the-core)
12. [Citation keys](#12-citation-keys)

## 1. Terms and notation

The page uses the following terms, each with one meaning.

* **State space.** A real inner product space `E`. Abstract results are stated on `E`. For
  matrices `E` is `Matrix m n ℝ` with the Frobenius inner product and the Frobenius norm; these
  are scoped instances that a file activates with `open scoped LeanDLRA.Frobenius`. In a matrix
  statement `‖A‖` is therefore the Frobenius norm. The spectral norm is written `specNorm A`.
* **Field.** The right-hand side `F : ℝ → E → E` of the differential equation `Y' = F(t, Y)`; the
  time is the first argument.
* **Solution.** `ODESolution F y a b` says that `y` solves `y' = F(t, y)` on the interval
  `[a, b]`: `y` is continuous on `[a, b]` and has the right derivative `F t (y t)` at every `t`
  in `[a, b)`.
* **Exact solution** `A`: a solution of the full equation, the object that is approximated.
  **Numerical values** `Y 0, Y 1, …`: the values an integrator produces. **Start value** `Y₀`.
  **Initial error** `δ`: a bound for `‖Y₀ - A t₀‖`.
* **Step size** `h`, with an upper bound `H` where a constant depends on it, and a **horizon**
  `T` with `N * h ≤ T` for `N` steps.
* **Lipschitz constant** `L` and **bound** `B` of the field: `‖F t x - F t y‖ ≤ L * ‖x - y‖` and
  `‖F t x‖ ≤ B`.
* **Tube.** The set of all pairs `(t, x)` with `t` in `[a, b]` and `‖x - A t‖ ≤ ρ`, written
  `tubeSet A a b ρ`; `ρ` is the **tube radius**. (In the single entry on curvature in section 2
  the letter `ρ` is a lower bound for singular values instead; the entry says so.)
* **Orthogonal projector.** A continuous linear map `P` on `E` that is idempotent and symmetric
  (`IsOrthProj P`).
* **Normal component.** For a matrix `Y = U S Vᵀ` with orthonormal columns of `U` and `V`, the
  part `(I - U Uᵀ) F(t, Y) (I - V Vᵀ)` of the field, which is orthogonal to the column space and
  to the row space of `Y`. In projector form it is `(1 - P) ((1 - Q) (F t Y))`. Its bound is `ε`.
* **Truncation tolerance** `ϑ`: a bound for the change of a value by a rank truncation.
* **Step, grid, run.** A step of a method leads from a value `Y₀` at time `t₀` to a value `Y₁`
  at time `t₁`. A grid is a nondecreasing sequence of times. A run is a sequence of values in
  which each value is obtained from the previous one by a step between consecutive grid times.
* **Local error** of a step: the distance between its result and the exact solution of the full
  equation that starts at the start value of the step. **Global error**: `‖Y n - A (τ n)‖`.
* **Robust.** An error bound is called robust if its constants do not depend on the singular
  values of the numerical values or of the exact solution. Section 2 shows why this matters: the
  tangent projector of the fixed-rank matrices has a Lipschitz constant proportional to the
  inverse of the smallest singular value.

## 2. Low-rank linear algebra

### 2.1 Singular value decomposition

`SVD.exists_svd` in [`LeanDLRA/Classical/SVD.lean`, lines 292–295](../LeanDLRA/Classical/SVD.lean#L292-L295):

```lean
theorem exists_svd (A : Matrix m n ℝ) {r : ℕ} (hr : A.rank = r) :
    ∃ (U : Matrix m (Fin r) ℝ) (V : Matrix n (Fin r) ℝ) (σ : Fin r → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ Antitone σ ∧ (∀ i, 0 < σ i) ∧
      (∀ i, σ i = (toEuclideanLin A).singularValues i) ∧ A = U * diagonal σ * Vᵀ
```

A real matrix `A` of rank `r` is a product `U * diagonal σ * Vᵀ` in which `U` and `V` have `r`
orthonormal columns each and `σ` is a nonincreasing family of positive numbers. The numbers `σ i`
are the first `r` singular values of the linear map of `A` in the sense of Mathlib
(`(Matrix.toEuclideanLin A).singularValues i`). There are no constants. The hypothesis `hr` only
names the rank.

### 2.2 Best approximation of rank at most r (Eckart–Young–Mirsky)

`EckartYoung.truncation` in [`LeanDLRA/LinearAlgebra/SVD/Defs.lean`, lines 99–100](../LeanDLRA/LinearAlgebra/SVD/Defs.lean#L99-L100):

```lean
noncomputable def truncation (A : Matrix m n ℝ) (r : ℕ) : Matrix m n ℝ :=
  A * topRightSingularVectors A r * (topRightSingularVectors A r)ᵀ
```

`EckartYoung.rank_truncation_le` in [`LeanDLRA/Classical/EckartYoung.lean`, line 302](../LeanDLRA/Classical/EckartYoung.lean#L302):

```lean
theorem rank_truncation_le (A : Matrix m n ℝ) (r : ℕ) : (truncation A r).rank ≤ r
```

`EckartYoung.sum_sq_singularValues_le_sq_norm_sub` in [`LeanDLRA/Classical/EckartYoung.lean`, lines 390–391](../LeanDLRA/Classical/EckartYoung.lean#L390-L391):

```lean
theorem sum_sq_singularValues_le_sq_norm_sub (A B : Matrix m n ℝ) {r : ℕ} (hB : B.rank ≤ r) :
    ∑ i ∈ Ico r (Fintype.card n), (toEuclideanLin A).singularValues i ^ 2 ≤ ‖A - B‖ ^ 2
```

`EckartYoung.sq_norm_sub_truncation` in [`LeanDLRA/Classical/EckartYoung.lean`, lines 426–428](../LeanDLRA/Classical/EckartYoung.lean#L426-L428):

```lean
theorem sq_norm_sub_truncation (A : Matrix m n ℝ) (r : ℕ) :
    ‖A - truncation A r‖ ^ 2 =
      ∑ i ∈ Ico r (Fintype.card n), (toEuclideanLin A).singularValues i ^ 2
```

`EckartYoung.infDist_setOf_rank_le` in [`LeanDLRA/Classical/EckartYoung.lean`, lines 459–461](../LeanDLRA/Classical/EckartYoung.lean#L459-L461):

```lean
theorem infDist_setOf_rank_le (A : Matrix m n ℝ) (r : ℕ) :
    Metric.infDist A {B : Matrix m n ℝ | B.rank ≤ r} =
      √(∑ i ∈ Ico r (Fintype.card n), (toEuclideanLin A).singularValues i ^ 2)
```

The truncation of `A` to rank `r` is the product of `A` with the orthogonal projector onto the
span of its first `r` right singular vectors. It has rank at most `r`. Every matrix `B` of rank
at most `r` satisfies `‖A - B‖² ≥ ∑ σ_i(A)²`, the sum taken over the indices `i` from `r` to the
number of columns minus one, and the truncation attains this value. Hence the distance in the
Frobenius norm from `A` to the set of matrices of rank at most `r` is the square root of that
sum. The singular values are those of Mathlib, indexed from zero in nonincreasing order. There
are no hypotheses besides the rank bound on `B`.

Source: the docstrings name Schmidt (1907), Eckart and Young (1936) and Mirsky (1960).

### 2.3 The tangent projector of the fixed-rank matrices

`tangentProj` in [`LeanDLRA/FixedRank/Defs.lean`, lines 81–83](../LeanDLRA/FixedRank/Defs.lean#L81-L83):

```lean
noncomputable def tangentProj (U : Matrix m k ℝ) (V : Matrix n k' ℝ) :
    Matrix m n ℝ →L[ℝ] Matrix m n ℝ :=
  tangent (leftProj U) (rightProj V)
```

`isOrthProj_tangentProj` in [`LeanDLRA/Matrix/Projectors.lean`, lines 195–197](../LeanDLRA/Matrix/Projectors.lean#L195-L197):

```lean
theorem isOrthProj_tangentProj [DecidableEq k] [DecidableEq k'] {U : Matrix m k ℝ}
    {V : Matrix n k' ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    IsOrthProj (tangentProj U V : Matrix m n ℝ →L[ℝ] Matrix m n ℝ)
```

For matrices `U` and `V`, `tangentProj U V` is the map `Z ↦ U Uᵀ Z + Z V Vᵀ - U Uᵀ Z V Vᵀ`
(`tangentProj_apply`). It is built from the left projector `leftProj U`, the right projector
`rightProj V` and the combination `tangent L R = L + R - L * R`. If `U` and `V` have orthonormal
columns (`hU`, `hV`), it is an orthogonal projector. For `Y = U S Vᵀ` with invertible `S` its
range is the tangent space at `Y` of the manifold of matrices of the rank of `Y`; the theorem
quoted here states only the projector property.

Source: [KochLubich2007, Lemma 4.1].

`tangentProjAt` in [`LeanDLRA/FixedRank/TangentSpace/Defs.lean`, lines 51–52](../LeanDLRA/FixedRank/TangentSpace/Defs.lean#L51-L52):

```lean
noncomputable def tangentProjAt (Y : Matrix m n ℝ) : Matrix m n ℝ →L[ℝ] Matrix m n ℝ :=
  tangent (Frobenius.leftMulCLM Y.rangeProj) (Frobenius.rightMulCLM Yᵀ.rangeProj)
```

`tangentSpaceAt` in [`LeanDLRA/FixedRank/TangentSpace/Defs.lean`, lines 58–66](../LeanDLRA/FixedRank/TangentSpace/Defs.lean#L58-L66):

```lean
def tangentSpaceAt (Y : Matrix m n ℝ) : Submodule ℝ (Matrix m n ℝ) where
  carrier := {Z | ∃ (A : Matrix m m ℝ) (B : Matrix n n ℝ), Z = A * Y + Y * B}
  add_mem' := by
    rintro _ _ ⟨A, B, rfl⟩ ⟨A', B', rfl⟩
    exact ⟨A + A', B + B', by simp only [Matrix.add_mul, Matrix.mul_add]; abel⟩
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c _ ⟨A, B, rfl⟩
    exact ⟨c • A, c • B, by simp [Matrix.smul_mul, Matrix.mul_smul, smul_add]⟩
```

`tangentProjAt_eq_starProjection` in [`LeanDLRA/FixedRank/TangentSpace.lean`, lines 122–123](../LeanDLRA/FixedRank/TangentSpace.lean#L122-L123):

```lean
theorem tangentProjAt_eq_starProjection (Y : Matrix m n ℝ) :
    tangentProjAt Y = (tangentSpaceAt Y).starProjection
```

`tangentProjAt_eq_tangentProj` in [`LeanDLRA/FixedRank/TangentSpace.lean`, lines 134–136](../LeanDLRA/FixedRank/TangentSpace.lean#L134-L136):

```lean
theorem tangentProjAt_eq_tangentProj [DecidableEq k] {U : Matrix m k ℝ} {S : Matrix k k ℝ}
    {V : Matrix n k ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hS : IsUnit S.det) :
    tangentProjAt (U * S * Vᵀ) = tangentProj U V
```

`tangentProjAt Y` and `tangentSpaceAt Y` depend on the matrix `Y` alone: no factorization is
chosen and no rank is assumed. With the orthogonal projector `P = Y.rangeProj` onto the column
space of `Y` and the orthogonal projector `Q = Yᵀ.rangeProj` onto its row space,
`tangentProjAt Y` is the map `Z ↦ P Z + Z Q - P Z Q` (`tangentProjAt_apply`). `tangentSpaceAt Y`
is the subspace of the matrices `A Y + Y B` with square matrices `A`, `B`
(`mem_tangentSpaceAt`). For every matrix `Y` the first is the orthogonal projection onto the
second. At `Y = U S Vᵀ`, where `U` and `V` have orthonormal columns (`hU`, `hV`) and `S` is
invertible (`hS`), it is `tangentProj U V`. The normal projector `1 - tangentProjAt Y` is
`Z ↦ (1 - P) Z (1 - Q)` (`one_sub_tangentProjAt_apply`). The core has no manifold structure on
the set of matrices of a given rank (section 2.5 has the set `fixedRankSet`); that
`tangentSpaceAt Y` is the tangent space of this manifold at `Y` is the statement of the cited
paper and not a theorem of the core.

Source: [KochLubich2007, §2.1 and Lemma 4.1], as cited in the module docstring of
`LeanDLRA/FixedRank/TangentSpace/Defs.lean`.

### 2.4 Curvature: the tangent projector depends on the point with constant 1/ρ

`Curvature.koch_lubich_tangent_frob` in [`LeanDLRA/Matrix/Curvature.lean`, lines 1212–1217](../LeanDLRA/Matrix/Curvature.lean#L1212-L1217):

```lean
theorem koch_lubich_tangent_frob {U U' : Matrix m k ℝ} {V V' : Matrix n k ℝ}
    {S S' : Matrix k k ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hU' : U'ᵀ * U' = 1) (hV' : V'ᵀ * V' = 1)
    (hS : ∀ v : EuclideanSpace ℝ k, ρ * ‖v‖ ≤ ‖Matrix.toEuclideanLin S v‖) (B : Matrix m n ℝ) :
    ‖tangentProjMat (U' * U'ᵀ) (V' * V'ᵀ) B - tangentProjMat (U * Uᵀ) (V * Vᵀ) B‖ ≤
      2 * ρ⁻¹ * ‖U' * S' * V'ᵀ - U * S * Vᵀ‖ * ‖B‖
```

In this entry `ρ` is not a tube radius: it is a positive lower bound for the singular values of
the factor `S` (hypothesis `hS`: `ρ * ‖v‖ ≤ ‖S v‖` for all vectors `v`). Let `Y = U S Vᵀ` and
`Y' = U' S' Vᵀ'` with orthonormal columns of `U`, `V`, `U'`, `V'`; nothing is assumed about
`S'`. Then the tangent projectors at the two points, applied to any matrix `B`, differ by at most
`2 ρ⁻¹ ‖Y' - Y‖ ‖B‖` in the Frobenius norm. `tangentProjMat` is the tangent projector written
with the two projection matrices; it agrees with `tangentProj`
(`Curvature.tangentProjMat_eq_tangentProj`). The constant is `2 / ρ`; it becomes large when `Y`
has a small singular value. Error bounds that use this estimate inherit the factor, and the
bounds of sections 5 to 8 are called robust because they avoid it.

Source: Koch and Lubich 2007, Lemma 4.2 [KochLubich2007], in the form with Frobenius norms of
Bachmayr, Eisenmann, Kieri and Uschmajew, arXiv 2002.12197, Lemma A.2, as cited in the docstring.

**At a matrix, without a factorization.** The file
[`FixedRank/TangentSpace/Curvature.lean`](../LeanDLRA/FixedRank/TangentSpace/Curvature.lean) states the same estimates for `tangentProjAt`. The lower bound `ρ` is now one for the `r`-th
singular value `σ_{r-1}(X)` of a matrix `X` of rank `r` (singular values `σ₀ ≥ σ₁ ≥ ⋯`,
indexed from zero as in Mathlib):

`norm_tangentProj_sub_tangentProjAt_le` in [`LeanDLRA/FixedRank/TangentSpace/Curvature.lean`, lines 59–63](../LeanDLRA/FixedRank/TangentSpace/Curvature.lean#L59-L63):

```lean
theorem norm_tangentProj_sub_tangentProjAt_le {r : ℕ} {X : Matrix m n ℝ} (hX : X.rank = r)
    {ρ : ℝ} (hρ : 0 < ρ) (hσ : ρ ≤ (toEuclideanLin X).singularValues (r - 1))
    {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (S : Matrix (Fin r) (Fin r) ℝ) (B : Matrix m n ℝ) :
    ‖tangentProj U V B - tangentProjAt X B‖ ≤ 2 * ρ⁻¹ * ‖U * S * Vᵀ - X‖ * ‖B‖
```

`norm_tangentProjAt_sub_le` in [`LeanDLRA/FixedRank/TangentSpace/Curvature.lean`, lines 74–77](../LeanDLRA/FixedRank/TangentSpace/Curvature.lean#L74-L77):

```lean
theorem norm_tangentProjAt_sub_le {r : ℕ} {X Y : Matrix m n ℝ} (hX : X.rank = r)
    (hY : Y.rank = r) {ρ : ℝ} (hρ : 0 < ρ) (hσ : ρ ≤ (toEuclideanLin X).singularValues (r - 1))
    (B : Matrix m n ℝ) :
    ‖tangentProjAt Y B - tangentProjAt X B‖ ≤ 2 * ρ⁻¹ * ‖Y - X‖ * ‖B‖
```

The first theorem compares the projector of orthonormal factors `U`, `V` with the projector at
the matrix `X`; the core `S` may be any matrix, invertible or not. The second is the Lipschitz
bound of `Y ↦ tangentProjAt Y` between matrices of rank `r`. In both, the lower bound is needed
at one of the two points only, and there is no smallness condition on `‖Y - X‖`.

`mem_tangentSpaceAt_of_hasDerivWithinAt` in [`LeanDLRA/FixedRank/TangentSpace/Curvature.lean`, lines 139–143](../LeanDLRA/FixedRank/TangentSpace/Curvature.lean#L139-L143):

```lean
theorem mem_tangentSpaceAt_of_hasDerivWithinAt {r : ℕ} {X : ℝ → Matrix m n ℝ}
    {X' : Matrix m n ℝ} {s : Set ℝ} {t ρ : ℝ} (hX : HasDerivWithinAt X X' s t) (ht : t ∈ s)
    (hs : (𝓝[s \ {t}] t).NeBot) (hρ : 0 < ρ) (hrank : ∀ u ∈ s, (X u).rank = r)
    (hσ : ∀ u ∈ s, ρ ≤ (toEuclideanLin (X u)).singularValues (r - 1)) :
    X' ∈ tangentSpaceAt (X t)
```

`tangentProjAt_sub_eq_zero_of_forall_norm_sub_le` in [`LeanDLRA/FixedRank/TangentSpace/Curvature.lean`, lines 166–168](../LeanDLRA/FixedRank/TangentSpace/Curvature.lean#L166-L168):

```lean
theorem tangentProjAt_sub_eq_zero_of_forall_norm_sub_le {r : ℕ} {A X : Matrix m n ℝ}
    (hX : X.rank ≤ r) (hbest : ∀ Z : Matrix m n ℝ, Z.rank ≤ r → ‖A - X‖ ≤ ‖A - Z‖) :
    tangentProjAt X (A - X) = 0
```

`tangentProjAt_truncation_sub_eq_zero` in [`LeanDLRA/FixedRank/TangentSpace/Curvature.lean`, lines 204–205](../LeanDLRA/FixedRank/TangentSpace/Curvature.lean#L204-L205):

```lean
theorem tangentProjAt_truncation_sub_eq_zero (A : Matrix m n ℝ) (r : ℕ) :
    tangentProjAt (EckartYoung.truncation A r) (A - EckartYoung.truncation A r) = 0
```

The derivative of a curve of matrices of rank `r` with `σ_{r-1} ≥ ρ > 0` lies in the tangent
space at the curve (`s` is a set of times such as `Set.Ici t`, so the derivative may be a right
derivative). A best approximation `X` of `A` among the matrices of rank at most `r`
(`hbest`) satisfies the first-order condition `P(X) (A - X) = 0`, and so does the truncated
singular value decomposition. The proof of the second uses the curve `(1 + ε M) X (1 + ε N)`,
whose velocity at `ε = 0` is the tangent vector `M X + X N`; no factorization of `X` is chosen.
The module docstring also has `norm_one_sub_tangentProjAt_apply_sub_le`,
`‖(1 - P(Y)) (Y - X)‖ ≤ ρ⁻¹ ‖Y - X‖²`, which is not quoted here.

Source: the module docstring cites [KochLubich2007, §2 and Lemma 4.2].

`tailNorm_add_tangent_le` in [`LeanDLRA/FixedRank/TangentStepTruncation.lean`, lines 119–123](../LeanDLRA/FixedRank/TangentStepTruncation.lean#L119-L123):

```lean
theorem tailNorm_add_tangent_le {r : ℕ} {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ}
    {S : Matrix (Fin r) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ρ ≤ (toEuclideanLin S).singularValues (r - 1)) {Z : Matrix m n ℝ}
    (hZ : (1 - U * Uᵀ) * Z * (1 - V * Vᵀ) = 0) (hZρ : ‖Z‖ ≤ ρ / 2) :
    WeylSingular.tailNorm (U * S * Vᵀ + Z) r ≤ ‖Z‖ ^ 2 / ρ
```

An explicit step along a tangent direction leaves the matrices of rank at most `r`, but only to
second order. Let `X = U S Vᵀ` with orthonormal `U`, `V` and `ρ ≤ σ_{r-1}(S)`, and let `Z` be a
tangent matrix at `X`, `(1 - U Uᵀ) Z (1 - V Vᵀ) = 0`, with `‖Z‖ ≤ ρ / 2`. Then the Frobenius norm
of the singular values of `X + Z` beyond the first `r`, which is the distance of `X + Z` to the
matrices of rank at most `r` (`WeylSingular.tailNorm_eq_infDist`), is at most `‖Z‖² / ρ`. The
constant contains the lower bound `ρ`; the bound concerns one tangent step of a given size.

Source: the module docstring cites arXiv 2111.14540, Sections 6 and 7 (retraction of a tangent
step by the truncated singular value decomposition).

**The constant 1.** The constant `2` of the two theorems above can be replaced by `1`. The file
[`FixedRank/TangentSpace/ProjectorLipschitz.lean`](../LeanDLRA/FixedRank/TangentSpace/ProjectorLipschitz.lean) proves the Lipschitz bound with
`1`, first for factors and then at a matrix:

`Curvature.norm_tangentProjMat_sub_le_inv_mul` in [`LeanDLRA/FixedRank/TangentSpace/ProjectorLipschitz.lean`, lines 411–416](../LeanDLRA/FixedRank/TangentSpace/ProjectorLipschitz.lean#L411-L416):

```lean
theorem norm_tangentProjMat_sub_le_inv_mul {U U' : Matrix m k ℝ} {V V' : Matrix n k ℝ}
    {S S' : Matrix k k ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hU' : U'ᵀ * U' = 1) (hV' : V'ᵀ * V' = 1)
    (hS : ∀ v : EuclideanSpace ℝ k, ρ * ‖v‖ ≤ ‖Matrix.toEuclideanLin S v‖) (B : Matrix m n ℝ) :
    ‖tangentProjMat (U' * U'ᵀ) (V' * V'ᵀ) B - tangentProjMat (U * Uᵀ) (V * Vᵀ) B‖ ≤
      ρ⁻¹ * ‖U' * S' * V'ᵀ - U * S * Vᵀ‖ * ‖B‖
```

`norm_tangentProjAt_sub_le_inv_mul` in [`LeanDLRA/FixedRank/TangentSpace/ProjectorLipschitz.lean`, lines 579–582](../LeanDLRA/FixedRank/TangentSpace/ProjectorLipschitz.lean#L579-L582):

```lean
theorem norm_tangentProjAt_sub_le_inv_mul {r : ℕ} {X Y : Matrix m n ℝ} (hX : X.rank = r)
    (hY : Y.rank = r) {ρ : ℝ} (hρ : 0 < ρ) (hσ : ρ ≤ (toEuclideanLin X).singularValues (r - 1))
    (B : Matrix m n ℝ) :
    ‖tangentProjAt Y B - tangentProjAt X B‖ ≤ ρ⁻¹ * ‖Y - X‖ * ‖B‖
```

The hypotheses are those of `Curvature.koch_lubich_tangent_frob`, and of `norm_tangentProjAt_sub_le`
in the second statement: `X` and `Y` have rank `r`, and the lower bound `ρ` is needed at `X`
only. There is no smallness condition on `‖Y - X‖`; all norms are Frobenius norms. The proof
splits `P(Y) B - P(X) B` into the orthogonal pieces `P(Y) (1 - P(X)) B` and
`-(1 - P(Y)) P(X) B`, and bounds each by `ρ⁻¹ ‖Y - X‖` times the norm of the vector it is applied
to. The two bounds on normal vectors are

`norm_tangentProjAt_apply_le_of_tangentProjAt_eq_zero` in [`LeanDLRA/FixedRank/TangentSpace/ProjectorLipschitz.lean`, lines 567–571](../LeanDLRA/FixedRank/TangentSpace/ProjectorLipschitz.lean#L567-L571):

```lean
theorem norm_tangentProjAt_apply_le_of_tangentProjAt_eq_zero {r : ℕ} {X Y : Matrix m n ℝ}
    (hX : X.rank = r) (hY : Y.rank = r) {ρ : ℝ} (hρ : 0 < ρ)
    (hσ : ρ ≤ (toEuclideanLin X).singularValues (r - 1)) {N : Matrix m n ℝ}
    (hN : tangentProjAt Y N = 0) :
    ‖tangentProjAt X N‖ ≤ ρ⁻¹ * ‖Y - X‖ * ‖N‖
```

`norm_tangentProj_apply_le_of_tangentProjAt_eq_zero` in [`LeanDLRA/FixedRank/TangentSpace/ProjectorLipschitz.lean`, lines 521–525](../LeanDLRA/FixedRank/TangentSpace/ProjectorLipschitz.lean#L521-L525):

```lean
theorem norm_tangentProj_apply_le_of_tangentProjAt_eq_zero {r : ℕ} {X : Matrix m n ℝ}
    (hX : X.rank = r) {ρ : ℝ} (hρ : 0 < ρ) (hσ : ρ ≤ (toEuclideanLin X).singularValues (r - 1))
    {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (S : Matrix (Fin r) (Fin r) ℝ) {N : Matrix m n ℝ} (hN : tangentProjAt X N = 0) :
    ‖tangentProj U V N‖ ≤ ρ⁻¹ * ‖U * S * Vᵀ - X‖ * ‖N‖
```

The first says that the tangent projector at `X` is small on a vector `N` that is normal at `Y`,
`P(Y) N = 0`; the second is the same with the roles of `X` and `Y` exchanged, for `Y = U S Vᵀ`
given by factors and `N` normal at `X`. The module docstring lists the factor forms
(`Curvature.norm_tangentProjMat_le_of_tangentProjMat_eq_zero` and its relatives) and the bound
`‖(1 - P(Y)) Z‖ ≤ ρ⁻¹ ‖Y - X‖ ‖Z‖` for `Z` tangent at `X`
(`norm_one_sub_tangentProj_apply_le_of_tangentProjAt_eq_self`).

The constant `1` cannot be lowered. An `example` in the file has `X = e₁ e₁ᵀ`
(`ρ = 1`), `Y = (9/25) v vᵀ`, `v = (3/5, 4/5)ᵀ`, and `N = w wᵀ`, `w = (-4/5, 3/5)ᵀ`, in which
`norm_tangentProjAt_apply_le_of_tangentProj_eq_zero` holds with equality, so that a bound
`‖P(X) N‖ ≤ c ρ⁻¹ ‖Y - X‖ ‖N‖` for all `X`, `Y`, `N` needs `c ≥ 1`. The module docstring
relates this to the literature: the global bound in Frobenius norms, without a smallness condition
and with the lower bound at one point only, is Lemma 4.1 of [WeiCaiChanLeung2016] with the
constant `2`, and the constant `1` equals the maximal curvature `1 / σ_r` of the manifold of
matrices of rank `r` [FepponLermusiaux2018, Theorem 24].

**Normal vectors with the spectral norm.** The file
[`FixedRank/TangentSpace/ProjectorSpectral.lean`](../LeanDLRA/FixedRank/TangentSpace/ProjectorSpectral.lean) bounds `‖P(X) N‖` by the spectral
norm `‖N‖₂ = specNorm N` of the normal vector `N` (`P(Y) N = 0`); `‖P(X) N‖` and `‖Y - X‖` stay
Frobenius norms:

`norm_tangentProjAt_apply_le_one_add_mul_specNorm_of_tangentProjAt_eq_zero` in [`LeanDLRA/FixedRank/TangentSpace/ProjectorSpectral.lean`, lines 355–360](../LeanDLRA/FixedRank/TangentSpace/ProjectorSpectral.lean#L355-L360):

```lean
theorem norm_tangentProjAt_apply_le_one_add_mul_specNorm_of_tangentProjAt_eq_zero {r : ℕ}
    {X Y : Matrix m n ℝ} (hX : X.rank = r) (hY : Y.rank = r) {ρ : ℝ} (hρ : 0 < ρ)
    (hσ : ρ ≤ (toEuclideanLin X).singularValues (r - 1)) {N : Matrix m n ℝ}
    (hN : tangentProjAt Y N = 0) :
    ‖tangentProjAt X N‖ ≤
      ρ⁻¹ * ‖Y - X‖ * (1 + ρ⁻¹ * ‖Y - X‖) * Curvature.specNorm N
```

`norm_tangentProjAt_apply_le_sqrt_two_mul_specNorm_of_tangentProjAt_eq_zero` in [`LeanDLRA/FixedRank/TangentSpace/ProjectorSpectral.lean`, lines 377–381](../LeanDLRA/FixedRank/TangentSpace/ProjectorSpectral.lean#L377-L381):

```lean
theorem norm_tangentProjAt_apply_le_sqrt_two_mul_specNorm_of_tangentProjAt_eq_zero {r : ℕ}
    {X Y : Matrix m n ℝ} (hX : X.rank = r) (hY : Y.rank = r) {ρ : ℝ} (hρ : 0 < ρ)
    (hσ : ρ ≤ (toEuclideanLin X).singularValues (r - 1)) {N : Matrix m n ℝ}
    (hN : tangentProjAt Y N = 0) :
    ‖tangentProjAt X N‖ ≤ Real.sqrt 2 * ρ⁻¹ * ‖Y - X‖ * Curvature.specNorm N
```

The factor in the first bound is `1` to first order in `‖Y - X‖`, and it is the bound that the
derivative of the first-order condition of section 3.7 needs. In the second bound the constant is
`√2` for all `Y`. The two constants are not those of section 2.4: the module docstring says that
the bound with the constant `1` and `‖N‖₂` does not hold, with a family of examples in which the
quotient `‖P(X) N‖² / ‖Y - X‖²` tends to `2`; this family is not formalized in the core. The
squared form with the factor `1 + (ρ⁻¹ ‖Y - X‖)²` and the factor-level bounds are in the file.

### 2.5 Separation rank and the fixed-rank set

`lowRankSet` in [`LeanDLRA/LinearAlgebra/LowRank/Defs.lean`, line 83](../LeanDLRA/LinearAlgebra/LowRank/Defs.lean#L83):

```lean
def lowRankSet (m n : Type*) [Fintype n] (r : ℕ) : Set (Matrix m n ℝ) := {Y | Y.rank ≤ r}
```

`HasSepRankLE` in [`LeanDLRA/LinearAlgebra/LowRank/SepRank.lean`, lines 64–65](../LeanDLRA/LinearAlgebra/LowRank/SepRank.lean#L64-L65):

```lean
def HasSepRankLE (R : Type*) [Semiring R] (f : X → Y → R) (r : ℕ) : Prop :=
  ∃ (U : Fin r → X → R) (V : Fin r → Y → R), ∀ x y, f x y = ∑ k, U k x * V k y
```

`HasSepRankLE.rank_le` in [`LeanDLRA/LinearAlgebra/LowRank/SepRank.lean`, lines 91–93](../LeanDLRA/LinearAlgebra/LowRank/SepRank.lean#L91-L93):

```lean
theorem HasSepRankLE.rank_le [CommRing R] [StrongRankCondition R] {p q : Type*} [Finite p]
    [Fintype q] {f : X → Y → R} {r : ℕ} (h : HasSepRankLE R f r) (xs : p → X) (ys : q → Y) :
    (Matrix.of fun i j => f (xs i) (ys j)).rank ≤ r
```

`hasSepRankLE_iff_rank_le` in [`LeanDLRA/LinearAlgebra/LowRank/SepRank.lean`, lines 125–126](../LeanDLRA/LinearAlgebra/LowRank/SepRank.lean#L125-L126):

```lean
theorem hasSepRankLE_iff_rank_le {m n K : Type*} [Finite m] [Fintype n] [Field K]
    (f : m → n → K) (r : ℕ) : HasSepRankLE K f r ↔ (Matrix.of f).rank ≤ r
```

`hasSepRankLE_iff_mem_lowRankSet` in [`LeanDLRA/LinearAlgebra/LowRank/SepRank.lean`, lines 131–132](../LeanDLRA/LinearAlgebra/LowRank/SepRank.lean#L131-L132):

```lean
theorem hasSepRankLE_iff_mem_lowRankSet {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (r : ℕ) : HasSepRankLE ℝ (fun i j => A i j) r ↔ A ∈ lowRankSet m n r
```

`fixedRankSet` in [`LeanDLRA/LinearAlgebra/LowRank/SepRank.lean`, line 161](../LeanDLRA/LinearAlgebra/LowRank/SepRank.lean#L161):

```lean
def fixedRankSet (m n : Type*) [Fintype n] (r : ℕ) : Set (Matrix m n ℝ) := {Y | Y.rank = r}
```

`mem_lowRankSet_iff_exists_mem_fixedRankSet` in [`LeanDLRA/LinearAlgebra/LowRank/SepRank.lean`, lines 172–173](../LeanDLRA/LinearAlgebra/LowRank/SepRank.lean#L172-L173):

```lean
theorem mem_lowRankSet_iff_exists_mem_fixedRankSet {Y : Matrix m n ℝ} :
    Y ∈ lowRankSet m n r ↔ ∃ s ≤ r, Y ∈ fixedRankSet m n s
```

`mem_fixedRankSet_of_factor` in [`LeanDLRA/LinearAlgebra/LowRank/SepRank.lean`, lines 178–180](../LeanDLRA/LinearAlgebra/LowRank/SepRank.lean#L178-L180):

```lean
theorem mem_fixedRankSet_of_factor {k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    {U : Matrix m k ℝ} {S : Matrix k k ℝ} {V : Matrix n k ℝ} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (hS : IsUnit S) : U * S * Vᵀ ∈ fixedRankSet m n (Fintype.card k)
```

`lowRankSet m n r` is the set of real `m × n` matrices of rank at most `r`, and
`fixedRankSet m n r` the set of those of rank exactly `r`; the first is the union of the sets
`fixedRankSet m n s` with `s ≤ r`. A function `f` of two variables with values in a semiring `R`
has separation rank at most `r` if it is a sum of `r` products of a function of the first
variable and a function of the second variable. The two variables range over arbitrary types, so
the definition applies to a function on phase space before any discretization. Every matrix of
samples `f (xs i) (ys j)` of such a function has rank at most `r`; for this statement `R` is a
commutative ring with the strong rank condition of Mathlib, which every field satisfies. Over a
field and on finite index types the two notions agree: `f` has separation rank at most `r` if
and only if the matrix with the entries `f i j` has rank at most `r`. For a real matrix `A` this
says that its entries have separation rank at most `r` if and only if `A` lies in
`lowRankSet m n r`. The last entry gives elements of the fixed-rank set: a product `U * S * Vᵀ`
in which `U` and `V` have orthonormal columns (`Uᵀ * U = 1`, `Vᵀ * V = 1`) and `S` is invertible
has rank exactly the number of columns of `U`. There are no constants.

### 2.6 Lower bounds for singular values from subspaces

`LinearMap.le_singularValues_of_mul_norm_le` in [`LeanDLRA/LinearAlgebra/SVD/MinMax.lean`, lines 40–42](../LeanDLRA/LinearAlgebra/SVD/MinMax.lean#L40-L42):

```lean
theorem le_singularValues_of_mul_norm_le (T : E →ₗ[𝕜] F) {W : Submodule 𝕜 E} {k : ℕ}
    (hW : k + 1 ≤ finrank 𝕜 W) {ρ : ℝ} (hρ : ∀ y ∈ W, ρ * ‖y‖ ≤ ‖T y‖) :
    ρ ≤ T.singularValues k
```

`SVD.le_singularValues_of_eq_mul` in [`LeanDLRA/LinearAlgebra/SVD/MinMax.lean`, lines 70–74](../LeanDLRA/LinearAlgebra/SVD/MinMax.lean#L70-L74):

```lean
theorem SVD.le_singularValues_of_eq_mul {r : ℕ} (hr : 0 < r) {X : Matrix m n ℝ}
    {U : Matrix m (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ} {V : Matrix n (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hX : X = U * S * Vᵀ) {ρ : ℝ}
    (hS : ∀ w, ρ * ‖w‖ ≤ ‖toEuclideanLin S w‖) :
    ρ ≤ (toEuclideanLin X).singularValues (r - 1)
```

`EckartYoung.truncation_eq_self` in [`LeanDLRA/LinearAlgebra/SVD/MinMax.lean`, lines 93–94](../LeanDLRA/LinearAlgebra/SVD/MinMax.lean#L93-L94):

```lean
theorem EckartYoung.truncation_eq_self {r : ℕ} {A : Matrix m n ℝ} (hA : A.rank ≤ r) :
    EckartYoung.truncation A r = A
```

The first theorem is the max-min characterization of the singular values (Courant–Fischer for
`T† T`): if a linear map `T` satisfies `ρ ‖y‖ ≤ ‖T y‖` on a subspace `W` of dimension at least
`k + 1`, then `ρ ≤ σ_k(T)` with the zero-based `LinearMap.singularValues` of Mathlib. The second
applies it to `X = U S Vᵀ` with `r > 0` orthonormal columns in `U` and `V`: a lower bound `ρ`
of the core `S` (`ρ ‖w‖ ≤ ‖S w‖` for all `w`) is a lower bound of `σ_{r-1}(X)`; the docstring
calls it the converse of `WeylSingular.mul_norm_le_norm_toEuclideanLin_core`. The third says that
the truncated singular value decomposition of a matrix of rank at most `r` is the matrix itself.
The singular value `σ_{r-1}` is the quantity that the curvature bounds of section 2.4 and the
existence and quasi-optimality theorems of sections 3.6 and 3.7 ask to be bounded below.

Source: [Bhatia1997, §III.1] (max-min principle), as cited in the module docstring.

### 2.7 The truncated singular value decomposition is differentiable under a gap

`norm_sub_le_of_isOrthProjMat` in [`LeanDLRA/LinearAlgebra/SVD/TruncationDeriv.lean`, lines 239–247](../LeanDLRA/LinearAlgebra/SVD/TruncationDeriv.lean#L239-L247):

```lean
theorem norm_sub_le_of_isOrthProjMat {A B : Matrix m n ℝ} {P P' : Matrix n n ℝ}
    {α β α' β' : ℝ} (hP : IsOrthProjMat P) (hP' : IsOrthProjMat P')
    (hPc : Aᵀ * A * P = P * (Aᵀ * A)) (hP'c : Bᵀ * B * P' = P' * (Bᵀ * B))
    (hα : ∀ Z : Matrix n n ℝ, P * Z = Z → α * ‖Z‖ ≤ ‖A * Z‖)
    (hβ : ∀ Z : Matrix n n ℝ, P * Z = 0 → ‖A * Z‖ ≤ β * ‖Z‖)
    (hα' : ∀ Z : Matrix n n ℝ, P' * Z = Z → α' * ‖Z‖ ≤ ‖B * Z‖)
    (hβ' : ∀ Z : Matrix n n ℝ, P' * Z = 0 → ‖B * Z‖ ≤ β' * ‖Z‖) (hβ0 : 0 ≤ β) (hβ'0 : 0 ≤ β')
    (hβα' : β < α') (hβ'α : β' < α) :
    ‖P' - P‖ ≤ ‖Bᵀ * B - Aᵀ * A‖ * (1 / (α' ^ 2 - β ^ 2) + 1 / (α ^ 2 - β' ^ 2))
```

`EckartYoung.hasFDerivAt_truncation` in [`LeanDLRA/LinearAlgebra/SVD/TruncationDeriv.lean`, lines 549–553](../LeanDLRA/LinearAlgebra/SVD/TruncationDeriv.lean#L549-L553):

```lean
theorem EckartYoung.hasFDerivAt_truncation {A : Matrix m n ℝ} {r : ℕ}
    (hgap : (toEuclideanLin A).singularValues r < (toEuclideanLin A).singularValues (r - 1)) :
    ∃ L : Matrix m n ℝ →L[ℝ] Matrix m n ℝ, HasFDerivAt (fun B => truncation B r) L A ∧
      ∀ H, ‖L H‖ ≤ (1 + 4 * ‖A‖ ^ 2 / ((toEuclideanLin A).singularValues (r - 1) ^ 2 -
        (toEuclideanLin A).singularValues r ^ 2)) * ‖H‖
```

`EckartYoung.hasDerivWithinAt_truncation` in [`LeanDLRA/LinearAlgebra/SVD/TruncationDeriv.lean`, lines 734–739](../LeanDLRA/LinearAlgebra/SVD/TruncationDeriv.lean#L734-L739):

```lean
theorem EckartYoung.hasDerivWithinAt_truncation {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ}
    {s : Set ℝ} {t : ℝ} {r : ℕ} (hA : HasDerivWithinAt A A' s t)
    (hgap : (toEuclideanLin (A t)).singularValues r <
      (toEuclideanLin (A t)).singularValues (r - 1)) :
    HasDerivWithinAt (fun u => truncation (A u) r)
      (fderiv ℝ (fun B => truncation B r) (A t) A') s t
```

The map `B ↦ truncation B r` is the truncated singular value decomposition of rank `r`
(section 2.2). The second theorem says: if `A` has a gap after the `r`-th singular value,
`σ_r(A) < σ_{r-1}(A)`, then the map has a Fréchet derivative `L` at `A`, and
`‖L H‖ ≤ (1 + 4 ‖A‖² / (σ_{r-1}(A)² - σ_r(A)²)) ‖H‖` for every direction `H`. The constant
`4 ‖A‖²` is that of the proof, not a sharp one (module docstring). The third theorem transports
this to a curve `t ↦ A(t)` with a derivative within a set `s` at `t` (for example a right
derivative) and a gap at `A(t)`: the curve `t ↦ truncation (A t) r` has the derivative
`fderiv ℝ (fun B => truncation B r) (A t) A'` within `s`. The module docstring also lists
`EckartYoung.differentiableAt_truncation`, `EckartYoung.continuousAt_truncation` and
`EckartYoung.norm_fderiv_truncation_apply_le`. The first theorem is a Davis–Kahan bound for two
orthogonal projectors `P`, `P'` that commute with `Aᵀ A` and `Bᵀ B` and are separated by gaps
on both sides (`β < α'`, `β' < α`): `‖P' - P‖ ≤ ‖Bᵀ B - Aᵀ A‖ (1 / (α'² - β²) + 1 / (α² - β'²))`.
Under a gap the projector onto the top `r` right singular vectors is the only one with these
properties (`EckartYoung.topRightSingularVectors_mul_transpose_eq`), so that
`truncation A r = A P` for each such `P` (`EckartYoung.truncation_eq_mul_of_isOrthProjMat`).
The proof compares `P` and `P'` through Sylvester equations; no resolvent and no implicit
function theorem is used.

Source: the module docstring cites [KochLubich2007].

### 2.8 Perturbation of singular subspaces: Wedin and Davis–Kahan

`SinTheta.wedin_frobenius` in [`LeanDLRA/LinearAlgebra/SVD/SinTheta.lean`, lines 258–262](../LeanDLRA/LinearAlgebra/SVD/SinTheta.lean#L258-L262):

```lean
theorem wedin_frobenius (A B : Matrix m n ℝ) (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hgap : (toEuclideanLin A).singularValues (r + 1) + δ ≤
      (toEuclideanLin B).singularValues r) :
    ‖(1 - topRightSingularVectors A (r + 1) * (topRightSingularVectors A (r + 1))ᵀ) *
        topRightSingularVectors B (r + 1)‖ ≤ √2 * ‖B - A‖ / δ
```

`SinTheta.norm_truncation_sub_le_of_gap` in [`LeanDLRA/LinearAlgebra/SVD/SinTheta.lean`, lines 355–360](../LeanDLRA/LinearAlgebra/SVD/SinTheta.lean#L355-L360):

```lean
theorem norm_truncation_sub_le_of_gap (A B : Matrix m n ℝ) (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hgap : (toEuclideanLin A).singularValues (r + 1) + δ ≤
      (toEuclideanLin B).singularValues r) :
    ‖truncation B (r + 1) - truncation A (r + 1)‖ ≤
      (1 + √2 * ((toEuclideanLin A).singularValues 0 +
        (toEuclideanLin A).singularValues (r + 1)) / δ) * ‖B - A‖
```

`SinTheta.davisKahan` in [`LeanDLRA/LinearAlgebra/SVD/SinTheta.lean`, lines 470–476](../LeanDLRA/LinearAlgebra/SVD/SinTheta.lean#L470-L476):

```lean
theorem davisKahan {d r : ℕ} (hn : finrank ℝ E = d) {T T' : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hT' : T'.IsSymmetric) {ε δ : ℝ} (hδ : 0 < δ) (hε : ∀ x, ‖T' x - T x‖ ≤ ε * ‖x‖)
    (hr : r + 1 < d)
    (hgap : hT.eigenvalues hn ⟨r + 1, hr⟩ + δ ≤ hT'.eigenvalues hn ⟨r, by omega⟩) {x : E}
    (hx : x ∈ Submodule.span ℝ (hT'.eigenvectorBasis hn '' {i | (i : ℕ) ≤ r})) :
    ∑ j ∈ univ.filter (fun j : Fin d ↦ r < (j : ℕ)), ⟪hT.eigenvectorBasis hn j, x⟫ ^ 2 ≤
      (ε * ‖x‖ / δ) ^ 2
```

For real matrices `A`, `B` let `V`, `Ṽ` be the top-`(r + 1)` right singular vectors
(`EckartYoung.topRightSingularVectors`). Under the gap `σ_{r+1}(A) + δ ≤ σ_r(B)` with `δ > 0`,
the part of `Ṽ` outside the range of `V` has Frobenius norm at most `√2 ‖B - A‖ / δ`
(`SinTheta.wedin_frobenius`; `SinTheta.wedin_specNorm` is the bound `‖B - A‖₂ / δ` in the
spectral norm). The second theorem is a Lipschitz bound for the truncation of rank `r + 1`
under the same gap, with the explicit constant
`1 + √2 (σ₀(A) + σ_{r+1}(A)) / δ`. The third is the same statement for symmetric operators on a
finite-dimensional real inner product space: a vector in the top-`(r + 1)` eigenspace of `T'`
has a component of squared norm at most `(ε ‖x‖ / δ)²` in the eigenvectors of `T` with index
above `r`, if `‖T' x - T x‖ ≤ ε ‖x‖` and `λ_{r+1}(T) + δ ≤ λ_r(T')`. These bounds need the gap on
one side only and are stated in `‖B - A‖`. The bound of section 2.7 has gaps on both sides and
holds for projectors that are not given by singular vectors; neither implies the other (module
docstrings of both files).

Source: Wedin, BIT 12 (1972); Davis and Kahan, SIAM J. Numer. Anal. 7 (1970); Stewart and Sun,
*Matrix Perturbation Theory*, §V.4, as listed in the module docstring (no citation key).

## 3. The DLRA problem and its bundles

A bundle is a structure that collects the standing assumptions of a group of theorems, so that a
theorem takes one hypothesis instead of five.

### 3.1 Solutions and fields

`ODESolution` in [`LeanDLRA/Analysis/Defs.lean`, lines 85–89](../LeanDLRA/Analysis/Defs.lean#L85-L89):

```lean
structure ODESolution (f : ℝ → E → E) (y : ℝ → E) (a b : ℝ) : Prop where
  /-- `y` is continuous on `[a, b]`. -/
  cont : ContinuousOn y (Icc a b)
  /-- `y` has right derivative `f t (y t)` at every `t ∈ [a, b)`. -/
  deriv : ∀ t ∈ Ico a b, HasDerivWithinAt y (f t (y t)) (Ici t) t
```

`IsLipschitzField` in [`LeanDLRA/Analysis/Defs.lean`, lines 92–93](../LeanDLRA/Analysis/Defs.lean#L92-L93):

```lean
def IsLipschitzField (f : ℝ → E → E) (L : ℝ) : Prop :=
  ∀ t x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖
```

`IsBoundedField` in [`LeanDLRA/Analysis/Defs.lean`, lines 96–97](../LeanDLRA/Analysis/Defs.lean#L96-L97):

```lean
def IsBoundedField (f : ℝ → E → E) (B : ℝ) : Prop :=
  ∀ t x, ‖f t x‖ ≤ B
```

`tubeSet` in [`LeanDLRA/Analysis/Defs.lean`, lines 156–157](../LeanDLRA/Analysis/Defs.lean#L156-L157):

```lean
def tubeSet (A : ℝ → E) (a b ρ : ℝ) : Set (ℝ × E) :=
  {p | p.1 ∈ Icc a b ∧ ‖p.2 - A p.1‖ ≤ ρ}
```

These are the definitions behind the terms "solution", "Lipschitz constant", "bound" and "tube"
of section 1. `IsLipschitzField` and `IsBoundedField` are global: they speak about all times and
all states. Their forms on a tube are `IsLipschitzOnTube` and `IsBoundedOnTube`.

`exists_ODESolution` in [`LeanDLRA/Foundations/Existence.lean`, lines 170–172](../LeanDLRA/Foundations/Existence.lean#L170-L172):

```lean
theorem exists_ODESolution (hL : IsLipschitzField F L) (hB : IsBoundedField F B)
    (hcont : ∀ x, Continuous fun t => F t x) {a b : ℝ} (hab : a ≤ b) (y₀ : E) :
    ∃ y : ℝ → E, ODESolution F y a b ∧ y a = y₀
```

Existence of solutions (Picard–Lindelöf): if the field is globally Lipschitz in the state (`hL`),
bounded (`hB`) and continuous in time for every fixed state (`hcont`), then for every interval
`[a, b]` and every start value `y₀` there is a solution on `[a, b]` with `y a = y₀`. The space
`E` has to be complete. No constant appears in the conclusion.

### 3.2 The bundle `DLRAProblem`

`DLRAProblem` in [`LeanDLRA/DLRA/Defs.lean`, lines 69–79](../LeanDLRA/DLRA/Defs.lean#L69-L79):

```lean
structure DLRAProblem (F : ℝ → E → E) (A : ℝ → E) (a b ρ L B : ℝ) : Prop where
  /-- `A` solves `y' = F(t, y)` on `[a, b]`. -/
  sol : ODESolution F A a b
  /-- The Lipschitz constant is nonnegative. -/
  L_nonneg : 0 ≤ L
  /-- The bound is nonnegative. -/
  B_nonneg : 0 ≤ B
  /-- `F` is `L`-Lipschitz in the state on the tube of radius `ρ` around `A`. -/
  lipschitz : IsLipschitzOnTube F A a b ρ L
  /-- `F` is bounded by `B` on the tube of radius `ρ` around `A`. -/
  bounded : IsBoundedOnTube F A a b ρ B
```

`DLRAProblem.of_global` in [`LeanDLRA/DLRA/Defs.lean`, lines 86–87](../LeanDLRA/DLRA/Defs.lean#L86-L87):

```lean
theorem DLRAProblem.of_global (hF : IsLipschitzField F L) (hL : 0 ≤ L) (hB : IsBoundedField F B)
    (hA : ODESolution F A a b) (ρ : ℝ) : DLRAProblem F A a b ρ L B
```

`DLRAProblem F A a b ρ L B` collects the standing assumptions of the error analysis: `A` is a
solution of `Y' = F(t, Y)` on `[a, b]`, the constants `L` and `B` are nonnegative, and on the
tube of radius `ρ` around `A` the field is `L`-Lipschitz and bounded by `B`. Nothing is assumed
outside the tube. The constants are arguments of the structure, so that they can appear in the
conclusions of theorems. `DLRAProblem.of_global` builds the bundle, for every radius, from a
field that is Lipschitz and bounded everywhere.

Source: the assumptions on a tube are those of [ZhaoOstermannGu2021, Property 1(b)]; the global
ones are the standing assumptions of [CerutiLubich2022] and [KieriLubichWalach2016].

`DLRAProblem.tubeExt` in [`LeanDLRA/Integrators/Tube.lean`, lines 116–119](../LeanDLRA/Integrators/Tube.lean#L116-L119):

```lean
theorem DLRAProblem.tubeExt {a b ρ L B : ℝ} (hP : DLRAProblem F A a b ρ L B) (hρ : 0 ≤ ρ) :
    IsLipschitzField (LeanDLRA.tubeExt F A a b ρ) L ∧
      IsBoundedField (LeanDLRA.tubeExt F A a b ρ) B ∧
      ODESolution (LeanDLRA.tubeExt F A a b ρ) A a b
```

The extension of the field from the tube. `tubeExt F A a b ρ` is the field that evaluates `F` at
the nearest point of the ball of radius `ρ` around `A t` for `t` in `[a, b]`, and is zero for
other times. Under a `DLRAProblem` with `0 ≤ ρ` this field is globally `L`-Lipschitz, globally
bounded by `B`, and has the same exact solution `A`. It agrees with `F` on the tube
(`tubeExt_eq`). This is the device by which theorems for global assumptions are applied to
fields that satisfy them only near the exact solution. The constants `L` and `B` do not change.

### 3.3 The normal component

`NormalBoundOn` in [`LeanDLRA/DLRA/Defs.lean`, lines 165–167](../LeanDLRA/DLRA/Defs.lean#L165-L167):

```lean
def NormalBoundOn (F : ℝ → E → E) (𝒯 : Set ((E →L[ℝ] E) × (E →L[ℝ] E) × E))
    (D : Set (ℝ × E)) (ε : ℝ) : Prop :=
  ∀ t P Q Y, (P, Q, Y) ∈ 𝒯 → (t, Y) ∈ D → ‖(1 - P) ((1 - Q) (F t Y))‖ ≤ ε
```

`FactoredNormalBoundOn` in [`LeanDLRA/Integrators/Matrix/Defs.lean`, lines 141–145](../LeanDLRA/Integrators/Matrix/Defs.lean#L141-L145):

```lean
def FactoredNormalBoundOn (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (r : ℕ)
    (D : Set (ℝ × Matrix m n ℝ)) (ε : ℝ) : Prop :=
  ∀ t (U : Matrix m (Fin r) ℝ) (V : Matrix n (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ),
    Uᵀ * U = 1 → Vᵀ * V = 1 → (t, U * S * Vᵀ) ∈ D →
      ‖(1 - U * Uᵀ) * F t (U * S * Vᵀ) * (1 - V * Vᵀ)‖ ≤ ε
```

`NormalBoundOn F 𝒯 D ε` is the bound `ε` for the normal component in projector form: `𝒯` is a
set of triples `(P, Q, Y)` of two projectors and a state, `D` a set of pairs of a time and a
state, and the bound is required whenever the triple is in `𝒯` and `(t, Y)` is in `D`.
`FactoredNormalBoundOn F r D ε` is the matrix form: for all `U` and `V` with `r` orthonormal
columns and all `S` such that `(t, U S Vᵀ)` is in `D`, the Frobenius norm of
`(I - U Uᵀ) F(t, U S Vᵀ) (I - V Vᵀ)` is at most `ε`. In the theorems of sections 5 and 6 the
set `D` is the tube. The two forms are related by `factoredNormalBoundOn_iff_normalBoundOn`. The
number `ε` measures how far the field is from being tangent to the matrices of rank `r`; it is
a quantity of the problem and is not small in general. The file
[`LeanDLRA/Integrators/Matrix/FactoredNormalBound.lean`](../LeanDLRA/Integrators/Matrix/FactoredNormalBound.lean)
shows that the factored bound and a Lipschitz bound together also control the mixed components
of the field in the directions in which `S` is small, for example
`‖(1 - U Uᵀ) F(t, U S Vᵀ) (V b)‖ ≤ ε + L ‖S b‖` for a unit column `b`
(`norm_normal_mul_field_mul_col_le`, as its module docstring states it).

Source: the bound on the normal component is the assumption of [KieriLubichWalach2016] and
[CerutiLubich2022]; the form on a tube follows [ZhaoOstermannGu2021, eq. (3.3)].

### 3.4 The continuous approximation

`ODESolution.dlra_norm_sub_le_gronwallBound` in [`LeanDLRA/Dynamics/ContinuousDLRA.lean`, lines 255–258](../LeanDLRA/Dynamics/ContinuousDLRA.lean#L255-L258):

```lean
theorem dlra_norm_sub_le_gronwallBound {L : ℝ} (hF : IsLipschitzField F L) (hL : 0 ≤ L)
    (hA : ODESolution F A a b) (hY : ODESolution (fun t x => P t (F t x)) Y a b)
    (hε : ∀ t ∈ Ico a b, ‖(1 - P t) (F t (Y t))‖ ≤ ε) (hδ : ‖Y a - A a‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖Y t - A t‖ ≤ gronwallBound δ L ε (t - a)
```

The error of the time-continuous approximation. Let `F` be `L`-Lipschitz with `0 ≤ L`, let `A`
solve `A' = F(t, A)` and let `Y` solve the projected equation `Y' = P(t) F(t, Y)` on `[a, b]`,
where `P t` is any family of continuous linear maps. If the neglected part `(1 - P t) F(t, Y t)`
has norm at most `ε` along `Y` (`hε`) and the initial error is at most `δ` (`hδ`), then
`‖Y t - A t‖ ≤ gronwallBound δ L ε (t - a)` on `[a, b]`. `gronwallBound` is the function of
Mathlib; for `L ≠ 0` its value is `δ e^{L(t-a)} + ε (e^{L(t-a)} - 1) / L`. The constants are `L`,
`ε` and `δ` only; no singular value and no property of the maps `P t` enters.

Source: Kieri, Lubich and Walach 2016 [KieriLubichWalach2016]; Carrel, Gander and Vandereycken,
arXiv 2203.08455, Theorem 2.3, as cited in the docstring.

`dlra_norm_sub_truncation_le_integral` in [`LeanDLRA/DLRA/QuasiOptimality.lean`, lines 537–548](../LeanDLRA/DLRA/QuasiOptimality.lean#L537-L548):

```lean
theorem dlra_norm_sub_truncation_le_integral {r : ℕ} (hr : 0 < r)
    {A A' X X' Y : ℝ → Matrix m n ℝ} {T μ ρ : ℝ} (hρ : 0 < ρ)
    (hA : ∀ t ∈ Icc 0 T, HasDerivAt A (A' t) t)
    (hμ : ∀ t ∈ Icc 0 T, ‖A' t‖ ≤ μ) (hXbest : ∀ t ∈ Icc 0 T, X t = truncation (A t) r)
    (hX : ∀ t ∈ Icc 0 T, HasDerivAt X (X' t) t)
    (hσ : ∀ t ∈ Icc 0 T, ρ ≤ (toEuclideanLin (A t)).singularValues (r - 1))
    (hd : ∀ t ∈ Icc 0 T, ‖X t - A t‖ ≤ ρ / 16)
    {U : ℝ → Matrix m (Fin r) ℝ} {S : ℝ → Matrix (Fin r) (Fin r) ℝ} {V : ℝ → Matrix n (Fin r) ℝ}
    (hUV : ∀ t ∈ Icc 0 T, (U t)ᵀ * U t = 1 ∧ (V t)ᵀ * V t = 1 ∧ Y t = U t * S t * (V t)ᵀ)
    (hY : ODESolution (fun t _ => tangentProj (U t) (V t) (A' t)) Y 0 T) (hY₀ : Y 0 = X 0) :
    ∀ t ∈ Icc 0 T, ‖Y t - X t‖ ≤
      2 * (8 * μ / ρ) * Real.exp (8 * μ / ρ * t) * ∫ s in (0 : ℝ)..t, ‖X s - A s‖
```

Quasi-optimality for matrices: the distance of the approximation from the best approximation.
`A` is a differentiable curve of matrices with derivative `A'` (`hA`), and
`X t = truncation (A t) r` is its truncated singular value decomposition of rank `r` (`hXbest`,
with `EckartYoung.truncation` of section 2.2). `Y` is the dynamical low-rank approximation of
the curve: it has the form `U t * S t * (V t)ᵀ` with orthonormal columns of `U t` and `V t`
(`hUV`), solves `Y' = tangentProj (U t) (V t) (A' t)` (`hY`) and starts at `X 0` (`hY₀`).
Assume on `[0, T]` that `‖A' t‖ ≤ μ` (`hμ`), that the `r`-th singular value of `A t` is at
least `ρ > 0` (`hσ`), that `‖X t - A t‖ ≤ ρ / 16` (`hd`) and that `X` is differentiable (`hX`).
Then for `t` in `[0, T]`

`‖Y t - X t‖ ≤ 2 β e^{β t} ∫₀ᵗ ‖X s - A s‖ ds`, `β = 8 μ / ρ`.

The constant `β` contains the lower bound `ρ` of the `r`-th singular value. That `Y` exists on
`[0, T]` in the factored form is a hypothesis; section 3.6 shows existence of a DLRA solution on
intervals that are short in terms of the smallest singular value of the start value. Section 3.7
has the bound for a general field `F`, for a field that is Lipschitz on a tube only, and for the
truncated singular value decomposition under a gap, with the constants `L + 6 μ/ρ` and
`L + 4 μ/ρ`.

Source: the module docstring says that a bound of this kind is in [KochLubich2007] and that the
constants `ρ / 16`, `β = 8 μ / ρ` and the factor 2 are those of its own proof.

### 3.5 DLRA solutions and the equations for the factors

`IsDLRASolution` in [`LeanDLRA/DLRA/Defs.lean`, lines 218–220](../LeanDLRA/DLRA/Defs.lean#L218-L220):

```lean
def IsDLRASolution (r : ℕ) (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (Y : ℝ → Matrix m n ℝ)
    (a b : ℝ) : Prop :=
  ODESolution (fun t x => tangentProjAt x (F t x)) Y a b ∧ ∀ t ∈ Icc a b, (Y t).rank = r
```

A DLRA solution of rank `r` is a solution of the projected equation `Y' = P(Y) F(t, Y)` in the
sense of `ODESolution` (section 3.1), with `P(Y) = tangentProjAt Y` the orthogonal projector onto
the tangent space of the matrices of rank `r` at `Y`, together with the condition that `Y t` has
rank exactly `r` for all `t` in `[a, b]`. The rank condition at the endpoint `b` is part of the
definition: a limit of matrices of rank `r` can have smaller rank, and there `tangentProjAt` is
not the projector of the manifold of rank `r`. The definition does not mention a factorization.
The file
[`LeanDLRA/DLRA/DynamicallyOrthogonal.lean`](../LeanDLRA/DLRA/DynamicallyOrthogonal.lean) relates
it to the systems of equations for factors `Y = U Zᵀ` that the module docstring names: the
dynamically orthogonal (DO) system, its dual (DDO) and the bi-orthogonal (BO) system. For a
product of factors of full rank the file also computes the tangent projector
(`DynamicallyOrthogonal.tangentProjAt_mul_transpose_apply`).

`DynamicallyOrthogonal.isDLRASolution_iff_hasDerivWithinAt` in [`LeanDLRA/DLRA/DynamicallyOrthogonal.lean`, lines 251–258](../LeanDLRA/DLRA/DynamicallyOrthogonal.lean#L251-L258):

```lean
theorem isDLRASolution_iff_hasDerivWithinAt {r : ℕ} {F : ℝ → Matrix m n ℝ → Matrix m n ℝ}
    {a b : ℝ} {U : ℝ → Matrix m (Fin r) ℝ} {Z : ℝ → Matrix n (Fin r) ℝ}
    (hUG : ∀ t ∈ Icc a b, IsUnit ((U t)ᵀ * U t).det)
    (hZG : ∀ t ∈ Icc a b, IsUnit ((Z t)ᵀ * Z t).det) :
    IsDLRASolution r F (fun t => U t * (Z t)ᵀ) a b ↔
      ContinuousOn (fun t => U t * (Z t)ᵀ) (Icc a b) ∧ ∀ t ∈ Ico a b,
        HasDerivWithinAt (fun t => U t * (Z t)ᵀ)
          (tangentProjAt (U t * (Z t)ᵀ) (F t (U t * (Z t)ᵀ))) (Ici t) t
```

If `U t` and `Z t` have full column rank on `[a, b]`, then `U Zᵀ` is a DLRA solution of rank `r`
if and only if it is continuous on `[a, b]` and has the right derivative
`tangentProjAt (U Zᵀ) (F t (U Zᵀ))` on `[a, b)`: the rank condition is automatic for factors of
full rank.

`DynamicallyOrthogonal.doSystem_iff_isDLRASolution` in [`LeanDLRA/DLRA/DynamicallyOrthogonal.lean`, lines 313–321](../LeanDLRA/DLRA/DynamicallyOrthogonal.lean#L313-L321):

```lean
theorem doSystem_iff_isDLRASolution [DecidableEq m] {r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {a b : ℝ} {U U' : ℝ → Matrix m (Fin r) ℝ}
    {Z Z' : ℝ → Matrix n (Fin r) ℝ} (hUc : ContinuousOn U (Icc a b))
    (hZc : ContinuousOn Z (Icc a b)) (hU : ∀ t ∈ Ico a b, HasDerivWithinAt U (U' t) (Ici t) t)
    (hZ : ∀ t ∈ Ico a b, HasDerivWithinAt Z (Z' t) (Ici t) t)
    (hUo : ∀ t ∈ Icc a b, (U t)ᵀ * U t = 1) (hG : ∀ t ∈ Icc a b, IsUnit ((Z t)ᵀ * Z t).det) :
    (∀ t ∈ Ico a b, (U t)ᵀ * U' t = 0 ∧ Z' t = (F t (U t * (Z t)ᵀ))ᵀ * U t ∧
        U' t * ((Z t)ᵀ * Z t) = (1 - U t * (U t)ᵀ) * F t (U t * (Z t)ᵀ) * Z t) ↔
      IsDLRASolution r F (fun t => U t * (Z t)ᵀ) a b ∧ ∀ t ∈ Ico a b, (U t)ᵀ * U' t = 0
```

`DynamicallyOrthogonal.ddoSystem_iff_isDLRASolution` in [`LeanDLRA/DLRA/DynamicallyOrthogonal.lean`, lines 339–347](../LeanDLRA/DLRA/DynamicallyOrthogonal.lean#L339-L347):

```lean
theorem ddoSystem_iff_isDLRASolution [DecidableEq n] {r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {a b : ℝ} {Z Z' : ℝ → Matrix m (Fin r) ℝ}
    {V V' : ℝ → Matrix n (Fin r) ℝ} (hZc : ContinuousOn Z (Icc a b))
    (hVc : ContinuousOn V (Icc a b)) (hZ : ∀ t ∈ Ico a b, HasDerivWithinAt Z (Z' t) (Ici t) t)
    (hV : ∀ t ∈ Ico a b, HasDerivWithinAt V (V' t) (Ici t) t)
    (hVo : ∀ t ∈ Icc a b, (V t)ᵀ * V t = 1) (hG : ∀ t ∈ Icc a b, IsUnit ((Z t)ᵀ * Z t).det) :
    (∀ t ∈ Ico a b, (V t)ᵀ * V' t = 0 ∧ Z' t = F t (Z t * (V t)ᵀ) * V t ∧
        V' t * ((Z t)ᵀ * Z t) = (1 - V t * (V t)ᵀ) * (F t (Z t * (V t)ᵀ))ᵀ * Z t) ↔
      IsDLRASolution r F (fun t => Z t * (V t)ᵀ) a b ∧ ∀ t ∈ Ico a b, (V t)ᵀ * V' t = 0
```

The DO formulation: let `U`, `Z` be continuous on `[a, b]` with right derivatives `U̇`, `Ż` on
`[a, b)`, `Uᵀ U = 1` and `Zᵀ Z` invertible on `[a, b]`. The DO system (`Uᵀ U̇ = 0`,
`Ż = (F(t, Y))ᵀ U`, `U̇ (Zᵀ Z) = (1 - U Uᵀ) F(t, Y) Z`, `Y = U Zᵀ`) holds on `[a, b)` if and only
if `Y` is a DLRA solution of rank `r` that satisfies the gauge condition `Uᵀ U̇ = 0` on `[a, b)`.
The DDO statement is the mirror image for `Y = Z Vᵀ` with `Vᵀ V = 1`. In both, the hypotheses on
the factors are required on the closed interval `[a, b]`, because `IsDLRASolution` asks for rank
`r` at `b` too. The factors are given and differentiable: the theorems translate between two
descriptions of a given pair of factors and do not construct them.

`DynamicallyOrthogonal.isDLRASolution_of_bo` in [`LeanDLRA/DLRA/DynamicallyOrthogonal.lean`, lines 366–376](../LeanDLRA/DLRA/DynamicallyOrthogonal.lean#L366-L376):

```lean
theorem isDLRASolution_of_bo [DecidableEq n] {r : ℕ} {F : ℝ → Matrix m n ℝ → Matrix m n ℝ}
    {a b : ℝ} {U U' : ℝ → Matrix m (Fin r) ℝ} {Z Z' : ℝ → Matrix n (Fin r) ℝ}
    {Ω : ℝ → Matrix (Fin r) (Fin r) ℝ} (hUc : ContinuousOn U (Icc a b))
    (hZc : ContinuousOn Z (Icc a b)) (hU : ∀ t ∈ Ico a b, HasDerivWithinAt U (U' t) (Ici t) t)
    (hZ : ∀ t ∈ Ico a b, HasDerivWithinAt Z (Z' t) (Ici t) t)
    (hZo : ∀ t ∈ Icc a b, (Z t)ᵀ * Z t = 1) (hD : ∀ t ∈ Icc a b, IsUnit ((U t)ᵀ * U t).det)
    (hΩ : ∀ t ∈ Ico a b, (Ω t)ᵀ = -Ω t)
    (hU' : ∀ t ∈ Ico a b, U' t = F t (U t * (Z t)ᵀ) * Z t + U t * Ω t)
    (hZ' : ∀ t ∈ Ico a b, Z' t = Z t * Ω t +
      (1 - Z t * (Z t)ᵀ) * (F t (U t * (Z t)ᵀ))ᵀ * U t * ((U t)ᵀ * U t)⁻¹) :
    IsDLRASolution r F (fun t => U t * (Z t)ᵀ) a b
```

Bi-orthogonal factors give a DLRA solution: with `Zᵀ Z = 1`, `Uᵀ U` invertible, a skew-symmetric
`Ω t` and the two equations for `U̇` and `Ż` above, `U Zᵀ` is a DLRA solution of rank `r`. Only
this direction is stated: the module docstring says that the converse needs differentiable
eigendecompositions of `Uᵀ U`. The file ends with three `example`s with `1 × 1` matrices in
which the DO, the BO and the DDO system hold.

Source: the module docstring names Koch and Lubich 2007 [KochLubich2007], Musharbash, Nobile and
Zhou 2015, and Cheng, Hou and Zhang 2013 for the three formulations. It states what is proved
here, that the first two are the same thing as the projected equation and that the BO system gives
a solution of it.

### 3.6 Existence and uniqueness of the DLRA solution

The theorems of sections 3.4 and 3.7 and of the later sections take a solution `Y` as a
hypothesis. The two files of this section show that a DLRA solution of rank `r` exists on short
intervals and is unique.

`exists_ODESolution_of_apriori_sublevel` in [`LeanDLRA/Foundations/AprioriExistence.lean`, lines 135–143](../LeanDLRA/Foundations/AprioriExistence.lean#L135-L143):

```lean
theorem exists_ODESolution_of_apriori_sublevel {g : E → ℝ} {Lg δ₁ δ₂ L M a b : ℝ} {y₀ : E}
    (hg : ∀ x y, |g x - g y| ≤ Lg * ‖x - y‖) (hδ : δ₁ < δ₂)
    (hL : IsLipschitzFieldOn f (univ ×ˢ {x | g x ≤ δ₂}) L)
    (hM : IsBoundedFieldOn f (univ ×ˢ {x | g x ≤ δ₂}) M)
    (hc : ∀ x, g x ≤ δ₂ → Continuous fun t => f t x) (hab : a ≤ b)
    (hpri : ∀ (c : E → ℝ) (y : ℝ → E), (∀ x, 0 ≤ c x) → (∀ x, c x ≤ 1) →
      (∀ x, δ₂ < g x → c x = 0) → y a = y₀ → ODESolution (fun t x => c x • f t x) y a b →
      ∀ t ∈ Icc a b, g (y t) ≤ δ₁) :
    ∃ y : ℝ → E, ODESolution f y a b ∧ y a = y₀ ∧ ∀ t ∈ Icc a b, g (y t) ≤ δ₁
```

`exists_ODESolution_of_closedBall` in [`LeanDLRA/Foundations/AprioriExistence.lean`, lines 191–196](../LeanDLRA/Foundations/AprioriExistence.lean#L191-L196):

```lean
theorem exists_ODESolution_of_closedBall {y₀ : E} {δ L M a b : ℝ}
    (hL : IsLipschitzFieldOn f (univ ×ˢ closedBall y₀ δ) L)
    (hM : IsBoundedFieldOn f (univ ×ˢ closedBall y₀ δ) M) (hM0 : 0 ≤ M)
    (hc : ∀ x ∈ closedBall y₀ δ, Continuous fun t => f t x) (hab : a ≤ b)
    (hδ : M * (b - a) < δ) :
    ∃ y : ℝ → E, ODESolution f y a b ∧ y a = y₀ ∧ ∀ t ∈ Icc a b, ‖y t - y₀‖ ≤ M * (t - a)
```

`Foundations/Existence.lean` (section 3.1) needs a field that is Lipschitz and bounded on the
whole space. The factor equations of dynamical low-rank approximation contain `S⁻¹` and are
Lipschitz and bounded only on a region. The first theorem treats such fields without a
continuation argument. Let `g` be a Lipschitz function of the state (`hg`) and `δ₁ < δ₂`; let `f`
be Lipschitz and bounded on the sublevel set `{g ≤ δ₂}` (`hL`, `hM`) and continuous in time there
(`hc`). Suppose that every solution of every damped equation `y' = c(y) f(t, y)`, with `c` of
values in `[0, 1]` and zero where `g > δ₂`, that starts at `y₀` has `g (y t) ≤ δ₁` on `[a, b]`
(`hpri`). Then `y' = f(t, y)`, `y a = y₀` has a solution on `[a, b]`, and it satisfies `g (y t) ≤
δ₁`. The proof multiplies the field by a Lipschitz cutoff (`isLipschitzField_cutoff_smul`,
`isBoundedField_cutoff_smul`). The second theorem is the local Picard–Lindelöf theorem: a field
that is Lipschitz and bounded by `M` on the closed ball of radius `δ` around `y₀` has a solution
on `[a, b]` with `M (b - a) < δ`, and `‖y t - y₀‖ ≤ M (t - a)`.

`IsDLRASolution.sub_le_singularValues` in [`LeanDLRA/DLRA/Existence.lean`, lines 256–259](../LeanDLRA/DLRA/Existence.lean#L256-L259):

```lean
theorem IsDLRASolution.sub_le_singularValues (hB : IsBoundedField F B)
    (hY : IsDLRASolution r F Y a b) : ∀ t ∈ Icc a b,
      (toEuclideanLin (Y a)).singularValues (r - 1) - B * (t - a) ≤
        (toEuclideanLin (Y t)).singularValues (r - 1)
```

`IsDLRASolution.eqOn` in [`LeanDLRA/DLRA/Existence.lean`, lines 296–298](../LeanDLRA/DLRA/Existence.lean#L296-L298):

```lean
theorem IsDLRASolution.eqOn (hF : IsLipschitzField F L) (hB : IsBoundedField F B)
    (hY : IsDLRASolution r F Y a b) (hZ : IsDLRASolution r F Z a b) (h0 : Y a = Z a) :
    EqOn Y Z (Icc a b)
```

`exists_isDLRASolution` in [`LeanDLRA/DLRA/Existence.lean`, lines 698–704](../LeanDLRA/DLRA/Existence.lean#L698-L704):

```lean
theorem exists_isDLRASolution (hF : IsLipschitzField F L) (hB : IsBoundedField F B)
    (hc : ∀ Y, Continuous fun t => F t Y) {Y₀ : Matrix m n ℝ} (hY₀ : Y₀.rank = r) (hab : a ≤ b)
    (hρ : B * (b - a) < (toEuclideanLin Y₀).singularValues (r - 1)) :
    ∃ Y : ℝ → Matrix m n ℝ, Y a = Y₀ ∧ IsDLRASolution r F Y a b ∧
      (∀ t ∈ Icc a b, (toEuclideanLin Y₀).singularValues (r - 1) - B * (t - a) ≤
        (toEuclideanLin (Y t)).singularValues (r - 1)) ∧
      ∀ Z : ℝ → Matrix m n ℝ, Z a = Y₀ → IsDLRASolution r F Z a b → EqOn Z Y (Icc a b)
```

The first theorem: along a DLRA solution of rank `r` of a field bounded by `B`, the `r`-th
singular value can decrease at most with speed `B`. The second: two DLRA solutions of rank `r`
with the same value at `a` agree on `[a, b]`; the field is Lipschitz and bounded, and no lower
bound for the singular values is asked in the statement (the singular value is continuous and
positive along both solutions, so it has a positive minimum). The third theorem is existence and
uniqueness: for a field that is Lipschitz and bounded by `B` in the state and continuous in
time, and a start value `Y₀` of rank `r` with `B (b - a) < σ_{r-1}(Y₀)`, a DLRA solution of rank
`r` with `Y a = Y₀` exists on `[a, b]`, its `r`-th singular value stays above
`σ_{r-1}(Y₀) - B (t - a)`, and every DLRA solution of rank `r` with this start value agrees with
it. The smallness condition on `b - a` involves the smallest nonzero singular value of the start
value; for `r = 0` it cannot hold, and uniqueness (`IsDLRASolution.eqOn`) covers `r = 0`.

`exists_factors_isDLRASolution` in [`LeanDLRA/DLRA/Existence.lean`, lines 520–534](../LeanDLRA/DLRA/Existence.lean#L520-L534):

```lean
theorem exists_factors_isDLRASolution [DecidableEq m] (hF : IsLipschitzField F L)
    (hB : IsBoundedField F B) (hc : ∀ Y, Continuous fun t => F t Y)
    {U₀ : Matrix m (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ} {V₀ : Matrix n (Fin r) ℝ}
    (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1) {ρ : ℝ}
    (hS₀ : ∀ v : EuclideanSpace ℝ (Fin r), ρ * ‖v‖ ≤ ‖toEuclideanLin S₀ v‖) (hab : a ≤ b)
    (hρ : B * (b - a) < ρ) :
    ∃ (U : ℝ → Matrix m (Fin r) ℝ) (S : ℝ → Matrix (Fin r) (Fin r) ℝ)
      (V : ℝ → Matrix n (Fin r) ℝ), U a = U₀ ∧ S a = S₀ ∧ V a = V₀ ∧
      (∀ t ∈ Icc a b, (U t)ᵀ * U t = 1 ∧ (V t)ᵀ * V t = 1 ∧ IsUnit (S t).det ∧
        ∀ v : EuclideanSpace ℝ (Fin r), (ρ - B * (t - a)) * ‖v‖ ≤ ‖toEuclideanLin (S t) v‖) ∧
      ODESolution (fun t X => (1 - X * Xᵀ) * F t (U t * S t * (V t)ᵀ) * V t * (S t)⁻¹) U a b ∧
      ODESolution (fun t _ => (U t)ᵀ * F t (U t * S t * (V t)ᵀ) * V t) S a b ∧
      ODESolution (fun t X => (1 - X * Xᵀ) * (F t (U t * S t * (V t)ᵀ))ᵀ * U t * ((S t)⁻¹)ᵀ)
        V a b ∧
      IsDLRASolution r F (fun t => U t * S t * (V t)ᵀ) a b
```

The same solution in factored form. For `U₀`, `V₀` with orthonormal columns and a core `S₀` with
`ρ ‖v‖ ≤ ‖S₀ v‖` and `B (b - a) < ρ`, the factor equations
`U̇ = (1 - U Uᵀ) F V S⁻¹`, `Ṡ = Uᵀ F V`, `V̇ = (1 - V Vᵀ) Fᵀ U S⁻ᵀ` (with `F = F t (U S Vᵀ)`) have
a solution on `[a, b]` with these starting values; the factors stay orthonormal, the core has
the lower bound `ρ - B (t - a)`, and `U S Vᵀ` is a DLRA solution of rank `r`.
`IsDLRASolution.exists_factors` gives the converse: a DLRA solution with
`B (b - a) < σ_{r-1}(Y a)` has factors of this kind. The solution is not continued past `b`;
the module docstring lists a solution up to the first time at which `σ_r` reaches zero, and fields
that are Lipschitz and bounded on a tube only, as open.

Source: the module docstring of `DLRA/Existence.lean` cites [KochLubich2007] for the factor
equations. The two statements on uniqueness and existence cite no theorem of a paper.

### 3.7 Quasi-optimality of the DLRA solution

Let `A` solve `A' = F(t, A)` and let `X` be a curve of rank-`r` matrices that are critical points
of the distance to `A`, `P(X) (A - X) = 0`, for example best approximations. The theorems of this
section bound the distance of the DLRA solution `Y` from `X` by the time integral of the
approximation error `‖X - A‖`. All norms are Frobenius norms, except where the spectral norm
`‖·‖₂` (`specNorm`) is written.

`IsDLRASolution.norm_sub_le_integral` in [`LeanDLRA/DLRA/QuasiOptimality.lean`, lines 393–403](../LeanDLRA/DLRA/QuasiOptimality.lean#L393-L403):

```lean
theorem IsDLRASolution.norm_sub_le_integral {r : ℕ} {F : ℝ → Matrix m n ℝ → Matrix m n ℝ}
    {A X X' Y : ℝ → Matrix m n ℝ} {a b L μ ρ δ : ℝ} (hY : IsDLRASolution r F Y a b)
    (hρ : 0 < ρ) (hL : 0 ≤ L) (hF : IsLipschitzField F L) (hA : ODESolution F A a b)
    (hμ : ∀ t ∈ Ico a b, ‖F t (A t)‖ ≤ μ) (hXc : ContinuousOn X (Icc a b))
    (hX : ∀ t ∈ Ico a b, HasDerivWithinAt X (X' t) (Ici t) t)
    (hXr : ∀ t ∈ Icc a b, (X t).rank = r)
    (hσ : ∀ t ∈ Icc a b, ρ ≤ (toEuclideanLin (X t)).singularValues (r - 1))
    (hopt : ∀ t ∈ Icc a b, tangentProjAt (X t) (A t - X t) = 0)
    (hd : ∀ t ∈ Icc a b, ‖X t - A t‖ ≤ ρ / 4) (hδ : ‖Y a - X a‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖Y t - X t‖ ≤
      Real.exp ((L + 6 * μ / ρ) * (t - a)) * (δ + (L + 4 * μ / ρ) * ∫ s in a..t, ‖X s - A s‖)
```

`Y` is a DLRA solution of rank `r` (`hY`) of a field that is `L`-Lipschitz on the whole space
(`hF`); `A` solves the full equation (`hA`) with `‖F t (A t)‖ ≤ μ` (`hμ`). `X` is continuous
with right derivatives on `[a, b)` (`hXc`, `hX`), has rank `r` and `σ_{r-1}(X t) ≥ ρ > 0`
(`hXr`, `hσ`), satisfies the first-order condition (`hopt`) and stays within `ρ / 4` of `A`
(`hd`); `‖Y a - X a‖ ≤ δ` (`hδ`). Then for `t ∈ [a, b]`

`‖Y t - X t‖ ≤ e^{(L + 6 μ/ρ)(t - a)} (δ + (L + 4 μ/ρ) ∫ₐᵗ ‖X s - A s‖ ds)`.

The constants contain the lower bound `ρ` of the `r`-th singular value of `X`, as the constant
of section 2.4 does. No smallness of `‖Y - X‖` is assumed: the Lipschitz bound of the tangent
projector needs the lower bound at `X` only. The file has the variants for a curve `X` of best
approximations of rank at most `r` (`IsDLRASolution.norm_sub_le_integral_of_forall_norm_sub_le`),
the bound for `‖Y t - A t‖` (`dlra_norm_sub_le_add_integral`), and the differentiated first-order
condition `norm_tangentProjAt_sub_le_of_hasDerivWithinAt`, which gives `‖X'‖ ≤ 2 μ` and
`‖X' - P(X) A'‖ ≤ 4 μ ρ⁻¹ ‖A - X‖`. The case of section 3.4, `F(t, Y) = Ȧ(t)` and
`X t = truncation (A t) r`, is `dlra_norm_sub_truncation_le_integral`.

`IsDLRASolution.norm_sub_le_integral_of_isLipschitzOnTube` in [`LeanDLRA/DLRA/QuasiOptimalityTube.lean`, lines 133–146](../LeanDLRA/DLRA/QuasiOptimalityTube.lean#L133-L146):

```lean
theorem IsDLRASolution.norm_sub_le_integral_of_isLipschitzOnTube {r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A X X' Y : ℝ → Matrix m n ℝ} {a b L μ ρ δ R : ℝ}
    (hY : IsDLRASolution r F Y a b) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hF : IsLipschitzOnTube F A a b R L) (hA : ODESolution F A a b)
    (hμ : ∀ t ∈ Ico a b, ‖F t (A t)‖ ≤ μ) (hXc : ContinuousOn X (Icc a b))
    (hX : ∀ t ∈ Ico a b, HasDerivWithinAt X (X' t) (Ici t) t)
    (hXr : ∀ t ∈ Icc a b, (X t).rank = r)
    (hσ : ∀ t ∈ Icc a b, ρ ≤ (toEuclideanLin (X t)).singularValues (r - 1))
    (hopt : ∀ t ∈ Icc a b, tangentProjAt (X t) (A t - X t) = 0)
    (hd : ∀ t ∈ Icc a b, ‖X t - A t‖ ≤ ρ / 4) (hδ : ‖Y a - X a‖ ≤ δ)
    (hsmall : ∀ t ∈ Icc a b, ‖X t - A t‖ + Real.exp ((L + 6 * μ / ρ) * (t - a)) *
      (δ + (L + 4 * μ / ρ) * ∫ s in a..t, ‖X s - A s‖) < R) :
    ∀ t ∈ Icc a b, ‖Y t - X t‖ ≤
      Real.exp ((L + 6 * μ / ρ) * (t - a)) * (δ + (L + 4 * μ / ρ) * ∫ s in a..t, ‖X s - A s‖)
```

The same bound for a field that is `L`-Lipschitz only on the tube of radius `R` around `A`
(`IsLipschitzOnTube`), under the condition `hsmall` that the right-hand side added to
`‖X t - A t‖` stays below `R`. `IsDLRASolution.norm_sub_lt_of_isLipschitzOnTube` shows that then
the DLRA solution never leaves the tube, `‖Y t - A t‖ < R`. The proof extends the field to the
whole space (`tubeExt`) and uses a continuity argument (`bootstrap_of_continuousOn`); the
constants are those of the global case.

`IsDLRASolution.norm_sub_truncation_le_integral_of_gap` in [`LeanDLRA/DLRA/QuasiOptimalityGap.lean`, lines 74–84](../LeanDLRA/DLRA/QuasiOptimalityGap.lean#L74-L84):

```lean
theorem IsDLRASolution.norm_sub_truncation_le_integral_of_gap {r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Y : ℝ → Matrix m n ℝ} {a b L μ ρ δ : ℝ}
    (hY : IsDLRASolution r F Y a b) (hρ : 0 < ρ) (hL : 0 ≤ L) (hF : IsLipschitzField F L)
    (hA : ODESolution F A a b) (hμ : ∀ t ∈ Ico a b, ‖F t (A t)‖ ≤ μ)
    (hgap : ∀ t ∈ Icc a b, ρ ≤ (toEuclideanLin (A t)).singularValues (r - 1) -
      (toEuclideanLin (A t)).singularValues r)
    (hd : ∀ t ∈ Icc a b, ‖truncation (A t) r - A t‖ ≤ ρ / 4)
    (hδ : ‖Y a - truncation (A a) r‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖Y t - truncation (A t) r‖ ≤
      Real.exp ((L + 6 * μ / ρ) * (t - a)) *
        (δ + (L + 4 * μ / ρ) * ∫ s in a..t, ‖truncation (A s) r - A s‖)
```

The curve `X` is the truncated singular value decomposition of the exact solution,
`X t = truncation (A t) r`, and the hypotheses on `X` are replaced by a gap
`ρ ≤ σ_{r-1}(A t) - σ_r(A t)` along the solution. Under the gap the truncation is
differentiable (section 2.7), so `t ↦ truncation (A t) r` has right derivatives; it is a best
approximation (section 2.2), and `σ_{r-1}(truncation (A t) r) ≥ ρ` (Weyl). The variant on a tube
is `IsDLRASolution.norm_sub_truncation_le_integral_of_gap_of_isLipschitzOnTube`.

`IsDLRASolution.norm_sub_le_integral_of_margin` in [`LeanDLRA/DLRA/QuasiOptimalityMargin.lean`, lines 284–295](../LeanDLRA/DLRA/QuasiOptimalityMargin.lean#L284-L295):

```lean
theorem IsDLRASolution.norm_sub_le_integral_of_margin {r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A X X' Y : ℝ → Matrix m n ℝ} {a b L μ ρ θ δ : ℝ}
    (hY : IsDLRASolution r F Y a b) (hρ : 0 < ρ) (hL : 0 ≤ L) (hF : IsLipschitzField F L)
    (hA : ODESolution F A a b) (hμ : ∀ t ∈ Ico a b, ‖F t (A t)‖ ≤ μ)
    (hXc : ContinuousOn X (Icc a b)) (hX : ∀ t ∈ Ico a b, HasDerivWithinAt X (X' t) (Ici t) t)
    (hXr : ∀ t ∈ Icc a b, (X t).rank = r)
    (hσ : ∀ t ∈ Icc a b, ρ ≤ (toEuclideanLin (X t)).singularValues (r - 1))
    (hopt : ∀ t ∈ Icc a b, tangentProjAt (X t) (A t - X t) = 0) (hθ : 2 * θ < 1)
    (hd : ∀ t ∈ Icc a b, ‖X t - A t‖ ≤ θ * ρ) (hδ : ‖Y a - X a‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖Y t - X t‖ ≤
      Real.exp ((L + 2 * μ / ρ + 2 * μ / ((1 - 2 * θ) * ρ)) * (t - a)) *
        (δ + (L + 2 * μ / ((1 - 2 * θ) * ρ)) * ∫ s in a..t, ‖X s - A s‖)
```

The margin `‖X t - A t‖ ≤ ρ / 4` of the first theorem is used once in its proof, to absorb the
differentiated first-order condition into the left-hand side of `‖X'‖ ≤ ‖P(X) A'‖ +
‖P(X) (A' - X')‖`. The theorem above replaces it by `‖X t - A t‖ ≤ θ ρ` with any `θ < 1 / 2`
(`hθ`, `hd`). Then `‖X'‖ ≤ μ / (1 - 2 θ)`
(`norm_le_div_of_tangentProjAt_sub_eq_zero`), and with `κ = 2 μ / ((1 - 2 θ) ρ)` the bound is

`‖Y t - X t‖ ≤ e^{(L + 2 μ/ρ + κ)(t - a)} (δ + (L + κ) ∫ₐᵗ ‖X s - A s‖ ds)`.

For `θ = 1 / 4` these are the constants of the first theorem of this section, and they are smaller
for `θ < 1 / 4`; the `example`s at the end of the file restate `dlra_norm_sub_le_integral` and
`IsDLRASolution.norm_sub_le_integral` and prove them from this theorem with `θ = 1 / 4`. What is
not shown in this theorem: it stops at `θ < 1 / 2`, since at `θ = 1 / 2` the absorbed inequality
says nothing. It uses the constant `2` of section 2.4; with the constant `1` of the same section
the margin reaches every `θ < 1`, as follows.

**Margins below `ρ`.** With the constant `1` of section 2.4 in place of the `2`, the same
argument works for every margin `θ < 1`. The file [`DLRA/QuasiOptimalityNormal.lean`](../LeanDLRA/DLRA/QuasiOptimalityNormal.lean)
differentiates the first-order condition with the constant `1`,
`‖P(X) (Ȧ - Ẋ)‖ ≤ ρ⁻¹ ‖Ẋ‖ ‖A - X‖` (`norm_tangentProjAt_sub_le_inv_mul_of_hasDerivWithinAt`),
which gives `‖Ẋ‖ ≤ μ / (1 - θ)` under `‖X - A‖ ≤ θ ρ`
(`norm_le_div_one_sub_of_tangentProjAt_sub_eq_zero`). The theorem:

`IsDLRASolution.norm_sub_le_integral_of_margin_lt_one` in [`LeanDLRA/DLRA/QuasiOptimalityNormal.lean`, lines 315–326](../LeanDLRA/DLRA/QuasiOptimalityNormal.lean#L315-L326):

```lean
theorem IsDLRASolution.norm_sub_le_integral_of_margin_lt_one {r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A X X' Y : ℝ → Matrix m n ℝ} {a b L μ ρ θ δ : ℝ}
    (hY : IsDLRASolution r F Y a b) (hρ : 0 < ρ) (hL : 0 ≤ L) (hF : IsLipschitzField F L)
    (hA : ODESolution F A a b) (hμ : ∀ t ∈ Ico a b, ‖F t (A t)‖ ≤ μ)
    (hXc : ContinuousOn X (Icc a b)) (hX : ∀ t ∈ Ico a b, HasDerivWithinAt X (X' t) (Ici t) t)
    (hXr : ∀ t ∈ Icc a b, (X t).rank = r)
    (hσ : ∀ t ∈ Icc a b, ρ ≤ (toEuclideanLin (X t)).singularValues (r - 1))
    (hopt : ∀ t ∈ Icc a b, tangentProjAt (X t) (A t - X t) = 0) (hθ : θ < 1)
    (hd : ∀ t ∈ Icc a b, ‖X t - A t‖ ≤ θ * ρ) (hδ : ‖Y a - X a‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖Y t - X t‖ ≤
      Real.exp ((L + μ / ρ + μ / ((1 - θ) * ρ)) * (t - a)) *
        (δ + (L + μ / ((1 - θ) * ρ)) * ∫ s in a..t, ‖X s - A s‖)
```

The hypotheses are those of `IsDLRASolution.norm_sub_le_integral_of_margin`, with `hθ : θ < 1` in
place of `2 θ < 1`. With `κ = μ / ((1 - θ) ρ)` the bound is

`‖Y t - X t‖ ≤ e^{(L + μ/ρ + κ)(t - a)} (δ + (L + κ) ∫ₐᵗ ‖X s - A s‖ ds)`.

For `2 θ < 1` both constants are at most those of section 3.7 above (the file restates
`dlra_norm_sub_le_integral_of_margin` and proves it from this theorem in an `example`); for
`θ = 1 / 4` they are `L + 7 μ / (3 ρ)` and `L + 4 μ / (3 ρ)` in place of `L + 6 μ / ρ` and
`L + 4 μ / ρ`. The version for `Y` as a solution of `Ẏ = P(Y) F(t, Y)` with factors
(`dlra_norm_sub_le_integral_of_margin_lt_one`) is in the same file. What is not shown: the
argument stops at `θ < 1`, since at `θ = 1` the inequality `(1 - θ) ‖Ẋ‖ ≤ μ` says nothing. The
module docstring says that the bound `‖Ẋ‖ ≤ μ / (1 - θ)` cannot be improved for any `θ < 1`, with
a family of curves in `ℝ²` that is not formalized in the core; nothing is claimed on the
optimality of the two constants of the theorem. The `example`s of the file show the hypotheses
at the margin `θ = 3 / 4` with `A ≠ X`.

**The other forms of the theorem.** The file [`DLRA/QuasiOptimalitySharp.lean`](../LeanDLRA/DLRA/QuasiOptimalitySharp.lean) carries
the bound with the margin `θ ρ`, `θ < 1`, to the forms that section 3.7 has with the margin
`ρ / 4`: the bound for the error against `A`
(`dlra_norm_sub_le_add_integral_of_margin_lt_one`), a curve `X` of best approximations of rank at
most `r` (`IsDLRASolution.norm_sub_le_integral_of_forall_norm_sub_le_of_margin_lt_one`), a field
that is Lipschitz on a tube only
(`IsDLRASolution.norm_sub_lt_of_isLipschitzOnTube_of_margin_lt_one`,
`IsDLRASolution.norm_sub_le_integral_of_isLipschitzOnTube_of_margin_lt_one`,
`IsDLRASolution.norm_sub_le_integral_of_forall_norm_sub_le_of_isLipschitzOnTube_of_lt_one`), and
the truncated singular value decomposition under a gap:

`IsDLRASolution.norm_sub_truncation_le_integral_of_gap_of_margin_lt_one` in [`LeanDLRA/DLRA/QuasiOptimalitySharp.lean`, lines 282–292](../LeanDLRA/DLRA/QuasiOptimalitySharp.lean#L282-L292):

```lean
theorem IsDLRASolution.norm_sub_truncation_le_integral_of_gap_of_margin_lt_one {r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Y : ℝ → Matrix m n ℝ} {a b L μ ρ θ δ : ℝ}
    (hY : IsDLRASolution r F Y a b) (hρ : 0 < ρ) (hL : 0 ≤ L) (hF : IsLipschitzField F L)
    (hA : ODESolution F A a b) (hμ : ∀ t ∈ Ico a b, ‖F t (A t)‖ ≤ μ)
    (hgap : ∀ t ∈ Icc a b, ρ ≤ (toEuclideanLin (A t)).singularValues (r - 1) -
      (toEuclideanLin (A t)).singularValues r) (hθ : θ < 1)
    (hd : ∀ t ∈ Icc a b, ‖truncation (A t) r - A t‖ ≤ θ * ρ)
    (hδ : ‖Y a - truncation (A a) r‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖Y t - truncation (A t) r‖ ≤
      Real.exp ((L + μ / ρ + μ / ((1 - θ) * ρ)) * (t - a)) *
        (δ + (L + μ / ((1 - θ) * ρ)) * ∫ s in a..t, ‖truncation (A s) r - A s‖)
```

Here `X t = truncation (A t) r`, the gap condition `ρ ≤ σ_{r-1}(A t) - σ_r(A t)` is that of
`IsDLRASolution.norm_sub_truncation_le_integral_of_gap`, the margin is
`‖truncation (A t) r - A t‖ ≤ θ ρ`, and the constants are those of the previous theorem. The
variant on a tube is
`IsDLRASolution.norm_sub_truncation_le_integral_of_gap_of_isLipschitzOnTube_of_lt_one`.
The file also has the Lipschitz constant of the projected field:

`norm_tangentProjAt_field_sub_le_inv_mul` in [`LeanDLRA/DLRA/QuasiOptimalitySharp.lean`, lines 327–331](../LeanDLRA/DLRA/QuasiOptimalitySharp.lean#L327-L331):

```lean
theorem norm_tangentProjAt_field_sub_le_inv_mul {r : ℕ} {F : ℝ → Matrix m n ℝ → Matrix m n ℝ}
    {L B : ℝ} (hF : IsLipschitzField F L) (hB : IsBoundedField F B) {X Y : Matrix m n ℝ}
    (hX : X.rank = r) (hY : Y.rank = r) {ρ : ℝ} (hρ : 0 < ρ)
    (hσ : ρ ≤ (toEuclideanLin X).singularValues (r - 1)) (t : ℝ) :
    ‖tangentProjAt Y (F t Y) - tangentProjAt X (F t X)‖ ≤ (ρ⁻¹ * B + L) * ‖Y - X‖
```

For `F` that is `L`-Lipschitz and bounded by `B` (`hF`, `hB`) and `X`, `Y` of rank `r` with
`ρ ≤ σ_{r-1}(X)` the projected field `Y ↦ P(Y) F(t, Y)` is Lipschitz with the constant
`B / ρ + L`, in place of `2 B / ρ + L`. The `example`s of the file restate the theorems of the
files of the margin `ρ / 4` and prove them from the theorems of this file with `θ = 1 / 4`.

**The truncated singular value decomposition has rank `r`.** The theorems for
`X t = truncation (A t) r` need that `X t` has rank `r` and that `ρ ≤ σ_{r-1}(X t)` when
`ρ ≤ σ_{r-1}(A t)`. The file [`DLRA/QuasiOptimality.lean`](../LeanDLRA/DLRA/QuasiOptimality.lean) has these as lemmas, with a
factorization of the truncation:

`EckartYoung.exists_truncation_eq_mul_diagonal_mul_transpose` in [`LeanDLRA/DLRA/QuasiOptimality.lean`, lines 450–453](../LeanDLRA/DLRA/QuasiOptimality.lean#L450-L453):

```lean
theorem EckartYoung.exists_truncation_eq_mul_diagonal_mul_transpose {r : ℕ} {A : Matrix m n ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) (hσ : ρ ≤ (toEuclideanLin A).singularValues (r - 1)) :
    ∃ (U : Matrix m (Fin r) ℝ) (V : Matrix n (Fin r) ℝ) (σ : Fin r → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, ρ ≤ σ i) ∧ truncation A r = U * diagonal σ * Vᵀ
```

`EckartYoung.rank_truncation_of_le_singularValues` in [`LeanDLRA/DLRA/QuasiOptimality.lean`, lines 513–515](../LeanDLRA/DLRA/QuasiOptimality.lean#L513-L515):

```lean
theorem EckartYoung.rank_truncation_of_le_singularValues {r : ℕ} {A : Matrix m n ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hσ : ρ ≤ (toEuclideanLin A).singularValues (r - 1)) :
    (truncation A r).rank = r
```

`EckartYoung.le_singularValues_truncation` in [`LeanDLRA/DLRA/QuasiOptimality.lean`, lines 524–526](../LeanDLRA/DLRA/QuasiOptimality.lean#L524-L526):

```lean
theorem EckartYoung.le_singularValues_truncation {r : ℕ} (hr : 0 < r) {A : Matrix m n ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hσ : ρ ≤ (toEuclideanLin A).singularValues (r - 1)) :
    ρ ≤ (toEuclideanLin (truncation A r)).singularValues (r - 1)
```

If the `r`-th singular value of `A` is at least `ρ > 0`, then `truncation A r` is `U diag(σ) Vᵀ`
with `r` orthonormal columns of `U` and of `V` and `σ i ≥ ρ`; hence it has rank `r` (and not only
at most `r`, `EckartYoung.rank_truncation_le`), and its `r`-th singular value is at least `ρ`
(for `0 < r`).

**The truncated singular value decomposition with the margin `θ ρ`.** For the case
`F(t, Y) = Ȧ(t)`, `X t = truncation (A t) r` of section 3.4 the file
[`DLRA/QuasiOptimalityTruncation.lean`](../LeanDLRA/DLRA/QuasiOptimalityTruncation.lean) has the bound for every `θ < 1`, and the
corollary with the margin `ρ / 2`:

`dlra_norm_sub_truncation_le_integral_of_margin_lt_one` in [`LeanDLRA/DLRA/QuasiOptimalityTruncation.lean`, lines 62–74](../LeanDLRA/DLRA/QuasiOptimalityTruncation.lean#L62-L74):

```lean
theorem dlra_norm_sub_truncation_le_integral_of_margin_lt_one {r : ℕ} (hr : 0 < r)
    {A A' X X' Y : ℝ → Matrix m n ℝ} {T μ ρ θ : ℝ} (hρ : 0 < ρ)
    (hA : ∀ t ∈ Icc 0 T, HasDerivAt A (A' t) t)
    (hμ : ∀ t ∈ Icc 0 T, ‖A' t‖ ≤ μ) (hXbest : ∀ t ∈ Icc 0 T, X t = truncation (A t) r)
    (hX : ∀ t ∈ Icc 0 T, HasDerivAt X (X' t) t)
    (hσ : ∀ t ∈ Icc 0 T, ρ ≤ (toEuclideanLin (A t)).singularValues (r - 1)) (hθ : θ < 1)
    (hd : ∀ t ∈ Icc 0 T, ‖X t - A t‖ ≤ θ * ρ)
    {U : ℝ → Matrix m (Fin r) ℝ} {S : ℝ → Matrix (Fin r) (Fin r) ℝ} {V : ℝ → Matrix n (Fin r) ℝ}
    (hUV : ∀ t ∈ Icc 0 T, (U t)ᵀ * U t = 1 ∧ (V t)ᵀ * V t = 1 ∧ Y t = U t * S t * (V t)ᵀ)
    (hY : ODESolution (fun t _ => tangentProj (U t) (V t) (A' t)) Y 0 T) (hY₀ : Y 0 = X 0) :
    ∀ t ∈ Icc 0 T, ‖Y t - X t‖ ≤
      μ / ((1 - θ) * ρ) * Real.exp ((μ / ρ + μ / ((1 - θ) * ρ)) * t) *
        ∫ s in (0 : ℝ)..t, ‖X s - A s‖
```

`dlra_norm_sub_truncation_le_integral_of_norm_sub_le_half` in [`LeanDLRA/DLRA/QuasiOptimalityTruncation.lean`, lines 105–116](../LeanDLRA/DLRA/QuasiOptimalityTruncation.lean#L105-L116):

```lean
theorem dlra_norm_sub_truncation_le_integral_of_norm_sub_le_half {r : ℕ} (hr : 0 < r)
    {A A' X X' Y : ℝ → Matrix m n ℝ} {T μ ρ : ℝ} (hρ : 0 < ρ)
    (hA : ∀ t ∈ Icc 0 T, HasDerivAt A (A' t) t)
    (hμ : ∀ t ∈ Icc 0 T, ‖A' t‖ ≤ μ) (hXbest : ∀ t ∈ Icc 0 T, X t = truncation (A t) r)
    (hX : ∀ t ∈ Icc 0 T, HasDerivAt X (X' t) t)
    (hσ : ∀ t ∈ Icc 0 T, ρ ≤ (toEuclideanLin (A t)).singularValues (r - 1))
    (hd : ∀ t ∈ Icc 0 T, ‖X t - A t‖ ≤ ρ / 2)
    {U : ℝ → Matrix m (Fin r) ℝ} {S : ℝ → Matrix (Fin r) (Fin r) ℝ} {V : ℝ → Matrix n (Fin r) ℝ}
    (hUV : ∀ t ∈ Icc 0 T, (U t)ᵀ * U t = 1 ∧ (V t)ᵀ * V t = 1 ∧ Y t = U t * S t * (V t)ᵀ)
    (hY : ODESolution (fun t _ => tangentProj (U t) (V t) (A' t)) Y 0 T) (hY₀ : Y 0 = X 0) :
    ∀ t ∈ Icc 0 T, ‖Y t - X t‖ ≤
      2 * μ / ρ * Real.exp (3 * μ / ρ * t) * ∫ s in (0 : ℝ)..t, ‖X s - A s‖
```

The hypotheses are those of `dlra_norm_sub_truncation_le_integral` of section 3.4 with the
margin `‖X t - A t‖ ≤ θ ρ` in place of `ρ / 16`. With `κ = μ / ((1 - θ) ρ)` the bound is
`‖Y t - X t‖ ≤ κ e^{(μ/ρ + κ) t} ∫₀ᵗ ‖X s - A s‖ ds`; for `θ = 1 / 2` the factor is
`2 μ / ρ` and the exponent `3 μ / ρ`. Under the recorded margin `ρ / 16` the theorem of
section 3.4 has the factor `2 β = 16 μ / ρ` and the exponent `β = 8 μ / ρ`; the corollary has
a weaker hypothesis (`ρ / 2` in place of `ρ / 16`) and the smaller constants `2 μ / ρ` and
`3 μ / ρ`. The `example`s of the file prove `dlra_norm_sub_truncation_le_integral` and the
recorded matrix form of the quasi-optimality theorem from the corollary, and show the
hypotheses for a curve with `A ≠ X`. Nothing is claimed on the optimality of the constants.

**The spectral norm of the tail.** In the theorems above the tail `A - X` enters through its
Frobenius norm, in the margin and in the integrand. The file
[`DLRA/QuasiOptimalitySpectral.lean`](../LeanDLRA/DLRA/QuasiOptimalitySpectral.lean) uses the spectral norm `‖A - X‖₂ = specNorm`
where the differentiated first-order condition allows it, by means of the bounds of
section 2.4 on normal vectors with `‖N‖₂`:

`norm_le_div_one_sub_of_specNorm_sub_le` in [`LeanDLRA/DLRA/QuasiOptimalitySpectral.lean`, lines 163–169](../LeanDLRA/DLRA/QuasiOptimalitySpectral.lean#L163-L169):

```lean
theorem norm_le_div_one_sub_of_specNorm_sub_le {r : ℕ} {A X : ℝ → Matrix m n ℝ}
    {A' X' : Matrix m n ℝ} {s : Set ℝ} {t ρ μ θ : ℝ} (hA : HasDerivWithinAt A A' s t)
    (hX : HasDerivWithinAt X X' s t) (ht : t ∈ s) (hs : (𝓝[s \ {t}] t).NeBot) (hρ : 0 < ρ)
    (hrank : ∀ u ∈ s, (X u).rank = r)
    (hσ : ∀ u ∈ s, ρ ≤ (toEuclideanLin (X u)).singularValues (r - 1))
    (hopt : ∀ u ∈ s, tangentProjAt (X u) (A u - X u) = 0) (hμ : ‖A'‖ ≤ μ) (hθ : θ < 1)
    (hd : Curvature.specNorm (X t - A t) ≤ θ * ρ) : ‖X'‖ ≤ μ / (1 - θ)
```

The speed of a curve `X` of critical points (`P(X u) (A u - X u) = 0` on `s`, rank `r`,
`ρ ≤ σ_{r-1}(X u)`) with `‖Ȧ‖ ≤ μ` in the Frobenius norm is at most `μ / (1 - θ)` if
`‖X t - A t‖₂ ≤ θ ρ`, `θ < 1`. The file has the velocity bound
`‖X' - P(X t) A'‖ ≤ μ / ((1 - θ) ρ) ‖A t - X t‖₂`
(`norm_sub_tangentProjAt_le_div_one_sub_mul_specNorm`), and the quasi-optimality theorem:

`dlra_norm_sub_le_integral_of_specNorm_sub_le` in [`LeanDLRA/DLRA/QuasiOptimalitySpectral.lean`, lines 224–240](../LeanDLRA/DLRA/QuasiOptimalitySpectral.lean#L224-L240):

```lean
theorem dlra_norm_sub_le_integral_of_specNorm_sub_le {r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A X X' Y : ℝ → Matrix m n ℝ} {a b L μ ρ θ δ : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L) (hF : IsLipschitzField F L) (hA : ODESolution F A a b)
    (hμ : ∀ t ∈ Ico a b, ‖F t (A t)‖ ≤ μ) (hXc : ContinuousOn X (Icc a b))
    (hX : ∀ t ∈ Ico a b, HasDerivWithinAt X (X' t) (Ici t) t)
    (hXr : ∀ t ∈ Icc a b, (X t).rank = r)
    (hσ : ∀ t ∈ Icc a b, ρ ≤ (toEuclideanLin (X t)).singularValues (r - 1))
    (hopt : ∀ t ∈ Icc a b, tangentProjAt (X t) (A t - X t) = 0) (hθ : θ < 1)
    (hd : ∀ t ∈ Icc a b, Curvature.specNorm (X t - A t) ≤ θ * ρ)
    {U : ℝ → Matrix m (Fin r) ℝ} {S : ℝ → Matrix (Fin r) (Fin r) ℝ} {V : ℝ → Matrix n (Fin r) ℝ}
    (hUV : ∀ t ∈ Icc a b, (U t)ᵀ * U t = 1 ∧ (V t)ᵀ * V t = 1 ∧ Y t = U t * S t * (V t)ᵀ)
    (hY : ODESolution (fun t x => tangentProj (U t) (V t) (F t x)) Y a b)
    (hδ : ‖Y a - X a‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖Y t - X t‖ ≤
      Real.exp ((L + μ / ρ) * (t - a)) *
        (δ + L * (∫ s in a..t, ‖X s - A s‖) +
          μ / ((1 - θ) * ρ) * ∫ s in a..t, Curvature.specNorm (X s - A s))
```

With `κ = μ / ((1 - θ) ρ)` the bound is

`‖Y t - X t‖ ≤ e^{(L + μ/ρ)(t - a)} (δ + L ∫ₐᵗ ‖X s - A s‖ ds + κ ∫ₐᵗ ‖X s - A s‖₂ ds)`.

The exponent is `L + μ/ρ`, without the term `κ` of the theorem with the Frobenius norm. The proof
is Grönwall's inequality for `Y - X` with the splitting
`P(Y) F(Y) - Ẋ = P(Y) (F(Y) - F(A)) + (P(Y) - P(X)) F(A) + (P(X) F(A) - Ẋ)`, whose three terms are
at most `L ‖Y - A‖`, `(μ/ρ) ‖Y - X‖` (the constant `1` of section 2.4) and `κ ‖A - X‖₂`. The
Lipschitz term keeps the Frobenius norm of the tail, and `μ` bounds the field in the Frobenius
norm. The version for a DLRA solution is `IsDLRASolution.norm_sub_le_integral_of_specNorm_sub_le`.
Since `‖·‖₂ ≤ ‖·‖` the bounds of the Frobenius norm follow, and the file restates two of them in
`example`s.

For the truncated singular value decomposition the tail has a closed form,

`specNorm_sub_truncation` in [`LeanDLRA/Classical/EckartYoung.lean`, lines 547–548](../LeanDLRA/Classical/EckartYoung.lean#L547-L548):

```lean
theorem specNorm_sub_truncation (A : Matrix m n ℝ) (r : ℕ) :
    specNorm (A - truncation A r) = (toEuclideanLin A).singularValues r
```

so that the margin is a condition on the singular values, `σ_r(A t) ≤ θ ρ` with
`ρ ≤ σ_{r-1}(A t)` (singular values are indexed from zero). The theorem for `F(t, Y) = Ȧ(t)`:

`dlra_norm_sub_truncation_le_integral_of_singularValues_le` in [`LeanDLRA/DLRA/QuasiOptimalitySpectral.lean`, lines 425–437](../LeanDLRA/DLRA/QuasiOptimalitySpectral.lean#L425-L437):

```lean
theorem dlra_norm_sub_truncation_le_integral_of_singularValues_le {r : ℕ} (hr : 0 < r)
    {A A' X X' Y : ℝ → Matrix m n ℝ} {T μ ρ θ : ℝ} (hρ : 0 < ρ)
    (hA : ∀ t ∈ Icc 0 T, HasDerivAt A (A' t) t)
    (hμ : ∀ t ∈ Icc 0 T, ‖A' t‖ ≤ μ) (hXbest : ∀ t ∈ Icc 0 T, X t = truncation (A t) r)
    (hX : ∀ t ∈ Icc 0 T, HasDerivAt X (X' t) t)
    (hσ : ∀ t ∈ Icc 0 T, ρ ≤ (toEuclideanLin (A t)).singularValues (r - 1)) (hθ : θ < 1)
    (hd : ∀ t ∈ Icc 0 T, (toEuclideanLin (A t)).singularValues r ≤ θ * ρ)
    {U : ℝ → Matrix m (Fin r) ℝ} {S : ℝ → Matrix (Fin r) (Fin r) ℝ} {V : ℝ → Matrix n (Fin r) ℝ}
    (hUV : ∀ t ∈ Icc 0 T, (U t)ᵀ * U t = 1 ∧ (V t)ᵀ * V t = 1 ∧ Y t = U t * S t * (V t)ᵀ)
    (hY : ODESolution (fun t _ => tangentProj (U t) (V t) (A' t)) Y 0 T) (hY₀ : Y 0 = X 0) :
    ∀ t ∈ Icc 0 T, ‖Y t - X t‖ ≤
      μ / ((1 - θ) * ρ) * Real.exp (μ / ρ * t) *
        ∫ s in (0 : ℝ)..t, (toEuclideanLin (A s)).singularValues r
```

The hypotheses are those of `dlra_norm_sub_truncation_le_integral_of_margin_lt_one`, with the
margin `σ_r(A t) ≤ θ ρ` in place of `‖X t - A t‖ ≤ θ ρ`; the bound is
`‖Y t - X t‖ ≤ κ e^{(μ/ρ) t} ∫₀ᵗ σ_r(A s) ds`. The form with `‖X t - A t‖₂` in the margin and the
integrand is `dlra_norm_sub_truncation_le_integral_of_specNorm_sub_le`. The integral of the
singular value `σ_r` replaces the integral of the Frobenius norm `(∑_{i ≥ r} σ_i²)^{1/2}` of
section 3.4, which is at least `σ_r`; the exponent has no term `κ`.

The module docstring cites the nearest published statements. The splitting above is that of
[FepponLermusiaux2018, Theorem 32], whose constants are pointwise, whose tail is measured in the
Frobenius norm and whose exponent has the constant `2`; the bound on the principal curvatures
`σ_r(A) / σ_{r-1}(A)` in the normal direction `A - X` is [FepponLermusiaux2018, Theorem 24], and
the speed bound `‖Ẋ‖ ≤ μ / (1 - σ_r / σ_{r-1})` is the first-order perturbation bound of the
truncated singular value decomposition [FepponLermusiaux2018, Theorem 25] and
[CarrelGanderVandereycken2023, Theorem 3.8]. The constants `ρ`, `μ`, `θ` of the file are uniform
on the interval. The `example`s of the file show the hypotheses for curves with `A ≠ X`.

**The theorems side by side.** `κ₁ = 2 μ / ((1 - 2 θ) ρ)` and `κ = μ / ((1 - θ) ρ)`; `Y` is a
DLRA solution, `X` a curve of critical points, `δ` the initial error. In the first four rows the
bound is `e^{E (t - a)} (δ + C ∫ₐᵗ g)` with the exponent `E`, the factor `C` and the integrand `g`
of the table; the last five rows are the case `F(t, Y) = Ȧ(t)`, `X t = truncation (A t) r`,
`L = 0`, `δ = 0`, and the bound is `C e^{E t} ∫₀ᵗ g`.

| Theorem | Hypothesis on the tail | Factor and exponent | Integrand | File |
|---|---|---|---|---|
| `IsDLRASolution.norm_sub_le_integral` | `‖X - A‖ ≤ ρ / 4` | `L + 4 μ/ρ`; `L + 6 μ/ρ` | `‖X - A‖` | [`DLRA/QuasiOptimality.lean`](../LeanDLRA/DLRA/QuasiOptimality.lean) |
| `IsDLRASolution.norm_sub_le_integral_of_margin` | `‖X - A‖ ≤ θ ρ`, `2 θ < 1` | `L + κ₁`; `L + 2 μ/ρ + κ₁` | `‖X - A‖` | [`DLRA/QuasiOptimalityMargin.lean`](../LeanDLRA/DLRA/QuasiOptimalityMargin.lean) |
| `IsDLRASolution.norm_sub_le_integral_of_margin_lt_one` | `‖X - A‖ ≤ θ ρ`, `θ < 1` | `L + κ`; `L + μ/ρ + κ` | `‖X - A‖` | [`DLRA/QuasiOptimalityNormal.lean`](../LeanDLRA/DLRA/QuasiOptimalityNormal.lean) |
| `IsDLRASolution.norm_sub_le_integral_of_specNorm_sub_le` | `‖X - A‖₂ ≤ θ ρ`, `θ < 1` | `L` and `κ`; `L + μ/ρ` | `‖X - A‖` with `L`, `‖X - A‖₂` with `κ` | [`DLRA/QuasiOptimalitySpectral.lean`](../LeanDLRA/DLRA/QuasiOptimalitySpectral.lean) |
| `dlra_norm_sub_truncation_le_integral` | `‖X - A‖ ≤ ρ / 16` | `16 μ/ρ`; `8 μ/ρ` | `‖X - A‖` | [`DLRA/QuasiOptimality.lean`](../LeanDLRA/DLRA/QuasiOptimality.lean) |
| `dlra_norm_sub_truncation_le_integral_of_margin_lt_one` | `‖X - A‖ ≤ θ ρ`, `θ < 1` | `κ`; `μ/ρ + κ` | `‖X - A‖` | [`DLRA/QuasiOptimalityTruncation.lean`](../LeanDLRA/DLRA/QuasiOptimalityTruncation.lean) |
| `dlra_norm_sub_truncation_le_integral_of_norm_sub_le_half` | `‖X - A‖ ≤ ρ / 2` | `2 μ/ρ`; `3 μ/ρ` | `‖X - A‖` | [`DLRA/QuasiOptimalityTruncation.lean`](../LeanDLRA/DLRA/QuasiOptimalityTruncation.lean) |
| `dlra_norm_sub_truncation_le_integral_of_specNorm_sub_le` | `‖X - A‖₂ ≤ θ ρ`, `θ < 1` | `κ`; `μ / ρ` | `‖X - A‖₂` | [`DLRA/QuasiOptimalitySpectral.lean`](../LeanDLRA/DLRA/QuasiOptimalitySpectral.lean) |
| `dlra_norm_sub_truncation_le_integral_of_singularValues_le` | `σ_r(A) ≤ θ ρ`, `θ < 1` | `κ`; `μ / ρ` | `σ_r(A)` | [`DLRA/QuasiOptimalitySpectral.lean`](../LeanDLRA/DLRA/QuasiOptimalitySpectral.lean) |

In all rows `ρ` is a lower bound of `σ_{r-1}(X)` (for the truncation, of `σ_{r-1}(A)`), and `μ`
bounds `‖F(t, A t)‖` (for the truncation, `‖Ȧ‖`) in the Frobenius norm. The first four rows take a
field `F` that is `L`-Lipschitz on the whole space; the forms for a field
that is Lipschitz on a tube, for a curve of best approximations, for the error against `A` and
for the truncation under a gap are in the files named above. The factor of the fifth row is
`2 β`, `β = 8 μ / ρ`.

What is not shown. A DLRA solution `Y` is a hypothesis of all of these theorems; section 3.6
gives existence only on intervals with `B (b - a) < σ_{r-1}(Y a)`, and the two are not combined
here. The bound is quasi-optimality in the sense of the time integral of the best-approximation
error, with a factor `e^{(L + 6 μ/ρ)(t - a)}` that grows when `ρ` is small; no statement is made for
`ρ` going to zero. The module docstrings say that the constants `ρ / 4`, `6 μ / ρ`, `4 μ / ρ` are
those of their own proofs, and that a bound of this kind is in [KochLubich2007]. The tube
hypotheses are those of [ZhaoOstermannGu2021]. The theorems with a margin below `ρ` and with the
spectral norm keep the hypotheses that `X` is a curve of critical points with `σ_{r-1}(X) ≥ ρ`
and that the margin holds on the whole interval; they say nothing for a margin `θ ≥ 1`, and the
table above lists the constants of the proofs, not optimal ones. The growth rates in which the
velocity enters through its normal component only are in section 3.8.

### 3.8 Quasi-optimality with the normal velocity as growth rate

In the bounds of section 3.7 the growth rate is `L + μ/ρ`, where `μ` bounds the whole velocity
`‖F(t, A t)‖` of the exact solution. The files of this section bound the error `‖Y - X‖` of a
DLRA solution `Y` against a curve `X` of rank-`r` matrices with a rate in which the velocity
enters at leading order only through its component `ν ≥ ‖(1 - P(X)) F(t, A t)‖` normal to the
manifold at `X`; the whole velocity is multiplied by the radius `ε < ρ` of a tube around `X`
that contains `Y`. All norms are Frobenius norms except where `‖·‖₂` or `specNorm` is written.

**The rate `L + ν/ρ + ν/(ρ - ε) + μ ε/ρ²`.** The file
[`DLRA/QuasiOptimalityNormalVelocity.lean`](../LeanDLRA/DLRA/QuasiOptimalityNormalVelocity.lean) pairs the two tangent projectors with the
error. For `X`, `Y` of rank `r` with `ρ ≤ σ_{r-1}(X)`, `ρ' ≤ σ_{r-1}(Y)`:

`inner_sub_tangentProjAt_sub_le_norm_sq_mul` in [`LeanDLRA/DLRA/QuasiOptimalityNormalVelocity.lean`, lines 103–108](../LeanDLRA/DLRA/QuasiOptimalityNormalVelocity.lean#L103-L108):

```lean
theorem inner_sub_tangentProjAt_sub_le_norm_sq_mul {r : ℕ} {X Y : Matrix m n ℝ}
    (hX : X.rank = r) (hY : Y.rank = r) {ρ ρ' : ℝ} (hρ : 0 < ρ)
    (hσ : ρ ≤ (toEuclideanLin X).singularValues (r - 1)) (hρ' : 0 < ρ')
    (hσ' : ρ' ≤ (toEuclideanLin Y).singularValues (r - 1)) (Z : Matrix m n ℝ) :
    ⟪Y - X, tangentProjAt Y Z - tangentProjAt X Z⟫ ≤
      (ρ⁻¹ * ‖Z - tangentProjAt Y Z‖ + ρ'⁻¹ * ‖Z - tangentProjAt X Z‖) * ‖Y - X‖ ^ 2
```

Only the component of `Ẏ - Ẋ` along `Y - X` changes `‖Y - X‖`, so the term
`(P(Y) - P(X)) F(t, A t)` enters through its inner product with `Y - X`, which is the sum of two
inner products of normal components; the normal components `(1 - P(Y)) X` and `(1 - P(X)) Y` are
of second order in `‖Y - X‖` (section 2.4). The theorem for a solution that is not assumed to
stay in the tube: the bound itself has to stay below `ε`.

`IsDLRASolution.norm_sub_le_integral_exp_integral_of_integral_lt` in [`LeanDLRA/DLRA/QuasiOptimalityNormalVelocity.lean`, lines 315–341](../LeanDLRA/DLRA/QuasiOptimalityNormalVelocity.lean#L315-L341):

```lean
theorem IsDLRASolution.norm_sub_le_integral_exp_integral_of_integral_lt {r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A X X' Y : ℝ → Matrix m n ℝ}
    {ρ μ ν d ε : ℝ → ℝ} {a b L δ : ℝ} (hY : IsDLRASolution r F Y a b) (hL : 0 ≤ L)
    (hF : IsLipschitzField F L) (hAc : ContinuousOn A (Icc a b))
    (hρc : ContinuousOn ρ (Icc a b)) (hμc : ContinuousOn μ (Icc a b))
    (hνc : ContinuousOn ν (Icc a b)) (hdc : ContinuousOn d (Icc a b))
    (hεc : ContinuousOn ε (Icc a b)) (hXc : ContinuousOn X (Icc a b))
    (hX : ∀ t ∈ Ico a b, HasDerivWithinAt X (X' t) (Ici t) t)
    (hXr : ∀ t ∈ Icc a b, (X t).rank = r)
    (hσ : ∀ t ∈ Icc a b, ρ t ≤ (toEuclideanLin (X t)).singularValues (r - 1))
    (hμ : ∀ t ∈ Ico a b, ‖F t (A t)‖ ≤ μ t)
    (hν : ∀ t ∈ Ico a b, ‖F t (A t) - tangentProjAt (X t) (F t (A t))‖ ≤ ν t)
    (hd : ∀ t ∈ Ico a b, ‖tangentProjAt (X t) (F t (A t)) - X' t‖ ≤ d t)
    (hε0 : ∀ t ∈ Icc a b, 0 ≤ ε t) (hερ : ∀ t ∈ Icc a b, ε t < ρ t)
    (hδ : ‖Y a - X a‖ ≤ δ)
    (hB : ∀ t ∈ Icc a b,
      Real.exp (∫ u in a..t,
        (L + ν u / ρ u + ν u / (ρ u - ε u) + μ u * ε u / ρ u ^ 2)) * δ +
        ∫ s in a..t, Real.exp (∫ u in s..t,
          (L + ν u / ρ u + ν u / (ρ u - ε u) + μ u * ε u / ρ u ^ 2)) *
          (L * ‖X s - A s‖ + d s) < ε t) :
    ∀ t ∈ Icc a b, ‖Y t - X t‖ ≤
      Real.exp (∫ u in a..t,
        (L + ν u / ρ u + ν u / (ρ u - ε u) + μ u * ε u / ρ u ^ 2)) * δ +
        ∫ s in a..t, Real.exp (∫ u in s..t,
          (L + ν u / ρ u + ν u / (ρ u - ε u) + μ u * ε u / ρ u ^ 2)) *
          (L * ‖X s - A s‖ + d s)
```

The curve `X` is any differentiable curve of rank-`r` matrices: it need not consist of critical
points of the distance to `A`, and `A` need not solve the differential equation; both enter
through the defect `d ≥ ‖P(X) F(t, A t) - Ẋ‖` and through `‖X - A‖`. The module docstring names
the Weingarten map of [FepponLermusiaux2018, Proposition 22] as the growth generator at leading
order. For `X t = truncation (A t) r` under the gap `σ_r(A t) < σ_{r-1}(A t)`, with
`ρ = σ_{r-1}(A t)` and the defect bound `μ σ_r/(σ_{r-1} - σ_r)`:

`IsDLRASolution.norm_sub_truncation_le_integral_exp_integral_of_integral_lt` in [`LeanDLRA/DLRA/QuasiOptimalityNormalVelocity.lean`, lines 379–415](../LeanDLRA/DLRA/QuasiOptimalityNormalVelocity.lean#L379-L415):

```lean
theorem IsDLRASolution.norm_sub_truncation_le_integral_exp_integral_of_integral_lt {r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Y : ℝ → Matrix m n ℝ} {μ ν ε : ℝ → ℝ}
    {a b L δ : ℝ} (hY : IsDLRASolution r F Y a b) (hL : 0 ≤ L) (hF : IsLipschitzField F L)
    (hA : ODESolution F A a b) (hμc : ContinuousOn μ (Icc a b))
    (hνc : ContinuousOn ν (Icc a b)) (hεc : ContinuousOn ε (Icc a b))
    (hμ : ∀ t ∈ Ico a b, ‖F t (A t)‖ ≤ μ t)
    (hν : ∀ t ∈ Ico a b,
      ‖F t (A t) - tangentProjAt (truncation (A t) r) (F t (A t))‖ ≤ ν t)
    (hgap : ∀ t ∈ Icc a b, (toEuclideanLin (A t)).singularValues r <
      (toEuclideanLin (A t)).singularValues (r - 1))
    (hε0 : ∀ t ∈ Icc a b, 0 ≤ ε t)
    (hερ : ∀ t ∈ Icc a b, ε t < (toEuclideanLin (A t)).singularValues (r - 1))
    (hδ : ‖Y a - truncation (A a) r‖ ≤ δ)
    (hB : ∀ t ∈ Icc a b,
      Real.exp (∫ u in a..t, (L + ν u / (toEuclideanLin (A u)).singularValues (r - 1) +
        ν u / ((toEuclideanLin (A u)).singularValues (r - 1) - ε u) +
        μ u * ε u / (toEuclideanLin (A u)).singularValues (r - 1) ^ 2)) * δ +
        ∫ s in a..t, Real.exp (∫ u in s..t,
          (L + ν u / (toEuclideanLin (A u)).singularValues (r - 1) +
          ν u / ((toEuclideanLin (A u)).singularValues (r - 1) - ε u) +
          μ u * ε u / (toEuclideanLin (A u)).singularValues (r - 1) ^ 2)) *
          (L * ‖truncation (A s) r - A s‖ +
            μ s / ((toEuclideanLin (A s)).singularValues (r - 1) -
              (toEuclideanLin (A s)).singularValues r) *
              (toEuclideanLin (A s)).singularValues r) < ε t) :
    ∀ t ∈ Icc a b, ‖Y t - truncation (A t) r‖ ≤
      Real.exp (∫ u in a..t, (L + ν u / (toEuclideanLin (A u)).singularValues (r - 1) +
        ν u / ((toEuclideanLin (A u)).singularValues (r - 1) - ε u) +
        μ u * ε u / (toEuclideanLin (A u)).singularValues (r - 1) ^ 2)) * δ +
        ∫ s in a..t, Real.exp (∫ u in s..t,
          (L + ν u / (toEuclideanLin (A u)).singularValues (r - 1) +
          ν u / ((toEuclideanLin (A u)).singularValues (r - 1) - ε u) +
          μ u * ε u / (toEuclideanLin (A u)).singularValues (r - 1) ^ 2)) *
          (L * ‖truncation (A s) r - A s‖ +
            μ s / ((toEuclideanLin (A s)).singularValues (r - 1) -
              (toEuclideanLin (A s)).singularValues r) *
              (toEuclideanLin (A s)).singularValues r)
```

**The defect of the truncation.** Let `X` be a curve of critical points (`P(X)(A - X) = 0`, the
truncated singular value decomposition is one) with tail `R = A - X`, `τ = ‖R‖₂ < ρ ≤ σ_{r-1}(X)`.
With the Moore–Penrose inverse `X⁺` and `W(Z) = (X⁺)ᵀ Zᵀ R + R Zᵀ (X⁺)ᵀ` the file
[`DLRA/QuasiOptimalityDefect.lean`](../LeanDLRA/DLRA/QuasiOptimalityDefect.lean) gives the defect in closed form,

`tangentProjAt_sub_eq_neg_pinv_transpose_mul_add_of_hasDerivWithinAt` in [`LeanDLRA/DLRA/QuasiOptimalityDefect.lean`, lines 276–281](../LeanDLRA/DLRA/QuasiOptimalityDefect.lean#L276-L281):

```lean
theorem tangentProjAt_sub_eq_neg_pinv_transpose_mul_add_of_hasDerivWithinAt
    {A X : ℝ → Matrix m n ℝ} {A' X' : Matrix m n ℝ} {s : Set ℝ} {t : ℝ}
    (hA : HasDerivWithinAt A A' s t) (hX : HasDerivWithinAt X X' s t) (ht : t ∈ s)
    (hs : (𝓝[s \ {t}] t).NeBot) (hopt : ∀ u ∈ s, tangentProjAt (X u) (A u - X u) = 0) :
    tangentProjAt (X t) (A' - X') =
      -((X t).pinvᵀ * X'ᵀ * (A t - X t) + (A t - X t) * X'ᵀ * (X t).pinvᵀ)
```

that is, `P(X)(Ȧ - Ẋ) = -W(Ẋ)`, and bounds it from both sides by `W(Ȧ)`:

`norm_sub_tangentProjAt_le_div_sub_mul_norm_pinv_transpose_mul_add` in [`LeanDLRA/DLRA/QuasiOptimalityDefect.lean`, lines 392–401](../LeanDLRA/DLRA/QuasiOptimalityDefect.lean#L392-L401):

```lean
theorem norm_sub_tangentProjAt_le_div_sub_mul_norm_pinv_transpose_mul_add {r : ℕ}
    {A X : ℝ → Matrix m n ℝ} {A' X' : Matrix m n ℝ} {s : Set ℝ} {t ρ₀ ρ : ℝ}
    (hA : HasDerivWithinAt A A' s t) (hX : HasDerivWithinAt X X' s t) (ht : t ∈ s)
    (hs : (𝓝[s \ {t}] t).NeBot) (hρ₀ : 0 < ρ₀) (hrank : ∀ u ∈ s, (X u).rank = r)
    (hσ₀ : ∀ u ∈ s, ρ₀ ≤ (toEuclideanLin (X u)).singularValues (r - 1))
    (hσ : ρ ≤ (toEuclideanLin (X t)).singularValues (r - 1))
    (hopt : ∀ u ∈ s, tangentProjAt (X u) (A u - X u) = 0)
    (hd : Curvature.specNorm (X t - A t) < ρ) :
    ‖X' - tangentProjAt (X t) A'‖ ≤ ρ / (ρ - Curvature.specNorm (X t - A t)) *
      ‖(X t).pinvᵀ * A'ᵀ * (A t - X t) + (A t - X t) * A'ᵀ * (X t).pinvᵀ‖
```

`norm_pinv_transpose_mul_add_le_one_add_mul_norm_sub_tangentProjAt` in [`LeanDLRA/DLRA/QuasiOptimalityDefect.lean`, lines 427–435](../LeanDLRA/DLRA/QuasiOptimalityDefect.lean#L427-L435):

```lean
theorem norm_pinv_transpose_mul_add_le_one_add_mul_norm_sub_tangentProjAt {r : ℕ}
    {A X : ℝ → Matrix m n ℝ} {A' X' : Matrix m n ℝ} {s : Set ℝ} {t ρ₀ ρ : ℝ}
    (hA : HasDerivWithinAt A A' s t) (hX : HasDerivWithinAt X X' s t) (ht : t ∈ s)
    (hs : (𝓝[s \ {t}] t).NeBot) (hρ₀ : 0 < ρ₀) (hrank : ∀ u ∈ s, (X u).rank = r)
    (hσ₀ : ∀ u ∈ s, ρ₀ ≤ (toEuclideanLin (X u)).singularValues (r - 1)) (hρ : 0 < ρ)
    (hσ : ρ ≤ (toEuclideanLin (X t)).singularValues (r - 1))
    (hopt : ∀ u ∈ s, tangentProjAt (X u) (A u - X u) = 0) :
    ‖(X t).pinvᵀ * A'ᵀ * (A t - X t) + (A t - X t) * A'ᵀ * (X t).pinvᵀ‖ ≤
      (1 + ρ⁻¹ * Curvature.specNorm (X t - A t)) * ‖X' - tangentProjAt (X t) A'‖
```

The two bounds differ by the factor `(ρ + τ)/(ρ - τ)`. `W(Z)` sees only the two mixed blocks
`Pu Z (1 - Pv)` and `(1 - Pu) Z Pv` of `Z` (`Pu`, `Pv` the projectors onto the column and the row
space of `X`), so `‖P(X) Ȧ - Ẋ‖ ≤ μ τ/(ρ - τ)` holds with `μ` a bound of the mixed blocks of `Ȧ`
only. The quasi-optimality theorem against the truncation, with the source
`ρ/(ρ - τ) ω s`, `ω ≥ ‖W(F(t, A t))‖`, in place of `μ σ_r/(σ_{r-1} - σ_r)`:

`IsDLRASolution.norm_sub_truncation_le_integral_exp_integral_of_norm_pinv_le` in [`LeanDLRA/DLRA/QuasiOptimalityDefect.lean`, lines 607–646](../LeanDLRA/DLRA/QuasiOptimalityDefect.lean#L607-L646):

```lean
theorem IsDLRASolution.norm_sub_truncation_le_integral_exp_integral_of_norm_pinv_le {r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Y : ℝ → Matrix m n ℝ} {μ ν ω ε : ℝ → ℝ}
    {a b L δ : ℝ} (hY : IsDLRASolution r F Y a b) (hL : 0 ≤ L) (hF : IsLipschitzField F L)
    (hA : ODESolution F A a b) (hμc : ContinuousOn μ (Icc a b))
    (hνc : ContinuousOn ν (Icc a b)) (hωc : ContinuousOn ω (Icc a b))
    (hεc : ContinuousOn ε (Icc a b)) (hμ : ∀ t ∈ Ico a b, ‖F t (A t)‖ ≤ μ t)
    (hν : ∀ t ∈ Ico a b,
      ‖F t (A t) - tangentProjAt (truncation (A t) r) (F t (A t))‖ ≤ ν t)
    (hω : ∀ t ∈ Ico a b,
      ‖(truncation (A t) r).pinvᵀ * (F t (A t))ᵀ * (A t - truncation (A t) r) +
        (A t - truncation (A t) r) * (F t (A t))ᵀ * (truncation (A t) r).pinvᵀ‖ ≤ ω t)
    (hgap : ∀ t ∈ Icc a b, (toEuclideanLin (A t)).singularValues r <
      (toEuclideanLin (A t)).singularValues (r - 1))
    (hε0 : ∀ t ∈ Icc a b, 0 ≤ ε t)
    (hερ : ∀ t ∈ Icc a b, ε t < (toEuclideanLin (A t)).singularValues (r - 1))
    (hδ : ‖Y a - truncation (A a) r‖ ≤ δ)
    (hB : ∀ t ∈ Icc a b,
      Real.exp (∫ u in a..t, (L + ν u / (toEuclideanLin (A u)).singularValues (r - 1) +
        ν u / ((toEuclideanLin (A u)).singularValues (r - 1) - ε u) +
        μ u * ε u / (toEuclideanLin (A u)).singularValues (r - 1) ^ 2)) * δ +
        ∫ s in a..t, Real.exp (∫ u in s..t,
          (L + ν u / (toEuclideanLin (A u)).singularValues (r - 1) +
          ν u / ((toEuclideanLin (A u)).singularValues (r - 1) - ε u) +
          μ u * ε u / (toEuclideanLin (A u)).singularValues (r - 1) ^ 2)) *
          (L * ‖truncation (A s) r - A s‖ +
            (toEuclideanLin (A s)).singularValues (r - 1) /
              ((toEuclideanLin (A s)).singularValues (r - 1) -
                (toEuclideanLin (A s)).singularValues r) * ω s) < ε t) :
    ∀ t ∈ Icc a b, ‖Y t - truncation (A t) r‖ ≤
      Real.exp (∫ u in a..t, (L + ν u / (toEuclideanLin (A u)).singularValues (r - 1) +
        ν u / ((toEuclideanLin (A u)).singularValues (r - 1) - ε u) +
        μ u * ε u / (toEuclideanLin (A u)).singularValues (r - 1) ^ 2)) * δ +
        ∫ s in a..t, Real.exp (∫ u in s..t,
          (L + ν u / (toEuclideanLin (A u)).singularValues (r - 1) +
          ν u / ((toEuclideanLin (A u)).singularValues (r - 1) - ε u) +
          μ u * ε u / (toEuclideanLin (A u)).singularValues (r - 1) ^ 2)) *
          (L * ‖truncation (A s) r - A s‖ +
            (toEuclideanLin (A s)).singularValues (r - 1) /
              ((toEuclideanLin (A s)).singularValues (r - 1) -
                (toEuclideanLin (A s)).singularValues r) * ω s)
```

**Spectral norms of the normal components, and an a posteriori form.** The file
[`DLRA/QuasiOptimalityNormalVelocitySpectral.lean`](../LeanDLRA/DLRA/QuasiOptimalityNormalVelocitySpectral.lean) has the pairing of the two
projectors with spectral norms of the normal components and the factor `(1 + s)/2`, where `s₁`,
`s₂` are the products of the sines of the largest angles between the column spaces and between
the row spaces of `X` and `Y`:

`inner_sub_tangentProjAt_sub_le_half_mul_specNorm` in [`LeanDLRA/DLRA/QuasiOptimalityNormalVelocitySpectral.lean`, lines 310–320](../LeanDLRA/DLRA/QuasiOptimalityNormalVelocitySpectral.lean#L310-L320):

```lean
theorem inner_sub_tangentProjAt_sub_le_half_mul_specNorm {r : ℕ} {X Y : Matrix m n ℝ}
    (hX : X.rank = r) (hY : Y.rank = r) {ρ ρ' : ℝ} (hρ : 0 < ρ)
    (hσ : ρ ≤ (toEuclideanLin X).singularValues (r - 1)) (hρ' : 0 < ρ')
    (hσ' : ρ' ≤ (toEuclideanLin Y).singularValues (r - 1)) (Z : Matrix m n ℝ) :
    ⟪Y - X, tangentProjAt Y Z - tangentProjAt X Z⟫ ≤
      (ρ⁻¹ * ((1 + Curvature.specNorm (X.rangeProj * (1 - Y.rangeProj)) *
          Curvature.specNorm (Xᵀ.rangeProj * (1 - Yᵀ.rangeProj))) / 2) *
          Curvature.specNorm (Z - tangentProjAt Y Z) +
        ρ'⁻¹ * ((1 + Curvature.specNorm (Y.rangeProj * (1 - X.rangeProj)) *
          Curvature.specNorm (Yᵀ.rangeProj * (1 - Xᵀ.rangeProj))) / 2) *
          Curvature.specNorm (Z - tangentProjAt X Z)) * ‖Y - X‖ ^ 2
```

To leading order in `‖Y - X‖` the rate is `‖(1 - P(X)) Z‖₂/σ_{r-1}(X)`, half of the rate of the
Frobenius form and with the spectral norm. The a posteriori form has the singular value
`σ_{r-1}(Y t)`, the normal components at `Y` and the sines measured on the computed solution; it
needs no smallness condition:

`IsDLRASolution.norm_sub_le_integral_exp_integral_of_specNorm_sub_tangentProjAt_le` in [`LeanDLRA/DLRA/QuasiOptimalityNormalVelocitySpectral.lean`, lines 527–554](../LeanDLRA/DLRA/QuasiOptimalityNormalVelocitySpectral.lean#L527-L554):

```lean
theorem IsDLRASolution.norm_sub_le_integral_exp_integral_of_specNorm_sub_tangentProjAt_le
    [DecidableEq m] {r : ℕ} {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A X X' Y : ℝ → Matrix m n ℝ}
    {ρ ρ' ν ν' ς d : ℝ → ℝ} {a b L δ : ℝ} (hY : IsDLRASolution r F Y a b) (hL : 0 ≤ L)
    (hF : IsLipschitzField F L) (hAc : ContinuousOn A (Icc a b))
    (hρc : ContinuousOn ρ (Icc a b)) (hρc' : ContinuousOn ρ' (Icc a b))
    (hνc : ContinuousOn ν (Icc a b)) (hνc' : ContinuousOn ν' (Icc a b))
    (hςc : ContinuousOn ς (Icc a b)) (hdc : ContinuousOn d (Icc a b))
    (hXc : ContinuousOn X (Icc a b))
    (hX : ∀ t ∈ Ico a b, HasDerivWithinAt X (X' t) (Ici t) t)
    (hXr : ∀ t ∈ Icc a b, (X t).rank = r) (hρ : ∀ t ∈ Icc a b, 0 < ρ t)
    (hσ : ∀ t ∈ Icc a b, ρ t ≤ (toEuclideanLin (X t)).singularValues (r - 1))
    (hρ' : ∀ t ∈ Icc a b, 0 < ρ' t)
    (hσ' : ∀ t ∈ Icc a b, ρ' t ≤ (toEuclideanLin (Y t)).singularValues (r - 1))
    (hν : ∀ t ∈ Ico a b,
      Curvature.specNorm (F t (A t) - tangentProjAt (X t) (F t (A t))) ≤ ν t)
    (hν' : ∀ t ∈ Ico a b,
      Curvature.specNorm (F t (A t) - tangentProjAt (Y t) (F t (A t))) ≤ ν' t)
    (hς : ∀ t ∈ Ico a b,
      Curvature.specNorm ((X t).rangeProj * (1 - (Y t).rangeProj)) *
          Curvature.specNorm ((X t)ᵀ.rangeProj * (1 - (Y t)ᵀ.rangeProj)) ≤ ς t ∧
        Curvature.specNorm ((Y t).rangeProj * (1 - (X t).rangeProj)) *
          Curvature.specNorm ((Y t)ᵀ.rangeProj * (1 - (X t)ᵀ.rangeProj)) ≤ ς t)
    (hd : ∀ t ∈ Ico a b, ‖tangentProjAt (X t) (F t (A t)) - X' t‖ ≤ d t)
    (hδ : ‖Y a - X a‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖Y t - X t‖ ≤
      Real.exp (∫ u in a..t, (L + (1 + ς u) / 2 * (ν' u / ρ u + ν u / ρ' u))) * δ +
        ∫ s in a..t, Real.exp (∫ u in s..t, (L + (1 + ς u) / 2 * (ν' u / ρ u + ν u / ρ' u))) *
          (L * ‖X s - A s‖ + d s)
```

**Constants that depend on time.** The bounds of section 3.7 have `ρ`, `μ`, `θ` constant on the
interval. In [`DLRA/QuasiOptimalityTimeLocal.lean`](../LeanDLRA/DLRA/QuasiOptimalityTimeLocal.lean) they are functions of time, with
`τ(s) = ‖X s - A s‖₂ < ρ(s)`. For the truncation under the gap, with `ρ(t) = σ_{r-1}(A t)` and
no hypothesis on the curve besides the gap:

`IsDLRASolution.norm_sub_truncation_le_integral_exp_integral_of_singularValues_lt` in [`LeanDLRA/DLRA/QuasiOptimalityTimeLocal.lean`, lines 296–311](../LeanDLRA/DLRA/QuasiOptimalityTimeLocal.lean#L296-L311):

```lean
theorem IsDLRASolution.norm_sub_truncation_le_integral_exp_integral_of_singularValues_lt {r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Y : ℝ → Matrix m n ℝ} {μ : ℝ → ℝ} {a b L δ : ℝ}
    (hY : IsDLRASolution r F Y a b) (hL : 0 ≤ L) (hF : IsLipschitzField F L)
    (hA : ODESolution F A a b) (hμc : ContinuousOn μ (Icc a b))
    (hμ : ∀ t ∈ Ico a b, ‖F t (A t)‖ ≤ μ t)
    (hgap : ∀ t ∈ Icc a b, (toEuclideanLin (A t)).singularValues r <
      (toEuclideanLin (A t)).singularValues (r - 1))
    (hδ : ‖Y a - truncation (A a) r‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖Y t - truncation (A t) r‖ ≤
      Real.exp (∫ u in a..t, (L + μ u / (toEuclideanLin (A u)).singularValues (r - 1))) * δ +
        ∫ s in a..t,
          Real.exp (∫ u in s..t, (L + μ u / (toEuclideanLin (A u)).singularValues (r - 1))) *
          (L * ‖truncation (A s) r - A s‖ +
            μ s / ((toEuclideanLin (A s)).singularValues (r - 1) -
              (toEuclideanLin (A s)).singularValues r) *
              (toEuclideanLin (A s)).singularValues r)
```

The module docstring restates `dlra_norm_sub_le_integral_of_specNorm_sub_le` as an `example` and
derives the bound of [FepponLermusiaux2018, Theorem 32] from it (kernel `e^{η (t - s)}` with
`η ≥ L + 2 ‖F(t, A t)‖/σ_{r-1}(A t)`, gap term with the Frobenius norm of the tail).

**The speed and velocity bounds are attained.** For a curve of critical points with the margin
`‖X - A‖ ≤ θ ρ`, `θ < 1`, the file [`DLRA/QuasiOptimalityNormal.lean`](../LeanDLRA/DLRA/QuasiOptimalityNormal.lean) has
`‖P(X)(Ȧ - Ẋ)‖ ≤ ρ⁻¹ ‖Ẋ‖ ‖A - X‖`, `‖Ẋ‖ ≤ μ/(1 - θ)` and
`‖Ẋ - P(X) Ȧ‖ ≤ μ/((1 - θ) ρ) ‖A - X‖`. The file
[`DLRA/QuasiOptimalitySpeedSharp.lean`](../LeanDLRA/DLRA/QuasiOptimalitySpeedSharp.lean) shows that all three are equalities for the
rotating projector of rank one in `ℝ²`, `X t = u uᵀ`, `A t = θ • 1 + (1 - θ) • X t`,
`u = (cos t, sin t)`, for every `θ` with `0 ≤ θ < 1`:

`QuasiOptimalitySpeedExample.norm_sub_tangentProjAt_eq` in [`LeanDLRA/DLRA/QuasiOptimalitySpeedSharp.lean`, lines 227–229](../LeanDLRA/DLRA/QuasiOptimalitySpeedSharp.lean#L227-L229):

```lean
theorem norm_sub_tangentProjAt_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (t : ℝ) :
    ‖rotProjDeriv t - tangentProjAt (rotProj t) ((1 - θ) • rotProjDeriv t)‖ =
      (1 - θ) * √2 / ((1 - θ) * 1) * ‖rotData θ t - rotProj t‖
```

`exists_mul_div_lt_norm_deriv` in [`LeanDLRA/DLRA/QuasiOptimalitySpeedSharp.lean`, lines 324–330](../LeanDLRA/DLRA/QuasiOptimalitySpeedSharp.lean#L324-L330):

```lean
theorem exists_mul_div_lt_norm_deriv {θ c : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hc : c < 1) :
    ∃ (A X : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (A' X' : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℝ),
      0 < μ ∧ HasDerivWithinAt A A' univ 0 ∧ HasDerivWithinAt X X' univ 0 ∧
        (∀ u ∈ (univ : Set ℝ), (X u).rank = 1) ∧
        (∀ u ∈ (univ : Set ℝ), (1 : ℝ) ≤ (toEuclideanLin (X u)).singularValues (1 - 1)) ∧
        (∀ u ∈ (univ : Set ℝ), tangentProjAt (X u) (A u - X u) = 0) ∧ ‖A'‖ ≤ μ ∧
        ‖X 0 - A 0‖ ≤ θ * 1 ∧ c * (μ / (1 - θ)) < ‖X'‖
```

The second theorem says that for every `c < 1` there are curves that satisfy the hypotheses with
`c μ/(1 - θ) < ‖Ẋ‖`. Not shown: the quasi-optimality bounds that are derived from the velocity
bound by Grönwall's inequality are not shown to be attained.

**A tangential stiff part.** Let `F(t, Z) = S(t, Z) + G(t, Z)`, where `S` maps every matrix of
rank `r` into the tangent space at that matrix; the main case is the Sylvester operator
`S(Z) = M Z + Z N`, whose norm grows with the mesh refinement. The tangent projector does not see
`S`, so `Y` solves `Ẏ = S(t, Y) + P(Y) G(t, Y)`. In
[`DLRA/QuasiOptimalityStiff.lean`](../LeanDLRA/DLRA/QuasiOptimalityStiff.lean) the stiff part enters only through the one-sided
Lipschitz constant `ℓ` of `F` (which may be negative) and through the defect
`d ≥ ‖S(t, X t) + P(X t) G(t, A t) - Ẋ t‖` of the curve; the Lipschitz constant and the size of
`S` do not occur:

`IsDLRASolution.norm_sub_le_integral_exp_integral_of_tangent_add_of_integral_lt` in [`LeanDLRA/DLRA/QuasiOptimalityStiff.lean`, lines 305–334](../LeanDLRA/DLRA/QuasiOptimalityStiff.lean#L305-L334):

```lean
theorem IsDLRASolution.norm_sub_le_integral_exp_integral_of_tangent_add_of_integral_lt {r : ℕ}
    {F S G : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A X X' Y : ℝ → Matrix m n ℝ}
    {ρ μ ν d ε : ℝ → ℝ} {a b ℓ L δ : ℝ} (hY : IsDLRASolution r F Y a b)
    (hFS : ∀ t Z, F t Z = S t Z + G t Z)
    (hS : ∀ t ∈ Ico a b, tangentProjAt (Y t) (S t (Y t)) = S t (Y t))
    (hℓ : IsOneSidedLipschitzField F ℓ) (hL : 0 ≤ L) (hG : IsLipschitzField G L)
    (hAc : ContinuousOn A (Icc a b))
    (hρc : ContinuousOn ρ (Icc a b)) (hμc : ContinuousOn μ (Icc a b))
    (hνc : ContinuousOn ν (Icc a b)) (hdc : ContinuousOn d (Icc a b))
    (hεc : ContinuousOn ε (Icc a b)) (hXc : ContinuousOn X (Icc a b))
    (hX : ∀ t ∈ Ico a b, HasDerivWithinAt X (X' t) (Ici t) t)
    (hXr : ∀ t ∈ Icc a b, (X t).rank = r)
    (hσ : ∀ t ∈ Icc a b, ρ t ≤ (toEuclideanLin (X t)).singularValues (r - 1))
    (hμ : ∀ t ∈ Ico a b, ‖G t (A t)‖ ≤ μ t)
    (hν : ∀ t ∈ Ico a b, ‖G t (A t) - tangentProjAt (X t) (G t (A t))‖ ≤ ν t)
    (hd : ∀ t ∈ Ico a b, ‖S t (X t) + tangentProjAt (X t) (G t (A t)) - X' t‖ ≤ d t)
    (hε0 : ∀ t ∈ Icc a b, 0 ≤ ε t) (hερ : ∀ t ∈ Icc a b, ε t < ρ t)
    (hδ : ‖Y a - X a‖ ≤ δ)
    (hB : ∀ t ∈ Icc a b,
      Real.exp (∫ u in a..t,
        (ℓ + ν u / ρ u + ν u / (ρ u - ε u) + μ u * ε u / ρ u ^ 2 + L * ε u / ρ u)) * δ +
        ∫ s in a..t, Real.exp (∫ u in s..t,
          (ℓ + ν u / ρ u + ν u / (ρ u - ε u) + μ u * ε u / ρ u ^ 2 + L * ε u / ρ u)) *
          (L * ‖X s - A s‖ + d s) < ε t) :
    ∀ t ∈ Icc a b, ‖Y t - X t‖ ≤
      Real.exp (∫ u in a..t,
        (ℓ + ν u / ρ u + ν u / (ρ u - ε u) + μ u * ε u / ρ u ^ 2 + L * ε u / ρ u)) * δ +
        ∫ s in a..t, Real.exp (∫ u in s..t,
          (ℓ + ν u / ρ u + ν u / (ρ u - ε u) + μ u * ε u / ρ u ^ 2 + L * ε u / ρ u)) *
          (L * ‖X s - A s‖ + d s)
```

Here `L` is the Lipschitz constant of `G`, `μ ≥ ‖G(t, A t)‖` and `ν ≥ ‖(1 - P(X t)) G(t, A t)‖`.
The case `F(t, Z) = M Z + Z N + G(t, Z)` is `…_of_sylvester_add_of_integral_lt` of the same file.
For the truncated singular value decomposition of a solution `A` with a gap,
[`DLRA/QuasiOptimalityStiffTruncation.lean`](../LeanDLRA/DLRA/QuasiOptimalityStiffTruncation.lean) bounds the source `d` by the defect of
the truncation plus `κ ‖A - T‖`, where `κ` measures how far the tangent space at `T` is from
being invariant under the adjoint of `S`:

`IsDLRASolution.norm_sub_truncation_le_integral_exp_integral_of_sylvester_add` in [`LeanDLRA/DLRA/QuasiOptimalityStiffTruncation.lean`, lines 254–312](../LeanDLRA/DLRA/QuasiOptimalityStiffTruncation.lean#L254-L312):

```lean
theorem IsDLRASolution.norm_sub_truncation_le_integral_exp_integral_of_sylvester_add
    {r : ℕ} {M : Matrix m m ℝ} {N : Matrix n n ℝ}
    {G : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Y : ℝ → Matrix m n ℝ}
    {μ ν ω κ ε : ℝ → ℝ} {a b ℓ L δ : ℝ}
    (hY : IsDLRASolution r (fun t Z => M * Z + Z * N + G t Z) Y a b)
    (hℓ : IsOneSidedLipschitzField (fun t Z => M * Z + Z * N + G t Z) ℓ) (hL : 0 ≤ L)
    (hG : IsLipschitzField G L)
    (hA : ODESolution (fun t Z => M * Z + Z * N + G t Z) A a b)
    (hμc : ContinuousOn μ (Icc a b)) (hνc : ContinuousOn ν (Icc a b))
    (hωc : ContinuousOn ω (Icc a b)) (hκc : ContinuousOn κ (Icc a b))
    (hεc : ContinuousOn ε (Icc a b)) (hμ : ∀ t ∈ Ico a b, ‖G t (A t)‖ ≤ μ t)
    (hν : ∀ t ∈ Ico a b,
      ‖G t (A t) - tangentProjAt (truncation (A t) r) (G t (A t))‖ ≤ ν t)
    (hω : ∀ t ∈ Ico a b,
      ‖(truncation (A t) r).pinvᵀ * (M * A t + A t * N + G t (A t))ᵀ *
          (A t - truncation (A t) r) +
        (A t - truncation (A t) r) * (M * A t + A t * N + G t (A t))ᵀ *
          (truncation (A t) r).pinvᵀ‖ ≤ ω t)
    (hκ0 : ∀ t ∈ Ico a b, 0 ≤ κ t)
    (hκ : ∀ t ∈ Ico a b, ∀ W,
      ‖Mᵀ * tangentProjAt (truncation (A t) r) W +
          tangentProjAt (truncation (A t) r) W * Nᵀ -
        tangentProjAt (truncation (A t) r) (Mᵀ * tangentProjAt (truncation (A t) r) W +
          tangentProjAt (truncation (A t) r) W * Nᵀ)‖ ≤ κ t * ‖W‖)
    (hgap : ∀ t ∈ Icc a b, (toEuclideanLin (A t)).singularValues r <
      (toEuclideanLin (A t)).singularValues (r - 1))
    (hε0 : ∀ t ∈ Icc a b, 0 ≤ ε t)
    (hερ : ∀ t ∈ Icc a b, ε t < (toEuclideanLin (A t)).singularValues (r - 1))
    (hδ : ‖Y a - truncation (A a) r‖ ≤ δ)
    (hB : ∀ t ∈ Icc a b,
      Real.exp (∫ u in a..t, (ℓ + ν u / (toEuclideanLin (A u)).singularValues (r - 1) +
        ν u / ((toEuclideanLin (A u)).singularValues (r - 1) - ε u) +
        μ u * ε u / (toEuclideanLin (A u)).singularValues (r - 1) ^ 2 +
        L * ε u / (toEuclideanLin (A u)).singularValues (r - 1))) * δ +
        ∫ s in a..t, Real.exp (∫ u in s..t,
          (ℓ + ν u / (toEuclideanLin (A u)).singularValues (r - 1) +
          ν u / ((toEuclideanLin (A u)).singularValues (r - 1) - ε u) +
          μ u * ε u / (toEuclideanLin (A u)).singularValues (r - 1) ^ 2 +
          L * ε u / (toEuclideanLin (A u)).singularValues (r - 1))) *
          (L * ‖truncation (A s) r - A s‖ +
            ((toEuclideanLin (A s)).singularValues (r - 1) /
              ((toEuclideanLin (A s)).singularValues (r - 1) -
                (toEuclideanLin (A s)).singularValues r) * ω s +
              κ s * ‖truncation (A s) r - A s‖)) < ε t) :
    ∀ t ∈ Icc a b, ‖Y t - truncation (A t) r‖ ≤
      Real.exp (∫ u in a..t, (ℓ + ν u / (toEuclideanLin (A u)).singularValues (r - 1) +
        ν u / ((toEuclideanLin (A u)).singularValues (r - 1) - ε u) +
        μ u * ε u / (toEuclideanLin (A u)).singularValues (r - 1) ^ 2 +
        L * ε u / (toEuclideanLin (A u)).singularValues (r - 1))) * δ +
        ∫ s in a..t, Real.exp (∫ u in s..t,
          (ℓ + ν u / (toEuclideanLin (A u)).singularValues (r - 1) +
          ν u / ((toEuclideanLin (A u)).singularValues (r - 1) - ε u) +
          μ u * ε u / (toEuclideanLin (A u)).singularValues (r - 1) ^ 2 +
          L * ε u / (toEuclideanLin (A u)).singularValues (r - 1))) *
          (L * ‖truncation (A s) r - A s‖ +
            ((toEuclideanLin (A s)).singularValues (r - 1) /
              ((toEuclideanLin (A s)).singularValues (r - 1) -
                (toEuclideanLin (A s)).singularValues r) * ω s +
              κ s * ‖truncation (A s) r - A s‖))
```

The stiff part enters the source through the failure of the tangent space at `T` to be invariant
under `S'`, `‖(1 - P(T)) S' P(T) w‖ ≤ κ ‖w‖`, and not through its norm.

**The theorems side by side.** `Y` is a DLRA solution of rank `r`, `δ` the initial error, the
bound is `e^{∫ k} δ + ∫ e^{∫ₛᵗ k} (source)`, and `ε < ρ` is the radius of a tube that the bound
itself must stay below.

| Theorem | Growth rate `k` | Source | File |
|---|---|---|---|
| `IsDLRASolution.norm_sub_le_integral_exp_integral_of_integral_lt` | `L + ν/ρ + ν/(ρ - ε) + μ ε/ρ²` | `L ‖X - A‖ + d` | [`DLRA/QuasiOptimalityNormalVelocity.lean`](../LeanDLRA/DLRA/QuasiOptimalityNormalVelocity.lean) |
| `IsDLRASolution.norm_sub_truncation_le_integral_exp_integral_of_integral_lt` | the same, `ρ = σ_{r-1}(A)` | `L ‖T - A‖ + μ σ_r/(σ_{r-1} - σ_r)` | [`DLRA/QuasiOptimalityNormalVelocity.lean`](../LeanDLRA/DLRA/QuasiOptimalityNormalVelocity.lean) |
| `IsDLRASolution.norm_sub_truncation_le_integral_exp_integral_of_norm_pinv_le` | the same | `L ‖T - A‖ + ρ/(ρ - τ) ω` | [`DLRA/QuasiOptimalityDefect.lean`](../LeanDLRA/DLRA/QuasiOptimalityDefect.lean) |
| `IsDLRASolution.norm_sub_le_integral_exp_integral_of_specNorm_sub_tangentProjAt_le` | `L + (1 + ς)/2 (ν'/ρ + ν/ρ')` | `L ‖X - A‖ + d` | [`DLRA/QuasiOptimalityNormalVelocitySpectral.lean`](../LeanDLRA/DLRA/QuasiOptimalityNormalVelocitySpectral.lean) |
| `IsDLRASolution.norm_sub_truncation_le_integral_exp_integral_of_singularValues_lt` | `L + μ(t)/ρ(t)` | `L ‖T - A‖ + μ/(ρ - τ) τ` | [`DLRA/QuasiOptimalityTimeLocal.lean`](../LeanDLRA/DLRA/QuasiOptimalityTimeLocal.lean) |
| `IsDLRASolution.norm_sub_le_integral_exp_integral_of_tangent_add_of_integral_lt` | `ℓ + ν/ρ + ν/(ρ - ε) + μ ε/ρ² + L ε/ρ` | `L ‖X - A‖ + d` | [`DLRA/QuasiOptimalityStiff.lean`](../LeanDLRA/DLRA/QuasiOptimalityStiff.lean) |
| `IsDLRASolution.norm_sub_truncation_le_integral_exp_integral_of_sylvester_add` | the same, `ρ = σ_{r-1}(A)` | `L ‖T - A‖ + ρ/(ρ - τ) ω + κ ‖T - A‖` | [`DLRA/QuasiOptimalityStiffTruncation.lean`](../LeanDLRA/DLRA/QuasiOptimalityStiffTruncation.lean) |

In the third and fourth rows `τ`, `ω`, `ς`, `ν'`, `ρ'` are the quantities of the statements above
(the tail, the Weingarten map of the velocity, the sines, the normal component at `Y` and the
singular value at `Y`). The last two rows are for `F = S + G` with `S` tangential.

What is not shown. A DLRA solution `Y` is a hypothesis; the smallness condition on the bound
(`hB`) is a hypothesis on the data and is not derived. No statement is made for `ρ` going to
zero, and the constants are those of the proofs. In the stiff rows the stiff part `S` must map
the matrices of rank `r` into their tangent spaces (`hS`), and the numbers `d` or `κ` are
data; the files do not bound them for a given discretization beyond the formulas above.

Literature. The pairing of the projectors with normal components is the mechanism of the curvature
estimates of [FepponLermusiaux2018] (Proposition 22, Theorems 24, 25, 32). A stiffness-uniform
DLRA error bound against the exact solution with the one-sided constant is published, with a term
for the rank-`r` approximation error and not a best-approximation term, in
[CarrelVandereycken2023] (Theorem 7) and [KieriVandereycken2019] (Lemma 1); the bounds of this
section are against a best approximation or a curve of critical points, and no priority claim is
made. The hypothesis that the stiff part is tangential is the standard one of Bachmayr, Eisenmann,
Kieri and Uschmajew (arXiv 2002.12197, assumption A4) and of [KochLubich2007].

**Grönwall's inequality with a time-dependent rate.** The bounds of this section have a rate
`k(t)` that depends on time. Mathlib's `gronwallBound` and `gronwallIntegralBound` solve the
comparison equation `u' = K u + η` with a constant `K`. The file
[`Analysis/GronwallVariableRate.lean`](../LeanDLRA/Analysis/GronwallVariableRate.lean) compares with the solution of
`u' = k(t) u + g(t)`, `u(a) = δ`, for continuous `k` and `g`, without a sign condition on `k`,
`g` or `δ`:

`norm_le_exp_integral_mul_add_integral_exp_integral_mul` in [`LeanDLRA/Analysis/GronwallVariableRate.lean`, lines 68–74](../LeanDLRA/Analysis/GronwallVariableRate.lean#L68-L74):

```lean
theorem norm_le_exp_integral_mul_add_integral_exp_integral_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E} {δ a b : ℝ} {k g : ℝ → ℝ}
    (hk : Continuous k) (hg : Continuous g) (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x) (ha : ‖f a‖ ≤ δ)
    (bound : ∀ x ∈ Ico a b, ‖f' x‖ ≤ k x * ‖f x‖ + g x) :
    ∀ x ∈ Icc a b, ‖f x‖ ≤ Real.exp (∫ u in a..x, k u) * δ +
      ∫ s in a..x, Real.exp (∫ u in s..x, k u) * g s
```

In an inner product space only the component of `f'` along `f` changes `‖f‖`. The file
[`Analysis/GronwallInner.lean`](../LeanDLRA/Analysis/GronwallInner.lean) has the same conclusion under the one-sided bound
`⟪f, f'⟫ ≤ (k ‖f‖ + g) ‖f‖` with `g ≥ 0` on `[a, b)`, and no bound on the part of `f'` orthogonal
to `f`:

`norm_le_exp_integral_mul_add_integral_exp_integral_mul_of_inner_le` in [`LeanDLRA/Analysis/GronwallInner.lean`, lines 94–101](../LeanDLRA/Analysis/GronwallInner.lean#L94-L101):

```lean
theorem norm_le_exp_integral_mul_add_integral_exp_integral_mul_of_inner_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f f' : ℝ → E} {δ a b : ℝ} {k g : ℝ → ℝ}
    (hk : Continuous k) (hg : Continuous g) (hg0 : ∀ x ∈ Ico a b, 0 ≤ g x)
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x) (ha : ‖f a‖ ≤ δ)
    (bound : ∀ x ∈ Ico a b, ⟪f x, f' x⟫ ≤ (k x * ‖f x‖ + g x) * ‖f x‖) :
    ∀ x ∈ Icc a b, ‖f x‖ ≤ Real.exp (∫ u in a..x, k u) * δ +
      ∫ s in a..x, Real.exp (∫ u in s..x, k u) * g s
```

The condition `0 ≤ g` cannot be dropped: `f = 0` satisfies the hypothesis for every `g`.

### 3.9 Optimality of low-rank time integration

The sections above bound the error of a method against the exact solution or against a best
approximation. The files of this section ask how much a method can achieve at all when it uses the
field only on matrices of low rank, what a method with a full state achieves with the same
information, what a state of rank `r` costs, and what a tolerance truncation does to the rank of a
run, for several truncation rules. `distLR k Z` is the distance of `Z` from the matrices of rank
at most `k` (`lowRankSet`), `L` is a Lipschitz constant of the field `F` and `A` the exact
solution. Norms are Frobenius norms. The constants are those of the proofs, and the statements
are for the matrix case.

**A lower bound for the information on matrices of rank at most `k`.** A method of rank `k` for
`y' = F(t, y)` uses the field only through values `F(t, Z)` at matrices `Z` of rank at most `k`.
Two fields that agree on these matrices are treated alike by every such method, adaptive or not,
whatever the output is. In [`Research/InformationLowerBound.lean`](../LeanDLRA/Research/InformationLowerBound.lean):

`InformationLowerBound.half_norm_sub_le_max_error` in [`LeanDLRA/Research/InformationLowerBound.lean`, lines 66–70](../LeanDLRA/Research/InformationLowerBound.lean#L66-L70):

```lean
theorem half_norm_sub_le_max_error {X Y V : Type*} [NormedAddCommGroup V] {S : Set (ℝ × X)}
    (Φ : (ℝ → X → Y) → V)
    (hΦ : ∀ F G : ℝ → X → Y, (∀ p ∈ S, F p.1 p.2 = G p.1 p.2) → Φ F = Φ G)
    {F₁ F₂ : ℝ → X → Y} (h : ∀ p ∈ S, F₁ p.1 p.2 = F₂ p.1 p.2) (A₁ A₂ : V) :
    ‖A₁ - A₂‖ / 2 ≤ max ‖Φ F₁ - A₁‖ ‖Φ F₂ - A₂‖
```

`Φ` maps a field to the output, and `S` is the set of points at which the field is evaluated. If
the solutions `A₁`, `A₂` of two fields that agree on `S` differ, the output has error at least
`‖A₁ - A₂‖ / 2` for one of the two fields. Two fields `G ± c distLR k(·) W` agree with `G` on the
matrices of rank at most `k`, and the perturbation raises the Lipschitz constant by at most
`|c| ‖W‖`:

`InformationLowerBound.isLipschitzField_add_distLR_smul` in [`LeanDLRA/Research/InformationLowerBound.lean`, lines 96–98](../LeanDLRA/Research/InformationLowerBound.lean#L96-L98):

```lean
theorem isLipschitzField_add_distLR_smul (hG : IsLipschitzField G L₀) (W : Matrix m n ℝ)
    (c : ℝ) (k : ℕ) :
    IsLipschitzField (fun t Z => G t Z + (c * distLR k Z) • W) (L₀ + |c| * ‖W‖)
```

`InformationLowerBound.isOneSidedLipschitzField_add_distLR_smul` is the same for the one-sided
Lipschitz constant. For `2 × 2` matrices, `k = 1`, the constant field `G = e₂e₂ᵀ`, `W = e₁e₁ᵀ`
and the start `a e₁e₁ᵀ`, the solutions of the two fields are `diag(a ± L t²/2, t)` with
`distLR 1 = t`, and their distance at `T` is `L T² = 2 L ∫₀ᵀ distLR 1 (A(s)) ds`:

`InformationLowerBoundExample.mul_integral_distLR_le_max_error` in [`LeanDLRA/Research/InformationLowerBound.lean`, lines 347–353](../LeanDLRA/Research/InformationLowerBound.lean#L347-L353):

```lean
theorem mul_integral_distLR_le_max_error {a L T c : ℝ} (hL : 0 ≤ L) (h0 : 0 ≤ T)
    (hT : T + L * T ^ 2 / 2 ≤ a) (hc : c = L ∨ c = -L)
    (Φ : (ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (hΦ : ∀ F G : ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ t (Z : Matrix (Fin 2) (Fin 2) ℝ), Z.rank ≤ 1 → F t Z = G t Z) → Φ F = Φ G) :
    L * ∫ s in (0 : ℝ)..T, distLR 1 (pairSol a c s) ≤
      max ‖Φ (pairField L) - pairSol a L T‖ ‖Φ (pairField (-L)) - pairSol a (-L) T‖
```

So for `0 ≤ T`, `T + L T²/2 ≤ a` and every `Φ` that depends on the field only through the
matrices of rank at most one, one of the two `L`-Lipschitz fields has an error of at least
`L ∫₀ᵀ distLR 1 (A(s)) ds`. The constant `1` in front of `L ∫ distLR` cannot be raised for this
information: if `F` is `L`-Lipschitz and equals a constant `B` on the matrices of rank at most
`k`, the output `A(0) + T B` has the error

`InformationLowerBound.norm_sub_affine_le_integral_distLR` in [`LeanDLRA/Research/InformationLowerBound.lean`, lines 155–159](../LeanDLRA/Research/InformationLowerBound.lean#L155-L159):

```lean
theorem norm_sub_affine_le_integral_distLR {F : ℝ → Matrix m n ℝ → Matrix m n ℝ}
    {A : ℝ → Matrix m n ℝ} {B : Matrix m n ℝ} {L T : ℝ} {k : ℕ} (hF : IsLipschitzField F L)
    (hL : 0 ≤ L) (hB : ∀ t (Z : Matrix m n ℝ), Z.rank ≤ k → F t Z = B)
    (hA : ODESolution F A 0 T) (hT : 0 ≤ T) :
    ‖A T - (A 0 + T • B)‖ ≤ L * ∫ s in (0 : ℝ)..T, distLR k (A s)
```

and for the two fields of the pair above this output has the error exactly
`L T²/2 = L ∫₀ᵀ distLR 1 (A(s)) ds`, because
`InformationLowerBoundExample.norm_pairSol_sub_central` gives `|c| T²/2`. The bound does not apply
to every field: a linear field is determined by its values on the matrices of rank at most one,

`linearMap_ext_of_rank_le_one` in [`LeanDLRA/Matrix/LowRankDistance.lean`, lines 230–231](../LeanDLRA/Matrix/LowRankDistance.lean#L230-L231):

```lean
theorem linearMap_ext_of_rank_le_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f g : Matrix m n ℝ →ₗ[ℝ] V} (h : ∀ Z : Matrix m n ℝ, Z.rank ≤ 1 → f Z = g Z) : f = g
```

so no pair of linear fields agrees on them. What is not shown: the bound is for the information,
that is, for maps that depend on `F` only through its restriction to the matrices of rank at most
`k`; it is not a bound for DLRA or for a method that evaluates `F` elsewhere. The pair of this
paragraph is for `2 × 2` matrices and rank one (all sizes are treated below), and polynomial fields
are not treated.

**All sizes and ranks, and a dissipative pair.** In
[`Research/InformationLowerBoundGeneral.lean`](../LeanDLRA/Research/InformationLowerBoundGeneral.lean) the pair is given for `m × n` matrices
and every rank `k` with `1 ≤ k`, `k + 1 ≤ m` and `k + 1 ≤ n`. Two matrices `U`, `V` with `k + 1`
orthonormal columns embed the diagonal construction of size `k + 1`: with `W = u₁ v₁ᵀ` and
`B = u_{k+1} v_{k+1}ᵀ` the fields are `F_c(t, Z) = B + c distLR k Z · W` and the solutions are
`A_c(t) = U diag(a + c t²/2, a, …, a, t) Vᵀ`, as long as `T + |c| T²/2 ≤ a`. The distance of
`U diag(d) Vᵀ` from the matrices of rank at most `r` is at least `min |dᵢ|`
(`le_distLR_mul_diagonal_mul_transpose`), which gives
`distLR k (A_c(t)) = t`.

`InformationLowerBoundGeneral.exists_lowRank_information_pair` in [`LeanDLRA/Research/InformationLowerBoundGeneral.lean`, lines 299–313](../LeanDLRA/Research/InformationLowerBoundGeneral.lean#L299-L313):

```lean
theorem exists_lowRank_information_pair {m n : Type*} [Fintype m] [Fintype n] {k : ℕ}
    (hk : 1 ≤ k) (hm : k + 1 ≤ Fintype.card m) (hn : k + 1 ≤ Fintype.card n) {a L T : ℝ}
    (hL : 0 ≤ L) (h0 : 0 ≤ T) (hT : T + L * T ^ 2 / 2 ≤ a) :
    ∃ (F₁ F₂ : ℝ → Matrix m n ℝ → Matrix m n ℝ) (A₁ A₂ : ℝ → Matrix m n ℝ),
      IsLipschitzField F₁ L ∧ IsLipschitzField F₂ L ∧
      (∀ t (Z : Matrix m n ℝ), Z.rank ≤ k → F₁ t Z = F₂ t Z) ∧
      ODESolution F₁ A₁ 0 T ∧ ODESolution F₂ A₂ 0 T ∧ A₁ 0 = A₂ 0 ∧ (A₁ 0).rank ≤ k ∧
      (∀ t ∈ Icc (0 : ℝ) T, distLR k (A₁ t) = t ∧ distLR k (A₂ t) = t) ∧
      ‖A₁ T - A₂ T‖ = L * T ^ 2 ∧
      ‖A₁ T - A₂ T‖ = 2 * L * ∫ s in (0 : ℝ)..T, distLR k (A₁ s) ∧
      ‖A₁ T - A₂ T‖ = 2 * L * ∫ s in (0 : ℝ)..T, distLR k (A₂ s) ∧
      ∀ Φ : (ℝ → Matrix m n ℝ → Matrix m n ℝ) → Matrix m n ℝ,
        (∀ F G : ℝ → Matrix m n ℝ → Matrix m n ℝ,
          (∀ t (Z : Matrix m n ℝ), Z.rank ≤ k → F t Z = G t Z) → Φ F = Φ G) →
        L * ∫ s in (0 : ℝ)..T, distLR k (A₁ s) ≤ max ‖Φ F₁ - A₁ T‖ ‖Φ F₂ - A₂ T‖
```

The two fields are `L`-Lipschitz and agree on the matrices of rank at most `k`, the solutions start
at the same matrix of rank at most `k`, and every output that depends on the field only through
these matrices has the error `L ∫₀ᵀ distLR k (A₁(s)) ds` or more for one of the two fields. The
`example` of the file is the case of `3 × 4` matrices, `k = 2`, `L = T = 1` and `a = 2`. The
version with an explicit frame is
`InformationLowerBoundGeneralExample.mul_integral_distLR_le_max_error`, and
`InformationLowerBoundGeneralExample.norm_frameSol_sub_central` gives the error `|c| T²/2` of the
output `A(0) + T B` for both fields, as in the `2 × 2` pair above.

The second pair of the file is dissipative. With `G(Z) = μ A₀ + B - μ Z` and the fields
`F_± = G ± L distLR k(·) W`, `0 ≤ L` and `0 < μ`, the fields are one-sided Lipschitz with the
constant `L - μ` (`InformationLowerBoundGeneralExample.isOneSidedLipschitzField_dissField`),
Lipschitz with the constant `μ + L`, and agree on the matrices of rank at most `k`. The solutions
are `A_±(t) = A₀ ± z(t) W + y(t) B` with `y(t) = (1 - e^{-μ t})/μ` and
`z(t) = L (1 - e^{-μ t} - μ t e^{-μ t})/μ²`. For `1/μ + L/μ² ≤ a`:

`InformationLowerBoundGeneralExample.mul_integral_exp_distLR_le_max_error` in [`LeanDLRA/Research/InformationLowerBoundGeneral.lean`, lines 564–572](../LeanDLRA/Research/InformationLowerBoundGeneral.lean#L564-L572):

```lean
theorem mul_integral_exp_distLR_le_max_error (hk : 1 ≤ k) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {a μ L T c : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L) (hT : 0 ≤ T) (ha : 1 / μ + L / μ ^ 2 ≤ a)
    (hc : c = L ∨ c = -L)
    (Φ : (ℝ → Matrix m n ℝ → Matrix m n ℝ) → Matrix m n ℝ)
    (hΦ : ∀ F G : ℝ → Matrix m n ℝ → Matrix m n ℝ,
      (∀ t (Z : Matrix m n ℝ), Z.rank ≤ k → F t Z = G t Z) → Φ F = Φ G) :
    L * ∫ s in (0 : ℝ)..T, Real.exp (-μ * (T - s)) * distLR k (dissSol U V a μ c s) ≤
      max ‖Φ (dissField U V a μ L) - dissSol U V a μ L T‖
        ‖Φ (dissField U V a μ (-L)) - dissSol U V a μ (-L) T‖
```

and the term of the lower bound is at most `L / μ` times the distance at the final time:

`InformationLowerBoundGeneralExample.mul_integral_exp_distLR_dissSol_le` in [`LeanDLRA/Research/InformationLowerBoundGeneral.lean`, lines 585–588](../LeanDLRA/Research/InformationLowerBoundGeneral.lean#L585-L588):

```lean
theorem mul_integral_exp_distLR_dissSol_le (hk : 1 ≤ k) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {a μ L T c : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L) (hT : 0 ≤ T) (ha : 1 / μ + |c| / μ ^ 2 ≤ a) :
    L * ∫ s in (0 : ℝ)..T, Real.exp (-μ * (T - s)) * distLR k (dissSol U V a μ c s) ≤
      L / μ * distLR k (dissSol U V a μ c T)
```

For this pair the forced error is therefore at most `L / μ` times the best-approximation error at
the final time; it is not of the size `L ∫ distLR`. The weight `e^{-μ (T - s)}` is not the weight
`e^{ℓ (T - s)}`, `ℓ = L - μ`, of the usual upper bounds for one-sided Lipschitz fields (the two
differ by the factor `e^{L (T - s)}`), so the lower bound is not shown to match an upper bound.
What is not shown: `k = 0` is excluded (the construction needs `W ⊥ B`); the sharpness is the
identity for the pair only, the general upper bound is
`InformationLowerBound.norm_sub_affine_le_integral_distLR`; the dissipative pair is one family and
gives no upper bound for the dissipative class; two further pairs of the paper (one with `W = B`,
one by a determinant) are not in the core. The paragraph on one-sided Lipschitz fields, below, has
an upper bound with the weight `e^{ℓ (T - s)}` of the one-sided constant, for two given solutions.

**A full state with the same information.** A method that evaluates `F` only at matrices of rank at
most `k` but keeps a full matrix as its state has an error bound of the same form. If a curve `Z`
satisfies `‖Ż - F(t, Z)‖ ≤ L distLR k Z + η`, for example `Ż = F(t, W)` with `W` a best
approximation of rank at most `k` of `Z` (`η = 0`;
`RankInformationUpperBound.norm_sub_le_mul_distLR_of_norm_sub_eq`) or the interpolant of an
explicit Euler method with these field values (`η` its consistency error), then in
[`Research/RankInformationUpperBound.lean`](../LeanDLRA/Research/RankInformationUpperBound.lean):

`RankInformationUpperBound.norm_sub_le_exp_mul_add_integral_distLR` in [`LeanDLRA/Research/RankInformationUpperBound.lean`, lines 59–66](../LeanDLRA/Research/RankInformationUpperBound.lean#L59-L66):

```lean
theorem norm_sub_le_exp_mul_add_integral_distLR {F : ℝ → Matrix m n ℝ → Matrix m n ℝ}
    {A Z Z' : ℝ → Matrix m n ℝ} {L T η : ℝ} {k : ℕ} (hF : IsLipschitzField F L) (hL : 0 ≤ L)
    (hA : ODESolution F A 0 T) (hZc : ContinuousOn Z (Icc 0 T))
    (hZ : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt Z (Z' t) (Ici t) t)
    (hdef : ∀ t ∈ Ico (0 : ℝ) T, ‖Z' t - F t (Z t)‖ ≤ L * distLR k (Z t) + η)
    (hT : 0 ≤ T) :
    ‖Z T - A T‖ ≤ Real.exp (2 * L * T) * ‖Z 0 - A 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp (2 * L * (T - s)) * (L * distLR k (A s) + η)
```

Neither a singular value of `A` or `Z` nor a gap enters. With the lower bound above, the worst case
of the information on matrices of rank at most `k` is determined up to the factor `e^{2LT}`; for
fields that depend on time the exponent is `LT`, by the paragraph on the weight of the
information bound below. A best
approximation of rank at most `r` of the result has the error

`norm_sub_le_distLR_add_two_mul` in [`LeanDLRA/Matrix/LowRankDistance.lean`, lines 205–206](../LeanDLRA/Matrix/LowRankDistance.lean#L205-L206):

```lean
theorem norm_sub_le_distLR_add_two_mul {r : ℕ} {A Z X : Matrix m n ℝ}
    (hX : ‖X - Z‖ = distLR r Z) : ‖X - A‖ ≤ distLR r A + 2 * ‖Z - A‖
```

What is not shown: the state is a full matrix, so the statement says nothing about a method at
low-rank cost. The example of the file is the rotating projector `X(t) = u(t) u(t)ᵀ` of
[`DLRA/QuasiOptimalitySpeedSharp.lean`](../LeanDLRA/DLRA/QuasiOptimalitySpeedSharp.lean) with the data `A(t) = X(t) + ε (1 - X(0))` and
the field `F(t, Z) = Ẋ(t)` (Lipschitz constant `0`):

`RankInformationUpperBoundExample.dlra_error_eq_at_rank_one` in [`LeanDLRA/Research/RankInformationUpperBound.lean`, lines 176–182](../LeanDLRA/Research/RankInformationUpperBound.lean#L176-L182):

```lean
theorem dlra_error_eq_at_rank_one {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsDLRASolution 1 (fun t _ => rotProjDeriv t) rotProj 0 (Real.pi / 2) ∧
      ODESolution (fun t _ => rotProjDeriv t) (hiddenData ε) 0 (Real.pi / 2) ∧
      IsLipschitzField (fun t (_ : Matrix (Fin 2) (Fin 2) ℝ) => rotProjDeriv t) 0 ∧
      ‖hiddenData ε 0 - rotProj 0‖ = distLR 1 (hiddenData ε 0) ∧
      (hiddenData ε (Real.pi / 2)).rank ≤ 1 ∧
      ‖hiddenData ε (Real.pi / 2) - rotProj (Real.pi / 2)‖ = ε
```

`X` is the DLRA solution of rank one from the best approximation `X(0)` of `A(0) = diag(1, ε)`,
its error is `ε` at every time, also at `t = π/2`, where the data have rank one, while the full
state `Z = A` of the bound above has the error `0`.

**The weight of the information bound, a method within a factor two, and the explicit full-state
method.** The pair of fields above is for fields that may depend on time, and for them the
exponential weight of the upper bounds can be reached by a switch. In
[`Research/InformationExponentialPair.lean`](../LeanDLRA/Research/InformationExponentialPair.lean), for `1 ≤ k`, `k + 1 ≤ m`, `k + 1 ≤ n`
and `0 ≤ τ ≤ T`, the fields are `F_c(t, Z) = (τ - 2t) B + c distLR k Z · W` for `t < τ` and
`|c| (Z - A₀)` for `t ≥ τ`, `c = ± L`:

`InformationExponentialPair.exists_lowRank_information_pair_exp` in [`LeanDLRA/Research/InformationExponentialPair.lean`, lines 341–356](../LeanDLRA/Research/InformationExponentialPair.lean#L341-L356):

```lean
theorem exists_lowRank_information_pair_exp {m n : Type*} [Fintype m] [Fintype n] {k : ℕ}
    (hk : 1 ≤ k) (hm : k + 1 ≤ Fintype.card m) (hn : k + 1 ≤ Fintype.card n) {a τ L T : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hT : τ ≤ T)
    (ha : τ ^ 2 / 4 + L * (τ ^ 3 / 6) * Real.exp (L * (T - τ)) ≤ a) :
    ∃ (F₁ F₂ : ℝ → Matrix m n ℝ → Matrix m n ℝ) (A₁ A₂ : ℝ → Matrix m n ℝ),
      IsLipschitzField F₁ L ∧ IsLipschitzField F₂ L ∧
      (∀ t (Z : Matrix m n ℝ), Z.rank ≤ k → F₁ t Z = F₂ t Z) ∧
      ODESolution F₁ A₁ 0 T ∧ ODESolution F₂ A₂ 0 T ∧ A₁ 0 = A₂ 0 ∧ (A₁ 0).rank ≤ k ∧
      ∫ s in (0 : ℝ)..T, distLR k (A₁ s) = τ ^ 3 / 6 ∧
      ∫ s in (0 : ℝ)..T, distLR k (A₂ s) = τ ^ 3 / 6 ∧
      ‖A₁ T - A₂ T‖ = 2 * (Real.exp (L * (T - τ)) * (L * (τ ^ 3 / 6))) ∧
      ∀ Φ : (ℝ → Matrix m n ℝ → Matrix m n ℝ) → Matrix m n ℝ,
        (∀ F G : ℝ → Matrix m n ℝ → Matrix m n ℝ,
          (∀ t (Z : Matrix m n ℝ), Z.rank ≤ k → F t Z = G t Z) → Φ F = Φ G) →
        Real.exp (L * (T - τ)) * (L * ∫ s in (0 : ℝ)..T, distLR k (A₁ s)) ≤
          max ‖Φ F₁ - A₁ T‖ ‖Φ F₂ - A₂ T‖
```

The two fields agree on the matrices of rank at most `k`, the integral of `distLR k` along the
solutions is `τ³ / 6`, and every method that uses the field only through these matrices has the
error `e^{L (T - τ)} L ∫₀ᵀ distLR k (A(s)) ds` or more for one of the two fields. The weight
`e^{L T}` is approached when `τ → 0`, where the common integral `τ³ / 6` tends to zero, and not
attained by any one pair. The fields switch in time and are not continuous in `t`; for fields that
do not depend on time the constant proved above is still `1`.

For the upper side, two `L`-Lipschitz fields that agree on the matrices of rank at most `k` have
solutions with, in [`Research/InformationPairBound.lean`](../LeanDLRA/Research/InformationPairBound.lean):

`InformationPairBound.norm_sub_le_exp_mul_add_integral_min_distLR` in [`LeanDLRA/Research/InformationPairBound.lean`, lines 88–95](../LeanDLRA/Research/InformationPairBound.lean#L88-L95):

```lean
theorem norm_sub_le_exp_mul_add_integral_min_distLR {F₁ F₂ : ℝ → Matrix m n ℝ → Matrix m n ℝ}
    {A₁ A₂ : ℝ → Matrix m n ℝ} {L T : ℝ} {k : ℕ} (hF₁ : IsLipschitzField F₁ L)
    (hF₂ : IsLipschitzField F₂ L)
    (heq : ∀ t (Y : Matrix m n ℝ), Y.rank ≤ k → F₁ t Y = F₂ t Y)
    (hA₁ : ODESolution F₁ A₁ 0 T) (hA₂ : ODESolution F₂ A₂ 0 T) (hT : 0 ≤ T) :
    ‖A₁ T - A₂ T‖ ≤ Real.exp (L * T) * ‖A₁ 0 - A₂ 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp (L * (T - s)) *
        (2 * L * min (distLR k (A₁ s)) (distLR k (A₂ s)))
```

(the pointwise estimate is `InformationPairBound.norm_sub_le_mul_norm_sub_add_two_mul_distLR`).
Hence a method that returns the final value of the solution of some `L`-Lipschitz field with the
same values on the matrices of rank at most `k` has the error at most `2 e^{LT} L ∫ distLR k (A)`:

`InformationPairBound.exists_method_norm_sub_le_two_mul_exp_mul_integral_distLR` in [`LeanDLRA/Research/InformationPairBound.lean`, lines 217–224](../LeanDLRA/Research/InformationPairBound.lean#L217-L224):

```lean
theorem exists_method_norm_sub_le_two_mul_exp_mul_integral_distLR (A₀ : Matrix m n ℝ) {L T : ℝ}
    (k : ℕ) (hL : 0 ≤ L) (hT : 0 ≤ T) :
    ∃ Φ : (ℝ → Matrix m n ℝ → Matrix m n ℝ) → Matrix m n ℝ,
      (∀ F G : ℝ → Matrix m n ℝ → Matrix m n ℝ,
        (∀ t (Z : Matrix m n ℝ), Z.rank ≤ k → F t Z = G t Z) → Φ F = Φ G) ∧
      ∀ (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (A : ℝ → Matrix m n ℝ), IsLipschitzField F L →
        ODESolution F A 0 T → A 0 = A₀ →
        ‖Φ F - A T‖ ≤ 2 * Real.exp (L * T) * (L * ∫ s in (0 : ℝ)..T, distLR k (A s))
```

The map depends on `A₀`, `L`, `T` and `k` and is defined by choice among the fields with the given
values at all times; it is a statement about the information, in the way an interpolatory
algorithm is within a factor two of the radius of information ([HinrichsEtAl2019, section 1];
[HonarpishehSznaier2026, (11)]), and it is not an algorithm. With the lower bound, the worst-case
error of the information over time-dependent fields, divided by
`J(A) = ∫ e^{L (T - s)} L distLR k (A(s)) ds`, lies in `[1, 2]` in Lean, the lower end as a
supremum over `τ → 0`. On paper the factor `2` becomes `√2` through a lemma on pairwise
intersecting balls in Hilbert space, the unequal-radii form of Jung's theorem (the expansion
constant of Grünbaum), which is to be cited and not counted as a result here; whether any constant
above `1` is needed is open. The curve versions are
`InformationPairBound.norm_sub_le_exp_mul_add_integral_two_mul_distLR` (a velocity compatible with
the values on the matrices of rank at most `k`) and
`InformationPairBound.norm_sub_le_exp_mul_add_integral_distLR_self` (the weight is the distance of
the computed curve, which a method can evaluate).

The explicit method of the full-state paragraph, Euler with the field evaluated at the best
approximation of the state, is not shown to have the rate `L`. For evaluation points `W` with
`‖W - Y‖ ≤ ρ ‖Z - Y‖` for all `Y` of rank at most `k`:

`InformationPairBound.norm_sub_le_exp_mul_add_integral_of_eval_ratio` in [`LeanDLRA/Research/InformationPairBound.lean`, lines 258–267](../LeanDLRA/Research/InformationPairBound.lean#L258-L267):

```lean
theorem norm_sub_le_exp_mul_add_integral_of_eval_ratio
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Z Z' W : ℝ → Matrix m n ℝ} {L T η ρ : ℝ} {k : ℕ}
    (hF : IsLipschitzField F L) (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hA : ODESolution F A 0 T)
    (hZc : ContinuousOn Z (Icc 0 T))
    (hZ : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt Z (Z' t) (Ici t) t)
    (hdef : ∀ t ∈ Ico (0 : ℝ) T, ‖Z' t - F t (W t)‖ ≤ η)
    (hW : ∀ t ∈ Ico (0 : ℝ) T, ∀ Y : Matrix m n ℝ, Y.rank ≤ k → ‖W t - Y‖ ≤ ρ * ‖Z t - Y‖)
    (hT : 0 ≤ T) :
    ‖Z T - A T‖ ≤ Real.exp (ρ * L * T) * ‖Z 0 - A 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp (ρ * L * (T - s)) * ((1 + ρ) * L * distLR k (A s) + η)
```

The rate is `ρ L`; `ρ = 2` for a best approximation, from the core. On paper `ρ` is the golden
ratio `φ` for `rank A ≤ k`, `‖T_k(Z) - A‖ ≤ φ ‖Z - A‖`, sharp, which gives the bound `e^{φ L T}`.
Rates above `L` occur. In [`Research/TruncatedEvaluationGrowth.lean`](../LeanDLRA/Research/TruncatedEvaluationGrowth.lean), for `2 × 2`
matrices, `k = 1` and an affine time-dependent field with `L = √10 / 4`:

`TruncatedEvaluationGrowthExample.error_growth_of_truncated_evaluation` in [`LeanDLRA/Research/TruncatedEvaluationGrowth.lean`, lines 178–184](../LeanDLRA/Research/TruncatedEvaluationGrowth.lean#L178-L184):

```lean
theorem error_growth_of_truncated_evaluation (T : ℝ) :
    IsLipschitzField growField (Real.sqrt 10 / 4) ∧ Real.sqrt 10 / 4 < 1 ∧
      ODESolution growField growSol 0 T ∧ (∀ t, (growSol t).rank ≤ 1) ∧
      (∀ t, HasDerivAt growState (growField t (growEval t)) t) ∧
      (∀ t, (growEval t).rank ≤ 1 ∧ ‖growEval t - growState t‖ = distLR 1 (growState t)) ∧
      (∀ t, ‖growState t - growSol t‖ = Real.exp t * ‖growState 0 - growSol 0‖) ∧
      0 < ‖growState 0 - growSol 0‖
```

The error is `e^t` times its positive initial value, a rate `(4/√10) L > L`, where the evaluation
point `W(t)` is farther from `A(t)` than `Z(t)` is. The start is inexact (the initial error is
positive). On paper the rates reach every `R < φ` (a supremum, at a double singular value), and
numerics from an exact start give `R = 1.5466` (the realised rates depend on the step size and
converge to it at order one in the step size). So the gap is closed for the information and not
for this method; an explicit method with the rate `L` is not given, and whether several rank-`k`
evaluations per step reach it is open.

What is not shown: the exact constant; autonomous fields above the constant `1`; the golden-ratio
inequality and the `√2` lemma are paper proofs, not Lean; dissipative classes are in the next
paragraph. Literature: the two-problem device and the weight `e^{LT}` as a reason for exponential
bounds are published ([BochacikEtAl2020], [CzyzewskaEtAl2022]); the weighted information bound and
the two-field form with the minimum weight were not found. The golden-ratio inequality for vectors
under hard thresholding, its sharpness and the extremal family are published ([ShenLi2018, Theorem
1 and Remark 2], [ZhaoLuo2020, Lemma 2.2 and Example 2.3]); the matrix form at equal ranks, and
the growth of the error of the time integration with it, were not found in the sources read.
Grünbaum 1960 and the literature on recursive low-rank truncation outside arXiv were not read. No
claim of novelty is made.

**One-sided Lipschitz fields: the weight of the one-sided constant.** The dissipative pair above
has the weight `e^{-μ (T - s)}`, which is not the weight of the one-sided constant `ℓ = L - μ`. In
[`Research/DissipativeInformationBound.lean`](../LeanDLRA/Research/DissipativeInformationBound.lean), for two fields that agree on the
matrices of rank at most `k`, one of them one-sided Lipschitz with the constant `ℓ`, and differ by
at most `c distLR k` everywhere:

`DissipativeInformationBound.norm_sub_le_exp_mul_add_integral_distLR_of_oneSided` in [`LeanDLRA/Research/DissipativeInformationBound.lean`, lines 104–110](../LeanDLRA/Research/DissipativeInformationBound.lean#L104-L110):

```lean
theorem norm_sub_le_exp_mul_add_integral_distLR_of_oneSided
    {F₁ F₂ : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A₁ A₂ : ℝ → Matrix m n ℝ} {ℓ c T : ℝ} {k : ℕ}
    (hF₁ : IsOneSidedLipschitzField F₁ ℓ)
    (hdiff : ∀ t Z, ‖F₁ t Z - F₂ t Z‖ ≤ c * distLR k Z)
    (hA₁ : ODESolution F₁ A₁ 0 T) (hA₂ : ODESolution F₂ A₂ 0 T) (hT : 0 ≤ T) :
    ‖A₁ T - A₂ T‖ ≤ Real.exp (ℓ * T) * ‖A₁ 0 - A₂ 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp (ℓ * (T - s)) * (c * distLR k (A₂ s))
```

The pointwise hypothesis holds with `c = 2 L` when `F + μ·id` is `L`-Lipschitz:

`DissipativeInformationBound.norm_sub_le_two_mul_distLR_of_shift` in [`LeanDLRA/Research/DissipativeInformationBound.lean`, lines 152–156](../LeanDLRA/Research/DissipativeInformationBound.lean#L152-L156):

```lean
theorem norm_sub_le_two_mul_distLR_of_shift {f₁ f₂ : Matrix m n ℝ → Matrix m n ℝ} {L μ : ℝ}
    {k : ℕ} (h₁ : ∀ X Y, ‖f₁ X - f₁ Y + μ • (X - Y)‖ ≤ L * ‖X - Y‖)
    (h₂ : ∀ X Y, ‖f₂ X - f₂ Y + μ • (X - Y)‖ ≤ L * ‖X - Y‖)
    (heq : ∀ Y : Matrix m n ℝ, Y.rank ≤ k → f₁ Y = f₂ Y) (Z : Matrix m n ℝ) :
    ‖f₁ Z - f₂ Z‖ ≤ 2 * L * distLR k Z
```

(`DissipativeInformationBound.isOneSidedLipschitzField_of_shift` gives the constant `L - μ`), and
with `c = 2 √(Λ² - ℓ²)` when `F` is `Λ`-Lipschitz and one-sided Lipschitz with `ℓ ≤ 0`
(`DissipativeInformationBound.norm_sub_le_exp_mul_add_integral_sqrt_mul_distLR`). So two solutions
of fields of such a class with the same values on the matrices of rank at most `k` and the same
start differ by at most `∫ e^{ℓ (T - s)} c distLR k (A(s)) ds`. Existence of solutions is assumed;
no method is constructed, and a map that returns the solution of some field of the class with the
given values is a method in the sense of the information bound and not an algorithm. The constant
and the rate are attained, for `2 × 2` matrices and rank one, by the feedback pair
`F_c(t, Z) = μ a e₁e₁ᵀ + e₂e₂ᵀ - μ Z + c distLR 1 Z · e₂e₂ᵀ`, `c = ± L`, `0 ≤ L < μ`,
`1/(μ - L) ≤ a`:

`DissipativeInformationBoundExample.norm_feedSol_sub_eq_integral` in [`LeanDLRA/Research/DissipativeInformationBound.lean`, lines 409–413](../LeanDLRA/Research/DissipativeInformationBound.lean#L409-L413):

```lean
theorem norm_feedSol_sub_eq_integral {μ a L T : ℝ} (hL : 0 ≤ L) (hLμ : L < μ)
    (ha : 1 / (μ - L) ≤ a) (hT : 0 ≤ T) :
    ‖feedSol μ a L T - feedSol μ a (-L) T‖ =
      ∫ s in (0 : ℝ)..T, Real.exp ((L - μ) * (T - s)) *
        (2 * L * distLR 1 (feedSol μ a (-L) s))
```

and, by the two-problem argument, every map that depends on the field through its values on the
matrices of rank at most one has for one of the two fields an error at least half of this
(`DissipativeInformationBoundExample.integral_exp_distLR_feedSol_le_max_error`). The distance in
the integral is that of `A_{-L}`, the smaller of the two.
`DissipativeInformationBoundExample.turnField_pair` is pointwise and for rank zero: two fields
with `ℓ`, `Λ` that agree at `0` and differ by `2 √(Λ² - ℓ²) distLR 0` at every point; both
solutions from `0` are zero, so it is not a statement about solutions.

On paper, with numerical checks: two fields of the class with a prescribed profile `y = distLR k`
of both solutions, `y ∈ C¹`, `y(0) = 0`, a start of rank `k - 1`, `m, n ≥ k + 1` and for `k ≥ 2` a
leading block `a I` with `a ≥ 2 sup D`, whose distance satisfies
`(1/√2) L ∫ e^{ℓ (T - s)} y ds ≤ ‖A₁(T) - A₂(T)‖/2 ≤ L ∫ e^{ℓ (T - s)} y ds`. Together with the
Lean bound this brackets the error of the information, over time-dependent fields with such a
profile, up to the factor `2√2`, with constants that do not depend on `L`, `μ`, `T`, `k`; for
fields that do not depend on time only the feedback pair is available. In the class with the
one-sided constant `ℓ < 0` and the Lipschitz constant `Λ`, for `n ≥ k + 2` or `m ≥ k + 2`, a pair
of rotation fields shows that the constant `√(Λ² - ℓ²)` of the upper bound is attained in the
stationary regime up to the factor `|ℓ| / Λ`, which is near `1` only for `L ≪ μ`. For
`m = n = k + 1` nothing is proved between `L / √2` and `4 √(L μ)`.

For a given curve `Z` the rate is `ℓ + L`:

`DissipativeInformationBound.norm_sub_le_exp_mul_add_integral_distLR_of_defect` in [`LeanDLRA/Research/DissipativeInformationBound.lean`, lines 253–261](../LeanDLRA/Research/DissipativeInformationBound.lean#L253-L261):

```lean
theorem norm_sub_le_exp_mul_add_integral_distLR_of_defect
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Z Z' : ℝ → Matrix m n ℝ} {ℓ L T η : ℝ} {k : ℕ}
    (hF : IsOneSidedLipschitzField F ℓ) (hL : 0 ≤ L)
    (hA : ODESolution F A 0 T) (hZc : ContinuousOn Z (Icc 0 T))
    (hZ : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt Z (Z' t) (Ici t) t)
    (hdef : ∀ t ∈ Ico (0 : ℝ) T, ‖Z' t - F t (Z t)‖ ≤ L * distLR k (Z t) + η)
    (hT : 0 ≤ T) :
    ‖Z T - A T‖ ≤ Real.exp ((ℓ + L) * T) * ‖Z 0 - A 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp ((ℓ + L) * (T - s)) * (L * distLR k (A s) + η)
```

and the relaxed velocity `F(t, W) + μ (W - Z)`, with `W` a best approximation of rank at most `k`
of `Z`, has the defect with `η = 0` when `F + μ·id` is `L`-Lipschitz
(`DissipativeInformationBound.norm_add_smul_sub_le_mul_distLR`). On the feedback pair, with
`μ = L = 20` and `T = 1`, the plain full-state method `Z' = F(t, T_k Z)`, which evaluates the
field at the truncated state, drops the damping of the neglected mode and has the error `0.951`
for `a = 1.5` against the forced loss `0.05` (`0.60` for `a = 0.6`; one Euler run with `20000`
steps each); the relaxed method has the forced loss to the printed digits on this pair, which
follows from its symmetry. The relaxed method has the rate `2 L - μ`, not `L - μ`.

What is not shown: the lower bound with equal distances on both solutions and the rotation pair
are paper proofs (with their restrictions above), not Lean; for the relaxed method existence of a
solution of `Z' = F(t, T_k Z) + μ (T_k Z - Z)` is shown for the feedback pair only (the truncated
singular value decomposition is discontinuous where `σ_k = σ_{k+1}`), no time-discrete version is
bounded, and it stores a full matrix; whether an explicit method with evaluations of rank at most
`k` has the rate `L - μ` is open. Nothing is said about a state of rank `r` or about DLRA.
Literature: the perturbation bound for one-sided Lipschitz fields with a defect is
[FeischlLasserLubichNick2024, Proposition 3.1] and the rate `ℓ + L` of a curve with a defect is
[FeischlLasserLubichNick2024, Lemma 3.1 and Proposition 3.2], where it is stated as unknown
whether the rate can be made independent of `L`; the shift of a Lipschitz map and the constant
`√(Λ² - ℓ²)` with the rotations that attain it are [RyuHannahYin2019, Fact 5 and Lemma 1]. The
pointwise estimate `2 L distLR k` combined with the perturbation bound, the feedback pair with
equality and the exponential weight, and the pair with equal distances were not found in the
sources read; the nearest are [CzyzewskaEtAl2022, Theorem 5.3] for a one-sided class with a
state-independent perturbation and no weight. A relaxed evaluation on a full state was not found
either. Kacewicz and Przybyłowicz (2016) and Söderlind (2006) were not read. No claim of novelty
is made.

**One comparison theorem behind the bounds for one-sided fields.** The weighted information bound
and the bounds for one-sided Lipschitz fields of the two preceding paragraphs are corollaries of
one statement. In [`Foundations/OneSidedComparison.lean`](../LeanDLRA/Foundations/OneSidedComparison.lean), let `F₁`, `F₂` be fields
that are one-sided Lipschitz with the same constant `ℓ`, `A₁`, `A₂` solutions, and suppose that at
each time the values of the fields at one of the two current states, the choice being allowed to
change with the time, differ by at most `a ‖A₁ - A₂‖ + d(t)`:

`norm_sub_le_exp_mul_add_integral_of_oneSided` in [`LeanDLRA/Foundations/OneSidedComparison.lean`, lines 130–139](../LeanDLRA/Foundations/OneSidedComparison.lean#L130-L139):

```lean
theorem norm_sub_le_exp_mul_add_integral_of_oneSided {F₁ F₂ : ℝ → E → E} {A₁ A₂ : ℝ → E}
    {d : ℝ → ℝ} {ℓ a T : ℝ} (hF₁ : IsOneSidedLipschitzField F₁ ℓ)
    (hF₂ : IsOneSidedLipschitzField F₂ ℓ) (hA₁ : ODESolution F₁ A₁ 0 T)
    (hA₂ : ODESolution F₂ A₂ 0 T) (hd : ContinuousOn d (Icc 0 T))
    (hdiff : ∀ t ∈ Ico (0 : ℝ) T,
      ‖F₁ t (A₁ t) - F₂ t (A₁ t)‖ ≤ a * ‖A₁ t - A₂ t‖ + d t ∨
        ‖F₁ t (A₂ t) - F₂ t (A₂ t)‖ ≤ a * ‖A₁ t - A₂ t‖ + d t)
    (hT : 0 ≤ T) :
    ‖A₁ T - A₂ T‖ ≤ Real.exp ((ℓ + a) * T) * ‖A₁ 0 - A₂ 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp ((ℓ + a) * (T - s)) * d s
```

No sign condition on `ℓ`, `a` or `d` is needed. The proof goes through the right Dini derivative
of `‖A₁ - A₂‖`: at a time at which the solutions meet, the hypothesis bounds the whole velocity of
the error, and elsewhere the one-sided constants bound `⟪e, e'⟫ / ‖e‖`. The scalar Grönwall
inequality for a right Dini derivative, with a source that is continuous and of any sign, is
`le_exp_mul_mul_add_integral_of_liminf_slope_right_le`. For a curve `Z` with a defect, the
statement is applied to the field `X ↦ Z'(t) + F(t, X) - F(t, Z(t))`, which is one-sided with the
constant of `F`:

`norm_sub_le_exp_mul_add_integral_of_oneSided_of_defect` in [`LeanDLRA/Foundations/OneSidedComparison.lean`, lines 198–205](../LeanDLRA/Foundations/OneSidedComparison.lean#L198-L205):

```lean
theorem norm_sub_le_exp_mul_add_integral_of_oneSided_of_defect {F : ℝ → E → E}
    {A Z Z' : ℝ → E} {δ : ℝ → ℝ} {ℓ a T : ℝ} (hF : IsOneSidedLipschitzField F ℓ)
    (hA : ODESolution F A 0 T) (hZc : ContinuousOn Z (Icc 0 T))
    (hZ : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt Z (Z' t) (Ici t) t)
    (hδ : ContinuousOn δ (Icc 0 T))
    (hdef : ∀ t ∈ Ico (0 : ℝ) T, ‖Z' t - F t (Z t)‖ ≤ a * ‖Z t - A t‖ + δ t) (hT : 0 ≤ T) :
    ‖Z T - A T‖ ≤ Real.exp ((ℓ + a) * T) * ‖Z 0 - A 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp ((ℓ + a) * (T - s)) * δ s
```

The `example`s of the file have equality in the bound (a negative source in the scalar form, the
fields `0` and `1` on `ℝ`, the curve `e^t - 1` with the extra rate `a = 1`). For matrices,
`DissipativeInformationBound.norm_sub_le_exp_mul_add_integral_distLR_of_oneSided` is the curve
form with `a = 0` and the source `c distLR k (A₂)`, and
`DissipativeInformationBound.norm_sub_le_exp_mul_add_integral_distLR_of_defect` has `a = L` and
the source `L distLR k + η`. The two-solution form with the smaller of the two distances in the
integral is the statement of the file for one-sided fields with `a = 0` and
`d = c min(distLR k (A₁), distLR k (A₂))`, the state being chosen by cases:

`DissipativeInformationBound.norm_sub_le_exp_mul_add_integral_min_distLR_of_oneSided` in [`LeanDLRA/Research/DissipativeInformationBound.lean`, lines 126–133](../LeanDLRA/Research/DissipativeInformationBound.lean#L126-L133):

```lean
theorem norm_sub_le_exp_mul_add_integral_min_distLR_of_oneSided
    {F₁ F₂ : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A₁ A₂ : ℝ → Matrix m n ℝ} {ℓ c T : ℝ} {k : ℕ}
    (hF₁ : IsOneSidedLipschitzField F₁ ℓ) (hF₂ : IsOneSidedLipschitzField F₂ ℓ)
    (hdiff : ∀ t Z, ‖F₁ t Z - F₂ t Z‖ ≤ c * distLR k Z)
    (hA₁ : ODESolution F₁ A₁ 0 T) (hA₂ : ODESolution F₂ A₂ 0 T) (hT : 0 ≤ T) :
    ‖A₁ T - A₂ T‖ ≤ Real.exp (ℓ * T) * ‖A₁ 0 - A₂ 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp (ℓ * (T - s)) *
        (c * min (distLR k (A₁ s)) (distLR k (A₂ s)))
```

and `DissipativeInformationBound.norm_sub_le_exp_mul_add_integral_min_distLR_of_shift` is its case
`c = 2 L`, `ℓ = L - μ` for fields with `F + μ·id` `L`-Lipschitz; the example of that file is the
feedback pair with `μ = 2`, `L = 1`. The bound of the paragraph on the weighted information bound,
`InformationPairBound.norm_sub_le_exp_mul_add_integral_min_distLR`, is the case `μ = 0`; the curve
bounds with the source `2 L distLR k + η`, with `L distLR k (Z) + η` and with the evaluation ratio
`ρ` (`InformationPairBound.norm_sub_le_exp_mul_add_integral_two_mul_distLR`,
`InformationPairBound.norm_sub_le_exp_mul_add_integral_distLR_self`,
`InformationPairBound.norm_sub_le_exp_mul_add_integral_of_eval_ratio`) are the curve form (in the
bounds with the source `2 L distLR k + η` and with `ρ` the roles of curve and solution are
exchanged, since the field `X ↦ Z'(t)` is one-sided with the constant `0`).

Because the comparison has no sign condition, five hypotheses of statements quoted in the
preceding paragraphs are not needed and are not there: `0 ≤ c` in
`DissipativeInformationBound.norm_sub_le_exp_mul_add_integral_distLR_of_oneSided`, `0 ≤ L` in
`DissipativeInformationBound.norm_sub_le_exp_mul_add_integral_distLR_of_shift`, `0 ≤ η` in
`DissipativeInformationBound.norm_sub_le_exp_mul_add_integral_distLR_of_defect`, and `0 ≤ L` in
`InformationPairBound.norm_sub_le_mul_norm_sub_add_two_mul_distLR` and in
`InformationPairBound.norm_sub_le_exp_mul_add_integral_min_distLR`. Dropping `0 ≤ η` admits a
source of either sign. For `c` and for `L` the removed hypothesis only excluded degenerate cases
(a negative `L` forces a trivial matrix space, a negative `c` forces equal fields), so these four
statements have the same content and lose an unused argument.

What is not shown: existence of solutions (they are assumed); the two copies of the same wrapper
in the core, `InformationLowerBound.norm_sub_affine_le_integral_distLR` and
`RankInformationUpperBound.norm_sub_le_exp_mul_add_integral_distLR`, follow from the curve form in
the same way, but are not derived from it in the core. Literature: the perturbation bound for
one-sided Lipschitz fields with a defect and the rate of a curve with a defect are
[FeischlLasserLubichNick2024, Proposition 3.1 and Lemma 3.1]; the form with the two fields
compared at one of the two current states, without a sign condition on the source, was not found
in the sources read. No claim of novelty is made.

**The price of a state of rank `r`.** For a field without dependence on the state,
`F(t, Z) = Ȧ(t)` (Lipschitz constant `0`), a method that integrates `Ȧ` and truncates has the
error `distLR r (A(T))`. The projected equation `Ẏ = P(Y) Ȧ` of rank `r` loses the part of `Ȧ`
that is normal at `Y`, and the loss adds up while the tangent space turns. In
[`Research/RankStatePrice.lean`](../LeanDLRA/Research/RankStatePrice.lean) the family in `ℝ^{2 × 2}` with `r = 1`,
`u(t) = (cos t, sin t)`, `Y t = u(t) e₁ᵀ` and
`A t = u(t) (e₁ + ε t e₂)ᵀ + ε u⊥(t) e₂ᵀ` has the following properties.

`RankStatePriceExample.dlra_error_eq_mul_sqrt` in [`LeanDLRA/Research/RankStatePrice.lean`, lines 224–230](../LeanDLRA/Research/RankStatePrice.lean#L224-L230):

```lean
theorem dlra_error_eq_mul_sqrt {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (T : ℝ) :
    IsDLRASolution 1 (fun t _ => involuteDeriv ε t) involuteState 0 T ∧
      ODESolution (fun t _ => involuteDeriv ε t) (involuteData ε) 0 T ∧
      IsLipschitzField (fun t (_ : Matrix (Fin 2) (Fin 2) ℝ) => involuteDeriv ε t) 0 ∧
      ‖involuteData ε 0 - involuteState 0‖ = distLR 1 (involuteData ε 0) ∧
      (∀ t, distLR 1 (involuteData ε t) ≤ ε) ∧
      ∀ t, ‖involuteData ε t - involuteState t‖ = ε * √(1 + t ^ 2)
```

`Y` is the solution of rank one of the projected equation from a best approximation of `A 0`, the
distance of `A t` from the matrices of rank one is at most `ε` at all times, and the error of `Y`
is `ε √(1 + t²)`: it grows with the angle through which the tangent space has turned, while the
best-approximation error stays below `ε`. The second column of `A` is `ε` times an involute of the
unit circle, whose velocity `ε t u⊥(t)` is normal at `Y t` at every time. That the DLRA error is
not bounded by a multiple of the best-approximation error that is uniform in time is known at
eigenvalue crossings [MusharbashNobileZhou2015, §5.3]; in the family the best approximation of
rank one stays within `ε` of `A t` and the error is an equality. A lower bound for a class of
methods of rank one is stated next.

**Oblique tangent projectors on rank-one states.** The family above is one in which the projected
equation loses `ε` per radian of turning. In
[`Research/ObliqueProjectorLowerBound.lean`](../LeanDLRA/Research/ObliqueProjectorLowerBound.lean) the same is shown for a class of methods,
for `2 × 2` matrices, rank one and a field `Ȧ` without dependence on the state (`L = 0`). A method
of the form `Ẏ = Π(Y) Ȧ` has `Π(Y)` linear, the identity on the tangent space `{X : ⟪N, X⟫ = 0}`
and with range in it (an oblique projector onto the tangent space; the projected equation is the
orthogonal one). The hypotheses are imposed only along the circle of states `Y(θ) = u(θ) e₁ᵀ`,
`u(θ) = (cos θ, sin θ)`, with the unit normal `N(θ) = u⊥(θ) e₂ᵀ`, together with the continuity of
`θ ↦ Π(Y(θ)) N(θ)`:

`ObliqueProjectorLowerBound.exists_data_two_pi_mul_le_norm_sub` in [`LeanDLRA/Research/ObliqueProjectorLowerBound.lean`, lines 598–611](../LeanDLRA/Research/ObliqueProjectorLowerBound.lean#L598-L611):

```lean
theorem exists_data_two_pi_mul_le_norm_sub
    (proj : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (hT : ∀ θ X, ⟪loopNormal θ, X⟫ = 0 → proj (involuteState θ) X = X)
    (hR : ∀ θ X, ⟪loopNormal θ, proj (involuteState θ) X⟫ = 0)
    (hC : Continuous fun θ => proj (involuteState θ) (loopNormal θ)) {ε : ℝ} (hε : 0 ≤ ε)
    (k : ℕ) :
    ∃ (A A' Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (θ₀ s : ℝ), (s = 1 ∨ s = -1) ∧
      (∀ t, Y t = involuteState (θ₀ + s * t)) ∧ (∀ t, (Y t).rank = 1) ∧
      (∀ t, HasDerivAt A (A' t) t) ∧ (∀ t, HasDerivAt Y (proj (Y t) (A' t)) t) ∧
      (∀ t, ⟪loopNormal (θ₀ + s * t), A t - Y t⟫ = s * ε) ∧
      A 0 - Y 0 = (s * ε) • loopNormal θ₀ ∧
      2 * π * k * ε ≤ ‖A (2 * π * k) - Y (2 * π * k)‖ ∧
      ((∀ θ, proj (involuteState θ) (loopNormal θ) 0 0 = 0 ∧
        proj (involuteState θ) (loopNormal θ) 1 0 = 0) → ∀ t, distLR 1 (A t) ≤ ε)
```

For every method of the class and every `ε ≥ 0`, `k : ℕ`, there are data of initial error `ε` whose
normal component `⟪N(Y), A - Y⟫` stays `±ε`, while the state turns by `2π k`, and on which the error
is at least `2π k ε` at the end. The data depend on the method. Here `ε` is the normal component of
the error, not the distance of `A` from the matrices of rank one: for a general `Π` nothing is
proved about `distLR 1 (A t)`, and when `distLR 1 (A (2π k)) ≥ 2π k ε` the bound holds for every
matrix of rank one and says nothing about the method. The last conjunct gives the distance in a
subclass: if `Π(Y(θ)) N(θ)` has a zero left column for every `θ`, as for the family
`ObliqueProjectorLowerBoundExample.tangentObliqueProj κ`, `Π_κ(Y) a = a - ⟪N, a⟫ (N + κ B)`, whose
member `κ = 0` is the orthogonal projection on the circle, then `distLR 1 (A t) ≤ ε` for all `t`.
In that subclass `ε` bounds the best-approximation error and the method loses at least `ε` per
radian of turning, as the projected equation does on the family of
[`Research/RankStatePrice.lean`](../LeanDLRA/Research/RankStatePrice.lean). The `example` of the file is the member `κ = 1/2`
(not the orthogonal projection) with `ε = 1/10` and one turn.

What is not shown: only `2 × 2` matrices, rank one and `L = 0`, in continuous time; the reduction
of one-step maps `Y₊ = Φ(Y, ΔA)` that are `C¹` in `ΔA` to this form; a version with discrete
steps; the uniqueness of the solution of the method (`Y` is shown to be a solution); general sizes
and ranks (the next paragraph treats `m × n` and rank `r`, for `r + 1 ≤ min(m, n)`); a bound in
terms of the best-approximation error for a general `Π` (that link is to leading order in `ε` and
on paper only); and the upper bound for the projected equation in this class (the orthogonal
member is treated two paragraphs below, under hypotheses on the projector). Literature: oblique
(interpolatory) projectors as methods are published, with an upper bound in the normal component
of the field and constants `C_{m,r} C_{n,r}` [CarrelEtAl2025, Thm. 10]; no published lower bound
for a class of low-rank methods was found in the sources read, and continuity is imposed as in
width theory, where without it maps without stability are allowed.

**Oblique tangent projectors on states of rank `r`.** The same class of methods is treated for
`m × n` matrices and states of rank `r = κ + 1` in
[`Research/ObliqueProjectorRankLowerBound.lean`](../LeanDLRA/Research/ObliqueProjectorRankLowerBound.lean), for `r + 1 ≤ min(m, n)` (the frames
below have `κ + 2` orthonormal columns; `ObliqueProjectorRankLowerBound.exists_frames`). Let
`W = [W_f, W₂]` and `Z = [Z_f, Z₂]` have orthonormal columns, `κ` columns in `W_f`, `Z_f` and two in
`W₂`, `Z₂`. The states `Y(θ) = W_f Z_fᵀ + W₂ u(θ) e₁ᵀ Z₂ᵀ` have rank `κ + 1`: `κ` modes stay
fixed, and the left singular direction `W₂ u(θ)` turns in the plane spanned by a dominant and a
neglected direction. `N(θ) = W₂ u⊥(θ) e₂ᵀ Z₂ᵀ` is a unit normal and `B(θ) = W₂ u(θ) e₂ᵀ Z₂ᵀ` a
unit tangent at `Y(θ)`. The hypotheses on `Π` are those above, along this circle only: the identity
on the tangent space, range in it, and the continuity of `θ ↦ Π(Y(θ)) N(θ)`. Such a method
compresses to a method of the file above on `2 × 2` matrices, and its data lift:

`ObliqueProjectorRankLowerBound.exists_data_two_pi_mul_le_norm_sub_of_frames` in [`LeanDLRA/Research/ObliqueProjectorRankLowerBound.lean`, lines 756–773](../LeanDLRA/Research/ObliqueProjectorRankLowerBound.lean#L756-L773):

```lean
theorem exists_data_two_pi_mul_le_norm_sub_of_frames {m n κ : Type*} [Fintype m] [Fintype n]
    [Fintype κ] [DecidableEq κ] (W : Matrix m (κ ⊕ Fin 2) ℝ) (Z : Matrix n (κ ⊕ Fin 2) ℝ)
    (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1)
    (proj : Matrix m n ℝ → Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ)
    (hT : ∀ θ, ∀ X ∈ tangentSpaceAt (turningState W Z θ), proj (turningState W Z θ) X = X)
    (hR : ∀ θ X, proj (turningState W Z θ) X ∈ tangentSpaceAt (turningState W Z θ))
    (hC : Continuous fun θ => proj (turningState W Z θ) (turningNormal W Z θ)) {ε : ℝ}
    (hε : 0 ≤ ε) (k : ℕ) :
    ∃ (A A' Y : ℝ → Matrix m n ℝ) (θ₀ s : ℝ), (s = 1 ∨ s = -1) ∧
      (∀ t, Y t = turningState W Z (θ₀ + s * t)) ∧ (∀ t, (Y t).rank = Fintype.card κ + 1) ∧
      (∀ t, HasDerivAt A (A' t) t) ∧ (∀ t, HasDerivAt Y (proj (Y t) (A' t)) t) ∧
      (∀ t, ∃ a : ℝ, A' t - proj (Y t) (A' t) =
        a • (turningNormal W Z (θ₀ + s * t) - proj (Y t) (turningNormal W Z (θ₀ + s * t)))) ∧
      (∀ t, ⟪turningNormal W Z (θ₀ + s * t), A t - Y t⟫ = s * ε) ∧
      A 0 - Y 0 = (s * ε) • turningNormal W Z θ₀ ∧
      2 * π * k * ε ≤ ‖A (2 * π * k) - Y (2 * π * k)‖ ∧
      ((∀ θ, ∃ c : ℝ, proj (turningState W Z θ) (turningNormal W Z θ) =
          c • turningSide W Z θ) → ∀ t, distLR (Fintype.card κ + 1) (A t) ≤ ε)
```

For every method of the class and every `ε ≥ 0`, `k : ℕ`, there are data (with a start angle `θ₀`
and `s = ±1` that depend on the method) with the initial error `s ε N`, the normal component
`⟪N(Y), A - Y⟫ ≡ s ε`, and the error at least `2π k ε` at parameter length `2π k`. The conjunct
`A' - Π(Y) A' = a (N - Π(Y) N)` says that the part of the velocity of the data that the method
discards is a multiple of `N - Π(Y) N`, the kernel direction of `Π(Y)` along `N`; the statement
needs it. Without
it, when `m` or `n` exceeds `r + 1`, data with a growing component along a second normal direction
would meet the other conjuncts for every start angle, and the bound would say nothing about the
method. With it the data are determined by `θ₀` and `s` (the uniqueness is argued on paper, not a
Lean statement). As in the `2 × 2` case, `ε` is the component of the error along the one normal
`N`, not the distance of `A` from the matrices of rank at most `r`, and not the full normal part of
the error; the last conjunct bounds `distLR (κ + 1) (A t) ≤ ε` only in the subclass in which
`Π(Y(θ)) N(θ)` is a multiple of `B(θ)` for every `θ` (the family
`ObliqueProjectorRankLowerBoundExample.turningObliqueProj`). The `example` is `4 × 3` matrices,
rank two, the member with constant `1 / 2` of that family, `ε = 1/10` and one turn.

What is not shown: the parameter length `2π k` is the turning of the tangent space by an identity
for the frame speed that is on paper; Lean has the frame facts `Lᵀ L' = 0` and `‖L'‖ = 1` for
`Y = L Rᵀ` and no definition of the turning. Continuous time, `L = 0`, one circle of states per
pair of frames, and the solution `Y` is shown to be a solution (uniqueness is not formalised). For
`r = min(m, n)` there is no statement. For a general `Π`, a bound of the data in terms of the
best-approximation error is on paper and in numerics only: for `n = r + 1` and small `ε` the data
stay within `(1 + η) ε` of the matrices of rank `r` (single runs for two methods), while for
`n ≥ r + 2` the full normal part exceeds `ε` in the runs and nothing is claimed; `m = r + 1 < n`
would need the transposed family (a remark on paper). The data depend on the method, so the
statement is not a comparison of two methods on common data. The statement is an embedding of the
`2 × 2` statement with `r - 1` frozen modes and a compression of the method, and the remark on the
literature above applies to it unchanged.

**An oblique projector whose discarded part stays in one subspace.** The data of the two previous
paragraphs are pinned in one normal direction. The question is whether the error is at least
`c ε Θ` also when all normal components of the error are at most `ε`. For a method `Ẏ = Π(Y) Ȧ`
the error `D = A - Y` has the velocity `Ḋ = Ȧ - Π(Y) Ȧ`, which lies in the kernel `ker Π(Y)`, a
complement of the tangent space. If the discarded parts `X - Π(Y) X` lie in one subspace `K` for
all `Y` along the path, and `‖X‖ ≤ c ‖X - P(Y) X‖` on `K`, the error does not accumulate. In
[`Research/ParallelKernelErrorBound.lean`](../LeanDLRA/Research/ParallelKernelErrorBound.lean), for every `m × n`, every subspace `K` and
every map `proj` from states to linear maps with `Ẏ = proj(Y) Ȧ`:

`ParallelKernelErrorBound.norm_sub_le_of_forall_sub_mem` in [`LeanDLRA/Research/ParallelKernelErrorBound.lean`, lines 82–88](../LeanDLRA/Research/ParallelKernelErrorBound.lean#L82-L88):

```lean
theorem norm_sub_le_of_forall_sub_mem (K : Submodule ℝ (Matrix m n ℝ))
    (proj : Matrix m n ℝ → Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) {A A' Y : ℝ → Matrix m n ℝ}
    (hA : ∀ t, HasDerivAt A (A' t) t) (hY : ∀ t, HasDerivAt Y (proj (Y t) (A' t)) t)
    (hK : ∀ t X, X - proj (Y t) X ∈ K) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ t, ∀ X ∈ K, ‖X‖ ≤ c * ‖X - tangentProjAt (Y t) X‖) (t : ℝ) :
    ‖A t - Y t‖ ≤ c * ‖A t - Y t - tangentProjAt (Y t) (A t - Y t)‖ +
      (1 + c) * ‖A 0 - Y 0‖
```

The error is at most `c` times its normal part at the end plus `1 + c` times the initial error;
the integral of a frame speed does not occur. The kernel of a fixed-index (DEIM or CUR) tangent
projector is a subspace of this kind where the selection is admissible, and the bound on `c` is
[CarrelEtAl2025, Lemma 4]. The projector of the file is defined for every state. In `ℝ^{3 × 3}`
with `Y(θ) = u(θ) e₁ᵀ`, `Π_J(Y) X = P(Y) X - P(Y) (L (X - P(Y) X) R)`, `L = e₁e₂ᵀ - e₂e₁ᵀ` and
`R = e₃e₂ᵀ - e₂e₃ᵀ`, it is linear, the identity on the tangent space and has its range in the
tangent space at every `Y` (`ParallelKernelErrorBoundExample.complexObliqueProj_of_mem`,
`ParallelKernelErrorBoundExample.complexObliqueProj_mem`). Along the circle the discarded parts
lie in one subspace on which `c = √2`:

`ParallelKernelErrorBoundExample.norm_sub_le_of_circleState` in [`LeanDLRA/Research/ParallelKernelErrorBound.lean`, lines 302–306](../LeanDLRA/Research/ParallelKernelErrorBound.lean#L302-L306):

```lean
theorem norm_sub_le_of_circleState {A A' Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ t, Y t = circleState (φ t)) (hA : ∀ t, HasDerivAt A (A' t) t)
    (hY : ∀ t, HasDerivAt Y (complexObliqueProj (Y t) (A' t)) t) (t : ℝ) :
    ‖A t - Y t‖ ≤ √2 * ‖A t - Y t - tangentProjAt (Y t) (A t - Y t)‖ +
      (1 + √2) * ‖A 0 - Y 0‖
```

Along the circle `Π_J(Y(θ)) N(θ)` is continuous
(`ParallelKernelErrorBoundExample.continuous_complexObliqueProj_circleNormal`), so the method
meets the hypotheses of the lower bound of the previous paragraphs, and the data of that bound
have a large full normal part:

`ParallelKernelErrorBoundExample.exists_data_le_sqrt_two_mul_norm_sub_tangentProjAt` in [`LeanDLRA/Research/ParallelKernelErrorBound.lean`, lines 449–457](../LeanDLRA/Research/ParallelKernelErrorBound.lean#L449-L457):

```lean
theorem exists_data_le_sqrt_two_mul_norm_sub_tangentProjAt {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    ∃ (A A' Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (θ₀ s : ℝ), (s = 1 ∨ s = -1) ∧
      (∀ t, Y t = circleState (θ₀ + s * t)) ∧ (∀ t, HasDerivAt A (A' t) t) ∧
      (∀ t, HasDerivAt Y (complexObliqueProj (Y t) (A' t)) t) ∧
      (∀ t, ⟪circleNormal (θ₀ + s * t), A t - Y t⟫ = s * ε) ∧
      A 0 - Y 0 = (s * ε) • circleNormal θ₀ ∧
      2 * π * k * ε ≤ ‖A (2 * π * k) - Y (2 * π * k)‖ ∧
      (2 * π * k - 1 - √2) * ε ≤ √2 * ‖A (2 * π * k) - Y (2 * π * k) -
        tangentProjAt (Y (2 * π * k)) (A (2 * π * k) - Y (2 * π * k))‖
```

The error is at least `2π k ε` at parameter length `2π k` while the normal component along `N` is
`ε`, and the full normal part is at least `(2π k - 1 - √2) ε / √2` there. From the previous
theorem every data set along this circle with initial error `s ε N` and full normal part at most
`ε` has error at most `(1 + 2√2) ε ≈ 3.83 ε`, less than `2π ε`. So for this method the statement
"error at least `2π k ε` with all normal components at most `ε`" is false for every `k ≥ 1`: a
lower bound `c ε Θ` for all methods of the class in terms of the full normal part cannot hold with
a constant that does not depend on the method, at least on this family of data.

On paper: the same construction for `m × n`, rank `r`, `n = r + 2`; for `n - r` odd no kernel is
constant along the circle; no method that is defined and of class `C¹` on all rank-`r` matrices,
`1 ≤ r < min(m, n)`, has a kernel that is constant on all of them (a counting argument that in a
remark uses the Radon–Hurwitz numbers); and along every closed loop on which the kernel is not
constant there are data with all normal components at most `ε`, zero initial error and error at
least `c k ε` after `k` loops, with `c` depending on the method and the loop, for `ε` below a
bound that depends on `k`.

What is not shown: a constant independent of the method (on the turning circle there is none, and
for `Π_J` the constant is `0` there); the next paragraph has a constant that depends on the
method, `2 / (π √(1 + K²))` for `‖τ‖ ≤ K`; whether a method can make the loop constants small at
the price of a large `‖τ‖` is not examined there. Lean does not state that `Y ↦ Π_J(Y)` is
continuous on the rank-one matrices (so that the method has the regularity of the class is on
paper), that the kernel along the circle equals the subspace (only that the discarded parts lie in
it), an upper bound of the normal part between the loop ends, or anything about the
best-approximation error. The statements are for solutions of the method in the sense that the
prescribed state is a solution; uniqueness is not formalised. Literature: the abstract bound is
the form of [CarrelEtAl2025, Lemma 4 and Theorem 10] (an upper bound that accumulates in time); a
failure of an oblique method on a problem with a large perpendicular residual is reported in
[CarrelGrigori2026, section 6.3], and the explicit kernel is in the proof of [CarrelEtAl2025,
Lemma 4] and in [CarrelGrigori2026, Proposition 4.4]. For the loop theorem and the counting
argument no published statement was found in the searches made. No claim of novelty is made.

**The kernel of an oblique projector must turn, with a constant that depends on the method.** The
paragraph above ends with the question whether a method can make the loop constants small. A
method of the class is `Ẏ = Π(Y) Ȧ`, `Π(Y) = P(Y) - τ(Y) (1 - P(Y))`, with `P` the orthogonal
tangent projector and `τ(Y)` a linear map from the normal space to the tangent space; the kernel
`K(Y) = ker Π(Y)` is a complement of the tangent space. The error `D = A - Y` has the normal part
`d = (1 - P(Y)) D` and the tangential part `e = Π(Y) D`. In the parameter in which the tangent
space turns with unit speed, the turning rate of the kernel at a state `Y` in a direction `V` is
`κ_F(Y; V) = ‖D_V Π(Y) (1 - Π(Y))‖ / ‖D_V P(Y)‖`, a quantity of the field at one state and one
direction; for DLRA (`τ = 0`) it is `1`, as an identity. The analytic half of the statement that
the kernel must turn is in [`Research/KernelTurningBound.lean`](../LeanDLRA/Research/KernelTurningBound.lean). Let `Π` be a
differentiable curve of operators on a real inner product space, `Q(s)` orthogonal projectors with
`Π Q = 0` and `Q (1 - Π) = 1 - Π` (so `Q` projects onto the kernel when `Π` is a projector), and
`κ` a continuous rate with `‖Π' z‖ ≤ κ ‖z‖` on the kernel. Then the part of a vector outside the
range of `Q` moves at most by the integral of the rate:

`KernelTurningBound.norm_sub_apply_le_add_integral_mul` in [`LeanDLRA/Research/KernelTurningBound.lean`, lines 96–102](../LeanDLRA/Research/KernelTurningBound.lean#L96-L102):

```lean
theorem norm_sub_apply_le_add_integral_mul {Pi Pi' Q Q' : ℝ → E →L[ℝ] E} {κ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hQ : ∀ s, IsOrthProj (Q s)) (hQ' : ∀ s, HasDerivAt Q (Q' s) s)
    (hPi' : ∀ s, HasDerivAt Pi (Pi' s) s) (hPiQ : ∀ s x, Pi s (Q s x) = 0)
    (hQPi : ∀ s x, Q s (x - Pi s x) = x - Pi s x) (hκc : Continuous κ)
    (hκ0 : ∀ s ∈ Ico a b, 0 ≤ κ s)
    (hκ : ∀ s ∈ Ico a b, ∀ z, Pi s z = 0 → ‖Pi' s z‖ ≤ κ s * ‖z‖) (X : E) :
    ‖X - Q b X‖ ≤ ‖X - Q a X‖ + (∫ s in a..b, κ s) * ‖X‖
```

If a vector `X ≠ 0` is in the kernel at `a` and in the range of `Π` at `b`, and
`‖Π(b) z‖ ≤ C ‖z‖`:

`KernelTurningBound.one_le_mul_integral_turning_of_ker_of_range` in [`LeanDLRA/Research/KernelTurningBound.lean`, lines 150–157](../LeanDLRA/Research/KernelTurningBound.lean#L150-L157):

```lean
theorem one_le_mul_integral_turning_of_ker_of_range {Pi Pi' Q Q' : ℝ → E →L[ℝ] E} {κ : ℝ → ℝ}
    {a b C : ℝ} (hab : a ≤ b) (hQ : ∀ s, IsOrthProj (Q s)) (hQ' : ∀ s, HasDerivAt Q (Q' s) s)
    (hPi' : ∀ s, HasDerivAt Pi (Pi' s) s) (hPiQ : ∀ s x, Pi s (Q s x) = 0)
    (hQPi : ∀ s x, Q s (x - Pi s x) = x - Pi s x) (hκc : Continuous κ)
    (hκ0 : ∀ s ∈ Ico a b, 0 ≤ κ s)
    (hκ : ∀ s ∈ Ico a b, ∀ z, Pi s z = 0 → ‖Pi' s z‖ ≤ κ s * ‖z‖) {X : E} (hX : X ≠ 0)
    (hXa : Pi a X = 0) (hXb : Pi b X = X) (hC : ∀ z, ‖Pi b z‖ ≤ C * ‖z‖) :
    1 ≤ C * ∫ s in a..b, κ s
```

so the kernel cannot turn at a rate below `1 / (C (b - a))` on all of `[a, b)`
(`KernelTurningBound.one_le_mul_turning_mul_of_ker_of_range`). The `example` of the file is the
quarter circle of `2 × 2` matrices of rank one with `κ = 1`, `C = 1`.

On paper, with this inequality as the last step: for every method of the class that is `C¹` on all
matrices of rank `r`, `1 ≤ r < min(m, n)`, there are a state and a direction with
`κ_F ≥ 2 / (π C)`, `C = sup ‖Π(Y)‖ = sup √(1 + ‖τ(Y)‖²)`, the supremum over the states with one
fixed row space if `m > n - r` and with one fixed column space otherwise. A dimension count gives
a nonzero element of the kernel at a state that is tangent at another state, a Grassmann geodesic
of turning at most `π / 2` joins the two states, and the inequality gives `1 ≤ C ∫ κ_F`. For
`‖τ‖ ≤ K` the constant is `2 / (π √(1 + K²))`: it depends on the method through `K`.

In the other direction, on a short arc through `Y` in the direction `V` the state goes along the
arc and comes back. The monodromy of a there-and-back path is the identity, so no condition on a
monodromy enters, and with the same normal parts in every pass the error at the ends of the passes
grows by the same amount in every pass. On paper: for every `η > 0` there are data with zero
initial error, normal part at most `ε` and error at least `(κ_F - η) ε Θ` at the ends of the
passes, `Θ` the turning travelled; the rate comes within `η` of `κ_F` only for a short arc and a
window of the normal part that is close to an indicator, and with the profile `sin t` it is
`(π/4) κ_F`. One instance is in Lean, in [`Research/ShuttleKernelGrowth.lean`](../LeanDLRA/Research/ShuttleKernelGrowth.lean), for
`3 × 3` matrices of rank one and the methods `Π_ω(Y) X = P(Y) X - ω P(Y) (L (X - P(Y) X) R)` with
the matrices `L`, `R` of the paragraph above (`ω = 0` is DLRA, `ω = 1` is `Π_J`):

`ShuttleKernelGrowthExample.exists_data_shuttle` in [`LeanDLRA/Research/ShuttleKernelGrowth.lean`, lines 281–288](../LeanDLRA/Research/ShuttleKernelGrowth.lean#L281-L288):

```lean
theorem exists_data_shuttle (ω a : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ A A' Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ t, Y t = circleState (a / 2 * (1 - cos t))) ∧ (∀ t, HasDerivAt A (A' t) t) ∧
      (∀ t, HasDerivAt Y (scaledObliqueProj ω (Y t) (A' t)) t) ∧ A 0 = Y 0 ∧
      (∀ t, ‖A t - Y t - tangentProjAt (Y t) (A t - Y t)‖ = ε * |sin t|) ∧
      (∀ t, ‖A t - Y t - tangentProjAt (Y t) (A t - Y t)‖ ≤ ε) ∧
      ∀ k : ℕ, ‖A (k * (2 * π)) - Y (k * (2 * π))‖ =
        π / 4 * |1 - ω ^ 2| * ε * (2 * |a| * k)
```

The solution is the state on the circle moved by `a/2 (1 - cos t)`; the data have zero initial
error, the full normal part `ε |sin t|`, and at `t = 2π k` the error `(π/4) |1 - ω²| ε 2|a| k`.
The statement is one of existence (the data are built in the proof). That `2|a|k` is the turning
of the tangent space and that `|1 - ω²|` is `κ_F` on the circle is on paper and measured
(`κ_F = 0.75, 0.19, 0, 3, 15` at `ω = 0.5, 0.9, 1, 2, 4`); for `ω = ±1` the error at the ends of
the passes is zero.

For the stationary data (error `ε ‖Π(Y)‖` at turning zero) together with the shuttles, on paper:
for every method of the class and every `Θ` there are data with normal part at most `ε`
throughout, zero initial error, turning at most `Θ` and error at least `(1 - η) ε √(2Θ / π)`. This
does not depend on the method, but it is of order `√Θ` and not `Θ`; stationary data alone give
`ε ‖Π‖ ≥ ε`, so the statement says more than that only for `Θ > π/2`.

What is not shown: a bound `c ε Θ` with `c` independent of the method. It would follow from
`sup κ_F ≥ c₀` for every `C¹` method; for `2 × 2` and rank one this holds with `c₀ = 1`. Whether
the factor `1 / C` can be attained by a family with `‖τ‖ → ∞` was not examined. On `3 × 3`
matrices of rank one, a minimisation of a smooth maximum of `κ_F` over the `81` entries of a
matrix that defines a family of methods, from four starts, ended with a maximum of `κ_F` between
`1.09` and `1.16` over `600` fresh directions; no method with a maximum below `1` was met, which
is evidence and no proof. The constant, the shuttle theorem and the corollary are paper proofs;
Lean has the inequality above with the differentiability of the kernel projector as a hypothesis,
and one family of shuttles. Not in Lean: the dimension count, the geodesic, the formula for `κ_F`
through the Weingarten map and `τ`, and `κ_F` as a definition. The statements are in the normal
part along the state of the method; with the distance of the data from the rank-`r` matrices in
its place the constant obtained depends on the method and on `Θ`, and a uniform bound is neither
shown nor excluded. No upper bound is stated: on loops the error can grow geometrically. Methods
that are not defined on all rank-`r` matrices (DEIM, fixed-index CUR) are outside the class.
Literature: the block `D_V P` from the normal to the tangent space is the Weingarten map of the
fixed-rank manifold ([FepponLermusiaux2018, (22) and (31)]); `Π' Π + Π Π' = Π'` and `Π Π' Π = 0`
for every differentiable family of projections, and the transport of the error on the range of
`Π`, are [Schmid2018, Proposition 2.17 and (2.22)]; the expression `B_V - ∇_V τ + τ B_Vᵀ τ` for
`κ_F` is the defect of `τ` from the matrix Riccati equation that graph coordinates of a moving
subspace obey ([BeckEtAl2017, (4)]); `‖Π‖ = √(1 + ‖τ‖²)` is the norm formula for oblique
projections ([CorachEtAl2000, proof of Proposition 7.2]); the test for membership in a tangent
space is in the proof of [CarrelEtAl2025, Lemma 4]. A lower bound over a class of oblique
projector methods, in terms of the turning of the kernel, was not found in the sources read. No
claim of novelty is made.

**Discrete one-step methods: the lower bound with the constant one at every step angle.** The
lower bounds above are in continuous time. In
[`Research/DiscreteTurningLowerBound.lean`](../LeanDLRA/Research/DiscreteTurningLowerBound.lean) a method is a map `Y₊ = step(Y, ΔA)` from
the state and the increment of the data, for `2 × 2` matrices, rank one and a field without
dependence on the state (`L = 0`), with the states `Y(θ) = u(θ) e₁ᵀ` that turn by the angle `h`,
`0 < h < π/2`, in every step. If the fibre of the map over `Y(θ + h)` contains the line along the
old normal `N(θ)`, that is `step(Y(θ), Y(θ + h) - Y(θ) + ν N(θ)) = Y(θ + h)` for all `ν`, then:

`DiscreteTurningLowerBound.exists_data_mul_le_norm_sub` in [`LeanDLRA/Research/DiscreteTurningLowerBound.lean`, lines 450–463](../LeanDLRA/Research/DiscreteTurningLowerBound.lean#L450-L463):

```lean
theorem exists_data_mul_le_norm_sub
    (step : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {ε h : ℝ} (hε : 0 ≤ ε) (h0 : 0 < h) (hh : h < π / 2)
    (hstep : ∀ θ ν : ℝ, step (involuteState θ)
      (involuteState (θ + h) - involuteState θ + ν • loopNormal θ) = involuteState (θ + h)) :
    ∃ A : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ j : ℕ, step (involuteState (j * h)) (A (j + 1) - A j) =
        involuteState ((j + 1 : ℕ) * h)) ∧
      A 0 - involuteState 0 = ε • loopNormal 0 ∧
      (∀ j : ℕ, ⟪loopNormal (j * h), A j - involuteState (j * h)⟫ = ε) ∧
      (∀ j : ℕ, distLR 1 (A j) ≤ ε) ∧
      (∀ j : ℕ, (1 - cos h) * ⟪loopSide (j * h), A j - involuteState (j * h)⟫ =
        ε * sin h * ((cos h)⁻¹ ^ j - 1)) ∧
      ∀ j : ℕ, ε * (j * h) ≤ ‖A j - involuteState (j * h)‖
```

The run of the map is `Y(j h)`, the state turning by `h` in every step. The data have the normal
component `ε` of the error at every step, the initial error `ε N(0)`, and the error after `j`
steps is at least `ε j h`, `j h` being the angle turned, with no term of the order `h` subtracted;
the tangential component of the error is `ε sin h ((cos h)⁻¹^j - 1) / (1 - cos h)`, so for coarse
steps the error is larger. The same data are exhibited for the integrators by the step predicates
of the core. For the basis update and Galerkin integrator with the column space turning:

`DiscreteTurningLowerBound.exists_bug_run_mul_le_norm_sub` in [`LeanDLRA/Research/DiscreteTurningLowerBound.lean`, lines 485–494](../LeanDLRA/Research/DiscreteTurningLowerBound.lean#L485-L494):

```lean
theorem exists_bug_run_mul_le_norm_sub {ε h : ℝ} (hε : 0 ≤ ε) (h0 : 0 < h) (hh : h < π / 2) :
    ∃ A : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ j : ℕ, Exactness.IsBUGIncrementStep (A j) (A (j + 1)) (rotCol (j * h))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0) (rotCol ((j + 1 : ℕ) * h)) 1 (rotCol 0)) ∧
      A 0 - involuteState 0 = ε • loopNormal 0 ∧
      (∀ j : ℕ, ⟪loopNormal (j * h), A j - involuteState (j * h)⟫ = ε) ∧
      (∀ j : ℕ, distLR 1 (A j) ≤ ε) ∧
      (∀ j : ℕ, (1 - cos h) * ⟪loopSide (j * h), A j - involuteState (j * h)⟫ =
        ε * sin h * ((cos h)⁻¹ ^ j - 1)) ∧
      ∀ j : ℕ, ε * (j * h) ≤ ‖A j - involuteState (j * h)‖
```

and `DiscreteTurningLowerBound.exists_ksl_run_mul_le_norm_sub` is the statement for the
projector-splitting integrator (order K, S, L) with the row space turning, that is, with the
transposed data. The statements say that `Exactness.IsBUGIncrementStep` and
`Exactness.IsKSLIncrementStep` hold along the run with the given factors; the factors of a step by
a QR decomposition are not formalised. For the projector-splitting integrator with the column
space turning, and for truncating after the increment, the fibre contains the line along the
normal at the next state, and the pinned data give a different closed form of the tangential
component of the error, `ε sin h (1 - (cos h)^j) / (1 - cos h)` (the Lean statement is
`DiscreteTurningLowerBound.exists_ksl_run_tanErr_eq`):

`DiscreteTurningLowerBound.exists_ksl_run_tanErr_eq` in [`LeanDLRA/Research/DiscreteTurningLowerBound.lean`, lines 560–572](../LeanDLRA/Research/DiscreteTurningLowerBound.lean#L560-L572):

```lean
theorem exists_ksl_run_tanErr_eq {ε : ℝ} (hε : 0 ≤ ε) (h : ℝ) :
    ∃ A : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ j : ℕ, Exactness.IsKSLIncrementStep (A j) (A (j + 1)) (rotCol (j * h))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0) (rotCol ((j + 1 : ℕ) * h)) 1 1 (rotCol 0)) ∧
      A 0 - involuteState 0 = ε • loopNormal 0 ∧
      (∀ j : ℕ, ⟪loopNormal (j * h), A j - involuteState (j * h)⟫ = ε) ∧
      (∀ j : ℕ, distLR 1 (A j) ≤ ε) ∧
      (∀ j : ℕ, (1 - cos h) * ⟪loopSide (j * h), A j - involuteState (j * h)⟫ =
        ε * sin h * (1 - cos h ^ j)) ∧
      (∀ j : ℕ, ‖A j - involuteState (j * h)‖ ^ 2 =
        ε ^ 2 + ⟪loopSide (j * h), A j - involuteState (j * h)⟫ ^ 2) ∧
      (0 < h → h < π → ∀ j : ℕ,
        (1 - cos h) * ‖A j - involuteState (j * h)‖ ≤ ε * (1 - cos h + 2 * sin h))
```

which stays below `ε (1 + 2 sin h / (1 - cos h))`, about `4 ε / h`. Here `ε j h` is not reached
for large `j`: on this family of data the error saturates. On paper the closed form gives
`ε Θ (1 - Θ h / 4 - h² / 8)` as a lower bound at the turning `Θ = j h`, so the loss is a term of
the order `ε Θ² h`; it is one family of data, a lower bound for the worst case only.

For truncating after each increment (any size, any rank), the error of a run is bounded by the
normal parts at the computed states: `‖D_N‖² ≤ ‖D₀‖² + Σ_{j=1}^{N} δ_j²`, which is in Lean as an
energy identity (the paragraph on truncating after the increment, below). With `δ_j ≤ ε` and
`‖D₀‖ ≤ ε` the error is at most `ε √(N + 1)`, whatever the turning is, and on paper the bound is
attained with step angles `atan(ε / β_j)`, `β_j` the tangential component, at the turning
`≈ 2 √N`. So a lower bound of the form `c ε Θ - C h` with `C` independent of `Θ` is false for this
method when `ε` bounds the normal parts at the states and `h` is the mean step angle `Θ / N`. The
attainment and this consequence are paper statements. They are not shown when `ε` only bounds the
distance of the data from the rank-`r` matrices; the paragraph below treats that reading at the
nodes.

What is not shown: the Lean statements are for `2 × 2`, rank one, the circle `u(θ) e₁ᵀ` and its
transpose, a uniform step angle and one direction of turning. In Lean `ε` is the normal component
of the error at the state of the run, not the distance of the data from the rank-one matrices:
`distLR 1 (A j) ≤ ε` holds at the grid points, and between them nothing is claimed. For the
projected Euler method with an oblique step and a retraction the fibre contains the line along
`N + κ(θ) B`, not the old normal, so the theorem does not cover it; on paper, for `h = 2π/M` with
a smallness condition and at the multiples of `M` steps, a cycle argument gives the error at least
`2 k M ε tan(π/M) ≥ 2π k ε`, with one value of `κ` tested. For `C¹` maps in general a sketch gives
`ε Θ - o(1)` as `h → 0`, with the uniform implicit-function step not written out. The runs are
exact-arithmetic existence statements; in double precision the pinned runs are reproduced only
while the tangential component is small against `σ₁`. The statement is not "a lower bound for
every discrete low-rank integrator". Literature: the robust upper bounds of the basis update and
Galerkin and of the projector-splitting integrators are in the normal part of the field near the
solution ([CerutiLubich2022, Theorems 2 and 4]; [LubichVandereyckenWalach2018, Theorem 2]), which
on these data is of the size of the tangential component at the computed state, so there is no
conflict with them; divergence of oblique variants is reported in numerical experiments
[CarrelGrigori2026]. No claim of novelty is made.

**Truncating after the increment: an energy identity, one frame against two frames, split data.**
The scheme `Y_{j+1} =` a best approximation of rank at most `r` of `Y_j + (A_{j+1} - A_j)` sees
only the increments of the data. In [`Research/TruncatedIncrementEnergy.lean`](../LeanDLRA/Research/TruncatedIncrementEnergy.lean), for
`m × n` matrices and every `r`, a best approximation `Z` of `X` satisfies `Z = P(Z) X`
(`TruncatedIncrementEnergy.eq_tangentProjAt_add_sub`), so the scheme is an instance of the
data-driven Galerkin recursion of the core (`DataDriven.norm_sq_err_add_sum`) with the projectors
`P(Y_j)`. With `D_j = A_j - Y_j`:

`TruncatedIncrementEnergy.norm_sub_sq_add_sum_eq` in [`LeanDLRA/Research/TruncatedIncrementEnergy.lean`, lines 70–77](../LeanDLRA/Research/TruncatedIncrementEnergy.lean#L70-L77):

```lean
theorem norm_sub_sq_add_sum_eq {r : ℕ} {A Y : ℕ → Matrix m n ℝ}
    (hr : ∀ j, (Y (j + 1)).rank ≤ r)
    (hbest : ∀ j, ∀ Z : Matrix m n ℝ, Z.rank ≤ r →
      ‖Y j + (A (j + 1) - A j) - Y (j + 1)‖ ≤ ‖Y j + (A (j + 1) - A j) - Z‖) (N : ℕ) :
    ‖A N - Y N‖ ^ 2 +
        ∑ j ∈ Finset.range N, ‖A j - Y j - tangentProjAt (Y (j + 1)) (A j - Y j)‖ ^ 2 =
      ‖A 0 - Y 0‖ ^ 2 +
        ∑ j ∈ Finset.range N, ‖A (j + 1) - tangentProjAt (Y (j + 1)) (A (j + 1))‖ ^ 2
```

The squared error is at most the initial squared error plus the sum of the squared normal parts of
the data at the computed states (`TruncatedIncrementEnergy.norm_sub_sq_le_add_sum`), which is
`‖D₀‖² + N ε²` when the normal parts are at most `ε`
(`TruncatedIncrementEnergy.norm_sub_sq_le_add_mul`), with equality when every error is tangent at
the next state (`TruncatedIncrementEnergy.norm_sub_sq_eq_add_sum_of_tangent`); for all data and
every start such a run exists (`TruncatedIncrementEnergy.exists_run_norm_sub_sq_le_add_sum`). The
bounds that add the norms of the discarded parts add them linearly
([DolbeaultSachsenmaierZoccolan2026, section 4.3]; [RodgersDektorVenturi2022, Theorem 1]); here
the normal parts of the data add in squares, as the discarded parts do for incremental singular
value decompositions with appended columns ([ZhangY2022, Theorem 4.5]; [Staykov2026, Proposition
1]). The `example`s of the file include one with a nonzero normal part (one step, a state that
does not move).

On paper and in numerics, for `2 × 2` matrices, rank one and `L = 0`: let `δ_j` be the normal
component of the error at the state `Y_j`, and `a_j`, `b_j` the angles by which the column and the
row frame turn in step `j`. The scheme leaves the next state free: for every rank-one `Y_{j+1}`
and `|ρ| < σ_{j+1}` the increment `Y_{j+1} - Y_j + ρ N_{j+1}` leads to `Y_{j+1}`, and the kick
`ρ N_{j+1}` is added to the error. Whether the bound `ε √(N + 1)` of the previous paragraph is
attained depends on how many frames turn. With the row frame fixed, `|δ_j| ≤ ε`, column step
angles `h ≤ |a_j| ≤ π/2` and `D₀ = δ₀ N₀`, the error is at most `ε / sin(h/2)` for all `j`,
independently of `N`; the restriction `|a_j| ≤ π/2` is needed, since for larger angles the error
`ε √(N + 1)` occurs with one frame. With both frames turning, for any prescribed column frames
`u_j`, the row frame `v_{j+1} ∥ D_jᵀ u_{j+1}^⊥` and the kick `ε`, `0 < ε < 1`, give `δ_j = ε` and
the error exactly `ε √(N + 1)` for every `N`: the bound is attained at every prescribed column
turning, and the row frame is forced up to sign. At a uniform column angle the data of this family
are not within `ε` of the rank-one matrices (`σ₂(A_j) ≈ ε (1 + ε j/2)`), so the statement is about
the normal component; at alternating column angles `(-1)^j h` the nodes stay within `1.0025 ε` of
rank one in the runs made (`h = 0.1`, `N ε = 60`), without a proof.

For the reading `σ₂(A_j) ≤ ε` at the nodes, with `σ_j = 1`, `σ₁(A_j) ≤ 1.2` and
`‖D₀‖ ≤ ε ≤ 0.005`, the recursion gives on paper `‖D_N‖ ≤ 2.45 ε √(N + 1)` for `N ≤ 0.33 / ε`.
Beyond `N ≈ 1/ε` the bound `ε √(N + 1)` with the constant one fails in the runs: with one kick
rule the error reaches `0.25` at `N ≈ 2/ε` to `2.7 / ε` for `ε = 10⁻³, 10⁻⁴`. For a fixed constant
this is a trend over `ε = 10⁻², 10⁻³, 10⁻⁴` and not a proof, and only the nodes are near rank one;
along the segments the question is open.

The basis update and Galerkin integrator, the projector-splitting integrator, the parallel
integrator and truncation after the increment are state machines of the class of the plane model
below, with the collision `±η N(Y)` on which the state does not move. The basis update and
Galerkin integrator, the projector-splitting integrator and truncation are exact on every rank-one
move, the parallel integrator only on moves with one frame fixed. If kicks and moves are given as
separate steps, one datum serves all four. In [`Research/SplitIncrementGrowth.lean`](../LeanDLRA/Research/SplitIncrementGrowth.lean),
with `β_{j+1} cos(θ_{j+1} - θ_j) = β_j`, `β_{j+1} sin(θ_{j+1} - θ_j) = ε` and `c > 0`:

`SplitIncrementGrowth.exists_split_run` in [`LeanDLRA/Research/SplitIncrementGrowth.lean`, lines 119–138](../LeanDLRA/Research/SplitIncrementGrowth.lean#L119-L138):

```lean
theorem exists_split_run {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) :
    ∃ (θ β : ℕ → ℝ) (P Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ), θ 0 = 0 ∧ β 0 = c ∧
      (∀ j : ℕ, 0 < β j ∧ β (j + 1) * cos (θ (j + 1) - θ j) = β j ∧
        β (j + 1) * sin (θ (j + 1) - θ j) = ε) ∧
      (∀ j : ℕ, P j - involuteState (θ j) = β j • loopSide (θ j) + ε • loopNormal (θ j)) ∧
      (∀ j : ℕ, Q j - P j = involuteState (θ (j + 1)) - involuteState (θ j)) ∧
      (∀ j : ℕ, P (j + 1) - Q j = ε • loopNormal (θ (j + 1))) ∧
      (∀ j : ℕ,
        Exactness.IsBUGIncrementStep (P j) (Q j) (rotCol (θ j))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0) (rotCol (θ (j + 1))) 1 (rotCol 0) ∧
        Exactness.IsKSLIncrementStep (P j) (Q j) (rotCol (θ j))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0) (rotCol (θ (j + 1))) 1 1 (rotCol 0)) ∧
      (∀ j : ℕ,
        Exactness.IsBUGIncrementStep (Q j) (P (j + 1)) (rotCol (θ (j + 1)))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0) (rotCol (θ (j + 1))) 1 (rotCol 0) ∧
        Exactness.IsKSLIncrementStep (Q j) (P (j + 1)) (rotCol (θ (j + 1)))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0) (rotCol (θ (j + 1))) 1 1 (rotCol 0)) ∧
      (∀ j : ℕ, distLR 1 (P j) ≤ ε ∧ distLR 1 (Q j) ≤ ε) ∧
      (∀ j : ℕ, ⟪loopNormal (θ j), P j - involuteState (θ j)⟫ = ε) ∧
      ∀ j : ℕ, ‖P j - involuteState (θ j)‖ ^ 2 = c ^ 2 + (j + 1) * ε ^ 2
```

The data `P_j` (after the kick at the state `Y(θ_j)`) and `Q_j` (after the move to `Y(θ_{j+1})`)
are within `ε` of the rank-one matrices, the normal component at the state is `ε`, the squared
error at `P_j` is `c² + (j + 1) ε²`, and the step predicates of the basis update and Galerkin
integrator and of the projector-splitting integrator hold on every kick and every move with the
factors given. On paper and in numerics: that the QR factors of the factor-based integrators are
these factors, the parallel integrator and truncation, `σ₂ ≤ ε` along the whole polygon, the
turning `Θ_J ≤ π/2 + 2 √J`, the path length `Λ_J ≤ Θ_J + J ε` and the limit of `error / (ε Λ)`,
which is `1 / 2`, for `c → 0`, `ε √J → 0`, `J ε ≪ √J` (measured between `0.478` and `0.535`). On
paper, two data with the mirrored kicks have the same states, so every output has an error of at
least half their distance on one of them; for `c > 0` the two data do not start at one point.

What is not shown: rank `r > 1` and other shapes; the bounds for one frame and for two frames in
Lean (the abstract equality case is Lean, the `2 × 2` runs are not); the strong reading along the
segments; a bound for every discrete integrator (a map that does not leave the next state free is
not covered). The theorem on methods with a continuous state, below, gives nothing at a uniform
step angle. Literature: the scheme and its linear accumulation are in
[DolbeaultSachsenmaierZoccolan2026] and [RodgersDektorVenturi2022]; the attainment of the `√n` law
for incremental singular value decompositions is in [ZhangY2022, section 5.2] and [Staykov2026,
section 4.5]; the principal directions of the error are those of [FepponLermusiaux2018, Theorem
24]. The statements on one frame against two frames, on the strong reading at the nodes and on a
common datum for the four methods were not found in the sources read. No claim of novelty is made.

**Methods with a continuous state: repeated collisions, a plane model.** The classes above fix the
form of the method. For `2 × 2` matrices, rank one and a field without dependence on the state
(`L = 0`), a method is a state set, a start and a map `Φ(Y, Δ)`: the state after the data moved
along a segment with increment `Δ`; the output is any function of the state. Suppose the state has
three continuous parameters (a nonzero rank-one matrix, or a point of `ℝ³`) and `Φ(Y, ·)` is
continuous on the sphere of radius `η` in `ℝ⁴`. By the Borsuk–Ulam theorem there is an increment
`ζ`, `‖ζ‖ = η`, with `Φ(Y, ζ) = Φ(Y, -ζ)`: two data moved by `ζ` and by `-ζ` reach the same state.
In [`Research/AntipodalStateGrowth.lean`](../LeanDLRA/Research/AntipodalStateGrowth.lean), for any real inner product space, one of
the two signs increases the distance of two data by the parallelogram identity:

`AntipodalStateGrowth.norm_sq_add_le_norm_add_sq_or_sub` in [`LeanDLRA/Research/AntipodalStateGrowth.lean`, lines 60–62](../LeanDLRA/Research/AntipodalStateGrowth.lean#L60-L62):

```lean
theorem norm_sq_add_le_norm_add_sq_or_sub (D ζ : E) :
    ‖D‖ ^ 2 + 4 * ‖ζ‖ ^ 2 ≤ ‖D + (2 : ℝ) • ζ‖ ^ 2 ∨
      ‖D‖ ^ 2 + 4 * ‖ζ‖ ^ 2 ≤ ‖D - (2 : ℝ) • ζ‖ ^ 2
```

and, with a collision `ζ` of the state `Y` at hand, the two data differ by at least
`√(‖D‖² + 4 η²)` afterwards (`AntipodalStateGrowth.exists_antipodal_increment`). After `j` rounds
the distance is at least `2 η √j`. The rounds, with the continuation that moves both data by the
same increment so that the states stay equal and a hypothesis on the data stays true, are
`AntipodalStateGrowth.exists_runs_common_state`; the continuation is a hypothesis there. The
Borsuk–Ulam theorem in dimension one is the intermediate value theorem:

`AntipodalStateGrowth.exists_norm_eq_and_eq_neg` in [`LeanDLRA/Research/AntipodalStateGrowth.lean`, lines 169–170](../LeanDLRA/Research/AntipodalStateGrowth.lean#L169-L170):

```lean
theorem exists_norm_eq_and_eq_neg {f : ℂ → ℝ} (hf : Continuous f) {η : ℝ} (hη : 0 ≤ η) :
    ∃ ζ : ℂ, ‖ζ‖ = η ∧ f ζ = f (-ζ)
```

and with it a plane model has no hypothesis except continuity (the unit circle for the rank-one
matrices, a real number for the state, `η` for `ε`, data given by nodes in `ℂ`):

`AntipodalStateGrowth.exists_runs_near_circle` in [`LeanDLRA/Research/AntipodalStateGrowth.lean`, lines 438–448](../LeanDLRA/Research/AntipodalStateGrowth.lean#L438-L448):

```lean
theorem exists_runs_near_circle (Φ : ℝ → ℂ → ℝ) (hΦ : ∀ Y, Continuous (Φ Y)) {η : ℝ}
    (hη : 0 < η) (Y₀ : ℝ) (J : ℕ) :
    ∃ (n : ℕ) (a a' b b' : ℕ → ℂ) (y y' : ℕ → ℝ), n ≤ J ∧ a 0 = 1 ∧ b 0 = 1 ∧ y 0 = Y₀ ∧
      (∀ j, ‖a' j - a j‖ = η ∧ b' j - b j = -(a' j - a j) ∧
        y' j = Φ (y j) (a' j - a j) ∧ y' j = Φ (y j) (b' j - b j) ∧
        a (j + 1) - a' j = b (j + 1) - b' j ∧ y (j + 1) = Φ (y' j) (a (j + 1) - a' j) ∧
        y (j + 1) = Φ (y' j) (b (j + 1) - b' j)) ∧
      (∀ j ≤ n, ‖a j‖ = 1 ∧ ‖b j‖ = 1) ∧
      ∑ j ∈ Finset.range n, ‖a (j + 1) - a' j‖ ≤ 6 * Real.sqrt n ∧
      min (2 * η * Real.sqrt J) (1 - 2 * η) ≤ ‖a n - b n‖ ∧
      ∀ o : ℂ, min (2 * η * Real.sqrt J) (1 - 2 * η) ≤ ‖o - a n‖ + ‖o - b n‖
```

For every `Φ` with continuous `Φ Y` there are two sequences of nodes that start at `1` and lie on
the unit circle or within `η` of it, with the same states at all nodes, common increments of total
length at most `6 √n`, and distance at least `min(2 η √J, 1 - 2 η)`; for every output `o` one of
the two errors is at least `min(η √J, 1/2 - η)`. With the lengths of the kicks the length of each
sequence is at most `7 √J` when `η √J ≤ 1`, so the error is at least `min(η Λ / 7, 1/2 - η)` for a
suitable `J`. The statement is about the nodes: a common increment is one chord, which dips inside
the circle by more than `η` for the early rounds, so the theorem does not say that the data stay
near the circle between the nodes. The `example` of the file is the full conclusion for
`Φ(Y, Δ) = Y + Re Δ`, `η = 1/100`, `J = 2500`. The file imports `LeanDLRA.Research.RankStatePrice`
but uses no declaration of it; it is a model next to the theory, not a statement about the
matrices.

The form of the statement in the paper, for `2 × 2` matrices and rank one (the next paragraph has
a Lean form with the collision as a hypothesis): for every method of the class with a state of
three continuous parameters and a state map that depends continuously on the increment of a
segment, every `ε ≤ ε₀` and every `J` with `ε √J ≤ 1/4` there are two data with `σ₂ ≤ ε`,
`0.8 ≤ σ₁ ≤ 1.2` at all times, path length at most `C √J`, the same state at the end and distance
at least `ε √J`, so that the error of every output is at least `c ε Λ` on one of them, for `Λ ≥ C`
and `ε Λ ≤ c₀` (`C` of the order `10³` in the proof). The proof needs the Borsuk–Ulam theorem for
`S³ → ℝ³`, which the installed Mathlib does not have (in Lean it is the hypothesis (BU) of the
next paragraph), and a continuation in coordinates `z = p + i s`, `w = q + i r` with
`σ₁ = |z| + |w|`, `σ₂ = ||z| - |w||` that tilts the component with the larger perpendicular part
and resets the other only when needed. A continuation that re-centres after every round was run
against one opponent (three values of `J`) and costs a path length that is consistent with growth
like `J` in these runs (not a proof), which would give only the exponent `1 / 2` for that
continuation; nothing is said about other continuations. The rule as proved, run by an independent
implementation, has `Λ / √J` up to `51` against a turning opponent, the variant with threshold
`6 η` at most `4.6`; five methods (projected Euler, the projected equation with Runge–Kutta, an
observer, an oblique projector, a nonlinear update) have error at least `0.34 ε Λ` for `J` from
`16` to `1024` at `ε = 10⁻³`. These runs check the mechanism and not the constants. The upper side
is on paper: for `Λ ≤ c ε^{-1/2}` the projected equation has error at most `C ε (1 + Λ)` on all
data of the class (a bootstrap, constants not computed), so the exponent of `Λ` cannot be raised;
for larger `Λ` no upper bound of the order `ε Λ` is shown for any method, and a two-sided
(minimax) statement is not made.

What is not shown in the paper form: the state of a method with more than three continuous
parameters (buffer modes, a full matrix), a discontinuous update, and a method that takes internal
steps whose composition is not continuous in the increment are outside the class (three adaptive
continuous measurements recover `ℝ⁴` to any accuracy, [KriegNovakUllrich2024, Theorem 1]); the
data depend on the method and are piecewise linear with kicks of length `ε / 2`; nothing is said
about smooth data, `L > 0`, or the turning of the state's frame instead of the path length, and
rank one on `m × n` with data in two rows (Lean) and rank `r` (paper) are in the paragraphs below.
Literature: the one-sphere collision of a continuous state is [AnderssonYehudayoff2025, Lemma 7],
for online algorithms; the case of a state in a surface: the Borsuk–Ulam property of maps from the
sphere `S³` into the torus is [GoncalvesGuaschi2010, Proposition 4], and the lift to the universal
cover of the nonzero rank-one matrices is a standard step that was not found stated. The
repetition of the collision in every round with a choice of sign, the common continuation, and an
error proportional to `ε Λ` for a class of time-dependent low-rank methods were not found in the
searches made (restricted to arXiv and the local texts). The upper bound of [FepponLermusiaux2018,
Theorem 32] carries an exponential weight and a gap hypothesis and does not give the upper side
stated here.

**The accumulation theorem for `2 × 2` matrices in Lean, with the antipodal collision as a
hypothesis.** The paragraph above states the `2 × 2` theorem on paper. It is in Lean for every
method whose state map over one data segment has an antipodal collision, with another continuation
and other constants. A method is a map `Ψ : S → ℝ^{2 × 2} → S` from a state of an arbitrary type
and an increment of the data to the next state (the field does not depend on the state, so the
method sees increments only). The hypothesis (BU) is: for every state `Y` there is `Z` with
`‖Z‖² = 2 η²` and `Ψ Y Z = Ψ Y (-Z)`. It is not derived in Lean. For a state with three continuous
real parameters, that is, a continuous injection into `ℝ³`, and a map `Ψ Y` that is continuous on
the sphere `{‖Z‖² = 2 η²} ≅ S³` of `ℝ⁴`, it follows from the Borsuk–Ulam theorem for maps
`S³ → ℝ³`, which the installed Mathlib does not have (in dimension one it is
`AntipodalStateGrowth.exists_norm_eq_and_eq_neg`). The nonzero real `2 × 2` matrices of rank one
are homeomorphic to a torus times a half line, which embeds in `ℝ³` as a thickened torus (a
remark, not in Lean). For the projected equation, a fixed-rank basis update and Galerkin step and
a projector-splitting step over a segment, (BU) holds without continuity at a nonzero rank-one
state `Y = s u vᵀ`: the increment `c u' v'ᵀ` with `u' ⊥ u`, `v' ⊥ v` is normal, the exact flow is
stationary under it, and the step returns `Y` for `±` it (by hand, not in Lean). It can fail for
maps that are not continuous in the increment ([KriegNovakUllrich2024, Theorem 1]). With the real
matrix `[[p + q, r + s], [r - s, p - q]]` written as the pair `z = p + i s`, `w = q + i r`, one
has `σ₁ = |z| + |w|`, `σ₂ = ||z| - |w||` and `det = |z|² - |w|²`; these are the stretch factors of
`ζ ↦ z̄ ζ + w ζ̄` ([LyuChoi2026, (18) and (19)], for the affine map `A z + B z̄`). In
[`Research/RankOneStateMatrix.lean`](../LeanDLRA/Research/RankOneStateMatrix.lean):

`RankOneStateMatrix.exists_runs_matrix` in [`LeanDLRA/Research/RankOneStateMatrix.lean`, lines 86–109](../LeanDLRA/Research/RankOneStateMatrix.lean#L86-L109):

```lean
theorem exists_runs_matrix (Ψ : S → Matrix (Fin 2) (Fin 2) ℝ → S) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 100) {m : ℕ} (hm : 4 ≤ η * m)
    (hBU : ∀ Y : S, ∃ Z : Matrix (Fin 2) (Fin 2) ℝ, ‖Z‖ ^ 2 = 2 * η ^ 2 ∧ Ψ Y Z = Ψ Y (-Z))
    (Y₀ : S) {A₀ : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A₀.det = 0) (hnorm : ‖A₀‖ = 1) (J : ℕ) :
    ∃ (n : ℕ) (A B : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ℕ → ℕ → S), n ≤ J ∧
      A 0 0 = A₀ ∧ B 0 0 = A₀ ∧ y 0 0 = Y₀ ∧
      (∀ j, A (j + 1) 0 = A j (m + 2) ∧ B (j + 1) 0 = B j (m + 2) ∧
        y (j + 1) 0 = y j (m + 2)) ∧
      (∀ j k, y j (k + 1) = Ψ (y j k) (A j (k + 1) - A j k) ∧
        y j (k + 1) = Ψ (y j k) (B j (k + 1) - B j k)) ∧
      (∀ j < n, ∀ k < m + 2, ∀ t ∈ Icc (0 : ℝ) 1,
        (|(A j k + t • (A j (k + 1) - A j k)).det| ≤ 62 / 10 * η ∧
          3 / 4 ≤ ‖A j k + t • (A j (k + 1) - A j k)‖ ∧
          ‖A j k + t • (A j (k + 1) - A j k)‖ ≤ 9 / 5 ∧
          ∃ R : Matrix (Fin 2) (Fin 2) ℝ, R.det = 0 ∧
            ‖A j k + t • (A j (k + 1) - A j k) - R‖ ≤ 124 / 15 * η) ∧
        (|(B j k + t • (B j (k + 1) - B j k)).det| ≤ 62 / 10 * η ∧
          3 / 4 ≤ ‖B j k + t • (B j (k + 1) - B j k)‖ ∧
          ‖B j k + t • (B j (k + 1) - B j k)‖ ≤ 9 / 5 ∧
          ∃ R : Matrix (Fin 2) (Fin 2) ℝ, R.det = 0 ∧
            ‖B j k + t • (B j (k + 1) - B j k) - R‖ ≤ 124 / 15 * η)) ∧
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (m + 2), ‖A j (k + 1) - A j k‖ ≤ 61 * √n ∧
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (m + 2), ‖B j (k + 1) - B j k‖ ≤ 61 * √n ∧
      √2 * min (2 * η * √J) (1 / 4 - 2 * η) ≤ ‖A n 0 - B n 0‖
```

The two data `A`, `B` have `m + 2` nodes in every round: the increment `±ζ` of (BU), a radial
segment and `m` chords; the sign is the one for which the distance grows (parallelogram law, as in
the paragraph above). The states `y` agree along both data in all rounds. In rounds `0` to `n - 1`
every point of every segment of both data has `|det| ≤ 6.2 η`, `3/4 ≤ ‖·‖ ≤ 9/5` and distance at
most `(124/15) η` from a matrix of determinant zero, so `σ₂ ≤ (124/15) η`; the path length of each
datum is at most `61 √n`; at the end the distance is at least `√2 min(2 η √J, 1/4 - 2 η)`. Every
output that is a function of the state has an error of at least half of it on one of the two. With
`ε = (124/15) η` and `Λ = 61 √J` the error is at least `ε Λ / 357` while this is at most
`1/8 - η`; the form in `ℂ × ℂ`, `RankOneStateGrowth.exists_runs_rankOne_state`, has the path
length `43 √n` and `ε Λ / 356` in the norm of pairs (Frobenius divided by `√2`). The constant of
the paper form of the previous paragraph, `ε Λ / (2 C)` with `C` of the order `10³`, is better
here by a factor between `2.5` and `5.6`.

The continuation keeps three invariants after every round: `|z|² = (1 - |d|²)/4` and
`|w|² = (1 - |e|²)/4` for the difference `(d, e)`, `Re X = Re Y` for `X = z d̄`, `Y = w ē` (both
data of rank one), and side conditions that keep `X`, `Y` away from the radial configuration, in
which `Re X - Re Y` has a saddle and restoring the balance costs `(η / |D|)^{1/2}` instead of
`η / |D|`. Then every round costs `O(η / |D|)` by itself, with no reset and no threshold, and the
rounds add to `42 √n` because the distance is at least `2 η √j` in round `j`. The rotation of a
complex number to a prescribed real part along an arc with monotone real part is
`CircleArcChords.exists_rotation_re`; the length of an arc by the length of its chord, for a
quarter turn and for three eighths of a turn, is `CircleArcChords.abs_mul_norm_le_of_sq_norm_le`
and `CircleArcChords.abs_mul_norm_le_of_sq_norm_le_add` (Jordan-type bounds with the constants
`1.1108` and `1.2752`); the steering of the pair is
`BalancedPairContinuation.exists_steering_amount` and
`BalancedPairContinuation.exists_rotations_balanced`; and one round is
`BalancedPairContinuation.exists_common_path`.

In runs against seven opponents (not methods) with `η = 10⁻³`, one seed, the observed sizes were
`|det| / η ≤ 1.5` against `6.2` proved and `Λ / √J ≤ 1.94` against `43`; evaluating the proved
bound `η √J` with them gives between `0.26 ε Λ` and `0.35 ε Λ`. No error of a method was measured.

What is not shown: (BU) is a hypothesis, derived from continuity only on paper. The theorem is for
`2 × 2`, rank one, a field without dependence on the state, polygonal data built after the method,
kicks of norm `η` and `m ≥ 4/η` chords per round; nothing about smooth data, data that do not
depend on the method, `L > 0`, or rank `r` (two paragraphs below); the case `m × n` with data in
two rows is in the next paragraph. Methods whose map over a segment is not continuous in the
increment (adaptive sub-steps), states of rank one including `0`, and updates that depend on more
than the state and one increment per segment are not covered. A two-sided statement is not one
theorem: the upper bound `TurningFrameConstantRank.norm_sub_le_of_isDLRASolution` bounds the error
by the normal part along the computed state, not by `σ₂` of the data; the step from one to the
other (the bootstrap of the paper form) is a separate Lean theorem for `2 × 2` on data of length
up to about `ε^{-1 / 2}`, with the existence of the solution assumed, and the projected equation
does not keep an error of order `ε Λ` beyond that length (numerics and identities); both are in
the paragraph on the upper side, below. Literature: the collision of a continuous state in one
round, for online algorithms, is [AnderssonYehudayoff2025, Lemma 7], and for a static encoder of
rank-one data [JenkinsonAlvarez2026, Proposition 27]; the growth of a signed sum by `√t` against
any sign rule, by orthogonality, is [BansalEtAl2019, (1)]. The repetition of the collision in
every round with a choice of sign, the common continuation and a lower bound that grows with the
number of rounds for a class of continuous-state methods, in terms of the path length, were not
found in the sources read (the searches are restricted to arXiv and the local texts). No claim of
novelty is made.

**Rank one with data in two rows, in Lean: any row space, any number of columns.** The `2 × 2`
theorem of the previous paragraph has a Lean form for pairs of rows over an arbitrary real inner
product space `V` (`V = ℝⁿ` for `2 × n` matrices), with the Frobenius norm. A pair is
`P = (x, y)`; it has rank at most one iff `c x + s y = 0` for some `(c, s) ≠ 0`. A method is a map
`Φ : S → pairs → S` from a state of an arbitrary type and an increment to the next state (it sees
increments only). The one hypothesis is again (BU): for every state `Y` there is an increment `ζ`
with `‖ζ‖ = η` and `Φ Y ζ = Φ Y (-ζ)`. It is not derived in Lean. For `V = ℝⁿ` it follows from the
Borsuk–Ulam theorem when the states inject continuously into `ℝ^{2n-1}` and `ζ ↦ Φ Y ζ` is
continuous on the sphere of radius `η` of the `2n`-dimensional space of pairs, which the installed
Mathlib does not have. The theorem for pairs is `RowPairStateGrowth.exists_runs_rowPair` in
[`Research/RowPairStateGrowth.lean`](../LeanDLRA/Research/RowPairStateGrowth.lean). In
[`Research/TwoRowStateMatrix.lean`](../LeanDLRA/Research/TwoRowStateMatrix.lean) it is transported to real `m × n` matrices whose
columns lie in the plane of two orthonormal vectors `u₁`, `u₂` of `ℝᵐ` (for `u₁ = e₁`, `u₂ = e₂`
the matrices with zero rows after the second), by the isometry `(x, y) ↦ u₁ xᵀ + u₂ yᵀ`:

`TwoRowStateMatrix.exists_runs_twoRow` in [`LeanDLRA/Research/TwoRowStateMatrix.lean`, lines 161–178](../LeanDLRA/Research/TwoRowStateMatrix.lean#L161-L178):

```lean
theorem exists_runs_twoRow (Ψ : S → Matrix (Fin m) (Fin n) ℝ → S) {η ε : ℝ} (hη : 0 < η)
    (hηε : η < ε) (hη8 : η ≤ 1 / 8) {u₁ u₂ : Fin m → ℝ} (h11 : u₁ ⬝ᵥ u₁ = 1)
    (h22 : u₂ ⬝ᵥ u₂ = 1) (h12 : u₁ ⬝ᵥ u₂ = 0)
    (hBU : ∀ Y : S, ∃ x y : Fin n → ℝ, ‖vecMulVec u₁ x + vecMulVec u₂ y‖ = η ∧
      Ψ Y (vecMulVec u₁ x + vecMulVec u₂ y) = Ψ Y (-(vecMulVec u₁ x + vecMulVec u₂ y)))
    (Y₀ : S) {v : Fin n → ℝ} (hv : v ⬝ᵥ v = 1) (J : ℕ) :
    ∃ (k N : ℕ) (A B : ℕ → Matrix (Fin m) (Fin n) ℝ) (y : ℕ → S), k ≤ J ∧
      A 0 = vecMulVec u₁ v ∧ B 0 = vecMulVec u₁ v ∧ y 0 = Y₀ ∧
      (∀ i < N, y (i + 1) = Ψ (y i) (A (i + 1) - A i) ∧
        y (i + 1) = Ψ (y i) (B (i + 1) - B i)) ∧
      (∀ i < N, ∀ t ∈ Icc (0 : ℝ) 1,
        (∃ R : Matrix (Fin m) (Fin n) ℝ, R.rank ≤ 1 ∧
          ‖A i + t • (A (i + 1) - A i) - R‖ ≤ ε ∧ 7 / 8 ≤ ‖R‖ ∧ ‖R‖ ≤ 9 / 8) ∧
        (∃ R : Matrix (Fin m) (Fin n) ℝ, R.rank ≤ 1 ∧
          ‖B i + t • (B (i + 1) - B i) - R‖ ≤ ε ∧ 7 / 8 ≤ ‖R‖ ∧ ‖R‖ ≤ 9 / 8)) ∧
      ∑ i ∈ Finset.range N, ‖A (i + 1) - A i‖ ≤ 119 * √k ∧
      ∑ i ∈ Finset.range N, ‖B (i + 1) - B i‖ ≤ 119 * √k ∧
      min (2 * η * √J) (1 / 4 - 2 * η) ≤ ‖A N - B N‖
```

The two data `A`, `B` start at `u₁ vᵀ` (a unit vector `v`; every rank-one matrix of Frobenius norm
one has this form, and for `m ≥ 2` a unit vector `u₂ ⊥ u₁` exists; both are left to the user of
the theorem). The states `y` agree at all nodes of both polygons; every point of every segment is
within `ε` of a matrix of rank at most one with norm in `[7/8, 9/8]`; each path has length at most
`119 √k` with `k ≤ J` the number of rounds; the ends are at distance at least
`min(2 η √J, 1/4 - 2 η)`. For `η = 1/8` or `J = 0` that bound is not positive and the statement is
empty. The number `N` of segments is not bounded in the statement. For the singular values:

`TwoRowStateMatrix.singularValues_of_rank_le_one_of_norm_sub_le` in [`LeanDLRA/Research/TwoRowStateMatrix.lean`, lines 133–138](../LeanDLRA/Research/TwoRowStateMatrix.lean#L133-L138):

```lean
theorem singularValues_of_rank_le_one_of_norm_sub_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {P R : Matrix m n ℝ} (hR : R.rank ≤ 1) {ε : ℝ}
    (h : ‖P - R‖ ≤ ε) :
    (toEuclideanLin P).singularValues 1 ≤ ε ∧ ‖R‖ - ε ≤ (toEuclideanLin P).singularValues 0 ∧
      (toEuclideanLin P).singularValues 0 ≤ ‖R‖ + ε
```

so every point of every segment has `σ₂ ≤ ε` and `7/8 - ε ≤ σ₁ ≤ 9/8 + ε`
(`TwoRowStateMatrix.exists_runs_twoRow_singularValues`, `n ≥ 2`);
`TwoRowStateMatrix.exists_runs_fin_two` is the case of all matrices with two rows. An output that
is a function of the common state has an error of at least `min(η √J, 1/8 - η)` on one of the two
data, by the triangle inequality; with `Λ = 119 √J` that is `η Λ / 119` while this is at most
`1/8 - η`. This consequence is not stated as a Lean theorem, and neither is the form `c ε Λ`.

The construction. A difference `D` of the two data is written after a rotation of the two rows by
a unit complex number (the frame) so that the two pairs of rank at most one are
`X = ((ρ/2) (a + χ/2), a + χ/2)` and `Y = (-(ρ/2) (a - χ/2), a - χ/2)`, with difference
`(ρ a, χ)`, `ρ` the norm of the top row of `D` in the frame. A round is: the increment `±ζ` of
(BU) with the sign for which `‖D‖²` grows by at least `4 η²`; then chords of the curve of centres
along `D + 2 τ ζ`, each of length `O(η / (m ρ))`; and, before a chord, whenever `4 ρ < ‖D‖`, a
quarter turn of the frame at fixed `D`, of length at most `14.1`, after which `ρ ≥ (24/25) ‖D‖`.
The quarter turns are not counted; a potential `20 ρ / ‖D‖` is carried instead, and `‖D‖ ≥ 2 η √j`
in round `j`. The length of both paths is then at most `(26.3 + 1/8 + 92) √n ≤ 119 √n`. The
differences from the paper proof of the case `r = 1` of the statement for data in `r + 1` rows
(see the next paragraph): column vectors `h ± (ρ/2) g` instead of unit vectors; frames that change
only by quarter turns instead of turning to the top singular vector of `D`; the reset rule checked
at the nodes of the lift, with thresholds `1 / 4` and `1 / 6`; and the length constant `119` where
the paper proof has `39 √2 + 21 ≈ 76.2`. So the Lean proof is another, coarser construction, and
it does not check the constants of the paper proof (its lemmas on the canonical pair, the frame
change and the count of the resets). The constant `119` was not optimized. A second reading of the
paper proof (rank `r`, all shapes) with runs against hand-made opponents found no gap and no wrong
constant and three corrections of wording, which are in the notes; it is not a formal check.

What is not shown: (BU) is a hypothesis, derived from continuity only on paper. Rank `r ≥ 2` is
not done: it needs the canonical pair with the extra block of rows and its band for `σ_r`, a
transport of that block along a chord, and the frame change for three or more rows, which are the
paper lemmas of the next paragraph. Data are `u₁ xᵀ + u₂ yᵀ` for one fixed orthonormal pair,
polygonal and built after the method, for a field without dependence on the state; nothing about
smooth data, `L > 0`, adaptive sub-steps, an upper bound, or a Lean theorem of the form "error at
least `c ε Λ`". Literature: the sources are those of the two previous paragraphs
([AnderssonYehudayoff2025, Lemma 7], [BansalEtAl2019, (1)]); no further search was made for this
statement. No claim of novelty is made.

**Rank `r` and all shapes: the exact continuation in Lean, the full statement on paper.** For
`m × n` matrices of rank `r`, `1 ≤ r < min(m, n)`, `d = r (m + n - r)` is the dimension of the
rank-`r` matrices. On paper: for every method whose state after a data segment does not separate
some increment `ζ` from `-ζ` in any linear space of increments of dimension `d + 1` (the
assumption (BU⁺); it follows from the Borsuk–Ulam theorem when the state has `d` continuous
parameters and the map of the whole segment is continuous, and it holds for every method that does
not see increments normal to its state, as long as its states have rank exactly `r` with
`σ_r > η`), every `ε ≤ 1/50` and every `J` there are two data with `σ_{r+1} ≤ ε` and all other
singular values in `[0.85, 1.16]` at all times, path length at most `C_{r,m} √J + 2`, the same
state at the end and distance at least `2 η √J`, `η = ε / (8 √(r (m - r)))` (`m ≤ n`), so that the
error of every output is at least `min(η √J, 1/8 - η)` on one of them, that is,
`min(c_{r,m} ε Λ, 1/8 - ε)` for `Λ ≥ 2 C_{r,m} + 4`, with
`C_{r,m} = 8.2 √(r (m - r)) + 39 √r + 20` and `c_{r,m} = 1 / (16 √(r (m - r)) C_{r,m})`, which is
`3.4 · 10⁻⁴` for `4 × 4` and `r = 2`. The constant decreases with the shape. The continuation
charts pairs of matrices of rank `r` with a given difference `D` by a partial isometry at which
`D` is tangent; after a kick the tangency is restored exactly by turning one row of the centre,
provided the kick lies in a space of dimension `d + 1 + |n - m|`, which is just enough for the
antipodal collision; when `D` drifts into the column space of the centre, one column is swapped,
at most `O(√J)` times. A variant for data confined to `r + 1` rows allows kicks without
restriction there, any `η < ε` and the path length `(39 √(r + 1) + 21) √J`; its hypothesis follows
from continuity when `max(m, n) ≥ r (min(m, n) - r) + 1`, in particular for `r = 1`. For `2 × 2`
and `r = 1` it contains the paper form of the previous paragraphs, with the path length constant
`39 √2 + 21 ≤ 77` in place of one of the order `10³`; both are paper proofs.

In [`Research/SplittingContinuation.lean`](../LeanDLRA/Research/SplittingContinuation.lean) the exact linear rebalancing for `r + 1`
rows with a fixed splitting, and the identity that charts the pairs, are in Lean. For every method
with an antipodal collision of Frobenius norm `η` at every state (a hypothesis), a matrix `M` and
vectors `lX`, `lY` with `lX ᵥ* M = -lX`, `lY ᵥ* M = lY`, started at data with `lX ᵥ* A₀ = 0`,
`lY ᵥ* B₀ = 0`:

`SplittingContinuation.exists_runs_rank_le` in [`LeanDLRA/Research/SplittingContinuation.lean`, lines 238–250](../LeanDLRA/Research/SplittingContinuation.lean#L238-L250):

```lean
theorem exists_runs_rank_le {r : ℕ} (Φ : S → Matrix (Fin (r + 1)) (Fin n) ℝ → S) {η : ℝ}
    (hBU : ∀ Y : S, ∃ ζ : Matrix (Fin (r + 1)) (Fin n) ℝ, ‖ζ‖ = η ∧ Φ Y ζ = Φ Y (-ζ))
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) {lX lY : Fin (r + 1) → ℝ} (hlX : lX ≠ 0)
    (hlY : lY ≠ 0) (hX : lX ᵥ* M = -lX) (hY : lY ᵥ* M = lY) (Y₀ : S)
    {A₀ B₀ : Matrix (Fin (r + 1)) (Fin n) ℝ} (hA : lX ᵥ* A₀ = 0) (hB : lY ᵥ* B₀ = 0) :
    ∃ (a a' b b' : ℕ → Matrix (Fin (r + 1)) (Fin n) ℝ) (y y' : ℕ → S),
      a 0 = A₀ ∧ b 0 = B₀ ∧ y 0 = Y₀ ∧
      (∀ j, ‖a' j - a j‖ = η ∧ b' j - b j = -(a' j - a j) ∧
        y' j = Φ (y j) (a' j - a j) ∧ y' j = Φ (y j) (b' j - b j) ∧
        a (j + 1) - a' j = M * (a' j - a j) ∧ b (j + 1) - b' j = M * (a' j - a j) ∧
        y (j + 1) = Φ (y' j) (a (j + 1) - a' j) ∧ y (j + 1) = Φ (y' j) (b (j + 1) - b' j) ∧
        ‖a (j + 1) - a' j‖ ≤ ‖M‖ * η ∧ (a j).rank ≤ r ∧ (b j).rank ≤ r) ∧
      ∀ j : ℕ, ‖A₀ - B₀‖ ^ 2 + 4 * η ^ 2 * j ≤ ‖a j - b j‖ ^ 2
```

There are data `a j`, `b j` of rank at most `r` at all nodes with the same states, the common
increment `M ζ` of norm at most `‖M‖ η` in every round and the distance at least `2 η √j` after
`j` rounds. Its core is `SplittingContinuation.exists_runs_exact_continuation`, which has the
rounds for any continuation `T` with `‖T ζ‖ ≤ C ‖ζ‖` that keeps two predicates `GX`, `GY` of the
data true. On the common-increment segment both data stay within `(1 - t) ‖lX ᵥ* ζ‖` of matrices
annihilated by `lX` (`SplittingContinuation.exists_vecMul_eq_zero_norm_sub_sq_eq_of_segment`), and
a matrix annihilated by a nonzero left vector has rank below the number of rows
(`SplittingContinuation.rank_lt_of_vecMul_eq_zero`). For any shape, with frames `H`, `R` (no
orthonormality needed) and a difference `D` tangent at `H R`:

`SplittingContinuation.rank_le_and_mul_sub_mul_eq_of_tangent` in [`LeanDLRA/Research/SplittingContinuation.lean`, lines 292–298](../LeanDLRA/Research/SplittingContinuation.lean#L292-L298):

```lean
theorem rank_le_and_mul_sub_mul_eq_of_tangent {m r : ℕ} (H : Matrix (Fin m) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin n) ℝ) (D : Matrix (Fin m) (Fin n) ℝ)
    (h : (1 - H * Hᵀ) * D * Rᵀ * R = (1 - H * Hᵀ) * D) :
    ((H + (2 : ℝ)⁻¹ • ((1 - H * Hᵀ) * D * Rᵀ)) * (R + (2 : ℝ)⁻¹ • (Hᵀ * D))).rank ≤ r ∧
      ((H - (2 : ℝ)⁻¹ • ((1 - H * Hᵀ) * D * Rᵀ)) * (R - (2 : ℝ)⁻¹ • (Hᵀ * D))).rank ≤ r ∧
      (H + (2 : ℝ)⁻¹ • ((1 - H * Hᵀ) * D * Rᵀ)) * (R + (2 : ℝ)⁻¹ • (Hᵀ * D)) -
        (H - (2 : ℝ)⁻¹ • ((1 - H * Hᵀ) * D * Rᵀ)) * (R - (2 : ℝ)⁻¹ • (Hᵀ * D)) = D
```

the two products have rank at most `r` and differ by `D`. The theorems for all shapes, and for
`r + 1` rows with `r ≥ 2`, are not in Lean; the case `r = 1` of the variant (data in two rows, any
`m × n` with the columns in a plane) is, with another construction and the constant `119`, in the
previous paragraph. With the splitting fixed, the centre leaves the well-conditioned matrices as
`D` grows, and the Lean theorem bounds no singular value from below; its cost per round is
`‖M‖ η`, which is of the order `2 η / |Dᵀ g|` for the canonical splitting. The canonical pair and
the dependence of the splitting on `D`, the transport of the kernel and the reset with its count,
the polygons, the start round, the Borsuk–Ulam theorem in dimension `d`, the labels of the
restricted kick space and the swap of columns are on paper.

Runs of the variant with `r + 1` rows, `η = 0.9 ε` (`2 × 2`, `2 × 5`, `3 × 3`, `3 × 6`, `4 × 7`),
have `Λ / √J ≤ 8.5` against seven opponents and `σ_{r+1} ≤ 0.9 ε`; runs for all shapes (`2 × 2` to
`6 × 6` and `4 × 6`, `η = ε / (8 √(r (m - r)))`) have `Λ / √J ≤ 9.96` against nine opponents and
`σ_{r+1} ≤ 0.53 ε`. Methods that do not see normal increments (projected Euler, the projected
equation with Runge–Kutta, the basis update and Galerkin step, projector splitting, an observer
with feedback), run on these data, end in the same state; their error is between `0.45 ε Λ` and
`0.47 ε Λ` for the variant with `J ≥ 64`, and at least `0.57 η Λ` and at least `0.025 ε Λ` for the
shapes `4 × 4`, `5 × 5`, `6 × 6` with `J ≥ 256` (two minima, over different rows). The runs check
the mechanism and the formulas, not the constants of the proofs.

What is not shown: the theorem for all shapes and the variant for `r ≥ 2`, a method-independent
constant (it decays with the shape), `L > 0`, smooth data, methods with adaptive sub-steps, and an
upper bound for rank `r`. With unrestricted kicks and `m - r ≥ 2` an opponent can reach pairs
whose normal spaces meet, and an exact common rebalancing after a kick there costs at least
`√(s η) - 1.5 η` for `σ_r ≥ s`, instead of the order `η / ‖D‖`; this bounds exact rebalancing only
and is not a lower bound for constructions with unrestricted kicks. Data confined to `r + 1` rows
give nothing for the whole class when `max(m, n) < r (min(m, n) - r) + 1`, because an exact
encoding method exists on such a data space. Literature: the collision of a continuous state is
[AnderssonYehudayoff2025, Lemma 7]; the factor velocities of the curve of pairs are those of
[KochLubich2007, Proposition 2.1], and the curvature quantities are those of
[FepponLermusiaux2018, Proposition 22 and Theorem 24]. The accumulation for rank `r` and every
shape, with the restricted kick space and the continuation, was not found in the sources read
(arXiv and the local texts). No claim of novelty is made.

**The error of the projected equation along a turning tangent space.** For a field without
dependence on the state, `F(t, Z) = Ȧ(t)`, the error `D = A - Y` of a solution of `Ẏ = P(Y) Ȧ`
satisfies `Ḋ = (1 - P(Y)) Ȧ`, hence `P(Y) Ḋ = 0`, and `P Ṗ P = 0` because `P² = P`. The tangential
part `P D` therefore changes only because the projector turns. In
[`Research/TurningFrameUpperBound.lean`](../LeanDLRA/Research/TurningFrameUpperBound.lean), with the inner-product Grönwall inequality
at rate zero:

`TurningFrameUpperBound.norm_sub_le_of_isDLRASolution` in [`LeanDLRA/Research/TurningFrameUpperBound.lean`, lines 122–132](../LeanDLRA/Research/TurningFrameUpperBound.lean#L122-L132):

```lean
theorem norm_sub_le_of_isDLRASolution {r : ℕ} {A A' Y : ℝ → Matrix m n ℝ}
    {P' : ℝ → Matrix m n ℝ →L[ℝ] Matrix m n ℝ} {ω g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hY : IsDLRASolution r (fun t _ => A' t) Y a b) (hA : ODESolution (fun t _ => A' t) A a b)
    (hPc : ContinuousOn (fun t => tangentProjAt (Y t)) (Icc a b))
    (hP' : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t => tangentProjAt (Y t)) (P' t) (Ici t) t)
    (hω : ∀ t ∈ Ico a b, ∀ X, ‖tangentProjAt (Y t) (P' t (X - tangentProjAt (Y t) X))‖ ≤
      ω t * ‖X - tangentProjAt (Y t) X‖)
    (hg : Continuous g) (hgω : ∀ t ∈ Ico a b, ω t * ‖A t - tangentProjAt (Y t) (A t)‖ ≤ g t)
    (hg0 : ∀ t ∈ Ico a b, 0 ≤ g t) :
    ‖A b - Y b‖ ≤ ‖A b - tangentProjAt (Y b) (A b)‖ + ‖tangentProjAt (Y a) (A a - Y a)‖ +
      ∫ t in a..b, g t
```

The error is at most the normal part of `A` at the end, plus the tangential part of the error at
the start, plus the integral of the frame speed `ω` times the normal part `‖A - P(Y) A‖`
(`g` is any continuous majorant of that product). There is no exponential factor and no normal
velocity. Only the differential equation of `Y` is used; the rank `r` in `IsDLRASolution` plays no
role. In this file the derivative `P'` of `t ↦ tangentProjAt (Y t)` and the bound `ω` for
`‖P P' (1 - P)‖` are hypotheses: they are not derived from the derivative of `Y`, and the formula
`ω = (‖P_U⊥ U̇‖₂² + ‖P_V⊥ V̇‖₂²)^{1/2}` for `Y = U S Vᵀ` is not proved. The abstract form
`TurningFrameUpperBound.norm_apply_le_add_integral` is for a curve of orthogonal projectors and a
curve `D` with `P Ḋ = 0`. The one instance is the family of
[`Research/RankStatePrice.lean`](../LeanDLRA/Research/RankStatePrice.lean) (`2 × 2`, rank one), where `ω = 1`, the normal part is
`ε` at all times, and the bound reads `ε (1 + T)` against the exact error `ε √(1 + T²)`.

What is not shown in this file: Lipschitz fields (`L > 0`); an instance of rank `r ≥ 2`, which
would need the derivative of the tangent projector along `turningState`; the frame speed identity.
The paragraph on the turning-frame bound for Lipschitz fields, below, treats Lipschitz fields
and rank `r ≥ 2` and
derives the hypotheses of this one. The bound of
the projected equation and the lower bound of the previous paragraphs are not a comparison of two
methods on common data, because the data of the lower bound depend on the method.

A state of rank `k ≥ r` whose result is truncated to rank `r` (buffer modes) has the error
`distLR r (A t)` plus twice the error of the state of rank `k`
(`norm_sub_le_distLR_add_two_mul`). With the quasi-optimality bound of
section 3.7 for the rank `k`:

`RankStatePrice.norm_sub_le_distLR_add_two_mul_of_isDLRASolution` in [`LeanDLRA/Research/RankStatePrice.lean`, lines 47–59](../LeanDLRA/Research/RankStatePrice.lean#L47-L59):

```lean
theorem norm_sub_le_distLR_add_two_mul_of_isDLRASolution {k r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A X X' Y : ℝ → Matrix m n ℝ} {a b L μ ρ θ δ : ℝ}
    (hY : IsDLRASolution k F Y a b) (hρ : 0 < ρ) (hL : 0 ≤ L) (hF : IsLipschitzField F L)
    (hA : ODESolution F A a b) (hμ : ∀ t ∈ Ico a b, ‖F t (A t)‖ ≤ μ)
    (hXc : ContinuousOn X (Icc a b)) (hX : ∀ t ∈ Ico a b, HasDerivWithinAt X (X' t) (Ici t) t)
    (hXr : ∀ t ∈ Icc a b, (X t).rank = k)
    (hσ : ∀ t ∈ Icc a b, ρ ≤ (toEuclideanLin (X t)).singularValues (k - 1))
    (hopt : ∀ t ∈ Icc a b, tangentProjAt (X t) (A t - X t) = 0) (hθ : θ < 1)
    (hd : ∀ t ∈ Icc a b, ‖X t - A t‖ ≤ θ * ρ) (hδ : ‖Y a - X a‖ ≤ δ) {t : ℝ} (ht : t ∈ Icc a b)
    {W : Matrix m n ℝ} (hW : ‖W - Y t‖ = distLR r (Y t)) :
    ‖W - A t‖ ≤ distLR r (A t) + 2 * (‖X t - A t‖ +
      Real.exp ((L + μ / ρ + μ / ((1 - θ) * ρ)) * (t - a)) *
        (δ + (L + μ / ((1 - θ) * ρ)) * ∫ s in a..t, ‖X s - A s‖))
```

the singular value `ρ` and the distance of the curve `X` of rank `k` take the place of those of
the rank `r`. The device of keeping more modes than needed and truncating the output is that of
the frequent-directions sketch [GhashamiEtAl2015] (abstract: the bound
`‖A - π_{B_k}(A)‖² ≤ (1 + k/(ℓ - k)) ‖A - A_k‖²` for a sketch with `ℓ > k` rows).

**The turning-frame bound for Lipschitz fields, with the projector derivative derived.** The two
hypotheses of the bound above (the derivative of `t ↦ tangentProjAt (Y t)` and the frame speed)
are discharged for a solution of rank `r` in three files, and the bound is given for `L ≥ 0`. In
[`Research/TurningFrameFactored.lean`](../LeanDLRA/Research/TurningFrameFactored.lean) the bound holds for a field that is
`L`-Lipschitz in the state, for `Y = U S Vᵀ` with differentiable orthonormal factors and `S`
invertible, and `ω` any function with `‖(1 - U Uᵀ) U'‖₂² + ‖(1 - V Vᵀ) V'‖₂² ≤ ω²`
(`TurningFrameFactored.norm_sub_le_of_isDLRASolution_of_factors`; the version for the projectors
onto the column and the row space is
`TurningFrameFactored.norm_sub_le_of_isDLRASolution_of_rangeProj`, and the version with the
derivative of the tangent projector as a hypothesis is
`TurningFrameFactored.norm_sub_le_of_isDLRASolution_of_lipschitz`). In
[`Research/TurningFrameConstantRank.lean`](../LeanDLRA/Research/TurningFrameConstantRank.lean) no factorization and no differentiability
of the projector curve is assumed. The derivative of the projector onto the column space at
locally constant rank is `(1 - Π) Ẏ Y⁺ + ((1 - Π) Ẏ Y⁺)ᵀ`, the formula of Golub and Pereyra,
proved within a set:

`TurningFrameConstantRank.hasDerivWithinAt_rangeProj` in [`LeanDLRA/Research/TurningFrameConstantRank.lean`, lines 267–272](../LeanDLRA/Research/TurningFrameConstantRank.lean#L267-L272):

```lean
theorem hasDerivWithinAt_rangeProj [DecidableEq m] [DecidableEq n] {r : ℕ}
    {Y : ℝ → Matrix m n ℝ} {Y' : Matrix m n ℝ} {s : Set ℝ} {t : ℝ}
    (hY : HasDerivWithinAt Y Y' s t) (hr : ∀ x ∈ s, (Y x).rank = r) (ht : (Y t).rank = r) :
    HasDerivWithinAt (fun x => (Y x).rangeProj)
      ((1 - (Y t).rangeProj) * Y' * (Y t).pinv +
        ((1 - (Y t).rangeProj) * Y' * (Y t).pinv)ᵀ) s t
```

and `TurningFrameConstantRank.continuousOn_rangeProj`,
`TurningFrameConstantRank.norm_rangeProj_sub_le` are the continuity and the Lipschitz bound for
projectors of equal rank. On normal vectors `N` the derivative of the tangent projector satisfies
the identity of the Weingarten map, `P P' N = Π Π' N + N Q' Q`, with the two terms orthogonal
(`TurningFrameFactored.tangent_deriv_apply_of_normal`). The theorem of the file is:

`TurningFrameConstantRank.norm_sub_le_of_isDLRASolution` in [`LeanDLRA/Research/TurningFrameConstantRank.lean`, lines 350–363](../LeanDLRA/Research/TurningFrameConstantRank.lean#L350-L363):

```lean
theorem norm_sub_le_of_isDLRASolution [DecidableEq m] [DecidableEq n] {r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Y : ℝ → Matrix m n ℝ} {ω g : ℝ → ℝ} {L a b : ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hF : IsLipschitzField F L) (hY : IsDLRASolution r F Y a b)
    (hA : ODESolution F A a b) (hω0 : ∀ t ∈ Ico a b, 0 ≤ ω t)
    (hω : ∀ t ∈ Ico a b,
      specNorm ((1 - (Y t).rangeProj) * tangentProjAt (Y t) (F t (Y t)) * (Y t).pinv) ^ 2 +
        specNorm ((1 - (Y t)ᵀ.rangeProj) * (tangentProjAt (Y t) (F t (Y t)))ᵀ *
          (Y t)ᵀ.pinv) ^ 2 ≤ ω t ^ 2)
    (hg : Continuous g)
    (hgω : ∀ t ∈ Ico a b, (L + ω t) * ‖A t - tangentProjAt (Y t) (A t)‖ ≤ g t)
    (hg0 : ∀ t ∈ Ico a b, 0 ≤ g t) :
    ‖A b - Y b‖ ≤ ‖A b - tangentProjAt (Y b) (A b)‖ +
      (Real.exp (L * (b - a)) * ‖tangentProjAt (Y a) (A a - Y a)‖ +
        ∫ t in a..b, Real.exp (L * (b - t)) * g t)
```

with `Π` and `Q` the projectors onto the column and the row space of `Y`, `Y⁺` the pseudo-inverse,
`ω ≥ 0` a bound for the frame speed, `ω² ≥ ‖(1 - Π) P(F) Y⁺‖₂² + ‖(1 - Q) (P(F))ᵀ (Yᵀ)⁺‖₂²`, and
`g` a continuous majorant of `(L + ω) ‖A - P(Y) A‖`. The rank `r` on the whole interval is part of
`IsDLRASolution`. Simpler hypotheses for `ω`:
`TurningFrameConstantRank.norm_sub_le_of_isDLRASolution_of_specNorm_pinv_sub_smul` takes
`‖Y⁺‖₂ ‖P(F) - γ Y‖ ≤ ω` for any scalar `γ`, because a multiple of `Y` in the velocity does not
turn the frame, and `TurningFrameConstantRank.norm_sub_le_of_isDLRASolution_of_singularValue`
takes `ω = μ / ρ` for `‖F(t, Y)‖ ≤ μ` and `σ_r(Y) ≥ ρ`. Neither a singular value gap of `A` nor a
differentiability hypothesis on projectors or factors enters, and the Lipschitz constant alone is
in the exponent.

Instances of rank `κ + 1` in `m × n` matrices: the `2 × 2` involute next to a fixed block of rank
`κ`, one turning column and a constant row frame. For `L = 0`, frame speed `1` and normal part
`ε`:

`TurningFrameFactoredExample.norm_turningData_sub_le` in [`LeanDLRA/Research/TurningFrameFactored.lean`, lines 703–704](../LeanDLRA/Research/TurningFrameFactored.lean#L703-L704):

```lean
theorem norm_turningData_sub_le (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) {ε T : ℝ} (hε : 0 ≤ ε)
    (hT : 0 ≤ T) : ‖turningData W Z ε T - turningState W Z T‖ ≤ ε + ε * T
```

the bound `ε (1 + T)` against the exact error `ε √(1 + T²)`
(`TurningFrameFactoredExample.norm_turningData_sub`), also derived from the constant-rank theorem
in an `example` of that file. With a Lipschitz field `F(t, X) = c X + e^{c t} Ȧ₀`:

`TurningFrameGrowthExample.norm_growthData_sub_le` in [`LeanDLRA/Research/TurningFrameGrowth.lean`, lines 176–179](../LeanDLRA/Research/TurningFrameGrowth.lean#L176-L179):

```lean
theorem norm_growthData_sub_le (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) {c ε T : ℝ} (hc : 0 ≤ c)
    (hε : 0 ≤ ε) (hT : 0 ≤ T) :
    ‖growthData W Z c ε T - growthState W Z c T‖ ≤
      Real.exp (c * T) * ε * (1 + (1 + c) * T)
```

the exact error is `e^{c T} ε √(1 + T²)`, and the ratio of the exact error to the bound tends to
`1/(1 + c)`: the term `c T` of the bound is not attained on this family, so this instance shows
that the hypotheses can hold with `L > 0`, not that the bound is sharp there. The sharpness of the
frame term for `c = 0` is the asymptotic one of the previous paragraph.

What is not shown: that `(‖(1 - Π) P(F) Y⁺‖₂² + ‖(1 - Q) (P(F))ᵀ (Yᵀ)⁺‖₂²)^{1/2}` is the operator
norm of `P P' (1 - P)` (equality needs the top singular vectors; the numerics agree to nine
digits, and Lean has the Pythagorean identity and the inequality), the definitions of `|w|` and of
the turning `Θ` (`ω` is any function above the expression), and the identification of `ω` with a
published curvature. The bound is in the normal part `δ = ‖(1 - P(Y)) A‖` along the state of the
method, not in the best-approximation error: on the involute family `δ = ε` while the distance of
`A` from the rank-`κ + 1` matrices stays below `ε`. The theorem needs a continuous `g`; for a
frame speed that is unbounded, possible for a field that is unbounded in time, it says nothing.
The instances have one turning column and a constant row frame; none has several turning columns
or a turning row frame, and none attains the Lipschitz term. The version with `σ_r(Y) ≥ ρ` has an
`example` for `2 × 2` only. Literature: the formula for the derivative of the projector at
constant rank is classical ([Terray2025, Theorem 5.1], after Golub and Pereyra 1973 and Decell
1974); the identity for `P P' N` is the Weingarten map of the fixed-rank manifold
([FepponLermusiaux2018, Proposition 22], [SeguinCerutiKressner2024, Proposition 5],
[CarrelVanzan2026, Lemma 4.13]); the speed of the tangent space along the state is
[CarrelVanzan2026, Remark 4.17], who use it additively in a bound of the adjoint in an optimal
control problem [CarrelVanzan2026, Theorem 4.15]; the quotient of a speed by the smallest singular
value as the curvature of the state is [GaucklerHairerLubich2017, section 5.1] and
[FepponLermusiaux2018, Theorem 24]. The nearest statement for the state error is
[FepponLermusiaux2018, Theorem 32], in the best-approximation error, with a singular value gap of
the exact solution and the rate in the exponent. A statement for the error along the state of the
method with the frame speed outside the exponential and the rate `L` alone in it was not found in
the texts read; Feppon and Lermusiaux (SIAM J. Matrix Anal. Appl. 2019) was not read. The
instances are elementary consequences of the `2 × 2` family. No claim of novelty is made.

**The projected equation on `2 × 2` data near rank one: the upper side on short data, and its
limit.** The lower bound of the paragraphs above is for the class of methods with (BU). For the
projected equation itself on `2 × 2` data, write `A` in the frame of a rank-one state
`Y = s u vᵀ`: `A = x u vᵀ + β u v⊥ᵀ + γ u⊥ vᵀ + d u⊥ v⊥ᵀ`. Then `A - P(Y) A = d u⊥ v⊥ᵀ` and
`x d - β γ = det A`, so the normal part of the data along the state is `|d| = |det A + β γ| / |x|`
with `|β γ| ≤ ‖A - Y‖² / 2`. It is bounded by `|det A|` plus a multiple of the squared error, not
by the distance of `A` from the rank-one matrices alone. In
[`Research/ProjectedErrorBootstrap.lean`](../LeanDLRA/Research/ProjectedErrorBootstrap.lean):

`ProjectedErrorBootstrap.norm_sub_tangentProjAt_sq_mul_le` in [`LeanDLRA/Research/ProjectedErrorBootstrap.lean`, lines 136–139](../LeanDLRA/Research/ProjectedErrorBootstrap.lean#L136-L139):

```lean
theorem norm_sub_tangentProjAt_sq_mul_le {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.rank = 1)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A - tangentProjAt Y A‖ ^ 2 * (‖A‖ ^ 2 - ‖A - Y‖ ^ 2) ≤
      (|A.det| + ‖A - Y‖ ^ 2 / 2) ^ 2
```

(an `example` shows that its quadratic term is attained up to a factor `(1 + t²/2)²`), and with
`ProjectedErrorBootstrap.specNorm_pinv_mul_norm_le` (`‖Y⁺‖₂ ‖Y‖ ≤ 1` at rank one), inserted into
the bound of `TurningFrameConstantRank` (error at most the normal part plus the integral of the
frame speed times the normal part), after which the quadratic inequality is closed:

`ProjectedErrorBootstrap.norm_sub_le_of_isDLRASolution_of_abs_det_le` in [`LeanDLRA/Research/ProjectedErrorBootstrap.lean`, lines 284–290](../LeanDLRA/Research/ProjectedErrorBootstrap.lean#L284-L290):

```lean
theorem norm_sub_le_of_isDLRASolution_of_abs_det_le {A A' Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {κ μ T : ℝ} (hκ : 0 < κ) (hμ0 : 0 ≤ μ) (hA : ODESolution (fun t _ => A' t) A 0 T)
    (hY : IsDLRASolution 1 (fun t _ => A' t) Y 0 T)
    (h0 : tangentProjAt (Y 0) (A 0 - Y 0) = 0) (h0' : ‖A 0 - Y 0‖ ≤ 2 * κ)
    (hμ : ∀ t ∈ Ico 0 T, ‖A' t‖ ≤ μ) (hdet : ∀ t ∈ Icc 0 T, |(A t).det| ≤ κ)
    (hnorm : ∀ t ∈ Icc 0 T, 3 / 4 ≤ ‖A t‖) (hsmall : 27 * κ * (1 + 2 * μ * T) ^ 2 ≤ 2) :
    ∀ t ∈ Icc 0 T, ‖A t - Y t‖ ≤ 2 * κ * (1 + 2 * μ * t)
```

So for data of speed at most `μ`, `|det A| ≤ κ` and `‖A‖ ≥ 3/4`, and a rank-one solution `Y` of
the projected equation with an initial error that is normal and at most `2 κ`, the error is at
most `2 κ (1 + 2 μ t)` as long as `27 κ (1 + 2 μ T)² ≤ 2`. With `κ = σ₁ σ₂` and `Λ = μ T` this is
an error of order `ε (1 + Λ)` for `Λ` up to about `0.13 κ^{-1 / 2}`; the constants `2` and `27`
are not optimized. The existence of the solution `Y` is a hypothesis. For the data of
[`Research/RankOneStateMatrix.lean`](../LeanDLRA/Research/RankOneStateMatrix.lean) (`|det| ≤ 6.2 η` and `‖·‖ ≥ 3/4` in rounds `0` to
`n - 1`), `ProjectedErrorBootstrap.norm_sub_le_of_abs_det_le_of_length` gives the error at most
`12.4 η (1 + 2 Λ)` while `167.4 η (1 + 2 Λ)² ≤ 2`. The two sides are separate theorems and are not
one statement: on such data the lower bound says `√2 η √J` for every method with (BU) (Lean,
`Λ ≤ 61 √J`), the upper bound says `12.4 η (1 + 2 Λ)` for the projected equation (Lean, existence
of its solution assumed), and a joint theorem is missing three things: the data of the lower bound
are polygons at the nodes and the upper bound is for a parametrized curve, existence of the
solution along that curve, and (BU) for the segment map of the projected equation itself (the
lower bound is for an abstract method).

Beyond `Λ ~ ε^{-1 / 2}` the projected equation does not have an error of order `ε Λ`. This is
exact identities and numerics, not a Lean statement. With the data at `σ₁ ∈ [1, 1.15]`, constant
`det A = ε` and `σ₂ ≤ ε`, the normal part along the state is `(ε + β γ) / x`; with controls
`(β, -γ)` normalized, the product `β γ` of the two off-diagonal error components is conserved, the
normal part is constant and equal to `(ε + β γ) / σ` instead of `ε`, and the larger of `β`, `γ`
grows by that amount per unit of frame angle, so the error `e` grows at the rate of about
`ε + e²/2` per unit length. The data are built together with the state (they depend on the
method), and the growth phase needs the controls to land with `|α|` much smaller than the normal
part; a landing error of the size of the normal part turns the growth into a rotation and the
error stalls. Runs (RK4 for data and state together, `dt = 0.01`, one opponent) for `ε = 10⁻³` to
`10⁻⁶`: the solution that starts at the truncation of `A(0)` reaches error `0.2` at
`Λ* ≈ 3.5 ε^{-1 / 2}` to `4.6 ε^{-1 / 2}` (`Λ* ε^{1/2}` between `3.54` and `4.64`), the ratio
error / `ε Λ*` is between `1.7` and `1.8` at `10⁻³`, `4.8` and `5.05` at `10⁻⁴`, `13.7` and `15.5`
at `10⁻⁵`, `43` and `49` at `10⁻⁶`, so it grows like `ε^{-1 / 2}`; `σ₂ ≤ 1.00002 ε` throughout (at
most `ε` for `ε ≥ 10⁻⁵`). Up to `Λ = 150` at `ε = 10⁻⁴` the error is below `ε (1 + Λ)`, as the
bound says; at `Λ = 390` the bound `2 κ (1 + 2 Λ)`, extended beyond its range, is exceeded. The
constants `0.13` (proved) and about `4` (data found) differ by a factor of about `34`; the
complete proof of the length `C ε^{-1 / 2}` (control of the rotation phases) is not written.

One-step methods that agree with the projected flow at first order (truncation of `Y + ΔA`,
truncation of `Y + P(Y) ΔA`, first-order projector splitting) were run in closed loop (the
opponent works in the frame of the attacked method's own state at every step; polygons with `σ₂`
checked at nodes and midpoints). For increments up to `0.005` at `ε = 10⁻³` and up to `0.001` at
`ε = 10⁻⁴` all three reach error `0.2` at `Λ ≈ 3.8 ε^{-1 / 2}` to `4.2 ε^{-1 / 2}`, as the flow
does. With larger increments the two methods that see the full increment were not driven to `0.2`
within `12 ε^{-1 / 2}` by this opponent (error `0.11 ε Λ` at `Λ = 1200`, `ε = 10⁻⁴`); that is an
observation about one opponent, not a robustness statement, because the opponent chooses the
increments. Replaying the datum of these runs without feedback did not break these methods; other
data fixed in advance do (next paragraphs).

Whether some method with (BU) has an error of order `ε Λ` for `ε^{-1 / 2} ≪ Λ ≤ c₀ / ε` is open. A
heuristic accounting in the language of the lower-bound construction: if the collisions satisfy
`|⟨D, ζ⟩| ≥ a ‖D‖ η` for the difference `D` of two data with one state, `‖D‖` grows at a rate of
order `η + a ‖D‖` per unit length, so a method with error of order `ε Λ` on the whole range needs
collisions orthogonal to `D` up to `a ≲ ε / ‖D‖`, while the collisions of the projected equation
have `a` of the size of the offset of the state from the midpoint of the pair. A paper sketch (not
a proof): a method with a positively homogeneous first-order term must be linear in the increment
up to `O(ε)` (a triangle loop moves the state by `|g|` per loop with `σ₂ ≤ ε` throughout), a
linear one is an oblique projection with a tilt that must be `≲ 1 / Λ`, and what remains is the
projected equation, which fails; its steps are not proved, and the second one is false as stated:
a radial tilt `c u vᵀ` with `|c| < 1` has a linear part that preserves the norm of the error, and
it fails only at second order (on an involute with `sign(det) = sign(c)` the error reaches `0.2`
at a length of order `(|c| ε)^{-1 / 2}`; numerics and a computation on paper). Methods without a
first-order expansion, with a state that is not a rank-one matrix, or not consistent under
subdivision of a segment are outside the sketch, and for them only `c ε Λ` is known and no upper
bound.

A datum fixed in advance breaks the projected equation (numerics and an averaged equation, not a
proof): `A(t) = R(t) diag(1, ε) R(r t)`, with constant singular values `1` and `ε` and the two
frames turning in opposite senses at the speeds `1` and `r`. From the truncation of `A(0)` the
error of the projected equation reaches `0.2` at `Λ ≈ 142`, `500`, `1636` for `r = 0.618` and
`ε = 10⁻³`, `10⁻⁴`, `10⁻⁵`, and at about `3.4 ε^{-1 / 2}` to `3.5 ε^{-1 / 2}` for `r = 0.3`, within
`0.3 %` of what an averaged Riccati equation predicts. So the failure needs no feedback. Among the
one-step maps tried at equal work (truncation of `Y + ΔA`, first-order projector splitting in
either order of its substeps, the fixed-rank BUG step; first-order versions written for the runs,
`2 × 2`, field `Ȧ` only), none is safe with increments at a fixed multiple of `ε^{1 / 2}`: for
`r = 0.9` and `ε = 10⁻⁴` truncation reaches error `1.42` with increments `6 ε^{1 / 2}` to
`10 ε^{1 / 2}`. These are observations on the data tried, not a lower bound.

On a subclass there is an upper bound for every length. A matrix with two rows is a pair `(a, b)`;
the method keeps the first row of the data and projects the second row of the state, moved by the
increment, onto the line of the new first row:

`RowLockError.norm_sub_le_of_rowLock` in [`LeanDLRA/Research/RowLockError.lean`, lines 101–106](../LeanDLRA/Research/RowLockError.lean#L101-L106):

```lean
theorem norm_sub_le_of_rowLock {a b y : ℕ → E} {κ c : ℝ} (hc : 0 < c) (ha : ∀ n, c ≤ ‖a n‖)
    (hb : ∀ n, ‖b n - (inner ℝ (a n) (b n) / ‖a n‖ ^ 2) • a n‖ ≤ κ)
    (h0 : y 0 = (inner ℝ (a 0) (b 0) / ‖a 0‖ ^ 2) • a 0)
    (hy : ∀ n, y (n + 1) =
      (inner ℝ (a (n + 1)) (y n + (b (n + 1) - b n)) / ‖a (n + 1)‖ ^ 2) • a (n + 1))
    (N : ℕ) : ‖b N - y N‖ ≤ κ + κ / c * ∑ n ∈ range N, ‖a (n + 1) - a n‖
```

If the first row has norm at least `c > 0` and the second row stays within `κ` of the line of the
first at the nodes, the error is at most `κ + (κ / c) Σ ‖a (n + 1) - a n‖`, with no condition on
the size of the increments or on the length and no quadratic term. If moreover every step that
turns the first row turns its line by an angle in `[φ, π - φ]`, the error stays at most
`κ (1 + cot (φ / 2))` for every length:

`RowLockError.norm_sub_le_of_rowLock_of_turn` in [`LeanDLRA/Research/RowLockError.lean`, lines 145–153](../LeanDLRA/Research/RowLockError.lean#L145-L153):

```lean
theorem norm_sub_le_of_rowLock_of_turn {a b y : ℕ → E} {κ R : ℝ} (hR0 : 0 ≤ R)
    (ha : ∀ n, a n ≠ 0)
    (hb : ∀ n, ‖b n - (inner ℝ (a n) (b n) / ‖a n‖ ^ 2) • a n‖ ≤ κ)
    (h0 : y 0 = (inner ℝ (a 0) (b 0) / ‖a 0‖ ^ 2) • a 0)
    (hy : ∀ n, y (n + 1) =
      (inner ℝ (a (n + 1)) (y n + (b (n + 1) - b n)) / ‖a (n + 1)‖ ^ 2) • a (n + 1))
    (hR : ∀ n, κ * ‖a (n + 1) - (inner ℝ (a n) (a (n + 1)) / ‖a n‖ ^ 2) • a n‖ ≤
      R * (‖a (n + 1)‖ - |inner ℝ (a n) (a (n + 1))| / ‖a n‖))
    (N : ℕ) : ‖b N - y N‖ ≤ κ + R
```

The method satisfies (BU) at every state with `a ≠ 0` and for every size of the increment
(`RowLockError.inner_div_smul_add_eq_sub`). The statements are for sequences of two rows at the
nodes, with the step of the method as a hypothesis, not for matrices with a singular-value
hypothesis. For `2 × 2` data near rank one the subclass consists of the data whose column
direction keeps a fixed angle from the second coordinate axis; the data of the lower bounds above
turn that direction by quarter turns and are outside it, and no lower bound on the subclass is
known. Switching the kept row with hysteresis keeps (BU) but fails: in closed loop the error
reaches `0.2` at `Λ ≈ 13` to `24` for `ε = 10⁻³` to `10⁻⁵` (numerics, one opponent).

What is not shown: the upper bound is for `2 × 2`, rank one, `L = 0`, in `|det A|` and the
Frobenius norm of `A`, with a hypothesis of existence of the solution; no single theorem contains
both sides; the failure beyond `ε^{-1 / 2}` is not in Lean (only the static inequality and an
`example` with `det A = 0` are), and the data start at `diag(1, ε)` with the state `diag(1, 0)` (a
start of rank one needs one more segment of length `ε`); the closed-loop runs are one opponent
each; the largest error of the projected equation for lengths between the two constants was not
examined. Literature: the upper bound of [FepponLermusiaux2018, Theorem 32] carries an exponential
weight and a gap hypothesis; no literature search was made for the long-data statements, and
nothing here is claimed to be absent from the literature. No claim of novelty is made.

**Tolerance truncation in time stepping: the rank freezes.** Let `Y_{k+1} = T_ϑ(Z_k)` be a step
followed by the truncated singular value decomposition at the tolerance rank `epsRank ϑ` (the
truncation of the rank-adaptive BUG integrator [CerutiKuschLubich2022]). In
[`Research/DynamicRecompression.lean`](../LeanDLRA/Research/DynamicRecompression.lean):

`DynamicRecompression.rank_truncation_epsRank_le_of_norm_sub_le` in [`LeanDLRA/Research/DynamicRecompression.lean`, lines 74–75](../LeanDLRA/Research/DynamicRecompression.lean#L74-L75):

```lean
theorem rank_truncation_epsRank_le_of_norm_sub_le {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {Y Z : Matrix m n ℝ}
    (h : ‖Z - Y‖ ≤ ϑ) : (truncation Z (epsRank ϑ Z)).rank ≤ Y.rank
```

If the matrix that is truncated lies within `ϑ` of the previous iterate, the rank does not grow:
the iterate itself is a competitor within the tolerance. For a step-truncation method or an
augmented BUG step, `‖Z_k - Y_k‖` is at most the step size times a bound of the field. A tolerance
that does not decrease with the step size therefore freezes the rank, and the error stays above the
distance of every matrix, in particular of the exact solution, from the matrices of the initial
rank:

`DynamicRecompression.rank_le_rank_zero_of_forall_norm_sub_le` in [`LeanDLRA/Research/DynamicRecompression.lean`, lines 81–83](../LeanDLRA/Research/DynamicRecompression.lean#L81-L83):

```lean
theorem rank_le_rank_zero_of_forall_norm_sub_le {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {N : ℕ}
    {Y Z : ℕ → Matrix m n ℝ} (hY : ∀ k < N, Y (k + 1) = truncation (Z k) (epsRank ϑ (Z k)))
    (hZ : ∀ k < N, ‖Z k - Y k‖ ≤ ϑ) : ∀ k ≤ N, (Y k).rank ≤ (Y 0).rank
```

`DynamicRecompression.distLR_le_norm_sub_of_forall_norm_sub_le` in [`LeanDLRA/Research/DynamicRecompression.lean`, lines 96–99](../LeanDLRA/Research/DynamicRecompression.lean#L96-L99):

```lean
theorem distLR_le_norm_sub_of_forall_norm_sub_le {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {N : ℕ}
    {Y Z : ℕ → Matrix m n ℝ} (hY : ∀ k < N, Y (k + 1) = truncation (Z k) (epsRank ϑ (Z k)))
    (hZ : ∀ k < N, ‖Z k - Y k‖ ≤ ϑ) (A : Matrix m n ℝ) {k : ℕ} (hk : k ≤ N) :
    distLR (Y 0).rank A ≤ ‖A - Y k‖
```

For step truncation of exact increments `A (k+1) - A k` the error is at most the start error plus
`k ϑ`, and this is attained:

`DynamicRecompression.norm_sub_le_add_mul_of_stepTruncation` in [`LeanDLRA/Research/DynamicRecompression.lean`, lines 105–108](../LeanDLRA/Research/DynamicRecompression.lean#L105-L108):

```lean
theorem norm_sub_le_add_mul_of_stepTruncation {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {N : ℕ}
    {A Y : ℕ → Matrix m n ℝ} (hY : ∀ k < N, Y (k + 1) = truncation (Y k + (A (k + 1) - A k))
          (epsRank ϑ (Y k + (A (k + 1) - A k)))) :
    ∀ k ≤ N, ‖A k - Y k‖ ≤ ‖A 0 - Y 0‖ + k * ϑ
```

`DynamicRecompression.exists_stepTruncation_norm_sub_eq_mul` in [`LeanDLRA/Research/DynamicRecompression.lean`, lines 247–252](../LeanDLRA/Research/DynamicRecompression.lean#L247-L252):

```lean
theorem exists_stepTruncation_norm_sub_eq_mul {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {N : ℕ} (hN : N * ϑ ≤ 1) :
    ∃ A Y : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      A 0 = diagonal ![1, 0] ∧ Y 0 = A 0 ∧
      (∀ k, Y (k + 1) = truncation (Y k + (A (k + 1) - A k))
            (epsRank ϑ (Y k + (A (k + 1) - A k)))) ∧
      ∀ k ≤ N, (Y k).rank ≤ 1 ∧ ‖A k - Y k‖ = k * ϑ
```

The start is `diag(1, 0)`, the spectral gap at the cut is one, and `N ϑ ≤ 1`. The term `n ϑ` of
the error bound of [CerutiKuschLubich2022, Thm. 2] is therefore attained with the constant one for
a method that decides from the truncated iterate alone
(`DynamicRecompression.norm_sub_eq_mul_of_stepTruncation` is the version from the start zero). What
is not shown: the freeze is a statement for the truncation rule `T_ϑ` with a fixed `ϑ` and for
sequences with `‖Z_k - Y_k‖ ≤ ϑ`; it does not say how a rank-adaptive integrator with a tolerance
tied to the step size behaves.

**Recompression: the rank sandwich.** Let `V_{k+1} = V_k + h F_k(W_k)` be an explicit Euler
sequence whose field is evaluated at matrices `W_k` with `‖W_k - V_k‖ ≤ η_k` (in an application
`W_k` is the iterate `Y_k` plus a reconstruction of the remainder `V_k - Y_k` from a linear
sketch, and `V_k` is never formed), and let `Y_{k+1} = T_θ(W_k + h F_k(W_k))`. With `ζ_k = η_k +
E_{k+1}` for any solution `E` of `E_{k+1} ≥ (1 + h L) E_k + h L η_k + δ_k`:

`DynamicRecompression.norm_sub_le_and_epsRank_le_rank_and_rank_le_epsRank` in [`LeanDLRA/Research/DynamicRecompression.lean`, lines 206–220](../LeanDLRA/Research/DynamicRecompression.lean#L206-L220):

```lean
theorem norm_sub_le_and_epsRank_le_rank_and_rank_le_epsRank
    {F : ℕ → Matrix m n ℝ → Matrix m n ℝ} {h L θ : ℝ}
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hθ : 0 ≤ θ)
    (hF : ∀ k X X', ‖F k X - F k X'‖ ≤ L * ‖X - X'‖) {N : ℕ}
    {A V W Y : ℕ → Matrix m n ℝ} {δ η E : ℕ → ℝ}
    (hA : ∀ k < N, ‖A (k + 1) - (A k + h • F k (A k))‖ ≤ δ k)
    (hV : ∀ k < N, V (k + 1) = V k + h • F k (W k))
    (hW : ∀ k < N, ‖W k - V k‖ ≤ η k)
    (hY : ∀ k < N, Y (k + 1) = truncation (W k + h • F k (W k)) (epsRank θ (W k + h • F k (W k))))
    (hE0 : ‖V 0 - A 0‖ ≤ E 0)
    (hE : ∀ k < N, (1 + h * L) * E k + h * L * η k + δ k ≤ E (k + 1)) :
    ∀ k < N, ‖Y (k + 1) - A (k + 1)‖ ≤ θ + (η k + E (k + 1)) ∧
      epsRank (θ + (η k + E (k + 1))) (A (k + 1)) ≤ (Y (k + 1)).rank ∧
      (η k + E (k + 1) ≤ θ →
        (Y (k + 1)).rank ≤ epsRank (θ - (η k + E (k + 1))) (A (k + 1)))
```

The error is at most `θ + ζ_k`, and the rank of `Y_{k+1}` is between the `(θ + ζ_k)`-rank and the
`(θ - ζ_k)`-rank of the exact `A (k+1)`. The tolerance `θ` enters once and is not multiplied by the
number of steps; the reconstruction errors enter through the Lipschitz constant only. The
statement has the form of the recompression lemma of Bachmayr and Dahmen
[BachmayrDahmen2013, Lemma 2] for a stationary iteration (for matrices `epsRank_sandwich`).

**Ranks of truncated backward Euler runs through the Loewner order.** In
[`Research/LoewnerRank.lean`](../LeanDLRA/Research/LoewnerRank.lean), for symmetric positive semidefinite matrices
`0 ⪯ Y ⪯ X` the `ε`-rank is monotone:

`LoewnerRank.epsRank_le_epsRank_of_posSemidef` in [`LeanDLRA/Research/LoewnerRank.lean`, lines 122–123](../LeanDLRA/Research/LoewnerRank.lean#L122-L123):

```lean
theorem epsRank_le_epsRank_of_posSemidef {X Y : Matrix n n ℝ} (hY : Y.PosSemidef)
    (hXY : (X - Y).PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) : epsRank ε Y ≤ epsRank ε X
```

(`LoewnerRank.distLR_le_distLR_of_posSemidef` is the same for the distance). The proof needs no
eigenvalues: for a best approximation of `X` with row space spanned by `V`, a generalised Schur
complement `S` of `Y` satisfies `0 ⪯ S ⪯ Y`, `rank (Y - S) ≤ r` and `S V = 0`. The backward Euler
step of the differential Lyapunov equation `A' = -PA - AP + F` with `P ⪰ 0`,
`X₁ + h (P X₁ + X₁ P) = X₀ + h F`, is monotone in the Loewner order
(`LoewnerRank.posSemidef_of_add_smul_lyapunov`). A truncation `Y_{j+1}` of the step `Ŷ_{j+1}` from
`Y_j` that is below `Ŷ_{j+1}` in the Loewner order and has at most the `θ`-rank of `Ŷ_{j+1}` (the
truncated eigenvalue decomposition at the tolerance rank) stays below the untruncated run `X_j`
and has at most its `θ`-rank:

`LoewnerRank.rank_le_epsRank_of_truncated_lyapunov_run` in [`LeanDLRA/Research/LoewnerRank.lean`, lines 234–244](../LeanDLRA/Research/LoewnerRank.lean#L234-L244):

```lean
theorem rank_le_epsRank_of_truncated_lyapunov_run {P F : Matrix n n ℝ} {h θ : ℝ}
    (hP : P.PosSemidef) (hF : F.PosSemidef) (hh : 0 ≤ h) (hθ : 0 ≤ θ) {N : ℕ}
    {X Y Yh : ℕ → Matrix n n ℝ}
    (hX : ∀ j < N, X (j + 1) + h • (P * X (j + 1) + X (j + 1) * P) = X j + h • F)
    (hYh : ∀ j < N, Yh (j + 1) + h • (P * Yh (j + 1) + Yh (j + 1) * P) = Y j + h • F)
    (hY0 : (Y 0).PosSemidef) (hXY0 : (X 0 - Y 0).PosSemidef)
    (hYpos : ∀ j < N, (Y (j + 1)).PosSemidef)
    (hYle : ∀ j < N, (Yh (j + 1) - Y (j + 1)).PosSemidef)
    (hYrank : ∀ j < N, (Y (j + 1)).rank ≤ epsRank θ (Yh (j + 1))) :
    ∀ j < N, (Yh (j + 1)).PosSemidef ∧ (X (j + 1) - Yh (j + 1)).PosSemidef ∧
      (X (j + 1) - Y (j + 1)).PosSemidef ∧ (Y (j + 1)).rank ≤ epsRank θ (X (j + 1))
```

for every step size and every tolerance. In contrast to the recompression lemma above, the
tolerance need not exceed the accumulated error. The error obeys, with `P - c 1 ⪰ 0`:

`LoewnerRank.norm_sub_le_of_truncated_lyapunov_run` in [`LeanDLRA/Research/LoewnerRank.lean`, lines 281–288](../LeanDLRA/Research/LoewnerRank.lean#L281-L288):

```lean
theorem norm_sub_le_of_truncated_lyapunov_run [DecidableEq n] {P F : Matrix n n ℝ} {h c θ : ℝ}
    (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef) (hh : 0 ≤ h) (hc : 0 ≤ c) {N : ℕ}
    {X Y Yh : ℕ → Matrix n n ℝ} {E : ℕ → ℝ}
    (hX : ∀ j < N, X (j + 1) + h • (P * X (j + 1) + X (j + 1) * P) = X j + h • F)
    (hYh : ∀ j < N, Yh (j + 1) + h • (P * Yh (j + 1) + Yh (j + 1) * P) = Y j + h • F)
    (hT : ∀ j < N, ‖Yh (j + 1) - Y (j + 1)‖ ≤ θ) (hE0 : ‖X 0 - Y 0‖ ≤ E 0)
    (hE : ∀ j < N, E j / (1 + 2 * h * c) + θ ≤ E (j + 1)) :
    ∀ j ≤ N, ‖X j - Y j‖ ≤ E j
```

The Sylvester problem `A' = -PA - AQ + G Hᵀ` is the off-diagonal block of the Lyapunov problem with
`diag(P, Q)` and the forcing `[G; H][G; H]ᵀ`. What is not shown: the truncation is assumed to
satisfy the two inequalities `0 ⪯ Y_{j+1} ⪯ Ŷ_{j+1}` and the rank bound; the files do not construct
it for a given implementation.

**A rectangular scheme with stacked-factor truncation.** The Sylvester problem
`A' = -PA - AQ + G Hᵀ` with `P ⪰ 0`, `Q ⪰ 0` is the off-diagonal block of the Lyapunov problem with
`diag(P, Q)` and the forcing `[G; H][G; H]ᵀ`. A low-rank scheme for the `m × n` unknown stores a
factor pair `(L, R)`, `Y = L Rᵀ`, and carries the positive semidefinite matrix `W Wᵀ` of the
stacked factor `W = [L; R]` along: its off-diagonal block is `Y`
(`StackedTruncation.toBlocks₁₂_mul_transpose`), a backward Euler step of the Lyapunov problem for
`W Wᵀ` is a backward Euler step of the Sylvester problem for `Y`
(`StackedTruncation.toBlocks₁₂_add_smul_lyapunov`), and the rank of the block is at most the rank of
the whole (`StackedTruncation.rank_toBlocks₁₂_le`). Stacked-factor truncation replaces the step
`Ŵ = [L̂; R̂]` by `W = Ŵ Z` with `Z Zᵀ ⪯ 1`, for instance the orthogonal projector onto leading
eigenvectors of the Gram matrix `ŴᵀŴ = L̂ᵀL̂ + R̂ᵀR̂`
(`posSemidef_one_sub_mul_transpose`). It only removes a positive semidefinite
part of `Ŵ Ŵᵀ` (`StackedTruncation.posSemidef_mul_transpose_sub_mul_transpose`); the truncated
singular value decomposition of `L̂ R̂ᵀ` is in general not of this form. In
[`Research/StackedTruncation.lean`](../LeanDLRA/Research/StackedTruncation.lean) the computed iterates therefore stay below the
untruncated lifted run in the Loewner order, and the argument of the previous paragraph applies to
the lifted run:

`StackedTruncation.rank_le_epsRank_of_stacked_sylvester_run` in [`LeanDLRA/Research/StackedTruncation.lean`, lines 174–188](../LeanDLRA/Research/StackedTruncation.lean#L174-L188):

```lean
theorem rank_le_epsRank_of_stacked_sylvester_run (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hh : 0 ≤ h) (hθ : 0 ≤ θ)
    (hX : ∀ j < N, X (j + 1) + h • (fromBlocks P 0 0 Q * X (j + 1)
      + X (j + 1) * fromBlocks P 0 0 Q) = X j + h • (Wf * Wfᵀ))
    (hWh : ∀ j < N, Wh (j + 1) * (Wh (j + 1))ᵀ + h • (fromBlocks P 0 0 Q
      * (Wh (j + 1) * (Wh (j + 1))ᵀ) + Wh (j + 1) * (Wh (j + 1))ᵀ * fromBlocks P 0 0 Q)
      = W j * (W j)ᵀ + h • (Wf * Wfᵀ))
    (hX0 : (X 0 - W 0 * (W 0)ᵀ).PosSemidef)
    (hW : ∀ j < N, W (j + 1) = Wh (j + 1) * Z j)
    (hZ : ∀ j < N, (1 - Z j * (Z j)ᵀ).PosSemidef)
    (hZrank : ∀ j < N, (Z j).rank ≤ epsRank θ (Wh (j + 1) * (Wh (j + 1))ᵀ)) :
    ∀ j < N, (X (j + 1)).toBlocks₁₂ + h • (P * (X (j + 1)).toBlocks₁₂
        + (X (j + 1)).toBlocks₁₂ * Q) = (X j).toBlocks₁₂ + h • (Wf.toRows₁ * Wf.toRows₂ᵀ) ∧
      ((W (j + 1)).toRows₁ * (W (j + 1)).toRows₂ᵀ).rank ≤ epsRank θ (X (j + 1)) ∧
      (X (j + 1) - W (j + 1) * (W (j + 1))ᵀ).PosSemidef
```

The off-diagonal block of `X` is the backward Euler run of the Sylvester problem, and the computed
iterates have `rank (L_j R_jᵀ) ≤ rank_θ(X_j)` for every step size and every tolerance. If
`P ⪰ c`, `Q ⪰ c ≥ 0` and every truncation changes `Ŵ Ŵᵀ` by at most `θ`, the error is bounded
through the lifted run (the factor `√2` is the norm of the off-diagonal block of a symmetric
matrix, `StackedTruncation.two_mul_norm_toBlocks₁₂_sq_le`):

`StackedTruncation.norm_sub_le_of_stacked_sylvester_run` in [`LeanDLRA/Research/StackedTruncation.lean`, lines 214–229](../LeanDLRA/Research/StackedTruncation.lean#L214-L229):

```lean
theorem norm_sub_le_of_stacked_sylvester_run [DecidableEq m] [DecidableEq n] {c : ℝ}
    {E : ℕ → ℝ} (hP : (P - c • (1 : Matrix m m ℝ)).PosSemidef)
    (hQ : (Q - c • (1 : Matrix n n ℝ)).PosSemidef) (hh : 0 ≤ h) (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hX : ∀ j < N, X (j + 1) + h • (fromBlocks P 0 0 Q * X (j + 1)
      + X (j + 1) * fromBlocks P 0 0 Q) = X j + h • (Wf * Wfᵀ))
    (hWh : ∀ j < N, Wh (j + 1) * (Wh (j + 1))ᵀ + h • (fromBlocks P 0 0 Q
      * (Wh (j + 1) * (Wh (j + 1))ᵀ) + Wh (j + 1) * (Wh (j + 1))ᵀ * fromBlocks P 0 0 Q)
      = W j * (W j)ᵀ + h • (Wf * Wfᵀ))
    (hX0 : (X 0 - W 0 * (W 0)ᵀ).PosSemidef)
    (hW : ∀ j < N, W (j + 1) = Wh (j + 1) * Z j)
    (hZ : ∀ j < N, (1 - Z j * (Z j)ᵀ).PosSemidef)
    (hZrank : ∀ j < N, (Z j).rank ≤ epsRank θ (Wh (j + 1) * (Wh (j + 1))ᵀ))
    (hT : ∀ j < N, ‖Wh (j + 1) * (Wh (j + 1))ᵀ - W (j + 1) * (W (j + 1))ᵀ‖ ≤ θ)
    (hE0 : ‖X 0 - W 0 * (W 0)ᵀ‖ ≤ E 0)
    (hE : ∀ j < N, E j / (1 + 2 * h * c) + θ ≤ E (j + 1)) :
    ∀ j ≤ N, Real.sqrt 2 * ‖(X j).toBlocks₁₂ - (W j).toRows₁ * (W j).toRows₂ᵀ‖ ≤ E j
```

What is not shown: the truncation rule is a hypothesis (`hW`, `hZ`, `hZrank`, `hT`). That the
leading eigenvectors of `ŴᵀŴ` give a `Z` with `rank Z = rank_θ(Ŵ Ŵᵀ)` and tail at most `θ` is not
proved.

**Ranks that do not depend on the number of steps.** In
[`Research/StationaryDomination.lean`](../LeanDLRA/Research/StationaryDomination.lean) let `P ⪰ 0` and let `S` satisfy the stationary
Lyapunov equation `P S + S P = F₀ + F` with `F₀ ⪰ 0`. A backward Euler run of the differential
Lyapunov equation `A' = -PA - AP + F` that starts below `S` stays below `S`:

`StationaryDomination.posSemidef_sub_of_lyapunov_run` in [`LeanDLRA/Research/StationaryDomination.lean`, lines 172–176](../LeanDLRA/Research/StationaryDomination.lean#L172-L176):

```lean
theorem posSemidef_sub_of_lyapunov_run {P F F₀ S : Matrix n n ℝ} {h : ℝ} (hP : P.PosSemidef)
    (hF₀ : F₀.PosSemidef) (hh : 0 ≤ h) (hS : P * S + S * P = F₀ + F) {N : ℕ}
    {X : ℕ → Matrix n n ℝ}
    (hX : ∀ j < N, X (j + 1) + h • (P * X (j + 1) + X (j + 1) * P) = X j + h • F)
    (hX0 : (S - X 0).PosSemidef) : ∀ j ≤ N, (S - X j).PosSemidef
```

No sign condition on `F` is needed: the difference `S - X_j` is a backward Euler run with the
forcing `F₀ ⪰ 0`, and the resolvent is positive
(`LoewnerRank.posSemidef_of_add_smul_lyapunov`). If `P ⪰ c > 0` and `F ⪰ 0`, the start condition
`X₀ ⪯ S` follows from `P X₀ + X₀ P ⪯ F₀` (`StationaryDomination.posSemidef_sub_of_lyapunov_le`),
because the inverse of `M ↦ P M + M P` is positive (`StationaryDomination.posSemidef_of_lyapunov`),
and the stationary equation has exactly one solution (`StationaryDomination.existsUnique_lyapunov`).
For a start `X₀ = W₀ W₀ᵀ` and `t > 0` the right-hand side `F₀ = t W₀ W₀ᵀ + t⁻¹ (P W₀)(P W₀)ᵀ` has
rank at most twice the number of columns of `W₀`, so a stationary majorant with a right-hand side
of low rank exists:

`StationaryDomination.exists_lyapunov_posSemidef_sub` in [`LeanDLRA/Research/StationaryDomination.lean`, lines 148–155](../LeanDLRA/Research/StationaryDomination.lean#L148-L155):

```lean
theorem exists_lyapunov_posSemidef_sub {k f : Type*} [Fintype k] [Fintype f] [DecidableEq n]
    {P : Matrix n n ℝ} {c t : ℝ} (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef) (hc : 0 < c)
    (ht : 0 < t) (W₀ : Matrix n k ℝ) (Wf : Matrix n f ℝ) :
    ∃ S : Matrix n n ℝ,
      P * S + S * P = t • (W₀ * W₀ᵀ) + t⁻¹ • (P * W₀ * (P * W₀)ᵀ) + Wf * Wfᵀ ∧
      (S - W₀ * W₀ᵀ).PosSemidef ∧
      (t • (W₀ * W₀ᵀ) + t⁻¹ • (P * W₀ * (P * W₀)ᵀ)).PosSemidef ∧
      (t • (W₀ * W₀ᵀ) + t⁻¹ • (P * W₀ * (P * W₀)ᵀ)).rank ≤ 2 * Fintype.card k
```

With the order argument for truncated runs of the previous paragraphs and the monotonicity of the
`ε`-rank in the Loewner order, the ranks of the truncated iterates are bounded by the `θ`-rank of
`S`:

`StationaryDomination.rank_le_epsRank_of_truncated_lyapunov_run_of_stationary` in [`LeanDLRA/Research/StationaryDomination.lean`, lines 196–206](../LeanDLRA/Research/StationaryDomination.lean#L196-L206):

```lean
theorem rank_le_epsRank_of_truncated_lyapunov_run_of_stationary {P F F₀ S : Matrix n n ℝ}
    {h θ : ℝ} (hP : P.PosSemidef) (hF : F.PosSemidef) (hF₀ : F₀.PosSemidef) (hh : 0 ≤ h)
    (hθ : 0 ≤ θ) (hS : P * S + S * P = F₀ + F) {N : ℕ} {X Y Yh : ℕ → Matrix n n ℝ}
    (hX : ∀ j < N, X (j + 1) + h • (P * X (j + 1) + X (j + 1) * P) = X j + h • F)
    (hYh : ∀ j < N, Yh (j + 1) + h • (P * Yh (j + 1) + Yh (j + 1) * P) = Y j + h • F)
    (hY0 : (Y 0).PosSemidef) (hXY0 : (X 0 - Y 0).PosSemidef) (hSX0 : (S - X 0).PosSemidef)
    (hYpos : ∀ j < N, (Y (j + 1)).PosSemidef)
    (hYle : ∀ j < N, (Yh (j + 1) - Y (j + 1)).PosSemidef)
    (hYrank : ∀ j < N, (Y (j + 1)).rank ≤ epsRank θ (Yh (j + 1))) :
    ∀ j < N, (X (j + 1) - Y (j + 1)).PosSemidef ∧ (S - X (j + 1)).PosSemidef ∧
      (Y (j + 1)).rank ≤ epsRank θ S
```

for every step size and every tolerance. The matrix `S` depends on neither the step size nor the
number of steps. The truncated iterates `Y_{j+1}` are assumed positive semidefinite (`hYpos`), and
the start is excluded: for `θ ≥ ‖S‖` the bound is `0`, while `Y₀` need not vanish. The same holds
for the stacked-factor scheme with a stationary solution of the lifted problem
(`StationaryDomination.rank_le_epsRank_of_stacked_sylvester_run_of_stationary`).

For the Sylvester problem with `P ⪰ α`, `Q ⪰ β` and `a = α + β ≥ 0` (neither `P` nor `Q` needs to
be positive semidefinite), the shift `σ = (β - α)/2` gives the lifted operator
`diag(P + σ, Q - σ)` with both blocks `⪰ a/2`, and the shift does not change the off-diagonal block
(`StackedTruncation.shift_mul_add_mul_shift`). The end-to-end statement collects the run, the
rank bound and the error bound:

`StationaryDomination.rank_le_epsRank_and_norm_sub_le_of_shifted_lift` in [`LeanDLRA/Research/StationaryDomination.lean`, lines 272–296](../LeanDLRA/Research/StationaryDomination.lean#L272-L296):

```lean
theorem rank_le_epsRank_and_norm_sub_le_of_shifted_lift [DecidableEq m] [DecidableEq n]
    {α β σ : ℝ} {PQ : Matrix (m ⊕ n) (m ⊕ n) ℝ} {E : ℕ → ℝ}
    (hP : (P - α • (1 : Matrix m m ℝ)).PosSemidef) (hQ : (Q - β • (1 : Matrix n n ℝ)).PosSemidef)
    (ha : 0 ≤ α + β) (hσ : 2 * σ = β - α)
    (hPQ : PQ = fromBlocks (P + σ • (1 : Matrix m m ℝ)) 0 0 (Q - σ • (1 : Matrix n n ℝ)))
    (hh : 0 ≤ h) (hθ : 0 ≤ θ)
    (hX : ∀ j < N, X (j + 1) + h • (PQ * X (j + 1) + X (j + 1) * PQ) = X j + h • (Wf * Wfᵀ))
    (hWh : ∀ j < N, Wh (j + 1) * (Wh (j + 1))ᵀ + h • (PQ * (Wh (j + 1) * (Wh (j + 1))ᵀ)
      + Wh (j + 1) * (Wh (j + 1))ᵀ * PQ) = W j * (W j)ᵀ + h • (Wf * Wfᵀ))
    (hX0 : (X 0 - W 0 * (W 0)ᵀ).PosSemidef)
    (hW : ∀ j < N, W (j + 1) = Wh (j + 1) * Z j)
    (hZ : ∀ j < N, (1 - Z j * (Z j)ᵀ).PosSemidef)
    (hZrank : ∀ j < N, (Z j).rank ≤ epsRank θ (Wh (j + 1) * (Wh (j + 1))ᵀ))
    (hT : ∀ j < N, ‖Wh (j + 1) * (Wh (j + 1))ᵀ - W (j + 1) * (W (j + 1))ᵀ‖ ≤ θ)
    (hF₀ : F₀.PosSemidef) (hS : PQ * S + S * PQ = F₀ + Wf * Wfᵀ) (hSX0 : (S - X 0).PosSemidef)
    (hE0 : ‖X 0 - W 0 * (W 0)ᵀ‖ ≤ E 0)
    (hE : ∀ j < N, E j / (1 + h * (α + β)) + θ ≤ E (j + 1)) :
    (∀ j < N, (X (j + 1)).toBlocks₁₂ + h • (P * (X (j + 1)).toBlocks₁₂
        + (X (j + 1)).toBlocks₁₂ * Q) = (X j).toBlocks₁₂ + h • (Wf.toRows₁ * Wf.toRows₂ᵀ) ∧
      (Wh (j + 1)).toRows₁ * (Wh (j + 1)).toRows₂ᵀ
        + h • (P * ((Wh (j + 1)).toRows₁ * (Wh (j + 1)).toRows₂ᵀ)
          + (Wh (j + 1)).toRows₁ * (Wh (j + 1)).toRows₂ᵀ * Q)
        = (W j).toRows₁ * (W j).toRows₂ᵀ + h • (Wf.toRows₁ * Wf.toRows₂ᵀ) ∧
      ((W (j + 1)).toRows₁ * (W (j + 1)).toRows₂ᵀ).rank ≤ epsRank θ S) ∧
    ∀ j ≤ N, Real.sqrt 2 * ‖(X j).toBlocks₁₂ - (W j).toRows₁ * (W j).toRows₂ᵀ‖ ≤ E j
```

What is not shown: a bound for `rank_θ(S)` itself, through the approximation of `1 / x` by
exponential sums [DahmenDeVoreGrasedyckSuli2014, Lemma 5] (for the singular value decay of
Lyapunov solutions see also Stillfjord, arXiv 1804.02197, Thm. 3), is a citation and not in the
core (the next paragraph reduces it to one scalar bound): the files prove that `S` exists, is
unique and dominates every run, and that its right-hand side has rank at most `2 r₀ + r_f`. The
truncation rule is a hypothesis, as above. Inexact solves of the resolvent, time dependent
forcing, semilinear terms and tensors are not treated, and the examples of the file are runs with
one step. Literature: the ingredients are classical, namely the positivity of the inverse of the
Lyapunov operator and of the backward Euler resolvent, the comparison with a stationary
supersolution, the embedding of a Sylvester equation as a block of a Lyapunov equation, and the
approximability of the inverse of the Lyapunov operator by exponential sums for a right-hand side
of low rank. The nearest statement read is [DolbeaultSachsenmaierZoccolan2026, Thm. 1.1, Remark
1.2, Prop. 4.1]: for explicit Runge–Kutta step truncation with a Lipschitz right-hand side, the
ranks are comparable to the best-approximation ranks of the exact solution up to a factor `1 / h`,
and the source shows that this factor is necessary for its algorithm. The class and the reference ranks differ from the ones
here: the files above treat the backward Euler scheme with `P ⪰ (a/2) I`, `a > 0`, and constant
low-rank forcing, and compare the ranks with the `θ`-rank of the untruncated run and of one
stationary matrix, through the Loewner order, for every step size. The counterexamples of the
source have start `0` and a forcing that does not depend on the state and whose range changes at
every step; they lie outside this class. The composition, a bound of the rank of the computed
iterates of a truncated backward Euler scheme by `rank_θ(S)` for every step size, tolerance and
number of steps, was not found in the sources read, which include that paper; Kressner and
Sirković 2015 and Shank, Simoncini and Szyld 2016 were not read, and the monotone-iteration
literature for Lyapunov and Riccati equations was not read. No claim of novelty is made.

**Ranks of Lyapunov solutions from one scalar bound.** The previous paragraph leaves `rank_θ(S)`
to a citation. In [`Research/ExponentialSumRank.lean`](../LeanDLRA/Research/ExponentialSumRank.lean) let `P` be symmetric with
`c ≤ P ≤ Λ`, `c > 0`, and `P Z + Z P = G`. In an orthonormal eigenbasis of `P` with eigenvalues
`λ_i` the equation reads `(λ_i + λ_j) Z_ij = G_ij`, so the solution operator is the entrywise
multiplication with `1 / (λ_i + λ_j)`. If a separable kernel `K(x, y) = ∑_{l < k} a_l(x) b_l(y)`
approximates `1 / (x + y)` on `[c, Λ]²`, then `Z_k = ∑_l a_l(P) G b_l(P)` has rank at most
`k rank G` (`ExponentialSumRank.exists_rank_le_norm_sub_le_of_kernel`). For the exponential sum
`s(x) = ∑_l ω_l e^{-γ_l x}` the kernel is `s(x + y)`, and the only hypothesis is the scalar bound
`|1 / x - s(x)| ≤ δ` on `[2c, 2Λ]`:

`ExponentialSumRank.epsRank_le_of_expSum` in [`LeanDLRA/Research/ExponentialSumRank.lean`, lines 313–317](../LeanDLRA/Research/ExponentialSumRank.lean#L313-L317):

```lean
theorem epsRank_le_of_expSum (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef)
    (hΛ : (Λ • (1 : Matrix n n ℝ) - P).PosSemidef) (hc : 0 < c) (hδ : 0 ≤ δ)
    (hZ : P * Z + Z * P = G)
    (hs : ∀ x ∈ Set.Icc (2 * c) (2 * Λ), |1 / x - ∑ l, ω l * Real.exp (-(γ l * x))| ≤ δ)
    (hθ : δ * ‖G‖ ≤ θ) : epsRank θ Z ≤ Fintype.card ι * G.rank
```

With the stationary majorant of the previous paragraph, the ranks of the truncated runs depend on
the scalar approximation only:

`ExponentialSumRank.rank_le_mul_of_truncated_lyapunov_run_of_expSum` in [`LeanDLRA/Research/ExponentialSumRank.lean`, lines 403–417](../LeanDLRA/Research/ExponentialSumRank.lean#L403-L417):

```lean
theorem rank_le_mul_of_truncated_lyapunov_run_of_expSum {n k₀ f : Type*} [Fintype n]
    [DecidableEq n] [Fintype k₀] [Fintype f] {P : Matrix n n ℝ} {c Λ t h θ δ : ℝ}
    {W₀ : Matrix n k₀ ℝ} {Wf : Matrix n f ℝ} (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef)
    (hΛ : (Λ • (1 : Matrix n n ℝ) - P).PosSemidef) (hc : 0 < c) (ht : 0 < t) (hh : 0 ≤ h)
    (hδ : 0 ≤ δ)
    (hs : ∀ x ∈ Set.Icc (2 * c) (2 * Λ), |1 / x - ∑ l, ω l * Real.exp (-(γ l * x))| ≤ δ)
    (hθ : δ * ‖t • (W₀ * W₀ᵀ) + t⁻¹ • (P * W₀ * (P * W₀)ᵀ) + Wf * Wfᵀ‖ ≤ θ)
    {N : ℕ} {X Y Yh : ℕ → Matrix n n ℝ} (hX0 : X 0 = W₀ * W₀ᵀ)
    (hX : ∀ j < N, X (j + 1) + h • (P * X (j + 1) + X (j + 1) * P) = X j + h • (Wf * Wfᵀ))
    (hYh : ∀ j < N, Yh (j + 1) + h • (P * Yh (j + 1) + Yh (j + 1) * P) = Y j + h • (Wf * Wfᵀ))
    (hY0 : (Y 0).PosSemidef) (hXY0 : (X 0 - Y 0).PosSemidef)
    (hYpos : ∀ j < N, (Y (j + 1)).PosSemidef)
    (hYle : ∀ j < N, (Yh (j + 1) - Y (j + 1)).PosSemidef)
    (hYrank : ∀ j < N, (Y (j + 1)).rank ≤ epsRank θ (Yh (j + 1))) :
    ∀ j < N, (Y (j + 1)).rank ≤ Fintype.card ι * (2 * Fintype.card k₀ + Fintype.card f)
```

The hypotheses on the run are those of
`StationaryDomination.rank_le_epsRank_of_truncated_lyapunov_run_of_stationary` with `F = Wf Wfᵀ`,
and `W₀`, `Wf` have `r₀` and `r_f` columns. The same bound holds for the stacked-factor scheme of
a Sylvester equation through the shifted lift
(`ExponentialSumRank.rank_le_mul_of_stacked_sylvester_run_of_expSum`). The exponential sum is a
hypothesis: sums with `δ = C e^{-π √k}` on `[1, ∞)` exist [DahmenDeVoreGrasedyckSuli2014, Lemma
5], which attributes the bound to Braess and Hackbusch; that scalar statement is cited and not
proved, so `k = O(ln²(1 / θ))` for exponential sums is not a statement of the core (for the
geometric shifts of the next paragraph the count `k = m d` is explicit). A rational function of
`x + y` is not separable: for `s(x) = 1 / x` the error vanishes, and the Cauchy matrix
`Z = [[1/2, 1/3], [1/3, 1/4]]` (`P = diag(1, 2)`, `G = 𝟙 𝟙ᵀ`) has rank two against `rank G = 1`
(`ExponentialSumRankExample.not_exists_rank_le_of_rational`). The kernel of the alternating
direction implicit iteration with shifts `p_0, …, p_{k-1} ≥ 0`, namely `(1 - r(x) r(y)) / (x + y)`
with `r(x) = ∏_j (x - p_j) / (x + p_j)`, is separable with `k` terms
(`ExponentialSumRank.mul_sum_adi_kernel`), and the scalar bound `|r| ≤ η` on `[c, Λ]` gives
`‖Z - Z_k‖ ≤ η² ‖Z‖` with `rank Z_k ≤ k rank G`
(`ExponentialSumRank.exists_rank_le_norm_sub_le_of_adi`); for geometric shifts the next paragraph
proves that bound.

What is not shown: in this file the scalar bounds (exponential sums, shifts of the alternating
direction implicit iteration) are hypotheses; the next paragraph proves the second for geometric
shifts. The statements are for exact solves of the resolvent; inexact solves with residuals, the
error part and the work count are not treated. The approximant `Z_k` is an existential, not
identified with `∑_l ω_l e^{-γ_l P} G e^{-γ_l P}` or with the iterate of the alternating direction
implicit iteration. Only the Lyapunov operator `X ↦ P X + X P` with one symmetric `P` is covered
(it covers the lifted Sylvester problem), in the Frobenius norm. The run statements use one `t` in
`t W₀ W₀ᵀ + t⁻¹ (P W₀)(P W₀)ᵀ`; a version with one `t` per column and an explicit `k` are not in
this file (the next paragraph has both, for the shifts of the alternating direction implicit
iteration; for exponential sums `k` stays a hypothesis). The examples are `2 × 2` (and `1 × 1`
blocks), and the exponential-sum examples use `γ = 0`, a constant sum, because inequalities with
`Real.exp` at other exponents were not verified. The reduction to a kernel is the classical
argument for Sylvester and Lyapunov solutions (Grasedyck 2004; Penzl 2000 and Beckermann and
Townsend 2019 for the alternating direction implicit iteration; none of them read for this page),
and no claim of novelty is made.

**Ranks with explicit shift counts and no analytic hypothesis.** The previous paragraph keeps the
scalar bound as a hypothesis. In [`Research/ADIShiftRank.lean`](../LeanDLRA/Research/ADIShiftRank.lean) it is proved for the
shifts of the alternating direction implicit iteration chosen geometrically. Let `P` be symmetric
with `c ≤ P ≤ Λ`, `c > 0`, let `q ≥ 1` and `d > 0` with `Λ ≤ c q^(2 d)`, and let the shifts be
`p_i = c q^(2 i + 1)`, `i < d`, repeated `m` times, so that `k = m d`. For `x > 0` and `p ≥ 0` one
has `|x - p| / (x + p) ≤ 1`, and for `x ∈ [p / q, p q]` one has `|x - p| / (x + p) ≤ ρ` with
`ρ = (q - 1) / (q + 1)` (`ADIShiftRank.abs_sub_div_add_le`). Every `x ∈ [c, c q^(2 d)]` lies in
`[p_i / q, p_i q]` for one `i < d`, so one sweep of the `d` shifts has `|r(x)| ≤ ρ`, and `m`
sweeps have `|r(x)| ≤ ρ^m` (`ADIShiftRank.abs_prod_repeated_geometric_shifts_le`). With
`‖Z‖ ≤ ‖G‖ / (2 c)` (`ADIShiftRank.norm_le_of_lyapunov`):

`ADIShiftRank.epsRank_le_of_repeated_geometric_shifts` in [`LeanDLRA/Research/ADIShiftRank.lean`, lines 166–169](../LeanDLRA/Research/ADIShiftRank.lean#L166-L169):

```lean
theorem epsRank_le_of_repeated_geometric_shifts (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef)
    (hΛ : (Λ • (1 : Matrix n n ℝ) - P).PosSemidef) (hc : 0 < c) (hq : 1 ≤ q) (hd : 0 < d)
    (hgrid : Λ ≤ c * q ^ (2 * d)) (hZ : P * Z + Z * P = G)
    (hθ : ((q - 1) / (q + 1)) ^ (2 * m) * ‖G‖ ≤ 2 * c * θ) : epsRank θ Z ≤ m * d * G.rank
```

For the truncated backward Euler run of the stationary-domination paragraph, with forcing `Wf Wfᵀ`
and start `W₀ W₀ᵀ` (`r₀` and `r_f` columns), the rank bound has an explicit `k`:

`ADIShiftRank.rank_le_mul_of_truncated_lyapunov_run` in [`LeanDLRA/Research/ADIShiftRank.lean`, lines 303–317](../LeanDLRA/Research/ADIShiftRank.lean#L303-L317):

```lean
theorem rank_le_mul_of_truncated_lyapunov_run {n k₀ f : Type*} [Fintype n] [DecidableEq n]
    [Fintype k₀] [Fintype f] {P : Matrix n n ℝ} {c Λ q t h θ : ℝ} {m d : ℕ}
    {W₀ : Matrix n k₀ ℝ} {Wf : Matrix n f ℝ} (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef)
    (hΛ : (Λ • (1 : Matrix n n ℝ) - P).PosSemidef) (hc : 0 < c) (hq : 1 ≤ q) (hd : 0 < d)
    (hgrid : Λ ≤ c * q ^ (2 * d)) (ht : 0 < t) (hh : 0 ≤ h)
    (hθ : ((q - 1) / (q + 1)) ^ (2 * m)
      * ‖t • (W₀ * W₀ᵀ) + t⁻¹ • (P * W₀ * (P * W₀)ᵀ) + Wf * Wfᵀ‖ ≤ 2 * c * θ)
    {N : ℕ} {X Y Yh : ℕ → Matrix n n ℝ} (hX0 : X 0 = W₀ * W₀ᵀ)
    (hX : ∀ j < N, X (j + 1) + h • (P * X (j + 1) + X (j + 1) * P) = X j + h • (Wf * Wfᵀ))
    (hYh : ∀ j < N, Yh (j + 1) + h • (P * Yh (j + 1) + Yh (j + 1) * P) = Y j + h • (Wf * Wfᵀ))
    (hY0 : (Y 0).PosSemidef) (hXY0 : (X 0 - Y 0).PosSemidef)
    (hYpos : ∀ j < N, (Y (j + 1)).PosSemidef)
    (hYle : ∀ j < N, (Yh (j + 1) - Y (j + 1)).PosSemidef)
    (hYrank : ∀ j < N, (Y (j + 1)).rank ≤ epsRank θ (Yh (j + 1))) :
    ∀ j < N, (Y (j + 1)).rank ≤ m * d * (2 * Fintype.card k₀ + Fintype.card f)
```

The numbers satisfy only `1 ≤ q`, `0 < d`, `Λ ≤ c q^(2 d)` and the tolerance condition on `m`;
the hypotheses on the run are those of the previous paragraphs (exact solves, truncated iterates
positive semidefinite and below the untruncated step, rank at most the `θ`-rank). For `q = 2`
the count is explicit in logarithms, `⌈log₉(‖·‖ / (2 c θ))⌉₊ · ⌈log₄(Λ / c)⌉₊ · (2 r₀ + r_f)`
(`ADIShiftRank.rank_le_ceil_logb_mul_of_truncated_lyapunov_run`), that is `k` of the order
`ln(Λ / c) ln(1 / θ)`. The same file has a version with one weight per column of the start factor
(`ADIShiftRank.rank_le_mul_of_truncated_lyapunov_run_of_diagonal`) and the stacked-factor scheme
of a Sylvester equation (`ADIShiftRank.rank_le_mul_of_stacked_sylvester_run`).

The argument is the classical one for the alternating direction implicit iteration with geometric
shifts. With the optimal shifts the relative error is at most a Zolotarev number (spectral norm;
[BeckermannTownsend2016, Thm. 2.1, Cor. 3.2]), which gives a bound of the same kind with a smaller
constant in `k`. The loss was measured, not proved: for `P` diagonal with `n = 400` and
log-spaced eigenvalues in `[1, κ]`, `κ` from `10` to `10⁶`, a rank-one `G` and
`θ / ‖G‖` from `10⁻²` to `10⁻¹⁰`, the count `m d` for `q = 2` is between `2.00` and `3.24` times
the count of the Zolotarev bound at the same accuracy (median `2.59`; the limit for large `κ`
and small `θ` is `π² / (ln 4 · ln 9) ≈ 3.24`), and the observed `θ`-rank is at most the Zolotarev
count in all 30 of these cases. The two counts compare numbers of shifts at one accuracy; the
norms differ (Frobenius, relative to `‖Z‖` and then absolute, against the spectral norm relative
to a singular value).

What is not shown: no optimal (Zolotarev) shifts and no lower bound, so nothing shows that
`m d rank G` or any multiple of `ln κ ln(1 / θ)` is needed; the numerics only measure the gap for
one spectrum shape in double precision. The statements are for the Frobenius norm, for symmetric
`P` with `c ≤ P ≤ Λ` (the Sylvester case is the stacked lift with `P ⪰ α`, `Q ⪰ β`, symmetric, not
two spectral intervals with two shift sequences), for exact solves, and not for nonnormal `P`. The
logarithmic form is for `q = 2` and the single weight `t`. That a choice of one weight per column
makes the norm in the tolerance condition independent of the grid is not shown. The examples of
the file are small (the run example in dimension four has bound `3` and an iterate of rank one),
so none has an iterate whose rank comes near `m d (2 r₀ + r_f)`. No claim of novelty is made.

**The plain truncation does not obey a fixed fraction of the tolerance.** Let `Ŷ_{j+1}` be the
backward Euler step of `A' = -(P A + A Q) + F` from `Y_j`, let `Y_{j+1} = T_θ(Ŷ_{j+1})` be the
truncated singular value decomposition at the Frobenius tolerance `θ` (rank `epsRank θ`), and let
`X_j` be the untruncated backward Euler run with `X₀ = Y₀`. The question is whether
`rank Y_j ≤ rank_δ(X_j)` for `δ` a fraction of `θ`, where `rank_δ` is `epsRank δ`. This is not the
scheme of the previous paragraphs: the truncated singular value decomposition of `L̂ R̂ᵀ` is in
general not a stacked-factor truncation. In [`Research/StackedTruncation.lean`](../LeanDLRA/Research/StackedTruncation.lean), for
scalar problems (`1 × 1` matrices, `P = Q = 1/2`) with a sign change, no fixed fraction `c θ`
of the tolerance works:

`StackedTruncation.exists_plain_rank_gt_epsRank` in [`LeanDLRA/Research/StackedTruncation.lean`, lines 337–345](../LeanDLRA/Research/StackedTruncation.lean#L337-L345):

```lean
theorem exists_plain_rank_gt_epsRank {c : ℝ} (hc : 0 < c) :
    ∃ (h θ : ℝ) (F : Matrix (Fin 1) (Fin 1) ℝ) (X Y Yh : ℕ → Matrix (Fin 1) (Fin 1) ℝ),
      0 < h ∧ 0 < θ ∧ X 0 = Y 0 ∧
      (∀ j < 2, X (j + 1) + h • (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * X (j + 1)
        + X (j + 1) * ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) = X j + h • F) ∧
      (∀ j < 2, Yh (j + 1) + h • (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * Yh (j + 1)
        + Yh (j + 1) * ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) = Y j + h • F) ∧
      (∀ j < 2, Y (j + 1) = if ‖Yh (j + 1)‖ ≤ θ then 0 else Yh (j + 1)) ∧
      epsRank (c * θ) (X 2) = 0 ∧ (Y 2).rank = 1
```

Step one lands on `-θ` and is truncated to zero, so that the truncated run is ahead of the
untruncated one by `θ/(1 + h)` when both become positive. The step size of the instance is
`h = c/4`: the statement refutes a fixed fraction for every `c > 0`, and it says nothing about
fractions of the form `θ h a/(1 + h a)` that depend on the step size (`a = λ_min(P) + λ_min(Q)`).
For these, with `a = 1` in the following statements (`P = Q = 1/2`, `θ = 1`), the comparison is
refuted for `2 × 2` matrices at every step size, with a factor `κ` in front. In
[`Research/PlainTruncationRank.lean`](../LeanDLRA/Research/PlainTruncationRank.lean):

`PlainTruncationRank.exists_plain_rank_gt_epsRank_mul_step_fraction` in [`LeanDLRA/Research/PlainTruncationRank.lean`, lines 391–399](../LeanDLRA/Research/PlainTruncationRank.lean#L391-L399):

```lean
theorem exists_plain_rank_gt_epsRank_mul_step_fraction {h : ℝ} (hh : 0 < h) :
    ∃ (κ : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) (X Y Yh : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      1 / 2 < κ ∧ κ < 1 ∧ X 0 = Y 0 ∧
      (∀ j < 3, X (j + 1) + h • (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * X (j + 1)
        + X (j + 1) * ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) = X j + h • F) ∧
      (∀ j < 3, Yh (j + 1) + h • (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Yh (j + 1)
        + Yh (j + 1) * ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) = Y j + h • F) ∧
      (∀ j < 3, Y (j + 1) = truncation (Yh (j + 1)) (epsRank 1 (Yh (j + 1)))) ∧
      epsRank (κ * (h / (1 + h))) (X 3) = 0 ∧ (Y 3).rank = 1
```

For every `h > 0` there are diagonal `2 × 2` data and a factor `1/2 < κ < 1` such that `Y₃` has
rank one while `‖X₃‖ ≤ κ h/(1 + h)`. The lower bound `1/2 < κ` is what makes the `epsRank`
conjunct say this: for a negative tolerance `epsRank` is `0` for every matrix. The mechanism
involves two modes that are removed in different steps: one is removed with the whole
tolerance, the other shares the tolerance with the returning mode one, the accumulated error
exceeds `θ`, and both modes are released in the third step. This family lies on a tie
(`‖Ŷ₂‖ = θ`); `PlainTruncationRank.exists_plain_rank_gt_epsRank_of_params` has the parameters free,
and the `example` after it is an instance with `h = 1/4`, `κ = 99/100` and no ties. At a single
step size no fraction at all works:

`PlainTruncationRank.exists_plain_rank_gt_rank` in [`LeanDLRA/Research/PlainTruncationRank.lean`, lines 482–492](../LeanDLRA/Research/PlainTruncationRank.lean#L482-L492):

```lean
theorem exists_plain_rank_gt_rank :
    ∃ (F : Matrix (Fin 2) (Fin 2) ℝ) (X Y Yh : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      X 0 = Y 0 ∧
      (∀ j < 3, X (j + 1) + (1 / 9 : ℝ) • (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        * X (j + 1) + X (j + 1) * ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
        = X j + (1 / 9 : ℝ) • F) ∧
      (∀ j < 3, Yh (j + 1) + (1 / 9 : ℝ) • (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        * Yh (j + 1) + Yh (j + 1) * ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
        = Y j + (1 / 9 : ℝ) • F) ∧
      (∀ j < 3, Y (j + 1) = truncation (Yh (j + 1)) (epsRank 1 (Yh (j + 1)))) ∧
      (X 3).rank ≤ 1 ∧ (Y 3).rank = 2
```

With `h = 1/9` there are `2 × 2` data for which `Y₃` has rank two while `X₃` has rank at most one.
Hence `rank Y₃ > rank_δ(X₃)` for every `δ ≥ 0`: at this step size no positive fraction of the
tolerance repairs the comparison. Here `P` and `Q` are multiples of the identity, and what has no
common singular basis is the pair `(X₀, F)`; the singular vectors of truncated steps one and two
are rotated against each other, and the two removed parts add up to a matrix whose smallest singular
value exceeds the tolerance. The instance is one step size; nothing follows for other step sizes.
The statements show that the comparison with a fraction of the tolerance fails for the plain
scheme in the forms above, not that no rank bound holds for it.

The comparison does hold for decoupled modes with a sign condition. If `P`, `Q`, `F` and the
iterates are diagonal, the truncation removes diagonal entries, and every mode starts between zero
and the untruncated run on the side of its forcing (for instance `X₀ = Y₀ = 0`), then every entry
of `Ŷ_j` is dominated by the entry of `X_j`, all low-rank distances of `Ŷ_j` are at most those of
`X_j`, and the rank is bounded with the full tolerance:

`PlainTruncationRank.abs_le_abs_of_decoupled_run` in [`LeanDLRA/Research/PlainTruncationRank.lean`, lines 637–642](../LeanDLRA/Research/PlainTruncationRank.lean#L637-L642):

```lean
theorem abs_le_abs_of_decoupled_run (hh : 0 ≤ h) (hpq : ∀ i, 0 ≤ p i + q i)
    (hx : ∀ j < N, ∀ i, (1 + h * (p i + q i)) * x (j + 1) i = x j i + h * f i)
    (hyh : ∀ j < N, ∀ i, (1 + h * (p i + q i)) * yh (j + 1) i = y j i + h * f i)
    (hy : ∀ j < N, ∀ i, y (j + 1) i = yh (j + 1) i ∨ y (j + 1) i = 0)
    (h0 : ∀ i, (0 ≤ f i ∧ 0 ≤ y 0 i ∧ y 0 i ≤ x 0 i) ∨ (f i ≤ 0 ∧ x 0 i ≤ y 0 i ∧ y 0 i ≤ 0)) :
    ∀ j < N, ∀ i, |yh (j + 1) i| ≤ |x (j + 1) i|
```

`PlainTruncationRank.rank_le_epsRank_of_decoupled_run` in [`LeanDLRA/Research/PlainTruncationRank.lean`, lines 728–739](../LeanDLRA/Research/PlainTruncationRank.lean#L728-L739):

```lean
theorem rank_le_epsRank_of_decoupled_run {p q f : n → ℝ} {h θ : ℝ} {N : ℕ}
    {x y yh : ℕ → n → ℝ} (hh : 0 ≤ h) (hpq : ∀ i, 0 ≤ p i + q i) (hθ : 0 ≤ θ)
    (hX : ∀ j < N, diagonal (x (j + 1)) + h • (diagonal p * diagonal (x (j + 1))
      + diagonal (x (j + 1)) * diagonal q) = diagonal (x j) + h • diagonal f)
    (hYh : ∀ j < N, diagonal (yh (j + 1)) + h • (diagonal p * diagonal (yh (j + 1))
      + diagonal (yh (j + 1)) * diagonal q) = diagonal (y j) + h • diagonal f)
    (hy : ∀ j < N, ∀ i, y (j + 1) i = yh (j + 1) i ∨ y (j + 1) i = 0)
    (hrank : ∀ j < N, (diagonal (y (j + 1)) : Matrix n n ℝ).rank
      ≤ epsRank θ (diagonal (yh (j + 1)) : Matrix n n ℝ))
    (h0 : ∀ i, (0 ≤ f i ∧ 0 ≤ y 0 i ∧ y 0 i ≤ x 0 i) ∨ (f i ≤ 0 ∧ x 0 i ≤ y 0 i ∧ y 0 i ≤ 0)) :
    ∀ j < N, (diagonal (y (j + 1)) : Matrix n n ℝ).rank
      ≤ epsRank θ (diagonal (x (j + 1)) : Matrix n n ℝ)
```

The distances are compared in `distLR_diagonal_le_of_abs_le`. That the
truncation removes diagonal entries is assumed (`hy`, `hrank`): on ties the truncated singular
value decomposition of a diagonal matrix need not be diagonal, and the family for every `h` above
starts on the other side of zero.

**Two classes in which the excess is bounded by the data ranks.** The comparison above fails for
every fraction of the tolerance, and the question is whether an additive constant that depends only
on the ranks of `Y₀` and `F` repairs it: `rank Y_j ≤ rank_δ(X_j) + C`. This is not decided. In
[`Research/PlainCommutingRank.lean`](../LeanDLRA/Research/PlainCommutingRank.lean) it is answered in two classes, for the scheme
with `Y_{j+1} = T_{k_j}(Ŷ_{j+1})` and `T_r(A) = A V_r V_rᵀ` the truncation of the library.

If `P = α 1`, the step is the right multiplication of `Y_j + h F` by the inverse of
`(1 + h α) 1 + h Q`, and the truncation is a right multiplication too, so every iterate has its
column space in `col Y₀ + col F`. If `Q = β 1`, the step is a left multiplication, and the
truncation keeps the kernel, because `V_rᵀ x` is annihilated by the diagonal of the squared singular
values:

`PlainCommutingRank.ker_mulVecLin_le_ker_truncation` in [`LeanDLRA/Research/PlainCommutingRank.lean`, lines 65–66](../LeanDLRA/Research/PlainCommutingRank.lean#L65-L66):

```lean
theorem ker_mulVecLin_le_ker_truncation (A : Matrix m n ℝ) (r : ℕ) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker (truncation A r).mulVecLin
```

So `ker Y₀ ∩ ker F` stays in the kernel of every iterate, and in both cases the rank is bounded by
the data ranks:

`PlainCommutingRank.rank_le_rank_add_rank_of_plain_run_of_scalar_side` in [`LeanDLRA/Research/PlainCommutingRank.lean`, lines 189–195](../LeanDLRA/Research/PlainCommutingRank.lean#L189-L195):

```lean
theorem rank_le_rank_add_rank_of_plain_run_of_scalar_side {h θ : ℝ} {P : Matrix m m ℝ}
    {Q : Matrix n n ℝ} {F : Matrix m n ℝ} {N : ℕ} {Y Yh : ℕ → Matrix m n ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hh : 0 ≤ h)
    (hside : (∃ α : ℝ, 0 ≤ α ∧ P = α • 1) ∨ (∃ β : ℝ, 0 ≤ β ∧ Q = β • 1))
    (hYh : ∀ j < N, Yh (j + 1) + h • (P * Yh (j + 1) + Yh (j + 1) * Q) = Y j + h • F)
    (hY : ∀ j < N, Y (j + 1) = truncation (Yh (j + 1)) (epsRank θ (Yh (j + 1)))) :
    ∀ j ≤ N, (Y j).rank ≤ (Y 0).rank + F.rank
```

This holds for every step size, every number of steps, every truncation rank, every size, and every
norm of the operator on the other side. The excess over `rank_δ(X_j)` is therefore at most
`rank Y₀ + rank F` for every `δ`.

For decoupled modes (`P`, `Q`, `F` diagonal; the truncation keeps or removes diagonal entries, as in
`PlainTruncationRank.rank_le_epsRank_of_decoupled_run`), every mode outside a set `S` that starts
on the side of its forcing is dominated by the untruncated run, and each mode of `S` costs at most
one rank, with the full tolerance:

`PlainCommutingRank.rank_le_epsRank_add_card_of_decoupled_run` in [`LeanDLRA/Research/PlainCommutingRank.lean`, lines 236–248](../LeanDLRA/Research/PlainCommutingRank.lean#L236-L248):

```lean
theorem rank_le_epsRank_add_card_of_decoupled_run {p q f : n → ℝ} {h θ : ℝ} {N : ℕ}
    {x y yh : ℕ → n → ℝ} (S : Finset n) (hh : 0 ≤ h) (hpq : ∀ i, 0 ≤ p i + q i) (hθ : 0 ≤ θ)
    (hX : ∀ j < N, diagonal (x (j + 1)) + h • (diagonal p * diagonal (x (j + 1))
      + diagonal (x (j + 1)) * diagonal q) = diagonal (x j) + h • diagonal f)
    (hYh : ∀ j < N, diagonal (yh (j + 1)) + h • (diagonal p * diagonal (yh (j + 1))
      + diagonal (yh (j + 1)) * diagonal q) = diagonal (y j) + h • diagonal f)
    (hy : ∀ j < N, ∀ i, y (j + 1) i = yh (j + 1) i ∨ y (j + 1) i = 0)
    (hrank : ∀ j < N, (diagonal (y (j + 1)) : Matrix n n ℝ).rank
      ≤ epsRank θ (diagonal (yh (j + 1)) : Matrix n n ℝ))
    (h0 : ∀ i ∉ S,
      (0 ≤ f i ∧ 0 ≤ y 0 i ∧ y 0 i ≤ x 0 i) ∨ (f i ≤ 0 ∧ x 0 i ≤ y 0 i ∧ y 0 i ≤ 0)) :
    ∀ j < N, (diagonal (y (j + 1)) : Matrix n n ℝ).rank
      ≤ epsRank θ (diagonal (x (j + 1)) : Matrix n n ℝ) + S.card
```

`PlainCommutingRank.rank_le_epsRank_add_min_of_decoupled_run` in [`LeanDLRA/Research/PlainCommutingRank.lean`, lines 258–270](../LeanDLRA/Research/PlainCommutingRank.lean#L258-L270):

```lean
theorem rank_le_epsRank_add_min_of_decoupled_run {p q f : n → ℝ} {h θ : ℝ} {N : ℕ}
    {x y yh : ℕ → n → ℝ} (hh : 0 ≤ h) (hpq : ∀ i, 0 ≤ p i + q i) (hθ : 0 ≤ θ)
    (hX : ∀ j < N, diagonal (x (j + 1)) + h • (diagonal p * diagonal (x (j + 1))
      + diagonal (x (j + 1)) * diagonal q) = diagonal (x j) + h • diagonal f)
    (hYh : ∀ j < N, diagonal (yh (j + 1)) + h • (diagonal p * diagonal (yh (j + 1))
      + diagonal (yh (j + 1)) * diagonal q) = diagonal (y j) + h • diagonal f)
    (hy : ∀ j < N, ∀ i, y (j + 1) i = yh (j + 1) i ∨ y (j + 1) i = 0)
    (hrank : ∀ j < N, (diagonal (y (j + 1)) : Matrix n n ℝ).rank
      ≤ epsRank θ (diagonal (yh (j + 1)) : Matrix n n ℝ))
    (h0 : y 0 = x 0) :
    ∀ j < N, (diagonal (y (j + 1)) : Matrix n n ℝ).rank
      ≤ epsRank θ (diagonal (x (j + 1)) : Matrix n n ℝ)
        + min (diagonal f : Matrix n n ℝ).rank (diagonal (x 0) : Matrix n n ℝ).rank
```

With `Y₀ = X₀` the modes that start on the wrong side are those with `f_i x_{0,i} < 0`, at most
`min (rank F) (rank X₀)` of them. One mode suffices for an excess of one: the scalar instance of
the examples (rate `1 / 9`, start `-9 / 4`, forcing `5 / 4`) has `rank Y₂ = 1` and
`rank_1(X₂) = 0`, and both bounds are attained. That the truncation keeps or removes diagonal
entries is assumed (`hy`, `hrank`); on ties the truncated singular value decomposition of a
diagonal matrix need not do so, and ties in a common basis are not covered.

What is not shown: for non-commuting data with `X₀ = Y₀ = 0` the comparison with the untruncated
run is not true in general, by numerics (not in the core). With `2 × 2` matrices, `rank F = 2`,
`h = θ = 1` and `‖F‖ = 425` there is a run with `rank Y₇ = 2` in which `X₇` has rank at most one
after a relative change of `1.6 · 10⁻⁹` of one entry of `F` (determinant zero in rational
arithmetic), so that `rank Y₇ > rank_δ(X₇)` for every `δ ≥ 0`; a `3 × 3` instance with
`rank F = 2` shows it at the tolerance `θ`. These are floating-point instances replayed at 60 to
80 digits, not interval arithmetic. The excess found is one in every such instance; for rank-one
forcing the paragraph on rank-one forcing below proves the comparison in `2 × 2`, and for larger
sizes no violation was found and that case is open. Whether an additive constant in the ranks
of `Y₀` and `F` suffices for general data is not decided: searches over data of moderate size
found no excess above `rank Y₀ + rank F`, but they missed the instances above and are weak
evidence. On paper, the excess at the tolerance `c θ` is at most the `((1 - c) θ)`-rank of the
propagated accumulated error, by the subadditivity of tolerance ranks; this is not a run statement
in the core, which has no subadditivity lemma. For decoupled modes without the sign condition,
cascades with more modes refute smaller fractions than the family above (numerics and one exact
instance, not in the core), and whether the comparison holds there with some constant `c ≤ 1/√2`
times `θ h a/(1 + h a)` is open (the paragraph above bounds the excess at the full tolerance by
the number of modes that start on the wrong side); the comparison for vectors (one of the two
dimensions equal to one) and at steps one and two of every problem, which rests on the Lipschitz
argument for the tails (`epsRank_le_sub`), is not a run statement in the core; and for `h a > 1`
the Lipschitz argument gives a positive fraction of the tolerance for every problem, which is not
stated in the core either. The stacked-factor rule above is the variant of the scheme for which a
rank bound is in the core.

**Rank-one forcing from a zero start in `2 × 2`.** The comparison `rank Y_j ≤ rank_θ(X_j)` of the
plain scheme with the untruncated run fails for forcing of rank two from a zero start (see the
numerics above). For forcing of rank one it holds in `2 × 2`. In
[`Research/PlainRankOneForcing.lean`](../LeanDLRA/Research/PlainRankOneForcing.lean), let `P = diag(λ)` and `Q = diag(μ)` with
`λ₀ ≤ λ₁`, `μ₀ ≤ μ₁` and `1 + h (λ₀ + μ₀) > 0` (no definiteness is needed), let the forcing be
`F = g kᵀ` with positive vectors `g`, `k`, let `X_j` be the backward Euler run and `Y_j` the run
of the plain scheme with the truncation at the tolerance rank, both from zero:

`PlainRankOneForcing.rank_le_epsRank_of_rankOne_run` in [`LeanDLRA/Research/PlainRankOneForcing.lean`, lines 459–468](../LeanDLRA/Research/PlainRankOneForcing.lean#L459-L468):

```lean
theorem rank_le_epsRank_of_rankOne_run {lam mu g k : Fin 2 → ℝ} {h θ : ℝ} {N : ℕ}
    {X Yh Y : ℕ → Matrix (Fin 2) (Fin 2) ℝ} (hh : 0 < h) (hθ : 0 ≤ θ)
    (hD : 0 < 1 + h * (lam 0 + mu 0)) (hlam : lam 0 ≤ lam 1) (hmu : mu 0 ≤ mu 1)
    (hg : ∀ i, 0 < g i) (hk : ∀ i, 0 < k i) (hX0 : X 0 = 0) (hY0 : Y 0 = 0)
    (hX : ∀ j < N, X (j + 1) + h • (diagonal lam * X (j + 1) + X (j + 1) * diagonal mu)
      = X j + h • vecMulVec g k)
    (hYh : ∀ j < N, Yh (j + 1) + h • (diagonal lam * Yh (j + 1) + Yh (j + 1) * diagonal mu)
      = Y j + h • vecMulVec g k)
    (hY : ∀ j < N, Y (j + 1) = truncation (Yh (j + 1)) (epsRank θ (Yh (j + 1)))) :
    ∀ j ≤ N, (Y j).rank ≤ epsRank θ (X j)
```

The tolerance is the full tolerance `θ`, not a fraction. The proof divides the iterates entrywise
by `h F`. The truncation of a positive `2 × 2` matrix `A` is `(A v) vᵀ` with a nonnegative unit
vector `v`, and the removed part is `(A w) wᵀ`, `w ⊥ v`
(`PlainRankOneForcing.exists_truncation_one_eq_outer`). Every `Ŷ_j` stays in the class of matrices
that are positive, decreasing in both indices, supermodular and of nonnegative determinant; then
every removed part has the sign pattern `[[+, -], [-, +]]`, and so has `X_j - Ŷ_j`, and on
positive matrices of nonnegative determinant the second singular value is monotone along that
pattern:

`PlainRankOneForcing.distLR_one_le_of_checkerboard` in [`LeanDLRA/Research/PlainRankOneForcing.lean`, lines 338–341](../LeanDLRA/Research/PlainRankOneForcing.lean#L338-L341):

```lean
theorem distLR_one_le_of_checkerboard {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 < A i j) (hdet : 0 ≤ A 0 0 * A 1 1 - A 0 1 * A 1 0) (h00 : A 0 0 ≤ B 0 0)
    (h01 : B 0 1 ≤ A 0 1) (h10 : B 1 0 ≤ A 1 0) (h11 : A 1 1 ≤ B 1 1) (hB01 : 0 ≤ B 0 1)
    (hB10 : 0 ≤ B 1 0) : distLR 1 A ≤ distLR 1 B
```

The `example` of the file is a run with `θ = 1/10` in which both cases occur (rank one at step
one, rank two from step two on; that they occur is computed, not stated in Lean).

What is not shown in Lean: the reduction of symmetric positive semidefinite `P`, `Q` and a
rank-one forcing to this form by orthogonal changes of basis, permutations and signs (the
truncation is unique at every step there; this is on paper), forcing with a zero entry in the
eigenbases, and the rule that keeps the singular values above `θ`; on paper the same argument
gives `σ₂(Ŷ_j) ≤ σ₂(X_j)` as long as `Y₁ ≠ 0`. For `n ≥ 3` and for `m × 2` the comparison is
neither proved nor refuted. The proof for `2 × 2` fails there at two places: rank-two truncations
of positive matrices need not be positive, and the removed parts at different levels have no
common sign pattern. With rank-one forcing the untruncated run is totally nonnegative in the
sorted eigenbases (the sequence `Σ_{l ≤ j} (1 + t)^{-l}` is completely monotone in `t`), so the
minors of `X_j` never change sign (in `2 × 2`, `det X_j ≥ 0`, and `> 0` for distinct rates and
factors without zero entries), while the `2 × 2` run with forcing of rank two that violates the
comparison passes through a singular matrix with a change of sign of the determinant. Numerically,
adversarial searches with `n ≤ 6` (about `3 · 10⁷` evaluations, scale-separated starts, factor
norms up to `10⁶ θ`) found no violation; in double precision `Ŷ_j` exceeded `X_j` at the level
that decides the rank only by relative amounts up to `7.1 · 10⁻⁹`, the size of the rounding error
there, and eight of these cases, including the two largest, replayed in 60 digits do not exceed
it. These searches are weak evidence, and they missed mechanisms before. Starts `Y₀ = X₀ ≠ 0` with
rank-one forcing were not studied. The ingredients are classical (Perron–Frobenius for nonnegative
`2 × 2` matrices, total positivity of kernels `f(x + y)` with completely monotone `f`, the closed
form of the singular values of `2 × 2` matrices); no published comparison of the ranks of a
tolerance-truncated implicit Euler run with the tolerance ranks of the untruncated run was found.
No claim of novelty is made.

**Energy of a run of the implicit BUG integrator.** For `F(Z) = -BᵀB Z - Z CᵀC` the S-step of the
BUG integrator with backward Euler substeps satisfies an energy identity
(`IsMatrixImplicitBUGStep.energy_eq_inner_of_sylvester`, section 7.7). A truncation by the
singular value decomposition is a multiplication by an orthogonal projector from the left and one
from the right, and increases neither the norm nor the stiff energy
`h (‖B Y‖² + ‖Y Cᵀ‖²)`. In [`Research/ImplicitBUGRunEnergy.lean`](../LeanDLRA/Research/ImplicitBUGRunEnergy.lean):

`half_sq_norm_add_sum_energy_implicitBUG_run_le_of_sylvester` in [`LeanDLRA/Research/ImplicitBUGRunEnergy.lean`, lines 104–114](../LeanDLRA/Research/ImplicitBUGRunEnergy.lean#L104-L114):

```lean
theorem half_sq_norm_add_sum_energy_implicitBUG_run_le_of_sylvester {N : ℕ}
    (hstep : ∀ j < N, IsMatrixImplicitBUGStep (fun (_ : ℝ) (Z : Matrix m n ℝ) =>
      -(Bᵀ * B * Z) - Z * (Cᵀ * C)) (ε j) (τ j) (ϑ j) (t j) h (U j) (S j) (V j) (K j) (L j)
      (U' j) (V' j) (S' j) (U (j + 1) * S (j + 1) * (V (j + 1))ᵀ))
    (hh : 0 ≤ h) (hT : ∀ j < N, IsOrthProjMat (T j)) (hT' : ∀ j < N, IsOrthProjMat (T' j))
    (hY : ∀ j < N, U (j + 1) * S (j + 1) * (V (j + 1))ᵀ = T j * (U' j * S' j * (V' j)ᵀ))
    (hY' : ∀ j < N, U (j + 1) * S (j + 1) * (V (j + 1))ᵀ = U' j * S' j * (V' j)ᵀ * T' j) :
    ‖U N * S N * (V N)ᵀ‖ ^ 2 / 2 + ∑ j ∈ Finset.range N,
        h * (‖B * (U (j + 1) * S (j + 1) * (V (j + 1))ᵀ)‖ ^ 2 +
          ‖U (j + 1) * S (j + 1) * (V (j + 1))ᵀ * Cᵀ‖ ^ 2) ≤
      ‖U 0 * S 0 * (V 0)ᵀ‖ ^ 2 / 2
```

whatever the bases are and however large `B` and `C` are. If the residual bound of the run theorem
`norm_implicitBUG_run_sub_le_of_sylvester_residual` has the form `a ‖Yⱼ‖ + b (energy of Yⱼ)^{1/2}`
(for bases that contain the factors of `k` ADI steps with shifts of an interval, a spectral
splitting of the ADI residual gives `a` as a Zolotarev number of the interval; arXiv 1609.09494,
Corollary 3.2, is cited in the docstring for it), the distance to the backward Euler run on the full
matrix is bounded without any bound of `B` or `C`:

`norm_implicitBUG_run_sub_le_of_sylvester_energy_residual` in [`LeanDLRA/Research/ImplicitBUGRunEnergy.lean`, lines 139–156](../LeanDLRA/Research/ImplicitBUGRunEnergy.lean#L139-L156):

```lean
theorem norm_implicitBUG_run_sub_le_of_sylvester_energy_residual {N : ℕ}
    {G : ℕ → Matrix k₁ k₂ ℝ} {X : ℕ → Matrix m n ℝ} {a b : ℝ}
    (hstep : ∀ j < N, IsMatrixImplicitBUGStep (fun (_ : ℝ) (Z : Matrix m n ℝ) =>
      -(Bᵀ * B * Z) - Z * (Cᵀ * C)) (ε j) (τ j) (ϑ j) (t j) h (U j) (S j) (V j) (K j) (L j)
      (U' j) (V' j) (S' j) (U (j + 1) * S (j + 1) * (V (j + 1))ᵀ))
    (hh : 0 ≤ h) (hT : ∀ j < N, IsOrthProjMat (T j)) (hT' : ∀ j < N, IsOrthProjMat (T' j))
    (hY : ∀ j < N, U (j + 1) * S (j + 1) * (V (j + 1))ᵀ = T j * (U' j * S' j * (V' j)ᵀ))
    (hY' : ∀ j < N, U (j + 1) * S (j + 1) * (V (j + 1))ᵀ = U' j * S' j * (V' j)ᵀ * T' j)
    (hX : ∀ j < N, X (j + 1) + h • (Bᵀ * B * X (j + 1) + X (j + 1) * (Cᵀ * C)) = X j)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hres : ∀ j < N, ‖U j * S j * (V j)ᵀ - (U' j * G j * (V' j)ᵀ +
      h • (Bᵀ * B * (U' j * G j * (V' j)ᵀ) + U' j * G j * (V' j)ᵀ * (Cᵀ * C)))‖ ≤
        a * ‖U j * S j * (V j)ᵀ‖ +
          b * √(h * (‖B * (U j * S j * (V j)ᵀ)‖ ^ 2 + ‖U j * S j * (V j)ᵀ * Cᵀ‖ ^ 2))) :
    ‖U N * S N * (V N)ᵀ - X N‖ ≤
      ‖U 0 * S 0 * (V 0)ᵀ - X 0‖ + ∑ j ∈ Finset.range N, ϑ j + N * a * ‖U 0 * S 0 * (V 0)ᵀ‖ +
        b * (√(h * (‖B * (U 0 * S 0 * (V 0)ᵀ)‖ ^ 2 + ‖U 0 * S 0 * (V 0)ᵀ * Cᵀ‖ ^ 2)) +
          √((N : ℝ) / 2) * ‖U 0 * S 0 * (V 0)ᵀ‖)
```

The hypothesis `hres` is on the residual of the bases and is not derived here. The run theorem
is the one of section 7.7.

**Literature.** The two-problem argument of information-based complexity for initial value
problems with inexact information gives a lower bound of the form of `half_norm_sub_le_max_error`:
for two data whose noisy-information sets intersect the error is at least half the distance of
the solutions ([BochacikEtAl2020], proof of Lemma 2; the same bound for deterministic algorithms in
[CzyzewskaEtAl2022], Theorem 5.3). There every evaluation of the field carries noise of size at
most `δ`; here the field is exact but known only on the matrices of rank at most `k`, so that at a
state `Z` it is known up to `L distLR k Z`, and the pair must consist of `L`-Lipschitz fields
that agree there. The classes in which the bound does not apply (linear fields) have no
counterpart in those papers. In these terms, values of the field on matrices of rank at most `k`
are inexact information about the field at the state, of accuracy `L distLR k`, and the lower
bound `L ∫ distLR k` has the constant one, which is attained. For the full state, as for initial
value problems with inexact information [CzyzewskaEtAl2022, Theorem 5.3], an Euler method that
evaluates the field at a best approximation of rank at most `k` of a full state is worst-case
optimal, here up to the factor `e^{2LT}`; there the constant is unspecified and the noise level
constant, and the file has the
level `L distLR k(A(s))` along the solution, the factor `e^{2L(T - s)}` and the lower constant
one. For the rank freeze: that truncation tolerances must tighten with the step is known
([BachmayrDolbeaultSachsenmaier2025], §1; [RodgersDektorVenturi2022], Corollary 1); the files show
that for a fixed tolerance the rank cannot increase once the step moves the iterate by less than
the tolerance, and that the term `n ϑ` of [CerutiKuschLubich2022] is attained with the constant
one. The recompression sandwich has the form of [BachmayrDahmen2013, Lemma 2].

The pair for all sizes is the embedding of the `2 × 2` pair, not another device. The dissipative
pair and its weighted identity were not compared with any source beyond these papers; sources on
information-based complexity that were not read (Traub, Wasilkowski and Woźniakowski; Kacewicz;
Plaskota) may contain the device for classes of one-sided Lipschitz fields.

## 4. Steps, runs and the global error

This section is independent of low rank. It contains the argument that turns a bound for the
local error of a method into a bound for the global error, and its last entry is the theorem of
which the integrators of sections 5 and 6 are instances.

### 4.1 Definitions

`StepRel` in [`LeanDLRA/Integrators/Defs.lean`, line 232](../LeanDLRA/Integrators/Defs.lean#L232):

```lean
abbrev StepRel (E : Type*) : Type _ := ℝ → ℝ → E → E → Prop
```

`IsGrid` in [`LeanDLRA/Integrators/Defs.lean`, lines 65–67](../LeanDLRA/Integrators/Defs.lean#L65-L67):

```lean
structure IsGrid (τ : ℕ → ℝ) (N : ℕ) : Prop where
  /-- The grid times are nondecreasing up to step `N`. -/
  mono : ∀ n < N, τ n ≤ τ (n + 1)
```

`uniformGrid` in [`LeanDLRA/Integrators/Defs.lean`, line 70](../LeanDLRA/Integrators/Defs.lean#L70):

```lean
abbrev uniformGrid (t₀ h : ℝ) : ℕ → ℝ := fun n => t₀ + n * h
```

`IsRun` in [`LeanDLRA/Integrators/Defs.lean`, lines 239–243](../LeanDLRA/Integrators/Defs.lean#L239-L243):

```lean
structure IsRun (M : StepRel E) (τ : ℕ → ℝ) (N : ℕ) (Y : ℕ → E) : Prop where
  /-- `τ` is a grid with `N` steps. -/
  grid : IsGrid τ N
  /-- Step `n` of the run is a step of `M`. -/
  step : ∀ n < N, M (τ n) (τ (n + 1)) (Y n) (Y (n + 1))
```

`HasLocalError` in [`LeanDLRA/Integrators/Defs.lean`, lines 133–134](../LeanDLRA/Integrators/Defs.lean#L133-L134):

```lean
def HasLocalError (F : ℝ → E → E) (t₀ t₁ : ℝ) (Y₀ Y₁ : E) (δ : ℝ) : Prop :=
  ∀ Φ : ℝ → E, ODESolution F Φ t₀ t₁ → Φ t₀ = Y₀ → ‖Y₁ - Φ t₁‖ ≤ δ
```

`StepRel.HasLocalErrorOn` in [`LeanDLRA/Integrators/Defs.lean`, lines 278–280](../LeanDLRA/Integrators/Defs.lean#L278-L280):

```lean
def StepRel.HasLocalErrorOn (M : StepRel E) (F : ℝ → E → E) (D : Set (ℝ × E))
    (δ : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃t₀ t₁ Y₀ Y₁⦄, t₀ ≤ t₁ → (t₀, Y₀) ∈ D → M t₀ t₁ Y₀ Y₁ → HasLocalError F t₀ t₁ Y₀ Y₁ (δ t₀ t₁)
```

A step relation `M : StepRel E` is a relation `M t₀ t₁ Y₀ Y₁` that reads "`Y₁` is a result of
one step from `Y₀` at time `t₀` to time `t₁`". It is a relation and not a function because a
step of a low-rank integrator involves choices (of bases) and because a step need not exist.
`IsRun M τ N Y` says that `τ` is a grid with `N` intervals and that `Y (n + 1)` is a result of a
step from `Y n` for every `n < N`. `HasLocalError F t₀ t₁ Y₀ Y₁ δ` says that `Y₁` is within `δ`
of the value at `t₁` of every solution of the full equation that starts at `Y₀` at time `t₀`.
The statement quantifies over these solutions and does not assert that one exists.
`M.HasLocalErrorOn F D δ` says that every step of `M` that starts in the set `D` has local
error `δ t₀ t₁`.

### 4.2 From local errors to the global error

`IsLipschitzField.norm_sub_le_of_hasLocalError` in [`LeanDLRA/Integrators/GlobalError.lean`, lines 258–264](../LeanDLRA/Integrators/GlobalError.lean#L258-L264):

```lean
theorem IsLipschitzField.norm_sub_le_of_hasLocalError {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : ℝ → E → E} {A : ℝ → E} {τ : ℕ → ℝ} {N : ℕ}
    {Y : ℕ → E} {L : ℝ} {δ : ℕ → ℝ} (hF : IsLipschitzField F L) (hL : 0 ≤ L)
    (hc : ∀ x, Continuous fun t => F t x) (hτ : IsGrid τ N) (hA : ODESolution F A (τ 0) (τ N))
    (hloc : ∀ n < N, HasLocalError F (τ n) (τ (n + 1)) (Y n) (Y (n + 1)) (δ n)) :
    ∀ n ≤ N, ‖Y n - A (τ n)‖ ≤ Real.exp (L * (τ n - τ 0)) * ‖Y 0 - A (τ 0)‖ +
      ∑ k ∈ range n, Real.exp (L * (τ n - τ (k + 1))) * δ k
```

Global assumptions. Let `F` be globally `L`-Lipschitz with `0 ≤ L` and continuous in time
(`hc`), `τ` a grid, `A` a solution on `[τ 0, τ N]`, and `Y` any sequence whose `k`-th step has
local error `δ k` (`hloc`). Then for all `n ≤ N`

`‖Y n - A (τ n)‖ ≤ e^{L (τ n - τ 0)} ‖Y 0 - A (τ 0)‖ + ∑_{k<n} e^{L (τ n - τ (k+1))} δ k`.

The space `E` has to be complete. The constants are the Lipschitz constant and the grid only.
This is the classical argument known as Lady Windermere's fan; no paper is cited.

`IsRun.norm_sub_le_of_tube` in [`LeanDLRA/Integrators/Tube.lean`, lines 274–283](../LeanDLRA/Integrators/Tube.lean#L274-L283):

```lean
theorem IsRun.norm_sub_le_of_tube [CompleteSpace E] {M : StepRel E} (hY : IsRun M τ N Y)
    (hP : DLRAProblem F A (τ 0) (τ N) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A (τ 0) (τ N) ρ))
    (hM : ∀ n < N, ∀ Y₀ Y₁, ‖Y₀ - A (τ n)‖ ≤ R n → M (τ n) (τ (n + 1)) Y₀ Y₁ →
      HasLocalError F (τ n) (τ (n + 1)) Y₀ Y₁ (δ n))
    (hR : ∀ n < N, Real.exp (L * (τ n - τ 0)) * ‖Y 0 - A (τ 0)‖ +
      ∑ k ∈ range n, Real.exp (L * (τ n - τ (k + 1))) * δ k ≤ R n)
    (hsmall : ∀ n < N, R n + 2 * B * (τ (n + 1) - τ n) < ρ) :
    ∀ n ≤ N, ‖Y n - A (τ n)‖ ≤ Real.exp (L * (τ n - τ 0)) * ‖Y 0 - A (τ 0)‖ +
      ∑ k ∈ range n, Real.exp (L * (τ n - τ (k + 1))) * δ k
```

Assumptions on a tube. Let `Y` be a run of a step relation `M`, and let the assumptions on the
field hold only on the tube of radius `ρ` around `A` (`hP`, with joint continuity `hc` there).
The local error is assumed for the method near `A` and not for the run: `hM` says that every
step of `M` from time `τ n` that starts within `R n` of `A (τ n)` has local error `δ n`. If the
error bound of the previous entry is at most `R n` for every `n` (`hR`) and
`R n + 2 * B * (τ (n + 1) - τ n) < ρ` (`hsmall`), the same error bound holds. The theorem shows
in particular that the run stays in the tube; this is not assumed. The constants are `L`, the
grid and the local errors; the bound `B` and the radius `ρ` enter only the smallness condition.

### 4.3 One run theorem, many methods

The file [`LeanDLRA/Integrators/Method.lean`](../LeanDLRA/Integrators/Method.lean) is the entry
point of the theory of integrators. It names the three properties of a method that the
construction of a run needs, and proves existence of a run together with its error bound once
for all methods that have them.

`StepMethod` in [`LeanDLRA/Integrators/Method.lean`, line 350](../LeanDLRA/Integrators/Method.lean#L350):

```lean
abbrev StepMethod (E : Type*) : Type _ := (ℝ → E → E) → StepRel E
```

`StepMethod.IsTubeLocal` in [`LeanDLRA/Integrators/Method.lean`, lines 357–371](../LeanDLRA/Integrators/Method.lean#L357-L371):

```lean
structure StepMethod.IsTubeLocal (M : StepMethod E) (Adm : E → Prop) (κ : ℝ) : Prop where
  /-- (E) A step exists from every value with `Adm`, for every globally Lipschitz field that is
  continuous in time on the step interval. No bound on the field is assumed. -/
  exists_step : ∀ {G : ℝ → E → E} {L t₀ t₁ : ℝ} {Y₀ : E}, IsLipschitzField G L →
    (∀ x, ContinuousOn (fun t => G t x) (Icc t₀ t₁)) → t₀ ≤ t₁ → Adm Y₀ → ∃ Y₁, M G t₀ t₁ Y₀ Y₁
  /-- (I) A forward step from a value with `Adm` ends at a value with `Adm`. -/
  adm_of_step : ∀ {G : ℝ → E → E} {t₀ t₁ : ℝ} {Y₀ Y₁ : E}, t₀ ≤ t₁ → Adm Y₀ →
    M G t₀ t₁ Y₀ Y₁ → Adm Y₁
  /-- (T) If `F` is bounded by `B` on the tube of radius `ρ` around a solution `A` and the start
  value has the margin `‖Y₀ - A t₀‖ + κ B (t₁ - t₀) < ρ`, then a step of the extended field
  `tubeExt F A a b ρ` from `Y₀` is a step of `F`. -/
  step_of_tubeExt : ∀ {F : ℝ → E → E} {A : ℝ → E} {a b ρ B t₀ t₁ : ℝ} {Y₀ Y₁ : E},
    IsBoundedOnTube F A a b ρ B → 0 ≤ B → a ≤ t₀ → t₁ ≤ b → t₀ ≤ t₁ → ODESolution F A t₀ t₁ →
    Adm Y₀ → ‖Y₀ - A t₀‖ + κ * B * (t₁ - t₀) < ρ → M (tubeExt F A a b ρ) t₀ t₁ Y₀ Y₁ →
    M F t₀ t₁ Y₀ Y₁
```

A one-step method `M : StepMethod E` assigns a step relation to every field. `Adm` is the set of
admissible values of the method (for the integrators of this library: the matrices of rank at
most `r`). `M.IsTubeLocal Adm κ` consists of three properties:

* existence (`exists_step`): for a globally Lipschitz field that is continuous in time on the
  step interval, a step exists from every admissible value;
* invariance (`adm_of_step`): the result of a step from an admissible value is admissible;
* locality (`step_of_tubeExt`): a step for the extended field `tubeExt F A a b ρ` that starts at
  an admissible value `Y₀` with `‖Y₀ - A t₀‖ + κ * B * (t₁ - t₀) < ρ` is a step for `F` itself.

The number `κ` is the margin constant: it says how many step lengths, at the speed bound `B`,
the method needs between the start value and the boundary of the tube. Locality is what a
method has if all its substeps move with speed at most `B`.

`StepMethod.IsTubeLocal.exists_run_norm_sub_le` in [`LeanDLRA/Integrators/Method.lean`, lines 403–414](../LeanDLRA/Integrators/Method.lean#L403-L414):

```lean
theorem StepMethod.IsTubeLocal.exists_run_norm_sub_le [CompleteSpace E]
    (hM : M.IsTubeLocal Adm κ) (hκ : 2 ≤ κ) (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hloc : ∀ n < N, ∀ Y₀ Y₁, Adm Y₀ →
      ‖Y₀ - A (t₀ + n * h)‖ ≤ Real.exp (L * T) * δ + T * Real.exp (L * T) * c →
      M F (t₀ + n * h) (t₀ + (n + 1) * h) Y₀ Y₁ →
      HasLocalError F (t₀ + n * h) (t₀ + (n + 1) * h) Y₀ Y₁ (h * c))
    (hc₀ : 0 ≤ c) (hh : 0 ≤ h) (hNT : N * h ≤ T) {Y₀ : E} (hY₀ : Adm Y₀)
    (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : Real.exp (L * T) * δ + T * Real.exp (L * T) * c + κ * B * h < ρ) :
    ∃ Y : ℕ → E, Y 0 = Y₀ ∧ IsRun (M F) (uniformGrid t₀ h) N Y ∧ ∀ n ≤ N, Adm (Y n) ∧
      ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (L * T) * δ + T * Real.exp (L * T) * c
```

The run theorem. Let `M` be tube-local with admissible values `Adm` and margin constant
`κ ≥ 2`. Let `F`, `A` satisfy a `DLRAProblem` on the tube of radius `ρ` over
`[t₀, t₀ + N * h]`, with `F` jointly continuous on the tube (`hc`). Let every step of `M F` of
size `h` from an admissible value in the tube have local error at most `h * c` (`hloc`; the
hypothesis is needed only for start values within the error bound of `A`). Then for every
admissible start value `Y₀` with `‖Y₀ - A t₀‖ ≤ δ` there is a run of `N` steps of size `h` from
`Y₀`, all its values are admissible, and

`‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} δ + T e^{L T} c` for all `n ≤ N`,

where `T` is any number with `N * h ≤ T`. The only further hypothesis is the smallness condition
`e^{L T} δ + T e^{L T} c + κ * B * h < ρ` (`hsmall`): the error bound plus the margin must fit
into the tube. The constants are `L`, `T` and the local error constant `c`; the bound `B`, the
radius `ρ` and `κ` enter only the smallness condition. The theorem asserts existence of the run:
it is not assumed that the method can be carried out. No paper is cited; the theorem is the
common part of the proofs of sections 5.2, 6.1, 6.2, 6.3 and 6.4. Forms for arbitrary grids and for
admissible sets that change from step to step are `exists_isRun_norm_sub_le_of_tube` and
`IsRun.adm_and_norm_sub_le_of_tube` in the same file.

Instances in the core at the time of writing:

| Integrator | Tube-local method | Margin constant `κ` | Run theorem | Section |
|---|---|---|---|---|
| BUG | `MatrixBUG.isTubeLocal_stepRel` | 4 | `MatrixBUG.exists_run_norm_sub_le` | 5.2 |
| projector splitting | `MatrixKSL.isTubeLocal_stepRel` | 4 | `MatrixKSL.exists_run_norm_sub_le` | 6.1 |
| parallel BUG with fixed rank | `MatrixParallelBUG.isTubeLocal_stepRel` | 2 | `MatrixParallelBUG.exists_run_norm_sub_le` | 6.2 |
| BUG with augmented bases and truncation to a fixed rank | `MatrixBUG.isTubeLocal_truncStepRel` | 4 | `MatrixBUG.trunc_exists_run_norm_sub_le` | 6.3 |
| BUG with explicit Euler substeps and fixed rank | `MatrixEulerBUG.isTubeLocal_stepRel` | 0 | `MatrixEulerBUG.exists_run_norm_sub_le` | 6.4 |
| rank-adaptive BUG, truncation by a tolerance `ϑ` | `MatrixBUG.isTubeLocal_adaptiveStepRel_Ici` | 4 | `MatrixBUG.adaptive_exists_run_norm_sub_le` | 6.3 |
| parallel BUG, truncation by a tolerance `ϑ` | `MatrixParallelBUG.isTubeLocal_adaptiveStepRel_Ici` | 2 | `MatrixParallelBUG.adaptive_exists_run_norm_sub_le` | 6.2 |
| dynamical randomized SVD | `MatrixDRSVD.isTubeLocal_stepRel` | 3 | `MatrixDRSVD.exists_run_norm_sub_le` | 6.7 |
| projected Euler method | `MatrixProjEuler.isTubeLocal_stepRel` | 0 | `MatrixProjEuler.exists_run_norm_sub_le` | 6.8 |
| projected Runge–Kutta methods | `MatrixPRK.isTubeLocal_stepRel` | `(1 + κ) α + 1` | `MatrixPRK.exists_run_norm_sub_le` | 6.8 |
| midpoint BUG with fixed rank (the 4r variant) | `MatrixMidpointBUG.isTubeLocal_stepRel` | 2 | `MatrixMidpointBUG.exists_run_norm_sub_le` | 6.5 |
| explicit midpoint method in bases with `2 r` columns, truncation to rank `r` | `ExplicitMidpoint.isTubeLocal_stepRel` | 2 | `ExplicitMidpoint.exists_run_norm_sub_le` | 6.6 |
| BUG for Tucker tensors, fixed multilinear rank | `TuckerBUG.isTubeLocal_stepRel` | `d + 2` | `TuckerBUG.exists_run_norm_sub_le` | 8.2 |

In the first five rows and in the rows for the two midpoint methods, the dynamical randomized
SVD and the projected methods the admissible values are the matrices of rank at most `r`; for the
integrators with a truncation tolerance every matrix is admissible (the set of the numbers of
columns of a start factorization is `Set.Ici r₀`); for the Tucker integrator they are the tensors
of multilinear rank at most `r`. The hypotheses on `F` and `A` are the same in all rows, in the
same order: a `DLRAProblem` on the tube, joint continuity of `F` there, and a bound `ε` on the
normal part of `F` at the factored points of the tube. The theorems of sections 6.4 and 6.8 have
more, on the dependence of the field on time; the theorems for the two midpoint methods take a
field of class `C²` with bounds on its derivatives (sections 6.5 and 6.6); the theorem for the
projected
Runge–Kutta methods has hypotheses on the order of the classical scheme (section 6.8). The run
theorem asks for a margin constant of at least 2 (`hκ`). For the integrators whose constant is
smaller (sections 6.4, 6.5, 6.6 and 6.8, constant 0, 2 or `(1 + κ) α + 1`), it is used with a larger
constant (`StepMethod.IsTubeLocal.mono`; the midpoint BUG integrator with 3). The integrators with
a truncation tolerance are instances of the form of the theorem with a tolerance for every step,
the second theorem below (`StepMethod.IsTubeLocal.exists_run_norm_sub_le_of_tol`), because the
local error of a step is `h c + ϑ`.

The integrators of sections 6 to 8 that are not rows of the table (the implicit BUG integrator
in projector form, the integrators for tree tensor networks, the midpoint BUG integrator in
projector form) and the
tensor theorems `tucker_global_error_le`, `tucker_global_error_le_of_tube` have error theorems of
an older form, in which the field satisfies global assumptions or the steps and the exact
solutions through the numerical values are hypotheses.

The implicit BUG integrator on matrices (section 7.1) is not a row either, for a different
reason: property (E) asks for a step of every globally Lipschitz field and every step size, and
a backward Euler stage need not exist for `h L ≥ 1`. Its run theorem is proved directly from the
form for the uniform grid (`exists_isRun_norm_sub_le_of_tube_uniformGrid`).

**To get an error bound for a method** that is a row of the table, apply its run theorem; the
guide ([GUIDE.md](GUIDE.md), sections 1 and 2) lists the steps. A method that is not a row has to
be shown to be tube-local first: existence of a step from every admissible value, invariance of
the admissible set, and locality (the three fields of `StepMethod.IsTubeLocal`).

Three more forms of the run theorem are in files of their own.

`StepMethod.IsTubeLocal.exists_run_norm_sub_le_of_isGrid` in [`LeanDLRA/Integrators/MethodGrid.lean`, lines 62–74](../LeanDLRA/Integrators/MethodGrid.lean#L62-L74):

```lean
theorem StepMethod.IsTubeLocal.exists_run_norm_sub_le_of_isGrid [CompleteSpace E]
    (hM : M.IsTubeLocal Adm κ) (hκ : 2 ≤ κ) (hτ : IsGrid τ N)
    (hP : DLRAProblem F A (τ 0) (τ N) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A (τ 0) (τ N) ρ))
    (hloc : ∀ n < N, ∀ Y₀ Y₁, Adm Y₀ → ‖Y₀ - A (τ n)‖ ≤ R n → M F (τ n) (τ (n + 1)) Y₀ Y₁ →
      HasLocalError F (τ n) (τ (n + 1)) Y₀ Y₁ (δ n))
    {Y₀ : E} (hY₀ : Adm Y₀)
    (hR : ∀ n < N, Real.exp (L * (τ n - τ 0)) * ‖Y₀ - A (τ 0)‖ +
      ∑ k ∈ range n, Real.exp (L * (τ n - τ (k + 1))) * δ k ≤ R n)
    (hsmall : ∀ n < N, R n + κ * B * (τ (n + 1) - τ n) < ρ) :
    ∃ Y : ℕ → E, Y 0 = Y₀ ∧ IsRun (M F) τ N Y ∧ ∀ n ≤ N, Adm (Y n) ∧
      ‖Y n - A (τ n)‖ ≤ Real.exp (L * (τ n - τ 0)) * ‖Y₀ - A (τ 0)‖ +
        ∑ k ∈ range n, Real.exp (L * (τ n - τ (k + 1))) * δ k
```

`StepMethod.IsTubeLocal.exists_run_norm_sub_le_of_tol` in [`LeanDLRA/Integrators/MethodTolerance.lean`, lines 88–99](../LeanDLRA/Integrators/MethodTolerance.lean#L88-L99):

```lean
theorem StepMethod.IsTubeLocal.exists_run_norm_sub_le_of_tol [CompleteSpace E]
    (hM : M.IsTubeLocal Adm κ) (hκ : 2 ≤ κ) (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hloc : ∀ n < N, ∀ Y₀ Y₁, Adm Y₀ →
      ‖Y₀ - A (t₀ + n * h)‖ ≤ Real.exp (L * T) * (δ + N * ϑ) + T * Real.exp (L * T) * c →
      M F (t₀ + n * h) (t₀ + (n + 1) * h) Y₀ Y₁ →
      HasLocalError F (t₀ + n * h) (t₀ + (n + 1) * h) Y₀ Y₁ (h * c + ϑ))
    (hc₀ : 0 ≤ c) (hϑ : 0 ≤ ϑ) (hh : 0 ≤ h) (hNT : N * h ≤ T) {Y₀ : E} (hY₀ : Adm Y₀)
    (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : Real.exp (L * T) * (δ + N * ϑ) + T * Real.exp (L * T) * c + κ * B * h < ρ) :
    ∃ Y : ℕ → E, Y 0 = Y₀ ∧ IsRun (M F) (uniformGrid t₀ h) N Y ∧ ∀ n ≤ N, Adm (Y n) ∧
      ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (L * T) * (δ + n * ϑ) + T * Real.exp (L * T) * c
```

`StepMethod.IsTubeLocal.exists_run_norm_sub_le_of_oneSided` in [`LeanDLRA/Integrators/MethodOneSided.lean`, lines 427–439](../LeanDLRA/Integrators/MethodOneSided.lean#L427-L439):

```lean
theorem StepMethod.IsTubeLocal.exists_run_norm_sub_le_of_oneSided [CompleteSpace E]
    (hM : M.IsTubeLocal Adm κ) (hκ : 2 ≤ κ) (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hℓ : IsOneSidedLipschitzFieldOn F (tubeSet A t₀ (t₀ + N * h) ρ) ℓ) (hℓ₀ : 0 ≤ ℓ)
    (hloc : ∀ n < N, ∀ Y₀ Y₁, Adm Y₀ →
      ‖Y₀ - A (t₀ + n * h)‖ ≤ Real.exp (ℓ * T) * δ + T * Real.exp (ℓ * T) * c →
      M F (t₀ + n * h) (t₀ + (n + 1) * h) Y₀ Y₁ →
      HasLocalError F (t₀ + n * h) (t₀ + (n + 1) * h) Y₀ Y₁ (h * c))
    (hc₀ : 0 ≤ c) (hh : 0 ≤ h) (hNT : N * h ≤ T) {Y₀ : E} (hY₀ : Adm Y₀)
    (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : Real.exp (ℓ * T) * δ + T * Real.exp (ℓ * T) * c + κ * B * h < ρ) :
    ∃ Y : ℕ → E, Y 0 = Y₀ ∧ IsRun (M F) (uniformGrid t₀ h) N Y ∧ ∀ n ≤ N, Adm (Y n) ∧
      ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (ℓ * T) * δ + T * Real.exp (ℓ * T) * c
```

`StepMethod.IsTubeLocal.exists_run_norm_sub_le_of_oneSided_neg` in [`LeanDLRA/Integrators/MethodOneSided.lean`, lines 466–476](../LeanDLRA/Integrators/MethodOneSided.lean#L466-L476):

```lean
theorem StepMethod.IsTubeLocal.exists_run_norm_sub_le_of_oneSided_neg [CompleteSpace E]
    (hM : M.IsTubeLocal Adm κ) (hκ : 2 ≤ κ) (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hℓ : IsOneSidedLipschitzFieldOn F (tubeSet A t₀ (t₀ + N * h) ρ) ℓ) (hℓ₀ : ℓ < 0)
    (hloc : ∀ n < N, ∀ Y₀ Y₁, Adm Y₀ → ‖Y₀ - A (t₀ + n * h)‖ ≤ δ + (h - ℓ⁻¹) * c →
      M F (t₀ + n * h) (t₀ + (n + 1) * h) Y₀ Y₁ →
      HasLocalError F (t₀ + n * h) (t₀ + (n + 1) * h) Y₀ Y₁ (h * c))
    (hc₀ : 0 ≤ c) (hh : 0 ≤ h) {Y₀ : E} (hY₀ : Adm Y₀) (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : δ + (h - ℓ⁻¹) * c + κ * B * h < ρ) :
    ∃ Y : ℕ → E, Y 0 = Y₀ ∧ IsRun (M F) (uniformGrid t₀ h) N Y ∧ ∀ n ≤ N, Adm (Y n) ∧
      ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (ℓ * (n * h)) * δ + (h - ℓ⁻¹) * c
```

The first is the run theorem for a grid `τ 0 ≤ τ 1 ≤ ⋯ ≤ τ N` with variable step sizes
(`IsGrid τ N`) and a local error bound `δ n` that may depend on the step. The numbers `R n` are
upper bounds of the error bound at step `n` (`hR`). The local error has to be shown only for
steps that start within `R n` of the solution (`hloc`), and `R n` plus the margin
`κ * B * (τ (n + 1) - τ n)` of step `n` must be smaller than `ρ` (`hsmall`). The run satisfies

`‖Y n - A (τ n)‖ ≤ e^{L (τ n - τ 0)} ‖Y₀ - A (τ 0)‖ + ∑_{k<n} e^{L (τ n - τ (k + 1))} δ k`.

The second is the case of the uniform grid and of steps with local error `h * c + ϑ`: a step
with local error `h * c` whose result is then changed by at most `ϑ`, for example by a
truncation to a tolerance (`HasLocalError.add_of_norm_sub_le` in the same file). The run
satisfies `‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} (δ + n ϑ) + T e^{L T} c`; the tolerance enters once
for every step taken. Both theorems cite no paper. The last `example` of
[`LeanDLRA/Integrators/Matrix/TruncBUGRun.lean`](../LeanDLRA/Integrators/Matrix/TruncBUGRun.lean)
applies the second to a truncation that is computed only up to an error `ϑ`; the core has no
other use of the two theorems at the time of writing.

The third form is in
[`LeanDLRA/Integrators/MethodOneSided.lean`](../LeanDLRA/Integrators/MethodOneSided.lean) (the
last two statements above). In the proof of the run theorem the Lipschitz constant `L` of the
field on the tube has two parts: it gives the exact solutions started at the numerical values
and the steps of the globally Lipschitz extension, and it bounds the distance of two exact
solutions in the tube. For the second part a one-sided Lipschitz constant `ℓ` of `F` on the tube
(`IsOneSidedLipschitzFieldOn`, with `ℓ ≤ L`) is enough. For `0 ≤ ℓ` the run satisfies

`‖Y n - A (t₀ + n h)‖ ≤ e^{ℓ T} δ + T e^{ℓ T} c`,

with `ℓ` in place of `L` in the exponent and in the smallness condition. For `ℓ < 0` the first
theorem is replaced by the second: runs of every length `N` exist, with
`‖Y n - A (t₀ + n h)‖ ≤ e^{ℓ n h} δ + (h - ℓ⁻¹) c`, and the smallness condition
`δ + (h - ℓ⁻¹) c + κ B h < ρ` does not contain the final time. What is not shown: `L` stays in the
hypotheses (`DLRAProblem`) and in the local error constant `c` of the method; it gives existence
and does not enter the propagation of errors. The theorems do not make an integrator uniform in
the stiffness (section 7). The `example`s at the end of the file derive
`StepMethod.IsTubeLocal.exists_run_norm_sub_le` from the first theorem with `ℓ = L` and show that
the hypotheses can hold with `ℓ < L`. The file cites no paper. Section 5.3 applies the two
theorems to the BUG integrator.

## 5. The BUG integrator

The BUG integrator ("basis update and Galerkin") of [CerutiLubich2022] advances a matrix
`Y₀ = U₀ S₀ V₀ᵀ` of rank `r` in three substeps: a differential equation for `K = U S` with the
old `V₀` (K-step), one for `L = V Sᵀ` with the old `U₀` (L-step), both started at `Y₀`, which
give new bases `U₁` and `V₁`; then a Galerkin differential equation for `S` in the new bases
(S-step), started at the projection of `Y₀`.

### 5.1 The step

`MatrixBUG.IsStep` in [`LeanDLRA/Integrators/Matrix/BUG.lean`, lines 357–378](../LeanDLRA/Integrators/Matrix/BUG.lean#L357-L378):

```lean
structure IsStep (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (t₀ t₁ : ℝ) (U₀ : Matrix m (Fin r) ℝ)
    (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ : Matrix n (Fin r) ℝ) (U₁ : Matrix m (Fin r) ℝ)
    (V₁ : Matrix n (Fin r) ℝ) (K : ℝ → Matrix m (Fin r) ℝ) (Lf : ℝ → Matrix n (Fin r) ℝ)
    (S : ℝ → Matrix (Fin r) (Fin r) ℝ) : Prop where
  orthU₀ : U₀ᵀ * U₀ = 1
  orthV₀ : V₀ᵀ * V₀ = 1
  /-- K-step `K' = F(t, K V₀ᵀ) V₀`. -/
  kSol : ODESolution (kField V₀ F) K t₀ t₁
  kStart : K t₀ = U₀ * S₀
  /-- L-step `L' = F(t, U₀ Lᵀ)ᵀ U₀`. -/
  lSol : ODESolution (lField U₀ F) Lf t₀ t₁
  lStart : Lf t₀ = V₀ * S₀ᵀ
  orthU₁ : U₁ᵀ * U₁ = 1
  /-- The new left basis captures `K(t₁)` (QR step). -/
  kCap : U₁ * U₁ᵀ * K t₁ = K t₁
  orthV₁ : V₁ᵀ * V₁ = 1
  /-- The new right basis captures `L(t₁)` (QR step). -/
  lCap : V₁ * V₁ᵀ * Lf t₁ = Lf t₁
  /-- Galerkin S-step `S' = U₁ᵀ F(t, U₁ S V₁ᵀ) V₁`. -/
  sSol : ODESolution (sField U₁ V₁ F) S t₀ t₁
  /-- `S(t₀) = M S₀ Nᵀ` with `M = U₁ᵀ U₀`, `N = V₁ᵀ V₀`. -/
  sStart : S t₀ = U₁ᵀ * U₀ * S₀ * (V₀ᵀ * V₁)
```

`MatrixBUG.stepRel` in [`LeanDLRA/Integrators/Matrix/BUGStep.lean`, lines 72–77](../LeanDLRA/Integrators/Matrix/BUGStep.lean#L72-L77):

```lean
def stepRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (r : ℕ) : StepRel (Matrix m n ℝ) :=
  fun t₀ t₁ Y₀ Y₁ =>
    ∃ (U₀ : Matrix m (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ : Matrix n (Fin r) ℝ)
      (U₁ : Matrix m (Fin r) ℝ) (V₁ : Matrix n (Fin r) ℝ) (K : ℝ → Matrix m (Fin r) ℝ)
      (Lf : ℝ → Matrix n (Fin r) ℝ) (S : ℝ → Matrix (Fin r) (Fin r) ℝ),
      Y₀ = U₀ * S₀ * V₀ᵀ ∧ IsStep F t₀ t₁ U₀ S₀ V₀ U₁ V₁ K Lf S ∧ Y₁ = U₁ * S t₁ * V₁ᵀ
```

`MatrixBUG.IsStep` is one step in terms of the factors. The fields `kSol`, `lSol`, `sSol` are
the three differential equations (their fields are `MatrixBUG.kField`, `MatrixBUG.lField`,
`MatrixBUG.sField`). The new bases are not required to come from a particular QR factorization:
the fields `kCap` and `lCap` only require that `U₁` and `V₁` have orthonormal columns and that
their ranges contain the results of the K-step and the L-step. `MatrixBUG.stepRel F r` is the
step relation on matrices: `Y₁` is a result of a step from `Y₀` if there are factors of `Y₀` with
`r` columns and a factor step that ends in `Y₁`. It contains no constant of the error analysis.
The same step in projector form on a general state space is `IsBUGStepCore`, built on
`BasisUpdate`, which holds the K-step and L-step data shared with other integrators.

Source: [CerutiLubich2022, §3.1].

### 5.2 Existence of a run and the robust error bound

`MatrixBUG.exists_run_norm_sub_le` in [`LeanDLRA/Integrators/Matrix/BUGRun.lean`, lines 280–289](../LeanDLRA/Integrators/Matrix/BUGRun.lean#L280-L289):

```lean
theorem exists_run_norm_sub_le
    (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hε : FactoredNormalBoundOn F r (tubeSet A t₀ (t₀ + N * h) ρ) ε) (hε₀ : 0 ≤ ε)
    (hh : 0 ≤ h) (hhH : h ≤ H) (hNT : N * h ≤ T)
    (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n)
    {Y₀ : Matrix m n ℝ} (hY₀ : Y₀.rank ≤ r) (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : bugGlobalBound L B H T δ ε h + 4 * B * h < ρ) :
    ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧ IsRun (stepRel F r) (uniformGrid t₀ h) N Y ∧
      ∀ n ≤ N, (Y n).rank ≤ r ∧ ‖Y n - A (t₀ + n * h)‖ ≤ bugGlobalBound L B H T δ ε h
```

`bugGlobalBound` in [`LeanDLRA/Foundations/Localization.lean`, lines 563–565](../LeanDLRA/Foundations/Localization.lean#L563-L565):

```lean
noncomputable def bugGlobalBound (L B H T δ ε h : ℝ) : ℝ :=
  Real.exp (L * T) * δ + T * Real.exp (L * T) * bugC₁ L H * ε
    + T * Real.exp (L * T) * bugC₂ L B H * h
```

`bugC₁` in [`LeanDLRA/Integrators/Defs.lean`, line 359](../LeanDLRA/Integrators/Defs.lean#L359):

```lean
noncomputable def bugC₁ (L H : ℝ) : ℝ := 2 + 2 * L * H * Real.exp (L * H)
```

`bugC₂` in [`LeanDLRA/Integrators/Defs.lean`, line 363](../LeanDLRA/Integrators/Defs.lean#L363):

```lean
noncomputable def bugC₂ (L B H : ℝ) : ℝ := L * B * (8 + Real.exp (L * H) * (1 + 8 * L * H))
```

This is the main theorem of the library on the BUG integrator. Hypotheses: `hP`, the field is
`L`-Lipschitz and bounded by `B` on the tube of radius `ρ` around the exact solution `A` over
`[t₀, t₀ + N * h]`; `hc`, it is jointly continuous on the tube; `hε`, its normal component at
the matrices of rank `r` in the tube is at most `ε`; `hh`, `hhH`, `hNT`, the step size satisfies
`0 ≤ h ≤ H` and `N * h ≤ T`; `hrm`, `hrn`, the rank `r` is at most the number of rows and of
columns; `hY₀`, `hδ`, the start value has rank at most `r` and is within `δ` of `A t₀`;
`hsmall`, the error bound plus `4 * B * h` is smaller than `ρ`. Conclusion: there is a run of
`N` BUG steps of size `h` from `Y₀`; every value has rank at most `r`; and for all `n ≤ N`

`‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} δ + T e^{L T} (c₁ ε + c₂ h)`

with `c₁ = bugC₁ L H` and `c₂ = bugC₂ L B H`. The constants depend on `L`, `B`, `H` and `T`
only. They do not depend on the singular values of the values `Y n` or of `A`, on the rank `r`,
or on the size of the matrices: the bound is robust. The error is of first order in `h`, plus a
multiple of `ε` that does not go to zero with `h`. The existence of the run is part of the
conclusion; nothing is assumed about the field outside the tube.

The theorem is the instance of the run theorem of section 4.3 for the BUG integrator:

`MatrixBUG.isTubeLocal_stepRel` in [`LeanDLRA/Integrators/Matrix/BUGRun.lean`, lines 249–251](../LeanDLRA/Integrators/Matrix/BUGRun.lean#L249-L251):

```lean
theorem isTubeLocal_stepRel (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n) :
    StepMethod.IsTubeLocal (fun G : ℝ → Matrix m n ℝ → Matrix m n ℝ => stepRel G r)
      (fun Y => Y.rank ≤ r) 4
```

The admissible values are the matrices of rank at most `r` and the margin constant is 4.

`MatrixBUG.IsRun.norm_sub_le` in [`LeanDLRA/Integrators/Matrix/BUGRun.lean`, lines 190–197](../LeanDLRA/Integrators/Matrix/BUGRun.lean#L190-L197):

```lean
theorem IsRun.norm_sub_le {Y : ℕ → Matrix m n ℝ}
    (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hε : FactoredNormalBoundOn F r (tubeSet A t₀ (t₀ + N * h) ρ) ε) (hε₀ : 0 ≤ ε)
    (hh : 0 ≤ h) (hhH : h ≤ H) (hNT : N * h ≤ T)
    (hsmall : bugGlobalBound L B H T δ ε h + 4 * B * h < ρ)
    (hY : IsRun (stepRel F r) (uniformGrid t₀ h) N Y) (hδ : ‖Y 0 - A t₀‖ ≤ δ) :
    ∀ n ≤ N, ‖Y n - A (t₀ + n * h)‖ ≤ bugGlobalBound L B H T δ ε h
```

The same bound for every run, not only for the one constructed: under the same hypotheses on the
field, every run `Y` of the BUG integrator with `‖Y 0 - A t₀‖ ≤ δ` satisfies the error bound.
Here no rank condition on the start value is needed, because a step from `Y 0` exists only if
`Y 0` has rank at most `r` (`MatrixBUG.exists_stepRel_iff`).

`exists_bugGlobalBound_lt` in [`LeanDLRA/Integrators/Matrix/BUGRun.lean`, lines 315–317](../LeanDLRA/Integrators/Matrix/BUGRun.lean#L315-L317):

```lean
theorem exists_bugGlobalBound_lt {L B H T ε ρ : ℝ} (hH : 0 < H)
    (hε : T * Real.exp (L * T) * bugC₁ L H * ε < ρ) :
    ∃ δ > 0, ∃ h > 0, h ≤ H ∧ bugGlobalBound L B H T δ ε h + 4 * B * h < ρ
```

The smallness condition can be met: if the part of the bound that comes from the normal
component is smaller than the tube radius, `T e^{L T} c₁ ε < ρ`, and `0 < H`, then there are a
positive `δ` and a positive `h ≤ H` for which `hsmall` holds.

The `example`s of the matrix integrators use one linear test field, fixed in
[`Integrators/Matrix/LinearFieldExample.lean`](../LeanDLRA/Integrators/Matrix/LinearFieldExample.lean): `F(t, Y) = M Y + Y Nᵀ + G` on `2 × 2`
matrices with `M = -E`, `N = 0`, `G = E = e₁ e₁ᵀ`, so that `E` is a stationary point, the start
value `(5/4) E` of rank one, `K = 10` steps of size `h = 1/100` and the tube radius `4`. The file
has the hypotheses of the error theorems for it (`L = 1`, `B = 4`, `ε = 1`) and bounds of the
constants of the bound.

Source: [CerutiLubich2022, Thm. 4]. The paper states the bound for a field that is Lipschitz
and bounded everywhere and for a given sequence of steps; the form quoted here assumes these
properties on a tube only and also proves that the steps exist. The form with global
assumptions is `MatrixBUG.global_error_le` in
[`LeanDLRA/Integrators/Matrix/BUG.lean`](../LeanDLRA/Integrators/Matrix/BUG.lean).

### 5.3 The BUG integrator with smaller local constants and a one-sided Lipschitz constant

Two files improve the bound of section 5.2 in two independent ways. The statements are about the
same step and the same hypotheses on `F` and `A`; the older theorems stay as they are.

`kstep_capture_two_mul` in [`LeanDLRA/Integrators/BUGCapture.lean`, lines 67–73](../LeanDLRA/Integrators/BUGCapture.lean#L67-L73):

```lean
theorem kstep_capture_two_mul (hF : IsLipschitzField F L) (hL : 0 ≤ L)
    (hB : IsBoundedField F B) (hP₁ : IsOrthProj P₁) (hQ₀ : IsOrthProj Q₀) (ht₁ : t₁ = t₀ + h)
    (hh : 0 ≤ h) (hA : ODESolution F A t₀ t₁)
    (hK : ODESolution (fun t x => Q₀ (F t x)) YK t₀ t₁) (hK₀ : YK t₀ = A t₀)
    (hKcap : P₁ (YK t₁) = YK t₁)
    (hε : ∀ t ∈ Icc t₀ t₁, ‖(1 - P₁) ((1 - Q₀) (F t (YK t₁)))‖ ≤ ε) :
    ‖(1 - P₁) (A t₁)‖ ≤ h * (2 * L * B * h + ε)
```

`bug_capture_two_mul` in [`LeanDLRA/Integrators/BUGCapture.lean`, lines 135–145](../LeanDLRA/Integrators/BUGCapture.lean#L135-L145):

```lean
theorem bug_capture_two_mul {P₀ Q₁ : E →L[ℝ] E} {YL : ℝ → E} (hF : IsLipschitzField F L)
    (hL : 0 ≤ L) (hB : IsBoundedField F B) (hP₀ : IsOrthProj P₀) (hQ₀ : IsOrthProj Q₀)
    (hP₁ : IsOrthProj P₁) (hQ₁ : IsOrthProj Q₁) (ht₁ : t₁ = t₀ + h) (hh : 0 ≤ h)
    (hA : ODESolution F A t₀ t₁)
    (hK : ODESolution (fun t x => Q₀ (F t x)) YK t₀ t₁) (hK₀ : YK t₀ = A t₀)
    (hKcap : P₁ (YK t₁) = YK t₁)
    (hεK : ∀ t ∈ Icc t₀ t₁, ‖(1 - P₁) ((1 - Q₀) (F t (YK t₁)))‖ ≤ ε)
    (hLs : ODESolution (fun t x => P₀ (F t x)) YL t₀ t₁) (hL₀ : YL t₀ = A t₀)
    (hLcap : Q₁ (YL t₁) = YL t₁)
    (hεL : ∀ t ∈ Icc t₀ t₁, ‖(1 - Q₁) ((1 - P₀) (F t (YL t₁)))‖ ≤ ε) :
    ‖A t₁ - P₁ (Q₁ (A t₁))‖ ≤ √2 * (h * (2 * L * B * h + ε))
```

`IsBUGStep.local_error_two_mul` in [`LeanDLRA/Integrators/BUGCapture.lean`, lines 179–183](../LeanDLRA/Integrators/BUGCapture.lean#L179-L183):

```lean
theorem local_error_two_mul (hs : IsBUGStep F ε P₀ Q₀ P₁ Q₁ t₀ t₁ Y₀ YK YL YS)
    (hF : IsLipschitzField F L) (hL : 0 ≤ L) (hB : IsBoundedField F B) (ht₁ : t₁ = t₀ + h)
    (hh : 0 ≤ h) (hA : ODESolution F A t₀ t₁) (hA₀ : A t₀ = Y₀) :
    ‖YS t₁ - A t₁‖ ≤ (Real.exp (L * h) - 1) * (B * h + √2 * (h * (2 * L * B * h + ε)))
      + √2 * (h * (2 * L * B * h + ε))
```

*Smaller constants*
([`LeanDLRA/Integrators/BUGCapture.lean`](../LeanDLRA/Integrators/BUGCapture.lean)).
The K-step capture estimate behind the robust local error, `‖(1 - P₁) A(t₁)‖ ≤ h (4 L B h + ε)`
(`kstep_capture`), holds with `2 L B h` in place of `4 L B h` (first theorem). The two capture
errors, left and right, are combined orthogonally (`IsOrthProj.norm_sub_apply_sq`) and give the
factor `√2` in place of `2` (second theorem). With `ϑ = h (2 L B h + ε)` the local error of one
step is then (third theorem)

`‖Y₁ - A(t₁)‖ ≤ (e^{L h} - 1) (B h + √2 ϑ) + √2 ϑ`.

In the `O`-form `h (c₁ ε + c₂ h)` the constants are `c₁ = √2 (1 + L H e^{L H})` and
`c₂ = L B (e^{L H} + 2 √2 (1 + L H e^{L H}))`, at most `bugC₁ L H` and `bugC₂ L B H`. The file
has the same for the Tucker integrator with `d` modes
(`IsTuckerBUGStep.local_error_two_mul`: `√d` in place of `√2`) and the local error of a step
near a reference solution for a field that is Lipschitz and bounded only on a tube
(`IsBUGStepCore.hasLocalError_of_tube_two_mul`).

`MatrixBUG.exists_run_norm_sub_le_of_oneSided` in [`LeanDLRA/Integrators/Matrix/BUGRunOneSided.lean`, lines 90–104](../LeanDLRA/Integrators/Matrix/BUGRunOneSided.lean#L90-L104):

```lean
theorem exists_run_norm_sub_le_of_oneSided
    (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hℓ : IsOneSidedLipschitzFieldOn F (tubeSet A t₀ (t₀ + N * h) ρ) ℓ) (hℓ₀ : 0 ≤ ℓ)
    (hε : FactoredNormalBoundOn F r (tubeSet A t₀ (t₀ + N * h) ρ) ε) (hε₀ : 0 ≤ ε)
    (hh : 0 ≤ h) (hhH : h ≤ H) (hNT : N * h ≤ T)
    (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n)
    {Y₀ : Matrix m n ℝ} (hY₀ : Y₀.rank ≤ r) (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : Real.exp (ℓ * T) * δ + T * Real.exp (ℓ * T) * (√2 * (1 + L * H * Real.exp (L * H))
      * ε + L * B * (Real.exp (L * H) + 2 * √2 * (1 + L * H * Real.exp (L * H))) * h)
      + 4 * B * h < ρ) :
    ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧ IsRun (stepRel F r) (uniformGrid t₀ h) N Y ∧
      ∀ n ≤ N, (Y n).rank ≤ r ∧ ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (ℓ * T) * δ
        + T * Real.exp (ℓ * T) * (√2 * (1 + L * H * Real.exp (L * H)) * ε
          + L * B * (Real.exp (L * H) + 2 * √2 * (1 + L * H * Real.exp (L * H))) * h)
```

`MatrixBUG.exists_run_norm_sub_le_of_oneSided_neg` in [`LeanDLRA/Integrators/Matrix/BUGRunOneSided.lean`, lines 131–144](../LeanDLRA/Integrators/Matrix/BUGRunOneSided.lean#L131-L144):

```lean
theorem exists_run_norm_sub_le_of_oneSided_neg
    (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hℓ : IsOneSidedLipschitzFieldOn F (tubeSet A t₀ (t₀ + N * h) ρ) ℓ) (hℓ₀ : ℓ < 0)
    (hε : FactoredNormalBoundOn F r (tubeSet A t₀ (t₀ + N * h) ρ) ε) (hε₀ : 0 ≤ ε)
    (hh : 0 ≤ h) (hhH : h ≤ H) (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n)
    {Y₀ : Matrix m n ℝ} (hY₀ : Y₀.rank ≤ r) (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : δ + (h - ℓ⁻¹) * (√2 * (1 + L * H * Real.exp (L * H)) * ε
      + L * B * (Real.exp (L * H) + 2 * √2 * (1 + L * H * Real.exp (L * H))) * h)
      + 4 * B * h < ρ) :
    ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧ IsRun (stepRel F r) (uniformGrid t₀ h) N Y ∧
      ∀ n ≤ N, (Y n).rank ≤ r ∧ ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (ℓ * (n * h)) * δ
        + (h - ℓ⁻¹) * (√2 * (1 + L * H * Real.exp (L * H)) * ε
          + L * B * (Real.exp (L * H) + 2 * √2 * (1 + L * H * Real.exp (L * H))) * h)
```

*Runs*
([`LeanDLRA/Integrators/Matrix/BUGRunOneSided.lean`](../LeanDLRA/Integrators/Matrix/BUGRunOneSided.lean)).
The hypotheses are those of `MatrixBUG.exists_run_norm_sub_le` (section 5.2) and a one-sided
Lipschitz constant `ℓ` of `F` on the tube (`hℓ`). For `0 ≤ ℓ` the first theorem gives a run with

`‖Y n - A (t₀ + n h)‖ ≤ e^{ℓ T} δ + T e^{ℓ T} (c₁ ε + c₂ h)`,

with the constants `c₁`, `c₂` above; with `ℓ = L` the bound is at most `bugGlobalBound`. For
`ℓ < 0` the second theorem gives runs of every length with
`‖Y n - A (t₀ + n h)‖ ≤ e^{ℓ n h} δ + (h - ℓ⁻¹) (c₁ ε + c₂ h)`, and neither the bound nor the
smallness condition contains `N`. Both are instances of the theorems of section 4.3 with the BUG
integrator as the tube-local method. What is not shown: `L` remains in the constants `c₁`, `c₂`
and in the existence of the steps, and only the propagation from step to step uses `ℓ`; the
bound is therefore not uniform in the stiffness. The `example`s prove
`MatrixBUG.exists_run_norm_sub_le` from the first theorem, and satisfy the hypotheses of the
second for the dissipative field `F(t, Y) = -Y`. The module docstring cites
[CerutiLubich2022, Thm. 4] for the bound of section 5.2.

### 5.4 Quasi-optimality of the BUG integrator for given data

The robust bounds of sections 5.2 and 5.3 compare the iterate with the exact solution and hold
without a condition on singular values. The files of this section compare the BUG iterate with a
reference of rank `r`, the truncated singular value decomposition `T_r(A(t_n))`, for the matrix
approximation problem: given data `A(t)`, field `F(t, Y) = Ȧ(t)`. This is the discrete counterpart
of section 3.7 and 3.8. One step of the integrator of [CerutiLubich2022] from `Y₀` with the
orthogonal projectors `P₀`, `Q₀` onto its column and row space is `Y₁ = P₁ (Y₀ + (A₁ - A₀)) Q₁`,
where the range of `P₁` contains the range of `(Y₀ + (A₁ - A₀)) Q₀` (K-step) and the range of `Q₁`
contains the row space of `P₀ (Y₀ + (A₁ - A₀))` (L-step). All norms are Frobenius norms and `‖·‖₂`
is the spectral norm.

**The identity of the step.** With `D = A₁ - A₀`, the file
[`Integrators/Matrix/BUGQuasiOptimality.lean`](../LeanDLRA/Integrators/Matrix/BUGQuasiOptimality.lean) writes the step as

`MatrixBUG.projStep_eq_add_sub` in [`LeanDLRA/Integrators/Matrix/BUGQuasiOptimality.lean`, lines 123–126](../LeanDLRA/Integrators/Matrix/BUGQuasiOptimality.lean#L123-L126):

```lean
theorem projStep_eq_add_sub (hY₀P : P₀ * Y₀ = Y₀) (hY₀Q : Y₀ * Q₀ = Y₀)
    (hK : P * ((Y₀ + D) * Q₀) = (Y₀ + D) * Q₀) (hL : P₀ * (Y₀ + D) * Q = P₀ * (Y₀ + D)) :
    P * (Y₀ + D) * Q =
      Y₀ + D - (1 - P) * D * (1 - Q₀) - P * ((1 - P₀) * D * (1 - Q))
```

and bounds the error against a reference `X₁` of rank `r`. The references are described by
generalized inverses (`X G X = X`, `X G` and `G X` symmetric, `‖G‖₂ ≤ g`, so that `g⁻¹` is a
lower bound of the smallest nonzero singular value), and the tail `A - X` is orthogonal to the
column and the row space of `X`, as it is for the truncated singular value decomposition. The
one-step bound has the tail times the path length of the reference in one step as source:


`MatrixBUG.norm_projStep_sub_le_tail` in [`LeanDLRA/Integrators/Matrix/BUGQuasiOptimality.lean`, lines 564–580](../LeanDLRA/Integrators/Matrix/BUGQuasiOptimality.lean#L564-L580):

```lean
theorem norm_projStep_sub_le_tail (hP : IsOrthProjMat P) (hQ : IsOrthProjMat Q)
    (hP₀ : IsOrthProjMat P₀) (hQ₀ : IsOrthProjMat Q₀) (hY₀P : P₀ * Y₀ = Y₀)
    (hY₀Q : Y₀ * Q₀ = Y₀) (hGYP : Y₀ * GY = P₀) (hGYQ : GY * Y₀ = Q₀)
    (hK : P * ((Y₀ + (A₁ - A₀)) * Q₀) = (Y₀ + (A₁ - A₀)) * Q₀)
    (hL : P₀ * (Y₀ + (A₁ - A₀)) * Q = P₀ * (Y₀ + (A₁ - A₀)))
    (hX₀ : X₀ * G₀ * X₀ = X₀) (hc₀ : (X₀ * G₀)ᵀ = X₀ * G₀) (hr₀ : (G₀ * X₀)ᵀ = G₀ * X₀)
    (hX₁ : X₁ * G₁ * X₁ = X₁) (hc₁ : (X₁ * G₁)ᵀ = X₁ * G₁) (hr₁ : (G₁ * X₁)ᵀ = G₁ * X₁)
    (hRG₀ : (A₀ - X₀) * G₀ = 0) (hGR₀ : G₀ * (A₀ - X₀) = 0) (hRG₁ : (A₁ - X₁) * G₁ = 0)
    (hGR₁ : G₁ * (A₁ - X₁) = 0) (hM : X₁ * Q₀ * M = X₁) (hN : N * P₀ * X₁ = X₁)
    (hMc : specNorm M ≤ c) (hNc : specNorm N ≤ c) (hG₀ : specNorm G₀ ≤ g)
    (hG₁ : specNorm G₁ ≤ g) (hγ : specNorm GY ≤ γ) (hξ : specNorm (X₁ - X₀) ≤ ξ)
    (hτ : specNorm (A₁ - X₁) ≤ τ) (hδ : specNorm (A₁ - X₁ - (A₀ - X₀)) ≤ δ)
    (hdK : specNorm (P * (1 - P₀)) ≤ dK) (hdL : specNorm ((1 - Q₀) * Q) ≤ dL) :
    ‖P * (Y₀ + (A₁ - A₀)) * Q - X₁‖ ≤
      (1 + 2 * (1 + c) * (g * ξ) + 2 * (2 + c * (g * ξ)) * (δ * γ)) * ‖Y₀ - X₀‖ +
        2 * (2 + c * (g * ξ)) * (τ * g * ‖X₁ - X₀‖) +
        dK * dL * ‖A₁ - X₁ - (A₀ - X₀)‖
```

`MatrixBUG.norm_projRun_sub_le` in [`LeanDLRA/Integrators/Matrix/BUGQuasiOptimality.lean`, lines 635–660](../LeanDLRA/Integrators/Matrix/BUGQuasiOptimality.lean#L635-L660):

```lean
theorem norm_projRun_sub_le {N : ℕ} (hP : ∀ k ≤ N, IsOrthProjMat (P k))
    (hQ : ∀ k ≤ N, IsOrthProjMat (Q k)) (hYGY : ∀ k < N, Y k * GY k * Y k = Y k)
    (hGYP : ∀ k < N, Y k * GY k = P k) (hGYQ : ∀ k < N, GY k * Y k = Q k)
    (hK : ∀ k < N, P (k + 1) * ((Y k + (A (k + 1) - A k)) * Q k) =
      (Y k + (A (k + 1) - A k)) * Q k)
    (hL : ∀ k < N, P k * (Y k + (A (k + 1) - A k)) * Q (k + 1) =
      P k * (Y k + (A (k + 1) - A k)))
    (hY : ∀ k < N, Y (k + 1) = P (k + 1) * (Y k + (A (k + 1) - A k)) * Q (k + 1))
    (hX : ∀ k ≤ N, X k * G k * X k = X k) (hXc : ∀ k ≤ N, (X k * G k)ᵀ = X k * G k)
    (hXr : ∀ k ≤ N, (G k * X k)ᵀ = G k * X k) (hRG : ∀ k ≤ N, (A k - X k) * G k = 0)
    (hGR : ∀ k ≤ N, G k * (A k - X k) = 0)
    (hM : ∀ k < N, X (k + 1) * Q k * M k = X (k + 1))
    (hNl : ∀ k < N, Nl k * P k * X (k + 1) = X (k + 1))
    (hMc : ∀ k < N, specNorm (M k) ≤ c) (hNc : ∀ k < N, specNorm (Nl k) ≤ c)
    (hG : ∀ k ≤ N, specNorm (G k) ≤ g) (hγ : ∀ k < N, specNorm (GY k) ≤ γ)
    (hξ : ∀ k < N, specNorm (X (k + 1) - X k) ≤ ξ)
    (hτ : ∀ k < N, specNorm (A (k + 1) - X (k + 1)) ≤ τ k)
    (hδ : ∀ k < N, specNorm (A (k + 1) - X (k + 1) - (A k - X k)) ≤ δ)
    (hdK : ∀ k < N, specNorm (P (k + 1) * (1 - P k)) ≤ dK)
    (hdL : ∀ k < N, specNorm ((1 - Q k) * Q (k + 1)) ≤ dL) :
    ∀ n ≤ N, ‖Y n - X n‖ ≤
      (1 + 2 * (1 + c) * (g * ξ) + 2 * (2 + c * (g * ξ)) * (δ * γ)) ^ n * ‖Y 0 - X 0‖ +
        ∑ k ∈ range n,
          (1 + 2 * (1 + c) * (g * ξ) + 2 * (2 + c * (g * ξ)) * (δ * γ)) ^ (n - 1 - k) *
            (2 * (2 + c * (g * ξ)) * (τ k * g * ‖X (k + 1) - X k‖) +
              dK * dL * ‖A (k + 1) - X (k + 1) - (A k - X k)‖)
```

Here `τ ≥ ‖A₁ - X₁‖₂`, `ξ ≥ ‖X₁ - X₀‖₂`, `d_K ≥ ‖P₁ (1 - P₀)‖₂`, `d_L ≥ ‖(1 - Q₀) Q₁‖₂` are the
sines of the angles between the old bases and the bases after the step, `c` bounds the inverses of
the overlaps of the old bases with the reference, and `ΔR = (A₁ - X₁) - (A₀ - X₀)`. The sum over
the steps is a Riemann sum of `∫ σ_{r+1}(A) ‖Ẋ‖ dt`; all terms vanish with the tail, which is the
exactness property of [CerutiLubich2022, Theorem 3] and [LubichOseledets2014, Theorem 4.1]. The
robust bound [CerutiLubich2022, Theorem 4] has the normal component of the field in place of the
tail; for given data this is the size of the derivative of the tail.

**Constants from the distances.** In [`Integrators/Matrix/BUGQuasiOptimalityStep.lean`](../LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityStep.lean)
the constants for the overlaps and the sines are derived from `‖Y₀ - X₀‖` and the increments, for
projectors of equal trace. With `g ‖X₁ - X₀‖₂ ≤ η_X`, `g ‖ΔR‖₂ ≤ η_R`, `g ‖X₁ - X₀‖ ≤ η_F`,
`g ‖A₁ - A₀‖ ≤ η_F`, `η_X ≤ η_F ≤ 1/16` and `g ‖Y₀ - X₀‖ ≤ 1/16`:

`MatrixBUG.norm_projStep_sub_le_of_trace` in [`LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityStep.lean`, lines 479–495](../LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityStep.lean#L479-L495):

```lean
theorem norm_projStep_sub_le_of_trace (hP : IsOrthProjMat P) (hQ : IsOrthProjMat Q)
    (hP₀ : IsOrthProjMat P₀) (hQ₀ : IsOrthProjMat Q₀) (hY₀P : P₀ * Y₀ = Y₀)
    (hY₀Q : Y₀ * Q₀ = Y₀)
    (hK : P * ((Y₀ + (A₁ - A₀)) * Q₀) = (Y₀ + (A₁ - A₀)) * Q₀)
    (hL : P₀ * (Y₀ + (A₁ - A₀)) * Q = P₀ * (Y₀ + (A₁ - A₀)))
    (hX₀ : X₀ * G₀ * X₀ = X₀) (hc₀ : (X₀ * G₀)ᵀ = X₀ * G₀) (hr₀ : (G₀ * X₀)ᵀ = G₀ * X₀)
    (hX₁ : X₁ * G₁ * X₁ = X₁) (hc₁ : (X₁ * G₁)ᵀ = X₁ * G₁) (hr₁ : (G₁ * X₁)ᵀ = G₁ * X₁)
    (hRG₀ : (A₀ - X₀) * G₀ = 0) (hGR₀ : G₀ * (A₀ - X₀) = 0) (hRG₁ : (A₁ - X₁) * G₁ = 0)
    (hGR₁ : G₁ * (A₁ - X₁) = 0) (htrP : trace P = trace P₀) (htrQ : trace Q = trace Q₀)
    (htrP₀ : trace P₀ = trace (X₀ * G₀)) (htrQ₀ : trace Q₀ = trace (G₀ * X₀))
    (hG₀ : specNorm G₀ ≤ g) (hG₁ : specNorm G₁ ≤ g) (hξ₂ : g * specNorm (X₁ - X₀) ≤ ηX)
    (hδ : g * specNorm (A₁ - X₁ - (A₀ - X₀)) ≤ ηR) (hξ : g * ‖X₁ - X₀‖ ≤ ηF)
    (hν : g * ‖A₁ - A₀‖ ≤ ηF) (hηX : ηX ≤ ηF) (hηF : ηF ≤ 1 / 16)
    (he : g * ‖Y₀ - X₀‖ ≤ 1 / 16) (hτ : specNorm (A₁ - X₁) ≤ τ) :
    ‖P * (Y₀ + (A₁ - A₀)) * Q - X₁‖ ≤
      (1 + 23 / 10 * ηX + 43 / 20 * ηR) * ‖Y₀ - X₀‖ + 11 / 5 * ηF * τ +
        4 / 3 * ηF ^ 2 * specNorm (A₁ - X₁ - (A₀ - X₀))
```

The factors `23 / 10`, `43 / 20`, `11 / 5` are `2` in the limit of small step numbers and
`g ‖Y₀ - X₀‖`; those of `MatrixBUG.norm_projStep_sub_le_tail` are `4`. No generalized inverse of
`Y₀` is used.

**Against the truncated singular value decomposition.** With `‖Ȧ‖ ≤ μ`,
`σ_r(A) ≤ τ < ρ ≤ σ_{r-1}(A)` (indices start at zero), `lam = μ / (ρ - τ)` and `h lam ≤ 1/16`,
the file [`Integrators/Matrix/BUGQuasiOptimalityTruncation.lean`](../LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityTruncation.lean) has one step and a
run in the quantities of
`IsDLRASolution.norm_sub_truncation_le_integral_exp_integral_of_singularValues_lt` (section 3.8):

`Exactness.IsBUGIncrementStep.norm_sub_truncation_le` in [`LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityTruncation.lean`, lines 221–237](../LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityTruncation.lean#L221-L237):

```lean
theorem Exactness.IsBUGIncrementStep.norm_sub_truncation_le {r : ℕ} {A A' : ℝ → Matrix m n ℝ}
    {a b ρ μ τ lam : ℝ} {U₀ U₁ : Matrix m (Fin r) ℝ} {S₀ S₁ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ V₁ : Matrix n (Fin r) ℝ}
    (hs : Exactness.IsBUGIncrementStep (A a) (A b) U₀ S₀ V₀ U₁ S₁ V₁) (hab : a < b)
    (hAc : ContinuousOn A (Icc a b))
    (hA : ∀ t ∈ Ico a b, HasDerivWithinAt A (A' t) (Ici t) t)
    (hμ : ∀ t ∈ Ico a b, ‖A' t‖ ≤ μ)
    (hσ : ∀ t ∈ Icc a b, ρ ≤ (toEuclideanLin (A t)).singularValues (r - 1))
    (hτ : ∀ t ∈ Icc a b, (toEuclideanLin (A t)).singularValues r ≤ τ) (hτρ : τ < ρ)
    (hlam : μ ≤ lam * (ρ - τ)) (hstep : (b - a) * lam ≤ 1 / 16)
    (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1) (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1)
    (he : ‖U₀ * S₀ * V₀ᵀ - truncation (A a) r‖ ≤ ρ / 16) :
    ‖U₁ * S₁ * V₁ᵀ - truncation (A b) r‖ ≤
      (1 + 9 / 2 * ((b - a) * lam)) * ‖U₀ * S₀ * V₀ᵀ - truncation (A a) r‖ +
        11 / 5 * ((b - a) * lam) * (toEuclideanLin (A b)).singularValues r +
        4 / 3 * ((b - a) * lam) ^ 2 * ((toEuclideanLin (A a)).singularValues r +
          (toEuclideanLin (A b)).singularValues r)
```

`norm_bugRun_sub_truncation_le_mul_of_forall_le` in [`LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityTruncation.lean`, lines 595–612](../LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityTruncation.lean#L595-L612):

```lean
theorem norm_bugRun_sub_truncation_le_mul_of_forall_le {r N : ℕ} {A A' : ℝ → Matrix m n ℝ}
    {U : ℕ → Matrix m (Fin r) ℝ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ}
    {V : ℕ → Matrix n (Fin r) ℝ} {h ρ μ τ : ℝ} (hh : 0 < h)
    (hAc : ContinuousOn A (Icc 0 (N * h)))
    (hA : ∀ t ∈ Ico 0 (N * h), HasDerivWithinAt A (A' t) (Ici t) t)
    (hμ : ∀ t ∈ Ico 0 (N * h), ‖A' t‖ ≤ μ)
    (hσ : ∀ t ∈ Icc 0 (N * h), ρ ≤ (toEuclideanLin (A t)).singularValues (r - 1))
    (hτ : ∀ t ∈ Icc 0 (N * h), (toEuclideanLin (A t)).singularValues r ≤ τ) (hτρ : τ < ρ)
    (hstep : h * (μ / (ρ - τ)) ≤ 1 / 16)
    (hU : ∀ k ≤ N, (U k)ᵀ * U k = 1) (hV : ∀ k ≤ N, (V k)ᵀ * V k = 1)
    (hs : ∀ k < N, Exactness.IsBUGIncrementStep (A (k * h)) (A ((k + 1 : ℕ) * h)) (U k) (S k)
      (V k) (U (k + 1)) (S (k + 1)) (V (k + 1)))
    (htube : Real.exp (9 / 2 * (μ / (ρ - τ)) * (N * h)) *
      (‖U 0 * S 0 * (V 0)ᵀ - truncation (A 0) r‖ + 12 / 5 * (μ / (ρ - τ)) * (N * h) * τ) ≤
        ρ / 16) :
    ∀ n ≤ N, ‖U n * S n * (V n)ᵀ - truncation (A (n * h)) r‖ ≤
      Real.exp (9 / 2 * (μ / (ρ - τ)) * (n * h)) *
        (‖U 0 * S 0 * (V 0)ᵀ - truncation (A 0) r‖ + 12 / 5 * (μ / (ρ - τ)) * (n * h) * τ)
```

The bound has the values `σ_r(A(t_k))` on the grid and not the integral of `σ_r(A)`, since the
integrator sees the data on the grid only. The smallness condition `htube` is needed for the
overlap of the bases of the iterate with those of the reference. The exponent `9/2 lam` is not
sharp: the continuous bound has `μ / ρ`.

**The normal velocity as growth rate.** The growth factor of the bound above contains the whole
velocity `μ`. The file [`Integrators/Matrix/BUGQuasiOptimalityNormalStep.lean`](../LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityNormalStep.lean) has
a step in which the increment of the reference enters the factor of the old error only multiplied
by a small number, the discrete form of the rate of section 3.8:

`MatrixBUG.norm_projStep_sub_le_of_trace_of_ginv_mul_norm_le` in [`LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityNormalStep.lean`, lines 304–320](../LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityNormalStep.lean#L304-L320):

```lean
theorem norm_projStep_sub_le_of_trace_of_ginv_mul_norm_le (hP : IsOrthProjMat P)
    (hQ : IsOrthProjMat Q) (hP₀ : IsOrthProjMat P₀) (hQ₀ : IsOrthProjMat Q₀)
    (hY₀P : P₀ * Y₀ = Y₀) (hY₀Q : Y₀ * Q₀ = Y₀)
    (hK : P * ((Y₀ + (A₁ - A₀)) * Q₀) = (Y₀ + (A₁ - A₀)) * Q₀)
    (hL : P₀ * (Y₀ + (A₁ - A₀)) * Q = P₀ * (Y₀ + (A₁ - A₀)))
    (hX₀ : X₀ * G₀ * X₀ = X₀) (hc₀ : (X₀ * G₀)ᵀ = X₀ * G₀) (hr₀ : (G₀ * X₀)ᵀ = G₀ * X₀)
    (hX₁ : X₁ * G₁ * X₁ = X₁) (hc₁ : (X₁ * G₁)ᵀ = X₁ * G₁) (hr₁ : (G₁ * X₁)ᵀ = G₁ * X₁)
    (hRG₀ : (A₀ - X₀) * G₀ = 0) (hGR₀ : G₀ * (A₀ - X₀) = 0) (hRG₁ : (A₁ - X₁) * G₁ = 0)
    (hGR₁ : G₁ * (A₁ - X₁) = 0) (htrP : trace P = trace P₀) (htrQ : trace Q = trace Q₀)
    (htrP₀ : trace P₀ = trace (X₀ * G₀)) (htrQ₀ : trace Q₀ = trace (G₀ * X₀))
    (hG₀ : specNorm G₀ ≤ g) (hG₁ : specNorm G₁ ≤ g) (hξ₂ : g * specNorm (X₁ - X₀) ≤ ηX)
    (hδ : g * specNorm (A₁ - X₁ - (A₀ - X₀)) ≤ ηR) (hξ : g * ‖X₁ - X₀‖ ≤ ηF)
    (hν : g * ‖A₁ - A₀‖ ≤ ηF) (hηX : ηX ≤ ηF) (hηF : ηF ≤ 1 / 16)
    (he : g * ‖Y₀ - X₀‖ ≤ θ) (hθ : θ ≤ 1 / 16) (hτ : specNorm (A₁ - X₁) ≤ τ) :
    ‖P * (Y₀ + (A₁ - A₀)) * Q - X₁‖ ≤
      (1 + 9 / 4 * ηR + 5 / 2 * ηX * (θ + 2 * ηF)) * ‖Y₀ - X₀‖ + 9 / 4 * ηF * τ +
        4 / 3 * ηF ^ 2 * specNorm (A₁ - X₁ - (A₀ - X₀))
```

The mechanism is that of the continuous case: in the identity of the step the only term of leading
order that carries the increment of the reference is `W = (1 - P₁) (X₁ - X₀) (1 - Q₀)`, which
meets the old error through the orthogonal projector `M ↦ (1 - P₁) M (1 - Q₀)` of the Frobenius
space only in a component of second order. The run, with `ν ≥ ‖(1 - P(T_r(A))) Ȧ‖` and a relative
tube radius `θ ≤ 1/16`, is in
[`Integrators/Matrix/BUGQuasiOptimalityNormalTruncation.lean`](../LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityNormalTruncation.lean):

`norm_bugRun_sub_truncation_le_mul_of_norm_sub_tangentProjAt_le` in [`LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityNormalTruncation.lean`, lines 449–469](../LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityNormalTruncation.lean#L449-L469):

```lean
theorem norm_bugRun_sub_truncation_le_mul_of_norm_sub_tangentProjAt_le {r N : ℕ}
    {A A' : ℝ → Matrix m n ℝ} {U : ℕ → Matrix m (Fin r) ℝ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ}
    {V : ℕ → Matrix n (Fin r) ℝ} {h ρ μ ν τ θ : ℝ} (hh : 0 < h)
    (hAc : ContinuousOn A (Icc 0 (N * h)))
    (hA : ∀ t ∈ Ico 0 (N * h), HasDerivWithinAt A (A' t) (Ici t) t)
    (hμ : ∀ t ∈ Ico 0 (N * h), ‖A' t‖ ≤ μ)
    (hν : ∀ t ∈ Ico 0 (N * h), ‖A' t - tangentProjAt (truncation (A t) r) (A' t)‖ ≤ ν)
    (hσ : ∀ t ∈ Icc 0 (N * h), ρ ≤ (toEuclideanLin (A t)).singularValues (r - 1))
    (hτ : ∀ t ∈ Icc 0 (N * h), (toEuclideanLin (A t)).singularValues r ≤ τ) (hτρ : τ < ρ)
    (hstep : h * (μ / (ρ - τ)) ≤ 1 / 16) (hθ : θ ≤ 1 / 16)
    (hU : ∀ k ≤ N, (U k)ᵀ * U k = 1) (hV : ∀ k ≤ N, (V k)ᵀ * V k = 1)
    (hs : ∀ k < N, Exactness.IsBUGIncrementStep (A (k * h)) (A ((k + 1 : ℕ) * h)) (U k) (S k)
      (V k) (U (k + 1)) (S (k + 1)) (V (k + 1)))
    (htube : Real.exp ((9 / 4 * ((ν + μ / (ρ - τ) * τ) / ρ) +
        5 / 2 * (μ / (ρ - τ)) * (θ + 2 * (h * (μ / (ρ - τ))))) * (N * h)) *
      (‖U 0 * S 0 * (V 0)ᵀ - truncation (A 0) r‖ + 5 / 2 * (μ / (ρ - τ)) * (N * h) * τ) ≤
        θ * ρ) :
    ∀ n ≤ N, ‖U n * S n * (V n)ᵀ - truncation (A (n * h)) r‖ ≤
      Real.exp ((9 / 4 * ((ν + μ / (ρ - τ) * τ) / ρ) +
          5 / 2 * (μ / (ρ - τ)) * (θ + 2 * (h * (μ / (ρ - τ))))) * (n * h)) *
        (‖U 0 * S 0 * (V 0)ᵀ - truncation (A 0) r‖ + 5 / 2 * (μ / (ρ - τ)) * (n * h) * τ)
```

The growth rate is `K = 9/4 (ν + lam τ)/ρ + 5/2 lam (θ + 2 h lam)`: the whole velocity is
multiplied by the relative tail `τ / ρ`, by the relative radius `θ` or by the step number `h lam`.

**The tail seen from the old reference.** In
[`Integrators/Matrix/BUGQuasiOptimalityWeingartenStep.lean`](../LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityWeingartenStep.lean) the source `9/4 η_F τ`
is replaced by `ω`, with `ω² ≥ ‖(A₁ - X₁) Pv₀‖² + ‖Pu₀ (A₁ - X₁)‖²`, the tail at the end of the
step seen from the row and the column space of the old reference, with the factor `1` at leading
order and with every tube radius `θ < 1/2` with `η_F + θ < 1`:

`MatrixBUG.norm_projStep_sub_le_of_trace_of_norm_tail_sq_le` in [`LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityWeingartenStep.lean`, lines 443–463](../LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityWeingartenStep.lean#L443-L463):

```lean
theorem norm_projStep_sub_le_of_trace_of_norm_tail_sq_le (hP : IsOrthProjMat P)
    (hQ : IsOrthProjMat Q) (hP₀ : IsOrthProjMat P₀) (hQ₀ : IsOrthProjMat Q₀)
    (hY₀P : P₀ * Y₀ = Y₀) (hY₀Q : Y₀ * Q₀ = Y₀)
    (hK : P * ((Y₀ + (A₁ - A₀)) * Q₀) = (Y₀ + (A₁ - A₀)) * Q₀)
    (hL : P₀ * (Y₀ + (A₁ - A₀)) * Q = P₀ * (Y₀ + (A₁ - A₀)))
    (hX₀ : X₀ * G₀ * X₀ = X₀) (hc₀ : (X₀ * G₀)ᵀ = X₀ * G₀) (hr₀ : (G₀ * X₀)ᵀ = G₀ * X₀)
    (hX₁ : X₁ * G₁ * X₁ = X₁) (hc₁ : (X₁ * G₁)ᵀ = X₁ * G₁) (hr₁ : (G₁ * X₁)ᵀ = G₁ * X₁)
    (hRG₀ : (A₀ - X₀) * G₀ = 0) (hGR₀ : G₀ * (A₀ - X₀) = 0)
    (htrP : trace P = trace P₀) (htrQ : trace Q = trace Q₀)
    (htrP₀ : trace P₀ = trace (X₀ * G₀)) (htrQ₀ : trace Q₀ = trace (G₀ * X₀))
    (hG₀ : specNorm G₀ ≤ g) (hG₁ : specNorm G₁ ≤ g) (hξ₂ : g * specNorm (X₁ - X₀) ≤ ηX)
    (hδ : g * specNorm (A₁ - X₁ - (A₀ - X₀)) ≤ ηR) (hξ : g * ‖X₁ - X₀‖ ≤ ηF)
    (hν : g * ‖A₁ - A₀‖ ≤ ηF) (he : g * ‖Y₀ - X₀‖ ≤ θ) (hc0 : 0 ≤ c)
    (hc : 1 ≤ (1 - 2 * θ) * c) (hd0 : 0 ≤ d) (hd : 1 ≤ (1 - (ηF + θ)) * d) (hβ0 : 0 ≤ β)
    (hβ : 2 * (ηX * (ηX + θ) * d * (1 + d)) ≤ β ^ 2) (hω0 : 0 ≤ ω)
    (hω : ‖(A₁ - X₁) * (G₀ * X₀)‖ ^ 2 + ‖X₀ * G₀ * (A₁ - X₁)‖ ^ 2 ≤ ω ^ 2) :
    ‖P * (Y₀ + (A₁ - A₀)) * Q - X₁‖ ≤
      (1 + 3 / 2 * ηR + ηX * (ηX + θ) * d * (1 + d) * (1 + ηR) ^ 2 +
          c * ηF * (ηR + ηX * (d * (1 + ηR) + 1))) * ‖Y₀ - X₀‖ +
        (1 + β + c * ηF * (1 + d * ηX)) * ω +
        c ^ 2 * ηF ^ 2 * specNorm (A₁ - X₁ - (A₀ - X₀))
```

The source has a form in the increment of the data: for a reflexive generalized inverse `G₀` and
`g ‖A₁ - X₁‖₂ ≤ q ≤ 1`, `(1 - q)² (‖(A₁ - X₁) Pv₀‖² + ‖Pu₀ (A₁ - X₁)‖²)` is at most
`‖(A₁ - X₁) (A₁ - A₀)ᵀ G₀ᵀ‖² + ‖G₀ᵀ (A₁ - A₀)ᵀ (A₁ - X₁)‖²`, the two parts of the Weingarten map
`Z ↦ G₀ᵀ Zᵀ R + R Zᵀ G₀ᵀ` of section 3.8 at the increment of the data. The run, for every
sequence `B` that satisfies the recursion of the module docstring:

`norm_bugRun_sub_truncation_le_of_norm_tail_sq_le` in [`LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityWeingartenTruncation.lean`, lines 239–269](../LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityWeingartenTruncation.lean#L239-L269):

```lean
theorem norm_bugRun_sub_truncation_le_of_norm_tail_sq_le {r N : ℕ} (hr : 0 < r)
    {A : ℕ → Matrix m n ℝ} {U : ℕ → Matrix m (Fin r) ℝ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ}
    {V : ℕ → Matrix n (Fin r) ℝ} {ρ ηX ηR ηF θ c d β ω B : ℕ → ℝ} (hρ : ∀ k < N, 0 < ρ k)
    (hσ₀ : ∀ k < N, ρ k ≤ (toEuclideanLin (A k)).singularValues (r - 1))
    (hσ₁ : ∀ k < N, ρ k ≤ (toEuclideanLin (A (k + 1))).singularValues (r - 1))
    (hηX : ∀ k < N,
      specNorm (truncation (A (k + 1)) r - truncation (A k) r) ≤ ηX k * ρ k)
    (hηR : ∀ k < N, specNorm (A (k + 1) - truncation (A (k + 1)) r -
      (A k - truncation (A k) r)) ≤ ηR k * ρ k)
    (hηF : ∀ k < N, ‖truncation (A (k + 1)) r - truncation (A k) r‖ ≤ ηF k * ρ k)
    (hηA : ∀ k < N, ‖A (k + 1) - A k‖ ≤ ηF k * ρ k)
    (hc0 : ∀ k < N, 0 ≤ c k) (hc : ∀ k < N, 1 ≤ (1 - 2 * θ k) * c k)
    (hd0 : ∀ k < N, 0 ≤ d k) (hd : ∀ k < N, 1 ≤ (1 - (ηF k + θ k)) * d k)
    (hβ0 : ∀ k < N, 0 ≤ β k)
    (hβ : ∀ k < N, 2 * (ηX k * (ηX k + θ k) * d k * (1 + d k)) ≤ β k ^ 2)
    (hω0 : ∀ k < N, 0 ≤ ω k)
    (hω : ∀ k < N, ‖(A (k + 1) - truncation (A (k + 1)) r) *
          ((truncation (A k) r).pinv * truncation (A k) r)‖ ^ 2 +
        ‖truncation (A k) r * (truncation (A k) r).pinv *
          (A (k + 1) - truncation (A (k + 1)) r)‖ ^ 2 ≤ ω k ^ 2)
    (hU : ∀ k ≤ N, (U k)ᵀ * U k = 1) (hV : ∀ k ≤ N, (V k)ᵀ * V k = 1)
    (hs : ∀ k < N, Exactness.IsBUGIncrementStep (A k) (A (k + 1)) (U k) (S k) (V k)
      (U (k + 1)) (S (k + 1)) (V (k + 1)))
    (h0 : ‖U 0 * S 0 * (V 0)ᵀ - truncation (A 0) r‖ ≤ B 0)
    (htube : ∀ k < N, B k ≤ θ k * ρ k)
    (hB : ∀ k < N,
      (1 + 3 / 2 * ηR k + ηX k * (ηX k + θ k) * d k * (1 + d k) * (1 + ηR k) ^ 2 +
          c k * ηF k * (ηR k + ηX k * (d k * (1 + ηR k) + 1))) * B k +
        (1 + β k + c k * ηF k * (1 + d k * ηX k)) * ω k +
        c k ^ 2 * ηF k ^ 2 * (ηR k * ρ k) ≤ B (k + 1)) :
    ∀ n ≤ N, ‖U n * S n * (V n)ᵀ - truncation (A n) r‖ ≤ B n
```

At leading order in the step the recursion is `B (k+1) = (1 + 3/2 η_R + η_X θ d (1 + d)) B k + ω k`.
Here the hypotheses are on the data at the grid points only.

**Robust and quasi-optimal certificates on one run.** The quasi-optimal bounds need a gap
`σ_r(A) ≤ τ < ρ ≤ σ_{r-1}(A)` on every step, the robust bounds do not. In
[`Integrators/Matrix/BUGHybridQuasiOptimality.lean`](../LeanDLRA/Integrators/Matrix/BUGHybridQuasiOptimality.lean) both are combined on a run in
which the rank `r n` changes from step to step. With `a n = ‖Y n - A n‖`,
`d n = ‖Y n - T_{r n}(A n)‖`, the tail `s n = ‖A n - T_{r n}(A n)‖` and local errors `δ n`, every
step satisfies `a (n + 1) ≤ a n + δ n` and `|a n - d n| ≤ s n`, and a step may be certified:
`d n ≤ Ed n → d (n + 1) ≤ Ed (n + 1)`.

`le_and_le_of_forall_hybrid_step` in [`LeanDLRA/Integrators/Matrix/BUGHybridQuasiOptimality.lean`, lines 74–81](../LeanDLRA/Integrators/Matrix/BUGHybridQuasiOptimality.lean#L74-L81):

```lean
theorem le_and_le_of_forall_hybrid_step {N : ℕ} {a d s δ Ea Ed : ℕ → ℝ} {g : ℕ → Prop}
    (ha : ∀ k < N, a (k + 1) ≤ a k + δ k)
    (hda : ∀ k ≤ N, d k ≤ a k + s k) (had : ∀ k ≤ N, a k ≤ d k + s k)
    (hq : ∀ k < N, g k → d k ≤ Ed k → d (k + 1) ≤ Ed (k + 1))
    (h0a : a 0 ≤ Ea 0) (h0d : d 0 ≤ Ed 0)
    (hEd : ∀ k < N, g k ∨ Ea k + δ k + s (k + 1) ≤ Ed (k + 1))
    (hEa : ∀ k < N, Ea k + δ k ≤ Ea (k + 1) ∨ Ed (k + 1) + s (k + 1) ≤ Ea (k + 1)) :
    ∀ n ≤ N, d n ≤ Ed n ∧ a n ≤ Ea n
```

Every pair `Ea`, `Ed` that dominates the initial errors and satisfies the two inequalities on
every step bounds both errors; the choice `Ea n = a 0 + ∑ δ` is the robust bound. A truncation of
an iterate to a lower rank is a certified step by
`EckartYoung.norm_truncation_sub_truncation_le_of_norm_sub_le`, and the gap is checked on the
iterate by `EckartYoung.le_singularValues_of_norm_sub_truncation_le`. The run of BUG steps at the
current rank with the gap checked on the iterate:

`norm_bugRun_sub_truncation_le_and_norm_sub_le_of_forall_hybrid_step` in [`LeanDLRA/Integrators/Matrix/BUGHybridQuasiOptimality.lean`, lines 288–320](../LeanDLRA/Integrators/Matrix/BUGHybridQuasiOptimality.lean#L288-L320):

```lean
theorem norm_bugRun_sub_truncation_le_and_norm_sub_le_of_forall_hybrid_step {N : ℕ}
    {A A' : ℝ → Matrix m n ℝ} {Y : ℕ → Matrix m n ℝ} {r : ℕ → ℕ}
    {U₀ U₁ : ∀ k, Matrix m (Fin (r k)) ℝ} {S₀ S₁ : ∀ k, Matrix (Fin (r k)) (Fin (r k)) ℝ}
    {V₀ V₁ : ∀ k, Matrix n (Fin (r k)) ℝ} {h : ℝ} {ρ μ τ lam δ Ea Ed : ℕ → ℝ} {g : ℕ → Prop}
    (hh : 0 < h) (hAc : ContinuousOn A (Icc 0 (N * h)))
    (hA : ∀ t ∈ Ico 0 (N * h), HasDerivWithinAt A (A' t) (Ici t) t)
    (hδ : ∀ k < N, ‖Y (k + 1) - Y k - (A ((k + 1 : ℕ) * h) - A (k * h))‖ ≤ δ k)
    (hμ : ∀ k < N, g k → ∀ t ∈ Ico (k * h) ((k + 1 : ℕ) * h), ‖A' t‖ ≤ μ k)
    (hτ : ∀ k < N, g k → ∀ t ∈ Icc (k * h) ((k + 1 : ℕ) * h),
      (toEuclideanLin (A t)).singularValues (r k) ≤ τ k)
    (hτρ : ∀ k < N, g k → τ k < ρ k) (hlam : ∀ k < N, g k → μ k ≤ lam k * (ρ k - τ k))
    (hstep : ∀ k < N, g k → h * lam k ≤ 1 / 16)
    (hr : ∀ k < N, g k → r (k + 1) = r k)
    (hY₀ : ∀ k < N, g k → Y k = U₀ k * S₀ k * (V₀ k)ᵀ)
    (hY₁ : ∀ k < N, g k → Y (k + 1) = U₁ k * S₁ k * (V₁ k)ᵀ)
    (hU₀ : ∀ k < N, g k → (U₀ k)ᵀ * U₀ k = 1) (hV₀ : ∀ k < N, g k → (V₀ k)ᵀ * V₀ k = 1)
    (hU₁ : ∀ k < N, g k → (U₁ k)ᵀ * U₁ k = 1) (hV₁ : ∀ k < N, g k → (V₁ k)ᵀ * V₁ k = 1)
    (hs : ∀ k < N, g k → Exactness.IsBUGIncrementStep (A (k * h)) (A ((k + 1 : ℕ) * h))
      (U₀ k) (S₀ k) (V₀ k) (U₁ k) (S₁ k) (V₁ k))
    (hgap : ∀ k < N, g k → ρ k + Ed k + τ k + μ k * h ≤
      (toEuclideanLin (Y k)).singularValues (r k - 1))
    (hE16 : ∀ k < N, g k → Ed k ≤ ρ k / 16)
    (hQ : ∀ k < N, g k → (1 + 9 / 2 * (h * lam k)) * Ed k +
        11 / 5 * (h * lam k) * (toEuclideanLin (A ((k + 1 : ℕ) * h))).singularValues (r k) +
        4 / 3 * (h * lam k) ^ 2 * ((toEuclideanLin (A (k * h))).singularValues (r k) +
          (toEuclideanLin (A ((k + 1 : ℕ) * h))).singularValues (r k)) ≤ Ed (k + 1))
    (h0a : ‖Y 0 - A ((0 : ℕ) * h)‖ ≤ Ea 0)
    (h0d : ‖Y 0 - truncation (A ((0 : ℕ) * h)) (r 0)‖ ≤ Ed 0)
    (hEd : ∀ k < N, g k ∨ Ea k + δ k +
      ‖A ((k + 1 : ℕ) * h) - truncation (A ((k + 1 : ℕ) * h)) (r (k + 1))‖ ≤ Ed (k + 1))
    (hEa : ∀ k < N, Ea k + δ k ≤ Ea (k + 1) ∨ Ed (k + 1) +
      ‖A ((k + 1 : ℕ) * h) - truncation (A ((k + 1 : ℕ) * h)) (r (k + 1))‖ ≤ Ea (k + 1)) :
    ∀ n ≤ N, ‖Y n - truncation (A (n * h)) (r n)‖ ≤ Ed n ∧ ‖Y n - A (n * h)‖ ≤ Ea n
```

**Rank-adaptive runs.** The file [`Integrators/Matrix/BUGAdaptiveQuasiOptimality.lean`](../LeanDLRA/Integrators/Matrix/BUGAdaptiveQuasiOptimality.lean)
uses the tail seen from the old reference as source and allows two kinds of certified steps: a
step whose result is within `γ k` of a BUG step at the current rank `r k` (the gap checked on the
iterate: `ρ k + Ed k + τ k + ψ k ≤ σ_{r k - 1}(Y k)`), and a truncation
`Y (k+1) = T_{r (k+1)}(Z k)` of a matrix `Z k` with `‖Z k - Y k - ΔA‖ ≤ ζ k` to a lower, the same
or a higher rank (the augmented solution of [CerutiKuschLubich2022] is one such `Z k`), with the
gap checked on `Z k`. On every other step the bound continues with the local error `δ k` and the
tail.

`norm_adaptiveBugRun_sub_truncation_le_and_norm_sub_le` in [`LeanDLRA/Integrators/Matrix/BUGAdaptiveQuasiOptimality.lean`, lines 288–341](../LeanDLRA/Integrators/Matrix/BUGAdaptiveQuasiOptimality.lean#L288-L341):

```lean
theorem norm_adaptiveBugRun_sub_truncation_le_and_norm_sub_le {N : ℕ}
    {A Y Z : ℕ → Matrix m n ℝ} {r : ℕ → ℕ}
    {U₀ U₁ : ∀ k, Matrix m (Fin (r k)) ℝ} {S₀ S₁ : ∀ k, Matrix (Fin (r k)) (Fin (r k)) ℝ}
    {V₀ V₁ : ∀ k, Matrix n (Fin (r k)) ℝ}
    {ρ τ ψ ηX ηR ηF θ c d β ω γ ρT τT ζ δ Ea Ed : ℕ → ℝ} {g t : ℕ → Prop}
    (hδ : ∀ k < N, ‖Y (k + 1) - Y k - (A (k + 1) - A k)‖ ≤ δ k)
    (hr : ∀ k < N, g k → r (k + 1) = r k) (hr0 : ∀ k < N, g k → 0 < r k)
    (hY₀ : ∀ k < N, g k → Y k = U₀ k * S₀ k * (V₀ k)ᵀ)
    (hγ : ∀ k < N, g k → ‖Y (k + 1) - U₁ k * S₁ k * (V₁ k)ᵀ‖ ≤ γ k)
    (hU₀ : ∀ k < N, g k → (U₀ k)ᵀ * U₀ k = 1) (hV₀ : ∀ k < N, g k → (V₀ k)ᵀ * V₀ k = 1)
    (hU₁ : ∀ k < N, g k → (U₁ k)ᵀ * U₁ k = 1) (hV₁ : ∀ k < N, g k → (V₁ k)ᵀ * V₁ k = 1)
    (hs : ∀ k < N, g k → Exactness.IsBUGIncrementStep (A k) (A (k + 1))
      (U₀ k) (S₀ k) (V₀ k) (U₁ k) (S₁ k) (V₁ k))
    (hρ : ∀ k < N, g k → 0 < ρ k)
    (hτ : ∀ k < N, g k → (toEuclideanLin (A k)).singularValues (r k) ≤ τ k)
    (hψ : ∀ k < N, g k → Curvature.specNorm (A (k + 1) - A k) ≤ ψ k)
    (hgap : ∀ k < N, g k → ρ k + Ed k + τ k + ψ k ≤
      (toEuclideanLin (Y k)).singularValues (r k - 1))
    (hηX : ∀ k < N, g k → Curvature.specNorm
      (truncation (A (k + 1)) (r k) - truncation (A k) (r k)) ≤ ηX k * ρ k)
    (hηR : ∀ k < N, g k → Curvature.specNorm (A (k + 1) - truncation (A (k + 1)) (r k) -
      (A k - truncation (A k) (r k))) ≤ ηR k * ρ k)
    (hηF : ∀ k < N, g k →
      ‖truncation (A (k + 1)) (r k) - truncation (A k) (r k)‖ ≤ ηF k * ρ k)
    (hηA : ∀ k < N, g k → ‖A (k + 1) - A k‖ ≤ ηF k * ρ k)
    (htube : ∀ k < N, g k → Ed k ≤ θ k * ρ k)
    (hc0 : ∀ k < N, g k → 0 ≤ c k) (hc : ∀ k < N, g k → 1 ≤ (1 - 2 * θ k) * c k)
    (hd0 : ∀ k < N, g k → 0 ≤ d k) (hd : ∀ k < N, g k → 1 ≤ (1 - (ηF k + θ k)) * d k)
    (hβ0 : ∀ k < N, g k → 0 ≤ β k)
    (hβ : ∀ k < N, g k → 2 * (ηX k * (ηX k + θ k) * d k * (1 + d k)) ≤ β k ^ 2)
    (hω0 : ∀ k < N, g k → 0 ≤ ω k)
    (hω : ∀ k < N, g k → ‖(A (k + 1) - truncation (A (k + 1)) (r k)) *
          ((truncation (A k) (r k)).pinv * truncation (A k) (r k))‖ ^ 2 +
        ‖truncation (A k) (r k) * (truncation (A k) (r k)).pinv *
          (A (k + 1) - truncation (A (k + 1)) (r k))‖ ^ 2 ≤ ω k ^ 2)
    (hB : ∀ k < N, g k →
      (1 + 3 / 2 * ηR k + ηX k * (ηX k + θ k) * d k * (1 + d k) * (1 + ηR k) ^ 2 +
          c k * ηF k * (ηR k + ηX k * (d k * (1 + ηR k) + 1))) * Ed k +
        (1 + β k + c k * ηF k * (1 + d k * ηX k)) * ω k +
        c k ^ 2 * ηF k ^ 2 * (ηR k * ρ k) + γ k ≤ Ed (k + 1))
    (hZ : ∀ k < N, t k → Y (k + 1) = truncation (Z k) (r (k + 1)))
    (hζ : ∀ k < N, t k → ‖Z k - Y k - (A (k + 1) - A k)‖ ≤ ζ k)
    (hτT : ∀ k < N, t k → (toEuclideanLin (A (k + 1))).singularValues (r (k + 1)) ≤ τT k)
    (hρT : ∀ k < N, t k → ρT k + (Ea k + ζ k) ≤
      (toEuclideanLin (Z k)).singularValues (r (k + 1) - 1))
    (hgapT : ∀ k < N, t k → τT k + 2 * (Ea k + ζ k) < ρT k)
    (hT : ∀ k < N, t k →
      (ρT k - (Ea k + ζ k)) / (ρT k - τT k - 2 * (Ea k + ζ k)) * (Ea k + ζ k) ≤ Ed (k + 1))
    (h0a : ‖Y 0 - A 0‖ ≤ Ea 0) (h0d : ‖Y 0 - truncation (A 0) (r 0)‖ ≤ Ed 0)
    (hEd : ∀ k < N, g k ∨ t k ∨
      Ea k + δ k + ‖A (k + 1) - truncation (A (k + 1)) (r (k + 1))‖ ≤ Ed (k + 1))
    (hEa : ∀ k < N, Ea k + δ k ≤ Ea (k + 1) ∨
      Ed (k + 1) + ‖A (k + 1) - truncation (A (k + 1)) (r (k + 1))‖ ≤ Ea (k + 1)) :
    ∀ n ≤ N, ‖Y n - truncation (A n) (r n)‖ ≤ Ed n ∧ ‖Y n - A n‖ ≤ Ea n
```

All hypotheses are on the data at the grid points and on the iterates; the sequences `Ed`, `Ea`
are any solution of the inequalities.

What is not shown. The truncation of the augmented solution is not treated in the fixed-rank files
(there `d_K`, `d_L` are not small); the adaptive file treats it through the certified steps and
the gap on `Z k`. The smallness conditions are hypotheses on the data or on the iterates. The
constants `9 / 4`, `5 / 2`, `4 / 3`, `23 / 10` are those of the proofs. The example of
[`Integrators/Matrix/BUGQuasiOptimalityTruncation.lean`](../LeanDLRA/Integrators/Matrix/BUGQuasiOptimalityTruncation.lean) satisfies the hypotheses
of the step bound for a moving reference with a tail and an error that are not zero.

### 5.5 The constants of the BUG capture estimate and of the local error are attained

The local error bound `IsBUGStep.local_error_two_mul` (section 5.3) is
`‖Y₁ - A(t₁)‖ ≤ (e^{L h} - 1) (B h + √2 ϑ) + √2 ϑ`, `ϑ = h (2 L B h + ε)`, and rests on the
capture estimate `‖(1 - P₁) A(t₁)‖ ≤ h (2 L B h + ε)` (`kstep_capture_two_mul`). The file
[`Integrators/BUGCaptureSharp.lean`](../LeanDLRA/Integrators/BUGCaptureSharp.lean) has examples in `ℂ`, as a real inner product
space of dimension two, that bound the constants from below.

`BUGCaptureExample.norm_sub_eq_local_error_two_mul` in [`LeanDLRA/Integrators/BUGCaptureSharp.lean`, lines 102–105](../LeanDLRA/Integrators/BUGCaptureSharp.lean#L102-L105):

```lean
theorem norm_sub_eq_local_error_two_mul {ε h : ℝ} (hε : 0 ≤ ε) (hh : 0 ≤ h) :
    ‖(fun _ : ℝ => (0 : ℂ)) h - (fun t : ℝ => 0 + (t : ℂ) * ((ε : ℂ) * (1 + Complex.I))) h‖ =
      (Real.exp (0 * h) - 1) * (√2 * ε * h + √2 * (h * (2 * 0 * (√2 * ε) * h + ε)))
        + √2 * (h * (2 * 0 * (√2 * ε) * h + ε))
```

`exists_isBUGStep_mul_lt_norm_sub` in [`LeanDLRA/Integrators/BUGCaptureSharp.lean`, lines 249–252](../LeanDLRA/Integrators/BUGCaptureSharp.lean#L249-L252):

```lean
theorem exists_isBUGStep_mul_lt_norm_sub {c : ℝ} (hc : c < √2) :
    ∃ (F : ℝ → ℂ → ℂ) (P₀ Q₀ P₁ Q₁ : ℂ →L[ℝ] ℂ) (YK YL YS A : ℝ → ℂ) (B : ℝ),
      IsBUGStep F 1 P₀ Q₀ P₁ Q₁ 0 1 0 YK YL YS ∧ IsLipschitzField F 0 ∧ IsBoundedField F B ∧
        ODESolution F A 0 1 ∧ A 0 = 0 ∧ c * (1 * 1) < ‖YS 1 - A 1‖
```

`exists_kstep_mul_lt_norm` in [`LeanDLRA/Integrators/BUGCaptureSharp.lean`, lines 265–270](../LeanDLRA/Integrators/BUGCaptureSharp.lean#L265-L270):

```lean
theorem exists_kstep_mul_lt_norm {c : ℝ} (hc : c < 1 / 2) :
    ∃ (F : ℝ → ℂ → ℂ) (P₁ Q₀ : ℂ →L[ℝ] ℂ) (YK A : ℝ → ℂ) (L B : ℝ),
      0 < L ∧ IsLipschitzField F L ∧ IsBoundedField F B ∧ IsOrthProj P₁ ∧ IsOrthProj Q₀ ∧
        ODESolution F A 0 1 ∧ ODESolution (fun t x => Q₀ (F t x)) YK 0 1 ∧ YK 0 = A 0 ∧
        P₁ (YK 1) = YK 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, ‖(1 - P₁) ((1 - Q₀) (F t (YK 1)))‖ ≤ 0) ∧
        1 * (c * L * B * 1 + 0) < ‖(1 - P₁) (A 1)‖
```

For the constant field `ε (1 + i)` (`L = 0`), the zero old projectors and projectors after the step
onto the real and the imaginary axis, the local error bound is an equality, `‖Y₁ - A(t₁)‖ = √2 h ε`
for every `ε ≥ 0` and `h ≥ 0`; so the factor `√2` of `ε` cannot be lowered. For the field
`F(x) = 1 + i L min(|Re x|, 1)` the capture is `‖(1 - P₁) A(t₁)‖ = L / 2`, so the constant `2` of
`kstep_capture_two_mul` cannot be replaced by a number below `1 / 2`. Not shown: the optimal
constant between `1 / 2` and `2`, and the sharpness of the dependence on `L` in the exponential.

### 5.6 A posteriori bound through a lagged sweep

Let `A' = F(t, A)` with `F = M + N` one-sided Lipschitz with constant `ℓ`, and `N` Lipschitz with
constant `κ`. For any curve `Y` (for example the interpolant of the iterates of a low-rank
integrator; no differentiability is needed) let `Z` solve the equation in which `N` is evaluated
along `Y`, `Z' = M(t, Z) + N(t, Y t)`. The defect of `Z` in the full equation is
`N(t, Y) - N(t, Z)`, of norm at most `κ ‖Y - Z‖`. In
[`Foundations/SweepAposteriori.lean`](../LeanDLRA/Foundations/SweepAposteriori.lean):

`norm_sub_le_add_gronwallBound_of_sweep` in [`LeanDLRA/Foundations/SweepAposteriori.lean`, lines 65–71](../LeanDLRA/Foundations/SweepAposteriori.lean#L65-L71):

```lean
theorem norm_sub_le_add_gronwallBound_of_sweep (hF : IsOneSidedLipschitzField F ℓ)
    (hN : IsLipschitzField N κ) (hκ : 0 ≤ κ) (hsplit : ∀ t x, F t x = M t x + N t x)
    {a b δ ρ : ℝ} (hA : ODESolution F A a b)
    (hZ : ODESolution (fun t z => M t z + N t (Y t)) Z a b)
    (hρ : ∀ t ∈ Ico a b, ‖Y t - Z t‖ ≤ ρ) (h0 : ‖Z a - A a‖ ≤ δ) :
    ∀ t ∈ Icc a b,
      ‖Y t - A t‖ ≤ ‖Y t - Z t‖ + gronwallBound δ ℓ (κ * ρ) (t - a)
```

`norm_sub_le_add_of_sweep_steps` in [`LeanDLRA/Foundations/SweepAposteriori.lean`, lines 82–90](../LeanDLRA/Foundations/SweepAposteriori.lean#L82-L90):

```lean
theorem norm_sub_le_add_of_sweep_steps (hF : IsOneSidedLipschitzField F ℓ)
    (hN : IsLipschitzField N κ) (hκ : 0 ≤ κ) (hsplit : ∀ t x, F t x = M t x + N t x)
    {t₀ h : ℝ} (hh : 0 ≤ h) {K : ℕ} (hA : ODESolution F A t₀ (t₀ + K * h))
    (hZ : ODESolution (fun t z => M t z + N t (Y t)) Z t₀ (t₀ + K * h)) {ρ q : ℕ → ℝ}
    (hρ : ∀ n < K, ∀ t ∈ Ico (t₀ + n * h) (t₀ + (n + 1) * h), ‖Y t - Z t‖ ≤ ρ n)
    (h0 : ‖Z t₀ - A t₀‖ ≤ q 0)
    (hq : ∀ n < K, gronwallBound (q n) ℓ (κ * ρ n) h ≤ q (n + 1)) :
    ∀ n ≤ K, ‖Y (t₀ + n * h) - A (t₀ + n * h)‖ ≤
      ‖Y (t₀ + n * h) - Z (t₀ + n * h)‖ + q n
```

The error of `Y` is bounded by the computable distance `‖Y - Z‖`, plus a Grönwall term in which
only `ℓ` and the constant `κ` of the part `N` enter. The distance `Y - Z` is the residual of `Y`
integrated with the flow of `M`, so the bound sees the norm of the integrated residual and not the
integral of its norm. For `M = 0` the curve `Z` is the Picard iterate of `Y`. The module docstring
names Picard iteration and waveform relaxation as the mechanism and [BillaudFriessNouy2017,
Prop. 1] for the residual bound with a moving reduced space.

## 6. Projector splitting and variants of the BUG integrator

### 6.1 The projector-splitting integrator

The projector-splitting integrator of [LubichOseledets2014], also called the KSL integrator,
performs the K-step, then an S-step backward in time, then the L-step, each starting from the
result of the one before.

`MatrixKSL.IsStep` in [`LeanDLRA/Integrators/Matrix/ProjectorSplitting.lean`, lines 292–307](../LeanDLRA/Integrators/Matrix/ProjectorSplitting.lean#L292-L307):

```lean
structure IsStep (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (t₀ t₁ : ℝ) (U₀ : Matrix m r ℝ)
    (S₀ : Matrix r r ℝ) (V₀ : Matrix n r ℝ) (U₁ : Matrix m r ℝ) (Ŝ₁ : Matrix r r ℝ)
    (K : ℝ → Matrix m r ℝ) (S : ℝ → Matrix r r ℝ) (Lf : ℝ → Matrix n r ℝ) : Prop where
  orthV₀ : V₀ᵀ * V₀ = 1
  /-- K-step `K' = F(t, K V₀ᵀ) V₀`. -/
  kSol : ODESolution (kField V₀ F) K t₀ t₁
  kStart : K t₀ = U₀ * S₀
  orthU₁ : U₁ᵀ * U₁ = 1
  /-- QR factorization of the K-step result. -/
  kQR : K t₁ = U₁ * Ŝ₁
  /-- Backward S-step `S' = -U₁ᵀ F(t, U₁ S V₀ᵀ) V₀`. -/
  sSol : ODESolution (sField U₁ V₀ F) S t₀ t₁
  sStart : S t₀ = Ŝ₁
  /-- L-step `L' = F(t, U₁ Lᵀ)ᵀ U₁`. -/
  lSol : ODESolution (lField U₁ F) Lf t₀ t₁
  lStart : Lf t₀ = V₀ * (S t₁)ᵀ
```

`MatrixKSL.stepRel` in [`LeanDLRA/Integrators/Matrix/KSLStep.lean`, lines 82–87](../LeanDLRA/Integrators/Matrix/KSLStep.lean#L82-L87):

```lean
def stepRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (r : ℕ) : StepRel (Matrix m n ℝ) :=
  fun t₀ t₁ Y₀ Y₁ =>
    ∃ (U₀ : Matrix m (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ : Matrix n (Fin r) ℝ)
      (U₁ : Matrix m (Fin r) ℝ) (Ŝ₁ : Matrix (Fin r) (Fin r) ℝ) (K : ℝ → Matrix m (Fin r) ℝ)
      (S : ℝ → Matrix (Fin r) (Fin r) ℝ) (Lf : ℝ → Matrix n (Fin r) ℝ),
      Y₀ = U₀ * S₀ * V₀ᵀ ∧ IsStep F t₀ t₁ U₀ S₀ V₀ U₁ Ŝ₁ K S Lf ∧ Y₁ = U₁ * (Lf t₁)ᵀ
```

`MatrixKSL.isTubeLocal_stepRel` in [`LeanDLRA/Integrators/Matrix/KSLRun.lean`, lines 271–273](../LeanDLRA/Integrators/Matrix/KSLRun.lean#L271-L273):

```lean
theorem isTubeLocal_stepRel (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n) :
    StepMethod.IsTubeLocal (fun G : ℝ → Matrix m n ℝ → Matrix m n ℝ => stepRel G r)
      (fun Y => Y.rank ≤ r) 4
```

`MatrixKSL.exists_run_norm_sub_le` in [`LeanDLRA/Integrators/Matrix/KSLRun.lean`, lines 303–313](../LeanDLRA/Integrators/Matrix/KSLRun.lean#L303-L313):

```lean
theorem exists_run_norm_sub_le
    (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hε : FactoredNormalBoundOn F r (tubeSet A t₀ (t₀ + N * h) ρ) ε) (hε₀ : 0 ≤ ε)
    (hh : 0 ≤ h) (hNT : N * h ≤ T)
    (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n)
    {Y₀ : Matrix m n ℝ} (hY₀ : Y₀.rank ≤ r) (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : Real.exp (L * T) * δ + T * Real.exp (L * T) * (10 * L * B * h + ε) + 4 * B * h < ρ) :
    ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧ IsRun (stepRel F r) (uniformGrid t₀ h) N Y ∧
      ∀ n ≤ N, (Y n).rank ≤ r ∧ ‖Y n - A (t₀ + n * h)‖ ≤
        Real.exp (L * T) * δ + T * Real.exp (L * T) * (10 * L * B * h + ε)
```

The hypotheses are those of the BUG theorem of section 5.2, without the bound `H` on the step
size. Conclusion: there is a run of `N` projector-splitting steps of size `h` from `Y₀`, every
value has rank at most `r`, and

`‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} δ + T e^{L T} (10 L B h + ε)` for all `n ≤ N`.

The constants depend on `L`, `B` and `T` only, and not on singular values. The smallness
condition `hsmall` asks that this bound plus `4 * B * h` is smaller than `ρ`. The theorem is an
instance of the run theorem of section 4.3, with the matrices of rank at most `r` as
admissible values and margin constant 4. `MatrixKSL.IsRun.norm_sub_le` gives the bound for every
run. The older form with global assumptions and a given sequence of steps is
`MatrixKSL.global_error` in
[`LeanDLRA/Integrators/Matrix/ProjectorSplitting.lean`](../LeanDLRA/Integrators/Matrix/ProjectorSplitting.lean);
its constant in front of `h` is `11 L B T e^{L T}`.

Source: [KieriLubichWalach2016, Thm. 2.1] for the error bound; [LubichOseledets2014, §3.2] for
the integrator. The explicit constants are those of the formal statement.

### 6.2 The parallel BUG integrator

In the parallel BUG integrator of [CerutiKuschLubich2024] the K-step, the L-step and the S-step
all start from the old factors `U₀`, `S₀`, `V₀` and can be computed at the same time. The
results are assembled in the bases augmented by the new directions found in the K-step and the
L-step (`MatrixParallelBUG.augmented`). The docstring of `MatrixParallelBUG.augmentedRel` says
that this matrix has rank at most `2 * r` (the core has no lemma with this bound for
`MatrixParallelBUG.augmented`); it is then truncated. The core has two results: one for the
integrator with a fixed rank `r`, in which the truncation is a best approximation of rank at
most `r`, and one for the integrator with a truncation tolerance, whose rank changes from step
to step.

**Fixed rank.**

`MatrixParallelBUG.IsStep` in [`LeanDLRA/Integrators/Matrix/ParallelBUG.lean`, lines 234–257](../LeanDLRA/Integrators/Matrix/ParallelBUG.lean#L234-L257):

```lean
structure IsStep (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (t₀ t₁ : ℝ) (U₀ : Matrix m r ℝ)
    (S₀ : Matrix r r ℝ) (V₀ : Matrix n r ℝ) (U₁ : Matrix m s ℝ) (V₁ : Matrix n s' ℝ)
    (K : ℝ → Matrix m r ℝ) (Lf : ℝ → Matrix n r ℝ) (Sb : ℝ → Matrix r r ℝ) : Prop where
  orthU₀ : U₀ᵀ * U₀ = 1
  orthV₀ : V₀ᵀ * V₀ = 1
  /-- K-step (3.1): `K' = F(t, K V₀ᵀ) V₀`. -/
  kSol : ODESolution (kField V₀ F) K t₀ t₁
  kStart : K t₀ = U₀ * S₀
  /-- L-step (3.2): `L' = F(t, U₀ Lᵀ)ᵀ U₀`. -/
  lSol : ODESolution (lField U₀ F) Lf t₀ t₁
  lStart : Lf t₀ = V₀ * S₀ᵀ
  /-- S-step (3.3): `S̄' = U₀ᵀ F(t, U₀ S̄ V₀ᵀ) V₀`. -/
  sSol : ODESolution (sField U₀ V₀ F) Sb t₀ t₁
  sStart : Sb t₀ = S₀
  /-- The new left directions are orthogonal to `U₀`. -/
  perpU : U₁ᵀ * U₀ = 0
  /-- `Û = (U₀, Ũ₁)` captures `(U₀, K(t₁))`: its range contains the range of `(U₀, K(t₁))`
  (`Ũ₁` may contain further directions and need not be orthonormal). -/
  capU : U₁ * U₁ᵀ * ((1 - U₀ * U₀ᵀ) * K t₁) = (1 - U₀ * U₀ᵀ) * K t₁
  /-- The new right directions are orthogonal to `V₀`. -/
  perpV : V₁ᵀ * V₀ = 0
  /-- `V̂ = (V₀, Ṽ₁)` captures `(V₀, L(t₁))`: its range contains the range of `(V₀, L(t₁))`
  (`Ṽ₁` may contain further directions and need not be orthonormal). -/
  capV : V₁ * V₁ᵀ * ((1 - V₀ * V₀ᵀ) * Lf t₁) = (1 - V₀ * V₀ᵀ) * Lf t₁
```

`MatrixParallelBUG.augmentedRel` in [`LeanDLRA/Integrators/Matrix/ParallelBUGStep.lean`, lines 176–182](../LeanDLRA/Integrators/Matrix/ParallelBUGStep.lean#L176-L182):

```lean
def augmentedRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (r : ℕ) : StepRel (Matrix m n ℝ) :=
  fun t₀ t₁ Y₀ Y₁ =>
    ∃ (U₀ : Matrix m (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ : Matrix n (Fin r) ℝ)
      (K : ℝ → Matrix m (Fin r) ℝ) (Lf : ℝ → Matrix n (Fin r) ℝ)
      (Sb : ℝ → Matrix (Fin r) (Fin r) ℝ),
      Y₀ = U₀ * S₀ * V₀ᵀ ∧ IsStep F t₀ t₁ U₀ S₀ V₀ (1 - U₀ * U₀ᵀ) (1 - V₀ * V₀ᵀ) K Lf Sb ∧
        Y₁ = augmented U₀ (1 - U₀ * U₀ᵀ) V₀ (1 - V₀ * V₀ᵀ) (Sb t₁) (K t₁) (Lf t₁)
```

`MatrixParallelBUG.stepRel` in [`LeanDLRA/Integrators/Matrix/ParallelBUGStep.lean`, lines 189–191](../LeanDLRA/Integrators/Matrix/ParallelBUGStep.lean#L189-L191):

```lean
def stepRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (r : ℕ) : StepRel (Matrix m n ℝ) :=
  fun t₀ t₁ Y₀ Y₁ =>
    ∃ Yh : Matrix m n ℝ, augmentedRel F r t₀ t₁ Y₀ Yh ∧ Y₁.rank ≤ r ∧ ‖Y₁ - Yh‖ ≤ distLR r Yh
```

`MatrixParallelBUG.IsStep` is the step in terms of the factors: the three differential equations
(`kSol`, `lSol`, `sSol`) with their start values, and the conditions on the new directions `U₁`,
`V₁` (orthogonal to the old bases, `perpU`, `perpV`; their ranges contain the new parts of the
K-step and the L-step, `capU`, `capV`). `MatrixParallelBUG.augmentedRel F r` is the step without
truncation as a relation between matrices, and `MatrixParallelBUG.stepRel F r` is the step of
the integrator with fixed rank: `Y₁` has rank at most `r` and is as close to the result `Yh` of
the step without truncation as a matrix of rank at most `r` can be (`distLR r Yh` is the
distance of `Yh` to the set of matrices of rank at most `r`). The docstring of the definition
notes that such a `Y₁` is computed by a truncated singular value decomposition of `Yh`; the
truncation of section 2.2 has rank at most `r` and attains the distance.

`MatrixParallelBUG.isTubeLocal_stepRel` in [`LeanDLRA/Integrators/Matrix/ParallelBUGRun.lean`, lines 289–291](../LeanDLRA/Integrators/Matrix/ParallelBUGRun.lean#L289-L291):

```lean
theorem isTubeLocal_stepRel (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n) :
    StepMethod.IsTubeLocal (fun G : ℝ → Matrix m n ℝ → Matrix m n ℝ => stepRel G r)
      (fun Y => Y.rank ≤ r) 2
```

`MatrixParallelBUG.exists_run_norm_sub_le` in [`LeanDLRA/Integrators/Matrix/ParallelBUGRun.lean`, lines 323–334](../LeanDLRA/Integrators/Matrix/ParallelBUGRun.lean#L323-L334):

```lean
theorem exists_run_norm_sub_le
    (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hε : FactoredNormalBoundOn F r (tubeSet A t₀ (t₀ + N * h) ρ) ε) (hε₀ : 0 ≤ ε)
    (hh : 0 ≤ h) (hNT : N * h ≤ T)
    (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n)
    {Y₀ : Matrix m n ℝ} (hY₀ : Y₀.rank ≤ r) (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : Real.exp (L * T) * δ + T * Real.exp (L * T) * (24 * L * B * h + 3 * ε)
      + 2 * B * h < ρ) :
    ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧ IsRun (stepRel F r) (uniformGrid t₀ h) N Y ∧
      ∀ n ≤ N, (Y n).rank ≤ r ∧ ‖Y n - A (t₀ + n * h)‖ ≤
        Real.exp (L * T) * δ + T * Real.exp (L * T) * (24 * L * B * h + 3 * ε)
```

The hypotheses are those of the BUG theorem of section 5.2, without the bound `H` on the step
size. Conclusion: there is a run of `N` steps of size `h` from `Y₀`, every value has rank at
most `r`, and

`‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} δ + T e^{L T} (24 L B h + 3 ε)` for all `n ≤ N`.

The constants depend on `L`, `B` and `T` only, and not on singular values. The smallness
condition `hsmall` asks that this bound plus `2 * B * h` is smaller than `ρ`; the margin
constant is 2 and not 4 because the three substeps all start at `Y₀` (docstring of
`MatrixParallelBUG.IsStep.norm_sub_lt_of_near`). No truncation tolerance
appears in the bound: the best approximation of rank at most `r` costs at most a constant times
the error of the step without truncation (the module docstring derives `24 = 10 + 2 * 7` and
`3 = 1 + 2 * 1`). The theorem is an instance of the run theorem of section 4.3, like the
theorems of sections 5.2 and 6.1.
`MatrixParallelBUG.IsRun.norm_sub_le` gives the bound for every run.

**Truncation tolerance, variable rank.**

`MatrixParallelBUG.global_error_paper` in [`LeanDLRA/Integrators/Matrix/ParallelBUG.lean`, lines 505–525](../LeanDLRA/Integrators/Matrix/ParallelBUG.lean#L505-L525):

```lean
theorem global_error_paper {rk sU sV : ℕ → ℕ} {F : ℝ → Matrix m n ℝ → Matrix m n ℝ}
    {L B ε Lt : ℝ} (hF : IsLipschitzField F L) (hL : 0 ≤ L) (hB : IsBoundedField F B)
    (hε0 : 0 ≤ ε) (hLt : 0 ≤ Lt) (hFt : ∀ t s x, ‖F t x - F s x‖ ≤ Lt * |t - s|)
    {t₀ h : ℝ} (hh : 0 < h) {N : ℕ} {A : ℝ → Matrix m n ℝ}
    (hA : ODESolution F A t₀ (t₀ + N * h)) {U : (k : ℕ) → Matrix m (Fin (rk k)) ℝ}
    {V : (k : ℕ) → Matrix n (Fin (rk k)) ℝ} {S : (k : ℕ) → Matrix (Fin (rk k)) (Fin (rk k)) ℝ}
    {W : (k : ℕ) → Matrix m (Fin (sU k)) ℝ} {Z : (k : ℕ) → Matrix n (Fin (sV k)) ℝ}
    {K : (k : ℕ) → ℝ → Matrix m (Fin (rk k)) ℝ} {Lf : (k : ℕ) → ℝ → Matrix n (Fin (rk k)) ℝ}
    {Sb : (k : ℕ) → ℝ → Matrix (Fin (rk k)) (Fin (rk k)) ℝ} {Φ : ℕ → ℝ → Matrix m n ℝ}
    (hstep : ∀ k < N, IsStep F (t₀ + k * h) (t₀ + (k + 1) * h) (U k) (S k) (V k) (W k) (Z k)
      (K k) (Lf k) (Sb k))
    (hε : ∀ k < N,
      ‖(1 - U k * (U k)ᵀ) * F (t₀ + k * h) (U k * S k * (V k)ᵀ) * (1 - V k * (V k)ᵀ)‖ ≤ ε)
    (hΦ : ∀ k < N, ODESolution F (Φ k) (t₀ + k * h) (t₀ + (k + 1) * h))
    (hΦ₀ : ∀ k < N, Φ k (t₀ + k * h) = U k * S k * (V k)ᵀ) {ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    (htr : ∀ k < N, ‖U (k + 1) * S (k + 1) * (V (k + 1))ᵀ - augmented (U k) (W k) (V k) (Z k)
      (Sb k (t₀ + (k + 1) * h)) (K k (t₀ + (k + 1) * h)) (Lf k (t₀ + (k + 1) * h))‖ ≤ ϑ)
    {δ T : ℝ} (hδ : ‖U 0 * S 0 * (V 0)ᵀ - A t₀‖ ≤ δ) :
    ∀ k ≤ N, (k : ℝ) * h ≤ T → ‖U k * S k * (V k)ᵀ - A (t₀ + k * h)‖ ≤
      Real.exp (L * T) * δ + (7 * L * B + Lt) * T * Real.exp (L * T) * h
        + T * Real.exp (L * T) * ε + T * Real.exp (L * T) * (ϑ / h)
```

This theorem has the older form: the field is Lipschitz with constant `L` and bounded by `B`
everywhere (`hF`, `hB`), and Lipschitz in time with constant `Lt` (`hFt`); the sequence of steps
is given (`hstep`), with ranks `rk k` that may change from step to step; the normal component is
at most `ε` at the numerical values at the grid times (`hε`); `Φ k` is the exact solution of the
full equation started at the `k`-th numerical value (`hΦ`, `hΦ₀`); every truncation changes the
value by at most `ϑ` (`htr`); and `h > 0`. Conclusion: for `k * h ≤ T`

`‖Y_k - A (t₀ + k * h)‖ ≤ e^{L T} δ + (7 L B + Lt) T e^{L T} h + T e^{L T} ε + T e^{L T} ϑ / h`.

The constants depend on `L`, `Lt`, `B` and `T` only. The theorem does not prove that the steps
exist and does not work on a tube. `MatrixParallelBUG.global_error` in the same file is the
variant without the Lipschitz condition in time: it assumes the bound `ε` on the normal
component at the `k`-th numerical value for all times `t` with
`t₀ + k * h ≤ t < t₀ + (k + 1) * h`, it allows `h = 0`, and its bound is
`e^{L T} (‖Y_0 - A t₀‖ + T (7 L B h + ε) + k ϑ)`.

Source: [CerutiKuschLubich2024, §3 and Thm. 4.1]; the docstring of
`MatrixParallelBUG.global_error_paper` cites the same paper as arXiv 2304.05660, Theorem 4.1.

**Truncation tolerance, runs on a tube.**

`MatrixParallelBUG.adaptiveStepRel` in [`LeanDLRA/Integrators/Matrix/ParallelBUGTolRun.lean`, lines 115–117](../LeanDLRA/Integrators/Matrix/ParallelBUGTolRun.lean#L115-L117):

```lean
def adaptiveStepRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (R : Set ℕ) (ϑ : ℝ) :
    StepRel (Matrix m n ℝ) :=
  fun t₀ t₁ Y₀ Y₁ => ∃ r ∈ R, ∃ Yh : Matrix m n ℝ, augmentedRel F r t₀ t₁ Y₀ Yh ∧ ‖Y₁ - Yh‖ ≤ ϑ
```

`MatrixParallelBUG.isTubeLocal_adaptiveStepRel_Ici` in [`LeanDLRA/Integrators/Matrix/ParallelBUGTolRun.lean`, lines 264–268](../LeanDLRA/Integrators/Matrix/ParallelBUGTolRun.lean#L264-L268):

```lean
theorem isTubeLocal_adaptiveStepRel_Ici (hϑ : 0 ≤ ϑ) (hrm : r₀ ≤ Fintype.card m)
    (hrn : r₀ ≤ Fintype.card n) :
    StepMethod.IsTubeLocal
      (fun G : ℝ → Matrix m n ℝ → Matrix m n ℝ => adaptiveStepRel G (Set.Ici r₀) ϑ)
      (fun _ => True) 2
```

`MatrixParallelBUG.adaptive_exists_run_norm_sub_le` in [`LeanDLRA/Integrators/Matrix/ParallelBUGTolRun.lean`, lines 428–440](../LeanDLRA/Integrators/Matrix/ParallelBUGTolRun.lean#L428-L440):

```lean
theorem adaptive_exists_run_norm_sub_le
    (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hε : ∀ r ∈ Set.Ici r₀, FactoredNormalBoundOn F r (tubeSet A t₀ (t₀ + N * h) ρ) ε)
    (hε₀ : 0 ≤ ε) (hϑ : 0 ≤ ϑ) (hh : 0 ≤ h) (hNT : N * h ≤ T)
    (hrm : r₀ ≤ Fintype.card m) (hrn : r₀ ≤ Fintype.card n)
    {Y₀ : Matrix m n ℝ} (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : Real.exp (L * T) * (δ + N * ϑ) + T * Real.exp (L * T) * (7 * L * B * h + ε) +
      2 * B * h < ρ) :
    ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧
      IsRun (adaptiveStepRel F (Set.Ici r₀) ϑ) (uniformGrid t₀ h) N Y ∧
      ∀ n ≤ N, ‖Y n - A (t₀ + n * h)‖ ≤
        Real.exp (L * T) * (δ + n * ϑ) + T * Real.exp (L * T) * (7 * L * B * h + ε)
```

The step with truncation by a tolerance `ϑ`: the three substeps are solved from the same start
value, the result `Yh` has rank at most `2 r`, and `Y₁` is any matrix with `‖Y₁ - Yh‖ ≤ ϑ`; the
truncated singular value decomposition is one such matrix
(`MatrixParallelBUG.augmentedRel.adaptiveStepRel_truncation`). The set `R` collects the numbers
of columns of the start factorization. For `R = Set.Ici r₀` with `r₀` at most both matrix sizes
the method is tube-local with every matrix admissible and margin constant 2. The run theorem
has the hypotheses of the theorem above on the tube (a `DLRAProblem`, joint continuity, the
normal bound `ε` at every number of columns `r ≥ r₀`), no hypothesis on the field outside the
tube and no singular value. Conclusion: a run exists, and for `n ≤ N`

`‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} (δ + n ϑ) + T e^{L T} (7 L B h + ε)`,

if the same bound with `N` in place of `n`, plus `2 * B * h`, is smaller than `ρ`. For every run
(not only for the one that exists) `MatrixParallelBUG.IsRun.norm_sub_le_of_adaptiveStepRel`
gives the bound with the term `T e^{L T} ϑ / h` in place of `e^{L T} n ϑ`; it is the bound
`C₀ δ + C₁ h + C₂ ε + C₃ ϑ / h` of the theorem of the paper for a field that is controlled on a
tube only. The statement of existence is weak (the matrix `Yh` itself is a truncation within
every tolerance), the bound for every run is not. The theorem is an instance of the form of the
run theorem with a tolerance for every step (section 4.3). Local error of one step:
`(t₁ - t₀) (7 L B (t₁ - t₀) + ε) + ϑ`
(`MatrixParallelBUG.adaptiveStepRel.hasLocalError_of_tube`). The file ends with two `example`s,
the field `Y / max ‖Y‖ 1` (no normal component) and a linear field.

Source: [CerutiKuschLubich2024, §3 and Thm. 4.1].

### 6.3 The rank-adaptive BUG integrator

`MatrixBUG.IsRankAdaptiveStep` in [`LeanDLRA/Integrators/Matrix/BUG.lean`, lines 667–694](../LeanDLRA/Integrators/Matrix/BUG.lean#L667-L694):

```lean
structure IsRankAdaptiveStep (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (ϑ : ℝ) (t₀ t₁ : ℝ)
    (U₀ : Matrix m (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ : Matrix n (Fin r) ℝ)
    (Ua : Matrix m k ℝ) (Va : Matrix n k' ℝ) (K : ℝ → Matrix m (Fin r) ℝ)
    (Lf : ℝ → Matrix n (Fin r) ℝ) (Sa : ℝ → Matrix k k' ℝ) (Y₁ : Matrix m n ℝ) : Prop where
  orthU₀ : U₀ᵀ * U₀ = 1
  orthV₀ : V₀ᵀ * V₀ = 1
  /-- K-step `K' = F(t, K V₀ᵀ) V₀`. -/
  kSol : ODESolution (kField V₀ F) K t₀ t₁
  kStart : K t₀ = U₀ * S₀
  /-- L-step `L' = F(t, U₀ Lᵀ)ᵀ U₀`. -/
  lSol : ODESolution (lField U₀ F) Lf t₀ t₁
  lStart : Lf t₀ = V₀ * S₀ᵀ
  orthUa : Uaᵀ * Ua = 1
  /-- `Û` captures `K(t₁)`. -/
  kCap : Ua * Uaᵀ * K t₁ = K t₁
  /-- `Û` captures `U₀` (augmentation). -/
  augU : Ua * Uaᵀ * U₀ = U₀
  orthVa : Vaᵀ * Va = 1
  /-- `V̂` captures `L(t₁)`. -/
  lCap : Va * Vaᵀ * Lf t₁ = Lf t₁
  /-- `V̂` captures `V₀` (augmentation). -/
  augV : Va * Vaᵀ * V₀ = V₀
  /-- Galerkin S-step `Ŝ' = Ûᵀ F(t, Û Ŝ V̂ᵀ) V̂` in the augmented bases. -/
  sSol : ODESolution (sField Ua Va F) Sa t₀ t₁
  /-- `Ŝ(t₀) = M̂ S₀ N̂ᵀ` with `M̂ = Ûᵀ U₀`, `N̂ = V̂ᵀ V₀`. -/
  sStart : Sa t₀ = Uaᵀ * U₀ * S₀ * (V₀ᵀ * Va)
  /-- Truncation to the tolerance `ϑ`. -/
  trunc : ‖Y₁ - Ua * Sa t₁ * Vaᵀ‖ ≤ ϑ
```

`MatrixBUG.rankAdaptive_global_error_le` in [`LeanDLRA/Integrators/Matrix/BUG.lean`, lines 845–862](../LeanDLRA/Integrators/Matrix/BUG.lean#L845-L862):

```lean
theorem rankAdaptive_global_error_le (hF : IsLipschitzField F L) (hL : 0 ≤ L)
    (hB : IsBoundedField F B) (hε₀ : 0 ≤ ε) {t₀ h H : ℝ} (hh : 0 ≤ h) (hhH : h ≤ H) {N : ℕ}
    {A : ℝ → Matrix m n ℝ} (hA : ODESolution F A t₀ (t₀ + N * h)) {r ka kb : ℕ → ℕ}
    {U : (j : ℕ) → Matrix m (Fin (r j)) ℝ} {Sm : (j : ℕ) → Matrix (Fin (r j)) (Fin (r j)) ℝ}
    {V : (j : ℕ) → Matrix n (Fin (r j)) ℝ} {Ua : (j : ℕ) → Matrix m (Fin (ka j)) ℝ}
    {Va : (j : ℕ) → Matrix n (Fin (kb j)) ℝ} {K : (j : ℕ) → ℝ → Matrix m (Fin (r j)) ℝ}
    {Lf : (j : ℕ) → ℝ → Matrix n (Fin (r j)) ℝ}
    {Sa : (j : ℕ) → ℝ → Matrix (Fin (ka j)) (Fin (kb j)) ℝ} {Φ : ℕ → ℝ → Matrix m n ℝ}
    (hε : ∀ j < N, FactoredNormalBound F (r j) ε)
    (hstep : ∀ j < N, IsRankAdaptiveStep F ϑ (t₀ + j * h) (t₀ + (j + 1) * h) (U j) (Sm j) (V j)
      (Ua j) (Va j) (K j) (Lf j) (Sa j) (U (j + 1) * Sm (j + 1) * (V (j + 1))ᵀ))
    (hΦ : ∀ j < N, ODESolution F (Φ j) (t₀ + j * h) (t₀ + (j + 1) * h))
    (hΦ₀ : ∀ j < N, Φ j (t₀ + j * h) = U j * Sm j * (V j)ᵀ) {δ T : ℝ}
    (hδ : ‖U 0 * Sm 0 * (V 0)ᵀ - A t₀‖ ≤ δ) :
    ∀ j ≤ N, (j : ℝ) * h ≤ T →
      ‖U j * Sm j * (V j)ᵀ - A (t₀ + j * h)‖ ≤ Real.exp (L * T) * δ
        + T * Real.exp (L * T) * bugC₁ L H * ε + T * Real.exp (L * T) * bugC₂ L B H * h
        + Real.exp (L * T) * j * ϑ
```

A rank-adaptive step performs the K-step and the L-step as in section 5, forms augmented bases
`Ua`, `Va` that contain both the old bases and the results of the two steps (`augU`, `kCap`,
`augV`, `lCap`), performs the S-step in the augmented bases, and truncates the result with
tolerance `ϑ` (`trunc`). The rank `r j` may change from step to step. The theorem has the older
form (global assumptions `hF`, `hB`; given steps `hstep`; exact solutions `Φ j` started at the
numerical values; the global bound `MatrixBUG.FactoredNormalBound F (r j) ε` on the normal
component at every rank that occurs). Conclusion: for `j * h ≤ T`

`‖Y_j - A (t₀ + j * h)‖ ≤ e^{L T} δ + T e^{L T} (c₁ ε + c₂ h) + e^{L T} j ϑ`

with the constants `c₁`, `c₂` of section 5.2. The constants depend on `L`, `B`, `H`, `T` only;
the truncation enters with the number `j` of steps taken.

Source: Ceruti, Kusch and Lubich, arXiv 2104.05247, Theorem 2, as cited in the docstring
(the integrator: §2.1 there).

`AugmentationRank.exists_error_ge_of_isRankAdaptiveStep` in [`LeanDLRA/Research/AugmentationRank.lean`, lines 598–614](../LeanDLRA/Research/AugmentationRank.lean#L598-L614):

```lean
theorem exists_error_ge_of_isRankAdaptiveStep.{u} :
    ∃ (F : Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ)
      (U₀ : Matrix (Fin 3) (Fin 1) ℝ) (V₀ : Matrix (Fin 2) (Fin 1) ℝ)
      (A : ℝ → Matrix (Fin 3) (Fin 2) ℝ),
      FactoredNormalBoundOn (fun _ => F) 1 Set.univ 0 ∧
      U₀ᵀ * U₀ = 1 ∧ V₀ᵀ * V₀ = 1 ∧ A 0 = U₀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * V₀ᵀ ∧
      (∀ h : ℝ, ODESolution (fun _ => F) A 0 h) ∧
      (∀ h : ℝ, ∃ (Ua : Matrix (Fin 3) (Fin 2) ℝ) (Va : Matrix (Fin 2) (Fin 2) ℝ)
        (K : ℝ → Matrix (Fin 3) (Fin 1) ℝ) (Lf : ℝ → Matrix (Fin 2) (Fin 1) ℝ)
        (Sa : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Y₁ : Matrix (Fin 3) (Fin 2) ℝ),
        IsRankAdaptiveStep (fun _ => F) 0 0 h U₀ 1 V₀ Ua Va K Lf Sa Y₁) ∧
      ∀ (h ϑ : ℝ), 0 < h → ∀ (k' : Type u) [Fintype k'] [DecidableEq k']
        (Ua : Matrix (Fin 3) (Fin 2) ℝ) (Va : Matrix (Fin 2) k' ℝ)
        (K : ℝ → Matrix (Fin 3) (Fin 1) ℝ) (Lf : ℝ → Matrix (Fin 2) (Fin 1) ℝ)
        (Sa : ℝ → Matrix (Fin 2) k' ℝ) (Y₁ : Matrix (Fin 3) (Fin 2) ℝ),
        IsRankAdaptiveStep (fun _ => F) ϑ 0 h U₀ 1 V₀ Ua Va K Lf Sa Y₁ →
        h ^ 2 / 2 - ϑ ≤ ‖Y₁ - A h‖
```

A lower bound for one step. There are a field `F` on `3 × 2` matrices that does not depend on time
and whose normal component vanishes at every point `U S Vᵀ` with one column in `U` and `V`
(`FactoredNormalBoundOn` with `ε = 0` on the whole space), a start `U₀ V₀ᵀ` of rank one with
orthonormal factors, and a solution `A` of the differential equation from this start, such that
every rank-adaptive step of size `h > 0` from the start whose augmented left basis `Ua` has two
columns has error at least `h² / 2 - ϑ`, where `ϑ` is the truncation tolerance of the step; and
such a step with tolerance zero exists for every `h`. The field of the example is a polynomial of
degree two and is not globally Lipschitz (module docstring of the file). The same file has an
upper bound for a Galerkin step whose space contains a point close to the exact solution
(`AugmentationRank.galerkin_error_of_predictor`) and an upper bound for fields of the form `𝒜(t) Y
+ Y ℬ(t)` (`AugmentationRank.error_le_of_sylvester`; section 6.10 removes the hypotheses on the
auxiliary flows); they are not quoted here. The theorem cites no theorem of a paper.

`MatrixBUG.truncStepRel` in [`LeanDLRA/Integrators/Matrix/AdaptiveBUGStep.lean`, lines 366–369](../LeanDLRA/Integrators/Matrix/AdaptiveBUGStep.lean#L366-L369):

```lean
def truncStepRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (r : ℕ) (κ : ℝ) :
    StepRel (Matrix m n ℝ) :=
  fun t₀ t₁ Y₀ Y₁ => ∃ Yh : Matrix m n ℝ, augmentedRel F r t₀ t₁ Y₀ Yh ∧ Y₁.rank ≤ r ∧
    ‖Y₁ - Yh‖ ≤ κ * distLR r Yh
```

`MatrixBUG.trunc_exists_run_norm_sub_le` in [`LeanDLRA/Integrators/Matrix/TruncBUGRun.lean`, lines 239–251](../LeanDLRA/Integrators/Matrix/TruncBUGRun.lean#L239-L251):

```lean
theorem trunc_exists_run_norm_sub_le
    (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hε : FactoredNormalBoundOn F r (tubeSet A t₀ (t₀ + N * h) ρ) ε) (hε₀ : 0 ≤ ε)
    (hκ : 1 ≤ κ) (hh : 0 ≤ h) (hhH : h ≤ H) (hNT : N * h ≤ T)
    (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n)
    {Y₀ : Matrix m n ℝ} (hY₀ : Y₀.rank ≤ r) (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : Real.exp (L * T) * δ + T * Real.exp (L * T) *
      (κ * (10 * L * B * h + ε) + (1 + κ) * (bugC₁ L H * ε + bugC₂ L B H * h)) + 4 * B * h < ρ) :
    ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧ IsRun (truncStepRel F r κ) (uniformGrid t₀ h) N Y ∧
      ∀ n ≤ N, (Y n).rank ≤ r ∧ ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (L * T) * δ +
        T * Real.exp (L * T) *
          (κ * (10 * L * B * h + ε) + (1 + κ) * (bugC₁ L H * ε + bugC₂ L B H * h))
```

The integrator with augmented bases and truncation to a fixed rank, as a step relation.
`MatrixBUG.augmentedRel F r` is one step of the rank-adaptive integrator from a factorization of
the start value with `r` columns, before any truncation; its result `Yh` has rank at most
`2 r`. `MatrixBUG.truncStepRel F r κ` adds a truncation to rank `r`: the result has rank at most
`r`, and its distance from `Yh` is at most `κ` times `distLR r Yh`, the distance of `Yh` from
the matrices of rank at most `r`. For `κ = 1` the result is a best approximation. The
hypotheses of the theorem on `F`, `A`, the rank, the step size and the start value are those of
section 5.2, with `hκ : 1 ≤ κ` added. If the bound below plus `4 * B * h` is smaller than `ρ`
(`hsmall`), a run of `N` steps of size `h` exists, all its values have rank at most `r`, and for
`n ≤ N`

`‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} δ + T e^{L T} (κ (10 L B h + ε) + (1 + κ) (c₁ ε + c₂ h))`,

with `c₁ = bugC₁ L H` and `c₂ = bugC₂ L B H`. No truncation tolerance and no singular value
appears. The theorem is an instance of the run theorem of section 4.3. The step with truncation
by a tolerance is `MatrixBUG.adaptiveStepRel` in the same file as `MatrixBUG.truncStepRel`,
with its local error (`MatrixBUG.adaptiveStepRel.hasLocalError_of_tube`); its runs are treated
next.

Source: the integrator with augmented bases is that of Ceruti, Kusch and Lubich,
arXiv 2104.05247, as cited in the module docstrings. The docstring of the theorem cites no
theorem of a paper.

**Truncation tolerance, runs on a tube.**

`MatrixBUG.isTubeLocal_adaptiveStepRel_Ici` in [`LeanDLRA/Integrators/Matrix/AdaptiveBUGRun.lean`, lines 126–130](../LeanDLRA/Integrators/Matrix/AdaptiveBUGRun.lean#L126-L130):

```lean
theorem isTubeLocal_adaptiveStepRel_Ici (hϑ : 0 ≤ ϑ) (hrm : r₀ ≤ Fintype.card m)
    (hrn : r₀ ≤ Fintype.card n) :
    StepMethod.IsTubeLocal
      (fun G : ℝ → Matrix m n ℝ → Matrix m n ℝ => adaptiveStepRel G (Set.Ici r₀) ϑ)
      (fun _ => True) 4
```

`MatrixBUG.adaptive_exists_run_norm_sub_le` in [`LeanDLRA/Integrators/Matrix/AdaptiveBUGRun.lean`, lines 236–247](../LeanDLRA/Integrators/Matrix/AdaptiveBUGRun.lean#L236-L247):

```lean
theorem adaptive_exists_run_norm_sub_le
    (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hε : ∀ r ∈ Set.Ici r₀, FactoredNormalBoundOn F r (tubeSet A t₀ (t₀ + N * h) ρ) ε)
    (hε₀ : 0 ≤ ε) (hϑ : 0 ≤ ϑ) (hh : 0 ≤ h) (hhH : h ≤ H) (hNT : N * h ≤ T)
    (hrm : r₀ ≤ Fintype.card m) (hrn : r₀ ≤ Fintype.card n)
    {Y₀ : Matrix m n ℝ} (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : bugGlobalBound L B H T δ ε h + Real.exp (L * T) * (N * ϑ) + 4 * B * h < ρ) :
    ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧
      IsRun (adaptiveStepRel F (Set.Ici r₀) ϑ) (uniformGrid t₀ h) N Y ∧
      ∀ n ≤ N, ‖Y n - A (t₀ + n * h)‖ ≤
        bugGlobalBound L B H T δ ε h + Real.exp (L * T) * (n * ϑ)
```

For `R = Set.Ici r₀` the step relation `MatrixBUG.adaptiveStepRel F R ϑ` is a tube-local
method with every matrix admissible (a start value is factored with any number `r ≥ r₀` of
columns) and margin constant 4. The run theorem has the hypotheses of section 5.2 on the tube,
with the normal bound `ε` at every `r ≥ r₀` (`hε`) and a truncation tolerance `ϑ ≥ 0`. Conclusion:
a run of `N` steps of size `h ≤ H` exists, and for `n ≤ N`

`‖Y n - A (t₀ + n * h)‖ ≤ bugGlobalBound L B H T δ ε h + e^{L T} (n ϑ)`,

where `bugGlobalBound L B H T δ ε h` is the bound of section 5.2; the condition `hsmall` asks
that the bound with `N` in place of `n`, plus `4 * B * h`, is smaller than `ρ`. The tolerance
enters once for every step taken, as in the older theorem above, but the fields are controlled
on the tube only, and no exact solution through the numerical values is supplied.
`MatrixBUG.IsRun.norm_sub_le_of_adaptiveStepRel` gives the bound for every run with the term
`T e^{L T} ϑ / h`. The existence statement is weak, because the matrix before truncation is a
truncation within every tolerance; the bound for every run applies to the truncated singular
value decomposition that an implementation computes. The theorem is an instance of the form of
the run theorem with a tolerance for every step (section 4.3).

Source: Ceruti, Kusch and Lubich, arXiv 2104.05247, as cited in
the module docstring; the docstring of the theorem cites no theorem of a paper.

**A-posteriori bounds, tolerance schedules and rank selection.**

`rankAdaptiveBUG_aposteriori_global_error` in [`LeanDLRA/Integrators/RankAdaptiveBUGAposteriori.lean`, lines 306–314](../LeanDLRA/Integrators/RankAdaptiveBUGAposteriori.lean#L306-L314):

```lean
theorem rankAdaptiveBUG_aposteriori_global_error (hF : IsLipschitzField F L) (hL : 0 ≤ L)
    {t₀ h : ℝ} (hh : 0 ≤ h) {N : ℕ} {A : ℝ → E} (hA : ODESolution F A t₀ (t₀ + N * h))
    {P Q Pa Qa : ℕ → E →L[ℝ] E} {Y : ℕ → E} {YK YL YS : ℕ → ℝ → E} {ϑ η : ℕ → ℝ}
    (hstep : ∀ n < N, IsRankAdaptiveBUGStep F ε (ϑ n) (P n) (Q n) (Pa n) (Qa n) (t₀ + n * h)
      (t₀ + (n + 1) * h) (Y n) (YK n) (YL n) (YS n) (Y (n + 1)))
    (hη : ∀ n < N, ∀ t ∈ Icc (t₀ + n * h) (t₀ + (n + 1) * h),
      ‖F t (YS n t) - Pa n (Qa n (F t (YS n t)))‖ ≤ η n) :
    ∀ n ≤ N, ‖Y n - A (t₀ + n * h)‖ ≤
      Real.exp (L * (n * h)) * (‖Y 0 - A t₀‖ + ∑ k ∈ range n, (ϑ k + h * η k))
```

`rankAdaptiveBUG_global_error_of_tol` in [`LeanDLRA/Integrators/RankAdaptiveBUGAposteriori.lean`, lines 394–405](../LeanDLRA/Integrators/RankAdaptiveBUGAposteriori.lean#L394-L405):

```lean
theorem rankAdaptiveBUG_global_error_of_tol (hF : IsLipschitzField F L) (hL : 0 ≤ L)
    (hB : IsBoundedField F B) (hε : 0 ≤ ε) {t₀ h H : ℝ} (hh : 0 ≤ h) (hhH : h ≤ H) {N : ℕ}
    {A : ℝ → E} (hA : ODESolution F A t₀ (t₀ + N * h)) {P Q Pa Qa : ℕ → E →L[ℝ] E}
    {Y : ℕ → E} {YK YL YS Φ : ℕ → ℝ → E} {ϑ : ℕ → ℝ}
    (hstep : ∀ n < N, IsRankAdaptiveBUGStep F ε (ϑ n) (P n) (Q n) (Pa n) (Qa n) (t₀ + n * h)
      (t₀ + (n + 1) * h) (Y n) (YK n) (YL n) (YS n) (Y (n + 1)))
    (hΦ : ∀ n < N, ODESolution F (Φ n) (t₀ + n * h) (t₀ + (n + 1) * h))
    (hΦ₀ : ∀ n < N, Φ n (t₀ + n * h) = Y n) {τ : ℝ} (hτ : 0 ≤ τ)
    (hϑ : ∀ n < N, ϑ n ≤ τ * h ^ 2) {δ T : ℝ} (hδ : ‖Y 0 - A t₀‖ ≤ δ) :
    ∀ n ≤ N, (n : ℝ) * h ≤ T →
      ‖Y n - A (t₀ + n * h)‖ ≤
        Real.exp (L * T) * (δ + T * (bugC₁ L H * ε + (bugC₂ L B H + τ) * h))
```

`singularValues_pred_epsRank_gt` in [`LeanDLRA/Integrators/RankSelection.lean`, lines 49–52](../LeanDLRA/Integrators/RankSelection.lean#L49-L52):

```lean
theorem singularValues_pred_epsRank_gt [DecidableEq n] (A : Matrix m n ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hpos : 0 < epsRank θ A) :
    θ / √((Fintype.card n - epsRank θ A + 1 : ℕ) : ℝ) <
      (toEuclideanLin A).singularValues (epsRank θ A - 1)
```

The two files [`Integrators/RankAdaptiveBUGAposteriori.lean`](../LeanDLRA/Integrators/RankAdaptiveBUGAposteriori.lean) and
[`Integrators/RankSelection.lean`](../LeanDLRA/Integrators/RankSelection.lean) extend the global bound of this section on the
projector level (`IsRankAdaptiveBUGStep`, `L`-Lipschitz field, given steps). The first theorem
replaces the bound `ε` of the normal component by a computable residual of the Galerkin step:
if `η n` bounds `‖F(t, YS n t) - Pa n (Qa n (F(t, YS n t)))‖` on step `n`, with tolerance `ϑ n`,
then `‖Y n - A (t₀ + n h)‖ ≤ e^{L n h} (‖Y 0 - A t₀‖ + ∑_{k<n} (ϑ k + h η k))`. The second is
the bound for a tolerance that changes from step to step: if `ϑ n ≤ τ h²`, the error is at most
`e^{L T} (δ + T (c₁ ε + (c₂ + τ) h))` with the constants `c₁ = bugC₁ L H`, `c₂ = bugC₂ L B H` of
section 5.2, so a tolerance of order `h²` does not change the order. The older form of the
theorem is used (exact solutions `Φ n` through the numerical values). The first file also states
that a larger Galerkin space loses at most the stability factor (`galerkin_quasiMonotone_of_le`)
and that for a linear field a Galerkin space that contains the Krylov vectors `𝒜ʲ y₀`,
`j ≤ k`, of the start value gives an error of order `(h ‖𝒜‖)^{k+1}` (`galerkin_krylov_error`).
The third theorem concerns the rank decision: if the tolerance rule `epsRank θ A` keeps
`r₁ > 0` singular values, the smallest retained one is larger than `θ / √(n - r₁ + 1)`, `n` the
number of columns. The same file shows that the truncated singular value decomposition is not
continuous at equal singular values (`not_continuousAt_truncation_tie`) and how much one added
basis vector can gain (`norm_sq_sub_specNorm_sq_le_norm_sq_enrich`).

Source: the integrator is that of Ceruti, Kusch and Lubich, arXiv 2104.05247, whose Theorem 2 is
`rankAdaptiveBUG_global_error`; the statements of the two files cite no theorem of a paper.

The rank of a tolerance truncation in time stepping: a tolerance `ϑ` that does not decrease with
the step size freezes the rank, and the term `n ϑ` of the bound of the rank-adaptive integrator
is attained with the constant one; see [section 3.9](#39-optimality-of-low-rank-time-integration).

### 6.4 The BUG integrator with explicit Euler substeps

`MatrixEulerBUG.IsStep` in [`LeanDLRA/Integrators/Matrix/EulerBUGStep.lean`, lines 150–170](../LeanDLRA/Integrators/Matrix/EulerBUGStep.lean#L150-L170):

```lean
structure IsStep (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (t₀ t₁ : ℝ) (U₀ : Matrix m k ℝ)
    (S₀ : Matrix k k ℝ) (V₀ : Matrix n k ℝ) (Ua : Matrix m s ℝ) (Sa : Matrix s s' ℝ)
    (Va : Matrix n s' ℝ) : Prop where
  /-- The old column basis is orthonormal. -/
  orthU₀ : U₀ᵀ * U₀ = 1
  /-- The old row basis is orthonormal. -/
  orthV₀ : V₀ᵀ * V₀ = 1
  /-- The new column basis is orthonormal. -/
  orthUa : Uaᵀ * Ua = 1
  /-- The new row basis is orthonormal. -/
  orthVa : Vaᵀ * Va = 1
  /-- The range of the new column basis contains the old column basis. -/
  capU : Ua * Uaᵀ * U₀ = U₀
  /-- K-step: the range of the new column basis contains the columns of `F₀ V₀`. -/
  capK : Ua * Uaᵀ * (F t₀ (U₀ * S₀ * V₀ᵀ) * V₀) = F t₀ (U₀ * S₀ * V₀ᵀ) * V₀
  /-- The range of the new row basis contains the old row basis. -/
  capV : Va * Vaᵀ * V₀ = V₀
  /-- L-step: the range of the new row basis contains the columns of `F₀ᵀ U₀`. -/
  capL : Va * Vaᵀ * ((F t₀ (U₀ * S₀ * V₀ᵀ))ᵀ * U₀) = (F t₀ (U₀ * S₀ * V₀ᵀ))ᵀ * U₀
  /-- S-step: the Galerkin projection of the explicit Euler step onto the new bases. -/
  sStep : Sa = Uaᵀ * (U₀ * S₀ * V₀ᵀ + (t₁ - t₀) • F t₀ (U₀ * S₀ * V₀ᵀ)) * Va
```

`MatrixEulerBUG.augmentedRel` in [`LeanDLRA/Integrators/Matrix/EulerBUGStep.lean`, lines 289–295](../LeanDLRA/Integrators/Matrix/EulerBUGStep.lean#L289-L295):

```lean
def augmentedRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (r : ℕ) : StepRel (Matrix m n ℝ) :=
  fun t₀ t₁ Y₀ Y₁ =>
    ∃ (U₀ : Matrix m (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ : Matrix n (Fin r) ℝ)
      (s s' : ℕ) (Ua : Matrix m (Fin s) ℝ) (Sa : Matrix (Fin s) (Fin s') ℝ)
      (Va : Matrix n (Fin s') ℝ),
      Y₀ = U₀ * S₀ * V₀ᵀ ∧ s ≤ 2 * r ∧ s' ≤ 2 * r ∧ IsStep F t₀ t₁ U₀ S₀ V₀ Ua Sa Va ∧
        Y₁ = Ua * Sa * Vaᵀ
```

`MatrixEulerBUG.stepRel` in [`LeanDLRA/Integrators/Matrix/EulerBUGStep.lean`, lines 304–306](../LeanDLRA/Integrators/Matrix/EulerBUGStep.lean#L304-L306):

```lean
def stepRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (r : ℕ) : StepRel (Matrix m n ℝ) :=
  fun t₀ t₁ Y₀ Y₁ => ∃ Yh : Matrix m n ℝ, augmentedRel F r t₀ t₁ Y₀ Yh ∧ Y₁.rank ≤ r ∧
    ‖Y₁ - Yh‖ ≤ distLR r Yh
```

A step of this integrator evaluates the field once, at the start value: `F₀ = F(t₀, Y₀)` with
`Y₀ = U₀ S₀ V₀ᵀ`. `MatrixEulerBUG.IsStep` is the step in terms of the factors. The new bases
`Ua`, `Va` have orthonormal columns, the range of `Ua` contains the columns of `U₀` and of
`F₀ V₀` (`capU`, `capK`), the range of `Va` contains the columns of `V₀` and of `F₀ᵀ U₀`
(`capV`, `capL`), and the new core is `Sa = Uaᵀ (Y₀ + (t₁ - t₀) F₀) Va` (`sStep`): the explicit
Euler step of the full problem, projected onto the new bases. `MatrixEulerBUG.augmentedRel F r`
is the step relation without truncation: a factor step from some factorization of `Y₀` with `r`
columns whose new bases have at most `2 r` columns. `MatrixEulerBUG.stepRel F r` is the
integrator with fixed rank `r`: the result `Y₁` has rank at most `r`, and its distance from a
result `Yh` of the step without truncation is at most `distLR r Yh`, the distance of `Yh` from
the matrices of rank at most `r`.

`MatrixEulerBUG.exists_run_norm_sub_le` in [`LeanDLRA/Integrators/Matrix/EulerBUGRun.lean`, lines 343–357](../LeanDLRA/Integrators/Matrix/EulerBUGRun.lean#L343-L357):

```lean
theorem exists_run_norm_sub_le
    (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hε : FactoredNormalBoundOn F r (tubeSet A t₀ (t₀ + N * h) ρ) ε) (hε₀ : 0 ≤ ε)
    (hLt : 0 ≤ Lt)
    (hFt : ∀ s t x, s ≤ t → (s, x) ∈ tubeSet A t₀ (t₀ + N * h) ρ →
      (t, x) ∈ tubeSet A t₀ (t₀ + N * h) ρ → ‖F t x - F s x‖ ≤ Lt * (t - s))
    (hh : 0 ≤ h) (hNT : N * h ≤ T)
    (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n)
    {Y₀ : Matrix m n ℝ} (hY₀ : Y₀.rank ≤ r) (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : Real.exp (L * T) * δ +
      T * Real.exp (L * T) * ((11 * L * B + Lt) * h + 3 * ε) + 2 * B * h < ρ) :
    ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧ IsRun (stepRel F r) (uniformGrid t₀ h) N Y ∧
      ∀ n ≤ N, (Y n).rank ≤ r ∧ ‖Y n - A (t₀ + n * h)‖ ≤
        Real.exp (L * T) * δ + T * Real.exp (L * T) * ((11 * L * B + Lt) * h + 3 * ε)
```

The hypotheses on `F`, `A`, the rank and the start value are those of section 5.2. Two are
added: the field is Lipschitz in time with a constant `Lt ≥ 0` on the tube (`hFt`, `hLt`), that
is, `‖F t x - F s x‖ ≤ Lt * (t - s)` for `s ≤ t` and every `x` that lies in the tube at both
times. For a field that does not depend on time, `Lt = 0`. There is no bound `H` on the step
size. If the bound below plus `2 * B * h` is smaller than `ρ` (`hsmall`), a run of `N` steps of
size `h` exists from every start value of rank at most `r` within `δ` of `A t₀`, all its values
have rank at most `r`, and for `n ≤ N`

`‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} δ + T e^{L T} ((11 L B + Lt) h + 3 ε)`.

The constants depend on `L`, `B`, `Lt` and `T`; no singular value appears, and no truncation
tolerance. The theorem is an instance of the run theorem of section 4.3. A step from `Y₀`
exists for every field if and only if `Y₀` has rank at most `r`
(`MatrixEulerBUG.exists_stepRel_iff`, for `r` at most the number of rows and of columns), and
the bound holds for every run (`MatrixEulerBUG.IsRun.norm_sub_le`). The error analysis of the
step for orthogonal projectors on a general state space, on which the local error rests, is in
[`LeanDLRA/Integrators/EulerBUG.lean`](../LeanDLRA/Integrators/EulerBUG.lean).

Source: the integrator is Algorithm 1 of Nobile and Riffaud, arXiv 2502.07040, §2.1, as cited
in the module docstrings of the two files. The docstring of the theorem cites no theorem of a
paper.

### 6.5 The midpoint BUG integrator: second order

`midpointBUG_global_error_le` in [`LeanDLRA/HighOrder/MidpointBUGGlobal.lean`, lines 385–405](../LeanDLRA/HighOrder/MidpointBUGGlobal.lean#L385-L405):

```lean
theorem midpointBUG_global_error_le {F : ℝ → E → E} {L B M₁ M₂ ε ε₂ ϑ : ℝ}
    (hF : IsLipschitzField F L) (hL : 0 ≤ L) (hB : IsBoundedField F B)
    (hF₂ : ContDiff ℝ 2 (Function.uncurry F))
    (hM₁ : ∀ p, ‖fderiv ℝ (Function.uncurry F) p‖ ≤ M₁)
    (hM₂ : ∀ p, ‖iteratedFDeriv ℝ 2 (Function.uncurry F) p‖ ≤ M₂) (hε : 0 ≤ ε) (hε₂ : 0 ≤ ε₂)
    {t₀ h H : ℝ} (hh : 0 ≤ h) (hhH : h ≤ H) {N : ℕ} {A : ℝ → E}
    (hA : ODESolution F A t₀ (t₀ + N * h)) {P Q Ph Qh R : ℕ → E →L[ℝ] E} {Y : ℕ → E}
    {YK YL YH YS Φ : ℕ → ℝ → E}
    (hstep : ∀ n < N, IsMidpointBUGStep F ε ε₂ ϑ (P n) (Q n) (Ph n) (Qh n) (R n) (t₀ + n * h) h
      (Y n) (YK n) (YL n) (YH n) (YS n) (Y (n + 1)))
    (hΦ : ∀ n < N, ODESolution F (Φ n) (t₀ + n * h) (t₀ + (n + 1) * h))
    (hΦ₀ : ∀ n < N, Φ n (t₀ + n * h) = Y n) {δ T : ℝ} (hδ : ‖Y 0 - A t₀‖ ≤ δ) :
    ∀ n ≤ N, (n : ℝ) * h ≤ T →
      ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (L * T) * δ
        + T * Real.exp (L * T) * midpointBUGConst L M₁ B (M₂ * (1 + B) ^ 2 + M₁ ^ 2 * (1 + B)) H
          * ε₂
        + T * Real.exp (L * T) * midpointBUGConst L M₁ B (M₂ * (1 + B) ^ 2 + M₁ ^ 2 * (1 + B)) H
          * (h * ε)
        + T * Real.exp (L * T) * midpointBUGConst L M₁ B (M₂ * (1 + B) ^ 2 + M₁ ^ 2 * (1 + B)) H
          * h ^ 2
        + Real.exp (L * T) * n * ϑ
```

The midpoint BUG integrator in projector form on a general state space
(`MidpointBUG.IsMidpointBUGStep`,
[`LeanDLRA/HighOrder/MidpointBUG.lean`](../LeanDLRA/HighOrder/MidpointBUG.lean)). The theorem
has the older form: the steps are given (`hstep`), and so are the exact solutions `Φ n` that
start at the numerical values (`hΦ`, `hΦ₀`). The hypotheses on the field are global: `F` is
Lipschitz with constant `L` and bounded by `B`, the map `(t, x) ↦ F t x` is twice continuously
differentiable (`hF₂`), and its first and second derivatives are bounded by `M₁` and `M₂`
(`hM₁`, `hM₂`). `ε` bounds the normal components in the first half step, `ε₂` the normal
component of `F` at the midpoint predictor in the augmented bases, and `ϑ` is the truncation
tolerance (fields of the step predicate; docstring of the theorem). Conclusion: for `n ≤ N`
with `n * h ≤ T` and `h ≤ H`

`‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} δ + T e^{L T} C (ε₂ + h ε + h²) + e^{L T} n ϑ`,

with `C = midpointBUGConst L M₁ B (M₂ (1 + B)² + M₁² (1 + B)) H` (docstring of the theorem). The
constants depend on `L`, `B`, `M₁`, `M₂`, `T` and `H`, and on no singular value. The error is of
second order in `h` up to the terms with `ε₂`, `h ε` and the tolerance.

Source: Ceruti, Einkemmer, Kusch and Lubich, arXiv 2402.08607, Theorem 2, as cited in the
module docstring. The docstring of the theorem lists the differences: the paper assumes the
bounds in a neighbourhood of the exact solution and a bound of the third derivative of exact
solutions; here the bounds on `F` are global and the third derivative is bounded through `M₁`
and `M₂`.

**The midpoint BUG step on matrices, and runs.**

`MatrixMidpointBUG.augmentedRel` in [`LeanDLRA/HighOrder/Defs.lean`, lines 116–124](../LeanDLRA/HighOrder/Defs.lean#L116-L124):

```lean
def augmentedRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (r : ℕ) : StepRel (Matrix m n ℝ) :=
  fun t₀ t₁ Y₀ Y₁ =>
    ∃ (U₀ : Matrix m (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ : Matrix n (Fin r) ℝ)
      (Uh : Matrix m (Fin (2 * r)) ℝ) (Vh : Matrix n (Fin (2 * r)) ℝ)
      (K : ℝ → Matrix m (Fin r) ℝ) (Lf : ℝ → Matrix n (Fin r) ℝ)
      (Sh : ℝ → Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ) (l l' : ℕ) (Ub : Matrix m (Fin l) ℝ)
      (Vb : Matrix n (Fin l') ℝ) (Sb : ℝ → Matrix (Fin l) (Fin l') ℝ),
      Y₀ = U₀ * S₀ * V₀ᵀ ∧ l ≤ 4 * r ∧ l' ≤ 4 * r ∧
        IsStep F t₀ t₁ U₀ S₀ V₀ Uh Vh K Lf Sh Ub Vb Sb ∧ Y₁ = Ub * Sb t₁ * Vbᵀ
```

`MatrixMidpointBUG.stepRel` in [`LeanDLRA/HighOrder/Defs.lean`, lines 133–135](../LeanDLRA/HighOrder/Defs.lean#L133-L135):

```lean
def stepRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (r : ℕ) : StepRel (Matrix m n ℝ) :=
  fun t₀ t₁ Y₀ Y₁ => ∃ Yh : Matrix m n ℝ, augmentedRel F r t₀ t₁ Y₀ Yh ∧ Y₁.rank ≤ r ∧
    ‖Y₁ - Yh‖ ≤ distLR r Yh
```

The theorem above has given steps. The step of the fixed-rank integrator on matrices is defined
in [`LeanDLRA/HighOrder/Defs.lean`](../LeanDLRA/HighOrder/Defs.lean) as a relation between the
old and the new value (`StepRel`, section 4.1). `MatrixMidpointBUG.IsStep` is the step at the
level of the factors, without truncation: an augmented BUG step over the half interval
`[t₀, t½]`, `t½ = (t₀ + t₁) / 2`, which gives the midpoint predictor `Yh = Uh Sh(t½) Vhᵀ`; then
orthonormal bases `Ub`, `Vb` whose ranges contain the columns of `(Uh, F(t½, Yh) Vh)` and of
`(Vh, F(t½, Yh)ᵀ Uh)`; and the Galerkin step `Sb' = Ubᵀ F(t, Ub Sb Vbᵀ) Vb` over the whole
step. `augmentedRel F r` is the result `Ub Sb(t₁) Vbᵀ` of such a step from a factorization with
`r` columns: the half step has exactly `2 r` columns and `Ub`, `Vb` at most `4 r` (the "4r
variant"). `stepRel F r` truncates it: the new value has rank at most `r` and is at most as far
from the result of `augmentedRel` as the distance of that result from the matrices of rank at
most `r` (`distLR`), so every best approximation, in particular the truncated singular value
decomposition, is allowed.

`MatrixMidpointBUG.stepRel.hasLocalError` in [`LeanDLRA/HighOrder/MidpointBUGStep.lean`, lines 518–530](../LeanDLRA/HighOrder/MidpointBUGStep.lean#L518-L530):

```lean
theorem stepRel.hasLocalError (h : stepRel F r t₀ t₁ Y₀ Y₁)
    (hε : FactoredNormalBoundOn F r (tubeSet A a b ρ) ε) (hε₀ : 0 ≤ ε)
    (hε₂ : FactoredNormalBoundOn F (2 * r) (tubeSet A a b ρ) ε₂)
    (hF : IsLipschitzField F L) (hL : 0 ≤ L) (hB : IsBoundedField F B)
    (hF₂ : ContDiff ℝ 2 (Function.uncurry F))
    (hM₁ : ∀ p, ‖fderiv ℝ (Function.uncurry F) p‖ ≤ M₁)
    (hM₂ : ∀ p, ‖iteratedFDeriv ℝ 2 (Function.uncurry F) p‖ ≤ M₂)
    (hAc : ContinuousOn A (Icc a b)) (ha : a ≤ t₀) (hb : t₁ ≤ b) (h01 : t₀ ≤ t₁)
    (hH : t₁ - t₀ ≤ H) (hA : ODESolution F A t₀ t₁)
    (hsmall : ‖Y₀ - A t₀‖ + 3 * B * (t₁ - t₀) < ρ) :
    HasLocalError F t₀ t₁ Y₀ Y₁ ((t₁ - t₀) * (Real.exp (L * H) * ε +
      2 * MidpointBUG.midpointBUGConst L M₁ B (M₂ * (1 + B) ^ 2 + M₁ ^ 2 * (1 + B)) H *
        ((t₁ - t₀) ^ 2 + (t₁ - t₀) * ε + ε₂)))
```

The local error of one step. The normal bounds `ε` at rank `r` and `ε₂` at rank `2 r` hold on a
tube around a solution `A` (`FactoredNormalBoundOn`); `F` is `L`-Lipschitz, bounded by `B` and
of class `C²` with `‖DF‖ ≤ M₁` and `‖D²F‖ ≤ M₂` as a map of `(t, Y)`; the start value is near the
solution (`hsmall`). Then the local error is at most
`h (e^{L H} ε + 2 C (h² + h ε + ε₂))` with `h = t₁ - t₀ ≤ H` and the constant `C` of the theorem
above. The step without truncation has the local error `C h (h² + h ε + ε₂)`
(`MatrixMidpointBUG.augmentedRel.hasLocalError`). Both are taken from the projector form
(`MatrixMidpointBUG.IsStep.isMidpointBUGStep` is the bridge) and are not proved a second time.

`MatrixMidpointBUG.isTubeLocal_stepRel` in [`LeanDLRA/HighOrder/MidpointBUGRun.lean`, lines 208–210](../LeanDLRA/HighOrder/MidpointBUGRun.lean#L208-L210):

```lean
theorem isTubeLocal_stepRel (hrm : 2 * r ≤ Fintype.card m) (hrn : 2 * r ≤ Fintype.card n) :
    StepMethod.IsTubeLocal (fun G : ℝ → Matrix m n ℝ → Matrix m n ℝ => stepRel G r)
      (fun Y => Y.rank ≤ r) 2
```

`MatrixMidpointBUG.exists_run_norm_sub_le` in [`LeanDLRA/HighOrder/MidpointBUGRun.lean`, lines 328–346](../LeanDLRA/HighOrder/MidpointBUGRun.lean#L328-L346):

```lean
theorem exists_run_norm_sub_le
    (hF : IsLipschitzField F L) (hL : 0 ≤ L) (hB : IsBoundedField F B)
    (hF₂ : ContDiff ℝ 2 (Function.uncurry F))
    (hM₁ : ∀ p, ‖fderiv ℝ (Function.uncurry F) p‖ ≤ M₁)
    (hM₂ : ∀ p, ‖iteratedFDeriv ℝ 2 (Function.uncurry F) p‖ ≤ M₂)
    (hA : ODESolution F A t₀ (t₀ + N * h))
    (hε : FactoredNormalBoundOn F r (tubeSet A t₀ (t₀ + N * h) ρ) ε) (hε₀ : 0 ≤ ε)
    (hε₂ : FactoredNormalBoundOn F (2 * r) (tubeSet A t₀ (t₀ + N * h) ρ) ε₂) (hε₂₀ : 0 ≤ ε₂)
    (hh : 0 ≤ h) (hhH : h ≤ H) (hNT : N * h ≤ T)
    (hrm : 2 * r ≤ Fintype.card m) (hrn : 2 * r ≤ Fintype.card n)
    {Y₀ : Matrix m n ℝ} (hY₀ : Y₀.rank ≤ r) (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : Real.exp (L * T) * δ + T * Real.exp (L * T) * (Real.exp (L * H) * ε +
      2 * MidpointBUG.midpointBUGConst L M₁ B (M₂ * (1 + B) ^ 2 + M₁ ^ 2 * (1 + B)) H *
        (h ^ 2 + h * ε + ε₂)) + 3 * B * h < ρ) :
    ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧ IsRun (stepRel F r) (uniformGrid t₀ h) N Y ∧
      ∀ n ≤ N, (Y n).rank ≤ r ∧ ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (L * T) * δ +
        T * Real.exp (L * T) * (Real.exp (L * H) * ε +
          2 * MidpointBUG.midpointBUGConst L M₁ B (M₂ * (1 + B) ^ 2 + M₁ ^ 2 * (1 + B)) H *
            (h ^ 2 + h * ε + ε₂))
```

The fixed-rank midpoint BUG integrator is a tube-local method (section 4.3) with the matrices of
rank at most `r` as admissible values and margin constant 2, if `2 r` is at most both matrix
sizes. The run theorem: with the hypotheses on `F` above, a solution `A` of the full equation on
`[t₀, t₀ + N h]`, `0 ≤ h ≤ H`, `N h ≤ T`, a start value of rank at most `r` with
`‖Y₀ - A t₀‖ ≤ δ`, and the condition `hsmall` (the bound plus `3 B h` is below the tube radius
`ρ`), a run `Y 0 = Y₀, …, Y N` of `stepRel F r` exists, every `Y n` has rank at most `r`, and

`‖Y n - A (t₀ + n h)‖ ≤ e^{L T} δ + T e^{L T} (e^{L H} ε + 2 C (h² + h ε + ε₂))`.

The constants depend on `L`, `B`, `M₁`, `M₂`, `T` and `H`, and on no singular value of any
`Y n`. For `ε = ε₂ = 0` the bound is of order `h²`; with `ε`, `ε₂` the terms `h ε` and `ε₂`
do not go to zero with `h`. `MatrixMidpointBUG.IsRun.norm_sub_le` gives the bound for every
run, not only for the one that exists. The theorem is an instance of the run theorem of
section 4.3 with the margin constant raised from 2 to 3. The local error is taken from the
projector form, whose hypotheses on the regularity of `F` are global: only the normal bounds are
localized to the tube, and the bounds on `F` and its derivatives are assumed everywhere. The
paper assumes these bounds near the exact solution only.

Source: Ceruti, Einkemmer, Kusch and Lubich, arXiv 2402.08607, §3, Algorithm 1 (the 4r variant),
as cited in the module docstrings. The statements cite no theorem of a paper.

### 6.6 The explicit midpoint update in augmented bases

A step from the factored point `Y₀ = U₀ S₀ V₀ᵀ` with step size `h`, defined in the module docstring
of
[`LeanDLRA/Research/ExplicitMidpointGalerkin.lean`](../LeanDLRA/Research/ExplicitMidpointGalerkin.lean):
the predictor `Z = Y₀ + (h/2) P₀ F(t₀, Y₀)` with `P₀ = tangentProj U₀ V₀` (no differential equation
is solved for it), one evaluation `G = F(t₀ + h/2, Z)`, augmented bases `Ua`, `Va` with
orthonormal columns that contain `U₀`, `V₀` and whose ranges contain those of `G V₀` and
`Gᵀ U₀`, and then either the Galerkin flow of `galerkinProj Ua Va` over the step or the explicit
update `Y₁ = Y₀ + h • galerkinProj Ua Va G`. The file proves local errors for both. The
quantities
`θ = ‖(1 - Ua Uaᵀ) G (1 - V₀ V₀ᵀ)‖` and `θ' = ‖(1 - U₀ U₀ᵀ) G (1 - Va Vaᵀ)‖`, the capture defects,
are hypotheses (`hθ`, `hθ'`) of every statement of that file except the last one: the bases are
given. The size of `θ` and `θ'` is bounded in a second file, at the end of this section, and the
two files are combined for the explicit update in the last statement of this section.

`ODESolution.norm_midpoint_defect_le` in [`LeanDLRA/Research/ExplicitMidpointGalerkin.lean`, lines 87–91](../LeanDLRA/Research/ExplicitMidpointGalerkin.lean#L87-L91):

```lean
theorem ODESolution.norm_midpoint_defect_le [InnerProductSpace ℝ E] {F : ℝ → E → E}
    {A : ℝ → E} {t₀ h M₃ : ℝ} (hh : 0 < h) (hA : ODESolution F A t₀ (t₀ + h))
    (hA3 : ContDiffOn ℝ 3 A (Icc t₀ (t₀ + h)))
    (hM₃ : ∀ t ∈ Icc t₀ (t₀ + h), ‖iteratedDerivWithin 3 A (Icc t₀ (t₀ + h)) t‖ ≤ M₃) :
    ‖A (t₀ + h) - A t₀ - h • F (t₀ + h / 2) (A (t₀ + h / 2))‖ ≤ M₃ * h ^ 3 / 24
```

Midpoint-rule defect of an exact solution: if `A` solves `y' = F(t, y)` on `[t₀, t₀ + h]`, is of
class `C³` there and its third derivative is bounded by `M₃`, then the defect is at most
`M₃ h³ / 24`. The constant is the sharp one of `MidpointBUG.midpoint_defect_le_sharp`. The
companion `ODESolution.norm_half_step_sub_le` gives, for `C²` and the bound `M₂` of the second
derivative, `‖A(t₀ + h/2) - A t₀ - (h/2) F(t₀, A t₀)‖ ≤ M₂ h² / 8`.

`ExplicitMidpoint.norm_one_sub_galerkinProj_le_of_capture` in [`LeanDLRA/Research/ExplicitMidpointGalerkin.lean`, lines 180–184](../LeanDLRA/Research/ExplicitMidpointGalerkin.lean#L180-L184):

```lean
theorem norm_one_sub_galerkinProj_le_of_capture [DecidableEq k] (hUa : Uaᵀ * Ua = 1)
    (kCap : Ua * Uaᵀ * (G * V₀) = G * V₀) (lCap : Va * Vaᵀ * (Gᵀ * U₀) = Gᵀ * U₀) {θ θ' : ℝ}
    (hθ : ‖(1 - Ua * Uaᵀ) * G * (1 - V₀ * V₀ᵀ)‖ ≤ θ)
    (hθ' : ‖(1 - U₀ * U₀ᵀ) * G * (1 - Va * Vaᵀ)‖ ≤ θ') :
    ‖(1 - galerkinProj Ua Va) G‖ ≤ θ + θ'
```

`ExplicitMidpoint.norm_predictor_sub_le` in [`LeanDLRA/Research/ExplicitMidpointGalerkin.lean`, lines 202–211](../LeanDLRA/Research/ExplicitMidpointGalerkin.lean#L202-L211):

```lean
theorem norm_predictor_sub_le {F : ℝ → Matrix m n ℝ → Matrix m n ℝ}
    {D : Set (ℝ × Matrix m n ℝ)} {ε M₂ : ℝ} (hN : FactoredNormalBoundOn F r D ε)
    {S₀ : Matrix (Fin r) (Fin r) ℝ} (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1) {t₀ h : ℝ}
    (hh : 0 < h) (hD₀ : (t₀, U₀ * S₀ * V₀ᵀ) ∈ D) {A : ℝ → Matrix m n ℝ}
    (hA : ODESolution F A t₀ (t₀ + h)) (hA₀ : A t₀ = U₀ * S₀ * V₀ᵀ)
    (hA2 : ContDiffOn ℝ 2 A (Icc t₀ (t₀ + h)))
    (hM₂ : ∀ t ∈ Icc t₀ (t₀ + h), ‖iteratedDerivWithin 2 A (Icc t₀ (t₀ + h)) t‖ ≤ M₂)
    {Z : Matrix m n ℝ}
    (hZ : Z = U₀ * S₀ * V₀ᵀ + (h / 2) • tangentProj U₀ V₀ (F t₀ (U₀ * S₀ * V₀ᵀ))) :
    ‖Z - A (t₀ + h / 2)‖ ≤ M₂ * h ^ 2 / 8 + h / 2 * ε
```

Two ingredients. If `Ua`, `Va` capture `G V₀` and `Gᵀ U₀` and the capture defects are at most `θ`
and `θ'`, then `G` is at most `θ + θ'` away from the Galerkin space of `Ua`, `Va`; the identity
behind it splits `G - galerkinProj Ua Va G` into one term for each defect
(`ExplicitMidpoint.sub_galerkin_eq_of_capture`). If the normal component of `F` is at most `ε` at
the factored point `Y₀`, the predictor is within `M₂ h² / 8 + (h/2) ε` of the exact solution at
the midpoint of the step.

`ExplicitMidpoint.galerkin_local_error` in [`LeanDLRA/Research/ExplicitMidpointGalerkin.lean`, lines 237–259](../LeanDLRA/Research/ExplicitMidpointGalerkin.lean#L237-L259):

```lean
theorem galerkin_local_error [DecidableEq k] [DecidableEq k']
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {D : Set (ℝ × Matrix m n ℝ)}
    {L Lₜ B ε M₂ M₃ θ θ' : ℝ} (hF : IsLipschitzField F L) (hL : 0 ≤ L)
    (hB : IsBoundedField F B) (hFt : ∀ s t x, ‖F s x - F t x‖ ≤ Lₜ * |s - t|)
    (hN : FactoredNormalBoundOn F r D ε) {S₀ : Matrix (Fin r) (Fin r) ℝ}
    (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1) {t₀ h : ℝ} (hh : 0 < h)
    (hD₀ : (t₀, U₀ * S₀ * V₀ᵀ) ∈ D) {A : ℝ → Matrix m n ℝ} (hA : ODESolution F A t₀ (t₀ + h))
    (hA₀ : A t₀ = U₀ * S₀ * V₀ᵀ) (hA3 : ContDiffOn ℝ 3 A (Icc t₀ (t₀ + h)))
    (hM₂ : ∀ t ∈ Icc t₀ (t₀ + h), ‖iteratedDerivWithin 2 A (Icc t₀ (t₀ + h)) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Icc t₀ (t₀ + h), ‖iteratedDerivWithin 3 A (Icc t₀ (t₀ + h)) t‖ ≤ M₃)
    {Z : Matrix m n ℝ}
    (hZ : Z = U₀ * S₀ * V₀ᵀ + (h / 2) • tangentProj U₀ V₀ (F t₀ (U₀ * S₀ * V₀ᵀ)))
    (hG : G = F (t₀ + h / 2) Z) (hUa : Uaᵀ * Ua = 1) (hVa : Vaᵀ * Va = 1)
    (augU : Ua * Uaᵀ * U₀ = U₀) (augV : Va * Vaᵀ * V₀ = V₀)
    (kCap : Ua * Uaᵀ * (G * V₀) = G * V₀) (lCap : Va * Vaᵀ * (Gᵀ * U₀) = Gᵀ * U₀)
    (hθ : ‖(1 - Ua * Uaᵀ) * G * (1 - V₀ * V₀ᵀ)‖ ≤ θ)
    (hθ' : ‖(1 - U₀ * U₀ᵀ) * G * (1 - Va * Vaᵀ)‖ ≤ θ') {YS : ℝ → Matrix m n ℝ}
    (hS : ODESolution (fun t X => galerkinProj Ua Va (F t X)) YS t₀ (t₀ + h))
    (hS₀ : YS t₀ = U₀ * S₀ * V₀ᵀ) :
    ‖YS (t₀ + h) - A (t₀ + h)‖ ≤
      (Real.exp (L * h) - 1) *
          (h * ((L * B + Lₜ) * h / 2 + L * (M₂ * h ^ 2 / 8 + h / 2 * ε) + (θ + θ'))) +
        (h * (L * (M₂ * h ^ 2 / 8 + h / 2 * ε) + (θ + θ')) + M₃ * h ^ 3 / 24)
```

The local error of the Galerkin step. With `η = M₂ h² / 8 + (h/2) ε` it is at most
`(e^{L h} - 1) h ((L B + Lₜ) h / 2 + L η + θ + θ') + h (L η + θ + θ') + M₃ h³ / 24`. The
hypotheses on the field are those of section 6.5: `F` is `L`-Lipschitz, bounded by `B` and
`Lₜ`-Lipschitz in time. The statement is an instance of `MidpointBUG.midpointGalerkin_local_error`
with the predictor of this section in place of a half step of the BUG integrator.

`ExplicitMidpoint.norm_update_sub_le` in [`LeanDLRA/Research/ExplicitMidpointGalerkin.lean`, lines 280–296](../LeanDLRA/Research/ExplicitMidpointGalerkin.lean#L280-L296):

```lean
theorem norm_update_sub_le [DecidableEq k] {F : ℝ → Matrix m n ℝ → Matrix m n ℝ}
    {D : Set (ℝ × Matrix m n ℝ)} {L ε M₂ M₃ θ θ' : ℝ} (hF : IsLipschitzFieldOn F D L)
    (hL : 0 ≤ L) (hN : FactoredNormalBoundOn F r D ε) {S₀ : Matrix (Fin r) (Fin r) ℝ}
    (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1) {t₀ h : ℝ} (hh : 0 < h)
    (hD₀ : (t₀, U₀ * S₀ * V₀ᵀ) ∈ D) {A : ℝ → Matrix m n ℝ} (hA : ODESolution F A t₀ (t₀ + h))
    (hA₀ : A t₀ = U₀ * S₀ * V₀ᵀ) (hA3 : ContDiffOn ℝ 3 A (Icc t₀ (t₀ + h)))
    (hM₂ : ∀ t ∈ Icc t₀ (t₀ + h), ‖iteratedDerivWithin 2 A (Icc t₀ (t₀ + h)) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Icc t₀ (t₀ + h), ‖iteratedDerivWithin 3 A (Icc t₀ (t₀ + h)) t‖ ≤ M₃)
    {Z : Matrix m n ℝ}
    (hZ : Z = U₀ * S₀ * V₀ᵀ + (h / 2) • tangentProj U₀ V₀ (F t₀ (U₀ * S₀ * V₀ᵀ)))
    (hDZ : (t₀ + h / 2, Z) ∈ D) (hDA : (t₀ + h / 2, A (t₀ + h / 2)) ∈ D)
    (hG : G = F (t₀ + h / 2) Z) (hUa : Uaᵀ * Ua = 1)
    (kCap : Ua * Uaᵀ * (G * V₀) = G * V₀) (lCap : Va * Vaᵀ * (Gᵀ * U₀) = Gᵀ * U₀)
    (hθ : ‖(1 - Ua * Uaᵀ) * G * (1 - V₀ * V₀ᵀ)‖ ≤ θ)
    (hθ' : ‖(1 - U₀ * U₀ᵀ) * G * (1 - Va * Vaᵀ)‖ ≤ θ') :
    ‖U₀ * S₀ * V₀ᵀ + h • galerkinProj Ua Va G - A (t₀ + h)‖ ≤
      h * (θ + θ') + L * h ^ 2 * ε / 2 + h ^ 3 * (M₃ / 24 + L * M₂ / 8)
```

The local error of the explicit update, with two evaluations of `F` and no differential equation:

`‖Y₁ - A(t₀ + h)‖ ≤ h (θ + θ') + L h² ε / 2 + h³ (M₃ / 24 + L M₂ / 8)`.

Here `F` is `L`-Lipschitz only on a region `D` that contains `(t₀, Y₀)`, `(t₀ + h/2, Z)` and
`(t₀ + h/2, A(t₀ + h/2))` (`IsLipschitzFieldOn`, `hDZ`, `hDA`), and the normal component is
bounded on `D` (`FactoredNormalBoundOn`, section 3.3). The terms are of order `h`
(the capture defects), `h²` (the normal component at the start) and `h³`. These are local errors
of one step. The page states no global error for this step: the file contains none.

Source: the module docstring cites Ceruti, Einkemmer, Kusch and Lubich, arXiv 2402.08607, for the
Galerkin step (the docstring of `galerkin_local_error` names its Theorem 1). The explicit update
has no source line in the docstrings. The file ends with `example`s that satisfy the hypotheses of
`ODESolution.norm_midpoint_defect_le`, `ODESolution.norm_half_step_sub_le`, `norm_predictor_sub_le`,
`galerkin_local_error` (a constant field, every `h > 0`) and `norm_update_sub_le` (a field for
which every rank-adaptive BUG step with a two-column left basis has error at least h²/2,
with `h = 3/2`).

**Size of the capture defect.**

`norm_capture_defect_le` in [`LeanDLRA/Research/ExplicitMidpointCapture.lean`, lines 646–663](../LeanDLRA/Research/ExplicitMidpointCapture.lean#L646-L663):

```lean
theorem norm_capture_defect_le {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {r : ℕ}
    {D : Set (ℝ × Matrix m n ℝ)} {ε L Lₜ B ρ τ κ e δ : ℝ}
    (hN : FactoredNormalBoundOn F r D ε) (hL : IsLipschitzFieldOn F D L) (hL0 : 0 ≤ L)
    (hB : IsBoundedFieldOn F D B)
    (hFt : ∀ s t X, (s, X) ∈ D → (t, X) ∈ D → ‖F s X - F t X‖ ≤ Lₜ * |s - t|)
    (hrm : r < Fintype.card m) (hrn : r < Fintype.card n)
    {U₀ : Matrix m (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ} {V₀ : Matrix n (Fin r) ℝ}
    (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1) {t₀ h : ℝ} (hh : 0 ≤ h) (hρ : 0 < ρ)
    (hD : ∀ t ∈ Icc t₀ (t₀ + h), ∀ X, ‖X - U₀ * S₀ * V₀ᵀ‖ ≤ ρ → (t, X) ∈ D)
    (hτ : 0 < τ) (hκ : Real.sqrt r * (ε / (2 * τ) + max L (2 * B / ρ)) ≤ κ)
    (he : Real.sqrt r * (ε + max L (2 * B / ρ) * τ / 2) ≤ e)
    (hδ : h * e + (h / 2) ^ 2 * (2 * κ * B + κ ^ 2 * ‖S₀‖) + (h / 2) ^ 3 * (κ ^ 2 * B) ≤ δ)
    (hsmall : h / 2 * B + δ ≤ ρ / 2) {Z G : Matrix m n ℝ}
    (hZ : Z = U₀ * S₀ * V₀ᵀ + (h / 2) • tangentProj U₀ V₀ (F t₀ (U₀ * S₀ * V₀ᵀ)))
    (hG : G = F (t₀ + h / 2) Z) {k : Type*} [Fintype k] [DecidableEq k] {Ua : Matrix m k ℝ}
    (hUa : Uaᵀ * Ua = 1) (augU : Ua * Uaᵀ * U₀ = U₀) (kCap : Ua * Uaᵀ * (G * V₀) = G * V₀) :
    ‖(1 - Ua * Uaᵀ) * G * (1 - V₀ * V₀ᵀ)‖ ≤
      (L + κ + h / 2 * L * κ) * δ + ε + e + (h / 2) ^ 2 * κ * (L * B + Lₜ + B * κ)
```

`norm_capture_defect_right_le` in [`LeanDLRA/Research/ExplicitMidpointCapture.lean`, lines 896–913](../LeanDLRA/Research/ExplicitMidpointCapture.lean#L896-L913):

```lean
theorem norm_capture_defect_right_le {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {r : ℕ}
    {D : Set (ℝ × Matrix m n ℝ)} {ε L Lₜ B ρ τ κ e δ : ℝ}
    (hN : FactoredNormalBoundOn F r D ε) (hL : IsLipschitzFieldOn F D L) (hL0 : 0 ≤ L)
    (hB : IsBoundedFieldOn F D B)
    (hFt : ∀ s t X, (s, X) ∈ D → (t, X) ∈ D → ‖F s X - F t X‖ ≤ Lₜ * |s - t|)
    (hrm : r < Fintype.card m) (hrn : r < Fintype.card n)
    {U₀ : Matrix m (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ} {V₀ : Matrix n (Fin r) ℝ}
    (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1) {t₀ h : ℝ} (hh : 0 ≤ h) (hρ : 0 < ρ)
    (hD : ∀ t ∈ Icc t₀ (t₀ + h), ∀ X, ‖X - U₀ * S₀ * V₀ᵀ‖ ≤ ρ → (t, X) ∈ D)
    (hτ : 0 < τ) (hκ : Real.sqrt r * (ε / (2 * τ) + max L (2 * B / ρ)) ≤ κ)
    (he : Real.sqrt r * (ε + max L (2 * B / ρ) * τ / 2) ≤ e)
    (hδ : h * e + (h / 2) ^ 2 * (2 * κ * B + κ ^ 2 * ‖S₀‖) + (h / 2) ^ 3 * (κ ^ 2 * B) ≤ δ)
    (hsmall : h / 2 * B + δ ≤ ρ / 2) {Z G : Matrix m n ℝ}
    (hZ : Z = U₀ * S₀ * V₀ᵀ + (h / 2) • tangentProj U₀ V₀ (F t₀ (U₀ * S₀ * V₀ᵀ)))
    (hG : G = F (t₀ + h / 2) Z) {k : Type*} [Fintype k] [DecidableEq k] {Va : Matrix n k ℝ}
    (hVa : Vaᵀ * Va = 1) (augV : Va * Vaᵀ * V₀ = V₀) (lCap : Va * Vaᵀ * (Gᵀ * U₀) = Gᵀ * U₀) :
    ‖(1 - U₀ * U₀ᵀ) * G * (1 - Va * Vaᵀ)‖ ≤
      (L + κ + h / 2 * L * κ) * δ + ε + e + (h / 2) ^ 2 * κ * (L * B + Lₜ + B * κ)
```

The quantity `θ` of the explicit midpoint step is bounded for every orthonormal `Ua` whose range
contains those of `U₀` and `G V₀`, where `G = F(t₀ + h/2, Z)` is the field at the predictor `Z`.
The hypotheses are on a region `D` that contains the segment in time over the ball of radius `ρ`
around `Y₀ = U₀ S₀ V₀ᵀ`: the normal bound `ε` at rank `r` (`hN`), the Lipschitz constant `L`
(`hL`), the bound `B` (`hB`), the Lipschitz constant `Lₜ` in time (`hFt`), and `r` smaller than
both matrix sizes. The parameter `τ > 0` and the numbers `κ`, `e`, `δ` are chosen by the user,
with `κ ≥ √r (ε / (2 τ) + L̃)`, `e ≥ √r (ε + L̃ τ / 2)`, `L̃ = max L (2 B / ρ)`, and `δ` at least
the expression of `hδ`; then `θ` is at most
`(L + κ + h/2 L κ) δ + ε + e + (h/2)² κ (L B + Lₜ + B κ)`. The constants contain `‖S₀‖` and no
inverse of `S₀`, so they do not depend on small singular values; the splitting of the mixed
components of the field uses the regularized inverse `(S₀ᵀ S₀ + τ² 1)⁻¹` in place of a singular
value decomposition (module docstring). All norms are Frobenius norms, which is the reason for
the factors `√r`. The second theorem is the same bound for `θ'`, by transposition. The file has
`example`s for the hypotheses of both.

**The capture defect is of order `h² + ε`, and the combined local error.**

`norm_capture_defect_le_sq_add` in [`LeanDLRA/Research/ExplicitMidpointCapture.lean`, lines 1038–1058](../LeanDLRA/Research/ExplicitMidpointCapture.lean#L1038-L1058):

```lean
theorem norm_capture_defect_le_sq_add {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {r : ℕ}
    {D : Set (ℝ × Matrix m n ℝ)} {ε L Lₜ B ρ H κ D₁ D₂ : ℝ}
    (hN : FactoredNormalBoundOn F r D ε) (hL : IsLipschitzFieldOn F D L) (hL0 : 0 ≤ L)
    (hB : IsBoundedFieldOn F D B)
    (hFt : ∀ s t X, (s, X) ∈ D → (t, X) ∈ D → ‖F s X - F t X‖ ≤ Lₜ * |s - t|)
    (hrm : r < Fintype.card m) (hrn : r < Fintype.card n)
    {U₀ : Matrix m (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ} {V₀ : Matrix n (Fin r) ℝ}
    (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1) {t₀ h : ℝ} (hh : 0 < h) (hH : h ≤ H) (hρ : 0 < ρ)
    (hD : ∀ t ∈ Icc t₀ (t₀ + h), ∀ X, ‖X - U₀ * S₀ * V₀ᵀ‖ ≤ ρ → (t, X) ∈ D)
    (hκ : Real.sqrt r * (1 / 2 + max L (2 * B / ρ)) ≤ κ)
    (hD₁ : Real.sqrt r * H * max L (2 * B / ρ) / 2 + (2 * κ * B + κ ^ 2 * ‖S₀‖) / 4 +
      H * κ ^ 2 * B / 8 ≤ D₁)
    (hD₂ : Real.sqrt r * H * (1 + max L (2 * B / ρ) / 2) ≤ D₂)
    (hsmall : h / 2 * B + (D₁ * h ^ 2 + D₂ * ε) ≤ ρ / 2) {Z G : Matrix m n ℝ}
    (hZ : Z = U₀ * S₀ * V₀ᵀ + (h / 2) • tangentProj U₀ V₀ (F t₀ (U₀ * S₀ * V₀ᵀ)))
    (hG : G = F (t₀ + h / 2) Z) {k : Type*} [Fintype k] [DecidableEq k] {Ua : Matrix m k ℝ}
    (hUa : Uaᵀ * Ua = 1) (augU : Ua * Uaᵀ * U₀ = U₀) (kCap : Ua * Uaᵀ * (G * V₀) = G * V₀) :
    ‖(1 - Ua * Uaᵀ) * G * (1 - V₀ * V₀ᵀ)‖ ≤
      ((L + κ + H / 2 * L * κ) * D₁ + Real.sqrt r * max L (2 * B / ρ) / 2 +
          κ * (L * B + Lₜ + B * κ) / 4) * h ^ 2 +
        ((L + κ + H / 2 * L * κ) * D₂ + 1 + Real.sqrt r * (1 + max L (2 * B / ρ) / 2)) * ε
```

`norm_capture_defect_right_le_sq_add` in [`LeanDLRA/Research/ExplicitMidpointCapture.lean`, lines 1070–1090](../LeanDLRA/Research/ExplicitMidpointCapture.lean#L1070-L1090):

```lean
theorem norm_capture_defect_right_le_sq_add {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {r : ℕ}
    {D : Set (ℝ × Matrix m n ℝ)} {ε L Lₜ B ρ H κ D₁ D₂ : ℝ}
    (hN : FactoredNormalBoundOn F r D ε) (hL : IsLipschitzFieldOn F D L) (hL0 : 0 ≤ L)
    (hB : IsBoundedFieldOn F D B)
    (hFt : ∀ s t X, (s, X) ∈ D → (t, X) ∈ D → ‖F s X - F t X‖ ≤ Lₜ * |s - t|)
    (hrm : r < Fintype.card m) (hrn : r < Fintype.card n)
    {U₀ : Matrix m (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ} {V₀ : Matrix n (Fin r) ℝ}
    (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1) {t₀ h : ℝ} (hh : 0 < h) (hH : h ≤ H) (hρ : 0 < ρ)
    (hD : ∀ t ∈ Icc t₀ (t₀ + h), ∀ X, ‖X - U₀ * S₀ * V₀ᵀ‖ ≤ ρ → (t, X) ∈ D)
    (hκ : Real.sqrt r * (1 / 2 + max L (2 * B / ρ)) ≤ κ)
    (hD₁ : Real.sqrt r * H * max L (2 * B / ρ) / 2 + (2 * κ * B + κ ^ 2 * ‖S₀‖) / 4 +
      H * κ ^ 2 * B / 8 ≤ D₁)
    (hD₂ : Real.sqrt r * H * (1 + max L (2 * B / ρ) / 2) ≤ D₂)
    (hsmall : h / 2 * B + (D₁ * h ^ 2 + D₂ * ε) ≤ ρ / 2) {Z G : Matrix m n ℝ}
    (hZ : Z = U₀ * S₀ * V₀ᵀ + (h / 2) • tangentProj U₀ V₀ (F t₀ (U₀ * S₀ * V₀ᵀ)))
    (hG : G = F (t₀ + h / 2) Z) {k : Type*} [Fintype k] [DecidableEq k] {Va : Matrix n k ℝ}
    (hVa : Vaᵀ * Va = 1) (augV : Va * Vaᵀ * V₀ = V₀) (lCap : Va * Vaᵀ * (Gᵀ * U₀) = Gᵀ * U₀) :
    ‖(1 - U₀ * U₀ᵀ) * G * (1 - Va * Vaᵀ)‖ ≤
      ((L + κ + H / 2 * L * κ) * D₁ + Real.sqrt r * max L (2 * B / ρ) / 2 +
          κ * (L * B + Lₜ + B * κ) / 4) * h ^ 2 +
        ((L + κ + H / 2 * L * κ) * D₂ + 1 + Real.sqrt r * (1 + max L (2 * B / ρ) / 2)) * ε
```

`ExplicitMidpoint.norm_update_sub_le_cube_add` in [`LeanDLRA/Research/ExplicitMidpointGalerkin.lean`, lines 331–358](../LeanDLRA/Research/ExplicitMidpointGalerkin.lean#L331-L358):

```lean
theorem norm_update_sub_le_cube_add [DecidableEq k] [DecidableEq k']
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {D : Set (ℝ × Matrix m n ℝ)}
    {ε L Lₜ B ρ H κ D₁ D₂ M₂ M₃ : ℝ}
    (hN : FactoredNormalBoundOn F r D ε) (hL : IsLipschitzFieldOn F D L) (hL0 : 0 ≤ L)
    (hB : IsBoundedFieldOn F D B)
    (hFt : ∀ s t X, (s, X) ∈ D → (t, X) ∈ D → ‖F s X - F t X‖ ≤ Lₜ * |s - t|)
    (hrm : r < Fintype.card m) (hrn : r < Fintype.card n) {S₀ : Matrix (Fin r) (Fin r) ℝ}
    (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1) {t₀ h : ℝ} (hh : 0 < h) (hH : h ≤ H) (hρ : 0 < ρ)
    (hD : ∀ t ∈ Icc t₀ (t₀ + h), ∀ X, ‖X - U₀ * S₀ * V₀ᵀ‖ ≤ ρ → (t, X) ∈ D)
    (hκ : Real.sqrt r * (1 / 2 + max L (2 * B / ρ)) ≤ κ)
    (hD₁ : Real.sqrt r * H * max L (2 * B / ρ) / 2 + (2 * κ * B + κ ^ 2 * ‖S₀‖) / 4 +
      H * κ ^ 2 * B / 8 ≤ D₁)
    (hD₂ : Real.sqrt r * H * (1 + max L (2 * B / ρ) / 2) ≤ D₂)
    (hsmall : h / 2 * B + (D₁ * h ^ 2 + D₂ * ε) ≤ ρ / 2) {A : ℝ → Matrix m n ℝ}
    (hA : ODESolution F A t₀ (t₀ + h)) (hA₀ : A t₀ = U₀ * S₀ * V₀ᵀ)
    (hA3 : ContDiffOn ℝ 3 A (Icc t₀ (t₀ + h)))
    (hM₂ : ∀ t ∈ Icc t₀ (t₀ + h), ‖iteratedDerivWithin 2 A (Icc t₀ (t₀ + h)) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Icc t₀ (t₀ + h), ‖iteratedDerivWithin 3 A (Icc t₀ (t₀ + h)) t‖ ≤ M₃)
    (hDA : (t₀ + h / 2, A (t₀ + h / 2)) ∈ D) {Z : Matrix m n ℝ}
    (hZ : Z = U₀ * S₀ * V₀ᵀ + (h / 2) • tangentProj U₀ V₀ (F t₀ (U₀ * S₀ * V₀ᵀ)))
    (hG : G = F (t₀ + h / 2) Z) (hUa : Uaᵀ * Ua = 1) (hVa : Vaᵀ * Va = 1)
    (augU : Ua * Uaᵀ * U₀ = U₀) (augV : Va * Vaᵀ * V₀ = V₀)
    (kCap : Ua * Uaᵀ * (G * V₀) = G * V₀) (lCap : Va * Vaᵀ * (Gᵀ * U₀) = Gᵀ * U₀) :
    ‖U₀ * S₀ * V₀ᵀ + h • galerkinProj Ua Va G - A (t₀ + h)‖ ≤
      h ^ 3 * (2 * ((L + κ + H / 2 * L * κ) * D₁ + Real.sqrt r * max L (2 * B / ρ) / 2 +
          κ * (L * B + Lₜ + B * κ) / 4) + M₃ / 24 + L * M₂ / 8) +
        h * ε * (2 * ((L + κ + H / 2 * L * κ) * D₂ + 1 +
          Real.sqrt r * (1 + max L (2 * B / ρ) / 2)) + L * h / 2)
```

The first two theorems are the choice `τ = h² + ε` in the two theorems above. For `0 < h ≤ H`
and numbers `κ`, `D₁`, `D₂` that satisfy the lower bounds `hκ`, `hD₁`, `hD₂` (with
`L̃ = max L (2 B / ρ)`) and the smallness condition `hsmall`, the capture defect satisfies

`θ ≤ C₁ h² + C₂ ε`,

with `C₁ = (L + κ + (H/2) L κ) D₁ + √r L̃/2 + κ (L B + Lₜ + B κ)/4` and
`C₂ = (L + κ + (H/2) L κ) D₂ + 1 + √r (1 + L̃/2)`, and the same bound for `θ'`. The constants
contain `‖S₀‖` (through `D₁`) and no inverse of `S₀`: they do not depend on the small singular
values of `S₀`. This replaces the free parameter `τ` of the two theorems above by the size of the
step and of the normal component, and it is the form in which the capture defect enters the
local error of the explicit update (and, below, the runs). The third theorem inserts both bounds
into
`norm_update_sub_le`: under the hypotheses of the first two (on a region `D` that contains the
ball around `Y₀` and the exact solution at the midpoint) and with bounds `M₂`, `M₃` of the second
and third derivative of the exact solution, the explicit update has the local error

`‖Y₁ - A(t₀ + h)‖ ≤ h³ (2 C₁ + M₃/24 + L M₂/8) + h ε (2 C₂ + L h/2)`,

that is `O(h³ + h ε)`. Two evaluations of `F` and no differential equation are needed, and no
singular value of `S₀` enters. What is not shown: the Galerkin step (`galerkin_local_error`) is
not combined with the capture bounds; the constants `C₁`, `C₂` are those of this proof.

The module docstring of `LeanDLRA/Research/ExplicitMidpointCapture.lean` cites [CerutiEtAl2024b]
as the source of the integrator; it cites no paper for the bound of the capture defect.

**Runs of the explicit midpoint method.**

`ExplicitMidpoint.stepRel` in [`LeanDLRA/HighOrder/Defs.lean`, lines 221–223](../LeanDLRA/HighOrder/Defs.lean#L221-L223):

```lean
def stepRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (r : ℕ) : StepRel (Matrix m n ℝ) :=
  fun t₀ t₁ Y₀ Y₁ => ∃ Yh : Matrix m n ℝ, augmentedRel F r t₀ t₁ Y₀ Yh ∧ Y₁.rank ≤ r ∧
    ‖Y₁ - Yh‖ ≤ distLR r Yh
```

`ExplicitMidpoint.exists_stepRel` in [`LeanDLRA/Research/ExplicitMidpointRun.lean`, lines 217–219](../LeanDLRA/Research/ExplicitMidpointRun.lean#L217-L219):

```lean
theorem exists_stepRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (t₀ t₁ : ℝ)
    (hrm : 2 * r ≤ Fintype.card m) (hrn : 2 * r ≤ Fintype.card n) (hY₀ : Y₀.rank ≤ r) :
    ∃ Y₁, stepRel F r t₀ t₁ Y₀ Y₁
```

`ExplicitMidpoint.isTubeLocal_stepRel` in [`LeanDLRA/Research/ExplicitMidpointRun.lean`, lines 335–337](../LeanDLRA/Research/ExplicitMidpointRun.lean#L335-L337):

```lean
theorem isTubeLocal_stepRel (hrm : 2 * r ≤ Fintype.card m) (hrn : 2 * r ≤ Fintype.card n) :
    StepMethod.IsTubeLocal (fun G : ℝ → Matrix m n ℝ → Matrix m n ℝ => stepRel G r)
      (fun Y => Y.rank ≤ r) 2
```

`ExplicitMidpoint.exists_run_norm_sub_le` in [`LeanDLRA/Research/ExplicitMidpointRun.lean`, lines 622–646](../LeanDLRA/Research/ExplicitMidpointRun.lean#L622-L646):

```lean
theorem exists_run_norm_sub_le {N : ℕ} {h T δ : ℝ}
    (hF : IsLipschitzField F L) (hL : 0 ≤ L) (hB : IsBoundedField F B)
    (hF₂ : ContDiff ℝ 2 (Function.uncurry F))
    (hM₁ : ∀ p, ‖fderiv ℝ (Function.uncurry F) p‖ ≤ M₁)
    (hM₂ : ∀ p, ‖iteratedFDeriv ℝ 2 (Function.uncurry F) p‖ ≤ M₂)
    (hA : ODESolution F A t₀ (t₀ + N * h))
    (hε : FactoredNormalBoundOn F r (tubeSet A t₀ (t₀ + N * h) ρ) ε) (hε₀ : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hr : 0 < r) (hrm : 2 * r ≤ Fintype.card m) (hrn : 2 * r ≤ Fintype.card n)
    (hh : 0 ≤ h) (hhH : h ≤ H) (hNT : N * h ≤ T)
    (hσ : 0 < σ) (hκ : Real.sqrt r * (1 / 2 + max L (2 * B / σ)) ≤ κ)
    (hD₁ : Real.sqrt r * H * max L (2 * B / σ) / 2 +
      (2 * κ * B + κ ^ 2 * (‖A t₀‖ + B * T + ρ)) / 4 + H * κ ^ 2 * B / 8 ≤ D₁)
    (hD₂ : Real.sqrt r * H * (1 + max L (2 * B / σ) / 2) ≤ D₂)
    (hC₁ : 2 * (2 * ((L + κ + H / 2 * L * κ) * D₁ + Real.sqrt r * max L (2 * B / σ) / 2 +
        κ * (L * B + M₁ + B * κ) / 4) + (M₂ * (1 + B) ^ 2 + M₁ ^ 2 * (1 + B)) / 24 +
        L * (M₁ * (1 + B)) / 8) ≤ C₁)
    (hC₂ : Real.exp (L * H) + 2 * (2 * ((L + κ + H / 2 * L * κ) * D₂ + 1 +
        Real.sqrt r * (1 + max L (2 * B / σ) / 2))) + L * H ≤ C₂)
    (hstepσ : h / 2 * B + (D₁ * h ^ 2 + D₂ * ε) ≤ σ / 2)
    {Y₀ : Matrix m n ℝ} (hY₀ : Y₀.rank ≤ r) (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : Real.exp (L * T) * δ + T * Real.exp (L * T) * (C₁ * h ^ 2 + C₂ * ε) +
      3 * B * h + σ < ρ) :
    ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧ IsRun (stepRel F r) (uniformGrid t₀ h) N Y ∧
      ∀ n ≤ N, (Y n).rank ≤ r ∧ ‖Y n - A (t₀ + n * h)‖ ≤
        Real.exp (L * T) * δ + T * Real.exp (L * T) * (C₁ * h ^ 2 + C₂ * ε)
```

The step relation (`ExplicitMidpoint.stepRel F r`, defined in
[`LeanDLRA/HighOrder/Defs.lean`](../LeanDLRA/HighOrder/Defs.lean) next to `augmentedRel`, the
step before truncation) is the explicit update of this section from a factorization with `r`
columns, followed by a best approximation of rank at most `r`: the result is at most as far from
the update as the distance of the update to the matrices of rank at most `r`. It is carried out
with two evaluations of `F` and no differential equation. A step exists from every matrix of
rank at most `r` for every field, if `2 r` is at most both matrix sizes (second statement). Near
a reference solution the steps of the tube extension are the steps of `F`, and the method is
tube-local with margin constant 2 (third statement; section 4.3). The local error of one step
near the reference solution is `h (C₁ h² + C₂ ε)` (`ExplicitMidpoint.stepRel.hasLocalError`):
the update of the combined local error above, plus the distance of the exact solution to the
matrices of rank at most `r`, at most `h ε e^{L h}`, plus the error of the truncation
(`norm_bestTrunc_sub_le`).

The last statement is the run theorem. The hypotheses are those of
`MatrixMidpointBUG.exists_run_norm_sub_le` (section 6.5): `F` is `L`-Lipschitz and bounded by
`B`, the uncurried field is of class `C²` with `‖DF‖ ≤ M₁` and `‖D²F‖ ≤ M₂`, everywhere; the
normal part of `F` is at most `ε` at the factored points with `r` columns of the tube around a
solution `A` (`FactoredNormalBoundOn`); no normal bound at rank `2 r` is needed. For constants
`C₁`, `C₂` that are bounded below by explicit expressions in `r`, `L`, `B`, `M₁`, `M₂`, `H`, a
radius `σ` of the balls on which the capture is estimated, and `‖A t₀‖ + B T + ρ`, and under two
smallness conditions, every start value of rank at most `r` within `δ` of `A t₀` starts a run of
rank at most `r` with

`‖Y n - A (t₀ + n h)‖ ≤ e^{L T} δ + T e^{L T} (C₁ h² + C₂ ε)`.

The same bound holds for every run (`ExplicitMidpoint.IsRun.norm_sub_le`). The error is of second
order in `h` up to a multiple of `ε`, and no inverse of a singular value enters the constants. The
derivative bounds of the exact solution come from `M₁`, `M₂`
(`ODESolution.norm_iteratedDerivWithin_two_le_of_contDiff` and its companion for the third
derivative). What is not shown: the regularity bounds on `F` are global, as for the midpoint BUG
integrator, and the constants are those of this proof, not sharp ones; the page makes no
statement about the Galerkin step of this section in runs. The module docstring cites
[KieriVandereycken2019, Thm. 6], robust second order of projected explicit Runge–Kutta methods
of order two at rank `r`, and [CerutiEtAl2024b] for the integrator whose Galerkin space contains
`U₀` and `G V₀` in the same way.

### 6.7 The dynamical randomized SVD

`MatrixDRSVD.augmentedRel` in [`LeanDLRA/Randomized/DRSVDStep.lean`, lines 96–103](../LeanDLRA/Randomized/DRSVDStep.lean#L96-L103):

```lean
def augmentedRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (k l : ℕ) : StepRel (Matrix m n ℝ) :=
  fun t₀ t₁ Y₀ Yh =>
    ∃ (W : Matrix n (Fin k) ℝ) (Q : Matrix m (Fin l) ℝ) (Bs : ℝ → Matrix m (Fin k) ℝ)
      (Cs : ℝ → Matrix n (Fin l) ℝ),
      Wᵀ * W = 1 ∧ Y₀ * W * Wᵀ = Y₀ ∧ ODESolution (fun t X => F t (X * Wᵀ) * W) Bs t₀ t₁ ∧
        Bs t₀ = Y₀ * W ∧ Qᵀ * Q = 1 ∧ Q * Qᵀ * Bs t₁ = Bs t₁ ∧
        ODESolution (fun t C => (F t (Q * Cᵀ))ᵀ * Q) Cs t₀ t₁ ∧ Cs t₀ = Y₀ᵀ * Q ∧
        Yh = Q * (Cs t₁)ᵀ
```

`MatrixDRSVD.stepRel` in [`LeanDLRA/Randomized/DRSVDStep.lean`, lines 111–113](../LeanDLRA/Randomized/DRSVDStep.lean#L111-L113):

```lean
def stepRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (r k l : ℕ) : StepRel (Matrix m n ℝ) :=
  fun t₀ t₁ Y₀ Y₁ =>
    ∃ Yh : Matrix m n ℝ, augmentedRel F k l t₀ t₁ Y₀ Yh ∧ Y₁.rank ≤ r ∧ ‖Y₁ - Yh‖ ≤ distLR r Yh
```

`MatrixDRSVD.stepRel.hasLocalError_of_tube` in [`LeanDLRA/Randomized/DRSVDStep.lean`, lines 391–400](../LeanDLRA/Randomized/DRSVDStep.lean#L391-L400):

```lean
theorem stepRel.hasLocalError_of_tube (h : stepRel F r k l t₀ t₁ Y₀ Y₁) (hkl : k ≤ l)
    (hY₀ : Y₀.rank ≤ r)
    (hε : ∀ s ∈ ({r, k} : Set ℕ), FactoredNormalBoundOn F s (tubeSet A a b ρ) ε) (hε₀ : 0 ≤ ε)
    (hFL : IsLipschitzOnTube F A a b ρ L) (hL : 0 ≤ L) (hFB : IsBoundedOnTube F A a b ρ B)
    (hB : 0 ≤ B) (hc : ContinuousOn (Function.uncurry F) (tubeSet A a b ρ))
    (hAc : ContinuousOn A (Icc a b)) (ha : a ≤ t₀) (hb : t₁ ≤ b) (h01 : t₀ ≤ t₁)
    (hH : t₁ - t₀ ≤ H) (hA : ODESolution F A t₀ t₁)
    (hsmall : ‖Y₀ - A t₀‖ + 3 * B * (t₁ - t₀) < ρ) :
    HasLocalError F t₀ t₁ Y₀ Y₁ ((t₁ - t₀) *
      ((2 * bugC₁ L H + 1) * ε + (2 * bugC₂ L B H + 10 * L * B) * (t₁ - t₀)))
```

The integrator of Carrel (arXiv 2410.17091, Algorithm 3) in the variant with an augmented
sketch. `W` is a matrix with `k` orthonormal columns whose range contains the row space of the
start value `Y₀`; the B-step solves `B' = F(B Wᵀ) W` from `Y₀ W`; a matrix `Q` with `l`
orthonormal columns captures the result `B(t₁)`; the C-step solves `C' = F(Q Cᵀ)ᵀ Q` from
`Y₀ᵀ Q`; the result `Q C(t₁)ᵀ` is truncated to rank `r` by a best approximation. The sketch is
data of the relation: the relation holds for every sketch with these properties, and no
probability enters any statement. The step is a step of the BUG integrator with one mode
(`MatrixDRSVD.isTuckerBUGStepCore_of_factors`), and through that bridge the local error is the
local error of the BUG step. The local error of the theorem above is
`(t₁ - t₀) ((2 c₁ + 1) ε + (2 c₂ + 10 L B) (t₁ - t₀))` with `c₁ = bugC₁ L H`,
`c₂ = bugC₂ L B H`, under the normal bound `ε` at rank `r` and at `k` columns, `k ≤ l`.

`MatrixDRSVD.isTubeLocal_stepRel` in [`LeanDLRA/Randomized/DRSVDRun.lean`, lines 167–170](../LeanDLRA/Randomized/DRSVDRun.lean#L167-L170):

```lean
theorem isTubeLocal_stepRel (hrk : r ≤ k) (hkn : k ≤ Fintype.card n) (hkl : k ≤ l)
    (hlm : l ≤ Fintype.card m) :
    StepMethod.IsTubeLocal (fun G : ℝ → Matrix m n ℝ → Matrix m n ℝ => stepRel G r k l)
      (fun Y => Y.rank ≤ r) 3
```

`MatrixDRSVD.exists_run_norm_sub_le` in [`LeanDLRA/Randomized/DRSVDRun.lean`, lines 278–289](../LeanDLRA/Randomized/DRSVDRun.lean#L278-L289):

```lean
theorem exists_run_norm_sub_le
    (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hε : ∀ s ∈ ({r, k} : Set ℕ), FactoredNormalBoundOn F s (tubeSet A t₀ (t₀ + N * h) ρ) ε)
    (hε₀ : 0 ≤ ε) (hh : 0 ≤ h) (hhH : h ≤ H) (hNT : N * h ≤ T) (hrk : r ≤ k)
    (hkn : k ≤ Fintype.card n) (hkl : k ≤ l) (hlm : l ≤ Fintype.card m)
    {Y₀ : Matrix m n ℝ} (hY₀ : Y₀.rank ≤ r) (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : Real.exp (L * T) * δ + T * Real.exp (L * T) *
      ((2 * bugC₁ L H + 1) * ε + (2 * bugC₂ L B H + 10 * L * B) * h) + 3 * B * h < ρ) :
    ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧ IsRun (stepRel F r k l) (uniformGrid t₀ h) N Y ∧
      ∀ n ≤ N, (Y n).rank ≤ r ∧ ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (L * T) * δ +
        T * Real.exp (L * T) * ((2 * bugC₁ L H + 1) * ε + (2 * bugC₂ L B H + 10 * L * B) * h)
```

The method is tube-local with the matrices of rank at most `r` admissible and margin constant 3
(the B-step moves by at most `B h`, and the C-step starts at `Q Qᵀ Y₀`, which is within `B h` of
`Y₀`). The run theorem has the hypotheses of section 5.2 on the tube and the normal bound `ε` at
`r` and at `k` columns (`hε`). Conclusion: for a start value of rank at most `r` a run
exists, all its values have rank at most `r`, and for `n ≤ N`

`‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} δ + T e^{L T} ((2 c₁ + 1) ε + (2 c₂ + 10 L B) h)`.

No truncation tolerance appears, since the truncation is a best approximation of rank at most
`r`. `MatrixDRSVD.IsRun.norm_sub_le` gives the bound for every run, in particular for runs with
the sketches that an implementation draws. The statements say nothing about how likely it is
that a random sketch has the properties that the relation asks for; they hold for every sketch
that has them. Compared with the older bound of `RandomizedBUG.drsvd_global_error_le`, the
hypotheses on `F` are needed on the tube only and no exact solutions through the numerical
values are supplied; the price is the smallness condition and the larger constants.

Source: Carrel, arXiv 2410.17091, §§2–3, as cited in the module docstrings.

### 6.8 The projected Euler method and projected Runge–Kutta methods

`distLR_flow_le_exp_of_tube` in [`LeanDLRA/Integrators/Matrix/FlowDistance.lean`, lines 143–150](../LeanDLRA/Integrators/Matrix/FlowDistance.lean#L143-L150):

```lean
theorem distLR_flow_le_exp_of_tube (hε : FactoredNormalBoundOn F r (tubeSet A a b ρ) ε)
    (hε₀ : 0 ≤ ε) (hFL : IsLipschitzOnTube F A a b ρ L) (hL : 0 ≤ L)
    (hFB : IsBoundedOnTube F A a b ρ B) (hB : 0 ≤ B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A a b ρ)) (hAc : ContinuousOn A (Icc a b))
    (ha : a ≤ t₀) (hb : t₁ ≤ b) (h01 : t₀ ≤ t₁) (hA : ODESolution F A t₀ t₁)
    (hΦ : ODESolution F Φ t₀ t₁) (hrank : (Φ t₀).rank ≤ r)
    (hsmall : ‖Φ t₀ - A t₀‖ + 3 * B * (t₁ - t₀) < ρ) :
    distLR r (Φ t₁) ≤ (t₁ - t₀) * ε * Real.exp (L * (t₁ - t₀))
```

`distLR_flow_le_exp` in [`LeanDLRA/Matrix/LowRankDistance.lean`, lines 1694–1698](../LeanDLRA/Matrix/LowRankDistance.lean#L1694-L1698):

```lean
theorem distLR_flow_le_exp (hF : IsLipschitzField F L) (hL : 0 ≤ L) (hB : IsBoundedField F B)
    (hε0 : 0 ≤ ε)
    (hε : MatrixBUG.FactoredNormalBound F r ε) {t₀ t₁ h : ℝ} (ht₁ : t₁ = t₀ + h) (hh : 0 ≤ h)
    (hA : ODESolution F A t₀ t₁) (hrank : (A t₀).rank ≤ r) :
    distLR r (A t₁) ≤ h * ε * Real.exp (L * h)
```

Both methods retract to the matrices of rank at most `r` after a step of the projected equation
`Y' = P(Y) F(t, Y)`, and the analysis needs a bound for the distance of the exact solution to
those matrices that has no term `h²`. The second theorem is the global form: `F` is
`L`-Lipschitz and bounded, the normal bound `ε` holds at every factored rank-`r` matrix, and the
solution starts at a matrix of rank at most `r`; then the distance after a step of size `h` is at
most `h ε e^{L h}`, with constant 1 in front of `h ε`. The first theorem is the form for a field
that is controlled on a tube around a reference solution only; it requires the margin
`‖Φ t₀ - A t₀‖ + 3 B (t₁ - t₀) < ρ`. The global theorem cannot be applied to the tube extension
of the field, so the first theorem proves its own statement by splitting the step into `N`
substeps and letting `N` tend to infinity (module docstring of
[`LeanDLRA/Integrators/Matrix/FlowDistance.lean`]
(../LeanDLRA/Integrators/Matrix/FlowDistance.lean)).

Source: Kieri and Vandereycken, Comput. Methods Appl. Math. 19 (2019), eq. (15) (proof of their
Theorem 2), as cited in the docstring; there it is obtained from the solution of the projected
equation, which the two theorems do not use.

`distLR_flow_le_sharp` in [`LeanDLRA/Matrix/LowRankDistanceFlow.lean`, lines 72–76](../LeanDLRA/Matrix/LowRankDistanceFlow.lean#L72-L76):

```lean
theorem distLR_flow_le_sharp (hF : IsLipschitzField F L) (hL : 0 ≤ L) (hB : IsBoundedField F B)
    (hc : ∀ Y, Continuous fun t => F t Y) (hε0 : 0 ≤ ε) (hε : MatrixBUG.FactoredNormalBound F r ε)
    (hA : ODESolution F A t₀ t₁) :
    ∀ t ∈ Icc t₀ t₁, distLR r (A t) ≤
      Real.exp (L * (t - t₀)) * distLR r (A t₀) + ε * (t - t₀) * Real.exp (L * (t - t₀))
```

The same distance along an exact solution `A` on `[t₀, t₁]` for a start value of any rank:
`distLR r (A t) ≤ e^{L (t - t₀)} distLR r (A t₀) + ε (t - t₀) e^{L (t - t₀)}`, with the constant
one in front of `ε`. The field is `L`-Lipschitz, bounded, continuous in time and has the normal
bound `ε` at the factored matrices of rank `r`. The module docstring says that the bound itself is
`distLR_flow_le_exp_mul_add` in `LeanDLRA/Matrix/LowRankDistance.lean` and that this file keeps
the recorded form of the statement; for a start of rank at most `r` it gives
`h ε e^{L h}` after time `h`, which is `distLR_flow_le_exp`. That the constant one cannot be
lowered is not proved there; the docstring names a constant field for which the library
certifies a lower bound `t / 3`.

`MatrixProjEuler.stepRel` in [`LeanDLRA/Integrators/Matrix/ProjectedEuler.lean`, lines 114–116](../LeanDLRA/Integrators/Matrix/ProjectedEuler.lean#L114-L116):

```lean
def stepRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (r : ℕ) (κ : ℝ) : StepRel (Matrix m n ℝ) :=
  fun t₀ t₁ Y₀ Y₁ => ∃ X : Matrix m n ℝ, tangentRel F r t₀ t₁ Y₀ X ∧ Y₁.rank ≤ r ∧
    ‖Y₁ - X‖ ≤ κ * distLR r X
```

`MatrixProjEuler.stepRel.hasLocalError_of_tube` in [`LeanDLRA/Integrators/Matrix/ProjectedEuler.lean`, lines 268–277](../LeanDLRA/Integrators/Matrix/ProjectedEuler.lean#L268-L277):

```lean
theorem stepRel.hasLocalError_of_tube (h : stepRel F r κ t₀ t₁ Y₀ Y₁) (hκ : 0 ≤ κ)
    (hε : FactoredNormalBoundOn F r (tubeSet A a b ρ) ε) (hε₀ : 0 ≤ ε)
    (hFL : IsLipschitzOnTube F A a b ρ L) (hL : 0 ≤ L) (hFB : IsBoundedOnTube F A a b ρ B)
    (hB : 0 ≤ B) (hc : ContinuousOn (Function.uncurry F) (tubeSet A a b ρ))
    (hAc : ContinuousOn A (Icc a b)) (ha : a ≤ t₀) (hb : t₁ ≤ b) (h01 : t₀ ≤ t₁)
    (hA : ODESolution F A t₀ t₁)
    (hFt : ∀ t ∈ Ico t₀ t₁, ‖F t Y₀ - F t₀ Y₀‖ ≤ Lt * (t - t₀))
    (hsmall : ‖Y₀ - A t₀‖ + 2 * B * (t₁ - t₀) < ρ) :
    HasLocalError F t₀ t₁ Y₀ Y₁ ((t₁ - t₀) *
      ((10 * κ * L * B + (1 + κ) * (L * B + Lt) / 2) * (t₁ - t₀) + (1 + 2 * κ) * ε))
```

`MatrixProjEuler.exists_run_norm_sub_le` in [`LeanDLRA/Integrators/Matrix/ProjectedEuler.lean`, lines 418–433](../LeanDLRA/Integrators/Matrix/ProjectedEuler.lean#L418-L433):

```lean
theorem exists_run_norm_sub_le
    (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hε : FactoredNormalBoundOn F r (tubeSet A t₀ (t₀ + N * h) ρ) ε) (hε₀ : 0 ≤ ε)
    (hLt : 0 ≤ Lt)
    (hFt : ∀ s t x, s ≤ t → (s, x) ∈ tubeSet A t₀ (t₀ + N * h) ρ →
      (t, x) ∈ tubeSet A t₀ (t₀ + N * h) ρ → ‖F t x - F s x‖ ≤ Lt * (t - s))
    (hκ : 1 ≤ κ) (hh : 0 ≤ h) (hNT : N * h ≤ T)
    (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n)
    {Y₀ : Matrix m n ℝ} (hY₀ : Y₀.rank ≤ r) (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : Real.exp (L * T) * δ + T * Real.exp (L * T) *
      ((10 * κ * L * B + (1 + κ) * (L * B + Lt) / 2) * h + (1 + 2 * κ) * ε) + 2 * B * h < ρ) :
    ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧ IsRun (stepRel F r κ) (uniformGrid t₀ h) N Y ∧
      ∀ n ≤ N, (Y n).rank ≤ r ∧ ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (L * T) * δ +
        T * Real.exp (L * T) *
          ((10 * κ * L * B + (1 + κ) * (L * B + Lt) / 2) * h + (1 + 2 * κ) * ε)
```

The projected Euler method `Y₁ = ℛ(Y₀ + (t₁ - t₀) P(Y₀) F(t₀, Y₀))` with a retraction `ℛ` to the
matrices of rank at most `r` that is `κ`-quasi-optimal (`‖ℛ(X) - X‖ ≤ κ dist(X, M_{≤ r})`;
`κ = 1` is the truncated singular value decomposition). The method is tube-local with margin
constant 0, since the step evaluates the field at the start value only
(`MatrixProjEuler.isTubeLocal_stepRel`). The local error is
`(t₁ - t₀) ((10 κ L B + (1 + κ) (L B + Lₜ) / 2) (t₁ - t₀) + (1 + 2 κ) ε)`. The run theorem has
the hypotheses of section 6.4: the tube, the normal bound `ε` at rank `r`, and the Lipschitz
condition `hFt` in time with constant `Lt`. Conclusion: a run from a start value of rank at most
`r` exists, its values have rank at most `r`, and

`‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} δ + T e^{L T} c` with
`c = (10 κ L B + (1 + κ) (L B + Lt) / 2) h + (1 + 2 κ) ε`.

For `κ = 1` the constant is that of section 6.4. The one-sided Lipschitz constant of the paper is
not used: the bound has `e^{L T}`. Neither a projected solution nor full rank of the numerical
values is assumed (module docstring).

Source: Kieri and Vandereycken, Comput. Methods Appl. Math. 19 (2019), §4, Lemma 3 and
Theorem 4, as cited in the docstrings.

`MatrixPRK.stepRel` in [`LeanDLRA/HighOrder/Defs.lean`, lines 172–180](../LeanDLRA/HighOrder/Defs.lean#L172-L180):

```lean
def stepRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (r : ℕ) (κ : ℝ) (a : Fin s → Fin s → ℝ)
    (b c : Fin s → ℝ) : StepRel (Matrix m n ℝ) :=
  fun t₀ t₁ Y₀ Y₁ => ∃ (U : Fin s → Matrix m (Fin r) ℝ) (S : Fin s → Matrix (Fin r) (Fin r) ℝ)
    (V : Fin s → Matrix n (Fin r) ℝ), (∀ j, (U j)ᵀ * U j = 1 ∧ (V j)ᵀ * V j = 1) ∧
    (∀ j, ‖U j * S j * (V j)ᵀ - stageSum F c t₀ (t₁ - t₀) Y₀ (a j) U S V‖ ≤
      κ * distLR r (stageSum F c t₀ (t₁ - t₀) Y₀ (a j) U S V)) ∧
    Y₁.rank ≤ r ∧
    ‖Y₁ - stageSum F c t₀ (t₁ - t₀) Y₀ b U S V‖ ≤
      κ * distLR r (stageSum F c t₀ (t₁ - t₀) Y₀ b U S V)
```

`MatrixPRK.exists_run_norm_sub_le` in [`LeanDLRA/Integrators/Matrix/ProjectedRK.lean`, lines 531–556](../LeanDLRA/Integrators/Matrix/ProjectedRK.lean#L531-L556):

```lean
theorem exists_run_norm_sub_le
    (ha : ∀ i j, i ≤ j → a i j = 0) (hc : ∀ j, 0 ≤ c j ∧ c j ≤ 1)
    (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hcont : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hε : FactoredNormalBoundOn F r (tubeSet A t₀ (t₀ + N * h) ρ) ε) (hε₀ : 0 ≤ ε)
    (hκ : 1 ≤ κ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hNT : N * h ≤ T)
    (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n) (hK : 0 ≤ K)
    {q : Fin s → ℕ} {q₂ p q' : ℕ} (hq : ∀ j : Fin s, 0 < j.val → q₂ ≤ q j) (hqp : q' ≤ p)
    (hqb : ∀ j : Fin s, 0 < j.val → b j ≠ 0 → q' ≤ min (q j) (q₂ + 1) + 1)
    (hRK : ∀ k < N, ∀ Z₀ : Matrix m n ℝ, Z₀.rank ≤ r →
      ‖Z₀ - A (t₀ + k * h)‖ ≤ Real.exp (L * T) * δ + T * Real.exp (L * T) *
        (localErrorConst a b L κ * (ε + ε * Real.exp (L * h) + K * h ^ q')) →
      ∀ (Zt : Fin s → Matrix m n ℝ) (zt : Matrix m n ℝ),
      IsGalerkinRKStep F a b c (fun _ => 1) 1 (t₀ + k * h) h Z₀ Zt zt →
      ∀ Φ : ℝ → Matrix m n ℝ, ODESolution F Φ (t₀ + k * h) (t₀ + (k + 1) * h) →
        Φ (t₀ + k * h) = Z₀ →
        (∀ j : Fin s, 0 < j.val → ‖Zt j - Φ (t₀ + k * h + c j * h)‖ ≤ K * h ^ (q j + 1)) ∧
        ‖zt - Φ (t₀ + (k + 1) * h)‖ ≤ K * h ^ (p + 1))
    {Y₀ : Matrix m n ℝ} (hY₀ : Y₀.rank ≤ r) (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : Real.exp (L * T) * δ + T * Real.exp (L * T) *
      (localErrorConst a b L κ * (ε + ε * Real.exp (L * h) + K * h ^ q')) +
        ((1 + κ) * tabWeight a b + 3) * B * h < ρ) :
    ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧ IsRun (stepRel F r κ a b c) (uniformGrid t₀ h) N Y ∧
      ∀ k ≤ N, (Y k).rank ≤ r ∧ ‖Y k - A (t₀ + k * h)‖ ≤ Real.exp (L * T) * δ +
        T * Real.exp (L * T) *
          (localErrorConst a b L κ * (ε + ε * Real.exp (L * h) + K * h ^ q'))
```

`ProjectedRK.norm_sub_le_of_stages` in [`LeanDLRA/HighOrder/ProjectedRK.lean`, lines 326–339](../LeanDLRA/HighOrder/ProjectedRK.lean#L326-L339):

```lean
theorem norm_sub_le_of_stages (ha : ∀ i j, i ≤ j → a i j = 0) (hκ : 0 ≤ κ) (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (hg : 0 ≤ g) (hK : 0 ≤ K) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hy : y ∈ ℳ)
    (hZ : ∀ j, Z j = y + h • ∑ l, a j l • e l)
    (hη : ∀ j, ∀ z ∈ ℳ, ‖η j - Z j‖ ≤ κ * ‖z - Z j‖)
    (he : ∀ j, ‖e j - Fη j‖ ≤ ε) (hLip : ∀ j, ‖Fη j - FZt j‖ ≤ L * ‖η j - Zt j‖)
    (hZt : ∀ j, Zt j = y + h • ∑ l, a j l • FZt l) {q : Fin s → ℕ} {q₂ p q' : ℕ}
    (hq : ∀ j : Fin s, 0 < j.val → q₂ ≤ q j)
    (hw : ∀ j : Fin s, 0 < j.val → ‖Zt j - w j‖ ≤ K * h ^ (q j + 1))
    (hM : ∀ j : Fin s, 0 < j.val → ∃ z ∈ ℳ, ‖z - w j‖ ≤ h * g) {y₁ zt wf : E}
    (hy₁ : ∀ z ∈ ℳ, ‖y₁ - (y + h • ∑ j, b j • e j)‖ ≤ κ * ‖z - (y + h • ∑ j, b j • e j)‖)
    (hzt : zt = y + h • ∑ j, b j • FZt j) (hp : ‖zt - wf‖ ≤ K * h ^ (p + 1))
    (hMf : ∃ z ∈ ℳ, ‖z - wf‖ ≤ h * g) (hqp : q' ≤ p)
    (hqb : ∀ j : Fin s, 0 < j.val → b j ≠ 0 → q' ≤ min (q j) (q₂ + 1) + 1) :
    ‖y₁ - wf‖ ≤ h * (localErrorConst a b L κ * (ε + g + K * h ^ q'))
```

The projected Runge–Kutta method with an explicit tableau `(a, b, c)` of `s` stages: every stage
and the result are a retraction of the start value plus `h` times a combination of projected
stage derivatives. The local error is analyzed in the abstract setting of
[`LeanDLRA/HighOrder/ProjectedRK.lean`](../LeanDLRA/HighOrder/ProjectedRK.lean) (the second
theorem above, `‖y₁ - w_f‖ ≤ h · localErrorConst a b L κ · (ε + g + K h^{q'})`) and for matrices
in [`LeanDLRA/Integrators/Matrix/ProjectedRK.lean`]
(../LeanDLRA/Integrators/Matrix/ProjectedRK.lean).
The matrix method is tube-local with margin constant `(1 + κ) α + 1`, `α = tabWeight a b`
(`MatrixPRK.isTubeLocal_stepRel`). The run theorem has the hypotheses of the projected Euler
theorem and in addition a hypothesis `hRK` on the classical scheme: from every start value of
rank at most `r` near `A`, the classical Runge–Kutta step of `F` has local error `K h^{p+1}` and
stage errors `K h^{q_j+1}`. These orders are hypotheses, because the core has no order theory of
Runge–Kutta methods; the theorem is weaker than the run theorems of the other integrators, whose
local errors are proved from the hypotheses on `F`. Conclusion: a run exists, has rank at most
`r`, and

`‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} δ + T e^{L T} C (ε + ε e^{L h} + K h^{q'})`,
`C = localErrorConst a b L κ`,

for every admissible exponent `q'` (`ProjectedRK.admissible_min_q₂`,
`ProjectedRK.admissible_of_b₂_eq_zero` give the exponent of the paper). The step size is at most
1. The constants are those of the proof and are not optimized. A projected Heun method serves as
the non-vacuity example.

Source: Kieri and Vandereycken, Comput. Methods Appl. Math. 19 (2019), §5, Lemma 7 and
Theorem 6, as cited in the docstrings.

### 6.9 A field with a two-sided term: a leak bound for one rank-adaptive step

`AugmentationRank.error_le_of_twoSided` in [`LeanDLRA/Research/TwoSidedLeak.lean`, lines 660–707](../LeanDLRA/Research/TwoSidedLeak.lean#L660-L707):

```lean
theorem error_le_of_twoSided [DecidableEq m] [DecidableEq n] {k k' : Type*} [Fintype k]
    [Fintype k'] [DecidableEq k]
    [DecidableEq k'] {Ua : Matrix m k ℝ} {Va : Matrix n k' ℝ} {K : ℝ → Matrix m (Fin r) ℝ}
    {Lf : ℝ → Matrix n (Fin r) ℝ} {Sa : ℝ → Matrix k k' ℝ} {Y₁ : Matrix m n ℝ} {ϑ L h : ℝ}
    (hFS : ∀ t Y, F t Y = 𝒜 * Y + Y * ℬ + C * Y * D) (hF : IsLipschitzField F L) (hL : 0 ≤ L)
    (ht₁ : t₁ = t₀ + h) (hh : 0 ≤ h)
    (hs : IsRankAdaptiveStep F ϑ t₀ t₁ U₀ S₀ V₀ Ua Va K Lf Sa Y₁)
    {A : ℝ → Matrix m n ℝ} (hA : ODESolution F A t₀ t₁) (hA₀ : A t₀ = U₀ * S₀ * V₀ᵀ)
    {P : ℝ → Matrix (Fin r) n ℝ}
    (hP : ODESolution (fun _ X => X * ℬ - V₀ᵀ * ℬ * V₀ * X) P t₀ t₁) (hP₀ : P t₀ = V₀ᵀ)
    {Z : ℝ → Matrix (Fin r) n ℝ}
    (hZ : ODESolution
      (fun t X => X * ℬ - U₀ᵀ * (C * K t * (V₀ᵀ * D * V₀ * P t - P t * D))) Z t₀ t₁)
    (hZ₀ : Z t₀ = 0) {Q : ℝ → Matrix m (Fin r) ℝ}
    (hQ : ODESolution (fun _ X => 𝒜 * X - X * (U₀ᵀ * 𝒜 * U₀)) Q t₀ t₁) (hQ₀ : Q t₀ = U₀)
    {Zr : ℝ → Matrix m (Fin r) ℝ}
    (hZr : ODESolution
      (fun t X => 𝒜 * X - (Q t * (U₀ᵀ * C * U₀) - C * Q t) * (Lf t)ᵀ * D * V₀) Zr t₀ t₁)
    (hZr₀ : Zr t₀ = 0) {a₂ : ℝ → Matrix m n ℝ} {M₂ : ℝ}
    (ha : ContinuousOn (fun t => F t (A t)) (Icc t₀ t₁))
    (ha' : ∀ s ∈ Ico t₀ t₁, HasDerivWithinAt (fun t => F t (A t)) (a₂ s) (Ici s) s)
    (hM₂ : ∀ s ∈ Ico t₀ t₁, ‖a₂ s‖ ≤ M₂) {a b c δ σ κ κ₂ π ε₀ νC νD ℓC ℓD Γ₁ Γ₂ θ : ℝ}
    (h𝒜 : ‖𝒜‖ ≤ a) (hℬ : ‖ℬ‖ ≤ b) (hC : ‖C‖ ≤ c) (hD : ‖D‖ ≤ δ) (hσ : ‖S₀‖ ≤ σ)
    (hκ : 0 ≤ κ) (hκ₂ : 0 ≤ κ₂) (hπ : 0 ≤ π)
    (hK₁ : ∀ t ∈ Icc t₀ t₁, ‖K t - U₀ * S₀‖ ≤ κ * (t - t₀))
    (hK₂ : ∀ t ∈ Icc t₀ t₁,
      ‖K t - U₀ * S₀ - (t - t₀) • kField V₀ F t₀ (U₀ * S₀)‖ ≤ κ₂ * (t - t₀) ^ 2)
    (hL₁ : ∀ t ∈ Icc t₀ t₁, ‖Lf t - V₀ * S₀ᵀ‖ ≤ κ * (t - t₀))
    (hL₂ : ∀ t ∈ Icc t₀ t₁,
      ‖Lf t - V₀ * S₀ᵀ - (t - t₀) • lField U₀ F t₀ (V₀ * S₀ᵀ)‖ ≤ κ₂ * (t - t₀) ^ 2)
    (hPπ : ∀ t ∈ Icc t₀ t₁, ‖P t - V₀ᵀ‖ ≤ π * (t - t₀))
    (hQπ : ∀ t ∈ Icc t₀ t₁, ‖Q t - U₀‖ ≤ π * (t - t₀))
    (hε₀ : ‖(1 - U₀ * U₀ᵀ) * F t₀ (U₀ * S₀ * V₀ᵀ) * (1 - V₀ * V₀ᵀ)‖ ≤ ε₀)
    (hνC : ‖(1 - U₀ * U₀ᵀ) * C * U₀ * S₀‖ ≤ νC)
    (hνD : ‖S₀ * V₀ᵀ * D * (1 - V₀ * V₀ᵀ)‖ ≤ νD)
    (hℓC : ‖(1 - U₀ * U₀ᵀ) * C * U₀‖ ≤ ℓC) (hℓD : ‖V₀ᵀ * D * (1 - V₀ * V₀ᵀ)‖ ≤ ℓD)
    (hΓ₁ : 2 * δ * π + c * δ ^ 2 + c * a + (a + c * δ) * c * Real.exp (b * h) + κ ≤ Γ₁)
    (hΓ₂ : 2 * c * δ * π * κ + 2 * c * δ * π * σ * (a + c * δ) + c * κ₂ * δ
      + (a + c * δ) * Real.exp (b * h) * (2 * c * σ * δ * π + c * κ * δ)
      + h * (2 * c * κ₂ * δ * π + (a + c * δ) * Real.exp (b * h) * (2 * c * κ * δ * π))
        ≤ Γ₂)
    (hΓ₁' : 2 * c * π + δ * c ^ 2 + δ * b + (b + δ * c) * δ * Real.exp (a * h) + κ ≤ Γ₁)
    (hΓ₂' : 2 * δ * c * π * κ + 2 * δ * c * π * σ * (b + δ * c) + δ * κ₂ * c
      + (b + δ * c) * Real.exp (a * h) * (2 * δ * σ * c * π + δ * κ * c)
      + h * (2 * δ * κ₂ * c * π + (b + δ * c) * Real.exp (a * h) * (2 * δ * κ * c * π))
        ≤ Γ₂)
    (hθ : θ = 2 * (h * Real.exp (L * h) * (ε₀ + h * Γ₁ * (νC + νD + ℓC * ℓD) + h ^ 2 * Γ₂))) :
    ‖Y₁ - A t₁‖ ≤ (Real.exp (L * h) - 1) * (θ + M₂ * h ^ 2) + θ + ϑ
```

The field is `F(Y) = 𝒜 Y + Y ℬ + C Y D` with constant coefficients, and one step of the
rank-adaptive BUG integrator starts at `Y₀ = U₀ S₀ V₀ᵀ`. For `C = 0` the Galerkin space of the
step contains the exact solution (`AugmentationRank.capture_of_sylvester`). A two-sided term
destroys this unless `C` maps the range of `U₀` into itself and `D` maps the row space of `V₀`
into itself. The amount by which it does not is measured by the leaks
`ν_C = ‖(1 - U₀ U₀ᵀ) C U₀ S₀‖`,
`ν_D = ‖S₀ V₀ᵀ D (1 - V₀ V₀ᵀ)‖` and the unweighted `ℓ_C = ‖(1 - U₀ U₀ᵀ) C U₀‖`,
`ℓ_D = ‖V₀ᵀ D (1 - V₀ V₀ᵀ)‖`. The theorem bounds the error of one step with truncation tolerance
`ϑ` by

`(e^{L h} - 1) (θ + M₂ h²) + θ + ϑ`, `θ = 2 h e^{L h} (ε₀ + h Γ₁ (ν_C + ν_D + ℓ_C ℓ_D) + h² Γ₂)`,

where `ε₀` bounds the normal component of `F` at the start, `M₂` bounds the derivative of
`t ↦ F(t, A(t))`, and `Γ₁`, `Γ₂` depend on bounds of the coefficients, of `‖S₀‖` and of the
increments of the substep solutions; no singular value enters. So the local error is of order
`h³` if `ε₀ = 0` and the leaks are `O(h)`, and of order `h²` otherwise. The statement is a
sufficient condition for local order three; it does not characterize it, and the bound is not
sharp in every case (the module docstring gives a case with a vanishing leak of `D` where the
capture is exact while the bound keeps a term `h² ν_C`). The auxiliary flows of the Sylvester
case (`P`, `Z`, `Q`, `Zr`) and the bounds on the increments of the K- and L-step solutions are
hypotheses; for `P` and `Q` existence with continuous coefficients is shown in section 6.10
(`exists_rightFactor_of_sylvester`), as the module docstring of this file says; the existence
of the corrections `Z`, `Zr` is not formalised. The theorem is a bound for one step: it gives no
global error. The file ends with a step on `2 × 2` matrices for which the leak of `C` is 1 and
the hypotheses hold (`AugmentationRank.isRankAdaptiveStep_leakLeft`,
`AugmentationRank.leak_leakLeft`).

Source: the module docstring cites [CerutiKuschLubich2022] and [CerutiEtAl2024b, Sec. 5.2].

`AugmentationRank.error_le_of_twoSided_of_leaks_eq_zero` in [`LeanDLRA/Research/TwoSidedPadded.lean`, lines 128–173](../LeanDLRA/Research/TwoSidedPadded.lean#L128-L173):

```lean
theorem error_le_of_twoSided_of_leaks_eq_zero [DecidableEq m] [DecidableEq n] {k k' : Type*}
    [Fintype k] [Fintype k'] [DecidableEq k] [DecidableEq k'] {Ua : Matrix m k ℝ}
    {Va : Matrix n k' ℝ} {K : ℝ → Matrix m (Fin r) ℝ} {Lf : ℝ → Matrix n (Fin r) ℝ}
    {Sa : ℝ → Matrix k k' ℝ} {Y₁ : Matrix m n ℝ} {ϑ L h : ℝ}
    (hFS : ∀ t Y, F t Y = 𝒜 * Y + Y * ℬ + C * Y * D) (hF : IsLipschitzField F L) (hL : 0 ≤ L)
    (ht₁ : t₁ = t₀ + h) (hh : 0 ≤ h)
    (hs : IsRankAdaptiveStep F ϑ t₀ t₁ U₀ S₀ V₀ Ua Va K Lf Sa Y₁)
    {A : ℝ → Matrix m n ℝ} (hA : ODESolution F A t₀ t₁) (hA₀ : A t₀ = U₀ * S₀ * V₀ᵀ)
    {P : ℝ → Matrix (Fin r) n ℝ}
    (hP : ODESolution (fun _ X => X * ℬ - V₀ᵀ * ℬ * V₀ * X) P t₀ t₁) (hP₀ : P t₀ = V₀ᵀ)
    {Z : ℝ → Matrix (Fin r) n ℝ}
    (hZ : ODESolution
      (fun t X => X * ℬ - U₀ᵀ * (C * K t * (V₀ᵀ * D * V₀ * P t - P t * D))) Z t₀ t₁)
    (hZ₀ : Z t₀ = 0) {Q : ℝ → Matrix m (Fin r) ℝ}
    (hQ : ODESolution (fun _ X => 𝒜 * X - X * (U₀ᵀ * 𝒜 * U₀)) Q t₀ t₁) (hQ₀ : Q t₀ = U₀)
    {Zr : ℝ → Matrix m (Fin r) ℝ}
    (hZr : ODESolution
      (fun t X => 𝒜 * X - (Q t * (U₀ᵀ * C * U₀) - C * Q t) * (Lf t)ᵀ * D * V₀) Zr t₀ t₁)
    (hZr₀ : Zr t₀ = 0) {a₂ : ℝ → Matrix m n ℝ} {M₂ : ℝ}
    (ha : ContinuousOn (fun t => F t (A t)) (Icc t₀ t₁))
    (ha' : ∀ s ∈ Ico t₀ t₁, HasDerivWithinAt (fun t => F t (A t)) (a₂ s) (Ici s) s)
    (hM₂ : ∀ s ∈ Ico t₀ t₁, ‖a₂ s‖ ≤ M₂) {a b c δ σ κ κ₂ π ℓC ℓD Γ₁ Γ₂ θ : ℝ}
    (h𝒜 : ‖𝒜‖ ≤ a) (hℬ : ‖ℬ‖ ≤ b) (hC : ‖C‖ ≤ c) (hD : ‖D‖ ≤ δ) (hσ : ‖S₀‖ ≤ σ)
    (hκ : 0 ≤ κ) (hκ₂ : 0 ≤ κ₂) (hπ : 0 ≤ π)
    (hK₁ : ∀ t ∈ Icc t₀ t₁, ‖K t - U₀ * S₀‖ ≤ κ * (t - t₀))
    (hK₂ : ∀ t ∈ Icc t₀ t₁,
      ‖K t - U₀ * S₀ - (t - t₀) • kField V₀ F t₀ (U₀ * S₀)‖ ≤ κ₂ * (t - t₀) ^ 2)
    (hL₁ : ∀ t ∈ Icc t₀ t₁, ‖Lf t - V₀ * S₀ᵀ‖ ≤ κ * (t - t₀))
    (hL₂ : ∀ t ∈ Icc t₀ t₁,
      ‖Lf t - V₀ * S₀ᵀ - (t - t₀) • lField U₀ F t₀ (V₀ * S₀ᵀ)‖ ≤ κ₂ * (t - t₀) ^ 2)
    (hPπ : ∀ t ∈ Icc t₀ t₁, ‖P t - V₀ᵀ‖ ≤ π * (t - t₀))
    (hQπ : ∀ t ∈ Icc t₀ t₁, ‖Q t - U₀‖ ≤ π * (t - t₀))
    (hνC : (1 - U₀ * U₀ᵀ) * C * U₀ * S₀ = 0) (hνD : S₀ * V₀ᵀ * D * (1 - V₀ * V₀ᵀ) = 0)
    (hℓC : ‖(1 - U₀ * U₀ᵀ) * C * U₀‖ ≤ ℓC) (hℓD : ‖V₀ᵀ * D * (1 - V₀ * V₀ᵀ)‖ ≤ ℓD)
    (hΓ₁ : 2 * δ * π + c * δ ^ 2 + c * a + (a + c * δ) * c * Real.exp (b * h) + κ ≤ Γ₁)
    (hΓ₂ : 2 * c * δ * π * κ + 2 * c * δ * π * σ * (a + c * δ) + c * κ₂ * δ
      + (a + c * δ) * Real.exp (b * h) * (2 * c * σ * δ * π + c * κ * δ)
      + h * (2 * c * κ₂ * δ * π + (a + c * δ) * Real.exp (b * h) * (2 * c * κ * δ * π))
        ≤ Γ₂)
    (hΓ₁' : 2 * c * π + δ * c ^ 2 + δ * b + (b + δ * c) * δ * Real.exp (a * h) + κ ≤ Γ₁)
    (hΓ₂' : 2 * δ * c * π * κ + 2 * δ * c * π * σ * (b + δ * c) + δ * κ₂ * c
      + (b + δ * c) * Real.exp (a * h) * (2 * δ * σ * c * π + δ * κ * c)
      + h * (2 * δ * κ₂ * c * π + (b + δ * c) * Real.exp (a * h) * (2 * δ * κ * c * π))
        ≤ Γ₂)
    (hθ : θ = 2 * (h * Real.exp (L * h) * (h * Γ₁ * (ℓC * ℓD) + h ^ 2 * Γ₂))) :
    ‖Y₁ - A t₁‖ ≤ (Real.exp (L * h) - 1) * (θ + M₂ * h ^ 2) + θ + ϑ
```

**Padded start.** The same matrix `Y₀ = U₀ S₀ V₀ᵀ` can be written in bases `Ũ`, `Ṽ` whose ranges
contain those of `U₀`, `C U₀` and of `V₀`, `Dᵀ V₀`, with the coefficient matrix
`S̃ = Ũᵀ U₀ S₀ V₀ᵀ Ṽ`, the old coefficients padded with zeros
(`AugmentationRank.mul_paddedCoeff_mul_transpose_eq`: `Ũ S̃ Ṽᵀ = U₀ S₀ V₀ᵀ`). For the padded
factors the weighted leaks and the normal component at the start vanish
(`leftLeak_paddedCoeff_eq_zero`, `rightLeak_paddedCoeff_eq_zero`). The theorem above is the
local error of a rank-adaptive step whose start has vanishing weighted leaks:

`‖Y₁ - A(t₁)‖ ≤ (e^{L h} - 1) (θ + M₂ h²) + θ + ϑ`, `θ = 2 h e^{L h} (h Γ₁ ℓ_C ℓ_D + h² Γ₂)`.

What remains is the product `ℓ_C ℓ_D` of the unweighted leaks of the padded bases: the local error
is of order three in `h` only when that product is `O(h)`, which is a sufficient condition and
not a characterisation. The auxiliary flows and the increment bounds are hypotheses, as in
`error_le_of_twoSided`; the padded bases must have the same number of columns; no global error
is stated. The module docstring cites [CerutiKuschLubich2022] and Appelö and Cheng,
arXiv 2402.05347, Section 3.1 (bases merged with the column and row spaces of the field).

### 6.10 Fields of Sylvester type: the rank-adaptive step captures the solution

The files of this section treat the rank-adaptive BUG integrator (`MatrixBUG.IsRankAdaptiveStep`,
section 6.3) on fields `F(t, Y) = 𝒜(t) Y + Y ℬ(t)` on `m × n` matrices. The module docstrings
cite Ceruti, Kusch and Lubich, arXiv 2104.05247. Section 6.3 mentions the older statements
`AugmentationRank.capture_of_sylvester` and `AugmentationRank.error_le_of_sylvester`, which take
two auxiliary flows `P` and `Q` as hypotheses; the first file of this section shows that these
flows exist.

`AugmentationRank.exists_odeSolution_sylvester` in [`LeanDLRA/Research/SylvesterFlows.lean`, lines 67–71](../LeanDLRA/Research/SylvesterFlows.lean#L67-L71):

```lean
theorem exists_odeSolution_sylvester {C : ℝ → Matrix p p ℝ} {D : ℝ → Matrix q q ℝ} {t₀ t₁ : ℝ}
    (hC : ContinuousOn C (Icc t₀ t₁)) (hD : ContinuousOn D (Icc t₀ t₁)) (ht : t₀ ≤ t₁)
    (X₀ : Matrix p q ℝ) :
    ∃ X : ℝ → Matrix p q ℝ,
      ODESolution (fun t Y => C t * Y + Y * D t) X t₀ t₁ ∧ X t₀ = X₀
```

`AugmentationRank.capture_of_sylvester_of_continuousOn` in [`LeanDLRA/Research/SylvesterFlows.lean`, lines 170–175](../LeanDLRA/Research/SylvesterFlows.lean#L170-L175):

```lean
theorem capture_of_sylvester_of_continuousOn (hFS : ∀ t Y, F t Y = 𝒜 t * Y + Y * ℬ t)
    (hF : IsLipschitzField F L) (hL : 0 ≤ L) (h𝒜 : ContinuousOn 𝒜 (Icc t₀ t₁))
    (hℬ : ContinuousOn ℬ (Icc t₀ t₁))
    (hs : IsRankAdaptiveStep F ϑ t₀ t₁ U₀ S₀ V₀ Ua Va K Lf Sa Y₁) (ht : t₀ ≤ t₁)
    (hA : ODESolution F A t₀ t₁) (hA₀ : A t₀ = U₀ * S₀ * V₀ᵀ) :
    Ua * Uaᵀ * A t₁ = A t₁ ∧ A t₁ * Va * Vaᵀ = A t₁
```

`AugmentationRank.error_le_of_sylvester_of_continuousOn` in [`LeanDLRA/Research/SylvesterFlows.lean`, lines 190–198](../LeanDLRA/Research/SylvesterFlows.lean#L190-L198):

```lean
theorem error_le_of_sylvester_of_continuousOn {h : ℝ}
    (hFS : ∀ t Y, F t Y = 𝒜 t * Y + Y * ℬ t) (hF : IsLipschitzField F L) (hL : 0 ≤ L)
    (h𝒜 : ContinuousOn 𝒜 (Icc t₀ t₁)) (hℬ : ContinuousOn ℬ (Icc t₀ t₁)) (ht₁ : t₁ = t₀ + h)
    (hh : 0 ≤ h) (hs : IsRankAdaptiveStep F ϑ t₀ t₁ U₀ S₀ V₀ Ua Va K Lf Sa Y₁)
    (hA : ODESolution F A t₀ t₁) (hA₀ : A t₀ = U₀ * S₀ * V₀ᵀ) {a₂ : ℝ → Matrix m n ℝ} {M₂ : ℝ}
    (ha : ContinuousOn (fun t => F t (A t)) (Icc t₀ t₁))
    (ha' : ∀ s ∈ Ico t₀ t₁, HasDerivWithinAt (fun t => F t (A t)) (a₂ s) (Ici s) s)
    (hM₂ : ∀ s ∈ Ico t₀ t₁, ‖a₂ s‖ ≤ M₂) :
    ‖Y₁ - A t₁‖ ≤ (Real.exp (L * h) - 1) * (M₂ * h ^ 2) + ϑ
```

The linear equation `X' = C(t) X + X D(t)` with coefficients continuous on `[t₀, t₁]` has a
solution on `[t₀, t₁]` from every starting value. The proof extends the coefficients constantly
outside the interval; no matrix exponential is used and the coefficients may depend on time. It
gives the flows `P' = P ℬ - (V₀ᵀ ℬ V₀) P`, `P(t₀) = V₀ᵀ` and `Q' = 𝒜 Q - Q (U₀ᵀ 𝒜 U₀)`,
`Q(t₀) = U₀` (`exists_rightFactor_of_sylvester`, `exists_leftFactor_of_sylvester`). With them,
for continuous coefficients, the hypotheses on `P` and `Q` of the older statements disappear:
for a step started on the exact solution (`hA₀`), the Galerkin space of the step contains the
exact solution at the end of the step, `Ua Uaᵀ A(t₁) = A(t₁)` and `A(t₁) Va Vaᵀ = A(t₁)`, and the
local error is at most `(e^{L h} - 1) M₂ h² + ϑ`, where `M₂` bounds the derivative of
`t ↦ F(t, A(t))` and `ϑ` is the truncation tolerance. No singular value and no normal component
of the field enters.

`AugmentationRank.rankAdaptive_global_error_le_of_sylvester` in [`LeanDLRA/Research/SylvesterGlobal.lean`, lines 56–78](../LeanDLRA/Research/SylvesterGlobal.lean#L56-L78):

```lean
theorem rankAdaptive_global_error_le_of_sylvester (hFS : ∀ t Y, F t Y = 𝒜 t * Y + Y * ℬ t)
    (hF : IsLipschitzField F L) (hL : 0 ≤ L) {t₀ h : ℝ} (hh : 0 ≤ h) {N : ℕ}
    (h𝒜 : ContinuousOn 𝒜 (Icc t₀ (t₀ + N * h))) (hℬ : ContinuousOn ℬ (Icc t₀ (t₀ + N * h)))
    {A : ℝ → Matrix m n ℝ} (hA : ODESolution F A t₀ (t₀ + N * h)) {r ka kb : ℕ → ℕ}
    {U : (j : ℕ) → Matrix m (Fin (r j)) ℝ} {Sm : (j : ℕ) → Matrix (Fin (r j)) (Fin (r j)) ℝ}
    {V : (j : ℕ) → Matrix n (Fin (r j)) ℝ} {Ua : (j : ℕ) → Matrix m (Fin (ka j)) ℝ}
    {Va : (j : ℕ) → Matrix n (Fin (kb j)) ℝ} {K : (j : ℕ) → ℝ → Matrix m (Fin (r j)) ℝ}
    {Lf : (j : ℕ) → ℝ → Matrix n (Fin (r j)) ℝ}
    {Sa : (j : ℕ) → ℝ → Matrix (Fin (ka j)) (Fin (kb j)) ℝ} {Y : ℕ → Matrix m n ℝ}
    {Φ : ℕ → ℝ → Matrix m n ℝ} (hY : ∀ j < N, Y j = U j * Sm j * (V j)ᵀ)
    (hstep : ∀ j < N, IsRankAdaptiveStep F ϑ (t₀ + j * h) (t₀ + (j + 1) * h) (U j) (Sm j) (V j)
      (Ua j) (Va j) (K j) (Lf j) (Sa j) (Y (j + 1)))
    (hΦ : ∀ j < N, ODESolution F (Φ j) (t₀ + j * h) (t₀ + (j + 1) * h))
    (hΦ₀ : ∀ j < N, Φ j (t₀ + j * h) = Y j) {a₂ : ℕ → ℝ → Matrix m n ℝ} {M₂ : ℝ}
    (hM₂0 : 0 ≤ M₂)
    (ha : ∀ j < N, ContinuousOn (fun t => F t (Φ j t)) (Icc (t₀ + j * h) (t₀ + (j + 1) * h)))
    (ha' : ∀ j < N, ∀ s ∈ Ico (t₀ + j * h) (t₀ + (j + 1) * h),
      HasDerivWithinAt (fun t => F t (Φ j t)) (a₂ j s) (Ici s) s)
    (hM₂ : ∀ j < N, ∀ s ∈ Ico (t₀ + j * h) (t₀ + (j + 1) * h), ‖a₂ j s‖ ≤ M₂) {δ T : ℝ}
    (hδ : ‖Y 0 - A t₀‖ ≤ δ) :
    ∀ j ≤ N, (j : ℝ) * h ≤ T →
      ‖Y j - A (t₀ + j * h)‖
        ≤ Real.exp (L * T) * (δ + T * (L * Real.exp (L * h) * M₂ * h ^ 2) + j * ϑ)
```

The global error. `N` steps of the rank-adaptive BUG integrator with step size `h`, truncation
tolerance `ϑ` and ranks that may change from step to step; the exact solutions `Φ j` start at the
numerical values (`hΦ`, `hΦ₀`, the older form) and `M₂` bounds the derivative of
`t ↦ F(t, Φ j t)` along them. For `j h ≤ T`

`‖Y j - A (t₀ + j h)‖ ≤ e^{L T} (δ + T L e^{L h} M₂ h² + j ϑ)`,

with `δ` the initial error. So on these fields the integrator has global order two up to the
truncation term `j ϑ`, without a normal component and without a singular value in the bound. The
proof is Lady Windermere's fan with the local bound above.

`AugmentationRank.error_le_of_perturbedSylvester` in [`LeanDLRA/Research/PerturbedSylvester.lean`, lines 562–574](../LeanDLRA/Research/PerturbedSylvester.lean#L562-L574):

```lean
theorem error_le_of_perturbedSylvester {ϑ L g h : ℝ}
    (hFS : ∀ t Y, F t Y = 𝒜 * Y + Y * ℬ + G Y) (hG : ∀ X Y, ‖G X - G Y‖ ≤ g * ‖X - Y‖)
    (hg : 0 ≤ g) (hF : IsLipschitzField F L) (hL : 0 ≤ L) (ht₁ : t₁ = t₀ + h) (hh : 0 ≤ h)
    (hs : IsRankAdaptiveStep F ϑ t₀ t₁ U₀ S₀ V₀ Ua Va K Lf Sa Y₁)
    (hA : ODESolution F A t₀ t₁) (hA₀ : A t₀ = U₀ * S₀ * V₀ᵀ) {a₂ : ℝ → Matrix m n ℝ} {M₂ : ℝ}
    (ha : ContinuousOn (fun t => F t (A t)) (Icc t₀ t₁))
    (ha' : ∀ s ∈ Ico t₀ t₁, HasDerivWithinAt (fun t => F t (A t)) (a₂ s) (Ici s) s)
    (hM₂ : ∀ s ∈ Ico t₀ t₁, ‖a₂ s‖ ≤ M₂) {a b B γ₀ ε₀ θ : ℝ} (h𝒜 : ‖𝒜‖ ≤ a) (hℬ : ‖ℬ‖ ≤ b)
    (hBA : ∀ t ∈ Ico t₀ t₁, ‖F t (A t)‖ ≤ B) (hBK : ∀ t ∈ Ico t₀ t₁, ‖F t (K t * V₀ᵀ)‖ ≤ B)
    (hBL : ∀ t ∈ Ico t₀ t₁, ‖F t (U₀ * (Lf t)ᵀ)‖ ≤ B) (hγ₀ : ‖G (U₀ * S₀ * V₀ᵀ)‖ ≤ γ₀)
    (hε₀ : ‖(1 - U₀ * U₀ᵀ) * F t₀ (U₀ * S₀ * V₀ᵀ) * (1 - V₀ * V₀ᵀ)‖ ≤ ε₀)
    (hθ : θ = 2 * h * ε₀ + 4 * Real.exp (3 * (a + b) * h) * h ^ 2 * (g * B + (a + b) * γ₀)) :
    ‖Y₁ - A t₁‖ ≤ (Real.exp (L * h) - 1) * (θ + M₂ * h ^ 2) + θ + ϑ
```

A Lipschitz perturbation. The field is `F(Y) = 𝒜 Y + Y ℬ + G(Y)` with constant `𝒜`, `ℬ` and a
`g`-Lipschitz map `G`. With `a`, `b` bounds of `‖𝒜‖`, `‖ℬ‖`, `γ₀` a bound of `‖G(Y₀)‖`, `B` a
bound of `F` along the exact solution and the K- and L-step solutions, and `ε₀` a bound of the
normal component of `F` at the start, the capture defect of the Galerkin space is at most

`θ = 2 h ε₀ + 4 e^{3 (a + b) h} h² (g B + (a + b) γ₀)`

(`AugmentationRank.norm_sub_galerkinProj_le_of_perturbedSylvester`), and the theorem bounds the
error of the step by `(e^{L h} - 1) (θ + M₂ h²) + θ + ϑ`. So the local error is
`O(h ε₀ + (g B + (a + b) γ₀) h² + h³)`, and no singular value of `S₀` enters. The exponent
`3 (a + b) h` makes the bound useless for stiff coefficients (module docstring). Not shown: a
global error bound for this field; the bounds `hBA`, `hBK`, `hBL` of `F` along the solutions are
hypotheses of the statement.

`AugmentationRank.sq_div_le_error_of_rankOne_galerkin` in [`LeanDLRA/Research/RankOneGalerkinBarrier.lean`, lines 230–234](../LeanDLRA/Research/RankOneGalerkinBarrier.lean#L230-L234):

```lean
theorem sq_div_le_error_of_rankOne_galerkin (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {h : ℝ}
    (hh : 0 ≤ h) (hπ : h ≤ Real.pi) {YS : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : ODESolution (fun _ Y => galerkinProj U V (rotGen * Y)) YS 0 h)
    (hS₀ : YS 0 = galerkinProj U V rotStart) :
    h ^ 2 / Real.pi ^ 2 ≤ ‖YS h - rotSolution h‖
```

A lower bound for a Galerkin step in one fixed rank-one space. The field is `F(Y) = W Y` on `2 ×
2` matrices with the rotation generator `W = [[0, -1], [1, 0]]` and the start `Y₀ = e₁ e₁ᵀ` of
rank one with singular value one; the exact solution is `A(t) = (cos t, sin t)ᵀ e₁ᵀ`. For every
pair of orthonormal `u`, `v` the Galerkin solution `Ŷ' = u uᵀ (W Ŷ) v vᵀ` started at `u uᵀ Y₀ v
vᵀ` does not move (`AugmentationRank.galerkin_eq_start_of_rankOne`, because `uᵀ W u = 0`), and its
error at time `h` is at least `(1 - cos h) / 2` (`AugmentationRank.error_ge_of_rankOne_galerkin`)
and at least `h² / π²` for `0 ≤ h ≤ π`. The local error of every such step is therefore of size at
least `h²`: a method of local order three at rank `r` cannot be a Galerkin step in one fixed space
of rank `r`. The rank-adaptive integrator, which uses a space of rank `2 r`, is exact up to
`O(h³)` on this field (`AugmentationRank.error_le_of_sylvester`). The bound is not the smallest
error over `u`, `v` (module docstring); it concerns this one field and the Galerkin step with a
fixed space, not other methods of rank `r`.

## 7. Stiff problems and the primal–dual error representation

A problem is called stiff here if the Lipschitz constant `L` of the field is large while its
one-sided Lipschitz constant `ℓ` is moderate or negative:

`IsOneSidedLipschitzField` in [`LeanDLRA/Analysis/Defs.lean`, lines 126–127](../LeanDLRA/Analysis/Defs.lean#L126-L127):

```lean
def IsOneSidedLipschitzField (F : ℝ → E → E) (ℓ : ℝ) : Prop :=
  ∀ t x y, ⟪F t x - F t y, x - y⟫ ≤ ℓ * ‖x - y‖ ^ 2
```

### 7.1 The implicit BUG integrator

`IsImplicitBUGStep` in [`LeanDLRA/Stiff/Defs.lean`, lines 190–204](../LeanDLRA/Stiff/Defs.lean#L190-L204):

```lean
structure IsImplicitBUGStep (F : ℝ → E → E) (ε τ ϑ : ℝ) (P₀ Q₀ P₁ Q₁ : E →L[ℝ] E)
    (t₁ h : ℝ) (Y₀ YK YL xS Y₁ : E) : Prop where
  hP₀ : IsOrthProj P₀
  hQ₀ : IsOrthProj Q₀
  hP₁ : IsOrthProj P₁
  hQ₁ : IsOrthProj Q₁
  comm : ∀ x, P₁ (Q₁ x) = Q₁ (P₁ x)
  kstep : YK = Y₀ + h • Q₀ (F t₁ YK)
  lstep : YL = Y₀ + h • P₀ (F t₁ YL)
  kcap : ‖(1 - P₁) YK‖ ≤ τ
  lcap : ‖(1 - Q₁) YL‖ ≤ τ
  knormal : ‖(1 - P₁) ((1 - Q₀) (F t₁ YK))‖ ≤ ε
  lnormal : ‖(1 - Q₁) ((1 - P₀) (F t₁ YL))‖ ≤ ε
  sstep : xS = (P₁ * Q₁) (Y₀ + h • F t₁ xS)
  trunc : ‖Y₁ - xS‖ ≤ ϑ
```

One step of the BUG integrator with backward Euler substeps, in projector form on a general
state space: implicit K-step and L-step (`kstep`, `lstep`), new projectors `P₁`, `Q₁` that
capture their results up to a tolerance `τ` (`kcap`, `lcap`), bounds `ε` for the normal
components at these results, an implicit Galerkin step (`sstep`) and a truncation with tolerance
`ϑ` (`trunc`).

`implicitBUG_wellPosed` in [`LeanDLRA/Stiff/ImplicitSolvability.lean`, lines 1552–1559](../LeanDLRA/Stiff/ImplicitSolvability.lean#L1552-L1559):

```lean
theorem implicitBUG_wellPosed [CompleteSpace E] {F : ℝ → E → E} {ℓ L h : ℝ}
    (hF : IsOneSidedLipschitzField F ℓ) (hL : IsLipschitzField F L) (hh : 0 ≤ h)
    (hhℓ : h * ℓ < 1) (t : ℝ) {P₀ Q₀ P₁ Q₁ : E →L[ℝ] E} (hP₀ : IsOrthProj P₀)
    (hQ₀ : IsOrthProj Q₀) (hP₁ : IsOrthProj P₁) (hQ₁ : IsOrthProj Q₁)
    (hc : ∀ x, P₁ (Q₁ x) = Q₁ (P₁ x)) (hF0 : ∀ y, ⟪F t y, y⟫ ≤ ℓ * ‖y‖ ^ 2) (Y₀ : E) :
    (∃! YK, YK = Q₀ (Y₀ + h • F t YK)) ∧ (∃! YL, YL = P₀ (Y₀ + h • F t YL)) ∧
      (∃! YS, YS = (P₁ * Q₁) ((P₁ * Q₁) Y₀ + h • F t YS)) ∧
      ∀ YS, YS = (P₁ * Q₁) ((P₁ * Q₁) Y₀ + h • F t YS) → (1 - h * ℓ) * ‖YS‖ ≤ ‖Y₀‖
```

Solvability of the substeps. Let the field be one-sided Lipschitz with constant `ℓ` and Lipschitz
(with any constant), and let `h ≥ 0` with `h * ℓ < 1`. Then each of the three implicit equations
of a step has exactly one solution, for any orthogonal projectors, and under the additional
hypothesis `hF0` (`⟪F t y, y⟫ ≤ ℓ * ‖y‖²`) the solution `YS` of the Galerkin equation satisfies
`(1 - h * ℓ) * ‖YS‖ ≤ ‖Y₀‖`. The condition on the step size involves `ℓ` and not `L`; for
`ℓ ≤ 0` every step size is allowed. The space has to be complete.

`implicitBUG_global_error_le` in [`LeanDLRA/Stiff/ImplicitBUG.lean`, lines 1132–1143](../LeanDLRA/Stiff/ImplicitBUG.lean#L1132-L1143):

```lean
theorem implicitBUG_global_error_le (hF : IsLipschitzField F L) (hL : 0 ≤ L)
    (hFt : ∀ s t x, ‖F s x - F t x‖ ≤ Lₜ * |s - t|) (hLt : 0 ≤ Lₜ) (hB : IsBoundedField F B)
    (hos : IsOneSidedLipschitzField F ℓ) (hhL : h * L ≤ 1) (hhℓ : h * ℓ ≤ 1 / 2) (hh : 0 ≤ h)
    (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hϑ : 0 ≤ ϑ) {N : ℕ}
    (hA : ODESolution F A t₀ (t₀ + N * h)) {Y : ℕ → E} {Φ : ℕ → ℝ → E}
    (hΦ : ∀ n < N, ODESolution F (Φ n) (t₀ + n * h) (t₀ + (n + 1) * h))
    (hΦ₀ : ∀ n < N, Φ n (t₀ + n * h) = Y n)
    (hstep : ∀ n < N, ∃ P₀ Q₀ P₁ Q₁ : E →L[ℝ] E, ∃ YK YL xS : E,
      IsImplicitBUGStep F ε τ ϑ P₀ Q₀ P₁ Q₁ (t₀ + (n + 1) * h) h (Y n) YK YL xS (Y (n + 1)))
    {T : ℝ} :
    ∀ n ≤ N, (n : ℝ) * h ≤ T → ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (L * T) *
      (‖Y 0 - A t₀‖ + T * ((14 * L * B + 8 * Lₜ) * h + 6 * ε) + n * (6 * τ + ϑ))
```

Error bound of the older form (global assumptions, given steps, exact solutions `Φ n` started
at the numerical values). In addition to `L` and `B` the field has a Lipschitz constant `Lₜ` in
time (`hFt`) and a one-sided Lipschitz constant `ℓ` (`hos`), and the step size satisfies
`h * L ≤ 1` and `h * ℓ ≤ 1 / 2`. Conclusion: for `n * h ≤ T`

`‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} (‖Y 0 - A t₀‖ + T ((14 L B + 8 Lₜ) h + 6 ε) + n (6 τ + ϑ))`.

The constants do not depend on singular values. They do depend on the Lipschitz constant `L`,
through the factor `e^{L T}`, through `14 L B` and through the step size restriction
`h * L ≤ 1`; in this sense the bound is not uniform in the stiffness. The core has no global
error bound for a low-rank integrator whose constants depend only on `ℓ`. For one step, section
7.3 has a bound without the Lipschitz constant of the field, and section 7.4 a family of
problems for which no bound of the form `K (h ε + h²)` holds with one constant `K`.

Source: the step is the first-order scheme of Nakao, Qiu and Einkemmer, arXiv 2311.15143, §3.1,
and of Saha, Yang and Yin, arXiv 2610.18419, Algorithm 3.1, as cited in the docstring. The two
theorems cite no theorem of a paper.

**The step on matrices, and runs.**

`MatrixImplicitBUG.IsStep` in [`LeanDLRA/Stiff/Defs.lean`, lines 81–111](../LeanDLRA/Stiff/Defs.lean#L81-L111):

```lean
structure IsStep (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (t₀ t₁ : ℝ) (U₀ : Matrix m (Fin r) ℝ)
    (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ : Matrix n (Fin r) ℝ) (K₁ : Matrix m (Fin r) ℝ)
    (L₁ : Matrix n (Fin r) ℝ) (U₁ : Matrix m (Fin r) ℝ) (V₁ : Matrix n (Fin r) ℝ)
    (S₁ : Matrix (Fin r) (Fin r) ℝ) : Prop where
  /-- The old column basis is orthonormal. -/
  orthU₀ : U₀ᵀ * U₀ = 1
  /-- The old row basis is orthonormal. -/
  orthV₀ : V₀ᵀ * V₀ = 1
  /-- Backward Euler K-step. -/
  kStep : K₁ = U₀ * S₀ + (t₁ - t₀) • (F t₁ (K₁ * V₀ᵀ) * V₀)
  /-- The K-stage is the limit of the fixed-point iteration started at `U₀ S₀`. -/
  kIter : Tendsto (fun j => (fun K => U₀ * S₀ + (t₁ - t₀) • (F t₁ (K * V₀ᵀ) * V₀))^[j]
    (U₀ * S₀)) atTop (𝓝 K₁)
  /-- Backward Euler L-step. -/
  lStep : L₁ = V₀ * S₀ᵀ + (t₁ - t₀) • ((F t₁ (U₀ * L₁ᵀ))ᵀ * U₀)
  /-- The L-stage is the limit of the fixed-point iteration started at `V₀ S₀ᵀ`. -/
  lIter : Tendsto (fun j => (fun L => V₀ * S₀ᵀ + (t₁ - t₀) • ((F t₁ (U₀ * Lᵀ))ᵀ * U₀))^[j]
    (V₀ * S₀ᵀ)) atTop (𝓝 L₁)
  /-- The new column basis is orthonormal. -/
  orthU₁ : U₁ᵀ * U₁ = 1
  /-- The range of the new column basis contains the columns of `K₁`. -/
  kCap : U₁ * U₁ᵀ * K₁ = K₁
  /-- The new row basis is orthonormal. -/
  orthV₁ : V₁ᵀ * V₁ = 1
  /-- The range of the new row basis contains the columns of `L₁`. -/
  lCap : V₁ * V₁ᵀ * L₁ = L₁
  /-- Backward Euler Galerkin S-step. -/
  sStep : S₁ = U₁ᵀ * (U₀ * S₀ * V₀ᵀ + (t₁ - t₀) • F t₁ (U₁ * S₁ * V₁ᵀ)) * V₁
  /-- The S-stage is the limit of the fixed-point iteration started at `U₁ᵀ U₀ S₀ V₀ᵀ V₁`. -/
  sIter : Tendsto (fun j => (fun S => U₁ᵀ * (U₀ * S₀ * V₀ᵀ + (t₁ - t₀) •
    F t₁ (U₁ * S * V₁ᵀ)) * V₁)^[j] (U₁ᵀ * U₀ * S₀ * (V₀ᵀ * V₁))) atTop (𝓝 S₁)
```

`MatrixImplicitBUG.stepRel` in [`LeanDLRA/Stiff/Defs.lean`, lines 117–122](../LeanDLRA/Stiff/Defs.lean#L117-L122):

```lean
def stepRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (r : ℕ) : StepRel (Matrix m n ℝ) :=
  fun t₀ t₁ Y₀ Y₁ =>
    ∃ (U₀ : Matrix m (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ : Matrix n (Fin r) ℝ)
      (K₁ : Matrix m (Fin r) ℝ) (L₁ : Matrix n (Fin r) ℝ) (U₁ : Matrix m (Fin r) ℝ)
      (V₁ : Matrix n (Fin r) ℝ) (S₁ : Matrix (Fin r) (Fin r) ℝ),
      Y₀ = U₀ * S₀ * V₀ᵀ ∧ IsStep F t₀ t₁ U₀ S₀ V₀ K₁ L₁ U₁ V₁ S₁ ∧ Y₁ = U₁ * S₁ * V₁ᵀ
```

`MatrixImplicitBUG.exists_stepRel` in [`LeanDLRA/Stiff/ImplicitBUGStep.lean`, lines 787–789](../LeanDLRA/Stiff/ImplicitBUGStep.lean#L787-L789):

```lean
theorem exists_stepRel (hG : IsLipschitzField G L) (h01 : t₀ ≤ t₁) (hhL : (t₁ - t₀) * L < 1)
    (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n) {Y₀ : Matrix m n ℝ}
    (hY₀ : Y₀.rank ≤ r) : ∃ Y₁, stepRel G r t₀ t₁ Y₀ Y₁
```

`MatrixImplicitBUG.exists_run_norm_sub_le` in [`LeanDLRA/Stiff/ImplicitBUGRun.lean`, lines 125–139](../LeanDLRA/Stiff/ImplicitBUGRun.lean#L125-L139):

```lean
theorem exists_run_norm_sub_le
    (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hε : FactoredNormalBoundOn F r (tubeSet A t₀ (t₀ + N * h) ρ) ε) (hε₀ : 0 ≤ ε)
    (hLt : 0 ≤ Lt)
    (hFt : ∀ s t x, s ≤ t → (s, x) ∈ tubeSet A t₀ (t₀ + N * h) ρ →
      (t, x) ∈ tubeSet A t₀ (t₀ + N * h) ρ → ‖F t x - F s x‖ ≤ Lt * (t - s))
    (hh : 0 ≤ h) (hhL : h * L ≤ 1 / 2) (hNT : N * h ≤ T)
    (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n)
    {Y₀ : Matrix m n ℝ} (hY₀ : Y₀.rank ≤ r) (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : Real.exp (L * T) * δ + T * Real.exp (L * T) * ((14 * L * B + 8 * Lt) * h + 6 * ε) +
      4 * B * h < ρ) :
    ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧ IsRun (stepRel F r) (uniformGrid t₀ h) N Y ∧
      ∀ n ≤ N, (Y n).rank ≤ r ∧ ‖Y n - A (t₀ + n * h)‖ ≤
        Real.exp (L * T) * δ + T * Real.exp (L * T) * ((14 * L * B + 8 * Lt) * h + 6 * ε)
```

`MatrixImplicitBUG.IsStep` is one step of the fixed-rank integrator at the level of the factors
([`LeanDLRA/Stiff/Defs.lean`](../LeanDLRA/Stiff/Defs.lean)): backward Euler K-, L- and S-steps,
and new bases that contain the results of the K- and L-step. The stage equations of a backward
Euler step can have several solutions, and for a field that is controlled only near a solution a
solution far away carries no information. The step therefore asks for the solution that the
fixed-point iteration from the start value reaches. For a field that is Lipschitz with constant
`L` on the whole space and `h L < 1` the iteration is a contraction, its limit is the only
solution, and the condition asks nothing beyond the equations
(`MatrixImplicitBUG.IsStep.of_lipschitz`).
`MatrixImplicitBUG.stepRel F r` is the step relation (section 4.1).

[`LeanDLRA/Stiff/ImplicitBUGStep.lean`](../LeanDLRA/Stiff/ImplicitBUGStep.lean) shows that a step
is a step `IsMatrixImplicitBUGStep` of the core with capture tolerance zero and no truncation, so
the analysis of this section applies to it; that its stages stay within `B h` of the start value
(the S-stage within `3 B h`), so that a step sees the field only on a ball around the start
value and near a reference solution the steps of the tube extension are the steps of `F`; the
local error for a field that is Lipschitz, bounded and Lipschitz in time on a tube
(`MatrixImplicitBUG.IsStep.hasLocalError_of_tube`); and the existence of a step for a globally
Lipschitz field with `h L < 1`, by Banach's fixed point theorem and without continuity in time
(third statement).

The run theorem (fourth statement,
[`LeanDLRA/Stiff/ImplicitBUGRun.lean`](../LeanDLRA/Stiff/ImplicitBUGRun.lean)): `F` is
`L`-Lipschitz and bounded by `B` on the tube of radius `ρ` around a solution `A`, jointly
continuous, `Lt`-Lipschitz in time, with normal part at most `ε` at the rank-`r` matrices of the
tube, and `h L ≤ 1 / 2`. Every start value of rank at most `r` within `δ` of `A t₀` starts a run
of rank at most `r` with

`‖Y n - A (t₀ + n h)‖ ≤ e^{L T} δ + T e^{L T} ((14 L B + 8 Lt) h + 6 ε)`,

if `N h ≤ T` and the right-hand side plus `4 B h` is below `ρ`; the bound holds for every run
(`MatrixImplicitBUG.IsRun.norm_sub_le`). **This is not a stiff error bound.** The constants are
those of `implicitBUG_global_error_le` and contain `L` through `e^{L T}`, `L B` and the step size
condition `h L ≤ 1 / 2`; for a stiff field the bound is as poor as for the explicit integrators.
The integrator is not a row of the table of section 4.3 (see there), so the run theorem is
proved from the form for the uniform grid. The core has no run theorem for this integrator whose
constants depend on the one-sided Lipschitz constant only. The module docstrings cite
[CerutiLubich2022] for the fixed-rank integrator and arXiv 2610.18419, Algorithm 3.1, for the
backward Euler substeps.

### 7.2 The primal–dual error representation

The file
[`LeanDLRA/Stiff/DualWeightedResidual.lean`](../LeanDLRA/Stiff/DualWeightedResidual.lean)
treats a linear problem `A' = 𝓛 A + q` discretized by the implicit Euler method, and the linear
output `⟪ψ N, ·⟫` of the last value, given by the last element of a sequence `ψ` of dual
values. `A` is the implicit Euler sequence of the full problem (hypothesis `hA`), `Y` any other
sequence (the low-rank values), and `𝓛' k` the adjoint of `𝓛 k` (`hadj`). The output error is
`⟪ψ N, Y N - A N⟫`. The file has variants for nonlinear problems with a linearization remainder
(`primalDual_error_identity_of_linearization`), which are not quoted here. The primal residual
of `Y` is
`R_k = Y (k+1) - Y k - h (𝓛 k (Y (k+1)) + q k)` and the dual residual of `ψ` is
`ρ_k = ψ k - h 𝓛' k (ψ k) - ψ (k+1)`.

`primalDual_error_identity` in [`LeanDLRA/Stiff/DualWeightedResidual.lean`, lines 141–145](../LeanDLRA/Stiff/DualWeightedResidual.lean#L141-L145):

```lean
theorem primalDual_error_identity (hadj : ∀ k x y, ⟪𝓛 k x, y⟫ = ⟪x, 𝓛' k y⟫)
    (hA : ∀ k < N, A (k + 1) - h • 𝓛 k (A (k + 1)) = A k + h • q k) :
    ∀ n ≤ N, ⟪ψ n, Y n - A n⟫ = ⟪ψ 0, Y 0 - A 0⟫
      + ∑ k ∈ range n, ⟪ψ k, Y (k + 1) - Y k - h • (𝓛 k (Y (k + 1)) + q k)⟫
      - ∑ k ∈ range n, ⟪ψ k - h • 𝓛' k (ψ k) - ψ (k + 1), Y (k + 1) - A (k + 1)⟫
```

`dual_error_representation` in [`LeanDLRA/Stiff/DualWeightedResidual.lean`, lines 160–164](../LeanDLRA/Stiff/DualWeightedResidual.lean#L160-L164):

```lean
theorem dual_error_representation (hadj : ∀ k x y, ⟪𝓛 k x, y⟫ = ⟪x, 𝓛' k y⟫)
    (hA : ∀ k < N, A (k + 1) - h • 𝓛 k (A (k + 1)) = A k + h • q k)
    (hψ : ∀ k < N, ψ k - h • 𝓛' k (ψ k) = ψ (k + 1)) :
    ⟪ψ N, Y N - A N⟫ = ⟪ψ 0, Y 0 - A 0⟫
      + ∑ k ∈ range N, ⟪ψ k, Y (k + 1) - Y k - h • (𝓛 k (Y (k + 1)) + q k)⟫
```

The identity holds for arbitrary sequences `Y` and `ψ`: the error of `Y` weighted by `ψ n`
equals the weighted initial error, plus the primal residuals weighted by `ψ`, minus the dual
residuals paired with the errors. If `ψ` solves the discrete adjoint equation exactly (`hψ`, the
dual residuals vanish), the output error is exactly the weighted initial error plus the sum of
the weighted primal residuals. No constants appear, and the identities are equalities: no
singular value, no Lipschitz constant and no step size restriction enters. The reference `A`
is the implicit Euler sequence of the full problem and not the exact solution of the
differential equation.

`abs_corrected_output_sub_le` in [`LeanDLRA/Stiff/DualWeightedResidual.lean`, lines 223–230](../LeanDLRA/Stiff/DualWeightedResidual.lean#L223-L230):

```lean
theorem abs_corrected_output_sub_le (hadj : ∀ k x y, ⟪𝓛 k x, y⟫ = ⟪x, 𝓛' k y⟫)
    (hA : ∀ k < N, A (k + 1) - h • 𝓛 k (A (k + 1)) = A k + h • q k) (hh : 0 ≤ h) {ℓ : ℝ}
    (hℓ : h * ℓ < 1) (hdis : ∀ k x, ⟪𝓛 k x, x⟫ ≤ ℓ * ‖x‖ ^ 2) :
    |⟪ψ N, Y N⟫ - ∑ k ∈ range N, ⟪ψ k, Y (k + 1) - Y k - h • (𝓛 k (Y (k + 1)) + q k)⟫
        - ⟪ψ N, A N⟫|
      ≤ ‖ψ 0‖ * ‖Y 0 - A 0‖ + ∑ k ∈ range N, ‖ψ k - h • 𝓛' k (ψ k) - ψ (k + 1)‖
          * (max 1 (1 - h * ℓ)⁻¹ ^ (k + 1) * (‖Y 0 - A 0‖
            + ∑ j ∈ range (k + 1), ‖Y (j + 1) - Y j - h • (𝓛 j (Y (j + 1)) + q j)‖))
```

The product bound. If `⟪𝓛 k x, x⟫ ≤ ℓ * ‖x‖²`, `h ≥ 0` and `h * ℓ < 1`, the output corrected by
the weighted primal residuals differs from the reference output `⟪ψ N, A N⟫` by at most the
initial term `‖ψ 0‖ * ‖Y 0 - A 0‖` plus a sum of products: the norm of the `k`-th dual residual
times the initial error plus the norms of the primal residuals up to index `k`, with the
stability factor `a = max 1 (1 - h * ℓ)⁻¹` to the power `k + 1`. The factor depends on `h` and
`ℓ` and not on a Lipschitz constant.

`galerkin_output_error` in [`LeanDLRA/Stiff/DualWeightedResidual.lean`, lines 425–431](../LeanDLRA/Stiff/DualWeightedResidual.lean#L425-L431):

```lean
theorem galerkin_output_error {P : ℕ → E →L[ℝ] E} (hP : ∀ k, IsOrthProj (P k))
    (hadj : ∀ k x y, ⟪𝓛 k x, y⟫ = ⟪x, 𝓛' k y⟫)
    (hA : ∀ k < N, A (k + 1) - h • 𝓛 k (A (k + 1)) = A k + h • q k)
    (hY : ∀ k < N, Y (k + 1) = P k (Y k + h • (𝓛 k (Y (k + 1)) + q k)))
    (hψP : ∀ k < N, P k (ψ k) = ψ k) :
    ⟪ψ N, Y N - A N⟫ = ⟪ψ 0, Y 0 - A 0⟫
      - ∑ k ∈ range N, ⟪ψ k - h • 𝓛' k (ψ k) - ψ (k + 1), Y (k + 1) - A (k + 1)⟫
```

`implicitBUG_dualConsistent_output_error` in [`LeanDLRA/Stiff/DualWeightedResidual.lean`, lines 623–634](../LeanDLRA/Stiff/DualWeightedResidual.lean#L623-L634):

```lean
theorem implicitBUG_dualConsistent_output_error {ε τ ϑ t : ℕ → ℝ}
    {P₀ Q₀ P₁ Q₁ C : ℕ → E →L[ℝ] E} {YK YL : ℕ → E} {T : ℕ → E → E}
    (hadj : ∀ k x y, ⟪𝓛 k x, y⟫ = ⟪x, 𝓛' k y⟫)
    (hA : ∀ k < N, A (k + 1) - h • 𝓛 k (A (k + 1)) = A k + h • q k)
    (hs : ∀ k < N, IsImplicitBUGStep (fun _ x => 𝓛 k x + q k) (ε k) (τ k) (ϑ k) (P₀ k) (Q₀ k)
      (P₁ k) (Q₁ k) (t k) h (Y k) (YK k) (YL k) (X k) (Y (k + 1)))
    (hψ : ∀ k < N, (P₁ k * Q₁ k) (ψ k) = ψ k)
    (hC : ∀ k < N, IsOrthProj (C k)) (hCψ : ∀ k < N, C k (ψ (k + 1)) = ψ (k + 1))
    (hT : ∀ k < N, C k (T k (X k - C k (X k))) = 0)
    (hY : ∀ k < N, Y (k + 1) = consTrunc (C k) (T k) (X k)) :
    ⟪ψ N, Y N - A N⟫ = ⟪ψ 0, Y 0 - A 0⟫
      - ∑ k ∈ range N, ⟪ψ k - h • 𝓛' k (ψ k) - ψ (k + 1), X k - A (k + 1)⟫
```

If every step of `Y` is an implicit Galerkin step with an orthogonal projector `P k` (`hY`) and
the dual value `ψ k` lies in the range of `P k` (`hψP`), the weighted primal residuals vanish
and the output error consists of the initial term and the dual residual terms only. The last
theorem is the same statement for the implicit BUG step of section 7.1 whose new bases contain
`ψ k` (`hψ`), followed by a truncation `consTrunc (C k) (T k)` that keeps the part of the value
in the range of a projector `C k` containing `ψ (k+1)` (`hC`, `hCψ`, `hT`, `hY`). There the
dual residuals are paired with the errors of the values `X k` before the truncation. The
truncation tolerances `ϑ k` and the singular values do not occur in the identity.

Status of these results. The mechanism is classical, and the module docstring of the file
claims no novelty for it. The docstring names dual-weighted residual error representations
(Becker and Rannacher, Acta Numerica 10, 2001), adjoint correction of output functionals
(Pierce and Giles, SIAM Review 42, 2000) and primal–dual output bounds for reduced bases. The
vanishing of the weighted primal residuals for Galerkin steps is Galerkin orthogonality, and a
bound by products of primal and dual residuals is the classical output superconvergence
estimate. The file states the identities for arbitrary sequences `Y` and `ψ`, with the implicit
Euler sequence of the full problem as reference, so that they apply to low-rank time
integrators. The truncation `consTrunc` is the conservative truncation of Einkemmer, Ostermann
and Scalone, arXiv 2206.09374, as cited in its docstring:

`consTrunc` in [`LeanDLRA/Stability/Conservation.lean`, line 292](../LeanDLRA/Stability/Conservation.lean#L292):

```lean
def consTrunc (C : E →L[ℝ] E) (T : E → E) (Y : E) : E := C Y + T (Y - C Y)
```

### 7.3 One step for a field with a stiff linear part: coupling numbers

`IsRankAdaptiveBUGStep.stiff_local_error` in [`LeanDLRA/Stiff/CouplingLocalError.lean`, lines 410–424](../LeanDLRA/Stiff/CouplingLocalError.lean#L410-L424):

```lean
theorem IsRankAdaptiveBUGStep.stiff_local_error {F G : ℝ → E → E} {𝓛 P₀ Q₀ P₁ Q₁ : E →L[ℝ] E}
    {ℓ LG κ κh B₁ B₂ ε ϑ : ℝ} {A YK YL YS : ℝ → E} {Y₀ Y₁ : E} {t₀ t₁ h : ℝ}
    (hs : IsRankAdaptiveBUGStep F ε ϑ P₀ Q₀ P₁ Q₁ t₀ t₁ Y₀ YK YL YS Y₁)
    (hF : IsOneSidedLipschitzField F ℓ) (hsplit : ∀ t x, F t x = 𝓛 x + G t x)
    (hG : IsLipschitzField G LG) (hLG : 0 ≤ LG) (hκ0 : 0 ≤ κ) (hκh0 : 0 ≤ κh)
    (hκQ : ∀ x, ‖Q₀ (𝓛 (x - Q₀ x))‖ ≤ κ * ‖x - Q₀ x‖)
    (hκQ' : ∀ x, ‖𝓛 (Q₀ x) - Q₀ (𝓛 (Q₀ x))‖ ≤ κ * ‖Q₀ x‖)
    (hκP : ∀ x, ‖P₀ (𝓛 (x - P₀ x))‖ ≤ κ * ‖x - P₀ x‖)
    (hκP' : ∀ x, ‖𝓛 (P₀ x) - P₀ (𝓛 (P₀ x))‖ ≤ κ * ‖P₀ x‖)
    (hκh : ∀ x, ‖(P₁ * Q₁) (𝓛 (x - (P₁ * Q₁) x))‖ ≤ κh * ‖x - (P₁ * Q₁) x‖)
    (ht₁ : t₁ = t₀ + h) (hh : 0 ≤ h) (hA : ODESolution F A t₀ t₁) (hA₀ : A t₀ = Y₀)
    (hB₁ : ∀ t ∈ Icc t₀ t₁, ‖F t (A t)‖ ≤ B₁) (hB₂ : ∀ t ∈ Icc t₀ t₁, ‖𝓛 (F t (A t))‖ ≤ B₂)
    (hP₀Y : P₀ Y₀ = Y₀) (hQ₀Y : Q₀ Y₀ = Y₀) :
    ‖Y₁ - A t₁‖ ≤ (κh + LG) * (h * B₁) * h * max 1 (Real.exp (ℓ * h))
      + 2 * stiffCapture ℓ LG κ B₁ B₂ ε h + ϑ
```

`stiffCaptureConst` in [`LeanDLRA/Stiff/Defs.lean`, lines 150–151](../LeanDLRA/Stiff/Defs.lean#L150-L151):

```lean
noncomputable def stiffCaptureConst (ℓ LG κ B₁ B₂ h : ℝ) : ℝ :=
  (κ + LG) * B₁ * max 1 (Real.exp (ℓ * h)) * (1 + h * (κ + LG)) + 2 * B₂ + (κ + 2 * LG) * B₁
```

A local error bound for one rank-adaptive BUG step in projector form on a general state space
(`IsRankAdaptiveBUGStep`: the step of section 5 with exact substeps, new projectors `P₁`, `Q₁`
that fix `Y₀`, and a truncation with tolerance `ϑ`). The field is `F t x = 𝓛 x + G t x` with a
continuous linear map `𝓛` (`hsplit`); `F` is one-sided Lipschitz with constant `ℓ` (`hF`) and
`G` is Lipschitz with constant `LG` (`hG`). The number `κ` bounds the two off-diagonal blocks of
`𝓛` with respect to the range of `P₀` and its complement, and the same for `Q₀` (`hκP`, `hκP'`,
`hκQ`, `hκQ'`); the module docstring calls such a number a coupling number of `𝓛` with the
projector. The number `κh` bounds one such block for the product `P₁ * Q₁` of the new projectors
(`hκh`). Along the exact solution `A` on `[t₀, t₁]`, `B₁` bounds `‖F t (A t)‖` and `B₂` bounds
`‖𝓛 (F t (A t))‖` (`hB₁`, `hB₂`). The step starts at the exact value (`hA₀`), which lies in the
ranges of `P₀` and `Q₀` (`hP₀Y`, `hQ₀Y`). Conclusion, with `h = t₁ - t₀`:

`‖Y₁ - A t₁‖ ≤ (κh + LG) B₁ h² max(1, e^{ℓ h}) + 2 h (ε + C h) + ϑ`, `C = stiffCaptureConst ℓ LG κ B₁ B₂ h`.

In the quoted statement the middle term is `2 * stiffCapture ℓ LG κ B₁ B₂ ε h`, which equals
`2 h (ε + C h)` by `stiffCapture_eq`. The bound contains neither the norm of `𝓛` nor a Lipschitz
constant of `F`, and no singular value. It is a bound for one step from the exact value; the
core has no global error bound of this form. The number `κh` depends on the bases computed in
the step, and no bound for it in terms of the data of the problem is proved (module docstring of
the file).

Source: the theorem cites no theorem of a paper. The module docstring compares it with the
local error bounds of [CerutiLubich2022, Lemma 4] and [CerutiKuschLubich2022, Thm. 2] and refers
to [CarrelVandereycken2023, §2.3] for low-rank integrators for stiff problems.

### 7.4 A family of stiff problems without a uniform constant for one step

`StiffOrderReduction.Example.not_exists_uniform_bound` in [`LeanDLRA/Research/StiffOrderReduction.lean`, lines 881–884](../LeanDLRA/Research/StiffOrderReduction.lean#L881-L884):

```lean
theorem not_exists_uniform_bound :
    ¬ ∃ K : ℝ, ∀ c s lam σ h : ℝ, c ^ 2 + s ^ 2 = 1 → 0 < lam → s ≠ 0 → 0 < h → h ≤ 1 / 2 →
      ‖result c s lam σ h - exact U₀ (S₀ σ) (V₀ c s) D h‖
        ≤ K * (h * normalDefect c s lam σ + h ^ 2)
```

The file
[`LeanDLRA/Research/StiffOrderReduction.lean`](../LeanDLRA/Research/StiffOrderReduction.lean)
applies one BUG step to the linear matrix differential equation `Y' = Y N + C`
(`StiffOrderReduction.field`), starting on the exact solution. `StiffOrderReduction.Example` is
a family of such problems on `2 × 3` matrices with a start value of rank one and the parameters
`c`, `s` with `c² + s² = 1`, `lam > 0` and `σ`. In the theorem, `result c s lam σ h` is the
result of one rank-adaptive BUG step of size `h` with exact substeps, augmented bases with two
columns and truncation tolerance zero (`StiffOrderReduction.Example.isRankAdaptiveStep`),
`exact U₀ (S₀ σ) (V₀ c s) D h` is the exact solution at time `h`, and `normalDefect c s lam σ`
is the norm of the normal component of the field at the start value; it equals `|s|`
(`StiffOrderReduction.Example.normalDefect_eq`). The theorem says that no constant `K` bounds
the error of the step by `K (h ε + h²)`, `ε = normalDefect c s lam σ`, for all members of the
family and all step sizes `0 < h ≤ 1/2`. For every member the exact solution is affine in time
with a derivative of norm `√2`; the norm of `N` is `lam`, which is not bounded over the family
(docstring of the theorem). The explicit form is
`StiffOrderReduction.Example.order_reduction_explicit`: for `0 < h ≤ 1/2`, `lam ≥ 2 / h³`,
`s = √(2 / (h lam))` and `c = √(1 - s²)` the normal component is at most `h` and the error of
the step is at least `(√3 / 4) h`.

The statement is about one step with exact substeps and about this family only. It does not
exclude bounds whose constants contain other quantities of the operator `N` (module docstring
of the file). The constants of the bound of section 7.3 contain such quantities, the coupling
numbers.

Source: the theorem cites no theorem of a paper. The module docstring refers to
[CerutiLubich2022], [CerutiKuschLubich2022] and [CarrelVandereycken2023, §2.3].

### 7.5 No stiffness-uniform global bound when the forcing varies on the scale of the step

`StiffGlobalCycle.half_le_norm_sub_exactState` in [`LeanDLRA/Research/StiffGlobalCycle.lean`, lines 544–546](../LeanDLRA/Research/StiffGlobalCycle.lean#L544-L546):

```lean
theorem half_le_norm_sub_exactState (hcs : c ^ 2 + s ^ 2 = 1) (hl : 0 < lam) (hs : s ≠ 0)
    (hx : 2 ≤ lam * s ^ 2 * h) (J : ℕ) :
    J * h / 2 ≤ ‖state c s σ 0 0 - exactState c s lam σ h J‖
```

`StiffGlobalCycle.not_exists_uniform_global_bound` in [`LeanDLRA/Research/StiffGlobalCycle.lean`, lines 688–691](../LeanDLRA/Research/StiffGlobalCycle.lean#L688-L691):

```lean
theorem not_exists_uniform_global_bound :
    ¬ ∃ K : ℝ, ∀ (c s lam σ h : ℝ) (J : ℕ), c ^ 2 + s ^ 2 = 1 → 0 < lam → 0 < s → 0 < h →
      0 < σ → σ * lam ≤ 1 → 2 ≤ lam * s ^ 2 * h → 3 * (J : ℝ) * h ≤ 1 →
      ‖state c s σ 0 0 - exactState c s lam σ h J‖ ≤ K * (h * (1 + |Real.log h|) + s)
```

The file
[`LeanDLRA/Research/StiffGlobalCycle.lean`](../LeanDLRA/Research/StiffGlobalCycle.lean) applies
the rank-adaptive BUG integrator with step size `h` and truncation tolerance zero to
`Y' = Y N + G(t)` on `2 × 2` matrices, `N = -diag(0, lam)`, where the forcing `G` is piecewise
constant with period `3 h`, so that the step size is part of the data. One cycle of three steps
starts at the rank-one state `σ w vᵀ`: an active step in which the added content is damped, a
free step that is exact, and a return step that is exact and ends on `σ w vᵀ` again. The
numerical solution is `3 h`-periodic (`StiffGlobalCycle.exists_cycle`); the exact solution gains
a part that is not damped in every cycle (`StiffGlobalCycle.exists_exact_cycle`). The first
theorem: if `lam s² h ≥ 2`, the error after `J` cycles is at least `J h / 2`, one sixth of the
elapsed time `3 J h`. The second theorem: there is no constant `K` such that for all admissible
parameters with `0 < σ` and `σ lam ≤ 1`, all step sizes `h` and all `J` with `3 J h ≤ 1`, the
error after `J` cycles is at most `K (h (1 + |log h|) + s)`. In the proof `s = h`, `lam = 2 / h³`,
`σ = h³ / 2` and `3 J h = 1`.

What the family satisfies: the forcing does not depend on the solution, `N` is symmetric negative
semidefinite, the normal component at the start of the active step is `|s|`, and the truncation
tolerance is zero. Under `σ lam ≤ 1` the forcing is bounded uniformly over the family:
`StiffGlobalCycle.norm_sq_cycleForcing_le` gives `‖G‖² ≤ 1 + 2 s² ≤ 3` on every step of a cycle.
What the family does not satisfy: regularity of the forcing in time that is uniform in `h`; the
forcing jumps at the grid points. So the theorem concerns forcing that may vary on the scale of the
step. It says nothing about forcing with regularity bounded independently of `h`, and nothing about
other integrators. It concerns the global error and complements section 7.4, which concerns one
step. Section 7.6 measures the error of this family against the variation of the forcing.

Source: the theorem cites no theorem of a paper. The module docstring refers to the smoothing
estimates of arXiv 1803.10473, Assumption 1(a).

### 7.6 Stiff problems with forcing: six results and what stays open

The files of this section concern the rank-adaptive BUG integrator for the stiff linear problem
`Y' = 𝓛 Y + g(t)` with a dissipative operator `𝓛` (`⟪𝓛 x, x⟫ ≤ 0`), for example
`𝓛 Y = M Y + Y N` with symmetric negative semidefinite `M`, `N`. They are stated for the step
predicate `IsRankAdaptiveBUGStep` of the projector form (`F`, tolerance `ϑ`, bound `ε`, projectors
`P₀ Q₀ P₁ Q₁`, results `YK YL YS Y₁` of the K-, L- and S-substep and of the step). The question
behind them is whether the global error is bounded by `C (h (1 + Var g) + ε + n ϑ)` with a
constant `C` that does not depend on the stiffness, for a forcing `g` of bounded variation `Var g`
in time. **This question is open in the core**: the files prove a lower bound that shows that this
form cannot be improved on, upper bounds that hold for every stiffness but contain numbers that
are not bounded by the data, and a family that shows that one natural way to bound those numbers
fails.

`StiffGlobalCycle.variation_mul_le_norm_sub_exactState` in [`LeanDLRA/Research/StiffGlobalVariation.lean`, lines 99–104](../LeanDLRA/Research/StiffGlobalVariation.lean#L99-L104):

```lean
theorem variation_mul_le_norm_sub_exactState (hcs : c ^ 2 + s ^ 2 = 1) (hl : 0 < lam)
    (hs : s ≠ 0) (hh : 0 < h) (hx : 2 ≤ lam * s ^ 2 * h) (J : ℕ) :
    h / 12 * (J * (‖cycleForcing c s lam σ h 1 - cycleForcing c s lam σ h 0‖ +
      ‖cycleForcing c s lam σ h 2 - cycleForcing c s lam σ h 1‖ +
        ‖cycleForcing c s lam σ h 0 - cycleForcing c s lam σ h 2‖)) ≤
      ‖state c s σ 0 0 - exactState c s lam σ h J‖
```

Lower bound in terms of the variation. `StiffGlobalCycle` (section 7.5) uses a forcing that is
piecewise constant with period `3 h`, `cycleForcing c s lam σ h k`, on `2 × 2` matrices. The
three jumps of one cycle have norms that add up to at most 6, for every stiffness `lam` and step
size (`StiffGlobalCycle.variation_cycleForcing_le`). If `lam s² h ≥ 2`, the error after `J` cycles
is at least `h / 12` times `J` times the sum of the three jumps, that is at least `h / 12` times
the variation of the forcing over these cycles. Hence a bound that is uniform in the stiffness and
contains the variation of the forcing must contain it at least in the form `h · Var g`, with a
factor at least `1 / 12`; a bound `C h (1 + Var g)^γ` with `γ < 1` is excluded. The theorem does
not decide whether `C (h (1 + Var g) + ε + n ϑ)` holds uniformly in the stiffness.

`IsRankAdaptiveBUGStep.stiff_energy_error` in [`LeanDLRA/Research/StiffEnergyGalerkin.lean`, lines 135–143](../LeanDLRA/Research/StiffEnergyGalerkin.lean#L135-L143):

```lean
theorem IsRankAdaptiveBUGStep.stiff_energy_error {F : ℝ → E → E} {g : ℝ → E}
    {𝓛 P₀ Q₀ P₁ Q₁ : E →L[ℝ] E} {ε ϑ γ θ : ℝ} {A YK YL YS : ℝ → E} {Y₀ Y₁ : E} {t₀ t₁ : ℝ}
    (hs : IsRankAdaptiveBUGStep F ε ϑ P₀ Q₀ P₁ Q₁ t₀ t₁ Y₀ YK YL YS Y₁)
    (hsplit : ∀ t x, F t x = 𝓛 x + g t) (hsym : ∀ x y, ⟪𝓛 x, y⟫ = ⟪x, 𝓛 y⟫)
    (hdiss : ∀ x, ⟪𝓛 x, x⟫ ≤ 0) (hle : t₀ ≤ t₁) (hA : ODESolution F A t₀ t₁) (hγ0 : 0 ≤ γ)
    (hγ : ∀ t ∈ Ico t₀ t₁,
      -⟪𝓛 (A t - (P₁ * Q₁) (A t)), A t - (P₁ * Q₁) (A t)⟫ ≤ γ ^ 2)
    (hθ : ‖A t₁ - (P₁ * Q₁) (A t₁)‖ ≤ θ) :
    ‖Y₁ - A t₁‖ ≤ ‖Y₀ - A t₀‖ + γ * √((t₁ - t₀) / 2) + θ + ϑ
```

`stiff_energy_global_error` in [`LeanDLRA/Research/StiffEnergyGalerkin.lean`, lines 192–204](../LeanDLRA/Research/StiffEnergyGalerkin.lean#L192-L204):

```lean
theorem stiff_energy_global_error {F : ℝ → E → E} {g : ℝ → E} {𝓛 : E →L[ℝ] E} {ε : ℝ}
    {ϑ γ θ : ℕ → ℝ} {τ : ℕ → ℝ} {N : ℕ} {P Q Pa Qa : ℕ → E →L[ℝ] E} {Y : ℕ → E}
    {YK YL YS : ℕ → ℝ → E} {A : ℝ → E}
    (hstep : ∀ n < N, IsRankAdaptiveBUGStep F ε (ϑ n) (P n) (Q n) (Pa n) (Qa n) (τ n)
      (τ (n + 1)) (Y n) (YK n) (YL n) (YS n) (Y (n + 1)))
    (hτ : ∀ n < N, τ n ≤ τ (n + 1)) (hsplit : ∀ t x, F t x = 𝓛 x + g t)
    (hsym : ∀ x y, ⟪𝓛 x, y⟫ = ⟪x, 𝓛 y⟫) (hdiss : ∀ x, ⟪𝓛 x, x⟫ ≤ 0)
    (hA : ∀ n < N, ODESolution F A (τ n) (τ (n + 1))) (hγ0 : ∀ n < N, 0 ≤ γ n)
    (hγ : ∀ n < N, ∀ t ∈ Ico (τ n) (τ (n + 1)),
      -⟪𝓛 (A t - (Pa n * Qa n) (A t)), A t - (Pa n * Qa n) (A t)⟫ ≤ γ n ^ 2)
    (hθ : ∀ n < N, ‖A (τ (n + 1)) - (Pa n * Qa n) (A (τ (n + 1)))‖ ≤ θ n) :
    ‖Y N - A (τ N)‖ ≤ ‖Y 0 - A (τ 0)‖
      + ∑ n ∈ Finset.range N, (γ n * √((τ (n + 1) - τ n) / 2) + θ n + ϑ n)
```

An energy bound without coupling numbers. Let `𝓛` be symmetric and dissipative, `A` an exact
solution on the step, and `R = P₁ Q₁` the projector onto the Galerkin space of the step. The
stiff operator enters through one number only: `γ²` bounds the energy `-⟪𝓛 η, η⟫` of the part
`η = A(t) - R A(t)` of the exact solution outside the Galerkin space (`hγ`), and `θ` bounds
`‖η(t₁)‖` (`hθ`). Then for one step

`‖Y₁ - A t₁‖ ≤ ‖Y₀ - A t₀‖ + γ √((t₁ - t₀) / 2) + θ + ϑ`.

The step need not start on the exact solution, and the error at the start enters with the factor
one. The second theorem adds this up over `N` steps on any grid: the error is at most the initial
error plus `∑ₙ (γₙ √(hₙ / 2) + θₙ + ϑₙ)`. The bound contains neither `‖𝓛‖` nor the coupling
numbers of section 7.3. The forcing `g` is an arbitrary function of time and may jump at the grid
points. Not shown: no bound for `γₙ` and `θₙ` in terms of the data is proved, so the theorem does
not show that the global error is small for a forcing of bounded variation. For the step of
`StiffCouplingExample` the bound holds with `γ = 0` and is attained for every stiffness, while
the coupling numbers of that step grow with the stiffness; for the exact solution
`StiffCouplingExample.decaySol`, which decays like `e^{-λ t}` outside the Galerkin space, the
hypotheses hold with `γ = √λ`, so the energy term is not zero (examples at the end of the file).
The inequality for one Galerkin step is `stiff_galerkin_energy_compare`; it is the estimate of
the Galerkin method for parabolic problems.

`IsRankAdaptiveBUGStep.stiff_error_of_comm_left` in [`LeanDLRA/Research/StiffOldColumnGalerkin.lean`, lines 148–154](../LeanDLRA/Research/StiffOldColumnGalerkin.lean#L148-L154):

```lean
theorem stiff_error_of_comm_left
    (hs : IsRankAdaptiveBUGStep F ε ϑ P₀ Q₀ P₁ Q₁ t₀ t₁ Y₀ YK YL YS Y₁)
    (hsplit : ∀ t x, F t x = 𝓛 x + g t) (hdiss : ∀ x, ⟪𝓛 x, x⟫ ≤ 0)
    (hP𝓛 : ∀ x, P₀ (𝓛 x) = 𝓛 (P₀ x)) (hY₀ : P₀ Y₀ = Y₀) (hle : t₀ ≤ t₁)
    (hA : ODESolution F A t₀ t₁) (hβ : ∀ t ∈ Ico t₀ t₁, ‖g t - P₀ (g t)‖ ≤ β) :
    ‖Y₁ - A t₁‖ ≤ ‖Y₀ - A t₀‖ + ‖P₀ (YS t₁) - YL t₁‖ + ‖YS t₁ - P₀ (YS t₁)‖
      + β * (t₁ - t₀) + ϑ
```

`stiff_global_error_of_comm_left` in [`LeanDLRA/Research/StiffOldColumnGalerkin.lean`, lines 379–392](../LeanDLRA/Research/StiffOldColumnGalerkin.lean#L379-L392):

```lean
theorem stiff_global_error_of_comm_left {F : ℝ → E → E} {g : ℝ → E} {𝓛 : E →L[ℝ] E} {ε : ℝ}
    {ϑ β : ℕ → ℝ} {τ : ℕ → ℝ} {N : ℕ} {P Q Pa Qa : ℕ → E →L[ℝ] E} {Y : ℕ → E}
    {YK YL YS : ℕ → ℝ → E} {A : ℝ → E}
    (hstep : ∀ n < N, IsRankAdaptiveBUGStep F ε (ϑ n) (P n) (Q n) (Pa n) (Qa n) (τ n)
      (τ (n + 1)) (Y n) (YK n) (YL n) (YS n) (Y (n + 1)))
    (hτ : ∀ n < N, τ n ≤ τ (n + 1)) (hsplit : ∀ t x, F t x = 𝓛 x + g t)
    (hdiss : ∀ x, ⟪𝓛 x, x⟫ ≤ 0) (hP𝓛 : ∀ n < N, ∀ x, P n (𝓛 x) = 𝓛 (P n x))
    (hPP : ∀ n < N, ∀ x, P n (Pa n x) = Pa n (P n x))
    (hPQ : ∀ n < N, ∀ x, P n (Qa n x) = Qa n (P n x)) (hY : ∀ n < N, P n (Y n) = Y n)
    (hA : ∀ n < N, ODESolution F A (τ n) (τ (n + 1)))
    (hβ : ∀ n < N, ∀ t ∈ Ico (τ n) (τ (n + 1)), ‖g t - P n (g t)‖ ≤ β n) :
    ‖Y N - A (τ N)‖ ≤ ‖Y 0 - A (τ 0)‖
      + ∑ n ∈ Finset.range N, (‖P n (YS n (τ (n + 1))) - YL n (τ (n + 1))‖
        + 2 * β n * (τ (n + 1) - τ n) + ϑ n)
```

Invariant old column space. Let the projector `P₀` onto the old column space commute with `𝓛`
(`hP𝓛`; true for `𝓛 Y = Y N` with symmetric negative semidefinite `N` and `P₀ Y = U₀ U₀ᵀ Y`),
let `P₀ Y₀ = Y₀`, and let `β` bound the part `g - P₀ g` of the forcing outside the old column
space (`hβ`). The bound contains neither `‖𝓛‖` nor a coupling number nor any quantity of the
exact solution: the error of the step is at most the initial error plus two numbers of the step,
`‖P₀ Ŷ - Y_L(t₁)‖` (the difference on the old columns between the S-step result `Ŷ = YS t₁` and
the L-step result) and `‖Ŷ - P₀ Ŷ‖` (the part on the added columns), plus `β (t₁ - t₀) + ϑ`. The
reason is that the equation splits along `P₀`. The second theorem is the sum over steps on any
grid, with `ωₙ = ‖Pₙ Ŷₙ₊₁ - Y_{L,n}(τₙ₊₁)‖` and `2 βₙ (τₙ₊₁ - τₙ)` in place of the second and
third number. Not shown: no bound for the numbers `ωₙ` in terms of the data is proved; the
file reduces the question, for operators that commute with the old column projectors, to a bound
for `∑ₙ ωₙ`.

`stiff_global_error_of_piecewise_const_uniform` in [`LeanDLRA/Research/StiffOldColumnVariation.lean`, lines 311–327](../LeanDLRA/Research/StiffOldColumnVariation.lean#L311-L327):

```lean
theorem stiff_global_error_of_piecewise_const_uniform
    (hstep : ∀ n < N, IsRankAdaptiveBUGStep F ε (ϑ n) (P n) (Q n) (Pa n) (Qa n) (τ n)
      (τ (n + 1)) (Y n) (YK n) (YL n) (YS n) (Y (n + 1)))
    (hh : 0 < h) (hτ : ∀ n < N, τ (n + 1) - τ n = h) (hsplit : ∀ t x, F t x = 𝓛 x + g t)
    (hconst : ∀ n < N, ∀ t ∈ Ico (τ n) (τ (n + 1)), g t = c n)
    (hsym : ∀ x y, ⟪𝓛 x, y⟫ = ⟪x, 𝓛 y⟫) (hdiss : ∀ x, ⟪𝓛 x, x⟫ ≤ 0)
    (hP𝓛 : ∀ n < N, ∀ x, P n (𝓛 x) = 𝓛 (P n x))
    (hPa𝓛 : ∀ n < N, ∀ x, Pa n (𝓛 x) = 𝓛 (Pa n x))
    (hnest : ∀ n < N, ∀ x, Pa n (P n x) = P n x)
    (hPQ : ∀ n < N, ∀ x, P n (Qa n x) = Qa n (P n x))
    (hPaQ : ∀ n < N, ∀ x, Pa n (Q n x) = Q n (Pa n x)) (hY : ∀ n < N, P n (Y n) = Y n)
    (hA : ∀ n < N, ODESolution F A (τ n) (τ (n + 1)))
    (hcol : ∀ n, n + 1 < N → Pa n (c n) = P (n + 1) (c n)) :
    ‖Y N - A (τ N)‖ ≤ ‖Y 0 - A (τ 0)‖
      + ∑ n ∈ Finset.range N, (‖P n (YS n (τ (n + 1))) - YL n (τ (n + 1))‖ + ϑ n)
      + 2 * h * (‖c 0 - P 0 (c 0)‖ + ∑ n ∈ Finset.range (N - 1), ‖c (n + 1) - c n‖)
      + 2 * h * N * ε
```

`IsRankAdaptiveBUGStep.norm_left_galerkin_sub_lstep_le` in [`LeanDLRA/Research/StiffOldColumnVariation.lean`, lines 123–129](../LeanDLRA/Research/StiffOldColumnVariation.lean#L123-L129):

```lean
theorem norm_left_galerkin_sub_lstep_le
    (hs : IsRankAdaptiveBUGStep F ε ϑ P₀ Q₀ P₁ Q₁ t₀ t₁ Y₀ YK YL YS Y₁)
    (hsplit : ∀ t ∈ Ico t₀ t₁, ∀ x, F t x = 𝓛 x + c) (hdiss : ∀ x, ⟪𝓛 x, x⟫ ≤ 0)
    (hP𝓛 : ∀ x, P₀ (𝓛 x) = 𝓛 (P₀ x)) (hnest : ∀ x, P₁ (P₀ x) = P₀ x)
    (hPQ : ∀ x, P₀ (Q₁ x) = Q₁ (P₀ x)) (hY₀ : P₀ Y₀ = Y₀) (hlt : t₀ < t₁)
    (hμ : ∀ t ∈ Icc t₀ t₁, ‖𝓛 (YL t - Y₀)‖ ≤ μ) :
    ‖P₀ (YS t₁) - YL t₁‖ ≤ 2 * μ * (t₁ - t₀)
```

Forcing that is constant on every step, with value `cₙ` on step `n`, and a symmetric `𝓛` that
commutes with the old and the augmented left projectors. The numbers `βₙ` are then given by the
data: the jump `‖cₙ₊₁ - cₙ‖` of the forcing, the bound `ε`, and the part of the old forcing in
the augmented column space that the column space after the step has lost (`hcol` asks that none
is lost). The numbers `ωₙ` are bounded by the L-step alone (second theorem):
`ω ≤ 2 μ (t₁ - t₀)` if `‖𝓛 (Y_L(t) - Y₀)‖ ≤ μ` on the step, that is, if the velocity of the
L-step changes by at most `μ`. For a uniform grid of step size `h` the first theorem gives

`‖Y_N - A(τ_N)‖ ≤ ‖Y₀ - A(τ₀)‖ + ∑ₙ (ωₙ + ϑₙ) + 2 h (‖c₀ - P₀ c₀‖ + ∑ₙ ‖cₙ₊₁ - cₙ‖) + 2 h N ε`.

Here `∑ₙ ‖cₙ₊₁ - cₙ‖` is the variation of the forcing and `h N` the length of the time interval,
so the terms other than `∑ₙ ωₙ` have the form `h · Var g` and `h N ε` of the question above. What
remains is `∑ₙ ωₙ`, which is at most `2 h` times the sum of the changes of the velocities of the
L-steps. Not shown: a bound for that sum in terms of the data, the case that the Galerkin result
has smaller rank than the augmented basis or that the truncation removes a column on which the
forcing acts (the hypothesis `hcol` fails), and steps whose augmented row space is not invariant
under `𝓛`.

`StiffVelocityVariation.sqrt_mul_norm_le_sum_norm_map_sub` in [`LeanDLRA/Research/StiffVelocityVariation.lean`, lines 267–272](../LeanDLRA/Research/StiffVelocityVariation.lean#L267-L272):

```lean
theorem sqrt_mul_norm_le_sum_norm_map_sub (hh : 0 < h)
    (he : ∀ j < K, ∀ k < K, ⟪e j, e k⟫ = if j = k then 1 else 0)
    (h𝓛 : ∀ k < K, 𝓛 (e k) = -(dyadicRate h k) • e k) (hc : 𝓛 xs + c = 0) :
    √K / 4 * ‖𝓛 (dyadicTrajectory e xs h K 0) + c‖
      ≤ ∑ n ∈ Finset.range (2 ^ K), ‖𝓛 (dyadicTrajectory e xs h K ((n + 1) * h)
        - dyadicTrajectory e xs h K (n * h))‖
```

The sum of the velocity changes is not bounded by the data. A bound for `∑ₙ ωₙ` that is
proportional to `h` would follow if the sum of the numbers `μₙ` over the steps were at most a
constant times the velocity at the start plus the variation of the forcing, with a constant that
does not depend on `𝓛`. The theorem shows that there is no such constant. For every `K` and every
step size `h > 0` the file gives `2 ^ K` steps of the integrator for `F(t, x) = 𝓛 x + c` with a
symmetric negative semidefinite `𝓛` whose `K` eigenvalues are `-log 2 / (h 2 ^ k)`, a constant
forcing, and all normal parts and truncation errors zero (`isRankAdaptiveBUGStep_dyadicTrajectory`).
For this family, with `𝓛 xs + c = 0` at a stationary point `xs`,

`∑ₙ ‖𝓛 (Y_{L,n}(τₙ₊₁) - Yₙ)‖ ≥ (√K / 4) ‖𝓛 Y₀ + c‖`.

With `N = 2 ^ K` steps the factor is `√(log₂ N) / 4`, which is unbounded. What this does not
show: in this family the Galerkin results equal the results of the L-steps and the global error
of the integrator is zero. The theorem shows that the sum of the velocity changes is the wrong
quantity to bound in order to prove the question above; it does not show that the error is
large. The module docstring says that the square root of the logarithm is the true size for this
family (an upper bound by the Cauchy–Schwarz inequality), which is not proved in the library.

`IsRankAdaptiveBUGStep.stiff_error_of_invariant_galerkin` in [`LeanDLRA/Research/StiffInvariantGalerkin.lean`, lines 114–121](../LeanDLRA/Research/StiffInvariantGalerkin.lean#L114-L121):

```lean
theorem stiff_error_of_invariant_galerkin
    (hs : IsRankAdaptiveBUGStep F ε ϑ P₀ Q₀ P₁ Q₁ t₀ t₁ Y₀ YK YL YS Y₁)
    (hsplit : ∀ t x, F t x = 𝓛 x + f t x) (hdiss : ∀ x, ⟪𝓛 x, x⟫ ≤ 0)
    (hf : ∀ t ∈ Ico t₀ t₁, ⟪f t (YS t) - f t (A t), YS t - A t⟫ ≤ ℓ * ‖YS t - A t‖ ^ 2)
    (hinv : ∀ x, P₁ (Q₁ x) = x → P₁ (Q₁ (𝓛 x)) = 𝓛 x) (hle : t₀ ≤ t₁)
    (hA : ODESolution F A t₀ t₁)
    (hη : ∀ t ∈ Ico t₀ t₁, ‖f t (YS t) - P₁ (Q₁ (f t (YS t)))‖ ≤ η) :
    ‖Y₁ - A t₁‖ ≤ gronwallBound ‖Y₀ - A t₀‖ ℓ η (t₁ - t₀) + ϑ
```

`stiff_global_error_of_invariant_galerkin` in [`LeanDLRA/Research/StiffInvariantGalerkin.lean`, lines 238–249](../LeanDLRA/Research/StiffInvariantGalerkin.lean#L238-L249):

```lean
theorem stiff_global_error_of_invariant_galerkin {F : ℝ → E → E} {g : ℝ → E} {𝓛 : E →L[ℝ] E}
    {ε : ℝ} {ϑ η : ℕ → ℝ} {τ : ℕ → ℝ} {N : ℕ} {P Q Pa Qa : ℕ → E →L[ℝ] E} {Y : ℕ → E}
    {YK YL YS : ℕ → ℝ → E} {A : ℝ → E}
    (hstep : ∀ n < N, IsRankAdaptiveBUGStep F ε (ϑ n) (P n) (Q n) (Pa n) (Qa n) (τ n)
      (τ (n + 1)) (Y n) (YK n) (YL n) (YS n) (Y (n + 1)))
    (hτ : ∀ n < N, τ n ≤ τ (n + 1)) (hsplit : ∀ t x, F t x = 𝓛 x + g t)
    (hdiss : ∀ x, ⟪𝓛 x, x⟫ ≤ 0)
    (hinv : ∀ n < N, ∀ x, Pa n (Qa n x) = x → Pa n (Qa n (𝓛 x)) = 𝓛 x)
    (hA : ∀ n < N, ODESolution F A (τ n) (τ (n + 1)))
    (hη : ∀ n < N, ∀ t ∈ Ico (τ n) (τ (n + 1)), ‖g t - Pa n (Qa n (g t))‖ ≤ η n) :
    ‖Y N - A (τ N)‖ ≤ ‖Y 0 - A (τ 0)‖
      + ∑ n ∈ Finset.range N, (η n * (τ (n + 1) - τ n) + ϑ n)
```

Invariant Galerkin space. Let the range of `P₁ Q₁`, the Galerkin space of the step, be invariant
under `𝓛`. For matrices and `𝓛 Y = M Y + Y N` this holds when the augmented column space is
invariant under `M` and the augmented row space under `N`. The operator need not be symmetric
and the projectors need not commute with it. On an invariant space the Galerkin step is the
exact flow of the equation in which the part `f` is replaced by its projection, so its only
defect is the part of `f` outside the Galerkin space along the Galerkin trajectory: if `f` is
one-sided Lipschitz with constant `ℓ` along the Galerkin trajectory and the exact solution, and
`‖f(t, Ŷ(t)) - P₁ Q₁ f(t, Ŷ(t))‖ ≤ η` on the step, then

`‖Y₁ - A(t₁)‖ ≤ gronwallBound ‖Y₀ - A(t₀)‖ ℓ η (t₁ - t₀) + ϑ`.

The bound contains neither `‖𝓛‖` nor a coupling number, no quantity of the exact solution after
the start, and no quantity of the K- or L-step. For a forcing `g(t)` it reads
`‖Y₁ - A(t₁)‖ ≤ ‖Y₀ - A(t₀)‖ + η (t₁ - t₀) + ϑ`
(`IsRankAdaptiveBUGStep.stiff_error_of_invariant_galerkin_forcing`), and for a symmetric `𝓛`
that commutes with the augmented projectors and a forcing constant on the step it is
`‖Y₀ - A(t₀)‖ + 2 ε (t₁ - t₀) + ϑ` with the bound `ε` for the normal parts
(`stiff_error_of_invariant_const`). The second theorem adds this over `N` steps on any grid and
for an arbitrary forcing: `‖Y_N - A(τ_N)‖ ≤ ‖Y₀ - A(τ₀)‖ + ∑ₙ (ηₙ (τₙ₊₁ - τₙ) + ϑₙ)`. The forcing
may jump at every grid point; its variation and the columns lost by the truncation do not
enter, in contrast to `stiff_global_error_of_piecewise_const_uniform`. What is not shown: the
invariance is a hypothesis on the augmented bases of every step, and the core does not show that
the integrator produces invariant bases (for `𝓛 Y = Y N` it holds, for example, if the rows of the
start value and of the forcing seen by the L-step lie in an invariant subspace of `N` whose
dimension is the rank); no bound for `η` in terms of `ε` is proved for a part `f` that depends on
the state. For the example at the end of the file the error after the time `t` is `|b| t` for
every stiffness. This result does not decide the question above: the numbers `ωₙ` of the
old-column bound do not appear, and no bound for `η` in terms of the data is proved. The module
docstring cites
[CerutiKuschLubich2022], whose error bound depends on the Lipschitz constant of the whole
right-hand side.

**Summary.** Proved: the form `h · Var g` cannot be improved (lower bound with the factor
`1 / 12`); an energy bound with two unbounded numbers `γₙ`, `θₙ`; a bound for invariant old
column spaces with the unbounded numbers `ωₙ`, in which the forcing enters through its variation;
a family showing that the velocity changes `μₙ` are not controlled by the data; and a bound for
invariant Galerkin spaces that contains no coupling number and no quantity of the exact solution
after the start, in which the part `η` of the forcing outside the Galerkin space remains. Open:
whether
a bound `C (h (1 + Var g) + ε + n ϑ)` with `C` independent of the stiffness holds, for forcing of
bounded variation, in any of these classes.

Source: the integrator is that of [CerutiKuschLubich2022]; the energy bound and the module
docstrings refer to [OstermannPiazzolaWalach2019] and [CarrelVandereycken2023, §2.3] for stiff
problems. None of the statements cites a theorem of a paper.

### 7.7 The implicit BUG integrator for stiff Sylvester-type fields

The files of this section study the global error of the BUG integrator with backward Euler
substeps (`IsMatrixImplicitBUGStep`, section 7.1) for the linear stiff field
`F(Z) = M Z - Z CᵀC`: `M` is dissipative and bounded by `μ`, and `C` is arbitrary, so that the
matrix `N = -CᵀC` acting on the rows is symmetric negative semidefinite of any norm (the
stiffness). Two-sided stiffness is the field `-BᵀB Z - Z CᵀC` or `N Z + Z N`. The question is
whether the error of a run is bounded with constants that do not depend on `‖C‖`. The answer in
the files depends on the class: it is no for one step in general, yes for runs when the reference
is smooth in the rows, no for stiffness on both sides, and the section ends with a table. Norms
are Frobenius norms. The constants are those of the proofs.

**Where the stiff part enters one step.** Every substep is an implicit Galerkin step
`x₁ = P (x₀ + h F(t, x₁))` with an orthogonal projector `P` (`Q₀` in the K-step, `P₀` in the
L-step, `P₁ Q₁` in the S-step). For `F = S + G` with `S` additive and `G` Lipschitz with the
constant `L`, the file [`Stiff/ImplicitGalerkinTangential.lean`](../LeanDLRA/Stiff/ImplicitGalerkinTangential.lean) compares the step
with an arbitrary pair of reference states `u₀`, `u₁`:

`implicitGalerkin_compare_of_add` in [`LeanDLRA/Stiff/ImplicitGalerkinTangential.lean`, lines 84–90](../LeanDLRA/Stiff/ImplicitGalerkinTangential.lean#L84-L90):

```lean
theorem implicitGalerkin_compare_of_add (hP : IsOrthProj P) (hh : 0 ≤ h) {x₀ x₁ u₀ u₁ : E}
    (hx : x₁ = P (x₀ + h • F t x₁)) (hF : ∀ z, F t z = S z + G z)
    (hS : ∀ z w, S (z - w) = S z - S w) (hG : ‖G u₁ - G (P u₁)‖ ≤ L * ‖u₁ - P u₁‖)
    (hos : ⟪F t x₁ - F t (P u₁), x₁ - P u₁⟫ ≤ ℓ * ‖x₁ - P u₁‖ ^ 2) :
    (1 - h * ℓ) * ‖x₁ - P u₁‖ ≤
      ‖x₀ - u₀‖ + ‖P (u₁ - u₀ - h • F t u₁)‖ + h * ‖P (S (u₁ - P u₁))‖ +
        h * L * ‖u₁ - P u₁‖
```

The stiff part enters through the one-sided Lipschitz constant `ℓ` of `F`, through the backward
Euler defect of the reference, and through `P S (1 - P) u₁`: the block of `S` that maps the
complement of the Galerkin space into it, applied to the part of the reference that the Galerkin
space does not contain. The block vanishes if `S` commutes with `P`
(`apply_apply_sub_apply_eq_zero_of_comm`). For `S(Z) = M Z + Z N` the K-step sees
`u₁ (1 - Q₀) N Q₀` and the L-step `P₀ M (1 - P₀) u₁`, with the projectors of the numerical
solution (`IsMatrixImplicitBUGStep.norm_kstep_sub_le_of_sylvester_add`).

**One step: no bound uniform in the stiffness.** The K-step uses the compression `V₀ᵀ N V₀` of
the stiff matrix to the row space of the numerical solution. If this row space carries a small
rough component of angle `θ`, the compression is of size `‖N‖ θ²` and the K-step has the
effective step size `h/(1 + h ‖N‖ θ²)`. The file [`Research/ImplicitBUGStiffRows.lean`](../LeanDLRA/Research/ImplicitBUGStiffRows.lean)
has a family of `2 × 2` matrices of rank `1`: `M = diag(0, -1)`, `N = diag(0, -lam)`,
`X(t) = (3/5, 4/5 e^{-t})ᵀ (1, 0)`, `Y₀ = (3/5, 4/5)ᵀ (c, s)`, `c² + s² = 1`, `h lam s² = 1`.
`X` is an exact solution of rank `1` with singular value at least `3 / 5`, the field is linear and
dissipative, `‖Y₀ - X(0)‖² ≤ 2 s² = 2/(h lam)`, and every step from `Y₀` loses `2h / 25`:

`StiffRowsExample.two_mul_div_le_norm_sub` in [`LeanDLRA/Research/ImplicitBUGStiffRows.lean`, lines 153–159](../LeanDLRA/Research/ImplicitBUGStiffRows.lean#L153-L159):

```lean
theorem two_mul_div_le_norm_sub {h lam c s ε t₁ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (ha : h * lam * s ^ 2 = 1) {S₀ S₁ : Matrix (Fin 1) (Fin 1) ℝ}
    {U₀ K₁ L₁ U₁ V₁ : Matrix (Fin 2) (Fin 1) ℝ} {Y₁ : Matrix (Fin 2) (Fin 2) ℝ}
    (hs : IsMatrixImplicitBUGStep (fun (_ : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℝ) =>
      Mₛ * Z + Z * Nₛ lam) ε 0 0 t₁ h U₀ S₀ !![c; s] K₁ L₁ U₁ V₁ S₁ Y₁)
    (hK₀ : U₀ * S₀ = u₀) :
    2 * h / 25 ≤ ‖Y₁ - !![3 / 5, 0; 4 / 5 * Real.exp (-h), 0]‖
```

`StiffRowsExample.not_exists_forall_norm_sub_le` in [`LeanDLRA/Research/ImplicitBUGStiffRows.lean`, lines 450–458](../LeanDLRA/Research/ImplicitBUGStiffRows.lean#L450-L458):

```lean
theorem not_exists_forall_norm_sub_le :
    ¬ ∃ C₁ C₂ : ℝ, ∀ (h lam c s ε t₁ : ℝ) (S₁ : Matrix (Fin 1) (Fin 1) ℝ)
      (K₁ L₁ U₁ V₁ : Matrix (Fin 2) (Fin 1) ℝ) (Y₁ : Matrix (Fin 2) (Fin 2) ℝ),
      0 < h → h ≤ 1 → 0 ≤ lam → 0 ≤ c →
      IsMatrixImplicitBUGStep (fun (_ : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℝ) =>
        Mₛ * Z + Z * Nₛ lam) ε 0 0 t₁ h u₀ 1 !![c; s] K₁ L₁ U₁ V₁ S₁ Y₁ →
      ‖Y₁ - !![3 / 5, 0; 4 / 5 * Real.exp (-h), 0]‖ ≤
        C₁ * ‖u₀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * !![c; s]ᵀ - !![3 / 5, 0; 4 / 5, 0]‖ +
          C₂ * h ^ 2
```

So no bound `‖Y₁ - X(t₁)‖ ≤ C₁ ‖Y₀ - X(t₀)‖ + C₂ h²` holds with constants independent of `lam`,
although the flow on the matrices of rank `1` is non-expansive.

**Runs on the same family are uniform.** The loss of a step is of size `h a/(1 + a)` with
`a = h lam sₙ²`, the stiff energy of the numerical row basis. The L-step is a full resolvent step
for the rough component of the row basis: with `tₙ = sₙ/cₙ`, `tₙ₊₁² + h lam tₙ₊₁² ≤ tₙ²`, so
the squared tangent of the row angle decreases and its decrease pays the stiff energy of all later
row bases, `∑_{k ≥ 1} h lam tₖ² ≤ t₀²`. Only the initial step can lose `≈ h`. The file
[`Research/ImplicitBUGStiffRowsRun.lean`](../LeanDLRA/Research/ImplicitBUGStiffRowsRun.lean):

`StiffRowsExample.norm_run_sub_le` in [`LeanDLRA/Research/ImplicitBUGStiffRowsRun.lean`, lines 607–616](../LeanDLRA/Research/ImplicitBUGStiffRowsRun.lean#L607-L616):

```lean
theorem norm_run_sub_le {h lam c s : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hlam : 0 ≤ lam)
    (hc : 1 / 2 ≤ c) (hcs : c ^ 2 + s ^ 2 = 1) {n : ℕ} {ε t : ℕ → ℝ}
    {U K L V : ℕ → Matrix (Fin 2) (Fin 1) ℝ} {S : ℕ → Matrix (Fin 1) (Fin 1) ℝ}
    {Y : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (hstep : ∀ k < n, IsMatrixImplicitBUGStep (fun (_ : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℝ) =>
      Mᵣ * Z + Z * Nᵣ lam) (ε k) 0 0 (t k) h (U k) (S k) (V k) (K k) (L k) (U (k + 1))
      (V (k + 1)) (S (k + 1)) (Y k))
    (hK₀ : U 0 * S 0 = uᵣ) (hV₀ : V 0 = !![c; s]) :
    ‖U n * S n * (V n)ᵀ - !![3 / 5, 0; 4 / 5 * Real.exp (-(n * h)), 0]‖ ≤
      4 * ‖uᵣ * !![c; s]ᵀ - !![3 / 5, 0; 4 / 5, 0]‖ + 18 * (1 + n * h) * h
```

**Runs with the reference rows in the kernel of the stiffness.** Let `Q` be an orthogonal
projector with `C Q = 0`. In [`Research/ImplicitBUGWeightedRows.lean`](../LeanDLRA/Research/ImplicitBUGWeightedRows.lean) the functional
`‖Y (1 - Q)‖²`, the angles between the numerical row space and the range of `Q` weighted by the
singular values of `Y`, satisfies `‖Y₁ (1 - Q)‖² + 2 h ‖U₀ L₁ᵀ Cᵀ‖² ≤ (1 + 5 h μ) ‖Y₀ (1 - Q)‖²`
for one step: its decrease pays the stiff energy of all later steps, and the loss of a step is
`h μ` times the square root of a stiff energy. For every rank and every `C`, for backward Euler
steps `X_{j+1} - h M X_{j+1} = X_j` of a reference with rows in the range of `Q`:

`norm_implicitBUG_run_sub_le_of_sylvester` in [`LeanDLRA/Research/ImplicitBUGWeightedRows.lean`, lines 525–535](../LeanDLRA/Research/ImplicitBUGWeightedRows.lean#L525-L535):

```lean
theorem norm_implicitBUG_run_sub_le_of_sylvester {X : ℕ → Matrix m n ℝ}
    (hstep : ∀ j < N, IsMatrixImplicitBUGStep
      (fun (_ : ℝ) (Z : Matrix m n ℝ) => M * Z - Z * (Cᵀ * C)) (ε j) 0 0 (t j) h (U j) (S j) (V j)
      (K j) (L j) (U (j + 1)) (V (j + 1)) (S (j + 1)) (Y j))
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x)) (hh : 0 < h) (hhμ : h * μ ≤ 1)
    (hQ : Q * Q = Q) (hQt : Qᵀ = Q) (hCQ : C * Q = 0)
    (hX : ∀ j < N, X (j + 1) - h • (M * X (j + 1)) = X j) :
    ‖U N * S N * (V N)ᵀ - X N‖ ≤ ‖U 0 * S 0 * (V 0)ᵀ * Q - X 0‖ +
      2 * (h * μ) * ‖U 0 * S 0 * (V 0)ᵀ‖ +
      (1 + 4 * (h * μ) * √N) * √((1 + 5 * (h * μ)) ^ N) * ‖U 0 * S 0 * (V 0)ᵀ * (1 - Q)‖
```

**Runs against a reference with smooth rows.** The file
[`Research/ImplicitBUGSmoothRows.lean`](../LeanDLRA/Research/ImplicitBUGSmoothRows.lean) compares the integrator (exact capture, no
truncation) with a sequence `X_{j+1} - h M X_{j+1} + h X_{j+1} CᵀC = X_j + δ_j`, `‖δ_j‖ ≤ d`,
`‖X_j CᵀC‖ ≤ κ`, `‖X_{j+1} - X_j‖ ≤ h ω`, which need not lie in the kernel of `N`. For
`h μ ≤ 1/8`:

`norm_implicitBUG_run_sub_le_of_sylvester_of_norm_mul_gram_le` in [`LeanDLRA/Research/ImplicitBUGSmoothRows.lean`, lines 251–263](../LeanDLRA/Research/ImplicitBUGSmoothRows.lean#L251-L263):

```lean
theorem norm_implicitBUG_run_sub_le_of_sylvester_of_norm_mul_gram_le
    (hstep : ∀ j < N, IsMatrixImplicitBUGStep
      (fun (_ : ℝ) (Z : Matrix m n ℝ) => M * Z - Z * (Cᵀ * C)) (ε j) 0 0 (t j) h (U j) (S j) (V j)
      (K j) (L j) (U (j + 1)) (V (j + 1)) (S (j + 1)) (Y j))
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x)) (hh : 0 < h)
    (hhμ : h * μ ≤ 1 / 8)
    (hX : ∀ j < N, X (j + 1) - h • (M * X (j + 1)) + h • (X (j + 1) * (Cᵀ * C)) = X j + δ j)
    (hκ : ∀ j ≤ N, ‖X j * (Cᵀ * C)‖ ≤ κ) (hω : ∀ j < N, ‖X (j + 1) - X j‖ ≤ h * ω)
    (hδ : ∀ j < N, ‖δ j‖ ≤ d) :
    ‖U N * S N * (V N)ᵀ - X N‖ ≤
      (1 + 9 * (h * μ)) ^ N * (‖U 0 * S 0 * (V 0)ᵀ - X 0‖ + 2 * (h * μ) * ‖U 0 * S 0 * (V 0)ᵀ‖ +
        N * (2 * d + 2 * (h * μ) * (h * (7 * κ + 3 * ω))))
```

Neither `C` nor the singular values of the numerical solution enter, and the rank is arbitrary.
Every loss of a step carries the factor `h μ` and is bounded by the current error with its stiff
energy, by `h ‖X CᵀC‖` and by `‖X₁ - X₀‖`. The file
[`Research/ImplicitBUGStiffLemmas.lean`](../LeanDLRA/Research/ImplicitBUGStiffLemmas.lean) has the step lemmas in terms of the
projectors, for bases of any size with exact capture.

**Runs with truncation, and against an exact solution.** In
[`Research/ImplicitBUGStiffTruncation.lean`](../LeanDLRA/Research/ImplicitBUGStiffTruncation.lean) the rank may change from step to step:
step `j` starts from `Y_j` of any rank, uses bases of any size with exact capture, and is
followed by a truncation by an orthogonal projector `T_j` acting from the left (the truncated
singular value decomposition is of this form) with `‖Y_{j+1} - Ŷ_{j+1}‖ ≤ ϑ_j`:

`norm_implicitBUG_truncated_run_sub_le_of_sylvester` in [`LeanDLRA/Research/ImplicitBUGStiffTruncation.lean`, lines 266–282](../LeanDLRA/Research/ImplicitBUGStiffTruncation.lean#L266-L282):

```lean
theorem norm_implicitBUG_truncated_run_sub_le_of_sylvester
    (hstep : ∀ j < N, ∃ (r k₁ k₂ : ℕ) (U₀ : Matrix m (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
      (V₀ : Matrix n (Fin r) ℝ) (K₁ : Matrix m (Fin r) ℝ) (L₁ : Matrix n (Fin r) ℝ)
      (U₁ : Matrix m (Fin k₁) ℝ) (V₁ : Matrix n (Fin k₂) ℝ) (S₁ : Matrix (Fin k₁) (Fin k₂) ℝ)
      (ε t : ℝ), Y j = U₀ * S₀ * V₀ᵀ ∧ Yh (j + 1) = U₁ * S₁ * V₁ᵀ ∧
        IsMatrixImplicitBUGStep (fun (_ : ℝ) (Z : Matrix m n ℝ) => M * Z - Z * (Cᵀ * C)) ε 0
          (ϑ j) t h U₀ S₀ V₀ K₁ L₁ U₁ V₁ S₁ (Y (j + 1)))
    (htrunc : ∀ j < N, IsOrthProjMat (T j) ∧ Y (j + 1) = T j * Yh (j + 1))
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x)) (hh : 0 < h)
    (hhμ : h * μ ≤ 1 / 8)
    (hX : ∀ j < N, X (j + 1) - h • (M * X (j + 1)) + h • (X (j + 1) * (Cᵀ * C)) = X j + δ j)
    (hκ : ∀ j ≤ N, ‖X j * (Cᵀ * C)‖ ≤ κ) (hω : ∀ j < N, ‖X (j + 1) - X j‖ ≤ h * ω)
    (hδ : ∀ j < N, ‖δ j‖ ≤ d) :
    ‖Y N - X N‖ ≤
      (1 + 9 * (h * μ)) ^ N * (‖Y 0 - X 0‖ + 2 * (h * μ) * ‖Y 0‖ +
        N * (2 * d + 2 * (h * μ) * (h * (7 * κ + 3 * ω))) + 2 * ∑ j ∈ range N, ϑ j)
```

For an exact solution `A` of the differential equation whose velocity is `K₂`-Lipschitz in time
the same bound holds for `‖Y_N - A(N h)‖` with `d = K₂ h²`
(`norm_implicitBUG_truncated_run_sub_solution_le_of_sylvester`).

**Comparison with backward Euler of the full problem; the factor one.** Backward Euler of the
full problem does not increase the Frobenius norm. In
[`Research/ImplicitBUGStiffLocal.lean`](../LeanDLRA/Research/ImplicitBUGStiffLocal.lean) one step of the integrator is compared with
the backward Euler step `Ỹ` of the full problem from the same start value, `Ỹ - h M Ỹ + h Ỹ CᵀC
= Y₀`. The local error depends on the start value only, and it is bounded by `h μ` times the
stiff energy of the start value minus a free comparison matrix `Z`; no term of the size of the
error enters, and there is no restriction on `h μ`:

`IsMatrixImplicitBUGStep.sqrt_sq_norm_galerkin_sub_backwardEuler_add_le_of_sylvester` in [`LeanDLRA/Research/ImplicitBUGStiffLocal.lean`, lines 652–659](../LeanDLRA/Research/ImplicitBUGStiffLocal.lean#L652-L659):

```lean
theorem IsMatrixImplicitBUGStep.sqrt_sq_norm_galerkin_sub_backwardEuler_add_le_of_sylvester
    (hs : IsMatrixImplicitBUGStep (fun (_ : ℝ) (Z : Matrix m n ℝ) => M * Z - Z * (Cᵀ * C)) ε 0 ϑ
      t₁ h U₀ S₀ V₀ K₁ L₁ U₁ V₁ S₁ Y₁) (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x)) (hh : 0 < h)
    (hYt : Yt - h • (M * Yt) + h • (Yt * (Cᵀ * C)) = U₀ * S₀ * V₀ᵀ) (Z : Matrix m n ℝ) :
    √(‖U₁ * S₁ * V₁ᵀ - Yt‖ ^ 2 + 2 * (h * ‖(U₁ * S₁ * V₁ᵀ - Yt) * Cᵀ‖ ^ 2)) ≤
      (27 / 4 + 2 * (h * μ)) * (h * μ) * min ‖U₀ * S₀ * V₀ᵀ‖
        (√h * ‖(U₀ * S₀ * V₀ᵀ - Z) * Cᵀ‖ / 2 + h * ‖Z * (Cᵀ * C)‖)
```

The error of any sequence against a backward Euler reference is then the start error plus the
defects plus the sum of the local errors, and the start error enters with the factor one
([`Research/ImplicitBUGStiffSharpRun.lean`](../LeanDLRA/Research/ImplicitBUGStiffSharpRun.lean)):

`ImplicitBUGStiffSharpRun.norm_sub_le_add_sum_of_backwardEuler` in [`LeanDLRA/Research/ImplicitBUGStiffSharpRun.lean`, lines 105–109](../LeanDLRA/Research/ImplicitBUGStiffSharpRun.lean#L105-L109):

```lean
theorem norm_sub_le_add_sum_of_backwardEuler {N : ℕ} {Y W X δ : ℕ → Matrix m n ℝ}
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hh : 0 ≤ h)
    (hW : ∀ j < N, W j - h • (M * W j) + h • (W j * (Cᵀ * C)) = Y j)
    (hX : ∀ j < N, X (j + 1) - h • (M * X (j + 1)) + h • (X (j + 1) * (Cᵀ * C)) = X j + δ j) :
    ‖Y N - X N‖ ≤ ‖Y 0 - X 0‖ + ∑ j ∈ range N, (‖δ j‖ + ‖Y (j + 1) - W j‖)
```

With the energy identity of backward Euler the sum of the local errors gives a closed bound whose
growth factor is `(1 + c² (h μ)² / 16)^N`, `c = 27/4 + 2 h μ`, instead of an exponential in `μ t`,
for runs with truncation by projectors acting from the left:

`norm_implicitBUG_truncated_run_sub_le_of_sylvester_of_sq` in [`LeanDLRA/Research/ImplicitBUGStiffSharpRun.lean`, lines 248–265](../LeanDLRA/Research/ImplicitBUGStiffSharpRun.lean#L248-L265):

```lean
theorem norm_implicitBUG_truncated_run_sub_le_of_sylvester_of_sq
    (hstep : ∀ j < N, ∃ (r k₁ k₂ : ℕ) (U₀ : Matrix m (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
      (V₀ : Matrix n (Fin r) ℝ) (K₁ : Matrix m (Fin r) ℝ) (L₁ : Matrix n (Fin r) ℝ)
      (U₁ : Matrix m (Fin k₁) ℝ) (V₁ : Matrix n (Fin k₂) ℝ) (S₁ : Matrix (Fin k₁) (Fin k₂) ℝ)
      (ε t : ℝ), Y j = U₀ * S₀ * V₀ᵀ ∧ Yh (j + 1) = U₁ * S₁ * V₁ᵀ ∧
        IsMatrixImplicitBUGStep (fun (_ : ℝ) (Z : Matrix m n ℝ) => M * Z - Z * (Cᵀ * C)) ε 0
          (ϑ j) t h U₀ S₀ V₀ K₁ L₁ U₁ V₁ S₁ (Y (j + 1)))
    (htrunc : ∀ j < N, IsOrthProjMat (T j) ∧ Y (j + 1) = T j * Yh (j + 1))
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x)) (hh : 0 < h)
    (hX : ∀ j < N, X (j + 1) - h • (M * X (j + 1)) + h • (X (j + 1) * (Cᵀ * C)) = X j + δ j)
    (hκ : ∀ j ≤ N, ‖X j * (Cᵀ * C)‖ ≤ κ) :
    ‖Y N - X N‖ ≤
      (1 + ((27 / 4 + 2 * (h * μ)) * (h * μ)) ^ 2 / 16) ^ N * (‖Y 0 - X 0‖ +
        (27 / 4 + 2 * (h * μ)) * (h * μ) *
          min ‖Y 0‖ (√h * ‖(Y 0 - X 0) * Cᵀ‖ / 2 + h * ‖X 0 * (Cᵀ * C)‖) +
        ∑ j ∈ range N, ‖δ j‖ + ∑ j ∈ range N, ϑ j +
        N * ((27 / 4 + 2 * (h * μ)) * (h * μ) * (h * κ)))
```

The same comparison for a semilinear field `F(Z) = G(Z) - Z CᵀC` is in
[`Research/ImplicitBUGStiffSemilinear.lean`](../LeanDLRA/Research/ImplicitBUGStiffSemilinear.lean): two backward Euler steps of the full
problem satisfy `(1 - h ℓ) ‖W - W'‖ ≤ ‖R - R'‖` if `G` is one-sided Lipschitz with the constant
`ℓ` at the pair, the sum of the local errors is propagated with `q = (1 - h ℓ)⁻¹`, and the local
error in the energy norm is bounded by the normal part of the K-step and the defect of a
comparison matrix, with no constant that depends on `C` or on the singular values
(`ImplicitBUGStiffSemilinear.norm_implicitBUG_run_sub_le_of_semilinear` is the run bound).

**Stiffness on both sides: one step can lose a fixed part of the solution.** For the field
`N Z + Z N`, with the same stiff matrix on both sides, the stiff energy of the numerical column
basis reduces the effective step size of the L-step, so that a rough component of the row basis
is not damped by the full resolvent; the S-step then damps the whole component of the solution
along this row vector. The file [`Research/ImplicitBUGStiffTwoSided.lean`](../LeanDLRA/Research/ImplicitBUGStiffTwoSided.lean) has the
family `N = diag(0, -lam)`, `X(t) = diag(1, 0)` (stationary), `Y₀ = (c, s)ᵀ (c, s)`,
`c² + s² = 1`, `h lam s⁶ = 1`, with `‖Y₀ - X‖² = 2 s² = 2 (h lam)^{-1/3}`:

`StiffTwoSidedExample.one_div_le_norm_sub` in [`LeanDLRA/Research/ImplicitBUGStiffTwoSided.lean`, lines 189–194](../LeanDLRA/Research/ImplicitBUGStiffTwoSided.lean#L189-L194):

```lean
theorem one_div_le_norm_sub {h lam c s ε t₁ : ℝ} (ha : h * lam * s ^ 6 = 1)
    {S₁ : Matrix (Fin 1) (Fin 1) ℝ} {K₁ L₁ U₁ V₁ : Matrix (Fin 2) (Fin 1) ℝ}
    {Y₁ : Matrix (Fin 2) (Fin 2) ℝ}
    (hs : IsMatrixImplicitBUGStep (fun (_ : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℝ) =>
      (Nₜ lam) * Z + Z * Nₜ lam) ε 0 0 t₁ h !![c; s] 1 !![c; s] K₁ L₁ U₁ V₁ S₁ Y₁) :
    1 / 11 ≤ ‖Y₁ - Xₜ‖
```

`StiffTwoSidedExample.not_exists_forall_norm_sub_le` in [`LeanDLRA/Research/ImplicitBUGStiffTwoSided.lean`, lines 456–463](../LeanDLRA/Research/ImplicitBUGStiffTwoSided.lean#L456-L463):

```lean
theorem not_exists_forall_norm_sub_le :
    ¬ ∃ C₁ C₂ : ℝ, ∀ (h lam c s ε t₁ : ℝ) (S₁ : Matrix (Fin 1) (Fin 1) ℝ)
      (K₁ L₁ U₁ V₁ : Matrix (Fin 2) (Fin 1) ℝ) (Y₁ : Matrix (Fin 2) (Fin 2) ℝ),
      0 < h → h ≤ 1 → 0 ≤ lam →
      IsMatrixImplicitBUGStep (fun (_ : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℝ) =>
        (Nₜ lam) * Z + Z * (Nₜ lam)) ε 0 0 t₁ h !![c; s] 1 !![c; s] K₁ L₁ U₁ V₁ S₁ Y₁ →
      ‖Y₁ - Xₜ‖ ≤ C₁ * ‖(!![c; s] : Matrix (Fin 2) (Fin 1) ℝ) *
        (1 : Matrix (Fin 1) (Fin 1) ℝ) * !![c; s]ᵀ - Xₜ‖ + C₂ * h
```

Every step from `Y₀` has `‖Y₁ - X‖ ≥ 1/11` for every step size `h > 0`; the loss does not vanish
with the step size, and no bound `C₁ ‖Y₀ - X‖ + C₂ h` holds. With stiffness on one side only and
the rows of the reference in the kernel, the loss of a step is at most `2 h μ ‖Y₀‖`
(`IsMatrixImplicitBUGStep.norm_mul_sub_le_of_sylvester`).

**Augmenting the bases does not prevent the loss.** The file
[`Research/ImplicitBUGStiffAugmented.lean`](../LeanDLRA/Research/ImplicitBUGStiffAugmented.lean) has a family of `3 × 2` matrices of rank
`1` with `M = diag(0, -μ, -3μ)` and `N = diag(0, -lam)`, `X(t) = e₁ e₁ᵀ` stationary, in which the
span of the old column basis and of the K-step result contains no vector that is close to the
smooth direction and has a small stiff energy. For every step whose column basis lies in that span
(the augmented basis, and the basis of the fixed-rank integrator), every row basis after the step
and every truncation by an orthogonal projector from the right, the result is at distance `≥ 1/3`
from `X`, for every step size:

`StiffAugmentedExample.one_div_three_le_norm_sub` in [`LeanDLRA/Research/ImplicitBUGStiffAugmented.lean`, lines 157–166](../LeanDLRA/Research/ImplicitBUGStiffAugmented.lean#L157-L166):

```lean
theorem one_div_three_le_norm_sub {h lam μ c s c' t ε τ ϑ t₁ : ℝ}
    (hμ : h * μ = 1 + h * lam * t ^ 2) (hg : 31 ≤ 4 * s ^ 2 * (h * μ))
    {k k' : Type*} [Fintype k] [DecidableEq k] [Fintype k'] [DecidableEq k']
    {K₁ : Matrix (Fin 3) (Fin 1) ℝ} {L₁ : Matrix (Fin 2) (Fin 1) ℝ} {U₁ : Matrix (Fin 3) k ℝ}
    {V₁ : Matrix (Fin 2) k' ℝ} {S₁ : Matrix k k' ℝ} {Y₁ : Matrix (Fin 3) (Fin 2) ℝ}
    (hs : IsMatrixImplicitBUGStep (fun (_ : ℝ) (Z : Matrix (Fin 3) (Fin 2) ℝ) =>
      (Mₐ μ) * Z + Z * Nₐ lam) ε τ ϑ t₁ h !![c; s; s] 1 !![c'; t] K₁ L₁ U₁ V₁ S₁ Y₁)
    (hU₁ : ∃ R₀ R₁ : Matrix (Fin 1) k ℝ, U₁ = !![c; s; s] * R₀ + K₁ * R₁)
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q * Q = Q) (hQt : Qᵀ = Q) :
    1 / 3 ≤ ‖U₁ * S₁ * V₁ᵀ * Q - Xₐ‖
```

The start error `‖Y₀ - X‖² = 2 (1 - c c')` tends to zero while the hypotheses are kept by
`lam → ∞`.

**The S-step is an energy projection.** For `F(Z) = -BᵀB Z - Z CᵀC` the backward Euler step
`A + h (BᵀB A + A CᵀC) = Y₀` of the full matrix is the minimizer of a quadratic functional
with the energy `E(Z) = ‖Z‖² + h ‖B Z‖² + h ‖Z Cᵀ‖²`. The S-step is the Galerkin equation of the
same problem on the space `{U₁ G V₁ᵀ}` of the bases after the step. Hence, whatever the bases
are, in the file [`Research/ImplicitBUGEnergyProjection.lean`](../LeanDLRA/Research/ImplicitBUGEnergyProjection.lean):

`IsMatrixImplicitBUGStep.energy_sub_le_of_sylvester` in [`LeanDLRA/Research/ImplicitBUGEnergyProjection.lean`, lines 253–261](../LeanDLRA/Research/ImplicitBUGEnergyProjection.lean#L253-L261):

```lean
theorem IsMatrixImplicitBUGStep.energy_sub_le_of_sylvester
    (hs : IsMatrixImplicitBUGStep (fun (_ : ℝ) (Z : Matrix m n ℝ) =>
      -(Bᵀ * B * Z) - Z * (Cᵀ * C)) ε τ ϑ t₁ h U₀ S₀ V₀ K₁ L₁ U₁ V₁ S₁ Y₁) (hh : 0 ≤ h)
    {A : Matrix m n ℝ} (hA : A + h • (Bᵀ * B * A + A * (Cᵀ * C)) = U₀ * S₀ * V₀ᵀ)
    (G : Matrix k₁ k₂ ℝ) :
    ‖U₁ * S₁ * V₁ᵀ - A‖ ^ 2 + h * ‖B * (U₁ * S₁ * V₁ᵀ - A)‖ ^ 2 +
        h * ‖(U₁ * S₁ * V₁ᵀ - A) * Cᵀ‖ ^ 2 ≤
      ‖U₁ * G * V₁ᵀ - A‖ ^ 2 + h * ‖B * (U₁ * G * V₁ᵀ - A)‖ ^ 2 +
        h * ‖(U₁ * G * V₁ᵀ - A) * Cᵀ‖ ^ 2
```

So `U₁ S₁ V₁ᵀ` is the best approximation of the full backward Euler step in this space in the
energy norm; the stiffness enters the error of the step only through the energy distance of `A`
to the space of the bases, and no bound of `B` or `C` is used. The nearest published statement of
this form is the energy-best approximation in the norm of `I + h B` of the projected step in the
preprint version of [KieriVandereycken2019].

**Rational Krylov bases: the error is an ADI residual.** The equation for `A` is a Sylvester
equation with the right-hand side `U₀ S₀ V₀ᵀ` of rank `r`. If the bases after the step contain
the shifted resolvents of the old bases (a rational Krylov space), the factored alternating
direction implicit (ADI) iteration with `k` pairs of shifts lies in the space, and the energy
error of the step against the full backward Euler step is at most the squared norm of the ADI
residual `Ûₖ S₀ V̂ₖᵀ`, `Ûₖ = ∏ⱼ (h BᵀB + 1 - tⱼ) (h BᵀB + sⱼ)⁻¹ U₀` and likewise `V̂ₖ`
([`Research/ImplicitBUGRationalKrylov.lean`](../LeanDLRA/Research/ImplicitBUGRationalKrylov.lean); ADI: Beckermann and Townsend,
arXiv 1609.09494, Theorem 2.1 and Corollary 3.2):

`IsMatrixImplicitBUGStep.energy_sub_le_sq_norm_adi_of_sylvester` in [`LeanDLRA/Research/ImplicitBUGRationalKrylov.lean`, lines 215–227](../LeanDLRA/Research/ImplicitBUGRationalKrylov.lean#L215-L227):

```lean
theorem IsMatrixImplicitBUGStep.energy_sub_le_sq_norm_adi_of_sylvester
    (hs : IsMatrixImplicitBUGStep (fun (_ : ℝ) (Z : Matrix m n ℝ) =>
      -(Bᵀ * B * Z) - Z * (Cᵀ * C)) ε τ ϑ t₁ h U₀ S₀ V₀ K₁ L₁ U₁ V₁ S₁ Y₁) (hh : 0 ≤ h)
    {A : Matrix m n ℝ} (hA : A + h • (Bᵀ * B * A + A * (Cᵀ * C)) = U₀ * S₀ * V₀ᵀ)
    {k : ℕ} {s t : ℕ → ℝ} {Uh : ℕ → Matrix m (Fin r) ℝ} {Vh : ℕ → Matrix n (Fin r) ℝ}
    {R : ℕ → Matrix k₁ (Fin r) ℝ} {T : ℕ → Matrix k₂ (Fin r) ℝ}
    (hU0 : Uh 0 = U₀) (hV0 : Vh 0 = V₀)
    (hR : ∀ j < k, s j • (U₁ * R j) + h • (Bᵀ * B * (U₁ * R j)) = Uh j)
    (hT : ∀ j < k, t j • (V₁ * T j) + h • (Cᵀ * C * (V₁ * T j)) = Vh j)
    (hUh : ∀ j < k, Uh (j + 1) = Uh j - (s j + t j - 1) • (U₁ * R j))
    (hVh : ∀ j < k, Vh (j + 1) = Vh j - (s j + t j - 1) • (V₁ * T j)) :
    ‖U₁ * S₁ * V₁ᵀ - A‖ ^ 2 + h * ‖B * (U₁ * S₁ * V₁ᵀ - A)‖ ^ 2 +
        h * ‖(U₁ * S₁ * V₁ᵀ - A) * Cᵀ‖ ^ 2 ≤ ‖Uh k * S₀ * (Vh k)ᵀ‖ ^ 2
```

In the `3 × 2` family of the previous paragraph, where every step with the column basis in the
span of `U₀` and `K₁` loses `1 / 3`, the step with the resolvent bases is within
`‖Y₀ - X‖ + 2 abs (s t)` of the solution for all `h`, `μ`, `lam ≥ 0`
(`RationalKrylovExample.exists_isMatrixImplicitBUGStep_norm_sub_le`). The run with truncation
tolerances stays within `∑ (δⱼ + ϑⱼ)` of backward Euler on the full matrix
(`norm_implicitBUG_run_sub_le_of_sylvester_residual`), where `δⱼ` bounds a residual of step `j`.

**Damped a posteriori bounds.** Let `𝒫 Z = Z - h M Z + h Z CᵀC` be the operator of a backward
Euler step and `R = 𝒫⁻¹`. For any sequence `Y_j` with residuals `ρ_j = Y_j - 𝒫 Y_{j+1}` and a
backward Euler reference `𝒫 X_{j+1} = X_j + δ_j` the error is
`R^N (Y₀ - X₀) - ∑ R^{N-j} (ρ_j + δ_j)`, so each local residual is damped by the steps that follow
it. In [`Research/ImplicitBUGStiffDamped.lean`](../LeanDLRA/Research/ImplicitBUGStiffDamped.lean) the exact representation holds for any
sequence, with no hypothesis on the integrator, the truncation or the tolerance, and the powers of
`R` are bounded by the powers of the two one-sided resolvents `(1 - h M)⁻¹` and `(1 + h CᵀC)⁻¹`,
applied to factors of a low-rank matrix one side at a time:

`ImplicitBUGStiffDamped.sub_eq_sub_sum_of_backwardEuler` in [`LeanDLRA/Research/ImplicitBUGStiffDamped.lean`, lines 188–197](../LeanDLRA/Research/ImplicitBUGStiffDamped.lean#L188-L197):

```lean
theorem sub_eq_sub_sum_of_backwardEuler {N : ℕ} {Y X δ E : ℕ → Matrix m n ℝ}
    {W : ℕ → ℕ → Matrix m n ℝ} (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hh : 0 ≤ h)
    (hX : ∀ j < N, X (j + 1) - h • (M * X (j + 1)) + h • (X (j + 1) * (Cᵀ * C)) = X j + δ j)
    (hE0 : E 0 = Y 0 - X 0)
    (hE : ∀ i < N, E (i + 1) - h • (M * E (i + 1)) + h • (E (i + 1) * (Cᵀ * C)) = E i)
    (hW0 : ∀ j < N, W j 0 =
      Y j - (Y (j + 1) - h • (M * Y (j + 1)) + h • (Y (j + 1) * (Cᵀ * C))) + δ j)
    (hW : ∀ j < N, ∀ i < N - j,
      W j (i + 1) - h • (M * W j (i + 1)) + h • (W j (i + 1) * (Cᵀ * C)) = W j i) :
    Y N - X N = E N - ∑ j ∈ range N, W j (N - j)
```

`ImplicitBUGStiffDamped.norm_sub_le_min_add_sum_min_of_backwardEuler` in [`LeanDLRA/Research/ImplicitBUGStiffDamped.lean`, lines 399–408](../LeanDLRA/Research/ImplicitBUGStiffDamped.lean#L399-L408):

```lean
theorem norm_sub_le_min_add_sum_min_of_backwardEuler {ι : Type*} (s : Finset ι) {N : ℕ}
    {Y X δ : ℕ → Matrix m n ℝ} {P : ℕ → ι → Matrix m n ℝ}
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hh : 0 ≤ h)
    (hX : ∀ j < N, X (j + 1) - h • (M * X (j + 1)) + h • (X (j + 1) * (Cᵀ * C)) = X j + δ j)
    (hP : ∀ j < N, ∑ a ∈ s, P j a =
      Y j - (Y (j + 1) - h • (M * Y (j + 1)) + h • (Y (j + 1) * (Cᵀ * C))) + δ j) :
    ‖Y N - X N‖ ≤
      min ‖(1 - h • M)⁻¹ ^ N * (Y 0 - X 0)‖ ‖(Y 0 - X 0) * (1 + h • (Cᵀ * C))⁻¹ ^ N‖ +
      ∑ j ∈ range N, ∑ a ∈ s, min ‖(1 - h • M)⁻¹ ^ (N - j) * P j a‖
        ‖P j a * (1 + h • (Cᵀ * C))⁻¹ ^ (N - j)‖
```

In the second theorem the sum is over any splitting `ρ_j + δ_j = ∑_a P_{j,a}`, and each part takes
the better of the two resolvent powers. For `F(Z) = -BᵀB Z - Z CᵀC` the file
[`Research/ImplicitBUGTwoSidedDamped.lean`](../LeanDLRA/Research/ImplicitBUGTwoSidedDamped.lean) splits the residuals with partitions of
unity, one acting on each side, before the choice of the side is made part by part:

`ImplicitBUGTwoSidedDamped.norm_sub_le_min_add_sum_min_of_sylvester` in [`LeanDLRA/Research/ImplicitBUGTwoSidedDamped.lean`, lines 94–102](../LeanDLRA/Research/ImplicitBUGTwoSidedDamped.lean#L94-L102):

```lean
theorem norm_sub_le_min_add_sum_min_of_sylvester {ι : Type*} (s : Finset ι) {N : ℕ}
    {Y X δ : ℕ → Matrix m n ℝ} {P : ℕ → ι → Matrix m n ℝ} (hh : 0 ≤ h)
    (hX : ∀ j < N, X (j + 1) + h • (Bᵀ * B * X (j + 1) + X (j + 1) * (Cᵀ * C)) = X j + δ j)
    (hP : ∀ j < N, ∑ a ∈ s, P j a =
      Y j - (Y (j + 1) + h • (Bᵀ * B * Y (j + 1) + Y (j + 1) * (Cᵀ * C))) + δ j) :
    ‖Y N - X N‖ ≤
      min ‖(1 + h • (Bᵀ * B))⁻¹ ^ N * (Y 0 - X 0)‖ ‖(Y 0 - X 0) * (1 + h • (Cᵀ * C))⁻¹ ^ N‖ +
      ∑ j ∈ range N, ∑ a ∈ s, min ‖(1 + h • (Bᵀ * B))⁻¹ ^ (N - j) * P j a‖
        ‖P j a * (1 + h • (Cᵀ * C))⁻¹ ^ (N - j)‖
```

The resolvent `(1 + h BᵀB)⁻¹` and its complement `h BᵀB (1 + h BᵀB)⁻¹` form such a partition
(`norm_sub_le_sum_min_add_sum_min_of_sylvester_resolvent`).

**Error inside and outside the column space.** With `A_j` a reference with
`𝒫 A_{j+1} = A_j + g_j + δ_j` and orthogonal projectors `T_j` acting from the left with
`T_j Y_j = Y_j`, the error splits orthogonally,
`‖Y_j - A_j‖² = ‖Y_j - T_j A_j‖² + ‖A_j - T_j A_j‖²`, into the distance to the best approximation
of the reference with columns in the range of `T_j` and the part of the reference outside it.
In [`Research/ImplicitBUGStiffColumnSpace.lean`](../LeanDLRA/Research/ImplicitBUGStiffColumnSpace.lean), with `W_j` the backward Euler step
of the full problem from `Y_j` and `γ_j ≥ ‖T_{j+1} (1 - T_j)‖₂` the rotation of the range:

`ImplicitBUGStiffColumnSpace.norm_sub_proj_mul_le_add_sum_of_backwardEuler` in [`LeanDLRA/Research/ImplicitBUGStiffColumnSpace.lean`, lines 300–309](../LeanDLRA/Research/ImplicitBUGStiffColumnSpace.lean#L300-L309):

```lean
theorem norm_sub_proj_mul_le_add_sum_of_backwardEuler
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x)) (hh : 0 ≤ h)
    (hT : ∀ j ≤ N, IsOrthProjMat (T j))
    (hW : ∀ j < N, W j - h • (M * W j) + h • (W j * (Cᵀ * C)) = Y j + g j)
    (hA : ∀ j < N,
      A (j + 1) - h • (M * A (j + 1)) + h • (A (j + 1) * (Cᵀ * C)) = A j + g j + δ j)
    (hγ : ∀ j < N, specNorm (T (j + 1) * (1 - T j)) ≤ γ j) :
    ‖Y N - T N * A N‖ ≤ ‖Y 0 - T 0 * A 0‖ + ∑ j ∈ range N,
      ((h * μ + γ j) * ‖A j - T j * A j‖ + ‖δ j‖ + ‖Y (j + 1) - T (j + 1) * W j‖)
```

For a run with truncation `Y_{j+1} = T_{j+1} Ŷ_{j+1}` the last term is at most the local error
`‖Ŷ_{j+1} - W_j‖` before the truncation: the truncated parts do not enter. What enters instead is
the part of the reference outside the range, weighted by `h μ` and the rotation; neither `C` nor a
singular value enters (`norm_implicitBUG_truncated_run_sub_le_sqrt_of_sylvester`).

**Angles to the best-approximation column space.** The file
[`Research/ImplicitBUGStiffColumnAngle.lean`](../LeanDLRA/Research/ImplicitBUGStiffColumnAngle.lean) compares the part `‖A_j - T_j A_j‖` and
the rotation with the same quantities for the projectors `P_j` onto the dominant left singular
vectors of `A_j`: with `s_j` the sine of the largest angle between the two ranges,
`‖A_j - T_j A_j‖ ≤ ‖A_j - P_j A_j‖ + s_j ‖P_j A_j‖` and
`‖T_{j+1} (1 - T_j)‖₂ ≤ ‖P_{j+1} (1 - P_j)‖₂ + s_{j+1} + s_j`.

`ImplicitBUGStiffColumnAngle.norm_sub_proj_mul_le_add_sum_of_backwardEuler_of_specNorm_le` in [`LeanDLRA/Research/ImplicitBUGStiffColumnAngle.lean`, lines 148–160](../LeanDLRA/Research/ImplicitBUGStiffColumnAngle.lean#L148-L160):

```lean
theorem norm_sub_proj_mul_le_add_sum_of_backwardEuler_of_specNorm_le
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x)) (hh : 0 ≤ h)
    (hT : ∀ j ≤ N, IsOrthProjMat (T j)) (hP : ∀ j ≤ N, IsOrthProjMat (P j))
    (hW : ∀ j < N, W j - h • (M * W j) + h • (W j * (Cᵀ * C)) = Y j + g j)
    (hA : ∀ j < N,
      A (j + 1) - h • (M * A (j + 1)) + h • (A (j + 1) * (Cᵀ * C)) = A j + g j + δ j)
    (hγ : ∀ j < N, specNorm (P (j + 1) * (1 - P j)) ≤ γ j)
    (hs : ∀ j ≤ N, specNorm ((1 - T j) * P j) ≤ s j)
    (hs' : ∀ j ≤ N, specNorm (T j * (1 - P j)) ≤ s j) :
    ‖Y N - T N * A N‖ ≤ ‖Y 0 - T 0 * A 0‖ + ∑ j ∈ range N,
      ((h * μ + (γ j + s j + s (j + 1))) * (‖A j - P j * A j‖ + s j * ‖P j * A j‖) + ‖δ j‖ +
        ‖Y (j + 1) - T (j + 1) * W j‖)
```

The angles cannot be removed. The last section of the file gives a stationary reference and a
stationary sequence that is reproduced exactly by a backward Euler step followed by the
truncation to the dominant left singular vector, with `M = 0`, no defect and no local error, and
whose distance from the reference is at least `δ/(δ² + w)` times the error of a rank-one
approximation, where `w` is the quotient of the weights `h λ/(1 + h λ)` of the slowest and of the
fastest row mode:

`ImplicitBUGStiffColumnAngleExample.mul_norm_reference_sub_rankOne_lt_norm_sub` in [`LeanDLRA/Research/ImplicitBUGStiffColumnAngle.lean`, lines 328–330](../LeanDLRA/Research/ImplicitBUGStiffColumnAngle.lean#L328-L330):

```lean
theorem mul_norm_reference_sub_rankOne_lt_norm_sub {c K : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hK0 : 0 ≤ K) (hK : 4 * K * c < 1) :
    K * ‖Aᵍ[c, 1, c] - Xᵍ[c, 1, c]‖ < ‖Yᵍ[c] - Aᵍ[c, 1, c]‖
```

So the run bound of `ImplicitBUGStiffColumnSpace` does not hold with `‖A_j - T_j A_j‖` replaced by
a multiple of the error of the best approximation with a constant that depends neither on the
stiff operator nor on the step size.

**Weighted norms on the rows.** Let `S` commute with `CᵀC`. A backward Euler step commutes with
the multiplication by `S` from the right, and so does a projector acting from the left; hence
every bound of the previous two paragraphs holds verbatim in the weighted norm `‖Z S‖`
([`Research/ImplicitBUGStiffWeighted.lean`](../LeanDLRA/Research/ImplicitBUGStiffWeighted.lean)). For `M = 0` the truncation itself has a
weight: with `R Rᵀ = (1 + h CᵀC)⁻¹` and `S Sᵀ = 1 - R Rᵀ = h CᵀC (1 + h CᵀC)⁻¹` the backward Euler
step `W` from `Y` satisfies `W - A₁ = E R Rᵀ` for `E = Y - A`, and

`ImplicitBUGStiffWeighted.sq_norm_sub_mul_eq` in [`LeanDLRA/Research/ImplicitBUGStiffWeighted.lean`, lines 134–136](../LeanDLRA/Research/ImplicitBUGStiffWeighted.lean#L134-L136):

```lean
theorem sq_norm_sub_mul_eq [DecidableEq n] (hSR : S * Sᵀ + R * Rᵀ = 1) (z E : Matrix m n ℝ) :
    ‖z - E * (R * Rᵀ)‖ ^ 2 =
      ‖z * S‖ ^ 2 + ‖(z - E) * R‖ ^ 2 + (‖E * (R * Rᵀ)‖ ^ 2 - ‖E * R‖ ^ 2)
```

so a step `Y₁` that is at most as far from `W` as a competitor `Z` (for the truncation to rank
`r`: every matrix of rank `r`, in particular the old value) satisfies
`‖(Y₁ - A₁) S‖² + ‖(Y₁ - A₁ - E) R‖² ≤ ‖(Z - A₁) S‖² + ‖(Z - A₁ - E) R‖²`. For a stationary
reference the error in the norm `‖Z S‖` does not increase, whatever `C` and `h` are:

`ImplicitBUGStiffWeighted.norm_sub_mul_le_of_norm_sub_le_of_stationary` in [`LeanDLRA/Research/ImplicitBUGStiffWeighted.lean`, lines 256–260](../LeanDLRA/Research/ImplicitBUGStiffWeighted.lean#L256-L260):

```lean
theorem norm_sub_mul_le_of_norm_sub_le_of_stationary [DecidableEq n] {A : Matrix m n ℝ}
    (hSR : S * Sᵀ + R * Rᵀ = 1) (hG : (1 + h • (Cᵀ * C)) * (R * Rᵀ) = 1)
    (hW : ∀ j < N, W j + h • (W j * (Cᵀ * C)) = Y j + h • (A * (Cᵀ * C)))
    (hstep : ∀ j < N, ‖Y (j + 1) - W j‖ ≤ ‖Y j - W j‖) :
    ‖(Y N - A) * S‖ ≤ ‖(Y 0 - A) * S‖
```

For a moving reference it grows at most by the weighted increments of the reference that the
competitor does not follow (`norm_sub_mul_le_add_sum_of_norm_sub_le`). The examples of the file
are a stationary relaxation with two row modes whose stationary truncated sequence is far from
the best approximation in the Frobenius norm and is the best approximation in the weighted norm,
and one whose stationary sequence is the best approximation in the Frobenius norm and not in the
weighted norm.

**The results side by side.** `e₀ = ‖Y₀ - X₀‖`; "one-sided" means stiffness on the rows only
(`-CᵀC`), "two-sided" on rows and columns; `κ`, `ω`, `d` are the bounds of the smooth reference
above; `ϑ_j` are the truncation tolerances.

| Setting | What is proved | Constants | File |
|---|---|---|---|
| one-sided, `M = diag(0, -1)`, `N = diag(0, -lam)`, one step, `2 × 2`, rank `1` | counterexample: no `C₁ e₀ + C₂ h²` uniform in `lam` | loss `2h / 25`, `h lam s² = 1` | [`Research/ImplicitBUGStiffRows.lean`](../LeanDLRA/Research/ImplicitBUGStiffRows.lean) |
| one-sided, the same family, runs | bound uniform in `lam` | `4 e₀ + 18 (1 + n h) h`, `h ≤ 1`, `c ≥ 1/2` | [`Research/ImplicitBUGStiffRowsRun.lean`](../LeanDLRA/Research/ImplicitBUGStiffRowsRun.lean) |
| one-sided, kernel class `C Q = 0`, rows of the reference in the range of `Q`, any rank | run bound | `e₀' + 2 h μ ‖Y₀‖ + (1 + 4 h μ √N) √((1 + 5 h μ)^N) ‖Y₀ (1 - Q)‖`, `h μ ≤ 1` | [`Research/ImplicitBUGWeightedRows.lean`](../LeanDLRA/Research/ImplicitBUGWeightedRows.lean) |
| one-sided, smooth rows (`‖X CᵀC‖ ≤ κ`, `‖X₁ - X₀‖ ≤ h ω`, defect `d`) | run bound | `(1 + 9 h μ)^N (e₀ + 2 h μ ‖Y₀‖ + N (2 d + 2 h μ h (7 κ + 3 ω)))`, `h μ ≤ 1/8` | [`Research/ImplicitBUGSmoothRows.lean`](../LeanDLRA/Research/ImplicitBUGSmoothRows.lean) |
| one-sided, smooth rows, truncation, exact solution | run bound | the same plus `2 ∑ ϑ_j`; `d = K₂ h²` for an exact solution | [`Research/ImplicitBUGStiffTruncation.lean`](../LeanDLRA/Research/ImplicitBUGStiffTruncation.lean) |
| one-sided, one step against backward Euler of the full problem | local error bound | `(27/4 + 2 h μ) h μ λ`, no restriction on `h μ` | [`Research/ImplicitBUGStiffLocal.lean`](../LeanDLRA/Research/ImplicitBUGStiffLocal.lean) |
| one-sided, runs, sharp factor | factor one on `e₀`; closed form | `e₀ + ∑ (‖δ_j‖ + ϑ_j + c h μ λ_j)`; growth `(1 + c² (h μ)²/16)^N` | [`Research/ImplicitBUGStiffSharpRun.lean`](../LeanDLRA/Research/ImplicitBUGStiffSharpRun.lean) |
| one-sided, semilinear `G(Z) - Z CᵀC` | run bound with `ℓ` | factors `(1 - h ℓ)⁻¹` | [`Research/ImplicitBUGStiffSemilinear.lean`](../LeanDLRA/Research/ImplicitBUGStiffSemilinear.lean) |
| two-sided `N Z + Z N`, one step, `2 × 2`, rank `1` | counterexample: no `C₁ e₀ + C₂ h` uniform in `lam` | loss `1 / 11` for every `h > 0`, `h lam s⁶ = 1` | [`Research/ImplicitBUGStiffTwoSided.lean`](../LeanDLRA/Research/ImplicitBUGStiffTwoSided.lean) |
| two-sided, bases augmented, `3 × 2`, rank `1` | counterexample: augmentation does not remove the loss | loss `1 / 3` for every `h` | [`Research/ImplicitBUGStiffAugmented.lean`](../LeanDLRA/Research/ImplicitBUGStiffAugmented.lean) |
| two-sided, `-BᵀB Z - Z CᵀC`, one step | S-step is the energy projection of the full step | equality of energies | [`Research/ImplicitBUGEnergyProjection.lean`](../LeanDLRA/Research/ImplicitBUGEnergyProjection.lean) |
| two-sided, rational Krylov bases | energy error at most the squared ADI residual | example: `‖Y₀ - X‖ + 2 abs (s t)` | [`Research/ImplicitBUGRationalKrylov.lean`](../LeanDLRA/Research/ImplicitBUGRationalKrylov.lean) |
| one- and two-sided, any sequence | exact damped representation; damped a posteriori bounds | minimum of two resolvent powers, part by part | [`Research/ImplicitBUGStiffDamped.lean`](../LeanDLRA/Research/ImplicitBUGStiffDamped.lean), [`Research/ImplicitBUGTwoSidedDamped.lean`](../LeanDLRA/Research/ImplicitBUGTwoSidedDamped.lean) |
| one-sided, truncation by left projectors | error inside and outside the column space; run bound | `(h μ + γ_j) ‖A_j - T_j A_j‖` per step | [`Research/ImplicitBUGStiffColumnSpace.lean`](../LeanDLRA/Research/ImplicitBUGStiffColumnSpace.lean) |
| the same, against the best approximation | comparison through angles; counterexample without angles | `‖A - T A‖ ≤ ‖A - P A‖ + s ‖P A‖` | [`Research/ImplicitBUGStiffColumnAngle.lean`](../LeanDLRA/Research/ImplicitBUGStiffColumnAngle.lean) |
| the same, weighted norm `‖Z S‖` | stationary reference: error not increasing; Frobenius counterexample | factor one | [`Research/ImplicitBUGStiffWeighted.lean`](../LeanDLRA/Research/ImplicitBUGStiffWeighted.lean) |
| two-sided `-BᵀB Z - Z CᵀC`, runs with truncation by orthogonal projectors | summable stiff energies: `‖Y_N‖²/2 + ∑ h (‖B Y_{j+1}‖² + ‖Y_{j+1} Cᵀ‖²) ≤ ‖Y₀‖²/2`; run bound with residuals `a ‖Y_j‖ + b (energy)^{1/2}` | `N a ‖Y₀‖ + b (E₀^{1/2} + (N/2)^{1/2} ‖Y₀‖)`, `E₀` the stiff energy of `Y₀` | [`Research/ImplicitBUGRunEnergy.lean`](../LeanDLRA/Research/ImplicitBUGRunEnergy.lean), [section 3.9](#39-optimality-of-low-rank-time-integration) |
| one-sided `M Z - Z CᵀC`, implicit midpoint Galerkin steps, any sequence | run bounds with factor one; Galerkin step quasi-optimal in the energy norm | `1 + τ μ`; local terms computable | [`Research/ImplicitMidpointBUGStiff.lean`](../LeanDLRA/Research/ImplicitMidpointBUGStiff.lean), [section 7.8](#78-implicit-midpoint-galerkin-steps-for-a-stiff-row-operator) |
| a field `S + G`, any step | comparison of a Galerkin substep with a reference | `(1 - h ℓ)`, defect, block `P S (1 - P) u₁` | [`Stiff/ImplicitGalerkinTangential.lean`](../LeanDLRA/Stiff/ImplicitGalerkinTangential.lean) |

What is not shown. The one-step counterexamples are for `2 × 2` and `3 × 2` matrices of rank `1`.
The run bounds hold in the classes of the table: the core does not show a stiffness-uniform bound
for a run of the integrator for stiffness on both sides, or for one-sided stiffness with a
reference whose rows are neither in the kernel nor smooth. The weighted functional of the kernel
class and the weighted norm of the last rows are tools for the stationary reference, not a bound
for a moving one. The a posteriori bounds are for any sequence and are not bounds for the
integrator before the residuals are bounded. The constants (`4`, `18`, `5`, `27 / 4`, `9`) are
those of the proofs.

Runs with truncation for `-BᵀB Z - Z CᵀC` with summable stiff energies are in [section
3.9](#39-optimality-of-low-rank-time-integration); the implicit midpoint rule is in section 7.8.

Literature. The run device of the sharp-factor rows (compare each step with the backward Euler
step of the full problem from the same start value, propagate by the contractive full scheme) is
that of the analysis of parametrized implicit integrators in [LubichNick2025], Theorem 5.1 (arXiv
2501.12118), and of Feischl, Lasser, Lubich and Nick, arXiv 2403.19234, §9.5.3; their local terms
are defect sizes that are available a posteriori. For the BUG step the files bound the local term
a priori, uniformly in the stiff operator and the singular values and without a step-size
restriction; the nearest published local bound for a compressed implicit Euler step depends on the
spectral radius of the stiff matrix (Kieri and Vandereycken, preprint 2017, Theorem 9, which is
not in [KieriVandereycken2019]). Run bounds uniform in the stiffness are published for other
integrators: Ostermann, Piazzola and Walach, arXiv 1803.10473, Theorem 1; Scalone and Guglielmi,
arXiv 2602.07437, Theorem 1; Hu and Yu, arXiv 2610.41606, Theorems 5.2 and 6.2. For BUG
integrators, Hauck, Kusch and Schotthöfer (arXiv 2608.27749, §8.2) and the review of Einkemmer et
al., arXiv 2412.05912, §8, say that no rigorous error bound is available. That the
projector-splitting and BUG integrators are not robust to stiffness in general is observed
numerically, with accurate substeps, in [CarrelVandereycken2023], §2.3 and Figure 1; the
counterexamples above are proved and show the mechanism (the compression `V₀ᵀ N V₀`). For
stiffness on both sides the loss is a damping, consistent with published unconditional norm
stability of a low-rank integrator (Saha, Yang and Yin, arXiv 2610.18419, Theorem 3.6). Published
a posteriori bounds for time-dependent problems damp propagated residuals by scalars (Zhang, Chen,
Vanden-Eijnden and Peherstorfer, arXiv 2404.01145, Proposition 6; Lakkis, Makridakis and Pryer,
arXiv 0709.0916) or by the norms of both propagators (Kirsten and Simoncini, arXiv 1905.12119,
Proposition 5.3), or drop the damping (Koskela and Mena, arXiv 1705.07507); for Sylvester-type
backward Euler the files bound each propagated residual by the better one-sided resolvent power
applied to it. The module docstrings cite [CerutiLubich2022] and [CerutiKuschLubich2022] for the
integrator.

### 7.8 Implicit midpoint Galerkin steps for a stiff row operator

For `F(Z) = M Z - Z CᵀC` with `M` dissipative and bounded by `μ` and `C` arbitrary, the file
[`Research/ImplicitMidpointBUGStiff.lean`](../LeanDLRA/Research/ImplicitMidpointBUGStiff.lean) studies runs of a BUG-type step whose
substeps are resolvent solves. The implicit midpoint step of size `2 τ` from `Y` is `2 W - Y`,
where `W` is the backward Euler step of size `τ` from `Y` (the value at the midpoint). The
reflection `Y ↦ 2 W - Y` does not increase the Frobenius norm
(`ImplicitMidpointBUGStiff.sq_norm_two_smul_sub_add_le_of_backwardEuler`: `‖2 W - R‖² + 4 τ ‖W Cᵀ‖²
≤ ‖R‖²`). So the error of any sequence against a reference that satisfies the implicit midpoint
rule up to defects `d_j` is the start error plus the defects plus the sum of the local errors,
with the factor one on the start error and no restriction on the step size:

`ImplicitMidpointBUGStiff.norm_sub_le_add_sum_of_implicitMidpoint` in [`LeanDLRA/Research/ImplicitMidpointBUGStiff.lean`, lines 141–147](../LeanDLRA/Research/ImplicitMidpointBUGStiff.lean#L141-L147):

```lean
theorem norm_sub_le_add_sum_of_implicitMidpoint {N : ℕ} {Y W X d : ℕ → Matrix m n ℝ}
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hτ : 0 ≤ τ)
    (hW : ∀ j < N, W j - τ • (M * W j) + τ • (W j * (Cᵀ * C)) = Y j)
    (hX : ∀ j < N, X (j + 1) - X j - (2 * τ) • (M * ((1 / 2 : ℝ) • (X j + X (j + 1))) -
      (1 / 2 : ℝ) • (X j + X (j + 1)) * (Cᵀ * C)) = d j) :
    ‖Y N - X N‖ ≤
      ‖Y 0 - X 0‖ + ∑ j ∈ range N, (‖d j‖ + ‖Y (j + 1) - ((2 : ℝ) • W j - Y j)‖)
```

A low-rank step that computes the midpoint value `Ym` by a Galerkin backward Euler step in a space
of matrices `P Z Q` has twice the error of this Galerkin step as its local error
(`‖Y (j+1) - (2 Ym j - Y j)‖ ≤ ϑ j`), and the Galerkin step is quasi-optimal in the energy norm
`(‖Z‖² + τ ‖Z Cᵀ‖²)^{1/2}`:

`ImplicitMidpointBUGStiff.sqrt_sq_norm_galerkin_sub_add_le` in [`LeanDLRA/Research/ImplicitMidpointBUGStiff.lean`, lines 172–180](../LeanDLRA/Research/ImplicitMidpointBUGStiff.lean#L172-L180):

```lean
theorem sqrt_sq_norm_galerkin_sub_add_le {P : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x)) (hτ : 0 ≤ τ)
    (hPt : Pᵀ = P) (hQt : Qᵀ = Q) {Y₀ Yg W Z : Matrix m n ℝ}
    (gEq : Yg = P * (Y₀ + τ • (M * Yg - Yg * (Cᵀ * C))) * Q) (gP : P * Yg = Yg)
    (gQ : Yg * Q = Yg) (hW : W - τ • (M * W) + τ • (W * (Cᵀ * C)) = Y₀)
    (zP : P * Z = Z) (zQ : Z * Q = Z) :
    √(‖Yg - Z‖ ^ 2 + τ * ‖(Yg - Z) * Cᵀ‖ ^ 2) ≤
      (1 + τ * μ) * √(‖W - Z‖ ^ 2 + τ * ‖(W - Z) * Cᵀ‖ ^ 2)
```

Here `Yg` is the Galerkin step, `W` the backward Euler step, and `Z` any matrix in the Galerkin
space. The constant is `1 + τ μ`, and no singular value and no norm of `C` enters. The run bound
with a Galerkin space `P j`, `Q j` that contains a matrix `Z j`:

`ImplicitMidpointBUGStiff.norm_galerkinMidpoint_run_sub_le` in [`LeanDLRA/Research/ImplicitMidpointBUGStiff.lean`, lines 317–327](../LeanDLRA/Research/ImplicitMidpointBUGStiff.lean#L317-L327):

```lean
theorem norm_galerkinMidpoint_run_sub_le
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x)) (hτ : 0 ≤ τ)
    (hstep : ∀ j < N, (P j)ᵀ = P j ∧ (Q j)ᵀ = Q j ∧ P j * Ym j = Ym j ∧ Ym j * Q j = Ym j ∧
      Ym j = P j * (Y j + τ • (M * Ym j - Ym j * (Cᵀ * C))) * Q j ∧ P j * Z j = Z j ∧
      Z j * Q j = Z j ∧ ‖Y (j + 1) - ((2 : ℝ) • Ym j - Y j)‖ ≤ ϑ j)
    (hW : ∀ j < N, W j - τ • (M * W j) + τ • (W j * (Cᵀ * C)) = Y j)
    (hX : ∀ j < N, X (j + 1) - X j - (2 * τ) • (M * ((1 / 2 : ℝ) • (X j + X (j + 1))) -
      (1 / 2 : ℝ) • (X j + X (j + 1)) * (Cᵀ * C)) = d j) :
    ‖Y N - X N‖ ≤ ‖Y 0 - X 0‖ + ∑ j ∈ range N, (‖d j‖ + ϑ j +
      2 * ((2 + τ * μ) * √(‖W j - Z j‖ ^ 2 + τ * ‖(W j - Z j) * Cᵀ‖ ^ 2)))
```

For bases built from two levels of K- and L-steps the combination `YK + YL - Y₁` of the
level-two K- and L-steps and the level-one Galerkin step lies in the Galerkin space, and its
residual in the equation of the full problem is a sum of two terms that are computable along the
run:

`ImplicitMidpointBUGStiff.sqrt_sq_norm_backwardEuler_sub_combination_add_le` in [`LeanDLRA/Research/ImplicitMidpointBUGStiff.lean`, lines 284–293](../LeanDLRA/Research/ImplicitMidpointBUGStiff.lean#L284-L293):

```lean
theorem sqrt_sq_norm_backwardEuler_sub_combination_add_le
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hτ : 0 ≤ τ) (yP : P₁ * Y₀ = Y₀)
    (yQ : Y₀ * Q₁ = Y₀)
    (kEq : YK = Y₀ + τ • ((M * YK - YK * (Cᵀ * C)) * Q₁)) (kQ : YK * Q₁ = YK)
    (lEq : YL = Y₀ + τ • (P₁ * (M * YL - YL * (Cᵀ * C)))) (lP : P₁ * YL = YL)
    (sEq : Y₁ = P₁ * (Y₀ + τ • (M * Y₁ - Y₁ * (Cᵀ * C))) * Q₁) (sP : P₁ * Y₁ = Y₁)
    (sQ : Y₁ * Q₁ = Y₁) (hW : W - τ • (M * W) + τ • (W * (Cᵀ * C)) = Y₀) :
    √(‖W - (YK + YL - Y₁)‖ ^ 2 + τ * ‖(W - (YK + YL - Y₁)) * Cᵀ‖ ^ 2) ≤
      ‖τ • (M * (YL - Y₁) - P₁ * (M * (YL - Y₁)))‖ +
        ‖τ • ((YK - Y₁) * (Cᵀ * C) - (YK - Y₁) * (Cᵀ * C) * Q₁)‖
```

`ImplicitMidpointBUGStiff.norm_twoLevelMidpoint_run_sub_le` in [`LeanDLRA/Research/ImplicitMidpointBUGStiff.lean`, lines 353–370](../LeanDLRA/Research/ImplicitMidpointBUGStiff.lean#L353-L370):

```lean
theorem norm_twoLevelMidpoint_run_sub_le
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x)) (hτ : 0 ≤ τ)
    (hlevel : ∀ j < N, P₁ j * Y j = Y j ∧ Y j * Q₁ j = Y j ∧
      YK j = Y j + τ • ((M * YK j - YK j * (Cᵀ * C)) * Q₁ j) ∧ YK j * Q₁ j = YK j ∧
      YL j = Y j + τ • (P₁ j * (M * YL j - YL j * (Cᵀ * C))) ∧ P₁ j * YL j = YL j ∧
      Y₁ j = P₁ j * (Y j + τ • (M * Y₁ j - Y₁ j * (Cᵀ * C))) * Q₁ j ∧ P₁ j * Y₁ j = Y₁ j ∧
      Y₁ j * Q₁ j = Y₁ j)
    (hcap : ∀ j < N, P j * YK j = YK j ∧ P j * YL j = YL j ∧ P j * Y₁ j = Y₁ j ∧
      YK j * Q j = YK j ∧ YL j * Q j = YL j ∧ Y₁ j * Q j = Y₁ j)
    (hstep : ∀ j < N, (P j)ᵀ = P j ∧ (Q j)ᵀ = Q j ∧ P j * Ym j = Ym j ∧ Ym j * Q j = Ym j ∧
      Ym j = P j * (Y j + τ • (M * Ym j - Ym j * (Cᵀ * C))) * Q j ∧
      ‖Y (j + 1) - ((2 : ℝ) • Ym j - Y j)‖ ≤ ϑ j)
    (hX : ∀ j < N, X (j + 1) - X j - (2 * τ) • (M * ((1 / 2 : ℝ) • (X j + X (j + 1))) -
      (1 / 2 : ℝ) • (X j + X (j + 1)) * (Cᵀ * C)) = d j) :
    ‖Y N - X N‖ ≤ ‖Y 0 - X 0‖ + ∑ j ∈ range N, (‖d j‖ + ϑ j + 2 * ((2 + τ * μ) *
      (‖τ • (M * (YL j - Y₁ j) - P₁ j * (M * (YL j - Y₁ j)))‖ +
        ‖τ • ((YK j - Y₁ j) * (Cᵀ * C) - (YK j - Y₁ j) * (Cᵀ * C) * Q₁ j)‖)))
```

No constant depends on `C` or on a singular value. What is not shown: a second order in the step
size is not proved; the local terms of the run bounds are computable, and an a priori bound of
them of the order `τ³` is open. The bounds are for the field `M Z - Z CᵀC`, not for stiffness on
both sides, and the bases are hypotheses of the statements. Literature. Second-order error bounds
that are robust to stiffness (not depending on the Lipschitz constant of the stiff part) are
published for low-rank Strang splitting ([ScaloneGuglielmi2026], Theorem 1), for projected
exponential Runge methods ([CarrelVandereycken2023], Theorem 11, with a term for the rank-`r`
approximation error) and for parametric Gauss and Radau IIA methods, the implicit midpoint rule
included ([LubichNick2025], Theorem 7.1, against the non-parametric Runge–Kutta values with a
posteriori defects). For a BUG integrator with an implicit midpoint Galerkin step and resolvent
solves only, the files give a run bound with the factor one whose local terms are computable and
uniform in the stiff operator and in the singular values. The run device (compare with the full
scheme from the same value) is that of [LubichNick2025], as in section 7.7. The module docstring
cites [CerutiEtAl2024b] for the midpoint BUG integrator with augmented bases and
[CerutiLubich2022] for the K-, L- and Galerkin steps.

### 7.9 A certified companion encloses the error of a run

Let `A` be a reference, `Y` a run whose error is wanted, and `Y'` a companion (a run of higher rank
or with smaller steps) with a certified bound `‖Y' - A‖ ≤ β`. In
[`Stiff/CompanionEnclosure.lean`](../LeanDLRA/Stiff/CompanionEnclosure.lean):

`abs_norm_sub_sub_norm_sub_le_of_norm_sub_le` in [`LeanDLRA/Stiff/CompanionEnclosure.lean`, lines 53–54](../LeanDLRA/Stiff/CompanionEnclosure.lean#L53-L54):

```lean
theorem abs_norm_sub_sub_norm_sub_le_of_norm_sub_le {y y' a : G} {β : ℝ}
    (hβ : ‖y' - a‖ ≤ β) : |‖y - a‖ - ‖y - y'‖| ≤ β
```

that is, `‖Y - Y'‖ - β ≤ ‖Y - A‖ ≤ ‖Y - Y'‖ + β`, in any seminormed group, with the distance
`‖Y - Y'‖` computed from the factors of `Y` and `Y'`. When the companion is much more accurate
than the run, the enclosure is narrow even if `β` overestimates the error of the companion by a
large factor: both sides are within `2 β` of the error of `Y`. The certificate can be any of the
a posteriori bounds of the library. For a companion sequence against the implicit Euler scheme,
with the residuals of the companion:

`abs_norm_sub_sub_norm_sub_le_of_implicitEuler` in [`LeanDLRA/Stiff/CompanionEnclosure.lean`, lines 83–89](../LeanDLRA/Stiff/CompanionEnclosure.lean#L83-L89):

```lean
theorem abs_norm_sub_sub_norm_sub_le_of_implicitEuler {F : ℕ → E → E} {h ℓ : ℝ} {N : ℕ}
    {A Y Y' : ℕ → E} (hh : 0 ≤ h) (hℓ : h * ℓ < 1)
    (hF : ∀ k < N, ⟪F k (Y' (k + 1)) - F k (A (k + 1)), Y' (k + 1) - A (k + 1)⟫
      ≤ ℓ * ‖Y' (k + 1) - A (k + 1)‖ ^ 2)
    (hA : ∀ k < N, A (k + 1) = A k + h • F k (A (k + 1))) :
    ∀ n ≤ N, |‖Y n - A n‖ - ‖Y n - Y' n‖| ≤ max 1 (1 - h * ℓ)⁻¹ ^ n * (‖Y' 0 - A 0‖
      + ∑ k ∈ range n, ‖Y' (k + 1) - Y' k - h • F k (Y' (k + 1))‖)
```

and with a stepwise defect bound of a continuous curve through the companion's iterates (one-sided
Lipschitz field) and the recursion `q (n + 1) ≥ gronwallBound (q n) ℓ (η n) h`:

`abs_norm_sub_sub_norm_sub_le_of_defect_steps` in [`LeanDLRA/Stiff/CompanionEnclosure.lean`, lines 117–125](../LeanDLRA/Stiff/CompanionEnclosure.lean#L117-L125):

```lean
theorem abs_norm_sub_sub_norm_sub_le_of_defect_steps {F : ℝ → E → E} {ℓ : ℝ}
    (hF : IsOneSidedLipschitzField F ℓ) {t₀ h : ℝ} (hh : 0 ≤ h) {K : ℕ} {A Y' u : ℝ → E}
    {Y : ℕ → E} (hA : ODESolution F A t₀ (t₀ + K * h))
    (hc : ContinuousOn Y' (Icc t₀ (t₀ + K * h)))
    (hd : ∀ t ∈ Ico t₀ (t₀ + K * h), HasDerivWithinAt Y' (u t) (Ici t) t) {η q : ℕ → ℝ}
    (hη : ∀ n < K, ∀ t ∈ Ico (t₀ + n * h) (t₀ + (n + 1) * h), ‖u t - F t (Y' t)‖ ≤ η n)
    (h0 : ‖Y' t₀ - A t₀‖ ≤ q 0)
    (hq : ∀ n < K, gronwallBound (q n) ℓ (η n) h ≤ q (n + 1)) :
    ∀ n ≤ K, |‖Y n - A (t₀ + n * h)‖ - ‖Y n - Y' (t₀ + n * h)‖| ≤ q n
```

For an affine field `x ↦ L x + g` the defect of the cubic Hermite interpolant of the iterates on a
step is an explicit polynomial in `θ ∈ [0, 1]`:

`hermite_defect_eq` in [`LeanDLRA/Stiff/CompanionEnclosure.lean`, lines 227–234](../LeanDLRA/Stiff/CompanionEnclosure.lean#L227-L234):

```lean
theorem hermite_defect_eq (L : E →ₗ[ℝ] E) {g y₀ y₁ f₀ f₁ : E} (hf₀ : f₀ = L y₀ + g)
    (hf₁ : f₁ = L y₁ + g) (h θ : ℝ) :
    ((6 * θ ^ 2 - 6 * θ) / h) • y₀ + (3 * θ ^ 2 - 4 * θ + 1) • f₀
        + ((6 * θ - 6 * θ ^ 2) / h) • y₁ + (3 * θ ^ 2 - 2 * θ) • f₁
      - (L ((2 * θ ^ 3 - 3 * θ ^ 2 + 1) • y₀ + (h * (θ ^ 3 - 2 * θ ^ 2 + θ)) • f₀
        + (3 * θ ^ 2 - 2 * θ ^ 3) • y₁ + (h * (θ ^ 3 - θ ^ 2)) • f₁) + g)
      = (θ * (1 - θ)) • ((6 / h) • (y₁ - y₀) - (4 : ℝ) • f₀ - (2 : ℝ) • f₁ - h • L f₀
        + θ • ((2 : ℝ) • f₀ - (2 : ℝ) • f₁ + h • L f₀ + h • L f₁))
```

The truncated singular value decomposition of the companion, with the certificate
`‖Y' - T_r(Y')‖ + β`, is never worse than the enclosure for a run of rank at most `r`:

`norm_truncation_sub_le_and_le_norm_sub_add` in [`LeanDLRA/Stiff/CompanionEnclosure.lean`, lines 194–197](../LeanDLRA/Stiff/CompanionEnclosure.lean#L194-L197):

```lean
theorem norm_truncation_sub_le_and_le_norm_sub_add {Y' A B : Matrix m n ℝ} {r : ℕ} {β : ℝ}
    (hβ : ‖Y' - A‖ ≤ β) (hB : B.rank ≤ r) :
    ‖EckartYoung.truncation Y' r - A‖ ≤ ‖Y' - EckartYoung.truncation Y' r‖ + β ∧
      ‖Y' - EckartYoung.truncation Y' r‖ + β ≤ ‖B - Y'‖ + β
```

A run certified through the companion at a tolerance has therefore a compressed companion of the
same rank that is certified at that tolerance as well. What is not shown: `β` is a hypothesis;
the statements do not say how accurate a companion has to be, and the enclosure is sharp for the
less accurate of the two sequences only. Literature. The two-sided form is the hierarchical
(saturation) estimator of reduced-basis and finite-element theory, in which a saturation constant
`Θ` bounds the error of the finer solution relative to the coarser one (Hain, Ohlberger, Radic
and Urban, arXiv 1802.03298, Proposition 3.1), with that constant replaced by a certified bound
of the finer solution; the certified form is the triangle inequality, and error estimation by a
second solution (reintegration) is classical for ordinary differential equations. Companions of
higher rank are used in dynamical low-rank approximation as error indicators or for step
rejection (Hochbruck, Neher and Schrammer, BIT 2023; [CerutiKuschLubich2024]); none of the
sources read uses one in a certified two-sided enclosure.

### 7.10 An extrapolated backward Euler step

The extrapolated backward Euler step of a linear map `F` with `⟪F x, x⟫ ≤ 0` (for the
Sylvester-type field `𝓛 Z = M Z - Z CᵀC` with `M` dissipative, `F = τ 𝓛`, `τ = h/2` the half step)
computes `u - 2 F u = y`, `w₁ - F w₁ = y`, `w₂ - F w₂ = w₁` and returns `R y = 2 w₂ - u`. In
[`Research/ExtrapolatedEulerBUGStiff.lean`](../LeanDLRA/Research/ExtrapolatedEulerBUGStiff.lean), for any real inner product space, the
energy identity with the dissipated amount written out:

`ExtrapolatedEulerBUGStiff.sq_norm_eq_of_extrapolatedEuler` in [`LeanDLRA/Research/ExtrapolatedEulerBUGStiff.lean`, lines 64–68](../LeanDLRA/Research/ExtrapolatedEulerBUGStiff.lean#L64-L68):

```lean
theorem sq_norm_eq_of_extrapolatedEuler (F : E →ₗ[ℝ] E) {y u w₁ w₂ : E}
    (hu : u - (2 : ℝ) • F u = y) (h1 : w₁ - F w₁ = y) (h2 : w₂ - F w₂ = w₁) :
    ‖y‖ ^ 2 = ‖(2 : ℝ) • w₂ - u‖ ^ 2 + 8 * ‖u - w₂‖ ^ 2 + 4 * ‖F (u - w₂)‖ ^ 2 -
      4 * ⟪F ((2 : ℝ) • w₂ - u - F w₂), (2 : ℝ) • w₂ - u - F w₂⟫ -
      4 * ⟪F (F w₂ + (u - w₂)), F w₂ + (u - w₂)⟫ - 12 * ⟪F (u - w₂), u - w₂⟫
```

so that the step does not increase the norm for every step size:

`ExtrapolatedEulerBUGStiff.norm_extrapolatedEuler_le` in [`LeanDLRA/Research/ExtrapolatedEulerBUGStiff.lean`, lines 96–98](../LeanDLRA/Research/ExtrapolatedEulerBUGStiff.lean#L96-L98):

```lean
theorem norm_extrapolatedEuler_le (F : E →ₗ[ℝ] E) (hF : ∀ x, ⟪F x, x⟫ ≤ 0)
    {y u w₁ w₂ : E} (hu : u - (2 : ℝ) • F u = y) (h1 : w₁ - F w₁ = y) (h2 : w₂ - F w₂ = w₁) :
    ‖(2 : ℝ) • w₂ - u‖ ≤ ‖y‖
```

The contraction itself is classical: the step is A-stable and L-stable, and a theorem of von
Neumann gives `‖R(F)‖ ≤ 1` for every operator with `⟪F x, x⟫ ≤ 0`, normal or not (Hairer and
Wanner, Solving Ordinary Differential Equations II, section IV.11; [SunWeiWu2022];
[RiederSayasMelenk2020, Lemma 7.1]); energy identities for Runge–Kutta methods with a negative
weight are published as well ([SunWeiWu2022, Example 4.4]). What the identity adds is the
dissipated amount, and a proof that needs no functional calculus; this particular identity was not
found in the sources read. The consistency and the run bound, for any sequence and any reference,
with the factor one:

`ExtrapolatedEulerBUGStiff.norm_extrapolatedEuler_sub_taylor_le` in [`LeanDLRA/Research/ExtrapolatedEulerBUGStiff.lean`, lines 129–131](../LeanDLRA/Research/ExtrapolatedEulerBUGStiff.lean#L129-L131):

```lean
theorem norm_extrapolatedEuler_sub_taylor_le (F : E →ₗ[ℝ] E) (hF : ∀ x, ⟪F x, x⟫ ≤ 0)
    {y u w₁ w₂ : E} (hu : u - (2 : ℝ) • F u = y) (h1 : w₁ - F w₁ = y) (h2 : w₂ - F w₂ = w₁) :
    ‖(2 : ℝ) • w₂ - u - (y + (2 : ℝ) • F y + (2 : ℝ) • F (F y))‖ ≤ 16 * ‖F (F (F y))‖
```

`ExtrapolatedEulerBUGStiff.norm_sub_le_add_sum_of_extrapolatedEuler` in [`LeanDLRA/Research/ExtrapolatedEulerBUGStiff.lean`, lines 178–185](../LeanDLRA/Research/ExtrapolatedEulerBUGStiff.lean#L178-L185):

```lean
theorem norm_sub_le_add_sum_of_extrapolatedEuler (F : E →ₗ[ℝ] E) (hF : ∀ x, ⟪F x, x⟫ ≤ 0)
    {N : ℕ} {Y U W₁ W₂ X XU XW₁ XW₂ : ℕ → E}
    (hY : ∀ j < N, U j - (2 : ℝ) • F (U j) = Y j ∧ W₁ j - F (W₁ j) = Y j ∧
      W₂ j - F (W₂ j) = W₁ j)
    (hX : ∀ j < N, XU j - (2 : ℝ) • F (XU j) = X j ∧ XW₁ j - F (XW₁ j) = X j ∧
      XW₂ j - F (XW₂ j) = XW₁ j) :
    ‖Y N - X N‖ ≤ ‖Y 0 - X 0‖ + ∑ j ∈ range N,
      (‖X (j + 1) - ((2 : ℝ) • XW₂ j - XU j)‖ + ‖Y (j + 1) - ((2 : ℝ) • W₂ j - U j)‖)
```

The distance of `R y` from the Taylor polynomial of degree two is at most `16 ‖F³ y‖`. The run
bound compares each step with the exact step from the same start value and sums the local errors,
as in [LubichNick2025, Theorems 5.1 and 7.1]; the start error is not amplified. On paper (not in
the core), for the exact flow of a contraction semigroup the defects of the reference are at most
`(13/6) h³ ‖𝓛³ X(t_j)‖`, so the method without truncation has the error at most
`(13/6) T h² max ‖𝓛³ X‖` for every dissipative `M`; `‖𝓛³ X‖` is not bounded uniformly in the
stiffness for non-smooth data.

For a low-rank step, let `Ug`, `W₁g`, `W₂g` be approximations of the three backward Euler values
(for example Galerkin steps in two-level bases, as in the BUG integrator of section 7.1), and let
`ρ₁`, `σ`, `ρU` be their defects in the equations of the full problem, multiplied from the right
by the resolvent of `CᵀC`, the defect of the second half step being taken against `W₁g - ρ₁`:

`ExtrapolatedEulerBUGStiff.norm_extrapolation_sub_sub_le_of_filteredDefect` in [`LeanDLRA/Research/ExtrapolatedEulerBUGStiff.lean`, lines 324–337](../LeanDLRA/Research/ExtrapolatedEulerBUGStiff.lean#L324-L337):

```lean
theorem norm_extrapolation_sub_sub_le_of_filteredDefect
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x)) (hτ : 0 ≤ τ)
    {Y U W₁ W₂ Ug W₁g W₂g ρ₁ σ ρU : Matrix m n ℝ}
    (hU : U - (2 * τ) • (M * U) + (2 * τ) • (U * (Cᵀ * C)) = Y)
    (h1 : W₁ - τ • (M * W₁) + τ • (W₁ * (Cᵀ * C)) = Y)
    (h2 : W₂ - τ • (M * W₂) + τ • (W₂ * (Cᵀ * C)) = W₁)
    (hρ₁ : ρ₁ + τ • (ρ₁ * (Cᵀ * C)) = W₁g - τ • (M * W₁g) + τ • (W₁g * (Cᵀ * C)) - Y)
    (hσ : σ + τ • (σ * (Cᵀ * C)) =
      W₂g - τ • (M * W₂g) + τ • (W₂g * (Cᵀ * C)) - (W₁g - ρ₁))
    (hρU : ρU + (2 * τ) • (ρU * (Cᵀ * C)) =
      Ug - (2 * τ) • (M * Ug) + (2 * τ) • (Ug * (Cᵀ * C)) - Y) :
    ‖(2 : ℝ) • W₂g - Ug - ((2 : ℝ) • W₂ - U) - ((2 : ℝ) • σ - ρU)‖ ≤
      2 * (τ * μ) * (‖ρ₁‖ + ‖σ‖ + ‖ρU‖)
```

The local error is therefore at most `‖2 σ - ρU‖ + 2 τ μ (‖ρ₁‖ + ‖σ‖ + ‖ρU‖)` with `μ = ‖M‖₂`, and
`ExtrapolatedEulerBUGStiff.norm_extrapolation_run_sub_le_of_filteredDefect` is the run bound with
these computable terms and the truncation errors of the steps. No constant depends on `C`, on
singular values or on `τ μ` being small; that is all that "stiffness-uniform" means here. The
terms do depend on the data: the sum of the defects of the reference grows with the stiffness for
non-smooth rows and tilted starts, and the local part is a posteriori. The lower bound
`‖ℓ‖ ≥ ‖2 σ - ρU‖ - 2 τ μ (…)` is empty whenever `2 τ μ (…)` is at least `‖2 σ - ρU‖`, so the
estimate is two-sided only when `τ μ` is small against the cancellation in `2 σ - ρU`; for
arbitrary approximations and `τ μ` not small the ratio of the estimate to the local error is
unbounded (a verifier's random cases: median `12.6`, maximum `7 · 10¹³`).

Measured, in double precision, with the defects computed as dense matrices and the local error by
a full solve: for a one-sided heat problem `Z' = M Z + ν Z D₂` (`D₂` the periodic second
difference) with two different starts, `n = 64` and `n = 1024`, ranks `4` and `12`, `τ μ ≤ 0.27`,
the ratio of the sum of the estimates to the sum of the local errors is between `1.05` and `1.87`
on `40` rows, and the effectivity of the run bound is `2.76` to `4.59` for one start and `2.82` to
`92.6` for the other. For a Galerkin problem with the start tilted into the stiff modes (`320`
runs, stiffness `10⁴` to `10¹⁰`) the estimator inequality held in every step, the ratio of the
sums is between `1.03` and `12.0`, the effectivity of the run bound reaches `629`, and for the
stiffness `10¹⁰` at the larger angles the method itself is of order one in these runs. With the
start in the smooth columns the stiff part is inert and the problem is a non-stiff `12 × 4` one.

The contraction above uses no lower bound of the operator. If `⟪F v, v⟫ ≤ -κ ‖v‖²` with `κ > 0`,
which for `F = τ 𝓛` holds with `κ = τ λ` when `λ ‖Z‖² ≤ ‖Z Cᵀ‖²` for all matrices `Z` (the stiff
factor `CᵀC ≥ λ > 0` on the whole space), the step damps. In
[`Research/ExtrapolatedEulerDamping.lean`](../LeanDLRA/Research/ExtrapolatedEulerDamping.lean), for the values `u`, `w₁`, `w₂` of the step
from `y`:

`ExtrapolatedEulerDamping.sq_norm_extrapolatedEuler_mul_le_of_coercive` in [`LeanDLRA/Research/ExtrapolatedEulerDamping.lean`, lines 130–133](../LeanDLRA/Research/ExtrapolatedEulerDamping.lean#L130-L133):

```lean
theorem sq_norm_extrapolatedEuler_mul_le_of_coercive (F : E →ₗ[ℝ] E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hF : ∀ v, ⟪F v, v⟫ ≤ -(κ * ‖v‖ ^ 2)) {y u w₁ w₂ : E} (hu : u - (2 : ℝ) • F u = y)
    (h1 : w₁ - F w₁ = y) (h2 : w₂ - F w₂ = w₁) :
    (1 + 12 * κ / 7) * ‖(2 : ℝ) • w₂ - u‖ ^ 2 ≤ ‖y‖ ^ 2
```

`ExtrapolatedEulerDamping.sq_norm_extrapolatedEuler_mul_le_of_coercive_of_stiff` in [`LeanDLRA/Research/ExtrapolatedEulerDamping.lean`, lines 160–163](../LeanDLRA/Research/ExtrapolatedEulerDamping.lean#L160-L163):

```lean
theorem sq_norm_extrapolatedEuler_mul_le_of_coercive_of_stiff (F : E →ₗ[ℝ] E) {κ : ℝ}
    (hκ : 0 ≤ κ) (hF : ∀ v, ⟪F v, v⟫ ≤ -(κ * ‖v‖ ^ 2)) {y u w₁ w₂ : E}
    (hu : u - (2 : ℝ) • F u = y) (h1 : w₁ - F w₁ = y) (h2 : w₂ - F w₂ = w₁) :
    ((1 + κ) ^ 3 + 4 * κ ^ 4 * (κ + 2)) * ‖(2 : ℝ) • w₂ - u‖ ^ 2 ≤ (1 + κ) ^ 3 * ‖y‖ ^ 2
```

The second factor has the decay `1 / (2 κ)` of the scalar step as `κ → ∞`. For two runs with the
same field the difference obeys a run bound with the weights `q^{N-1-j}` on the local errors, for
`q ≥ 0` with `1 ≤ q² (1 + 12 κ / 7)`:

`ExtrapolatedEulerDamping.norm_sub_le_pow_mul_add_sum_of_coercive` in [`LeanDLRA/Research/ExtrapolatedEulerDamping.lean`, lines 232–240](../LeanDLRA/Research/ExtrapolatedEulerDamping.lean#L232-L240):

```lean
theorem norm_sub_le_pow_mul_add_sum_of_coercive (F : E →ₗ[ℝ] E) {κ q : ℝ} (hκ : 0 ≤ κ)
    (hF : ∀ v, ⟪F v, v⟫ ≤ -(κ * ‖v‖ ^ 2)) (hq : 0 ≤ q) (hqκ : 1 ≤ q ^ 2 * (1 + 12 * κ / 7))
    {N : ℕ} {Y U W₁ W₂ X XU XW₁ XW₂ : ℕ → E}
    (hY : ∀ j < N, U j - (2 : ℝ) • F (U j) = Y j ∧ W₁ j - F (W₁ j) = Y j ∧
      W₂ j - F (W₂ j) = W₁ j)
    (hX : ∀ j < N, XU j - (2 : ℝ) • F (XU j) = X j ∧ XW₁ j - F (XW₁ j) = X j ∧
      XW₂ j - F (XW₂ j) = XW₁ j) :
    ‖Y N - X N‖ ≤ q ^ N * ‖Y 0 - X 0‖ + ∑ j ∈ range N, q ^ (N - 1 - j) *
      (‖X (j + 1) - ((2 : ℝ) • XW₂ j - XU j)‖ + ‖Y (j + 1) - ((2 : ℝ) • W₂ j - U j)‖)
```

The run bound with the second factor, and with the smaller of the two, follows by linearity and is
on paper. The matrix forms
`ExtrapolatedEulerBUGStiffDefect.sq_norm_extrapolation_mul_le_of_gram_ge` and
`ExtrapolatedEulerBUGStiffDefect.sq_norm_extrapolation_mul_le_of_gram_ge_of_stiff` take `κ = τ λ`
from `λ ‖Z‖² ≤ ‖Z Cᵀ‖²` (`ExtrapolatedEulerBUGStiffDefect.exists_linearMap_inner_le_neg`). The
factors are not the smallest possible. The classical bound is that of a rational function of an
operator whose numerical range lies in a half plane, `φ(κ) = sup_{Re w ≤ -κ} |r(w)|`, by von
Neumann's theorem ([RobertsEtAl2025, Theorem 1]); the proved factors lie between `1.001` and about
`4.1` times `φ(κ)`, the second is asymptotically optimal for `κ → ∞`, and for `κ → 0` the proved
rate is `6 / 7` per unit `κ` against the optimal `2`, so that a run bound decays like
`exp(-(3/7) λ T)` and not like `exp(-λ T)`. For `κ = 0` (a dissipative `M` only) the bounds say
that the step is nonexpansive. Nothing is proved about the damping of the low-rank step.

The local error of a low-rank step against the step of the full problem is bounded in the
invariance defects of the bases the method builds. The extrapolated step is the implicit midpoint
step minus a term of third order, and the same holds for every dissipative map `G` in place of `F`
(for example a compression to a subspace); for the same `y`:

`ExtrapolatedEulerDamping.norm_extrapolatedEuler_sub_le_midpoint_add` in [`LeanDLRA/Research/ExtrapolatedEulerDamping.lean`, lines 94–99](../LeanDLRA/Research/ExtrapolatedEulerDamping.lean#L94-L99):

```lean
theorem norm_extrapolatedEuler_sub_le_midpoint_add (F G : E →ₗ[ℝ] E)
    (hF : ∀ x, ⟪F x, x⟫ ≤ 0) (hG : ∀ x, ⟪G x, x⟫ ≤ 0) {y u w₁ w₂ ug w₁g w₂g : E}
    (hu : u - (2 : ℝ) • F u = y) (h1 : w₁ - F w₁ = y) (h2 : w₂ - F w₂ = w₁)
    (gu : ug - (2 : ℝ) • G ug = y) (g1 : w₁g - G w₁g = y) (g2 : w₂g - G w₂g = w₁g) :
    ‖(2 : ℝ) • w₂g - ug - ((2 : ℝ) • w₂ - u)‖ ≤
      2 * ‖w₁g - w₁‖ + 2 * ‖G (G (G y))‖ + 2 * ‖F (F (F y))‖
```

Let `W₁g`, `W₂g`, `Ug` be the three backward Euler values as Galerkin steps in the two-level space
`{P Z Q}` of the BUG integrator (level one: K-step with `Q₀`, L-step with `P₀`; level two: K-step
with `Q₁`, L-step with `P₁`; the final space `P = P₂`, `Q = Q₂`), `A = CᵀC`, `μ` a bound of
`‖M‖₂`. The Galerkin backward Euler error is bounded by the defects `α₀`, `α₁` of the row spaces,
`‖Z A Q₁ - Z A Q₀‖ ≤ α₀ ‖Z‖` for `Z = Z Q₀` and `‖Z A - Z A Q₁‖ ≤ α₁ ‖Z‖` for `Z = Z Q₁`
(`ExtrapolatedEulerBUGStiffDefect.norm_galerkin_sub_backwardEuler_le_of_defect`, a
quasi-optimality argument with the combination `Y_K + Y_L - Y₁` of the K-step, the L-step and the
Galerkin step of level two, the mixed-difference residual, and four energy estimates between the
steps of the two levels). With `E₃ = 𝓛³ Y₀` and `D₃` the third derivative of the compressed
operator `Z ↦ P 𝓛(P Z Q) Q`:

`ExtrapolatedEulerBUGStiffDefect.norm_galerkinExtrapolation_sub_le_of_defect` in [`LeanDLRA/Research/ExtrapolatedEulerBUGStiffDefect.lean`, lines 433–469](../LeanDLRA/Research/ExtrapolatedEulerBUGStiffDefect.lean#L433-L469):

```lean
theorem norm_galerkinExtrapolation_sub_le_of_defect {P₀ P₁ : Matrix m m ℝ}
    {Q₀ Q₁ : Matrix n n ℝ}
    {Y₀ YK1 YL1 YK YL Y₁ U W₁ W₂ Ug W₁g W₂g E₁ E₂ E₃ D₁ D₂ D₃ : Matrix m n ℝ}
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x)) (hτ : 0 ≤ τ)
    (hP₀ : P₀ * P₀ = P₀) (hP₀t : P₀ᵀ = P₀) (hP₁ : P₁ * P₁ = P₁) (hP₁t : P₁ᵀ = P₁)
    (hQ₀t : Q₀ᵀ = Q₀) (hQ₁t : Q₁ᵀ = Q₁) (hα₀0 : 0 ≤ α₀) (hα₁0 : 0 ≤ α₁)
    (hα₀ : ∀ Z : Matrix m n ℝ, Z * Q₀ = Z →
      ‖Z * (Cᵀ * C) * Q₁ - Z * (Cᵀ * C) * Q₀‖ ≤ α₀ * ‖Z‖)
    (hα₁ : ∀ Z : Matrix m n ℝ, Z * Q₁ = Z → ‖Z * (Cᵀ * C) - Z * (Cᵀ * C) * Q₁‖ ≤ α₁ * ‖Z‖)
    (k1Eq : YK1 = Y₀ + τ • ((M * YK1 - YK1 * (Cᵀ * C)) * Q₀)) (k1Q : YK1 * Q₀ = YK1)
    (l1Eq : YL1 = Y₀ + τ • (P₀ * (M * YL1 - YL1 * (Cᵀ * C)))) (l1P : P₀ * YL1 = YL1)
    (k1P₁ : P₁ * YK1 = YK1) (k1Q₁ : YK1 * Q₁ = YK1) (l1P₁ : P₁ * YL1 = YL1)
    (l1Q₁ : YL1 * Q₁ = YL1) (yP₁ : P₁ * Y₀ = Y₀) (yQ₁ : Y₀ * Q₁ = Y₀)
    (kEq : YK = Y₀ + τ • ((M * YK - YK * (Cᵀ * C)) * Q₁)) (kQ : YK * Q₁ = YK)
    (lEq : YL = Y₀ + τ • (P₁ * (M * YL - YL * (Cᵀ * C)))) (lP : P₁ * YL = YL)
    (sEq : Y₁ = P₁ * (Y₀ + τ • (M * Y₁ - Y₁ * (Cᵀ * C))) * Q₁) (sP : P₁ * Y₁ = Y₁)
    (sQ : Y₁ * Q₁ = Y₁)
    (hP : P * P = P) (hPt : Pᵀ = P) (hQ : Q * Q = Q) (hQt : Qᵀ = Q)
    (hcap : P * YK = YK ∧ P * YL = YL ∧ P * Y₁ = Y₁ ∧ YK * Q = YK ∧ YL * Q = YL ∧ Y₁ * Q = Y₁)
    (yP : P * Y₀ = Y₀) (yQ : Y₀ * Q = Y₀)
    (hU : U - (2 * τ) • (M * U) + (2 * τ) • (U * (Cᵀ * C)) = Y₀)
    (h1 : W₁ - τ • (M * W₁) + τ • (W₁ * (Cᵀ * C)) = Y₀)
    (h2 : W₂ - τ • (M * W₂) + τ • (W₂ * (Cᵀ * C)) = W₁)
    (gU : Ug = P * (Y₀ + (2 * τ) • (M * Ug - Ug * (Cᵀ * C))) * Q) (gUP : P * Ug = Ug)
    (gUQ : Ug * Q = Ug)
    (g1 : W₁g = P * (Y₀ + τ • (M * W₁g - W₁g * (Cᵀ * C))) * Q) (g1P : P * W₁g = W₁g)
    (g1Q : W₁g * Q = W₁g)
    (g2 : W₂g = P * (W₁g + τ • (M * W₂g - W₂g * (Cᵀ * C))) * Q) (g2P : P * W₂g = W₂g)
    (g2Q : W₂g * Q = W₂g)
    (hE₁ : E₁ = M * Y₀ - Y₀ * (Cᵀ * C)) (hE₂ : E₂ = M * E₁ - E₁ * (Cᵀ * C))
    (hE₃ : E₃ = M * E₂ - E₂ * (Cᵀ * C))
    (hD₁ : D₁ = P * (M * Y₀ - Y₀ * (Cᵀ * C)) * Q) (hD₂ : D₂ = P * (M * D₁ - D₁ * (Cᵀ * C)) * Q)
    (hD₃ : D₃ = P * (M * D₂ - D₂ * (Cᵀ * C)) * Q) :
    ‖(2 : ℝ) • W₂g - Ug - ((2 : ℝ) • W₂ - U)‖ ≤
      2 * ((2 + τ * μ) * (τ * μ * (τ * α₁) * (2 * (τ * μ) + τ * α₀) * ‖Y₀‖)) +
        2 * (τ ^ 3 * ‖D₃‖) + 2 * (τ ^ 3 * ‖E₃‖)
```

so that the local error is at most
`2 (2 + τ μ) τ μ (τ α₁)(2 τ μ + τ α₀) ‖Y₀‖ + 2 τ³ ‖D₃‖ + 2 τ³ ‖E₃‖`
(`ExtrapolatedEulerBUGStiffDefect.norm_galerkinExtrapolation_sub_le` is the form with `W₁g - W₁`).
No constant depends on `C`, on `‖CᵀC‖` or on the singular values of `Y₀`; the terms do:
`α₁ ≤ ‖A Q₁‖`, `E₃` contains `Y₀ A³`, and `D₃` needs the level-two bases. To evaluate the bound
one needs the K- and L-steps of both levels, which build `Q₁`, `P`, `Q`, and not the three
Galerkin solves or the solves of the full problem. It is of third order in `τ` only while `α₀`,
`α₁`, `‖D₃‖`, `‖E₃‖` stay bounded. With the run bound with the factor one above and the defects
`(13/6) h³ ‖𝓛³ X‖` of the exact flow this gives, on paper only, a second-order bound along runs on
which the defects stay bounded; no Lean run theorem has the bound inserted.

The `example` of the file has a proper row space: one row and three columns (`m = 1`, `n = 3`,
every matrix of rank at most one), `M = -1`, `τ = 1`, `μ = 1`, a tridiagonal `CᵀC`, a rank-two
projector `Q ≠ 1`, `α₀ = α₁ = 2`; the theorem is applied to it, with `ℓ ≠ 0`. There `P = 1`, so
`W₁g = W₁`, and `‖ℓ‖ = 0.054` against a right-hand side of `645`: the hypotheses hold together
with a nonzero local error, and the bound is not sharp. No instance with `W₁g ≠ W₁` is in Lean; at
rank one it needs a level-two space with `m ≥ 5`, or `n ≥ 5` with `m ≥ 3`. Numerically, `700`
random instances and `400` with `m = 4 … 6`, `n = 3 … 7` (`211` of them with `W₁g ≠ W₁`) have no
violation, with `‖ℓ‖ / B` at most `0.67` and `0.2`.

Measured, in double precision (one family each, two grid sizes `n = 64`, `1024`, rank `4`, at most
`80` steps; one seed unless said): for the one-sided heat problem with a smooth start the defects
are of order one, `α₁` between `1.64` and `2.15` for `‖CᵀC‖ ≈ 2 · 10⁴`, and the sum of the bound,
the third-derivative terms and the defects of the reference is `96`, `54`, `46` times the error at
`N = 5`, `20`, `80` (the value at `N = 5` carries a spread of `60 %`). For rows that are not
smooth the bound says nothing: `τ α₁` reaches `320` and `α₁` about `5300` at `n = 1024`, and for a
Galerkin problem with a tilted start the sum of the bounds reaches `3.8 · 10²⁶`. In the tilted
runs the order one of the method is the local error of one step: the leading local error is `O(h)`
(`1.5 · 10⁻²` at `N = 20`, `4.0 · 10⁻³` at `N = 80`) and all later ones are `10⁻⁶` to `10⁻⁷`,
because the start is not in the smooth row space; no remedy was tried. For `M = 0` and `τ → 0`,
`ℓ = -2 τ³ (𝓛̂³ - 𝓛³) Y₀ + o(τ³)` with `𝓛̂ Z = P 𝓛(Z) Q` (constants not tracked), and the measured
ratio `sup_τ ‖ℓ‖ / (τ³ Σ_{j ≤ 3} ‖Y₀ A^j‖)` grew with `‖A‖`, `0.44`, `0.55`, `0.92`, `2.1`, `4.7`
for `‖A‖ = 30 … 3000` on one seed; this is evidence, not a proof (one family, `M = 0`), that
`2 τ³ ‖D₃‖` cannot be replaced by weighted norms of `Y₀` with a constant that does not depend on
`‖A‖`. In the stiff regime (`τ ‖A‖ ≥ 4`) the ratio stayed at most `1.14` in these runs, and no
counterexample to a bound in the weighted norms was found there; that question is open.

What is not shown: an a priori bound of the local error of the two-level bases in terms of the
data (the bound above is in the invariance defects of the bases the method builds); a damping
statement for the low-rank step (the damping above is for the extrapolated step of the full
problem, under coercivity; and on the problem with `n = 1024` and `80` steps (the second start)
the sum of the local errors is ten times the error, so a bound that sums them with the factor one
is not sharp there); a second-order statement for the low-rank method (it is of order one in the
tilted runs; along runs with bounded defects it is on paper only); the optimal damping factor and
a run bound with the second factor in Lean; the estimator in factored form, its cost and wall time
were not implemented. The runs are one problem family each, at most `80` and `160` steps, two grid
sizes and five seeds. Literature: the comparison with the exact step from the same start value is
that of [LubichNick2025]; the extrapolated backward Euler step in a low-rank setting is used in
[MenaEtAl2018]; the expression of an error through the defect of an approximation in a subspace is
the device of [JaweckiAuzingerKoch2018, Proposition 1], there for Krylov approximations of the
matrix exponential; von Neumann's theorem in the form for an operator with numerical range in a
half plane is [RobertsEtAl2025, Theorem 1]. A local bound of an extrapolated Galerkin step in the
bases of a BUG-type integrator, third order in `τ` with constants free of `C` and of the singular
values, was not found in the sources read; the nearest are second-order low-rank integrators with
stiffness-robust bounds ([ScaloneGuglielmi2026, Theorem 1]; [CarrelVandereycken2023, Theorem 11];
[LubichNick2025, Theorem 7.1]) and the implicit Galerkin step of [HauckKuschSchotthofer2026,
Theorem 1], whose constants depend on the Lipschitz constant. Hairer and Wanner, von Neumann
(1951), Brenner and Thomée (1979) and Zlatev, Faragó and Havasi (2010) were not read. No claim of
novelty is made.

## 8. Tensors

A tensor with mode index types `ι k` is an element of `Tensor ι`, the Euclidean space of
functions on the multi-indices. `unfold p X` is the unfolding (matricization) of `X` with
respect to the set of modes `p`: the rows are indexed by the part of the multi-index in `p`, the
columns by the rest. The core has the following results.

### 8.1 Tensor trains

`Tensor.unfold_tt` in [`LeanDLRA/Tensor/TT/Basic.lean`, lines 157–158](../LeanDLRA/Tensor/TT/Basic.lean#L157-L158):

```lean
theorem unfold_tt (k : ℕ) (hk : k ≤ d) :
    unfold (fun i : Fin d => i.val < k) (tt G) = ttLeft G k * (ttRight G k)ᵀ
```

`Tensor.rank_unfold_tt_le` in [`LeanDLRA/Tensor/TT/Basic.lean`, lines 164–165](../LeanDLRA/Tensor/TT/Basic.lean#L164-L165):

```lean
theorem rank_unfold_tt_le [∀ i, Fintype (ι i)] (k : ℕ) (hk : k ≤ d) :
    (unfold (fun i : Fin d => i.val < k) (tt G)).rank ≤ Fintype.card (β k)
```

For a tensor train `tt G` with cores `G` and bond index types `β k`, and for `k ≤ d`, the
unfolding with the first `k` modes as rows is the product of the left interface matrix
`ttLeft G k` and the transpose of the right interface matrix `ttRight G k`; its rank is at most
the number `Fintype.card (β k)` of elements of the `k`-th bond index type.

Source: arXiv 2402.18721, Eq. (16), as cited in the docstring of the first theorem.

`Tensor.isOrthProj_ttTangentProj` in [`LeanDLRA/Tensor/TT/TangentProjector.lean`, lines 367–369](../LeanDLRA/Tensor/TT/TangentProjector.lean#L367-L369):

```lean
theorem isOrthProj_ttTangentProj [Unique (β 0)] [Unique (β d)] {A B : TTCores ι β}
    (hA : ∀ i, IsLeftOrth A i) (hB : ∀ i, IsRightOrth B i) :
    IsOrthProj (ttTangentProj A B)
```

For left-orthogonal cores `A` (`hA`) and right-orthogonal cores `B` (`hB`) of a tensor train
whose boundary bond index types `β 0` and `β d` have one element, the operator
`ttTangentProj A B` is an orthogonal projector (`IsOrthProj`: idempotent and symmetric). The
docstring calls it the tangent projector of the tensor train format; the theorem does not relate
it to a tangent space.

Source: Lubich, Oseledets and Vandereycken, arXiv 1407.2042, Theorem 3.1 and Corollary 3.2, as
cited in the docstring.

**The tensor-train projector-splitting integrator.**

`Tensor.IsTTKSLStep.exact` in [`LeanDLRA/Tensor/TT/ProjectorSplittingExactness.lean`, lines 254–259](../LeanDLRA/Tensor/TT/ProjectorSplittingExactness.lean#L254-L259):

```lean
theorem exact (hs : IsTTKSLStep F U V t₀ t₁ Y₀ YK YS) (ht : t₀ ≤ t₁)
    (hA : IsDerivRHS F A t₀ t₁) (hY₀ : Y₀ = A t₀)
    (hrec : ∀ k, k + 1 < d → Exactness.IsRecoverable
      (Set.range (actOn (ι := ι) fun i : Fin d => i.val < k + 1)) (ttRightProj V (k + 1))
      (A t₁)) (hd : 0 < d) :
    YK (d - 1) t₁ = A t₁
```

`Tensor.IsTTKSLStep.local_error` in [`LeanDLRA/Tensor/TT/ProjectorSplittingError.lean`, lines 159–167](../LeanDLRA/Tensor/TT/ProjectorSplittingError.lean#L159-L167):

```lean
theorem local_error (hs : IsTTKSLStep F U V t₀ t₁ Y₀ YK YS) {L B ε h : ℝ}
    (hF : IsLipschitzField F L) (hL : 0 ≤ L) (hB : IsBoundedField F B)
    (hcont : ∀ x, Continuous fun t => F t x)
    (hε : ∀ k, k + 1 < d → ∀ t ∈ Icc t₀ t₁,
      ‖(1 - ttLeftProj U (k + 1)) ((1 - ttRightProj V (k + 1)) (F t (YK k t₁)))‖ ≤ ε)
    (ht₁ : t₁ = t₀ + h) (hh : 0 ≤ h) {A : ℝ → Tensor ι} (hA : ODESolution F A t₀ t₁)
    (hA₀ : A t₀ = Y₀) (hd : 0 < d) :
    ‖YK (d - 1) t₁ - A t₁‖ ≤
      (∑ j ∈ Finset.range (d - 1), (2 + 3 * L * h) ^ j) * (h * (11 * L * B * h + ε))
```

`Tensor.tt_ksl_global_error` in [`LeanDLRA/Tensor/TT/ProjectorSplittingError.lean`, lines 185–201](../LeanDLRA/Tensor/TT/ProjectorSplittingError.lean#L185-L201):

```lean
theorem tt_ksl_global_error {F : ℝ → Tensor ι → Tensor ι} {L B ε : ℝ} (hF : IsLipschitzField F L)
    (hL : 0 ≤ L) (hB : IsBoundedField F B) (hcont : ∀ x, Continuous fun t => F t x)
    (hε₀ : 0 ≤ ε) {t₀ h H : ℝ} (hh : 0 ≤ h) (hhH : h ≤ H) {N : ℕ} {A : ℝ → Tensor ι}
    (hA : ODESolution F A t₀ (t₀ + N * h)) {U V : ℕ → TTCores ι β} {Y : ℕ → Tensor ι}
    {YK YS : ℕ → ℕ → ℝ → Tensor ι}
    (hstep : ∀ n < N, IsTTKSLStep F (U n) (V n) (t₀ + n * h) (t₀ + (n + 1) * h) (Y n) (YK n)
      (YS n))
    (hY : ∀ n < N, Y (n + 1) = YK n (d - 1) (t₀ + (n + 1) * h))
    (hε : ∀ n < N, ∀ k, k + 1 < d → ∀ t ∈ Icc (t₀ + n * h) (t₀ + (n + 1) * h),
      ‖(1 - ttLeftProj (U n) (k + 1)) ((1 - ttRightProj (V n) (k + 1))
        (F t (YK n k (t₀ + (n + 1) * h))))‖ ≤ ε)
    {δ T : ℝ} (hδ : ‖Y 0 - A t₀‖ ≤ δ) (hd : 0 < d) :
    ∀ n ≤ N, (n : ℝ) * h ≤ T →
      ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (L * T) * δ +
        T * Real.exp (L * T) * (∑ j ∈ Finset.range (d - 1), (2 + 3 * L * H) ^ j) * ε +
        11 * L * B * T * Real.exp (L * T) * (∑ j ∈ Finset.range (d - 1), (2 + 3 * L * H) ^ j) *
          h
```

`Tensor.IsTTKSLStep F U V t₀ t₁ Y₀ YK YS` is one step of the tensor-train projector-splitting
integrator: for the cores `k = 0, …, d - 1` a forward substep, and for the bonds a backward
substep, with new left-orthogonal cores `U` and old right-orthogonal cores `V`
(`LeanDLRA/Tensor/TT/ProjectorSplitting.lean`). The result of the step is `YK (d - 1) t₁`.

*Exactness.* For a field that does not depend on the state, `F(t, Y) = A'(t)`
(`IsDerivRHS F A t₀ t₁`), every substep is an explicit increment and the signed substep
projectors add up to the tangent projector of the format: one step returns
`Y₁ = Y₀ + ttTangentProj U V (A t₁ - A t₀)` (`Tensor.IsTTKSLStep.eq_add_ttTangentProj`), without
any rank condition. The first theorem: if `Y₀ = A t₀` and `A t₁` is recoverable at every inner
bond from the projection on the right modes (`hrec`, in the abstract form `Exactness.IsRecoverable`
that the matrix and tree cases use), the step is exact, `Y₁ = A t₁`.
`Tensor.IsTTKSLStep.exact_of_isUnit` derives the condition from invertible overlaps
`(W k)ᵀ ttRight V k`, where `A t₁` unfolds as `Uf k * S k * (W k)ᵀ` at bond `k`. Only the right
overlaps are used and the middle factor may be singular (module docstring). The second-order
sweep (forward and backward) is not treated. The file has an example on `ℝ² ⊗ ℝ² ⊗ ℝ²` with bond
dimension one (`TTKSLExample`) in which the hypotheses hold and the step is exact, although its
backward substeps end off the curve; with a doubly normal part added to the field
(`F = c + n`) the step misses the exact solution by `n`.

*Robust error.* If the field is `L`-Lipschitz, bounded by `B` and continuous in time, and the
normal bound `ε` holds at the forward substep values `YK k t₁` in the form
`‖(1 - ttLeftProj U (k + 1)) ((1 - ttRightProj V (k + 1)) (F t (YK k t₁)))‖ ≤ ε`, then for a step
started on the exact solution

`‖Y₁ - A t₁‖ ≤ c_d(h) h (11 L B h + ε)`, `c_d(h) = ∑_{j<d-1} (2 + 3 L h)^j`,

and for `N` steps with `h ≤ H` and `n h ≤ T` (`tt_ksl_global_error`)

`‖Y n - A (t₀ + n h)‖ ≤ e^{L T} δ + T e^{L T} c_d ε + 11 L B T e^{L T} c_d h`,
`c_d = ∑_{j<d-1} (2 + 3 L H)^j`.

The constants depend on the number `d` of cores, `L`, `B`, `T` and `H`, and on no singular value.
The constant `c_d` grows like `2^{d-1}`; it is the constant of the proof, and "robust" refers to
the independence of singular values, not to the dependence on `d`. The proof treats the sweep
from core `k` as one step of the matrix projector-splitting integrator for the field `P_{≤k} F`
whose L-step is solved inexactly by the sweep from core `k + 1`; for `d = 2` it is the matrix
bound. The step is not a step of the tree tensor network integrator on the linear tree
(section 8.3): there every inner node has an additional backward substep and a core step, so the
bound of section 8.3 does not apply to it directly.

Source: the module docstrings cite [LubichOseledetsVandereycken2015], Theorem 4.1 for the
substeps and Theorem 5.1 and Lemma 5.2 for exactness, and [KieriLubichWalach2016], §2.6.3 for the
inexact substeps.

**The tangent projector of tensor trains and quasi-optimality.** Let `X` and `Y` be tensor
trains with `d` modes and the same bond dimensions, with tangent projectors `P(X)`, `P(Y)`
(`ttTangentProj`), and let `ρ` be a lower bound of the singular values `σ_{|β k|}` of the
unfoldings of `X` and of `Y`. The file [`Tensor/TT/TangentNormal.lean`](../LeanDLRA/Tensor/TT/TangentNormal.lean) shows, for
all tensors `Z` and without a smallness condition on `‖X - Y‖`:

`Tensor.norm_ttTangentProj_sub_le` in [`LeanDLRA/Tensor/TT/TangentNormal.lean`, lines 544–553](../LeanDLRA/Tensor/TT/TangentNormal.lean#L544-L553):

```lean
theorem norm_ttTangentProj_sub_le [Unique (β 0)] [Unique (β d)] {A B A' B' : TTCores ι β}
    (hd : 0 < d) (hA : ∀ i, IsLeftOrth A i) (hB : ∀ i, IsRightOrth B i) (hAB : tt B = tt A)
    (hA' : ∀ i, IsLeftOrth A' i) (hB' : ∀ i, IsRightOrth B' i) (hAB' : tt B' = tt A') {ρ : ℝ}
    (hρ : 0 < ρ)
    (hσ : ∀ k, 0 < k → k < d → ρ ≤ (toEuclideanLin (unfold (fun i : Fin d => i.val < k)
      (tt A))).singularValues (Fintype.card (β k) - 1))
    (hσ' : ∀ k, 0 < k → k < d → ρ ≤ (toEuclideanLin (unfold (fun i : Fin d => i.val < k)
      (tt A'))).singularValues (Fintype.card (β k) - 1))
    (Z : Tensor ι) :
    ‖ttTangentProj A B Z - ttTangentProj A' B' Z‖ ≤ 2 * ρ⁻¹ * ‖tt A' - tt A‖ * ‖Z‖
```

The constant `2` does not depend on the number of modes. A vector in the range of the alternating
sum of nested interface projectors is tangent at every interface, and
`∑_{k < n} ‖(Ql k - Ql (k + 1)) z‖² ≤ ‖z‖²` for nested orthogonal projectors; these are the two
facts on which the bound rests. The bounds of the difference of the projectors in
[BachmayrEisenmannUschmajew2025, Prop. 4.11] and in Budzinskiy and Zamarashkin (arXiv 2110.03975,
Lemma 3.1) have the constants `4 d` and `2 (d - 1)`. The lemmas
`Tensor.norm_sub_ttTangentProj_apply_le_add` and
`Tensor.mul_norm_sub_ttTangentProj_apply_le_two_mul` of the file are the bound for a vector
tangent at `X` and the bound for an arbitrary `Z` in terms of `‖Z - P(X) Z‖`.

The normal component of a nearby tensor train is of second order with a constant that does not
depend on the number of modes. For `Y = tt A` with left-orthogonal cores `A` and right-orthogonal
cores `B` (`tt B = tt A`) and `e = ‖X - Y‖`, in
[`Tensor/TT/NormalSecondOrderTrain.lean`](../LeanDLRA/Tensor/TT/NormalSecondOrderTrain.lean):

`Tensor.norm_sub_ttTangentProj_tt_le` in [`LeanDLRA/Tensor/TT/NormalSecondOrderTrain.lean`, lines 328–335](../LeanDLRA/Tensor/TT/NormalSecondOrderTrain.lean#L328-L335):

```lean
theorem norm_sub_ttTangentProj_tt_le [Unique (β 0)] [Unique (β d)] {A B G : TTCores ι β}
    (hd : 0 < d) (hA : ∀ i, IsLeftOrth A i) (hB : ∀ i, IsRightOrth B i) (hAB : tt B = tt A)
    {ρ : ℝ}
    (hσ : ∀ k, 0 < k → k < d → ρ ≤ (toEuclideanLin (unfold (fun i : Fin d => i.val < k)
      (tt A))).singularValues (Fintype.card (β k) - 1))
    (he : 2 * ‖tt G - tt A‖ < ρ) :
    ‖tt G - ttTangentProj A B (tt G)‖ ≤
      ‖tt G - tt A‖ ^ 2 / √(2 * ρ * (ρ - 2 * ‖tt G - tt A‖))
```

To leading order in `e` the constant is `1 / √2`. The normal projector is the orthogonal sum
`1 - P = ∑_{k < n} (Ql k - Ql (k + 1)) (1 - Qr (k + 1))` over the interfaces
([`Tensor/TT/NormalSecondOrder.lean`](../LeanDLRA/Tensor/TT/NormalSecondOrder.lean)); the hypothesis at every interface is the
inequality `‖A M B‖ ≤ ρ⁻¹ ‖A M‖ ‖M B‖` for the `k`-th unfolding `M`, whose rank is at most the
`k`-th bond dimension. The bound of [BachmayrEisenmannUschmajew2025, Prop. 4.11] has the factor
`√(d - 1)` and the bound of Budzinskiy and Zamarashkin (arXiv 2110.03975, Lemma 3.1) the factor
`d - 1`, both for all `e`; the bound above needs `2 e < ρ` and has `ρ` at `Y` (the variant with
`ρ` at `X` is `Tensor.norm_sub_ttTangentProj_tt_le_of_le_singularValues_tt`).

For a solution `Y` of `Ẏ = P(Y) F(t, Y)` on the manifold of tensor trains of fixed bond
dimensions and a curve `X` of such tensor trains, the file
[`Tensor/TT/QuasiOptimalityNormalVelocity.lean`](../LeanDLRA/Tensor/TT/QuasiOptimalityNormalVelocity.lean) has the analogue of the rate of
section 3.8 in a tube `‖Y - X‖ ≤ ε < ρ/2`, with `ρ` a lower bound of the singular values of the
unfoldings of `X` only, `ν ≥ ‖(1 - P(X)) F(t, A)‖`, `ν' ≥ ‖(1 - P(Y)) F(t, A)‖`,
`g ≥ ‖P(X) F(t, A) - Ẋ‖`, and the rate `k = L + (ν + ν') / √(2 ρ (ρ - 2 ε))`:

`Tensor.norm_tt_sub_tt_le_integral_exp_integral` in [`LeanDLRA/Tensor/TT/QuasiOptimalityNormalVelocity.lean`, lines 131–160](../LeanDLRA/Tensor/TT/QuasiOptimalityNormalVelocity.lean#L131-L160):

```lean
theorem norm_tt_sub_tt_le_integral_exp_integral [Unique (β 0)] [Unique (β d)]
    {F : ℝ → Tensor ι → Tensor ι} {A X' : ℝ → Tensor ι} {AX BX AY BY : ℝ → TTCores ι β}
    {ρ ν ν' g ε : ℝ → ℝ} {a b L δ : ℝ} (hd : 0 < d) (hL : 0 ≤ L) (hF : IsLipschitzField F L)
    (hAX : ∀ t ∈ Icc a b, ∀ i, IsLeftOrth (AX t) i)
    (hBX : ∀ t ∈ Icc a b, ∀ i, IsRightOrth (BX t) i)
    (hABX : ∀ t ∈ Icc a b, tt (BX t) = tt (AX t))
    (hAY : ∀ t ∈ Icc a b, ∀ i, IsLeftOrth (AY t) i)
    (hBY : ∀ t ∈ Icc a b, ∀ i, IsRightOrth (BY t) i)
    (hABY : ∀ t ∈ Icc a b, tt (BY t) = tt (AY t))
    (hσX : ∀ t ∈ Icc a b, ∀ k, 0 < k → k < d → ρ t ≤ (toEuclideanLin
      (unfold (fun i : Fin d => i.val < k) (tt (AX t)))).singularValues
        (Fintype.card (β k) - 1))
    (hYc : ContinuousOn (fun t => tt (AY t)) (Icc a b))
    (hY : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t => tt (AY t))
      (ttTangentProj (AY t) (BY t) (F t (tt (AY t)))) (Ici t) t)
    (hAc : ContinuousOn A (Icc a b)) (hXc : ContinuousOn (fun t => tt (AX t)) (Icc a b))
    (hX : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t => tt (AX t)) (X' t) (Ici t) t)
    (hρc : ContinuousOn ρ (Icc a b)) (hνc : ContinuousOn ν (Icc a b))
    (hν'c : ContinuousOn ν' (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hεc : ContinuousOn ε (Icc a b))
    (hν : ∀ t ∈ Ico a b, ‖F t (A t) - ttTangentProj (AX t) (BX t) (F t (A t))‖ ≤ ν t)
    (hν' : ∀ t ∈ Ico a b, ‖F t (A t) - ttTangentProj (AY t) (BY t) (F t (A t))‖ ≤ ν' t)
    (hg : ∀ t ∈ Ico a b, ‖ttTangentProj (AX t) (BX t) (F t (A t)) - X' t‖ ≤ g t)
    (hε0 : ∀ t ∈ Icc a b, 0 ≤ ε t) (hερ : ∀ t ∈ Icc a b, 2 * ε t < ρ t)
    (htube : ∀ t ∈ Ico a b, ‖tt (AY t) - tt (AX t)‖ ≤ ε t)
    (hδ : ‖tt (AY a) - tt (AX a)‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖tt (AY t) - tt (AX t)‖ ≤
      Real.exp (∫ u in a..t, (L + (ν u + ν' u) / √(2 * ρ u * (ρ u - 2 * ε u)))) * δ +
        ∫ s in a..t, Real.exp (∫ u in s..t, (L + (ν u + ν' u) / √(2 * ρ u * (ρ u - 2 * ε u)))) *
          (L * ‖tt (AX s) - A s‖ + g s)
```

The second theorem of the file, `…_of_norm_ttTangentProj_le`, has the rate
`L + (2 ν + 2 ε μ/ρ) / √(2 ρ (ρ - 2 ε))` with `μ ≥ ‖P(X) F(t, A)‖`: all data are taken at the curve
`X`. No constant depends on the number `d` of modes; to leading order in `ε` the rate is
`L + √2 ν/ρ`. Not shown: the existence of the solution `Y` on the manifold of tensor trains is a
hypothesis of the theorems, as in section 3.7, and so is the tube condition `‖Y - X‖ ≤ ε`.

### 8.2 Tucker tensors

`Tensor.tuckerTangentProj_eq_starProjection` in [`LeanDLRA/Tensor/Tucker/Tangent.lean`, lines 311–315](../LeanDLRA/Tensor/Tucker/Tangent.lean#L311-L315):

```lean
theorem tuckerTangentProj_eq_starProjection (hPC : IsOrthProj PC) {s : Fin d → Type*}
    [∀ k, Fintype (s k)] {W : ∀ k, Matrix (∀ j : {j : Fin d // j ≠ k}, ι j) (s k) ℝ}
    (hWX : ∀ k, actOn (· ≠ k) (W k * (W k)ᵀ) (tucker C U) = tucker C U)
    (hWB : ∀ k, ∃ B : Matrix _ (s k) ℝ, W k = unfold (· ≠ k) (tucker C U) * B) :
    tuckerTangentProj U PC W = (tuckerTangentSpace U C PC).starProjection
```

The theorem has one more hypothesis than the quoted text shows: `hU : ∀ k, (U k)ᵀ * U k = 1`
(every basis matrix `U k` has orthonormal columns) is a variable of the section, declared with
`variable` and included with `include hU` before the theorem. At a Tucker tensor `tucker C U` with such basis matrices,
let `PC` be an orthogonal projector on the space of cores (`hPC`), and let `W k` be matrices
whose columns are combinations of the columns of the unfolding of `tucker C U` with respect to
the modes other than `k` (`hWB`), such that `W k * (W k)ᵀ`, acting on the modes other than `k`,
fixes `tucker C U` (`hWX`). Then the operator `tuckerTangentProj U PC W` is the orthogonal
projection onto `tuckerTangentSpace U C PC`. This space is defined in the same file as the span
of the tensors `tucker Ċ U + ∑ k, tucker C (Function.update U k (U̇ k))` with `PC Ċ = Ċ` and
`(U k)ᵀ * U̇ k = 0`; the manifold itself is not formalized (module docstring of the file).

Source: Bachmayr, Eisenmann and Uschmajew, arXiv 2308.16720, Proposition 4.2, as cited in the
docstring.

`IsTuckerBUGStep` in [`LeanDLRA/Integrators/TuckerBUG.lean`, lines 725–739](../LeanDLRA/Integrators/TuckerBUG.lean#L725-L739):

```lean
structure IsTuckerBUGStep (F : ℝ → E → E) (ε : ℝ) {d : ℕ} (Q₀ P₁ : Fin d → E →L[ℝ] E)
    (t₀ t₁ : ℝ) (Y₀ : E) (YK : Fin d → ℝ → E) (YS : ℝ → E) : Prop where
  projQ₀ : ∀ i, IsOrthProj (Q₀ i)
  projP₁ : ∀ i, IsOrthProj (P₁ i)
  /-- The new mode projectors act on different modes and commute. -/
  comm₁ : ∀ i j x, P₁ i (P₁ j x) = P₁ j (P₁ i x)
  /-- Mode-`i` K-step: `YK i' = Q₀ i F(t, YK i)` (the matrix K-step `K̇ᵢ = Fᵢ(t, Kᵢ V⁰ᵢᵀ) V⁰ᵢ`). -/
  kSol : ∀ i, ODESolution (fun t x => Q₀ i (F t x)) (YK i) t₀ t₁
  kStart : ∀ i, YK i t₀ = Y₀
  /-- The new mode-`i` basis captures `Kᵢ(t₁)`. -/
  kCap : ∀ i, P₁ i (YK i t₁) = YK i t₁
  kNormal : ∀ i, ∀ t ∈ Icc t₀ t₁, ‖(1 - P₁ i) ((1 - Q₀ i) (F t (YK i t₁)))‖ ≤ ε
  /-- Core (Galerkin) step: `YS' = Π F(t, YS)` with `Π = P₁ 0 ∘ ⋯ ∘ P₁ (d-1)`. -/
  sSol : ODESolution (fun t x => modeProd P₁ (F t x)) YS t₀ t₁
  sStart : YS t₀ = modeProd P₁ Y₀
```

`tucker_global_error_le` in [`LeanDLRA/Integrators/TuckerBUG.lean`, lines 875–887](../LeanDLRA/Integrators/TuckerBUG.lean#L875-L887):

```lean
theorem tucker_global_error_le (hF : IsLipschitzField F L) (hL : 0 ≤ L)
    (hB : IsBoundedField F B) (hε : 0 ≤ ε) {t₀ h H : ℝ} (hh : 0 ≤ h) (hhH : h ≤ H) {N : ℕ}
    {A : ℝ → E} (hA : ODESolution F A t₀ (t₀ + N * h)) {Q P : ℕ → Fin d → E →L[ℝ] E}
    {Y : ℕ → E} {YK : ℕ → Fin d → ℝ → E} {YS Φ : ℕ → ℝ → E}
    (hstep : ∀ n < N, IsTuckerBUGStep F ε (Q n) (P n) (t₀ + n * h) (t₀ + (n + 1) * h) (Y n)
      (YK n) (YS n))
    (hY : ∀ n < N, Y (n + 1) = YS n (t₀ + (n + 1) * h))
    (hΦ : ∀ n < N, ODESolution F (Φ n) (t₀ + n * h) (t₀ + (n + 1) * h))
    (hΦ₀ : ∀ n < N, Φ n (t₀ + n * h) = Y n) {δ T : ℝ} (hδ : ‖Y 0 - A t₀‖ ≤ δ) :
    ∀ n ≤ N, (n : ℝ) * h ≤ T →
      ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (L * T) * δ
        + T * Real.exp (L * T) * tuckerC₁ d L H * ε
        + T * Real.exp (L * T) * tuckerC₂ d L B H * h
```

The BUG integrator for Tucker tensors with `d` modes, in projector form on a general state
space: one K-step for every mode `i` with the projector `Q₀ i`, new mode projectors `P₁ i` that
commute and capture the K-step results, and a Galerkin step with the product of the new
projectors. The field `kNormal` bounds `(1 - P₁ i) (1 - Q₀ i) F` at the K-step results by `ε`.
The error theorem has the older form (global assumptions, given steps, exact solutions started
at the numerical values). Conclusion: for `n * h ≤ T`

`‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} δ + T e^{L T} (tuckerC₁ d L H ε + tuckerC₂ d L B H h)`.

The constants depend on `L`, `B`, the bound `H` on the step size, `T` and the number `d` of
modes (docstring of the theorem); no singular value appears in the statement.

Source: [CerutiLubich2022] (arXiv 2010.02022), Theorem 7, as cited in the docstring. The same
bound for a field that is Lipschitz and bounded only on a tube around the solution is
`tucker_global_error_le_of_tube`
([`LeanDLRA/Integrators/TuckerBUGCore.lean`](../LeanDLRA/Integrators/TuckerBUGCore.lean)); it
also has the older form, with given steps and given exact solutions.

`TuckerBUG.stepRel` in [`LeanDLRA/Tensor/Tucker/Defs.lean`, lines 70–79](../LeanDLRA/Tensor/Tucker/Defs.lean#L70-L79):

```lean
def stepRel (F : ℝ → Tensor ι → Tensor ι) (r : Fin d → ℕ) : StepRel (Tensor ι) :=
  fun t₀ t₁ Y₀ Y₁ =>
    ∃ (V₀ : ∀ i, Matrix (∀ k : {k : Fin d // k ≠ i}, ι k) (Fin (r i)) ℝ)
      (U₁ : ∀ i, Matrix (ι i) (Fin (r i)) ℝ) (YK : Fin d → ℝ → Tensor ι) (YS : ℝ → Tensor ι),
      (∀ i, (V₀ i)ᵀ * V₀ i = 1) ∧ (∀ i, actOn (· ≠ i) (V₀ i * (V₀ i)ᵀ) Y₀ = Y₀) ∧
      (∀ i, (U₁ i)ᵀ * U₁ i = 1) ∧
      (∀ i, ODESolution (fun t x => actOn (· ≠ i) (V₀ i * (V₀ i)ᵀ) (F t x)) (YK i) t₀ t₁) ∧
      (∀ i, YK i t₀ = Y₀) ∧ (∀ i, modeProj i (U₁ i) (YK i t₁) = YK i t₁) ∧
      ODESolution (fun t x => modeProd (fun i => modeProj i (U₁ i)) (F t x)) YS t₀ t₁ ∧
      YS t₀ = modeProd (fun i => modeProj i (U₁ i)) Y₀ ∧ Y₁ = YS t₁
```

`TuckerBUG.isTubeLocal_stepRel` in [`LeanDLRA/Tensor/Tucker/BUGRun.lean`, lines 144–147](../LeanDLRA/Tensor/Tucker/BUGRun.lean#L144-L147):

```lean
theorem isTubeLocal_stepRel (hr : ∀ i, r i ≤ Fintype.card (ι i))
    (hr' : ∀ i, r i ≤ Fintype.card (∀ k : {k : Fin d // k ≠ i}, ι k)) :
    StepMethod.IsTubeLocal (fun G : ℝ → Tensor ι → Tensor ι => stepRel G r) (ModeRankLE r)
      (d + 2)
```

`TuckerBUG.exists_run_norm_sub_le` in [`LeanDLRA/Tensor/Tucker/BUGRun.lean`, lines 234–247](../LeanDLRA/Tensor/Tucker/BUGRun.lean#L234-L247):

```lean
theorem exists_run_norm_sub_le
    (hP : DLRAProblem F A t₀ (t₀ + N * h) ρ L B)
    (hc : ContinuousOn (Function.uncurry F) (tubeSet A t₀ (t₀ + N * h) ρ))
    (hε : NormalBoundOn F (normalTriples r) (tubeSet A t₀ (t₀ + N * h) ρ) ε) (hε₀ : 0 ≤ ε)
    (hh : 0 ≤ h) (hhH : h ≤ H) (hNT : N * h ≤ T)
    (hr : ∀ i, r i ≤ Fintype.card (ι i))
    (hr' : ∀ i, r i ≤ Fintype.card (∀ k : {k : Fin d // k ≠ i}, ι k))
    {Y₀ : Tensor ι} (hY₀ : ModeRankLE r Y₀) (hδ : ‖Y₀ - A t₀‖ ≤ δ)
    (hsmall : Real.exp (L * T) * δ +
      T * Real.exp (L * T) * (tuckerC₁ d L H * ε + tuckerC₂ d L B H * h) + (d + 2) * B * h < ρ) :
    ∃ Y : ℕ → Tensor ι, Y 0 = Y₀ ∧ IsRun (stepRel F r) (uniformGrid t₀ h) N Y ∧
      ∀ n ≤ N, ModeRankLE r (Y n) ∧ ‖Y n - A (t₀ + n * h)‖ ≤
        Real.exp (L * T) * δ +
          T * Real.exp (L * T) * (tuckerC₁ d L H * ε + tuckerC₂ d L B H * h)
```

The Tucker BUG step as a relation between tensors, and its runs. For every mode `i` the K-step
solves `Ẏ = Q₀ i F(t, Y)` from `Y₀`, where the projector `Q₀ i` belongs to a co-range basis with
`r i` orthonormal columns that fixes `Y₀`; the updated mode basis `U₁ i` has `r i` orthonormal
columns and its mode projector fixes the result of the K-step; the Galerkin step solves
`Ẏ = Π F(t, Y)` from `Π Y₀`, with `Π` the product of the mode projectors. Admissible values are
the tensors of multilinear rank at most `r` (`Tensor.ModeRankLE`). The method is tube-local with
margin constant `d + 2` (`TuckerBUG.isTubeLocal_stepRel`; for two modes this is 4, that of the
matrix BUG integrator). The run theorem has the hypotheses of section 5.2 on the tube and a bound
`ε` on the normal part at the normal triples of the tube (`TuckerBUG.normalTriples r`): for every
mode `i` and every tensor `Y` fixed by a mode projector `P` and a co-range projector `Q`, both of
rank `r i`, `‖(1 - P) ((1 - Q) F(t, Y))‖ ≤ ε`. Conclusion: for a start value of multilinear rank
at most `r` a run exists, all its values have multilinear rank at most `r`, and

`‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} δ + T e^{L T} (tuckerC₁ d L H ε + tuckerC₂ d L B H h)`

if this bound plus `(d + 2) * B * h` is smaller than `ρ`. The constants do not depend on the
singular values of the unfoldings. `TuckerBUG.IsRun.norm_sub_le` gives the bound for every run.
In contrast to `tucker_global_error_le` and `tucker_global_error_le_of_tube`, the steps are shown
to exist and no exact solutions through the numerical values are assumed.

Source: [CerutiLubich2022] (arXiv 2010.02022), §5 and Theorem 7, as cited in the docstrings.

`tucker_ksl_exact` in [`LeanDLRA/Tensor/TTN/Abstract/ProjectorSplittingExactness.lean`, lines 82–88](../LeanDLRA/Tensor/TTN/Abstract/ProjectorSplittingExactness.lean#L82-L88):

```lean
theorem tucker_ksl_exact {d : ℕ} {F : ℝ → E → E} {A : ℝ → E} {ε t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : IsDerivRHS F A t₀ t₁) {Q₀ P₁ : Fin d → E →L[ℝ] E} {X : Fin (d + 1) → E}
    {K : Fin d → E} {YS : Fin d → ℝ → E} {YC : ℝ → E}
    (hs : IsTuckerKSLStep F ε Q₀ P₁ t₀ t₁ (A t₀) X K YS YC)
    (hK : IsExactKSteps F Q₀ P₁ t₀ t₁ X K) {𝓛 : Fin d → Set (E →L[ℝ] E)}
    (h𝓛 : ∀ i, P₁ i ∈ 𝓛 i) (hrec : ∀ i, Exactness.IsRecoverable (𝓛 i) (Q₀ i) (A t₁)) :
    YC t₁ = A t₁
```

Exactness of the nested projector-splitting integrator for Tucker tensors, in projector form on
a general state space. `IsTuckerKSLStep` is one step of the integrator with given values `K i`
of the K-substeps, and `IsExactKSteps` says that these are the exact substep values (both in
[`LeanDLRA/Tensor/Steps.lean`](../LeanDLRA/Tensor/Steps.lean)). Let the field be the derivative
of a given curve `A` (`hA`, `IsDerivRHS`), and let the step start at `A t₀`. If for every mode
`i` the value `A t₁` is recoverable from `Q₀ i (A t₁)` with respect to a class `𝓛 i` of
operators that contains the new projector `P₁ i` (`h𝓛`, `hrec`; `Exactness.IsRecoverable`), the
result of the step is `A t₁`. The recoverability takes the place of the invertibility condition
of the paper (docstring of the theorem).

Source: [LubichVandereyckenWalach2018, Thm. 3].

**The tangent projector of Tucker tensors: Lipschitz constant, lower bound and sharp constant.**
Let `X = C ×ₖ Uₖ` and `Y = C' ×ₖ U'ₖ` be Tucker tensors with `d` modes and the same multilinear
rank, with tangent projectors `P(X)`, `P(Y)` (`tuckerTangentProj` with the core projector `1`,
[BachmayrEisenmannUschmajew2025, Prop. 4.2]), and let `ρ` be a lower bound of the smallest nonzero
singular values of the `d` matricizations of `X`. In
[`Tensor/Tucker/ProjectorLipschitz.lean`](../LeanDLRA/Tensor/Tucker/ProjectorLipschitz.lean):

`Tensor.norm_tuckerTangentProj_sub_le` in [`LeanDLRA/Tensor/Tucker/ProjectorLipschitz.lean`, lines 345–357](../LeanDLRA/Tensor/Tucker/ProjectorLipschitz.lean#L345-L357):

```lean
theorem norm_tuckerTangentProj_sub_le (hU : ∀ k, (U k)ᵀ * U k = 1)
    (hWX : ∀ k, actOn (· ≠ k) (W k * (W k)ᵀ) (tucker C U) = tucker C U)
    (hWB : ∀ k, ∃ B : Matrix _ (s k) ℝ, W k = unfold (· ≠ k) (tucker C U) * B)
    (hr : ∀ k, (unfold (· ≠ k) (tucker C U)).rank = Fintype.card (r k))
    (hU' : ∀ k, (U' k)ᵀ * U' k = 1)
    (hWX' : ∀ k, actOn (· ≠ k) (W' k * (W' k)ᵀ) (tucker C' U') = tucker C' U')
    (hWB' : ∀ k, ∃ B : Matrix _ (s' k) ℝ, W' k = unfold (· ≠ k) (tucker C' U') * B)
    (hr' : ∀ k, (unfold (· ≠ k) (tucker C' U')).rank = Fintype.card (r k)) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hσ : ∀ k, ρ ≤ (toEuclideanLin (unfold (· ≠ k) (tucker C U))).singularValues
      (Fintype.card (r k) - 1)) (B : Tensor ι) :
    ‖tuckerTangentProj U' 1 W' B - tuckerTangentProj U 1 W B‖ ≤
      √d * ρ⁻¹ * ‖tucker C' U' - tucker C U‖ * ‖B‖
```

The bound is `‖P(Y) B - P(X) B‖ ≤ √d ρ⁻¹ ‖Y - X‖ ‖B‖` for all tensors `B`, in Frobenius norms,
without a smallness condition on `‖Y - X‖` and with `ρ` at `X` only. It rests on a comparison of
the normal component of the tangent projector with the `d` normal components of the tangent
projectors of the matricizations ([`Tensor/Tucker/TangentNormal.lean`](../LeanDLRA/Tensor/Tucker/TangentNormal.lean)):
`‖z - P z‖² ≤ ∑ᵢ ‖z - Tᵢ z‖²`. The bound of [BachmayrEisenmannUschmajew2025, Prop. 4.7] (also
global, in the operator norm, for constrained core manifolds) has the constant
`2 (√2 + 1) d` for the Tucker manifold. For matrices (`d = 2`) the constant is `1`
(`norm_tangentProjAt_sub_le_inv_mul`); the constant `√d` is not claimed to be optimal.

The constant `1` of the matrix case is not valid for three modes. The file
[`Tensor/Tucker/ProjectorLowerBound.lean`](../LeanDLRA/Tensor/Tucker/ProjectorLowerBound.lean) has tensors of multilinear rank `(1, 1, 1)`
in `ℝ^{2 × 2 × 2}` with `ρ = 1`:

`Tensor.exists_mul_le_norm_tuckerTangentProj_sub` in [`LeanDLRA/Tensor/Tucker/ProjectorLowerBound.lean`, lines 483–499](../LeanDLRA/Tensor/Tucker/ProjectorLowerBound.lean#L483-L499):

```lean
theorem exists_mul_le_norm_tuckerTangentProj_sub :
    ∃ (U U' : ∀ _ : Fin 3, Matrix (Fin 2) (Fin 1) ℝ) (C C' : Tensor fun _ : Fin 3 => Fin 1)
      (W W' : ∀ k : Fin 3, Matrix (∀ _ : {j : Fin 3 // j ≠ k}, Fin 2) (Fin 1) ℝ) (ρ : ℝ)
      (B : Tensor fun _ : Fin 3 => Fin 2),
      (∀ k, (U k)ᵀ * U k = 1) ∧
      (∀ k, actOn (· ≠ k) (W k * (W k)ᵀ) (tucker C U) = tucker C U) ∧
      (∀ k, ∃ B : Matrix _ (Fin 1) ℝ, W k = unfold (· ≠ k) (tucker C U) * B) ∧
      (∀ k, (unfold (· ≠ k) (tucker C U)).rank = Fintype.card (Fin 1)) ∧
      (∀ k, (U' k)ᵀ * U' k = 1) ∧
      (∀ k, actOn (· ≠ k) (W' k * (W' k)ᵀ) (tucker C' U') = tucker C' U') ∧
      (∀ k, ∃ B : Matrix _ (Fin 1) ℝ, W' k = unfold (· ≠ k) (tucker C' U') * B) ∧
      (∀ k, (unfold (· ≠ k) (tucker C' U')).rank = Fintype.card (Fin 1)) ∧
      0 < ρ ∧
      (∀ k, ρ ≤ (toEuclideanLin (unfold (· ≠ k) (tucker C U))).singularValues
        (Fintype.card (Fin 1) - 1)) ∧
      23 / 20 * (ρ⁻¹ * ‖tucker C' U' - tucker C U‖ * ‖B‖) ≤
        ‖tuckerTangentProj U' 1 W' B - tuckerTangentProj U 1 W B‖
```

So every constant `c` in `‖P(Y) B - P(X) B‖ ≤ c ρ⁻¹ ‖Y - X‖ ‖B‖` for three modes satisfies
`c ≥ 23/20`, while `norm_tuckerTangentProj_sub_le` has `c = √3`. The sharpness theorem for
rank-one tensors below gives more: for three modes every such constant is at least `2 / √3 ≈
1.1547 > 23/20` (rank-one data in `ℝ^{2 × 2 × 2}` with `ρ = ‖X‖`, the one nonzero singular value of
every matricization, meet the hypotheses of the three-mode statement; this step is on paper, and
is not a statement of the core). The example is
`X = e₁ ⊗ e₁ ⊗ e₁`, `Y = v ⊗ v ⊗ v` with `v = (840/841, 41/841)` and the tangent vector
`B = e₂ ⊗ e₁ ⊗ e₁ + e₁ ⊗ e₂ ⊗ e₁ + e₁ ⊗ e₁ ⊗ e₂` at `X`; the quotient `|⟪B, N⟫|/(‖Y - X‖ ‖B‖ ‖N‖)`
for the normal vector `N` at `Y` tends to `2 / √3` as the angle tends to zero, the norm of the
second fundamental form of the manifold of tensors of rank one with three modes at a tensor of
norm one.

For tensors of multilinear rank `(1, …, 1)` (elementary tensors, the cone over the Segre manifold)
with `d ≥ 2` modes the constant is `√(2 (d - 1)/d)`, in
[`Tensor/Tucker/ProjectorLipschitzRankOne.lean`](../LeanDLRA/Tensor/Tucker/ProjectorLipschitzRankOne.lean):

`Tensor.norm_tuckerTangentProj_sub_le_of_unique` in [`LeanDLRA/Tensor/Tucker/ProjectorLipschitzRankOne.lean`, lines 674–682](../LeanDLRA/Tensor/Tucker/ProjectorLipschitzRankOne.lean#L674-L682):

```lean
theorem norm_tuckerTangentProj_sub_le_of_unique (hd : 2 ≤ d) (hU : ∀ k, (U k)ᵀ * U k = 1)
    (hWX : ∀ k, actOn (· ≠ k) (W k * (W k)ᵀ) (tucker C U) = tucker C U)
    (hWB : ∀ k, ∃ B : Matrix _ (s k) ℝ, W k = unfold (· ≠ k) (tucker C U) * B)
    (hX : tucker C U ≠ 0) (hU' : ∀ k, (U' k)ᵀ * U' k = 1)
    (hWX' : ∀ k, actOn (· ≠ k) (W' k * (W' k)ᵀ) (tucker C' U') = tucker C' U')
    (hWB' : ∀ k, ∃ B : Matrix _ (s' k) ℝ, W' k = unfold (· ≠ k) (tucker C' U') * B)
    (hY : tucker C' U' ≠ 0) (B : Tensor ι) :
    ‖tuckerTangentProj U' 1 W' B - tuckerTangentProj U 1 W B‖ ≤
      √(2 * ((d : ℝ) - 1) / d) * ‖tucker C U‖⁻¹ * ‖tucker C' U' - tucker C U‖ * ‖B‖
```

Here `‖X‖` is the nonzero singular value of every matricization of `X`, and the constant
`√(2 (d - 1)/d) < √2` replaces `√d`; for `d = 2` it is `1`. The value is published as the maximal
curvature of the geodesics of the Segre manifold in the unit sphere ([BreidingEggleston2023, Thm.
1.2]), an infinitesimal quantity that equals the normal curvature of the cone at norm one. The
statement above is a global bound at finite distance with that constant, and the sharpness
statement below says that every valid constant is at least it; that global bound was not found in
the sources read. The proof has three parts: the distance `(1 - ∏ₖ cₖ²) ‖X‖² ≤ ‖Y - X‖²` with the
cosines `cₖ` of the angles of the factors; the inequality `‖Z - P(Y) Z‖² ≤ 2 (d - 1)/d
(1 - ∏ₖ cₖ²) ‖Z‖²` for `Z` tangent at `X`; and the bound of the difference of two orthogonal
projectors by the two one-sided bounds. The constant cannot be lowered
([`Tensor/Tucker/ProjectorLipschitzRankOneSharp.lean`](../LeanDLRA/Tensor/Tucker/ProjectorLipschitzRankOneSharp.lean)):

`Tensor.exists_mul_lt_norm_tuckerTangentProj_sub_of_unique` in [`LeanDLRA/Tensor/Tucker/ProjectorLipschitzRankOneSharp.lean`, lines 341–355](../LeanDLRA/Tensor/Tucker/ProjectorLipschitzRankOneSharp.lean#L341-L355):

```lean
theorem exists_mul_lt_norm_tuckerTangentProj_sub_of_unique {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq : q < √(2 * ((d : ℝ) - 1) / d)) :
    ∃ (U U' : ∀ _ : Fin d, Matrix (Fin 2) (Fin 1) ℝ) (C : Tensor fun _ : Fin d => Fin 1)
      (W W' : ∀ k : Fin d, Matrix (∀ _ : {j : Fin d // j ≠ k}, Fin 2) (Fin 1) ℝ)
      (B : Tensor fun _ : Fin d => Fin 2),
      (∀ k, (U k)ᵀ * U k = 1) ∧
      (∀ k, actOn (· ≠ k) (W k * (W k)ᵀ) (tucker C U) = tucker C U) ∧
      (∀ k, ∃ B : Matrix _ (Fin 1) ℝ, W k = unfold (· ≠ k) (tucker C U) * B) ∧
      tucker C U ≠ 0 ∧
      (∀ k, (U' k)ᵀ * U' k = 1) ∧
      (∀ k, actOn (· ≠ k) (W' k * (W' k)ᵀ) (tucker C U') = tucker C U') ∧
      (∀ k, ∃ B : Matrix _ (Fin 1) ℝ, W' k = unfold (· ≠ k) (tucker C U') * B) ∧
      tucker C U' ≠ 0 ∧
      q * (‖tucker C U‖⁻¹ * ‖tucker C U' - tucker C U‖ * ‖B‖) <
        ‖tuckerTangentProj U' 1 W' B - tuckerTangentProj U 1 W B‖
```

For every `d ≥ 2` and every `q < √(2 (d - 1)/d)` there are such tensors in `ℝ^{2 × ⋯ × 2}` and a
tensor `B` with `q ‖X‖⁻¹ ‖Y - X‖ ‖B‖ < ‖P(Y) B - P(X) B‖`
(`Tensor.sqrt_le_of_forall_norm_tuckerTangentProj_sub_le` says that every valid constant is at
least `√(2 (d - 1)/d)`). Not shown: the optimal constant for `d ≥ 3` over all multilinear
ranks, and whether `√d` is sharp; for `d = 3` the optimal constant lies between `2 / √3` and
`√3`.

**The normal component of a nearby Tucker tensor.** With `ρ` a lower bound of the smallest
nonzero singular values of the matricizations of `Y` and `e = ‖X - Y‖`, in
[`Tensor/Tucker/NormalSecondOrder.lean`](../LeanDLRA/Tensor/Tucker/NormalSecondOrder.lean):

`Tensor.norm_sub_tuckerTangentProj_tucker_le` in [`LeanDLRA/Tensor/Tucker/NormalSecondOrder.lean`, lines 433–442](../LeanDLRA/Tensor/Tucker/NormalSecondOrder.lean#L433-L442):

```lean
theorem norm_sub_tuckerTangentProj_tucker_le (hU : ∀ k, (U k)ᵀ * U k = 1)
    (hU' : ∀ k, (U' k)ᵀ * U' k = 1)
    (hWX' : ∀ k, actOn (· ≠ k) (W' k * (W' k)ᵀ) (tucker C' U') = tucker C' U')
    (hWB' : ∀ k, ∃ B : Matrix _ (s' k) ℝ, W' k = unfold (· ≠ k) (tucker C' U') * B) {ρ : ℝ}
    (hσ' : ∀ k, ρ ≤ (toEuclideanLin (unfold (· ≠ k) (tucker C' U'))).singularValues
      (Fintype.card (r k) - 1))
    (he : 2 * ‖tucker C U - tucker C' U'‖ < ρ) :
    ‖tucker C U - tuckerTangentProj U' 1 W' (tucker C U)‖ ≤
      ‖tucker C U - tucker C' U'‖ ^ 2 /
        √(2 * ρ * (ρ - 2 * ‖tucker C U - tucker C' U'‖))
```

The normal component of `X` at `Y` is of second order in `e` with a constant that does not depend
on the number of modes; to leading order the constant is `1 / √2`. The bound of
[BachmayrEisenmannUschmajew2025, Prop. 4.9] is `√d e²/ρ` (for all `e`, with `ρ` at the other
point). The proof uses the prefix products `P₀ 0 ⋯ P₀ (i - 1)` of the mode projectors and the
inequality `‖A M B‖ ≤ ρ⁻¹ ‖A M‖ ‖M B‖` for a matrix `M` of rank at most `q` with `ρ ≤ σ_{q-1}(M)`.
The abstract form of the comparison of tangent vectors at two frames without the factor `√d` is
in [`Tensor/Tucker/TangentNormalPrefix.lean`](../LeanDLRA/Tensor/Tucker/TangentNormalPrefix.lean); there the bound
`σ ‖T - P T‖ ≤ 2 ‖x - y‖ ‖T‖` holds under two hypotheses per mode that are instances of the
inequality above, and the file does not carry out the matricization.

**Quasi-optimality of Tucker DLRA with the normal velocity as growth rate.** For a solution `Y`
of `Ẏ = P(Y) F(t, Y)` in the tube `‖Y - X‖ ≤ ε < ρ/2` around a curve `X` of Tucker tensors, with
`ν ≥ ‖(1 - P(X)) F(t, A)‖`, `ν' ≥ ‖(1 - P(Y)) F(t, A)‖`, `g ≥ ‖P(X) F(t, A) - Ẋ‖` and `ρ` a lower
bound of the smallest nonzero singular values of all matricizations of `X` and of `Y`, the file
[`Tensor/Tucker/QuasiOptimalityNormalVelocity.lean`](../LeanDLRA/Tensor/Tucker/QuasiOptimalityNormalVelocity.lean) has the bound of section 3.8
with the rate `k = L + (ν + ν') / √(2 ρ (ρ - 2 ε))`, which does not depend on `d`:

`Tensor.norm_tucker_sub_tucker_le_integral_exp_integral` in [`LeanDLRA/Tensor/Tucker/QuasiOptimalityNormalVelocity.lean`, lines 266–306](../LeanDLRA/Tensor/Tucker/QuasiOptimalityNormalVelocity.lean#L266-L306):

```lean
theorem norm_tucker_sub_tucker_le_integral_exp_integral {F : ℝ → Tensor ι → Tensor ι}
    {A X' : ℝ → Tensor ι} {CX CY : ℝ → Tensor r} {UX UY : ℝ → ∀ k, Matrix (ι k) (r k) ℝ}
    {WX : ℝ → ∀ k, Matrix (∀ j : {j : Fin d // j ≠ k}, ι j) (s k) ℝ}
    {WY : ℝ → ∀ k, Matrix (∀ j : {j : Fin d // j ≠ k}, ι j) (s' k) ℝ}
    {ρ ν ν' g ε : ℝ → ℝ} {a b L δ : ℝ} (hL : 0 ≤ L) (hF : IsLipschitzField F L)
    (hUX : ∀ t ∈ Icc a b, ∀ k, (UX t k)ᵀ * UX t k = 1)
    (hWXfix : ∀ t ∈ Icc a b, ∀ k,
      actOn (· ≠ k) (WX t k * (WX t k)ᵀ) (tucker (CX t) (UX t)) = tucker (CX t) (UX t))
    (hWXB : ∀ t ∈ Icc a b, ∀ k,
      ∃ B : Matrix _ (s k) ℝ, WX t k = unfold (· ≠ k) (tucker (CX t) (UX t)) * B)
    (hUY : ∀ t ∈ Icc a b, ∀ k, (UY t k)ᵀ * UY t k = 1)
    (hWYfix : ∀ t ∈ Icc a b, ∀ k,
      actOn (· ≠ k) (WY t k * (WY t k)ᵀ) (tucker (CY t) (UY t)) = tucker (CY t) (UY t))
    (hWYB : ∀ t ∈ Icc a b, ∀ k,
      ∃ B : Matrix _ (s' k) ℝ, WY t k = unfold (· ≠ k) (tucker (CY t) (UY t)) * B)
    (hσX : ∀ t ∈ Icc a b, ∀ k, ρ t ≤ (toEuclideanLin (unfold (· ≠ k)
      (tucker (CX t) (UX t)))).singularValues (Fintype.card (r k) - 1))
    (hσY : ∀ t ∈ Icc a b, ∀ k, ρ t ≤ (toEuclideanLin (unfold (· ≠ k)
      (tucker (CY t) (UY t)))).singularValues (Fintype.card (r k) - 1))
    (hYc : ContinuousOn (fun t => tucker (CY t) (UY t)) (Icc a b))
    (hY : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t => tucker (CY t) (UY t))
      (tuckerTangentProj (UY t) 1 (WY t) (F t (tucker (CY t) (UY t)))) (Ici t) t)
    (hAc : ContinuousOn A (Icc a b))
    (hXc : ContinuousOn (fun t => tucker (CX t) (UX t)) (Icc a b))
    (hX : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t => tucker (CX t) (UX t)) (X' t) (Ici t) t)
    (hρc : ContinuousOn ρ (Icc a b)) (hνc : ContinuousOn ν (Icc a b))
    (hν'c : ContinuousOn ν' (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hεc : ContinuousOn ε (Icc a b))
    (hν : ∀ t ∈ Ico a b,
      ‖F t (A t) - tuckerTangentProj (UX t) 1 (WX t) (F t (A t))‖ ≤ ν t)
    (hν' : ∀ t ∈ Ico a b,
      ‖F t (A t) - tuckerTangentProj (UY t) 1 (WY t) (F t (A t))‖ ≤ ν' t)
    (hg : ∀ t ∈ Ico a b, ‖tuckerTangentProj (UX t) 1 (WX t) (F t (A t)) - X' t‖ ≤ g t)
    (hε0 : ∀ t ∈ Icc a b, 0 ≤ ε t) (hερ : ∀ t ∈ Icc a b, 2 * ε t < ρ t)
    (htube : ∀ t ∈ Ico a b, ‖tucker (CY t) (UY t) - tucker (CX t) (UX t)‖ ≤ ε t)
    (hδ : ‖tucker (CY a) (UY a) - tucker (CX a) (UX a)‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖tucker (CY t) (UY t) - tucker (CX t) (UX t)‖ ≤
      Real.exp (∫ u in a..t, (L + (ν u + ν' u) / √(2 * ρ u * (ρ u - 2 * ε u)))) * δ +
        ∫ s in a..t,
          Real.exp (∫ u in s..t, (L + (ν u + ν' u) / √(2 * ρ u * (ρ u - 2 * ε u)))) *
            (L * ‖tucker (CX s) (UX s) - A s‖ + g s)
```

To leading order in `ε` the rate is `L + √2 ν/ρ`. The error bound in a real inner product space for
a curve `Y` with `Ẏ = P_Y(t) F(t, Y)` and any rate `κ` with
`⟪Y - X, (P_Y - P_X) F(t, A)⟫ ≤ κ ‖Y - X‖²` is
`LeanDLRA.norm_sub_le_integral_exp_integral_of_inner_apply_sub_apply_le`, and for Tucker tensors
`Tensor.inner_sub_tuckerTangentProj_sub_le` gives the pairing with the factor
`1/√(2 ρ (ρ - 2 ‖Y - X‖))`. What is not shown: the existence of the solution `Y` is a hypothesis,
as is the tube condition.

### 8.3 Tree tensor networks

The integrators for tree tensor networks are stated on two levels. On the projector level a
step is a recursive predicate on a general real inner product space:
`IsTTNKSLStep` (projector splitting) over a tree shape `TreeShape`, and `IsTTNBUGStep`,
`IsAugTTNBUGStep`, `IsParTTNBUGStep` (fixed-rank, rank-adaptive and parallel BUG) over a frame
`TTNFrame`, the tree with its old projectors and the classes of admissible new projectors. The
predicates are defined in [`LeanDLRA/Tensor/Steps.lean`](../LeanDLRA/Tensor/Steps.lean), the
theorems about them are in the folder
[`LeanDLRA/Tensor/TTN/Abstract`](../LeanDLRA/Tensor/TTN/Abstract). On the second level the
steps act on tensors over a dimension tree (`DimTree`), in the folder
[`LeanDLRA/Tensor/TTN`](../LeanDLRA/Tensor/TTN). Each of the four steps on tensors is an
instance of its predicate of the projector level
(`DimTree.IsProjectorSplittingStep.isTTNKSLStep`,
`DimTree.BasisFrame.IsBUGStep.isTTNBUGStep`, `DimTree.BasisFrame.IsAugBUGStep.isAugTTNBUGStep`,
`DimTree.BasisFrame.IsParBUGStep.isParTTNBUGStep`), so the four error bounds hold for tensors.

`DimTree.projectorSplitting_global_error` in [`LeanDLRA/Tensor/TTN/ProjectorSplitting.lean`, lines 178–187](../LeanDLRA/Tensor/TTN/ProjectorSplitting.lean#L178-L187):

```lean
theorem projectorSplitting_global_error.{v} (τ : DimTree κ) {L B T : ℝ} (hL : 0 ≤ L)
    (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ c₀ c₁ c₂ : ℝ, ∀ {ι : κ → Type v} [∀ k, Fintype (ι k)] {F : ℝ → Tensor ι → Tensor ι}
      {ε δ t₀ h : ℝ} {N : ℕ} {A : ℝ → Tensor ι} {Y : ℕ → Tensor ι},
      IsLipschitzField F L → IsBoundedField F B → (∀ x, Continuous fun t => F t x) → 0 ≤ ε →
      0 ≤ h → (N : ℝ) * h ≤ T → ODESolution F A t₀ (t₀ + N * h) →
      (∀ n < N, τ.IsProjectorSplittingStep F ε (t₀ + n * h) (t₀ + (n + 1) * h) (Y n)
        (Y (n + 1))) →
      ‖Y 0 - A t₀‖ ≤ δ →
      ∀ n ≤ N, ‖Y n - A (t₀ + n * h)‖ ≤ c₀ * δ + c₁ * ε + c₂ * h
```

The recursive projector-splitting integrator on tensors over a dimension tree `τ`. For `τ` and
`L, B, T ≥ 0` there are constants `c₀`, `c₁`, `c₂` such that for all mode index types and all
fields that are Lipschitz with constant `L`, bounded by `B` and continuous in time, `N` given
steps of size `h ≥ 0` with `N * h ≤ T` satisfy `‖Y n - A (t₀ + n * h)‖ ≤ c₀ δ + c₁ ε + c₂ h`
for `n ≤ N`. The constants are chosen before the mode index types, the field and the data of
the run, so they depend on `τ`, `L`, `B` and `T` only; their values are not given. `ε` is the
bound of the step predicate `DimTree.IsProjectorSplittingStep`. The theorem is derived from the
projector-level theorem `ttn_ksl_global_error`.

Source: Ceruti, Lubich and Walach, arXiv 2002.11392, Theorem 6.1, as cited in the docstring;
the docstring of `ttn_ksl_global_error` cites [CerutiLubichWalach2021, Thm. 6.1].

`ttn_global_error_le` in [`LeanDLRA/Tensor/TTN/Abstract/BUG.lean`, lines 351–359](../LeanDLRA/Tensor/TTN/Abstract/BUG.lean#L351-L359):

```lean
theorem ttn_global_error_le [CompleteSpace E] (hF : IsLipschitzField F L) (hL : 0 ≤ L)
    (hB : IsBoundedField F B) (hcont : ∀ x, Continuous fun t => F t x) (hε : 0 ≤ ε)
    {t₀ h : ℝ} (hh : 0 ≤ h) {N : ℕ} {A : ℝ → E} (hA : ODESolution F A t₀ (t₀ + N * h))
    {fr : ℕ → TTNFrame E} {Y : ℕ → E} {s ℓ : ℕ} (hsize : ∀ n < N, (fr n).size ≤ s)
    (hheight : ∀ n < N, (fr n).height ≤ ℓ) (hLh : 2 * L * h * ℓ ≤ 1)
    (hstep : ∀ n < N, IsTTNBUGStep (fr n) F ε (t₀ + n * h) (t₀ + (n + 1) * h) (Y n) (Y (n + 1)))
    {δ T : ℝ} (hδ : ‖Y 0 - A t₀‖ ≤ δ) :
    ∀ n ≤ N, (n : ℝ) * h ≤ T →
      ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (L * T) * (δ + T * (3 * s * (ε + 6 * L * B * h)))
```

`augTTN_global_error_le` in [`LeanDLRA/Tensor/TTN/Abstract/RankAdaptiveBUG.lean`, lines 403–414](../LeanDLRA/Tensor/TTN/Abstract/RankAdaptiveBUG.lean#L403-L414):

```lean
theorem augTTN_global_error_le [CompleteSpace E] (hF : IsLipschitzField F L) (hL : 0 ≤ L)
    (hB : IsBoundedField F B) (hcont : ∀ x, Continuous fun t => F t x) (hε : 0 ≤ ε)
    (hϑ : 0 ≤ ϑ) {t₀ h : ℝ} (hh : 0 ≤ h) {N : ℕ} {A : ℝ → E}
    (hA : ODESolution F A t₀ (t₀ + N * h)) {fr : ℕ → TTNFrame E} {Y : ℕ → E} {s ℓ : ℕ}
    (hsize : ∀ n < N, (fr n).size ≤ s) (hheight : ∀ n < N, (fr n).height ≤ ℓ)
    (hLh : 2 * L * h * ℓ ≤ 1)
    (hstep : ∀ n < N,
      IsAugTTNBUGStep (fr n) F ε ϑ (t₀ + n * h) (t₀ + (n + 1) * h) (Y n) (Y (n + 1)))
    {δ T : ℝ} (hδ : ‖Y 0 - A t₀‖ ≤ δ) :
    ∀ n ≤ N, (n : ℝ) * h ≤ T →
      ‖Y n - A (t₀ + n * h)‖ ≤
        Real.exp (L * T) * (δ + T * (3 * s * (ε + 6 * L * B * h)) + 3 * s * (n * ϑ))
```

The fixed-rank and the rank-adaptive BUG integrator, on the projector level. The field is
Lipschitz with constant `L`, bounded by `B` and continuous in time, on the whole space, which
has to be complete. The steps are given (`hstep`), with frames `fr n` that have at most `s`
nodes and height at most `ℓ` (`hsize`, `hheight`), and the step size satisfies
`2 * L * h * ℓ ≤ 1` (`hLh`). `ε` is the bound of the step predicate and `ϑ` the truncation
tolerance of the rank-adaptive step. Conclusions: for `n ≤ N` with `n * h ≤ T`

`‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} (δ + 3 s T (ε + 6 L B h))` (fixed rank),

`‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} (δ + 3 s T (ε + 6 L B h) + 3 s n ϑ)` (rank-adaptive).

The constants are explicit and depend on `L`, `B`, `T` and the number of nodes; no singular
value appears in the statements.

Source: the docstring of the first theorem calls it the analogue for the BUG integrator of
[CerutiLubichWalach2021, Thm. 6.1], which treats the projector-splitting integrator. The
docstring of the second names [CerutiLubichSulz2023] for the integrator and cites no theorem of
a paper for the bound.

`DimTree.BasisFrame.bug_global_error` in [`LeanDLRA/Tensor/TTN/BUG.lean`, lines 87–97](../LeanDLRA/Tensor/TTN/BUG.lean#L87-L97):

```lean
theorem bug_global_error {τ : DimTree κ} (hv : τ.IsValid) {F : ℝ → Tensor ι → Tensor ι}
    {L B ε : ℝ} (hF : IsLipschitzField F L) (hL : 0 ≤ L) (hB : IsBoundedField F B)
    (hcont : ∀ x, Continuous fun t => F t x) (hε : 0 ≤ ε)
    {t₀ h : ℝ} (hh : 0 ≤ h) (hLh : 2 * L * h * τ.treeHeight ≤ 1) {N : ℕ}
    {A : ℝ → Tensor ι} (hA : ODESolution F A t₀ (t₀ + N * h)) {f : ℕ → BasisFrame ι τ}
    {Y : ℕ → Tensor ι}
    (hstep : ∀ n < N, (f n).IsBUGStep F ε (t₀ + n * h) (t₀ + (n + 1) * h) (Y n) (Y (n + 1)))
    {δ T : ℝ} (hδ : ‖Y 0 - A t₀‖ ≤ δ) :
    ∀ n ≤ N, (n : ℝ) * h ≤ T →
      ‖Y n - A (t₀ + n * h)‖ ≤
        Real.exp (L * T) * (δ + T * (3 * τ.nodeCount * (ε + 6 * L * B * h)))
```

`DimTree.BasisFrame.augBUG_global_error` in [`LeanDLRA/Tensor/TTN/RankAdaptiveBUG.lean`, lines 112–122](../LeanDLRA/Tensor/TTN/RankAdaptiveBUG.lean#L112-L122):

```lean
theorem augBUG_global_error {τ : DimTree κ} (hv : τ.IsValid) {F : ℝ → Tensor ι → Tensor ι}
    {L B ε ϑ : ℝ} (hF : IsLipschitzField F L) (hL : 0 ≤ L) (hB : IsBoundedField F B)
    (hcont : ∀ x, Continuous fun t => F t x) (hε : 0 ≤ ε) (hϑ : 0 ≤ ϑ)
    {t₀ h : ℝ} (hh : 0 ≤ h) (hLh : 2 * L * h * τ.treeHeight ≤ 1) {N : ℕ}
    {A : ℝ → Tensor ι} (hA : ODESolution F A t₀ (t₀ + N * h)) {f : ℕ → BasisFrame ι τ}
    {Y : ℕ → Tensor ι}
    (hstep : ∀ n < N, (f n).IsAugBUGStep F ε ϑ (t₀ + n * h) (t₀ + (n + 1) * h) (Y n) (Y (n + 1)))
    {δ T : ℝ} (hδ : ‖Y 0 - A t₀‖ ≤ δ) :
    ∀ n ≤ N, (n : ℝ) * h ≤ T →
      ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (L * T) *
        (δ + T * (3 * τ.nodeCount * (ε + 6 * L * B * h)) + 3 * τ.nodeCount * (n * ϑ))
```

The same two bounds on tensors over a valid dimension tree `τ` (`hv`), for the steps
`DimTree.BasisFrame.IsBUGStep` and `DimTree.BasisFrame.IsAugBUGStep` with basis frames `f n` of
the tree. The number of nodes is `τ.nodeCount`, and the condition on the step size is
`2 * L * h * τ.treeHeight ≤ 1` (`hLh`). In the rank-adaptive step the truncation is the clause
`‖Y₁ - YS t₁‖ ≤ ϑ` of the step predicate; the core has no truncation of a tree tensor network
that is proved to satisfy it (section "TODO" of the two module docstrings).

`DimTree.BasisFrame.parBUG_global_error` in [`LeanDLRA/Tensor/TTN/ParallelBUG.lean`, lines 155–167](../LeanDLRA/Tensor/TTN/ParallelBUG.lean#L155-L167):

```lean
theorem parBUG_global_error {τ : DimTree κ} (hv : τ.IsValid) {F : ℝ → Tensor ι → Tensor ι}
    {L B Lt ε ϑ : ℝ} (hF : IsLipschitzField F L) (hL : 0 ≤ L) (hB : IsBoundedField F B)
    (hcont : ∀ x, Continuous fun t => F t x) (hLt : 0 ≤ Lt)
    (hFt : ∀ s t x, s ≤ t → ‖F t x - F s x‖ ≤ Lt * (t - s)) (hε : 0 ≤ ε) (hϑ : 0 ≤ ϑ)
    {t₀ h : ℝ} (hh : 0 ≤ h) (hLh : 2 * L * h * τ.treeHeight ≤ 1) {N : ℕ}
    {A : ℝ → Tensor ι} (hA : ODESolution F A t₀ (t₀ + N * h)) {f : ℕ → BasisFrame ι τ}
    {Y : ℕ → Tensor ι}
    (hstep : ∀ n < N, (f n).IsParBUGStep F ε ϑ (t₀ + n * h) (t₀ + (n + 1) * h) (Y n) (Y (n + 1)))
    {δ T : ℝ} (hδ : ‖Y 0 - A t₀‖ ≤ δ) :
    ∀ n ≤ N, (n : ℝ) * h ≤ T →
      ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (L * T) *
        (δ + T * (3 * τ.nodeCount * (2 * ε + (9 * L * B + Lt) * h)) +
          3 * τ.nodeCount * (n * ϑ))
```

The parallel BUG integrator for tree tensor networks. `τ` is a dimension tree (`DimTree`) that
is valid (`hv`), with `τ.nodeCount` nodes and height `τ.treeHeight`; a step is
`DimTree.BasisFrame.IsParBUGStep` for a basis frame `f n` of the tree. The field is Lipschitz
with constant `L`, bounded by `B`, continuous in time and Lipschitz in time with constant `Lt`
(`hF`, `hB`, `hcont`, `hFt`); the step size satisfies `2 * L * h * τ.treeHeight ≤ 1` (`hLh`). The
steps are given (`hstep`); `ε` is the bound on the normal component and `ϑ` the truncation
tolerance at every node (docstring of the theorem). Conclusion: for `n * h ≤ T`

`‖Y n - A (t₀ + n * h)‖ ≤ e^{L T} (δ + 3 s T (2 ε + (9 L B + Lt) h) + 3 s n ϑ)`, `s = τ.nodeCount`.

The constants depend on `L`, `Lt`, `B`, `T` and the number of nodes (leaves included); no
singular value of a matricization of a connecting tensor appears in the statement.

Source: Ceruti, Kusch, Lubich and Sulz, arXiv 2412.00858, Theorem 4.5, as cited in the
docstring. The theorem is derived from the projector-level theorem `parTTN_global_error_le`
([`LeanDLRA/Tensor/TTN/Abstract/ParallelBUG.lean`](../LeanDLRA/Tensor/TTN/Abstract/ParallelBUG.lean)),
whose docstring cites the same theorem as [CerutiEtAl2024, Thm. 4.5].

**The factor `√(s - 1)` in place of `s`.** The robust bounds above multiply the doubly normal bound
`ε` by the number `s` of nodes. The file [`Tensor/TTN/BUGSqrtNodes.lean`](../LeanDLRA/Tensor/TTN/BUGSqrtNodes.lean) replaces this
factor by `√(s - 1)` for the fixed-rank BUG integrator, on the projector level for frames that
satisfy the commutation predicate `TTNFrame.IsCoRangeCommuting`
([`Tensor/TTN/Defs.lean`](../LeanDLRA/Tensor/TTN/Defs.lean)):

`TTNFrame.IsCoRangeCommuting` in [`LeanDLRA/Tensor/TTN/Defs.lean`, lines 51–54](../LeanDLRA/Tensor/TTN/Defs.lean#L51-L54):

```lean
def TTNFrame.IsCoRangeCommuting : TTNFrame E → Prop
  | .leaf => True
  | .node _ _ Q₀ 𝓛 cs =>
      ∀ i, (∀ M ∈ 𝓛 i, ∀ x, Q₀ i (M x) = M (Q₀ i x)) ∧ (cs i).IsCoRangeCommuting
```

At every inner node the admissible mode operators of every child commute with the co-range
projector of that child. Two orthogonalities are used. At one inner node the capture defects of
the commuting mode projectors of the updated bases add in squares
(`norm_sub_modeProd_apply_le_sqrt`). Along a branch, the defect `(1 - P₁) A(t₁)` of a child splits
with the co-range projector `Q₀` of that child into the part `(1 - Q₀)`, the doubly normal part of
the field (of size `h ε`), and the part `Q₀`, the error of the subtree (of size `η`); if `P₁`
commutes with `Q₀` the parts are orthogonal:

`kstep_capture_inexact_sqrt` in [`LeanDLRA/Tensor/TTN/BUGSqrtNodes.lean`, lines 55–62](../LeanDLRA/Tensor/TTN/BUGSqrtNodes.lean#L55-L62):

```lean
theorem kstep_capture_inexact_sqrt (hF : IsLipschitzField F L) (hL : 0 ≤ L)
    (hB : IsBoundedField F B) (hP₁ : IsOrthProj P₁) (hQ₀ : IsOrthProj Q₀)
    (hPQ : ∀ x, Q₀ (P₁ x) = P₁ (Q₀ x)) (ht₁ : t₁ = t₀ + h) (hh : 0 ≤ h)
    (hA : ODESolution F A t₀ t₁) (hA₀ : Q₀ (A t₀) = A t₀)
    (hK : ODESolution (fun t x => Q₀ (F t x)) YK t₀ t₁) (hK₀ : YK t₀ = A t₀) {K₁ : E} {ηK : ℝ}
    (hKerr : ‖K₁ - YK t₁‖ ≤ ηK) (hKcap : P₁ K₁ = K₁)
    (hε : ∀ t ∈ Icc t₀ t₁, ‖(1 - P₁) ((1 - Q₀) (F t K₁))‖ ≤ ε) :
    ‖(1 - P₁) (A t₁)‖ ≤ √((h * ε) ^ 2 + ηK ^ 2) + h * (4 * L * B * h + L * ηK)
```

The local error of one step and the global error are:

`ttn_local_error_le_sqrt` in [`LeanDLRA/Tensor/TTN/BUGSqrtNodes.lean`, lines 265–272](../LeanDLRA/Tensor/TTN/BUGSqrtNodes.lean#L265-L272):

```lean
theorem ttn_local_error_le_sqrt [CompleteSpace E] (ht₁ : t₁ = t₀ + h) (hh : 0 ≤ h)
    (hL : 0 ≤ L) (hε : 0 ≤ ε) {fr : TTNFrame E} (hfr : fr.IsCoRangeCommuting)
    (hG : IsLipschitzField G L) (hB : IsBoundedField G B)
    (hcont : ∀ x, Continuous fun t => G t x) {Y₀ Y₁ : E}
    (hs : IsTTNBUGStep fr G ε t₀ t₁ Y₀ Y₁) (hA : ODESolution G A t₀ t₁) (hA₀ : A t₀ = Y₀) :
    ‖Y₁ - A t₁‖ ≤ (Real.exp (L * h) * (1 + L * h)) ^ fr.height *
      (√((fr.size : ℝ) - 1) * (h * ε) + fr.size * ((Real.exp (L * h) - 1) * (B * h)) +
        ((fr.size : ℝ) - 1) * (h * (4 * L * B * h)))
```

`ttn_global_error_le_sqrt` in [`LeanDLRA/Tensor/TTN/BUGSqrtNodes.lean`, lines 420–430](../LeanDLRA/Tensor/TTN/BUGSqrtNodes.lean#L420-L430):

```lean
theorem ttn_global_error_le_sqrt [CompleteSpace E] (hF : IsLipschitzField F L) (hL : 0 ≤ L)
    (hB : IsBoundedField F B) (hcont : ∀ x, Continuous fun t => F t x) (hε : 0 ≤ ε)
    {t₀ h : ℝ} (hh : 0 ≤ h) {N : ℕ} {A : ℝ → E} (hA : ODESolution F A t₀ (t₀ + N * h))
    {fr : ℕ → TTNFrame E} {Y : ℕ → E} {s ℓ : ℕ} (hfr : ∀ n < N, (fr n).IsCoRangeCommuting)
    (hsize : ∀ n < N, (fr n).size ≤ s) (hheight : ∀ n < N, (fr n).height ≤ ℓ)
    (hLh : 2 * L * h * ℓ ≤ 1)
    (hstep : ∀ n < N, IsTTNBUGStep (fr n) F ε (t₀ + n * h) (t₀ + (n + 1) * h) (Y n) (Y (n + 1)))
    {δ T : ℝ} (hδ : ‖Y 0 - A t₀‖ ≤ δ) :
    ∀ n ≤ N, (n : ℝ) * h ≤ T →
      ‖Y n - A (t₀ + n * h)‖ ≤
        Real.exp (L * T) * (δ + T * (3 * (√((s : ℝ) - 1) * ε + 6 * s * L * B * h)))
```

`fr.size` is the number of nodes, `fr.height` the height, `κ = e^{L h}(1 + L h)` is the factor
per level, and `ttn_local_error_le_sqrt_size` gives `3 h (√(s - 1) ε + 6 s L B h)` for one step
if `2 L h · height ≤ 1`. The `h`-term keeps the factor `s`. On tensors the commutation holds for
every basis frame (`DimTree.BasisFrame.isCoRangeCommuting_toTTNFrame`): the projector of a child
acts on the modes of its subtree and its co-range projector on the other modes. So for a valid
dimension tree `τ` with `τ.nodeCount` nodes:

`DimTree.BasisFrame.bug_global_error_sqrt` in [`LeanDLRA/Tensor/TTN/BUGSqrtNodes.lean`, lines 592–602](../LeanDLRA/Tensor/TTN/BUGSqrtNodes.lean#L592-L602):

```lean
theorem bug_global_error_sqrt {τ : DimTree κ} (hv : τ.IsValid) {F : ℝ → Tensor ι → Tensor ι}
    {L B ε : ℝ} (hF : IsLipschitzField F L) (hL : 0 ≤ L) (hB : IsBoundedField F B)
    (hcont : ∀ x, Continuous fun t => F t x) (hε : 0 ≤ ε)
    {t₀ h : ℝ} (hh : 0 ≤ h) (hLh : 2 * L * h * τ.treeHeight ≤ 1) {N : ℕ}
    {A : ℝ → Tensor ι} (hA : ODESolution F A t₀ (t₀ + N * h)) {f : ℕ → BasisFrame ι τ}
    {Y : ℕ → Tensor ι}
    (hstep : ∀ n < N, (f n).IsBUGStep F ε (t₀ + n * h) (t₀ + (n + 1) * h) (Y n) (Y (n + 1)))
    {δ T : ℝ} (hδ : ‖Y 0 - A t₀‖ ≤ δ) :
    ∀ n ≤ N, (n : ℝ) * h ≤ T →
      ‖Y n - A (t₀ + n * h)‖ ≤ Real.exp (L * T) *
        (δ + T * (3 * (√((τ.nodeCount : ℝ) - 1) * ε + 6 * τ.nodeCount * L * B * h)))
```

The factor of `ε` cannot be lowered in the local error. For a star with `m` leaves
(`SqrtNodesExample.starFrame_size`: `m + 1` nodes), orthonormal directions `n i` orthogonal to
`Y₀` and the constant field `ε ∑ᵢ nᵢ`, the step of the fixed-rank BUG integrator on the star
frame stays at `Y₀` (`SqrtNodesExample.isTTNBUGStep_starFrame`), while the exact solution has
moved by

`SqrtNodesExample.norm_sub_starFrame_exact` in [`LeanDLRA/Tensor/TTN/BUGSqrtNodes.lean`, lines 545–546](../LeanDLRA/Tensor/TTN/BUGSqrtNodes.lean#L545-L546):

```lean
theorem norm_sub_starFrame_exact (hn : Orthonormal ℝ n) (Y₀ : E) {ε h : ℝ} (hε : 0 ≤ ε)
    (hh : 0 ≤ h) : ‖Y₀ - (Y₀ + h • ε • ∑ i, n i)‖ = √(m : ℝ) * (h * ε)
```

that is, `√(s - 1) h ε` with `s = m + 1`. What is not shown: the square root is for the
`ε`-term of the fixed-rank integrator; the rank-adaptive and the parallel integrators keep the
factor `s`, and the bound for `ε` summed over the nodes with the node-resolved values
`h √(∑ ε_v²)` is not in the core. The sharpness is shown for the abstract frame, not for tensors.

Literature. The published bounds for tree tensor networks state that their constants depend on
the tree and on the bounds of the field (Ceruti, Lubich and Walach, [CerutiLubichWalach2021],
Theorem 6.1; [CerutiLubichSulz2023], Theorem 5.1); the dependence on the tree is not made
explicit there. A square root of the number of matricizations is the quasi-optimality constant of
hierarchical singular value truncation (Bachmayr and Dahmen, [BachmayrDahmen2013], Remark 5,
(45): `κ_P = √m` for the Tucker format and `√(2m - 3)` for the hierarchical format;
Kieri and Vandereycken [KieriVandereycken2019] for the tensor train singular value decomposition,
`C_R = √(d - 1)`). The factor of `ε` in the local error of the BUG step is `√(s - 1)`, of the same
order as this constant; the files do not claim an independence of the tree.

## 9. Kinetic equations: vocabulary

For kinetic equations the core contains definitions, identities between them and the rank of
the low-rank ansatz, and no error theorem. The definitions are in
[`LeanDLRA/Kinetic/Defs.lean`](../LeanDLRA/Kinetic/Defs.lean), namespace `Kinetic`. A kinetic
density `f(x, v)` on a grid in phase space is a matrix with the space nodes as rows and the
velocity nodes as columns; on a continuous phase space it is a function of two variables.

`Kinetic.Quadrature` in [`LeanDLRA/Kinetic/Defs.lean`, lines 55–61](../LeanDLRA/Kinetic/Defs.lean#L55-L61):

```lean
structure Quadrature (V : Type*) [Fintype V] where
  /-- the nodes -/
  μ : V → ℝ
  /-- the weights -/
  w : V → ℝ
  w_pos : ∀ v, 0 < w v
  sum_w : ∑ v, w v = 1
```

`Kinetic.quadMoment` in [`LeanDLRA/Kinetic/Defs.lean`, line 121](../LeanDLRA/Kinetic/Defs.lean#L121):

```lean
def quadMoment (w ζ : V → ℝ) (f : Matrix X V ℝ) : X → ℝ := fun x => ∑ v, w v * ζ v * f x v
```

`Kinetic.density` in [`LeanDLRA/Kinetic/Defs.lean`, line 125](../LeanDLRA/Kinetic/Defs.lean#L125):

```lean
def density (w : V → ℝ) (f : Matrix X V ℝ) : X → ℝ := quadMoment w 1 f
```

`Kinetic.streaming` in [`LeanDLRA/Kinetic/Defs.lean`, lines 199–201](../LeanDLRA/Kinetic/Defs.lean#L199-L201):

```lean
noncomputable def streaming (D : κ → Matrix X X ℝ) (M : κ → Matrix V V ℝ) :
    Matrix X V ℝ →L[ℝ] Matrix X V ℝ :=
  ∑ k, Frobenius.sandwichCLM (D k) (M k)
```

`Kinetic.lowRankAnsatz` in [`LeanDLRA/Kinetic/Defs.lean`, lines 225–227](../LeanDLRA/Kinetic/Defs.lean#L225-L227):

```lean
def lowRankAnsatz (w : 𝒱 → ℝ) (X : ι → 𝒳 → ℝ) (S : Matrix ι κ ℝ) (V : κ → 𝒱 → ℝ) :
    𝒳 → 𝒱 → ℝ :=
  fun x v => w v * ∑ i, ∑ j, X i x * S i j * V j v
```

`Kinetic.maxwellian` in [`LeanDLRA/Kinetic/Defs.lean`, lines 396–397](../LeanDLRA/Kinetic/Defs.lean#L396-L397):

```lean
noncomputable def maxwellian (R ρ T : ℝ) (u v : EuclideanSpace ℝ ι) : ℝ :=
  ρ / (2 * Real.pi * R * T) ^ ((Fintype.card ι : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * R * T))
```

A quadrature has nodes and positive weights that sum to one. `Kinetic.quadMoment w ζ f` is the
moment of `f` with the velocity weights `w` and the velocity function `ζ`, and `Kinetic.density`
is the moment with `ζ = 1`; it equals the matrix–vector product of `f` and `w`
(`Kinetic.density_eq_mulVec`). `Kinetic.streaming D M` is the operator `f ↦ ∑ k, D k * f * M k`
with matrices `D k` that act on the space index from the left and matrices `M k` that act on the
velocity index from the right (`Kinetic.streaming_apply`); in the docstring `D k` is a spatial
difference matrix and `M k` typically the diagonal matrix of the `k`-th velocity component.
`Kinetic.lowRankAnsatz w X S V` is the function `w(v) ∑ X_i(x) S_ij V_j(v)`; with weight one,
and with the basis functions stored as the rows of matrices `X` and `V`, it is the matrix
product `Xᵀ * S * V` entry by entry (`Kinetic.lowRankAnsatz_one_eq_mul`).
`Kinetic.maxwellian R ρ T u` is the Maxwellian with gas constant `R`, density `ρ`, temperature
`T` and mean velocity `u`; it is positive for positive `R`, `ρ` and `T`
(`Kinetic.maxwellian_pos`). The file also defines `Kinetic.PhaseGrid` (positive weights for the
space nodes and the velocity nodes), the continuous moment `Kinetic.velocityMoment`,
orthonormality of a velocity basis with respect to a measure (`Kinetic.IsOrthonormalWrt`; it
holds if and only if every basis function is in the `L²` space of the measure and the classes of
the basis functions are orthonormal there, `Kinetic.isOrthonormalWrt_iff_orthonormal_toLp`), and
the periodic difference matrices `Kinetic.fwdDiff`, `Kinetic.bwdDiff`, `Kinetic.centralDiff`,
`Kinetic.secondDiff` with the identities `Kinetic.centralDiff_eq` and `Kinetic.secondDiff_eq`.

`Kinetic.fwdDiff_mul_apply` in [`LeanDLRA/Kinetic/Stencils.lean`, lines 112–113](../LeanDLRA/Kinetic/Stencils.lean#L112-L113):

```lean
theorem fwdDiff_mul_apply (u : Matrix (ZMod N) κ ℝ) (i : ZMod N) (k : κ) :
    (fwdDiff N h * u) i k = (u (i + 1) k - u i k) / h
```

`Kinetic.fwdDiff_transpose` in [`LeanDLRA/Kinetic/Stencils.lean`, line 64](../LeanDLRA/Kinetic/Stencils.lean#L64):

```lean
theorem fwdDiff_transpose : (fwdDiff N h)ᵀ = -bwdDiff N h
```

[`LeanDLRA/Kinetic/Stencils.lean`](../LeanDLRA/Kinetic/Stencils.lean) gives the products of the
four difference matrices with a matrix `u` whose rows are indexed by the cells `ZMod N` of the
periodic grid, entry by entry: the forward difference quoted above, and
`Kinetic.bwdDiff_mul_apply`, `Kinetic.centralDiff_mul_apply` and `Kinetic.secondDiff_mul_apply`
for the three others. It also gives the transposes: the transpose of the forward difference is
minus the backward difference and conversely (`Kinetic.bwdDiff_transpose`), the central
difference is skew-symmetric (`Kinetic.centralDiff_transpose`) and the second difference is
symmetric (`Kinetic.secondDiff_transpose`). The module docstring calls these identities the
matrix form of summation by parts on a periodic grid. For cells numbered by `Fin N` the file
gives the entries of the four matrices read through the ring isomorphism `ZMod.finEquiv N`
(`Kinetic.fwdDiff_submatrix_finEquiv` and the three analogues) and their stencils
(`Kinetic.fwdDiff_submatrix_finEquiv_mulVec` and the three analogues). No paper is cited.

`Kinetic.hasSepRankLE_iff_exists_lowRankAnsatz` in [`LeanDLRA/Kinetic/LowRank.lean`, lines 55–57](../LeanDLRA/Kinetic/LowRank.lean#L55-L57):

```lean
theorem hasSepRankLE_iff_exists_lowRankAnsatz (f : 𝒳 → 𝒱 → ℝ) (r : ℕ) :
    HasSepRankLE ℝ f r ↔
      ∃ (X : Fin r → 𝒳 → ℝ) (V : Fin r → 𝒱 → ℝ), f = lowRankAnsatz 1 X 1 V
```

`Kinetic.rank_lowRankAnsatz_le` in [`LeanDLRA/Kinetic/LowRank.lean`, lines 63–65](../LeanDLRA/Kinetic/LowRank.lean#L63-L65):

```lean
theorem rank_lowRankAnsatz_le [Finite 𝒳] [Fintype 𝒱] (w : 𝒱 → ℝ) (X : ι → 𝒳 → ℝ)
    (S : Matrix ι κ ℝ) (V : κ → 𝒱 → ℝ) :
    (Matrix.of (lowRankAnsatz w X S V)).rank ≤ min (Fintype.card ι) (Fintype.card κ)
```

[`LeanDLRA/Kinetic/LowRank.lean`](../LeanDLRA/Kinetic/LowRank.lean) relates the ansatz to the
separation rank of section 2.5. A real function of two variables has separation rank at most `r`
if and only if it is a low-rank ansatz with `r` basis functions in each variable, the weight one
and the identity matrix as core. On finite index types the matrix of an ansatz has rank at most
the smaller of the two numbers of basis functions; the weight `w` and the core `S` are
arbitrary.

Results of single papers on kinetic equations (asymptotic-preserving schemes, conservation,
stability of discretizations) are in the catalogue, in the folder `LeanDLRA/Literature/Kinetic`,
and are not part of the core.

## 10. Training, filtering, control

For these three applications the core has the results below. Each of them is stated on a general
state space with orthogonal projectors or for matrices, and none of them is an instance of the
run theorem of section 4.3.

### 10.1 Training

`projGradStep` in [`LeanDLRA/Training/Defs.lean`, line 45](../LeanDLRA/Training/Defs.lean#L45):

```lean
def projGradStep (P : E →L[ℝ] E) (g : E → E) (h : ℝ) (x : E) : E := x - h • P (g x)
```

`loss_projGradStep_le` in [`LeanDLRA/Training/Descent.lean`, lines 277–279](../LeanDLRA/Training/Descent.lean#L277-L279):

```lean
theorem loss_projGradStep_le (hℒ : ∀ x, HasFDerivAt ℒ (innerSL ℝ (g x)) x)
    (hg : ∀ x y, ‖g x - g y‖ ≤ β * ‖x - y‖) (hP : IsOrthProj P) (h : ℝ) (x : E) :
    ℒ (projGradStep P g h x) ≤ ℒ x - h * (1 - β * h / 2) * ‖P (g x)‖ ^ 2
```

The projected gradient step is `x - h P (g x)`. Let the loss `ℒ` have the gradient `g` (`hℒ`)
and let `g` be Lipschitz with constant `β` (`hg`). For every orthogonal projector `P` and every
`h` the loss after the step is at most `ℒ x - h (1 - β h / 2) ‖P (g x)‖²`. The only constant is
`β`.

Source: Kusch, Schotthöfer and Walter, arXiv 2502.03006, Theorem 5.8, and arXiv 2410.18720,
eqs. (22)–(25), as cited in the docstring.

`exists_projGrad_sq_le` in [`LeanDLRA/Training/Descent.lean`, lines 403–410](../LeanDLRA/Training/Descent.lean#L403-L410):

```lean
theorem exists_projGrad_sq_le (hℒ : ∀ x, HasFDerivAt ℒ (innerSL ℝ (g x)) x)
    (hg : ∀ x y, ‖g x - g y‖ ≤ β * ‖x - y‖) {P : ℕ → E →L[ℝ] E} (hP : ∀ k, IsOrthProj (P k))
    {x : ℕ → E} {h ϑ G ℒinf : ℝ}
    (htr : ∀ k, ‖x (k + 1) - projGradStep (P k) g h (x k)‖ ≤ ϑ)
    (hG : ∀ k, ∀ w ∈ segment ℝ (projGradStep (P k) g h (x k)) (x (k + 1)), ‖g w‖ ≤ G)
    (hinf : ∀ k, ℒinf ≤ ℒ (x k)) (hh : 0 < h * (1 - β * h / 2)) {n : ℕ} (hn : 0 < n) :
    ∃ k < n, ‖P k (g (x k))‖ ^ 2 ≤
      (ℒ (x 0) - ℒinf) / (n * (h * (1 - β * h / 2))) + G * ϑ / (h * (1 - β * h / 2))
```

Existence of a value where the projected gradient is small. The hypotheses on `ℒ` and `g` are
those of the first theorem, and every `P k` is an orthogonal projector (`hP`). Let the values
`x k` be projected gradient steps followed by a change of norm at most `ϑ` (`htr`), let
`‖g‖ ≤ G` on the segment between the step and the changed value (`hG`), let `ℒinf` be a lower
bound of the loss along the sequence (`hinf`), let `h (1 - β h / 2) > 0` (`hh`) and `n > 0`
(`hn`). Then among the first `n` values there is one with

`‖P k (g (x k))‖² ≤ (ℒ (x 0) - ℒinf) / (n h (1 - β h / 2)) + G ϑ / (h (1 - β h / 2))`.

Source: Schotthöfer and Laiu, arXiv 2406.17887, Theorem 3 (for one client and one local step),
as cited in the docstring.

`loss_fedRound_le_one` in [`LeanDLRA/Training/FederatedDescent.lean`, lines 220–226](../LeanDLRA/Training/FederatedDescent.lean#L220-L226):

```lean
theorem loss_fedRound_le_one [Fintype ι] [Nonempty ι]
    (hℒ : ∀ x, HasFDerivAt ℒ (innerSL ℝ (g x)) x)
    (hg : ∀ x y, ‖g x - g y‖ ≤ β * ‖x - y‖) (hgc : ∀ c x y, ‖gc c x - gc c y‖ ≤ β * ‖x - y‖)
    (hP : IsOrthProj P) (hβ : 0 ≤ β) (hlr : 0 ≤ lr) {sstar : ℕ} (hs : lr * β * sstar ≤ 1)
    (x : E) :
    ℒ (fedRound P gc g lr sstar x) ≤
      ℒ x - sstar * lr * (1 - sstar * lr * β) * ‖P (g x)‖ ^ 2
```

Loss descent of one round of a federated scheme. `fedRound P gc g lr sstar x`
([`LeanDLRA/Training/Defs.lean`](../LeanDLRA/Training/Defs.lean)) is the average over the
clients `c` of the results of `sstar` local steps from `x` with step size `lr`; a local step
uses the client gradient `gc c`, corrected by the difference of the global gradient `g` and the
client gradient at `x`, and the orthogonal projector `P`. Let `ℒ` have the gradient `g` (`hℒ`),
let `g` and every `gc c` be Lipschitz with constant `β` (`hg`, `hgc`), and let
`lr * β * sstar ≤ 1` (`hs`). Then the loss after the round is at most
`ℒ x - A (1 - A β) ‖P (g x)‖²` with `A = sstar * lr`. In the same file,
`fedRound_constant_one_sharp` shows on the loss `‖x‖² / 2` with one client that the factor one
in front of `A β` cannot be replaced by a smaller number in a bound of this form.

Source: the setting is that of Schotthöfer and Laiu, arXiv 2406.17887, Theorem 8, before
truncation, as cited in the docstring. The module docstring compares the bound with
`loss_fedRound_le`, which has the factor 12 in the place of the factor one. In the same file,
`loss_fedRound_le_two_ninths` gives a descent by `2 A a² / 9` on the whole range
`lr * β * sstar ≤ 1`, and `exists_fedRound_no_descent` gives a loss, a global gradient and one
client for which the loss does not decrease when `3 ≤ (1 + lr)^sstar` (with `β = 1`); in that
example the global gradient is not the average of the client gradients.

`FederatedThreshold.loss_fedRound_le_of_pow_le_three` in [`LeanDLRA/Research/FederatedDescentThreshold.lean`, lines 181–186](../LeanDLRA/Research/FederatedDescentThreshold.lean#L181-L186):

```lean
theorem loss_fedRound_le_of_pow_le_three [Fintype ι] [Nonempty ι]
    (hℒ : ∀ x, HasFDerivAt ℒ (innerSL ℝ (g x)) x)
    (hg : ∀ x y, ‖g x - g y‖ ≤ β * ‖x - y‖) (hgc : ∀ c x y, ‖gc c x - gc c y‖ ≤ β * ‖x - y‖)
    (hP : IsOrthProj P) (hβ : 0 ≤ β) (hlr : 0 ≤ lr) {sstar : ℕ}
    (h3 : (1 + lr * β) ^ sstar ≤ 3) (x : E) :
    ℒ (fedRound P gc g lr sstar x) ≤ ℒ x
```

`FederatedThreshold.exists_fedRound_ascent` in [`LeanDLRA/Research/FederatedDescentThreshold.lean`, lines 268–273](../LeanDLRA/Research/FederatedDescentThreshold.lean#L268-L273):

```lean
theorem exists_fedRound_ascent {v : E} (hv : v ≠ 0) :
    ∃ (ℒ : E → ℝ) (g : E → E) (gc : Unit → E → E),
      (∀ x, HasFDerivAt ℒ (innerSL ℝ (g x)) x) ∧ (∀ x y, ‖g x - g y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ c x y, ‖gc c x - gc c y‖ ≤ 1 * ‖x - y‖) ∧
      ∀ (lr : ℝ) (sstar : ℕ), 3 < (1 + lr * 1) ^ sstar →
        ℒ 0 < ℒ (fedRound (1 : E →L[ℝ] E) gc g lr sstar 0)
```

`FederatedThreshold.loss_fedRound_le_of_convex` in [`LeanDLRA/Research/FederatedDescentThreshold.lean`, lines 396–405](../LeanDLRA/Research/FederatedDescentThreshold.lean#L396-L405):

```lean
theorem loss_fedRound_le_of_convex [Fintype ι] [Nonempty ι]
    (hℒ : ∀ x, HasFDerivAt ℒ (innerSL ℝ (g x)) x)
    (hg : ∀ x y, ‖g x - g y‖ ≤ β * ‖x - y‖)
    (hℒc : ∀ c x, HasFDerivAt (ℒc c) (innerSL ℝ (gc c x)) x)
    (hgc : ∀ c x y, ‖gc c x - gc c y‖ ≤ β * ‖x - y‖)
    (hconv : ∀ c x y, ℒc c x + ⟪gc c x, y - x⟫ ≤ ℒc c y)
    (hP : IsOrthProj P) (hβ : 0 ≤ β) (hlr : 0 ≤ lr) {sstar : ℕ} (hs0 : 0 < sstar)
    (hs : lr * β * (sstar + 1) ≤ 2) (x : E) :
    ℒ (fedRound P gc g lr sstar x) ≤
      ℒ x - lr / 2 * (2 - lr * β * (sstar + 1)) * ‖P (g x)‖ ^ 2
```

`FederatedThreshold.loss_le_loss_fedRound_linear` in [`LeanDLRA/Research/FederatedDescentThreshold.lean`, lines 570–578](../LeanDLRA/Research/FederatedDescentThreshold.lean#L570-L578):

```lean
theorem loss_le_loss_fedRound_linear [Fintype ι] (h : ι → ℝ) (hbar : ℝ) (v : E) (lr : ℝ)
    (sstar : ℕ)
    (hm0 : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ c, lr * ∑ i ∈ range sstar, (1 - lr * h c) ^ i)
    (hm : 2 ≤ hbar *
      ((Fintype.card ι : ℝ)⁻¹ * ∑ c, lr * ∑ i ∈ range sstar, (1 - lr * h c) ^ i)) :
    ⟪v, (0 : E)⟫ + hbar * (‖(0 : E)‖ ^ 2 / 2) ≤
      ⟪v, fedRound (1 : E →L[ℝ] E) (fun c z => h c • z + v) (fun y => v + hbar • y) lr sstar
        0⟫ + hbar * (‖fedRound (1 : E →L[ℝ] E) (fun c z => h c • z + v)
          (fun y => v + hbar • y) lr sstar 0‖ ^ 2 / 2)
```

The descent threshold of one round
([`LeanDLRA/Research/FederatedDescentThreshold.lean`]
(../LeanDLRA/Research/FederatedDescentThreshold.lean)).
The hypotheses of the first two statements are those of `loss_fedRound_le_one`: the global
gradient and the client gradients are independent data with the Lipschitz constant `β`, and the
step size is not restricted. First theorem: the loss does not increase when `(1 + lr * β)^sstar ≤ 3`
(`FederatedThreshold.loss_fedRound_lt_of_pow_lt_three` gives a decrease for `< 3` and a non-zero
projected gradient). Second theorem: for every `v ≠ 0` there are a loss, a global gradient and one
client gradient with Lipschitz constant 1 for which every round with `3 < (1 + lr)^sstar`
increases the loss; the bound of `FederatedThreshold.loss_fedRound_le_of_one_le` is attained for
this client (`FederatedThreshold.loss_fedRound_neg_eq`). So `(1 + lr * β)^sstar ≤ 3` is the exact
condition under which a round cannot increase the loss in this generality, and the example has
a client with a concave loss and a global loss that is convex. For convex clients (the gradient
inequality of each client loss) the third theorem gives a descent for `(sstar + 1) * lr * β ≤ 2`;
the amount of descent is proportional to `lr`, not to `sstar * lr`, and the range
`2 - lr * β ≤ sstar * lr * β < 2` is not decided (module docstring). The fourth theorem concerns
the setting of the paper, where the global gradient is the average of the client gradients:
for clients with the gradients `z ↦ h_c z + v` the round is a step of a length `m` and the loss
does not decrease when `(mean h) * m ≥ 2`; two `example`s show Hessians `-1, 1, 1, 1` at
`sstar * lr * β = 3` and a convex pair at 15/2. The statements are about one round before
truncation and with exact client gradients.

Source: the module docstring names Schotthöfer and Laiu, arXiv 2406.17887, Theorem 2 and
Theorem 8, as the setting.

**Thresholds for convex clients, and for two and three local steps.**

`loss_fedRound_lt_of_convex_of_lr_mul_le_one` in [`LeanDLRA/Research/FederatedConvexThreshold.lean`, lines 255–263](../LeanDLRA/Research/FederatedConvexThreshold.lean#L255-L263):

```lean
theorem loss_fedRound_lt_of_convex_of_lr_mul_le_one [Fintype ι] [Nonempty ι]
    (hℒ : ∀ x, HasFDerivAt ℒ (innerSL ℝ (g x)) x)
    (hg : ∀ x y, ‖g x - g y‖ ≤ β * ‖x - y‖)
    (hℒc : ∀ c x, HasFDerivAt (ℒc c) (innerSL ℝ (gc c x)) x)
    (hgc : ∀ c x y, ‖gc c x - gc c y‖ ≤ β * ‖x - y‖)
    (hconv : ∀ c x y, ℒc c x + ⟪gc c x, y - x⟫ ≤ ℒc c y)
    (hP : IsOrthProj P) (hβ : 0 ≤ β) (hlr : 0 < lr) (hlrβ : lr * β ≤ 1) {sstar : ℕ}
    (hs0 : 0 < sstar) (hs : lr * β * sstar < 2) {x : E} (hx : P (g x) ≠ 0) :
    ℒ (fedRound P gc g lr sstar x) < ℒ x
```

`loss_fedRound_two_lt` in [`LeanDLRA/Research/FederatedTwoSteps.lean`, lines 93–98](../LeanDLRA/Research/FederatedTwoSteps.lean#L93-L98):

```lean
theorem loss_fedRound_two_lt [Fintype ι] [Nonempty ι]
    (hℒ : ∀ x, HasFDerivAt ℒ (innerSL ℝ (g x)) x)
    (hg : ∀ x y, ‖g x - g y‖ ≤ β * ‖x - y‖) (hP : IsOrthProj P)
    (hmean : ∀ y, g y = (Fintype.card ι : ℝ)⁻¹ • ∑ c, gc c y) (hlr : 0 < lr)
    (hlrβ : lr * β < 2) {x : E} (hx : P (g x) ≠ 0) :
    ℒ (fedRound P gc g lr 2 x) < ℒ x
```

`loss_fedRound_three_lt_of_convex` in [`LeanDLRA/Research/FederatedThreeSteps.lean`, lines 610–618](../LeanDLRA/Research/FederatedThreeSteps.lean#L610-L618):

```lean
theorem loss_fedRound_three_lt_of_convex [Fintype ι] [Nonempty ι]
    (hℒc : ∀ c x, HasFDerivAt (ℒc c) (innerSL ℝ (gc c x)) x)
    (hgc : ∀ c x y, ‖gc c x - gc c y‖ ≤ β * ‖x - y‖)
    (hconv : ∀ c x y, ℒc c x + ⟪gc c x, y - x⟫ ≤ ℒc c y)
    (hP : IsOrthProj P) (hβ : 0 < β)
    (hℒmean : ∀ y, ℒ y = (Fintype.card ι : ℝ)⁻¹ * ∑ c, ℒc c y)
    (hmean : ∀ y, g y = (Fintype.card ι : ℝ)⁻¹ • ∑ c, gc c y) (hlr : 0 < lr)
    (hu : lr * β < 15 / 8) {x : E} (hx : P (g x) ≠ 0) :
    ℒ (fedRound P gc g lr 3 x) < ℒ x
```

`loss_le_loss_fedRound_three_quadratic` in [`LeanDLRA/Research/FederatedThreeSteps.lean`, lines 646–653](../LeanDLRA/Research/FederatedThreeSteps.lean#L646-L653):

```lean
theorem loss_le_loss_fedRound_three_quadratic (v : E) :
    ⟪v, (0 : E)⟫ + 16 / 45 * ‖(0 : E)‖ ^ 2 ≤
      ⟪v, fedRound (1 : E →L[ℝ] E)
          (Sum.elim (fun _ : Fin 32 => fun z => v + z) (fun _ : Fin 13 => fun _ => v))
          (fun y => v + (32 / 45 : ℝ) • y) (15 / 8) 3 0⟫
        + 16 / 45 * ‖fedRound (1 : E →L[ℝ] E)
          (Sum.elim (fun _ : Fin 32 => fun z => v + z) (fun _ : Fin 13 => fun _ => v))
          (fun y => v + (32 / 45 : ℝ) • y) (15 / 8) 3 0‖ ^ 2
```

Three files fill in the case of convex clients of the previous paragraph. In all of them
`fedRound P gc g lr sstar x` is the round of the older statement, `β` is the Lipschitz constant
of the client gradients, and the round is considered before truncation and with exact gradients.

*Convex clients, `lr β ≤ 1`* ([`LeanDLRA/Research/FederatedConvexThreshold.lean`]
(../LeanDLRA/Research/FederatedConvexThreshold.lean)). The global gradient `g` is a given gradient
of the loss and need not be the average of the client gradients; every client loss satisfies the
gradient inequality `hconv`. If `lr β ≤ 1` and `sstar lr β < 2`, the round decreases the loss
whenever `P (g x) ≠ 0` (first theorem). The file also gives the amount,
`ℒ (fedRound …) ≤ ℒ x - lr (1 - sstar lr β / 2) ‖P (g x)‖²`
(`loss_fedRound_le_of_convex_of_lr_mul_le_one`). The third theorem of the previous paragraph had
the condition `(sstar + 1) lr β ≤ 2`; for `sstar ≥ 2` the condition `sstar lr β < 2` implies
`lr β ≤ 1`, so the gap between the two conditions is closed there. For `sstar = 1` with the
global gradient used by all clients the round is one projected gradient step, and the range
`1 < lr β < 2` is the descent lemma; it is not covered by this file. A constant-gradient client
shows that there is no descent in general for `sstar lr β ≥ 2` without the averaging hypothesis
(`loss_le_loss_fedRound_zero`, as cited in the module docstring).

*Two local steps, averaged gradients* ([`LeanDLRA/Research/FederatedTwoSteps.lean`]
(../LeanDLRA/Research/FederatedTwoSteps.lean)). In the setting of the paper the global gradient is
the average of the client gradients (`hmean`). For `sstar = 2` the correction terms average to
zero, so the round is exactly two projected gradient steps for the global loss
(`fedRound_two_eq_projGradStep`). Hence (second theorem) the loss decreases when `0 < lr` and
`lr β < 2`, that is `sstar lr β < 4`, for every loss with a `β`-Lipschitz gradient; the client
losses need not be convex and their gradients need not be Lipschitz. For `lr β ≥ 2` there is no
descent in general: `loss_le_loss_fedRound_two_quadratic` gives identical clients with the loss
`⟪v, y⟫ + ‖y‖² / 2` (`β = 1`) and `lr ≥ 2` for which a round from `0` does not decrease the
loss. The threshold `sstar lr β < 4` is therefore exact for `sstar = 2`.

*Three local steps, averaged gradients* ([`LeanDLRA/Research/FederatedThreeSteps.lean`]
(../LeanDLRA/Research/FederatedThreeSteps.lean)). The global loss is the average of convex client
losses (`hℒmean`) with `β`-Lipschitz gradients and the global gradient is the average of the
client gradients. For `sstar = 3` the round decreases the loss if `0 < lr` and `lr β < 15/8`, that
is `sstar lr β < 45/8` (third theorem; the proof is a weighted sum of four gradient inequalities
of every client along the chain `x → z¹ → z²_c → x⋆` and the pair `x → x⋆`, with a fifth for `lr β
> 5/3`). For `lr β ≤ 5/3` the file gives an amount (`loss_fedRound_three_le_of_convex`); that
constant is not the best one. The fourth theorem shows that the bound 15/8 on `lr β` cannot be
raised: for `lr β = 15/8` it gives `45` quadratic clients (`32` with Hessian `1` and `13` with
Hessian `0`, so `β = 1`) for which a round from `0` does not decrease the loss. So `sstar lr β <
45/8` is the exact condition for descent of a round with three local steps, for convex clients
with averaged gradients. The constant for `5/3 ≤ lr β ≤ 15/8`
(`loss_fedRound_three_le_of_convex_of_sq`) is the loss change of clients with Hessians `0` and `1`
for one proportion of the two kinds; the file proves that only at `lr β = 15/8`. For `sstar ≥ 4`
the exact threshold with averaged gradients is not determined in the core; quadratic clients
bound it from above (`FederatedThreshold.loss_le_loss_fedRound_linear`), and the next file
bounds it from below.

`loss_fedRound_lt_of_convex_of_mul_lt_four` in [`LeanDLRA/Research/FederatedManySteps.lean`, lines 397–405](../LeanDLRA/Research/FederatedManySteps.lean#L397-L405):

```lean
theorem loss_fedRound_lt_of_convex_of_mul_lt_four [Fintype ι] [Nonempty ι]
    (hℒc : ∀ c x, HasFDerivAt (ℒc c) (innerSL ℝ (gc c x)) x)
    (hgc : ∀ c x y, ‖gc c x - gc c y‖ ≤ β * ‖x - y‖)
    (hconv : ∀ c x y, ℒc c x + ⟪gc c x, y - x⟫ ≤ ℒc c y)
    (hP : IsOrthProj P) (hβ : 0 < β)
    (hℒmean : ∀ y, ℒ y = (Fintype.card ι : ℝ)⁻¹ * ∑ c, ℒc c y)
    (hmean : ∀ y, g y = (Fintype.card ι : ℝ)⁻¹ • ∑ c, gc c y) (hlr : 0 < lr) {sstar : ℕ}
    (hs2 : 2 ≤ sstar) (hs : lr * β * sstar < 4) {x : E} (hx : P (g x) ≠ 0) :
    ℒ (fedRound P gc g lr sstar x) < ℒ x
```

*Every number of local steps* ([`LeanDLRA/Research/FederatedManySteps.lean`]
(../LeanDLRA/Research/FederatedManySteps.lean)). In the setting of the previous paragraph (the
global loss is the average of convex client losses with `β`-Lipschitz gradients) the round
decreases the loss for every `sstar ≥ 2`, every `0 < lr` and `sstar lr β < 4`, if
`P (g x) ≠ 0` (the theorem above). Where `lr β ≤ 1` the file gives an amount
(`loss_fedRound_le_of_convex_of_mul_le_four`): the descent is at least
`lr (243 + 189 u - 222 u² - 164 u³) / ((9 + 8 u) (9 + 11 u)²) ‖Π ∇ℒ(x)‖²` with `u = lr β`, which
tends to `lr / 3` as `lr β → 0`; the constant is not the best one. For `sstar = 2` and `sstar = 3`
the condition `lr β ≤ 1` is not needed, by the two files above. The proof uses three points per
client, `x`, the last local iterate `z_c` and the average `x⋆`, whatever the number of local
steps: gradient inequalities for the pairs `x → x⋆`, `z_c → x⋆` and `z_c → x`, and the bounds
`‖z_c - x‖² ≤ sstar lr² ∑_{j<sstar} ‖G_j‖²` and `‖G_0‖² ≤ ∑_{j<sstar} ‖G_j‖²`
(`add_sum_norm_sq_proj_le_of_convex` for the descent along the local steps). What is not shown:
the condition `sstar lr β < 4` is sufficient and not necessary for `sstar ≥ 3`; for `sstar = 3`
the exact threshold is `sstar lr β < 45/8` (above), and for `sstar ≥ 4` the exact threshold is not
known to
the core. The clients are averaged with equal weights, as in `fedRound`.

Source: the setting is that of Schotthöfer and Laiu, arXiv 2406.17887 ([SchotthoferLaiu2024]),
before truncation, as cited in the module docstrings. The statements cite no theorem of a paper.

**Training: rates, fixed points of federated rounds, and the explicit Euler splitting step.**

`loss_sub_le_exp_of_projGradFlow_PL` in [`LeanDLRA/Training/ConvergenceRates.lean`, lines 64–69](../LeanDLRA/Training/ConvergenceRates.lean#L64-L69):

```lean
theorem loss_sub_le_exp_of_projGradFlow_PL (hℒ : ∀ x, HasFDerivAt ℒ (innerSL ℝ (g x)) x)
    {P : ℝ → E →L[ℝ] E} (hP : ∀ t, IsOrthProj (P t)) {y : ℝ → E} {a b : ℝ}
    (hyc : ContinuousOn y (Icc a b))
    (hy : ∀ t ∈ Ico a b, HasDerivWithinAt y (-P t (g (y t))) (Ici t) t) {μ ℒstar : ℝ}
    (hPL : ∀ t ∈ Ico a b, 2 * μ * (ℒ (y t) - ℒstar) ≤ ‖P t (g (y t))‖ ^ 2) :
    ∀ t ∈ Icc a b, ℒ (y t) - ℒstar ≤ Real.exp (-(2 * μ) * (t - a)) * (ℒ (y a) - ℒstar)
```

`exists_fedAvgRound_fixed_ne_stationary` in [`LeanDLRA/Training/FederatedFixedPoints.lean`, lines 130–133](../LeanDLRA/Training/FederatedFixedPoints.lean#L130-L133):

```lean
theorem exists_fedAvgRound_fixed_ne_stationary {sstar : ℕ} (hs : 2 ≤ sstar) :
    ∃ (gc : Fin 2 → ℝ → ℝ) (lr β x : ℝ), 0 < lr ∧ lr * β < 1 ∧
      (∀ c y z, ‖gc c y - gc c z‖ ≤ β * ‖y - z‖) ∧
      fedAvgRound (1 : ℝ →L[ℝ] ℝ) gc lr sstar x = x ∧ ∑ c, gc c x ≠ 0
```

`loss_kslEulerStep_le_of_smooth_quarter` in [`LeanDLRA/Training/ProjectorSplittingDescent.lean`, lines 233–237](../LeanDLRA/Training/ProjectorSplittingDescent.lean#L233-L237):

```lean
theorem loss_kslEulerStep_le_of_smooth_quarter (hℒ : ∀ x, HasFDerivAt ℒ (innerSL ℝ (g x)) x)
    (hg : ∀ x y, ‖g x - g y‖ ≤ β * ‖x - y‖) (hP₁ : IsOrthProj P₁) (hQ₀ : IsOrthProj Q₀)
    (hc : ∀ x, P₁ (Q₀ x) = Q₀ (P₁ x)) (hβ : 0 ≤ β) (hh : 0 ≤ h) (hβh : β * h ≤ 1 / 4) {x : E}
    (hcap : P₁ (x - h • Q₀ (g x)) = x - h • Q₀ (g x)) :
    ℒ (kslEulerStep P₁ Q₀ (fun y => -g y) h x) ≤ ℒ x - h / 8 * ‖tangent P₁ Q₀ (g x)‖ ^ 2
```

`loss_kslEulerStep_gt_of_goldenRatio_lt` in [`LeanDLRA/Training/ProjectorSplittingDescent.lean`, lines 396–399](../LeanDLRA/Training/ProjectorSplittingDescent.lean#L396-L399):

```lean
theorem loss_kslEulerStep_gt_of_goldenRatio_lt {x : E} (hx0 : x ≠ 0) (h₁ : P₁ x = x)
    (h₀ : Q₀ x = x) (hφ : Real.goldenRatio < h) :
    1 / 2 * ‖x‖ ^ 2 < 1 / 2 * ‖kslEulerStep P₁ Q₀ (fun y => -(y - 0)) h x‖ ^ 2 ∧
      (h < 2 → 1 / 2 * ‖x - h • (x - 0)‖ ^ 2 < 1 / 2 * ‖x‖ ^ 2)
```

Four statements from three files, all for a loss `ℒ` with gradient `g`.

[`Training/ConvergenceRates.lean`](../LeanDLRA/Training/ConvergenceRates.lean): along the projected gradient flow
`y' = -Π(t) g(y)` with orthogonal projectors `Π(t)`, the condition
`2 μ (ℒ(y) - ℒ⋆) ≤ ‖Π g(y)‖²` (of Polyak–Łojasiewicz type) gives the exponential decay
`ℒ(y t) - ℒ⋆ ≤ e^{-2 μ (t - a)} (ℒ(y a) - ℒ⋆)`. The file has further statements of this kind for
truncated steps with an augmented projector (`loss_sub_le_pow_of_riemannianPL_truncated`), for a
projector that is refreshed every `T` steps (`exists_grad_sq_le_of_lazyRefresh`), for random
projectors (`sum_loss_projGradStep_le_of_isotropic`) and for the federated round without variance
correction (`loss_fedAvgRound_le`, which has a term in the spread `ζ` of the client gradients that
the round with variance correction does not have).

[`Training/FederatedFixedPoints.lean`](../LeanDLRA/Training/FederatedFixedPoints.lean): for the round with variance correction a fixed
point is stationary for the projected gradient (`apply_grad_eq_zero_of_fedRound_eq_self`, under
`e · lr β sstar < 1`). The quoted theorem shows that the round without the correction can have a
fixed point where the sum of the client gradients does not vanish, for every number `sstar ≥ 2` of
local steps (client drift); the statement is about two quadratic clients on `ℝ`.

[`Training/ProjectorSplittingDescent.lean`](../LeanDLRA/Training/ProjectorSplittingDescent.lean): the projector-splitting integrator with
one explicit Euler step per substep, applied to the gradient flow (`kslEulerStep` of
[`Stability/Energy.lean`](../LeanDLRA/Stability/Energy.lean)), with exact gradients and a new basis that captures the
K-step. If the gradient is `β`-Lipschitz and `β h ≤ 1/4`, the loss decreases by at least
`(h / 8) ‖T₁ g(x)‖²`, where `T₁` is the tangent projector of the step; the constants do not depend
on the state. For the quadratic loss the step decreases the loss for `0 ≤ h ≤ φ`, the golden
ratio (`loss_kslEulerStep_quadratic_le`), and the last theorem shows that this cannot be relaxed:
for every `h > φ` there is a state for which the loss increases, while the gradient step
decreases it for `h < 2`. Stochastic gradients, truncation of the rank and the loss of rank
during training are not treated (module docstring).

Source: the module docstrings cite arXiv 2307.05695, 2403.03507, 2401.03748 and 2406.17887 (the
training methods) and arXiv 2502.03006, Sections 3.2, 3.3 and 5 (the splitting step).

`GradientFlowConvergence.projectedGradient_global_error` in [`LeanDLRA/Training/GradientFlowConvergence.lean`, lines 238–249](../LeanDLRA/Training/GradientFlowConvergence.lean#L238-L249):

```lean
theorem projectedGradient_global_error {G : E → E} {β B ε σ ϑ lr t₀ : ℝ}
    (hG : ∀ x y, ‖G x - G y‖ ≤ β * ‖x - y‖) (hβ : 0 ≤ β) (hB : ∀ x, ‖G x‖ ≤ B) (hlr : 0 ≤ lr)
    (hε0 : 0 ≤ ε) (hσ0 : 0 ≤ σ)
    {N : ℕ} {A : ℝ → E} (hA : ODESolution (fun _ x => -G x) A t₀ (t₀ + N * lr))
    {W g : ℕ → E} {Φ : ℕ → ℝ → E}
    (hΦ : ∀ n < N, ODESolution (fun _ x => -G x) (Φ n) (t₀ + n * lr) (t₀ + (n + 1) * lr))
    (hΦ₀ : ∀ n < N, Φ n (t₀ + n * lr) = W n) {Pr : ℕ → E →L[ℝ] E}
    (hPr : ∀ n, IsOrthProj (Pr n)) (hε : ∀ n < N, ‖(1 - Pr n) (G (W n))‖ ≤ ε)
    (hσ : ∀ n < N, ‖g n - G (W n)‖ ≤ σ)
    (hstep : ∀ n < N, ‖W (n + 1) - (W n - lr • Pr n (g n))‖ ≤ ϑ) {T : ℝ} :
    ∀ n ≤ N, (n : ℝ) * lr ≤ T → ‖W n - A (t₀ + n * lr)‖ ≤
      Real.exp (β * T) * (‖W 0 - A t₀‖ + T * (β * B * lr / 2 + ε + σ) + n * ϑ)
```

Distance of the iteration to the gradient flow. `A` solves `W' = -G(W)`, where `G` is Lipschitz
with constant `β` and bounded by `B`; the step size (learning rate) is `lr`. The iteration is
`W (n+1) ≈ W n - lr P_n g_n` up to a change of norm at most `ϑ` (`hstep`), with gradient
estimates `g n` within `σ` of `G (W n)` (`hσ`) and with the part of the gradient outside the
range of the orthogonal projector `Pr n` bounded by `ε` (`hε`); `ε ≥ 0`, `σ ≥ 0` and `lr ≥ 0`.
The theorem has the older form: it assumes solutions `Φ n` of the gradient flow that start at
the values `W n` (`hΦ`, `hΦ₀`). Conclusion: for `n * lr ≤ T`

`‖W n - A (t₀ + n * lr)‖ ≤ e^{β T} (‖W 0 - A t₀‖ + T (β B lr / 2 + ε + σ) + n ϑ)`.

The constants are `β`, `B` and `T`; no singular value appears in the statement. The bound
contains the factor `e^{β T}`, and the term `T σ` does not go to zero with the step size
(docstring of the theorem).

Source: the docstring names arXiv 2306.01485, Theorem 1; arXiv 2410.18720, Theorem 3;
arXiv 2502.03006, Theorem 5.6; arXiv 2406.17887, Theorem 5.

### 10.2 Filtering

`KalmanBucy.riccatiField` in [`LeanDLRA/Filtering/Defs.lean`, lines 93–95](../LeanDLRA/Filtering/Defs.lean#L93-L95):

```lean
def riccatiField (A : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) (Qn : Matrix (Fin d) (Fin d) ℝ) :
    ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ :=
  fun _ P => A * P + P * Aᵀ - ρ • (P * P) + Qn
```

`KalmanBucy.dlrKalmanBucy_covariance_error_uniform` in [`LeanDLRA/Stochastic/KalmanBucy.lean`, lines 216–223](../LeanDLRA/Stochastic/KalmanBucy.lean#L216-L223):

```lean
theorem dlrKalmanBucy_covariance_error_uniform {A Qn : Matrix (Fin d) (Fin d) ℝ} {ρ μ η a b : ℝ}
    (hA : ∀ x : Fin d → ℝ, x ⬝ᵥ ((A + Aᵀ) *ᵥ x) ≤ μ * (x ⬝ᵥ x)) (hμ : μ < 0) (hρ : 0 ≤ ρ)
    {PU : ℝ → Matrix (Fin d) (Fin d) ℝ} {P PD : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hP : ODESolution (riccatiField A ρ Qn) P a b)
    (hPD : ODESolution (fun t X => riccatiField A ρ (PU t * Qn * PU t) t X) PD a b)
    (hpsd : ∀ t ∈ Icc a b, (P t).PosSemidef ∧ (PD t).PosSemidef) (hη0 : 0 ≤ η)
    (hη : ∀ t ∈ Ico a b, ‖Qn - PU t * Qn * PU t‖ ≤ η) :
    ∀ t ∈ Icc a b, ‖PD t - P t‖ ≤ Real.exp (μ * (t - a)) * ‖PD a - P a‖ + η / (-μ)
```

`KalmanBucy.riccatiField A ρ Qn` is the field `P ↦ A P + P Aᵀ - ρ P² + Qn` of the Riccati
equation for the covariance of the Kalman–Bucy filter with full observation `ρ I` (docstring of
the definition); here `ρ ≥ 0` (`hρ`) is this factor and not a tube radius, and `Qn` is the
covariance of the model noise. `P` solves this equation and `PD` solves it with the noise
`PU t * Qn * PU t`; in the docstring `PU t` is the projector of the low-rank filter, and the
statement does not use that `PU t` is a projector. If the drift is strictly dissipative (`hA`
with `μ < 0`), both solutions are positive semidefinite (`hpsd`) and
`‖Qn - PU t * Qn * PU t‖ ≤ η` (`hη`), then

`‖PD t - P t‖ ≤ e^{μ (t - a)} ‖PD a - P a‖ + η / (-μ)` on `[a, b]`.

The bound does not grow with time. The constants are `μ` and `η` only.

Source: the docstring names arXiv 2509.11210, Section 4, for the filter.

`KalmanBucy.analysisCov` in [`LeanDLRA/Filtering/Defs.lean`, lines 67–69](../LeanDLRA/Filtering/Defs.lean#L67-L69):

```lean
noncomputable def analysisCov (C : Matrix (Fin p) (Fin d) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (Pi : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Pi - Pi * Cᵀ * (innovCov C R Pi)⁻¹ * C * Pi
```

`KalmanBucy.analysisCov_mono` in [`LeanDLRA/Stochastic/KalmanBucy.lean`, lines 484–486](../LeanDLRA/Stochastic/KalmanBucy.lean#L484-L486):

```lean
theorem analysisCov_mono {C : Matrix (Fin p) (Fin d) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {Pi Pir : Matrix (Fin d) (Fin d) ℝ} (hr : Pir.PosSemidef) (h : (Pi - Pir).PosSemidef)
    (hR : R.PosDef) : (analysisCov C R Pi - analysisCov C R Pir).PosSemidef
```

`KalmanBucy.analysisCov C R Pi` is the analysis (posterior) covariance
`Pi - Pi Cᵀ S⁻¹ C Pi` of a Kalman analysis step with `S = C Pi Cᵀ + R`, for a prior covariance
`Pi` and the covariance `R` of the observation noise. If the prior `Pir` is positive
semidefinite and below `Pi` in the Loewner order (`h`), and `R` is positive definite, the
analysis covariance of `Pir` is below that of `Pi`. No constants.

Source: the docstring names arXiv 2306.07774, Section 5, and arXiv 2602.06614, Section 3.1.2.

### 10.3 Control

`AdjointDLRA.abs_reducedGrad_sub_le` in [`LeanDLRA/Control/AdjointDLRA.lean`, lines 70–74](../LeanDLRA/Control/AdjointDLRA.lean#L70-L74):

```lean
theorem abs_reducedGrad_sub_le (N : ℕ) (B : E →L[ℝ] E) (f fr gg gr : ℕ → E) :
    |(∑ k ∈ range (N + 1), ⟪B (f k), gg k⟫) / (N + 1) -
        (∑ k ∈ range (N + 1), ⟪B (fr k), gr k⟫) / (N + 1)| ≤
      (∑ k ∈ range (N + 1), (‖f k - fr k‖ * ‖gr k‖ + ‖f k‖ * ‖gg k - gr k‖)) * ‖B‖ /
        (N + 1)
```

The reduced gradient of a control problem in the form `(1/(N+1)) ∑ ⟪B (f k), g k⟫` with state
values `f k` and adjoint values `g k` (in the statement: `gg k`), compared with the same
expression for approximations `fr k`, `gr k`. The difference is bounded by the sum of
`‖f k - fr k‖ ‖gr k‖ + ‖f k‖ ‖gg k - gr k‖`, times `‖B‖ / (N + 1)`. There are no hypotheses: the
statement is an inequality for arbitrary sequences, and that the gradient has this form is not
part of it.

`AdjointDLRA.IsKSLStep.reverse_eq` in [`LeanDLRA/Control/AdjointDLRA.lean`, lines 299–306](../LeanDLRA/Control/AdjointDLRA.lean#L299-L306):

```lean
theorem IsKSLStep.reverse_eq {F : ℝ → E → E} {ε L : ℝ} {P₁ Q₀ : E →L[ℝ] E} {t₀ t₁ : ℝ} {Y₀ : E}
    {YK YS YL : ℝ → E} (hs : IsKSLStep F ε P₁ Q₀ t₀ t₁ Y₀ YK YS YL) (h01 : t₀ ≤ t₁)
    (hF : IsLipschitzField F L) (hFc : Continuous (Function.uncurry F)) {ZL ZS ZK : ℝ → E}
    (hZL : ODESolution (fun s x => -P₁ (F (t₀ + t₁ - s) x)) ZL t₀ t₁) (hZL₀ : ZL t₀ = YL t₁)
    (hZS : ODESolution (fun s x => P₁ (Q₀ (F (t₀ + t₁ - s) x))) ZS t₀ t₁)
    (hZS₀ : ZS t₀ = ZL t₁)
    (hZK : ODESolution (fun s x => -Q₀ (F (t₀ + t₁ - s) x)) ZK t₀ t₁) (hZK₀ : ZK t₀ = ZS t₁) :
    ZK t₁ = Y₀
```

Reversal of a projector-splitting step in projector form (`IsKSLStep`): if the three substeps
are run backward in the reverse order, with the time-reversed field and the same projectors
`P₁`, `Q₀`, the result is the start value `Y₀`. The field is Lipschitz and jointly continuous
(`hF`, `hFc`), and `t₀ ≤ t₁`. The projectors are held fixed in this statement.

Source: for the first statement the module docstring of the file names arXiv 2506.21405,
Section 5, arXiv 2610.29554, Section 7, and arXiv 2409.14938, Section 5; for the second
statement the docstring names arXiv 2010.02022, Section 1, and arXiv 2608.21545, Section 3.

## 11. Results of single papers in the core

The modules of this part started as files of the catalogue of paper results and were promoted to
the core: their definitions are the core definitions or are proven equal to them
([STRUCTURE.md](STRUCTURE.md), paragraph "Promotion"). Each has the folder of its topic as a path.
The namespace of a theorem still names the paper (the arXiv number 2503.18271 gives the namespace
of `Literature.P2503_18271.tdb_velocity_gauge_free`); the statements below are quoted with it. The other promoted
modules of the same step are quoted in their topic sections:
[`FixedRank/TangentStepTruncation.lean`](../LeanDLRA/FixedRank/TangentStepTruncation.lean) in section 2.4,
[`Matrix/LowRankDistanceFlow.lean`](../LeanDLRA/Matrix/LowRankDistanceFlow.lean) in section 6.8,
[`Integrators/RankSelection.lean`](../LeanDLRA/Integrators/RankSelection.lean) and
[`Integrators/RankAdaptiveBUGAposteriori.lean`](../LeanDLRA/Integrators/RankAdaptiveBUGAposteriori.lean) in section 6.3,
[`Training/ConvergenceRates.lean`](../LeanDLRA/Training/ConvergenceRates.lean), [`Training/FederatedFixedPoints.lean`](../LeanDLRA/Training/FederatedFixedPoints.lean)
and [`Training/ProjectorSplittingDescent.lean`](../LeanDLRA/Training/ProjectorSplittingDescent.lean) in section 10.1.

### 11.1 Norm balance of one step

`IsBUGStep.norm_sq_add_defect_sq_and_defect_le` in [`LeanDLRA/Stability/NormBalance.lean`, lines 61–66](../LeanDLRA/Stability/NormBalance.lean#L61-L66):

```lean
theorem IsBUGStep.norm_sq_add_defect_sq_and_defect_le {F : ℝ → E → E} {ε B : ℝ}
    {P₀ Q₀ P₁ Q₁ : E →L[ℝ] E} {t₀ t₁ : ℝ} {Y₀ : E} {YK YL YS : ℝ → E}
    (hs : IsBUGStep F ε P₀ Q₀ P₁ Q₁ t₀ t₁ Y₀ YK YL YS) (h01 : t₀ ≤ t₁)
    (hB : IsBoundedField F B) (hF : ∀ t x, ⟪F t x, x⟫ = 0) :
    ‖YS t₁‖ ^ 2 + ‖Y₀ - P₁ (Q₁ Y₀)‖ ^ 2 = ‖Y₀‖ ^ 2 ∧
      ‖Y₀ - P₁ (Q₁ Y₀)‖ ≤ 2 * B * (t₁ - t₀)
```

`IsKSLStep.norm_eq` in [`LeanDLRA/Stability/NormBalance.lean`, lines 125–128](../LeanDLRA/Stability/NormBalance.lean#L125-L128):

```lean
theorem IsKSLStep.norm_eq {F : ℝ → E → E} {ε : ℝ} {P₁ Q₀ : E →L[ℝ] E} {t₀ t₁ : ℝ} {Y₀ : E}
    {YK YS YL : ℝ → E} (hs : IsKSLStep F ε P₁ Q₀ t₀ t₁ Y₀ YK YS YL) (h01 : t₀ ≤ t₁)
    (hc : ∀ x, P₁ (Q₀ x) = Q₀ (P₁ x)) (hY₀ : Q₀ Y₀ = Y₀) (hF : ∀ t x, ⟪F t x, x⟫ = 0) :
    ‖YL t₁‖ = ‖Y₀‖
```

For a field with `⟪F t x, x⟫ = 0` the exact flow conserves the norm. The fixed-rank BUG step
loses exactly the projection defect of its start value: `‖YS t₁‖² + ‖Y₀ - P₁ (Q₁ Y₀)‖² = ‖Y₀‖²`,
and the defect is at most `2 B (t₁ - t₀)` for a field bounded by `B`. The projector-splitting
(KSL) step conserves the norm exactly if the projectors commute and `Q₀ Y₀ = Y₀`; the file also
has the energy `ℰ` for `F(t, x) = J ∇ℰ(x)` with skew `J` (`IsKSLStep.energy_eq_of_skew`) and
the statement that the untruncated parallel BUG step can only gain norm
(`IsParallelBUGStep.norm_sq_eq`). The theorems are for one step and for the step structures of
the core; they are not a statement on the whole run.

### 11.2 Gauge, interpolation, mixtures, Gramians, orthonormality

`Literature.P2503_18271.tdb_velocity_gauge_free` in [`LeanDLRA/DLRA/GaugeInvariance.lean`, lines 105–112](../LeanDLRA/DLRA/GaugeInvariance.lean#L105-L112):

```lean
theorem tdb_velocity_gauge_free [DecidableEq n] [DecidableEq nc] [DecidableEq r]
    (U : Matrix n r ℝ) (Sg : Matrix r r ℝ) (Y : Matrix nc r ℝ) (M : Matrix n nc ℝ)
    (hSg : Sg.det ≠ 0)
    (U' : Matrix n r ℝ) (Sg' : Matrix r r ℝ) (Y' : Matrix nc r ℝ) (A B : Matrix r r ℝ)
    (hU' : U' = (1 - U * Uᵀ) * (M * Y * Sg⁻¹) + U * A)
    (hY' : Y' = (1 - Y * Yᵀ) * (Mᵀ * U * (Sg⁻¹)ᵀ) + Y * B)
    (hSg' : Sg' = Uᵀ * M * Y + Sg * B - A * Sg) (hB : Bᵀ = -B) :
    U' * Sg * Yᵀ + U * Sg' * Yᵀ + U * Sg * Y'ᵀ = tangentProj U Y M
```

`Literature.P2402_18721.obliqueTangentProj_eq_of_mem_range` in [`LeanDLRA/Randomized/CrossInterpolation.lean`, lines 67–73](../LeanDLRA/Randomized/CrossInterpolation.lean#L67-L73):

```lean
theorem obliqueTangentProj_eq_of_mem_range (U SU : Matrix m k ℝ) (V SV : Matrix n l ℝ)
    (I : k → m) (J : l → n)
    (hI : ∀ i a, SU i a = if i = I a then 1 else 0)
    (hJ : ∀ j b, SV j b = if j = J b then 1 else 0)
    (hSU : IsUnit (SUᵀ * U).det) (hSV : IsUnit (SVᵀ * V).det) (Z : Matrix m n ℝ)
    (i : m) (j : n) (h : i ∈ Set.range I ∨ j ∈ Set.range J) :
    LeanDLRA.obliqueTangentProj U SU V SV Z i j = Z i j
```

`Literature.P2508_04484.material_mixture_isLipschitz` in [`LeanDLRA/Kinetic/MaterialMixtureCollision.lean`, lines 65–67](../LeanDLRA/Kinetic/MaterialMixtureCollision.lean#L65-L67):

```lean
theorem material_mixture_isLipschitz (D : ℝ → ι → Matrix ρ ρ ℝ) (C : ℝ → ι → Matrix κ κ ℝ)
    (B : ℝ → Matrix ρ κ ℝ) {L : ℝ} (hL : ∀ t, ∑ i, ‖D t i‖ * ‖C t i‖ ≤ L) :
    IsLipschitzField (fun t u => (∑ i, D t i * u * C t i) + B t) L
```

`Literature.P2601_21428.projected_step_gram_lower_bound` in [`LeanDLRA/Stochastic/GramianLowerBound.lean`, lines 113–126](../LeanDLRA/Stochastic/GramianLowerBound.lean#L113-L126):

```lean
theorem projected_step_gram_lower_bound
    {U : Matrix (Fin k) (Fin d) ℝ} (hU : U * Uᵀ = 1)
    {Yp ζ Yt : PiLp 2 fun _ : Fin k => H} (hsplit : ∀ i, Yt i = Yp i + ζ i)
    (horth : ∀ i j, ⟪Yp i, ζ j⟫ = 0)
    {B : Matrix (Fin d) (Fin d) ℝ} {σ Δt : ℝ} (hσ : 0 < σ) (hΔt : 0 < Δt)
    (hB : ∀ w : Fin d → ℝ, σ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (B *ᵥ w))
    (hiso : LeanDLRA.gramMatrix ζ = Δt • (U * B * Uᵀ))
    {G Ut : Matrix (Fin k) (Fin d) ℝ}
    (hUt : LeanDLRA.gramMatrix Yt * Ut = LeanDLRA.gramMatrix Yt * U + G * (1 - Uᵀ * U))
    {Q : Matrix (Fin d) (Fin k) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hQR : Utᵀ = Q * R) (hQ : Qᵀ * Q = 1)
    {Ynext : PiLp 2 fun _ : Fin k => H} (hY : ∀ i, Ynext i = ∑ j, R i j • Yt j) :
    (∀ r : Fin d, ∑ i, Q r i • Ynext i = ∑ j, Utᵀ r j • Yt j) ∧
      ∀ v : Fin k → ℝ, σ * Δt * (v ⬝ᵥ v) ≤ v ⬝ᵥ (LeanDLRA.gramMatrix Ynext *ᵥ v)
```

`Literature.P2002_11392.basis_transpose_mul_self_iff` in [`LeanDLRA/Tensor/TTN/BasisOrthonormality.lean`, lines 70–73](../LeanDLRA/Tensor/TTN/BasisOrthonormality.lean#L70-L73):

```lean
theorem basis_transpose_mul_self_iff {m : ℕ} {cs : Fin m → DimTree κ}
    (hv : (DimTree.node cs).IsValid) {rs : Fin m → ℕ} {r : ℕ} (ds : ∀ i, TTN ι (cs i) (rs i))
    (C : Matrix (Fin r) (∀ i, Fin (rs i)) ℝ) (hds : ∀ i, ((ds i).basis)ᵀ * (ds i).basis = 1) :
    ((TTN.node ds C).basis)ᵀ * (TTN.node ds C).basis = 1 ↔ C * Cᵀ = 1
```

Five statements, one for each of five promoted modules.

*Gauge* (arXiv 2503.18271, Sections 2 and 3). Write the factor velocities with an arbitrary matrix
`A` (in `U̇`) and a skew matrix `B` (in `Ẏ`), both of size `r × r`. Then the velocity of the
product `U Σ Yᵀ` is the tangent-space projection `tangentProj U Y M` of the right-hand side `M`,
and the gauge terms cancel: the velocity does not depend on the gauge. The paper derives the
factor equations from the velocity condition; the theorem proves the converse direction (the
factor equations give the velocity), without assuming `Uᵀ U = 1` or `Yᵀ Y = 1`; `Σ` must be
invertible. `tdb_velocity_gauge_invariant` is the consequence that two gauge choices give the same
velocity.

*Interpolation* (arXiv 2402.18721, Eq. (5)). For selection matrices `S_U`, `S_V` of index sets
`I`, `J` with nonsingular `S_Uᵀ U` and `S_Vᵀ V`, the oblique tangent projector reproduces `Z` in
every row of `I` and every column of `J`. Orthonormality of `U`, `V` is not assumed.

*Mixtures* (arXiv 2508.04484). The collision field `u ↦ ∑ᵢ Dᵢ u Cᵢ + B(t)` for a finite family of
materials is Lipschitz in `u` with constant `L` if `∑ᵢ ‖Dᵢ‖ ‖Cᵢ‖ ≤ L` at every time. The constant is
derived in the file; the paper states no bound. The file also evaluates the field on the factors
(`material_mixture_factorized`) and shows that the collided L-step is a Galerkin projection
(`collided_L_step_galerkin`); the operation count of the paper is not formalized.

*Gramian bound* (arXiv 2601.21428, Propositions 5.2 and 6.2, first inequalities). For one step of
a projector-splitting scheme for stochastic low-rank approximation, the Gram matrix of the new
random modes `Ynext` satisfies `σ Δt (vᵀ v) ≤ vᵀ C v` for all `v`, where `σ` bounds the diffusion
from below. Three facts of the stochastic analysis are hypotheses (martingale orthogonality
`horth`, the Itô isometry `hiso`, the lower bound `hB`), because the library has no stochastic
calculus; only the non-strict inequality is proved, and the uniform-step bounds of the paper are
not.

*Orthonormality* (arXiv 2002.11392, Lemma 2.4). For a node of a valid dimension tree whose
children have orthonormal bases, the basis of the tree tensor network with connecting tensor `C`
is orthonormal if and only if `C Cᵀ = 1`. The module docstring lists where the other results of
the paper are in the library.

## 12. Citation keys

The keys in square brackets are entries of [`docs/references.bib`](references.bib), which gives
the authors, the title, the journal and the arXiv identifier of each paper.
`uv run -q scripts/docgen.py keys` lists the keys that the core and the pages of `docs/` use
and that have no entry. Where a docstring cites a paper by its arXiv number or by the names of
its authors, this page does the same.
