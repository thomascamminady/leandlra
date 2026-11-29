import LeanDLRA.Research.TurningFrameFactored
import LeanDLRA.Classical.SVD
import LeanDLRA.DLRA.QuasiOptimalityDefect

/-!
# The error of the projected equation in frame speed times normal part: constant rank suffices

`LeanDLRA/Research/TurningFrameFactored.lean` bounds the error of the projected equation
`Ẏ = P(Y) F(t, Y)` under hypotheses on the projectors `Π(t)`, `Q(t)` onto the column and the row
space of `Y(t)`: continuity, right derivatives, and a bound on the frame speed. This file derives
all three from the definition of a solution of rank `r` (which contains rank `r` on the whole
interval), so that no hypothesis on the projector curves remains. What remains is a bound `ω`
on an explicit expression in `Y` and `Ẏ`, and a continuous majorant `g` of `(L + ω)` times the
normal part; such a `g` exists, for instance, when the field is continuous in `t`.

The projector onto the column space is differentiable along a differentiable curve of constant
rank. With `Π₀ = Π(t)`, `G = Y(t)⁺` (so `Y(t) G = Π₀`) and `K(x) = (Y(x) - Y(t)) G`,

  `Π(x) = Π₀ + (1 - Π₀) K(x) + ((1 - Π₀) K(x))ᵀ + E(x)`,
  `‖E(x)‖ ≤ ‖K‖² + 2 ‖Π(x) - Π₀‖ ‖K‖ + ‖Π(x) - Π₀‖²`

(`norm_sub_sub_add_transpose_le`; only `Π(x) Y(x) = Y(x)` and `Π₀ = Y(t) G` are used). At
constant rank `‖Π(x) - Π₀‖ ≤ ‖G‖₂ ‖Y(x) - Y(t)‖ ‖1‖` (`norm_rangeProj_sub_le`, from the bound
for column projectors of equal rank in `LeanDLRA/Matrix/Curvature.lean`), so the remainder is
quadratic in `Y(x) - Y(t)` and has derivative zero (`hasDerivWithinAt_zero_of_norm_le_sq`). Hence

  `Π' = (1 - Π) Ẏ Y⁺ + ((1 - Π) Ẏ Y⁺)ᵀ`   (`hasDerivWithinAt_rangeProj`),

and `‖Π Π' (1 - Π)‖₂ ≤ ‖(1 - Π) Ẏ Y⁺‖₂`. The same holds for the row space with `Yᵀ`. The formula
is the classical derivative of an orthogonal projector at locally constant rank (Golub and
Pereyra, 1973), and continuity of the projector at constant rank is classical as well; they are
proved here within a set, because a solution has one-sided derivatives only. The Lipschitz bound
`norm_rangeProj_sub_le` is a tool of this proof: its constant `‖G‖₂ ‖1‖` is larger than the
constants of the classical perturbation bounds for projectors of equal rank. The bound of
the factored file therefore holds with every `ω` such that

  `‖(1 - Π) Ẏ Y⁺‖₂² + ‖(1 - Q) Ẏᵀ (Yᵀ)⁺‖₂² ≤ ω²`,   `Ẏ = P(Y) F(t, Y)`.

For `Y = U S Vᵀ` these two spectral norms are `‖P_U⊥ U̇‖₂` and `‖P_V⊥ V̇‖₂`; this file does not
prove that, and it does not prove that the left side is the operator norm of `P P' (1 - P)`.

The simpler bounds `‖Y⁺‖₂ ‖Ẏ‖` and `μ / ρ` for the frame speed are the curvature bound `1 / σ_r`
of the manifold of rank-`r` matrices ([FepponLermusiaux2018, Theorem 24],
[GaucklerHairerLubich2017, Section 5.1], [CarrelVanzan2026, Remark 4.17]), used here along the
state of the projected equation and outside the exponential. A multiple of `Y` in the velocity
does not turn the frame: `‖Y⁺‖₂ ‖Ẏ - γ Y‖` bounds the frame speed for every scalar `γ`.

## Main results

* `TurningFrameConstantRank.norm_rangeProj_sub_le`: the column projector is Lipschitz at fixed
  rank.
* `TurningFrameConstantRank.hasDerivWithinAt_rangeProj`,
  `TurningFrameConstantRank.continuousOn_rangeProj`: the column projector along a curve of
  constant rank.
* `TurningFrameConstantRank.norm_sub_le_of_isDLRASolution`: the error bound for a solution of
  rank `r` of the projected equation with a Lipschitz field, without differentiability or
  continuity hypotheses on projectors or factors.
* `TurningFrameConstantRank.norm_sub_le_of_isDLRASolution_of_specNorm_pinv_sub_smul`,
  `TurningFrameConstantRank.norm_sub_le_of_isDLRASolution_of_specNorm_pinv`,
  `TurningFrameConstantRank.norm_sub_le_of_isDLRASolution_of_singularValue`: the same with the
  frame speed bounded by `‖Y⁺‖₂ ‖Ẏ - γ Y‖`, by `‖Y⁺‖₂ ‖Ẏ‖`, and by `μ / ρ` for `‖F(t, Y)‖ ≤ μ` and
  `σ_r(Y) ≥ ρ`.

The instance of rank `κ + 1` of `ObliqueProjectorRankLowerBound` (Lipschitz constant `0`, `ω = 1`)
is an `example` at the end of the file; an instance with a positive Lipschitz constant is in
`LeanDLRA/Research/TurningFrameGrowth.lean`.

## References

* [FepponLermusiaux2018]
* [GaucklerHairerLubich2017]
* [CarrelVanzan2026]
-/

open Set Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace Matrix LeanDLRA.Frobenius

namespace LeanDLRA.TurningFrameConstantRank

open LeanDLRA.Curvature LeanDLRA.TurningFrameFactored

/-- A remainder that is quadratic in the increment of a differentiable curve has derivative
zero: if `e t = 0` and `‖e x‖ ≤ C ‖f x - f t‖²` on `s`, and `f` is differentiable within `s` at
`t`, then `e` has the derivative `0` within `s` at `t`. -/
theorem hasDerivWithinAt_zero_of_norm_le_sq {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : ℝ → E₁} {f' : E₁}
    {e : ℝ → E₂} {s : Set ℝ} {t C : ℝ} (hf : HasDerivWithinAt f f' s t) (he0 : e t = 0)
    (he : ∀ x ∈ s, ‖e x‖ ≤ C * ‖f x - f t‖ ^ 2) : HasDerivWithinAt e 0 s t := by
  rw [hasDerivWithinAt_iff_isLittleO]
  simp only [he0, sub_zero, smul_zero]
  have h1 : (fun x => f x - f t) =O[𝓝[s] t] fun x => x - t := hf.hasFDerivWithinAt.isBigO_sub
  have h2 : (fun x => ‖f x - f t‖ * ‖f x - f t‖) =O[𝓝[s] t] fun x => (x - t) * (x - t) :=
    h1.norm_left.mul h1.norm_left
  have h3 : (fun x : ℝ => x - t) =o[𝓝[s] t] fun _ => (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]
    have h : Tendsto (fun x : ℝ => x - t) (𝓝 t) (𝓝 (t - t)) :=
      (continuous_id.sub continuous_const).tendsto t
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h4 : (fun x : ℝ => (x - t) * (x - t)) =o[𝓝[s] t] fun x => x - t := by
    have h := h3.mul_isBigO (Asymptotics.isBigO_refl (fun x : ℝ => x - t) (𝓝[s] t))
    simpa only [one_mul] using h
  have h5 : e =O[𝓝[s] t] fun x => ‖f x - f t‖ * ‖f x - f t‖ := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.norm_of_nonneg (mul_self_nonneg _), ← pow_two]
    exact he x hx
  exact h5.trans_isLittleO (h2.trans_isLittleO h4)

variable {m n : Type*} [Fintype m] [Fintype n]

/-! ### Two projectors and an increment -/

/-- **The quadratic remainder of the column projector.** Let `P`, `P₀` be orthogonal projector
matrices and `K` a matrix with `(1 - P) P₀ = -(1 - P) K`. Then
`‖P - P₀ - ((1 - P₀) K + ((1 - P₀) K)ᵀ)‖ ≤ ‖K‖² + 2 ‖P - P₀‖ ‖K‖ + ‖P - P₀‖²`. -/
theorem norm_sub_sub_add_transpose_le [DecidableEq m] {P P₀ K : Matrix m m ℝ}
    (hP : IsOrthProjMat P) (hP₀ : IsOrthProjMat P₀) (h0 : (1 - P) * P₀ = -((1 - P) * K)) :
    ‖P - P₀ - ((1 - P₀) * K + ((1 - P₀) * K)ᵀ)‖ ≤
      ‖K‖ * ‖K‖ + 2 * (‖P - P₀‖ * ‖K‖) + ‖P - P₀‖ * ‖P - P₀‖ := by
  have i1 : (1 - P) * (1 - P) = 1 - P := hP.compl.idem
  have z : (1 - P₀) * P₀ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP₀.idem, sub_self]
  have z' : P₀ * (1 - P₀) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP₀.idem, sub_self]
  have t1 : ((1 - P) * P₀)ᵀ = P₀ * (1 - P) := by
    rw [Matrix.transpose_mul, hP₀.symm, hP.compl.symm]
  have hA : P₀ * P * P₀ - P₀ = -(Kᵀ * ((1 - P) * K)) := by
    have e1 : P₀ * ((1 - P) * P₀) = P₀ - P₀ * P * P₀ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hP₀.idem, Matrix.mul_assoc]
    have e2 : ((1 - P) * P₀)ᵀ * ((1 - P) * P₀) = P₀ * ((1 - P) * P₀) := by
      rw [t1, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P) (1 - P) P₀, i1]
    have e3 : ((1 - P) * P₀)ᵀ * ((1 - P) * P₀) = Kᵀ * ((1 - P) * K) := by
      rw [h0, Matrix.transpose_neg, neg_mul_neg, Matrix.transpose_mul, hP.compl.symm,
        Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P) (1 - P) K, i1]
    rw [← e3, e2, e1]
    abel
  have pp : P * P₀ = P₀ + (1 - P) * K := by
    have h : P * P₀ = P₀ - (1 - P) * P₀ := by
      rw [Matrix.sub_mul, Matrix.one_mul]
      abel
    rw [h, h0, sub_neg_eq_add]
  have hB : (1 - P₀) * P * P₀ - (1 - P₀) * K = -((1 - P₀) * ((P - P₀) * K)) := by
    have e1 : (1 - P₀) * ((P - P₀) * K) = (1 - P₀) * (P * K) := by
      rw [Matrix.sub_mul P P₀ K, Matrix.mul_sub, ← Matrix.mul_assoc (1 - P₀) P₀ K, z,
        Matrix.zero_mul, sub_zero]
    rw [e1, Matrix.mul_assoc, pp, Matrix.mul_add, z, zero_add, Matrix.sub_mul 1 P K,
      Matrix.one_mul, Matrix.mul_sub]
    abel
  have hC : P₀ * P * (1 - P₀) - ((1 - P₀) * K)ᵀ = -((1 - P₀) * ((P - P₀) * K))ᵀ := by
    have h := congrArg Matrix.transpose hB
    rwa [Matrix.transpose_sub, Matrix.transpose_mul ((1 - P₀) * P) P₀,
      Matrix.transpose_mul (1 - P₀) P, hP₀.symm, hP.symm, hP₀.compl.symm, Matrix.transpose_neg,
      ← Matrix.mul_assoc P₀ P (1 - P₀)] at h
  have hD : (1 - P₀) * P * (1 - P₀) = (1 - P₀) * (P - P₀) * ((P - P₀) * (1 - P₀)) := by
    rw [Matrix.mul_sub (1 - P₀) P P₀, z, sub_zero, Matrix.sub_mul P P₀ (1 - P₀), z', sub_zero,
      Matrix.mul_assoc (1 - P₀) P (P * (1 - P₀)), ← Matrix.mul_assoc P P (1 - P₀), hP.idem,
      ← Matrix.mul_assoc]
  have hsum : P - P₀ - ((1 - P₀) * K + ((1 - P₀) * K)ᵀ) =
      (P₀ * P * P₀ - P₀) + ((1 - P₀) * P * P₀ - (1 - P₀) * K) +
        (P₀ * P * (1 - P₀) - ((1 - P₀) * K)ᵀ) + (1 - P₀) * P * (1 - P₀) := by
    noncomm_ring
  have b1 : ‖Kᵀ * ((1 - P) * K)‖ ≤ ‖K‖ * ‖K‖ := by
    calc ‖Kᵀ * ((1 - P) * K)‖ ≤ ‖Kᵀ‖ * ‖(1 - P) * K‖ := Frobenius.norm_mul_le _ _
      _ ≤ ‖K‖ * ‖K‖ := by
        rw [Frobenius.norm_transpose]
        exact mul_le_mul_of_nonneg_left (hP.compl.norm_mul_le K) (norm_nonneg _)
  have b2 : ‖(1 - P₀) * ((P - P₀) * K)‖ ≤ ‖P - P₀‖ * ‖K‖ :=
    (hP₀.compl.norm_mul_le _).trans (Frobenius.norm_mul_le _ _)
  have b3 : ‖((1 - P₀) * ((P - P₀) * K))ᵀ‖ ≤ ‖P - P₀‖ * ‖K‖ := by
    rw [Frobenius.norm_transpose]
    exact b2
  have b4 : ‖(1 - P₀) * (P - P₀) * ((P - P₀) * (1 - P₀))‖ ≤ ‖P - P₀‖ * ‖P - P₀‖ :=
    (Frobenius.norm_mul_le _ _).trans (mul_le_mul (hP₀.compl.norm_mul_le _)
      (hP₀.compl.norm_mul_le' _) (norm_nonneg _) (norm_nonneg _))
  rw [hsum, hA, hB, hC, hD]
  have s1 := norm_add_le (-(Kᵀ * ((1 - P) * K)) + -((1 - P₀) * ((P - P₀) * K)) +
    -((1 - P₀) * ((P - P₀) * K))ᵀ) ((1 - P₀) * (P - P₀) * ((P - P₀) * (1 - P₀)))
  have s2 := norm_add_le (-(Kᵀ * ((1 - P) * K)) + -((1 - P₀) * ((P - P₀) * K)))
    (-((1 - P₀) * ((P - P₀) * K))ᵀ)
  have s3 := norm_add_le (-(Kᵀ * ((1 - P) * K))) (-((1 - P₀) * ((P - P₀) * K)))
  rw [norm_neg] at s2
  rw [norm_neg, norm_neg] at s3
  linarith

/-- For an orthogonal projector `P` and `M` with `P M = 0`:
`‖P (M + Mᵀ) (1 - P)‖₂ ≤ ‖M‖₂`. -/
theorem specNorm_mul_add_transpose_mul_compl_le [DecidableEq m] {P M : Matrix m m ℝ}
    (hP : IsOrthProjMat P) (hM : P * M = 0) : specNorm (P * (M + Mᵀ) * (1 - P)) ≤ specNorm M := by
  have hM' : Mᵀ * P = 0 := by
    have h := congrArg Matrix.transpose hM
    rwa [Matrix.transpose_mul, hP.symm, Matrix.transpose_zero] at h
  have e : P * (M + Mᵀ) * (1 - P) = P * Mᵀ := by
    rw [Matrix.mul_add, hM, zero_add, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hM',
      sub_zero]
  rw [e]
  calc specNorm (P * Mᵀ) ≤ specNorm P * specNorm Mᵀ := specNorm_mul_le _ _
    _ ≤ 1 * specNorm M := by
        rw [specNorm_transpose]
        exact mul_le_mul_of_nonneg_right hP.specNorm_le_one (specNorm_nonneg _)
    _ = _ := one_mul _

/-- For an orthogonal projector `P` and `M` with `P M = 0`:
`‖(1 - P) (M + Mᵀ) P‖₂ ≤ ‖M‖₂`. -/
theorem specNorm_compl_mul_add_transpose_mul_le [DecidableEq m] {P M : Matrix m m ℝ}
    (hP : IsOrthProjMat P) (hM : P * M = 0) : specNorm ((1 - P) * (M + Mᵀ) * P) ≤ specNorm M := by
  have hM' : Mᵀ * P = 0 := by
    have h := congrArg Matrix.transpose hM
    rwa [Matrix.transpose_mul, hP.symm, Matrix.transpose_zero] at h
  have e : (1 - P) * (M + Mᵀ) * P = M * P := by
    rw [Matrix.mul_assoc, Matrix.add_mul, hM', add_zero, ← Matrix.mul_assoc, Matrix.sub_mul,
      Matrix.one_mul, hM, sub_zero]
  rw [e]
  calc specNorm (M * P) ≤ specNorm M * specNorm P := specNorm_mul_le _ _
    _ ≤ specNorm M * 1 := mul_le_mul_of_nonneg_left hP.specNorm_le_one (specNorm_nonneg _)
    _ = _ := mul_one _

private lemma mul_compl_mul_mul_eq_zero {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    {P : Matrix p p ℝ} (hP : P * P = P) (X : Matrix p q ℝ) (G : Matrix q p ℝ) :
    P * ((1 - P) * X * G) = 0 := by
  have h : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
  rw [Matrix.mul_assoc (1 - P) X G, ← Matrix.mul_assoc P (1 - P) (X * G), h, Matrix.zero_mul]

/-! ### The column projector along a curve of constant rank -/

/-- **The column projector is Lipschitz at fixed rank.** For `X`, `Y` of the same rank `r` and a
generalized inverse `G` of `X` (`X G` the projector onto the column space of `X`):
`‖Π(Y) - Π(X)‖ ≤ ‖G‖₂ ‖Y - X‖ ‖1‖` in the Frobenius norm. The constant is not optimal; the bound
serves the derivative of the projector below. -/
theorem norm_rangeProj_sub_le [DecidableEq m] {r : ℕ} {X Y : Matrix m n ℝ}
    {G : Matrix n m ℝ} (hX : X.rank = r) (hY : Y.rank = r) (hG : X * G = X.rangeProj) :
    ‖Y.rangeProj - X.rangeProj‖ ≤ specNorm G * ‖Y - X‖ * ‖(1 : Matrix m m ℝ)‖ := by
  classical
  obtain ⟨U, S, V, hU, hV, hS, rfl⟩ := (SVD.rank_eq_iff_exists_factor X).1 hX
  obtain ⟨U', S', V', hU', hV', hS', rfl⟩ := (SVD.rank_eq_iff_exists_factor Y).1 hY
  have eX := (rangeProj_mul_mul_transpose hU hV hS).1
  have eY := (rangeProj_mul_mul_transpose hU' hV' hS').1
  have hfix : U' * U'ᵀ * (U' * S' * V'ᵀ) = U' * S' * V'ᵀ := by
    rw [← eY]
    exact Matrix.rangeProj_mul_self _
  rw [eX] at hG
  have h := norm_colProj_sub_mul_le hU hU' hG hfix (1 : Matrix m m ℝ)
  rw [Matrix.mul_one] at h
  rw [eX, eY]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (specNorm_le_frob _) (specNorm_nonneg _)) (norm_nonneg _))

/-- **The column projector is continuous along a continuous curve of constant rank.** -/
theorem continuousOn_rangeProj {r : ℕ} {Y : ℝ → Matrix m n ℝ} {s : Set ℝ}
    (hY : ContinuousOn Y s) (hr : ∀ x ∈ s, (Y x).rank = r) :
    ContinuousOn (fun x => (Y x).rangeProj) s := by
  classical
  intro t ht
  have hYt : Tendsto (fun x => ‖Y x - Y t‖) (𝓝[s] t) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (hY t ht)
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero' (g := fun x => specNorm (Y t).pinv * ‖Y x - Y t‖ * ‖(1 : Matrix m m ℝ)‖)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact norm_rangeProj_sub_le (hr t ht) (hr x hx) (Matrix.rangeProj_eq_mul_pinv _).symm
  · have h := (hYt.const_mul (specNorm (Y t).pinv)).mul_const ‖(1 : Matrix m m ℝ)‖
    simpa only [mul_zero, zero_mul] using h

/-- **The derivative of the column projector along a curve of constant rank.** If `Y` has the
derivative `Y'` at `t` within `s` and rank `r` on `s` and at `t`, then the projector `Π(Y(x))`
onto the column space has the derivative `(1 - Π) Y' Y⁺ + ((1 - Π) Y' Y⁺)ᵀ` at `t` within `s`,
with `Π = Π(Y(t))` and the Moore–Penrose inverse `Y⁺` of `Y(t)`. This is the classical formula
of Golub and Pereyra (1973) for projectors at locally constant rank, here within a set. -/
theorem hasDerivWithinAt_rangeProj [DecidableEq m] [DecidableEq n] {r : ℕ}
    {Y : ℝ → Matrix m n ℝ} {Y' : Matrix m n ℝ} {s : Set ℝ} {t : ℝ}
    (hY : HasDerivWithinAt Y Y' s t) (hr : ∀ x ∈ s, (Y x).rank = r) (ht : (Y t).rank = r) :
    HasDerivWithinAt (fun x => (Y x).rangeProj)
      ((1 - (Y t).rangeProj) * Y' * (Y t).pinv +
        ((1 - (Y t).rangeProj) * Y' * (Y t).pinv)ᵀ) s t := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = (Y t).pinv := ⟨_, rfl⟩
  obtain ⟨P₀, hP₀def⟩ : ∃ P₀, P₀ = (Y t).rangeProj := ⟨_, rfl⟩
  have hG : Y t * G = P₀ := by rw [hGdef, hP₀def, Matrix.rangeProj_eq_mul_pinv]
  have hP₀ : IsOrthProjMat P₀ := by
    rw [hP₀def]
    exact Matrix.isOrthProjMat_rangeProj _
  rw [← hGdef, ← hP₀def]
  have hK : HasDerivWithinAt (fun x => (Y x - Y t) * G) (Y' * G) s t :=
    Frobenius.hasDerivWithinAt_mul_const G ((hasDerivWithinAt_sub_const_iff (Y t)).2 hY)
  have hlin1 : HasDerivWithinAt (fun x => (1 - P₀) * ((Y x - Y t) * G))
      ((1 - P₀) * (Y' * G)) s t := Frobenius.hasDerivWithinAt_const_mul (1 - P₀) hK
  have hlin : HasDerivWithinAt
      (fun x => (1 - P₀) * ((Y x - Y t) * G) + ((1 - P₀) * ((Y x - Y t) * G))ᵀ)
      ((1 - P₀) * (Y' * G) + ((1 - P₀) * (Y' * G))ᵀ) s t :=
    hlin1.add (Frobenius.hasDerivWithinAt_transpose hlin1)
  have hE : HasDerivWithinAt
      (fun x => (Y x).rangeProj - P₀ -
        ((1 - P₀) * ((Y x - Y t) * G) + ((1 - P₀) * ((Y x - Y t) * G))ᵀ)) 0 s t := by
    refine hasDerivWithinAt_zero_of_norm_le_sq
      (C := (‖G‖ + specNorm G * ‖(1 : Matrix m m ℝ)‖) ^ 2) hY ?_ ?_
    · simp only [hP₀def, sub_self, Matrix.zero_mul, Matrix.mul_zero, Matrix.transpose_zero,
        add_zero]
    · intro x hx
      have hfix : (1 - (Y x).rangeProj) * Y x = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.rangeProj_mul_self, sub_self]
      have h0 : (1 - (Y x).rangeProj) * P₀ =
          -((1 - (Y x).rangeProj) * ((Y x - Y t) * G)) := by
        rw [Matrix.sub_mul (Y x) (Y t) G, Matrix.mul_sub,
          ← Matrix.mul_assoc (1 - (Y x).rangeProj) (Y x) G, hfix, Matrix.zero_mul, zero_sub,
          neg_neg, hG]
      have hb := norm_sub_sub_add_transpose_le (Matrix.isOrthProjMat_rangeProj (Y x)) hP₀ h0
      have hk : ‖(Y x - Y t) * G‖ ≤ ‖Y x - Y t‖ * ‖G‖ := Frobenius.norm_mul_le _ _
      have hD : ‖(Y x).rangeProj - P₀‖ ≤ specNorm G * ‖Y x - Y t‖ * ‖(1 : Matrix m m ℝ)‖ := by
        rw [hP₀def]
        refine norm_rangeProj_sub_le ht (hr x hx) ?_
        rw [hGdef]
        exact (Matrix.rangeProj_eq_mul_pinv _).symm
      have hsum : ‖(Y x - Y t) * G‖ + ‖(Y x).rangeProj - P₀‖ ≤
          (‖G‖ + specNorm G * ‖(1 : Matrix m m ℝ)‖) * ‖Y x - Y t‖ := by
        calc ‖(Y x - Y t) * G‖ + ‖(Y x).rangeProj - P₀‖
            ≤ ‖Y x - Y t‖ * ‖G‖ + specNorm G * ‖Y x - Y t‖ * ‖(1 : Matrix m m ℝ)‖ :=
              add_le_add hk hD
          _ = _ := by ring
      have hsq := pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hsum 2
      calc _ ≤ ‖(Y x - Y t) * G‖ * ‖(Y x - Y t) * G‖ +
            2 * (‖(Y x).rangeProj - P₀‖ * ‖(Y x - Y t) * G‖) +
            ‖(Y x).rangeProj - P₀‖ * ‖(Y x).rangeProj - P₀‖ := hb
        _ = (‖(Y x - Y t) * G‖ + ‖(Y x).rangeProj - P₀‖) ^ 2 := by ring
        _ ≤ ((‖G‖ + specNorm G * ‖(1 : Matrix m m ℝ)‖) * ‖Y x - Y t‖) ^ 2 := hsq
        _ = _ := mul_pow _ _ _
  have h := ((hasDerivWithinAt_const t s P₀).add hlin).add hE
  have hfun : (fun x => (Y x).rangeProj) = fun x =>
      P₀ + ((1 - P₀) * ((Y x - Y t) * G) + ((1 - P₀) * ((Y x - Y t) * G))ᵀ) +
        ((Y x).rangeProj - P₀ -
          ((1 - P₀) * ((Y x - Y t) * G) + ((1 - P₀) * ((Y x - Y t) * G))ᵀ)) := by
    funext x
    abel
  rw [hfun]
  exact h.congr_deriv (by rw [zero_add, add_zero, Matrix.mul_assoc])

/-! ### The projected equation -/

/-- **The error of the projected equation in frame speed times normal part.** Let `F` be
`L`-Lipschitz, `Y` a solution of rank `r` of `Ẏ = P(Y) F(t, Y)` and `A` a solution of
`Ȧ = F(t, A)` on `[a, b]`. With `Ẏ = P(Y) F(t, Y)`, the projectors `Π`, `Q` onto the column and
the row space of `Y`, and the Moore–Penrose inverse `Y⁺`, let `ω ≥ 0` and
`‖(1 - Π) Ẏ Y⁺‖₂² + ‖(1 - Q) Ẏᵀ (Yᵀ)⁺‖₂² ≤ ω²` on `[a, b)`. Then for every continuous
`g ≥ (L + ω) ‖A - P(Y) A‖`

  `‖A(b) - Y(b)‖ ≤ ‖A(b) - P(Y(b)) A(b)‖ + e^{L (b - a)} ‖P(Y(a)) (A(a) - Y(a))‖
      + ∫ₐᵇ e^{L (b - t)} g(t) dt`.

No differentiability or continuity of projectors or factors is assumed: the derivative of the
tangent projector along `Y` exists because the rank is `r` on all of `[a, b]`, which is part of
the notion of solution. The bound is informative when `(L + ω)` times the normal part has a
continuous majorant `g`, for instance for a field that is continuous in `t`; the normal part is
taken along the state `Y`, not at a best approximation of `A`. -/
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
        ∫ t in a..b, Real.exp (L * (b - t)) * g t) := by
  have hrT : ∀ t ∈ Icc a b, (Y t)ᵀ.rank = r := fun t ht => by
    rw [Matrix.rank_transpose]
    exact hY.2 t ht
  have hYTc : ContinuousOn (fun t => (Y t)ᵀ) (Icc a b) :=
    (Frobenius.transposeCLM : Matrix m n ℝ →L[ℝ] Matrix n m ℝ).continuous.comp_continuousOn
      hY.1.cont
  have hPuc := continuousOn_rangeProj hY.1.cont hY.2
  have hQc := continuousOn_rangeProj hYTc hrT
  have hsub : ∀ t ∈ Ico a b, Ico t b ⊆ Icc a b := fun t ht x hx =>
    ⟨ht.1.trans hx.1, hx.2.le⟩
  have hPu' : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t => (Y t).rangeProj)
      ((1 - (Y t).rangeProj) * tangentProjAt (Y t) (F t (Y t)) * (Y t).pinv +
        ((1 - (Y t).rangeProj) * tangentProjAt (Y t) (F t (Y t)) * (Y t).pinv)ᵀ) (Ici t) t :=
    fun t ht => (hasDerivWithinAt_rangeProj ((hY.1.deriv t ht).mono Ico_subset_Ici_self)
      (fun x hx => hY.2 x (hsub t ht hx)) (hY.2 t ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin
      (Ico_mem_nhdsGE ht.2)
  have hQ' : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t => (Y t)ᵀ.rangeProj)
      ((1 - (Y t)ᵀ.rangeProj) * (tangentProjAt (Y t) (F t (Y t)))ᵀ * (Y t)ᵀ.pinv +
        ((1 - (Y t)ᵀ.rangeProj) * (tangentProjAt (Y t) (F t (Y t)))ᵀ * (Y t)ᵀ.pinv)ᵀ)
      (Ici t) t :=
    fun t ht => (hasDerivWithinAt_rangeProj
      (Frobenius.hasDerivWithinAt_transpose ((hY.1.deriv t ht).mono Ico_subset_Ici_self))
      (fun x hx => hrT x (hsub t ht hx)) (hrT t ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin
      (Ico_mem_nhdsGE ht.2)
  refine norm_sub_le_of_isDLRASolution_of_rangeProj hab hL hF hY hA hPuc hPu' hQc hQ' hω0
    (fun t ht => ?_) hg hgω hg0
  exact (add_le_add
    (pow_le_pow_left₀ (specNorm_nonneg _) (specNorm_mul_add_transpose_mul_compl_le
      (Matrix.isOrthProjMat_rangeProj _)
      (mul_compl_mul_mul_eq_zero (Matrix.rangeProj_mul_rangeProj _) _ _)) 2)
    (pow_le_pow_left₀ (specNorm_nonneg _) (specNorm_compl_mul_add_transpose_mul_le
      (Matrix.isOrthProjMat_rangeProj _)
      (mul_compl_mul_mul_eq_zero (Matrix.rangeProj_mul_rangeProj _) _ _)) 2)).trans (hω t ht)

/-- For orthogonal projector matrices `Pu`, `Q` and `X` with `(1 - Pu) X (1 - Q) = 0` (a tangent
vector for the column space `Pu` and the row space `Q`):
`‖(1 - Pu) X‖² + ‖(1 - Q) Xᵀ‖² ≤ ‖X‖²`. -/
theorem norm_compl_mul_sq_add_le [DecidableEq m] [DecidableEq n] {Pu : Matrix m m ℝ}
    {Q : Matrix n n ℝ} (hPu : IsOrthProjMat Pu) (hQ : IsOrthProjMat Q) {X : Matrix m n ℝ}
    (hX : (1 - Pu) * X * (1 - Q) = 0) :
    ‖(1 - Pu) * X‖ ^ 2 + ‖(1 - Q) * Xᵀ‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  have e1 : X * (1 - Q) = Pu * X * (1 - Q) := by
    have h := hX
    rw [Matrix.sub_mul 1 Pu X, Matrix.one_mul, Matrix.sub_mul X (Pu * X) (1 - Q)] at h
    exact sub_eq_zero.1 h
  have t2 : ‖(1 - Q) * Xᵀ‖ ≤ ‖Pu * X‖ := by
    have e2 : (1 - Q) * Xᵀ = (X * (1 - Q))ᵀ := by rw [Matrix.transpose_mul, hQ.compl.symm]
    rw [e2, Frobenius.norm_transpose, e1]
    exact hQ.compl.norm_mul_le' _
  have horth : (Pu * X)ᵀ * ((1 - Pu) * X) = 0 := by
    rw [Matrix.transpose_mul, hPu.symm, Matrix.mul_assoc, ← Matrix.mul_assoc Pu (1 - Pu) X,
      Matrix.mul_sub, Matrix.mul_one, hPu.idem, sub_self, Matrix.zero_mul, Matrix.mul_zero]
  have hpyth := frob_sq_add_of_orth horth
  have hsum : Pu * X + (1 - Pu) * X = X := by
    rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
  rw [hsum] at hpyth
  have h3 := pow_le_pow_left₀ (norm_nonneg _) t2 2
  linarith

/-- **The error of the projected equation with the frame speed `‖Y⁺‖₂ ‖Ẏ - γ Y‖`.** In the
situation of `norm_sub_le_of_isDLRASolution`, a multiple of `Y` in the velocity
`Ẏ = P(Y) F(t, Y)` does not turn the frame: if `‖Y(t)⁺‖₂ ‖P(Y) F(t, Y) - γ(t) Y(t)‖ ≤ ω(t)` on
`[a, b)` for some scalars `γ(t)` (Frobenius norm of the velocity), then for every continuous
`g ≥ (L + ω) ‖A - P(Y) A‖`

  `‖A(b) - Y(b)‖ ≤ ‖A(b) - P(Y(b)) A(b)‖ + e^{L (b - a)} ‖P(Y(a)) (A(a) - Y(a))‖
      + ∫ₐᵇ e^{L (b - t)} g(t) dt`.

An instance with `L = γ = c > 0` is in `LeanDLRA/Research/TurningFrameGrowth.lean`. -/
theorem norm_sub_le_of_isDLRASolution_of_specNorm_pinv_sub_smul [DecidableEq m] [DecidableEq n]
    {r : ℕ} {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Y : ℝ → Matrix m n ℝ} {γ ω g : ℝ → ℝ}
    {L a b : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) (hF : IsLipschitzField F L)
    (hY : IsDLRASolution r F Y a b) (hA : ODESolution F A a b)
    (hω : ∀ t ∈ Ico a b,
      specNorm (Y t).pinv * ‖tangentProjAt (Y t) (F t (Y t)) - γ t • Y t‖ ≤ ω t)
    (hg : Continuous g)
    (hgω : ∀ t ∈ Ico a b, (L + ω t) * ‖A t - tangentProjAt (Y t) (A t)‖ ≤ g t)
    (hg0 : ∀ t ∈ Ico a b, 0 ≤ g t) :
    ‖A b - Y b‖ ≤ ‖A b - tangentProjAt (Y b) (A b)‖ +
      (Real.exp (L * (b - a)) * ‖tangentProjAt (Y a) (A a - Y a)‖ +
        ∫ t in a..b, Real.exp (L * (b - t)) * g t) := by
  refine norm_sub_le_of_isDLRASolution hab hL hF hY hA
    (fun t ht => (mul_nonneg (specNorm_nonneg _) (norm_nonneg _)).trans (hω t ht))
    (fun t ht => ?_) hg hgω hg0
  have hω' := hω t ht
  have hPX : tangentProjAt (Y t) (tangentProjAt (Y t) (F t (Y t)) - γ t • Y t) =
      tangentProjAt (Y t) (F t (Y t)) - γ t • Y t := by
    rw [map_sub, map_smul, (isOrthProj_tangentProjAt (Y t)).idem, tangentProjAt_self]
  have hz : (1 - (Y t).rangeProj) * Y t = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.rangeProj_mul_self, sub_self]
  have hzT : (1 - (Y t)ᵀ.rangeProj) * (Y t)ᵀ = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.rangeProj_mul_self, sub_self]
  have e1 : (1 - (Y t).rangeProj) * tangentProjAt (Y t) (F t (Y t)) =
      (1 - (Y t).rangeProj) * (tangentProjAt (Y t) (F t (Y t)) - γ t • Y t) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, hz, smul_zero, sub_zero]
  have e2 : (1 - (Y t)ᵀ.rangeProj) * (tangentProjAt (Y t) (F t (Y t)))ᵀ =
      (1 - (Y t)ᵀ.rangeProj) * (tangentProjAt (Y t) (F t (Y t)) - γ t • Y t)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.mul_sub, Matrix.mul_smul, hzT,
      smul_zero, sub_zero]
  rw [e1, e2]
  generalize tangentProjAt (Y t) (F t (Y t)) - γ t • Y t = X at hω' hPX ⊢
  have hX0 : (1 - (Y t).rangeProj) * X * (1 - (Y t)ᵀ.rangeProj) = 0 := by
    have e : (1 - (Y t).rangeProj) * X * (1 - (Y t)ᵀ.rangeProj) =
        X - ((Y t).rangeProj * X + X * (Y t)ᵀ.rangeProj -
          (Y t).rangeProj * X * (Y t)ᵀ.rangeProj) := by
      rw [Matrix.sub_mul 1 _ X, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      abel
    rw [e, ← tangentProjAt_apply, hPX, sub_self]
  have hsq := norm_compl_mul_sq_add_le (Matrix.isOrthProjMat_rangeProj (Y t))
    (Matrix.isOrthProjMat_rangeProj (Y t)ᵀ) hX0
  have p0 := specNorm_nonneg (Y t).pinv
  have hp : specNorm (Y t)ᵀ.pinv = specNorm (Y t).pinv := by
    rw [Matrix.pinv_transpose, specNorm_transpose]
  have s1 : specNorm ((1 - (Y t).rangeProj) * X * (Y t).pinv) ≤
      ‖(1 - (Y t).rangeProj) * X‖ * specNorm (Y t).pinv :=
    (specNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (specNorm_le_frob _) p0)
  have s2 : specNorm ((1 - (Y t)ᵀ.rangeProj) * Xᵀ * (Y t)ᵀ.pinv) ≤
      ‖(1 - (Y t)ᵀ.rangeProj) * Xᵀ‖ * specNorm (Y t).pinv := by
    have h := (specNorm_mul_le ((1 - (Y t)ᵀ.rangeProj) * Xᵀ) (Y t)ᵀ.pinv).trans
      (mul_le_mul_of_nonneg_right (specNorm_le_frob _) (specNorm_nonneg _))
    rwa [hp] at h
  have q1 := pow_le_pow_left₀ (specNorm_nonneg _) s1 2
  have q2 := pow_le_pow_left₀ (specNorm_nonneg _) s2 2
  have q3 := pow_le_pow_left₀ (mul_nonneg p0 (norm_nonneg X)) hω' 2
  have q4 := mul_le_mul_of_nonneg_left hsq (sq_nonneg (specNorm (Y t).pinv))
  rw [mul_pow] at q1 q2 q3
  nlinarith

/-- **The error of the projected equation with the frame speed `‖Y⁺‖₂ ‖Ẏ‖`.** In the situation of
`norm_sub_le_of_isDLRASolution`, the frame speed is at most `‖Y⁺‖₂ ‖Ẏ‖` with the Frobenius norm of
`Ẏ = P(Y) F(t, Y)`: if `‖Y(t)⁺‖₂ ‖P(Y) F(t, Y)‖ ≤ ω(t)` on `[a, b)`, then for every continuous
`g ≥ (L + ω) ‖A - P(Y) A‖`

  `‖A(b) - Y(b)‖ ≤ ‖A(b) - P(Y(b)) A(b)‖ + e^{L (b - a)} ‖P(Y(a)) (A(a) - Y(a))‖
      + ∫ₐᵇ e^{L (b - t)} g(t) dt`. -/
theorem norm_sub_le_of_isDLRASolution_of_specNorm_pinv [DecidableEq m] [DecidableEq n] {r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Y : ℝ → Matrix m n ℝ} {ω g : ℝ → ℝ} {L a b : ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hF : IsLipschitzField F L) (hY : IsDLRASolution r F Y a b)
    (hA : ODESolution F A a b)
    (hω : ∀ t ∈ Ico a b, specNorm (Y t).pinv * ‖tangentProjAt (Y t) (F t (Y t))‖ ≤ ω t)
    (hg : Continuous g)
    (hgω : ∀ t ∈ Ico a b, (L + ω t) * ‖A t - tangentProjAt (Y t) (A t)‖ ≤ g t)
    (hg0 : ∀ t ∈ Ico a b, 0 ≤ g t) :
    ‖A b - Y b‖ ≤ ‖A b - tangentProjAt (Y b) (A b)‖ +
      (Real.exp (L * (b - a)) * ‖tangentProjAt (Y a) (A a - Y a)‖ +
        ∫ t in a..b, Real.exp (L * (b - t)) * g t) := by
  refine norm_sub_le_of_isDLRASolution_of_specNorm_pinv_sub_smul (γ := fun _ => 0) hab hL hF hY
    hA (fun t ht => ?_) hg hgω hg0
  simpa using hω t ht

/-- **The error of the projected equation with the frame speed `μ / ρ`.** In the situation of
`norm_sub_le_of_isDLRASolution`, let the `r`-th singular value of `Y(t)` be at least `ρ > 0` and
`‖F(t, Y(t))‖ ≤ μ` on `[a, b)`. Then the frame speed is at most `μ / ρ` (the curvature bound
`1 / σ_r` of the manifold, [FepponLermusiaux2018, Theorem 24]): for every continuous
`g ≥ (L + μ / ρ) ‖A - P(Y) A‖`

  `‖A(b) - Y(b)‖ ≤ ‖A(b) - P(Y(b)) A(b)‖ + e^{L (b - a)} ‖P(Y(a)) (A(a) - Y(a))‖
      + ∫ₐᵇ e^{L (b - t)} g(t) dt`. -/
theorem norm_sub_le_of_isDLRASolution_of_singularValue [DecidableEq n] {r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Y : ℝ → Matrix m n ℝ} {g : ℝ → ℝ}
    {L μ ρ a b : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) (hF : IsLipschitzField F L)
    (hY : IsDLRASolution r F Y a b) (hA : ODESolution F A a b) (hρ : 0 < ρ)
    (hσ : ∀ t ∈ Ico a b, ρ ≤ (Matrix.toEuclideanLin (Y t)).singularValues (r - 1))
    (hμ : ∀ t ∈ Ico a b, ‖F t (Y t)‖ ≤ μ) (hg : Continuous g)
    (hgω : ∀ t ∈ Ico a b, (L + μ / ρ) * ‖A t - tangentProjAt (Y t) (A t)‖ ≤ g t)
    (hg0 : ∀ t ∈ Ico a b, 0 ≤ g t) :
    ‖A b - Y b‖ ≤ ‖A b - tangentProjAt (Y b) (A b)‖ +
      (Real.exp (L * (b - a)) * ‖tangentProjAt (Y a) (A a - Y a)‖ +
        ∫ t in a..b, Real.exp (L * (b - t)) * g t) := by
  classical
  refine norm_sub_le_of_isDLRASolution_of_specNorm_pinv (ω := fun _ => μ / ρ) hab hL hF hY hA
    (fun t ht => ?_) hg hgω hg0
  have h1 := specNorm_pinv_le (hY.2 t ⟨ht.1, ht.2.le⟩) hρ (hσ t ht)
  have h2 := ((isOrthProj_tangentProjAt (Y t)).norm_le (F t (Y t))).trans (hμ t ht)
  calc specNorm (Y t).pinv * ‖tangentProjAt (Y t) (F t (Y t))‖
      ≤ ρ⁻¹ * μ := mul_le_mul h1 h2 (norm_nonneg _) (inv_nonneg.2 hρ.le)
    _ = μ / ρ := by rw [div_eq_mul_inv, mul_comm]

end LeanDLRA.TurningFrameConstantRank

/-! ### The instance of rank `κ + 1` -/

namespace LeanDLRA.TurningFrameConstantRankExample

open LeanDLRA.QuasiOptimalitySpeedExample LeanDLRA.RankStatePriceExample
  LeanDLRA.ObliqueProjectorLowerBoundExample LeanDLRA.ObliqueProjectorRankLowerBoundExample
  LeanDLRA.TurningFrameFactoredExample LeanDLRA.TurningFrameConstantRank LeanDLRA.Curvature

variable {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ]
  {W : Matrix m (κ ⊕ Fin 2) ℝ} {Z : Matrix n (κ ⊕ Fin 2) ℝ}

lemma norm_involuteStateDeriv (t : ℝ) : ‖involuteStateDeriv t‖ = 1 := by
  have h : ‖involuteStateDeriv t‖ ^ 2 = 1 := by
    rw [Curvature.frob_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [involuteStateDeriv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    linear_combination Real.sin_sq_add_cos_sq t
  nlinarith [norm_nonneg (involuteStateDeriv t)]

/-- The Moore–Penrose inverse of the state `Y(t) = L(t) Rᵀ` is `R L(t)ᵀ`, of spectral norm at
most `1`. -/
lemma specNorm_pinv_turningState_le [DecidableEq m] [DecidableEq n] (hW : Wᵀ * W = 1)
    (hZ : Zᵀ * Z = 1) (t : ℝ) : specNorm (turningState W Z t).pinv ≤ 1 := by
  have e : turningState W Z t =
      turningFrame W t * (1 : Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) ℝ) * (turningCoframe Z)ᵀ := by
    rw [Matrix.mul_one]
    exact turningState_eq_mul_transpose t
  have h1 : (1 : Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) ℝ)⁻¹ = 1 := by simp
  rw [e, Matrix.pinv_mul_mul_transpose (transpose_turningFrame_mul_self hW t)
    (transpose_turningCoframe_mul_self hZ) (by simp), h1, Matrix.mul_one]
  calc specNorm (turningCoframe Z * (turningFrame W t)ᵀ)
      ≤ specNorm (turningCoframe Z) * specNorm (turningFrame W t)ᵀ := specNorm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul
        (specNorm_le_one_of_orthonormal (transpose_turningCoframe_mul_self hZ))
        (by
          rw [specNorm_transpose]
          exact specNorm_le_one_of_orthonormal (transpose_turningFrame_mul_self hW t))
        (specNorm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Non-vacuity of the bounds for solutions of constant rank, in rank `κ + 1`. Along the
states `turningState` with the data `turningData`, `‖Y⁺‖₂ ≤ 1` and `‖Ẏ‖ = 1`, so the hypotheses of
`norm_sub_le_of_isDLRASolution_of_specNorm_pinv` (and through it of
`norm_sub_le_of_isDLRASolution`) hold with `L = 0`, `ω = 1` and normal part `ε`, and the bound
reads `ε + ε T`, the statement of `TurningFrameFactoredExample.norm_turningData_sub_le`. The exact
error is `ε √(1 + T²)` (`TurningFrameFactoredExample.norm_turningData_sub`). -/
example (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) {ε T : ℝ}
    (hε : 0 ≤ ε) (hT : 0 ≤ T) : ‖turningData W Z ε T - turningState W Z T‖ ≤ ε + ε * T := by
  classical
  have h := norm_sub_le_of_isDLRASolution_of_specNorm_pinv (ω := fun _ => 1) (g := fun _ => ε)
    (L := 0) hT le_rfl (fun t x y => by simp) (isDLRASolution_turningState hW hZ ε T)
    (odeSolution_turningData ε T)
    (fun t _ => by
      rw [tangentProjAt_turningDeriv hW hZ, norm_blockEmbed hW hZ, norm_involuteStateDeriv,
        mul_one]
      exact specNorm_pinv_turningState_le hW hZ t)
    continuous_const
    (fun t _ => by rw [norm_turningData_sub_tangentProjAt hW hZ hε, zero_add, one_mul])
    (fun _ _ => hε)
  rw [norm_turningData_sub_tangentProjAt hW hZ hε, tangentProjAt_turningData_zero_sub hW hZ] at h
  simp only [zero_mul, Real.exp_zero, one_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_zero, norm_zero, zero_add] at h
  exact h.trans (le_of_eq (by ring))

/-- Non-vacuity of `norm_sub_le_of_isDLRASolution_of_singularValue` on the `2 × 2` involute family
(rank one): the retained singular value of the state `u(t) e₁ᵀ` is at least `ρ = 1`, the field
`Ȧ(t) = u⊥(t) e₁ᵀ + ε t N(t)` is bounded by `μ = 1 + ε T` on `[0, T)`, the normal part is `ε`, and
the bound reads `ε + (1 + ε T) ε T`. -/
example {ε T : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) :
    ‖involuteData ε T - involuteState T‖ ≤ ε + (1 + ε * T) * ε * T := by
  have hσ : ∀ t ∈ Ico (0 : ℝ) T,
      (1 : ℝ) ≤ (Matrix.toEuclideanLin (involuteState t)).singularValues (1 - 1) := fun t _ => by
    refine SVD.le_singularValues_of_eq_mul one_pos (rotCol_transpose_mul_self t)
      (rotCol_transpose_mul_self 0) (involuteState_eq t) fun w => ?_
    rw [Matrix.toLpLin_one]
    simp
  have hμ : ∀ t ∈ Ico (0 : ℝ) T, ‖involuteDeriv ε t‖ ≤ 1 + ε * T := fun t ht => by
    rw [involuteDeriv_eq_add_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_involuteStateDeriv, norm_smul, norm_loopNormal, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hε ht.1)]
    have h := mul_le_mul_of_nonneg_left ht.2.le hε
    linarith
  have h := norm_sub_le_of_isDLRASolution_of_singularValue (g := fun _ => (1 + ε * T) * ε)
    (L := 0) (μ := 1 + ε * T) (ρ := 1) hT le_rfl (fun t x y => by simp)
    (isDLRASolution_involuteState ε T) (odeSolution_involuteData ε T) one_pos hσ hμ
    continuous_const
    (fun t _ => by
      rw [TurningFrameUpperBoundExample.tangentProjAt_involuteState,
        TurningFrameUpperBoundExample.norm_involuteData_sub_involuteProj hε, zero_add, div_one])
    (fun _ _ => mul_nonneg (add_nonneg zero_le_one (mul_nonneg hε hT)) hε)
  simp only [TurningFrameUpperBoundExample.tangentProjAt_involuteState,
    TurningFrameUpperBoundExample.norm_involuteData_sub_involuteProj hε,
    TurningFrameUpperBoundExample.involuteProj_zero_sub, norm_zero, mul_zero, zero_mul,
    Real.exp_zero, one_mul, zero_add, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at h
  exact h.trans (le_of_eq (by ring))

end LeanDLRA.TurningFrameConstantRankExample
