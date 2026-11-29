import LeanDLRA.FixedRank.TangentSpace.Curvature
import LeanDLRA.Matrix.LowRankDistance
import LeanDLRA.Research.DataDrivenErrorRecursion

/-!
# Truncation after every increment as a Galerkin recursion with tangent projectors

Data `A 0, A 1, …` in `ℝ^{m × n}` of which a method sees only the increments `A (j + 1) - A j`
(a right-hand side that does not depend on the state). The method of this file keeps a state
`Y j` of rank at most `r` and takes as `Y (j + 1)` a best approximation of rank at most `r` of
`Y j + (A (j + 1) - A j)`. The residual of a best approximation is orthogonal to the tangent
space at it (`tangentProjAt_sub_eq_zero_of_forall_norm_sub_le`), so

    Y (j + 1) = P(Y (j + 1)) (Y j + (A (j + 1) - A j)),

with `P(Y)` the orthogonal projector onto the tangent space at `Y`: the method is an instance of
the data-driven Galerkin recursion of `LeanDLRA.DataDriven` with the projectors
`Π j = P(Y j)`. The statements of that file then give, with `D j = A j - Y j`,

    ‖D N‖² + ∑_{j < N} ‖D j - P(Y (j + 1)) (D j)‖²
      = ‖D 0‖² + ∑_{j < N} ‖A (j + 1) - P(Y (j + 1)) A (j + 1)‖².

The squared error grows at most by the squared normal parts of the data at the states, and by
exactly these if every error is tangent at the next state. If the normal parts are at most `ε`,
the error after `N` steps is at most `√(‖D 0‖² + N ε²)`, whatever the path of the states.

For truncation at a tolerance `ϑ` instead of at a fixed rank, `LeanDLRA.DynamicRecompression`
bounds the error by the initial error plus `k ϑ` and shows that this is attained
(`DynamicRecompression.norm_sub_le_add_mul_of_stepTruncation`,
`DynamicRecompression.norm_sub_eq_mul_of_stepTruncation`): there the local truncation errors add
linearly; here the terms are the normal parts of the data at the states, and they add in squares.

## Main results

* `TruncatedIncrementEnergy.eq_tangentProjAt_add_sub`: the step is a Galerkin step.
* `TruncatedIncrementEnergy.norm_sub_sq_add_sum_eq`: the energy identity.
* `TruncatedIncrementEnergy.norm_sub_sq_le_add_sum`, `norm_sub_sq_le_add_mul`: the bounds.
* `TruncatedIncrementEnergy.norm_sub_sq_eq_add_sum_of_tangent`: equality for tangent errors.
* `TruncatedIncrementEnergy.exists_run_norm_sub_sq_le_add_sum`: for all data and every start
  such a run exists (a best approximation exists at every step), with the bound.
-/

open scoped RealInnerProductSpace Matrix LeanDLRA.Frobenius

namespace LeanDLRA.TruncatedIncrementEnergy

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **The step is a Galerkin step.** If `Y (j + 1)` has rank at most `r` and is a best
approximation of rank at most `r` of `Y j + (A (j + 1) - A j)`, then it is the orthogonal
projection of this matrix onto the tangent space at `Y (j + 1)`: the hypothesis of the
recursion of `LeanDLRA.DataDriven` with `Π j = P(Y j)`. -/
theorem eq_tangentProjAt_add_sub {r : ℕ} {A Y : ℕ → Matrix m n ℝ}
    (hr : ∀ j, (Y (j + 1)).rank ≤ r)
    (hbest : ∀ j, ∀ Z : Matrix m n ℝ, Z.rank ≤ r →
      ‖Y j + (A (j + 1) - A j) - Y (j + 1)‖ ≤ ‖Y j + (A (j + 1) - A j) - Z‖) (j : ℕ) :
    Y (j + 1) = tangentProjAt (Y (j + 1)) (Y j + (A (j + 1) - A j)) := by
  have h := tangentProjAt_sub_eq_zero_of_forall_norm_sub_le (hr j) (hbest j)
  rw [map_sub, tangentProjAt_self, sub_eq_zero] at h
  exact h.symm

/-- **Energy identity for truncation after every increment.** Let `Y (j + 1)` have rank at most
`r` and be a best approximation of rank at most `r` of `Y j + (A (j + 1) - A j)`. Then, with
`D j = A j - Y j` and `P(Y)` the orthogonal projector onto the tangent space at `Y`,

    ‖D N‖² + ∑_{j < N} ‖D j - P(Y (j + 1)) (D j)‖²
      = ‖D 0‖² + ∑_{j < N} ‖A (j + 1) - P(Y (j + 1)) A (j + 1)‖².

The left sum is what is lost: the parts of the errors that are normal at the next state. -/
theorem norm_sub_sq_add_sum_eq {r : ℕ} {A Y : ℕ → Matrix m n ℝ}
    (hr : ∀ j, (Y (j + 1)).rank ≤ r)
    (hbest : ∀ j, ∀ Z : Matrix m n ℝ, Z.rank ≤ r →
      ‖Y j + (A (j + 1) - A j) - Y (j + 1)‖ ≤ ‖Y j + (A (j + 1) - A j) - Z‖) (N : ℕ) :
    ‖A N - Y N‖ ^ 2 +
        ∑ j ∈ Finset.range N, ‖A j - Y j - tangentProjAt (Y (j + 1)) (A j - Y j)‖ ^ 2 =
      ‖A 0 - Y 0‖ ^ 2 +
        ∑ j ∈ Finset.range N, ‖A (j + 1) - tangentProjAt (Y (j + 1)) (A (j + 1))‖ ^ 2 := by
  have h := DataDriven.norm_sq_err_add_sum (Pg := fun k => tangentProjAt (Y k))
    (fun k => isOrthProj_tangentProjAt (Y k))
    (fun j => eq_tangentProjAt_add_sub hr hbest j) N
  simpa [DataDriven.subErr] using h

/-- **Truncation after every increment: the squared error grows by the squared normal parts.**
In the situation of `norm_sub_sq_add_sum_eq`,

    ‖A N - Y N‖² ≤ ‖A 0 - Y 0‖² + ∑_{j < N} ‖A (j + 1) - P(Y (j + 1)) A (j + 1)‖².

No assumption is made on the data. This is `DataDriven.norm_sq_err_le` for the projectors
`P(Y j)`. -/
theorem norm_sub_sq_le_add_sum {r : ℕ} {A Y : ℕ → Matrix m n ℝ}
    (hr : ∀ j, (Y (j + 1)).rank ≤ r)
    (hbest : ∀ j, ∀ Z : Matrix m n ℝ, Z.rank ≤ r →
      ‖Y j + (A (j + 1) - A j) - Y (j + 1)‖ ≤ ‖Y j + (A (j + 1) - A j) - Z‖) (N : ℕ) :
    ‖A N - Y N‖ ^ 2 ≤ ‖A 0 - Y 0‖ ^ 2 +
      ∑ j ∈ Finset.range N, ‖A (j + 1) - tangentProjAt (Y (j + 1)) (A (j + 1))‖ ^ 2 := by
  have h := DataDriven.norm_sq_err_le (Pg := fun k => tangentProjAt (Y k))
    (fun k => isOrthProj_tangentProjAt (Y k))
    (fun j => eq_tangentProjAt_add_sub hr hbest j) N
  simpa [DataDriven.subErr] using h

/-- **Equality for tangent errors.** In the situation of `norm_sub_sq_add_sum_eq`, if every
error `A j - Y j`, `j < N`, lies in the tangent space at the next state `Y (j + 1)`, nothing is
lost: `‖A N - Y N‖² = ‖A 0 - Y 0‖² + ∑_{j < N} ‖A (j + 1) - P(Y (j + 1)) A (j + 1)‖²`. -/
theorem norm_sub_sq_eq_add_sum_of_tangent {r : ℕ} {A Y : ℕ → Matrix m n ℝ}
    (hr : ∀ j, (Y (j + 1)).rank ≤ r)
    (hbest : ∀ j, ∀ Z : Matrix m n ℝ, Z.rank ≤ r →
      ‖Y j + (A (j + 1) - A j) - Y (j + 1)‖ ≤ ‖Y j + (A (j + 1) - A j) - Z‖) {N : ℕ}
    (htan : ∀ j < N, tangentProjAt (Y (j + 1)) (A j - Y j) = A j - Y j) :
    ‖A N - Y N‖ ^ 2 = ‖A 0 - Y 0‖ ^ 2 +
      ∑ j ∈ Finset.range N, ‖A (j + 1) - tangentProjAt (Y (j + 1)) (A (j + 1))‖ ^ 2 := by
  have h := norm_sub_sq_add_sum_eq hr hbest N
  have h0 : ∑ j ∈ Finset.range N,
      ‖A j - Y j - tangentProjAt (Y (j + 1)) (A j - Y j)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [htan j (Finset.mem_range.1 hj), sub_self, norm_zero]
      norm_num
  rw [h0, add_zero] at h
  exact h

/-- **Normal parts at most `ε`: error at most `√(‖D 0‖² + N ε²)`.** In the situation of
`norm_sub_sq_le_add_sum`, if the normal parts `‖A j - P(Y j) A j‖` of the data at the states are
at most `ε` for `1 ≤ j ≤ N`, then `‖A N - Y N‖² ≤ ‖A 0 - Y 0‖² + N ε²`: the bound depends on
the number of steps and not on the path of the states. -/
theorem norm_sub_sq_le_add_mul {r N : ℕ} {A Y : ℕ → Matrix m n ℝ} {ε : ℝ}
    (hr : ∀ j, (Y (j + 1)).rank ≤ r)
    (hbest : ∀ j, ∀ Z : Matrix m n ℝ, Z.rank ≤ r →
      ‖Y j + (A (j + 1) - A j) - Y (j + 1)‖ ≤ ‖Y j + (A (j + 1) - A j) - Z‖)
    (hε : ∀ j < N, ‖A (j + 1) - tangentProjAt (Y (j + 1)) (A (j + 1))‖ ≤ ε) :
    ‖A N - Y N‖ ^ 2 ≤ ‖A 0 - Y 0‖ ^ 2 + N * ε ^ 2 := by
  have h1 := norm_sub_sq_le_add_sum hr hbest N
  have h2 : ∑ j ∈ Finset.range N, ‖A (j + 1) - tangentProjAt (Y (j + 1)) (A (j + 1))‖ ^ 2 ≤
      ∑ _j ∈ Finset.range N, ε ^ 2 :=
    Finset.sum_le_sum fun j hj =>
      pow_le_pow_left₀ (norm_nonneg _) (hε j (Finset.mem_range.1 hj)) 2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  linarith

/-- **A run of the method exists for all data and every start.** For every sequence of data
`A 0, A 1, …`, every rank `r` and every start `Y₀` there is a sequence of states with
`Y 0 = Y₀` such that `Y (j + 1)` has rank at most `r` and is a best approximation of rank at
most `r` of `Y j + (A (j + 1) - A j)` for every `j` (a best approximation exists,
`exists_best_approx`); the bound of `norm_sub_sq_le_add_sum` holds along it for every number of
steps. The hypotheses of the theorems of this file can therefore be met on all data. The normal
parts in the bound are those of the data at the states of the run. -/
theorem exists_run_norm_sub_sq_le_add_sum (r : ℕ) (A : ℕ → Matrix m n ℝ) (Y₀ : Matrix m n ℝ) :
    ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧ (∀ j : ℕ, (Y (j + 1)).rank ≤ r) ∧
      (∀ j : ℕ, ∀ Z : Matrix m n ℝ, Z.rank ≤ r →
        ‖Y j + (A (j + 1) - A j) - Y (j + 1)‖ ≤ ‖Y j + (A (j + 1) - A j) - Z‖) ∧
      ∀ N : ℕ, ‖A N - Y N‖ ^ 2 ≤ ‖A 0 - Y 0‖ ^ 2 +
        ∑ j ∈ Finset.range N, ‖A (j + 1) - tangentProjAt (Y (j + 1)) (A (j + 1))‖ ^ 2 := by
  choose T hTr hTd using fun X : Matrix m n ℝ => exists_best_approx r X
  obtain ⟨Y, hY0, hY⟩ : ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧
      ∀ j : ℕ, Y (j + 1) = T (Y j + (A (j + 1) - A j)) :=
    ⟨fun j => Nat.rec Y₀ (fun k Yk => T (Yk + (A (k + 1) - A k))) j, rfl, fun _ => rfl⟩
  have hr : ∀ j : ℕ, (Y (j + 1)).rank ≤ r := fun j => by
    rw [hY]
    exact hTr _
  have hb : ∀ j : ℕ, ∀ Z : Matrix m n ℝ, Z.rank ≤ r →
      ‖Y j + (A (j + 1) - A j) - Y (j + 1)‖ ≤ ‖Y j + (A (j + 1) - A j) - Z‖ := fun j Z hZ => by
    rw [hY, hTd]
    exact distLR_le_norm_sub hZ
  exact ⟨Y, hY0, hr, hb, fun N => norm_sub_sq_le_add_sum hr hb N⟩

/-- Non-vacuity of `norm_sub_sq_le_add_mul` on data with nonzero increments: for all data of
norm at most `ε` after the start and every start `Y₀`, a run of the method exists and its error
after `N` steps satisfies `‖A N - Y N‖² ≤ ‖A 0 - Y₀‖² + N ε²` (the normal part of `A j` at any
state is at most `‖A j‖`, `IsOrthProj.norm_sub_le`). -/
example (r : ℕ) (A : ℕ → Matrix m n ℝ) (Y₀ : Matrix m n ℝ) {ε : ℝ}
    (hA : ∀ j : ℕ, ‖A (j + 1)‖ ≤ ε) :
    ∃ Y : ℕ → Matrix m n ℝ, Y 0 = Y₀ ∧ (∀ j : ℕ, (Y (j + 1)).rank ≤ r) ∧
      ∀ N : ℕ, ‖A N - Y N‖ ^ 2 ≤ ‖A 0 - Y₀‖ ^ 2 + N * ε ^ 2 := by
  obtain ⟨Y, hY0, hr, hb, -⟩ := exists_run_norm_sub_sq_le_add_sum r A Y₀
  refine ⟨Y, hY0, hr, fun N => ?_⟩
  have h := norm_sub_sq_le_add_mul (N := N) (ε := ε) hr hb
    (fun j _ => ((isOrthProj_tangentProjAt (Y (j + 1))).norm_sub_le _).trans (hA j))
  rwa [hY0] at h

/-- Non-vacuity of `norm_sub_sq_eq_add_sum_of_tangent` with a nonzero error: constant data
`2 Y₀` and the constant state `Y₀` of rank at most `r` (zero increments, the state is its own
best approximation). The error `Y₀` is tangent at the state, and the equality holds along the
run (with zero normal parts; the next example has a nonzero one). -/
example {r : ℕ} (Y₀ : Matrix m n ℝ) (h : Y₀.rank ≤ r) (N : ℕ) :
    ‖(2 : ℝ) • Y₀ - Y₀‖ ^ 2 = ‖(2 : ℝ) • Y₀ - Y₀‖ ^ 2 +
      ∑ _j ∈ Finset.range N, ‖(2 : ℝ) • Y₀ - tangentProjAt Y₀ ((2 : ℝ) • Y₀)‖ ^ 2 :=
  norm_sub_sq_eq_add_sum_of_tangent (A := fun _ => (2 : ℝ) • Y₀) (Y := fun _ => Y₀) (N := N)
    (fun _ => h) (fun _ Z _ => by simp)
    (fun _ _ => by rw [map_sub, map_smul, tangentProjAt_self])

/-- Non-vacuity of `norm_sub_sq_eq_add_sum_of_tangent` with a nonzero normal part: `2 × 2`
matrices, rank one, the constant state `Y₀ = diag(1, 0)` and the data `A j = diag(2, j ρ)` with
`0 ≤ ρ ≤ 1`. Every increment is `diag(0, ρ)`, and `Y₀` is a best approximation of rank at most
one of `Y₀ + diag(0, ρ) = diag(1, ρ)` (`le_distLR_diagonal`). The error `A 0 - Y₀ = Y₀` is
tangent at the state, so the equality holds for one step; it reads `1 + ρ² = 1 + ‖·‖²` and gives
the squared normal part of `A 1` at the state, which is `ρ²`. -/
example {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ‖Matrix.diagonal ![(2 : ℝ), ρ] -
        tangentProjAt (Matrix.diagonal ![(1 : ℝ), 0]) (Matrix.diagonal ![(2 : ℝ), ρ])‖ ^ 2 =
      ρ ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      ∀ j : ℕ, A j = Matrix.diagonal ![(2 : ℝ), (j : ℝ) * ρ] := ⟨_, fun _ => rfl⟩
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀ : Matrix (Fin 2) (Fin 2) ℝ, Y₀ = Matrix.diagonal ![(1 : ℝ), 0] :=
    ⟨_, rfl⟩
  have hd : ∀ a b c d : ℝ, (Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ) -
      Matrix.diagonal ![c, d] = Matrix.diagonal ![a - c, b - d] := fun a b c d => by
    ext i k
    fin_cases i <;> fin_cases k <;> simp
  have hn : ∀ a b : ℝ, ‖(Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 =
      a ^ 2 + b ^ 2 := fun a b => by
    rw [norm_sq_diagonal, Fin.sum_univ_two]
    simp
  have hr : Y₀.rank ≤ 1 := by
    have h : Y₀ = Matrix.vecMulVec ![(1 : ℝ), 0] ![(1 : ℝ), 0] := by
      rw [hY₀]
      ext i k
      fin_cases i <;> fin_cases k <;> simp [Matrix.vecMulVec]
    rw [h]
    exact Matrix.rank_vecMulVec_le _ _
  have hstep : ∀ j : ℕ, Y₀ + (A (j + 1) - A j) = Matrix.diagonal ![(1 : ℝ), ρ] := fun j => by
    have hc : ((j + 1 : ℕ) : ℝ) * ρ - (j : ℝ) * ρ = ρ := by
      push_cast
      ring
    rw [hA, hA, hY₀, hd, hc, Matrix.diagonal_add]
    congr 1
    ext i
    fin_cases i <;> simp
  have h00 : A 0 - Y₀ = Y₀ := by
    rw [hA, hY₀, hd]
    norm_num
  have h01 : A 1 = Matrix.diagonal ![(2 : ℝ), ρ] := by
    rw [hA]
    norm_num
  have hbest : ∀ j : ℕ, ∀ Z : Matrix (Fin 2) (Fin 2) ℝ, Z.rank ≤ 1 →
      ‖Y₀ + (A (j + 1) - A j) - Y₀‖ ≤ ‖Y₀ + (A (j + 1) - A j) - Z‖ := fun j Z hZ => by
    rw [hstep]
    have hl : ‖Matrix.diagonal ![(1 : ℝ), ρ] - Y₀‖ ≤ ρ := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).mp ?_
      rw [hY₀, hd, hn]
      norm_num
    have h := le_distLR_diagonal (d := ![(1 : ℝ), ρ]) (c := ρ) h0
      (fun i => by fin_cases i <;> simp [abs_of_nonneg h0, h1]) (r := 1) (by simp)
    exact hl.trans (h.trans (distLR_le_norm_sub hZ))
  have h := norm_sub_sq_eq_add_sum_of_tangent (r := 1) (A := A) (Y := fun _ => Y₀) (N := 1)
    (fun _ => hr) hbest (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [h00, tangentProjAt_self])
  simp only [Finset.sum_range_one, zero_add] at h
  rw [h00, h01, hY₀, hd, hn, hn] at h
  rw [← hY₀] at h ⊢
  linarith

end LeanDLRA.TruncatedIncrementEnergy
