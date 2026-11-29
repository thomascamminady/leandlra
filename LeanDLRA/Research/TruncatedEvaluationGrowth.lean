import LeanDLRA.Research.InformationPairBound
import LeanDLRA.Research.RankInformationUpperBound

/-!
# Error growth of a full-state method that evaluates the field at truncations

`LeanDLRA/Research/RankInformationUpperBound.lean` bounds the error of a curve `Z` with
`Ż(t) = F(t, W(t))`, `W(t)` a best approximation of rank at most `k` of `Z(t)`, by
`e^{2LT} ‖Z(0) - A(0)‖ + ∫₀ᵀ e^{2L(T-s)} L dist(A(s), M_{≤ k}) ds`. Two solutions of one
`L`-Lipschitz field separate at most by the factor `e^{LT}`. This file has an example in which the
error of such a curve grows faster than `e^{Lt}`: the factor in front of the initial error cannot
be lowered to `e^{LT}` for this method.

On `2 × 2` matrices let `E = diag(1/2, -1/4)`, `g = diag(1/2, 3/4)` and

    F(t, X) = (X₁₁ - X₂₂) E + eᵗ g,

an affine field with the Lipschitz constant `L = √10 / 4 < 1`. Then `A(t) = eᵗ diag(0, 1)` is a
solution of rank one, `Z(t) = eᵗ diag(1, 1/2)` has the best approximation `W(t) = eᵗ diag(1, 0)`
of rank one, `Ż(t) = F(t, W(t))`, and

    ‖Z(t) - A(t)‖ = eᵗ ‖Z(0) - A(0)‖,   eᵗ = e^{(4/√10) L t}.

The point `W(t)` is farther from `A(t)` than `Z(t)` is: `‖W - A‖ / ‖Z - A‖ = √(8/5)`.

## Main results

* `TruncatedEvaluationGrowthExample.isLipschitzField_growField`, `sqrt_ten_div_four_lt_one`,
  `odeSolution_growSol`, `hasDerivAt_growState`, `norm_growEval_sub_growState`,
  `norm_growState_sub_growSol`: the example.
* `TruncatedEvaluationGrowthExample.error_growth_of_truncated_evaluation`: the summary.

The same curve is an instance, with a curve different from the solution, of the two upper bounds
`InformationPairBound.norm_sub_le_exp_mul_add_integral_of_eval_ratio` (rate `2 L`) and
`InformationPairBound.norm_sub_le_exp_mul_add_integral_distLR_self` (rate `L`, with the distance
of the computed curve as weight); see the examples at the end.
-/

open Set
open scoped Matrix LeanDLRA.Frobenius

namespace LeanDLRA.TruncatedEvaluationGrowthExample

/-- The direction `E = diag(1/2, -1/4)` of the linear part of the field. -/
noncomputable def growDir : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, -1 / 4]

/-- The direction `g = diag(1/2, 3/4)` of the forcing. -/
noncomputable def growForce : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 3 / 4]

/-- The field `F(t, X) = (X₁₁ - X₂₂) E + eᵗ g`. -/
noncomputable def growField (t : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (X 0 0 - X 1 1) • growDir + Real.exp t • growForce

/-- The solution `A(t) = eᵗ diag(0, 1)`. -/
noncomputable def growSol (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.exp t • Matrix.diagonal ![0, 1]

/-- The full state `Z(t) = eᵗ diag(1, 1/2)` of the method. -/
noncomputable def growState (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.exp t • Matrix.diagonal ![1, 1 / 2]

/-- The evaluation point `W(t) = eᵗ diag(1, 0)`, the best approximation of rank one of `Z(t)`. -/
noncomputable def growEval (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.exp t • Matrix.diagonal ![1, 0]

lemma norm_sq_growDir : ‖growDir‖ ^ 2 = 5 / 16 := by
  rw [growDir, norm_sq_diagonal, Fin.sum_univ_two]
  norm_num

theorem sqrt_ten_div_four_lt_one : Real.sqrt 10 / 4 < 1 := by
  have h : Real.sqrt 10 < 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

/-- The field is Lipschitz with the constant `√10 / 4`. -/
theorem isLipschitzField_growField : IsLipschitzField growField (Real.sqrt 10 / 4) := by
  intro t X Y
  have e : growField t X - growField t Y = ((X - Y) 0 0 - (X - Y) 1 1) • growDir := by
    simp only [growField, Matrix.sub_apply]
    module
  have hs : ((X - Y) 0 0 - (X - Y) 1 1) ^ 2 ≤ 2 * ‖X - Y‖ ^ 2 := by
    rw [Frobenius.norm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    nlinarith [sq_nonneg ((X - Y) 0 0 + (X - Y) 1 1), sq_nonneg ((X - Y) 0 1),
      sq_nonneg ((X - Y) 1 0)]
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsq : ‖growField t X - growField t Y‖ ^ 2 ≤ (Real.sqrt 10 / 4 * ‖X - Y‖) ^ 2 := by
    rw [e, norm_smul, mul_pow, norm_sq_growDir, Real.norm_eq_abs, sq_abs, mul_pow, div_pow, h10]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (by positivity) (norm_nonneg _)) two_ne_zero).1 hsq

lemma hasDerivAt_exp_smul (C : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp s • C) (Real.exp t • C) t :=
  (Real.hasDerivAt_exp t).smul_const C

lemma growField_growSol (t : ℝ) :
    growField t (growSol t) = Real.exp t • Matrix.diagonal ![0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [growField, growSol, growDir, growForce]
  ring

lemma growField_growEval (t : ℝ) :
    growField t (growEval t) = Real.exp t • Matrix.diagonal ![1, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [growField, growEval, growDir, growForce] <;> ring

/-- `A` solves `y' = F(t, y)` on every interval. -/
theorem odeSolution_growSol (T : ℝ) : ODESolution growField growSol 0 T where
  cont := fun t _ => (hasDerivAt_exp_smul _ t).continuousAt.continuousWithinAt
  deriv t _ := by
    rw [growField_growSol]
    exact (hasDerivAt_exp_smul _ t).hasDerivWithinAt

/-- The solution has rank at most one at all times. -/
theorem rank_growSol (t : ℝ) : (growSol t).rank ≤ 1 := by
  have e : growSol t = Matrix.vecMulVec ![0, Real.exp t] ![0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [growSol, Matrix.vecMulVec_apply]
  rw [e]
  exact Matrix.rank_vecMulVec_le _ _

/-- The evaluation point has rank at most one. -/
theorem rank_growEval (t : ℝ) : (growEval t).rank ≤ 1 := by
  have e : growEval t = Matrix.vecMulVec ![Real.exp t, 0] ![1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [growEval, Matrix.vecMulVec_apply]
  rw [e]
  exact Matrix.rank_vecMulVec_le _ _

/-- The state moves with the field value at the evaluation point: `Ż(t) = F(t, W(t))`. -/
theorem hasDerivAt_growState (t : ℝ) :
    HasDerivAt growState (growField t (growEval t)) t := by
  rw [growField_growEval]
  exact hasDerivAt_exp_smul _ t

/-- The evaluation point is a best approximation of rank one of the state. -/
theorem norm_growEval_sub_growState (t : ℝ) :
    ‖growEval t - growState t‖ = distLR 1 (growState t) := by
  have hpos := Real.exp_pos t
  have e1 : growState t = Matrix.diagonal ![Real.exp t, Real.exp t / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [growState]
    ring
  have e2 : growEval t - growState t = (Real.exp t / 2) • Matrix.diagonal ![0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [growState, growEval]
    ring
  have hn : ‖(Matrix.diagonal ![0, -1] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    have h : ‖(Matrix.diagonal ![0, -1] : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 1 := by
      rw [norm_sq_diagonal, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg (Matrix.diagonal ![0, -1] : Matrix (Fin 2) (Fin 2) ℝ)]
  rw [e2, norm_smul, hn, mul_one, Real.norm_of_nonneg (by positivity), e1,
    InformationLowerBoundExample.distLR_one_diagonal (by positivity) (by linarith)]

lemma growState_sub_growSol (t : ℝ) :
    growState t - growSol t = Real.exp t • (growState 0 - growSol 0) := by
  simp only [growState, growSol, Real.exp_zero, one_smul, smul_sub]

/-- The error is `eᵗ` times the initial error. -/
theorem norm_growState_sub_growSol (t : ℝ) :
    ‖growState t - growSol t‖ = Real.exp t * ‖growState 0 - growSol 0‖ := by
  rw [growState_sub_growSol, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le]

/-- The squared initial error is `5/4`. -/
theorem norm_sq_growState_sub_growSol_zero : ‖growState 0 - growSol 0‖ ^ 2 = 5 / 4 := by
  have e : growState 0 - growSol 0 = Matrix.diagonal ![1, -1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [growState, growSol]
    norm_num
  rw [e, norm_sq_diagonal, Fin.sum_univ_two]
  norm_num

/-- **Error growth faster than the Lipschitz rate.** The field `F` has the Lipschitz constant
`L = √10 / 4 < 1`; `A` is a solution of rank at most one; the curve `Z` has the velocity
`F(t, W(t))` at a best approximation `W(t)` of rank at most one of `Z(t)`; and the error
`‖Z(t) - A(t)‖` is `eᵗ` times the positive initial error, so it grows with the rate
`1 = (4/√10) L > L`. -/
theorem error_growth_of_truncated_evaluation (T : ℝ) :
    IsLipschitzField growField (Real.sqrt 10 / 4) ∧ Real.sqrt 10 / 4 < 1 ∧
      ODESolution growField growSol 0 T ∧ (∀ t, (growSol t).rank ≤ 1) ∧
      (∀ t, HasDerivAt growState (growField t (growEval t)) t) ∧
      (∀ t, (growEval t).rank ≤ 1 ∧ ‖growEval t - growState t‖ = distLR 1 (growState t)) ∧
      (∀ t, ‖growState t - growSol t‖ = Real.exp t * ‖growState 0 - growSol 0‖) ∧
      0 < ‖growState 0 - growSol 0‖ := by
  refine ⟨isLipschitzField_growField, sqrt_ten_div_four_lt_one, odeSolution_growSol T,
    rank_growSol, hasDerivAt_growState,
    fun t => ⟨rank_growEval t, norm_growEval_sub_growState t⟩, norm_growState_sub_growSol, ?_⟩
  have h := norm_sq_growState_sub_growSol_zero
  have h0 := norm_nonneg (growState 0 - growSol 0)
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1] at h
    norm_num at h
  · exact h1

/-- The bound for evaluation points within the factor `ρ = 2` of the distances, for the curve
`Z ≠ A` of this file: `k = 1`, `L = √10 / 4`, `η = 0`, `T = 1`, evaluation points `W(t)` the best
approximations of rank one. The left side is `e ‖Z(0) - A(0)‖ > 0`. -/
example : ‖growState 1 - growSol 1‖ ≤
    Real.exp (2 * (Real.sqrt 10 / 4) * 1) * ‖growState 0 - growSol 0‖ +
      ∫ s in (0 : ℝ)..1, Real.exp (2 * (Real.sqrt 10 / 4) * (1 - s)) *
        ((1 + 2) * (Real.sqrt 10 / 4) * distLR 1 (growSol s) + 0) :=
  InformationPairBound.norm_sub_le_exp_mul_add_integral_of_eval_ratio (W := growEval)
    (Z' := fun t => growField t (growEval t)) isLipschitzField_growField (by positivity)
    zero_le_two (odeSolution_growSol 1)
    (fun t _ => (hasDerivAt_growState t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_growState t).hasDerivWithinAt)
    (fun t _ => by rw [sub_self, norm_zero])
    (fun t _ Y hY => by
      have h := RankInformationUpperBound.norm_sub_le_distLR_add_two_mul (A := Y)
        (norm_growEval_sub_growState t)
      rwa [distLR_eq_zero_of_rank_le hY, zero_add] at h) zero_le_one

/-- The bound in terms of the distance of the computed curve, for the curve `Z ≠ A` of this file:
`k = 1`, `L = √10 / 4`, `η = 0`, `T = 1`. The velocity `F(t, W(t))` differs from `F(t, Z(t))` by
at most `L ‖W(t) - Z(t)‖ = L dist(Z(t), M_{≤ 1})`. -/
example : ‖growState 1 - growSol 1‖ ≤
    Real.exp (Real.sqrt 10 / 4 * 1) * ‖growState 0 - growSol 0‖ +
      ∫ s in (0 : ℝ)..1, Real.exp (Real.sqrt 10 / 4 * (1 - s)) *
        (Real.sqrt 10 / 4 * distLR 1 (growState s) + 0) :=
  InformationPairBound.norm_sub_le_exp_mul_add_integral_distLR_self
    (Z' := fun t => growField t (growEval t)) isLipschitzField_growField (odeSolution_growSol 1)
    (fun t _ => (hasDerivAt_growState t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_growState t).hasDerivWithinAt)
    (fun t _ => by
      rw [add_zero, ← norm_growEval_sub_growState t]
      exact isLipschitzField_growField t (growEval t) (growState t)) zero_le_one

end LeanDLRA.TruncatedEvaluationGrowthExample
