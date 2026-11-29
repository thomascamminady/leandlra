import LeanDLRA.Integrators.Exactness
import LeanDLRA.Research.ObliqueProjectorLowerBound

/-!
# One-step integrators on a turning frame: error `ε N h` after `N` steps of angle `h`

This file is about `2 × 2` matrices, rank one, and data given by a sequence `A 0, A 1, …` of which
a one-step method sees only the increments `A (j + 1) - A j` (a right-hand side that does not
depend on the state). It is the discrete counterpart of
`LeanDLRA/Research/ObliqueProjectorLowerBound.lean`, with the same circle of states
`Y(θ) = u(θ) e₁ᵀ`, unit normal `N(θ) = u⊥(θ) e₂ᵀ` and tangent direction `B(θ) = u(θ) e₂ᵀ`.

For a step angle `h` and a number `f` the data are

    A j = Y(j h) + β_j B(j h) + ε N(j h),
    β_0 = 0,   β_{j+1} = cos h β_j + ε sin h + f μ_j,   μ_j = ε (1 - cos h) + β_j sin h,

so that `A (j + 1) - A j = Y((j + 1) h) - Y(j h) + μ_j (N((j + 1) h) + f B((j + 1) h))`. The
error `A j - Y(j h)` has the normal component `ε` and the tangential component `β_j`, and
`A j - (Y + β_j B)(j h) = ε N(j h)` with `Y + β_j B` of rank at most one, so the data stay within
`ε` of the matrices of rank at most one.

* `f = tan h`: the increment is `Y((j + 1) h) - Y(j h) + (μ_j / cos h) N(j h)`, along the normal
  at the old state. Such an increment moves the fixed-rank basis update and Galerkin integrator
  from `Y(j h)` to `Y((j + 1) h)` (`isBUGIncrementStep_of_sub`), and it moves the
  projector-splitting integrator on the transposed data from `Y(j h)ᵀ` to `Y((j + 1) h)ᵀ`
  (`isKSLIncrementStep_transpose_of_sub`). Here `β_{j+1} = (β_j + ε sin h) / cos h`, hence
  `(1 - cos h) β_j = ε sin h ((cos h)⁻¹ ^ j - 1)` and `β_j ≥ ε j h` for `0 < h < π / 2`: after `N`
  steps the state has turned by the angle `N h` and the error is at least `ε N h`, for every
  step angle below `π / 2`.
* `f = 0`: the increment is along the normal at the new state. It moves the projector-splitting
  integrator (order K, S, L) from `Y(j h)` to `Y((j + 1) h)` (`isKSLIncrementStep_of_sub`). Here
  `(1 - cos h) β_j = ε sin h (1 - cos h ^ j)`: on these data the error stays below
  `ε (1 + 2 sin h / (1 - cos h))` for all `j`, and it is `ε j h` only up to terms of the order
  `ε (j h)² h`.

The integrators are the predicates `Exactness.IsBUGIncrementStep` and
`Exactness.IsKSLIncrementStep` of `LeanDLRA/Integrators/Exactness.lean` with the factors
`U_j = u(j h)`, `S_j = 1`, `V_j = e₁` (transposed: `U_j = e₁`, `V_j = u(j h)`).
The statements say that these predicates hold with the given factors; that a step computed by
orthogonalisation returns these factors (up to signs) is not part of this file. The number `ε`
is the normal component of the error at the state of the run; the distance of `A j` to the
matrices of rank at most one is at most `ε` and can be smaller. The data depend on the step
angle and on which of the two normals the method cannot see.

## Main results

* `DiscreteTurningLowerBound.exists_data_mul_le_norm_sub`: every one-step map `Φ` with
  `Φ(Y(θ), Y(θ + h) - Y(θ) + ν N(θ)) = Y(θ + h)` has data with normal component `ε`, distance at
  most `ε` to rank one, and error at least `ε j h` after `j` steps.
* `DiscreteTurningLowerBound.exists_bug_run_mul_le_norm_sub`,
  `DiscreteTurningLowerBound.exists_ksl_run_mul_le_norm_sub`: the same for the basis update and
  Galerkin integrator and for the projector-splitting integrator (row space turning).
* `DiscreteTurningLowerBound.exists_ksl_run_tanErr_eq`: the projector-splitting integrator with
  the column space turning, where the tangential error on these data is
  `ε sin h (1 - cos h ^ j) / (1 - cos h)`.
-/

open Real
open scoped RealInnerProductSpace Matrix LeanDLRA.Frobenius

namespace LeanDLRA.DiscreteTurningLowerBoundExample

open LeanDLRA.RankStatePriceExample LeanDLRA.ObliqueProjectorLowerBoundExample
  LeanDLRA.QuasiOptimalitySpeedExample

/-! ### The data -/

/-- The tangential error `β_j` of the data: `β_0 = 0` and
`β_{j+1} = cos h β_j + ε sin h + f (ε (1 - cos h) + β_j sin h)`. -/
noncomputable def stepTanErr (f ε h : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => cos h * stepTanErr f ε h j + ε * sin h +
      f * (ε * (1 - cos h) + stepTanErr f ε h j * sin h)

/-- The data `A j = Y(j h) + β_j B(j h) + ε N(j h)`. -/
noncomputable def stepData (f ε h : ℝ) (j : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  involuteState (j * h) + stepTanErr f ε h j • loopSide (j * h) + ε • loopNormal (j * h)

lemma stepTanErr_zero (f ε h : ℝ) : stepTanErr f ε h 0 = 0 := rfl

lemma stepTanErr_succ (f ε h : ℝ) (j : ℕ) :
    stepTanErr f ε h (j + 1) = cos h * stepTanErr f ε h j + ε * sin h +
      f * (ε * (1 - cos h) + stepTanErr f ε h j * sin h) := rfl

/-- The frame at the angle `φ + h` against the frame at `φ`. -/
lemma frame_add_sub (φ h β ε f : ℝ) :
    involuteState (φ + h) +
        (cos h * β + ε * sin h + f * (ε * (1 - cos h) + β * sin h)) • loopSide (φ + h) +
        ε • loopNormal (φ + h) - (involuteState φ + β • loopSide φ + ε • loopNormal φ) =
      involuteState (φ + h) - involuteState φ +
        (ε * (1 - cos h) + β * sin h) • (loopNormal (φ + h) + f • loopSide (φ + h)) := by
  have hc : cos φ = cos (φ + h) * cos h + sin (φ + h) * sin h := by
    have := cos_sub (φ + h) h
    rwa [add_sub_cancel_right] at this
  have hs : sin φ = sin (φ + h) * cos h - cos (φ + h) * sin h := by
    have := sin_sub (φ + h) h
    rwa [add_sub_cancel_right] at this
  ext i k
  fin_cases i <;> fin_cases k <;> simp [involuteState, loopSide, loopNormal, hc, hs] <;> ring

/-- The increment of the data: the increment of the state plus a multiple of
`N((j + 1) h) + f B((j + 1) h)`. -/
lemma stepData_succ_sub (f ε h : ℝ) (j : ℕ) :
    stepData f ε h (j + 1) - stepData f ε h j =
      involuteState ((j + 1 : ℕ) * h) - involuteState (j * h) +
        (ε * (1 - cos h) + stepTanErr f ε h j * sin h) •
          (loopNormal ((j + 1 : ℕ) * h) + f • loopSide ((j + 1 : ℕ) * h)) := by
  have e : ((j + 1 : ℕ) : ℝ) * h = j * h + h := by push_cast; ring
  rw [stepData, stepData, stepTanErr_succ, e]
  exact frame_add_sub (j * h) h _ ε f

lemma stepData_sub (f ε h : ℝ) (j : ℕ) :
    stepData f ε h j - involuteState (j * h) =
      stepTanErr f ε h j • loopSide (j * h) + ε • loopNormal (j * h) := by
  rw [stepData]
  abel

lemma stepData_zero_sub (f ε h : ℝ) :
    stepData f ε h 0 - involuteState 0 = ε • loopNormal 0 := by
  simp [stepData, stepTanErr_zero]

/-- The normal component of the error is `ε` at every step. -/
lemma inner_loopNormal_stepData_sub (f ε h : ℝ) (j : ℕ) :
    ⟪loopNormal (j * h), stepData f ε h j - involuteState (j * h)⟫ = ε := by
  rw [stepData_sub, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_loopNormal_loopSide, inner_loopNormal_self]
  ring

/-- The tangential component of the error is `β_j`. -/
lemma inner_loopSide_stepData_sub (f ε h : ℝ) (j : ℕ) :
    ⟪loopSide (j * h), stepData f ε h j - involuteState (j * h)⟫ = stepTanErr f ε h j := by
  rw [stepData_sub, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_loopSide_loopNormal, inner_loopSide_self]
  ring

lemma abs_stepTanErr_le_norm (f ε h : ℝ) (j : ℕ) :
    |stepTanErr f ε h j| ≤ ‖stepData f ε h j - involuteState (j * h)‖ := by
  rw [← inner_loopSide_stepData_sub f ε h j]
  calc _ ≤ ‖loopSide (j * h)‖ * ‖stepData f ε h j - involuteState (j * h)‖ :=
        abs_real_inner_le_norm _ _
    _ = _ := by rw [norm_loopSide, one_mul]

/-- `‖A j - Y(j h)‖² = ε² + β_j²`. -/
lemma norm_stepData_sub_sq (f ε h : ℝ) (j : ℕ) :
    ‖stepData f ε h j - involuteState (j * h)‖ ^ 2 = ε ^ 2 + stepTanErr f ε h j ^ 2 := by
  rw [stepData_sub, norm_add_sq_real, norm_smul, norm_smul, norm_loopSide, norm_loopNormal,
    real_inner_smul_left, real_inner_smul_right, inner_loopSide_loopNormal, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  ring

/-- The data stay within `ε` of the matrices of rank at most one. -/
lemma distLR_stepData_le (f : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (h : ℝ) (j : ℕ) :
    distLR 1 (stepData f ε h j) ≤ ε := by
  have e : stepData f ε h j - (involuteState (j * h) + stepTanErr f ε h j • loopSide (j * h)) =
      ε • loopNormal (j * h) := by
    rw [stepData]
    abel
  calc distLR 1 (stepData f ε h j)
      ≤ ‖stepData f ε h j -
          (involuteState (j * h) + stepTanErr f ε h j • loopSide (j * h))‖ :=
        distLR_le_norm_sub (rank_involuteState_add_smul_loopSide_le _ _)
    _ = ε := by rw [e, norm_smul, norm_loopNormal, mul_one, Real.norm_eq_abs, abs_of_nonneg hε]

/-- The transposed data stay within `ε` of the matrices of rank at most one. -/
lemma distLR_transpose_stepData_le (f : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (h : ℝ) (j : ℕ) :
    distLR 1 (stepData f ε h j)ᵀ ≤ ε := by
  have e : stepData f ε h j - (involuteState (j * h) + stepTanErr f ε h j • loopSide (j * h)) =
      ε • loopNormal (j * h) := by
    rw [stepData]
    abel
  have hr : (involuteState (j * h) + stepTanErr f ε h j • loopSide (j * h))ᵀ.rank ≤ 1 := by
    rw [Matrix.rank_transpose]
    exact rank_involuteState_add_smul_loopSide_le _ _
  calc distLR 1 (stepData f ε h j)ᵀ
      ≤ ‖(stepData f ε h j)ᵀ -
          (involuteState (j * h) + stepTanErr f ε h j • loopSide (j * h))ᵀ‖ :=
        distLR_le_norm_sub hr
    _ = ε := by
        rw [← Matrix.transpose_sub, Frobenius.norm_transpose, e, norm_smul, norm_loopNormal,
          mul_one, Real.norm_eq_abs, abs_of_nonneg hε]

/-! ### Growth of the tangential error -/

/-- `h sin h ≤ 2 (1 - cos h)` on `(0, π)` (that is, `h / 2 ≤ tan (h / 2)`). -/
lemma mul_sin_le_two_mul {h : ℝ} (h0 : 0 < h) (hπ : h < π) : h * sin h ≤ 2 * (1 - cos h) := by
  have hx0 : 0 < h / 2 := by positivity
  have hx1 : h / 2 < π / 2 := by linarith
  have hcos : 0 < cos (h / 2) := cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  have hsin : 0 < sin (h / 2) := sin_pos_of_pos_of_lt_pi hx0 (by linarith)
  have ht := Real.lt_tan hx0 hx1
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hcos] at ht
  have e : h = 2 * (h / 2) := by ring
  rw [e, sin_two_mul, cos_two_mul]
  nlinarith [mul_pos hsin (sub_pos.2 ht), sin_sq_add_cos_sq (h / 2)]

/-- If `cos h + f sin h ≥ 1`, the tangential error grows by at least `ε h` per step. -/
lemma mul_le_stepTanErr {f ε h : ℝ} (hε : 0 ≤ ε) (h0 : 0 < h) (hπ : h < π)
    (ha : 1 ≤ cos h + f * sin h) (j : ℕ) : ε * (j * h) ≤ stepTanErr f ε h j := by
  have hsin : 0 < sin h := sin_pos_of_pos_of_lt_pi h0 hπ
  have hcos : 0 ≤ 1 - cos h := sub_nonneg.2 (cos_le_one h)
  have hb : h ≤ sin h + f * (1 - cos h) := by
    have h1 := mul_sin_le_two_mul h0 hπ
    have h2 : 2 * (1 - cos h) ≤ (sin h + f * (1 - cos h)) * sin h := by
      nlinarith [mul_nonneg hcos (sub_nonneg.2 ha), sin_sq_add_cos_sq h]
    exact le_of_mul_le_mul_right (h1.trans h2) hsin
  induction j with
  | zero => simp [stepTanErr_zero]
  | succ j ih =>
    have hβ : 0 ≤ stepTanErr f ε h j := le_trans (by positivity) ih
    have e : stepTanErr f ε h (j + 1) = (cos h + f * sin h) * stepTanErr f ε h j +
        ε * (sin h + f * (1 - cos h)) := by
      rw [stepTanErr_succ]
      ring
    have h3 := mul_nonneg (sub_nonneg.2 ha) hβ
    have h4 := mul_nonneg hε (sub_nonneg.2 hb)
    push_cast
    nlinarith

/-- For `f = tan h` the factor `cos h + f sin h` is `1 / cos h ≥ 1`. -/
lemma one_le_cos_add_tan_mul_sin {h : ℝ} (h0 : 0 < h) (hh : h < π / 2) :
    1 ≤ cos h + tan h * sin h := by
  have hc : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith, hh⟩
  have e : (cos h + tan h * sin h) * cos h = 1 := by
    have ht : tan h * cos h = sin h := tan_mul_cos hc.ne'
    linear_combination sin h * ht + sin_sq_add_cos_sq h
  have h1 : (cos h + tan h * sin h) * cos h ≤ (cos h + tan h * sin h) * 1 := by
    have h2 : 0 ≤ cos h + tan h * sin h := by
      by_contra hneg
      nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) hc]
    exact mul_le_mul_of_nonneg_left (cos_le_one h) h2
  linarith

/-- One step for `f = tan h`: `β_{j+1} cos h = β_j + ε sin h`. -/
lemma stepTanErr_tan_succ_mul_cos {h : ℝ} (hc : cos h ≠ 0) (ε : ℝ) (j : ℕ) :
    stepTanErr (tan h) ε h (j + 1) * cos h = stepTanErr (tan h) ε h j + ε * sin h := by
  have ht : tan h * cos h = sin h := tan_mul_cos hc
  rw [stepTanErr_succ]
  linear_combination (ε * (1 - cos h) + stepTanErr (tan h) ε h j * sin h) * ht +
    stepTanErr (tan h) ε h j * sin_sq_add_cos_sq h

/-- Closed form for `f = tan h`: `(1 - cos h) β_j = ε sin h ((cos h)⁻¹ ^ j - 1)`. -/
lemma one_sub_cos_mul_stepTanErr_tan {h : ℝ} (hc : cos h ≠ 0) (ε : ℝ) (j : ℕ) :
    (1 - cos h) * stepTanErr (tan h) ε h j = ε * sin h * ((cos h)⁻¹ ^ j - 1) := by
  induction j with
  | zero => simp [stepTanErr_zero]
  | succ j ih =>
    have hi : cos h * (cos h)⁻¹ = 1 := mul_inv_cancel₀ hc
    have e : stepTanErr (tan h) ε h (j + 1) =
        (stepTanErr (tan h) ε h j + ε * sin h) * (cos h)⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ hc).2 (stepTanErr_tan_succ_mul_cos hc ε j)
    rw [e, pow_succ]
    linear_combination (cos h)⁻¹ * ih - ε * sin h * hi

/-- Closed form for `f = 0`: `(1 - cos h) β_j = ε sin h (1 - cos h ^ j)`. -/
lemma one_sub_cos_mul_stepTanErr_zero (ε h : ℝ) (j : ℕ) :
    (1 - cos h) * stepTanErr 0 ε h j = ε * sin h * (1 - cos h ^ j) := by
  induction j with
  | zero => simp [stepTanErr_zero]
  | succ j ih =>
    rw [stepTanErr_succ, pow_succ]
    linear_combination cos h * ih

/-! ### The steps of the integrators -/

/-- For `cos h ≠ 0`: `N(φ + h) + tan h B(φ + h) = (cos h)⁻¹ N(φ)`. -/
lemma loopNormal_add_tan_smul_loopSide {h : ℝ} (hc : cos h ≠ 0) (φ : ℝ) :
    loopNormal (φ + h) + tan h • loopSide (φ + h) = (cos h)⁻¹ • loopNormal φ := by
  have hcφ : cos φ = cos (φ + h) * cos h + sin (φ + h) * sin h := by
    have := cos_sub (φ + h) h
    rwa [add_sub_cancel_right] at this
  have hsφ : sin φ = sin (φ + h) * cos h - cos (φ + h) * sin h := by
    have := sin_sub (φ + h) h
    rwa [add_sub_cancel_right] at this
  have ht : tan h = sin h * (cos h)⁻¹ := by rw [tan_eq_sin_div_cos, div_eq_mul_inv]
  have hi : cos h * (cos h)⁻¹ = 1 := mul_inv_cancel₀ hc
  ext i k
  fin_cases i <;> fin_cases k
  · simp [loopSide, loopNormal]
  · simp only [loopSide, loopNormal, hsφ, ht]
    simp
    linear_combination sin (φ + h) * hi
  · simp [loopSide, loopNormal]
  · simp only [loopSide, loopNormal, hcφ, ht]
    simp
    linear_combination (-cos (φ + h)) * hi

lemma rotCol_zero_zero (t : ℝ) : rotCol t 0 0 = cos t := rfl

lemma rotCol_one_zero (t : ℝ) : rotCol t 1 0 = sin t := rfl

/-- Two `2 × 1` matrices with the same entries are equal. -/
lemma ext_two_one {X Y : Matrix (Fin 2) (Fin 1) ℝ} (h0 : X 0 0 = Y 0 0) (h1 : X 1 0 = Y 1 0) :
    X = Y := by
  ext i k
  fin_cases k
  fin_cases i
  · exact h0
  · exact h1

/-- Two `1 × 1` matrices with the same entry are equal. -/
lemma ext_one_one {X Y : Matrix (Fin 1) (Fin 1) ℝ} (h : X 0 0 = Y 0 0) : X = Y := by
  ext i k
  fin_cases k
  fin_cases i
  exact h

/-- The entries of the increment `Y(θ') - Y(θ) + ν N(φ)`. -/
lemma increment_apply {M : Matrix (Fin 2) (Fin 2) ℝ} {θ θ' φ ν : ℝ}
    (hM : M = involuteState θ' - involuteState θ + ν • loopNormal φ) :
    M 0 0 = cos θ' - cos θ ∧ M 1 0 = sin θ' - sin θ ∧ M 0 1 = -(ν * sin φ) ∧
      M 1 1 = ν * cos φ := by
  subst hM
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [involuteState, loopNormal]

/-- **A step of the basis update and Galerkin integrator along the circle.** If the increment of
the data is the increment of the state plus a multiple of the normal at the old state, the step
from `u(θ) · 1 · e₁ᵀ` leads to `u(θ') · 1 · e₁ᵀ`. -/
theorem isBUGIncrementStep_of_sub {A₀ A₁ : Matrix (Fin 2) (Fin 2) ℝ} {θ θ' ν : ℝ}
    (hA : A₁ - A₀ = involuteState θ' - involuteState θ + ν • loopNormal θ) :
    Exactness.IsBUGIncrementStep A₀ A₁ (rotCol θ) (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0)
      (rotCol θ') 1 (rotCol 0) := by
  obtain ⟨h00, h10, h01, h11⟩ := increment_apply hA
  refine ⟨?_, ?_, ?_⟩ <;> generalize A₁ - A₀ = M at h00 h10 h01 h11 ⊢
  · have hK : rotCol θ * (1 : Matrix (Fin 1) (Fin 1) ℝ) + M * rotCol 0 = rotCol θ' := by
      refine ext_two_one ?_ ?_
      · simp only [Matrix.add_apply, Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_two,
          rotCol_zero_zero, rotCol_one_zero, cos_zero, sin_zero, h00]
        ring
      · simp only [Matrix.add_apply, Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_two,
          rotCol_zero_zero, rotCol_one_zero, cos_zero, sin_zero, h10]
        ring
    rw [hK, Matrix.mul_assoc, rotCol_transpose_mul_self, Matrix.mul_one]
  · refine ext_two_one ?_ ?_
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.transpose_apply,
        Matrix.add_apply, Matrix.transpose_one, Matrix.mul_one, rotCol_zero_zero,
        rotCol_one_zero, cos_zero, sin_zero]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.transpose_apply,
        Matrix.add_apply, Matrix.transpose_one, Matrix.mul_one, rotCol_zero_zero,
        rotCol_one_zero, cos_zero, sin_zero, h01, h11]
      ring
  · refine ext_one_one ?_
    simp only [Matrix.one_apply_eq, Matrix.add_apply, Matrix.mul_one, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, Matrix.transpose_apply, rotCol_zero_zero,
      rotCol_one_zero, cos_zero, sin_zero, h00, h10]
    linear_combination (-1 : ℝ) * sin_sq_add_cos_sq θ'

/-- **A step of the projector-splitting integrator along the circle.** If the increment of the
data is the increment of the state plus a multiple of the normal at the new state, the step
(order K, S, L) from `u(θ) · 1 · e₁ᵀ` leads to `u(θ') · 1 · e₁ᵀ`. -/
theorem isKSLIncrementStep_of_sub {A₀ A₁ : Matrix (Fin 2) (Fin 2) ℝ} {θ θ' ν : ℝ}
    (hA : A₁ - A₀ = involuteState θ' - involuteState θ + ν • loopNormal θ') :
    Exactness.IsKSLIncrementStep A₀ A₁ (rotCol θ) (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0)
      (rotCol θ') 1 1 (rotCol 0) := by
  obtain ⟨h00, h10, h01, h11⟩ := increment_apply hA
  refine ⟨rotCol_transpose_mul_self θ', ?_, ?_⟩ <;>
    generalize A₁ - A₀ = M at h00 h10 h01 h11 ⊢
  · refine ext_two_one ?_ ?_
    · simp only [Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.one_apply_eq, rotCol_zero_zero, rotCol_one_zero, cos_zero,
        sin_zero, h00]
      ring
    · simp only [Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.one_apply_eq, rotCol_zero_zero, rotCol_one_zero, cos_zero,
        sin_zero, h10]
      ring
  · refine ext_two_one ?_ ?_
    · simp only [Matrix.transpose_one, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_one, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.sub_apply,
        Matrix.one_apply_eq, rotCol_zero_zero, rotCol_one_zero, cos_zero, sin_zero]
      ring
    · simp only [Matrix.transpose_one, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_one, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.sub_apply,
        Matrix.one_apply_eq, rotCol_zero_zero, rotCol_one_zero, cos_zero, sin_zero, h01, h11]
      ring

/-- **A step of the projector-splitting integrator on the transposed circle.** If the increment
of the data is the transpose of the increment of `isBUGIncrementStep_of_sub` (a multiple of the
normal at the old state), the step (order K, S, L) from `e₁ · 1 · u(θ)ᵀ` leads to
`e₁ · 1 · u(θ')ᵀ`; the triangular factor of the K-step is the scalar
`1 + (cos θ' - cos θ) cos θ + (sin θ' - sin θ) sin θ`. -/
theorem isKSLIncrementStep_transpose_of_sub {A₀ A₁ : Matrix (Fin 2) (Fin 2) ℝ} {θ θ' ν : ℝ}
    (hA : A₁ - A₀ = involuteState θ' - involuteState θ + ν • loopNormal θ) :
    Exactness.IsKSLIncrementStep A₀ᵀ A₁ᵀ (rotCol 0) (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol θ)
      (rotCol 0)
      ((1 + ((cos θ' - cos θ) * cos θ + (sin θ' - sin θ) * sin θ)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 (rotCol θ') := by
  obtain ⟨h00, h10, h01, h11⟩ := increment_apply hA
  have g00 : (A₁ᵀ - A₀ᵀ) 0 0 = cos θ' - cos θ := h00
  have g01 : (A₁ᵀ - A₀ᵀ) 0 1 = sin θ' - sin θ := h10
  have g10 : (A₁ᵀ - A₀ᵀ) 1 0 = -(ν * sin θ) := h01
  have g11 : (A₁ᵀ - A₀ᵀ) 1 1 = ν * cos θ := h11
  refine ⟨rotCol_transpose_mul_self 0, ?_, ?_⟩ <;>
    generalize A₁ᵀ - A₀ᵀ = M at g00 g01 g10 g11 ⊢
  · refine ext_two_one ?_ ?_
    · simp only [Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, Matrix.mul_one, Matrix.add_apply, rotCol_zero_zero,
        rotCol_one_zero, cos_zero, g00, g01]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, Matrix.mul_one, Matrix.add_apply, rotCol_zero_zero,
        rotCol_one_zero, sin_zero, g10, g11]
      ring
  · refine ext_two_one ?_ ?_
    · simp only [Matrix.transpose_one, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_one, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, rotCol_zero_zero,
        rotCol_one_zero, cos_zero, sin_zero, g00, g01]
      ring
    · simp only [Matrix.transpose_one, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_one, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, rotCol_zero_zero,
        rotCol_one_zero, cos_zero, sin_zero, g00, g01]
      ring

/-- The increment of the data for `f = tan h` is along the normal at the old state. -/
lemma stepData_tan_succ_sub {h : ℝ} (hc : cos h ≠ 0) (ε : ℝ) (j : ℕ) :
    stepData (tan h) ε h (j + 1) - stepData (tan h) ε h j =
      involuteState (j * h + h) - involuteState (j * h) +
        ((ε * (1 - cos h) + stepTanErr (tan h) ε h j * sin h) * (cos h)⁻¹) •
          loopNormal (j * h) := by
  have e : ((j + 1 : ℕ) : ℝ) * h = j * h + h := by push_cast; ring
  rw [stepData_succ_sub, e, loopNormal_add_tan_smul_loopSide hc, smul_smul]

/-- The increment of the data for `f = 0` is along the normal at the new state. -/
lemma stepData_zero_succ_sub (ε h : ℝ) (j : ℕ) :
    stepData 0 ε h (j + 1) - stepData 0 ε h j =
      involuteState (j * h + h) - involuteState (j * h) +
        (ε * (1 - cos h) + stepTanErr 0 ε h j * sin h) • loopNormal (j * h + h) := by
  have e : ((j + 1 : ℕ) : ℝ) * h = j * h + h := by push_cast; ring
  rw [stepData_succ_sub, e, zero_smul, add_zero]

end LeanDLRA.DiscreteTurningLowerBoundExample

namespace LeanDLRA.DiscreteTurningLowerBound

open LeanDLRA.RankStatePriceExample LeanDLRA.ObliqueProjectorLowerBoundExample
  LeanDLRA.QuasiOptimalitySpeedExample LeanDLRA.DiscreteTurningLowerBoundExample

/-- **One-step maps whose fibre over the next state contains the old normal: error `ε j h`.**
Let `0 < h < π / 2` and let `step` be a one-step map (state and increment to new state) with
`step (Y(θ)) (Y(θ + h) - Y(θ) + ν N(θ)) = Y(θ + h)` for all `θ`, `ν` along the circle
`Y(θ) = u(θ) e₁ᵀ`. For every `ε ≥ 0` there are data `A 0, A 1, …` such that the run of the map
on the increments is `Y(j h)` (the state turns by the angle `h` in every step), the error starts
as `ε N(0)`, its normal component is `ε` at every step, the data stay within `ε` of the matrices
of rank at most one, the tangential component of the error is
`ε sin h ((cos h)⁻¹ ^ j - 1) / (1 - cos h)`, and the error after `j` steps is at least `ε j h`,
the normal component times the angle turned. -/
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
      ∀ j : ℕ, ε * (j * h) ≤ ‖A j - involuteState (j * h)‖ := by
  have hc : cos h ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, hh⟩).ne'
  refine ⟨stepData (tan h) ε h, fun j => ?_, stepData_zero_sub _ ε h,
    inner_loopNormal_stepData_sub _ ε h, distLR_stepData_le _ hε h, fun j => ?_, fun j => ?_⟩
  · have e : ((j + 1 : ℕ) : ℝ) * h = j * h + h := by push_cast; ring
    rw [stepData_tan_succ_sub hc, e]
    exact hstep _ _
  · rw [inner_loopSide_stepData_sub]
    exact one_sub_cos_mul_stepTanErr_tan hc ε j
  · exact ((mul_le_stepTanErr hε h0 (by linarith [pi_pos])
      (one_le_cos_add_tan_mul_sin h0 hh) j).trans (le_abs_self _)).trans
      (abs_stepTanErr_le_norm _ ε h j)

/-- **The basis update and Galerkin integrator on a turning frame: error `ε j h`.** For
`0 < h < π / 2` and `ε ≥ 0` there are data `A 0, A 1, …` on which the integrator, started at
`u(0) · 1 · e₁ᵀ`, has the factors `u(j h)`, `1`, `e₁` after `j` steps (the column space turns by
the angle `h` in every step), while the error starts as `ε N(0)`, has the normal component `ε`
at every step, the data stay within `ε` of the matrices of rank at most one, and the error after
`j` steps is at least `ε j h`; its tangential component is
`ε sin h ((cos h)⁻¹ ^ j - 1) / (1 - cos h)`. The factor product `u(θ) · 1 · e₁ᵀ` is the state
`Y(θ)` (`involuteState_eq`) and the bases `u(θ)`, `e₁` have orthonormal columns
(`rotCol_transpose_mul_self`), so the error in the statement is the error of this run. -/
theorem exists_bug_run_mul_le_norm_sub {ε h : ℝ} (hε : 0 ≤ ε) (h0 : 0 < h) (hh : h < π / 2) :
    ∃ A : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ j : ℕ, Exactness.IsBUGIncrementStep (A j) (A (j + 1)) (rotCol (j * h))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0) (rotCol ((j + 1 : ℕ) * h)) 1 (rotCol 0)) ∧
      A 0 - involuteState 0 = ε • loopNormal 0 ∧
      (∀ j : ℕ, ⟪loopNormal (j * h), A j - involuteState (j * h)⟫ = ε) ∧
      (∀ j : ℕ, distLR 1 (A j) ≤ ε) ∧
      (∀ j : ℕ, (1 - cos h) * ⟪loopSide (j * h), A j - involuteState (j * h)⟫ =
        ε * sin h * ((cos h)⁻¹ ^ j - 1)) ∧
      ∀ j : ℕ, ε * (j * h) ≤ ‖A j - involuteState (j * h)‖ := by
  have hc : cos h ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, hh⟩).ne'
  refine ⟨stepData (tan h) ε h, fun j => ?_, stepData_zero_sub _ ε h,
    inner_loopNormal_stepData_sub _ ε h, distLR_stepData_le _ hε h, fun j => ?_, fun j => ?_⟩
  · have e : ((j + 1 : ℕ) : ℝ) * h = j * h + h := by push_cast; ring
    rw [e]
    exact isBUGIncrementStep_of_sub (stepData_tan_succ_sub hc ε j)
  · rw [inner_loopSide_stepData_sub]
    exact one_sub_cos_mul_stepTanErr_tan hc ε j
  · exact ((mul_le_stepTanErr hε h0 (by linarith [pi_pos])
      (one_le_cos_add_tan_mul_sin h0 hh) j).trans (le_abs_self _)).trans
      (abs_stepTanErr_le_norm _ ε h j)

/-- **The projector-splitting integrator on a turning row space: error `ε j h`.** For
`0 < h < π / 2` and `ε ≥ 0` there are data `A 0, A 1, …` on which the integrator (order K, S, L),
started at `e₁ · 1 · u(0)ᵀ`, has the factors `e₁`, `1`, `u(j h)` after `j` steps (the row space
turns by the angle `h` in every step), while the error starts as `ε N(0)ᵀ`, has the normal
component `ε` at every step, the data stay within `ε` of the matrices of rank at most one, the
tangential component of the error is `ε sin h ((cos h)⁻¹ ^ j - 1) / (1 - cos h)`, and the error
after `j` steps is at least `ε j h`. The factor product `e₁ · 1 · u(θ)ᵀ` is the transposed state
`Y(θ)ᵀ` (`involuteState_eq`) and the bases have orthonormal columns
(`rotCol_transpose_mul_self`), so the error in the statement is the error of this run. -/
theorem exists_ksl_run_mul_le_norm_sub {ε h : ℝ} (hε : 0 ≤ ε) (h0 : 0 < h) (hh : h < π / 2) :
    ∃ (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix (Fin 1) (Fin 1) ℝ),
      (∀ j : ℕ, Exactness.IsKSLIncrementStep (A j) (A (j + 1)) (rotCol 0)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol (j * h)) (rotCol 0) (R j) 1
        (rotCol ((j + 1 : ℕ) * h))) ∧
      A 0 - (involuteState 0)ᵀ = ε • (loopNormal 0)ᵀ ∧
      (∀ j : ℕ, ⟪(loopNormal (j * h))ᵀ, A j - (involuteState (j * h))ᵀ⟫ = ε) ∧
      (∀ j : ℕ, distLR 1 (A j) ≤ ε) ∧
      (∀ j : ℕ, (1 - cos h) * ⟪(loopSide (j * h))ᵀ, A j - (involuteState (j * h))ᵀ⟫ =
        ε * sin h * ((cos h)⁻¹ ^ j - 1)) ∧
      ∀ j : ℕ, ε * (j * h) ≤ ‖A j - (involuteState (j * h))ᵀ‖ := by
  have hc : cos h ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, hh⟩).ne'
  refine ⟨fun j => (stepData (tan h) ε h j)ᵀ, fun j => (1 + ((cos (j * h + h) - cos (j * h)) *
    cos (j * h) + (sin (j * h + h) - sin (j * h)) * sin (j * h))) •
    (1 : Matrix (Fin 1) (Fin 1) ℝ), fun j => ?_, ?_, fun j => ?_,
    distLR_transpose_stepData_le _ hε h, fun j => ?_, fun j => ?_⟩
  · have e : ((j + 1 : ℕ) : ℝ) * h = j * h + h := by push_cast; ring
    rw [e]
    exact isKSLIncrementStep_transpose_of_sub (stepData_tan_succ_sub hc ε j)
  · have h1 := stepData_zero_sub (tan h) ε h
    simp only at h1 ⊢
    rw [← Matrix.transpose_sub, h1, Matrix.transpose_smul]
  · simp only
    rw [← Matrix.transpose_sub, Frobenius.inner_transpose]
    exact inner_loopNormal_stepData_sub _ ε h j
  · simp only
    rw [← Matrix.transpose_sub, Frobenius.inner_transpose, inner_loopSide_stepData_sub]
    exact one_sub_cos_mul_stepTanErr_tan hc ε j
  · simp only
    rw [← Matrix.transpose_sub, Frobenius.norm_transpose]
    exact ((mul_le_stepTanErr hε h0 (by linarith [pi_pos])
      (one_le_cos_add_tan_mul_sin h0 hh) j).trans (le_abs_self _)).trans
      (abs_stepTanErr_le_norm _ ε h j)

/-- **The projector-splitting integrator on a turning column space.** For every step angle `h`
and `ε ≥ 0` there are data on which the integrator (order K, S, L), started at
`u(0) · 1 · e₁ᵀ`, has the factors `u(j h)`, `1`, `e₁` after `j` steps, the error starts as
`ε N(0)`, has the normal component `ε` at every step, the data stay within `ε` of the matrices
of rank at most one, and the squared error is `ε² + β_j²` with
`(1 - cos h) β_j = ε sin h (1 - cos h ^ j)`. On these data the error of the integrator does not
reach `ε j h`: for `0 < h < π` it stays below `ε (1 + 2 sin h / (1 - cos h))`.
The factor product `u(θ) · 1 · e₁ᵀ` is the state
`Y(θ)` (`involuteState_eq`) and the bases `u(θ)`, `e₁` have orthonormal columns
(`rotCol_transpose_mul_self`), so the error in the statement is the error of this run. -/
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
        (1 - cos h) * ‖A j - involuteState (j * h)‖ ≤ ε * (1 - cos h + 2 * sin h)) := by
  refine ⟨stepData 0 ε h, fun j => ?_, stepData_zero_sub _ ε h,
    inner_loopNormal_stepData_sub _ ε h, distLR_stepData_le _ hε h, fun j => ?_, fun j => ?_,
    fun h0 hπ j => ?_⟩
  · have e : ((j + 1 : ℕ) : ℝ) * h = j * h + h := by push_cast; ring
    rw [e]
    exact isKSLIncrementStep_of_sub (stepData_zero_succ_sub ε h j)
  · rw [inner_loopSide_stepData_sub]
    exact one_sub_cos_mul_stepTanErr_zero ε h j
  · rw [inner_loopSide_stepData_sub]
    exact norm_stepData_sub_sq 0 ε h j
  · have hsin : 0 < sin h := sin_pos_of_pos_of_lt_pi h0 hπ
    have hcos : 0 ≤ 1 - cos h := sub_nonneg.2 (cos_le_one h)
    have hβ := one_sub_cos_mul_stepTanErr_zero ε h j
    have hp : |cos h ^ j| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one h)
    have hβ2 : (1 - cos h) * |stepTanErr 0 ε h j| ≤ ε * (2 * sin h) := by
      rw [← abs_of_nonneg hcos, ← abs_mul, hβ, abs_mul, abs_mul, abs_of_nonneg hε,
        abs_of_pos hsin]
      have : |1 - cos h ^ j| ≤ 2 := by
        have := abs_le.1 hp
        rw [abs_le]
        constructor <;> linarith
      nlinarith [mul_nonneg hε hsin.le]
    have hn : ‖stepData 0 ε h j - involuteState (j * h)‖ ≤ ε + |stepTanErr 0 ε h j| := by
      have h2 := norm_stepData_sub_sq 0 ε h j
      have h3 : 0 ≤ ε + |stepTanErr 0 ε h j| := by positivity
      refine abs_le_of_sq_le_sq' ?_ h3 |>.2
      rw [h2]
      nlinarith [sq_abs (stepTanErr 0 ε h j), mul_nonneg hε (abs_nonneg (stepTanErr 0 ε h j))]
    nlinarith [mul_le_mul_of_nonneg_left hn hcos]

/-- Non-vacuity of the two lower bounds for runs: the hypotheses hold for `ε = 1/10` and the
step angle `h = 1/4`; after `100` steps (angle `25`) the error of the basis update and Galerkin
integrator and of the projector-splitting integrator (row space turning) is at least `5/2`,
while the normal component of the error is `1/10` at every step. -/
example : (∃ A : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ j : ℕ, Exactness.IsBUGIncrementStep (A j) (A (j + 1)) (rotCol (j * (1 / 4)))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0) (rotCol ((j + 1 : ℕ) * (1 / 4))) 1
        (rotCol 0)) ∧
      (∀ j : ℕ, ⟪loopNormal (j * (1 / 4)), A j - involuteState (j * (1 / 4))⟫ = 1 / 10) ∧
      (∀ j : ℕ, distLR 1 (A j) ≤ 1 / 10) ∧
      5 / 2 ≤ ‖A 100 - involuteState ((100 : ℕ) * (1 / 4))‖) ∧
    (∃ (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix (Fin 1) (Fin 1) ℝ),
      (∀ j : ℕ, Exactness.IsKSLIncrementStep (A j) (A (j + 1)) (rotCol 0)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol (j * (1 / 4))) (rotCol 0) (R j) 1
        (rotCol ((j + 1 : ℕ) * (1 / 4)))) ∧
      (∀ j : ℕ, ⟪(loopNormal (j * (1 / 4)))ᵀ, A j - (involuteState (j * (1 / 4)))ᵀ⟫ = 1 / 10) ∧
      (∀ j : ℕ, distLR 1 (A j) ≤ 1 / 10) ∧
      5 / 2 ≤ ‖A 100 - (involuteState ((100 : ℕ) * (1 / 4)))ᵀ‖) := by
  have hh : (1 / 4 : ℝ) < π / 2 := by linarith [pi_gt_three]
  obtain ⟨A, hA, -, hN, hd, -, hn⟩ :=
    exists_bug_run_mul_le_norm_sub (ε := 1 / 10) (h := 1 / 4) (by norm_num) (by norm_num) hh
  obtain ⟨B, R, hB, -, hNB, hdB, -, hnB⟩ :=
    exists_ksl_run_mul_le_norm_sub (ε := 1 / 10) (h := 1 / 4) (by norm_num) (by norm_num) hh
  refine ⟨⟨A, hA, hN, hd, ?_⟩, B, R, hB, hNB, hdB, ?_⟩
  · have := hn 100
    norm_num at this ⊢
    linarith
  · have := hnB 100
    norm_num at this ⊢
    linarith

/-- Non-vacuity of `exists_ksl_run_tanErr_eq`: for `ε = 1/10` and the step angle `h = 1/4` the
run of the projector-splitting integrator (column space turning) has the normal component `1/10`
at every step and its error, times `1 - cos (1/4)`, stays below
`(1 - cos (1/4) + 2 sin (1/4)) / 10` for all `j`. -/
example : ∃ A : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
    (∀ j : ℕ, Exactness.IsKSLIncrementStep (A j) (A (j + 1)) (rotCol (j * (1 / 4)))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0) (rotCol ((j + 1 : ℕ) * (1 / 4))) 1 1
      (rotCol 0)) ∧
    (∀ j : ℕ, ⟪loopNormal (j * (1 / 4)), A j - involuteState (j * (1 / 4))⟫ = 1 / 10) ∧
    ∀ j : ℕ, (1 - cos (1 / 4)) * ‖A j - involuteState (j * (1 / 4))‖ ≤
      1 / 10 * (1 - cos (1 / 4) + 2 * sin (1 / 4)) := by
  obtain ⟨A, hA, -, hN, -, -, -, hb⟩ :=
    exists_ksl_run_tanErr_eq (ε := 1 / 10) (by norm_num) (1 / 4)
  exact ⟨A, hA, hN, hb (by norm_num) (by linarith [pi_gt_three])⟩

/-- Non-vacuity of `exists_data_mul_le_norm_sub`: the map that returns the first column of
`Y + Δ` as a matrix with zero second column satisfies the fibre hypothesis for every step
angle. -/
example : ∃ A : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
    (∀ j : ℕ, distLR 1 (A j) ≤ 1 / 10) ∧
      1 / 10 * ((100 : ℕ) * (1 / 4)) ≤ ‖A 100 - involuteState ((100 : ℕ) * (1 / 4))‖ := by
  have hh : (1 / 4 : ℝ) < π / 2 := by linarith [pi_gt_three]
  obtain ⟨A, -, -, -, hd, -, hn⟩ := exists_data_mul_le_norm_sub
    (fun Y Δ => !![(Y + Δ) 0 0, 0; (Y + Δ) 1 0, 0]) (ε := 1 / 10) (h := 1 / 4) (by norm_num)
    (by norm_num) hh (fun θ ν => by
      ext i k
      fin_cases i <;> fin_cases k <;> simp [involuteState, loopNormal])
  exact ⟨A, hd, hn 100⟩

end LeanDLRA.DiscreteTurningLowerBound
