import LeanDLRA.Research.TurningFrameConstantRank

/-!
# A state-dependent instance of the frame-speed bound: growth rate `c` on a turning frame

`LeanDLRA/Research/TurningFrameFactored.lean` bounds the error of the projected equation for an
`L`-Lipschitz field by the normal part at the end plus
`∫ e^{L (T - t)} (L + ω) ‖(1 - P(Y)) A‖ dt`; its instance of rank `κ + 1` has a field that does not
depend on the state (`L = 0`). This file is an instance with Lipschitz constant `L = c > 0`. It
shows that the hypotheses can hold with `L > 0`; the Lipschitz term of the bound is not attained
on it (see below).

With the states `Y₀ = turningState` and the data `A₀ = turningData` of that instance, let

  `Y(t) = e^{c t} Y₀(t)`,   `A(t) = e^{c t} A₀(t)`,   `F(t, X) = c X + e^{c t} Ȧ₀(t)`.

`F` is `c`-Lipschitz for `c ≥ 0`, `A` solves `Ȧ = F(t, A)`, and `Y` has rank `κ + 1` and solves
the projected equation `Ẏ = P(Y) F(t, Y)`, because `P(e^{c t} Y₀) = P(Y₀)` and `P(Y) Y = Y`.
The frame is that of `Y₀` (speed `1`), the normal part is `e^{c t} ε`, the tangential part of the
initial error vanishes, and the bound of
`TurningFrameFactored.norm_sub_le_of_isDLRASolution_of_factors` evaluates to

  `‖A(T) - Y(T)‖ ≤ e^{c T} ε (1 + (1 + c) T)`,

against the exact error `e^{c T} ε √(1 + T²)`. The term `c T` in the bound is not attained on this
family: the state-dependent part `c X` of the field commutes with the tangent projectors along
`Y`, it acts along the error and is already contained in the factor `e^{c T}` of the normal part.
The quotient of error and bound tends to `1 / (1 + c)` as `T → ∞`.

The same bound follows from the theorem for solutions of constant rank, without factors
(`TurningFrameConstantRank.norm_sub_le_of_isDLRASolution_of_specNorm_pinv_sub_smul` with
`γ = c`): `‖Y⁺‖₂ ≤ e^{-c t}` and `‖Ẏ - c Y‖ = e^{c t}`, so the frame speed is at most `1`. This is
the last `example` of the file.

## Main results

* `TurningFrameGrowthExample.isLipschitzField_growthField`,
  `TurningFrameGrowthExample.odeSolution_growthData`,
  `TurningFrameGrowthExample.isDLRASolution_growthState`: the field, the data and the state.
* `TurningFrameGrowthExample.norm_growthData_sub`: the exact error.
* `TurningFrameGrowthExample.norm_growthData_sub_le`: the bound of the theorem on this instance.
-/

open Set MeasureTheory Real
open scoped RealInnerProductSpace Matrix LeanDLRA.Frobenius

namespace LeanDLRA.TurningFrameGrowthExample

open LeanDLRA.QuasiOptimalitySpeedExample LeanDLRA.RankStatePriceExample
  LeanDLRA.ObliqueProjectorLowerBoundExample LeanDLRA.ObliqueProjectorRankLowerBoundExample
  LeanDLRA.TurningFrameFactored LeanDLRA.TurningFrameFactoredExample LeanDLRA.Curvature
  LeanDLRA.TurningFrameConstantRank LeanDLRA.TurningFrameConstantRankExample

variable {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]

/-- The states `Y(t) = e^{c t} Y₀(t)`. -/
noncomputable def growthState (W : Matrix m (κ ⊕ Fin 2) ℝ) (Z : Matrix n (κ ⊕ Fin 2) ℝ)
    (c t : ℝ) : Matrix m n ℝ :=
  Real.exp (c * t) • turningState W Z t

/-- The data `A(t) = e^{c t} A₀(t)`. -/
noncomputable def growthData (W : Matrix m (κ ⊕ Fin 2) ℝ) (Z : Matrix n (κ ⊕ Fin 2) ℝ)
    (c ε t : ℝ) : Matrix m n ℝ :=
  Real.exp (c * t) • turningData W Z ε t

/-- The field `F(t, X) = c X + e^{c t} Ȧ₀(t)`. -/
noncomputable def growthField (W : Matrix m (κ ⊕ Fin 2) ℝ) (Z : Matrix n (κ ⊕ Fin 2) ℝ)
    (c ε t : ℝ) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  c • X + Real.exp (c * t) • turningDeriv W Z ε t

variable {W : Matrix m (κ ⊕ Fin 2) ℝ} {Z : Matrix n (κ ⊕ Fin 2) ℝ}

omit [Fintype κ] in
/-- The field is `c`-Lipschitz. -/
theorem isLipschitzField_growthField {c : ℝ} (hc : 0 ≤ c) (ε : ℝ) :
    IsLipschitzField (growthField W Z c ε) c := by
  intro t x y
  refine le_of_eq ?_
  rw [growthField, growthField, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hc]

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (c * s)) (Real.exp (c * t) * c) t := by
  simpa using ((hasDerivAt_id t).const_mul c).exp

theorem hasDerivAt_growthData (c ε t : ℝ) :
    HasDerivAt (growthData W Z c ε) (growthField W Z c ε t (growthData W Z c ε t)) t := by
  have h := (hasDerivAt_exp_mul c t).smul (hasDerivAt_turningData (W := W) (Z := Z) ε t)
  refine h.congr_deriv ?_
  rw [growthField, growthData, smul_smul, mul_comm c (Real.exp (c * t)), add_comm]

/-- The data solve `Ȧ = F(t, A)`. -/
theorem odeSolution_growthData (c ε T : ℝ) :
    ODESolution (growthField W Z c ε) (growthData W Z c ε) 0 T :=
  ⟨fun t _ => (hasDerivAt_growthData c ε t).continuousAt.continuousWithinAt,
    fun t _ => (hasDerivAt_growthData c ε t).hasDerivWithinAt⟩

theorem hasDerivAt_growthState (c t : ℝ) :
    HasDerivAt (growthState W Z c)
      (c • growthState W Z c t + Real.exp (c * t) • blockEmbed W Z (involuteStateDeriv t)) t := by
  have h := (hasDerivAt_exp_mul c t).smul (hasDerivAt_turningState (W := W) (Z := Z) t)
  refine h.congr_deriv ?_
  rw [growthState, smul_smul, mul_comm c (Real.exp (c * t)), add_comm]

variable [DecidableEq κ]

/-- **The states factor as `Y(t) = L(t) (e^{c t} 1) Rᵀ`** with the frames of `turningState`. -/
theorem growthState_eq_mul_mul_transpose (c t : ℝ) :
    growthState W Z c t = turningFrame W t *
      (Real.exp (c * t) • (1 : Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) ℝ)) * (turningCoframe Z)ᵀ := by
  rw [growthState, turningState_eq_mul_transpose, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul]

private lemma isUnit_det_exp_smul_one (c t : ℝ) :
    IsUnit (Real.exp (c * t) • (1 : Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) ℝ)).det := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  exact isUnit_iff_ne_zero.2 (pow_ne_zero _ (Real.exp_pos _).ne')

/-- The tangent projector at `e^{c t} Y₀(t)` is the tangent projector at `Y₀(t)`. -/
theorem tangentProjAt_growthState (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) (c t : ℝ) :
    tangentProjAt (growthState W Z c t) = tangentProjAt (turningState W Z t) := by
  have hU := transpose_turningFrame_mul_self hW t
  have hV := transpose_turningCoframe_mul_self hZ
  have e : turningFrame W t * (turningCoframe Z)ᵀ =
      turningFrame W t * (1 : Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) ℝ) * (turningCoframe Z)ᵀ := by
    rw [Matrix.mul_one]
  rw [growthState_eq_mul_mul_transpose,
    tangentProjAt_eq_tangentProj hU hV (isUnit_det_exp_smul_one c t),
    turningState_eq_mul_transpose, e, tangentProjAt_eq_tangentProj hU hV (by simp)]

theorem rank_growthState (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) (c t : ℝ) :
    (growthState W Z c t).rank = Fintype.card κ + 1 := by
  rw [growthState, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (Real.exp_pos _).ne'), rank_turningState hW hZ]

/-- The projected field along the states: `P(Y) F(t, Y) = c Y + e^{c t} Ẏ₀`. -/
theorem tangentProjAt_growthField_growthState (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) (c ε t : ℝ) :
    tangentProjAt (growthState W Z c t) (growthField W Z c ε t (growthState W Z c t)) =
      c • growthState W Z c t + Real.exp (c * t) • blockEmbed W Z (involuteStateDeriv t) := by
  rw [growthField, map_add, map_smul, map_smul, tangentProjAt_self,
    tangentProjAt_growthState hW hZ, tangentProjAt_turningDeriv hW hZ]

/-- **The states solve the projected equation of rank `κ + 1`** for the field `F`. -/
theorem isDLRASolution_growthState (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) (c ε T : ℝ) :
    IsDLRASolution (Fintype.card κ + 1) (growthField W Z c ε) (growthState W Z c) 0 T := by
  refine ⟨⟨fun t _ => (hasDerivAt_growthState c t).continuousAt.continuousWithinAt,
    fun t _ => ?_⟩, fun t _ => rank_growthState hW hZ c t⟩
  rw [tangentProjAt_growthField_growthState hW hZ]
  exact (hasDerivAt_growthState c t).hasDerivWithinAt

/-- **The exact error:** `‖A(t) - Y(t)‖ = e^{c t} ε √(1 + t²)`. -/
theorem norm_growthData_sub (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (c t : ℝ) :
    ‖growthData W Z c ε t - growthState W Z c t‖ = Real.exp (c * t) * (ε * √(1 + t ^ 2)) := by
  rw [growthData, growthState, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), norm_turningData_sub hW hZ hε]

/-- The normal part of the data at `Y(t)` has norm `e^{c t} ε`. -/
theorem norm_growthData_sub_tangentProjAt (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) {ε : ℝ}
    (hε : 0 ≤ ε) (c t : ℝ) :
    ‖growthData W Z c ε t - tangentProjAt (growthState W Z c t) (growthData W Z c ε t)‖ =
      Real.exp (c * t) * ε := by
  rw [tangentProjAt_growthState hW hZ, growthData, map_smul, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_turningData_sub_tangentProjAt hW hZ hε]

/-- The tangential part of the initial error vanishes. -/
theorem tangentProjAt_growthData_zero_sub (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) (c ε : ℝ) :
    tangentProjAt (growthState W Z c 0) (growthData W Z c ε 0 - growthState W Z c 0) = 0 := by
  rw [tangentProjAt_growthState hW hZ, growthData, growthState, ← smul_sub, map_smul,
    tangentProjAt_turningData_zero_sub hW hZ, smul_zero]

/-- **The bound with Lipschitz constant `c` on this instance.** The hypotheses of
`norm_sub_le_of_isDLRASolution_of_factors` hold with `L = c`, frame speed `ω = 1` and normal part
`e^{c t} ε`; the bound is `e^{c T} ε (1 + (1 + c) T)`, against the exact error
`e^{c T} ε √(1 + T²)` of `norm_growthData_sub`. The term `c T` of the bound is not attained. -/
theorem norm_growthData_sub_le (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) {c ε T : ℝ} (hc : 0 ≤ c)
    (hε : 0 ≤ ε) (hT : 0 ≤ T) :
    ‖growthData W Z c ε T - growthState W Z c T‖ ≤
      Real.exp (c * T) * ε * (1 + (1 + c) * T) := by
  classical
  have h := norm_sub_le_of_isDLRASolution_of_factors (U := turningFrame W)
    (U' := turningFrameDeriv W)
    (S := fun t => Real.exp (c * t) • (1 : Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) ℝ))
    (V := fun _ => turningCoframe Z) (V' := fun _ => 0) (ω := fun _ => 1)
    (g := fun t => (c + 1) * (Real.exp (c * t) * ε)) hT hc (isLipschitzField_growthField hc ε)
    (isDLRASolution_growthState hW hZ c ε T) (odeSolution_growthData c ε T)
    (fun t _ => growthState_eq_mul_mul_transpose c t)
    (fun t _ => isUnit_det_exp_smul_one c t)
    (fun t _ => transpose_turningFrame_mul_self hW t)
    (fun t _ => transpose_turningCoframe_mul_self hZ)
    (fun t _ => (hasDerivAt_turningFrame t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_turningFrame t).hasDerivWithinAt)
    continuousOn_const
    (fun t _ => hasDerivWithinAt_const t (Ici t) (turningCoframe Z))
    (fun _ _ => zero_le_one)
    (fun t _ => specNorm_turningFrameDeriv_sq_add_le hW Z t)
    (continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const))
    (fun t _ => le_of_eq (by rw [norm_growthData_sub_tangentProjAt hW hZ hε]))
    (fun t _ => mul_nonneg (by linarith) (mul_nonneg (Real.exp_pos _).le hε))
  rw [norm_growthData_sub_tangentProjAt hW hZ hε, tangentProjAt_growthData_zero_sub hW hZ,
    norm_zero, mul_zero, zero_add] at h
  have hint : ∀ t : ℝ, Real.exp (c * (T - t)) * ((c + 1) * (Real.exp (c * t) * ε)) =
      (c + 1) * ε * Real.exp (c * T) := by
    intro t
    rw [show c * T = c * (T - t) + c * t by ring, Real.exp_add]
    ring
  simp only [hint, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  exact h.trans (le_of_eq (by ring))

/-- Non-vacuity in rank `2` for `4 × 3` matrices with Lipschitz constant `c = 1/2`: frames exist,
the field is `1/2`-Lipschitz and depends on the state, the state has rank `2` and solves the
projected equation, the data solve the equation, the error is `e^{T/2} ε √(1 + T²)` and the bound
of `norm_sub_le_of_isDLRASolution_of_factors` is `e^{T/2} ε (1 + (3/2) T)`. -/
example : ∃ (W : Matrix (Fin 4) (Fin 1 ⊕ Fin 2) ℝ) (Z : Matrix (Fin 3) (Fin 1 ⊕ Fin 2) ℝ),
    IsLipschitzField (growthField W Z (1 / 2) (1 / 10)) (1 / 2) ∧
    IsDLRASolution 2 (growthField W Z (1 / 2) (1 / 10)) (growthState W Z (1 / 2)) 0 7 ∧
    ODESolution (growthField W Z (1 / 2) (1 / 10)) (growthData W Z (1 / 2) (1 / 10)) 0 7 ∧
    ‖growthData W Z (1 / 2) (1 / 10) 7 - growthState W Z (1 / 2) 7‖ =
      Real.exp (1 / 2 * 7) * (1 / 10 * √(1 + 7 ^ 2)) ∧
    ‖growthData W Z (1 / 2) (1 / 10) 7 - growthState W Z (1 / 2) 7‖ ≤
      Real.exp (1 / 2 * 7) * (1 / 10) * (1 + (1 + 1 / 2) * 7) := by
  obtain ⟨W, hW⟩ := ObliqueProjectorRankLowerBound.exists_frames (p := Fin 4) (κ := Fin 1)
    (by simp)
  obtain ⟨Z, hZ⟩ := ObliqueProjectorRankLowerBound.exists_frames (p := Fin 3) (κ := Fin 1)
    (by simp)
  have hε : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hc : (0 : ℝ) ≤ 1 / 2 := by norm_num
  exact ⟨W, Z, isLipschitzField_growthField hc _,
    by simpa using isDLRASolution_growthState hW hZ (1 / 2) (1 / 10) 7,
    odeSolution_growthData _ _ 7, norm_growthData_sub hW hZ hε _ 7,
    norm_growthData_sub_le hW hZ hc hε (by norm_num)⟩

/-- The Moore–Penrose inverse of the state `Y(t) = L(t) (e^{c t} 1) Rᵀ` is `e^{-c t} R L(t)ᵀ`, of
spectral norm at most `e^{-c t}`. -/
theorem specNorm_pinv_growthState_le [DecidableEq m] [DecidableEq n] (hW : Wᵀ * W = 1)
    (hZ : Zᵀ * Z = 1) (c t : ℝ) :
    specNorm (growthState W Z c t).pinv ≤ Real.exp (-(c * t)) := by
  have hinv : (Real.exp (c * t) • (1 : Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) ℝ))⁻¹ =
      Real.exp (-(c * t)) • (1 : Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_smul])
  rw [growthState_eq_mul_mul_transpose, Matrix.pinv_mul_mul_transpose
    (transpose_turningFrame_mul_self hW t) (transpose_turningCoframe_mul_self hZ)
    (isUnit_det_exp_smul_one c t), hinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    specNorm_eq_l2]
  have h : specNorm (turningCoframe Z * (turningFrame W t)ᵀ) ≤ 1 :=
    calc specNorm (turningCoframe Z * (turningFrame W t)ᵀ)
        ≤ specNorm (turningCoframe Z) * specNorm (turningFrame W t)ᵀ := specNorm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul
          (specNorm_le_one_of_orthonormal (transpose_turningCoframe_mul_self hZ))
          (by
            rw [specNorm_transpose]
            exact specNorm_le_one_of_orthonormal (transpose_turningFrame_mul_self hW t))
          (specNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [specNorm_eq_l2] at h
  open scoped Matrix.Norms.L2Operator in
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le h

/-- The bound `e^{c T} ε (1 + (1 + c) T)` of `norm_growthData_sub_le` from the theorem for
solutions of constant rank, without factors: the hypotheses of
`norm_sub_le_of_isDLRASolution_of_specNorm_pinv_sub_smul` (and through it of
`norm_sub_le_of_isDLRASolution`) hold with Lipschitz constant `L = c`, `γ = c`, frame speed
`ω = 1` and normal part `e^{c t} ε`, since `‖Y⁺‖₂ ≤ e^{-c t}` and `‖Ẏ - c Y‖ = e^{c t}`. -/
example (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) {c ε T : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hT : 0 ≤ T) :
    ‖growthData W Z c ε T - growthState W Z c T‖ ≤
      Real.exp (c * T) * ε * (1 + (1 + c) * T) := by
  classical
  have h := norm_sub_le_of_isDLRASolution_of_specNorm_pinv_sub_smul (γ := fun _ => c)
    (ω := fun _ => 1) (g := fun t => (c + 1) * (Real.exp (c * t) * ε)) hT hc
    (isLipschitzField_growthField hc ε) (isDLRASolution_growthState hW hZ c ε T)
    (odeSolution_growthData c ε T)
    (fun t _ => by
      rw [tangentProjAt_growthField_growthState hW hZ, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_blockEmbed hW hZ,
        norm_involuteStateDeriv, mul_one]
      calc specNorm (growthState W Z c t).pinv * Real.exp (c * t)
          ≤ Real.exp (-(c * t)) * Real.exp (c * t) :=
            mul_le_mul_of_nonneg_right (specNorm_pinv_growthState_le hW hZ c t)
              (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    (continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const))
    (fun t _ => le_of_eq (by rw [norm_growthData_sub_tangentProjAt hW hZ hε]))
    (fun t _ => mul_nonneg (by linarith) (mul_nonneg (Real.exp_pos _).le hε))
  rw [norm_growthData_sub_tangentProjAt hW hZ hε, tangentProjAt_growthData_zero_sub hW hZ,
    norm_zero, mul_zero, zero_add] at h
  have hint : ∀ t : ℝ, Real.exp (c * (T - t)) * ((c + 1) * (Real.exp (c * t) * ε)) =
      (c + 1) * ε * Real.exp (c * T) := by
    intro t
    rw [show c * T = c * (T - t) + c * t by ring, Real.exp_add]
    ring
  simp only [hint, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  exact h.trans (le_of_eq (by ring))

end LeanDLRA.TurningFrameGrowthExample
