import LeanDLRA.Research.ObliqueProjectorLowerBound
import LeanDLRA.Analysis.GronwallInner

/-!
# The error of the projected equation along a turning tangent space, without exponential factor

For a field that does not depend on the state, `F(t, Z) = Ȧ(t)`, the error `D = A - Y` of a
solution `Y` of the projected equation `Ẏ = P(Y) Ȧ` satisfies `Ḋ = (1 - P(Y)) Ȧ`, so
`P(Y) Ḋ = 0`. The tangential part `P(Y) D` then changes only because the projector turns: with a
curve `t ↦ P(t)` of orthogonal projectors, `P Ṗ P = 0` (from `P² = P`), hence

  `½ (‖P D‖²)' = ⟪P D, Ṗ D⟫ = ⟪P D, P Ṗ (1 - P) D⟫ ≤ ‖P D‖ · ω · ‖(1 - P) D‖`

whenever `‖P Ṗ (1 - P) x‖ ≤ ω ‖(1 - P) x‖`, and the inner-product Grönwall inequality with rate
zero gives

  `‖P(b) D(b)‖ ≤ ‖P(a) D(a)‖ + ∫ₐᵇ ω ‖(1 - P) D‖`,   `‖D(b)‖ ≤ ‖(1 - P(b)) D(b)‖ + ‖P(b) D(b)‖`.

There is no exponential factor and no normal velocity: the error is the normal part at the end
plus the tangential part at the start plus the integral of the frame speed `ω` times the normal
part `‖(1 - P(Y)) A‖`. For the projected
equation of rank `r` and `Y = U S Vᵀ` the best `ω` is the frame speed
`‖P⊥ Ṗ P‖ = (‖P_U⊥ U̇‖₂² + ‖P_V⊥ V̇‖₂²)^{1/2}`; this formula is not proved here, `ω` is a
hypothesis. The derivative of `t ↦ tangentProjAt (Y t)` is also a hypothesis: it is not derived
from the derivative of `Y`.

On the involute family of `LeanDLRA/Research/RankStatePrice.lean` (`2 × 2`, rank one) the
hypotheses hold with `ω = 1`, the normal part is `ε` at all times, and the bound reads
`‖A(T) - Y(T)‖ ≤ ε (1 + T)`; the exact error there is `ε √(1 + T²)`. This is the only instance
in this file. The column projector of the family is `rotProj` of
`LeanDLRA/DLRA/QuasiOptimalitySpeedSharp.lean`, and its row projector is `rotProj 0`.

## Main results

* `TurningFrameUpperBound.norm_apply_le_add_integral`: the bound for a curve of orthogonal
  projectors and a curve `D` with `P Ḋ = 0`.
* `TurningFrameUpperBound.norm_sub_le_of_isDLRASolution`: the bound for the projected equation
  with a state-independent field.
* `TurningFrameUpperBoundExample.hasDerivAt_involuteProj`,
  `TurningFrameUpperBoundExample.norm_involuteProj_involuteProjDeriv_le`: the projector curve of
  the involute family, its derivative, and the frame speed `1`.
-/

open Set MeasureTheory Real
open scoped RealInnerProductSpace Matrix LeanDLRA.Frobenius

namespace LeanDLRA.TurningFrameUpperBound

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **`P Ṗ P = 0`** for a curve of idempotents with a right derivative `P'` at `t`. -/
theorem apply_deriv_apply_eq_zero {P : ℝ → E →L[ℝ] E} {P' : E →L[ℝ] E} {t : ℝ}
    (hidem : ∀ s x, P s (P s x) = P s x) (hP : HasDerivWithinAt P P' (Ici t) t) (x : E) :
    P t (P' (P t x)) = 0 := by
  have hfun : (fun s => (P s).comp (P s)) = P := by
    funext s
    ext y
    exact hidem s y
  have h1 := hP.clm_comp hP
  rw [hfun] at h1
  have e := (uniqueDiffWithinAt_Ici t).eq_deriv _ h1 hP
  have hx := congrArg (fun L : E →L[ℝ] E => L (P t x)) e
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, hidem] at hx
  simpa using hx

/-- **The tangential error grows only through the turning of the projector.** Let `P(t)` be
orthogonal projectors, continuous on `[a, b]` with right derivatives `P'(t)` on `[a, b)`, and `D`
continuous on `[a, b]` with right derivatives `D'(t)` such that `P(t) D'(t) = 0`. If
`‖P(t) P'(t) (x - P(t) x)‖ ≤ ω(t) ‖x - P(t) x‖` for all `x` and `ω(t) ‖D(t) - P(t) D(t)‖ ≤ g(t)`
with `g` continuous and nonnegative, then `‖P(b) D(b)‖ ≤ ‖P(a) D(a)‖ + ∫ₐᵇ g`. -/
theorem norm_apply_le_add_integral {P P' : ℝ → E →L[ℝ] E} {D D' : ℝ → E} {ω g : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hP : ∀ t, IsOrthProj (P t)) (hPc : ContinuousOn P (Icc a b))
    (hP' : ∀ t ∈ Ico a b, HasDerivWithinAt P (P' t) (Ici t) t)
    (hDc : ContinuousOn D (Icc a b)) (hD' : ∀ t ∈ Ico a b, HasDerivWithinAt D (D' t) (Ici t) t)
    (hPD : ∀ t ∈ Ico a b, P t (D' t) = 0)
    (hω : ∀ t ∈ Ico a b, ∀ x, ‖P t (P' t (x - P t x))‖ ≤ ω t * ‖x - P t x‖)
    (hg : Continuous g) (hgω : ∀ t ∈ Ico a b, ω t * ‖D t - P t (D t)‖ ≤ g t)
    (hg0 : ∀ t ∈ Ico a b, 0 ≤ g t) :
    ‖P b (D b)‖ ≤ ‖P a (D a)‖ + ∫ t in a..b, g t := by
  have hf : ContinuousOn (fun t => P t (D t)) (Icc a b) := hPc.clm_apply hDc
  have hf' : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t => P t (D t)) (P' t (D t)) (Ici t) t := by
    intro t ht
    have h := (hP' t ht).clm_apply (hD' t ht)
    rwa [hPD t ht, add_zero] at h
  have bound : ∀ t ∈ Ico a b, ⟪P t (D t), P' t (D t)⟫ ≤
      ((fun _ : ℝ => (0 : ℝ)) t * ‖P t (D t)‖ + g t) * ‖P t (D t)‖ := by
    intro t ht
    have hz := apply_deriv_apply_eq_zero (fun s x => (hP s).idem x) (hP' t ht) (D t)
    have e1 : P t (P' t (D t)) = P t (P' t (D t - P t (D t))) := by
      rw [map_sub, map_sub, hz, sub_zero]
    have e2 : ⟪P t (D t), P' t (D t)⟫ = ⟪P t (D t), P t (P' t (D t - P t (D t)))⟫ := by
      rw [← e1, ← (hP t).symm, (hP t).idem]
    calc ⟪P t (D t), P' t (D t)⟫ = ⟪P t (D t), P t (P' t (D t - P t (D t)))⟫ := e2
      _ ≤ ‖P t (D t)‖ * ‖P t (P' t (D t - P t (D t)))‖ := real_inner_le_norm _ _
      _ ≤ ‖P t (D t)‖ * (ω t * ‖D t - P t (D t)‖) :=
        mul_le_mul_of_nonneg_left (hω t ht _) (norm_nonneg _)
      _ ≤ ‖P t (D t)‖ * g t := mul_le_mul_of_nonneg_left (hgω t ht) (norm_nonneg _)
      _ = _ := by ring
  have h := norm_le_exp_integral_mul_add_integral_exp_integral_mul_of_inner_le
    continuous_const hg hg0 hf hf' le_rfl bound b ⟨hab, le_rfl⟩
  simpa using h

end Abstract

/-! ### The projected equation -/

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **The error of the projected equation without exponential factor.** Let `Y` be a solution of
rank `r` of `Ẏ = P(Y) Ȧ` on `[a, b]` (the field `Ȧ` does not depend on the state), `A` a solution
of `Ȧ`, and suppose `t ↦ P(Y(t))` is continuous on `[a, b]` with right derivatives `P'(t)` on
`[a, b)`, with frame speed `‖P P' (x - P x)‖ ≤ ω ‖x - P x‖`. Then for every continuous
`g ≥ ω ‖A - P(Y) A‖`

  `‖A(b) - Y(b)‖ ≤ ‖A(b) - P(Y(b)) A(b)‖ + ‖P(Y(a)) (A(a) - Y(a))‖ + ∫ₐᵇ g`:

the normal part at the end, the tangential part at the start, and the frame speed times the
normal part. There is no exponential factor. Only the differential equation of `Y` is used, not
its rank. -/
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
      ∫ t in a..b, g t := by
  have hN : ∀ t, A t - Y t - tangentProjAt (Y t) (A t - Y t) =
      A t - tangentProjAt (Y t) (A t) := fun t => by
    rw [map_sub, tangentProjAt_self]
    abel
  have h := norm_apply_le_add_integral (P := fun t => tangentProjAt (Y t)) (D := fun t => A t - Y t)
    (D' := fun t => A' t - tangentProjAt (Y t) (A' t)) hab
    (fun t => isOrthProj_tangentProjAt (Y t)) hPc hP' (hA.cont.sub hY.1.cont)
    (fun t ht => (hA.deriv t ht).sub (hY.1.deriv t ht))
    (fun t _ => by rw [map_sub, (isOrthProj_tangentProjAt (Y t)).idem, sub_self]) hω hg
    (fun t ht => by rw [hN]; exact hgω t ht) hg0
  calc ‖A b - Y b‖ = ‖(A b - Y b - tangentProjAt (Y b) (A b - Y b)) +
        tangentProjAt (Y b) (A b - Y b)‖ := by rw [sub_add_cancel]
    _ ≤ ‖A b - Y b - tangentProjAt (Y b) (A b - Y b)‖ + ‖tangentProjAt (Y b) (A b - Y b)‖ :=
        norm_add_le _ _
    _ ≤ _ := by rw [hN]; linarith

end LeanDLRA.TurningFrameUpperBound

/-! ### The involute family: the projector curve and its frame speed -/

namespace LeanDLRA.TurningFrameUpperBoundExample

open LeanDLRA.QuasiOptimalitySpeedExample LeanDLRA.RankStatePriceExample
  LeanDLRA.ObliqueProjectorLowerBoundExample LeanDLRA.TurningFrameUpperBound

/-- The tangent projector `Z ↦ u uᵀ Z + Z e₁ e₁ᵀ - u uᵀ Z e₁ e₁ᵀ` along the involute state
`u(t) e₁ᵀ`, with `u uᵀ = rotProj t` and `e₁ e₁ᵀ = rotProj 0`. -/
noncomputable def involuteProj (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  Frobenius.mulCLM (rotProj t) + Frobenius.rightMulCLM (rotProj 0) -
    (Frobenius.mulCLM (rotProj t)).comp (Frobenius.rightMulCLM (rotProj 0))

/-- The derivative of the projector curve. -/
noncomputable def involuteProjDeriv (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  Frobenius.mulCLM (rotProjDeriv t) -
    (Frobenius.mulCLM (rotProjDeriv t)).comp (Frobenius.rightMulCLM (rotProj 0))

/-- **The projector curve of the involute state is `involuteProj`.** -/
theorem tangentProjAt_involuteState (t : ℝ) : tangentProjAt (involuteState t) = involuteProj t := by
  rw [involuteState_eq, tangentProjAt_eq_tangentProj (rotCol_transpose_mul_self t)
    (rotCol_transpose_mul_self 0) (by simp)]
  refine ContinuousLinearMap.ext fun Z => ?_
  rw [tangentProj_apply]
  simp only [involuteProj, _root_.sub_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, Frobenius.mulCLM_apply, Frobenius.rightMulCLM_apply,
    rotProj, Matrix.mul_assoc]

/-- **The projector curve is differentiable.** -/
theorem hasDerivAt_involuteProj (t : ℝ) : HasDerivAt involuteProj (involuteProjDeriv t) t := by
  have h1 : HasDerivAt (fun s => (Frobenius.mulCLM (rotProj s) :
      Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ))
      (Frobenius.mulCLM (rotProjDeriv t)) t :=
    (Frobenius.mulCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ →L[ℝ]
      Matrix (Fin 2) (Fin 2) ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_rotProj t)
  have h2 := h1.clm_comp (hasDerivAt_const t (Frobenius.rightMulCLM (rotProj 0) :
      Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ))
  have h3 := (h1.add_const (Frobenius.rightMulCLM (rotProj 0) :
      Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ)).sub h2
  refine h3.congr_deriv ?_
  simp [involuteProjDeriv]

lemma continuous_involuteProj : Continuous involuteProj :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_involuteProj t).continuousAt

/-- The normal part of `X` at `u(t) e₁ᵀ` is `⟪N(t), X⟫ N(t)`. -/
lemma sub_involuteProj (t : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    X - involuteProj t X = ⟪loopNormal t, X⟫ • loopNormal t := by
  have hs := Real.sin_sq_add_cos_sq t
  rw [inner_loopNormal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [involuteProj, rotProj_eq_of, loopNormal, Matrix.mul_apply,
      Fin.sum_univ_two, -Matrix.cons_mul]
  · linear_combination (-X 0 1) * hs
  · linear_combination (-X 1 1) * hs

lemma involuteProjDeriv_loopNormal (t : ℝ) : involuteProjDeriv t (loopNormal t) = loopSide t := by
  have hs := Real.sin_sq_add_cos_sq t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [involuteProjDeriv, rotProjDeriv, rotProj_eq_of, loopNormal, loopSide,
      Matrix.mul_apply, Fin.sum_univ_two, -Matrix.cons_mul]
  · linear_combination Real.cos t * hs
  · linear_combination Real.sin t * hs

lemma involuteProj_loopSide (t : ℝ) : involuteProj t (loopSide t) = loopSide t := by
  have hs := Real.sin_sq_add_cos_sq t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [involuteProj, rotProj_eq_of, loopSide, Matrix.mul_apply,
      Fin.sum_univ_two, -Matrix.cons_mul]
  · linear_combination Real.cos t * hs
  · linear_combination Real.sin t * hs

/-- **The frame speed of the involute state is at most `1`:** `‖P P' (X - P X)‖ ≤ ‖X - P X‖`. -/
theorem norm_involuteProj_involuteProjDeriv_le (t : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖involuteProj t (involuteProjDeriv t (X - involuteProj t X))‖ ≤ 1 * ‖X - involuteProj t X‖ := by
  rw [sub_involuteProj, map_smul, map_smul, involuteProjDeriv_loopNormal, involuteProj_loopSide,
    norm_smul, norm_smul, norm_loopSide, norm_loopNormal, one_mul]

/-- The normal part of the involute data is `ε`. -/
lemma norm_involuteData_sub_involuteProj {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    ‖involuteData ε t - involuteProj t (involuteData ε t)‖ = ε := by
  have h : ⟪loopNormal t, involuteData ε t⟫ = ε := by
    rw [inner_loopNormal]
    simp only [involuteData, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    linear_combination ε * Real.sin_sq_add_cos_sq t
  rw [sub_involuteProj, h, norm_smul, norm_loopNormal, mul_one, Real.norm_eq_abs,
    abs_of_nonneg hε]

/-- The tangential part of the initial error vanishes. -/
lemma involuteProj_zero_sub (ε : ℝ) :
    involuteProj 0 (involuteData ε 0 - involuteState 0) = 0 := by
  have e : involuteData ε 0 - involuteState 0 = ε • loopNormal 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [involuteData, involuteState, loopNormal]
  have hN := sub_involuteProj 0 (loopNormal 0)
  rw [inner_loopNormal_self, one_smul, sub_eq_self] at hN
  rw [e, map_smul, hN, smul_zero]

/-- Non-vacuity of `apply_deriv_apply_eq_zero`: `P P' P = 0` along the involute state. -/
example (t : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    involuteProj t (involuteProjDeriv t (involuteProj t X)) = 0 :=
  apply_deriv_apply_eq_zero (fun s Z => by
    rw [← tangentProjAt_involuteState]
    exact (isOrthProj_tangentProjAt _).idem Z) (hasDerivAt_involuteProj t).hasDerivWithinAt X

/-- Non-vacuity of `norm_apply_le_add_integral` and `norm_sub_le_of_isDLRASolution` on the
involute family, with frame speed `ω = 1` and normal part `ε`: the tangential error is at most
`ε T` and the error at most `ε (1 + T)`, against the exact error `ε √(1 + T²)`. -/
example {ε T : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) :
    ‖involuteProj T (involuteData ε T - involuteState T)‖ ≤ ε * T ∧
      ‖involuteData ε T - involuteState T‖ ≤ ε + ε * T := by
  have hP : ∀ t, IsOrthProj (involuteProj t) := fun t => by
    rw [← tangentProjAt_involuteState]
    exact isOrthProj_tangentProjAt _
  have hY := isDLRASolution_involuteState ε T
  have hA := odeSolution_involuteData ε T
  have h1 := norm_apply_le_add_integral (P := involuteProj) (P' := involuteProjDeriv)
    (D := fun t => involuteData ε t - involuteState t)
    (D' := fun t => involuteDeriv ε t - involuteProj t (involuteDeriv ε t))
    (ω := fun _ => 1) (g := fun _ => ε) hT hP continuous_involuteProj.continuousOn
    (fun t _ => (hasDerivAt_involuteProj t).hasDerivWithinAt) (hA.cont.sub hY.1.cont)
    (fun t ht => by
      have h := (hA.deriv t ht).sub (hY.1.deriv t ht)
      beta_reduce at h
      rw [tangentProjAt_involuteState] at h
      exact h)
    (fun t _ => by simp only [map_sub, (hP t).idem, sub_self])
    (fun t _ X => norm_involuteProj_involuteProjDeriv_le t X) continuous_const
    (fun t _ => by
      have e : involuteData ε t - involuteState t - involuteProj t
          (involuteData ε t - involuteState t) = involuteData ε t -
            involuteProj t (involuteData ε t) := by
        rw [map_sub, ← tangentProjAt_involuteState t, tangentProjAt_self]
        abel
      simp only [e, norm_involuteData_sub_involuteProj hε, one_mul, le_refl])
    (fun _ _ => hε)
  have h2 := norm_sub_le_of_isDLRASolution (P' := involuteProjDeriv) (ω := fun _ => 1)
    (g := fun _ => ε) hT hY hA
    (by simp_rw [tangentProjAt_involuteState]; exact continuous_involuteProj.continuousOn)
    (fun t _ => by
      simp_rw [tangentProjAt_involuteState]
      exact (hasDerivAt_involuteProj t).hasDerivWithinAt)
    (fun t _ X => by
      simp only [tangentProjAt_involuteState]
      exact norm_involuteProj_involuteProjDeriv_le t X) continuous_const
    (fun t _ => by
      simp only [tangentProjAt_involuteState, norm_involuteData_sub_involuteProj hε, one_mul,
        le_refl])
    (fun _ _ => hε)
  simp only [tangentProjAt_involuteState, norm_involuteData_sub_involuteProj hε,
    involuteProj_zero_sub, norm_zero, add_zero, zero_add, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at h1 h2
  constructor
  · linarith
  · linarith

end LeanDLRA.TurningFrameUpperBoundExample
