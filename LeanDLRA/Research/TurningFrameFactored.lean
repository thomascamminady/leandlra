import LeanDLRA.Research.TurningFrameUpperBound
import LeanDLRA.Research.ObliqueProjectorRankLowerBound
import LeanDLRA.Matrix.Curvature

/-!
# The error of the projected equation in frame speed times normal part, for factored solutions

`LeanDLRA/Research/TurningFrameUpperBound.lean` bounds the error of the projected equation
`Ẏ = P(Y) Ȧ` for a field that does not depend on the state, under two hypotheses on the curve of
tangent projectors `t ↦ P(Y(t))`: a right derivative, and a bound `ω` on the frame speed. This
file removes both for solutions given by orthonormal factors, and admits a Lipschitz field.

For curves `Pu(t)`, `Q(t)` of orthogonal projector matrices with derivatives `Pu'`, `Q'`, the
projector `P(t) Z = Pu Z + Z Q - Pu Z Q` has the derivative
`P' Z = Pu' Z + Z Q' - Pu' Z Q - Pu Z Q'` (`hasDerivWithinAt_tangent`), and on a normal vector
`N = (1 - Pu) N (1 - Q)`

  `P P' N = Pu Pu' N + N Q' Q`,   `‖P P' N‖² = ‖Pu Pu' N‖² + ‖N Q' Q‖²`,

two orthogonal terms, so that `‖P P' N‖ ≤ ω ‖N‖` as soon as
`‖Pu Pu' (1 - Pu)‖₂² + ‖(1 - Q) Q' Q‖₂² ≤ ω²` in the spectral norm (`norm_tangent_deriv_le`). For
`Pu = U Uᵀ`, `Q = V Vᵀ` with orthonormal `U`, `V` these two spectral norms are at most
`‖(1 - U Uᵀ) U̇‖₂` and `‖(1 - V Vᵀ) V̇‖₂` (`specNorm_frame_le`, `specNorm_coframe_le`). Only this
inequality is proved here; that it is an equality for the operator norm of `P P' (1 - P)` is not.

On the manifold of matrices of rank `r`, `P P' N` is the Weingarten map in the direction `Ẏ`
applied to the normal vector `N`, and the two orthogonal terms are its two blocks
([FepponLermusiaux2018, Proposition 22], [SeguinCerutiKressner2024, Proposition 5],
[CarrelVanzan2026, Lemma 4.13]); the statements of this file are for curves of projector
matrices, without a manifold. The frame speed bounds the rate at which the tangent space rotates
along the trajectory, the quantity `‖DP_Y[Ẏ]‖` of [CarrelVanzan2026, Remark 4.17].

For an `L`-Lipschitz field `F`, a solution `A` of `Ȧ = F(t, A)` and a solution `Y` of
`Ẏ = P(Y) F(t, Y)`, the error `D = A - Y` has `P(Y) Ḋ = P(Y) (F(t, A) - F(t, Y))`, of norm at
most `L ‖D‖`, and the inner-product Grönwall inequality with rate `L` gives

  `‖P(b) D(b)‖ ≤ e^{L (b - a)} ‖P(a) D(a)‖ + ∫ₐᵇ e^{L (b - t)} (L + ω) ‖(1 - P) A‖ dt`,
  `‖D(b)‖ ≤ ‖(1 - P(b)) A(b)‖ + ‖P(b) D(b)‖`.

The exponential factor contains the Lipschitz constant only, not the frame speed.

On the states `turningState` of `LeanDLRA/Research/ObliqueProjectorRankLowerBound.lean` (rank
`κ + 1` in `m × n` matrices, `κ` frozen modes, the remaining left singular direction turning at
unit speed) with the embedded involute data, the hypotheses hold with `ω = 1` and normal part
`ε`; the bound reads `‖A(T) - Y(T)‖ ≤ ε (1 + T)`, the exact error is `ε √(1 + T²)`, and the data
stay within `ε` of the matrices of rank at most `κ + 1`. This instance is the `2 × 2` involute
family next to a fixed block of rank `κ`: one column turns and the row frame is constant, so the
row term of the frame speed is zero on it.

## References

* [FepponLermusiaux2018]
* [SeguinCerutiKressner2024]
* [CarrelVanzan2026]

## Main results

* `TurningFrameFactored.norm_apply_le_exp_mul_add_integral`: the bound for a curve of orthogonal
  projectors and a curve `D` with `‖P Ḋ‖ ≤ L ‖D‖`.
* `TurningFrameFactored.hasDerivWithinAt_tangent`, `tangent_deriv_apply_of_normal`,
  `norm_tangent_deriv_le`: the derivative of the tangent projector along curves of projector
  matrices, the identity `‖P P' N‖² = ‖Pu Pu' N‖² + ‖N Q' Q‖²` on normal vectors, and the frame
  speed.
* `TurningFrameFactored.norm_sub_le_of_isDLRASolution_of_rangeProj`: the bound for the projected
  equation, with hypotheses on the projectors onto the column and the row space of `Y`.
* `TurningFrameFactored.norm_sub_le_of_isDLRASolution_of_factors`: the same for `Y = U S Vᵀ` with
  differentiable orthonormal factors and frame speed `(‖P_U⊥ U̇‖₂² + ‖P_V⊥ V̇‖₂²)^{1/2} ≤ ω`.
* `TurningFrameFactoredExample.isDLRASolution_turningState`, `norm_turningData_sub`,
  `norm_turningData_sub_le`, `distLR_turningData_le`: the instance of rank `κ + 1`.
-/

open Set MeasureTheory Real
open scoped RealInnerProductSpace Matrix LeanDLRA.Frobenius

namespace LeanDLRA.TurningFrameFactored

open LeanDLRA.Curvature

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The tangential error along a turning projector, with a Lipschitz rate.** Let `P(t)` be
orthogonal projectors, continuous on `[a, b]` with right derivatives `P'(t)` on `[a, b)`, and `D`
continuous on `[a, b]` with right derivatives `D'(t)` such that `‖P(t) D'(t)‖ ≤ L ‖D(t)‖`. If
`‖P(t) P'(t) (x - P(t) x)‖ ≤ ω(t) ‖x - P(t) x‖` for all `x` and
`(L + ω(t)) ‖D(t) - P(t) D(t)‖ ≤ g(t)` with `g` continuous and nonnegative, then
`‖P(b) D(b)‖ ≤ e^{L (b - a)} ‖P(a) D(a)‖ + ∫ₐᵇ e^{L (b - t)} g(t) dt`. -/
theorem norm_apply_le_exp_mul_add_integral {P P' : ℝ → E →L[ℝ] E} {D D' : ℝ → E} {ω g : ℝ → ℝ}
    {L a b : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) (hP : ∀ t, IsOrthProj (P t))
    (hPc : ContinuousOn P (Icc a b))
    (hP' : ∀ t ∈ Ico a b, HasDerivWithinAt P (P' t) (Ici t) t)
    (hDc : ContinuousOn D (Icc a b)) (hD' : ∀ t ∈ Ico a b, HasDerivWithinAt D (D' t) (Ici t) t)
    (hPD : ∀ t ∈ Ico a b, ‖P t (D' t)‖ ≤ L * ‖D t‖)
    (hω : ∀ t ∈ Ico a b, ∀ x, ‖P t (P' t (x - P t x))‖ ≤ ω t * ‖x - P t x‖)
    (hg : Continuous g) (hgω : ∀ t ∈ Ico a b, (L + ω t) * ‖D t - P t (D t)‖ ≤ g t)
    (hg0 : ∀ t ∈ Ico a b, 0 ≤ g t) :
    ‖P b (D b)‖ ≤ Real.exp (L * (b - a)) * ‖P a (D a)‖ +
      ∫ t in a..b, Real.exp (L * (b - t)) * g t := by
  have hf : ContinuousOn (fun t => P t (D t)) (Icc a b) := hPc.clm_apply hDc
  have hf' : ∀ t ∈ Ico a b,
      HasDerivWithinAt (fun t => P t (D t)) (P' t (D t) + P t (D' t)) (Ici t) t :=
    fun t ht => (hP' t ht).clm_apply (hD' t ht)
  have bound : ∀ t ∈ Ico a b, ⟪P t (D t), P' t (D t) + P t (D' t)⟫ ≤
      ((fun _ : ℝ => L) t * ‖P t (D t)‖ + g t) * ‖P t (D t)‖ := by
    intro t ht
    have hz := TurningFrameUpperBound.apply_deriv_apply_eq_zero (fun s x => (hP s).idem x)
      (hP' t ht) (D t)
    have e1 : P t (P' t (D t)) = P t (P' t (D t - P t (D t))) := by
      rw [map_sub, map_sub, hz, sub_zero]
    have e2 : ⟪P t (D t), P' t (D t)⟫ = ⟪P t (D t), P t (P' t (D t - P t (D t)))⟫ := by
      rw [← e1, ← (hP t).symm, (hP t).idem]
    have h1 : ⟪P t (D t), P' t (D t)⟫ ≤ ‖P t (D t)‖ * (ω t * ‖D t - P t (D t)‖) := by
      rw [e2]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hω t ht _) (norm_nonneg _))
    have hD : ‖D t‖ ≤ ‖P t (D t)‖ + ‖D t - P t (D t)‖ := by
      have h := norm_add_le (P t (D t)) (D t - P t (D t))
      rwa [add_sub_cancel] at h
    have h2 : ⟪P t (D t), P t (D' t)⟫ ≤
        ‖P t (D t)‖ * (L * (‖P t (D t)‖ + ‖D t - P t (D t)‖)) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((hPD t ht).trans (mul_le_mul_of_nonneg_left hD hL)) (norm_nonneg _))
    have h3 := mul_le_mul_of_nonneg_left (hgω t ht) (norm_nonneg (P t (D t)))
    rw [inner_add_right]
    beta_reduce
    nlinarith
  have h := norm_le_exp_integral_mul_add_integral_exp_integral_mul_of_inner_le
    continuous_const hg hg0 hf hf' le_rfl bound b ⟨hab, le_rfl⟩
  have e : ∀ s : ℝ, (b - s) * L = L * (b - s) := fun s => mul_comm _ _
  simp only [intervalIntegral.integral_const, smul_eq_mul, e] at h
  exact h

end Abstract

/-! ### The projected equation with a Lipschitz field -/

section Projected

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **The error of the projected equation, Lipschitz field.** Let `F` be `L`-Lipschitz, `Y` a
solution of rank `r` of `Ẏ = P(Y) F(t, Y)` and `A` a solution of `Ȧ = F(t, A)` on `[a, b]`.
Suppose `t ↦ P(Y(t))` is continuous on `[a, b]` with right derivatives `P'(t)` on `[a, b)` and
frame speed `‖P P' (X - P X)‖ ≤ ω ‖X - P X‖`. Then for every continuous
`g ≥ (L + ω) ‖A - P(Y) A‖`

  `‖A(b) - Y(b)‖ ≤ ‖A(b) - P(Y(b)) A(b)‖ + e^{L (b - a)} ‖P(Y(a)) (A(a) - Y(a))‖
      + ∫ₐᵇ e^{L (b - t)} g(t) dt`.

The exponent contains the Lipschitz constant only. -/
theorem norm_sub_le_of_isDLRASolution_of_lipschitz {r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Y : ℝ → Matrix m n ℝ}
    {P' : ℝ → Matrix m n ℝ →L[ℝ] Matrix m n ℝ} {ω g : ℝ → ℝ} {L a b : ℝ} (hab : a ≤ b)
    (hL : 0 ≤ L) (hF : IsLipschitzField F L)
    (hY : IsDLRASolution r F Y a b) (hA : ODESolution F A a b)
    (hPc : ContinuousOn (fun t => tangentProjAt (Y t)) (Icc a b))
    (hP' : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t => tangentProjAt (Y t)) (P' t) (Ici t) t)
    (hω : ∀ t ∈ Ico a b, ∀ X, ‖tangentProjAt (Y t) (P' t (X - tangentProjAt (Y t) X))‖ ≤
      ω t * ‖X - tangentProjAt (Y t) X‖)
    (hg : Continuous g)
    (hgω : ∀ t ∈ Ico a b, (L + ω t) * ‖A t - tangentProjAt (Y t) (A t)‖ ≤ g t)
    (hg0 : ∀ t ∈ Ico a b, 0 ≤ g t) :
    ‖A b - Y b‖ ≤ ‖A b - tangentProjAt (Y b) (A b)‖ +
      (Real.exp (L * (b - a)) * ‖tangentProjAt (Y a) (A a - Y a)‖ +
        ∫ t in a..b, Real.exp (L * (b - t)) * g t) := by
  have hN : ∀ t, A t - Y t - tangentProjAt (Y t) (A t - Y t) =
      A t - tangentProjAt (Y t) (A t) := fun t => by
    rw [map_sub, tangentProjAt_self]
    abel
  have h := norm_apply_le_exp_mul_add_integral (P := fun t => tangentProjAt (Y t))
    (D := fun t => A t - Y t)
    (D' := fun t => F t (A t) - tangentProjAt (Y t) (F t (Y t))) hab hL
    (fun t => isOrthProj_tangentProjAt (Y t)) hPc hP' (hA.cont.sub hY.1.cont)
    (fun t ht => (hA.deriv t ht).sub (hY.1.deriv t ht))
    (fun t _ => by
      have hP := isOrthProj_tangentProjAt (Y t)
      rw [map_sub, hP.idem, ← map_sub]
      exact (hP.norm_le _).trans (hF t (A t) (Y t))) hω hg
    (fun t ht => by rw [hN]; exact hgω t ht) hg0
  calc ‖A b - Y b‖ = ‖(A b - Y b - tangentProjAt (Y b) (A b - Y b)) +
        tangentProjAt (Y b) (A b - Y b)‖ := by rw [sub_add_cancel]
    _ ≤ ‖A b - Y b - tangentProjAt (Y b) (A b - Y b)‖ + ‖tangentProjAt (Y b) (A b - Y b)‖ :=
        norm_add_le _ _
    _ ≤ _ := by rw [hN]; linarith

end Projected

/-! ### The tangent projector along curves of projector matrices -/

section Matrices

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

private lemma leftMulCLM_eq (M : Matrix m m ℝ) :
    (Frobenius.leftMulCLM M : Matrix m n ℝ →L[ℝ] Matrix m n ℝ) = Frobenius.mulCLM M :=
  ContinuousLinearMap.ext fun _ => rfl

private lemma rightMulCLM_eq (M : Matrix n n ℝ) :
    (Frobenius.rightMulCLM M : Matrix m n ℝ →L[ℝ] Matrix m n ℝ) =
      (Frobenius.mulCLM : Matrix m n ℝ →L[ℝ] Matrix n n ℝ →L[ℝ] Matrix m n ℝ).flip M :=
  ContinuousLinearMap.ext fun _ => rfl

/-- **The derivative of the tangent projector along curves of projector matrices.** If `Pu` and
`Q` have the derivatives `Pu'` and `Q'`, then `Z ↦ Pu Z + Z Q - Pu Z Q` has the derivative
`Z ↦ Pu' Z + Z Q' - (Pu' Z Q + Pu Z Q')`. -/
theorem hasDerivWithinAt_tangent {Pu : ℝ → Matrix m m ℝ} {Q : ℝ → Matrix n n ℝ}
    {Pu' : Matrix m m ℝ} {Q' : Matrix n n ℝ} {s : Set ℝ} {t : ℝ}
    (hPu : HasDerivWithinAt Pu Pu' s t) (hQ : HasDerivWithinAt Q Q' s t) :
    HasDerivWithinAt
      (fun x => tangent (Frobenius.leftMulCLM (Pu x) : Matrix m n ℝ →L[ℝ] Matrix m n ℝ)
        (Frobenius.rightMulCLM (Q x)))
      (Frobenius.leftMulCLM Pu' + Frobenius.rightMulCLM Q' -
        (Frobenius.leftMulCLM Pu' * Frobenius.rightMulCLM (Q t) +
          Frobenius.leftMulCLM (Pu t) * Frobenius.rightMulCLM Q')) s t := by
  have h1 : HasDerivWithinAt
      (fun x => (Frobenius.leftMulCLM (Pu x) : Matrix m n ℝ →L[ℝ] Matrix m n ℝ))
      (Frobenius.leftMulCLM Pu') s t := by
    simp only [leftMulCLM_eq]
    exact (Frobenius.mulCLM : Matrix m m ℝ →L[ℝ] Matrix m n ℝ →L[ℝ]
      Matrix m n ℝ).hasFDerivAt.comp_hasDerivWithinAt t hPu
  have h2 : HasDerivWithinAt
      (fun x => (Frobenius.rightMulCLM (Q x) : Matrix m n ℝ →L[ℝ] Matrix m n ℝ))
      (Frobenius.rightMulCLM Q') s t := by
    simp only [rightMulCLM_eq]
    exact (Frobenius.mulCLM : Matrix m n ℝ →L[ℝ] Matrix n n ℝ →L[ℝ]
      Matrix m n ℝ).flip.hasFDerivAt.comp_hasDerivWithinAt t hQ
  exact (h1.add h2).sub (h1.clm_comp h2)

/-- The tangent projector is continuous along continuous curves of projector matrices. -/
theorem continuousOn_tangent {Pu : ℝ → Matrix m m ℝ} {Q : ℝ → Matrix n n ℝ} {s : Set ℝ}
    (hPu : ContinuousOn Pu s) (hQ : ContinuousOn Q s) :
    ContinuousOn
      (fun x => tangent (Frobenius.leftMulCLM (Pu x) : Matrix m n ℝ →L[ℝ] Matrix m n ℝ)
        (Frobenius.rightMulCLM (Q x))) s := by
  have c1 : ContinuousOn
      (fun x => (Frobenius.leftMulCLM (Pu x) : Matrix m n ℝ →L[ℝ] Matrix m n ℝ)) s := by
    simp only [leftMulCLM_eq]
    exact (Frobenius.mulCLM : Matrix m m ℝ →L[ℝ] Matrix m n ℝ →L[ℝ]
      Matrix m n ℝ).continuous.comp_continuousOn hPu
  have c2 : ContinuousOn
      (fun x => (Frobenius.rightMulCLM (Q x) : Matrix m n ℝ →L[ℝ] Matrix m n ℝ)) s := by
    simp only [rightMulCLM_eq]
    exact (Frobenius.mulCLM : Matrix m n ℝ →L[ℝ] Matrix n n ℝ →L[ℝ]
      Matrix m n ℝ).flip.continuous.comp_continuousOn hQ
  exact (c1.add c2).sub (c1.clm_comp c2)

/-- The derivative `Pu'` of a curve of idempotent matrices satisfies `Pu' Pu + Pu Pu' = Pu'`. -/
theorem deriv_mul_add_mul_deriv_of_idem {Pu : ℝ → Matrix m m ℝ} {Pu' : Matrix m m ℝ} {t : ℝ}
    (hidem : ∀ s, Pu s * Pu s = Pu s) (hPu : HasDerivWithinAt Pu Pu' (Ici t) t) :
    Pu' * Pu t + Pu t * Pu' = Pu' := by
  have h1 := Frobenius.hasDerivWithinAt_mul hPu hPu
  have hfun : (fun s => Pu s * Pu s) = Pu := funext hidem
  rw [hfun] at h1
  exact (uniqueDiffWithinAt_Ici t).eq_deriv _ h1 hPu

/-- The normal part `N = X - P X` of `X`, for `P Z = Pu Z + Z Q - Pu Z Q` with idempotent `Pu`,
`Q`, satisfies `Pu N = 0` and `N Q = 0`. -/
theorem mul_sub_tangent_eq_zero {Pu : Matrix m m ℝ} {Q : Matrix n n ℝ} (hPu : Pu * Pu = Pu)
    (hQ : Q * Q = Q) (X : Matrix m n ℝ) :
    Pu * (X - tangent (Frobenius.leftMulCLM Pu) (Frobenius.rightMulCLM Q) X) = 0 ∧
      (X - tangent (Frobenius.leftMulCLM Pu) (Frobenius.rightMulCLM Q) X) * Q = 0 := by
  constructor
  · simp only [tangent_apply, Frobenius.leftMulCLM_apply, Frobenius.rightMulCLM_apply,
      Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, hPu]
    abel
  · simp only [tangent_apply, Frobenius.leftMulCLM_apply, Frobenius.rightMulCLM_apply,
      Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, hQ]
    abel

/-- **The frame-speed identity on normal vectors.** Let `Pu`, `Q` be orthogonal projector
matrices and `Pu'`, `Q'` matrices with `Pu' Pu + Pu Pu' = Pu'`, `Q' Q + Q Q' = Q'` (derivatives of
curves of projectors). With `P Z = Pu Z + Z Q - Pu Z Q` and
`P' Z = Pu' Z + Z Q' - (Pu' Z Q + Pu Z Q')`, every `N` with `Pu N = 0` and `N Q = 0` has

  `P P' N = Pu Pu' N + N Q' Q`,   `‖P P' N‖² = ‖Pu Pu' N‖² + ‖N Q' Q‖²`:

the turning of the column space and the turning of the row space act on orthogonal parts. -/
theorem tangent_deriv_apply_of_normal {Pu Pu' : Matrix m m ℝ} {Q Q' : Matrix n n ℝ}
    (hPu : IsOrthProjMat Pu) (hQ : IsOrthProjMat Q) (hPu' : Pu' * Pu + Pu * Pu' = Pu')
    (hQ' : Q' * Q + Q * Q' = Q') {N : Matrix m n ℝ} (h1 : Pu * N = 0) (h2 : N * Q = 0) :
    tangent (Frobenius.leftMulCLM Pu) (Frobenius.rightMulCLM Q)
        ((Frobenius.leftMulCLM Pu' + Frobenius.rightMulCLM Q' -
          (Frobenius.leftMulCLM Pu' * Frobenius.rightMulCLM Q +
            Frobenius.leftMulCLM Pu * Frobenius.rightMulCLM Q') :
            Matrix m n ℝ →L[ℝ] Matrix m n ℝ) N) = Pu * Pu' * N + N * Q' * Q ∧
      ‖Pu * Pu' * N + N * Q' * Q‖ ^ 2 = ‖Pu * Pu' * N‖ ^ 2 + ‖N * Q' * Q‖ ^ 2 := by
  have a1 : Pu * (N * Q') = 0 := by rw [← Matrix.mul_assoc, h1, Matrix.zero_mul]
  have a2 : Pu' * (N * Q) = 0 := by rw [h2, Matrix.mul_zero]
  have a3 : Pu * (N * (Q' * Q)) = 0 := by rw [← Matrix.mul_assoc, h1, Matrix.zero_mul]
  have b1 : Pu' * N = Pu * Pu' * N := by
    calc Pu' * N = (Pu' * Pu + Pu * Pu') * N := by rw [hPu']
      _ = Pu * Pu' * N := by
        rw [Matrix.add_mul, Matrix.mul_assoc Pu' Pu N, h1, Matrix.mul_zero, zero_add]
  have b2 : N * Q' = N * Q' * Q := by
    calc N * Q' = N * (Q' * Q + Q * Q') := by rw [hQ']
      _ = N * Q' * Q := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc N Q Q', h2, Matrix.zero_mul, add_zero,
          Matrix.mul_assoc]
  have hin : (Frobenius.leftMulCLM Pu' + Frobenius.rightMulCLM Q' -
      (Frobenius.leftMulCLM Pu' * Frobenius.rightMulCLM Q +
        Frobenius.leftMulCLM Pu * Frobenius.rightMulCLM Q') :
        Matrix m n ℝ →L[ℝ] Matrix m n ℝ) N = Pu * Pu' * N + N * Q' * Q := by
    change Pu' * N + N * Q' - (Pu' * (N * Q) + Pu * (N * Q')) = _
    rw [a2, a1, add_zero, sub_zero]
    exact congrArg₂ (· + ·) b1 b2
  have c1 : Pu * (Pu * Pu' * N + N * Q' * Q) = Pu * Pu' * N := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc Pu (Pu * Pu') N, ← Matrix.mul_assoc Pu Pu Pu',
      hPu.idem, Matrix.mul_assoc N Q' Q, a3, add_zero]
  have c2 : (Pu * Pu' * N + N * Q' * Q) * Q = N * Q' * Q := by
    rw [Matrix.add_mul, Matrix.mul_assoc (Pu * Pu') N Q, h2, Matrix.mul_zero, zero_add,
      Matrix.mul_assoc (N * Q') Q Q, hQ.idem]
  have hval : tangent (Frobenius.leftMulCLM Pu) (Frobenius.rightMulCLM Q)
      (Pu * Pu' * N + N * Q' * Q) = Pu * Pu' * N + N * Q' * Q := by
    simp only [tangent_apply, Frobenius.leftMulCLM_apply, Frobenius.rightMulCLM_apply]
    rw [c1, c2, Matrix.mul_assoc N Q' Q, a3, sub_zero]
  have horth : (Pu * Pu' * N)ᵀ * (N * Q' * Q) = 0 := by
    simp only [Matrix.transpose_mul, hPu.symm, Matrix.mul_assoc, a3, Matrix.mul_zero]
  exact ⟨by rw [hin, hval], frob_sq_add_of_orth horth⟩

/-- **The frame speed of the tangent projector.** In the situation of
`tangent_deriv_apply_of_normal`, the normal part `N = X - P X` of every `X` satisfies
`‖P P' N‖ ≤ ω ‖N‖` whenever `‖Pu Pu' (1 - Pu)‖₂² + ‖(1 - Q) Q' Q‖₂² ≤ ω²` in the spectral
norm. -/
theorem norm_tangent_deriv_le [DecidableEq m] [DecidableEq n] {Pu Pu' : Matrix m m ℝ}
    {Q Q' : Matrix n n ℝ} {ω : ℝ} (hPu : IsOrthProjMat Pu) (hQ : IsOrthProjMat Q)
    (hPu' : Pu' * Pu + Pu * Pu' = Pu') (hQ' : Q' * Q + Q * Q' = Q') (hω0 : 0 ≤ ω)
    (hω : specNorm (Pu * Pu' * (1 - Pu)) ^ 2 + specNorm ((1 - Q) * Q' * Q) ^ 2 ≤ ω ^ 2)
    (X : Matrix m n ℝ) :
    ‖tangent (Frobenius.leftMulCLM Pu) (Frobenius.rightMulCLM Q)
        ((Frobenius.leftMulCLM Pu' + Frobenius.rightMulCLM Q' -
          (Frobenius.leftMulCLM Pu' * Frobenius.rightMulCLM Q +
            Frobenius.leftMulCLM Pu * Frobenius.rightMulCLM Q') :
            Matrix m n ℝ →L[ℝ] Matrix m n ℝ)
          (X - tangent (Frobenius.leftMulCLM Pu) (Frobenius.rightMulCLM Q) X))‖ ≤
      ω * ‖X - tangent (Frobenius.leftMulCLM Pu) (Frobenius.rightMulCLM Q) X‖ := by
  obtain ⟨h1, h2⟩ := mul_sub_tangent_eq_zero hPu.idem hQ.idem X
  generalize X - tangent (Frobenius.leftMulCLM Pu) (Frobenius.rightMulCLM Q) X = N at h1 h2 ⊢
  obtain ⟨hval, hpyth⟩ := tangent_deriv_apply_of_normal hPu hQ hPu' hQ' h1 h2
  have hN1 : (1 - Pu) * N = N := by rw [Matrix.sub_mul, Matrix.one_mul, h1, sub_zero]
  have hN2 : N * (1 - Q) = N := by rw [Matrix.mul_sub, Matrix.mul_one, h2, sub_zero]
  have t1 : ‖Pu * Pu' * N‖ ≤ specNorm (Pu * Pu' * (1 - Pu)) * ‖N‖ := by
    have h := frob_mul_le (Pu * Pu' * (1 - Pu)) N
    rwa [Matrix.mul_assoc (Pu * Pu') (1 - Pu) N, hN1] at h
  have t2 : ‖N * Q' * Q‖ ≤ ‖N‖ * specNorm ((1 - Q) * Q' * Q) := by
    have h := frob_mul_le' N ((1 - Q) * Q' * Q)
    rwa [← Matrix.mul_assoc N ((1 - Q) * Q') Q, ← Matrix.mul_assoc N (1 - Q) Q', hN2] at h
  rw [hval]
  have hsq : ‖Pu * Pu' * N + N * Q' * Q‖ ^ 2 ≤ (ω * ‖N‖) ^ 2 := by
    have s1 := pow_le_pow_left₀ (norm_nonneg _) t1 2
    have s2 := pow_le_pow_left₀ (norm_nonneg _) t2 2
    have s3 := mul_le_mul_of_nonneg_right hω (sq_nonneg ‖N‖)
    rw [mul_pow] at s1 s2
    rw [hpyth, mul_pow]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hω0 (norm_nonneg _)) two_ne_zero).1 hsq

/-- For `Pu = U Uᵀ` with orthonormal `U` and `Pu' = U' Uᵀ + U U'ᵀ`:
`‖Pu Pu' (1 - Pu)‖₂ ≤ ‖(1 - U Uᵀ) U'‖₂`. -/
theorem specNorm_frame_le [DecidableEq m] [DecidableEq k] {U U' : Matrix m k ℝ}
    (hU : Uᵀ * U = 1) :
    specNorm (U * Uᵀ * (U' * Uᵀ + U * U'ᵀ) * (1 - U * Uᵀ)) ≤ specNorm ((1 - U * Uᵀ) * U') := by
  have hK : Uᵀ * (1 - U * Uᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
  have hsymm : (1 - U * Uᵀ)ᵀ = 1 - U * Uᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have e : U * Uᵀ * (U' * Uᵀ + U * U'ᵀ) * (1 - U * Uᵀ) = U * ((1 - U * Uᵀ) * U')ᵀ := by
    rw [Matrix.transpose_mul, hsymm]
    generalize 1 - U * Uᵀ = K at hK ⊢
    calc U * Uᵀ * (U' * Uᵀ + U * U'ᵀ) * K
        = U * (Uᵀ * U') * (Uᵀ * K) + U * (Uᵀ * U) * (U'ᵀ * K) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = U * (U'ᵀ * K) := by rw [hK, hU, Matrix.mul_zero, zero_add, Matrix.mul_one]
  rw [e]
  calc specNorm (U * ((1 - U * Uᵀ) * U')ᵀ)
      ≤ specNorm U * specNorm ((1 - U * Uᵀ) * U')ᵀ := specNorm_mul_le _ _
    _ ≤ 1 * specNorm ((1 - U * Uᵀ) * U') := by
        rw [specNorm_transpose]
        exact mul_le_mul_of_nonneg_right (specNorm_le_one_of_orthonormal hU) (specNorm_nonneg _)
    _ = _ := one_mul _

/-- For `Q = V Vᵀ` with orthonormal `V` and `Q' = V' Vᵀ + V V'ᵀ`:
`‖(1 - Q) Q' Q‖₂ ≤ ‖(1 - V Vᵀ) V'‖₂`. -/
theorem specNorm_coframe_le [DecidableEq n] [DecidableEq k] {V V' : Matrix n k ℝ}
    (hV : Vᵀ * V = 1) :
    specNorm ((1 - V * Vᵀ) * (V' * Vᵀ + V * V'ᵀ) * (V * Vᵀ)) ≤ specNorm ((1 - V * Vᵀ) * V') := by
  have hK : (1 - V * Vᵀ) * V = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]
  have e : (1 - V * Vᵀ) * (V' * Vᵀ + V * V'ᵀ) * (V * Vᵀ) = (1 - V * Vᵀ) * V' * Vᵀ := by
    generalize 1 - V * Vᵀ = K at hK ⊢
    calc K * (V' * Vᵀ + V * V'ᵀ) * (V * Vᵀ)
        = K * V' * (Vᵀ * V) * Vᵀ + K * V * (V'ᵀ * (V * Vᵀ)) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = K * V' * Vᵀ := by rw [hK, hV, Matrix.zero_mul, add_zero, Matrix.mul_one]
  rw [e]
  calc specNorm ((1 - V * Vᵀ) * V' * Vᵀ)
      ≤ specNorm ((1 - V * Vᵀ) * V') * specNorm Vᵀ := specNorm_mul_le _ _
    _ ≤ specNorm ((1 - V * Vᵀ) * V') * 1 := by
        rw [specNorm_transpose]
        exact mul_le_mul_of_nonneg_left (specNorm_le_one_of_orthonormal hV) (specNorm_nonneg _)
    _ = _ := mul_one _

/-- The projectors onto the column and the row space of `U S Vᵀ`, for orthonormal `U`, `V` and
invertible `S`, are `U Uᵀ` and `V Vᵀ`. -/
theorem rangeProj_mul_mul_transpose [DecidableEq k] {U : Matrix m k ℝ} {S : Matrix k k ℝ}
    {V : Matrix n k ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hS : IsUnit S.det) :
    (U * S * Vᵀ).rangeProj = U * Uᵀ ∧ (U * S * Vᵀ)ᵀ.rangeProj = V * Vᵀ := by
  constructor
  · rw [← Matrix.rangeProj_eq_mul_transpose hU]
    refine Matrix.rangeProj_eq_rangeProj_of_mul (C := S * Vᵀ) (D := V * S⁻¹)
      (Matrix.mul_assoc _ _ _) ?_
    rw [Matrix.mul_assoc (U * S), ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hS, Matrix.mul_one]
  · rw [← Matrix.rangeProj_eq_mul_transpose hV]
    refine Matrix.rangeProj_eq_rangeProj_of_mul (C := Sᵀ * Uᵀ) (D := U * (S⁻¹)ᵀ) ?_ ?_
    · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, ← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul _ hS, Matrix.transpose_one, Matrix.mul_one]

private lemma continuousOn_mul_transpose {U : ℝ → Matrix m k ℝ} {s : Set ℝ}
    (hU : ContinuousOn U s) : ContinuousOn (fun t => U t * (U t)ᵀ) s :=
  ((Frobenius.mulCLM : Matrix m k ℝ →L[ℝ] Matrix k m ℝ →L[ℝ]
    Matrix m m ℝ).continuous.comp_continuousOn hU).clm_apply
    ((Frobenius.transposeCLM : Matrix m k ℝ →L[ℝ] Matrix k m ℝ).continuous.comp_continuousOn hU)

private lemma tangentProjAt_eq_tangent (Y : Matrix m n ℝ) :
    tangentProjAt Y =
      tangent (Frobenius.leftMulCLM Y.rangeProj) (Frobenius.rightMulCLM Yᵀ.rangeProj) := rfl

/-- **The error of the projected equation in frame speed times normal part, from the column and
row projectors.** Let `F` be `L`-Lipschitz, `Y` a solution of rank `r` of `Ẏ = P(Y) F(t, Y)` and `A`
a solution of `Ȧ = F(t, A)` on `[a, b]`. Suppose the projectors `Pu(t)`, `Q(t)` onto the column
and the row space of `Y(t)` are continuous on `[a, b]` with right derivatives `Pu'`, `Q'` on
`[a, b)`, and `‖Pu Pu' (1 - Pu)‖₂² + ‖(1 - Q) Q' Q‖₂² ≤ ω²`. Then for every continuous
`g ≥ (L + ω) ‖A - P(Y) A‖`

  `‖A(b) - Y(b)‖ ≤ ‖A(b) - P(Y(b)) A(b)‖ + e^{L (b - a)} ‖P(Y(a)) (A(a) - Y(a))‖
      + ∫ₐᵇ e^{L (b - t)} g(t) dt`. -/
theorem norm_sub_le_of_isDLRASolution_of_rangeProj [DecidableEq m] [DecidableEq n] {r : ℕ}
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Y : ℝ → Matrix m n ℝ} {Pu' : ℝ → Matrix m m ℝ}
    {Q' : ℝ → Matrix n n ℝ} {ω g : ℝ → ℝ} {L a b : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hF : IsLipschitzField F L) (hY : IsDLRASolution r F Y a b) (hA : ODESolution F A a b)
    (hPuc : ContinuousOn (fun t => (Y t).rangeProj) (Icc a b))
    (hPu' : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t => (Y t).rangeProj) (Pu' t) (Ici t) t)
    (hQc : ContinuousOn (fun t => (Y t)ᵀ.rangeProj) (Icc a b))
    (hQ' : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t => (Y t)ᵀ.rangeProj) (Q' t) (Ici t) t)
    (hω0 : ∀ t ∈ Ico a b, 0 ≤ ω t)
    (hω : ∀ t ∈ Ico a b, specNorm ((Y t).rangeProj * Pu' t * (1 - (Y t).rangeProj)) ^ 2 +
      specNorm ((1 - (Y t)ᵀ.rangeProj) * Q' t * (Y t)ᵀ.rangeProj) ^ 2 ≤ ω t ^ 2)
    (hg : Continuous g)
    (hgω : ∀ t ∈ Ico a b, (L + ω t) * ‖A t - tangentProjAt (Y t) (A t)‖ ≤ g t)
    (hg0 : ∀ t ∈ Ico a b, 0 ≤ g t) :
    ‖A b - Y b‖ ≤ ‖A b - tangentProjAt (Y b) (A b)‖ +
      (Real.exp (L * (b - a)) * ‖tangentProjAt (Y a) (A a - Y a)‖ +
        ∫ t in a..b, Real.exp (L * (b - t)) * g t) := by
  have hPc : ContinuousOn (fun t => tangentProjAt (Y t)) (Icc a b) := by
    simp only [tangentProjAt_eq_tangent]
    exact continuousOn_tangent hPuc hQc
  have hP' : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t => tangentProjAt (Y t))
      (Frobenius.leftMulCLM (Pu' t) + Frobenius.rightMulCLM (Q' t) -
        (Frobenius.leftMulCLM (Pu' t) * Frobenius.rightMulCLM (Y t)ᵀ.rangeProj +
          Frobenius.leftMulCLM (Y t).rangeProj * Frobenius.rightMulCLM (Q' t))) (Ici t) t := by
    intro t ht
    simp only [tangentProjAt_eq_tangent]
    exact hasDerivWithinAt_tangent (hPu' t ht) (hQ' t ht)
  refine norm_sub_le_of_isDLRASolution_of_lipschitz hab hL hF hY hA hPc hP'
    (fun t ht X => ?_) hg hgω hg0
  rw [tangentProjAt_eq_tangent]
  exact norm_tangent_deriv_le (Matrix.isOrthProjMat_rangeProj _) (Matrix.isOrthProjMat_rangeProj _)
    (deriv_mul_add_mul_deriv_of_idem (Pu := fun t => (Y t).rangeProj)
      (fun _ => Matrix.rangeProj_mul_rangeProj _) (hPu' t ht))
    (deriv_mul_add_mul_deriv_of_idem (Pu := fun t => (Y t)ᵀ.rangeProj)
      (fun _ => Matrix.rangeProj_mul_rangeProj _) (hQ' t ht)) (hω0 t ht) (hω t ht) X

/-- **The error of the projected equation for a factored solution.** Let `F` be `L`-Lipschitz,
`Y` a solution of rank `r` of `Ẏ = P(Y) F(t, Y)`, `A` a solution of `Ȧ = F(t, A)` on `[a, b]`,
and `Y = U S Vᵀ` on `[a, b]` with `S` invertible and `U`, `V` orthonormal, continuous on
`[a, b]` with right derivatives `U'`, `V'` on `[a, b)`. If
`‖(1 - U Uᵀ) U'‖₂² + ‖(1 - V Vᵀ) V'‖₂² ≤ ω²` (spectral norms), then for every continuous
`g ≥ (L + ω) ‖A - P(Y) A‖`

  `‖A(b) - Y(b)‖ ≤ ‖A(b) - P(Y(b)) A(b)‖ + e^{L (b - a)} ‖P(Y(a)) (A(a) - Y(a))‖
      + ∫ₐᵇ e^{L (b - t)} g(t) dt`.

No hypothesis on the curve of tangent projectors is needed. -/
theorem norm_sub_le_of_isDLRASolution_of_factors [DecidableEq m] [DecidableEq n] [DecidableEq k]
    {r : ℕ} {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Y : ℝ → Matrix m n ℝ}
    {U U' : ℝ → Matrix m k ℝ} {S : ℝ → Matrix k k ℝ} {V V' : ℝ → Matrix n k ℝ} {ω g : ℝ → ℝ}
    {L a b : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) (hF : IsLipschitzField F L)
    (hY : IsDLRASolution r F Y a b) (hA : ODESolution F A a b)
    (hfac : ∀ t ∈ Icc a b, Y t = U t * S t * (V t)ᵀ) (hS : ∀ t ∈ Icc a b, IsUnit (S t).det)
    (hU : ∀ t ∈ Icc a b, (U t)ᵀ * U t = 1) (hV : ∀ t ∈ Icc a b, (V t)ᵀ * V t = 1)
    (hUc : ContinuousOn U (Icc a b)) (hU' : ∀ t ∈ Ico a b, HasDerivWithinAt U (U' t) (Ici t) t)
    (hVc : ContinuousOn V (Icc a b)) (hV' : ∀ t ∈ Ico a b, HasDerivWithinAt V (V' t) (Ici t) t)
    (hω0 : ∀ t ∈ Ico a b, 0 ≤ ω t)
    (hω : ∀ t ∈ Ico a b, specNorm ((1 - U t * (U t)ᵀ) * U' t) ^ 2 +
      specNorm ((1 - V t * (V t)ᵀ) * V' t) ^ 2 ≤ ω t ^ 2)
    (hg : Continuous g)
    (hgω : ∀ t ∈ Ico a b, (L + ω t) * ‖A t - tangentProjAt (Y t) (A t)‖ ≤ g t)
    (hg0 : ∀ t ∈ Ico a b, 0 ≤ g t) :
    ‖A b - Y b‖ ≤ ‖A b - tangentProjAt (Y b) (A b)‖ +
      (Real.exp (L * (b - a)) * ‖tangentProjAt (Y a) (A a - Y a)‖ +
        ∫ t in a..b, Real.exp (L * (b - t)) * g t) := by
  have hPu : ∀ t ∈ Icc a b, (Y t).rangeProj = U t * (U t)ᵀ := fun t ht => by
    rw [hfac t ht]
    exact (rangeProj_mul_mul_transpose (hU t ht) (hV t ht) (hS t ht)).1
  have hQ : ∀ t ∈ Icc a b, (Y t)ᵀ.rangeProj = V t * (V t)ᵀ := fun t ht => by
    rw [hfac t ht]
    exact (rangeProj_mul_mul_transpose (hU t ht) (hV t ht) (hS t ht)).2
  have hPuc : ContinuousOn (fun t => (Y t).rangeProj) (Icc a b) :=
    (continuousOn_mul_transpose hUc).congr hPu
  have hQc : ContinuousOn (fun t => (Y t)ᵀ.rangeProj) (Icc a b) :=
    (continuousOn_mul_transpose hVc).congr hQ
  have hPu' : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t => (Y t).rangeProj)
      (U' t * (U t)ᵀ + U t * (U' t)ᵀ) (Ici t) t := fun t ht => by
    have h := Frobenius.hasDerivWithinAt_mul (hU' t ht)
      (Frobenius.hasDerivWithinAt_transpose (hU' t ht))
    refine h.congr_of_eventuallyEq ?_ (hPu t ⟨ht.1, ht.2.le⟩)
    filter_upwards [Ico_mem_nhdsGE ht.2] with s hs
    exact hPu s ⟨ht.1.trans hs.1, hs.2.le⟩
  have hQ' : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t => (Y t)ᵀ.rangeProj)
      (V' t * (V t)ᵀ + V t * (V' t)ᵀ) (Ici t) t := fun t ht => by
    have h := Frobenius.hasDerivWithinAt_mul (hV' t ht)
      (Frobenius.hasDerivWithinAt_transpose (hV' t ht))
    refine h.congr_of_eventuallyEq ?_ (hQ t ⟨ht.1, ht.2.le⟩)
    filter_upwards [Ico_mem_nhdsGE ht.2] with s hs
    exact hQ s ⟨ht.1.trans hs.1, hs.2.le⟩
  have hω2 : ∀ t ∈ Ico a b,
      specNorm ((Y t).rangeProj * (U' t * (U t)ᵀ + U t * (U' t)ᵀ) * (1 - (Y t).rangeProj)) ^ 2 +
        specNorm ((1 - (Y t)ᵀ.rangeProj) * (V' t * (V t)ᵀ + V t * (V' t)ᵀ) *
          (Y t)ᵀ.rangeProj) ^ 2 ≤ ω t ^ 2 := fun t ht => by
    have htI : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    rw [hPu t htI, hQ t htI]
    exact (add_le_add
      (pow_le_pow_left₀ (specNorm_nonneg _) (specNorm_frame_le (U' := U' t) (hU t htI)) 2)
      (pow_le_pow_left₀ (specNorm_nonneg _) (specNorm_coframe_le (V' := V' t) (hV t htI)) 2)).trans
      (hω t ht)
  exact norm_sub_le_of_isDLRASolution_of_rangeProj hab hL hF hY hA hPuc hPu' hQc hQ' hω0 hω2 hg
    hgω hg0

end Matrices

end LeanDLRA.TurningFrameFactored

/-! ### The instance of rank `κ + 1`: frozen modes and one turning direction -/

namespace LeanDLRA.TurningFrameFactoredExample

open LeanDLRA.QuasiOptimalitySpeedExample LeanDLRA.RankStatePriceExample
  LeanDLRA.ObliqueProjectorLowerBoundExample LeanDLRA.ObliqueProjectorRankLowerBoundExample
  LeanDLRA.TurningFrameFactored LeanDLRA.Curvature

variable {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]

/-- The data `A(t) = W_f Z_fᵀ + Φ Â(t)`: the frozen modes plus the embedded involute data. -/
noncomputable def turningData (W : Matrix m (κ ⊕ Fin 2) ℝ) (Z : Matrix n (κ ⊕ Fin 2) ℝ)
    (ε t : ℝ) : Matrix m n ℝ :=
  frozenState W Z + blockEmbed W Z (involuteData ε t)

/-- The velocity `Φ Â'(t)` of the data. -/
noncomputable def turningDeriv (W : Matrix m (κ ⊕ Fin 2) ℝ) (Z : Matrix n (κ ⊕ Fin 2) ℝ)
    (ε t : ℝ) : Matrix m n ℝ :=
  blockEmbed W Z (involuteDeriv ε t)

variable {W : Matrix m (κ ⊕ Fin 2) ℝ} {Z : Matrix n (κ ⊕ Fin 2) ℝ}

theorem hasDerivAt_turningData (ε t : ℝ) :
    HasDerivAt (turningData W Z ε) (turningDeriv W Z ε t) t :=
  ((blockEmbed W Z).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_involuteData ε t)).const_add
    (frozenState W Z)

/-- The data solve `y' = Ȧ(t)`. -/
theorem odeSolution_turningData (ε T : ℝ) :
    ODESolution (fun t _ => turningDeriv W Z ε t) (turningData W Z ε) 0 T :=
  ⟨fun t _ => (hasDerivAt_turningData ε t).continuousAt.continuousWithinAt,
    fun t _ => (hasDerivAt_turningData ε t).hasDerivWithinAt⟩

/-- The velocity of the involute data is the velocity of the state plus `ε t N̂(t)`. -/
lemma involuteDeriv_eq_add_smul (ε t : ℝ) :
    involuteDeriv ε t = involuteStateDeriv t + (ε * t) • loopNormal t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [involuteDeriv, involuteStateDeriv, loopNormal] <;> ring

/-- The error of the involute state is `ε t B̂(t) + ε N̂(t)`. -/
lemma involuteData_sub_involuteState (ε t : ℝ) :
    involuteData ε t - involuteState t = (ε * t) • loopSide t + ε • loopNormal t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [involuteData, involuteState, loopSide, loopNormal] <;> ring

/-- **The error is `ε t B(t) + ε N(t)`:** a tangential part that grows and a constant normal
part. -/
theorem turningData_sub_turningState (ε t : ℝ) :
    turningData W Z ε t - turningState W Z t =
      (ε * t) • turningSide W Z t + ε • turningNormal W Z t := by
  change frozenState W Z + blockEmbed W Z (involuteData ε t) -
    (frozenState W Z + blockEmbed W Z (involuteState t)) =
      (ε * t) • blockEmbed W Z (loopSide t) + ε • blockEmbed W Z (loopNormal t)
  rw [add_sub_add_left_eq_sub, ← map_sub, involuteData_sub_involuteState, map_add, map_smul,
    map_smul]

/-- **The exact error:** `‖A(t) - Y(t)‖ = ε √(1 + t²)`. -/
theorem norm_turningData_sub [DecidableEq κ] (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) {ε : ℝ}
    (hε : 0 ≤ ε) (t : ℝ) : ‖turningData W Z ε t - turningState W Z t‖ = ε * √(1 + t ^ 2) := by
  have e : turningData W Z ε t - turningState W Z t =
      blockEmbed W Z (involuteData ε t - involuteState t) := by
    rw [turningData, turningState, add_sub_add_left_eq_sub, map_sub]
  rw [e, norm_blockEmbed hW hZ, norm_involuteData_sub hε]

variable [DecidableEq κ]

lemma tangentProjAt_turningSide (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) (t : ℝ) :
    tangentProjAt (turningState W Z t) (turningSide W Z t) = turningSide W Z t :=
  tangentProjAt_eq_self_iff.2 (blockEmbed_mem_tangentSpaceAt hW hZ (inner_loopNormal_loopSide t))

/-- The tangent projector at `Y(t)` maps the velocity of the data to the velocity of the
state. -/
theorem tangentProjAt_turningDeriv (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) (ε t : ℝ) :
    tangentProjAt (turningState W Z t) (turningDeriv W Z ε t) =
      blockEmbed W Z (involuteStateDeriv t) := by
  have h1 : tangentProjAt (turningState W Z t) (blockEmbed W Z (involuteStateDeriv t)) =
      blockEmbed W Z (involuteStateDeriv t) :=
    tangentProjAt_eq_self_iff.2
      (blockEmbed_mem_tangentSpaceAt hW hZ (inner_loopNormal_involuteStateDeriv t))
  have h2 := tangentProjAt_turningNormal hW hZ t
  rw [turningNormal] at h2
  rw [turningDeriv, involuteDeriv_eq_add_smul, map_add, map_smul, map_add, map_smul, h1, h2,
    smul_zero, add_zero]

/-- **The states solve the projected equation of rank `κ + 1`** for the field
`F(t, Z) = Ȧ(t)`. -/
theorem isDLRASolution_turningState (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) (ε T : ℝ) :
    IsDLRASolution (Fintype.card κ + 1) (fun t _ => turningDeriv W Z ε t) (turningState W Z)
      0 T := by
  refine ⟨⟨fun t _ => (hasDerivAt_turningState t).continuousAt.continuousWithinAt,
    fun t _ => ?_⟩, fun t _ => rank_turningState hW hZ t⟩
  beta_reduce
  rw [tangentProjAt_turningDeriv hW hZ]
  exact (hasDerivAt_turningState t).hasDerivWithinAt

/-- The normal part of the data at `Y(t)` is `ε N(t)`. -/
theorem turningData_sub_tangentProjAt (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) (ε t : ℝ) :
    turningData W Z ε t - tangentProjAt (turningState W Z t) (turningData W Z ε t) =
      ε • turningNormal W Z t := by
  have e : turningData W Z ε t = turningState W Z t +
      ((ε * t) • turningSide W Z t + ε • turningNormal W Z t) := by
    rw [← turningData_sub_turningState, add_sub_cancel]
  have hP : tangentProjAt (turningState W Z t) (turningData W Z ε t) =
      turningState W Z t + (ε * t) • turningSide W Z t := by
    rw [e, map_add, map_add, map_smul, map_smul, tangentProjAt_self,
      tangentProjAt_turningSide hW hZ, tangentProjAt_turningNormal hW hZ, smul_zero, add_zero]
  rw [hP, sub_add_eq_sub_sub, turningData_sub_turningState, add_sub_cancel_left]

/-- The normal part of the data has norm `ε` at all times. -/
theorem norm_turningData_sub_tangentProjAt (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) {ε : ℝ}
    (hε : 0 ≤ ε) (t : ℝ) :
    ‖turningData W Z ε t - tangentProjAt (turningState W Z t) (turningData W Z ε t)‖ = ε := by
  rw [turningData_sub_tangentProjAt hW hZ, norm_smul, norm_turningNormal hW hZ, mul_one,
    Real.norm_eq_abs, abs_of_nonneg hε]

/-- The tangential part of the initial error vanishes. -/
theorem tangentProjAt_turningData_zero_sub (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) (ε : ℝ) :
    tangentProjAt (turningState W Z 0) (turningData W Z ε 0 - turningState W Z 0) = 0 := by
  rw [turningData_sub_turningState, map_add, map_smul, map_smul,
    tangentProjAt_turningNormal hW hZ, mul_zero, zero_smul, smul_zero, add_zero]

/-- **The data stay within `ε` of the matrices of rank at most `κ + 1`.** -/
theorem distLR_turningData_le (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (t : ℝ) : distLR (Fintype.card κ + 1) (turningData W Z ε t) ≤ ε := by
  refine (distLR_le_norm_sub
    (rank_turningState_add_smul_turningSide_le (W := W) (Z := Z) t (ε * t))).trans (le_of_eq ?_)
  have e : turningData W Z ε t - (turningState W Z t + (ε * t) • turningSide W Z t) =
      ε • turningNormal W Z t := by
    rw [sub_add_eq_sub_sub, turningData_sub_turningState, add_sub_cancel_left]
  rw [e, norm_smul, norm_turningNormal hW hZ, mul_one, Real.norm_eq_abs, abs_of_nonneg hε]

/-- **The frame speed of the states is at most `1`:** the left frame `L(t)` has
`‖(1 - L Lᵀ) L'‖₂ ≤ 1` and the right frame does not move. -/
theorem specNorm_turningFrameDeriv_sq_add_le [DecidableEq m] [DecidableEq n]
    (hW : Wᵀ * W = 1) (Z : Matrix n (κ ⊕ Fin 2) ℝ) (t : ℝ) :
    specNorm ((1 - turningFrame W t * (turningFrame W t)ᵀ) * turningFrameDeriv W t) ^ 2 +
      specNorm ((1 - turningCoframe Z * (turningCoframe Z)ᵀ) *
        (0 : Matrix n (κ ⊕ Fin 1) ℝ)) ^ 2 ≤ (1 : ℝ) ^ 2 := by
  have e1 : (1 - turningFrame W t * (turningFrame W t)ᵀ) * turningFrameDeriv W t =
      turningFrameDeriv W t := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      transpose_turningFrame_mul_turningFrameDeriv hW, Matrix.mul_zero, sub_zero]
  have s1 : specNorm (turningFrameDeriv W t) ≤ 1 :=
    (specNorm_le_frob _).trans_eq (norm_turningFrameDeriv hW t)
  have s2 : specNorm ((1 - turningCoframe Z * (turningCoframe Z)ᵀ) *
      (0 : Matrix n (κ ⊕ Fin 1) ℝ)) = 0 := by
    rw [Matrix.mul_zero]
    exact le_antisymm ((specNorm_le_frob _).trans_eq norm_zero) (specNorm_nonneg _)
  rw [e1, s2]
  nlinarith [specNorm_nonneg (turningFrameDeriv W t)]

/-- **The bound on the instance of rank `κ + 1`.** The hypotheses of
`norm_sub_le_of_isDLRASolution_of_factors` hold along the states `Y(t) = L(t) Rᵀ` with `L = 0`
(Lipschitz constant), frame speed `ω = 1` and normal part `ε`; the bound is `ε + ε T`, against the
exact error `ε √(1 + T²)` of `norm_turningData_sub`. -/
theorem norm_turningData_sub_le (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) {ε T : ℝ} (hε : 0 ≤ ε)
    (hT : 0 ≤ T) : ‖turningData W Z ε T - turningState W Z T‖ ≤ ε + ε * T := by
  classical
  have h := norm_sub_le_of_isDLRASolution_of_factors (U := turningFrame W)
    (U' := turningFrameDeriv W) (S := fun _ => 1) (V := fun _ => turningCoframe Z)
    (V' := fun _ => 0) (ω := fun _ => 1) (g := fun _ => ε) (L := 0) hT le_rfl
    (fun t x y => by simp) (isDLRASolution_turningState hW hZ ε T) (odeSolution_turningData ε T)
    (fun t _ => by rw [Matrix.mul_one]; exact turningState_eq_mul_transpose t)
    (fun t _ => by simp)
    (fun t _ => transpose_turningFrame_mul_self hW t)
    (fun t _ => transpose_turningCoframe_mul_self hZ)
    (fun t _ => (hasDerivAt_turningFrame t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_turningFrame t).hasDerivWithinAt)
    continuousOn_const
    (fun t _ => hasDerivWithinAt_const t (Ici t) (turningCoframe Z))
    (fun _ _ => zero_le_one)
    (fun t _ => specNorm_turningFrameDeriv_sq_add_le hW Z t)
    continuous_const
    (fun t _ => by rw [norm_turningData_sub_tangentProjAt hW hZ hε, zero_add, one_mul])
    (fun _ _ => hε)
  rw [norm_turningData_sub_tangentProjAt hW hZ hε, tangentProjAt_turningData_zero_sub hW hZ] at h
  simp only [zero_mul, Real.exp_zero, one_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_zero, norm_zero, zero_add] at h
  linarith

/-- Non-vacuity in rank `2` for `4 × 3` matrices: frames exist, the state has rank `2` and solves
the projected equation, the data stay within `ε` of rank `2`, the error is `ε √(1 + T²)` and the
bound of `norm_sub_le_of_isDLRASolution_of_factors` is `ε (1 + T)`. -/
example : ∃ (W : Matrix (Fin 4) (Fin 1 ⊕ Fin 2) ℝ) (Z : Matrix (Fin 3) (Fin 1 ⊕ Fin 2) ℝ),
    Wᵀ * W = 1 ∧ Zᵀ * Z = 1 ∧
    IsDLRASolution 2 (fun t _ => turningDeriv W Z (1 / 10) t) (turningState W Z) 0 7 ∧
    ODESolution (fun t _ => turningDeriv W Z (1 / 10) t) (turningData W Z (1 / 10)) 0 7 ∧
    (∀ t, distLR 2 (turningData W Z (1 / 10) t) ≤ 1 / 10) ∧
    ‖turningData W Z (1 / 10) 7 - turningState W Z 7‖ = 1 / 10 * √(1 + 7 ^ 2) ∧
    ‖turningData W Z (1 / 10) 7 - turningState W Z 7‖ ≤ 1 / 10 + 1 / 10 * 7 := by
  obtain ⟨W, hW⟩ := ObliqueProjectorRankLowerBound.exists_frames (p := Fin 4) (κ := Fin 1)
    (by simp)
  obtain ⟨Z, hZ⟩ := ObliqueProjectorRankLowerBound.exists_frames (p := Fin 3) (κ := Fin 1)
    (by simp)
  have hε : (0 : ℝ) ≤ 1 / 10 := by norm_num
  refine ⟨W, Z, hW, hZ, by simpa using isDLRASolution_turningState hW hZ (1 / 10) 7,
    odeSolution_turningData (1 / 10) 7, fun t => by simpa using distLR_turningData_le hW hZ hε t,
    norm_turningData_sub hW hZ hε 7, norm_turningData_sub_le hW hZ hε (by norm_num)⟩

end LeanDLRA.TurningFrameFactoredExample
