import LeanDLRA.Research.ImplicitMidpointBUGStiff
import LeanDLRA.Research.ExtrapolatedEulerDamping

/-!
# Local error of Galerkin steps in two-level bases in terms of invariance defects

Setting of `ImplicitMidpointBUGStiff` and `ExtrapolatedEulerBUGStiff`: `F(Z) = M Z - Z CᵀC` with
`M` dissipative and bounded by `μ`, `C` arbitrary, backward Euler steps of size `τ`. The bases of
two levels are those of [CerutiLubich2022] applied twice: level one from the K-step with the old
row projector `Q₀` and the L-step with the old column projector `P₀`, level two from the K-step
with the row projector `Q₁` of level one and the L-step with the column projector `P₁`.

The bounds of this file are in terms of the *invariance defects* of the row spaces under `CᵀC`:
`α₀` bounds `Z ↦ Z CᵀC (Q₁ - Q₀)` on matrices with `Z Q₀ = Z`, and `α₁` bounds
`Z ↦ Z CᵀC (1 - Q₁)` on matrices with `Z Q₁ = Z`. Both vanish for row spaces that are invariant
under `CᵀC`, however stiff `CᵀC` is, and they are at most the norm of `CᵀC` on the row space.

* The combination `Y_K + Y_L - Y₁` of the steps of level two lies at the energy distance at most
  `τ μ · τ α₁ · (2 τ μ + τ α₀) ‖Y₀‖` from the backward Euler step of the full problem. Hence every
  Galerkin backward Euler step in a space that contains the three steps has the error at most
  `(2 + τ μ)` times this (third order in `τ` for bounded defects `α₀`, `α₁`), and the implicit
  midpoint step built from it twice that.
* The Galerkin extrapolated backward Euler step (`2 B_τ B_τ - B_{2τ}` in the Galerkin space)
  differs from the extrapolated step of the full problem by at most twice the error of the
  Galerkin backward Euler step plus `2 τ³ (‖D₃‖ + ‖E₃‖)`, where `E₃ = F³(Y₀)` and `D₃` is the same
  with the compression `Z ↦ P F(Z) Q` in place of `F`.

These are bounds in quantities of the bases, not in the data `M`, `C`, `Y₀` alone: `α₀`, `α₁` and
`D₃` are known only after the K- and L-steps of both levels have been solved (they build `Q₁`,
`P` and `Q`); the Galerkin steps and the steps of the full problem are not needed to evaluate
the bound. No constant in the bounds depends on `C` or on singular values of `Y₀`, but the terms
`α₀`, `α₁`, `D₃`, `E₃` do depend on `C`, on `Y₀` and on the bases, and they are not bounded here.
The bounds say something only when `τ α₀`, `τ α₁`, `τ³ ‖D₃‖` and `τ³ ‖E₃‖` are small.

## Main results

* `ExtrapolatedEulerBUGStiffDefect.sqrt_sq_norm_backwardEuler_sub_combination_add_le_of_defect`
* `ExtrapolatedEulerBUGStiffDefect.norm_galerkin_sub_backwardEuler_le_of_defect`
* `ExtrapolatedEulerBUGStiffDefect.norm_galerkinExtrapolation_sub_le`
* `ExtrapolatedEulerBUGStiffDefect.norm_galerkinExtrapolation_sub_le_of_defect`
* `ExtrapolatedEulerBUGStiffDefect.sq_norm_extrapolation_mul_le_of_gram_ge` and
  `ExtrapolatedEulerBUGStiffDefect.sq_norm_extrapolation_mul_le_of_gram_ge_of_stiff`: damping of
  the step of the full problem when `CᵀC` is bounded below by a constant `lam` on all
  matrices; for `lam = 0` they only say that the step is nonexpansive.

## References

* [CerutiLubich2022] for the K-, L- and Galerkin steps.
* [MenaEtAl2018] for the extrapolated backward Euler step in a low-rank setting.
-/

open scoped Matrix RealInnerProductSpace LeanDLRA.Frobenius
open Matrix Finset

namespace LeanDLRA

open ImplicitBUGStiffLemmas ImplicitBUGStiffLocal ImplicitBUGStiffSemilinear

namespace ExtrapolatedEulerBUGStiffDefect

open ImplicitMidpointBUGStiff ExtrapolatedEulerBUGStiff ExtrapolatedEulerDamping

section Energy

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] {M : Matrix m m ℝ}
  {C : Matrix k n ℝ} {τ : ℝ}

/-- **Energy estimate of a backward Euler equation projected on both sides.** If `D = P D Q` with
symmetric `P`, `Q` and `D - τ P M D + τ D CᵀC Q = R` with `M` dissipative, then `‖D‖ ≤ ‖R‖`. The
case without projectors is `ImplicitBUGStiffLemmas.norm_le_of_backwardEuler`. -/
theorem norm_le_of_projected_backwardEuler {P : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hτ : 0 ≤ τ) (hPt : Pᵀ = P) (hQt : Qᵀ = Q)
    {D R : Matrix m n ℝ} (pD : P * D = D) (qD : D * Q = D)
    (heq : D - τ • (P * (M * D)) + τ • (D * (Cᵀ * C) * Q) = R) : ‖D‖ ≤ ‖R‖ := by
  refine le_of_sq_le_mul (norm_nonneg _) ?_
  have h1 : ⟪D, D⟫ - τ * ⟪M * D, D⟫ + τ * ⟪D * Cᵀ, D * Cᵀ⟫ = ⟪R, D⟫ := by
    have h0 := congrArg (fun X => ⟪X, D⟫) heq
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at h0
    rwa [inner_proj_mul hPt, pD, inner_mul_proj hQt, qD, inner_mul_gram] at h0
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  nlinarith [inner_mul_self_nonpos hdiss D, real_inner_le_norm R D,
    mul_nonneg hτ (sq_nonneg ‖D * Cᵀ‖), mul_nonpos_of_nonneg_of_nonpos hτ
    (inner_mul_self_nonpos hdiss D)]

/-- The energy estimate with a projector on the left only. -/
theorem norm_le_of_left_projected_backwardEuler {P : Matrix m m ℝ}
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hτ : 0 ≤ τ) (hPt : Pᵀ = P)
    {D R : Matrix m n ℝ} (pD : P * D = D)
    (heq : D - τ • (P * (M * D)) + τ • (D * (Cᵀ * C)) = R) : ‖D‖ ≤ ‖R‖ := by
  classical
  refine norm_le_of_projected_backwardEuler (C := C) (Q := 1) hdiss hτ hPt Matrix.transpose_one pD
    (Matrix.mul_one D) ?_
  rw [Matrix.mul_one]
  exact heq

/-- The energy estimate with a projector on the right only. -/
theorem norm_le_of_right_projected_backwardEuler {Q : Matrix n n ℝ}
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hτ : 0 ≤ τ) (hQt : Qᵀ = Q)
    {D R : Matrix m n ℝ} (qD : D * Q = D)
    (heq : D - τ • (M * D) + τ • (D * (Cᵀ * C) * Q) = R) : ‖D‖ ≤ ‖R‖ := by
  classical
  refine norm_le_of_projected_backwardEuler (C := C) (P := 1) hdiss hτ Matrix.transpose_one hQt
    (Matrix.one_mul D) qD ?_
  rw [Matrix.one_mul]
  exact heq

end Energy

section TwoLevel

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] {M : Matrix m m ℝ}
  {C : Matrix k n ℝ} {τ μ α₀ α₁ : ℝ} {P₀ P₁ : Matrix m m ℝ} {Q₀ Q₁ : Matrix n n ℝ}
  {Y₀ YK1 YL1 YK YL Y₁ W : Matrix m n ℝ}

/-- The K-step of level one is captured by `P₁` also after multiplication by `M`:
`τ M Y_K¹ = τ P₁ M Y_K¹`. -/
theorem smul_mul_kstep_eq (k1Eq : YK1 = Y₀ + τ • ((M * YK1 - YK1 * (Cᵀ * C)) * Q₀))
    (k1Q : YK1 * Q₀ = YK1) (k1P₁ : P₁ * YK1 = YK1) (yP : P₁ * Y₀ = Y₀) :
    τ • (M * YK1) = τ • (P₁ * (M * YK1)) := by
  rw [Matrix.sub_mul, Matrix.mul_assoc M, k1Q] at k1Eq
  have ha : τ • (M * YK1) = YK1 - Y₀ + τ • (YK1 * (Cᵀ * C) * Q₀) := by
    linear_combination (norm := module) -k1Eq
  rw [← Matrix.mul_smul P₁ τ (M * YK1), ha, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
    ← Matrix.mul_assoc P₁, ← Matrix.mul_assoc P₁, k1P₁, yP]

/-- The L-step of level one is captured by `Q₁` also after multiplication by `CᵀC`:
`τ Y_L¹ CᵀC Q₁ = τ Y_L¹ CᵀC`. -/
theorem smul_lstep_mul_gram_mul_eq (l1Eq : YL1 = Y₀ + τ • (P₀ * (M * YL1 - YL1 * (Cᵀ * C))))
    (l1P : P₀ * YL1 = YL1) (l1Q₁ : YL1 * Q₁ = YL1) (yQ : Y₀ * Q₁ = Y₀) :
    τ • (YL1 * (Cᵀ * C) * Q₁) = τ • (YL1 * (Cᵀ * C)) := by
  rw [Matrix.mul_sub, ← Matrix.mul_assoc P₀ YL1, l1P] at l1Eq
  have hb : τ • (YL1 * (Cᵀ * C)) = Y₀ - YL1 + τ • (P₀ * (M * YL1)) := by
    linear_combination (norm := module) l1Eq
  rw [← Matrix.smul_mul τ (YL1 * (Cᵀ * C)) Q₁, hb, Matrix.add_mul, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_assoc P₀, Matrix.mul_assoc M, l1Q₁, yQ]

/-- The Galerkin step of level one without the outer projectors. -/
theorem galerkin_eq_add_smul (yP : P₁ * Y₀ = Y₀) (yQ : Y₀ * Q₁ = Y₀)
    (sEq : Y₁ = P₁ * (Y₀ + τ • (M * Y₁ - Y₁ * (Cᵀ * C))) * Q₁) (sP : P₁ * Y₁ = Y₁)
    (sQ : Y₁ * Q₁ = Y₁) : Y₁ = Y₀ + τ • (P₁ * (M * Y₁) - Y₁ * (Cᵀ * C) * Q₁) := by
  rw [Matrix.mul_add, Matrix.add_mul, yP, yQ, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc P₁ (M * Y₁) Q₁, Matrix.mul_assoc M Y₁ Q₁,
    sQ, ← Matrix.mul_assoc P₁ Y₁, sP] at sEq
  exact sEq

/-- The Galerkin step of level one differs from the L-step of level one by at most
`2 τ μ ‖Y₀‖`. -/
theorem norm_galerkin_sub_lstep_le (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x)) (hτ : 0 ≤ τ)
    (hP₀ : P₀ * P₀ = P₀) (hP₀t : P₀ᵀ = P₀) (hP₁ : P₁ * P₁ = P₁) (hP₁t : P₁ᵀ = P₁)
    (hQ₁t : Q₁ᵀ = Q₁)
    (l1Eq : YL1 = Y₀ + τ • (P₀ * (M * YL1 - YL1 * (Cᵀ * C)))) (l1P : P₀ * YL1 = YL1)
    (l1P₁ : P₁ * YL1 = YL1) (l1Q₁ : YL1 * Q₁ = YL1) (yP : P₁ * Y₀ = Y₀) (yQ : Y₀ * Q₁ = Y₀)
    (sEq : Y₁ = P₁ * (Y₀ + τ • (M * Y₁ - Y₁ * (Cᵀ * C))) * Q₁) (sP : P₁ * Y₁ = Y₁)
    (sQ : Y₁ * Q₁ = Y₁) : ‖Y₁ - YL1‖ ≤ τ * (μ * ‖Y₀‖ + μ * ‖Y₀‖) := by
  have fb := smul_lstep_mul_gram_mul_eq l1Eq l1P l1Q₁ yQ
  have s' := galerkin_eq_add_smul yP yQ sEq sP sQ
  rw [Matrix.mul_sub, ← Matrix.mul_assoc P₀ YL1, l1P] at l1Eq
  have nL1 : ‖YL1‖ ≤ ‖Y₀‖ :=
    norm_le_of_left_projected_backwardEuler (C := C) hdiss hτ hP₀t l1P
      (by linear_combination (norm := module) l1Eq)
  have eE1 : Y₁ - YL1 - τ • (P₁ * (M * (Y₁ - YL1))) + τ • ((Y₁ - YL1) * (Cᵀ * C) * Q₁) =
      τ • (P₁ * (M * YL1)) - τ • (P₀ * (M * YL1)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    linear_combination (norm := module) s' - l1Eq - fb
  refine (norm_le_of_projected_backwardEuler (C := C) hdiss hτ hP₁t hQ₁t
    (by rw [Matrix.mul_sub, sP, l1P₁]) (by rw [Matrix.sub_mul, sQ, l1Q₁]) eE1).trans ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hτ]
  have h3 := norm_sub_le (P₁ * (M * YL1)) (P₀ * (M * YL1))
  have h4 := (norm_proj_mul_le hP₁ hP₁t (M * YL1)).trans (norm_mul_le_mul_norm hμ0 hμ YL1)
  have h5 := (norm_proj_mul_le hP₀ hP₀t (M * YL1)).trans (norm_mul_le_mul_norm hμ0 hμ YL1)
  have h6 := mul_le_mul_of_nonneg_left nL1 hμ0
  exact mul_le_mul_of_nonneg_left (by linarith) hτ

/-- The L-step of level two differs from the Galerkin step of level one by at most `τ α₁` times
the difference of the Galerkin step and the L-step of level one. -/
theorem norm_lstep_sub_galerkin_le (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hτ : 0 ≤ τ)
    (hP₁t : P₁ᵀ = P₁)
    (hα₁ : ∀ Z : Matrix m n ℝ, Z * Q₁ = Z → ‖Z * (Cᵀ * C) - Z * (Cᵀ * C) * Q₁‖ ≤ α₁ * ‖Z‖)
    (l1Eq : YL1 = Y₀ + τ • (P₀ * (M * YL1 - YL1 * (Cᵀ * C)))) (l1P : P₀ * YL1 = YL1)
    (l1Q₁ : YL1 * Q₁ = YL1) (yP : P₁ * Y₀ = Y₀) (yQ : Y₀ * Q₁ = Y₀)
    (lEq : YL = Y₀ + τ • (P₁ * (M * YL - YL * (Cᵀ * C)))) (lP : P₁ * YL = YL)
    (sEq : Y₁ = P₁ * (Y₀ + τ • (M * Y₁ - Y₁ * (Cᵀ * C))) * Q₁) (sP : P₁ * Y₁ = Y₁)
    (sQ : Y₁ * Q₁ = Y₁) : ‖YL - Y₁‖ ≤ τ * (α₁ * ‖Y₁ - YL1‖) := by
  have fb := smul_lstep_mul_gram_mul_eq l1Eq l1P l1Q₁ yQ
  have s' := galerkin_eq_add_smul yP yQ sEq sP sQ
  rw [Matrix.mul_sub, ← Matrix.mul_assoc P₁ YL, lP] at lEq
  have eD : YL - Y₁ - τ • (P₁ * (M * (YL - Y₁))) + τ • ((YL - Y₁) * (Cᵀ * C)) =
      -(τ • ((Y₁ - YL1) * (Cᵀ * C) - (Y₁ - YL1) * (Cᵀ * C) * Q₁)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    linear_combination (norm := module) lEq - s' + fb
  refine (norm_le_of_left_projected_backwardEuler (C := C) hdiss hτ hP₁t
    (by rw [Matrix.mul_sub, lP, sP]) eD).trans ?_
  rw [norm_neg, norm_smul, Real.norm_of_nonneg hτ]
  exact mul_le_mul_of_nonneg_left (hα₁ _ (by rw [Matrix.sub_mul, sQ, l1Q₁])) hτ

/-- The Galerkin step of level one differs from the K-step of level one by at most
`τ α₀ ‖Y₀‖`. -/
theorem norm_galerkin_sub_kstep_le (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hτ : 0 ≤ τ)
    (hP₁t : P₁ᵀ = P₁) (hQ₀t : Q₀ᵀ = Q₀) (hQ₁t : Q₁ᵀ = Q₁) (hα₀0 : 0 ≤ α₀)
    (hα₀ : ∀ Z : Matrix m n ℝ, Z * Q₀ = Z →
      ‖Z * (Cᵀ * C) * Q₁ - Z * (Cᵀ * C) * Q₀‖ ≤ α₀ * ‖Z‖)
    (k1Eq : YK1 = Y₀ + τ • ((M * YK1 - YK1 * (Cᵀ * C)) * Q₀)) (k1Q : YK1 * Q₀ = YK1)
    (k1P₁ : P₁ * YK1 = YK1) (k1Q₁ : YK1 * Q₁ = YK1) (yP : P₁ * Y₀ = Y₀) (yQ : Y₀ * Q₁ = Y₀)
    (sEq : Y₁ = P₁ * (Y₀ + τ • (M * Y₁ - Y₁ * (Cᵀ * C))) * Q₁) (sP : P₁ * Y₁ = Y₁)
    (sQ : Y₁ * Q₁ = Y₁) : ‖Y₁ - YK1‖ ≤ τ * (α₀ * ‖Y₀‖) := by
  have fa := smul_mul_kstep_eq k1Eq k1Q k1P₁ yP
  have s' := galerkin_eq_add_smul yP yQ sEq sP sQ
  rw [Matrix.sub_mul, Matrix.mul_assoc M, k1Q] at k1Eq
  have nK1 : ‖YK1‖ ≤ ‖Y₀‖ :=
    norm_le_of_right_projected_backwardEuler (C := C) hdiss hτ hQ₀t k1Q
      (by linear_combination (norm := module) k1Eq)
  have eE2 : Y₁ - YK1 - τ • (P₁ * (M * (Y₁ - YK1))) + τ • ((Y₁ - YK1) * (Cᵀ * C) * Q₁) =
      -(τ • (YK1 * (Cᵀ * C) * Q₁ - YK1 * (Cᵀ * C) * Q₀)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    linear_combination (norm := module) s' - k1Eq - fa
  refine (norm_le_of_projected_backwardEuler (C := C) hdiss hτ hP₁t hQ₁t
    (by rw [Matrix.mul_sub, sP, k1P₁]) (by rw [Matrix.sub_mul, sQ, k1Q₁]) eE2).trans ?_
  rw [norm_neg, norm_smul, Real.norm_of_nonneg hτ]
  exact mul_le_mul_of_nonneg_left
    ((hα₀ _ k1Q).trans (mul_le_mul_of_nonneg_left nK1 hα₀0)) hτ

/-- The K-step of level two differs from the Galerkin step of level one by at most `τ μ` times
the difference of the Galerkin step and the K-step of level one. -/
theorem norm_kstep_sub_galerkin_le (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x)) (hτ : 0 ≤ τ)
    (hP₁ : P₁ * P₁ = P₁) (hP₁t : P₁ᵀ = P₁) (hQ₁t : Q₁ᵀ = Q₁)
    (k1Eq : YK1 = Y₀ + τ • ((M * YK1 - YK1 * (Cᵀ * C)) * Q₀)) (k1Q : YK1 * Q₀ = YK1)
    (k1P₁ : P₁ * YK1 = YK1) (yP : P₁ * Y₀ = Y₀) (yQ : Y₀ * Q₁ = Y₀)
    (kEq : YK = Y₀ + τ • ((M * YK - YK * (Cᵀ * C)) * Q₁)) (kQ : YK * Q₁ = YK)
    (sEq : Y₁ = P₁ * (Y₀ + τ • (M * Y₁ - Y₁ * (Cᵀ * C))) * Q₁) (sP : P₁ * Y₁ = Y₁)
    (sQ : Y₁ * Q₁ = Y₁) : ‖YK - Y₁‖ ≤ τ * (μ * ‖Y₁ - YK1‖) := by
  have fa := smul_mul_kstep_eq k1Eq k1Q k1P₁ yP
  have s' := galerkin_eq_add_smul yP yQ sEq sP sQ
  rw [Matrix.sub_mul, Matrix.mul_assoc M, kQ] at kEq
  have eDK : YK - Y₁ - τ • (M * (YK - Y₁)) + τ • ((YK - Y₁) * (Cᵀ * C) * Q₁) =
      τ • (M * (Y₁ - YK1) - P₁ * (M * (Y₁ - YK1))) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    linear_combination (norm := module) kEq - s' + fa
  refine (norm_le_of_right_projected_backwardEuler (C := C) hdiss hτ hQ₁t
    (by rw [Matrix.sub_mul, kQ, sQ]) eDK).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hτ]
  exact mul_le_mul_of_nonneg_left ((norm_sub_proj_mul_le hP₁ hP₁t _).trans
    (norm_mul_le_mul_norm hμ0 hμ _)) hτ

/-- **The two-level combination, bound in the invariance defects.** Let `Y_K¹`, `Y_L¹` be the
K- and L-step of level one (projectors `Q₀`, `P₀`), let `P₁`, `Q₁` capture them, let `Y_K`,
`Y_L`, `Y₁` be the K-,
L- and Galerkin step of level two (projectors `Q₁`, `P₁`), all backward Euler steps of size `τ`
from `Y₀` for `F(Z) = M Z - Z CᵀC`, and let `W` be the backward Euler step of the full problem. If
`α₀` bounds `Z ↦ Z CᵀC (Q₁ - Q₀)` on `Z = Z Q₀` and `α₁` bounds `Z ↦ Z CᵀC (1 - Q₁)` on
`Z = Z Q₁`, then with `D = W - (Y_K + Y_L - Y₁)`

  `√(‖D‖² + τ ‖D Cᵀ‖²) ≤ τ μ · τ α₁ · (2 τ μ + τ α₀) ‖Y₀‖`. -/
theorem sqrt_sq_norm_backwardEuler_sub_combination_add_le_of_defect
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
    (l1Q₁ : YL1 * Q₁ = YL1) (yP : P₁ * Y₀ = Y₀) (yQ : Y₀ * Q₁ = Y₀)
    (kEq : YK = Y₀ + τ • ((M * YK - YK * (Cᵀ * C)) * Q₁)) (kQ : YK * Q₁ = YK)
    (lEq : YL = Y₀ + τ • (P₁ * (M * YL - YL * (Cᵀ * C)))) (lP : P₁ * YL = YL)
    (sEq : Y₁ = P₁ * (Y₀ + τ • (M * Y₁ - Y₁ * (Cᵀ * C))) * Q₁) (sP : P₁ * Y₁ = Y₁)
    (sQ : Y₁ * Q₁ = Y₁) (hW : W - τ • (M * W) + τ • (W * (Cᵀ * C)) = Y₀) :
    √(‖W - (YK + YL - Y₁)‖ ^ 2 + τ * ‖(W - (YK + YL - Y₁)) * Cᵀ‖ ^ 2) ≤
      τ * μ * (τ * α₁) * (2 * (τ * μ) + τ * α₀) * ‖Y₀‖ := by
  have hmix := sqrt_sq_norm_backwardEuler_sub_combination_add_le hdiss hτ yP yQ kEq kQ lEq lP
    sEq sP sQ hW
  have a_ := norm_galerkin_sub_lstep_le hdiss hμ0 hμ hτ hP₀ hP₀t hP₁ hP₁t hQ₁t l1Eq l1P l1P₁
    l1Q₁ yP yQ sEq sP sQ
  have b_ := norm_lstep_sub_galerkin_le hdiss hτ hP₁t hα₁ l1Eq l1P l1Q₁ yP yQ lEq lP sEq sP sQ
  have c_ := norm_galerkin_sub_kstep_le hdiss hτ hP₁t hQ₀t hQ₁t hα₀0 hα₀ k1Eq k1Q k1P₁ k1Q₁ yP
    yQ sEq sP sQ
  have d_ := norm_kstep_sub_galerkin_le hdiss hμ0 hμ hτ hP₁ hP₁t hQ₁t k1Eq k1Q k1P₁ yP yQ kEq
    kQ sEq sP sQ
  have tL : ‖τ • (M * (YL - Y₁) - P₁ * (M * (YL - Y₁)))‖ ≤ τ * (μ * ‖YL - Y₁‖) := by
    rw [norm_smul, Real.norm_of_nonneg hτ]
    exact mul_le_mul_of_nonneg_left ((norm_sub_proj_mul_le hP₁ hP₁t _).trans
      (norm_mul_le_mul_norm hμ0 hμ _)) hτ
  have tK : ‖τ • ((YK - Y₁) * (Cᵀ * C) - (YK - Y₁) * (Cᵀ * C) * Q₁)‖ ≤
      τ * (α₁ * ‖YK - Y₁‖) := by
    rw [norm_smul, Real.norm_of_nonneg hτ]
    exact mul_le_mul_of_nonneg_left (hα₁ _ (by rw [Matrix.sub_mul, kQ, sQ])) hτ
  have hτμ : 0 ≤ τ * μ := mul_nonneg hτ hμ0
  have hτα : 0 ≤ τ * α₁ := mul_nonneg hτ hα₁0
  have e1 := mul_le_mul_of_nonneg_left b_ hτμ
  have e2 := mul_le_mul_of_nonneg_left a_ (mul_nonneg hτμ hτα)
  have e3 := mul_le_mul_of_nonneg_left d_ hτα
  have e4 := mul_le_mul_of_nonneg_left c_ (mul_nonneg hτα hτμ)
  linarith

/-- **Error of a Galerkin backward Euler step in two-level bases, bound in the invariance
defects.** In the situation of `sqrt_sq_norm_backwardEuler_sub_combination_add_le_of_defect`,
let `Y_g = P Y_g Q` be the
Galerkin backward Euler step in a space with symmetric `P`, `Q` that captures the three steps
of level two. Then `‖Y_g - W‖ ≤ (2 + τ μ) · τ μ · τ α₁ · (2 τ μ + τ α₀) ‖Y₀‖`. -/
theorem norm_galerkin_sub_backwardEuler_le_of_defect {P : Matrix m m ℝ} {Q : Matrix n n ℝ}
    {Yg : Matrix m n ℝ}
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
    (l1Q₁ : YL1 * Q₁ = YL1) (yP : P₁ * Y₀ = Y₀) (yQ : Y₀ * Q₁ = Y₀)
    (kEq : YK = Y₀ + τ • ((M * YK - YK * (Cᵀ * C)) * Q₁)) (kQ : YK * Q₁ = YK)
    (lEq : YL = Y₀ + τ • (P₁ * (M * YL - YL * (Cᵀ * C)))) (lP : P₁ * YL = YL)
    (sEq : Y₁ = P₁ * (Y₀ + τ • (M * Y₁ - Y₁ * (Cᵀ * C))) * Q₁) (sP : P₁ * Y₁ = Y₁)
    (sQ : Y₁ * Q₁ = Y₁) (hW : W - τ • (M * W) + τ • (W * (Cᵀ * C)) = Y₀)
    (hPt : Pᵀ = P) (hQt : Qᵀ = Q)
    (hcap : P * YK = YK ∧ P * YL = YL ∧ P * Y₁ = Y₁ ∧ YK * Q = YK ∧ YL * Q = YL ∧ Y₁ * Q = Y₁)
    (gEq : Yg = P * (Y₀ + τ • (M * Yg - Yg * (Cᵀ * C))) * Q) (gP : P * Yg = Yg)
    (gQ : Yg * Q = Yg) :
    ‖Yg - W‖ ≤ (2 + τ * μ) * (τ * μ * (τ * α₁) * (2 * (τ * μ) + τ * α₀) * ‖Y₀‖) := by
  obtain ⟨pK, pL, p1, qK, qL, q1⟩ := hcap
  have h1 := sqrt_sq_norm_backwardEuler_sub_combination_add_le_of_defect hdiss hμ0 hμ hτ hP₀
    hP₀t hP₁ hP₁t hQ₀t hQ₁t hα₀0 hα₁0 hα₀ hα₁ k1Eq k1Q l1Eq l1P k1P₁ k1Q₁ l1P₁ l1Q₁ yP yQ kEq kQ
    lEq lP sEq sP sQ hW
  have h2 := norm_galerkin_sub_backwardEuler_le hdiss hμ0 hμ hτ hPt hQt gEq gP gQ hW
    (Z := YK + YL - Y₁) (by rw [Matrix.mul_sub, Matrix.mul_add, pK, pL, p1])
    (by rw [Matrix.sub_mul, Matrix.add_mul, qK, qL, q1])
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (by nlinarith))

end TwoLevel

section Extrapolation

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] {M : Matrix m m ℝ}
  {C : Matrix k n ℝ} {τ μ α₀ α₁ : ℝ} {P : Matrix m m ℝ} {Q : Matrix n n ℝ}

/-- The compression `Z ↦ P G(P Z Q) Q` of a dissipative linear map `G` on matrices by symmetric
`P`, `Q` is a dissipative linear map. -/
theorem exists_linearMap_compression_inner_nonpos (hPt : Pᵀ = P) (hQt : Qᵀ = Q)
    (G : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (hG : ∀ Z, ⟪G Z, Z⟫ ≤ 0) :
    ∃ H : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ,
      (∀ Z, H Z = P * G (P * Z * Q) * Q) ∧ ∀ Z, ⟪H Z, Z⟫ ≤ 0 := by
  refine ⟨{ toFun := fun Z => P * G (P * Z * Q) * Q
            map_add' := fun A B => by
              simp only [Matrix.mul_add, Matrix.add_mul, map_add]
            map_smul' := fun c A => by
              simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply] },
    fun Z => rfl, fun Z => ?_⟩
  change ⟪P * G (P * Z * Q) * Q, Z⟫ ≤ 0
  rw [inner_mul_proj hQt, inner_proj_mul hPt, ← Matrix.mul_assoc]
  exact hG _

/-- **The Galerkin extrapolated backward Euler step against the step of the full problem.** Let
`F(Z) = M Z - Z CᵀC` with `M` dissipative, `P`, `Q` orthogonal projectors with `Y₀ = P Y₀ Q`, let
`W₁g`, `W₂g`, `Ug` be the Galerkin backward Euler values (two steps of size `τ`, one of size
`2 τ`) and `W₁`, `W₂`, `U` those of the full problem. With `E₃ = F(F(F(Y₀)))` and `D₃` the same
for the compression `Z ↦ P F(Z) Q`,

  `‖(2 W₂g - Ug) - (2 W₂ - U)‖ ≤ 2 ‖W₁g - W₁‖ + 2 τ³ ‖D₃‖ + 2 τ³ ‖E₃‖`. -/
theorem norm_galerkinExtrapolation_sub_le
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hτ : 0 ≤ τ)
    (hP : P * P = P) (hPt : Pᵀ = P) (hQ : Q * Q = Q) (hQt : Qᵀ = Q)
    {Y₀ U W₁ W₂ Ug W₁g W₂g E₁ E₂ E₃ D₁ D₂ D₃ : Matrix m n ℝ}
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
      2 * ‖W₁g - W₁‖ + 2 * (τ ^ 3 * ‖D₃‖) + 2 * (τ ^ 3 * ‖E₃‖) := by
  obtain ⟨F, hFe, hF⟩ := exists_linearMap_inner_nonpos (C := C) hdiss hτ
  obtain ⟨G, hGe, hG⟩ := exists_linearMap_compression_inner_nonpos hPt hQt F hF
  have hFE : ∀ Z, F Z = τ • (M * Z - Z * (Cᵀ * C)) := fun Z => by rw [hFe, smul_sub]
  have hGD : ∀ Z X : Matrix m n ℝ, Z = P * X * Q →
      G Z = τ • (P * (M * Z - Z * (Cᵀ * C)) * Q) := fun Z X hZ => by
    have hz : P * Z * Q = Z := by
      rw [hZ]
      simp only [← Matrix.mul_assoc, hP]
      rw [Matrix.mul_assoc (P * X) Q Q, hQ]
    rw [hGe, hz, hFE, Matrix.mul_smul, Matrix.smul_mul]
  have nF : ‖F (F (F Y₀))‖ = τ ^ 3 * ‖E₃‖ := by
    rw [hFE Y₀, ← hE₁, map_smul, hFE E₁, ← hE₂, map_smul, map_smul, hFE E₂, ← hE₃, norm_smul,
      norm_smul, norm_smul, Real.norm_of_nonneg hτ]
    ring
  have hY : Y₀ = P * Y₀ * Q := by rw [yP, yQ]
  have nG : ‖G (G (G Y₀))‖ = τ ^ 3 * ‖D₃‖ := by
    rw [hGD Y₀ Y₀ hY, ← hD₁, map_smul, hGD D₁ _ hD₁, ← hD₂, map_smul, map_smul,
      hGD D₂ _ hD₂, ← hD₃, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hτ]
    ring
  have gg1 : W₁g - G W₁g = Y₀ := by
    rw [hGe, g1P, g1Q, hFe]
    rw [Matrix.mul_add, Matrix.add_mul, yP, yQ] at g1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_sub] at g1 ⊢
    linear_combination (norm := module) g1
  have gg2 : W₂g - G W₂g = W₁g := by
    rw [hGe, g2P, g2Q, hFe]
    rw [Matrix.mul_add, Matrix.add_mul, g1P, g1Q] at g2
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_sub] at g2 ⊢
    linear_combination (norm := module) g2
  have ggU : Ug - (2 : ℝ) • G Ug = Y₀ := by
    rw [hGe, gUP, gUQ, hFe]
    rw [Matrix.mul_add, Matrix.add_mul, yP, yQ] at gU
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_sub] at gU ⊢
    linear_combination (norm := module) gU
  have h := norm_extrapolatedEuler_sub_le_midpoint_add F G hF hG
    (by rw [hFe, ← hU]; module) (by rw [hFe, ← h1]; abel) (by rw [hFe, ← h2]; abel) ggU gg1 gg2
  rw [nF, nG] at h
  exact h

/-- **Local error of the Galerkin extrapolated backward Euler step in two-level bases, bound
in the invariance defects and the third derivatives.** In the situation of
`norm_galerkin_sub_backwardEuler_le_of_defect` (with `W₁g` as the Galerkin step) and of
`norm_galerkinExtrapolation_sub_le`,

  `‖(2 W₂g - Ug) - (2 W₂ - U)‖ ≤
    2 (2 + τ μ) τ μ · τ α₁ · (2 τ μ + τ α₀) ‖Y₀‖ + 2 τ³ ‖D₃‖ + 2 τ³ ‖E₃‖`. -/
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
        2 * (τ ^ 3 * ‖D₃‖) + 2 * (τ ^ 3 * ‖E₃‖) := by
  have a := norm_galerkin_sub_backwardEuler_le_of_defect hdiss hμ0 hμ hτ hP₀ hP₀t hP₁ hP₁t hQ₀t
    hQ₁t hα₀0 hα₁0 hα₀ hα₁ k1Eq k1Q l1Eq l1P k1P₁ k1Q₁ l1P₁ l1Q₁ yP₁ yQ₁ kEq kQ lEq lP sEq sP sQ
    h1 hPt hQt hcap g1 g1P g1Q
  have b := norm_galerkinExtrapolation_sub_le hdiss hτ hP hPt hQ hQt yP yQ hU h1 h2 gU gUP gUQ
    g1 g1P g1Q g2 g2P g2Q hE₁ hE₂ hE₃ hD₁ hD₂ hD₃
  linarith

end Extrapolation

section Damping

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] {M : Matrix m m ℝ}
  {C : Matrix k n ℝ} {τ lam : ℝ}

/-- If `CᵀC` is bounded below by `lam` (in the form `lam ‖Z‖² ≤ ‖Z Cᵀ‖²`) and `M` is dissipative,
the scaled operator `Z ↦ τ (M Z - Z CᵀC)` is a linear map with `⟪F Z, Z⟫ ≤ -τ lam ‖Z‖²`. The
case `lam = 0` is `ExtrapolatedEulerBUGStiff.exists_linearMap_inner_nonpos`. -/
theorem exists_linearMap_inner_le_neg (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hτ : 0 ≤ τ)
    (hC : ∀ Z : Matrix m n ℝ, lam * ‖Z‖ ^ 2 ≤ ‖Z * Cᵀ‖ ^ 2) :
    ∃ F : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ,
      (∀ Z, F Z = τ • (M * Z) - τ • (Z * (Cᵀ * C))) ∧ ∀ Z, ⟪F Z, Z⟫ ≤ -(τ * lam * ‖Z‖ ^ 2) := by
  obtain ⟨F, hFe, -⟩ := exists_linearMap_inner_nonpos (C := C) hdiss hτ
  refine ⟨F, hFe, fun Z => ?_⟩
  rw [hFe, inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_mul_gram,
    real_inner_self_eq_norm_sq]
  have h1 := mul_nonpos_of_nonneg_of_nonpos hτ (inner_mul_self_nonpos hdiss Z)
  have h2 := mul_le_mul_of_nonneg_left (hC Z) hτ
  linarith

/-- **Damping of the extrapolated backward Euler step of the full problem, first bound.** If
`CᵀC` is bounded below by `lam ≥ 0`, then `(1 + 12 τ lam / 7) ‖2 W₂ - U‖² ≤ ‖Y‖²`. -/
theorem sq_norm_extrapolation_mul_le_of_gram_ge (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0)
    (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) (hC : ∀ Z : Matrix m n ℝ, lam * ‖Z‖ ^ 2 ≤ ‖Z * Cᵀ‖ ^ 2)
    {Y U W₁ W₂ : Matrix m n ℝ}
    (hU : U - (2 * τ) • (M * U) + (2 * τ) • (U * (Cᵀ * C)) = Y)
    (h1 : W₁ - τ • (M * W₁) + τ • (W₁ * (Cᵀ * C)) = Y)
    (h2 : W₂ - τ • (M * W₂) + τ • (W₂ * (Cᵀ * C)) = W₁) :
    (1 + 12 * (τ * lam) / 7) * ‖(2 : ℝ) • W₂ - U‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
  obtain ⟨F, hFe, hF⟩ := exists_linearMap_inner_le_neg (C := C) hdiss hτ hC
  exact sq_norm_extrapolatedEuler_mul_le_of_coercive F (mul_nonneg hτ hlam) hF
    (by rw [hFe, ← hU]; module) (by rw [hFe, ← h1]; abel) (by rw [hFe, ← h2]; abel)

/-- **Damping of the extrapolated backward Euler step of the full problem, second bound.** If
`CᵀC` is bounded below by `lam ≥ 0`, then with `κ = τ lam`
`((1 + κ)³ + 4 κ⁴ (κ + 2)) ‖2 W₂ - U‖² ≤ (1 + κ)³ ‖Y‖²`. -/
theorem sq_norm_extrapolation_mul_le_of_gram_ge_of_stiff
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0)
    (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) (hC : ∀ Z : Matrix m n ℝ, lam * ‖Z‖ ^ 2 ≤ ‖Z * Cᵀ‖ ^ 2)
    {Y U W₁ W₂ : Matrix m n ℝ}
    (hU : U - (2 * τ) • (M * U) + (2 * τ) • (U * (Cᵀ * C)) = Y)
    (h1 : W₁ - τ • (M * W₁) + τ • (W₁ * (Cᵀ * C)) = Y)
    (h2 : W₂ - τ • (M * W₂) + τ • (W₂ * (Cᵀ * C)) = W₁) :
    ((1 + τ * lam) ^ 3 + 4 * (τ * lam) ^ 4 * (τ * lam + 2)) * ‖(2 : ℝ) • W₂ - U‖ ^ 2 ≤
      (1 + τ * lam) ^ 3 * ‖Y‖ ^ 2 := by
  obtain ⟨F, hFe, hF⟩ := exists_linearMap_inner_le_neg (C := C) hdiss hτ hC
  exact sq_norm_extrapolatedEuler_mul_le_of_coercive_of_stiff F (mul_nonneg hτ hlam) hF
    (by rw [hFe, ← hU]; module) (by rw [hFe, ← h1]; abel) (by rw [hFe, ← h2]; abel)

end Damping

end ExtrapolatedEulerBUGStiffDefect

/-! ### The hypotheses can be met -/

namespace ExtrapolatedEulerBUGStiffDefectExample

open ExtrapolatedEulerBUGStiffDefect

/-- The hypotheses on the projectors and on the steps in
`ExtrapolatedEulerBUGStiffDefect.norm_galerkinExtrapolation_sub_le_of_defect` hold for every
dissipative `M`, every `C`, every `τ ≥ 0`, every start value and all `α₀, α₁ ≥ 0` with the
identity as projectors of all levels: all steps are then steps of the full problem and the
left-hand side of the bound is zero. This shows only that these hypotheses are consistent in all
sizes; the bound `μ` on `M` is not part of the statement, and the projectors are not proper. An
instance with a proper row space, all hypotheses and a non-zero left-hand side is the last example
of this section. -/
example {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq n]
    {M : Matrix m m ℝ} {C : Matrix k n ℝ} {τ α₀ α₁ : ℝ}
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hτ : 0 ≤ τ) (hα₀0 : 0 ≤ α₀) (hα₁0 : 0 ≤ α₁)
    (Y₀ : Matrix m n ℝ) :
    ∃ (P₀ P₁ P : Matrix m m ℝ) (Q₀ Q₁ Q : Matrix n n ℝ)
      (YK1 YL1 YK YL Y₁ U W₁ W₂ Ug W₁g W₂g : Matrix m n ℝ),
      (P₀ * P₀ = P₀ ∧ P₀ᵀ = P₀ ∧ P₁ * P₁ = P₁ ∧ P₁ᵀ = P₁ ∧ Q₀ᵀ = Q₀ ∧ Q₁ᵀ = Q₁ ∧ P * P = P ∧
        Pᵀ = P ∧ Q * Q = Q ∧ Qᵀ = Q) ∧
      (∀ Z : Matrix m n ℝ, Z * Q₀ = Z →
        ‖Z * (Cᵀ * C) * Q₁ - Z * (Cᵀ * C) * Q₀‖ ≤ α₀ * ‖Z‖) ∧
      (∀ Z : Matrix m n ℝ, Z * Q₁ = Z → ‖Z * (Cᵀ * C) - Z * (Cᵀ * C) * Q₁‖ ≤ α₁ * ‖Z‖) ∧
      (YK1 = Y₀ + τ • ((M * YK1 - YK1 * (Cᵀ * C)) * Q₀) ∧ YK1 * Q₀ = YK1 ∧
        YL1 = Y₀ + τ • (P₀ * (M * YL1 - YL1 * (Cᵀ * C))) ∧ P₀ * YL1 = YL1 ∧
        P₁ * YK1 = YK1 ∧ YK1 * Q₁ = YK1 ∧ P₁ * YL1 = YL1 ∧ YL1 * Q₁ = YL1 ∧ P₁ * Y₀ = Y₀ ∧
        Y₀ * Q₁ = Y₀) ∧
      (YK = Y₀ + τ • ((M * YK - YK * (Cᵀ * C)) * Q₁) ∧ YK * Q₁ = YK ∧
        YL = Y₀ + τ • (P₁ * (M * YL - YL * (Cᵀ * C))) ∧ P₁ * YL = YL ∧
        Y₁ = P₁ * (Y₀ + τ • (M * Y₁ - Y₁ * (Cᵀ * C))) * Q₁ ∧ P₁ * Y₁ = Y₁ ∧ Y₁ * Q₁ = Y₁) ∧
      (P * YK = YK ∧ P * YL = YL ∧ P * Y₁ = Y₁ ∧ YK * Q = YK ∧ YL * Q = YL ∧ Y₁ * Q = Y₁) ∧
      (P * Y₀ = Y₀ ∧ Y₀ * Q = Y₀) ∧
      (U - (2 * τ) • (M * U) + (2 * τ) • (U * (Cᵀ * C)) = Y₀ ∧
        W₁ - τ • (M * W₁) + τ • (W₁ * (Cᵀ * C)) = Y₀ ∧
        W₂ - τ • (M * W₂) + τ • (W₂ * (Cᵀ * C)) = W₁) ∧
      (Ug = P * (Y₀ + (2 * τ) • (M * Ug - Ug * (Cᵀ * C))) * Q ∧ P * Ug = Ug ∧ Ug * Q = Ug ∧
        W₁g = P * (Y₀ + τ • (M * W₁g - W₁g * (Cᵀ * C))) * Q ∧ P * W₁g = W₁g ∧ W₁g * Q = W₁g ∧
        W₂g = P * (W₁g + τ • (M * W₂g - W₂g * (Cᵀ * C))) * Q ∧ P * W₂g = W₂g ∧
        W₂g * Q = W₂g) := by
  have hτ2 : 0 ≤ 2 * τ := by linarith
  obtain ⟨U, hU⟩ := ImplicitBUGStiffLocal.exists_backwardEuler (C := C) hdiss hτ2 Y₀
  obtain ⟨W₁, h1⟩ := ImplicitBUGStiffLocal.exists_backwardEuler (C := C) hdiss hτ Y₀
  obtain ⟨W₂, h2⟩ := ImplicitBUGStiffLocal.exists_backwardEuler (C := C) hdiss hτ W₁
  have eU : U = Y₀ + (2 * τ) • (M * U - U * (Cᵀ * C)) := by rw [← hU, smul_sub]; abel
  have e1 : W₁ = Y₀ + τ • (M * W₁ - W₁ * (Cᵀ * C)) := by rw [← h1, smul_sub]; abel
  have e2 : W₂ = W₁ + τ • (M * W₂ - W₂ * (Cᵀ * C)) := by rw [← h2, smul_sub]; abel
  refine ⟨1, 1, 1, 1, 1, 1, W₁, W₁, W₁, W₁, W₁, U, W₁, W₂, U, W₁, W₂, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ⟨hU, h1, h2⟩, ?_⟩
  · simp only [Matrix.one_mul, Matrix.transpose_one, and_self]
  · intro Z _
    simp only [Matrix.mul_one, sub_self, norm_zero]
    exact mul_nonneg hα₀0 (norm_nonneg _)
  · intro Z _
    simp only [Matrix.mul_one, sub_self, norm_zero]
    exact mul_nonneg hα₁0 (norm_nonneg _)
  · simp only [Matrix.one_mul, Matrix.mul_one, and_true, true_and]
    exact ⟨e1, e1⟩
  · simp only [Matrix.one_mul, Matrix.mul_one, and_true, true_and]
    exact ⟨e1, e1, e1⟩
  · simp only [Matrix.one_mul, Matrix.mul_one, and_self]
  · simp only [Matrix.one_mul, Matrix.mul_one, and_self]
  · simp only [Matrix.one_mul, Matrix.mul_one, and_true, true_and]
    exact ⟨eU, e1, e2⟩

/-- The lower bound on `CᵀC` in the damping bounds holds with `lam = 1` for `C = 1`. -/
example {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (Z : Matrix m n ℝ) :
    (1 : ℝ) * ‖Z‖ ^ 2 ≤ ‖Z * (1 : Matrix n n ℝ)ᵀ‖ ^ 2 := by
  rw [Matrix.transpose_one, Matrix.mul_one, one_mul]

/-! An instance with a proper row space: one row (`m = 1`, the side of `M` and of the column
projectors) and three columns (`n = 3`, the side of `CᵀC` and of the row projectors), `M = -1`,
`CᵀC` tridiagonal with the rows `(1, 1, 0)`, `(1, 2, 1)`, `(0, 1, 1)`, `τ = 1`, start value
`(3, 1, 0)`. The row space of level zero is spanned by the start value, the row spaces of levels
one and two by the first two unit vectors; they are not invariant under `CᵀC`. All matrices of
the instance have rank at most one; what is not trivial is the row projector of rank two in
dimension three and the Galerkin compression on it. -/

/-- Right multiplication by a matrix whose squared entries sum to at most `α²` is bounded by
`α` in the Frobenius norm: a form of `Frobenius.norm_mul_le` with the norm bound read off the
entries. -/
theorem norm_mul_le_mul_norm_of_sum_sq_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) {α : ℝ} (hα : 0 ≤ α) (hX : ∑ i, ∑ j, X i j ^ 2 ≤ α ^ 2)
    (Z : Matrix m n ℝ) : ‖Z * X‖ ≤ α * ‖Z‖ := by
  have h2 := Frobenius.norm_sq_eq_sum X
  have h1 : ‖X‖ ≤ α := by nlinarith [norm_nonneg X]
  rw [mul_comm]
  exact (Frobenius.norm_mul_le Z X).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg Z))

/-- Entrywise verification of an identity between small explicit matrices. -/
local macro "entries_eq" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Function.swap,
      Matrix.vecHead, Matrix.vecTail]))

local notation "Mₓ" => (-1 : Matrix (Fin 1) (Fin 1) ℝ)

local notation "Cₓ" => (!![1, 1, 0; 0, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ)

local notation "Qₒ" =>
  (!![9 / 10, 3 / 10, 0; 3 / 10, 1 / 10, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)

local notation "Qₓ" => (!![1, 0, 0; 0, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)

local notation "Yₒ" => (!![3, 1, 0] : Matrix (Fin 1) (Fin 3) ℝ)

local notation "Kₒ" => (!![30 / 37, 10 / 37, 0] : Matrix (Fin 1) (Fin 3) ℝ)

local notation "Wₒ" => (!![1, 0, 0] : Matrix (Fin 1) (Fin 3) ℝ)

local notation "Wₓ" => (!![11 / 30, -1 / 10, 1 / 30] : Matrix (Fin 1) (Fin 3) ℝ)

local notation "Uₓ" => (!![83 / 135, -1 / 27, 2 / 135] : Matrix (Fin 1) (Fin 3) ℝ)

local notation "Gₒ" => (!![4 / 11, -1 / 11, 0] : Matrix (Fin 1) (Fin 3) ℝ)

local notation "Gₓ" => (!![19 / 31, -1 / 31, 0] : Matrix (Fin 1) (Fin 3) ℝ)

local notation "Eₐ" => (!![-7, -6, -1] : Matrix (Fin 1) (Fin 3) ℝ)

local notation "Eᵦ" => (!![20, 26, 8] : Matrix (Fin 1) (Fin 3) ℝ)

local notation "Eᵧ" => (!![-66, -106, -42] : Matrix (Fin 1) (Fin 3) ℝ)

local notation "Dₐ" => (!![-7, -6, 0] : Matrix (Fin 1) (Fin 3) ℝ)

local notation "Dᵦ" => (!![20, 25, 0] : Matrix (Fin 1) (Fin 3) ℝ)

local notation "Dᵧ" => (!![-65, -95, 0] : Matrix (Fin 1) (Fin 3) ℝ)

/-- `M = -1` is dissipative. -/
theorem dotProduct_mulVec_nonpos (x : Fin 1 → ℝ) : x ⬝ᵥ Mₓ *ᵥ x ≤ 0 := by
  rw [Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]
  exact neg_nonpos.2 (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))

/-- `M = -1` is bounded by `μ = 1`. -/
theorem dotProduct_mulVec_mulVec_le (x : Fin 1 → ℝ) :
    Mₓ *ᵥ x ⬝ᵥ Mₓ *ᵥ x ≤ 1 ^ 2 * (x ⬝ᵥ x) := by
  rw [Matrix.neg_mulVec, Matrix.one_mulVec, neg_dotProduct, dotProduct_neg, neg_neg, one_pow,
    one_mul]

/-- The invariance defect of the row space of level zero is at most `2`. -/
theorem norm_mul_gram_mul_sub_le (Z : Matrix (Fin 1) (Fin 3) ℝ) :
    ‖Z * (Cₓᵀ * Cₓ) * Qₓ - Z * (Cₓᵀ * Cₓ) * Qₒ‖ ≤ 2 * ‖Z‖ := by
  have e : Z * (Cₓᵀ * Cₓ) * Qₓ - Z * (Cₓᵀ * Cₓ) * Qₒ =
      Z * (!![-1 / 5, 3 / 5, 0; -1 / 2, 3 / 2, 0; -3 / 10, 9 / 10, 0] :
        Matrix (Fin 3) (Fin 3) ℝ) := by
    have e0 : (!![-1 / 5, 3 / 5, 0; -1 / 2, 3 / 2, 0; -3 / 10, 9 / 10, 0] :
        Matrix (Fin 3) (Fin 3) ℝ) = Cₓᵀ * Cₓ * Qₓ - Cₓᵀ * Cₓ * Qₒ := by entries_eq
    rw [e0, Matrix.mul_sub, Matrix.mul_assoc Z, Matrix.mul_assoc Z]
  rw [e]
  exact norm_mul_le_mul_norm_of_sum_sq_le _ (by norm_num) (by norm_num [Fin.sum_univ_succ]) Z

/-- The invariance defect of the row space of levels one and two is at most `2`. -/
theorem norm_mul_gram_sub_le (Z : Matrix (Fin 1) (Fin 3) ℝ) :
    ‖Z * (Cₓᵀ * Cₓ) - Z * (Cₓᵀ * Cₓ) * Qₓ‖ ≤ 2 * ‖Z‖ := by
  have e : Z * (Cₓᵀ * Cₓ) - Z * (Cₓᵀ * Cₓ) * Qₓ =
      Z * (!![0, 0, 0; 0, 0, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) := by
    have e0 : (!![0, 0, 0; 0, 0, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) =
        Cₓᵀ * Cₓ - Cₓᵀ * Cₓ * Qₓ := by entries_eq
    rw [e0, Matrix.mul_sub, Matrix.mul_assoc Z]
  rw [e]
  exact norm_mul_le_mul_norm_of_sum_sq_le _ (by norm_num) (by norm_num [Fin.sum_univ_succ]) Z

/-- The K-step of level one (row projector of level zero), and the L-step of level one, the
three steps of level two and the Galerkin backward Euler step, which all equal the backward
Euler step `(1, 0, 0)` of the full problem here because there is only one row (`m = 1`, so the
column projector is `1`). -/
theorem steps_eq :
    Kₒ = Yₒ + (1 : ℝ) • ((Mₓ * Kₒ - Kₒ * (Cₓᵀ * Cₓ)) * Qₒ) ∧
    Wₒ = Yₒ + (1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ) * (Mₓ * Wₒ - Wₒ * (Cₓᵀ * Cₓ))) ∧
    Wₒ = Yₒ + (1 : ℝ) • ((Mₓ * Wₒ - Wₒ * (Cₓᵀ * Cₓ)) * Qₓ) ∧
    Wₒ = (1 : Matrix (Fin 1) (Fin 1) ℝ) * (Yₒ + (1 : ℝ) • (Mₓ * Wₒ - Wₒ * (Cₓᵀ * Cₓ))) * Qₓ ∧
    Wₒ - (1 : ℝ) • (Mₓ * Wₒ) + (1 : ℝ) • (Wₒ * (Cₓᵀ * Cₓ)) = Yₒ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> entries_eq

/-- The remaining backward Euler values of the full problem, `W₂` and `U`, and of the Galerkin
problem in the row space of level two. -/
theorem extrapolation_steps_eq :
    Wₓ - (1 : ℝ) • (Mₓ * Wₓ) + (1 : ℝ) • (Wₓ * (Cₓᵀ * Cₓ)) = Wₒ ∧
    Uₓ - (2 * 1 : ℝ) • (Mₓ * Uₓ) + (2 * 1 : ℝ) • (Uₓ * (Cₓᵀ * Cₓ)) = Yₒ ∧
    Gₒ = (1 : Matrix (Fin 1) (Fin 1) ℝ) * (Wₒ + (1 : ℝ) • (Mₓ * Gₒ - Gₒ * (Cₓᵀ * Cₓ))) * Qₓ ∧
    Gₓ = (1 : Matrix (Fin 1) (Fin 1) ℝ) *
      (Yₒ + (2 * 1 : ℝ) • (Mₓ * Gₓ - Gₓ * (Cₓᵀ * Cₓ))) * Qₓ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> entries_eq

/-- The explicit matrices are captured by the projectors: `Y Q = Y` for the start value and the
K-step with the projector of level zero, and for all steps with the projector of levels one and
two; the projectors are symmetric idempotents. -/
theorem capture_eq :
    (Kₒ * Qₒ = Kₒ ∧ Kₒ * Qₓ = Kₒ ∧ Wₒ * Qₓ = Wₒ ∧ Yₒ * Qₓ = Yₒ ∧ Gₒ * Qₓ = Gₒ ∧
      Gₓ * Qₓ = Gₓ) ∧ Qₒᵀ = Qₒ ∧ Qₓᵀ = Qₓ ∧ Qₓ * Qₓ = Qₓ := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> entries_eq

/-- The third derivative `F³(Y₀) = (-66, -106, -42)` and its compression `(-65, -95, 0)`. -/
theorem derivatives_eq :
    (Eₐ = Mₓ * Yₒ - Yₒ * (Cₓᵀ * Cₓ) ∧ Eᵦ = Mₓ * Eₐ - Eₐ * (Cₓᵀ * Cₓ) ∧
      Eᵧ = Mₓ * Eᵦ - Eᵦ * (Cₓᵀ * Cₓ)) ∧
    Dₐ = (1 : Matrix (Fin 1) (Fin 1) ℝ) * (Mₓ * Yₒ - Yₒ * (Cₓᵀ * Cₓ)) * Qₓ ∧
    Dᵦ = (1 : Matrix (Fin 1) (Fin 1) ℝ) * (Mₓ * Dₐ - Dₐ * (Cₓᵀ * Cₓ)) * Qₓ ∧
    Dᵧ = (1 : Matrix (Fin 1) (Fin 1) ℝ) * (Mₓ * Dᵦ - Dᵦ * (Cₓᵀ * Cₓ)) * Qₓ := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> entries_eq

/-- **An instance of the local error bound with a proper row space.** For `M = -1` (one row; every
matrix of the instance has rank at most one), `CᵀC` with the rows `(1, 1, 0)`, `(1, 2, 1)`,
`(0, 1, 1)`, `τ = 1`, `μ = 1`, the start value `(3, 1, 0)`, the row projector of level zero onto
the start value and the row projector of levels one and two onto the first two unit vectors (rank
two in dimension three, not invariant under `CᵀC`), all hypotheses of
`ExtrapolatedEulerBUGStiffDefect.norm_galerkinExtrapolation_sub_le_of_defect` hold with
`α₀ = α₁ = 2`: the proof applies the theorem. The Galerkin extrapolated step
`2 (4/11, -1/11, 0) - (19/31, -1/31, 0)` differs from the extrapolated step of the full problem,
so the left-hand side of the bound is not zero. Because `m = 1` (the column projector is `1`), the
Galerkin backward Euler step is exact in this instance; the instance does not show that the bound
is sharp (its right-hand side is much larger than the left-hand side). -/
example :
    (2 : ℝ) • Gₒ - Gₓ - ((2 : ℝ) • Wₓ - Uₓ) ≠ 0 ∧ Qₓ ≠ 1 ∧
    ‖(2 : ℝ) • Gₒ - Gₓ - ((2 : ℝ) • Wₓ - Uₓ)‖ ≤
      2 * ((2 + 1 * 1) * (1 * 1 * (1 * 2) * (2 * (1 * 1) + 1 * 2) * ‖Yₒ‖)) +
        2 * (1 ^ 3 * ‖Dᵧ‖) + 2 * (1 ^ 3 * ‖Eᵧ‖) := by
  obtain ⟨k1Eq, l1Eq, kEq, sEq, h1⟩ := steps_eq
  obtain ⟨h2, hU, g2, gU⟩ := extrapolation_steps_eq
  obtain ⟨⟨k1Q, k1Q₁, wQ, yQ, g2Q, gUQ⟩, hQ₀t, hQt, hQ⟩ := capture_eq
  obtain ⟨⟨hE₁, hE₂, hE₃⟩, hD₁, hD₂, hD₃⟩ := derivatives_eq
  have one1 : ∀ Z : Matrix (Fin 1) (Fin 3) ℝ, (1 : Matrix (Fin 1) (Fin 1) ℝ) * Z = Z :=
    Matrix.one_mul
  have h11 : (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1 = 1 := Matrix.one_mul 1
  have h1t : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = 1 := Matrix.transpose_one
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have h3 := congrFun (congrFun h 0) 2
    norm_num at h3
  · have h3 := congrFun (congrFun h 2) 2
    norm_num at h3
  · exact norm_galerkinExtrapolation_sub_le_of_defect (M := Mₓ) (C := Cₓ) (τ := 1) (μ := 1)
      (α₀ := 2) (α₁ := 2) (P := 1) (Q := Qₓ) (P₀ := 1) (P₁ := 1) (Q₀ := Qₒ) (Q₁ := Qₓ)
      (YK := Wₒ) (YL := Wₒ) (Y₁ := Wₒ)
      dotProduct_mulVec_nonpos zero_le_one dotProduct_mulVec_mulVec_le zero_le_one h11 h1t h11
      h1t hQ₀t hQt zero_le_two zero_le_two (fun Z _ => norm_mul_gram_mul_sub_le Z)
      (fun Z _ => norm_mul_gram_sub_le Z) k1Eq k1Q l1Eq (one1 _) (one1 _) k1Q₁ (one1 _) wQ
      (one1 _) yQ kEq wQ l1Eq (one1 _) sEq (one1 _) wQ h11 h1t hQ hQt
      ⟨one1 _, one1 _, one1 _, wQ, wQ, wQ⟩ (one1 _) yQ hU h1 h2 gU (one1 _) gUQ sEq (one1 _) wQ
      g2 (one1 _) g2Q hE₁ hE₂ hE₃ hD₁ hD₂ hD₃

end ExtrapolatedEulerBUGStiffDefectExample

end LeanDLRA
