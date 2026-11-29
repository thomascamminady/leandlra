import LeanDLRA.Foundations.OneSided
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two solutions of one-sided Lipschitz fields with a defect that depends on time

`LeanDLRA/Foundations/OneSided.lean` compares two approximate solutions of one one-sided Lipschitz
field with constant defects (`norm_sub_le_gronwallBound_of_inner_le`). This file compares two
solutions of two fields with a defect that depends on time and is only continuous on `[0, T]`:
if `F₁`, `F₂` are one-sided Lipschitz with constant `ℓ` (`⟪F t x - F t y, x - y⟫ ≤ ℓ ‖x - y‖²`)
and at every time their values differ by at most `a ‖A₁(t) - A₂(t)‖ + d(t)` at one of the two
states `A₁(t)`, `A₂(t)` (which one may change with `t`), then

    ‖A₁(T) - A₂(T)‖ ≤ e^{(ℓ+a)T} ‖A₁(0) - A₂(0)‖ + ∫₀ᵀ e^{(ℓ+a)(T-s)} d(s) ds.

There is no sign condition on `ℓ`, `a` or `d`. The right Dini derivative of `‖A₁ - A₂‖` is
`⟪e, e'⟫ / ‖e‖` where the solutions differ (`e = A₁ - A₂`), and at most `‖e'‖` where they meet at
a state `X`; there `e' = F₁(t, X) - F₂(t, X)`, whose norm is at most `d(t)` by the hypothesis. So
the norm bound on the difference of the fields replaces the sign condition on the source that
Grönwall's inequality for `⟪e, e'⟫` needs.

A curve `Z` with right derivatives `Z'` solves the field `X ↦ Z'(t) + F(t, X) - F(t, Z(t))`. This
field is one-sided Lipschitz with the constant of `F` and differs from `F` by the defect
`Z'(t) - F(t, Z(t))` at every state, so the comparison of a curve with a defect and a solution is
a case of the comparison of two solutions. With the field `X ↦ Z'(t)`, which is one-sided
Lipschitz with constant `0`, the same statement is Grönwall's inequality for `‖Z - A‖` from a
bound on `‖Z'(t) - F(t, A(t))‖`.

The comparison of two solutions is the perturbation bound for one-sided Lipschitz fields
(arXiv 2403.19234 (Feischl, Lasser, Lubich, Nick), Proposition 3.1); the choice of the state at
each time gives the smaller of two defects.

## Main results

* `LeanDLRA.le_exp_mul_mul_add_integral_of_liminf_slope_right_le`: Grönwall's inequality with a
  constant rate from a bound on the right Dini derivative, with a source that is continuous on
  `[0, T]`.
* `LeanDLRA.norm_sub_le_exp_mul_add_integral_of_oneSided`: two solutions of two one-sided
  Lipschitz fields that are close at one of the two states.
* `LeanDLRA.norm_sub_le_exp_mul_add_integral_of_oneSided_of_defect`: a curve with a defect and a
  solution of a one-sided Lipschitz field.
-/

open Set Filter
open scoped Topology RealInnerProductSpace

namespace LeanDLRA

/-- **Grönwall's inequality from a bound on the right Dini derivative, constant rate.** Let `φ`
and `g` be continuous on `[0, T]`, and let the lower right Dini derivative of `φ` be at most
`K φ(x) + g(x)` at every `x ∈ [0, T)`: for every `r > K φ(x) + g(x)` there are points `z > x`
arbitrarily close to `x` at which the slope of `φ` from `x` to `z` is less than `r`. Then
`φ T ≤ e^{KT} φ 0 + ∫₀ᵀ e^{K(T-s)} g(s) ds`. No sign condition on `K`, `g` or `φ`. -/
theorem le_exp_mul_mul_add_integral_of_liminf_slope_right_le {φ g : ℝ → ℝ} {K T : ℝ}
    (hT : 0 ≤ T) (hφ : ContinuousOn φ (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (bound : ∀ x ∈ Ico 0 T, ∀ r, K * φ x + g x < r → ∃ᶠ z in 𝓝[>] x, slope φ x z < r) :
    φ T ≤ Real.exp (K * T) * φ 0 + ∫ s in (0 : ℝ)..T, Real.exp (K * (T - s)) * g s := by
  obtain ⟨g₀, hg₀, hgg⟩ : ∃ g₀ : ℝ → ℝ, Continuous g₀ ∧ ∀ s ∈ Icc (0 : ℝ) T, g₀ s = g s :=
    ⟨IccExtend hT ((Icc (0 : ℝ) T).domRestrict g), hg.domRestrict.Icc_extend',
      fun s hs => by rw [IccExtend_of_mem _ _ hs, domRestrict_apply]⟩
  have hc : Continuous fun s => Real.exp (-(K * s)) * g₀ s :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hg₀
  obtain ⟨G, hG, hGdef⟩ : ∃ G : ℝ → ℝ, (∀ x, HasDerivAt G (Real.exp (-(K * x)) * g₀ x) x) ∧
      ∀ x, G x = ∫ s in (0 : ℝ)..x, Real.exp (-(K * s)) * g₀ s :=
    ⟨fun x => ∫ s in (0 : ℝ)..x, Real.exp (-(K * s)) * g₀ s,
      fun x => (hc.integral_hasStrictDerivAt 0 x).hasDerivAt, fun _ => rfl⟩
  have hB : ∀ ε x : ℝ, HasDerivAt (fun x => Real.exp (K * x) * (φ 0 + G x + ε * x))
      (K * (Real.exp (K * x) * (φ 0 + G x + ε * x)) + g₀ x + ε * Real.exp (K * x)) x := by
    intro ε x
    have h1 : HasDerivAt (fun x => Real.exp (K * x)) (Real.exp (K * x) * (K * 1)) x :=
      ((hasDerivAt_id x).const_mul K).exp
    have h2 : HasDerivAt (fun x => φ 0 + G x + ε * x) (Real.exp (-(K * x)) * g₀ x + ε * 1) x :=
      ((hG x).const_add (φ 0)).add ((hasDerivAt_id x).const_mul ε)
    have he : Real.exp (K * x) * Real.exp (-(K * x)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    refine (h1.mul h2).congr_deriv ?_
    linear_combination (g₀ x) * he
  have hmain : ∀ ε > 0, φ T ≤ Real.exp (K * T) * (φ 0 + G T + ε * T) := by
    intro ε hε
    refine image_le_of_liminf_slope_right_lt_deriv_boundary (f := φ)
      (f' := fun x => K * φ x + g₀ x) hφ
      (fun x hx r hr => bound x hx r (by rwa [← hgg x (Ico_subset_Icc_self hx)]))
      (B := fun x => Real.exp (K * x) * (φ 0 + G x + ε * x)) ?_ (hB ε)
      (fun x _ (heq : φ x = Real.exp (K * x) * (φ 0 + G x + ε * x)) => ?_) (right_mem_Icc.2 hT)
    · simp [hGdef]
    · simp only [heq]
      linarith [mul_pos hε (Real.exp_pos (K * x))]
  have hmain2 : φ T ≤ Real.exp (K * T) * (φ 0 + G T) := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hpos : 0 < Real.exp (K * T) * T + 1 := by
      have := mul_nonneg (Real.exp_pos (K * T)).le hT
      linarith
    have h := hmain (η / (Real.exp (K * T) * T + 1)) (div_pos hη hpos)
    have h2 : Real.exp (K * T) * (η / (Real.exp (K * T) * T + 1) * T) ≤ η := by
      have e : Real.exp (K * T) * (η / (Real.exp (K * T) * T + 1) * T) =
          η * (Real.exp (K * T) * T) / (Real.exp (K * T) * T + 1) := by ring
      rw [e, div_le_iff₀ hpos]
      nlinarith
    have e2 : Real.exp (K * T) * (φ 0 + G T + η / (Real.exp (K * T) * T + 1) * T) =
        Real.exp (K * T) * (φ 0 + G T) +
          Real.exp (K * T) * (η / (Real.exp (K * T) * T + 1) * T) := by ring
    linarith
  have hI : Real.exp (K * T) * G T = ∫ s in (0 : ℝ)..T, Real.exp (K * (T - s)) * g s := by
    rw [hGdef, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT] at hs
    rw [hgg s hs, ← mul_assoc, ← Real.exp_add, show K * T + -(K * s) = K * (T - s) by ring]
  rw [mul_add, hI] at hmain2
  exact hmain2

/-- **Non-vacuity of `le_exp_mul_mul_add_integral_of_liminf_slope_right_le`, with a negative
source**: the constant `φ = 1` with the rate `K = 1` and the source `g = -1` on `[0, 1]`; the
slopes are `0 = K φ + g`, and the conclusion `1 ≤ e - (e - 1)` holds with equality. -/
example : (1 : ℝ) ≤ Real.exp (1 * 1) * 1 + ∫ s in (0 : ℝ)..1, Real.exp (1 * (1 - s)) * (-1) :=
  le_exp_mul_mul_add_integral_of_liminf_slope_right_le (φ := fun _ => 1) (g := fun _ => -1)
    zero_le_one continuousOn_const continuousOn_const
    (fun x _ r hr => Frequently.of_forall fun z => by
      rw [slope_def_field]
      norm_num at hr ⊢
      exact hr)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Two one-sided Lipschitz fields that are close at one of the two states.** Let `F₁`, `F₂` be
one-sided Lipschitz with constant `ℓ`, with solutions `A₁`, `A₂` on `[0, T]`, and let `d` be
continuous on `[0, T]`. If at every `t ∈ [0, T)` the two fields differ by at most
`a ‖A₁(t) - A₂(t)‖ + d(t)` at `A₁(t)` or at `A₂(t)`, then
`‖A₁(T) - A₂(T)‖ ≤ e^{(ℓ+a)T} ‖A₁(0) - A₂(0)‖ + ∫₀ᵀ e^{(ℓ+a)(T-s)} d(s) ds`. The state at which
the two fields are compared may depend on `t`; there is no sign condition on `ℓ`, `a` or `d`. -/
theorem norm_sub_le_exp_mul_add_integral_of_oneSided {F₁ F₂ : ℝ → E → E} {A₁ A₂ : ℝ → E}
    {d : ℝ → ℝ} {ℓ a T : ℝ} (hF₁ : IsOneSidedLipschitzField F₁ ℓ)
    (hF₂ : IsOneSidedLipschitzField F₂ ℓ) (hA₁ : ODESolution F₁ A₁ 0 T)
    (hA₂ : ODESolution F₂ A₂ 0 T) (hd : ContinuousOn d (Icc 0 T))
    (hdiff : ∀ t ∈ Ico (0 : ℝ) T,
      ‖F₁ t (A₁ t) - F₂ t (A₁ t)‖ ≤ a * ‖A₁ t - A₂ t‖ + d t ∨
        ‖F₁ t (A₂ t) - F₂ t (A₂ t)‖ ≤ a * ‖A₁ t - A₂ t‖ + d t)
    (hT : 0 ≤ T) :
    ‖A₁ T - A₂ T‖ ≤ Real.exp ((ℓ + a) * T) * ‖A₁ 0 - A₂ 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp ((ℓ + a) * (T - s)) * d s := by
  refine le_exp_mul_mul_add_integral_of_liminf_slope_right_le (φ := fun t => ‖A₁ t - A₂ t‖) hT
    (hA₁.cont.sub hA₂.cont).norm hd fun x hx r hr => ?_
  have he : HasDerivWithinAt (fun t => A₁ t - A₂ t) (F₁ x (A₁ x) - F₂ x (A₂ x)) (Ici x) x :=
    (hA₁.deriv x hx).sub (hA₂.deriv x hx)
  by_cases hx0 : A₁ x - A₂ x = 0
  · -- the solutions meet: the velocity difference is the difference of the fields at one state
    have h12 : A₁ x = A₂ x := sub_eq_zero.1 hx0
    have hn : ‖A₁ x - A₂ x‖ = 0 := by rw [hx0, norm_zero]
    have hdx : ‖F₁ x (A₁ x) - F₂ x (A₂ x)‖ ≤ d x := by
      rcases hdiff x hx with h | h
      · rw [hn, mul_zero, zero_add] at h
        rw [← h12]
        exact h
      · rw [hn, mul_zero, zero_add] at h
        rw [h12]
        exact h
    simp only [hn, mul_zero, zero_add] at hr
    exact he.liminf_right_slope_norm_le (hdx.trans_lt hr)
  · -- the norm is differentiable; its derivative is bounded with the one-sided constant
    have hd' := hasDerivWithinAt_norm_of_ne he hx0
    have hpos : 0 < ‖A₁ x - A₂ x‖ := norm_pos_iff.2 hx0
    have hn := hpos.le
    have hinner : ⟪A₁ x - A₂ x, F₁ x (A₁ x) - F₂ x (A₂ x)⟫ ≤
        ((ℓ + a) * ‖A₁ x - A₂ x‖ + d x) * ‖A₁ x - A₂ x‖ := by
      rcases hdiff x hx with h | h
      · have e : F₁ x (A₁ x) - F₂ x (A₂ x) =
            (F₂ x (A₁ x) - F₂ x (A₂ x)) + (F₁ x (A₁ x) - F₂ x (A₁ x)) := by abel
        have h1 : ⟪A₁ x - A₂ x, F₂ x (A₁ x) - F₂ x (A₂ x)⟫ ≤ ℓ * ‖A₁ x - A₂ x‖ ^ 2 := by
          rw [real_inner_comm]
          exact hF₂ x (A₁ x) (A₂ x)
        have h2 : ⟪A₁ x - A₂ x, F₁ x (A₁ x) - F₂ x (A₁ x)⟫ ≤
            ‖A₁ x - A₂ x‖ * (a * ‖A₁ x - A₂ x‖ + d x) :=
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h hn)
        rw [e, inner_add_right]
        nlinarith
      · have e : F₁ x (A₁ x) - F₂ x (A₂ x) =
            (F₁ x (A₁ x) - F₁ x (A₂ x)) + (F₁ x (A₂ x) - F₂ x (A₂ x)) := by abel
        have h1 : ⟪A₁ x - A₂ x, F₁ x (A₁ x) - F₁ x (A₂ x)⟫ ≤ ℓ * ‖A₁ x - A₂ x‖ ^ 2 := by
          rw [real_inner_comm]
          exact hF₁ x (A₁ x) (A₂ x)
        have h2 : ⟪A₁ x - A₂ x, F₁ x (A₂ x) - F₂ x (A₂ x)⟫ ≤
            ‖A₁ x - A₂ x‖ * (a * ‖A₁ x - A₂ x‖ + d x) :=
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h hn)
        rw [e, inner_add_right]
        nlinarith
    have hle : ⟪A₁ x - A₂ x, F₁ x (A₁ x) - F₂ x (A₂ x)⟫ / ‖A₁ x - A₂ x‖ ≤
        (ℓ + a) * ‖A₁ x - A₂ x‖ + d x := by
      rw [div_le_iff₀ hpos]
      exact hinner
    exact hd'.liminf_right_slope_le (hle.trans_lt hr)

/-- **A curve with a defect and a solution, one-sided rate.** Let `F` be one-sided Lipschitz with
constant `ℓ`, `A` a solution on `[0, T]`, and let `Z` be continuous on `[0, T]` with right
derivatives `Z'` on `[0, T)` such that `‖Z'(t) - F(t, Z(t))‖ ≤ a ‖Z(t) - A(t)‖ + δ(t)`, with `δ`
continuous on `[0, T]`. Then
`‖Z(T) - A(T)‖ ≤ e^{(ℓ+a)T} ‖Z(0) - A(0)‖ + ∫₀ᵀ e^{(ℓ+a)(T-s)} δ(s) ds`. The proof applies
`norm_sub_le_exp_mul_add_integral_of_oneSided` to `F` and the field
`X ↦ Z'(t) + F(t, X) - F(t, Z(t))`, which `Z` solves. -/
theorem norm_sub_le_exp_mul_add_integral_of_oneSided_of_defect {F : ℝ → E → E}
    {A Z Z' : ℝ → E} {δ : ℝ → ℝ} {ℓ a T : ℝ} (hF : IsOneSidedLipschitzField F ℓ)
    (hA : ODESolution F A 0 T) (hZc : ContinuousOn Z (Icc 0 T))
    (hZ : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt Z (Z' t) (Ici t) t)
    (hδ : ContinuousOn δ (Icc 0 T))
    (hdef : ∀ t ∈ Ico (0 : ℝ) T, ‖Z' t - F t (Z t)‖ ≤ a * ‖Z t - A t‖ + δ t) (hT : 0 ≤ T) :
    ‖Z T - A T‖ ≤ Real.exp ((ℓ + a) * T) * ‖Z 0 - A 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp ((ℓ + a) * (T - s)) * δ s := by
  have hG : IsOneSidedLipschitzField (fun t X => Z' t + (F t X - F t (Z t))) ℓ := fun t X Y => by
    have e : Z' t + (F t X - F t (Z t)) - (Z' t + (F t Y - F t (Z t))) = F t X - F t Y := by
      abel
    beta_reduce
    rw [e]
    exact hF t X Y
  have hZs : ODESolution (fun t X => Z' t + (F t X - F t (Z t))) Z 0 T :=
    ⟨hZc, fun t ht => by
      simp only [sub_self, add_zero]
      exact hZ t ht⟩
  refine norm_sub_le_exp_mul_add_integral_of_oneSided hG hF hZs hA hδ
    (fun t ht => Or.inl ?_) hT
  simp only [sub_self, add_zero]
  exact hdef t ht

/-- **Non-vacuity of `norm_sub_le_exp_mul_add_integral_of_oneSided`**, with equality: the fields
`0` and `1` on `ℝ` (one-sided Lipschitz with constant `0`) differ by `d = 1`, their solutions
from `0` are `0` and `t`, and at `T = 1` the bound `1 ≤ e⁰ · 0 + ∫₀¹ e⁰ · 1` is attained. -/
example : ‖(0 : ℝ) - 1‖ ≤ Real.exp ((0 + 0) * 1) * ‖(0 : ℝ) - 0‖ +
    ∫ s in (0 : ℝ)..1, Real.exp ((0 + 0) * (1 - s)) * 1 :=
  norm_sub_le_exp_mul_add_integral_of_oneSided (F₁ := fun _ _ => (0 : ℝ))
    (F₂ := fun _ _ => (1 : ℝ)) (A₁ := fun _ => (0 : ℝ)) (A₂ := fun t => t) (d := fun _ => 1)
    (fun t x y => by simp) (fun t x y => by simp)
    ⟨continuousOn_const, fun t _ => hasDerivWithinAt_const t _ _⟩
    ⟨continuousOn_id, fun t _ => hasDerivWithinAt_id t _⟩ continuousOn_const
    (fun t _ => Or.inl (by norm_num)) zero_le_one

/-- **Non-vacuity of `norm_sub_le_exp_mul_add_integral_of_oneSided_of_defect` with the extra
rate**, with equality: `F = 0` (constant `ℓ = 0`), `A = 0`, the curve `Z(t) = eᵗ - 1` with
`‖Z'(t) - F(t, Z(t))‖ = eᵗ = 1 · ‖Z(t) - A(t)‖ + 1` (`a = 1`, `δ = 1`), and at `T = 1` the bound
`e - 1 ≤ e · 0 + ∫₀¹ e^{1-s} ds` is attained. -/
example : ‖(Real.exp 1 - 1) - 0‖ ≤ Real.exp ((0 + 1) * 1) * ‖(Real.exp 0 - 1) - 0‖ +
    ∫ s in (0 : ℝ)..1, Real.exp ((0 + 1) * (1 - s)) * 1 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp t) t := fun t =>
    (Real.hasDerivAt_exp t).sub_const 1
  exact norm_sub_le_exp_mul_add_integral_of_oneSided_of_defect (F := fun _ _ => (0 : ℝ))
    (A := fun _ => (0 : ℝ)) (Z := fun t => Real.exp t - 1) (Z' := Real.exp) (δ := fun _ => 1)
    (a := 1) (fun t x y => by simp)
    ⟨continuousOn_const, fun t _ => hasDerivWithinAt_const t _ _⟩
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
    continuousOn_const
    (fun t ht => by
      have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht.1
      rw [sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t),
        abs_of_nonneg (by linarith)]
      linarith) zero_le_one

end LeanDLRA
