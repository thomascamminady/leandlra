import LeanDLRA.Research.ExtrapolatedEulerBUGStiff

/-!
# Extrapolated backward Euler: damping, and the distance to the implicit midpoint step

Let `F` be a linear map on a real inner product space (the scaled operator `τ L` of a linear
problem), `u` the backward Euler value of size two from `y` (`u - 2 F u = y`) and `w₁`, `w₂` the
values after one and two backward Euler steps of size one. The extrapolated step is `2 w₂ - u`
(see `ExtrapolatedEulerBUGStiff`), the implicit midpoint step is `2 w₁ - y`.

* The two steps differ by `2 F (u - w₂)`, and for a dissipative `F` this is at most `2 ‖F³ y‖`.
  For two dissipative maps `F` and `G` (a problem and its Galerkin compression) with the same
  start value, the extrapolated steps therefore differ by at most twice the difference of the
  backward Euler values plus `2 ‖G³ y‖ + 2 ‖F³ y‖`.
* If `⟪F v, v⟫ ≤ -κ ‖v‖²` with `κ ≥ 0`, the extrapolated step damps:
  `(1 + 12 κ / 7) ‖2 w₂ - u‖² ≤ ‖y‖²` and
  `((1 + κ)³ + 4 κ⁴ (κ + 2)) ‖2 w₂ - u‖² ≤ (1 + κ)³ ‖y‖²`. The second bound has the decay
  `1 / (2 κ)` of the scalar stability function for large `κ`. Both follow from the energy
  identity of the step. The factors are not the smallest possible ones for a given `κ`, and
  for `κ = 0` they only say that the step is nonexpansive.
* Run bound with damping: with a factor `q` such that `1 ≤ q² (1 + 12 κ / 7)`, the error of any
  sequence against any reference is at most `q ^ N` times the start error plus the sum of the
  defects of both sequences in the step, the defect of step `j` weighted by `q ^ (N - 1 - j)`.

## Main results

* `ExtrapolatedEulerDamping.extrapolatedEuler_eq_midpoint_sub`
* `ExtrapolatedEulerDamping.norm_extrapolatedEuler_sub_le_midpoint_add`
* `ExtrapolatedEulerDamping.sq_norm_extrapolatedEuler_mul_le_of_coercive`
* `ExtrapolatedEulerDamping.sq_norm_extrapolatedEuler_mul_le_of_coercive_of_stiff`
* `ExtrapolatedEulerDamping.norm_sub_le_pow_mul_add_sum_of_coercive`

## References

* [MenaEtAl2018] for the extrapolated backward Euler step in a low-rank setting.
* [LubichNick2025] for the comparison of a step with the exact step from the same start value.
-/

open scoped RealInnerProductSpace
open Finset

namespace LeanDLRA

namespace ExtrapolatedEulerDamping

open ExtrapolatedEulerBUGStiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The extrapolated backward Euler step and the implicit midpoint step.** With `u - 2 F u = y`,
`w₁ - F w₁ = y`, `w₂ - F w₂ = w₁` the extrapolated value is the implicit midpoint value
`2 w₁ - y` minus `2 F (u - w₂)`. -/
theorem extrapolatedEuler_eq_midpoint_sub (F : E →ₗ[ℝ] E) {y u w₁ w₂ : E}
    (hu : u - (2 : ℝ) • F u = y) (h2 : w₂ - F w₂ = w₁) :
    (2 : ℝ) • w₂ - u = (2 : ℝ) • w₁ - y - (2 : ℝ) • F (u - w₂) := by
  rw [map_sub, ← hu, ← h2]
  module

/-- The difference of the two backward Euler approximations solves a backward Euler equation of
size two with the right-hand side `F² w₂`. -/
theorem sub_sub_two_smul_map_eq (F : E →ₗ[ℝ] E) {y u w₁ w₂ : E}
    (hu : u - (2 : ℝ) • F u = y) (h1 : w₁ - F w₁ = y) (h2 : w₂ - F w₂ = w₁) :
    u - w₂ - (2 : ℝ) • F (u - w₂) = F (F w₂) := by
  have h3 : w₂ - F w₂ - F (w₂ - F w₂) = y := by rw [h2]; exact h1
  rw [map_sub] at h3
  rw [map_sub, ← sub_eq_zero]
  have h4 : u - (2 : ℝ) • F u - (w₂ - F w₂ - (F w₂ - F (F w₂))) = 0 := by rw [hu, h3, sub_self]
  rw [← h4]
  module

/-- For a dissipative linear map the difference of the extrapolated backward Euler step and the
implicit midpoint step is of third order: `‖F (u - w₂)‖ ≤ ‖F³ y‖`. -/
theorem norm_map_sub_le_norm_map_map_map (F : E →ₗ[ℝ] E) (hF : ∀ x, ⟪F x, x⟫ ≤ 0)
    {y u w₁ w₂ : E} (hu : u - (2 : ℝ) • F u = y) (h1 : w₁ - F w₁ = y) (h2 : w₂ - F w₂ = w₁) :
    ‖F (u - w₂)‖ ≤ ‖F (F (F y))‖ := by
  have hF2 : ∀ x, ⟪((2 : ℝ) • F) x, x⟫ ≤ 0 := fun x => by
    rw [LinearMap.smul_apply, real_inner_smul_left]
    linarith [hF x]
  have hc := congrArg F (sub_sub_two_smul_map_eq F hu h1 h2)
  rw [map_sub, map_smul] at hc
  have e1 : F (u - w₂) - ((2 : ℝ) • F) (F (u - w₂)) = F (F (F w₂)) := by
    rw [LinearMap.smul_apply]; exact hc
  have e2 : F (F (F w₂)) - F (F (F (F w₂))) = F (F (F w₁)) := by
    rw [← h2]; simp only [map_sub]
  have e3 : F (F (F w₁)) - F (F (F (F w₁))) = F (F (F y)) := by
    rw [← h1]; simp only [map_sub]
  exact (norm_le_of_sub_map_eq _ hF2 e1).trans
    ((norm_le_of_sub_map_eq F hF e2).trans (norm_le_of_sub_map_eq F hF e3))

/-- **Two dissipative maps, one start value.** Let `F` and `G` be dissipative (for example a
linear problem and its Galerkin compression) and take the extrapolated backward Euler step of
both from the same `y`. The results differ by at most twice the difference of the backward Euler
values of size one, plus `2 ‖G³ y‖ + 2 ‖F³ y‖`. -/
theorem norm_extrapolatedEuler_sub_le_midpoint_add (F G : E →ₗ[ℝ] E)
    (hF : ∀ x, ⟪F x, x⟫ ≤ 0) (hG : ∀ x, ⟪G x, x⟫ ≤ 0) {y u w₁ w₂ ug w₁g w₂g : E}
    (hu : u - (2 : ℝ) • F u = y) (h1 : w₁ - F w₁ = y) (h2 : w₂ - F w₂ = w₁)
    (gu : ug - (2 : ℝ) • G ug = y) (g1 : w₁g - G w₁g = y) (g2 : w₂g - G w₂g = w₁g) :
    ‖(2 : ℝ) • w₂g - ug - ((2 : ℝ) • w₂ - u)‖ ≤
      2 * ‖w₁g - w₁‖ + 2 * ‖G (G (G y))‖ + 2 * ‖F (F (F y))‖ := by
  have e : (2 : ℝ) • w₂g - ug - ((2 : ℝ) • w₂ - u) =
      (2 : ℝ) • (w₁g - w₁) - (2 : ℝ) • G (ug - w₂g) + (2 : ℝ) • F (u - w₂) := by
    rw [extrapolatedEuler_eq_midpoint_sub F hu h2, extrapolatedEuler_eq_midpoint_sub G gu g2]
    module
  have n2 : ‖(2 : ℝ)‖ = 2 := by norm_num
  have a1 := norm_map_sub_le_norm_map_map_map G hG gu g1 g2
  have a2 := norm_map_sub_le_norm_map_map_map F hF hu h1 h2
  have t1 := norm_add_le ((2 : ℝ) • (w₁g - w₁) - (2 : ℝ) • G (ug - w₂g)) ((2 : ℝ) • F (u - w₂))
  have t2 := norm_sub_le ((2 : ℝ) • (w₁g - w₁)) ((2 : ℝ) • G (ug - w₂g))
  rw [norm_smul, norm_smul, n2] at t2
  rw [norm_smul, n2] at t1
  rw [e]
  linarith

/-- A linear map with `⟪F v, v⟫ ≤ -κ ‖v‖²` is bounded below: `κ ‖v‖ ≤ ‖F v‖`. Compare
`bijective_of_coercive` (module `LeanDLRA.Stiff.ImplicitSolvability`), which states the same
lower bound for `c ‖x‖² ≤ ⟪G x, x⟫` in finite dimension with `c > 0`, together with
bijectivity; here neither the dimension nor the sign of `κ` is restricted. -/
theorem mul_norm_le_norm_map_of_coercive (F : E →ₗ[ℝ] E) {κ : ℝ}
    (hF : ∀ v, ⟪F v, v⟫ ≤ -(κ * ‖v‖ ^ 2)) (v : E) : κ * ‖v‖ ≤ ‖F v‖ := by
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · have h1 := abs_real_inner_le_norm (F v) v
    have h2 := neg_abs_le ⟪F v, v⟫
    have h3 := hF v
    have h4 : κ * ‖v‖ * ‖v‖ ≤ ‖F v‖ * ‖v‖ := by nlinarith
    exact le_of_mul_le_mul_right h4 h0

/-- **Damping of the extrapolated backward Euler step, first bound.** If `⟪F v, v⟫ ≤ -κ ‖v‖²`
with `κ ≥ 0`, then `(1 + 12 κ / 7) ‖2 w₂ - u‖² ≤ ‖y‖²`. -/
theorem sq_norm_extrapolatedEuler_mul_le_of_coercive (F : E →ₗ[ℝ] E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hF : ∀ v, ⟪F v, v⟫ ≤ -(κ * ‖v‖ ^ 2)) {y u w₁ w₂ : E} (hu : u - (2 : ℝ) • F u = y)
    (h1 : w₁ - F w₁ = y) (h2 : w₂ - F w₂ = w₁) :
    (1 + 12 * κ / 7) * ‖(2 : ℝ) • w₂ - u‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  have h := sq_norm_eq_of_extrapolatedEuler F hu h1 h2
  have a1 := hF ((2 : ℝ) • w₂ - u - F w₂)
  have a2 := hF (F w₂ + (u - w₂))
  have a3 := hF (u - w₂)
  have e : (2 : ℝ) • w₂ - u = (2 : ℝ) • w₂ - u - F w₂ + (F w₂ + (u - w₂)) - (u - w₂) := by abel
  have t1 := norm_sub_le ((2 : ℝ) • w₂ - u - F w₂ + (F w₂ + (u - w₂))) (u - w₂)
  have t2 := norm_add_le ((2 : ℝ) • w₂ - u - F w₂) (F w₂ + (u - w₂))
  rw [← e] at t1
  have hR : ‖(2 : ℝ) • w₂ - u‖ ^ 2 ≤
      (‖(2 : ℝ) • w₂ - u - F w₂‖ + ‖F w₂ + (u - w₂)‖ + ‖u - w₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have hs : 3 * (‖(2 : ℝ) • w₂ - u - F w₂‖ + ‖F w₂ + (u - w₂)‖ + ‖u - w₂‖) ^ 2 ≤
      7 * (‖(2 : ℝ) • w₂ - u - F w₂‖ ^ 2 + ‖F w₂ + (u - w₂)‖ ^ 2 + 3 * ‖u - w₂‖ ^ 2) := by
    nlinarith [sq_nonneg (‖(2 : ℝ) • w₂ - u - F w₂‖ - ‖F w₂ + (u - w₂)‖),
      sq_nonneg (‖(2 : ℝ) • w₂ - u - F w₂‖ - 3 * ‖u - w₂‖),
      sq_nonneg (‖F w₂ + (u - w₂)‖ - 3 * ‖u - w₂‖)]
  have hx : κ * (3 * ‖(2 : ℝ) • w₂ - u‖ ^ 2) ≤ κ * (7 * (‖(2 : ℝ) • w₂ - u - F w₂‖ ^ 2 +
      ‖F w₂ + (u - w₂)‖ ^ 2 + 3 * ‖u - w₂‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) hκ
  have b1 := sq_nonneg ‖u - w₂‖
  have b2 := sq_nonneg ‖F (u - w₂)‖
  linarith

/-- **Damping of the extrapolated backward Euler step, second bound.** If `⟪F v, v⟫ ≤ -κ ‖v‖²`
with `κ ≥ 0`, then `((1 + κ)³ + 4 κ⁴ (κ + 2)) ‖2 w₂ - u‖² ≤ (1 + κ)³ ‖y‖²`. For large `κ` this
is the decay `‖2 w₂ - u‖ ≲ ‖y‖ / (2 κ)` of the scalar stability function. -/
theorem sq_norm_extrapolatedEuler_mul_le_of_coercive_of_stiff (F : E →ₗ[ℝ] E) {κ : ℝ}
    (hκ : 0 ≤ κ) (hF : ∀ v, ⟪F v, v⟫ ≤ -(κ * ‖v‖ ^ 2)) {y u w₁ w₂ : E}
    (hu : u - (2 : ℝ) • F u = y) (h1 : w₁ - F w₁ = y) (h2 : w₂ - F w₂ = w₁) :
    ((1 + κ) ^ 3 + 4 * κ ^ 4 * (κ + 2)) * ‖(2 : ℝ) • w₂ - u‖ ^ 2 ≤ (1 + κ) ^ 3 * ‖y‖ ^ 2 := by
  have h := sq_norm_eq_of_extrapolatedEuler F hu h1 h2
  have a1 := hF ((2 : ℝ) • w₂ - u - F w₂)
  have a2 := hF (F w₂ + (u - w₂))
  have a3 := hF (u - w₂)
  have p1 := mul_nonneg hκ (sq_nonneg ‖(2 : ℝ) • w₂ - u - F w₂‖)
  have p2 := mul_nonneg hκ (sq_nonneg ‖F w₂ + (u - w₂)‖)
  have hfc := mul_norm_le_norm_map_of_coercive F hF (u - w₂)
  have hfc2 : (κ * ‖u - w₂‖) ^ 2 ≤ ‖F (u - w₂)‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hκ (norm_nonneg _)) hfc 2
  have hA : ‖(2 : ℝ) • w₂ - u‖ ^ 2 + (8 + 12 * κ + 4 * κ ^ 2) * ‖u - w₂‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    nlinarith
  have hc := sub_sub_two_smul_map_eq F hu h1 h2
  have hFb : F (F w₂ + (2 : ℝ) • (u - w₂)) = u - w₂ := by
    rw [map_add, map_smul, ← hc]; abel
  have hFa : F (w₂ + (2 : ℝ) • (F w₂ + (2 : ℝ) • (u - w₂))) = F w₂ + (2 : ℝ) • (u - w₂) := by
    rw [map_add, map_smul, hFb]
  have hb := mul_norm_le_norm_map_of_coercive F hF (F w₂ + (2 : ℝ) • (u - w₂))
  have ha := mul_norm_le_norm_map_of_coercive F hF
    (w₂ + (2 : ℝ) • (F w₂ + (2 : ℝ) • (u - w₂)))
  rw [hFb] at hb
  rw [hFa] at ha
  have e : (2 : ℝ) • w₂ - u = w₂ + (2 : ℝ) • (F w₂ + (2 : ℝ) • (u - w₂)) -
      (2 : ℝ) • (F w₂ + (2 : ℝ) • (u - w₂)) - (u - w₂) := by module
  have n2 : ‖(2 : ℝ)‖ = 2 := by norm_num
  have t1 := norm_sub_le (w₂ + (2 : ℝ) • (F w₂ + (2 : ℝ) • (u - w₂)) -
    (2 : ℝ) • (F w₂ + (2 : ℝ) • (u - w₂))) (u - w₂)
  have t2 := norm_sub_le (w₂ + (2 : ℝ) • (F w₂ + (2 : ℝ) • (u - w₂)))
    ((2 : ℝ) • (F w₂ + (2 : ℝ) • (u - w₂)))
  rw [norm_smul, n2] at t2
  rw [← e] at t1
  have k1 := mul_le_mul_of_nonneg_left ha hκ
  have k2 := mul_le_mul_of_nonneg_left hb hκ
  have k3 : κ ^ 2 * ‖(2 : ℝ) • w₂ - u‖ ≤ κ ^ 2 *
      (‖w₂ + (2 : ℝ) • (F w₂ + (2 : ℝ) • (u - w₂))‖ +
        2 * ‖F w₂ + (2 : ℝ) • (u - w₂)‖ + ‖u - w₂‖) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg κ)
  have hB : κ ^ 2 * ‖(2 : ℝ) • w₂ - u‖ ≤ (1 + κ) ^ 2 * ‖u - w₂‖ := by nlinarith
  have hB2 : (κ ^ 2 * ‖(2 : ℝ) • w₂ - u‖) ^ 2 ≤ ((1 + κ) ^ 2 * ‖u - w₂‖) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (sq_nonneg κ) (norm_nonneg _)) hB 2
  have m1 := mul_le_mul_of_nonneg_left hA (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + κ) 3)
  have m2 := mul_le_mul_of_nonneg_left hB2 (by linarith : (0 : ℝ) ≤ 4 * (κ + 2))
  nlinarith

/-- The extrapolated backward Euler steps from two start values under a coercive linear map: the
difference is damped by every factor `q ≥ 0` with `1 ≤ q² (1 + 12 κ / 7)`. -/
theorem norm_extrapolatedEuler_sub_le_mul_of_coercive (F : E →ₗ[ℝ] E) {κ q : ℝ} (hκ : 0 ≤ κ)
    (hF : ∀ v, ⟪F v, v⟫ ≤ -(κ * ‖v‖ ^ 2)) (hq : 0 ≤ q) (hqκ : 1 ≤ q ^ 2 * (1 + 12 * κ / 7))
    {y u w₁ w₂ x v z₁ z₂ : E} (hu : u - (2 : ℝ) • F u = y) (h1 : w₁ - F w₁ = y)
    (h2 : w₂ - F w₂ = w₁) (hv : v - (2 : ℝ) • F v = x) (g1 : z₁ - F z₁ = x)
    (g2 : z₂ - F z₂ = z₁) :
    ‖(2 : ℝ) • w₂ - u - ((2 : ℝ) • z₂ - v)‖ ≤ q * ‖y - x‖ := by
  have e : (2 : ℝ) • w₂ - u - ((2 : ℝ) • z₂ - v) = (2 : ℝ) • (w₂ - z₂) - (u - v) := by module
  rw [e]
  have hd : (1 + 12 * κ / 7) * ‖(2 : ℝ) • (w₂ - z₂) - (u - v)‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
    refine sq_norm_extrapolatedEuler_mul_le_of_coercive F hκ hF (w₁ := w₁ - z₁) ?_ ?_ ?_
    · rw [map_sub, ← hu, ← hv]; module
    · rw [map_sub, ← h1, ← g1]; abel
    · rw [map_sub, ← h2, ← g2]; abel
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hq (norm_nonneg _)) two_ne_zero).1 ?_
  have m1 := mul_le_mul_of_nonneg_left hqκ (sq_nonneg ‖(2 : ℝ) • (w₂ - z₂) - (u - v)‖)
  have m2 := mul_le_mul_of_nonneg_left hd (sq_nonneg q)
  nlinarith

/-- **Run bound of the extrapolated backward Euler step with damping.** Let `⟪F v, v⟫ ≤ -κ ‖v‖²`
and `q ≥ 0` with `1 ≤ q² (1 + 12 κ / 7)`. For any two sequences `Y`, `X` with their backward
Euler values the difference after `N` steps is at most `q ^ N` times the start difference plus
the sum of the defects of both sequences in the extrapolated step, the defects of step `j`
weighted by `q ^ (N - 1 - j)`. -/
theorem norm_sub_le_pow_mul_add_sum_of_coercive (F : E →ₗ[ℝ] E) {κ q : ℝ} (hκ : 0 ≤ κ)
    (hF : ∀ v, ⟪F v, v⟫ ≤ -(κ * ‖v‖ ^ 2)) (hq : 0 ≤ q) (hqκ : 1 ≤ q ^ 2 * (1 + 12 * κ / 7))
    {N : ℕ} {Y U W₁ W₂ X XU XW₁ XW₂ : ℕ → E}
    (hY : ∀ j < N, U j - (2 : ℝ) • F (U j) = Y j ∧ W₁ j - F (W₁ j) = Y j ∧
      W₂ j - F (W₂ j) = W₁ j)
    (hX : ∀ j < N, XU j - (2 : ℝ) • F (XU j) = X j ∧ XW₁ j - F (XW₁ j) = X j ∧
      XW₂ j - F (XW₂ j) = XW₁ j) :
    ‖Y N - X N‖ ≤ q ^ N * ‖Y 0 - X 0‖ + ∑ j ∈ range N, q ^ (N - 1 - j) *
      (‖X (j + 1) - ((2 : ℝ) • XW₂ j - XU j)‖ + ‖Y (j + 1) - ((2 : ℝ) • W₂ j - U j)‖) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ih' := ih (fun j hj => hY j (Nat.lt_succ_of_lt hj))
      (fun j hj => hX j (Nat.lt_succ_of_lt hj))
    obtain ⟨yu, y1, y2⟩ := hY N (Nat.lt_succ_self N)
    obtain ⟨xu, x1, x2⟩ := hX N (Nat.lt_succ_self N)
    have hstep := norm_extrapolatedEuler_sub_le_mul_of_coercive F hκ hF hq hqκ yu y1 y2 xu x1 x2
    have e : Y (N + 1) - X (N + 1) = Y (N + 1) - ((2 : ℝ) • W₂ N - U N) +
        ((2 : ℝ) • W₂ N - U N - ((2 : ℝ) • XW₂ N - XU N)) -
        (X (N + 1) - ((2 : ℝ) • XW₂ N - XU N)) := by abel
    have t1 := norm_sub_le (Y (N + 1) - ((2 : ℝ) • W₂ N - U N) +
      ((2 : ℝ) • W₂ N - U N - ((2 : ℝ) • XW₂ N - XU N))) (X (N + 1) - ((2 : ℝ) • XW₂ N - XU N))
    have t2 := norm_add_le (Y (N + 1) - ((2 : ℝ) • W₂ N - U N))
      ((2 : ℝ) • W₂ N - U N - ((2 : ℝ) • XW₂ N - XU N))
    rw [← e] at t1
    have hsum : ∑ j ∈ range N, q ^ (N + 1 - 1 - j) *
        (‖X (j + 1) - ((2 : ℝ) • XW₂ j - XU j)‖ + ‖Y (j + 1) - ((2 : ℝ) • W₂ j - U j)‖) =
        q * ∑ j ∈ range N, q ^ (N - 1 - j) *
          (‖X (j + 1) - ((2 : ℝ) • XW₂ j - XU j)‖ + ‖Y (j + 1) - ((2 : ℝ) • W₂ j - U j)‖) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' : N + 1 - 1 - j = N - 1 - j + 1 := by
        have := mem_range.1 hj
        omega
      rw [hj', pow_succ]
      ring
    have h0 : N + 1 - 1 - N = 0 := by omega
    have hm := mul_le_mul_of_nonneg_left ih' hq
    rw [sum_range_succ, hsum, h0, pow_zero, one_mul, pow_succ]
    linarith [mul_add q (q ^ N * ‖Y 0 - X 0‖) (∑ j ∈ range N, q ^ (N - 1 - j) *
      (‖X (j + 1) - ((2 : ℝ) • XW₂ j - XU j)‖ + ‖Y (j + 1) - ((2 : ℝ) • W₂ j - U j)‖)),
      mul_comm q (q ^ N * ‖Y 0 - X 0‖)]

end ExtrapolatedEulerDamping

/-! ### The hypotheses can be met -/

namespace ExtrapolatedEulerDampingExample

open ExtrapolatedEulerDamping

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The map `v ↦ -κ v` satisfies the coercivity hypothesis with the constant `κ`. -/
theorem inner_neg_smul_le (κ : ℝ) (v : E) :
    ⟪((-κ) • (LinearMap.id : E →ₗ[ℝ] E)) v, v⟫ ≤ -(κ * ‖v‖ ^ 2) := by
  rw [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  linarith

/-- For the map `v ↦ -κ v` with `κ ≥ 0` the three backward Euler values exist for every start
value, so all hypotheses of the damping bounds hold (with `κ > 0` allowed), and the first bound
gives `(1 + 12 κ / 7) ‖2 w₂ - u‖² ≤ ‖y‖²`. -/
example (κ : ℝ) (hκ : 0 ≤ κ) (y : E) :
    ∃ u w₁ w₂ : E, u - (2 : ℝ) • ((-κ) • (LinearMap.id : E →ₗ[ℝ] E)) u = y ∧
      w₁ - ((-κ) • (LinearMap.id : E →ₗ[ℝ] E)) w₁ = y ∧
      w₂ - ((-κ) • (LinearMap.id : E →ₗ[ℝ] E)) w₂ = w₁ ∧
      (1 + 12 * κ / 7) * ‖(2 : ℝ) • w₂ - u‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  have h1 : (1 + κ) ≠ 0 := by linarith
  have h2 : (1 + 2 * κ) ≠ 0 := by linarith
  have e1 : ∀ z : E, (1 + κ)⁻¹ • z - ((-κ) • (LinearMap.id : E →ₗ[ℝ] E)) ((1 + κ)⁻¹ • z) = z :=
    fun z => by
      rw [LinearMap.smul_apply, LinearMap.id_apply]
      have : (1 + κ)⁻¹ • z - (-κ) • (1 + κ)⁻¹ • z = ((1 + κ) * (1 + κ)⁻¹) • z := by module
      rw [this, mul_inv_cancel₀ h1, one_smul]
  have e2 : (1 + 2 * κ)⁻¹ • y -
      (2 : ℝ) • ((-κ) • (LinearMap.id : E →ₗ[ℝ] E)) ((1 + 2 * κ)⁻¹ • y) = y := by
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    have : (1 + 2 * κ)⁻¹ • y - (2 : ℝ) • (-κ) • (1 + 2 * κ)⁻¹ • y =
        ((1 + 2 * κ) * (1 + 2 * κ)⁻¹) • y := by module
    rw [this, mul_inv_cancel₀ h2, one_smul]
  exact ⟨(1 + 2 * κ)⁻¹ • y, (1 + κ)⁻¹ • y, (1 + κ)⁻¹ • (1 + κ)⁻¹ • y, e2, e1 y, e1 _,
    sq_norm_extrapolatedEuler_mul_le_of_coercive _ hκ (inner_neg_smul_le κ) e2 (e1 y) (e1 _)⟩

/-- The run bound with a factor below one: for `κ = 7 / 4` the factor `q = 1 / 2` is admissible,
so the start error is multiplied by `2 ^ (-N)`. -/
example {N : ℕ} {Y U W₁ W₂ X XU XW₁ XW₂ : ℕ → E}
    (hY : ∀ j < N, U j - (2 : ℝ) • ((-(7 / 4 : ℝ)) • (LinearMap.id : E →ₗ[ℝ] E)) (U j) = Y j ∧
      W₁ j - ((-(7 / 4 : ℝ)) • (LinearMap.id : E →ₗ[ℝ] E)) (W₁ j) = Y j ∧
      W₂ j - ((-(7 / 4 : ℝ)) • (LinearMap.id : E →ₗ[ℝ] E)) (W₂ j) = W₁ j)
    (hX : ∀ j < N, XU j - (2 : ℝ) • ((-(7 / 4 : ℝ)) • (LinearMap.id : E →ₗ[ℝ] E)) (XU j) = X j ∧
      XW₁ j - ((-(7 / 4 : ℝ)) • (LinearMap.id : E →ₗ[ℝ] E)) (XW₁ j) = X j ∧
      XW₂ j - ((-(7 / 4 : ℝ)) • (LinearMap.id : E →ₗ[ℝ] E)) (XW₂ j) = XW₁ j) :
    ‖Y N - X N‖ ≤ (1 / 2 : ℝ) ^ N * ‖Y 0 - X 0‖ + ∑ j ∈ range N, (1 / 2 : ℝ) ^ (N - 1 - j) *
      (‖X (j + 1) - ((2 : ℝ) • XW₂ j - XU j)‖ + ‖Y (j + 1) - ((2 : ℝ) • W₂ j - U j)‖) :=
  norm_sub_le_pow_mul_add_sum_of_coercive _ (by norm_num) (inner_neg_smul_le (7 / 4))
    (by norm_num) (by norm_num) hY hX

end ExtrapolatedEulerDampingExample

end LeanDLRA
