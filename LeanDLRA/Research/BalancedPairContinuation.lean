import LeanDLRA.Research.CircleArcChords

/-!
# The common continuation of two data near the matrices of rank one, in the coordinates `z, w`

A real `2 × 2` matrix `[[p + q, r + s], [r - s, p - q]]` is the pair `z = p + i s`, `w = q + i r`
of complex numbers; its determinant is `|z|² - |w|²`, its singular values are `|z| + |w|` and
`||z| - |w||`, and its Frobenius norm is `√2 (|z|² + |w|²)^{1/2}`. The matrices of rank at most
one are the pairs with `|z| = |w|`.

Two data `(z ± d/2, w ± e/2)` with centre `(z, w)` and difference `(d, e)` are described by the
two complex numbers `X = z conj d`, `Y = w conj e`:

  `|z ± d/2|² - |w ± e/2|² = (|z|² - |w|² + (|d|² - |e|²)/4) ± (Re X - Re Y)`.

With the normalisation `|z|² = (1 - |d|²)/4`, `|w|² = (1 - |e|²)/4` both data have rank one iff
`Re X = Re Y` (a *balanced* pair). Turning `z` about the origin turns `X`, turning `w` turns `Y`,
and a common increment of both data moves the centre and leaves the difference alone.

This file constructs, after the difference has been changed by `2 ζ` (one datum moved by `ζ`,
the other by `-ζ`, `|ζ| = η`), a common polygonal path of the centre that makes the pair
balanced again, with three properties: along the path `||z|² - |w|²| ≤ 6.2 η` for both data;
the path has length at most `0.37 η` plus `42 η` divided by the norm of the changed difference;
and a side condition on the directions is restored that keeps the next step cheap:

  `(2 |X| - |Y|) |Re X| ≤ |X| |Im X|`,   `(2 |Y| - |X|) |Re Y| ≤ |Y| |Im Y|`.

The side condition says that the component with the smaller of `|X|`, `|Y|` is not close to
radial (`X` real) unless it is smaller than half the other one; then the larger component can
restore the balance by a rotation of angle `O(η / |Y|)`. For `|X| ≤ |Y|` the second inequality
follows from the first and the balance (`slope_of_slope_of_le`:
`B⁴ (A² + (2A - B)²) - A⁴ ((2B - A)² + B²) = (B - A)⁵ (B + A)`). After a change of `X`, `Y` by
`δ`, `δ'` the first inequality fails by at most `|X| τ` with
`τ ≤ 1.415 δ + E + δ E / |X|`, `E = ((2 δ + δ')² + δ²)^{1/2}` (`exists_steering_amount`, by the
Cauchy–Schwarz inequality), and a rotation of `X` with chord at most `τ` restores it
(`exists_steered_re`). There is no case in which the centre is reset, and no count of such
cases: the bound holds round by round.

## Main results

* `slope_of_slope_of_le`, `exists_steered_re`, `exists_steering_amount`: the side condition.
* `exists_rotations_balanced`: two rotations of `X` and `Y` that restore the balance and the
  side condition, with `|Re X - Re Y|` bounded along the arcs and the angles bounded.
* `exists_common_path`: the common path for a pair of data.

The lemmas with fixed numerical constants that only serve the proof of `exists_common_path` are
private.
-/

open Real Set
open scoped ComplexConjugate

namespace LeanDLRA.BalancedPairContinuation

/-- For `A ≤ B` and a common real part `P` of two points of the circles of radii `A`, `B` with
imaginary parts `± u`, `± v`: the side condition for the smaller circle implies the one for
the larger circle. -/
theorem slope_of_slope_of_le {A B P u v : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hv : 0 ≤ v) (hPu : P ^ 2 + u ^ 2 = A ^ 2) (hPv : P ^ 2 + v ^ 2 = B ^ 2)
    (h : (2 * A - B) * |P| ≤ A * u) : (2 * B - A) * |P| ≤ B * v := by
  have hB : 0 ≤ B := hA.trans hAB
  have hP2 : |P| ^ 2 = P ^ 2 := sq_abs P
  have key : P ^ 2 * ((2 * B - A) ^ 2 + B ^ 2) ≤ B ^ 4 := by
    rcases le_or_gt (2 * A) B with h2 | h2
    · have hk : 0 ≤ B - 2 * A := by linarith
      have e : B ^ 4 - A ^ 2 * ((2 * B - A) ^ 2 + B ^ 2) = 3 * A ^ 4 + 16 * A ^ 3 * (B - 2 * A)
          + 19 * A ^ 2 * (B - 2 * A) ^ 2 + 8 * A * (B - 2 * A) ^ 3 + (B - 2 * A) ^ 4 := by ring
      have e2 : 0 ≤ B ^ 4 - A ^ 2 * ((2 * B - A) ^ 2 + B ^ 2) := by
        rw [e]
        have t1 := mul_nonneg (pow_nonneg hA 3) hk
        have t2 := mul_nonneg (pow_nonneg hA 2) (pow_nonneg hk 2)
        have t3 := mul_nonneg hA (pow_nonneg hk 3)
        have t4 := pow_nonneg hA 4
        have t5 := pow_nonneg hk 4
        linarith
      have hPA : P ^ 2 ≤ A ^ 2 := by nlinarith [sq_nonneg u]
      nlinarith [mul_le_mul_of_nonneg_right hPA (by positivity : 0 ≤ (2 * B - A) ^ 2 + B ^ 2)]
    · have hc : 0 ≤ 2 * A - B := by linarith
      have hApos : 0 < A := by linarith
      have h1 : (2 * A - B) ^ 2 * P ^ 2 ≤ (A * u) ^ 2 := by
        have := pow_le_pow_left₀ (mul_nonneg hc (abs_nonneg P)) h 2
        rwa [mul_pow, hP2] at this
      have h3 : P ^ 2 * ((2 * A - B) ^ 2 + A ^ 2) ≤ A ^ 4 := by
        have : (A * u) ^ 2 = A ^ 2 * (A ^ 2 - P ^ 2) := by
          rw [mul_pow]
          congr 1
          linarith
        nlinarith
      have e : B ^ 4 * ((2 * A - B) ^ 2 + A ^ 2) - A ^ 4 * ((2 * B - A) ^ 2 + B ^ 2) =
          (B - A) ^ 5 * (B + A) := by ring
      have h4 : A ^ 4 * ((2 * B - A) ^ 2 + B ^ 2) ≤ B ^ 4 * ((2 * A - B) ^ 2 + A ^ 2) := by
        have : 0 ≤ (B - A) ^ 5 * (B + A) :=
          mul_nonneg (pow_nonneg (sub_nonneg.2 hAB) 5) (by linarith)
        linarith
      have hK : 0 < (2 * A - B) ^ 2 + A ^ 2 := by positivity
      have h5 : P ^ 2 * ((2 * B - A) ^ 2 + B ^ 2) * ((2 * A - B) ^ 2 + A ^ 2) ≤
          B ^ 4 * ((2 * A - B) ^ 2 + A ^ 2) := by
        have := mul_le_mul_of_nonneg_right h3
          (by positivity : 0 ≤ (2 * B - A) ^ 2 + B ^ 2)
        nlinarith
      exact le_of_mul_le_mul_right h5 hK
  have h6 : ((2 * B - A) * |P|) ^ 2 ≤ (B * v) ^ 2 := by
    have : (B * v) ^ 2 = B ^ 2 * (B ^ 2 - P ^ 2) := by
      rw [mul_pow]
      congr 1
      linarith
    rw [this, mul_pow, hP2]
    nlinarith
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h6 (mul_nonneg hB hv))

/-- Steering. A point `x₁ ± i u` of the circle of radius `A` that satisfies
`c |x₁| ≤ A (u + τ)` can be moved on the circle by at most `τ`, on its side of the real axis
and without changing the sign of the real part, to a point `P ± i q` with `c |P| ≤ A q`. -/
theorem exists_steered_re {x₁ u A c τ : ℝ} (hu : 0 ≤ u) (hA : 0 ≤ A) (hτ : 0 ≤ τ)
    (hx : x₁ ^ 2 + u ^ 2 = A ^ 2) (hc : c * |x₁| ≤ A * (u + τ)) :
    ∃ P q : ℝ, 0 ≤ q ∧ P ^ 2 + q ^ 2 = A ^ 2 ∧ |P| ≤ |x₁| ∧ 0 ≤ P * x₁ ∧ c * |P| ≤ A * q ∧
      (P - x₁) ^ 2 + (q - u) ^ 2 ≤ τ ^ 2 := by
  rcases hA.eq_or_lt with hA0 | hA0
  · subst hA0
    have hx0 : x₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg u]
    have hu0 : u = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg u]
    refine ⟨0, 0, le_rfl, by ring, by simp, by simp, by simp, ?_⟩
    rw [hx0, hu0]
    nlinarith [sq_nonneg τ]
  have hR : 0 < A ^ 2 + 2 * u * τ + τ ^ 2 := by positivity
  set r := √(A ^ 2 + 2 * u * τ + τ ^ 2) with hr
  have hr2 : r ^ 2 = A ^ 2 + 2 * u * τ + τ ^ 2 := sq_sqrt hR.le
  have hr0 : 0 < r := sqrt_pos.2 hR
  have hAr : A ≤ r := by
    rw [hr]
    apply le_sqrt_of_sq_le
    nlinarith [mul_nonneg hu hτ, sq_nonneg τ]
  set k := A / r with hk
  have hk0 : 0 < k := div_pos hA0 hr0
  have hk1 : k ≤ 1 := (div_le_one hr0).2 hAr
  have hkr : k * r = A := by
    rw [hk]
    field_simp
  have hkA : (1 - k ^ 2) * A ^ 2 = k ^ 2 * (2 * u * τ + τ ^ 2) := by
    have : k ^ 2 * r ^ 2 = A ^ 2 := by rw [← mul_pow, hkr]
    rw [hr2] at this
    linarith
  have hsum : (k * x₁) ^ 2 + (k * (u + τ)) ^ 2 = A ^ 2 := by
    have : k ^ 2 * r ^ 2 = A ^ 2 := by rw [← mul_pow, hkr]
    rw [hr2] at this
    linear_combination k ^ 2 * hx + this
  refine ⟨k * x₁, k * (u + τ), by positivity, hsum, ?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hk0]
    exact mul_le_of_le_one_left (abs_nonneg _) hk1
  · nlinarith [mul_nonneg hk0.le (sq_nonneg x₁)]
  · rw [abs_mul, abs_of_pos hk0]
    have := mul_le_mul_of_nonneg_left hc hk0.le
    nlinarith
  · have key : (1 + k) * ((k * x₁ - x₁) ^ 2 + (k * (u + τ) - u) ^ 2 - τ ^ 2) =
        -(1 - k) * (2 * k * u * τ + (1 + 2 * k) * τ ^ 2) := by
      linear_combination (1 - k) * hkA + (1 + k) * (1 - k) ^ 2 * hx
    have hneg : -(1 - k) * (2 * k * u * τ + (1 + 2 * k) * τ ^ 2) ≤ 0 := by
      have h1 : 0 ≤ 1 - k := by linarith
      have h2 : 0 ≤ 2 * k * u * τ + (1 + 2 * k) * τ ^ 2 := by positivity
      nlinarith [mul_nonneg h1 h2]
    by_contra hcon
    rw [not_le] at hcon
    have : 0 < (1 + k) * ((k * x₁ - x₁) ^ 2 + (k * (u + τ) - u) ^ 2 - τ ^ 2) :=
      mul_pos (by linarith) (by linarith)
    linarith

/-- The Cauchy–Schwarz inequality in the plane, with bounds for the two norms. -/
private theorem add_mul_le_of_sq_le {α β u w M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (h1 : α ^ 2 + β ^ 2 ≤ M ^ 2) (h2 : u ^ 2 + w ^ 2 ≤ N ^ 2) : α * u + β * w ≤ M * N := by
  apply le_of_sq_le_sq _ (mul_nonneg hM hN)
  have h3 : (α * u + β * w) ^ 2 ≤ (α ^ 2 + β ^ 2) * (u ^ 2 + w ^ 2) := by
    nlinarith [sq_nonneg (α * w - β * u)]
  have h4 : (α ^ 2 + β ^ 2) * (u ^ 2 + w ^ 2) ≤ M ^ 2 * N ^ 2 :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [mul_pow]
  linarith

/-- The amount of steering after a perturbation. If `X` satisfies the side condition with
respect to `Y`, and `X'`, `Y'` differ from `X`, `Y` by at most `δ`, `δ'`, and `|X'| ≤ |Y'|`,
then `X'` satisfies the side condition up to a shift `τ` of its imaginary part with `τ ≤ |X'|`
and `τ |X'| ≤ |X'| (1.415 δ + E) + δ E` for every `E ≥ ((2 δ + δ')² + δ²)^{1/2}`; and `τ > 0`
only if `|Y'| < 2 |X'|`. -/
theorem exists_steering_amount {X X' Y Y' : ℂ} {δ δ' E : ℝ} (hXX : ‖X' - X‖ ≤ δ)
    (hYY : ‖Y' - Y‖ ≤ δ') (hAB : ‖X'‖ ≤ ‖Y'‖) (hE0 : 0 ≤ E)
    (hE : (2 * δ + δ') ^ 2 + δ ^ 2 ≤ E ^ 2)
    (h : (2 * ‖X‖ - ‖Y‖) * |X.re| ≤ ‖X‖ * |X.im|) :
    ∃ τ : ℝ, 0 ≤ τ ∧ (2 * ‖X'‖ - ‖Y'‖) * |X'.re| ≤ ‖X'‖ * (|X'.im| + τ) ∧ τ ≤ ‖X'‖ ∧
      τ * ‖X'‖ ≤ ‖X'‖ * (1415 / 1000 * δ + E) + δ * E ∧ (0 < τ → ‖Y'‖ < 2 * ‖X'‖) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hXX
  by_cases hdef : (2 * ‖X'‖ - ‖Y'‖) * |X'.re| ≤ ‖X'‖ * |X'.im|
  · refine ⟨0, le_rfl, by simpa using hdef, norm_nonneg _, ?_, fun h0 => absurd h0 (lt_irrefl _)⟩
    rw [zero_mul]
    positivity
  rw [not_le] at hdef
  have ha' : 0 < ‖X'‖ := by
    rcases (norm_nonneg X').eq_or_lt with h0 | h0
    · have hX0 : X' = 0 := norm_eq_zero.1 h0.symm
      rw [hX0] at hdef
      simp at hdef
    · exact h0
  have hc' : 0 < 2 * ‖X'‖ - ‖Y'‖ := by
    by_contra hcon
    rw [not_lt] at hcon
    have : (2 * ‖X'‖ - ‖Y'‖) * |X'.re| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon (abs_nonneg _)
    have : 0 ≤ ‖X'‖ * |X'.im| := by positivity
    linarith
  -- the Lipschitz facts
  have h3 : ‖X‖ ≤ ‖X'‖ + δ := by
    have := norm_sub_norm_le X X'
    rw [norm_sub_rev] at this
    linarith
  have h4 : ‖X'‖ ≤ ‖X‖ + δ := by
    have := norm_sub_norm_le X' X
    linarith
  have h5 : ‖Y‖ ≤ ‖Y'‖ + δ' := by
    have := norm_sub_norm_le Y Y'
    rw [norm_sub_rev] at this
    linarith
  have h8 : |X'.re| ≤ ‖X'‖ := Complex.abs_re_le_norm X'
  have hsq : (|X'.re| - |X.re|) ^ 2 + (|X.im| - |X'.im|) ^ 2 ≤ δ ^ 2 := by
    have a1 : (|X'.re| - |X.re|) ^ 2 ≤ (X'.re - X.re) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub X'.re X.re) 2
      rwa [sq_abs, sq_abs] at this
    have a2 : (|X.im| - |X'.im|) ^ 2 ≤ (X'.im - X.im) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub X.im X'.im) 2
      rw [sq_abs, sq_abs] at this
      have e : (X'.im - X.im) ^ 2 = (X.im - X'.im) ^ 2 := by ring
      rw [e]
      exact this
    have a3 : (X'.re - X.re) ^ 2 + (X'.im - X.im) ^ 2 = ‖X' - X‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    have a4 := pow_le_pow_left₀ (norm_nonneg _) hXX 2
    linarith
  have hXsq : |X.re| ^ 2 + |X.im| ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
    apply le_of_eq
    ring
  -- the deficiency
  have hbound : (2 * ‖X'‖ - ‖Y'‖) * |X'.re| - ‖X'‖ * |X'.im| ≤
      ‖X'‖ * (1415 / 1000 * δ + E) + δ * E := by
    have t1 : (2 * ‖X'‖ - ‖Y'‖) * (|X'.re| - |X.re|) + ‖X'‖ * (|X.im| - |X'.im|) ≤
        1415 / 1000 * ‖X'‖ * δ := by
      refine add_mul_le_of_sq_le (by positivity) hδ ?_ hsq
      have b1 := pow_le_pow_left₀ hc'.le (by linarith : 2 * ‖X'‖ - ‖Y'‖ ≤ ‖X'‖) 2
      nlinarith [sq_nonneg ‖X'‖]
    have t2 : (2 * δ + δ') * |X.re| + δ * |X.im| ≤ E * ‖X‖ :=
      add_mul_le_of_sq_le hE0 (norm_nonneg X) hE hXsq
    have s3 : ((2 * ‖X'‖ - ‖Y'‖) - (2 * ‖X‖ - ‖Y‖)) * |X.re| ≤ (2 * δ + δ') * |X.re| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have s4 : (‖X‖ - ‖X'‖) * |X.im| ≤ δ * |X.im| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have s5 : E * ‖X‖ ≤ E * (‖X'‖ + δ) := mul_le_mul_of_nonneg_left h3 hE0
    nlinarith
  refine ⟨((2 * ‖X'‖ - ‖Y'‖) * |X'.re| - ‖X'‖ * |X'.im|) / ‖X'‖, ?_, ?_, ?_, ?_, fun _ => ?_⟩
  · exact div_nonneg (by linarith) ha'.le
  · have : ‖X'‖ * (((2 * ‖X'‖ - ‖Y'‖) * |X'.re| - ‖X'‖ * |X'.im|) / ‖X'‖) =
        (2 * ‖X'‖ - ‖Y'‖) * |X'.re| - ‖X'‖ * |X'.im| := by
      field_simp
    rw [mul_add, this]
    linarith
  · rw [div_le_iff₀ ha']
    have : (2 * ‖X'‖ - ‖Y'‖) * |X'.re| ≤ ‖X'‖ * ‖X'‖ :=
      mul_le_mul (by linarith) h8 (abs_nonneg _) ha'.le
    have : 0 ≤ ‖X'‖ * |X'.im| := by positivity
    linarith
  · have : ((2 * ‖X'‖ - ‖Y'‖) * |X'.re| - ‖X'‖ * |X'.im|) / ‖X'‖ * ‖X'‖ =
        (2 * ‖X'‖ - ‖Y'‖) * |X'.re| - ‖X'‖ * |X'.im| := by
      field_simp
    rw [this]
    exact hbound
  · linarith

/-- Two points `P ± i v`, `y ± i u` of the circle of radius `B` on the same side of the real
axis, the first with `|P| ≤ v` (at least `45°` from the real axis): the squared chord is at most
`2.6137² (P - y)²`. -/
private theorem sq_chord_le {P y u v B : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hB : 0 ≤ B)
    (hPv : P ^ 2 + v ^ 2 = B ^ 2) (hyu : y ^ 2 + u ^ 2 = B ^ 2) (hP : |P| ≤ v ∨ B = 0) :
    (P - y) ^ 2 + (v - u) ^ 2 ≤ (26137 / 10000 * |P - y|) ^ 2 := by
  rw [mul_pow, sq_abs]
  rcases hP with hP | hB0
  swap
  · rw [hB0] at hPv hyu
    have h1 : v = 0 := by
      have : v ^ 2 = 0 := by nlinarith [sq_nonneg P, sq_nonneg v]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have h2 : u = 0 := by
      have : u ^ 2 = 0 := by nlinarith [sq_nonneg y, sq_nonneg u]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    rw [h1, h2]
    nlinarith [sq_nonneg (P - y)]
  rcases hB.eq_or_lt with hB0 | hB0
  · rw [← hB0] at hPv hyu
    have h1 : v = 0 := by
      have : v ^ 2 = 0 := by nlinarith [sq_nonneg P, sq_nonneg v]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have h2 : u = 0 := by
      have : u ^ 2 = 0 := by nlinarith [sq_nonneg y, sq_nonneg u]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    rw [h1, h2]
    nlinarith [sq_nonneg (P - y)]
  have hP2 : |P| ^ 2 = P ^ 2 := sq_abs P
  have hPv2 : P ^ 2 ≤ v ^ 2 := by
    rw [← hP2]
    exact pow_le_pow_left₀ (abs_nonneg P) hP 2
  have h2 : 707 / 1000 * B ≤ v := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_self_lt_mul_self hv hcon, mul_pos hB0 hB0]
  have h3 : |P| ≤ 7072 / 10000 * B := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ 7072 / 10000 * B) hcon,
      mul_pos hB0 hB0]
  have h4 : |y| ≤ B := abs_le_of_sq_le_sq (by linarith [sq_nonneg u]) hB
  have h5 : (v - u) * (v + u) = (y - P) * (y + P) := by linear_combination hPv - hyu
  have h6 : |v - u| * (v + u) = |P - y| * |y + P| := by
    have e1 : |v - u| * (v + u) = |(v - u) * (v + u)| := by
      rw [abs_mul, abs_of_nonneg (add_nonneg hv hu)]
    rw [e1, h5, abs_mul, abs_sub_comm y P]
  have h7 : |y + P| ≤ 17072 / 10000 * B := (abs_add_le _ _).trans (by linarith)
  have h8 : |v - u| * (707 / 1000 * B) ≤ |P - y| * (17072 / 10000 * B) := by
    have a1 : |v - u| * (707 / 1000 * B) ≤ |v - u| * (v + u) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have a2 : |P - y| * |y + P| ≤ |P - y| * (17072 / 10000 * B) :=
      mul_le_mul_of_nonneg_left h7 (abs_nonneg _)
    linarith
  have h9 : |v - u| ≤ 24148 / 10000 * |P - y| := by
    have : |v - u| * B ≤ 24148 / 10000 * |P - y| * B := by
      nlinarith [mul_nonneg (abs_nonneg (P - y)) hB0.le]
    exact le_of_mul_le_mul_right this hB0
  have h10 := pow_le_pow_left₀ (abs_nonneg _) h9 2
  rw [sq_abs, mul_pow, sq_abs] at h10
  nlinarith [sq_nonneg (P - y)]

/-- In the situation of `sq_chord_le` the squared chord is at most `(2 + √2) B²` (the two
points are at most three eighths of a turn apart). -/
private theorem sq_chord_le_two_add_sqrt_two {P y u v B : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hB : 0 ≤ B)
    (hPv : P ^ 2 + v ^ 2 = B ^ 2) (hyu : y ^ 2 + u ^ 2 = B ^ 2) (hP : |P| ≤ v) :
    (P - y) ^ 2 + (v - u) ^ 2 ≤ (2 + √2) * B ^ 2 := by
  have e : (P - y) ^ 2 + (v - u) ^ 2 = 2 * B ^ 2 - 2 * (P * y + v * u) := by
    linear_combination hPv + hyu
  have hP2 : |P| ^ 2 = P ^ 2 := sq_abs P
  have hy : |y| ≤ B := abs_le_of_sq_le_sq (by linarith [sq_nonneg u]) hB
  have h1 : -(P * y) ≤ |P| * B := by
    have a1 : -(P * y) ≤ |P * y| := neg_le_abs _
    rw [abs_mul] at a1
    exact a1.trans (mul_le_mul_of_nonneg_left hy (abs_nonneg P))
  have h2 : √2 * |P| ≤ B := by
    apply le_of_sq_le_sq _ hB
    rw [mul_pow, sq_sqrt (by norm_num), hP2]
    have := pow_le_pow_left₀ (abs_nonneg P) hP 2
    rw [hP2] at this
    linarith
  have h3 : 2 * (|P| * B) ≤ √2 * B ^ 2 := by
    have a1 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (sqrt_nonneg 2) hB)
    have a2 : √2 * |P| * (√2 * B) = (√2) ^ 2 * (|P| * B) := by ring
    rw [a2, sq_sqrt (by norm_num)] at a1
    have a3 : B * (√2 * B) = √2 * B ^ 2 := by ring
    linarith
  rw [e]
  linarith [mul_nonneg hv hu]

/-- Two numbers between `x` and `P` and between `y` and `P` differ by at most
`|x - y| + |x - P|`. -/
private theorem abs_sub_le_of_mem_uIcc {a b x y P : ℝ} (ha : a ∈ uIcc x P) (hb : b ∈ uIcc y P) :
    |a - b| ≤ |x - y| + |x - P| := by
  rw [mem_uIcc] at ha hb
  have h1 := le_abs_self (x - y)
  have h2 := neg_abs_le (x - y)
  have h3 := le_abs_self (x - P)
  have h4 := neg_abs_le (x - P)
  rw [abs_le]
  rcases ha with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hb with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    constructor <;> linarith

/-- Restoring balance and side condition by two rotations. Let `|X| ≤ |Y|` and let `X` satisfy
the side condition up to a shift `τ`. Then there are angles `θ`, `φ` of absolute value at most
`π` such that `X e^{iθ}` and `Y e^{iφ}` have the same real part and satisfy both side
conditions; along the arcs the two real parts differ by at most `|Re X - Re Y| + τ`; and
`|θ| |X| ≤ 1.1108 τ`, `|φ| |Y| ≤ 3.34 (|Re X - Re Y| + τ)`, with `θ = 0` if `τ = 0`. -/
theorem exists_rotations_balanced {X Y : ℂ} {τ : ℝ} (hAB : ‖X‖ ≤ ‖Y‖) (hτ0 : 0 ≤ τ)
    (hτ : (2 * ‖X‖ - ‖Y‖) * |X.re| ≤ ‖X‖ * (|X.im| + τ)) :
    ∃ θ φ : ℝ, |θ| ≤ π ∧ |φ| ≤ π ∧
      (X * Complex.exp (θ * Complex.I)).re = (Y * Complex.exp (φ * Complex.I)).re ∧
      (2 * ‖X‖ - ‖Y‖) * |(X * Complex.exp (θ * Complex.I)).re| ≤
        ‖X‖ * |(X * Complex.exp (θ * Complex.I)).im| ∧
      (2 * ‖Y‖ - ‖X‖) * |(Y * Complex.exp (φ * Complex.I)).re| ≤
        ‖Y‖ * |(Y * Complex.exp (φ * Complex.I)).im| ∧
      (∀ t ∈ Icc (0 : ℝ) 1, |(X * Complex.exp ((t * θ : ℝ) * Complex.I)).re -
        (Y * Complex.exp ((t * φ : ℝ) * Complex.I)).re| ≤ |X.re - Y.re| + τ) ∧
      |θ| * ‖X‖ ≤ 11108 / 10000 * τ ∧ |φ| * ‖Y‖ ≤ 334 / 100 * (|X.re - Y.re| + τ) ∧
      (τ = 0 → θ = 0) := by
  have hXn : X.re ^ 2 + |X.im| ^ 2 = ‖X‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]
    ring
  have hYn : Y.re ^ 2 + |Y.im| ^ 2 = ‖Y‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]
    ring
  obtain ⟨P, q, hq0, hPq, -, hPx0, hslope, hdist⟩ :=
    exists_steered_re (abs_nonneg X.im) (norm_nonneg X) hτ0 hXn hτ
  have hPA : |P| ≤ ‖X‖ := abs_le_of_sq_le_sq (by linarith [sq_nonneg q]) (norm_nonneg X)
  have hPB : |P| ≤ ‖Y‖ := hPA.trans hAB
  obtain ⟨θ, hθ, hθre, hθim, hθbt, hθ0⟩ := CircleArcChords.exists_rotation_re X hPA
  obtain ⟨φ, hφ, hφre, hφim, hφbt, -⟩ := CircleArcChords.exists_rotation_re Y hPB
  have hsq : √(‖X‖ ^ 2 - P ^ 2) = q := by
    have : ‖X‖ ^ 2 - P ^ 2 = q ^ 2 := by linarith
    rw [this, sqrt_sq hq0]
  set v := √(‖Y‖ ^ 2 - P ^ 2) with hv
  have hv0 : 0 ≤ v := sqrt_nonneg _
  have hPv : P ^ 2 + v ^ 2 = ‖Y‖ ^ 2 := by
    have : 0 ≤ ‖Y‖ ^ 2 - P ^ 2 := by
      have := sq_le_sq' (by linarith [(abs_le.1 hPB).1]) (abs_le.1 hPB).2
      linarith
    rw [hv, sq_sqrt this]
    ring
  rw [hsq] at hθim
  -- the absolute values of the imaginary parts after the rotations
  have himX : |(X * Complex.exp (θ * Complex.I)).im| = q := by
    rw [hθim]
    split_ifs
    · rw [one_mul, abs_of_nonneg hq0]
    · rw [neg_one_mul, abs_neg, abs_of_nonneg hq0]
  have himY : |(Y * Complex.exp (φ * Complex.I)).im| = v := by
    rw [hφim]
    split_ifs
    · rw [one_mul, abs_of_nonneg hv0]
    · rw [neg_one_mul, abs_neg, abs_of_nonneg hv0]
  have hSw : (2 * ‖Y‖ - ‖X‖) * |P| ≤ ‖Y‖ * v :=
    slope_of_slope_of_le (norm_nonneg X) hAB hv0 hPq hPv hslope
  -- the chords
  have eX : ‖X * Complex.exp (θ * Complex.I) - X‖ ^ 2 = (P - X.re) ^ 2 + (q - |X.im|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hθre, hθim]
    split_ifs with h0
    · rw [abs_of_nonneg h0]
      ring
    · rw [abs_of_neg (not_le.1 h0)]
      ring
  have hchX : ‖X * Complex.exp (θ * Complex.I) - X‖ ≤ τ :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq (by rw [eX]; exact hdist) hτ0)
  have hchX2 : ‖X * Complex.exp (θ * Complex.I) - X‖ ^ 2 ≤ 2 * ‖X‖ ^ 2 := by
    have e2 : (P - X.re) ^ 2 + (q - |X.im|) ^ 2 =
        2 * ‖X‖ ^ 2 - 2 * (P * X.re + q * |X.im|) := by
      linear_combination hPq + hXn
    rw [eX, e2]
    linarith [mul_nonneg hq0 (abs_nonneg X.im)]
  have hPX : |P - X.re| ≤ τ :=
    abs_le_of_sq_le_sq (by linarith [sq_nonneg (q - |X.im|)]) hτ0
  have hΔ : |P - Y.re| ≤ |X.re - Y.re| + τ := by
    have h1 := hPX
    have h2 : |P - Y.re| ≤ |P - X.re| + |X.re - Y.re| := by
      have : P - Y.re = (P - X.re) + (X.re - Y.re) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith
  have eY : ‖Y * Complex.exp (φ * Complex.I) - Y‖ ^ 2 = (P - Y.re) ^ 2 + (v - |Y.im|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hφre, hφim]
    split_ifs with h0
    · rw [abs_of_nonneg h0]
      ring
    · rw [abs_of_neg (not_le.1 h0)]
      ring
  -- the angle of `Y`: nothing to prove for `Y = 0`
  have hJY : |φ| * ‖Y‖ ≤ 334 / 100 * (|X.re - Y.re| + τ) := by
    rcases (norm_nonneg Y).eq_or_lt with hB0 | hB0
    · rw [← hB0, mul_zero]
      positivity
    · have hPv' : |P| ≤ v := by
        have h1 : ‖Y‖ * |P| ≤ ‖Y‖ * v := by
          have := mul_le_mul_of_nonneg_right (by linarith : ‖Y‖ ≤ 2 * ‖Y‖ - ‖X‖)
            (abs_nonneg P)
          linarith
        exact le_of_mul_le_mul_left h1 hB0
      have hsq2 := sq_chord_le (abs_nonneg Y.im) hv0 (norm_nonneg Y) hPv hYn (Or.inl hPv')
      rw [← eY] at hsq2
      have hchY : ‖Y * Complex.exp (φ * Complex.I) - Y‖ ≤ 26137 / 10000 * |P - Y.re| :=
        le_of_sq_le_sq hsq2 (by positivity)
      have hsq3 := sq_chord_le_two_add_sqrt_two (abs_nonneg Y.im) hv0 (norm_nonneg Y) hPv hYn
        hPv'
      rw [← eY] at hsq3
      have h3 := CircleArcChords.abs_mul_norm_le_of_sq_norm_le_add Y hφ hsq3
      have h4 : (12752 : ℝ) / 10000 * ‖Y * Complex.exp (φ * Complex.I) - Y‖ ≤
          12752 / 10000 * (26137 / 10000 * |P - Y.re|) :=
        mul_le_mul_of_nonneg_left hchY (by norm_num)
      linarith [abs_nonneg (P - Y.re)]
  have hJX : |θ| * ‖X‖ ≤ 11108 / 10000 * τ :=
    (CircleArcChords.abs_mul_norm_le_of_sq_norm_le X hθ hchX2).trans
      (mul_le_mul_of_nonneg_left hchX (by norm_num))
  refine ⟨θ, φ, hθ, hφ, by rw [hθre, hφre], ?_, ?_, fun t ht => ?_, ?_, ?_, fun h0 => ?_⟩
  · rw [hθre, himX]
    exact hslope
  · rw [hφre, himY]
    exact hSw
  · refine (abs_sub_le_of_mem_uIcc (hθbt t ht) (hφbt t ht)).trans ?_
    rw [abs_sub_comm X.re P]
    linarith
  · exact hJX
  · exact hJY
  · rcases eq_or_ne X 0 with hX0 | hX0
    · exact hθ0 hX0
    · have h1 : |θ| * ‖X‖ ≤ 0 := by
        rw [h0, mul_zero] at hJX
        exact hJX
      have h2 : 0 < ‖X‖ := norm_pos_iff.2 hX0
      have h3 : |θ| ≤ 0 := by
        by_contra hcon
        rw [not_le] at hcon
        have := mul_pos hcon h2
        linarith
      exact abs_eq_zero.1 (le_antisymm h3 (abs_nonneg θ))

/-! ### Segments -/

/-- The quadratic form `|z|² - |w|²` along a segment: the linear interpolation of its values at
the ends, minus `t (1 - t)` times its value on the increment. -/
theorem sq_norm_add_mul_sub (p₁ p₂ c₁ c₂ : ℂ) (t : ℝ) :
    ‖p₁ + t * c₁‖ ^ 2 - ‖p₂ + t * c₂‖ ^ 2 =
      (1 - t) * (‖p₁‖ ^ 2 - ‖p₂‖ ^ 2) + t * (‖p₁ + c₁‖ ^ 2 - ‖p₂ + c₂‖ ^ 2) -
        t * (1 - t) * (‖c₁‖ ^ 2 - ‖c₂‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- A point of a segment whose ends have `||z|² - |w|²| ≤ q`: the same bound up to a quarter
of the squared length of the increment, and `|z| + |w|` changes by at most the length. -/
private theorem near_segment {p₁ p₂ c₁ c₂ : ℂ} {q n ℓ lo hi t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h0 : |‖p₁‖ ^ 2 - ‖p₂‖ ^ 2| ≤ q) (h1 : |‖p₁ + c₁‖ ^ 2 - ‖p₂ + c₂‖ ^ 2| ≤ q)
    (hc : ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 ≤ n) (hℓ : ‖c₁‖ + ‖c₂‖ ≤ ℓ) (hlo : lo ≤ ‖p₁‖ + ‖p₂‖)
    (hhi : ‖p₁‖ + ‖p₂‖ ≤ hi) :
    |‖p₁ + t * c₁‖ ^ 2 - ‖p₂ + t * c₂‖ ^ 2| ≤ q + n / 4 ∧
      lo - ℓ ≤ ‖p₁ + t * c₁‖ + ‖p₂ + t * c₂‖ ∧ ‖p₁ + t * c₁‖ + ‖p₂ + t * c₂‖ ≤ hi + ℓ := by
  obtain ⟨t0, t1⟩ := ht
  have ht' : 0 ≤ 1 - t := by linarith
  have hnt : ∀ c : ℂ, ‖(t : ℂ) * c‖ ≤ ‖c‖ := fun c => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg t0]
    exact mul_le_of_le_one_left (norm_nonneg c) t1
  refine ⟨?_, ?_, ?_⟩
  · rw [sq_norm_add_mul_sub]
    have a0 := abs_le.1 h0
    have a1 := abs_le.1 h1
    have e1 : 0 ≤ t * (1 - t) := mul_nonneg t0 ht'
    have e2 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have e3 : |‖c₁‖ ^ 2 - ‖c₂‖ ^ 2| ≤ n := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ‖c₁‖, sq_nonneg ‖c₂‖]
    have e4 : |t * (1 - t) * (‖c₁‖ ^ 2 - ‖c₂‖ ^ 2)| ≤ 1 / 4 * n := by
      rw [abs_mul, abs_of_nonneg e1]
      exact mul_le_mul e2 e3 (abs_nonneg _) (by norm_num)
    have a4 := abs_le.1 e4
    have b0 := mul_le_mul_of_nonneg_left a0.2 ht'
    have b1 := mul_le_mul_of_nonneg_left a0.1 ht'
    have b2 := mul_le_mul_of_nonneg_left a1.2 t0
    have b3 := mul_le_mul_of_nonneg_left a1.1 t0
    rw [abs_le]
    constructor <;> nlinarith
  · have h2 : ‖p₁‖ ≤ ‖p₁ + t * c₁‖ + ‖(t : ℂ) * c₁‖ := by
      have := norm_sub_le (p₁ + t * c₁) (t * c₁)
      rwa [add_sub_cancel_right] at this
    have h3 : ‖p₂‖ ≤ ‖p₂ + t * c₂‖ + ‖(t : ℂ) * c₂‖ := by
      have := norm_sub_le (p₂ + t * c₂) (t * c₂)
      rwa [add_sub_cancel_right] at this
    linarith [hnt c₁, hnt c₂]
  · linarith [norm_add_le p₁ (t * c₁), norm_add_le p₂ (t * c₂), hnt c₁, hnt c₂]

/-- `|z + σ d/2|² - |w + σ e/2|²` for `σ = ± 1`: the mismatch of the moduli plus `σ` times the
difference of the real parts of `z conj d` and `w conj e`. -/
theorem sq_norm_add_sub_sq_norm_add (z w d e : ℂ) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ‖z + ((σ / 2 : ℝ) : ℂ) * d‖ ^ 2 - ‖w + ((σ / 2 : ℝ) : ℂ) * e‖ ^ 2 =
      (‖z‖ ^ 2 - ‖w‖ ^ 2 + (‖d‖ ^ 2 - ‖e‖ ^ 2) / 4) +
        σ * ((z * conj d).re - (w * conj e).re) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.im_ofReal_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (d.re ^ 2 + d.im ^ 2 - e.re ^ 2 - e.im ^ 2) / 4 * hσ

/-- Rescaling a nonzero complex number to a prescribed modulus `ρ` moves it by `|ρ - |z||`. -/
theorem norm_div_norm_mul_eq_and_norm_sub_eq {z : ℂ} (hz : 0 < ‖z‖) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖((ρ / ‖z‖ : ℝ) : ℂ) * z‖ = ρ ∧ ‖((ρ / ‖z‖ : ℝ) : ℂ) * z - z‖ = |ρ - ‖z‖| := by
  constructor
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hρ hz.le)]
    field_simp
  · have e : ((ρ / ‖z‖ : ℝ) : ℂ) * z - z = ((ρ / ‖z‖ - 1 : ℝ) : ℂ) * z := by
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : ρ / ‖z‖ - 1 = (ρ - ‖z‖) / ‖z‖ := by
      field_simp
    rw [this, abs_div, abs_of_pos hz]
    field_simp

/-- The modulus `ρ = √((1 - a²)/4)` of a component of the centre lies in `[0.484, 0.5]` for
`0 ≤ a ≤ 1/4`, and two such moduli differ by at most `0.13 |a' - a|`. -/
private theorem abs_sub_le_of_sq_eq {ρ ρ' a a' : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') (ha : 0 ≤ a)
    (ha' : 0 ≤ a') (ha4 : a ≤ 1 / 4) (ha4' : a' ≤ 1 / 4) (h : ρ ^ 2 = (1 - a ^ 2) / 4)
    (h' : ρ' ^ 2 = (1 - a' ^ 2) / 4) :
    484 / 1000 ≤ ρ ∧ ρ ≤ 1 / 2 ∧ |ρ' - ρ| ≤ 13 / 100 * |a' - a| := by
  have h1 : 484 / 1000 ≤ ρ := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_self_lt_mul_self hρ hcon, mul_self_le_mul_self ha ha4]
  have h1' : 484 / 1000 ≤ ρ' := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_self_lt_mul_self hρ' hcon, mul_self_le_mul_self ha' ha4']
  have h2 : ρ ≤ 1 / 2 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [sq_nonneg a, mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2) hcon]
  refine ⟨h1, h2, ?_⟩
  have e : (ρ' - ρ) * (ρ' + ρ) = (a - a') * (a + a') / 4 := by
    linear_combination h' - h
  have e2 : |ρ' - ρ| * (ρ' + ρ) = |a' - a| * (a + a') / 4 := by
    have : |ρ' - ρ| * (ρ' + ρ) = |(ρ' - ρ) * (ρ' + ρ)| := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ ρ' + ρ)]
    rw [this, e, abs_div, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + a'), abs_sub_comm]
    norm_num
  have h3 : |ρ' - ρ| * (968 / 1000) ≤ |a' - a| * (1 / 2) / 4 := by
    have a1 : |ρ' - ρ| * (968 / 1000) ≤ |ρ' - ρ| * (ρ' + ρ) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have a2 : |a' - a| * (a + a') ≤ |a' - a| * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  linarith [abs_nonneg (a' - a)]

/-! ### The common path -/

/-- Bounds for the sizes of the two parts of an increment of norm `η`. -/
theorem add_le_of_sq_add_sq_eq {s₁ s₂ η : ℝ} (hη : 0 < η) (h : s₁ ^ 2 + s₂ ^ 2 = η ^ 2) :
    s₁ ≤ η ∧ s₂ ≤ η ∧ s₁ + s₂ ≤ 1415 / 1000 * η ∧
      (2 * s₁ + s₂) ^ 2 + s₁ ^ 2 ≤ (2417 / 1000 * η) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_of_sq_le_sq (by nlinarith [sq_nonneg s₂]) hη.le
  · exact le_of_sq_le_sq (by nlinarith [sq_nonneg s₁]) hη.le
  · apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (s₁ - s₂)]
  · nlinarith [sq_nonneg (10 / 11 * s₁ - 22 / 10 * s₂), sq_nonneg s₁, sq_nonneg s₂]

/-- The sum of the moduli of the two components of a datum `(z + σ d/2, w + σ e/2)` whose
centre has moduli in `[0.484, 0.5]` and whose difference has `|d|² + |e|² ≤ 1/16`. -/
private theorem norm_add_norm_mem {z w d e : ℂ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hz1 : 484 / 1000 ≤ ‖z‖) (hz2 : ‖z‖ ≤ 1 / 2) (hw1 : 484 / 1000 ≤ ‖w‖) (hw2 : ‖w‖ ≤ 1 / 2)
    (hD : ‖d‖ ^ 2 + ‖e‖ ^ 2 ≤ 1 / 16) :
    791 / 1000 ≤ ‖z + ((σ / 2 : ℝ) : ℂ) * d‖ + ‖w + ((σ / 2 : ℝ) : ℂ) * e‖ ∧
      ‖z + ((σ / 2 : ℝ) : ℂ) * d‖ + ‖w + ((σ / 2 : ℝ) : ℂ) * e‖ ≤ 1177 / 1000 := by
  have hσ2 : |σ / 2| = 1 / 2 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num [abs_of_pos, abs_of_neg]
  have hn : ∀ c : ℂ, ‖((σ / 2 : ℝ) : ℂ) * c‖ = ‖c‖ / 2 := fun c => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ2]
    ring
  have hde : ‖d‖ + ‖e‖ ≤ 354 / 1000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    nlinarith [sq_nonneg (‖d‖ - ‖e‖)]
  have h1 : ‖z‖ ≤ ‖z + ((σ / 2 : ℝ) : ℂ) * d‖ + ‖d‖ / 2 := by
    have := norm_sub_le (z + ((σ / 2 : ℝ) : ℂ) * d) (((σ / 2 : ℝ) : ℂ) * d)
    rwa [add_sub_cancel_right, hn] at this
  have h2 : ‖w‖ ≤ ‖w + ((σ / 2 : ℝ) : ℂ) * e‖ + ‖e‖ / 2 := by
    have := norm_sub_le (w + ((σ / 2 : ℝ) : ℂ) * e) (((σ / 2 : ℝ) : ℂ) * e)
    rwa [add_sub_cancel_right, hn] at this
  have h3 := norm_add_le z (((σ / 2 : ℝ) : ℂ) * d)
  have h4 := norm_add_le w (((σ / 2 : ℝ) : ℂ) * e)
  rw [hn] at h3 h4
  constructor <;> linarith

/-- The bound of `add_le_of_sq_add_sq_eq` for the sizes `1.065 s₁`, `1.065 s₂`. -/
private theorem scaled_sq_le {s₁ s₂ η : ℝ}
    (h : (2 * s₁ + s₂) ^ 2 + s₁ ^ 2 ≤ (2417 / 1000 * η) ^ 2) :
    (2 * (1065 / 1000 * s₁) + 1065 / 1000 * s₂) ^ 2 + (1065 / 1000 * s₁) ^ 2 ≤
      (1065 / 1000 * (2417 / 1000 * η)) ^ 2 := by
  nlinarith [h]

/-- From `τ ≤ A` and the bound of `exists_steering_amount` with `δ = 1.065 s₁`,
`E = 1.065 · 2.417 η` and `s₁ ≤ η`: `τ ≤ 4.68 η`. -/
private theorem steering_amount_le {s₁ η A τ : ℝ} (hη : 0 < η) (hs : s₁ ≤ η) (hA : 0 ≤ A)
    (hτA : τ ≤ A)
    (hτ : τ * A ≤ A * (1415 / 1000 * (1065 / 1000 * s₁) + 1065 / 1000 * (2417 / 1000 * η)) +
      1065 / 1000 * s₁ * (1065 / 1000 * (2417 / 1000 * η))) :
    τ ≤ 468 / 100 * η := by
  have hT : 1415 / 1000 * (1065 / 1000 * s₁) + 1065 / 1000 * (2417 / 1000 * η) ≤
      4082 / 1000 * η := by linarith
  have hU : 1065 / 1000 * s₁ * (1065 / 1000 * (2417 / 1000 * η)) ≤ 2742 / 1000 * η ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hs hη.le]
  have h1 := mul_le_mul_of_nonneg_left hT hA
  by_contra hcon
  rw [not_le] at hcon
  have h2 : 0 < τ - 468 / 100 * η := by linarith
  have h4 : 0 < A - 468 / 100 * η := by linarith
  nlinarith [mul_pos h2 h4, mul_pos hη h2, mul_pos hη h4, mul_pos hη hη]

/-- `(a² + b²)^{1/2} ≤ 1.4143 b` for `a² ≤ b²`. -/
private theorem sqrt_sq_add_sq_le_of_le {a b : ℝ} (hb : 0 ≤ b) (hab : a ^ 2 ≤ b ^ 2) :
    √(a ^ 2 + b ^ 2) ≤ 14143 / 10000 * b := by
  rw [sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [sq_nonneg b]⟩

/-- `(a² + b²)^{1/2} ≤ 2.296 a` for `0.484 b ≤ a`. -/
private theorem sqrt_sq_add_sq_le_of_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 484 / 1000 * b ≤ a) : √(a ^ 2 + b ^ 2) ≤ 2296 / 1000 * a := by
  rw [sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have := pow_le_pow_left₀ (by positivity) h 2
  nlinarith [sq_nonneg a]

/-- With the moduli `ρz = √((1 - a²)/4)`, `ρw = √((1 - b²)/4)`: `a ≤ b` gives
`ρz a ≤ ρw b`. -/
private theorem mul_le_mul_of_sq_eq {ρz ρw a b : ℝ} (hρw : 0 ≤ ρw) (ha : 0 ≤ a) (hab : a ≤ b)
    (hD : a ^ 2 + b ^ 2 ≤ 1 / 16) (hz : ρz ^ 2 = (1 - a ^ 2) / 4)
    (hw : ρw ^ 2 = (1 - b ^ 2) / 4) : ρz * a ≤ ρw * b := by
  apply le_of_sq_le_sq _ (mul_nonneg hρw (ha.trans hab))
  rw [mul_pow, mul_pow, hz, hw]
  have h1 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : 0 ≤ 1 - a ^ 2 - b ^ 2)]

/-- Sizes for a balanced pair with `|d|² + |e|² ≤ 1/16` whose difference is changed by
`2 (ζ₁, ζ₂)`. -/
private theorem sizes_of_balanced {z w d e ζ₁ ζ₂ d' e' : ℂ} (hd' : d' = d + 2 * ζ₁)
    (he' : e' = e + 2 * ζ₂) (hMz : ‖z‖ ^ 2 = (1 - ‖d‖ ^ 2) / 4)
    (hMw : ‖w‖ ^ 2 = (1 - ‖e‖ ^ 2) / 4) (hD : ‖d‖ ^ 2 + ‖e‖ ^ 2 ≤ 1 / 16)
    (hD' : ‖d'‖ ^ 2 + ‖e'‖ ^ 2 ≤ 1 / 16) :
    (‖d‖ ≤ 1 / 4 ∧ ‖e‖ ≤ 1 / 4 ∧ ‖d'‖ ≤ 1 / 4 ∧ ‖e'‖ ≤ 1 / 4) ∧
      (|‖d'‖ - ‖d‖| ≤ 2 * ‖ζ₁‖ ∧ |‖e'‖ - ‖e‖| ≤ 2 * ‖ζ₂‖) ∧
      (484 / 1000 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 / 2 ∧ 484 / 1000 ≤ ‖w‖ ∧ ‖w‖ ≤ 1 / 2) := by
  have hq : ∀ {x y : ℝ}, 0 ≤ x → x ^ 2 + y ^ 2 ≤ 1 / 16 → x ≤ 1 / 4 := fun {x y} _ h => by
    nlinarith [sq_nonneg y]
  have ha : ‖d‖ ≤ 1 / 4 := hq (norm_nonneg d) hD
  have hb : ‖e‖ ≤ 1 / 4 := hq (norm_nonneg e) ((add_comm _ _).trans_le hD)
  have ha' : ‖d'‖ ≤ 1 / 4 := hq (norm_nonneg d') hD'
  have hb' : ‖e'‖ ≤ 1 / 4 := hq (norm_nonneg e') ((add_comm _ _).trans_le hD')
  have h2 : ∀ ζ : ℂ, ‖2 * ζ‖ ≤ 2 * ‖ζ‖ := fun ζ => by
    rw [two_mul, two_mul]
    exact norm_add_le _ _
  have hda : |‖d'‖ - ‖d‖| ≤ 2 * ‖ζ₁‖ := by
    have := abs_norm_sub_norm_le d' d
    rw [hd', add_sub_cancel_left] at this
    rw [hd']
    exact this.trans (h2 ζ₁)
  have hdb : |‖e'‖ - ‖e‖| ≤ 2 * ‖ζ₂‖ := by
    have := abs_norm_sub_norm_le e' e
    rw [he', add_sub_cancel_left] at this
    rw [he']
    exact this.trans (h2 ζ₂)
  obtain ⟨hz1, hz2, -⟩ := abs_sub_le_of_sq_eq (norm_nonneg z) (norm_nonneg z) (norm_nonneg d)
    (norm_nonneg d) ha ha hMz hMz
  obtain ⟨hw1, hw2, -⟩ := abs_sub_le_of_sq_eq (norm_nonneg w) (norm_nonneg w) (norm_nonneg e)
    (norm_nonneg e) hb hb hMw hMw
  exact ⟨⟨ha, hb, ha', hb'⟩, ⟨hda, hdb⟩, hz1, hz2, hw1, hw2⟩

/-- `||z|² - |w|²|` for the two data right after the change of the difference: at most
`1.77 η`. -/
private theorem abs_sq_sub_sq_after_increment {z w d e ζ₁ ζ₂ d' e' : ℂ} {η σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hη : 0 < η) (hd' : d' = d + 2 * ζ₁) (he' : e' = e + 2 * ζ₂)
    (hMz : ‖z‖ ^ 2 = (1 - ‖d‖ ^ 2) / 4) (hMw : ‖w‖ ^ 2 = (1 - ‖e‖ ^ 2) / 4)
    (hF : (z * conj d).re = (w * conj e).re) (hD : ‖d‖ ^ 2 + ‖e‖ ^ 2 ≤ 1 / 16)
    (hζ : ‖ζ₁‖ ^ 2 + ‖ζ₂‖ ^ 2 = η ^ 2) (hD' : ‖d'‖ ^ 2 + ‖e'‖ ^ 2 ≤ 1 / 16) :
    |‖z + ((σ / 2 : ℝ) : ℂ) * d'‖ ^ 2 - ‖w + ((σ / 2 : ℝ) : ℂ) * e'‖ ^ 2| ≤ 177 / 100 * η := by
  obtain ⟨⟨ha, hb, ha', hb'⟩, ⟨hda, hdb⟩, -, hz2, -, hw2⟩ :=
    sizes_of_balanced hd' he' hMz hMw hD hD'
  obtain ⟨-, -, hss, -⟩ := add_le_of_sq_add_sq_eq hη hζ
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have h2ζ : ∀ ζ : ℂ, ‖2 * ζ‖ ≤ 2 * ‖ζ‖ := fun ζ => by
    rw [two_mul, two_mul]
    exact norm_add_le _ _
  rw [sq_norm_add_sub_sq_norm_add _ _ _ _ hσ2]
  have hS : |‖z‖ ^ 2 - ‖w‖ ^ 2 + (‖d'‖ ^ 2 - ‖e'‖ ^ 2) / 4| ≤ (‖ζ₁‖ + ‖ζ₂‖) / 4 := by
    have e1 : ‖z‖ ^ 2 - ‖w‖ ^ 2 + (‖d'‖ ^ 2 - ‖e'‖ ^ 2) / 4 =
        ((‖d'‖ - ‖d‖) * (‖d'‖ + ‖d‖) - (‖e'‖ - ‖e‖) * (‖e'‖ + ‖e‖)) / 4 := by
      rw [hMz, hMw]
      ring
    have h1 : |(‖d'‖ - ‖d‖) * (‖d'‖ + ‖d‖)| ≤ 2 * ‖ζ₁‖ * (1 / 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖d'‖ + ‖d‖)]
      exact mul_le_mul hda (by linarith) (by positivity) (by positivity)
    have h2 : |(‖e'‖ - ‖e‖) * (‖e'‖ + ‖e‖)| ≤ 2 * ‖ζ₂‖ * (1 / 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖e'‖ + ‖e‖)]
      exact mul_le_mul hdb (by linarith) (by positivity) (by positivity)
    rw [e1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have := abs_sub ((‖d'‖ - ‖d‖) * (‖d'‖ + ‖d‖)) ((‖e'‖ - ‖e‖) * (‖e'‖ + ‖e‖))
    linarith
  have hF0 : |(z * conj d').re - (w * conj e').re| ≤ ‖ζ₁‖ + ‖ζ₂‖ := by
    have e1 : (z * conj d').re - (w * conj e').re =
        (z * conj (2 * ζ₁)).re - (w * conj (2 * ζ₂)).re := by
      have e2 : z * conj d' = z * conj d + z * conj (2 * ζ₁) := by
        rw [hd', map_add, mul_add]
      have e3 : w * conj e' = w * conj e + w * conj (2 * ζ₂) := by
        rw [he', map_add, mul_add]
      rw [e2, e3, Complex.add_re, Complex.add_re, hF]
      ring
    have h1 : |(z * conj (2 * ζ₁)).re| ≤ 1 / 2 * (2 * ‖ζ₁‖) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul hz2 (h2ζ ζ₁) (norm_nonneg _) (by norm_num)
    have h2 : |(w * conj (2 * ζ₂)).re| ≤ 1 / 2 * (2 * ‖ζ₂‖) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul hw2 (h2ζ ζ₂) (norm_nonneg _) (by norm_num)
    rw [e1]
    have := abs_sub (z * conj (2 * ζ₁)).re (w * conj (2 * ζ₂)).re
    linarith
  have h3 : |σ * ((z * conj d').re - (w * conj e').re)| ≤ ‖ζ₁‖ + ‖ζ₂‖ := by
    rw [abs_mul, hσa, one_mul]
    exact hF0
  have := abs_add_le (‖z‖ ^ 2 - ‖w‖ ^ 2 + (‖d'‖ ^ 2 - ‖e'‖ ^ 2) / 4)
    (σ * ((z * conj d').re - (w * conj e').re))
  linarith

/-- On the segment on which one datum of a balanced pair moves by `ζ` and the other by `-ζ`
(`σ = ± 1`), both data have `||z|² - |w|²| ≤ 6.2 η` and `3/4 ≤ |z| + |w| ≤ 5/4`. -/
private theorem near_increment_segment {z w d e ζ₁ ζ₂ d' e' : ℂ} {η σ t : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hη : 0 < η) (hη' : η ≤ 1 / 100) (hd' : d' = d + 2 * ζ₁)
    (he' : e' = e + 2 * ζ₂) (hMz : ‖z‖ ^ 2 = (1 - ‖d‖ ^ 2) / 4)
    (hMw : ‖w‖ ^ 2 = (1 - ‖e‖ ^ 2) / 4) (hF : (z * conj d).re = (w * conj e).re)
    (hD : ‖d‖ ^ 2 + ‖e‖ ^ 2 ≤ 1 / 16) (hζ : ‖ζ₁‖ ^ 2 + ‖ζ₂‖ ^ 2 = η ^ 2)
    (hD' : ‖d'‖ ^ 2 + ‖e'‖ ^ 2 ≤ 1 / 16) :
    |‖z + ((σ / 2 : ℝ) : ℂ) * d + t * (σ * ζ₁)‖ ^ 2 -
        ‖w + ((σ / 2 : ℝ) : ℂ) * e + t * (σ * ζ₂)‖ ^ 2| ≤ 62 / 10 * η ∧
      3 / 4 ≤ ‖z + ((σ / 2 : ℝ) : ℂ) * d + t * (σ * ζ₁)‖ +
        ‖w + ((σ / 2 : ℝ) : ℂ) * e + t * (σ * ζ₂)‖ ∧
      ‖z + ((σ / 2 : ℝ) : ℂ) * d + t * (σ * ζ₁)‖ +
        ‖w + ((σ / 2 : ℝ) : ℂ) * e + t * (σ * ζ₂)‖ ≤ 5 / 4 := by
  obtain ⟨-, -, hz1, hz2, hw1, hw2⟩ := sizes_of_balanced hd' he' hMz hMw hD hD'
  obtain ⟨-, -, hss, -⟩ := add_le_of_sq_add_sq_eq hη hζ
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hnσ : ∀ c : ℂ, ‖(σ : ℂ) * c‖ = ‖c‖ := fun c => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hσa, one_mul]
  have e1 : z + ((σ / 2 : ℝ) : ℂ) * d + σ * ζ₁ = z + ((σ / 2 : ℝ) : ℂ) * d' := by
    rw [hd']
    push_cast
    ring
  have e2 : w + ((σ / 2 : ℝ) : ℂ) * e + σ * ζ₂ = w + ((σ / 2 : ℝ) : ℂ) * e' := by
    rw [he']
    push_cast
    ring
  have h0 : |‖z + ((σ / 2 : ℝ) : ℂ) * d‖ ^ 2 - ‖w + ((σ / 2 : ℝ) : ℂ) * e‖ ^ 2| ≤
      177 / 100 * η := by
    rw [sq_norm_add_sub_sq_norm_add _ _ _ _ hσ2, hMz, hMw, hF]
    have e3 : (1 - ‖d‖ ^ 2) / 4 - (1 - ‖e‖ ^ 2) / 4 + (‖d‖ ^ 2 - ‖e‖ ^ 2) / 4 +
        σ * ((w * conj e).re - (w * conj e).re) = 0 := by ring
    rw [e3, abs_zero]
    positivity
  have h1 : |‖z + ((σ / 2 : ℝ) : ℂ) * d + σ * ζ₁‖ ^ 2 -
      ‖w + ((σ / 2 : ℝ) : ℂ) * e + σ * ζ₂‖ ^ 2| ≤ 177 / 100 * η := by
    rw [e1, e2]
    exact abs_sq_sub_sq_after_increment hσ hη hd' he' hMz hMw hF hD hζ hD'
  have hc : ‖(σ : ℂ) * ζ₁‖ ^ 2 + ‖(σ : ℂ) * ζ₂‖ ^ 2 ≤ η ^ 2 := by
    rw [hnσ, hnσ, hζ]
  have hℓ : ‖(σ : ℂ) * ζ₁‖ + ‖(σ : ℂ) * ζ₂‖ ≤ 1415 / 1000 * η := by
    rw [hnσ, hnσ]
    exact hss
  obtain ⟨hlo, hhi⟩ := norm_add_norm_mem hσ hz1 hz2 hw1 hw2 hD
  obtain ⟨r1, r2, r3⟩ := near_segment ht h0 h1 hc hℓ hlo hhi
  have hη2 : η ^ 2 ≤ η / 100 := by
    rw [sq]
    have := mul_le_mul_of_nonneg_left hη' hη.le
    linarith
  exact ⟨r1.trans (by linarith), by linarith, by linarith⟩

/-- The radial step and the two rotations. After the change of the difference of a balanced
pair with the side conditions, with `|d'| ≤ |e'|`: there are a centre `(z₁, w₁)` with the
moduli that belong to `(d', e')`, at distance at most `0.26 |ζ₁|`, `0.26 |ζ₂|` from `(z, w)`
in the two components, and angles `θ`, `φ` such that `(z₁ e^{iθ}, w₁ e^{iφ})` is balanced with
the side conditions; along the arcs the real parts of `z₁ e^{itθ} conj d'` and
`w₁ e^{itφ} conj e'` differ by at most `6.187 η`, and the length `|z₁| |θ| + |w₁| |φ|` of the
arcs times the norm of `(d', e')` is at most `42 η`. -/
private theorem exists_radial_rotations {η : ℝ} (hη : 0 < η) {z w d e ζ₁ ζ₂ d' e' : ℂ}
    (hd' : d' = d + 2 * ζ₁) (he' : e' = e + 2 * ζ₂) (hMz : ‖z‖ ^ 2 = (1 - ‖d‖ ^ 2) / 4)
    (hMw : ‖w‖ ^ 2 = (1 - ‖e‖ ^ 2) / 4) (hF : (z * conj d).re = (w * conj e).re)
    (hSz : (2 * ‖z * conj d‖ - ‖w * conj e‖) * |(z * conj d).re| ≤
      ‖z * conj d‖ * |(z * conj d).im|)
    (hD : ‖d‖ ^ 2 + ‖e‖ ^ 2 ≤ 1 / 16) (hζ : ‖ζ₁‖ ^ 2 + ‖ζ₂‖ ^ 2 = η ^ 2)
    (hD' : ‖d'‖ ^ 2 + ‖e'‖ ^ 2 ≤ 1 / 16) (hab : ‖d'‖ ≤ ‖e'‖) :
    ∃ (z₁ w₁ : ℂ) (θ φ : ℝ), ‖z₁‖ ^ 2 = (1 - ‖d'‖ ^ 2) / 4 ∧ ‖w₁‖ ^ 2 = (1 - ‖e'‖ ^ 2) / 4 ∧
      ‖z₁ - z‖ ≤ 26 / 100 * ‖ζ₁‖ ∧ ‖w₁ - w‖ ≤ 26 / 100 * ‖ζ₂‖ ∧ |θ| ≤ π ∧ |φ| ≤ π ∧
      (z₁ * conj d' * Complex.exp (θ * Complex.I)).re =
        (w₁ * conj e' * Complex.exp (φ * Complex.I)).re ∧
      (2 * ‖z₁ * conj d'‖ - ‖w₁ * conj e'‖) *
          |(z₁ * conj d' * Complex.exp (θ * Complex.I)).re| ≤
        ‖z₁ * conj d'‖ * |(z₁ * conj d' * Complex.exp (θ * Complex.I)).im| ∧
      (2 * ‖w₁ * conj e'‖ - ‖z₁ * conj d'‖) *
          |(w₁ * conj e' * Complex.exp (φ * Complex.I)).re| ≤
        ‖w₁ * conj e'‖ * |(w₁ * conj e' * Complex.exp (φ * Complex.I)).im| ∧
      (∀ t ∈ Icc (0 : ℝ) 1, |(z₁ * conj d' * Complex.exp ((t * θ : ℝ) * Complex.I)).re -
        (w₁ * conj e' * Complex.exp ((t * φ : ℝ) * Complex.I)).re| ≤ 6187 / 1000 * η) ∧
      (‖z₁‖ * |θ| + ‖w₁‖ * |φ|) * √(‖d'‖ ^ 2 + ‖e'‖ ^ 2) ≤ 42 * η := by
  obtain ⟨⟨ha, hb, ha', hb'⟩, ⟨hda, hdb⟩, hz1, hz2, hw1, hw2⟩ :=
    sizes_of_balanced hd' he' hMz hMw hD hD'
  obtain ⟨hs1, -, hss, hE⟩ := add_le_of_sq_add_sq_eq hη hζ
  have h2ζ : ∀ ζ : ℂ, ‖2 * ζ‖ ≤ 2 * ‖ζ‖ := fun ζ => by
    rw [two_mul, two_mul]
    exact norm_add_le _ _
  -- the moduli of the centre that belong to `(d', e')`
  obtain ⟨ρz, hρz0, hρz⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ^ 2 = (1 - ‖d'‖ ^ 2) / 4 :=
    ⟨√((1 - ‖d'‖ ^ 2) / 4), sqrt_nonneg _, sq_sqrt (by linarith [sq_nonneg ‖e'‖])⟩
  obtain ⟨ρw, hρw0, hρw⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ^ 2 = (1 - ‖e'‖ ^ 2) / 4 :=
    ⟨√((1 - ‖e'‖ ^ 2) / 4), sqrt_nonneg _, sq_sqrt (by linarith [sq_nonneg ‖d'‖])⟩
  obtain ⟨-, -, hzρ⟩ := abs_sub_le_of_sq_eq (norm_nonneg z) hρz0 (norm_nonneg d)
    (norm_nonneg d') ha ha' hMz hρz
  obtain ⟨-, -, hwρ⟩ := abs_sub_le_of_sq_eq (norm_nonneg w) hρw0 (norm_nonneg e)
    (norm_nonneg e') hb hb' hMw hρw
  obtain ⟨-, hρz2, -⟩ := abs_sub_le_of_sq_eq hρz0 hρz0 (norm_nonneg d')
    (norm_nonneg d') ha' ha' hρz hρz
  obtain ⟨hρw1, -, -⟩ := abs_sub_le_of_sq_eq hρw0 hρw0 (norm_nonneg e')
    (norm_nonneg e') hb' hb' hρw hρw
  obtain ⟨z₁, hz₁n, hz₁d⟩ : ∃ z₁ : ℂ, ‖z₁‖ = ρz ∧ ‖z₁ - z‖ = |ρz - ‖z‖| :=
    ⟨_, norm_div_norm_mul_eq_and_norm_sub_eq (by linarith) hρz0⟩
  obtain ⟨w₁, hw₁n, hw₁d⟩ : ∃ w₁ : ℂ, ‖w₁‖ = ρw ∧ ‖w₁ - w‖ = |ρw - ‖w‖| :=
    ⟨_, norm_div_norm_mul_eq_and_norm_sub_eq (by linarith) hρw0⟩
  have hz₁z : ‖z₁ - z‖ ≤ 26 / 100 * ‖ζ₁‖ := by
    rw [hz₁d]
    linarith
  have hw₁w : ‖w₁ - w‖ ≤ 26 / 100 * ‖ζ₂‖ := by
    rw [hw₁d]
    linarith
  -- the numbers `X`, `Y` before and after
  have hXX : ‖z₁ * conj d' - z * conj d‖ ≤ 1065 / 1000 * ‖ζ₁‖ := by
    have e1 : z₁ * conj d' - z * conj d = (z₁ - z) * conj d' + z * conj (2 * ζ₁) := by
      have e2 : conj d' = conj d + conj (2 * ζ₁) := by rw [hd', map_add]
      rw [e2]
      ring
    rw [e1]
    have h1 : ‖(z₁ - z) * conj d'‖ ≤ 26 / 100 * ‖ζ₁‖ * (1 / 4) := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul hz₁z ha' (norm_nonneg _) (by positivity)
    have h2 : ‖z * conj (2 * ζ₁)‖ ≤ 1 / 2 * (2 * ‖ζ₁‖) := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul hz2 (h2ζ ζ₁) (norm_nonneg _) (by norm_num)
    linarith [norm_add_le ((z₁ - z) * conj d') (z * conj (2 * ζ₁))]
  have hYY : ‖w₁ * conj e' - w * conj e‖ ≤ 1065 / 1000 * ‖ζ₂‖ := by
    have e1 : w₁ * conj e' - w * conj e = (w₁ - w) * conj e' + w * conj (2 * ζ₂) := by
      have e2 : conj e' = conj e + conj (2 * ζ₂) := by rw [he', map_add]
      rw [e2]
      ring
    rw [e1]
    have h1 : ‖(w₁ - w) * conj e'‖ ≤ 26 / 100 * ‖ζ₂‖ * (1 / 4) := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul hw₁w hb' (norm_nonneg _) (by positivity)
    have h2 : ‖w * conj (2 * ζ₂)‖ ≤ 1 / 2 * (2 * ‖ζ₂‖) := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul hw2 (h2ζ ζ₂) (norm_nonneg _) (by norm_num)
    linarith [norm_add_le ((w₁ - w) * conj e') (w * conj (2 * ζ₂))]
  have hXn : ‖z₁ * conj d'‖ = ρz * ‖d'‖ := by rw [norm_mul, Complex.norm_conj, hz₁n]
  have hYn : ‖w₁ * conj e'‖ = ρw * ‖e'‖ := by rw [norm_mul, Complex.norm_conj, hw₁n]
  have hAB : ‖z₁ * conj d'‖ ≤ ‖w₁ * conj e'‖ := by
    rw [hXn, hYn]
    exact mul_le_mul_of_sq_eq hρw0 (norm_nonneg _) hab hD' hρz hρw
  -- the steering amount
  obtain ⟨τ, hτ0, hτ, hτA, hτb, hτpos⟩ := exists_steering_amount hXX hYY hAB
    (by positivity : (0 : ℝ) ≤ 1065 / 1000 * (2417 / 1000 * η)) (scaled_sq_le hE) hSz
  have hτη : τ ≤ 468 / 100 * η := steering_amount_le hη hs1 (norm_nonneg _) hτA hτb
  obtain ⟨θ, φ, hθ, hφ, hre, hslX, hslY, hpath, hθb, hφb, hθ0⟩ :=
    exists_rotations_balanced hAB hτ0 hτ
  -- the difference of the real parts after the radial step
  have hF' : |(z₁ * conj d').re - (w₁ * conj e').re| ≤ 1507 / 1000 * η := by
    have e1 : (z₁ * conj d').re - (w₁ * conj e').re =
        (z₁ * conj d' - z * conj d).re - (w₁ * conj e' - w * conj e).re := by
      rw [Complex.sub_re, Complex.sub_re, hF]
      ring
    rw [e1]
    have h1 := Complex.abs_re_le_norm (z₁ * conj d' - z * conj d)
    have h2 := Complex.abs_re_le_norm (w₁ * conj e' - w * conj e)
    have h3 := abs_sub (z₁ * conj d' - z * conj d).re (w₁ * conj e' - w * conj e).re
    linarith
  have hFτ : |(z₁ * conj d').re - (w₁ * conj e').re| + τ ≤ 6187 / 1000 * η := by linarith
  refine ⟨z₁, w₁, θ, φ, by rw [hz₁n, hρz], by rw [hw₁n, hρw], hz₁z, hw₁w, hθ, hφ, hre, hslX,
    hslY, fun t ht => (hpath t ht).trans hFτ, ?_⟩
  -- the length times the norm of the difference
  rw [hz₁n, hw₁n]
  have hre' : √(‖d'‖ ^ 2 + ‖e'‖ ^ 2) ≤ 14143 / 10000 * ‖e'‖ :=
    sqrt_sq_add_sq_le_of_le (norm_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hab 2)
  have hwpart : ρw * |φ| * √(‖d'‖ ^ 2 + ‖e'‖ ^ 2) ≤ 2923 / 100 * η := by
    have h1 : ρw * |φ| * √(‖d'‖ ^ 2 + ‖e'‖ ^ 2) ≤ ρw * |φ| * (14143 / 10000 * ‖e'‖) :=
      mul_le_mul_of_nonneg_left hre' (by positivity)
    have h2 : ρw * |φ| * (14143 / 10000 * ‖e'‖) = 14143 / 10000 * (|φ| * ‖w₁ * conj e'‖) := by
      rw [hYn]
      ring
    linarith
  have hzpart : ρz * |θ| * √(‖d'‖ ^ 2 + ‖e'‖ ^ 2) ≤ 12 * η := by
    rcases hτ0.eq_or_lt with h0 | h0
    · rw [hθ0 h0.symm, abs_zero, mul_zero, zero_mul]
      positivity
    · have h1 := hτpos h0
      rw [hXn, hYn] at h1
      have h2 : 484 / 1000 * ‖e'‖ ≤ ‖d'‖ := by
        have a1 := mul_le_mul_of_nonneg_right hρw1 (norm_nonneg e')
        have a2 := mul_le_mul_of_nonneg_right hρz2 (norm_nonneg d')
        linarith
      have h3 : √(‖d'‖ ^ 2 + ‖e'‖ ^ 2) ≤ 2296 / 1000 * ‖d'‖ :=
        sqrt_sq_add_sq_le_of_mul_le (norm_nonneg _) (norm_nonneg _) h2
      have h4 : ρz * |θ| * √(‖d'‖ ^ 2 + ‖e'‖ ^ 2) ≤ ρz * |θ| * (2296 / 1000 * ‖d'‖) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h5 : ρz * |θ| * (2296 / 1000 * ‖d'‖) = 2296 / 1000 * (|θ| * ‖z₁ * conj d'‖) := by
        rw [hXn]
        ring
      linarith
  have e : (ρz * |θ| + ρw * |φ|) * √(‖d'‖ ^ 2 + ‖e'‖ ^ 2) =
      ρz * |θ| * √(‖d'‖ ^ 2 + ‖e'‖ ^ 2) + ρw * |φ| * √(‖d'‖ ^ 2 + ‖e'‖ ^ 2) := by ring
  rw [e]
  linarith

/-- `x ≤ (2/5) η` gives `x² ≤ (4/25) η²` for `x ≥ 0`. -/
private theorem sq_le_of_le_two_fifths {x η : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2 / 5 * η) :
    x ^ 2 ≤ 4 / 25 * η ^ 2 := by
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg (2 / 5 * η - x)]

/-- For `m ≥ 4/η` a chord of the `m`-th part of an arc of radius at most `1/2` and angle at
most `π` has length at most `0.4 η`. -/
private theorem arc_chord_le {η ρ ψ : ℝ} {m : ℕ} (hm : 4 ≤ η * m) (hη : 0 < η) (h1 : ρ ≤ 1 / 2)
    (h2 : |ψ| ≤ π) : ρ * |ψ| / m ≤ 2 / 5 * η := by
  have hm0 : 0 < (m : ℝ) := by
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_nonpos_of_nonneg_of_nonpos hη.le hcon
    linarith
  have hminv : 1 / (m : ℝ) ≤ η / 4 := by
    rw [div_le_div_iff₀ hm0 (by norm_num)]
    linarith
  have e : ρ * |ψ| / m = ρ * |ψ| * (1 / m) := by ring
  rw [e]
  have a1 : ρ * |ψ| ≤ 1 / 2 * (31416 / 10000) :=
    mul_le_mul h1 (h2.trans (by linarith [pi_lt_d4])) (abs_nonneg _) (by norm_num)
  have a2 := mul_le_mul a1 hminv (by positivity) (by norm_num)
  linarith

/-- Two consecutive nodes of an arc that is divided into `m` equal parts. -/
private theorem norm_arc_node_sub_le (c : ℂ) (ψ : ℝ) {m : ℕ} (hm : 0 < (m : ℝ)) (k : ℕ) :
    ‖c * Complex.exp ((((k + 1 : ℕ) : ℝ) / m * ψ : ℝ) * Complex.I) -
      c * Complex.exp ((((k : ℝ) / m * ψ : ℝ) : ℂ) * Complex.I)‖ ≤ ‖c‖ * |ψ| / m := by
  refine (CircleArcChords.norm_mul_exp_sub_mul_exp_le c _ _).trans (le_of_eq ?_)
  have : ((k + 1 : ℕ) : ℝ) / m * ψ - (k : ℝ) / m * ψ = ψ / m := by
    push_cast
    ring
  rw [this, abs_div, abs_of_pos hm]
  ring

/-- The common path, when after the change of the difference the first component of the
difference is not larger than the second one. See `exists_common_path`. -/
private theorem exists_common_path_of_le {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 100) {m : ℕ}
    (hm : 4 ≤ η * m) {z w d e ζ₁ ζ₂ d' e' : ℂ} (hd' : d' = d + 2 * ζ₁) (he' : e' = e + 2 * ζ₂)
    (hMz : ‖z‖ ^ 2 = (1 - ‖d‖ ^ 2) / 4) (hMw : ‖w‖ ^ 2 = (1 - ‖e‖ ^ 2) / 4)
    (hF : (z * conj d).re = (w * conj e).re)
    (hSz : (2 * ‖z * conj d‖ - ‖w * conj e‖) * |(z * conj d).re| ≤
      ‖z * conj d‖ * |(z * conj d).im|)
    (hD : ‖d‖ ^ 2 + ‖e‖ ^ 2 ≤ 1 / 16) (hζ : ‖ζ₁‖ ^ 2 + ‖ζ₂‖ ^ 2 = η ^ 2)
    (hD' : ‖d'‖ ^ 2 + ‖e'‖ ^ 2 ≤ 1 / 16) (hab : ‖d'‖ ≤ ‖e'‖) :
    ∃ (gz gw : ℕ → ℂ) (L : ℝ), gz 0 = z ∧ gw 0 = w ∧
      ‖gz (m + 1)‖ ^ 2 = (1 - ‖d'‖ ^ 2) / 4 ∧ ‖gw (m + 1)‖ ^ 2 = (1 - ‖e'‖ ^ 2) / 4 ∧
      (gz (m + 1) * conj d').re = (gw (m + 1) * conj e').re ∧
      (2 * ‖gz (m + 1) * conj d'‖ - ‖gw (m + 1) * conj e'‖) * |(gz (m + 1) * conj d').re| ≤
        ‖gz (m + 1) * conj d'‖ * |(gz (m + 1) * conj d').im| ∧
      (2 * ‖gw (m + 1) * conj e'‖ - ‖gz (m + 1) * conj d'‖) * |(gw (m + 1) * conj e').re| ≤
        ‖gw (m + 1) * conj e'‖ * |(gw (m + 1) * conj e').im| ∧
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ t ∈ Icc (0 : ℝ) 1,
        |‖z + ((σ / 2 : ℝ) : ℂ) * d + t * (σ * ζ₁)‖ ^ 2 -
          ‖w + ((σ / 2 : ℝ) : ℂ) * e + t * (σ * ζ₂)‖ ^ 2| ≤ 62 / 10 * η ∧
        3 / 4 ≤ ‖z + ((σ / 2 : ℝ) : ℂ) * d + t * (σ * ζ₁)‖ +
          ‖w + ((σ / 2 : ℝ) : ℂ) * e + t * (σ * ζ₂)‖ ∧
        ‖z + ((σ / 2 : ℝ) : ℂ) * d + t * (σ * ζ₁)‖ +
          ‖w + ((σ / 2 : ℝ) : ℂ) * e + t * (σ * ζ₂)‖ ≤ 5 / 4) ∧
      (∀ k ≤ m, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ t ∈ Icc (0 : ℝ) 1,
        |‖gz k + ((σ / 2 : ℝ) : ℂ) * d' + t * (gz (k + 1) - gz k)‖ ^ 2 -
          ‖gw k + ((σ / 2 : ℝ) : ℂ) * e' + t * (gw (k + 1) - gw k)‖ ^ 2| ≤ 62 / 10 * η ∧
        3 / 4 ≤ ‖gz k + ((σ / 2 : ℝ) : ℂ) * d' + t * (gz (k + 1) - gz k)‖ +
          ‖gw k + ((σ / 2 : ℝ) : ℂ) * e' + t * (gw (k + 1) - gw k)‖ ∧
        ‖gz k + ((σ / 2 : ℝ) : ℂ) * d' + t * (gz (k + 1) - gz k)‖ +
          ‖gw k + ((σ / 2 : ℝ) : ℂ) * e' + t * (gw (k + 1) - gw k)‖ ≤ 5 / 4) ∧
      ∑ k ∈ Finset.range (m + 1), (‖gz (k + 1) - gz k‖ + ‖gw (k + 1) - gw k‖) ≤
        37 / 100 * η + L ∧
      L * √(‖d'‖ ^ 2 + ‖e'‖ ^ 2) ≤ 42 * η := by
  have hm0 : 0 < (m : ℝ) := by
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_nonpos_of_nonneg_of_nonpos hη.le hcon
    linarith
  obtain ⟨hs1, hs2, hss, -⟩ := add_le_of_sq_add_sq_eq hη hζ
  obtain ⟨⟨-, -, ha', hb'⟩, -, hz1, hz2, hw1, hw2⟩ := sizes_of_balanced hd' he' hMz hMw hD hD'
  obtain ⟨z₁, w₁, θ, φ, hz₁, hw₁, hz₁z, hw₁w, hθ, hφ, hre, hslX, hslY, hpath, hL⟩ :=
    exists_radial_rotations hη hd' he' hMz hMw hF hSz hD hζ hD' hab
  obtain ⟨hρz1, hρz2, -⟩ := abs_sub_le_of_sq_eq (norm_nonneg z₁) (norm_nonneg z₁)
    (norm_nonneg d') (norm_nonneg d') ha' ha' hz₁ hz₁
  obtain ⟨hρw1, hρw2, -⟩ := abs_sub_le_of_sq_eq (norm_nonneg w₁) (norm_nonneg w₁)
    (norm_nonneg e') (norm_nonneg e') hb' hb' hw₁ hw₁
  have hη2 : η ^ 2 ≤ η / 100 := by
    rw [sq]
    have := mul_le_mul_of_nonneg_left hη' hη.le
    linarith
  -- the nodes of the path of the centre
  obtain ⟨gz, gz0, gzs⟩ : ∃ gz : ℕ → ℂ, gz 0 = z ∧ ∀ k, gz (k + 1) =
      z₁ * Complex.exp ((((k : ℝ) / m * θ : ℝ) : ℂ) * Complex.I) :=
    ⟨fun k => match k with
      | 0 => z
      | k + 1 => z₁ * Complex.exp ((((k : ℝ) / m * θ : ℝ) : ℂ) * Complex.I), rfl, fun _ => rfl⟩
  obtain ⟨gw, gw0, gws⟩ : ∃ gw : ℕ → ℂ, gw 0 = w ∧ ∀ k, gw (k + 1) =
      w₁ * Complex.exp ((((k : ℝ) / m * φ : ℝ) : ℂ) * Complex.I) :=
    ⟨fun k => match k with
      | 0 => w
      | k + 1 => w₁ * Complex.exp ((((k : ℝ) / m * φ : ℝ) : ℂ) * Complex.I), rfl, fun _ => rfl⟩
  have gzn : ∀ k, ‖gz (k + 1)‖ = ‖z₁‖ := fun k => by
    rw [gzs, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have gwn : ∀ k, ‖gw (k + 1)‖ = ‖w₁‖ := fun k => by
    rw [gws, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have gzX : ∀ k, gz (k + 1) * conj d' =
      z₁ * conj d' * Complex.exp ((((k : ℝ) / m * θ : ℝ) : ℂ) * Complex.I) := fun k => by
    rw [gzs]
    ring
  have gwY : ∀ k, gw (k + 1) * conj e' =
      w₁ * conj e' * Complex.exp ((((k : ℝ) / m * φ : ℝ) : ℂ) * Complex.I) := fun k => by
    rw [gws]
    ring
  have gz1 : gz (0 + 1) = z₁ := by
    rw [gzs]
    simp
  have gw1 : gw (0 + 1) = w₁ := by
    rw [gws]
    simp
  have gzm : gz (m + 1) * conj d' = z₁ * conj d' * Complex.exp (θ * Complex.I) := by
    rw [gzX, div_self hm0.ne', one_mul]
  have gwm : gw (m + 1) * conj e' = w₁ * conj e' * Complex.exp (φ * Complex.I) := by
    rw [gwY, div_self hm0.ne', one_mul]
  have hnX : ‖z₁ * conj d' * Complex.exp (θ * Complex.I)‖ = ‖z₁ * conj d'‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnY : ‖w₁ * conj e' * Complex.exp (φ * Complex.I)‖ = ‖w₁ * conj e'‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  -- `|z|² - |w|²` at the nodes, for both data
  have hQ : ∀ k ≤ m + 1, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      |‖gz k + ((σ / 2 : ℝ) : ℂ) * d'‖ ^ 2 - ‖gw k + ((σ / 2 : ℝ) : ℂ) * e'‖ ^ 2| ≤
        6187 / 1000 * η := fun k hk σ hσ => by
    rcases k with _ | k
    · rw [gz0, gw0]
      exact (abs_sq_sub_sq_after_increment hσ hη hd' he' hMz hMw hF hD hζ hD').trans
        (by linarith)
    · have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
      have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
      rw [sq_norm_add_sub_sq_norm_add _ _ _ _ hσ2, gzn, gwn, hz₁, hw₁]
      have e1 : (1 - ‖d'‖ ^ 2) / 4 - (1 - ‖e'‖ ^ 2) / 4 + (‖d'‖ ^ 2 - ‖e'‖ ^ 2) / 4 = 0 := by
        ring
      rw [e1, zero_add, abs_mul, hσa, one_mul, gzX, gwY]
      have ht : (k : ℝ) / m ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hm0).2 (by exact_mod_cast (by omega : k ≤ m))⟩
      exact hpath _ ht
  -- the moduli of the centre at the nodes
  have hgzn : ∀ k, 484 / 1000 ≤ ‖gz k‖ ∧ ‖gz k‖ ≤ 1 / 2 := fun k => by
    rcases k with _ | k
    · rw [gz0]
      exact ⟨hz1, hz2⟩
    · rw [gzn]
      exact ⟨hρz1, hρz2⟩
  have hgwn : ∀ k, 484 / 1000 ≤ ‖gw k‖ ∧ ‖gw k‖ ≤ 1 / 2 := fun k => by
    rcases k with _ | k
    · rw [gw0]
      exact ⟨hw1, hw2⟩
    · rw [gwn]
      exact ⟨hρw1, hρw2⟩
  -- the increments
  have hincz : ∀ k, ‖gz (k + 1 + 1) - gz (k + 1)‖ ≤ ‖z₁‖ * |θ| / m := fun k => by
    rw [gzs, gzs]
    exact norm_arc_node_sub_le z₁ θ hm0 k
  have hincw : ∀ k, ‖gw (k + 1 + 1) - gw (k + 1)‖ ≤ ‖w₁‖ * |φ| / m := fun k => by
    rw [gws, gws]
    exact norm_arc_node_sub_le w₁ φ hm0 k
  have hincz' : ∀ k, ‖gz (k + 1) - gz k‖ ≤ 2 / 5 * η := fun k => by
    rcases k with _ | k
    · rw [gz1, gz0]
      linarith
    · exact (hincz k).trans (arc_chord_le hm hη hρz2 hθ)
  have hincw' : ∀ k, ‖gw (k + 1) - gw k‖ ≤ 2 / 5 * η := fun k => by
    rcases k with _ | k
    · rw [gw1, gw0]
      linarith
    · exact (hincw k).trans (arc_chord_le hm hη hρw2 hφ)
  refine ⟨gz, gw, ‖z₁‖ * |θ| + ‖w₁‖ * |φ|, gz0, gw0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hL⟩
  · rw [gzn, hz₁]
  · rw [gwn, hw₁]
  · rw [gzm, gwm]
    exact hre
  · rw [gzm, gwm, hnX, hnY]
    exact hslX
  · rw [gzm, gwm, hnX, hnY]
    exact hslY
  · exact fun σ hσ t ht =>
      near_increment_segment hσ ht hη hη' hd' he' hMz hMw hF hD hζ hD'
  · -- the common segments
    intro k hk σ hσ t ht
    have e1 : gz k + ((σ / 2 : ℝ) : ℂ) * d' + (gz (k + 1) - gz k) =
        gz (k + 1) + ((σ / 2 : ℝ) : ℂ) * d' := by ring
    have e2 : gw k + ((σ / 2 : ℝ) : ℂ) * e' + (gw (k + 1) - gw k) =
        gw (k + 1) + ((σ / 2 : ℝ) : ℂ) * e' := by ring
    have h0 := hQ k (by omega) σ hσ
    have h1 : |‖gz k + ((σ / 2 : ℝ) : ℂ) * d' + (gz (k + 1) - gz k)‖ ^ 2 -
        ‖gw k + ((σ / 2 : ℝ) : ℂ) * e' + (gw (k + 1) - gw k)‖ ^ 2| ≤ 6187 / 1000 * η := by
      rw [e1, e2]
      exact hQ (k + 1) (by omega) σ hσ
    have i1 := hincz' k
    have i2 := hincw' k
    have hc : ‖gz (k + 1) - gz k‖ ^ 2 + ‖gw (k + 1) - gw k‖ ^ 2 ≤ 8 / 25 * η ^ 2 := by
      have j1 := sq_le_of_le_two_fifths (norm_nonneg _) i1
      have j2 := sq_le_of_le_two_fifths (norm_nonneg _) i2
      linarith
    have hℓ : ‖gz (k + 1) - gz k‖ + ‖gw (k + 1) - gw k‖ ≤ 4 / 5 * η := by linarith
    obtain ⟨hlo, hhi⟩ := norm_add_norm_mem hσ (hgzn k).1 (hgzn k).2 (hgwn k).1 (hgwn k).2 hD'
    obtain ⟨r1, r2, r3⟩ := near_segment ht h0 h1 hc hℓ hlo hhi
    exact ⟨r1.trans (by linarith), by linarith, by linarith⟩
  · -- the length
    rw [Finset.sum_range_succ']
    have hf0 : ‖gz (0 + 1) - gz 0‖ + ‖gw (0 + 1) - gw 0‖ ≤ 37 / 100 * η := by
      rw [gz1, gw1, gz0, gw0]
      linarith
    have hsum : ∑ k ∈ Finset.range m, (‖gz (k + 1 + 1) - gz (k + 1)‖ +
        ‖gw (k + 1 + 1) - gw (k + 1)‖) ≤ ‖z₁‖ * |θ| + ‖w₁‖ * |φ| := by
      calc ∑ k ∈ Finset.range m, (‖gz (k + 1 + 1) - gz (k + 1)‖ +
            ‖gw (k + 1 + 1) - gw (k + 1)‖)
          ≤ ∑ _k ∈ Finset.range m, (‖z₁‖ * |θ| / m + ‖w₁‖ * |φ| / m) :=
            Finset.sum_le_sum fun k _ => add_le_add (hincz k) (hincw k)
        _ = ‖z₁‖ * |θ| + ‖w₁‖ * |φ| := by
            have hm0' : (m : ℝ) ≠ 0 := hm0.ne'
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp
    linarith

/-- The common path. Two data `(z ± d/2, w ± e/2)` form a balanced pair with the side
conditions, `|d|² + |e|² ≤ 1/16`. One datum is moved by `ζ = (ζ₁, ζ₂)` and the other by `-ζ`,
`|ζ₁|² + |ζ₂|² = η²`, so that the difference becomes `(d', e') = (d, e) + 2 ζ`, again with
`|d'|² + |e'|² ≤ 1/16`. Then there is a polygonal path `(gz k, gw k)`, `k = 0, …, m + 1`, of
the centre, starting at `(z, w)` (for any `m ≥ 4 / η`), such that

* at its end the pair with difference `(d', e')` is balanced and has the side conditions;
* on the segment of the change of the difference and on all segments of the path both data
  satisfy `||z|² - |w|²| ≤ 6.2 η` and `3/4 ≤ |z| + |w| ≤ 5/4`, i.e. they are matrices with
  second singular value at most `(124/15) η` and first singular value in `[3/4, 5/4]`;
* the length of the path (sum over the segments of the moduli of the two components) is at
  most `0.37 η + L` with `L (|d'|² + |e'|²)^{1/2} ≤ 42 η`.
-/
theorem exists_common_path {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 100) {m : ℕ}
    (hm : 4 ≤ η * m) {z w d e ζ₁ ζ₂ d' e' : ℂ} (hd' : d' = d + 2 * ζ₁) (he' : e' = e + 2 * ζ₂)
    (hMz : ‖z‖ ^ 2 = (1 - ‖d‖ ^ 2) / 4) (hMw : ‖w‖ ^ 2 = (1 - ‖e‖ ^ 2) / 4)
    (hF : (z * conj d).re = (w * conj e).re)
    (hSz : (2 * ‖z * conj d‖ - ‖w * conj e‖) * |(z * conj d).re| ≤
      ‖z * conj d‖ * |(z * conj d).im|)
    (hSw : (2 * ‖w * conj e‖ - ‖z * conj d‖) * |(w * conj e).re| ≤
      ‖w * conj e‖ * |(w * conj e).im|)
    (hD : ‖d‖ ^ 2 + ‖e‖ ^ 2 ≤ 1 / 16) (hζ : ‖ζ₁‖ ^ 2 + ‖ζ₂‖ ^ 2 = η ^ 2)
    (hD' : ‖d'‖ ^ 2 + ‖e'‖ ^ 2 ≤ 1 / 16) :
    ∃ (gz gw : ℕ → ℂ) (L : ℝ), gz 0 = z ∧ gw 0 = w ∧
      ‖gz (m + 1)‖ ^ 2 = (1 - ‖d'‖ ^ 2) / 4 ∧ ‖gw (m + 1)‖ ^ 2 = (1 - ‖e'‖ ^ 2) / 4 ∧
      (gz (m + 1) * conj d').re = (gw (m + 1) * conj e').re ∧
      (2 * ‖gz (m + 1) * conj d'‖ - ‖gw (m + 1) * conj e'‖) * |(gz (m + 1) * conj d').re| ≤
        ‖gz (m + 1) * conj d'‖ * |(gz (m + 1) * conj d').im| ∧
      (2 * ‖gw (m + 1) * conj e'‖ - ‖gz (m + 1) * conj d'‖) * |(gw (m + 1) * conj e').re| ≤
        ‖gw (m + 1) * conj e'‖ * |(gw (m + 1) * conj e').im| ∧
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ t ∈ Icc (0 : ℝ) 1,
        |‖z + ((σ / 2 : ℝ) : ℂ) * d + t * (σ * ζ₁)‖ ^ 2 -
          ‖w + ((σ / 2 : ℝ) : ℂ) * e + t * (σ * ζ₂)‖ ^ 2| ≤ 62 / 10 * η ∧
        3 / 4 ≤ ‖z + ((σ / 2 : ℝ) : ℂ) * d + t * (σ * ζ₁)‖ +
          ‖w + ((σ / 2 : ℝ) : ℂ) * e + t * (σ * ζ₂)‖ ∧
        ‖z + ((σ / 2 : ℝ) : ℂ) * d + t * (σ * ζ₁)‖ +
          ‖w + ((σ / 2 : ℝ) : ℂ) * e + t * (σ * ζ₂)‖ ≤ 5 / 4) ∧
      (∀ k ≤ m, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ t ∈ Icc (0 : ℝ) 1,
        |‖gz k + ((σ / 2 : ℝ) : ℂ) * d' + t * (gz (k + 1) - gz k)‖ ^ 2 -
          ‖gw k + ((σ / 2 : ℝ) : ℂ) * e' + t * (gw (k + 1) - gw k)‖ ^ 2| ≤ 62 / 10 * η ∧
        3 / 4 ≤ ‖gz k + ((σ / 2 : ℝ) : ℂ) * d' + t * (gz (k + 1) - gz k)‖ +
          ‖gw k + ((σ / 2 : ℝ) : ℂ) * e' + t * (gw (k + 1) - gw k)‖ ∧
        ‖gz k + ((σ / 2 : ℝ) : ℂ) * d' + t * (gz (k + 1) - gz k)‖ +
          ‖gw k + ((σ / 2 : ℝ) : ℂ) * e' + t * (gw (k + 1) - gw k)‖ ≤ 5 / 4) ∧
      ∑ k ∈ Finset.range (m + 1), (‖gz (k + 1) - gz k‖ + ‖gw (k + 1) - gw k‖) ≤
        37 / 100 * η + L ∧
      L * √(‖d'‖ ^ 2 + ‖e'‖ ^ 2) ≤ 42 * η := by
  rcases le_total ‖d'‖ ‖e'‖ with hab | hab
  · exact exists_common_path_of_le hη hη' hm hd' he' hMz hMw hF hSz hD hζ hD' hab
  · obtain ⟨gw, gz, L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      exists_common_path_of_le hη hη' hm he' hd' hMw hMz hF.symm hSw
        ((add_comm _ _).trans_le hD) ((add_comm _ _).trans hζ) ((add_comm _ _).trans_le hD') hab
    refine ⟨gz, gw, L, h2, h1, h4, h3, h5.symm, h7, h6, fun σ hσ t ht => ?_,
      fun k hk σ hσ t ht => ?_, ?_, ?_⟩
    · obtain ⟨r1, r2, r3⟩ := h8 σ hσ t ht
      exact ⟨(abs_sub_comm _ _).trans_le r1, r2.trans_eq (add_comm _ _),
        (add_comm _ _).trans_le r3⟩
    · obtain ⟨r1, r2, r3⟩ := h9 k hk σ hσ t ht
      exact ⟨(abs_sub_comm _ _).trans_le r1, r2.trans_eq (add_comm _ _),
        (add_comm _ _).trans_le r3⟩
    · exact (Finset.sum_congr rfl fun k _ => add_comm _ _).trans_le h10
    · rw [add_comm]
      exact h11

/-- The hypotheses of `exists_common_path` can hold with a difference that is not zero: the
centre `(42 i / 85, 42 i / 85)` with difference `(13/85, 13/85)` (a balanced pair: both
`z conj d` and `w conj e` are `546 i / 7225`), and the increment `(1/100, 0)`. -/
example : ∃ gz gw : ℕ → ℂ, gz 0 = ⟨0, 42 / 85⟩ ∧ gw 0 = ⟨0, 42 / 85⟩ ∧
    (gz 401 * conj (⟨147 / 850, 0⟩ : ℂ)).re = (gw 401 * conj (⟨13 / 85, 0⟩ : ℂ)).re := by
  have hre : ((⟨0, 42 / 85⟩ : ℂ) * conj (⟨13 / 85, 0⟩ : ℂ)).re = 0 := by simp
  have hS : (2 * ‖(⟨0, 42 / 85⟩ : ℂ) * conj (⟨13 / 85, 0⟩ : ℂ)‖ -
      ‖(⟨0, 42 / 85⟩ : ℂ) * conj (⟨13 / 85, 0⟩ : ℂ)‖) *
        |((⟨0, 42 / 85⟩ : ℂ) * conj (⟨13 / 85, 0⟩ : ℂ)).re| ≤
      ‖(⟨0, 42 / 85⟩ : ℂ) * conj (⟨13 / 85, 0⟩ : ℂ)‖ *
        |((⟨0, 42 / 85⟩ : ℂ) * conj (⟨13 / 85, 0⟩ : ℂ)).im| := by
    rw [hre, abs_zero, mul_zero]
    positivity
  obtain ⟨gz, gw, L, h1, h2, -, -, h5, -⟩ := exists_common_path (η := 1 / 100) (by norm_num)
    le_rfl (m := 400) (by norm_num) (z := (⟨0, 42 / 85⟩ : ℂ)) (w := (⟨0, 42 / 85⟩ : ℂ))
    (d := (⟨13 / 85, 0⟩ : ℂ)) (e := (⟨13 / 85, 0⟩ : ℂ)) (ζ₁ := (⟨1 / 100, 0⟩ : ℂ)) (ζ₂ := 0)
    (d' := (⟨147 / 850, 0⟩ : ℂ)) (e' := (⟨13 / 85, 0⟩ : ℂ))
    (by norm_num [Complex.ext_iff]) (by simp)
    (by norm_num [Complex.sq_norm, Complex.normSq_mk])
    (by norm_num [Complex.sq_norm, Complex.normSq_mk]) rfl hS hS
    (by norm_num [Complex.sq_norm, Complex.normSq_mk])
    (by norm_num [Complex.sq_norm, Complex.normSq_mk])
    (by norm_num [Complex.sq_norm, Complex.normSq_mk])
  exact ⟨gz, gw, h1, h2, h5⟩

/-- The hypotheses of `exists_steered_re` can hold with a shift that is needed: the point
`(3/5, 4/5)` of the unit circle fails `2 |x| ≤ y` and satisfies it after the shift `2/5`. -/
example : ∃ P q : ℝ, 0 ≤ q ∧ P ^ 2 + q ^ 2 = (1 : ℝ) ^ 2 ∧ 2 * |P| ≤ 1 * q := by
  obtain ⟨P, q, h1, h2, -, -, h5, -⟩ := exists_steered_re (x₁ := 3 / 5) (u := 4 / 5) (A := 1)
    (c := 2) (τ := 2 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  exact ⟨P, q, h1, h2, h5⟩

/-- The hypotheses of `exists_steering_amount` can hold with perturbation sizes that are not
zero: `X = X' = i`, `Y = Y' = 2`, `δ = δ' = 1/10`, `E = 1/2`. -/
example : ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ ‖(⟨0, 1⟩ : ℂ)‖ := by
  have hre : (⟨0, 1⟩ : ℂ).re = 0 := rfl
  obtain ⟨τ, h1, -, h3, -⟩ := exists_steering_amount (X := (⟨0, 1⟩ : ℂ)) (X' := (⟨0, 1⟩ : ℂ))
    (Y := (⟨2, 0⟩ : ℂ)) (Y' := (⟨2, 0⟩ : ℂ)) (δ := 1 / 10) (δ' := 1 / 10) (E := 1 / 2)
    (by norm_num) (by norm_num)
    (le_of_sq_le_sq (by norm_num [Complex.sq_norm, Complex.normSq_mk]) (norm_nonneg _))
    (by norm_num) (by norm_num)
    (by
      rw [hre, abs_zero, mul_zero]
      positivity)
  exact ⟨τ, h1, h3⟩

/-- The hypotheses of `exists_rotations_balanced` can hold with real parts that differ:
`X = i` and `Y = 2` are turned to a common real part. -/
example : ∃ θ φ : ℝ, ((⟨0, 1⟩ : ℂ) * Complex.exp (θ * Complex.I)).re =
    ((⟨2, 0⟩ : ℂ) * Complex.exp (φ * Complex.I)).re := by
  have hre : (⟨0, 1⟩ : ℂ).re = 0 := rfl
  obtain ⟨θ, φ, -, -, h3, -⟩ := exists_rotations_balanced (X := (⟨0, 1⟩ : ℂ))
    (Y := (⟨2, 0⟩ : ℂ)) (τ := 1 / 10)
    (le_of_sq_le_sq (by norm_num [Complex.sq_norm, Complex.normSq_mk]) (norm_nonneg _))
    (by norm_num)
    (by
      rw [hre, abs_zero, mul_zero]
      positivity)
  exact ⟨θ, φ, h3⟩

/-- The hypotheses of `slope_of_slope_of_le` can hold with equality in the conclusion:
`A = B = 1`, a point at `45°`. -/
example : (2 * (1 : ℝ) - 1) * |√2 / 2| ≤ 1 * (√2 / 2) := by
  have h : (√2 / 2) ^ 2 + (√2 / 2) ^ 2 = (1 : ℝ) ^ 2 := by
    rw [div_pow, sq_sqrt (by norm_num)]
    norm_num
  exact slope_of_slope_of_le (A := 1) (B := 1) (P := √2 / 2) (u := √2 / 2) (v := √2 / 2)
    zero_le_one le_rfl (by positivity) h h
    (by rw [abs_of_nonneg (by positivity)]; norm_num)

end LeanDLRA.BalancedPairContinuation
