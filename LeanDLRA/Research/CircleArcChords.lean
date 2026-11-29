import LeanDLRA.Research.AntipodalStateGrowth

/-!
# Turning a complex number to a prescribed real part, and the chords of the arc

For a complex number `X` and a real number `p` with `|p| ≤ ‖X‖` there is an angle `θ` with
`|θ| ≤ π` such that `X e^{iθ}` has real part `p` and lies on the same side of the real axis as
`X` (`θ = 0` for `X = 0`); along the arc `t ↦ X e^{itθ}`, `0 ≤ t ≤ 1`, the real part stays
between `Re X` and `p`
(`exists_rotation_re`). The angle is `± (arccos (p / ‖X‖) - arccos (Re X / ‖X‖))`, and the
statement is the monotonicity of the cosine on `[0, π]`.

The angle is bounded by the chord: `|θ| ‖X‖ ≤ (π / 2) ‖X e^{iθ} - X‖` for `|θ| ≤ π`
(`abs_mul_norm_le_norm_mul_exp_sub`, Jordan's inequality `sin x ≥ 2 x / π` on `[0, π/2]`). The
same bound restricted to shorter arcs has a smaller factor: `1.1108` for a chord of at most a
quarter turn (`abs_mul_norm_le_of_sq_norm_le`; the best factor is `π / (2 √2)`) and `1.2752` for
at most three eighths of a turn (`abs_mul_norm_le_of_sq_norm_le_add`). Two points of
the arc are at distance at most `‖X‖` times the difference of their angles
(`norm_mul_exp_sub_mul_exp_le`).

These are the tools for the common continuation of two data in
`LeanDLRA/Research/BalancedPairContinuation.lean`: there a component of a `2 × 2` matrix in the
coordinates `z, w ∈ ℂ` is turned about the origin, and the arc is replaced by chords.
-/

open Real Set

namespace LeanDLRA.CircleArcChords

/-- Two points of a circle around the origin are at distance at most the radius times the
difference of their angles. -/
theorem norm_mul_exp_sub_mul_exp_le (c : ℂ) (α β : ℝ) :
    ‖c * Complex.exp (α * Complex.I) - c * Complex.exp (β * Complex.I)‖ ≤ ‖c‖ * |α - β| := by
  have h : c * Complex.exp (α * Complex.I) - c * Complex.exp (β * Complex.I) =
      c * Complex.exp (β * Complex.I) * (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
    congr 3
    push_cast
    ring
  rw [h, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2 := norm_exp_I_mul_ofReal_sub_one_le (x := α - β)
  rw [Real.norm_eq_abs] at h2
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg c)

/-- Jordan's inequality for a chord: for `|θ| ≤ π` the arc `|θ| ‖X‖` is at most `π / 2` times
the chord `‖X e^{iθ} - X‖`. -/
theorem abs_mul_norm_le_norm_mul_exp_sub (X : ℂ) {θ : ℝ} (hθ : |θ| ≤ π) :
    |θ| * ‖X‖ ≤ π / 2 * ‖X * Complex.exp (θ * Complex.I) - X‖ := by
  have h : X * Complex.exp (θ * Complex.I) - X = X * (Complex.exp (Complex.I * (θ : ℂ)) - 1) := by
    rw [mul_sub, mul_one, mul_comm Complex.I]
  have h2 : |θ / 2| ≤ π := by
    rw [abs_div, abs_two]
    linarith [abs_nonneg θ]
  have h3 : 2 / π * (|θ| / 2) ≤ sin (|θ| / 2) :=
    mul_le_sin (by positivity) (by linarith)
  have h4 : |sin (θ / 2)| = sin (|θ| / 2) := by
    rw [abs_sin_eq_sin_abs_of_abs_le_pi h2, abs_div, abs_two]
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_ofNat,
    Real.norm_eq_abs, h4]
  have h5 : |θ| ≤ π / 2 * (2 * sin (|θ| / 2)) := by
    have : π / 2 * (2 * (2 / π * (|θ| / 2))) = |θ| := by
      field_simp
    nlinarith [pi_pos]
  calc |θ| * ‖X‖ ≤ π / 2 * (2 * sin (|θ| / 2)) * ‖X‖ :=
        mul_le_mul_of_nonneg_right h5 (norm_nonneg X)
    _ = π / 2 * (‖X‖ * (2 * sin (|θ| / 2))) := by ring

/-- The chord `‖X e^{iθ} - X‖` is `2 ‖X‖ sin (|θ| / 2)` for `|θ| ≤ π`. -/
theorem norm_mul_exp_sub_eq (X : ℂ) {θ : ℝ} (hθ : |θ| ≤ π) :
    ‖X * Complex.exp (θ * Complex.I) - X‖ = ‖X‖ * (2 * sin (|θ| / 2)) := by
  have h : X * Complex.exp (θ * Complex.I) - X = X * (Complex.exp (Complex.I * (θ : ℂ)) - 1) := by
    rw [mul_sub, mul_one, mul_comm Complex.I]
  have h2 : |θ / 2| ≤ π := by
    rw [abs_div, abs_two]
    linarith [abs_nonneg θ]
  have h4 : |sin (θ / 2)| = sin (|θ| / 2) := by
    rw [abs_sin_eq_sin_abs_of_abs_le_pi h2, abs_div, abs_two]
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_ofNat,
    Real.norm_eq_abs, h4]

/-- On `[0, π/4]` the sine is at least `0.9003 x` (concavity of the sine). -/
theorem mul_le_sin_of_le_pi_div_four {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) :
    9003 / 10000 * x ≤ sin x := by
  have hπ := pi_pos
  have hπ4 : π ≤ 31416 / 10000 := by linarith [pi_lt_d4]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = x / (π / 4) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    positivity
  have ht1 : t ≤ 1 := by
    rw [ht]
    exact (div_le_one (by positivity)).2 h1
  have hx : t * (π / 4) = x := by
    rw [ht]
    field_simp
  have h := strictConcaveOn_sin_Icc.concaveOn.2 (⟨le_rfl, hπ.le⟩ : (0 : ℝ) ∈ Icc 0 π)
    (⟨by positivity, by linarith⟩ : π / 4 ∈ Icc 0 π) (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add] at h
  rw [hx, sin_pi_div_four] at h
  have hs : (14142 : ℝ) / 10000 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have ht' : 10000 / 7854 * x ≤ t := by
    rw [ht, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hπ4 h0]
  have h3 : 10000 / 7854 * x * (7071 / 10000) ≤ t * (√2 / 2) :=
    mul_le_mul ht' (by linarith) (by norm_num) ht0
  linarith

/-- Jordan's inequality restricted to a chord of at most a quarter turn: if
`‖X e^{iθ} - X‖² ≤ 2 ‖X‖²` and `|θ| ≤ π`, the arc `|θ| ‖X‖` is at most `1.1108` times the
chord. -/
theorem abs_mul_norm_le_of_sq_norm_le (X : ℂ) {θ : ℝ} (hθ : |θ| ≤ π)
    (h : ‖X * Complex.exp (θ * Complex.I) - X‖ ^ 2 ≤ 2 * ‖X‖ ^ 2) :
    |θ| * ‖X‖ ≤ 11108 / 10000 * ‖X * Complex.exp (θ * Complex.I) - X‖ := by
  rw [norm_mul_exp_sub_eq X hθ] at h ⊢
  rcases (norm_nonneg X).eq_or_lt with hX | hX
  · rw [← hX]
    simp
  have h2 : (2 * sin (|θ| / 2)) ^ 2 ≤ 2 := by
    have h3 : ‖X‖ ^ 2 * (2 * sin (|θ| / 2)) ^ 2 ≤ ‖X‖ ^ 2 * 2 := by
      rw [← mul_pow]
      linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have h3 : |θ| / 2 ≤ π / 4 := by
    by_contra hcon
    rw [not_le] at hcon
    have h4 := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) hcon
    rw [sin_pi_div_four] at h4
    have h5 : (√2) ^ 2 = 2 := sq_sqrt (by norm_num)
    have a1 : 0 < 2 * sin (|θ| / 2) - √2 := by linarith
    have a2 : 0 < 2 * sin (|θ| / 2) + √2 := by linarith [sqrt_nonneg (2 : ℝ)]
    nlinarith [mul_pos a1 a2]
  have h5 := mul_le_sin_of_le_pi_div_four (by positivity) h3
  have h6 := mul_le_mul_of_nonneg_left h5 hX.le
  have h7 : 0 ≤ |θ| * ‖X‖ := by positivity
  linarith

/-- On `[0, 3π/8]` the sine is at least `0.7842 x` (concavity of the sine). -/
theorem mul_le_sin_of_le_three_pi_div_eight {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 3 * π / 8) :
    7842 / 10000 * x ≤ sin x := by
  have hπ := pi_pos
  have hπ4 : π ≤ 31416 / 10000 := by linarith [pi_lt_d4]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = x / (3 * π / 8) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    positivity
  have ht1 : t ≤ 1 := by
    rw [ht]
    exact (div_le_one (by positivity)).2 h1
  have hx : t * (3 * π / 8) = x := by
    rw [ht]
    field_simp
  have h := strictConcaveOn_sin_Icc.concaveOn.2 (⟨le_rfl, hπ.le⟩ : (0 : ℝ) ∈ Icc 0 π)
    (⟨by positivity, by linarith⟩ : 3 * π / 8 ∈ Icc 0 π) (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add] at h
  have e : sin (3 * π / 8) = cos (π / 8) := by
    rw [← cos_pi_div_two_sub]
    congr 1
    ring
  rw [hx, e, cos_pi_div_eight] at h
  have hs : (14142 : ℝ) / 10000 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have hs2 : (184774 : ℝ) / 100000 ≤ √(2 + √2) := by
    apply le_sqrt_of_sq_le
    have : ((184774 : ℝ) / 100000) ^ 2 ≤ 2 + 14142 / 10000 := by norm_num
    linarith
  have ht' : 10000 / 11781 * x ≤ t := by
    rw [ht, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hπ4 h0]
  have h3 : 10000 / 11781 * x * (92387 / 100000) ≤ t * (√(2 + √2) / 2) :=
    mul_le_mul ht' (by linarith) (by norm_num) ht0
  linarith

/-- Jordan's inequality restricted to a chord of at most three eighths of a turn: if
`‖X e^{iθ} - X‖² ≤ (2 + √2) ‖X‖²` and `|θ| ≤ π`, the arc `|θ| ‖X‖` is at most `1.2752` times
the chord. -/
theorem abs_mul_norm_le_of_sq_norm_le_add (X : ℂ) {θ : ℝ} (hθ : |θ| ≤ π)
    (h : ‖X * Complex.exp (θ * Complex.I) - X‖ ^ 2 ≤ (2 + √2) * ‖X‖ ^ 2) :
    |θ| * ‖X‖ ≤ 12752 / 10000 * ‖X * Complex.exp (θ * Complex.I) - X‖ := by
  rw [norm_mul_exp_sub_eq X hθ] at h ⊢
  rcases (norm_nonneg X).eq_or_lt with hX | hX
  · rw [← hX]
    simp
  have h2 : (2 * sin (|θ| / 2)) ^ 2 ≤ 2 + √2 := by
    have h3 : ‖X‖ ^ 2 * (2 * sin (|θ| / 2)) ^ 2 ≤ ‖X‖ ^ 2 * (2 + √2) := by
      rw [← mul_pow]
      linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have h3 : |θ| / 2 ≤ 3 * π / 8 := by
    by_contra hcon
    rw [not_le] at hcon
    have h4 := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) hcon
    have e : sin (3 * π / 8) = cos (π / 8) := by
      rw [← cos_pi_div_two_sub]
      congr 1
      ring
    rw [e, cos_pi_div_eight] at h4
    have h5 : (√(2 + √2)) ^ 2 = 2 + √2 := sq_sqrt (by positivity)
    have a1 : 0 < 2 * sin (|θ| / 2) - √(2 + √2) := by linarith
    have a2 : 0 < 2 * sin (|θ| / 2) + √(2 + √2) := by linarith [sqrt_nonneg (2 + √2)]
    nlinarith [mul_pos a1 a2]
  have h5 := mul_le_sin_of_le_three_pi_div_eight (by positivity) h3
  have h6 := mul_le_mul_of_nonneg_left h5 hX.le
  have h7 : 0 ≤ |θ| * ‖X‖ := by positivity
  linarith

/-- A complex number is its modulus times `e^{± i arccos (Re X / ‖X‖)}`, with the sign of its
imaginary part. -/
theorem eq_norm_mul_exp_arccos {X : ℂ} (hX : 0 < ‖X‖) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hsX : X.im = s * |X.im|) :
    X = (‖X‖ : ℂ) * Complex.exp ((s * arccos (X.re / ‖X‖) : ℝ) * Complex.I) := by
  have hA : ‖X‖ ^ 2 = X.re ^ 2 + X.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h1 : -1 ≤ X.re / ‖X‖ := by
    rw [le_div_iff₀ hX]
    nlinarith [abs_le.1 (Complex.abs_re_le_norm X)]
  have h2 : X.re / ‖X‖ ≤ 1 := by
    rw [div_le_iff₀ hX]
    nlinarith [abs_le.1 (Complex.abs_re_le_norm X)]
  have h3 : ‖X‖ * √(1 - (X.re / ‖X‖) ^ 2) = |X.im| := by
    have e : 1 - (X.re / ‖X‖) ^ 2 = X.im ^ 2 / ‖X‖ ^ 2 := by
      field_simp
      linarith
    rw [e, sqrt_div (sq_nonneg _), sqrt_sq_eq_abs, sqrt_sq hX.le]
    field_simp
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rcases hs with rfl | rfl
    · rw [one_mul, cos_arccos h1 h2]
      field_simp
    · rw [neg_one_mul, cos_neg, cos_arccos h1 h2]
      field_simp
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    rcases hs with rfl | rfl
    · rw [one_mul] at hsX
      rw [one_mul, sin_arccos, h3]
      exact hsX
    · rw [neg_one_mul] at hsX
      rw [neg_one_mul, sin_neg, sin_arccos, mul_neg, h3]
      exact hsX

/-- Turning to a prescribed real part. For `|p| ≤ ‖X‖` there is an angle `θ`, `|θ| ≤ π`, such
that `X e^{iθ}` has real part `p` and imaginary part `± √(‖X‖² - p²)` with the sign of `Im X`
(the sign `+` if `Im X = 0`), and the real part of `X e^{itθ}` lies between `Re X` and `p` for
`0 ≤ t ≤ 1`. For `X = 0` the angle is `0`. -/
theorem exists_rotation_re (X : ℂ) {p : ℝ} (hp : |p| ≤ ‖X‖) :
    ∃ θ : ℝ, |θ| ≤ π ∧ (X * Complex.exp (θ * Complex.I)).re = p ∧
      (X * Complex.exp (θ * Complex.I)).im =
        (if 0 ≤ X.im then 1 else -1) * √(‖X‖ ^ 2 - p ^ 2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (X * Complex.exp ((t * θ : ℝ) * Complex.I)).re ∈ uIcc X.re p) ∧
      (X = 0 → θ = 0) := by
  rcases (norm_nonneg X).eq_or_lt with hX | hX
  · have hX0 : X = 0 := norm_eq_zero.1 hX.symm
    have hp0 : p = 0 := by
      rw [← hX] at hp
      exact abs_eq_zero.1 (le_antisymm hp (abs_nonneg p))
    refine ⟨0, by simpa using pi_pos.le, by simp [hX0, hp0], by simp [hX0, hp0], fun t _ => ?_,
      fun _ => rfl⟩
    simp [hX0, hp0]
  set A := ‖X‖ with hA
  set s : ℝ := if 0 ≤ X.im then 1 else -1 with hs
  have hs1 : s = 1 ∨ s = -1 := by
    by_cases h : 0 ≤ X.im
    · left
      simp [hs, h]
    · right
      simp [hs, h]
  have hsX : X.im = s * |X.im| := by
    by_cases h : 0 ≤ X.im
    · simp [hs, h, abs_of_nonneg h]
    · simp [hs, h, abs_of_neg (not_le.1 h)]
  set φ₀ := arccos (X.re / A) with hφ₀
  set φ₁ := arccos (p / A) with hφ₁
  have hXe := eq_norm_mul_exp_arccos hX hs1 hsX
  have hp1 : -1 ≤ p / A := by
    rw [le_div_iff₀ hX]
    linarith [(abs_le.1 hp).1]
  have hp2 : p / A ≤ 1 := by
    rw [div_le_iff₀ hX]
    linarith [(abs_le.1 hp).2]
  have hx1 : -1 ≤ X.re / A := by
    rw [le_div_iff₀ hX]
    linarith [(abs_le.1 (Complex.abs_re_le_norm X)).1]
  have hx2 : X.re / A ≤ 1 := by
    rw [div_le_iff₀ hX]
    linarith [(abs_le.1 (Complex.abs_re_le_norm X)).2]
  have hc0 : A * cos φ₀ = X.re := by
    rw [hφ₀, cos_arccos hx1 hx2]
    field_simp
  have hc1 : A * cos φ₁ = p := by
    rw [hφ₁, cos_arccos hp1 hp2]
    field_simp
  -- the point of the arc with parameter `t`
  have hpt : ∀ t : ℝ, X * Complex.exp ((t * (s * (φ₁ - φ₀)) : ℝ) * Complex.I) =
      (A : ℂ) * Complex.exp ((s * (φ₀ + t * (φ₁ - φ₀)) : ℝ) * Complex.I) := by
    intro t
    nth_rewrite 1 [hXe]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hre : ∀ t : ℝ, (X * Complex.exp ((t * (s * (φ₁ - φ₀)) : ℝ) * Complex.I)).re =
      A * cos (φ₀ + t * (φ₁ - φ₀)) := by
    intro t
    rw [hpt t, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rcases hs1 with h | h
    · rw [h, one_mul]
    · rw [h, neg_one_mul, cos_neg]
  have h0π : 0 ≤ φ₀ ∧ φ₀ ≤ π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  have h1π : 0 ≤ φ₁ ∧ φ₁ ≤ π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  refine ⟨s * (φ₁ - φ₀), ?_, ?_, ?_, ?_, fun h0 => ?_⟩
  rotate_right
  · rw [h0, norm_zero] at hA
    exact absurd hA hX.ne'
  · have : |s| = 1 := by
      rcases hs1 with h | h <;> simp [h]
    rw [abs_mul, this, one_mul, abs_le]
    constructor <;> linarith [h0π.1, h0π.2, h1π.1, h1π.2]
  · have := hre 1
    rw [one_mul] at this
    rw [this, one_mul]
    have e : φ₀ + (φ₁ - φ₀) = φ₁ := by ring
    rw [e, hc1]
  · have := hpt 1
    rw [one_mul] at this
    rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, one_mul]
    have e : φ₀ + (φ₁ - φ₀) = φ₁ := by ring
    have h3 : A * √(1 - (p / A) ^ 2) = √(A ^ 2 - p ^ 2) := by
      have e2 : A ^ 2 - p ^ 2 = A ^ 2 * (1 - (p / A) ^ 2) := by
        field_simp
      rw [e2, sqrt_mul (sq_nonneg A), sqrt_sq hX.le]
    rw [e]
    rcases hs1 with h | h
    · rw [h, one_mul, one_mul, hφ₁, sin_arccos, h3]
    · rw [h, neg_one_mul, sin_neg, hφ₁, sin_arccos, mul_neg, h3]
      ring
  · intro t ht
    rw [hre t, ← hc0, ← hc1, mem_uIcc]
    rcases le_total φ₀ φ₁ with h | h
    · right
      have ha : φ₀ ≤ φ₀ + t * (φ₁ - φ₀) := by nlinarith [ht.1]
      have hb : φ₀ + t * (φ₁ - φ₀) ≤ φ₁ := by nlinarith [ht.2]
      exact ⟨mul_le_mul_of_nonneg_left
          (cos_le_cos_of_nonneg_of_le_pi (by linarith [h0π.1]) h1π.2 hb) hX.le,
        mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi h0π.1 (by linarith [h1π.2]) ha)
          hX.le⟩
    · left
      have ha : φ₁ ≤ φ₀ + t * (φ₁ - φ₀) := by nlinarith [ht.2]
      have hb : φ₀ + t * (φ₁ - φ₀) ≤ φ₀ := by nlinarith [ht.1]
      exact ⟨mul_le_mul_of_nonneg_left
          (cos_le_cos_of_nonneg_of_le_pi (by linarith [h1π.1]) h0π.2 hb) hX.le,
        mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi h1π.1 (by linarith [h0π.2]) ha)
          hX.le⟩

/-- The hypotheses of `exists_rotation_re` can hold with a rotation that is not trivial: `1`
is turned to the imaginary axis. -/
example : ∃ θ : ℝ, |θ| ≤ π ∧ ((1 : ℂ) * Complex.exp (θ * Complex.I)).re = 0 := by
  obtain ⟨θ, h1, h2, -, -, -⟩ := exists_rotation_re (1 : ℂ) (p := 0) (by simp)
  exact ⟨θ, h1, h2⟩

/-- The two bounds of the arc by a short chord can be applied to a quarter turn: `1` is turned
to `i`, the chord has squared length `2`, and the arc `π / 2` is at most `1.1108` and at most
`1.2752` times the chord. -/
example : |π / 2| * ‖(1 : ℂ)‖ ≤
      11108 / 10000 * ‖(1 : ℂ) * Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) - 1‖ ∧
    |π / 2| * ‖(1 : ℂ)‖ ≤
      12752 / 10000 * ‖(1 : ℂ) * Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) - 1‖ := by
  have hθ : |π / 2| ≤ π := by
    rw [abs_of_pos (by positivity)]
    linarith [pi_pos]
  have he : Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hsq : ‖(1 : ℂ) * Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 = 2 := by
    rw [he, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  refine ⟨abs_mul_norm_le_of_sq_norm_le 1 hθ ?_, abs_mul_norm_le_of_sq_norm_le_add 1 hθ ?_⟩
  · rw [hsq, norm_one]
    norm_num
  · rw [hsq, norm_one]
    linarith [sqrt_nonneg (2 : ℝ)]

end LeanDLRA.CircleArcChords
