import LeanDLRA.Research.RankStatePrice

/-!
# Two data with one state: growth of their distance by antipodal increments

A method that carries a state `Y : S` and sees the data only through increments is a map
`Φ : S → E → S` (`Φ Y Δ` is the state after the data moved by `Δ`); the state after several
increments is the composition. Two data with the same state that receive the same increments
keep the same state, and their difference does not change. If for a state `Y` there is an
increment `ζ` with `Φ Y ζ = Φ Y (-ζ)` (for a state with fewer continuous parameters than the
data this is the Borsuk–Ulam theorem), one datum can be moved by `ζ` and the other by `-ζ`: the
states agree again and the difference `D` of the data becomes `D + 2 ζ` or, with the two roles
exchanged, `D - 2 ζ`. By the parallelogram identity one of the two has
`‖D ± 2 ζ‖² ≥ ‖D‖² + 4 ‖ζ‖²`. Repeating this gives two data with the same state at distance at
least `2 η √J` after `J` rounds with `‖ζ‖ = η`; a method whose output is a function of the state
then has error at least `η √J` on one of them.

Between the rounds both data may be moved by a common increment `c` (to bring them back to a
set of admissible data). The main theorem carries a predicate `Good` on pairs of data and a
bound `κ` for the length of `c` as hypotheses on such a continuation.

The last part is a complete instance in the plane: the data are points of `ℂ` near the unit
circle, the state is a real number, and `Φ Y` is continuous. There the antipodal increment
exists by the intermediate value theorem and the continuation is explicit, so that for every
such method there are two data whose nodes lie on the unit circle or within `η` of it, with the
same state, common increments of total length at most `6 √J`, and distance at least
`min (2 η √J) (1 - 2 η)`. The data are sequences of nodes: the common increment between two
rounds is one jump, and nothing is said about the points between two nodes. This is the model
with a state of one parameter of the corresponding statement for `2 × 2` matrices and states of
rank one (three parameters, data near the matrices of rank one). That statement is
`RankOneStateGrowth.exists_runs_rankOne_state` in `LeanDLRA/Research/RankOneStateGrowth.lean`,
with the antipodal coincidence as a hypothesis and with polygonal data that are constrained at
every point of every segment.

Relation to the library: `LeanDLRA/Research/RankStatePrice.lean` has one family of data on which
one method, the projected equation of rank one, has the error `ε √(1 + t²)` although the data
stay within `ε` of the matrices of rank one (`RankStatePriceExample.dlra_error_eq_mul_sqrt`).
The statements of this file are about every method with a continuous state instead of one
method; they are stated for a general inner product space and proved completely in the plane
model only, and they use no declaration of that file.

## Main results

* `norm_sq_add_le_norm_add_sq_or_sub`: one of `D ± 2 ζ` has `‖D ± 2 ζ‖² ≥ ‖D‖² + 4 ‖ζ‖²`.
* `exists_antipodal_increment`: one round.
* `exists_runs_common_state`: the rounds, with a continuation between them.
* `exists_norm_eq_and_eq_neg`: a continuous real function on `ℂ` takes the same value at two
  antipodal points of every circle around `0`.
* `exists_common_increment_unit_circle`, `exists_runs_near_circle`: the instance in the plane.
-/

open scoped RealInnerProductSpace

namespace LeanDLRA.AntipodalStateGrowth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Type*}

/-- For vectors `D`, `ζ` one of `D + 2 ζ`, `D - 2 ζ` has squared norm at least
`‖D‖² + 4 ‖ζ‖²` (parallelogram identity). -/
theorem norm_sq_add_le_norm_add_sq_or_sub (D ζ : E) :
    ‖D‖ ^ 2 + 4 * ‖ζ‖ ^ 2 ≤ ‖D + (2 : ℝ) • ζ‖ ^ 2 ∨
      ‖D‖ ^ 2 + 4 * ‖ζ‖ ^ 2 ≤ ‖D - (2 : ℝ) • ζ‖ ^ 2 := by
  have h1 : ‖D + (2 : ℝ) • ζ‖ ^ 2 = ‖D‖ ^ 2 + 4 * ⟪D, ζ⟫ + 4 * ‖ζ‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_ofNat]
    ring
  have h2 : ‖D - (2 : ℝ) • ζ‖ ^ 2 = ‖D‖ ^ 2 - 4 * ⟪D, ζ⟫ + 4 * ‖ζ‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_ofNat]
    ring
  rcases le_total 0 ⟪D, ζ⟫ with h | h
  · left
    linarith
  · right
    linarith

/-- One round. If the state `Y` does not separate some increment `ζ` of norm `η` from `-ζ`,
then for two data `A`, `B` with this state there is such an increment for which the data
`A + ζ`, `B - ζ` (which have the same state again) satisfy
`‖(A + ζ) - (B - ζ)‖² ≥ ‖A - B‖² + 4 η²`. -/
theorem exists_antipodal_increment {Φ : S → E → S} {η : ℝ} {Y : S}
    (hY : ∃ ζ : E, ‖ζ‖ = η ∧ Φ Y ζ = Φ Y (-ζ)) (A B : E) :
    ∃ ζ : E, ‖ζ‖ = η ∧ Φ Y ζ = Φ Y (-ζ) ∧
      ‖A - B‖ ^ 2 + 4 * η ^ 2 ≤ ‖(A + ζ) - (B - ζ)‖ ^ 2 := by
  obtain ⟨ζ, hζ, hΦ⟩ := hY
  rcases norm_sq_add_le_norm_add_sq_or_sub (A - B) ζ with h | h
  · refine ⟨ζ, hζ, hΦ, ?_⟩
    have e : (A + ζ) - (B - ζ) = A - B + (2 : ℝ) • ζ := by
      rw [two_smul]
      abel
    rw [e, ← hζ]
    exact h
  · refine ⟨-ζ, by rw [norm_neg, hζ], by rw [neg_neg, hΦ], ?_⟩
    have e : (A + -ζ) - (B - -ζ) = A - B - (2 : ℝ) • ζ := by
      rw [two_smul]
      abel
    rw [e, ← hζ]
    exact h

/-- The rounds. Let every state fail to separate some increment of norm `η` from its negative,
and let a continuation be given: for a good pair `A`, `B` and an increment `ζ` of norm `η` with
`‖(A + ζ) - (B - ζ)‖ ≤ R` that enlarges the squared distance by `4 η²` there is a common
increment `c` of norm at most `κ ‖(A + ζ) - (B - ζ)‖` that makes the pair good again. Then
there are two data, with nodes `a j`, `a' j` and `b j`, `b' j`, that have the same states
`y j`, `y' j`: from `a j` to `a' j` the first moves by an increment of norm `η` and the second
by its negative, from `a' j` to `a (j + 1)` both move by the same increment; the squared
distance grows by at least `4 η²` per round; and a good pair stays good, with the bound for the
common increment, as long as the distance is at most `R`. -/
theorem exists_runs_common_state (Φ : S → E → S) {η R : ℝ} (κ : ℝ → ℝ) (Good : E → E → Prop)
    (hBU : ∀ Y : S, ∃ ζ : E, ‖ζ‖ = η ∧ Φ Y ζ = Φ Y (-ζ))
    (hcont : ∀ A B ζ : E, Good A B → ‖ζ‖ = η →
      ‖A - B‖ ^ 2 + 4 * η ^ 2 ≤ ‖(A + ζ) - (B - ζ)‖ ^ 2 → ‖(A + ζ) - (B - ζ)‖ ≤ R →
      ∃ c : E, Good (A + ζ + c) (B - ζ + c) ∧ ‖c‖ ≤ κ ‖(A + ζ) - (B - ζ)‖)
    (Y₀ : S) (A₀ B₀ : E) :
    ∃ (a a' b b' : ℕ → E) (y y' : ℕ → S), a 0 = A₀ ∧ b 0 = B₀ ∧ y 0 = Y₀ ∧
      ∀ j, ‖a' j - a j‖ = η ∧ b' j - b j = -(a' j - a j) ∧
        y' j = Φ (y j) (a' j - a j) ∧ y' j = Φ (y j) (b' j - b j) ∧
        a (j + 1) - a' j = b (j + 1) - b' j ∧ y (j + 1) = Φ (y' j) (a (j + 1) - a' j) ∧
        y (j + 1) = Φ (y' j) (b (j + 1) - b' j) ∧
        a (j + 1) - b (j + 1) = a j - b j + (2 : ℝ) • (a' j - a j) ∧
        ‖a j - b j‖ ^ 2 + 4 * η ^ 2 ≤ ‖a (j + 1) - b (j + 1)‖ ^ 2 ∧
        (Good (a j) (b j) → ‖a (j + 1) - b (j + 1)‖ ≤ R →
          Good (a (j + 1)) (b (j + 1)) ∧
            ‖a (j + 1) - a' j‖ ≤ κ ‖a (j + 1) - b (j + 1)‖) := by
  classical
  have hstep : ∀ x : S × E × E, ∃ ζc : E × E, ‖ζc.1‖ = η ∧ Φ x.1 ζc.1 = Φ x.1 (-ζc.1) ∧
      ‖x.2.1 - x.2.2‖ ^ 2 + 4 * η ^ 2 ≤ ‖(x.2.1 + ζc.1) - (x.2.2 - ζc.1)‖ ^ 2 ∧
      (Good x.2.1 x.2.2 → ‖(x.2.1 + ζc.1) - (x.2.2 - ζc.1)‖ ≤ R →
        Good (x.2.1 + ζc.1 + ζc.2) (x.2.2 - ζc.1 + ζc.2) ∧
          ‖ζc.2‖ ≤ κ ‖(x.2.1 + ζc.1) - (x.2.2 - ζc.1)‖) := by
    rintro ⟨Y, A, B⟩
    obtain ⟨ζ, hζ, hΦ, hg⟩ := exists_antipodal_increment (hBU Y) A B
    by_cases h : Good A B ∧ ‖(A + ζ) - (B - ζ)‖ ≤ R
    · obtain ⟨c, hc1, hc2⟩ := hcont A B ζ h.1 hζ hg h.2
      exact ⟨(ζ, c), hζ, hΦ, hg, fun _ _ => ⟨hc1, hc2⟩⟩
    · exact ⟨(ζ, 0), hζ, hΦ, hg, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose f hf using hstep
  let nxt : S × E × E → S × E × E := fun x =>
    (Φ (Φ x.1 (f x).1) (f x).2, x.2.1 + (f x).1 + (f x).2, x.2.2 - (f x).1 + (f x).2)
  let sq : ℕ → S × E × E := fun n => nxt^[n] (Y₀, A₀, B₀)
  have hsq : ∀ j, sq (j + 1) = nxt (sq j) := fun j => Function.iterate_succ_apply' nxt j _
  refine ⟨fun j => (sq j).2.1, fun j => (sq j).2.1 + (f (sq j)).1, fun j => (sq j).2.2,
    fun j => (sq j).2.2 - (f (sq j)).1, fun j => (sq j).1, fun j => Φ (sq j).1 (f (sq j)).1,
    rfl, rfl, rfl, fun j => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hf (sq j)
  have ea : (sq (j + 1)).2.1 = (sq j).2.1 + (f (sq j)).1 + (f (sq j)).2 := by rw [hsq]
  have eb : (sq (j + 1)).2.2 = (sq j).2.2 - (f (sq j)).1 + (f (sq j)).2 := by rw [hsq]
  have ey : (sq (j + 1)).1 = Φ (Φ (sq j).1 (f (sq j)).1) (f (sq j)).2 := by rw [hsq]
  have ed : (sq (j + 1)).2.1 - (sq (j + 1)).2.2 =
      ((sq j).2.1 + (f (sq j)).1) - ((sq j).2.2 - (f (sq j)).1) := by
    rw [ea, eb]
    abel
  have e1 : (sq j).2.1 + (f (sq j)).1 - (sq j).2.1 = (f (sq j)).1 := by abel
  have e2 : (sq j).2.2 - (f (sq j)).1 - (sq j).2.2 = -(f (sq j)).1 := by abel
  have e3 : (sq (j + 1)).2.1 - ((sq j).2.1 + (f (sq j)).1) = (f (sq j)).2 := by
    rw [ea]
    abel
  have e4 : (sq (j + 1)).2.2 - ((sq j).2.2 - (f (sq j)).1) = (f (sq j)).2 := by
    rw [eb]
    abel
  simp only [e1, e2, e3, e4, ed]
  refine ⟨h1, trivial, trivial, h2, trivial, ey, ey, ?_, h3, fun hG hR => ?_⟩
  · rw [two_smul]
    abel
  · obtain ⟨g1, g2⟩ := h4 hG hR
    rw [ea, eb]
    exact ⟨g1, g2⟩

/-- A continuous real function on `ℂ` takes the same value at two antipodal points of the
circle of radius `η` around `0` (the Borsuk–Ulam theorem in dimension one). -/
theorem exists_norm_eq_and_eq_neg {f : ℂ → ℝ} (hf : Continuous f) {η : ℝ} (hη : 0 ≤ η) :
    ∃ ζ : ℂ, ‖ζ‖ = η ∧ f ζ = f (-ζ) := by
  let p : ℝ → ℂ := fun θ => (η : ℂ) * Complex.exp (θ * Complex.I)
  have hp : Continuous p := by fun_prop
  have hpn : ∀ θ, ‖p θ‖ = η := fun θ => by
    simp only [p, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hη]
  have hpπ : p Real.pi = -p 0 := by
    simp only [p, Complex.exp_pi_mul_I, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    ring
  let g : ℝ → ℝ := fun θ => f (p θ) - f (-p θ)
  have hg : Continuous g := by fun_prop
  have hgπ : g Real.pi = -g 0 := by
    simp only [g, hpπ, neg_neg]
    ring
  have h0 : (0 : ℝ) ∈ Set.uIcc (g 0) (g Real.pi) := by
    rw [hgπ, Set.mem_uIcc]
    rcases le_total 0 (g 0) with h | h
    · right
      exact ⟨by linarith, h⟩
    · left
      exact ⟨h, by linarith⟩
  obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc hg.continuousOn h0
  exact ⟨p θ, hpn θ, by simpa [g, sub_eq_zero] using hθ⟩

/-- `∑_{j < n} 1 / √(j + 1) ≤ 2 √n`. -/
theorem sum_range_one_div_sqrt_le (n : ℕ) :
    ∑ j ∈ Finset.range n, 1 / Real.sqrt ((j : ℝ) + 1) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h3 : Real.sqrt ((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
    have h4 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
    have h5 : 1 / Real.sqrt ((n : ℝ) + 1) ≤
        2 * Real.sqrt ((n : ℝ) + 1) - 2 * Real.sqrt n := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n)]
    push_cast
    linarith

/-- A complex number `x + y i` with `x² + y² = 1` has norm one. -/
theorem norm_ofReal_add_ofReal_mul_I_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = 1 := by
  have h2 : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I, h]
  have h0 := norm_nonneg ((x : ℂ) + (y : ℂ) * Complex.I)
  refine le_antisymm ?_ ?_ <;> nlinarith

/-- The estimate behind the continuation in the plane: with `d₀ ≤ d ≤ d₀ + 2 η`, `2 η ≤ d ≤ 1`,
`α² + β² = 1 - d₀²/4`, `|α| d ≤ 2 η` and `t = √(1 - d²/4)`, the point `(α, |β|)` lies within
`6 η / d` of `(0, t)` in the sum of the coordinate distances. -/
theorem abs_add_abs_sub_abs_mul_le {d d₀ η α β t : ℝ} (hη : 0 < η) (hd2 : 2 * η ≤ d)
    (hd1 : d ≤ 1) (h0 : 0 ≤ d₀) (hdd : d₀ ≤ d) (htri : d ≤ d₀ + 2 * η)
    (hq : α ^ 2 + β ^ 2 = 1 - d₀ ^ 2 / 4) (hα : |α| * d ≤ 2 * η) (ht0 : 0 ≤ t)
    (ht2 : t ^ 2 = 1 - d ^ 2 / 4) : (|α| + |t - abs β|) * d ≤ 6 * η := by
  have hd00 : 0 ≤ d := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = |β| := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 ≤ u := hu ▸ abs_nonneg β
  have hu2 : u ^ 2 = β ^ 2 := by rw [hu, sq_abs]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = |α| := ⟨_, rfl⟩
  rw [← hr] at hα ⊢
  have hr0 : 0 ≤ r := hr ▸ abs_nonneg α
  have hr2 : r ^ 2 = α ^ 2 := by rw [hr, sq_abs]
  have hr1 : r ≤ 1 := by
    by_contra h
    rw [not_le] at h
    nlinarith [sq_nonneg β, sq_nonneg d₀]
  have ht34 : 3 / 4 ≤ t := by
    by_contra h
    rw [not_le] at h
    nlinarith
  have e1 : t ^ 2 - u ^ 2 = r ^ 2 - (d ^ 2 - d₀ ^ 2) / 4 := by linarith
  have e2 : 0 ≤ d ^ 2 - d₀ ^ 2 := by
    have := pow_le_pow_left₀ h0 hdd 2
    linarith
  have e3 : d ^ 2 - d₀ ^ 2 ≤ 4 * η * d := by
    have h1 := mul_le_mul (by linarith : d - d₀ ≤ 2 * η) (by linarith : d + d₀ ≤ 2 * d)
      (by linarith : 0 ≤ d + d₀) (by linarith : 0 ≤ 2 * η)
    have h2 : (d - d₀) * (d + d₀) = d ^ 2 - d₀ ^ 2 := by ring
    linarith
  have e4 : r ^ 2 * d ≤ 2 * η := by
    have h1 := mul_le_mul hr1 hα (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
    have h2 : r ^ 2 * d = r * (r * d) := by ring
    linarith
  have e5 : |t ^ 2 - u ^ 2| ≤ r ^ 2 + (d ^ 2 - d₀ ^ 2) / 4 := by
    rw [e1, abs_le]
    constructor <;> linarith [sq_nonneg r]
  have e6 : (d ^ 2 - d₀ ^ 2) / 4 * d ≤ η := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (d ^ 2 - d₀ ^ 2) / 4 ≤ η * d) hd00
    have h2 : d * d ≤ 1 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hη.le
    have h4 : η * d * d = η * (d * d) := by ring
    linarith
  have hdiff : |t ^ 2 - u ^ 2| * d ≤ 3 * η := by
    have h1 := mul_le_mul_of_nonneg_right e5 hd00
    have h2 : (r ^ 2 + (d ^ 2 - d₀ ^ 2) / 4) * d = r ^ 2 * d + (d ^ 2 - d₀ ^ 2) / 4 * d := by
      ring
    linarith
  have hfac : |t - u| * (3 / 4) ≤ |t ^ 2 - u ^ 2| := by
    have e : t ^ 2 - u ^ 2 = (t - u) * (t + u) := by ring
    rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ t + u)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hfin : |t - u| * d ≤ 4 * η := by
    have h1 := mul_le_mul_of_nonneg_right hfac hd00
    have h2 : |t - u| * (3 / 4) * d = 3 / 4 * (|t - u| * d) := by ring
    linarith
  have h3 : (r + |t - u|) * d = r * d + |t - u| * d := by ring
  linarith

/-- The continuation in the plane. Let `A`, `B` lie on the unit circle and let `ζ` have norm
`η > 0`, with `D' = (A + ζ) - (B - ζ)` of norm at most `1` and
`‖D'‖² ≥ ‖A - B‖² + 4 η²`. Then a common increment `c` of norm at most `6 η / ‖D'‖` moves
`A + ζ` and `B - ζ` back to the unit circle. -/
theorem exists_common_increment_unit_circle {A B ζ : ℂ} {η : ℝ} (hη : 0 < η) (hA : ‖A‖ = 1)
    (hB : ‖B‖ = 1) (hζ : ‖ζ‖ = η)
    (hg : ‖A - B‖ ^ 2 + 4 * η ^ 2 ≤ ‖(A + ζ) - (B - ζ)‖ ^ 2)
    (hR : ‖(A + ζ) - (B - ζ)‖ ≤ 1) :
    ∃ c : ℂ, (‖A + ζ + c‖ = 1 ∧ ‖B - ζ + c‖ = 1) ∧ ‖c‖ ≤ 6 * η / ‖(A + ζ) - (B - ζ)‖ := by
  obtain ⟨D', hD'⟩ : ∃ D' : ℂ, D' = (A + ζ) - (B - ζ) := ⟨_, rfl⟩
  rw [← hD'] at hg hR ⊢
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ‖D'‖ := ⟨_, rfl⟩
  rw [← hd] at hg hR ⊢
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℝ, d₀ = ‖A - B‖ := ⟨_, rfl⟩
  rw [← hd₀] at hg
  have hd00 : 0 ≤ d := by
    rw [hd]
    exact norm_nonneg _
  have h0 : 0 ≤ d₀ := by
    rw [hd₀]
    exact norm_nonneg _
  have hd2 : 2 * η ≤ d := by
    by_contra h
    rw [not_le] at h
    nlinarith [sq_nonneg d₀]
  have hd0 : 0 < d := by linarith
  have hdd : d₀ ≤ d := by
    by_contra h
    rw [not_le] at h
    nlinarith
  have htri : d ≤ d₀ + 2 * η := by
    have e : D' = (A - B) + 2 * ζ := by
      rw [hD']
      ring
    rw [hd, e, hd₀]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hζ, Complex.norm_ofNat]
  -- the unit vector along `D'`
  obtain ⟨e, he_def⟩ : ∃ e : ℂ, e = D' / (d : ℂ) := ⟨_, rfl⟩
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd0.ne'
  have he : ‖e‖ = 1 := by
    rw [he_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hd00, ← hd]
    exact div_self hd0.ne'
  have hDe : D' = (d : ℂ) * e := by
    rw [he_def]
    field_simp
  have hee : (starRingEnd ℂ) e * e = 1 := by
    rw [Complex.conj_mul', he]
    norm_num
  -- the centre and its coordinates along `e`
  obtain ⟨M, hM⟩ : ∃ M : ℂ, M = ((1 / 2 : ℝ) : ℂ) * (A + B) := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q : ℂ, q = M * (starRingEnd ℂ) e := ⟨_, rfl⟩
  have hqe : q * e = M := by rw [hq_def, mul_assoc, hee, mul_one]
  have hqn : ‖q‖ = ‖M‖ := by rw [hq_def, norm_mul, RCLike.norm_conj, he, mul_one]
  have hA2 : A.re * A.re + A.im * A.im = 1 := by
    have := Complex.sq_norm A
    rw [hA, Complex.normSq_apply] at this
    linarith
  have hB2 : B.re * B.re + B.im * B.im = 1 := by
    have := Complex.sq_norm B
    rw [hB, Complex.normSq_apply] at this
    linarith
  have hM2 : ‖M‖ ^ 2 = 1 - d₀ ^ 2 / 4 := by
    rw [hd₀, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hM]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    linear_combination (1 / 2 : ℝ) * hA2 + (1 / 2 : ℝ) * hB2
  have hM1 : ‖M‖ ≤ 1 := by
    have hM0 : 0 ≤ ‖M‖ := norm_nonneg _
    by_contra h
    rw [not_le] at h
    nlinarith [sq_nonneg d₀]
  have hq2 : q.re ^ 2 + q.im ^ 2 = 1 - d₀ ^ 2 / 4 := by
    rw [← hM2, ← hqn, Complex.sq_norm, Complex.normSq_apply]
    ring
  -- `q.re * d = 2 Re (M conj ζ)`
  have hαd : q.re * d = 2 * (M * (starRingEnd ℂ) ζ).re := by
    have h1 : q * (d : ℂ) = M * (starRingEnd ℂ) D' := by
      rw [hDe, map_mul, Complex.conj_ofReal, hq_def]
      ring
    have h2 : (q * (d : ℂ)).re = q.re * d := Complex.re_mul_ofReal q d
    rw [← h2, h1, hD', hM]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im]
    linear_combination (1 / 2 : ℝ) * hA2 - (1 / 2 : ℝ) * hB2
  have hα1 : |q.re| * d ≤ 2 * η := by
    have h1 : |(M * (starRingEnd ℂ) ζ).re| ≤ η := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj, hζ]
      nlinarith [norm_nonneg M]
    have h2 : |q.re| * d = |q.re * d| := by rw [abs_mul, abs_of_pos hd0]
    rw [h2, hαd, abs_mul, abs_two]
    linarith
  -- the new centre `σ t i e`
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = Real.sqrt (1 - d ^ 2 / 4) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht_def]
    exact Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 1 - d ^ 2 / 4 := by
    rw [ht_def]
    exact Real.sq_sqrt (by nlinarith)
  obtain ⟨σ, hσ2, hσ⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ |σ * t - q.im| = |t - abs q.im| := by
    rcases le_total 0 q.im with h | h
    · exact ⟨1, by norm_num, by rw [one_mul, abs_of_nonneg h]⟩
    · refine ⟨-1, by norm_num, ?_⟩
      rw [abs_of_nonpos h, ← abs_neg]
      congr 1
      ring
  have hσt : (σ * t) ^ 2 = 1 - d ^ 2 / 4 := by
    have h : (σ * t) ^ 2 = σ * σ * t ^ 2 := by ring
    rw [h, hσ2, ht2, one_mul]
  refine ⟨(((σ * t : ℝ) : ℂ) * Complex.I - q) * e, ⟨?_, ?_⟩, ?_⟩
  · have h1 : A + ζ + (((σ * t : ℝ) : ℂ) * Complex.I - q) * e =
        (((d / 2 : ℝ) : ℂ) + ((σ * t : ℝ) : ℂ) * Complex.I) * e := by
      have h : A + ζ = M + ((1 / 2 : ℝ) : ℂ) * D' := by
        rw [hM, hD']
        push_cast
        ring
      rw [h, hDe, sub_mul, hqe]
      push_cast
      ring
    rw [h1, norm_mul, he, mul_one]
    refine norm_ofReal_add_ofReal_mul_I_eq_one ?_
    rw [hσt]
    ring
  · have h1 : B - ζ + (((σ * t : ℝ) : ℂ) * Complex.I - q) * e =
        (((-(d / 2) : ℝ) : ℂ) + ((σ * t : ℝ) : ℂ) * Complex.I) * e := by
      have h : B - ζ = M - ((1 / 2 : ℝ) : ℂ) * D' := by
        rw [hM, hD']
        push_cast
        ring
      rw [h, hDe, sub_mul, hqe]
      push_cast
      ring
    rw [h1, norm_mul, he, mul_one]
    refine norm_ofReal_add_ofReal_mul_I_eq_one ?_
    rw [hσt]
    ring
  · rw [norm_mul, he, mul_one, le_div_iff₀ hd0]
    have h1 : ‖((σ * t : ℝ) : ℂ) * Complex.I - q‖ ≤ |q.re| + |t - abs q.im| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have hre : (((σ * t : ℝ) : ℂ) * Complex.I - q).re = -q.re := by simp
      have him : (((σ * t : ℝ) : ℂ) * Complex.I - q).im = σ * t - q.im := by simp
      rw [hre, him, abs_neg, hσ]
    exact (mul_le_mul_of_nonneg_right h1 hd00).trans
      (abs_add_abs_sub_abs_mul_le hη hd2 hR h0 hdd htri hq2 hα1 ht0 ht2)

/-- A point near the unit circle and a real state. Let `Φ Y` be continuous for every state
`Y : ℝ`, and `η > 0`. For every number `J` of rounds there are two data with nodes `a j`,
`a' j` and `b j`, `b' j` that start at `1` and have the same states `y j`, `y' j`: from `a j`
to `a' j` one moves by an increment of norm `η` and the other by its negative, from `a' j` to
`a (j + 1)` both move by the same increment. For `j ≤ n` the nodes `a j`, `b j` lie on the unit
circle (so `a' j`, `b' j` lie within `η` of it), the common increments have total length at
most `6 √n`, and the two data end at distance at least `min (2 η √J) (1 - 2 η)`. Hence every
point `o` (the output of the method, a function of the common state) has
`‖o - a n‖ + ‖o - b n‖ ≥ min (2 η √J) (1 - 2 η)`. -/
theorem exists_runs_near_circle (Φ : ℝ → ℂ → ℝ) (hΦ : ∀ Y, Continuous (Φ Y)) {η : ℝ}
    (hη : 0 < η) (Y₀ : ℝ) (J : ℕ) :
    ∃ (n : ℕ) (a a' b b' : ℕ → ℂ) (y y' : ℕ → ℝ), n ≤ J ∧ a 0 = 1 ∧ b 0 = 1 ∧ y 0 = Y₀ ∧
      (∀ j, ‖a' j - a j‖ = η ∧ b' j - b j = -(a' j - a j) ∧
        y' j = Φ (y j) (a' j - a j) ∧ y' j = Φ (y j) (b' j - b j) ∧
        a (j + 1) - a' j = b (j + 1) - b' j ∧ y (j + 1) = Φ (y' j) (a (j + 1) - a' j) ∧
        y (j + 1) = Φ (y' j) (b (j + 1) - b' j)) ∧
      (∀ j ≤ n, ‖a j‖ = 1 ∧ ‖b j‖ = 1) ∧
      ∑ j ∈ Finset.range n, ‖a (j + 1) - a' j‖ ≤ 6 * Real.sqrt n ∧
      min (2 * η * Real.sqrt J) (1 - 2 * η) ≤ ‖a n - b n‖ ∧
      ∀ o : ℂ, min (2 * η * Real.sqrt J) (1 - 2 * η) ≤ ‖o - a n‖ + ‖o - b n‖ := by
  obtain ⟨a, a', b, b', y, y', ha0, hb0, hy0, H⟩ :=
    exists_runs_common_state Φ (η := η) (R := 1) (fun d => 6 * η / d)
      (fun A B => ‖A‖ = 1 ∧ ‖B‖ = 1) (fun Y => exists_norm_eq_and_eq_neg (hΦ Y) hη.le)
      (fun A B ζ hG hζ hg hR => exists_common_increment_unit_circle hη hG.1 hG.2 hζ hg hR)
      Y₀ 1 1
  have hgrow : ∀ j : ℕ, 4 * η ^ 2 * j ≤ ‖a j - b j‖ ^ 2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := (H j).2.2.2.2.2.2.2.2.1
      push_cast
      linarith
  have hlow : ∀ j : ℕ, 2 * η * Real.sqrt j ≤ ‖a j - b j‖ := by
    intro j
    have h1 : (2 * η * Real.sqrt j) ^ 2 = 4 * η ^ 2 * j := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg j)]
      ring
    have h2 : 0 ≤ 2 * η * Real.sqrt j := by positivity
    by_contra h
    rw [not_le] at h
    nlinarith [hgrow j, norm_nonneg (a j - b j)]
  have hstep : ∀ j, ‖a (j + 1) - b (j + 1)‖ ≤ ‖a j - b j‖ + 2 * η := by
    intro j
    rw [(H j).2.2.2.2.2.2.2.1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, (H j).1, Real.norm_ofNat]
  have hex : ∃ j, 1 - 2 * η < ‖a j - b j‖ ∨ j = J := ⟨J, Or.inr rfl⟩
  classical
  have hnJ : Nat.find hex ≤ J := Nat.find_min' hex (Or.inr rfl)
  have hlt : ∀ i < Nat.find hex, ‖a i - b i‖ ≤ 1 - 2 * η := by
    intro i hi
    exact not_lt.1 fun h => Nat.find_min hex hi (Or.inl h)
  have hgood : ∀ j, j ≤ Nat.find hex → ‖a j‖ = 1 ∧ ‖b j‖ = 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [ha0, hb0]
      simp
    | succ j ih =>
      intro hj
      have hR : ‖a (j + 1) - b (j + 1)‖ ≤ 1 := by linarith [hstep j, hlt j (by omega)]
      exact ((H j).2.2.2.2.2.2.2.2.2 (ih (by omega)) hR).1
  have hcost : ∀ j, j < Nat.find hex →
      ‖a (j + 1) - a' j‖ ≤ 3 * (1 / Real.sqrt ((j : ℝ) + 1)) := by
    intro j hj
    have hR : ‖a (j + 1) - b (j + 1)‖ ≤ 1 := by linarith [hstep j, hlt j hj]
    have h1 := ((H j).2.2.2.2.2.2.2.2.2 (hgood j hj.le) hR).2
    have h2 := hlow (j + 1)
    push_cast at h2
    have h3 : 0 < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h4 : 0 < 2 * η * Real.sqrt ((j : ℝ) + 1) := by positivity
    refine h1.trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) h4 h2).trans (le_of_eq ?_)
    field_simp
    ring
  have hmin : min (2 * η * Real.sqrt J) (1 - 2 * η) ≤
      ‖a (Nat.find hex) - b (Nat.find hex)‖ := by
    rcases Nat.find_spec hex with h | h
    · exact (min_le_right _ _).trans h.le
    · refine (min_le_left _ _).trans ?_
      rw [h]
      exact hlow J
  refine ⟨Nat.find hex, a, a', b, b', y, y', hnJ, ha0, hb0, hy0, fun j => ?_, hgood, ?_, hmin,
    fun o => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := H j
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · calc ∑ j ∈ Finset.range (Nat.find hex), ‖a (j + 1) - a' j‖
        ≤ ∑ j ∈ Finset.range (Nat.find hex), 3 * (1 / Real.sqrt ((j : ℝ) + 1)) :=
          Finset.sum_le_sum fun j hj => hcost j (Finset.mem_range.1 hj)
      _ = 3 * ∑ j ∈ Finset.range (Nat.find hex), 1 / Real.sqrt ((j : ℝ) + 1) := by
          rw [Finset.mul_sum]
      _ ≤ 6 * Real.sqrt (Nat.find hex) := by
          linarith [sum_range_one_div_sqrt_le (Nat.find hex)]
  · refine hmin.trans ?_
    have e : a (Nat.find hex) - b (Nat.find hex) =
        (o - b (Nat.find hex)) - (o - a (Nat.find hex)) := by ring
    rw [e]
    linarith [norm_sub_le (o - b (Nat.find hex)) (o - a (Nat.find hex))]

/-- The statement of `exists_runs_near_circle` written out for the method `Φ Y Δ = Y + Re Δ`
(continuous in `Δ`), start state `0`, `η = 1/100` and `J = 2500` rounds: two sequences of data
from `1` with the same states `y`, `y'` at all nodes, nodes `a j`, `b j` on the unit circle,
common increments of total length at most `6 √n`, and distance at least
`min (2 η √J) (1 - 2 η) = 49/50` at the end. -/
example : ∃ (n : ℕ) (a a' b b' : ℕ → ℂ) (y y' : ℕ → ℝ), n ≤ 2500 ∧ a 0 = 1 ∧ b 0 = 1 ∧
    y 0 = 0 ∧
    (∀ j, ‖a' j - a j‖ = 1 / 100 ∧ b' j - b j = -(a' j - a j) ∧
      y' j = y j + (a' j - a j).re ∧ y' j = y j + (b' j - b j).re ∧
      a (j + 1) - a' j = b (j + 1) - b' j ∧ y (j + 1) = y' j + (a (j + 1) - a' j).re ∧
      y (j + 1) = y' j + (b (j + 1) - b' j).re) ∧
    (∀ j ≤ n, ‖a j‖ = 1 ∧ ‖b j‖ = 1) ∧
    ∑ j ∈ Finset.range n, ‖a (j + 1) - a' j‖ ≤ 6 * Real.sqrt n ∧
    min (2 * (1 / 100 : ℝ) * Real.sqrt (2500 : ℕ)) (1 - 2 * (1 / 100)) ≤ ‖a n - b n‖ ∧
    ∀ o : ℂ, min (2 * (1 / 100 : ℝ) * Real.sqrt (2500 : ℕ)) (1 - 2 * (1 / 100)) ≤
      ‖o - a n‖ + ‖o - b n‖ :=
  exists_runs_near_circle (fun Y Δ => Y + Δ.re) (fun Y => by fun_prop) (η := 1 / 100)
    (by norm_num) 0 2500

end LeanDLRA.AntipodalStateGrowth
