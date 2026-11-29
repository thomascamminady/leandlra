import LeanDLRA.Research.BalancedPairContinuation

/-!
# Methods whose state map has an antipodal collision: two data near rank one with one state

A real `2 × 2` matrix `[[p + q, r + s], [r - s, p - q]]` is written as the pair
`(z, w) = (p + i s, q + i r)` of complex numbers. Its singular values are `|z| + |w|` and
`||z| - |w||`, its determinant is `|z|² - |w|²`, and its Frobenius norm is `√2` times the
Euclidean norm `(|z|² + |w|²)^{1/2}` of the pair. All norms below are norms of pairs.

A method that carries a state `Y : S` and sees the data only through increments is a map
`Φ : S → ℂ × ℂ → S` (`Φ Y Δ` is the state after the data moved along a segment by `Δ`); the
state after a polygonal path is the composition. This type is itself a restriction of the class
of methods: the update depends on the state and on one increment per segment only (a field
that does not depend on the state), and the data are built after the method is given. The one
hypothesis on `Φ` is

  (BU)  for every state `Y` there is an increment `ζ` with `|ζ| = η` and `Φ Y ζ = Φ Y (-ζ)`.

It is an assumption of the theorem, not proved here; the theorem is about every method whose
state map over one segment has such an antipodal collision, for any type `S` of states. By the
Borsuk–Ulam theorem it holds whenever the states inject continuously into `ℝ³` and
`ζ ↦ Φ Y ζ` is continuous on the sphere of radius `η` of `ℂ × ℂ = ℝ⁴` (a continuous map from
the 3-sphere to `ℝ³` identifies two antipodal points). The nonzero real `2 × 2` matrices of rank
one are such states: they form a product of a torus and a half-line, which embeds into `ℝ³` as
an open thickened torus. For the projected equation, and for one step per segment of the
fixed-rank BUG integrator or of the projector-splitting integrator, (BU) holds at every nonzero
state of rank one without a continuity argument: at a state `Y = s u vᵀ` the increment
`ζ = c u' v'ᵀ` with `u' ⊥ u` and `v' ⊥ v` lies in the normal space at `Y`, and `ζ v = 0`,
`uᵀ ζ = 0`, so neither `ζ` nor `-ζ` moves the state (a direct computation, not formalized
here). (BU) can fail for a method whose map over one segment is not continuous in the
increment, for example one with internal steps that are chosen adaptively. The installed
Mathlib does not contain the Borsuk–Ulam theorem in this dimension; for states in `ℝ` and data
in `ℂ` it is proved in `LeanDLRA/Research/AntipodalStateGrowth.lean`.

`exists_runs_rankOne_state`: under (BU), for every start `(z₀, w₀)` of rank one with
`|z₀| = |w₀| = 1/2` (first singular value `1`), every `η ≤ 1/100`, every `m ≥ 4/η` and every
number `J` of rounds there are `n ≤ J` and two polygonal data `a`, `b` from the start such that

* the method has the same state at all nodes of the two data;
* at every point of both paths `||z|² - |w|²| ≤ 6.2 η` and `3/4 ≤ |z| + |w| ≤ 5/4`: the
  second singular value is at most `(124/15) η` and the first one lies in `[3/4, 5/4]`;
* each path has length at most `43 √n` (the sum over the segments of `|Δz| + |Δw|`, which is
  at least the Euclidean length);
* the ends are at distance at least `min (2 η √J) (1/4 - 2 η)`.

Hence the output of the method, a function of the common state, has error at least
`min (η √J) (1/8 - η)` on one of the two data. In the norm of pairs, with `ε = (124/15) η` for
the second singular value and `Λ = 43 √J` for the length (the sum of `|Δz| + |Δw|`), this is
an error of at least `ε Λ / 356` as long as that is at most `1/8 - η`. In the Frobenius norm
the constant is `357`; see `LeanDLRA/Research/RankOneStateMatrix.lean`.

The construction: a round consists of an increment `± ζ` from (BU) with the sign for which
the squared distance of the data grows by `4 η²` (parallelogram identity), followed by the
common path of `BalancedPairContinuation.exists_common_path`, of length
`O(η / distance)`; the distance after `j` rounds is at least `2 η √j`, so the lengths sum to
`O(√n)`. A round has `m + 2` segments: the increment, a radial segment, and `m` chords.

Relation to `LeanDLRA/Research/AntipodalStateGrowth.lean`. That file has the same scheme for a
general inner product space (`AntipodalStateGrowth.exists_runs_common_state`, with a
continuation as a hypothesis) and a complete instance in the plane. Its theorem is not
instantiated here, and the rounds are iterated again, for two reasons. There the continuation
between two rounds is one common increment and only the nodes are constrained; here it is a
polygonal path of `m + 1` segments, and nearness to rank one is required at every point of every
segment and the length is summed over the segments. And the norm `max` of the product `ℂ × ℂ` is
not the norm of an inner product space; the Euclidean norm of pairs is written out. From that
file `AntipodalStateGrowth.sum_range_one_div_sqrt_le` is used, and the choice of the sign is the
statement of `AntipodalStateGrowth.norm_sq_add_le_norm_add_sq_or_sub` for pairs.

An upper bound for one method, the projected equation, is
`TurningFrameConstantRank.norm_sub_le_of_isDLRASolution`: its error is at most the normal
part at the end plus the integral of the frame speed times the normal part. That statement is
for differentiable data and the normal part along the computed state; it is not combined with
the present theorem in Lean (the data here are polygonal, and the normal part along the state
is not bounded by the second singular value of the data without a further argument), so the
two bounds are not shown to match.
-/

open Real Set
open scoped ComplexConjugate

namespace LeanDLRA.RankOneStateGrowth

variable {S : Type*}

/-- A balanced pair with the side conditions of
`BalancedPairContinuation.exists_common_path`. -/
private def Good (z w d e : ℂ) : Prop :=
  ‖z‖ ^ 2 = (1 - ‖d‖ ^ 2) / 4 ∧ ‖w‖ ^ 2 = (1 - ‖e‖ ^ 2) / 4 ∧
    (z * conj d).re = (w * conj e).re ∧
    (2 * ‖z * conj d‖ - ‖w * conj e‖) * |(z * conj d).re| ≤
      ‖z * conj d‖ * |(z * conj d).im| ∧
    (2 * ‖w * conj e‖ - ‖z * conj d‖) * |(w * conj e).re| ≤
      ‖w * conj e‖ * |(w * conj e).im|

/-- A pair `(z, w)` with `||z|² - |w|²| ≤ 6.2 η` and `3/4 ≤ |z| + |w| ≤ 5/4`. -/
private def Near (η : ℝ) (p₁ p₂ : ℂ) : Prop :=
  |‖p₁‖ ^ 2 - ‖p₂‖ ^ 2| ≤ 62 / 10 * η ∧ 3 / 4 ≤ ‖p₁‖ + ‖p₂‖ ∧ ‖p₁‖ + ‖p₂‖ ≤ 5 / 4

/-- For pairs `(d, e)`, `(ζ₁, ζ₂)` of complex numbers one of `(d, e) ± 2 (ζ₁, ζ₂)` has squared
norm at least `|(d, e)|² + 4 |(ζ₁, ζ₂)|²` (parallelogram identity). This is
`AntipodalStateGrowth.norm_sq_add_le_norm_add_sq_or_sub` for the Euclidean norm of pairs, which
is not the norm of the product `ℂ × ℂ`. -/
private theorem sq_norm_add_le_or (d e ζ₁ ζ₂ : ℂ) :
    ‖d‖ ^ 2 + ‖e‖ ^ 2 + 4 * (‖ζ₁‖ ^ 2 + ‖ζ₂‖ ^ 2) ≤ ‖d + 2 * ζ₁‖ ^ 2 + ‖e + 2 * ζ₂‖ ^ 2 ∨
      ‖d‖ ^ 2 + ‖e‖ ^ 2 + 4 * (‖ζ₁‖ ^ 2 + ‖ζ₂‖ ^ 2) ≤
        ‖d + 2 * -ζ₁‖ ^ 2 + ‖e + 2 * -ζ₂‖ ^ 2 := by
  have key : ‖d + 2 * ζ₁‖ ^ 2 + ‖e + 2 * ζ₂‖ ^ 2 + (‖d + 2 * -ζ₁‖ ^ 2 + ‖e + 2 * -ζ₂‖ ^ 2) =
      2 * (‖d‖ ^ 2 + ‖e‖ ^ 2 + 4 * (‖ζ₁‖ ^ 2 + ‖ζ₂‖ ^ 2)) := by
    simp only [two_mul, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im]
    ring
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  linarith [hcon.1, hcon.2]

/-- The norm of a pair grows by at most `2 η` when `2 (ζ₁, ζ₂)` with `|(ζ₁, ζ₂)| = η` is
added. -/
private theorem sq_norm_add_two_mul_le {d e ζ₁ ζ₂ : ℂ} {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r)
    (hζ : ‖ζ₁‖ ^ 2 + ‖ζ₂‖ ^ 2 = η ^ 2) (hD : ‖d‖ ^ 2 + ‖e‖ ^ 2 ≤ r ^ 2) :
    ‖d + 2 * ζ₁‖ ^ 2 + ‖e + 2 * ζ₂‖ ^ 2 ≤ (r + 2 * η) ^ 2 := by
  have h1 : ‖d + 2 * ζ₁‖ ≤ ‖d‖ + 2 * ‖ζ₁‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [two_mul, two_mul]
    linarith [norm_add_le ζ₁ ζ₁]
  have h2 : ‖e + 2 * ζ₂‖ ≤ ‖e‖ + 2 * ‖ζ₂‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [two_mul, two_mul]
    linarith [norm_add_le ζ₂ ζ₂]
  have h3 : ‖d‖ * ‖ζ₁‖ + ‖e‖ * ‖ζ₂‖ ≤ r * η := by
    apply le_of_sq_le_sq _ (by positivity)
    have : (‖d‖ * ‖ζ₁‖ + ‖e‖ * ‖ζ₂‖) ^ 2 ≤ (‖d‖ ^ 2 + ‖e‖ ^ 2) * (‖ζ₁‖ ^ 2 + ‖ζ₂‖ ^ 2) := by
      nlinarith [sq_nonneg (‖d‖ * ‖ζ₂‖ - ‖e‖ * ‖ζ₁‖)]
    rw [hζ] at this
    nlinarith [mul_le_mul_of_nonneg_right hD (sq_nonneg η)]
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith

/-- From `L r ≤ 42 η` and `r ≥ 2 η s`: `L ≤ 21 / s`. -/
private theorem le_of_mul_sqrt_le {L r η s : ℝ} (hη : 0 < η) (hs : 0 < s) (hr : 2 * η * s ≤ r)
    (hL : L * r ≤ 42 * η) : L ≤ 21 * (1 / s) := by
  rcases le_or_gt L 0 with h | h
  · exact h.trans (by positivity)
  · rw [mul_one_div, le_div_iff₀ hs]
    have h1 := mul_le_mul_of_nonneg_left hr h.le
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos hη (sub_pos.2 hcon)]

/-- While the squared distance `4 η² (n - 1)` reached after `n - 1` rounds is at most
`(1/4 - 2 η)²`, the `n` increments of norm `η` have total length at most `0.56 √n`. -/
private theorem mul_natCast_le {η : ℝ} {n : ℕ} (hη : 0 < η) (hη' : η ≤ 1 / 100)
    (h : 0 < n → 4 * η ^ 2 * ((n : ℝ) - 1) ≤ (1 / 4 - 2 * η) ^ 2) : η * n ≤ 56 / 100 * √n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0]
    simp
  · have h2 := h h0
    have h4 : η ^ 2 * n ≤ 2 / 100 := by
      nlinarith [mul_nonneg hη.le (by linarith : (0 : ℝ) ≤ 1 / 100 - η)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg n)]
    nlinarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) n)]

/-- One round. For a state `Y` and a pair of data with centre `(z, w)` and difference `(d, e)`
there are an increment `ζ` of norm `η` that the state does not separate from `-ζ` and that
enlarges the squared norm of the difference by at least `4 η²`, and a path `(gz k, gw k)` of
the centre from `(z, w)`; if the pair is balanced with the side conditions and
`|(d, e)| ≤ 1/4 - 2 η`, then the pair is balanced with the side conditions at the end of the
path, both data stay near the matrices of rank one on the `m + 2` segments, and the path has
length at most `0.37 η + L` with `L |(d, e) + 2 ζ| ≤ 42 η`. -/
private theorem exists_round (Φ : S → ℂ × ℂ → S) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 100)
    {m : ℕ} (hm : 4 ≤ η * m)
    (hBU : ∀ Y : S, ∃ ζ : ℂ × ℂ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 = η ^ 2 ∧ Φ Y ζ = Φ Y (-ζ))
    (Y : S) (z w d e : ℂ) :
    ∃ (ζ : ℂ × ℂ) (gz gw : ℕ → ℂ) (L : ℝ), ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 = η ^ 2 ∧
      Φ Y ζ = Φ Y (-ζ) ∧
      ‖d‖ ^ 2 + ‖e‖ ^ 2 + 4 * η ^ 2 ≤ ‖d + 2 * ζ.1‖ ^ 2 + ‖e + 2 * ζ.2‖ ^ 2 ∧
      gz 0 = z ∧ gw 0 = w ∧
      (Good z w d e → ‖d‖ ^ 2 + ‖e‖ ^ 2 ≤ (1 / 4 - 2 * η) ^ 2 →
        Good (gz (m + 1)) (gw (m + 1)) (d + 2 * ζ.1) (e + 2 * ζ.2) ∧
        (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ t ∈ Icc (0 : ℝ) 1,
          Near η (z + ((σ / 2 : ℝ) : ℂ) * d + t * (σ * ζ.1))
            (w + ((σ / 2 : ℝ) : ℂ) * e + t * (σ * ζ.2))) ∧
        (∀ k ≤ m, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ t ∈ Icc (0 : ℝ) 1,
          Near η (gz k + ((σ / 2 : ℝ) : ℂ) * (d + 2 * ζ.1) + t * (gz (k + 1) - gz k))
            (gw k + ((σ / 2 : ℝ) : ℂ) * (e + 2 * ζ.2) + t * (gw (k + 1) - gw k))) ∧
        ∑ k ∈ Finset.range (m + 1), (‖gz (k + 1) - gz k‖ + ‖gw (k + 1) - gw k‖) ≤
          37 / 100 * η + L ∧
        L * √(‖d + 2 * ζ.1‖ ^ 2 + ‖e + 2 * ζ.2‖ ^ 2) ≤ 42 * η) := by
  obtain ⟨ζ₀, hζ₀, hΦ₀⟩ := hBU Y
  -- the sign of the increment
  obtain ⟨ζ, hζ, hΦ, hgrow⟩ : ∃ ζ : ℂ × ℂ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 = η ^ 2 ∧
      Φ Y ζ = Φ Y (-ζ) ∧
      ‖d‖ ^ 2 + ‖e‖ ^ 2 + 4 * η ^ 2 ≤ ‖d + 2 * ζ.1‖ ^ 2 + ‖e + 2 * ζ.2‖ ^ 2 := by
    rcases sq_norm_add_le_or d e ζ₀.1 ζ₀.2 with h | h
    · exact ⟨ζ₀, hζ₀, hΦ₀, by rw [← hζ₀]; exact h⟩
    · refine ⟨-ζ₀, ?_, ?_, ?_⟩
      · rw [Prod.fst_neg, Prod.snd_neg, norm_neg, norm_neg]
        exact hζ₀
      · rw [neg_neg]
        exact hΦ₀.symm
      · rw [Prod.fst_neg, Prod.snd_neg, ← hζ₀]
        exact h
  by_cases hG : Good z w d e ∧ ‖d‖ ^ 2 + ‖e‖ ^ 2 ≤ (1 / 4 - 2 * η) ^ 2
  · obtain ⟨⟨hMz, hMw, hF, hSz, hSw⟩, hD0⟩ := hG
    have hD : ‖d‖ ^ 2 + ‖e‖ ^ 2 ≤ 1 / 16 := by
      nlinarith [mul_nonneg hη.le (by linarith : (0 : ℝ) ≤ 1 / 100 - η)]
    have hD' : ‖d + 2 * ζ.1‖ ^ 2 + ‖e + 2 * ζ.2‖ ^ 2 ≤ 1 / 16 := by
      have := sq_norm_add_two_mul_le hη.le (by linarith : (0 : ℝ) ≤ 1 / 4 - 2 * η) hζ hD0
      have e : (1 / 4 - 2 * η + 2 * η) ^ 2 = (1 / 16 : ℝ) := by ring
      rwa [e] at this
    obtain ⟨gz, gw, L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      BalancedPairContinuation.exists_common_path hη hη' hm rfl rfl hMz hMw hF hSz hSw hD hζ
        hD'
    exact ⟨ζ, gz, gw, L, hζ, hΦ, hgrow, h1, h2, fun _ _ =>
      ⟨⟨h3, h4, h5, h6, h7⟩, h8, h9, h10, h11⟩⟩
  · exact ⟨ζ, fun _ => z, fun _ => w, 0, hζ, hΦ, hgrow, rfl, rfl, fun h1 h2 =>
      absurd ⟨h1, h2⟩ hG⟩

/-- Two data near the matrices of rank one with the same state, for every method whose state
map over one segment has an antipodal collision (BU).
Let `Φ : S → ℂ × ℂ → S` be a method such that every state `Y` fails to separate some increment
`ζ` of norm `η` from `-ζ`. Let `(z₀, w₀)` have `|z₀| = |w₀| = 1/2`, `η ≤ 1/100`, `m ≥ 4/η`.
For every `J` there are `n ≤ J` and two data with nodes `a j k`, `b j k` (round `j`, node
`k = 0, …, m + 2`, and `a (j + 1) 0 = a j (m + 2)`), both starting at `(z₀, w₀)`, such that

* the states `y j k` at the nodes are the same for both data;
* for `j < n` every point of every segment of both data has `||z|² - |w|²| ≤ 6.2 η` and
  `3/4 ≤ |z| + |w| ≤ 5/4`;
* the first `n` rounds of each datum have length at most `43 √n`;
* after `n` rounds the data are at distance at least `min (2 η √J) (1/4 - 2 η)`. -/
theorem exists_runs_rankOne_state (Φ : S → ℂ × ℂ → S) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 100) {m : ℕ} (hm : 4 ≤ η * m)
    (hBU : ∀ Y : S, ∃ ζ : ℂ × ℂ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 = η ^ 2 ∧ Φ Y ζ = Φ Y (-ζ))
    (Y₀ : S) {z₀ w₀ : ℂ} (hz₀ : ‖z₀‖ = 1 / 2) (hw₀ : ‖w₀‖ = 1 / 2) (J : ℕ) :
    ∃ (n : ℕ) (a b : ℕ → ℕ → ℂ × ℂ) (y : ℕ → ℕ → S), n ≤ J ∧
      a 0 0 = (z₀, w₀) ∧ b 0 0 = (z₀, w₀) ∧ y 0 0 = Y₀ ∧
      (∀ j, a (j + 1) 0 = a j (m + 2) ∧ b (j + 1) 0 = b j (m + 2) ∧
        y (j + 1) 0 = y j (m + 2)) ∧
      (∀ j k, y j (k + 1) = Φ (y j k) (a j (k + 1) - a j k) ∧
        y j (k + 1) = Φ (y j k) (b j (k + 1) - b j k)) ∧
      (∀ j < n, ∀ k < m + 2, ∀ t ∈ Icc (0 : ℝ) 1,
        (|‖(a j k + t • (a j (k + 1) - a j k)).1‖ ^ 2 -
            ‖(a j k + t • (a j (k + 1) - a j k)).2‖ ^ 2| ≤ 62 / 10 * η ∧
          3 / 4 ≤ ‖(a j k + t • (a j (k + 1) - a j k)).1‖ +
            ‖(a j k + t • (a j (k + 1) - a j k)).2‖ ∧
          ‖(a j k + t • (a j (k + 1) - a j k)).1‖ +
            ‖(a j k + t • (a j (k + 1) - a j k)).2‖ ≤ 5 / 4) ∧
        (|‖(b j k + t • (b j (k + 1) - b j k)).1‖ ^ 2 -
            ‖(b j k + t • (b j (k + 1) - b j k)).2‖ ^ 2| ≤ 62 / 10 * η ∧
          3 / 4 ≤ ‖(b j k + t • (b j (k + 1) - b j k)).1‖ +
            ‖(b j k + t • (b j (k + 1) - b j k)).2‖ ∧
          ‖(b j k + t • (b j (k + 1) - b j k)).1‖ +
            ‖(b j k + t • (b j (k + 1) - b j k)).2‖ ≤ 5 / 4)) ∧
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (m + 2),
        (‖(a j (k + 1) - a j k).1‖ + ‖(a j (k + 1) - a j k).2‖) ≤ 43 * √n ∧
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (m + 2),
        (‖(b j (k + 1) - b j k).1‖ + ‖(b j (k + 1) - b j k).2‖) ≤ 43 * √n ∧
      min (2 * η * √J) (1 / 4 - 2 * η) ≤
        √(‖(a n 0 - b n 0).1‖ ^ 2 + ‖(a n 0 - b n 0).2‖ ^ 2) := by
  classical
  choose fζ fgz fgw fL hf using exists_round Φ hη hη' hm hBU
  -- the round as a map of states `(Y, z, w, d, e)`
  let ζs : S × ℂ × ℂ × ℂ × ℂ → ℂ × ℂ := fun x => fζ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  let gzs : S × ℂ × ℂ × ℂ × ℂ → ℕ → ℂ := fun x => fgz x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  let gws : S × ℂ × ℂ × ℂ × ℂ → ℕ → ℂ := fun x => fgw x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  let Ls : S × ℂ × ℂ × ℂ × ℂ → ℝ := fun x => fL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  let incs : S × ℂ × ℂ × ℂ × ℂ → ℕ → ℂ × ℂ := fun x k => match k with
    | 0 => ζs x
    | k + 1 => (gzs x (k + 1) - gzs x k, gws x (k + 1) - gws x k)
  let ys : S × ℂ × ℂ × ℂ × ℂ → ℕ → S := fun x k => Nat.rec x.1 (fun k y => Φ y (incs x k)) k
  let nxt : S × ℂ × ℂ × ℂ × ℂ → S × ℂ × ℂ × ℂ × ℂ := fun x =>
    (ys x (m + 2), gzs x (m + 1), gws x (m + 1), x.2.2.2.1 + 2 * (ζs x).1,
      x.2.2.2.2 + 2 * (ζs x).2)
  let pt : ℝ → S × ℂ × ℂ × ℂ × ℂ → ℕ → ℂ × ℂ := fun σ x k => match k with
    | 0 => (x.2.1 + ((σ / 2 : ℝ) : ℂ) * x.2.2.2.1, x.2.2.1 + ((σ / 2 : ℝ) : ℂ) * x.2.2.2.2)
    | k + 1 => (gzs x k + ((σ / 2 : ℝ) : ℂ) * (x.2.2.2.1 + 2 * (ζs x).1),
        gws x k + ((σ / 2 : ℝ) : ℂ) * (x.2.2.2.2 + 2 * (ζs x).2))
  let sq : ℕ → S × ℂ × ℂ × ℂ × ℂ := fun j => nxt^[j] (Y₀, z₀, w₀, 0, 0)
  have hsq : ∀ j, sq (j + 1) = nxt (sq j) := fun j => Function.iterate_succ_apply' nxt j _
  have hfx : ∀ x : S × ℂ × ℂ × ℂ × ℂ, ‖(ζs x).1‖ ^ 2 + ‖(ζs x).2‖ ^ 2 = η ^ 2 ∧
      Φ x.1 (ζs x) = Φ x.1 (-ζs x) ∧
      ‖x.2.2.2.1‖ ^ 2 + ‖x.2.2.2.2‖ ^ 2 + 4 * η ^ 2 ≤
        ‖x.2.2.2.1 + 2 * (ζs x).1‖ ^ 2 + ‖x.2.2.2.2 + 2 * (ζs x).2‖ ^ 2 ∧
      gzs x 0 = x.2.1 ∧ gws x 0 = x.2.2.1 ∧
      (Good x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 →
        ‖x.2.2.2.1‖ ^ 2 + ‖x.2.2.2.2‖ ^ 2 ≤ (1 / 4 - 2 * η) ^ 2 →
        Good (gzs x (m + 1)) (gws x (m + 1)) (x.2.2.2.1 + 2 * (ζs x).1)
          (x.2.2.2.2 + 2 * (ζs x).2) ∧
        (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ t ∈ Icc (0 : ℝ) 1,
          Near η (x.2.1 + ((σ / 2 : ℝ) : ℂ) * x.2.2.2.1 + t * (σ * (ζs x).1))
            (x.2.2.1 + ((σ / 2 : ℝ) : ℂ) * x.2.2.2.2 + t * (σ * (ζs x).2))) ∧
        (∀ k ≤ m, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ t ∈ Icc (0 : ℝ) 1,
          Near η (gzs x k + ((σ / 2 : ℝ) : ℂ) * (x.2.2.2.1 + 2 * (ζs x).1) +
              t * (gzs x (k + 1) - gzs x k))
            (gws x k + ((σ / 2 : ℝ) : ℂ) * (x.2.2.2.2 + 2 * (ζs x).2) +
              t * (gws x (k + 1) - gws x k))) ∧
        ∑ k ∈ Finset.range (m + 1), (‖gzs x (k + 1) - gzs x k‖ + ‖gws x (k + 1) - gws x k‖) ≤
          37 / 100 * η + Ls x ∧
        Ls x * √(‖x.2.2.2.1 + 2 * (ζs x).1‖ ^ 2 + ‖x.2.2.2.2 + 2 * (ζs x).2‖ ^ 2) ≤ 42 * η) :=
    fun x => hf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  -- increments of the two data (`σ = 1` and `σ = -1`)
  have hpt1 : ∀ (σ : ℝ) (x : S × ℂ × ℂ × ℂ × ℂ),
      pt σ x 1 - pt σ x 0 = ((σ : ℂ) * (ζs x).1, (σ : ℂ) * (ζs x).2) := fun σ x => by
    change (gzs x 0 + ((σ / 2 : ℝ) : ℂ) * (x.2.2.2.1 + 2 * (ζs x).1),
        gws x 0 + ((σ / 2 : ℝ) : ℂ) * (x.2.2.2.2 + 2 * (ζs x).2)) -
      (x.2.1 + ((σ / 2 : ℝ) : ℂ) * x.2.2.2.1, x.2.2.1 + ((σ / 2 : ℝ) : ℂ) * x.2.2.2.2) = _
    rw [Prod.mk_sub_mk, (hfx x).2.2.2.1, (hfx x).2.2.2.2.1]
    congr 1 <;> · push_cast; ring
  have hpt2 : ∀ (σ : ℝ) (x : S × ℂ × ℂ × ℂ × ℂ) (k : ℕ),
      pt σ x (k + 1 + 1) - pt σ x (k + 1) =
        (gzs x (k + 1) - gzs x k, gws x (k + 1) - gws x k) := fun σ x k => by
    change (gzs x (k + 1) + ((σ / 2 : ℝ) : ℂ) * (x.2.2.2.1 + 2 * (ζs x).1),
        gws x (k + 1) + ((σ / 2 : ℝ) : ℂ) * (x.2.2.2.2 + 2 * (ζs x).2)) -
      (gzs x k + ((σ / 2 : ℝ) : ℂ) * (x.2.2.2.1 + 2 * (ζs x).1),
        gws x k + ((σ / 2 : ℝ) : ℂ) * (x.2.2.2.2 + 2 * (ζs x).2)) = _
    rw [Prod.mk_sub_mk, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  have hsm1 : ∀ (p c : ℂ × ℂ) (t : ℝ), (p + t • c).1 = p.1 + (t : ℂ) * c.1 := fun p c t => by
    rw [Prod.fst_add, Prod.smul_fst, Complex.real_smul]
  have hsm2 : ∀ (p c : ℂ × ℂ) (t : ℝ), (p + t • c).2 = p.2 + (t : ℂ) * c.2 := fun p c t => by
    rw [Prod.snd_add, Prod.smul_snd, Complex.real_smul]
  -- growth of the difference
  have hN : ∀ j : ℕ, 4 * η ^ 2 * j ≤ ‖(sq j).2.2.2.1‖ ^ 2 + ‖(sq j).2.2.2.2‖ ^ 2 := by
    intro j
    induction j with
    | zero =>
      change 4 * η ^ 2 * ((0 : ℕ) : ℝ) ≤ ‖(0 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2
      simp
    | succ j ih =>
      have h := (hfx (sq j)).2.2.1
      rw [hsq]
      change 4 * η ^ 2 * ((j + 1 : ℕ) : ℝ) ≤ ‖(sq j).2.2.2.1 + 2 * (ζs (sq j)).1‖ ^ 2 +
        ‖(sq j).2.2.2.2 + 2 * (ζs (sq j)).2‖ ^ 2
      push_cast
      linarith
  have hex : ∃ j, (1 / 4 - 2 * η) ^ 2 < ‖(sq j).2.2.2.1‖ ^ 2 + ‖(sq j).2.2.2.2‖ ^ 2 ∨ j = J :=
    ⟨J, Or.inr rfl⟩
  have hnJ : Nat.find hex ≤ J := Nat.find_min' hex (Or.inr rfl)
  have hlt : ∀ i < Nat.find hex,
      ‖(sq i).2.2.2.1‖ ^ 2 + ‖(sq i).2.2.2.2‖ ^ 2 ≤ (1 / 4 - 2 * η) ^ 2 := fun i hi =>
    not_lt.1 fun h => Nat.find_min hex hi (Or.inl h)
  have hgood : ∀ j, j ≤ Nat.find hex →
      Good (sq j).2.1 (sq j).2.2.1 (sq j).2.2.2.1 (sq j).2.2.2.2 := by
    intro j
    induction j with
    | zero =>
      intro _
      change Good z₀ w₀ 0 0
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hz₀]
        norm_num
      · rw [hw₀]
        norm_num
      · simp
      · simp
      · simp
    | succ j ih =>
      intro hj
      have h := ((hfx (sq j)).2.2.2.2.2 (ih (by omega)) (hlt j (by omega))).1
      rw [hsq]
      exact h
  set n := Nat.find hex with hn
  -- both data stay near the matrices of rank one
  have hnear : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ j < n, ∀ k < m + 2, ∀ t ∈ Icc (0 : ℝ) 1,
      |‖(pt σ (sq j) k + t • (pt σ (sq j) (k + 1) - pt σ (sq j) k)).1‖ ^ 2 -
          ‖(pt σ (sq j) k + t • (pt σ (sq j) (k + 1) - pt σ (sq j) k)).2‖ ^ 2| ≤ 62 / 10 * η ∧
        3 / 4 ≤ ‖(pt σ (sq j) k + t • (pt σ (sq j) (k + 1) - pt σ (sq j) k)).1‖ +
          ‖(pt σ (sq j) k + t • (pt σ (sq j) (k + 1) - pt σ (sq j) k)).2‖ ∧
        ‖(pt σ (sq j) k + t • (pt σ (sq j) (k + 1) - pt σ (sq j) k)).1‖ +
          ‖(pt σ (sq j) k + t • (pt σ (sq j) (k + 1) - pt σ (sq j) k)).2‖ ≤ 5 / 4 := by
    intro σ hσ j hj k hk t ht
    obtain ⟨-, hkick, hcom, -, -⟩ := (hfx (sq j)).2.2.2.2.2 (hgood j hj.le) (hlt j hj)
    rcases k with _ | k
    · rw [hsm1, hsm2]
      simp only [zero_add]
      rw [hpt1]
      exact hkick σ hσ t ht
    · rw [hsm1, hsm2, hpt2]
      exact hcom k (by omega) σ hσ t ht
  -- the length of a round
  have hcost : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ j < n,
      ∑ k ∈ Finset.range (m + 2), (‖(pt σ (sq j) (k + 1) - pt σ (sq j) k).1‖ +
        ‖(pt σ (sq j) (k + 1) - pt σ (sq j) k).2‖) ≤
        1785 / 1000 * η + 21 * (1 / √((j : ℝ) + 1)) := by
    intro σ hσ j hj
    obtain ⟨-, -, -, hsum, hL⟩ := (hfx (sq j)).2.2.2.2.2 (hgood j hj.le) (hlt j hj)
    have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    rw [Finset.sum_range_succ']
    have h0 : ‖(pt σ (sq j) (0 + 1) - pt σ (sq j) 0).1‖ +
        ‖(pt σ (sq j) (0 + 1) - pt σ (sq j) 0).2‖ ≤ 1415 / 1000 * η := by
      simp only [zero_add]
      rw [hpt1]
      change ‖(σ : ℂ) * (ζs (sq j)).1‖ + ‖(σ : ℂ) * (ζs (sq j)).2‖ ≤ _
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hσa, one_mul, one_mul]
      exact (BalancedPairContinuation.add_le_of_sq_add_sq_eq hη
        (hfx (sq j)).1).2.2.1
    have h1 : ∑ k ∈ Finset.range (m + 1), (‖(pt σ (sq j) (k + 1 + 1) - pt σ (sq j) (k + 1)).1‖ +
        ‖(pt σ (sq j) (k + 1 + 1) - pt σ (sq j) (k + 1)).2‖) =
        ∑ k ∈ Finset.range (m + 1), (‖gzs (sq j) (k + 1) - gzs (sq j) k‖ +
          ‖gws (sq j) (k + 1) - gws (sq j) k‖) :=
      Finset.sum_congr rfl fun k _ => by rw [hpt2]
    rw [h1]
    have hNj : 4 * η ^ 2 * ((j : ℝ) + 1) ≤ ‖(sq j).2.2.2.1 + 2 * (ζs (sq j)).1‖ ^ 2 +
        ‖(sq j).2.2.2.2 + 2 * (ζs (sq j)).2‖ ^ 2 := by
      have := hN (j + 1)
      rw [hsq] at this
      push_cast at this
      exact this
    have hs : 0 < √((j : ℝ) + 1) := sqrt_pos.2 (by positivity)
    have hr : 2 * η * √((j : ℝ) + 1) ≤ √(‖(sq j).2.2.2.1 + 2 * (ζs (sq j)).1‖ ^ 2 +
        ‖(sq j).2.2.2.2 + 2 * (ζs (sq j)).2‖ ^ 2) := by
      apply le_sqrt_of_sq_le
      rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
      linarith
    have hLb : Ls (sq j) ≤ 21 * (1 / √((j : ℝ) + 1)) := le_of_mul_sqrt_le hη hs hr hL
    linarith
  have hηn : η * n ≤ 56 / 100 * √n := by
    refine mul_natCast_le hη hη' fun h0 => ?_
    have h1 := hlt (n - 1) (by omega)
    have h2 := hN (n - 1)
    have h3 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub h0]
      simp
    rw [h3] at h2
    linarith
  have hsumσ : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (m + 2),
        (‖(pt σ (sq j) (k + 1) - pt σ (sq j) k).1‖ +
          ‖(pt σ (sq j) (k + 1) - pt σ (sq j) k).2‖) ≤ 43 * √n := by
    intro σ hσ
    calc ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (m + 2),
          (‖(pt σ (sq j) (k + 1) - pt σ (sq j) k).1‖ +
            ‖(pt σ (sq j) (k + 1) - pt σ (sq j) k).2‖)
        ≤ ∑ j ∈ Finset.range n, (1785 / 1000 * η + 21 * (1 / √((j : ℝ) + 1))) :=
          Finset.sum_le_sum fun j hj => hcost σ hσ j (Finset.mem_range.1 hj)
      _ = n * (1785 / 1000 * η) + 21 * ∑ j ∈ Finset.range n, 1 / √((j : ℝ) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.mul_sum]
      _ ≤ 43 * √n := by
          have := AntipodalStateGrowth.sum_range_one_div_sqrt_le n
          have e : (n : ℝ) * (1785 / 1000 * η) = 1785 / 1000 * (η * n) := by ring
          rw [e]
          linarith [sqrt_nonneg (n : ℝ)]
  refine ⟨n, fun j k => pt 1 (sq j) k, fun j k => pt (-1) (sq j) k, fun j k => ys (sq j) k, hnJ,
    ?_, ?_, rfl, fun j => ⟨?_, ?_, ?_⟩, fun j k => ?_, fun j hj k hk t ht =>
      ⟨hnear 1 (Or.inl rfl) j hj k hk t ht, hnear (-1) (Or.inr rfl) j hj k hk t ht⟩,
    hsumσ 1 (Or.inl rfl), hsumσ (-1) (Or.inr rfl), ?_⟩
  · change (z₀ + ((1 / 2 : ℝ) : ℂ) * 0, w₀ + ((1 / 2 : ℝ) : ℂ) * 0) = (z₀, w₀)
    simp
  · change (z₀ + ((-1 / 2 : ℝ) : ℂ) * 0, w₀ + ((-1 / 2 : ℝ) : ℂ) * 0) = (z₀, w₀)
    simp
  · change pt 1 (sq (j + 1)) 0 = pt 1 (sq j) (m + 2)
    rw [hsq]
  · change pt (-1) (sq (j + 1)) 0 = pt (-1) (sq j) (m + 2)
    rw [hsq]
  · change ys (sq (j + 1)) 0 = ys (sq j) (m + 2)
    rw [hsq]
    rfl
  · rcases k with _ | k
    · have e1 : pt 1 (sq j) 1 - pt 1 (sq j) 0 = ζs (sq j) := by
        rw [hpt1]
        simp
      have e2 : pt (-1) (sq j) 1 - pt (-1) (sq j) 0 = -ζs (sq j) := by
        rw [hpt1]
        exact Prod.ext (by simp) (by simp)
      constructor
      · change Φ (sq j).1 (ζs (sq j)) = Φ (sq j).1 (pt 1 (sq j) 1 - pt 1 (sq j) 0)
        rw [e1]
      · change Φ (sq j).1 (ζs (sq j)) = Φ (sq j).1 (pt (-1) (sq j) 1 - pt (-1) (sq j) 0)
        rw [e2]
        exact (hfx (sq j)).2.1
    · constructor
      · change Φ (ys (sq j) (k + 1)) (incs (sq j) (k + 1)) =
          Φ (ys (sq j) (k + 1)) (pt 1 (sq j) (k + 1 + 1) - pt 1 (sq j) (k + 1))
        rw [hpt2]
      · change Φ (ys (sq j) (k + 1)) (incs (sq j) (k + 1)) =
          Φ (ys (sq j) (k + 1)) (pt (-1) (sq j) (k + 1 + 1) - pt (-1) (sq j) (k + 1))
        rw [hpt2]
  · have e : pt 1 (sq n) 0 - pt (-1) (sq n) 0 = ((sq n).2.2.2.1, (sq n).2.2.2.2) := by
      change ((sq n).2.1 + ((1 / 2 : ℝ) : ℂ) * (sq n).2.2.2.1,
          (sq n).2.2.1 + ((1 / 2 : ℝ) : ℂ) * (sq n).2.2.2.2) -
        ((sq n).2.1 + ((-1 / 2 : ℝ) : ℂ) * (sq n).2.2.2.1,
          (sq n).2.2.1 + ((-1 / 2 : ℝ) : ℂ) * (sq n).2.2.2.2) = _
      rw [Prod.mk_sub_mk]
      congr 1 <;> · push_cast; ring
    change min (2 * η * √J) (1 / 4 - 2 * η) ≤
      √(‖(pt 1 (sq n) 0 - pt (-1) (sq n) 0).1‖ ^ 2 + ‖(pt 1 (sq n) 0 - pt (-1) (sq n) 0).2‖ ^ 2)
    rw [e]
    rcases Nat.find_spec hex with h | h
    · exact (min_le_right _ _).trans (le_sqrt_of_sq_le h.le)
    · refine (min_le_left _ _).trans (le_sqrt_of_sq_le ?_)
      have h2 := hN n
      rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg J)]
      rw [hn, h] at h2
      rw [hn, h]
      linarith

/-- The statement of `exists_runs_rankOne_state` can be applied: the method that keeps the
first coordinates `(Re z, Im z, Re w)` of the data (a state in `ℝ³`, linear in the increment)
does not separate `ζ = (0, i η)` from `-ζ`. -/
example : ∃ (n : ℕ) (a b : ℕ → ℕ → ℂ × ℂ), n ≤ 100 ∧ a 0 0 = (1 / 2, 1 / 2) ∧
    b 0 0 = (1 / 2, 1 / 2) ∧
    min (2 * (1 / 100 : ℝ) * √(100 : ℕ)) (1 / 4 - 2 * (1 / 100)) ≤
      √(‖(a n 0 - b n 0).1‖ ^ 2 + ‖(a n 0 - b n 0).2‖ ^ 2) := by
  obtain ⟨n, a, b, y, h1, h2, h3, -, -, -, -, -, -, h4⟩ := exists_runs_rankOne_state
    (S := ℝ × ℝ × ℝ) (fun Y Δ => (Y.1 + Δ.1.re, Y.2.1 + Δ.1.im, Y.2.2 + Δ.2.re))
    (η := 1 / 100) (by norm_num) le_rfl (m := 400) (by norm_num)
    (fun Y => ⟨(0, ((1 / 100 : ℝ) : ℂ) * Complex.I), by simp, by simp⟩) (0, 0, 0)
    (z₀ := 1 / 2) (w₀ := 1 / 2) (by simp) (by simp) 100
  exact ⟨n, a, b, h1, h2, h3, h4⟩

end LeanDLRA.RankOneStateGrowth
