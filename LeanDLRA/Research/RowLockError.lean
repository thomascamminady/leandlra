import LeanDLRA.Research.RowPairStateGrowth

/-!
# A state that keeps one row of the data: error bound without a restriction on the length

A matrix with two rows is a pair `(a, b)` of vectors of a real inner product space `E`
(`E = ℝⁿ` for `2 × n` matrices). It is within `κ` of the pairs of rank at most one as soon as
`b` is within `κ` of the line of `a`, and the Frobenius distance of two pairs with the same
first row is the distance of the second rows.

The method of this file carries the state `(a, y)` with `y` on the line of `a`, a pair of rank
at most one. It sees the data through the increments `(δ₁, δ₂)` of the two rows and maps

  `(a, y) ↦ (a + δ₁, p (y + δ₂))`,  `p x = (⟪a + δ₁, x⟫ / ‖a + δ₁‖²) (a + δ₁)`,

the orthogonal projection onto the line of the new first row. The first row of the state is the
first row of the data at every node, whatever the path.

* `norm_sub_le_of_rowLock`: if the first row of the data has norm at least `c > 0` at the nodes
  and the second row is within `κ` of the line of the first one at the nodes, then after `N`
  increments the second rows of data and state differ by at most
  `κ + (κ / c) ∑ ‖a (n + 1) - a n‖`. There is no condition on the size of the increments, on
  `N` or on the length of the path, and no term that is quadratic in the error.
* `norm_sub_le_of_rowLock_of_turn`: if moreover every step that turns the first row turns it
  by so much that `κ sin φ ≤ R (1 - |cos φ|)` (stated without angles), then the second rows
  differ by at most `κ + R` after any number of steps: for turns by a fixed angle `φ ≤ π/2`
  the error is at most `κ (1 + cot (φ/2))`, whatever the length.
* `inner_div_smul_add_eq_sub`: the method does not separate the increments `(0, z)` and
  `(0, -z)` when `z` is orthogonal to the first row, so it satisfies the antipodal hypothesis
  of `LeanDLRA/Research/RowPairStateGrowth.lean` at every state with `a ≠ 0` (in dimension at
  least two) and for every size of the increment.

The bound is for data whose first row stays away from zero, a proper subclass of the data of
`LeanDLRA/Research/RowPairStateGrowth.lean`, where the frame of the two rows makes quarter
turns. For `2 × 2` matrices of rank one `x vᵀ` the first row is `x₁ vᵀ`: the subclass consists of
the data whose column direction keeps a fixed angle from the second coordinate axis. On that
subclass the error of this method is at most `κ (1 + Λ / c)` for every length `Λ`, with `c` the
lower bound of the norm of the first row. Nothing is stated here for the other data, and nothing
about a lower bound on the subclass.
-/

open Finset

namespace LeanDLRA.RowLockError

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The projection onto the line of `a` does not increase the norm. -/
theorem norm_inner_div_smul_le {a : E} (ha : a ≠ 0) (x : E) :
    ‖(inner ℝ a x / ‖a‖ ^ 2) • a‖ ≤ ‖x‖ := by
  have hp : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h := abs_real_inner_le_norm a x
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp 2), div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos hp 2)]
  nlinarith [mul_le_mul_of_nonneg_right h hp.le]

/-- The projection onto the line of `a` of a vector orthogonal to `a₀` is at most
`‖w‖ ‖a - a₀‖ / ‖a‖`. -/
theorem norm_inner_div_smul_le_of_inner_eq_zero {a a₀ w : E} (ha : a ≠ 0)
    (h : inner ℝ a₀ w = 0) :
    ‖(inner ℝ a w / ‖a‖ ^ 2) • a‖ ≤ ‖w‖ * ‖a - a₀‖ / ‖a‖ := by
  have hp : 0 < ‖a‖ := norm_pos_iff.2 ha
  have e : inner ℝ a w = inner ℝ (a - a₀) w := by rw [inner_sub_left, h, sub_zero]
  have hi := abs_real_inner_le_norm (a - a₀) w
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp 2), e, div_mul_eq_mul_div,
    div_le_div_iff₀ (pow_pos hp 2) hp]
  nlinarith [mul_le_mul_of_nonneg_right hi (pow_pos hp 2).le]

/-- The remainder of the projection onto the line of `a` is orthogonal to `a`. -/
theorem inner_sub_inner_div_smul {a : E} (ha : a ≠ 0) (x : E) :
    inner ℝ a (x - (inner ℝ a x / ‖a‖ ^ 2) • a) = 0 := by
  have hp : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ha)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hp,
    sub_self]

/-- The method does not separate two increments of the second row that differ by the sign of a
vector orthogonal to the first row. -/
theorem inner_div_smul_add_eq_sub {a z : E} (y : E) (h : inner ℝ a z = 0) :
    (inner ℝ a (y + z) / ‖a‖ ^ 2) • a = (inner ℝ a (y - z) / ‖a‖ ^ 2) • a := by
  rw [inner_add_right, inner_sub_right, h, add_zero, sub_zero]

private theorem step_eq (a' b' b y w : E) :
    b' - (inner ℝ a' (y + (b' - b)) / ‖a'‖ ^ 2) • a' - (b' - (inner ℝ a' b' / ‖a'‖ ^ 2) • a') =
      (inner ℝ a' w / ‖a'‖ ^ 2) • a' + (inner ℝ a' (b - y - w) / ‖a'‖ ^ 2) • a' := by
  have e : inner ℝ a' (y + (b' - b)) =
      inner ℝ a' b' - (inner ℝ a' w + inner ℝ a' (b - y - w)) := by
    rw [← inner_add_right, ← inner_sub_right]
    congr 1
    abel
  rw [e]
  module

/-- **Error of the state that keeps the first row.** Let `(a n, b n)` be the two rows of the
data at the nodes and `(a n, y n)` the state: `y 0` is the projection of `b 0` onto the line of
`a 0`, and `y (n + 1)` is the projection of `y n + (b (n + 1) - b n)` onto the line of
`a (n + 1)`. If `‖a n‖ ≥ c > 0` and `b n` is within `κ` of the line of `a n` for all `n`, then

  `‖b N - y N‖ ≤ κ + (κ / c) ∑_{n < N} ‖a (n + 1) - a n‖`

for every `N`. -/
theorem norm_sub_le_of_rowLock {a b y : ℕ → E} {κ c : ℝ} (hc : 0 < c) (ha : ∀ n, c ≤ ‖a n‖)
    (hb : ∀ n, ‖b n - (inner ℝ (a n) (b n) / ‖a n‖ ^ 2) • a n‖ ≤ κ)
    (h0 : y 0 = (inner ℝ (a 0) (b 0) / ‖a 0‖ ^ 2) • a 0)
    (hy : ∀ n, y (n + 1) =
      (inner ℝ (a (n + 1)) (y n + (b (n + 1) - b n)) / ‖a (n + 1)‖ ^ 2) • a (n + 1))
    (N : ℕ) : ‖b N - y N‖ ≤ κ + κ / c * ∑ n ∈ range N, ‖a (n + 1) - a n‖ := by
  have hne : ∀ n, a n ≠ 0 := fun n h => by
    have := ha n
    rw [h, norm_zero] at this
    linarith
  have hκ : 0 ≤ κ := (norm_nonneg _).trans (hb 0)
  obtain ⟨w, hw⟩ : ∃ w : ℕ → E, ∀ n, w n = b n - (inner ℝ (a n) (b n) / ‖a n‖ ^ 2) • a n :=
    ⟨_, fun _ => rfl⟩
  have hwκ : ∀ n, ‖w n‖ ≤ κ := fun n => by rw [hw n]; exact hb n
  have key : ∀ M, ‖b M - y M - w M‖ ≤ κ / c * ∑ n ∈ range M, ‖a (n + 1) - a n‖ := by
    intro M
    induction M with
    | zero => simp [hw 0, h0]
    | succ n ih =>
      have hp : 0 < ‖a (n + 1)‖ := norm_pos_iff.2 (hne (n + 1))
      have h1 : ‖(inner ℝ (a (n + 1)) (w n) / ‖a (n + 1)‖ ^ 2) • a (n + 1)‖ ≤
          κ / c * ‖a (n + 1) - a n‖ := by
        have ho : inner ℝ (a n) (w n) = 0 := by
          rw [hw n]
          exact inner_sub_inner_div_smul (hne n) _
        refine (norm_inner_div_smul_le_of_inner_eq_zero (hne (n + 1)) ho).trans ?_
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hp hc]
        have h2 := mul_le_mul (hwκ n) (ha (n + 1)) hc.le hκ
        nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (a (n + 1) - a n))]
      have h3 := norm_inner_div_smul_le (hne (n + 1)) (b n - y n - w n)
      rw [hw (n + 1), hy n, step_eq (a (n + 1)) (b (n + 1)) (b n) (y n) (w n), sum_range_succ,
        mul_add]
      exact (norm_add_le _ _).trans (by linarith)
  have e : b N - y N = b N - y N - w N + w N := by abel
  rw [e]
  exact (norm_add_le _ _).trans (by linarith [key N, hwκ N])

/-- **Error of the state that keeps the first row, bound without the length.** In the
situation of `norm_sub_le_of_rowLock`, suppose that at every step the distance of the new first
row from the line of the old one, times `κ`, is at most `R` times the difference between the
norm of the new first row and the norm of its projection onto that line (for a turn by the angle
`φ` this reads `κ sin φ ≤ R (1 - |cos φ|)`, that is `R ≥ κ cot (φ/2)` for `0 < φ ≤ π/2`; a
step that does not turn the first row satisfies it for every `R`). Then
`‖b N - y N‖ ≤ κ + R` for every `N`. -/
theorem norm_sub_le_of_rowLock_of_turn {a b y : ℕ → E} {κ R : ℝ} (hR0 : 0 ≤ R)
    (ha : ∀ n, a n ≠ 0)
    (hb : ∀ n, ‖b n - (inner ℝ (a n) (b n) / ‖a n‖ ^ 2) • a n‖ ≤ κ)
    (h0 : y 0 = (inner ℝ (a 0) (b 0) / ‖a 0‖ ^ 2) • a 0)
    (hy : ∀ n, y (n + 1) =
      (inner ℝ (a (n + 1)) (y n + (b (n + 1) - b n)) / ‖a (n + 1)‖ ^ 2) • a (n + 1))
    (hR : ∀ n, κ * ‖a (n + 1) - (inner ℝ (a n) (a (n + 1)) / ‖a n‖ ^ 2) • a n‖ ≤
      R * (‖a (n + 1)‖ - |inner ℝ (a n) (a (n + 1))| / ‖a n‖))
    (N : ℕ) : ‖b N - y N‖ ≤ κ + R := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → E, ∀ n, w n = b n - (inner ℝ (a n) (b n) / ‖a n‖ ^ 2) • a n :=
    ⟨_, fun _ => rfl⟩
  have hwκ : ∀ n, ‖w n‖ ≤ κ := fun n => by rw [hw n]; exact hb n
  have key : ∀ M, ∃ lam : ℝ, b M - y M - w M = lam • a M ∧ ‖lam • a M‖ ≤ R := by
    intro M
    induction M with
    | zero => exact ⟨0, by simp [hw 0, h0], by simpa using hR0⟩
    | succ n ih =>
      obtain ⟨lam, hl, hn⟩ := ih
      have hp : 0 < ‖a (n + 1)‖ := norm_pos_iff.2 (ha (n + 1))
      have hm : 0 < ‖a n‖ := norm_pos_iff.2 (ha n)
      obtain ⟨D, hD⟩ : ∃ D : ℝ,
          D = ‖a (n + 1) - (inner ℝ (a n) (a (n + 1)) / ‖a n‖ ^ 2) • a n‖ := ⟨_, rfl⟩
      obtain ⟨i, hi⟩ : ∃ i : ℝ, i = |inner ℝ (a n) (a (n + 1))| := ⟨_, rfl⟩
      have hD0 : 0 ≤ D := by rw [hD]; exact norm_nonneg _
      have hi0 : 0 ≤ i := by rw [hi]; exact abs_nonneg _
      refine ⟨inner ℝ (a (n + 1)) (w n) / ‖a (n + 1)‖ ^ 2 +
        inner ℝ (a (n + 1)) (lam • a n) / ‖a (n + 1)‖ ^ 2, ?_, ?_⟩
      · rw [hw (n + 1), hy n, step_eq (a (n + 1)) (b (n + 1)) (b n) (y n) (w n), hl, add_smul]
      · rw [add_smul]
        have ho : inner ℝ ((inner ℝ (a n) (a (n + 1)) / ‖a n‖ ^ 2) • a n) (w n) = 0 := by
          rw [real_inner_smul_left, hw n, inner_sub_inner_div_smul (ha n), mul_zero]
        have h1 := norm_inner_div_smul_le_of_inner_eq_zero (ha (n + 1)) ho
        rw [← hD] at h1
        have h1' : ‖w n‖ * D / ‖a (n + 1)‖ ≤ κ * D / ‖a (n + 1)‖ := by
          rw [div_le_div_iff_of_pos_right hp]
          exact mul_le_mul_of_nonneg_right (hwκ n) hD0
        have h2 : ‖(inner ℝ (a (n + 1)) (lam • a n) / ‖a (n + 1)‖ ^ 2) • a (n + 1)‖ ≤
            R * (i / ‖a n‖) / ‖a (n + 1)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp 2),
            real_inner_smul_right, abs_mul, real_inner_comm (a n) (a (n + 1)), ← hi,
            div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hp 2) hp]
          rw [norm_smul, Real.norm_eq_abs] at hn
          have h3 : |lam| ≤ R / ‖a n‖ := by rw [le_div_iff₀ hm]; exact hn
          have h4 := mul_le_mul_of_nonneg_right h3 hi0
          have h5 : R / ‖a n‖ * i = R * (i / ‖a n‖) := by ring
          nlinarith [mul_le_mul_of_nonneg_right h4 (pow_pos hp 2).le]
        have h6 := hR n
        rw [← hD, ← hi] at h6
        have h7 : κ * D / ‖a (n + 1)‖ + R * (i / ‖a n‖) / ‖a (n + 1)‖ ≤ R := by
          rw [← add_div, div_le_iff₀ hp]
          linarith [mul_sub R ‖a (n + 1)‖ (i / ‖a n‖)]
        exact (norm_add_le _ _).trans (by linarith)
  obtain ⟨lam, hl, hn⟩ := key N
  have e : b N - y N = lam • a N + w N := by rw [← hl]; abel
  rw [e]
  exact (norm_add_le _ _).trans (by linarith [hwκ N])

/-- The hypotheses of `norm_sub_le_of_rowLock` hold for a path in the plane `ℂ` whose first
row turns from `1` to `i` (`κ = c = 1`): the data are `(1, i)` and then `(i, 1 + i)`, the
state is `(1, 0)` and then `(i, 0)`, and the error `‖1 + i‖ = √2` after the turn is larger
than `κ`. -/
example (N : ℕ) :
    ‖(if N = 0 then Complex.I else 1 + Complex.I) - (0 : ℂ)‖ ≤
      1 + 1 / 1 * ∑ n ∈ range N,
        ‖(if n + 1 = 0 then (1 : ℂ) else Complex.I) - (if n = 0 then (1 : ℂ) else Complex.I)‖ := by
  refine norm_sub_le_of_rowLock (a := fun n => if n = 0 then (1 : ℂ) else Complex.I)
    (b := fun n => if n = 0 then Complex.I else 1 + Complex.I) (y := fun _ => (0 : ℂ))
    one_pos ?_ ?_ ?_ ?_ N
  · intro n
    by_cases h : n = 0 <;> simp [h]
  · intro n
    by_cases h : n = 0 <;> simp [h, Complex.inner]
  · simp [Complex.inner]
  · intro n
    by_cases h : n = 0 <;> simp [h, Complex.inner]

/-- The hypotheses of `norm_sub_le_of_rowLock_of_turn` hold for the same path with
`κ = R = 1`: the quarter turn of the first row satisfies `κ · 1 ≤ R (1 - 0)`, the steps
without a turn satisfy `0 ≤ 0`. -/
example (N : ℕ) :
    ‖(if N = 0 then Complex.I else 1 + Complex.I) - (0 : ℂ)‖ ≤ 1 + 1 := by
  refine norm_sub_le_of_rowLock_of_turn (a := fun n => if n = 0 then (1 : ℂ) else Complex.I)
    (b := fun n => if n = 0 then Complex.I else 1 + Complex.I) (y := fun _ => (0 : ℂ))
    zero_le_one ?_ ?_ ?_ ?_ ?_ N
  · intro n
    by_cases h : n = 0 <;> simp [h]
  · intro n
    by_cases h : n = 0 <;> simp [h, Complex.inner]
  · simp [Complex.inner]
  · intro n
    by_cases h : n = 0 <;> simp [h, Complex.inner]
  · intro n
    by_cases h : n = 0 <;> simp [h, Complex.inner]

end LeanDLRA.RowLockError
