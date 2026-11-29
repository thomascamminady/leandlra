import LeanDLRA.Research.AntipodalStateGrowth
import LeanDLRA.LinearAlgebra.Frobenius.Defs

/-!
# Two data with one state: an exact common continuation from a splitting

`LeanDLRA/Research/AntipodalStateGrowth.lean` builds, for a method `Φ : S → E → S` that sees the
data through increments, two data with the same state whose distance grows by antipodal
increments `±ζ`; the common increment that brings the pair back to the admissible data is a
hypothesis there. This file supplies such a continuation for matrices with `r + 1` rows and
rank at most `r`, for every antipodal increment and with no condition on its direction.

A matrix `A` with `r + 1` rows has rank at most `r` as soon as some nonzero row vector `l`
satisfies `l ᵥ* A = 0`. Fix two such vectors `lX`, `lY` and a square matrix `M` with
`lX ᵥ* M = -lX` and `lY ᵥ* M = lY` (for instance the reflection `Π₊ - Π₋` of a splitting of
the plane of `lX` and `lY` into two lines). If `lX ᵥ* A = 0` and `lY ᵥ* B = 0`, then after the
antipodal increments `A + ζ`, `B - ζ` the common increment `M * ζ` restores both conditions:
`lX ᵥ* (A + ζ + M * ζ) = 0` and `lY ᵥ* (B - ζ + M * ζ) = 0`. Along the segment of the common
increment, `lX ᵥ* (A + ζ + t • (M * ζ)) = (1 - t) • (lX ᵥ* ζ)`, and a matrix `X` is at
Frobenius distance `‖lX ᵥ* X‖₂` from a matrix annihilated by the unit vector `lX`. Together, for
unit vectors `lX`, `lY` the points of the two segments are at Frobenius distance
`(1 - t) ‖lX ᵥ* ζ‖₂` and `(1 - t) ‖lY ᵥ* ζ‖₂` from matrices annihilated by `lX` and by `lY`,
which have rank at most `r`. Since `‖l ᵥ* ζ‖₂ ≤ ‖ζ‖` for a unit vector `l` (the Cauchy–Schwarz
inequality, not stated here), both data stay within `‖ζ‖` of the matrices of rank at most `r`.
The cost of the continuation is `‖M * ζ‖ ≤ ‖M‖ ‖ζ‖` in the Frobenius norm.

With `AntipodalStateGrowth.exists_antipodal_increment` this gives, for every method with an
antipodal collision at every state, two sequences of data of rank at most `r` with the same
states, common increments `M * ζ`, and squared distance at least `‖A₀ - B₀‖² + 4 η² j` after
`j` rounds. The matrix `M` is fixed here; choosing it along the difference of the two data so
that the data stay well conditioned is not part of this file.

## Main results

* `exists_runs_exact_continuation`: the rounds for an exact continuation `ζ ↦ T ζ` that
  preserves two sets of data, in any real inner product space.
* `rank_lt_of_vecMul_eq_zero`: a matrix with a nonzero left null vector has rank less than
  its number of rows.
* `vecMul_add_add_mul_eq_zero`, `vecMul_sub_add_mul_eq_zero`: the common increment `M * ζ`
  restores the two left null vectors.
* `vecMul_add_add_smul_mul`, `vecMul_sub_add_smul_mul`: the left products along the segment.
* `exists_vecMul_eq_zero_norm_sub_sq_eq`: the distance to the matrices annihilated by a unit
  vector.
* `exists_vecMul_eq_zero_norm_sub_sq_eq_of_segment`: the two combined, for both data along the
  segment of the common increment.
* `exists_runs_rank_le`: the rounds for matrices with `r + 1` rows and rank at most `r`.
* `mul_sub_mul_eq_of_tangent`, `rank_le_and_mul_sub_mul_eq_of_tangent`: for any shape, the
  two products attached to frames `H`, `R` and a difference `D` tangent at `H * R` have rank
  at most `r` and differ by `D`.
-/

open scoped Matrix LeanDLRA.Frobenius

namespace LeanDLRA.SplittingContinuation

open LeanDLRA.AntipodalStateGrowth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Type*}

/-- The rounds with an exact continuation. Let every state fail to separate some increment of
norm `η` from its negative, and let `T` be a map with `‖T ζ‖ ≤ C ‖ζ‖` such that for data
`A ∈ GX`, `B ∈ GY` and every `ζ` the pair `A + ζ + T ζ`, `B - ζ + T ζ` lies in `GX`, `GY` again.
Then there are two data with nodes `a j`, `a' j` and `b j`, `b' j` and the same states `y j`,
`y' j`: from `a j` to `a' j` the first moves by an increment of norm `η` and the second by its
negative, then both move by `T` of that increment; `a j ∈ GX` and `b j ∈ GY` for all `j`, and
the squared distance after `j` rounds is at least `‖A₀ - B₀‖² + 4 η² j`. -/
theorem exists_runs_exact_continuation (Φ : S → E → S) {η C : ℝ} (T : E → E)
    (GX GY : E → Prop) (hBU : ∀ Y : S, ∃ ζ : E, ‖ζ‖ = η ∧ Φ Y ζ = Φ Y (-ζ))
    (hT : ∀ ζ : E, ‖T ζ‖ ≤ C * ‖ζ‖)
    (hG : ∀ A B ζ : E, GX A → GY B → GX (A + ζ + T ζ) ∧ GY (B - ζ + T ζ))
    (Y₀ : S) {A₀ B₀ : E} (hA : GX A₀) (hB : GY B₀) :
    ∃ (a a' b b' : ℕ → E) (y y' : ℕ → S), a 0 = A₀ ∧ b 0 = B₀ ∧ y 0 = Y₀ ∧
      (∀ j, ‖a' j - a j‖ = η ∧ b' j - b j = -(a' j - a j) ∧
        y' j = Φ (y j) (a' j - a j) ∧ y' j = Φ (y j) (b' j - b j) ∧
        a (j + 1) - a' j = T (a' j - a j) ∧ b (j + 1) - b' j = T (a' j - a j) ∧
        y (j + 1) = Φ (y' j) (a (j + 1) - a' j) ∧ y (j + 1) = Φ (y' j) (b (j + 1) - b' j) ∧
        ‖a (j + 1) - a' j‖ ≤ C * η ∧ GX (a j) ∧ GY (b j)) ∧
      ∀ j : ℕ, ‖A₀ - B₀‖ ^ 2 + 4 * η ^ 2 * j ≤ ‖a j - b j‖ ^ 2 := by
  classical
  have hstep : ∀ x : S × E × E, ∃ ζ : E, ‖ζ‖ = η ∧ Φ x.1 ζ = Φ x.1 (-ζ) ∧
      ‖x.2.1 - x.2.2‖ ^ 2 + 4 * η ^ 2 ≤ ‖(x.2.1 + ζ) - (x.2.2 - ζ)‖ ^ 2 := fun x =>
    exists_antipodal_increment (hBU x.1) x.2.1 x.2.2
  choose f hf using hstep
  let nxt : S × E × E → S × E × E := fun x =>
    (Φ (Φ x.1 (f x)) (T (f x)), x.2.1 + f x + T (f x), x.2.2 - f x + T (f x))
  let sq : ℕ → S × E × E := fun n => nxt^[n] (Y₀, A₀, B₀)
  have hsq : ∀ j, sq (j + 1) = nxt (sq j) := fun j => Function.iterate_succ_apply' nxt j _
  have ea : ∀ j, (sq (j + 1)).2.1 = (sq j).2.1 + f (sq j) + T (f (sq j)) := fun j => by
    rw [hsq]
  have eb : ∀ j, (sq (j + 1)).2.2 = (sq j).2.2 - f (sq j) + T (f (sq j)) := fun j => by
    rw [hsq]
  have ey : ∀ j, (sq (j + 1)).1 = Φ (Φ (sq j).1 (f (sq j))) (T (f (sq j))) := fun j => by
    rw [hsq]
  have hgood : ∀ j, GX (sq j).2.1 ∧ GY (sq j).2.2 := by
    intro j
    induction j with
    | zero => exact ⟨hA, hB⟩
    | succ j ih =>
      rw [ea, eb]
      exact hG _ _ _ ih.1 ih.2
  have hgrow : ∀ j : ℕ, ‖A₀ - B₀‖ ^ 2 + 4 * η ^ 2 * j ≤ ‖(sq j).2.1 - (sq j).2.2‖ ^ 2 := by
    intro j
    induction j with
    | zero => simp [sq]
    | succ j ih =>
      have h3 := (hf (sq j)).2.2
      have ed : (sq (j + 1)).2.1 - (sq (j + 1)).2.2 =
          ((sq j).2.1 + f (sq j)) - ((sq j).2.2 - f (sq j)) := by
        rw [ea, eb]
        abel
      rw [ed]
      push_cast
      linarith
  refine ⟨fun j => (sq j).2.1, fun j => (sq j).2.1 + f (sq j), fun j => (sq j).2.2,
    fun j => (sq j).2.2 - f (sq j), fun j => (sq j).1, fun j => Φ (sq j).1 (f (sq j)),
    rfl, rfl, rfl, fun j => ?_, hgrow⟩
  obtain ⟨h1, h2, -⟩ := hf (sq j)
  have e1 : (sq j).2.1 + f (sq j) - (sq j).2.1 = f (sq j) := by abel
  have e2 : (sq j).2.2 - f (sq j) - (sq j).2.2 = -f (sq j) := by abel
  have e3 : (sq (j + 1)).2.1 - ((sq j).2.1 + f (sq j)) = T (f (sq j)) := by
    rw [ea]
    abel
  have e4 : (sq (j + 1)).2.2 - ((sq j).2.2 - f (sq j)) = T (f (sq j)) := by
    rw [eb]
    abel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (hgood j).1, (hgood j).2⟩
  · rw [e1]
    exact h1
  · rw [e1, e2]
  · rw [e1]
  · rw [e2]
    exact h2
  · rw [e3, e1]
  · rw [e4, e1]
  · rw [e3]
    exact ey j
  · rw [e4]
    exact ey j
  · rw [e3]
    exact (hT _).trans_eq (by rw [h1])

/-- A real matrix with a nonzero left null vector has rank less than its number of rows. -/
theorem rank_lt_of_vecMul_eq_zero {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) {l : Fin p → ℝ}
    (hl : l ≠ 0) (h : l ᵥ* A = 0) : A.rank < p := by
  have hker : l ∈ LinearMap.ker Aᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, h]
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨l, hker⟩, fun h0 => hl (congrArg Subtype.val h0)⟩
  have hsum := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  rw [Module.finrank_fin_fun] at hsum
  have hr : Aᵀ.rank = Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) := rfl
  rw [← Matrix.rank_transpose, hr]
  omega

variable {p n : ℕ}

/-- If `l ᵥ* M = -l` and `l ᵥ* A = 0`, the increment `ζ` followed by `M * ζ` keeps the left
null vector `l`. -/
theorem vecMul_add_add_mul_eq_zero (M : Matrix (Fin p) (Fin p) ℝ) {l : Fin p → ℝ}
    (hl : l ᵥ* M = -l) {A : Matrix (Fin p) (Fin n) ℝ} (hA : l ᵥ* A = 0)
    (ζ : Matrix (Fin p) (Fin n) ℝ) : l ᵥ* (A + ζ + M * ζ) = 0 := by
  rw [Matrix.vecMul_add, Matrix.vecMul_add, hA, ← Matrix.vecMul_vecMul, hl, Matrix.neg_vecMul]
  simp

/-- If `l ᵥ* M = l` and `l ᵥ* B = 0`, the increment `-ζ` followed by `M * ζ` keeps the left
null vector `l`. -/
theorem vecMul_sub_add_mul_eq_zero (M : Matrix (Fin p) (Fin p) ℝ) {l : Fin p → ℝ}
    (hl : l ᵥ* M = l) {B : Matrix (Fin p) (Fin n) ℝ} (hB : l ᵥ* B = 0)
    (ζ : Matrix (Fin p) (Fin n) ℝ) : l ᵥ* (B - ζ + M * ζ) = 0 := by
  rw [Matrix.vecMul_add, Matrix.vecMul_sub, hB, ← Matrix.vecMul_vecMul, hl]
  simp

/-- Along the segment of the common increment `M * ζ` the left product with `l` is
`(1 - t) • (l ᵥ* ζ)`: it decreases linearly from that of the antipodal increment to zero. -/
theorem vecMul_add_add_smul_mul (M : Matrix (Fin p) (Fin p) ℝ) {l : Fin p → ℝ}
    (hl : l ᵥ* M = -l) {A : Matrix (Fin p) (Fin n) ℝ} (hA : l ᵥ* A = 0)
    (ζ : Matrix (Fin p) (Fin n) ℝ) (t : ℝ) :
    l ᵥ* (A + ζ + t • (M * ζ)) = (1 - t) • (l ᵥ* ζ) := by
  rw [Matrix.vecMul_add, Matrix.vecMul_add, hA, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, hl,
    Matrix.neg_vecMul]
  ext i
  simp
  ring

/-- The same for the second datum: the left product with `l` is `-(1 - t) • (l ᵥ* ζ)`. -/
theorem vecMul_sub_add_smul_mul (M : Matrix (Fin p) (Fin p) ℝ) {l : Fin p → ℝ}
    (hl : l ᵥ* M = l) {B : Matrix (Fin p) (Fin n) ℝ} (hB : l ᵥ* B = 0)
    (ζ : Matrix (Fin p) (Fin n) ℝ) (t : ℝ) :
    l ᵥ* (B - ζ + t • (M * ζ)) = -((1 - t) • (l ᵥ* ζ)) := by
  rw [Matrix.vecMul_add, Matrix.vecMul_sub, hB, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, hl]
  ext i
  simp
  ring

/-- A matrix `X` is at squared Frobenius distance `(l ᵥ* X) ⬝ᵥ (l ᵥ* X)` from a matrix with
the left null vector `l`, if `l ⬝ᵥ l = 1`. -/
theorem exists_vecMul_eq_zero_norm_sub_sq_eq {l : Fin p → ℝ} (hl : l ⬝ᵥ l = 1)
    (X : Matrix (Fin p) (Fin n) ℝ) :
    ∃ X' : Matrix (Fin p) (Fin n) ℝ, l ᵥ* X' = 0 ∧ ‖X - X'‖ ^ 2 = (l ᵥ* X) ⬝ᵥ (l ᵥ* X) := by
  refine ⟨X - Matrix.vecMulVec l (l ᵥ* X), ?_, ?_⟩
  · rw [Matrix.vecMul_sub, Matrix.vecMul_vecMulVec, hl, one_smul, sub_self]
  · have h1 : ∑ i, l i ^ 2 = 1 := by simpa [dotProduct, sq] using hl
    rw [sub_sub_cancel, LeanDLRA.Frobenius.norm_sq_eq_sum]
    simp only [Matrix.vecMulVec_apply, mul_pow]
    rw [← Finset.sum_mul_sum, h1, one_mul]
    simp [dotProduct, sq]

/-- Along the segments of the common increment both data stay close to matrices with the left
null vectors: for unit vectors `lX`, `lY` with `lX ᵥ* M = -lX`, `lY ᵥ* M = lY` and data with
`lX ᵥ* A = 0`, `lY ᵥ* B = 0`, the points `A + ζ + t • (M * ζ)` and `B - ζ + t • (M * ζ)` are
at squared Frobenius distance `(1 - t)² ((lX ᵥ* ζ) ⬝ᵥ (lX ᵥ* ζ))` and
`(1 - t)² ((lY ᵥ* ζ) ⬝ᵥ (lY ᵥ* ζ))` from matrices annihilated by `lX` and by `lY`. -/
theorem exists_vecMul_eq_zero_norm_sub_sq_eq_of_segment (M : Matrix (Fin p) (Fin p) ℝ)
    {lX lY : Fin p → ℝ} (hlX : lX ⬝ᵥ lX = 1) (hlY : lY ⬝ᵥ lY = 1) (hX : lX ᵥ* M = -lX)
    (hY : lY ᵥ* M = lY) {A B : Matrix (Fin p) (Fin n) ℝ} (hA : lX ᵥ* A = 0)
    (hB : lY ᵥ* B = 0) (ζ : Matrix (Fin p) (Fin n) ℝ) (t : ℝ) :
    ∃ X' Y' : Matrix (Fin p) (Fin n) ℝ, lX ᵥ* X' = 0 ∧ lY ᵥ* Y' = 0 ∧
      ‖A + ζ + t • (M * ζ) - X'‖ ^ 2 = (1 - t) ^ 2 * ((lX ᵥ* ζ) ⬝ᵥ (lX ᵥ* ζ)) ∧
      ‖B - ζ + t • (M * ζ) - Y'‖ ^ 2 = (1 - t) ^ 2 * ((lY ᵥ* ζ) ⬝ᵥ (lY ᵥ* ζ)) := by
  obtain ⟨X', hX', eX⟩ := exists_vecMul_eq_zero_norm_sub_sq_eq hlX (A + ζ + t • (M * ζ))
  obtain ⟨Y', hY', eY⟩ := exists_vecMul_eq_zero_norm_sub_sq_eq hlY (B - ζ + t • (M * ζ))
  refine ⟨X', Y', hX', hY', ?_, ?_⟩
  · rw [eX, vecMul_add_add_smul_mul M hX hA ζ t]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  · rw [eY, vecMul_sub_add_smul_mul M hY hB ζ t]
    simp only [neg_dotProduct, dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring

/-- The rounds for matrices with `r + 1` rows. Let every state fail to separate some increment
of Frobenius norm `η` from its negative, let `lX`, `lY` be nonzero row vectors and `M` a square
matrix with `lX ᵥ* M = -lX` and `lY ᵥ* M = lY`, and let the data start at `A₀`, `B₀` with
`lX ᵥ* A₀ = 0` and `lY ᵥ* B₀ = 0`. Then there are two data with nodes `a j`, `a' j` and `b j`,
`b' j` and the same states: an increment of norm `η` and its negative, then the common
increment `M * ζ` of norm at most `‖M‖ η`; all `a j` and `b j` have rank at most `r`, and the
squared distance after `j` rounds is at least `‖A₀ - B₀‖² + 4 η² j`. -/
theorem exists_runs_rank_le {r : ℕ} (Φ : S → Matrix (Fin (r + 1)) (Fin n) ℝ → S) {η : ℝ}
    (hBU : ∀ Y : S, ∃ ζ : Matrix (Fin (r + 1)) (Fin n) ℝ, ‖ζ‖ = η ∧ Φ Y ζ = Φ Y (-ζ))
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) {lX lY : Fin (r + 1) → ℝ} (hlX : lX ≠ 0)
    (hlY : lY ≠ 0) (hX : lX ᵥ* M = -lX) (hY : lY ᵥ* M = lY) (Y₀ : S)
    {A₀ B₀ : Matrix (Fin (r + 1)) (Fin n) ℝ} (hA : lX ᵥ* A₀ = 0) (hB : lY ᵥ* B₀ = 0) :
    ∃ (a a' b b' : ℕ → Matrix (Fin (r + 1)) (Fin n) ℝ) (y y' : ℕ → S),
      a 0 = A₀ ∧ b 0 = B₀ ∧ y 0 = Y₀ ∧
      (∀ j, ‖a' j - a j‖ = η ∧ b' j - b j = -(a' j - a j) ∧
        y' j = Φ (y j) (a' j - a j) ∧ y' j = Φ (y j) (b' j - b j) ∧
        a (j + 1) - a' j = M * (a' j - a j) ∧ b (j + 1) - b' j = M * (a' j - a j) ∧
        y (j + 1) = Φ (y' j) (a (j + 1) - a' j) ∧ y (j + 1) = Φ (y' j) (b (j + 1) - b' j) ∧
        ‖a (j + 1) - a' j‖ ≤ ‖M‖ * η ∧ (a j).rank ≤ r ∧ (b j).rank ≤ r) ∧
      ∀ j : ℕ, ‖A₀ - B₀‖ ^ 2 + 4 * η ^ 2 * j ≤ ‖a j - b j‖ ^ 2 := by
  obtain ⟨a, a', b, b', y, y', ha, hb, hy, H, hgrow⟩ :=
    exists_runs_exact_continuation Φ (C := ‖M‖) (fun ζ => M * ζ) (fun A => lX ᵥ* A = 0)
      (fun B => lY ᵥ* B = 0) hBU (fun ζ => LeanDLRA.Frobenius.norm_mul_le M ζ)
      (fun A B ζ hA' hB' =>
        ⟨vecMul_add_add_mul_eq_zero M hX hA' ζ, vecMul_sub_add_mul_eq_zero M hY hB' ζ⟩)
      Y₀ hA hB
  refine ⟨a, a', b, b', y, y', ha, hb, hy, fun j => ?_, hgrow⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := H j
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
    Nat.lt_succ_iff.1 (rank_lt_of_vecMul_eq_zero _ hlX h10),
    Nat.lt_succ_iff.1 (rank_lt_of_vecMul_eq_zero _ hlY h11)⟩

/-! ### The chart of pairs with a tangent difference

For matrices of any shape, a pair of matrices of rank at most `r` with a prescribed difference
`D` is given by a column frame `H`, a row frame `R` and the condition that `D` is tangent at
`H * R`: the part of `D` outside the column space of `H` has its rows in the row space of `R`,
written `(1 - H * Hᵀ) * D * Rᵀ * R = (1 - H * Hᵀ) * D`. No orthonormality of the frames is
needed for the two statements below. The two products are the values at `± 1/2` of the curve
`t ↦ (H + t (1 - H Hᵀ) D Rᵀ) (R + t Hᵀ D)`, which is linear in each factor; this is the usual
splitting of a tangent direction between the two factors and not a separate retraction. -/

/-- If `D` is tangent at `H * R`, the two products `(H ± ½ (1 - H Hᵀ) D Rᵀ) (R ± ½ Hᵀ D)`
differ by exactly `D`. -/
theorem mul_sub_mul_eq_of_tangent {m r : ℕ} (H : Matrix (Fin m) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin n) ℝ) (D : Matrix (Fin m) (Fin n) ℝ)
    (h : (1 - H * Hᵀ) * D * Rᵀ * R = (1 - H * Hᵀ) * D) :
    (H + (2 : ℝ)⁻¹ • ((1 - H * Hᵀ) * D * Rᵀ)) * (R + (2 : ℝ)⁻¹ • (Hᵀ * D)) -
      (H - (2 : ℝ)⁻¹ • ((1 - H * Hᵀ) * D * Rᵀ)) * (R - (2 : ℝ)⁻¹ • (Hᵀ * D)) = D := by
  have e : ∀ (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin n) ℝ),
      (H + (2 : ℝ)⁻¹ • A) * (R + (2 : ℝ)⁻¹ • B) - (H - (2 : ℝ)⁻¹ • A) * (R - (2 : ℝ)⁻¹ • B) =
        H * B + A * R := by
    intro A B
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul]
    module
  rw [e, h, ← Matrix.mul_assoc, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]

/-- The pair attached to a tangent difference: if `D` is tangent at `H * R` with `r` columns in
`H`, the two products `(H ± ½ (1 - H Hᵀ) D Rᵀ) (R ± ½ Hᵀ D)` have rank at most `r` and differ
by exactly `D`. -/
theorem rank_le_and_mul_sub_mul_eq_of_tangent {m r : ℕ} (H : Matrix (Fin m) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin n) ℝ) (D : Matrix (Fin m) (Fin n) ℝ)
    (h : (1 - H * Hᵀ) * D * Rᵀ * R = (1 - H * Hᵀ) * D) :
    ((H + (2 : ℝ)⁻¹ • ((1 - H * Hᵀ) * D * Rᵀ)) * (R + (2 : ℝ)⁻¹ • (Hᵀ * D))).rank ≤ r ∧
      ((H - (2 : ℝ)⁻¹ • ((1 - H * Hᵀ) * D * Rᵀ)) * (R - (2 : ℝ)⁻¹ • (Hᵀ * D))).rank ≤ r ∧
      (H + (2 : ℝ)⁻¹ • ((1 - H * Hᵀ) * D * Rᵀ)) * (R + (2 : ℝ)⁻¹ • (Hᵀ * D)) -
        (H - (2 : ℝ)⁻¹ • ((1 - H * Hᵀ) * D * Rᵀ)) * (R - (2 : ℝ)⁻¹ • (Hᵀ * D)) = D :=
  ⟨(Matrix.rank_mul_le_right _ _).trans
      ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin r)),
    (Matrix.rank_mul_le_right _ _).trans
      ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin r)),
    mul_sub_mul_eq_of_tangent H R D h⟩

/-- The hypotheses of `exists_runs_rank_le` can hold: `2 × 2` matrices, `r = 1`, the method
`Φ Y ζ = Y + ‖ζ‖` (it does not separate any increment from its negative), `η = 1/100`, the left
null vectors `(1, -2)` and `(1, 2)`, the matrix `M` with rows `(0, 2)` and `(1/2, 0)`, and the
starts with rows `(2, 0)`, `(1, 0)` and `(2, 0)`, `(-1, 0)`. The statement is the full
conclusion of the theorem for these arguments. -/
example : ∃ (a a' b b' : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y y' : ℕ → ℝ),
    a 0 = !![2, 0; 1, 0] ∧ b 0 = !![2, 0; -1, 0] ∧ y 0 = 0 ∧
    (∀ j, ‖a' j - a j‖ = 1 / 100 ∧ b' j - b j = -(a' j - a j) ∧
      y' j = y j + ‖a' j - a j‖ ∧ y' j = y j + ‖b' j - b j‖ ∧
      a (j + 1) - a' j = !![0, 2; 1 / 2, 0] * (a' j - a j) ∧
      b (j + 1) - b' j = !![0, 2; 1 / 2, 0] * (a' j - a j) ∧
      y (j + 1) = y' j + ‖a (j + 1) - a' j‖ ∧ y (j + 1) = y' j + ‖b (j + 1) - b' j‖ ∧
      ‖a (j + 1) - a' j‖ ≤ ‖(!![0, 2; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ)‖ * (1 / 100) ∧
      (a j).rank ≤ 1 ∧ (b j).rank ≤ 1) ∧
    ∀ j : ℕ, ‖(!![2, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) - !![2, 0; -1, 0]‖ ^ 2 +
      4 * (1 / 100 : ℝ) ^ 2 * j ≤ ‖a j - b j‖ ^ 2 :=
  exists_runs_rank_le (r := 1) (fun Y ζ => Y + ‖ζ‖) (η := 1 / 100)
    (fun Y => by
      obtain ⟨ζ, hζ⟩ := exists_norm_eq (Matrix (Fin 2) (Fin 2) ℝ)
        (by norm_num : (0 : ℝ) ≤ 1 / 100)
      exact ⟨ζ, hζ, by rw [norm_neg]⟩)
    !![0, 2; 1 / 2, 0] (lX := ![1, -2]) (lY := ![1, 2])
    (fun h => by simpa using congrFun h 0) (fun h => by simpa using congrFun h 0)
    (by ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two])
    (by ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two])
    0
    (by ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two])
    (by ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two])

/-- The hypothesis of `rank_le_and_mul_sub_mul_eq_of_tangent` (and of
`mul_sub_mul_eq_of_tangent`) can hold with a difference that does not vanish and does not lie
in the column space of `H`: `2 × 2` matrices, `r = 1`, `H` the first unit column, `R` the
first unit row, and `D` with the single entry `1` in the second row and the first column. The
two products are then the matrices with rows `(1, 0)`, `(1/2, 0)` and `(1, 0)`, `(-1/2, 0)`. -/
example : ∃ (H : Matrix (Fin 2) (Fin 1) ℝ) (R : Matrix (Fin 1) (Fin 2) ℝ)
    (D : Matrix (Fin 2) (Fin 2) ℝ), (1 - H * Hᵀ) * D ≠ 0 ∧
    ((H + (2 : ℝ)⁻¹ • ((1 - H * Hᵀ) * D * Rᵀ)) * (R + (2 : ℝ)⁻¹ • (Hᵀ * D))).rank ≤ 1 ∧
    ((H - (2 : ℝ)⁻¹ • ((1 - H * Hᵀ) * D * Rᵀ)) * (R - (2 : ℝ)⁻¹ • (Hᵀ * D))).rank ≤ 1 ∧
    (H + (2 : ℝ)⁻¹ • ((1 - H * Hᵀ) * D * Rᵀ)) * (R + (2 : ℝ)⁻¹ • (Hᵀ * D)) -
      (H - (2 : ℝ)⁻¹ • ((1 - H * Hᵀ) * D * Rᵀ)) * (R - (2 : ℝ)⁻¹ • (Hᵀ * D)) = D :=
  ⟨!![1; 0], !![1, 0], !![0, 0; 1, 0],
    fun h => by
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 0,
    rank_le_and_mul_sub_mul_eq_of_tangent _ _ _ (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two])⟩

/-- The hypotheses of `exists_vecMul_eq_zero_norm_sub_sq_eq_of_segment` (and so of
`vecMul_add_add_smul_mul`, `vecMul_sub_add_smul_mul` and
`exists_vecMul_eq_zero_norm_sub_sq_eq`, which its proof uses) can hold with left products that
do not vanish: `2 × 2` matrices, `M` diagonal with entries `-1`, `1`, the unit vectors
`lX = (1, 0)` and `lY = (0, 1)`, the data with rows `(0, 0)`, `(1, 0)` and `(1, 0)`, `(0, 0)`,
the increment `ζ` the identity matrix and `t = 1/2`. Both points are at squared distance `1/4`
from a matrix with the respective left null vector. -/
example : ∃ X' Y' : Matrix (Fin 2) (Fin 2) ℝ, ![1, 0] ᵥ* X' = 0 ∧ ![0, 1] ᵥ* Y' = 0 ∧
    ‖!![0, 0; 1, 0] + !![1, 0; 0, 1] + (1 / 2 : ℝ) • (!![-1, 0; 0, 1] * !![1, 0; 0, 1]) -
      X'‖ ^ 2 = 1 / 4 ∧
    ‖!![1, 0; 0, 0] - !![1, 0; 0, 1] + (1 / 2 : ℝ) • (!![-1, 0; 0, 1] * !![1, 0; 0, 1]) -
      Y'‖ ^ 2 = 1 / 4 := by
  obtain ⟨X', Y', hX', hY', eX, eY⟩ :=
    exists_vecMul_eq_zero_norm_sub_sq_eq_of_segment (p := 2) (n := 2) !![-1, 0; 0, 1]
      (lX := ![1, 0]) (lY := ![0, 1]) (by simp [dotProduct, Fin.sum_univ_two])
      (by simp [dotProduct, Fin.sum_univ_two])
      (by ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two])
      (by ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two])
      (A := !![0, 0; 1, 0]) (B := !![1, 0; 0, 0])
      (by ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two])
      (by ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two])
      !![1, 0; 0, 1] (1 / 2)
  refine ⟨X', Y', hX', hY', eX.trans ?_, eY.trans ?_⟩
  · norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

end LeanDLRA.SplittingContinuation
