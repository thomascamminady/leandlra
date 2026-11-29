import LeanDLRA.LinearAlgebra.SVD.TruncationDeriv
import LeanDLRA.Research.PlainTruncationRank

/-!
# Ranks of the truncated backward Euler run in two commuting classes

Setting as in `LeanDLRA.PlainTruncationRank`: the Sylvester problem `A' = -(P A + A Q) + F`,
backward Euler with step `h`, and a scheme that truncates the singular value decomposition of
every step: `Ŷ_{j+1} + h (P Ŷ_{j+1} + Ŷ_{j+1} Q) = Y_j + h F` and `Y_{j+1} = T_{k_j}(Ŷ_{j+1})`,
with `T_r(A) = A V_r V_rᵀ` the library's truncation (`EckartYoung.truncation`). The plain scheme
takes `k_j = rank_θ(Ŷ_{j+1})`; `X_j` is the untruncated run with `X_0 = Y_0`. For general data the
comparison `rank Y_j ≤ rank_δ(X_j)` fails with every fraction `δ` of `θ`
(`PlainTruncationRank.exists_plain_rank_gt_rank`); the question is whether an additive constant
depending only on the ranks of `Y_0` and `F` repairs it. This file answers it in two classes.

## One side of the operator is scalar

If `P = α 1`, the step is the right multiplication of `Y_j + h F` by the inverse of
`(1 + h α) 1 + h Q`, and the truncation is a right multiplication too, so every iterate has its
column space in `col Y_0 + col F` (`range_mulVecLin_le_of_left_scalar_run`). If `Q = β 1`, the
step is a left multiplication, and the truncation keeps the kernel: `A x = 0` implies
`A V_r V_rᵀ x = 0` (`ker_mulVecLin_le_ker_truncation`), because `V_rᵀ x` is annihilated by the
diagonal of squared singular values. So every iterate has `ker Y_0 ∩ ker F` in its kernel.
Either way `rank Y_j ≤ rank Y_0 + rank F` for all `j`, for every step size, every truncation
rank, every number of steps, every size and every norm of the operator on the other side
(`rank_le_rank_add_rank_of_left_scalar_run`, `rank_le_rank_add_rank_of_right_scalar_run`,
`rank_le_rank_add_rank_of_plain_run_of_scalar_side`): the excess over `rank_δ(X_j)` is at most
`rank Y_0 + rank F` for every `δ`.

## Decoupled modes

If `P`, `Q`, `F` and the iterates are diagonal and the truncation keeps or removes diagonal
entries (hypotheses, as in `PlainTruncationRank.rank_le_epsRank_of_decoupled_run`), every mode
outside a set `S` that starts on the side of its forcing is dominated by the untruncated run,
and the modes in `S` cost at most one rank each: `rank Y_j ≤ rank_θ(X_j) + #S` with the full
tolerance (`rank_le_epsRank_add_card_of_decoupled_run`). With `Y_0 = X_0`, the modes that start
on the wrong side are those with `f_i x_{0,i} < 0`, at most `min(rank F, rank X_0)` of them
(`rank_le_epsRank_add_min_of_decoupled_run`). One mode suffices for the excess one: the scalar
instance at the end has `rank Y_2 = 1` and `rank_1(X_2) = 0`.
-/

open Matrix
open scoped LeanDLRA.Frobenius

namespace LeanDLRA.PlainCommutingRank

open LeanDLRA.EckartYoung

variable {m n : Type*}

/-! ### Column space and kernel of the truncated singular value decomposition -/

section Gram

variable [Fintype m] [Fintype n]

/-- If `Aᵀ A V = V diag(d)` and `Vᵀ V = 1`, then `A V Vᵀ` vanishes on the kernel of `A`: the
vector `w = Vᵀ x` satisfies `diag(d) w = Vᵀ Aᵀ A x = 0`, and `‖A V w‖² = wᵀ diag(d) w`. -/
theorem mul_mulVec_transpose_mulVec_eq_zero {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix m n ℝ} {V : Matrix n k ℝ} {d : k → ℝ} (hAV : Aᵀ * A * V = V * diagonal d)
    (hVV : Vᵀ * V = 1) {x : n → ℝ} (hx : A *ᵥ x = 0) : (A * V) *ᵥ (Vᵀ *ᵥ x) = 0 := by
  have h1 : Vᵀ * (Aᵀ * A) = diagonal d * Vᵀ := by
    have h := congrArg transpose hAV
    simpa only [transpose_mul, transpose_transpose, diagonal_transpose] using h
  have hDw : diagonal d *ᵥ (Vᵀ *ᵥ x) = 0 := by
    rw [mulVec_mulVec, ← h1, ← mulVec_mulVec, ← mulVec_mulVec, hx, mulVec_zero, mulVec_zero]
  have hG : (A * V)ᵀ * (A * V) = diagonal d := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hAV, ← Matrix.mul_assoc, hVV,
      Matrix.one_mul]
  have hy : ((A * V) *ᵥ (Vᵀ *ᵥ x)) ⬝ᵥ ((A * V) *ᵥ (Vᵀ *ᵥ x)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hG, hDw, zero_dotProduct]
  exact dotProduct_self_eq_zero.mp hy

end Gram

section Truncation

variable [Fintype m] [Fintype n] [DecidableEq n]

/-- The truncated singular value decomposition `A V_r V_rᵀ` has its column space in that of `A`. -/
theorem range_mulVecLin_truncation_le (A : Matrix m n ℝ) (r : ℕ) :
    LinearMap.range (truncation A r).mulVecLin ≤ LinearMap.range A.mulVecLin := by
  rw [truncation_eq_mul_topRightSingularVectors, Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

/-- The truncated singular value decomposition `A V_r V_rᵀ` vanishes on the kernel of `A`. -/
theorem ker_mulVecLin_le_ker_truncation (A : Matrix m n ℝ) (r : ℕ) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker (truncation A r).mulVecLin := by
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
  rw [truncation_eq_mul_topRightSingularVectors, ← Matrix.mul_assoc, ← mulVec_mulVec]
  exact mul_mulVec_transpose_mulVec_eq_zero (transpose_mul_self_mul_topRightSingularVectors A r)
    (transpose_mul_topRightSingularVectors A r) hx

end Truncation

/-! ### Column spaces and kernels of sums -/

section Sums

variable [Fintype n]

/-- The column space of `A + c • B` lies in the sum of those of `A` and `B`. -/
theorem range_mulVecLin_add_smul_le (A B : Matrix m n ℝ) (c : ℝ) :
    LinearMap.range (A + c • B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
  rintro _ ⟨x, rfl⟩
  rw [Matrix.mulVecLin_apply, add_mulVec, smul_mulVec]
  exact Submodule.add_mem_sup ⟨x, rfl⟩ (Submodule.smul_mem _ c ⟨x, rfl⟩)

/-- The kernel of `A + c • B` contains the common kernel of `A` and `B`. -/
theorem ker_inf_le_ker_mulVecLin_add_smul (A B : Matrix m n ℝ) (c : ℝ) :
    LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin ≤
      LinearMap.ker (A + c • B).mulVecLin := by
  intro x hx
  obtain ⟨hA, hB⟩ := Submodule.mem_inf.mp hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hA hB
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, add_mulVec, smul_mulVec, hA, hB, smul_zero,
    add_zero]

end Sums

/-! ### Runs with a scalar operator on one side -/

section Runs

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- With `P = α 1` the backward Euler equation is a right multiplication. -/
theorem mul_eq_of_left_scalar {α h : ℝ} {Q : Matrix n n ℝ} {Yh Z : Matrix m n ℝ}
    (hYh : Yh + h • ((α • (1 : Matrix m m ℝ)) * Yh + Yh * Q) = Z) :
    Yh * ((1 + h * α) • (1 : Matrix n n ℝ) + h • Q) = Z := by
  rw [← hYh]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  module

/-- With `Q = β 1` the backward Euler equation is a left multiplication. -/
theorem mul_eq_of_right_scalar {β h : ℝ} {P : Matrix m m ℝ} {Yh Z : Matrix m n ℝ}
    (hYh : Yh + h • (P * Yh + Yh * (β • (1 : Matrix n n ℝ))) = Z) :
    ((1 + h * β) • (1 : Matrix m m ℝ) + h • P) * Yh = Z := by
  rw [← hYh]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  module

/-- **Column spaces with `P = α 1`.** If `(1 + h α) 1 + h Q` is invertible, every iterate of a
truncated backward Euler run (any truncation ranks `k_j`) has its column space in
`col Y_0 + col F`. -/
theorem range_mulVecLin_le_of_left_scalar_run {α h : ℝ} {Q : Matrix n n ℝ} {F : Matrix m n ℝ}
    {N : ℕ} {Y Yh : ℕ → Matrix m n ℝ} {k : ℕ → ℕ}
    (hM : IsUnit ((1 + h * α) • (1 : Matrix n n ℝ) + h • Q))
    (hYh : ∀ j < N, Yh (j + 1) + h • ((α • (1 : Matrix m m ℝ)) * Yh (j + 1) + Yh (j + 1) * Q)
      = Y j + h • F)
    (hY : ∀ j < N, Y (j + 1) = truncation (Yh (j + 1)) (k j)) :
    ∀ j ≤ N, LinearMap.range (Y j).mulVecLin ≤
      LinearMap.range (Y 0).mulVecLin ⊔ LinearMap.range F.mulVecLin := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hM
  intro j hj
  induction j with
  | zero => exact le_sup_left
  | succ j ih =>
    have hj' : j < N := Nat.lt_of_succ_le hj
    have hYh' : Yh (j + 1) = (Y j + h • F) * ((1 + h * α) • (1 : Matrix n n ℝ) + h • Q)⁻¹ := by
      rw [← mul_eq_of_left_scalar (hYh j hj'),
        Matrix.mul_nonsing_inv_cancel_right (A := (1 + h * α) • (1 : Matrix n n ℝ) + h • Q) _
          hdet]
    rw [hY j hj']
    refine (range_mulVecLin_truncation_le _ _).trans ?_
    rw [hYh', Matrix.mulVecLin_mul]
    refine (LinearMap.range_comp_le_range _ _).trans ?_
    exact (range_mulVecLin_add_smul_le _ _ _).trans (sup_le (ih hj'.le) le_sup_right)

/-- **Ranks with `P = α 1`.** If `(1 + h α) 1 + h Q` is invertible, every iterate of a truncated
backward Euler run (any truncation ranks) has `rank Y_j ≤ rank Y_0 + rank F`. -/
theorem rank_le_rank_add_rank_of_left_scalar_run {α h : ℝ} {Q : Matrix n n ℝ}
    {F : Matrix m n ℝ} {N : ℕ} {Y Yh : ℕ → Matrix m n ℝ} {k : ℕ → ℕ}
    (hM : IsUnit ((1 + h * α) • (1 : Matrix n n ℝ) + h • Q))
    (hYh : ∀ j < N, Yh (j + 1) + h • ((α • (1 : Matrix m m ℝ)) * Yh (j + 1) + Yh (j + 1) * Q)
      = Y j + h • F)
    (hY : ∀ j < N, Y (j + 1) = truncation (Yh (j + 1)) (k j)) :
    ∀ j ≤ N, (Y j).rank ≤ (Y 0).rank + F.rank := by
  intro j hj
  calc (Y j).rank ≤ Module.finrank ℝ
        ↥(LinearMap.range (Y 0).mulVecLin ⊔ LinearMap.range F.mulVecLin) :=
        Submodule.finrank_mono (range_mulVecLin_le_of_left_scalar_run hM hYh hY j hj)
    _ ≤ (Y 0).rank + F.rank := Submodule.finrank_add_le_finrank_add_finrank _ _

/-- **Kernels with `Q = β 1`.** If `(1 + h β) 1 + h P` is invertible, every iterate of a truncated
backward Euler run (any truncation ranks) vanishes on `ker Y_0 ∩ ker F`. -/
theorem ker_inf_le_ker_of_right_scalar_run {β h : ℝ} {P : Matrix m m ℝ} {F : Matrix m n ℝ}
    {N : ℕ} {Y Yh : ℕ → Matrix m n ℝ} {k : ℕ → ℕ}
    (hM : IsUnit ((1 + h * β) • (1 : Matrix m m ℝ) + h • P))
    (hYh : ∀ j < N, Yh (j + 1) + h • (P * Yh (j + 1) + Yh (j + 1) * (β • (1 : Matrix n n ℝ)))
      = Y j + h • F)
    (hY : ∀ j < N, Y (j + 1) = truncation (Yh (j + 1)) (k j)) :
    ∀ j ≤ N, LinearMap.ker (Y 0).mulVecLin ⊓ LinearMap.ker F.mulVecLin ≤
      LinearMap.ker (Y j).mulVecLin := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hM
  intro j hj
  induction j with
  | zero => exact inf_le_left
  | succ j ih =>
    have hj' : j < N := Nat.lt_of_succ_le hj
    have hYh' : Yh (j + 1) = ((1 + h * β) • (1 : Matrix m m ℝ) + h • P)⁻¹ * (Y j + h • F) := by
      rw [← mul_eq_of_right_scalar (hYh j hj'),
        Matrix.nonsing_inv_mul_cancel_left (A := (1 + h * β) • (1 : Matrix m m ℝ) + h • P) _
          hdet]
    rw [hY j hj']
    refine le_trans ?_ (ker_mulVecLin_le_ker_truncation _ _)
    rw [hYh', Matrix.mulVecLin_mul]
    refine le_trans ?_ (LinearMap.ker_le_ker_comp _ _)
    exact (le_inf (ih hj'.le) inf_le_right).trans (ker_inf_le_ker_mulVecLin_add_smul _ _ _)

/-- **Ranks with `Q = β 1`.** If `(1 + h β) 1 + h P` is invertible, every iterate of a truncated
backward Euler run (any truncation ranks) has `rank Y_j ≤ rank Y_0 + rank F`. -/
theorem rank_le_rank_add_rank_of_right_scalar_run {β h : ℝ} {P : Matrix m m ℝ}
    {F : Matrix m n ℝ} {N : ℕ} {Y Yh : ℕ → Matrix m n ℝ} {k : ℕ → ℕ}
    (hM : IsUnit ((1 + h * β) • (1 : Matrix m m ℝ) + h • P))
    (hYh : ∀ j < N, Yh (j + 1) + h • (P * Yh (j + 1) + Yh (j + 1) * (β • (1 : Matrix n n ℝ)))
      = Y j + h • F)
    (hY : ∀ j < N, Y (j + 1) = truncation (Yh (j + 1)) (k j)) :
    ∀ j ≤ N, (Y j).rank ≤ (Y 0).rank + F.rank := by
  intro j hj
  have hK := Submodule.finrank_mono (ker_inf_le_ker_of_right_scalar_run hM hYh hY j hj)
  have h1 := LinearMap.finrank_range_add_finrank_ker (Y j).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (Y 0).mulVecLin
  have h3 := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (Y 0).mulVecLin)
    (LinearMap.ker F.mulVecLin)
  have h5 := Submodule.finrank_le (LinearMap.ker (Y 0).mulVecLin ⊔ LinearMap.ker F.mulVecLin)
  unfold Matrix.rank
  omega

/-- `c 1 + h Q` is invertible for `c > 0`, `h ≥ 0` and `Q ⪰ 0`. -/
theorem isUnit_smul_one_add_smul_of_posSemidef {c h : ℝ} {Q : Matrix n n ℝ} (hc : 0 < c)
    (hh : 0 ≤ h) (hQ : Q.PosSemidef) : IsUnit (c • (1 : Matrix n n ℝ) + h • Q) :=
  ((PosDef.one.smul hc).add_posSemidef (hQ.smul hh)).isUnit

/-- **The plain scheme with a scalar side.** Let `P, Q ⪰ 0`, `h ≥ 0`, and let `P = α 1` or
`Q = β 1` with `α, β ≥ 0`. For the plain scheme (truncation at the tolerance rank
`rank_θ(Ŷ_{j+1})`) every iterate has `rank Y_j ≤ rank Y_0 + rank F`, whatever `h`, `θ`, the
number of steps, the size and the norm of the other operator. -/
theorem rank_le_rank_add_rank_of_plain_run_of_scalar_side {h θ : ℝ} {P : Matrix m m ℝ}
    {Q : Matrix n n ℝ} {F : Matrix m n ℝ} {N : ℕ} {Y Yh : ℕ → Matrix m n ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hh : 0 ≤ h)
    (hside : (∃ α : ℝ, 0 ≤ α ∧ P = α • 1) ∨ (∃ β : ℝ, 0 ≤ β ∧ Q = β • 1))
    (hYh : ∀ j < N, Yh (j + 1) + h • (P * Yh (j + 1) + Yh (j + 1) * Q) = Y j + h • F)
    (hY : ∀ j < N, Y (j + 1) = truncation (Yh (j + 1)) (epsRank θ (Yh (j + 1)))) :
    ∀ j ≤ N, (Y j).rank ≤ (Y 0).rank + F.rank := by
  rcases hside with ⟨α, hα, rfl⟩ | ⟨β, hβ, rfl⟩
  · exact rank_le_rank_add_rank_of_left_scalar_run (k := fun j => epsRank θ (Yh (j + 1)))
      (isUnit_smul_one_add_smul_of_posSemidef
        (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hh hα)) hh hQ) hYh hY
  · exact rank_le_rank_add_rank_of_right_scalar_run (k := fun j => epsRank θ (Yh (j + 1)))
      (isUnit_smul_one_add_smul_of_posSemidef
        (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hh hβ)) hh hP) hYh hY

end Runs

/-! ### Decoupled modes: the modes on the wrong side cost one rank each -/

section Decoupled

open PlainTruncationRank

/-- **One decoupled mode.** If mode `i` starts between zero and the untruncated run on the side
of its forcing, every step from the truncated run is dominated by the untruncated run in this
mode, whatever the other modes do. -/
theorem abs_le_abs_of_decoupled_mode {ι : Type*} {p q f : ι → ℝ} {h : ℝ} {N : ℕ}
    {x y yh : ℕ → ι → ℝ} (hh : 0 ≤ h) {i : ι} (hpq : 0 ≤ p i + q i)
    (hx : ∀ j < N, (1 + h * (p i + q i)) * x (j + 1) i = x j i + h * f i)
    (hyh : ∀ j < N, (1 + h * (p i + q i)) * yh (j + 1) i = y j i + h * f i)
    (hy : ∀ j < N, y (j + 1) i = yh (j + 1) i ∨ y (j + 1) i = 0)
    (h0 : (0 ≤ f i ∧ 0 ≤ y 0 i ∧ y 0 i ≤ x 0 i) ∨ (f i ≤ 0 ∧ x 0 i ≤ y 0 i ∧ y 0 i ≤ 0)) :
    ∀ j < N, |yh (j + 1) i| ≤ |x (j + 1) i| := fun j hj =>
  abs_le_abs_of_decoupled_run (ι := Unit) (p := fun _ => p i) (q := fun _ => q i)
    (f := fun _ => f i) (x := fun j _ => x j i) (y := fun j _ => y j i)
    (yh := fun j _ => yh j i) hh (fun _ => hpq) (fun j hj _ => hx j hj)
    (fun j hj _ => hyh j hj) (fun j hj _ => hy j hj) (fun _ => h0) j hj ()

variable [Fintype n] [DecidableEq n]

/-- Removing the entries in `S` from a diagonal matrix lowers its `ε`-rank by at most `#S`, in
the form used below: if the entries outside `S` are dominated by those of `diag b`, then
`rank_ε(diag a) ≤ rank_ε(diag b) + #S`. -/
theorem epsRank_diagonal_le_add_card {a b : n → ℝ} (S : Finset n)
    (hab : ∀ i ∉ S, |a i| ≤ |b i|) {ε : ℝ} (hε : 0 ≤ ε) :
    epsRank ε (diagonal a : Matrix n n ℝ) ≤ epsRank ε (diagonal b) + S.card := by
  set a' : n → ℝ := fun i => if i ∈ S then 0 else a i
  set a'' : n → ℝ := fun i => if i ∈ S then a i else 0
  have habs : ∀ i, |a' i| ≤ |b i| := fun i => by
    by_cases hi : i ∈ S
    · simp [a', hi]
    · simpa [a', hi] using hab i hi
  obtain ⟨Z, hZ, hZn⟩ := (epsRank_le_iff_exists hε).1 (epsRank_diagonal_le_of_abs_le habs hε)
  have hsplit : (diagonal a : Matrix n n ℝ) = diagonal a' + diagonal a'' := by
    rw [diagonal_add]
    congr 1
    funext i
    by_cases hi : i ∈ S <;> simp [a', a'', hi]
  have hrank'' : (diagonal a'' : Matrix n n ℝ).rank ≤ S.card := by
    classical
    rw [rank_diagonal, Fintype.card_subtype]
    refine Finset.card_le_card fun i hi => ?_
    by_contra hiS
    simp [a'', hiS] at hi
  refine (epsRank_le_iff_exists hε).2 ⟨Z + diagonal a'', ?_, ?_⟩
  · exact (rank_add_le _ _).trans (add_le_add hZ hrank'')
  · rw [hsplit, add_sub_add_right_eq_sub]
    exact hZn

/-- **Rank of the truncated run for decoupled modes, with a set of exceptional modes.** Let
`P = diag p`, `Q = diag q`, `F = diag f` with `p i + q i ≥ 0`, let `X_j = diag (x j)` be the
backward Euler run and `Ŷ_{j+1} = diag (yh (j+1))` the step from `Y_j = diag (y j)`, where
`Y_{j+1}` keeps or removes each diagonal entry of `Ŷ_{j+1}` and has at most the tolerance rank
of `Ŷ_{j+1}` (hypotheses `hy`, `hrank`). If every mode outside `S` starts between zero and the
untruncated run on the side of its forcing, then `rank Y_j ≤ rank_θ(X_j) + #S` for all steps,
with the full tolerance. -/
theorem rank_le_epsRank_add_card_of_decoupled_run {p q f : n → ℝ} {h θ : ℝ} {N : ℕ}
    {x y yh : ℕ → n → ℝ} (S : Finset n) (hh : 0 ≤ h) (hpq : ∀ i, 0 ≤ p i + q i) (hθ : 0 ≤ θ)
    (hX : ∀ j < N, diagonal (x (j + 1)) + h • (diagonal p * diagonal (x (j + 1))
      + diagonal (x (j + 1)) * diagonal q) = diagonal (x j) + h • diagonal f)
    (hYh : ∀ j < N, diagonal (yh (j + 1)) + h • (diagonal p * diagonal (yh (j + 1))
      + diagonal (yh (j + 1)) * diagonal q) = diagonal (y j) + h • diagonal f)
    (hy : ∀ j < N, ∀ i, y (j + 1) i = yh (j + 1) i ∨ y (j + 1) i = 0)
    (hrank : ∀ j < N, (diagonal (y (j + 1)) : Matrix n n ℝ).rank
      ≤ epsRank θ (diagonal (yh (j + 1)) : Matrix n n ℝ))
    (h0 : ∀ i ∉ S,
      (0 ≤ f i ∧ 0 ≤ y 0 i ∧ y 0 i ≤ x 0 i) ∨ (f i ≤ 0 ∧ x 0 i ≤ y 0 i ∧ y 0 i ≤ 0)) :
    ∀ j < N, (diagonal (y (j + 1)) : Matrix n n ℝ).rank
      ≤ epsRank θ (diagonal (x (j + 1)) : Matrix n n ℝ) + S.card := fun j hj =>
  (hrank j hj).trans (epsRank_diagonal_le_add_card S (fun i hi =>
    abs_le_abs_of_decoupled_mode hh (hpq i)
      (fun j hj => diagonal_sylvester_apply (hX j hj) i)
      (fun j hj => diagonal_sylvester_apply (hYh j hj) i) (fun j hj => hy j hj i) (h0 i hi)
      j hj) hθ)

/-- **Decoupled modes with `Y_0 = X_0`.** The modes that start on the wrong side of their
forcing (`f_i x_{0,i} < 0`) are at most `min(rank F, rank X_0)`, so
`rank Y_j ≤ rank_θ(X_j) + min(rank F, rank X_0)` for all steps. -/
theorem rank_le_epsRank_add_min_of_decoupled_run {p q f : n → ℝ} {h θ : ℝ} {N : ℕ}
    {x y yh : ℕ → n → ℝ} (hh : 0 ≤ h) (hpq : ∀ i, 0 ≤ p i + q i) (hθ : 0 ≤ θ)
    (hX : ∀ j < N, diagonal (x (j + 1)) + h • (diagonal p * diagonal (x (j + 1))
      + diagonal (x (j + 1)) * diagonal q) = diagonal (x j) + h • diagonal f)
    (hYh : ∀ j < N, diagonal (yh (j + 1)) + h • (diagonal p * diagonal (yh (j + 1))
      + diagonal (yh (j + 1)) * diagonal q) = diagonal (y j) + h • diagonal f)
    (hy : ∀ j < N, ∀ i, y (j + 1) i = yh (j + 1) i ∨ y (j + 1) i = 0)
    (hrank : ∀ j < N, (diagonal (y (j + 1)) : Matrix n n ℝ).rank
      ≤ epsRank θ (diagonal (yh (j + 1)) : Matrix n n ℝ))
    (h0 : y 0 = x 0) :
    ∀ j < N, (diagonal (y (j + 1)) : Matrix n n ℝ).rank
      ≤ epsRank θ (diagonal (x (j + 1)) : Matrix n n ℝ)
        + min (diagonal f : Matrix n n ℝ).rank (diagonal (x 0) : Matrix n n ℝ).rank := by
  classical
  set S : Finset n := Finset.univ.filter fun i => f i * x 0 i < 0
  have hS : ∀ i ∉ S,
      (0 ≤ f i ∧ 0 ≤ y 0 i ∧ y 0 i ≤ x 0 i) ∨ (f i ≤ 0 ∧ x 0 i ≤ y 0 i ∧ y 0 i ≤ 0) := by
    intro i hi
    have hfx : 0 ≤ f i * x 0 i := by simpa [S] using hi
    rw [h0]
    rcases le_or_gt 0 (f i) with hf | hf
    · rcases le_or_gt 0 (x 0 i) with hx | hx
      · exact Or.inl ⟨hf, hx, le_rfl⟩
      · have : f i = 0 := by nlinarith
        exact Or.inr ⟨this.le, le_rfl, hx.le⟩
    · have : x 0 i ≤ 0 := by nlinarith
      exact Or.inr ⟨hf.le, le_rfl, this⟩
  have hcard : S.card ≤ min (diagonal f : Matrix n n ℝ).rank
      (diagonal (x 0) : Matrix n n ℝ).rank := by
    rw [rank_diagonal, rank_diagonal, Fintype.card_subtype, Fintype.card_subtype]
    refine le_min (Finset.card_le_card fun i hi => ?_) (Finset.card_le_card fun i hi => ?_)
    · have h1 : f i * x 0 i < 0 := by simpa [S] using hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hf
      simp [hf] at h1
    · have h1 : f i * x 0 i < 0 := by simpa [S] using hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hx
      simp [hx] at h1
  intro j hj
  exact (rank_le_epsRank_add_card_of_decoupled_run S hh hpq hθ hX hYh hy hrank hS j hj).trans
    (Nat.add_le_add_left hcard _)

end Decoupled

/-! ### Instances: runs with a scalar side, dominated modes, and a mode on the wrong side -/

section Examples

/-- The rank-one Gram matrix `!![1, 1; 1, 1]` is positive semidefinite. -/
theorem posSemidef_ones_two : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ)
  convert h using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The hypotheses `hAV`, `hVV` of `mul_mulVec_transpose_mulVec_eq_zero` hold for the leading
right singular vectors of every matrix; this is how the kernel of the truncation is found. -/
example (A : Matrix (Fin 3) (Fin 2) ℝ) {x : Fin 2 → ℝ} (hx : A *ᵥ x = 0) :
    (A * topRightSingularVectors A 1) *ᵥ ((topRightSingularVectors A 1)ᵀ *ᵥ x) = 0 :=
  mul_mulVec_transpose_mulVec_eq_zero (transpose_mul_self_mul_topRightSingularVectors A 1)
    (transpose_mul_topRightSingularVectors A 1) hx

/-- A run whose bound is below the dimension: `P = 1`, `Q = !![1, 1; 1, 1]`, `h = θ = 1`,
`Y_0 = 0` and `F = !![6, 2; 0, 0]` of rank one. The step `Ŷ_1 = diag(2, 0)` is kept by the plain
truncation. `rank_le_rank_add_rank_of_plain_run_of_scalar_side` gives `rank Y_j ≤ 0 + 1 = 1` in
dimension two, and `Y_1 ≠ 0` attains it. -/
example : ∃ Y Yh : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
    (∀ j < 1, Yh (j + 1) + (1 : ℝ) • (((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Yh (j + 1)
      + Yh (j + 1) * !![1, 1; 1, 1]) = Y j + (1 : ℝ) • !![6, 2; 0, 0]) ∧
    (∀ j < 1, Y (j + 1) = truncation (Yh (j + 1)) (epsRank 1 (Yh (j + 1)))) ∧
    Y 0 = 0 ∧ (∀ j ≤ 1, (Y j).rank ≤ 1) ∧ Y 1 ≠ 0 := by
  obtain ⟨Y, hYd⟩ : ∃ Y : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      Y = fun j => if j = 0 then 0 else diagonal ![2, 0] := ⟨_, rfl⟩
  obtain ⟨Yh, hYhd⟩ : ∃ Yh : ℕ → Matrix (Fin 2) (Fin 2) ℝ, Yh = fun _ => diagonal ![2, 0] :=
    ⟨_, rfl⟩
  have hF : (!![6, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ 1 := by
    have h : (!![6, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)
        = (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) * (!![6, 2] : Matrix (Fin 1) (Fin 2) ℝ) := by
      ext i k
      fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply]
    rw [h]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (Fintype.card_fin 1).le)
  have hP : ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    PosSemidef.one.smul zero_le_one
  have hY0 : Y 0 = 0 := by
    subst hYd
    simp
  have hb : (Y 0).rank + (!![6, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ 1 := by
    rw [hY0, rank_zero, zero_add]
    exact hF
  refine ⟨Y, Yh, ?hYh, ?hY, hY0, fun j hj => le_trans
    (rank_le_rank_add_rank_of_plain_run_of_scalar_side (h := 1) (θ := 1) hP posSemidef_ones_two
      zero_le_one (Or.inl ⟨1, zero_le_one, rfl⟩) ?hYh ?hY j hj) hb, ?hne⟩
  case hYh =>
    subst hYd hYhd
    intro j hj
    obtain rfl : j = 0 := by omega
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, vecMul_diagonal]
  case hY =>
    subst hYd hYhd
    intro j hj
    obtain rfl : j = 0 := by omega
    simp only [zero_add, one_ne_zero, ↓reduceIte]
    rw [PlainTruncationRank.truncation_epsRank_diagonal_two] <;> norm_num [abs_of_pos]
  case hne =>
    subst hYd
    intro h
    have h1 := congrFun (congrFun h 0) 0
    norm_num at h1

/-- A step that removes a direction, with a non-diagonal operator: `P = 1`,
`Q = !![1, 1; 1, 1]`, `h = θ = 1`, `Y_0 = 0`, `F = !![6, 2; 1/2, 3/2]`. The step is
`Ŷ_1 = diag(2, 1/2)`, and the plain truncation removes `1/2`. The hypotheses of
`mul_eq_of_left_scalar`, `range_mulVecLin_le_of_left_scalar_run` and
`rank_le_rank_add_rank_of_left_scalar_run` hold, and their conclusions are the last three
statements. -/
example : ∃ Y Yh : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
    IsUnit ((1 + 1 * 1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : ℝ) • !![1, 1; 1, 1]) ∧
    (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
    (∀ j < 1, Yh (j + 1) + (1 : ℝ) • (((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Yh (j + 1)
      + Yh (j + 1) * !![1, 1; 1, 1]) = Y j + (1 : ℝ) • !![6, 2; 1 / 2, 3 / 2]) ∧
    (∀ j < 1, Y (j + 1) = truncation (Yh (j + 1)) (epsRank 1 (Yh (j + 1)))) ∧
    Y 1 ≠ Yh 1 ∧
    Yh 1 * ((1 + 1 * 1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : ℝ) • !![1, 1; 1, 1])
      = Y 0 + (1 : ℝ) • !![6, 2; 1 / 2, 3 / 2] ∧
    (∀ j ≤ 1, LinearMap.range (Y j).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin
      ⊔ LinearMap.range (!![6, 2; 1 / 2, 3 / 2] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin) ∧
    ∀ j ≤ 1, (Y j).rank
      ≤ (Y 0).rank + (!![6, 2; 1 / 2, 3 / 2] : Matrix (Fin 2) (Fin 2) ℝ).rank := by
  obtain ⟨Y, hYd⟩ : ∃ Y : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      Y = fun j => if j = 0 then 0 else diagonal ![2, 0] := ⟨_, rfl⟩
  obtain ⟨Yh, hYhd⟩ : ∃ Yh : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      Yh = fun _ => diagonal ![2, 1 / 2] := ⟨_, rfl⟩
  refine ⟨Y, Yh, ?hM, posSemidef_ones_two, ?hYh, ?hY, ?hne,
    mul_eq_of_left_scalar (?hYh 0 zero_lt_one),
    range_mulVecLin_le_of_left_scalar_run ?hM ?hYh ?hY,
    rank_le_rank_add_rank_of_left_scalar_run ?hM ?hYh ?hY⟩
  case hM =>
    exact isUnit_smul_one_add_smul_of_posSemidef (by norm_num) zero_le_one posSemidef_ones_two
  case hYh =>
    subst hYd hYhd
    intro j hj
    obtain rfl : j = 0 := by omega
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, vecMul_diagonal]
  case hY =>
    subst hYd hYhd
    intro j hj
    obtain rfl : j = 0 := by omega
    simp only [zero_add, one_ne_zero, ↓reduceIte]
    rw [PlainTruncationRank.truncation_epsRank_diagonal_two] <;> norm_num [abs_of_pos]
  case hne =>
    subst hYd hYhd
    intro h
    have h1 := congrFun (congrFun h 1) 1
    norm_num at h1

/-- The mirror image: `P = !![1, 1; 1, 1]`, `Q = 1`, `F = !![6, 1/2; 2, 3/2]`, the same step
`Ŷ_1 = diag(2, 1/2)` and the same truncation. The hypotheses of `mul_eq_of_right_scalar`,
`ker_inf_le_ker_of_right_scalar_run` and `rank_le_rank_add_rank_of_right_scalar_run` hold, and
their conclusions are the last three statements. -/
example : ∃ Y Yh : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
    IsUnit ((1 + 1 * 1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : ℝ) • !![1, 1; 1, 1]) ∧
    (∀ j < 1, Yh (j + 1) + (1 : ℝ) • (!![1, 1; 1, 1] * Yh (j + 1)
      + Yh (j + 1) * ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      = Y j + (1 : ℝ) • !![6, 1 / 2; 2, 3 / 2]) ∧
    (∀ j < 1, Y (j + 1) = truncation (Yh (j + 1)) (epsRank 1 (Yh (j + 1)))) ∧
    Y 1 ≠ Yh 1 ∧
    ((1 + 1 * 1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : ℝ) • !![1, 1; 1, 1]) * Yh 1
      = Y 0 + (1 : ℝ) • !![6, 1 / 2; 2, 3 / 2] ∧
    (∀ j ≤ 1, LinearMap.ker (Y 0).mulVecLin
      ⊓ LinearMap.ker (!![6, 1 / 2; 2, 3 / 2] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin
      ≤ LinearMap.ker (Y j).mulVecLin) ∧
    ∀ j ≤ 1, (Y j).rank
      ≤ (Y 0).rank + (!![6, 1 / 2; 2, 3 / 2] : Matrix (Fin 2) (Fin 2) ℝ).rank := by
  obtain ⟨Y, hYd⟩ : ∃ Y : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      Y = fun j => if j = 0 then 0 else diagonal ![2, 0] := ⟨_, rfl⟩
  obtain ⟨Yh, hYhd⟩ : ∃ Yh : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      Yh = fun _ => diagonal ![2, 1 / 2] := ⟨_, rfl⟩
  refine ⟨Y, Yh, ?hM, ?hYh, ?hY, ?hne,
    mul_eq_of_right_scalar (?hYh 0 zero_lt_one),
    ker_inf_le_ker_of_right_scalar_run ?hM ?hYh ?hY,
    rank_le_rank_add_rank_of_right_scalar_run ?hM ?hYh ?hY⟩
  case hM =>
    exact isUnit_smul_one_add_smul_of_posSemidef (by norm_num) zero_le_one posSemidef_ones_two
  case hYh =>
    subst hYd hYhd
    intro j hj
    obtain rfl : j = 0 := by omega
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, vecMul_diagonal]
  case hY =>
    subst hYd hYhd
    intro j hj
    obtain rfl : j = 0 := by omega
    simp only [zero_add, one_ne_zero, ↓reduceIte]
    rw [PlainTruncationRank.truncation_epsRank_diagonal_two] <;> norm_num [abs_of_pos]
  case hne =>
    subst hYd hYhd
    intro h
    have h1 := congrFun (congrFun h 1) 1
    norm_num at h1

/-- Two modes on the side of their forcing: `p = q = 1/2`, `h = 1`, forcing `(4, 1)`, start at
zero. The untruncated run is `(2, 1/2)`, `(3, 3/4)`; the truncated run removes the second mode
in both steps, so the second step from it is `(3, 1/2)`. The hypotheses of
`abs_le_abs_of_decoupled_mode` hold for both modes, and its conclusion is the last statement. -/
example : ∃ (p q f : Fin 2 → ℝ) (x y yh : ℕ → Fin 2 → ℝ), (∀ i, 0 ≤ p i + q i) ∧
    (∀ j < 2, ∀ i, (1 + 1 * (p i + q i)) * x (j + 1) i = x j i + 1 * f i) ∧
    (∀ j < 2, ∀ i, (1 + 1 * (p i + q i)) * yh (j + 1) i = y j i + 1 * f i) ∧
    (∀ j < 2, ∀ i, y (j + 1) i = yh (j + 1) i ∨ y (j + 1) i = 0) ∧
    (∀ i, (0 ≤ f i ∧ 0 ≤ y 0 i ∧ y 0 i ≤ x 0 i) ∨ (f i ≤ 0 ∧ x 0 i ≤ y 0 i ∧ y 0 i ≤ 0)) ∧
    y 1 ≠ yh 1 ∧ ∀ i, ∀ j < 2, |yh (j + 1) i| ≤ |x (j + 1) i| := by
  obtain ⟨p, hpd⟩ : ∃ p : Fin 2 → ℝ, p = fun _ => 1 / 2 := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : Fin 2 → ℝ, q = fun _ => 1 / 2 := ⟨_, rfl⟩
  obtain ⟨f, hfd⟩ : ∃ f : Fin 2 → ℝ, f = ![4, 1] := ⟨_, rfl⟩
  obtain ⟨x, hxd⟩ : ∃ x : ℕ → Fin 2 → ℝ,
      x = fun j => if j = 0 then 0 else if j = 1 then ![2, 1 / 2] else ![3, 3 / 4] := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y : ℕ → Fin 2 → ℝ,
      y = fun j => if j = 0 then 0 else if j = 1 then ![2, 0] else ![3, 0] := ⟨_, rfl⟩
  obtain ⟨yh, hyhd⟩ : ∃ yh : ℕ → Fin 2 → ℝ,
      yh = fun j => if j = 1 then ![2, 1 / 2] else ![3, 1 / 2] := ⟨_, rfl⟩
  refine ⟨p, q, f, x, y, yh, ?hpq, ?hx, ?hyh, ?hy, ?h0, ?hne,
    fun i => abs_le_abs_of_decoupled_mode zero_le_one (?hpq i) (fun j hj => ?hx j hj i)
      (fun j hj => ?hyh j hj i) (fun j hj => ?hy j hj i) (?h0 i)⟩
  case hpq =>
    subst hpd hqd
    intro i
    norm_num
  case hx =>
    subst hpd hqd hfd hxd
    intro j hj i
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
  case hyh =>
    subst hpd hqd hfd hyd hyhd
    intro j hj i
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
  case hy =>
    subst hyd hyhd
    intro j hj i
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · fin_cases i <;> simp
    · fin_cases i <;> simp
  case h0 =>
    subst hfd hxd hyd
    intro i
    left
    fin_cases i <;> simp
  case hne =>
    subst hyd hyhd
    intro hne
    have := congrFun hne 1
    norm_num at this

/-- One mode on the wrong side gives the excess one with the full tolerance: `p = q = 1/18`,
`h = θ = 1` (multiplier `10/9`), forcing `5/4`, start `-9/4`. The untruncated run is `-9/10`,
`63/200`; the truncated run removes `-9/10`, and its second step `9/8` is kept. So
`rank Y_2 = 1` while `rank_1(X_2) = 0`. The hypotheses of
`rank_le_epsRank_add_min_of_decoupled_run` hold, and of
`rank_le_epsRank_add_card_of_decoupled_run` and `epsRank_diagonal_le_add_card` with `S = {0}`;
their conclusions are the last three statements, and the two bounds on `rank Y_2` are
attained: `1 ≤ 0 + min 1 1` and `1 ≤ 0 + 1`. -/
example : ∃ x y yh : ℕ → Fin 1 → ℝ,
    (∀ j < 2, diagonal (x (j + 1)) + (1 : ℝ) • (diagonal (fun _ => (1 / 18 : ℝ))
      * diagonal (x (j + 1)) + diagonal (x (j + 1)) * diagonal (fun _ => (1 / 18 : ℝ)))
      = diagonal (x j) + (1 : ℝ) • diagonal (fun _ => (5 / 4 : ℝ))) ∧
    (∀ j < 2, diagonal (yh (j + 1)) + (1 : ℝ) • (diagonal (fun _ => (1 / 18 : ℝ))
      * diagonal (yh (j + 1)) + diagonal (yh (j + 1)) * diagonal (fun _ => (1 / 18 : ℝ)))
      = diagonal (y j) + (1 : ℝ) • diagonal (fun _ => (5 / 4 : ℝ))) ∧
    (∀ j < 2, ∀ i, y (j + 1) i = yh (j + 1) i ∨ y (j + 1) i = 0) ∧
    (∀ j < 2, (diagonal (y (j + 1)) : Matrix (Fin 1) (Fin 1) ℝ).rank
      ≤ epsRank 1 (diagonal (yh (j + 1)) : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    y 0 = x 0 ∧ (diagonal (y 2) : Matrix (Fin 1) (Fin 1) ℝ).rank = 1 ∧
    epsRank 1 (diagonal (x 2) : Matrix (Fin 1) (Fin 1) ℝ) = 0 ∧
    (diagonal (y 2) : Matrix (Fin 1) (Fin 1) ℝ).rank
      ≤ epsRank 1 (diagonal (x 2) : Matrix (Fin 1) (Fin 1) ℝ)
        + min (diagonal (fun _ => (5 / 4 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ).rank
          (diagonal (x 0) : Matrix (Fin 1) (Fin 1) ℝ).rank ∧
    (diagonal (y 2) : Matrix (Fin 1) (Fin 1) ℝ).rank
      ≤ epsRank 1 (diagonal (x 2) : Matrix (Fin 1) (Fin 1) ℝ) + ({0} : Finset (Fin 1)).card ∧
    epsRank 1 (diagonal (yh 2) : Matrix (Fin 1) (Fin 1) ℝ)
      ≤ epsRank 1 (diagonal (x 2) : Matrix (Fin 1) (Fin 1) ℝ) + ({0} : Finset (Fin 1)).card := by
  have hnorm : ∀ d : Fin 1 → ℝ, ‖(diagonal d : Matrix (Fin 1) (Fin 1) ℝ)‖ = |d 0| := by
    intro d
    have h := norm_sq_diagonal d
    rw [Fin.sum_univ_one] at h
    rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_sq_eq_abs]
  have key : ∀ d e : Fin 1 → ℝ, (10 / 9 : ℝ) * d 0 = e 0 + 5 / 4 →
      diagonal d + (1 : ℝ) • (diagonal (fun _ => (1 / 18 : ℝ)) * diagonal d
        + diagonal d * diagonal (fun _ => (1 / 18 : ℝ)))
        = diagonal e + (1 : ℝ) • diagonal (fun _ => (5 / 4 : ℝ)) := by
    intro d e hde
    ext i k
    fin_cases i
    fin_cases k
    simp only [Matrix.diagonal_mul_diagonal, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply_eq, smul_eq_mul]
    simp only [Fin.zero_eta, Fin.isValue] at hde ⊢
    linarith
  have hpos : epsRank 1 (diagonal (fun _ => (9 / 8 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0 := by
    rw [Ne, epsRank_eq_zero_iff zero_le_one, hnorm]
    norm_num
  obtain ⟨x, hxd⟩ : ∃ x : ℕ → Fin 1 → ℝ,
      x = fun j _ => if j = 0 then -9 / 4 else if j = 1 then -9 / 10 else 63 / 200 := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y : ℕ → Fin 1 → ℝ,
      y = fun j _ => if j = 0 then -9 / 4 else if j = 1 then 0 else 9 / 8 := ⟨_, rfl⟩
  obtain ⟨yh, hyhd⟩ : ∃ yh : ℕ → Fin 1 → ℝ,
      yh = fun j _ => if j = 1 then -9 / 10 else 9 / 8 := ⟨_, rfl⟩
  refine ⟨x, y, yh, ?hX, ?hYh, ?hy, ?hrank, ?h0, ?hr, ?he,
    rank_le_epsRank_add_min_of_decoupled_run zero_le_one (fun _ => by norm_num) zero_le_one
      ?hX ?hYh ?hy ?hrank ?h0 1 one_lt_two,
    rank_le_epsRank_add_card_of_decoupled_run ({0} : Finset (Fin 1)) zero_le_one
      (fun _ => by norm_num) zero_le_one ?hX ?hYh ?hy ?hrank
      (fun i hi => absurd (Finset.mem_singleton.mpr (Subsingleton.elim i 0)) hi) 1 one_lt_two,
    epsRank_diagonal_le_add_card ({0} : Finset (Fin 1))
      (fun i hi => absurd (Finset.mem_singleton.mpr (Subsingleton.elim i 0)) hi) zero_le_one⟩
  case hX =>
    subst hxd
    intro j hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact key _ _ (by norm_num)
    · exact key _ _ (by norm_num)
  case hYh =>
    subst hyd hyhd
    intro j hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact key _ _ (by norm_num)
    · exact key _ _ (by norm_num)
  case hy =>
    subst hyd hyhd
    intro j hj i
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · right
      norm_num
    · left
      norm_num
  case hrank =>
    subst hyd hyhd
    intro j hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · change (diagonal (fun _ => (0 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ).rank
        ≤ epsRank 1 (diagonal (fun _ => (-9 / 10 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ)
      rw [diagonal_zero, Matrix.rank_zero]
      exact Nat.zero_le _
    · change (diagonal (fun _ => (9 / 8 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ).rank
        ≤ epsRank 1 (diagonal (fun _ => (9 / 8 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ)
      calc _ ≤ Fintype.card (Fin 1) := rank_le_card_width _
        _ = 1 := Fintype.card_fin 1
        _ ≤ _ := Nat.one_le_iff_ne_zero.mpr hpos
  case h0 =>
    subst hxd hyd
    exact rfl
  case hr =>
    subst hyd
    change (diagonal (fun _ => (9 / 8 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ).rank = 1
    rw [rank_diagonal]
    simp
  case he =>
    subst hxd
    change epsRank 1 (diagonal (fun _ => (63 / 200 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ) = 0
    rw [epsRank_eq_zero_iff zero_le_one, hnorm]
    norm_num

end Examples

end LeanDLRA.PlainCommutingRank
