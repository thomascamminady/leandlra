import LeanDLRA.Matrix.Frobenius
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive semidefinite and Gram matrices

Facts about real positive semidefinite matrices that the rank and truncation results for
Lyapunov and Sylvester runs use: Gram matrices `V Vᵀ` and `Vᵀ V` are positive semidefinite, the
Frobenius inner product of a positive semidefinite matrix with a Gram matrix is nonnegative, an
orthogonal projector `Z Zᵀ` is below the identity in the Loewner order, the shifted resolvent
`c 1 + h Q` of a positive semidefinite `Q` is invertible, and an eigenbasis of the Gram matrix
`Aᵀ A` maps the kernel of `A` into the kernel of `A V`.

## Main results

* `posSemidef_mul_transpose_self`, `posSemidef_transpose_mul_self`: `V Vᵀ ⪰ 0`, `Vᵀ V ⪰ 0`.
* `inner_transpose_mul_self_nonneg`: `⟪Nᵀ N, B⟫ ≥ 0` for `B ⪰ 0`.
* `inner_posSemidef_mul_nonneg`, `inner_mul_posSemidef_nonneg`: `⟪P X, X⟫ ≥ 0` and
  `⟪X P, X⟫ ≥ 0` for `P ⪰ 0`.
* `posSemidef_one_sub_mul_transpose`: `Z Zᵀ ⪯ 1` if `Zᵀ Z = 1`.
* `isUnit_smul_one_add_smul_of_posSemidef`: `c 1 + h Q` is invertible for `c > 0`, `h ≥ 0`,
  `Q ⪰ 0`.
* `mul_mulVec_transpose_mulVec_eq_zero`: if `Aᵀ A V = V diag(d)` and `Vᵀ V = 1`, then
  `A V Vᵀ` vanishes on the kernel of `A`.
-/

open scoped Matrix RealInnerProductSpace LeanDLRA.Frobenius
open Matrix

namespace LeanDLRA

/-! ### Gram matrices -/

/-- A Gram matrix `V Vᵀ` is positive semidefinite. -/
theorem posSemidef_mul_transpose_self {p q : Type*} [Fintype q] (V : Matrix p q ℝ) :
    (V * Vᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose V

/-- A Gram matrix `Vᵀ V` is positive semidefinite. -/
theorem posSemidef_transpose_mul_self {p q : Type*} [Fintype p] (V : Matrix p q ℝ) :
    (Vᵀ * V).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self V

/-! ### The Frobenius inner product of positive semidefinite matrices -/

section Inner

variable {n : Type*} [Fintype n]

/-- The Frobenius inner product of a Gram matrix `NᵀN` and a positive semidefinite matrix is
nonnegative. -/
theorem inner_transpose_mul_self_nonneg {k : Type*} [Fintype k] (N : Matrix k n ℝ)
    {B : Matrix n n ℝ} (hB : B.PosSemidef) : 0 ≤ ⟪Nᵀ * N, B⟫ := by
  have h := (hB.mul_mul_conjTranspose_same N).trace_nonneg
  rw [Frobenius.inner_mul_left, Matrix.transpose_transpose, Frobenius.inner_eq_trace,
    Matrix.trace_mul_comm]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

end Inner

/-- For a positive semidefinite matrix `P`, `⟪X P, X⟫ = ∑ᵢ xᵢᵀ P xᵢ ≥ 0` (rows `xᵢ` of `X`). -/
theorem inner_mul_posSemidef_nonneg {m n : Type*} [Fintype m] [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (X : Matrix m n ℝ) : 0 ≤ ⟪X * P, X⟫ := by
  have h := inner_transpose_mul_self_nonneg X hP
  rw [real_inner_comm] at h
  rwa [Frobenius.inner_mul_left]

/-- For a positive semidefinite matrix `P`, `⟪P X, X⟫ = tr (Xᵀ P X) ≥ 0`. -/
theorem inner_posSemidef_mul_nonneg {m n : Type*} [Fintype m] [Fintype n] {P : Matrix m m ℝ}
    (hP : P.PosSemidef) (X : Matrix m n ℝ) : 0 ≤ ⟪P * X, X⟫ := by
  have h := inner_transpose_mul_self_nonneg Xᵀ hP
  rw [Matrix.transpose_transpose, real_inner_comm] at h
  rwa [Frobenius.inner_mul_right]

/-! ### Projectors and resolvents -/

/-- An orthogonal projector `Z Zᵀ` (`Z` with orthonormal columns) satisfies `Z Zᵀ ⪯ 1`. -/
theorem posSemidef_one_sub_mul_transpose {k : Type*} [Fintype k] [DecidableEq k] {r : Type*}
    [Fintype r] [DecidableEq r] {Z : Matrix k r ℝ} (hZ : Zᵀ * Z = 1) :
    (1 - Z * Zᵀ).PosSemidef := by
  have hidem : Z * Zᵀ * (Z * Zᵀ) = Z * Zᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Zᵀ, hZ, Matrix.one_mul]
  have e : (1 - Z * Zᵀ) = (1 - Z * Zᵀ)ᴴ * (1 - Z * Zᵀ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hidem]
    abel
  rw [e]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `c 1 + h Q` is invertible for `c > 0`, `h ≥ 0` and `Q ⪰ 0`. -/
theorem isUnit_smul_one_add_smul_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {c h : ℝ} {Q : Matrix n n ℝ} (hc : 0 < c) (hh : 0 ≤ h) (hQ : Q.PosSemidef) :
    IsUnit (c • (1 : Matrix n n ℝ) + h • Q) :=
  ((PosDef.one.smul hc).add_posSemidef (hQ.smul hh)).isUnit

/-! ### Eigenvectors of a Gram matrix -/

section Gram

variable {m n : Type*} [Fintype m] [Fintype n]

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

/-! ### The hypotheses can hold -/

example (X : Matrix (Fin 2) (Fin 3) ℝ) : 0 ≤ ⟪Xᵀ * X, (1 : Matrix (Fin 3) (Fin 3) ℝ)⟫ :=
  inner_transpose_mul_self_nonneg X Matrix.PosSemidef.one

example (X : Matrix (Fin 2) (Fin 3) ℝ) : 0 ≤ ⟪X * (Xᵀ * X), X⟫ :=
  inner_mul_posSemidef_nonneg (posSemidef_transpose_mul_self X) X

example (X : Matrix (Fin 2) (Fin 3) ℝ) : 0 ≤ ⟪(X * Xᵀ) * X, X⟫ :=
  inner_posSemidef_mul_nonneg (posSemidef_mul_transpose_self X) X

/-- A unit column `z` gives the projector `z zᵀ ⪯ 1`. -/
example : (1 - !![(1 : ℝ); 0] * (!![(1 : ℝ); 0])ᵀ).PosSemidef :=
  posSemidef_one_sub_mul_transpose (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])

example : IsUnit ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 : ℝ) • !![1, 1; 1, 1]) :=
  isUnit_smul_one_add_smul_of_posSemidef one_pos (by norm_num) <| by
    convert posSemidef_transpose_mul_self (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The kernel vector `(0, 1)` of `A = diag(1, 0)`, with the eigenbasis `V = 1` of `Aᵀ A`. -/
example : (diagonal ![(1 : ℝ), 0] * 1) *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ ![0, 1]) = 0 :=
  mul_mulVec_transpose_mulVec_eq_zero (d := ![1, 0])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) (by simp)
    (by ext i; fin_cases i <;> simp [mulVec_diagonal])

end LeanDLRA
