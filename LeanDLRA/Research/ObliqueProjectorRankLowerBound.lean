import LeanDLRA.Research.ObliqueProjectorLowerBound
import LeanDLRA.DLRA.DynamicallyOrthogonal

/-!
# Oblique tangent projectors of rank `r` on `m × n` matrices: error `2π k ε` at normal component `ε`

`LeanDLRA/Research/ObliqueProjectorLowerBound.lean` treats `2 × 2` matrices of rank one. This file
embeds its circle of states into `m × n` matrices of rank `r = κ + 1` with `κ` frozen modes, and
reduces every method of rank `r` to a method of rank one on the turning block. The frames below
have `κ + 2` orthonormal columns, so the construction needs `r + 1 ≤ min(m, n)`.

Let `W = [W_f, W₂]` and `Z = [Z_f, Z₂]` have orthonormal columns (`W_f`, `Z_f` with `κ` columns,
`W₂`, `Z₂` with two). With `Φ X̂ = W₂ X̂ Z₂ᵀ` the states are

  `Y(θ) = W_f Z_fᵀ + Φ(u(θ) e₁ᵀ)`,   `u(θ) = (cos θ, sin θ)`,

of rank `κ + 1`: the `κ` modes `W_f Z_fᵀ` stay fixed, and the left singular direction `W₂ u(θ)`
turns in the plane spanned by the dominant direction `W₂ e₁` and the neglected direction `W₂ e₂`;
the row space does not move. Here `Y(θ) = L(θ) Rᵀ` with `L(θ) = [W_f, W₂ u(θ)]` and
`R = [Z_f, Z₂ e₁]` orthonormal, and the frame velocity `L'(θ) = [0, W₂ u⊥(θ)]` satisfies
`L(θ)ᵀ L'(θ) = 0` and has norm one. These two facts about the frame are proved here; the
turning of the tangent space (the integral of the frame speed) is not defined in this file, and
that it equals the parameter length `2π k` on `[0, 2π k]` is a statement on paper only.
`N(θ) = Φ(u⊥(θ) e₂ᵀ)` is a unit normal and `B(θ) = Φ(u(θ) e₂ᵀ)` a unit tangent at `Y(θ)`.

A method `Ẏ = Π(Y) Ȧ` in which `Π(Y(θ))` is the identity on `tangentSpaceAt (Y(θ))`, maps into it,
and `θ ↦ Π(Y(θ)) N(θ)` is continuous compresses to `Π̂(Ŷ) = Φ* Π(W_f Z_fᵀ + Φ Ŷ) Φ`, with
`Φ* X = W₂ᵀ X Z₂`; `Π̂` has the three properties that the `2 × 2` file requires along its circle.
The data built there for `Π̂` lift: with `ρ(θ) = Π(Y(θ)) N(θ) - Φ Φ* Π(Y(θ)) N(θ)`, the part of
`Π(Y(θ)) N(θ)` outside the turning block, and `β` the tangential error of the `2 × 2` data `Â`,

  `A(t) = W_f Z_fᵀ + Φ Â(t) - ∫₀ᵗ s β(r) ρ(θ₀ + s r) dr`.

Then `Y(θ₀ + s t)` solves `Ẏ = Π(Y) Ȧ`, the component `⟪N, A - Y⟫` of the error along `N` is `s ε`
at all times, `⟪B, A - Y⟫ = β`, and the error at parameter length `2π k` is at least `2π k ε`.

The part of the data velocity that the method discards is a multiple of the one kernel direction
`q = N - Π(Y) N`: `Ȧ - Π(Y) Ȧ = s β q` (`liftDeriv_eq`). The main theorem states this, and the
statement needs it. Without it, when `m` or `n` exceeds `r + 1`, data with a growing component
along a second normal direction orthogonal to `N` would meet the other requirements for every
start angle, and the bound on the error would say nothing about the method. With it the error
velocity is `a q`; the constant component along `N` forces `a = s ⟪B, A - Y⟫`, so the data are
determined by `θ₀` and `s`, as for `2 × 2` matrices.

The bound `2π k ε` on these data holds for every method of the class. As in the `2 × 2` file,
`ε` is the component of the error along the one normal direction `N`, not the distance of `A` to
the matrices of rank at most `r`. This file bounds that distance by `ε` only in the subclass
below; for other `Π` it proves no bound on the distance, and none on the full normal part of the
error.

If `Π(Y(θ)) N(θ)` is a multiple of `B(θ)` for every `θ` (as for the family `turningObliqueProj`
at the end of this file), then `ρ = 0`, `A - (Y + β B) = s ε N` with `Y + β B` of rank at most
`r`, and the data stay within `ε` of the matrices of rank at most `r`; this is part of the
statement.

## Main results

* `ObliqueProjectorRankLowerBound.exists_data_two_pi_mul_le_norm_sub_of_frames`: the data for
  every method of the class, for given frames, with the discarded velocity along `N - Π(Y) N`,
  and the distance bound in the subclass.
* `ObliqueProjectorRankLowerBound.exists_frames`: frames exist when `κ + 2` is at most the number
  of rows and of columns.
* `ObliqueProjectorRankLowerBoundExample.rank_turningState`, `turningState_eq_mul_transpose`,
  `transpose_turningFrame_mul_turningFrameDeriv`, `norm_turningFrameDeriv`: the states have rank
  `κ + 1` and their frame turns at unit speed.
* `ObliqueProjectorRankLowerBoundExample.turningObliqueProj`: oblique methods in the subclass.
-/

open Set MeasureTheory Real
open scoped RealInnerProductSpace Matrix LeanDLRA.Frobenius

namespace LeanDLRA.ObliqueProjectorRankLowerBoundExample

open LeanDLRA.QuasiOptimalitySpeedExample LeanDLRA.RankStatePriceExample
  LeanDLRA.ObliqueProjectorLowerBoundExample

variable {m n κ : Type*} [Fintype m] [Fintype n]

/-! ### Frames -/

/-- The four relations of an orthonormal frame `W = [W_f, W₂]`. -/
theorem frame_relations {p : Type*} [Fintype p] [DecidableEq κ] {W : Matrix p (κ ⊕ Fin 2) ℝ}
    (hW : Wᵀ * W = 1) :
    W.toCols₁ᵀ * W.toCols₁ = 1 ∧ W.toCols₁ᵀ * W.toCols₂ = 0 ∧ W.toCols₂ᵀ * W.toCols₁ = 0 ∧
      W.toCols₂ᵀ * W.toCols₂ = 1 := by
  have h := hW
  rw [← Matrix.fromCols_toCols W, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols,
    ← Matrix.fromBlocks_one] at h
  exact Matrix.fromBlocks_inj.1 h

/-- The embedding `Φ X̂ = W₂ X̂ Z₂ᵀ` of `2 × 2` matrices as the turning block. -/
noncomputable def blockEmbed (W : Matrix m (κ ⊕ Fin 2) ℝ) (Z : Matrix n (κ ⊕ Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix m n ℝ :=
  Frobenius.sandwichCLM W.toCols₂ Z.toCols₂ᵀ

/-- The compression `Φ* X = W₂ᵀ X Z₂` onto the turning block. -/
noncomputable def blockCompress (W : Matrix m (κ ⊕ Fin 2) ℝ) (Z : Matrix n (κ ⊕ Fin 2) ℝ) :
    Matrix m n ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  Frobenius.sandwichCLM W.toCols₂ᵀ Z.toCols₂

/-- The `κ` frozen modes `W_f Z_fᵀ`. -/
noncomputable def frozenState [Fintype κ] (W : Matrix m (κ ⊕ Fin 2) ℝ)
    (Z : Matrix n (κ ⊕ Fin 2) ℝ) : Matrix m n ℝ :=
  W.toCols₁ * Z.toCols₁ᵀ

/-- The states `Y(θ) = W_f Z_fᵀ + Φ(u(θ) e₁ᵀ)` of rank `κ + 1`. -/
noncomputable def turningState [Fintype κ] (W : Matrix m (κ ⊕ Fin 2) ℝ)
    (Z : Matrix n (κ ⊕ Fin 2) ℝ) (θ : ℝ) : Matrix m n ℝ :=
  frozenState W Z + blockEmbed W Z (involuteState θ)

/-- The unit normal `N(θ) = Φ(u⊥(θ) e₂ᵀ)` at `Y(θ)`. -/
noncomputable def turningNormal (W : Matrix m (κ ⊕ Fin 2) ℝ) (Z : Matrix n (κ ⊕ Fin 2) ℝ)
    (θ : ℝ) : Matrix m n ℝ :=
  blockEmbed W Z (loopNormal θ)

/-- The unit tangent `B(θ) = Φ(u(θ) e₂ᵀ)` at `Y(θ)`. -/
noncomputable def turningSide (W : Matrix m (κ ⊕ Fin 2) ℝ) (Z : Matrix n (κ ⊕ Fin 2) ℝ)
    (θ : ℝ) : Matrix m n ℝ :=
  blockEmbed W Z (loopSide θ)

variable {W : Matrix m (κ ⊕ Fin 2) ℝ} {Z : Matrix n (κ ⊕ Fin 2) ℝ}

lemma blockEmbed_apply (X : Matrix (Fin 2) (Fin 2) ℝ) :
    blockEmbed W Z X = W.toCols₂ * X * Z.toCols₂ᵀ := rfl

lemma blockCompress_apply (X : Matrix m n ℝ) :
    blockCompress W Z X = W.toCols₂ᵀ * X * Z.toCols₂ := rfl

/-- `Φ* Φ = 1`. -/
theorem blockCompress_blockEmbed [DecidableEq κ] (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1)
    (X : Matrix (Fin 2) (Fin 2) ℝ) : blockCompress W Z (blockEmbed W Z X) = X := by
  obtain ⟨-, -, -, hW₂⟩ := frame_relations hW
  obtain ⟨-, -, -, hZ₂⟩ := frame_relations hZ
  rw [blockCompress_apply, blockEmbed_apply, Matrix.mul_assoc, Matrix.mul_assoc, hZ₂,
    Matrix.mul_one, ← Matrix.mul_assoc, hW₂, Matrix.one_mul]

/-- `Φ*` is the adjoint of `Φ`. -/
theorem inner_blockEmbed (X : Matrix (Fin 2) (Fin 2) ℝ) (Y : Matrix m n ℝ) :
    ⟪blockEmbed W Z X, Y⟫ = ⟪X, blockCompress W Z Y⟫ := by
  rw [blockEmbed_apply, blockCompress_apply, Frobenius.inner_mul_right, Matrix.transpose_transpose,
    Frobenius.inner_mul_left, Matrix.mul_assoc]

/-- `Φ` is an isometry for the inner product. -/
theorem inner_blockEmbed_blockEmbed [DecidableEq κ] (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1)
    (X X' : Matrix (Fin 2) (Fin 2) ℝ) : ⟪blockEmbed W Z X, blockEmbed W Z X'⟫ = ⟪X, X'⟫ := by
  rw [inner_blockEmbed, blockCompress_blockEmbed hW hZ]

theorem norm_blockEmbed [DecidableEq κ] (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1)
    (X : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖blockEmbed W Z X‖ = ‖X‖ := by
  have h := inner_blockEmbed_blockEmbed hW hZ X X
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- What `Φ Φ*` leaves out is orthogonal to the turning block. -/
theorem inner_blockEmbed_sub_blockEmbed_blockCompress [DecidableEq κ]
    (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1)
    (X : Matrix (Fin 2) (Fin 2) ℝ) (Y : Matrix m n ℝ) :
    ⟪blockEmbed W Z X, Y - blockEmbed W Z (blockCompress W Z Y)⟫ = 0 := by
  rw [inner_sub_right, inner_blockEmbed_blockEmbed hW hZ, inner_blockEmbed, sub_self]

lemma norm_turningNormal [DecidableEq κ] (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) (θ : ℝ) :
    ‖turningNormal W Z θ‖ = 1 := by
  rw [turningNormal, norm_blockEmbed hW hZ, norm_loopNormal]

lemma norm_turningSide [DecidableEq κ] (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) (θ : ℝ) :
    ‖turningSide W Z θ‖ = 1 := by
  rw [turningSide, norm_blockEmbed hW hZ, norm_loopSide]

/-! ### Tangent and normal directions at the states -/

/-- A `2 × 2` matrix orthogonal to `N(θ)` is a tangent vector `Â Y(θ) + Y(θ) B̂` at `u(θ) e₁ᵀ`. -/
lemma exists_eq_mul_involuteState_add {θ : ℝ} {X : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ⟪loopNormal θ, X⟫ = 0) :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, X = A * involuteState θ + involuteState θ * B := by
  rw [inner_loopNormal] at h
  have hs := Real.sin_sq_add_cos_sq θ
  refine ⟨!![X 0 0 * Real.cos θ, X 0 0 * Real.sin θ; X 1 0 * Real.cos θ, X 1 0 * Real.sin θ],
    !![0, Real.cos θ * X 0 1 + Real.sin θ * X 1 1; 0, 0], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [involuteState]
  · linear_combination -(X 0 0) * hs
  · linear_combination (-Real.sin θ) * h - X 0 1 * hs
  · linear_combination -(X 1 0) * hs
  · linear_combination Real.cos θ * h - X 1 1 * hs

lemma loopNormal_mul_transpose_involuteState (θ : ℝ) :
    loopNormal θ * (involuteState θ)ᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [loopNormal, involuteState, Matrix.mul_apply, Fin.sum_univ_two]

lemma transpose_involuteState_mul_loopNormal (θ : ℝ) :
    (involuteState θ)ᵀ * loopNormal θ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [loopNormal, involuteState, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **Block tangents are tangent.** If `⟪N̂(θ), X̂⟫ = 0`, then `Φ X̂` lies in the tangent space at
`Y(θ)`. -/
theorem blockEmbed_mem_tangentSpaceAt [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1)
    (hZ : Zᵀ * Z = 1) {θ : ℝ}
    {X : Matrix (Fin 2) (Fin 2) ℝ} (h : ⟪loopNormal θ, X⟫ = 0) :
    blockEmbed W Z X ∈ tangentSpaceAt (turningState W Z θ) := by
  obtain ⟨-, -, hW21, hW22⟩ := frame_relations hW
  obtain ⟨-, hZ12, -, hZ22⟩ := frame_relations hZ
  obtain ⟨A, B, rfl⟩ := exists_eq_mul_involuteState_add h
  refine ⟨W.toCols₂ * A * W.toCols₂ᵀ, Z.toCols₂ * B * Z.toCols₂ᵀ, ?_⟩
  have h1 : ∀ X : Matrix κ n ℝ, W.toCols₂ᵀ * (W.toCols₁ * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, hW21, Matrix.zero_mul]
  have h2 : ∀ X : Matrix (Fin 2) n ℝ, W.toCols₂ᵀ * (W.toCols₂ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hW22, Matrix.one_mul]
  have h3 : ∀ X : Matrix (Fin 2) n ℝ, Z.toCols₁ᵀ * (Z.toCols₂ * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, hZ12, Matrix.zero_mul]
  have h4 : ∀ X : Matrix (Fin 2) n ℝ, Z.toCols₂ᵀ * (Z.toCols₂ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hZ22, Matrix.one_mul]
  simp only [turningState, frozenState, blockEmbed_apply, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc, h1, h2, h3, h4, Matrix.mul_zero, zero_add]

/-- **`N(θ)` is normal:** it is orthogonal to the tangent space at `Y(θ)`. -/
theorem inner_turningNormal_of_mem [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1)
    (hZ : Zᵀ * Z = 1) {θ : ℝ}
    {X : Matrix m n ℝ} (hX : X ∈ tangentSpaceAt (turningState W Z θ)) :
    ⟪turningNormal W Z θ, X⟫ = 0 := by
  obtain ⟨-, hW12, -, hW22⟩ := frame_relations hW
  obtain ⟨-, -, hZ21, hZ22⟩ := frame_relations hZ
  obtain ⟨A, B, rfl⟩ := hX
  have hNY : turningNormal W Z θ * (turningState W Z θ)ᵀ = 0 := by
    have h1 : ∀ X : Matrix κ m ℝ, Z.toCols₂ᵀ * (Z.toCols₁ * X) = 0 := fun X => by
      rw [← Matrix.mul_assoc, hZ21, Matrix.zero_mul]
    have h2 : ∀ X : Matrix (Fin 2) m ℝ, Z.toCols₂ᵀ * (Z.toCols₂ * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hZ22, Matrix.one_mul]
    have h3 : ∀ X : Matrix (Fin 2) m ℝ, loopNormal θ * ((involuteState θ)ᵀ * X) = 0 :=
      fun X => by rw [← Matrix.mul_assoc, loopNormal_mul_transpose_involuteState, Matrix.zero_mul]
    simp only [turningNormal, turningState, frozenState, blockEmbed_apply, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add, Matrix.mul_assoc, h1, h2,
      h3, Matrix.mul_zero, add_zero]
  have hYN : (turningState W Z θ)ᵀ * turningNormal W Z θ = 0 := by
    have h1 : ∀ X : Matrix (Fin 2) n ℝ, W.toCols₁ᵀ * (W.toCols₂ * X) = 0 := fun X => by
      rw [← Matrix.mul_assoc, hW12, Matrix.zero_mul]
    have h2 : ∀ X : Matrix (Fin 2) n ℝ, W.toCols₂ᵀ * (W.toCols₂ * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hW22, Matrix.one_mul]
    have h3 : ∀ X : Matrix (Fin 2) n ℝ, (involuteState θ)ᵀ * (loopNormal θ * X) = 0 :=
      fun X => by rw [← Matrix.mul_assoc, transpose_involuteState_mul_loopNormal, Matrix.zero_mul]
    simp only [turningNormal, turningState, frozenState, blockEmbed_apply, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_assoc, h1, h2,
      h3, Matrix.mul_zero, add_zero]
  have e1 : ⟪turningNormal W Z θ, A * turningState W Z θ⟫ = 0 := by
    rw [Frobenius.inner_mul_right', hNY, inner_zero_left]
  have e2 : ⟪turningNormal W Z θ, turningState W Z θ * B⟫ = 0 := by
    rw [Frobenius.inner_mul_left', hYN, inner_zero_left]
  rw [inner_add_right, e1, e2, add_zero]

/-! ### Rank and frame of the states -/

/-- The left frame `L(θ) = [W_f, W₂ u(θ)]` of `Y(θ)`. -/
noncomputable def turningFrame (W : Matrix m (κ ⊕ Fin 2) ℝ) (θ : ℝ) : Matrix m (κ ⊕ Fin 1) ℝ :=
  Matrix.fromCols W.toCols₁ (W.toCols₂ * rotCol θ)

/-- The velocity `L'(θ) = [0, W₂ u⊥(θ)]` of the left frame. -/
noncomputable def turningFrameDeriv (W : Matrix m (κ ⊕ Fin 2) ℝ) (θ : ℝ) :
    Matrix m (κ ⊕ Fin 1) ℝ :=
  Matrix.fromCols 0 (W.toCols₂ * !![-Real.sin θ; Real.cos θ])

/-- The right frame `R = [Z_f, Z₂ e₁]` of `Y(θ)`; it does not depend on `θ`. -/
noncomputable def turningCoframe (Z : Matrix n (κ ⊕ Fin 2) ℝ) : Matrix n (κ ⊕ Fin 1) ℝ :=
  Matrix.fromCols Z.toCols₁ (Z.toCols₂ * rotCol 0)

/-- `[W_f, W₂ c]` has orthonormal columns when `cᵀ c = 1`. -/
lemma transpose_fromCols_mul_self {p : Type*} [Fintype p] [DecidableEq κ]
    {V : Matrix p (κ ⊕ Fin 2) ℝ} (hV : Vᵀ * V = 1) {c : Matrix (Fin 2) (Fin 1) ℝ}
    (hc : cᵀ * c = 1) :
    (Matrix.fromCols V.toCols₁ (V.toCols₂ * c))ᵀ * Matrix.fromCols V.toCols₁ (V.toCols₂ * c) =
      1 := by
  obtain ⟨h11, h12, h21, h22⟩ := frame_relations hV
  have e12 : V.toCols₁ᵀ * (V.toCols₂ * c) = 0 := by
    rw [← Matrix.mul_assoc, h12, Matrix.zero_mul]
  have e21 : (V.toCols₂ * c)ᵀ * V.toCols₁ = 0 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, h21, Matrix.mul_zero]
  have e22 : (V.toCols₂ * c)ᵀ * (V.toCols₂ * c) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V.toCols₂ᵀ, h22,
      Matrix.one_mul, hc]
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, h11, e12, e21, e22,
    Matrix.fromBlocks_one]

lemma transpose_turningFrame_mul_self [DecidableEq κ] (hW : Wᵀ * W = 1) (θ : ℝ) :
    (turningFrame W θ)ᵀ * turningFrame W θ = 1 :=
  transpose_fromCols_mul_self hW (rotCol_transpose_mul_self θ)

lemma transpose_turningCoframe_mul_self [DecidableEq κ] (hZ : Zᵀ * Z = 1) :
    (turningCoframe Z)ᵀ * turningCoframe Z = 1 :=
  transpose_fromCols_mul_self hZ (rotCol_transpose_mul_self 0)

/-- **The states factor as `Y(θ) = L(θ) Rᵀ`** with orthonormal frames `L(θ)` and `R`. -/
theorem turningState_eq_mul_transpose [Fintype κ] (θ : ℝ) :
    turningState W Z θ = turningFrame W θ * (turningCoframe Z)ᵀ := by
  rw [turningFrame, turningCoframe, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
    Matrix.transpose_mul, turningState, frozenState, blockEmbed_apply,
    involuteState_eq θ, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- **The states have rank `κ + 1`.** -/
theorem rank_turningState [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) (θ : ℝ) :
    (turningState W Z θ).rank = Fintype.card κ + 1 := by
  rw [turningState_eq_mul_transpose,
    DynamicallyOrthogonal.rank_mul_transpose
      (by rw [transpose_turningFrame_mul_self hW]; simp)
      (by rw [transpose_turningCoframe_mul_self hZ]; simp),
    Fintype.card_sum, Fintype.card_fin]

/-- **The frame turns at unit speed:** `L'` is the derivative of `L`. -/
theorem hasDerivAt_turningFrame [Fintype κ] (θ : ℝ) :
    HasDerivAt (turningFrame W) (turningFrameDeriv W θ) θ := by
  set c₁ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0] with hc₁
  set c₂ : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1] with hc₂
  have e : turningFrame W = fun x => Matrix.fromCols W.toCols₁ 0 +
      Real.cos x • Matrix.fromCols 0 (W.toCols₂ * c₁) +
      Real.sin x • Matrix.fromCols 0 (W.toCols₂ * c₂) := by
    funext x
    ext i (j | j)
    · simp [turningFrame]
    · fin_cases j
      simp [turningFrame, rotCol, hc₁, hc₂, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  have h := ((hasDerivAt_const θ (Matrix.fromCols W.toCols₁ (0 : Matrix m (Fin 1) ℝ))).add
    ((Real.hasDerivAt_cos θ).smul_const (Matrix.fromCols 0 (W.toCols₂ * c₁)))).add
    ((Real.hasDerivAt_sin θ).smul_const (Matrix.fromCols 0 (W.toCols₂ * c₂)))
  rw [e]
  refine h.congr_deriv ?_
  ext i (j | j)
  · simp [turningFrameDeriv]
  · fin_cases j
    simp [turningFrameDeriv, hc₁, hc₂, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- The frame velocity is orthogonal to the frame (`L(θ)ᵀ L'(θ) = 0`). -/
theorem transpose_turningFrame_mul_turningFrameDeriv [DecidableEq κ] (hW : Wᵀ * W = 1) (θ : ℝ) :
    (turningFrame W θ)ᵀ * turningFrameDeriv W θ = 0 := by
  obtain ⟨-, h12, -, h22⟩ := frame_relations hW
  have e : (rotCol θ)ᵀ * (!![-Real.sin θ; Real.cos θ] : Matrix (Fin 2) (Fin 1) ℝ) = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [rotCol, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [turningFrame, turningFrameDeriv, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols,
    Matrix.mul_zero, Matrix.mul_zero, ← Matrix.mul_assoc, h12, Matrix.zero_mul,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W.toCols₂ᵀ, h22, Matrix.one_mul, e,
    Matrix.fromBlocks_zero]

/-- The frame velocity has norm one. -/
theorem norm_turningFrameDeriv [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1) (θ : ℝ) :
    ‖turningFrameDeriv W θ‖ = 1 := by
  obtain ⟨-, -, -, h22⟩ := frame_relations hW
  have e : (!![-Real.sin θ; Real.cos θ] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *
      !![-Real.sin θ; Real.cos θ] = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination Real.sin_sq_add_cos_sq θ
  have e2 : (W.toCols₂ * !![-Real.sin θ; Real.cos θ])ᵀ *
      (W.toCols₂ * !![-Real.sin θ; Real.cos θ]) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W.toCols₂ᵀ, h22,
      Matrix.one_mul, e]
  have h : ‖turningFrameDeriv W θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Frobenius.inner_eq_trace, turningFrameDeriv,
      Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, e2]
    simp [Matrix.trace, Fintype.sum_sum_type]
  nlinarith [norm_nonneg (turningFrameDeriv W θ)]

/-! ### The compressed method, the leak, and the lifted data -/

/-- The compressed method `Π̂(Ŷ) = Φ* Π(W_f Z_fᵀ + Φ Ŷ) Φ` on `2 × 2` matrices. -/
noncomputable def compressedProj [Fintype κ] (W : Matrix m (κ ⊕ Fin 2) ℝ)
    (Z : Matrix n (κ ⊕ Fin 2) ℝ) (proj : Matrix m n ℝ → Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ)
    (Y : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  (blockCompress W Z : Matrix m n ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) ∘ₗ
    proj (frozenState W Z + blockEmbed W Z Y) ∘ₗ
      (blockEmbed W Z : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix m n ℝ)

/-- The leak `ρ(θ) = Π(Y(θ)) N(θ) - Φ Φ* Π(Y(θ)) N(θ)`: the part of `Π(Y(θ)) N(θ)` outside the
turning block. -/
noncomputable def blockLeak [Fintype κ] (W : Matrix m (κ ⊕ Fin 2) ℝ)
    (Z : Matrix n (κ ⊕ Fin 2) ℝ) (proj : Matrix m n ℝ → Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ)
    (θ : ℝ) : Matrix m n ℝ :=
  proj (turningState W Z θ) (turningNormal W Z θ) -
    blockEmbed W Z (blockCompress W Z (proj (turningState W Z θ) (turningNormal W Z θ)))

/-- The rate `s β(r) ρ(θ₀ + s r)` at which the leak enters the data. -/
noncomputable def leakRate [Fintype κ] (W : Matrix m (κ ⊕ Fin 2) ℝ)
    (Z : Matrix n (κ ⊕ Fin 2) ℝ) (proj : Matrix m n ℝ → Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ)
    (θ₀ s ε r : ℝ) : Matrix m n ℝ :=
  (s * tanErr (compressedProj W Z proj) θ₀ s ε r) • blockLeak W Z proj (θ₀ + s * r)

/-- The data `A(t) = W_f Z_fᵀ + Φ Â(t) - ∫₀ᵗ s β(r) ρ(θ₀ + s r) dr`, with `Â` the data of
`LeanDLRA/Research/ObliqueProjectorLowerBound.lean` for the compressed method. -/
noncomputable def liftData [Fintype κ] (W : Matrix m (κ ⊕ Fin 2) ℝ)
    (Z : Matrix n (κ ⊕ Fin 2) ℝ) (proj : Matrix m n ℝ → Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ)
    (θ₀ s ε t : ℝ) : Matrix m n ℝ :=
  frozenState W Z + blockEmbed W Z (advData (compressedProj W Z proj) θ₀ s ε t) -
    ∫ r in (0 : ℝ)..t, leakRate W Z proj θ₀ s ε r

/-- The velocity `Φ Â'(t) - s β(t) ρ(θ₀ + s t)` of the data. -/
noncomputable def liftDeriv [Fintype κ] (W : Matrix m (κ ⊕ Fin 2) ℝ)
    (Z : Matrix n (κ ⊕ Fin 2) ℝ) (proj : Matrix m n ℝ → Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ)
    (θ₀ s ε t : ℝ) : Matrix m n ℝ :=
  blockEmbed W Z (advDeriv (compressedProj W Z proj) θ₀ s ε t) - leakRate W Z proj θ₀ s ε t

section Method

variable {proj : Matrix m n ℝ → Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}

lemma compressedProj_apply [Fintype κ] (θ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    compressedProj W Z proj (involuteState θ) X =
      blockCompress W Z (proj (turningState W Z θ) (blockEmbed W Z X)) := rfl

/-- The compressed method is the identity on the tangent space along the circle. -/
theorem compressedProj_of_inner_eq_zero [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1)
    (hZ : Zᵀ * Z = 1)
    (hT : ∀ θ, ∀ X ∈ tangentSpaceAt (turningState W Z θ), proj (turningState W Z θ) X = X)
    (θ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) (h : ⟪loopNormal θ, X⟫ = 0) :
    compressedProj W Z proj (involuteState θ) X = X := by
  rw [compressedProj_apply, hT θ _ (blockEmbed_mem_tangentSpaceAt hW hZ h),
    blockCompress_blockEmbed hW hZ]

/-- The compressed method maps into the tangent space along the circle. -/
theorem inner_loopNormal_compressedProj [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1)
    (hZ : Zᵀ * Z = 1)
    (hR : ∀ θ X, proj (turningState W Z θ) X ∈ tangentSpaceAt (turningState W Z θ))
    (θ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    ⟪loopNormal θ, compressedProj W Z proj (involuteState θ) X⟫ = 0 := by
  rw [compressedProj_apply, ← inner_blockEmbed]
  exact inner_turningNormal_of_mem hW hZ (hR θ _)

/-- The compressed method applied to the normal is continuous along the circle. -/
theorem continuous_compressedProj_loopNormal [Fintype κ]
    (hC : Continuous fun θ => proj (turningState W Z θ) (turningNormal W Z θ)) :
    Continuous fun θ => compressedProj W Z proj (involuteState θ) (loopNormal θ) :=
  (blockCompress W Z).continuous.comp hC

lemma continuous_blockLeak [Fintype κ]
    (hC : Continuous fun θ => proj (turningState W Z θ) (turningNormal W Z θ)) :
    Continuous (blockLeak W Z proj) :=
  hC.sub ((blockEmbed W Z).continuous.comp ((blockCompress W Z).continuous.comp hC))

lemma continuous_leakRate [Fintype κ]
    (hC : Continuous fun θ => proj (turningState W Z θ) (turningNormal W Z θ)) (θ₀ s ε : ℝ) :
    Continuous (leakRate W Z proj θ₀ s ε) :=
  (continuous_const.mul (continuous_tanErr (continuous_compressedProj_loopNormal hC) θ₀ s ε)).smul
    ((continuous_blockLeak hC).comp (by fun_prop : Continuous fun r : ℝ => θ₀ + s * r))

lemma inner_blockEmbed_leakRate [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1)
    (hZ : Zᵀ * Z = 1) (X : Matrix (Fin 2) (Fin 2) ℝ) (θ₀ s ε r : ℝ) :
    ⟪blockEmbed W Z X, leakRate W Z proj θ₀ s ε r⟫ = 0 := by
  rw [leakRate, real_inner_smul_right, blockLeak,
    inner_blockEmbed_sub_blockEmbed_blockCompress hW hZ, mul_zero]

/-- The leak is tangent at `Y(θ)`. -/
lemma blockLeak_mem [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1)
    (hR : ∀ θ X, proj (turningState W Z θ) X ∈ tangentSpaceAt (turningState W Z θ)) (θ : ℝ) :
    blockLeak W Z proj θ ∈ tangentSpaceAt (turningState W Z θ) :=
  Submodule.sub_mem _ (hR θ _) (blockEmbed_mem_tangentSpaceAt hW hZ
    (inner_loopNormal_compressedProj hW hZ hR θ (loopNormal θ)))

/-- `Π(Y(θ))` maps the lifted kernel direction `Φ q̂(θ)` of the compressed method to the leak. -/
theorem proj_blockEmbed_kerDir [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1)
    (hT : ∀ θ, ∀ X ∈ tangentSpaceAt (turningState W Z θ), proj (turningState W Z θ) X = X)
    (hR : ∀ θ X, proj (turningState W Z θ) X ∈ tangentSpaceAt (turningState W Z θ)) (θ : ℝ) :
    proj (turningState W Z θ) (blockEmbed W Z (kerDir (compressedProj W Z proj) θ)) =
      blockLeak W Z proj θ := by
  have hm := blockEmbed_mem_tangentSpaceAt hW hZ
    (inner_loopNormal_compressedProj hW hZ hR θ (loopNormal θ))
  rw [kerDir, map_sub, map_sub, hT θ _ hm]
  rfl

/-- **The state solves the method's equation for the lifted data:** `Π(Y) Ȧ = Ẏ`. -/
theorem proj_liftDeriv [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1)
    (hT : ∀ θ, ∀ X ∈ tangentSpaceAt (turningState W Z θ), proj (turningState W Z θ) X = X)
    (hR : ∀ θ X, proj (turningState W Z θ) X ∈ tangentSpaceAt (turningState W Z θ))
    (θ₀ s ε t : ℝ) :
    proj (turningState W Z (θ₀ + s * t)) (liftDeriv W Z proj θ₀ s ε t) =
      s • blockEmbed W Z (involuteStateDeriv (θ₀ + s * t)) := by
  have h1 := hT (θ₀ + s * t) _
    (blockEmbed_mem_tangentSpaceAt hW hZ (inner_loopNormal_involuteStateDeriv (θ₀ + s * t)))
  have h2 := hT (θ₀ + s * t) _ (blockLeak_mem hW hZ hR (θ₀ + s * t))
  simp only [liftDeriv, leakRate, advDeriv, map_add, map_sub, map_smul, h1, h2,
    proj_blockEmbed_kerDir hW hZ hT hR, add_sub_cancel_right]

lemma hasDerivAt_turningState [Fintype κ] (θ : ℝ) :
    HasDerivAt (turningState W Z) (blockEmbed W Z (involuteStateDeriv θ)) θ :=
  ((blockEmbed W Z).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_involuteState θ)).const_add
    (frozenState W Z)

/-- **The lifted data have the velocity `liftDeriv`.** -/
theorem hasDerivAt_liftData [Fintype κ]
    (hC : Continuous fun θ => proj (turningState W Z θ) (turningNormal W Z θ)) {θ₀ s : ℝ}
    (hs : s = 1 ∨ s = -1) (ε t : ℝ) :
    HasDerivAt (liftData W Z proj θ₀ s ε) (liftDeriv W Z proj θ₀ s ε t) t := by
  have h1 := (blockEmbed W Z).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_advData (θ₀ := θ₀) (continuous_compressedProj_loopNormal hC) hs ε t)
  have h2 := ((continuous_leakRate hC θ₀ s ε).integral_hasStrictDerivAt 0 t).hasDerivAt
  exact (h1.const_add (frozenState W Z)).sub h2

/-- The velocity of the data is the velocity of the state plus a multiple of `N - Π(Y) N`. -/
theorem liftDeriv_eq [Fintype κ] (θ₀ s ε t : ℝ) :
    liftDeriv W Z proj θ₀ s ε t = s • blockEmbed W Z (involuteStateDeriv (θ₀ + s * t)) +
      (s * tanErr (compressedProj W Z proj) θ₀ s ε t) •
        (turningNormal W Z (θ₀ + s * t) -
          proj (turningState W Z (θ₀ + s * t)) (turningNormal W Z (θ₀ + s * t))) := by
  simp only [liftDeriv, leakRate, blockLeak, advDeriv, kerDir, map_add, map_smul, map_sub,
    compressedProj_apply, turningNormal]
  module

lemma inner_blockEmbed_integral_leakRate [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1)
    (hZ : Zᵀ * Z = 1)
    (hC : Continuous fun θ => proj (turningState W Z θ) (turningNormal W Z θ))
    (X : Matrix (Fin 2) (Fin 2) ℝ) (θ₀ s ε t : ℝ) :
    ⟪blockEmbed W Z X, ∫ r in (0 : ℝ)..t, leakRate W Z proj θ₀ s ε r⟫ = 0 := by
  have h := (innerSL ℝ (blockEmbed W Z X)).intervalIntegral_comp_comm
    ((continuous_leakRate hC θ₀ s ε).intervalIntegrable (μ := volume) 0 t)
  simp only [innerSL_apply_apply, inner_blockEmbed_leakRate hW hZ,
    intervalIntegral.integral_zero] at h
  exact h.symm

lemma liftData_sub_turningState [Fintype κ] (θ₀ s ε t : ℝ) :
    liftData W Z proj θ₀ s ε t - turningState W Z (θ₀ + s * t) =
      blockEmbed W Z (advData (compressedProj W Z proj) θ₀ s ε t - involuteState (θ₀ + s * t)) -
        ∫ r in (0 : ℝ)..t, leakRate W Z proj θ₀ s ε r := by
  rw [liftData, turningState, map_sub]
  abel

/-- **The component of the error along `N` is `s ε` at all times.** -/
theorem inner_turningNormal_liftData_sub [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1)
    (hZ : Zᵀ * Z = 1)
    (hR : ∀ θ X, proj (turningState W Z θ) X ∈ tangentSpaceAt (turningState W Z θ))
    (hC : Continuous fun θ => proj (turningState W Z θ) (turningNormal W Z θ)) (θ₀ s ε t : ℝ) :
    ⟪turningNormal W Z (θ₀ + s * t), liftData W Z proj θ₀ s ε t - turningState W Z (θ₀ + s * t)⟫ =
      s * ε := by
  rw [liftData_sub_turningState, inner_sub_right, turningNormal,
    inner_blockEmbed_blockEmbed hW hZ,
    inner_loopNormal_advData_sub (continuous_compressedProj_loopNormal hC)
      (inner_loopNormal_compressedProj hW hZ hR),
    inner_blockEmbed_integral_leakRate hW hZ hC, sub_zero]

/-- **The component of the error along `B` is the tangential error `β` of the `2 × 2` data.** -/
theorem inner_turningSide_liftData_sub [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1)
    (hZ : Zᵀ * Z = 1)
    (hR : ∀ θ X, proj (turningState W Z θ) X ∈ tangentSpaceAt (turningState W Z θ))
    (hC : Continuous fun θ => proj (turningState W Z θ) (turningNormal W Z θ)) (θ₀ s ε t : ℝ) :
    ⟪turningSide W Z (θ₀ + s * t), liftData W Z proj θ₀ s ε t - turningState W Z (θ₀ + s * t)⟫ =
      tanErr (compressedProj W Z proj) θ₀ s ε t := by
  rw [liftData_sub_turningState, inner_sub_right, turningSide,
    inner_blockEmbed_blockEmbed hW hZ,
    inner_loopSide_advData_sub (continuous_compressedProj_loopNormal hC)
      (inner_loopNormal_compressedProj hW hZ hR),
    inner_blockEmbed_integral_leakRate hW hZ hC, sub_zero]

theorem abs_tanErr_le_norm_liftData_sub [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1)
    (hZ : Zᵀ * Z = 1)
    (hR : ∀ θ X, proj (turningState W Z θ) X ∈ tangentSpaceAt (turningState W Z θ))
    (hC : Continuous fun θ => proj (turningState W Z θ) (turningNormal W Z θ)) (θ₀ s ε t : ℝ) :
    |tanErr (compressedProj W Z proj) θ₀ s ε t| ≤
      ‖liftData W Z proj θ₀ s ε t - turningState W Z (θ₀ + s * t)‖ := by
  rw [← inner_turningSide_liftData_sub hW hZ hR hC θ₀ s ε t]
  calc _ ≤ ‖turningSide W Z (θ₀ + s * t)‖ *
        ‖liftData W Z proj θ₀ s ε t - turningState W Z (θ₀ + s * t)‖ :=
        abs_real_inner_le_norm _ _
    _ = _ := by rw [norm_turningSide hW hZ, one_mul]

/-! ### The subclass: data within `ε` of rank `r` -/

lemma rank_turningState_add_smul_turningSide_le [Fintype κ] (θ β : ℝ) :
    (turningState W Z θ + β • turningSide W Z θ).rank ≤ Fintype.card κ + 1 := by
  have e2 : rotCol θ * (!![1; β] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ =
      involuteState θ + β • loopSide θ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotCol, involuteState, loopSide, Matrix.mul_apply, mul_comm]
  have e : turningState W Z θ + β • turningSide W Z θ =
      turningFrame W θ * (Matrix.fromCols Z.toCols₁ (Z.toCols₂ * !![1; β]))ᵀ := by
    rw [turningFrame, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
      Matrix.transpose_mul, turningState, turningSide, frozenState, blockEmbed_apply,
      blockEmbed_apply,
      show W.toCols₂ * rotCol θ * ((!![1; β] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * Z.toCols₂ᵀ) =
        W.toCols₂ * (rotCol θ * (!![1; β] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ) * Z.toCols₂ᵀ by
          simp only [Matrix.mul_assoc],
      e2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, add_assoc]
  rw [e]
  calc _ ≤ (turningFrame W θ).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (κ ⊕ Fin 1) := Matrix.rank_le_card_width _
    _ = Fintype.card κ + 1 := by simp

/-- **In the subclass the data are `Y + β B + s ε N`.** If `Π(Y(θ)) N(θ)` is a multiple of
`B(θ)` for every `θ`, the leak vanishes, the compressed method has `Π̂ N̂` with a zero first
column, and the lifted data are `A(t) = Y(θ₀ + s t) + β(t) B(θ₀ + s t) + s ε N(θ₀ + s t)`. -/
theorem liftData_eq_of_forall_eq_smul [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1)
    (hZ : Zᵀ * Z = 1)
    (hR : ∀ θ X, proj (turningState W Z θ) X ∈ tangentSpaceAt (turningState W Z θ))
    (hF : ∀ θ, ∃ c : ℝ, proj (turningState W Z θ) (turningNormal W Z θ) =
      c • turningSide W Z θ) (θ₀ s ε t : ℝ) :
    liftData W Z proj θ₀ s ε t = turningState W Z (θ₀ + s * t) +
      tanErr (compressedProj W Z proj) θ₀ s ε t • turningSide W Z (θ₀ + s * t) +
        (s * ε) • turningNormal W Z (θ₀ + s * t) := by
  have hL : ∀ θ, blockLeak W Z proj θ = 0 := fun θ => by
    obtain ⟨c, hc⟩ := hF θ
    rw [blockLeak, hc, map_smul, map_smul, turningSide, blockCompress_blockEmbed hW hZ, sub_self]
  have hr : ∀ r, restRate (compressedProj W Z proj) θ₀ s ε r = 0 := fun r => by
    obtain ⟨c, hc⟩ := hF (θ₀ + s * r)
    have e : compressedProj W Z proj (involuteState (θ₀ + s * r)) (loopNormal (θ₀ + s * r)) =
        c • loopSide (θ₀ + s * r) := by
      rw [compressedProj_apply, ← turningNormal, hc, map_smul, turningSide,
        blockCompress_blockEmbed hW hZ]
    have h0 : compressedProj W Z proj (involuteState (θ₀ + s * r)) (loopNormal (θ₀ + s * r))
        0 0 = 0 := by rw [e]; simp [loopSide]
    have h1 : compressedProj W Z proj (involuteState (θ₀ + s * r)) (loopNormal (θ₀ + s * r))
        1 0 = 0 := by rw [e]; simp [loopSide]
    rw [restRate, restDir_eq_zero (inner_loopNormal_compressedProj hW hZ hR) h0 h1, smul_zero]
  have hI : ∫ r in (0 : ℝ)..t, leakRate W Z proj θ₀ s ε r = 0 := by
    simp only [leakRate, hL, smul_zero, intervalIntegral.integral_zero]
  have hI' : ∫ r in (0 : ℝ)..t, restRate (compressedProj W Z proj) θ₀ s ε r = 0 := by
    simp only [hr, intervalIntegral.integral_zero]
  rw [liftData, hI, sub_zero, advData, hI', add_zero, map_add, map_add, map_smul, map_smul,
    turningState, turningSide, turningNormal]
  abel

/-! ### A family of oblique methods in the subclass -/

/-- The oblique methods `Π_c(Y) a = P(Y) a - c ⟪Ñ(Y), a⟫ B̃(Y)`, with `P(Y)` the orthogonal
tangent projector, `Ñ(Y) = Φ [[0, -Ŷ₁₀], [0, Ŷ₀₀]]` and `B̃(Y) = Φ [[0, Ŷ₀₀], [0, Ŷ₁₀]]` for
`Ŷ = Φ* Y`. At the states `Ñ = N` and `B̃ = B`; for `c = 0` the method is the projected equation of
dynamical low-rank approximation along the states. -/
noncomputable def turningObliqueProj (W : Matrix m (κ ⊕ Fin 2) ℝ) (Z : Matrix n (κ ⊕ Fin 2) ℝ)
    (c : ℝ) (Y : Matrix m n ℝ) : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ where
  toFun X := tangentProjAt Y X -
    (c * ⟪blockEmbed W Z !![0, -(blockCompress W Z Y) 1 0; 0, (blockCompress W Z Y) 0 0], X⟫) •
      blockEmbed W Z !![0, (blockCompress W Z Y) 0 0; 0, (blockCompress W Z Y) 1 0]
  map_add' X X' := by
    simp only [map_add, inner_add_right, mul_add, add_smul]
    abel
  map_smul' a X := by
    simp only [map_smul, real_inner_smul_right, RingHom.id_apply]
    module

lemma blockCompress_turningState [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1)
    (hZ : Zᵀ * Z = 1) (θ : ℝ) : blockCompress W Z (turningState W Z θ) = involuteState θ := by
  obtain ⟨-, -, h21, -⟩ := frame_relations hW
  rw [turningState, map_add, blockCompress_blockEmbed hW hZ, frozenState, blockCompress_apply,
    ← Matrix.mul_assoc, h21, Matrix.zero_mul, Matrix.zero_mul, zero_add]

lemma turningObliqueProj_apply [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1)
    (c θ : ℝ) (X : Matrix m n ℝ) :
    turningObliqueProj W Z c (turningState W Z θ) X = tangentProjAt (turningState W Z θ) X -
      (c * ⟪turningNormal W Z θ, X⟫) • turningSide W Z θ := by
  have hY := blockCompress_turningState hW hZ θ
  have e1 : (!![0, -(blockCompress W Z (turningState W Z θ)) 1 0;
      0, (blockCompress W Z (turningState W Z θ)) 0 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      loopNormal θ := by
    rw [hY]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [involuteState, loopNormal]
  have e2 : (!![0, (blockCompress W Z (turningState W Z θ)) 0 0;
      0, (blockCompress W Z (turningState W Z θ)) 1 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      loopSide θ := by
    rw [hY]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [involuteState, loopSide]
  simp only [turningObliqueProj, LinearMap.coe_mk, AddHom.coe_mk]
  rw [e1, e2]
  rfl

/-- The orthogonal tangent projector annihilates the normal `N(θ)`. -/
lemma tangentProjAt_turningNormal [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1)
    (hZ : Zᵀ * Z = 1) (θ : ℝ) :
    tangentProjAt (turningState W Z θ) (turningNormal W Z θ) = 0 := by
  have hP := isOrthProj_tangentProjAt (turningState W Z θ)
  have hm : tangentProjAt (turningState W Z θ) (turningNormal W Z θ) ∈
      tangentSpaceAt (turningState W Z θ) := tangentProjAt_eq_self_iff.1 (hP.idem _)
  have h0 : ⟪tangentProjAt (turningState W Z θ) (turningNormal W Z θ),
      tangentProjAt (turningState W Z θ) (turningNormal W Z θ)⟫ = 0 := by
    rw [hP.symm, hP.idem]
    exact inner_turningNormal_of_mem hW hZ hm
  exact inner_self_eq_zero.1 h0

theorem turningObliqueProj_of_mem [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1)
    (hZ : Zᵀ * Z = 1) (c θ : ℝ) (X : Matrix m n ℝ)
    (hX : X ∈ tangentSpaceAt (turningState W Z θ)) :
    turningObliqueProj W Z c (turningState W Z θ) X = X := by
  rw [turningObliqueProj_apply hW hZ, tangentProjAt_eq_self_iff.2 hX,
    inner_turningNormal_of_mem hW hZ hX, mul_zero, zero_smul, sub_zero]

theorem turningObliqueProj_mem [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1)
    (c θ : ℝ) (X : Matrix m n ℝ) :
    turningObliqueProj W Z c (turningState W Z θ) X ∈ tangentSpaceAt (turningState W Z θ) := by
  rw [turningObliqueProj_apply hW hZ]
  exact Submodule.sub_mem _ (tangentProjAt_eq_self_iff.1 ((isOrthProj_tangentProjAt _).idem X))
    (Submodule.smul_mem _ _ (blockEmbed_mem_tangentSpaceAt hW hZ (inner_loopNormal_loopSide θ)))

/-- `Π_c(Y(θ)) N(θ) = -c B(θ)`: the methods lie in the subclass. -/
theorem turningObliqueProj_turningNormal [Fintype κ] [DecidableEq κ] (hW : Wᵀ * W = 1)
    (hZ : Zᵀ * Z = 1) (c θ : ℝ) :
    turningObliqueProj W Z c (turningState W Z θ) (turningNormal W Z θ) =
      (-c) • turningSide W Z θ := by
  rw [turningObliqueProj_apply hW hZ, tangentProjAt_turningNormal hW hZ,
    real_inner_self_eq_norm_sq, norm_turningNormal hW hZ, one_pow, mul_one, zero_sub, neg_smul]

theorem continuous_turningObliqueProj_turningNormal [Fintype κ] [DecidableEq κ]
    (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1) (c : ℝ) :
    Continuous fun θ => turningObliqueProj W Z c (turningState W Z θ) (turningNormal W Z θ) := by
  simp_rw [turningObliqueProj_turningNormal hW hZ]
  exact (continuous_const : Continuous fun _ : ℝ => -c).smul
    ((blockEmbed W Z).continuous.comp continuous_loopSide)

end Method

end LeanDLRA.ObliqueProjectorRankLowerBoundExample

namespace LeanDLRA.ObliqueProjectorRankLowerBound

open LeanDLRA.RankStatePriceExample LeanDLRA.ObliqueProjectorLowerBoundExample
  LeanDLRA.ObliqueProjectorRankLowerBoundExample

/-- Orthonormal frames `W = [W_f, W₂]` with `κ + 2` columns exist in `ℝ^p` when `κ + 2 ≤ p`. -/
theorem exists_frames {p κ : Type*} [Fintype p] [Fintype κ] [DecidableEq κ]
    (h : Fintype.card κ + 2 ≤ Fintype.card p) : ∃ W : Matrix p (κ ⊕ Fin 2) ℝ, Wᵀ * W = 1 := by
  obtain ⟨U, hU, -⟩ :=
    exists_orthonormal_capture_of_le_card (0 : Matrix p (Fin (Fintype.card κ + 2)) ℝ) h
  let e : κ ⊕ Fin 2 ≃ Fin (Fintype.card κ + 2) :=
    (Equiv.sumCongr (Fintype.equivFin κ) (Equiv.refl _)).trans finSumFinEquiv
  refine ⟨U.submatrix id e, ?_⟩
  rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hU,
    Matrix.submatrix_one_equiv]

/-- **Oblique tangent projectors of rank `r = κ + 1` on `m × n` matrices: error `2π k ε` at
normal component `ε`.** Let `W = [W_f, W₂]`, `Z = [Z_f, Z₂]` be orthonormal frames and
`Y(θ) = W_f Z_fᵀ + W₂ u(θ) e₁ᵀ Z₂ᵀ` the states of rank `κ + 1` whose frame turns at unit speed in
the plane of the dominant direction `W₂ e₁` and the neglected direction `W₂ e₂`. Let `Π(Y)` be
linear maps such that `Π(Y(θ))` is the identity on the tangent space at `Y(θ)`, maps into it, and
`θ ↦ Π(Y(θ)) N(θ)` is continuous, `N(θ) = W₂ u⊥(θ) e₂ᵀ Z₂ᵀ` the unit normal. For every `ε ≥ 0`
and `k : ℕ` there are a direction `s = ± 1`, a start angle `θ₀` and data `A` with velocity `A'`
such that `Y(θ₀ + s t)` solves `Ẏ = Π(Y) Ȧ`, the velocity that the method discards is a multiple
of the kernel direction `N - Π(Y) N` at every time, the error starts as
`A(0) - Y(0) = s ε N(θ₀)`, its component `⟪N, A - Y⟫` along `N` is `s ε` at all times, and the
error at parameter length `2π k` is at least `2π k ε`.

The conjunct on the discarded velocity pins the data: the error has velocity `a (N - Π(Y) N)`,
and its constant component along `N` forces `a = s ⟪B, A - Y⟫`, so the data are determined by
`θ₀` and `s` and cannot be chosen with an error that grows for reasons unrelated to `Π`. The
bound holds on these data for every `Π` with the three properties.

Here `ε` is the component of the error along `N`, not the best-approximation error. The last
conjunct gives a bound on that in a subclass: if `Π(Y(θ)) N(θ)` is a multiple of
`B(θ) = W₂ u(θ) e₂ᵀ Z₂ᵀ` for every `θ`, then `dist(A(t), M_{≤ κ + 1}) ≤ ε` for all `t`. -/
theorem exists_data_two_pi_mul_le_norm_sub_of_frames {m n κ : Type*} [Fintype m] [Fintype n]
    [Fintype κ] [DecidableEq κ] (W : Matrix m (κ ⊕ Fin 2) ℝ) (Z : Matrix n (κ ⊕ Fin 2) ℝ)
    (hW : Wᵀ * W = 1) (hZ : Zᵀ * Z = 1)
    (proj : Matrix m n ℝ → Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ)
    (hT : ∀ θ, ∀ X ∈ tangentSpaceAt (turningState W Z θ), proj (turningState W Z θ) X = X)
    (hR : ∀ θ X, proj (turningState W Z θ) X ∈ tangentSpaceAt (turningState W Z θ))
    (hC : Continuous fun θ => proj (turningState W Z θ) (turningNormal W Z θ)) {ε : ℝ}
    (hε : 0 ≤ ε) (k : ℕ) :
    ∃ (A A' Y : ℝ → Matrix m n ℝ) (θ₀ s : ℝ), (s = 1 ∨ s = -1) ∧
      (∀ t, Y t = turningState W Z (θ₀ + s * t)) ∧ (∀ t, (Y t).rank = Fintype.card κ + 1) ∧
      (∀ t, HasDerivAt A (A' t) t) ∧ (∀ t, HasDerivAt Y (proj (Y t) (A' t)) t) ∧
      (∀ t, ∃ a : ℝ, A' t - proj (Y t) (A' t) =
        a • (turningNormal W Z (θ₀ + s * t) - proj (Y t) (turningNormal W Z (θ₀ + s * t)))) ∧
      (∀ t, ⟪turningNormal W Z (θ₀ + s * t), A t - Y t⟫ = s * ε) ∧
      A 0 - Y 0 = (s * ε) • turningNormal W Z θ₀ ∧
      2 * π * k * ε ≤ ‖A (2 * π * k) - Y (2 * π * k)‖ ∧
      ((∀ θ, ∃ c : ℝ, proj (turningState W Z θ) (turningNormal W Z θ) =
          c • turningSide W Z θ) → ∀ t, distLR (Fintype.card κ + 1) (A t) ≤ ε) := by
  have hĈ := continuous_compressedProj_loopNormal hC
  obtain ⟨θ₀, s, hs, hgain⟩ := exists_start_gain_le hĈ k
  refine ⟨liftData W Z proj θ₀ s ε, liftDeriv W Z proj θ₀ s ε,
    fun t => turningState W Z (θ₀ + s * t), θ₀, s, hs, fun t => rfl,
    fun t => rank_turningState hW hZ _, fun t => hasDerivAt_liftData hC hs ε t, fun t => ?_,
    fun t => ⟨s * tanErr (compressedProj W Z proj) θ₀ s ε t, ?_⟩,
    fun t => inner_turningNormal_liftData_sub hW hZ hR hC θ₀ s ε t, ?_, ?_, fun hF t => ?_⟩
  · rw [proj_liftDeriv hW hZ hT hR]
    exact HasDerivAt.scomp t (hasDerivAt_turningState (θ₀ + s * t)) (hasDerivAt_affine θ₀ s t)
      (h := fun t => θ₀ + s * t)
  · change liftDeriv W Z proj θ₀ s ε t -
        proj (turningState W Z (θ₀ + s * t)) (liftDeriv W Z proj θ₀ s ε t) = _
    rw [proj_liftDeriv hW hZ hT hR, liftDeriv_eq, add_sub_cancel_left]
  · have h0 : advData (compressedProj W Z proj) θ₀ s ε 0 =
        involuteState θ₀ + (s * ε) • loopNormal θ₀ := by
      simp [advData, tanErr]
    simp only [liftData, h0, intervalIntegral.integral_same, sub_zero, mul_zero, add_zero,
      turningState, turningNormal, map_add, map_smul]
    abel
  · have h1 := mul_le_tanErr hĈ hε (by positivity) hgain
    have h2 := abs_tanErr_le_norm_liftData_sub hW hZ hR hC θ₀ s ε (2 * π * k)
    have h3 := le_abs_self (tanErr (compressedProj W Z proj) θ₀ s ε (2 * π * k))
    change 2 * π * k * ε ≤
      ‖liftData W Z proj θ₀ s ε (2 * π * k) - turningState W Z (θ₀ + s * (2 * π * k))‖
    linarith
  · rw [liftData_eq_of_forall_eq_smul hW hZ hR hF]
    refine (distLR_le_norm_sub (X := _ + (s * ε) • turningNormal W Z (θ₀ + s * t))
      (rank_turningState_add_smul_turningSide_le (W := W) (Z := Z) (θ₀ + s * t)
        (tanErr (compressedProj W Z proj) θ₀ s ε t))).trans_eq ?_
    rw [add_sub_cancel_left, norm_smul, norm_turningNormal hW hZ, mul_one, Real.norm_eq_abs,
      abs_mul]
    rcases hs with rfl | rfl <;> simp [abs_of_nonneg hε]

/-- Non-vacuity: `4 × 3` matrices of rank `2` (one frozen mode), frames from `exists_frames`, and
the oblique method `Π_{1/2}` (not the projected equation), which lies in the subclass. For
`ε = 1/10` and `k = 1` the state has rank `2` and solves the method's equation, the discarded
velocity is a multiple of `N - Π(Y) N`, the error starts as `ε N(θ₀)` up to sign and keeps the
component `s ε` along `N`, the data stay within `ε` of the matrices of rank at most `2`, and the
error at parameter length `2π` is at least `2π ε`. -/
example : ∃ (W : Matrix (Fin 4) (Fin 1 ⊕ Fin 2) ℝ) (Z : Matrix (Fin 3) (Fin 1 ⊕ Fin 2) ℝ)
    (A A' Y : ℝ → Matrix (Fin 4) (Fin 3) ℝ) (θ₀ s : ℝ), Wᵀ * W = 1 ∧ Zᵀ * Z = 1 ∧
    (s = 1 ∨ s = -1) ∧ (∀ t, Y t = turningState W Z (θ₀ + s * t)) ∧ (∀ t, (Y t).rank = 2) ∧
    (∀ t, HasDerivAt A (A' t) t) ∧
    (∀ t, HasDerivAt Y (turningObliqueProj W Z (1 / 2) (Y t) (A' t)) t) ∧
    (∀ t, ∃ a : ℝ, A' t - turningObliqueProj W Z (1 / 2) (Y t) (A' t) =
      a • (turningNormal W Z (θ₀ + s * t) -
        turningObliqueProj W Z (1 / 2) (Y t) (turningNormal W Z (θ₀ + s * t)))) ∧
    (∀ t, ⟪turningNormal W Z (θ₀ + s * t), A t - Y t⟫ = s * (1 / 10)) ∧
    A 0 - Y 0 = (s * (1 / 10)) • turningNormal W Z θ₀ ∧
    (∀ t, distLR 2 (A t) ≤ 1 / 10) ∧ 2 * π * (1 / 10) ≤ ‖A (2 * π) - Y (2 * π)‖ := by
  obtain ⟨W, hW⟩ := exists_frames (p := Fin 4) (κ := Fin 1) (by simp)
  obtain ⟨Z, hZ⟩ := exists_frames (p := Fin 3) (κ := Fin 1) (by simp)
  obtain ⟨A, A', Y, θ₀, s, hs, hY, hr, hA, hYd, hP, hN, h0, h, hd⟩ :=
    exists_data_two_pi_mul_le_norm_sub_of_frames W Z hW hZ (turningObliqueProj W Z (1 / 2))
      (turningObliqueProj_of_mem hW hZ (1 / 2)) (turningObliqueProj_mem hW hZ (1 / 2))
      (continuous_turningObliqueProj_turningNormal hW hZ (1 / 2)) (ε := 1 / 10) (by norm_num) 1
  have hd' := hd fun θ => ⟨-(1 / 2), turningObliqueProj_turningNormal hW hZ (1 / 2) θ⟩
  refine ⟨W, Z, A, A', Y, θ₀, s, hW, hZ, hs, hY, fun t => by simpa using hr t, hA, hYd, hP, hN,
    h0,
    fun t => by simpa using hd' t, by simpa using h⟩

end LeanDLRA.ObliqueProjectorRankLowerBound
