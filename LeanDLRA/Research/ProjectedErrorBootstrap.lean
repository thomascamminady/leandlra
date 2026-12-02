import LeanDLRA.Research.TurningFrameConstantRank
import LeanDLRA.Research.RankStatePrice
import LeanDLRA.Matrix.LowRankDistance

/-!
# The projected equation on `2 × 2` data near rank one: error of order `κ (1 + Λ)` on short data

For a rank-one state `Y` and a `2 × 2` matrix `A`, write `A` in the frame of `Y = s u vᵀ`:
`A = x u vᵀ + β u v⊥ᵀ + γ u⊥ vᵀ + d u⊥ v⊥ᵀ`. Then `A - P(Y) A = d u⊥ v⊥ᵀ` and
`x d - β γ = det A`, so the normal part of the data along the state is

  `|d| = |det A + β γ| / |x|`,   `|β γ| ≤ ‖A - Y‖² / 2`,   `x² ≥ ‖A‖² - ‖A - Y‖²`.

`norm_sub_tangentProjAt_sq_mul_le` states this without a frame:

  `‖A - P(Y) A‖² (‖A‖² - ‖A - Y‖²) ≤ (|det A| + ‖A - Y‖² / 2)²`.

The normal part along the state is therefore at most a multiple of `|det A|` plus a multiple of
the squared error; it is not bounded by the distance of `A` to the matrices of rank one alone.

`norm_sub_le_of_isDLRASolution_of_abs_det_le` inserts this bound into the error bound of
`LeanDLRA/Research/TurningFrameConstantRank.lean` (error at most the normal part plus the
integral of frame speed times normal part) and closes the resulting quadratic inequality: let
the data `A` on `[0, T]` have speed at most `μ`, `|det A| ≤ κ` and `‖A‖ ≥ 3/4`, and let `Y`
be a solution of rank one of the projected equation `Ẏ = P(Y) Ȧ` with `Y(0) = A(0)`. If
`27 κ (1 + 2 μ T)² ≤ 2`, then

  `‖A(t) - Y(t)‖ ≤ 2 κ (1 + 2 μ t)`   on `[0, T]`.

Here `μ T` bounds the length `Λ` of the data and `κ` bounds `σ₁ σ₂`, so the statement is an
error bound `C ε (1 + Λ)` for data of length `Λ ≤ c ε^{-1/2}`. Existence of the solution `Y` is a
hypothesis. The restriction on the length comes from the quadratic term, and the proof does not
extend beyond it.

The data of `LeanDLRA/Research/RankOneStateMatrix.lean` (two polygonal data with the same state
for a method with the antipodal hypothesis, ends at distance at least
`√2 min (2 η √J) (1/4 - 2 η)`) have `|det| ≤ 6.2 η` and `‖·‖ ≥ 3/4` at every point of the first
`n` rounds; `norm_sub_le_of_abs_det_le_of_length` restates the bound in these terms: error at most
`12.4 η (1 + 2 Λ)` while `167.4 η (1 + 2 Λ)² ≤ 2`. The two statements are not combined into one
theorem here: the first speaks about nodes of polygons, the second about a solution of the
projected equation along a parametrized curve.

## Main results

* `ProjectedErrorBootstrap.norm_sub_tangentProjAt_sq_mul_le`: the normal part along a rank-one
  state in terms of the determinant and the error.
* `ProjectedErrorBootstrap.specNorm_pinv_mul_norm_le`: `‖Y⁺‖₂ ‖Y‖ ≤ 1` at rank one.
* `ProjectedErrorBootstrap.norm_sub_le_of_isDLRASolution_of_abs_det_le`: the error bound.
-/

open Set MeasureTheory Real
open scoped Matrix LeanDLRA.Frobenius

namespace LeanDLRA.ProjectedErrorBootstrap

open LeanDLRA.Curvature

/-- In coordinates: from `x d - β γ = κ`, `x² + β² + γ² + d² = a` and `β² + γ² + d² ≤ e`
follows `d² (a - e) ≤ (|κ| + e / 2)²`. -/
private lemma sq_mul_le_of_det {x β γ d κ a e : ℝ} (hdet : x * d - β * γ = κ)
    (ha : x ^ 2 + β ^ 2 + γ ^ 2 + d ^ 2 = a) (he : β ^ 2 + γ ^ 2 + d ^ 2 ≤ e) :
    d ^ 2 * (a - e) ≤ (|κ| + e / 2) ^ 2 := by
  have h1 : d ^ 2 * (a - e) ≤ d ^ 2 * x ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg d)
  have h3 : |β * γ| ≤ e / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (β + γ), sq_nonneg (β - γ), sq_nonneg d]
  have h2 : |x * d| ≤ |κ| + e / 2 := by
    have hxd : x * d = κ + β * γ := by linarith
    rw [hxd]
    exact (abs_add_le _ _).trans (by linarith)
  have h4 : (x * d) ^ 2 ≤ (|κ| + e / 2) ^ 2 := by
    rw [← sq_abs (x * d)]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  calc d ^ 2 * (a - e) ≤ d ^ 2 * x ^ 2 := h1
    _ = (x * d) ^ 2 := by ring
    _ ≤ (|κ| + e / 2) ^ 2 := h4

/-- The inequality of `norm_sub_tangentProjAt_sq_mul_le` for the entries: `u`, `v` unit vectors,
`s` the singular value of the state, `a` the entries of the data. -/
private lemma frame_sq_mul_le {u₀ u₁ v₀ v₁ s a₀₀ a₀₁ a₁₀ a₁₁ : ℝ} (hu : u₀ ^ 2 + u₁ ^ 2 = 1)
    (hv : v₀ ^ 2 + v₁ ^ 2 = 1) :
    (-u₁ * (-a₀₀ * v₁ + a₀₁ * v₀) + u₀ * (-a₁₀ * v₁ + a₁₁ * v₀)) ^ 2 *
        ((a₀₀ ^ 2 + a₀₁ ^ 2 + (a₁₀ ^ 2 + a₁₁ ^ 2)) -
          ((a₀₀ - u₀ * s * v₀) ^ 2 + (a₀₁ - u₀ * s * v₁) ^ 2 +
            ((a₁₀ - u₁ * s * v₀) ^ 2 + (a₁₁ - u₁ * s * v₁) ^ 2))) ≤
      (|a₀₀ * a₁₁ - a₀₁ * a₁₀| +
        ((a₀₀ - u₀ * s * v₀) ^ 2 + (a₀₁ - u₀ * s * v₁) ^ 2 +
          ((a₁₀ - u₁ * s * v₀) ^ 2 + (a₁₁ - u₁ * s * v₁) ^ 2)) / 2) ^ 2 := by
  refine sq_mul_le_of_det (x := u₀ * (a₀₀ * v₀ + a₀₁ * v₁) + u₁ * (a₁₀ * v₀ + a₁₁ * v₁))
    (β := u₀ * (-a₀₀ * v₁ + a₀₁ * v₀) + u₁ * (-a₁₀ * v₁ + a₁₁ * v₀))
    (γ := -u₁ * (a₀₀ * v₀ + a₀₁ * v₁) + u₀ * (a₁₀ * v₀ + a₁₁ * v₁)) ?_ ?_ ?_
  · linear_combination (a₀₀ * a₁₁ - a₀₁ * a₁₀) * (v₀ ^ 2 + v₁ ^ 2) * hu +
      (a₀₀ * a₁₁ - a₀₁ * a₁₀) * hv
  · linear_combination (a₀₀ ^ 2 + a₀₁ ^ 2 + (a₁₀ ^ 2 + a₁₁ ^ 2)) * (v₀ ^ 2 + v₁ ^ 2) * hu +
      (a₀₀ ^ 2 + a₀₁ ^ 2 + (a₁₀ ^ 2 + a₁₁ ^ 2)) * hv
  · have hE : (a₀₀ - u₀ * s * v₀) ^ 2 + (a₀₁ - u₀ * s * v₁) ^ 2 +
        ((a₁₀ - u₁ * s * v₀) ^ 2 + (a₁₁ - u₁ * s * v₁) ^ 2) =
        (u₀ * (a₀₀ * v₀ + a₀₁ * v₁) + u₁ * (a₁₀ * v₀ + a₁₁ * v₁) - s) ^ 2 +
          (u₀ * (-a₀₀ * v₁ + a₀₁ * v₀) + u₁ * (-a₁₀ * v₁ + a₁₁ * v₀)) ^ 2 +
          (-u₁ * (a₀₀ * v₀ + a₀₁ * v₁) + u₀ * (a₁₀ * v₀ + a₁₁ * v₁)) ^ 2 +
          (-u₁ * (-a₀₀ * v₁ + a₀₁ * v₀) + u₀ * (-a₁₀ * v₁ + a₁₁ * v₀)) ^ 2 := by
      linear_combination
        (s ^ 2 - (a₀₀ ^ 2 + a₀₁ ^ 2 + (a₁₀ ^ 2 + a₁₁ ^ 2))) * (v₀ ^ 2 + v₁ ^ 2) * hu +
        (s ^ 2 - (a₀₀ ^ 2 + a₀₁ ^ 2 + (a₁₀ ^ 2 + a₁₁ ^ 2))) * hv
    rw [hE]
    nlinarith [sq_nonneg (u₀ * (a₀₀ * v₀ + a₀₁ * v₁) + u₁ * (a₁₀ * v₀ + a₁₁ * v₁) - s)]

/-- The first column of a `2 × 1` matrix with orthonormal columns is a unit vector. -/
private lemma sq_add_sq_of_orthonormal {U : Matrix (Fin 2) (Fin 1) ℝ} (hU : Uᵀ * U = 1) :
    U 0 0 ^ 2 + U 1 0 ^ 2 = 1 := by
  have h := congrFun (congrFun hU 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq]
    at h
  rw [← h]
  ring

/-- The complement of the projector onto a unit vector of the plane, in entries. -/
private lemma one_sub_mul_transpose {U : Matrix (Fin 2) (Fin 1) ℝ}
    (hu : U 0 0 ^ 2 + U 1 0 ^ 2 = 1) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) - U * Uᵀ =
      !![U 1 0 * U 1 0, -(U 0 0 * U 1 0); -(U 0 0 * U 1 0), U 0 0 * U 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · linear_combination -hu
  · ring
  · linear_combination -hu

/-- **The normal part of `2 × 2` data along a rank-one state.** For `Y` of rank one and every
`A`,

  `‖A - P(Y) A‖² (‖A‖² - ‖A - Y‖²) ≤ (|det A| + ‖A - Y‖² / 2)²`.

In the frame of `Y` the normal part is the entry `d` of `A` with `x d - β γ = det A`; the
product `β γ` of the off-diagonal entries is at most half the squared error. -/
theorem norm_sub_tangentProjAt_sq_mul_le {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.rank = 1)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A - tangentProjAt Y A‖ ^ 2 * (‖A‖ ^ 2 - ‖A - Y‖ ^ 2) ≤
      (|A.det| + ‖A - Y‖ ^ 2 / 2) ^ 2 := by
  obtain ⟨U, S, V, hU, hV, hS, rfl⟩ := (SVD.rank_eq_iff_exists_factor Y).1 hY
  have hu := sq_add_sq_of_orthonormal hU
  have hv := sq_add_sq_of_orthonormal hV
  obtain ⟨hPu, hQ⟩ := TurningFrameFactored.rangeProj_mul_mul_transpose hU hV hS
  have hN : A - tangentProjAt (U * S * Vᵀ) A = (1 - U * Uᵀ) * A * (1 - V * Vᵀ) := by
    rw [tangentProjAt_apply, hPu, hQ]
    noncomm_ring
  have h1 : ‖A - tangentProjAt (U * S * Vᵀ) A‖ ^ 2 =
      (-U 1 0 * (-A 0 0 * V 1 0 + A 0 1 * V 0 0) +
        U 0 0 * (-A 1 0 * V 1 0 + A 1 1 * V 0 0)) ^ 2 := by
    rw [hN, one_sub_mul_transpose hu, one_sub_mul_transpose hv, frob_sq]
    simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
    linear_combination
      ((-U 1 0 * (-A 0 0 * V 1 0 + A 0 1 * V 0 0) +
        U 0 0 * (-A 1 0 * V 1 0 + A 1 1 * V 0 0)) ^ 2 * (V 0 0 ^ 2 + V 1 0 ^ 2)) * hu +
      ((-U 1 0 * (-A 0 0 * V 1 0 + A 0 1 * V 0 0) +
        U 0 0 * (-A 1 0 * V 1 0 + A 1 1 * V 0 0)) ^ 2) * hv
  have h2 : ‖A‖ ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 + (A 1 0 ^ 2 + A 1 1 ^ 2) := by
    rw [frob_sq]
    simp only [Fin.sum_univ_two]
  have h3 : ‖A - U * S * Vᵀ‖ ^ 2 =
      (A 0 0 - U 0 0 * S 0 0 * V 0 0) ^ 2 + (A 0 1 - U 0 0 * S 0 0 * V 1 0) ^ 2 +
        ((A 1 0 - U 1 0 * S 0 0 * V 0 0) ^ 2 + (A 1 1 - U 1 0 * S 0 0 * V 1 0) ^ 2) := by
    rw [frob_sq]
    simp [Fin.sum_univ_two, Matrix.mul_apply]
  rw [h1, h2, h3, Matrix.det_fin_two]
  exact frame_sq_mul_le hu hv

/-- At rank one, `‖Y⁺‖₂ ‖Y‖ ≤ 1` (spectral norm of the Moore–Penrose inverse, Frobenius norm of
`Y`). -/
theorem specNorm_pinv_mul_norm_le {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.rank = 1) :
    specNorm Y.pinv * ‖Y‖ ≤ 1 := by
  obtain ⟨U, S, V, hU, hV, hS, rfl⟩ := (SVD.rank_eq_iff_exists_factor Y).1 hY
  have hs : S 0 0 ≠ 0 := by
    have h := hS.ne_zero
    rwa [Matrix.det_unique, Fin.default_eq_zero] at h
  have hinv : S⁻¹ = (S 0 0)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    simp [Matrix.mul_apply, hs]
  have hn1 : ‖S‖ ^ 2 = S 0 0 ^ 2 := by
    rw [frob_sq]
    simp
  have hn2 : ‖S⁻¹‖ ^ 2 = ((S 0 0)⁻¹) ^ 2 := by
    rw [hinv, frob_sq]
    simp
  have hprod : (‖S⁻¹‖ * ‖S‖) ^ 2 = 1 ^ 2 := by
    rw [mul_pow, hn1, hn2, ← mul_pow, inv_mul_cancel₀ hs]
  have hone : ‖S⁻¹‖ * ‖S‖ = 1 :=
    (pow_left_inj₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one two_ne_zero).1 hprod
  rw [Matrix.pinv_mul_mul_transpose hU hV hS, norm_mul_mul_transpose_of_orthonormal hU hV]
  calc specNorm (V * S⁻¹ * Uᵀ) * ‖S‖ ≤ ‖V * S⁻¹ * Uᵀ‖ * ‖S‖ :=
        mul_le_mul_of_nonneg_right (specNorm_le_frob _) (norm_nonneg _)
    _ = 1 := by rw [norm_mul_mul_transpose_of_orthonormal hV hU, hone]

/-- The step of the argument: an error bound `B ≤ 1/4` on `[0, t]` gives the bound
`(3/2 κ + 3/4 B²) (1 + 2 μ t)` at `t`. -/
private lemma norm_sub_le_step {A A' Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {κ μ T t B : ℝ}
    (hμ0 : 0 ≤ μ) (hκ : 0 ≤ κ) (hA : ODESolution (fun t _ => A' t) A 0 T)
    (hY : IsDLRASolution 1 (fun t _ => A' t) Y 0 T)
    (h0 : tangentProjAt (Y 0) (A 0 - Y 0) = 0)
    (hμ : ∀ t ∈ Ico 0 T, ‖A' t‖ ≤ μ) (hdet : ∀ t ∈ Icc 0 T, |(A t).det| ≤ κ)
    (hnorm : ∀ t ∈ Icc 0 T, 3 / 4 ≤ ‖A t‖) (ht : t ∈ Icc 0 T) (hB0 : 0 ≤ B) (hB : B ≤ 1 / 4)
    (hE : ∀ s ∈ Icc 0 t, ‖A s - Y s‖ ≤ B) :
    ‖A t - Y t‖ ≤ (3 / 2 * κ + 3 / 4 * B ^ 2) * (1 + 2 * μ * t) := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hA' : ODESolution (fun t _ => A' t) A 0 t :=
    ⟨hA.cont.mono hsub, fun s hs => hA.deriv s ⟨hs.1, hs.2.trans_le ht.2⟩⟩
  have hY' : IsDLRASolution 1 (fun t _ => A' t) Y 0 t :=
    ⟨⟨hY.1.cont.mono hsub, fun s hs => hY.1.deriv s ⟨hs.1, hs.2.trans_le ht.2⟩⟩,
      fun s hs => hY.2 s (hsub hs)⟩
  -- the normal part along the state
  have hδ : ∀ s ∈ Icc 0 t,
      ‖A s - tangentProjAt (Y s) (A s)‖ ≤ 3 / 2 * κ + 3 / 4 * B ^ 2 := by
    intro s hs
    have h := norm_sub_tangentProjAt_sq_mul_le (hY.2 s (hsub hs)) (A s)
    have hE' := hE s hs
    have hn := hnorm s (hsub hs)
    have hd := hdet s (hsub hs)
    have hE0 := norm_nonneg (A s - Y s)
    have hEsq : ‖A s - Y s‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hE0 hE' 2
    have hBsq : B ^ 2 ≤ 1 / 16 := by nlinarith
    have hAsq : 9 / 16 ≤ ‖A s‖ ^ 2 := by nlinarith
    have hd0 := abs_nonneg (A s).det
    have hc0 : 0 ≤ κ + B ^ 2 / 2 := by positivity
    have h5 : ‖A s - tangentProjAt (Y s) (A s)‖ ^ 2 * (1 / 2) ≤ (κ + B ^ 2 / 2) ^ 2 := by
      have h6 : ‖A s - tangentProjAt (Y s) (A s)‖ ^ 2 * (1 / 2) ≤
          ‖A s - tangentProjAt (Y s) (A s)‖ ^ 2 * (‖A s‖ ^ 2 - ‖A s - Y s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have h7 : (|(A s).det| + ‖A s - Y s‖ ^ 2 / 2) ^ 2 ≤ (κ + B ^ 2 / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
    by_contra hcon
    push Not at hcon
    have h8 : (3 / 2 * κ + 3 / 4 * B ^ 2) ^ 2 < ‖A s - tangentProjAt (Y s) (A s)‖ ^ 2 :=
      pow_lt_pow_left₀ hcon (by positivity) two_ne_zero
    nlinarith [sq_nonneg (κ + B ^ 2 / 2)]
  -- the frame speed
  have hω : ∀ s ∈ Ico 0 t,
      specNorm (Y s).pinv * ‖tangentProjAt (Y s) (A' s)‖ ≤ 2 * μ := by
    intro s hs
    have hs' : s ∈ Icc 0 t := ⟨hs.1, hs.2.le⟩
    have h1 := specNorm_pinv_mul_norm_le (hY.2 s (hsub hs'))
    have hYn : 1 / 2 ≤ ‖Y s‖ := by
      have h2 := norm_sub_norm_le (A s) (A s - Y s)
      rw [sub_sub_cancel] at h2
      linarith [hE s hs', hnorm s (hsub hs')]
    have hp0 := specNorm_nonneg (Y s).pinv
    have hp : specNorm (Y s).pinv ≤ 2 := by nlinarith
    have hT := ((isOrthProj_tangentProjAt (Y s)).norm_le (A' s)).trans
      (hμ s ⟨hs.1, hs.2.trans_le ht.2⟩)
    exact mul_le_mul hp hT (norm_nonneg _) (by norm_num)
  have h := TurningFrameConstantRank.norm_sub_le_of_isDLRASolution_of_specNorm_pinv
    (ω := fun _ => 2 * μ) (g := fun _ => 2 * μ * (3 / 2 * κ + 3 / 4 * B ^ 2)) (L := 0)
    ht.1 le_rfl (fun t x y => by simp) hY' hA' hω continuous_const
    (fun s hs => by
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left (hδ s ⟨hs.1, hs.2.le⟩) (by positivity))
    (fun s _ => by positivity)
  rw [h0, norm_zero, mul_zero, zero_add] at h
  simp only [zero_mul, Real.exp_zero, one_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at h
  have h9 := hδ t ⟨ht.1, le_rfl⟩
  calc ‖A t - Y t‖ ≤ ‖A t - tangentProjAt (Y t) (A t)‖ +
        t * (2 * μ * (3 / 2 * κ + 3 / 4 * B ^ 2)) := h
    _ ≤ (3 / 2 * κ + 3 / 4 * B ^ 2) + t * (2 * μ * (3 / 2 * κ + 3 / 4 * B ^ 2)) := by linarith
    _ = (3 / 2 * κ + 3 / 4 * B ^ 2) * (1 + 2 * μ * t) := by ring

/-- **The projected equation on `2 × 2` data of small determinant and bounded length.** Let
`A` solve `Ȧ = A'(t)` on `[0, T]` with `‖A'‖ ≤ μ`, `|det A| ≤ κ` and `‖A‖ ≥ 3/4`, and let `Y`
be a solution of rank one of the projected equation `Ẏ = P(Y) A'(t)` whose initial error
`A(0) - Y(0)` is normal to the tangent space at `Y(0)` and of norm at most `2 κ` (for instance
`Y(0) = A(0)`). If `27 κ (1 + 2 μ T)² ≤ 2`, then for all `t ∈ [0, T]`

  `‖A(t) - Y(t)‖ ≤ 2 κ (1 + 2 μ t)`.

The normal part of the data along the state is at most `3/2 |det A| + 3/4 ‖A - Y‖²`
(`norm_sub_tangentProjAt_sq_mul_le`), the frame speed is at most `2 μ`, and the quadratic term
is absorbed as long as `27 κ (1 + 2 μ T)² ≤ 2`: the error cannot reach `3 κ (1 + 2 μ T)` at a
first time. Existence of `Y` is a hypothesis. -/
theorem norm_sub_le_of_isDLRASolution_of_abs_det_le {A A' Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {κ μ T : ℝ} (hκ : 0 < κ) (hμ0 : 0 ≤ μ) (hA : ODESolution (fun t _ => A' t) A 0 T)
    (hY : IsDLRASolution 1 (fun t _ => A' t) Y 0 T)
    (h0 : tangentProjAt (Y 0) (A 0 - Y 0) = 0) (h0' : ‖A 0 - Y 0‖ ≤ 2 * κ)
    (hμ : ∀ t ∈ Ico 0 T, ‖A' t‖ ≤ μ) (hdet : ∀ t ∈ Icc 0 T, |(A t).det| ≤ κ)
    (hnorm : ∀ t ∈ Icc 0 T, 3 / 4 ≤ ‖A t‖) (hsmall : 27 * κ * (1 + 2 * μ * T) ^ 2 ≤ 2) :
    ∀ t ∈ Icc 0 T, ‖A t - Y t‖ ≤ 2 * κ * (1 + 2 * μ * t) := by
  intro t₀ ht₀
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hq : 1 ≤ 1 + 2 * μ * T := by nlinarith [mul_nonneg hμ0 hT]
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 3 * κ * (1 + 2 * μ * T) := ⟨_, rfl⟩
  have hB0 : 0 < B := by
    rw [hBdef]
    exact mul_pos (mul_pos three_pos hκ) (by linarith)
  have hκ27 : 27 * κ ≤ 2 := by nlinarith
  have h27 : κ * (1 + 2 * μ * T) ^ 2 ≤ 2 / 27 := by linarith
  have hBsq : 3 / 4 * B ^ 2 ≤ κ / 2 := by
    calc 3 / 4 * B ^ 2 = 27 / 4 * κ * (κ * (1 + 2 * μ * T) ^ 2) := by rw [hBdef]; ring
      _ ≤ 27 / 4 * κ * (2 / 27) := mul_le_mul_of_nonneg_left h27 (by positivity)
      _ = κ / 2 := by ring
  have hB4 : B ≤ 1 / 4 := by
    by_contra hcon
    push Not at hcon
    have h1 : (1 / 4 : ℝ) ^ 2 < B ^ 2 := pow_lt_pow_left₀ hcon (by norm_num) two_ne_zero
    linarith
  have hEc : ContinuousOn (fun t => ‖A t - Y t‖) (Icc 0 T) := (hA.cont.sub hY.1.cont).norm
  have hstep : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, ‖A s - Y s‖ ≤ B) →
      ‖A t - Y t‖ ≤ 2 * κ * (1 + 2 * μ * t) := by
    intro t ht hE
    have h := norm_sub_le_step hμ0 hκ.le hA hY h0 hμ hdet hnorm ht hB0.le hB4 hE
    have h1 : 0 ≤ 1 + 2 * μ * t := by nlinarith [mul_nonneg hμ0 ht.1]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) h1)
  have hlt : ∀ t ∈ Icc 0 T, ‖A t - Y t‖ < B := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t', ht', hBt'⟩ := hcon
    have hSc : IsCompact (Icc 0 T ∩ (fun t => ‖A t - Y t‖) ⁻¹' Ici B) :=
      isCompact_Icc.of_isClosed_subset
        (hEc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨t₁, ht₁, hmin⟩ := hSc.exists_isLeast ⟨t', ht', hBt'⟩
    have hBt₁ : B ≤ ‖A t₁ - Y t₁‖ := ht₁.2
    have hbefore : ∀ s ∈ Icc 0 T, s < t₁ → ‖A s - Y s‖ < B := by
      intro s hs hst
      by_contra hc
      push Not at hc
      exact absurd (hmin ⟨hs, hc⟩) (not_le.2 hst)
    have hat : ‖A t₁ - Y t₁‖ ≤ B := by
      by_contra hc
      push Not at hc
      have hE0 : ‖A 0 - Y 0‖ ≤ B := by
        rw [hBdef]
        nlinarith
      have hivt := intermediate_value_Icc ht₁.1.1
        (hEc.mono (Icc_subset_Icc_right ht₁.1.2))
      obtain ⟨c, hc1, hc2⟩ := hivt ⟨hE0, hc.le⟩
      have hcT : c ∈ Icc 0 T := ⟨hc1.1, hc1.2.trans ht₁.1.2⟩
      have hct : t₁ ≤ c := hmin ⟨hcT, (le_of_eq hc2.symm : B ≤ ‖A c - Y c‖)⟩
      have hceq : c = t₁ := le_antisymm hc1.2 hct
      rw [hceq] at hc2
      exact absurd hc2 (ne_of_gt hc)
    have hE : ∀ s ∈ Icc 0 t₁, ‖A s - Y s‖ ≤ B := by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt' | heq
      · exact (hbefore s ⟨hs.1, hs.2.trans ht₁.1.2⟩ hlt').le
      · rw [heq]
        exact hat
    have h1 := hstep t₁ ht₁.1 hE
    have h2 : 2 * κ * (1 + 2 * μ * t₁) ≤ 2 * κ * (1 + 2 * μ * T) :=
      mul_le_mul_of_nonneg_left (by nlinarith [ht₁.1.2]) (by positivity)
    have h3 : 2 * κ * (1 + 2 * μ * T) < B := by
      rw [hBdef]
      nlinarith
    linarith
  exact hstep t₀ ht₀ fun s hs => (hlt s ⟨hs.1, hs.2.trans ht₀.2⟩).le

/-- The bound in the terms of `LeanDLRA/Research/RankOneStateMatrix.lean`: data with
`|det| ≤ 6.2 η`, Frobenius norm at least `3/4` and length at most `Λ` (speed `μ` on `[0, T]`,
`μ T ≤ Λ`). While `167.4 η (1 + 2 Λ)² ≤ 2`, a solution of rank one of the projected equation
that starts at the data has error at most `12.4 η (1 + 2 Λ)`. -/
theorem norm_sub_le_of_abs_det_le_of_length {A A' Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {η μ T Λ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ) (hΛ : μ * T ≤ Λ)
    (hA : ODESolution (fun t _ => A' t) A 0 T)
    (hY : IsDLRASolution 1 (fun t _ => A' t) Y 0 T) (h0 : Y 0 = A 0)
    (hμ : ∀ t ∈ Ico 0 T, ‖A' t‖ ≤ μ) (hdet : ∀ t ∈ Icc 0 T, |(A t).det| ≤ 62 / 10 * η)
    (hnorm : ∀ t ∈ Icc 0 T, 3 / 4 ≤ ‖A t‖)
    (hsmall : 1674 / 10 * η * (1 + 2 * Λ) ^ 2 ≤ 2) :
    ∀ t ∈ Icc 0 T, ‖A t - Y t‖ ≤ 124 / 10 * η * (1 + 2 * Λ) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hμT : 0 ≤ μ * T := mul_nonneg hμ0 hT
  have hκ : (0 : ℝ) < 62 / 10 * η := by positivity
  have hs : 27 * (62 / 10 * η) * (1 + 2 * μ * T) ^ 2 ≤ 2 := by
    have h1 : (1 + 2 * μ * T) ^ 2 ≤ (1 + 2 * Λ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1674 / 10 * η by positivity)
    linarith
  have h := norm_sub_le_of_isDLRASolution_of_abs_det_le hκ hμ0 hA hY
    (by rw [h0, sub_self, map_zero]) (by rw [h0, sub_self, norm_zero]; positivity) hμ hdet
    hnorm hs t ht
  have h3 : μ * t ≤ Λ := (mul_le_mul_of_nonneg_left ht.2 hμ0).trans hΛ
  have h4 : 2 * (62 / 10 * η) * (1 + 2 * μ * t) ≤ 124 / 10 * η * (1 + 2 * Λ) := by
    nlinarith
  exact h.trans h4

end LeanDLRA.ProjectedErrorBootstrap

/-! ### Instances -/

namespace LeanDLRA.ProjectedErrorBootstrapExample

open LeanDLRA.Curvature LeanDLRA.ProjectedErrorBootstrap LeanDLRA.RankStatePriceExample
  LeanDLRA.ObliqueProjectorLowerBoundExample LeanDLRA.TurningFrameUpperBoundExample

/-- The quadratic term of `norm_sub_tangentProjAt_sq_mul_le` is needed: the data
`A = (1, t)ᵀ (1, t)` have rank at most one (`det A = 0`), and their normal part along the state
`Y = e₁ e₁ᵀ` is `t²`, while `‖A - Y‖² = 2 t² + t⁴`. -/
example (t : ℝ) : (!![1, t; t, t ^ 2] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 ∧
    ‖(!![1, t; t, t ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) -
      tangentProjAt (involuteState 0) !![1, t; t, t ^ 2]‖ = t ^ 2 ∧
    ‖(!![1, t; t, t ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) - involuteState 0‖ ^ 2 =
      2 * t ^ 2 + t ^ 4 := by
  refine ⟨by rw [Matrix.det_fin_two_of]; ring, ?_, ?_⟩
  · have e : (!![1, t; t, t ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) -
        tangentProjAt (involuteState 0) !![1, t; t, t ^ 2] = !![0, 0; 0, t ^ 2] := by
      rw [tangentProjAt_involuteState, sub_involuteProj, inner_loopNormal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [loopNormal]
    have h : ‖(!![0, 0; 0, t ^ 2] : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = (t ^ 2) ^ 2 := by
      rw [frob_sq]
      simp [Fin.sum_univ_two]
    rw [e]
    exact (pow_left_inj₀ (norm_nonneg _) (sq_nonneg t) two_ne_zero).1 h
  · rw [frob_sq]
    simp [Fin.sum_univ_two, involuteState]
    ring

/-- Non-vacuity of `norm_sub_le_of_isDLRASolution_of_abs_det_le` on the involute family with
`ε = κ = 1/1000`, `μ = 2`, `T = 1`: the determinant of the data is `ε`, their norm is at least
`1`, their speed at most `2`, the initial error is normal and equal to `ε`. The bound reads
`ε (2 + 8 t)`; the exact error is `ε √(1 + t²)`. -/
example : ∀ t ∈ Icc (0 : ℝ) 1,
    ‖involuteData (1 / 1000) t - involuteState t‖ ≤ 2 * (1 / 1000) * (1 + 2 * 2 * t) := by
  have hdet : ∀ t : ℝ, (involuteData (1 / 1000) t).det = 1 / 1000 := fun t => by
    rw [involuteData, Matrix.det_fin_two_of]
    linear_combination (1 / 1000 : ℝ) * Real.cos_sq_add_sin_sq t
  refine norm_sub_le_of_isDLRASolution_of_abs_det_le (A' := involuteDeriv (1 / 1000))
    (by norm_num) (by norm_num) (odeSolution_involuteData _ 1) (isDLRASolution_involuteState _ 1)
    (by rw [tangentProjAt_involuteState]; exact involuteProj_zero_sub _)
    (by rw [norm_involuteData_sub (by norm_num)]; norm_num) (fun t ht => ?_)
    (fun t _ => by rw [hdet, abs_of_pos (by norm_num)]) (fun t _ => ?_) (by norm_num)
  · have h : ‖involuteDeriv (1 / 1000) t‖ ^ 2 = 1 + (1 / 1000) ^ 2 * t ^ 2 := by
      rw [frob_sq]
      simp [Fin.sum_univ_two, involuteDeriv]
      nlinarith [Real.cos_sq_add_sin_sq t]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    nlinarith [norm_nonneg (involuteDeriv (1 / 1000) t)]
  · have h : ‖involuteData (1 / 1000) t‖ ^ 2 = 1 + (1 / 1000) ^ 2 * (t ^ 2 + 1) := by
      rw [frob_sq]
      simp [Fin.sum_univ_two, involuteData]
      nlinarith [Real.cos_sq_add_sin_sq t]
    nlinarith [norm_nonneg (involuteData (1 / 1000) t), sq_nonneg t]

/-- Non-vacuity of `norm_sub_le_of_abs_det_le_of_length` with `η = 1/100000`, `μ = 2`, `T = 1`,
`Λ = 2`: the involute data shifted by `-η e₂ e₂ᵀ` start at the state, have determinant
`η (1 - cos t)`, norm at least `1` and speed at most `2`; their error is not zero for `t > 0`. -/
example : ∀ t ∈ Icc (0 : ℝ) 1,
    ‖(involuteData (1 / 100000) t - !![0, 0; 0, 1 / 100000]) - involuteState t‖ ≤
      124 / 10 * (1 / 100000) * (1 + 2 * 2) := by
  have hA := odeSolution_involuteData (1 / 100000) 1
  refine norm_sub_le_of_abs_det_le_of_length (A' := involuteDeriv (1 / 100000))
    (A := fun t => involuteData (1 / 100000) t - !![0, 0; 0, 1 / 100000]) (μ := 2) (T := 1)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨hA.cont.sub continuousOn_const, fun t ht => (hA.deriv t ht).sub_const _⟩
    (isDLRASolution_involuteState _ 1) ?_ (fun t ht => ?_) (fun t _ => ?_) (fun t _ => ?_)
    (by norm_num)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [involuteState, involuteData]
  · have h : ‖involuteDeriv (1 / 100000) t‖ ^ 2 = 1 + (1 / 100000) ^ 2 * t ^ 2 := by
      rw [frob_sq]
      simp [Fin.sum_univ_two, involuteDeriv]
      nlinarith [Real.cos_sq_add_sin_sq t]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    nlinarith [norm_nonneg (involuteDeriv (1 / 100000) t)]
  · have h : (involuteData (1 / 100000) t - !![0, 0; 0, 1 / 100000]).det =
        1 / 100000 * (1 - Real.cos t) := by
      rw [Matrix.det_fin_two]
      simp only [involuteData, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
      linear_combination (1 / 100000 : ℝ) * Real.cos_sq_add_sin_sq t
    rw [h, abs_of_nonneg (by nlinarith [Real.cos_le_one t])]
    nlinarith [Real.neg_one_le_cos t]
  · have h : 1 ≤ ‖involuteData (1 / 100000) t - !![0, 0; 0, 1 / 100000]‖ ^ 2 := by
      rw [frob_sq]
      simp only [involuteData, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two]
      nlinarith [Real.cos_sq_add_sin_sq t,
        sq_nonneg (1 / 100000 * (t * Real.cos t - Real.sin t) - 0),
        sq_nonneg (1 / 100000 * (t * Real.sin t + Real.cos t) - 1 / 100000)]
    nlinarith [norm_nonneg (involuteData (1 / 100000) t - !![0, 0; 0, 1 / 100000])]

end LeanDLRA.ProjectedErrorBootstrapExample
