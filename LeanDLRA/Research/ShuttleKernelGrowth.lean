import LeanDLRA.Research.ParallelKernelErrorBound

/-!
# Oblique tangent projectors on a there-and-back arc: error growth at the turning rate of the kernel

`LeanDLRA/Research/ParallelKernelErrorBound.lean` shows that the method
`Π(Y) X = P(Y) X - P(Y) (L (X - P(Y) X) R)` on `3 × 3` matrices of rank one has one kernel along
the circle of states `u(θ) e₁ᵀ`, so that its error does not accumulate there. This file treats
the family

  `Π_ω(Y) X = P(Y) X - ω P(Y) (L (X - P(Y) X) R)`,

which is the orthogonal tangent projector for `ω = 0` and that method for `ω = 1`. Each `Π_ω(Y)`
is linear, the identity on the tangent space at `Y` and maps into it, for every `Y`.

Along the circle the kernel of `Π_ω(Y(θ))` contains the matrices
`u⊥(θ) δᵀ + ω u(θ) (J δ)ᵀ` with `δ ⊥ e₁` and `J δ = (δ₂, -δ₁)` (`scaledObliqueProj_frameMat`).
That the kernel consists of these matrices and the matrices `e₃ zᵀ`, `z ⊥ e₁`, and that it turns
at the rate `|1 - ω²|` per unit angle, are statements on paper; no turning rate is defined in
this file. The state is sent along an arc of angle `a` and back,
`θ(t) = a (1 - cos t) / 2`, and the error is prescribed as

  `D(t) = ε [(1 - ω²) G(t) u E(t)ᵀ + ω sin t · u (J E(t))ᵀ + sin t · u⊥ E(t)ᵀ]`,

with `E(t) = (cos ω θ(t), -sin ω θ(t))` in the last two columns and
`G(t) = a (t - sin t cos t) / 4`, so that `G' = θ' sin t`. Its velocity lies in the kernel of
`Π_ω(Y(θ(t)))`, hence the arc is a solution of the method for the data `A = Y + D` (uniqueness
of the solution is not treated). The whole
normal part of the error has norm `ε |sin t| ≤ ε`, the error vanishes at `t = 0`, and after `k`
passes there and back (angle travelled `Θ = 2 |a| k`) the error is exactly

  `‖A - Y‖ = (π / 4) |1 - ω²| ε Θ`.

So the error grows linearly in `2 |a| k` on an arc of any length, with all normal components
bounded by `ε`, at the rate `(π / 4) |1 - ω²|`; for `ω = 1` the rate is zero, in agreement with
the bound of the file cited above. The factor `π / 4` belongs to the profile `sin t` of the
normal part. Here "normal" refers to the tangent space at the state `Y(t)`; the distance of
`A(t)` to the matrices of rank one is not treated. Statements on paper, not proved in this file:
that the angle travelled on `[0, 2π k]` equals `2 |a| k` (the angle travelled is not defined
here), and that the rate is proportional to the turning rate of the kernel.

## Main results

* `ShuttleKernelGrowthExample.scaledObliqueProj_of_mem`, `scaledObliqueProj_mem`: the two class
  properties, at every `Y`.
* `ShuttleKernelGrowthExample.scaledObliqueProj_frameMat`: elements of the kernel along the
  circle.
* `ShuttleKernelGrowthExample.norm_sq_shuttleError`: the norm of the prescribed error.
* `ShuttleKernelGrowthExample.exists_data_shuttle`: existence of the data (the proof takes
  `A = Y + D` with the `D` above).
-/

open Real
open scoped RealInnerProductSpace Matrix LeanDLRA.Frobenius

namespace LeanDLRA.ShuttleKernelGrowthExample

open LeanDLRA.ParallelKernelErrorBoundExample

/-- The method `Π_ω(Y) X = P(Y) X - ω P(Y) (L (X - P(Y) X) R)` with `P(Y)` the orthogonal tangent
projector at `Y`, `L = leftTurn` and `R = rightTurn`. -/
noncomputable def scaledObliqueProj (ω : ℝ) (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun X :=
    tangentProjAt Y X - ω • tangentProjAt Y (leftTurn * (X - tangentProjAt Y X) * rightTurn)
  map_add' X X' := by
    simp only [map_add, map_sub, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      smul_add, smul_sub]
    abel
  map_smul' c X := by
    simp only [map_smul, ← smul_sub, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply,
      smul_comm ω c]

lemma scaledObliqueProj_apply (ω : ℝ) (Y X : Matrix (Fin 3) (Fin 3) ℝ) :
    scaledObliqueProj ω Y X = tangentProjAt Y X -
      ω • tangentProjAt Y (leftTurn * (X - tangentProjAt Y X) * rightTurn) :=
  rfl

/-- For `ω = 0` the method is the orthogonal tangent projection. -/
theorem scaledObliqueProj_zero (Y X : Matrix (Fin 3) (Fin 3) ℝ) :
    scaledObliqueProj 0 Y X = tangentProjAt Y X := by
  rw [scaledObliqueProj_apply, zero_smul, sub_zero]

/-- For `ω = 1` the method is `complexObliqueProj`. -/
theorem scaledObliqueProj_one (Y X : Matrix (Fin 3) (Fin 3) ℝ) :
    scaledObliqueProj 1 Y X = complexObliqueProj Y X := by
  rw [scaledObliqueProj_apply, one_smul, complexObliqueProj_apply]

/-- The method is the identity on the tangent space, at every `Y`. -/
theorem scaledObliqueProj_of_mem (ω : ℝ) (Y X : Matrix (Fin 3) (Fin 3) ℝ)
    (hX : X ∈ tangentSpaceAt Y) : scaledObliqueProj ω Y X = X := by
  rw [scaledObliqueProj_apply, tangentProjAt_eq_self_iff.2 hX, sub_self, Matrix.mul_zero,
    Matrix.zero_mul, map_zero, smul_zero, sub_zero]

/-- The method maps into the tangent space, at every `Y`. -/
theorem scaledObliqueProj_mem (ω : ℝ) (Y X : Matrix (Fin 3) (Fin 3) ℝ) :
    scaledObliqueProj ω Y X ∈ tangentSpaceAt Y := by
  rw [scaledObliqueProj_apply]
  exact Submodule.sub_mem _ (tangentProjAt_eq_self_iff.1 ((isOrthProj_tangentProjAt Y).idem X))
    (Submodule.smul_mem _ ω (tangentProjAt_eq_self_iff.1 ((isOrthProj_tangentProjAt Y).idem _)))

/-- **The discarded part along the circle**: `X - Π_ω(Y(θ)) X = M + ω L M R` with the normal
part `M = (1 - u uᵀ) X (1 - e₁ e₁ᵀ)` of `X`. -/
theorem sub_scaledObliqueProj_circleState (ω θ : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    X - scaledObliqueProj ω (circleState θ) X = circleCompl θ * X * rowCompl +
      ω • (leftTurn * (circleCompl θ * X * rowCompl) * rightTurn) := by
  have h1 : circleCompl θ * (leftTurn * (circleCompl θ * X * rowCompl) * rightTurn) * rowCompl =
      0 := by
    have h : circleCompl θ * (leftTurn * (circleCompl θ * X * rowCompl) * rightTurn) * rowCompl =
        circleCompl θ * leftTurn * circleCompl θ * (X * rowCompl * rightTurn * rowCompl) := by
      simp only [Matrix.mul_assoc]
    rw [h, circleCompl_mul_leftTurn_mul_circleCompl, Matrix.zero_mul]
  rw [scaledObliqueProj_apply]
  simp only [tangentProjAt_circleState, sub_sub_cancel, h1, sub_zero]
  abel

/-- The matrix `u(θ) βᵀ + u⊥(θ) δᵀ` with `β = (β₁, β₂)` and `δ = (δ₁, δ₂)` in the last two
columns: `β` is the tangential and `δ` the normal coefficient at `u(θ) e₁ᵀ`. -/
noncomputable def frameMat (θ β₁ β₂ δ₁ δ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, cos θ * β₁ - sin θ * δ₁, cos θ * β₂ - sin θ * δ₂;
    0, sin θ * β₁ + cos θ * δ₁, sin θ * β₂ + cos θ * δ₂; 0, 0, 0]

/-- The normal part of `u βᵀ + u⊥ δᵀ` is `u⊥ δᵀ`. -/
theorem circleCompl_mul_frameMat_mul_rowCompl (θ β₁ β₂ δ₁ δ₂ : ℝ) :
    circleCompl θ * frameMat θ β₁ β₂ δ₁ δ₂ * rowCompl = frameMat θ 0 0 δ₁ δ₂ := by
  have hcs := cos_sq_add_sin_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circleCompl, rowCompl, frameMat, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination (-(sin θ * δ₁)) * hcs
  · linear_combination (-(sin θ * δ₂)) * hcs
  · linear_combination (cos θ * δ₁) * hcs
  · linear_combination (cos θ * δ₂) * hcs

lemma leftTurn_mul_frameMat_mul_rightTurn (θ δ₁ δ₂ : ℝ) :
    leftTurn * frameMat θ 0 0 δ₁ δ₂ * rightTurn = frameMat θ δ₂ (-δ₁) 0 0 := by
  rw [leftTurn_mul_mul_rightTurn]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frameMat]

/-- **Elements of the kernel along the circle**: the matrices `u⊥ δᵀ + ω u (J δ)ᵀ`,
`J δ = (δ₂, -δ₁)`, are discarded by `Π_ω(Y(θ))`. -/
theorem scaledObliqueProj_frameMat (ω θ δ₁ δ₂ : ℝ) :
    scaledObliqueProj ω (circleState θ) (frameMat θ (ω * δ₂) (-(ω * δ₁)) δ₁ δ₂) = 0 := by
  have h := sub_scaledObliqueProj_circleState ω θ (frameMat θ (ω * δ₂) (-(ω * δ₁)) δ₁ δ₂)
  rw [circleCompl_mul_frameMat_mul_rowCompl, leftTurn_mul_frameMat_mul_rightTurn] at h
  have e : frameMat θ 0 0 δ₁ δ₂ + ω • frameMat θ δ₂ (-δ₁) 0 0 =
      frameMat θ (ω * δ₂) (-(ω * δ₁)) δ₁ δ₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [frameMat] <;> ring
  rw [e, sub_eq_self] at h
  exact h

/-- The norm of `u βᵀ + u⊥ δᵀ`. -/
theorem norm_sq_frameMat (θ β₁ β₂ δ₁ δ₂ : ℝ) :
    ‖frameMat θ β₁ β₂ δ₁ δ₂‖ ^ 2 = β₁ ^ 2 + β₂ ^ 2 + δ₁ ^ 2 + δ₂ ^ 2 := by
  have hcs := cos_sq_add_sin_sq θ
  rw [Frobenius.norm_sq_eq_sum]
  simp [frameMat, Fin.sum_univ_three]
  linear_combination (β₁ ^ 2 + β₂ ^ 2 + δ₁ ^ 2 + δ₂ ^ 2) * hcs

/-- **The derivative of `u(θ) βᵀ + u⊥(θ) δᵀ`** along differentiable `θ`, `β`, `δ`: the tangential
coefficient of the velocity is `β' - θ' δ`, the normal one `δ' + θ' β`. -/
theorem hasDerivAt_frameMat {θ β₁ β₂ δ₁ δ₂ : ℝ → ℝ} {θ' β₁' β₂' δ₁' δ₂' t : ℝ}
    (hθ : HasDerivAt θ θ' t) (hβ₁ : HasDerivAt β₁ β₁' t) (hβ₂ : HasDerivAt β₂ β₂' t)
    (hδ₁ : HasDerivAt δ₁ δ₁' t) (hδ₂ : HasDerivAt δ₂ δ₂' t) :
    HasDerivAt (fun s => frameMat (θ s) (β₁ s) (β₂ s) (δ₁ s) (δ₂ s))
      (frameMat (θ t) (β₁' - θ' * δ₁ t) (β₂' - θ' * δ₂ t) (δ₁' + θ' * β₁ t)
        (δ₂' + θ' * β₂ t)) t := by
  have e : (fun s => frameMat (θ s) (β₁ s) (β₂ s) (δ₁ s) (δ₂ s)) = fun s =>
      (cos (θ s) * β₁ s - sin (θ s) * δ₁ s) •
          (!![0, 1, 0; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) +
        (cos (θ s) * β₂ s - sin (θ s) * δ₂ s) •
          (!![0, 0, 1; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) +
        (sin (θ s) * β₁ s + cos (θ s) * δ₁ s) •
          (!![0, 0, 0; 0, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) +
        (sin (θ s) * β₂ s + cos (θ s) * δ₂ s) •
          (!![0, 0, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) := by
    funext s
    ext i j
    fin_cases i <;> fin_cases j <;> simp [frameMat]
  have h := ((((hθ.cos.mul hβ₁).sub (hθ.sin.mul hδ₁)).smul_const
      (!![0, 1, 0; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)).add
    (((hθ.cos.mul hβ₂).sub (hθ.sin.mul hδ₂)).smul_const
      (!![0, 0, 1; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ))).add
    (((hθ.sin.mul hβ₁).add (hθ.cos.mul hδ₁)).smul_const
      (!![0, 0, 0; 0, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)) |>.add
    (((hθ.sin.mul hβ₂).add (hθ.cos.mul hδ₂)).smul_const
      (!![0, 0, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ))
  rw [e]
  refine h.congr_deriv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frameMat] <;> ring

/-- If the tangential coefficient of the velocity is `ω J` times the normal one, the velocity of
`u(θ) βᵀ + u⊥(θ) δᵀ` has the form of the matrices in `scaledObliqueProj_frameMat`. -/
theorem exists_hasDerivAt_frameMat {θ β₁ β₂ δ₁ δ₂ : ℝ → ℝ} {θ' β₁' β₂' δ₁' δ₂' t ω : ℝ}
    (hθ : HasDerivAt θ θ' t) (hβ₁ : HasDerivAt β₁ β₁' t) (hβ₂ : HasDerivAt β₂ β₂' t)
    (hδ₁ : HasDerivAt δ₁ δ₁' t) (hδ₂ : HasDerivAt δ₂ δ₂' t)
    (h₁ : β₁' - θ' * δ₁ t = ω * (δ₂' + θ' * β₂ t))
    (h₂ : β₂' - θ' * δ₂ t = -(ω * (δ₁' + θ' * β₁ t))) :
    ∃ d₁ d₂ : ℝ, HasDerivAt (fun s => frameMat (θ s) (β₁ s) (β₂ s) (δ₁ s) (δ₂ s))
      (frameMat (θ t) (ω * d₂) (-(ω * d₁)) d₁ d₂) t := by
  refine ⟨δ₁' + θ' * β₁ t, δ₂' + θ' * β₂ t, ?_⟩
  rw [← h₁, ← h₂]
  exact hasDerivAt_frameMat hθ hβ₁ hβ₂ hδ₁ hδ₂

/-! ### The there-and-back arc -/

/-- The angle `a (1 - cos t) / 2` of the state: from `0` to `a` and back in time `2π`. -/
noncomputable def shuttleAngle (a t : ℝ) : ℝ := a / 2 * (1 - cos t)

/-- The gain `a (t - sin t cos t) / 4`, the integral of `θ'(t) sin t`. -/
noncomputable def shuttleGain (a t : ℝ) : ℝ := a / 4 * (t - sin t * cos t)

/-- The prescribed error `D(t)`: normal coefficient `ε sin t · E`, tangential coefficient
`ε ((1 - ω²) G E + ω sin t · J E)` with `E = (cos ω θ, -sin ω θ)`. -/
noncomputable def shuttleError (ω a ε t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  frameMat (shuttleAngle a t)
    (ε * ((1 - ω ^ 2) * shuttleGain a t * cos (ω * shuttleAngle a t) -
      ω * sin t * sin (ω * shuttleAngle a t)))
    (ε * (-((1 - ω ^ 2) * shuttleGain a t * sin (ω * shuttleAngle a t)) -
      ω * sin t * cos (ω * shuttleAngle a t)))
    (ε * (sin t * cos (ω * shuttleAngle a t)))
    (-(ε * (sin t * sin (ω * shuttleAngle a t))))

theorem hasDerivAt_shuttleAngle (a t : ℝ) : HasDerivAt (shuttleAngle a) (a / 2 * sin t) t := by
  have h := ((hasDerivAt_cos t).const_sub 1).const_mul (a / 2)
  exact h.congr_deriv (by ring)

theorem hasDerivAt_shuttleGain (a t : ℝ) :
    HasDerivAt (shuttleGain a) (a / 4 * (1 - (cos t * cos t + sin t * -sin t))) t :=
  ((hasDerivAt_id' t).sub ((hasDerivAt_sin t).mul (hasDerivAt_cos t))).const_mul (a / 4)

/-- **The velocity of the prescribed error is discarded by the method**: it has the form of
the matrices in `scaledObliqueProj_frameMat`. -/
theorem exists_hasDerivAt_shuttleError (ω a ε t : ℝ) :
    ∃ d₁ d₂ : ℝ, HasDerivAt (shuttleError ω a ε)
      (frameMat (shuttleAngle a t) (ω * d₂) (-(ω * d₁)) d₁ d₂) t := by
  have hcs := cos_sq_add_sin_sq t
  have hφ := hasDerivAt_shuttleAngle a t
  have hG := hasDerivAt_shuttleGain a t
  have hc := (hφ.const_mul ω).cos
  have hs := (hφ.const_mul ω).sin
  have hδ₁ := ((hasDerivAt_sin t).mul hc).const_mul ε
  have hδ₂ := (((hasDerivAt_sin t).mul hs).const_mul ε).neg
  have hβ₁ := (((hG.const_mul (1 - ω ^ 2)).mul hc).sub
    (((hasDerivAt_sin t).const_mul ω).mul hs)).const_mul ε
  have hβ₂ := ((((hG.const_mul (1 - ω ^ 2)).mul hs).neg).sub
    (((hasDerivAt_sin t).const_mul ω).mul hc)).const_mul ε
  refine exists_hasDerivAt_frameMat hφ hβ₁ hβ₂ hδ₁ hδ₂ ?_ ?_
  · linear_combination (a * ε * cos (ω * shuttleAngle a t) * (ω ^ 2 - 1) / 4) * hcs
  · linear_combination (-(a * ε * sin (ω * shuttleAngle a t) * (ω ^ 2 - 1) / 4)) * hcs

/-- **The norm of the prescribed error**:
`‖D(t)‖² = ε² ((1 - ω²)² G(t)² + (1 + ω²) sin² t)`. -/
theorem norm_sq_shuttleError (ω a ε t : ℝ) :
    ‖shuttleError ω a ε t‖ ^ 2 =
      ε ^ 2 * ((1 - ω ^ 2) ^ 2 * shuttleGain a t ^ 2 + (1 + ω ^ 2) * sin t ^ 2) := by
  rw [shuttleError, norm_sq_frameMat]
  linear_combination (ε ^ 2 * ((1 - ω ^ 2) ^ 2 * shuttleGain a t ^ 2 + ω ^ 2 * sin t ^ 2 +
    sin t ^ 2)) * cos_sq_add_sin_sq (ω * shuttleAngle a t)

/-- **The whole normal part of the prescribed error has norm `ε |sin t|`.** -/
theorem norm_shuttleError_sub_tangentProjAt (ω a : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    ‖shuttleError ω a ε t - tangentProjAt (circleState (shuttleAngle a t))
      (shuttleError ω a ε t)‖ = ε * |sin t| := by
  have h2 : ‖shuttleError ω a ε t - tangentProjAt (circleState (shuttleAngle a t))
      (shuttleError ω a ε t)‖ ^ 2 = (ε * |sin t|) ^ 2 := by
    rw [tangentProjAt_circleState, sub_sub_cancel, shuttleError,
      circleCompl_mul_frameMat_mul_rowCompl, norm_sq_frameMat]
    linear_combination (ε ^ 2 * sin t ^ 2) * cos_sq_add_sin_sq (ω * shuttleAngle a t) -
      ε ^ 2 * sq_abs (sin t)
  exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg hε (abs_nonneg _)) two_ne_zero).1 h2

/-- **Error growth on a there-and-back arc with all normal components bounded.** For every `ω`,
every arc angle `a` and every `ε ≥ 0` there are differentiable data `A` such that the state of
the method `Π_ω` is `Y(t) = u(θ(t)) e₁ᵀ` with `θ(t) = a (1 - cos t) / 2`, the error vanishes at
`t = 0`, the whole normal part of the error has norm `ε |sin t| ≤ ε` at all times, and after `k`
passes there and back the error is `(π / 4) |1 - ω²| ε · 2 |a| k`. -/
theorem exists_data_shuttle (ω a : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ A A' Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ t, Y t = circleState (a / 2 * (1 - cos t))) ∧ (∀ t, HasDerivAt A (A' t) t) ∧
      (∀ t, HasDerivAt Y (scaledObliqueProj ω (Y t) (A' t)) t) ∧ A 0 = Y 0 ∧
      (∀ t, ‖A t - Y t - tangentProjAt (Y t) (A t - Y t)‖ = ε * |sin t|) ∧
      (∀ t, ‖A t - Y t - tangentProjAt (Y t) (A t - Y t)‖ ≤ ε) ∧
      ∀ k : ℕ, ‖A (k * (2 * π)) - Y (k * (2 * π))‖ =
        π / 4 * |1 - ω ^ 2| * ε * (2 * |a| * k) := by
  choose d₁ d₂ hD using exists_hasDerivAt_shuttleError ω a ε
  have hYd : ∀ t, HasDerivAt (fun s => circleState (shuttleAngle a s))
      ((a / 2 * sin t) • circleStateDeriv (shuttleAngle a t)) t := fun t =>
    (hasDerivAt_circleState (shuttleAngle a t)).scomp t (hasDerivAt_shuttleAngle a t)
  have hsub : ∀ t, circleState (shuttleAngle a t) + shuttleError ω a ε t -
      circleState (shuttleAngle a t) = shuttleError ω a ε t := fun t => add_sub_cancel_left _ _
  have hn : ∀ t, ‖circleState (shuttleAngle a t) + shuttleError ω a ε t -
      circleState (shuttleAngle a t) - tangentProjAt (circleState (shuttleAngle a t))
        (circleState (shuttleAngle a t) + shuttleError ω a ε t -
          circleState (shuttleAngle a t))‖ = ε * |sin t| := fun t => by
    rw [hsub]
    exact norm_shuttleError_sub_tangentProjAt ω a hε t
  refine ⟨fun t => circleState (shuttleAngle a t) + shuttleError ω a ε t,
    fun t => (a / 2 * sin t) • circleStateDeriv (shuttleAngle a t) +
      frameMat (shuttleAngle a t) (ω * d₂ t) (-(ω * d₁ t)) (d₁ t) (d₂ t),
    fun t => circleState (shuttleAngle a t), fun t => rfl, fun t => (hYd t).add (hD t),
    fun t => ?_, ?_, hn, fun t => ?_, fun k => ?_⟩
  · have e : scaledObliqueProj ω (circleState (shuttleAngle a t))
        ((a / 2 * sin t) • circleStateDeriv (shuttleAngle a t) +
          frameMat (shuttleAngle a t) (ω * d₂ t) (-(ω * d₁ t)) (d₁ t) (d₂ t)) =
        (a / 2 * sin t) • circleStateDeriv (shuttleAngle a t) := by
      rw [map_add, map_smul, scaledObliqueProj_of_mem _ _ _ (circleStateDeriv_mem _),
        scaledObliqueProj_frameMat, add_zero]
    rw [e]
    exact hYd t
  · have h0 : shuttleError ω a ε 0 = 0 := by
      have h := norm_sq_shuttleError ω a ε 0
      have hz : ε ^ 2 * ((1 - ω ^ 2) ^ 2 * shuttleGain a 0 ^ 2 + (1 + ω ^ 2) * sin 0 ^ 2) = 0 := by
        simp [shuttleGain]
      rw [hz] at h
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
    change circleState (shuttleAngle a 0) + shuttleError ω a ε 0 = circleState (shuttleAngle a 0)
    rw [h0, add_zero]
  · rw [hn t]
    exact mul_le_of_le_one_right hε (abs_sin_le_one t)
  · change ‖circleState (shuttleAngle a (k * (2 * π))) + shuttleError ω a ε (k * (2 * π)) -
      circleState (shuttleAngle a (k * (2 * π)))‖ = _
    rw [hsub]
    have hr : 0 ≤ π / 4 * |1 - ω ^ 2| * ε * (2 * |a| * k) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) hε) (by positivity)
    refine (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).1 ?_
    have h1 := sq_abs (1 - ω ^ 2)
    have h2 := sq_abs a
    have hs : sin ((k : ℝ) * (2 * π)) = 0 := by
      have h := Real.sin_nat_mul_pi (2 * k)
      rwa [show ((2 * k : ℕ) : ℝ) * π = (k : ℝ) * (2 * π) by push_cast; ring] at h
    rw [norm_sq_shuttleError, shuttleGain, hs]
    linear_combination (-(π ^ 2 / 16 * ε ^ 2 * 4 * |a| ^ 2 * (k : ℝ) ^ 2)) * h1 -
      (π ^ 2 / 16 * (1 - ω ^ 2) ^ 2 * ε ^ 2 * 4 * (k : ℝ) ^ 2) * h2

/-- Non-vacuity of `exists_data_shuttle` with a nonzero rate: `ω = 2`, arc angle `1`, `ε = 1`;
the error after `k` passes there and back is `(3 π / 2) k`. -/
example : ∃ A A' Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
    (∀ t, Y t = circleState (1 / 2 * (1 - cos t))) ∧ (∀ t, HasDerivAt A (A' t) t) ∧
    (∀ t, HasDerivAt Y (scaledObliqueProj 2 (Y t) (A' t)) t) ∧ A 0 = Y 0 ∧
    (∀ t, ‖A t - Y t - tangentProjAt (Y t) (A t - Y t)‖ ≤ 1) ∧
    ∀ k : ℕ, ‖A (k * (2 * π)) - Y (k * (2 * π))‖ = 3 * π / 2 * k := by
  obtain ⟨A, A', Y, hY, hA, hYd, h0, -, hn, hk⟩ := exists_data_shuttle 2 1 zero_le_one
  refine ⟨A, A', Y, hY, hA, hYd, h0, hn, fun k => ?_⟩
  rw [hk k]
  norm_num
  ring

end LeanDLRA.ShuttleKernelGrowthExample
