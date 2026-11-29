import LeanDLRA.Research.ObliqueProjectorRankLowerBound

/-!
# Oblique tangent projectors with a kernel that does not turn: the error does not accumulate

A method `Ẏ = Π(Y) Ȧ` with `Π(Y)` a projector onto the tangent space at `Y` discards the part
`Ȧ - Π(Y) Ȧ` of the data velocity, which lies in the kernel of `Π(Y)`. So the error `D = A - Y`
has its velocity in the kernel of `Π(Y(t))`. If these kernels lie in one subspace `K` for all
states that the method visits, then `D(t) - D(0) ∈ K` for all `t`. If moreover `K` is uniformly
transversal to the tangent spaces along the state, `‖X‖ ≤ c ‖X - P(Y(t)) X‖` for `X ∈ K` with
`P` the orthogonal tangent projector, then

  `‖A(t) - Y(t)‖ ≤ c ‖P⊥(Y(t)) (A(t) - Y(t))‖ + (1 + c) ‖A(0) - Y(0)‖`

for all `t`: the error is bounded by its full normal part, whatever the turning of the state.

The second part of the file gives a method on `3 × 3` matrices of rank one for which this
happens along the circle of states `Y(θ) = u(θ) e₁ᵀ`, `u(θ) = (cos θ, sin θ, 0)`, on which
`LeanDLRA/Research/ObliqueProjectorRankLowerBound.lean` builds its data (there with frames; here
the frames are the first coordinate vectors). The method is

  `Π(Y) X = P(Y) X - P(Y) (L (X - P(Y) X) R)`,   `L = e₁ e₂ᵀ - e₂ e₁ᵀ`,   `R = e₃ e₂ᵀ - e₂ e₃ᵀ`,

defined for every `Y`. For every `Y` it is linear, the identity on the tangent space at `Y`, and
maps into it. Along the circle its discarded parts `X - Π(Y(θ)) X` lie in the fixed subspace of
the matrices `[[0, a, -b], [0, b, a], [0, c, d]]`: the upper right block is a complex number
`a + b i`, and a rotation of the plane maps complex numbers to complex numbers. On this subspace
`‖X‖ ≤ √2 ‖X - P(Y(θ)) X‖` for every `θ`. Hence for all data on which the state of the method
moves along the circle,

  `‖A(t) - Y(t)‖ ≤ √2 ‖P⊥(Y(t)) (A(t) - Y(t))‖ + (1 + √2) ‖A(0) - Y(0)‖`.

On the other hand `Π(Y(θ)) N(θ) = u(θ) e₃ᵀ` is continuous in `θ` for the unit normal
`N(θ) = u⊥(θ) e₂ᵀ`, so the method satisfies the three hypotheses under which that file gives
data with error at least `2π k ε` at component `ε` along `N`. For this method the two statements
together say that the full normal part of such data is at least `(2π k - 1 - √2) ε / √2`
(`exists_data_le_sqrt_two_mul_norm_sub_tangentProjAt`), a bound from below at the parameter
lengths `2π k` only. So on this circle a lower bound of the form `2π k ε` cannot hold for all
methods when the error starts as `s ε N` and all its normal components stay bounded by `ε`: for
this method the error is then at most `(1 + 2 √2) ε`.

## Main results

* `ParallelKernelErrorBound.sub_sub_mem_of_forall_sub_mem`: the error increment stays in `K`.
* `ParallelKernelErrorBound.norm_sub_le_of_forall_sub_mem`: the error bound by the normal part.
* `ParallelKernelErrorBoundExample.norm_sub_le_of_circleState`: the bound with `c = √2` for the
  method `complexObliqueProj` along the circle.
* `ParallelKernelErrorBoundExample.complexObliqueProj_of_mem`, `complexObliqueProj_mem`,
  `continuous_complexObliqueProj_circleNormal`: the method has the three properties.
* `ParallelKernelErrorBoundExample.exists_data_le_sqrt_two_mul_norm_sub_tangentProjAt`: the
  normal part of the data with one pinned normal component, for this method.
-/

open scoped RealInnerProductSpace Matrix LeanDLRA.Frobenius

namespace LeanDLRA.ParallelKernelErrorBound

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **The error increment stays in a subspace that contains the discarded velocities.** If
`X - Π(Y(t)) X ∈ K` for all `t` and `X`, and `Y` solves `Ẏ = Π(Y) Ȧ`, then
`(A(t) - Y(t)) - (A(0) - Y(0)) ∈ K` for all `t`. -/
theorem sub_sub_mem_of_forall_sub_mem (K : Submodule ℝ (Matrix m n ℝ))
    (proj : Matrix m n ℝ → Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) {A A' Y : ℝ → Matrix m n ℝ}
    (hA : ∀ t, HasDerivAt A (A' t) t) (hY : ∀ t, HasDerivAt Y (proj (Y t) (A' t)) t)
    (hK : ∀ t X, X - proj (Y t) X ∈ K) (t : ℝ) : A t - Y t - (A 0 - Y 0) ∈ K := by
  rw [← Submodule.orthogonal_orthogonal K, Submodule.mem_orthogonal]
  intro W hW
  have hf : ∀ s, HasDerivAt (fun s => ⟪W, A s - Y s⟫) 0 s := fun s => by
    have h := (innerSL ℝ W).hasFDerivAt.comp_hasDerivAt s ((hA s).sub (hY s))
    have h0 : ⟪W, A' s - proj (Y s) (A' s)⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (hK s (A' s)) hW
    simpa [h0, Function.comp_def] using h
  have hc := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  rw [inner_sub_right]
  exact sub_eq_zero.2 hc

/-- **No accumulation for a kernel that does not turn.** If the discarded velocities of the
method lie in one subspace `K` along its state, and `‖X‖ ≤ c ‖X - P(Y(t)) X‖` for `X ∈ K`, then
the error is at most `c` times its normal part plus `(1 + c)` times the initial error. -/
theorem norm_sub_le_of_forall_sub_mem (K : Submodule ℝ (Matrix m n ℝ))
    (proj : Matrix m n ℝ → Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) {A A' Y : ℝ → Matrix m n ℝ}
    (hA : ∀ t, HasDerivAt A (A' t) t) (hY : ∀ t, HasDerivAt Y (proj (Y t) (A' t)) t)
    (hK : ∀ t X, X - proj (Y t) X ∈ K) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ t, ∀ X ∈ K, ‖X‖ ≤ c * ‖X - tangentProjAt (Y t) X‖) (t : ℝ) :
    ‖A t - Y t‖ ≤ c * ‖A t - Y t - tangentProjAt (Y t) (A t - Y t)‖ +
      (1 + c) * ‖A 0 - Y 0‖ := by
  have h1 := hc t _ (sub_sub_mem_of_forall_sub_mem K proj hA hY hK t)
  have h2 := (isOrthProj_tangentProjAt (Y t)).norm_sub_le (A 0 - Y 0)
  have h3 : A t - Y t - (A 0 - Y 0) - tangentProjAt (Y t) (A t - Y t - (A 0 - Y 0)) =
      (A t - Y t - tangentProjAt (Y t) (A t - Y t)) -
        (A 0 - Y 0 - tangentProjAt (Y t) (A 0 - Y 0)) := by
    simp only [map_sub]
    abel
  rw [h3] at h1
  have h4 := _root_.norm_sub_le (A t - Y t - tangentProjAt (Y t) (A t - Y t))
    (A 0 - Y 0 - tangentProjAt (Y t) (A 0 - Y 0))
  have h5 : ‖A t - Y t‖ ≤ ‖A t - Y t - (A 0 - Y 0)‖ + ‖A 0 - Y 0‖ := by
    have h := _root_.norm_add_le (A t - Y t - (A 0 - Y 0)) (A 0 - Y 0)
    rwa [sub_add_cancel] at h
  have h6 : c * ‖A t - Y t - tangentProjAt (Y t) (A t - Y t) -
      (A 0 - Y 0 - tangentProjAt (Y t) (A 0 - Y 0))‖ ≤
      c * (‖A t - Y t - tangentProjAt (Y t) (A t - Y t)‖ + ‖A 0 - Y 0‖) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0
  calc ‖A t - Y t‖ ≤ ‖A t - Y t - (A 0 - Y 0)‖ + ‖A 0 - Y 0‖ := h5
    _ ≤ c * (‖A t - Y t - tangentProjAt (Y t) (A t - Y t)‖ + ‖A 0 - Y 0‖) + ‖A 0 - Y 0‖ := by
      linarith
    _ = c * ‖A t - Y t - tangentProjAt (Y t) (A t - Y t)‖ + (1 + c) * ‖A 0 - Y 0‖ := by ring

end LeanDLRA.ParallelKernelErrorBound

namespace LeanDLRA.ParallelKernelErrorBoundExample

open Real LeanDLRA.ParallelKernelErrorBound LeanDLRA.RankStatePriceExample
  LeanDLRA.ObliqueProjectorLowerBoundExample LeanDLRA.ObliqueProjectorRankLowerBoundExample
  LeanDLRA.ObliqueProjectorRankLowerBound

/-- The states `u(θ) e₁ᵀ` with `u(θ) = (cos θ, sin θ, 0)`. -/
noncomputable def circleState (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cos θ, 0, 0; sin θ, 0, 0; 0, 0, 0]

/-- The derivative `u⊥(θ) e₁ᵀ` of the states. -/
noncomputable def circleStateDeriv (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-sin θ, 0, 0; cos θ, 0, 0; 0, 0, 0]

/-- The unit normal `u⊥(θ) e₂ᵀ` at `u(θ) e₁ᵀ`. -/
noncomputable def circleNormal (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -sin θ, 0; 0, cos θ, 0; 0, 0, 0]

/-- The projector `1 - u(θ) u(θ)ᵀ` onto the orthogonal complement of `u(θ)`. -/
noncomputable def circleCompl (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![sin θ ^ 2, -(cos θ * sin θ), 0; -(cos θ * sin θ), cos θ ^ 2, 0; 0, 0, 1]

/-- The projector `1 - e₁ e₁ᵀ`. -/
def rowCompl : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 1, 0; 0, 0, 1]

/-- The quarter turn `e₁ e₂ᵀ - e₂ e₁ᵀ` of the first two rows. -/
def leftTurn : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -1, 0, 0; 0, 0, 0]

/-- The quarter turn `e₃ e₂ᵀ - e₂ e₃ᵀ` of the last two columns. -/
def rightTurn : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]

/-- The method `Π(Y) X = P(Y) X - P(Y) (L (X - P(Y) X) R)` with `P(Y)` the orthogonal tangent
projector at `Y`, `L = leftTurn` and `R = rightTurn`. -/
noncomputable def complexObliqueProj (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun X := tangentProjAt Y X - tangentProjAt Y (leftTurn * (X - tangentProjAt Y X) * rightTurn)
  map_add' X X' := by
    simp only [map_add, map_sub, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul]
    abel
  map_smul' a X := by
    simp only [map_smul, ← smul_sub, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

lemma complexObliqueProj_apply (Y X : Matrix (Fin 3) (Fin 3) ℝ) :
    complexObliqueProj Y X =
      tangentProjAt Y X - tangentProjAt Y (leftTurn * (X - tangentProjAt Y X) * rightTurn) :=
  rfl

/-- The method is the identity on the tangent space, at every `Y`. -/
theorem complexObliqueProj_of_mem (Y X : Matrix (Fin 3) (Fin 3) ℝ) (hX : X ∈ tangentSpaceAt Y) :
    complexObliqueProj Y X = X := by
  rw [complexObliqueProj_apply, tangentProjAt_eq_self_iff.2 hX, sub_self, Matrix.mul_zero,
    Matrix.zero_mul, map_zero, sub_zero]

/-- The method maps into the tangent space, at every `Y`. -/
theorem complexObliqueProj_mem (Y X : Matrix (Fin 3) (Fin 3) ℝ) :
    complexObliqueProj Y X ∈ tangentSpaceAt Y := by
  rw [complexObliqueProj_apply]
  exact Submodule.sub_mem _ (tangentProjAt_eq_self_iff.1 ((isOrthProj_tangentProjAt Y).idem X))
    (tangentProjAt_eq_self_iff.1 ((isOrthProj_tangentProjAt Y).idem _))

/-- The subspace of the matrices `[[0, a, -b], [0, b, a], [0, c, d]]`. -/
def parallelKernel : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {X | X 0 0 = 0 ∧ X 1 0 = 0 ∧ X 2 0 = 0 ∧ X 0 1 = X 1 2 ∧ X 0 2 = -X 1 1}
  add_mem' := by
    rintro X X' ⟨h1, h2, h3, h4, h5⟩ ⟨k1, k2, k3, k4, k5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.add_apply] <;> linarith
  zero_mem' := by simp
  smul_mem' := by
    rintro a X ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5]⟩

/-- **The tangent projector along the circle**: `P(Y(θ)) X = X - (1 - u uᵀ) X (1 - e₁ e₁ᵀ)`. -/
theorem tangentProjAt_circleState (θ : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    tangentProjAt (circleState θ) X = X - circleCompl θ * X * rowCompl := by
  have hcs := cos_sq_add_sin_sq θ
  have hUt : (!![cos θ; sin θ; 0] : Matrix (Fin 3) (Fin 1) ℝ)ᵀ = !![cos θ, sin θ, 0] := by
    ext i j
    fin_cases i
    fin_cases j <;> rfl
  have hVt : (!![1; 0; 0] : Matrix (Fin 3) (Fin 1) ℝ)ᵀ = !![1, 0, 0] := by
    ext i j
    fin_cases i
    fin_cases j <;> rfl
  have hU : (!![cos θ; sin θ; 0] : Matrix (Fin 3) (Fin 1) ℝ)ᵀ *
      (!![cos θ; sin θ; 0] : Matrix (Fin 3) (Fin 1) ℝ) = 1 := by
    rw [hUt]
    ext i j
    fin_cases i
    fin_cases j
    simp
    linarith
  have hV : (!![1; 0; 0] : Matrix (Fin 3) (Fin 1) ℝ)ᵀ *
      (!![1; 0; 0] : Matrix (Fin 3) (Fin 1) ℝ) = 1 := by
    rw [hVt]
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hY : circleState θ = (!![cos θ; sin θ; 0] : Matrix (Fin 3) (Fin 1) ℝ) *
      (1 : Matrix (Fin 1) (Fin 1) ℝ) * (!![1; 0; 0] : Matrix (Fin 3) (Fin 1) ℝ)ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [circleState, Matrix.mul_apply]
  have hQu : circleCompl θ = 1 - (!![cos θ; sin θ; 0] : Matrix (Fin 3) (Fin 1) ℝ) *
      (!![cos θ; sin θ; 0] : Matrix (Fin 3) (Fin 1) ℝ)ᵀ := by
    rw [hUt]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [circleCompl] <;> linarith
  have hQe : rowCompl = 1 - (!![1; 0; 0] : Matrix (Fin 3) (Fin 1) ℝ) *
      (!![1; 0; 0] : Matrix (Fin 3) (Fin 1) ℝ)ᵀ := by
    rw [hVt]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rowCompl]
  rw [hY, tangentProjAt_eq_tangentProj hU hV (by simp), tangentProj_apply, hQu, hQe]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

lemma leftTurn_mul_mul_rightTurn (M : Matrix (Fin 3) (Fin 3) ℝ) :
    leftTurn * M * rightTurn = !![0, M 1 2, -M 1 1; 0, -M 0 2, M 0 1; 0, 0, 0] := by
  rw [M.eta_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leftTurn, rightTurn]

lemma mul_rowCompl_apply_zero (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    (M * rowCompl) i 0 = 0 := by
  simp [rowCompl, Matrix.mul_apply, Fin.sum_univ_three]

lemma circleCompl_mul_leftTurn_mul_circleCompl (θ : ℝ) :
    circleCompl θ * leftTurn * circleCompl θ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circleCompl, leftTurn, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- **The discarded part along the circle**: `X - Π(Y(θ)) X = M + L M R` with the normal part
`M = (1 - u uᵀ) X (1 - e₁ e₁ᵀ)` of `X`. -/
theorem sub_complexObliqueProj_circleState (θ : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    X - complexObliqueProj (circleState θ) X = circleCompl θ * X * rowCompl +
      leftTurn * (circleCompl θ * X * rowCompl) * rightTurn := by
  have h1 : circleCompl θ * (leftTurn * (circleCompl θ * X * rowCompl) * rightTurn) * rowCompl =
      0 := by
    have h : circleCompl θ * (leftTurn * (circleCompl θ * X * rowCompl) * rightTurn) * rowCompl =
        circleCompl θ * leftTurn * circleCompl θ * (X * rowCompl * rightTurn * rowCompl) := by
      simp only [Matrix.mul_assoc]
    rw [h, circleCompl_mul_leftTurn_mul_circleCompl, Matrix.zero_mul]
  rw [complexObliqueProj_apply]
  simp only [tangentProjAt_circleState, sub_sub_cancel, h1, sub_zero]
  abel

/-- **The kernel does not turn**: along the circle the discarded parts lie in one subspace. -/
theorem sub_complexObliqueProj_circleState_mem (θ : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    X - complexObliqueProj (circleState θ) X ∈ parallelKernel := by
  rw [sub_complexObliqueProj_circleState, leftTurn_mul_mul_rightTurn]
  have h := mul_rowCompl_apply_zero (circleCompl θ * X)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [h]
  · simp [h]
  · simp [h]
  · simp only [Matrix.add_apply]
    simp
    ring
  · simp only [Matrix.add_apply]
    simp

/-- **Uniform transversality**: on the kernel, `‖X‖ ≤ √2 ‖X - P(Y(θ)) X‖` for every `θ`. -/
theorem norm_le_sqrt_two_mul_of_mem_parallelKernel (θ : ℝ) {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X ∈ parallelKernel) : ‖X‖ ≤ √2 * ‖X - tangentProjAt (circleState θ) X‖ := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℝ, X = !![0, a, -b; 0, b, a; 0, c, d] := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hX
    refine ⟨X 1 2, X 1 1, X 2 1, X 2 2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4, h5]
  rw [tangentProjAt_circleState, sub_sub_cancel]
  have hcs := cos_sq_add_sin_sq θ
  have hsq : ‖(!![0, a, -b; 0, b, a; 0, c, d] : Matrix (Fin 3) (Fin 3) ℝ)‖ ^ 2 =
      2 * a ^ 2 + 2 * b ^ 2 + c ^ 2 + d ^ 2 := by
    rw [Frobenius.norm_sq_eq_sum]
    simp [Fin.sum_univ_three]
    ring
  have hQ : ‖circleCompl θ * (!![0, a, -b; 0, b, a; 0, c, d] : Matrix (Fin 3) (Fin 3) ℝ) *
      rowCompl‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    rw [Frobenius.norm_sq_eq_sum]
    simp [circleCompl, rowCompl, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (a ^ 2 + b ^ 2) * (sin θ ^ 2 + cos θ ^ 2 + 1) * hcs
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num), hsq, hQ]
  nlinarith [sq_nonneg c, sq_nonneg d]

/-- **No accumulation along the circle.** For all data on which the state of the method
`complexObliqueProj` moves along the circle `u(θ) e₁ᵀ`, the error is at most `√2` times its
normal part plus `(1 + √2)` times the initial error, at every time. -/
theorem norm_sub_le_of_circleState {A A' Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ t, Y t = circleState (φ t)) (hA : ∀ t, HasDerivAt A (A' t) t)
    (hY : ∀ t, HasDerivAt Y (complexObliqueProj (Y t) (A' t)) t) (t : ℝ) :
    ‖A t - Y t‖ ≤ √2 * ‖A t - Y t - tangentProjAt (Y t) (A t - Y t)‖ +
      (1 + √2) * ‖A 0 - Y 0‖ := by
  refine norm_sub_le_of_forall_sub_mem parallelKernel complexObliqueProj hA hY (fun s X => ?_)
    (Real.sqrt_nonneg 2) (fun s X hX => ?_) t
  · rw [hφ s]
    exact sub_complexObliqueProj_circleState_mem (φ s) X
  · rw [hφ s]
    exact norm_le_sqrt_two_mul_of_mem_parallelKernel (φ s) hX

/-- `Π(Y(θ)) N(θ) = u(θ) e₃ᵀ`. -/
theorem complexObliqueProj_circleNormal (θ : ℝ) :
    complexObliqueProj (circleState θ) (circleNormal θ) =
      !![0, 0, cos θ; 0, 0, sin θ; 0, 0, 0] := by
  have hcs := cos_sq_add_sin_sq θ
  have hs : sin θ ^ 2 * sin θ + cos θ * sin θ * cos θ = sin θ := by
    linear_combination (sin θ) * hcs
  have hc : cos θ * sin θ * sin θ + cos θ ^ 2 * cos θ = cos θ := by
    linear_combination (cos θ) * hcs
  have hM : circleCompl θ * circleNormal θ * rowCompl = circleNormal θ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circleCompl, circleNormal, rowCompl, Matrix.mul_apply, Fin.sum_univ_three] <;>
      linarith
  have h := sub_complexObliqueProj_circleState θ (circleNormal θ)
  rw [hM, leftTurn_mul_mul_rightTurn] at h
  rw [sub_eq_iff_eq_add] at h
  have h' : complexObliqueProj (circleState θ) (circleNormal θ) = circleNormal θ -
      (circleNormal θ + !![0, circleNormal θ 1 2, -circleNormal θ 1 1;
        0, -circleNormal θ 0 2, circleNormal θ 0 1; 0, 0, 0]) := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact h.symm
  rw [h']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circleNormal]

/-- The method is continuous along the circle in the sense of the lower bound for oblique
projectors: `θ ↦ Π(Y(θ)) N(θ)` is continuous. -/
theorem continuous_complexObliqueProj_circleNormal :
    Continuous fun θ => complexObliqueProj (circleState θ) (circleNormal θ) := by
  have e : (fun θ => complexObliqueProj (circleState θ) (circleNormal θ)) = fun θ : ℝ =>
      cos θ • (!![0, 0, 1; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) +
        sin θ • (!![0, 0, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) := by
    funext θ
    rw [complexObliqueProj_circleNormal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [e]
  exact (continuous_cos.smul continuous_const).add (continuous_sin.smul continuous_const)

theorem hasDerivAt_circleState (θ : ℝ) : HasDerivAt circleState (circleStateDeriv θ) θ := by
  have e : circleState = fun s : ℝ =>
      cos s • (!![1, 0, 0; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) +
        sin s • (!![0, 0, 0; 1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) := by
    funext s
    ext i j
    fin_cases i <;> fin_cases j <;> simp [circleState]
  have h := ((hasDerivAt_cos θ).smul_const
      (!![1, 0, 0; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)).add
    ((hasDerivAt_sin θ).smul_const (!![0, 0, 0; 1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ))
  rw [e]
  convert h using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circleStateDeriv]

/-- The velocity of the states is tangent. -/
theorem circleStateDeriv_mem (θ : ℝ) : circleStateDeriv θ ∈ tangentSpaceAt (circleState θ) := by
  refine ⟨!![0, -1, 0; 1, 0, 0; 0, 0, 0], 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circleStateDeriv, circleState]

/-- Non-vacuity: the state of the method turns along the whole circle, on data with the constant
nonzero error `e₃ e₃ᵀ`; the hypotheses of `norm_sub_le_of_circleState` hold, and so does its
bound. Here the data velocity is tangent, so nothing is discarded; data with a nonzero discarded
velocity are those of `exists_data_le_sqrt_two_mul_norm_sub_tangentProjAt` for `ε > 0`. -/
example : ∃ A A' Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ, (∀ t, Y t = circleState t) ∧
    (∀ t, HasDerivAt A (A' t) t) ∧ (∀ t, HasDerivAt Y (complexObliqueProj (Y t) (A' t)) t) ∧
    (∀ t, A t - Y t = !![0, 0, 0; 0, 0, 0; 0, 0, 1]) ∧
    ∀ t, ‖A t - Y t‖ ≤ √2 * ‖A t - Y t - tangentProjAt (Y t) (A t - Y t)‖ +
      (1 + √2) * ‖A 0 - Y 0‖ := by
  have hA : ∀ t, HasDerivAt (fun t => circleState t + !![0, 0, 0; 0, 0, 0; 0, 0, 1])
      (circleStateDeriv t) t := fun t => (hasDerivAt_circleState t).add_const _
  have hY : ∀ t, HasDerivAt circleState
      (complexObliqueProj (circleState t) (circleStateDeriv t)) t := fun t => by
    rw [complexObliqueProj_of_mem _ _ (circleStateDeriv_mem t)]
    exact hasDerivAt_circleState t
  exact ⟨fun t => circleState t + !![0, 0, 0; 0, 0, 0; 0, 0, 1], circleStateDeriv, circleState,
    fun t => rfl, hA, hY, fun t => add_sub_cancel_left _ _,
    norm_sub_le_of_circleState (φ := id) (fun t => rfl) hA hY⟩

/-! ### The data of the lower bound for oblique projectors of rank `r`, for this method -/

/-- The frame of the first two coordinate vectors, with no frozen mode. -/
def coordFrame : Matrix (Fin 3) (Fin 0 ⊕ Fin 2) ℝ := Matrix.fromCols 0 !![1, 0; 0, 1; 0, 0]

lemma transpose_coordBlock :
    (!![1, 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ)ᵀ = !![1, 0, 0; 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem transpose_coordFrame_mul_self : coordFrameᵀ * coordFrame = 1 := by
  have h2 : (!![1, 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ)ᵀ *
      (!![1, 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ) = 1 := by
    rw [transpose_coordBlock]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  unfold coordFrame
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, ← Matrix.fromBlocks_one]
  exact Matrix.fromBlocks_inj.2 ⟨by ext i j; exact i.elim0, by simp, by simp, h2⟩

lemma blockEmbed_coordFrame (X : Matrix (Fin 2) (Fin 2) ℝ) :
    blockEmbed coordFrame coordFrame X = !![X 0 0, X 0 1, 0; X 1 0, X 1 1, 0; 0, 0, 0] := by
  rw [blockEmbed_apply]
  unfold coordFrame
  rw [Matrix.toCols₂_fromCols, transpose_coordBlock, X.eta_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The states of the turning family for the coordinate frame are the circle. -/
theorem turningState_coordFrame (θ : ℝ) :
    turningState coordFrame coordFrame θ = circleState θ := by
  have h0 : frozenState coordFrame coordFrame = (0 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [frozenState, Subsingleton.elim coordFrame.toCols₁ 0, Matrix.zero_mul]
  rw [turningState, h0, zero_add, blockEmbed_coordFrame]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [involuteState, circleState]

theorem turningNormal_coordFrame (θ : ℝ) :
    turningNormal coordFrame coordFrame θ = circleNormal θ := by
  rw [turningNormal, blockEmbed_coordFrame]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [loopNormal, circleNormal]

lemma norm_circleNormal (θ : ℝ) : ‖circleNormal θ‖ = 1 := by
  rw [← turningNormal_coordFrame,
    norm_turningNormal transpose_coordFrame_mul_self transpose_coordFrame_mul_self]

/-- **A lower bound for the full normal part of the data with one pinned normal component, at
the parameter lengths `2π k`.** For the method
`complexObliqueProj` and the coordinate frame, the data of
`ObliqueProjectorRankLowerBound.exists_data_two_pi_mul_le_norm_sub_of_frames` (the state moves
along the circle, the error starts as `s ε N(θ₀)`, its component along `N` is `s ε` at all times,
and the error at parameter length `2π k` is at least `2π k ε`) have a normal part of the error
with `(2π k - 1 - √2) ε ≤ √2 ‖P⊥(Y) (A - Y)‖` at parameter length `2π k`. -/
theorem exists_data_le_sqrt_two_mul_norm_sub_tangentProjAt {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    ∃ (A A' Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (θ₀ s : ℝ), (s = 1 ∨ s = -1) ∧
      (∀ t, Y t = circleState (θ₀ + s * t)) ∧ (∀ t, HasDerivAt A (A' t) t) ∧
      (∀ t, HasDerivAt Y (complexObliqueProj (Y t) (A' t)) t) ∧
      (∀ t, ⟪circleNormal (θ₀ + s * t), A t - Y t⟫ = s * ε) ∧
      A 0 - Y 0 = (s * ε) • circleNormal θ₀ ∧
      2 * π * k * ε ≤ ‖A (2 * π * k) - Y (2 * π * k)‖ ∧
      (2 * π * k - 1 - √2) * ε ≤ √2 * ‖A (2 * π * k) - Y (2 * π * k) -
        tangentProjAt (Y (2 * π * k)) (A (2 * π * k) - Y (2 * π * k))‖ := by
  have hC : Continuous fun θ => complexObliqueProj (turningState coordFrame coordFrame θ)
      (turningNormal coordFrame coordFrame θ) := by
    simp only [turningState_coordFrame, turningNormal_coordFrame]
    exact continuous_complexObliqueProj_circleNormal
  obtain ⟨A, A', Y, θ₀, s, hs, hY, -, hA, hYd, -, hN, h0, h, -⟩ :=
    exists_data_two_pi_mul_le_norm_sub_of_frames coordFrame coordFrame
      transpose_coordFrame_mul_self transpose_coordFrame_mul_self complexObliqueProj
      (fun θ X hX => complexObliqueProj_of_mem _ X hX) (fun θ X => complexObliqueProj_mem _ X)
      hC hε k
  simp only [turningState_coordFrame] at hY
  simp only [turningNormal_coordFrame] at hN h0
  have hb := norm_sub_le_of_circleState (φ := fun t => θ₀ + s * t) hY hA hYd (2 * π * k)
  have hn : ‖A 0 - Y 0‖ = ε := by
    rw [h0, norm_smul, norm_circleNormal, mul_one, Real.norm_eq_abs, abs_mul]
    rcases hs with rfl | rfl <;> simp [abs_of_nonneg hε]
  rw [hn] at hb
  exact ⟨A, A', Y, θ₀, s, hs, hY, hA, hYd, hN, h0, h, by linarith⟩

end LeanDLRA.ParallelKernelErrorBoundExample
