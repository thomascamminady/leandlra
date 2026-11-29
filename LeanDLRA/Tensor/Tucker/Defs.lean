import LeanDLRA.Tensor.Unfolding
import LeanDLRA.Integrators.TuckerBUG

/-!
# Definitions: Tucker tensors

The multilinear rank of a tensor and the Tucker BUG step as a relation between tensors
([CerutiLubich2022, §5]; theorems in `LeanDLRA/Tensor/Tucker/BUGStep.lean`), and the tangent
vectors, tangent space and tangent projector of a constrained Tucker manifold
([BachmayrEisenmannUschmajew2025, Sec. 4.1]; theorems in `LeanDLRA/Tensor/Tucker/Tangent.lean`),
in the vocabulary of `LeanDLRA.Tensor.Defs`: mode projectors `modeProj`, co-range projectors
`actOn (· ≠ k) (W Wᵀ)` and multilinear products `tucker`.

## Main definitions

* `Tensor.ModeRankLE r Y`: for every mode `i` there is a basis with `r i` orthonormal columns
  whose mode projector fixes `Y` (multilinear rank at most `r`, without unfoldings).
* `TuckerBUG.stepRel F r`: the Tucker BUG step with multilinear rank `r`.
* `TuckerBUG.normalTriples r`: the triples (new mode projector, old co-range projector, tensor)
  at which the step evaluates the normal part of the field.
* `Tensor.compEquiv μ`, `Tensor.coRangeCoeff`: the column index of the co-range unfolding
  `unfold (· ≠ μ)` and the coefficient matrix of a co-range map.
* `Tensor.tuckerCLM U`: the multilinear product `C ↦ C ×ₖ Uₖ` as a continuous linear map.
* `Tensor.tuckerTangentGen U C PC`, `Tensor.tuckerTangentSpace U C PC`: the tangent vectors
  `Ċ ×ₖ Uₖ + ∑ₖ C ×ₖ U̇ₖ ×_{j ≠ k} Uⱼ` and their span.
* `Tensor.tuckerTangentProj U PC W`: the tangent projector of
  [BachmayrEisenmannUschmajew2025, Prop. 4.2].

## References

* [BachmayrEisenmannUschmajew2025]
* [CerutiLubich2022]
-/

/-! ### Multilinear rank and the Tucker BUG step relation -/

section
open Set
open scoped Matrix

namespace LeanDLRA

namespace Tensor
variable {d : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)]

section ModeRank

/-- **Multilinear rank at most `r`**, without unfoldings: for every mode `i` there is a matrix
with `r i` orthonormal columns whose mode-`i` projector fixes `Y`. -/
def ModeRankLE (r : Fin d → ℕ) (Y : Tensor ι) : Prop :=
  ∀ i, ∃ U : Matrix (ι i) (Fin (r i)) ℝ, Uᵀ * U = 1 ∧ modeProj i U Y = Y

end ModeRank

end Tensor

namespace TuckerBUG
open Tensor
variable {d : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)]

section Rel

/-- **The Tucker BUG step with multilinear rank `r`, as a relation between tensors**
([CerutiLubich2022, §5.1]). `stepRel F r t₀ t₁ Y₀ Y₁` holds if there are co-range bases `V₀ i`
with `r i` orthonormal columns whose projectors fix `Y₀`, mode bases `U₁ i` with `r i`
orthonormal columns, K-step trajectories `YK i` (solutions of `Ẏ = Q₀ i F(t, Y)` from `Y₀`, with
`Q₀ i = actOn (· ≠ i) (V₀ i V₀ iᵀ)`) whose results are fixed by the new mode projectors
`modeProj i (U₁ i)`, and a Galerkin trajectory `YS` (a solution of `Ẏ = Π F(t, Y)` from `Π Y₀`,
with `Π` the product of the new mode projectors) with `Y₁ = YS t₁`. -/
def stepRel (F : ℝ → Tensor ι → Tensor ι) (r : Fin d → ℕ) : StepRel (Tensor ι) :=
  fun t₀ t₁ Y₀ Y₁ =>
    ∃ (V₀ : ∀ i, Matrix (∀ k : {k : Fin d // k ≠ i}, ι k) (Fin (r i)) ℝ)
      (U₁ : ∀ i, Matrix (ι i) (Fin (r i)) ℝ) (YK : Fin d → ℝ → Tensor ι) (YS : ℝ → Tensor ι),
      (∀ i, (V₀ i)ᵀ * V₀ i = 1) ∧ (∀ i, actOn (· ≠ i) (V₀ i * (V₀ i)ᵀ) Y₀ = Y₀) ∧
      (∀ i, (U₁ i)ᵀ * U₁ i = 1) ∧
      (∀ i, ODESolution (fun t x => actOn (· ≠ i) (V₀ i * (V₀ i)ᵀ) (F t x)) (YK i) t₀ t₁) ∧
      (∀ i, YK i t₀ = Y₀) ∧ (∀ i, modeProj i (U₁ i) (YK i t₁) = YK i t₁) ∧
      ODESolution (fun t x => modeProd (fun i => modeProj i (U₁ i)) (F t x)) YS t₀ t₁ ∧
      YS t₀ = modeProd (fun i => modeProj i (U₁ i)) Y₀ ∧ Y₁ = YS t₁

/-- The triples (new mode projector, old co-range projector, tensor) at which the Tucker BUG step
evaluates the normal part of the field: for some mode `i`, `U` with `r i` orthonormal columns,
`V` with `r i` orthonormal columns indexed by the multi-indices of the other modes, and a tensor
fixed by both projectors. -/
def normalTriples (r : Fin d → ℕ) :
    Set ((Tensor ι →L[ℝ] Tensor ι) × (Tensor ι →L[ℝ] Tensor ι) × Tensor ι) :=
  {T | ∃ (i : Fin d) (U : Matrix (ι i) (Fin (r i)) ℝ)
    (V : Matrix (∀ k : {k : Fin d // k ≠ i}, ι k) (Fin (r i)) ℝ) (Y : Tensor ι),
    Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ modeProj i U Y = Y ∧ actOn (· ≠ i) (V * Vᵀ) Y = Y ∧
      T = (modeProj i U, actOn (· ≠ i) (V * Vᵀ), Y)}

end Rel

end TuckerBUG

end LeanDLRA

end

/-! ### Tangent spaces and tangent projectors of Tucker tensors -/

section
open scoped Matrix RealInnerProductSpace

namespace LeanDLRA.Tensor

section CoRange
variable {d : ℕ} {ι : Fin d → Type*} [∀ k, Fintype (ι k)]

/-- The multi-indices of the complement of the complement of mode `μ` are the indices of mode
`μ` (the column index set of the co-range unfolding `unfold (· ≠ μ)`). -/
def compEquiv (μ : Fin d) : (∀ j : {j : Fin d // ¬ j ≠ μ}, ι j) ≃ ι μ where
  toFun z := z ⟨μ, not_not.2 rfl⟩
  invFun c j := cast (congrArg ι (not_not.1 j.2).symm) c
  left_inv z := by
    funext ⟨j, hj⟩
    obtain rfl := not_not.1 hj
    rfl
  right_inv _ := rfl

end CoRange

section Tangent
variable {d : ℕ} {ι r : Fin d → Type*} [∀ k, Fintype (ι k)] [∀ k, Fintype (r k)]

/-- The multilinear product `C ↦ C ×ₖ Uₖ` as a continuous linear map. -/
noncomputable def tuckerCLM (U : ∀ k, Matrix (ι k) (r k) ℝ) : Tensor r →L[ℝ] Tensor ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun C => tucker C U
      map_add' := fun C D => by
        ext x; simp [tucker_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c C => by
        ext x; simp [tucker_apply, Finset.mul_sum, mul_left_comm] }

variable (U : ∀ k, Matrix (ι k) (r k) ℝ) (C : Tensor r) (PC : Tensor r →L[ℝ] Tensor r)

/-- The tangent vectors (4.5) of Bachmayr–Eisenmann–Uschmajew
([BachmayrEisenmannUschmajew2025, Thm. 4.1](iii)) at `X = C ×ₖ Uₖ`:
`Ċ ×ₖ Uₖ + ∑ₖ C ×ₖ U̇ₖ ×_{j ≠ k} Uⱼ` with `Ċ` in the tangent space `{Ċ | P_C Ċ = Ċ}` of the core
manifold and `Uₖᵀ U̇ₖ = 0`. -/
def tuckerTangentGen : Set (Tensor ι) :=
  {ξ | ∃ Cdot : Tensor r, PC Cdot = Cdot ∧ ∃ Udot : ∀ k, Matrix (ι k) (r k) ℝ,
    (∀ k, (U k)ᵀ * Udot k = 0) ∧
      ξ = tucker Cdot U + ∑ k, tucker C (Function.update U k (Udot k))}

/-- The **tangent space** `T_X ℳ` at `X = C ×ₖ Uₖ` of a constrained Tucker manifold whose core
manifold has the tangent projector `P_C` ([BachmayrEisenmannUschmajew2025, Thm. 4.1](iii)): the span
of the tangent vectors (4.5) (`tuckerTangentGen`; they already form a subspace when `P_C` is
linear). -/
noncomputable def tuckerTangentSpace : Submodule ℝ (Tensor ι) :=
  Submodule.span ℝ (tuckerTangentGen U C PC)

/-- The **tangent projector** (4.7)–(4.9) of [BachmayrEisenmannUschmajew2025, Prop. 4.2]:
`P_X = P_X⁰ + ∑ₖ P_Xᵏ` with `P_X⁰ Z = P_C(Z ×ₖ Uₖᵀ) ×ₖ Uₖ` and
`P_Xᵏ = (I - P_{Uₖ}) ∘ Q_k`, where `Q_k = actOn {j ≠ k} (W_k W_kᵀ)` is the co-range projector of
the `k`-th matricization (`W_k` an orthonormal basis of the space `Vᵏ` spanned by the rows of
`Mat_k(X)`); in matricized form `Mat_k(P_Xᵏ Z) = (I - P_{Uᵏ}) Mat_k(Z) P_{Vᵏ}` (4.8). -/
noncomputable def tuckerTangentProj {s : Fin d → Type*} [∀ k, Fintype (s k)]
    (W : ∀ k, Matrix (∀ j : {j : Fin d // j ≠ k}, ι j) (s k) ℝ) : Tensor ι →L[ℝ] Tensor ι :=
  (tuckerCLM U).comp (PC.comp (tuckerCLM fun k => (U k)ᵀ)) +
    ∑ k, (1 - modeProj k (U k)) * actOn (· ≠ k) (W k * (W k)ᵀ)

variable {U C PC}
variable [∀ k, DecidableEq (r k)]

/-- The coefficient matrix of a co-range map `actOn (· ≠ μ) (Mat_{≠μ}(X) M)` applied to `Z`
(`actOn_unfold_mul`). -/
def coRangeCoeff (μ : Fin d) (M : Matrix (∀ j : {j : Fin d // ¬ j ≠ μ}, ι j)
    (∀ j : {j : Fin d // j ≠ μ}, ι j) ℝ) (Z : Tensor ι) : Matrix (ι μ) (ι μ) ℝ :=
  Matrix.of fun a c => ∑ z, M ((compEquiv μ).symm c) z * Z (merge (· ≠ μ) z ((compEquiv μ).symm a))

end Tangent

end LeanDLRA.Tensor

end
