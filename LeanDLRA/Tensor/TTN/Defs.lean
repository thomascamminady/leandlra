import LeanDLRA.Tensor.Defs
import LeanDLRA.Tensor.Steps

/-!
# Definitions: tree tensor networks

Predicates on the frames of tree tensor network steps (`TTNFrame`, defined in
`LeanDLRA.Tensor.Defs`) that the error analysis of the TTN BUG integrator uses, and the steps of
the TTN integrators on concrete tree tensor networks of a dimension tree: basis frames, their
abstract frames, the fixed-rank, rank-adaptive and parallel TTN BUG steps
([CerutiLubichSulz2023]; [CerutiEtAl2024]), the recursive projector-splitting step
([CerutiLubichWalach2021]) and the prolongation and restriction of a subtree. The theorems on
these definitions are in the other files of `LeanDLRA/Tensor/TTN/`; the abstract steps on frames
(`IsTTNBUGStep`, `IsAugTTNBUGStep`, `IsParTTNBUGStep`, `IsTTNKSLStep`) are in
`LeanDLRA.Tensor.Steps`.

## Main definitions

* `TTNFrame.IsCoRangeCommuting`: at every inner node, the admissible mode operators of every
  child commute with the co-range projector of that child.
* `DimTree.nodeCount`, `DimTree.treeHeight`: the number of nodes and the height of a dimension
  tree; `DimTree.toTreeShape`: its shape without the mode labels.
* `DimTree.BasisFrame`: the old subtree and co-range bases at every inner node of a dimension
  tree; `DimTree.BasisFrame.toTTNFrame`: the abstract frame of their projectors.
* `DimTree.BasisFrame.IsBUGStep`, `DimTree.BasisFrame.IsAugBUGStep`,
  `DimTree.BasisFrame.IsParBUGStep`: one step of the fixed-rank, the rank-adaptive and the
  parallel TTN BUG integrator on concrete tree tensor networks.
* `DimTree.IsProjectorSplittingStep`, `DimTree.IsNondegenerateProjectorSplittingStep`: one step of
  the recursive TTN projector-splitting integrator, and one that is non-degenerate for a
  trajectory.
* `DimTree.prolong`, `DimTree.restrict`: the prolongation from the reduced space of a subtree to
  the full tensor space and the restriction back.

## References

* [CerutiEtAl2024]
* [CerutiLubichSulz2023]
* [CerutiLubichWalach2021]
-/

universe u v

namespace LeanDLRA

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At every inner node of the frame, the admissible mode operators of every child (the class
that contains the new mode projector `P₁ i`) commute with the co-range projector `Q₀ i` of that
child. On tensors the former act on the modes of the subtree and the latter on the other
modes. -/
def TTNFrame.IsCoRangeCommuting : TTNFrame E → Prop
  | .leaf => True
  | .node _ _ Q₀ 𝓛 cs =>
      ∀ i, (∀ M ∈ 𝓛 i, ∀ x, Q₀ i (M x) = M (Q₀ i x)) ∧ (cs i).IsCoRangeCommuting

end LeanDLRA

/-! ### Dimension trees and basis frames; the parallel TTN BUG step -/

section
open Set
open scoped Matrix RealInnerProductSpace

namespace LeanDLRA

namespace DimTree

section Size
variable {κ : Type*}

/-- The number of nodes of a dimension tree, leaves included (`TTNFrame.size`). -/
def nodeCount : DimTree κ → ℕ
  | leaf _ => 1
  | node cs => 1 + ∑ i, (cs i).nodeCount

/-- The height of a dimension tree: `0` for a leaf, `1 + max` of the heights of the subtrees for
an inner node ([CerutiLubichWalach2021], proof of Thm 5.1; `TTNFrame.height`). -/
def treeHeight : DimTree κ → ℕ
  | leaf _ => 0
  | node cs => (Finset.univ.sup fun i => (cs i).treeHeight) + 1

end Size

end DimTree

namespace DimTree
variable {κ : Type u} [DecidableEq κ]

/-- A **basis frame** of a dimension tree `τ`: at every inner node `(τ₁, …, τ_m)` an old subtree
basis `U i` (rows indexed by the modes of `τᵢ`, rank `r i`) and a co-range basis `V i` (rows
indexed by the modes outside `τᵢ`, `s i` columns) for every child, and a basis frame of every
child. These are the matrices `U⁰_{τᵢ}` and `V⁰_{τᵢ}` that the old approximation `Y⁰` determines in
the TTN integrators of [CerutiLubichWalach2021] (§4.2) and [CerutiEtAl2024] (§4.1), prolongated to
the full tensor space. -/
inductive BasisFrame (ι : κ → Type v) : DimTree κ → Type (max u v)
  | leaf (k : κ) : BasisFrame ι (.leaf k)
  | node {m : ℕ} {cs : Fin m → DimTree κ} (r s : Fin m → ℕ)
      (U : ∀ i, Matrix (∀ k : {k // k ∈ (cs i).modes}, ι k) (Fin (r i)) ℝ)
      (V : ∀ i, Matrix (∀ k : {k // k ∉ (cs i).modes}, ι k) (Fin (s i)) ℝ)
      (fs : ∀ i, BasisFrame ι (cs i)) : BasisFrame ι (.node cs)

variable [Fintype κ] {ι : κ → Type v} [∀ k, Fintype (ι k)]

namespace BasisFrame

/-- The **abstract frame** of a basis frame: the subtree projectors `P₀ i = (τᵢ).subtreeProj U i`,
the co-range projectors `Q₀ i = actOn {k ∉ τᵢ} (V i (V i)ᵀ)`, the operators acting on the modes
of `τᵢ` as the admissible class of child `i`, and the abstract frames of the children. -/
noncomputable def toTTNFrame : {τ : DimTree κ} → BasisFrame ι τ → TTNFrame (Tensor ι)
  | _, .leaf _ => .leaf
  | _, .node (m := m) (cs := cs) _ _ U V fs =>
      .node m (fun i => (cs i).subtreeProj (U i))
        (fun i => Tensor.actOn (· ∉ (cs i).modes) (V i * (V i)ᵀ))
        (fun i => Set.range (Tensor.actOn (ι := ι) (· ∈ (cs i).modes)))
        (fun i => (fs i).toTTNFrame)

/-- One step of the **parallel TTN BUG integrator** (Ceruti–Kusch–Lubich–Sulz, [CerutiEtAl2024],
§4, Algorithms 1–4) on concrete tree tensor networks with basis frame `f`, for the field `G` on
the full tensor space, doubly-normal bound `ε` and truncation tolerance `ϑ`, from `(t₀, Y₀)` to
`(t₁, Y₁)`:

* at a **leaf** the exact flow of `G`;
* at an **inner node** the old bases `U i` and co-range bases `V i` have orthonormal columns and
  their projectors `P₀ i`, `Q₀ i` fix `Y₀`; there are new directions `Ũᵢ` with orthonormal columns
  and `U iᵀ Ũᵢ = 0` (projectors `Pa i`), subtree results `K i` computed by the same integrator on
  the children for the `K`-step fields `Q₀ i G` from `Y₀`, captured by the augmented bases
  (`(P₀ i + Pa i) K i = K i`) with doubly-normal component at most `ε`; the core step
  `YC' = (∏ P₀ i) G(t, YC)` in the old bases from `Y₀` (Algorithm 3); the normal component of
  `G(t₀, Y₀)` with respect to the tangent hull is at most `ε`; and `Y₁` is within `ϑ` of the
  augmented tensor `parTuckerBUG P₀ Pa (YC t₁) (t₁ - t₀) (G t₀ Y₀)` (Algorithm 4, blocks
  (4.1)–(4.2), followed by a truncation). -/
def IsParBUGStep : {τ : DimTree κ} → BasisFrame ι τ → (ℝ → Tensor ι → Tensor ι) → ℝ → ℝ → ℝ →
    ℝ → Tensor ι → Tensor ι → Prop
  | _, .leaf _, G, _, _, t₀, t₁, Y₀, Y₁ =>
      ∃ y : ℝ → Tensor ι, ODESolution G y t₀ t₁ ∧ y t₀ = Y₀ ∧ y t₁ = Y₁
  | _, .node (m := m) (cs := cs) _ _ U V fs, G, ε, ϑ, t₀, t₁, Y₀, Y₁ =>
      (∀ i, (U i)ᵀ * U i = 1) ∧ (∀ i, (V i)ᵀ * V i = 1) ∧
      (∀ i, (cs i).subtreeProj (U i) Y₀ = Y₀) ∧
      (∀ i, Tensor.actOn (· ∉ (cs i).modes) (V i * (V i)ᵀ) Y₀ = Y₀) ∧
      ∃ (ra : Fin m → ℕ) (Ua : ∀ i, Matrix (∀ k : {k // k ∈ (cs i).modes}, ι k) (Fin (ra i)) ℝ)
        (K : Fin m → Tensor ι) (YC : ℝ → Tensor ι),
        (∀ i, (Ua i)ᵀ * Ua i = 1) ∧ (∀ i, (U i)ᵀ * Ua i = 0) ∧
        (∀ i, IsParBUGStep (fs i)
          (fun t x => Tensor.actOn (· ∉ (cs i).modes) (V i * (V i)ᵀ) (G t x)) ε ϑ t₀ t₁ Y₀
          (K i)) ∧
        (∀ i, ((cs i).subtreeProj (U i) + (cs i).subtreeProj (Ua i)) (K i) = K i) ∧
        (∀ i, ∀ t ∈ Icc t₀ t₁, ‖(1 - ((cs i).subtreeProj (U i) + (cs i).subtreeProj (Ua i)))
          ((1 - Tensor.actOn (· ∉ (cs i).modes) (V i * (V i)ᵀ)) (G t (K i)))‖ ≤ ε) ∧
        ODESolution (fun t x => modeProd (fun i => (cs i).subtreeProj (U i)) (G t x)) YC t₀ t₁ ∧
        YC t₀ = Y₀ ∧
        ‖G t₀ Y₀ - modeProdLeOne (fun i => (cs i).subtreeProj (U i))
          (fun i => 1 - (cs i).subtreeProj (U i)) (G t₀ Y₀)‖ ≤ ε ∧
        ‖Y₁ - parTuckerBUG (fun i => (cs i).subtreeProj (U i))
          (fun i => (cs i).subtreeProj (Ua i)) (YC t₁) (t₁ - t₀) (G t₀ Y₀)‖ ≤ ϑ

end BasisFrame

end DimTree

end LeanDLRA

end

/-! ### The fixed-rank TTN BUG step -/

section
open Set
open scoped Matrix

namespace LeanDLRA

namespace DimTree
variable {κ : Type u} [DecidableEq κ] [Fintype κ] {ι : κ → Type v} [∀ k, Fintype (ι k)]

namespace BasisFrame

/-- One step of the **fixed-rank TTN BUG integrator** (the rank-adaptive TTN integrator of
Ceruti–Lubich–Sulz, SINUM 2023, without augmentation and truncation) on concrete tree tensor
networks with basis frame `f`, for the field `G` on the full tensor space and doubly-normal bound
`ε`, from `(t₀, Y₀)` to `(t₁, Y₁)`:

* at a **leaf** the exact flow of `G`;
* at an **inner node** the old bases `U i` and co-range bases `V i` have orthonormal columns and
  their projectors `P₀ i`, `Q₀ i` fix `Y₀`; there are new bases `U¹ᵢ` with orthonormal columns and
  the rank `r i` of the old bases (projectors `P₁ i`), subtree results `K i` computed by the same
  integrator on the children for the `K`-step fields `Q₀ i G` from `Y₀`, captured by the new
  bases (`P₁ i (K i) = K i`) with doubly-normal component `(1 - P₁ i) (1 - Q₀ i) G(t, K i)` at
  most `ε` on `[t₀, t₁]`; and `Y₁` is the value at `t₁` of the Galerkin step
  `YS' = (∏ P₁ i) G(t, YS)` in the new bases from `YS t₀ = (∏ P₁ i) Y₀`. -/
def IsBUGStep : {τ : DimTree κ} → BasisFrame ι τ → (ℝ → Tensor ι → Tensor ι) → ℝ → ℝ → ℝ →
    Tensor ι → Tensor ι → Prop
  | _, .leaf _, G, _, t₀, t₁, Y₀, Y₁ =>
      ∃ y : ℝ → Tensor ι, ODESolution G y t₀ t₁ ∧ y t₀ = Y₀ ∧ y t₁ = Y₁
  | _, .node (m := m) (cs := cs) r _ U V fs, G, ε, t₀, t₁, Y₀, Y₁ =>
      (∀ i, (U i)ᵀ * U i = 1) ∧ (∀ i, (V i)ᵀ * V i = 1) ∧
      (∀ i, (cs i).subtreeProj (U i) Y₀ = Y₀) ∧
      (∀ i, Tensor.actOn (· ∉ (cs i).modes) (V i * (V i)ᵀ) Y₀ = Y₀) ∧
      ∃ (U₁ : ∀ i, Matrix (∀ k : {k // k ∈ (cs i).modes}, ι k) (Fin (r i)) ℝ)
        (K : Fin m → Tensor ι) (YS : ℝ → Tensor ι),
        (∀ i, (U₁ i)ᵀ * U₁ i = 1) ∧
        (∀ i, IsBUGStep (fs i)
          (fun t x => Tensor.actOn (· ∉ (cs i).modes) (V i * (V i)ᵀ) (G t x)) ε t₀ t₁ Y₀
          (K i)) ∧
        (∀ i, (cs i).subtreeProj (U₁ i) (K i) = K i) ∧
        (∀ i, ∀ t ∈ Icc t₀ t₁, ‖(1 - (cs i).subtreeProj (U₁ i))
          ((1 - Tensor.actOn (· ∉ (cs i).modes) (V i * (V i)ᵀ)) (G t (K i)))‖ ≤ ε) ∧
        ODESolution (fun t x => modeProd (fun i => (cs i).subtreeProj (U₁ i)) (G t x)) YS t₀ t₁ ∧
        YS t₀ = modeProd (fun i => (cs i).subtreeProj (U₁ i)) Y₀ ∧ YS t₁ = Y₁

end BasisFrame

end DimTree

end LeanDLRA

end

/-! ### The rank-adaptive TTN BUG step -/

section
open Set
open scoped Matrix

namespace LeanDLRA

namespace DimTree
variable {κ : Type u} [DecidableEq κ] [Fintype κ] {ι : κ → Type v} [∀ k, Fintype (ι k)]

namespace BasisFrame

/-- One step of the **rank-adaptive TTN BUG integrator** (Ceruti–Lubich–Sulz, SINUM 2023) on
concrete tree tensor networks with basis frame `f`, for the field `G` on the full tensor space,
doubly-normal bound `ε` and truncation tolerance `ϑ`, from `(t₀, Y₀)` to `(t₁, Y₁)`:

* at a **leaf** the exact flow of `G`;
* at an **inner node** the old bases `U i` and co-range bases `V i` have orthonormal columns and
  their projectors `P₀ i`, `Q₀ i` fix `Y₀`; there are new directions `Ũᵢ` with orthonormal columns
  and `U iᵀ Ũᵢ = 0` (projectors `Pa i`), so that `Ûᵢ = (U i, Ũᵢ)` is the augmented basis with
  projector `P₁ i = P₀ i + Pa i`; subtree results `K i` computed by the same integrator on the
  children for the `K`-step fields `Q₀ i G` from `Y₀`, captured by the augmented bases
  (`P₁ i (K i) = K i`) with doubly-normal component `(1 - P₁ i) (1 - Q₀ i) G(t, K i)` at most `ε`
  on `[t₀, t₁]`; the Galerkin step `YS' = (∏ P₁ i) G(t, YS)` in the augmented bases from
  `YS t₀ = Y₀`; and `‖Y₁ - YS t₁‖ ≤ ϑ`.

The last clause contains every truncation of the Galerkin result `YS t₁` with error at most `ϑ` in
the Frobenius norm: the predicate does not fix a truncation algorithm, and `Y₁ = YS t₁` (no
truncation) satisfies it for every `ϑ ≥ 0`. -/
def IsAugBUGStep : {τ : DimTree κ} → BasisFrame ι τ → (ℝ → Tensor ι → Tensor ι) → ℝ → ℝ → ℝ →
    ℝ → Tensor ι → Tensor ι → Prop
  | _, .leaf _, G, _, _, t₀, t₁, Y₀, Y₁ =>
      ∃ y : ℝ → Tensor ι, ODESolution G y t₀ t₁ ∧ y t₀ = Y₀ ∧ y t₁ = Y₁
  | _, .node (m := m) (cs := cs) _ _ U V fs, G, ε, ϑ, t₀, t₁, Y₀, Y₁ =>
      (∀ i, (U i)ᵀ * U i = 1) ∧ (∀ i, (V i)ᵀ * V i = 1) ∧
      (∀ i, (cs i).subtreeProj (U i) Y₀ = Y₀) ∧
      (∀ i, Tensor.actOn (· ∉ (cs i).modes) (V i * (V i)ᵀ) Y₀ = Y₀) ∧
      ∃ (ra : Fin m → ℕ) (Ua : ∀ i, Matrix (∀ k : {k // k ∈ (cs i).modes}, ι k) (Fin (ra i)) ℝ)
        (K : Fin m → Tensor ι) (YS : ℝ → Tensor ι),
        (∀ i, (Ua i)ᵀ * Ua i = 1) ∧ (∀ i, (U i)ᵀ * Ua i = 0) ∧
        (∀ i, IsAugBUGStep (fs i)
          (fun t x => Tensor.actOn (· ∉ (cs i).modes) (V i * (V i)ᵀ) (G t x)) ε ϑ t₀ t₁ Y₀
          (K i)) ∧
        (∀ i, ((cs i).subtreeProj (U i) + (cs i).subtreeProj (Ua i)) (K i) = K i) ∧
        (∀ i, ∀ t ∈ Icc t₀ t₁, ‖(1 - ((cs i).subtreeProj (U i) + (cs i).subtreeProj (Ua i)))
          ((1 - Tensor.actOn (· ∉ (cs i).modes) (V i * (V i)ᵀ)) (G t (K i)))‖ ≤ ε) ∧
        ODESolution (fun t x => modeProd
          (fun i => (cs i).subtreeProj (U i) + (cs i).subtreeProj (Ua i)) (G t x)) YS t₀ t₁ ∧
        YS t₀ = Y₀ ∧ ‖Y₁ - YS t₁‖ ≤ ϑ

end BasisFrame

end DimTree

end LeanDLRA

end

/-! ### The shape of a dimension tree -/

section
open scoped Matrix RealInnerProductSpace

namespace LeanDLRA

namespace DimTree

/-- The shape of a dimension tree, forgetting the mode labels of the leaves (bridge to the
`TreeShape` of the abstract TTN projector-splitting integrator). -/
def toTreeShape {κ : Type*} : DimTree κ → TreeShape
  | leaf _ => .leaf
  | @node _ m cs => .node m fun i => (cs i).toTreeShape

end DimTree

end LeanDLRA

end

/-! ### The recursive TTN projector-splitting step -/

section
open Set
open scoped Matrix RealInnerProductSpace

namespace LeanDLRA

namespace DimTree
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ k, Fintype (ι k)]

/-- One step of the **recursive TTN projector-splitting integrator** (Ceruti–Lubich–Walach,
[CerutiLubichWalach2021], Algorithms 4–6) on concrete tree tensor networks of the dimension tree
`τ`, for the field `F` on the full tensor space, from `(t₀, Y₀)` to `(t₁, Y₁)` with doubly-normal
bound `ε`:

* at a **leaf** the step is the exact flow of `F` (Algorithm 5: the leaf matrix differential
  equation is solved exactly);
* at an **inner node** `τ = (τ₁, …, τ_m)` there are new subtree bases `U¹ᵢ` and co-range bases
  `V⁰ᵢ` with orthonormal columns such that, with the subtree projectors
  `P₁ i = (τᵢ).subtreeProj U¹ᵢ` and the co-range projectors `Q₀ i = actOn {k ∉ τᵢ} (V⁰ᵢ V⁰ᵢᵀ)`,
  the nested Tucker projector-splitting conditions hold (`IsTuckerKSLStep`: `Q₀ i` fixes the
  state `X i` before mode `i`, `P₁ i` captures the `K`-value `K i`, the backward `S`-step and the
  final core step `Ψ_τ`), and every `K`-value is computed by the same integrator on the subtree
  `τᵢ` for the `K`-step field `kslModeField Q₀ P₁ F i` from `X i` (the prolongated reduced problem
  of Definition 4.2; see the module docstring). The result is `Y₁ = YC t₁`. -/
def IsProjectorSplittingStep : DimTree κ → (ℝ → Tensor ι → Tensor ι) → ℝ → ℝ → ℝ →
    Tensor ι → Tensor ι → Prop
  | .leaf _, F, _, t₀, t₁, Y₀, Y₁ =>
      ∃ y : ℝ → Tensor ι, ODESolution F y t₀ t₁ ∧ y t₀ = Y₀ ∧ y t₁ = Y₁
  | .node (m := m) cs, F, ε, t₀, t₁, Y₀, Y₁ =>
      ∃ (r s : Fin m → ℕ) (U₁ : ∀ i, Matrix (∀ k : {k // k ∈ (cs i).modes}, ι k) (Fin (r i)) ℝ)
        (V₀ : ∀ i, Matrix (∀ k : {k // k ∉ (cs i).modes}, ι k) (Fin (s i)) ℝ)
        (X : Fin (m + 1) → Tensor ι) (K : Fin m → Tensor ι) (YS : Fin m → ℝ → Tensor ι)
        (YC : ℝ → Tensor ι),
        (∀ i, (U₁ i)ᵀ * U₁ i = 1) ∧ (∀ i, (V₀ i)ᵀ * V₀ i = 1) ∧
        IsTuckerKSLStep F ε (fun i => Tensor.actOn (· ∉ (cs i).modes) (V₀ i * (V₀ i)ᵀ))
          (fun i => (cs i).subtreeProj (U₁ i)) t₀ t₁ Y₀ X K YS YC ∧
        (∀ i, IsProjectorSplittingStep (cs i)
          (kslModeField (fun i => Tensor.actOn (· ∉ (cs i).modes) (V₀ i * (V₀ i)ᵀ))
            (fun i => (cs i).subtreeProj (U₁ i)) F i) ε t₀ t₁ (X i.castSucc) (K i)) ∧
        YC t₁ = Y₁

end DimTree

end LeanDLRA

end

/-! ### Non-degenerate TTN projector-splitting steps -/

section
open Set
open scoped Matrix RealInnerProductSpace

namespace LeanDLRA

namespace DimTree
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ k, Fintype (ι k)]

/-- A step of the **recursive TTN projector-splitting integrator** (`IsProjectorSplittingStep`)
from `(t₀, Y₀)` to `(t₁, Y₁)` that is **non-degenerate for the trajectory `A`** (arXiv
2002.11392, condition (5.2), abstract form): at every inner node `(τ₁, …, τ_m)` with co-range
projectors `Q₀ i` and new subtree projectors `P₁ i`, the target `A(t₁)` is recoverable from
`Q₀ i A(t₁)` modulo the operators acting on the modes of `τᵢ` (`Exactness.IsRecoverable`), and
the step of child `i` is non-degenerate for the restricted target
`t ↦ X i + Q₀ i P₁ 0 ⋯ P₁ (i-1) (A(t) - A(t₀))`. -/
def IsNondegenerateProjectorSplittingStep : DimTree κ → (ℝ → Tensor ι) →
    (ℝ → Tensor ι → Tensor ι) → ℝ → ℝ → ℝ → Tensor ι → Tensor ι → Prop
  | .leaf _, _, F, _, t₀, t₁, Y₀, Y₁ =>
      ∃ y : ℝ → Tensor ι, ODESolution F y t₀ t₁ ∧ y t₀ = Y₀ ∧ y t₁ = Y₁
  | .node (m := m) cs, A, F, ε, t₀, t₁, Y₀, Y₁ =>
      ∃ (r s : Fin m → ℕ) (U₁ : ∀ i, Matrix (∀ k : {k // k ∈ (cs i).modes}, ι k) (Fin (r i)) ℝ)
        (V₀ : ∀ i, Matrix (∀ k : {k // k ∉ (cs i).modes}, ι k) (Fin (s i)) ℝ)
        (X : Fin (m + 1) → Tensor ι) (K : Fin m → Tensor ι) (YS : Fin m → ℝ → Tensor ι)
        (YC : ℝ → Tensor ι),
        (∀ i, (U₁ i)ᵀ * U₁ i = 1) ∧ (∀ i, (V₀ i)ᵀ * V₀ i = 1) ∧
        IsTuckerKSLStep F ε (fun i => Tensor.actOn (· ∉ (cs i).modes) (V₀ i * (V₀ i)ᵀ))
          (fun i => (cs i).subtreeProj (U₁ i)) t₀ t₁ Y₀ X K YS YC ∧
        (∀ i, Exactness.IsRecoverable (Set.range (Tensor.actOn (ι := ι) (· ∈ (cs i).modes)))
          (Tensor.actOn (· ∉ (cs i).modes) (V₀ i * (V₀ i)ᵀ)) (A t₁)) ∧
        (∀ i, IsNondegenerateProjectorSplittingStep (cs i)
          (fun t => X i.castSucc + (Tensor.actOn (· ∉ (cs i).modes) (V₀ i * (V₀ i)ᵀ) *
            modePrefix (fun i => (cs i).subtreeProj (U₁ i)) (i : ℕ)) (A t - A t₀))
          (kslModeField (fun i => Tensor.actOn (· ∉ (cs i).modes) (V₀ i * (V₀ i)ᵀ))
            (fun i => (cs i).subtreeProj (U₁ i)) F i) ε t₀ t₁ (X i.castSucc) (K i)) ∧
        YC t₁ = Y₁

end DimTree

end LeanDLRA

end

/-! ### Prolongation and restriction of a subtree -/

section
open Set
open scoped Matrix RealInnerProductSpace

namespace LeanDLRA

namespace DimTree
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ k, Fintype (ι k)]
  {s : Type*} [Fintype s]

/-- The **prolongation** `π(Y) = Tenᵢ((V Mat₀(Y))ᵀ)` ([CerutiLubichWalach2021], (4.6)) from the
reduced space of the subtree `τ` (root index `a : s`, then the modes of `τ`) to the full tensor
space: `(π Y)(x) = ∑ₐ V(x_{∉τ}, a) Y(a, x_τ)`. -/
noncomputable def prolong (τ : DimTree κ) (V : Matrix (∀ k : {k // k ∉ τ.modes}, ι k) s ℝ) :
    EuclideanSpace ℝ (s × ∀ k : {k // k ∈ τ.modes}, ι k) →L[ℝ] Tensor ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => WithLp.toLp 2 fun x =>
        ∑ a, V (Subtype.restrict (· ∉ τ.modes) x) a * Y (a, Subtype.restrict (· ∈ τ.modes) x)
      map_add' := fun Y Z => by
        ext x; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c Y => by
        ext x; simp [Finset.mul_sum, mul_left_comm] }

/-- The **restriction** `π†(Z) = Ten₀((Matᵢ(Z) V)ᵀ)` ([CerutiLubichWalach2021], (4.7)) from the full
tensor space to the reduced space of the subtree `τ`:
`(π† Z)(a, y) = ∑_z V(z, a) Z(y, z)`, where `(y, z)` is the multi-index with `τ`-part `y`. -/
noncomputable def restrict (τ : DimTree κ) (V : Matrix (∀ k : {k // k ∉ τ.modes}, ι k) s ℝ) :
    Tensor ι →L[ℝ] EuclideanSpace ℝ (s × ∀ k : {k // k ∈ τ.modes}, ι k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => WithLp.toLp 2 fun ay =>
        ∑ z, V z ay.1 * Z (Tensor.merge (· ∈ τ.modes) ay.2 z)
      map_add' := fun Y Z => by
        ext x; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c Y => by
        ext x; simp [Finset.mul_sum, mul_left_comm] }

end DimTree

end LeanDLRA

end
