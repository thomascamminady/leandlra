import LeanDLRA.Tensor.Defs
import LeanDLRA.Analysis.Defs

/-!
# Definitions: tensor-train integrators

The forms of a tensor train and the steps of the tensor-train integrators that are built on the
cores, interfaces and interface projectors of `LeanDLRA.Tensor.Defs`: the mixed canonical and the
bond-centred forms, the core and bond coefficients, the substep projectors and the steps of the
projector-splitting integrator ([LubichOseledetsVandereycken2015]; [WangHu2026a]), the oblique
interface projectors and the oblique tangent projector ([Dektor2025]), and the steps of the
augmented and the midpoint MPS-BUG integrator ([KapasEtAl2026];
[PeterssonHodgesHeilmannGunther2026]). The theorems on these definitions are in the other files
of `LeanDLRA/Tensor/TT/`.

## Main definitions

* `Tensor.ttMix`, `Tensor.ttBond`: the mixed canonical form with the left cores of one tensor
  train and the right cores of another, and the bond-centred tensor train `X_{≤k} S X_{>k}ᵀ`.
* `Tensor.assemble`: the multi-index with given modes before, at and after one core.
* `Tensor.ttCoreCoeff`, `Tensor.ttBondCoeff`: the core and the bond coefficient of a tensor.
* `Tensor.ttKProj`, `Tensor.ttSProj`, `Tensor.ttKSLOp`: the forward and backward substep
  projectors and the signed substep operators of one sweep.
* `Tensor.IsTTKSLDiscreteStep`, `Tensor.IsTTKSLStep`: one step of the fully discrete and of the
  time-continuous TT projector-splitting integrator.
* `Tensor.ttLeftObliqueProj`, `Tensor.ttRightObliqueProj`, `Tensor.ttObliqueTangentProj`: the
  oblique interface projectors and the oblique TT tangent projector.
* `Tensor.IsTTAugGalerkinStep`, `Tensor.IsTTAugLeftSweep`, `Tensor.IsTTAugRightSweep`,
  `Tensor.IsTTAugBUGStep`, `Tensor.IsTTMidpointBUGStep`: the Galerkin step, the augmentation
  sweeps and one step of the augmented MPS-BUG integrator, and the Galerkin part of the midpoint
  MPS-BUG integrator.

## References

* [Dektor2025]
* [KapasEtAl2026]
* [LubichOseledetsVandereycken2015]
* [PeterssonHodgesHeilmannGunther2026]
* [WangHu2026a]
-/

/-! ### Mixed canonical and bond-centred forms -/

section
open scoped Matrix RealInnerProductSpace

namespace LeanDLRA.Tensor
variable {d : ℕ} {ι : Fin d → Type*} {β : ℕ → Type*} [∀ k, Fintype (β k)]

section Canonical

/-- The cores `A i` for `i < k` followed by the cores `B i` for `i ≥ k` (the mixed canonical form
with left-orthogonal `A` and right-orthogonal `B`, [PeterssonHodgesHeilmannGunther2026, Eq. (4.4)]).
-/
def ttMix (A B : TTCores ι β) (k : ℕ) : TTCores ι β := fun i => if i.val < k then A i else B i

/-- The **bond-centred tensor train** ([PeterssonHodgesHeilmannGunther2026, Eq. (4.12)]; the forms
(II) and (IV) of [WangHu2026a, Eq. (3.6)]): `Y⟨k⟩ = X_{≤k} S X_{>k}ᵀ` with left interface of `A`,
bond matrix `S` and right interface of `B`. -/
noncomputable def ttBond (A B : TTCores ι β) (k : ℕ) (S : Matrix (β k) (β k) ℝ) : Tensor ι :=
  WithLp.toLp 2 fun x => ∑ a, ∑ a',
    ttLeft A k (Subtype.restrict (fun i : Fin d => i.val < k) x) a * S a a' *
      ttRight B k (Subtype.restrict (fun i : Fin d => ¬ i.val < k) x) a'

end Canonical

end LeanDLRA.Tensor

end

/-! ### The TT projector-splitting integrator -/

section
open scoped Matrix RealInnerProductSpace
open Set

namespace LeanDLRA.Tensor
variable {d : ℕ} {ι : Fin d → Type*} {β : ℕ → Type*} [∀ k, Fintype (β k)]

section Assemble

/-- The multi-index with first `k` modes `w`, mode `k` equal to `c` and remaining modes `v`. -/
def assemble (k : ℕ) (hk : k < d) (w : ∀ i : {i : Fin d // i.val < k}, ι i) (c : ι ⟨k, hk⟩)
    (v : ∀ i : {i : Fin d // ¬ i.val < k + 1}, ι i) : ∀ i, ι i :=
  merge (fun i : Fin d => i.val < k) w ((suffixSuccEquiv k hk).symm (c, v))

end Assemble

section Coefficients
variable [∀ i, Fintype (ι i)]

/-- The **core coefficient** of a tensor `Z` at core `k` with respect to the left interface of `A`
and the right interface of `B`:
`C̃(α, c, α') = ∑_{w, v} X_{≤k}(w, α) Z(w, c, v) X_{>k+1}(v, α')` ([WangHu2026a, Eqs. (3.7)],
(3.15), (3.23); the core-centred contraction of
[PeterssonHodgesHeilmannGunther2026, Eqs. (4.22)–(4.23)]). -/
noncomputable def ttCoreCoeff (A B : TTCores ι β) (k : ℕ) (hk : k < d) (Z : Tensor ι) :
    β k → ι ⟨k, hk⟩ → β (k + 1) → ℝ :=
  fun a c b => ∑ w, ∑ v, ttLeft A k w a * Z (assemble k hk w c v) * ttRight B (k + 1) v b

/-- The **bond coefficient** `S̃ = X_{≤k}ᵀ Z⟨k⟩ X_{>k}` of a tensor `Z` at bond `k`
([WangHu2026a, Eqs. (3.11), (3.19)]; the bond-centred contraction of
[PeterssonHodgesHeilmannGunther2026, Eq. (4.26)]). -/
noncomputable def ttBondCoeff (A B : TTCores ι β) (k : ℕ) (Z : Tensor ι) :
    Matrix (β k) (β k) ℝ :=
  fun a a' => ∑ w, ∑ v, ttLeft A k w a * Z (merge (fun i : Fin d => i.val < k) w v) *
    ttRight B k v a'

end Coefficients

section Substeps

/-- The **forward substep projector** of core `k`: `P_{≤k} P_{>k+1}` (the paper's
`P_{≤k-1} P_{>k}` for its core `k + 1`; [PeterssonHodgesHeilmannGunther2026, Eq. (4.29)], first
line). -/
noncomputable def ttKProj [∀ i, Fintype (ι i)] (A B : TTCores ι β) (k : ℕ) :
    Tensor ι →L[ℝ] Tensor ι :=
  ttLeftProj A k * ttRightProj B (k + 1)

/-- The **backward substep projector** of bond `k + 1`: `P_{≤k+1} P_{>k+1}`
([PeterssonHodgesHeilmannGunther2026], Eq. (4.29), second line). -/
noncomputable def ttSProj [∀ i, Fintype (ι i)] (A B : TTCores ι β) (k : ℕ) :
    Tensor ι →L[ℝ] Tensor ι :=
  ttLeftProj A (k + 1) * ttRightProj B (k + 1)

variable [∀ i, Fintype (ι i)]

/-- The `j`-th signed substep operator of one sweep: `ttKProj A B (j / 2)` for even `j` and
`-ttSProj A B (j / 2)` for odd `j`. -/
noncomputable def ttKSLOp (A B : TTCores ι β) (j : ℕ) : Tensor ι →L[ℝ] Tensor ι :=
  if j % 2 = 0 then ttKProj A B (j / 2) else -ttSProj A B (j / 2)

end Substeps

section Discrete
variable [∀ i, Fintype (ι i)] [∀ k, DecidableEq (β k)]

/-- **One step of the fully discrete TT projector-splitting scheme** (Wang–Hu, [WangHu2026a],
§3, Steps 1–5, discretize-then-project). Starting from `Y 0` in form (I) (`P_{>1} Y₀ = Y₀`, i.e.
right-orthogonal cores `B i` for `i ≥ 1`), the forward substeps project the result of a one-step
map `G k` (the paper's `G_Δt`, Eq. (3.4)) onto `P_{≤k} P_{>k+1}`, the QR step makes the new left
core `A k` span the new tensor (`cap`, derived from a QR factorization in `capture_of_qr`), and
the backward substeps project the result of `H k` (the paper's `H_Δt`, Eq. (3.5)) onto
`P_{≤k+1} P_{>k+1}`. The result of the step is `Y (2 d - 1)`. -/
structure IsTTKSLDiscreteStep (G H : ℕ → Tensor ι → Tensor ι) (A B : TTCores ι β)
    (Y : ℕ → Tensor ι) : Prop where
  /-- The new left cores (from the QR steps) are left-orthogonal. -/
  leftOrth : ∀ i : Fin d, i.val + 1 < d → IsLeftOrth A i
  /-- The old right cores are right-orthogonal. -/
  rightOrth : ∀ i : Fin d, 0 < i.val → IsRightOrth B i
  /-- The starting tensor is in form (I). -/
  start : ttRightProj B 1 (Y 0) = Y 0
  /-- Forward substep of core `k` (Steps 1, 3, 5). -/
  fwd : ∀ k < d, Y (2 * k + 1) = ttKProj A B k (G k (Y (2 * k)))
  /-- QR step: the new left core `A k` captures the new tensor (Steps 1d, 3d). -/
  cap : ∀ k, k + 1 < d → ttLeftProj A (k + 1) (Y (2 * k + 1)) = Y (2 * k + 1)
  /-- Backward substep of bond `k + 1` (Steps 2, 4). -/
  bwd : ∀ k, k + 1 < d → Y (2 * k + 2) = ttSProj A B k (H k (Y (2 * k + 1)))

end Discrete

section Continuous
variable [∀ i, Fintype (ι i)] [∀ k, DecidableEq (β k)]

/-- **One step of the TT projector-splitting integrator** (Lubich–Oseledets–Vandereycken,
[LubichOseledetsVandereycken2015, §4]; the one-site TDVP sweep,
[PeterssonHodgesHeilmannGunther2026, Eqs. (4.29)–(4.30)]), from `Y₀` in form (I) (right-orthogonal
old cores `B i`, `i ≥ 1`): for `k < d` the forward K-substep `YK k' = P_{≤k} P_{>k+1} F(t, YK k)`,
for `k + 1 < d` the QR step (`kCap`, the new left core `A k` spans `YK k t₁`) and the backward
substep `YS k' = -P_{≤k+1} P_{>k+1} F(t, YS k)`, started from the end values of the previous
substep. The new approximation is `YK (d - 1) t₁`. -/
structure IsTTKSLStep (F : ℝ → Tensor ι → Tensor ι) (A B : TTCores ι β) (t₀ t₁ : ℝ)
    (Y₀ : Tensor ι) (YK YS : ℕ → ℝ → Tensor ι) : Prop where
  leftOrth : ∀ i : Fin d, i.val + 1 < d → IsLeftOrth A i
  rightOrth : ∀ i : Fin d, 0 < i.val → IsRightOrth B i
  start : ttRightProj B 1 Y₀ = Y₀
  kSol : ∀ k < d, ODESolution (fun t x => ttKProj A B k (F t x)) (YK k) t₀ t₁
  kStart₀ : YK 0 t₀ = Y₀
  kCap : ∀ k, k + 1 < d → ttLeftProj A (k + 1) (YK k t₁) = YK k t₁
  sSol : ∀ k, k + 1 < d → ODESolution (fun t x => -ttSProj A B k (F t x)) (YS k) t₀ t₁
  sStart : ∀ k, k + 1 < d → YS k t₀ = YK k t₁
  kStart : ∀ k, k + 1 < d → YK (k + 1) t₀ = YS k t₁

end Continuous

end LeanDLRA.Tensor

end

/-! ### Oblique interface projectors -/

section
open scoped Matrix RealInnerProductSpace

namespace LeanDLRA.Tensor
variable {d : ℕ} {ι : Fin d → Type*} {β : ℕ → Type*} [∀ k, Fintype (β k)]

section Oblique
variable [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ k, DecidableEq (β k)]

/-- The **oblique left interface projector** `P_{≤k} Z = Ten_k(U_{≤k} (X_{≤k}ᵀ U_{≤k})⁻¹ X_{≤k}ᵀ
Z^{⟨k⟩})` of [Dektor2025, Eqs. (22)–(23)], acting on the modes `< k`, with test matrices
`X k = X_{≤k}`; `P_{≤0} = 1` as in the paper. -/
noncomputable def ttLeftObliqueProj (A : TTCores ι β)
    (X : ∀ k : ℕ, Matrix (∀ i : {i : Fin d // i.val < k}, ι i) (β k) ℝ) (k : ℕ) :
    Tensor ι →L[ℝ] Tensor ι :=
  actOn (fun i : Fin d => i.val < k) (if 0 < k then obliqueProj (ttLeft A k) (X k) else 1)

/-- The **oblique right interface projector** `P_{>k} Z = Ten_k(Z^{⟨k⟩} X_{>k} (V_{>k}ᵀ
X_{>k})⁻¹ V_{>k}ᵀ)` of [Dektor2025, Eqs. (22)–(23)], acting on the modes `≥ k` (rows of the
transposed unfolding) through `V_{>k} (X_{>k}ᵀ V_{>k})⁻¹ X_{>k}ᵀ = obliqueProj V_{>k} X_{>k}`,
with test matrices `X k = X_{>k}`; `P_{>k} = 1` for `k ≥ d`. -/
noncomputable def ttRightObliqueProj (B : TTCores ι β)
    (X : ∀ k : ℕ, Matrix (∀ i : {i : Fin d // ¬ i.val < k}, ι i) (β k) ℝ) (k : ℕ) :
    Tensor ι →L[ℝ] Tensor ι :=
  actOn (fun i : Fin d => ¬ i.val < k) (if k < d then obliqueProj (ttRight B k) (X k) else 1)

/-- The **oblique TT tangent projector** of [Dektor2025, Eq. (24)],
`P_Y = ∑_{k=1}^{d} P_{≤k-1} P_{>k} - ∑_{k=1}^{d-1} P_{≤k} P_{>k}`, i.e. the core alternating sum
`ttTangentSum` of the oblique interface projectors. -/
noncomputable def ttObliqueTangentProj (A B : TTCores ι β)
    (Xl : ∀ k : ℕ, Matrix (∀ i : {i : Fin d // i.val < k}, ι i) (β k) ℝ)
    (Xr : ∀ k : ℕ, Matrix (∀ i : {i : Fin d // ¬ i.val < k}, ι i) (β k) ℝ) :
    Tensor ι →L[ℝ] Tensor ι :=
  ttTangentSum (ttLeftObliqueProj A Xl) (ttRightObliqueProj B Xr) d

end Oblique

end LeanDLRA.Tensor

end

/-! ### The augmented and the midpoint MPS-BUG integrator -/

section
open scoped Matrix RealInnerProductSpace
open Set

namespace LeanDLRA.Tensor
variable {d : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)] {β : ℕ → Type*} [∀ k, Fintype (β k)]
  [∀ k, DecidableEq (β k)]

/-- **Galerkin step of the augmented MPS-BUG integrator with truncation**: in the space of tensor
trains with the left interface of the augmented left-orthogonal cores `A` (cores `< j`) and the
right interface of the augmented right-orthogonal cores `B` (cores `≥ k`), `j ≤ k ≤ d`, which
contain the starting value (`augL`, `augR`), the Galerkin equation
`YS' = P̂_{≤j} P̂_{>k} F(t, YS)` from `YS t₀ = P̂_{≤j} P̂_{>k} Y₀` (the old core rotated into the
new bases, [KapasEtAl2026, Fig. 2e]) followed by a truncation `‖Y₁ - YS t₁‖ ≤ ϑ`
([KapasEtAl2026, Eqs. (11)–(12)]). -/
structure IsTTAugGalerkinStep (F : ℝ → Tensor ι → Tensor ι) (ϑ : ℝ) (A B : TTCores ι β)
    (j k : ℕ) (t₀ t₁ : ℝ) (Y₀ : Tensor ι) (YS : ℝ → Tensor ι) (Y₁ : Tensor ι) : Prop where
  le : j ≤ k
  le_d : k ≤ d
  leftOrth : ∀ i : Fin d, i.val < j → IsLeftOrth A i
  rightOrth : ∀ i : Fin d, k ≤ i.val → IsRightOrth B i
  /-- The augmented left interface contains the old state. -/
  augL : ttLeftProj A j Y₀ = Y₀
  /-- The augmented right interface contains the old state. -/
  augR : ttRightProj B k Y₀ = Y₀
  sSol : ODESolution (fun t x => ttLeftProj A j (ttRightProj B k (F t x))) YS t₀ t₁
  sStart : YS t₀ = ttLeftProj A j (ttRightProj B k Y₀)
  trunc : ‖Y₁ - YS t₁‖ ≤ ϑ

/-- **Left augmentation sweep of the MPS-BUG integrator** ([KapasEtAl2026, Eqs. (6)–(10)];
[PeterssonHodgesHeilmannGunther2026, Eq. (5.10)]) over the cores `i < n`: the old state `Y₀` is in
right-orthonormal form (`P_{>1} Y₀ = Y₀` for the right-orthogonal cores `B i`, `i ≥ 1`, after the RQ
sweep (5)), the K-step of core `i` solves `YK i' = P̂_{≤i} P_{>i+1} F(t, YK i)` from the old state
in the new basis, `YK i t₀ = P̂_{≤i} Y₀`, and the augmented QR step makes the new left-orthogonal
core `A i` span both `YK i t₀` and `YK i t₁` (`K̃ = [K(t₀), K(t₁)]`, Eq. (8)). -/
structure IsTTAugLeftSweep (F : ℝ → Tensor ι → Tensor ι) (A B : TTCores ι β) (n : ℕ)
    (t₀ t₁ : ℝ) (Y₀ : Tensor ι) (YK : ℕ → ℝ → Tensor ι) : Prop where
  le_d : n ≤ d
  leftOrth : ∀ i : Fin d, i.val < n → IsLeftOrth A i
  rightOrth : ∀ i : Fin d, 0 < i.val → IsRightOrth B i
  start : ttRightProj B 1 Y₀ = Y₀
  kSol : ∀ i < n, ODESolution (fun t x => ttKProj A B i (F t x)) (YK i) t₀ t₁
  kStart : ∀ i < n, YK i t₀ = ttLeftProj A i Y₀
  capStart : ∀ i < n, ttLeftProj A (i + 1) (YK i t₀) = YK i t₀
  capEnd : ∀ i < n, ttLeftProj A (i + 1) (YK i t₁) = YK i t₁

/-- **Right augmentation sweep of the MPS-BUG integrator** (the mirror image of the left sweep;
[PeterssonHodgesHeilmannGunther2026, Eq. (5.11)]) over the cores `i ≥ m`: the old state is in
left-orthonormal form (left-orthogonal cores `A i`, `i < d - 1`), the K-step of core `i` solves
`YL i' = P_{≤i} P̂_{>i+1} F(t, YL i)` from `P̂_{>i+1} Y₀`, and the new right-orthogonal core `B i`
spans `YL i t₀` and `YL i t₁`. -/
structure IsTTAugRightSweep (F : ℝ → Tensor ι → Tensor ι) (A B : TTCores ι β) (m : ℕ)
    (t₀ t₁ : ℝ) (Y₀ : Tensor ι) (YL : ℕ → ℝ → Tensor ι) : Prop where
  le_d : m ≤ d
  leftOrth : ∀ i : Fin d, i.val + 1 < d → IsLeftOrth A i
  rightOrth : ∀ i : Fin d, m ≤ i.val → IsRightOrth B i
  start : ttLeftProj A (d - 1) Y₀ = Y₀
  lSol : ∀ i, m ≤ i → i < d → ODESolution (fun t x => ttKProj A B i (F t x)) (YL i) t₀ t₁
  lStart : ∀ i, m ≤ i → i < d → YL i t₀ = ttRightProj B (i + 1) Y₀
  capStart : ∀ i, m ≤ i → i < d → ttRightProj B i (YL i t₀) = YL i t₀
  capEnd : ∀ i, m ≤ i → i < d → ttRightProj B i (YL i t₁) = YL i t₁

/-- **One step of the augmented MPS-BUG integrator** ([KapasEtAl2026], §II B, with `m = n`, a
bond-centred Galerkin step; [PeterssonHodgesHeilmannGunther2026, §5.2], with `m = n + 1`, a
site-centred one): a left sweep producing the augmented left cores `Ah` (from the right-orthonormal
form `B` of `Y₀`), a right sweep producing the augmented right cores `Bh` (from the left-orthonormal
form `A` of `Y₀`), the Galerkin step in the augmented bases and a truncation. -/
structure IsTTAugBUGStep (F : ℝ → Tensor ι → Tensor ι) (ϑ : ℝ) (A B Ah Bh : TTCores ι β)
    (n m : ℕ) (t₀ t₁ : ℝ) (Y₀ : Tensor ι) (YK YL : ℕ → ℝ → Tensor ι) (YS : ℝ → Tensor ι)
    (Y₁ : Tensor ι) : Prop where
  left : IsTTAugLeftSweep F Ah B n t₀ t₁ Y₀ YK
  right : IsTTAugRightSweep F A Bh m t₀ t₁ Y₀ YL
  le : n ≤ m
  sSol : ODESolution (fun t x => ttLeftProj Ah n (ttRightProj Bh m (F t x))) YS t₀ t₁
  sStart : YS t₀ = ttLeftProj Ah n (ttRightProj Bh m Y₀)
  trunc : ‖Y₁ - YS t₁‖ ≤ ϑ

/-- **The Galerkin part of the midpoint MPS-BUG integrator** ([KapasEtAl2026], §II C, steps
(iii)–(iv)): the Galerkin step over the full interval from `t₀`, in bases of up to four times the
bond dimension that contain the bases at `t₀` (`augL`, `augR` of the Galerkin step) and the
predictor `Yh` at the midpoint (`midL`, `midR`). In the paper `Yh` is the untruncated augmented
BUG half step (step (i)); it enters here only through the capture conditions, which is all that
the conservation properties use. -/
structure IsTTMidpointBUGStep (F : ℝ → Tensor ι → Tensor ι) (ϑ : ℝ) (A B : TTCores ι β)
    (n m : ℕ) (t₀ t₁ : ℝ) (Y₀ Yh : Tensor ι) (YS : ℝ → Tensor ι) (Y₁ : Tensor ι) : Prop
    extends IsTTAugGalerkinStep F ϑ A B n m t₀ t₁ Y₀ YS Y₁ where
  midL : ttLeftProj A n Yh = Yh
  midR : ttRightProj B m Yh = Yh

end LeanDLRA.Tensor

end
