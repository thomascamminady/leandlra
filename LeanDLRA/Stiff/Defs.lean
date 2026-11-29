import LeanDLRA.Integrators.Defs
import LeanDLRA.LinearAlgebra.Frobenius.Defs
import LeanDLRA.Integrators.TuckerBUG

/-!
# Implicit low-rank integrators: definitions

The step of the fixed-rank basis-update & Galerkin (BUG) integrator with backward Euler substeps
for matrices, at the level of the factors (`MatrixImplicitBUG.IsStep`), and its step relation
(`MatrixImplicitBUG.stepRel`). The theorems about them are in
`LeanDLRA/Stiff/ImplicitBUGStep.lean` (locality, local error, existence of a step) and
`LeanDLRA/Stiff/ImplicitBUGRun.lean` (runs and their error bound). The error analysis at the
level of orthogonal projectors is in `LeanDLRA/Stiff/ImplicitBUG.lean`.

The second part of the file holds the definitions of that analysis and of the stiff coupling
analysis: the implicit BUG steps in projector form and for the factors of a matrix (theorems in
`LeanDLRA/Stiff/ImplicitBUG.lean`), the bounds of `LeanDLRA/Stiff/CouplingLocalError.lean`, and
the operators of the stage equations whose solvability `LeanDLRA/Stiff/ImplicitSolvability.lean`
proves.

## Main definitions

* `MatrixImplicitBUG.IsStep F t₀ t₁ U₀ S₀ V₀ K₁ L₁ U₁ V₁ S₁`: one step from `U₀ S₀ V₀ᵀ` to
  `U₁ S₁ V₁ᵀ`: backward Euler K-, L- and S-steps whose solutions are the limits of the
  fixed-point iterations from the start values, and new bases that contain the results of the
  K- and L-step.
* `MatrixImplicitBUG.stepRel F r`: the step relation of the rank-`r` integrator.
* `IsImplicitBUGStep`, `IsImplicitTuckerBUGStep`: one step of the implicit BUG integrator and of
  its Tucker version in projector form, with the bounds `implicitCaptureBound` and
  `implicitLocalBound` of their error analysis.
* `IsMatrixImplicitBUGStep`: one step of the implicit BUG integrator for the factors of a matrix,
  with Sylvester equations as K- and L-steps.
* `stiffDrift`, `stiffCapture`, `stiffCaptureConst`: the capture bound of a K-step for a field
  with a stiff one-sided Lipschitz part.
* `implicitOp`, `sylvesterOp`: the operators `x ↦ x - h P (T x)` and `K ↦ A K + K M` of linear
  stage equations; `zeroBallRetract`, the radial retraction onto a ball; `mmObjective`, the
  objective of a minimising-movement step.

## Implementation notes

The stage equations of a backward Euler step can have several solutions. For a field that is
Lipschitz and bounded only near a reference solution, a solution far away from the start value
carries no information. The step therefore asks for the solution that the fixed-point iteration
`K ↦ U₀ S₀ + h F(t₁, K V₀ᵀ) V₀` reaches from `U₀ S₀`, and likewise for the L- and S-step. For a
field that is Lipschitz with constant `L` on the whole space and `h L < 1` the iteration is a
contraction, and its limit is the only solution of the stage equation
(`MatrixImplicitBUG.IsStep.of_lipschitz`): the condition then asks nothing beyond the equations.
The stage equations are stated explicitly as well, so that no continuity of the field is needed
to use them.

## References

* [CerutiLubich2022] for the fixed-rank BUG integrator; backward Euler substeps as in the
  BE-BUG integrator of arXiv 2610.18419, Algorithm 3.1.
-/

open Filter Topology
open scoped Matrix LeanDLRA.Frobenius

namespace LeanDLRA

namespace MatrixImplicitBUG

variable {m n : Type*} [Fintype m] [Fintype n] {r : ℕ}

/-- **One step of the fixed-rank BUG integrator with backward Euler substeps, at the level of
the factors.** The start value is `Y₀ = U₀ S₀ V₀ᵀ` with orthonormal `U₀`, `V₀`, the step size is
`h = t₁ - t₀`, and the field is evaluated at the end time `t₁`.

* K-step: `K₁ = U₀ S₀ + h F(t₁, K₁ V₀ᵀ) V₀`, and `K₁` is the limit of the fixed-point iteration
  of this equation started at `U₀ S₀`.
* L-step: `L₁ = V₀ S₀ᵀ + h F(t₁, U₀ L₁ᵀ)ᵀ U₀`, and `L₁` is the limit of the fixed-point iteration
  started at `V₀ S₀ᵀ`.
* New bases: `U₁`, `V₁` have orthonormal columns, the range of `U₁` contains the columns of `K₁`
  and the range of `V₁` those of `L₁` (QR steps).
* S-step (Galerkin): `S₁ = U₁ᵀ (Y₀ + h F(t₁, U₁ S₁ V₁ᵀ)) V₁`, and `S₁` is the limit of the
  fixed-point iteration started at `U₁ᵀ U₀ S₀ V₀ᵀ V₁`.

The result of the step is `U₁ S₁ V₁ᵀ`. The predicate contains the algorithm only; the bounds of
the error analysis are hypotheses of the theorems. -/
structure IsStep (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (t₀ t₁ : ℝ) (U₀ : Matrix m (Fin r) ℝ)
    (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ : Matrix n (Fin r) ℝ) (K₁ : Matrix m (Fin r) ℝ)
    (L₁ : Matrix n (Fin r) ℝ) (U₁ : Matrix m (Fin r) ℝ) (V₁ : Matrix n (Fin r) ℝ)
    (S₁ : Matrix (Fin r) (Fin r) ℝ) : Prop where
  /-- The old column basis is orthonormal. -/
  orthU₀ : U₀ᵀ * U₀ = 1
  /-- The old row basis is orthonormal. -/
  orthV₀ : V₀ᵀ * V₀ = 1
  /-- Backward Euler K-step. -/
  kStep : K₁ = U₀ * S₀ + (t₁ - t₀) • (F t₁ (K₁ * V₀ᵀ) * V₀)
  /-- The K-stage is the limit of the fixed-point iteration started at `U₀ S₀`. -/
  kIter : Tendsto (fun j => (fun K => U₀ * S₀ + (t₁ - t₀) • (F t₁ (K * V₀ᵀ) * V₀))^[j]
    (U₀ * S₀)) atTop (𝓝 K₁)
  /-- Backward Euler L-step. -/
  lStep : L₁ = V₀ * S₀ᵀ + (t₁ - t₀) • ((F t₁ (U₀ * L₁ᵀ))ᵀ * U₀)
  /-- The L-stage is the limit of the fixed-point iteration started at `V₀ S₀ᵀ`. -/
  lIter : Tendsto (fun j => (fun L => V₀ * S₀ᵀ + (t₁ - t₀) • ((F t₁ (U₀ * Lᵀ))ᵀ * U₀))^[j]
    (V₀ * S₀ᵀ)) atTop (𝓝 L₁)
  /-- The new column basis is orthonormal. -/
  orthU₁ : U₁ᵀ * U₁ = 1
  /-- The range of the new column basis contains the columns of `K₁`. -/
  kCap : U₁ * U₁ᵀ * K₁ = K₁
  /-- The new row basis is orthonormal. -/
  orthV₁ : V₁ᵀ * V₁ = 1
  /-- The range of the new row basis contains the columns of `L₁`. -/
  lCap : V₁ * V₁ᵀ * L₁ = L₁
  /-- Backward Euler Galerkin S-step. -/
  sStep : S₁ = U₁ᵀ * (U₀ * S₀ * V₀ᵀ + (t₁ - t₀) • F t₁ (U₁ * S₁ * V₁ᵀ)) * V₁
  /-- The S-stage is the limit of the fixed-point iteration started at `U₁ᵀ U₀ S₀ V₀ᵀ V₁`. -/
  sIter : Tendsto (fun j => (fun S => U₁ᵀ * (U₀ * S₀ * V₀ᵀ + (t₁ - t₀) •
    F t₁ (U₁ * S * V₁ᵀ)) * V₁)^[j] (U₁ᵀ * U₀ * S₀ * (V₀ᵀ * V₁))) atTop (𝓝 S₁)

/-- **The step relation of the rank-`r` BUG integrator with backward Euler substeps.**
`stepRel F r t₀ t₁ Y₀ Y₁` holds if `Y₀ = U₀ S₀ V₀ᵀ` for some factors with orthonormal `U₀`, `V₀`
and `Y₁ = U₁ S₁ V₁ᵀ` is the result of a step (`MatrixImplicitBUG.IsStep`) over `[t₀, t₁]`
started from these factors. The relation contains no constants of the error analysis. -/
def stepRel (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (r : ℕ) : StepRel (Matrix m n ℝ) :=
  fun t₀ t₁ Y₀ Y₁ =>
    ∃ (U₀ : Matrix m (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ : Matrix n (Fin r) ℝ)
      (K₁ : Matrix m (Fin r) ℝ) (L₁ : Matrix n (Fin r) ℝ) (U₁ : Matrix m (Fin r) ℝ)
      (V₁ : Matrix n (Fin r) ℝ) (S₁ : Matrix (Fin r) (Fin r) ℝ),
      Y₀ = U₀ * S₀ * V₀ᵀ ∧ IsStep F t₀ t₁ U₀ S₀ V₀ K₁ L₁ U₁ V₁ S₁ ∧ Y₁ = U₁ * S₁ * V₁ᵀ

end MatrixImplicitBUG

end LeanDLRA

/-! ### Bounds of the stiff coupling analysis -/

section
open Set
open scoped RealInnerProductSpace

namespace LeanDLRA
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bound for the part of `A(t₁) - YK(t₁)` inside the range of the frozen projector:
`(κ + L_G) B₁ h² max(1, e^{ℓ h})`. -/
noncomputable def stiffDrift (ℓ LG κ B₁ h : ℝ) : ℝ :=
  (κ + LG) * (h * B₁) * h * max 1 (Real.exp (ℓ * h))

/-- The capture bound of the stiff K-step lemma `stiff_kstep_capture`. -/
noncomputable def stiffCapture (ℓ LG κ B₁ B₂ ε h : ℝ) : ℝ :=
  stiffDrift ℓ LG κ B₁ h
    + h * (ε + 2 * h * B₂ + (κ + LG) * stiffDrift ℓ LG κ B₁ h + (κ + 2 * LG) * h * B₁)

/-- The constant of the `h²` term of the capture bound. It contains the one-sided Lipschitz
constant `ℓ`, the Lipschitz constant `L_G` of the nonstiff part, the coupling number `κ` and the
bounds `B₁`, `B₂` along the exact solution, and no norm of the stiff operator. -/
noncomputable def stiffCaptureConst (ℓ LG κ B₁ B₂ h : ℝ) : ℝ :=
  (κ + LG) * B₁ * max 1 (Real.exp (ℓ * h)) * (1 + h * (κ + LG)) + 2 * B₂ + (κ + 2 * LG) * B₁

end LeanDLRA

end

/-! ### Implicit BUG steps in projector form -/

section
open Set Finset
open scoped RealInnerProductSpace

namespace LeanDLRA
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section BUG
variable {F : ℝ → E → E} {A : ℝ → E} {t₀ t₁ h L Lₜ B ℓ ε τ ϑ : ℝ}

/-- The capture bound `h ((2 L B + Lₜ) h + ε) + τ` of `implicit_kstep_capture`. -/
noncomputable def implicitCaptureBound (L Lₜ B h ε τ : ℝ) : ℝ := h * ((2 * L * B + Lₜ) * h + ε) + τ

/-- The local error bound `((L B + Lₜ) h² + h L η) / (1 - h ℓ) + η + ϑ` of a truncated implicit
Galerkin step whose projector captures the exact solution up to `η`. -/
noncomputable def implicitLocalBound (L Lₜ B ℓ h η ϑ : ℝ) : ℝ :=
  ((L * B + Lₜ) * h ^ 2 + h * L * η) / (1 - h * ℓ) + η + ϑ

/-- **One step of the first-order implicit BUG integrator** (backward-Euler BUG, first-order
RAIL of Nakao–Qiu–Einkemmer, arXiv 2311.15143, §3.1, and the BE-BUG of Saha–Yang–Yin,
arXiv 2610.18419, Algorithm 3.1), in abstract projector form, from `Y₀` at `t₀` to `t₁ = t₀ + h`:

* implicit K- and L-steps `YK = Y₀ + h Q₀ F(t₁, YK)`, `YL = Y₀ + h P₀ F(t₁, YL)`
  (matrix form: Sylvester equations for `K₁ = K₀ + h F(t₁, K₁ V₀ᵀ) V₀` and its transpose);
* new bases `P₁`, `Q₁` (commuting orthogonal projectors) capturing `YK`, `YL` up to the
  reduction tolerance `τ` (reduced augmentation of RAIL, or exact capture `τ = 0` when the new
  basis spans `K₁`, resp. `[K₁, U₀]` in the augmented BUG);
* doubly normal components bounded by `ε` at `YK`, `YL`;
* implicit Galerkin S-step `xS = P₁ Q₁ (Y₀ + h F(t₁, xS))` (equivalently started from the
  orthogonal projection `P₁ Q₁ Y₀`, see `implicitGalerkin_start_proj`);
* truncation `‖Y₁ - xS‖ ≤ ϑ`. -/
structure IsImplicitBUGStep (F : ℝ → E → E) (ε τ ϑ : ℝ) (P₀ Q₀ P₁ Q₁ : E →L[ℝ] E)
    (t₁ h : ℝ) (Y₀ YK YL xS Y₁ : E) : Prop where
  hP₀ : IsOrthProj P₀
  hQ₀ : IsOrthProj Q₀
  hP₁ : IsOrthProj P₁
  hQ₁ : IsOrthProj Q₁
  comm : ∀ x, P₁ (Q₁ x) = Q₁ (P₁ x)
  kstep : YK = Y₀ + h • Q₀ (F t₁ YK)
  lstep : YL = Y₀ + h • P₀ (F t₁ YL)
  kcap : ‖(1 - P₁) YK‖ ≤ τ
  lcap : ‖(1 - Q₁) YL‖ ≤ τ
  knormal : ‖(1 - P₁) ((1 - Q₀) (F t₁ YK))‖ ≤ ε
  lnormal : ‖(1 - Q₁) ((1 - P₀) (F t₁ YL))‖ ≤ ε
  sstep : xS = (P₁ * Q₁) (Y₀ + h • F t₁ xS)
  trunc : ‖Y₁ - xS‖ ≤ ϑ

/-- **One step of the first-order implicit Tucker BUG / 3d-RAIL integrator** (Nakao–Qiu–
Einkemmer, arXiv 2503.04932, §3.2; Tucker analogue of `IsImplicitBUGStep`): `d` implicit mode
K-steps `YK i = Y₀ + h Q₀ᵢ F(t₁, YK i)`, pairwise commuting new mode projectors `P₁ i` capturing
`YK i` up to `τ`, doubly normal components bounded by `ε`, implicit Galerkin core step on the
range of `∏ᵢ P₁ i` (`modeProd`) and truncation `ϑ`. -/
structure IsImplicitTuckerBUGStep {d : ℕ} (F : ℝ → E → E) (ε τ ϑ : ℝ)
    (Q₀ P₁ : Fin d → E →L[ℝ] E) (t₁ h : ℝ) (Y₀ : E) (YK : Fin d → E) (xS Y₁ : E) : Prop where
  hQ₀ : ∀ i, IsOrthProj (Q₀ i)
  hP₁ : ∀ i, IsOrthProj (P₁ i)
  comm : ∀ i j x, P₁ i (P₁ j x) = P₁ j (P₁ i x)
  kstep : ∀ i, YK i = Y₀ + h • Q₀ i (F t₁ (YK i))
  kcap : ∀ i, ‖(1 - P₁ i) (YK i)‖ ≤ τ
  knormal : ∀ i, ‖(1 - P₁ i) ((1 - Q₀ i) (F t₁ (YK i)))‖ ≤ ε
  sstep : xS = modeProd P₁ (Y₀ + h • F t₁ xS)
  trunc : ‖Y₁ - xS‖ ≤ ϑ

end BUG

section MatrixStep
open scoped Matrix LeanDLRA.Frobenius
variable {m n k k' : Type*} [Fintype m] [Fintype n] [Fintype k] [Fintype k'] [DecidableEq m]
  [DecidableEq n] [DecidableEq k] [DecidableEq k'] {r : ℕ}

/-- **One step of the first-order implicit BUG integrator for matrices, at the level of the
factors** (BE-BUG of Saha–Yang–Yin, arXiv 2610.18419, Algorithm 3.1; first-order RAIL of
Nakao–Qiu–Einkemmer, arXiv 2311.15143, §3.1, with the reduced augmentation as the new bases):
from `Y₀ = U₀ S₀ V₀ᵀ`,

* K-step `K₁ = U₀ S₀ + h F(t₁, K₁ V₀ᵀ) V₀` and L-step `L₁ = V₀ S₀ᵀ + h F(t₁, U₀ L₁ᵀ)ᵀ U₀`
  (Sylvester equations for linear `F`);
* new orthonormal bases `U₁ : m × k`, `V₁ : n × k'` (any sizes, e.g. the reduced augmentation
  of `[K₁, U₀]`) capturing `K₁ V₀ᵀ`, `U₀ L₁ᵀ` up to `τ`;
* factored normal-component bounds `ε` at `K₁ V₀ᵀ`, `U₀ L₁ᵀ`;
* S-step `S₁ = U₁ᵀ (Y₀ + h F(t₁, U₁ S₁ V₁ᵀ)) V₁` and truncation `‖Y₁ - U₁ S₁ V₁ᵀ‖ ≤ ϑ`. -/
structure IsMatrixImplicitBUGStep (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (ε τ ϑ t₁ h : ℝ)
    (U₀ : Matrix m (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ : Matrix n (Fin r) ℝ)
    (K₁ : Matrix m (Fin r) ℝ) (L₁ : Matrix n (Fin r) ℝ) (U₁ : Matrix m k ℝ)
    (V₁ : Matrix n k' ℝ) (S₁ : Matrix k k' ℝ) (Y₁ : Matrix m n ℝ) : Prop where
  orthU₀ : U₀ᵀ * U₀ = 1
  orthV₀ : V₀ᵀ * V₀ = 1
  kstep : K₁ = U₀ * S₀ + h • (F t₁ (K₁ * V₀ᵀ) * V₀)
  lstep : L₁ = V₀ * S₀ᵀ + h • ((F t₁ (U₀ * L₁ᵀ))ᵀ * U₀)
  orthU₁ : U₁ᵀ * U₁ = 1
  orthV₁ : V₁ᵀ * V₁ = 1
  kcap : ‖(1 - U₁ * U₁ᵀ) * (K₁ * V₀ᵀ)‖ ≤ τ
  lcap : ‖U₀ * L₁ᵀ * (1 - V₁ * V₁ᵀ)‖ ≤ τ
  knormal : ‖(1 - U₁ * U₁ᵀ) * F t₁ (K₁ * V₀ᵀ) * (1 - V₀ * V₀ᵀ)‖ ≤ ε
  lnormal : ‖(1 - U₀ * U₀ᵀ) * F t₁ (U₀ * L₁ᵀ) * (1 - V₁ * V₁ᵀ)‖ ≤ ε
  sstep : S₁ = U₁ᵀ * (U₀ * S₀ * V₀ᵀ + h • F t₁ (U₁ * S₁ * V₁ᵀ)) * V₁
  trunc : ‖Y₁ - U₁ * S₁ * V₁ᵀ‖ ≤ ϑ

end MatrixStep

end LeanDLRA

end

/-! ### Operators of the implicit stage equations -/

section
open Set Filter Topology
open scoped RealInnerProductSpace

namespace LeanDLRA
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Linear
variable {P T : E →L[ℝ] E}

/-- The linear map `x ↦ x - h P (T x)`. -/
noncomputable def implicitOp (P T : E →L[ℝ] E) (h : ℝ) : E →ₗ[ℝ] E :=
  LinearMap.id - h • (P.comp T).toLinearMap

end Linear

section LocallyLipschitz

/-- The radial retraction onto the closed ball of radius `R` (the metric projection onto the
ball). -/
noncomputable def zeroBallRetract (R : ℝ) (x : E) : E := if ‖x‖ ≤ R then x else (R / ‖x‖) • x

end LocallyLipschitz

section Sylvester
open Matrix
open scoped LeanDLRA.Frobenius
variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

/-- The Sylvester operator `K ↦ A K + K M`. -/
noncomputable def sylvesterOp (A : Matrix m m ℝ) (M : Matrix k k ℝ) :
    Matrix m k ℝ →ₗ[ℝ] Matrix m k ℝ where
  toFun K := A * K + K * M
  map_add' K L := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' r K := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]

end Sylvester

section MinimizingMovement

/-- The minimising-movement objective `ℰ(X) + ‖X - X₀‖² / (2 h)`. -/
noncomputable def mmObjective (ℰ : E → ℝ) (h : ℝ) (X₀ X : E) : ℝ :=
  ℰ X + ‖X - X₀‖ ^ 2 / (2 * h)

end MinimizingMovement

end LeanDLRA

end
