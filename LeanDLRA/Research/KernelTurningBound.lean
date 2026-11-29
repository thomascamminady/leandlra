import LeanDLRA.Research.TurningFrameUpperBound

/-!
# The kernel of an oblique tangent projector must turn: a bound from below

A method `Ẏ = Π(Y) Ȧ` with an oblique projector `Π(Y)` onto the tangent space discards the part
of the data velocity in the kernel `K(Y) = ker Π(Y)`. Along a curve of states write `Π(s)` for
the projector, `Q(s)` for the orthogonal projector onto `K(s)`, and call

  `κ(s) = sup {‖Π'(s) z‖ / ‖z‖ : z ∈ K(s)}`

the turning rate of the kernel: for a section `z(s) ∈ K(s)` one has `Π z' = -Π' z`, so `Π' z`
is the part of `z'` that leaves the kernel, measured along the kernel in the tangent space.
For the orthogonal projector `Π = P` it is the speed of the frame.

This file proves two statements about curves of operators on a real inner product space, each
for a continuous bound `κ(s)` of the turning rate and for a constant bound.

* `norm_sub_apply_le_add_integral_mul`, `norm_sub_apply_le_add_mul`: the distance of a fixed
  vector `X` to the kernel grows at most at the turning rate,
  `‖X - Q(b) X‖ ≤ ‖X - Q(a) X‖ + (∫ₐᵇ κ) ‖X‖`. The proof applies
  `TurningFrameUpperBound.norm_apply_le_add_integral` to the projectors `1 - Q` and the constant
  curve `X`; the speed of `1 - Q` is bounded by `κ` because
  `(1 - Q) Q' Q = -(1 - Q) Π' Q` (differentiate `Π Q = 0` and use `(1 - Q)(1 - Π) = 0`).
* `one_le_mul_integral_turning_of_ker_of_range`, `one_le_mul_turning_mul_of_ker_of_range`: if
  `X ≠ 0` lies in the kernel at `a` and in the range of `Π(b)` (the tangent space) at `b`, and
  `‖Π(b)‖ ≤ C`, then `1 ≤ C ∫ₐᵇ κ`, and `1 ≤ C κ (b - a)` for a constant `κ`. A vector of the
  range of `Π(b)` has distance at least `‖X‖ / C` to the kernel of `Π(b)`.

The hypotheses on the pair `Π`, `Q` are `Π(s) Q(s) = 0` and `Q(s) (1 - Π(s)) = 1 - Π(s)`, that
is, `range (1 - Π(s)) ⊆ range Q(s) ⊆ ker Π(s)`; `Π(s)` is not assumed to be idempotent. For an
idempotent `Π(s)` they say that `Q(s)` is the orthogonal projector onto its kernel, and the
docstrings below use this wording.

So a kernel field that turns slowly forces a large projector norm: on a curve of length `b - a`
that joins such a pair of states, the turning rate cannot be bounded on `[a, b)` by a constant
below `1 / (C (b - a))`, nor by a continuous bound with integral below `1 / C`. That such pairs of
states exist for every method on the manifold of rank-`r` matrices (a dimension count), and that a
turning rate `κ` at a state gives data with all normal components of the error at most `ε` and
error growing like `κ ε` per unit of turning on short there-and-back paths, are statements on
paper; they are not proved in this file. The differentiability of `Q` is a hypothesis here, and
the rate `κ` is a bound in the curve parameter, not normalised by the speed of the tangent space.

The example at the end is the orthogonal tangent projector of `2 × 2` matrices of rank one
along the quarter circle of states `u(t) e₁ᵀ`, `t ∈ [0, π/2]`, with `X = e₂ e₂ᵀ`, `κ = 1` and
`C = 1`; there the conclusion reads `1 ≤ π / 2`.
-/

open Set MeasureTheory Real
open scoped RealInnerProductSpace Matrix LeanDLRA.Frobenius

namespace LeanDLRA.KernelTurningBound

open LeanDLRA.TurningFrameUpperBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The speed of the kernel projector is at most the turning rate of the kernel.** Let `Q` be
an orthogonal projector with `Π Q = 0` at each parameter and `Q (1 - Π) = 1 - Π` at `s` (for
idempotent `Π`: the orthogonal projector onto the kernel of `Π`), both differentiable at `s`. If
`‖Π'(s) z‖ ≤ κ ‖z‖` for `z` in the kernel of `Π(s)`, then
`‖(1 - Q) Q' Q x‖ ≤ κ ‖Q x‖` for every `x`. -/
theorem norm_deriv_apply_sub_le {Pi Q : ℝ → E →L[ℝ] E} {Pi' Q' : E →L[ℝ] E} {κ s : ℝ}
    (hQ : IsOrthProj (Q s)) (hQ' : HasDerivAt Q Q' s) (hPi' : HasDerivAt Pi Pi' s)
    (hPiQ : ∀ t x, Pi t (Q t x) = 0) (hQPi : ∀ x, Q s (x - Pi s x) = x - Pi s x)
    (hκ : ∀ z, Pi s z = 0 → ‖Pi' z‖ ≤ κ * ‖z‖) (x : E) :
    ‖Q' (Q s x) - Q s (Q' (Q s x))‖ ≤ κ * ‖Q s x‖ := by
  -- differentiate `Π(t) Q(t) (Q(s) x) = 0` at `t = s`
  have hd : HasDerivAt (fun t => Pi t (Q t (Q s x))) (Pi' (Q s (Q s x)) + Pi s (Q' (Q s x))) s :=
    hPi'.clm_apply (hQ'.clm_apply (hasDerivAt_const s (Q s x)) |>.congr_deriv (by simp))
  have hz : (fun t => Pi t (Q t (Q s x))) = fun _ => (0 : E) := funext fun t => hPiQ t _
  rw [hz] at hd
  have e := hd.unique (hasDerivAt_const s (0 : E))
  rw [hQ.idem] at e
  have e1 : Pi s (Q' (Q s x)) = -Pi' (Q s x) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact e
  -- `(1 - Q) w = (1 - Q) Π w` because `(1 - Q)(1 - Π) = 0`
  have e2 : Q' (Q s x) - Q s (Q' (Q s x)) =
      Pi s (Q' (Q s x)) - Q s (Pi s (Q' (Q s x))) := by
    have h := hQPi (Q' (Q s x))
    rw [map_sub] at h
    have h' : Q' (Q s x) - Pi s (Q' (Q s x)) =
        Q s (Q' (Q s x)) - Q s (Pi s (Q' (Q s x))) := h.symm
    rw [sub_eq_sub_iff_add_eq_add] at h' ⊢
    rw [h', add_comm]
  rw [e2, e1, map_neg, neg_sub_neg, norm_sub_rev]
  exact (hQ.norm_sub_le _).trans (hκ _ (hPiQ s x))

/-- **The distance to the kernel grows at most at the turning rate of the kernel.** Let `Q(s)`
be the orthogonal projector onto the kernel of `Π(s)` (in the sense `Π Q = 0`,
`Q (1 - Π) = 1 - Π`), both curves differentiable. If `‖Π'(s) z‖ ≤ κ(s) ‖z‖` for `z` in the kernel
of `Π(s)`, `s ∈ [a, b)`, with `κ` continuous and nonnegative there, then for every `X`

  `‖X - Q(b) X‖ ≤ ‖X - Q(a) X‖ + (∫ₐᵇ κ) ‖X‖`. -/
theorem norm_sub_apply_le_add_integral_mul {Pi Pi' Q Q' : ℝ → E →L[ℝ] E} {κ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hQ : ∀ s, IsOrthProj (Q s)) (hQ' : ∀ s, HasDerivAt Q (Q' s) s)
    (hPi' : ∀ s, HasDerivAt Pi (Pi' s) s) (hPiQ : ∀ s x, Pi s (Q s x) = 0)
    (hQPi : ∀ s x, Q s (x - Pi s x) = x - Pi s x) (hκc : Continuous κ)
    (hκ0 : ∀ s ∈ Ico a b, 0 ≤ κ s)
    (hκ : ∀ s ∈ Ico a b, ∀ z, Pi s z = 0 → ‖Pi' s z‖ ≤ κ s * ‖z‖) (X : E) :
    ‖X - Q b X‖ ≤ ‖X - Q a X‖ + (∫ s in a..b, κ s) * ‖X‖ := by
  have hP' : ∀ s, HasDerivAt (fun t => 1 - Q t) (-Q' s) s := fun s => (hQ' s).const_sub 1
  have hc : Continuous fun t => 1 - Q t :=
    continuous_iff_continuousAt.2 fun s => (hP' s).continuousAt
  have h := norm_apply_le_add_integral (P := fun t => 1 - Q t) (P' := fun t => -Q' t)
    (D := fun _ => X) (D' := fun _ => 0) (ω := κ) (g := fun s => κ s * ‖X‖) hab
    (fun s => (hQ s).compl) hc.continuousOn (fun s _ => (hP' s).hasDerivWithinAt)
    continuousOn_const (fun s _ => hasDerivWithinAt_const s _ X) (fun s _ => map_zero _)
    (fun s hs x => by
      have h1 := norm_deriv_apply_sub_le (hQ s) (hQ' s) (hPi' s) hPiQ (hQPi s) (hκ s hs) x
      have e : (1 - Q s) ((-Q' s) (x - (1 - Q s) x)) =
          -(Q' s (Q s x) - Q s (Q' s (Q s x))) := by
        simp
        abel
      have e' : x - (1 - Q s) x = Q s x := by simp
      rw [e, e', norm_neg]
      exact h1)
    (hκc.mul continuous_const)
    (fun s hs => by
      have e' : X - (1 - Q s) X = Q s X := by simp
      rw [e']
      exact mul_le_mul_of_nonneg_left ((hQ s).norm_le X) (hκ0 s hs))
    (fun s hs => mul_nonneg (hκ0 s hs) (norm_nonneg _))
  have e1 : ∀ s, (1 - Q s) X = X - Q s X := fun s => by simp
  rw [e1, e1, intervalIntegral.integral_mul_const] at h
  exact h

/-- **The distance to the kernel grows at most at the turning rate of the kernel**, for a
constant bound `κ` of the rate on `[a, b)`:

  `‖X - Q(b) X‖ ≤ ‖X - Q(a) X‖ + κ (b - a) ‖X‖`. -/
theorem norm_sub_apply_le_add_mul {Pi Pi' Q Q' : ℝ → E →L[ℝ] E} {κ a b : ℝ} (hab : a ≤ b)
    (hQ : ∀ s, IsOrthProj (Q s)) (hQ' : ∀ s, HasDerivAt Q (Q' s) s)
    (hPi' : ∀ s, HasDerivAt Pi (Pi' s) s) (hPiQ : ∀ s x, Pi s (Q s x) = 0)
    (hQPi : ∀ s x, Q s (x - Pi s x) = x - Pi s x) (hκ0 : 0 ≤ κ)
    (hκ : ∀ s ∈ Ico a b, ∀ z, Pi s z = 0 → ‖Pi' s z‖ ≤ κ * ‖z‖) (X : E) :
    ‖X - Q b X‖ ≤ ‖X - Q a X‖ + κ * (b - a) * ‖X‖ := by
  have h := norm_sub_apply_le_add_integral_mul (κ := fun _ => κ) hab hQ hQ' hPi' hPiQ hQPi
    continuous_const (fun _ _ => hκ0) hκ X
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  have e : κ * (b - a) * ‖X‖ = (b - a) * κ * ‖X‖ := by ring
  rw [e]
  exact h

/-- **A slowly turning kernel forces a large projector.** Let `Q(s)` be the orthogonal projector
onto the kernel of `Π(s)` (in the sense `Π Q = 0`, `Q (1 - Π) = 1 - Π`), with turning rate at
most `κ(s)` on `[a, b)`, `κ` continuous and nonnegative there. If a vector `X ≠ 0` lies in the
kernel of `Π(a)` and in the range of `Π(b)`, and `‖Π(b) z‖ ≤ C ‖z‖`, then `1 ≤ C ∫ₐᵇ κ`. -/
theorem one_le_mul_integral_turning_of_ker_of_range {Pi Pi' Q Q' : ℝ → E →L[ℝ] E} {κ : ℝ → ℝ}
    {a b C : ℝ} (hab : a ≤ b) (hQ : ∀ s, IsOrthProj (Q s)) (hQ' : ∀ s, HasDerivAt Q (Q' s) s)
    (hPi' : ∀ s, HasDerivAt Pi (Pi' s) s) (hPiQ : ∀ s x, Pi s (Q s x) = 0)
    (hQPi : ∀ s x, Q s (x - Pi s x) = x - Pi s x) (hκc : Continuous κ)
    (hκ0 : ∀ s ∈ Ico a b, 0 ≤ κ s)
    (hκ : ∀ s ∈ Ico a b, ∀ z, Pi s z = 0 → ‖Pi' s z‖ ≤ κ s * ‖z‖) {X : E} (hX : X ≠ 0)
    (hXa : Pi a X = 0) (hXb : Pi b X = X) (hC : ∀ z, ‖Pi b z‖ ≤ C * ‖z‖) :
    1 ≤ C * ∫ s in a..b, κ s := by
  have hXpos : 0 < ‖X‖ := norm_pos_iff.2 hX
  have h := norm_sub_apply_le_add_integral_mul hab hQ hQ' hPi' hPiQ hQPi hκc hκ0 hκ X
  have ha : Q a X = X := by
    have h1 := hQPi a X
    rwa [hXa, sub_zero] at h1
  rw [ha, sub_self, norm_zero, zero_add] at h
  have hb : Pi b (X - Q b X) = X := by rw [map_sub, hXb, hPiQ, sub_zero]
  have h2 : ‖X‖ ≤ C * ‖X - Q b X‖ := by
    have h3 := hC (X - Q b X)
    rwa [hb] at h3
  have hC0 : 0 ≤ C := by
    have h3 := hC X
    rw [hXb] at h3
    nlinarith [h3]
  have h4 : ‖X‖ ≤ C * (∫ s in a..b, κ s) * ‖X‖ := by
    refine h2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h hC0
  by_contra hlt
  have hlt' : C * (∫ s in a..b, κ s) < 1 := not_le.1 hlt
  nlinarith [h4]

/-- **A slowly turning kernel forces a large projector**, for a constant bound `κ` of the turning
rate on `[a, b)`: under the hypotheses of `one_le_mul_integral_turning_of_ker_of_range`,
`1 ≤ C κ (b - a)`. -/
theorem one_le_mul_turning_mul_of_ker_of_range {Pi Pi' Q Q' : ℝ → E →L[ℝ] E} {κ a b C : ℝ}
    (hab : a ≤ b) (hQ : ∀ s, IsOrthProj (Q s)) (hQ' : ∀ s, HasDerivAt Q (Q' s) s)
    (hPi' : ∀ s, HasDerivAt Pi (Pi' s) s) (hPiQ : ∀ s x, Pi s (Q s x) = 0)
    (hQPi : ∀ s x, Q s (x - Pi s x) = x - Pi s x) (hκ0 : 0 ≤ κ)
    (hκ : ∀ s ∈ Ico a b, ∀ z, Pi s z = 0 → ‖Pi' s z‖ ≤ κ * ‖z‖) {X : E} (hX : X ≠ 0)
    (hXa : Pi a X = 0) (hXb : Pi b X = X) (hC : ∀ z, ‖Pi b z‖ ≤ C * ‖z‖) :
    1 ≤ C * (κ * (b - a)) := by
  have h := one_le_mul_integral_turning_of_ker_of_range (κ := fun _ => κ) hab hQ hQ' hPi' hPiQ
    hQPi continuous_const (fun _ _ => hκ0) hκ hX hXa hXb hC
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  rwa [mul_comm κ (b - a)]

end LeanDLRA.KernelTurningBound

namespace LeanDLRA.KernelTurningBoundExample

open LeanDLRA.KernelTurningBound LeanDLRA.TurningFrameUpperBoundExample
  LeanDLRA.ObliqueProjectorLowerBoundExample LeanDLRA.RankStatePriceExample

/-- Non-vacuity of the theorems above: the example instantiates
`one_le_mul_turning_mul_of_ker_of_range`, and through its proof the two integral forms and
`norm_deriv_apply_sub_le`; the hypotheses of `norm_sub_apply_le_add_mul` are among those verified
here. The setting is the orthogonal tangent projector of `2 × 2` matrices of rank one along the
quarter circle of states `u(t) e₁ᵀ`, `t ∈ [0, π/2]`. The matrix `X = e₂ e₂ᵀ ≠ 0` is normal at
`t = 0` and tangent at `t = π/2`; the kernel is the normal space, its turning rate is `1` and the
projector has norm `1`, so the hypotheses hold with `κ = 1`, `C = 1`, and the conclusion is
`1 ≤ π / 2`. -/
example : (1 : ℝ) ≤ 1 * (1 * (π / 2 - 0)) := by
  have hP : ∀ s, IsOrthProj (involuteProj s) := fun s => by
    rw [← tangentProjAt_involuteState]
    exact isOrthProj_tangentProjAt _
  have hX0 : involuteProj 0 (loopNormal 0) = 0 := by
    have h := sub_involuteProj 0 (loopNormal 0)
    rwa [inner_loopNormal_self, one_smul, sub_eq_self] at h
  have hX1 : involuteProj (π / 2) (loopNormal 0) = loopNormal 0 := by
    have h := sub_involuteProj (π / 2) (loopNormal 0)
    have hi : ⟪loopNormal (π / 2), loopNormal 0⟫ = 0 := by
      rw [inner_loopNormal]
      simp [loopNormal]
    rwa [hi, zero_smul, sub_eq_zero, eq_comm] at h
  have hne : loopNormal 0 ≠ 0 := by
    intro h
    have h1 := norm_loopNormal 0
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  refine one_le_mul_turning_mul_of_ker_of_range (Pi := involuteProj) (Pi' := involuteProjDeriv)
    (Q := fun s => 1 - involuteProj s) (Q' := fun s => -involuteProjDeriv s)
    (by positivity) (fun s => (hP s).compl) (fun s => (hasDerivAt_involuteProj s).const_sub 1)
    hasDerivAt_involuteProj (fun s x => ?_) (fun s x => ?_) zero_le_one (fun s _ z hz => ?_)
    hne hX0 hX1 (fun z => ?_)
  · have e : (1 - involuteProj s) x = x - involuteProj s x := by simp
    rw [e, map_sub, (hP s).idem, sub_self]
  · have e : (1 - involuteProj s) (x - involuteProj s x) =
        x - involuteProj s x - involuteProj s (x - involuteProj s x) := by simp
    rw [e, map_sub, (hP s).idem, sub_self, sub_zero]
  · have e := sub_involuteProj s z
    rw [hz, sub_zero] at e
    rw [one_mul]
    nth_rewrite 1 [e]
    rw [map_smul, involuteProjDeriv_loopNormal, norm_smul, norm_loopSide, mul_one]
    nth_rewrite 2 [e]
    rw [norm_smul, norm_loopNormal, mul_one]
  · rw [one_mul]
    exact (hP (π / 2)).norm_le z

end LeanDLRA.KernelTurningBoundExample
