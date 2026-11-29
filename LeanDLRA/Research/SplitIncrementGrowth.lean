import LeanDLRA.Research.DiscreteTurningLowerBound

/-!
# Normal kicks and exact moves: one data sequence for two integrators

Setting of `LeanDLRA.DiscreteTurningLowerBound`: `2 × 2` data seen through their increments,
states `Y(θ) = u(θ) e₁ᵀ` of rank one with normal `N(θ) = u⊥(θ) e₂ᵀ` and tangent direction
`B(θ) = u(θ) e₂ᵀ`. There the increment of a step is the increment of the state plus a multiple
of a normal, and the normal that leaves the state on the circle depends on the integrator (the
one at the state before the step for the basis update and Galerkin integrator, the one at the
state after the step for the projector-splitting integrator).

Here the two parts are separate steps. A *kick* `ν N(θ)` at the state `Y(θ)` is an increment for
which both step predicates hold with unchanged factors; a *move* `Y(θ') - Y(θ)` is an increment
for which both hold with the factors of `Y(θ')` (exactness). The error `A - Y` is therefore the
sum of the kicks, for both integrators on the same data. If every move turns the state so that
the error is tangent at the state after the move,

    β_j B(θ_j) + ε N(θ_j) = β_{j+1} B(θ_{j+1}),  β_{j+1} cos(θ_{j+1} - θ_j) = β_j,
    β_{j+1} sin(θ_{j+1} - θ_j) = ε,

the squared error grows by `ε²` in every round: after `j` rounds it is `c² + (j + 1) ε²`, while
the normal component of the error is `ε` and the data stay within `ε` of rank one at all nodes.
The step angles `θ_{j+1} - θ_j` have tangent `ε / β_j`.

## Main results

* `SplitIncrementGrowth.smul_loopSide_add_smul_loopNormal`: the error is tangent after a move.
* `SplitIncrementGrowth.isBUGIncrementStep_kick`, `isKSLIncrementStep_kick`,
  `isBUGIncrementStep_move`, `isKSLIncrementStep_move`: the step predicates.
* `SplitIncrementGrowth.exists_split_run`: the run.
-/

open Real
open scoped RealInnerProductSpace Matrix LeanDLRA.Frobenius

namespace LeanDLRA.SplitIncrementGrowth

open LeanDLRA.RankStatePriceExample LeanDLRA.ObliqueProjectorLowerBoundExample
  LeanDLRA.QuasiOptimalitySpeedExample LeanDLRA.DiscreteTurningLowerBoundExample

/-- **The error is tangent after a move.** If `β' cos(θ' - θ) = β` and `β' sin(θ' - θ) = ε`,
then `β B(θ) + ε N(θ) = β' B(θ')`: the error with tangential part `β` and normal part `ε` at
`Y(θ)` is tangent at `Y(θ')`. -/
theorem smul_loopSide_add_smul_loopNormal {β β' ε θ θ' : ℝ}
    (h1 : β' * cos (θ' - θ) = β) (h2 : β' * sin (θ' - θ) = ε) :
    β • loopSide θ + ε • loopNormal θ = β' • loopSide θ' := by
  have hc : cos θ' = cos θ * cos (θ' - θ) - sin θ * sin (θ' - θ) := by
    rw [← cos_add]
    congr 1
    ring
  have hs : sin θ' = sin θ * cos (θ' - θ) + cos θ * sin (θ' - θ) := by
    rw [← sin_add]
    congr 1
    ring
  ext i k
  fin_cases i <;> fin_cases k
  · simp [loopSide, loopNormal]
  · simp only [loopSide, loopNormal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one]
    linear_combination (-β') * hc + (-cos θ) * h1 + (sin θ) * h2
  · simp [loopSide, loopNormal]
  · simp only [loopSide, loopNormal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.mk_one]
    linear_combination (-β') * hs + (-sin θ) * h1 + (-cos θ) * h2

/-- **A kick, basis update and Galerkin.** If the increment of the data is a multiple of the
normal at the state `u(θ) · 1 · e₁ᵀ`, the step predicate holds with unchanged factors. -/
theorem isBUGIncrementStep_kick {A₀ A₁ : Matrix (Fin 2) (Fin 2) ℝ} {θ ν : ℝ}
    (hA : A₁ - A₀ = ν • loopNormal θ) :
    Exactness.IsBUGIncrementStep A₀ A₁ (rotCol θ) (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0)
      (rotCol θ) 1 (rotCol 0) :=
  isBUGIncrementStep_of_sub (by rw [hA, sub_self, zero_add])

/-- **A kick, projector splitting.** If the increment of the data is a multiple of the normal
at the state `u(θ) · 1 · e₁ᵀ`, the step predicate holds with unchanged factors. -/
theorem isKSLIncrementStep_kick {A₀ A₁ : Matrix (Fin 2) (Fin 2) ℝ} {θ ν : ℝ}
    (hA : A₁ - A₀ = ν • loopNormal θ) :
    Exactness.IsKSLIncrementStep A₀ A₁ (rotCol θ) (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0)
      (rotCol θ) 1 1 (rotCol 0) :=
  isKSLIncrementStep_of_sub (by rw [hA, sub_self, zero_add])

/-- **A move, basis update and Galerkin.** If the increment of the data is the increment
`Y(θ') - Y(θ)` of the state, the step predicate holds with the factors of `Y(θ')`. -/
theorem isBUGIncrementStep_move {A₀ A₁ : Matrix (Fin 2) (Fin 2) ℝ} {θ θ' : ℝ}
    (hA : A₁ - A₀ = involuteState θ' - involuteState θ) :
    Exactness.IsBUGIncrementStep A₀ A₁ (rotCol θ) (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0)
      (rotCol θ') 1 (rotCol 0) :=
  isBUGIncrementStep_of_sub (ν := 0) (by rw [hA, zero_smul, add_zero])

/-- **A move, projector splitting.** If the increment of the data is the increment
`Y(θ') - Y(θ)` of the state, the step predicate holds with the factors of `Y(θ')`. -/
theorem isKSLIncrementStep_move {A₀ A₁ : Matrix (Fin 2) (Fin 2) ℝ} {θ θ' : ℝ}
    (hA : A₁ - A₀ = involuteState θ' - involuteState θ) :
    Exactness.IsKSLIncrementStep A₀ A₁ (rotCol θ) (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0)
      (rotCol θ') 1 1 (rotCol 0) :=
  isKSLIncrementStep_of_sub (ν := 0) (by rw [hA, zero_smul, add_zero])

/-- **Kicks and moves: the same run for both integrators, squared error `c² + (j + 1) ε²`.**
For `ε ≥ 0` and `c > 0` there are angles `θ j`, tangential errors `β j > 0` and data
`P 0, Q 0, P 1, Q 1, …` such that

* `θ 0 = 0`, `β 0 = c`, and `β (j + 1) cos(θ (j + 1) - θ j) = β j`,
  `β (j + 1) sin(θ (j + 1) - θ j) = ε` (the step angle has tangent `ε / β j`);
* `P j = Y(θ j) + β j B(θ j) + ε N(θ j)`; the move `Q j - P j` is the increment
  `Y(θ (j + 1)) - Y(θ j)` of the state, the kick `P (j + 1) - Q j` is `ε N(θ (j + 1))`;
* on every move and on every kick the step predicates of the basis update and Galerkin
  integrator and of the projector-splitting integrator both hold, with the factors
  `u(θ j) · 1 · e₁ᵀ` of the states (orthonormal bases: `rotCol_transpose_mul_self`; product of
  the factors: `involuteState_eq`);
* all nodes are within `ε` of the matrices of rank at most one, and the normal component of the
  error `P j - Y(θ j)` is `ε`;
* `‖P j - Y(θ j)‖² = c² + (j + 1) ε²`.

The step predicates hold with the given factors; that the integrators produce these factors
from the data is not part of the statement. -/
theorem exists_split_run {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) :
    ∃ (θ β : ℕ → ℝ) (P Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ), θ 0 = 0 ∧ β 0 = c ∧
      (∀ j : ℕ, 0 < β j ∧ β (j + 1) * cos (θ (j + 1) - θ j) = β j ∧
        β (j + 1) * sin (θ (j + 1) - θ j) = ε) ∧
      (∀ j : ℕ, P j - involuteState (θ j) = β j • loopSide (θ j) + ε • loopNormal (θ j)) ∧
      (∀ j : ℕ, Q j - P j = involuteState (θ (j + 1)) - involuteState (θ j)) ∧
      (∀ j : ℕ, P (j + 1) - Q j = ε • loopNormal (θ (j + 1))) ∧
      (∀ j : ℕ,
        Exactness.IsBUGIncrementStep (P j) (Q j) (rotCol (θ j))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0) (rotCol (θ (j + 1))) 1 (rotCol 0) ∧
        Exactness.IsKSLIncrementStep (P j) (Q j) (rotCol (θ j))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0) (rotCol (θ (j + 1))) 1 1 (rotCol 0)) ∧
      (∀ j : ℕ,
        Exactness.IsBUGIncrementStep (Q j) (P (j + 1)) (rotCol (θ (j + 1)))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0) (rotCol (θ (j + 1))) 1 (rotCol 0) ∧
        Exactness.IsKSLIncrementStep (Q j) (P (j + 1)) (rotCol (θ (j + 1)))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0) (rotCol (θ (j + 1))) 1 1 (rotCol 0)) ∧
      (∀ j : ℕ, distLR 1 (P j) ≤ ε ∧ distLR 1 (Q j) ≤ ε) ∧
      (∀ j : ℕ, ⟪loopNormal (θ j), P j - involuteState (θ j)⟫ = ε) ∧
      ∀ j : ℕ, ‖P j - involuteState (θ j)‖ ^ 2 = c ^ 2 + (j + 1) * ε ^ 2 := by
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℕ → ℝ × ℝ, s 0 = (0, c) ∧ ∀ j : ℕ, s (j + 1) =
      ((s j).1 + Complex.arg ⟨(s j).2, ε⟩, ‖(⟨(s j).2, ε⟩ : ℂ)‖) :=
    ⟨fun j => Nat.rec (0, c)
      (fun _ p => (p.1 + Complex.arg ⟨p.2, ε⟩, ‖(⟨p.2, ε⟩ : ℂ)‖)) j, rfl, fun _ => rfl⟩
  have hθ : ∀ j : ℕ, (s (j + 1)).1 - (s j).1 = Complex.arg ⟨(s j).2, ε⟩ := fun j => by
    rw [hs j]
    ring
  have hβ : ∀ j : ℕ, (s (j + 1)).2 = ‖(⟨(s j).2, ε⟩ : ℂ)‖ := fun j => by rw [hs j]
  have h1 : ∀ j : ℕ, (s (j + 1)).2 * cos ((s (j + 1)).1 - (s j).1) = (s j).2 := fun j => by
    rw [hθ, hβ]
    exact Complex.norm_mul_cos_arg _
  have h2 : ∀ j : ℕ, (s (j + 1)).2 * sin ((s (j + 1)).1 - (s j).1) = ε := fun j => by
    rw [hθ, hβ]
    exact Complex.norm_mul_sin_arg _
  have hpos : ∀ j : ℕ, 0 < (s j).2 := by
    intro j
    induction j with
    | zero => rw [hs0]; exact hc
    | succ j ih =>
      rw [hβ]
      refine norm_pos_iff.2 fun h0 => ?_
      have hre : (s j).2 = 0 := congrArg Complex.re h0
      exact ih.ne' hre
  have hsq : ∀ j : ℕ, (s j).2 ^ 2 = c ^ 2 + j * ε ^ 2 := by
    intro j
    induction j with
    | zero => rw [hs0]; simp
    | succ j ih =>
      have e : (s (j + 1)).2 ^ 2 = (s j).2 ^ 2 + ε ^ 2 := by
        have h3 := sin_sq_add_cos_sq ((s (j + 1)).1 - (s j).1)
        have h4 := h1 j
        have h5 := h2 j
        calc (s (j + 1)).2 ^ 2
            = ((s (j + 1)).2 * cos ((s (j + 1)).1 - (s j).1)) ^ 2 +
              ((s (j + 1)).2 * sin ((s (j + 1)).1 - (s j).1)) ^ 2 := by
              linear_combination (-(s (j + 1)).2 ^ 2) * h3
          _ = (s j).2 ^ 2 + ε ^ 2 := by rw [h4, h5]
      rw [e, ih]
      push_cast
      ring
  have hfr : ∀ j : ℕ, (s j).2 • loopSide (s j).1 + ε • loopNormal (s j).1 =
      (s (j + 1)).2 • loopSide (s (j + 1)).1 := fun j =>
    smul_loopSide_add_smul_loopNormal (h1 j) (h2 j)
  have hmove : ∀ j : ℕ,
      involuteState (s (j + 1)).1 + (s (j + 1)).2 • loopSide (s (j + 1)).1 -
        (involuteState (s j).1 + (s j).2 • loopSide (s j).1 + ε • loopNormal (s j).1) =
      involuteState (s (j + 1)).1 - involuteState (s j).1 := fun j => by
    rw [← hfr j]
    abel
  have hkick : ∀ j : ℕ,
      involuteState (s (j + 1)).1 + (s (j + 1)).2 • loopSide (s (j + 1)).1 +
          ε • loopNormal (s (j + 1)).1 -
        (involuteState (s (j + 1)).1 + (s (j + 1)).2 • loopSide (s (j + 1)).1) =
      ε • loopNormal (s (j + 1)).1 := fun j => by abel
  have hsub : ∀ j : ℕ,
      involuteState (s j).1 + (s j).2 • loopSide (s j).1 + ε • loopNormal (s j).1 -
        involuteState (s j).1 = (s j).2 • loopSide (s j).1 + ε • loopNormal (s j).1 :=
    fun j => by abel
  refine ⟨fun j => (s j).1, fun j => (s j).2,
    fun j => involuteState (s j).1 + (s j).2 • loopSide (s j).1 + ε • loopNormal (s j).1,
    fun j => involuteState (s (j + 1)).1 + (s (j + 1)).2 • loopSide (s (j + 1)).1,
    congrArg Prod.fst hs0, congrArg Prod.snd hs0, fun j => ⟨hpos j, h1 j, h2 j⟩, hsub, hmove, hkick,
    fun j => ⟨isBUGIncrementStep_move (hmove j), isKSLIncrementStep_move (hmove j)⟩,
    fun j => ⟨isBUGIncrementStep_kick (hkick j), isKSLIncrementStep_kick (hkick j)⟩,
    fun j => ⟨?_, ?_⟩, fun j => ?_, fun j => ?_⟩
  · have e : involuteState (s j).1 + (s j).2 • loopSide (s j).1 + ε • loopNormal (s j).1 -
        (involuteState (s j).1 + (s j).2 • loopSide (s j).1) = ε • loopNormal (s j).1 := by
      abel
    calc distLR 1
          (involuteState (s j).1 + (s j).2 • loopSide (s j).1 + ε • loopNormal (s j).1)
        ≤ ‖involuteState (s j).1 + (s j).2 • loopSide (s j).1 + ε • loopNormal (s j).1 -
            (involuteState (s j).1 + (s j).2 • loopSide (s j).1)‖ :=
          distLR_le_norm_sub (rank_involuteState_add_smul_loopSide_le _ _)
      _ = ε := by
          rw [e, norm_smul, norm_loopNormal, mul_one, Real.norm_eq_abs, abs_of_nonneg hε]
  · calc distLR 1 (involuteState (s (j + 1)).1 + (s (j + 1)).2 • loopSide (s (j + 1)).1)
        ≤ ‖involuteState (s (j + 1)).1 + (s (j + 1)).2 • loopSide (s (j + 1)).1 -
            (involuteState (s (j + 1)).1 + (s (j + 1)).2 • loopSide (s (j + 1)).1)‖ :=
          distLR_le_norm_sub (rank_involuteState_add_smul_loopSide_le _ _)
      _ ≤ ε := by rw [sub_self, norm_zero]; exact hε
  · change ⟪loopNormal (s j).1,
      involuteState (s j).1 + (s j).2 • loopSide (s j).1 + ε • loopNormal (s j).1 -
        involuteState (s j).1⟫ = ε
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_loopNormal_loopSide, inner_loopNormal_self]
    ring
  · change ‖involuteState (s j).1 + (s j).2 • loopSide (s j).1 + ε • loopNormal (s j).1 -
      involuteState (s j).1‖ ^ 2 = c ^ 2 + (j + 1) * ε ^ 2
    rw [hsub, norm_add_sq_real, norm_smul, norm_smul, norm_loopSide, norm_loopNormal,
      real_inner_smul_left, real_inner_smul_right, inner_loopSide_loopNormal, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs, hsq j]
    ring

/-- An instance: `ε = 1/100`, `c = 1/100`. After `9998` rounds (`19996` steps of each
integrator on the same data, from the start `P 0` whose squared error is `c² + ε²`) the error of
the common state is exactly `1`, a hundred times the normal component and the distance bound,
which hold at every node. -/
example : ∃ (θ β : ℕ → ℝ) (P Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ), θ 0 = 0 ∧
    (∀ j : ℕ, 0 < β j ∧ β (j + 1) * cos (θ (j + 1) - θ j) = β j ∧
      β (j + 1) * sin (θ (j + 1) - θ j) = 1 / 100) ∧
    (∀ j : ℕ,
      Exactness.IsBUGIncrementStep (P j) (Q j) (rotCol (θ j))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0) (rotCol (θ (j + 1))) 1 (rotCol 0) ∧
      Exactness.IsKSLIncrementStep (P j) (Q j) (rotCol (θ j))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0) (rotCol (θ (j + 1))) 1 1 (rotCol 0)) ∧
    (∀ j : ℕ,
      Exactness.IsBUGIncrementStep (Q j) (P (j + 1)) (rotCol (θ (j + 1)))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0) (rotCol (θ (j + 1))) 1 (rotCol 0) ∧
      Exactness.IsKSLIncrementStep (Q j) (P (j + 1)) (rotCol (θ (j + 1)))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (rotCol 0) (rotCol (θ (j + 1))) 1 1 (rotCol 0)) ∧
    (∀ j : ℕ, distLR 1 (P j) ≤ 1 / 100 ∧ distLR 1 (Q j) ≤ 1 / 100) ∧
    (∀ j : ℕ, ⟪loopNormal (θ j), P j - involuteState (θ j)⟫ = 1 / 100) ∧
    ‖P 9998 - involuteState (θ 9998)‖ = 1 := by
  obtain ⟨θ, β, P, Q, h0, -, hβ, -, -, -, hm, hk, hd, hn, he⟩ :=
    exists_split_run (ε := 1 / 100) (c := 1 / 100) (by norm_num) (by norm_num)
  refine ⟨θ, β, P, Q, h0, hβ, hm, hk, hd, hn, ?_⟩
  have h := he 9998
  have h1 : ‖P 9998 - involuteState (θ 9998)‖ ^ 2 = 1 := by
    rw [h]
    norm_num
  nlinarith [norm_nonneg (P 9998 - involuteState (θ 9998))]

end LeanDLRA.SplitIncrementGrowth
