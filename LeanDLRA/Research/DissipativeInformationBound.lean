import LeanDLRA.Research.InformationLowerBound
import LeanDLRA.Foundations.OneSidedComparison

/-!
# Upper bounds with the one-sided rate for fields known on low-rank matrices

Let `F₁`, `F₂` be two fields on `m × n` matrices that agree on `M_{≤ k}` (the matrices of rank at
most `k`), with solutions `A₁`, `A₂`. If `F₁` is one-sided Lipschitz with constant `ℓ` and the
fields differ by at most `c dist(Z, M_{≤ k})` at every `Z`, then

    ‖A₁(T) - A₂(T)‖ ≤ e^{ℓT} ‖A₁(0) - A₂(0)‖ + ∫₀ᵀ e^{ℓ(T-s)} c dist(A₂(s), M_{≤ k}) ds :

the weight is that of the one-sided constant, which may be negative. This is the standard
perturbation bound for one-sided Lipschitz fields, with the defect `c dist(A₂(s), M_{≤ k})`. The
pointwise hypothesis holds in two classes of fields.

* `F + μ·id` is `L`-Lipschitz (for `μ > L` a dissipative class; it contains the fields
  `G - μ Z ± L dist(Z, M_{≤ k}) W` with constant `G`): then `ℓ = L - μ` and `c = 2L`.
* `F` is `Λ`-Lipschitz and one-sided Lipschitz with constant `ℓ ≤ 0`: then `F - ℓ·id` is
  `√(Λ² - ℓ²)`-Lipschitz, and `c = 2 √(Λ² - ℓ²)`.

Consequently, any two solutions of fields of the class with the same values on `M_{≤ k}` and
the same start differ by at most `∫₀ᵀ e^{ℓ(T-s)} c dist(A(s), M_{≤ k}) ds`; a method that returns
one of them has at most this error. Existence of solutions is assumed, and no such method is
constructed here: the theorems are bounds for two given solutions.

The bounds for solutions and curves in this file are cases of one comparison theorem with the
one-sided rate, `LeanDLRA.norm_sub_le_exp_mul_add_integral_of_oneSided` in
`LeanDLRA/Foundations/OneSidedComparison.lean`: two one-sided Lipschitz fields whose values differ
by at most `a ‖A₁ - A₂‖ + d(t)` at one of the two current states. The comparison theorem has no
sign condition; the bounds below need none on `c` or `η`, and those for the class `F + μ·id`
none on `L`. The bound for curves with a defect keeps `0 ≤ L`, which it uses to pass from
`dist(Z, M_{≤ k})` to `dist(A, M_{≤ k})`. If both fields are one-sided Lipschitz with constant
`ℓ`, the state may be chosen at each time, and the distance in the bound is the smaller of the
two:

    ‖A₁(T) - A₂(T)‖ ≤ e^{ℓT} ‖A₁(0) - A₂(0)‖
        + ∫₀ᵀ e^{ℓ(T-s)} c min(dist(A₁(s), M_{≤ k}), dist(A₂(s), M_{≤ k})) ds.

For `μ = 0` the first class consists of the `L`-Lipschitz fields; this is the pair bound
`InformationPairBound.norm_sub_le_exp_mul_add_integral_min_distLR`.

For a given curve `Z` with right derivatives whose velocity has the defect
`‖Ż - F(t, Z)‖ ≤ L dist(Z, M_{≤ k}) + η` the rate is `ℓ + L`. If `F + μ·id` is `L`-Lipschitz, a
curve `Ż = F(t, W) + μ (W - Z)` with `W` a best approximation of rank at most `k` of `Z`, if such
a curve exists (the best approximation is not continuous in `Z`), has this defect with `η = 0`:
it evaluates `F` on `M_{≤ k}` only and keeps the damping `-μ Z` of the full state. Existence is
shown here for the pair below only.

The rate `L - μ` and the constant `2L` for `L`-Lipschitz `F + μ·id` are attained. For the fields

    F_c(t, Z) = μ a e₁e₁ᵀ + e₂e₂ᵀ - μ Z + c dist(Z, M_{≤ 1}) e₂e₂ᵀ,   c = ± L,   0 ≤ L < μ,

on `2 × 2` matrices, which agree on `M_{≤ 1}`, the solutions from `a e₁e₁ᵀ` are
`diag(a, y_c(t))` with `y_c(t) = (1 - e^{-(μ-c)t}) / (μ - c)`, and

    ‖A_L(T) - A_{-L}(T)‖ = ∫₀ᵀ e^{(L-μ)(T-s)} 2 L dist(A_{-L}(s), M_{≤ 1}) ds,

with the distance of the solution `A_{-L}`, which is the smaller of the two distances.

## Main results

* `DissipativeInformationBound.norm_sub_le_exp_mul_add_integral_distLR_of_oneSided`: the bound.
* `DissipativeInformationBound.norm_sub_le_exp_mul_add_integral_min_distLR_of_oneSided`,
  `norm_sub_le_exp_mul_add_integral_min_distLR_of_shift`: both fields one-sided Lipschitz, with
  the smaller of the two distances.
* `DissipativeInformationBound.norm_sub_le_two_mul_distLR_of_shift`,
  `isOneSidedLipschitzField_of_shift`, `norm_sub_le_exp_mul_add_integral_distLR_of_shift`: the
  class `F + μ·id` `L`-Lipschitz.
* `DissipativeInformationBound.norm_sub_sub_smul_le_sqrt_mul`,
  `norm_sub_le_exp_mul_add_integral_sqrt_mul_distLR`: Lipschitz and one-sided Lipschitz fields.
* `DissipativeInformationBound.norm_sub_le_exp_mul_add_integral_distLR_of_defect`,
  `norm_add_smul_sub_le_mul_distLR`: curves with a defect, and the relaxed evaluation.
* `DissipativeInformationBoundExample.norm_feedSol_sub_eq_integral`,
  `integral_exp_distLR_feedSol_le_max_error`: the pair that attains the bound.
* `DissipativeInformationBoundExample.norm_feedSol_zero_sub_le`: the relaxed evaluation on the
  pair.
* `DissipativeInformationBoundExample.turnField_pair`: for rank zero, two linear fields
  `Z ↦ ℓ Z ± √(Λ² - ℓ²) Z J` (`J` a rotation by a right angle) with the pointwise difference
  `2 √(Λ² - ℓ²) dist(Z, M_{≤ 0})`. This is a statement about the fields at each point, not
  about solutions: both solutions from the start `0` are zero.

## References

* arXiv 2403.19234 (Feischl, Lasser, Lubich, Nick), Proposition 3.1 (the perturbation bound for
  one-sided Lipschitz fields with a defect) and Proposition 3.2 (the rate `ℓ + L`).
* arXiv 1902.09788 (Ryu, Hannah, Yin), Fact 5 (the shift of a Lipschitz and one-sided Lipschitz
  map, with its constant `√(Λ² - ℓ²)`) and Lemma 1 (the rotations that attain it).
-/

open Set MeasureTheory
open scoped RealInnerProductSpace Matrix LeanDLRA.Frobenius

namespace LeanDLRA.DissipativeInformationBound

variable {m n : Type*} [Fintype m] [Fintype n]

/-! ### The general bound -/

/-- **Two fields that differ by a multiple of the distance to the low-rank matrices.** Let `F₁` be
one-sided Lipschitz with constant `ℓ` and `‖F₁(t, Z) - F₂(t, Z)‖ ≤ c dist(Z, M_{≤ k})` for all
`Z`. Then solutions `A₁` of `F₁` and `A₂` of `F₂` on `[0, T]` satisfy
`‖A₁(T) - A₂(T)‖ ≤ e^{ℓT} ‖A₁(0) - A₂(0)‖ + ∫₀ᵀ e^{ℓ(T-s)} c dist(A₂(s), M_{≤ k}) ds`. -/
theorem norm_sub_le_exp_mul_add_integral_distLR_of_oneSided
    {F₁ F₂ : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A₁ A₂ : ℝ → Matrix m n ℝ} {ℓ c T : ℝ} {k : ℕ}
    (hF₁ : IsOneSidedLipschitzField F₁ ℓ)
    (hdiff : ∀ t Z, ‖F₁ t Z - F₂ t Z‖ ≤ c * distLR k Z)
    (hA₁ : ODESolution F₁ A₁ 0 T) (hA₂ : ODESolution F₂ A₂ 0 T) (hT : 0 ≤ T) :
    ‖A₁ T - A₂ T‖ ≤ Real.exp (ℓ * T) * ‖A₁ 0 - A₂ 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp (ℓ * (T - s)) * (c * distLR k (A₂ s)) := by
  have key := norm_sub_le_exp_mul_add_integral_of_oneSided_of_defect (a := 0)
    (Z' := fun t => F₂ t (A₂ t)) (δ := fun s => c * distLR k (A₂ s)) hF₁ hA₁ hA₂.cont hA₂.deriv
    (continuousOn_const.mul ((lipschitzWith_distLR k).continuous.comp_continuousOn hA₂.cont))
    (fun t _ => by
      have h := hdiff t (A₂ t)
      rw [norm_sub_rev] at h
      simpa only [zero_mul, zero_add] using h) hT
  simp only [add_zero] at key
  rwa [norm_sub_rev (A₂ T), norm_sub_rev (A₂ 0)] at key

/-- **Two one-sided Lipschitz fields that differ by a multiple of the distance to the low-rank
matrices, with the smaller distance.** If `F₁` and `F₂` are one-sided Lipschitz with constant `ℓ`
and `‖F₁(t, Z) - F₂(t, Z)‖ ≤ c dist(Z, M_{≤ k})` for all `Z`, then solutions `A₁`, `A₂` on
`[0, T]` satisfy `‖A₁(T) - A₂(T)‖ ≤ e^{ℓT} ‖A₁(0) - A₂(0)‖
+ ∫₀ᵀ e^{ℓ(T-s)} c min(dist(A₁(s), M_{≤ k}), dist(A₂(s), M_{≤ k})) ds`. -/
theorem norm_sub_le_exp_mul_add_integral_min_distLR_of_oneSided
    {F₁ F₂ : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A₁ A₂ : ℝ → Matrix m n ℝ} {ℓ c T : ℝ} {k : ℕ}
    (hF₁ : IsOneSidedLipschitzField F₁ ℓ) (hF₂ : IsOneSidedLipschitzField F₂ ℓ)
    (hdiff : ∀ t Z, ‖F₁ t Z - F₂ t Z‖ ≤ c * distLR k Z)
    (hA₁ : ODESolution F₁ A₁ 0 T) (hA₂ : ODESolution F₂ A₂ 0 T) (hT : 0 ≤ T) :
    ‖A₁ T - A₂ T‖ ≤ Real.exp (ℓ * T) * ‖A₁ 0 - A₂ 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp (ℓ * (T - s)) *
        (c * min (distLR k (A₁ s)) (distLR k (A₂ s))) := by
  have hc₁ : ContinuousOn (fun s => distLR k (A₁ s)) (Icc 0 T) :=
    (lipschitzWith_distLR k).continuous.comp_continuousOn hA₁.cont
  have hc₂ : ContinuousOn (fun s => distLR k (A₂ s)) (Icc 0 T) :=
    (lipschitzWith_distLR k).continuous.comp_continuousOn hA₂.cont
  have key := norm_sub_le_exp_mul_add_integral_of_oneSided (a := 0)
    (d := fun s => c * min (distLR k (A₁ s)) (distLR k (A₂ s))) hF₁ hF₂ hA₁ hA₂
    (continuousOn_const.mul (continuous_min.comp_continuousOn (hc₁.prodMk hc₂)))
    (fun t _ => by
      rw [zero_mul, zero_add]
      rcases min_cases (distLR k (A₁ t)) (distLR k (A₂ t)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact Or.inl (hdiff t (A₁ t))
      · exact Or.inr (hdiff t (A₂ t))) hT
  simpa only [add_zero] using key

/-! ### Fields with a Lipschitz remainder of the damping -/

/-- If `f₁ + μ·id` and `f₂ + μ·id` are `L`-Lipschitz and `f₁ = f₂` on the matrices of rank at
most `k`, then `‖f₁ Z - f₂ Z‖ ≤ 2 L dist(Z, M_{≤ k})`. -/
theorem norm_sub_le_two_mul_distLR_of_shift {f₁ f₂ : Matrix m n ℝ → Matrix m n ℝ} {L μ : ℝ}
    {k : ℕ} (h₁ : ∀ X Y, ‖f₁ X - f₁ Y + μ • (X - Y)‖ ≤ L * ‖X - Y‖)
    (h₂ : ∀ X Y, ‖f₂ X - f₂ Y + μ • (X - Y)‖ ≤ L * ‖X - Y‖)
    (heq : ∀ Y : Matrix m n ℝ, Y.rank ≤ k → f₁ Y = f₂ Y) (Z : Matrix m n ℝ) :
    ‖f₁ Z - f₂ Z‖ ≤ 2 * L * distLR k Z := by
  obtain ⟨Y, hY, hd⟩ := exists_best_approx k Z
  have e : f₁ Z - f₂ Z = (f₁ Z - f₁ Y + μ • (Z - Y)) - (f₂ Z - f₂ Y + μ • (Z - Y)) := by
    rw [heq Y hY]; abel
  have a1 := h₁ Z Y
  have a2 := h₂ Z Y
  have a3 := norm_sub_le (f₁ Z - f₁ Y + μ • (Z - Y)) (f₂ Z - f₂ Y + μ • (Z - Y))
  rw [← e] at a3
  rw [hd] at a1 a2
  linarith

/-- If `F + μ·id` is `L`-Lipschitz, then `F` is one-sided Lipschitz with constant `L - μ`. -/
theorem isOneSidedLipschitzField_of_shift {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {L μ : ℝ}
    (h : ∀ t X Y, ‖F t X - F t Y + μ • (X - Y)‖ ≤ L * ‖X - Y‖) :
    IsOneSidedLipschitzField F (L - μ) := by
  intro t X Y
  have h1 : ⟪F t X - F t Y + μ • (X - Y), X - Y⟫ ≤ L * ‖X - Y‖ * ‖X - Y‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h t X Y) (norm_nonneg _))
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
  nlinarith

/-- **Fields with an `L`-Lipschitz remainder of the damping `-μ Z`.** If `F₁ + μ·id` and
`F₂ + μ·id` are `L`-Lipschitz and `F₁ = F₂` on the matrices of rank at most `k`, then
`‖A₁(T) - A₂(T)‖ ≤ e^{(L-μ)T} ‖A₁(0) - A₂(0)‖ + ∫₀ᵀ e^{(L-μ)(T-s)} 2 L dist(A₂(s), M_{≤ k}) ds`. -/
theorem norm_sub_le_exp_mul_add_integral_distLR_of_shift
    {F₁ F₂ : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A₁ A₂ : ℝ → Matrix m n ℝ} {L μ T : ℝ} {k : ℕ}
    (h₁ : ∀ t X Y, ‖F₁ t X - F₁ t Y + μ • (X - Y)‖ ≤ L * ‖X - Y‖)
    (h₂ : ∀ t X Y, ‖F₂ t X - F₂ t Y + μ • (X - Y)‖ ≤ L * ‖X - Y‖)
    (heq : ∀ t (Y : Matrix m n ℝ), Y.rank ≤ k → F₁ t Y = F₂ t Y)
    (hA₁ : ODESolution F₁ A₁ 0 T) (hA₂ : ODESolution F₂ A₂ 0 T) (hT : 0 ≤ T) :
    ‖A₁ T - A₂ T‖ ≤ Real.exp ((L - μ) * T) * ‖A₁ 0 - A₂ 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp ((L - μ) * (T - s)) * (2 * L * distLR k (A₂ s)) :=
  norm_sub_le_exp_mul_add_integral_distLR_of_oneSided (isOneSidedLipschitzField_of_shift h₁)
    (fun t Z => norm_sub_le_two_mul_distLR_of_shift (h₁ t) (h₂ t) (heq t) Z) hA₁ hA₂ hT

/-- **Fields with an `L`-Lipschitz remainder of the damping, with the smaller distance.** If
`F₁ + μ·id` and `F₂ + μ·id` are `L`-Lipschitz and `F₁ = F₂` on the matrices of rank at most `k`,
then `‖A₁(T) - A₂(T)‖ ≤ e^{(L-μ)T} ‖A₁(0) - A₂(0)‖
+ ∫₀ᵀ e^{(L-μ)(T-s)} 2 L min(dist(A₁(s), M_{≤ k}), dist(A₂(s), M_{≤ k})) ds`. For `μ = 0` this is
the bound for two `L`-Lipschitz fields with the same values on `M_{≤ k}`. -/
theorem norm_sub_le_exp_mul_add_integral_min_distLR_of_shift
    {F₁ F₂ : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A₁ A₂ : ℝ → Matrix m n ℝ} {L μ T : ℝ} {k : ℕ}
    (h₁ : ∀ t X Y, ‖F₁ t X - F₁ t Y + μ • (X - Y)‖ ≤ L * ‖X - Y‖)
    (h₂ : ∀ t X Y, ‖F₂ t X - F₂ t Y + μ • (X - Y)‖ ≤ L * ‖X - Y‖)
    (heq : ∀ t (Y : Matrix m n ℝ), Y.rank ≤ k → F₁ t Y = F₂ t Y)
    (hA₁ : ODESolution F₁ A₁ 0 T) (hA₂ : ODESolution F₂ A₂ 0 T) (hT : 0 ≤ T) :
    ‖A₁ T - A₂ T‖ ≤ Real.exp ((L - μ) * T) * ‖A₁ 0 - A₂ 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp ((L - μ) * (T - s)) *
        (2 * L * min (distLR k (A₁ s)) (distLR k (A₂ s))) :=
  norm_sub_le_exp_mul_add_integral_min_distLR_of_oneSided (isOneSidedLipschitzField_of_shift h₁)
    (isOneSidedLipschitzField_of_shift h₂)
    (fun t Z => norm_sub_le_two_mul_distLR_of_shift (h₁ t) (h₂ t) (heq t) Z) hA₁ hA₂ hT

/-! ### Lipschitz and one-sided Lipschitz fields -/

/-- If `F` is `Λ`-Lipschitz and one-sided Lipschitz with constant `ℓ ≤ 0`, then `F - ℓ·id` is
Lipschitz with constant `√(Λ² - ℓ²)`. -/
theorem norm_sub_sub_smul_le_sqrt_mul {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {Λ ℓ : ℝ}
    (hF : IsLipschitzField F Λ) (hF' : IsOneSidedLipschitzField F ℓ) (hℓ : ℓ ≤ 0)
    (t : ℝ) (X Y : Matrix m n ℝ) :
    ‖F t X - F t Y + (-ℓ) • (X - Y)‖ ≤ Real.sqrt (Λ ^ 2 - ℓ ^ 2) * ‖X - Y‖ := by
  have h1 := hF t X Y
  have h2 := hF' t X Y
  have h3 : ‖F t X - F t Y‖ ^ 2 ≤ (Λ * ‖X - Y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq : ‖F t X - F t Y + (-ℓ) • (X - Y)‖ ^ 2 ≤ (Λ ^ 2 - ℓ ^ 2) * ‖X - Y‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow,
      sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left h2 (neg_nonneg.2 hℓ)]
  calc ‖F t X - F t Y + (-ℓ) • (X - Y)‖
      = Real.sqrt (‖F t X - F t Y + (-ℓ) • (X - Y)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((Λ ^ 2 - ℓ ^ 2) * ‖X - Y‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (Λ ^ 2 - ℓ ^ 2) * ‖X - Y‖ := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- **Lipschitz and one-sided Lipschitz fields.** If `F₁`, `F₂` are `Λ`-Lipschitz, one-sided
Lipschitz with constant `ℓ ≤ 0` and equal on the matrices of rank at most `k`, then
`‖A₁(T) - A₂(T)‖ ≤ e^{ℓT} ‖A₁(0) - A₂(0)‖ + ∫₀ᵀ e^{ℓ(T-s)} 2 √(Λ² - ℓ²) dist(A₂(s), M_{≤ k}) ds`. -/
theorem norm_sub_le_exp_mul_add_integral_sqrt_mul_distLR
    {F₁ F₂ : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A₁ A₂ : ℝ → Matrix m n ℝ} {Λ ℓ T : ℝ} {k : ℕ}
    (hF₁ : IsLipschitzField F₁ Λ) (hF₁' : IsOneSidedLipschitzField F₁ ℓ)
    (hF₂ : IsLipschitzField F₂ Λ) (hF₂' : IsOneSidedLipschitzField F₂ ℓ) (hℓ : ℓ ≤ 0)
    (heq : ∀ t (Y : Matrix m n ℝ), Y.rank ≤ k → F₁ t Y = F₂ t Y)
    (hA₁ : ODESolution F₁ A₁ 0 T) (hA₂ : ODESolution F₂ A₂ 0 T) (hT : 0 ≤ T) :
    ‖A₁ T - A₂ T‖ ≤ Real.exp (ℓ * T) * ‖A₁ 0 - A₂ 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp (ℓ * (T - s)) *
        (2 * Real.sqrt (Λ ^ 2 - ℓ ^ 2) * distLR k (A₂ s)) :=
  norm_sub_le_exp_mul_add_integral_distLR_of_oneSided hF₁'
    (fun t Z => norm_sub_le_two_mul_distLR_of_shift
      (norm_sub_sub_smul_le_sqrt_mul hF₁ hF₁' hℓ t) (norm_sub_sub_smul_le_sqrt_mul hF₂ hF₂' hℓ t)
      (heq t) Z) hA₁ hA₂ hT

/-! ### Curves with a defect, and evaluations on low-rank matrices -/

/-- **Curves with a defect of the size of the distance to the low-rank matrices.** Let `F` be
one-sided Lipschitz with constant `ℓ`, `A` a solution on `[0, T]`, and let `Z` have right
derivatives `Z'` with `‖Z'(t) - F(t, Z(t))‖ ≤ L dist(Z(t), M_{≤ k}) + η`. Then
`‖Z(T) - A(T)‖ ≤ e^{(ℓ+L)T} ‖Z(0) - A(0)‖ + ∫₀ᵀ e^{(ℓ+L)(T-s)} (L dist(A(s), M_{≤ k}) + η) ds`. -/
theorem norm_sub_le_exp_mul_add_integral_distLR_of_defect
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Z Z' : ℝ → Matrix m n ℝ} {ℓ L T η : ℝ} {k : ℕ}
    (hF : IsOneSidedLipschitzField F ℓ) (hL : 0 ≤ L)
    (hA : ODESolution F A 0 T) (hZc : ContinuousOn Z (Icc 0 T))
    (hZ : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt Z (Z' t) (Ici t) t)
    (hdef : ∀ t ∈ Ico (0 : ℝ) T, ‖Z' t - F t (Z t)‖ ≤ L * distLR k (Z t) + η)
    (hT : 0 ≤ T) :
    ‖Z T - A T‖ ≤ Real.exp ((ℓ + L) * T) * ‖Z 0 - A 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp ((ℓ + L) * (T - s)) * (L * distLR k (A s) + η) := by
  refine norm_sub_le_exp_mul_add_integral_of_oneSided_of_defect (a := L)
    (δ := fun s => L * distLR k (A s) + η) hF hA hZc hZ
    ((continuousOn_const.mul ((lipschitzWith_distLR k).continuous.comp_continuousOn
      hA.cont)).add continuousOn_const) (fun t ht => ?_) hT
  have h1 := hdef t ht
  have h2 := mul_le_mul_of_nonneg_left (distLR_le_add (r := k) (Z t) (A t)) hL
  rw [mul_add] at h2
  linarith

/-- **The relaxed evaluation.** If `F + μ·id` is `L`-Lipschitz and `W` is at the distance
`dist(Z, M_{≤ k})` from `Z` (a best approximation), then the velocity `F(t, W) + μ (W - Z)`, which
uses the field at `W` only, differs from `F(t, Z)` by at most `L dist(Z, M_{≤ k})`. -/
theorem norm_add_smul_sub_le_mul_distLR {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {L μ : ℝ} {k : ℕ}
    (h : ∀ t X Y, ‖F t X - F t Y + μ • (X - Y)‖ ≤ L * ‖X - Y‖) (t : ℝ) {Z W : Matrix m n ℝ}
    (hW : ‖W - Z‖ = distLR k Z) :
    ‖F t W + μ • (W - Z) - F t Z‖ ≤ L * distLR k Z := by
  have e : F t W + μ • (W - Z) - F t Z = F t W - F t Z + μ • (W - Z) := by abel
  rw [e, ← hW]
  exact h t W Z

end LeanDLRA.DissipativeInformationBound

/-! ### The pair that attains the rate and the constant -/

namespace LeanDLRA.DissipativeInformationBoundExample

open LeanDLRA.InformationLowerBound LeanDLRA.InformationLowerBoundExample
open LeanDLRA.DissipativeInformationBound

/-- The field `F_c(t, Z) = μ a e₁e₁ᵀ + e₂e₂ᵀ - μ Z + c dist(Z, M_{≤ 1}) e₂e₂ᵀ`: the perturbation
acts on the neglected mode. -/
noncomputable def feedField (μ a c : ℝ) (_ : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (μ * a) • dirW + dirB - μ • Z + (c * distLR 1 Z) • dirB

/-- The solution `y(t) = (1 - e^{-νt}) / ν` of `y' = 1 - ν y`, `y(0) = 0`. -/
noncomputable def feedY (ν t : ℝ) : ℝ := (1 - Real.exp (-(ν * t))) / ν

/-- The curve `A_c(t) = diag(a, y_{μ-c}(t))`. -/
noncomputable def feedSol (μ a c t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  a • dirW + feedY (μ - c) t • dirB

lemma feedY_zero (ν : ℝ) : feedY ν 0 = 0 := by simp [feedY]

lemma feedY_nonneg {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) : 0 ≤ feedY ν t := by
  have h : Real.exp (-(ν * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  exact div_nonneg (by linarith) hν.le

lemma feedY_le {ν : ℝ} (hν : 0 < ν) (t : ℝ) : feedY ν t ≤ 1 / ν := by
  have h := Real.exp_pos (-(ν * t))
  exact div_le_div_of_nonneg_right (by linarith) hν.le

lemma hasDerivAt_feedY {ν : ℝ} (hν : ν ≠ 0) (t : ℝ) :
    HasDerivAt (feedY ν) (1 - ν * feedY ν t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(ν * s)) (-(ν * 1)) t :=
    ((hasDerivAt_id' t).const_mul ν).neg
  have h2 : HasDerivAt (fun s : ℝ => (1 - Real.exp (-(ν * s))) / ν)
      (-(Real.exp (-(ν * t)) * -(ν * 1)) / ν) t := ((h1.exp.const_sub 1).div_const ν)
  refine h2.congr_deriv ?_
  rw [feedY]
  field_simp
  ring

lemma continuous_feedY {ν : ℝ} (hν : ν ≠ 0) : Continuous (feedY ν) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_feedY hν t).continuousAt

lemma feedSol_eq_diagonal (μ a c t : ℝ) :
    feedSol μ a c t = Matrix.diagonal ![a, feedY (μ - c) t] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [feedSol, dirW, dirB]

/-- The fields do not depend on `c` on matrices of rank at most one. -/
theorem feedField_of_rank_le (μ a c c' t : ℝ) {Z : Matrix (Fin 2) (Fin 2) ℝ} (hZ : Z.rank ≤ 1) :
    feedField μ a c t Z = feedField μ a c' t Z := by
  rw [feedField, feedField, distLR_eq_zero_of_rank_le hZ, mul_zero, mul_zero]

/-- `F_c + μ·id` is Lipschitz with constant `|c|`. -/
theorem norm_feedField_sub_add_smul_le (μ a c t : ℝ) (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖feedField μ a c t X - feedField μ a c t Y + μ • (X - Y)‖ ≤ |c| * ‖X - Y‖ := by
  have e : feedField μ a c t X - feedField μ a c t Y + μ • (X - Y) =
      (c * (distLR 1 X - distLR 1 Y)) • dirB := by
    rw [feedField, feedField, mul_sub, sub_smul, smul_sub]
    abel
  rw [e, norm_smul, norm_dirB, mul_one, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_distLR_sub_le X Y) (abs_nonneg c)

/-- The start `A_c(0) = a e₁e₁ᵀ` does not depend on `c`. -/
theorem feedSol_zero (μ a c c' : ℝ) : feedSol μ a c 0 = feedSol μ a c' 0 := by
  simp [feedSol, feedY_zero]

/-- The start has rank at most one. -/
theorem rank_feedSol_zero (μ a c : ℝ) : (feedSol μ a c 0).rank ≤ 1 := by
  have e : feedSol μ a c 0 = pairSol a 0 0 := by simp [feedSol, feedY_zero, pairSol]
  rw [e]
  exact rank_pairSol_zero a 0

/-- Along the curve the distance to the matrices of rank at most one is `y_{μ-c}(t)`, if
`c < μ` and `1 / (μ - c) ≤ a`. -/
theorem distLR_feedSol {μ a c t : ℝ} (hc : c < μ) (ha : 1 / (μ - c) ≤ a) (ht : 0 ≤ t) :
    distLR 1 (feedSol μ a c t) = feedY (μ - c) t := by
  rw [feedSol_eq_diagonal]
  exact distLR_one_diagonal (feedY_nonneg (sub_pos.2 hc) ht)
    ((feedY_le (sub_pos.2 hc) t).trans ha)

lemma hasDerivAt_feedSol {μ c : ℝ} (hc : c < μ) (a t : ℝ) :
    HasDerivAt (feedSol μ a c) ((1 - (μ - c) * feedY (μ - c) t) • dirB) t :=
  ((hasDerivAt_feedY (sub_pos.2 hc).ne' t).smul_const dirB).const_add (a • dirW)

/-- **The exact solutions.** `A_c(t) = diag(a, y_{μ-c}(t))` solves `y' = F_c(t, y)` on `[0, T]`
for every `T`, if `c < μ` and `1 / (μ - c) ≤ a`. -/
theorem odeSolution_feedSol {μ a c : ℝ} (hc : c < μ) (ha : 1 / (μ - c) ≤ a) (T : ℝ) :
    ODESolution (feedField μ a c) (feedSol μ a c) 0 T where
  cont := fun t _ => (hasDerivAt_feedSol hc a t).continuousAt.continuousWithinAt
  deriv t ht := by
    have e : feedField μ a c t (feedSol μ a c t) =
        (1 - (μ - c) * feedY (μ - c) t) • dirB := by
      rw [feedField, distLR_feedSol hc ha ht.1, feedSol]
      module
    rw [e]
    exact (hasDerivAt_feedSol hc a t).hasDerivWithinAt

/-- The difference of the two neglected modes is the weighted integral of the smaller one:
`y_{μ-L}(T) - y_{μ+L}(T) = ∫₀ᵀ e^{(L-μ)(T-s)} 2 L y_{μ+L}(s) ds`. -/
theorem feedY_sub_feedY_eq_integral {μ L : ℝ} (hL : 0 ≤ L) (hLμ : L < μ) (T : ℝ) :
    feedY (μ - L) T - feedY (μ + L) T =
      ∫ s in (0 : ℝ)..T, Real.exp ((L - μ) * (T - s)) * (2 * L * feedY (μ + L) s) := by
  have hm : μ - L ≠ 0 := (sub_pos.2 hLμ).ne'
  have hp : μ + L ≠ 0 := (by linarith : 0 < μ + L).ne'
  have hd : ∀ s : ℝ, HasDerivAt
      (fun s => Real.exp ((L - μ) * (T - s)) * (feedY (μ - L) s - feedY (μ + L) s))
      (Real.exp ((L - μ) * (T - s)) * (2 * L * feedY (μ + L) s)) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => (L - μ) * (T - s)) (-(L - μ)) s := by
      simpa using ((hasDerivAt_id s).const_sub T).const_mul (L - μ)
    have h2 := h1.exp.mul ((hasDerivAt_feedY hm s).sub (hasDerivAt_feedY hp s))
    refine h2.congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hcont : Continuous fun s : ℝ =>
      Real.exp ((L - μ) * (T - s)) * (2 * L * feedY (μ + L) s) :=
    (Real.continuous_exp.comp (by fun_prop)).mul (continuous_const.mul (continuous_feedY hp))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hcont.intervalIntegrable _ _)]
  simp [feedY_zero]

/-- **The bound is attained.** For `0 ≤ L < μ` and `1 / (μ - L) ≤ a` the two solutions satisfy
`‖A_L(T) - A_{-L}(T)‖ = ∫₀ᵀ e^{(L-μ)(T-s)} 2 L dist(A_{-L}(s), M_{≤ 1}) ds`: equality in
`norm_sub_le_exp_mul_add_integral_distLR_of_shift`. -/
theorem norm_feedSol_sub_eq_integral {μ a L T : ℝ} (hL : 0 ≤ L) (hLμ : L < μ)
    (ha : 1 / (μ - L) ≤ a) (hT : 0 ≤ T) :
    ‖feedSol μ a L T - feedSol μ a (-L) T‖ =
      ∫ s in (0 : ℝ)..T, Real.exp ((L - μ) * (T - s)) *
        (2 * L * distLR 1 (feedSol μ a (-L) s)) := by
  have hμ : 0 < μ - L := sub_pos.2 hLμ
  have ha' : 1 / (μ - -L) ≤ a :=
    (one_div_le_one_div_of_le hμ (by linarith)).trans ha
  have hint : ∫ s in (0 : ℝ)..T, Real.exp ((L - μ) * (T - s)) *
      (2 * L * distLR 1 (feedSol μ a (-L) s)) =
      ∫ s in (0 : ℝ)..T, Real.exp ((L - μ) * (T - s)) * (2 * L * feedY (μ + L) s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT] at hs
    rw [distLR_feedSol (by linarith) ha' hs.1, sub_neg_eq_add]
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..T, Real.exp ((L - μ) * (T - s)) *
      (2 * L * feedY (μ + L) s) :=
    intervalIntegral.integral_nonneg hT fun s hs =>
      mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (by linarith) (feedY_nonneg (by linarith) hs.1))
  have e : feedSol μ a L T - feedSol μ a (-L) T =
      (feedY (μ - L) T - feedY (μ + L) T) • dirB := by
    rw [feedSol, feedSol, sub_neg_eq_add, sub_smul]
    abel
  rw [hint, e, norm_smul, norm_dirB, mul_one, feedY_sub_feedY_eq_integral hL hLμ T,
    Real.norm_of_nonneg hnn]

/-- The pair satisfies the hypotheses of `norm_sub_le_exp_mul_add_integral_distLR_of_shift`, and
its conclusion holds with equality (the starts are equal). -/
theorem norm_feedSol_sub_le_of_shift {μ a L T : ℝ} (hL : 0 ≤ L) (hLμ : L < μ)
    (ha : 1 / (μ - L) ≤ a) (hT : 0 ≤ T) :
    ‖feedSol μ a L T - feedSol μ a (-L) T‖ ≤
      Real.exp ((L - μ) * T) * ‖feedSol μ a L 0 - feedSol μ a (-L) 0‖ +
        ∫ s in (0 : ℝ)..T, Real.exp ((L - μ) * (T - s)) *
          (2 * L * distLR 1 (feedSol μ a (-L) s)) := by
  have hμ : 0 < μ - L := sub_pos.2 hLμ
  have ha' : 1 / (μ - -L) ≤ a :=
    (one_div_le_one_div_of_le hμ (by linarith)).trans ha
  refine norm_sub_le_exp_mul_add_integral_distLR_of_shift (k := 1)
    (fun t X Y => ?_) (fun t X Y => ?_)
    (fun t Y hY => feedField_of_rank_le μ a L (-L) t hY)
    (odeSolution_feedSol hLμ ha T) (odeSolution_feedSol (by linarith) ha' T) hT
  · simpa [abs_of_nonneg hL] using norm_feedField_sub_add_smul_le μ a L t X Y
  · simpa [abs_of_nonneg hL] using norm_feedField_sub_add_smul_le μ a (-L) t X Y

/-- The hypotheses of `norm_sub_le_exp_mul_add_integral_distLR_of_shift` hold for the pair with
`μ = 2`, `L = 1`, `a = 1`, `T = 1`. -/
example : ‖feedSol 2 1 1 1 - feedSol 2 1 (-1) 1‖ ≤
    Real.exp ((1 - 2) * 1) * ‖feedSol 2 1 1 0 - feedSol 2 1 (-1) 0‖ +
      ∫ s in (0 : ℝ)..1, Real.exp ((1 - 2) * (1 - s)) *
        (2 * 1 * distLR 1 (feedSol 2 1 (-1) s)) :=
  norm_feedSol_sub_le_of_shift zero_le_one one_lt_two (by norm_num) zero_le_one

/-- **Lower bound with the one-sided weight.** Let the output `Φ F` depend on `F` only through
the values of `F` at matrices of rank at most one. For the two fields `F_L`, `F_{-L}`
(`0 ≤ L < μ`; equal on `M_{≤ 1}`, `F_{±L} + μ·id` `L`-Lipschitz, the same start of rank one) the
error at time `T` is at least `∫₀ᵀ e^{(L-μ)(T-s)} L dist(A_{-L}(s), M_{≤ 1}) ds` for one of them. -/
theorem integral_exp_distLR_feedSol_le_max_error {μ a L T : ℝ} (hL : 0 ≤ L) (hLμ : L < μ)
    (ha : 1 / (μ - L) ≤ a) (hT : 0 ≤ T)
    (Φ : (ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (hΦ : ∀ F G : ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ t (Z : Matrix (Fin 2) (Fin 2) ℝ), Z.rank ≤ 1 → F t Z = G t Z) → Φ F = Φ G) :
    ∫ s in (0 : ℝ)..T, Real.exp ((L - μ) * (T - s)) * (L * distLR 1 (feedSol μ a (-L) s)) ≤
      max ‖Φ (feedField μ a L) - feedSol μ a L T‖
        ‖Φ (feedField μ a (-L)) - feedSol μ a (-L) T‖ := by
  have h := half_norm_sub_le_max_error
    (S := {p : ℝ × Matrix (Fin 2) (Fin 2) ℝ | p.2.rank ≤ 1}) Φ
    (fun F G hFG => hΦ F G fun t Z hZ => hFG (t, Z) hZ)
    (F₁ := feedField μ a L) (F₂ := feedField μ a (-L))
    (fun p hp => feedField_of_rank_le μ a L (-L) p.1 hp)
    (feedSol μ a L T) (feedSol μ a (-L) T)
  rw [norm_feedSol_sub_eq_integral hL hLμ ha hT] at h
  have e : ∫ s in (0 : ℝ)..T, Real.exp ((L - μ) * (T - s)) *
      (2 * L * distLR 1 (feedSol μ a (-L) s)) =
      2 * ∫ s in (0 : ℝ)..T, Real.exp ((L - μ) * (T - s)) *
        (L * distLR 1 (feedSol μ a (-L) s)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  rw [e] at h
  linarith

/-- The hypotheses hold for `μ = 2`, `L = 1`, `a = 1`, `T = 1`. -/
example : ‖feedSol 2 1 1 1 - feedSol 2 1 (-1) 1‖ =
    ∫ s in (0 : ℝ)..1, Real.exp ((1 - 2) * (1 - s)) *
      (2 * 1 * distLR 1 (feedSol 2 1 (-1) s)) :=
  norm_feedSol_sub_eq_integral zero_le_one one_lt_two (by norm_num) zero_le_one

/-- `F_c` is Lipschitz with constant `|μ| + |c|`. -/
theorem isLipschitzField_feedField (μ a c : ℝ) :
    IsLipschitzField (feedField μ a c) (|μ| + |c|) := by
  intro t X Y
  have h1 := norm_feedField_sub_add_smul_le μ a c t X Y
  have h2 : ‖feedField μ a c t X - feedField μ a c t Y‖ ≤
      ‖feedField μ a c t X - feedField μ a c t Y + μ • (X - Y)‖ + ‖μ • (X - Y)‖ := by
    have h := norm_sub_le (feedField μ a c t X - feedField μ a c t Y + μ • (X - Y))
      (μ • (X - Y))
    rwa [add_sub_cancel_right] at h
  rw [norm_smul, Real.norm_eq_abs] at h2
  linarith

/-- `F_c` is one-sided Lipschitz with constant `|c| - μ`. -/
theorem isOneSidedLipschitzField_feedField (μ a c : ℝ) :
    IsOneSidedLipschitzField (feedField μ a c) (|c| - μ) :=
  isOneSidedLipschitzField_of_shift (norm_feedField_sub_add_smul_le μ a c)

/-- The pair is an instance of `norm_sub_le_exp_mul_add_integral_sqrt_mul_distLR` with
`Λ = μ + L` and `ℓ = L - μ`. -/
theorem norm_feedSol_sub_le_sqrt {μ a L T : ℝ} (hL : 0 ≤ L) (hLμ : L < μ)
    (ha : 1 / (μ - L) ≤ a) (hT : 0 ≤ T) :
    ‖feedSol μ a L T - feedSol μ a (-L) T‖ ≤
      Real.exp ((L - μ) * T) * ‖feedSol μ a L 0 - feedSol μ a (-L) 0‖ +
        ∫ s in (0 : ℝ)..T, Real.exp ((L - μ) * (T - s)) *
          (2 * Real.sqrt ((μ + L) ^ 2 - (L - μ) ^ 2) * distLR 1 (feedSol μ a (-L) s)) := by
  have hμ : 0 < μ - L := sub_pos.2 hLμ
  have ha' : 1 / (μ - -L) ≤ a :=
    (one_div_le_one_div_of_le hμ (by linarith)).trans ha
  have hμ0 : |μ| = μ := abs_of_nonneg (by linarith)
  have hl1 : IsLipschitzField (feedField μ a L) (μ + L) := by
    have h := isLipschitzField_feedField μ a L
    rwa [hμ0, abs_of_nonneg hL] at h
  have hl2 : IsLipschitzField (feedField μ a (-L)) (μ + L) := by
    have h := isLipschitzField_feedField μ a (-L)
    rwa [hμ0, abs_neg, abs_of_nonneg hL] at h
  have ho1 : IsOneSidedLipschitzField (feedField μ a L) (L - μ) := by
    have h := isOneSidedLipschitzField_feedField μ a L
    rwa [abs_of_nonneg hL] at h
  have ho2 : IsOneSidedLipschitzField (feedField μ a (-L)) (L - μ) := by
    have h := isOneSidedLipschitzField_feedField μ a (-L)
    rwa [abs_neg, abs_of_nonneg hL] at h
  exact norm_sub_le_exp_mul_add_integral_sqrt_mul_distLR (k := 1) hl1 ho1 hl2 ho2 (by linarith)
    (fun t Y hY => feedField_of_rank_le μ a L (-L) t hY)
    (odeSolution_feedSol hLμ ha T) (odeSolution_feedSol (by linarith) ha' T) hT

/-- The hypotheses of `norm_sub_le_exp_mul_add_integral_sqrt_mul_distLR` hold for the pair with
`μ = 2`, `L = 1`, `a = 1`, `T = 1` (`Λ = 3`, `ℓ = -1`). -/
example : ‖feedSol 2 1 1 1 - feedSol 2 1 (-1) 1‖ ≤
    Real.exp ((1 - 2) * 1) * ‖feedSol 2 1 1 0 - feedSol 2 1 (-1) 0‖ +
      ∫ s in (0 : ℝ)..1, Real.exp ((1 - 2) * (1 - s)) *
        (2 * Real.sqrt ((2 + 1) ^ 2 - (1 - 2) ^ 2) * distLR 1 (feedSol 2 1 (-1) s)) :=
  norm_feedSol_sub_le_sqrt zero_le_one one_lt_two (by norm_num) zero_le_one

/-- The hypotheses of `norm_sub_le_exp_mul_add_integral_min_distLR_of_shift` hold for the pair
with `μ = 2`, `L = 1`, `a = 1`, `T = 1`. -/
example : ‖feedSol 2 1 1 1 - feedSol 2 1 (-1) 1‖ ≤
    Real.exp ((1 - 2) * 1) * ‖feedSol 2 1 1 0 - feedSol 2 1 (-1) 0‖ +
      ∫ s in (0 : ℝ)..1, Real.exp ((1 - 2) * (1 - s)) *
        (2 * 1 * min (distLR 1 (feedSol 2 1 1 s)) (distLR 1 (feedSol 2 1 (-1) s))) := by
  have hs : ∀ c : ℝ, |c| = 1 → ∀ t X Y,
      ‖feedField 2 1 c t X - feedField 2 1 c t Y + (2 : ℝ) • (X - Y)‖ ≤ 1 * ‖X - Y‖ :=
    fun c hc t X Y => by simpa [hc] using norm_feedField_sub_add_smul_le 2 1 c t X Y
  exact norm_sub_le_exp_mul_add_integral_min_distLR_of_shift (k := 1) (hs 1 abs_one)
    (hs (-1) (by rw [abs_neg, abs_one]))
    (fun t Y hY => feedField_of_rank_le 2 1 1 (-1) t hY)
    (odeSolution_feedSol one_lt_two (by norm_num) 1)
    (odeSolution_feedSol (by norm_num) (by norm_num) 1) zero_le_one

/-- The hypotheses of `norm_sub_le_exp_mul_add_integral_min_distLR_of_oneSided` hold for the pair
with `μ = 2`, `L = 1`, `a = 1`, `T = 1`: both fields one-sided with `ℓ = -1`, and `c = 2`. -/
example : ‖feedSol 2 1 1 1 - feedSol 2 1 (-1) 1‖ ≤
    Real.exp (-1 * 1) * ‖feedSol 2 1 1 0 - feedSol 2 1 (-1) 0‖ +
      ∫ s in (0 : ℝ)..1, Real.exp (-1 * (1 - s)) *
        (2 * min (distLR 1 (feedSol 2 1 1 s)) (distLR 1 (feedSol 2 1 (-1) s))) := by
  have hs : ∀ c : ℝ, |c| = 1 → ∀ t X Y,
      ‖feedField 2 1 c t X - feedField 2 1 c t Y + (2 : ℝ) • (X - Y)‖ ≤ 1 * ‖X - Y‖ :=
    fun c hc t X Y => by simpa [hc] using norm_feedField_sub_add_smul_le 2 1 c t X Y
  have h1 := hs 1 abs_one
  have h2 := hs (-1) (by rw [abs_neg, abs_one])
  have ho : ∀ c : ℝ, |c| = 1 → IsOneSidedLipschitzField (feedField 2 1 c) (-1) := fun c hc => by
    have h := isOneSidedLipschitzField_of_shift (hs c hc)
    norm_num at h
    exact h
  exact norm_sub_le_exp_mul_add_integral_min_distLR_of_oneSided (k := 1) (ho 1 abs_one)
    (ho (-1) (by rw [abs_neg, abs_one]))
    (fun t Z => by
      have h := norm_sub_le_two_mul_distLR_of_shift (h1 t) (h2 t)
        (fun Y hY => feedField_of_rank_le 2 1 1 (-1) t hY) Z
      norm_num at h
      exact h)
    (odeSolution_feedSol one_lt_two (by norm_num) 1)
    (odeSolution_feedSol (by norm_num) (by norm_num) 1) zero_le_one

/-- The hypotheses of `norm_sub_le_exp_mul_add_integral_distLR_of_oneSided` hold for the pair
with `μ = 2`, `L = 1`, `a = 1`, `T = 1`: `ℓ = -1` and `c = 2`. -/
example : ‖feedSol 2 1 1 1 - feedSol 2 1 (-1) 1‖ ≤
    Real.exp ((1 - 2) * 1) * ‖feedSol 2 1 1 0 - feedSol 2 1 (-1) 0‖ +
      ∫ s in (0 : ℝ)..1, Real.exp ((1 - 2) * (1 - s)) *
        (2 * 1 * distLR 1 (feedSol 2 1 (-1) s)) := by
  have hs : ∀ c : ℝ, |c| = 1 → ∀ t X Y,
      ‖feedField 2 1 c t X - feedField 2 1 c t Y + (2 : ℝ) • (X - Y)‖ ≤ 1 * ‖X - Y‖ :=
    fun c hc t X Y => by simpa [hc] using norm_feedField_sub_add_smul_le 2 1 c t X Y
  have h1 := hs 1 abs_one
  have h2 := hs (-1) (by rw [abs_neg, abs_one])
  exact norm_sub_le_exp_mul_add_integral_distLR_of_oneSided (k := 1)
    (isOneSidedLipschitzField_of_shift h1)
    (fun t Z => norm_sub_le_two_mul_distLR_of_shift (h1 t) (h2 t)
      (fun Y hY => feedField_of_rank_le 2 1 1 (-1) t hY) Z)
    (odeSolution_feedSol one_lt_two (by norm_num) 1)
    (odeSolution_feedSol (by norm_num) (by norm_num) 1) zero_le_one

/-- The matrix `a e₁e₁ᵀ` of rank one is at the distance `dist(A₀(t), M_{≤ 1})` from the
unperturbed solution `A₀(t) = diag(a, y_μ(t))`. -/
theorem norm_smul_dirW_sub_feedSol {μ a t : ℝ} (hμ : 0 < μ) (ha : 1 / μ ≤ a) (ht : 0 ≤ t) :
    ‖a • dirW - feedSol μ a 0 t‖ = distLR 1 (feedSol μ a 0 t) := by
  have ha' : 1 / (μ - 0) ≤ a := by rwa [sub_zero]
  rw [distLR_feedSol hμ ha' ht, feedSol, sub_add_cancel_left, norm_neg, norm_smul, norm_dirB,
    mul_one, sub_zero, Real.norm_of_nonneg (feedY_nonneg hμ ht)]

/-- **The relaxed evaluation on the pair.** The unperturbed solution `A₀(t) = diag(a, y_μ(t))`
has the velocity `F_c(t, W) + μ (W - A₀(t))` with the best approximation `W = a e₁e₁ᵀ`, for every
`c`: it is the curve of the relaxed evaluation for both fields of the pair. -/
theorem hasDerivAt_feedSol_zero_relaxed {μ : ℝ} (hμ : 0 < μ) (a c t : ℝ) :
    HasDerivAt (feedSol μ a 0)
      (feedField μ a c t (a • dirW) + μ • (a • dirW - feedSol μ a 0 t)) t := by
  have hr : (a • dirW).rank ≤ 1 := by
    have e : a • dirW = pairSol a 0 0 := by simp [pairSol]
    rw [e]
    exact rank_pairSol_zero a 0
  have e : feedField μ a c t (a • dirW) + μ • (a • dirW - feedSol μ a 0 t) =
      (1 - (μ - 0) * feedY (μ - 0) t) • dirB := by
    rw [feedField, distLR_eq_zero_of_rank_le hr, feedSol]
    module
  rw [e]
  exact hasDerivAt_feedSol hμ a t

/-- The relaxed evaluation on the pair is an instance of
`norm_sub_le_exp_mul_add_integral_distLR_of_defect` with the rate `2L - μ`: for `0 ≤ L < μ` and
`1 / (μ - L) ≤ a`, and `c = L` or `c = -L`,
`‖A₀(T) - A_c(T)‖ ≤ ∫₀ᵀ e^{(2L-μ)(T-s)} L dist(A_c(s), M_{≤ 1}) ds`. -/
theorem norm_feedSol_zero_sub_le {μ a L c T : ℝ} (hL : 0 ≤ L) (hLμ : L < μ)
    (ha : 1 / (μ - L) ≤ a) (hT : 0 ≤ T) (hc : c = L ∨ c = -L) :
    ‖feedSol μ a 0 T - feedSol μ a c T‖ ≤
      ∫ s in (0 : ℝ)..T, Real.exp ((2 * L - μ) * (T - s)) *
        (L * distLR 1 (feedSol μ a c s)) := by
  have hμ : 0 < μ := by linarith
  have hcμ : c < μ := by rcases hc with rfl | rfl <;> linarith
  have hca : 1 / (μ - c) ≤ a := by
    rcases hc with rfl | rfl
    · exact ha
    · exact (one_div_le_one_div_of_le (sub_pos.2 hLμ) (by linarith)).trans ha
  have ha0 : 1 / μ ≤ a := (one_div_le_one_div_of_le (sub_pos.2 hLμ) (by linarith)).trans ha
  have hcabs : |c| = L := by
    rcases hc with rfl | rfl
    · exact abs_of_nonneg hL
    · rw [abs_neg, abs_of_nonneg hL]
  have hs : ∀ t X Y, ‖feedField μ a c t X - feedField μ a c t Y + μ • (X - Y)‖ ≤
      L * ‖X - Y‖ := fun t X Y => by
    simpa [hcabs] using norm_feedField_sub_add_smul_le μ a c t X Y
  have key := norm_sub_le_exp_mul_add_integral_distLR_of_defect (k := 1) (η := 0)
    (Z' := fun t => feedField μ a c t (a • dirW) + μ • (a • dirW - feedSol μ a 0 t))
    (isOneSidedLipschitzField_of_shift hs) hL (odeSolution_feedSol hcμ hca T)
    (fun t _ => (hasDerivAt_feedSol hμ a t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_feedSol_zero_relaxed hμ a c t).hasDerivWithinAt)
    (fun t ht => by
      rw [add_zero]
      exact norm_add_smul_sub_le_mul_distLR hs t (norm_smul_dirW_sub_feedSol hμ ha0 ht.1)) hT
  rw [feedSol_zero μ a 0 c, sub_self, norm_zero, mul_zero, zero_add] at key
  have hint : ∫ s in (0 : ℝ)..T, Real.exp ((L - μ + L) * (T - s)) *
      (L * distLR 1 (feedSol μ a c s) + 0) =
      ∫ s in (0 : ℝ)..T, Real.exp ((2 * L - μ) * (T - s)) *
        (L * distLR 1 (feedSol μ a c s)) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [add_zero]
    congr 2
    ring
  rwa [hint] at key

/-- The relaxed evaluation on the pair for `μ = 2`, `L = 1`, `a = 1`, `T = 1`, `c = -1`. -/
example : ‖feedSol 2 1 0 1 - feedSol 2 1 (-1) 1‖ ≤
    ∫ s in (0 : ℝ)..1, Real.exp ((2 * 1 - 2) * (1 - s)) *
      (1 * distLR 1 (feedSol 2 1 (-1) s)) :=
  norm_feedSol_zero_sub_le zero_le_one one_lt_two (by norm_num) zero_le_one (Or.inr rfl)

/-! ### Rank zero: the constant for Lipschitz and one-sided Lipschitz fields -/

/-- The rotation by a right angle of the plane, acting on rows of length two. -/
noncomputable def quarterTurn : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- The linear field `Z ↦ ℓ Z + c Z J` on `1 × 2` matrices, `J` the rotation by a right angle. -/
noncomputable def turnField (ℓ c : ℝ) (_ : ℝ) (Z : Matrix (Fin 1) (Fin 2) ℝ) :
    Matrix (Fin 1) (Fin 2) ℝ :=
  ℓ • Z + c • (Z * quarterTurn)

lemma mul_quarterTurn_zero (Z : Matrix (Fin 1) (Fin 2) ℝ) : (Z * quarterTurn) 0 0 = -Z 0 1 := by
  simp [quarterTurn, Matrix.mul_apply, Fin.sum_univ_two]

lemma mul_quarterTurn_one (Z : Matrix (Fin 1) (Fin 2) ℝ) : (Z * quarterTurn) 0 1 = Z 0 0 := by
  simp [quarterTurn, Matrix.mul_apply, Fin.sum_univ_two]

lemma norm_mul_quarterTurn (Z : Matrix (Fin 1) (Fin 2) ℝ) : ‖Z * quarterTurn‖ = ‖Z‖ := by
  have h : ‖Z * quarterTurn‖ ^ 2 = ‖Z‖ ^ 2 := by
    rw [Frobenius.norm_sq_eq_sum, Frobenius.norm_sq_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_two, Fin.sum_univ_two, mul_quarterTurn_zero, mul_quarterTurn_one]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (Z * quarterTurn)), h, Real.sqrt_sq (norm_nonneg Z)]

lemma inner_mul_quarterTurn (Z : Matrix (Fin 1) (Fin 2) ℝ) : ⟪Z * quarterTurn, Z⟫ = 0 := by
  rw [Frobenius.inner_def, Fin.sum_univ_one, Fin.sum_univ_two, mul_quarterTurn_zero,
    mul_quarterTurn_one]
  ring

lemma turnField_sub (ℓ c t : ℝ) (X Y : Matrix (Fin 1) (Fin 2) ℝ) :
    turnField ℓ c t X - turnField ℓ c t Y = ℓ • (X - Y) + c • ((X - Y) * quarterTurn) := by
  rw [turnField, turnField, Matrix.sub_mul, smul_sub, smul_sub]
  abel

/-- The field `Z ↦ ℓ Z + c Z J` is one-sided Lipschitz with constant `ℓ`. -/
theorem isOneSidedLipschitzField_turnField (ℓ c : ℝ) :
    IsOneSidedLipschitzField (turnField ℓ c) ℓ := by
  intro t X Y
  rw [turnField_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_mul_quarterTurn, real_inner_self_eq_norm_sq, mul_zero, add_zero]

/-- The field `Z ↦ ℓ Z + c Z J` is Lipschitz with constant `√(ℓ² + c²)`. -/
theorem isLipschitzField_turnField (ℓ c : ℝ) :
    IsLipschitzField (turnField ℓ c) (Real.sqrt (ℓ ^ 2 + c ^ 2)) := by
  intro t X Y
  have h : ‖turnField ℓ c t X - turnField ℓ c t Y‖ ^ 2 = (ℓ ^ 2 + c ^ 2) * ‖X - Y‖ ^ 2 := by
    rw [turnField_sub, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm, inner_mul_quarterTurn, norm_smul, norm_smul, norm_mul_quarterTurn,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (turnField ℓ c t X - turnField ℓ c t Y)), h,
    Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The fields with `c` and `-c` differ by `2 c dist(Z, M_{≤ 0})` at every `Z` (`c ≥ 0`). -/
theorem norm_turnField_sub_turnField {c : ℝ} (hc : 0 ≤ c) (ℓ t : ℝ)
    (Z : Matrix (Fin 1) (Fin 2) ℝ) :
    ‖turnField ℓ c t Z - turnField ℓ (-c) t Z‖ = 2 * c * distLR 0 Z := by
  have e : turnField ℓ c t Z - turnField ℓ (-c) t Z = (2 * c) • (Z * quarterTurn) := by
    rw [turnField, turnField, two_mul, add_smul, neg_smul]
    abel
  rw [e, norm_smul, norm_mul_quarterTurn, distLR_zero, Real.norm_of_nonneg (by positivity)]

/-- **The constant `2 √(Λ² - ℓ²)` is attained for rank zero.** For `ℓ ≤ 0` and `|ℓ| ≤ Λ` the two
fields `Z ↦ ℓ Z ± √(Λ² - ℓ²) Z J` are `Λ`-Lipschitz, one-sided Lipschitz with constant `ℓ`, equal
on the matrices of rank at most `0`, and differ by `2 √(Λ² - ℓ²) dist(Z, M_{≤ 0})` at every `Z`:
equality in `norm_sub_le_two_mul_distLR_of_shift` with the constant of
`norm_sub_sub_smul_le_sqrt_mul`. The statement is pointwise; the solutions of both fields from
the start `0` are zero. -/
theorem turnField_pair {Λ ℓ : ℝ} (hΛ : 0 ≤ Λ) (hℓΛ : ℓ ^ 2 ≤ Λ ^ 2) :
    (∀ c : ℝ, c = Real.sqrt (Λ ^ 2 - ℓ ^ 2) ∨ c = -Real.sqrt (Λ ^ 2 - ℓ ^ 2) →
        IsLipschitzField (turnField ℓ c) Λ ∧ IsOneSidedLipschitzField (turnField ℓ c) ℓ) ∧
      (∀ t (Y : Matrix (Fin 1) (Fin 2) ℝ), Y.rank ≤ 0 →
        turnField ℓ (Real.sqrt (Λ ^ 2 - ℓ ^ 2)) t Y =
          turnField ℓ (-Real.sqrt (Λ ^ 2 - ℓ ^ 2)) t Y) ∧
      ∀ t (Z : Matrix (Fin 1) (Fin 2) ℝ),
        ‖turnField ℓ (Real.sqrt (Λ ^ 2 - ℓ ^ 2)) t Z -
            turnField ℓ (-Real.sqrt (Λ ^ 2 - ℓ ^ 2)) t Z‖ =
          2 * Real.sqrt (Λ ^ 2 - ℓ ^ 2) * distLR 0 Z := by
  have hs : Real.sqrt (Λ ^ 2 - ℓ ^ 2) ^ 2 = Λ ^ 2 - ℓ ^ 2 := Real.sq_sqrt (sub_nonneg.2 hℓΛ)
  refine ⟨fun c hc => ⟨?_, isOneSidedLipschitzField_turnField ℓ c⟩, fun t Y hY => ?_,
    fun t Z => norm_turnField_sub_turnField (Real.sqrt_nonneg _) ℓ t Z⟩
  · have hcc : c ^ 2 = Λ ^ 2 - ℓ ^ 2 := by
      rcases hc with rfl | rfl
      · exact hs
      · rw [neg_sq, hs]
    have h := isLipschitzField_turnField ℓ c
    rwa [hcc, add_sub_cancel, Real.sqrt_sq hΛ] at h
  · have h0 : Y = 0 := by
      have h := distLR_eq_zero_of_rank_le hY
      rwa [distLR_zero, norm_eq_zero] at h
    rw [h0, turnField, turnField, Matrix.zero_mul, smul_zero, smul_zero, smul_zero]

end LeanDLRA.DissipativeInformationBoundExample
