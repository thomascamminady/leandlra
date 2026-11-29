import LeanDLRA.Research.InformationLowerBound

/-!
# Upper bounds with the rate `L` for fields known on low-rank matrices

Let two `L`-Lipschitz fields `F₁`, `F₂` agree on `M_{≤ k}` (the matrices of rank at most `k`),
with solutions `A₁`, `A₂`. For a best approximation `Y` of `A₁(t)` in `M_{≤ k}`,

    ‖F₁(t, A₁) - F₂(t, A₂)‖ ≤ ‖F₁(t, A₁) - F₁(t, Y)‖ + ‖F₂(t, Y) - F₂(t, A₂)‖
                             ≤ L ‖A₁ - A₂‖ + 2 L dist(A₁, M_{≤ k}),

and the same with the roles exchanged. Hence, by Grönwall's inequality with the rate `L`,

    ‖A₁(T) - A₂(T)‖ ≤ e^{LT} ‖A₁(0) - A₂(0)‖
        + ∫₀ᵀ e^{L(T-s)} 2 L min(dist(A₁(s), M_{≤ k}), dist(A₂(s), M_{≤ k})) ds.

So a method that returns the solution of any `L`-Lipschitz field with the given values on
`M_{≤ k}` has error at most `2 e^{LT} L ∫₀ᵀ dist(A(s), M_{≤ k}) ds` for every field with these
values. The same holds for a curve `Z` whose velocity is compatible with the values on `M_{≤ k}`,
`‖Ż(t) - F(t, Y)‖ ≤ L ‖Z(t) - Y‖ + η` for all `Y` of rank at most `k`. For a curve driven by
field values at best approximations of its own state, the error is at most
`∫₀ᵀ e^{L(T-s)} (L dist(Z(s), M_{≤ k}) + η) ds`, a quantity the method can evaluate.

## Main results

* `InformationPairBound.norm_sub_le_mul_norm_sub_add_two_mul_distLR`: the pointwise estimate.
* `InformationPairBound.norm_sub_le_exp_mul_add_integral_min_distLR`: two solutions of two fields
  that agree on `M_{≤ k}`.
* `InformationPairBound.norm_sub_le_two_mul_exp_mul_integral_distLR`: the form
  `2 e^{LT} L ∫ dist` for equal starts.
* `InformationPairBound.norm_sub_le_exp_mul_add_integral_two_mul_distLR`: curves with a velocity
  compatible with the values on `M_{≤ k}`.
* `InformationPairBound.norm_sub_le_exp_mul_add_integral_distLR_self`: the bound in terms of the
  distance of the computed curve.
* `InformationPairBound.exists_method_norm_sub_le_two_mul_exp_mul_integral_distLR`: a map from
  fields to outputs that depends only on the values on `M_{≤ k}` and has error at most
  `2 e^{LT} L ∫ dist` for every `L`-Lipschitz field.
* `InformationPairBound.norm_sub_le_exp_mul_add_integral_of_eval_ratio`: evaluation points `W`
  with `‖W - Y‖ ≤ ρ ‖Z - Y‖` on `M_{≤ k}` give the rate `ρ L`.
-/

open Set MeasureTheory
open scoped Matrix LeanDLRA.Frobenius

namespace LeanDLRA.InformationPairBound

variable {m n : Type*} [Fintype m] [Fintype n]

/-- If two `L`-Lipschitz maps agree on the matrices of rank at most `k`, their values at `X₁` and
`X₂` differ by at most `L ‖X₁ - X₂‖ + 2 L dist(X₁, M_{≤ k})`. -/
theorem norm_sub_le_mul_norm_sub_add_two_mul_distLR {f₁ f₂ : Matrix m n ℝ → Matrix m n ℝ}
    {L : ℝ} {k : ℕ} (h₁ : ∀ X Y, ‖f₁ X - f₁ Y‖ ≤ L * ‖X - Y‖)
    (h₂ : ∀ X Y, ‖f₂ X - f₂ Y‖ ≤ L * ‖X - Y‖) (hL : 0 ≤ L)
    (heq : ∀ Y : Matrix m n ℝ, Y.rank ≤ k → f₁ Y = f₂ Y) (X₁ X₂ : Matrix m n ℝ) :
    ‖f₁ X₁ - f₂ X₂‖ ≤ L * ‖X₁ - X₂‖ + 2 * L * distLR k X₁ := by
  obtain ⟨Y, hY, hd⟩ := exists_best_approx k X₁
  have e : f₁ X₁ - f₂ X₂ = (f₁ X₁ - f₁ Y) + (f₂ Y - f₂ X₂) := by rw [heq Y hY]; abel
  have a1 := h₁ X₁ Y
  have a2 := h₂ Y X₂
  have a3 : ‖Y - X₂‖ ≤ ‖X₁ - Y‖ + ‖X₁ - X₂‖ := by
    have e' : Y - X₂ = (X₁ - X₂) - (X₁ - Y) := by abel
    rw [e']
    exact (norm_sub_le _ _).trans (by rw [add_comm])
  have a4 := mul_le_mul_of_nonneg_left a3 hL
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [hd] at a1 a4
  linarith

/-- **Two fields with the same values on `M_{≤ k}`.** Let `F₁`, `F₂` be `L`-Lipschitz and equal
at all matrices of rank at most `k`, with solutions `A₁`, `A₂` on `[0, T]`. Then
`‖A₁(T) - A₂(T)‖ ≤ e^{LT} ‖A₁(0) - A₂(0)‖ + ∫₀ᵀ e^{L(T-s)} 2 L min(dist(A₁(s)), dist(A₂(s))) ds`
with the distances to `M_{≤ k}`. -/
theorem norm_sub_le_exp_mul_add_integral_min_distLR {F₁ F₂ : ℝ → Matrix m n ℝ → Matrix m n ℝ}
    {A₁ A₂ : ℝ → Matrix m n ℝ} {L T : ℝ} {k : ℕ} (hF₁ : IsLipschitzField F₁ L)
    (hF₂ : IsLipschitzField F₂ L) (hL : 0 ≤ L)
    (heq : ∀ t (Y : Matrix m n ℝ), Y.rank ≤ k → F₁ t Y = F₂ t Y)
    (hA₁ : ODESolution F₁ A₁ 0 T) (hA₂ : ODESolution F₂ A₂ 0 T) (hT : 0 ≤ T) :
    ‖A₁ T - A₂ T‖ ≤ Real.exp (L * T) * ‖A₁ 0 - A₂ 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp (L * (T - s)) *
        (2 * L * min (distLR k (A₁ s)) (distLR k (A₂ s))) := by
  set g : ℝ → ℝ := fun s => 2 * L *
    min (distLR k (IccExtend hT ((Icc (0 : ℝ) T).domRestrict A₁) s))
      (distLR k (IccExtend hT ((Icc (0 : ℝ) T).domRestrict A₂) s)) with hg
  have hgc : Continuous g := continuous_const.mul
    (((lipschitzWith_distLR k).continuous.comp hA₁.cont.domRestrict.Icc_extend').min
      ((lipschitzWith_distLR k).continuous.comp hA₂.cont.domRestrict.Icc_extend'))
  have hgA : ∀ s ∈ Icc (0 : ℝ) T,
      g s = 2 * L * min (distLR k (A₁ s)) (distLR k (A₂ s)) := fun s hs => by
    simp only [hg, IccExtend_of_mem _ _ hs, domRestrict_apply]
  have hf' : ∀ x ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt (fun x : ℝ => A₁ x - A₂ x) (F₁ x (A₁ x) - F₂ x (A₂ x)) (Ici x) x :=
    fun x hx => (hA₁.deriv x hx).sub (hA₂.deriv x hx)
  have key := norm_le_exp_integral_mul_add_integral_exp_integral_mul
    (f := fun x : ℝ => A₁ x - A₂ x) (f' := fun x => F₁ x (A₁ x) - F₂ x (A₂ x))
    (δ := ‖A₁ 0 - A₂ 0‖) (a := 0) (b := T) (k := fun _ => L) (g := g) continuous_const hgc
    (hA₁.cont.sub hA₂.cont) hf' le_rfl
    (fun x hx => by
      rw [hgA x (Ico_subset_Icc_self hx)]
      have b1 := norm_sub_le_mul_norm_sub_add_two_mul_distLR (hF₁ x) (hF₂ x) hL (heq x)
        (A₁ x) (A₂ x)
      have b2 := norm_sub_le_mul_norm_sub_add_two_mul_distLR (hF₂ x) (hF₁ x) hL
        (fun Y hY => (heq x Y hY).symm) (A₂ x) (A₁ x)
      rw [norm_sub_rev (F₂ x (A₂ x)), norm_sub_rev (A₂ x)] at b2
      rcases min_cases (distLR k (A₁ x)) (distLR k (A₂ x)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
        linarith) T (right_mem_Icc.2 hT)
  have hint : ∫ s in (0 : ℝ)..T, Real.exp (∫ _ in s..T, L) * g s =
      ∫ s in (0 : ℝ)..T, Real.exp (L * (T - s)) *
        (2 * L * min (distLR k (A₁ s)) (distLR k (A₂ s))) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT] at hs
    rw [hgA s hs, intervalIntegral.integral_const, smul_eq_mul, mul_comm (T - s) L]
  rw [hint, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm T L] at key
  exact key

/-- **The solution of any field with the same values on `M_{≤ k}` as output.** If `F₁`, `F₂` are
`L`-Lipschitz, equal on `M_{≤ k}`, and the solutions start at the same matrix, then
`‖A₁(T) - A₂(T)‖ ≤ 2 e^{LT} L ∫₀ᵀ dist(A₂(s), M_{≤ k}) ds`. -/
theorem norm_sub_le_two_mul_exp_mul_integral_distLR {F₁ F₂ : ℝ → Matrix m n ℝ → Matrix m n ℝ}
    {A₁ A₂ : ℝ → Matrix m n ℝ} {L T : ℝ} {k : ℕ} (hF₁ : IsLipschitzField F₁ L)
    (hF₂ : IsLipschitzField F₂ L) (hL : 0 ≤ L)
    (heq : ∀ t (Y : Matrix m n ℝ), Y.rank ≤ k → F₁ t Y = F₂ t Y)
    (hA₁ : ODESolution F₁ A₁ 0 T) (hA₂ : ODESolution F₂ A₂ 0 T) (hT : 0 ≤ T)
    (h0 : A₁ 0 = A₂ 0) :
    ‖A₁ T - A₂ T‖ ≤ 2 * Real.exp (L * T) * (L * ∫ s in (0 : ℝ)..T, distLR k (A₂ s)) := by
  have key := norm_sub_le_exp_mul_add_integral_min_distLR hF₁ hF₂ hL heq hA₁ hA₂ hT
  rw [h0, sub_self, norm_zero, mul_zero, zero_add] at key
  have hc₁ : ContinuousOn (fun s => distLR k (A₁ s)) (Icc 0 T) :=
    (lipschitzWith_distLR k).continuous.comp_continuousOn hA₁.cont
  have hc₂ : ContinuousOn (fun s => distLR k (A₂ s)) (Icc 0 T) :=
    (lipschitzWith_distLR k).continuous.comp_continuousOn hA₂.cont
  have hmin : ContinuousOn (fun s => min (distLR k (A₁ s)) (distLR k (A₂ s))) (Icc 0 T) :=
    continuous_min.comp_continuousOn (hc₁.prodMk hc₂)
  have hmono : ∫ s in (0 : ℝ)..T, Real.exp (L * (T - s)) *
        (2 * L * min (distLR k (A₁ s)) (distLR k (A₂ s))) ≤
      ∫ s in (0 : ℝ)..T, 2 * Real.exp (L * T) * (L * distLR k (A₂ s)) := by
    refine intervalIntegral.integral_mono_on hT ?_ ?_ fun s hs => ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hT]
      exact (Continuous.continuousOn (by fun_prop)).mul (continuousOn_const.mul hmin)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hT]
      exact continuousOn_const.mul (continuousOn_const.mul hc₂)
    · have e1 : Real.exp (L * (T - s)) ≤ Real.exp (L * T) :=
        Real.exp_le_exp.2 (by nlinarith [mul_nonneg hL hs.1])
      have e2 : min (distLR k (A₁ s)) (distLR k (A₂ s)) ≤ distLR k (A₂ s) := min_le_right _ _
      have e3 : 0 ≤ min (distLR k (A₁ s)) (distLR k (A₂ s)) := le_min distLR_nonneg distLR_nonneg
      have e4 : 0 ≤ L * min (distLR k (A₁ s)) (distLR k (A₂ s)) := mul_nonneg hL e3
      have e5 : L * min (distLR k (A₁ s)) (distLR k (A₂ s)) ≤ L * distLR k (A₂ s) :=
        mul_le_mul_of_nonneg_left e2 hL
      have e6 : Real.exp (L * (T - s)) * (L * min (distLR k (A₁ s)) (distLR k (A₂ s))) ≤
          Real.exp (L * T) * (L * distLR k (A₂ s)) :=
        mul_le_mul e1 e5 e4 (Real.exp_pos _).le
      linarith
  refine key.trans (hmono.trans (le_of_eq ?_))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **Curves with a velocity compatible with the values on `M_{≤ k}`.** Let `F` be `L`-Lipschitz
with solution `A`, and let `Z` have right derivatives `Z'` with
`‖Z'(t) - F(t, Y)‖ ≤ L ‖Z(t) - Y‖ + η` for all `Y` of rank at most `k` (the condition every
`L`-Lipschitz field with the values of `F` on `M_{≤ k}` satisfies along its solutions, with
`η = 0`). Then
`‖Z(T) - A(T)‖ ≤ e^{LT} ‖Z(0) - A(0)‖ + ∫₀ᵀ e^{L(T-s)} (2 L dist(A(s), M_{≤ k}) + η) ds`. -/
theorem norm_sub_le_exp_mul_add_integral_two_mul_distLR
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Z Z' : ℝ → Matrix m n ℝ} {L T η : ℝ} {k : ℕ}
    (hF : IsLipschitzField F L) (hL : 0 ≤ L) (hA : ODESolution F A 0 T)
    (hZc : ContinuousOn Z (Icc 0 T))
    (hZ : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt Z (Z' t) (Ici t) t)
    (hdef : ∀ t ∈ Ico (0 : ℝ) T, ∀ Y : Matrix m n ℝ, Y.rank ≤ k →
      ‖Z' t - F t Y‖ ≤ L * ‖Z t - Y‖ + η)
    (hT : 0 ≤ T) :
    ‖Z T - A T‖ ≤ Real.exp (L * T) * ‖Z 0 - A 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp (L * (T - s)) * (2 * L * distLR k (A s) + η) := by
  set g : ℝ → ℝ :=
    fun s => 2 * L * distLR k (IccExtend hT ((Icc (0 : ℝ) T).domRestrict A) s) + η with hg
  have hgc : Continuous g := (continuous_const.mul
    ((lipschitzWith_distLR k).continuous.comp hA.cont.domRestrict.Icc_extend')).add continuous_const
  have hgA : ∀ s ∈ Icc (0 : ℝ) T, g s = 2 * L * distLR k (A s) + η := fun s hs => by
    simp only [hg, IccExtend_of_mem _ _ hs, domRestrict_apply]
  have hf' : ∀ x ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt (fun x : ℝ => Z x - A x) (Z' x - F x (A x)) (Ici x) x :=
    fun x hx => (hZ x hx).sub (hA.deriv x hx)
  have key := norm_le_exp_integral_mul_add_integral_exp_integral_mul
    (f := fun x : ℝ => Z x - A x) (f' := fun x => Z' x - F x (A x)) (δ := ‖Z 0 - A 0‖) (a := 0)
    (b := T) (k := fun _ => L) (g := g) continuous_const hgc (hZc.sub hA.cont) hf' le_rfl
    (fun x hx => by
      rw [hgA x (Ico_subset_Icc_self hx)]
      obtain ⟨Y, hY, hd⟩ := exists_best_approx k (A x)
      have h1 := hdef x hx Y hY
      have h2 := hF x Y (A x)
      rw [norm_sub_rev Y (A x), hd] at h2
      have h3 : ‖Z x - Y‖ ≤ ‖Z x - A x‖ + ‖A x - Y‖ := by
        have e : Z x - Y = (Z x - A x) + (A x - Y) := by abel
        rw [e]
        exact norm_add_le _ _
      rw [hd] at h3
      have h4 : ‖Z' x - F x (A x)‖ ≤ ‖Z' x - F x Y‖ + ‖F x Y - F x (A x)‖ := by
        have e : Z' x - F x (A x) = (Z' x - F x Y) + (F x Y - F x (A x)) := by abel
        rw [e]
        exact norm_add_le _ _
      nlinarith [mul_le_mul_of_nonneg_left h3 hL]) T (right_mem_Icc.2 hT)
  have hint : ∫ s in (0 : ℝ)..T, Real.exp (∫ _ in s..T, L) * g s =
      ∫ s in (0 : ℝ)..T, Real.exp (L * (T - s)) * (2 * L * distLR k (A s) + η) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT] at hs
    rw [hgA s hs, intervalIntegral.integral_const, smul_eq_mul, mul_comm (T - s) L]
  rw [hint, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm T L] at key
  exact key

/-- **A bound in terms of the computed curve.** Let `F` be `L`-Lipschitz with solution `A`, and
let `Z` have right derivatives `Z'` with `‖Z'(t) - F(t, Z(t))‖ ≤ L dist(Z(t), M_{≤ k}) + η`, for
example `Z'(t) = F(t, W(t))` with a best approximation `W(t)` of `Z(t)` of rank at most `k`. Then
`‖Z(T) - A(T)‖ ≤ e^{LT} ‖Z(0) - A(0)‖ + ∫₀ᵀ e^{L(T-s)} (L dist(Z(s), M_{≤ k}) + η) ds`. -/
theorem norm_sub_le_exp_mul_add_integral_distLR_self
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Z Z' : ℝ → Matrix m n ℝ} {L T η : ℝ} {k : ℕ}
    (hF : IsLipschitzField F L) (hA : ODESolution F A 0 T)
    (hZc : ContinuousOn Z (Icc 0 T))
    (hZ : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt Z (Z' t) (Ici t) t)
    (hdef : ∀ t ∈ Ico (0 : ℝ) T, ‖Z' t - F t (Z t)‖ ≤ L * distLR k (Z t) + η)
    (hT : 0 ≤ T) :
    ‖Z T - A T‖ ≤ Real.exp (L * T) * ‖Z 0 - A 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp (L * (T - s)) * (L * distLR k (Z s) + η) := by
  set g : ℝ → ℝ :=
    fun s => L * distLR k (IccExtend hT ((Icc (0 : ℝ) T).domRestrict Z) s) + η with hg
  have hgc : Continuous g := (continuous_const.mul
    ((lipschitzWith_distLR k).continuous.comp hZc.domRestrict.Icc_extend')).add continuous_const
  have hgZ : ∀ s ∈ Icc (0 : ℝ) T, g s = L * distLR k (Z s) + η := fun s hs => by
    simp only [hg, IccExtend_of_mem _ _ hs, domRestrict_apply]
  have hf' : ∀ x ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt (fun x : ℝ => Z x - A x) (Z' x - F x (A x)) (Ici x) x :=
    fun x hx => (hZ x hx).sub (hA.deriv x hx)
  have key := norm_le_exp_integral_mul_add_integral_exp_integral_mul
    (f := fun x : ℝ => Z x - A x) (f' := fun x => Z' x - F x (A x)) (δ := ‖Z 0 - A 0‖) (a := 0)
    (b := T) (k := fun _ => L) (g := g) continuous_const hgc (hZc.sub hA.cont) hf' le_rfl
    (fun x hx => by
      rw [hgZ x (Ico_subset_Icc_self hx)]
      have h1 := hdef x hx
      have h2 := hF x (Z x) (A x)
      have h4 : ‖Z' x - F x (A x)‖ ≤ ‖Z' x - F x (Z x)‖ + ‖F x (Z x) - F x (A x)‖ := by
        have e : Z' x - F x (A x) = Z' x - F x (Z x) + (F x (Z x) - F x (A x)) := by abel
        rw [e]
        exact norm_add_le _ _
      linarith) T (right_mem_Icc.2 hT)
  have hint : ∫ s in (0 : ℝ)..T, Real.exp (∫ _ in s..T, L) * g s =
      ∫ s in (0 : ℝ)..T, Real.exp (L * (T - s)) * (L * distLR k (Z s) + η) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT] at hs
    rw [hgZ s hs, intervalIntegral.integral_const, smul_eq_mul, mul_comm (T - s) L]
  rw [hint, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm T L] at key
  exact key

/-- **A method with error at most `2 e^{LT} L ∫ dist`.** For every start `A₀` there is a map `Φ`
from fields to matrices that depends on the field only through its values at matrices of rank at
most `k`, such that for every `L`-Lipschitz field `F` and every solution `A` on `[0, T]` from `A₀`
the error is `‖Φ(F) - A(T)‖ ≤ 2 e^{LT} L ∫₀ᵀ dist(A(s), M_{≤ k}) ds`. The map returns the final
value of the solution of some `L`-Lipschitz field with the same values on `M_{≤ k}`. It depends
on `A₀`, `L`, `T` and `k`, and it is defined by choice among the `L`-Lipschitz fields that have
the given values on `M_{≤ k}` at all times `t : ℝ` (not only on `[0, T]`) and a solution from
`A₀`: a statement about the information, in the way an interpolatory algorithm is within a
factor two of the radius of information, and not an algorithm. -/
theorem exists_method_norm_sub_le_two_mul_exp_mul_integral_distLR (A₀ : Matrix m n ℝ) {L T : ℝ}
    (k : ℕ) (hL : 0 ≤ L) (hT : 0 ≤ T) :
    ∃ Φ : (ℝ → Matrix m n ℝ → Matrix m n ℝ) → Matrix m n ℝ,
      (∀ F G : ℝ → Matrix m n ℝ → Matrix m n ℝ,
        (∀ t (Z : Matrix m n ℝ), Z.rank ≤ k → F t Z = G t Z) → Φ F = Φ G) ∧
      ∀ (F : ℝ → Matrix m n ℝ → Matrix m n ℝ) (A : ℝ → Matrix m n ℝ), IsLipschitzField F L →
        ODESolution F A 0 T → A 0 = A₀ →
        ‖Φ F - A T‖ ≤ 2 * Real.exp (L * T) * (L * ∫ s in (0 : ℝ)..T, distLR k (A s)) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : (ℝ → Matrix m n ℝ → Matrix m n ℝ) →
      (ℝ → Matrix m n ℝ → Matrix m n ℝ) × (ℝ → Matrix m n ℝ) → Prop,
      ∀ F p, P F p ↔ (IsLipschitzField p.1 L ∧
        (∀ t (Z : Matrix m n ℝ), Z.rank ≤ k → p.1 t Z = F t Z) ∧
        ODESolution p.1 p.2 0 T ∧ p.2 0 = A₀) :=
    ⟨fun F p => IsLipschitzField p.1 L ∧
      (∀ t (Z : Matrix m n ℝ), Z.rank ≤ k → p.1 t Z = F t Z) ∧
      ODESolution p.1 p.2 0 T ∧ p.2 0 = A₀, fun _ _ => Iff.rfl⟩
  have hΨex : ∃ Ψ : ((ℝ → Matrix m n ℝ → Matrix m n ℝ) × (ℝ → Matrix m n ℝ) → Prop) →
      Matrix m n ℝ, ∀ (Q : (ℝ → Matrix m n ℝ → Matrix m n ℝ) × (ℝ → Matrix m n ℝ) → Prop)
        (h : ∃ p, Q p), Ψ Q = (Classical.choose h).2 T :=
    ⟨fun Q => if h : ∃ p, Q p then (Classical.choose h).2 T else 0, fun Q h => dite_eq_left h⟩
  obtain ⟨Ψ, hΨ⟩ := hΨex
  refine ⟨fun F => Ψ (P F), fun F G hFG => ?_, fun F A hF hA h0 => ?_⟩
  · have hPFG : P F = P G := funext fun p => propext (by
      rw [hP F p, hP G p]
      exact ⟨fun h => ⟨h.1, fun t Z hZ => (h.2.1 t Z hZ).trans (hFG t Z hZ), h.2.2⟩,
        fun h => ⟨h.1, fun t Z hZ => (h.2.1 t Z hZ).trans (hFG t Z hZ).symm, h.2.2⟩⟩)
    exact congrArg Ψ hPFG
  · have h : ∃ p, P F p := ⟨(F, A), (hP F (F, A)).2 ⟨hF, fun _ _ _ => rfl, hA, h0⟩⟩
    have hs := (hP F _).1 (Classical.choose_spec h)
    change ‖Ψ (P F) - A T‖ ≤ _
    rw [hΨ (P F) h]
    exact norm_sub_le_two_mul_exp_mul_integral_distLR hs.1 hF hL hs.2.1 hs.2.2.1 hA hT
      (hs.2.2.2.trans h0.symm)

/-- **Evaluation points within a factor of the distances.** Let `F` be `L`-Lipschitz with
solution `A`, and let `Z` have right derivatives `Z'` with `‖Z'(t) - F(t, W(t))‖ ≤ η`, where the
evaluation points satisfy `‖W(t) - Y‖ ≤ ρ ‖Z(t) - Y‖` for all `Y` of rank at most `k`. Then
`‖Z(T) - A(T)‖ ≤ e^{ρLT} ‖Z(0) - A(0)‖ + ∫₀ᵀ e^{ρL(T-s)} ((1 + ρ) L dist(A(s), M_{≤ k}) + η) ds`.
A best approximation `W(t)` of `Z(t)` satisfies the condition with `ρ = 2`, by
`LeanDLRA.norm_sub_le_two_mul_of_rank_le` or by
`RankInformationUpperBound.norm_sub_le_distLR_add_two_mul`. -/
theorem norm_sub_le_exp_mul_add_integral_of_eval_ratio
    {F : ℝ → Matrix m n ℝ → Matrix m n ℝ} {A Z Z' W : ℝ → Matrix m n ℝ} {L T η ρ : ℝ} {k : ℕ}
    (hF : IsLipschitzField F L) (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hA : ODESolution F A 0 T)
    (hZc : ContinuousOn Z (Icc 0 T))
    (hZ : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt Z (Z' t) (Ici t) t)
    (hdef : ∀ t ∈ Ico (0 : ℝ) T, ‖Z' t - F t (W t)‖ ≤ η)
    (hW : ∀ t ∈ Ico (0 : ℝ) T, ∀ Y : Matrix m n ℝ, Y.rank ≤ k → ‖W t - Y‖ ≤ ρ * ‖Z t - Y‖)
    (hT : 0 ≤ T) :
    ‖Z T - A T‖ ≤ Real.exp (ρ * L * T) * ‖Z 0 - A 0‖ +
      ∫ s in (0 : ℝ)..T, Real.exp (ρ * L * (T - s)) * ((1 + ρ) * L * distLR k (A s) + η) := by
  set g : ℝ → ℝ :=
    fun s => (1 + ρ) * L * distLR k (IccExtend hT ((Icc (0 : ℝ) T).domRestrict A) s) + η with hg
  have hgc : Continuous g := (continuous_const.mul
    ((lipschitzWith_distLR k).continuous.comp hA.cont.domRestrict.Icc_extend')).add continuous_const
  have hgA : ∀ s ∈ Icc (0 : ℝ) T, g s = (1 + ρ) * L * distLR k (A s) + η := fun s hs => by
    simp only [hg, IccExtend_of_mem _ _ hs, domRestrict_apply]
  have hf' : ∀ x ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt (fun x : ℝ => Z x - A x) (Z' x - F x (A x)) (Ici x) x :=
    fun x hx => (hZ x hx).sub (hA.deriv x hx)
  have key := norm_le_exp_integral_mul_add_integral_exp_integral_mul
    (f := fun x : ℝ => Z x - A x) (f' := fun x => Z' x - F x (A x)) (δ := ‖Z 0 - A 0‖) (a := 0)
    (b := T) (k := fun _ => ρ * L) (g := g) continuous_const hgc (hZc.sub hA.cont) hf' le_rfl
    (fun x hx => by
      rw [hgA x (Ico_subset_Icc_self hx)]
      obtain ⟨Y, hY, hd⟩ := exists_best_approx k (A x)
      have h1 := hdef x hx
      have h2 := hF x (W x) (A x)
      have h3 : ‖W x - A x‖ ≤ ‖W x - Y‖ + ‖A x - Y‖ := by
        have e : W x - A x = (W x - Y) - (A x - Y) := by abel
        rw [e]
        exact norm_sub_le _ _
      have h5 := hW x hx Y hY
      have h6 : ‖Z x - Y‖ ≤ ‖Z x - A x‖ + ‖A x - Y‖ := by
        have e : Z x - Y = (Z x - A x) + (A x - Y) := by abel
        rw [e]
        exact norm_add_le _ _
      rw [hd] at h3 h6
      have h7 := mul_le_mul_of_nonneg_left h6 hρ
      have h8 : ‖W x - A x‖ ≤ ρ * (‖Z x - A x‖ + distLR k (A x)) + distLR k (A x) := by
        linarith
      have h9 := mul_le_mul_of_nonneg_left h8 hL
      have h4 : ‖Z' x - F x (A x)‖ ≤ ‖Z' x - F x (W x)‖ + ‖F x (W x) - F x (A x)‖ := by
        have e : Z' x - F x (A x) = (Z' x - F x (W x)) + (F x (W x) - F x (A x)) := by abel
        rw [e]
        exact norm_add_le _ _
      nlinarith) T (right_mem_Icc.2 hT)
  have hint : ∫ s in (0 : ℝ)..T, Real.exp (∫ _ in s..T, ρ * L) * g s =
      ∫ s in (0 : ℝ)..T, Real.exp (ρ * L * (T - s)) * ((1 + ρ) * L * distLR k (A s) + η) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT] at hs
    rw [hgA s hs, intervalIntegral.integral_const, smul_eq_mul, mul_comm (T - s) (ρ * L)]
  rw [hint, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm T (ρ * L)] at key
  exact key

/-- The hypotheses of the two bounds for curves are consistent in every size: `L = 1`, `η = 1`,
`k = 0`, a constant field and its solution as the curve. Instances with a curve different from
the solution and `k = 1` follow below and in
`LeanDLRA/Research/TruncatedEvaluationGrowth.lean`. -/
example (B : Matrix m n ℝ) :
    (‖(1 : ℝ) • B - (1 : ℝ) • B‖ ≤ Real.exp (1 * 1) * ‖(0 : ℝ) • B - (0 : ℝ) • B‖ +
      ∫ s in (0 : ℝ)..1, Real.exp (1 * (1 - s)) * (2 * 1 * distLR 0 (s • B) + 1)) ∧
    ‖(1 : ℝ) • B - (1 : ℝ) • B‖ ≤ Real.exp (1 * 1) * ‖(0 : ℝ) • B - (0 : ℝ) • B‖ +
      ∫ s in (0 : ℝ)..1, Real.exp (1 * (1 - s)) * (1 * distLR 0 (s • B) + 1) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x • B) B t := fun t => by
    simpa using (hasDerivAt_id t).smul_const B
  have hc : Continuous fun x : ℝ => x • B := by fun_prop
  have hF : IsLipschitzField (fun (_ : ℝ) (_ : Matrix m n ℝ) => B) 1 := fun t x y => by simp
  have hA : ODESolution (fun (_ : ℝ) (_ : Matrix m n ℝ) => B) (fun x : ℝ => x • B) 0 1 :=
    ⟨hc.continuousOn, fun t _ => (hd t).hasDerivWithinAt⟩
  refine ⟨norm_sub_le_exp_mul_add_integral_two_mul_distLR (F := fun _ _ => B)
    (A := fun x : ℝ => x • B) (Z := fun x : ℝ => x • B) (Z' := fun _ => B) (L := 1) (T := 1)
    (η := 1) (k := 0) hF zero_le_one hA hc.continuousOn (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ Y _ => ?_) zero_le_one,
    norm_sub_le_exp_mul_add_integral_distLR_self (F := fun _ _ => B)
    (A := fun x : ℝ => x • B) (Z := fun x : ℝ => x • B) (Z' := fun _ => B) (L := 1) (T := 1)
    (η := 1) (k := 0) hF hA hc.continuousOn (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => ?_) zero_le_one⟩
  · rw [sub_self, norm_zero]
    positivity
  · have h : 0 ≤ distLR 0 (t • B) := distLR_nonneg
    rw [sub_self, norm_zero]
    linarith

end LeanDLRA.InformationPairBound

namespace LeanDLRA.InformationPairBoundExample

open LeanDLRA.InformationPairBound LeanDLRA.InformationLowerBoundExample

/-- The bound for two fields with the same values on `M_{≤ 1}`, for the `2 × 2` pair with
`L = 1`, `a = 2`, `T = 1`: the solutions differ by `1`, and the bound is `e`. -/
example : ‖pairSol 2 1 1 - pairSol 2 (-1) 1‖ ≤
    2 * Real.exp (1 * 1) * (1 * ∫ s in (0 : ℝ)..1, distLR 1 (pairSol 2 (-1) s)) :=
  norm_sub_le_two_mul_exp_mul_integral_distLR (k := 1)
    (by simpa using isLipschitzField_pairField 1)
    (by simpa using isLipschitzField_pairField (-1)) zero_le_one
    (fun t Y hY => by rw [pairField_of_rank_le 1 t hY, pairField_of_rank_le (-1) t hY])
    (odeSolution_pairSol (by norm_num)) (odeSolution_pairSol (by norm_num)) zero_le_one
    (pairSol_zero 2 1 (-1))

/-- The bound for curves with a velocity compatible with the values on `M_{≤ 1}`, for a curve
different from the solution: `F = F₋₁` with solution `A = A₋₁`, and `Z = A₁`, the solution of the
other field of the pair, which has the same values on `M_{≤ 1}`; `L = 1`, `η = 0`, `T = 1`. The
left side is `1`. -/
example : ‖pairSol 2 1 1 - pairSol 2 (-1) 1‖ ≤
    Real.exp (1 * 1) * ‖pairSol 2 1 0 - pairSol 2 (-1) 0‖ +
      ∫ s in (0 : ℝ)..1, Real.exp (1 * (1 - s)) * (2 * 1 * distLR 1 (pairSol 2 (-1) s) + 0) :=
  norm_sub_le_exp_mul_add_integral_two_mul_distLR (F := pairField (-1)) (k := 1)
    (Z' := fun t => pairField 1 t (pairSol 2 1 t))
    (by simpa using isLipschitzField_pairField (-1)) zero_le_one
    (odeSolution_pairSol (by norm_num)) (odeSolution_pairSol (c := 1) (by norm_num)).cont
    (odeSolution_pairSol (c := 1) (by norm_num)).deriv
    (fun t _ Y hY => by
      have h := isLipschitzField_pairField 1 t (pairSol 2 1 t) Y
      rw [abs_one] at h
      rw [pairField_of_rank_le (-1) t hY, ← pairField_of_rank_le 1 t hY, add_zero]
      exact h) zero_le_one

end LeanDLRA.InformationPairBoundExample
