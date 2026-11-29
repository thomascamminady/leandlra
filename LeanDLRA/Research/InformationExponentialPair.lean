import LeanDLRA.Research.InformationLowerBoundGeneral

/-!
# A pair of fields with the same low-rank information and an exponentially weighted error

`LeanDLRA/Research/InformationLowerBoundGeneral.lean` has two `L`-Lipschitz fields that agree on
`M_{≤ k}` (the matrices of rank at most `k`) and force the error `L ∫₀ᵀ dist(A(s), M_{≤ k}) ds`
on every method that uses the field only through its values on `M_{≤ k}`. This file has a pair
for which the forced error is `e^{L(T-τ)} L ∫₀ᵀ dist(A(s), M_{≤ k}) ds`, for every `0 ≤ τ ≤ T`.

With the frames `U`, `V`, `W = u₁ v₁ᵀ`, `B = u_{k+1} v_{k+1}ᵀ` and `A₀ = a (u₁v₁ᵀ + ⋯ + u_k v_kᵀ)`
of that file, the field has two phases in time:

    F_c(t, Z) = (τ - 2t) B + c dist(Z, M_{≤ k}) W   for t < τ,
    F_c(t, Z) = |c| (Z - A₀)                         for τ ≤ t.

It is Lipschitz with the constant `|c|`, and `F_c = F_{-c}` on `M_{≤ k}`. The solution from `A₀` is

    A_c(t) = A₀ + c (τ t²/2 - t³/3) W + t (τ - t) B   for t < τ,
    A_c(t) = A₀ + c (τ³/6) e^{|c| (t - τ)} W           for τ ≤ t:

in the first phase the solutions leave `M_{≤ k}`, separate and return; in the second phase both
have rank at most `k` and the common field, which is known to the method, multiplies their
difference by `e^{|c| (t - τ)}`. The distance to `M_{≤ k}` is `t (τ - t)` and then `0`, so
`∫₀ᵀ dist(A_c(s), M_{≤ k}) ds = τ³/6`, while `‖A_L(T) - A_{-L}(T)‖ = 2 e^{L(T-τ)} L τ³/6`.

## Main results

* `InformationExponentialPairExample.isLipschitzField_phaseField`, `phaseField_of_rank_le`,
  `odeSolution_phaseSol`, `distLR_phaseSol`, `integral_distLR_phaseSol`,
  `norm_phaseSol_sub_phaseSol`: the pair.
* `InformationExponentialPairExample.exp_mul_integral_distLR_le_max_error`: every method with
  rank-`k` information has error at least `e^{L(T-τ)} L ∫₀ᵀ dist(A(s), M_{≤ k}) ds` for one of the
  two fields.
* `InformationExponentialPair.exists_lowRank_information_pair_exp`: such a pair exists for every
  size `m × n` and every rank `1 ≤ k` with `k + 1 ≤ m`, `k + 1 ≤ n`.
-/

open Set MeasureTheory
open scoped Matrix LeanDLRA.Frobenius

namespace LeanDLRA.InformationExponentialPair

/-- The right derivative of a function with two branches in time, `f₂` from the time `τ` on and
`f₁` before. -/
theorem hasDerivWithinAt_ite_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : ℝ → E} {f₁' f₂' : E} {τ t : ℝ} (h₁ : HasDerivAt f₁ f₁' t)
    (h₂ : HasDerivAt f₂ f₂' t) :
    HasDerivWithinAt (fun s => if τ ≤ s then f₂ s else f₁ s) (if τ ≤ t then f₂' else f₁')
      (Ici t) t := by
  by_cases h : τ ≤ t
  · rw [ite_eq_left h]
    refine h₂.hasDerivWithinAt.congr (fun s hs => ?_) ?_
    · exact ite_eq_left (h.trans hs)
    · exact ite_eq_left h
  · rw [ite_eq_right h]
    have hev : (fun s => if τ ≤ s then f₂ s else f₁ s) =ᶠ[nhds t] f₁ := by
      filter_upwards [Iio_mem_nhds (not_le.1 h)] with s hs
      exact ite_eq_right (not_le.2 hs)
    exact (h₁.congr_of_eventuallyEq hev).hasDerivWithinAt

end LeanDLRA.InformationExponentialPair

namespace LeanDLRA.InformationExponentialPairExample

open LeanDLRA.InformationLowerBound LeanDLRA.InformationLowerBoundGeneral
  LeanDLRA.InformationLowerBoundGeneralExample LeanDLRA.InformationExponentialPair

variable {m n : Type*} [Fintype m] [Fintype n] {k : ℕ}
  {U : Matrix m (Fin (k + 1)) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}

/-- The field with two phases: `(τ - 2t) B + c dist(Z, M_{≤ k}) W` before the time `τ` and
`|c| (Z - A₀)` from `τ` on. -/
noncomputable def phaseField (U : Matrix m (Fin (k + 1)) ℝ) (V : Matrix n (Fin (k + 1)) ℝ)
    (a τ c : ℝ) (t : ℝ) (Z : Matrix m n ℝ) : Matrix m n ℝ :=
  if τ ≤ t then |c| • (Z - frameStart U V a)
  else (τ - 2 * t) • frameB U V + (c * distLR k Z) • frameW U V

/-- The coefficient of `W` in the solution. -/
noncomputable def phaseS (τ c t : ℝ) : ℝ :=
  if τ ≤ t then c * (τ ^ 3 / 6) * Real.exp (|c| * (t - τ)) else c * (τ * t ^ 2 / 2 - t ^ 3 / 3)

/-- The coefficient of `B` in the solution, which is its distance to `M_{≤ k}`. -/
noncomputable def phaseY (τ t : ℝ) : ℝ := if τ ≤ t then 0 else t * (τ - t)

/-- The curve `A_c(t) = A₀ + s_c(t) W + y(t) B`. -/
noncomputable def phaseSol (U : Matrix m (Fin (k + 1)) ℝ) (V : Matrix n (Fin (k + 1)) ℝ)
    (a τ c t : ℝ) : Matrix m n ℝ :=
  frameCurve U V a (phaseS τ c t) (phaseY τ t)

lemma phaseY_nonneg {τ t : ℝ} (ht : 0 ≤ t) : 0 ≤ phaseY τ t := by
  unfold phaseY
  split_ifs with h
  · exact le_rfl
  · exact mul_nonneg ht (by linarith)

lemma phaseY_le (τ t : ℝ) : phaseY τ t ≤ τ ^ 2 / 4 := by
  unfold phaseY
  split_ifs with h
  · positivity
  · nlinarith [sq_nonneg (τ - 2 * t)]

lemma abs_phaseS_le {τ t T : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (htT : t ≤ T) (hT : τ ≤ T) (c : ℝ) :
    |phaseS τ c t| ≤ |c| * (τ ^ 3 / 6) * Real.exp (|c| * (T - τ)) := by
  have h3 : 0 ≤ τ ^ 3 / 6 := by positivity
  unfold phaseS
  split_ifs with h
  · rw [abs_mul, abs_mul, abs_of_nonneg h3, abs_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg (abs_nonneg c) h3)
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
  · have hlt : t < τ := not_le.1 h
    have hq0 : 0 ≤ τ * t ^ 2 / 2 - t ^ 3 / 3 := by
      nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 hlt.le), mul_nonneg (sq_nonneg t) ht]
    have hq1 : τ * t ^ 2 / 2 - t ^ 3 / 3 ≤ τ ^ 3 / 6 := by
      nlinarith [mul_nonneg (sq_nonneg (τ - t)) (by linarith : (0 : ℝ) ≤ τ + 2 * t)]
    have he : 1 ≤ Real.exp (|c| * (T - τ)) :=
      Real.one_le_exp (mul_nonneg (abs_nonneg c) (by linarith))
    rw [abs_mul, abs_of_nonneg hq0]
    calc |c| * (τ * t ^ 2 / 2 - t ^ 3 / 3) ≤ |c| * (τ ^ 3 / 6) :=
          mul_le_mul_of_nonneg_left hq1 (abs_nonneg c)
      _ = |c| * (τ ^ 3 / 6) * 1 := (mul_one _).symm
      _ ≤ |c| * (τ ^ 3 / 6) * Real.exp (|c| * (T - τ)) :=
          mul_le_mul_of_nonneg_left he (mul_nonneg (abs_nonneg c) h3)

/-- **The distance of the solution.** `dist(A_c(t), M_{≤ k}) = y(t)` on `[0, T]` if `τ ≤ T` and
`τ²/4 + |c| (τ³/6) e^{|c| (T - τ)} ≤ a`. -/
theorem distLR_phaseSol (hk : 1 ≤ k) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {a τ c t T : ℝ}
    (hτ : 0 ≤ τ) (ht : 0 ≤ t) (htT : t ≤ T) (hT : τ ≤ T)
    (ha : τ ^ 2 / 4 + |c| * (τ ^ 3 / 6) * Real.exp (|c| * (T - τ)) ≤ a) :
    distLR k (phaseSol U V a τ c t) = phaseY τ t := by
  have h1 := phaseY_le τ t
  have h2 := abs_phaseS_le hτ ht htT hT c
  have h3 := neg_abs_le (phaseS τ c t)
  have h4 : 0 ≤ |c| * (τ ^ 3 / 6) * Real.exp (|c| * (T - τ)) := by positivity
  exact distLR_frameCurve hk hU hV (phaseY_nonneg ht) (by linarith) (by linarith)

lemma hasDerivAt_phaseCurve_one (U : Matrix m (Fin (k + 1)) ℝ) (V : Matrix n (Fin (k + 1)) ℝ)
    (a τ c t : ℝ) :
    HasDerivAt (fun s : ℝ => frameCurve U V a (c * (τ * s ^ 2 / 2 - s ^ 3 / 3)) (s * (τ - s)))
      ((τ - 2 * t) • frameB U V + (c * (t * (τ - t))) • frameW U V) t := by
  have p2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have p3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
  have h1 : HasDerivAt (fun s : ℝ => c * (τ * s ^ 2 / 2 - s ^ 3 / 3)) (c * (t * (τ - t))) t := by
    have h := (((p2.const_mul τ).div_const 2).sub (p3.div_const 3)).const_mul c
    refine h.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun s : ℝ => s * (τ - s)) (τ - 2 * t) t := by
    have h := (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub τ)
    refine h.congr_deriv ?_
    ring
  have h3 := ((h1.smul_const (frameW U V)).const_add (frameStart U V a)).add
    (h2.smul_const (frameB U V))
  rw [add_comm ((c * (t * (τ - t))) • frameW U V)] at h3
  exact h3

lemma hasDerivAt_phaseCurve_two (U : Matrix m (Fin (k + 1)) ℝ) (V : Matrix n (Fin (k + 1)) ℝ)
    (a τ c t : ℝ) :
    HasDerivAt (fun s : ℝ => frameCurve U V a (c * (τ ^ 3 / 6) * Real.exp (|c| * (s - τ))) 0)
      ((|c| * (c * (τ ^ 3 / 6) * Real.exp (|c| * (t - τ)))) • frameW U V) t := by
  have h0 : HasDerivAt (fun s : ℝ => |c| * (s - τ)) |c| t := by
    simpa using ((hasDerivAt_id' t).sub_const τ).const_mul |c|
  have h1 : HasDerivAt (fun s : ℝ => c * (τ ^ 3 / 6) * Real.exp (|c| * (s - τ)))
      (|c| * (c * (τ ^ 3 / 6) * Real.exp (|c| * (t - τ)))) t := by
    refine (h0.exp.const_mul (c * (τ ^ 3 / 6))).congr_deriv ?_
    ring
  have h3 := ((h1.smul_const (frameW U V)).const_add (frameStart U V a)).add_const
    ((0 : ℝ) • frameB U V)
  exact h3

omit [Fintype m] [Fintype n] in
lemma phaseSol_eq_ite (U : Matrix m (Fin (k + 1)) ℝ) (V : Matrix n (Fin (k + 1)) ℝ)
    (a τ c : ℝ) :
    phaseSol U V a τ c = fun s : ℝ =>
      if τ ≤ s then frameCurve U V a (c * (τ ^ 3 / 6) * Real.exp (|c| * (s - τ))) 0
      else frameCurve U V a (c * (τ * s ^ 2 / 2 - s ^ 3 / 3)) (s * (τ - s)) := by
  funext s
  unfold phaseSol phaseS phaseY
  split_ifs <;> rfl

theorem continuous_phaseSol (U : Matrix m (Fin (k + 1)) ℝ) (V : Matrix n (Fin (k + 1)) ℝ)
    (a τ c : ℝ) : Continuous (phaseSol U V a τ c) := by
  rw [phaseSol_eq_ite]
  refine Continuous.if_le ?_ ?_ continuous_const continuous_id fun s hs => ?_
  · exact continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_phaseCurve_two U V a τ c t).continuousAt
  · exact continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_phaseCurve_one U V a τ c t).continuousAt
  · have hs' : s = τ := hs.symm
    subst hs'
    have e : c * (s * s ^ 2 / 2 - s ^ 3 / 3) = c * (s ^ 3 / 6) * Real.exp (|c| * (s - s)) := by
      rw [sub_self, mul_zero, Real.exp_zero]
      ring
    rw [e, sub_self, mul_zero, mul_zero]

/-- **The exact solutions.** `A_c` solves `y' = F_c(t, y)` on `[0, T]` if `τ ≤ T` and
`τ²/4 + |c| (τ³/6) e^{|c| (T - τ)} ≤ a`. -/
theorem odeSolution_phaseSol (hk : 1 ≤ k) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {a τ c T : ℝ}
    (hτ : 0 ≤ τ) (hT : τ ≤ T)
    (ha : τ ^ 2 / 4 + |c| * (τ ^ 3 / 6) * Real.exp (|c| * (T - τ)) ≤ a) :
    ODESolution (phaseField U V a τ c) (phaseSol U V a τ c) 0 T where
  cont := (continuous_phaseSol U V a τ c).continuousOn
  deriv t ht := by
    have hd := distLR_phaseSol hk hU hV (c := c) hτ ht.1 ht.2.le hT ha
    have k1 := hasDerivAt_phaseCurve_one U V a τ c t
    have k2 := hasDerivAt_phaseCurve_two U V a τ c t
    have key := hasDerivWithinAt_ite_le (τ := τ) k1 k2
    rw [← phaseSol_eq_ite] at key
    refine key.congr_deriv ?_
    by_cases h : τ ≤ t
    · rw [ite_eq_left h, phaseField, ite_eq_left h, phaseSol, phaseS, phaseY, ite_eq_left h,
        ite_eq_left h, frameCurve]
      module
    · rw [ite_eq_right h, phaseField, ite_eq_right h, hd, phaseY, ite_eq_right h]

/-- Both fields of the pair have the same values on `M_{≤ k}`. -/
theorem phaseField_of_rank_le (U : Matrix m (Fin (k + 1)) ℝ) (V : Matrix n (Fin (k + 1)) ℝ)
    (a τ c t : ℝ) {Z : Matrix m n ℝ} (hZ : Z.rank ≤ k) :
    phaseField U V a τ c t Z = phaseField U V a τ (-c) t Z := by
  unfold phaseField
  rw [distLR_eq_zero_of_rank_le hZ, abs_neg]
  simp

/-- The field `F_c` is Lipschitz with the constant `|c|`. -/
theorem isLipschitzField_phaseField (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (a τ c : ℝ) :
    IsLipschitzField (phaseField U V a τ c) |c| := by
  intro t X Y
  by_cases h : τ ≤ t
  · have e : phaseField U V a τ c t X - phaseField U V a τ c t Y = |c| • (X - Y) := by
      rw [phaseField, phaseField, ite_eq_left h, ite_eq_left h]
      module
    rw [e, norm_smul, Real.norm_eq_abs, abs_abs]
  · have h1 := isLipschitzField_add_distLR_smul
      (G := fun (_ : ℝ) (_ : Matrix m n ℝ) => (τ - 2 * t) • frameB U V) (L₀ := 0)
      (fun t X Y => by simp) (frameW U V) c k t X Y
    rw [norm_frameW hU hV, mul_one, zero_add] at h1
    rw [phaseField, phaseField, ite_eq_right h, ite_eq_right h]
    exact h1

omit [Fintype m] [Fintype n] in
/-- The common start `A_c(0) = A₀`. -/
theorem phaseSol_zero (U : Matrix m (Fin (k + 1)) ℝ) (V : Matrix n (Fin (k + 1)) ℝ)
    (a c : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : phaseSol U V a τ c 0 = frameStart U V a := by
  rcases hτ.eq_or_lt with rfl | h
  · simp [phaseSol, phaseS, phaseY, frameCurve]
  · simp [phaseSol, phaseS, phaseY, frameCurve, not_le.2 h]

/-- The two solutions differ by `2 e^{L(T-τ)} L τ³/6` at a time `T ≥ τ`. -/
theorem norm_phaseSol_sub_phaseSol (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (a : ℝ) {τ L T : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hT : τ ≤ T) :
    ‖phaseSol U V a τ L T - phaseSol U V a τ (-L) T‖ =
      2 * (Real.exp (L * (T - τ)) * (L * (τ ^ 3 / 6))) := by
  have e : phaseSol U V a τ L T - phaseSol U V a τ (-L) T =
      (2 * (Real.exp (L * (T - τ)) * (L * (τ ^ 3 / 6)))) • frameW U V := by
    rw [phaseSol, phaseSol, phaseS, phaseS, ite_eq_left hT, ite_eq_left hT, abs_neg,
      abs_of_nonneg hL, frameCurve, frameCurve]
    module
  rw [e, norm_smul, norm_frameW hU hV, mul_one, Real.norm_of_nonneg (by positivity)]

/-- `∫₀ᵀ dist(A_c(s), M_{≤ k}) ds = τ³/6` for `τ ≤ T`. -/
theorem integral_distLR_phaseSol (hk : 1 ≤ k) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {a τ c T : ℝ} (hτ : 0 ≤ τ) (hT : τ ≤ T)
    (ha : τ ^ 2 / 4 + |c| * (τ ^ 3 / 6) * Real.exp (|c| * (T - τ)) ≤ a) :
    ∫ s in (0 : ℝ)..T, distLR k (phaseSol U V a τ c s) = τ ^ 3 / 6 := by
  have hc : Continuous fun s => distLR k (phaseSol U V a τ c s) :=
    (lipschitzWith_distLR k).continuous.comp (continuous_phaseSol U V a τ c)
  have h1 : ∫ s in (0 : ℝ)..τ, distLR k (phaseSol U V a τ c s) = ∫ s in (0 : ℝ)..τ, s * (τ - s) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hτ] at hs
      rw [distLR_phaseSol hk hU hV hτ hs.1 (hs.2.trans hT) hT ha, phaseY]
      split_ifs with h
      · rw [le_antisymm hs.2 h, sub_self, mul_zero]
      · rfl
  have h2 : ∫ s in τ..T, distLR k (phaseSol U V a τ c s) = ∫ _ in τ..T, (0 : ℝ) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hT] at hs
      rw [distLR_phaseSol hk hU hV hτ (hτ.trans hs.1) hs.2 hT ha, phaseY, ite_eq_left hs.1]
  have h3 : ∫ s in (0 : ℝ)..τ, s * (τ - s) = τ ^ 3 / 6 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) τ,
        HasDerivAt (fun s : ℝ => τ * s ^ 2 / 2 - s ^ 3 / 3) (s * (τ - s)) s := fun s _ => by
      have h := (((hasDerivAt_pow 2 s).const_mul τ).div_const 2).sub
        ((hasDerivAt_pow 3 s).div_const 3)
      refine h.congr_deriv ?_
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), h1, h2, h3, intervalIntegral.integral_zero, add_zero]

/-- **The identity of the pair.** For `c = L` and for `c = -L` and `0 ≤ τ ≤ T`:
`‖A_L(T) - A_{-L}(T)‖ = 2 e^{L(T-τ)} L ∫₀ᵀ dist(A_c(s), M_{≤ k}) ds`. -/
theorem norm_phaseSol_sub_eq_two_mul_exp_mul_integral (hk : 1 ≤ k) (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) {a τ L T c : ℝ} (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hT : τ ≤ T)
    (ha : τ ^ 2 / 4 + L * (τ ^ 3 / 6) * Real.exp (L * (T - τ)) ≤ a) (hc : c = L ∨ c = -L) :
    ‖phaseSol U V a τ L T - phaseSol U V a τ (-L) T‖ =
      2 * (Real.exp (L * (T - τ)) *
        (L * ∫ s in (0 : ℝ)..T, distLR k (phaseSol U V a τ c s))) := by
  have hc' : |c| = L := by
    rcases hc with rfl | rfl
    · exact abs_of_nonneg hL
    · rw [abs_neg, abs_of_nonneg hL]
  rw [norm_phaseSol_sub_phaseSol hU hV a hτ hL hT,
    integral_distLR_phaseSol hk hU hV hτ hT (by rwa [hc'])]

/-- **Lower bound with the weight `e^{L(T-τ)}` for every method with rank-`k` information.** Let
the output `Φ F` depend on `F` only through the values of `F` at matrices of rank at most `k`.
For the two `L`-Lipschitz fields `F_L`, `F_{-L}` (equal on `M_{≤ k}`, with the same start of rank
at most `k`) the error at the time `T` is at least `e^{L(T-τ)} L ∫₀ᵀ dist(A(s), M_{≤ k}) ds` for
one of them; the integral is the same for both solutions. -/
theorem exp_mul_integral_distLR_le_max_error (hk : 1 ≤ k) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {a τ L T c : ℝ} (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hT : τ ≤ T)
    (ha : τ ^ 2 / 4 + L * (τ ^ 3 / 6) * Real.exp (L * (T - τ)) ≤ a) (hc : c = L ∨ c = -L)
    (Φ : (ℝ → Matrix m n ℝ → Matrix m n ℝ) → Matrix m n ℝ)
    (hΦ : ∀ F G : ℝ → Matrix m n ℝ → Matrix m n ℝ,
      (∀ t (Z : Matrix m n ℝ), Z.rank ≤ k → F t Z = G t Z) → Φ F = Φ G) :
    Real.exp (L * (T - τ)) * (L * ∫ s in (0 : ℝ)..T, distLR k (phaseSol U V a τ c s)) ≤
      max ‖Φ (phaseField U V a τ L) - phaseSol U V a τ L T‖
        ‖Φ (phaseField U V a τ (-L)) - phaseSol U V a τ (-L) T‖ := by
  have h := half_norm_sub_le_max_error (S := {p : ℝ × Matrix m n ℝ | p.2.rank ≤ k}) Φ
    (fun F G hFG => hΦ F G fun t Z hZ => hFG (t, Z) hZ)
    (F₁ := phaseField U V a τ L) (F₂ := phaseField U V a τ (-L))
    (fun p hp => phaseField_of_rank_le U V a τ L p.1 hp)
    (phaseSol U V a τ L T) (phaseSol U V a τ (-L) T)
  rw [norm_phaseSol_sub_eq_two_mul_exp_mul_integral hk hU hV hτ hL hT ha hc] at h
  linarith

end LeanDLRA.InformationExponentialPairExample

namespace LeanDLRA.InformationExponentialPair

open LeanDLRA.InformationLowerBoundGeneralExample LeanDLRA.InformationExponentialPairExample

/-- **The pair exists in every size and rank.** Let `1 ≤ k`, `k + 1 ≤ card m`, `k + 1 ≤ card n`,
`0 ≤ L`, `0 ≤ τ ≤ T` and `τ²/4 + L (τ³/6) e^{L(T-τ)} ≤ a`. There are two `L`-Lipschitz fields
`F₁`, `F₂` on `m × n` matrices that agree on `M_{≤ k}`, and solutions `A₁`, `A₂` on `[0, T]` from
the same start of rank at most `k`, with `∫₀ᵀ dist(A±(s), M_{≤ k}) ds = τ³/6` and
`‖A₁(T) - A₂(T)‖ = 2 e^{L(T-τ)} L ∫₀ᵀ dist(A±(s), M_{≤ k}) ds`, such that every method whose
output depends on the field only through its values on `M_{≤ k}` has error at least
`e^{L(T-τ)} L ∫₀ᵀ dist(A±(s), M_{≤ k}) ds` for one of the two fields. -/
theorem exists_lowRank_information_pair_exp {m n : Type*} [Fintype m] [Fintype n] {k : ℕ}
    (hk : 1 ≤ k) (hm : k + 1 ≤ Fintype.card m) (hn : k + 1 ≤ Fintype.card n) {a τ L T : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hT : τ ≤ T)
    (ha : τ ^ 2 / 4 + L * (τ ^ 3 / 6) * Real.exp (L * (T - τ)) ≤ a) :
    ∃ (F₁ F₂ : ℝ → Matrix m n ℝ → Matrix m n ℝ) (A₁ A₂ : ℝ → Matrix m n ℝ),
      IsLipschitzField F₁ L ∧ IsLipschitzField F₂ L ∧
      (∀ t (Z : Matrix m n ℝ), Z.rank ≤ k → F₁ t Z = F₂ t Z) ∧
      ODESolution F₁ A₁ 0 T ∧ ODESolution F₂ A₂ 0 T ∧ A₁ 0 = A₂ 0 ∧ (A₁ 0).rank ≤ k ∧
      ∫ s in (0 : ℝ)..T, distLR k (A₁ s) = τ ^ 3 / 6 ∧
      ∫ s in (0 : ℝ)..T, distLR k (A₂ s) = τ ^ 3 / 6 ∧
      ‖A₁ T - A₂ T‖ = 2 * (Real.exp (L * (T - τ)) * (L * (τ ^ 3 / 6))) ∧
      ∀ Φ : (ℝ → Matrix m n ℝ → Matrix m n ℝ) → Matrix m n ℝ,
        (∀ F G : ℝ → Matrix m n ℝ → Matrix m n ℝ,
          (∀ t (Z : Matrix m n ℝ), Z.rank ≤ k → F t Z = G t Z) → Φ F = Φ G) →
        Real.exp (L * (T - τ)) * (L * ∫ s in (0 : ℝ)..T, distLR k (A₁ s)) ≤
          max ‖Φ F₁ - A₁ T‖ ‖Φ F₂ - A₂ T‖ := by
  obtain ⟨U, hU, -⟩ := exists_orthonormal_capture_of_le_card (0 : Matrix m (Fin (k + 1)) ℝ) hm
  obtain ⟨V, hV, -⟩ := exists_orthonormal_capture_of_le_card (0 : Matrix n (Fin (k + 1)) ℝ) hn
  have hLa : |L| = L := abs_of_nonneg hL
  have hLb : |-L| = L := by rw [abs_neg, hLa]
  have hr : (phaseSol U V a τ L 0).rank ≤ k := by
    have h := rank_frameStart_add_smul_le hk U V a 0
    rwa [zero_smul, add_zero, ← phaseSol_zero U V a L hτ] at h
  refine ⟨phaseField U V a τ L, phaseField U V a τ (-L), phaseSol U V a τ L,
    phaseSol U V a τ (-L), ?_, ?_, fun t Z hZ => phaseField_of_rank_le U V a τ L t hZ,
    odeSolution_phaseSol hk hU hV hτ hT (by rwa [hLa]),
    odeSolution_phaseSol hk hU hV hτ hT (by rwa [hLb]),
    by rw [phaseSol_zero U V a L hτ, phaseSol_zero U V a (-L) hτ], hr,
    integral_distLR_phaseSol hk hU hV hτ hT (by rwa [hLa]),
    integral_distLR_phaseSol hk hU hV hτ hT (by rwa [hLb]),
    norm_phaseSol_sub_phaseSol hU hV a hτ hL hT,
    fun Φ hΦ => exp_mul_integral_distLR_le_max_error hk hU hV hτ hL hT ha (Or.inl rfl) Φ hΦ⟩
  · simpa [hLa] using isLipschitzField_phaseField hU hV a τ L
  · simpa [hLb] using isLipschitzField_phaseField hU hV a τ (-L)

end LeanDLRA.InformationExponentialPair

namespace LeanDLRA.InformationExponentialPairExample

/-- The pair for `3 × 4` matrices, `k = 2`, `L = 1`, `τ = 1`, `T = 2`, `a = 1`: the forced error
is `e / 6`, which is `e` times `L ∫₀ᵀ dist(A(s), M_{≤ 2}) ds = 1/6`. -/
example : ∃ (F₁ F₂ : ℝ → Matrix (Fin 3) (Fin 4) ℝ → Matrix (Fin 3) (Fin 4) ℝ)
    (A₁ A₂ : ℝ → Matrix (Fin 3) (Fin 4) ℝ),
      IsLipschitzField F₁ 1 ∧ IsLipschitzField F₂ 1 ∧
      (∀ t (Z : Matrix (Fin 3) (Fin 4) ℝ), Z.rank ≤ 2 → F₁ t Z = F₂ t Z) ∧
      ODESolution F₁ A₁ 0 2 ∧ ODESolution F₂ A₂ 0 2 ∧ A₁ 0 = A₂ 0 ∧ (A₁ 0).rank ≤ 2 ∧
      ∫ s in (0 : ℝ)..2, distLR 2 (A₁ s) = 1 ^ 3 / 6 ∧
      ∫ s in (0 : ℝ)..2, distLR 2 (A₂ s) = 1 ^ 3 / 6 ∧
      ‖A₁ 2 - A₂ 2‖ = 2 * (Real.exp (1 * (2 - 1)) * (1 * (1 ^ 3 / 6))) ∧
      ∀ Φ : (ℝ → Matrix (Fin 3) (Fin 4) ℝ → Matrix (Fin 3) (Fin 4) ℝ) → Matrix (Fin 3) (Fin 4) ℝ,
        (∀ F G : ℝ → Matrix (Fin 3) (Fin 4) ℝ → Matrix (Fin 3) (Fin 4) ℝ,
          (∀ t (Z : Matrix (Fin 3) (Fin 4) ℝ), Z.rank ≤ 2 → F t Z = G t Z) → Φ F = Φ G) →
        Real.exp (1 * (2 - 1)) * (1 * ∫ s in (0 : ℝ)..2, distLR 2 (A₁ s)) ≤
          max ‖Φ F₁ - A₁ 2‖ ‖Φ F₂ - A₂ 2‖ := by
  refine InformationExponentialPair.exists_lowRank_information_pair_exp (a := 1) (by norm_num)
    (by simp) (by simp) zero_le_one zero_le_one (by norm_num) ?_
  have h := Real.exp_one_lt_d9
  rw [show (1 : ℝ) * (2 - 1) = 1 by norm_num]
  linarith

end LeanDLRA.InformationExponentialPairExample
