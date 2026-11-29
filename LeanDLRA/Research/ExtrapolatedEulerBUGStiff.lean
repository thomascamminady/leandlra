import LeanDLRA.Research.ImplicitBUGStiffLocal

/-!
# Extrapolated backward Euler for a stiff row operator: contraction, run bound, defect estimator

Let `B_τ` be the backward Euler step of size `τ` of a dissipative linear problem. The extrapolated
step of size `2 τ` is `Y ↦ 2 B_τ B_τ Y - B_{2τ} Y` (Richardson extrapolation of backward Euler).
The first part of this file is about a linear map `F` on a real inner product space with
`⟪F x, x⟫ ≤ 0` (the scaled operator `τ L`). Here an energy identity shows that the extrapolated
step does not increase the norm, with the dissipated amount written out. The file proves the
algebraic part of the second-order consistency (the distance to the Taylor polynomial of degree
two is at most `16 ‖F³ y‖`), and that the error of any sequence against any reference is the start
error plus the defects of the reference plus the local errors, with the factor one (the local
errors compare each step with the exact step from the same start value and are summed over the
steps; [LubichNick2025] use such a comparison, with other constants).

The second part is about `F(Z) = M Z - Z CᵀC` on matrices, with `M` dissipative and bounded by
`μ` and `C` arbitrary. For approximations `W₁g`, `W₂g`, `Ug` of the three backward Euler values
(for example Galerkin steps in a space of matrices `P Z Q`) the defects in the equations of the
full problem, multiplied from the right by the resolvent of `CᵀC`, give the local error up to
terms with the factor `τ μ`. No constant depends on `C` or on singular values; the terms of the
bounds (defects of the reference, filtered defects) do depend on the data and are not bounded
here.

## Main results

* `ExtrapolatedEulerBUGStiff.sq_norm_eq_of_extrapolatedEuler`: the energy identity.
* `ExtrapolatedEulerBUGStiff.norm_extrapolatedEuler_le`: `‖2 w₂ - u‖ ≤ ‖y‖`.
* `ExtrapolatedEulerBUGStiff.norm_extrapolatedEuler_sub_taylor_le`: consistency.
* `ExtrapolatedEulerBUGStiff.norm_sub_le_add_sum_of_extrapolatedEuler`: the run bound.
* `ExtrapolatedEulerBUGStiff.norm_sub_sub_le_of_filteredDefect`: one backward Euler value and its
  filtered defect.
* `ExtrapolatedEulerBUGStiff.norm_extrapolation_sub_sub_le_of_filteredDefect`: the local error of
  the extrapolated step and the three filtered defects.
* `ExtrapolatedEulerBUGStiff.norm_extrapolation_run_sub_le_of_filteredDefect`: the run bound with
  the computable terms.

## References

* [CerutiLubich2022] for the K-, L- and Galerkin steps whose values are the approximations here.
* [MenaEtAl2018] for the extrapolated backward Euler step in a low-rank setting.
* [LubichNick2025] for the comparison of a parametrized step with the exact step from the same
  start value and the summation over the steps.
-/

open scoped Matrix RealInnerProductSpace LeanDLRA.Frobenius
open Matrix Finset

namespace LeanDLRA

open ImplicitBUGStiffLemmas ImplicitBUGStiffLocal

namespace ExtrapolatedEulerBUGStiff

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Energy identity of the extrapolated backward Euler step.** Let `F` be linear, `u` the
backward Euler value of size two from `y` (`u - 2 F u = y`) and `w₂` the value after two backward
Euler steps of size one (`w₁ - F w₁ = y`, `w₂ - F w₂ = w₁`). Then the squared norm of `y` is the
squared norm of the extrapolated value `2 w₂ - u`, plus `8 ‖u - w₂‖² + 4 ‖F (u - w₂)‖²`, minus
the quadratic form of `F` at three vectors with the weights `4`, `4` and `12`. -/
theorem sq_norm_eq_of_extrapolatedEuler (F : E →ₗ[ℝ] E) {y u w₁ w₂ : E}
    (hu : u - (2 : ℝ) • F u = y) (h1 : w₁ - F w₁ = y) (h2 : w₂ - F w₂ = w₁) :
    ‖y‖ ^ 2 = ‖(2 : ℝ) • w₂ - u‖ ^ 2 + 8 * ‖u - w₂‖ ^ 2 + 4 * ‖F (u - w₂)‖ ^ 2 -
      4 * ⟪F ((2 : ℝ) • w₂ - u - F w₂), (2 : ℝ) • w₂ - u - F w₂⟫ -
      4 * ⟪F (F w₂ + (u - w₂)), F w₂ + (u - w₂)⟫ - 12 * ⟪F (u - w₂), u - w₂⟫ := by
  have hfu : F u = (1 / 2 : ℝ) • (u - y) := by rw [← hu]; module
  have hffw : F (F w₂) = y - w₂ + (2 : ℝ) • F w₂ := by
    have h3 : w₂ - F w₂ - F (w₂ - F w₂) = y := by rw [h2]; exact h1
    rw [map_sub] at h3
    rw [← h3]; module
  simp only [map_sub, map_add, map_smul, hfu, hffw]
  generalize F w₂ = g
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_sub_left, inner_add_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  linarith [real_inner_comm w₂ u, real_inner_comm w₂ y, real_inner_comm w₂ g,
    real_inner_comm u y, real_inner_comm u g, real_inner_comm y g]

/-- For a dissipative linear map the extrapolated backward Euler step loses at least eight times
the squared difference of the two backward Euler approximations:
`‖2 w₂ - u‖² + 8 ‖u - w₂‖² ≤ ‖y‖²`. -/
theorem sq_norm_extrapolatedEuler_add_le (F : E →ₗ[ℝ] E) (hF : ∀ x, ⟪F x, x⟫ ≤ 0)
    {y u w₁ w₂ : E} (hu : u - (2 : ℝ) • F u = y) (h1 : w₁ - F w₁ = y) (h2 : w₂ - F w₂ = w₁) :
    ‖(2 : ℝ) • w₂ - u‖ ^ 2 + 8 * ‖u - w₂‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  have h := sq_norm_eq_of_extrapolatedEuler F hu h1 h2
  have a1 := hF ((2 : ℝ) • w₂ - u - F w₂)
  have a2 := hF (F w₂ + (u - w₂))
  have a3 := hF (u - w₂)
  have a4 := sq_nonneg ‖F (u - w₂)‖
  linarith

/-- **The extrapolated backward Euler step of a dissipative linear problem does not increase
the norm**: `‖2 w₂ - u‖ ≤ ‖y‖`, for every step size. -/
theorem norm_extrapolatedEuler_le (F : E →ₗ[ℝ] E) (hF : ∀ x, ⟪F x, x⟫ ≤ 0)
    {y u w₁ w₂ : E} (hu : u - (2 : ℝ) • F u = y) (h1 : w₁ - F w₁ = y) (h2 : w₂ - F w₂ = w₁) :
    ‖(2 : ℝ) • w₂ - u‖ ≤ ‖y‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have h := sq_norm_extrapolatedEuler_add_le F hF hu h1 h2
  have a := sq_nonneg ‖u - w₂‖
  linarith

/-- The extrapolated backward Euler steps from two start values differ by at most the difference
of the start values. -/
theorem norm_extrapolatedEuler_sub_le (F : E →ₗ[ℝ] E) (hF : ∀ x, ⟪F x, x⟫ ≤ 0)
    {y u w₁ w₂ x v z₁ z₂ : E} (hu : u - (2 : ℝ) • F u = y) (h1 : w₁ - F w₁ = y)
    (h2 : w₂ - F w₂ = w₁) (hv : v - (2 : ℝ) • F v = x) (g1 : z₁ - F z₁ = x)
    (g2 : z₂ - F z₂ = z₁) :
    ‖(2 : ℝ) • w₂ - u - ((2 : ℝ) • z₂ - v)‖ ≤ ‖y - x‖ := by
  have e : (2 : ℝ) • w₂ - u - ((2 : ℝ) • z₂ - v) = (2 : ℝ) • (w₂ - z₂) - (u - v) := by module
  rw [e]
  refine norm_extrapolatedEuler_le F hF (w₁ := w₁ - z₁) ?_ ?_ ?_
  · rw [map_sub, ← hu, ← hv]; module
  · rw [map_sub, ← h1, ← g1]; abel
  · rw [map_sub, ← h2, ← g2]; abel

/-- The backward Euler step of a dissipative linear problem does not increase the norm. -/
theorem norm_le_of_sub_map_eq (F : E →ₗ[ℝ] E) (hF : ∀ x, ⟪F x, x⟫ ≤ 0) {w r : E}
    (h : w - F w = r) : ‖w‖ ≤ ‖r‖ := by
  refine le_of_sq_le_mul (norm_nonneg _) ?_
  have h1 : ⟪w, w⟫ - ⟪F w, w⟫ = ⟪r, w⟫ := by rw [← h, inner_sub_left]
  rw [real_inner_self_eq_norm_sq] at h1
  linarith [hF w, real_inner_le_norm r w]

/-- **Consistency of the extrapolated backward Euler step.** For a dissipative linear map `F`
the extrapolated value differs from the Taylor polynomial `y + 2 F y + 2 F² y` of the flow over
the time two by at most `16 ‖F³ y‖`. -/
theorem norm_extrapolatedEuler_sub_taylor_le (F : E →ₗ[ℝ] E) (hF : ∀ x, ⟪F x, x⟫ ≤ 0)
    {y u w₁ w₂ : E} (hu : u - (2 : ℝ) • F u = y) (h1 : w₁ - F w₁ = y) (h2 : w₂ - F w₂ = w₁) :
    ‖(2 : ℝ) • w₂ - u - (y + (2 : ℝ) • F y + (2 : ℝ) • F (F y))‖ ≤ 16 * ‖F (F (F y))‖ := by
  have hF2 : ∀ x, ⟪((2 : ℝ) • F) x, x⟫ ≤ 0 := fun x => by
    rw [LinearMap.smul_apply, real_inner_smul_left]
    linarith [hF x]
  have hw1 : F w₁ = w₁ - y := by rw [← h1]; abel
  have hw2 : F w₂ = w₂ - w₁ := by rw [← h2]; abel
  have hfu : F u = (1 / 2 : ℝ) • (u - y) := by rw [← hu]; module
  have e1 : w₁ - (y + F y + F (F y)) - F (w₁ - (y + F y + F (F y))) = F (F (F y)) := by
    simp only [map_sub, map_add, hw1]
    abel
  have n1 := norm_le_of_sub_map_eq F hF e1
  have e2 : w₂ - (y + (2 : ℝ) • F y + (3 : ℝ) • F (F y)) -
      F (w₂ - (y + (2 : ℝ) • F y + (3 : ℝ) • F (F y))) =
      w₁ - (y + F y + F (F y)) + (3 : ℝ) • F (F (F y)) := by
    simp only [map_sub, map_add, map_smul, hw2]
    module
  have n2 := norm_le_of_sub_map_eq F hF e2
  have e3 : u - (y + (2 : ℝ) • F y + (4 : ℝ) • F (F y)) -
      ((2 : ℝ) • F) (u - (y + (2 : ℝ) • F y + (4 : ℝ) • F (F y))) =
      (8 : ℝ) • F (F (F y)) := by
    simp only [LinearMap.smul_apply, map_sub, map_add, map_smul, hfu]
    module
  have n3 := norm_le_of_sub_map_eq ((2 : ℝ) • F) hF2 e3
  have m3 : ‖(3 : ℝ) • F (F (F y))‖ = 3 * ‖F (F (F y))‖ :=
    norm_smul_of_nonneg (by norm_num) _
  have m8 : ‖(8 : ℝ) • F (F (F y))‖ = 8 * ‖F (F (F y))‖ :=
    norm_smul_of_nonneg (by norm_num) _
  have n4 := norm_add_le (w₁ - (y + F y + F (F y))) ((3 : ℝ) • F (F (F y)))
  have e4 : (2 : ℝ) • w₂ - u - (y + (2 : ℝ) • F y + (2 : ℝ) • F (F y)) =
      (2 : ℝ) • (w₂ - (y + (2 : ℝ) • F y + (3 : ℝ) • F (F y))) -
        (u - (y + (2 : ℝ) • F y + (4 : ℝ) • F (F y))) := by
    module
  have n5 := norm_sub_le ((2 : ℝ) • (w₂ - (y + (2 : ℝ) • F y + (3 : ℝ) • F (F y))))
    (u - (y + (2 : ℝ) • F y + (4 : ℝ) • F (F y)))
  have m2 : ‖(2 : ℝ) • (w₂ - (y + (2 : ℝ) • F y + (3 : ℝ) • F (F y)))‖ =
      2 * ‖w₂ - (y + (2 : ℝ) • F y + (3 : ℝ) • F (F y))‖ :=
    norm_smul_of_nonneg (by norm_num) _
  rw [e4]
  linarith

/-- **Error of any sequence against any reference: the factor one.** Let `F` be a dissipative
linear map, let `2 W₂ j - U j` be the extrapolated backward Euler step from `Y j` and
`2 XW₂ j - XU j` the one from `X j`. Then

  `‖Y_N - X_N‖ ≤ ‖Y₀ - X₀‖ + ∑_{j<N} (‖X_{j+1} - (2 XW₂_j - XU_j)‖ + ‖Y_{j+1} - (2 W₂_j - U_j)‖)`,

whatever the sequences and the step size are. -/
theorem norm_sub_le_add_sum_of_extrapolatedEuler (F : E →ₗ[ℝ] E) (hF : ∀ x, ⟪F x, x⟫ ≤ 0)
    {N : ℕ} {Y U W₁ W₂ X XU XW₁ XW₂ : ℕ → E}
    (hY : ∀ j < N, U j - (2 : ℝ) • F (U j) = Y j ∧ W₁ j - F (W₁ j) = Y j ∧
      W₂ j - F (W₂ j) = W₁ j)
    (hX : ∀ j < N, XU j - (2 : ℝ) • F (XU j) = X j ∧ XW₁ j - F (XW₁ j) = X j ∧
      XW₂ j - F (XW₂ j) = XW₁ j) :
    ‖Y N - X N‖ ≤ ‖Y 0 - X 0‖ + ∑ j ∈ range N,
      (‖X (j + 1) - ((2 : ℝ) • XW₂ j - XU j)‖ + ‖Y (j + 1) - ((2 : ℝ) • W₂ j - U j)‖) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun j hj => hY j (Nat.lt_succ_of_lt hj))
      fun j hj => hX j (Nat.lt_succ_of_lt hj)
    obtain ⟨a1, a2, a3⟩ := hY n (Nat.lt_succ_self n)
    obtain ⟨b1, b2, b3⟩ := hX n (Nat.lt_succ_self n)
    have n1 := norm_extrapolatedEuler_sub_le F hF a1 a2 a3 b1 b2 b3
    have e3 : Y (n + 1) - X (n + 1) =
        Y (n + 1) - ((2 : ℝ) • W₂ n - U n) +
          ((2 : ℝ) • W₂ n - U n - ((2 : ℝ) • XW₂ n - XU n)) -
            (X (n + 1) - ((2 : ℝ) • XW₂ n - XU n)) := by
      abel
    have n3 := norm_sub_le (Y (n + 1) - ((2 : ℝ) • W₂ n - U n) +
      ((2 : ℝ) • W₂ n - U n - ((2 : ℝ) • XW₂ n - XU n)))
      (X (n + 1) - ((2 : ℝ) • XW₂ n - XU n))
    have n4 := norm_add_le (Y (n + 1) - ((2 : ℝ) • W₂ n - U n))
      ((2 : ℝ) • W₂ n - U n - ((2 : ℝ) • XW₂ n - XU n))
    rw [← e3] at n3
    rw [Finset.sum_range_succ]
    linarith

end InnerProductSpace

section Matrices

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] {M : Matrix m m ℝ}
  {C : Matrix k n ℝ} {τ μ : ℝ}

/-- The scaled operator `Z ↦ τ (M Z - Z CᵀC)` is a linear map with nonpositive quadratic form
in the Frobenius inner product, for `M` dissipative and `τ ≥ 0`. -/
theorem exists_linearMap_inner_nonpos (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hτ : 0 ≤ τ) :
    ∃ F : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ,
      (∀ Z, F Z = τ • (M * Z) - τ • (Z * (Cᵀ * C))) ∧ ∀ Z, ⟪F Z, Z⟫ ≤ 0 := by
  refine ⟨{ toFun := fun Z => τ • (M * Z) - τ • (Z * (Cᵀ * C))
            map_add' := fun A B => by
              simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
              abel
            map_smul' := fun c A => by
              simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub,
                smul_comm c τ] }, fun Z => rfl, fun Z => ?_⟩
  change ⟪τ • (M * Z) - τ • (Z * (Cᵀ * C)), Z⟫ ≤ 0
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, ← Matrix.mul_assoc Z,
    Frobenius.inner_mul_right (Z * Cᵀ) C Z, real_inner_self_eq_norm_sq]
  linarith [mul_nonpos_of_nonneg_of_nonpos hτ (inner_mul_self_nonpos hdiss Z),
    mul_nonneg hτ (sq_nonneg ‖Z * Cᵀ‖)]

/-- **The extrapolated backward Euler step of the full problem is a contraction.** Let
`F(Z) = M Z - Z CᵀC` with `M` dissipative, let `U` be the backward Euler value of size `2 τ` from
`Y` and `W₂` the value after two backward Euler steps of size `τ`. Then
`‖2 W₂ - U‖² + 8 ‖U - W₂‖² ≤ ‖Y‖²`. -/
theorem sq_norm_extrapolation_add_le_of_backwardEuler
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hτ : 0 ≤ τ) {Y U W₁ W₂ : Matrix m n ℝ}
    (hU : U - (2 * τ) • (M * U) + (2 * τ) • (U * (Cᵀ * C)) = Y)
    (h1 : W₁ - τ • (M * W₁) + τ • (W₁ * (Cᵀ * C)) = Y)
    (h2 : W₂ - τ • (M * W₂) + τ • (W₂ * (Cᵀ * C)) = W₁) :
    ‖(2 : ℝ) • W₂ - U‖ ^ 2 + 8 * ‖U - W₂‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
  obtain ⟨F, hFe, hF⟩ := exists_linearMap_inner_nonpos (C := C) hdiss hτ
  exact sq_norm_extrapolatedEuler_add_le F hF (by rw [hFe, ← hU]; module)
    (by rw [hFe, ← h1]; abel) (by rw [hFe, ← h2]; abel)

/-- The extrapolated backward Euler step of the full problem does not increase the Frobenius
norm: `‖2 W₂ - U‖ ≤ ‖Y‖`. -/
theorem norm_extrapolation_le_of_backwardEuler
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hτ : 0 ≤ τ) {Y U W₁ W₂ : Matrix m n ℝ}
    (hU : U - (2 * τ) • (M * U) + (2 * τ) • (U * (Cᵀ * C)) = Y)
    (h1 : W₁ - τ • (M * W₁) + τ • (W₁ * (Cᵀ * C)) = Y)
    (h2 : W₂ - τ • (M * W₂) + τ • (W₂ * (Cᵀ * C)) = W₁) :
    ‖(2 : ℝ) • W₂ - U‖ ≤ ‖Y‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have h := sq_norm_extrapolation_add_le_of_backwardEuler hdiss hτ hU h1 h2
  have a := sq_nonneg ‖U - W₂‖
  linarith

/-- **Error of any sequence against any reference for the full problem.** With the backward
Euler values `U j`, `W₁ j`, `W₂ j` from `Y j` and `XU j`, `XW₁ j`, `XW₂ j` from `X j`,

  `‖Y_N - X_N‖ ≤ ‖Y₀ - X₀‖ + ∑_{j<N} (‖X_{j+1} - (2 XW₂_j - XU_j)‖ + ‖Y_{j+1} - (2 W₂_j - U_j)‖)`.

The first term of the sum is the defect of the reference in the extrapolated step. -/
theorem norm_sub_le_add_sum_of_backwardEuler_extrapolation
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hτ : 0 ≤ τ) {N : ℕ}
    {Y U W₁ W₂ X XU XW₁ XW₂ : ℕ → Matrix m n ℝ}
    (hY : ∀ j < N, U j - (2 * τ) • (M * U j) + (2 * τ) • (U j * (Cᵀ * C)) = Y j ∧
      W₁ j - τ • (M * W₁ j) + τ • (W₁ j * (Cᵀ * C)) = Y j ∧
      W₂ j - τ • (M * W₂ j) + τ • (W₂ j * (Cᵀ * C)) = W₁ j)
    (hX : ∀ j < N, XU j - (2 * τ) • (M * XU j) + (2 * τ) • (XU j * (Cᵀ * C)) = X j ∧
      XW₁ j - τ • (M * XW₁ j) + τ • (XW₁ j * (Cᵀ * C)) = X j ∧
      XW₂ j - τ • (M * XW₂ j) + τ • (XW₂ j * (Cᵀ * C)) = XW₁ j) :
    ‖Y N - X N‖ ≤ ‖Y 0 - X 0‖ + ∑ j ∈ range N,
      (‖X (j + 1) - ((2 : ℝ) • XW₂ j - XU j)‖ + ‖Y (j + 1) - ((2 : ℝ) • W₂ j - U j)‖) := by
  obtain ⟨F, hFe, hF⟩ := exists_linearMap_inner_nonpos (C := C) hdiss hτ
  refine norm_sub_le_add_sum_of_extrapolatedEuler F hF (W₁ := W₁) (XW₁ := XW₁)
    (fun j hj => ?_) fun j hj => ?_
  · obtain ⟨a1, a2, a3⟩ := hY j hj
    exact ⟨by rw [hFe, ← a1]; module, by rw [hFe, ← a2]; abel, by rw [hFe, ← a3]; abel⟩
  · obtain ⟨a1, a2, a3⟩ := hX j hj
    exact ⟨by rw [hFe, ← a1]; module, by rw [hFe, ← a2]; abel, by rw [hFe, ← a3]; abel⟩

/-- The resolvent of `CᵀC` exists: `ρ + τ ρ CᵀC = R` has a solution for `τ ≥ 0`. -/
theorem exists_filteredDefect {m : Type*} [Finite m] (hτ : 0 ≤ τ) (R : Matrix m n ℝ) :
    ∃ ρ : Matrix m n ℝ, ρ + τ • (ρ * (Cᵀ * C)) = R := by
  have := Fintype.ofFinite m
  have h0 : ∀ x : m → ℝ, x ⬝ᵥ (0 : Matrix m m ℝ) *ᵥ x ≤ 0 := fun x => by simp
  obtain ⟨ρ, hρ⟩ := exists_backwardEuler (C := C) h0 hτ R
  refine ⟨ρ, ?_⟩
  rw [← hρ]
  simp

/-- **A backward Euler value and its filtered defect.** Let `W` be the backward Euler value of
the full problem from `R`, let `Wg` be any matrix and `ρ (1 + τ CᵀC)` its defect in the equation
with the right-hand side `R'`. Then `‖Wg - W - ρ‖ ≤ ‖R' - R‖ + τ μ ‖ρ‖`. -/
theorem norm_sub_sub_le_of_filteredDefect (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0)
    (hμ0 : 0 ≤ μ) (hμ : ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x)) (hτ : 0 ≤ τ)
    {W Wg R R' ρ : Matrix m n ℝ} (hW : W - τ • (M * W) + τ • (W * (Cᵀ * C)) = R)
    (hρ : ρ + τ • (ρ * (Cᵀ * C)) = Wg - τ • (M * Wg) + τ • (Wg * (Cᵀ * C)) - R') :
    ‖Wg - W - ρ‖ ≤ ‖R' - R‖ + τ * μ * ‖ρ‖ := by
  have hR' : R' = Wg - τ • (M * Wg) + τ • (Wg * (Cᵀ * C)) - (ρ + τ • (ρ * (Cᵀ * C))) := by
    rw [hρ]; abel
  have e : Wg - W - ρ - τ • (M * (Wg - W - ρ)) + τ • ((Wg - W - ρ) * (Cᵀ * C)) =
      R' - R + τ • (M * ρ) := by
    rw [hR', ← hW]
    simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub]
    abel
  have n1 := norm_le_of_backwardEuler hdiss hτ e
  have n2 := norm_add_le (R' - R) (τ • (M * ρ))
  have n3 : ‖τ • (M * ρ)‖ ≤ τ * μ * ‖ρ‖ := by
    rw [norm_smul, Real.norm_of_nonneg hτ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_mul_le_mul_norm hμ0 hμ ρ) hτ
  linarith

/-- **Local error of an approximate extrapolated step and the filtered defects.** Let
`F(Z) = M Z - Z CᵀC` with `M` dissipative and bounded by `μ`, let `U`, `W₁`, `W₂` be the backward
Euler values of the full problem from `Y` and `Ug`, `W₁g`, `W₂g` any approximations. Let `ρ₁`,
`σ`, `ρU` be the defects of the approximations after multiplication from the right by the
resolvent of `CᵀC`, where the defect of the second half step is taken against `W₁g - ρ₁`. Then

  `‖(2 W₂g - Ug) - (2 W₂ - U) - (2 σ - ρU)‖ ≤ 2 τ μ (‖ρ₁‖ + ‖σ‖ + ‖ρU‖)`. -/
theorem norm_extrapolation_sub_sub_le_of_filteredDefect
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x)) (hτ : 0 ≤ τ)
    {Y U W₁ W₂ Ug W₁g W₂g ρ₁ σ ρU : Matrix m n ℝ}
    (hU : U - (2 * τ) • (M * U) + (2 * τ) • (U * (Cᵀ * C)) = Y)
    (h1 : W₁ - τ • (M * W₁) + τ • (W₁ * (Cᵀ * C)) = Y)
    (h2 : W₂ - τ • (M * W₂) + τ • (W₂ * (Cᵀ * C)) = W₁)
    (hρ₁ : ρ₁ + τ • (ρ₁ * (Cᵀ * C)) = W₁g - τ • (M * W₁g) + τ • (W₁g * (Cᵀ * C)) - Y)
    (hσ : σ + τ • (σ * (Cᵀ * C)) =
      W₂g - τ • (M * W₂g) + τ • (W₂g * (Cᵀ * C)) - (W₁g - ρ₁))
    (hρU : ρU + (2 * τ) • (ρU * (Cᵀ * C)) =
      Ug - (2 * τ) • (M * Ug) + (2 * τ) • (Ug * (Cᵀ * C)) - Y) :
    ‖(2 : ℝ) • W₂g - Ug - ((2 : ℝ) • W₂ - U) - ((2 : ℝ) • σ - ρU)‖ ≤
      2 * (τ * μ) * (‖ρ₁‖ + ‖σ‖ + ‖ρU‖) := by
  have hτ2 : 0 ≤ 2 * τ := by linarith
  have n1 := norm_sub_sub_le_of_filteredDefect hdiss hμ0 hμ hτ h1 hρ₁
  have n2 := norm_sub_sub_le_of_filteredDefect hdiss hμ0 hμ hτ h2 hσ
  have n3 := norm_sub_sub_le_of_filteredDefect hdiss hμ0 hμ hτ2 hU hρU
  rw [sub_self, norm_zero] at n1 n3
  have e1 : W₁g - ρ₁ - W₁ = W₁g - W₁ - ρ₁ := by abel
  rw [e1] at n2
  have e : (2 : ℝ) • W₂g - Ug - ((2 : ℝ) • W₂ - U) - ((2 : ℝ) • σ - ρU) =
      (2 : ℝ) • (W₂g - W₂ - σ) - (Ug - U - ρU) := by
    module
  have n4 := norm_sub_le ((2 : ℝ) • (W₂g - W₂ - σ)) (Ug - U - ρU)
  have m2 : ‖(2 : ℝ) • (W₂g - W₂ - σ)‖ = 2 * ‖W₂g - W₂ - σ‖ :=
    norm_smul_of_nonneg (by norm_num) _
  rw [e]
  nlinarith [n1, n2, n3, n4, m2]

/-- **Run bound of an approximate extrapolated backward Euler method with computable terms.**
Let `F(Z) = M Z - Z CᵀC` with `M` dissipative and bounded by `μ`. In step `j` let `Ug j`,
`W₁g j`, `W₂g j` be approximations of the backward Euler values from `Y j` with the filtered
defects `ρ₁ j`, `σ j`, `ρU j`, and let `ϑ j` bound the distance of `Y (j + 1)` from
`2 W₂g j - Ug j` (the truncation). Then for every reference sequence `X`

  `‖Y_N - X_N‖ ≤ ‖Y₀ - X₀‖ + ∑_{j<N} (‖X_{j+1} - (2 XW₂_j - XU_j)‖ + ϑ_j + ‖2 σ_j - ρU_j‖`
  `    + 2 τ μ (‖ρ₁_j‖ + ‖σ_j‖ + ‖ρU_j‖))`.

The start error is not amplified and no constant depends on `C`. -/
theorem norm_extrapolation_run_sub_le_of_filteredDefect
    (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x)) (hτ : 0 ≤ τ) {N : ℕ}
    {Y U W₁ W₂ X XU XW₁ XW₂ Ug W₁g W₂g ρ₁ σ ρU : ℕ → Matrix m n ℝ} {ϑ : ℕ → ℝ}
    (hY : ∀ j < N, U j - (2 * τ) • (M * U j) + (2 * τ) • (U j * (Cᵀ * C)) = Y j ∧
      W₁ j - τ • (M * W₁ j) + τ • (W₁ j * (Cᵀ * C)) = Y j ∧
      W₂ j - τ • (M * W₂ j) + τ • (W₂ j * (Cᵀ * C)) = W₁ j)
    (hX : ∀ j < N, XU j - (2 * τ) • (M * XU j) + (2 * τ) • (XU j * (Cᵀ * C)) = X j ∧
      XW₁ j - τ • (M * XW₁ j) + τ • (XW₁ j * (Cᵀ * C)) = X j ∧
      XW₂ j - τ • (M * XW₂ j) + τ • (XW₂ j * (Cᵀ * C)) = XW₁ j)
    (hdef : ∀ j < N,
      ρ₁ j + τ • (ρ₁ j * (Cᵀ * C)) =
        W₁g j - τ • (M * W₁g j) + τ • (W₁g j * (Cᵀ * C)) - Y j ∧
      σ j + τ • (σ j * (Cᵀ * C)) =
        W₂g j - τ • (M * W₂g j) + τ • (W₂g j * (Cᵀ * C)) - (W₁g j - ρ₁ j) ∧
      ρU j + (2 * τ) • (ρU j * (Cᵀ * C)) =
        Ug j - (2 * τ) • (M * Ug j) + (2 * τ) • (Ug j * (Cᵀ * C)) - Y j)
    (hϑ : ∀ j < N, ‖Y (j + 1) - ((2 : ℝ) • W₂g j - Ug j)‖ ≤ ϑ j) :
    ‖Y N - X N‖ ≤ ‖Y 0 - X 0‖ + ∑ j ∈ range N,
      (‖X (j + 1) - ((2 : ℝ) • XW₂ j - XU j)‖ + ϑ j + ‖(2 : ℝ) • σ j - ρU j‖ +
        2 * (τ * μ) * (‖ρ₁ j‖ + ‖σ j‖ + ‖ρU j‖)) := by
  refine (norm_sub_le_add_sum_of_backwardEuler_extrapolation hdiss hτ hY hX).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_))
  have hj' := Finset.mem_range.1 hj
  obtain ⟨a1, a2, a3⟩ := hY j hj'
  obtain ⟨d1, d2, d3⟩ := hdef j hj'
  have n1 := norm_extrapolation_sub_sub_le_of_filteredDefect hdiss hμ0 hμ hτ a1 a2 a3 d1 d2 d3
  have n2 := hϑ j hj'
  have e : Y (j + 1) - ((2 : ℝ) • W₂ j - U j) =
      Y (j + 1) - ((2 : ℝ) • W₂g j - Ug j) +
        ((2 : ℝ) • W₂g j - Ug j - ((2 : ℝ) • W₂ j - U j) - ((2 : ℝ) • σ j - ρU j)) +
          ((2 : ℝ) • σ j - ρU j) := by
    abel
  have n3 := norm_add₃_le (a := Y (j + 1) - ((2 : ℝ) • W₂g j - Ug j))
    (b := (2 : ℝ) • W₂g j - Ug j - ((2 : ℝ) • W₂ j - U j) - ((2 : ℝ) • σ j - ρU j))
    (c := (2 : ℝ) • σ j - ρU j)
  rw [← e] at n3
  linarith

end Matrices

end ExtrapolatedEulerBUGStiff

namespace ExtrapolatedEulerBUGStiffExample

open ExtrapolatedEulerBUGStiff

/-- The equations in the hypotheses of
`ExtrapolatedEulerBUGStiff.norm_extrapolation_sub_sub_le_of_filteredDefect` can be met for every
dissipative `M`, every `C`, every `τ ≥ 0`, every start value and every triple of approximations:
the backward Euler values and the filtered defects exist. -/
example {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] {M : Matrix m m ℝ}
    {C : Matrix k n ℝ} {τ : ℝ} (hdiss : ∀ x : m → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0) (hτ : 0 ≤ τ)
    (Y Ug W₁g W₂g : Matrix m n ℝ) :
    ∃ U W₁ W₂ ρ₁ σ ρU : Matrix m n ℝ,
      U - (2 * τ) • (M * U) + (2 * τ) • (U * (Cᵀ * C)) = Y ∧
      W₁ - τ • (M * W₁) + τ • (W₁ * (Cᵀ * C)) = Y ∧
      W₂ - τ • (M * W₂) + τ • (W₂ * (Cᵀ * C)) = W₁ ∧
      ρ₁ + τ • (ρ₁ * (Cᵀ * C)) = W₁g - τ • (M * W₁g) + τ • (W₁g * (Cᵀ * C)) - Y ∧
      σ + τ • (σ * (Cᵀ * C)) = W₂g - τ • (M * W₂g) + τ • (W₂g * (Cᵀ * C)) - (W₁g - ρ₁) ∧
      ρU + (2 * τ) • (ρU * (Cᵀ * C)) =
        Ug - (2 * τ) • (M * Ug) + (2 * τ) • (Ug * (Cᵀ * C)) - Y := by
  have hτ2 : 0 ≤ 2 * τ := by linarith
  obtain ⟨U, hU⟩ := exists_backwardEuler (C := C) hdiss hτ2 Y
  obtain ⟨W₁, h1⟩ := exists_backwardEuler (C := C) hdiss hτ Y
  obtain ⟨W₂, h2⟩ := exists_backwardEuler (C := C) hdiss hτ W₁
  obtain ⟨ρ₁, hρ₁⟩ := exists_filteredDefect (C := C) hτ
    (W₁g - τ • (M * W₁g) + τ • (W₁g * (Cᵀ * C)) - Y)
  obtain ⟨σ, hσ⟩ := exists_filteredDefect (C := C) hτ
    (W₂g - τ • (M * W₂g) + τ • (W₂g * (Cᵀ * C)) - (W₁g - ρ₁))
  obtain ⟨ρU, hρU⟩ := exists_filteredDefect (C := C) hτ2
    (Ug - (2 * τ) • (M * Ug) + (2 * τ) • (Ug * (Cᵀ * C)) - Y)
  exact ⟨U, W₁, W₂, ρ₁, σ, ρU, hU, h1, h2, hρ₁, hσ, hρU⟩

/-- The bound `μ` in the hypotheses exists for every matrix `M`: the square root of the sum of
the squares of its entries will do. -/
example {m : Type*} [Fintype m] (M : Matrix m m ℝ) :
    ∃ μ : ℝ, 0 ≤ μ ∧ ∀ x : m → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ μ ^ 2 * (x ⬝ᵥ x) := by
  refine ⟨√(∑ i, ∑ j, M i j ^ 2), Real.sqrt_nonneg _, fun x => ?_⟩
  have h0 : (0 : ℝ) ≤ ∑ i, ∑ j, M i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (M i j)
  rw [Real.sq_sqrt h0]
  have key : ∀ i, (M *ᵥ x) i * (M *ᵥ x) i ≤ (∑ j, M i j ^ 2) * (x ⬝ᵥ x) := fun i => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) x
    have e1 : (M *ᵥ x) i = ∑ j, M i j * x j := rfl
    have e2 : x ⬝ᵥ x = ∑ j, x j ^ 2 := by simp [dotProduct, pow_two]
    rw [e1, e2, ← pow_two]
    exact h
  calc M *ᵥ x ⬝ᵥ M *ᵥ x = ∑ i, (M *ᵥ x) i * (M *ᵥ x) i := rfl
    _ ≤ ∑ i, (∑ j, M i j ^ 2) * (x ⬝ᵥ x) := Finset.sum_le_sum fun i _ => key i
    _ = (∑ i, ∑ j, M i j ^ 2) * (x ⬝ᵥ x) := (Finset.sum_mul _ _ _).symm

end ExtrapolatedEulerBUGStiffExample

end LeanDLRA
