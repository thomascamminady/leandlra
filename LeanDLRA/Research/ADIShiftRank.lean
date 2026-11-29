import LeanDLRA.Research.ExponentialSumRank

/-!
# Ranks of Lyapunov solutions from repeated geometric ADI shifts

`LeanDLRA.ExponentialSumRank.exists_rank_le_norm_sub_le_of_adi` turns a scalar bound
`|∏_j (x - p_j) / (x + p_j)| ≤ η` on `[c, Λ]` into a low-rank approximation of the solution of
`P Z + Z P = G`, `c ≤ P ≤ Λ`. This file proves such a scalar bound by elementary means, so that
the rank bounds below carry no analytic hypothesis.

* One shift: `|x - p| / (x + p) ≤ (q - 1) / (q + 1)` for `x ∈ [p / q, p q]`
  (`abs_sub_div_add_le`), and `≤ 1` for all `x > 0`, `p ≥ 0` (`abs_sub_div_add_le_one`).
* The `d` shifts `p_i = c q^(2i+1)`, `i < d`, cover `[c, c q^(2d)]` with factor
  `ρ = (q - 1) / (q + 1)` (`abs_prod_geometric_shifts_le`); each repeated `m` times they give
  `|r(x)| ≤ ρ^m` with `k = m d` shifts (`abs_prod_repeated_geometric_shifts_le`). This is the
  classical ADI argument with geometric shifts; with the optimal shifts the relative error is at
  most a Zolotarev number (spectral norm; [BeckermannTownsend2016, Thm. 2.1, Cor. 3.2]), which
  gives the same kind of bound with a smaller constant in `k`.
* `‖Z‖ ≤ ‖G‖ / (2c)` (`norm_le_of_lyapunov`), hence `rank_θ(Z) ≤ m d rank G` as soon as
  `Λ ≤ c q^(2d)` and `ρ^(2m) ‖G‖ ≤ 2cθ` (`epsRank_le_of_repeated_geometric_shifts`).
* Truncated backward Euler runs: `rank Y_{j+1} ≤ m d (2 r₀ + r_f)` for the Lyapunov equation
  (`rank_le_mul_of_truncated_lyapunov_run`), with one weight per column of the start factor
  (`rank_le_mul_of_truncated_lyapunov_run_of_diagonal`), with explicit logarithms for `q = 2`
  (`rank_le_ceil_logb_mul_of_truncated_lyapunov_run`), and for the stacked-factor scheme of a
  Sylvester equation (`rank_le_mul_of_stacked_sylvester_run`).
-/

open scoped Matrix LeanDLRA.Frobenius
open Matrix

namespace LeanDLRA.ADIShiftRank

/-! ### One shift and geometric shifts -/

section Scalar

/-- `|x - p| / (x + p) ≤ 1` for `x > 0` and `p ≥ 0`. -/
theorem abs_sub_div_add_le_one {x p : ℝ} (hx : 0 < x) (hp : 0 ≤ p) :
    |(x - p) / (x + p)| ≤ 1 := by
  have h : 0 < x + p := by linarith
  rw [abs_div, abs_of_pos h, div_le_one h, abs_le]
  constructor <;> linarith

/-- **One shift on a geometric interval.** For `p > 0`, `q ≥ 1` and `x ∈ [p / q, p q]`,
`|x - p| / (x + p) ≤ (q - 1) / (q + 1)`. -/
theorem abs_sub_div_add_le {x p q : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hx₁ : p / q ≤ x)
    (hx₂ : x ≤ p * q) : |(x - p) / (x + p)| ≤ (q - 1) / (q + 1) := by
  have hq0 : 0 < q := by linarith
  have hx : 0 < x := lt_of_lt_of_le (div_pos hp hq0) hx₁
  have h : 0 < x + p := by linarith
  have h1 : p ≤ x * q := (div_le_iff₀ hq0).1 hx₁
  rw [abs_div, abs_of_pos h, div_le_div_iff₀ h (by linarith)]
  rcases abs_cases (x - p) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] <;> nlinarith

/-- Every `x ∈ [c, c q^(2d)]`, `d ≥ 1`, lies in one of the intervals `[c q^(2i), c q^(2i+2)]`,
`i < d`. -/
theorem exists_lt_mul_pow_le_and_le_mul_pow {c q x : ℝ} {d : ℕ} (hd : 0 < d) (hx₁ : c ≤ x)
    (hx₂ : x ≤ c * q ^ (2 * d)) :
    ∃ i < d, c * q ^ (2 * i) ≤ x ∧ x ≤ c * q ^ (2 * i + 2) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : 0 < d ∧ x ≤ c * q ^ (2 * d)
    · obtain ⟨i, hi, h1, h2⟩ := ih h.1 h.2
      exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
    · refine ⟨d, Nat.lt_succ_self d, ?_, by rwa [show 2 * d + 2 = 2 * (d + 1) by ring]⟩
      rcases Nat.eq_zero_or_pos d with rfl | hd'
      · simpa using hx₁
      · exact le_of_not_ge fun h' => h ⟨hd', h'⟩

/-- **Geometric shifts.** For `c > 0`, `q ≥ 1`, `d ≥ 1`, the `d` shifts `p_i = c q^(2i+1)`
satisfy `|∏_{i < d} (x - p_i) / (x + p_i)| ≤ (q - 1) / (q + 1)` on `[c, c q^(2d)]`. -/
theorem abs_prod_geometric_shifts_le {c q x : ℝ} {d : ℕ} (hc : 0 < c) (hq : 1 ≤ q) (hd : 0 < d)
    (hx₁ : c ≤ x) (hx₂ : x ≤ c * q ^ (2 * d)) :
    |∏ i ∈ Finset.range d, (x - c * q ^ (2 * i + 1)) / (x + c * q ^ (2 * i + 1))|
      ≤ (q - 1) / (q + 1) := by
  have hq0 : 0 < q := by linarith
  have hx : 0 < x := lt_of_lt_of_le hc hx₁
  obtain ⟨i, hi, h1, h2⟩ := exists_lt_mul_pow_le_and_le_mul_pow hd hx₁ hx₂
  have hi' : |(x - c * q ^ (2 * i + 1)) / (x + c * q ^ (2 * i + 1))| ≤ (q - 1) / (q + 1) := by
    refine abs_sub_div_add_le (by positivity) hq ?_ ?_
    · rw [div_le_iff₀ hq0]
      calc c * q ^ (2 * i + 1) = c * q ^ (2 * i) * q := by ring
        _ ≤ x * q := mul_le_mul_of_nonneg_right h1 hq0.le
    · rw [show c * q ^ (2 * i + 1) * q = c * q ^ (2 * i + 2) by ring]
      exact h2
  rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hi)]
  calc _ ≤ (q - 1) / (q + 1) * 1 := by
        refine mul_le_mul hi' (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => ?_)
          (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          (div_nonneg (by linarith) (by linarith))
        exact abs_sub_div_add_le_one hx (by positivity)
    _ = (q - 1) / (q + 1) := mul_one _

/-- A product over `m d` indices of a function of the index modulo `d` is the `m`-th power of
the product over one period. -/
theorem prod_range_mul_mod (g : ℕ → ℝ) (m d : ℕ) :
    ∏ j ∈ Finset.range (m * d), g (j % d) = (∏ i ∈ Finset.range d, g i) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.1 hi)]

/-- **Repeated geometric shifts.** For `c > 0`, `q ≥ 1`, `d ≥ 1`, the `m d` shifts
`p_j = c q^(2 (j mod d) + 1)` (each of the `d` geometric shifts taken `m` times) satisfy
`|∏_{j < m d} (x - p_j) / (x + p_j)| ≤ ((q - 1) / (q + 1))^m` on `[c, c q^(2d)]`. -/
theorem abs_prod_repeated_geometric_shifts_le {c q x : ℝ} {d : ℕ} (hc : 0 < c) (hq : 1 ≤ q)
    (hd : 0 < d) (hx₁ : c ≤ x) (hx₂ : x ≤ c * q ^ (2 * d)) (m : ℕ) :
    |∏ j ∈ Finset.range (m * d),
        (x - c * q ^ (2 * (j % d) + 1)) / (x + c * q ^ (2 * (j % d) + 1))|
      ≤ ((q - 1) / (q + 1)) ^ m := by
  rw [prod_range_mul_mod (fun i => (x - c * q ^ (2 * i + 1)) / (x + c * q ^ (2 * i + 1))) m d,
    abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_prod_geometric_shifts_le hc hq hd hx₁ hx₂) m

end Scalar

/-! ### The Lyapunov solution -/

section Lyapunov

variable {n : Type*} [Fintype n] [DecidableEq n] {P Z G : Matrix n n ℝ} {c Λ q θ : ℝ} {m d : ℕ}

/-- **Norm of the Lyapunov solution.** If `P ⪰ c > 0` and `P Z + Z P = G`, then
`‖Z‖ ≤ ‖G‖ / (2c)` in the Frobenius norm. -/
theorem norm_le_of_lyapunov (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef) (hc : 0 < c)
    (hZ : P * Z + Z * P = G) : ‖Z‖ ≤ ‖G‖ / (2 * c) := by
  have e : (2 * c)⁻¹ * c = 1 / 2 := by field_simp
  have hstep : Z + (2 * c)⁻¹ • ((P - c • (1 : Matrix n n ℝ)) * Z
      + Z * (P - c • (1 : Matrix n n ℝ))) = (2 * c)⁻¹ • G := by
    rw [← hZ]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_add, smul_sub, smul_smul, e]
    module
  have hP0 : (P - c • (1 : Matrix n n ℝ) - (0 : ℝ) • (1 : Matrix n n ℝ)).PosSemidef := by
    simpa using hP
  have h1 := LoewnerRank.mul_norm_le_of_add_smul_lyapunov hP0 (by positivity) hstep
  rw [mul_zero, add_zero, one_mul, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
  rwa [div_eq_inv_mul]

/-- **Repeated geometric shifts give low-rank approximations of Lyapunov solutions.** Let
`c ≤ P ≤ Λ` with `c > 0`, `P Z + Z P = G`, `q ≥ 1`, `d ≥ 1` and `Λ ≤ c q^(2d)`. Then for every
`m` there is `Z_k` with `rank Z_k ≤ m d rank G` and
`‖Z - Z_k‖ ≤ ((q - 1) / (q + 1))^(2m) ‖Z‖`. -/
theorem exists_rank_le_norm_sub_le_of_repeated_geometric_shifts
    (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef)
    (hΛ : (Λ • (1 : Matrix n n ℝ) - P).PosSemidef) (hc : 0 < c) (hq : 1 ≤ q) (hd : 0 < d)
    (hgrid : Λ ≤ c * q ^ (2 * d)) (hZ : P * Z + Z * P = G) (m : ℕ) :
    ∃ Zk : Matrix n n ℝ, Zk.rank ≤ m * d * G.rank ∧
      ‖Z - Zk‖ ≤ ((q - 1) / (q + 1)) ^ (2 * m) * ‖Z‖ := by
  have hρ : 0 ≤ (q - 1) / (q + 1) := div_nonneg (by linarith) (by linarith)
  have hq0 : 0 < q := by linarith
  obtain ⟨Zk, hr, hn⟩ := ExponentialSumRank.exists_rank_le_norm_sub_le_of_adi hP hΛ hc
    (pow_nonneg hρ m) hZ (fun j => c * q ^ (2 * (j % d) + 1)) (m * d)
    (fun j _ => by positivity)
    (fun x hx => abs_prod_repeated_geometric_shifts_le hc hq hd hx.1 (hx.2.trans hgrid) m)
  refine ⟨Zk, hr, ?_⟩
  rwa [← pow_mul, mul_comm m 2] at hn

/-- **The `θ`-rank of a Lyapunov solution, without an analytic hypothesis.** Let `c ≤ P ≤ Λ`
with `c > 0`, `P Z + Z P = G`, `q ≥ 1`, `d ≥ 1` and `Λ ≤ c q^(2d)`. If
`((q - 1) / (q + 1))^(2m) ‖G‖ ≤ 2cθ`, then `rank_θ(Z) ≤ m d rank G`. -/
theorem epsRank_le_of_repeated_geometric_shifts (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef)
    (hΛ : (Λ • (1 : Matrix n n ℝ) - P).PosSemidef) (hc : 0 < c) (hq : 1 ≤ q) (hd : 0 < d)
    (hgrid : Λ ≤ c * q ^ (2 * d)) (hZ : P * Z + Z * P = G)
    (hθ : ((q - 1) / (q + 1)) ^ (2 * m) * ‖G‖ ≤ 2 * c * θ) : epsRank θ Z ≤ m * d * G.rank := by
  have hρ : 0 ≤ (q - 1) / (q + 1) := div_nonneg (by linarith) (by linarith)
  obtain ⟨Zk, hr, hn⟩ :=
    exists_rank_le_norm_sub_le_of_repeated_geometric_shifts hP hΛ hc hq hd hgrid hZ m
  refine epsRank_le_of_norm_sub_le hr (hn.trans ?_)
  have h2c : 0 < 2 * c := by positivity
  calc ((q - 1) / (q + 1)) ^ (2 * m) * ‖Z‖
      ≤ ((q - 1) / (q + 1)) ^ (2 * m) * (‖G‖ / (2 * c)) :=
        mul_le_mul_of_nonneg_left (norm_le_of_lyapunov hP hc hZ) (pow_nonneg hρ _)
    _ = ((q - 1) / (q + 1)) ^ (2 * m) * ‖G‖ / (2 * c) := by ring
    _ ≤ θ := by
        rw [div_le_iff₀ h2c]
        linarith

end Lyapunov

/-! ### Majorants of the Lyapunov image of a start -/

/-- `P` is symmetric if `P - c` is positive semidefinite. -/
private theorem transpose_eq_of_posSemidef_sub_smul_one {n : Type*} [DecidableEq n]
    {P : Matrix n n ℝ} {c : ℝ} (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef) : Pᵀ = P := by
  have h := hP.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, transpose_one] at h
  exact sub_left_injective h

section Majorant

variable {n : Type*} [Fintype n]

/-- A matrix `M D Mᵀ` with a nonnegative diagonal `D` is positive semidefinite. -/
private theorem posSemidef_mul_diagonal_mul_transpose {p k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix p k ℝ) {s : k → ℝ} (hs : ∀ i, 0 ≤ s i) : (M * diagonal s * Mᵀ).PosSemidef := by
  have h : (diagonal s).PosSemidef := posSemidef_diagonal_iff.2 hs
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.mul_mul_conjTranspose_same M

/-- **A low-rank majorant with one weight per column.** For symmetric `P`, a factor `W` with
columns indexed by `k` and weights `t_i > 0`, the matrix
`F₀ = W D Wᵀ + (P W) D⁻¹ (P W)ᵀ`, `D = diag(t)`, is positive semidefinite, satisfies
`P (W Wᵀ) + (W Wᵀ) P ⪯ F₀` (the difference is `(W D - P W) D⁻¹ (W D - P W)ᵀ`) and
`rank F₀ ≤ 2 |k|`. -/
theorem posSemidef_sub_lyapunov_of_diagonal {k : Type*} [Fintype k] [DecidableEq k]
    {P : Matrix n n ℝ} (hP : Pᵀ = P) (W : Matrix n k ℝ) {t : k → ℝ} (ht : ∀ i, 0 < t i) :
    (W * diagonal t * Wᵀ + P * W * diagonal (fun i => (t i)⁻¹) * (P * W)ᵀ
        - (P * (W * Wᵀ) + W * Wᵀ * P)).PosSemidef ∧
      (W * diagonal t * Wᵀ + P * W * diagonal (fun i => (t i)⁻¹) * (P * W)ᵀ).PosSemidef ∧
      (W * diagonal t * Wᵀ + P * W * diagonal (fun i => (t i)⁻¹) * (P * W)ᵀ).rank
        ≤ 2 * Fintype.card k := by
  have hti : ∀ i, 0 ≤ (t i)⁻¹ := fun i => inv_nonneg.2 (ht i).le
  have hD : diagonal t * diagonal (fun i => (t i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (ht i).ne'
  have hD' : diagonal (fun i => (t i)⁻¹) * diagonal t = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (ht i).ne'
  have hD₁ : ∀ M : Matrix k n ℝ, diagonal t * (diagonal (fun i => (t i)⁻¹) * M) = M :=
    fun M => by rw [← Matrix.mul_assoc, hD, Matrix.one_mul]
  have hD₂ : ∀ M : Matrix k n ℝ, diagonal (fun i => (t i)⁻¹) * (diagonal t * M) = M :=
    fun M => by rw [← Matrix.mul_assoc, hD', Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · have e : W * diagonal t * Wᵀ + P * W * diagonal (fun i => (t i)⁻¹) * (P * W)ᵀ
        - (P * (W * Wᵀ) + W * Wᵀ * P)
        = (W * diagonal t - P * W) * diagonal (fun i => (t i)⁻¹)
          * (W * diagonal t - P * W)ᵀ := by
      simp only [transpose_sub, transpose_mul, diagonal_transpose, hP, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.mul_assoc, hD₁, hD₂]
      abel
    rw [e]
    exact posSemidef_mul_diagonal_mul_transpose _ hti
  · exact (posSemidef_mul_diagonal_mul_transpose W fun i => (ht i).le).add
      (posSemidef_mul_diagonal_mul_transpose (P * W) hti)
  · rw [show W * diagonal t * Wᵀ + P * W * diagonal (fun i => (t i)⁻¹) * (P * W)ᵀ
        = fromCols (W * diagonal t) (P * W * diagonal fun i => (t i)⁻¹)
          * (fromCols W (P * W))ᵀ by rw [transpose_fromCols, fromCols_mul_fromRows]]
    refine (Matrix.rank_mul_le_left _ _).trans ((fromCols _ _).rank_le_card_width.trans ?_)
    rw [Fintype.card_sum]
    omega

end Majorant

/-! ### Truncated backward Euler runs -/

section Runs

/-- A Gram matrix `V Vᵀ` is positive semidefinite. -/
private theorem posSemidef_mul_transpose_self_real {p k : Type*} [Fintype k] (V : Matrix p k ℝ) :
    (V * Vᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose V

/-- **Ranks of a truncated backward Euler run below a stationary majorant.** Let `c ≤ P ≤ Λ` with
`c > 0`, `q ≥ 1`, `d ≥ 1`, `Λ ≤ c q^(2d)`, and consider the backward Euler run `X_j` of
`A' = -PA - AP + F`, `F ⪰ 0`, together with a truncated run `Y_j` as in
`LoewnerRank.rank_le_epsRank_of_truncated_lyapunov_run`. If `F₀ ⪰ 0` dominates the Lyapunov image
of the start, `P X₀ + X₀ P ⪯ F₀`, and `((q - 1) / (q + 1))^(2m) ‖F₀ + F‖ ≤ 2cθ`, then for every
step size, after every step, `rank Y_{j+1} ≤ m d rank (F₀ + F)`. -/
theorem rank_le_mul_of_truncated_lyapunov_run_of_majorant {n : Type*} [Fintype n]
    [DecidableEq n] {P F F₀ : Matrix n n ℝ} {c Λ q h θ : ℝ} {m d : ℕ}
    (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef)
    (hΛ : (Λ • (1 : Matrix n n ℝ) - P).PosSemidef) (hc : 0 < c) (hq : 1 ≤ q) (hd : 0 < d)
    (hgrid : Λ ≤ c * q ^ (2 * d)) (hh : 0 ≤ h) (hF : F.PosSemidef) (hF₀ : F₀.PosSemidef)
    (hθ : ((q - 1) / (q + 1)) ^ (2 * m) * ‖F₀ + F‖ ≤ 2 * c * θ)
    {N : ℕ} {X Y Yh : ℕ → Matrix n n ℝ}
    (hX : ∀ j < N, X (j + 1) + h • (P * X (j + 1) + X (j + 1) * P) = X j + h • F)
    (hYh : ∀ j < N, Yh (j + 1) + h • (P * Yh (j + 1) + Yh (j + 1) * P) = Y j + h • F)
    (hY0 : (Y 0).PosSemidef) (hXY0 : (X 0 - Y 0).PosSemidef)
    (hF₀X : (F₀ - (P * X 0 + X 0 * P)).PosSemidef)
    (hYpos : ∀ j < N, (Y (j + 1)).PosSemidef)
    (hYle : ∀ j < N, (Yh (j + 1) - Y (j + 1)).PosSemidef)
    (hYrank : ∀ j < N, (Y (j + 1)).rank ≤ epsRank θ (Yh (j + 1))) :
    ∀ j < N, (Y (j + 1)).rank ≤ m * d * (F₀ + F).rank := by
  obtain ⟨S, hS, -⟩ := StationaryDomination.existsUnique_lyapunov hP hc (F₀ + F)
  have hSX := StationaryDomination.posSemidef_sub_of_lyapunov_le hP hc hF hS hF₀X
  have hρ : 0 ≤ (q - 1) / (q + 1) := div_nonneg (by linarith) (by linarith)
  have hθ0 : 0 ≤ θ := by
    have h1 : 0 ≤ 2 * c * θ := (mul_nonneg (pow_nonneg hρ _) (norm_nonneg _)).trans hθ
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  have hP0 : P.PosSemidef := by simpa using hP.add (Matrix.PosSemidef.one.smul hc.le)
  have hrun := StationaryDomination.rank_le_epsRank_of_truncated_lyapunov_run_of_stationary hP0
    hF hF₀ hh hθ0 hS hX hYh hY0 hXY0 hSX hYpos hYle hYrank
  have heps := epsRank_le_of_repeated_geometric_shifts hP hΛ hc hq hd hgrid hS hθ
  intro j hj
  exact (hrun j hj).2.2.trans heps

/-- **Ranks of a truncated backward Euler run, without an analytic hypothesis.** Let `c ≤ P ≤ Λ`
with `c > 0`, and consider the backward Euler run `X_j` of `A' = -PA - AP + Wf Wfᵀ` from
`X₀ = W₀ W₀ᵀ` together with a truncated run `Y_j` as in
`LoewnerRank.rank_le_epsRank_of_truncated_lyapunov_run`. If `q ≥ 1`, `d ≥ 1`, `Λ ≤ c q^(2d)` and
`((q - 1) / (q + 1))^(2m) ‖t W₀ W₀ᵀ + t⁻¹ (P W₀)(P W₀)ᵀ + Wf Wfᵀ‖ ≤ 2cθ` for some `t > 0`, then
for every step size, after every step, `rank Y_{j+1} ≤ m d (2 r₀ + r_f)`, where `r₀` and `r_f`
are the numbers of columns of `W₀` and `Wf`. -/
theorem rank_le_mul_of_truncated_lyapunov_run {n k₀ f : Type*} [Fintype n] [DecidableEq n]
    [Fintype k₀] [Fintype f] {P : Matrix n n ℝ} {c Λ q t h θ : ℝ} {m d : ℕ}
    {W₀ : Matrix n k₀ ℝ} {Wf : Matrix n f ℝ} (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef)
    (hΛ : (Λ • (1 : Matrix n n ℝ) - P).PosSemidef) (hc : 0 < c) (hq : 1 ≤ q) (hd : 0 < d)
    (hgrid : Λ ≤ c * q ^ (2 * d)) (ht : 0 < t) (hh : 0 ≤ h)
    (hθ : ((q - 1) / (q + 1)) ^ (2 * m)
      * ‖t • (W₀ * W₀ᵀ) + t⁻¹ • (P * W₀ * (P * W₀)ᵀ) + Wf * Wfᵀ‖ ≤ 2 * c * θ)
    {N : ℕ} {X Y Yh : ℕ → Matrix n n ℝ} (hX0 : X 0 = W₀ * W₀ᵀ)
    (hX : ∀ j < N, X (j + 1) + h • (P * X (j + 1) + X (j + 1) * P) = X j + h • (Wf * Wfᵀ))
    (hYh : ∀ j < N, Yh (j + 1) + h • (P * Yh (j + 1) + Yh (j + 1) * P) = Y j + h • (Wf * Wfᵀ))
    (hY0 : (Y 0).PosSemidef) (hXY0 : (X 0 - Y 0).PosSemidef)
    (hYpos : ∀ j < N, (Y (j + 1)).PosSemidef)
    (hYle : ∀ j < N, (Yh (j + 1) - Y (j + 1)).PosSemidef)
    (hYrank : ∀ j < N, (Y (j + 1)).rank ≤ epsRank θ (Yh (j + 1))) :
    ∀ j < N, (Y (j + 1)).rank ≤ m * d * (2 * Fintype.card k₀ + Fintype.card f) := by
  obtain ⟨h1, h2⟩ := StationaryDomination.posSemidef_sub_lyapunov_of_smul_add_inv_smul
    (transpose_eq_of_posSemidef_sub_smul_one hP) W₀ ht
  have hF₀ : (t • (W₀ * W₀ᵀ) + t⁻¹ • (P * W₀ * (P * W₀)ᵀ)).PosSemidef :=
    ((posSemidef_mul_transpose_self_real W₀).smul ht.le).add
      ((posSemidef_mul_transpose_self_real _).smul (inv_nonneg.mpr ht.le))
  have hG : (t • (W₀ * W₀ᵀ) + t⁻¹ • (P * W₀ * (P * W₀)ᵀ) + Wf * Wfᵀ).rank
      ≤ 2 * Fintype.card k₀ + Fintype.card f :=
    (EckartYoung.rank_add_le _ _).trans
      (add_le_add h2 ((Matrix.rank_mul_le_left _ _).trans Wf.rank_le_card_width))
  have hrun := rank_le_mul_of_truncated_lyapunov_run_of_majorant hP hΛ hc hq hd hgrid hh
    (posSemidef_mul_transpose_self_real Wf) hF₀ hθ hX hYh hY0 hXY0 (by rw [hX0]; exact h1)
    hYpos hYle hYrank
  intro j hj
  exact (hrun j hj).trans (Nat.mul_le_mul_left _ hG)

/-- **The same with one weight per column of the start factor.** In the setting of
`rank_le_mul_of_truncated_lyapunov_run`, the condition on the tolerance may use the majorant
`W₀ D W₀ᵀ + (P W₀) D⁻¹ (P W₀)ᵀ` with `D = diag(t)`, `t_i > 0`: if
`((q - 1) / (q + 1))^(2m) ‖W₀ D W₀ᵀ + (P W₀) D⁻¹ (P W₀)ᵀ + Wf Wfᵀ‖ ≤ 2cθ`, then
`rank Y_{j+1} ≤ m d (2 r₀ + r_f)` for every step size, after every step. -/
theorem rank_le_mul_of_truncated_lyapunov_run_of_diagonal {n k₀ f : Type*} [Fintype n]
    [DecidableEq n] [Fintype k₀] [DecidableEq k₀] [Fintype f] {P : Matrix n n ℝ}
    {c Λ q h θ : ℝ} {m d : ℕ} {t : k₀ → ℝ} {W₀ : Matrix n k₀ ℝ} {Wf : Matrix n f ℝ}
    (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef)
    (hΛ : (Λ • (1 : Matrix n n ℝ) - P).PosSemidef) (hc : 0 < c) (hq : 1 ≤ q) (hd : 0 < d)
    (hgrid : Λ ≤ c * q ^ (2 * d)) (ht : ∀ i, 0 < t i) (hh : 0 ≤ h)
    (hθ : ((q - 1) / (q + 1)) ^ (2 * m)
      * ‖W₀ * diagonal t * W₀ᵀ + P * W₀ * diagonal (fun i => (t i)⁻¹) * (P * W₀)ᵀ
        + Wf * Wfᵀ‖ ≤ 2 * c * θ)
    {N : ℕ} {X Y Yh : ℕ → Matrix n n ℝ} (hX0 : X 0 = W₀ * W₀ᵀ)
    (hX : ∀ j < N, X (j + 1) + h • (P * X (j + 1) + X (j + 1) * P) = X j + h • (Wf * Wfᵀ))
    (hYh : ∀ j < N, Yh (j + 1) + h • (P * Yh (j + 1) + Yh (j + 1) * P) = Y j + h • (Wf * Wfᵀ))
    (hY0 : (Y 0).PosSemidef) (hXY0 : (X 0 - Y 0).PosSemidef)
    (hYpos : ∀ j < N, (Y (j + 1)).PosSemidef)
    (hYle : ∀ j < N, (Yh (j + 1) - Y (j + 1)).PosSemidef)
    (hYrank : ∀ j < N, (Y (j + 1)).rank ≤ epsRank θ (Yh (j + 1))) :
    ∀ j < N, (Y (j + 1)).rank ≤ m * d * (2 * Fintype.card k₀ + Fintype.card f) := by
  obtain ⟨h1, hF₀, h2⟩ := posSemidef_sub_lyapunov_of_diagonal
    (transpose_eq_of_posSemidef_sub_smul_one hP) W₀ ht
  have hG : (W₀ * diagonal t * W₀ᵀ + P * W₀ * diagonal (fun i => (t i)⁻¹) * (P * W₀)ᵀ
      + Wf * Wfᵀ).rank ≤ 2 * Fintype.card k₀ + Fintype.card f :=
    (EckartYoung.rank_add_le _ _).trans
      (add_le_add h2 ((Matrix.rank_mul_le_left _ _).trans Wf.rank_le_card_width))
  have hrun := rank_le_mul_of_truncated_lyapunov_run_of_majorant hP hΛ hc hq hd hgrid hh
    (posSemidef_mul_transpose_self_real Wf) hF₀ hθ hX hYh hY0 hXY0 (by rw [hX0]; exact h1)
    hYpos hYle hYrank
  intro j hj
  exact (hrun j hj).trans (Nat.mul_le_mul_left _ hG)

/-- `a ≤ 9^⌈log₉ a⌉₊` for `a ≥ 0`. -/
private theorem le_nine_pow_ceil_logb {a : ℝ} (ha : 0 ≤ a) :
    a ≤ (9 : ℝ) ^ ⌈Real.logb 9 a⌉₊ := by
  rcases ha.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · have h := Nat.le_ceil (Real.logb 9 a)
    rwa [Real.logb_le_iff_le_rpow (by norm_num) hpos, Real.rpow_natCast] at h

/-- **Explicit logarithms.** In the setting of `rank_le_mul_of_truncated_lyapunov_run` with
`c < Λ` and `θ > 0`, write `G_t = t W₀ W₀ᵀ + t⁻¹ (P W₀)(P W₀)ᵀ + Wf Wfᵀ`. Then for every step
size, after every step,
`rank Y_{j+1} ≤ ⌈log₉ (‖G_t‖ / (2cθ))⌉₊ ⌈log₄ (Λ / c)⌉₊ (2 r₀ + r_f)`
(the shifts `2c 4^i`, `i < ⌈log₄ (Λ / c)⌉₊`, each repeated `⌈log₉ (‖G_t‖ / (2cθ))⌉₊` times). -/
theorem rank_le_ceil_logb_mul_of_truncated_lyapunov_run {n k₀ f : Type*} [Fintype n]
    [DecidableEq n] [Fintype k₀] [Fintype f] {P : Matrix n n ℝ} {c Λ t h θ : ℝ}
    {W₀ : Matrix n k₀ ℝ} {Wf : Matrix n f ℝ} (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef)
    (hΛ : (Λ • (1 : Matrix n n ℝ) - P).PosSemidef) (hc : 0 < c) (hcΛ : c < Λ) (ht : 0 < t)
    (hh : 0 ≤ h) (hθ : 0 < θ)
    {N : ℕ} {X Y Yh : ℕ → Matrix n n ℝ} (hX0 : X 0 = W₀ * W₀ᵀ)
    (hX : ∀ j < N, X (j + 1) + h • (P * X (j + 1) + X (j + 1) * P) = X j + h • (Wf * Wfᵀ))
    (hYh : ∀ j < N, Yh (j + 1) + h • (P * Yh (j + 1) + Yh (j + 1) * P) = Y j + h • (Wf * Wfᵀ))
    (hY0 : (Y 0).PosSemidef) (hXY0 : (X 0 - Y 0).PosSemidef)
    (hYpos : ∀ j < N, (Y (j + 1)).PosSemidef)
    (hYle : ∀ j < N, (Yh (j + 1) - Y (j + 1)).PosSemidef)
    (hYrank : ∀ j < N, (Y (j + 1)).rank ≤ epsRank θ (Yh (j + 1))) :
    ∀ j < N, (Y (j + 1)).rank
      ≤ ⌈Real.logb 9 (‖t • (W₀ * W₀ᵀ) + t⁻¹ • (P * W₀ * (P * W₀)ᵀ) + Wf * Wfᵀ‖
          / (2 * c * θ))⌉₊ * ⌈Real.logb 4 (Λ / c)⌉₊
        * (2 * Fintype.card k₀ + Fintype.card f) := by
  have h2cθ : 0 < 2 * c * θ := by positivity
  have hΛc : 1 < Λ / c := (one_lt_div hc).2 hcΛ
  have hd : 0 < ⌈Real.logb 4 (Λ / c)⌉₊ := Nat.ceil_pos.2 (Real.logb_pos (by norm_num) hΛc)
  have hgrid : Λ ≤ c * (2 : ℝ) ^ (2 * ⌈Real.logb 4 (Λ / c)⌉₊) := by
    have h1 := Nat.le_ceil (Real.logb 4 (Λ / c))
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_natCast] at h1
    rw [pow_mul, show ((2 : ℝ) ^ 2) = 4 by norm_num, mul_comm]
    exact (div_le_iff₀ hc).1 h1
  have hθ' : (((2 : ℝ) - 1) / (2 + 1)) ^ (2 * ⌈Real.logb 9
      (‖t • (W₀ * W₀ᵀ) + t⁻¹ • (P * W₀ * (P * W₀)ᵀ) + Wf * Wfᵀ‖ / (2 * c * θ))⌉₊)
      * ‖t • (W₀ * W₀ᵀ) + t⁻¹ • (P * W₀ * (P * W₀)ᵀ) + Wf * Wfᵀ‖ ≤ 2 * c * θ := by
    have h9 := le_nine_pow_ceil_logb (div_nonneg
      (norm_nonneg (t • (W₀ * W₀ᵀ) + t⁻¹ • (P * W₀ * (P * W₀)ᵀ) + Wf * Wfᵀ)) h2cθ.le)
    rw [div_le_iff₀ h2cθ] at h9
    rw [pow_mul, show (((2 : ℝ) - 1) / (2 + 1)) ^ 2 = 9⁻¹ by norm_num, inv_pow,
      inv_mul_le_iff₀ (by positivity)]
    exact h9
  exact rank_le_mul_of_truncated_lyapunov_run hP hΛ hc one_le_two hd hgrid ht hh hθ' hX0 hX hYh
    hY0 hXY0 hYpos hYle hYrank

/-- **Ranks of the stacked-factor scheme for a Sylvester equation, without an analytic
hypothesis.** In the setting of
`StationaryDomination.rank_le_epsRank_and_norm_sub_le_of_shifted_lift` (`P ⪰ α`, `Q ⪰ β`,
`2σ = β - α`, lifted operator `𝒫 = diag(P + σ, Q - σ)`, stacked forcing factor `Wf`) with
`a = α + β > 0`, `𝒫 ≤ Λ` and a lifted run that starts at `X₀ = V₀ V₀ᵀ`: if `q ≥ 1`, `d ≥ 1`,
`Λ ≤ (a / 2) q^(2d)` and
`((q - 1) / (q + 1))^(2m) ‖t V₀ V₀ᵀ + t⁻¹ (𝒫 V₀)(𝒫 V₀)ᵀ + Wf Wfᵀ‖ ≤ a θ` for some `t > 0`, then
for every step size, after every step, the computed iterates satisfy
`rank (L_{j+1} R_{j+1}ᵀ) ≤ m d (2 r₀ + r_f)`, where `r₀` and `r_f` are the numbers of columns of
`V₀` and `Wf`. -/
theorem rank_le_mul_of_stacked_sylvester_run {m' n k k₀ f : Type*} [Fintype m']
    [Fintype n] [Fintype k] [Fintype k₀] [Fintype f] [DecidableEq m'] [DecidableEq n]
    [DecidableEq k] {P : Matrix m' m' ℝ} {Q : Matrix n n ℝ} {PQ : Matrix (m' ⊕ n) (m' ⊕ n) ℝ}
    {α β σ Λ q t h θ : ℝ} {m d : ℕ} {V₀ : Matrix (m' ⊕ n) k₀ ℝ} {Wf : Matrix (m' ⊕ n) f ℝ}
    {N : ℕ} {X : ℕ → Matrix (m' ⊕ n) (m' ⊕ n) ℝ} {W Wh : ℕ → Matrix (m' ⊕ n) k ℝ}
    {Z : ℕ → Matrix k k ℝ}
    (hP : (P - α • (1 : Matrix m' m' ℝ)).PosSemidef)
    (hQ : (Q - β • (1 : Matrix n n ℝ)).PosSemidef)
    (ha : 0 < α + β) (hσ : 2 * σ = β - α)
    (hPQ : PQ = fromBlocks (P + σ • (1 : Matrix m' m' ℝ)) 0 0 (Q - σ • (1 : Matrix n n ℝ)))
    (hΛ : (Λ • (1 : Matrix (m' ⊕ n) (m' ⊕ n) ℝ) - PQ).PosSemidef) (hq : 1 ≤ q) (hd : 0 < d)
    (hgrid : Λ ≤ (α + β) / 2 * q ^ (2 * d)) (ht : 0 < t) (hh : 0 ≤ h)
    (hθ : ((q - 1) / (q + 1)) ^ (2 * m)
      * ‖t • (V₀ * V₀ᵀ) + t⁻¹ • (PQ * V₀ * (PQ * V₀)ᵀ) + Wf * Wfᵀ‖ ≤ (α + β) * θ)
    (hXV : X 0 = V₀ * V₀ᵀ)
    (hX : ∀ j < N, X (j + 1) + h • (PQ * X (j + 1) + X (j + 1) * PQ) = X j + h • (Wf * Wfᵀ))
    (hWh : ∀ j < N, Wh (j + 1) * (Wh (j + 1))ᵀ + h • (PQ * (Wh (j + 1) * (Wh (j + 1))ᵀ)
      + Wh (j + 1) * (Wh (j + 1))ᵀ * PQ) = W j * (W j)ᵀ + h • (Wf * Wfᵀ))
    (hX0 : (X 0 - W 0 * (W 0)ᵀ).PosSemidef)
    (hW : ∀ j < N, W (j + 1) = Wh (j + 1) * Z j)
    (hZ : ∀ j < N, (1 - Z j * (Z j)ᵀ).PosSemidef)
    (hZrank : ∀ j < N, (Z j).rank ≤ epsRank θ (Wh (j + 1) * (Wh (j + 1))ᵀ)) :
    ∀ j < N, ((W (j + 1)).toRows₁ * (W (j + 1)).toRows₂ᵀ).rank
      ≤ m * d * (2 * Fintype.card k₀ + Fintype.card f) := by
  have hσ' : σ = (β - α) / 2 := by linarith
  subst hσ'
  have hc : 0 < (α + β) / 2 := by linarith
  have hPc : (P + ((β - α) / 2) • (1 : Matrix m' m' ℝ)
      - ((α + β) / 2) • (1 : Matrix m' m' ℝ)).PosSemidef := by
    convert hP using 1
    module
  have hQc : (Q - ((β - α) / 2) • (1 : Matrix n n ℝ)
      - ((α + β) / 2) • (1 : Matrix n n ℝ)).PosSemidef := by
    convert hQ using 1
    module
  have hP0 : (P + ((β - α) / 2) • (1 : Matrix m' m' ℝ)).PosSemidef := by
    simpa using hPc.add (Matrix.PosSemidef.one.smul hc.le)
  have hQ0 : (Q - ((β - α) / 2) • (1 : Matrix n n ℝ)).PosSemidef := by
    simpa using hQc.add (Matrix.PosSemidef.one.smul hc.le)
  have hPQc : (PQ - ((α + β) / 2) • (1 : Matrix (m' ⊕ n) (m' ⊕ n) ℝ)).PosSemidef := by
    have e : PQ - ((α + β) / 2) • (1 : Matrix (m' ⊕ n) (m' ⊕ n) ℝ)
        = fromBlocks (P + ((β - α) / 2) • (1 : Matrix m' m' ℝ) - ((α + β) / 2) • 1) 0 0
          (Q - ((β - α) / 2) • (1 : Matrix n n ℝ) - ((α + β) / 2) • 1) := by
      rw [hPQ, ← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
      simp [sub_eq_add_neg]
    rw [e]
    exact StackedTruncation.posSemidef_fromBlocks_diag hPc hQc
  obtain ⟨S, hS, hSV, hF₀, hF₀r⟩ :=
    StationaryDomination.exists_lyapunov_posSemidef_sub hPQc hc ht V₀ Wf
  have hρ : 0 ≤ (q - 1) / (q + 1) := div_nonneg (by linarith) (by linarith)
  have hθ0 : 0 ≤ θ := by
    have h1 : 0 ≤ (α + β) * θ := (mul_nonneg (pow_nonneg hρ _) (norm_nonneg _)).trans hθ
    exact nonneg_of_mul_nonneg_right h1 ha
  have hG : (t • (V₀ * V₀ᵀ) + t⁻¹ • (PQ * V₀ * (PQ * V₀)ᵀ) + Wf * Wfᵀ).rank
      ≤ 2 * Fintype.card k₀ + Fintype.card f :=
    (EckartYoung.rank_add_le _ _).trans
      (add_le_add hF₀r ((Matrix.rank_mul_le_left _ _).trans Wf.rank_le_card_width))
  have heps := epsRank_le_of_repeated_geometric_shifts (c := (α + β) / 2) (m := m) (θ := θ) hPQc
    hΛ hc hq hd hgrid hS (hθ.trans_eq (by ring))
  subst hPQ
  have hrun := StationaryDomination.rank_le_epsRank_of_stacked_sylvester_run_of_stationary hP0
    hQ0 hh hθ0 hX hWh hX0 hW hZ hZrank hF₀ hS (by rw [hXV]; exact hSV)
  intro j hj
  exact ((hrun j hj).2.2.trans heps).trans (Nat.mul_le_mul_left _ hG)

end Runs

end LeanDLRA.ADIShiftRank

/-! ### Non-vacuity -/

namespace LeanDLRA.ADIShiftRankExample

open LeanDLRA.StationaryDominationExample LeanDLRA.ExponentialSumRankExample

noncomputable section

/-- `ADIShiftRank.abs_sub_div_add_le` at `x = 1`, `p = 2`, `q = 2`, with equality. -/
example : |((1 : ℝ) - 2) / (1 + 2)| ≤ (2 - 1) / (2 + 1) :=
  ADIShiftRank.abs_sub_div_add_le two_pos one_le_two (by norm_num) (by norm_num)

/-- `ADIShiftRank.abs_sub_div_add_le_one` at `x = 5`, `p = 0`, with equality. -/
example : |((5 : ℝ) - 0) / (5 + 0)| ≤ 1 :=
  ADIShiftRank.abs_sub_div_add_le_one (by norm_num) le_rfl

/-- `ADIShiftRank.exists_lt_mul_pow_le_and_le_mul_pow` for `x = 5 ∈ [1, 16]`, `q = 2`, `d = 2`
(the interval is `[4, 16]`, `i = 1`). -/
example : ∃ i < 2, (1 : ℝ) * 2 ^ (2 * i) ≤ 5 ∧ (5 : ℝ) ≤ 1 * 2 ^ (2 * i + 2) :=
  ADIShiftRank.exists_lt_mul_pow_le_and_le_mul_pow two_pos (by norm_num) (by norm_num)

/-- `ADIShiftRank.abs_prod_geometric_shifts_le` at `x = 5` with the two shifts `2`, `8` for
`[1, 16]`: the product is `(3/7)(-3/13)`, of modulus at most `1/3`. -/
example : |∏ i ∈ Finset.range 2, ((5 : ℝ) - 1 * 2 ^ (2 * i + 1)) / (5 + 1 * 2 ^ (2 * i + 1))|
    ≤ (2 - 1) / (2 + 1) :=
  ADIShiftRank.abs_prod_geometric_shifts_le one_pos one_le_two two_pos (by norm_num)
    (by norm_num)

/-- `ADIShiftRank.prod_range_mul_mod` for `g(i) = i + 1`, `m = 2`, `d = 3`: both sides are
`36`. -/
example : ∏ j ∈ Finset.range (2 * 3), (((j % 3 : ℕ) : ℝ) + 1)
    = (∏ i ∈ Finset.range 3, ((i : ℝ) + 1)) ^ 2 :=
  ADIShiftRank.prod_range_mul_mod (fun i => (i : ℝ) + 1) 2 3

/-- `ADIShiftRank.abs_prod_repeated_geometric_shifts_le` at `x = 5` with the shifts `2`, `8`
for `[1, 16]`, each taken three times: the modulus is at most `1/27`. -/
example : |∏ j ∈ Finset.range (3 * 2),
    ((5 : ℝ) - 1 * 2 ^ (2 * (j % 2) + 1)) / (5 + 1 * 2 ^ (2 * (j % 2) + 1))|
    ≤ ((2 - 1) / (2 + 1)) ^ 3 :=
  ADIShiftRank.abs_prod_repeated_geometric_shifts_le one_pos one_le_two two_pos (by norm_num)
    (by norm_num) 3

/-- `ADIShiftRank.norm_le_of_lyapunov` on the instance `P = diag(1, 2)` (`c = 1`), `G` the
all-ones matrix with `‖G‖ = 2`: the Cauchy matrix `Z` has `‖Z‖ ≤ 1` (its norm is
`√77 / 12`). -/
example : ‖lyapZ‖ ≤ 1 :=
  (ADIShiftRank.norm_le_of_lyapunov posSemidef_exP₂_sub_one one_pos exP₂_mul_lyapZ).trans
    (by rw [norm_lyapG]; norm_num)

/-- `ADIShiftRank.exists_rank_le_norm_sub_le_of_repeated_geometric_shifts` and
`ADIShiftRank.epsRank_le_of_repeated_geometric_shifts` on the instance `P = diag(1, 2)`
(`c = 1`, `Λ = 2`), `G` of rank one, `q = 2`, `d = 1`, `m = 1` (the single shift `p = 2`, which
covers `[1, 4]` with factor `1/3`): the Cauchy matrix `Z` of rank two is within `‖Z‖ / 9` of a
matrix of rank one, and `rank_{1/9}(Z) ≤ 1`. The tolerance `1/9` is below `‖Z‖`, so the zero
matrix is not such an approximation. -/
example : (∃ Zk : Matrix (Fin 2) (Fin 2) ℝ, Zk.rank ≤ 1 ∧ ‖lyapZ - Zk‖ ≤ 1 / 9 * ‖lyapZ‖) ∧
    epsRank (1 / 9) lyapZ ≤ 1 ∧ 1 / 9 < ‖lyapZ‖ := by
  have hgrid : (2 : ℝ) ≤ 1 * 2 ^ (2 * 1) := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Zk, hr, hn⟩ :=
      ADIShiftRank.exists_rank_le_norm_sub_le_of_repeated_geometric_shifts
        posSemidef_exP₂_sub_one posSemidef_two_sub_exP₂ one_pos one_le_two one_pos hgrid
        exP₂_mul_lyapZ 1
    refine ⟨Zk, hr.trans (by simpa using rank_lyapG_le), hn.trans (le_of_eq ?_)⟩
    norm_num
  · refine (ADIShiftRank.epsRank_le_of_repeated_geometric_shifts (m := 1)
      posSemidef_exP₂_sub_one posSemidef_two_sub_exP₂ one_pos one_le_two one_pos hgrid
      exP₂_mul_lyapZ (by rw [norm_lyapG]; norm_num)).trans (by simpa using rank_lyapG_le)
  · have h := Frobenius.abs_apply_le_norm lyapZ 0 0
    have h3 : lyapZ 0 0 = 1 / 2 := by simp [lyapZ]
    rw [h3, abs_of_pos (by norm_num)] at h
    linarith

/-- `ADIShiftRank.rank_le_mul_of_truncated_lyapunov_run_of_majorant` on the instance
`P = diag(1, 2)` (`c = 1`, `Λ = 2`), start `0`, majorant `F₀ = 0`, forcing the all-ones matrix,
step size `1`, `q = 2`, `d = 1`, `m = 1`, `θ = 1/4`: the truncated iterate has rank at most
one. -/
example : (lyapY 1).rank ≤ 1 := by
  have h := ADIShiftRank.rank_le_mul_of_truncated_lyapunov_run_of_majorant
    (F := lyapW * lyapWᵀ) (F₀ := 0) (h := 1) (θ := 1 / 4) (q := 2) (m := 1) (d := 1)
    (X := lyapX) (Y := lyapY) (Yh := lyapX) (N := 1)
    posSemidef_exP₂_sub_one posSemidef_two_sub_exP₂ one_pos one_le_two one_pos (by norm_num)
    zero_le_one
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose lyapW)
    Matrix.PosSemidef.zero
    (by rw [zero_add, lyapW_mul_transpose, norm_lyapG]; norm_num) lyapX_step
    (by simpa [lyapX, lyapY] using lyapX_step) (by simp [lyapY, Matrix.PosSemidef.zero])
    (by simp [lyapX, lyapY, Matrix.PosSemidef.zero])
    (by simp [lyapX, Matrix.PosSemidef.zero])
    (fun j _ => by
      simp only [lyapY, Nat.succ_ne_zero, ite_false]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_self_mul_conjTranspose lyapV).smul (by norm_num : (0 : ℝ) ≤ 1 / 5))
    (fun j _ => by
      simp only [lyapX, lyapY, Nat.succ_ne_zero, ite_false]
      exact posSemidef_lyapX₁_sub)
    (fun j _ => by
      simp only [lyapX, lyapY, Nat.succ_ne_zero, ite_false]
      exact rank_lyapV_le) 0 one_pos
  rw [zero_add, lyapW_mul_transpose] at h
  exact h.trans (by simpa using rank_lyapG_le)

/-- The hypotheses of the run statements on the instance `P = diag(1, 2)` (`c = 1`, `Λ = 2`),
start `0` (a factor without columns), forcing factor `[1; 1]`, step size `1`, `θ = 1/4`. -/
theorem norm_start_add_forcing :
    ‖(1 : ℝ) • ((0 : Matrix (Fin 2) (Fin 0) ℝ) * (0 : Matrix (Fin 2) (Fin 0) ℝ)ᵀ)
      + (1 : ℝ)⁻¹ • (exP₂ * (0 : Matrix (Fin 2) (Fin 0) ℝ)
        * (exP₂ * (0 : Matrix (Fin 2) (Fin 0) ℝ))ᵀ) + lyapW * lyapWᵀ‖ = 2 := by
  simp [lyapW_mul_transpose, norm_lyapG]

/-- `ADIShiftRank.rank_le_mul_of_truncated_lyapunov_run` on the instance `P = diag(1, 2)`
(`c = 1`, `Λ = 2`), start `0` (`r₀ = 0`), forcing factor `[1; 1]` (`r_f = 1`), step size `1`,
`θ = 1/4`, and the single shift `p = 2` (`q = 2`, `d = 1`, `m = 1`; the condition reads
`2/9 ≤ 1/2`): the bound `1 · 1 · (2 · 0 + 1) = 1` on the rank of the truncated iterate is below
the dimension two. -/
example : (lyapY 1).rank ≤ 1 := by
  have h := ADIShiftRank.rank_le_mul_of_truncated_lyapunov_run
    (W₀ := (0 : Matrix (Fin 2) (Fin 0) ℝ)) (Wf := lyapW) (t := 1) (h := 1) (θ := 1 / 4)
    (q := 2) (m := 1) (d := 1) (X := lyapX) (Y := lyapY) (Yh := lyapX) (N := 1)
    posSemidef_exP₂_sub_one posSemidef_two_sub_exP₂ one_pos one_le_two one_pos (by norm_num)
    one_pos zero_le_one (by rw [norm_start_add_forcing]; norm_num) (by simp [lyapX]) lyapX_step
    (by simpa [lyapX, lyapY] using lyapX_step) (by simp [lyapY, Matrix.PosSemidef.zero])
    (by simp [lyapX, lyapY, Matrix.PosSemidef.zero])
    (fun j _ => by
      simp only [lyapY, Nat.succ_ne_zero, ite_false]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_self_mul_conjTranspose lyapV).smul (by norm_num : (0 : ℝ) ≤ 1 / 5))
    (fun j _ => by
      simp only [lyapX, lyapY, Nat.succ_ne_zero, ite_false]
      exact posSemidef_lyapX₁_sub)
    (fun j _ => by
      simp only [lyapX, lyapY, Nat.succ_ne_zero, ite_false]
      exact rank_lyapV_le) 0 one_pos
  simpa using h

/-- `ADIShiftRank.rank_le_ceil_logb_mul_of_truncated_lyapunov_run` on the same instance: here
`‖G_t‖ / (2cθ) = 4` and `Λ / c = 2`, so the bound is `⌈log₉ 4⌉₊ ⌈log₄ 2⌉₊ · 1`. -/
example : (lyapY 1).rank ≤ ⌈Real.logb 9 4⌉₊ * ⌈Real.logb 4 2⌉₊ := by
  have h := ADIShiftRank.rank_le_ceil_logb_mul_of_truncated_lyapunov_run
    (W₀ := (0 : Matrix (Fin 2) (Fin 0) ℝ)) (Wf := lyapW) (t := 1) (h := 1) (θ := 1 / 4)
    (X := lyapX) (Y := lyapY) (Yh := lyapX) (N := 1)
    posSemidef_exP₂_sub_one posSemidef_two_sub_exP₂ one_pos one_lt_two
    one_pos zero_le_one (by norm_num) (by simp [lyapX]) lyapX_step
    (by simpa [lyapX, lyapY] using lyapX_step) (by simp [lyapY, Matrix.PosSemidef.zero])
    (by simp [lyapX, lyapY, Matrix.PosSemidef.zero])
    (fun j _ => by
      simp only [lyapY, Nat.succ_ne_zero, ite_false]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_self_mul_conjTranspose lyapV).smul (by norm_num : (0 : ℝ) ≤ 1 / 5))
    (fun j _ => by
      simp only [lyapX, lyapY, Nat.succ_ne_zero, ite_false]
      exact posSemidef_lyapX₁_sub)
    (fun j _ => by
      simp only [lyapX, lyapY, Nat.succ_ne_zero, ite_false]
      exact rank_lyapV_le) 0 one_pos
  rw [norm_start_add_forcing, show (2 : ℝ) / (2 * 1 * (1 / 4)) = 4 by norm_num,
    show (2 : ℝ) / 1 = 2 by norm_num] at h
  simpa using h

/-- The weights `t = (1, 2)`, one per column of the start factor. -/
def colT : Fin 2 → ℝ := ![1, 2]

/-- The first backward Euler iterate from the identity with step size `1`. -/
def colX₁ : Matrix (Fin 2) (Fin 2) ℝ := !![2 / 3, 1 / 4; 1 / 4, 2 / 5]

/-- The untruncated run `1`, `colX₁`. -/
def colX (j : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := if j = 0 then 1 else colX₁

/-- The truncated run `1`, `(1/4) 𝟙𝟙ᵀ`. -/
def colY (j : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if j = 0 then 1 else (1 / 4 : ℝ) • (lyapW * lyapWᵀ)

theorem colT_pos : ∀ i, 0 < colT i := by
  intro i
  fin_cases i <;> simp [colT]

theorem exP₂_transpose : exP₂ᵀ = exP₂ := by rw [exP₂, diagonal_transpose]

/-- For the start factor `W₀ = 1`, `P = diag(1, 2)` and `t = (1, 2)` the majorant
`W₀ D W₀ᵀ + (P W₀) D⁻¹ (P W₀)ᵀ` is `diag(2, 4)`; with the all-ones forcing the right-hand side
of the stationary equation is `[[3, 1], [1, 5]]`. -/
theorem colMajorant_add_forcing : (1 : Matrix (Fin 2) (Fin 2) ℝ) * diagonal colT * 1ᵀ
    + exP₂ * 1 * diagonal (fun i => (colT i)⁻¹) * (exP₂ * 1)ᵀ + lyapW * lyapWᵀ
      = !![3, 1; 1, 5] := by
  rw [lyapW_mul_transpose, transpose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
    exP₂_transpose, exP₂, diagonal_mul_diagonal, diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [colT, lyapG, Matrix.diagonal_apply, Matrix.add_apply]

theorem norm_colMajorant_add_forcing : ‖(!![3, 1; 1, 5] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 6 := by
  have h : ‖(!![3, 1; 1, 5] : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 36 := by
    rw [Frobenius.norm_sq_eq_sum]
    norm_num [Fin.sum_univ_succ]
  nlinarith [norm_nonneg (!![3, 1; 1, 5] : Matrix (Fin 2) (Fin 2) ℝ)]

theorem colX_step : ∀ j < 1, colX (j + 1)
    + (1 : ℝ) • (exP₂ * colX (j + 1) + colX (j + 1) * exP₂)
      = colX j + (1 : ℝ) • (lyapW * lyapWᵀ) := by
  intro j hj
  obtain rfl : j = 0 := by omega
  rw [lyapW_mul_transpose]
  ext i k
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_succ,
    Fin.sum_univ_zero, smul_eq_mul]
  fin_cases i <;> fin_cases k <;>
    norm_num [colX, colX₁, exP₂, lyapG, Matrix.diagonal_apply, Matrix.one_apply]

theorem posSemidef_colX₁_sub : (colX₁ - (1 / 4 : ℝ) • (lyapW * lyapWᵀ)).PosSemidef := by
  have e : colX₁ - (1 / 4 : ℝ) • (lyapW * lyapWᵀ) = diagonal ![5 / 12, 3 / 20] := by
    rw [lyapW_mul_transpose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [colX₁, lyapG, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.smul_apply]
  rw [e, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

theorem rank_colY_le : ((1 / 4 : ℝ) • (lyapW * lyapWᵀ)).rank ≤ epsRank (1 / 4) colX₁ := by
  have h1 : ((1 / 4 : ℝ) • (lyapW * lyapWᵀ)).rank ≤ 1 := by
    rw [← Matrix.smul_mul]
    exact (Matrix.rank_mul_le_right _ _).trans (lyapWᵀ.rank_le_card_height.trans (by simp))
  refine h1.trans ?_
  by_contra hc
  have h0 : epsRank (1 / 4) colX₁ = 0 := by omega
  rw [epsRank_eq_zero_iff (by norm_num)] at h0
  have h2 := Frobenius.abs_apply_le_norm colX₁ 0 0
  have h3 : colX₁ 0 0 = 2 / 3 := by simp [colX₁]
  rw [h3, abs_of_pos (by norm_num)] at h2
  linarith

/-- `ADIShiftRank.posSemidef_sub_lyapunov_of_diagonal` for `P = diag(1, 2)`, `W = 1` and the
weights `t = (1, 2)`: the majorant `diag(2, 4)` dominates `P + P = diag(2, 4)`, is positive
semidefinite and has rank at most `2 · 2`. -/
example : ((1 : Matrix (Fin 2) (Fin 2) ℝ) * diagonal colT * 1ᵀ
      + exP₂ * 1 * diagonal (fun i => (colT i)⁻¹) * (exP₂ * 1)ᵀ
      - (exP₂ * (1 * 1ᵀ) + 1 * 1ᵀ * exP₂)).PosSemidef ∧
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) * diagonal colT * 1ᵀ
      + exP₂ * 1 * diagonal (fun i => (colT i)⁻¹) * (exP₂ * 1)ᵀ).PosSemidef ∧
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) * diagonal colT * 1ᵀ
      + exP₂ * 1 * diagonal (fun i => (colT i)⁻¹) * (exP₂ * 1)ᵀ).rank
        ≤ 2 * Fintype.card (Fin 2) :=
  ADIShiftRank.posSemidef_sub_lyapunov_of_diagonal exP₂_transpose 1 colT_pos

/-- `ADIShiftRank.rank_le_mul_of_truncated_lyapunov_run_of_diagonal` on the instance
`P = diag(1, 2)` (`c = 1`, `Λ = 2`), start `X₀ = 1` with the factor `W₀ = 1` (`r₀ = 2`) and the
two different weights `t = (1, 2)`, forcing factor `[1; 1]` (`r_f = 1`), step size `1`,
`θ = 1/4`, `q = 2`, `d = 1`, `m = 2` (the condition reads `6/81 ≤ 1/2`), and a truncated iterate
of rank one. All hypotheses hold together; the bound `2 · 1 · (2 · 2 + 1)` exceeds the
dimension two. -/
example : (colY 1).rank ≤ 2 * 1 * (2 * 2 + 1) := by
  have h := ADIShiftRank.rank_le_mul_of_truncated_lyapunov_run_of_diagonal
    (W₀ := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (Wf := lyapW) (t := colT) (h := 1) (θ := 1 / 4)
    (q := 2) (m := 2) (d := 1) (X := colX) (Y := colY) (Yh := colX) (N := 1)
    posSemidef_exP₂_sub_one posSemidef_two_sub_exP₂ one_pos one_le_two one_pos (by norm_num)
    colT_pos zero_le_one
    (by rw [colMajorant_add_forcing, norm_colMajorant_add_forcing]; norm_num)
    (by simp [colX]) colX_step
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [show colY 0 = colX 0 by simp [colX, colY]]
      exact colX_step 0 one_pos)
    (by rw [show colY 0 = 1 by simp [colY]]; exact Matrix.PosSemidef.one)
    (by rw [show colX 0 - colY 0 = 0 by simp [colX, colY]]; exact Matrix.PosSemidef.zero)
    (fun j _ => by
      simp only [colY, Nat.succ_ne_zero, ite_false]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_self_mul_conjTranspose lyapW).smul (by norm_num : (0 : ℝ) ≤ 1 / 4))
    (fun j _ => by
      simp only [colX, colY, Nat.succ_ne_zero, ite_false]
      exact posSemidef_colX₁_sub)
    (fun j _ => by
      simp only [colX, colY, Nat.succ_ne_zero, ite_false]
      exact rank_colY_le) 0 one_pos
  simpa using h

/-- `diag(1, 2, 2, 2)`, with `1 ≤ P ≤ 2` in dimension four. -/
def tallP : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, 2, 2, 2]

/-- The first unit vector of `ℝ⁴` as a factor with one column. -/
def tallW : Matrix (Fin 4) (Fin 1) ℝ := !![1; 0; 0; 0]

/-- The backward Euler run `w wᵀ`, `(2/3) w wᵀ` for `P = diag(1, 2, 2, 2)`, forcing `w wᵀ` and
step size `1`. -/
def tallX (j : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  if j = 0 then tallW * tallWᵀ else (2 / 3 : ℝ) • (tallW * tallWᵀ)

theorem posSemidef_tallP_sub_one :
    (tallP - (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).PosSemidef := by
  have e : tallP - (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) = diagonal ![0, 1, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [tallP, Matrix.diagonal_apply, Matrix.one_apply]
  rw [e, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

theorem posSemidef_two_sub_tallP :
    ((2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - tallP).PosSemidef := by
  have e : (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - tallP = diagonal ![1, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [tallP, Matrix.diagonal_apply, Matrix.one_apply]
  rw [e, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

theorem tallP_mul_tallW : tallP * tallW = tallW := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tallP, tallW]

theorem tallW_transpose_mul_tallP : tallWᵀ * tallP = tallWᵀ := by
  have h := congrArg Matrix.transpose tallP_mul_tallW
  rwa [Matrix.transpose_mul, tallP, diagonal_transpose] at h

theorem tallW_mul_transpose : tallW * tallWᵀ = diagonal ![1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tallW, Matrix.mul_apply]

theorem norm_tallW_mul_transpose : ‖tallW * tallWᵀ‖ = 1 := by
  have h : ‖tallW * tallWᵀ‖ ^ 2 = 1 := by
    rw [Frobenius.norm_sq_eq_sum, tallW_mul_transpose]
    simp [Fin.sum_univ_succ, Matrix.diagonal_apply]
  nlinarith [norm_nonneg (tallW * tallWᵀ)]

/-- The tolerance condition of the instance: the weighted majorant plus the forcing is
`3 w wᵀ` of norm `3`, and `(1/3)² · 3 ≤ 2 · 1 · (1/4)`. -/
theorem tall_tolerance : ((2 - 1) / (2 + 1) : ℝ) ^ (2 * 1)
    * ‖tallW * diagonal (fun _ : Fin 1 => (1 : ℝ)) * tallWᵀ
      + tallP * tallW * diagonal (fun _ : Fin 1 => (1 : ℝ)⁻¹) * (tallP * tallW)ᵀ
      + tallW * tallWᵀ‖ ≤ 2 * 1 * (1 / 4) := by
  have h : ‖tallW * diagonal (fun _ : Fin 1 => (1 : ℝ)) * tallWᵀ
      + tallP * tallW * diagonal (fun _ : Fin 1 => (1 : ℝ)⁻¹) * (tallP * tallW)ᵀ
      + tallW * tallWᵀ‖ ≤ 3 := by
    simp only [tallP_mul_tallW, inv_one, Matrix.diagonal_one, Matrix.mul_one]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_tallW_mul_transpose]
    norm_num
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num)

theorem tallX_step : ∀ j < 1, tallX (j + 1)
    + (1 : ℝ) • (tallP * tallX (j + 1) + tallX (j + 1) * tallP)
      = tallX j + (1 : ℝ) • (tallW * tallWᵀ) := by
  intro j hj
  obtain rfl : j = 0 := by omega
  have hPE : tallP * (tallW * tallWᵀ) = tallW * tallWᵀ := by
    rw [← Matrix.mul_assoc, tallP_mul_tallW]
  have hEP : tallW * tallWᵀ * tallP = tallW * tallWᵀ := by
    rw [Matrix.mul_assoc, tallW_transpose_mul_tallP]
  simp only [tallX, zero_add, one_ne_zero, ite_false, ite_true, Matrix.mul_smul,
    Matrix.smul_mul, hPE, hEP]
  ext i k
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem rank_tallX_le : ((2 / 3 : ℝ) • (tallW * tallWᵀ)).rank
    ≤ epsRank (1 / 4) ((2 / 3 : ℝ) • (tallW * tallWᵀ)) := by
  have h1 : ((2 / 3 : ℝ) • (tallW * tallWᵀ)).rank ≤ 1 := by
    rw [← Matrix.smul_mul]
    exact (Matrix.rank_mul_le_right _ _).trans (tallWᵀ.rank_le_card_height.trans (by simp))
  refine h1.trans ?_
  by_contra hc
  have h0 : epsRank (1 / 4) ((2 / 3 : ℝ) • (tallW * tallWᵀ)) = 0 := by omega
  rw [epsRank_eq_zero_iff (by norm_num)] at h0
  have h2 := Frobenius.abs_apply_le_norm ((2 / 3 : ℝ) • (tallW * tallWᵀ)) 0 0
  have h3 : ((2 / 3 : ℝ) • (tallW * tallWᵀ)) 0 0 = 2 / 3 := by
    rw [Matrix.smul_apply, tallW_mul_transpose]
    simp
  rw [h3, abs_of_pos (by norm_num)] at h2
  linarith

/-- `ADIShiftRank.rank_le_mul_of_truncated_lyapunov_run_of_diagonal` on an instance where the
bound is below the dimension: `P = diag(1, 2, 2, 2)` (`c = 1`, `Λ = 2`) in dimension four, start
and forcing factor the first unit vector (`r₀ = r_f = 1`), weight `t = 1`, step size `1`,
`θ = 1/4`, `q = 2`, `d = 1`, `m = 1`, no truncation (the tolerance `1/4` is below the norm `2/3`
of the iterate). The bound is `1 · 1 · (2 · 1 + 1) = 3 < 4`; the iterate itself has rank one, so
the instance shows a bound below the dimension, not a sharp one. -/
example : (tallX 1).rank ≤ 1 * 1 * (2 * 1 + 1) := by
  have h := ADIShiftRank.rank_le_mul_of_truncated_lyapunov_run_of_diagonal
    (W₀ := tallW) (Wf := tallW) (t := fun _ => 1) (h := 1) (θ := 1 / 4)
    (q := 2) (m := 1) (d := 1) (X := tallX) (Y := tallX) (Yh := tallX) (N := 1)
    posSemidef_tallP_sub_one posSemidef_two_sub_tallP one_pos one_le_two one_pos (by norm_num)
    (fun _ => one_pos) zero_le_one tall_tolerance (by simp [tallX]) tallX_step tallX_step
    (by simpa [tallX, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose tallW)
    (by rw [sub_self]; exact Matrix.PosSemidef.zero)
    (fun j _ => by
      simp only [tallX, Nat.succ_ne_zero, ite_false]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_self_mul_conjTranspose tallW).smul (by norm_num : (0 : ℝ) ≤ 2 / 3))
    (fun j _ => by rw [sub_self]; exact Matrix.PosSemidef.zero)
    (fun j _ => by
      simp only [tallX, Nat.succ_ne_zero, ite_false]
      exact rank_tallX_le) 0 one_pos
  simpa using h

theorem norm_exA_mul_transpose : ‖exA * exAᵀ‖ = 2 := by
  have h : ‖exA * exAᵀ‖ ^ 2 = 4 := by
    rw [Frobenius.norm_sq_eq_sum, exA_mul_transpose]
    simp [Fintype.sum_sum_type]
    norm_num
  nlinarith [norm_nonneg (exA * exAᵀ)]

/-- The right-hand side of the stationary equation of the stacked instance has norm at most
`81`. -/
theorem norm_stacked_start_add_forcing_le :
    ‖(1 : ℝ) • (exW₀ * exW₀ᵀ) + (1 : ℝ)⁻¹ • ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      * exW₀ * (1 * exW₀)ᵀ) + exWf * exWfᵀ‖ ≤ 81 := by
  have h9 : ‖(9 : ℝ) • (exA * exAᵀ)‖ = 18 := by
    rw [norm_smul, norm_exA_mul_transpose, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hb : ‖(9 / 16 : ℝ) • (exB * exBᵀ)‖ = 9 / 8 := by
    rw [norm_smul, norm_exB_mul_transpose, Real.norm_of_nonneg (by norm_num)]
    norm_num
  rw [inv_one, one_smul, one_smul, Matrix.one_mul, exW₀_mul_transpose, exWf_mul_transpose]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [h9, hb]
  norm_num

/-- `ADIShiftRank.rank_le_mul_of_stacked_sylvester_run` on the instance of
`StationaryDominationExample`: `P = -1`, `Q = 3` on `1 × 1` matrices, `α = -1`, `β = 3`, `σ = 2`
(the lifted operator is the identity, `Λ = 1`), start factor `exW₀`, forcing factor `exWf`,
`h = 4`, `θ = 1/2`, and the shift `p = 2` taken twice (`q = 2`, `d = 1`, `m = 2`; the condition
holds since the norm is at most `81`). All hypotheses hold together; the bound
`2 · 1 · (2 · 2 + 1)` exceeds the size of the block. -/
example : ((exW 1).toRows₁ * (exW 1).toRows₂ᵀ).rank ≤ 2 * 1 * (2 * 2 + 1) := by
  have h := ADIShiftRank.rank_le_mul_of_stacked_sylvester_run
    (P := (-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Q := (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (α := -1) (β := 3) (σ := 2) (PQ := 1) (Λ := 1) (t := 1) (h := 4) (θ := 1 / 2) (q := 2)
    (m := 2) (d := 1) (V₀ := exW₀) (Wf := exWf) (X := exX)
    (W := exW) (Wh := fun _ => exWh) (Z := fun _ => exZ) (N := 1)
    (by rw [sub_self]; exact Matrix.PosSemidef.zero)
    (by rw [sub_self]; exact Matrix.PosSemidef.zero)
    (by norm_num) (by norm_num) shifted_lift_eq_one
    (by simpa using Matrix.PosSemidef.zero) one_le_two one_pos (by norm_num) one_pos
    (by norm_num)
    ((mul_le_mul_of_nonneg_left norm_stacked_start_add_forcing_le (by norm_num)).trans
      (by norm_num))
    exX_zero exX_step exWh_step_of_lt posSemidef_exX_sub_exW_zero
    exW_succ (fun _ _ => posSemidef_one_sub_exZ_mul_transpose) exZ_rank_le 0 one_pos
  simpa using h

end

end LeanDLRA.ADIShiftRankExample
