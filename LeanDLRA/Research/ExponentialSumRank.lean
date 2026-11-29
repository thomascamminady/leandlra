import LeanDLRA.Research.StationaryDomination

/-!
# Ranks of Lyapunov solutions from one scalar approximation of `1 / x`

Let `P` be symmetric with `c ≤ P ≤ Λ`, `c > 0`, and `P Z + Z P = G`. In an orthonormal eigenbasis
of `P` with eigenvalues `λ_i` the equation reads `(λ_i + λ_j) Z_ij = G_ij`, so the solution
operator is the entrywise multiplication with `1 / (λ_i + λ_j)`. If a separable kernel
`K(x, y) = ∑_{l < k} a_l(x) b_l(y)` approximates `1 / (x + y)` on `[c, Λ]²`, then
`Z_k = ∑_l a_l(P) G b_l(P)` has rank at most `k rank G` and

* `‖Z - Z_k‖ ≤ δ ‖G‖` if `|1 / (x + y) - K(x, y)| ≤ δ`
  (`exists_rank_le_norm_sub_le_of_kernel`),
* `‖Z - Z_k‖ ≤ η ‖Z‖` if `|1 - (x + y) K(x, y)| ≤ η`
  (`exists_rank_le_norm_sub_le_mul_norm_of_kernel`),

in the Frobenius norm. Two kernels are treated.

* **Exponential sums.** `s(x) = ∑_l ω_l e^{-γ_l x}` gives the separable kernel `s(x + y)`; the
  only hypothesis is the scalar bound `|1 / x - s(x)| ≤ δ` on `[2c, 2Λ]`
  (`exists_rank_le_norm_sub_le_of_expSum`), or on `[2c, ∞)`
  (`exists_rank_le_norm_sub_le_of_expSum_of_le`). Hence `rank_θ(Z) ≤ k rank G` as soon as
  `δ ‖G‖ ≤ θ` (`epsRank_le_of_expSum`). Sums with `δ = C e^{-π √k}` on `[1, ∞)` exist
  ([DahmenDeVoreGrasedyckSuli2014], Lemma 5, which attributes the bound to Braess and
  Hackbusch); that scalar statement is not proved here.
* **Rational functions (ADI).** A rational function of `x + y` is not separable: for `s(x) = 1/x`
  the error vanishes and `rank Z ≤ rank G` fails
  (`ExponentialSumRankExample.not_exists_rank_le_of_rational`). The
  kernel of the alternating direction implicit iteration with shifts `p_0, …, p_{k-1} ≥ 0` is
  `(1 - r(x) r(y)) / (x + y)` with `r(x) = ∏_j (x - p_j) / (x + p_j)`, and it is separable with
  `k` terms (`mul_sum_adi_kernel`). So the scalar bound `|r(x)| ≤ η` on `[c, Λ]` gives
  `‖Z - Z_k‖ ≤ η² ‖Z‖` with `rank Z_k ≤ k rank G` (`exists_rank_le_norm_sub_le_of_adi`).

With the stationary majorant of `LeanDLRA.StationaryDomination` this bounds the ranks of
truncated backward Euler runs by a number that depends on the scalar approximation only:
`rank Y_{j+1} ≤ k (2 r₀ + r_f)` for the Lyapunov equation
(`rank_le_mul_of_truncated_lyapunov_run_of_expSum`) and for the stacked-factor scheme of a
Sylvester equation through the shifted lift
(`rank_le_mul_of_stacked_sylvester_run_of_expSum`), where `r₀` and `r_f` are the numbers of
columns of the factors of the start and of the forcing.
-/

open scoped Matrix LeanDLRA.Frobenius
open Matrix

namespace LeanDLRA.ExponentialSumRank

/-! ### Entrywise multipliers in an eigenbasis -/

section Kernel

variable {n : Type*} [Fintype n]

/-- `P` is symmetric if `P - c` is positive semidefinite. -/
private theorem transpose_eq_of_posSemidef_sub {p : Type*} [DecidableEq p] {P : Matrix p p ℝ}
    {c : ℝ} (hP : (P - c • (1 : Matrix p p ℝ)).PosSemidef) : Pᵀ = P := by
  have h := hP.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, transpose_one] at h
  exact sub_left_injective h

/-- A symmetric real matrix is `U diag(d) Uᵀ` with an orthogonal `U`. -/
private theorem exists_orthogonal_diagonal [DecidableEq n] {P : Matrix n n ℝ} (hP : Pᵀ = P) :
    ∃ (U : Matrix n n ℝ) (d : n → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ P = U * diagonal d * Uᵀ := by
  have hH : P.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hP
  have hUm := hH.eigenvectorUnitary.2
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_, ?_⟩
  · have h1 := Matrix.mem_unitaryGroup_iff'.1 hUm
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1
  · have h1 := Matrix.mem_unitaryGroup_iff.1 hUm
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1
  · have h2 : P = (hH.eigenvectorUnitary : Matrix n n ℝ) * diagonal hH.eigenvalues *
        star (hH.eigenvectorUnitary : Matrix n n ℝ) := by
      simpa [Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h2

/-- Conjugation with an orthogonal matrix preserves the Frobenius norm. -/
private theorem norm_mul_mul_transpose [DecidableEq n] {U : Matrix n n ℝ} (hU : Uᵀ * U = 1)
    (M : Matrix n n ℝ) : ‖U * M * Uᵀ‖ = ‖M‖ := by
  rw [Frobenius.norm_mul_transpose_of_orthonormal hU, Frobenius.norm_mul_of_orthonormal hU]

/-- `U (Uᵀ M U) Uᵀ = M` for an orthogonal `U`. -/
private theorem mul_transpose_mul_mul_mul_transpose [DecidableEq n] {U : Matrix n n ℝ}
    (hU' : U * Uᵀ = 1) (M : Matrix n n ℝ) : U * (Uᵀ * M * U) * Uᵀ = M := by
  calc U * (Uᵀ * M * U) * Uᵀ = (U * Uᵀ) * M * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hU', Matrix.one_mul, Matrix.mul_one]

/-- `Uᵀ (U D Uᵀ) = D Uᵀ` and `(U D Uᵀ) U = U D` for `Uᵀ U = 1`. -/
private theorem transpose_mul_conj [DecidableEq n] {U : Matrix n n ℝ} (hU : Uᵀ * U = 1)
    (D : Matrix n n ℝ) : Uᵀ * (U * D * Uᵀ) = D * Uᵀ ∧ U * D * Uᵀ * U = U * D := by
  constructor
  · rw [Matrix.mul_assoc U, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  · rw [Matrix.mul_assoc (U * D), hU, Matrix.mul_one]

/-- The eigenvalues of `P = U diag(d) Uᵀ` satisfy `s d_i + t ≥ 0` if `s P + t ⪰ 0`. -/
private theorem nonneg_of_posSemidef_smul_add [DecidableEq n] {P U : Matrix n n ℝ} {d : n → ℝ}
    (hU : Uᵀ * U = 1) (hPd : P = U * diagonal d * Uᵀ) {s t : ℝ}
    (h : (s • P + t • (1 : Matrix n n ℝ)).PosSemidef) (i : n) : 0 ≤ s * d i + t := by
  have h1 := h.conjTranspose_mul_mul_same U
  rw [conjTranspose_eq_transpose_of_trivial] at h1
  have e : Uᵀ * (s • P + t • (1 : Matrix n n ℝ)) * U = diagonal fun i => s * d i + t := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hU, hPd, (transpose_mul_conj hU _).1, Matrix.mul_assoc,
      hU, Matrix.mul_one]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab]
  rw [e, posSemidef_diagonal_iff] at h1
  exact h1 i

/-- The transformed equation and the transformed approximant. For `P = U diag(d) Uᵀ` with an
orthogonal `U`, `P Z + Z P = G`, and coefficients `a_l(i)`, `b_l(j)`, there are `Z_k` of rank at
most `k rank G` and matrices `Zt = Uᵀ Z U`, `Gt = Uᵀ G U`, `E = Uᵀ (Z - Z_k) U` with the same
norms as `Z`, `G`, `Z - Z_k`, such that `(d_i + d_j) Zt_ij = Gt_ij` and
`E_ij = Zt_ij - (∑_l a_l(i) b_l(j)) Gt_ij`. -/
private theorem exists_conj_data [DecidableEq n] {ι : Type*} [Fintype ι] {P Z G U : Matrix n n ℝ}
    {d : n → ℝ} (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hPd : P = U * diagonal d * Uᵀ)
    (hZ : P * Z + Z * P = G) (a b : ι → n → ℝ) :
    ∃ Zk Zt Gt E : Matrix n n ℝ, Zk.rank ≤ Fintype.card ι * G.rank ∧ ‖Zt‖ = ‖Z‖ ∧ ‖Gt‖ = ‖G‖ ∧
      ‖E‖ = ‖Z - Zk‖ ∧ (∀ i j, (d i + d j) * Zt i j = Gt i j) ∧
      ∀ i j, E i j = Zt i j - (∑ l, a l i * b l j) * Gt i j := by
  obtain ⟨Zt, hZt⟩ : ∃ Zt, Zt = Uᵀ * Z * U := ⟨_, rfl⟩
  obtain ⟨Gt, hGt⟩ : ∃ Gt, Gt = Uᵀ * G * U := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ l, diagonal (a l) * Gt * diagonal (b l) := ⟨_, rfl⟩
  have hZc : U * Zt * Uᵀ = Z := by rw [hZt]; exact mul_transpose_mul_mul_mul_transpose hU' Z
  have hGc : U * Gt * Uᵀ = G := by rw [hGt]; exact mul_transpose_mul_mul_mul_transpose hU' G
  have hrank : M.rank ≤ Fintype.card ι * G.rank := by
    have hsum : ∀ s : Finset ι, (∑ l ∈ s, diagonal (a l) * Gt * diagonal (b l)).rank
        ≤ s.card * G.rank := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert l s hl ih =>
        rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl, add_mul, one_mul]
        have h1 : (diagonal (a l) * Gt * diagonal (b l)).rank ≤ G.rank := by
          refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
          rw [hGt]
          exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
        calc _ ≤ _ + _ := EckartYoung.rank_add_le _ _
          _ ≤ G.rank + s.card * G.rank := add_le_add h1 ih
          _ = s.card * G.rank + G.rank := add_comm _ _
    rw [hM]
    simpa using hsum Finset.univ
  have hdiag : diagonal d * Zt + Zt * diagonal d = Gt := by
    obtain ⟨h1, h2⟩ := transpose_mul_conj hU (diagonal d)
    rw [← hPd] at h1 h2
    calc diagonal d * Zt + Zt * diagonal d
        = diagonal d * Uᵀ * Z * U + Uᵀ * Z * (U * diagonal d) := by
          rw [hZt]
          simp only [Matrix.mul_assoc]
      _ = Uᵀ * P * Z * U + Uᵀ * Z * (P * U) := by rw [h1, h2]
      _ = Uᵀ * (P * Z + Z * P) * U := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Gt := by rw [hZ, hGt]
  refine ⟨U * M * Uᵀ, Zt, Gt, Zt - M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hrank)
  · rw [← hZc, norm_mul_mul_transpose hU]
  · rw [← hGc, norm_mul_mul_transpose hU]
  · rw [← norm_mul_mul_transpose hU (Zt - M), Matrix.mul_sub, Matrix.sub_mul, hZc]
  · intro i j
    have h1 := congrFun (congrFun hdiag i) j
    rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
    rw [← h1]
    ring
  · intro i j
    rw [Matrix.sub_apply, hM, Matrix.sum_apply, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring

/-- A symmetric matrix `P` with `c ≤ P ≤ Λ` is `U diag(d) Uᵀ` with an orthogonal `U` and
`d_i ∈ [c, Λ]`. -/
private theorem exists_orthogonal_diagonal_mem_Icc [DecidableEq n] {P : Matrix n n ℝ} {c Λ : ℝ}
    (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef)
    (hΛ : (Λ • (1 : Matrix n n ℝ) - P).PosSemidef) :
    ∃ (U : Matrix n n ℝ) (d : n → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ P = U * diagonal d * Uᵀ ∧
      ∀ i, d i ∈ Set.Icc c Λ := by
  obtain ⟨U, d, hU, hU', hPd⟩ :=
    exists_orthogonal_diagonal (transpose_eq_of_posSemidef_sub hP)
  refine ⟨U, d, hU, hU', hPd, fun i => ⟨?_, ?_⟩⟩
  · have h1 : ((1 : ℝ) • P + (-c) • (1 : Matrix n n ℝ)).PosSemidef := by
      convert hP using 1
      module
    have := nonneg_of_posSemidef_smul_add hU hPd h1 i
    linarith
  · have h1 : ((-1 : ℝ) • P + Λ • (1 : Matrix n n ℝ)).PosSemidef := by
      convert hΛ using 1
      module
    have := nonneg_of_posSemidef_smul_add hU hPd h1 i
    linarith

/-- **Separable kernels, absolute error.** Let `c ≤ P ≤ Λ` with `c > 0` and `P Z + Z P = G`. If
`|1 / (x + y) - ∑_l a_l(x) b_l(y)| ≤ δ` for `x, y ∈ [c, Λ]`, with `k` terms, then there is `Z_k`
with `rank Z_k ≤ k rank G` and `‖Z - Z_k‖ ≤ δ ‖G‖`. -/
theorem exists_rank_le_norm_sub_le_of_kernel [DecidableEq n] {ι : Type*} [Fintype ι]
    {P Z G : Matrix n n ℝ} {c Λ δ : ℝ} (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef)
    (hΛ : (Λ • (1 : Matrix n n ℝ) - P).PosSemidef) (hc : 0 < c) (hδ : 0 ≤ δ)
    (hZ : P * Z + Z * P = G) (a b : ι → ℝ → ℝ)
    (hab : ∀ x ∈ Set.Icc c Λ, ∀ y ∈ Set.Icc c Λ, |1 / (x + y) - ∑ l, a l x * b l y| ≤ δ) :
    ∃ Zk : Matrix n n ℝ, Zk.rank ≤ Fintype.card ι * G.rank ∧ ‖Z - Zk‖ ≤ δ * ‖G‖ := by
  obtain ⟨U, d, hU, hU', hPd, hd⟩ := exists_orthogonal_diagonal_mem_Icc hP hΛ
  obtain ⟨Zk, Zt, Gt, E, hr, -, hG, hE, hmul, hEij⟩ := exists_conj_data hU hU' hPd hZ
    (fun l i => a l (d i)) (fun l j => b l (d j))
  refine ⟨Zk, hr, ?_⟩
  rw [← hE, ← hG]
  refine norm_le_of_abs_apply_le hδ fun i j => ?_
  have hpos : 0 < d i + d j := by linarith [(hd i).1, (hd j).1]
  have e : E i j = (1 / (d i + d j) - ∑ l, a l (d i) * b l (d j)) * Gt i j := by
    rw [hEij, ← hmul i j]
    field_simp
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_right (hab _ (hd i) _ (hd j)) (abs_nonneg _)

/-- **Separable kernels, relative error.** Let `c ≤ P ≤ Λ` and `P Z + Z P = G`. If
`|1 - (x + y) ∑_l a_l(x) b_l(y)| ≤ η` for `x, y ∈ [c, Λ]`, with `k` terms, then there is `Z_k`
with `rank Z_k ≤ k rank G` and `‖Z - Z_k‖ ≤ η ‖Z‖`. -/
theorem exists_rank_le_norm_sub_le_mul_norm_of_kernel [DecidableEq n] {ι : Type*} [Fintype ι]
    {P Z G : Matrix n n ℝ} {c Λ η : ℝ} (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef)
    (hΛ : (Λ • (1 : Matrix n n ℝ) - P).PosSemidef) (hη : 0 ≤ η)
    (hZ : P * Z + Z * P = G) (a b : ι → ℝ → ℝ)
    (hab : ∀ x ∈ Set.Icc c Λ, ∀ y ∈ Set.Icc c Λ, |1 - (x + y) * ∑ l, a l x * b l y| ≤ η) :
    ∃ Zk : Matrix n n ℝ, Zk.rank ≤ Fintype.card ι * G.rank ∧ ‖Z - Zk‖ ≤ η * ‖Z‖ := by
  obtain ⟨U, d, hU, hU', hPd, hd⟩ := exists_orthogonal_diagonal_mem_Icc hP hΛ
  obtain ⟨Zk, Zt, Gt, E, hr, hZn, -, hE, hmul, hEij⟩ := exists_conj_data hU hU' hPd hZ
    (fun l i => a l (d i)) (fun l j => b l (d j))
  refine ⟨Zk, hr, ?_⟩
  rw [← hE, ← hZn]
  refine norm_le_of_abs_apply_le hη fun i j => ?_
  have e : E i j = (1 - (d i + d j) * ∑ l, a l (d i) * b l (d j)) * Zt i j := by
    rw [hEij, ← hmul i j]
    ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_right (hab _ (hd i) _ (hd j)) (abs_nonneg _)

/-- Every symmetric matrix is bounded above by a multiple of the identity. -/
theorem exists_posSemidef_smul_one_sub {p : Type*} [Finite p] [DecidableEq p] {P : Matrix p p ℝ}
    (hP : Pᵀ = P) : ∃ Λ : ℝ, (Λ • (1 : Matrix p p ℝ) - P).PosSemidef := by
  cases nonempty_fintype p
  obtain ⟨U, d, -, hU', hPd⟩ := exists_orthogonal_diagonal hP
  refine ⟨∑ i, |d i|, ?_⟩
  have e : (∑ i, |d i|) • (1 : Matrix p p ℝ) - P
      = U * diagonal (fun i => ∑ j, |d j| - d i) * Uᵀ := by
    have e1 : diagonal (fun i => ∑ j, |d j| - d i)
        = (∑ j, |d j|) • (1 : Matrix p p ℝ) - diagonal d := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab]
    rw [e1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hU', ← hPd]
  rw [e]
  have h1 : (diagonal fun i => ∑ j, |d j| - d i).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    have : d i ≤ ∑ j, |d j| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |d j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    linarith
  simpa [conjTranspose_eq_transpose_of_trivial] using h1.mul_mul_conjTranspose_same U

end Kernel

/-! ### Exponential sums -/

section ExpSum

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι] {P Z G : Matrix n n ℝ}
  {c Λ δ θ : ℝ} {ω γ : ι → ℝ}

/-- **Exponential sums give low-rank approximations of Lyapunov solutions.** Let `c ≤ P ≤ Λ` with
`c > 0` and `P Z + Z P = G`. If the exponential sum `s(x) = ∑_l ω_l e^{-γ_l x}` with `k` terms
satisfies `|1 / x - s(x)| ≤ δ` on `[2c, 2Λ]`, then there is `Z_k` with `rank Z_k ≤ k rank G` and
`‖Z - Z_k‖ ≤ δ ‖G‖`. -/
theorem exists_rank_le_norm_sub_le_of_expSum (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef)
    (hΛ : (Λ • (1 : Matrix n n ℝ) - P).PosSemidef) (hc : 0 < c) (hδ : 0 ≤ δ)
    (hZ : P * Z + Z * P = G)
    (hs : ∀ x ∈ Set.Icc (2 * c) (2 * Λ), |1 / x - ∑ l, ω l * Real.exp (-(γ l * x))| ≤ δ) :
    ∃ Zk : Matrix n n ℝ, Zk.rank ≤ Fintype.card ι * G.rank ∧ ‖Z - Zk‖ ≤ δ * ‖G‖ := by
  refine exists_rank_le_norm_sub_le_of_kernel hP hΛ hc hδ hZ
    (fun l x => ω l * Real.exp (-(γ l * x))) (fun l y => Real.exp (-(γ l * y))) ?_
  intro x hx y hy
  have h := hs (x + y) ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have e : ∑ l, ω l * Real.exp (-(γ l * x)) * Real.exp (-(γ l * y))
      = ∑ l, ω l * Real.exp (-(γ l * (x + y))) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  change |1 / (x + y) - ∑ l, ω l * Real.exp (-(γ l * x)) * Real.exp (-(γ l * y))| ≤ δ
  rw [e]
  exact h

/-- **The same with a scalar bound on a half-line.** If `P ⪰ c > 0`, `P Z + Z P = G` and
`|1 / x - ∑_l ω_l e^{-γ_l x}| ≤ δ` for all `x ≥ 2c`, then there is `Z_k` with
`rank Z_k ≤ k rank G` and `‖Z - Z_k‖ ≤ δ ‖G‖`; no upper bound on `P` enters. -/
theorem exists_rank_le_norm_sub_le_of_expSum_of_le
    (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef) (hc : 0 < c) (hδ : 0 ≤ δ)
    (hZ : P * Z + Z * P = G)
    (hs : ∀ x, 2 * c ≤ x → |1 / x - ∑ l, ω l * Real.exp (-(γ l * x))| ≤ δ) :
    ∃ Zk : Matrix n n ℝ, Zk.rank ≤ Fintype.card ι * G.rank ∧ ‖Z - Zk‖ ≤ δ * ‖G‖ := by
  obtain ⟨Λ, hΛ⟩ := exists_posSemidef_smul_one_sub (transpose_eq_of_posSemidef_sub hP)
  exact exists_rank_le_norm_sub_le_of_expSum hP hΛ hc hδ hZ fun x hx => hs x hx.1

/-- **The `θ`-rank of a Lyapunov solution from one scalar bound.** Let `c ≤ P ≤ Λ` with `c > 0`
and `P Z + Z P = G`. If an exponential sum with `k` terms satisfies `|1 / x - s(x)| ≤ δ` on
`[2c, 2Λ]` and `δ ‖G‖ ≤ θ`, then `rank_θ(Z) ≤ k rank G`. -/
theorem epsRank_le_of_expSum (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef)
    (hΛ : (Λ • (1 : Matrix n n ℝ) - P).PosSemidef) (hc : 0 < c) (hδ : 0 ≤ δ)
    (hZ : P * Z + Z * P = G)
    (hs : ∀ x ∈ Set.Icc (2 * c) (2 * Λ), |1 / x - ∑ l, ω l * Real.exp (-(γ l * x))| ≤ δ)
    (hθ : δ * ‖G‖ ≤ θ) : epsRank θ Z ≤ Fintype.card ι * G.rank := by
  obtain ⟨Zk, hr, hn⟩ := exists_rank_le_norm_sub_le_of_expSum hP hΛ hc hδ hZ hs
  exact epsRank_le_of_norm_sub_le hr (hn.trans hθ)

end ExpSum

/-! ### The kernel of the alternating direction implicit iteration -/

section ADI

/-- **The ADI kernel is separable.** With `r_l(x) = ∏_{j < l} (x - p_j) / (x + p_j)`,
`(x + y) ∑_{l < k} (2 p_l r_l(x) / (x + p_l)) (r_l(y) / (y + p_l)) = 1 - r_k(x) r_k(y)`. -/
theorem mul_sum_adi_kernel (p : ℕ → ℝ) (k : ℕ) {x y : ℝ} (hx : ∀ j < k, x + p j ≠ 0)
    (hy : ∀ j < k, y + p j ≠ 0) :
    (x + y) * ∑ l ∈ Finset.range k,
        (2 * p l / (x + p l) * ∏ j ∈ Finset.range l, (x - p j) / (x + p j))
          * (1 / (y + p l) * ∏ j ∈ Finset.range l, (y - p j) / (y + p j))
      = 1 - (∏ j ∈ Finset.range k, (x - p j) / (x + p j))
          * ∏ j ∈ Finset.range k, (y - p j) / (y + p j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk := hx k (Nat.lt_succ_self k)
    have hyk := hy k (Nat.lt_succ_self k)
    rw [Finset.sum_range_succ, mul_add, ih (fun j hj => hx j (Nat.lt_succ_of_lt hj))
      (fun j hj => hy j (Nat.lt_succ_of_lt hj)), Finset.prod_range_succ, Finset.prod_range_succ]
    generalize (∏ j ∈ Finset.range k, (x - p j) / (x + p j)) = A
    generalize (∏ j ∈ Finset.range k, (y - p j) / (y + p j)) = B
    field_simp
    ring

variable {n : Type*} [Fintype n] [DecidableEq n] {P Z G : Matrix n n ℝ} {c Λ η : ℝ}

/-- **ADI shifts give low-rank approximations of Lyapunov solutions.** Let `c ≤ P ≤ Λ` with
`c > 0` and `P Z + Z P = G`. If the shifts `p_0, …, p_{k-1} ≥ 0` satisfy
`|∏_{j < k} (x - p_j) / (x + p_j)| ≤ η` on `[c, Λ]`, then there is `Z_k` with
`rank Z_k ≤ k rank G` and `‖Z - Z_k‖ ≤ η² ‖Z‖`. -/
theorem exists_rank_le_norm_sub_le_of_adi (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef)
    (hΛ : (Λ • (1 : Matrix n n ℝ) - P).PosSemidef) (hc : 0 < c) (hη : 0 ≤ η)
    (hZ : P * Z + Z * P = G) (p : ℕ → ℝ) (k : ℕ) (hp : ∀ j < k, 0 ≤ p j)
    (hr : ∀ x ∈ Set.Icc c Λ, |∏ j ∈ Finset.range k, (x - p j) / (x + p j)| ≤ η) :
    ∃ Zk : Matrix n n ℝ, Zk.rank ≤ k * G.rank ∧ ‖Z - Zk‖ ≤ η ^ 2 * ‖Z‖ := by
  have h := exists_rank_le_norm_sub_le_mul_norm_of_kernel (ι := Fin k) hP hΛ (sq_nonneg η) hZ
    (fun l x => 2 * p l / (x + p l) * ∏ j ∈ Finset.range l, (x - p j) / (x + p j))
    (fun l y => 1 / (y + p l) * ∏ j ∈ Finset.range l, (y - p j) / (y + p j)) ?_
  · simpa using h
  · intro x hx y hy
    have hx' : ∀ j < k, x + p j ≠ 0 := fun j hj => by
      have h1 := hp j hj
      have h2 := hx.1
      exact (by linarith : (0 : ℝ) < x + p j).ne'
    have hy' : ∀ j < k, y + p j ≠ 0 := fun j hj => by
      have h1 := hp j hj
      have h2 := hy.1
      exact (by linarith : (0 : ℝ) < y + p j).ne'
    have key := mul_sum_adi_kernel p k hx' hy'
    rw [← Fin.sum_univ_eq_sum_range] at key
    change |1 - (x + y) * ∑ l : Fin k,
        (2 * p l / (x + p l) * ∏ j ∈ Finset.range l, (x - p j) / (x + p j))
          * (1 / (y + p l) * ∏ j ∈ Finset.range l, (y - p j) / (y + p j))| ≤ η ^ 2
    rw [key, sub_sub_cancel, abs_mul, sq]
    exact mul_le_mul (hr x hx) (hr y hy) (abs_nonneg _) hη

end ADI

/-! ### Truncated backward Euler runs -/

section Runs

variable {ι : Type*} [Fintype ι] {ω γ : ι → ℝ}

/-- A Gram matrix `V Vᵀ` is positive semidefinite. -/
private theorem posSemidef_mul_transpose_self' {p q : Type*} [Fintype q] (V : Matrix p q ℝ) :
    (V * Vᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose V

/-- **Ranks of a truncated backward Euler run from one scalar bound.** Let `c ≤ P ≤ Λ` with
`c > 0`, and consider the backward Euler run `X_j` of `A' = -PA - AP + Wf Wfᵀ` from
`X₀ = W₀ W₀ᵀ` together with a truncated run `Y_j` as in
`LoewnerRank.rank_le_epsRank_of_truncated_lyapunov_run` (truncated iterates positive
semidefinite, below the untruncated step, of rank at most its `θ`-rank). If an exponential sum
with `k` terms satisfies `|1 / x - s(x)| ≤ δ` on `[2c, 2Λ]` and
`δ ‖t W₀ W₀ᵀ + t⁻¹ (P W₀)(P W₀)ᵀ + Wf Wfᵀ‖ ≤ θ` for some `t > 0`, then for every step size, after
every step, `rank Y_{j+1} ≤ k (2 r₀ + r_f)`, where `r₀` and `r_f` are the numbers of columns of
`W₀` and `Wf`. -/
theorem rank_le_mul_of_truncated_lyapunov_run_of_expSum {n k₀ f : Type*} [Fintype n]
    [DecidableEq n] [Fintype k₀] [Fintype f] {P : Matrix n n ℝ} {c Λ t h θ δ : ℝ}
    {W₀ : Matrix n k₀ ℝ} {Wf : Matrix n f ℝ} (hP : (P - c • (1 : Matrix n n ℝ)).PosSemidef)
    (hΛ : (Λ • (1 : Matrix n n ℝ) - P).PosSemidef) (hc : 0 < c) (ht : 0 < t) (hh : 0 ≤ h)
    (hδ : 0 ≤ δ)
    (hs : ∀ x ∈ Set.Icc (2 * c) (2 * Λ), |1 / x - ∑ l, ω l * Real.exp (-(γ l * x))| ≤ δ)
    (hθ : δ * ‖t • (W₀ * W₀ᵀ) + t⁻¹ • (P * W₀ * (P * W₀)ᵀ) + Wf * Wfᵀ‖ ≤ θ)
    {N : ℕ} {X Y Yh : ℕ → Matrix n n ℝ} (hX0 : X 0 = W₀ * W₀ᵀ)
    (hX : ∀ j < N, X (j + 1) + h • (P * X (j + 1) + X (j + 1) * P) = X j + h • (Wf * Wfᵀ))
    (hYh : ∀ j < N, Yh (j + 1) + h • (P * Yh (j + 1) + Yh (j + 1) * P) = Y j + h • (Wf * Wfᵀ))
    (hY0 : (Y 0).PosSemidef) (hXY0 : (X 0 - Y 0).PosSemidef)
    (hYpos : ∀ j < N, (Y (j + 1)).PosSemidef)
    (hYle : ∀ j < N, (Yh (j + 1) - Y (j + 1)).PosSemidef)
    (hYrank : ∀ j < N, (Y (j + 1)).rank ≤ epsRank θ (Yh (j + 1))) :
    ∀ j < N, (Y (j + 1)).rank ≤ Fintype.card ι * (2 * Fintype.card k₀ + Fintype.card f) := by
  obtain ⟨S, hS, hSW, hF₀, hF₀r⟩ :=
    StationaryDomination.exists_lyapunov_posSemidef_sub hP hc ht W₀ Wf
  have hθ0 : 0 ≤ θ := (mul_nonneg hδ (norm_nonneg _)).trans hθ
  have hP0 : P.PosSemidef := by simpa using hP.add (Matrix.PosSemidef.one.smul hc.le)
  have hrun := StationaryDomination.rank_le_epsRank_of_truncated_lyapunov_run_of_stationary hP0
    (posSemidef_mul_transpose_self' Wf) hF₀ hh hθ0 hS hX hYh hY0 hXY0 (by rw [hX0]; exact hSW)
    hYpos hYle hYrank
  have hG : (t • (W₀ * W₀ᵀ) + t⁻¹ • (P * W₀ * (P * W₀)ᵀ) + Wf * Wfᵀ).rank
      ≤ 2 * Fintype.card k₀ + Fintype.card f :=
    (EckartYoung.rank_add_le _ _).trans
      (add_le_add hF₀r ((Matrix.rank_mul_le_left _ _).trans Wf.rank_le_card_width))
  have heps := epsRank_le_of_expSum hP hΛ hc hδ hS hs hθ
  intro j hj
  exact ((hrun j hj).2.2.trans heps).trans (Nat.mul_le_mul_left _ hG)

/-- **Ranks of the stacked-factor scheme for a Sylvester equation from one scalar bound.** In the
setting of `StationaryDomination.rank_le_epsRank_and_norm_sub_le_of_shifted_lift` (`P ⪰ α`,
`Q ⪰ β`, `2σ = β - α`, lifted operator `𝒫 = diag(P + σ, Q - σ)`, stacked forcing factor `Wf`)
with `a = α + β > 0`, `𝒫 ≤ Λ` and a lifted run that starts at `X₀ = V₀ V₀ᵀ`: if an exponential
sum with `k` terms satisfies `|1 / x - s(x)| ≤ δ` on `[a, 2Λ]` and
`δ ‖t V₀ V₀ᵀ + t⁻¹ (𝒫 V₀)(𝒫 V₀)ᵀ + Wf Wfᵀ‖ ≤ θ` for some `t > 0`, then for every step size,
after every step, the computed iterates satisfy `rank (L_{j+1} R_{j+1}ᵀ) ≤ k (2 r₀ + r_f)`,
where `r₀` and `r_f` are the numbers of columns of `V₀` and `Wf`. -/
theorem rank_le_mul_of_stacked_sylvester_run_of_expSum {m n k k₀ f : Type*} [Fintype m]
    [Fintype n] [Fintype k] [Fintype k₀] [Fintype f] [DecidableEq m] [DecidableEq n]
    [DecidableEq k] {P : Matrix m m ℝ} {Q : Matrix n n ℝ} {PQ : Matrix (m ⊕ n) (m ⊕ n) ℝ}
    {α β σ Λ t h θ δ : ℝ} {V₀ : Matrix (m ⊕ n) k₀ ℝ} {Wf : Matrix (m ⊕ n) f ℝ} {N : ℕ}
    {X : ℕ → Matrix (m ⊕ n) (m ⊕ n) ℝ} {W Wh : ℕ → Matrix (m ⊕ n) k ℝ} {Z : ℕ → Matrix k k ℝ}
    (hP : (P - α • (1 : Matrix m m ℝ)).PosSemidef) (hQ : (Q - β • (1 : Matrix n n ℝ)).PosSemidef)
    (ha : 0 < α + β) (hσ : 2 * σ = β - α)
    (hPQ : PQ = fromBlocks (P + σ • (1 : Matrix m m ℝ)) 0 0 (Q - σ • (1 : Matrix n n ℝ)))
    (hΛ : (Λ • (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ) - PQ).PosSemidef) (ht : 0 < t) (hh : 0 ≤ h)
    (hδ : 0 ≤ δ)
    (hs : ∀ x ∈ Set.Icc (α + β) (2 * Λ), |1 / x - ∑ l, ω l * Real.exp (-(γ l * x))| ≤ δ)
    (hθ : δ * ‖t • (V₀ * V₀ᵀ) + t⁻¹ • (PQ * V₀ * (PQ * V₀)ᵀ) + Wf * Wfᵀ‖ ≤ θ)
    (hXV : X 0 = V₀ * V₀ᵀ)
    (hX : ∀ j < N, X (j + 1) + h • (PQ * X (j + 1) + X (j + 1) * PQ) = X j + h • (Wf * Wfᵀ))
    (hWh : ∀ j < N, Wh (j + 1) * (Wh (j + 1))ᵀ + h • (PQ * (Wh (j + 1) * (Wh (j + 1))ᵀ)
      + Wh (j + 1) * (Wh (j + 1))ᵀ * PQ) = W j * (W j)ᵀ + h • (Wf * Wfᵀ))
    (hX0 : (X 0 - W 0 * (W 0)ᵀ).PosSemidef)
    (hW : ∀ j < N, W (j + 1) = Wh (j + 1) * Z j)
    (hZ : ∀ j < N, (1 - Z j * (Z j)ᵀ).PosSemidef)
    (hZrank : ∀ j < N, (Z j).rank ≤ epsRank θ (Wh (j + 1) * (Wh (j + 1))ᵀ)) :
    ∀ j < N, ((W (j + 1)).toRows₁ * (W (j + 1)).toRows₂ᵀ).rank
      ≤ Fintype.card ι * (2 * Fintype.card k₀ + Fintype.card f) := by
  have hσ' : σ = (β - α) / 2 := by linarith
  subst hσ'
  have hc : 0 < (α + β) / 2 := by linarith
  have hPc : (P + ((β - α) / 2) • (1 : Matrix m m ℝ)
      - ((α + β) / 2) • (1 : Matrix m m ℝ)).PosSemidef := by
    convert hP using 1
    module
  have hQc : (Q - ((β - α) / 2) • (1 : Matrix n n ℝ)
      - ((α + β) / 2) • (1 : Matrix n n ℝ)).PosSemidef := by
    convert hQ using 1
    module
  have hP0 : (P + ((β - α) / 2) • (1 : Matrix m m ℝ)).PosSemidef := by
    simpa using hPc.add (Matrix.PosSemidef.one.smul hc.le)
  have hQ0 : (Q - ((β - α) / 2) • (1 : Matrix n n ℝ)).PosSemidef := by
    simpa using hQc.add (Matrix.PosSemidef.one.smul hc.le)
  have hPQc : (PQ - ((α + β) / 2) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ)).PosSemidef := by
    have e : PQ - ((α + β) / 2) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ)
        = fromBlocks (P + ((β - α) / 2) • (1 : Matrix m m ℝ) - ((α + β) / 2) • 1) 0 0
          (Q - ((β - α) / 2) • (1 : Matrix n n ℝ) - ((α + β) / 2) • 1) := by
      rw [hPQ, ← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
      simp [sub_eq_add_neg]
    rw [e]
    exact StackedTruncation.posSemidef_fromBlocks_diag hPc hQc
  obtain ⟨S, hS, hSV, hF₀, hF₀r⟩ :=
    StationaryDomination.exists_lyapunov_posSemidef_sub hPQc hc ht V₀ Wf
  have hθ0 : 0 ≤ θ := (mul_nonneg hδ (norm_nonneg _)).trans hθ
  have hG : (t • (V₀ * V₀ᵀ) + t⁻¹ • (PQ * V₀ * (PQ * V₀)ᵀ) + Wf * Wfᵀ).rank
      ≤ 2 * Fintype.card k₀ + Fintype.card f :=
    (EckartYoung.rank_add_le _ _).trans
      (add_le_add hF₀r ((Matrix.rank_mul_le_left _ _).trans Wf.rank_le_card_width))
  have heps := epsRank_le_of_expSum (c := (α + β) / 2) hPQc hΛ hc hδ hS
    (fun x hx => hs x ⟨by linarith [hx.1], hx.2⟩) hθ
  subst hPQ
  have hrun := StationaryDomination.rank_le_epsRank_of_stacked_sylvester_run_of_stationary hP0 hQ0
    hh hθ0 hX hWh hX0 hW hZ hZrank hF₀ hS (by rw [hXV]; exact hSV)
  intro j hj
  exact ((hrun j hj).2.2.trans heps).trans (Nat.mul_le_mul_left _ hG)

end Runs

end LeanDLRA.ExponentialSumRank

/-! ### Non-vacuity -/

namespace LeanDLRA.ExponentialSumRankExample

open LeanDLRA.StationaryDominationExample

noncomputable section

/-- The forcing factor `[1; 1]`. -/
def lyapW : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]

/-- The right-hand side `[[1, 1], [1, 1]]` of rank one. -/
def lyapG : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

/-- The solution of `P Z + Z P = G` for `P = diag(1, 2)`: the Cauchy matrix
`Z_ij = 1 / (λ_i + λ_j)` with `λ = (1, 2)`. -/
def lyapZ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 3; 1 / 3, 1 / 4]

/-- The first backward Euler iterate from `0` with step size `1`. -/
def lyapX₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 3, 1 / 4; 1 / 4, 1 / 5]

/-- The factor `[5/4; 1]` of the truncated iterate. -/
def lyapV : Matrix (Fin 2) (Fin 1) ℝ := !![5 / 4; 1]

/-- The untruncated run `0`, `lyapX₁`. -/
def lyapX (j : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := if j = 0 then 0 else lyapX₁

/-- The truncated run `0`, `(1/5) lyapV lyapVᵀ`. -/
def lyapY (j : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if j = 0 then 0 else (1 / 5 : ℝ) • (lyapV * lyapVᵀ)

theorem lyapW_mul_transpose : lyapW * lyapWᵀ = lyapG := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases i <;> fin_cases j <;> norm_num [lyapW, lyapG]

theorem rank_lyapG_le : lyapG.rank ≤ 1 := by
  rw [← lyapW_mul_transpose]
  exact (Matrix.rank_mul_le_left _ _).trans (lyapW.rank_le_card_width.trans (by simp))

theorem exP₂_mul_lyapZ : exP₂ * lyapZ + lyapZ * exP₂ = lyapG := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases i <;> fin_cases j <;> norm_num [exP₂, lyapZ, lyapG, Matrix.diagonal_apply]

theorem posSemidef_exP₂_sub_one :
    (exP₂ - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
  have e : exP₂ - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [exP₂, Matrix.diagonal_apply, Matrix.one_apply]
  rw [e, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

theorem posSemidef_two_sub_exP₂ :
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - exP₂).PosSemidef := by
  have e : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - exP₂ = diagonal ![1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [exP₂, Matrix.diagonal_apply, Matrix.one_apply]
  rw [e, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/-- The one-term exponential sum `s(x) = 3/8` (exponent `0`) satisfies `|1/x - s(x)| ≤ 1/8` on
`[2, 4]`. -/
theorem abs_inv_sub_expSum_le : ∀ x ∈ Set.Icc (2 * (1 : ℝ)) (2 * 2),
    |1 / x - ∑ _l : Fin 1, (3 / 8 : ℝ) * Real.exp (-((0 : ℝ) * x))| ≤ 1 / 8 := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  have hx0 : 0 < x := by linarith
  have h3 : 1 / x ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hx0 two_pos]
    linarith
  have h4 : 1 / 4 ≤ 1 / x := by
    rw [div_le_div_iff₀ (by norm_num) hx0]
    linarith
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, Finset.univ_unique,
    Finset.sum_singleton]
  rw [abs_le]
  constructor <;> linarith

theorem norm_lyapG : ‖lyapG‖ = 2 := by
  have h : ‖lyapG‖ ^ 2 = 4 := by
    rw [Frobenius.norm_sq_eq_sum]
    simp [Fin.sum_univ_succ, lyapG]
    norm_num
  nlinarith [norm_nonneg lyapG]

/-- `ExponentialSumRank.exists_rank_le_norm_sub_le_of_expSum` and
`ExponentialSumRank.epsRank_le_of_expSum` on the instance `P = diag(1, 2)` (`c = 1`, `Λ = 2`),
`G` of rank one, one term with `δ = 1/8`: the Cauchy matrix `Z` (of rank two, `rank_lyapZ`) is
within `1/4` of a matrix of rank one, and `rank_{1/4}(Z) ≤ 1`. -/
example : (∃ Zk : Matrix (Fin 2) (Fin 2) ℝ, Zk.rank ≤ 1 ∧ ‖lyapZ - Zk‖ ≤ 1 / 4) ∧
    epsRank (1 / 4) lyapZ ≤ 1 := by
  constructor
  · obtain ⟨Zk, hr, hn⟩ := ExponentialSumRank.exists_rank_le_norm_sub_le_of_expSum
      posSemidef_exP₂_sub_one posSemidef_two_sub_exP₂ one_pos (by norm_num) exP₂_mul_lyapZ
      abs_inv_sub_expSum_le
    refine ⟨Zk, hr.trans (by simpa using rank_lyapG_le), hn.trans (by rw [norm_lyapG]; norm_num)⟩
  · refine (ExponentialSumRank.epsRank_le_of_expSum posSemidef_exP₂_sub_one
      posSemidef_two_sub_exP₂ one_pos (by norm_num) exP₂_mul_lyapZ abs_inv_sub_expSum_le
      (by rw [norm_lyapG]; norm_num)).trans (by simpa using rank_lyapG_le)

/-- `ExponentialSumRank.exists_rank_le_norm_sub_le_of_expSum_of_le` on the instance
`P = diag(1, 2)` (`c = 1`, no upper bound used), `G` of rank one, and the one-term sum
`s(x) = 1/4`, which satisfies `|1/x - 1/4| ≤ 1/4` for all `x ≥ 2`: the Cauchy matrix `Z` is
within `1/2 = δ ‖G‖` of a matrix of rank one, below the dimension two. The zero matrix is not
such a matrix, since `‖Z‖² = 77/144 > 1/4`. -/
example : ∃ Zk : Matrix (Fin 2) (Fin 2) ℝ, Zk.rank ≤ 1 ∧ ‖lyapZ - Zk‖ ≤ 1 / 2 := by
  have hs : ∀ x : ℝ, 2 * 1 ≤ x →
      |1 / x - ∑ _l : Fin 1, (1 / 4 : ℝ) * Real.exp (-((0 : ℝ) * x))| ≤ 1 / 4 := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have h3 : 1 / x ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hx0 two_pos]
      linarith
    have h4 : 0 < 1 / x := by positivity
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, Finset.univ_unique,
      Finset.sum_singleton]
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨Zk, hr, hn⟩ := ExponentialSumRank.exists_rank_le_norm_sub_le_of_expSum_of_le
    posSemidef_exP₂_sub_one one_pos (by norm_num) exP₂_mul_lyapZ hs
  exact ⟨Zk, hr.trans (by simpa using rank_lyapG_le), hn.trans (by rw [norm_lyapG]; norm_num)⟩

/-- `ExponentialSumRank.exists_rank_le_norm_sub_le_of_kernel` on the instance `P = diag(1, 2)`
(`c = 1`, `Λ = 2`), `G` of rank one, with the one-term kernel `a(x) b(y) = 3/8 · 1`, which
satisfies `|1 / (x + y) - 3/8| ≤ 1/8` on `[1, 2]²`: the Cauchy matrix `Z` (of rank two) is within
`1/4 = δ ‖G‖` of a matrix of rank one. -/
example : ∃ Zk : Matrix (Fin 2) (Fin 2) ℝ, Zk.rank ≤ 1 ∧ ‖lyapZ - Zk‖ ≤ 1 / 4 := by
  have hab : ∀ x ∈ Set.Icc (1 : ℝ) 2, ∀ y ∈ Set.Icc (1 : ℝ) 2,
      |1 / (x + y) - ∑ _l : Fin 1, (3 / 8 : ℝ) * 1| ≤ 1 / 8 := by
    intro x hx y hy
    have h := abs_inv_sub_expSum_le (x + y)
      ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    simp only [zero_mul, neg_zero, Real.exp_zero] at h
    exact h
  obtain ⟨Zk, hr, hn⟩ := ExponentialSumRank.exists_rank_le_norm_sub_le_of_kernel (ι := Fin 1)
    posSemidef_exP₂_sub_one posSemidef_two_sub_exP₂ one_pos (by norm_num) exP₂_mul_lyapZ
    (fun _ _ => 3 / 8) (fun _ _ => 1) hab
  exact ⟨Zk, hr.trans (by simpa using rank_lyapG_le), hn.trans (by rw [norm_lyapG]; norm_num)⟩

/-- `ExponentialSumRank.exists_posSemidef_smul_one_sub` for `P = diag(1, 2)`. -/
example : ∃ Λ : ℝ, (Λ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - exP₂).PosSemidef :=
  ExponentialSumRank.exists_posSemidef_smul_one_sub (by rw [exP₂, diagonal_transpose])

/-- The Cauchy matrix `lyapZ` has rank two. -/
theorem rank_lyapZ : lyapZ.rank = 2 := by
  have hdet : lyapZ.det = 1 / 72 := by
    rw [lyapZ, Matrix.det_fin_two_of]
    norm_num
  have hu : IsUnit lyapZ := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  rw [Matrix.rank_of_isUnit _ hu]
  simp

/-- **A rational function of `x + y` does not give the rank bound.** For `P = diag(1, 2)` and
`G` of rank one, the function `s(x) = 1/x` is rational of degree one and has error `δ = 0`, but
no matrix of rank at most `1 · rank G` is at distance `0 · ‖G‖` from the solution `Z`: the
exponential-sum structure (or the two-variable kernel of
`ExponentialSumRank.exists_rank_le_norm_sub_le_of_adi`) is needed. -/
theorem not_exists_rank_le_of_rational :
    exP₂ * lyapZ + lyapZ * exP₂ = lyapG ∧ (∀ x : ℝ, |1 / x - 1 / x| ≤ 0) ∧
      ¬ ∃ Zk : Matrix (Fin 2) (Fin 2) ℝ, Zk.rank ≤ 1 * lyapG.rank ∧
        ‖lyapZ - Zk‖ ≤ 0 * ‖lyapG‖ := by
  refine ⟨exP₂_mul_lyapZ, fun x => by simp, ?_⟩
  rintro ⟨Zk, hr, hn⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hn
  rw [← hn, rank_lyapZ] at hr
  have := rank_lyapG_le
  omega

/-- One ADI shift `p = 3/2` for the spectral interval `[1, 2]`: `|(x - p) / (x + p)| ≤ 1/5`. -/
theorem abs_adi_factor_le : ∀ x ∈ Set.Icc (1 : ℝ) 2,
    |∏ _j ∈ Finset.range 1, (x - (3 / 2 : ℝ)) / (x + 3 / 2)| ≤ 1 / 5 := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  have hpos : 0 < x + 3 / 2 := by linarith
  rw [Finset.prod_range_one, abs_le]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    linarith

/-- `ExponentialSumRank.exists_rank_le_norm_sub_le_of_adi` on the instance `P = diag(1, 2)`, one
shift `p = 3/2`, `η = 1/5`: the Cauchy matrix `Z` is within `‖Z‖ / 25` of a matrix of rank
one. -/
example : ∃ Zk : Matrix (Fin 2) (Fin 2) ℝ, Zk.rank ≤ 1 ∧ ‖lyapZ - Zk‖ ≤ 1 / 25 * ‖lyapZ‖ := by
  obtain ⟨Zk, hr, hn⟩ := ExponentialSumRank.exists_rank_le_norm_sub_le_of_adi
    posSemidef_exP₂_sub_one posSemidef_two_sub_exP₂ one_pos (by norm_num : (0 : ℝ) ≤ 1 / 5)
    exP₂_mul_lyapZ (fun _ => 3 / 2) 1 (fun _ _ => by norm_num) abs_adi_factor_le
  refine ⟨Zk, hr.trans (by simpa using rank_lyapG_le), hn.trans (le_of_eq ?_)⟩
  norm_num

/-- `ExponentialSumRank.exists_rank_le_norm_sub_le_mul_norm_of_kernel` on the instance
`P = diag(1, 2)` (`c = 1`, `Λ = 2`), `G` of rank one, with the one-term kernel
`a(x) b(y) = (2p / (x + p)) (1 / (y + p))`, `p = 3/2`, for which
`1 - (x + y) a(x) b(y) = ((x - p) / (x + p)) ((y - p) / (y + p))` is at most `1/25` in modulus
on `[1, 2]²`: the Cauchy matrix `Z` (of rank two) is within `‖Z‖ / 25` of a matrix of rank
one. -/
example : ∃ Zk : Matrix (Fin 2) (Fin 2) ℝ, Zk.rank ≤ 1 ∧ ‖lyapZ - Zk‖ ≤ 1 / 25 * ‖lyapZ‖ := by
  have hab : ∀ x ∈ Set.Icc (1 : ℝ) 2, ∀ y ∈ Set.Icc (1 : ℝ) 2,
      |1 - (x + y) * ∑ _l : Fin 1, 2 * (3 / 2 : ℝ) / (x + 3 / 2) * (1 / (y + 3 / 2))|
        ≤ 1 / 25 := by
    intro x hx y hy
    have hx0 : x + 3 / 2 ≠ 0 := by linarith [hx.1]
    have hy0 : y + 3 / 2 ≠ 0 := by linarith [hy.1]
    have e : 1 - (x + y) * ∑ _l : Fin 1, 2 * (3 / 2 : ℝ) / (x + 3 / 2) * (1 / (y + 3 / 2))
        = (x - 3 / 2) / (x + 3 / 2) * ((y - 3 / 2) / (y + 3 / 2)) := by
      have hA : (x + 3 / 2) * (1 / (x + 3 / 2)) = 1 := mul_one_div_cancel hx0
      have hB : (y + 3 / 2) * (1 / (y + 3 / 2)) = 1 := mul_one_div_cancel hy0
      rw [Finset.univ_unique, Finset.sum_singleton]
      linear_combination (-((y + 3 / 2) * (1 / (y + 3 / 2)))) * hA - hB
    have h1 := abs_adi_factor_le x hx
    have h2 := abs_adi_factor_le y hy
    rw [Finset.prod_range_one] at h1 h2
    rw [e, abs_mul]
    calc |(x - 3 / 2) / (x + 3 / 2)| * |(y - 3 / 2) / (y + 3 / 2)|
        ≤ 1 / 5 * (1 / 5) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      _ = 1 / 25 := by norm_num
  obtain ⟨Zk, hr, hn⟩ := ExponentialSumRank.exists_rank_le_norm_sub_le_mul_norm_of_kernel
    (ι := Fin 1) posSemidef_exP₂_sub_one posSemidef_two_sub_exP₂ (by norm_num) exP₂_mul_lyapZ
    (fun _ x => 2 * (3 / 2) / (x + 3 / 2)) (fun _ y => 1 / (y + 3 / 2)) hab
  exact ⟨Zk, hr.trans (by simpa using rank_lyapG_le), hn⟩

/-- `ExponentialSumRank.mul_sum_adi_kernel` at `x = 1`, `y = 2` with the two shifts `1/2`, `3/2`:
`r(1) r(2) = (-1/15)(3/35)`, so `(x + y)` times the two-term kernel sum is `1 + 1/175`. -/
example : ((1 : ℝ) + 2) * ∑ l ∈ Finset.range 2,
    (2 * ((l : ℝ) + 1 / 2) / (1 + ((l : ℝ) + 1 / 2))
      * ∏ j ∈ Finset.range l, (1 - ((j : ℝ) + 1 / 2)) / (1 + ((j : ℝ) + 1 / 2)))
    * (1 / (2 + ((l : ℝ) + 1 / 2))
      * ∏ j ∈ Finset.range l, (2 - ((j : ℝ) + 1 / 2)) / (2 + ((j : ℝ) + 1 / 2)))
      = 176 / 175 :=
  (ExponentialSumRank.mul_sum_adi_kernel (fun j => (j : ℝ) + 1 / 2) 2 (x := 1) (y := 2)
    (fun j _ => by positivity) (fun j _ => by positivity)).trans
    (by norm_num [Finset.prod_range_succ])

theorem lyapX_step : ∀ j < 1, lyapX (j + 1)
    + (1 : ℝ) • (exP₂ * lyapX (j + 1) + lyapX (j + 1) * exP₂)
      = lyapX j + (1 : ℝ) • (lyapW * lyapWᵀ) := by
  intro j hj
  obtain rfl : j = 0 := by omega
  rw [lyapW_mul_transpose]
  ext i k
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_succ,
    Fin.sum_univ_zero, smul_eq_mul]
  fin_cases i <;> fin_cases k <;>
    norm_num [lyapX, lyapX₁, exP₂, lyapG, Matrix.diagonal_apply]

theorem posSemidef_lyapX₁_sub : (lyapX₁ - (1 / 5 : ℝ) • (lyapV * lyapVᵀ)).PosSemidef := by
  have e : lyapX₁ - (1 / 5 : ℝ) • (lyapV * lyapVᵀ) = diagonal ![1 / 48, 0] := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num [lyapX₁, lyapV, Matrix.diagonal_apply]
  rw [e, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

theorem rank_lyapV_le : ((1 / 5 : ℝ) • (lyapV * lyapVᵀ)).rank ≤ epsRank (1 / 4) lyapX₁ := by
  have h1 : ((1 / 5 : ℝ) • (lyapV * lyapVᵀ)).rank ≤ 1 := by
    rw [← Matrix.smul_mul]
    exact (Matrix.rank_mul_le_right _ _).trans (lyapVᵀ.rank_le_card_height.trans (by simp))
  refine h1.trans ?_
  by_contra hc
  have h0 : epsRank (1 / 4) lyapX₁ = 0 := by omega
  rw [epsRank_eq_zero_iff (by norm_num)] at h0
  have h2 := Frobenius.abs_apply_le_norm lyapX₁ 0 0
  have h3 : lyapX₁ 0 0 = 1 / 3 := by simp [lyapX₁]
  rw [h3, abs_of_pos (by norm_num)] at h2
  linarith

/-- `ExponentialSumRank.rank_le_mul_of_truncated_lyapunov_run_of_expSum` on the instance
`P = diag(1, 2)` (`c = 1`, `Λ = 2`), start `0` (a factor without columns, `r₀ = 0`), forcing
factor `[1; 1]` (`r_f = 1`), step size `1`, the one-term sum with `δ = 1/8`, and `θ = 1/4`: the
bound `1 · (2 · 0 + 1) = 1` on the rank of the truncated iterate is below the dimension two
(for this truncated iterate, a `2 × 1` factor, it also holds by construction). -/
example : (lyapY 1).rank ≤ 1 := by
  have h := ExponentialSumRank.rank_le_mul_of_truncated_lyapunov_run_of_expSum
    (W₀ := (0 : Matrix (Fin 2) (Fin 0) ℝ)) (Wf := lyapW) (t := 1) (h := 1) (θ := 1 / 4)
    (X := lyapX) (Y := lyapY) (Yh := lyapX) (N := 1)
    posSemidef_exP₂_sub_one posSemidef_two_sub_exP₂ one_pos one_pos zero_le_one
    (by norm_num : (0 : ℝ) ≤ 1 / 8) abs_inv_sub_expSum_le
    (by simp [lyapW_mul_transpose, norm_lyapG]; norm_num) (by simp [lyapX]) lyapX_step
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

/-- `ExponentialSumRank.rank_le_mul_of_stacked_sylvester_run_of_expSum` on the instance of
`StationaryDominationExample`: `P = -1`, `Q = 3` on `1 × 1` matrices, `α = -1`, `β = 3`, `σ = 2`
(the lifted operator is the identity, `Λ = 1`), start factor `exW₀`, forcing factor `exWf`,
`h = 4`, `θ = 1/2`, and the one-term sum `s(x) = 1/2`, exact on the spectral interval `{2}`. All
hypotheses hold together; the bound `1 · (2 · 2 + 1)` exceeds the size of the block. -/
example : ((exW 1).toRows₁ * (exW 1).toRows₂ᵀ).rank ≤ 1 * (2 * 2 + 1) := by
  have h := ExponentialSumRank.rank_le_mul_of_stacked_sylvester_run_of_expSum
    (P := (-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Q := (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (α := -1) (β := 3) (σ := 2) (PQ := 1) (Λ := 1) (t := 1) (h := 4) (θ := 1 / 2) (δ := 0)
    (ω := fun _ : Fin 1 => (1 / 2 : ℝ)) (γ := fun _ => 0) (V₀ := exW₀) (Wf := exWf) (X := exX)
    (W := exW) (Wh := fun _ => exWh) (Z := fun _ => exZ) (N := 1)
    (by rw [sub_self]; exact Matrix.PosSemidef.zero)
    (by rw [sub_self]; exact Matrix.PosSemidef.zero)
    (by norm_num) (by norm_num) shifted_lift_eq_one
    (by simpa using Matrix.PosSemidef.zero) one_pos (by norm_num) le_rfl
    (fun x hx => by
      obtain rfl : x = 2 := le_antisymm (by linarith [hx.2]) (by linarith [hx.1])
      norm_num)
    (by rw [zero_mul]; norm_num) exX_zero exX_step exWh_step_of_lt posSemidef_exX_sub_exW_zero
    exW_succ (fun _ _ => posSemidef_one_sub_exZ_mul_transpose) exZ_rank_le 0 one_pos
  simpa using h

end

end LeanDLRA.ExponentialSumRankExample
