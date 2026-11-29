import LeanDLRA.Research.PlainCommutingRank

/-!
# Rank-one forcing of the plain truncated backward Euler scheme in `2 × 2`

Setting as in `LeanDLRA.PlainTruncationRank`: the Sylvester problem `A' = -(P A + A Q) + F`,
backward Euler with step `h`, the untruncated run `X_j` and the plain scheme
`Ŷ_{j+1} + h (P Ŷ_{j+1} + Ŷ_{j+1} Q) = Y_j + h F`, `Y_{j+1} = T(Ŷ_{j+1})`, which truncates the
singular value decomposition at the tolerance rank `rank_θ`. For general data the comparison
`rank Y_j ≤ rank_θ(X_j)` fails (`PlainTruncationRank.exists_plain_rank_gt_rank`); this file
proves it for `2 × 2` matrices with forcing of rank one and a zero start.

## Main result

`rank_le_epsRank_of_rankOne_run`: let `P = diag(λ)`, `Q = diag(μ)` with `λ₀ ≤ λ₁`, `μ₀ ≤ μ₁`,
`1 + h (λ₀ + μ₀) > 0`, and `F = g kᵀ` with positive `g`, `k`. After orthogonal changes of
basis, permutations and sign changes, every positive semidefinite `P`, `Q` (more generally,
symmetric `P`, `Q` with `1 + h (λ_min(P) + λ_min(Q)) > 0`) and rank-one `F` whose factors have
no zero entry in the eigenbases take this form. From `X_0 = Y_0 = 0`,
`rank Y_j ≤ rank_θ(X_j)` for all steps, with the full tolerance. Carrying the result back to
such data uses that the truncation is unique at every step of the run (a positive `2 × 2`
matrix of nonnegative determinant has `σ₁ > σ₂`); that reduction is not formalised here.

## Ingredients

* The rank-one truncation of a positive `2 × 2` matrix `A` is `(A v) vᵀ` with a nonnegative
  unit vector `v`, and the removed part is `(A w) wᵀ`, `w ⊥ v`
  (`exists_truncation_one_eq_outer`; the sign of `v` comes from the optimality of the
  truncation).
* Normalised by the forcing, the iterates `Ŷ_j` stay in a class of positive matrices that are
  decreasing in both indices, supermodular and of nonnegative determinant; the removed parts
  then have the checkerboard sign pattern `[[+, -], [-, +]]`, and so has `X_j - Ŷ_j`.
* `distLR_one_le_of_checkerboard`: on positive matrices of nonnegative determinant, the second
  singular value `dist(·, M_{≤ 1})` is monotone along the checkerboard order.
-/

open scoped Matrix LeanDLRA.Frobenius
open Matrix


namespace LeanDLRA.PlainRankOneForcing

open LeanDLRA.EckartYoung

/-! ### Scalar inequalities -/

/-- The class of normalised `2 × 2` iterates, written on the entries `a = w₀₀`, `b = w₀₁`,
`c = w₁₀`, `d = w₁₁`: nonnegative, decreasing in both indices, supermodular, `det ≥ 0`. -/
private def Cone (a b c d : ℝ) : Prop :=
  0 ≤ d ∧ d ≤ b ∧ d ≤ c ∧ b ≤ a ∧ c ≤ a ∧ b + c ≤ a + d ∧ b * c ≤ a * d

private theorem cone_add_one {a b c d : ℝ} (h : Cone a b c d) :
    Cone (a + 1) (b + 1) (c + 1) (d + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by nlinarith⟩

private theorem cone_mul {a b c d a' b' c' d' : ℝ} (h : Cone a b c d) (h' : Cone a' b' c' d') :
    Cone (a * a') (b * b') (c * c') (d * d') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h'
  have hb : 0 ≤ b := h1.trans h2
  have hc : 0 ≤ c := h1.trans h3
  have hb' : 0 ≤ b' := g1.trans g2
  have hc' : 0 ≤ c' := g1.trans g3
  refine ⟨mul_nonneg h1 g1, mul_le_mul h2 g2 g1 hb, mul_le_mul h3 g3 g1 hc,
    mul_le_mul h4 g4 hb' (hb.trans h4), mul_le_mul h5 g5 hc' (hc.trans h5), ?_, ?_⟩
  · nlinarith [mul_nonneg h1 (sub_nonneg.2 g6), mul_nonneg g1 (sub_nonneg.2 h6),
      mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 g3), mul_nonneg (sub_nonneg.2 h3)
      (sub_nonneg.2 g2), mul_nonneg (sub_nonneg.2 g6) (add_nonneg (sub_nonneg.2 h2)
      (sub_nonneg.2 h3)), mul_nonneg (sub_nonneg.2 h6) (add_nonneg (add_nonneg
      (sub_nonneg.2 g2) (sub_nonneg.2 g3)) (sub_nonneg.2 g6))]
  · have := mul_le_mul h7 g7 (mul_nonneg hb' hc') (mul_nonneg (hb.trans h4) h1)
    linarith [this]

private theorem cone_outer {p₀ p₁ q₀ q₁ : ℝ} (hp : 0 ≤ p₁) (hp' : p₁ ≤ p₀) (hq : 0 ≤ q₁)
    (hq' : q₁ ≤ q₀) : Cone (p₀ * q₀) (p₀ * q₁) (p₁ * q₀) (p₁ * q₁) :=
  ⟨mul_nonneg hp hq, mul_le_mul_of_nonneg_right hp' hq, mul_le_mul_of_nonneg_left hq' hp,
    mul_le_mul_of_nonneg_left hq' (hp.trans hp'), mul_le_mul_of_nonneg_right hp' (hq.trans hq'),
    by nlinarith [mul_nonneg (sub_nonneg.2 hp') (sub_nonneg.2 hq')], le_of_eq (by ring)⟩

private theorem cone_inv {D₀₀ D₀₁ D₁₀ D₁₁ : ℝ} (h0 : 0 < D₀₀) (h1 : D₀₀ ≤ D₀₁)
    (h2 : D₀₀ ≤ D₁₀) (h3 : D₀₁ ≤ D₁₁) (h4 : D₁₀ ≤ D₁₁) (hs : D₀₀ + D₁₁ = D₀₁ + D₁₀) :
    Cone (1 / D₀₀) (1 / D₀₁) (1 / D₁₀) (1 / D₁₁) := by
  have p1 : 0 < D₀₁ := h0.trans_le h1
  have p2 : 0 < D₁₀ := h0.trans_le h2
  have p3 : 0 < D₁₁ := p1.trans_le h3
  have hk : D₀₀ * D₁₁ ≤ D₀₁ * D₁₀ := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  refine ⟨by positivity, one_div_le_one_div_of_le p1 h3, one_div_le_one_div_of_le p2 h4,
    one_div_le_one_div_of_le h0 h1, one_div_le_one_div_of_le h0 h2, ?_, ?_⟩
  · rw [div_add_div _ _ p1.ne' p2.ne', div_add_div _ _ h0.ne' p3.ne',
      div_le_div_iff₀ (mul_pos p1 p2) (mul_pos h0 p3),
      show (1 : ℝ) * D₁₀ + D₀₁ * 1 = D₀₀ + D₁₁ by linarith,
      show (1 : ℝ) * D₁₁ + D₀₀ * 1 = D₀₀ + D₁₁ by linarith]
    exact mul_le_mul_of_nonneg_left hk (by linarith)
  · rw [one_div_mul_one_div, one_div_mul_one_div]
    exact one_div_le_one_div_of_le (mul_pos h0 p3) hk

/-- The quartic `t⁴ - ‖B‖² t² + det(B)²` is nonnegative at `t = σ₂(A)` if `B - A` has the
checkerboard sign pattern; here `s`, `t` stand for `σ₁(A)`, `σ₂(A)`. -/
private theorem quartic_nonneg {a b e f z₁ z₂ z₃ z₄ s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) (hz₃ : 0 ≤ z₃) (hz₄ : 0 ≤ z₄)
    (hz₂b : z₂ ≤ b) (hz₃e : z₃ ≤ e) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s * t = a * f - b * e)
    (hss : s ^ 2 + t ^ 2 = a ^ 2 + b ^ 2 + e ^ 2 + f ^ 2) (hta : t ≤ a) (htf : t ≤ f)
    (hsa : t * a ≤ s * f) (hsf : t * f ≤ s * a) :
    0 ≤ t ^ 4 - ((a + z₁) ^ 2 + (b - z₂) ^ 2 + (e - z₃) ^ 2 + (f + z₄) ^ 2) * t ^ 2
      + ((a + z₁) * (f + z₄) - (b - z₂) * (e - z₃)) ^ 2 := by
  have hdA : 0 ≤ s * t := mul_nonneg hs ht
  have hD0 : 0 ≤ z₁ * f + a * z₄ + z₁ * z₄ := by positivity
  have hD : z₁ * f + a * z₄ + z₁ * z₄
      ≤ (a + z₁) * (f + z₄) - (b - z₂) * (e - z₃) - (a * f - b * e) := by
    linarith [mul_nonneg hz₃ (sub_nonneg.2 hz₂b), mul_nonneg he hz₂]
  have h1 : (z₁ * f + a * z₄ + z₁ * z₄) * (2 * (s * t) + (z₁ * f + a * z₄ + z₁ * z₄))
      ≤ ((a + z₁) * (f + z₄) - (b - z₂) * (e - z₃) - (a * f - b * e))
        * (2 * (s * t) + ((a + z₁) * (f + z₄) - (b - z₂) * (e - z₃) - (a * f - b * e))) :=
    mul_le_mul hD (by linarith) (by linarith) (hD0.trans hD)
  have hn : (a + z₁) ^ 2 + (b - z₂) ^ 2 + (e - z₃) ^ 2 + (f + z₄) ^ 2
      ≤ a ^ 2 + b ^ 2 + e ^ 2 + f ^ 2 + (2 * a * z₁ + z₁ ^ 2 + 2 * f * z₄ + z₄ ^ 2) := by
    linarith [mul_nonneg hz₂ (sub_nonneg.2 hz₂b), mul_nonneg hz₃ (sub_nonneg.2 hz₃e),
      mul_nonneg hz₂ hb, mul_nonneg hz₃ he]
  have hn' := mul_le_mul_of_nonneg_left hn (sq_nonneg t)
  have h2 : 2 * t ^ 2 * (a * z₁ + f * z₄) ≤ 2 * (s * t) * (z₁ * f + a * z₄) := by
    linarith [mul_nonneg (mul_nonneg ht hz₁) (sub_nonneg.2 hsa),
      mul_nonneg (mul_nonneg ht hz₄) (sub_nonneg.2 hsf)]
  have e3 : t * (z₁ + z₄) ≤ z₁ * f + a * z₄ + z₁ * z₄ := by
    linarith [mul_le_mul_of_nonneg_right htf hz₁, mul_le_mul_of_nonneg_right hta hz₄,
      mul_nonneg hz₁ hz₄]
  have e4 : (t * (z₁ + z₄)) ^ 2 ≤ (z₁ * f + a * z₄ + z₁ * z₄) ^ 2 :=
    pow_le_pow_left₀ (by positivity) e3 2
  have h3 : t ^ 2 * (z₁ ^ 2 + z₄ ^ 2) ≤ (z₁ * f + a * z₄ + z₁ * z₄) ^ 2 := by
    linarith [mul_nonneg (mul_nonneg ht ht) (mul_nonneg hz₁ hz₄)]
  have h4 : 0 ≤ (s * t) * (z₁ * z₄) := mul_nonneg hdA (mul_nonneg hz₁ hz₄)
  have hq : t ^ 4 - (a ^ 2 + b ^ 2 + e ^ 2 + f ^ 2) * t ^ 2 + (s * t) ^ 2 = 0 := by
    rw [← hss]; ring
  have hdet : (a + z₁) * (f + z₄) - (b - z₂) * (e - z₃)
      = s * t + ((a + z₁) * (f + z₄) - (b - z₂) * (e - z₃) - (a * f - b * e)) := by
    rw [hst]; ring
  rw [hdet]
  linarith

/-- A `2 × 2` quadratic form with nonnegative diagonal and nonnegative determinant. -/
private theorem quad_nonneg {p q r x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : r ^ 2 ≤ p * q) :
    0 ≤ p * x ^ 2 + 2 * r * x * y + q * y ^ 2 := by
  rcases hp.eq_or_lt with h | h
  · subst h
    have : r = 0 := by nlinarith [sq_nonneg r]
    subst this
    nlinarith [sq_nonneg y]
  · have : 0 ≤ p * (p * x ^ 2 + 2 * r * x * y + q * y ^ 2) := by
      nlinarith [sq_nonneg (p * x + r * y), mul_nonneg (sub_nonneg.2 hr) (sq_nonneg y)]
    exact (mul_nonneg_iff_of_pos_left h).mp this

/-! ### The truncated singular value decomposition at rank one of a `2 × 2` matrix -/

/-- `T₁(A) = A Π` for a symmetric projector `Π = [[p, r], [r, q]]` of trace one that commutes
with `Aᵀ A`. -/
theorem exists_truncation_one_eq_mul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ p q r : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 ∧ r ^ 2 = p * q ∧
      truncation A 1 = A * !![p, r; r, q] ∧
      r * ((Aᵀ * A) 0 0 - (Aᵀ * A) 1 1) = (Aᵀ * A) 0 1 * (p - q) := by
  set V := topRightSingularVectors A 1 with hV
  have hVV : Vᵀ * V = 1 := transpose_mul_topRightSingularVectors A 1
  have hidem : V * Vᵀ * (V * Vᵀ) = V * Vᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hVV, Matrix.one_mul]
  have hsymm : (V * Vᵀ)ᵀ = V * Vᵀ := by simp [Matrix.transpose_mul]
  have hd : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  have hcard : Fintype.card {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) //
      (i : ℕ) < 1} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨⟨0, hd⟩, by simp⟩, fun y => Subtype.ext (Fin.ext ?_)⟩
    have := y.2
    simp only at this ⊢
    omega
  have htr : (V * Vᵀ) 0 0 + (V * Vᵀ) 1 1 = 1 := by
    have h1 : Matrix.trace (V * Vᵀ) = Matrix.trace (Vᵀ * V) := Matrix.trace_mul_comm V Vᵀ
    rw [hVV, Matrix.trace_one, hcard, Matrix.trace_fin_two] at h1
    exact_mod_cast h1
  have hcomm := transpose_mul_self_mul_comm A 1
  set p := (V * Vᵀ) 0 0
  set q := (V * Vᵀ) 1 1
  set r := (V * Vᵀ) 0 1
  have h10 : (V * Vᵀ) 1 0 = r := by
    have := congrFun (congrFun hsymm 0) 1
    simpa using this
  have hPeq : V * Vᵀ = !![p, r; r, q] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [p, q, r, h10]
  have e00 : p * p + r * r = p := by
    have h := congrFun (congrFun hidem 0) 0
    rw [hPeq] at h
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have e11 : r * r + q * q = q := by
    have h := congrFun (congrFun hidem 1) 1
    rw [hPeq] at h
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have c01 : (A 0 0 * A 0 0 + A 1 0 * A 1 0) * r + (A 0 0 * A 0 1 + A 1 0 * A 1 1) * q
      = p * (A 0 0 * A 0 1 + A 1 0 * A 1 1) + r * (A 0 1 * A 0 1 + A 1 1 * A 1 1) := by
    have h := congrFun (congrFun hcomm 0) 1
    rw [hPeq] at h
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  refine ⟨p, q, r, by nlinarith [sq_nonneg r], by nlinarith [sq_nonneg r], htr, by nlinarith,
    ?_, ?_⟩
  · rw [truncation_eq_mul_topRightSingularVectors, hPeq]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply]
    linear_combination c01

/-- **The rank-one truncation of a positive `2 × 2` matrix.** If all entries of `A` are
positive, then `T₁(A) = (A v) vᵀ` and `A - T₁(A) = (A w) wᵀ` with `v = (c, s)`, `c, s ≥ 0`,
`c² + s² = 1`, `w = (-s, c)`, and `A v ⊥ A w`. -/
theorem exists_truncation_one_eq_outer {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ i j, 0 < A i j) :
    ∃ c s : ℝ, 0 ≤ c ∧ 0 ≤ s ∧ c ^ 2 + s ^ 2 = 1 ∧
      truncation A 1 = !![(A 0 0 * c + A 0 1 * s) * c, (A 0 0 * c + A 0 1 * s) * s;
        (A 1 0 * c + A 1 1 * s) * c, (A 1 0 * c + A 1 1 * s) * s] ∧
      A - truncation A 1 = !![(A 0 1 * c - A 0 0 * s) * (-s), (A 0 1 * c - A 0 0 * s) * c;
        (A 1 1 * c - A 1 0 * s) * (-s), (A 1 1 * c - A 1 0 * s) * c] ∧
      (A 0 0 * c + A 0 1 * s) * (A 0 1 * c - A 0 0 * s)
        + (A 1 0 * c + A 1 1 * s) * (A 1 1 * c - A 1 0 * s) = 0 := by
  obtain ⟨p, q, r, hp, hq, hpq, hr2, hT, hcomm⟩ := exists_truncation_one_eq_mul A
  have hc : r * ((A 0 0 * A 0 0 + A 1 0 * A 1 0) - (A 0 1 * A 0 1 + A 1 1 * A 1 1))
      = (A 0 0 * A 0 1 + A 1 0 * A 1 1) * (p - q) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using hcomm
  have hγ : 0 < A 0 0 * A 0 1 + A 1 0 * A 1 1 := by
    have := hA 0 0; have := hA 0 1; have := hA 1 0; have := hA 1 1; positivity
  have es : √p * √p = p := Real.mul_self_sqrt hp
  have eq' : √q * √q = q := Real.mul_self_sqrt hq
  -- the projector has a nonnegative off-diagonal entry (optimality of the truncation)
  have hr0 : 0 ≤ r := by
    by_contra hneg
    push Not at hneg
    have hpq' : √p * √q = -r := by
      rw [← Real.sqrt_mul hp, ← hr2, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
    have hPi : vecMulVec ![√p, √q] ![√p, √q] = !![p, -r; -r, q] := by
      ext i j
      fin_cases i <;> fin_cases j
      · simpa [vecMulVec_apply] using es
      · simpa [vecMulVec_apply] using hpq'
      · simpa [vecMulVec_apply, mul_comm] using hpq'
      · simpa [vecMulVec_apply] using eq'
    have hrk : (A * !![p, -r; -r, q]).rank ≤ 1 := by
      rw [← hPi]
      exact (rank_mul_le_right _ _).trans (rank_vecMulVec_le _ _)
    have hle := norm_sub_truncation_le A hrk
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hT, Frobenius.norm_sq_eq_sum, Frobenius.norm_sq_eq_sum] at hsq
    simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one] at hsq
    have h4 : r * (A 0 0 * A 0 1 + A 1 0 * A 1 1) * (p + q)
        = r * (A 0 0 * A 0 1 + A 1 0 * A 1 1) := by rw [hpq, mul_one]
    linarith [mul_neg_of_neg_of_pos hneg hγ]
  have er : √p * √q = r := by
    rw [← Real.sqrt_mul hp, ← hr2, Real.sqrt_sq hr0]
  have hT' : truncation A 1 = A * !![√p * √p, √p * √q; √p * √q, √q * √q] := by
    rw [es, eq', er]; exact hT
  have h1 : √p * √p + √q * √q = 1 := by rw [es, eq', hpq]
  have k00 : A 0 0 * (√p * √p + √q * √q) = A 0 0 := by rw [h1, mul_one]
  have k01 : A 0 1 * (√p * √p + √q * √q) = A 0 1 := by rw [h1, mul_one]
  have k10 : A 1 0 * (√p * √p + √q * √q) = A 1 0 := by rw [h1, mul_one]
  have k11 : A 1 1 * (√p * √p + √q * √q) = A 1 1 := by rw [h1, mul_one]
  refine ⟨√p, √q, Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_, ?_, ?_, ?_⟩
  · rw [Real.sq_sqrt hp, Real.sq_sqrt hq, hpq]
  · rw [hT']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rw [hT']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith [k00, k01, k10, k11]
  · linear_combination (A 0 0 * A 0 1 + A 1 0 * A 1 1) * es
      - (A 0 0 * A 0 1 + A 1 0 * A 1 1) * eq'
      + ((A 0 1 * A 0 1 + A 1 1 * A 1 1) - (A 0 0 * A 0 0 + A 1 0 * A 1 0)) * er - hc


/-- Coordinates of the rank-one truncation of a positive `2 × 2` matrix with `det A ≥ 0`: the
leading part is positive, the removed part has the checkerboard sign pattern, and the leading
right singular vector `(c, s)` satisfies `Aᵀ A (c, s) = ‖A (c, s)‖² (c, s)`. -/
private theorem truncation_one_coords {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ i j, 0 < A i j)
    (hdet : 0 ≤ A 0 0 * A 1 1 - A 0 1 * A 1 0) :
    ∃ c s : ℝ, 0 ≤ c ∧ 0 ≤ s ∧ c ^ 2 + s ^ 2 = 1 ∧
      0 < A 0 0 * c + A 0 1 * s ∧ 0 < A 1 0 * c + A 1 1 * s ∧
      A 0 1 * c - A 0 0 * s ≤ 0 ∧ 0 ≤ A 1 1 * c - A 1 0 * s ∧
      truncation A 1 = !![(A 0 0 * c + A 0 1 * s) * c, (A 0 0 * c + A 0 1 * s) * s;
        (A 1 0 * c + A 1 1 * s) * c, (A 1 0 * c + A 1 1 * s) * s] ∧
      A - truncation A 1 = !![(A 0 1 * c - A 0 0 * s) * (-s), (A 0 1 * c - A 0 0 * s) * c;
        (A 1 1 * c - A 1 0 * s) * (-s), (A 1 1 * c - A 1 0 * s) * c] ∧
      (A 0 0 * c + A 0 1 * s) * (A 0 1 * c - A 0 0 * s)
        + (A 1 0 * c + A 1 1 * s) * (A 1 1 * c - A 1 0 * s) = 0 := by
  obtain ⟨c, s, hc, hs, hcs, hT, hR, horth⟩ := exists_truncation_one_eq_outer hA
  have hcs' : 0 < c ∨ 0 < s := by
    by_contra h
    push Not at h
    have h1 : c = 0 := le_antisymm h.1 hc
    have h2 : s = 0 := le_antisymm h.2 hs
    rw [h1, h2] at hcs
    norm_num at hcs
  have hx₀ : 0 < A 0 0 * c + A 0 1 * s := by
    rcases hcs' with h | h
    · linarith [mul_pos (hA 0 0) h, mul_nonneg (hA 0 1).le hs]
    · linarith [mul_pos (hA 0 1) h, mul_nonneg (hA 0 0).le hc]
  have hx₁ : 0 < A 1 0 * c + A 1 1 * s := by
    rcases hcs' with h | h
    · linarith [mul_pos (hA 1 0) h, mul_nonneg (hA 1 1).le hs]
    · linarith [mul_pos (hA 1 1) h, mul_nonneg (hA 1 0).le hc]
  have hd : (A 0 0 * c + A 0 1 * s) * (A 1 1 * c - A 1 0 * s)
      - (A 1 0 * c + A 1 1 * s) * (A 0 1 * c - A 0 0 * s)
      = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    linear_combination (A 0 0 * A 1 1 - A 0 1 * A 1 0) * hcs
  have hpos : 0 < (A 0 0 * c + A 0 1 * s) ^ 2 + (A 1 0 * c + A 1 1 * s) ^ 2 := by positivity
  have hy₁ : 0 ≤ A 1 1 * c - A 1 0 * s := by
    have e : (A 1 1 * c - A 1 0 * s) * ((A 0 0 * c + A 0 1 * s) ^ 2
        + (A 1 0 * c + A 1 1 * s) ^ 2) = (A 0 0 * c + A 0 1 * s)
          * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
      linear_combination (A 0 0 * c + A 0 1 * s) * hd + (A 1 0 * c + A 1 1 * s) * horth
    by_contra h
    push Not at h
    linarith [mul_neg_of_neg_of_pos h hpos, mul_nonneg hx₀.le hdet]
  have hy₀ : A 0 1 * c - A 0 0 * s ≤ 0 := by
    have e : (A 0 1 * c - A 0 0 * s) * ((A 0 0 * c + A 0 1 * s) ^ 2
        + (A 1 0 * c + A 1 1 * s) ^ 2) = -(A 1 0 * c + A 1 1 * s)
          * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
      linear_combination (A 0 0 * c + A 0 1 * s) * horth - (A 1 0 * c + A 1 1 * s) * hd
    by_contra h
    push Not at h
    linarith [mul_pos h hpos, mul_nonneg hx₁.le hdet]
  exact ⟨c, s, hc, hs, hcs, hx₀, hx₁, hy₀, hy₁, hT, hR, horth⟩

/-- `dist(A, M_{≤ 1})` is the norm of the removed part of the rank-one truncation. -/
private theorem distLR_one_eq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    distLR 1 A = ‖A - truncation A 1‖ := by
  rw [← WeylSingular.tailNorm_eq_norm_sub_truncation, WeylSingular.tailNorm_eq_infDist]
  rfl

/-- **The second singular value is monotone in the checkerboard order.** Let `A` be a positive
`2 × 2` matrix with `det A ≥ 0`, and let `B` have nonnegative off-diagonal entries, with
`B₀₀ ≥ A₀₀`, `B₁₁ ≥ A₁₁`, `B₀₁ ≤ A₀₁`, `B₁₀ ≤ A₁₀`. Then
`dist(A, M_{≤ 1}) ≤ dist(B, M_{≤ 1})`, i.e. `σ₂(A) ≤ σ₂(B)`. -/
theorem distLR_one_le_of_checkerboard {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 < A i j) (hdet : 0 ≤ A 0 0 * A 1 1 - A 0 1 * A 1 0) (h00 : A 0 0 ≤ B 0 0)
    (h01 : B 0 1 ≤ A 0 1) (h10 : B 1 0 ≤ A 1 0) (h11 : A 1 1 ≤ B 1 1) (hB01 : 0 ≤ B 0 1)
    (hB10 : 0 ≤ B 1 0) : distLR 1 A ≤ distLR 1 B := by
  obtain ⟨c, s, hc, hs, hcs, hx₀, hx₁, hy₀, hy₁, hT, hR, horth⟩ := truncation_one_coords hA hdet
  set x₀ := A 0 0 * c + A 0 1 * s with ex₀
  set x₁ := A 1 0 * c + A 1 1 * s with ex₁
  set y₀ := A 0 1 * c - A 0 0 * s with ey₀
  set y₁ := A 1 1 * c - A 1 0 * s with ey₁
  have ht0 : 0 ≤ distLR 1 A := distLR_nonneg
  have ht2 : distLR 1 A ^ 2 = y₀ ^ 2 + y₁ ^ 2 := by
    rw [distLR_one_eq, hR, Frobenius.norm_sq_eq_sum]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    linear_combination (y₀ ^ 2 + y₁ ^ 2) * hcs
  set t := distLR 1 A with et
  set σ := √(x₀ ^ 2 + x₁ ^ 2) with eσ
  have hσ2 : σ ^ 2 = x₀ ^ 2 + x₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hσ0 : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hsum : σ ^ 2 + t ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 := by
    rw [hσ2, ht2, ex₀, ex₁, ey₀, ey₁]
    linear_combination (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) * hcs
  have hd : x₀ * y₁ - x₁ * y₀ = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    rw [ex₀, ex₁, ey₀, ey₁]
    linear_combination (A 0 0 * A 1 1 - A 0 1 * A 1 0) * hcs
  have hprod : σ * t = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    have e : (σ * t) ^ 2 = (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 := by
      rw [mul_pow, hσ2, ht2, ← hd]
      linear_combination (x₀ * y₀ + x₁ * y₁) * horth
    exact (pow_left_inj₀ (mul_nonneg hσ0.le ht0) hdet two_ne_zero).1 e
  -- optimality of the truncation against `A e₀ e₀ᵀ` and `A e₁ e₁ᵀ`
  have hopt : ∀ u : Fin 2 → ℝ, t ^ 2 ≤ ‖A - A * vecMulVec u u‖ ^ 2 := by
    intro u
    have hrk : (A * vecMulVec u u).rank ≤ 1 :=
      (rank_mul_le_right _ _).trans (rank_vecMulVec_le _ _)
    rw [et, distLR_one_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_truncation_le A hrk) 2
  have hopt0 : t ^ 2 ≤ A 0 1 ^ 2 + A 1 1 ^ 2 := by
    have := hopt ![1, 0]
    rw [Frobenius.norm_sq_eq_sum] at this
    simpa [Fin.sum_univ_two, Matrix.mul_apply, vecMulVec_apply] using this
  have hopt1 : t ^ 2 ≤ A 0 0 ^ 2 + A 1 0 ^ 2 := by
    have := hopt ![0, 1]
    rw [Frobenius.norm_sq_eq_sum] at this
    simpa [Fin.sum_univ_two, Matrix.mul_apply, vecMulVec_apply] using this
  have hA00 := hA 0 0
  have hA01 := hA 0 1
  have hA10 := hA 1 0
  have hA11 := hA 1 1
  have hσa : A 0 0 ≤ σ := by
    refine (pow_le_pow_iff_left₀ hA00.le hσ0.le two_ne_zero).1 ?_
    linarith [sq_nonneg (A 1 0)]
  have hσf : A 1 1 ≤ σ := by
    refine (pow_le_pow_iff_left₀ hA11.le hσ0.le two_ne_zero).1 ?_
    linarith [sq_nonneg (A 0 1)]
  have hbe : 0 ≤ A 0 1 * A 1 0 := by positivity
  have hta : t ≤ A 0 0 := by
    refine le_of_mul_le_mul_left ?_ hσ0
    linarith [mul_le_mul_of_nonneg_left hσf hA00.le]
  have htf : t ≤ A 1 1 := by
    refine le_of_mul_le_mul_left ?_ hσ0
    linarith [mul_le_mul_of_nonneg_right hσa hA11.le]
  have hsa : t * A 0 0 ≤ σ * A 1 1 := by
    refine le_of_mul_le_mul_left ?_ hσ0
    have : A 0 0 ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hA00.le hσa 2
    have e : σ * (t * A 0 0) = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * A 0 0 := by
      rw [← hprod]; ring
    linarith [mul_le_mul_of_nonneg_right this hA11.le, mul_nonneg hA00.le hbe]
  have hsf : t * A 1 1 ≤ σ * A 0 0 := by
    refine le_of_mul_le_mul_left ?_ hσ0
    have : A 1 1 ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hA11.le hσf 2
    have e : σ * (t * A 1 1) = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * A 1 1 := by
      rw [← hprod]; ring
    linarith [mul_le_mul_of_nonneg_right this hA00.le, mul_nonneg hA11.le hbe]
  have hq := quartic_nonneg hA00.le hA01.le hA10.le hA11.le (sub_nonneg.2 h00) (sub_nonneg.2 h01)
    (sub_nonneg.2 h10) (sub_nonneg.2 h11) (by linarith) (by linarith) hσ0.le ht0 hprod
    (by linarith [hsum]) hta htf hsa hsf
  rw [show A 0 0 + (B 0 0 - A 0 0) = B 0 0 by ring, show A 0 1 - (A 0 1 - B 0 1) = B 0 1 by ring,
    show A 1 0 - (A 1 0 - B 1 0) = B 1 0 by ring, show A 1 1 + (B 1 1 - A 1 1) = B 1 1 by ring]
    at hq
  refine le_distLR_of_le_mulVec (r := 1) (by simp) ht0 fun x => ?_
  simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  have hp' : 0 ≤ B 0 0 ^ 2 + B 1 0 ^ 2 - t ^ 2 := by
    linarith [pow_le_pow_left₀ ht0 (hta.trans h00) 2, sq_nonneg (B 1 0)]
  have hq' : 0 ≤ B 0 1 ^ 2 + B 1 1 ^ 2 - t ^ 2 := by
    linarith [pow_le_pow_left₀ ht0 (htf.trans h11) 2, sq_nonneg (B 0 1)]
  have hr' : (B 0 0 * B 0 1 + B 1 0 * B 1 1) ^ 2
      ≤ (B 0 0 ^ 2 + B 1 0 ^ 2 - t ^ 2) * (B 0 1 ^ 2 + B 1 1 ^ 2 - t ^ 2) := by
    linarith [hq]
  have := quad_nonneg (x := x 0) (y := x 1) hp' hq' hr'
  linarith [this]

/-! ### The truncated run with rank-one forcing -/

/-- One backward Euler step of the Sylvester equation with diagonal operators and forcing
`h g kᵀ`, entrywise. -/
private theorem step_apply {lam mu g k : Fin 2 → ℝ} {h : ℝ} {Z Z' : Matrix (Fin 2) (Fin 2) ℝ}
    (hZ : Z' + h • (diagonal lam * Z' + Z' * diagonal mu) = Z + h • vecMulVec g k)
    (i j : Fin 2) : (1 + h * (lam i + mu j)) * Z' i j = Z i j + h * (g i * k j) := by
  have := congrFun (congrFun hZ i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    vecMulVec_apply, smul_eq_mul] at this
  linear_combination this

/-- The Frobenius norm is monotone on entrywise nonnegative matrices. -/
private theorem norm_le_norm_of_le {M A : Matrix (Fin 2) (Fin 2) ℝ} (h0 : ∀ i j, 0 ≤ M i j)
    (h : ∀ i j, M i j ≤ A i j) : ‖M‖ ≤ ‖A‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [Frobenius.norm_sq_eq_sum, Frobenius.norm_sq_eq_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact pow_le_pow_left₀ (h0 i j) (h i j) 2

/-- **Rank-one forcing from a zero start: the truncated run never exceeds the tolerance rank of
the untruncated run (`2 × 2`).** Let `P = diag(λ)`, `Q = diag(μ)` with `λ₀ ≤ λ₁`, `μ₀ ≤ μ₁` and
`1 + h (λ₀ + μ₀) > 0`, and let the forcing be `F = g kᵀ` with positive vectors `g`, `k`. Let
`X_j` be the backward Euler run and `Y_j` the run of the plain scheme that truncates every step
at the tolerance rank, both from zero. Then `rank Y_j ≤ rank_θ(X_j)` for every step, with the
full tolerance. The proof keeps every `Ŷ_j` positive with `det Ŷ_j ≥ 0` (its entries divided by
those of `h F` are decreasing in both indices and supermodular), so that every removed part has
the checkerboard sign pattern and `X_j - Ŷ_j` stays in that cone; there `σ₂` is monotone
(`distLR_one_le_of_checkerboard`). -/
theorem rank_le_epsRank_of_rankOne_run {lam mu g k : Fin 2 → ℝ} {h θ : ℝ} {N : ℕ}
    {X Yh Y : ℕ → Matrix (Fin 2) (Fin 2) ℝ} (hh : 0 < h) (hθ : 0 ≤ θ)
    (hD : 0 < 1 + h * (lam 0 + mu 0)) (hlam : lam 0 ≤ lam 1) (hmu : mu 0 ≤ mu 1)
    (hg : ∀ i, 0 < g i) (hk : ∀ i, 0 < k i) (hX0 : X 0 = 0) (hY0 : Y 0 = 0)
    (hX : ∀ j < N, X (j + 1) + h • (diagonal lam * X (j + 1) + X (j + 1) * diagonal mu)
      = X j + h • vecMulVec g k)
    (hYh : ∀ j < N, Yh (j + 1) + h • (diagonal lam * Yh (j + 1) + Yh (j + 1) * diagonal mu)
      = Y j + h • vecMulVec g k)
    (hY : ∀ j < N, Y (j + 1) = truncation (Yh (j + 1)) (epsRank θ (Yh (j + 1)))) :
    ∀ j ≤ N, (Y j).rank ≤ epsRank θ (X j) := by
  set D : Fin 2 → Fin 2 → ℝ := fun i l => 1 + h * (lam i + mu l) with hDdef
  set f : Fin 2 → Fin 2 → ℝ := fun i l => h * (g i * k l) with hfdef
  have hl := mul_le_mul_of_nonneg_left hlam hh.le
  have hm := mul_le_mul_of_nonneg_left hmu hh.le
  have hD01 : D 0 0 ≤ D 0 1 := by simp only [hDdef]; linarith
  have hD10 : D 0 0 ≤ D 1 0 := by simp only [hDdef]; linarith
  have hD11a : D 0 1 ≤ D 1 1 := by simp only [hDdef]; linarith
  have hD11b : D 1 0 ≤ D 1 1 := by simp only [hDdef]; linarith
  have hDpos : ∀ i l, 0 < D i l := by
    intro i l
    fin_cases i <;> fin_cases l
    · exact hD
    · exact hD.trans_le hD01
    · exact hD.trans_le hD10
    · exact hD.trans_le (hD01.trans hD11a)
  have hfpos : ∀ i l, 0 < f i l := fun i l => mul_pos hh (mul_pos (hg i) (hk l))
  have hC : Cone (1 / D 0 0) (1 / D 0 1) (1 / D 1 0) (1 / D 1 1) :=
    cone_inv (D₀₀ := D 0 0) (D₀₁ := D 0 1) (D₁₀ := D 1 0) (D₁₁ := D 1 1) hD hD01 hD10 hD11a
      hD11b (by simp only [hDdef]; ring)
  have hsX : ∀ j < N, ∀ i l, X (j + 1) i l = (X j i l + f i l) / D i l := by
    intro j hj i l
    rw [eq_div_iff (hDpos i l).ne']
    have := step_apply (hX j hj) i l
    simp only [hDdef, hfdef]
    linarith
  have hsY : ∀ j < N, ∀ i l, Yh (j + 1) i l = (Y j i l + f i l) / D i l := by
    intro j hj i l
    rw [eq_div_iff (hDpos i l).ne']
    have := step_apply (hYh j hj) i l
    simp only [hDdef, hfdef]
    linarith
  set M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i l => f i l / D i l with hM₁
  have hM₁e : ∀ i l, M₁ i l = f i l / D i l := fun i l => rfl
  have hM₁0 : ∀ i l, 0 ≤ M₁ i l := fun i l => by
    rw [hM₁e]; exact (div_pos (hfpos i l) (hDpos i l)).le
  have hXnn : ∀ j ≤ N, ∀ i l, 0 ≤ X j i l := by
    intro j
    induction j with
    | zero => intro _ i l; simp [hX0]
    | succ j ih =>
      intro hj i l
      rw [hsX j hj]
      exact div_nonneg (add_nonneg (ih (by omega) i l) (hfpos i l).le) (hDpos i l).le
  have hXM : ∀ j < N, ∀ i l, M₁ i l ≤ X (j + 1) i l := by
    intro j hj i l
    rw [hM₁e, hsX j hj]
    exact div_le_div_of_nonneg_right (by linarith [hXnn j hj.le i l]) (hDpos i l).le
  by_cases hsmall : ‖M₁‖ ≤ θ
  · have hzero : ∀ j ≤ N, Y j = 0 := by
      intro j
      induction j with
      | zero => intro _; exact hY0
      | succ j ih =>
        intro hj
        have hYh1 : Yh (j + 1) = M₁ := by
          ext i l
          rw [hsY j hj, ih (by omega), hM₁e]
          simp
        rw [hY j hj, hYh1, (epsRank_eq_zero_iff hθ).2 hsmall, truncation_zero]
    intro j hj
    rw [hzero j hj, Matrix.rank_zero]
    exact Nat.zero_le _
  push Not at hsmall
  -- the invariant of the truncated run
  have key : ∀ j ≤ N, ((∀ i l, 0 ≤ Y j i l) ∧
      Cone (Y j 0 0 / f 0 0) (Y j 0 1 / f 0 1) (Y j 1 0 / f 1 0) (Y j 1 1 / f 1 1) ∧
      Y j 0 0 ≤ X j 0 0 ∧ X j 0 1 ≤ Y j 0 1 ∧ X j 1 0 ≤ Y j 1 0 ∧ Y j 1 1 ≤ X j 1 1) ∧
      (Y j).rank ≤ epsRank θ (X j) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨⟨fun i l => by simp [hY0], ?_, ?_, ?_, ?_, ?_⟩, by simp [hY0]⟩ <;>
        simp [hY0, hX0, Cone]
    | succ j ih =>
      intro hj
      have hjN : j < N := hj
      obtain ⟨⟨hY0', hV, hK00, hK01, hK10, hK11⟩, -⟩ := ih (by omega)
      obtain ⟨A, hA⟩ : ∃ A, A = Yh (j + 1) := ⟨_, rfl⟩
      have hAe : ∀ i l, A i l = (Y j i l + f i l) / D i l := fun i l => by
        rw [hA]; exact hsY j hjN i l
      have hYj : Y (j + 1) = truncation A (epsRank θ A) := by rw [hA]; exact hY j hjN
      have hApos : ∀ i l, 0 < A i l := fun i l => by
        rw [hAe]; exact div_pos (by linarith [hY0' i l, hfpos i l]) (hDpos i l)
      have hAM : ∀ i l, M₁ i l ≤ A i l := fun i l => by
        rw [hM₁e, hAe]; exact div_le_div_of_nonneg_right (by linarith [hY0' i l]) (hDpos i l).le
      have hWe : ∀ i l, A i l / f i l = (Y j i l / f i l + 1) * (1 / D i l) := fun i l => by
        rw [hAe]; field_simp [(hfpos i l).ne', (hDpos i l).ne']
      have hW : Cone (A 0 0 / f 0 0) (A 0 1 / f 0 1) (A 1 0 / f 1 0) (A 1 1 / f 1 1) := by
        rw [hWe, hWe, hWe, hWe]
        exact cone_mul (cone_add_one hV) hC
      obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := hW
      have hff : f 0 1 * f 1 0 = f 0 0 * f 1 1 := by simp only [hfdef]; ring
      have hdet : 0 ≤ A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
        have e1 : A 0 1 * A 1 0 = (f 0 0 * f 1 1) * ((A 0 1 / f 0 1) * (A 1 0 / f 1 0)) := by
          rw [← hff]; field_simp [(hfpos 0 1).ne', (hfpos 1 0).ne']
        have e2 : A 0 0 * A 1 1 = (f 0 0 * f 1 1) * ((A 0 0 / f 0 0) * (A 1 1 / f 1 1)) := by
          field_simp [(hfpos 0 0).ne', (hfpos 1 1).ne']
        rw [e1, e2, sub_nonneg]
        exact mul_le_mul_of_nonneg_left w7 (mul_pos (hfpos 0 0) (hfpos 1 1)).le
      -- `X_{j+1} - Ŷ_{j+1}` has the checkerboard sign pattern
      have hKA00 : A 0 0 ≤ X (j + 1) 0 0 := by
        rw [hAe, hsX j hjN]; exact div_le_div_of_nonneg_right (by linarith) (hDpos 0 0).le
      have hKA11 : A 1 1 ≤ X (j + 1) 1 1 := by
        rw [hAe, hsX j hjN]; exact div_le_div_of_nonneg_right (by linarith) (hDpos 1 1).le
      have hKA01 : X (j + 1) 0 1 ≤ A 0 1 := by
        rw [hAe, hsX j hjN]; exact div_le_div_of_nonneg_right (by linarith) (hDpos 0 1).le
      have hKA10 : X (j + 1) 1 0 ≤ A 1 0 := by
        rw [hAe, hsX j hjN]; exact div_le_div_of_nonneg_right (by linarith) (hDpos 1 0).le
      have hnA : θ < ‖A‖ := hsmall.trans_le (norm_le_norm_of_le hM₁0 hAM)
      have hnX : θ < ‖X (j + 1)‖ := hsmall.trans_le (norm_le_norm_of_le hM₁0 (hXM j hjN))
      have hr1 : epsRank θ A ≠ 0 := fun h0 => absurd ((epsRank_eq_zero_iff hθ).1 h0) (not_le.2 hnA)
      have hrX : epsRank θ (X (j + 1)) ≠ 0 :=
        fun h0 => absurd ((epsRank_eq_zero_iff hθ).1 h0) (not_le.2 hnX)
      have hr2 : epsRank θ A ≤ 2 :=
        (epsRank_le_rank hθ).trans ((rank_le_card_width A).trans (by simp))
      have hrank : (Y (j + 1)).rank = epsRank θ A := by
        rw [hYj]; exact DynamicRecompression.rank_truncation_epsRank hθ A
      rcases (show epsRank θ A = 1 ∨ epsRank θ A = 2 by omega) with h1 | h2
      · -- truncation to rank one
        obtain ⟨c, s, hc, hs, hcs, hx₀, hx₁, hy₀, hy₁, hT, hR, horth⟩ :=
          truncation_one_coords hApos hdet
        have hYT : Y (j + 1) = truncation A 1 := by rw [hYj, h1]
        have hTe : ∀ i l, Y (j + 1) i l = (A i 0 * c + A i 1 * s) * ![c, s] l := by
          intro i l
          rw [hYT, hT]
          fin_cases i <;> fin_cases l <;> simp
        have hRe : ∀ i l, A i l - Y (j + 1) i l = (A i 1 * c - A i 0 * s) * ![-s, c] l := by
          intro i l
          have := congrFun (congrFun hR i) l
          rw [hYT]
          fin_cases i <;> fin_cases l <;> simpa using this
        -- the leading right singular vector is an eigenvector of `Aᵀ A`
        have ev0 : A 0 0 * (A 0 0 * c + A 0 1 * s) + A 1 0 * (A 1 0 * c + A 1 1 * s)
            = c * ((A 0 0 * c + A 0 1 * s) ^ 2 + (A 1 0 * c + A 1 1 * s) ^ 2) := by
          linear_combination (-(A 0 0 * (A 0 0 * c + A 0 1 * s)
            + A 1 0 * (A 1 0 * c + A 1 1 * s))) * hcs - s * horth
        have ev1 : A 0 1 * (A 0 0 * c + A 0 1 * s) + A 1 1 * (A 1 0 * c + A 1 1 * s)
            = s * ((A 0 0 * c + A 0 1 * s) ^ 2 + (A 1 0 * c + A 1 1 * s) ^ 2) := by
          linear_combination (-(A 0 1 * (A 0 0 * c + A 0 1 * s)
            + A 1 1 * (A 1 0 * c + A 1 1 * s))) * hcs + c * horth
        -- monotonicity of the normalised entries of `A`
        have hg0 := hg 0
        have hg1 := hg 1
        have hk0 := hk 0
        have hk1 := hk 1
        have m10 : A 1 0 * g 0 ≤ A 0 0 * g 1 := by
          have := w5
          rw [div_le_div_iff₀ (hfpos 1 0) (hfpos 0 0)] at this
          simp only [hfdef] at this
          exact le_of_mul_le_mul_right (by linarith) (mul_pos hh hk0)
        have m11 : A 1 1 * g 0 ≤ A 0 1 * g 1 := by
          have := w2
          rw [div_le_div_iff₀ (hfpos 1 1) (hfpos 0 1)] at this
          simp only [hfdef] at this
          exact le_of_mul_le_mul_right (by linarith) (mul_pos hh hk1)
        have m01 : A 0 1 * k 0 ≤ A 0 0 * k 1 := by
          have := w4
          rw [div_le_div_iff₀ (hfpos 0 1) (hfpos 0 0)] at this
          simp only [hfdef] at this
          exact le_of_mul_le_mul_right (by linarith) (mul_pos hh hg0)
        have m11' : A 1 1 * k 0 ≤ A 1 0 * k 1 := by
          have := w3
          rw [div_le_div_iff₀ (hfpos 1 1) (hfpos 1 0)] at this
          simp only [hfdef] at this
          exact le_of_mul_le_mul_right (by linarith) (mul_pos hh hg1)
        have hp : (A 1 0 * c + A 1 1 * s) / g 1 ≤ (A 0 0 * c + A 0 1 * s) / g 0 := by
          rw [div_le_div_iff₀ hg1 hg0]
          linarith [mul_le_mul_of_nonneg_right m10 hc, mul_le_mul_of_nonneg_right m11 hs]
        have hq : s / (h * k 1) ≤ c / (h * k 0) := by
          rw [div_le_div_iff₀ (mul_pos hh hk1) (mul_pos hh hk0)]
          have hn : 0 < (A 0 0 * c + A 0 1 * s) ^ 2 + (A 1 0 * c + A 1 1 * s) ^ 2 := by
            positivity
          have ekey : ((A 0 0 * c + A 0 1 * s) ^ 2 + (A 1 0 * c + A 1 1 * s) ^ 2) * (c * k 1)
              - ((A 0 0 * c + A 0 1 * s) ^ 2 + (A 1 0 * c + A 1 1 * s) ^ 2) * (s * k 0)
              = (A 0 0 * c + A 0 1 * s) * (A 0 0 * k 1 - A 0 1 * k 0)
                + (A 1 0 * c + A 1 1 * s) * (A 1 0 * k 1 - A 1 1 * k 0) := by
            linear_combination (-k 1) * ev0 + k 0 * ev1
          have : s * k 0 ≤ c * k 1 := by
            refine le_of_mul_le_mul_left ?_ hn
            linarith [mul_le_mul_of_nonneg_left m01 hx₀.le,
              mul_le_mul_of_nonneg_left m11' hx₁.le]
          linarith [mul_le_mul_of_nonneg_left this hh.le]
        have hout := cone_outer (div_pos hx₁ hg1).le hp (div_nonneg hs (mul_pos hh hk1).le) hq
        have hTf : ∀ i l, Y (j + 1) i l / f i l
            = (A i 0 * c + A i 1 * s) / g i * (![c, s] l / (h * k l)) := by
          intro i l
          rw [hTe]
          simp only [hfdef]
          rw [div_mul_div_comm]
          ring
        refine ⟨⟨fun i l => ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hTe]
          fin_cases i <;> fin_cases l <;> simp <;>
            linarith [mul_nonneg hx₀.le hc, mul_nonneg hx₀.le hs, mul_nonneg hx₁.le hc,
              mul_nonneg hx₁.le hs]
        · rw [hTf, hTf, hTf, hTf]
          simpa using hout
        · have := hRe 0 0
          simp only [Matrix.cons_val_zero] at this
          linarith [mul_nonneg (neg_nonneg.2 hy₀) hs]
        · have := hRe 0 1
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
          linarith [mul_nonneg (neg_nonneg.2 hy₀) hc]
        · have := hRe 1 0
          simp only [Matrix.cons_val_zero] at this
          linarith [mul_nonneg hy₁ hs]
        · have := hRe 1 1
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
          linarith [mul_nonneg hy₁ hc]
        · rw [hrank, h1]
          exact Nat.one_le_iff_ne_zero.2 hrX
      · -- no truncation
        have hYA : Y (j + 1) = A := by
          rw [hYj, h2]
          exact truncation_eq_self ((rank_le_card_width A).trans (by simp))
        refine ⟨⟨fun i l => by rw [hYA]; exact (hApos i l).le, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hYA]; exact ⟨w1, w2, w3, w4, w5, w6, w7⟩
        · rw [hYA]; exact hKA00
        · rw [hYA]; exact hKA01
        · rw [hYA]; exact hKA10
        · rw [hYA]; exact hKA11
        · rw [hrank, h2]
          have hlt : θ < distLR 1 A := lt_distLR_of_lt_epsRank (by omega)
          have hmono := distLR_one_le_of_checkerboard hApos hdet hKA00 hKA01 hKA10 hKA11
            (hXnn (j + 1) hj 0 1) (hXnn (j + 1) hj 1 0)
          by_contra hcon
          push Not at hcon
          have := (epsRank_le_iff hθ).1 (show epsRank θ (X (j + 1)) ≤ 1 by omega)
          linarith
  exact fun j hj => (key j hj).2

end LeanDLRA.PlainRankOneForcing

/-! ### Examples -/

namespace LeanDLRA.PlainRankOneForcingExample

open LeanDLRA.EckartYoung LeanDLRA.PlainRankOneForcing

/-- The backward Euler step of the example: `P = Q = diag(0, 1)`, `h = 1`, `F = g gᵀ` with
`g = (3, 1)`, solved entrywise. -/
noncomputable def exStep (Z : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i l => (Z i l + ![3, 1] i * ![3, 1] l) / (1 + (![0, 1] i + ![0, 1] l))

/-- The untruncated run of the example. -/
noncomputable def exX : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 0
  | j + 1 => exStep (exX j)

/-- The truncated run of the example at the tolerance `θ = 1/10`. -/
noncomputable def exY : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 0
  | j + 1 => truncation (exStep (exY j)) (epsRank (1 / 10) (exStep (exY j)))

/-- The untruncated steps of the truncated run of the example. -/
noncomputable def exYh : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 0
  | j + 1 => exStep (exY j)

theorem exStep_sylvester (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    exStep Z + (1 : ℝ) • (diagonal ![0, 1] * exStep Z + exStep Z * diagonal ![0, 1])
      = Z + (1 : ℝ) • vecMulVec ![3, 1] ![3, 1] := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [exStep, Matrix.diagonal_mul, Matrix.mul_diagonal] <;> ring

/-- The run of the example at `θ = 1/10`. The step `X₁ = [[9, 3/2], [3/2, 1/3]]` has the
singular values `≈ 9.25` and `≈ 0.081`, so `X₁` is truncated to rank one; the later steps keep
rank two (`σ₂(Ŷ₂) ≈ 0.133 > 1/10`), so both the rank-one and the rank-two case of the theorem
occur. The theorem bounds the ranks of every step. -/
example (N : ℕ) : ∀ j ≤ N, (exY j).rank ≤ epsRank (1 / 10) (exX j) :=
  rank_le_epsRank_of_rankOne_run (lam := ![0, 1]) (mu := ![0, 1]) (g := ![3, 1])
    (k := ![3, 1]) (h := 1) (θ := 1 / 10) (Yh := exYh) one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) rfl rfl (fun j _ => exStep_sylvester _)
    (fun j _ => exStep_sylvester _) (fun j _ => rfl)

/-- `exists_truncation_one_eq_outer` for the positive matrix `[[2, 1], [1, 2]]`: the
orthogonality of the kept and the removed part gives `4 c² - 4 s² = 0`, so `c = s = 1/√2`, and
the truncation formula gives the rank-one truncation `[[3/2, 3/2], [3/2, 3/2]]`. -/
example : truncation (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) 1
    = !![3 / 2, 3 / 2; 3 / 2, 3 / 2] := by
  obtain ⟨c, s, hc, hs, hcs, htr, -, horth⟩ := exists_truncation_one_eq_outer
    (A := (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ))
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at horth
  have hsc : s = c := by
    have h4 : (c - s) * (c + s) = 0 := by linear_combination horth / 4
    rcases mul_eq_zero.1 h4 with h | h <;> linarith
  have h2 : c ^ 2 = 1 / 2 := by rw [hsc] at hcs; linarith
  rw [htr, hsc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linear_combination 3 * h2

/-- `distLR_one_le_of_checkerboard` for `A = [[2, 1], [1, 2]]` (`σ₂ = 1`) and
`B = [[3, 0], [1, 3]]` (`σ₂ ≈ 2.54`). -/
example : distLR 1 (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ)
    ≤ distLR 1 (!![3, 0; 1, 3] : Matrix (Fin 2) (Fin 2) ℝ) :=
  distLR_one_le_of_checkerboard (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end LeanDLRA.PlainRankOneForcingExample
