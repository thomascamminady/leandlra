import LeanDLRA.Research.RowPairStateGrowth
import LeanDLRA.Classical.WeylSingular

/-!
# Antipodal collisions of the state map on matrices with columns in a plane: two data, one state

`LeanDLRA/Research/RowPairStateGrowth.lean` constructs, for a method on pairs of rows that
satisfies the antipodal hypothesis (BU), two polygonal data near the pairs of rank one with the
same state. This file transports the statement to real `m × n` matrices with the Frobenius norm.
For two orthonormal vectors `u₁`, `u₂` of `ℝᵐ` the map `(x, y) ↦ u₁ xᵀ + u₂ yᵀ` is a linear
isometry from the pairs of rows onto the matrices whose columns lie in the plane of `u₁` and
`u₂`; for `m = 2` these are all matrices, for `u₁ = e₁`, `u₂ = e₂` the matrices whose rows
after the second vanish.

* `exists_runs_twoRow`: let `Ψ : S → Matrix (Fin m) (Fin n) ℝ → S` be a method (`Ψ Y Δ` is the
  state after the data moved along a segment by `Δ`) such that every state `Y` fails to separate
  some increment `Z = u₁ xᵀ + u₂ yᵀ` with `‖Z‖ = η` from `-Z`. Then for `0 < η < ε`, `η ≤ 1/8`,
  every start `u₁ vᵀ` with a unit vector `v` and every `J` there are `k ≤ J` and two polygonal
  data from the start with the same states at all nodes such that every point of every segment
  is within `ε` of a matrix `R` of rank at most one with `7/8 ≤ ‖R‖ ≤ 9/8`, each path has
  length at most `119 √k`, and the ends are at distance at least `min (2 η √J) (1/4 - 2 η)`.
  For `η = 1/8` or `J = 0` this bound is not positive and the statement is empty.
* `singularValues_of_rank_le_one_of_norm_sub_le`: a matrix within `ε` of a matrix `R` of rank
  at most one has second singular value at most `ε` and first singular value within `ε` of
  `‖R‖`.
* `exists_runs_twoRow_singularValues`: the same with the conclusion for the singular values
  of every point of every segment, `σ₂ ≤ ε` and `7/8 - ε ≤ σ₁ ≤ 9/8 + ε`, for `n ≥ 2`.
* `exists_runs_fin_two`: the case of all matrices with two rows.

Every matrix of rank one with Frobenius norm `1` is `u₁ vᵀ` with unit vectors `u₁`, `v`, and
for `m ≥ 2` there is a unit vector `u₂` orthogonal to `u₁`; so the statement applies to every
start of rank one and norm `1` (the choice of `u₂` is left to the user). The output of the
method, a function of the common state, has error at least `min (η √J) (1/8 - η)` on one of the
two data: with the bound `Λ = 119 √J` for the length an error of at least `η Λ / 119` as long
as this is at most `1/8 - η` (by the triangle inequality; this consequence is not stated as a
theorem).

The hypothesis on `Ψ` is an assumption. It follows from the Borsuk–Ulam theorem when the states
inject continuously into `ℝ^(2n-1)` and `Z ↦ Ψ Y Z` is continuous on the sphere of radius `η`
of the `2n`-dimensional space of the matrices `u₁ xᵀ + u₂ yᵀ`; this is not proved here.
-/

open Real Set Matrix
open scoped LeanDLRA.Frobenius

namespace LeanDLRA.TwoRowStateMatrix

variable {S : Type*} {m n : ℕ}

/-- The matrix `u₁ xᵀ + u₂ yᵀ` of a pair of rows `(x, y)`. -/
private def emb (u₁ u₂ : Fin m → ℝ)
    (P : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin m) (Fin n) ℝ :=
  vecMulVec u₁ (WithLp.ofLp P.fst) + vecMulVec u₂ (WithLp.ofLp P.snd)

private theorem emb_apply (u₁ u₂ : Fin m → ℝ)
    (P : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (i : Fin m)
    (j : Fin n) : emb u₁ u₂ P i j = u₁ i * P.fst j + u₂ i * P.snd j := rfl

private theorem emb_sub (u₁ u₂ : Fin m → ℝ)
    (P Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    emb u₁ u₂ (P - Q) = emb u₁ u₂ P - emb u₁ u₂ Q := by
  ext i j
  simp only [emb_apply, Matrix.sub_apply, WithLp.sub_fst, WithLp.sub_snd, PiLp.sub_apply]
  ring

private theorem emb_add_smul (u₁ u₂ : Fin m → ℝ)
    (P Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    emb u₁ u₂ (P + t • Q) = emb u₁ u₂ P + t • emb u₁ u₂ Q := by
  ext i j
  simp only [emb_apply, Matrix.add_apply, Matrix.smul_apply, WithLp.add_fst, WithLp.add_snd,
    WithLp.smul_fst, WithLp.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem emb_neg (u₁ u₂ : Fin m → ℝ)
    (P : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    emb u₁ u₂ (-P) = -emb u₁ u₂ P := by
  ext i j
  simp only [emb_apply, Matrix.neg_apply, WithLp.neg_fst, WithLp.neg_snd, PiLp.neg_apply]
  ring

private theorem norm_emb {u₁ u₂ : Fin m → ℝ} (h11 : u₁ ⬝ᵥ u₁ = 1) (h22 : u₂ ⬝ᵥ u₂ = 1)
    (h12 : u₁ ⬝ᵥ u₂ = 0)
    (P : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    ‖emb u₁ u₂ P‖ = ‖P‖ := by
  have h : ‖emb u₁ u₂ P‖ ^ 2 = ‖P‖ ^ 2 := by
    rw [Frobenius.norm_sq_eq_sum, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∑ i, emb u₁ u₂ P i j ^ 2 = P.fst j ^ 2 * (u₁ ⬝ᵥ u₁) +
        2 * (P.fst j * P.snd j) * (u₁ ⬝ᵥ u₂) + P.snd j ^ 2 * (u₂ ⬝ᵥ u₂) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, emb_apply]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, h11, h22, h12, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

private theorem rank_emb_le (u₁ u₂ : Fin m → ℝ)
    {R : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hR : ∃ c s : ℝ, 0 < c ^ 2 + s ^ 2 ∧ c • R.fst + s • R.snd = 0) :
    (emb u₁ u₂ R).rank ≤ 1 := by
  obtain ⟨c, s, hcs, h0⟩ := hR
  have hne := hcs.ne'
  have k1 : (c ^ 2 + s ^ 2) • R.fst =
      (-s) • (-s • R.fst + c • R.snd) + c • (c • R.fst + s • R.snd) := by module
  have k2 : (c ^ 2 + s ^ 2) • R.snd =
      c • (-s • R.fst + c • R.snd) + s • (c • R.fst + s • R.snd) := by module
  rw [h0, smul_zero, add_zero] at k1 k2
  have hx : ∀ j, R.fst j = -s * ((c ^ 2 + s ^ 2)⁻¹ * (-s * R.fst j + c * R.snd j)) := fun j => by
    have := congrFun (congrArg WithLp.ofLp k1) j
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at this
    field_simp
    linarith
  have hy : ∀ j, R.snd j = c * ((c ^ 2 + s ^ 2)⁻¹ * (-s * R.fst j + c * R.snd j)) := fun j => by
    have := congrFun (congrArg WithLp.ofLp k2) j
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at this
    field_simp
    linarith
  have e : emb u₁ u₂ R = vecMulVec (fun i => -s * u₁ i + c * u₂ i)
      (fun j => (c ^ 2 + s ^ 2)⁻¹ * (-s * R.fst j + c * R.snd j)) := by
    ext i j
    rw [emb_apply, vecMulVec_apply]
    calc u₁ i * R.fst j + u₂ i * R.snd j
        = u₁ i * (-s * ((c ^ 2 + s ^ 2)⁻¹ * (-s * R.fst j + c * R.snd j))) +
          u₂ i * (c * ((c ^ 2 + s ^ 2)⁻¹ * (-s * R.fst j + c * R.snd j))) := by
          rw [← hx j, ← hy j]
      _ = _ := by ring
  rw [e]
  exact rank_vecMulVec_le _ _

/-- A matrix within `ε` of a matrix `R` of rank at most one (Frobenius norm): its second
singular value is at most `ε` and its first one is within `ε` of `‖R‖`. -/
theorem singularValues_of_rank_le_one_of_norm_sub_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {P R : Matrix m n ℝ} (hR : R.rank ≤ 1) {ε : ℝ}
    (h : ‖P - R‖ ≤ ε) :
    (toEuclideanLin P).singularValues 1 ≤ ε ∧ ‖R‖ - ε ≤ (toEuclideanLin P).singularValues 0 ∧
      (toEuclideanLin P).singularValues 0 ≤ ‖R‖ + ε := by
  have h0 := EckartYoung.sum_sq_singularValues_le_sq_norm_sub R R hR
  rw [sub_self, norm_zero, zero_pow two_ne_zero] at h0
  have hz : ∀ i ∈ Finset.Ico 1 (Fintype.card n), (toEuclideanLin R).singularValues i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1
      (le_antisymm h0 (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have h1 : (toEuclideanLin R).singularValues 1 = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (hz 1 (Finset.mem_Ico.2 ⟨le_rfl, hn⟩))
  have h2 : (toEuclideanLin R).singularValues 0 = ‖R‖ := by
    have e := EckartYoung.sq_norm_eq_sum_sq_singularValues R
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
      Finset.sum_eq_zero hz, add_zero] at e
    exact ((pow_left_inj₀ (norm_nonneg _) ((toEuclideanLin R).singularValues_nonneg 0)
      two_ne_zero).1 e).symm
  have a0 := WeylSingular.abs_singularValues_sub_le_frobenius P R 0
  have a1 := WeylSingular.abs_singularValues_sub_le_frobenius P R 1
  rw [h1, sub_zero] at a1
  rw [h2] at a0
  have b0 := abs_le.1 (a0.trans h)
  exact ⟨(le_abs_self _).trans (a1.trans h), by linarith [b0.1], by linarith [b0.2]⟩

/-- Two polygonal data of `m × n` matrices with columns in the plane of two orthonormal
vectors `u₁`, `u₂`, with one state. See the header of the file. -/
theorem exists_runs_twoRow (Ψ : S → Matrix (Fin m) (Fin n) ℝ → S) {η ε : ℝ} (hη : 0 < η)
    (hηε : η < ε) (hη8 : η ≤ 1 / 8) {u₁ u₂ : Fin m → ℝ} (h11 : u₁ ⬝ᵥ u₁ = 1)
    (h22 : u₂ ⬝ᵥ u₂ = 1) (h12 : u₁ ⬝ᵥ u₂ = 0)
    (hBU : ∀ Y : S, ∃ x y : Fin n → ℝ, ‖vecMulVec u₁ x + vecMulVec u₂ y‖ = η ∧
      Ψ Y (vecMulVec u₁ x + vecMulVec u₂ y) = Ψ Y (-(vecMulVec u₁ x + vecMulVec u₂ y)))
    (Y₀ : S) {v : Fin n → ℝ} (hv : v ⬝ᵥ v = 1) (J : ℕ) :
    ∃ (k N : ℕ) (A B : ℕ → Matrix (Fin m) (Fin n) ℝ) (y : ℕ → S), k ≤ J ∧
      A 0 = vecMulVec u₁ v ∧ B 0 = vecMulVec u₁ v ∧ y 0 = Y₀ ∧
      (∀ i < N, y (i + 1) = Ψ (y i) (A (i + 1) - A i) ∧
        y (i + 1) = Ψ (y i) (B (i + 1) - B i)) ∧
      (∀ i < N, ∀ t ∈ Icc (0 : ℝ) 1,
        (∃ R : Matrix (Fin m) (Fin n) ℝ, R.rank ≤ 1 ∧
          ‖A i + t • (A (i + 1) - A i) - R‖ ≤ ε ∧ 7 / 8 ≤ ‖R‖ ∧ ‖R‖ ≤ 9 / 8) ∧
        (∃ R : Matrix (Fin m) (Fin n) ℝ, R.rank ≤ 1 ∧
          ‖B i + t • (B (i + 1) - B i) - R‖ ≤ ε ∧ 7 / 8 ≤ ‖R‖ ∧ ‖R‖ ≤ 9 / 8)) ∧
      ∑ i ∈ Finset.range N, ‖A (i + 1) - A i‖ ≤ 119 * √k ∧
      ∑ i ∈ Finset.range N, ‖B (i + 1) - B i‖ ≤ 119 * √k ∧
      min (2 * η * √J) (1 / 4 - 2 * η) ≤ ‖A N - B N‖ := by
  have hBU' : ∀ Y : S, ∃ ζ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      ‖ζ‖ = η ∧ Ψ Y (emb u₁ u₂ ζ) = Ψ Y (emb u₁ u₂ (-ζ)) := fun Y => by
    obtain ⟨x, y, hxy, hΨ⟩ := hBU Y
    refine ⟨WithLp.toLp 2 (WithLp.toLp 2 x, WithLp.toLp 2 y), ?_, ?_⟩
    · rw [← norm_emb h11 h22 h12]
      exact hxy
    · rw [emb_neg]
      exact hΨ
  have hstart : ∃ c s : ℝ, 0 < c ^ 2 + s ^ 2 ∧
      c • (WithLp.toLp 2 ((WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)),
        (0 : EuclideanSpace ℝ (Fin n)))).fst +
      s • (WithLp.toLp 2 ((WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)),
        (0 : EuclideanSpace ℝ (Fin n)))).snd = 0 :=
    ⟨0, 1, by norm_num, by
      change (0 : ℝ) • (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)) +
        (1 : ℝ) • (0 : EuclideanSpace ℝ (Fin n)) = 0
      simp⟩
  have hemb0 : emb u₁ u₂ (WithLp.toLp 2 ((WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)),
      (0 : EuclideanSpace ℝ (Fin n)))) = vecMulVec u₁ v := by
    ext i j
    rw [emb_apply, vecMulVec_apply]
    change u₁ i * v j + u₂ i * 0 = u₁ i * v j
    ring
  have hnorm0 : ‖WithLp.toLp 2 ((WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)),
      (0 : EuclideanSpace ℝ (Fin n)))‖ = 1 := by
    rw [← norm_emb h11 h22 h12, hemb0]
    have h : ‖vecMulVec u₁ v‖ ^ 2 = 1 ^ 2 := by
      rw [Frobenius.norm_sq_eq_sum]
      have e : ∀ i, ∑ j, vecMulVec u₁ v i j ^ 2 = u₁ i * u₁ i * (v ⬝ᵥ v) := fun i => by
        simp only [dotProduct, Finset.mul_sum, vecMulVec_apply]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp only [e, hv, mul_one]
      rw [one_pow]
      exact h11
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h
  obtain ⟨k, N, a, b, y, hk, ha0, hb0, hy0, hst, hg, hsa, hsb, hdist⟩ :=
    RowPairStateGrowth.exists_runs_rowPair (fun Y ζ => Ψ Y (emb u₁ u₂ ζ)) hη hηε hη8 hBU' Y₀
      hstart hnorm0 J
  refine ⟨k, N, fun i => emb u₁ u₂ (a i), fun i => emb u₁ u₂ (b i), y, hk, ?_, ?_, hy0,
    fun i hi => ?_, fun i hi t ht => ?_, ?_, ?_, ?_⟩
  · change emb u₁ u₂ (a 0) = _
    rw [ha0, hemb0]
  · change emb u₁ u₂ (b 0) = _
    rw [hb0, hemb0]
  · change y (i + 1) = Ψ (y i) (emb u₁ u₂ (a (i + 1)) - emb u₁ u₂ (a i)) ∧
      y (i + 1) = Ψ (y i) (emb u₁ u₂ (b (i + 1)) - emb u₁ u₂ (b i))
    rw [← emb_sub, ← emb_sub]
    exact hst i hi
  · obtain ⟨⟨R, hR, hRd, hR1, hR2⟩, ⟨R', hR', hRd', hR1', hR2'⟩⟩ := hg i hi t ht
    change (∃ R : Matrix (Fin m) (Fin n) ℝ, R.rank ≤ 1 ∧
        ‖emb u₁ u₂ (a i) + t • (emb u₁ u₂ (a (i + 1)) - emb u₁ u₂ (a i)) - R‖ ≤ ε ∧
        7 / 8 ≤ ‖R‖ ∧ ‖R‖ ≤ 9 / 8) ∧
      (∃ R : Matrix (Fin m) (Fin n) ℝ, R.rank ≤ 1 ∧
        ‖emb u₁ u₂ (b i) + t • (emb u₁ u₂ (b (i + 1)) - emb u₁ u₂ (b i)) - R‖ ≤ ε ∧
        7 / 8 ≤ ‖R‖ ∧ ‖R‖ ≤ 9 / 8)
    rw [← emb_sub, ← emb_sub, ← emb_add_smul, ← emb_add_smul]
    refine ⟨⟨emb u₁ u₂ R, rank_emb_le u₁ u₂ hR, ?_, ?_, ?_⟩,
      ⟨emb u₁ u₂ R', rank_emb_le u₁ u₂ hR', ?_, ?_, ?_⟩⟩
    · rw [← emb_sub, norm_emb h11 h22 h12]
      exact hRd
    · rw [norm_emb h11 h22 h12]
      exact hR1
    · rw [norm_emb h11 h22 h12]
      exact hR2
    · rw [← emb_sub, norm_emb h11 h22 h12]
      exact hRd'
    · rw [norm_emb h11 h22 h12]
      exact hR1'
    · rw [norm_emb h11 h22 h12]
      exact hR2'
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hsa
    change ‖emb u₁ u₂ (a (i + 1)) - emb u₁ u₂ (a i)‖ = _
    rw [← emb_sub, norm_emb h11 h22 h12]
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hsb
    change ‖emb u₁ u₂ (b (i + 1)) - emb u₁ u₂ (b i)‖ = _
    rw [← emb_sub, norm_emb h11 h22 h12]
  · change _ ≤ ‖emb u₁ u₂ (a N) - emb u₁ u₂ (b N)‖
    rw [← emb_sub, norm_emb h11 h22 h12]
    exact hdist

/-- The data of `exists_runs_twoRow` in terms of singular values: at every point of every
segment of both paths the second singular value is at most `ε` and the first one lies in
`[7/8 - ε, 9/8 + ε]`. -/
theorem exists_runs_twoRow_singularValues (Ψ : S → Matrix (Fin m) (Fin n) ℝ → S) {η ε : ℝ}
    (hη : 0 < η) (hηε : η < ε) (hη8 : η ≤ 1 / 8) (hn : 2 ≤ n) {u₁ u₂ : Fin m → ℝ}
    (h11 : u₁ ⬝ᵥ u₁ = 1) (h22 : u₂ ⬝ᵥ u₂ = 1) (h12 : u₁ ⬝ᵥ u₂ = 0)
    (hBU : ∀ Y : S, ∃ x y : Fin n → ℝ, ‖vecMulVec u₁ x + vecMulVec u₂ y‖ = η ∧
      Ψ Y (vecMulVec u₁ x + vecMulVec u₂ y) = Ψ Y (-(vecMulVec u₁ x + vecMulVec u₂ y)))
    (Y₀ : S) {v : Fin n → ℝ} (hv : v ⬝ᵥ v = 1) (J : ℕ) :
    ∃ (k N : ℕ) (A B : ℕ → Matrix (Fin m) (Fin n) ℝ) (y : ℕ → S), k ≤ J ∧
      A 0 = vecMulVec u₁ v ∧ B 0 = vecMulVec u₁ v ∧ y 0 = Y₀ ∧
      (∀ i < N, y (i + 1) = Ψ (y i) (A (i + 1) - A i) ∧
        y (i + 1) = Ψ (y i) (B (i + 1) - B i)) ∧
      (∀ i < N, ∀ t ∈ Icc (0 : ℝ) 1,
        ((toEuclideanLin (A i + t • (A (i + 1) - A i))).singularValues 1 ≤ ε ∧
          7 / 8 - ε ≤ (toEuclideanLin (A i + t • (A (i + 1) - A i))).singularValues 0 ∧
          (toEuclideanLin (A i + t • (A (i + 1) - A i))).singularValues 0 ≤ 9 / 8 + ε) ∧
        ((toEuclideanLin (B i + t • (B (i + 1) - B i))).singularValues 1 ≤ ε ∧
          7 / 8 - ε ≤ (toEuclideanLin (B i + t • (B (i + 1) - B i))).singularValues 0 ∧
          (toEuclideanLin (B i + t • (B (i + 1) - B i))).singularValues 0 ≤ 9 / 8 + ε)) ∧
      ∑ i ∈ Finset.range N, ‖A (i + 1) - A i‖ ≤ 119 * √k ∧
      ∑ i ∈ Finset.range N, ‖B (i + 1) - B i‖ ≤ 119 * √k ∧
      min (2 * η * √J) (1 / 4 - 2 * η) ≤ ‖A N - B N‖ := by
  obtain ⟨k, N, A, B, y, hk, hA0, hB0, hy0, hst, hg, hsa, hsb, hdist⟩ :=
    exists_runs_twoRow Ψ hη hηε hη8 h11 h22 h12 hBU Y₀ hv J
  have hn' : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  refine ⟨k, N, A, B, y, hk, hA0, hB0, hy0, hst, fun i hi t ht => ?_, hsa, hsb, hdist⟩
  obtain ⟨⟨R, hR, hRd, hR1, hR2⟩, ⟨R', hR', hRd', hR1', hR2'⟩⟩ := hg i hi t ht
  obtain ⟨p1, p2, p3⟩ := singularValues_of_rank_le_one_of_norm_sub_le hn' hR hRd
  obtain ⟨q1, q2, q3⟩ := singularValues_of_rank_le_one_of_norm_sub_le hn' hR' hRd'
  exact ⟨⟨p1, by linarith, by linarith⟩, q1, by linarith, by linarith⟩

/-- The case of all matrices with two rows: `u₁ = e₁`, `u₂ = e₂`, the start has the unit row
`v` and a zero row. -/
theorem exists_runs_fin_two (Ψ : S → Matrix (Fin 2) (Fin n) ℝ → S) {η ε : ℝ} (hη : 0 < η)
    (hηε : η < ε) (hη8 : η ≤ 1 / 8)
    (hBU : ∀ Y : S, ∃ Z : Matrix (Fin 2) (Fin n) ℝ, ‖Z‖ = η ∧ Ψ Y Z = Ψ Y (-Z)) (Y₀ : S)
    {v : Fin n → ℝ} (hv : v ⬝ᵥ v = 1) (J : ℕ) :
    ∃ (k N : ℕ) (A B : ℕ → Matrix (Fin 2) (Fin n) ℝ) (y : ℕ → S), k ≤ J ∧
      A 0 = vecMulVec ![1, 0] v ∧ B 0 = vecMulVec ![1, 0] v ∧ y 0 = Y₀ ∧
      (∀ i < N, y (i + 1) = Ψ (y i) (A (i + 1) - A i) ∧
        y (i + 1) = Ψ (y i) (B (i + 1) - B i)) ∧
      (∀ i < N, ∀ t ∈ Icc (0 : ℝ) 1,
        (∃ R : Matrix (Fin 2) (Fin n) ℝ, R.rank ≤ 1 ∧
          ‖A i + t • (A (i + 1) - A i) - R‖ ≤ ε ∧ 7 / 8 ≤ ‖R‖ ∧ ‖R‖ ≤ 9 / 8) ∧
        (∃ R : Matrix (Fin 2) (Fin n) ℝ, R.rank ≤ 1 ∧
          ‖B i + t • (B (i + 1) - B i) - R‖ ≤ ε ∧ 7 / 8 ≤ ‖R‖ ∧ ‖R‖ ≤ 9 / 8)) ∧
      ∑ i ∈ Finset.range N, ‖A (i + 1) - A i‖ ≤ 119 * √k ∧
      ∑ i ∈ Finset.range N, ‖B (i + 1) - B i‖ ≤ 119 * √k ∧
      min (2 * η * √J) (1 / 4 - 2 * η) ≤ ‖A N - B N‖ :=
  exists_runs_twoRow Ψ hη hηε hη8 (u₁ := ![1, 0]) (u₂ := ![0, 1])
    (by simp [dotProduct, Fin.sum_univ_two]) (by simp [dotProduct, Fin.sum_univ_two])
    (by simp [dotProduct, Fin.sum_univ_two])
    (fun Y => by
      obtain ⟨Z, hZ, hΨ⟩ := hBU Y
      have e : vecMulVec ![1, 0] (Z 0) + vecMulVec ![0, 1] (Z 1) = Z := by
        ext i j
        rw [Matrix.add_apply, vecMulVec_apply, vecMulVec_apply]
        fin_cases i <;> simp
      exact ⟨Z 0, Z 1, by rw [e]; exact hZ, by rw [e]; exact hΨ⟩) Y₀ hv J

/-- The hypotheses of `exists_runs_fin_two` can hold: `2 × 2` matrices, the method that keeps
the first row of the data (a state in `ℝ²`, linear in the increment), which does not separate
the increment `Z` with the single entry `Z 1 0 = 1/100` from `-Z`; `η = 1/100`, `ε = 1/50`,
the start with the single entry `1` in the first row, `J = 100`. -/
example : ∃ (k N : ℕ) (A B : ℕ → Matrix (Fin 2) (Fin 2) ℝ), k ≤ 100 ∧
    A 0 = vecMulVec ![1, 0] ![1, 0] ∧ B 0 = vecMulVec ![1, 0] ![1, 0] ∧
    ∑ i ∈ Finset.range N, ‖A (i + 1) - A i‖ ≤ 119 * √k ∧
    min (2 * (1 / 100 : ℝ) * √((100 : ℕ) : ℝ)) (1 / 4 - 2 * (1 / 100)) ≤ ‖A N - B N‖ := by
  have hZ : ‖(!![0, 0; 1 / 100, 0] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 / 100 := by
    have h : ‖(!![0, 0; 1 / 100, 0] : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = (1 / 100) ^ 2 := by
      rw [Frobenius.norm_sq_eq_sum]
      simp [Fin.sum_univ_two]
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h
  obtain ⟨k, N, A, B, y, h1, h2, h3, -, -, -, h4, -, h5⟩ :=
    exists_runs_fin_two (S := Fin 2 → ℝ) (n := 2) (fun Y Δ => Y + Δ 0) (η := 1 / 100)
      (ε := 1 / 50) (by norm_num) (by norm_num) (by norm_num)
      (fun Y => ⟨!![0, 0; 1 / 100, 0], hZ, by
        ext j
        fin_cases j <;> simp⟩) 0 (v := ![1, 0]) (by simp [dotProduct, Fin.sum_univ_two]) 100
  exact ⟨k, N, A, B, h1, h2, h3, h4, h5⟩

/-- The hypotheses of `exists_runs_twoRow_singularValues` can hold: `2 × 2` matrices,
`u₁ = e₁`, `u₂ = e₂`, the method that keeps the first row of the data, which does not separate
the increment `e₂ e₁ᵀ / 100` from its negative; `η = 1/100`, `ε = 1/50`, `J = 100`. -/
example : ∃ (k N : ℕ) (A B : ℕ → Matrix (Fin 2) (Fin 2) ℝ), k ≤ 100 ∧
    (∀ i < N, ∀ t ∈ Icc (0 : ℝ) 1,
      (toEuclideanLin (A i + t • (A (i + 1) - A i))).singularValues 1 ≤ 1 / 50 ∧
      7 / 8 - 1 / 50 ≤ (toEuclideanLin (A i + t • (A (i + 1) - A i))).singularValues 0) ∧
    min (2 * (1 / 100 : ℝ) * √((100 : ℕ) : ℝ)) (1 / 4 - 2 * (1 / 100)) ≤ ‖A N - B N‖ := by
  have e : vecMulVec ![1, 0] ![0, 0] + vecMulVec ![0, 1] ![1 / 100, 0] =
      (!![0, 0; 1 / 100, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [Matrix.add_apply, vecMulVec_apply, vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hZ : ‖(!![0, 0; 1 / 100, 0] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 / 100 := by
    have h : ‖(!![0, 0; 1 / 100, 0] : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = (1 / 100) ^ 2 := by
      rw [Frobenius.norm_sq_eq_sum]
      simp [Fin.sum_univ_two]
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h
  obtain ⟨k, N, A, B, y, h1, -, -, -, -, hg, -, -, h5⟩ :=
    exists_runs_twoRow_singularValues (S := Fin 2 → ℝ) (m := 2) (n := 2) (fun Y Δ => Y + Δ 0)
      (η := 1 / 100) (ε := 1 / 50) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (u₁ := ![1, 0]) (u₂ := ![0, 1]) (by simp [dotProduct, Fin.sum_univ_two])
      (by simp [dotProduct, Fin.sum_univ_two]) (by simp [dotProduct, Fin.sum_univ_two])
      (fun Y => ⟨![0, 0], ![1 / 100, 0], by rw [e]; exact hZ, by
        rw [e]
        ext j
        fin_cases j <;> simp⟩) 0 (v := ![1, 0]) (by simp [dotProduct, Fin.sum_univ_two]) 100
  exact ⟨k, N, A, B, h1, fun i hi t ht => ⟨(hg i hi t ht).1.1, (hg i hi t ht).1.2.1⟩, h5⟩

end LeanDLRA.TwoRowStateMatrix
