import LeanDLRA.Research.RankOneStateGrowth
import LeanDLRA.Matrix.Curvature

/-!
# Antipodal collisions of the state map on `2 × 2` matrices: two data with the same state

`LeanDLRA/Research/RankOneStateGrowth.lean` constructs, for a method `Φ : S → ℂ × ℂ → S` that
satisfies the antipodal hypothesis (BU), two polygonal data in the coordinates `(z, w)` with the
same state. This file transports the statement to real `2 × 2` matrices with the Frobenius norm
through the linear bijection

  `(z, w) ↦ [[Re z + Re w, Im w + Im z], [Im w - Im z, Re z - Re w]]`,

for which `det = |z|² - |w|²` and `‖·‖² = 2 (|z|² + |w|²)`.

`exists_runs_matrix`: let `Ψ : S → Matrix (Fin 2) (Fin 2) ℝ → S` be a method (`Ψ Y Δ` is the
state after the data moved along a segment by `Δ`) such that every state `Y` fails to separate
some increment `Z` with `‖Z‖² = 2 η²` from `-Z`. Then for every start `A₀` with `det A₀ = 0`
and `‖A₀‖ = 1`, every `η ≤ 1/100`, `m ≥ 4/η` and `J` there are `n ≤ J` and two polygonal data
from `A₀` with the same states at all nodes, such that on the first `n` rounds every point `P`
of both paths has `|det P| ≤ 6.2 η`, `3/4 ≤ ‖P‖ ≤ 9/5` and a matrix `R` with `det R = 0` and
`‖P - R‖ ≤ (124/15) η`, each path has length at most `61 √n`, and the ends are at distance at
least `√2 min (2 η √J) (1/4 - 2 η)`.

The Frobenius distance of a matrix to the matrices of rank at most one is its second singular
value (Eckart–Young), so the data have second singular value at most `ε = (124/15) η`; this is
the form in which the statement carries that bound. (From `|det| ≤ 6.2 η` and `‖·‖ ≥ 3/4` alone
one gets a slightly weaker bound, at most `8.32 η` for `η ≤ 1/100`.) The output of the method, a
function of the common state, has error at least `min (√2 η √J) (√2 (1/8 - η))` on one of the two
data: with the length `Λ = 61 √J` an error of at least `ε Λ / 357` in the Frobenius norm, as long
as this is at most `√2 (1/8 - η)`. The hypothesis on `Ψ` follows from the Borsuk–Ulam theorem
when the states inject continuously into `ℝ³` and `Z ↦ Ψ Y Z` is continuous on the sphere
`‖Z‖² = 2 η²` of the four-dimensional space of `2 × 2` matrices; this is not proved here. The
class of methods and the limits of the statement are described in the header of
`LeanDLRA/Research/RankOneStateGrowth.lean`.
-/

open Real Set
open scoped Matrix LeanDLRA.Frobenius

namespace LeanDLRA.RankOneStateMatrix

variable {S : Type*}

/-- The matrix of a pair `(z, w)`. -/
private def toMat (p : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.1.re + p.2.re, p.2.im + p.1.im; p.2.im - p.1.im, p.1.re - p.2.re]

private theorem toMat_add (p q : ℂ × ℂ) : toMat (p + q) = toMat p + toMat q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat] <;> ring

private theorem toMat_neg (p : ℂ × ℂ) : toMat (-p) = -toMat p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat] <;> ring

private theorem toMat_sub (p q : ℂ × ℂ) : toMat (p - q) = toMat p - toMat q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat] <;> ring

private theorem toMat_smul (t : ℝ) (p : ℂ × ℂ) : toMat (t • p) = t • toMat p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat] <;> ring

private theorem det_toMat (p : ℂ × ℂ) : (toMat p).det = ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 := by
  rw [Matrix.det_fin_two, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply]
  simp [toMat]
  ring

private theorem sq_norm_toMat (p : ℂ × ℂ) : ‖toMat p‖ ^ 2 = 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
  rw [Curvature.frob_sq, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply]
  simp [toMat, Fin.sum_univ_two]
  ring

private theorem exists_toMat_eq (Z : Matrix (Fin 2) (Fin 2) ℝ) : ∃ p : ℂ × ℂ, toMat p = Z := by
  refine ⟨(⟨(Z 0 0 + Z 1 1) / 2, (Z 0 1 - Z 1 0) / 2⟩,
    ⟨(Z 0 0 - Z 1 1) / 2, (Z 0 1 + Z 1 0) / 2⟩), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat] <;> ring

/-- Two polygonal data of real `2 × 2` matrices within `(124/15) η` of the matrices of rank at
most one with the same state, for every method with the antipodal hypothesis. See the header
of the file. -/
theorem exists_runs_matrix (Ψ : S → Matrix (Fin 2) (Fin 2) ℝ → S) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 100) {m : ℕ} (hm : 4 ≤ η * m)
    (hBU : ∀ Y : S, ∃ Z : Matrix (Fin 2) (Fin 2) ℝ, ‖Z‖ ^ 2 = 2 * η ^ 2 ∧ Ψ Y Z = Ψ Y (-Z))
    (Y₀ : S) {A₀ : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A₀.det = 0) (hnorm : ‖A₀‖ = 1) (J : ℕ) :
    ∃ (n : ℕ) (A B : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ℕ → ℕ → S), n ≤ J ∧
      A 0 0 = A₀ ∧ B 0 0 = A₀ ∧ y 0 0 = Y₀ ∧
      (∀ j, A (j + 1) 0 = A j (m + 2) ∧ B (j + 1) 0 = B j (m + 2) ∧
        y (j + 1) 0 = y j (m + 2)) ∧
      (∀ j k, y j (k + 1) = Ψ (y j k) (A j (k + 1) - A j k) ∧
        y j (k + 1) = Ψ (y j k) (B j (k + 1) - B j k)) ∧
      (∀ j < n, ∀ k < m + 2, ∀ t ∈ Icc (0 : ℝ) 1,
        (|(A j k + t • (A j (k + 1) - A j k)).det| ≤ 62 / 10 * η ∧
          3 / 4 ≤ ‖A j k + t • (A j (k + 1) - A j k)‖ ∧
          ‖A j k + t • (A j (k + 1) - A j k)‖ ≤ 9 / 5 ∧
          ∃ R : Matrix (Fin 2) (Fin 2) ℝ, R.det = 0 ∧
            ‖A j k + t • (A j (k + 1) - A j k) - R‖ ≤ 124 / 15 * η) ∧
        (|(B j k + t • (B j (k + 1) - B j k)).det| ≤ 62 / 10 * η ∧
          3 / 4 ≤ ‖B j k + t • (B j (k + 1) - B j k)‖ ∧
          ‖B j k + t • (B j (k + 1) - B j k)‖ ≤ 9 / 5 ∧
          ∃ R : Matrix (Fin 2) (Fin 2) ℝ, R.det = 0 ∧
            ‖B j k + t • (B j (k + 1) - B j k) - R‖ ≤ 124 / 15 * η)) ∧
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (m + 2), ‖A j (k + 1) - A j k‖ ≤ 61 * √n ∧
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (m + 2), ‖B j (k + 1) - B j k‖ ≤ 61 * √n ∧
      √2 * min (2 * η * √J) (1 / 4 - 2 * η) ≤ ‖A n 0 - B n 0‖ := by
  -- the start in coordinates
  obtain ⟨p₀, hp₀⟩ := exists_toMat_eq A₀
  have hz₀ : ‖p₀.1‖ = 1 / 2 := by
    have h1 := det_toMat p₀
    have h2 := sq_norm_toMat p₀
    rw [hp₀, hdet] at h1
    rw [hp₀, hnorm] at h2
    have h3 : ‖p₀.1‖ ^ 2 = (1 / 2) ^ 2 := by linarith
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h3
  have hw₀ : ‖p₀.2‖ = 1 / 2 := by
    have h1 := det_toMat p₀
    have h2 := sq_norm_toMat p₀
    rw [hp₀, hdet] at h1
    rw [hp₀, hnorm] at h2
    have h3 : ‖p₀.2‖ ^ 2 = (1 / 2) ^ 2 := by linarith
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h3
  -- the hypothesis in coordinates
  have hBU' : ∀ Y : S, ∃ ζ : ℂ × ℂ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 = η ^ 2 ∧
      Ψ Y (toMat ζ) = Ψ Y (toMat (-ζ)) := fun Y => by
    obtain ⟨Z, hZ, hΨ⟩ := hBU Y
    obtain ⟨ζ, hζ⟩ := exists_toMat_eq Z
    refine ⟨ζ, ?_, ?_⟩
    · have := sq_norm_toMat ζ
      rw [hζ, hZ] at this
      linarith
    · rw [toMat_neg, hζ]
      exact hΨ
  obtain ⟨n, a, b, y, hn, ha0, hb0, hy0, hnext, hstate, hnear, hlena, hlenb, hdist⟩ :=
    RankOneStateGrowth.exists_runs_rankOne_state (fun Y ζ => Ψ Y (toMat ζ)) hη hη' hm hBU' Y₀
      hz₀ hw₀ J
  -- a point of a segment, in coordinates
  have hpt : ∀ (p c : ℂ × ℂ) (t : ℝ), toMat p + t • (toMat c) = toMat (p + t • c) :=
    fun p c t => by rw [toMat_add, toMat_smul]
  -- the three properties of a point near the matrices of rank one
  have hprop : ∀ p : ℂ × ℂ, |‖p.1‖ ^ 2 - ‖p.2‖ ^ 2| ≤ 62 / 10 * η ∧ 3 / 4 ≤ ‖p.1‖ + ‖p.2‖ ∧
      ‖p.1‖ + ‖p.2‖ ≤ 5 / 4 →
      |(toMat p).det| ≤ 62 / 10 * η ∧ 3 / 4 ≤ ‖toMat p‖ ∧ ‖toMat p‖ ≤ 9 / 5 := fun p h => by
    obtain ⟨h1, h2, h3⟩ := h
    have hs := sq_norm_toMat p
    refine ⟨by rw [det_toMat]; exact h1, ?_, ?_⟩
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [hs]
      nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖),
        mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 3 / 4) h2]
    · apply le_of_sq_le_sq _ (by norm_num)
      rw [hs]
      nlinarith [mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2),
        mul_self_le_mul_self (add_nonneg (norm_nonneg p.1) (norm_nonneg p.2)) h3]
  -- the nearest matrix of rank at most one: both components rescaled to the mean modulus
  have hrank : ∀ p : ℂ × ℂ, |‖p.1‖ ^ 2 - ‖p.2‖ ^ 2| ≤ 62 / 10 * η → 3 / 4 ≤ ‖p.1‖ + ‖p.2‖ →
      ∃ R : Matrix (Fin 2) (Fin 2) ℝ, R.det = 0 ∧ ‖toMat p - R‖ ≤ 124 / 15 * η :=
    fun p h1 h2 => by
    have e : ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 = (‖p.1‖ - ‖p.2‖) * (‖p.1‖ + ‖p.2‖) := by ring
    rw [e, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg p.1) (norm_nonneg p.2))] at h1
    have hd : |‖p.1‖ - ‖p.2‖| ≤ 124 / 15 * η := by
      linarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (‖p.1‖ - ‖p.2‖))]
    have ha : 0 < ‖p.1‖ := by
      linarith [neg_abs_le (‖p.1‖ - ‖p.2‖)]
    have hb : 0 < ‖p.2‖ := by
      linarith [le_abs_self (‖p.1‖ - ‖p.2‖)]
    obtain ⟨z', hz1, hz2⟩ : ∃ z' : ℂ, ‖z'‖ = (‖p.1‖ + ‖p.2‖) / 2 ∧
        ‖z' - p.1‖ = |(‖p.1‖ + ‖p.2‖) / 2 - ‖p.1‖| :=
      ⟨_, BalancedPairContinuation.norm_div_norm_mul_eq_and_norm_sub_eq ha (by positivity)⟩
    obtain ⟨w', hw1, hw2⟩ : ∃ w' : ℂ, ‖w'‖ = (‖p.1‖ + ‖p.2‖) / 2 ∧
        ‖w' - p.2‖ = |(‖p.1‖ + ‖p.2‖) / 2 - ‖p.2‖| :=
      ⟨_, BalancedPairContinuation.norm_div_norm_mul_eq_and_norm_sub_eq hb (by positivity)⟩
    have e1 : ‖z' - p.1‖ = |‖p.1‖ - ‖p.2‖| / 2 := by
      rw [hz2, show (‖p.1‖ + ‖p.2‖) / 2 - ‖p.1‖ = -((‖p.1‖ - ‖p.2‖) / 2) by ring, abs_neg,
        abs_div, abs_two]
    have e2 : ‖w' - p.2‖ = |‖p.1‖ - ‖p.2‖| / 2 := by
      rw [hw2, show (‖p.1‖ + ‖p.2‖) / 2 - ‖p.2‖ = (‖p.1‖ - ‖p.2‖) / 2 by ring, abs_div,
        abs_two]
    refine ⟨toMat (z', w'), ?_, ?_⟩
    · rw [det_toMat]
      simp only [hz1, hw1, sub_self]
    · have hs := sq_norm_toMat (p - (z', w'))
      have e3 : (p - (z', w')).1 = p.1 - z' := rfl
      have e4 : (p - (z', w')).2 = p.2 - w' := rfl
      rw [e3, e4, norm_sub_rev p.1, norm_sub_rev p.2, e1, e2] at hs
      rw [← toMat_sub]
      apply le_of_sq_le_sq _ ((abs_nonneg _).trans hd)
      rw [hs]
      nlinarith [mul_self_le_mul_self (abs_nonneg (‖p.1‖ - ‖p.2‖)) hd]
  -- the length of a segment
  have hlen : ∀ c : ℂ × ℂ, ‖toMat c‖ ≤ √2 * (‖c.1‖ + ‖c.2‖) := fun c => by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_norm_toMat, mul_pow, sq_sqrt (by norm_num)]
    nlinarith [mul_nonneg (norm_nonneg c.1) (norm_nonneg c.2)]
  have hsqrt2 : √2 * 43 ≤ 61 := by
    have : √2 ≤ 1415 / 1000 := by
      rw [sqrt_le_iff]
      norm_num
    linarith
  refine ⟨n, fun j k => toMat (a j k), fun j k => toMat (b j k), y, hn, ?_, ?_, hy0,
    fun j => ?_, fun j k => ?_, fun j hj k hk t ht => ?_, ?_, ?_, ?_⟩
  · change toMat (a 0 0) = A₀
    rw [ha0]
    exact hp₀
  · change toMat (b 0 0) = A₀
    rw [hb0]
    exact hp₀
  · obtain ⟨h1, h2, h3⟩ := hnext j
    exact ⟨congrArg toMat h1, congrArg toMat h2, h3⟩
  · obtain ⟨h1, h2⟩ := hstate j k
    exact ⟨by rw [← toMat_sub]; exact h1, by rw [← toMat_sub]; exact h2⟩
  · obtain ⟨h1, h2⟩ := hnear j hj k hk t ht
    rw [← toMat_sub, ← toMat_sub, hpt, hpt]
    exact ⟨⟨(hprop _ h1).1, (hprop _ h1).2.1, (hprop _ h1).2.2, hrank _ h1.1 h1.2.1⟩,
      (hprop _ h2).1, (hprop _ h2).2.1, (hprop _ h2).2.2, hrank _ h2.1 h2.2.1⟩
  · calc ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (m + 2), ‖toMat (a j (k + 1)) - toMat (a j k)‖
        ≤ ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (m + 2),
            √2 * (‖(a j (k + 1) - a j k).1‖ + ‖(a j (k + 1) - a j k).2‖) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
            rw [← toMat_sub]
            exact hlen _
      _ = √2 * ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (m + 2),
            (‖(a j (k + 1) - a j k).1‖ + ‖(a j (k + 1) - a j k).2‖) := by
          simp only [Finset.mul_sum]
      _ ≤ √2 * (43 * √n) := mul_le_mul_of_nonneg_left hlena (sqrt_nonneg _)
      _ ≤ 61 * √n := by
          have := mul_le_mul_of_nonneg_right hsqrt2 (sqrt_nonneg (n : ℝ))
          linarith
  · calc ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (m + 2), ‖toMat (b j (k + 1)) - toMat (b j k)‖
        ≤ ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (m + 2),
            √2 * (‖(b j (k + 1) - b j k).1‖ + ‖(b j (k + 1) - b j k).2‖) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
            rw [← toMat_sub]
            exact hlen _
      _ = √2 * ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (m + 2),
            (‖(b j (k + 1) - b j k).1‖ + ‖(b j (k + 1) - b j k).2‖) := by
          simp only [Finset.mul_sum]
      _ ≤ √2 * (43 * √n) := mul_le_mul_of_nonneg_left hlenb (sqrt_nonneg _)
      _ ≤ 61 * √n := by
          have := mul_le_mul_of_nonneg_right hsqrt2 (sqrt_nonneg (n : ℝ))
          linarith
  · rw [← toMat_sub]
    have hs := sq_norm_toMat (a n 0 - b n 0)
    have h3 : ‖toMat (a n 0 - b n 0)‖ =
        √2 * √(‖(a n 0 - b n 0).1‖ ^ 2 + ‖(a n 0 - b n 0).2‖ ^ 2) := by
      rw [← sqrt_mul (by norm_num), ← hs, sqrt_sq (norm_nonneg _)]
    rw [h3]
    exact mul_le_mul_of_nonneg_left hdist (sqrt_nonneg _)

/-- The statement of `exists_runs_matrix` can be applied: the method that keeps the three
entries `(0, 0)`, `(0, 1)`, `(1, 0)` of the data (a state in `ℝ³`, linear in the increment)
does not separate the increment `Z` with the single entry `Z 1 1 = √2 η` from `-Z`. -/
example : ∃ (n : ℕ) (A B : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ), n ≤ 100 ∧
    A 0 0 = !![1, 0; 0, 0] ∧ B 0 0 = !![1, 0; 0, 0] ∧
    √2 * min (2 * (1 / 100 : ℝ) * √(100 : ℕ)) (1 / 4 - 2 * (1 / 100)) ≤ ‖A n 0 - B n 0‖ := by
  have hZ : ‖(!![0, 0; 0, √2 * (1 / 100)] : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 =
      2 * (1 / 100 : ℝ) ^ 2 := by
    rw [Curvature.frob_sq]
    simp [Fin.sum_univ_two, mul_pow]
  have hA : ‖(!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    have h : ‖(!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 1 ^ 2 := by
      rw [Curvature.frob_sq]
      simp [Fin.sum_univ_two]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h
  obtain ⟨n, A, B, y, h1, h2, h3, -, -, -, -, -, -, h4⟩ := exists_runs_matrix
    (S := ℝ × ℝ × ℝ) (fun Y Δ => (Y.1 + Δ 0 0, Y.2.1 + Δ 0 1, Y.2.2 + Δ 1 0))
    (η := 1 / 100) (by norm_num) le_rfl (m := 400) (by norm_num)
    (fun Y => ⟨!![0, 0; 0, √2 * (1 / 100)], hZ, by simp⟩) (0, 0, 0)
    (A₀ := !![1, 0; 0, 0]) (by simp [Matrix.det_fin_two]) hA 100
  exact ⟨n, A, B, h1, h2, h3, h4⟩

end LeanDLRA.RankOneStateMatrix
