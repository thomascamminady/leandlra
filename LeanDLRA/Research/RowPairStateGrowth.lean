import LeanDLRA.Research.SplittingContinuation

/-!
# Antipodal collisions of the state map on pairs of rows: two data near rank one, one state

A matrix with two rows is a pair `P = (x, y)` of vectors of a real inner product space `V`
(`V = ℝⁿ` for `2 × n` matrices), an element of `WithLp 2 (V × V)`, whose norm is the Frobenius
norm. It has rank at most one iff `c • x + s • y = 0` for some `(c, s) ≠ 0`.

A method that carries a state `Y : S` and sees the data through increments is a map
`Φ : S → WithLp 2 (V × V) → S` (`Φ Y Δ` is the state after the data moved along a segment by
`Δ`). The one hypothesis on `Φ` is

  (BU)  for every state `Y` there is an increment `ζ` with `‖ζ‖ = η` and `Φ Y ζ = Φ Y (-ζ)`.

It is an assumption, not proved here. For `V = ℝⁿ` it follows from the Borsuk–Ulam theorem when
the states inject continuously into `ℝ^(2n-1)` and `ζ ↦ Φ Y ζ` is continuous on the sphere of
radius `η` of the `2n`-dimensional space of pairs (a continuous map from that sphere to
`ℝ^(2n-1)` identifies two antipodal points).

`exists_runs_rowPair`: under (BU), for `0 < η < ε`, `η ≤ 1/8`, every start `A₀` of rank one
with `‖A₀‖ = 1` and every number `J` of rounds there are `n ≤ J` and two polygonal data `a`,
`b` from `A₀` with `N` segments such that

* the method has the same state at all nodes of the two data;
* every point of every segment of both paths is within `ε` of a pair `R` of rank at most one
  with `7/8 ≤ ‖R‖ ≤ 9/8` (so its second singular value is at most `ε` and its first one lies in
  `[7/8 - ε, 9/8 + ε]`);
* each path has length at most `119 √n`;
* the ends are at distance at least `min (2 η √J) (1/4 - 2 η)`.
  For `η = 1/8` or `J = 0` this bound is not positive and the statement is empty.

Hence the output of the method, a function of the common state, has error at least
`min (η √J) (1/8 - η)` on one of the two data (by the triangle inequality; this consequence is
not stated as a theorem). The statement for matrices with `m` rows is in
`LeanDLRA/Research/TwoRowStateMatrix.lean`.

## The construction

For a unit vector `a`, a number `ρ ≥ 0` and a vector `χ` the two pairs

  `X = ((ρ/2) (a + χ/2), a + χ/2)`,  `Y = (-(ρ/2) (a - χ/2), a - χ/2)`

have rank at most one, difference `(ρ a, χ)` and centre `((ρ/4) χ, a)`, and norm in
`[7/8, 9/8]` when `ρ² + |χ|² ≤ 1/16`. A difference `D` of the two data is written in this form
after a rotation of the two rows by a unit complex number `u`, the frame. During a round the
data are `C + D/2 + e` and `C - D/2 - e` with the centre `C` of the pair of `D` and the part
`e` of the antipodal increment that has not yet been moved into `D`.

A round is: the increment `± ζ` of (BU) with the sign for which `‖D‖²` grows by at least
`4 η²`; then chords of the curve of centres along `D + 2 τ ζ`, `τ` from `0` to `1`, with the
frame fixed, each of length `O(η / (m ρ))`, where `ρ` is the norm of the first row of `D` in
the frame; and, before a chord, whenever `4 ρ < ‖D‖`, a quarter turn of the frame at fixed
`D`, along which `ρ` does not decrease and after which `ρ ≥ (24/25) ‖D‖`, of length at most
`14.1`. The quarter turns are not counted: the length `ℓ` of a chord with its turn satisfies
`ℓ + 20 ρ/‖D‖ ≤ 20 ρ'/‖D'‖ + 46 δ/‖D‖` for a step `δ` of `D`, and `‖D‖ ≥ 2 η √j` in round `j`.
The first round turns the frame and the row of the start so that the first increment has a
long first row in the frame (length at most `6.3`).

Relation to `LeanDLRA/Research/RankOneStateMatrix.lean`: that file has the statement for
`2 × 2` matrices in the coordinates of two complex numbers; here the row space is arbitrary,
the increments of (BU) may have any size `η < ε`, and the constant is `119` for the Frobenius
length. `LeanDLRA/Research/SplittingContinuation.lean` has the rounds for a fixed splitting,
without a bound for the singular values.
-/

open Real Set
open scoped ComplexConjugate

namespace LeanDLRA.RowPairStateGrowth

section Run

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type*}

/-- Two polygonal paths from `A` and `B` whose segments the method does not tell apart. -/
private inductive Run (Φ : S → E → S) (G : E → Prop) (A B : E) (y : S) : E → E → S → ℝ → Prop
  | nil {L : ℝ} (hL : 0 ≤ L) : Run Φ G A B y A B y L
  | snoc {A' B' : E} {y' : S} {L ℓ L' : ℝ} (α β : E) (h : Run Φ G A B y A' B' y' L)
      (hΦ : Φ y' α = Φ y' β) (hG : ∀ t ∈ Icc (0 : ℝ) 1, G (A' + t • α) ∧ G (B' + t • β))
      (hα : ‖α‖ ≤ ℓ) (hβ : ‖β‖ ≤ ℓ) (hL : L + ℓ ≤ L') :
      Run Φ G A B y (A' + α) (B' + β) (Φ y' α) L'

variable {Φ : S → E → S} {G : E → Prop} {A B A' B' A'' B'' : E} {y y' y'' : S} {L L' : ℝ}

private theorem Run.mono (h : Run Φ G A B y A' B' y' L) (hL : L ≤ L') :
    Run Φ G A B y A' B' y' L' := by
  cases h with
  | nil h0 => exact Run.nil (h0.trans hL)
  | snoc α β h hΦ hG hα hβ h1 => exact Run.snoc α β h hΦ hG hα hβ (h1.trans hL)

private theorem Run.trans (h1 : Run Φ G A B y A' B' y' L) (h2 : Run Φ G A' B' y' A'' B'' y'' L') :
    Run Φ G A B y A'' B'' y'' (L + L') := by
  induction h2 with
  | nil hL => exact h1.mono (by linarith)
  | snoc α β h hΦ hG hα hβ hL ih => exact Run.snoc α β ih hΦ hG hα hβ (by linarith)

private theorem Run.exists_seq (h : Run Φ G A B y A' B' y' L) :
    ∃ (N : ℕ) (a b : ℕ → E) (ys : ℕ → S), a 0 = A ∧ b 0 = B ∧ ys 0 = y ∧ a N = A' ∧
      b N = B' ∧ ys N = y' ∧
      (∀ k < N, ys (k + 1) = Φ (ys k) (a (k + 1) - a k) ∧
        ys (k + 1) = Φ (ys k) (b (k + 1) - b k)) ∧
      (∀ k < N, ∀ t ∈ Icc (0 : ℝ) 1, G (a k + t • (a (k + 1) - a k)) ∧
        G (b k + t • (b (k + 1) - b k))) ∧
      ∑ k ∈ Finset.range N, ‖a (k + 1) - a k‖ ≤ L ∧
      ∑ k ∈ Finset.range N, ‖b (k + 1) - b k‖ ≤ L := by
  induction h with
  | nil hL => exact ⟨0, fun _ => A, fun _ => B, fun _ => y, rfl, rfl, rfl, rfl, rfl, rfl,
      fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => absurd hk (Nat.not_lt_zero k),
      by simpa using hL, by simpa using hL⟩
  | @snoc A' B' y' L ℓ L' α β h hΦ hG hα hβ hL ih =>
    obtain ⟨N, a, b, ys, ha0, hb0, hy0, haN, hbN, hyN, hst, hg, hsa, hsb⟩ := ih
    have ea : ∀ k, k ≤ N → (fun k => if k ≤ N then a k else A' + α) k = a k :=
      fun k hk => by simp only [hk, ↓reduceIte]
    have ea' : (fun k => if k ≤ N then a k else A' + α) (N + 1) = A' + α :=
      by simp only [show ¬(N + 1 ≤ N) by omega, ↓reduceIte]
    have eb : ∀ k, k ≤ N → (fun k => if k ≤ N then b k else B' + β) k = b k :=
      fun k hk => by simp only [hk, ↓reduceIte]
    have eb' : (fun k => if k ≤ N then b k else B' + β) (N + 1) = B' + β :=
      by simp only [show ¬(N + 1 ≤ N) by omega, ↓reduceIte]
    have ey : ∀ k, k ≤ N → (fun k => if k ≤ N then ys k else Φ y' α) k = ys k :=
      fun k hk => by simp only [hk, ↓reduceIte]
    have ey' : (fun k => if k ≤ N then ys k else Φ y' α) (N + 1) = Φ y' α :=
      by simp only [show ¬(N + 1 ≤ N) by omega, ↓reduceIte]
    refine ⟨N + 1, fun k => if k ≤ N then a k else A' + α,
      fun k => if k ≤ N then b k else B' + β, fun k => if k ≤ N then ys k else Φ y' α,
      ?_, ?_, ?_, ea', eb', ey', fun k hk => ?_, fun k hk => ?_, ?_, ?_⟩
    · rw [ea 0 (Nat.zero_le N)]; exact ha0
    · rw [eb 0 (Nat.zero_le N)]; exact hb0
    · rw [ey 0 (Nat.zero_le N)]; exact hy0
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h1 | h1
      · rw [ea k h1.le, eb k h1.le, ey k h1.le, ea (k + 1) h1, eb (k + 1) h1, ey (k + 1) h1]
        exact hst k h1
      · subst h1
        rw [ea k le_rfl, eb k le_rfl, ey k le_rfl, ea', eb', ey', haN, hbN, hyN,
          add_sub_cancel_left, add_sub_cancel_left]
        exact ⟨rfl, hΦ⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h1 | h1
      · rw [ea k h1.le, eb k h1.le, ea (k + 1) h1, eb (k + 1) h1]
        exact hg k h1
      · subst h1
        rw [ea k le_rfl, eb k le_rfl, ea', eb', haN, hbN, add_sub_cancel_left,
          add_sub_cancel_left]
        exact hG
    · rw [Finset.sum_range_succ, ea', ea N le_rfl, haN, add_sub_cancel_left]
      have : ∑ k ∈ Finset.range N, ‖(fun k => if k ≤ N then a k else A' + α) (k + 1) -
          (fun k => if k ≤ N then a k else A' + α) k‖ =
          ∑ k ∈ Finset.range N, ‖a (k + 1) - a k‖ :=
        Finset.sum_congr rfl fun k hk => by
          rw [ea k (Finset.mem_range.1 hk).le, ea (k + 1) (Finset.mem_range.1 hk)]
      linarith
    · rw [Finset.sum_range_succ, eb', eb N le_rfl, hbN, add_sub_cancel_left]
      have : ∑ k ∈ Finset.range N, ‖(fun k => if k ≤ N then b k else B' + β) (k + 1) -
          (fun k => if k ≤ N then b k else B' + β) k‖ =
          ∑ k ∈ Finset.range N, ‖b (k + 1) - b k‖ :=
        Finset.sum_congr rfl fun k hk => by
          rw [eb k (Finset.mem_range.1 hk).le, eb (k + 1) (Finset.mem_range.1 hk)]
      linarith

end Run

variable {V : Type*}

/-- The pair of rows `x`, `y`. -/
private def pr (x y : V) : WithLp 2 (V × V) := WithLp.toLp 2 (x, y)

private theorem pr_fst (x y : V) : (pr x y).fst = x := rfl

private theorem pr_snd (x y : V) : (pr x y).snd = y := rfl

private theorem pext {P Q : WithLp 2 (V × V)} (h1 : P.fst = Q.fst) (h2 : P.snd = Q.snd) : P = Q :=
  (WithLp.ext_iff 2).2 (Prod.ext h1 h2)

variable [NormedAddCommGroup V]

private theorem nsq (P : WithLp 2 (V × V)) : ‖P‖ ^ 2 = ‖P.fst‖ ^ 2 + ‖P.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 P

private theorem norm_fst_le (P : WithLp 2 (V × V)) : ‖P.fst‖ ≤ ‖P‖ :=
  le_of_sq_le_sq (by rw [nsq]; nlinarith [sq_nonneg ‖P.snd‖]) (norm_nonneg _)

private theorem norm_snd_le (P : WithLp 2 (V × V)) : ‖P.snd‖ ≤ ‖P‖ :=
  le_of_sq_le_sq (by rw [nsq]; nlinarith [sq_nonneg ‖P.fst‖]) (norm_nonneg _)

private theorem norm_le_add (P : WithLp 2 (V × V)) : ‖P‖ ≤ ‖P.fst‖ + ‖P.snd‖ :=
  le_of_sq_le_sq (by
    rw [nsq]
    nlinarith [mul_nonneg (norm_nonneg P.fst) (norm_nonneg P.snd)]) (by positivity)

variable [InnerProductSpace ℝ V] {S : Type*}

/-- The rotation of the two rows by the unit complex number `u` (any `u`: a similarity). -/
private def rot (u : ℂ) (P : WithLp 2 (V × V)) : WithLp 2 (V × V) :=
  pr (u.re • P.fst - u.im • P.snd) (u.im • P.fst + u.re • P.snd)

/-- The centre of the canonical pair in its own frame. -/
private noncomputable def cen (a : V) (ρ : ℝ) (χ : V) : WithLp 2 (V × V) := pr ((ρ / 4) • χ) a

/-- The difference of the canonical pair in its own frame. -/
private def dif (a : V) (ρ : ℝ) (χ : V) : WithLp 2 (V × V) := pr (ρ • a) χ

/-- The first datum: centre, half the difference, and the rest of the increment. -/
private noncomputable def cA (C D e : WithLp 2 (V × V)) : WithLp 2 (V × V) :=
  C + (1 / 2 : ℝ) • D + e

/-- The second datum. -/
private noncomputable def cB (C D e : WithLp 2 (V × V)) : WithLp 2 (V × V) :=
  C + (-(1 / 2) : ℝ) • D - e

/-- The two rows are linearly dependent. -/
private def Rk (R : WithLp 2 (V × V)) : Prop :=
  ∃ c s : ℝ, 0 < c ^ 2 + s ^ 2 ∧ c • R.fst + s • R.snd = 0

/-- Within `ε` of a pair of dependent rows of norm in `[7/8, 9/8]`. -/
private def Gd (ε : ℝ) (P : WithLp 2 (V × V)) : Prop :=
  ∃ R : WithLp 2 (V × V), Rk R ∧ ‖P - R‖ ≤ ε ∧ 7 / 8 ≤ ‖R‖ ∧ ‖R‖ ≤ 9 / 8

/-- The difference `D` in the frame `u`: first row `ρ a` with a unit vector `a`, second row
`χ`. -/
private def Tri (u : ℂ) (D : WithLp 2 (V × V)) (a : V) (ρ : ℝ) (χ : V) : Prop :=
  ‖u‖ = 1 ∧ ‖a‖ = 1 ∧ 0 ≤ ρ ∧ D = rot u (dif a ρ χ)

local macro "psimp" : tactic =>
  `(tactic| simp only [rot, cen, dif, pr_fst, pr_snd, WithLp.add_fst, WithLp.add_snd,
    WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst, WithLp.smul_snd, WithLp.neg_fst,
    WithLp.neg_snd, WithLp.zero_fst, WithLp.zero_snd, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.conj_re,
    Complex.conj_im])

private theorem norm_sq_comb (p q : ℝ) (x y : V) :
    ‖p • x + q • y‖ ^ 2 = p ^ 2 * ‖x‖ ^ 2 + 2 * p * q * inner ℝ x y + q ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

private theorem rot_add (u : ℂ) (P Q : WithLp 2 (V × V)) : rot u (P + Q) = rot u P + rot u Q :=
  pext (by psimp; module) (by psimp; module)

private theorem rot_smul (u : ℂ) (t : ℝ) (P : WithLp 2 (V × V)) : rot u (t • P) = t • rot u P :=
  pext (by psimp; module) (by psimp; module)

private theorem rot_sub_left (u w : ℂ) (P : WithLp 2 (V × V)) : rot (u - w) P = rot u P - rot w P :=
  pext (by psimp; module) (by psimp; module)

private theorem rot_mul (u w : ℂ) (P : WithLp 2 (V × V)) : rot u (rot w P) = rot (u * w) P :=
  pext (by psimp; module) (by psimp; module)

private theorem unit_sq {u : ℂ} (hu : ‖u‖ = 1) : u.re * u.re + u.im * u.im = 1 := by
  have := Complex.sq_norm u
  rw [Complex.normSq_apply, hu] at this
  linarith

private theorem rot_conj_left {u : ℂ} (hu : ‖u‖ = 1) (P : WithLp 2 (V × V)) :
    rot (conj u) (rot u P) = P := by
  have h := unit_sq hu
  refine pext ?_ ?_
  · psimp
    calc u.re • (u.re • P.fst - u.im • P.snd) - -u.im • (u.im • P.fst + u.re • P.snd)
        = (u.re * u.re + u.im * u.im) • P.fst := by module
      _ = P.fst := by rw [h, one_smul]
  · psimp
    calc -u.im • (u.re • P.fst - u.im • P.snd) + u.re • (u.im • P.fst + u.re • P.snd)
        = (u.re * u.re + u.im * u.im) • P.snd := by module
      _ = P.snd := by rw [h, one_smul]

private theorem rot_conj_right {u : ℂ} (hu : ‖u‖ = 1) (P : WithLp 2 (V × V)) :
    rot u (rot (conj u) P) = P := by
  have h := unit_sq hu
  refine pext ?_ ?_
  · psimp
    calc u.re • (u.re • P.fst - -u.im • P.snd) - u.im • (-u.im • P.fst + u.re • P.snd)
        = (u.re * u.re + u.im * u.im) • P.fst := by module
      _ = P.fst := by rw [h, one_smul]
  · psimp
    calc u.im • (u.re • P.fst - -u.im • P.snd) + u.re • (-u.im • P.fst + u.re • P.snd)
        = (u.re * u.re + u.im * u.im) • P.snd := by module
      _ = P.snd := by rw [h, one_smul]

private theorem norm_rot (u : ℂ) (P : WithLp 2 (V × V)) : ‖rot u P‖ = ‖u‖ * ‖P‖ := by
  have h : ‖rot u P‖ ^ 2 = (‖u‖ * ‖P‖) ^ 2 := by
    rw [nsq, mul_pow, nsq P, Complex.sq_norm, Complex.normSq_apply]
    psimp
    rw [sub_eq_add_neg, ← neg_smul, norm_sq_comb, norm_sq_comb]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

private theorem Rk_rot {u : ℂ} (hu : ‖u‖ = 1) {R : WithLp 2 (V × V)} (h : Rk R) : Rk (rot u R) := by
  obtain ⟨c, s, hcs, h0⟩ := h
  have h1 := unit_sq hu
  refine ⟨u.re * c - u.im * s, u.im * c + u.re * s, ?_, ?_⟩
  · have : (u.re * c - u.im * s) ^ 2 + (u.im * c + u.re * s) ^ 2 =
        (u.re * u.re + u.im * u.im) * (c ^ 2 + s ^ 2) := by ring
    rw [this, h1, one_mul]
    exact hcs
  · psimp
    calc (u.re * c - u.im * s) • (u.re • R.fst - u.im • R.snd) +
          (u.im * c + u.re * s) • (u.im • R.fst + u.re • R.snd)
        = (u.re * u.re + u.im * u.im) • (c • R.fst + s • R.snd) := by module
      _ = 0 := by rw [h0, smul_zero]

variable {u : ℂ} {D : WithLp 2 (V × V)} {a : V} {ρ : ℝ} {χ : V}

private theorem Tri.conj_eq (h : Tri u D a ρ χ) : rot (conj u) D = dif a ρ χ := by
  rw [h.2.2.2, rot_conj_left h.1]

private theorem Tri.norm_sq (h : Tri u D a ρ χ) : ‖D‖ ^ 2 = ρ ^ 2 + ‖χ‖ ^ 2 := by
  rw [h.2.2.2, norm_rot, h.1, one_mul, nsq]
  psimp
  rw [norm_smul, h.2.1, mul_one, Real.norm_eq_abs, sq_abs]

private theorem Tri.rho_le (h : Tri u D a ρ χ) : ρ ≤ ‖D‖ :=
  le_of_sq_le_sq (by rw [h.norm_sq]; nlinarith [sq_nonneg ‖χ‖]) (norm_nonneg _)

private theorem Tri.chi_le (h : Tri u D a ρ χ) : ‖χ‖ ≤ ‖D‖ :=
  le_of_sq_le_sq (by rw [h.norm_sq]; nlinarith [sq_nonneg ρ]) (norm_nonneg _)

private theorem tri_of (hu : ‖u‖ = 1) (hg : (rot (conj u) D).fst ≠ 0) :
    Tri u D (‖(rot (conj u) D).fst‖⁻¹ • (rot (conj u) D).fst) ‖(rot (conj u) D).fst‖
      (rot (conj u) D).snd := by
  have hn : ‖(rot (conj u) D).fst‖ ≠ 0 := norm_ne_zero_iff.2 hg
  refine ⟨hu, ?_, norm_nonneg _, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · have : dif (‖(rot (conj u) D).fst‖⁻¹ • (rot (conj u) D).fst) ‖(rot (conj u) D).fst‖
        (rot (conj u) D).snd = rot (conj u) D :=
      pext (by rw [dif, pr_fst, smul_smul, mul_inv_cancel₀ hn, one_smul]) rfl
    rw [this, rot_conj_right hu]

private theorem exists_tri (hu : ‖u‖ = 1) (hg : (rot (conj u) D).fst ≠ 0) :
    ∃ (a : V) (ρ : ℝ) (χ : V), Tri u D a ρ χ ∧ ρ = ‖(rot (conj u) D).fst‖ :=
  ⟨_, _, _, tri_of hu hg, rfl⟩

private theorem canon (ha : ‖a‖ = 1) (h : ρ ^ 2 + ‖χ‖ ^ 2 ≤ 1 / 16) {s : ℝ}
    (hs : s ^ 2 = 1 / 4) :
    Rk (cen a ρ χ + s • dif a ρ χ) ∧ 7 / 8 ≤ ‖cen a ρ χ + s • dif a ρ χ‖ ∧
      ‖cen a ρ χ + s • dif a ρ χ‖ ≤ 9 / 8 := by
  have hss : s * s = 1 / 4 := by rw [← sq]; exact hs
  have habs : |s| = 1 / 2 :=
    (pow_left_inj₀ (abs_nonneg s) (by norm_num) two_ne_zero).1 (by rw [sq_abs, hs]; norm_num)
  have ht0 := norm_nonneg χ
  have ht2 : ‖χ‖ ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg ρ]
  have ht : ‖χ‖ ≤ 1 / 4 := le_of_sq_le_sq (by linarith) (by norm_num)
  have e1 : (cen a ρ χ + s • dif a ρ χ).fst = (s * ρ) • (a + s • χ) := by
    psimp
    have : (ρ / 4) • χ = (s * s * ρ) • χ := by rw [hss]; congr 1; ring
    rw [this]
    module
  have e2 : (cen a ρ χ + s • dif a ρ χ).snd = a + s • χ := rfl
  have hw1 : ‖a + s • χ‖ ≤ 1 + ‖χ‖ / 2 := by
    calc ‖a + s • χ‖ ≤ ‖a‖ + ‖s • χ‖ := norm_add_le _ _
      _ = 1 + ‖χ‖ / 2 := by rw [ha, norm_smul, Real.norm_eq_abs, habs]; ring
  have hw2 : 1 - ‖χ‖ / 2 ≤ ‖a + s • χ‖ := by
    have := norm_sub_norm_le a (-(s • χ))
    rw [sub_neg_eq_add, norm_neg, ha, norm_smul, Real.norm_eq_abs, habs] at this
    linarith
  have hn : ‖cen a ρ χ + s • dif a ρ χ‖ ^ 2 = (ρ ^ 2 / 4 + 1) * ‖a + s • χ‖ ^ 2 := by
    rw [nsq, e1, e2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, hs]
    ring
  refine ⟨⟨1, -(s * ρ), by positivity, ?_⟩, ?_, ?_⟩
  · rw [e1, e2]
    module
  · have : ‖a + s • χ‖ ≤ ‖cen a ρ χ + s • dif a ρ χ‖ := by
      rw [← e2]
      exact norm_snd_le _
    linarith
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [hn]
    have hw0 := norm_nonneg (a + s • χ)
    have h1 : ‖a + s • χ‖ ^ 2 ≤ (1 + ‖χ‖ / 2) ^ 2 := pow_le_pow_left₀ hw0 hw1 2
    have h2 : ρ ^ 2 / 4 + 1 ≤ 65 / 64 - ‖χ‖ ^ 2 / 4 := by linarith
    have h3 : 0 ≤ 65 / 64 - ‖χ‖ ^ 2 / 4 := by linarith
    have t3 : ‖χ‖ ^ 3 ≤ 1 / 64 := by
      calc ‖χ‖ ^ 3 = ‖χ‖ * ‖χ‖ ^ 2 := by ring
        _ ≤ 1 / 4 * (1 / 16) := mul_le_mul ht ht2 (by positivity) (by norm_num)
        _ = 1 / 64 := by norm_num
    have hq : 0 ≤ 1 - ‖χ‖ / 16 - 17 * ‖χ‖ ^ 2 / 64 - ‖χ‖ ^ 3 / 16 := by linarith
    have key : (9 / 8 : ℝ) ^ 2 - (65 / 64 - ‖χ‖ ^ 2 / 4) * (1 + ‖χ‖ / 2) ^ 2 =
        (1 / 4 - ‖χ‖) * (1 - ‖χ‖ / 16 - 17 * ‖χ‖ ^ 2 / 64 - ‖χ‖ ^ 3 / 16) := by ring
    have h4 := mul_nonneg (sub_nonneg.2 ht) hq
    calc (ρ ^ 2 / 4 + 1) * ‖a + s • χ‖ ^ 2
        ≤ (65 / 64 - ‖χ‖ ^ 2 / 4) * (1 + ‖χ‖ / 2) ^ 2 := mul_le_mul h2 h1 (by positivity) h3
      _ ≤ (9 / 8) ^ 2 := by linarith

private theorem cen_lip {a' : V} {ρ' : ℝ} {χ' : V} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (hρ : 0 ≤ ρ)
    (hρ' : 0 ≤ ρ') (hρ4 : ρ' ≤ 1 / 4) (hχ : ‖χ‖ ≤ 1 / 4) :
    ‖cen a' ρ' χ' - cen a ρ χ‖ ≤ ‖a' - a‖ + 1 / 8 * ‖dif a' ρ' χ' - dif a ρ χ‖ := by
  have h1 : |ρ' - ρ| ≤ ‖dif a' ρ' χ' - dif a ρ χ‖ := by
    have := abs_norm_sub_norm_le (ρ' • a') (ρ • a)
    rw [norm_smul, norm_smul, ha, ha', Real.norm_of_nonneg hρ, Real.norm_of_nonneg hρ',
      mul_one, mul_one] at this
    exact this.trans (norm_fst_le (dif a' ρ' χ' - dif a ρ χ))
  have h2 : ‖χ' - χ‖ ≤ ‖dif a' ρ' χ' - dif a ρ χ‖ := norm_snd_le (dif a' ρ' χ' - dif a ρ χ)
  have e1 : (cen a' ρ' χ' - cen a ρ χ).fst = (ρ' / 4) • (χ' - χ) + ((ρ' - ρ) / 4) • χ := by
    psimp
    module
  have e2 : (cen a' ρ' χ' - cen a ρ χ).snd = a' - a := rfl
  have h3 : ‖(cen a' ρ' χ' - cen a ρ χ).fst‖ ≤ 1 / 8 * ‖dif a' ρ' χ' - dif a ρ χ‖ := by
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ρ' / 4), abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have i1 := mul_le_mul_of_nonneg_right hρ4 (norm_nonneg (χ' - χ))
    have i2 := mul_le_mul h1 hχ (norm_nonneg χ) (norm_nonneg (dif a' ρ' χ' - dif a ρ χ))
    linarith
  calc ‖cen a' ρ' χ' - cen a ρ χ‖
      ≤ ‖(cen a' ρ' χ' - cen a ρ χ).fst‖ + ‖(cen a' ρ' χ' - cen a ρ χ).snd‖ := norm_le_add _
    _ ≤ ‖a' - a‖ + 1 / 8 * ‖dif a' ρ' χ' - dif a ρ χ‖ := by rw [e2]; linarith

private theorem dir_lip_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a a' : F}
    {ρ ρ' m2 : ℝ} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (hm : m2 ≤ ρ * ρ') :
    m2 * ‖a' - a‖ ^ 2 ≤ ‖ρ' • a' - ρ • a‖ ^ 2 := by
  have hc : inner ℝ a' a ≤ 1 := by
    have := real_inner_le_norm a' a
    rwa [ha, ha', mul_one] at this
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, ha, ha', Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one,
    sq_abs, sq_abs]
  nlinarith [sq_nonneg (ρ' - ρ), mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hc)]

private theorem dir_lip {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a a' : F}
    {ρ ρ' μ : ℝ} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (hμ : 0 < μ) (hρ : μ ≤ ρ) (hρ' : μ ≤ ρ') :
    μ * ‖a' - a‖ ≤ ‖ρ' • a' - ρ • a‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  exact dir_lip_sq ha ha' (by rw [sq]; exact mul_le_mul hρ hρ' hμ.le (hμ.le.trans hρ))

private theorem unit_path {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a b : F}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : 0 ≤ inner ℝ a b) {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ ‖(1 - t) • a + t • b‖ ^ 2 ∧
      ‖‖(1 - t') • a + t' • b‖⁻¹ • ((1 - t') • a + t' • b) -
        ‖(1 - t) • a + t • b‖⁻¹ • ((1 - t) • a + t • b)‖ ≤ 2 * |t' - t| := by
  have low : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ ‖(1 - s) • a + s • b‖ ^ 2 := fun s hs => by
    rw [norm_sq_comb, ha, hb]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hs.1) hab, sq_nonneg (2 * s - 1)]
  refine ⟨low t ht, ?_⟩
  have h1 := low t ht
  have h2 := low t' ht'
  have p1 : 0 < ‖(1 - t) • a + t • b‖ := by
    by_contra hc
    have : ‖(1 - t) • a + t • b‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
    rw [this] at h1
    norm_num at h1
  have p2 : 0 < ‖(1 - t') • a + t' • b‖ := by
    by_contra hc
    have : ‖(1 - t') • a + t' • b‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
    rw [this] at h2
    norm_num at h2
  have u1 : ‖‖(1 - t) • a + t • b‖⁻¹ • ((1 - t) • a + t • b)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p1.ne']
  have u2 : ‖‖(1 - t') • a + t' • b‖⁻¹ • ((1 - t') • a + t' • b)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p2.ne']
  have hm : (1 / 2 : ℝ) ≤ ‖(1 - t) • a + t • b‖ * ‖(1 - t') • a + t' • b‖ := by
    by_contra hc
    have hc := not_le.1 hc
    have h3 := mul_pos p1 p2
    nlinarith [mul_le_mul h1 h2 (by norm_num) (by positivity)]
  have key := dir_lip_sq u1 u2 hm
  rw [smul_smul, smul_smul, mul_inv_cancel₀ p1.ne', mul_inv_cancel₀ p2.ne', one_smul,
    one_smul] at key
  have e : (1 - t') • a + t' • b - ((1 - t) • a + t • b) = (t' - t) • (b - a) := by module
  have hba : ‖b - a‖ ^ 2 ≤ 2 := by
    rw [norm_sub_sq_real, ha, hb, real_inner_comm]
    linarith
  rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at key
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left hba (sq_nonneg (t' - t))]

private theorem node_pair (hT : Tri u D a ρ χ) (hD : ‖D‖ ≤ 1 / 4) {s : ℝ} (hs : s ^ 2 = 1 / 4) :
    Rk (rot u (cen a ρ χ) + s • D) ∧ 7 / 8 ≤ ‖rot u (cen a ρ χ) + s • D‖ ∧
      ‖rot u (cen a ρ χ) + s • D‖ ≤ 9 / 8 := by
  have h16 : ρ ^ 2 + ‖χ‖ ^ 2 ≤ 1 / 16 := by
    rw [← hT.norm_sq]
    nlinarith [norm_nonneg D]
  obtain ⟨h1, h2, h3⟩ := canon hT.2.1 h16 hs
  have e : rot u (cen a ρ χ) + s • D = rot u (cen a ρ χ + s • dif a ρ χ) := by
    rw [rot_add, rot_smul, ← hT.2.2.2]
  rw [e, norm_rot, hT.1, one_mul]
  exact ⟨Rk_rot hT.1 h1, h2, h3⟩

private theorem near_node (hT : Tri u D a ρ χ) (hD : ‖D‖ ≤ 1 / 4) {s : ℝ} (hs : s ^ 2 = 1 / 4)
    {ε : ℝ} {P : WithLp 2 (V × V)} (hP : ‖P - (rot u (cen a ρ χ) + s • D)‖ ≤ ε) : Gd ε P :=
  ⟨_, (node_pair hT hD hs).1, hP, (node_pair hT hD hs).2.1, (node_pair hT hD hs).2.2⟩

private theorem node_move (Φ : S → WithLp 2 (V × V) → S) {η ε : ℝ} (hT : Tri u D a ρ χ)
    (hD : ‖D‖ ≤ 1 / 4) {e : WithLp 2 (V × V)} (he : ‖e‖ ≤ η) {C' D' e' : WithLp 2 (V × V)}
    (hD' : D' = D + (2 : ℝ) • (e - e')) {ℓ : ℝ} (hℓ : ‖C' - rot u (cen a ρ χ)‖ ≤ ℓ)
    (hℓε : η + ℓ ≤ ε) {A B : WithLp 2 (V × V)} {y₀ y : S} {L : ℝ}
    (h : Run Φ (Gd ε) A B y₀ (cA (rot u (cen a ρ χ)) D e) (cB (rot u (cen a ρ χ)) D e) y L) :
    ∃ y', Run Φ (Gd ε) A B y₀ (cA C' D' e') (cB C' D' e') y' (L + ℓ) := by
  have eA : cA C' D' e' = cA (rot u (cen a ρ χ)) D e + (C' - rot u (cen a ρ χ)) := by
    rw [hD']
    simp only [cA]
    module
  have eB : cB C' D' e' = cB (rot u (cen a ρ χ)) D e + (C' - rot u (cen a ρ χ)) := by
    rw [hD']
    simp only [cB]
    module
  rw [eA, eB]
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, ‖t • (C' - rot u (cen a ρ χ))‖ ≤ ℓ := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    have := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (C' - rot u (cen a ρ χ)))
    linarith
  refine ⟨_, Run.snoc (C' - rot u (cen a ρ χ)) (C' - rot u (cen a ρ χ)) h rfl
    (fun t ht => ⟨?_, ?_⟩) hℓ hℓ le_rfl⟩
  · apply near_node hT hD (s := 1 / 2) (by norm_num)
    have : cA (rot u (cen a ρ χ)) D e + t • (C' - rot u (cen a ρ χ)) -
        (rot u (cen a ρ χ) + (1 / 2 : ℝ) • D) = e + t • (C' - rot u (cen a ρ χ)) := by
      simp only [cA]
      module
    rw [this]
    linarith [norm_add_le e (t • (C' - rot u (cen a ρ χ))), hc t ht]
  · apply near_node hT hD (s := -(1 / 2)) (by norm_num)
    have : cB (rot u (cen a ρ χ)) D e + t • (C' - rot u (cen a ρ χ)) -
        (rot u (cen a ρ χ) + (-(1 / 2) : ℝ) • D) = -e + t • (C' - rot u (cen a ρ χ)) := by
      simp only [cB]
      module
    rw [this]
    linarith [norm_add_le (-e) (t • (C' - rot u (cen a ρ χ))), hc t ht, norm_neg e]

private theorem kick_move (Φ : S → WithLp 2 (V × V) → S) {η ε : ℝ} (hT : Tri u D a ρ χ)
    (hD : ‖D‖ ≤ 1 / 4) {z : WithLp 2 (V × V)} (hz : ‖z‖ ≤ η) (hηε : η ≤ ε)
    {A B : WithLp 2 (V × V)} {y₀ y : S} {L : ℝ} (hΦ : Φ y z = Φ y (-z))
    (h : Run Φ (Gd ε) A B y₀ (cA (rot u (cen a ρ χ)) D 0) (cB (rot u (cen a ρ χ)) D 0) y L) :
    Run Φ (Gd ε) A B y₀ (cA (rot u (cen a ρ χ)) D z) (cB (rot u (cen a ρ χ)) D z) (Φ y z)
      (L + η) := by
  have eA : cA (rot u (cen a ρ χ)) D z = cA (rot u (cen a ρ χ)) D 0 + z := by
    simp only [cA]
    module
  have eB : cB (rot u (cen a ρ χ)) D z = cB (rot u (cen a ρ χ)) D 0 + -z := by
    simp only [cB]
    module
  rw [eA, eB]
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, ‖t • z‖ ≤ ε := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    have := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
    linarith
  refine Run.snoc z (-z) h hΦ (fun t ht => ⟨?_, ?_⟩) hz (by rwa [norm_neg]) le_rfl
  · apply near_node hT hD (s := 1 / 2) (by norm_num)
    have : cA (rot u (cen a ρ χ)) D 0 + t • z - (rot u (cen a ρ χ) + (1 / 2 : ℝ) • D) =
        t • z := by
      simp only [cA]
      module
    rw [this]
    exact hc t ht
  · apply near_node hT hD (s := -(1 / 2)) (by norm_num)
    have : cB (rot u (cen a ρ χ)) D 0 + t • -z - (rot u (cen a ρ χ) + (-(1 / 2) : ℝ) • D) =
        -(t • z) := by
      simp only [cB]
      module
    rw [this, norm_neg]
    exact hc t ht

variable {u' : ℂ} {D' : WithLp 2 (V × V)} {a' : V} {ρ' : ℝ} {χ' : V}

private theorem rot_sub (u : ℂ) (P Q : WithLp 2 (V × V)) : rot u (P - Q) = rot u P - rot u Q :=
  pext (by psimp; module) (by psimp; module)

private theorem Tri.rho_eq (h : Tri u D a ρ χ) : ρ = ‖(rot (conj u) D).fst‖ := by
  rw [h.conj_eq]
  change ρ = ‖ρ • a‖
  rw [norm_smul, h.2.1, mul_one, Real.norm_of_nonneg h.2.2.1]

private theorem norm_cen_le (ha : ‖a‖ = 1) (hρ : 0 ≤ ρ) (hρ4 : ρ ≤ 1 / 4) (hχ : ‖χ‖ ≤ 1 / 4) :
    ‖cen a ρ χ‖ ≤ 65 / 64 := by
  refine (norm_le_add _).trans ?_
  change ‖(ρ / 4) • χ‖ + ‖a‖ ≤ 65 / 64
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ha]
  nlinarith [mul_le_mul hρ4 hχ (norm_nonneg χ) (by norm_num : (0 : ℝ) ≤ 1 / 4)]

private theorem Tri.norm_dif_sub (hT : Tri u D a ρ χ) (hT' : Tri u D' a' ρ' χ') :
    ‖dif a' ρ' χ' - dif a ρ χ‖ = ‖D' - D‖ := by
  rw [← hT.conj_eq, ← hT'.conj_eq, ← rot_sub, norm_rot, Complex.norm_conj, hT.1, one_mul]

private theorem cen_chord (hT : Tri u D a ρ χ) (hT' : Tri u D' a' ρ' χ') (hD : ‖D‖ ≤ 1 / 4)
    (hD' : ‖D'‖ ≤ 1 / 4) :
    ‖rot u (cen a' ρ' χ') - rot u (cen a ρ χ)‖ ≤ ‖a' - a‖ + 1 / 8 * ‖D' - D‖ := by
  rw [← rot_sub, norm_rot, hT.1, one_mul, ← hT.norm_dif_sub hT']
  exact cen_lip hT.2.1 hT'.2.1 hT.2.2.1 hT'.2.2.1 (hT'.rho_le.trans hD') (hT.chi_le.trans hD)

private theorem dir_le (hT : Tri u D a ρ χ) (hT' : Tri u D' a' ρ' χ') {μ : ℝ} (hμ : 0 < μ)
    (hρ : μ ≤ ρ) (hρ' : μ ≤ ρ') : ‖a' - a‖ ≤ ‖D' - D‖ / μ := by
  rw [le_div_iff₀ hμ, mul_comm, ← hT.norm_dif_sub hT']
  exact (dir_lip hT.2.1 hT'.2.1 hμ hρ hρ').trans (norm_fst_le (dif a' ρ' χ' - dif a ρ χ))

private theorem frame_chord (hT : Tri u D a ρ χ) (hT' : Tri u' D a' ρ' χ') (hD : ‖D‖ ≤ 1 / 4)
    {μ : ℝ} (hμ : 0 < μ) (hρ : μ ≤ ρ) (hρ' : μ ≤ ρ') :
    ‖rot u' (cen a' ρ' χ') - rot u (cen a ρ χ)‖ ≤
      ‖u' - u‖ * (65 / 64 + (1 / μ + 1 / 8) * ‖D‖) := by
  have e : rot u' (cen a' ρ' χ') - rot u (cen a ρ χ) =
      rot (u' - u) (cen a' ρ' χ') + rot u (cen a' ρ' χ' - cen a ρ χ) := by
    rw [rot_sub_left, rot_sub]
    abel
  have hΔ : ‖dif a' ρ' χ' - dif a ρ χ‖ = ‖u' - u‖ * ‖D‖ := by
    rw [← hT.conj_eq, ← hT'.conj_eq, ← rot_sub_left, norm_rot,
      ← map_sub (starRingEnd ℂ) u' u, Complex.norm_conj]
  have h1 := cen_lip (χ' := χ') hT.2.1 hT'.2.1 hT.2.2.1 hT'.2.2.1 (hT'.rho_le.trans hD)
    (hT.chi_le.trans hD)
  have h2 : μ * ‖a' - a‖ ≤ ‖dif a' ρ' χ' - dif a ρ χ‖ :=
    (dir_lip hT.2.1 hT'.2.1 hμ hρ hρ').trans (norm_fst_le (dif a' ρ' χ' - dif a ρ χ))
  have h3 := norm_cen_le hT'.2.1 hT'.2.2.1 (hT'.rho_le.trans hD) (hT'.chi_le.trans hD)
  have h4 : ‖a' - a‖ ≤ 1 / μ * (‖u' - u‖ * ‖D‖) := by
    rw [← hΔ, one_div, ← div_eq_inv_mul, le_div_iff₀ hμ, mul_comm]
    exact h2
  rw [e]
  calc ‖rot (u' - u) (cen a' ρ' χ') + rot u (cen a' ρ' χ' - cen a ρ χ)‖
      ≤ ‖rot (u' - u) (cen a' ρ' χ')‖ + ‖rot u (cen a' ρ' χ' - cen a ρ χ)‖ := norm_add_le _ _
    _ = ‖u' - u‖ * ‖cen a' ρ' χ'‖ + ‖cen a' ρ' χ' - cen a ρ χ‖ := by
        rw [norm_rot, norm_rot, hT.1, one_mul]
    _ ≤ ‖u' - u‖ * (65 / 64) + (1 / μ * (‖u' - u‖ * ‖D‖) + 1 / 8 * (‖u' - u‖ * ‖D‖)) := by
        have := mul_le_mul_of_nonneg_left h3 (norm_nonneg (u' - u))
        rw [hΔ] at h1
        linarith
    _ = ‖u' - u‖ * (65 / 64 + (1 / μ + 1 / 8) * ‖D‖) := by ring

private theorem frame_step (Φ : S → WithLp 2 (V × V) → S) {η ε : ℝ} (hT : Tri u D a ρ χ)
    (hT' : Tri u' D a' ρ' χ') (hD : ‖D‖ ≤ 1 / 4) {μ : ℝ} (hμ : 0 < μ) (hρ : μ ≤ ρ)
    (hρ' : μ ≤ ρ') {e : WithLp 2 (V × V)} (he : ‖e‖ ≤ η) {ℓ : ℝ}
    (hℓ : ‖u' - u‖ * (65 / 64 + (1 / μ + 1 / 8) * ‖D‖) ≤ ℓ) (hℓε : η + ℓ ≤ ε)
    {A B : WithLp 2 (V × V)} {y₀ y : S} {L : ℝ}
    (h : Run Φ (Gd ε) A B y₀ (cA (rot u (cen a ρ χ)) D e) (cB (rot u (cen a ρ χ)) D e) y L) :
    ∃ y', Run Φ (Gd ε) A B y₀ (cA (rot u' (cen a' ρ' χ')) D e)
      (cB (rot u' (cen a' ρ' χ')) D e) y' (L + ℓ) :=
  node_move Φ hT hD he (by module) ((frame_chord hT hT' hD hμ hρ hρ').trans hℓ) hℓε h

private theorem conj_mul_cancel {u : ℂ} (hu : ‖u‖ = 1) (p : ℂ) : conj (u * p) * u = conj p := by
  have h := unit_sq hu
  apply Complex.ext
  · simp only [map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination p.re * h
  · simp only [map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination (-p.im) * h

private theorem swap_fst (hT : Tri u D a ρ χ) (p : ℂ) :
    (rot (conj (u * p)) D).fst = (p.re * ρ) • a + p.im • χ := by
  have : rot (conj (u * p)) D = rot (conj p) (dif a ρ χ) := by
    rw [hT.2.2.2, rot_mul, conj_mul_cancel hT.1]
  rw [this]
  psimp
  module

private theorem swap_gam (hT : Tri u D a ρ χ) {p : ℂ} (hp : ‖p‖ = 1) (hre : 0 ≤ p.re)
    (him : 0 ≤ p.im * inner ℝ a χ) (hχ : ρ ≤ ‖χ‖) : ρ ≤ ‖(rot (conj (u * p)) D).fst‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [swap_fst hT, norm_sq_comb, hT.2.1]
  have h1 := unit_sq hp
  have hρ := hT.2.2.1
  have h2 : ρ ^ 2 ≤ ‖χ‖ ^ 2 := pow_le_pow_left₀ hρ hχ 2
  have h3 : ρ ^ 2 = ρ ^ 2 * (p.re * p.re + p.im * p.im) := by rw [h1, mul_one]
  nlinarith [mul_nonneg (mul_nonneg hre hρ) him, mul_le_mul_of_nonneg_left h2 (sq_nonneg p.im)]

private theorem swap_run (Φ : S → WithLp 2 (V × V) → S) {η ε : ℝ} (hηε : η < ε)
    (hT : Tri u D a ρ χ) (hD : ‖D‖ ≤ 1 / 4) (h6 : ‖D‖ ≤ 6 * ρ) (h4 : 4 * ρ < ‖D‖)
    {e : WithLp 2 (V × V)} (he : ‖e‖ ≤ η) {A B : WithLp 2 (V × V)} {y₀ y : S} {L : ℝ}
    (h : Run Φ (Gd ε) A B y₀ (cA (rot u (cen a ρ χ)) D e) (cB (rot u (cen a ρ χ)) D e) y L) :
    ∃ (u' : ℂ) (a' : V) (ρ' : ℝ) (χ' : V) (y' : S), Tri u' D a' ρ' χ' ∧
      24 / 25 * ‖D‖ ≤ ρ' ∧
      Run Φ (Gd ε) A B y₀ (cA (rot u' (cen a' ρ' χ')) D e) (cB (rot u' (cen a' ρ' χ')) D e) y'
        (L + 141 / 10) := by
  have hρ0 := hT.2.2.1
  have hN : 0 < ‖D‖ := by linarith
  have hρ : 0 < ρ := by linarith
  have hsq := hT.norm_sq
  have hN2 : (4 * ρ) ^ 2 ≤ ‖D‖ ^ 2 := pow_le_pow_left₀ (by linarith) h4.le 2
  have hχ1 : ρ ≤ ‖χ‖ := le_of_sq_le_sq (by nlinarith) (norm_nonneg _)
  have hχ2 : 24 / 25 * ‖D‖ ≤ ‖χ‖ := le_of_sq_le_sq (by nlinarith) (norm_nonneg _)
  obtain ⟨σ, hσ2, hσi⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ 0 ≤ σ * inner ℝ a χ := by
    rcases le_total 0 (inner ℝ a χ) with h0 | h0
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  obtain ⟨b, hbre, hbim⟩ : ∃ b : ℂ, b.re = 0 ∧ b.im = σ := ⟨⟨0, σ⟩, rfl, rfl⟩
  have hb1 : ‖b‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by
    rw [Complex.sq_norm, Complex.normSq_apply, hbre, hbim, hσ2]
    norm_num)
  have hab : 0 ≤ inner ℝ (1 : ℂ) b := by
    rw [Complex.inner, map_one, mul_one, hbre]
  have hqre : ∀ s : ℝ, (‖(1 - s) • (1 : ℂ) + s • b‖⁻¹ • ((1 - s) • (1 : ℂ) + s • b)).re =
      ‖(1 - s) • (1 : ℂ) + s • b‖⁻¹ * (1 - s) := fun s => by
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.one_re, hbre]
    ring
  have hqim : ∀ s : ℝ, (‖(1 - s) • (1 : ℂ) + s • b‖⁻¹ • ((1 - s) • (1 : ℂ) + s • b)).im =
      ‖(1 - s) • (1 : ℂ) + s • b‖⁻¹ * (s * σ) := fun s => by
    simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul, Complex.one_im, hbim]
    ring
  have hq0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < ‖(1 - s) • (1 : ℂ) + s • b‖ := fun s hs => by
    have h1 := (unit_path norm_one hb1 hab hs hs).1
    by_contra hc
    have : ‖(1 - s) • (1 : ℂ) + s • b‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
    rw [this] at h1
    norm_num at h1
  have hp1 : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖‖(1 - s) • (1 : ℂ) + s • b‖⁻¹ • ((1 - s) • (1 : ℂ) + s • b)‖ = 1 := fun s hs => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hq0 s hs).ne']
  -- the triples along the path of frames
  have ex : ∀ s ∈ Icc (0 : ℝ) 1, ∃ (a' : V) (ρ' : ℝ) (χ' : V),
      Tri (u * (‖(1 - s) • (1 : ℂ) + s • b‖⁻¹ • ((1 - s) • (1 : ℂ) + s • b))) D a' ρ' χ' ∧
        ρ ≤ ρ' := fun s hs => by
    have hg := swap_gam hT (hp1 s hs)
      (by rw [hqre]; exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (sub_nonneg.2 hs.2))
      (by
        rw [hqim, mul_assoc, mul_assoc]
        exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (mul_nonneg hs.1 hσi)) hχ1
    obtain ⟨a', ρ', χ', hT', hρ'⟩ := exists_tri (D := D)
      (u := u * (‖(1 - s) • (1 : ℂ) + s • b‖⁻¹ • ((1 - s) • (1 : ℂ) + s • b)))
      (by rw [norm_mul, hT.1, hp1 s hs, one_mul])
      (fun h0 => by rw [h0, norm_zero] at hg; linarith)
    exact ⟨a', ρ', χ', hT', by rw [hρ']; exact hg⟩
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℕ, 0 < m ∧ 141 / 10 ≤ (ε - η) * m := by
    obtain ⟨m, hm⟩ := exists_nat_ge (141 / 10 / (ε - η))
    have hpos : 0 < ε - η := sub_pos.2 hηε
    rw [div_le_iff₀ hpos] at hm
    refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    push_cast
    nlinarith
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  have hs : ∀ k : ℕ, k ≤ m → (k : ℝ) / m ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, by rw [div_le_one hmR]; exact_mod_cast hk⟩
  have ex' : ∀ k : ℕ, k ≤ m → ∃ (a' : V) (ρ' : ℝ) (χ' : V),
      Tri (u * (‖(1 - (k : ℝ) / m) • (1 : ℂ) + ((k : ℝ) / m) • b‖⁻¹ •
        ((1 - (k : ℝ) / m) • (1 : ℂ) + ((k : ℝ) / m) • b))) D a' ρ' χ' ∧ ρ ≤ ρ' :=
    fun k hk => ex _ (hs k hk)
  choose ak ρk χk hTk hρk using ex'
  have hℓε : η + 141 / 10 / m ≤ ε := by
    have : 141 / 10 / (m : ℝ) ≤ ε - η := by
      rw [div_le_iff₀ hmR]
      exact hm
    linarith
  have hfac : 65 / 64 + (1 / ρ + 1 / 8) * ‖D‖ ≤ 141 / 20 := by
    have : ‖D‖ / ρ ≤ 6 := by
      rw [div_le_iff₀ hρ]
      exact h6
    have e : (1 / ρ + 1 / 8) * ‖D‖ = ‖D‖ / ρ + ‖D‖ / 8 := by ring
    rw [e]
    linarith
  have main : ∀ k : ℕ, ∀ hk : k ≤ m, ∃ y' : S, Run Φ (Gd ε) A B y₀
      (cA (rot (u * (‖(1 - (k : ℝ) / m) • (1 : ℂ) + ((k : ℝ) / m) • b‖⁻¹ •
        ((1 - (k : ℝ) / m) • (1 : ℂ) + ((k : ℝ) / m) • b))) (cen (ak k hk) (ρk k hk) (χk k hk)))
        D e)
      (cB (rot (u * (‖(1 - (k : ℝ) / m) • (1 : ℂ) + ((k : ℝ) / m) • b‖⁻¹ •
        ((1 - (k : ℝ) / m) • (1 : ℂ) + ((k : ℝ) / m) • b))) (cen (ak k hk) (ρk k hk) (χk k hk)))
        D e) y' (L + k * (141 / 10 / m)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have e0 : u * (‖(1 - ((0 : ℕ) : ℝ) / m) • (1 : ℂ) + (((0 : ℕ) : ℝ) / m) • b‖⁻¹ •
          ((1 - ((0 : ℕ) : ℝ) / m) • (1 : ℂ) + (((0 : ℕ) : ℝ) / m) • b)) - u = 0 := by
        simp
      obtain ⟨y', hy'⟩ := frame_step Φ hT (hTk 0 hk) hD hρ le_rfl (hρk 0 hk) he (ℓ := 0)
        (by rw [e0, norm_zero, zero_mul]) (by linarith) h
      exact ⟨y', hy'.mono (by simp)⟩
    | succ k ih =>
      intro hk
      obtain ⟨y1, h1⟩ := ih (Nat.le_of_succ_le hk)
      have hstep := (unit_path norm_one hb1 hab (hs k (Nat.le_of_succ_le hk))
        (hs (k + 1) hk)).2
      have hdt : |((k + 1 : ℕ) : ℝ) / m - (k : ℝ) / m| = 1 / m := by
        rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
      rw [hdt] at hstep
      obtain ⟨y', hy'⟩ := frame_step Φ (hTk k (Nat.le_of_succ_le hk)) (hTk (k + 1) hk) hD hρ
        (hρk k _) (hρk (k + 1) hk) he (ℓ := 141 / 10 / m) (by
          rw [← mul_sub, norm_mul, hT.1, one_mul]
          calc _ ≤ 2 * (1 / (m : ℝ)) * (141 / 20) :=
                mul_le_mul hstep hfac (by positivity) (by positivity)
            _ = 141 / 10 / m := by ring) hℓε h1
      exact ⟨y', hy'.mono (le_of_eq (by push_cast; ring))⟩
  obtain ⟨y', hy'⟩ := main m le_rfl
  refine ⟨_, ak m le_rfl, ρk m le_rfl, χk m le_rfl, y', hTk m le_rfl, ?_, hy'.mono (le_of_eq ?_)⟩
  · have hre : (‖(1 - (m : ℝ) / m) • (1 : ℂ) + ((m : ℝ) / m) • b‖⁻¹ •
        ((1 - (m : ℝ) / m) • (1 : ℂ) + ((m : ℝ) / m) • b)).re = 0 := by
      rw [hqre, div_self hmR.ne', sub_self, mul_zero]
    have h1 := unit_sq (hp1 _ (hs m le_rfl))
    rw [hre, zero_mul, zero_add, ← sq] at h1
    have h2 := (hTk m le_rfl).rho_eq
    rw [swap_fst hT, hre, zero_mul, zero_smul, zero_add, norm_smul, Real.norm_eq_abs] at h2
    apply le_of_sq_le_sq _ ((hTk m le_rfl).2.2.1)
    rw [h2, mul_pow, mul_pow, sq_abs, h1, one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hχ2 2
  · rw [mul_div_cancel₀ _ hmR.ne']

private theorem Tri.smul (hT : Tri u D a ρ χ) {t : ℝ} (ht : 0 ≤ t) :
    Tri u (t • D) a (t * ρ) (t • χ) := by
  refine ⟨hT.1, hT.2.1, mul_nonneg ht hT.2.2.1, ?_⟩
  have : dif a (t * ρ) (t • χ) = t • dif a ρ χ :=
    pext (by change (t * ρ) • a = t • ρ • a; rw [mul_smul]) rfl
  rw [this, rot_smul, ← hT.2.2.2]

private theorem tri_zero (hu : ‖u‖ = 1) {w : V} (hw : ‖w‖ = 1) :
    Tri u (0 : WithLp 2 (V × V)) w 0 0 := by
  refine ⟨hu, hw, le_rfl, ?_⟩
  have h1 : dif w 0 (0 : V) = 0 := pext (zero_smul ℝ w) rfl
  rw [h1]
  exact (pext (by psimp; simp) (by psimp; simp)).symm

private theorem cen_zero (w : V) : cen w 0 (0 : V) = pr 0 w :=
  pext (by change ((0 : ℝ) / 4) • (0 : V) = 0; simp) rfl

omit [InnerProductSpace ℝ V] in
private theorem norm_pr_zero (w : V) : ‖pr (0 : V) w‖ = ‖w‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by
    rw [nsq]
    change ‖(0 : V)‖ ^ 2 + ‖w‖ ^ 2 = ‖w‖ ^ 2
    rw [norm_zero]
    ring)

private theorem norm_one_of {p : ℂ} (h : p.re * p.re + p.im * p.im = 1) : ‖p‖ = 1 :=
  (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by
    rw [Complex.sq_norm, Complex.normSq_apply, h]
    norm_num)

private theorem cinner (w z : ℂ) : inner ℝ w z = w.re * z.re + w.im * z.im := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem rot_conj_fst (p : ℂ) (f : WithLp 2 (V × V)) :
    (rot (conj p) f).fst = p.re • f.fst + p.im • f.snd := by
  change (conj p).re • f.fst - (conj p).im • f.snd = _
  rw [Complex.conj_im, Complex.conj_re, neg_smul, sub_neg_eq_add]

private theorem rot_conj_snd (p : ℂ) (f : WithLp 2 (V × V)) :
    (rot (conj p) f).snd = (-p.im) • f.fst + p.re • f.snd := by
  change (conj p).im • f.fst + (conj p).re • f.snd = _
  rw [Complex.conj_im, Complex.conj_re]

private theorem norm_le_norm_add_smul {D z : WithLp 2 (V × V)} (hin : 0 ≤ inner ℝ D z) {s : ℝ}
    (hs : 0 ≤ s) : ‖D‖ ≤ ‖D + s • z‖ :=
  le_of_sq_le_sq (by
    rw [norm_add_sq_real, real_inner_smul_right]
    nlinarith [sq_nonneg ‖s • z‖, mul_nonneg hs hin]) (norm_nonneg _)

private theorem lift_tri (hT : Tri u D a ρ χ) {Δ : WithLp 2 (V × V)} {δ : ℝ} (hΔ : ‖Δ‖ ≤ δ)
    (hδ : δ < ρ) : ∃ (a' : V) (ρ' : ℝ) (χ' : V), Tri u (D + Δ) a' ρ' χ' ∧ ρ - δ ≤ ρ' := by
  have hc : ‖conj u‖ = 1 := by rw [Complex.norm_conj]; exact hT.1
  have e : (rot (conj u) (D + Δ)).fst = ρ • a + (rot (conj u) Δ).fst := by
    rw [rot_add, hT.conj_eq]
    rfl
  have h1 : ‖(rot (conj u) Δ).fst‖ ≤ δ :=
    (norm_fst_le _).trans (by rw [norm_rot, hc, one_mul]; exact hΔ)
  have h2 : ρ - δ ≤ ‖(rot (conj u) (D + Δ)).fst‖ := by
    rw [e]
    have := norm_sub_norm_le (ρ • a) (-(rot (conj u) Δ).fst)
    rw [sub_neg_eq_add, norm_neg, norm_smul, hT.2.1, mul_one,
      Real.norm_of_nonneg hT.2.2.1] at this
    linarith
  exact ⟨_, _, _, tri_of hT.1 (fun h0 => by rw [h0, norm_zero] at h2; linarith), h2⟩

private theorem lift_step (Φ : S → WithLp 2 (V × V) → S) {η ε : ℝ} (hT : Tri u D a ρ χ)
    (hD : ‖D‖ ≤ 1 / 4) {e e' : WithLp 2 (V × V)} (he : ‖e‖ ≤ η) {δ : ℝ}
    (hΔ : ‖(2 : ℝ) • (e - e')‖ ≤ δ) (hN : 0 < ‖D‖) (hδ : 20 * δ ≤ ‖D‖) (h4 : ‖D‖ ≤ 4 * ρ)
    (hD' : ‖D + (2 : ℝ) • (e - e')‖ ≤ 1 / 4) (hfine : η + (5 / ‖D‖ + 1 / 8) * δ ≤ ε)
    {A B : WithLp 2 (V × V)} {y₀ y : S} {L : ℝ}
    (h : Run Φ (Gd ε) A B y₀ (cA (rot u (cen a ρ χ)) D e) (cB (rot u (cen a ρ χ)) D e) y L) :
    ∃ (a' : V) (ρ' : ℝ) (χ' : V) (y' : S), Tri u (D + (2 : ℝ) • (e - e')) a' ρ' χ' ∧
      ρ - δ ≤ ρ' ∧
      Run Φ (Gd ε) A B y₀ (cA (rot u (cen a' ρ' χ')) (D + (2 : ℝ) • (e - e')) e')
        (cB (rot u (cen a' ρ' χ')) (D + (2 : ℝ) • (e - e')) e') y'
        (L + (5 / ‖D‖ + 1 / 8) * δ) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hΔ
  obtain ⟨a', ρ', χ', hT', hρ'⟩ := lift_tri hT hΔ (by linarith)
  have hμ : 0 < ‖D‖ / 5 := by positivity
  have e1 : D + (2 : ℝ) • (e - e') - D = (2 : ℝ) • (e - e') := add_sub_cancel_left _ _
  have h1 := cen_chord hT hT' hD hD'
  have h2 := dir_le hT hT' hμ (by linarith) (by linarith)
  rw [e1] at h1 h2
  have hN' := hN.ne'
  have e2 : ‖(2 : ℝ) • (e - e')‖ / (‖D‖ / 5) = 5 / ‖D‖ * ‖(2 : ℝ) • (e - e')‖ := by
    field_simp
  have h3 : 5 / ‖D‖ * ‖(2 : ℝ) • (e - e')‖ ≤ 5 / ‖D‖ * δ :=
    mul_le_mul_of_nonneg_left hΔ (by positivity)
  rw [e2] at h2
  have hch : ‖rot u (cen a' ρ' χ') - rot u (cen a ρ χ)‖ ≤ (5 / ‖D‖ + 1 / 8) * δ := by
    have e3 : (5 / ‖D‖ + 1 / 8) * δ = 5 / ‖D‖ * δ + 1 / 8 * δ := by ring
    rw [e3]
    linarith
  obtain ⟨y', hy'⟩ := node_move Φ hT hD he rfl hch hfine h
  exact ⟨a', ρ', χ', y', hT', hρ', hy'⟩

private theorem pot_step {N N' δ ρ₁ ρ' : ℝ} (hN : 0 < N) (hδ0 : 0 ≤ δ) (hδ : 20 * δ ≤ N)
    (hN4 : N ≤ 1 / 4) (h4 : N ≤ 4 * ρ₁) (hρN : ρ₁ ≤ N) (hρ' : ρ₁ - δ ≤ ρ') (hN' : 0 < N')
    (hNN : N' ≤ N + δ) :
    (5 / N + 1 / 8) * δ + 20 * (ρ₁ / N) ≤ 20 * (ρ' / N') + 46 * (δ / N) ∧ N' ≤ 6 * ρ' := by
  have key : (ρ₁ - 2 * δ) / N ≤ ρ' / N' := by
    rw [div_le_div_iff₀ hN hN']
    nlinarith [mul_le_mul_of_nonneg_left hNN (by linarith : 0 ≤ ρ₁ - 2 * δ),
      mul_le_mul_of_nonneg_right hρ' hN.le, mul_nonneg hδ0 (sub_nonneg.2 hρN), sq_nonneg δ]
  have h8 : δ / 8 ≤ δ / N := div_le_div_of_nonneg_left hδ0 hN (by linarith)
  have e1 : (5 / N + 1 / 8) * δ = 5 * (δ / N) + δ / 8 := by ring
  have e2 : (ρ₁ - 2 * δ) / N = ρ₁ / N - 2 * (δ / N) := by ring
  rw [e2] at key
  exact ⟨by rw [e1]; linarith, by linarith⟩

private theorem micro_step (Φ : S → WithLp 2 (V × V) → S) {η ε : ℝ} (hηε : η < ε)
    (hT : Tri u D a ρ χ) (hD : ‖D‖ ≤ 1 / 4) {e e' : WithLp 2 (V × V)} (he : ‖e‖ ≤ η)
    {δ : ℝ} (hΔ : ‖(2 : ℝ) • (e - e')‖ ≤ δ) (hN : 0 < ‖D‖) (hδ : 20 * δ ≤ ‖D‖)
    (h6 : ‖D‖ ≤ 6 * ρ) (hD' : ‖D + (2 : ℝ) • (e - e')‖ ≤ 1 / 4)
    (hfine : η + (5 / ‖D‖ + 1 / 8) * δ ≤ ε) {A B : WithLp 2 (V × V)} {y₀ y : S} {L : ℝ}
    (h : Run Φ (Gd ε) A B y₀ (cA (rot u (cen a ρ χ)) D e) (cB (rot u (cen a ρ χ)) D e) y L) :
    ∃ (u' : ℂ) (a' : V) (ρ' : ℝ) (χ' : V) (y' : S) (L' : ℝ),
      Tri u' (D + (2 : ℝ) • (e - e')) a' ρ' χ' ∧ ‖D + (2 : ℝ) • (e - e')‖ ≤ 6 * ρ' ∧
      Run Φ (Gd ε) A B y₀ (cA (rot u' (cen a' ρ' χ')) (D + (2 : ℝ) • (e - e')) e')
        (cB (rot u' (cen a' ρ' χ')) (D + (2 : ℝ) • (e - e')) e') y' L' ∧
      L' + 20 * (ρ / ‖D‖) ≤ L + 20 * (ρ' / ‖D + (2 : ℝ) • (e - e')‖) + 46 * (δ / ‖D‖) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hΔ
  have hNN : ‖D + (2 : ℝ) • (e - e')‖ ≤ ‖D‖ + δ := (norm_add_le _ _).trans (by linarith)
  by_cases h4 : ‖D‖ ≤ 4 * ρ
  · obtain ⟨a', ρ', χ', y', hT', hρ', hR⟩ := lift_step Φ hT hD he hΔ hN hδ h4 hD' hfine h
    have hpos : 0 < ‖D + (2 : ℝ) • (e - e')‖ := lt_of_lt_of_le (by linarith) hT'.rho_le
    obtain ⟨p1, p2⟩ := pot_step hN hδ0 hδ hD h4 hT.rho_le hρ' hpos hNN
    exact ⟨u, a', ρ', χ', y', _, hT', p2, hR, by linarith⟩
  · have h4 := not_le.1 h4
    obtain ⟨u1, a1, ρ1, χ1, y1, hT1, hρ1, hR1⟩ := swap_run Φ hηε hT hD h6 h4 he h
    have h41 : ‖D‖ ≤ 4 * ρ1 := by linarith
    obtain ⟨a', ρ', χ', y', hT', hρ', hR⟩ := lift_step Φ hT1 hD he hΔ hN hδ h41 hD' hfine hR1
    have hpos : 0 < ‖D + (2 : ℝ) • (e - e')‖ := lt_of_lt_of_le (by linarith) hT'.rho_le
    obtain ⟨p1, p2⟩ := pot_step hN hδ0 hδ hD h41 hT1.rho_le hρ' hpos hNN
    have q1 : ρ / ‖D‖ ≤ 1 / 4 := by
      rw [div_le_iff₀ hN]
      linarith
    have q2 : 24 / 25 ≤ ρ1 / ‖D‖ := by
      rw [le_div_iff₀ hN]
      exact hρ1
    exact ⟨u1, a', ρ', χ', y', _, hT', p2, hR, by linarith⟩

private theorem round_run (Φ : S → WithLp 2 (V × V) → S) {η ε : ℝ} (hη : 0 < η) (hηε : η < ε)
    (hT : Tri u D a ρ χ) (hDlo : 2 * η ≤ ‖D‖) (hDhi : ‖D‖ ≤ 1 / 4 - 2 * η)
    (h6 : ‖D‖ ≤ 6 * ρ) {z : WithLp 2 (V × V)} (hz : ‖z‖ = η) (hin : 0 ≤ inner ℝ D z)
    {A B : WithLp 2 (V × V)} {y₀ y : S} {L : ℝ} (hΦ : Φ y z = Φ y (-z))
    (h : Run Φ (Gd ε) A B y₀ (cA (rot u (cen a ρ χ)) D 0) (cB (rot u (cen a ρ χ)) D 0) y L) :
    ∃ (u' : ℂ) (a' : V) (ρ' : ℝ) (χ' : V) (y' : S) (L' : ℝ),
      Tri u' (D + (2 : ℝ) • z) a' ρ' χ' ∧ ‖D + (2 : ℝ) • z‖ ≤ 6 * ρ' ∧
      Run Φ (Gd ε) A B y₀ (cA (rot u' (cen a' ρ' χ')) (D + (2 : ℝ) • z) 0)
        (cB (rot u' (cen a' ρ' χ')) (D + (2 : ℝ) • z) 0) y' L' ∧
      L' + 20 * (ρ / ‖D‖) ≤ L + 20 * (ρ' / ‖D + (2 : ℝ) • z‖) + η + 92 * η / ‖D‖ := by
  have hN : 0 < ‖D‖ := by linarith
  have hD : ‖D‖ ≤ 1 / 4 := by linarith
  obtain ⟨m, hm20, hm⟩ : ∃ m : ℕ, 20 ≤ m ∧ 6 ≤ (ε - η) * m := by
    obtain ⟨m, hm⟩ := exists_nat_ge (6 / (ε - η))
    have hpos : 0 < ε - η := sub_pos.2 hηε
    rw [div_le_iff₀ hpos] at hm
    refine ⟨m + 20, by omega, ?_⟩
    push_cast
    nlinarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm20R : (20 : ℝ) ≤ m := by exact_mod_cast hm20
  have h0 := kick_move Φ hT hD hz.le hηε.le hΦ h
  have hDall : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖D + (2 * t) • z‖ ≤ 1 / 4 := fun t ht0 ht1 => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hz, Real.norm_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right ht1 hη.le]
  have main : ∀ i : ℕ, i ≤ m → ∃ (u' : ℂ) (a' : V) (ρ' : ℝ) (χ' : V) (y' : S) (L' : ℝ),
      Tri u' (D + (2 * ((i : ℝ) / m)) • z) a' ρ' χ' ∧
      ‖D + (2 * ((i : ℝ) / m)) • z‖ ≤ 6 * ρ' ∧
      Run Φ (Gd ε) A B y₀
        (cA (rot u' (cen a' ρ' χ')) (D + (2 * ((i : ℝ) / m)) • z) ((1 - (i : ℝ) / m) • z))
        (cB (rot u' (cen a' ρ' χ')) (D + (2 * ((i : ℝ) / m)) • z) ((1 - (i : ℝ) / m) • z))
        y' L' ∧
      L' + 20 * (ρ / ‖D‖) ≤ L + η + 20 * (ρ' / ‖D + (2 * ((i : ℝ) / m)) • z‖) +
        i * (46 * (2 * η / m / ‖D‖)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have e0 : D + (2 * (((0 : ℕ) : ℝ) / m)) • z = D := by simp
      have e1 : (1 - ((0 : ℕ) : ℝ) / m) • z = z := by simp
      rw [e0, e1]
      exact ⟨u, a, ρ, χ, _, _, hT, h6, h0, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨u1, a1, ρ1, χ1, y1, L1, hT1, h61, hR1, hL1⟩ := ih (Nat.le_of_succ_le hi)
      have hiR : ((i : ℝ) + 1) ≤ m := by exact_mod_cast hi
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hfrac0 : 0 ≤ (i : ℝ) / m := by positivity
      have hfrac : (i : ℝ) / m ≤ 1 := by
        rw [div_le_one hmR]
        linarith
      have hfrac1 : ((i + 1 : ℕ) : ℝ) / m ≤ 1 := by
        rw [div_le_one hmR]
        exact_mod_cast hi
      have hNi : ‖D‖ ≤ ‖D + (2 * ((i : ℝ) / m)) • z‖ :=
        norm_le_norm_add_smul hin (by positivity)
      have hNi0 : 0 < ‖D + (2 * ((i : ℝ) / m)) • z‖ := lt_of_lt_of_le hN hNi
      have hDi := hDall _ hfrac0 hfrac
      have hei : ‖(1 - (i : ℝ) / m) • z‖ ≤ η := by
        rw [norm_smul, hz, Real.norm_of_nonneg (by linarith)]
        nlinarith [mul_nonneg hfrac0 hη.le]
      have eΔ : (2 : ℝ) • ((1 - (i : ℝ) / m) • z - (1 - ((i + 1 : ℕ) : ℝ) / m) • z) =
          (2 / (m : ℝ)) • z := by
        push_cast
        module
      have eD : D + (2 * ((i : ℝ) / m)) • z +
          (2 : ℝ) • ((1 - (i : ℝ) / m) • z - (1 - ((i + 1 : ℕ) : ℝ) / m) • z) =
          D + (2 * (((i + 1 : ℕ) : ℝ) / m)) • z := by
        push_cast
        module
      have hΔ : ‖(2 : ℝ) • ((1 - (i : ℝ) / m) • z - (1 - ((i + 1 : ℕ) : ℝ) / m) • z)‖ ≤
          2 * η / m := by
        rw [eΔ, norm_smul, hz, Real.norm_of_nonneg (by positivity)]
        exact le_of_eq (by ring)
      have h2η : 20 * (2 * η / m) ≤ 2 * η := by
        rw [← mul_div_assoc, div_le_iff₀ hmR]
        nlinarith
      have hfine : η + (5 / ‖D + (2 * ((i : ℝ) / m)) • z‖ + 1 / 8) * (2 * η / m) ≤ ε := by
        have h5 : 5 / ‖D + (2 * ((i : ℝ) / m)) • z‖ ≤ 5 / (2 * η) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        have e6 : (5 / (2 * η) + 1 / 8) * (2 * η / m) = (5 + η / 4) / m := by
          field_simp
          ring
        have h6' : (5 + η / 4) / (m : ℝ) ≤ 6 / m :=
          div_le_div_of_nonneg_right (by linarith) hmR.le
        have h7 : 6 / (m : ℝ) ≤ ε - η := by
          rw [div_le_iff₀ hmR]
          exact hm
        have h8 := mul_le_mul_of_nonneg_right (add_le_add_right h5 (1 / 8))
          (by positivity : (0 : ℝ) ≤ 2 * η / m)
        linarith
      obtain ⟨u2, a2, ρ2, χ2, y2, L2, hT2, h62, hR2, hL2⟩ := micro_step Φ hηε hT1 hDi hei hΔ
        hNi0 (by linarith) h61 (by rw [eD]; exact hDall _ (by positivity) hfrac1) hfine hR1
      rw [eD] at hT2 h62 hR2 hL2
      refine ⟨u2, a2, ρ2, χ2, y2, L2, hT2, h62, hR2, ?_⟩
      have hdiv : 2 * η / m / ‖D + (2 * ((i : ℝ) / m)) • z‖ ≤ 2 * η / m / ‖D‖ :=
        div_le_div_of_nonneg_left (by positivity) hN hNi
      have ec : ((i + 1 : ℕ) : ℝ) * (46 * (2 * η / m / ‖D‖)) =
          i * (46 * (2 * η / m / ‖D‖)) + 46 * (2 * η / m / ‖D‖) := by
        push_cast
        ring
      rw [ec]
      linarith
  obtain ⟨u', a', ρ', χ', y', L', hT', h6', hR', hL'⟩ := main m le_rfl
  have e1 : D + (2 * ((m : ℝ) / m)) • z = D + (2 : ℝ) • z := by rw [div_self hmR.ne', mul_one]
  have e2 : (1 - (m : ℝ) / m) • z = 0 := by rw [div_self hmR.ne', sub_self, zero_smul]
  rw [e1, e2] at hR'
  rw [e1] at hT' h6' hL'
  refine ⟨u', a', ρ', χ', y', L', hT', h6', hR', ?_⟩
  have hN' := hN.ne'
  have hm' := hmR.ne'
  have e3 : (m : ℝ) * (46 * (2 * η / m / ‖D‖)) = 92 * η / ‖D‖ := by
    field_simp
    ring
  rw [e3] at hL'
  linarith

private theorem unit_chain {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a b : F}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : 0 ≤ inner ℝ a b) {ω : ℝ} (hω : 0 < ω)
    (P : F → ℝ → Prop)
    (hP : ∀ (x x' : F) (L ℓ : ℝ), ‖x‖ = 1 → ‖x'‖ = 1 → ‖x' - x‖ ≤ ℓ → ℓ ≤ ω → P x L →
      P x' (L + ℓ)) {L : ℝ} (h : P a L) : P b (L + 2) := by
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℕ, 0 < m ∧ 2 ≤ ω * m := by
    obtain ⟨m, hm⟩ := exists_nat_ge (2 / ω)
    rw [div_le_iff₀ hω] at hm
    refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    push_cast
    nlinarith
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  have hs : ∀ k : ℕ, k ≤ m → (k : ℝ) / m ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, by rw [div_le_one hmR]; exact_mod_cast hk⟩
  have hunit : ∀ s ∈ Icc (0 : ℝ) 1, ‖‖(1 - s) • a + s • b‖⁻¹ • ((1 - s) • a + s • b)‖ = 1 :=
    fun s hs => by
    have h1 := (unit_path ha hb hab hs hs).1
    have h0 : ‖(1 - s) • a + s • b‖ ≠ 0 := fun h0 => by
      rw [h0] at h1
      norm_num at h1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  have main : ∀ k : ℕ, k ≤ m → P (‖(1 - (k : ℝ) / m) • a + ((k : ℝ) / m) • b‖⁻¹ •
      ((1 - (k : ℝ) / m) • a + ((k : ℝ) / m) • b)) (L + k * (2 / m)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have e : ‖(1 - ((0 : ℕ) : ℝ) / m) • a + (((0 : ℕ) : ℝ) / m) • b‖⁻¹ •
          ((1 - ((0 : ℕ) : ℝ) / m) • a + (((0 : ℕ) : ℝ) / m) • b) = a := by simp [ha]
      rw [e]
      simpa using h
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_succ_le hk)
      have hstep := (unit_path ha hb hab (hs k (Nat.le_of_succ_le hk)) (hs (k + 1) hk)).2
      have hdt : |((k + 1 : ℕ) : ℝ) / m - (k : ℝ) / m| = 1 / m := by
        rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
      rw [hdt] at hstep
      have h2 := hP _ _ _ (2 / m) (hunit _ (hs k (Nat.le_of_succ_le hk)))
        (hunit _ (hs (k + 1) hk)) (by rw [show (2 : ℝ) / m = 2 * (1 / m) by ring]; exact hstep)
        (by rw [div_le_iff₀ hmR]; exact hm) h1
      have ec : L + ((k + 1 : ℕ) : ℝ) * (2 / m) = L + k * (2 / m) + 2 / m := by
        push_cast
        ring
      rw [ec]
      exact h2
  have hend := main m le_rfl
  have e : ‖(1 - (m : ℝ) / m) • a + ((m : ℝ) / m) • b‖⁻¹ •
      ((1 - (m : ℝ) / m) • a + ((m : ℝ) / m) • b) = b := by
    rw [div_self hmR.ne']
    simp [hb]
  rw [e, mul_div_cancel₀ _ hmR.ne'] at hend
  exact hend

private theorem start_frame {A₀ : WithLp 2 (V × V)} (hRk : Rk A₀) (hn : ‖A₀‖ = 1) :
    ∃ (u₀ : ℂ) (w : V), ‖u₀‖ = 1 ∧ ‖w‖ = 1 ∧ A₀ = rot u₀ (pr 0 w) := by
  obtain ⟨c, s, hcs, h0⟩ := hRk
  have hr0 : 0 < √(c ^ 2 + s ^ 2) := Real.sqrt_pos.2 hcs
  have hr2 : √(c ^ 2 + s ^ 2) * √(c ^ 2 + s ^ 2) = c ^ 2 + s ^ 2 := Real.mul_self_sqrt hcs.le
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r * r = c ^ 2 + s ^ 2 := ⟨_, hr0, hr2⟩
  have hr' := hr0.ne'
  have h1 : c / r * (c / r) + s / r * (s / r) = 1 := by
    field_simp
    linarith
  have h0' : (c / r) • A₀.fst + (s / r) • A₀.snd = 0 := by
    have : (c / r) • A₀.fst + (s / r) • A₀.snd = r⁻¹ • (c • A₀.fst + s • A₀.snd) := by
      rw [div_eq_inv_mul, div_eq_inv_mul]
      module
    rw [this, h0, smul_zero]
  have hu : ‖(⟨c / r, s / r⟩ : ℂ)‖ = 1 := norm_one_of h1
  have hA : A₀ = rot ⟨c / r, s / r⟩ (pr 0 (-(s / r) • A₀.fst + (c / r) • A₀.snd)) := by
    refine pext ?_ ?_
    · change A₀.fst = (c / r) • (0 : V) - (s / r) • (-(s / r) • A₀.fst + (c / r) • A₀.snd)
      have e : (c / r) • (0 : V) - (s / r) • (-(s / r) • A₀.fst + (c / r) • A₀.snd) =
          (c / r * (c / r) + s / r * (s / r)) • A₀.fst -
            (c / r) • ((c / r) • A₀.fst + (s / r) • A₀.snd) := by module
      rw [e, h1, h0', smul_zero, one_smul, sub_zero]
    · change A₀.snd = (s / r) • (0 : V) + (c / r) • (-(s / r) • A₀.fst + (c / r) • A₀.snd)
      have e : (s / r) • (0 : V) + (c / r) • (-(s / r) • A₀.fst + (c / r) • A₀.snd) =
          (c / r * (c / r) + s / r * (s / r)) • A₀.snd -
            (s / r) • ((c / r) • A₀.fst + (s / r) • A₀.snd) := by module
      rw [e, h1, h0', smul_zero, one_smul, sub_zero]
  refine ⟨_, _, hu, ?_, hA⟩
  have h2 := congrArg norm hA
  rw [hn, norm_rot, hu, one_mul, norm_pr_zero] at h2
  exact h2.symm

private theorem frame_aux (f : WithLp 2 (V × V)) (w : V) (r i r' i' : ℝ) (h1 : r * r + i * i = 1)
    (h2 : r' * r' + i' * i' = 1) (h3 : 0 ≤ r') (h4 : 0 ≤ r' * r + i' * i)
    (h5 : ‖(-i) • f.fst + r • f.snd‖ ≤ ‖r • f.fst + i • f.snd‖)
    (h6 : 0 ≤ inner ℝ w (r • f.fst + i • f.snd)) :
    ∃ p c : ℂ, ‖p‖ = 1 ∧ ‖c‖ = 1 ∧ 0 ≤ inner ℝ (1 : ℂ) c ∧ 0 ≤ inner ℝ c p ∧
      ‖(rot (conj p) f).snd‖ ≤ ‖(rot (conj p) f).fst‖ ∧
      0 ≤ inner ℝ w (rot (conj p) f).fst := by
  refine ⟨⟨r, i⟩, ⟨r', i'⟩, norm_one_of h1, norm_one_of h2, ?_, ?_, ?_, ?_⟩
  · rw [cinner]
    simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero]
    exact h3
  · rw [cinner]
    exact h4
  · rw [rot_conj_fst, rot_conj_snd]
    exact h5
  · rw [rot_conj_fst]
    exact h6

private theorem choose_frame (f : WithLp 2 (V × V)) (w : V) :
    ∃ p c : ℂ, ‖p‖ = 1 ∧ ‖c‖ = 1 ∧ 0 ≤ inner ℝ (1 : ℂ) c ∧ 0 ≤ inner ℝ c p ∧
      ‖(rot (conj p) f).snd‖ ≤ ‖(rot (conj p) f).fst‖ ∧
      0 ≤ inner ℝ w (rot (conj p) f).fst := by
  rcases le_total ‖f.snd‖ ‖f.fst‖ with h | h
  · rcases le_total 0 (inner ℝ w f.fst) with h' | h'
    · exact frame_aux f w 1 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simpa using h) (by simpa using h')
    · exact frame_aux f w (-1) 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simpa using h) (by simpa [inner_neg_right] using h')
  · rcases le_total 0 (inner ℝ w f.snd) with h' | h'
    · exact frame_aux f w 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simpa using h) (by simpa using h')
    · exact frame_aux f w 0 (-1) 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simpa using h) (by simpa [inner_neg_right] using h')

private theorem first_round (Φ : S → WithLp 2 (V × V) → S) {η ε : ℝ} (hη : 0 < η) (hηε : η < ε)
    (hη8 : η ≤ 1 / 8) {A₀ : WithLp 2 (V × V)} (hRk : Rk A₀) (hn : ‖A₀‖ = 1)
    {z : WithLp 2 (V × V)} (hz : ‖z‖ = η) {y₀ : S} (hΦ : Φ y₀ z = Φ y₀ (-z)) :
    ∃ (u : ℂ) (a : V) (ρ : ℝ) (χ : V) (y : S) (L : ℝ), Tri u ((2 : ℝ) • z) a ρ χ ∧
      ‖(2 : ℝ) • z‖ ≤ 6 * ρ ∧
      Run Φ (Gd ε) A₀ A₀ y₀ (cA (rot u (cen a ρ χ)) ((2 : ℝ) • z) 0)
        (cB (rot u (cen a ρ χ)) ((2 : ℝ) • z) 0) y L ∧ L ≤ 63 / 10 := by
  obtain ⟨u₀, w, hu₀, hw, hA⟩ := start_frame hRk hn
  have hω : 0 < ε - η := sub_pos.2 hηε
  have h00 : ‖(0 : WithLp 2 (V × V))‖ ≤ 1 / 4 := by
    rw [norm_zero]
    norm_num
  -- the start as a node, and the first increment
  have hstart : Run Φ (Gd ε) A₀ A₀ y₀ (cA (rot u₀ (cen w 0 0)) 0 0)
      (cB (rot u₀ (cen w 0 0)) 0 0) y₀ 0 := by
    have e1 : cA (rot u₀ (cen w 0 0)) 0 0 = A₀ := by
      rw [cen_zero, ← hA]
      simp [cA]
    have e2 : cB (rot u₀ (cen w 0 0)) 0 0 = A₀ := by
      rw [cen_zero, ← hA]
      simp [cB]
    rw [e1, e2]
    exact Run.nil le_rfl
  have hkick := kick_move Φ (tri_zero hu₀ hw) h00 hz.le hηε.le hΦ hstart
  -- the frame is turned
  obtain ⟨p, c, hp, hc, h1c, hcp, hfs, hwf⟩ := choose_frame (rot (conj u₀) z) w
  have hPf : ∀ (x x' : ℂ) (L ℓ : ℝ), ‖x‖ = 1 → ‖x'‖ = 1 → ‖x' - x‖ ≤ ℓ → ℓ ≤ ε - η →
      (∃ y, Run Φ (Gd ε) A₀ A₀ y₀ (cA (rot (u₀ * x) (cen w 0 0)) 0 z)
        (cB (rot (u₀ * x) (cen w 0 0)) 0 z) y L) →
      ∃ y, Run Φ (Gd ε) A₀ A₀ y₀ (cA (rot (u₀ * x') (cen w 0 0)) 0 z)
        (cB (rot (u₀ * x') (cen w 0 0)) 0 z) y (L + ℓ) := by
    intro x x' L ℓ hx hx' hxx hℓ ⟨y, hy⟩
    refine node_move Φ (tri_zero (by rw [norm_mul, hu₀, hx, one_mul]) hw) h00 hz.le
      (by simp) ?_ (by linarith) hy
    rw [← rot_sub_left, norm_rot, ← mul_sub, norm_mul, hu₀, one_mul, cen_zero, norm_pr_zero,
      hw, mul_one]
    exact hxx
  have h1 : ∃ y, Run Φ (Gd ε) A₀ A₀ y₀ (cA (rot (u₀ * c) (cen w 0 0)) 0 z)
      (cB (rot (u₀ * c) (cen w 0 0)) 0 z) y (η + 2) :=
    unit_chain norm_one hc h1c hω
      (fun x L => ∃ y, Run Φ (Gd ε) A₀ A₀ y₀ (cA (rot (u₀ * x) (cen w 0 0)) 0 z)
        (cB (rot (u₀ * x) (cen w 0 0)) 0 z) y L) hPf
      ⟨_, by rw [mul_one]; exact hkick.mono (by linarith)⟩
  have h2 : ∃ y, Run Φ (Gd ε) A₀ A₀ y₀ (cA (rot (u₀ * p) (cen w 0 0)) 0 z)
      (cB (rot (u₀ * p) (cen w 0 0)) 0 z) y (η + 2 + 2) :=
    unit_chain hc hp hcp hω
      (fun x L => ∃ y, Run Φ (Gd ε) A₀ A₀ y₀ (cA (rot (u₀ * x) (cen w 0 0)) 0 z)
        (cB (rot (u₀ * x) (cen w 0 0)) 0 z) y L) hPf h1
  -- the row is turned
  have hu : ‖u₀ * p‖ = 1 := by rw [norm_mul, hu₀, hp, one_mul]
  have hf : rot (conj p) (rot (conj u₀) z) = rot (conj (u₀ * p)) z := by
    rw [rot_mul, map_mul, mul_comm]
  rw [hf] at hfs hwf
  have hfn : ‖rot (conj (u₀ * p)) z‖ = η := by
    rw [norm_rot, Complex.norm_conj, hu, one_mul, hz]
  have hs2 : η ^ 2 ≤ 2 * ‖(rot (conj (u₀ * p)) z).fst‖ ^ 2 := by
    have h3 := nsq (rot (conj (u₀ * p)) z)
    rw [hfn] at h3
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hfs 2]
  have hs0 : 0 < ‖(rot (conj (u₀ * p)) z).fst‖ := by
    by_contra hc'
    have h3 : ‖(rot (conj (u₀ * p)) z).fst‖ = 0 := le_antisymm (not_lt.1 hc') (norm_nonneg _)
    rw [h3] at hs2
    nlinarith
  have hTz := tri_of (D := z) hu (norm_pos_iff.1 hs0)
  have hTa := hTz.2.1
  have hwa : 0 ≤ inner ℝ w
      (‖(rot (conj (u₀ * p)) z).fst‖⁻¹ • (rot (conj (u₀ * p)) z).fst) := by
    rw [real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hwf
  have hPw : ∀ (x x' : V) (L ℓ : ℝ), ‖x‖ = 1 → ‖x'‖ = 1 → ‖x' - x‖ ≤ ℓ → ℓ ≤ ε - η →
      (∃ y, Run Φ (Gd ε) A₀ A₀ y₀ (cA (rot (u₀ * p) (cen x 0 0)) 0 z)
        (cB (rot (u₀ * p) (cen x 0 0)) 0 z) y L) →
      ∃ y, Run Φ (Gd ε) A₀ A₀ y₀ (cA (rot (u₀ * p) (cen x' 0 0)) 0 z)
        (cB (rot (u₀ * p) (cen x' 0 0)) 0 z) y (L + ℓ) := by
    intro x x' L ℓ hx hx' hxx hℓ ⟨y, hy⟩
    refine node_move Φ (tri_zero hu hx) h00 hz.le (by simp) ?_ (by linarith) hy
    have e : pr (0 : V) x' - pr 0 x = pr 0 (x' - x) :=
      pext (by change (0 : V) - 0 = 0; simp) rfl
    rw [← rot_sub, norm_rot, hu, one_mul, cen_zero, cen_zero, e, norm_pr_zero]
    exact hxx
  obtain ⟨y3, hy3⟩ := unit_chain hw hTa hwa hω
    (fun x L => ∃ y, Run Φ (Gd ε) A₀ A₀ y₀ (cA (rot (u₀ * p) (cen x 0 0)) 0 z)
      (cB (rot (u₀ * p) (cen x 0 0)) 0 z) y L) hPw h2
  -- the difference grows from zero
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℕ, 0 < m ∧ η / 4 ≤ (ε - η) * m := by
    obtain ⟨m, hm⟩ := exists_nat_ge (η / 4 / (ε - η))
    rw [div_le_iff₀ hω] at hm
    refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    push_cast
    nlinarith
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  have hDall : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖(2 * t) • z‖ ≤ 1 / 4 := fun t ht0 ht1 => by
    rw [norm_smul, hz, Real.norm_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right ht1 hη.le]
  have main : ∀ k : ℕ, k ≤ m → ∃ y, Run Φ (Gd ε) A₀ A₀ y₀
      (cA (rot (u₀ * p) (cen (‖(rot (conj (u₀ * p)) z).fst‖⁻¹ • (rot (conj (u₀ * p)) z).fst)
        (2 * ((k : ℝ) / m) * ‖(rot (conj (u₀ * p)) z).fst‖)
        ((2 * ((k : ℝ) / m)) • (rot (conj (u₀ * p)) z).snd)))
        ((2 * ((k : ℝ) / m)) • z) ((1 - (k : ℝ) / m) • z))
      (cB (rot (u₀ * p) (cen (‖(rot (conj (u₀ * p)) z).fst‖⁻¹ • (rot (conj (u₀ * p)) z).fst)
        (2 * ((k : ℝ) / m) * ‖(rot (conj (u₀ * p)) z).fst‖)
        ((2 * ((k : ℝ) / m)) • (rot (conj (u₀ * p)) z).snd)))
        ((2 * ((k : ℝ) / m)) • z) ((1 - (k : ℝ) / m) • z)) y
      (η + 6 + k * (η / (4 * m))) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_div, mul_zero, zero_mul, zero_smul, sub_zero, one_smul,
        add_zero]
      exact ⟨y3, hy3.mono (by linarith)⟩
    | succ k ih =>
      intro hk
      obtain ⟨y1, h1⟩ := ih (Nat.le_of_succ_le hk)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hkR : ((k : ℝ) + 1) ≤ m := by exact_mod_cast hk
      have hfrac0 : 0 ≤ (k : ℝ) / m := by positivity
      have hfrac : (k : ℝ) / m ≤ 1 := by
        rw [div_le_one hmR]
        linarith
      have hfrac1 : ((k + 1 : ℕ) : ℝ) / m ≤ 1 := by
        rw [div_le_one hmR]
        exact_mod_cast hk
      have hT1 := hTz.smul (t := 2 * ((k : ℝ) / m)) (by positivity)
      have hT2 := hTz.smul (t := 2 * (((k + 1 : ℕ) : ℝ) / m)) (by positivity)
      have hek : ‖(1 - (k : ℝ) / m) • z‖ ≤ η := by
        rw [norm_smul, hz, Real.norm_of_nonneg (by linarith)]
        nlinarith [mul_nonneg hfrac0 hη.le]
      have eD : (2 * (((k + 1 : ℕ) : ℝ) / m)) • z = (2 * ((k : ℝ) / m)) • z +
          (2 : ℝ) • ((1 - (k : ℝ) / m) • z - (1 - ((k + 1 : ℕ) : ℝ) / m) • z) := by
        push_cast
        module
      have eΔ : (2 * (((k + 1 : ℕ) : ℝ) / m)) • z - (2 * ((k : ℝ) / m)) • z =
          (2 / (m : ℝ)) • z := by
        push_cast
        module
      have hch := cen_chord hT1 hT2 (hDall _ hfrac0 hfrac) (hDall _ (by positivity) hfrac1)
      rw [sub_self, norm_zero, zero_add, eΔ, norm_smul, hz,
        Real.norm_of_nonneg (by positivity)] at hch
      have hℓ : η / (4 * (m : ℝ)) ≤ ε - η := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      obtain ⟨y', hy'⟩ := node_move Φ hT1 (hDall _ hfrac0 hfrac) hek eD
        (ℓ := η / (4 * m)) (hch.trans (le_of_eq (by field_simp; ring))) (by linarith) h1
      have ec : η + 6 + ((k + 1 : ℕ) : ℝ) * (η / (4 * m)) =
          η + 6 + k * (η / (4 * m)) + η / (4 * m) := by
        push_cast
        ring
      rw [ec]
      exact ⟨y', hy'⟩
  obtain ⟨y, hy⟩ := main m le_rfl
  have e1 : (2 : ℝ) * ((m : ℝ) / m) = 2 := by rw [div_self hmR.ne', mul_one]
  have e2 : (1 - (m : ℝ) / m) • z = 0 := by rw [div_self hmR.ne', sub_self, zero_smul]
  have e3 : (m : ℝ) * (η / (4 * m)) = η / 4 := by
    field_simp
  rw [e1, e2, e3] at hy
  have hT := hTz.smul (t := 2) (by norm_num)
  refine ⟨_, _, _, _, y, _, hT, ?_, hy, by linarith⟩
  rw [norm_smul, hz, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith

private theorem rounds (Φ : S → WithLp 2 (V × V) → S) {η ε : ℝ} (hη : 0 < η) (hηε : η < ε)
    (hη8 : η ≤ 1 / 8) (hBU : ∀ Y : S, ∃ ζ : WithLp 2 (V × V), ‖ζ‖ = η ∧ Φ Y ζ = Φ Y (-ζ))
    (Y₀ : S) {A₀ : WithLp 2 (V × V)} (hRk : Rk A₀) (hn : ‖A₀‖ = 1) (j : ℕ) :
    ∃ (k : ℕ) (u : ℂ) (D : WithLp 2 (V × V)) (a : V) (ρ : ℝ) (χ : V) (y : S) (L : ℝ),
      k ≤ j ∧ Tri u D a ρ χ ∧ ‖D‖ ≤ 6 * ρ ∧ ‖D‖ ≤ 1 / 4 ∧ 4 * η ^ 2 * ((k : ℝ) + 1) ≤ ‖D‖ ^ 2 ∧
      (k = j ∨ 1 / 4 - 2 * η < ‖D‖) ∧
      Run Φ (Gd ε) A₀ A₀ Y₀ (cA (rot u (cen a ρ χ)) D 0) (cB (rot u (cen a ρ χ)) D 0) y L ∧
      L + 20 * (1 - ρ / ‖D‖) ≤
        263 / 10 + η * k + 46 * ∑ i ∈ Finset.range k, 1 / √((i : ℝ) + 1) := by
  induction j with
  | zero =>
    obtain ⟨ζ, hζ, hΦ⟩ := hBU Y₀
    obtain ⟨u, a, ρ, χ, y, L, hT, h6, hR, hL⟩ := first_round Φ hη hηε hη8 hRk hn hζ hΦ
    have hN : ‖(2 : ℝ) • ζ‖ = 2 * η := by
      rw [norm_smul, hζ, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hρ0 : 0 ≤ ρ / ‖(2 : ℝ) • ζ‖ := div_nonneg hT.2.2.1 (norm_nonneg _)
    refine ⟨0, u, _, a, ρ, χ, y, L, le_rfl, hT, h6, by rw [hN]; linarith, ?_, Or.inl rfl, hR,
      ?_⟩
    · rw [hN, Nat.cast_zero, zero_add, mul_one]
      exact le_of_eq (by ring)
    · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero, add_zero]
      linarith
  | succ j ih =>
    obtain ⟨k, u, D, a, ρ, χ, y, L, hk, hT, h6, hD, hgrow, hstop, hR, hL⟩ := ih
    by_cases hc : 1 / 4 - 2 * η < ‖D‖
    · exact ⟨k, u, D, a, ρ, χ, y, L, Nat.le_succ_of_le hk, hT, h6, hD, hgrow, Or.inr hc, hR,
        hL⟩
    · have hkj : k = j := hstop.resolve_right hc
      have hc := not_lt.1 hc
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hsq : 0 < √((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      have hlo : 2 * η * √((k : ℝ) + 1) ≤ ‖D‖ := by
        apply le_of_sq_le_sq _ (norm_nonneg _)
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have e : (2 * η) ^ 2 * ((k : ℝ) + 1) = 4 * η ^ 2 * ((k : ℝ) + 1) := by ring
        rw [e]
        exact hgrow
      have h1 : (1 : ℝ) ≤ √((k : ℝ) + 1) := by
        rw [Real.one_le_sqrt]
        linarith
      have hDlo : 2 * η ≤ ‖D‖ := by nlinarith
      have hN : 0 < ‖D‖ := by linarith
      obtain ⟨ζ, hζ, hΦ⟩ := hBU y
      obtain ⟨z, hz, hin, hΦz⟩ : ∃ z : WithLp 2 (V × V), ‖z‖ = η ∧ 0 ≤ inner ℝ D z ∧
          Φ y z = Φ y (-z) := by
        rcases le_total 0 (inner ℝ D ζ) with h0 | h0
        · exact ⟨ζ, hζ, h0, hΦ⟩
        · exact ⟨-ζ, by rw [norm_neg]; exact hζ, by rw [inner_neg_right]; linarith,
            by rw [neg_neg]; exact hΦ.symm⟩
      obtain ⟨u', a', ρ', χ', y', L', hT', h6', hR', hL'⟩ :=
        round_run Φ hη hηε hT hDlo hc h6 hz hin hΦz hR
      have hgrow' : ‖D + (2 : ℝ) • z‖ ^ 2 = ‖D‖ ^ 2 + 4 * inner ℝ D z + 4 * η ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hz,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      have hD' : ‖D + (2 : ℝ) • z‖ ≤ 1 / 4 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, hz, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      have h92 : 92 * η / ‖D‖ ≤ 46 * (1 / √((k : ℝ) + 1)) := by
        rw [div_le_iff₀ hN]
        have hsq' := hsq.ne'
        have e : 46 * (1 / √((k : ℝ) + 1)) * (2 * η * √((k : ℝ) + 1)) = 92 * η := by
          field_simp
          ring
        nlinarith [mul_le_mul_of_nonneg_left hlo
          (by positivity : (0 : ℝ) ≤ 46 * (1 / √((k : ℝ) + 1)))]
      refine ⟨k + 1, u', _, a', ρ', χ', y', L', by omega, hT', h6', hD', ?_, Or.inl (by omega),
        hR', ?_⟩
      · rw [hgrow']
        push_cast
        nlinarith
      · rw [Finset.sum_range_succ]
        push_cast
        linarith

/-- Two polygonal data of pairs of rows with one state. See the header of the file. -/
theorem exists_runs_rowPair (Φ : S → WithLp 2 (V × V) → S) {η ε : ℝ} (hη : 0 < η)
    (hηε : η < ε) (hη8 : η ≤ 1 / 8)
    (hBU : ∀ Y : S, ∃ ζ : WithLp 2 (V × V), ‖ζ‖ = η ∧ Φ Y ζ = Φ Y (-ζ)) (Y₀ : S)
    {A₀ : WithLp 2 (V × V)}
    (hA₀ : ∃ c s : ℝ, 0 < c ^ 2 + s ^ 2 ∧ c • A₀.fst + s • A₀.snd = 0) (hnorm : ‖A₀‖ = 1)
    (J : ℕ) :
    ∃ (n N : ℕ) (a b : ℕ → WithLp 2 (V × V)) (y : ℕ → S), n ≤ J ∧ a 0 = A₀ ∧ b 0 = A₀ ∧
      y 0 = Y₀ ∧
      (∀ k < N, y (k + 1) = Φ (y k) (a (k + 1) - a k) ∧
        y (k + 1) = Φ (y k) (b (k + 1) - b k)) ∧
      (∀ k < N, ∀ t ∈ Icc (0 : ℝ) 1,
        (∃ R : WithLp 2 (V × V),
          (∃ c s : ℝ, 0 < c ^ 2 + s ^ 2 ∧ c • R.fst + s • R.snd = 0) ∧
          ‖a k + t • (a (k + 1) - a k) - R‖ ≤ ε ∧ 7 / 8 ≤ ‖R‖ ∧ ‖R‖ ≤ 9 / 8) ∧
        (∃ R : WithLp 2 (V × V),
          (∃ c s : ℝ, 0 < c ^ 2 + s ^ 2 ∧ c • R.fst + s • R.snd = 0) ∧
          ‖b k + t • (b (k + 1) - b k) - R‖ ≤ ε ∧ 7 / 8 ≤ ‖R‖ ∧ ‖R‖ ≤ 9 / 8)) ∧
      ∑ k ∈ Finset.range N, ‖a (k + 1) - a k‖ ≤ 119 * √n ∧
      ∑ k ∈ Finset.range N, ‖b (k + 1) - b k‖ ≤ 119 * √n ∧
      min (2 * η * √J) (1 / 4 - 2 * η) ≤ ‖a N - b N‖ := by
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ
    refine ⟨0, 0, fun _ => A₀, fun _ => A₀, fun _ => Y₀, le_rfl, rfl, rfl, rfl,
      fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => absurd hk (Nat.not_lt_zero k),
      by simp, by simp, ?_⟩
    simp
  · obtain ⟨k, u, D, a, ρ, χ, y, L, hk, hT, h6, hD, hgrow, hstop, hR, hL⟩ :=
      rounds Φ hη hηε hη8 hBU Y₀ hA₀ hnorm (J - 1)
    obtain ⟨N, sa, sb, sy, ha0, hb0, hy0, haN, hbN, hyN, hst, hg, hsa, hsb⟩ := hR.exists_seq
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hsq : 0 < √((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hss : √((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hlo : 2 * η * √((k : ℝ) + 1) ≤ ‖D‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [mul_pow, hss]
      have e : (2 * η) ^ 2 * ((k : ℝ) + 1) = 4 * η ^ 2 * ((k : ℝ) + 1) := by ring
      rw [e]
      exact hgrow
    have hLn : L ≤ 119 * √((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_succ]
      have h1 : (1 : ℝ) ≤ √((k : ℝ) + 1) := by
        rw [Real.one_le_sqrt]
        linarith
      have h2 : √(k : ℝ) ≤ √((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
      have h3 := AntipodalStateGrowth.sum_range_one_div_sqrt_le k
      have hN : 0 < ‖D‖ := by nlinarith
      have h4 : ρ / ‖D‖ ≤ 1 := by
        rw [div_le_one hN]
        exact hT.rho_le
      have h5 : η * √((k : ℝ) + 1) ≤ 1 / 8 := by nlinarith
      have h6 : η * k ≤ √((k : ℝ) + 1) / 8 := by nlinarith
      linarith
    refine ⟨k + 1, N, sa, sb, sy, by omega, ha0, hb0, hy0, hst, hg, hsa.trans hLn,
      hsb.trans hLn, ?_⟩
    rw [haN, hbN]
    have e : cA (rot u (cen a ρ χ)) D 0 - cB (rot u (cen a ρ χ)) D 0 = D := by
      simp only [cA, cB]
      module
    rw [e]
    rcases hstop with h | h
    · have hJk : (J : ℝ) = (k : ℝ) + 1 := by
        have : J = k + 1 := by omega
        rw [this]
        push_cast
        ring
      refine (min_le_left _ _).trans ?_
      rw [hJk]
      exact hlo
    · exact (min_le_right _ _).trans h.le


/-- The hypotheses of `exists_runs_rowPair` can hold: `V = ℝ` (matrices with two rows and one
column), the method `Φ Y ζ = Y + ‖ζ‖`, which does not separate any increment from its negative,
`η = 1/100`, `ε = 1/50`, the start `(1, 0)` and `J = 100`. -/
example : ∃ (n N : ℕ) (a b : ℕ → WithLp 2 (ℝ × ℝ)), n ≤ 100 ∧ a 0 = WithLp.toLp 2 (1, 0) ∧
    b 0 = WithLp.toLp 2 (1, 0) ∧ ∑ k ∈ Finset.range N, ‖a (k + 1) - a k‖ ≤ 119 * √n ∧
    min (2 * (1 / 100 : ℝ) * √((100 : ℕ) : ℝ)) (1 / 4 - 2 * (1 / 100)) ≤ ‖a N - b N‖ := by
  have hζ : ‖(WithLp.toLp 2 ((1 / 100 : ℝ), (0 : ℝ)) : WithLp 2 (ℝ × ℝ))‖ = 1 / 100 := by
    have h : ‖(WithLp.toLp 2 ((1 / 100 : ℝ), (0 : ℝ)) : WithLp 2 (ℝ × ℝ))‖ ^ 2 =
        (1 / 100) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(1 / 100 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = _
      rw [Real.norm_of_nonneg (by norm_num), norm_zero]
      norm_num
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h
  have hA : ‖(WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) : WithLp 2 (ℝ × ℝ))‖ = 1 := by
    have h : ‖(WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) : WithLp 2 (ℝ × ℝ))‖ ^ 2 = 1 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(1 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = _
      rw [norm_one, norm_zero]
      norm_num
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h
  obtain ⟨n, N, a, b, y, h1, h2, h3, -, -, -, h4, -, h5⟩ :=
    exists_runs_rowPair (V := ℝ) (S := ℝ) (fun Y ζ => Y + ‖ζ‖) (η := 1 / 100) (ε := 1 / 50)
      (by norm_num) (by norm_num) (by norm_num)
      (fun _ => ⟨WithLp.toLp 2 (1 / 100, 0), hζ, by rw [norm_neg]⟩) 0
      (A₀ := WithLp.toLp 2 (1, 0))
      ⟨0, 1, by norm_num, by
        change (0 : ℝ) • (1 : ℝ) + (1 : ℝ) • (0 : ℝ) = 0
        simp⟩ hA 100
  exact ⟨n, N, a, b, h1, h2, h3, h4, h5⟩

end LeanDLRA.RowPairStateGrowth
