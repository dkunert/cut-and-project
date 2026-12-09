import Mathlib

/-!
# Consecutive Farey fractions

The proof of Corollary `cor:gapvalues` of the paper places `m / D` strictly
between two consecutive terms `a/b < a'/b'` of the Farey sequence of order `N`
and then uses the two classical facts of equation `eq:farey`,

  `a'b − ab' = 1`  and  `b + b' > N`,

which the paper cites from Hardy–Wright (Theorems 28 and 30).  This file proves
them.  It depends on Mathlib only.  Throughout, a rational `q` is read as the
fraction `a/b` with numerator `a = q.num` and reduced denominator `b = q.den`.

* `fareySet`, `FareyConsecutive` -- the Farey sequence of order `N` as a set,
  and "`q < q'` are consecutive terms of it".  `fareyConsecutive_iff` shows that
  the definition says "no term of the Farey sequence lies strictly between".
* `FareyConsecutive.det_eq_one` -- Hardy–Wright, Theorem 28: `a'b − ab' = 1`.
* `FareyConsecutive.lt_den_add_den` -- Hardy–Wright, Theorem 30: `b + b' > N`.
* `exists_fareyConsecutive` -- a rational in `(0, 1)` whose denominator exceeds
  `N` lies strictly between two consecutive terms, so the two theorems are not
  vacuous (first sentence of the proof of Corollary `cor:gapvalues`).
* `fareyConsecutive_of_det` -- the converse of the two theorems: `eq:farey`
  characterizes the consecutive pairs among the terms.

## Structure

Both theorems follow from one core lemma (`FareyConsecutive.exists_num_den`),
which is the proof of Hardy–Wright, Theorem 28.  For a term `a/b` the equation
`bx − ay = 1` has a solution with `N − b < y ≤ N` (`exists_bezout_window`).
The fraction `x/y` is in lowest terms (`exists_rat_num_den`), exceeds `a/b`
and has denominator at most `N`, so the successor `a'/b'` of `a/b` is at most
`x/y`.  A fraction strictly between two others has a large denominator
(`den_add_den_le_of_lt_of_lt`); hence `a'/b' < x/y` would give
`b' ≥ b + y > N`.  So `a'/b' = x/y`, which yields `a'b − ab' = 1` and
`b + b' = b + y > N` at once.  The same denominator bound proves the converse.
-/

namespace CutAndProject

/-- The Farey sequence of order `N`, as a set: the rationals in `[0, 1]` whose reduced
denominator is at most `N`. -/
def fareySet (N : ℕ) : Set ℚ := {r | 0 ≤ r ∧ r ≤ 1 ∧ r.den ≤ N}

/-- `q < q'` are consecutive terms of the Farey sequence of order `N`. -/
def FareyConsecutive (N : ℕ) (q q' : ℚ) : Prop :=
  q ∈ fareySet N ∧ q' ∈ fareySet N ∧ q < q' ∧ ∀ r : ℚ, r.den ≤ N → ¬ (q < r ∧ r < q')

/-- The definition agrees with "no term of the Farey sequence lies strictly between". -/
lemma fareyConsecutive_iff (N : ℕ) (q q' : ℚ) :
    FareyConsecutive N q q' ↔
      q ∈ fareySet N ∧ q' ∈ fareySet N ∧ q < q' ∧ ∀ r ∈ fareySet N, ¬ (q < r ∧ r < q') := by
  constructor
  · rintro ⟨hq, hq', hlt, h⟩
    exact ⟨hq, hq', hlt, fun r hr => h r hr.2.2⟩
  · rintro ⟨hq, hq', hlt, h⟩
    exact ⟨hq, hq', hlt, fun r hr hqr =>
      h r ⟨hq.1.trans hqr.1.le, hqr.2.le.trans hq'.2.1, hr⟩ hqr⟩

/-- Bezout with a window for the second unknown: if `a` and `b ≥ 1` are coprime, the
equation `bx − ay = 1` has a solution with `N − b < y ≤ N`.  (All solutions are
`(x₀ + ta, y₀ + tb)`; choose `t` by division with remainder.) -/
private lemma exists_bezout_window {a b : ℤ} (hb : 0 < b) (hab : IsCoprime a b) (N : ℤ) :
    ∃ x y : ℤ, b * x - a * y = 1 ∧ N - b < y ∧ y ≤ N := by
  obtain ⟨u, v, huv⟩ := hab
  have hdiv := Int.emod_add_mul_ediv (N + u) b
  refine ⟨v + (N + u) / b * a, -u + (N + u) / b * b, by linear_combination huv, ?_, ?_⟩
  · have := Int.emod_lt_of_pos (N + u) hb
    linarith
  · have := Int.emod_nonneg (N + u) hb.ne'
    linarith

/-- A solution of `bx − ay = 1` with `y ≥ 1` is a fraction `x/y` in lowest terms: there is
a rational with numerator `x` and reduced denominator `y`. -/
private lemma exists_rat_num_den {a b x y : ℤ} (hdet : b * x - a * y = 1) (hy : 0 < y) :
    ∃ r : ℚ, r.num = x ∧ (r.den : ℤ) = y := by
  have hcop : x.natAbs.Coprime y.natAbs :=
    Int.isCoprime_iff_gcd_eq_one.1 ⟨b, -a, by linarith⟩
  exact ⟨(x : ℚ) / y, Rat.num_div_eq_of_coprime hy hcop, Rat.den_div_eq_of_coprime hy hcop⟩

/-- A fraction strictly between two others has a large denominator: for `a/b < c/d < a'/b'`,
`d (a'b − ab') = b (a'd − cb') + b' (cb − ad) ≥ b + b'`. -/
private lemma den_add_den_le_of_lt_of_lt {s t u : ℚ} (hst : s < t) (htu : t < u) :
    (s.den : ℤ) + u.den ≤ t.den * (u.num * s.den - s.num * u.den) := by
  rw [Rat.lt_iff] at hst htu
  have hs : (0 : ℤ) ≤ s.den := Int.natCast_nonneg _
  have hu : (0 : ℤ) ≤ u.den := Int.natCast_nonneg _
  have h1 : (s.den : ℤ) * 1 ≤ s.den * (u.num * t.den - t.num * u.den) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  have h2 : (u.den : ℤ) * 1 ≤ u.den * (t.num * s.den - s.num * t.den) :=
    mul_le_mul_of_nonneg_left (by linarith) hu
  have hsplit : (t.den : ℤ) * (u.num * s.den - s.num * u.den) =
      s.den * (u.num * t.den - t.num * u.den) + u.den * (t.num * s.den - s.num * t.den) := by
    ring
  linarith

/-- Core of Hardy–Wright, Theorems 28 and 30 (equation `eq:farey`).  The successor `a'/b'`
of `a/b` in the Farey sequence of order `N` is the solution `(x, y)` of `bx − ay = 1` with
`N − b < y ≤ N`. -/
private lemma FareyConsecutive.exists_num_den {N : ℕ} {q q' : ℚ} (h : FareyConsecutive N q q') :
    ∃ x y : ℤ, (q.den : ℤ) * x - q.num * y = 1 ∧ (N : ℤ) - q.den < y ∧ y ≤ N ∧
      q'.num = x ∧ (q'.den : ℤ) = y := by
  obtain ⟨hq, hq', hlt, hcons⟩ := h
  obtain ⟨x, y, hdet, hlo, hhi⟩ :=
    exists_bezout_window (Int.natCast_pos.2 q.den_pos) q.isCoprime_num_den N
  have hbN : (q.den : ℤ) ≤ N := by exact_mod_cast hq.2.2
  have hb'N : (q'.den : ℤ) ≤ N := by exact_mod_cast hq'.2.2
  -- `r = x / y` is a term above `q`, so the successor `q'` of `q` is at most `r`
  obtain ⟨r, hrn, hrd⟩ := exists_rat_num_den hdet (by linarith)
  have hrN : r.den ≤ N := by exact_mod_cast hrd.le.trans hhi
  have hqr : q < r := by
    rw [Rat.lt_iff, hrn, hrd]
    linarith
  have hle : q' ≤ r := not_lt.1 fun hq'r => hcons r hrN ⟨hqr, hq'r⟩
  -- `q' < r` would force `b' ≥ b + y > N`
  have heq : q' = r := by
    refine hle.antisymm (not_lt.1 fun hq'r => ?_)
    have hbig := den_add_den_le_of_lt_of_lt hlt hq'r
    have hone : r.num * (q.den : ℤ) - q.num * (r.den : ℤ) = 1 := by
      rw [hrn, hrd]
      linear_combination hdet
    rw [hone] at hbig
    linarith
  exact ⟨x, y, hdet, hlo, hhi, heq ▸ hrn, heq ▸ hrd⟩

/-- Hardy–Wright, Theorem 28: consecutive Farey fractions `a/b < a'/b'` satisfy
`a'b − ab' = 1` (first half of equation `eq:farey`). -/
theorem FareyConsecutive.det_eq_one {N : ℕ} {q q' : ℚ} (h : FareyConsecutive N q q') :
    q'.num * q.den - q.num * q'.den = 1 := by
  obtain ⟨x, y, hdet, -, -, hx, hy⟩ := h.exists_num_den
  rw [hx, hy]
  linarith

/-- Hardy–Wright, Theorem 30: consecutive Farey fractions of order `N` satisfy `b + b' > N`
(second half of equation `eq:farey`). -/
theorem FareyConsecutive.lt_den_add_den {N : ℕ} {q q' : ℚ} (h : FareyConsecutive N q q') :
    N < q.den + q'.den := by
  obtain ⟨x, y, -, hlo, -, -, hy⟩ := h.exists_num_den
  omega

/-- The Farey sequence of order `N` is finite: its terms are the fractions `a/b` with
`0 ≤ a ≤ N` and `1 ≤ b ≤ N`. -/
private lemma fareySet_finite (N : ℕ) : (fareySet N).Finite := by
  refine (((Set.finite_Icc (0 : ℤ) N).prod (Set.finite_Icc 1 N)).image
    fun p : ℤ × ℕ => (p.1 : ℚ) / p.2).subset ?_
  rintro r ⟨h0, h1, hN⟩
  have hnum : r.num ≤ (N : ℤ) := (Rat.num_le_denom_iff.2 h1).trans (by exact_mod_cast hN)
  exact ⟨(r.num, r.den), ⟨⟨Rat.num_nonneg.2 h0, hnum⟩, r.den_pos, hN⟩, r.num_div_den⟩

/-- A rational in `(0, 1)` that is not in the Farey sequence of order `N` lies strictly
between two consecutive terms. -/
theorem exists_fareyConsecutive {N : ℕ} (hN : 0 < N) {x : ℚ} (h0 : 0 < x) (h1 : x < 1)
    (hx : N < x.den) : ∃ q q' : ℚ, FareyConsecutive N q q' ∧ q < x ∧ x < q' := by
  have hmem : ∀ r, r ∈ (fareySet_finite N).toFinset ↔ r ∈ fareySet N :=
    fun _ => (fareySet_finite N).mem_toFinset
  -- the largest term below `x` (there is one: `0`) and the smallest above `x` (`1`)
  have hbelow : ((fareySet_finite N).toFinset.filter (· < x)).Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨(hmem 0).2 ⟨le_rfl, zero_le_one, hN⟩, h0⟩⟩
  have habove : ((fareySet_finite N).toFinset.filter (x < ·)).Nonempty :=
    ⟨1, Finset.mem_filter.2 ⟨(hmem 1).2 ⟨zero_le_one, le_rfl, hN⟩, h1⟩⟩
  obtain ⟨hq, hqx⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hbelow)
  obtain ⟨hq', hxq'⟩ := Finset.mem_filter.1 (Finset.min'_mem _ habove)
  rw [hmem] at hq hq'
  refine ⟨_, _, ⟨hq, hq', hqx.trans hxq', fun r hr ⟨hqr, hrq'⟩ => ?_⟩, hqx, hxq'⟩
  -- a term `r` strictly between is not `x`, so it contradicts the maximum or the minimum
  have hrF : r ∈ (fareySet_finite N).toFinset :=
    (hmem r).2 ⟨hq.1.trans hqr.le, hrq'.le.trans hq'.2.1, hr⟩
  rcases lt_trichotomy r x with hrx | rfl | hxr
  · exact (Finset.le_max' _ r (Finset.mem_filter.2 ⟨hrF, hrx⟩)).not_gt hqr
  · exact hr.not_gt hx
  · exact (Finset.min'_le _ r (Finset.mem_filter.2 ⟨hrF, hxr⟩)).not_gt hrq'

/-- Converse of Theorems 28 and 30: two terms with `a'b − ab' = 1` and `b + b' > N` are
consecutive in the Farey sequence of order `N`. -/
theorem fareyConsecutive_of_det {N : ℕ} {q q' : ℚ} (hq : q ∈ fareySet N) (hq' : q' ∈ fareySet N)
    (hdet : q'.num * q.den - q.num * q'.den = 1) (hden : N < q.den + q'.den) :
    FareyConsecutive N q q' := by
  refine ⟨hq, hq', (Rat.lt_iff _ _).2 (by linarith), fun r hr ⟨hqr, hrq'⟩ => ?_⟩
  -- a term `r` strictly between would have denominator `≥ b + b' > N`
  have hbig := den_add_den_le_of_lt_of_lt hqr hrq'
  rw [hdet, mul_one] at hbig
  have hrN : (r.den : ℤ) ≤ N := by exact_mod_cast hr
  have hdenZ : (N : ℤ) < q.den + q'.den := by exact_mod_cast hden
  linarith

end CutAndProject
