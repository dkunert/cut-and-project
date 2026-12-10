import CutAndProject.Farey
import CutAndProject.Shifted

/-!
# Gap values and their frequencies (Corollary `cor:gapvalues`, Remark `rem:gapvalues`)

Section 7.3 of the paper determines the values of the gaps, measured in the
`p̃`-coordinate, and how often each value occurs in a block of `N` consecutive
gaps.  As in `Window.lean`, the window is arbitrary: a modulus `D`, a
multiplier `u ∈ (ℤ/D)ˣ`, a first level `r0` and a number `N` of consecutive
levels.  The number `m` of the paper is the representative `(u : ZMod D).val`
of the multiplier in `{0, …, D − 1}`.

For `N < D` the fraction `m / D` lies strictly between two consecutive terms
`a/b < a'/b'` of the Farey sequence of order `N` (`Farey.lean`), and the gaps
take the values `γ = bm − aD`, `γ' = a'D − b'm` and `γ + γ'`.  For `N ≥ D`
the multiset gaps are `0` or `1`, the set-valued gaps `1`.  As in `Farey.lean`,
a rational `q` is read as the fraction `a/b` with `a = q.num` and `b = q.den`.

## Definitions, the arithmetic of `γ` and `γ'`, and Part (b)

* `gapBlock` -- the multiset of the `N` consecutive gaps of a sequence that
  start at a given index.
* `fareyGamma`, `fareyGamma'`, `gapBlockLt` -- the numbers `γ`, `γ'` and the
  block of gaps that Corollary `cor:gapvalues` (a) predicts: `N − b` gaps `γ`,
  `N − b'` gaps `γ'` and `b + b' − N` gaps `γ + γ'`.
* `fareyGamma_pos`, `fareyGamma'_pos` -- `γ` and `γ'` are positive.
* `fareyGamma_sum`, `fareyGamma_m` -- equation `eq:gammasum`,
  `b'γ + bγ' = D`, and `m = a'γ + aγ'` (Remark `rem:gapvalues`); both follow
  from `a'b − ab' = 1` (equation `eq:farey`).
* `card_gapBlockLt` -- the three counts of `gapBlockLt` add up to `N`.
* `fareyGamma_dvd_gcd_of_eq`, `fareyGamma_eq_one_of_eq`, `fareyGamma_eq_iff` --
  Remark `rem:gapvalues`: a common value of `γ` and `γ'` divides `gcd(m, D)`;
  if `gcd(m, D) = 1`, then `γ = γ'` happens exactly when `D = b + b'`, and
  then `γ = γ' = 1`.
* `gapBlockLt_of_gamma_eq` -- Corollary `cor:gapvalues` (a), last sentence: if
  `γ = γ'`, the block consists of `2N − b − b'` gaps `γ` and `b + b' − N` gaps
  `2γ`.
* `exists_farey_of_unit` -- Corollary `cor:gapvalues` (a), first sentence: for
  `0 < N < D` the two Farey neighbours of `m / D` exist.
* `sum_gapBlock` -- the `N` gaps of a block sum to `D`, for every number `N` of
  levels ("`N` consecutive gaps always sum to `D`", proof of Proposition
  `prop:generic_period`; used for both parts of Corollary `cor:gapvalues`).
* `window_gap_values_ge`, `window_set_gap_eq_one` -- Corollary
  `cor:gapvalues` (b) for an arbitrary window: for `N ≥ D` every block of `N`
  consecutive multiset gaps consists of `D` ones and `N − D` zeros, and every
  set-valued gap equals `1`.
* `window_ncard_Ico` -- proof of Corollary `cor:gapvalues` (b): every
  half-open interval `[p, p + D)` contains exactly `N` entries of the
  enumeration, counted with multiplicity.

## Part (a)

* `window_gap_values_lt` -- Corollary `cor:gapvalues` (a) for an arbitrary
  window: for `N < D` every block of `N` consecutive gaps is `gapBlockLt`, that
  is, it consists of `N − b` gaps `γ`, `N − b'` gaps `γ'` and `b + b' − N` gaps
  `γ + γ'`.  Below `D` levels the two conventions coincide
  (`IsWindowSetEnum.isWindowEnum`, `IsWindowEnum.isWindowSetEnum`), so the
  theorem is stated for a set enumeration.

The proof is the one of the paper.  Every value `s k` lies on a level
`r0 + J k` of the window (`exists_level_index`).  At the level `r0 + j` the
paper predicts the gap `h_j` (`predictedGap`): `γ` for `j < N − b`, `γ'` for
`b' ≤ j` and `γ + γ'` between.  Since `γ ≡ bm` and `γ' ≡ −b'm` modulo `D`
(equation `eq:gammasum`), the step `h_j` leads from the level `r0 + j` to a
level of the window (`exists_level_add_predictedGap`); hence the gap after
`s k` is at most `h_{J k}` (`gap_le_predictedGap`).  The `N` values of a block
lie on pairwise different levels (`map_level_index_range`), so their predicted
gaps are those of all `N` levels (`map_predictedGap_range`), and these sum to
`b'γ + bγ' = D` (`sum_gapBlockLt`).  The gaps of the block sum to `D` as well
(`sum_gapBlock`).  Termwise `≤` with equal sums is termwise equality, so every
gap is the predicted one.

## Remark `rem:gapvalues` and the corollary for strips

* `window_gap_range_lt` -- Remark `rem:gapvalues`: for `N < D` the gap values
  that occur are `γ` if the count `N − b` is positive, `γ'` if the count
  `N − b'` is positive, and `γ + γ'`, which always occurs (`b + b' − N > 0`).
  If `γ = γ'`, the common value occurs as soon as one of the two counts is positive.
* `window_gap_range_ncard_le_three`,
  `window_gap_range_ncard_le_three_multiset` -- the three-distance theorem
  for the window, in both conventions: at most three distinct gap values
  occur.  No hypothesis on `N` is needed: for `N ≥ D` there are at most two
  values by Part (b).
* `window_gap_range_three_values`, `window_gap_range_three_values_multiset`
  -- Remark `rem:gapvalues`, in both conventions: if three distinct gap values
  occur, the largest is the sum of the other two.
* `window_gap_range_ncard_lt_three_iff` -- Remark `rem:gapvalues`: for
  `N < D`, fewer than three distinct values occur exactly when a count
  `N − b` or `N − b'` vanishes or `γ = γ'`.
* `window_gap_range_ncard_eq_three_iff` -- the same statement read the other
  way: three distinct values occur exactly when `b < N`, `b' < N` and
  `γ ≠ γ'`.
* `mRep`, `c_r_eq_mRep_mul`, `mRep_mul_beta`, `mRep_eq_of_mul_beta` -- for the
  lattice of the paper, `D = α² + β²` and `m` is the representative in
  `{0, …, D − 1}` of the `multiplier` `−αβ⁻¹` (Section 4.4), so that
  `c_r ≡ m r` modulo `D` (equation `eq:residue`).  It is the only number below
  `D` with `mβ ≡ −α` modulo `D`, which is the way to evaluate `mRep`.
* `mRep_lt`, `mRep_pos`, `mRep_mem_Ioo`, `mRep_coprime` --
  `m ∈ {1, …, D − 1}` for `α, β ≥ 1` (Section 7.3), and `gcd(m, D) = 1`
  (proof of Corollary `cor:gapvalues` (a)).
* `cor_gapvalues_exists_farey` -- Corollary `cor:gapvalues` (a), first
  sentence: for `0 < N < D` the two Farey neighbours of `m / D` exist, so the
  wrappers for `N < D` are not vacuous.
* `cor_gapvalues_lt_set_levels`, `cor_gapvalues_lt_multiset_levels`,
  `cor_gapvalues_ge_set_levels`, `cor_gapvalues_ge_multiset_levels` --
  Corollary `cor:gapvalues` (a) and (b), in both conventions, for the lattice
  points with level in an arbitrary interval `[a, b]`; here `N = b + 1 − a`.
  They instantiate the window theorems through `Levels.lean`
  (`isWindowSetEnum_of_range`, `isWindowEnum_of_enumeration`).
* `cor_gapvalues_lt_set`, `cor_gapvalues_lt_multiset`, `cor_gapvalues_ge_set`,
  `cor_gapvalues_ge_multiset` -- **Corollary `cor:gapvalues` of the paper**
  for the strip of Section 2, with `N = ⌊ωα⌋ + ⌊ωβ⌋ + 1`: the level versions
  for `a = −⌊ωβ⌋` and `b = ⌊ωα⌋` (`mem_acceptedPoints_iff_levels`).
* `cor_gapvalues_lt_set_shifted`, `cor_gapvalues_lt_multiset_shifted`,
  `cor_gapvalues_ge_set_shifted`, `cor_gapvalues_ge_multiset_shifted` --
  Remark `rem:gapvalues`, last sentence: both parts hold for the shifted
  window of Corollary `cor:offset`, with `N_t` (`levelCount`) in place of `N`:
  the level versions for `a = ⌈t − ωβ⌉` and `b = ⌊t + ωα⌋`
  (`mem_acceptedPointsShifted_iff_levels`).
* `rem_gapvalues_gamma_eq_iff` -- Remark `rem:gapvalues` for `m = mRep α β h`,
  where `gcd(m, D) = 1` holds: `γ = γ'` happens exactly when `D = b + b'`, and
  then `γ = γ' = 1`.
* `rem_gapvalues_range_set`, `rem_gapvalues_ncard_le_three_set`,
  `rem_gapvalues_three_values_set`, `rem_gapvalues_ncard_lt_three_iff_set`,
  `rem_gapvalues_ncard_eq_three_iff_set`, and the same names with `multiset`
  in place of `set` -- **Remark `rem:gapvalues` of the paper** for the strip
  of Section 2, in both conventions: the statements `window_gap_range_lt`,
  `window_gap_range_ncard_le_three`, `window_gap_range_three_values`,
  `window_gap_range_ncard_lt_three_iff` and
  `window_gap_range_ncard_eq_three_iff` for the accepted lattice points, with
  `m = mRep α β h`.  The suffix `_levels` marks the versions for an arbitrary
  interval `[a, b]` of levels, and the suffix `_shifted` those for the shifted
  window of Corollary `cor:offset`, with `N_t` in place of `N`.
-/

namespace CutAndProject

section GapDefs

/-! ### Definitions, the arithmetic of `γ` and `γ'`, and Part (b) -/

/-- The multiset of the `N` consecutive gaps of `s` starting at index `i`
("a block of `N` consecutive gaps"). -/
def gapBlock (s : ℤ → ℤ) (i : ℤ) (N : ℕ) : Multiset ℤ :=
  (Multiset.range N).map (fun k : ℕ => s (i + k + 1) - s (i + k))

/-- `γ = b m − a D` for the lower Farey neighbour `q = a / b` of `m / D`. -/
def fareyGamma (m D : ℕ) (q : ℚ) : ℤ := (q.den : ℤ) * m - q.num * D

/-- `γ' = a' D − b' m` for the upper Farey neighbour `q' = a' / b'` of `m / D`. -/
def fareyGamma' (m D : ℕ) (q' : ℚ) : ℤ := q'.num * D - (q'.den : ℤ) * m

/-- The block of gaps of Corollary `cor:gapvalues` (a): `N − b` gaps `γ`, `N − b'` gaps
`γ'` and `b + b' − N` gaps `γ + γ'`. -/
def gapBlockLt (N m D : ℕ) (q q' : ℚ) : Multiset ℤ :=
  Multiset.replicate (N - q.den) (fareyGamma m D q) +
  Multiset.replicate (N - q'.den) (fareyGamma' m D q') +
  Multiset.replicate (q.den + q'.den - N) (fareyGamma m D q + fareyGamma' m D q')

/-- Corollary `cor:gapvalues` (a): `γ > 0`, because `a / b < m / D`. -/
lemma fareyGamma_pos {m D : ℕ} (hD : 0 < D) {q : ℚ} (hq : q < (m : ℚ) / D) :
    0 < fareyGamma m D q := by
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hb : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hfrac : (q.num : ℚ) / q.den < (m : ℚ) / D := by rwa [q.num_div_den]
  rw [div_lt_div_iff₀ hb hD'] at hfrac
  have hint : q.num * (D : ℤ) < (m : ℤ) * q.den := by exact_mod_cast hfrac
  unfold fareyGamma
  linarith

/-- Corollary `cor:gapvalues` (a): `γ' > 0`, because `m / D < a' / b'`. -/
lemma fareyGamma'_pos {m D : ℕ} (hD : 0 < D) {q' : ℚ} (hq' : (m : ℚ) / D < q') :
    0 < fareyGamma' m D q' := by
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hb : (0 : ℚ) < q'.den := by exact_mod_cast q'.den_pos
  have hfrac : (m : ℚ) / D < (q'.num : ℚ) / q'.den := by rwa [q'.num_div_den]
  rw [div_lt_div_iff₀ hD' hb] at hfrac
  have hint : (m : ℤ) * q'.den < q'.num * (D : ℤ) := by exact_mod_cast hfrac
  unfold fareyGamma'
  linarith

/-- Equation `eq:gammasum`: `b'γ + bγ' = D`. -/
theorem fareyGamma_sum {N m D : ℕ} {q q' : ℚ} (hF : FareyConsecutive N q q') :
    (q'.den : ℤ) * fareyGamma m D q + (q.den : ℤ) * fareyGamma' m D q' = D := by
  unfold fareyGamma fareyGamma'
  linear_combination (D : ℤ) * hF.det_eq_one

/-- Remark `rem:gapvalues`: `m = a'γ + aγ'`. -/
theorem fareyGamma_m {N m D : ℕ} {q q' : ℚ} (hF : FareyConsecutive N q q') :
    q'.num * fareyGamma m D q + q.num * fareyGamma' m D q' = m := by
  unfold fareyGamma fareyGamma'
  linear_combination (m : ℤ) * hF.det_eq_one

/-- The three multiplicities of `gapBlockLt` add up to `N`. -/
lemma card_gapBlockLt {N m D : ℕ} {q q' : ℚ} (hF : FareyConsecutive N q q') :
    Multiset.card (gapBlockLt N m D q q') = N := by
  have hb : q.den ≤ N := hF.1.2.2
  have hb' : q'.den ≤ N := hF.2.1.2.2
  have hlt := hF.lt_den_add_den
  unfold gapBlockLt
  rw [Multiset.card_add, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate,
    Multiset.card_replicate]
  omega

/-- Remark `rem:gapvalues` ("a common value of `γ` and `γ'` divides `gcd(m, D)`"): if
`γ = γ'`, this number divides `m = a'γ + aγ'` and `D = b'γ + bγ'`, hence `gcd(m, D)`. -/
theorem fareyGamma_dvd_gcd_of_eq {N m D : ℕ} {q q' : ℚ} (hF : FareyConsecutive N q q')
    (heq : fareyGamma m D q = fareyGamma' m D q') :
    fareyGamma m D q ∣ ((Nat.gcd m D : ℕ) : ℤ) := by
  have hm := fareyGamma_m (m := m) (D := D) hF
  have hsum := fareyGamma_sum (m := m) (D := D) hF
  rw [← heq] at hm hsum
  have hdvdm : fareyGamma m D q ∣ (m : ℤ) := ⟨q'.num + q.num, by linear_combination -hm⟩
  have hdvdD : fareyGamma m D q ∣ (D : ℤ) := ⟨q'.den + q.den, by linear_combination -hsum⟩
  have h := Int.dvd_coe_gcd hdvdm hdvdD
  rwa [Int.gcd_natCast_natCast] at h

/-- Remark `rem:gapvalues`: if `γ = γ'`, then `γ = γ' = 1`. -/
theorem fareyGamma_eq_one_of_eq {N m D : ℕ} (hmD : Nat.Coprime m D) {q q' : ℚ}
    (hF : FareyConsecutive N q q') (hq : q < (m : ℚ) / D) (hq' : (m : ℚ) / D < q')
    (heq : fareyGamma m D q = fareyGamma' m D q') : fareyGamma m D q = 1 := by
  -- `D > 0`, since the Farey fraction `q ≥ 0` lies strictly below `m / D`
  have hD : 0 < D := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    rw [Nat.cast_zero, div_zero] at hq
    exact absurd hq (not_lt.2 hF.1.1)
  -- the common value divides `gcd(m, D) = 1`
  have hone : fareyGamma m D q ∣ 1 := by
    have h := fareyGamma_dvd_gcd_of_eq (m := m) (D := D) hF heq
    rwa [hmD.gcd_eq_one, Nat.cast_one] at h
  exact Int.eq_one_of_dvd_one (fareyGamma_pos hD hq).le hone

/-- Remark `rem:gapvalues`: `γ = γ'` exactly when `D = b + b'`. -/
theorem fareyGamma_eq_iff {N m D : ℕ} (hmD : Nat.Coprime m D) {q q' : ℚ}
    (hF : FareyConsecutive N q q') (hq : q < (m : ℚ) / D) (hq' : (m : ℚ) / D < q') :
    fareyGamma m D q = fareyGamma' m D q' ↔ D = q.den + q'.den := by
  have hsum := fareyGamma_sum (m := m) (D := D) hF
  constructor
  · -- `γ = γ' = 1` turns `b'γ + bγ' = D` into `b' + b = D`
    intro heq
    have h1 := fareyGamma_eq_one_of_eq hmD hF hq hq' heq
    rw [← heq, h1] at hsum
    have hZ : (D : ℤ) = (q.den : ℤ) + q'.den := by linarith
    exact_mod_cast hZ
  · -- `b'(γ − 1) + b(γ' − 1) = 0` with `γ, γ' ≥ 1` forces `γ = γ' = 1`
    intro hDeq
    have hD : 0 < D := by
      rw [hDeq]
      exact Nat.add_pos_left q.den_pos _
    have hγ : 1 ≤ fareyGamma m D q := fareyGamma_pos hD hq
    have hγ' : 1 ≤ fareyGamma' m D q' := fareyGamma'_pos hD hq'
    have hb : (0 : ℤ) < q.den := Int.natCast_pos.2 q.den_pos
    have hb' : (0 : ℤ) < q'.den := Int.natCast_pos.2 q'.den_pos
    have hDZ : (D : ℤ) = (q.den : ℤ) + q'.den := by exact_mod_cast hDeq
    have h1 : 0 ≤ (q'.den : ℤ) * (fareyGamma m D q - 1) := mul_nonneg hb'.le (by linarith)
    have h2 : 0 ≤ (q.den : ℤ) * (fareyGamma' m D q' - 1) := mul_nonneg hb.le (by linarith)
    have h1z : (q'.den : ℤ) * (fareyGamma m D q - 1) = 0 := by linarith
    have h2z : (q.den : ℤ) * (fareyGamma' m D q' - 1) = 0 := by linarith
    have e1 : fareyGamma m D q - 1 = 0 := (mul_eq_zero.1 h1z).resolve_left hb'.ne'
    have e2 : fareyGamma' m D q' - 1 = 0 := (mul_eq_zero.1 h2z).resolve_left hb.ne'
    linarith

/-- Corollary `cor:gapvalues` (a), last sentence: if `γ = γ'`, the first two counts add up. -/
lemma gapBlockLt_of_gamma_eq {N m D : ℕ} {q q' : ℚ} (hF : FareyConsecutive N q q')
    (heq : fareyGamma m D q = fareyGamma' m D q') :
    gapBlockLt N m D q q' =
      Multiset.replicate (2 * N - q.den - q'.den) (fareyGamma m D q) +
        Multiset.replicate (q.den + q'.den - N) (2 * fareyGamma m D q) := by
  have hb : q.den ≤ N := hF.1.2.2
  have hb' : q'.den ≤ N := hF.2.1.2.2
  have hcount : 2 * N - q.den - q'.den = (N - q.den) + (N - q'.den) := by omega
  unfold gapBlockLt
  rw [← heq, ← Multiset.replicate_add, ← hcount, ← two_mul]

/-- Corollary `cor:gapvalues` (a), first sentence: `m / D` lies strictly between two
consecutive terms of the Farey sequence of order `N < D`. -/
theorem exists_farey_of_unit {D : ℕ} [NeZero D] (u : (ZMod D)ˣ) {N : ℕ} (hN : 0 < N)
    (hND : N < D) :
    ∃ q q' : ℚ, FareyConsecutive N q q' ∧ q < ((u : ZMod D).val : ℚ) / D ∧
      ((u : ZMod D).val : ℚ) / D < q' := by
  -- `m / D` is a reduced fraction in `(0, 1)` whose denominator `D` exceeds `N`
  have hcop : Nat.Coprime (u : ZMod D).val D := ZMod.val_coe_unit_coprime u
  have hlt : (u : ZMod D).val < D := ZMod.val_lt _
  have hpos : 0 < (u : ZMod D).val := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, Nat.coprime_zero_left] at hcop
    omega
  have hD : (0 : ℚ) < D := by exact_mod_cast hN.trans hND
  have hden : (((u : ZMod D).val : ℚ) / D).den = D := by
    have h := Rat.den_div_eq_of_coprime (a := ((u : ZMod D).val : ℤ)) (b := (D : ℤ))
      (by exact_mod_cast hN.trans hND) (by rwa [Int.natAbs_natCast, Int.natAbs_natCast])
    rw [Int.cast_natCast, Int.cast_natCast] at h
    exact Int.natCast_inj.1 h
  exact exists_fareyConsecutive hN (div_pos (by exact_mod_cast hpos) hD)
    ((div_lt_one hD).2 (by exact_mod_cast hlt)) (by rw [hden]; exact hND)

/-- A multiset of zeros and ones consists of as many ones as its sum says, and of zeros. -/
private lemma exists_eq_replicate_one_add_replicate_zero (M : Multiset ℤ)
    (h : ∀ x ∈ M, x = 0 ∨ x = 1) :
    ∃ k : ℕ, k ≤ Multiset.card M ∧ M.sum = k ∧
      M = Multiset.replicate k 1 + Multiset.replicate (Multiset.card M - k) 0 := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a M ih =>
    obtain ⟨k, hk, hsum, hM⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    rcases h a (Multiset.mem_cons_self a M) with rfl | rfl
    · refine ⟨k, ?_, ?_, ?_⟩
      · rw [Multiset.card_cons]
        omega
      · rw [Multiset.sum_cons, hsum, zero_add]
      · rw [Multiset.card_cons, Nat.succ_sub hk, Multiset.replicate_succ, Multiset.add_cons,
          ← hM]
    · refine ⟨k + 1, ?_, ?_, ?_⟩
      · rw [Multiset.card_cons]
        omega
      · rw [Multiset.sum_cons, hsum]
        push_cast
        ring
      · rw [Multiset.card_cons, Nat.add_sub_add_right, Multiset.replicate_succ,
          Multiset.cons_add, ← hM]

/-- The `N` gaps of a block sum to `s (i + N) − s i = D`: the sum telescopes, and
`s (i + N) = s i + D` for every number `N` of levels (`IsWindowEnum.add_N`). -/
lemma sum_gapBlock {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowEnum D u r0 N s) (i : ℤ) : (gapBlock s i N).sum = D := by
  have htel := Finset.sum_range_sub (fun k : ℕ => s (i + k)) N
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at htel
  unfold gapBlock
  rw [← Finset.range_val, Finset.sum_map_val, htel, hs.add_N]
  ring

/-- **Corollary `cor:gapvalues` (b), multiset convention, for an arbitrary window.**  If
`N ≥ D`, every block of `N` consecutive gaps consists of `D` ones and `N − D` zeros. -/
theorem window_gap_values_ge {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hDN : D ≤ N) (hs : IsWindowEnum D u r0 N s) (i : ℤ) :
    gapBlock s i N = Multiset.replicate D 1 + Multiset.replicate (N - D) 0 := by
  -- every integer is a projected value
  have hsurj : Function.Surjective s := by
    intro p
    have h1 := one_le_count_hits_unit D u r0 N hDN (p : ZMod D)
    rw [← hs.fibre_ncard p] at h1
    exact (Set.ncard_pos (hs.fibre_finite p)).1 h1
  -- hence every gap is `0` or `1`: a gap `≥ 2` at `j` would skip the value `s j + 1`
  have hgap : ∀ j : ℤ, s (j + 1) - s j = 0 ∨ s (j + 1) - s j = 1 := by
    intro j
    have h0 : s j ≤ s (j + 1) := hs.mono (by omega)
    obtain ⟨k, hk⟩ := hsurj (s j + 1)
    have hjk : j < k := by
      by_contra hle
      have := hs.mono (not_lt.1 hle)
      omega
    have h1 : s (j + 1) ≤ s k := hs.mono (by omega)
    omega
  -- the `N` gaps of a block sum to `D`
  have hsumD := sum_gapBlock hs i
  have hcard : Multiset.card (gapBlock s i N) = N := by
    unfold gapBlock
    rw [Multiset.card_map, Multiset.card_range]
  obtain ⟨k, -, hsum, hM⟩ := exists_eq_replicate_one_add_replicate_zero (gapBlock s i N) (by
    intro x hx
    obtain ⟨n, -, rfl⟩ := Multiset.mem_map.1 hx
    exact hgap _)
  have hkD : k = D := by
    rw [hsumD] at hsum
    exact_mod_cast hsum.symm
  rw [hcard, hkD] at hM
  exact hM

/-- **Corollary `cor:gapvalues` (b), set convention, for an arbitrary window.** -/
theorem window_set_gap_eq_one {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hDN : D ≤ N) (hs : IsWindowSetEnum D u r0 N s) (i : ℤ) : s (i + 1) - s i = 1 := by
  -- every integer is a projected value, so `s` is a translation
  have hsurj : Function.Surjective s := hs.surjective_of_le hDN
  rw [strictMono_surjective_int s hs.strictMono hsurj (i + 1),
    strictMono_surjective_int s hs.strictMono hsurj i]
  ring

/-- A nondecreasing sequence with `s (i + N) = s i + D`, where `D ≥ 1`, has exactly `N`
entries in every half-open interval `[p, p + D)`. -/
private lemma ncard_Ico_of_add_N {s : ℤ → ℤ} (hs : Monotone s) {N D : ℕ} (hD : 0 < D)
    (hadd : ∀ i : ℤ, s (i + N) = s i + D) (p : ℤ) :
    {i : ℤ | p ≤ s i ∧ s i < p + D}.ncard = N := by
  have hD' : (1 : ℤ) ≤ D := by exact_mod_cast hD
  -- `s (i + k N) = s i + k D` for every natural number `k`
  have hmul : ∀ (k : ℕ) (i : ℤ), s (i + k * N) = s i + k * D := by
    intro k
    induction k with
    | zero =>
      intro i
      rw [Nat.cast_zero, zero_mul, zero_mul, add_zero, add_zero]
    | succ k ih =>
      intro i
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hadd, ih, add_mul, one_mul, add_assoc]
  -- some entry is at least `p`, and some entry is less than `p`
  obtain ⟨j1, hj1⟩ : ∃ j : ℤ, p ≤ s j := by
    refine ⟨0 + ((p - s 0).toNat : ℤ) * N, ?_⟩
    rw [hmul]
    have hk : p - s 0 ≤ ((p - s 0).toNat : ℤ) := Int.self_le_toNat _
    have hkD : ((p - s 0).toNat : ℤ) ≤ ((p - s 0).toNat : ℤ) * D :=
      le_mul_of_one_le_right (Int.natCast_nonneg _) hD'
    linarith
  obtain ⟨j2, hj2⟩ : ∃ j : ℤ, s j < p := by
    refine ⟨0 - (((s 0 - p).toNat + 1 : ℕ) : ℤ) * N, ?_⟩
    have h := hmul ((s 0 - p).toNat + 1) (0 - (((s 0 - p).toNat + 1 : ℕ) : ℤ) * N)
    rw [sub_add_cancel] at h
    have hk : s 0 - p ≤ ((s 0 - p).toNat : ℤ) := Int.self_le_toNat _
    have hkD : (((s 0 - p).toNat + 1 : ℕ) : ℤ) ≤ (((s 0 - p).toNat + 1 : ℕ) : ℤ) * D :=
      le_mul_of_one_le_right (Int.natCast_nonneg _) hD'
    push_cast at h hkD ⊢
    linarith
  -- the first index `i0` with `p ≤ s i0`
  obtain ⟨i0, hi0, hmin⟩ := Int.exists_least_of_bdd (P := fun i => p ≤ s i)
    ⟨j2, fun z hz => by
      by_contra hlt
      have := hs (not_le.mp hlt).le
      linarith⟩ ⟨j1, hj1⟩
  -- the entries in `[p, p + D)` are those at the indices `i0, …, i0 + N − 1`
  have hset : {i : ℤ | p ≤ s i ∧ s i < p + D} = Set.Ico i0 (i0 + N) := by
    ext i
    rw [Set.mem_setOf_eq, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨hmin i h1, ?_⟩
      by_contra hge
      have h := hs (not_lt.mp hge)
      rw [hadd] at h
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨hi0.trans (hs h1), ?_⟩
      have hlt : ¬ p ≤ s (i - N) := fun h => by
        have := hmin _ h
        omega
      have h := hadd (i - N)
      rw [sub_add_cancel] at h
      linarith
  rw [hset, ← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico, add_sub_cancel_left,
    Int.toNat_natCast]

/-- Proof of Corollary `cor:gapvalues` (b) ("Each interval `[kD, (k+1)D)` contains exactly
`N` entries of the sorted multiset"): every half-open interval `[p, p + D)` contains exactly
`N` entries of the enumeration, counted with multiplicity. -/
theorem window_ncard_Ico {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowEnum D u r0 N s) (p : ℤ) :
    {i : ℤ | p ≤ s i ∧ s i < p + D}.ncard = N :=
  ncard_Ico_of_add_N hs.mono (NeZero.pos D) hs.add_N p

end GapDefs

section GapCore

/-! ### Part (a): the gap values of a window with fewer than `D` levels -/

/-- A residue is hit by the window exactly when it is the residue `u (r0 + j)` of one of
the levels `r0 + j`, `j < N`. -/
private lemma one_le_count_hits_unit_iff {D : ℕ} [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ)
    (x : ZMod D) :
    1 ≤ count_hits_unit D u r0 N x ↔
      ∃ j < N, (u : ZMod D) * ((r0 : ZMod D) + (j : ZMod D)) = x := by
  unfold count_hits_unit
  rw [Order.one_le_iff_pos, Finset.card_pos]
  constructor
  · rintro ⟨j, hj⟩
    rw [Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨j, hj.1, hj.2⟩
  · rintro ⟨j, hj, hx⟩
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hx⟩⟩

/-- Every value of a set enumeration lies on a level of the window: there is an index map
`J` with `J k < N` and `s k ≡ u (r0 + J k)` modulo `D`. -/
private lemma exists_level_index {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowSetEnum D u r0 N s) :
    ∃ J : ℤ → ℕ, (∀ k, J k < N) ∧
      ∀ k, (s k : ZMod D) = (u : ZMod D) * ((r0 : ZMod D) + (J k : ZMod D)) := by
  have hex : ∀ k : ℤ, ∃ j, j < N ∧
      (s k : ZMod D) = (u : ZMod D) * ((r0 : ZMod D) + (j : ZMod D)) := by
    intro k
    have hk : s k ∈ Set.range s := ⟨k, rfl⟩
    rw [hs.range_eq, Set.mem_setOf_eq, one_le_count_hits_unit_iff] at hk
    obtain ⟨j, hj, hjk⟩ := hk
    exact ⟨j, hj, hjk.symm⟩
  choose J hJN hJ using hex
  exact ⟨J, hJN, hJ⟩

/-- The gap that the proof of Corollary `cor:gapvalues` (a) predicts at the level
`r0 + j` (the number `h_j` of the paper): `γ` for `j < N − b`, `γ'` for `b' ≤ j`, and
`γ + γ'` for the indices between. -/
private def predictedGap (N m D : ℕ) (q q' : ℚ) (j : ℕ) : ℤ :=
  if j + q.den < N then fareyGamma m D q
  else if q'.den ≤ j then fareyGamma' m D q'
  else fareyGamma m D q + fareyGamma' m D q'

/-- The predicted gaps are positive. -/
private lemma predictedGap_pos {N m D : ℕ} (hD : 0 < D) {q q' : ℚ} (hq : q < (m : ℚ) / D)
    (hq' : (m : ℚ) / D < q') (j : ℕ) : 0 < predictedGap N m D q q' j := by
  have hγ := fareyGamma_pos hD hq
  have hγ' := fareyGamma'_pos hD hq'
  unfold predictedGap
  split_ifs <;> omega

/-- Equation `eq:gammasum`: `γ ≡ bm` modulo `D`. -/
private lemma fareyGamma_cast {D : ℕ} [NeZero D] (x : ZMod D) (q : ℚ) :
    ((fareyGamma x.val D q : ℤ) : ZMod D) = x * (q.den : ZMod D) := by
  unfold fareyGamma
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, sub_zero, mul_comm]

/-- Equation `eq:gammasum`: `γ' ≡ −b'm` modulo `D`. -/
private lemma fareyGamma'_cast {D : ℕ} [NeZero D] (x : ZMod D) (q' : ℚ) :
    ((fareyGamma' x.val D q' : ℤ) : ZMod D) = -(x * (q'.den : ZMod D)) := by
  unfold fareyGamma'
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, zero_sub, mul_comm]

/-- The predicted gap leads from the level `r0 + j` to a level of the window: the residue
`x_j + h_j` is `x_{j+b}`, `x_{j−b'}` or `x_{j+b−b'}`, and this index lies below `N`. -/
private lemma exists_level_add_predictedGap {D : ℕ} [NeZero D] (x : ZMod D) (r0 : ℕ)
    {N : ℕ} {q q' : ℚ} (hF : FareyConsecutive N q q') {j : ℕ} (hj : j < N) :
    ∃ j' < N, x * ((r0 : ZMod D) + (j' : ZMod D)) =
      x * ((r0 : ZMod D) + (j : ZMod D)) + ((predictedGap N x.val D q q' j : ℤ) : ZMod D) := by
  have hb : q.den ≤ N := hF.1.2.2
  have hb' : q'.den ≤ N := hF.2.1.2.2
  unfold predictedGap
  split_ifs with h1 h2
  · refine ⟨j + q.den, h1, ?_⟩
    rw [fareyGamma_cast, Nat.cast_add]
    ring
  · refine ⟨j - q'.den, by omega, ?_⟩
    rw [fareyGamma'_cast, Nat.cast_sub h2]
    ring
  · refine ⟨j + q.den - q'.den, by omega, ?_⟩
    rw [Int.cast_add, fareyGamma_cast, fareyGamma'_cast, Nat.cast_sub (by omega), Nat.cast_add]
    ring

/-- Upper bound for a gap: if `s i` lies on the level `r0 + j`, then `s i + h_j` is a
projected value above `s i`, so the gap after `s i` is at most the predicted gap `h_j`. -/
private lemma gap_le_predictedGap {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowSetEnum D u r0 N s) {q q' : ℚ} (hF : FareyConsecutive N q q')
    (hq : q < ((u : ZMod D).val : ℚ) / D) (hq' : ((u : ZMod D).val : ℚ) / D < q')
    {i : ℤ} {j : ℕ} (hj : j < N)
    (hij : (s i : ZMod D) = (u : ZMod D) * ((r0 : ZMod D) + (j : ZMod D))) :
    s (i + 1) - s i ≤ predictedGap N (u : ZMod D).val D q q' j := by
  obtain ⟨j', hj', hres⟩ := exists_level_add_predictedGap (u : ZMod D) r0 hF hj
  -- `s i + h_j` has the residue of the level `r0 + j'`, so it is a value `s i'`
  have hmem : s i + predictedGap N (u : ZMod D).val D q q' j ∈ Set.range s := by
    rw [hs.range_eq, Set.mem_setOf_eq, one_le_count_hits_unit_iff]
    exact ⟨j', hj', by rw [hres, Int.cast_add, hij]⟩
  obtain ⟨i', hi'⟩ := hmem
  -- `s i < s i'`, hence `i + 1 ≤ i'` and `s (i + 1) ≤ s i'`
  have hpos := predictedGap_pos (N := N) (NeZero.pos D) hq hq' j
  have hlt : i < i' := hs.strictMono.lt_iff_lt.1 (by rw [hi']; linarith)
  have hle : s (i + 1) ≤ s i' := hs.strictMono.monotone (by omega)
  linarith

/-- Two different values with the same residue are at least `N` indices apart: they differ
by at least `D`, and `s (i + N) = s i + D`. -/
private lemma add_N_le_of_intCast_eq {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowSetEnum D u r0 N s) (hND : N < D) {i i' : ℤ} (hlt : i < i')
    (hres : (s i : ZMod D) = (s i' : ZMod D)) : i + N ≤ i' := by
  have hdvd : (D : ℤ) ∣ s i' - s i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ D).1 hres
  have hD := Int.le_of_dvd (sub_pos.2 (hs.strictMono hlt)) hdvd
  have hadd := (hs.isWindowEnum hND).add_N i
  by_contra hcon
  have hlt' := hs.strictMono (not_le.1 hcon)
  linarith

/-- A map of `{0, …, N − 1}` into itself that takes no value twice permutes the multiset
`range N`. -/
private lemma map_range_eq_range {N : ℕ} {f : ℕ → ℕ} (hf : ∀ k < N, f k < N)
    (hinj : ∀ k < N, ∀ k' < N, k < k' → f k ≠ f k') :
    (Multiset.range N).map f = Multiset.range N := by
  have hinjOn : Set.InjOn f (Finset.range N : Set ℕ) := by
    intro k hk k' hk' hkk'
    rw [Finset.mem_coe, Finset.mem_range] at hk hk'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hinj k hk k' hk' h hkk'
    · exact hinj k' hk' k hk h hkk'.symm
  have himg : (Finset.range N).image f = Finset.range N :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun k hk => Finset.mem_range.2 (hf k (Finset.mem_range.1 hk)))
      (by rw [Finset.card_image_of_injOn hinjOn])
  have hval := Finset.image_val_of_injOn hinjOn
  rw [himg] at hval
  exact hval.symm

/-- The levels of the `N` values of a block are pairwise different, so they are the `N`
levels of the window, each of them once (the block consists of the `N` cyclic gaps). -/
private lemma map_level_index_range {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowSetEnum D u r0 N s) (hND : N < D) {J : ℤ → ℕ}
    (hJN : ∀ k, J k < N)
    (hJ : ∀ k, (s k : ZMod D) = (u : ZMod D) * ((r0 : ZMod D) + (J k : ZMod D))) (i : ℤ) :
    (Multiset.range N).map (fun k : ℕ => J (i + k)) = Multiset.range N := by
  refine map_range_eq_range (fun k _ => hJN _) fun k _ k' hk' hkk' heq => ?_
  -- equal levels mean equal residues, and then the two indices are `N` apart
  have heq' : J (i + k) = J (i + k') := heq
  have hres : (s (i + k) : ZMod D) = (s (i + k') : ZMod D) := by rw [hJ, hJ, heq']
  have hfar := add_N_le_of_intCast_eq hs hND (by omega : i + (k : ℤ) < i + k') hres
  omega

/-- The three ranges `[0, N − b)`, `[N − b, b')` and `[b', N)` partition `{0, …, N − 1}`,
so the predicted gaps of the `N` levels are `N − b` times `γ`, `N − b'` times `γ'` and
`b + b' − N` times `γ + γ'`. -/
private lemma map_predictedGap_range {N m D : ℕ} {q q' : ℚ} (hF : FareyConsecutive N q q') :
    (Multiset.range N).map (predictedGap N m D q q') = gapBlockLt N m D q q' := by
  have hb : q.den ≤ N := hF.1.2.2
  have hb' : q'.den ≤ N := hF.2.1.2.2
  have hlt := hF.lt_den_add_den
  -- `range N = [0, N − b) + [N − b, b') + [b', N)`
  have hsplit : Multiset.range N = Multiset.range (N - q.den) +
      (Multiset.range (q.den + q'.den - N)).map (fun j => N - q.den + j) +
      (Multiset.range (N - q'.den)).map (fun j => q'.den + j) := by
    rw [← Multiset.range_add, (by omega : N - q.den + (q.den + q'.den - N) = q'.den),
      ← Multiset.range_add, Nat.add_sub_of_le hb']
  -- the predicted gap is constant on each of the three ranges
  have hγ : ∀ j ∈ Multiset.range (N - q.den),
      predictedGap N m D q q' j = fareyGamma m D q := by
    intro j hj
    rw [Multiset.mem_range] at hj
    unfold predictedGap
    rw [if_pos (by omega)]
  have hmid : ∀ j ∈ Multiset.range (q.den + q'.den - N),
      (predictedGap N m D q q' ∘ fun j => N - q.den + j) j =
        fareyGamma m D q + fareyGamma' m D q' := by
    intro j hj
    rw [Multiset.mem_range] at hj
    unfold predictedGap
    rw [Function.comp_apply, if_neg (by omega), if_neg (by omega)]
  have hγ' : ∀ j ∈ Multiset.range (N - q'.den),
      (predictedGap N m D q q' ∘ fun j => q'.den + j) j = fareyGamma' m D q' := by
    intro j _
    unfold predictedGap
    rw [Function.comp_apply, if_neg (by omega), if_pos (by omega)]
  unfold gapBlockLt
  rw [hsplit, Multiset.map_add, Multiset.map_add, Multiset.map_map, Multiset.map_map,
    Multiset.map_congr rfl hγ, Multiset.map_congr rfl hmid, Multiset.map_congr rfl hγ',
    Multiset.map_const', Multiset.map_const', Multiset.map_const', Multiset.card_range,
    Multiset.card_range, Multiset.card_range]
  exact add_right_comm _ _ _

/-- The predicted gaps of a block sum to `b'γ + bγ' = D` (equation `eq:gammasum`). -/
private lemma sum_gapBlockLt {N m D : ℕ} {q q' : ℚ} (hF : FareyConsecutive N q q') :
    (gapBlockLt N m D q q').sum = D := by
  have hb : q.den ≤ N := hF.1.2.2
  have hb' : q'.den ≤ N := hF.2.1.2.2
  have hlt := hF.lt_den_add_den
  have hsum := fareyGamma_sum (m := m) (D := D) hF
  unfold gapBlockLt
  rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
    Multiset.sum_replicate, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hb,
    Nat.cast_sub hb', Nat.cast_sub hlt.le, Nat.cast_add]
  linear_combination hsum

/-- Termwise `≤` with equal sums is termwise equality. -/
private lemma map_range_eq_of_le_of_sum_eq {N : ℕ} {g f : ℕ → ℤ} (hle : ∀ k < N, g k ≤ f k)
    (hsum : ((Multiset.range N).map g).sum = ((Multiset.range N).map f).sum) :
    (Multiset.range N).map g = (Multiset.range N).map f := by
  have hle' : ∀ k ∈ Finset.range N, g k ≤ f k := fun k hk => hle k (Finset.mem_range.1 hk)
  have heq := (Finset.sum_eq_sum_iff_of_le hle').1 hsum
  exact Multiset.map_congr rfl fun k hk => heq k (Finset.mem_range.2 (Multiset.mem_range.1 hk))

/-- **Corollary `cor:gapvalues` (a) for an arbitrary window.**  Let `N < D`, and let
`a/b < m/D < a'/b'` be the neighbours of `m/D` in the Farey sequence of order `N`, where
`m` represents the unit `u`.  Then every block of `N` consecutive gaps consists of `N − b`
gaps `γ`, `N − b'` gaps `γ'` and `b + b' − N` gaps `γ + γ'`. -/
theorem window_gap_values_lt {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hND : N < D) {q q' : ℚ} (hF : FareyConsecutive N q q')
    (hq : q < ((u : ZMod D).val : ℚ) / D) (hq' : ((u : ZMod D).val : ℚ) / D < q')
    (hs : IsWindowSetEnum D u r0 N s) (i : ℤ) :
    gapBlock s i N = gapBlockLt N (u : ZMod D).val D q q' := by
  -- the value `s k` lies on the level `r0 + J k`
  obtain ⟨J, hJN, hJ⟩ := exists_level_index hs
  -- no gap exceeds the predicted gap of its level
  have hle : ∀ k < N, s (i + k + 1) - s (i + k) ≤
      predictedGap N (u : ZMod D).val D q q' (J (i + k)) :=
    fun k _ => gap_le_predictedGap hs hF hq hq' (hJN _) (hJ _)
  -- the levels of a block are the levels of the window, so the predicted gaps of a block
  -- are `N − b` times `γ`, `N − b'` times `γ'` and `b + b' − N` times `γ + γ'`
  have hpred : (Multiset.range N).map
      (fun k : ℕ => predictedGap N (u : ZMod D).val D q q' (J (i + k))) =
      gapBlockLt N (u : ZMod D).val D q q' := by
    have h := congrArg (Multiset.map (predictedGap N (u : ZMod D).val D q q'))
      (map_level_index_range hs hND hJN hJ i)
    rw [Multiset.map_map, map_predictedGap_range hF] at h
    exact h
  -- the gaps and the predicted gaps of a block both sum to `D`, so they agree termwise
  refine (map_range_eq_of_le_of_sum_eq hle ?_).trans hpred
  rw [hpred, sum_gapBlockLt hF]
  exact sum_gapBlock (hs.isWindowEnum hND) i

end GapCore

section GapStrip

/-! ### Remark `rem:gapvalues` and Corollary `cor:gapvalues` for strips -/

/-- The members of a block of gaps are the gaps at its `N` indices. -/
private lemma mem_gapBlock {s : ℤ → ℤ} {i : ℤ} {N : ℕ} {x : ℤ} :
    x ∈ gapBlock s i N ↔ ∃ k < N, s (i + k + 1) - s (i + k) = x := by
  unfold gapBlock
  simp only [Multiset.mem_map, Multiset.mem_range]

/-- The members of the block that Corollary `cor:gapvalues` (a) predicts: `γ` if the count
`N − b` is positive, `γ'` if the count `N − b'` is positive, and `γ + γ'` in every case,
because the count `b + b' − N` is positive (Remark `rem:gapvalues`). -/
private lemma mem_gapBlockLt {N m D : ℕ} {q q' : ℚ} (hF : FareyConsecutive N q q') {x : ℤ} :
    x ∈ gapBlockLt N m D q q' ↔
      (x = fareyGamma m D q ∧ q.den < N) ∨ (x = fareyGamma' m D q' ∧ q'.den < N) ∨
        x = fareyGamma m D q + fareyGamma' m D q' := by
  have hlt := hF.lt_den_add_den
  have h1 : N - q.den ≠ 0 ↔ q.den < N := by omega
  have h2 : N - q'.den ≠ 0 ↔ q'.den < N := by omega
  have h3 : q.den + q'.den - N ≠ 0 := by omega
  unfold gapBlockLt
  rw [Multiset.mem_add, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate,
    Multiset.mem_replicate, h1, h2, or_assoc]
  tauto

/-- Remark `rem:gapvalues`: the gap values that occur.  They are `γ` (if the count `N − b` is
positive), `γ'` (if the count `N − b'` is positive) and `γ + γ'`, which always occurs. -/
theorem window_gap_range_lt {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hND : N < D) {q q' : ℚ} (hF : FareyConsecutive N q q')
    (hq : q < ((u : ZMod D).val : ℚ) / D) (hq' : ((u : ZMod D).val : ℚ) / D < q')
    (hs : IsWindowSetEnum D u r0 N s) :
    Set.range (fun i => s (i + 1) - s i) =
      {x : ℤ | (x = fareyGamma (u : ZMod D).val D q ∧ q.den < N) ∨
        (x = fareyGamma' (u : ZMod D).val D q' ∧ q'.den < N) ∨
        x = fareyGamma (u : ZMod D).val D q + fareyGamma' (u : ZMod D).val D q'} := by
  ext x
  rw [Set.mem_setOf_eq, ← mem_gapBlockLt hF]
  constructor
  · -- the gap at `i` is the first gap of the block that starts at `i`
    rintro ⟨i, rfl⟩
    rw [← window_gap_values_lt hND hF hq hq' hs i, mem_gapBlock]
    exact ⟨0, hs.N_pos, by rw [Nat.cast_zero, add_zero]⟩
  · -- every member of the predicted block is a gap of the block that starts at `0`
    intro hx
    rw [← window_gap_values_lt hND hF hq hq' hs 0, mem_gapBlock] at hx
    obtain ⟨k, -, rfl⟩ := hx
    exact ⟨0 + k, rfl⟩

/-- A set of integers inside a pair has at most two elements. -/
private lemma ncard_le_two_of_subset_pair {A : Set ℤ} {x y : ℤ} (h : A ⊆ {x, y}) :
    A.ncard ≤ 2 :=
  (Set.ncard_le_ncard h (Set.toFinite _)).trans
    ((Set.ncard_insert_le x {y}).trans (by rw [Set.ncard_singleton]))

/-- A set of integers inside a triple has at most three elements. -/
private lemma ncard_le_three_of_subset_triple {A : Set ℤ} {x y z : ℤ} (h : A ⊆ {x, y, z}) :
    A.ncard ≤ 3 :=
  (Set.ncard_le_ncard h (Set.toFinite _)).trans
    ((Set.ncard_insert_le x {y, z}).trans
      (Nat.succ_le_succ ((Set.ncard_insert_le y {z}).trans (by rw [Set.ncard_singleton]))))

/-- For `N ≥ D` every set-valued gap equals `1` (Corollary `cor:gapvalues` (b)), so fewer than
three distinct gap values occur. -/
private lemma window_set_gap_range_ncard_le_two_of_ge {D : ℕ} [NeZero D] {u : (ZMod D)ˣ}
    {r0 N : ℕ} {s : ℤ → ℤ} (hDN : D ≤ N) (hs : IsWindowSetEnum D u r0 N s) :
    (Set.range (fun i => s (i + 1) - s i)).ncard ≤ 2 := by
  refine ncard_le_two_of_subset_pair (x := 1) (y := 1) ?_
  rintro x ⟨i, rfl⟩
  exact Or.inl (window_set_gap_eq_one hDN hs i)

/-- For `N ≥ D` every multiset gap is `0` or `1` (Corollary `cor:gapvalues` (b)), so fewer
than three distinct gap values occur. -/
private lemma window_gap_range_ncard_le_two_of_ge {D : ℕ} [NeZero D] {u : (ZMod D)ˣ}
    {r0 N : ℕ} {s : ℤ → ℤ} (hDN : D ≤ N) (hs : IsWindowEnum D u r0 N s) :
    (Set.range (fun i => s (i + 1) - s i)).ncard ≤ 2 := by
  refine ncard_le_two_of_subset_pair (x := 0) (y := 1) ?_
  rintro x ⟨i, rfl⟩
  -- the gap at `i` is the first gap of the block that starts at `i`
  have hmem : s (i + 1) - s i ∈ gapBlock s i N :=
    mem_gapBlock.mpr ⟨0, hs.N_pos, by rw [Nat.cast_zero, add_zero]⟩
  rw [window_gap_values_ge hDN hs i, Multiset.mem_add, Multiset.mem_replicate,
    Multiset.mem_replicate] at hmem
  rcases hmem with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inr h
  · exact Or.inl h

/-- The three-distance theorem for the window: at most three distinct gap values.  The remark
states this for Part (a), that is, for `N < D`; for `N ≥ D` all gaps are equal by Part (b),
so no hypothesis on `N` is needed. -/
theorem window_gap_range_ncard_le_three {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowSetEnum D u r0 N s) :
    (Set.range (fun i => s (i + 1) - s i)).ncard ≤ 3 := by
  rcases Nat.lt_or_ge N D with hND | hDN
  · -- the Farey neighbours of `m / D` exist, and the gaps are among `γ`, `γ'`, `γ + γ'`
    obtain ⟨q, q', hF, hq, hq'⟩ := exists_farey_of_unit u hs.N_pos hND
    refine ncard_le_three_of_subset_triple (x := fareyGamma (u : ZMod D).val D q)
      (y := fareyGamma' (u : ZMod D).val D q')
      (z := fareyGamma (u : ZMod D).val D q + fareyGamma' (u : ZMod D).val D q') ?_
    rw [window_gap_range_lt hND hF hq hq' hs]
    rintro x (⟨rfl, -⟩ | ⟨rfl, -⟩ | rfl) <;> simp
  · have h2 := window_set_gap_range_ncard_le_two_of_ge hDN hs
    omega

/-- The three-distance theorem for the window, multiset convention: at most three distinct gap
values.  Below `D` levels a multiset enumeration is a set enumeration; for `N ≥ D` the gaps
are `0` and `1` by Part (b). -/
theorem window_gap_range_ncard_le_three_multiset {D : ℕ} [NeZero D] {u : (ZMod D)ˣ}
    {r0 N : ℕ} {s : ℤ → ℤ} (hs : IsWindowEnum D u r0 N s) :
    (Set.range (fun i => s (i + 1) - s i)).ncard ≤ 3 := by
  rcases Nat.lt_or_ge N D with hND | hDN
  · exact window_gap_range_ncard_le_three (hs.isWindowSetEnum hND)
  · have h2 := window_gap_range_ncard_le_two_of_ge hDN hs
    omega

/-- Remark `rem:gapvalues`: three distinct gap values occur exactly when both counts `N − b`
and `N − b'` are positive and `γ ≠ γ'`. -/
theorem window_gap_range_ncard_eq_three_iff {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hND : N < D) {q q' : ℚ} (hF : FareyConsecutive N q q')
    (hq : q < ((u : ZMod D).val : ℚ) / D) (hq' : ((u : ZMod D).val : ℚ) / D < q')
    (hs : IsWindowSetEnum D u r0 N s) :
    (Set.range (fun i => s (i + 1) - s i)).ncard = 3 ↔
      q.den < N ∧ q'.den < N ∧
        fareyGamma (u : ZMod D).val D q ≠ fareyGamma' (u : ZMod D).val D q' := by
  have hγ := fareyGamma_pos (NeZero.pos D) hq
  have hγ' := fareyGamma'_pos (NeZero.pos D) hq'
  have hrange := window_gap_range_lt hND hF hq hq' hs
  constructor
  · intro h3
    -- a set with three elements does not lie in a pair
    have hpair : ∀ x y : ℤ, ¬ Set.range (fun i => s (i + 1) - s i) ⊆ {x, y} := by
      intro x y hsub
      have h2 := ncard_le_two_of_subset_pair hsub
      omega
    refine ⟨?_, ?_, ?_⟩
    · -- if the count `N − b` vanishes, the gaps are among `γ'` and `γ + γ'`
      by_contra hb
      refine hpair (fareyGamma' (u : ZMod D).val D q')
        (fareyGamma (u : ZMod D).val D q + fareyGamma' (u : ZMod D).val D q') ?_
      rw [hrange]
      rintro x (⟨-, hlt⟩ | ⟨rfl, -⟩ | rfl)
      · exact absurd hlt hb
      · exact Or.inl rfl
      · exact Or.inr rfl
    · -- if the count `N − b'` vanishes, the gaps are among `γ` and `γ + γ'`
      by_contra hb'
      refine hpair (fareyGamma (u : ZMod D).val D q)
        (fareyGamma (u : ZMod D).val D q + fareyGamma' (u : ZMod D).val D q') ?_
      rw [hrange]
      rintro x (⟨rfl, -⟩ | ⟨-, hlt⟩ | rfl)
      · exact Or.inl rfl
      · exact absurd hlt hb'
      · exact Or.inr rfl
    · -- if `γ = γ'`, the gaps are among `γ` and `γ + γ'`
      intro heq
      refine hpair (fareyGamma (u : ZMod D).val D q)
        (fareyGamma (u : ZMod D).val D q + fareyGamma' (u : ZMod D).val D q') ?_
      rw [hrange]
      rintro x (⟨rfl, -⟩ | ⟨rfl, -⟩ | rfl)
      · exact Or.inl rfl
      · exact Or.inl heq.symm
      · exact Or.inr rfl
  · -- otherwise the gaps are `γ`, `γ'` and `γ + γ'`, and `γ + γ'` exceeds `γ` and `γ'`
    rintro ⟨hb, hb', hne⟩
    rw [hrange, Set.ncard_eq_three]
    refine ⟨fareyGamma (u : ZMod D).val D q, fareyGamma' (u : ZMod D).val D q',
      fareyGamma (u : ZMod D).val D q + fareyGamma' (u : ZMod D).val D q', hne, by omega,
      by omega, ?_⟩
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hb, hb', and_true]

/-- Remark `rem:gapvalues` ("Fewer than three distinct values occur exactly when a count
`N − b` or `N − b'` vanishes or `γ = γ'`"). -/
theorem window_gap_range_ncard_lt_three_iff {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hND : N < D) {q q' : ℚ} (hF : FareyConsecutive N q q')
    (hq : q < ((u : ZMod D).val : ℚ) / D) (hq' : ((u : ZMod D).val : ℚ) / D < q')
    (hs : IsWindowSetEnum D u r0 N s) :
    (Set.range (fun i => s (i + 1) - s i)).ncard < 3 ↔
      N - q.den = 0 ∨ N - q'.den = 0 ∨
        fareyGamma (u : ZMod D).val D q = fareyGamma' (u : ZMod D).val D q' := by
  have hle := window_gap_range_ncard_le_three hs
  have hiff := window_gap_range_ncard_eq_three_iff hND hF hq hq' hs
  have hb : q.den ≤ N := hF.1.2.2
  have hb' : q'.den ≤ N := hF.2.1.2.2
  constructor
  · intro hlt
    by_contra hcon
    have hne : fareyGamma (u : ZMod D).val D q ≠ fareyGamma' (u : ZMod D).val D q' :=
      fun heq => hcon (Or.inr (Or.inr heq))
    have h3 := hiff.mpr ⟨by omega, by omega, hne⟩
    omega
  · intro hor
    by_contra hge
    have h3 : (Set.range (fun i => s (i + 1) - s i)).ncard = 3 := by omega
    obtain ⟨h1, h2, hne⟩ := hiff.mp h3
    rcases hor with h | h | h
    · omega
    · omega
    · exact hne h

/-- Remark `rem:gapvalues` ("at most three distinct gap values occur, and if there are three,
the largest is the sum of the other two"): if three distinct gap values occur, they are `x`,
`y` and `x + y` for two different positive integers `x` and `y`.  No hypothesis on `N` is
needed: three distinct values occur only for `N < D`. -/
theorem window_gap_range_three_values {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowSetEnum D u r0 N s)
    (h3 : (Set.range (fun i => s (i + 1) - s i)).ncard = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      Set.range (fun i => s (i + 1) - s i) = {x, y, x + y} := by
  rcases Nat.lt_or_ge N D with hND | hDN
  · -- the three values are `γ`, `γ'` and `γ + γ'` for the Farey neighbours of `m / D`
    obtain ⟨q, q', hF, hq, hq'⟩ := exists_farey_of_unit u hs.N_pos hND
    obtain ⟨hb, hb', hne⟩ := (window_gap_range_ncard_eq_three_iff hND hF hq hq' hs).mp h3
    refine ⟨_, _, fareyGamma_pos (NeZero.pos D) hq, fareyGamma'_pos (NeZero.pos D) hq', hne,
      ?_⟩
    rw [window_gap_range_lt hND hF hq hq' hs]
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hb, hb', and_true]
  · have h2 := window_set_gap_range_ncard_le_two_of_ge hDN hs
    omega

/-- Remark `rem:gapvalues`, multiset convention: if three distinct gap values occur, they are
`x`, `y` and `x + y` for two different positive integers `x` and `y`. -/
theorem window_gap_range_three_values_multiset {D : ℕ} [NeZero D] {u : (ZMod D)ˣ}
    {r0 N : ℕ} {s : ℤ → ℤ} (hs : IsWindowEnum D u r0 N s)
    (h3 : (Set.range (fun i => s (i + 1) - s i)).ncard = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      Set.range (fun i => s (i + 1) - s i) = {x, y, x + y} := by
  rcases Nat.lt_or_ge N D with hND | hDN
  · -- below `D` levels the multiset enumeration is a set enumeration
    exact window_gap_range_three_values (hs.isWindowSetEnum hND) h3
  · have h2 := window_gap_range_ncard_le_two_of_ge hDN hs
    omega

/-- The representative `m ∈ {0, …, D − 1}` of `−αβ⁻¹` modulo `D` (Section 4.4). -/
def mRep (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] : ℕ :=
  ((multiplier α β h : (ZMod (α ^ 2 + β ^ 2))ˣ) : ZMod (α ^ 2 + β ^ 2)).val

/-- **Equation `eq:residue`** with the representative `m` of Section 4.4: `c_r ≡ m r (mod D)`,
that is, the residue map `r ↦ c_r = −αβ⁻¹ r` is the multiplication by `m`. -/
lemma c_r_eq_mRep_mul (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] (r : ℤ) :
    c_r α β h r = ((mRep α β h : ℕ) : ZMod (α ^ 2 + β ^ 2)) * (r : ZMod (α ^ 2 + β ^ 2)) := by
  unfold c_r mRep
  rw [ZMod.natCast_zmod_val]

/-- `m β ≡ −α (mod D)`. -/
theorem mRep_mul_beta (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] :
    ((mRep α β h : ℕ) : ZMod (α ^ 2 + β ^ 2)) * (β : ZMod (α ^ 2 + β ^ 2)) =
      -(α : ZMod (α ^ 2 + β ^ 2)) := by
  have hα : ((alpha_unit α β h : (ZMod (α ^ 2 + β ^ 2))ˣ) : ZMod (α ^ 2 + β ^ 2)) = α :=
    ZMod.coe_unitOfCoprime α (coprime_alpha_D α β h)
  have hβ : ((beta_unit α β h : (ZMod (α ^ 2 + β ^ 2))ˣ) : ZMod (α ^ 2 + β ^ 2)) = β :=
    ZMod.coe_unitOfCoprime β (coprime_beta_D α β h)
  unfold mRep multiplier
  rw [ZMod.natCast_zmod_val, ← hβ, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul,
    Units.val_neg, Units.val_one, neg_one_mul, hα]

/-- `m` is the only number below `D` with `m β ≡ −α (mod D)`; used to evaluate `mRep`. -/
theorem mRep_eq_of_mul_beta (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] (m : ℕ)
    (hm : m < α ^ 2 + β ^ 2)
    (hmul : ((m : ℕ) : ZMod (α ^ 2 + β ^ 2)) * (β : ZMod (α ^ 2 + β ^ 2)) =
      -(α : ZMod (α ^ 2 + β ^ 2))) : mRep α β h = m := by
  -- `β` is a unit modulo `D`, so it cancels
  have hβ : IsUnit (β : ZMod (α ^ 2 + β ^ 2)) := by
    rw [← ZMod.coe_unitOfCoprime β (coprime_beta_D α β h)]
    exact Units.isUnit _
  have hcast : ((mRep α β h : ℕ) : ZMod (α ^ 2 + β ^ 2)) = (m : ZMod (α ^ 2 + β ^ 2)) :=
    hβ.mul_left_injective ((mRep_mul_beta α β h).trans hmul.symm)
  unfold mRep at hcast ⊢
  rw [ZMod.natCast_zmod_val] at hcast
  rw [hcast, ZMod.val_cast_of_lt hm]

/-- Section 7.3: `m < D`. -/
theorem mRep_lt (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] :
    mRep α β h < α ^ 2 + β ^ 2 :=
  ZMod.val_lt _

/-- Proof of Corollary `cor:gapvalues` (a) and Remark `rem:gapvalues`: `gcd(m, D) = 1`. -/
theorem mRep_coprime (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] :
    Nat.Coprime (mRep α β h) (α ^ 2 + β ^ 2) :=
  ZMod.val_coe_unit_coprime (multiplier α β h)

/-- Section 7.3: `m ≥ 1` for `α, β ≥ 1`; with `mRep_lt`, `m ∈ {1, …, D − 1}`. -/
theorem mRep_pos (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β)
    [NeZero (α ^ 2 + β ^ 2)] : 0 < mRep α β h := by
  rcases Nat.eq_zero_or_pos (mRep α β h) with h0 | hpos
  · -- `m = 0` would give `D = gcd(0, D) = 1`, but `D ≥ 2`
    have hc := mRep_coprime α β h
    rw [h0, Nat.coprime_zero_left] at hc
    have ha := pow_pos hα 2
    have hb := pow_pos hβ 2
    omega
  · exact hpos

/-- Section 7.3 ("let `m ∈ {1, …, D − 1}` be the representative of `−αβ⁻¹` modulo `D`"):
`0 < m < D` for `α, β ≥ 1`. -/
theorem mRep_mem_Ioo (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β)
    [NeZero (α ^ 2 + β ^ 2)] : mRep α β h ∈ Finset.Ioo 0 (α ^ 2 + β ^ 2) :=
  Finset.mem_Ioo.mpr ⟨mRep_pos α β h hα hβ, mRep_lt α β h⟩

/-- Corollary `cor:gapvalues` (a), first sentence, for the lattice of the paper: for
`0 < N < D` the fraction `m / D` with `m = mRep α β h` lies strictly between two consecutive
terms of the Farey sequence of order `N`. -/
theorem cor_gapvalues_exists_farey (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    {N : ℕ} (hN : 0 < N) (hND : N < α ^ 2 + β ^ 2) :
    ∃ q q' : ℚ, FareyConsecutive N q q' ∧
      q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) ∧
      (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q' :=
  exists_farey_of_unit (multiplier α β h) hN hND

/-- Corollary `cor:gapvalues` (a), set convention, for an interval `[a, b]` of levels. -/
theorem cor_gapvalues_lt_set_levels (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (a b : ℤ) (hND : (b + 1 - a).toNat < α ^ 2 + β ^ 2)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    {q q' : ℚ} (hF : FareyConsecutive (b + 1 - a).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' S) (i : ℤ) :
    gapBlock s i (b + 1 - a).toNat =
      gapBlockLt (b + 1 - a).toNat (mRep α β h) (α ^ 2 + β ^ 2) q q' :=
  window_gap_values_lt hND hF hq hq' (isWindowSetEnum_of_range α β h a b S hS s hs hrange) i

/-- Corollary `cor:gapvalues` (a), multiset convention, for an interval `[a, b]` of levels. -/
theorem cor_gapvalues_lt_multiset_levels (α β : ℕ) (h : Nat.Coprime α β)
    [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ) (hND : (b + 1 - a).toNat < α ^ 2 + β ^ 2)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    {q q' : ℚ} (hF : FareyConsecutive (b + 1 - a).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde α β (e j)) i (b + 1 - a).toNat =
      gapBlockLt (b + 1 - a).toNat (mRep α β h) (α ^ 2 + β ^ 2) q q' :=
  -- below `D` levels the multiset enumeration is a set enumeration
  window_gap_values_lt hND hF hq hq'
    ((isWindowEnum_of_enumeration α β h a b S hS e he).isWindowSetEnum hND) i

/-- Corollary `cor:gapvalues` (b), set convention, for an interval `[a, b]` of levels. -/
theorem cor_gapvalues_ge_set_levels (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (hDN : α ^ 2 + β ^ 2 ≤ (b + 1 - a).toNat)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' S) (i : ℤ) :
    s (i + 1) - s i = 1 := by
  haveI := neZero_sq_add_sq α β h
  exact window_set_gap_eq_one hDN (isWindowSetEnum_of_range α β h a b S hS s hs hrange) i

/-- Corollary `cor:gapvalues` (b), multiset convention, for an interval `[a, b]` of levels. -/
theorem cor_gapvalues_ge_multiset_levels (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (hDN : α ^ 2 + β ^ 2 ≤ (b + 1 - a).toNat)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde α β (e j)) i (b + 1 - a).toNat =
      Multiset.replicate (α ^ 2 + β ^ 2) 1 +
        Multiset.replicate ((b + 1 - a).toNat - (α ^ 2 + β ^ 2)) 0 := by
  haveI := neZero_sq_add_sq α β h
  exact window_gap_values_ge hDN (isWindowEnum_of_enumeration α β h a b S hS e he) i

/-- `N = b + 1 − a` for the first level `a = −⌊ωβ⌋` and the last level `b = ⌊ωα⌋` of the
strip (equation `eq:r_range`): the form in which the level versions state the number of
levels. -/
private lemma strip_levelNumber_eq (α β : ℕ) (ω : ℝ) :
    ⌊ω * α⌋ + ⌊ω * β⌋ + 1 = ⌊ω * α⌋ + 1 - -⌊ω * β⌋ := by
  ring

/-- **Corollary `cor:gapvalues` (a) of the paper, set convention.** -/
theorem cor_gapvalues_lt_set (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    [NeZero (α ^ 2 + β ^ 2)]
    (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2)
    {q q' : ℚ} (hF : FareyConsecutive (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPoints α β ω) (i : ℤ) :
    gapBlock s i (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat =
      gapBlockLt (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat (mRep α β h) (α ^ 2 + β ^ 2) q q' := by
  rw [strip_levelNumber_eq] at hND hF ⊢
  exact cor_gapvalues_lt_set_levels α β h (-⌊ω * β⌋) ⌊ω * α⌋ hND (acceptedPoints α β ω)
    (mem_acceptedPoints_iff_levels α β hβ ω) hF hq hq' s hs hrange i

/-- **Corollary `cor:gapvalues` (a) of the paper, multiset convention.** -/
theorem cor_gapvalues_lt_multiset (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    [NeZero (α ^ 2 + β ^ 2)]
    (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2)
    {q q' : ℚ} (hF : FareyConsecutive (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω})
    (he : Monotone (fun i => ptilde α β (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde α β (e j)) i (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat =
      gapBlockLt (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat (mRep α β h) (α ^ 2 + β ^ 2) q q' := by
  rw [strip_levelNumber_eq] at hND hF ⊢
  exact cor_gapvalues_lt_multiset_levels α β h (-⌊ω * β⌋) ⌊ω * α⌋ hND (acceptedPoints α β ω)
    (mem_acceptedPoints_iff_levels α β hβ ω) hF hq hq' e he i

/-- **Corollary `cor:gapvalues` (b) of the paper, set convention.** -/
theorem cor_gapvalues_ge_set (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hDN : α ^ 2 + β ^ 2 ≤ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat)
    (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPoints α β ω) (i : ℤ) :
    s (i + 1) - s i = 1 := by
  rw [strip_levelNumber_eq] at hDN
  exact cor_gapvalues_ge_set_levels α β h (-⌊ω * β⌋) ⌊ω * α⌋ hDN (acceptedPoints α β ω)
    (mem_acceptedPoints_iff_levels α β hβ ω) s hs hrange i

/-- **Corollary `cor:gapvalues` (b) of the paper, multiset convention.** -/
theorem cor_gapvalues_ge_multiset (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hDN : α ^ 2 + β ^ 2 ≤ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω})
    (he : Monotone (fun i => ptilde α β (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde α β (e j)) i (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat =
      Multiset.replicate (α ^ 2 + β ^ 2) 1 +
        Multiset.replicate ((⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat - (α ^ 2 + β ^ 2)) 0 := by
  rw [strip_levelNumber_eq] at hDN ⊢
  exact cor_gapvalues_ge_multiset_levels α β h (-⌊ω * β⌋) ⌊ω * α⌋ hDN (acceptedPoints α β ω)
    (mem_acceptedPoints_iff_levels α β hβ ω) e he i

/-- Remark `rem:gapvalues`, last sentence: Corollary `cor:gapvalues` (a) for a shifted
window, set convention. -/
theorem cor_gapvalues_lt_set_shifted (α β : ℕ) (h : Nat.Coprime α β) (ω t : ℝ)
    [NeZero (α ^ 2 + β ^ 2)] (hND : (levelCount α β ω t).toNat < α ^ 2 + β ^ 2)
    {q q' : ℚ} (hF : FareyConsecutive (levelCount α β ω t).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPointsShifted α β ω t) (i : ℤ) :
    gapBlock s i (levelCount α β ω t).toNat =
      gapBlockLt (levelCount α β ω t).toNat (mRep α β h) (α ^ 2 + β ^ 2) q q' := by
  rw [levelCount_eq] at hND hF ⊢
  exact cor_gapvalues_lt_set_levels α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋ hND
    (acceptedPointsShifted α β ω t) (mem_acceptedPointsShifted_iff_levels α β ω t) hF hq hq'
    s hs hrange i

/-- Corollary `cor:gapvalues` (a) for a shifted window, multiset convention. -/
theorem cor_gapvalues_lt_multiset_shifted (α β : ℕ) (h : Nat.Coprime α β) (ω t : ℝ)
    [NeZero (α ^ 2 + β ^ 2)] (hND : (levelCount α β ω t).toNat < α ^ 2 + β ^ 2)
    {q q' : ℚ} (hF : FareyConsecutive (levelCount α β ω t).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t})
    (he : Monotone (fun i => ptilde α β (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde α β (e j)) i (levelCount α β ω t).toNat =
      gapBlockLt (levelCount α β ω t).toNat (mRep α β h) (α ^ 2 + β ^ 2) q q' := by
  rw [levelCount_eq] at hND hF ⊢
  exact cor_gapvalues_lt_multiset_levels α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋ hND
    (acceptedPointsShifted α β ω t) (mem_acceptedPointsShifted_iff_levels α β ω t) hF hq hq'
    e he i

/-- Corollary `cor:gapvalues` (b) for a shifted window, set convention. -/
theorem cor_gapvalues_ge_set_shifted (α β : ℕ) (h : Nat.Coprime α β) (ω t : ℝ)
    (hDN : α ^ 2 + β ^ 2 ≤ (levelCount α β ω t).toNat)
    (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPointsShifted α β ω t) (i : ℤ) :
    s (i + 1) - s i = 1 := by
  rw [levelCount_eq] at hDN
  exact cor_gapvalues_ge_set_levels α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋ hDN
    (acceptedPointsShifted α β ω t) (mem_acceptedPointsShifted_iff_levels α β ω t) s hs
    hrange i

/-- Corollary `cor:gapvalues` (b) for a shifted window, multiset convention. -/
theorem cor_gapvalues_ge_multiset_shifted (α β : ℕ) (h : Nat.Coprime α β) (ω t : ℝ)
    (hDN : α ^ 2 + β ^ 2 ≤ (levelCount α β ω t).toNat)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t})
    (he : Monotone (fun i => ptilde α β (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde α β (e j)) i (levelCount α β ω t).toNat =
      Multiset.replicate (α ^ 2 + β ^ 2) 1 +
        Multiset.replicate ((levelCount α β ω t).toNat - (α ^ 2 + β ^ 2)) 0 := by
  rw [levelCount_eq] at hDN ⊢
  exact cor_gapvalues_ge_multiset_levels α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋ hDN
    (acceptedPointsShifted α β ω t) (mem_acceptedPointsShifted_iff_levels α β ω t) e he i

/-! ### Remark `rem:gapvalues` for the lattice points

The statements `window_gap_range_lt`, `window_gap_range_ncard_le_three`,
`window_gap_range_three_values`, `window_gap_range_ncard_lt_three_iff` and
`window_gap_range_ncard_eq_three_iff` for the lattice points of the paper, in both conventions:
for an interval `[a, b]` of levels (suffix `_levels`), for the strip of Section 2 (no suffix)
and for the shifted window of Section 7.2 (suffix `_shifted`).  Here `m = mRep α β h`.  The
statements that name the Farey neighbours assume `N < D`, as Corollary `cor:gapvalues` (a)
does; the bound by three and the statement on three values hold for every number of levels.
The Farey neighbours exist for `0 < N < D` (`cor_gapvalues_exists_farey`), and so do the
enumerations: for `a ≤ b` (`exists_levels_enumeration`, `exists_levels_set_enumeration`), for
`ω ≥ 0` (`exists_strip_enumeration`, `exists_strip_set_enumeration`) and for `N_t ≥ 1`
(`exists_shifted_enumeration`, `exists_shifted_set_enumeration`). -/

/-- Remark `rem:gapvalues` for the lattice of the paper ("The latter happens exactly when
`D = b + b'`, and then `γ = γ' = 1`"): for `m = mRep α β h`, where `gcd(m, D) = 1`
(`mRep_coprime`), and for the Farey neighbours `q < m / D < q'` of any order `N`, one has
`γ = γ'` if and only if `D = q.den + q'.den`, and then `γ = γ' = 1`. -/
theorem rem_gapvalues_gamma_eq_iff (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    {N : ℕ} {q q' : ℚ} (hF : FareyConsecutive N q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q') :
    (fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q = fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' ↔
        α ^ 2 + β ^ 2 = q.den + q'.den) ∧
      (fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q = fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' →
        fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q = 1 ∧
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' = 1) := by
  have hc := mRep_coprime α β h
  refine ⟨fareyGamma_eq_iff hc hF hq hq', fun heq => ?_⟩
  have h1 := fareyGamma_eq_one_of_eq hc hF hq hq' heq
  exact ⟨h1, heq.symm.trans h1⟩

/-- Remark `rem:gapvalues` for an interval `[a, b]` of levels, set convention: the gap values that
occur are `γ` (if `q.den < N`), `γ'` (if `q'.den < N`) and `γ + γ'`, for the Farey neighbours
`q < m / D < q'` of order `N`. -/
theorem rem_gapvalues_range_set_levels (α β : ℕ) (h : Nat.Coprime α β)
    [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ) (hND : (b + 1 - a).toNat < α ^ 2 + β ^ 2)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    {q q' : ℚ} (hF : FareyConsecutive (b + 1 - a).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' S) :
    Set.range (fun i => s (i + 1) - s i) =
      {x : ℤ |
        (x = fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q ∧ q.den < (b + 1 - a).toNat) ∨
        (x = fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' ∧ q'.den < (b + 1 - a).toNat) ∨
        x = fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q +
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q'} :=
  window_gap_range_lt hND hF hq hq'
    (isWindowSetEnum_of_range α β h a b S hS s hs hrange)

/-- Remark `rem:gapvalues` for an interval `[a, b]` of levels, multiset convention: the gap values
that occur are `γ` (if `q.den < N`), `γ'` (if `q'.den < N`) and `γ + γ'`, for the Farey neighbours
`q < m / D < q'` of order `N`. -/
theorem rem_gapvalues_range_multiset_levels (α β : ℕ) (h : Nat.Coprime α β)
    [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ) (hND : (b + 1 - a).toNat < α ^ 2 + β ^ 2)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    {q q' : ℚ} (hF : FareyConsecutive (b + 1 - a).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) :
    Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i)) =
      {x : ℤ |
        (x = fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q ∧ q.den < (b + 1 - a).toNat) ∨
        (x = fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' ∧ q'.den < (b + 1 - a).toNat) ∨
        x = fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q +
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q'} :=
  -- below `D` levels the multiset enumeration is a set enumeration
  window_gap_range_lt (s := fun j => ptilde α β (e j)) hND hF hq hq'
    ((isWindowEnum_of_enumeration α β h a b S hS e he).isWindowSetEnum hND)

/-- Remark `rem:gapvalues` for an interval `[a, b]` of levels, set convention: at most three
distinct gap values occur. -/
theorem rem_gapvalues_ncard_le_three_set_levels (α β : ℕ) (h : Nat.Coprime α β)
    (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' S) :
    (Set.range (fun i => s (i + 1) - s i)).ncard ≤ 3 := by
  haveI := neZero_sq_add_sq α β h
  exact window_gap_range_ncard_le_three
    (isWindowSetEnum_of_range α β h a b S hS s hs hrange)

/-- Remark `rem:gapvalues` for an interval `[a, b]` of levels, multiset convention: at most three
distinct gap values occur. -/
theorem rem_gapvalues_ncard_le_three_multiset_levels (α β : ℕ) (h : Nat.Coprime α β)
    (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) :
    (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard ≤ 3 := by
  haveI := neZero_sq_add_sq α β h
  exact window_gap_range_ncard_le_three_multiset (s := fun j => ptilde α β (e j))
    (isWindowEnum_of_enumeration α β h a b S hS e he)

/-- Remark `rem:gapvalues` for an interval `[a, b]` of levels, set convention: if three distinct gap
values occur, the largest is the sum of the other two: the values are `x`, `y` and `x + y` for two
different positive integers `x` and `y`. -/
theorem rem_gapvalues_three_values_set_levels (α β : ℕ) (h : Nat.Coprime α β)
    (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' S)
    (h3 : (Set.range (fun i => s (i + 1) - s i)).ncard = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      Set.range (fun i => s (i + 1) - s i) = {x, y, x + y} := by
  haveI := neZero_sq_add_sq α β h
  exact window_gap_range_three_values
    (isWindowSetEnum_of_range α β h a b S hS s hs hrange) h3

/-- Remark `rem:gapvalues` for an interval `[a, b]` of levels, multiset convention: if three
distinct gap values occur, the largest is the sum of the other two: the values are `x`, `y` and
`x + y` for two different positive integers `x` and `y`. -/
theorem rem_gapvalues_three_values_multiset_levels (α β : ℕ) (h : Nat.Coprime α β)
    (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i)))
    (h3 : (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i)) = {x, y, x + y} := by
  haveI := neZero_sq_add_sq α β h
  exact window_gap_range_three_values_multiset (s := fun j => ptilde α β (e j))
    (isWindowEnum_of_enumeration α β h a b S hS e he) h3

/-- Remark `rem:gapvalues` for an interval `[a, b]` of levels, set convention: fewer than three
distinct gap values occur exactly when a count `N − q.den` or `N − q'.den` vanishes or `γ = γ'`. -/
theorem rem_gapvalues_ncard_lt_three_iff_set_levels (α β : ℕ) (h : Nat.Coprime α β)
    [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ) (hND : (b + 1 - a).toNat < α ^ 2 + β ^ 2)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    {q q' : ℚ} (hF : FareyConsecutive (b + 1 - a).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' S) :
    (Set.range (fun i => s (i + 1) - s i)).ncard < 3 ↔
      (b + 1 - a).toNat - q.den = 0 ∨ (b + 1 - a).toNat - q'.den = 0 ∨
        fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q =
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' :=
  window_gap_range_ncard_lt_three_iff hND hF hq hq'
    (isWindowSetEnum_of_range α β h a b S hS s hs hrange)

/-- Remark `rem:gapvalues` for an interval `[a, b]` of levels, multiset convention: fewer than three
distinct gap values occur exactly when a count `N − q.den` or `N − q'.den` vanishes or `γ = γ'`. -/
theorem rem_gapvalues_ncard_lt_three_iff_multiset_levels (α β : ℕ) (h : Nat.Coprime α β)
    [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ) (hND : (b + 1 - a).toNat < α ^ 2 + β ^ 2)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    {q q' : ℚ} (hF : FareyConsecutive (b + 1 - a).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) :
    (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard < 3 ↔
      (b + 1 - a).toNat - q.den = 0 ∨ (b + 1 - a).toNat - q'.den = 0 ∨
        fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q =
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' :=
  -- below `D` levels the multiset enumeration is a set enumeration
  window_gap_range_ncard_lt_three_iff (s := fun j => ptilde α β (e j)) hND hF hq hq'
    ((isWindowEnum_of_enumeration α β h a b S hS e he).isWindowSetEnum hND)

/-- Remark `rem:gapvalues` for an interval `[a, b]` of levels, set convention: three distinct gap
values occur exactly when `q.den < N`, `q'.den < N` and `γ ≠ γ'`. -/
theorem rem_gapvalues_ncard_eq_three_iff_set_levels (α β : ℕ) (h : Nat.Coprime α β)
    [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ) (hND : (b + 1 - a).toNat < α ^ 2 + β ^ 2)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    {q q' : ℚ} (hF : FareyConsecutive (b + 1 - a).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' S) :
    (Set.range (fun i => s (i + 1) - s i)).ncard = 3 ↔
      q.den < (b + 1 - a).toNat ∧ q'.den < (b + 1 - a).toNat ∧
        fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q ≠
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' :=
  window_gap_range_ncard_eq_three_iff hND hF hq hq'
    (isWindowSetEnum_of_range α β h a b S hS s hs hrange)

/-- Remark `rem:gapvalues` for an interval `[a, b]` of levels, multiset convention: three distinct
gap values occur exactly when `q.den < N`, `q'.den < N` and `γ ≠ γ'`. -/
theorem rem_gapvalues_ncard_eq_three_iff_multiset_levels (α β : ℕ) (h : Nat.Coprime α β)
    [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ) (hND : (b + 1 - a).toNat < α ^ 2 + β ^ 2)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    {q q' : ℚ} (hF : FareyConsecutive (b + 1 - a).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) :
    (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard = 3 ↔
      q.den < (b + 1 - a).toNat ∧ q'.den < (b + 1 - a).toNat ∧
        fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q ≠
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' :=
  -- below `D` levels the multiset enumeration is a set enumeration
  window_gap_range_ncard_eq_three_iff (s := fun j => ptilde α β (e j)) hND hF hq hq'
    ((isWindowEnum_of_enumeration α β h a b S hS e he).isWindowSetEnum hND)

/-- Remark `rem:gapvalues` for the strip of Section 2, set convention: the gap values that occur are
`γ` (if `q.den < N`), `γ'` (if `q'.den < N`) and `γ + γ'`, for the Farey neighbours `q < m / D < q'`
of order `N`. -/
theorem rem_gapvalues_range_set (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (ω : ℝ) [NeZero (α ^ 2 + β ^ 2)] (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2)
    {q q' : ℚ} (hF : FareyConsecutive (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' acceptedPoints α β ω) :
    Set.range (fun i => s (i + 1) - s i) =
      {x : ℤ |
        (x = fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q ∧
          q.den < (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) ∨
        (x = fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' ∧
          q'.den < (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) ∨
        x = fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q +
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q'} := by
  rw [strip_levelNumber_eq] at hND hF ⊢
  exact rem_gapvalues_range_set_levels α β h (-⌊ω * β⌋) ⌊ω * α⌋ hND (acceptedPoints α β ω)
    (mem_acceptedPoints_iff_levels α β hβ ω) hF hq hq' s hs hrange

/-- Remark `rem:gapvalues` for the strip of Section 2, multiset convention: the gap values that
occur are `γ` (if `q.den < N`), `γ'` (if `q'.den < N`) and `γ + γ'`, for the Farey neighbours
`q < m / D < q'` of order `N`. -/
theorem rem_gapvalues_range_multiset (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (ω : ℝ) [NeZero (α ^ 2 + β ^ 2)] (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2)
    {q q' : ℚ} (hF : FareyConsecutive (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω}) (he : Monotone (fun i => ptilde α β (e i))) :
    Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i)) =
      {x : ℤ |
        (x = fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q ∧
          q.den < (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) ∨
        (x = fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' ∧
          q'.den < (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) ∨
        x = fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q +
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q'} := by
  rw [strip_levelNumber_eq] at hND hF ⊢
  exact rem_gapvalues_range_multiset_levels α β h (-⌊ω * β⌋) ⌊ω * α⌋ hND (acceptedPoints α β ω)
    (mem_acceptedPoints_iff_levels α β hβ ω) hF hq hq' e he

/-- Remark `rem:gapvalues` for the strip of Section 2, set convention: at most three distinct gap
values occur. -/
theorem rem_gapvalues_ncard_le_three_set (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (ω : ℝ)
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' acceptedPoints α β ω) :
    (Set.range (fun i => s (i + 1) - s i)).ncard ≤ 3 :=
  rem_gapvalues_ncard_le_three_set_levels α β h (-⌊ω * β⌋) ⌊ω * α⌋ (acceptedPoints α β ω)
    (mem_acceptedPoints_iff_levels α β hβ ω) s hs hrange

/-- Remark `rem:gapvalues` for the strip of Section 2, multiset convention: at most three distinct
gap values occur. -/
theorem rem_gapvalues_ncard_le_three_multiset (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (ω : ℝ)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω}) (he : Monotone (fun i => ptilde α β (e i))) :
    (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard ≤ 3 :=
  rem_gapvalues_ncard_le_three_multiset_levels α β h (-⌊ω * β⌋) ⌊ω * α⌋ (acceptedPoints α β ω)
    (mem_acceptedPoints_iff_levels α β hβ ω) e he

/-- Remark `rem:gapvalues` for the strip of Section 2, set convention: if three distinct gap values
occur, the largest is the sum of the other two: the values are `x`, `y` and `x + y` for two
different positive integers `x` and `y`. -/
theorem rem_gapvalues_three_values_set (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (ω : ℝ)
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' acceptedPoints α β ω)
    (h3 : (Set.range (fun i => s (i + 1) - s i)).ncard = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      Set.range (fun i => s (i + 1) - s i) = {x, y, x + y} :=
  rem_gapvalues_three_values_set_levels α β h (-⌊ω * β⌋) ⌊ω * α⌋ (acceptedPoints α β ω)
    (mem_acceptedPoints_iff_levels α β hβ ω) s hs hrange h3

/-- Remark `rem:gapvalues` for the strip of Section 2, multiset convention: if three distinct gap
values occur, the largest is the sum of the other two: the values are `x`, `y` and `x + y` for two
different positive integers `x` and `y`. -/
theorem rem_gapvalues_three_values_multiset (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (ω : ℝ)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω}) (he : Monotone (fun i => ptilde α β (e i)))
    (h3 : (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i)) = {x, y, x + y} :=
  rem_gapvalues_three_values_multiset_levels α β h (-⌊ω * β⌋) ⌊ω * α⌋ (acceptedPoints α β ω)
    (mem_acceptedPoints_iff_levels α β hβ ω) e he h3

/-- Remark `rem:gapvalues` for the strip of Section 2, set convention: fewer than three distinct gap
values occur exactly when a count `N − q.den` or `N − q'.den` vanishes or `γ = γ'`. -/
theorem rem_gapvalues_ncard_lt_three_iff_set (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (ω : ℝ) [NeZero (α ^ 2 + β ^ 2)] (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2)
    {q q' : ℚ} (hF : FareyConsecutive (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' acceptedPoints α β ω) :
    (Set.range (fun i => s (i + 1) - s i)).ncard < 3 ↔
      (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat - q.den = 0 ∨
      (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat - q'.den = 0 ∨
        fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q =
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := by
  rw [strip_levelNumber_eq] at hND hF ⊢
  exact rem_gapvalues_ncard_lt_three_iff_set_levels α β h (-⌊ω * β⌋) ⌊ω * α⌋ hND
    (acceptedPoints α β ω) (mem_acceptedPoints_iff_levels α β hβ ω) hF hq hq' s hs hrange

/-- Remark `rem:gapvalues` for the strip of Section 2, multiset convention: fewer than three
distinct gap values occur exactly when a count `N − q.den` or `N − q'.den` vanishes or `γ = γ'`. -/
theorem rem_gapvalues_ncard_lt_three_iff_multiset (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (ω : ℝ) [NeZero (α ^ 2 + β ^ 2)] (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2)
    {q q' : ℚ} (hF : FareyConsecutive (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω}) (he : Monotone (fun i => ptilde α β (e i))) :
    (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard < 3 ↔
      (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat - q.den = 0 ∨
      (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat - q'.den = 0 ∨
        fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q =
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := by
  rw [strip_levelNumber_eq] at hND hF ⊢
  exact rem_gapvalues_ncard_lt_three_iff_multiset_levels α β h (-⌊ω * β⌋) ⌊ω * α⌋ hND
    (acceptedPoints α β ω) (mem_acceptedPoints_iff_levels α β hβ ω) hF hq hq' e he

/-- Remark `rem:gapvalues` for the strip of Section 2, set convention: three distinct gap values
occur exactly when `q.den < N`, `q'.den < N` and `γ ≠ γ'`. -/
theorem rem_gapvalues_ncard_eq_three_iff_set (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (ω : ℝ) [NeZero (α ^ 2 + β ^ 2)] (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2)
    {q q' : ℚ} (hF : FareyConsecutive (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' acceptedPoints α β ω) :
    (Set.range (fun i => s (i + 1) - s i)).ncard = 3 ↔
      q.den < (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ∧ q'.den < (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ∧
        fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q ≠
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := by
  rw [strip_levelNumber_eq] at hND hF ⊢
  exact rem_gapvalues_ncard_eq_three_iff_set_levels α β h (-⌊ω * β⌋) ⌊ω * α⌋ hND
    (acceptedPoints α β ω) (mem_acceptedPoints_iff_levels α β hβ ω) hF hq hq' s hs hrange

/-- Remark `rem:gapvalues` for the strip of Section 2, multiset convention: three distinct gap
values occur exactly when `q.den < N`, `q'.den < N` and `γ ≠ γ'`. -/
theorem rem_gapvalues_ncard_eq_three_iff_multiset (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (ω : ℝ) [NeZero (α ^ 2 + β ^ 2)] (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2)
    {q q' : ℚ} (hF : FareyConsecutive (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω}) (he : Monotone (fun i => ptilde α β (e i))) :
    (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard = 3 ↔
      q.den < (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ∧ q'.den < (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ∧
        fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q ≠
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := by
  rw [strip_levelNumber_eq] at hND hF ⊢
  exact rem_gapvalues_ncard_eq_three_iff_multiset_levels α β h (-⌊ω * β⌋) ⌊ω * α⌋ hND
    (acceptedPoints α β ω) (mem_acceptedPoints_iff_levels α β hβ ω) hF hq hq' e he

/-- Remark `rem:gapvalues` for the shifted window of Section 7.2, with `N_t` in place of `N`, set
convention: the gap values that occur are `γ` (if `q.den < N`), `γ'` (if `q'.den < N`) and `γ + γ'`,
for the Farey neighbours `q < m / D < q'` of order `N`. -/
theorem rem_gapvalues_range_set_shifted (α β : ℕ) (h : Nat.Coprime α β)
    (ω t : ℝ) [NeZero (α ^ 2 + β ^ 2)] (hND : (levelCount α β ω t).toNat < α ^ 2 + β ^ 2)
    {q q' : ℚ} (hF : FareyConsecutive (levelCount α β ω t).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPointsShifted α β ω t) :
    Set.range (fun i => s (i + 1) - s i) =
      {x : ℤ |
        (x = fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q ∧
          q.den < (levelCount α β ω t).toNat) ∨
        (x = fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' ∧
          q'.den < (levelCount α β ω t).toNat) ∨
        x = fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q +
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q'} := by
  rw [levelCount_eq] at hND hF ⊢
  exact rem_gapvalues_range_set_levels α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋ hND
    (acceptedPointsShifted α β ω t) (mem_acceptedPointsShifted_iff_levels α β ω t) hF hq hq' s hs
    hrange

/-- Remark `rem:gapvalues` for the shifted window of Section 7.2, with `N_t` in place of `N`,
multiset convention: the gap values that occur are `γ` (if `q.den < N`), `γ'` (if `q'.den < N`) and
`γ + γ'`, for the Farey neighbours `q < m / D < q'` of order `N`. -/
theorem rem_gapvalues_range_multiset_shifted (α β : ℕ) (h : Nat.Coprime α β)
    (ω t : ℝ) [NeZero (α ^ 2 + β ^ 2)] (hND : (levelCount α β ω t).toNat < α ^ 2 + β ^ 2)
    {q q' : ℚ} (hF : FareyConsecutive (levelCount α β ω t).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t})
    (he : Monotone (fun i => ptilde α β (e i))) :
    Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i)) =
      {x : ℤ |
        (x = fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q ∧
          q.den < (levelCount α β ω t).toNat) ∨
        (x = fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' ∧
          q'.den < (levelCount α β ω t).toNat) ∨
        x = fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q +
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q'} := by
  rw [levelCount_eq] at hND hF ⊢
  exact rem_gapvalues_range_multiset_levels α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋ hND
    (acceptedPointsShifted α β ω t) (mem_acceptedPointsShifted_iff_levels α β ω t) hF hq hq' e he

/-- Remark `rem:gapvalues` for the shifted window of Section 7.2, with `N_t` in place of `N`, set
convention: at most three distinct gap values occur. -/
theorem rem_gapvalues_ncard_le_three_set_shifted (α β : ℕ) (h : Nat.Coprime α β)
    (ω t : ℝ)
    (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPointsShifted α β ω t) :
    (Set.range (fun i => s (i + 1) - s i)).ncard ≤ 3 :=
  rem_gapvalues_ncard_le_three_set_levels α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋
    (acceptedPointsShifted α β ω t) (mem_acceptedPointsShifted_iff_levels α β ω t) s hs hrange

/-- Remark `rem:gapvalues` for the shifted window of Section 7.2, with `N_t` in place of `N`,
multiset convention: at most three distinct gap values occur. -/
theorem rem_gapvalues_ncard_le_three_multiset_shifted (α β : ℕ) (h : Nat.Coprime α β)
    (ω t : ℝ)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t})
    (he : Monotone (fun i => ptilde α β (e i))) :
    (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard ≤ 3 :=
  rem_gapvalues_ncard_le_three_multiset_levels α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋
    (acceptedPointsShifted α β ω t) (mem_acceptedPointsShifted_iff_levels α β ω t) e he

/-- Remark `rem:gapvalues` for the shifted window of Section 7.2, with `N_t` in place of `N`, set
convention: if three distinct gap values occur, the largest is the sum of the other two: the values
are `x`, `y` and `x + y` for two different positive integers `x` and `y`. -/
theorem rem_gapvalues_three_values_set_shifted (α β : ℕ) (h : Nat.Coprime α β)
    (ω t : ℝ)
    (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPointsShifted α β ω t)
    (h3 : (Set.range (fun i => s (i + 1) - s i)).ncard = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      Set.range (fun i => s (i + 1) - s i) = {x, y, x + y} :=
  rem_gapvalues_three_values_set_levels α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋
    (acceptedPointsShifted α β ω t) (mem_acceptedPointsShifted_iff_levels α β ω t) s hs hrange h3

/-- Remark `rem:gapvalues` for the shifted window of Section 7.2, with `N_t` in place of `N`,
multiset convention: if three distinct gap values occur, the largest is the sum of the other two:
the values are `x`, `y` and `x + y` for two different positive integers `x` and `y`. -/
theorem rem_gapvalues_three_values_multiset_shifted (α β : ℕ) (h : Nat.Coprime α β)
    (ω t : ℝ)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t})
    (he : Monotone (fun i => ptilde α β (e i)))
    (h3 : (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i)) = {x, y, x + y} :=
  rem_gapvalues_three_values_multiset_levels α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋
    (acceptedPointsShifted α β ω t) (mem_acceptedPointsShifted_iff_levels α β ω t) e he h3

/-- Remark `rem:gapvalues` for the shifted window of Section 7.2, with `N_t` in place of `N`, set
convention: fewer than three distinct gap values occur exactly when a count `N − q.den` or
`N − q'.den` vanishes or `γ = γ'`. -/
theorem rem_gapvalues_ncard_lt_three_iff_set_shifted (α β : ℕ) (h : Nat.Coprime α β)
    (ω t : ℝ) [NeZero (α ^ 2 + β ^ 2)] (hND : (levelCount α β ω t).toNat < α ^ 2 + β ^ 2)
    {q q' : ℚ} (hF : FareyConsecutive (levelCount α β ω t).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPointsShifted α β ω t) :
    (Set.range (fun i => s (i + 1) - s i)).ncard < 3 ↔
      (levelCount α β ω t).toNat - q.den = 0 ∨ (levelCount α β ω t).toNat - q'.den = 0 ∨
        fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q =
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := by
  rw [levelCount_eq] at hND hF ⊢
  exact rem_gapvalues_ncard_lt_three_iff_set_levels α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋ hND
    (acceptedPointsShifted α β ω t) (mem_acceptedPointsShifted_iff_levels α β ω t) hF hq hq' s hs
    hrange

/-- Remark `rem:gapvalues` for the shifted window of Section 7.2, with `N_t` in place of `N`,
multiset convention: fewer than three distinct gap values occur exactly when a count `N − q.den` or
`N − q'.den` vanishes or `γ = γ'`. -/
theorem rem_gapvalues_ncard_lt_three_iff_multiset_shifted (α β : ℕ) (h : Nat.Coprime α β)
    (ω t : ℝ) [NeZero (α ^ 2 + β ^ 2)] (hND : (levelCount α β ω t).toNat < α ^ 2 + β ^ 2)
    {q q' : ℚ} (hF : FareyConsecutive (levelCount α β ω t).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t})
    (he : Monotone (fun i => ptilde α β (e i))) :
    (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard < 3 ↔
      (levelCount α β ω t).toNat - q.den = 0 ∨ (levelCount α β ω t).toNat - q'.den = 0 ∨
        fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q =
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := by
  rw [levelCount_eq] at hND hF ⊢
  exact rem_gapvalues_ncard_lt_three_iff_multiset_levels α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋ hND
    (acceptedPointsShifted α β ω t) (mem_acceptedPointsShifted_iff_levels α β ω t) hF hq hq' e he

/-- Remark `rem:gapvalues` for the shifted window of Section 7.2, with `N_t` in place of `N`, set
convention: three distinct gap values occur exactly when `q.den < N`, `q'.den < N` and `γ ≠ γ'`. -/
theorem rem_gapvalues_ncard_eq_three_iff_set_shifted (α β : ℕ) (h : Nat.Coprime α β)
    (ω t : ℝ) [NeZero (α ^ 2 + β ^ 2)] (hND : (levelCount α β ω t).toNat < α ^ 2 + β ^ 2)
    {q q' : ℚ} (hF : FareyConsecutive (levelCount α β ω t).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPointsShifted α β ω t) :
    (Set.range (fun i => s (i + 1) - s i)).ncard = 3 ↔
      q.den < (levelCount α β ω t).toNat ∧ q'.den < (levelCount α β ω t).toNat ∧
        fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q ≠
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := by
  rw [levelCount_eq] at hND hF ⊢
  exact rem_gapvalues_ncard_eq_three_iff_set_levels α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋ hND
    (acceptedPointsShifted α β ω t) (mem_acceptedPointsShifted_iff_levels α β ω t) hF hq hq' s hs
    hrange

/-- Remark `rem:gapvalues` for the shifted window of Section 7.2, with `N_t` in place of `N`,
multiset convention: three distinct gap values occur exactly when `q.den < N`, `q'.den < N` and
`γ ≠ γ'`. -/
theorem rem_gapvalues_ncard_eq_three_iff_multiset_shifted (α β : ℕ) (h : Nat.Coprime α β)
    (ω t : ℝ) [NeZero (α ^ 2 + β ^ 2)] (hND : (levelCount α β ω t).toNat < α ^ 2 + β ^ 2)
    {q q' : ℚ} (hF : FareyConsecutive (levelCount α β ω t).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t})
    (he : Monotone (fun i => ptilde α β (e i))) :
    (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard = 3 ↔
      q.den < (levelCount α β ω t).toNat ∧ q'.den < (levelCount α β ω t).toNat ∧
        fareyGamma (mRep α β h) (α ^ 2 + β ^ 2) q ≠
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := by
  rw [levelCount_eq] at hND hF ⊢
  exact rem_gapvalues_ncard_eq_three_iff_multiset_levels α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋ hND
    (acceptedPointsShifted α β ω t) (mem_acceptedPointsShifted_iff_levels α β ω t) hF hq hq' e he

end GapStrip

end CutAndProject
