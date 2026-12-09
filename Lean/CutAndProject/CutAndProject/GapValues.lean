import CutAndProject.Farey
import CutAndProject.Shifted

/-!
# Gap values and their frequencies (Corollary `cor:gapvalues`)

Section 7.3 of the paper determines the values of the gaps, measured in the
`p̃`-coordinate, and how often each value occurs in a block of `N` consecutive
gaps.  As in `Window.lean`, the window is arbitrary: a modulus `D`, a
multiplier `u ∈ (ℤ/D)ˣ`, a first level `r0` and a number `N` of consecutive
levels.  The number `m` of the paper is the representative `(u : ZMod D).val`
of the multiplier in `{0, …, D − 1}`.

For `N < D` the fraction `m / D` lies strictly between two consecutive terms
`a/b < a'/b'` of the Farey sequence of order `N` (`Farey.lean`), and the gaps
take the values `γ = bm − aD`, `γ' = a'D − b'm` and `γ + γ'`.  For `N ≥ D`
the gaps are `0` and `1`.  As in `Farey.lean`, a rational `q` is read as the
fraction `a/b` with `a = q.num` and `b = q.den`.

## Definitions, the arithmetic of `γ` and `γ'`, and Part (b)

* `gapBlock` -- the multiset of the `N` consecutive gaps of a sequence that
  start at a given index.
* `fareyGamma`, `fareyGamma'`, `gapBlockLt` -- the numbers `γ`, `γ'` and the
  block of gaps that Corollary `cor:gapvalues` (a) predicts: `N − b` gaps `γ`,
  `N − b'` gaps `γ'` and `b + b' − N` gaps `γ + γ'`.
* `fareyGamma_pos`, `fareyGamma'_pos` -- `γ` and `γ'` are positive.
* `farey_gamma_sum`, `farey_gamma_m` -- equation `eq:gammasum`,
  `b'γ + bγ' = D`, and `m = a'γ + aγ'` (Remark `rem:gapvalues`); both follow
  from `a'b − ab' = 1` (equation `eq:farey`).
* `card_gapBlockLt` -- the three counts of `gapBlockLt` add up to `N`.
* `fareyGamma_eq_one_of_eq`, `fareyGamma_eq_iff` -- Remark `rem:gapvalues`:
  `γ = γ'` happens exactly when `D = b + b'`, and then `γ = γ' = 1`.
* `gapBlockLt_of_gamma_eq` -- Corollary `cor:gapvalues` (a), last sentence: if
  `γ = γ'`, the block consists of `2N − b − b'` gaps `γ` and `b + b' − N` gaps
  `2γ`.
* `exists_farey_of_unit` -- Corollary `cor:gapvalues` (a), first sentence: for
  `0 < N < D` the two Farey neighbours of `m / D` exist.
* `window_gap_values_ge`, `window_set_gap_eq_one` -- Corollary
  `cor:gapvalues` (b) for an arbitrary window: for `N ≥ D` every block of `N`
  consecutive multiset gaps consists of `D` ones and `N − D` zeros, and every
  set-valued gap equals `1`.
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

lemma fareyGamma_pos {m D : ℕ} (hD : 0 < D) {q : ℚ} (hq : q < (m : ℚ) / D) :
    0 < fareyGamma m D q := by
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hb : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hfrac : (q.num : ℚ) / q.den < (m : ℚ) / D := by rwa [q.num_div_den]
  rw [div_lt_div_iff₀ hb hD'] at hfrac
  have hint : q.num * (D : ℤ) < (m : ℤ) * q.den := by exact_mod_cast hfrac
  unfold fareyGamma
  linarith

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
theorem farey_gamma_sum {N m D : ℕ} {q q' : ℚ} (hF : FareyConsecutive N q q') :
    (q'.den : ℤ) * fareyGamma m D q + (q.den : ℤ) * fareyGamma' m D q' = D := by
  unfold fareyGamma fareyGamma'
  linear_combination (D : ℤ) * hF.det_eq_one

/-- Remark `rem:gapvalues`: `m = a'γ + aγ'`. -/
theorem farey_gamma_m {N m D : ℕ} {q q' : ℚ} (hF : FareyConsecutive N q q') :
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

/-- Remark `rem:gapvalues`: if `γ = γ'`, then `γ = γ' = 1`. -/
theorem fareyGamma_eq_one_of_eq {N m D : ℕ} (hmD : Nat.Coprime m D) {q q' : ℚ}
    (hF : FareyConsecutive N q q') (hq : q < (m : ℚ) / D) (hq' : (m : ℚ) / D < q')
    (heq : fareyGamma m D q = fareyGamma' m D q') : fareyGamma m D q = 1 := by
  -- `D > 0`, since the Farey fraction `q ≥ 0` lies strictly below `m / D`
  have hD : 0 < D := by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · rw [Nat.cast_zero, div_zero] at hq
      exact absurd hq (not_lt.2 hF.1.1)
    · exact hD
  -- the common value divides `m = a'γ + aγ'` and `D = b'γ + bγ'`, hence `gcd(m, D) = 1`
  have hm := farey_gamma_m (m := m) (D := D) hF
  have hsum := farey_gamma_sum (m := m) (D := D) hF
  rw [← heq] at hm hsum
  have hdvdm : fareyGamma m D q ∣ (m : ℤ) := ⟨q'.num + q.num, by linear_combination -hm⟩
  have hdvdD : fareyGamma m D q ∣ (D : ℤ) := ⟨q'.den + q.den, by linear_combination -hsum⟩
  have hgcd : Int.gcd (m : ℤ) (D : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hmD
  have hone : fareyGamma m D q ∣ 1 := by
    have h := Int.dvd_coe_gcd hdvdm hdvdD
    rwa [hgcd] at h
  exact Int.eq_one_of_dvd_one (fareyGamma_pos hD hq).le hone

/-- Remark `rem:gapvalues`: `γ = γ'` exactly when `D = b + b'`. -/
theorem fareyGamma_eq_iff {N m D : ℕ} (hmD : Nat.Coprime m D) {q q' : ℚ}
    (hF : FareyConsecutive N q q') (hq : q < (m : ℚ) / D) (hq' : (m : ℚ) / D < q') :
    fareyGamma m D q = fareyGamma' m D q' ↔ D = q.den + q'.den := by
  have hsum := farey_gamma_sum (m := m) (D := D) hF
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
    rcases Nat.eq_zero_or_pos (u : ZMod D).val with h0 | h
    · rw [h0, Nat.coprime_zero_left] at hcop
      omega
    · exact h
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
  -- the `N` gaps of a block sum to `s (i + N) − s i = D`
  have hsumD : (gapBlock s i N).sum = D := by
    have htel := Finset.sum_range_sub (fun k : ℕ => s (i + k)) N
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at htel
    have hblock : (gapBlock s i N).sum =
        ∑ k ∈ Finset.range N, (s (i + k + 1) - s (i + k)) := rfl
    rw [hblock, htel, hs.add_N]
    ring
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
  have hsurj : Function.Surjective s := by
    intro p
    have hp : p ∈ Set.range s := by
      rw [hs.range_eq]
      exact one_le_count_hits_unit D u r0 N hDN _
    exact hp
  rw [strictMono_surjective_int s hs.strictMono hsurj (i + 1),
    strictMono_surjective_int s hs.strictMono hsurj i]
  ring

end GapDefs

end CutAndProject
