import CutAndProject.Periods

/-!
# The model sequence and the period theorems of a window

`Strip.lean` treats the window of the strip itself, the levels
`r = −⌊ωβ⌋, …, ⌊ωα⌋`.  This file fixes an arbitrary window instead: a modulus
`D`, a multiplier `u ∈ (ℤ/D)ˣ`, a first level `r0` and a number `N` of
consecutive levels.  In the projected multiset of such a window the integer `p`
has multiplicity `count_hits_unit D u r0 N p`.

* `IsWindowEnum`, `IsWindowSetEnum` -- a sequence `s : ℤ → ℤ` enumerates the
  projected multiset of the window in nondecreasing order, respectively the
  projected set in increasing order.
* `residueList`, `windowV`, `windowSeq` -- the nondecreasing list
  `v_0 ≤ … ≤ v_{N−1}` of the residues `u · (r0 + i)` and the model sequence
  `p̃_s^{(kN + j)} = kD + v_j` from the proof of Proposition
  `prop:generic_period`.
* `residueList_length`, `windowV_lt`, `windowV_le_windowV`, `windowSeq_mul_add` --
  the list has `N` entries, the values `v_j` lie below `D` and are
  nondecreasing, and the model sequence takes the value `kD + v_j` at the index
  `kN + j`, `0 ≤ j < N`.
* `blockSeq_add_N` -- a block sequence (`Strip.lean`) advances by `D` after `N`
  steps.
* `isWindowEnum_windowSeq` -- the model sequence is an enumeration of the
  window.  Hence a statement about every enumeration of a window with at least
  one level is not vacuous.
* `IsWindowEnum.N_pos`, `IsWindowSetEnum.N_pos` -- a window without levels has
  no enumeration.
* `IsWindowEnum.exists_shift_eq_windowSeq`, `IsWindowEnum.add_N`,
  `IsWindowEnum.periodic_gap` -- proof of Proposition `prop:generic_period`:
  every enumeration is the model sequence up to a translation of the index; it
  satisfies `p̃_s^{(i+N)} = p̃_s^{(i)} + D`; hence `N` is a period of its gap
  sequence, whether `D` divides `N` or not.
* `exists_equiv_of_fibre_ncard` -- a type whose fibres over `ℤ` are finite and
  as large as the fibres of a sequence `t` can be enumerated along `t`
  (Section 2.4 of the paper).

The second part proves both period theorems for every enumeration of such a
window.

* `cyclic_interval_left_end`, `eq_left_end_of_pred_not_mem` -- proof of Lemma
  `lem:cyclic_interval_stabilizer`: for `0 < s < D` the left end `x₀` of the
  cyclic interval `H` lies in `H` and its predecessor does not; and an element
  of `H` whose predecessor is not in `H` is `x₀`.
* `eq_zero_of_count_hits_unit_invariant` -- if `D ∤ N`, the multiplicity
  function is invariant under no nonzero translation (the heavy residues form
  a cyclic interval, Lemma `lem:cyclic_interval_stabilizer`).
* `IsWindowEnum.sigma_of_period` -- a period `L` of the gap sequence
  translates the multiset by some `σ` with `σ N = L D` (the minimality part of
  the proof of Proposition `prop:generic_period`).
* `IsWindowEnum.exists_shift_eq_ediv`, `IsWindowEnum.exists_shift_gap_eq_ite` --
  if `D ∣ N`, the enumeration lists every integer `N / D` times, so its gap
  sequence is `0, …, 0, 1` with `N / D − 1` zeros, repeated (proof of Theorem
  `thm:degenerate`).
* `window_main_theorem` -- Theorem `thm:main` for an arbitrary window: the gap
  sequence has minimal period `N / D` if `D ∣ N` (Theorem `thm:degenerate`),
  and `N` otherwise (Proposition `prop:generic_period`).
* `IsWindowSetEnum.isWindowEnum`, `IsWindowEnum.isWindowSetEnum` -- below `D`
  levels the set enumerations are the multiset enumerations (case `N < D` in
  the proof of Theorem `thm:setperiod`).
* `IsWindowSetEnum.surjective_of_le` -- with at least `D` levels a set
  enumeration takes every integer (case `N ≥ D` in that proof).
* `window_set_main_theorem` -- Theorem `thm:setperiod` for an arbitrary
  window: the set-valued gap sequence has minimal period `N` if `N < D`, and
  `1` otherwise.
* `exists_isWindowSetEnum` -- a window with at least one level has a set
  enumeration, so `window_set_main_theorem` is not vacuous.
-/

namespace CutAndProject

section WindowModel

/-! ### The model sequence of a window -/

/-- A block sequence advances by `D` after `N` steps. -/
lemma blockSeq_add_N (N D : ℕ) (V : ℕ → ℕ) (hN : 0 < N) (i : ℤ) :
    blockSeq N D V (i + N) = blockSeq N D V i + D := by
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hdiv : (i + (N : ℤ)) / (N : ℤ) = i / (N : ℤ) + 1 := by
    have h := Int.add_mul_ediv_right i 1 hNz
    rwa [one_mul] at h
  unfold blockSeq
  rw [Int.add_emod_right, hdiv]
  ring

/-- `s` enumerates, in nondecreasing order, the multiset on `ℤ` in which the integer `p` has
multiplicity `count_hits_unit D u r0 N p`: the projected multiset of a window of `N`
consecutive levels starting at `r0`, for the multiplier `u`. -/
structure IsWindowEnum (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (s : ℤ → ℤ) : Prop where
  mono : Monotone s
  fibre_finite : ∀ p : ℤ, {i | s i = p}.Finite
  fibre_ncard : ∀ p : ℤ, {i | s i = p}.ncard = count_hits_unit D u r0 N (p : ZMod D)

/-- `s` enumerates, in increasing order, the set of integers whose residue is hit by a window
of `N` consecutive levels starting at `r0`, for the multiplier `u`. -/
structure IsWindowSetEnum (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (s : ℤ → ℤ) : Prop where
  strictMono : StrictMono s
  range_eq : Set.range s = {p : ℤ | 1 ≤ count_hits_unit D u r0 N (p : ZMod D)}

/-- The residues `u · (r0 + i)`, `i < N`, as natural numbers below `D`, in nondecreasing
order (the list `v_0 ≤ … ≤ v_{N−1}` in the proof of Proposition `prop:generic_period`). -/
def residueList (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) : List ℕ :=
  ((Multiset.range N).map
    (fun i : ℕ => ((u : ZMod D) * ((r0 : ZMod D) + (i : ZMod D))).val)).sort (· ≤ ·)

/-- The value at position `k` of one block of the model sequence. -/
def windowV (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (k : ℕ) : ℕ :=
  (residueList D u r0 N).getD k 0

/-- The model sequence of a window: `p̃_s^{(kN + j)} = kD + v_j`. -/
def windowSeq (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) : ℤ → ℤ :=
  blockSeq N D (windowV D u r0 N)

/-- The residue list has one entry for every level of the window. -/
lemma residueList_length (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) :
    (residueList D u r0 N).length = N := by
  unfold residueList
  rw [Multiset.length_sort, Multiset.card_map, Multiset.card_range]

/-- The entries of the residue list are residues: they lie below `D`. -/
private lemma residueList_lt (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) {v : ℕ}
    (hv : v ∈ residueList D u r0 N) : v < D := by
  unfold residueList at hv
  rw [Multiset.mem_sort, Multiset.mem_map] at hv
  obtain ⟨i, -, rfl⟩ := hv
  exact ZMod.val_lt _

/-- The residue `v` occurs in the residue list once for every level `r0 + i` of the window
with `u · (r0 + i) = v`. -/
private lemma residueList_count (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (v : ℕ) :
    (residueList D u r0 N).count v =
      ((Finset.range N).filter
        (fun i : ℕ => ((u : ZMod D) * ((r0 : ZMod D) + (i : ZMod D))).val = v)).card := by
  unfold residueList
  rw [← Multiset.coe_count, Multiset.sort_eq, Multiset.count_map, Finset.card_def,
    Finset.filter_val, Finset.range_val]
  exact congrArg _ (Multiset.filter_congr fun _ _ => eq_comm)

/-- The values of one block lie below `D`. -/
lemma windowV_lt (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (k : ℕ) (hk : k < N) :
    windowV D u r0 N k < D := by
  have hk' : k < (residueList D u r0 N).length := by rwa [residueList_length]
  unfold windowV
  rw [List.getD_eq_getElem _ _ hk']
  exact residueList_lt D u r0 N (List.getElem_mem hk')

/-- The values of one block are nondecreasing: `v_0 ≤ … ≤ v_{N−1}`. -/
lemma windowV_le_windowV (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (k k' : ℕ)
    (hkk' : k ≤ k') (hk' : k' < N) : windowV D u r0 N k ≤ windowV D u r0 N k' := by
  rcases hkk'.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hl' : k' < (residueList D u r0 N).length := by rwa [residueList_length]
    have hl : k < (residueList D u r0 N).length := hlt.trans hl'
    have hsorted : (residueList D u r0 N).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    unfold windowV
    rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hl']
    exact List.pairwise_iff_getElem.mp hsorted k k' hl hl' hlt

/-- The model sequence in the notation of the paper: `p̃_s^{(kN + j)} = kD + v_j` for
`0 ≤ j < N`. -/
lemma windowSeq_mul_add (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (k : ℤ) (j : ℕ)
    (hj : j < N) :
    windowSeq D u r0 N (k * (N : ℤ) + (j : ℤ)) = k * (D : ℤ) + (windowV D u r0 N j : ℤ) := by
  have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
  have hjN : (j : ℤ) < (N : ℤ) := by exact_mod_cast hj
  have hmod : (k * (N : ℤ) + (j : ℤ)) % (N : ℤ) = (j : ℤ) := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hj0 hjN]
  have hdiv : (k * (N : ℤ) + (j : ℤ)) / (N : ℤ) = k := by
    rw [add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hj0 hjN,
      zero_add]
  unfold windowSeq blockSeq
  rw [hmod, hdiv, Int.toNat_natCast]
  ring

/-- The number of positions of a list that carry the value `v` is the multiplicity of `v` in
the list. -/
private lemma card_filter_getD_eq_count (l : List ℕ) (v : ℕ) :
    ((Finset.range l.length).filter (fun k => l.getD k 0 = v)).card = l.count v := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    have hinit : (Finset.range l.length).filter (fun k => (l ++ [a]).getD k 0 = v) =
        (Finset.range l.length).filter (fun k => l.getD k 0 = v) := by
      apply Finset.filter_congr
      intro k hk
      rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hk)]
    have hlast : (l ++ [a]).getD l.length 0 = a := by
      rw [List.getD_append_right _ _ _ _ le_rfl]
      simp
    rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert,
      hlast, List.count_append, List.count_singleton]
    by_cases h : a = v
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), hinit, ih]
      simp [h]
    · rw [if_neg h, hinit, ih]
      simp [h]

/-- A residue has the representative `p % D` exactly when it is the residue of `p`. -/
private lemma val_eq_toNat_emod_iff (D : ℕ) [NeZero D] (x : ZMod D) (p : ℤ) :
    x.val = (p % (D : ℤ)).toNat ↔ x = (p : ZMod D) := by
  have hD : (0 : ℤ) < (D : ℤ) := by exact_mod_cast NeZero.pos D
  have hp0 := Int.emod_nonneg p hD.ne'
  have hp1 := Int.emod_lt_of_pos p hD
  have hcast : (((p % (D : ℤ)).toNat : ℕ) : ZMod D) = (p : ZMod D) := by
    rw [← ZMod.intCast_mod p D, ← Int.cast_natCast, Int.toNat_of_nonneg hp0]
  have hval : (p : ZMod D).val = (p % (D : ℤ)).toNat := by
    rw [← hcast, ZMod.val_cast_of_lt (by omega)]
  rw [← hval]
  exact (ZMod.val_injective D).eq_iff

/-- The number of positions of one block that carry the residue of `p` is the number of
levels of the window that hit this residue. -/
private lemma card_filter_windowV (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (p : ℤ) :
    ((Finset.range N).filter (fun k => windowV D u r0 N k = (p % (D : ℤ)).toNat)).card =
      count_hits_unit D u r0 N (p : ZMod D) := by
  have hcount := card_filter_getD_eq_count (residueList D u r0 N) (p % (D : ℤ)).toNat
  rw [residueList_length] at hcount
  unfold windowV count_hits_unit
  rw [hcount, residueList_count]
  simp only [val_eq_toNat_emod_iff]

/-- The model sequence is an enumeration of the window. -/
theorem isWindowEnum_windowSeq (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (hN : 0 < N) :
    IsWindowEnum D u r0 N (windowSeq D u r0 N) := by
  -- the model sequence is a block sequence; its block is sorted, with values below `D`
  have hlt := windowV_lt D u r0 N
  refine ⟨blockSeq_monotone N D _ hN (windowV_le_windowV D u r0 N) hlt,
    blockSeq_fibre_finite N D _ hN hlt, fun p => ?_⟩
  unfold windowSeq
  rw [blockSeq_fibre_ncard N D _ hN hlt p, card_filter_windowV]

/-- A window that has an enumeration has at least one level. -/
lemma IsWindowEnum.N_pos {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowEnum D u r0 N s) : 0 < N := by
  -- for `N = 0` the fibre of `s 0` is empty, but it contains the index `0`
  apply Nat.pos_of_ne_zero
  rintro rfl
  have hcard := hs.fibre_ncard (s 0)
  have hzero : count_hits_unit D u r0 0 ((s 0 : ℤ) : ZMod D) = 0 := by
    simp [count_hits_unit]
  rw [hzero, Set.ncard_eq_zero (hs.fibre_finite (s 0))] at hcard
  have hmem : (0 : ℤ) ∈ {i : ℤ | s i = s 0} := rfl
  rw [hcard] at hmem
  exact hmem

/-- A window that has a set enumeration has at least one level. -/
lemma IsWindowSetEnum.N_pos {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowSetEnum D u r0 N s) : 0 < N := by
  -- for `N = 0` no residue is hit, but `s 0` lies in the range of `s`
  apply Nat.pos_of_ne_zero
  rintro rfl
  have hmem : s 0 ∈ Set.range s := ⟨0, rfl⟩
  rw [hs.range_eq] at hmem
  simp [count_hits_unit] at hmem

/-- Proof of Proposition `prop:generic_period`: after a translation of the index, every
enumeration of the window is the model sequence `p̃_s^{(kN + j)} = kD + v_j`
(`windowSeq_mul_add`). -/
theorem IsWindowEnum.exists_shift_eq_windowSeq {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowEnum D u r0 N s) :
    ∃ c : ℤ, ∀ i, s i = windowSeq D u r0 N (i + c) := by
  have hmodel := isWindowEnum_windowSeq D u r0 N hs.N_pos
  exact exists_shift_of_monotone hs.mono hmodel.mono hs.fibre_finite
    hmodel.fibre_finite fun p => (hs.fibre_ncard p).trans (hmodel.fibre_ncard p).symm

/-- `p̃_s^{(i+N)} = p̃_s^{(i)} + D` (proof of Proposition `prop:generic_period`). -/
theorem IsWindowEnum.add_N {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowEnum D u r0 N s) (i : ℤ) : s (i + N) = s i + D := by
  -- `s` is the model sequence up to a shift of the index
  have hN := hs.N_pos
  have hmodel := isWindowEnum_windowSeq D u r0 N hN
  obtain ⟨k, hk⟩ := exists_shift_of_monotone hs.mono hmodel.mono hs.fibre_finite
    hmodel.fibre_finite fun p => (hs.fibre_ncard p).trans (hmodel.fibre_ncard p).symm
  rw [hk (i + N), hk i, add_right_comm]
  exact blockSeq_add_N N D _ hN (i + k)

/-- Proof of Proposition `prop:generic_period`: `N` is a period of the gap sequence of every
enumeration of the window, whether `D` divides `N` or not. -/
theorem IsWindowEnum.periodic_gap {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowEnum D u r0 N s) :
    0 < N ∧ Function.Periodic (fun i => s (i + 1) - s i) (N : ℤ) := by
  refine ⟨hs.N_pos, fun i => ?_⟩
  change s (i + N + 1) - s (i + N) = s (i + 1) - s i
  rw [add_right_comm, hs.add_N, hs.add_N]
  ring

/-- A type whose fibres over `ℤ` are finite and have the cardinalities of the fibres of the
sequence `t` can be enumerated along `t` (Section 2.4: "it therefore admits a nondecreasing
enumeration indexed by `ℤ`"). -/
theorem exists_equiv_of_fibre_ncard {X : Type*} (f : X → ℤ) (t : ℤ → ℤ)
    (hfin : ∀ p, {x | f x = p}.Finite) (htfin : ∀ p, {i | t i = p}.Finite)
    (hcard : ∀ p, {x | f x = p}.ncard = {i | t i = p}.ncard) :
    ∃ e : ℤ ≃ X, ∀ i, f (e i) = t i := by
  -- the fibres of `t` and of `f` over `p` have the same finite size, so they are equivalent
  have hne : ∀ p : ℤ, Nonempty ({i : ℤ // t i = p} ≃ {x : X // f x = p}) := by
    intro p
    haveI : Finite {i : ℤ // t i = p} := (htfin p).to_subtype
    haveI : Finite {x : X // f x = p} := (hfin p).to_subtype
    rw [← Finite.card_eq]
    change Nat.card ↥{i : ℤ | t i = p} = Nat.card ↥{x : X | f x = p}
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hcard p]
  -- glue the equivalences of the fibres
  let e : ℤ ≃ X :=
    (Equiv.sigmaFiberEquiv t).symm.trans
      ((Equiv.sigmaCongrRight fun p => (hne p).some).trans (Equiv.sigmaFiberEquiv f))
  exact ⟨e, fun i => ((hne (t i)).some ⟨i, rfl⟩).2⟩

end WindowModel

section WindowPeriod

/-! ### The period theorems for an arbitrary window -/

/-- Proof of Lemma `lem:cyclic_interval_stabilizer`: for `0 < s < D`, the left end `x₀` of the
cyclic interval `H = {x₀, x₀ + 1, …, x₀ + s − 1}` lies in `H`, and its predecessor `x₀ − 1`
does not. -/
lemma cyclic_interval_left_end (D s : ℕ) [NeZero D] (x0 : ZMod D) (h_s_pos : 0 < s)
    (h_s_lt : s < D) : x0 ∈ cyclic_interval D s x0 ∧ x0 - 1 ∉ cyclic_interval D s x0 := by
  constructor
  · rw [cyclic_interval_mem]
    exact ⟨0, h_s_pos, by rw [Nat.cast_zero, add_zero]⟩
  · intro hmem
    rw [cyclic_interval_mem] at hmem
    obtain ⟨i, hi, heq⟩ := hmem
    -- `x₀ − 1 = x₀ + i` gives `i + 1 ≡ 0 (mod D)` with `0 < i + 1 ≤ s < D`
    have h1 : ((i + 1 : ℕ) : ZMod D) = 0 := by
      push_cast
      linear_combination -heq
    have h2 : D ∣ i + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have := Nat.le_of_dvd (Nat.succ_pos i) h2
    omega

/-- Proof of Lemma `lem:cyclic_interval_stabilizer`: an element of the cyclic interval `H`
whose predecessor is not in `H` is the left end `x₀`.  With `cyclic_interval_left_end`: for
`0 < s < D`, the left end is the only element of `H` whose predecessor is not in `H`. -/
lemma eq_left_end_of_pred_not_mem (D s : ℕ) [NeZero D] (x0 y : ZMod D)
    (hy : y ∈ cyclic_interval D s x0) (hy' : y - 1 ∉ cyclic_interval D s x0) : y = x0 := by
  rw [cyclic_interval_mem] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [Nat.cast_zero, add_zero]
  · exfalso
    apply hy'
    rw [cyclic_interval_mem]
    refine ⟨i - 1, by omega, ?_⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
    ring

/-- If `D ∤ N`, the multiplicity function is invariant under no nonzero translation
(heavy set = cyclic interval, Lemma `lem:cyclic_interval_stabilizer`). -/
lemma eq_zero_of_count_hits_unit_invariant (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ)
    (hdvd : ¬ D ∣ N) (σ : ZMod D)
    (hinv : ∀ x : ZMod D, count_hits_unit D u r0 N (x + σ) = count_hits_unit D u r0 N x) :
    σ = 0 := by
  have hr0 : 0 < N % D := Nat.pos_of_ne_zero fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
  have hr1 : N % D < D := Nat.mod_lt N (NeZero.pos D)
  have hheavy := heavy_set_unit_is_cyclic_interval D u r0 N
  -- the cyclic interval of the heavy residues is invariant under `τ = u⁻¹ σ`
  have hτ : ((u⁻¹ : (ZMod D)ˣ) : ZMod D) * σ = 0 := by
    apply cyclic_interval_stabilizer_trivial D (N % D) ((r0 + N / D * D : ℕ) : ZMod D) _ hr0 hr1
    intro y
    have h1 := hheavy ((u : ZMod D) * y)
    have h2 := hheavy ((u : ZMod D) * y + σ)
    rw [← mul_assoc, Units.inv_mul, one_mul] at h1
    rw [hinv, mul_add, ← mul_assoc, Units.inv_mul, one_mul] at h2
    exact h1.symm.trans h2
  have h := congrArg (fun z : ZMod D => (u : ZMod D) * z) hτ
  simpa only [← mul_assoc, Units.mul_inv, one_mul, mul_zero] using h

/-- A sequence that advances by `c` after `a` steps advances by `n c` after `n a` steps. -/
private lemma add_mul_of_add {f : ℤ → ℤ} {a c : ℤ} (h : ∀ i, f (i + a) = f i + c) (n : ℕ)
    (i : ℤ) : f (i + (n : ℤ) * a) = f i + (n : ℤ) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : i + ((n + 1 : ℕ) : ℤ) * a = i + (n : ℤ) * a + a := by
      push_cast
      ring
    rw [e, h, ih]
    push_cast
    ring

/-- A period `L` of the gap sequence translates the enumerated multiset by some `σ` with
`σ N = L D`, and the multiplicity function is invariant under `σ`. -/
theorem IsWindowEnum.sigma_of_period {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowEnum D u r0 N s) (L : ℕ)
    (hL : Function.Periodic (fun i => s (i + 1) - s i) (L : ℤ)) :
    ∃ σ : ℕ, σ * N = L * D ∧
      ∀ x : ZMod D, count_hits_unit D u r0 N (x + (σ : ZMod D)) = count_hits_unit D u r0 N x := by
  -- `c = s L − s 0 ≥ 0`, and `i ↦ s (i + L) − s i` is constant because its increments vanish
  set c : ℤ := s L - s 0 with hc
  have hc0 : 0 ≤ c := sub_nonneg.mpr (hs.mono (Int.natCast_nonneg L))
  have hgap : ∀ j : ℤ, s (j + L + 1) - s (j + L) = s (j + 1) - s j := hL
  have hstep : ∀ i : ℤ, s (i + L) = s i + c := by
    intro i
    induction i using Int.induction_on with
    | zero =>
      rw [zero_add]
      linarith
    | succ n ih =>
      have h := hgap n
      rw [add_right_comm]
      linarith
    | pred n ih =>
      have h := hgap (-(n : ℤ) - 1)
      have e : -(n : ℤ) - 1 + L + 1 = -(n : ℤ) + L := by ring
      rw [e, sub_add_cancel] at h
      linarith
  -- after `L N` steps the sequence has advanced by `N c` and by `L D`
  have h1 := add_mul_of_add hstep N 0
  have h2 := add_mul_of_add hs.add_N L 0
  have e : (0 : ℤ) + (N : ℤ) * (L : ℤ) = 0 + (L : ℤ) * (N : ℤ) := by ring
  rw [e, h2] at h1
  have hσ : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg hc0
  refine ⟨c.toNat, ?_, fun x => ?_⟩
  · have h : ((c.toNat * N : ℕ) : ℤ) = ((L * D : ℕ) : ℤ) := by
      push_cast
      rw [hσ]
      linarith
    exact_mod_cast h
  · -- the fibre over `p + c` is the fibre over `p`, shifted by `L`
    obtain ⟨p, rfl⟩ : ∃ p : ℤ, (p : ZMod D) = x := ⟨x.cast, ZMod.intCast_zmod_cast x⟩
    have hcast : (p : ZMod D) + ((c.toNat : ℕ) : ZMod D) = ((p + c : ℤ) : ZMod D) := by
      rw [Int.cast_add, ← Int.cast_natCast, hσ]
    have himage : {i : ℤ | s i = p + c} = (fun i : ℤ => i + (L : ℤ)) '' {i : ℤ | s i = p} := by
      ext i
      simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · intro h
        refine ⟨i - L, ?_, sub_add_cancel i _⟩
        have h' := hstep (i - L)
        rw [sub_add_cancel] at h'
        linarith
      · rintro ⟨j, hj, rfl⟩
        rw [hstep, hj]
    rw [hcast, ← hs.fibre_ncard, ← hs.fibre_ncard, himage,
      Set.ncard_image_of_injective _ (add_left_injective _)]

/-- In the degenerate case `D ∣ N` the quotient `N / D` is positive. -/
private lemma IsWindowEnum.div_pos {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowEnum D u r0 N s) (hdvd : D ∣ N) : 0 < N / D :=
  Nat.div_pos (Nat.le_of_dvd hs.N_pos hdvd) (NeZero.pos D)

/-- In the degenerate case the enumeration lists every integer `N / D` times. -/
theorem IsWindowEnum.exists_shift_eq_ediv {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowEnum D u r0 N s) (hdvd : D ∣ N) :
    ∃ k : ℤ, ∀ i, s i = (i + k) / ((N / D : ℕ) : ℤ) := by
  have hq : 0 < N / D := hs.div_pos hdvd
  exact CutAndProject.exists_shift_eq_ediv hs.mono hq hs.fibre_finite fun p => by
    rw [hs.fibre_ncard, uniform_residue_distribution_unit D u r0 N hdvd]

/-- Proof of Theorem `thm:degenerate`: if `D ∣ N`, the gap sequence of every enumeration of
the window is `0, …, 0, 1` with `N / D − 1` zeros, repeated: after a translation of the index
by some `c`, the gap after the index `i` is `1` if `N / D` divides `i + c + 1`, and `0`
otherwise. -/
theorem IsWindowEnum.exists_shift_gap_eq_ite {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowEnum D u r0 N s) (hdvd : D ∣ N) :
    ∃ c : ℤ, ∀ i, s (i + 1) - s i = if ((N / D : ℕ) : ℤ) ∣ i + c + 1 then 1 else 0 := by
  have hq : 0 < N / D := Nat.div_pos (Nat.le_of_dvd hs.N_pos hdvd) (NeZero.pos D)
  obtain ⟨c, hc⟩ := hs.exists_shift_eq_ediv hdvd
  refine ⟨c, fun i => ?_⟩
  rw [hc (i + 1), hc i, add_right_comm]
  exact gap_ediv_eq_ite (N / D) hq (i + c)

/-- **Multiset period theorem for an arbitrary window of levels.**  For every modulus `D`,
every unit `u`, every first level `r0` and every number `N ≥ 1` of levels, the gap sequence
has minimal period `N / D` if `D ∣ N`, and `N` otherwise. -/
theorem window_main_theorem {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowEnum D u r0 N s) :
    HasPeriodLength (fun i => s (i + 1) - s i) (if D ∣ N then N / D else N) := by
  have hN := hs.N_pos
  have hD : 0 < D := NeZero.pos D
  split_ifs with hdvd
  · -- degenerate case (Theorem `thm:degenerate`): the gaps are `0, …, 0, 1`, up to a shift
    obtain ⟨k, hk⟩ := hs.exists_shift_eq_ediv hdvd
    have hq : 0 < N / D := hs.div_pos hdvd
    have hfun : (fun i => s (i + 1) - s i) = fun i =>
        (fun j : ℤ => (j + 1) / ((N / D : ℕ) : ℤ) - j / ((N / D : ℕ) : ℤ)) (i + k) := by
      funext i
      rw [hk (i + 1), hk i, add_right_comm]
    rw [hfun]
    exact (hasPeriodLength_shift _ k (N / D)).mpr (hasPeriodLength_gap_ediv (N / D) hq)
  · -- generic case (Proposition `prop:generic_period`)
    refine ⟨⟨hN, fun i => ?_⟩, fun L' hL' hper => ?_⟩
    · -- `N` is a period because `s (i + N) = s i + D`
      change s (i + N + 1) - s (i + N) = s (i + 1) - s i
      rw [add_right_comm, hs.add_N, hs.add_N]
      ring
    · -- a period `L'` translates the multiset by `σ` with `σ N = L' D`; then `D ∣ σ`
      obtain ⟨σ, hσ, hinv⟩ := hs.sigma_of_period L' hper
      have hzero := eq_zero_of_count_hits_unit_invariant D u r0 N hdvd _ hinv
      obtain ⟨t, rfl⟩ := (ZMod.natCast_eq_zero_iff σ D).mp hzero
      have hL'eq : L' = t * N := by
        have h : D * (t * N) = D * L' := by rw [← mul_assoc, hσ, mul_comm]
        exact (Nat.eq_of_mul_eq_mul_left hD h).symm
      have ht : 0 < t := by
        apply Nat.pos_of_ne_zero
        rintro rfl
        rw [zero_mul] at hL'eq
        omega
      rw [hL'eq]
      exact Nat.le_mul_of_pos_left N ht

/-- Below `D` levels a set enumeration is a multiset enumeration. -/
lemma IsWindowSetEnum.isWindowEnum {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowSetEnum D u r0 N s) (hND : N < D) : IsWindowEnum D u r0 N s := by
  have hinj := hs.strictMono.injective
  have hsub : ∀ p : ℤ, {i : ℤ | s i = p}.Subsingleton :=
    fun p i hi j hj => hinj (hi.trans hj.symm)
  refine ⟨hs.strictMono.monotone, fun p => (hsub p).finite, fun p => ?_⟩
  have hle := count_hits_unit_le_one D u r0 N hND (p : ZMod D)
  have hmem : p ∈ Set.range s ↔ 1 ≤ count_hits_unit D u r0 N (p : ZMod D) := by
    rw [hs.range_eq]
    rfl
  by_cases hp : p ∈ Set.range s
  · -- a value of `s` is taken once, and its residue is hit once
    have h1 := hmem.mp hp
    obtain ⟨j, rfl⟩ := hp
    have hfibre : {i : ℤ | s i = s j} = {j} := by
      ext i
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hinj.eq_iff]
    rw [hfibre, Set.ncard_singleton]
    omega
  · -- an integer that `s` does not take has an empty fibre, and its residue is not hit
    have h0 := mt hmem.mpr hp
    have hfibre : {i : ℤ | s i = p} = ∅ := by
      ext i
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hp ⟨i, h⟩
    rw [hfibre, Set.ncard_empty]
    omega

/-- Below `D` levels a multiset enumeration is a set enumeration. -/
lemma IsWindowEnum.isWindowSetEnum {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowEnum D u r0 N s) (hND : N < D) : IsWindowSetEnum D u r0 N s := by
  refine ⟨hs.mono.strictMono_of_injective fun i j hij => ?_, ?_⟩
  · -- no residue is hit twice, so no value is taken twice
    have hcard : {m : ℤ | s m = s i}.ncard ≤ 1 := by
      rw [hs.fibre_ncard]
      exact count_hits_unit_le_one D u r0 N hND _
    exact (Set.ncard_le_one (hs.fibre_finite (s i))).mp hcard i rfl j hij.symm
  · ext p
    rw [Set.mem_range, Set.mem_setOf_eq, ← hs.fibre_ncard p, Order.one_le_iff_pos,
      Set.ncard_pos (hs.fibre_finite p)]
    -- `{i | s i = p}.Nonempty` unfolds to `∃ i, s i = p`
    exact Iff.rfl

/-- With at least `D` levels a set enumeration takes every integer: every residue class is
hit. -/
lemma IsWindowSetEnum.surjective_of_le {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowSetEnum D u r0 N s) (hDN : D ≤ N) : Function.Surjective s := by
  intro p
  rw [← Set.mem_range, hs.range_eq]
  exact one_le_count_hits_unit D u r0 N hDN _

/-- **Set period theorem for an arbitrary window of levels.** -/
theorem window_set_main_theorem {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowSetEnum D u r0 N s) :
    HasPeriodLength (fun i => s (i + 1) - s i) (if N < D then N else 1) := by
  split_ifs with hND
  · -- below `D` levels the set is the multiset, and `D ∤ N`
    have h := window_main_theorem (hs.isWindowEnum hND)
    rwa [if_neg (Nat.not_dvd_of_pos_of_lt hs.N_pos hND)] at h
  · -- with at least `D` levels every integer is taken, so `s` is a translation
    have hsurj : Function.Surjective s := hs.surjective_of_le (not_lt.mp hND)
    apply HasPeriodLength_const_one
    intro i
    change s (i + 1) - s i = 1
    rw [strictMono_surjective_int s hs.strictMono hsurj (i + 1),
      strictMono_surjective_int s hs.strictMono hsurj i]
    ring

/-- A set enumeration of a window with at least one level exists. -/
theorem exists_isWindowSetEnum (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (hN : 0 < N) :
    ∃ s : ℤ → ℤ, IsWindowSetEnum D u r0 N s := by
  by_cases hND : N < D
  · exact ⟨windowSeq D u r0 N, (isWindowEnum_windowSeq D u r0 N hN).isWindowSetEnum hND⟩
  · refine ⟨id, strictMono_id, ?_⟩
    rw [Set.range_id]
    ext p
    simp only [Set.mem_univ, Set.mem_setOf_eq, true_iff]
    exact one_le_count_hits_unit D u r0 N (not_lt.mp hND) _

end WindowPeriod

end CutAndProject
