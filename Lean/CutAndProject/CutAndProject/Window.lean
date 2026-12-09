import CutAndProject.Periods

/-!
# The model sequence of a window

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
* `isWindowEnum_windowSeq` -- the model sequence is an enumeration of the
  window.  Hence a statement about every enumeration of a window with at least
  one level is not vacuous.
* `IsWindowEnum.N_pos`, `IsWindowSetEnum.N_pos` -- a window without levels has
  no enumeration.
* `IsWindowEnum.add_N` -- every enumeration satisfies
  `p̃_s^{(i+N)} = p̃_s^{(i)} + D` (proof of Proposition `prop:generic_period`).
* `exists_equiv_of_fibre_ncard` -- a type whose fibres over `ℤ` are finite and
  as large as the fibres of a sequence `t` can be enumerated along `t`
  (Section 2.4 of the paper).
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
private lemma residueList_length (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) :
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
  simp only [eq_comm]

/-- The values of one block lie below `D`. -/
private lemma windowV_lt (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (k : ℕ) (hk : k < N) :
    windowV D u r0 N k < D := by
  have hk' : k < (residueList D u r0 N).length := by rwa [residueList_length]
  unfold windowV
  rw [List.getD_eq_getElem _ _ hk']
  exact residueList_lt D u r0 N (List.getElem_mem hk')

/-- The values of one block are nondecreasing: `v_0 ≤ … ≤ v_{N−1}`. -/
private lemma windowV_le_windowV (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (k k' : ℕ)
    (hkk' : k ≤ k') (hk' : k' < N) : windowV D u r0 N k ≤ windowV D u r0 N k' := by
  rcases hkk'.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hl' : k' < (residueList D u r0 N).length := by rwa [residueList_length]
    have hl : k < (residueList D u r0 N).length := hlt.trans hl'
    have hsorted : (residueList D u r0 N).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    unfold windowV
    rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hl']
    exact List.pairwise_iff_getElem.mp hsorted k k' hl hl' hlt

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
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exfalso
    have hcard := hs.fibre_ncard (s 0)
    have hzero : count_hits_unit D u r0 0 ((s 0 : ℤ) : ZMod D) = 0 := by
      simp [count_hits_unit]
    rw [hzero, Set.ncard_eq_zero (hs.fibre_finite (s 0))] at hcard
    have hmem : (0 : ℤ) ∈ {i : ℤ | s i = s 0} := rfl
    rw [hcard] at hmem
    exact hmem
  · exact hN

/-- A window that has a set enumeration has at least one level. -/
lemma IsWindowSetEnum.N_pos {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowSetEnum D u r0 N s) : 0 < N := by
  -- for `N = 0` no residue is hit, but `s 0` lies in the range of `s`
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exfalso
    have hmem : s 0 ∈ Set.range s := ⟨0, rfl⟩
    rw [hs.range_eq] at hmem
    simp [count_hits_unit] at hmem
  · exact hN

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

end CutAndProject
