import CutAndProject.Strip

/-!
# Periods of sequences

General facts about periods of `ℤ`-indexed sequences that the later files use.

* `hasPeriodLengthOf_dvd_of_isPeriodOf` -- Lemma `lem:minperiod_divides_periods` of the
  paper: the minimal period divides every period, for sequences with values in an
  arbitrary type.  `hasPeriodLength_dvd_of_isPeriod` is the same for integer
  sequences.  `hasPeriodLength_unique`: an integer sequence has at most one period length.
* `exists_addSubgroup_shift_fixes` -- from the proof of that lemma: the integers `k`
  for which the index shift by `k` fixes a sequence form a subgroup of `ℤ`.
* `IsPeriodOf`, `HasPeriodLengthOf` -- periods and the period length of
  Definition `def:period` for sequences with values in an arbitrary type (the
  Euclidean gaps are real numbers).  For integer sequences they are `IsPeriod`
  and `HasPeriodLength` of `Basic.lean` (`isPeriodOf_iff_isPeriod`,
  `hasPeriodLengthOf_iff_hasPeriodLength`).  A shift of the index and an injective
  map of the values do not change them (`isPeriodOf_shift`,
  `isPeriodOf_comp_injective`, `hasPeriodLengthOf_comp_injective`).
* `exists_shift_eq_ediv`, `gap_ediv_eq_ite`, `hasPeriodLength_gap_ediv` -- the
  sequence that lists each integer `q` times, from the proof of Theorem
  `thm:degenerate` (`q = N / D`): up to a shift of the index it is `i ↦ ⌊i / q⌋`; its gap after
  the index `i` is `1` if `q ∣ i + 1` and `0` otherwise, which is the gap sequence
  `0, …, 0, 1`; and this gap sequence has minimal period `q`.
-/

namespace CutAndProject

/-- `IsPeriod` for sequences with values in an arbitrary type (used for real-valued gaps). -/
def IsPeriodOf {γ : Type*} (f : ℤ → γ) (L : ℕ) : Prop :=
  0 < L ∧ ∀ i : ℤ, f (i + (L : ℤ)) = f i

/-- `HasPeriodLength` (Definition `def:period` of the paper) for sequences with values in an
arbitrary type. -/
def HasPeriodLengthOf {γ : Type*} (f : ℤ → γ) (L : ℕ) : Prop :=
  IsPeriodOf f L ∧ ∀ L' > 0, IsPeriodOf f L' → L ≤ L'

/-- For an integer sequence, `IsPeriodOf` is `IsPeriod` (Definition `def:period`). -/
lemma isPeriodOf_iff_isPeriod (f : ℤ → ℤ) (L : ℕ) : IsPeriodOf f L ↔ IsPeriod f L := Iff.rfl

/-- For an integer sequence, `HasPeriodLengthOf` is `HasPeriodLength` (Definition `def:period`). -/
lemma hasPeriodLengthOf_iff_hasPeriodLength (f : ℤ → ℤ) (L : ℕ) :
    HasPeriodLengthOf f L ↔ HasPeriodLength f L := Iff.rfl

/-- A period can be applied any number of times: `f (i + k L) = f i`. -/
private lemma isPeriodOf_add_mul {γ : Type*} {f : ℤ → γ} {L : ℕ} (hL : IsPeriodOf f L) (k : ℕ)
    (i : ℤ) : f (i + (k : ℤ) * (L : ℤ)) = f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, ← hL.2 (i + (k : ℤ) * (L : ℤ))]
    congr 1
    push_cast
    ring

/-- Proof of Lemma `lem:minperiod_divides_periods`: the integers `k` for which the index shift
by `k` fixes the sequence form a subgroup of `ℤ`.  Every period `L` of the sequence is such a
`k`, by the definition of `IsPeriodOf`. -/
theorem exists_addSubgroup_shift_fixes {γ : Type*} (f : ℤ → γ) :
    ∃ H : AddSubgroup ℤ, ∀ k : ℤ, k ∈ H ↔ ∀ i : ℤ, f (i + k) = f i := by
  refine ⟨{ carrier := {k | ∀ i, f (i + k) = f i}
            zero_mem' := fun i => by rw [add_zero]
            add_mem' := fun {a b} ha hb i => by rw [← add_assoc, hb, ha]
            neg_mem' := fun {a} ha i => ?_ }, fun k => Iff.rfl⟩
  have h := ha (i + -a)
  rw [neg_add_cancel_right] at h
  exact h.symm

/-- **Lemma `lem:minperiod_divides_periods` of the paper.**  The minimal period of a sequence
divides every period.  The values of the sequence may lie in an arbitrary type. -/
theorem hasPeriodLengthOf_dvd_of_isPeriodOf {γ : Type*} {f : ℤ → γ} {L M : ℕ}
    (hL : HasPeriodLengthOf f L) (hM : IsPeriodOf f M) : L ∣ M := by
  -- write `M = (M / L) * L + r` with `r = M % L < L`; if `r > 0`, then `r` is a period
  apply Nat.dvd_of_mod_eq_zero
  by_contra hr
  have hrpos : 0 < M % L := Nat.pos_of_ne_zero hr
  have hper : IsPeriodOf f (M % L) := by
    refine ⟨hrpos, fun i => ?_⟩
    rw [← isPeriodOf_add_mul hL.1 (M / L) (i + ((M % L : ℕ) : ℤ)), ← hM.2 i]
    congr 1
    have hdiv : ((M % L : ℕ) : ℤ) + (L : ℤ) * ((M / L : ℕ) : ℤ) = (M : ℤ) := by
      exact_mod_cast Nat.mod_add_div M L
    rw [← hdiv]
    ring
  exact absurd (hL.2 _ hrpos hper) (not_le.mpr (Nat.mod_lt M hL.1.1))

/-- Lemma `lem:minperiod_divides_periods` for integer sequences, in the vocabulary of
`Basic.lean`. -/
theorem hasPeriodLength_dvd_of_isPeriod {f : ℤ → ℤ} {L M : ℕ}
    (hL : HasPeriodLength f L) (hM : IsPeriod f M) : L ∣ M :=
  hasPeriodLengthOf_dvd_of_isPeriodOf hL hM

/-- An integer sequence has at most one period length. -/
theorem hasPeriodLength_unique {f : ℤ → ℤ} {L L' : ℕ}
    (h : HasPeriodLength f L) (h' : HasPeriodLength f L') : L = L' :=
  le_antisymm (h.2 L' h'.1.1 h'.1) (h'.2 L h.1.1 h.1)

/-- Shifting the index does not change the periods (any value type). -/
lemma isPeriodOf_shift {γ : Type*} (f : ℤ → γ) (k : ℤ) (L : ℕ) :
    IsPeriodOf (fun i => f (i + k)) L ↔ IsPeriodOf f L := by
  unfold IsPeriodOf
  constructor
  · rintro ⟨hL, h⟩
    refine ⟨hL, fun i => ?_⟩
    have := h (i - k)
    simp only [sub_add_cancel] at this
    rw [← this]
    congr 1
    ring
  · rintro ⟨hL, h⟩
    refine ⟨hL, fun i => ?_⟩
    change f (i + L + k) = f (i + k)
    rw [← h (i + k)]
    congr 1
    ring

/-- Applying an injective map to the values does not change the periods. -/
lemma isPeriodOf_comp_injective {γ δ : Type*} {g : γ → δ} (hg : Function.Injective g)
    (f : ℤ → γ) (L : ℕ) : IsPeriodOf (fun i => g (f i)) L ↔ IsPeriodOf f L := by
  unfold IsPeriodOf
  exact and_congr_right fun _ => forall_congr' fun _ => hg.eq_iff

/-- Applying an injective map to the values does not change the period length. -/
lemma hasPeriodLengthOf_comp_injective {γ δ : Type*} {g : γ → δ} (hg : Function.Injective g)
    (f : ℤ → γ) (L : ℕ) : HasPeriodLengthOf (fun i => g (f i)) L ↔ HasPeriodLengthOf f L := by
  simp only [HasPeriodLengthOf, isPeriodOf_comp_injective hg]

/-- The indices at which `i ↦ ⌊i / q⌋` takes the value `p` are `pq, …, pq + q − 1`. -/
private lemma ediv_fibre_eq_Ico {q : ℕ} (hq : 0 < q) (p : ℤ) :
    {i : ℤ | i / (q : ℤ) = p} =
      ↑(Finset.Ico (p * (q : ℤ)) (p * (q : ℤ) + (q : ℤ))) := by
  have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  ext i
  simp only [Set.mem_setOf_eq, Finset.coe_Ico, Set.mem_Ico]
  constructor
  · rintro rfl
    exact ⟨Int.ediv_mul_le i hq'.ne', Int.lt_ediv_add_one_mul_self i hq' |>.trans_eq (by ring)⟩
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · have : i / (q : ℤ) < p + 1 := (Int.ediv_lt_iff_lt_mul hq').mpr (by linarith)
      linarith
    · exact (Int.le_ediv_iff_mul_le hq').mpr h1

/-- A nondecreasing sequence that takes every integer exactly `q` times is `i ↦ ⌊(i + k) / q⌋`
(proof of Theorem `thm:degenerate`: "each integer repeated `N / D` times"). -/
lemma exists_shift_eq_ediv {s : ℤ → ℤ} (hs : Monotone s) {q : ℕ} (hq : 0 < q)
    (hfin : ∀ p, {i | s i = p}.Finite) (hcard : ∀ p, {i | s i = p}.ncard = q) :
    ∃ k : ℤ, ∀ i, s i = (i + k) / (q : ℤ) := by
  have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  -- compare `s` with `t i = ⌊i / q⌋`, which also takes every integer exactly `q` times
  have ht : Monotone (fun i : ℤ => i / (q : ℤ)) := fun a b hab => Int.ediv_le_ediv hq' hab
  have htfin : ∀ p, {i : ℤ | i / (q : ℤ) = p}.Finite := fun p => by
    rw [ediv_fibre_eq_Ico hq p]
    exact Finset.finite_toSet _
  have htcard : ∀ p, {i : ℤ | i / (q : ℤ) = p}.ncard = q := fun p => by
    rw [ediv_fibre_eq_Ico hq p, Set.ncard_coe_finset, Int.card_Ico]
    simp
  exact exists_shift_of_monotone hs ht hfin htfin fun p => (hcard p).trans (htcard p).symm

/-- The gap sequence of the sequence that lists each integer `q` times is `0, …, 0, 1` with
`q − 1` zeros (the displayed gap pattern in the proof of Theorem `thm:degenerate`, where
`q = N / D`): the gap after the index `i` is `1` if `q` divides `i + 1`, and `0` otherwise. -/
lemma gap_ediv_eq_ite (q : ℕ) (hq : 0 < q) (i : ℤ) :
    (i + 1) / (q : ℤ) - i / (q : ℤ) = if (q : ℤ) ∣ i + 1 then 1 else 0 := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have h1 := Int.emod_add_mul_ediv i q
  have h2 := Int.emod_add_mul_ediv (i + 1) q
  have h3 := Int.emod_nonneg i hq'.ne'
  have h4 := Int.emod_lt_of_pos i hq'
  have h5 := Int.emod_nonneg (i + 1) hq'.ne'
  have h6 := Int.emod_lt_of_pos (i + 1) hq'
  split_ifs with hd
  · have h0 : (i + 1) % (q : ℤ) = 0 := Int.emod_eq_zero_of_dvd hd
    nlinarith
  · have h0 : (i + 1) % (q : ℤ) ≠ 0 := fun h => hd (Int.dvd_of_emod_eq_zero h)
    have h7 : 0 < (i + 1) % (q : ℤ) := lt_of_le_of_ne h5 (Ne.symm h0)
    nlinarith

/-- The gap sequence `0, …, 0, 1` (with `q − 1` zeros) has minimal period `q`. -/
lemma hasPeriodLength_gap_ediv (q : ℕ) (hq : 0 < q) :
    HasPeriodLength (fun i : ℤ => (i + 1) / (q : ℤ) - i / (q : ℤ)) q := by
  have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  refine ⟨⟨hq, fun i => ?_⟩, fun L' hL' hper => ?_⟩
  · -- `q` is a period: both quotients grow by `1`
    have h1 : (i + (q : ℤ) + 1) / (q : ℤ) = (i + 1) / (q : ℤ) + 1 := by
      rw [add_right_comm i (q : ℤ) 1, Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hq'.ne']
    have h2 : (i + (q : ℤ)) / (q : ℤ) = i / (q : ℤ) + 1 := by
      rw [Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hq'.ne']
    simp only [h1, h2, add_sub_add_right_eq_sub]
  · -- a period `L' < q` would give the gap `1` at index `q − 1`
    -- and the gap `0` at index `q − 1 − L'`
    by_contra hlt
    have hL'q : (L' : ℤ) < (q : ℤ) := by exact_mod_cast not_le.mp hlt
    have hL'0 : (0 : ℤ) < (L' : ℤ) := by exact_mod_cast hL'
    have h := hper.2 ((q : ℤ) - 1 - (L' : ℤ))
    have e1 : ((q : ℤ) - 1 - (L' : ℤ) + (L' : ℤ) + 1) / (q : ℤ) = 1 := by
      rw [show (q : ℤ) - 1 - (L' : ℤ) + (L' : ℤ) + 1 = (q : ℤ) by ring, Int.ediv_self hq'.ne']
    have e2 : ((q : ℤ) - 1 - (L' : ℤ) + (L' : ℤ)) / (q : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
    have e3 : ((q : ℤ) - 1 - (L' : ℤ) + 1) / (q : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
    have e4 : ((q : ℤ) - 1 - (L' : ℤ)) / (q : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
    simp only [e1, e2, e3, e4] at h
    exact absurd h (by norm_num)

end CutAndProject
