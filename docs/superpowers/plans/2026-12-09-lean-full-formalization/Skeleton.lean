/-
Statement skeleton for the plan `docs/superpowers/plans/2026-12-09-lean-full-formalization.md`.

Every declaration below is a binding interface: the Lean files of the plan must contain these
statements word for word (`check.py statements` compares them).  The file is not part of the
Lake package.  It type-checks on its own, with one `sorry` per statement:

    cd Lean/CutAndProject
    lake env lean ../../docs/superpowers/plans/2026-12-09-lean-full-formalization/Skeleton.lean

The markers `-- @begin <section>` / `-- @end <section>` delimit the part of each task.
-/
import CutAndProject.Strip
import CutAndProject.Irrational

namespace CutAndProject

-- @begin periods
/-- Lemma `lem:minperiod_divides_periods` for integer sequences, in the vocabulary of
`Basic.lean`. -/
theorem hasPeriodLength_dvd_of_isPeriod {f : ℤ → ℤ} {L M : ℕ}
    (hL : HasPeriodLength f L) (hM : IsPeriod f M) : L ∣ M := sorry

/-- An integer sequence has at most one period length. -/
theorem hasPeriodLength_unique {f : ℤ → ℤ} {L L' : ℕ}
    (h : HasPeriodLength f L) (h' : HasPeriodLength f L') : L = L' := sorry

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

/-- Proof of Lemma `lem:minperiod_divides_periods`: the integers `k` for which the index shift
by `k` fixes the sequence form a subgroup of `ℤ`.  Every period `L` of the sequence is such a
`k`, by the definition of `IsPeriodOf`. -/
theorem exists_addSubgroup_shift_fixes {γ : Type*} (f : ℤ → γ) :
    ∃ H : AddSubgroup ℤ, ∀ k : ℤ, k ∈ H ↔ ∀ i : ℤ, f (i + k) = f i := sorry

/-- **Lemma `lem:minperiod_divides_periods` of the paper.**  The minimal period of a sequence
divides every period.  The values of the sequence may lie in an arbitrary type. -/
theorem hasPeriodLengthOf_dvd_of_isPeriodOf {γ : Type*} {f : ℤ → γ} {L M : ℕ}
    (hL : HasPeriodLengthOf f L) (hM : IsPeriodOf f M) : L ∣ M := sorry

/-- Shifting the index does not change the periods (any value type). -/
lemma isPeriodOf_shift {γ : Type*} (f : ℤ → γ) (k : ℤ) (L : ℕ) :
    IsPeriodOf (fun i => f (i + k)) L ↔ IsPeriodOf f L := sorry

/-- Applying an injective map to the values does not change the periods. -/
lemma isPeriodOf_comp_injective {γ δ : Type*} {g : γ → δ} (hg : Function.Injective g)
    (f : ℤ → γ) (L : ℕ) : IsPeriodOf (fun i => g (f i)) L ↔ IsPeriodOf f L := sorry

/-- Applying an injective map to the values does not change the period length. -/
lemma hasPeriodLengthOf_comp_injective {γ δ : Type*} {g : γ → δ} (hg : Function.Injective g)
    (f : ℤ → γ) (L : ℕ) : HasPeriodLengthOf (fun i => g (f i)) L ↔ HasPeriodLengthOf f L := sorry

/-- A nondecreasing sequence that takes every integer exactly `q` times is `i ↦ ⌊(i + k) / q⌋`
(proof of Theorem `thm:degenerate`: "each integer repeated `N / D` times"). -/
lemma exists_shift_eq_ediv {s : ℤ → ℤ} (hs : Monotone s) {q : ℕ} (hq : 0 < q)
    (hfin : ∀ p, {i | s i = p}.Finite) (hcard : ∀ p, {i | s i = p}.ncard = q) :
    ∃ k : ℤ, ∀ i, s i = (i + k) / (q : ℤ) := sorry

/-- The gap sequence of the sequence that lists each integer `q` times is `0, …, 0, 1` with
`q − 1` zeros (the displayed gap pattern in the proof of Theorem `thm:degenerate`, where
`q = N / D`): the gap after the index `i` is `1` if `q` divides `i + 1`, and `0` otherwise. -/
lemma gap_ediv_eq_ite (q : ℕ) (hq : 0 < q) (i : ℤ) :
    (i + 1) / (q : ℤ) - i / (q : ℤ) = if (q : ℤ) ∣ i + 1 then 1 else 0 := sorry

/-- The gap sequence `0, …, 0, 1` (with `q − 1` zeros) has minimal period `q`. -/
lemma hasPeriodLength_gap_ediv (q : ℕ) (hq : 0 < q) :
    HasPeriodLength (fun i : ℤ => (i + 1) / (q : ℤ) - i / (q : ℤ)) q := sorry
-- @end periods

-- @begin window_model
/-- A block sequence advances by `D` after `N` steps. -/
lemma blockSeq_add_N (N D : ℕ) (V : ℕ → ℕ) (hN : 0 < N) (i : ℤ) :
    blockSeq N D V (i + N) = blockSeq N D V i + D := sorry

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
    (residueList D u r0 N).length = N := sorry

/-- The values of one block lie below `D`. -/
lemma windowV_lt (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (k : ℕ) (hk : k < N) :
    windowV D u r0 N k < D := sorry

/-- The values of one block are nondecreasing: `v_0 ≤ … ≤ v_{N−1}`. -/
lemma windowV_le_windowV (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (k k' : ℕ)
    (hkk' : k ≤ k') (hk' : k' < N) : windowV D u r0 N k ≤ windowV D u r0 N k' := sorry

/-- The model sequence in the notation of the paper: `p̃_s^{(kN + j)} = kD + v_j` for
`0 ≤ j < N`. -/
lemma windowSeq_mul_add (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (k : ℤ) (j : ℕ)
    (hj : j < N) :
    windowSeq D u r0 N (k * (N : ℤ) + (j : ℤ)) = k * (D : ℤ) + (windowV D u r0 N j : ℤ) := sorry

/-- The model sequence is an enumeration of the window. -/
theorem isWindowEnum_windowSeq (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (hN : 0 < N) :
    IsWindowEnum D u r0 N (windowSeq D u r0 N) := sorry

/-- A window that has an enumeration has at least one level. -/
lemma IsWindowEnum.N_pos {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowEnum D u r0 N s) : 0 < N := sorry

/-- A window that has a set enumeration has at least one level. -/
lemma IsWindowSetEnum.N_pos {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowSetEnum D u r0 N s) : 0 < N := sorry

/-- Proof of Proposition `prop:generic_period`: after a translation of the index, every
enumeration of the window is the model sequence `p̃_s^{(kN + j)} = kD + v_j`
(`windowSeq_mul_add`). -/
theorem IsWindowEnum.exists_shift_eq_windowSeq {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowEnum D u r0 N s) :
    ∃ c : ℤ, ∀ i, s i = windowSeq D u r0 N (i + c) := sorry

/-- `p̃_s^{(i+N)} = p̃_s^{(i)} + D` (proof of Proposition `prop:generic_period`). -/
theorem IsWindowEnum.add_N {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowEnum D u r0 N s) (i : ℤ) : s (i + N) = s i + D := sorry

/-- Proof of Proposition `prop:generic_period`: `N` is a period of the gap sequence of every
enumeration of the window, whether `D` divides `N` or not. -/
theorem IsWindowEnum.isPeriod_gap {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowEnum D u r0 N s) : IsPeriod (fun i => s (i + 1) - s i) N := sorry

/-- A type whose fibres over `ℤ` are finite and have the cardinalities of the fibres of the
sequence `t` can be enumerated along `t` (Section 2.4: "it therefore admits a nondecreasing
enumeration indexed by `ℤ`"). -/
theorem exists_equiv_of_fibre_ncard {X : Type*} (f : X → ℤ) (t : ℤ → ℤ)
    (hfin : ∀ p, {x | f x = p}.Finite) (htfin : ∀ p, {i | t i = p}.Finite)
    (hcard : ∀ p, {x | f x = p}.ncard = {i | t i = p}.ncard) :
    ∃ e : ℤ ≃ X, ∀ i, f (e i) = t i := sorry
-- @end window_model

-- @begin window_period
/-- Proof of Lemma `lem:cyclic_interval_stabilizer`: for `0 < s < D`, the left end `x₀` of the
cyclic interval `H = {x₀, x₀ + 1, …, x₀ + s − 1}` lies in `H`, and its predecessor `x₀ − 1`
does not. -/
lemma cyclic_interval_left_end (D s : ℕ) [NeZero D] (x0 : ZMod D) (h_s_pos : 0 < s)
    (h_s_lt : s < D) : x0 ∈ cyclic_interval D s x0 ∧ x0 - 1 ∉ cyclic_interval D s x0 := sorry

/-- Proof of Lemma `lem:cyclic_interval_stabilizer`: an element of the cyclic interval `H`
whose predecessor is not in `H` is the left end `x₀`.  With `cyclic_interval_left_end`: for
`0 < s < D`, the left end is the only element of `H` whose predecessor is not in `H`. -/
lemma eq_left_end_of_pred_not_mem (D s : ℕ) [NeZero D] (x0 y : ZMod D)
    (hy : y ∈ cyclic_interval D s x0) (hy' : y - 1 ∉ cyclic_interval D s x0) : y = x0 := sorry

/-- If `D ∤ N`, the multiplicity function is invariant under no nonzero translation
(heavy set = cyclic interval, Lemma `lem:cyclic_interval_stabilizer`). -/
lemma eq_zero_of_count_hits_unit_invariant (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ)
    (hdvd : ¬ D ∣ N) (σ : ZMod D)
    (hinv : ∀ x : ZMod D, count_hits_unit D u r0 N (x + σ) = count_hits_unit D u r0 N x) :
    σ = 0 := sorry

/-- A period `L` of the gap sequence translates the enumerated multiset by some `σ` with
`σ N = L D`, and the multiplicity function is invariant under `σ`. -/
theorem IsWindowEnum.sigma_of_period {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowEnum D u r0 N s) (L : ℕ)
    (hL : IsPeriod (fun i => s (i + 1) - s i) L) :
    ∃ σ : ℕ, σ * N = L * D ∧
      ∀ x : ZMod D, count_hits_unit D u r0 N (x + (σ : ZMod D)) = count_hits_unit D u r0 N x :=
  sorry

/-- In the degenerate case the enumeration lists every integer `N / D` times. -/
theorem IsWindowEnum.exists_shift_eq_ediv {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowEnum D u r0 N s) (hdvd : D ∣ N) :
    ∃ k : ℤ, ∀ i, s i = (i + k) / ((N / D : ℕ) : ℤ) := sorry

/-- Proof of Theorem `thm:degenerate`: if `D ∣ N`, the gap sequence of every enumeration of
the window is `0, …, 0, 1` with `N / D − 1` zeros, repeated: after a translation of the index
by some `c`, the gap after the index `i` is `1` if `N / D` divides `i + c + 1`, and `0`
otherwise. -/
theorem IsWindowEnum.exists_shift_gap_eq_ite {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowEnum D u r0 N s) (hdvd : D ∣ N) :
    ∃ c : ℤ, ∀ i, s (i + 1) - s i = if ((N / D : ℕ) : ℤ) ∣ i + c + 1 then 1 else 0 := sorry

/-- **Multiset period theorem for an arbitrary window of levels.**  For every modulus `D`,
every unit `u`, every first level `r0` and every number `N ≥ 1` of levels, the gap sequence
has minimal period `N / D` if `D ∣ N`, and `N` otherwise. -/
theorem window_main_theorem {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowEnum D u r0 N s) :
    HasPeriodLength (fun i => s (i + 1) - s i) (if D ∣ N then N / D else N) := sorry

/-- Below `D` levels a set enumeration is a multiset enumeration. -/
lemma IsWindowSetEnum.isWindowEnum {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowSetEnum D u r0 N s) (hND : N < D) : IsWindowEnum D u r0 N s := sorry

/-- Below `D` levels a multiset enumeration is a set enumeration. -/
lemma IsWindowEnum.isWindowSetEnum {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowEnum D u r0 N s) (hND : N < D) : IsWindowSetEnum D u r0 N s := sorry

/-- With at least `D` levels a set enumeration takes every integer: every residue class is
hit. -/
lemma IsWindowSetEnum.surjective_of_le {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowSetEnum D u r0 N s) (hDN : D ≤ N) : Function.Surjective s := sorry

/-- **Set period theorem for an arbitrary window of levels.** -/
theorem window_set_main_theorem {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowSetEnum D u r0 N s) :
    HasPeriodLength (fun i => s (i + 1) - s i) (if N < D then N else 1) := sorry

/-- A set enumeration of a window with at least one level exists. -/
theorem exists_isWindowSetEnum (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (hN : 0 < N) :
    ∃ s : ℤ → ℤ, IsWindowSetEnum D u r0 N s := sorry
-- @end window_period

-- @begin levels
/-- `D = α² + β²` is positive for coprime `α`, `β`. -/
lemma neZero_sq_add_sq (α β : ℕ) (h : Nat.Coprime α β) : NeZero (α ^ 2 + β ^ 2) := sorry

/-- Only finitely many lattice points with level in `[a, b]` project to a given integer. -/
lemma levels_fibre_finite (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b) (p : ℤ) :
    {z : ℤ × ℤ | z ∈ S ∧ ptilde α β z = p}.Finite := sorry

/-- `card_fibre_of_level_interval`, for a set `S` given by its levels, as an `ncard`. -/
lemma levels_fibre_ncard (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b) (p : ℤ) :
    {z : ℤ × ℤ | z ∈ S ∧ ptilde α β z = p}.ncard =
      count_hits_unit (α ^ 2 + β ^ 2) (multiplier α β h)
        (a : ZMod (α ^ 2 + β ^ 2)).val (b + 1 - a).toNat (p : ZMod (α ^ 2 + β ^ 2)) := sorry

/-- The projected values of `S` are the integers whose residue is hit. -/
lemma image_ptilde_levels (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b) :
    ptilde α β '' S =
      {p : ℤ | 1 ≤ count_hits_unit (α ^ 2 + β ^ 2) (multiplier α β h)
        (a : ZMod (α ^ 2 + β ^ 2)).val (b + 1 - a).toNat (p : ZMod (α ^ 2 + β ^ 2))} := sorry

/-- A nondecreasing enumeration of the lattice points with level in `[a, b]` is an
enumeration of the window with first level `a` and `b + 1 − a` levels. -/
theorem isWindowEnum_of_enumeration (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (a b : ℤ) (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) :
    IsWindowEnum (α ^ 2 + β ^ 2) (multiplier α β h) (a : ZMod (α ^ 2 + β ^ 2)).val
      (b + 1 - a).toNat (fun i => ptilde α β (e i)) := sorry

/-- An increasing enumeration of the projected values is a set enumeration of the window. -/
theorem isWindowSetEnum_of_range (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (a b : ℤ) (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' S) :
    IsWindowSetEnum (α ^ 2 + β ^ 2) (multiplier α β h) (a : ZMod (α ^ 2 + β ^ 2)).val
      (b + 1 - a).toNat s := sorry

/-- **Multiset period theorem for an arbitrary interval `[a, b]` of levels.**  Theorem
`thm:main` of the paper for the lattice points with level in `[a, b]`: enumerate them by `ℤ`,
each exactly once, in nondecreasing order of the projection `p̃ = βx + αy`.  Then the gap
sequence has minimal period `N / D` if `D ∣ N`, and `N` otherwise, where `N = b + 1 − a` and
`D = α² + β²`. -/
theorem main_theorem_levels (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) :
    HasPeriodLength (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))
      (if (α ^ 2 + β ^ 2) ∣ (b + 1 - a).toNat then (b + 1 - a).toNat / (α ^ 2 + β ^ 2)
       else (b + 1 - a).toNat) := sorry

/-- **Set period theorem for an arbitrary interval `[a, b]` of levels.**  Theorem
`thm:setperiod` of the paper for the lattice points with level in `[a, b]`: let `s` enumerate
the set of their projected values in increasing order.  Then the gap sequence has minimal
period `N` if `N < D`, and `1` otherwise. -/
theorem set_main_theorem_levels (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' S) :
    HasPeriodLength (fun i => s (i + 1) - s i)
      (if (b + 1 - a).toNat < α ^ 2 + β ^ 2 then (b + 1 - a).toNat else 1) := sorry

/-- An enumeration as in `main_theorem_levels` exists if `a ≤ b`. -/
theorem exists_levels_enumeration (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ) (hab : a ≤ b)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b) :
    ∃ e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}, Monotone (fun i => ptilde α β (e i)) := sorry

/-- An enumeration as in `set_main_theorem_levels` exists if `a ≤ b`. -/
theorem exists_levels_set_enumeration (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ) (hab : a ≤ b)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b) :
    ∃ s : ℤ → ℤ, StrictMono s ∧ Set.range s = ptilde α β '' S := sorry

/-- `p̃_s^{(i+N)} = p̃_s^{(i)} + D` for the enumerated lattice points (proof of Proposition
`prop:generic_period`). -/
theorem ptilde_enumeration_add_N (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) (i : ℤ) :
    ptilde α β (e (i + ((b + 1 - a).toNat : ℤ))) =
      ptilde α β (e i) + ((α ^ 2 + β ^ 2 : ℕ) : ℤ) := sorry

/-- Proof of Theorem `thm:degenerate`: if `D ∣ N`, every integer is listed `N / D` times. -/
theorem ptilde_enumeration_eq_ediv (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (hdvd : (α ^ 2 + β ^ 2) ∣ (b + 1 - a).toNat)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) :
    ∃ k : ℤ, ∀ i, ptilde α β (e i) =
      (i + k) / (((b + 1 - a).toNat / (α ^ 2 + β ^ 2) : ℕ) : ℤ) := sorry

/-- Proof of Theorem `thm:degenerate`: if `D ∣ N`, the gap sequence is `0, …, 0, 1` with
`N / D − 1` zeros, repeated: after a translation of the index by some `c`, the gap after the
index `i` is `1` if `N / D` divides `i + c + 1`, and `0` otherwise. -/
theorem ptilde_enumeration_gap_of_dvd (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (hdvd : (α ^ 2 + β ^ 2) ∣ (b + 1 - a).toNat)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) :
    ∃ c : ℤ, ∀ i, ptilde α β (e (i + 1)) - ptilde α β (e i) =
      if (((b + 1 - a).toNat / (α ^ 2 + β ^ 2) : ℕ) : ℤ) ∣ i + c + 1 then 1 else 0 := sorry

/-- Proof of Proposition `prop:generic_period`: after a translation of the index, the
enumerated projected values are the model sequence `p̃_s^{(kN + j)} = kD + v_j` of the window
(`windowSeq_mul_add`). -/
theorem ptilde_enumeration_eq_windowSeq (α β : ℕ) (h : Nat.Coprime α β)
    [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) :
    ∃ c : ℤ, ∀ i, ptilde α β (e i) = windowSeq (α ^ 2 + β ^ 2) (multiplier α β h)
      (a : ZMod (α ^ 2 + β ^ 2)).val (b + 1 - a).toNat (i + c) := sorry

/-- Proof of Proposition `prop:generic_period`: `N = b + 1 − a` is a period of the gap
sequence, whether `D` divides `N` or not. -/
theorem isPeriod_gap_levels (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) :
    IsPeriod (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i)) (b + 1 - a).toNat := sorry

/-- The strip of Section 2 is the set of lattice points with level in `[−⌊ωβ⌋, ⌊ωα⌋]`
(equation `eq:r_range`). -/
lemma mem_acceptedPoints_iff_levels (α β : ℕ) (hβ : 0 < β) (ω : ℝ) (z : ℤ × ℤ) :
    z ∈ acceptedPoints α β ω ↔ invariant α β z ∈ Finset.Icc (-⌊ω * β⌋) ⌊ω * α⌋ := sorry
-- @end levels

-- @begin shifted
/-- The accepted lattice points `C_t` of the shifted window `I_t = [t − ωβ, t + ωα]`
(Section 7.2 of the paper). -/
def acceptedPointsShifted (α β : ℕ) (ω t : ℝ) : Set (ℤ × ℤ) :=
  {z | t - ω * β ≤ ((invariant α β z : ℤ) : ℝ) ∧ ((invariant α β z : ℤ) : ℝ) ≤ t + ω * α}

/-- The number `N_t = ⌊t + ωα⌋ − ⌈t − ωβ⌉ + 1` of levels of the shifted window
(equation `eq:Nt`). -/
noncomputable def levelCount (α β : ℕ) (ω t : ℝ) : ℤ := ⌊t + ω * α⌋ - ⌈t - ω * β⌉ + 1

/-- Equation `eq:Nt` in the form `N_t = b + 1 − a`, for the first level `a = ⌈t − ωβ⌉` and the
last level `b = ⌊t + ωα⌋`: the form in which `Levels.lean` states the number of levels. -/
lemma levelCount_eq (α β : ℕ) (ω t : ℝ) :
    levelCount α β ω t = ⌊t + ω * α⌋ + 1 - ⌈t - ω * β⌉ := sorry

/-- `C_t` is the set of lattice points with level in `[⌈t − ωβ⌉, ⌊t + ωα⌋]`: the invariant is
an integer, so it lies in `I_t` if and only if it lies between these two integers. -/
lemma mem_acceptedPointsShifted_iff_levels (α β : ℕ) (ω t : ℝ) (z : ℤ × ℤ) :
    z ∈ acceptedPointsShifted α β ω t ↔
      invariant α β z ∈ Finset.Icc ⌈t - ω * β⌉ ⌊t + ω * α⌋ := sorry

/-- `C_t` is the strip of Section 2 with both bounding lines shifted vertically by `−t/β`. -/
lemma mem_acceptedPointsShifted_iff_strip (α β : ℕ) (hβ : 0 < β) (ω t : ℝ) (z : ℤ × ℤ) :
    z ∈ acceptedPointsShifted α β ω t ↔
      (α : ℝ) / (β : ℝ) * ((z.1 : ℝ) - ω) - t / (β : ℝ) ≤ (z.2 : ℝ) ∧
      (z.2 : ℝ) ≤ (α : ℝ) / (β : ℝ) * (z.1 : ℝ) + ω - t / (β : ℝ) := sorry

/-- `C_0 = C`. -/
lemma acceptedPointsShifted_zero (α β : ℕ) (hβ : 0 < β) (ω : ℝ) :
    acceptedPointsShifted α β ω 0 = acceptedPoints α β ω := sorry

/-- `N_0 = N`. -/
lemma levelCount_zero (α β : ℕ) (ω : ℝ) : levelCount α β ω 0 = ⌊ω * α⌋ + ⌊ω * β⌋ + 1 := sorry

/-- `N_t ≥ 0` for `ω ≥ 0`: the chain `⌈t − ωβ⌉ ≤ ⌈t⌉ ≤ ⌊t⌋ + 1 ≤ ⌊t + ωα⌋ + 1`. -/
lemma levelCount_nonneg (α β : ℕ) (ω t : ℝ) (hω : 0 ≤ ω) : 0 ≤ levelCount α β ω t := sorry

/-- Equation `eq:Nt`: `N_t` is the number of integers in `I_t`. -/
theorem card_levels_shifted (α β : ℕ) (ω t : ℝ) :
    Nat.card {r : ℤ // t - ω * β ≤ (r : ℝ) ∧ (r : ℝ) ≤ t + ω * α} =
      (levelCount α β ω t).toNat := sorry

/-- Corollary `cor:offset`, last sentence: if `N_t = 0`, then `C_t = ∅`. -/
theorem acceptedPointsShifted_eq_empty (α β : ℕ) (ω t : ℝ) (h0 : levelCount α β ω t ≤ 0) :
    acceptedPointsShifted α β ω t = ∅ := sorry

/-- **Corollary `cor:offset` of the paper, multiset convention.**  Formula `eq:formula` holds
for the shifted window with `N_t` in place of `N`.  An enumeration `e` exists if and only if
`N_t ≥ 1` (`exists_shifted_enumeration`, `acceptedPointsShifted_eq_empty`). -/
theorem main_theorem_shifted (α β : ℕ) (h : Nat.Coprime α β) (ω t : ℝ)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t})
    (he : Monotone (fun i => ptilde α β (e i))) :
    HasPeriodLength (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))
      (if (α ^ 2 + β ^ 2) ∣ (levelCount α β ω t).toNat then
        (levelCount α β ω t).toNat / (α ^ 2 + β ^ 2)
       else (levelCount α β ω t).toNat) := sorry

/-- **Corollary `cor:offset` of the paper, set convention.** -/
theorem set_main_theorem_shifted (α β : ℕ) (h : Nat.Coprime α β) (ω t : ℝ)
    (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPointsShifted α β ω t) :
    HasPeriodLength (fun i => s (i + 1) - s i)
      (if (levelCount α β ω t).toNat < α ^ 2 + β ^ 2 then (levelCount α β ω t).toNat
       else 1) := sorry

/-- An enumeration as in `main_theorem_shifted` exists if `N_t ≥ 1`. -/
theorem exists_shifted_enumeration (α β : ℕ) (h : Nat.Coprime α β) (ω t : ℝ)
    (hN : 1 ≤ levelCount α β ω t) :
    ∃ e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t},
      Monotone (fun i => ptilde α β (e i)) := sorry

/-- An enumeration as in `set_main_theorem_shifted` exists if `N_t ≥ 1`. -/
theorem exists_shifted_set_enumeration (α β : ℕ) (h : Nat.Coprime α β) (ω t : ℝ)
    (hN : 1 ≤ levelCount α β ω t) :
    ∃ s : ℤ → ℤ, StrictMono s ∧
      Set.range s = ptilde α β '' acceptedPointsShifted α β ω t := sorry
-- @end shifted

-- @begin corollaries
/-- `L` is the multiset period length `λ_multiset` of the set `S` of lattice points: the
minimal period of the gap sequence of every nondecreasing enumeration of `S`.  If `S` has no
such enumeration (for example `S = ∅`), the predicate holds for every `L`, so it says
something only together with an existence theorem for the enumeration:
`exists_strip_enumeration` for the strip, `exists_levels_enumeration` (`Levels.lean`) and
`exists_shifted_enumeration` (`Shifted.lean`). -/
def IsMultisetPeriodOf (α β : ℕ) (S : Set (ℤ × ℤ)) (L : ℕ) : Prop :=
  ∀ e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}, Monotone (fun i => ptilde α β (e i)) →
    HasPeriodLength (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i)) L

/-- `L` is the set period length `λ_set` of `S`: the minimal period of the gap sequence of
every increasing enumeration of the set of projected values of `S`.  If this set has no such
enumeration (for example `S = ∅`), the predicate holds for every `L`, so it says something
only together with an existence theorem for the enumeration:
`exists_strip_set_enumeration` for the strip, `exists_levels_set_enumeration` (`Levels.lean`)
and `exists_shifted_set_enumeration` (`Shifted.lean`). -/
def IsSetPeriodOf (α β : ℕ) (S : Set (ℤ × ℤ)) (L : ℕ) : Prop :=
  ∀ s : ℤ → ℤ, StrictMono s → Set.range s = ptilde α β '' S →
    HasPeriodLength (fun i => s (i + 1) - s i) L

/-- The right-hand side of formula `eq:formula`. -/
noncomputable def multisetPeriod (α β : ℕ) (ω : ℝ) : ℕ :=
  if (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat then
    (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat / (α ^ 2 + β ^ 2)
  else (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat

/-- The right-hand side of formula `eq:setformula`. -/
noncomputable def setPeriod (α β : ℕ) (ω : ℝ) : ℕ :=
  if (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2 then (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat else 1

/-- Theorem `thm:main`: `λ_multiset` exists, is unique, and is given by `eq:formula`. -/
theorem isMultisetPeriodOf_iff (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) (L : ℕ) :
    IsMultisetPeriodOf α β (acceptedPoints α β ω) L ↔ L = multisetPeriod α β ω := sorry

/-- Theorem `thm:setperiod`: `λ_set` exists, is unique, and is given by `eq:setformula`. -/
theorem isSetPeriodOf_iff (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) (L : ℕ) :
    IsSetPeriodOf α β (acceptedPoints α β ω) L ↔ L = setPeriod α β ω := sorry

/-- **Proposition `prop:generic_period`.** -/
theorem prop_generic_period (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h_ω : 0 ≤ ω)
    (hdvd : ¬ (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) :
    IsMultisetPeriodOf α β (acceptedPoints α β ω) (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat := sorry

/-- **Theorem `thm:degenerate`.** -/
theorem thm_degenerate (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h_ω : 0 ≤ ω)
    (hdvd : (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) :
    IsMultisetPeriodOf α β (acceptedPoints α β ω)
      ((⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat / (α ^ 2 + β ^ 2)) := sorry

/-- The degenerate case at the boundary `N = D`: then `λ = N / D = 1` (Remark `rem:boundary`,
"The boundary case `N = D`, i.e. `N / D = 1`, gives `λ_multiset = 1`", and the last clause of
Remark `rem:degenerate_small`). -/
theorem multiset_period_eq_one_of_eq (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat = α ^ 2 + β ^ 2) :
    IsMultisetPeriodOf α β (acceptedPoints α β ω) 1 := sorry

/-- **Corollary `cor:setlemultiset`.**  `λ_set ∣ λ_multiset`, `λ_set ≤ λ_multiset`, with
equality if and only if `N ≤ D`. -/
theorem cor_setlemultiset (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h_ω : 0 ≤ ω)
    (Lm Ls : ℕ) (hm : IsMultisetPeriodOf α β (acceptedPoints α β ω) Lm)
    (hs : IsSetPeriodOf α β (acceptedPoints α β ω) Ls) :
    Ls ∣ Lm ∧ Ls ≤ Lm ∧ (Ls = Lm ↔ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ≤ α ^ 2 + β ^ 2) := sorry

/-- **Proof of Corollary `cor:setlemultiset`** ("In every case
`λ_set ∈ {1, λ_multiset}`").  For `ω ≥ 0`, the set period length of the strip is `1` or the
multiset period length. -/
theorem set_period_eq_one_or_eq_multiset (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) (Lm Ls : ℕ) (hm : IsMultisetPeriodOf α β (acceptedPoints α β ω) Lm)
    (hs : IsSetPeriodOf α β (acceptedPoints α β ω) Ls) : Ls = 1 ∨ Ls = Lm := sorry

/-- **Corollary `cor:finite`.**  The multiset period length is finite, and at most `N`. -/
theorem cor_finite (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h_ω : 0 ≤ ω) :
    ∃ L : ℕ, L ≤ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ∧
      IsMultisetPeriodOf α β (acceptedPoints α β ω) L := sorry

/-- Corollary `cor:finite` for the set convention. -/
theorem cor_finite_set (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h_ω : 0 ≤ ω) :
    ∃ L : ℕ, L ≤ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ∧
      IsSetPeriodOf α β (acceptedPoints α β ω) L := sorry

/-- **Corollary `cor:omega1`.**  For `ω = 1`, `λ = Λ = α + β + 1`. -/
theorem cor_omega1 (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β) :
    IsMultisetPeriodOf α β (acceptedPoints α β 1) (α + β + 1) := sorry

/-- **Proof of Corollary `cor:small_omega`** ("`⌊ωα⌋ ≤ α − 1` and `⌊ωβ⌋ ≤ β − 1`, so
`N ≤ α + β − 1 < Λ`.  Since `α + β − 1 < α² + β² = D` for all `α, β ≥ 1`, we have
`N < D`").  The hypothesis is `ω < 1`; no lower bound on `ω` is needed. -/
theorem levelNumber_lt_of_lt_one (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) (ω : ℝ) (h1 : ω < 1) :
    ⌊ω * α⌋ ≤ (α : ℤ) - 1 ∧ ⌊ω * β⌋ ≤ (β : ℤ) - 1 ∧
      (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ≤ α + β - 1 ∧ α + β - 1 < α + β + 1 ∧
      α + β - 1 < α ^ 2 + β ^ 2 ∧ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2 := sorry

/-- **Corollary `cor:small_omega`.**  If `0 ≤ ω < 1`, then `λ < Λ`. -/
theorem cor_small_omega (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β) (ω : ℝ)
    (h0 : 0 ≤ ω) (h1 : ω < 1) (L : ℕ)
    (hL : IsMultisetPeriodOf α β (acceptedPoints α β ω) L) : L < α + β + 1 := sorry

/-- **Proof of Corollary `cor:small_omega`, last step** ("we have `N < D`, hence `D ∤ N` and
`λ = N < Λ`").  For `0 ≤ ω < 1` the number `N` of levels is not a multiple of `D`, it is the
multiset period length, and it is less than `Λ = α + β + 1`. -/
theorem cor_small_omega_eq (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β) (ω : ℝ)
    (h0 : 0 ≤ ω) (h1 : ω < 1) :
    ¬ (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ∧
      IsMultisetPeriodOf α β (acceptedPoints α β ω) (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ∧
      (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α + β + 1 := sorry

/-- **Corollary `cor:medium_omega`.**  If `1 ≤ ω` and `D ∤ N`, then `λ ≥ Λ`.  (The paper
states this for `1 < ω < 2`; neither the strictness nor the upper bound is needed.) -/
theorem cor_medium_omega (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h1 : 1 ≤ ω)
    (hdvd : ¬ (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) (L : ℕ)
    (hL : IsMultisetPeriodOf α β (acceptedPoints α β ω) L) : α + β + 1 ≤ L := sorry

/-- The remark after Corollary `cor:medium_omega`: the condition `D ∤ N` cannot be dropped.
For `(α, β, ω) = (2, 1, 3/2)` one has `1 < ω < 2` and `N = 5 = D`, so `D ∣ N`, and
`λ = N / D = 1`, which is less than `Λ = α + β + 1 = 4`. -/
theorem cor_medium_omega_sharp :
    (1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2 ∧
      (⌊(3 / 2 : ℝ) * (2 : ℕ)⌋ + ⌊(3 / 2 : ℝ) * (1 : ℕ)⌋ + 1).toNat = 2 ^ 2 + 1 ^ 2 ∧
      IsMultisetPeriodOf 2 1 (acceptedPoints 2 1 (3 / 2)) 1 ∧ 1 < 2 + 1 + 1 := sorry

/-- **Corollary `cor:large_omega`.**  If `ω ≥ 2` and `D ∤ N`, then `λ > Λ`. -/
theorem cor_large_omega (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h2 : 2 ≤ ω)
    (hdvd : ¬ (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) (L : ℕ)
    (hL : IsMultisetPeriodOf α β (acceptedPoints α β ω) L) : α + β + 1 < L := sorry

/-- **Remark `rem:degenerate_small`.**  The condition `D ∤ N` in Corollary `cor:large_omega`
cannot be dropped either.  For the parameters `(α, β, ω) = (2, 1, 3)` of Example
`ex:degenerate` one has `ω ≥ 2` and `N = 10 = 2 D`, so `D ∣ N`, and `λ = N / D = 2`, which is
less than `Λ = α + β + 1 = 4`.  The case `D ∣ N` excluded in Corollaries `cor:medium_omega`
and `cor:large_omega` is the degenerate case of Theorem `thm:degenerate` (`thm_degenerate`),
which gives `λ = N / D`, in particular `λ = 1` for `N = D` (`multiset_period_eq_one_of_eq`). -/
theorem cor_large_omega_sharp :
    (2 : ℝ) ≤ 3 ∧
      (⌊(3 : ℝ) * (2 : ℕ)⌋ + ⌊(3 : ℝ) * (1 : ℕ)⌋ + 1).toNat = 2 * (2 ^ 2 + 1 ^ 2) ∧
      IsMultisetPeriodOf 2 1 (acceptedPoints 2 1 3) 2 ∧ 2 < 2 + 1 + 1 := sorry

/-- **Section 7.1, preamble, case `N ≤ D`** ("For `N ≤ D` one has `λ_set = λ_multiset`, so
the statements below hold verbatim for `λ_set`"), in general form: for `N ≤ D` a number is
the set period length if and only if it is the multiset period length.  Hence a statement about
`λ_multiset` at such parameters is the same statement about `λ_set`.  Both predicates are
not vacuous (`exists_strip_enumeration`, `exists_strip_set_enumeration`). -/
theorem isSetPeriodOf_iff_isMultisetPeriodOf (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (ω : ℝ) (h_ω : 0 ≤ ω) (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ≤ α ^ 2 + β ^ 2) (L : ℕ) :
    IsSetPeriodOf α β (acceptedPoints α β ω) L ↔
      IsMultisetPeriodOf α β (acceptedPoints α β ω) L := sorry

/-- **Section 7.1, preamble, case `N > D`** ("For `N > D` one has `λ_set = 1 < Λ`, so the
finiteness statement (Corollary `cor:finite`) still holds, but the conclusions of Corollaries
`cor:omega1`, `cor:medium_omega` and `cor:large_omega` fail for `λ_set`").  If `N ≥ D`, then
`λ_set = 1 < Λ`; the statement includes the boundary `N = D`.  Hence, wherever `N > D`, none
of the conclusions `λ = Λ` (Corollary `cor:omega1`), `λ ≥ Λ` (Corollary `cor:medium_omega`)
and `λ > Λ` (Corollary `cor:large_omega`) holds for `λ_set`.  The finiteness statement holds
in both conventions (`cor_finite_set`). -/
theorem set_period_eq_one_of_ge (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hDN : α ^ 2 + β ^ 2 ≤ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) (L : ℕ)
    (hL : IsSetPeriodOf α β (acceptedPoints α β ω) L) : L = 1 ∧ L < α + β + 1 := sorry

/-- **Section 7.1, preamble** ("For `ω < 2` one has `⌊ωα⌋ ≤ 2α − 1` and `⌊ωβ⌋ ≤ 2β − 1`, so
`N ≤ 2α + 2β − 1 = D + 1 − (α − 1)² − (β − 1)²`"). -/
theorem levelNumber_le_of_lt_two (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) (ω : ℝ) (h2 : ω < 2) :
    ⌊ω * α⌋ ≤ 2 * (α : ℤ) - 1 ∧ ⌊ω * β⌋ ≤ 2 * (β : ℤ) - 1 ∧
      ((⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat : ℤ) ≤ 2 * α + 2 * β - 1 ∧
      (2 * α + 2 * β - 1 : ℤ) =
        ((α ^ 2 + β ^ 2 : ℕ) : ℤ) + 1 - ((α : ℤ) - 1) ^ 2 - ((β : ℤ) - 1) ^ 2 := sorry

/-- **Section 7.1, preamble** ("which is at most `D` unless `α = β = 1`").  The bound
`2α + 2β − 1` of `levelNumber_le_of_lt_two` is at most `D` if and only if
`(α, β) ≠ (1, 1)`; this holds for all natural numbers `α` and `β`. -/
theorem two_mul_add_two_mul_sub_one_le_sq_add_sq_iff (α β : ℕ) :
    2 * (α : ℤ) + 2 * β - 1 ≤ ((α ^ 2 + β ^ 2 : ℕ) : ℤ) ↔ ¬ (α = 1 ∧ β = 1) := sorry

/-- **Section 7.1, preamble.**  Hence, for `ω < 2` and `(α, β) ≠ (1, 1)`, one has
`N ≤ D`. -/
theorem levelNumber_le_sq_add_sq_of_lt_two (α β : ℕ) (hα : 0 < α) (hβ : 0 < β)
    (hne : ¬ (α = 1 ∧ β = 1)) (ω : ℝ) (h2 : ω < 2) :
    (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ≤ α ^ 2 + β ^ 2 := sorry

/-- **Section 7.1, preamble** ("For `α = β = 1` one has `N = 2⌊ω⌋ + 1` and `D = 2`, so
`D ∤ N`, and `N > D` exactly when `ω ≥ 1`"). -/
theorem levelNumber_slope_one (ω : ℝ) (h_ω : 0 ≤ ω) :
    ((⌊ω * (1 : ℕ)⌋ + ⌊ω * (1 : ℕ)⌋ + 1).toNat : ℤ) = 2 * ⌊ω⌋ + 1 ∧
      ¬ (1 ^ 2 + 1 ^ 2) ∣ (⌊ω * (1 : ℕ)⌋ + ⌊ω * (1 : ℕ)⌋ + 1).toNat ∧
      (1 ^ 2 + 1 ^ 2 < (⌊ω * (1 : ℕ)⌋ + ⌊ω * (1 : ℕ)⌋ + 1).toNat ↔ 1 ≤ ω) := sorry

/-- **Corollary `cor:small_omega` for the set convention** (Section 7.1, preamble:
"Corollary `cor:small_omega` holds for `λ_set` without exception").  If `0 ≤ ω < 1`, then
`λ_set < Λ`.  The condition `N ≤ D` is not a hypothesis: `N < D` holds for all `0 ≤ ω < 1`
(`levelNumber_lt_of_lt_one`, from the proof of Corollary `cor:small_omega`). -/
theorem cor_small_omega_set (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β) (ω : ℝ)
    (h0 : 0 ≤ ω) (h1 : ω < 1) (L : ℕ)
    (hL : IsSetPeriodOf α β (acceptedPoints α β ω) L) : L < α + β + 1 := sorry

/-- **Corollary `cor:omega1` for the set convention** (Section 7.1, preamble: "Corollaries
`cor:omega1` and `cor:medium_omega` hold for `λ_set` exactly when `(α, β) ≠ (1, 1)`").  For
`ω = 1` and `(α, β) ≠ (1, 1)`, `λ_set = Λ = α + β + 1`.  For `α = β = 1` the statement fails
(`cor_omega1_set_fails`). -/
theorem cor_omega1_set (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β)
    (hne : ¬ (α = 1 ∧ β = 1)) :
    IsSetPeriodOf α β (acceptedPoints α β 1) (α + β + 1) := sorry

/-- **Section 7.1, preamble: Corollary `cor:omega1` fails for `λ_set` if `α = β = 1`.**
For `α = β = 1` and `ω = 1` one has `N = 3 > D = 2`, so `λ_set = 1`, and `λ_set` is not
`Λ = 3` (whereas `λ_multiset = 3` by `cor_omega1`). -/
theorem cor_omega1_set_fails :
    IsSetPeriodOf 1 1 (acceptedPoints 1 1 1) 1 ∧
      ¬ IsSetPeriodOf 1 1 (acceptedPoints 1 1 1) (1 + 1 + 1) := sorry

/-- **Corollary `cor:medium_omega` for the set convention, case `N ≤ D`** (Section 7.1,
preamble: "the statements below hold verbatim for `λ_set`").  If `1 ≤ ω` and `N < D`, then
`λ_set ≥ Λ`.  The hypothesis `N < D` says `N ≤ D` and `D ∤ N`; as in `cor_medium_omega`,
the upper bound `ω < 2` is not needed. -/
theorem cor_medium_omega_set (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h1 : 1 ≤ ω)
    (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2) (L : ℕ)
    (hL : IsSetPeriodOf α β (acceptedPoints α β ω) L) : α + β + 1 ≤ L := sorry

/-- **Corollary `cor:medium_omega` for the set convention, for `ω < 2`** (Section 7.1,
preamble: "Corollaries `cor:omega1` and `cor:medium_omega` hold for `λ_set` exactly when
`(α, β) ≠ (1, 1)`").  If `1 ≤ ω < 2`, `(α, β) ≠ (1, 1)` and `D ∤ N`, then `λ_set ≥ Λ`.  For
`α = β = 1` the statement fails (`cor_medium_omega_set_fails`).  (The paper states Corollary
`cor:medium_omega` for `1 < ω < 2`; the strictness of the lower bound is not needed.) -/
theorem cor_medium_omega_set_of_lt_two (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α)
    (hβ : 0 < β) (hne : ¬ (α = 1 ∧ β = 1)) (ω : ℝ) (h1 : 1 ≤ ω) (h2 : ω < 2)
    (hdvd : ¬ (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) (L : ℕ)
    (hL : IsSetPeriodOf α β (acceptedPoints α β ω) L) : α + β + 1 ≤ L := sorry

/-- **Section 7.1, preamble: Corollary `cor:medium_omega` fails for `λ_set` if
`α = β = 1`.**  For `α = β = 1` and `ω = 3/2` one has `1 < ω < 2`, `N = 3` and `D = 2`, so
`D ∤ N`; but `N > D` and `λ_set = 1 < 3 = Λ` (whereas `λ_multiset = 3 ≥ Λ` by
`cor_medium_omega`). -/
theorem cor_medium_omega_set_fails :
    ¬ (1 ^ 2 + 1 ^ 2) ∣ (⌊(3 / 2 : ℝ) * (1 : ℕ)⌋ + ⌊(3 / 2 : ℝ) * (1 : ℕ)⌋ + 1).toNat ∧
      IsSetPeriodOf 1 1 (acceptedPoints 1 1 (3 / 2)) 1 := sorry

/-- **Corollary `cor:large_omega` for the set convention** (Section 7.1, preamble:
"Corollary `cor:large_omega` holds for `λ_set` only under the stronger hypothesis `N < D` in
place of `D ∤ N`").  If `ω ≥ 2` and `N < D`, then `λ_set > Λ`.  The hypothesis `D ∤ N` of
the corollary follows from `N < D`; without `N < D` the statement fails
(`cor_large_omega_set_fails`). -/
theorem cor_large_omega_set (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h2 : 2 ≤ ω)
    (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2) (L : ℕ)
    (hL : IsSetPeriodOf α β (acceptedPoints α β ω) L) : α + β + 1 < L := sorry

/-- **Section 7.1, preamble: Corollary `cor:large_omega` fails for `λ_set` without
`N < D`.**  For `(α, β, ω) = (3, 4, 4)`, the parameters of Example `ex:set_gt`, one has
`ω ≥ 2`, `N = 29` and `D = 25`, so `D ∤ N`; but `N > D` and `λ_set = 1 < 8 = Λ` (whereas
`λ_multiset = 29 > Λ` by `cor_large_omega`). -/
theorem cor_large_omega_set_fails :
    ¬ (3 ^ 2 + 4 ^ 2) ∣ (⌊(4 : ℝ) * (3 : ℕ)⌋ + ⌊(4 : ℝ) * (4 : ℕ)⌋ + 1).toNat ∧
      IsSetPeriodOf 3 4 (acceptedPoints 3 4 4) 1 := sorry
-- @end corollaries

-- @begin farey
/-- The Farey sequence of order `N`, as a set: the rationals in `[0, 1]` whose reduced
denominator is at most `N`. -/
def fareySet (N : ℕ) : Set ℚ := {r | 0 ≤ r ∧ r ≤ 1 ∧ r.den ≤ N}

/-- `q < q'` are consecutive terms of the Farey sequence of order `N`. -/
def FareyConsecutive (N : ℕ) (q q' : ℚ) : Prop :=
  q ∈ fareySet N ∧ q' ∈ fareySet N ∧ q < q' ∧ ∀ r : ℚ, r.den ≤ N → ¬ (q < r ∧ r < q')

/-- The definition agrees with "no term of the Farey sequence lies strictly between". -/
lemma fareyConsecutive_iff (N : ℕ) (q q' : ℚ) :
    FareyConsecutive N q q' ↔
      q ∈ fareySet N ∧ q' ∈ fareySet N ∧ q < q' ∧ ∀ r ∈ fareySet N, ¬ (q < r ∧ r < q') := sorry

/-- Hardy–Wright, Theorem 28: consecutive Farey fractions `a/b < a'/b'` satisfy
`a'b − ab' = 1` (first half of equation `eq:farey`). -/
theorem FareyConsecutive.det_eq_one {N : ℕ} {q q' : ℚ} (h : FareyConsecutive N q q') :
    q'.num * q.den - q.num * q'.den = 1 := sorry

/-- Hardy–Wright, Theorem 30: consecutive Farey fractions of order `N` satisfy `b + b' > N`
(second half of equation `eq:farey`). -/
theorem FareyConsecutive.lt_den_add_den {N : ℕ} {q q' : ℚ} (h : FareyConsecutive N q q') :
    N < q.den + q'.den := sorry

/-- A rational in `(0, 1)` that is not in the Farey sequence of order `N` lies strictly
between two consecutive terms. -/
theorem exists_fareyConsecutive {N : ℕ} (hN : 0 < N) {x : ℚ} (h0 : 0 < x) (h1 : x < 1)
    (hx : N < x.den) : ∃ q q' : ℚ, FareyConsecutive N q q' ∧ q < x ∧ x < q' := sorry

/-- Converse of Theorems 28 and 30: two terms with `a'b − ab' = 1` and `b + b' > N` are
consecutive in the Farey sequence of order `N`. -/
theorem fareyConsecutive_of_det {N : ℕ} {q q' : ℚ} (hq : q ∈ fareySet N) (hq' : q' ∈ fareySet N)
    (hdet : q'.num * q.den - q.num * q'.den = 1) (hden : N < q.den + q'.den) :
    FareyConsecutive N q q' := sorry
-- @end farey

-- @begin gap_defs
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
    0 < fareyGamma m D q := sorry

/-- Corollary `cor:gapvalues` (a): `γ' > 0`, because `m / D < a' / b'`. -/
lemma fareyGamma'_pos {m D : ℕ} (hD : 0 < D) {q' : ℚ} (hq' : (m : ℚ) / D < q') :
    0 < fareyGamma' m D q' := sorry

/-- Equation `eq:gammasum`: `b'γ + bγ' = D`. -/
theorem fareyGamma_sum {N m D : ℕ} {q q' : ℚ} (hF : FareyConsecutive N q q') :
    (q'.den : ℤ) * fareyGamma m D q + (q.den : ℤ) * fareyGamma' m D q' = D := sorry

/-- Remark `rem:gapvalues`: `m = a'γ + aγ'`. -/
theorem fareyGamma_m {N m D : ℕ} {q q' : ℚ} (hF : FareyConsecutive N q q') :
    q'.num * fareyGamma m D q + q.num * fareyGamma' m D q' = m := sorry

/-- The three multiplicities of `gapBlockLt` add up to `N`. -/
lemma card_gapBlockLt {N m D : ℕ} {q q' : ℚ} (hF : FareyConsecutive N q q') :
    Multiset.card (gapBlockLt N m D q q') = N := sorry

/-- Remark `rem:gapvalues`: `γ = γ'` exactly when `D = b + b'`. -/
theorem fareyGamma_eq_iff {N m D : ℕ} (hmD : Nat.Coprime m D) {q q' : ℚ}
    (hF : FareyConsecutive N q q') (hq : q < (m : ℚ) / D) (hq' : (m : ℚ) / D < q') :
    fareyGamma m D q = fareyGamma' m D q' ↔ D = q.den + q'.den := sorry

/-- Remark `rem:gapvalues` ("a common value of `γ` and `γ'` divides `gcd(m, D)`"): if
`γ = γ'`, this number divides `m = a'γ + aγ'` and `D = b'γ + bγ'`, hence `gcd(m, D)`. -/
theorem fareyGamma_dvd_gcd_of_eq {N m D : ℕ} {q q' : ℚ} (hF : FareyConsecutive N q q')
    (heq : fareyGamma m D q = fareyGamma' m D q') :
    fareyGamma m D q ∣ ((Nat.gcd m D : ℕ) : ℤ) := sorry

/-- Remark `rem:gapvalues`: if `γ = γ'`, then `γ = γ' = 1`. -/
theorem fareyGamma_eq_one_of_eq {N m D : ℕ} (hmD : Nat.Coprime m D) {q q' : ℚ}
    (hF : FareyConsecutive N q q') (hq : q < (m : ℚ) / D) (hq' : (m : ℚ) / D < q')
    (heq : fareyGamma m D q = fareyGamma' m D q') : fareyGamma m D q = 1 := sorry

/-- Corollary `cor:gapvalues` (a), last sentence: if `γ = γ'`, the first two counts add up. -/
lemma gapBlockLt_of_gamma_eq {N m D : ℕ} {q q' : ℚ} (hF : FareyConsecutive N q q')
    (heq : fareyGamma m D q = fareyGamma' m D q') :
    gapBlockLt N m D q q' =
      Multiset.replicate (2 * N - q.den - q'.den) (fareyGamma m D q) +
        Multiset.replicate (q.den + q'.den - N) (2 * fareyGamma m D q) := sorry

/-- Corollary `cor:gapvalues` (a), first sentence: `m / D` lies strictly between two
consecutive terms of the Farey sequence of order `N < D`. -/
theorem exists_farey_of_unit {D : ℕ} [NeZero D] (u : (ZMod D)ˣ) {N : ℕ} (hN : 0 < N)
    (hND : N < D) :
    ∃ q q' : ℚ, FareyConsecutive N q q' ∧ q < ((u : ZMod D).val : ℚ) / D ∧
      ((u : ZMod D).val : ℚ) / D < q' := sorry

/-- The `N` gaps of a block sum to `s (i + N) − s i = D`: the sum telescopes, and
`s (i + N) = s i + D` for every number `N` of levels (`IsWindowEnum.add_N`). -/
lemma sum_gapBlock {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowEnum D u r0 N s) (i : ℤ) : (gapBlock s i N).sum = D := sorry

/-- **Corollary `cor:gapvalues` (b), multiset convention, for an arbitrary window.**  If
`N ≥ D`, every block of `N` consecutive gaps consists of `D` ones and `N − D` zeros. -/
theorem window_gap_values_ge {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hDN : D ≤ N) (hs : IsWindowEnum D u r0 N s) (i : ℤ) :
    gapBlock s i N = Multiset.replicate D 1 + Multiset.replicate (N - D) 0 := sorry

/-- **Corollary `cor:gapvalues` (b), set convention, for an arbitrary window.** -/
theorem window_set_gap_eq_one {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hDN : D ≤ N) (hs : IsWindowSetEnum D u r0 N s) (i : ℤ) : s (i + 1) - s i = 1 := sorry

/-- Proof of Corollary `cor:gapvalues` (b) ("Each interval `[kD, (k+1)D)` contains exactly
`N` entries of the sorted multiset"): every half-open interval `[p, p + D)` contains exactly
`N` entries of the enumeration, counted with multiplicity. -/
theorem window_ncard_Ico {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hs : IsWindowEnum D u r0 N s) (p : ℤ) :
    {i : ℤ | p ≤ s i ∧ s i < p + D}.ncard = N := sorry
-- @end gap_defs

-- @begin gap_core
/-- **Corollary `cor:gapvalues` (a) for an arbitrary window.**  Let `N < D`, and let
`a/b < m/D < a'/b'` be the neighbours of `m/D` in the Farey sequence of order `N`, where
`m` represents the unit `u`.  Then every block of `N` consecutive gaps consists of `N − b`
gaps `γ`, `N − b'` gaps `γ'` and `b + b' − N` gaps `γ + γ'`. -/
theorem window_gap_values_lt {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hND : N < D) {q q' : ℚ} (hF : FareyConsecutive N q q')
    (hq : q < ((u : ZMod D).val : ℚ) / D) (hq' : ((u : ZMod D).val : ℚ) / D < q')
    (hs : IsWindowSetEnum D u r0 N s) (i : ℤ) :
    gapBlock s i N = gapBlockLt N (u : ZMod D).val D q q' := sorry
-- @end gap_core

-- @begin gap_strip
/-- Remark `rem:gapvalues`: the gap values that occur.  They are `γ` (if the count `N − b` is
positive), `γ'` (if the count `N − b'` is positive) and `γ + γ'`, which always occurs. -/
theorem window_gap_range_lt {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ} {s : ℤ → ℤ}
    (hND : N < D) {q q' : ℚ} (hF : FareyConsecutive N q q')
    (hq : q < ((u : ZMod D).val : ℚ) / D) (hq' : ((u : ZMod D).val : ℚ) / D < q')
    (hs : IsWindowSetEnum D u r0 N s) :
    Set.range (fun i => s (i + 1) - s i) =
      {x : ℤ | (x = fareyGamma (u : ZMod D).val D q ∧ q.den < N) ∨
        (x = fareyGamma' (u : ZMod D).val D q' ∧ q'.den < N) ∨
        x = fareyGamma (u : ZMod D).val D q + fareyGamma' (u : ZMod D).val D q'} := sorry

/-- The three-distance theorem for the window: at most three distinct gap values.  The remark
states this for Part (a), that is, for `N < D`; for `N ≥ D` all gaps are equal by Part (b),
so no hypothesis on `N` is needed. -/
theorem window_gap_range_ncard_le_three {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowSetEnum D u r0 N s) :
    (Set.range (fun i => s (i + 1) - s i)).ncard ≤ 3 := sorry

/-- The three-distance theorem for the window, multiset convention: at most three distinct gap
values.  Below `D` levels a multiset enumeration is a set enumeration; for `N ≥ D` the gaps
are `0` and `1` by Part (b). -/
theorem window_gap_range_ncard_le_three_multiset {D : ℕ} [NeZero D] {u : (ZMod D)ˣ}
    {r0 N : ℕ} {s : ℤ → ℤ} (hs : IsWindowEnum D u r0 N s) :
    (Set.range (fun i => s (i + 1) - s i)).ncard ≤ 3 := sorry

/-- Remark `rem:gapvalues`: three distinct gap values occur exactly when both counts `N − b`
and `N − b'` are positive and `γ ≠ γ'`. -/
theorem window_gap_range_ncard_eq_three_iff {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hND : N < D) {q q' : ℚ} (hF : FareyConsecutive N q q')
    (hq : q < ((u : ZMod D).val : ℚ) / D) (hq' : ((u : ZMod D).val : ℚ) / D < q')
    (hs : IsWindowSetEnum D u r0 N s) :
    (Set.range (fun i => s (i + 1) - s i)).ncard = 3 ↔
      q.den < N ∧ q'.den < N ∧
        fareyGamma (u : ZMod D).val D q ≠ fareyGamma' (u : ZMod D).val D q' := sorry

/-- Remark `rem:gapvalues` ("Fewer than three distinct values occur exactly when a count
`N − b` or `N − b'` vanishes or `γ = γ'`"). -/
theorem window_gap_range_ncard_lt_three_iff {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hND : N < D) {q q' : ℚ} (hF : FareyConsecutive N q q')
    (hq : q < ((u : ZMod D).val : ℚ) / D) (hq' : ((u : ZMod D).val : ℚ) / D < q')
    (hs : IsWindowSetEnum D u r0 N s) :
    (Set.range (fun i => s (i + 1) - s i)).ncard < 3 ↔
      N - q.den = 0 ∨ N - q'.den = 0 ∨
        fareyGamma (u : ZMod D).val D q = fareyGamma' (u : ZMod D).val D q' := sorry

/-- Remark `rem:gapvalues` ("at most three distinct gap values occur, and if there are three,
the largest is the sum of the other two"): if three distinct gap values occur, they are `x`,
`y` and `x + y` for two different positive integers `x` and `y`.  No hypothesis on `N` is
needed: three distinct values occur only for `N < D`. -/
theorem window_gap_range_three_values {D : ℕ} [NeZero D] {u : (ZMod D)ˣ} {r0 N : ℕ}
    {s : ℤ → ℤ} (hs : IsWindowSetEnum D u r0 N s)
    (h3 : (Set.range (fun i => s (i + 1) - s i)).ncard = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      Set.range (fun i => s (i + 1) - s i) = {x, y, x + y} := sorry

/-- Remark `rem:gapvalues`, multiset convention: if three distinct gap values occur, they are
`x`, `y` and `x + y` for two different positive integers `x` and `y`. -/
theorem window_gap_range_three_values_multiset {D : ℕ} [NeZero D] {u : (ZMod D)ˣ}
    {r0 N : ℕ} {s : ℤ → ℤ} (hs : IsWindowEnum D u r0 N s)
    (h3 : (Set.range (fun i => s (i + 1) - s i)).ncard = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      Set.range (fun i => s (i + 1) - s i) = {x, y, x + y} := sorry

/-- The representative `m ∈ {0, …, D − 1}` of `−αβ⁻¹` modulo `D` (Section 4.4). -/
def mRep (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] : ℕ :=
  ((multiplier α β h : (ZMod (α ^ 2 + β ^ 2))ˣ) : ZMod (α ^ 2 + β ^ 2)).val

/-- `m β ≡ −α (mod D)`. -/
theorem mRep_mul_beta (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] :
    ((mRep α β h : ℕ) : ZMod (α ^ 2 + β ^ 2)) * (β : ZMod (α ^ 2 + β ^ 2)) =
      -(α : ZMod (α ^ 2 + β ^ 2)) := sorry

/-- `m` is the only number below `D` with `m β ≡ −α (mod D)`; used to evaluate `mRep`. -/
theorem mRep_eq_of_mul_beta (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] (m : ℕ)
    (hm : m < α ^ 2 + β ^ 2)
    (hmul : ((m : ℕ) : ZMod (α ^ 2 + β ^ 2)) * (β : ZMod (α ^ 2 + β ^ 2)) =
      -(α : ZMod (α ^ 2 + β ^ 2))) : mRep α β h = m := sorry

/-- Section 7.3: `m < D`. -/
theorem mRep_lt (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] :
    mRep α β h < α ^ 2 + β ^ 2 := sorry

/-- Proof of Corollary `cor:gapvalues` (a) and Remark `rem:gapvalues`: `gcd(m, D) = 1`. -/
theorem mRep_coprime (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] :
    Nat.Coprime (mRep α β h) (α ^ 2 + β ^ 2) := sorry

/-- Section 7.3: `m ≥ 1` for `α, β ≥ 1`; with `mRep_lt`, `m ∈ {1, …, D − 1}`. -/
theorem mRep_pos (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β)
    [NeZero (α ^ 2 + β ^ 2)] : 0 < mRep α β h := sorry

/-- Section 7.3 ("let `m ∈ {1, …, D − 1}` be the representative of `−αβ⁻¹` modulo `D`"):
`0 < m < D` for `α, β ≥ 1`. -/
theorem mRep_mem_Ioo (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β)
    [NeZero (α ^ 2 + β ^ 2)] : mRep α β h ∈ Finset.Ioo 0 (α ^ 2 + β ^ 2) := sorry

/-- Corollary `cor:gapvalues` (a), first sentence, for the lattice of the paper: for
`0 < N < D` the fraction `m / D` with `m = mRep α β h` lies strictly between two consecutive
terms of the Farey sequence of order `N`. -/
theorem cor_gapvalues_exists_farey (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    {N : ℕ} (hN : 0 < N) (hND : N < α ^ 2 + β ^ 2) :
    ∃ q q' : ℚ, FareyConsecutive N q q' ∧
      q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) ∧
      (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q' := sorry

/-- Corollary `cor:gapvalues` (a), set convention, for an interval `[a, b]` of levels. -/
theorem cor_gapvalues_lt_set_levels (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (a b : ℤ) (hND : (b + 1 - a).toNat < α ^ 2 + β ^ 2)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    {q q' : ℚ} (hF : FareyConsecutive (b + 1 - a).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' S) (i : ℤ) :
    gapBlock s i (b + 1 - a).toNat =
      gapBlockLt (b + 1 - a).toNat (mRep α β h) (α ^ 2 + β ^ 2) q q' := sorry

/-- Corollary `cor:gapvalues` (a), multiset convention, for an interval `[a, b]` of levels. -/
theorem cor_gapvalues_lt_multiset_levels (α β : ℕ) (h : Nat.Coprime α β)
    [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ) (hND : (b + 1 - a).toNat < α ^ 2 + β ^ 2)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    {q q' : ℚ} (hF : FareyConsecutive (b + 1 - a).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde α β (e j)) i (b + 1 - a).toNat =
      gapBlockLt (b + 1 - a).toNat (mRep α β h) (α ^ 2 + β ^ 2) q q' := sorry

/-- Corollary `cor:gapvalues` (b), set convention, for an interval `[a, b]` of levels. -/
theorem cor_gapvalues_ge_set_levels (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (hDN : α ^ 2 + β ^ 2 ≤ (b + 1 - a).toNat)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' S) (i : ℤ) :
    s (i + 1) - s i = 1 := sorry

/-- Corollary `cor:gapvalues` (b), multiset convention, for an interval `[a, b]` of levels. -/
theorem cor_gapvalues_ge_multiset_levels (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (hDN : α ^ 2 + β ^ 2 ≤ (b + 1 - a).toNat)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde α β (e j)) i (b + 1 - a).toNat =
      Multiset.replicate (α ^ 2 + β ^ 2) 1 +
        Multiset.replicate ((b + 1 - a).toNat - (α ^ 2 + β ^ 2)) 0 := sorry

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
      gapBlockLt (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat (mRep α β h) (α ^ 2 + β ^ 2) q q' := sorry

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
      gapBlockLt (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat (mRep α β h) (α ^ 2 + β ^ 2) q q' := sorry

/-- **Corollary `cor:gapvalues` (b) of the paper, set convention.** -/
theorem cor_gapvalues_ge_set (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hDN : α ^ 2 + β ^ 2 ≤ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat)
    (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPoints α β ω) (i : ℤ) :
    s (i + 1) - s i = 1 := sorry

/-- **Corollary `cor:gapvalues` (b) of the paper, multiset convention.** -/
theorem cor_gapvalues_ge_multiset (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hDN : α ^ 2 + β ^ 2 ≤ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω})
    (he : Monotone (fun i => ptilde α β (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde α β (e j)) i (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat =
      Multiset.replicate (α ^ 2 + β ^ 2) 1 +
        Multiset.replicate ((⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat - (α ^ 2 + β ^ 2)) 0 := sorry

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
      gapBlockLt (levelCount α β ω t).toNat (mRep α β h) (α ^ 2 + β ^ 2) q q' := sorry

/-- Corollary `cor:gapvalues` (a) for a shifted window, multiset convention. -/
theorem cor_gapvalues_lt_multiset_shifted (α β : ℕ) (h : Nat.Coprime α β) (ω t : ℝ)
    [NeZero (α ^ 2 + β ^ 2)] (hND : (levelCount α β ω t).toNat < α ^ 2 + β ^ 2)
    {q q' : ℚ} (hF : FareyConsecutive (levelCount α β ω t).toNat q q')
    (hq : q < (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ))
    (hq' : (mRep α β h : ℚ) / ((α ^ 2 + β ^ 2 : ℕ) : ℚ) < q')
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t})
    (he : Monotone (fun i => ptilde α β (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde α β (e j)) i (levelCount α β ω t).toNat =
      gapBlockLt (levelCount α β ω t).toNat (mRep α β h) (α ^ 2 + β ^ 2) q q' := sorry

/-- Corollary `cor:gapvalues` (b) for a shifted window, set convention. -/
theorem cor_gapvalues_ge_set_shifted (α β : ℕ) (h : Nat.Coprime α β) (ω t : ℝ)
    (hDN : α ^ 2 + β ^ 2 ≤ (levelCount α β ω t).toNat)
    (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPointsShifted α β ω t) (i : ℤ) :
    s (i + 1) - s i = 1 := sorry

/-- Corollary `cor:gapvalues` (b) for a shifted window, multiset convention. -/
theorem cor_gapvalues_ge_multiset_shifted (α β : ℕ) (h : Nat.Coprime α β) (ω t : ℝ)
    (hDN : α ^ 2 + β ^ 2 ≤ (levelCount α β ω t).toNat)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t})
    (he : Monotone (fun i => ptilde α β (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde α β (e j)) i (levelCount α β ω t).toNat =
      Multiset.replicate (α ^ 2 + β ^ 2) 1 +
        Multiset.replicate ((levelCount α β ω t).toNat - (α ^ 2 + β ^ 2)) 0 := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' = 1) := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q'} := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q'} := sorry

/-- Remark `rem:gapvalues` for an interval `[a, b]` of levels, set convention: at most three
distinct gap values occur. -/
theorem rem_gapvalues_ncard_le_three_set_levels (α β : ℕ) (h : Nat.Coprime α β)
    (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' S) :
    (Set.range (fun i => s (i + 1) - s i)).ncard ≤ 3 := sorry

/-- Remark `rem:gapvalues` for an interval `[a, b]` of levels, multiset convention: at most three
distinct gap values occur. -/
theorem rem_gapvalues_ncard_le_three_multiset_levels (α β : ℕ) (h : Nat.Coprime α β)
    (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) :
    (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard ≤ 3 := sorry

/-- Remark `rem:gapvalues` for an interval `[a, b]` of levels, set convention: if three distinct gap
values occur, the largest is the sum of the other two: the values are `x`, `y` and `x + y` for two
different positive integers `x` and `y`. -/
theorem rem_gapvalues_three_values_set_levels (α β : ℕ) (h : Nat.Coprime α β)
    (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' S)
    (h3 : (Set.range (fun i => s (i + 1) - s i)).ncard = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      Set.range (fun i => s (i + 1) - s i) = {x, y, x + y} := sorry

/-- Remark `rem:gapvalues` for an interval `[a, b]` of levels, multiset convention: if three
distinct gap values occur, the largest is the sum of the other two: the values are `x`, `y` and
`x + y` for two different positive integers `x` and `y`. -/
theorem rem_gapvalues_three_values_multiset_levels (α β : ℕ) (h : Nat.Coprime α β)
    (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i)))
    (h3 : (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i)) = {x, y, x + y} := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q'} := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q'} := sorry

/-- Remark `rem:gapvalues` for the strip of Section 2, set convention: at most three distinct gap
values occur. -/
theorem rem_gapvalues_ncard_le_three_set (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (ω : ℝ)
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' acceptedPoints α β ω) :
    (Set.range (fun i => s (i + 1) - s i)).ncard ≤ 3 := sorry

/-- Remark `rem:gapvalues` for the strip of Section 2, multiset convention: at most three distinct
gap values occur. -/
theorem rem_gapvalues_ncard_le_three_multiset (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (ω : ℝ)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω}) (he : Monotone (fun i => ptilde α β (e i))) :
    (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard ≤ 3 := sorry

/-- Remark `rem:gapvalues` for the strip of Section 2, set convention: if three distinct gap values
occur, the largest is the sum of the other two: the values are `x`, `y` and `x + y` for two
different positive integers `x` and `y`. -/
theorem rem_gapvalues_three_values_set (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (ω : ℝ)
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' acceptedPoints α β ω)
    (h3 : (Set.range (fun i => s (i + 1) - s i)).ncard = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      Set.range (fun i => s (i + 1) - s i) = {x, y, x + y} := sorry

/-- Remark `rem:gapvalues` for the strip of Section 2, multiset convention: if three distinct gap
values occur, the largest is the sum of the other two: the values are `x`, `y` and `x + y` for two
different positive integers `x` and `y`. -/
theorem rem_gapvalues_three_values_multiset (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (ω : ℝ)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω}) (he : Monotone (fun i => ptilde α β (e i)))
    (h3 : (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i)) = {x, y, x + y} := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q'} := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q'} := sorry

/-- Remark `rem:gapvalues` for the shifted window of Section 7.2, with `N_t` in place of `N`, set
convention: at most three distinct gap values occur. -/
theorem rem_gapvalues_ncard_le_three_set_shifted (α β : ℕ) (h : Nat.Coprime α β)
    (ω t : ℝ)
    (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPointsShifted α β ω t) :
    (Set.range (fun i => s (i + 1) - s i)).ncard ≤ 3 := sorry

/-- Remark `rem:gapvalues` for the shifted window of Section 7.2, with `N_t` in place of `N`,
multiset convention: at most three distinct gap values occur. -/
theorem rem_gapvalues_ncard_le_three_multiset_shifted (α β : ℕ) (h : Nat.Coprime α β)
    (ω t : ℝ)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t})
    (he : Monotone (fun i => ptilde α β (e i))) :
    (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard ≤ 3 := sorry

/-- Remark `rem:gapvalues` for the shifted window of Section 7.2, with `N_t` in place of `N`, set
convention: if three distinct gap values occur, the largest is the sum of the other two: the values
are `x`, `y` and `x + y` for two different positive integers `x` and `y`. -/
theorem rem_gapvalues_three_values_set_shifted (α β : ℕ) (h : Nat.Coprime α β)
    (ω t : ℝ)
    (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPointsShifted α β ω t)
    (h3 : (Set.range (fun i => s (i + 1) - s i)).ncard = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      Set.range (fun i => s (i + 1) - s i) = {x, y, x + y} := sorry

/-- Remark `rem:gapvalues` for the shifted window of Section 7.2, with `N_t` in place of `N`,
multiset convention: if three distinct gap values occur, the largest is the sum of the other two:
the values are `x`, `y` and `x + y` for two different positive integers `x` and `y`. -/
theorem rem_gapvalues_three_values_multiset_shifted (α β : ℕ) (h : Nat.Coprime α β)
    (ω t : ℝ)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t})
    (he : Monotone (fun i => ptilde α β (e i)))
    (h3 : (Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))).ncard = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      Set.range (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i)) = {x, y, x + y} := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := sorry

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
          fareyGamma' (mRep α β h) (α ^ 2 + β ^ 2) q' := sorry

/-- **Equation `eq:residue`** with the representative `m` of Section 4.4: `c_r ≡ m r (mod D)`,
that is, the residue map `r ↦ c_r = −αβ⁻¹ r` is the multiplication by `m`. -/
lemma c_r_eq_mRep_mul (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] (r : ℤ) :
    c_r α β h r = ((mRep α β h : ℕ) : ZMod (α ^ 2 + β ^ 2)) * (r : ZMod (α ^ 2 + β ^ 2)) := sorry
-- @end gap_strip

-- @begin remarks_a
/-- **Remark `rem:N`.**  `N` is the number of integers in `[−ωβ, ωα]`. -/
theorem card_levels (α β : ℕ) (ω : ℝ) :
    Nat.card {r : ℤ // -(ω * β) ≤ (r : ℝ) ∧ (r : ℝ) ≤ ω * α} =
      (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat := sorry

/-- Remark `rem:N` and Section 4.2: every level of the window is realized by an accepted
lattice point, so there are exactly `N` tracks. -/
theorem invariant_image_acceptedPoints (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) :
    invariant α β '' acceptedPoints α β ω = ↑(Finset.Icc (-⌊ω * β⌋) ⌊ω * α⌋) := sorry

/-- **Equation `eq:Pr` and Remark `rem:D`.**  The projected values of the lattice points
with invariant `r` form the arithmetic progression `P_r = {c_r + k D}`. -/
theorem ptilde_image_level (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] (r : ℤ) :
    ptilde α β '' {z | invariant α β z = r} =
      {p : ℤ | ∃ k : ℤ, p = ((c_r α β h r).val : ℤ) + k * ((α ^ 2 + β ^ 2 : ℕ) : ℤ)} := sorry

/-- **Equation `eq:residue`.**  The integrality condition on `x` in equation `eq:solution`
is the congruence `p̃ ≡ c_r (mod D)`: for integers `p` and `r`, `D` divides `βp + αr` if and
only if the residue of `p` modulo `D` is `c_r`. -/
theorem dvd_iff_intCast_eq_c_r (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (p r : ℤ) :
    ((α ^ 2 + β ^ 2 : ℕ) : ℤ) ∣ β * p + α * r ↔ (p : ZMod (α ^ 2 + β ^ 2)) = c_r α β h r := sorry

/-- **Section 4.1.**  The invariant `r = αx − βy` is constant along each track: the step
`(β, α)` does not change it, `α (x + β) − β (y + α) = αx − βy`. -/
lemma invariant_add_direction (α β : ℕ) (z : ℤ × ℤ) :
    invariant α β (z.1 + β, z.2 + α) = invariant α β z := sorry

/-- **Corollary `cor:inverse` in the notation of the paper.**  The residue `c_r` depends only
on the class of `r` modulo `D`, and on these classes the map `r ↦ c_r` is the bijection
`residue_bijection` of `ℤ/Dℤ` (`Basic.lean`). -/
theorem c_r_eq_residue_bijection (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (r : ℤ) :
    c_r α β h r = residue_bijection α β h (r : ZMod (α ^ 2 + β ^ 2)) := sorry

/-- **Lemma `lem:nonuniform` in the notation of the paper**, for an interval `[a, b]` of
levels: with `N = qD + s`, exactly `s` residue classes are hit `q + 1` times by
`r ↦ c_r` and `D − s` classes are hit `q` times. -/
theorem residue_distribution_levels (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (a b : ℤ) :
    (Finset.univ.filter (fun c : ZMod (α ^ 2 + β ^ 2) =>
        ((Finset.Icc a b).filter (fun r => c_r α β h r = c)).card =
          (b + 1 - a).toNat / (α ^ 2 + β ^ 2) + 1)).card =
      (b + 1 - a).toNat % (α ^ 2 + β ^ 2) ∧
    (Finset.univ.filter (fun c : ZMod (α ^ 2 + β ^ 2) =>
        ((Finset.Icc a b).filter (fun r => c_r α β h r = c)).card =
          (b + 1 - a).toNat / (α ^ 2 + β ^ 2))).card =
      (α ^ 2 + β ^ 2) - (b + 1 - a).toNat % (α ^ 2 + β ^ 2) := sorry

/-- **Lemma `lem:nonuniform` in the notation of the paper, the case `D ∤ N`**, for an
interval `[a, b]` of `N` levels: with `N = qD + s` we have `0 < s < D`, some residue class is
hit `q + 1` times by `r ↦ c_r` and some class is hit `q` times.  So the residues are not
uniformly distributed; `residue_distribution_levels` counts the classes of both kinds. -/
theorem non_uniform_residue_distribution_levels (α β : ℕ) (h : Nat.Coprime α β)
    [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ) (hnd : ¬ (α ^ 2 + β ^ 2) ∣ (b + 1 - a).toNat) :
    0 < (b + 1 - a).toNat % (α ^ 2 + β ^ 2) ∧
    (b + 1 - a).toNat % (α ^ 2 + β ^ 2) < α ^ 2 + β ^ 2 ∧
    (∃ c : ZMod (α ^ 2 + β ^ 2),
      ((Finset.Icc a b).filter (fun r => c_r α β h r = c)).card =
        (b + 1 - a).toNat / (α ^ 2 + β ^ 2) + 1) ∧
    (∃ c : ZMod (α ^ 2 + β ^ 2),
      ((Finset.Icc a b).filter (fun r => c_r α β h r = c)).card =
        (b + 1 - a).toNat / (α ^ 2 + β ^ 2)) := sorry

/-- **Lemma `lem:uniform` in the notation of the paper.** -/
theorem uniform_residue_distribution_levels (α β : ℕ) (h : Nat.Coprime α β)
    [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ)
    (hdvd : (α ^ 2 + β ^ 2) ∣ (b + 1 - a).toNat) (c : ZMod (α ^ 2 + β ^ 2)) :
    ((Finset.Icc a b).filter (fun r => c_r α β h r = c)).card =
      (b + 1 - a).toNat / (α ^ 2 + β ^ 2) := sorry

/-- **Section 2.5.**  For `ω = 0` the accepted lattice points are the multiples of the
direction vector `(β, α)`. -/
theorem acceptedPoints_zero (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) :
    acceptedPoints α β 0 = {z : ℤ × ℤ | ∃ k : ℤ, z = (k * (β : ℤ), k * (α : ℤ))} := sorry

/-- **Section 2.5.**  `p̃ (k (β, α)) = k (α² + β²)`. -/
lemma ptilde_mul_direction (α β : ℕ) (k : ℤ) :
    ptilde α β (k * (β : ℤ), k * (α : ℤ)) = k * ((α ^ 2 + β ^ 2 : ℕ) : ℤ) := sorry

/-- Section 2.5: for `ω = 0` all gaps equal `D`. -/
theorem gap_omega_zero (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β 0})
    (he : Monotone (fun i => ptilde α β (e i))) (i : ℤ) :
    ptilde α β (e (i + 1)) - ptilde α β (e i) = ((α ^ 2 + β ^ 2 : ℕ) : ℤ) := sorry

/-- Section 2.5: for `ω = 0` the period length is `1`. -/
theorem isMultisetPeriodOf_omega_zero (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) :
    IsMultisetPeriodOf α β (acceptedPoints α β 0) 1 := sorry

/-- **Section 2.5.**  `D = α² + β² ≥ 2` for positive `α` and `β`. -/
lemma two_le_sq_add_sq (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) : 2 ≤ α ^ 2 + β ^ 2 := sorry

/-- **Section 2.5.**  For `ω = 0`: `N = 0 + 0 + 1 = 1` and `D = α² + β² ≥ 2`, so `D ∤ N`,
and the right-hand side of formula `eq:formula` is `N = 1`. -/
theorem levelNumber_omega_zero (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) :
    (⌊(0 : ℝ) * α⌋ + ⌊(0 : ℝ) * β⌋ + 1).toNat = 1 ∧ 2 ≤ α ^ 2 + β ^ 2 ∧
      ¬ (α ^ 2 + β ^ 2) ∣ (⌊(0 : ℝ) * α⌋ + ⌊(0 : ℝ) * β⌋ + 1).toNat ∧
      multisetPeriod α β 0 = 1 := sorry

/-- **Sections 2.4 and 6.1.**  The projected values of the accepted lattice points are
unbounded in both directions: for every integer `M` some accepted lattice point has `p̃ > M`
and some has `p̃ < M`.  The multiset and the set of the projected values have the same
values, so this holds in both conventions. -/
theorem ptilde_acceptedPoints_unbounded (α β : ℕ) (hβ : 0 < β) (ω : ℝ) (hω : 0 ≤ ω) (M : ℤ) :
    (∃ z ∈ acceptedPoints α β ω, M < ptilde α β z) ∧
      (∃ z ∈ acceptedPoints α β ω, ptilde α β z < M) := sorry

/-- **Section 2.3 (multiset convention).**  In a nondecreasing enumeration of a set `S` of
lattice points, a zero gap occurs if and only if two distinct points of `S` have the same
projected value. -/
theorem exists_zero_gap_iff (α β : ℕ) (S : Set (ℤ × ℤ)) (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S})
    (he : Monotone (fun i => ptilde α β (e i))) :
    (∃ i, ptilde α β (e (i + 1)) - ptilde α β (e i) = 0) ↔
      ∃ z ∈ S, ∃ w ∈ S, z ≠ w ∧ ptilde α β z = ptilde α β w := sorry

/-- **Section 2.3 (multiset convention).**  In a nondecreasing enumeration of a set `S` of
lattice points the entries with a given projected value `p` are consecutive. -/
theorem enumeration_fibre_ordConnected (α β : ℕ) (S : Set (ℤ × ℤ))
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) (p : ℤ) :
    {i : ℤ | ptilde α β (e i) = p}.OrdConnected := sorry

/-- **Section 2.3 (multiset convention).**  If `k` points of `S` have the projected value
`p`, an enumeration of `S` has exactly `k` entries with this value. -/
theorem ncard_enumeration_fibre (α β : ℕ) (S : Set (ℤ × ℤ)) (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S})
    (p : ℤ) :
    {i : ℤ | ptilde α β (e i) = p}.ncard = {z : ℤ × ℤ | z ∈ S ∧ ptilde α β z = p}.ncard := sorry

/-- **Section 2.3 (multiset convention).**  If `k ≥ 1` points of `S` have the projected
value `p`, a nondecreasing enumeration of `S` has exactly `k − 1` zero gaps between entries
with this value. -/
theorem ncard_zero_gaps_add_one (α β : ℕ) (S : Set (ℤ × ℤ)) (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S})
    (he : Monotone (fun i => ptilde α β (e i))) (p : ℤ)
    (hfin : {z : ℤ × ℤ | z ∈ S ∧ ptilde α β z = p}.Finite)
    (hne : ∃ z ∈ S, ptilde α β z = p) :
    {i : ℤ | ptilde α β (e i) = p ∧ ptilde α β (e (i + 1)) = p}.ncard + 1 =
      {z : ℤ × ℤ | z ∈ S ∧ ptilde α β z = p}.ncard := sorry

/-- **Proof of Theorem `thm:degenerate`** ("every integer `p̃` is achieved with multiplicity
`N / D`").  If `D ∣ N`, the number of accepted lattice points with the projected value `p` is
`N / D`, for every integer `p`.  The set of these points is finite (`accepted_fibre_finite` of
`Strip.lean`), so `Nat.card` counts them. -/
theorem card_accepted_fibre_of_dvd (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hdvd : (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) (p : ℤ) :
    Nat.card {z : ℤ × ℤ // z ∈ acceptedPoints α β ω ∧ ptilde α β z = p} =
      (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat / (α ^ 2 + β ^ 2) := sorry

/-- **Proof of Theorem `thm:setperiod`, case `N < D`** ("no integer occurs with multiplicity
greater than one").  If `N < D`, at most one accepted lattice point has the projected value
`p`, for every integer `p`. -/
theorem accepted_fibre_subsingleton_of_lt (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2) (p : ℤ) :
    {z : ℤ × ℤ | z ∈ acceptedPoints α β ω ∧ ptilde α β z = p}.Subsingleton := sorry

/-- **Proof of Theorem `thm:setperiod`, case `N ≥ D`** ("every integer is a projected
value").  If `N ≥ D`, the set of the projected values of the accepted lattice points is all of
`ℤ`. -/
theorem image_ptilde_acceptedPoints_of_ge (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hDN : α ^ 2 + β ^ 2 ≤ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) :
    ptilde α β '' acceptedPoints α β ω = Set.univ := sorry

/-- **Remark `rem:boundary`.**  If `N = D`, every integer is a projected value with
multiplicity `1`. -/
theorem boundary_existsUnique (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat = α ^ 2 + β ^ 2) (p : ℤ) :
    ∃! z : ℤ × ℤ, z ∈ acceptedPoints α β ω ∧ ptilde α β z = p := sorry

/-- Remark `rem:boundary`: if `N = D`, all gaps equal `1`. -/
theorem boundary_gap (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat = α ^ 2 + β ^ 2)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω})
    (he : Monotone (fun i => ptilde α β (e i))) (i : ℤ) :
    ptilde α β (e (i + 1)) - ptilde α β (e i) = 1 := sorry
-- @end remarks_a

-- @begin remarks_b
/-- **Remark `rem:offset`, first sentence.**  Replacing the first level `r0` by `r0 + k`
translates the multiplicity function by `u · k`. -/
lemma count_hits_unit_shift (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 k N : ℕ) (x : ZMod D) :
    count_hits_unit D u (r0 + k) N (x + (u : ZMod D) * (k : ZMod D)) =
      count_hits_unit D u r0 N x := sorry

/-- Remark `rem:offset`: a closed interval of length `w = ω(α + β)` contains `⌊w⌋` or
`⌊w⌋ + 1` integers. -/
theorem levelCount_eq_or (α β : ℕ) (ω t : ℝ) :
    levelCount α β ω t = ⌊ω * ((α : ℝ) + β)⌋ ∨ levelCount α β ω t = ⌊ω * ((α : ℝ) + β)⌋ + 1 :=
  sorry

/-- Remark `rem:offset`: the count `⌊w⌋` occurs for some offset. -/
theorem exists_levelCount_eq_floor (α β : ℕ) (ω : ℝ) :
    ∃ t : ℝ, levelCount α β ω t = ⌊ω * ((α : ℝ) + β)⌋ := sorry

/-- Remark `rem:offset`: the count `⌊w⌋ + 1` occurs for some offset. -/
theorem exists_levelCount_eq_floor_add_one (α β : ℕ) (ω : ℝ) :
    ∃ t : ℝ, levelCount α β ω t = ⌊ω * ((α : ℝ) + β)⌋ + 1 := sorry

/-- Remark `rem:offset`: the window contains no integer for some `t` exactly when `w < 1`. -/
theorem exists_levelCount_eq_zero_iff (α β : ℕ) (ω : ℝ) (hω : 0 ≤ ω) :
    (∃ t : ℝ, levelCount α β ω t = 0) ↔ ω * ((α : ℝ) + β) < 1 := sorry

/-- **Remark `rem:offset`.**  The count `N` of the unshifted window takes every positive
integer value except the multiples of `α + β`. -/
theorem levelNumber_range (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    (∃ ω : ℝ, 0 ≤ ω ∧ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat = n) ↔ 0 < n ∧ ¬ (α + β) ∣ n := sorry

/-- Remark `rem:offset`: `gcd(α + β, D) = gcd(α + β, 2)`. -/
theorem gcd_add_sq (α β : ℕ) (h : Nat.Coprime α β) :
    Nat.gcd (α + β) (α ^ 2 + β ^ 2) = Nat.gcd (α + β) 2 := sorry

/-- Remark `rem:offset`: `α + β` divides `D` only for `α = β = 1`. -/
theorem add_dvd_add_sq_iff (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β) :
    (α + β) ∣ (α ^ 2 + β ^ 2) ↔ α = 1 ∧ β = 1 := sorry

/-- Remark `rem:offset`: for every slope other than `1`, the unshifted window attains
`N = D`. -/
theorem exists_levelNumber_eq_D (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β)
    (hne : ¬ (α = 1 ∧ β = 1)) :
    ∃ ω : ℝ, 0 ≤ ω ∧ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat = α ^ 2 + β ^ 2 := sorry

/-- Remark `rem:offset`: for the slope `1` the unshifted window is never degenerate. -/
theorem not_dvd_levelNumber_slope_one (ω : ℝ) (hω : 0 ≤ ω) :
    ¬ (1 ^ 2 + 1 ^ 2) ∣ (⌊ω * ((1 : ℕ) : ℝ)⌋ + ⌊ω * ((1 : ℕ) : ℝ)⌋ + 1).toNat := sorry

/-- Remark `rem:offset`: for the slope `1` a shifted window can be degenerate. -/
theorem exists_dvd_levelCount_slope_one :
    ∃ ω t : ℝ, 0 ≤ ω ∧ 1 ≤ levelCount 1 1 ω t ∧
      (1 ^ 2 + 1 ^ 2) ∣ (levelCount 1 1 ω t).toNat := sorry

/-- **Remark `rem:offset`, first sentence, multiset convention** ("replacing the first level
`r_0` by `r_0 + h` translates the projected multiset by an integer congruent to `m h` modulo
`D`, which merely shifts the index of the gap sequence").  Two windows with the same number
`N` of levels and the first levels `r0` and `r0'` have the same enumeration up to a
translation of the values by an integer `c ≡ u (r0' − r0)` and a shift `j` of the index.
In particular the gaps satisfy `s' (i + 1) − s' i = s (i + j + 1) − s (i + j)`.  The
enumerations exist for `N ≥ 1` (`isWindowEnum_windowSeq`). -/
theorem IsWindowEnum.exists_shift_of_first_level {D : ℕ} [NeZero D] {u : (ZMod D)ˣ}
    {r0 r0' N : ℕ} {s s' : ℤ → ℤ} (hs : IsWindowEnum D u r0 N s)
    (hs' : IsWindowEnum D u r0' N s') :
    ∃ j c : ℤ, (c : ZMod D) = (u : ZMod D) * ((r0' : ZMod D) - (r0 : ZMod D)) ∧
      ∀ i : ℤ, s' i = s (i + j) + c := sorry

/-- **Remark `rem:offset`, first sentence, set convention.**  The statement of
`IsWindowEnum.exists_shift_of_first_level` for the increasing enumerations of the projected
sets.  The enumerations exist for `N ≥ 1` (`exists_isWindowSetEnum`). -/
theorem IsWindowSetEnum.exists_shift_of_first_level {D : ℕ} [NeZero D] {u : (ZMod D)ˣ}
    {r0 r0' N : ℕ} {s s' : ℤ → ℤ} (hs : IsWindowSetEnum D u r0 N s)
    (hs' : IsWindowSetEnum D u r0' N s') :
    ∃ j c : ℤ, (c : ZMod D) = (u : ZMod D) * ((r0' : ZMod D) - (r0 : ZMod D)) ∧
      ∀ i : ℤ, s' i = s (i + j) + c := sorry

/-- **Remark `rem:offset`, first sentence, for the shifted windows of Section 7.2, multiset
convention** ("The offset matters only through the count `N_t`").  If two offsets `t` and
`t'` give the same number of levels, the gap sequences of `C_t` and `C_{t'}` differ only by
a shift of the index.  The enumerations exist for `N_t ≥ 1` (`exists_shifted_enumeration`). -/
theorem gap_shifted_eq_of_levelCount_eq (α β : ℕ) (h : Nat.Coprime α β) (ω t t' : ℝ)
    (hN : levelCount α β ω t = levelCount α β ω t')
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t})
    (he : Monotone (fun i => ptilde α β (e i)))
    (e' : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t'})
    (he' : Monotone (fun i => ptilde α β (e' i))) :
    ∃ j : ℤ, ∀ i : ℤ, ptilde α β (e' (i + 1)) - ptilde α β (e' i) =
      ptilde α β (e (i + j + 1)) - ptilde α β (e (i + j)) := sorry

/-- **Remark `rem:offset`, first sentence, for the shifted windows of Section 7.2, set
convention.**  If two offsets `t` and `t'` give the same number of levels, the set-valued
gap sequences of `C_t` and `C_{t'}` differ only by a shift of the index.  The enumerations
exist for `N_t ≥ 1` (`exists_shifted_set_enumeration`). -/
theorem set_gap_shifted_eq_of_levelCount_eq (α β : ℕ) (h : Nat.Coprime α β) (ω t t' : ℝ)
    (hN : levelCount α β ω t = levelCount α β ω t')
    (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPointsShifted α β ω t)
    (s' : ℤ → ℤ) (hs' : StrictMono s')
    (hrange' : Set.range s' = ptilde α β '' acceptedPointsShifted α β ω t') :
    ∃ j : ℤ, ∀ i : ℤ, s' (i + 1) - s' i = s (i + j + 1) - s (i + j) := sorry

/-- **Remark `rem:offset`, first sentence, for the lattice points, multiset convention**
("replacing the first level `r_0` by `r_0 + h` translates the projected multiset by an integer
congruent to `m h` modulo `D`, which merely shifts the index of the gap sequence").  Let `S` be
the set of lattice points with level in `[a, b]` and `S'` the set of those with level in
`[a + k, b + k]`.  Then their nondecreasing enumerations have the same projected values up to
a translation by an integer `c ≡ c_k (mod D)` and a shift `j` of the index.  Here `c_k = m k`
is the residue of the level `k` (equation `eq:residue`; `c_r_eq_mRep_mul` in `GapValues.lean`
states it with the representative `m`).  The enumerations exist for `a ≤ b`
(`exists_levels_enumeration`). -/
theorem ptilde_enumeration_levels_add (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (a b k : ℤ) (S S' : Set (ℤ × ℤ))
    (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (hS' : ∀ z, z ∈ S' ↔ invariant α β z ∈ Finset.Icc (a + k) (b + k))
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i)))
    (e' : ℤ ≃ {z : ℤ × ℤ // z ∈ S'}) (he' : Monotone (fun i => ptilde α β (e' i))) :
    ∃ j c : ℤ, (c : ZMod (α ^ 2 + β ^ 2)) = c_r α β h k ∧
      ∀ i : ℤ, ptilde α β (e' i) = ptilde α β (e (i + j)) + c := sorry

/-- **Remark `rem:offset`, first sentence, for the lattice points, set convention.**  The
statement of `ptilde_enumeration_levels_add` for the increasing enumerations of the projected
sets.  The enumerations exist for `a ≤ b` (`exists_levels_set_enumeration`). -/
theorem set_enumeration_levels_add (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (a b k : ℤ) (S S' : Set (ℤ × ℤ))
    (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (hS' : ∀ z, z ∈ S' ↔ invariant α β z ∈ Finset.Icc (a + k) (b + k))
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' S)
    (s' : ℤ → ℤ) (hs' : StrictMono s') (hrange' : Set.range s' = ptilde α β '' S') :
    ∃ j c : ℤ, (c : ZMod (α ^ 2 + β ^ 2)) = c_r α β h k ∧ ∀ i : ℤ, s' i = s (i + j) + c := sorry

/-- **Remark `rem:offset`, first sentence, for the shifted windows of Section 7.2, multiset
convention, with the translation.**  If two offsets `t` and `t'` give the same number of
levels, the nondecreasing enumerations of `C_t` and `C_{t'}` have the same projected values up
to a translation by an integer `c ≡ c_k (mod D)` and a shift `j` of the index, where
`k = ⌈t' − ωβ⌉ − ⌈t − ωβ⌉` is the difference of the first levels and `c_k = m k`.
`gap_shifted_eq_of_levelCount_eq` is the consequence for the gap sequences.  The enumerations
exist for `N_t ≥ 1` (`exists_shifted_enumeration`). -/
theorem ptilde_enumeration_shifted_of_levelCount_eq (α β : ℕ) (h : Nat.Coprime α β)
    [NeZero (α ^ 2 + β ^ 2)] (ω t t' : ℝ)
    (hN : levelCount α β ω t = levelCount α β ω t')
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t})
    (he : Monotone (fun i => ptilde α β (e i)))
    (e' : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t'})
    (he' : Monotone (fun i => ptilde α β (e' i))) :
    ∃ j c : ℤ, (c : ZMod (α ^ 2 + β ^ 2)) = c_r α β h (⌈t' - ω * β⌉ - ⌈t - ω * β⌉) ∧
      ∀ i : ℤ, ptilde α β (e' i) = ptilde α β (e (i + j)) + c := sorry

/-- **Remark `rem:offset`, first sentence, for the shifted windows of Section 7.2, set
convention, with the translation.**  The statement of
`ptilde_enumeration_shifted_of_levelCount_eq` for the increasing enumerations of the
projected sets.  `set_gap_shifted_eq_of_levelCount_eq` is the consequence for the set-valued
gap sequences.  The enumerations exist for `N_t ≥ 1` (`exists_shifted_set_enumeration`). -/
theorem set_enumeration_shifted_of_levelCount_eq (α β : ℕ) (h : Nat.Coprime α β)
    [NeZero (α ^ 2 + β ^ 2)] (ω t t' : ℝ)
    (hN : levelCount α β ω t = levelCount α β ω t')
    (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPointsShifted α β ω t)
    (s' : ℤ → ℤ) (hs' : StrictMono s')
    (hrange' : Set.range s' = ptilde α β '' acceptedPointsShifted α β ω t') :
    ∃ j c : ℤ, (c : ZMod (α ^ 2 + β ^ 2)) = c_r α β h (⌈t' - ω * β⌉ - ⌈t - ω * β⌉) ∧
      ∀ i : ℤ, s' i = s (i + j) + c := sorry

/-- **Remark `rem:offset`: "The shifted windows also realize counts that the unshifted
window never attains."**  These counts are the positive multiples of `α + β`: each of them
is the number `N_t` of levels of a shifted window, and none of them is the number `N` of
levels of an unshifted window (`levelNumber_range`). -/
theorem exists_levelCount_eq_of_add_dvd (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) (n : ℕ)
    (hn : 0 < n) (hdvd : (α + β) ∣ n) :
    (∃ ω t : ℝ, 0 ≤ ω ∧ 1 ≤ levelCount α β ω t ∧ (levelCount α β ω t).toNat = n) ∧
      ¬ ∃ ω : ℝ, 0 ≤ ω ∧ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat = n := sorry

/-- **Remark `rem:offset`: "Since `gcd(α, β) = 1`, the two floors in `eq:ND` jump
simultaneously exactly at the positive integers `ω = k`."**  Here a floor jumps at `ω` if
its value at `ω` exceeds its value at every `ω' < ω`. -/
theorem floors_jump_iff (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β) (ω : ℝ)
    (hω : 0 < ω) :
    ((∀ ω' : ℝ, ω' < ω → ⌊ω' * α⌋ < ⌊ω * α⌋) ∧ (∀ ω' : ℝ, ω' < ω → ⌊ω' * β⌋ < ⌊ω * β⌋)) ↔
      ∃ k : ℕ, 0 < k ∧ ω = k := sorry

/-- **Remark `rem:offset`: "… at the positive integers `ω = k`, where `N` jumps from
`k(α + β) − 1` to `k(α + β) + 1`".**  At `ω = k` the number `N = ⌊ωα⌋ + ⌊ωβ⌋ + 1` is
`k(α + β) + 1`, and immediately to the left of `k` it is `k(α + β) − 1`.  (For `k = 0` the
second part is about `ω < 0`, outside the range `ω ≥ 0` of the paper.) -/
theorem levelNumber_jump_at_nat (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    ⌊(k : ℝ) * α⌋ + ⌊(k : ℝ) * β⌋ + 1 = (k : ℤ) * ((α : ℤ) + β) + 1 ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ω : ℝ, (k : ℝ) - δ < ω → ω < k →
        ⌊ω * α⌋ + ⌊ω * β⌋ + 1 = (k : ℤ) * ((α : ℤ) + β) - 1 := sorry

/-- **Remark `rem:offset`: "all other jumps have size `1`".**  If `ω > 0` is not a positive
integer, the number `N = ⌊ωα⌋ + ⌊ωβ⌋ + 1` at `ω` is its value immediately to the left of
`ω` (no jump) or exceeds it by `1` (a jump of size `1`). -/
theorem levelNumber_jump_le_one (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β)
    (ω : ℝ) (hω : 0 < ω) (hne : ¬ ∃ k : ℕ, 0 < k ∧ ω = k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ω' : ℝ, ω - δ < ω' → ω' < ω →
      (⌊ω * α⌋ + ⌊ω * β⌋ + 1 = ⌊ω' * α⌋ + ⌊ω' * β⌋ + 1 ∨
        ⌊ω * α⌋ + ⌊ω * β⌋ + 1 = ⌊ω' * α⌋ + ⌊ω' * β⌋ + 1 + 1) := sorry

/-- Remark `rem:offset`: `D = (α + β)² − 2αβ`. -/
theorem sq_add_sq_eq_add_sq_sub (α β : ℕ) : α ^ 2 + β ^ 2 = (α + β) ^ 2 - 2 * (α * β) := sorry

/-- Remark `rem:offset`: `gcd(α + β, αβ) = 1`. -/
theorem gcd_add_mul (α β : ℕ) (h : Nat.Coprime α β) : Nat.gcd (α + β) (α * β) = 1 := sorry
-- @end remarks_b

-- @begin euclidean
/-- A lattice point as a point of the plane. -/
def toPlane (z : ℤ × ℤ) : ℝ × ℝ := ((z.1 : ℝ), (z.2 : ℝ))

/-- The orthogonal projection onto the line `f(x) = (α/β) x`: the matrix formula of
Section 2.2 of the paper. -/
noncomputable def orthProj (α β : ℕ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (((β : ℝ) ^ 2 * v.1 + (α : ℝ) * (β : ℝ) * v.2) / ((α : ℝ) ^ 2 + (β : ℝ) ^ 2),
   ((α : ℝ) * (β : ℝ) * v.1 + (α : ℝ) ^ 2 * v.2) / ((α : ℝ) ^ 2 + (β : ℝ) ^ 2))

/-- The Euclidean distance in the plane. -/
noncomputable def euclidDist (p q : ℝ × ℝ) : ℝ := Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- `euclidDist` is the distance of Mathlib's Euclidean plane. -/
lemma euclidDist_eq_dist (p q : ℝ × ℝ) :
    euclidDist p q = dist (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2)) !₂[q.1, q.2] := sorry

/-- The projected point lies on the line `f`. -/
lemma orthProj_on_line (α β : ℕ) (hβ : 0 < β) (v : ℝ × ℝ) :
    (orthProj α β v).2 = (α : ℝ) / (β : ℝ) * (orthProj α β v).1 := sorry

/-- The residual `v − orthProj v` is orthogonal to the direction `(β, α)` of `f`. -/
lemma orthProj_residual_orthogonal (α β : ℕ) (hβ : 0 < β) (v : ℝ × ℝ) :
    (v.1 - (orthProj α β v).1) * (β : ℝ) + (v.2 - (orthProj α β v).2) * (α : ℝ) = 0 := sorry

/-- `orthProj` is the orthogonal projection: it is the only point of the line `f` whose
residual is orthogonal to `f`. -/
lemma eq_orthProj_of_on_line_of_orthogonal (α β : ℕ) (hβ : 0 < β) (v w : ℝ × ℝ)
    (hw : w.2 = (α : ℝ) / (β : ℝ) * w.1)
    (horth : (v.1 - w.1) * (β : ℝ) + (v.2 - w.2) * (α : ℝ) = 0) : w = orthProj α β v := sorry

/-- Section 2.2: `p_x = β (βx + αy) / (α² + β²)`, for every point `(x, y)` of the plane. -/
lemma orthProj_fst (α β : ℕ) (v : ℝ × ℝ) :
    (orthProj α β v).1 =
      (β : ℝ) * ((β : ℝ) * v.1 + (α : ℝ) * v.2) / ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) := sorry

/-- Section 2.2: for a lattice point, `p_x = β p̃ / (α² + β²)` with `p̃ = βx + αy`. -/
lemma orthProj_toPlane_fst (α β : ℕ) (z : ℤ × ℤ) :
    (orthProj α β (toPlane z)).1 =
      (β : ℝ) * (ptilde α β z : ℝ) / ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) := sorry

/-- The projected point is `(p̃ / D) · (β, α)`. -/
lemma orthProj_toPlane (α β : ℕ) (z : ℤ × ℤ) :
    orthProj α β (toPlane z) =
      ((ptilde α β z : ℝ) / ((α : ℝ) ^ 2 + (β : ℝ) ^ 2)) • ((β : ℝ), (α : ℝ)) := sorry

/-- Remark `rem:D`: `D` is the squared length of the direction vector `(β, α)`. -/
lemma euclidDist_direction_sq (α β : ℕ) :
    euclidDist (0, 0) ((β : ℝ), (α : ℝ)) ^ 2 = ((α ^ 2 + β ^ 2 : ℕ) : ℝ) := sorry

/-- Sections 2.4 and 7.3: Euclidean distances between projected points are the absolute
differences of `p̃`, divided by `√D`. -/
theorem euclidDist_orthProj (α β : ℕ) (hβ : 0 < β) (z w : ℤ × ℤ) :
    euclidDist (orthProj α β (toPlane z)) (orthProj α β (toPlane w)) =
      |(ptilde α β z : ℝ) - (ptilde α β w : ℝ)| / Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) := sorry

/-- Dividing by a nonzero constant is injective on the integers, so it does not change
periods (`hasPeriodLengthOf_comp_injective`).  The constant is `√D` in this file and `β` in
`Dichotomy.lean`. -/
lemma intCast_div_injective {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (fun n : ℤ => (n : ℝ) / c) := sorry

/-- Section 2.2: the order of the projected points along the line is the order of `p̃`. -/
lemma monotone_orthProj_fst_iff (α β : ℕ) (hβ : 0 < β) (f : ℤ → ℤ × ℤ) :
    Monotone (fun i => (orthProj α β (toPlane (f i))).1) ↔
      Monotone (fun i => ptilde α β (f i)) := sorry

/-- **Theorem `thm:main` for the Euclidean gap sequence.**  Enumerate the accepted lattice
points so that their orthogonal projections onto the line `f` are in nondecreasing order
along the line.  Then the sequence of Euclidean distances between consecutive projected
points has minimal period `eq:formula`. -/
theorem main_theorem_euclidean (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω})
    (he : Monotone (fun i => (orthProj α β (toPlane (e i))).1)) :
    HasPeriodLengthOf
      (fun i => euclidDist (orthProj α β (toPlane (e (i + 1)))) (orthProj α β (toPlane (e i))))
      (multisetPeriod α β ω) := sorry

/-- **Theorem `thm:setperiod` for the Euclidean gap sequence.**  Enumerate the set of
projected points in increasing order along the line `f`.  Then the sequence of Euclidean
distances between consecutive points has minimal period `eq:setformula`. -/
theorem set_main_theorem_euclidean (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) (g : ℤ → ℝ × ℝ) (hg : StrictMono (fun i => (g i).1))
    (hrange : Set.range g = (fun z : ℤ × ℤ => orthProj α β (toPlane z)) '' acceptedPoints α β ω) :
    HasPeriodLengthOf (fun i => euclidDist (g (i + 1)) (g i)) (setPeriod α β ω) := sorry

/-- An enumeration as in `main_theorem_euclidean` exists. -/
theorem exists_euclidean_enumeration (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) :
    ∃ e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω},
      Monotone (fun i => (orthProj α β (toPlane (e i))).1) := sorry

/-- An enumeration as in `set_main_theorem_euclidean` exists. -/
theorem exists_euclidean_set_enumeration (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) :
    ∃ g : ℤ → ℝ × ℝ, StrictMono (fun i => (g i).1) ∧
      Set.range g =
        (fun z : ℤ × ℤ => orthProj α β (toPlane z)) '' acceptedPoints α β ω := sorry
-- @end euclidean

-- @begin dichotomy
/-- The orthogonal projection onto the line `y = a x`, for a real slope `a`. -/
noncomputable def orthProjReal (a : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((v.1 + a * v.2) / (1 + a ^ 2), a * (v.1 + a * v.2) / (1 + a ^ 2))

/-- The projected point lies on the line `y = a x` of Proposition `prop:irrational`, for
every real slope `a`. -/
lemma orthProjReal_on_line (a : ℝ) (v : ℝ × ℝ) :
    (orthProjReal a v).2 = a * (orthProjReal a v).1 := sorry

/-- The residual `v − orthProjReal a v` is orthogonal to the direction `(1, a)` of the line
`y = a x` of Proposition `prop:irrational`, for every real slope `a`. -/
lemma orthProjReal_residual_orthogonal (a : ℝ) (v : ℝ × ℝ) :
    (v.1 - (orthProjReal a v).1) * 1 + (v.2 - (orthProjReal a v).2) * a = 0 := sorry

/-- For a rational slope, `orthProjReal` is the matrix formula of Section 2.2. -/
lemma orthProjReal_div (α β : ℕ) (hβ : 0 < β) (v : ℝ × ℝ) :
    orthProjReal ((α : ℝ) / (β : ℝ)) v = orthProj α β v := sorry

/-- The direction vector `(1, a) / √(1 + a²)` of the line `y = a x` has length `1`. -/
lemma euclidDist_unit_direction (a : ℝ) :
    euclidDist (0, 0) (1 / Real.sqrt (1 + a ^ 2), a / Real.sqrt (1 + a ^ 2)) = 1 := sorry

/-- Proof of Proposition `prop:irrational`: the orthogonal projection of a point `(x, y)` of
the plane onto the line `y = a x` is `t · u` with the unit vector `u = (1, a) / √(1 + a²)`
of the line (`euclidDist_unit_direction`) and the signed position
`t = (x + a y) / √(1 + a²)`, for every real slope `a`. -/
theorem orthProjReal_eq_smul (a : ℝ) (v : ℝ × ℝ) :
    orthProjReal a v = ((v.1 + a * v.2) / Real.sqrt (1 + a ^ 2)) •
      ((1 : ℝ) / Real.sqrt (1 + a ^ 2), a / Real.sqrt (1 + a ^ 2)) := sorry

/-- Section 8: the accepted set of `Irrational.lean` is the strip
`a (x − ω) ≤ y ≤ a x + ω`. -/
lemma mem_acceptedSet_iff_strip (a ω : ℝ) (z : ℤ × ℤ) :
    z ∈ Irrational.acceptedSet a ω ↔
      a * ((z.1 : ℝ) - ω) ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ a * (z.1 : ℝ) + ω := sorry

/-- The strip of Section 2 is the strip of Section 8 for the slope `a = α / β`. -/
lemma acceptedPoints_eq_acceptedSet (α β : ℕ) (ω : ℝ) :
    acceptedPoints α β ω = Irrational.acceptedSet ((α : ℝ) / (β : ℝ)) ω := sorry

/-- Footnote of Section 8: the two normalizations of `p̃` differ by the factor `β`. -/
lemma tildeP_div (α β : ℕ) (hβ : 0 < β) (z : ℤ × ℤ) :
    Irrational.tildeP ((α : ℝ) / (β : ℝ)) z = (ptilde α β z : ℝ) / (β : ℝ) := sorry

/-- **Footnote of Section 8.**  For the slope `a = α / β` the invariant of Section 4.1 is
`r = αx − βy = −β · s(x, y)`. -/
lemma invariant_eq_neg_mul_sInternal (α β : ℕ) (hβ : 0 < β) (z : ℤ × ℤ) :
    ((invariant α β z : ℤ) : ℝ) = -(β : ℝ) * Irrational.sInternal ((α : ℝ) / (β : ℝ)) z := sorry

/-- **Footnote of Section 8.**  For the slope `a = α / β`, `s ∈ W = [−aω, ω]` corresponds to
`r ∈ [−ωβ, ωα]`. -/
lemma sInternal_mem_W_iff (α β : ℕ) (hβ : 0 < β) (ω : ℝ) (z : ℤ × ℤ) :
    Irrational.sInternal ((α : ℝ) / (β : ℝ)) z ∈ Irrational.W ((α : ℝ) / (β : ℝ)) ω ↔
      -(ω * β) ≤ ((invariant α β z : ℤ) : ℝ) ∧ ((invariant α β z : ℤ) : ℝ) ≤ ω * α := sorry

/-- A positive rational slope is `α / β` with coprime positive integers. -/
lemma exists_coprime_of_not_irrational {a : ℝ} (ha : ¬ Irrational a) (ha_pos : 0 < a) :
    ∃ α β : ℕ, Nat.Coprime α β ∧ 0 < α ∧ 0 < β ∧ a = (α : ℝ) / (β : ℝ) := sorry

/-- **Theorem `thm:setperiod` in the normalization of Section 8**: for the slope `α / β`,
every increasing enumeration of `Irrational.projectedSet` has the minimal gap period
`eq:setformula`. -/
theorem set_main_theorem_slope (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) (s : ℤ → ℝ) (hs : StrictMono s)
    (hrange : Set.range s = Irrational.projectedSet ((α : ℝ) / (β : ℝ)) ω) :
    HasPeriodLengthOf (fun i => s (i + 1) - s i) (setPeriod α β ω) := sorry

/-- **Theorem `thm:main` in the normalization of Section 8.** -/
theorem main_theorem_slope (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) (e : ℤ ≃ {z : ℤ × ℤ // z ∈ Irrational.acceptedSet ((α : ℝ) / (β : ℝ)) ω})
    (he : Monotone (fun i => Irrational.tildeP ((α : ℝ) / (β : ℝ)) (e i))) :
    HasPeriodLengthOf
      (fun i => Irrational.tildeP ((α : ℝ) / (β : ℝ)) (e (i + 1)) -
        Irrational.tildeP ((α : ℝ) / (β : ℝ)) (e i))
      (multisetPeriod α β ω) := sorry

/-- The projection of a lattice point onto the line `y = a x` is
`(p̃ / (1 + a²)) · (1, a)`. -/
lemma orthProjReal_toPlane (a : ℝ) (z : ℤ × ℤ) :
    orthProjReal a (toPlane z) =
      (Irrational.tildeP a z / (1 + a ^ 2), a * Irrational.tildeP a z / (1 + a ^ 2)) := sorry

/-- Proof of Proposition `prop:irrational`: the signed position of the projection of a
lattice point along the line `y = a x` is `p̃ / √(1 + a²)`. -/
theorem orthProjReal_toPlane_eq_smul (a : ℝ) (z : ℤ × ℤ) :
    orthProjReal a (toPlane z) = (Irrational.tildeP a z / Real.sqrt (1 + a ^ 2)) •
      ((1 : ℝ) / Real.sqrt (1 + a ^ 2), a / Real.sqrt (1 + a ^ 2)) := sorry

/-- Proof of Proposition `prop:irrational`: `p̃` determines the order of the projected
lattice points along the line `y = a x`, for every real slope `a`: their first coordinates
compare as their values `p̃`. -/
lemma orthProjReal_toPlane_fst_le_iff (a : ℝ) (z w : ℤ × ℤ) :
    (orthProjReal a (toPlane z)).1 ≤ (orthProjReal a (toPlane w)).1 ↔
      Irrational.tildeP a z ≤ Irrational.tildeP a w := sorry

/-- Strict version of `orthProjReal_toPlane_fst_le_iff`. -/
lemma orthProjReal_toPlane_fst_lt_iff (a : ℝ) (z w : ℤ × ℤ) :
    (orthProjReal a (toPlane z)).1 < (orthProjReal a (toPlane w)).1 ↔
      Irrational.tildeP a z < Irrational.tildeP a w := sorry

/-- The real-slope form of `monotone_orthProj_fst_iff`: the projections of a sequence of
lattice points have nondecreasing first coordinates, i.e. are in nondecreasing order along
the line `y = a x`, if and only if the sequence is in nondecreasing order of `p̃`. -/
lemma monotone_orthProjReal_fst_iff (a : ℝ) (f : ℤ → ℤ × ℤ) :
    Monotone (fun i => (orthProjReal a (toPlane (f i))).1) ↔
      Monotone (fun i => Irrational.tildeP a (f i)) := sorry

/-- **Proposition `prop:irrational`, second claim.**  For irrational slope the orthogonal
projection is injective on `ℤ²`. -/
theorem orthProjReal_injective (a : ℝ) (ha : Irrational a) :
    Function.Injective (fun z : ℤ × ℤ => orthProjReal a (toPlane z)) := sorry

/-- Proof of Proposition `prop:irrational`: the Euclidean distance between two projected
lattice points is the absolute difference of their values `p̃`, divided by `√(1 + a²)`, for
every real slope `a`. -/
theorem euclidDist_orthProjReal (a : ℝ) (z w : ℤ × ℤ) :
    euclidDist (orthProjReal a (toPlane z)) (orthProjReal a (toPlane w)) =
      |Irrational.tildeP a z - Irrational.tildeP a w| / Real.sqrt (1 + a ^ 2) := sorry

/-- The enumeration `Irrational.ell` takes exactly the values of the projected set. -/
lemma range_ell (a ω : ℝ) (ha : Irrational a) (ha_pos : 0 < a) (hω : 0 < ω) :
    Set.range (Irrational.ell a ω ha ha_pos hω) = Irrational.projectedSet a ω := sorry

/-- **Section 8, density observation** ("the orbit `{−a m mod 1 : m ∈ ℤ}` is dense in
`[0, 1)`").  For irrational `a`, the fractional parts of the numbers `−a m`, `m ∈ ℤ`, lie in
`[0, 1)`, and every point of `[0, 1)` lies in the closure of their set. -/
theorem dense_fract_orbit (a : ℝ) (ha : Irrational a) :
    Set.range (fun m : ℤ => Int.fract (-a * (m : ℝ))) ⊆ Set.Ico 0 1 ∧
      Set.Ico (0 : ℝ) 1 ⊆ closure (Set.range (fun m : ℤ => Int.fract (-a * (m : ℝ)))) := sorry

/-- **Proof of Proposition `prop:irrational`, Step 2**: if the gap sequence has the period
`λ`, the sum `σ` of `λ` consecutive gaps does not depend on the start,
`ℓ_{i+λ} − ℓ_i = ℓ_λ − ℓ_0` for all `i`.  This is a step of a proof by contradiction: by
`Irrational.prop_irrational` the gap sequence has no period, so no `λ` satisfies `hp`. -/
theorem ell_add_period_sub (a ω : ℝ) (ha : Irrational a) (ha_pos : 0 < a) (hω : 0 < ω)
    (lam : ℕ) (hp : Irrational.IsGapPeriod a ω ha ha_pos hω lam) (i : ℤ) :
    Irrational.ell a ω ha ha_pos hω (i + lam) - Irrational.ell a ω ha ha_pos hω i =
      Irrational.ell a ω ha ha_pos hω lam - Irrational.ell a ω ha ha_pos hω 0 := sorry

/-- **Proof of Proposition `prop:irrational`, Step 2**: if the gap sequence has the period
`λ`, then `σ = ℓ_λ − ℓ_0` is positive and `Λ_A + σ = Λ_A`.  This is a step of a proof by
contradiction: by `Irrational.prop_irrational` the gap sequence has no period, so no `λ`
satisfies `hp`. -/
theorem projectedSet_add_period (a ω : ℝ) (ha : Irrational a) (ha_pos : 0 < a) (hω : 0 < ω)
    (lam : ℕ) (hp : Irrational.IsGapPeriod a ω ha ha_pos hω lam) :
    0 < Irrational.ell a ω ha ha_pos hω lam - Irrational.ell a ω ha ha_pos hω 0 ∧
      (fun x => x + (Irrational.ell a ω ha ha_pos hω lam - Irrational.ell a ω ha ha_pos hω 0)) ''
        Irrational.projectedSet a ω = Irrational.projectedSet a ω := sorry

/-- **Proof of Proposition `prop:irrational`, Step 3**: the forward inclusion `A + v ⊆ A`
reads `(W ∩ s(ℤ²)) + τ ⊆ W ∩ s(ℤ²)` in internal coordinates, where `τ = s(v)`. -/
theorem window_inter_range_add_mem (a ω : ℝ) (v : ℤ × ℤ)
    (hv : ∀ z ∈ Irrational.acceptedSet a ω, z + v ∈ Irrational.acceptedSet a ω) (t : ℝ)
    (ht : t ∈ Irrational.W a ω ∩ Set.range (Irrational.sInternal a)) :
    t + Irrational.sInternal a v ∈ Irrational.W a ω ∩ Set.range (Irrational.sInternal a) := sorry

/-- **Proof of Proposition `prop:irrational`, Step 3**: by the density of `s(ℤ²)`, a real
number `τ` with `(W ∩ s(ℤ²)) + τ ⊆ W` is zero. -/
theorem eq_zero_of_window_inter_range_add_mem (a ω : ℝ) (ha : Irrational a) (ha_pos : 0 < a)
    (hω : 0 < ω) (τ : ℝ)
    (h : ∀ t ∈ Irrational.W a ω ∩ Set.range (Irrational.sInternal a), t + τ ∈ Irrational.W a ω) :
    τ = 0 := sorry

/-- **Proof of Proposition `prop:irrational`, Step 3**: `τ = 0` means `n = a m`, and for
irrational `a` this forces `m = n = 0`.  For irrational `a`, the internal coordinate
`s(v) = n − a m` of a lattice vector `v = (m, n)` vanishes only for `v = 0`. -/
theorem sInternal_eq_zero_iff (a : ℝ) (ha : Irrational a) (v : ℤ × ℤ) :
    Irrational.sInternal a v = 0 ↔ v = 0 := sorry

/-- **Proposition `prop:irrational` for every enumeration.**  For irrational slope, the gap
sequence of every increasing enumeration of the projected set has no period. -/
theorem no_period_of_irrational (a ω : ℝ) (ha : Irrational a) (ha_pos : 0 < a) (hω : 0 < ω)
    (s : ℤ → ℝ) (hs : StrictMono s) (hrange : Set.range s = Irrational.projectedSet a ω) :
    ¬ ∃ L : ℕ, IsPeriodOf (fun i => s (i + 1) - s i) L := sorry

/-- For rational slope, the gap sequence of every increasing enumeration of the projected
set has a period (Corollary `cor:finite`, in the notation of Section 8). -/
theorem exists_period_of_rational (a ω : ℝ) (ha : ¬ Irrational a) (ha_pos : 0 < a)
    (hω : 0 ≤ ω) (s : ℤ → ℝ) (hs : StrictMono s)
    (hrange : Set.range s = Irrational.projectedSet a ω) :
    ∃ L : ℕ, IsPeriodOf (fun i => s (i + 1) - s i) L := sorry

/-- For every positive slope the projected set has an increasing enumeration by `ℤ`. -/
theorem exists_enumeration_projectedSet (a ω : ℝ) (ha_pos : 0 < a) (hω : 0 < ω) :
    ∃ s : ℤ → ℝ, StrictMono s ∧ Set.range s = Irrational.projectedSet a ω := sorry

/-- For every positive slope the accepted set has an enumeration by `ℤ` in nondecreasing
order of the projection. -/
theorem exists_enumeration_acceptedSet (a ω : ℝ) (ha_pos : 0 < a) (hω : 0 < ω) :
    ∃ e : ℤ ≃ {z : ℤ × ℤ // z ∈ Irrational.acceptedSet a ω},
      Monotone (fun i => Irrational.tildeP a (e i)) := sorry

/-- **Remark `rem:dichotomy` (period dichotomy), set convention.**  For a positive slope
`a` and `ω > 0`, the gap sequence has a finite period if and only if `a` is rational. -/
theorem period_dichotomy (a ω : ℝ) (ha_pos : 0 < a) (hω : 0 < ω)
    (s : ℤ → ℝ) (hs : StrictMono s) (hrange : Set.range s = Irrational.projectedSet a ω) :
    (∃ L : ℕ, IsPeriodOf (fun i => s (i + 1) - s i) L) ↔ ¬ Irrational a := sorry

/-- **Remark `rem:dichotomy` (period dichotomy), multiset convention.** -/
theorem period_dichotomy_multiset (a ω : ℝ) (ha_pos : 0 < a) (hω : 0 < ω)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ Irrational.acceptedSet a ω})
    (he : Monotone (fun i => Irrational.tildeP a (e i))) :
    (∃ L : ℕ, IsPeriodOf
        (fun i => Irrational.tildeP a (e (i + 1)) - Irrational.tildeP a (e i)) L) ↔
      ¬ Irrational a := sorry

/-- Proposition `prop:irrational` for the Euclidean gap sequence. -/
theorem no_period_euclidean_of_irrational (a ω : ℝ) (ha : Irrational a) (ha_pos : 0 < a)
    (hω : 0 < ω) (g : ℤ → ℝ × ℝ) (hg : StrictMono (fun i => (g i).1))
    (hrange : Set.range g =
      (fun z : ℤ × ℤ => orthProjReal a (toPlane z)) '' Irrational.acceptedSet a ω) :
    ¬ ∃ L : ℕ, IsPeriodOf (fun i => euclidDist (g (i + 1)) (g i)) L := sorry

/-- An enumeration as in `no_period_euclidean_of_irrational` exists: for irrational slope
the orthogonal projections of the accepted lattice points of Proposition `prop:irrational`
have an enumeration by `ℤ` in increasing order along the line `y = a x`. -/
theorem exists_euclidean_enumeration_of_irrational (a ω : ℝ) (ha : Irrational a)
    (ha_pos : 0 < a) (hω : 0 < ω) :
    ∃ g : ℤ → ℝ × ℝ, StrictMono (fun i => (g i).1) ∧
      Set.range g =
        (fun z : ℤ × ℤ => orthProjReal a (toPlane z)) '' Irrational.acceptedSet a ω := sorry
-- @end dichotomy

-- @begin examples
namespace Examples

/-- Example `ex:degenerate`: `⌊ωα⌋ = ⌊6⌋ = 6`, `⌊ωβ⌋ = ⌊3⌋ = 3`, `N = 6 + 3 + 1 = 10` and
`D = 5`; `D` divides `N`, and `N / D = 10 / 5 = 2`. -/
theorem example_degenerate_levelNumber :
    ⌊(3 : ℝ) * ((2 : ℕ) : ℝ)⌋ = 6 ∧ ⌊(3 : ℝ) * ((1 : ℕ) : ℝ)⌋ = 3 ∧
      (⌊(3 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat = 10 ∧
      2 ^ 2 + 1 ^ 2 = 5 ∧
      (2 ^ 2 + 1 ^ 2) ∣ (⌊(3 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat ∧
      (⌊(3 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat / (2 ^ 2 + 1 ^ 2) =
        2 := sorry

/-- **Example `ex:degenerate`.**  `(α, β, ω) = (2, 1, 3)`: the multiset period length is
`λ = 2` (here `N = 10` and `D = 5`, `example_degenerate_levelNumber`). -/
theorem example_degenerate : IsMultisetPeriodOf 2 1 (acceptedPoints 2 1 3) 2 := sorry

/-- Example `ex:degenerate`: the gap sequence is `(0, 1, 0, 1, …)`. -/
theorem example_degenerate_gaps (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 2 1 3})
    (he : Monotone (fun i => ptilde 2 1 (e i))) :
    ∃ k : ℤ, ∀ i : ℤ,
      ptilde 2 1 (e (i + 1)) - ptilde 2 1 (e i) = if (2 : ℤ) ∣ i + k then 1 else 0 := sorry

/-- Example `ex:degenerate2`: `⌊ωα⌋ = ⌊15⌋ = 15`, `⌊ωβ⌋ = ⌊10⌋ = 10`,
`N = 15 + 10 + 1 = 26` and `D = 13`; `D` divides `N`, and `N / D = 26 / 13 = 2`. -/
theorem example_degenerate2_levelNumber :
    ⌊(5 : ℝ) * ((3 : ℕ) : ℝ)⌋ = 15 ∧ ⌊(5 : ℝ) * ((2 : ℕ) : ℝ)⌋ = 10 ∧
      (⌊(5 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(5 : ℝ) * ((2 : ℕ) : ℝ)⌋ + 1).toNat = 26 ∧
      3 ^ 2 + 2 ^ 2 = 13 ∧
      (3 ^ 2 + 2 ^ 2) ∣ (⌊(5 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(5 : ℝ) * ((2 : ℕ) : ℝ)⌋ + 1).toNat ∧
      (⌊(5 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(5 : ℝ) * ((2 : ℕ) : ℝ)⌋ + 1).toNat / (3 ^ 2 + 2 ^ 2) =
        2 := sorry

/-- **Example `ex:degenerate2`.**  `(α, β, ω) = (3, 2, 5)`: the multiset period length is
`λ = 2` (here `N = 26` and `D = 13`, `example_degenerate2_levelNumber`). -/
theorem example_degenerate2 : IsMultisetPeriodOf 3 2 (acceptedPoints 3 2 5) 2 := sorry

/-- Example `ex:set_lt`, the case `N < D`: `⌊ωα⌋ = 4`, `⌊ωβ⌋ = 6`, `N = 4 + 6 + 1 = 11` and
`D = 13`, so `N < D`. -/
theorem example_set_lt_levelNumber :
    ⌊(2 : ℝ) * ((2 : ℕ) : ℝ)⌋ = 4 ∧ ⌊(2 : ℝ) * ((3 : ℕ) : ℝ)⌋ = 6 ∧
      (⌊(2 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(2 : ℝ) * ((3 : ℕ) : ℝ)⌋ + 1).toNat = 11 ∧
      2 ^ 2 + 3 ^ 2 = 13 ∧
      (⌊(2 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(2 : ℝ) * ((3 : ℕ) : ℝ)⌋ + 1).toNat < 2 ^ 2 + 3 ^ 2 := sorry

/-- **Example `ex:set_lt`.**  `(α, β, ω) = (2, 3, 2)`: both period lengths are `11` (here
`N = 11 < D = 13`, `example_set_lt_levelNumber`). -/
theorem example_set_lt :
    IsMultisetPeriodOf 2 3 (acceptedPoints 2 3 2) 11 ∧
      IsSetPeriodOf 2 3 (acceptedPoints 2 3 2) 11 := sorry

/-- Example `ex:set_eq`, the boundary `N = D`: `N = 5` and `D = 5`, so `N = D` and
`N / D = 1`.  Example `ex:offset` has the same `(α, β, ω)`, hence the same `D = 5`. -/
theorem example_set_eq_levelNumber :
    (⌊(3 / 2 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 / 2 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat = 5 ∧
      2 ^ 2 + 1 ^ 2 = 5 ∧
      (⌊(3 / 2 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 / 2 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat =
        2 ^ 2 + 1 ^ 2 ∧
      (⌊(3 / 2 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 / 2 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat /
        (2 ^ 2 + 1 ^ 2) = 1 := sorry

/-- **Example `ex:set_eq`.**  `(α, β, ω) = (2, 1, 3/2)`: both period lengths are `1` (here
`N = 5 = D`, `example_set_eq_levelNumber`). -/
theorem example_set_eq :
    IsMultisetPeriodOf 2 1 (acceptedPoints 2 1 (3 / 2)) 1 ∧
      IsSetPeriodOf 2 1 (acceptedPoints 2 1 (3 / 2)) 1 := sorry

/-- Example `ex:set_gt`, the case `N > D` with `D ∤ N`: `⌊ωα⌋ = ⌊12⌋ = 12`,
`⌊ωβ⌋ = ⌊16⌋ = 16`, `N = 12 + 16 + 1 = 29`, `D = 9 + 16 = 25` and `N = 1 · D + 4`; hence
`N > D` and `D ∤ N`. -/
theorem example_set_gt_levelNumber :
    ⌊(4 : ℝ) * ((3 : ℕ) : ℝ)⌋ = 12 ∧ ⌊(4 : ℝ) * ((4 : ℕ) : ℝ)⌋ = 16 ∧
      (⌊(4 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(4 : ℝ) * ((4 : ℕ) : ℝ)⌋ + 1).toNat = 29 ∧
      3 ^ 2 + 4 ^ 2 = 25 ∧
      (⌊(4 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(4 : ℝ) * ((4 : ℕ) : ℝ)⌋ + 1).toNat =
        1 * (3 ^ 2 + 4 ^ 2) + 4 ∧
      3 ^ 2 + 4 ^ 2 < (⌊(4 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(4 : ℝ) * ((4 : ℕ) : ℝ)⌋ + 1).toNat ∧
      ¬ (3 ^ 2 + 4 ^ 2) ∣ (⌊(4 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(4 : ℝ) * ((4 : ℕ) : ℝ)⌋ + 1).toNat := sorry

/-- **Example `ex:set_gt`.**  `(α, β, ω) = (3, 4, 4)`: `λ_multiset = 29` and `λ_set = 1`
(here `N = 29` and `D = 25`, `example_set_gt_levelNumber`). -/
theorem example_set_gt :
    IsMultisetPeriodOf 3 4 (acceptedPoints 3 4 4) 29 ∧
      IsSetPeriodOf 3 4 (acceptedPoints 3 4 4) 1 := sorry

/-- Example `ex:set_gt`: the strip consists of the lattice points with level
`r = −16, …, 12`; these are the `N = 29` levels. -/
theorem example_set_gt_levels (z : ℤ × ℤ) :
    z ∈ acceptedPoints 3 4 4 ↔ invariant 3 4 z ∈ Finset.Icc (-16) 12 := sorry

/-- Example `ex:set_gt`, set side: every residue class is hit, so the set of projected
values is all of `ℤ`. -/
theorem example_set_gt_values : ptilde 3 4 '' acceptedPoints 3 4 4 = Set.univ := sorry

/-- Example `ex:set_gt`, set side: the set-valued gap sequence is constant `1, 1, 1, …`. -/
theorem example_set_gt_set_gaps (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde 3 4 '' acceptedPoints 3 4 4) (i : ℤ) :
    s (i + 1) - s i = 1 := sorry

/-- Example `ex:set_gt`: `m = 18`. -/
theorem example_set_gt_m : mRep 3 4 (by decide) = 18 := sorry

/-- Example `ex:set_gt`: the classes hit twice are `{5, 12, 16, 23}`. -/
theorem example_set_gt_heavy (c : ZMod (3 ^ 2 + 4 ^ 2)) :
    ((Finset.Icc (-16 : ℤ) 12).filter (fun r => c_r 3 4 (by decide) r = c)).card = 2 ↔
      c = 5 ∨ c = 12 ∨ c = 16 ∨ c = 23 := sorry

/-- Example `ex:set_gt`: the remaining `21` classes are hit once. -/
theorem example_set_gt_light (c : ZMod (3 ^ 2 + 4 ^ 2)) :
    ((Finset.Icc (-16 : ℤ) 12).filter (fun r => c_r 3 4 (by decide) r = c)).card = 1 ↔
      ¬ (c = 5 ∨ c = 12 ∨ c = 16 ∨ c = 23) := sorry

/-- Example `ex:set_gt` ("exactly `4` classes with multiplicity `2` and the remaining `21`
classes with multiplicity `1`"): the two numbers of classes. -/
theorem example_set_gt_counts :
    (Finset.univ.filter (fun c : ZMod (3 ^ 2 + 4 ^ 2) =>
      ((Finset.Icc (-16 : ℤ) 12).filter (fun r => c_r 3 4 (by decide) r = c)).card = 2)).card
        = 4 ∧
    (Finset.univ.filter (fun c : ZMod (3 ^ 2 + 4 ^ 2) =>
      ((Finset.Icc (-16 : ℤ) 12).filter (fun r => c_r 3 4 (by decide) r = c)).card = 1)).card
        = 21 := sorry

/-- Example `ex:set_gt`: in the `m`-stepping parametrization the heavy classes are the
cyclic interval `{9, 10, 11, 12}`. -/
theorem example_set_gt_preimages (x : ZMod (3 ^ 2 + 4 ^ 2)) :
    (18 * x = 5 ∨ 18 * x = 12 ∨ 18 * x = 16 ∨ 18 * x = 23) ↔
      x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 := sorry

/-- Example `ex:set_gt`: the cyclic interval `{9, 10, 11, 12}` of the preimages has no
translational symmetry except the identity (Lemma `lem:cyclic_interval_stabilizer`): a
translation `x ↦ x + k` of `ℤ/25` that maps the interval onto itself has `k = 0`. -/
theorem example_set_gt_stabilizer (k : ZMod (3 ^ 2 + 4 ^ 2))
    (hk : ∀ x : ZMod (3 ^ 2 + 4 ^ 2),
      (x + k = 9 ∨ x + k = 10 ∨ x + k = 11 ∨ x + k = 12) ↔
        (x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12)) : k = 0 := sorry

/-- Example `ex:set_gt`, multiset side: every window `[p, p + 25)` of length `D = 25` of the
`p̃`-axis contains exactly `N = 29` projected entries, counted with multiplicity. -/
theorem example_set_gt_window_count (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 3 4 4})
    (he : Monotone (fun i => ptilde 3 4 (e i))) (p : ℤ) :
    {i : ℤ | p ≤ ptilde 3 4 (e i) ∧ ptilde 3 4 (e i) < p + 25}.ncard = 29 := sorry

/-- Example `ex:set_gt`, multiset side, for a window with a real left end: every window
`[x, x + 25)` of length `D = 25` of the `p̃`-axis, `x` real, contains exactly `N = 29`
projected entries, counted with multiplicity.  The `p̃`-values are integers, so this
window contains the same entries as `[⌈x⌉, ⌈x⌉ + 25)`. -/
theorem example_set_gt_window_count_real (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 3 4 4})
    (he : Monotone (fun i => ptilde 3 4 (e i))) (x : ℝ) :
    {i : ℤ | x ≤ (ptilde 3 4 (e i) : ℝ) ∧ (ptilde 3 4 (e i) : ℝ) < x + 25}.ncard = 29 := sorry

/-- Example `ex:set_gt`: every block of `29` gaps has four zeros and `25` ones. -/
theorem example_set_gt_block (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 3 4 4})
    (he : Monotone (fun i => ptilde 3 4 (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde 3 4 (e j)) i 29 =
      Multiset.replicate 25 1 + Multiset.replicate 4 0 := sorry

/-- Example `ex:set_gt`: the `29` gaps of a block sum to `D = 25`. -/
theorem example_set_gt_block_sum (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 3 4 4})
    (he : Monotone (fun i => ptilde 3 4 (e i))) (i : ℤ) :
    (gapBlock (fun j => ptilde 3 4 (e j)) i 29).sum = 25 := sorry

/-- Example `ex:offset`: the two windows `[t − ωβ, t + ωα]` and the integers in them.  For
`t = 0` the window is `[−3/2, 3]`, and the integers in it are `−1, …, 3`; for `t = −1/4` it
is `[−7/4, 11/4]`, and the integers in it are only `−1, 0, 1, 2`. -/
theorem example_offset_window (r : ℤ) :
    ((0 : ℝ) - 3 / 2 * ((1 : ℕ) : ℝ) = -3 / 2 ∧ (0 : ℝ) + 3 / 2 * ((2 : ℕ) : ℝ) = 3) ∧
      ((-1 / 4 : ℝ) - 3 / 2 * ((1 : ℕ) : ℝ) = -7 / 4 ∧
        (-1 / 4 : ℝ) + 3 / 2 * ((2 : ℕ) : ℝ) = 11 / 4) ∧
      (((-3 / 2 : ℝ) ≤ r ∧ (r : ℝ) ≤ 3) ↔ r ∈ Finset.Icc (-1 : ℤ) 3) ∧
      (((-7 / 4 : ℝ) ≤ r ∧ (r : ℝ) ≤ 11 / 4) ↔ r ∈ Finset.Icc (-1 : ℤ) 2) := sorry

/-- Example `ex:offset`, the levels of the lattice points: a lattice point lies in the strip
(`t = 0`) if and only if its level is one of `−1, …, 3`, and in the shifted strip `C_t` with
`t = −1/4` if and only if its level is one of `−1, 0, 1, 2`.  The two windows are evaluated in
`example_offset_window`. -/
theorem example_offset_levels (z : ℤ × ℤ) :
    (z ∈ acceptedPoints 2 1 (3 / 2) ↔ invariant 2 1 z ∈ Finset.Icc (-1) 3) ∧
      (z ∈ acceptedPointsShifted 2 1 (3 / 2) (-1 / 4) ↔
        invariant 2 1 z ∈ Finset.Icc (-1) 2) := sorry

/-- **Example `ex:offset`.**  `(2, 1, 3/2)`: `N_0 = 5` and `N_{−1/4} = 4`. -/
theorem example_offset_levelCount :
    levelCount 2 1 (3 / 2) 0 = 5 ∧ levelCount 2 1 (3 / 2) (-1 / 4) = 4 := sorry

/-- Example `ex:offset`: `m = 3`. -/
theorem example_offset_m : mRep 2 1 (by decide) = 3 := sorry

/-- Example `ex:offset`: the residues `3 r mod 5` for `r = −1, …, 2`. -/
theorem example_offset_residues :
    (List.range 4).map (fun j : ℕ => (c_r 2 1 (by decide) (-1 + (j : ℤ))).val) =
      [2, 0, 3, 1] := sorry

/-- Example `ex:offset`: the projected values are the integers not congruent to `4`
modulo `5`. -/
theorem example_offset_values :
    ptilde 2 1 '' acceptedPointsShifted 2 1 (3 / 2) (-1 / 4) =
      {p : ℤ | (p : ZMod 5) ≠ 4} := sorry

/-- Example `ex:offset`: both periods equal `N_t = 4`. -/
theorem example_offset_periods :
    IsMultisetPeriodOf 2 1 (acceptedPointsShifted 2 1 (3 / 2) (-1 / 4)) 4 ∧
      IsSetPeriodOf 2 1 (acceptedPointsShifted 2 1 (3 / 2) (-1 / 4)) 4 := sorry

/-- Example `ex:offset`, set convention: every block of four consecutive gaps consists of
three gaps `1` and one gap `2`. -/
theorem example_offset_block (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde 2 1 '' acceptedPointsShifted 2 1 (3 / 2) (-1 / 4))
    (i : ℤ) : gapBlock s i 4 = {1, 1, 1, 2} := sorry

/-- Example `ex:offset`, multiset convention: every block of four consecutive gaps consists
of three gaps `1` and one gap `2`. -/
theorem example_offset_block_multiset
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted 2 1 (3 / 2) (-1 / 4)})
    (he : Monotone (fun i => ptilde 2 1 (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde 2 1 (e j)) i 4 = {1, 1, 1, 2} := sorry

/-- Example `ex:offset`, set convention: the gap sequence is
`(…, 1, 1, 1, 2, 1, 1, 1, 2, …)`.  Up to a shift `k` of the index, the gap after the
position `i` is `2` if `4 ∣ i + k`, and `1` otherwise. -/
theorem example_offset_gaps (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde 2 1 '' acceptedPointsShifted 2 1 (3 / 2) (-1 / 4)) :
    ∃ k : ℤ, ∀ i : ℤ, s (i + 1) - s i = if (4 : ℤ) ∣ i + k then 2 else 1 := sorry

/-- Example `ex:offset`, multiset convention: the gap sequence is
`(…, 1, 1, 1, 2, 1, 1, 1, 2, …)`, as in `example_offset_gaps`. -/
theorem example_offset_gaps_multiset
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted 2 1 (3 / 2) (-1 / 4)})
    (he : Monotone (fun i => ptilde 2 1 (e i))) :
    ∃ k : ℤ, ∀ i : ℤ,
      ptilde 2 1 (e (i + 1)) - ptilde 2 1 (e i) = if (4 : ℤ) ∣ i + k then 2 else 1 := sorry

/-- **Example `ex:gapvalues`.**  `(2, 3, 1)`: `m = 8`. -/
theorem example_gapvalues_m : mRep 2 3 (by decide) = 8 := sorry

/-- Example `ex:gapvalues`: `3/5` and `2/3` are neighbours in the Farey sequence of
order `6`. -/
theorem example_gapvalues_farey : FareyConsecutive 6 (3 / 5) (2 / 3) := sorry

/-- Example `ex:gapvalues`: the two neighbours enclose `m/D`, that is,
`3/5 < 8/13 < 2/3`. -/
theorem example_gapvalues_between :
    (3 / 5 : ℚ) < (mRep 2 3 (by decide) : ℚ) / ((2 ^ 2 + 3 ^ 2 : ℕ) : ℚ) ∧
      (mRep 2 3 (by decide) : ℚ) / ((2 ^ 2 + 3 ^ 2 : ℕ) : ℚ) < 2 / 3 := sorry

/-- Example `ex:gapvalues`: `γ = 1` and `γ' = 2`. -/
theorem example_gapvalues_gammas :
    fareyGamma 8 13 (3 / 5) = 1 ∧ fareyGamma' 8 13 (2 / 3) = 2 := sorry

/-- Example `ex:gapvalues`: `N = 6` and `D = 13`, so `N < D`. -/
theorem example_gapvalues_levelNumber :
    (⌊(1 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(1 : ℝ) * ((3 : ℕ) : ℝ)⌋ + 1).toNat = 6 ∧
      2 ^ 2 + 3 ^ 2 = 13 ∧
      (⌊(1 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(1 : ℝ) * ((3 : ℕ) : ℝ)⌋ + 1).toNat < 2 ^ 2 + 3 ^ 2 := sorry

/-- Example `ex:gapvalues`: the strip consists of the lattice points with level
`r = −3, …, 2`. -/
theorem example_gapvalues_levels (z : ℤ × ℤ) :
    z ∈ acceptedPoints 2 3 1 ↔ invariant 2 3 z ∈ Finset.Icc (-3) 2 := sorry

/-- Example `ex:gapvalues`, set convention: every block of six consecutive gaps consists of
one gap `1`, three gaps `2` and two gaps `3`. -/
theorem example_gapvalues_block (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde 2 3 '' acceptedPoints 2 3 1) (i : ℤ) :
    gapBlock s i 6 = {1, 2, 2, 2, 3, 3} := sorry

/-- Example `ex:gapvalues`, multiset convention: every block of six consecutive gaps consists
of one gap `1`, three gaps `2` and two gaps `3`. -/
theorem example_gapvalues_block_multiset
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 2 3 1})
    (he : Monotone (fun i => ptilde 2 3 (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde 2 3 (e j)) i 6 = {1, 2, 2, 2, 3, 3} := sorry

/-- Example `ex:gapvalues`: the residues `8 r mod 13` for `r = −3, …, 2`. -/
theorem example_gapvalues_residues :
    (List.range 6).map (fun j : ℕ => (c_r 2 3 (by decide) (-3 + (j : ℤ))).val) =
      [2, 10, 5, 0, 8, 3] := sorry

/-- Example `ex:gapvalues`: after every value `s i` that is a multiple of `13`, the next six
values are `s i + 2`, `s i + 3`, `s i + 5`, `s i + 8`, `s i + 10` and `s i + 13`.  For
`s i = 0` these are the sorted values `0, 2, 3, 5, 8, 10, 13` of the paper
(`example_gapvalues_order_zero`). -/
theorem example_gapvalues_order (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde 2 3 '' acceptedPoints 2 3 1) (i : ℤ)
    (hi : (13 : ℤ) ∣ s i) :
    s (i + 1) = s i + 2 ∧ s (i + 2) = s i + 3 ∧ s (i + 3) = s i + 5 ∧
      s (i + 4) = s i + 8 ∧ s (i + 5) = s i + 10 ∧ s (i + 6) = s i + 13 := sorry

/-- Example `ex:gapvalues`, set convention: the sorted values `0, 2, 3, 5, 8, 10, 13`.  The
value `0` occurs, and the next six values are `2, 3, 5, 8, 10, 13`. -/
theorem example_gapvalues_order_zero (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde 2 3 '' acceptedPoints 2 3 1) :
    ∃ i : ℤ, s i = 0 ∧ s (i + 1) = 2 ∧ s (i + 2) = 3 ∧ s (i + 3) = 5 ∧
      s (i + 4) = 8 ∧ s (i + 5) = 10 ∧ s (i + 6) = 13 := sorry

/-- Example `ex:gapvalues`, set convention: after every value `s i` that is a multiple of
`13`, the next six gaps are `2, 1, 2, 3, 2, 3`.  For `s i = 0`
(`example_gapvalues_order_zero`) these are the gaps of the sorted values
`0, 2, 3, 5, 8, 10, 13` of the paper. -/
theorem example_gapvalues_gaps (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde 2 3 '' acceptedPoints 2 3 1) (i : ℤ)
    (hi : (13 : ℤ) ∣ s i) :
    s (i + 1) - s i = 2 ∧ s (i + 2) - s (i + 1) = 1 ∧ s (i + 3) - s (i + 2) = 2 ∧
      s (i + 4) - s (i + 3) = 3 ∧ s (i + 5) - s (i + 4) = 2 ∧ s (i + 6) - s (i + 5) = 3 := sorry

/-- Example `ex:gapvalues`, multiset convention: the sorted values `0, 2, 3, 5, 8, 10, 13`.
The value `0` occurs, and the next six values are `2, 3, 5, 8, 10, 13`. -/
theorem example_gapvalues_order_zero_multiset
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 2 3 1})
    (he : Monotone (fun i => ptilde 2 3 (e i))) :
    ∃ i : ℤ, ptilde 2 3 (e i) = 0 ∧ ptilde 2 3 (e (i + 1)) = 2 ∧ ptilde 2 3 (e (i + 2)) = 3 ∧
      ptilde 2 3 (e (i + 3)) = 5 ∧ ptilde 2 3 (e (i + 4)) = 8 ∧ ptilde 2 3 (e (i + 5)) = 10 ∧
      ptilde 2 3 (e (i + 6)) = 13 := sorry

/-- Example `ex:gapvalues`, multiset convention: after every value that is a multiple of
`13`, the next six gaps are `2, 1, 2, 3, 2, 3`. -/
theorem example_gapvalues_gaps_multiset
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 2 3 1})
    (he : Monotone (fun i => ptilde 2 3 (e i))) (i : ℤ) (hi : (13 : ℤ) ∣ ptilde 2 3 (e i)) :
    ptilde 2 3 (e (i + 1)) - ptilde 2 3 (e i) = 2 ∧
      ptilde 2 3 (e (i + 2)) - ptilde 2 3 (e (i + 1)) = 1 ∧
      ptilde 2 3 (e (i + 3)) - ptilde 2 3 (e (i + 2)) = 2 ∧
      ptilde 2 3 (e (i + 4)) - ptilde 2 3 (e (i + 3)) = 3 ∧
      ptilde 2 3 (e (i + 5)) - ptilde 2 3 (e (i + 4)) = 2 ∧
      ptilde 2 3 (e (i + 6)) - ptilde 2 3 (e (i + 5)) = 3 := sorry

/-- Figures `fig:construction` and `fig:tracks`, `(α, β, ω) = (2, 1, 1)`: `⌊ωα⌋ = 2`,
`⌊ωβ⌋ = 1`, `N = 2 + 1 + 1 = 4` and `D = 4 + 1 = 5`. -/
theorem figure_tracks_levelNumber :
    ⌊(1 : ℝ) * ((2 : ℕ) : ℝ)⌋ = 2 ∧ ⌊(1 : ℝ) * ((1 : ℕ) : ℝ)⌋ = 1 ∧
      (⌊(1 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(1 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat = 4 ∧
      2 ^ 2 + 1 ^ 2 = 5 := sorry

/-- Figure `fig:tracks`: the admissible values of the invariant are `r ∈ {−1, 0, 1, 2}`,
which give the `N = 4` tracks. -/
theorem figure_tracks_levels (z : ℤ × ℤ) :
    z ∈ acceptedPoints 2 1 1 ↔ invariant 2 1 z ∈ Finset.Icc (-1) 2 := sorry

/-- Figure `fig:construction`: for `(α, β, ω) = (2, 1, 1)` the closed strip is
`l(x) = 2x − 2 ≤ y ≤ 2x + 1 = u(x)`. -/
theorem figure_construction_strip (z : ℤ × ℤ) :
    z ∈ acceptedPoints 2 1 1 ↔ 2 * z.1 - 2 ≤ z.2 ∧ z.2 ≤ 2 * z.1 + 1 := sorry

/-- Figure `fig:construction`: the accepted lattice points with `0 ≤ x ≤ 3` are the sixteen
points drawn in the figure. -/
theorem figure_construction_points (z : ℤ × ℤ) (h0 : 0 ≤ z.1) (h3 : z.1 ≤ 3) :
    z ∈ acceptedPoints 2 1 1 ↔
      z ∈ ({(0, -2), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3),
        (2, 2), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (3, 7)} : Set (ℤ × ℤ)) := sorry

/-- Figure `fig:multiset-vs-set`, `(α, β) = (1, 2)` and `ω ∈ [2, 5/2)`: `⌊ωα⌋ = 2`,
`⌊ωβ⌋ = 4`, `N = 2 + 4 + 1 = 7` and `D = 1 + 4 = 5`. -/
theorem figure_conventions_levelNumber (ω : ℝ) (h2 : 2 ≤ ω) (h52 : ω < 5 / 2) :
    ⌊ω * ((1 : ℕ) : ℝ)⌋ = 2 ∧ ⌊ω * ((2 : ℕ) : ℝ)⌋ = 4 ∧
      (⌊ω * ((1 : ℕ) : ℝ)⌋ + ⌊ω * ((2 : ℕ) : ℝ)⌋ + 1).toNat = 7 ∧ 1 ^ 2 + 2 ^ 2 = 5 := sorry

/-- Figure `fig:multiset-vs-set`: the strip consists of the lattice points with level
`r = −4, …, 2`; these are the `N = 7` levels. -/
theorem figure_conventions_levels (ω : ℝ) (h2 : 2 ≤ ω) (h52 : ω < 5 / 2) (z : ℤ × ℤ) :
    z ∈ acceptedPoints 1 2 ω ↔ invariant 1 2 z ∈ Finset.Icc (-4) 2 := sorry

/-- Figure `fig:multiset-vs-set`: `m = 2`. -/
theorem figure_conventions_m : mRep 1 2 (by decide) = 2 := sorry

/-- Figure `fig:multiset-vs-set`: the residue classes `0, 1, 2, 3, 4` are hit
`1, 1, 2, 1, 2` times. -/
theorem figure_conventions_multiplicities (c : ZMod (1 ^ 2 + 2 ^ 2)) :
    ((Finset.Icc (-4 : ℤ) 2).filter (fun r => c_r 1 2 (by decide) r = c)).card =
      if c = 2 ∨ c = 4 then 2 else 1 := sorry

/-- Figure `fig:multiset-vs-set`, top (multiset convention): every block of `N = 7` gaps has
two zero gaps and five gaps `1`. -/
theorem figure_conventions_block (ω : ℝ) (h2 : 2 ≤ ω) (h52 : ω < 5 / 2)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 1 2 ω})
    (he : Monotone (fun i => ptilde 1 2 (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde 1 2 (e j)) i 7 =
      Multiset.replicate 5 1 + Multiset.replicate 2 0 := sorry

/-- Figure `fig:multiset-vs-set`, bottom (set convention): every class is hit, so all gaps
equal `1`.  The hypotheses on `ω` are the parameter set of the figure; the conclusion uses
only `N ≥ D` (Corollary `cor:gapvalues`). -/
theorem figure_conventions_set_gaps (ω : ℝ) (h2 : 2 ≤ ω) (h52 : ω < 5 / 2) (s : ℤ → ℤ)
    (hs : StrictMono s) (hrange : Set.range s = ptilde 1 2 '' acceptedPoints 1 2 ω) (i : ℤ) :
    s (i + 1) - s i = 1 := sorry

/-- Figure `fig:heavy-set`, `(α, β, ω) = (3, 2, 17/3)`: `⌊ωα⌋ = 17`, `⌊ωβ⌋ = ⌊34/3⌋ = 11`,
`N = 17 + 11 + 1 = 29`, `D = 9 + 4 = 13` and `N = qD + s` with `q = 2`, `s = 3`. -/
theorem figure_heavy_levelNumber :
    ⌊(17 / 3 : ℝ) * ((3 : ℕ) : ℝ)⌋ = 17 ∧ ⌊(17 / 3 : ℝ) * ((2 : ℕ) : ℝ)⌋ = 11 ∧
      (⌊(17 / 3 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(17 / 3 : ℝ) * ((2 : ℕ) : ℝ)⌋ + 1).toNat = 29 ∧
      3 ^ 2 + 2 ^ 2 = 13 ∧
      (⌊(17 / 3 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(17 / 3 : ℝ) * ((2 : ℕ) : ℝ)⌋ + 1).toNat =
        2 * (3 ^ 2 + 2 ^ 2) + 3 := sorry

/-- Figure `fig:heavy-set`: the strip consists of the lattice points with level
`r = −11, …, 17`; these are the `N = 29` levels. -/
theorem figure_heavy_levels (z : ℤ × ℤ) :
    z ∈ acceptedPoints 3 2 (17 / 3) ↔ invariant 3 2 z ∈ Finset.Icc (-11) 17 := sorry

/-- Figure `fig:heavy-set`: `m = 5`. -/
theorem figure_heavy_m : mRep 3 2 (by decide) = 5 := sorry

/-- Figure `fig:heavy-set`: in the `m`-stepping parametrization `μ̂(x) = μ(m x)` the heavy
set is `H = {2, 3, 4}`: these classes are hit `q + 1 = 3` times, the other ten `q = 2`
times. -/
theorem figure_heavy_set (x : ZMod (3 ^ 2 + 2 ^ 2)) :
    ((Finset.Icc (-11 : ℤ) 17).filter (fun r => c_r 3 2 (by decide) r = 5 * x)).card =
      if x = 2 ∨ x = 3 ∨ x = 4 then 3 else 2 := sorry

end Examples
-- @end examples

end CutAndProject
