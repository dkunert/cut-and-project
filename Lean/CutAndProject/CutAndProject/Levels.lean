import CutAndProject.Window

/-!
# The period theorems for the lattice points with level in `[a, b]`

`Window.lean` proves both period theorems for every enumeration of an abstract
window: a modulus `D`, a multiplier `u`, a first level `r0` and a number `N` of
levels.  This file lifts them to lattice points.  Fix coprime `α`, `β` and an
integer interval `[a, b]` of levels, and let `S` be the set of lattice points
`z` whose invariant `r = αx − βy` lies in `[a, b]`.  Then `D = α² + β²`, the
multiplier is the geometric one, the first level is `a` and `N = b + 1 − a`.

Every statement takes the set as `S` together with
`hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b`.  So the strip of
Section 2 (`mem_acceptedPoints_iff_levels`) and a shifted strip (Corollary
`cor:offset`) can be plugged in as they are.

* `neZero_sq_add_sq` -- `D = α² + β²` is positive for coprime `α`, `β`.
* `levels_fibre_finite`, `levels_fibre_ncard`, `image_ptilde_levels` -- Steps 1
  and 2 of the paper (equations `eq:r_range`, `eq:solution`, `eq:residue`): the
  number of points of `S` with projection `p̃ = p` is the hit counter at the
  residue of `p`.
* `isWindowEnum_of_enumeration`, `isWindowSetEnum_of_range` -- a nondecreasing
  enumeration of `S` and an increasing enumeration of its projected values are
  enumerations of the window in the sense of `Window.lean`.
* `main_theorem_levels` -- Theorem `thm:main` for the levels `[a, b]`: the gap
  sequence has minimal period `N / D` if `D ∣ N`, and `N` otherwise.
* `set_main_theorem_levels` -- Theorem `thm:setperiod` for the levels `[a, b]`:
  the set-valued gap sequence has minimal period `N` if `N < D`, and `1`
  otherwise.
* `exists_levels_enumeration`, `exists_levels_set_enumeration` -- such
  enumerations exist if `a ≤ b`, so the two theorems are not vacuous.
* `ptilde_enumeration_add_N`, `ptilde_enumeration_eq_ediv` -- the two facts
  behind the periods: `p̃_s^{(i+N)} = p̃_s^{(i)} + D` (proof of Proposition
  `prop:generic_period`), and for `D ∣ N` every integer is listed `N / D` times
  (proof of Theorem `thm:degenerate`).
* `ptilde_enumeration_gap_of_dvd` -- hence, for `D ∣ N`, the gap sequence is
  `0, …, 0, 1` with `N / D − 1` zeros, repeated (proof of Theorem
  `thm:degenerate`).
* `ptilde_enumeration_eq_windowSeq`, `periodic_gap_levels` -- proof of
  Proposition `prop:generic_period`: up to a translation of the index, the
  enumerated projected values are the model sequence
  `p̃_s^{(kN + j)} = kD + v_j` of `Window.lean`, and `N` is a period of the gap
  sequence, whether `D` divides `N` or not.

The period theorems need no hypothesis `a ≤ b`: an enumeration by `ℤ` makes the
set `S` nonempty.
-/

namespace CutAndProject

section Levels

/-! ### Lattice points with level in `[a, b]` -/

/-- `D = α² + β²` is positive for coprime `α`, `β`. -/
lemma neZero_sq_add_sq (α β : ℕ) (h : Nat.Coprime α β) : NeZero (α ^ 2 + β ^ 2) := by
  refine ⟨fun h0 => ?_⟩
  -- `α² + β² = 0` forces `α = β = 0`, and `0`, `0` are not coprime
  obtain ⟨hα, hβ⟩ := Nat.add_eq_zero_iff.mp h0
  rw [pow_eq_zero_iff two_ne_zero] at hα hβ
  subst hα hβ
  exact zero_ne_one ((Nat.coprime_zero_left 0).mp h)

/-- The fibre of the projection over `p` in a set `S` given by its levels is the fibre of
`card_fibre_of_level_interval`. -/
private lemma levels_fibre_eq (α β : ℕ) (a b : ℤ) (S : Set (ℤ × ℤ))
    (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b) (p : ℤ) :
    {z : ℤ × ℤ | z ∈ S ∧ ptilde α β z = p} =
      {z | invariant α β z ∈ (↑(Finset.Icc a b) : Set ℤ) ∧ ptilde α β z = p} := by
  ext z
  simp only [Set.mem_setOf_eq, Finset.mem_coe, hS]

/-- Only finitely many lattice points with level in `[a, b]` project to a given integer. -/
lemma levels_fibre_finite (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b) (p : ℤ) :
    {z : ℤ × ℤ | z ∈ S ∧ ptilde α β z = p}.Finite := by
  haveI := neZero_sq_add_sq α β h
  -- the invariant maps the fibre injectively into the finite interval `[a, b]`
  have hbij := invariant_bijOn α β h (↑(Finset.Icc a b) : Set ℤ) p
  rw [levels_fibre_eq α β a b S hS p]
  exact Set.Finite.of_injOn hbij.mapsTo hbij.injOn
    ((Finset.finite_toSet _).subset (fun r hr => hr.1))

/-- `card_fibre_of_level_interval`, for a set `S` given by its levels, as an `ncard`. -/
lemma levels_fibre_ncard (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b) (p : ℤ) :
    {z : ℤ × ℤ | z ∈ S ∧ ptilde α β z = p}.ncard =
      count_hits_unit (α ^ 2 + β ^ 2) (multiplier α β h)
        (a : ZMod (α ^ 2 + β ^ 2)).val (b + 1 - a).toNat (p : ZMod (α ^ 2 + β ^ 2)) := by
  rw [levels_fibre_eq α β a b S hS p, ← Nat.card_coe_set_eq]
  exact card_fibre_of_level_interval α β h a b p

/-- The projected values of `S` are the integers whose residue is hit. -/
lemma image_ptilde_levels (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b) :
    ptilde α β '' S =
      {p : ℤ | 1 ≤ count_hits_unit (α ^ 2 + β ^ 2) (multiplier α β h)
        (a : ZMod (α ^ 2 + β ^ 2)).val (b + 1 - a).toNat (p : ZMod (α ^ 2 + β ^ 2))} := by
  ext p
  rw [Set.mem_image, Set.mem_setOf_eq, ← levels_fibre_ncard α β h a b S hS p,
    Order.one_le_iff_pos, Set.ncard_pos (levels_fibre_finite α β h a b S hS p)]
  -- `{z | z ∈ S ∧ p̃ z = p}.Nonempty` unfolds to `∃ z, z ∈ S ∧ p̃ z = p`
  exact Iff.rfl

/-- The fibre of the projection on the subtype of `S` is the preimage of the fibre in `S`. -/
private lemma levels_subtype_fibre_eq (α β : ℕ) (S : Set (ℤ × ℤ)) (p : ℤ) :
    {x : {z : ℤ × ℤ // z ∈ S} | ptilde α β x.1 = p} =
      Subtype.val ⁻¹' {z : ℤ × ℤ | z ∈ S ∧ ptilde α β z = p} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_preimage, x.2, true_and]

/-- `levels_fibre_finite` on the subtype of `S`. -/
private lemma levels_subtype_fibre_finite (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b) (p : ℤ) :
    {x : {z : ℤ × ℤ // z ∈ S} | ptilde α β x.1 = p}.Finite := by
  rw [levels_subtype_fibre_eq]
  exact (levels_fibre_finite α β h a b S hS p).preimage Subtype.val_injective.injOn

/-- `levels_fibre_ncard` on the subtype of `S`. -/
private lemma levels_subtype_fibre_ncard (α β : ℕ) (h : Nat.Coprime α β)
    [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b) (p : ℤ) :
    {x : {z : ℤ × ℤ // z ∈ S} | ptilde α β x.1 = p}.ncard =
      count_hits_unit (α ^ 2 + β ^ 2) (multiplier α β h)
        (a : ZMod (α ^ 2 + β ^ 2)).val (b + 1 - a).toNat (p : ZMod (α ^ 2 + β ^ 2)) := by
  have hsub : {z : ℤ × ℤ | z ∈ S ∧ ptilde α β z = p} ⊆
      Set.range (Subtype.val : {z : ℤ × ℤ // z ∈ S} → ℤ × ℤ) := by
    rintro z ⟨hz, _⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  rw [levels_subtype_fibre_eq,
    Set.ncard_preimage_of_injective_subset_range Subtype.val_injective hsub,
    levels_fibre_ncard α β h a b S hS p]

/-- A nondecreasing enumeration of the lattice points with level in `[a, b]` is an
enumeration of the window with first level `a` and `b + 1 − a` levels. -/
theorem isWindowEnum_of_enumeration (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (a b : ℤ) (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) :
    IsWindowEnum (α ^ 2 + β ^ 2) (multiplier α β h) (a : ZMod (α ^ 2 + β ^ 2)).val
      (b + 1 - a).toNat (fun i => ptilde α β (e i)) := by
  -- `e` is a bijection: the fibre of the sequence over `p` is the preimage under `e` of the
  -- fibre of the projection on the subtype of `S`
  refine ⟨he, fun p => ?_, fun p => ?_⟩
  · change (e ⁻¹' {x : {z : ℤ × ℤ // z ∈ S} | ptilde α β x.1 = p}).Finite
    exact (levels_subtype_fibre_finite α β h a b S hS p).preimage e.injective.injOn
  · change (e ⁻¹' {x : {z : ℤ × ℤ // z ∈ S} | ptilde α β x.1 = p}).ncard = _
    rw [Set.ncard_preimage_of_injective_subset_range e.injective fun x _ => e.surjective x,
      levels_subtype_fibre_ncard α β h a b S hS p]

/-- An increasing enumeration of the projected values is a set enumeration of the window. -/
theorem isWindowSetEnum_of_range (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (a b : ℤ) (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' S) :
    IsWindowSetEnum (α ^ 2 + β ^ 2) (multiplier α β h) (a : ZMod (α ^ 2 + β ^ 2)).val
      (b + 1 - a).toNat s :=
  ⟨hs, by rw [hrange, image_ptilde_levels α β h a b S hS]⟩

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
       else (b + 1 - a).toNat) := by
  haveI := neZero_sq_add_sq α β h
  exact window_main_theorem (isWindowEnum_of_enumeration α β h a b S hS e he)

/-- **Set period theorem for an arbitrary interval `[a, b]` of levels.**  Theorem
`thm:setperiod` of the paper for the lattice points with level in `[a, b]`: let `s` enumerate
the set of their projected values in increasing order.  Then the gap sequence has minimal
period `N` if `N < D`, and `1` otherwise. -/
theorem set_main_theorem_levels (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' S) :
    HasPeriodLength (fun i => s (i + 1) - s i)
      (if (b + 1 - a).toNat < α ^ 2 + β ^ 2 then (b + 1 - a).toNat else 1) := by
  haveI := neZero_sq_add_sq α β h
  exact window_set_main_theorem (isWindowSetEnum_of_range α β h a b S hS s hs hrange)

/-- An enumeration as in `main_theorem_levels` exists if `a ≤ b`. -/
theorem exists_levels_enumeration (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ) (hab : a ≤ b)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b) :
    ∃ e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}, Monotone (fun i => ptilde α β (e i)) := by
  haveI := neZero_sq_add_sq α β h
  have hN : 0 < (b + 1 - a).toNat := by omega
  have hmodel := isWindowEnum_windowSeq (α ^ 2 + β ^ 2) (multiplier α β h)
    (a : ZMod (α ^ 2 + β ^ 2)).val (b + 1 - a).toNat hN
  -- enumerate `S` along the model sequence of the window: the fibres have the same sizes
  obtain ⟨e, he⟩ := exists_equiv_of_fibre_ncard
    (fun x : {z : ℤ × ℤ // z ∈ S} => ptilde α β x.1) _
    (levels_subtype_fibre_finite α β h a b S hS) hmodel.fibre_finite
    (fun p => (levels_subtype_fibre_ncard α β h a b S hS p).trans (hmodel.fibre_ncard p).symm)
  refine ⟨e, ?_⟩
  rw [show (fun i => ptilde α β (e i)) = windowSeq (α ^ 2 + β ^ 2) (multiplier α β h)
    (a : ZMod (α ^ 2 + β ^ 2)).val (b + 1 - a).toNat from funext he]
  exact hmodel.mono

/-- An enumeration as in `set_main_theorem_levels` exists if `a ≤ b`. -/
theorem exists_levels_set_enumeration (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ) (hab : a ≤ b)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b) :
    ∃ s : ℤ → ℤ, StrictMono s ∧ Set.range s = ptilde α β '' S := by
  haveI := neZero_sq_add_sq α β h
  have hN : 0 < (b + 1 - a).toNat := by omega
  obtain ⟨s, hs⟩ := exists_isWindowSetEnum (α ^ 2 + β ^ 2) (multiplier α β h)
    (a : ZMod (α ^ 2 + β ^ 2)).val (b + 1 - a).toNat hN
  exact ⟨s, hs.strictMono, by rw [image_ptilde_levels α β h a b S hS, hs.range_eq]⟩

/-- `p̃_s^{(i+N)} = p̃_s^{(i)} + D` for the enumerated lattice points (proof of Proposition
`prop:generic_period`). -/
theorem ptilde_enumeration_add_N (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) (i : ℤ) :
    ptilde α β (e (i + ((b + 1 - a).toNat : ℤ))) =
      ptilde α β (e i) + ((α ^ 2 + β ^ 2 : ℕ) : ℤ) := by
  haveI := neZero_sq_add_sq α β h
  exact (isWindowEnum_of_enumeration α β h a b S hS e he).add_N i

/-- Proof of Theorem `thm:degenerate`: if `D ∣ N`, every integer is listed `N / D` times. -/
theorem ptilde_enumeration_eq_ediv (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (hdvd : (α ^ 2 + β ^ 2) ∣ (b + 1 - a).toNat)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) :
    ∃ k : ℤ, ∀ i, ptilde α β (e i) =
      (i + k) / (((b + 1 - a).toNat / (α ^ 2 + β ^ 2) : ℕ) : ℤ) := by
  haveI := neZero_sq_add_sq α β h
  exact (isWindowEnum_of_enumeration α β h a b S hS e he).exists_shift_eq_ediv hdvd

/-- Proof of Theorem `thm:degenerate`: if `D ∣ N`, the gap sequence is `0, …, 0, 1` with
`N / D − 1` zeros, repeated: after a translation of the index by some `c`, the gap after the
index `i` is `1` if `N / D` divides `i + c + 1`, and `0` otherwise. -/
theorem ptilde_enumeration_gap_of_dvd (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (hdvd : (α ^ 2 + β ^ 2) ∣ (b + 1 - a).toNat)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) :
    ∃ c : ℤ, ∀ i, ptilde α β (e (i + 1)) - ptilde α β (e i) =
      if (((b + 1 - a).toNat / (α ^ 2 + β ^ 2) : ℕ) : ℤ) ∣ i + c + 1 then 1 else 0 := by
  haveI := neZero_sq_add_sq α β h
  exact (isWindowEnum_of_enumeration α β h a b S hS e he).exists_shift_gap_eq_ite hdvd

/-- Proof of Proposition `prop:generic_period`: after a translation of the index, the
enumerated projected values are the model sequence `p̃_s^{(kN + j)} = kD + v_j` of the window
(`windowSeq_mul_add`). -/
theorem ptilde_enumeration_eq_windowSeq (α β : ℕ) (h : Nat.Coprime α β)
    [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) :
    ∃ c : ℤ, ∀ i, ptilde α β (e i) = windowSeq (α ^ 2 + β ^ 2) (multiplier α β h)
      (a : ZMod (α ^ 2 + β ^ 2)).val (b + 1 - a).toNat (i + c) :=
  (isWindowEnum_of_enumeration α β h a b S hS e he).exists_shift_eq_windowSeq

/-- Proof of Proposition `prop:generic_period`: `N = b + 1 − a` is a period of the gap
sequence, whether `D` divides `N` or not. -/
theorem periodic_gap_levels (α β : ℕ) (h : Nat.Coprime α β) (a b : ℤ)
    (S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) :
    0 < (b + 1 - a).toNat ∧ Function.Periodic
      (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i)) ((b + 1 - a).toNat : ℤ) := by
  haveI := neZero_sq_add_sq α β h
  exact (isWindowEnum_of_enumeration α β h a b S hS e he).periodic_gap

/-- The strip of Section 2 is the set of lattice points with level in `[−⌊ωβ⌋, ⌊ωα⌋]`
(equation `eq:r_range`). -/
lemma mem_acceptedPoints_iff_levels (α β : ℕ) (hβ : 0 < β) (ω : ℝ) (z : ℤ × ℤ) :
    z ∈ acceptedPoints α β ω ↔ invariant α β z ∈ Finset.Icc (-⌊ω * β⌋) ⌊ω * α⌋ := by
  rw [mem_acceptedPoints_iff α β hβ, invariant_bounds_iff]

end Levels

end CutAndProject
