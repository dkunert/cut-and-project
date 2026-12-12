import CutAndProject.Basic

/-!
# The period theorems for the strip itself

`Basic.lean` proves the two period theorems of the paper for sequences that are
defined combinatorially from the hit counter `count_hits_unit` (the residue
model).  This file connects that model to the geometric object of the paper,
the accepted lattice points of the strip (Section 2), and states both theorems
for it:

* `main_theorem_strip` -- Theorem `thm:main` (multiset convention).  For every
  enumeration of the accepted lattice points by `ℤ`, each point exactly once,
  in nondecreasing order of the projection `p̃ = βx + αy`, the gap sequence has
  minimal period `N / D` if `D ∣ N`, and `N` otherwise.
* `set_main_theorem_strip` -- Theorem `thm:setperiod` (set convention).  For
  every strictly increasing enumeration of the set of projected values, the gap
  sequence has minimal period `N` if `N < D`, and `1` otherwise.

Here `N = ⌊ωα⌋ + ⌊ωβ⌋ + 1` and `D = α² + β²`.  Neither statement mentions
residues or the sequences of `Basic.lean`.  The theorems
`exists_strip_enumeration` and `exists_strip_set_enumeration` show that such
enumerations exist, so the statements are not vacuous.

## Structure

1. **Strip to residues** (Sections 4.1 and 4.2 of the paper, "Step 1" and
   "Step 2").  `mem_acceptedPoints_iff` rewrites the strip condition as a bound
   on the invariant `r = αx − βy` (equation `eq:r_range`).  A lattice point
   with invariant `r` and projection `p` exists if and only if
   `p ≡ c_r (mod D)`, and it is then unique (`ptilde_cast_eq_c_r`,
   `exists_point_of_residue`, `eq_of_invariant_eq_of_ptilde_eq`; equations
   `eq:solution` and `eq:residue`).  Hence the number of accepted lattice
   points with `p̃ = p` is the hit counter at the residue of `p`
   (`card_accepted_fibre`).
2. **Uniqueness of enumerations.**  Two nondecreasing `ℤ`-indexed sequences in
   which every value occurs the same finite number of times differ by a shift
   of the index (`exists_shift_of_monotone`); likewise two strictly increasing
   sequences with the same range (`exists_shift_of_strictMono`).  A shift does
   not change the period length (`hasPeriodLength_shift`).
3. **Block sequences.**  `sorted_multiset_unit` of `Basic.lean` is built from
   blocks of length `N`; `blockSeq` isolates the arithmetic of such sequences.
4. **The sequences of `Basic.lean` enumerate the projected points.**
   `sorted_multiset_unit` is nondecreasing and takes every integer `p` exactly
   `count_hits_unit` many times (`sorted_multiset_unit_monotone`,
   `sorted_multiset_unit_fibre_ncard`); `set_sorted_unit` is strictly increasing
   and its range is the set of integers whose residue is hit
   (`set_sorted_unit_strictMono`, `range_set_sorted_unit`).
5. **The theorems for the strip.**  Parts 1 to 4 reduce both statements to
   `main_theorem_geometric_concrete` and `set_main_theorem_geometric_concrete`.

The hypothesis `0 < β` is needed because the strip is defined through the slope
`α / β`.  Part 4 rests on four lemmas of `Basic.lean`: `V_unit_lt_D`,
`V_unit_eq_iff`, `cumulative_hits_unit_mono` and `V_unit_fiber_card`.
-/

namespace CutAndProject

section StripToResidue

/-- The set `C` of accepted lattice points (equation `eq:points` of the paper):
the integer points `(x, y)` with `y ∈ [α/β · (x − ω), α/β · x + ω]`. -/
def acceptedPoints (α β : ℕ) (ω : ℝ) : Set (ℤ × ℤ) :=
  {z | (α : ℝ) / (β : ℝ) * ((z.1 : ℝ) - ω) ≤ (z.2 : ℝ) ∧
       (z.2 : ℝ) ≤ (α : ℝ) / (β : ℝ) * (z.1 : ℝ) + ω}

/-- The invariant `r = αx − βy` of a lattice point `(x, y)`. -/
def invariant (α β : ℕ) (z : ℤ × ℤ) : ℤ := (α : ℤ) * z.1 - (β : ℤ) * z.2

/-- The scaled projection `p̃ = βx + αy` of a lattice point `(x, y)`. -/
def ptilde (α β : ℕ) (z : ℤ × ℤ) : ℤ := (β : ℤ) * z.1 + (α : ℤ) * z.2

/-- Step 1 of the paper (equation `eq:r_range`): a lattice point is accepted
if and only if its invariant lies in `[−ωβ, ωα]`. -/
lemma mem_acceptedPoints_iff (α β : ℕ) (hβ : 0 < β) (ω : ℝ) (z : ℤ × ℤ) :
    z ∈ acceptedPoints α β ω ↔
      -(ω * β) ≤ ((invariant α β z : ℤ) : ℝ) ∧ ((invariant α β z : ℤ) : ℝ) ≤ ω * α := by
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ
  have e1 : (α : ℝ) / β * ((z.1 : ℝ) - ω) ≤ z.2 ↔ (α : ℝ) * ((z.1 : ℝ) - ω) ≤ z.2 * β := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hβ']
  have e2 : (z.2 : ℝ) ≤ (α : ℝ) / β * (z.1 : ℝ) + ω ↔ (z.2 : ℝ) * β ≤ α * z.1 + ω * β := by
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hβ', sub_mul, sub_le_iff_le_add]
  simp only [acceptedPoints, Set.mem_setOf_eq, invariant, e1, e2]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- An integer lies in the real interval `[−ωβ, ωα]` if and only if it lies in
the integer interval `[−⌊ωβ⌋, ⌊ωα⌋]`; this is the set `R` of the paper. -/
lemma invariant_bounds_iff (α β : ℕ) (ω : ℝ) (r : ℤ) :
    (-(ω * β) ≤ (r : ℝ) ∧ (r : ℝ) ≤ ω * α) ↔ r ∈ Finset.Icc (-⌊ω * β⌋) ⌊ω * α⌋ := by
  have h1 : -⌊ω * β⌋ ≤ r ↔ -(ω * β) ≤ (r : ℝ) := by
    rw [neg_le, Int.le_floor, Int.cast_neg, neg_le]
  rw [Finset.mem_Icc, h1, Int.le_floor]

/-- First half of equation `eq:solution`: `D · x = β p̃ + α r`. -/
lemma D_mul_fst (α β : ℕ) (z : ℤ × ℤ) :
    ((α ^ 2 + β ^ 2 : ℕ) : ℤ) * z.1 = β * ptilde α β z + α * invariant α β z := by
  simp only [ptilde, invariant]
  push_cast
  ring

/-- Second half of equation `eq:solution`: `D · y = α p̃ − β r`. -/
lemma D_mul_snd (α β : ℕ) (z : ℤ × ℤ) :
    ((α ^ 2 + β ^ 2 : ℕ) : ℤ) * z.2 = α * ptilde α β z - β * invariant α β z := by
  simp only [ptilde, invariant]
  push_cast
  ring

/-- A lattice point is determined by its invariant and its projection
(the linear system of Step 2 has determinant `−D ≠ 0`). -/
lemma eq_of_invariant_eq_of_ptilde_eq (α β : ℕ) [NeZero (α ^ 2 + β ^ 2)] {z w : ℤ × ℤ}
    (hr : invariant α β z = invariant α β w) (hp : ptilde α β z = ptilde α β w) : z = w := by
  have hD : ((α ^ 2 + β ^ 2 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne (α ^ 2 + β ^ 2)
  apply Prod.ext
  · apply mul_left_cancel₀ hD
    rw [D_mul_fst, D_mul_fst, hr, hp]
  · apply mul_left_cancel₀ hD
    rw [D_mul_snd, D_mul_snd, hr, hp]

/-- Equation `eq:residue`, necessity: the projection of a lattice point with
invariant `r` is congruent to `c_r` modulo `D`. -/
lemma ptilde_cast_eq_c_r (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (z : ℤ × ℤ) :
    ((ptilde α β z : ℤ) : ZMod (α ^ 2 + β ^ 2)) = c_r α β h (invariant α β z) := by
  have hb : ((beta_unit α β h : (ZMod (α ^ 2 + β ^ 2))ˣ) : ZMod (α ^ 2 + β ^ 2)) = (β : ℕ) :=
    ZMod.coe_unitOfCoprime β _
  have ha : ((alpha_unit α β h : (ZMod (α ^ 2 + β ^ 2))ˣ) : ZMod (α ^ 2 + β ^ 2)) = (α : ℕ) :=
    ZMod.coe_unitOfCoprime α _
  have h0 : (β : ZMod (α ^ 2 + β ^ 2)) * ((ptilde α β z : ℤ) : ZMod (α ^ 2 + β ^ 2)) +
      (α : ZMod (α ^ 2 + β ^ 2)) * ((invariant α β z : ℤ) : ZMod (α ^ 2 + β ^ 2)) = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod (α ^ 2 + β ^ 2)) (D_mul_fst α β z)
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul] at this
    rw [this]
    push_cast
    ring
  have hp : (β : ZMod (α ^ 2 + β ^ 2)) * ((ptilde α β z : ℤ) : ZMod (α ^ 2 + β ^ 2)) =
      -((α : ZMod (α ^ 2 + β ^ 2)) * ((invariant α β z : ℤ) : ZMod (α ^ 2 + β ^ 2))) :=
    eq_neg_of_add_eq_zero_left h0
  rw [c_r_eq_multiplier_mul_r, ha]
  calc ((ptilde α β z : ℤ) : ZMod (α ^ 2 + β ^ 2))
      = ((beta_unit α β h)⁻¹ : (ZMod (α ^ 2 + β ^ 2))ˣ) *
          (((beta_unit α β h : (ZMod (α ^ 2 + β ^ 2))ˣ) : ZMod (α ^ 2 + β ^ 2)) *
            ((ptilde α β z : ℤ) : ZMod (α ^ 2 + β ^ 2))) :=
        (Units.inv_mul_cancel_left _ _).symm
    _ = ((beta_unit α β h)⁻¹ : (ZMod (α ^ 2 + β ^ 2))ˣ) *
          -((α : ZMod (α ^ 2 + β ^ 2)) * ((invariant α β z : ℤ) : ZMod (α ^ 2 + β ^ 2))) := by
        rw [hb, hp]
    _ = _ := by ring

/-- Equation `eq:residue`, sufficiency: if `p ≡ c_r (mod D)`, then the two
coordinates of equation `eq:solution` are integers, so there is a lattice
point with invariant `r` and projection `p`. -/
lemma exists_point_of_residue (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (p r : ℤ) (hpr : (p : ZMod (α ^ 2 + β ^ 2)) = c_r α β h r) :
    ∃ z : ℤ × ℤ, invariant α β z = r ∧ ptilde α β z = p := by
  have hD : ((α ^ 2 + β ^ 2 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne (α ^ 2 + β ^ 2)
  have hb : ((beta_unit α β h : (ZMod (α ^ 2 + β ^ 2))ˣ) : ZMod (α ^ 2 + β ^ 2)) = (β : ℕ) :=
    ZMod.coe_unitOfCoprime β _
  have ha : ((alpha_unit α β h : (ZMod (α ^ 2 + β ^ 2))ˣ) : ZMod (α ^ 2 + β ^ 2)) = (α : ℕ) :=
    ZMod.coe_unitOfCoprime α _
  -- `β · β⁻¹ = 1` and `α² + β² = 0` in `ZMod D`
  have hbb : (β : ZMod (α ^ 2 + β ^ 2)) *
      (((beta_unit α β h)⁻¹ : (ZMod (α ^ 2 + β ^ 2))ˣ) : ZMod (α ^ 2 + β ^ 2)) = 1 := by
    rw [← hb, Units.mul_inv]
  have hsq : (α : ZMod (α ^ 2 + β ^ 2)) ^ 2 + (β : ZMod (α ^ 2 + β ^ 2)) ^ 2 = 0 := by
    have := ZMod.natCast_self (α ^ 2 + β ^ 2)
    push_cast at this
    exact this
  rw [c_r_eq_multiplier_mul_r, ha] at hpr
  have h1 : ((α ^ 2 + β ^ 2 : ℕ) : ℤ) ∣ β * p + α * r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hpr]
    linear_combination (-((α : ZMod (α ^ 2 + β ^ 2)) * (r : ZMod (α ^ 2 + β ^ 2)))) * hbb
  have h2 : ((α ^ 2 + β ^ 2 : ℕ) : ℤ) ∣ α * p - β * r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hpr]
    linear_combination
      (-((((beta_unit α β h)⁻¹ : (ZMod (α ^ 2 + β ^ 2))ˣ) : ZMod (α ^ 2 + β ^ 2)) *
          (r : ZMod (α ^ 2 + β ^ 2)))) * hsq +
      ((β : ZMod (α ^ 2 + β ^ 2)) * (r : ZMod (α ^ 2 + β ^ 2))) * hbb
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  refine ⟨(x, y), ?_, ?_⟩
  · apply mul_left_cancel₀ hD
    simp only [invariant]
    calc ((α ^ 2 + β ^ 2 : ℕ) : ℤ) * ((α : ℤ) * x - (β : ℤ) * y)
        = α * (((α ^ 2 + β ^ 2 : ℕ) : ℤ) * x) - β * (((α ^ 2 + β ^ 2 : ℕ) : ℤ) * y) := by ring
      _ = α * (β * p + α * r) - β * (α * p - β * r) := by rw [← hx, ← hy]
      _ = ((α ^ 2 + β ^ 2 : ℕ) : ℤ) * r := by push_cast; ring
  · apply mul_left_cancel₀ hD
    simp only [ptilde]
    calc ((α ^ 2 + β ^ 2 : ℕ) : ℤ) * ((β : ℤ) * x + (α : ℤ) * y)
        = β * (((α ^ 2 + β ^ 2 : ℕ) : ℤ) * x) + α * (((α ^ 2 + β ^ 2 : ℕ) : ℤ) * y) := by ring
      _ = β * (β * p + α * r) + α * (α * p - β * r) := by rw [← hx, ← hy]
      _ = ((α ^ 2 + β ^ 2 : ℕ) : ℤ) * p := by push_cast; ring

/-- Step 2 of the paper as a bijection.  For every set `R` of levels and every
integer `p`, the invariant maps the lattice points with invariant in `R` and
projection `p` bijectively onto the levels `r ∈ R` with `c_r ≡ p (mod D)`. -/
lemma invariant_bijOn (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (R : Set ℤ) (p : ℤ) :
    Set.BijOn (invariant α β) {z | invariant α β z ∈ R ∧ ptilde α β z = p}
      {r | r ∈ R ∧ c_r α β h r = (p : ZMod (α ^ 2 + β ^ 2))} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro z ⟨hz, hp⟩
    exact ⟨hz, by rw [← hp, ptilde_cast_eq_c_r]⟩
  · rintro z ⟨_, hz⟩ w ⟨_, hw⟩ hzw
    exact eq_of_invariant_eq_of_ptilde_eq α β hzw (hz.trans hw.symm)
  · rintro r ⟨hr, hres⟩
    obtain ⟨z, hz1, hz2⟩ := exists_point_of_residue α β h p r hres.symm
    exact ⟨z, ⟨hz1 ▸ hr, hz2⟩, hz1⟩

/-- Counting the levels of an integer interval `[a, b]` whose residue `c_r`
is `x` is the hit counter of `Basic.lean`, started at `a` with `b + 1 − a`
terms. -/
lemma card_filter_Icc_c_r (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (a b : ℤ) (x : ZMod (α ^ 2 + β ^ 2)) :
    ((Finset.Icc a b).filter (fun r => c_r α β h r = x)).card =
      count_hits_unit (α ^ 2 + β ^ 2) (multiplier α β h)
        (a : ZMod (α ^ 2 + β ^ 2)).val (b + 1 - a).toNat x := by
  rw [Int.Icc_eq_finset_map, Finset.filter_map, Finset.card_map]
  unfold count_hits_unit c_r
  congr 1
  apply Finset.filter_congr
  intro i _
  simp only [Function.comp_apply, Function.Embedding.trans_apply, Nat.castEmbedding_apply,
    addLeftEmbedding_apply]
  rw [ZMod.natCast_zmod_val]
  push_cast
  rfl

/-- The fibre of the projection over `p`, for an arbitrary integer interval
`[a, b]` of levels, has `count_hits_unit` many points.  The window of the paper
is the case `a = −⌊ωβ⌋`, `b = ⌊ωα⌋` (`card_accepted_fibre`); a shifted window
is another interval. -/
theorem card_fibre_of_level_interval (α β : ℕ) (h : Nat.Coprime α β)
    [NeZero (α ^ 2 + β ^ 2)] (a b p : ℤ) :
    Nat.card {z : ℤ × ℤ // invariant α β z ∈ Finset.Icc a b ∧ ptilde α β z = p} =
      count_hits_unit (α ^ 2 + β ^ 2) (multiplier α β h)
        (a : ZMod (α ^ 2 + β ^ 2)).val (b + 1 - a).toNat (p : ZMod (α ^ 2 + β ^ 2)) := by
  have hbij := invariant_bijOn α β h (↑(Finset.Icc a b) : Set ℤ) p
  have hset : {r : ℤ | r ∈ (↑(Finset.Icc a b) : Set ℤ) ∧
        c_r α β h r = (p : ZMod (α ^ 2 + β ^ 2))} =
      ↑((Finset.Icc a b).filter (fun r => c_r α β h r = (p : ZMod (α ^ 2 + β ^ 2)))) := by
    ext r
    simp
  change Nat.card ↥{z : ℤ × ℤ | invariant α β z ∈ (↑(Finset.Icc a b) : Set ℤ) ∧
    ptilde α β z = p} = _
  rw [Nat.card_coe_set_eq, ← hbij.injOn.ncard_image, hbij.image_eq, hset,
    Set.ncard_coe_finset, card_filter_Icc_c_r]

/-- **Strip-to-residue reduction** (Sections 4.1 and 4.2 of the paper).  For
every integer `p`, the number of accepted lattice points whose scaled
projection `βx + αy` equals `p` is the value of the hit counter
`count_hits_unit` at the residue of `p` modulo `D`, with the geometric
multiplier, the first level `r₀ = −⌊ωβ⌋` and `N = ⌊ωα⌋ + ⌊ωβ⌋ + 1` levels:
exactly the data from which `difference_sequence_unit` is built. -/
theorem card_accepted_fibre (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    [NeZero (α ^ 2 + β ^ 2)] (p : ℤ) :
    Nat.card {z : ℤ × ℤ // z ∈ acceptedPoints α β ω ∧ ptilde α β z = p} =
      count_hits_unit (α ^ 2 + β ^ 2) (multiplier α β h)
        ((-⌊ω * β⌋ : ℤ) : ZMod (α ^ 2 + β ^ 2)).val
        (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat (p : ZMod (α ^ 2 + β ^ 2)) := by
  have hN : ⌊ω * α⌋ + ⌊ω * β⌋ + 1 = ⌊ω * α⌋ + 1 - -⌊ω * β⌋ := by ring
  rw [hN, ← card_fibre_of_level_interval α β h (-⌊ω * β⌋) ⌊ω * α⌋ p]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro z
  rw [mem_acceptedPoints_iff α β hβ, invariant_bounds_iff]

end StripToResidue

section Uniqueness

/-! ### Enumerations are unique up to a shift of the index -/

/-- A strictly monotone surjection of `ℤ` onto itself is a translation. -/
lemma strictMono_surjective_int (φ : ℤ → ℤ) (hφ : StrictMono φ)
    (hsurj : Function.Surjective φ) (i : ℤ) : φ i = i + φ 0 := by
  have step : ∀ j : ℤ, φ (j + 1) = φ j + 1 := by
    intro j
    have h1 : φ j < φ (j + 1) := hφ (lt_add_one j)
    obtain ⟨m, hm⟩ := hsurj (φ j + 1)
    have h2 : j < m := hφ.lt_iff_lt.mp (by rw [hm]; exact lt_add_one _)
    have h3 : φ (j + 1) ≤ φ m := hφ.monotone (by omega)
    omega
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih => rw [step, ih]; ring
  | pred n ih =>
    have := step (-(n : ℤ) - 1)
    rw [sub_add_cancel] at this
    omega

/-- Two strictly monotone `ℤ`-indexed sequences with the same range differ by
a shift of the index. -/
lemma exists_shift_of_strictMono {γ : Type*} [Preorder γ] {f g : ℤ → γ}
    (hf : StrictMono f) (hg : StrictMono g) (h : Set.range f = Set.range g) :
    ∃ k : ℤ, ∀ i, f i = g (i + k) := by
  have hmem : ∀ i, f i ∈ Set.range g := fun i => h ▸ Set.mem_range_self i
  choose φ hφ using hmem
  have hmono : StrictMono φ := by
    intro i j hij
    have : g (φ i) < g (φ j) := by rw [hφ, hφ]; exact hf hij
    exact hg.lt_iff_lt.mp this
  have hsurj : Function.Surjective φ := by
    intro j
    obtain ⟨i, hi⟩ : g j ∈ Set.range f := h ▸ Set.mem_range_self j
    exact ⟨i, hg.injective ((hφ i).trans hi)⟩
  refine ⟨φ 0, fun i => ?_⟩
  rw [← strictMono_surjective_int φ hmono hsurj i, hφ]

/-- The position of the index `i` inside its fibre `{j | s j = s i}`: the
number of earlier indices with the same value. -/
noncomputable def fibrePos (s : ℤ → ℤ) (i : ℤ) : ℕ := {j : ℤ | j < i ∧ s j = s i}.ncard

/-- Inside a fibre, the position grows strictly with the index. -/
lemma fibrePos_lt_fibrePos {s : ℤ → ℤ} (hfin : ∀ p, {i | s i = p}.Finite) {i j : ℤ}
    (hij : i < j) (h : s i = s j) : fibrePos s i < fibrePos s j := by
  unfold fibrePos
  apply Set.ncard_lt_ncard
  · refine ⟨?_, ?_⟩
    · rintro m ⟨hm, hsm⟩
      exact ⟨hm.trans hij, hsm.trans h⟩
    · intro hsub
      have := hsub (show i ∈ {m : ℤ | m < j ∧ s m = s j} from ⟨hij, h⟩)
      exact lt_irrefl i this.1
  · exact (hfin (s j)).subset (fun m hm => hm.2)

/-- The position of an index is smaller than the size of its fibre. -/
lemma fibrePos_lt_ncard {s : ℤ → ℤ} (hfin : ∀ p, {i | s i = p}.Finite) (i : ℤ) :
    fibrePos s i < {j | s j = s i}.ncard := by
  unfold fibrePos
  apply Set.ncard_lt_ncard
  · refine ⟨fun m hm => hm.2, ?_⟩
    intro hsub
    have := hsub (show i ∈ {m : ℤ | s m = s i} from rfl)
    exact lt_irrefl i this.1
  · exact hfin (s i)

/-- Every position below the size of a fibre is taken by an index of that
fibre. -/
lemma exists_fibrePos_eq {s : ℤ → ℤ} (hfin : ∀ p, {i | s i = p}.Finite) (p : ℤ) (n : ℕ)
    (hn : n < {i | s i = p}.ncard) : ∃ i, s i = p ∧ fibrePos s i = n := by
  classical
  set F := (hfin p).toFinset with hF
  have hmemF : ∀ i, i ∈ F ↔ s i = p := fun i => by simp [hF]
  have hcard : F.card = {i | s i = p}.ncard := (Set.ncard_eq_toFinset_card _ (hfin p)).symm
  have hinj : Set.InjOn (fibrePos s) (F : Set ℤ) := by
    intro i hi j hj hij
    have hi' : s i = p := (hmemF i).mp hi
    have hj' : s j = p := (hmemF j).mp hj
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (fibrePos_lt_fibrePos hfin hlt (hi'.trans hj'.symm)).ne
    · exact heq
    · exact absurd hij (fibrePos_lt_fibrePos hfin hgt (hj'.trans hi'.symm)).ne'
  have hsub : F.image (fibrePos s) ⊆ Finset.range {i | s i = p}.ncard := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    have hi' : s i = p := (hmemF i).mp hi
    have := fibrePos_lt_ncard hfin i
    rw [hi'] at this
    exact Finset.mem_range.mpr this
  have heq : F.image (fibrePos s) = Finset.range {i | s i = p}.ncard := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_range, Finset.card_image_of_injOn hinj, hcard]
  have hn' : n ∈ F.image (fibrePos s) := by rw [heq]; exact Finset.mem_range.mpr hn
  obtain ⟨i, hi, hin⟩ := Finset.mem_image.mp hn'
  exact ⟨i, (hmemF i).mp hi, hin⟩

/-- Two nondecreasing `ℤ`-indexed sequences of integers in which every value
occurs the same finite number of times differ by a shift of the index.  This is
the statement "a nondecreasing enumeration of a multiset is unique up to
translation of the index" of Section 2.4 of the paper. -/
lemma exists_shift_of_monotone {s t : ℤ → ℤ} (hs : Monotone s) (ht : Monotone t)
    (hsfin : ∀ p, {i | s i = p}.Finite) (htfin : ∀ p, {i | t i = p}.Finite)
    (hcard : ∀ p, {i | s i = p}.ncard = {i | t i = p}.ncard) :
    ∃ k : ℤ, ∀ i, s i = t (i + k) := by
  -- encode an index by its value and its position in the fibre
  have enc_mono : ∀ {r : ℤ → ℤ}, Monotone r → (∀ p, {i | r i = p}.Finite) →
      StrictMono (fun i => toLex (r i, fibrePos r i)) := by
    intro r hr hrfin i j hij
    rw [Prod.Lex.toLex_lt_toLex]
    rcases (hr hij.le).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, fibrePos_lt_fibrePos hrfin hij heq⟩
  have enc_range : ∀ {r : ℤ → ℤ}, (∀ p, {i | r i = p}.Finite) →
      Set.range (fun i => toLex (r i, fibrePos r i)) =
        {x : ℤ ×ₗ ℕ | (ofLex x).2 < {i | r i = (ofLex x).1}.ncard} := by
    intro r hrfin
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact fibrePos_lt_ncard hrfin i
    · intro hx
      obtain ⟨i, hi1, hi2⟩ := exists_fibrePos_eq hrfin (ofLex x).1 (ofLex x).2 hx
      exact ⟨i, by simp [hi1, hi2]⟩
  have hrange : Set.range (fun i => toLex (s i, fibrePos s i)) =
      Set.range (fun i => toLex (t i, fibrePos t i)) := by
    rw [enc_range hsfin, enc_range htfin]
    ext x
    simp only [Set.mem_setOf_eq, hcard]
  obtain ⟨k, hk⟩ := exists_shift_of_strictMono (enc_mono hs hsfin) (enc_mono ht htfin) hrange
  refine ⟨k, fun i => ?_⟩
  have := congrArg (fun x : ℤ ×ₗ ℕ => (ofLex x).1) (hk i)
  simpa using this

/-- Shifting the index does not change the periods of a sequence. -/
lemma periodic_shift {γ : Type*} (f : ℤ → γ) (k c : ℤ) :
    Function.Periodic (fun i => f (i + k)) c ↔ Function.Periodic f c := by
  unfold Function.Periodic
  constructor
  · intro h
    refine fun i => ?_
    have := h (i - k)
    simp only [sub_add_cancel] at this
    rw [← this]
    congr 1
    ring
  · intro h
    refine fun i => ?_
    change f (i + c + k) = f (i + k)
    rw [← h (i + k)]
    congr 1
    ring

/-- Shifting the index does not change the period length of a sequence. -/
lemma hasPeriodLength_shift (f : ℤ → ℤ) (k : ℤ) (L : ℕ) :
    HasPeriodLength (fun i => f (i + k)) L ↔ HasPeriodLength f L := by
  unfold HasPeriodLength
  simp only [periodic_shift]

end Uniqueness

section Blocks

/-! ### Sequences built from blocks -/

/-- A sequence built from blocks of length `N`: block number `q` lists the
values `V 0, …, V (N − 1)`, shifted by `q · D`.  Both `sorted_multiset_unit`
and `set_sorted_unit` of `Basic.lean` have this shape. -/
def blockSeq (N D : ℕ) (V : ℕ → ℕ) (i : ℤ) : ℤ :=
  (V (i % (N : ℤ)).toNat : ℤ) + i / (N : ℤ) * (D : ℤ)

/-- If `V` is nondecreasing on `[0, N)` with values below `D`, the block
sequence is nondecreasing. -/
lemma blockSeq_monotone (N D : ℕ) (V : ℕ → ℕ) (hN : 0 < N)
    (hmono : ∀ k k', k ≤ k' → k' < N → V k ≤ V k') (hlt : ∀ k < N, V k < D) :
    Monotone (blockSeq N D V) := by
  intro i j hij
  have hNz : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hi0 := Int.emod_nonneg i hNz.ne'
  have hi1 := Int.emod_lt_of_pos i hNz
  have hj0 := Int.emod_nonneg j hNz.ne'
  have hj1 := Int.emod_lt_of_pos j hNz
  have hi := Int.emod_add_mul_ediv i N
  have hj := Int.emod_add_mul_ediv j N
  have hq : i / (N : ℤ) ≤ j / (N : ℤ) := Int.ediv_le_ediv hNz hij
  have hki : (i % (N : ℤ)).toNat < N := by omega
  have hkj : (j % (N : ℤ)).toNat < N := by omega
  unfold blockSeq
  rcases hq.eq_or_lt with heq | hlt'
  · have hr : i % (N : ℤ) ≤ j % (N : ℤ) := by
      rw [heq] at hi
      linarith
    have hV : (V (i % (N : ℤ)).toNat : ℤ) ≤ V (j % (N : ℤ)).toNat := by
      exact_mod_cast hmono _ _ (Int.toNat_le_toNat hr) hkj
    rw [heq]
    linarith
  · have hVi : (V (i % (N : ℤ)).toNat : ℤ) < D := by exact_mod_cast hlt _ hki
    have hVj : (0 : ℤ) ≤ V (j % (N : ℤ)).toNat := Int.natCast_nonneg _
    have hD0 : (0 : ℤ) ≤ D := Int.natCast_nonneg _
    have h1 : (i / (N : ℤ) + 1) * (D : ℤ) ≤ j / (N : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by omega) hD0
    linarith

/-- The block sequence takes the value `p` at `i` exactly when `i` lies in
block `p / D` and its position in the block carries the value `p % D`. -/
lemma blockSeq_eq_iff (N D : ℕ) (V : ℕ → ℕ) (hN : 0 < N) (hlt : ∀ k < N, V k < D)
    (i p : ℤ) :
    blockSeq N D V i = p ↔
      i / (N : ℤ) = p / (D : ℤ) ∧ (V (i % (N : ℤ)).toNat : ℤ) = p % (D : ℤ) := by
  have hNz : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hi0 := Int.emod_nonneg i hNz.ne'
  have hi1 := Int.emod_lt_of_pos i hNz
  have hk : (i % (N : ℤ)).toNat < N := by omega
  have hV0 : (0 : ℤ) ≤ V (i % (N : ℤ)).toNat := Int.natCast_nonneg _
  have hV1 : (V (i % (N : ℤ)).toNat : ℤ) < D := by exact_mod_cast hlt _ hk
  have hDne : (D : ℤ) ≠ 0 := by omega
  unfold blockSeq
  constructor
  · rintro rfl
    constructor
    · rw [Int.add_mul_ediv_right _ _ hDne, Int.ediv_eq_zero_of_lt hV0 hV1, zero_add]
    · rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hV0 hV1]
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact Int.emod_add_ediv_mul p D

/-- The fibre of the block sequence over `p`: one index in block `p / D` for
every position whose value is `p % D`. -/
lemma blockSeq_fibre (N D : ℕ) (V : ℕ → ℕ) (hN : 0 < N) (hlt : ∀ k < N, V k < D) (p : ℤ) :
    {i : ℤ | blockSeq N D V i = p} =
      (fun k : ℕ => (k : ℤ) + (N : ℤ) * (p / (D : ℤ))) ''
        ↑((Finset.range N).filter (fun k => V k = (p % (D : ℤ)).toNat)) := by
  have hNz : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hD : (0 : ℤ) < (D : ℤ) := by
    have := hlt 0 hN
    omega
  have hp0 := Int.emod_nonneg p hD.ne'
  ext i
  simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_range]
  rw [blockSeq_eq_iff N D V hN hlt]
  constructor
  · rintro ⟨h1, h2⟩
    have hi0 := Int.emod_nonneg i hNz.ne'
    have hi1 := Int.emod_lt_of_pos i hNz
    refine ⟨(i % (N : ℤ)).toNat, ⟨by omega, by omega⟩, ?_⟩
    rw [Int.toNat_of_nonneg hi0, ← h1]
    exact Int.emod_add_mul_ediv i N
  · rintro ⟨k, ⟨hk, hVk⟩, rfl⟩
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    have hk1 : (k : ℤ) < N := by exact_mod_cast hk
    have hmod : ((k : ℤ) + (N : ℤ) * (p / (D : ℤ))) % (N : ℤ) = k := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hk0 hk1]
    have hdiv : ((k : ℤ) + (N : ℤ) * (p / (D : ℤ))) / (N : ℤ) = p / (D : ℤ) := by
      rw [Int.add_mul_ediv_left _ _ hNz.ne', Int.ediv_eq_zero_of_lt hk0 hk1, zero_add]
    refine ⟨hdiv, ?_⟩
    rw [hmod, Int.toNat_natCast, hVk]
    exact Int.toNat_of_nonneg hp0

/-- A block sequence takes every value only finitely often. -/
lemma blockSeq_fibre_finite (N D : ℕ) (V : ℕ → ℕ) (hN : 0 < N) (hlt : ∀ k < N, V k < D)
    (p : ℤ) : {i : ℤ | blockSeq N D V i = p}.Finite := by
  rw [blockSeq_fibre N D V hN hlt]
  exact (Finset.finite_toSet _).image _

/-- The number of indices at which a block sequence takes the value `p` is the
number of positions in one block that carry the value `p % D`. -/
lemma blockSeq_fibre_ncard (N D : ℕ) (V : ℕ → ℕ) (hN : 0 < N) (hlt : ∀ k < N, V k < D)
    (p : ℤ) :
    {i : ℤ | blockSeq N D V i = p}.ncard =
      ((Finset.range N).filter (fun k => V k = (p % (D : ℤ)).toNat)).card := by
  have hinj : Function.Injective (fun k : ℕ => (k : ℤ) + (N : ℤ) * (p / (D : ℤ))) := by
    intro a b hab
    have : (a : ℤ) = (b : ℤ) := add_right_cancel hab
    exact_mod_cast this
  rw [blockSeq_fibre N D V hN hlt, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

end Blocks

section Enumeration

/-! ### The combinatorial sequences enumerate the projected points -/

/-- The sorted sequence of `Basic.lean` is a block sequence. -/
lemma sorted_multiset_unit_eq_blockSeq (α β : ℕ) (ω : ℝ) [NeZero (α ^ 2 + β ^ 2)]
    (u : (ZMod (α ^ 2 + β ^ 2))ˣ) :
    sorted_multiset_unit α β ω u =
      blockSeq (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat (α ^ 2 + β ^ 2) (V_unit α β ω u) := rfl

/-- The quantile function `V_unit` is nondecreasing on `[0, N)`. -/
lemma V_unit_le_V_unit (α β : ℕ) (ω : ℝ) [NeZero (α ^ 2 + β ^ 2)]
    (u : (ZMod (α ^ 2 + β ^ 2))ˣ) (k k' : ℕ) (hkk' : k ≤ k')
    (hk' : k' < (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) :
    V_unit α β ω u k ≤ V_unit α β ω u k' := by
  have hk : k < (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat := lt_of_le_of_lt hkk' hk'
  have h1 := (V_unit_eq_iff α β ω u k hk (V_unit α β ω u k)).mp rfl
  have h2 := (V_unit_eq_iff α β ω u k' hk' (V_unit α β ω u k')).mp rfl
  by_contra hlt
  rcases h1.1 with h0 | hle
  · omega
  · have hmono := cumulative_hits_unit_mono α β ω u
      (show V_unit α β ω u k' ≤ V_unit α β ω u k - 1 by omega)
    have := h2.2
    omega

/-- The sorted sequence of `Basic.lean` is nondecreasing. -/
theorem sorted_multiset_unit_monotone (α β : ℕ) (ω : ℝ) (h_ω : 0 ≤ ω)
    [NeZero (α ^ 2 + β ^ 2)] (u : (ZMod (α ^ 2 + β ^ 2))ˣ) :
    Monotone (sorted_multiset_unit α β ω u) := by
  rw [sorted_multiset_unit_eq_blockSeq]
  exact blockSeq_monotone _ _ _ (N_pos_concrete α β ω h_ω) (V_unit_le_V_unit α β ω u)
    (V_unit_lt_D α β ω u)

/-- Every value is taken only finitely often by the sorted sequence. -/
lemma sorted_multiset_unit_fibre_finite (α β : ℕ) (ω : ℝ) (h_ω : 0 ≤ ω)
    [NeZero (α ^ 2 + β ^ 2)] (u : (ZMod (α ^ 2 + β ^ 2))ˣ) (p : ℤ) :
    {i : ℤ | sorted_multiset_unit α β ω u i = p}.Finite := by
  rw [sorted_multiset_unit_eq_blockSeq]
  exact blockSeq_fibre_finite _ _ _ (N_pos_concrete α β ω h_ω) (V_unit_lt_D α β ω u) p

/-- The sorted sequence of `Basic.lean` takes every integer `p` exactly
`count_hits_unit` many times, at the residue of `p` modulo `D`. -/
theorem sorted_multiset_unit_fibre_ncard (α β : ℕ) (ω : ℝ) (h_ω : 0 ≤ ω)
    [NeZero (α ^ 2 + β ^ 2)] (u : (ZMod (α ^ 2 + β ^ 2))ˣ) (p : ℤ) :
    {i : ℤ | sorted_multiset_unit α β ω u i = p}.ncard =
      count_hits_unit (α ^ 2 + β ^ 2) u
        ((-⌊ω * β⌋ : ℤ) : ZMod (α ^ 2 + β ^ 2)).val
        (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat (p : ZMod (α ^ 2 + β ^ 2)) := by
  have hD : (0 : ℤ) < ((α ^ 2 + β ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast NeZero.pos (α ^ 2 + β ^ 2)
  have hp0 := Int.emod_nonneg p hD.ne'
  have hp1 := Int.emod_lt_of_pos p hD
  have hcast : (((p % ((α ^ 2 + β ^ 2 : ℕ) : ℤ)).toNat : ℕ) : ZMod (α ^ 2 + β ^ 2)) =
      (p : ZMod (α ^ 2 + β ^ 2)) := by
    rw [← ZMod.intCast_mod p (α ^ 2 + β ^ 2), ← Int.cast_natCast, Int.toNat_of_nonneg hp0]
  rw [sorted_multiset_unit_eq_blockSeq,
    blockSeq_fibre_ncard _ _ _ (N_pos_concrete α β ω h_ω) (V_unit_lt_D α β ω u) p,
    V_unit_fiber_card α β ω h_ω u _ (by omega), hcast]

/-- Below `D` levels, no residue is hit twice. -/
lemma count_hits_unit_le_one (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (h : N < D)
    (x : ZMod D) : count_hits_unit D u r0 N x ≤ 1 := by
  rw [count_hits_unit_eq_count_hits]
  exact count_hits_lt_D D r0 N h _

/-- With at least `D` levels, every residue is hit. -/
lemma one_le_count_hits_unit (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 N : ℕ) (h : D ≤ N)
    (x : ZMod D) : 1 ≤ count_hits_unit D u r0 N x := by
  rw [count_hits_unit_eq_count_hits]
  exact count_hits_ge_D D r0 N h _

/-- The set-valued sorted sequence of `Basic.lean` is strictly increasing. -/
theorem set_sorted_unit_strictMono (α β : ℕ) (ω : ℝ) (h_ω : 0 ≤ ω)
    [NeZero (α ^ 2 + β ^ 2)] (u : (ZMod (α ^ 2 + β ^ 2))ˣ) :
    StrictMono (set_sorted_unit α β ω u) := by
  by_cases h : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2
  · have heq : set_sorted_unit α β ω u = sorted_multiset_unit α β ω u :=
      funext (set_sorted_unit_eq_of_lt α β ω u h)
    rw [heq]
    apply (sorted_multiset_unit_monotone α β ω h_ω u).strictMono_of_injective
    intro i j hij
    have hfin := sorted_multiset_unit_fibre_finite α β ω h_ω u (sorted_multiset_unit α β ω u i)
    have hcard : {m : ℤ | sorted_multiset_unit α β ω u m =
        sorted_multiset_unit α β ω u i}.ncard ≤ 1 := by
      rw [sorted_multiset_unit_fibre_ncard α β ω h_ω u]
      exact count_hits_unit_le_one _ u _ _ h _
    exact (Set.ncard_le_one hfin).mp hcard i rfl j hij.symm
  · have heq : set_sorted_unit α β ω u = id :=
      funext (set_sorted_unit_eq_id_of_ge α β ω u (not_lt.mp h))
    rw [heq]
    exact strictMono_id

/-- The set-valued sorted sequence of `Basic.lean` takes exactly the integers
whose residue modulo `D` is hit at least once. -/
theorem range_set_sorted_unit (α β : ℕ) (ω : ℝ) (h_ω : 0 ≤ ω)
    [NeZero (α ^ 2 + β ^ 2)] (u : (ZMod (α ^ 2 + β ^ 2))ˣ) :
    Set.range (set_sorted_unit α β ω u) =
      {p : ℤ | 1 ≤ count_hits_unit (α ^ 2 + β ^ 2) u
        ((-⌊ω * β⌋ : ℤ) : ZMod (α ^ 2 + β ^ 2)).val
        (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat (p : ZMod (α ^ 2 + β ^ 2))} := by
  by_cases h : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2
  · have heq : set_sorted_unit α β ω u = sorted_multiset_unit α β ω u :=
      funext (set_sorted_unit_eq_of_lt α β ω u h)
    rw [heq]
    ext p
    have hfin := sorted_multiset_unit_fibre_finite α β ω h_ω u p
    rw [Set.mem_setOf_eq, ← sorted_multiset_unit_fibre_ncard α β ω h_ω u p,
      Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero.symm, Set.ncard_pos hfin]
    rfl
  · have heq : set_sorted_unit α β ω u = id :=
      funext (set_sorted_unit_eq_id_of_ge α β ω u (not_lt.mp h))
    rw [heq, Set.range_id]
    ext p
    simp only [Set.mem_univ, Set.mem_setOf_eq, true_iff]
    exact one_le_count_hits_unit _ u _ _ (not_lt.mp h) _

end Enumeration

section StripTheorems

/-! ### The period theorems for the strip itself -/

/-- Only finitely many accepted lattice points project to a given integer. -/
lemma accepted_fibre_finite (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    [NeZero (α ^ 2 + β ^ 2)] (p : ℤ) :
    {z : ℤ × ℤ | z ∈ acceptedPoints α β ω ∧ ptilde α β z = p}.Finite := by
  have hbij := invariant_bijOn α β h (↑(Finset.Icc (-⌊ω * β⌋) ⌊ω * α⌋) : Set ℤ) p
  have hset : {z : ℤ × ℤ | z ∈ acceptedPoints α β ω ∧ ptilde α β z = p} =
      {z | invariant α β z ∈ (↑(Finset.Icc (-⌊ω * β⌋) ⌊ω * α⌋) : Set ℤ) ∧
        ptilde α β z = p} := by
    ext z
    simp only [Set.mem_setOf_eq, Finset.mem_coe, mem_acceptedPoints_iff α β hβ,
      invariant_bounds_iff]
  rw [hset]
  exact Set.Finite.of_injOn hbij.mapsTo hbij.injOn
    ((Finset.finite_toSet _).subset (fun r hr => hr.1))

/-- `card_accepted_fibre`, stated for the fibre as a set. -/
lemma ncard_accepted_fibre (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    [NeZero (α ^ 2 + β ^ 2)] (p : ℤ) :
    {z : ℤ × ℤ | z ∈ acceptedPoints α β ω ∧ ptilde α β z = p}.ncard =
      count_hits_unit (α ^ 2 + β ^ 2) (multiplier α β h)
        ((-⌊ω * β⌋ : ℤ) : ZMod (α ^ 2 + β ^ 2)).val
        (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat (p : ZMod (α ^ 2 + β ^ 2)) := by
  rw [← Nat.card_coe_set_eq]
  exact card_accepted_fibre α β h hβ ω p

/-- The projected values are exactly the integers whose residue modulo `D` is
hit by the residue map. -/
lemma image_ptilde_acceptedPoints (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    [NeZero (α ^ 2 + β ^ 2)] :
    ptilde α β '' acceptedPoints α β ω =
      {p : ℤ | 1 ≤ count_hits_unit (α ^ 2 + β ^ 2) (multiplier α β h)
        ((-⌊ω * β⌋ : ℤ) : ZMod (α ^ 2 + β ^ 2)).val
        (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat (p : ZMod (α ^ 2 + β ^ 2))} := by
  ext p
  rw [Set.mem_setOf_eq, ← ncard_accepted_fibre α β h hβ ω p, Nat.one_le_iff_ne_zero,
    Nat.pos_iff_ne_zero.symm, Set.ncard_pos (accepted_fibre_finite α β h hβ ω p)]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, hp⟩
    exact ⟨z, hz, hp⟩

/-- **Multiset period theorem, fibre form.**  Let `s` be a nondecreasing
`ℤ`-indexed sequence of integers that takes every value `p` exactly as often as
there are accepted lattice points with `βx + αy = p`.  Then its gap sequence
has minimal period `N / D` if `D ∣ N`, and `N` otherwise. -/
theorem main_theorem_strip_of_fibres (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) (s : ℤ → ℤ) (hs : Monotone s) (hsfin : ∀ p, {i | s i = p}.Finite)
    (hcard : ∀ p, {i | s i = p}.ncard =
      {z : ℤ × ℤ | z ∈ acceptedPoints α β ω ∧ ptilde α β z = p}.ncard) :
    HasPeriodLength (fun i => s (i + 1) - s i)
      (if (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat then
        (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat / (α ^ 2 + β ^ 2)
       else (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) := by
  haveI : NeZero (α ^ 2 + β ^ 2) := ⟨by have := pow_pos hβ 2; omega⟩
  have hcard' : ∀ p, {i | s i = p}.ncard =
      {i | sorted_multiset_unit α β ω (multiplier α β h) i = p}.ncard := by
    intro p
    rw [hcard p, ncard_accepted_fibre α β h hβ ω p, sorted_multiset_unit_fibre_ncard α β ω h_ω]
  obtain ⟨k, hk⟩ := exists_shift_of_monotone hs
    (sorted_multiset_unit_monotone α β ω h_ω (multiplier α β h)) hsfin
    (sorted_multiset_unit_fibre_finite α β ω h_ω (multiplier α β h)) hcard'
  have hgap : (fun i => s (i + 1) - s i) =
      fun i => difference_sequence_unit α β ω (multiplier α β h) (i + k) := by
    funext i
    rw [hk (i + 1), hk i]
    change sorted_multiset_unit α β ω (multiplier α β h) (i + 1 + k) -
        sorted_multiset_unit α β ω (multiplier α β h) (i + k) =
      sorted_multiset_unit α β ω (multiplier α β h) (i + k + 1) -
        sorted_multiset_unit α β ω (multiplier α β h) (i + k)
    rw [add_right_comm]
  rw [hgap, hasPeriodLength_shift]
  exact main_theorem_geometric_concrete α β h ω h_ω

/-- **Theorem `thm:main` of the paper, for the strip itself.**  Enumerate the
accepted lattice points by `ℤ`, each exactly once, in nondecreasing order of
their projection `p̃ = βx + αy`.  Then the gap sequence
`δ i = p̃ (e (i + 1)) − p̃ (e i)` has minimal period `N / D` if `D ∣ N`, and `N`
otherwise, where `N = ⌊ωα⌋ + ⌊ωβ⌋ + 1` and `D = α² + β²`.  The statement
mentions neither residues nor the combinatorial sequence of `Basic.lean`. -/
theorem main_theorem_strip (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω})
    (he : Monotone (fun i => ptilde α β (e i))) :
    HasPeriodLength (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))
      (if (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat then
        (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat / (α ^ 2 + β ^ 2)
       else (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) := by
  haveI : NeZero (α ^ 2 + β ^ 2) := ⟨by have := pow_pos hβ 2; omega⟩
  have hinj : Function.Injective
      (fun i : ℤ => ((e i : {z : ℤ × ℤ // z ∈ acceptedPoints α β ω}) : ℤ × ℤ)) :=
    Subtype.val_injective.comp e.injective
  have hfib : ∀ p : ℤ, {i : ℤ | ptilde α β (e i) = p} =
      (fun i : ℤ => ((e i : {z : ℤ × ℤ // z ∈ acceptedPoints α β ω}) : ℤ × ℤ)) ⁻¹'
        {z | z ∈ acceptedPoints α β ω ∧ ptilde α β z = p} := by
    intro p
    ext i
    simp only [Set.mem_setOf_eq, Set.mem_preimage, (e i).2, true_and]
  have hsub : ∀ p : ℤ, {z : ℤ × ℤ | z ∈ acceptedPoints α β ω ∧ ptilde α β z = p} ⊆
      Set.range (fun i : ℤ => ((e i : {z : ℤ × ℤ // z ∈ acceptedPoints α β ω}) : ℤ × ℤ)) := by
    rintro p z ⟨hz, _⟩
    exact ⟨e.symm ⟨z, hz⟩, by simp⟩
  apply main_theorem_strip_of_fibres α β h hβ ω h_ω (fun i => ptilde α β (e i)) he
  · intro p
    rw [hfib p]
    exact (accepted_fibre_finite α β h hβ ω p).preimage hinj.injOn
  · intro p
    rw [hfib p, Set.ncard_preimage_of_injective_subset_range hinj (hsub p)]

/-- An enumeration as in `main_theorem_strip` exists. -/
theorem exists_strip_enumeration (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) :
    ∃ e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω},
      Monotone (fun i => ptilde α β (e i)) := by
  haveI : NeZero (α ^ 2 + β ^ 2) := ⟨by have := pow_pos hβ 2; omega⟩
  have hne : ∀ p : ℤ, Nonempty
      ({i : ℤ // sorted_multiset_unit α β ω (multiplier α β h) i = p} ≃
        {z : {z : ℤ × ℤ // z ∈ acceptedPoints α β ω} // ptilde α β z.1 = p}) := by
    intro p
    haveI : Finite {i : ℤ // sorted_multiset_unit α β ω (multiplier α β h) i = p} :=
      (sorted_multiset_unit_fibre_finite α β ω h_ω _ p).to_subtype
    haveI : Finite {z : ℤ × ℤ // z ∈ acceptedPoints α β ω ∧ ptilde α β z = p} :=
      (accepted_fibre_finite α β h hβ ω p).to_subtype
    have e1 : {z : {z : ℤ × ℤ // z ∈ acceptedPoints α β ω} // ptilde α β z.1 = p} ≃
        {z : ℤ × ℤ // z ∈ acceptedPoints α β ω ∧ ptilde α β z = p} :=
      Equiv.subtypeSubtypeEquivSubtypeInter (fun z : ℤ × ℤ => z ∈ acceptedPoints α β ω)
        (fun z => ptilde α β z = p)
    haveI : Finite {z : {z : ℤ × ℤ // z ∈ acceptedPoints α β ω} // ptilde α β z.1 = p} :=
      Finite.of_equiv _ e1.symm
    rw [← Finite.card_eq, Nat.card_congr e1]
    change Nat.card ↥{i : ℤ | sorted_multiset_unit α β ω (multiplier α β h) i = p} =
      Nat.card ↥{z : ℤ × ℤ | z ∈ acceptedPoints α β ω ∧ ptilde α β z = p}
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, sorted_multiset_unit_fibre_ncard α β ω h_ω,
      ncard_accepted_fibre α β h hβ ω p]
  let e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω} :=
    (Equiv.sigmaFiberEquiv (sorted_multiset_unit α β ω (multiplier α β h))).symm.trans
      ((Equiv.sigmaCongrRight fun p => (hne p).some).trans
        (Equiv.sigmaFiberEquiv
          fun z : {z : ℤ × ℤ // z ∈ acceptedPoints α β ω} => ptilde α β z.1))
  have key : ∀ i, ptilde α β (e i) = sorted_multiset_unit α β ω (multiplier α β h) i :=
    fun i => ((hne (sorted_multiset_unit α β ω (multiplier α β h) i)).some ⟨i, rfl⟩).2
  refine ⟨e, ?_⟩
  have hfun : (fun i => ptilde α β (e i)) = sorted_multiset_unit α β ω (multiplier α β h) :=
    funext key
  rw [hfun]
  exact sorted_multiset_unit_monotone α β ω h_ω _

/-- **Theorem `thm:setperiod` of the paper, for the strip itself.**  Let `s`
enumerate the set of projected values `βx + αy` of the accepted lattice points
in strictly increasing order.  Then the gap sequence `δ i = s (i + 1) − s i`
has minimal period `N` if `N < D`, and `1` otherwise. -/
theorem set_main_theorem_strip (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPoints α β ω) :
    HasPeriodLength (fun i => s (i + 1) - s i)
      (if (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2 then
        (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat
       else 1) := by
  haveI : NeZero (α ^ 2 + β ^ 2) := ⟨by have := pow_pos hβ 2; omega⟩
  have hr : Set.range s = Set.range (set_sorted_unit α β ω (multiplier α β h)) := by
    rw [hrange, image_ptilde_acceptedPoints α β h hβ ω, range_set_sorted_unit α β ω h_ω]
  obtain ⟨k, hk⟩ := exists_shift_of_strictMono hs
    (set_sorted_unit_strictMono α β ω h_ω (multiplier α β h)) hr
  have hgap : (fun i => s (i + 1) - s i) =
      fun i => set_difference_sequence_unit α β ω (multiplier α β h) (i + k) := by
    funext i
    rw [hk (i + 1), hk i]
    change set_sorted_unit α β ω (multiplier α β h) (i + 1 + k) -
        set_sorted_unit α β ω (multiplier α β h) (i + k) =
      set_sorted_unit α β ω (multiplier α β h) (i + k + 1) -
        set_sorted_unit α β ω (multiplier α β h) (i + k)
    rw [add_right_comm]
  rw [hgap, hasPeriodLength_shift]
  exact set_main_theorem_geometric_concrete α β h ω h_ω

/-- An enumeration as in `set_main_theorem_strip` exists. -/
theorem exists_strip_set_enumeration (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) :
    ∃ s : ℤ → ℤ, StrictMono s ∧ Set.range s = ptilde α β '' acceptedPoints α β ω := by
  haveI : NeZero (α ^ 2 + β ^ 2) := ⟨by have := pow_pos hβ 2; omega⟩
  refine ⟨set_sorted_unit α β ω (multiplier α β h),
    set_sorted_unit_strictMono α β ω h_ω _, ?_⟩
  rw [image_ptilde_acceptedPoints α β h hβ ω, range_set_sorted_unit α β ω h_ω]

end StripTheorems

end CutAndProject
