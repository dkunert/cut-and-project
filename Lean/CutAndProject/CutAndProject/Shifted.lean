import CutAndProject.Levels

/-!
# The shifted window (Corollary `cor:offset`)

Section 7.2 of the paper moves the window of levels: for an offset `t : ℝ` it
accepts the lattice points whose invariant `r = αx − βy` lies in
`I_t = [t − ωβ, t + ωα]`.  The set of these points is `C_t`, and `N_t` is the
number of integers in `I_t` (equation `eq:Nt`).  Corollary `cor:offset` says
that both period formulas hold for `C_t` with `N_t` in place of `N`.

The integers in `I_t` are the levels `⌈t − ωβ⌉, …, ⌊t + ωα⌋`, so `C_t` is a set
of lattice points given by an interval of levels, and `Levels.lean` applies
with `a = ⌈t − ωβ⌉` and `b = ⌊t + ωα⌋`.

* `acceptedPointsShifted`, `levelCount` -- the set `C_t` and the number `N_t`.
* `mem_acceptedPointsShifted_iff_levels`, `levelCount_eq` -- `C_t` is the set of
  lattice points with level in `[a, b]` for `a = ⌈t − ωβ⌉` and `b = ⌊t + ωα⌋`,
  and `N_t = b + 1 − a`.
* `mem_acceptedPointsShifted_iff_strip`, `acceptedPointsShifted_zero`,
  `levelCount_zero` -- `C_t` is the strip of Section 2 with both bounding lines
  shifted by `−t/β`; `C_0 = C` and `N_0 = N`.
* `card_levels_shifted`, `levelCount_nonneg` -- equation `eq:Nt`: the window
  `I_t` contains `N_t` integers, and `N_t ≥ 0` for `ω ≥ 0`.
* `acceptedPointsShifted_eq_empty` -- if `N_t = 0`, then `C_t = ∅`.
* `main_theorem_shifted`, `set_main_theorem_shifted` -- Corollary `cor:offset`,
  multiset and set convention.
* `exists_shifted_enumeration`, `exists_shifted_set_enumeration` -- the
  enumerations of the two theorems exist if `N_t ≥ 1`, so the theorems are not
  vacuous.

The definitions and the period theorems put no condition on `ω`, `t` or `β`.
Only the comparison with the strip of Section 2 needs `0 < β`, because that
strip is defined through the slope `α / β`.
-/

namespace CutAndProject

section Shifted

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
    levelCount α β ω t = ⌊t + ω * α⌋ + 1 - ⌈t - ω * β⌉ := by
  unfold levelCount
  ring

/-- An integer lies in the real interval `[lo, hi]` if and only if it lies in the interval
`[⌈lo⌉, ⌊hi⌋]` of `ℤ`. -/
private lemma mem_Icc_ceil_floor (lo hi : ℝ) (r : ℤ) :
    r ∈ Finset.Icc ⌈lo⌉ ⌊hi⌋ ↔ lo ≤ (r : ℝ) ∧ (r : ℝ) ≤ hi := by
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]

/-- `C_t` is the set of lattice points with level in `[⌈t − ωβ⌉, ⌊t + ωα⌋]`: the invariant is
an integer, so it lies in `I_t` if and only if it lies between these two integers. -/
lemma mem_acceptedPointsShifted_iff_levels (α β : ℕ) (ω t : ℝ) (z : ℤ × ℤ) :
    z ∈ acceptedPointsShifted α β ω t ↔
      invariant α β z ∈ Finset.Icc ⌈t - ω * β⌉ ⌊t + ω * α⌋ := by
  rw [mem_Icc_ceil_floor]
  rfl

/-- `C_t` is the strip of Section 2 with both bounding lines shifted vertically by `−t/β`. -/
lemma mem_acceptedPointsShifted_iff_strip (α β : ℕ) (hβ : 0 < β) (ω t : ℝ) (z : ℤ × ℤ) :
    z ∈ acceptedPointsShifted α β ω t ↔
      (α : ℝ) / (β : ℝ) * ((z.1 : ℝ) - ω) - t / (β : ℝ) ≤ (z.2 : ℝ) ∧
      (z.2 : ℝ) ≤ (α : ℝ) / (β : ℝ) * (z.1 : ℝ) + ω - t / (β : ℝ) := by
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ
  have hinv : ((invariant α β z : ℤ) : ℝ) = (α : ℝ) * z.1 - (β : ℝ) * z.2 := by
    simp [invariant]
  -- the lower line, multiplied by `β`, is the upper bound `r ≤ t + ωα`
  have e1 : (α : ℝ) / β * ((z.1 : ℝ) - ω) - t / β ≤ z.2 ↔
      ((invariant α β z : ℤ) : ℝ) ≤ t + ω * α := by
    rw [hinv, show (α : ℝ) / β * ((z.1 : ℝ) - ω) - t / β = ((α : ℝ) * ((z.1 : ℝ) - ω) - t) / β by
      field_simp, div_le_iff₀ hβ']
    constructor <;> intro hle <;> linarith
  -- the upper line, multiplied by `β`, is the lower bound `t − ωβ ≤ r`
  have e2 : (z.2 : ℝ) ≤ (α : ℝ) / β * (z.1 : ℝ) + ω - t / β ↔
      t - ω * β ≤ ((invariant α β z : ℤ) : ℝ) := by
    rw [hinv, show (α : ℝ) / β * (z.1 : ℝ) + ω - t / β = ((α : ℝ) * (z.1 : ℝ) + ω * β - t) / β by
      field_simp, le_div_iff₀ hβ']
    constructor <;> intro hle <;> linarith
  rw [e1, e2]
  exact and_comm

/-- `C_0 = C`. -/
lemma acceptedPointsShifted_zero (α β : ℕ) (hβ : 0 < β) (ω : ℝ) :
    acceptedPointsShifted α β ω 0 = acceptedPoints α β ω := by
  ext z
  rw [mem_acceptedPointsShifted_iff_levels, mem_acceptedPoints_iff_levels α β hβ, zero_sub,
    zero_add, Int.ceil_neg]

/-- `N_0 = N`. -/
lemma levelCount_zero (α β : ℕ) (ω : ℝ) : levelCount α β ω 0 = ⌊ω * α⌋ + ⌊ω * β⌋ + 1 := by
  unfold levelCount
  rw [zero_sub, zero_add, Int.ceil_neg]
  ring

/-- `N_t ≥ 0` for `ω ≥ 0`: the chain `⌈t − ωβ⌉ ≤ ⌈t⌉ ≤ ⌊t⌋ + 1 ≤ ⌊t + ωα⌋ + 1`. -/
lemma levelCount_nonneg (α β : ℕ) (ω t : ℝ) (hω : 0 ≤ ω) : 0 ≤ levelCount α β ω t := by
  have hα : (0 : ℝ) ≤ ω * α := mul_nonneg hω (Nat.cast_nonneg α)
  have hβ : (0 : ℝ) ≤ ω * β := mul_nonneg hω (Nat.cast_nonneg β)
  have h1 : ⌈t - ω * β⌉ ≤ ⌈t⌉ := Int.ceil_mono (by linarith)
  have h2 : ⌈t⌉ ≤ ⌊t⌋ + 1 := Int.ceil_le_floor_add_one t
  have h3 : ⌊t⌋ ≤ ⌊t + ω * α⌋ := Int.floor_mono (by linarith)
  unfold levelCount
  omega

/-- `N_t ≥ 1` says that the interval of levels is nonempty: `⌈t − ωβ⌉ ≤ ⌊t + ωα⌋`. -/
private lemma ceil_le_floor_of_one_le_levelCount (α β : ℕ) (ω t : ℝ)
    (hN : 1 ≤ levelCount α β ω t) : ⌈t - ω * β⌉ ≤ ⌊t + ω * α⌋ := by
  unfold levelCount at hN
  omega

/-- Equation `eq:Nt`: `N_t` is the number of integers in `I_t`. -/
theorem card_levels_shifted (α β : ℕ) (ω t : ℝ) :
    Nat.card {r : ℤ // t - ω * β ≤ (r : ℝ) ∧ (r : ℝ) ≤ t + ω * α} =
      (levelCount α β ω t).toNat := by
  -- the integers in `I_t` are the interval `[⌈t − ωβ⌉, ⌊t + ωα⌋]` of `ℤ`
  have hcongr : Nat.card {r : ℤ // t - ω * β ≤ (r : ℝ) ∧ (r : ℝ) ≤ t + ω * α} =
      Nat.card {r : ℤ // r ∈ Finset.Icc ⌈t - ω * β⌉ ⌊t + ω * α⌋} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun r => (mem_Icc_ceil_floor _ _ r).symm)
  rw [hcongr, Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc, levelCount_eq]

/-- Corollary `cor:offset`, last sentence: if `N_t = 0`, then `C_t = ∅`. -/
theorem acceptedPointsShifted_eq_empty (α β : ℕ) (ω t : ℝ) (h0 : levelCount α β ω t ≤ 0) :
    acceptedPointsShifted α β ω t = ∅ := by
  -- `N_t ≤ 0` says `⌊t + ωα⌋ < ⌈t − ωβ⌉`: the interval of levels is empty
  have hlt : ¬ ⌈t - ω * β⌉ ≤ ⌊t + ω * α⌋ := by
    unfold levelCount at h0
    omega
  ext z
  rw [mem_acceptedPointsShifted_iff_levels, Finset.Icc_eq_empty hlt]
  simp

/-- **Corollary `cor:offset` of the paper, multiset convention.**  Formula `eq:formula` holds
for the shifted window with `N_t` in place of `N`.  An enumeration `e` exists if and only if
`N_t ≥ 1` (`exists_shifted_enumeration`, `acceptedPointsShifted_eq_empty`). -/
theorem main_theorem_shifted (α β : ℕ) (h : Nat.Coprime α β) (ω t : ℝ)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t})
    (he : Monotone (fun i => ptilde α β (e i))) :
    HasPeriodLength (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i))
      (if (α ^ 2 + β ^ 2) ∣ (levelCount α β ω t).toNat then
        (levelCount α β ω t).toNat / (α ^ 2 + β ^ 2)
       else (levelCount α β ω t).toNat) := by
  rw [levelCount_eq]
  exact main_theorem_levels α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋ (acceptedPointsShifted α β ω t)
    (mem_acceptedPointsShifted_iff_levels α β ω t) e he

/-- **Corollary `cor:offset` of the paper, set convention.** -/
theorem set_main_theorem_shifted (α β : ℕ) (h : Nat.Coprime α β) (ω t : ℝ)
    (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde α β '' acceptedPointsShifted α β ω t) :
    HasPeriodLength (fun i => s (i + 1) - s i)
      (if (levelCount α β ω t).toNat < α ^ 2 + β ^ 2 then (levelCount α β ω t).toNat
       else 1) := by
  rw [levelCount_eq]
  exact set_main_theorem_levels α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋ (acceptedPointsShifted α β ω t)
    (mem_acceptedPointsShifted_iff_levels α β ω t) s hs hrange

/-- An enumeration as in `main_theorem_shifted` exists if `N_t ≥ 1`. -/
theorem exists_shifted_enumeration (α β : ℕ) (h : Nat.Coprime α β) (ω t : ℝ)
    (hN : 1 ≤ levelCount α β ω t) :
    ∃ e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted α β ω t},
      Monotone (fun i => ptilde α β (e i)) := by
  exact exists_levels_enumeration α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋
    (ceil_le_floor_of_one_le_levelCount α β ω t hN)
    (acceptedPointsShifted α β ω t) (mem_acceptedPointsShifted_iff_levels α β ω t)

/-- An enumeration as in `set_main_theorem_shifted` exists if `N_t ≥ 1`. -/
theorem exists_shifted_set_enumeration (α β : ℕ) (h : Nat.Coprime α β) (ω t : ℝ)
    (hN : 1 ≤ levelCount α β ω t) :
    ∃ s : ℤ → ℤ, StrictMono s ∧
      Set.range s = ptilde α β '' acceptedPointsShifted α β ω t := by
  exact exists_levels_set_enumeration α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋
    (ceil_le_floor_of_one_le_levelCount α β ω t hN)
    (acceptedPointsShifted α β ω t) (mem_acceptedPointsShifted_iff_levels α β ω t)

end Shifted

end CutAndProject
