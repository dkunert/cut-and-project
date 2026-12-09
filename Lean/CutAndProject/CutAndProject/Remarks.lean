import CutAndProject.Shifted
import CutAndProject.Corollaries

/-!
# Remarks of the paper

The paper accompanies its theorems with remarks that interpret the quantities
`N = ⌊ωα⌋ + ⌊ωβ⌋ + 1` and `D = α² + β²` and settle the boundary cases.  This
file states them in the notation of the paper: levels `r`, residues `c_r`,
accepted lattice points.  The statements of the first part are about the strip
of Section 2 and its levels; those of Remark `rem:offset` are about windows of
levels and the numbers `N` and `N_t` of levels they contain.

## Remarks 3.2, 3.3 and 5.4, Section 2.5, Lemmas 4.3 and 4.4

* `card_levels`, `invariant_image_acceptedPoints` -- Remark `rem:N`: `N` is the
  number of integers in `[−ωβ, ωα]`, and every one of these levels is the
  invariant of an accepted lattice point, so there are exactly `N` tracks.
* `ptilde_image_level` -- equation `eq:Pr` and Remark `rem:D`: the projected
  values on the level `r` form the arithmetic progression `P_r = {c_r + k D}`
  with common difference `D`.
* `residue_distribution_levels`, `uniform_residue_distribution_levels` --
  Lemmas `lem:nonuniform` and `lem:uniform`, as statements about the residues
  `c_r` of an interval `[a, b]` of levels instead of the hit counter of
  `Basic.lean`.
* `acceptedPoints_zero`, `gap_omega_zero`, `isMultisetPeriodOf_omega_zero` --
  Section 2.5 (the case `ω = 0`): the accepted lattice points are the multiples
  of `(β, α)`, all gaps equal `D`, and the period length is `1`.
* `boundary_existsUnique`, `boundary_gap` -- Remark `rem:boundary` (the case
  `N = D`): every integer is a projected value with multiplicity `1`, and all
  gaps equal `1`.

## Remark 7.9

Remark `rem:offset` says how the offset `t` of the shifted window of Section 7.2
enters, and which numbers of levels occur.

* `count_hits_unit_shift` -- another first level `r0 + k` translates the
  multiplicity function by `u · k`, so the offset matters only through the
  count `N_t`.
* `levelCount_eq_or`, `exists_levelCount_eq_floor`,
  `exists_levelCount_eq_floor_add_one`, `exists_levelCount_eq_zero_iff` -- with
  `w = ω(α + β)`, the shifted window contains `⌊w⌋` or `⌊w⌋ + 1` levels, both
  numbers occur as `t` varies, and the window is empty for some `t` exactly
  when `w < 1`.
* `levelNumber_range` -- the count `N` of the unshifted window takes every
  positive integer value except the multiples of `α + β`.
* `gcd_add_sq`, `add_dvd_add_sq_iff`, `exists_levelNumber_eq_D` --
  `gcd(α + β, D) = gcd(α + β, 2)`, so `α + β` divides `D` only for
  `α = β = 1`, and for every other slope the unshifted window attains `N = D`.
* `not_dvd_levelNumber_slope_one`, `exists_dvd_levelCount_slope_one` -- the
  slope `1`: `N` is odd and `D = 2`, so the degenerate case `D ∣ N_t` occurs
  only for shifted windows.
-/

namespace CutAndProject

section Remarks

/-! ### Remarks `rem:N` and `rem:D`: tracks and their common difference -/

/-- **Remark `rem:N`.**  `N` is the number of integers in `[−ωβ, ωα]`. -/
theorem card_levels (α β : ℕ) (ω : ℝ) :
    Nat.card {r : ℤ // -(ω * β) ≤ (r : ℝ) ∧ (r : ℝ) ≤ ω * α} =
      (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (invariant_bounds_iff α β ω)),
    Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
  congr 1
  ring

/-- The representative `c_r.val` of the residue `c_r` is congruent to `c_r` modulo `D`. -/
private lemma cast_val_c_r (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] (r : ℤ) :
    ((((c_r α β h r).val : ℕ) : ℤ) : ZMod (α ^ 2 + β ^ 2)) = c_r α β h r := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Remark `rem:N` and Section 4.2: every level of the window is realized by an accepted
lattice point, so there are exactly `N` tracks. -/
theorem invariant_image_acceptedPoints (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) :
    invariant α β '' acceptedPoints α β ω = ↑(Finset.Icc (-⌊ω * β⌋) ⌊ω * α⌋) := by
  haveI := neZero_sq_add_sq α β h
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (mem_acceptedPoints_iff_levels α β hβ ω z).mp hz
  · -- the lattice point with invariant `r` and projection `c_r` is accepted
    intro hr
    obtain ⟨z, hz, -⟩ :=
      exists_point_of_residue α β h ((c_r α β h r).val : ℤ) r (cast_val_c_r α β h r)
    exact ⟨z, (mem_acceptedPoints_iff_levels α β hβ ω z).mpr (hz ▸ hr), hz⟩

/-- **Equation `eq:Pr` and Remark `rem:D`.**  The projected values of the lattice points
with invariant `r` form the arithmetic progression `P_r = {c_r + k D}`. -/
theorem ptilde_image_level (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)] (r : ℤ) :
    ptilde α β '' {z | invariant α β z = r} =
      {p : ℤ | ∃ k : ℤ, p = ((c_r α β h r).val : ℤ) + k * ((α ^ 2 + β ^ 2 : ℕ) : ℤ)} := by
  ext p
  constructor
  · -- necessity of `eq:residue`: `p̃ ≡ c_r (mod D)`
    rintro ⟨z, rfl, rfl⟩
    have hres : ((((c_r α β h (invariant α β z)).val : ℕ) : ℤ) : ZMod (α ^ 2 + β ^ 2)) =
        ((ptilde α β z : ℤ) : ZMod (α ^ 2 + β ^ 2)) := by
      rw [cast_val_c_r, ptilde_cast_eq_c_r]
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hres
    exact ⟨k, by rw [mul_comm, ← hk]; ring⟩
  · -- sufficiency of `eq:residue`
    rintro ⟨k, rfl⟩
    obtain ⟨z, hz, hp⟩ := exists_point_of_residue α β h
      (((c_r α β h r).val : ℤ) + k * ((α ^ 2 + β ^ 2 : ℕ) : ℤ)) r (by
        rw [Int.cast_add, Int.cast_mul, cast_val_c_r, Int.cast_natCast, ZMod.natCast_self,
          mul_zero, add_zero])
    exact ⟨z, hz, hp⟩

/-! ### Lemmas `lem:nonuniform` and `lem:uniform` in the notation of the paper -/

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
      (α ^ 2 + β ^ 2) - (b + 1 - a).toNat % (α ^ 2 + β ^ 2) := by
  simp only [card_filter_Icc_c_r]
  exact residue_distribution_unit (α ^ 2 + β ^ 2) (multiplier α β h)
    (a : ZMod (α ^ 2 + β ^ 2)).val (b + 1 - a).toNat

/-- **Lemma `lem:uniform` in the notation of the paper.** -/
theorem uniform_residue_distribution_levels (α β : ℕ) (h : Nat.Coprime α β)
    [NeZero (α ^ 2 + β ^ 2)] (a b : ℤ)
    (hdvd : (α ^ 2 + β ^ 2) ∣ (b + 1 - a).toNat) (c : ZMod (α ^ 2 + β ^ 2)) :
    ((Finset.Icc a b).filter (fun r => c_r α β h r = c)).card =
      (b + 1 - a).toNat / (α ^ 2 + β ^ 2) := by
  rw [card_filter_Icc_c_r]
  exact uniform_residue_distribution_unit _ _ _ _ hdvd c

/-! ### Section 2.5: the case `ω = 0` -/

/-- For `ω = 0` the window consists of the level `0` alone. -/
private lemma mem_acceptedPoints_zero_iff (α β : ℕ) (hβ : 0 < β) (z : ℤ × ℤ) :
    z ∈ acceptedPoints α β 0 ↔ invariant α β z ∈ Finset.Icc (0 : ℤ) 0 := by
  rw [mem_acceptedPoints_iff_levels α β hβ 0 z]
  simp

/-- **Section 2.5.**  For `ω = 0` the accepted lattice points are the multiples of the
direction vector `(β, α)`. -/
theorem acceptedPoints_zero (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) :
    acceptedPoints α β 0 = {z : ℤ × ℤ | ∃ k : ℤ, z = (k * (β : ℤ), k * (α : ℤ))} := by
  have hβ' : (β : ℤ) ≠ 0 := by exact_mod_cast hβ.ne'
  ext ⟨x, y⟩
  rw [mem_acceptedPoints_zero_iff α β hβ, Finset.mem_Icc, ← le_antisymm_iff, eq_comm,
    Set.mem_setOf_eq]
  simp only [invariant]
  constructor
  · -- `αx = βy` and `gcd(α, β) = 1` give `β ∣ x`
    intro hxy
    have hcop : IsCoprime (β : ℤ) (α : ℤ) := (Nat.isCoprime_iff_coprime.mpr h).symm
    obtain ⟨k, rfl⟩ : (β : ℤ) ∣ x :=
      hcop.dvd_of_dvd_mul_left ⟨y, by linarith⟩
    refine ⟨k, Prod.ext (mul_comm _ _) ?_⟩
    apply mul_left_cancel₀ hβ'
    change (β : ℤ) * y = (β : ℤ) * (k * (α : ℤ))
    linarith
  · rintro ⟨k, hk⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
    ring

/-- Section 2.5: for `ω = 0` all gaps equal `D`. -/
theorem gap_omega_zero (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β 0})
    (he : Monotone (fun i => ptilde α β (e i))) (i : ℤ) :
    ptilde α β (e (i + 1)) - ptilde α β (e i) = ((α ^ 2 + β ^ 2 : ℕ) : ℤ) := by
  -- one level, so `p̃^{(i+1)} = p̃^{(i)} + D`
  have hN := ptilde_enumeration_add_N α β h 0 0 _ (mem_acceptedPoints_zero_iff α β hβ) e he i
  rw [show (((0 : ℤ) + 1 - 0).toNat : ℤ) = 1 by norm_num] at hN
  rw [hN]
  ring

/-- Section 2.5: for `ω = 0` the period length is `1`. -/
theorem isMultisetPeriodOf_omega_zero (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) :
    IsMultisetPeriodOf α β (acceptedPoints α β 0) 1 := by
  -- formula `eq:formula` with `N = 1`: `1 / D = 1` if `D ∣ 1`, and `N = 1` otherwise
  rw [isMultisetPeriodOf_iff α β h hβ 0 le_rfl, multisetPeriod]
  have hN : (⌊(0 : ℝ) * α⌋ + ⌊(0 : ℝ) * β⌋ + 1).toNat = 1 := by simp
  rw [hN]
  split_ifs with hD
  · rw [Nat.dvd_one.mp hD]
  · rfl

/-! ### Remark `rem:boundary`: the case `N = D` -/

/-- **Remark `rem:boundary`.**  If `N = D`, every integer is a projected value with
multiplicity `1`. -/
theorem boundary_existsUnique (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat = α ^ 2 + β ^ 2) (p : ℤ) :
    ∃! z : ℤ × ℤ, z ∈ acceptedPoints α β ω ∧ ptilde α β z = p := by
  haveI := neZero_sq_add_sq α β h
  -- `D` consecutive levels hit every residue class exactly once
  have hcard : Nat.card {z : ℤ × ℤ // z ∈ acceptedPoints α β ω ∧ ptilde α β z = p} = 1 := by
    rw [card_accepted_fibre α β h hβ ω p, hND, count_hits_unit_eq_count_hits, count_hits_D]
  obtain ⟨hsub, ⟨z, hz⟩⟩ := Nat.card_eq_one_iff_unique.mp hcard
  exact ⟨z, hz, fun w hw => congrArg Subtype.val (hsub.elim ⟨w, hw⟩ ⟨z, hz⟩)⟩

/-- Remark `rem:boundary`: if `N = D`, all gaps equal `1`. -/
theorem boundary_gap (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat = α ^ 2 + β ^ 2)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω})
    (he : Monotone (fun i => ptilde α β (e i))) (i : ℤ) :
    ptilde α β (e (i + 1)) - ptilde α β (e i) = 1 := by
  haveI := neZero_sq_add_sq α β h
  have hN : (⌊ω * α⌋ + 1 - -⌊ω * β⌋).toNat = α ^ 2 + β ^ 2 := by
    rw [← hND]
    congr 1
    ring
  -- every integer is listed `N / D = 1` times, so the enumeration is a translation
  obtain ⟨k, hk⟩ := ptilde_enumeration_eq_ediv α β h (-⌊ω * β⌋) ⌊ω * α⌋ _
    (mem_acceptedPoints_iff_levels α β hβ ω) (dvd_of_eq hN.symm) e he
  rw [hN, Nat.div_self (NeZero.pos _)] at hk
  rw [hk, hk, Nat.cast_one, Int.ediv_one, Int.ediv_one]
  ring

end Remarks

section RemarkOffset

/-! ### Remark `rem:offset`: the offset enters only through the count `N_t` -/

/-- **Remark `rem:offset`, first sentence.**  Replacing the first level `r0` by `r0 + k`
translates the multiplicity function by `u · k`. -/
lemma count_hits_unit_shift (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 k N : ℕ) (x : ZMod D) :
    count_hits_unit D u (r0 + k) N (x + (u : ZMod D) * (k : ZMod D)) =
      count_hits_unit D u r0 N x := by
  unfold count_hits_unit
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro _
  rw [Nat.cast_add, add_right_comm, mul_add, add_left_inj]

/-! ### Remark `rem:offset`: the counts `N_t` of the shifted windows -/

/-- Remark `rem:offset`: a closed interval of length `w = ω(α + β)` contains `⌊w⌋` or
`⌊w⌋ + 1` integers. -/
theorem levelCount_eq_or (α β : ℕ) (ω t : ℝ) :
    levelCount α β ω t = ⌊ω * ((α : ℝ) + β)⌋ ∨ levelCount α β ω t = ⌊ω * ((α : ℝ) + β)⌋ + 1 := by
  -- with `x = t − ωβ` and `w = ω(α + β)`: `⌊w⌋ + ⌈x⌉ − 1 ≤ ⌊x + w⌋ ≤ ⌊w⌋ + ⌈x⌉`
  have hsum : t + ω * α = t - ω * β + ω * ((α : ℝ) + β) := by ring
  have hlow : ⌊ω * ((α : ℝ) + β)⌋ + ⌈t - ω * β⌉ - 1 ≤ ⌊t + ω * α⌋ := by
    rw [Int.le_floor, hsum]
    push_cast
    have hw := Int.floor_le (ω * ((α : ℝ) + β))
    have hx := Int.ceil_lt_add_one (t - ω * β)
    linarith
  have hupp : ⌊t + ω * α⌋ ≤ ⌊ω * ((α : ℝ) + β)⌋ + ⌈t - ω * β⌉ := by
    rw [← Int.lt_add_one_iff, Int.floor_lt, hsum]
    push_cast
    have hw := Int.lt_floor_add_one (ω * ((α : ℝ) + β))
    have hx := Int.le_ceil (t - ω * β)
    linarith
  unfold levelCount
  omega

/-- Remark `rem:offset`: the count `⌊w⌋` occurs for some offset. -/
theorem exists_levelCount_eq_floor (α β : ℕ) (ω : ℝ) :
    ∃ t : ℝ, levelCount α β ω t = ⌊ω * ((α : ℝ) + β)⌋ := by
  -- the window starts at `x = (1 − {w}) / 2 ∈ (0, 1/2]` and ends at `x + w < ⌊w⌋ + 1`
  have hw : ω * ((α : ℝ) + β) = ω * α + ω * β := by ring
  have hfr := Int.floor_add_fract (ω * ((α : ℝ) + β))
  have hf0 := Int.fract_nonneg (ω * ((α : ℝ) + β))
  have hf1 := Int.fract_lt_one (ω * ((α : ℝ) + β))
  refine ⟨ω * β + (1 - Int.fract (ω * ((α : ℝ) + β))) / 2, ?_⟩
  have hceil : ⌈ω * β + (1 - Int.fract (ω * ((α : ℝ) + β))) / 2 - ω * β⌉ = 1 := by
    rw [Int.ceil_eq_iff, Int.cast_one]
    constructor <;> linarith
  have hfloor : ⌊ω * β + (1 - Int.fract (ω * ((α : ℝ) + β))) / 2 + ω * α⌋ =
      ⌊ω * ((α : ℝ) + β)⌋ := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  unfold levelCount
  rw [hceil, hfloor]
  ring

/-- Remark `rem:offset`: the count `⌊w⌋ + 1` occurs for some offset. -/
theorem exists_levelCount_eq_floor_add_one (α β : ℕ) (ω : ℝ) :
    ∃ t : ℝ, levelCount α β ω t = ⌊ω * ((α : ℝ) + β)⌋ + 1 := by
  -- the window starts at the integer `0`
  refine ⟨ω * β, ?_⟩
  unfold levelCount
  rw [sub_self, Int.ceil_zero, sub_zero, show ω * β + ω * α = ω * ((α : ℝ) + β) by ring]

/-- Remark `rem:offset`: the window contains no integer for some `t` exactly when `w < 1`. -/
theorem exists_levelCount_eq_zero_iff (α β : ℕ) (ω : ℝ) (hω : 0 ≤ ω) :
    (∃ t : ℝ, levelCount α β ω t = 0) ↔ ω * ((α : ℝ) + β) < 1 := by
  have hw : (0 : ℝ) ≤ ω * ((α : ℝ) + β) := mul_nonneg hω (by positivity)
  have hfl : 0 ≤ ⌊ω * ((α : ℝ) + β)⌋ := Int.floor_nonneg.mpr hw
  constructor
  · rintro ⟨t, ht⟩
    have h0 : ⌊ω * ((α : ℝ) + β)⌋ = 0 := by
      rcases levelCount_eq_or α β ω t with h | h <;> omega
    exact (Int.floor_eq_zero_iff.mp h0).2
  · intro h1
    obtain ⟨t, ht⟩ := exists_levelCount_eq_floor α β ω
    exact ⟨t, ht.trans (Int.floor_eq_zero_iff.mpr ⟨hw, h1⟩)⟩

/-! ### Remark `rem:offset`: the counts `N` of the unshifted window

The paper lets `ω` grow and watches the two floors of `eq:ND` jump.  Here `ω` runs through
the multiples `c / (αβ)`, at which `N − 1 = ⌊c / β⌋ + ⌊c / α⌋`. -/

/-- The unshifted window never has a multiple of `α + β` as its count: for `ω ≥ j` it
contains more than `j(α + β)` levels, for `ω < j` fewer. -/
private lemma not_add_dvd_levelNumber (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) (ω : ℝ)
    (hω : 0 ≤ ω) : ¬ (α + β) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat := by
  rintro ⟨j, hj⟩
  have hA : 0 ≤ ⌊ω * α⌋ := Int.floor_nonneg.mpr (mul_nonneg hω (Nat.cast_nonneg α))
  have hB : 0 ≤ ⌊ω * β⌋ := Int.floor_nonneg.mpr (mul_nonneg hω (Nat.cast_nonneg β))
  have hN : ⌊ω * α⌋ + ⌊ω * β⌋ + 1 = ((α : ℤ) + β) * j := by
    rw [← Int.toNat_of_nonneg (by omega : 0 ≤ ⌊ω * α⌋ + ⌊ω * β⌋ + 1), hj]
    push_cast
    ring
  rcases le_or_gt (j : ℝ) ω with hle | hlt
  · -- `ω ≥ j`: both floors are at least `jα` and `jβ`
    have h1 : (j : ℤ) * α ≤ ⌊ω * α⌋ := by
      rw [Int.le_floor]
      push_cast
      exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg α)
    have h2 : (j : ℤ) * β ≤ ⌊ω * β⌋ := by
      rw [Int.le_floor]
      push_cast
      exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg β)
    linarith
  · -- `ω < j`: both floors are less than `jα` and `jβ`
    have h1 : ⌊ω * α⌋ < (j : ℤ) * α := by
      rw [Int.floor_lt]
      push_cast
      exact mul_lt_mul_of_pos_right hlt (Nat.cast_pos.mpr hα)
    have h2 : ⌊ω * β⌋ < (j : ℤ) * β := by
      rw [Int.floor_lt]
      push_cast
      exact mul_lt_mul_of_pos_right hlt (Nat.cast_pos.mpr hβ)
    linarith

/-- For `ω = c / (αβ)` the first floor of `eq:ND` is `⌊c / β⌋`. -/
private lemma floor_div_mul_left (α β c : ℕ) (hα : 0 < α) (hβ : 0 < β) :
    ⌊(c : ℝ) / ((α : ℝ) * β) * α⌋ = ((c / β : ℕ) : ℤ) := by
  have hα' : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
  have hβ' : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hβ.ne'
  rw [show (c : ℝ) / ((α : ℝ) * β) * α = (c : ℝ) / β by field_simp, Int.floor_div_natCast,
    Int.floor_natCast, Int.natCast_ediv]

/-- For `ω = c / (αβ)` the second floor of `eq:ND` is `⌊c / α⌋`. -/
private lemma floor_div_mul_right (α β c : ℕ) (hα : 0 < α) (hβ : 0 < β) :
    ⌊(c : ℝ) / ((α : ℝ) * β) * β⌋ = ((c / α : ℕ) : ℤ) := by
  have hα' : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
  have hβ' : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hβ.ne'
  rw [show (c : ℝ) / ((α : ℝ) * β) * β = (c : ℝ) / α by field_simp, Int.floor_div_natCast,
    Int.floor_natCast, Int.natCast_ediv]

/-- One step `c → c + 1` raises `⌊c / β⌋ + ⌊c / α⌋` by at most `2`, and by `2` only if both
floors jump, that is, if `α` and `β` divide `c + 1`. -/
private lemma div_add_div_succ (α β c : ℕ) :
    (c + 1) / β + (c + 1) / α ≤ c / β + c / α + 2 ∧
      ((c + 1) / β + (c + 1) / α = c / β + c / α + 2 → α ∣ c + 1 ∧ β ∣ c + 1) := by
  rw [Nat.succ_div (a := c) (b := β), Nat.succ_div (a := c) (b := α)]
  split_ifs with h1 h2 h2
  · exact ⟨by omega, fun _ => ⟨h2, h1⟩⟩
  -- if at most one floor jumps, the step is less than `2`
  all_goals exact ⟨by omega, fun h => by omega⟩

/-- Where both floors jump, the sum `⌊c / β⌋ + ⌊c / α⌋` is a multiple of `α + β`: by
coprimality `c = kαβ`, and the sum is `k(α + β)`. -/
private lemma add_dvd_div_add_div (α β c : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β)
    (h1 : α ∣ c) (h2 : β ∣ c) : (α + β) ∣ c / β + c / α := by
  obtain ⟨k, rfl⟩ := h.mul_dvd_of_dvd_of_dvd h1 h2
  refine ⟨k, ?_⟩
  rw [show α * β * k = α * k * β by ring, Nat.mul_div_cancel _ hβ,
    show α * k * β = β * k * α by ring, Nat.mul_div_cancel _ hα]
  ring

/-- Every `n` with `(α + β) ∤ n + 1` is a value of `c ↦ ⌊c / β⌋ + ⌊c / α⌋`: at the least
`c` whose value is at least `n`, the value is `n`, because a step that skips `n` is a jump
by `2` onto a multiple of `α + β`. -/
private lemma exists_div_add_div_eq (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β)
    (n : ℕ) (hn : ¬ (α + β) ∣ n + 1) : ∃ c : ℕ, c / β + c / α = n := by
  have hex : ∃ c : ℕ, n ≤ c / β + c / α :=
    ⟨n * β, by rw [Nat.mul_div_cancel _ hβ]; exact Nat.le_add_right _ _⟩
  have hle := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · -- the value at `c = 0` is `0`
    rw [h0, Nat.zero_div, Nat.zero_div] at hle ⊢
    omega
  · obtain ⟨c, hc⟩ := Nat.exists_eq_add_one_of_ne_zero hpos.ne'
    have hlt : c / β + c / α < n := not_le.mp (Nat.find_min hex (by omega))
    rw [hc] at hle ⊢
    obtain ⟨hstep, hjump⟩ := div_add_div_succ α β c
    by_contra hne
    -- the step `c → c + 1` skips `n`: it is a jump by `2`, from `n − 1` to `n + 1`
    obtain ⟨h1, h2⟩ := hjump (by omega)
    have hdvd := add_dvd_div_add_div α β (c + 1) h hα hβ h1 h2
    rw [show (c + 1) / β + (c + 1) / α = n + 1 by omega] at hdvd
    exact hn hdvd

/-- **Remark `rem:offset`.**  The count `N` of the unshifted window takes every positive
integer value except the multiples of `α + β`. -/
theorem levelNumber_range (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    (∃ ω : ℝ, 0 ≤ ω ∧ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat = n) ↔ 0 < n ∧ ¬ (α + β) ∣ n := by
  constructor
  · rintro ⟨ω, hω, rfl⟩
    refine ⟨?_, not_add_dvd_levelNumber α β hα hβ ω hω⟩
    have hA : 0 ≤ ⌊ω * α⌋ := Int.floor_nonneg.mpr (mul_nonneg hω (Nat.cast_nonneg α))
    have hB : 0 ≤ ⌊ω * β⌋ := Int.floor_nonneg.mpr (mul_nonneg hω (Nat.cast_nonneg β))
    omega
  · rintro ⟨hn, hdvd⟩
    obtain ⟨c, hc⟩ :=
      exists_div_add_div_eq α β h hα hβ (n - 1) (by rwa [Nat.sub_add_cancel hn])
    refine ⟨(c : ℝ) / ((α : ℝ) * β), by positivity, ?_⟩
    rw [floor_div_mul_left α β c hα hβ, floor_div_mul_right α β c hα hβ]
    omega

/-! ### Remark `rem:offset`: `gcd(α + β, D)` and the slope `1` -/

/-- `gcd(s, a) = gcd(s, b)` if `s` divides `a + b`. -/
private lemma gcd_eq_gcd_of_dvd_add (s a b : ℕ) (h : s ∣ a + b) : Nat.gcd s a = Nat.gcd s b :=
  Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left s a)
      ((Nat.dvd_add_right (Nat.gcd_dvd_right s a)).mp ((Nat.gcd_dvd_left s a).trans h)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left s b)
      ((Nat.dvd_add_left (Nat.gcd_dvd_right s b)).mp ((Nat.gcd_dvd_left s b).trans h)))

/-- Remark `rem:offset`: `gcd(α + β, D) = gcd(α + β, 2)`. -/
theorem gcd_add_sq (α β : ℕ) (h : Nat.Coprime α β) :
    Nat.gcd (α + β) (α ^ 2 + β ^ 2) = Nat.gcd (α + β) 2 := by
  -- `gcd(α + β, αβ) = 1`
  have hcop : Nat.Coprime (α * β) (α + β) :=
    Nat.Coprime.mul_left (Nat.coprime_self_add_right.mpr h)
      (Nat.coprime_add_self_right.mpr h.symm)
  -- `D = (α + β)² − 2αβ`
  rw [gcd_eq_gcd_of_dvd_add (α + β) (α ^ 2 + β ^ 2) (2 * (α * β)) ⟨α + β, by ring⟩,
    Nat.Coprime.gcd_mul_right_cancel_right 2 hcop]

/-- Remark `rem:offset`: `α + β` divides `D` only for `α = β = 1`. -/
theorem add_dvd_add_sq_iff (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β) :
    (α + β) ∣ (α ^ 2 + β ^ 2) ↔ α = 1 ∧ β = 1 := by
  constructor
  · intro hdvd
    -- `α + β = gcd(α + β, D) = gcd(α + β, 2)` divides `2`
    have h2 : α + β ∣ 2 := by
      rw [← Nat.gcd_eq_left hdvd, gcd_add_sq α β h]
      exact Nat.gcd_dvd_right _ _
    have hle := Nat.le_of_dvd two_pos h2
    omega
  · rintro ⟨rfl, rfl⟩
    exact dvd_rfl

/-- Remark `rem:offset`: for every slope other than `1`, the unshifted window attains
`N = D`. -/
theorem exists_levelNumber_eq_D (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β)
    (hne : ¬ (α = 1 ∧ β = 1)) :
    ∃ ω : ℝ, 0 ≤ ω ∧ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat = α ^ 2 + β ^ 2 :=
  (levelNumber_range α β h hα hβ _).mpr
    ⟨by positivity, fun hdvd => hne ((add_dvd_add_sq_iff α β h hα hβ).mp hdvd)⟩

/-- Remark `rem:offset`: for the slope `1` the unshifted window is never degenerate. -/
theorem not_dvd_levelNumber_slope_one (ω : ℝ) (hω : 0 ≤ ω) :
    ¬ (1 ^ 2 + 1 ^ 2) ∣ (⌊ω * ((1 : ℕ) : ℝ)⌋ + ⌊ω * ((1 : ℕ) : ℝ)⌋ + 1).toNat := by
  -- `N = 2⌊ω⌋ + 1` is odd and `D = 2`
  have hfl : 0 ≤ ⌊ω * ((1 : ℕ) : ℝ)⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg hω (Nat.cast_nonneg 1))
  rw [show (1 ^ 2 + 1 ^ 2 : ℕ) = 2 from rfl]
  omega

/-- Remark `rem:offset`: for the slope `1` a shifted window can be degenerate. -/
theorem exists_dvd_levelCount_slope_one :
    ∃ ω t : ℝ, 0 ≤ ω ∧ 1 ≤ levelCount 1 1 ω t ∧
      (1 ^ 2 + 1 ^ 2) ∣ (levelCount 1 1 ω t).toNat := by
  -- `ω = 3/4`, `t = 1/2`: the window `[−1/4, 5/4]` contains the two levels `0` and `1`
  have hcount : levelCount 1 1 (3 / 4) (1 / 2) = 2 := by
    have hfloor : ⌊(1 / 2 : ℝ) + 3 / 4 * ((1 : ℕ) : ℝ)⌋ = 1 := by
      rw [Int.floor_eq_iff]
      norm_num
    have hceil : ⌈(1 / 2 : ℝ) - 3 / 4 * ((1 : ℕ) : ℝ)⌉ = 0 := by
      rw [Int.ceil_eq_iff]
      norm_num
    unfold levelCount
    rw [hfloor, hceil]
    norm_num
  refine ⟨3 / 4, 1 / 2, by norm_num, ?_, ?_⟩
  · rw [hcount]
    norm_num
  · rw [hcount]
    decide

end RemarkOffset

end CutAndProject
