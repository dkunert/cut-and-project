import CutAndProject.Shifted
import CutAndProject.Corollaries

/-!
# Remarks of the paper

The paper accompanies its theorems with remarks that interpret the quantities
`N = ⌊ωα⌋ + ⌊ωβ⌋ + 1` and `D = α² + β²` and settle the boundary cases.  This
file states them in the notation of the paper: levels `r`, residues `c_r`,
accepted lattice points.  The statements of the first part are about the strip
of Section 2, its levels and the residues `c_r`.  Some of them are more general
than the strip: those for Lemmas `lem:nonuniform` and `lem:uniform` hold for
every interval of levels, those for Section 2.3 for every set of lattice points
with a nondecreasing enumeration, and `invariant_add_direction` and
`ptilde_mul_direction` are identities for all lattice points and all integers
`k`.  The statements of Remark `rem:offset` are about windows of levels, the
lattice points on them, and the numbers `N` and `N_t` of levels they contain.

## Sections 2 to 6

Remarks 3.2, 3.3 and 5.4, statements of Sections 2.3 to 2.5, 4.1, 4.2 and 6.1,
Corollary 4.2, Lemmas 4.3 and 4.4, and the multiplicities in the proofs of Theorems 5.1
and 6.1.

* `card_levels`, `invariant_image_acceptedPoints` -- Remark `rem:N`: `N` is the
  number of integers in `[−ωβ, ωα]`, and every one of these levels is the
  invariant of an accepted lattice point, so there are exactly `N` tracks.
* `ptilde_image_level` -- equation `eq:Pr` and Remark `rem:D`: the projected
  values on the level `r` form the arithmetic progression `P_r = {c_r + k D}`
  with common difference `D`.
* `dvd_iff_intCast_eq_c_r` -- equation `eq:residue`: `D` divides `βp̃ + αr` if and
  only if `p̃ ≡ c_r (mod D)`.
* `invariant_add_direction` -- Section 4.1: the invariant `r` is constant along
  each track, since the step `(β, α)` does not change it.
* `c_r_eq_residue_bijection` -- Corollary `cor:inverse`: on the classes modulo
  `D`, the map `r ↦ c_r` is the bijection `residue_bijection` of `Basic.lean`.
* `residue_distribution_levels`, `non_uniform_residue_distribution_levels`,
  `uniform_residue_distribution_levels` -- Lemmas `lem:nonuniform` and
  `lem:uniform`, as statements about the residues `c_r` of an interval `[a, b]`
  of levels instead of the hit counter of `Basic.lean`; the second one is the
  case `D ∤ N`: `0 < s < D`, and both numbers of hits occur.
* `acceptedPoints_zero`, `ptilde_mul_direction`, `gap_omega_zero`,
  `isMultisetPeriodOf_omega_zero` -- Section 2.5 (the case `ω = 0`): the accepted
  lattice points are the multiples `k (β, α)`, their projected values are `k D`,
  all gaps equal `D`, and the period length is `1`.
* `two_le_sq_add_sq`, `levelNumber_omega_zero` -- Section 2.5: `D ≥ 2`, and for
  `ω = 0` we have `N = 1` and `D ∤ N`, so formula `eq:formula` gives `λ = N = 1`.
* `ptilde_acceptedPoints_unbounded` -- Sections 2.4 and 6.1: the projected values
  are unbounded in both directions.
* `exists_zero_gap_iff`, `enumeration_fibre_ordConnected`,
  `ncard_enumeration_fibre`, `ncard_zero_gaps_add_one` -- Section 2.3 (multiset
  convention): a zero gap occurs exactly when two distinct points have the same
  projected value; `k` points with the same value give `k` consecutive entries
  and `k − 1` zero gaps.
* `card_accepted_fibre_of_dvd`, `accepted_fibre_subsingleton_of_lt`,
  `image_ptilde_acceptedPoints_of_ge` -- the multiplicities in the proofs of
  Theorems `thm:degenerate` and `thm:setperiod`: if `D ∣ N`, every integer is a
  projected value with multiplicity `N / D`; if `N < D`, no integer has
  multiplicity greater than one; if `N ≥ D`, every integer is a projected value.
* `boundary_existsUnique`, `boundary_gap` -- Remark `rem:boundary` (the case
  `N = D`): every integer is a projected value with multiplicity `1`, and all
  gaps equal `1`.

## Remark 7.9

Remark `rem:offset` says how the offset `t` of the shifted window of Section 7.2
enters, and which numbers of levels occur.

* `count_hits_unit_shift` -- another first level `r0 + k` translates the
  multiplicity function by `u · k`, so the offset matters only through the
  count `N_t`.
* `IsWindowEnum.exists_shift_of_first_level`,
  `IsWindowSetEnum.exists_shift_of_first_level` -- hence two windows with `N`
  levels and the first levels `r0` and `r0'` have the same enumeration up to a
  translation by an integer `c ≡ u (r0' − r0)` and a shift of the index, in
  both conventions.
* `gap_shifted_eq_of_levelCount_eq`, `set_gap_shifted_eq_of_levelCount_eq` --
  the same for the shifted windows of Section 7.2: if `N_t = N_{t'}`, the gap
  sequences of `C_t` and `C_{t'}` differ only by a shift of the index.
* `ptilde_enumeration_levels_add`, `set_enumeration_levels_add` -- the first
  sentence for the lattice points, in both conventions: the lattice points
  with level in `[a + k, b + k]` have the enumeration of those with level in
  `[a, b]` up to a translation by an integer `c ≡ c_k = m k` modulo `D` and a
  shift of the index.  `ptilde_enumeration_shifted_of_levelCount_eq` and
  `set_enumeration_shifted_of_levelCount_eq` say this for the shifted windows
  with `N_t = N_{t'}`, where `k` is the difference of the first levels.
* `levelCount_eq_or`, `exists_levelCount_eq_floor`,
  `exists_levelCount_eq_floor_add_one`, `exists_levelCount_eq_zero_iff` -- with
  `w = ω(α + β)`, the shifted window contains `⌊w⌋` or `⌊w⌋ + 1` levels, both
  numbers occur as `t` varies, and the window is empty for some `t` exactly
  when `w < 1`.
* `levelNumber_range` -- the count `N` of the unshifted window takes every
  positive integer value except the multiples of `α + β`.
* `exists_levelCount_eq_of_add_dvd` -- the shifted windows realize counts
  that the unshifted window never attains: the positive multiples of `α + β`.
* `floors_jump_iff`, `levelNumber_jump_at_nat`, `levelNumber_jump_le_one` --
  the two floors of `eq:ND` jump simultaneously exactly at the positive
  integers `ω = k`, where `N` jumps from `k(α + β) − 1` to `k(α + β) + 1`; all
  other jumps of `N` have size `1`.
* `sq_add_sq_eq_add_sq_sub`, `gcd_add_mul`, `gcd_add_sq`, `add_dvd_add_sq_iff`,
  `exists_levelNumber_eq_D` -- `D = (α + β)² − 2αβ` and `gcd(α + β, αβ) = 1`
  give `gcd(α + β, D) = gcd(α + β, 2)`, so `α + β` divides `D` only for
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
    exact ⟨z, (mem_acceptedPoints_iff_levels α β hβ ω z).mpr (by rw [hz]; exact hr), hz⟩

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

/-- **Equation `eq:residue`.**  The integrality condition on `x` in equation `eq:solution`
is the congruence `p̃ ≡ c_r (mod D)`: for integers `p` and `r`, `D` divides `βp + αr` if and
only if the residue of `p` modulo `D` is `c_r`. -/
theorem dvd_iff_intCast_eq_c_r (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (p r : ℤ) :
    ((α ^ 2 + β ^ 2 : ℕ) : ℤ) ∣ β * p + α * r ↔ (p : ZMod (α ^ 2 + β ^ 2)) = c_r α β h r := by
  have hb : ((beta_unit α β h : (ZMod (α ^ 2 + β ^ 2))ˣ) : ZMod (α ^ 2 + β ^ 2)) = (β : ℕ) :=
    ZMod.coe_unitOfCoprime β _
  have ha : ((alpha_unit α β h : (ZMod (α ^ 2 + β ^ 2))ˣ) : ZMod (α ^ 2 + β ^ 2)) = (α : ℕ) :=
    ZMod.coe_unitOfCoprime α _
  have hbb : (β : ZMod (α ^ 2 + β ^ 2)) *
      (((beta_unit α β h)⁻¹ : (ZMod (α ^ 2 + β ^ 2))ˣ) : ZMod (α ^ 2 + β ^ 2)) = 1 := by
    rw [← hb, Units.mul_inv]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, c_r_eq_multiplier_mul_r, ha]
  push_cast
  constructor
  · intro h0
    linear_combination
      (((beta_unit α β h)⁻¹ : (ZMod (α ^ 2 + β ^ 2))ˣ) : ZMod (α ^ 2 + β ^ 2)) * h0 -
        (p : ZMod (α ^ 2 + β ^ 2)) * hbb
  · intro hp
    linear_combination (β : ZMod (α ^ 2 + β ^ 2)) * hp -
      (α : ZMod (α ^ 2 + β ^ 2)) * (r : ZMod (α ^ 2 + β ^ 2)) * hbb

/-- **Section 4.1.**  The invariant `r = αx − βy` is constant along each track: the step
`(β, α)` does not change it, `α (x + β) − β (y + α) = αx − βy`. -/
lemma invariant_add_direction (α β : ℕ) (z : ℤ × ℤ) :
    invariant α β (z.1 + β, z.2 + α) = invariant α β z := by
  simp only [invariant]
  ring

/-! ### Corollary `cor:inverse`, Lemmas `lem:nonuniform` and `lem:uniform` in the notation of
the paper -/

/-- **Corollary `cor:inverse` in the notation of the paper.**  The residue `c_r` depends only
on the class of `r` modulo `D`, and on these classes the map `r ↦ c_r` is the bijection
`residue_bijection` of `ℤ/Dℤ` (`Basic.lean`). -/
theorem c_r_eq_residue_bijection (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (r : ℤ) :
    c_r α β h r = residue_bijection α β h (r : ZMod (α ^ 2 + β ^ 2)) := rfl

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
        (b + 1 - a).toNat / (α ^ 2 + β ^ 2)) := by
  have hpos : 0 < (b + 1 - a).toNat % (α ^ 2 + β ^ 2) :=
    Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  have hlt : (b + 1 - a).toNat % (α ^ 2 + β ^ 2) < α ^ 2 + β ^ 2 :=
    Nat.mod_lt _ (NeZero.pos _)
  obtain ⟨h1, h2⟩ := residue_distribution_levels α β h a b
  refine ⟨hpos, hlt, ?_, ?_⟩
  · -- there are `s > 0` classes with `q + 1` hits
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [h1]; exact hpos)
    exact ⟨c, (Finset.mem_filter.mp hc).2⟩
  · -- there are `D − s > 0` classes with `q` hits
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [h2]; exact Nat.sub_pos_of_lt hlt)
    exact ⟨c, (Finset.mem_filter.mp hc).2⟩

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

/-- **Section 2.5.**  `p̃ (k (β, α)) = k (α² + β²)`. -/
lemma ptilde_mul_direction (α β : ℕ) (k : ℤ) :
    ptilde α β (k * (β : ℤ), k * (α : ℤ)) = k * ((α ^ 2 + β ^ 2 : ℕ) : ℤ) := by
  simp only [ptilde]
  push_cast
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
  have hN : (⌊(0 : ℝ) * α⌋ + ⌊(0 : ℝ) * β⌋ + 1).toNat = 1 := by
    rw [zero_mul, zero_mul, Int.floor_zero]; decide
  rw [hN]
  split_ifs with hD
  · rw [Nat.dvd_one.mp hD, Nat.div_one]
  · rfl

/-- **Section 2.5.**  `D = α² + β² ≥ 2` for positive `α` and `β`. -/
lemma two_le_sq_add_sq (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) : 2 ≤ α ^ 2 + β ^ 2 := by
  have h1 := pow_pos hα 2
  have h2 := pow_pos hβ 2
  omega

/-- **Section 2.5.**  For `ω = 0`: `N = 0 + 0 + 1 = 1` and `D = α² + β² ≥ 2`, so `D ∤ N`,
and the right-hand side of formula `eq:formula` is `N = 1`. -/
theorem levelNumber_omega_zero (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) :
    (⌊(0 : ℝ) * α⌋ + ⌊(0 : ℝ) * β⌋ + 1).toNat = 1 ∧ 2 ≤ α ^ 2 + β ^ 2 ∧
      ¬ (α ^ 2 + β ^ 2) ∣ (⌊(0 : ℝ) * α⌋ + ⌊(0 : ℝ) * β⌋ + 1).toNat ∧
      multisetPeriod α β 0 = 1 := by
  have hN : (⌊(0 : ℝ) * α⌋ + ⌊(0 : ℝ) * β⌋ + 1).toNat = 1 := by
    rw [zero_mul, zero_mul, Int.floor_zero]
    rfl
  have hD := two_le_sq_add_sq α β hα hβ
  have hnd : ¬ (α ^ 2 + β ^ 2) ∣ (⌊(0 : ℝ) * α⌋ + ⌊(0 : ℝ) * β⌋ + 1).toNat := by
    rw [hN, Nat.dvd_one]
    omega
  exact ⟨hN, hD, hnd, by rw [multisetPeriod, if_neg hnd, hN]⟩

/-! ### Sections 2.3, 2.4 and 6.1: the multiset convention, unboundedness -/

/-- The multiples `k (β, α)` of the direction vector are accepted for every `ω ≥ 0`. -/
private lemma mul_direction_mem_acceptedPoints (α β : ℕ) (hβ : 0 < β) (ω : ℝ) (hω : 0 ≤ ω)
    (k : ℤ) : (k * (β : ℤ), k * (α : ℤ)) ∈ acceptedPoints α β ω := by
  have h0 : invariant α β (k * (β : ℤ), k * (α : ℤ)) = 0 := by
    simp only [invariant]
    ring
  have h1 : 0 ≤ ⌊ω * α⌋ := Int.floor_nonneg.mpr (mul_nonneg hω (Nat.cast_nonneg α))
  have h2 : 0 ≤ ⌊ω * β⌋ := Int.floor_nonneg.mpr (mul_nonneg hω (Nat.cast_nonneg β))
  rw [mem_acceptedPoints_iff_levels α β hβ, h0, Finset.mem_Icc]
  omega

/-- **Sections 2.4 and 6.1.**  The projected values of the accepted lattice points are
unbounded in both directions: for every integer `M` some accepted lattice point has `p̃ > M`
and some has `p̃ < M`.  The multiset and the set of the projected values have the same
values, so this holds in both conventions. -/
theorem ptilde_acceptedPoints_unbounded (α β : ℕ) (hβ : 0 < β) (ω : ℝ) (hω : 0 ≤ ω) (M : ℤ) :
    (∃ z ∈ acceptedPoints α β ω, M < ptilde α β z) ∧
      (∃ z ∈ acceptedPoints α β ω, ptilde α β z < M) := by
  have hD : (1 : ℤ) ≤ ((α ^ 2 + β ^ 2 : ℕ) : ℤ) := by
    have h := pow_pos hβ 2
    omega
  have hM1 := le_abs_self M
  have hM2 := neg_abs_le M
  refine ⟨⟨_, mul_direction_mem_acceptedPoints α β hβ ω hω (|M| + 1), ?_⟩,
    ⟨_, mul_direction_mem_acceptedPoints α β hβ ω hω (-(|M| + 1)), ?_⟩⟩
  · rw [ptilde_mul_direction]
    nlinarith
  · rw [ptilde_mul_direction]
    nlinarith

/-- **Section 2.3 (multiset convention).**  In a nondecreasing enumeration of a set `S` of
lattice points, a zero gap occurs if and only if two distinct points of `S` have the same
projected value. -/
theorem exists_zero_gap_iff (α β : ℕ) (S : Set (ℤ × ℤ)) (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S})
    (he : Monotone (fun i => ptilde α β (e i))) :
    (∃ i, ptilde α β (e (i + 1)) - ptilde α β (e i) = 0) ↔
      ∃ z ∈ S, ∃ w ∈ S, z ≠ w ∧ ptilde α β z = ptilde α β w := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨e i, (e i).2, e (i + 1), (e (i + 1)).2, fun h => ?_, by omega⟩
    have := e.injective (Subtype.ext h)
    omega
  · rintro ⟨z, hz, w, hw, hne, hp⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
    obtain ⟨j, hj⟩ := e.surjective ⟨w, hw⟩
    have hij : i ≠ j := by
      rintro rfl
      exact hne (congrArg Subtype.val (hi.symm.trans hj))
    -- between two indices with the same value the sequence is constant
    have key : ∀ a b : ℤ, a < b → ptilde α β (e a) = ptilde α β (e b) →
        ptilde α β (e (a + 1)) - ptilde α β (e a) = 0 := by
      intro a b hab hpab
      have h1 : ptilde α β (e a) ≤ ptilde α β (e (a + 1)) := he (by omega)
      have h2 : ptilde α β (e (a + 1)) ≤ ptilde α β (e b) := he (by omega)
      omega
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, key i j h (by rw [hi, hj]; exact hp)⟩
    · exact ⟨j, key j i h (by rw [hi, hj]; exact hp.symm)⟩

/-- **Section 2.3 (multiset convention).**  In a nondecreasing enumeration of a set `S` of
lattice points the entries with a given projected value `p` are consecutive. -/
theorem enumeration_fibre_ordConnected (α β : ℕ) (S : Set (ℤ × ℤ))
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) (he : Monotone (fun i => ptilde α β (e i))) (p : ℤ) :
    {i : ℤ | ptilde α β (e i) = p}.OrdConnected := by
  refine ⟨fun i hi k hk j hj => ?_⟩
  have h1 : ptilde α β (e i) ≤ ptilde α β (e j) := he hj.1
  have h2 : ptilde α β (e j) ≤ ptilde α β (e k) := he hj.2
  rw [Set.mem_setOf_eq] at hi hk ⊢
  omega

/-- **Section 2.3 (multiset convention).**  If `k` points of `S` have the projected value
`p`, an enumeration of `S` has exactly `k` entries with this value. -/
theorem ncard_enumeration_fibre (α β : ℕ) (S : Set (ℤ × ℤ)) (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S})
    (p : ℤ) :
    {i : ℤ | ptilde α β (e i) = p}.ncard = {z : ℤ × ℤ | z ∈ S ∧ ptilde α β z = p}.ncard := by
  have hinj : Function.Injective (fun i : ℤ => ((e i : {z : ℤ × ℤ // z ∈ S}) : ℤ × ℤ)) :=
    Subtype.val_injective.comp e.injective
  have himage : (fun i : ℤ => ((e i : {z : ℤ × ℤ // z ∈ S}) : ℤ × ℤ)) ''
      {i : ℤ | ptilde α β (e i) = p} = {z : ℤ × ℤ | z ∈ S ∧ ptilde α β z = p} := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(e i).2, hi⟩
    · rintro ⟨hz, hp⟩
      refine ⟨e.symm ⟨z, hz⟩, ?_, ?_⟩
      · rw [Set.mem_setOf_eq, Equiv.apply_symm_apply]
        exact hp
      · exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
  rw [← himage, Set.ncard_image_of_injective _ hinj]

/-- **Section 2.3 (multiset convention).**  If `k ≥ 1` points of `S` have the projected
value `p`, a nondecreasing enumeration of `S` has exactly `k − 1` zero gaps between entries
with this value. -/
theorem ncard_zero_gaps_add_one (α β : ℕ) (S : Set (ℤ × ℤ)) (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S})
    (he : Monotone (fun i => ptilde α β (e i))) (p : ℤ)
    (hfin : {z : ℤ × ℤ | z ∈ S ∧ ptilde α β z = p}.Finite)
    (hne : ∃ z ∈ S, ptilde α β z = p) :
    {i : ℤ | ptilde α β (e i) = p ∧ ptilde α β (e (i + 1)) = p}.ncard + 1 =
      {z : ℤ × ℤ | z ∈ S ∧ ptilde α β z = p}.ncard := by
  -- the set `I` of the indices with value `p` is finite and not empty
  have hI : {i : ℤ | ptilde α β (e i) = p}.Finite := by
    refine Set.finite_of_ncard_pos ?_
    rw [ncard_enumeration_fibre]
    obtain ⟨z, hz, hp⟩ := hne
    exact (Set.ncard_pos hfin).mpr ⟨z, hz, hp⟩
  obtain ⟨z, hz, hp⟩ := hne
  have hIne : {i : ℤ | ptilde α β (e i) = p}.Nonempty :=
    ⟨e.symm ⟨z, hz⟩, by rw [Set.mem_setOf_eq, Equiv.apply_symm_apply]; exact hp⟩
  -- its largest element `m` is the only index of `I` not followed by a zero gap
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ id hI hIne
  have hZ : {i : ℤ | ptilde α β (e i) = p ∧ ptilde α β (e (i + 1)) = p} =
      {i : ℤ | ptilde α β (e i) = p} \ {m} := by
    ext i
    simp only [Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have := hmax (i + 1) h2
      simp only [id] at this
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      have hle := hmax i h1
      simp only [id] at hle
      have h3 : ptilde α β (e i) ≤ ptilde α β (e (i + 1)) := he (by omega)
      have h4 : ptilde α β (e (i + 1)) ≤ ptilde α β (e m) := he (by omega)
      rw [Set.mem_setOf_eq] at hm
      exact ⟨h1, by omega⟩
  rw [hZ, Set.ncard_diff_singleton_add_one hm hI, ncard_enumeration_fibre]

/-! ### Proofs of Theorems `thm:degenerate` and `thm:setperiod`: multiplicities -/

/-- **Proof of Theorem `thm:degenerate`** ("every integer `p̃` is achieved with multiplicity
`N / D`").  If `D ∣ N`, the number of accepted lattice points with the projected value `p` is
`N / D`, for every integer `p`.  The set of these points is finite (`accepted_fibre_finite` of
`Strip.lean`), so `Nat.card` counts them. -/
theorem card_accepted_fibre_of_dvd (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hdvd : (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) (p : ℤ) :
    Nat.card {z : ℤ × ℤ // z ∈ acceptedPoints α β ω ∧ ptilde α β z = p} =
      (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat / (α ^ 2 + β ^ 2) := by
  haveI := neZero_sq_add_sq α β h
  rw [card_accepted_fibre α β h hβ ω p, uniform_residue_distribution_unit _ _ _ _ hdvd]

/-- **Proof of Theorem `thm:setperiod`, case `N < D`** ("no integer occurs with multiplicity
greater than one").  If `N < D`, at most one accepted lattice point has the projected value
`p`, for every integer `p`. -/
theorem accepted_fibre_subsingleton_of_lt (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2) (p : ℤ) :
    {z : ℤ × ℤ | z ∈ acceptedPoints α β ω ∧ ptilde α β z = p}.Subsingleton := by
  haveI := neZero_sq_add_sq α β h
  haveI := (accepted_fibre_finite α β h hβ ω p).to_subtype
  have hcard : Nat.card {z : ℤ × ℤ // z ∈ acceptedPoints α β ω ∧ ptilde α β z = p} ≤ 1 := by
    rw [card_accepted_fibre α β h hβ ω p]
    exact count_hits_unit_le_one _ _ _ _ hND _
  exact (Set.subsingleton_coe _).mp (Finite.card_le_one_iff_subsingleton.mp hcard)

/-- **Proof of Theorem `thm:setperiod`, case `N ≥ D`** ("every integer is a projected
value").  If `N ≥ D`, the set of the projected values of the accepted lattice points is all of
`ℤ`. -/
theorem image_ptilde_acceptedPoints_of_ge (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hDN : α ^ 2 + β ^ 2 ≤ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) :
    ptilde α β '' acceptedPoints α β ω = Set.univ := by
  haveI := neZero_sq_add_sq α β h
  rw [image_ptilde_acceptedPoints α β h hβ ω]
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
  exact one_le_count_hits_unit _ _ _ _ hDN _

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

/-- `count_hits_unit_shift` for two arbitrary first levels `r0` and `r0'`: the multiplicity
functions of the two windows are translates of each other, by `u · (r0' − r0)`. -/
private lemma count_hits_unit_first_level (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 r0' N : ℕ)
    (x : ZMod D) :
    count_hits_unit D u r0' N (x + (u : ZMod D) * ((r0' : ZMod D) - (r0 : ZMod D))) =
      count_hits_unit D u r0 N x := by
  unfold count_hits_unit
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro _
  constructor <;> intro hx <;> linear_combination hx

/-- The same translation for an integer `p` and an integer `c` in the residue class
`u · (r0' − r0)`: the window with first level `r0'` hits `p` as often as the window with
first level `r0` hits `p − c`. -/
private lemma count_hits_unit_intCast_sub (D : ℕ) [NeZero D] (u : (ZMod D)ˣ) (r0 r0' N : ℕ)
    {c : ℤ} (hc : (c : ZMod D) = (u : ZMod D) * ((r0' : ZMod D) - (r0 : ZMod D))) (p : ℤ) :
    count_hits_unit D u r0' N (p : ZMod D) =
      count_hits_unit D u r0 N ((p - c : ℤ) : ZMod D) := by
  rw [← count_hits_unit_first_level D u r0 r0' N ((p - c : ℤ) : ZMod D), ← hc, ← Int.cast_add,
    sub_add_cancel]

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
      ∀ i : ℤ, s' i = s (i + j) + c := by
  -- an integer `c` in the residue class `u (r0' − r0)`
  obtain ⟨c, hc⟩ : ∃ c : ℤ, (c : ZMod D) = (u : ZMod D) * ((r0' : ZMod D) - (r0 : ZMod D)) :=
    ⟨_, ZMod.intCast_zmod_cast _⟩
  -- `i ↦ s i + c` enumerates the multiset of the window with first level `r0'`
  have hfibre : ∀ p : ℤ, {i : ℤ | s i + c = p} = {i : ℤ | s i = p - c} := fun p =>
    Set.ext fun i => eq_sub_iff_add_eq.symm
  have hmono : Monotone (fun i => s i + c) := fun a b hab => add_le_add_left (hs.mono hab) c
  obtain ⟨j, hj⟩ := exists_shift_of_monotone hs'.mono hmono hs'.fibre_finite
    (fun p => by rw [hfibre]; exact hs.fibre_finite _)
    (fun p => by
      rw [hfibre, hs'.fibre_ncard, hs.fibre_ncard, count_hits_unit_intCast_sub D u r0 r0' N hc])
  exact ⟨j, c, hc, hj⟩

/-- **Remark `rem:offset`, first sentence, set convention.**  The statement of
`IsWindowEnum.exists_shift_of_first_level` for the increasing enumerations of the projected
sets.  The enumerations exist for `N ≥ 1` (`exists_isWindowSetEnum`). -/
theorem IsWindowSetEnum.exists_shift_of_first_level {D : ℕ} [NeZero D] {u : (ZMod D)ˣ}
    {r0 r0' N : ℕ} {s s' : ℤ → ℤ} (hs : IsWindowSetEnum D u r0 N s)
    (hs' : IsWindowSetEnum D u r0' N s') :
    ∃ j c : ℤ, (c : ZMod D) = (u : ZMod D) * ((r0' : ZMod D) - (r0 : ZMod D)) ∧
      ∀ i : ℤ, s' i = s (i + j) + c := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ, (c : ZMod D) = (u : ZMod D) * ((r0' : ZMod D) - (r0 : ZMod D)) :=
    ⟨_, ZMod.intCast_zmod_cast _⟩
  -- the projected set of the window with first level `r0'` is the range of `i ↦ s i + c`
  have hrange : Set.range s' = Set.range (fun i => s i + c) := by
    ext p
    have hmem : p ∈ Set.range (fun i => s i + c) ↔ p - c ∈ Set.range s :=
      exists_congr fun i => eq_sub_iff_add_eq.symm
    rw [hmem, hs'.range_eq, hs.range_eq, Set.mem_setOf_eq, Set.mem_setOf_eq,
      count_hits_unit_intCast_sub D u r0 r0' N hc]
  have hmono : StrictMono (fun i => s i + c) := fun a b hab =>
    add_lt_add_left (hs.strictMono hab) c
  obtain ⟨j, hj⟩ := exists_shift_of_strictMono hs'.strictMono hmono hrange
  exact ⟨j, c, hc, hj⟩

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
      ptilde α β (e (i + j + 1)) - ptilde α β (e (i + j)) := by
  haveI := neZero_sq_add_sq α β h
  -- both enumerations are enumerations of windows with `N_t = N_{t'}` levels
  have hs := isWindowEnum_of_enumeration α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋ _
    (mem_acceptedPointsShifted_iff_levels α β ω t) e he
  have hs' := isWindowEnum_of_enumeration α β h ⌈t' - ω * β⌉ ⌊t' + ω * α⌋ _
    (mem_acceptedPointsShifted_iff_levels α β ω t') e' he'
  rw [← levelCount_eq α β ω t] at hs
  rw [← levelCount_eq α β ω t', ← hN] at hs'
  obtain ⟨j, c, -, hj⟩ := hs.exists_shift_of_first_level hs'
  refine ⟨j, fun i => ?_⟩
  have h1 : ptilde α β (e' (i + 1)) = ptilde α β (e (i + 1 + j)) + c := hj (i + 1)
  have h0 : ptilde α β (e' i) = ptilde α β (e (i + j)) + c := hj i
  rw [add_right_comm i 1 j] at h1
  omega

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
    ∃ j : ℤ, ∀ i : ℤ, s' (i + 1) - s' i = s (i + j + 1) - s (i + j) := by
  haveI := neZero_sq_add_sq α β h
  have hw := isWindowSetEnum_of_range α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋ _
    (mem_acceptedPointsShifted_iff_levels α β ω t) s hs hrange
  have hw' := isWindowSetEnum_of_range α β h ⌈t' - ω * β⌉ ⌊t' + ω * α⌋ _
    (mem_acceptedPointsShifted_iff_levels α β ω t') s' hs' hrange'
  rw [← levelCount_eq α β ω t] at hw
  rw [← levelCount_eq α β ω t', ← hN] at hw'
  obtain ⟨j, c, -, hj⟩ := hw.exists_shift_of_first_level hw'
  refine ⟨j, fun i => ?_⟩
  have h1 := hj (i + 1)
  have h0 := hj i
  rw [add_right_comm i 1 j] at h1
  omega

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
      ∀ i : ℤ, ptilde α β (e' i) = ptilde α β (e (i + j)) + c := by
  have hs := isWindowEnum_of_enumeration α β h a b S hS e he
  have hs' := isWindowEnum_of_enumeration α β h (a + k) (b + k) S' hS' e' he'
  -- both windows have `b + 1 − a` levels
  have hlen : b + k + 1 - (a + k) = b + 1 - a := by ring
  rw [hlen] at hs'
  obtain ⟨j, c, hc, hj⟩ := hs.exists_shift_of_first_level hs'
  -- the first levels differ by `k`
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Int.cast_add, add_sub_cancel_left] at hc
  exact ⟨j, c, hc, hj⟩

/-- **Remark `rem:offset`, first sentence, for the lattice points, set convention.**  The
statement of `ptilde_enumeration_levels_add` for the increasing enumerations of the projected
sets.  The enumerations exist for `a ≤ b` (`exists_levels_set_enumeration`). -/
theorem set_enumeration_levels_add (α β : ℕ) (h : Nat.Coprime α β) [NeZero (α ^ 2 + β ^ 2)]
    (a b k : ℤ) (S S' : Set (ℤ × ℤ))
    (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)
    (hS' : ∀ z, z ∈ S' ↔ invariant α β z ∈ Finset.Icc (a + k) (b + k))
    (s : ℤ → ℤ) (hs : StrictMono s) (hrange : Set.range s = ptilde α β '' S)
    (s' : ℤ → ℤ) (hs' : StrictMono s') (hrange' : Set.range s' = ptilde α β '' S') :
    ∃ j c : ℤ, (c : ZMod (α ^ 2 + β ^ 2)) = c_r α β h k ∧ ∀ i : ℤ, s' i = s (i + j) + c := by
  have hw := isWindowSetEnum_of_range α β h a b S hS s hs hrange
  have hw' := isWindowSetEnum_of_range α β h (a + k) (b + k) S' hS' s' hs' hrange'
  have hlen : b + k + 1 - (a + k) = b + 1 - a := by ring
  rw [hlen] at hw'
  obtain ⟨j, c, hc, hj⟩ := hw.exists_shift_of_first_level hw'
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Int.cast_add, add_sub_cancel_left] at hc
  exact ⟨j, c, hc, hj⟩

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
      ∀ i : ℤ, ptilde α β (e' i) = ptilde α β (e (i + j)) + c := by
  -- both enumerations are enumerations of windows with `N_t = N_{t'}` levels
  have hs := isWindowEnum_of_enumeration α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋ _
    (mem_acceptedPointsShifted_iff_levels α β ω t) e he
  have hs' := isWindowEnum_of_enumeration α β h ⌈t' - ω * β⌉ ⌊t' + ω * α⌋ _
    (mem_acceptedPointsShifted_iff_levels α β ω t') e' he'
  rw [← levelCount_eq α β ω t] at hs
  rw [← levelCount_eq α β ω t', ← hN] at hs'
  obtain ⟨j, c, hc, hj⟩ := hs.exists_shift_of_first_level hs'
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← Int.cast_sub] at hc
  exact ⟨j, c, hc, hj⟩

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
      ∀ i : ℤ, s' i = s (i + j) + c := by
  have hw := isWindowSetEnum_of_range α β h ⌈t - ω * β⌉ ⌊t + ω * α⌋ _
    (mem_acceptedPointsShifted_iff_levels α β ω t) s hs hrange
  have hw' := isWindowSetEnum_of_range α β h ⌈t' - ω * β⌉ ⌊t' + ω * α⌋ _
    (mem_acceptedPointsShifted_iff_levels α β ω t') s' hs' hrange'
  rw [← levelCount_eq α β ω t] at hw
  rw [← levelCount_eq α β ω t', ← hN] at hw'
  obtain ⟨j, c, hc, hj⟩ := hw.exists_shift_of_first_level hw'
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← Int.cast_sub] at hc
  exact ⟨j, c, hc, hj⟩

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

The paper lets `ω` grow and watches the two floors of `eq:ND` jump.  In the proof of
`levelNumber_range`, `ω` runs through the multiples `c / (αβ)`, at which
`N − 1 = ⌊c / β⌋ + ⌊c / α⌋`.  The paper's sentences about the jumps are stated after it
(`floors_jump_iff`, `levelNumber_jump_at_nat`, `levelNumber_jump_le_one`). -/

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

/-- **Remark `rem:offset`: "The shifted windows also realize counts that the unshifted
window never attains."**  These counts are the positive multiples of `α + β`: each of them
is the number `N_t` of levels of a shifted window, and none of them is the number `N` of
levels of an unshifted window (`levelNumber_range`). -/
theorem exists_levelCount_eq_of_add_dvd (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) (n : ℕ)
    (hn : 0 < n) (hdvd : (α + β) ∣ n) :
    (∃ ω t : ℝ, 0 ≤ ω ∧ 1 ≤ levelCount α β ω t ∧ (levelCount α β ω t).toNat = n) ∧
      ¬ ∃ ω : ℝ, 0 ≤ ω ∧ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat = n := by
  constructor
  · -- `ω = k` for `n = (α + β) k`: a window of length `w = n`, placed so that it contains
    -- `⌊w⌋ = n` levels
    obtain ⟨k, rfl⟩ := hdvd
    obtain ⟨t, ht⟩ := exists_levelCount_eq_floor α β (k : ℝ)
    have hfloor : ⌊(k : ℝ) * ((α : ℝ) + β)⌋ = (((α + β) * k : ℕ) : ℤ) := by
      rw [← Int.floor_natCast (R := ℝ)]
      push_cast
      ring_nf
    rw [hfloor] at ht
    refine ⟨k, t, Nat.cast_nonneg k, ?_, ?_⟩
    · rw [ht]
      exact_mod_cast hn
    · rw [ht, Int.toNat_natCast]
  · rintro ⟨ω, hω, rfl⟩
    exact not_add_dvd_levelNumber α β hα hβ ω hω hdvd

/-! ### Remark `rem:offset`: the jumps of `N`

"Since `gcd(α, β) = 1`, the two floors in `eq:ND` jump simultaneously exactly at the positive
integers `ω = k`, where `N` jumps from `k(α + β) − 1` to `k(α + β) + 1`; all other jumps
have size `1`."  The functions `ω ↦ ⌊ωα⌋`, `ω ↦ ⌊ωβ⌋` and `N` are nondecreasing step
functions that are continuous from the right.  Such a function jumps at `ω` if its value at
`ω` exceeds its values at all `ω' < ω`; the size of the jump is the difference between the
value at `ω` and the value immediately to the left of `ω`, that is, on some interval
`(ω − δ, ω)`. -/

/-- The floor `ω ↦ ⌊ω a⌋` jumps at `ω` if and only if `ω a` is an integer. -/
private lemma floor_jump_iff (a : ℕ) (ha : 0 < a) (ω : ℝ) :
    (∀ ω' : ℝ, ω' < ω → ⌊ω' * a⌋ < ⌊ω * a⌋) ↔ ((⌊ω * a⌋ : ℤ) : ℝ) = ω * a := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  constructor
  · -- otherwise the floor has the same value at `ω' = ⌊ω a⌋ / a < ω`
    intro hjump
    by_contra hne
    have hlt : ((⌊ω * a⌋ : ℤ) : ℝ) < ω * a := lt_of_le_of_ne (Int.floor_le _) hne
    have hlt' := hjump (((⌊ω * a⌋ : ℤ) : ℝ) / a) ((div_lt_iff₀ ha').mpr hlt)
    rw [div_mul_cancel₀ _ ha'.ne', Int.floor_intCast] at hlt'
    exact lt_irrefl _ hlt'
  · intro hint ω' hω'
    rw [Int.floor_lt, hint]
    exact mul_lt_mul_of_pos_right hω' ha'

/-- For coprime `α` and `β` and `ω > 0`, both `ω α` and `ω β` are integers if and only if
`ω` is a positive integer. -/
private lemma floors_intCast_iff (α β : ℕ) (h : Nat.Coprime α β) (ω : ℝ) (hω : 0 < ω) :
    (((⌊ω * α⌋ : ℤ) : ℝ) = ω * α ∧ ((⌊ω * β⌋ : ℤ) : ℝ) = ω * β) ↔
      ∃ k : ℕ, 0 < k ∧ ω = k := by
  constructor
  · -- Bézout: `x α + y β = 1`, so `ω = x (ω α) + y (ω β)` is an integer
    rintro ⟨hA, hB⟩
    obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.mpr h
    have hxy' : (x : ℝ) * α + (y : ℝ) * β = 1 := by exact_mod_cast hxy
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, ω = n :=
      ⟨x * ⌊ω * α⌋ + y * ⌊ω * β⌋, by push_cast; rw [hA, hB]; linear_combination (-ω) * hxy'⟩
    have hn : 0 < n := by exact_mod_cast hω
    exact ⟨n.toNat, by omega, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le]⟩
  · rintro ⟨k, -, rfl⟩
    constructor <;> rw [← Nat.cast_mul, Int.floor_natCast, Int.cast_natCast]

/-- **Remark `rem:offset`: "Since `gcd(α, β) = 1`, the two floors in `eq:ND` jump
simultaneously exactly at the positive integers `ω = k`."**  Here a floor jumps at `ω` if
its value at `ω` exceeds its value at every `ω' < ω`. -/
theorem floors_jump_iff (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β) (ω : ℝ)
    (hω : 0 < ω) :
    ((∀ ω' : ℝ, ω' < ω → ⌊ω' * α⌋ < ⌊ω * α⌋) ∧ (∀ ω' : ℝ, ω' < ω → ⌊ω' * β⌋ < ⌊ω * β⌋)) ↔
      ∃ k : ℕ, 0 < k ∧ ω = k := by
  rw [floor_jump_iff α hα, floor_jump_iff β hβ]
  exact floors_intCast_iff α β h ω hω

/-- Immediately to the left of `ω` the floor `ω' ↦ ⌊ω' a⌋` has the value `⌈ω a⌉ − 1`. -/
private lemma exists_floor_left (a : ℕ) (ha : 0 < a) (ω : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ω' : ℝ, ω - δ < ω' → ω' < ω → ⌊ω' * a⌋ = ⌈ω * a⌉ - 1 := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hceil := Int.ceil_lt_add_one (ω * a)
  have hle := Int.le_ceil (ω * a)
  refine ⟨(ω * a - (⌈ω * a⌉ - 1)) / a, div_pos (by linarith) ha', fun ω' hlo hhi => ?_⟩
  have h1 := mul_lt_mul_of_pos_right hlo ha'
  rw [sub_mul, div_mul_cancel₀ _ ha'.ne'] at h1
  have h2 := mul_lt_mul_of_pos_right hhi ha'
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- Immediately to the left of `ω` the two floors of `eq:ND` have the values `⌈ω α⌉ − 1` and
`⌈ω β⌉ − 1`. -/
private lemma exists_floors_left (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) (ω : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ω' : ℝ, ω - δ < ω' → ω' < ω →
      ⌊ω' * α⌋ = ⌈ω * α⌉ - 1 ∧ ⌊ω' * β⌋ = ⌈ω * β⌉ - 1 := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_floor_left α hα ω
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_floor_left β hβ ω
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ω' hlo hhi => ⟨h₁ ω' ?_ hhi, h₂ ω' ?_ hhi⟩⟩
  · have := min_le_left δ₁ δ₂
    linarith
  · have := min_le_right δ₁ δ₂
    linarith

/-- **Remark `rem:offset`: "… at the positive integers `ω = k`, where `N` jumps from
`k(α + β) − 1` to `k(α + β) + 1`".**  At `ω = k` the number `N = ⌊ωα⌋ + ⌊ωβ⌋ + 1` is
`k(α + β) + 1`, and immediately to the left of `k` it is `k(α + β) − 1`.  (For `k = 0` the
second part is about `ω < 0`, outside the range `ω ≥ 0` of the paper.) -/
theorem levelNumber_jump_at_nat (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    ⌊(k : ℝ) * α⌋ + ⌊(k : ℝ) * β⌋ + 1 = (k : ℤ) * ((α : ℤ) + β) + 1 ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ω : ℝ, (k : ℝ) - δ < ω → ω < k →
        ⌊ω * α⌋ + ⌊ω * β⌋ + 1 = (k : ℤ) * ((α : ℤ) + β) - 1 := by
  have hfα : ⌊(k : ℝ) * α⌋ = (k : ℤ) * α := by
    rw [← Nat.cast_mul, Int.floor_natCast, Nat.cast_mul]
  have hfβ : ⌊(k : ℝ) * β⌋ = (k : ℤ) * β := by
    rw [← Nat.cast_mul, Int.floor_natCast, Nat.cast_mul]
  have hcα : ⌈(k : ℝ) * α⌉ = (k : ℤ) * α := by
    rw [← Nat.cast_mul, Int.ceil_natCast, Nat.cast_mul]
  have hcβ : ⌈(k : ℝ) * β⌉ = (k : ℤ) * β := by
    rw [← Nat.cast_mul, Int.ceil_natCast, Nat.cast_mul]
  obtain ⟨δ, hδ, hleft⟩ := exists_floors_left α β hα hβ k
  refine ⟨by rw [hfα, hfβ]; ring, δ, hδ, fun ω hlo hhi => ?_⟩
  obtain ⟨h1, h2⟩ := hleft ω hlo hhi
  rw [h1, h2, hcα, hcβ]
  ring

/-- **Remark `rem:offset`: "all other jumps have size `1`".**  If `ω > 0` is not a positive
integer, the number `N = ⌊ωα⌋ + ⌊ωβ⌋ + 1` at `ω` is its value immediately to the left of
`ω` (no jump) or exceeds it by `1` (a jump of size `1`). -/
theorem levelNumber_jump_le_one (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β)
    (ω : ℝ) (hω : 0 < ω) (hne : ¬ ∃ k : ℕ, 0 < k ∧ ω = k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ω' : ℝ, ω - δ < ω' → ω' < ω →
      (⌊ω * α⌋ + ⌊ω * β⌋ + 1 = ⌊ω' * α⌋ + ⌊ω' * β⌋ + 1 ∨
        ⌊ω * α⌋ + ⌊ω * β⌋ + 1 = ⌊ω' * α⌋ + ⌊ω' * β⌋ + 1 + 1) := by
  -- a floor does not jump at `ω` if `⌈ω a⌉ = ⌊ω a⌋ + 1`, and not both floors jump
  have hint : ∀ x : ℝ, ⌈x⌉ = ⌊x⌋ → ((⌊x⌋ : ℤ) : ℝ) = x := fun x hx =>
    le_antisymm (Int.floor_le x) (by rw [← hx]; exact Int.le_ceil x)
  have hnot : ¬ (⌈ω * α⌉ = ⌊ω * α⌋ ∧ ⌈ω * β⌉ = ⌊ω * β⌋) := fun hboth =>
    hne ((floors_intCast_iff α β h ω hω).mp ⟨hint _ hboth.1, hint _ hboth.2⟩)
  have hα1 := Int.floor_le_ceil (ω * α)
  have hα2 := Int.ceil_le_floor_add_one (ω * α)
  have hβ1 := Int.floor_le_ceil (ω * β)
  have hβ2 := Int.ceil_le_floor_add_one (ω * β)
  obtain ⟨δ, hδ, hleft⟩ := exists_floors_left α β hα hβ ω
  refine ⟨δ, hδ, fun ω' hlo hhi => ?_⟩
  obtain ⟨h1, h2⟩ := hleft ω' hlo hhi
  omega

/-! ### Remark `rem:offset`: `gcd(α + β, D)` and the slope `1` -/

/-- Remark `rem:offset`: `D = (α + β)² − 2αβ`. -/
theorem sq_add_sq_eq_add_sq_sub (α β : ℕ) : α ^ 2 + β ^ 2 = (α + β) ^ 2 - 2 * (α * β) := by
  have hsq : (α + β) ^ 2 = α ^ 2 + β ^ 2 + 2 * (α * β) := by ring
  omega

/-- Remark `rem:offset`: `gcd(α + β, αβ) = 1`. -/
theorem gcd_add_mul (α β : ℕ) (h : Nat.Coprime α β) : Nat.gcd (α + β) (α * β) = 1 :=
  Nat.Coprime.mul_right (Nat.coprime_self_add_left.mpr h.symm)
    (Nat.coprime_add_self_left.mpr h)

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
  have hcop : Nat.Coprime (α * β) (α + β) := Nat.Coprime.symm (gcd_add_mul α β h)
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
    ¬ (1 ^ 2 + 1 ^ 2) ∣ (⌊ω * ((1 : ℕ) : ℝ)⌋ + ⌊ω * ((1 : ℕ) : ℝ)⌋ + 1).toNat :=
  -- `N = 2⌊ω⌋ + 1` is odd and `D = 2`
  (levelNumber_slope_one ω hω).2.1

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
