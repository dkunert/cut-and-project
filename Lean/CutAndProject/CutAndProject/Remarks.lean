import CutAndProject.Shifted
import CutAndProject.Corollaries

/-!
# Remarks of the paper

The paper accompanies its theorems with remarks that interpret the quantities
`N = ⌊ωα⌋ + ⌊ωβ⌋ + 1` and `D = α² + β²` and settle the boundary cases.  This
file states them for the strip itself, in the notation of the paper: levels
`r`, residues `c_r`, accepted lattice points.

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
  rw [show (((0 : ℤ) + 1 - 0).toNat : ℤ) = 1 from rfl] at hN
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
    (mem_acceptedPoints_iff_levels α β hβ ω) (by rw [hN]) e he
  rw [hN, Nat.div_self (NeZero.pos _)] at hk
  rw [hk, hk, Nat.cast_one, Int.ediv_one, Int.ediv_one]
  ring

end Remarks

end CutAndProject
