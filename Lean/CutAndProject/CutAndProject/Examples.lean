import CutAndProject.GapValues
import CutAndProject.Remarks

/-!
# The worked examples of the paper

Every example of the paper is evaluated here on the numbers that the paper
prints.  The statements use the definitions of the other files
(`acceptedPoints`, `acceptedPointsShifted`, `levelCount`, `mRep`, `c_r`,
`FareyConsecutive`, `fareyGamma`, `gapBlock`, …), so each of them checks that
the Lean definition is the object of the paper.

* Examples `ex:degenerate` and `ex:degenerate2` (Section 5):
  `example_degenerate`, `example_degenerate_gaps`, `example_degenerate2`.
* Examples `ex:set_lt`, `ex:set_eq` and `ex:set_gt` (Section 6):
  `example_set_lt_levelNumber`, `example_set_eq_levelNumber`,
  `example_set_gt_levelNumber` (the three cases `N < D`, `N = D`, `N > D`),
  `example_set_lt`, `example_set_eq`, `example_set_gt`, `example_set_gt_values`,
  `example_set_gt_set_gaps`, `example_set_gt_m`, `example_set_gt_heavy`,
  `example_set_gt_light`, `example_set_gt_preimages`, `example_set_gt_block`.
* Example `ex:offset` (Section 7.2): `example_offset_levelCount`,
  `example_offset_m`, `example_offset_residues`, `example_offset_values`,
  `example_offset_periods`, `example_offset_gaps`.
* Example `ex:gapvalues` (Section 7.3): `example_gapvalues_m`,
  `example_gapvalues_farey`, `example_gapvalues_gammas`,
  `example_gapvalues_block`, `example_gapvalues_residues`,
  `example_gapvalues_order`.

The periods come from the theorems of `Corollaries.lean` and `Shifted.lean`,
the gap blocks from Corollary `cor:gapvalues` (`GapValues.lean`).  The finite
facts about residues are decided in `ZMod D`, after `c_r` is written as the
multiplication by the number `m` (`c_r_eq_mRep_mul` of `GapValues.lean`).
-/

namespace CutAndProject

namespace Examples

/-- The strip is the set of lattice points with level in `[−a, b]`, once the two floors
`a = ⌊ωβ⌋` and `b = ⌊ωα⌋` are known. -/
private lemma mem_acceptedPoints_iff_Icc {α β : ℕ} (hβ : 0 < β) {ω : ℝ} {a b : ℤ}
    (ha : ⌊ω * β⌋ = a) (hb : ⌊ω * α⌋ = b) (z : ℤ × ℤ) :
    z ∈ acceptedPoints α β ω ↔ invariant α β z ∈ Finset.Icc (-a) b := by
  subst ha hb
  exact mem_acceptedPoints_iff_levels α β hβ ω z

/-- The number `N = ⌊ωα⌋ + ⌊ωβ⌋ + 1` of levels, once the two floors are known. -/
private lemma levelNumber_eq {x y : ℝ} {a b : ℤ} {n : ℕ} (ha : ⌊x⌋ = a) (hb : ⌊y⌋ = b)
    (hn : (a + b + 1).toNat = n) : (⌊x⌋ + ⌊y⌋ + 1).toNat = n := by
  rw [ha, hb, hn]

/-- In an increasing enumeration of a set of integers, the successor of `s i` is `s i + d`
if `s i + d` is in the set and no `s i + c` with `0 < c < d` is. -/
private lemma succ_eq_add_of_mem_range {s : ℤ → ℤ} (hs : StrictMono s) {i d : ℤ}
    (hmem : s i + d ∈ Set.range s) (hd : 0 < d)
    (hnot : ∀ c : ℤ, 0 < c → c < d → s i + c ∉ Set.range s) : s (i + 1) = s i + d := by
  obtain ⟨j, hj⟩ := hmem
  have hij : i < j := hs.lt_iff_lt.mp (by rw [hj]; omega)
  have h1 : s (i + 1) ≤ s j := hs.monotone (by omega)
  have h0 : s i < s (i + 1) := hs (by omega)
  by_contra hne
  exact hnot (s (i + 1) - s i) (by omega) (by omega) ⟨i + 1, by ring⟩

/-! ### Examples `ex:degenerate` and `ex:degenerate2` -/

/-- `N = ⌊6⌋ + ⌊3⌋ + 1 = 10` for `(α, β, ω) = (2, 1, 3)`. -/
private lemma levelNumber_degenerate :
    (⌊(3 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat = 10 :=
  levelNumber_eq (a := 6) (b := 3) (by norm_num) (by norm_num) (by decide)

/-- Example `ex:degenerate`: `N = 6 + 3 + 1 = 10`, and `D = 5` divides `N`. -/
theorem example_degenerate_levelNumber :
    (⌊(3 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat = 10 ∧
      (2 ^ 2 + 1 ^ 2) ∣ (⌊(3 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat := by
  rw [levelNumber_degenerate]
  decide

/-- **Example `ex:degenerate`.**  `(α, β, ω) = (2, 1, 3)`: `N = 10`, `D = 5`, `λ = 2`. -/
theorem example_degenerate : IsMultisetPeriodOf 2 1 (acceptedPoints 2 1 3) 2 := by
  rw [isMultisetPeriodOf_iff 2 1 (by decide) one_pos 3 (by norm_num), multisetPeriod,
    levelNumber_degenerate]
  decide

/-- Example `ex:degenerate`: the gap sequence is `(0, 1, 0, 1, …)`. -/
theorem example_degenerate_gaps (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 2 1 3})
    (he : Monotone (fun i => ptilde 2 1 (e i))) :
    ∃ k : ℤ, ∀ i : ℤ,
      ptilde 2 1 (e (i + 1)) - ptilde 2 1 (e i) = if (2 : ℤ) ∣ i + k then 1 else 0 := by
  -- the levels are `−3, …, 6`, and every integer is listed `10 / 5 = 2` times
  have hS : ∀ z, z ∈ acceptedPoints 2 1 3 ↔ invariant 2 1 z ∈ Finset.Icc (-3) 6 :=
    mem_acceptedPoints_iff_Icc one_pos (by norm_num) (by norm_num)
  obtain ⟨k, hk⟩ := ptilde_enumeration_eq_ediv 2 1 (by decide) (-3) 6 _ hS (by decide) e he
  have h2 : (((6 + 1 - -3 : ℤ).toNat / (2 ^ 2 + 1 ^ 2) : ℕ) : ℤ) = 2 := by decide
  rw [h2] at hk
  refine ⟨k + 1, fun i => ?_⟩
  rw [hk, hk]
  split_ifs <;> omega

/-- `N = ⌊15⌋ + ⌊10⌋ + 1 = 26` for `(α, β, ω) = (3, 2, 5)`. -/
private lemma levelNumber_degenerate2 :
    (⌊(5 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(5 : ℝ) * ((2 : ℕ) : ℝ)⌋ + 1).toNat = 26 :=
  levelNumber_eq (a := 15) (b := 10) (by norm_num) (by norm_num) (by decide)

/-- Example `ex:degenerate2`: `N = 15 + 10 + 1 = 26`, and `D = 13` divides `N`. -/
theorem example_degenerate2_levelNumber :
    (⌊(5 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(5 : ℝ) * ((2 : ℕ) : ℝ)⌋ + 1).toNat = 26 ∧
      (3 ^ 2 + 2 ^ 2) ∣ (⌊(5 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(5 : ℝ) * ((2 : ℕ) : ℝ)⌋ + 1).toNat := by
  rw [levelNumber_degenerate2]
  decide

/-- **Example `ex:degenerate2`.**  `(3, 2, 5)`: `N = 26`, `D = 13`, `λ = 2`. -/
theorem example_degenerate2 : IsMultisetPeriodOf 3 2 (acceptedPoints 3 2 5) 2 := by
  rw [isMultisetPeriodOf_iff 3 2 (by decide) two_pos 5 (by norm_num), multisetPeriod,
    levelNumber_degenerate2]
  decide

/-! ### Examples `ex:set_lt`, `ex:set_eq` and `ex:set_gt` -/

/-- `N = ⌊4⌋ + ⌊6⌋ + 1 = 11` for `(α, β, ω) = (2, 3, 2)`. -/
private lemma levelNumber_set_lt :
    (⌊(2 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(2 : ℝ) * ((3 : ℕ) : ℝ)⌋ + 1).toNat = 11 :=
  levelNumber_eq (a := 4) (b := 6) (by norm_num) (by norm_num) (by decide)

/-- Example `ex:set_lt`, the case `N < D`: `N = 4 + 6 + 1 = 11` and `D = 13`. -/
theorem example_set_lt_levelNumber :
    (⌊(2 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(2 : ℝ) * ((3 : ℕ) : ℝ)⌋ + 1).toNat = 11 ∧
      (⌊(2 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(2 : ℝ) * ((3 : ℕ) : ℝ)⌋ + 1).toNat < 2 ^ 2 + 3 ^ 2 := by
  rw [levelNumber_set_lt]
  decide

/-- **Example `ex:set_lt`.**  `(2, 3, 2)`: `N = 11 < D = 13`, both periods are `11`. -/
theorem example_set_lt :
    IsMultisetPeriodOf 2 3 (acceptedPoints 2 3 2) 11 ∧
      IsSetPeriodOf 2 3 (acceptedPoints 2 3 2) 11 := by
  constructor
  · rw [isMultisetPeriodOf_iff 2 3 (by decide) three_pos 2 (by norm_num), multisetPeriod,
      levelNumber_set_lt]
    decide
  · rw [isSetPeriodOf_iff 2 3 (by decide) three_pos 2 (by norm_num), setPeriod,
      levelNumber_set_lt]
    decide

/-- `N = ⌊3⌋ + ⌊3/2⌋ + 1 = 5` for `(α, β, ω) = (2, 1, 3/2)`, the parameters of Examples
`ex:set_eq` and `ex:offset`. -/
private lemma levelNumber_set_eq :
    (⌊(3 / 2 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 / 2 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat = 5 :=
  levelNumber_eq (a := 3) (b := 1) (by rw [Int.floor_eq_iff]; norm_num)
    (by rw [Int.floor_eq_iff]; norm_num) (by decide)

/-- Example `ex:set_eq`, the boundary `N = D`: `N = 3 + 1 + 1 = 5` and `D = 5`. -/
theorem example_set_eq_levelNumber :
    (⌊(3 / 2 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 / 2 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat = 5 ∧
      (⌊(3 / 2 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 / 2 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat =
        2 ^ 2 + 1 ^ 2 := by
  rw [levelNumber_set_eq]
  decide

/-- **Example `ex:set_eq`.**  `(2, 1, 3/2)`: `N = 5 = D`, both periods are `1`. -/
theorem example_set_eq :
    IsMultisetPeriodOf 2 1 (acceptedPoints 2 1 (3 / 2)) 1 ∧
      IsSetPeriodOf 2 1 (acceptedPoints 2 1 (3 / 2)) 1 := by
  constructor
  · rw [isMultisetPeriodOf_iff 2 1 (by decide) one_pos (3 / 2) (by norm_num), multisetPeriod,
      levelNumber_set_eq]
    decide
  · rw [isSetPeriodOf_iff 2 1 (by decide) one_pos (3 / 2) (by norm_num), setPeriod,
      levelNumber_set_eq]
    decide

/-- `N = ⌊12⌋ + ⌊16⌋ + 1 = 29` for `(α, β, ω) = (3, 4, 4)`. -/
private lemma levelNumber_set_gt :
    (⌊(4 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(4 : ℝ) * ((4 : ℕ) : ℝ)⌋ + 1).toNat = 29 :=
  levelNumber_eq (a := 12) (b := 16) (by norm_num) (by norm_num) (by decide)

/-- Example `ex:set_gt`, the case `N > D` with `D ∤ N`: `N = 12 + 16 + 1 = 29` and
`D = 25`. -/
theorem example_set_gt_levelNumber :
    (⌊(4 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(4 : ℝ) * ((4 : ℕ) : ℝ)⌋ + 1).toNat = 29 ∧
      3 ^ 2 + 4 ^ 2 < (⌊(4 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(4 : ℝ) * ((4 : ℕ) : ℝ)⌋ + 1).toNat ∧
      ¬ (3 ^ 2 + 4 ^ 2) ∣ (⌊(4 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(4 : ℝ) * ((4 : ℕ) : ℝ)⌋ + 1).toNat := by
  rw [levelNumber_set_gt]
  decide

/-- **Example `ex:set_gt`.**  `(3, 4, 4)`: `N = 29`, `D = 25`, `λ_multiset = 29`,
`λ_set = 1`. -/
theorem example_set_gt :
    IsMultisetPeriodOf 3 4 (acceptedPoints 3 4 4) 29 ∧
      IsSetPeriodOf 3 4 (acceptedPoints 3 4 4) 1 := by
  constructor
  · rw [isMultisetPeriodOf_iff 3 4 (by decide) four_pos 4 (by norm_num), multisetPeriod,
      levelNumber_set_gt]
    decide
  · rw [isSetPeriodOf_iff 3 4 (by decide) four_pos 4 (by norm_num), setPeriod,
      levelNumber_set_gt]
    decide

/-- Example `ex:set_gt`, set side: every residue class is hit, so the set of projected
values is all of `ℤ`. -/
theorem example_set_gt_values : ptilde 3 4 '' acceptedPoints 3 4 4 = Set.univ := by
  -- the levels are `−16, …, 12`: `N = 29 ≥ D = 25` consecutive levels hit every class
  have hS : ∀ z, z ∈ acceptedPoints 3 4 4 ↔ invariant 3 4 z ∈ Finset.Icc (-16) 12 :=
    mem_acceptedPoints_iff_Icc four_pos (by norm_num) (by norm_num)
  rw [image_ptilde_levels 3 4 (by decide) (-16) 12 _ hS]
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
  exact one_le_count_hits_unit _ _ _ _ (by decide) _

/-- Example `ex:set_gt`, set side: the set-valued gap sequence is constant `1, 1, 1, …`. -/
theorem example_set_gt_set_gaps (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde 3 4 '' acceptedPoints 3 4 4) (i : ℤ) :
    s (i + 1) - s i = 1 :=
  cor_gapvalues_ge_set 3 4 (by decide) four_pos 4 (by rw [levelNumber_set_gt]; decide)
    s hs hrange i

/-- Example `ex:set_gt`: `m = 18`. -/
theorem example_set_gt_m : mRep 3 4 (by decide) = 18 :=
  mRep_eq_of_mul_beta 3 4 _ 18 (by norm_num) (by decide)

/-- Example `ex:set_gt`: the classes hit twice are `{5, 12, 16, 23}`. -/
theorem example_set_gt_heavy (c : ZMod (3 ^ 2 + 4 ^ 2)) :
    ((Finset.Icc (-16 : ℤ) 12).filter (fun r => c_r 3 4 (by decide) r = c)).card = 2 ↔
      c = 5 ∨ c = 12 ∨ c = 16 ∨ c = 23 := by
  simp only [c_r_eq_mRep_mul, example_set_gt_m]
  revert c
  decide

/-- Example `ex:set_gt`: the remaining `21` classes are hit once. -/
theorem example_set_gt_light (c : ZMod (3 ^ 2 + 4 ^ 2)) :
    ((Finset.Icc (-16 : ℤ) 12).filter (fun r => c_r 3 4 (by decide) r = c)).card = 1 ↔
      ¬ (c = 5 ∨ c = 12 ∨ c = 16 ∨ c = 23) := by
  simp only [c_r_eq_mRep_mul, example_set_gt_m]
  revert c
  decide

/-- Example `ex:set_gt`: in the `m`-stepping parametrization the heavy classes are the
cyclic interval `{9, 10, 11, 12}`. -/
theorem example_set_gt_preimages (x : ZMod (3 ^ 2 + 4 ^ 2)) :
    (18 * x = 5 ∨ 18 * x = 12 ∨ 18 * x = 16 ∨ 18 * x = 23) ↔
      x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 := by
  revert x
  decide

/-- Example `ex:set_gt`: every block of `29` gaps has four zeros and `25` ones. -/
theorem example_set_gt_block (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 3 4 4})
    (he : Monotone (fun i => ptilde 3 4 (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde 3 4 (e j)) i 29 =
      Multiset.replicate 25 1 + Multiset.replicate 4 0 := by
  have key := cor_gapvalues_ge_multiset 3 4 (by decide) four_pos 4
    (by rw [levelNumber_set_gt]; decide) e he i
  rw [levelNumber_set_gt] at key
  exact key

/-! ### Example `ex:offset` -/

/-- The lowest level of the window `[−7/4, 11/4]` is `⌈−7/4⌉ = −1`. -/
private lemma ceil_offset : ⌈(-1 / 4 : ℝ) - 3 / 2 * ((1 : ℕ) : ℝ)⌉ = -1 := by
  rw [Int.ceil_eq_iff]; norm_num

/-- The highest level of the window `[−7/4, 11/4]` is `⌊11/4⌋ = 2`. -/
private lemma floor_offset : ⌊(-1 / 4 : ℝ) + 3 / 2 * ((2 : ℕ) : ℝ)⌋ = 2 := by
  rw [Int.floor_eq_iff]; norm_num

/-- The window `[−7/4, 11/4]` contains the levels `−1, 0, 1, 2`. -/
private lemma mem_offset_iff (z : ℤ × ℤ) :
    z ∈ acceptedPointsShifted 2 1 (3 / 2) (-1 / 4) ↔ invariant 2 1 z ∈ Finset.Icc (-1) 2 := by
  rw [mem_acceptedPointsShifted_iff_levels, ceil_offset, floor_offset]

/-- Example `ex:offset`: for `t = 0` the window `[−3/2, 3]` contains the five levels
`−1, …, 3`, and for `t = −1/4` the window `[−7/4, 11/4]` contains only the four levels
`−1, 0, 1, 2`. -/
theorem example_offset_levels (z : ℤ × ℤ) :
    (z ∈ acceptedPoints 2 1 (3 / 2) ↔ invariant 2 1 z ∈ Finset.Icc (-1) 3) ∧
      (z ∈ acceptedPointsShifted 2 1 (3 / 2) (-1 / 4) ↔
        invariant 2 1 z ∈ Finset.Icc (-1) 2) :=
  ⟨mem_acceptedPoints_iff_Icc one_pos (by rw [Int.floor_eq_iff]; norm_num)
    (by rw [Int.floor_eq_iff]; norm_num) z, mem_offset_iff z⟩

/-- **Example `ex:offset`.**  `(2, 1, 3/2)`: `N_0 = 5` and `N_{−1/4} = 4`. -/
theorem example_offset_levelCount :
    levelCount 2 1 (3 / 2) 0 = 5 ∧ levelCount 2 1 (3 / 2) (-1 / 4) = 4 := by
  constructor
  · have h := levelNumber_set_eq
    rw [levelCount_zero]
    omega
  · rw [levelCount, floor_offset, ceil_offset]
    norm_num

/-- Example `ex:offset`: `N_{−1/4} = 4` as a natural number. -/
private lemma levelCount_offset_toNat : (levelCount 2 1 (3 / 2) (-1 / 4)).toNat = 4 := by
  rw [example_offset_levelCount.2]; decide

/-- Example `ex:offset`: `m = 3`. -/
theorem example_offset_m : mRep 2 1 (by decide) = 3 :=
  mRep_eq_of_mul_beta 2 1 _ 3 (by norm_num) (by decide)

/-- Example `ex:offset`: the residues `3 r mod 5` for `r = −1, …, 2`. -/
theorem example_offset_residues :
    (List.range 4).map (fun j : ℕ => (c_r 2 1 (by decide) (-1 + (j : ℤ))).val) =
      [2, 0, 3, 1] := by
  simp only [c_r_eq_mRep_mul, example_offset_m]
  decide

/-- The residues hit by the levels `−1, 0, 1, 2` are all classes except `4`. -/
private lemma offset_hit_iff (x : ZMod (2 ^ 2 + 1 ^ 2)) :
    1 ≤ ((Finset.Icc (-1 : ℤ) 2).filter (fun r => c_r 2 1 (by decide) r = x)).card ↔
      x ≠ 4 := by
  simp only [c_r_eq_mRep_mul, example_offset_m]
  revert x
  decide

/-- Example `ex:offset`: the projected values are the integers not congruent to `4`
modulo `5`. -/
theorem example_offset_values :
    ptilde 2 1 '' acceptedPointsShifted 2 1 (3 / 2) (-1 / 4) =
      {p : ℤ | (p : ZMod 5) ≠ 4} := by
  rw [image_ptilde_levels 2 1 (by decide) (-1) 2 _ mem_offset_iff]
  ext p
  rw [Set.mem_setOf_eq, ← card_filter_Icc_c_r]
  exact offset_hit_iff (p : ZMod (2 ^ 2 + 1 ^ 2))

/-- Example `ex:offset`: both periods equal `N_t = 4`. -/
theorem example_offset_periods :
    IsMultisetPeriodOf 2 1 (acceptedPointsShifted 2 1 (3 / 2) (-1 / 4)) 4 ∧
      IsSetPeriodOf 2 1 (acceptedPointsShifted 2 1 (3 / 2) (-1 / 4)) 4 := by
  have hN := levelCount_offset_toNat
  constructor
  · intro e he
    have key := main_theorem_shifted 2 1 (by decide) (3 / 2) (-1 / 4) e he
    rw [hN] at key
    exact key
  · intro s hs hrange
    have key := set_main_theorem_shifted 2 1 (by decide) (3 / 2) (-1 / 4) s hs hrange
    rw [hN] at key
    exact key

/-- Example `ex:offset`: the gap sequence is `(…, 1, 1, 1, 2, …)`. -/
theorem example_offset_gaps (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde 2 1 '' acceptedPointsShifted 2 1 (3 / 2) (-1 / 4))
    (i : ℤ) : gapBlock s i 4 = {1, 1, 1, 2} := by
  have hN := levelCount_offset_toNat
  -- the neighbours of `m / D = 3/5` in the Farey sequence of order `4` are `1/2` and `2/3`
  have hF : FareyConsecutive 4 (1 / 2) (2 / 3) :=
    fareyConsecutive_of_det ⟨by norm_num, by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have key := cor_gapvalues_lt_set_shifted 2 1 (by decide) (3 / 2) (-1 / 4)
    (by rw [hN]; decide) (q := 1 / 2) (q' := 2 / 3) (by rw [hN]; exact hF)
    (by rw [example_offset_m]; norm_num) (by rw [example_offset_m]; norm_num) s hs hrange i
  rw [hN, example_offset_m] at key
  rw [key]
  -- `γ = 2 · 3 − 1 · 5 = 1` and `γ' = 2 · 5 − 3 · 3 = 1`
  have hγ : fareyGamma 3 (2 ^ 2 + 1 ^ 2) (1 / 2) = 1 := by norm_num [fareyGamma]
  have hγ' : fareyGamma' 3 (2 ^ 2 + 1 ^ 2) (2 / 3) = 1 := by norm_num [fareyGamma']
  have hb : (1 / 2 : ℚ).den = 2 := by norm_num
  have hb' : (2 / 3 : ℚ).den = 3 := by norm_num
  rw [gapBlockLt, hγ, hγ', hb, hb']
  decide

/-! ### Example `ex:gapvalues` -/

/-- **Example `ex:gapvalues`.**  `(2, 3, 1)`: `m = 8`. -/
theorem example_gapvalues_m : mRep 2 3 (by decide) = 8 :=
  mRep_eq_of_mul_beta 2 3 _ 8 (by norm_num) (by decide)

/-- Example `ex:gapvalues`: `3/5` and `2/3` are neighbours in the Farey sequence of
order `6`. -/
theorem example_gapvalues_farey : FareyConsecutive 6 (3 / 5) (2 / 3) :=
  fareyConsecutive_of_det ⟨by norm_num, by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)

/-- Example `ex:gapvalues`: the two neighbours enclose `m/D`, that is,
`3/5 < 8/13 < 2/3`. -/
theorem example_gapvalues_between :
    (3 / 5 : ℚ) < (mRep 2 3 (by decide) : ℚ) / ((2 ^ 2 + 3 ^ 2 : ℕ) : ℚ) ∧
      (mRep 2 3 (by decide) : ℚ) / ((2 ^ 2 + 3 ^ 2 : ℕ) : ℚ) < 2 / 3 := by
  rw [example_gapvalues_m]
  constructor <;> norm_num

/-- Example `ex:gapvalues`: `γ = 1` and `γ' = 2`. -/
theorem example_gapvalues_gammas :
    fareyGamma 8 13 (3 / 5) = 1 ∧ fareyGamma' 8 13 (2 / 3) = 2 := by
  constructor
  · norm_num [fareyGamma]
  · norm_num [fareyGamma']

/-- `N = ⌊2⌋ + ⌊3⌋ + 1 = 6` for `(α, β, ω) = (2, 3, 1)`. -/
private lemma levelNumber_gapvalues :
    (⌊(1 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(1 : ℝ) * ((3 : ℕ) : ℝ)⌋ + 1).toNat = 6 :=
  levelNumber_eq (a := 2) (b := 3) (by norm_num) (by norm_num) (by decide)

/-- Example `ex:gapvalues`: `N = 2 + 3 + 1 = 6` and `D = 13`, so `N < D`. -/
theorem example_gapvalues_levelNumber :
    (⌊(1 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(1 : ℝ) * ((3 : ℕ) : ℝ)⌋ + 1).toNat = 6 ∧
      (⌊(1 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(1 : ℝ) * ((3 : ℕ) : ℝ)⌋ + 1).toNat < 2 ^ 2 + 3 ^ 2 := by
  rw [levelNumber_gapvalues]
  decide

/-- Example `ex:gapvalues`: one gap `1`, three gaps `2`, two gaps `3`. -/
theorem example_gapvalues_block (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde 2 3 '' acceptedPoints 2 3 1) (i : ℤ) :
    gapBlock s i 6 = {1, 2, 2, 2, 3, 3} := by
  have key := cor_gapvalues_lt_set 2 3 (by decide) three_pos 1
    (by rw [levelNumber_gapvalues]; decide) (q := 3 / 5) (q' := 2 / 3)
    (by rw [levelNumber_gapvalues]; exact example_gapvalues_farey)
    example_gapvalues_between.1 example_gapvalues_between.2 s hs hrange i
  rw [levelNumber_gapvalues, example_gapvalues_m] at key
  rw [key]
  -- `γ = 1`, `γ' = 2`, `b = 5`, `b' = 3`
  have hγ : fareyGamma 8 (2 ^ 2 + 3 ^ 2) (3 / 5) = 1 := example_gapvalues_gammas.1
  have hγ' : fareyGamma' 8 (2 ^ 2 + 3 ^ 2) (2 / 3) = 2 := example_gapvalues_gammas.2
  have hb : (3 / 5 : ℚ).den = 5 := by norm_num
  have hb' : (2 / 3 : ℚ).den = 3 := by norm_num
  rw [gapBlockLt, hγ, hγ', hb, hb']
  decide

/-- Example `ex:gapvalues`: the residues `8 r mod 13` for `r = −3, …, 2`. -/
theorem example_gapvalues_residues :
    (List.range 6).map (fun j : ℕ => (c_r 2 3 (by decide) (-3 + (j : ℤ))).val) =
      [2, 10, 5, 0, 8, 3] := by
  simp only [c_r_eq_mRep_mul, example_gapvalues_m]
  decide

/-- The residues hit by the levels `−3, …, 2` are `0, 2, 3, 5, 8, 10`. -/
private lemma gapvalues_hit_iff (x : ZMod (2 ^ 2 + 3 ^ 2)) :
    1 ≤ ((Finset.Icc (-3 : ℤ) 2).filter (fun r => c_r 2 3 (by decide) r = x)).card ↔
      x.val = 0 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 5 ∨ x.val = 8 ∨ x.val = 10 := by
  simp only [c_r_eq_mRep_mul, example_gapvalues_m]
  revert x
  decide

/-- The projected values of the strip `(2, 3, 1)` are the integers congruent to one of
`0, 2, 3, 5, 8, 10` modulo `13`. -/
private lemma gapvalues_mem_range_iff {s : ℤ → ℤ}
    (hrange : Set.range s = ptilde 2 3 '' acceptedPoints 2 3 1) (p : ℤ) :
    p ∈ Set.range s ↔
      p % 13 = 0 ∨ p % 13 = 2 ∨ p % 13 = 3 ∨ p % 13 = 5 ∨ p % 13 = 8 ∨ p % 13 = 10 := by
  have hS : ∀ z, z ∈ acceptedPoints 2 3 1 ↔ invariant 2 3 z ∈ Finset.Icc (-3) 2 :=
    mem_acceptedPoints_iff_Icc three_pos (by norm_num) (by norm_num)
  have hv : (((p : ZMod (2 ^ 2 + 3 ^ 2)).val : ℕ) : ℤ) = p % 13 := by
    rw [ZMod.val_intCast]; norm_num
  rw [hrange, image_ptilde_levels 2 3 (by decide) (-3) 2 _ hS, Set.mem_setOf_eq,
    ← card_filter_Icc_c_r, gapvalues_hit_iff]
  omega

/-- Example `ex:gapvalues`: the sorted values `0, 2, 3, 5, 8, 10, 13` and their gaps
`2, 1, 2, 3, 2, 3`. -/
theorem example_gapvalues_order (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde 2 3 '' acceptedPoints 2 3 1) (i : ℤ)
    (hi : (13 : ℤ) ∣ s i) :
    s (i + 1) = s i + 2 ∧ s (i + 2) = s i + 3 ∧ s (i + 3) = s i + 5 ∧
      s (i + 4) = s i + 8 ∧ s (i + 5) = s i + 10 ∧ s (i + 6) = s i + 13 := by
  have hmem := gapvalues_mem_range_iff hrange
  -- six times: the next value is the next integer whose residue is hit
  have h1 : s (i + 1) = s i + 2 :=
    succ_eq_add_of_mem_range hs (by rw [hmem]; omega) two_pos
      (fun c hc hcd => by rw [hmem]; omega)
  have h2 : s (i + 2) = s i + 3 := by
    have h := succ_eq_add_of_mem_range hs (i := i + 1) (d := 1) (by rw [hmem]; omega) one_pos
      (fun c hc hcd => by omega)
    rw [show i + 2 = i + 1 + 1 by ring, h, h1]; ring
  have h3 : s (i + 3) = s i + 5 := by
    have h := succ_eq_add_of_mem_range hs (i := i + 2) (d := 2) (by rw [hmem]; omega) two_pos
      (fun c hc hcd => by rw [hmem]; omega)
    rw [show i + 3 = i + 2 + 1 by ring, h, h2]; ring
  have h4 : s (i + 4) = s i + 8 := by
    have h := succ_eq_add_of_mem_range hs (i := i + 3) (d := 3) (by rw [hmem]; omega) three_pos
      (fun c hc hcd => by rw [hmem]; omega)
    rw [show i + 4 = i + 3 + 1 by ring, h, h3]; ring
  have h5 : s (i + 5) = s i + 10 := by
    have h := succ_eq_add_of_mem_range hs (i := i + 4) (d := 2) (by rw [hmem]; omega) two_pos
      (fun c hc hcd => by rw [hmem]; omega)
    rw [show i + 5 = i + 4 + 1 by ring, h, h4]; ring
  have h6 : s (i + 6) = s i + 13 := by
    have h := succ_eq_add_of_mem_range hs (i := i + 5) (d := 3) (by rw [hmem]; omega) three_pos
      (fun c hc hcd => by rw [hmem]; omega)
    rw [show i + 6 = i + 5 + 1 by ring, h, h5]; ring
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end Examples

end CutAndProject
