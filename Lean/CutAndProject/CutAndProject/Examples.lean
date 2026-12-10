import CutAndProject.GapValues
import CutAndProject.Remarks

/-!
# The worked examples and the figures of the paper

Every example of the paper is evaluated here on the numbers that the paper
prints, and so are the parameter sets of its four figures.  The statements use
the definitions of the other files (`acceptedPoints`, `acceptedPointsShifted`,
`levelCount`, `mRep`, `c_r`, `FareyConsecutive`, `fareyGamma`, `gapBlock`, …),
so each of them checks that the Lean definition is the object of the paper.

* Examples `ex:degenerate` and `ex:degenerate2` (Section 5):
  `example_degenerate_levelNumber`, `example_degenerate`,
  `example_degenerate_gaps`, `example_degenerate2_levelNumber`,
  `example_degenerate2`.
* Examples `ex:set_lt`, `ex:set_eq` and `ex:set_gt` (Section 6):
  `example_set_lt_levelNumber`, `example_set_eq_levelNumber`,
  `example_set_gt_levelNumber` (the three cases `N < D`, `N = D`, `N > D`),
  `example_set_lt`, `example_set_eq`, `example_set_gt`, `example_set_gt_levels`,
  `example_set_gt_values`, `example_set_gt_set_gaps`, `example_set_gt_m`,
  `example_set_gt_heavy`, `example_set_gt_light`, `example_set_gt_counts`,
  `example_set_gt_preimages`, `example_set_gt_stabilizer`,
  `example_set_gt_window_count`, `example_set_gt_window_count_real`,
  `example_set_gt_block`, `example_set_gt_block_sum`.
* Example `ex:offset` (Section 7.2): `example_offset_window`,
  `example_offset_levels`, `example_offset_levelCount`, `example_offset_m`,
  `example_offset_residues`, `example_offset_values`,
  `example_offset_periods`, `example_offset_block`,
  `example_offset_block_multiset`, `example_offset_gaps`,
  `example_offset_gaps_multiset`.
* Example `ex:gapvalues` (Section 7.3): `example_gapvalues_m`,
  `example_gapvalues_farey`, `example_gapvalues_between`,
  `example_gapvalues_gammas`, `example_gapvalues_levelNumber`,
  `example_gapvalues_levels`, `example_gapvalues_block`,
  `example_gapvalues_block_multiset`, `example_gapvalues_residues`,
  `example_gapvalues_order`, `example_gapvalues_order_zero`,
  `example_gapvalues_gaps`, `example_gapvalues_order_zero_multiset`,
  `example_gapvalues_gaps_multiset`.
* Figures `fig:construction` and `fig:tracks` (both for
  `(α, β, ω) = (2, 1, 1)`): `figure_tracks_levelNumber`, `figure_tracks_levels`,
  `figure_construction_strip`, `figure_construction_points`.
* Figure `fig:multiset-vs-set` (`(α, β) = (1, 2)` and `ω ∈ [2, 5/2)`):
  `figure_conventions_levelNumber`, `figure_conventions_levels`,
  `figure_conventions_m`, `figure_conventions_multiplicities`,
  `figure_conventions_block`, `figure_conventions_set_gaps`.
* Figure `fig:heavy-set` (`(α, β, ω) = (3, 2, 17/3)`):
  `figure_heavy_levelNumber`, `figure_heavy_levels`, `figure_heavy_m`,
  `figure_heavy_set`.

In the names, `_block` marks a statement on the multiset of the gaps of a
block, and `_gaps` a statement on the gap sequence itself.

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

/-- The projected values of an enumeration of `S` are the projected values of `S`. -/
private lemma range_ptilde_enumeration {α β : ℕ} {S : Set (ℤ × ℤ)}
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}) :
    Set.range (fun j => ptilde α β (e j)) = ptilde α β '' S := by
  ext p
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨e j, (e j).2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨e.symm ⟨z, hz⟩, by simp only [Equiv.apply_symm_apply]⟩

/-! ### Examples `ex:degenerate` and `ex:degenerate2` -/

/-- `N = ⌊6⌋ + ⌊3⌋ + 1 = 10` for `(α, β, ω) = (2, 1, 3)`. -/
private lemma levelNumber_degenerate :
    (⌊(3 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat = 10 :=
  levelNumber_eq (a := 6) (b := 3) (by norm_num) (by norm_num) (by decide)

/-- Example `ex:degenerate`: `⌊ωα⌋ = ⌊6⌋ = 6`, `⌊ωβ⌋ = ⌊3⌋ = 3`, `N = 6 + 3 + 1 = 10` and
`D = 5`; `D` divides `N`, and `N / D = 10 / 5 = 2`. -/
theorem example_degenerate_levelNumber :
    ⌊(3 : ℝ) * ((2 : ℕ) : ℝ)⌋ = 6 ∧ ⌊(3 : ℝ) * ((1 : ℕ) : ℝ)⌋ = 3 ∧
      (⌊(3 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat = 10 ∧
      2 ^ 2 + 1 ^ 2 = 5 ∧
      (2 ^ 2 + 1 ^ 2) ∣ (⌊(3 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat ∧
      (⌊(3 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat / (2 ^ 2 + 1 ^ 2) =
        2 := by
  rw [levelNumber_degenerate]
  exact ⟨by norm_num, by norm_num, rfl, by decide, by decide, by decide⟩

/-- **Example `ex:degenerate`.**  `(α, β, ω) = (2, 1, 3)`: the multiset period length is
`λ = 2` (here `N = 10` and `D = 5`, `example_degenerate_levelNumber`). -/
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

/-- Example `ex:degenerate2`: `⌊ωα⌋ = ⌊15⌋ = 15`, `⌊ωβ⌋ = ⌊10⌋ = 10`,
`N = 15 + 10 + 1 = 26` and `D = 13`; `D` divides `N`, and `N / D = 26 / 13 = 2`. -/
theorem example_degenerate2_levelNumber :
    ⌊(5 : ℝ) * ((3 : ℕ) : ℝ)⌋ = 15 ∧ ⌊(5 : ℝ) * ((2 : ℕ) : ℝ)⌋ = 10 ∧
      (⌊(5 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(5 : ℝ) * ((2 : ℕ) : ℝ)⌋ + 1).toNat = 26 ∧
      3 ^ 2 + 2 ^ 2 = 13 ∧
      (3 ^ 2 + 2 ^ 2) ∣ (⌊(5 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(5 : ℝ) * ((2 : ℕ) : ℝ)⌋ + 1).toNat ∧
      (⌊(5 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(5 : ℝ) * ((2 : ℕ) : ℝ)⌋ + 1).toNat / (3 ^ 2 + 2 ^ 2) =
        2 := by
  rw [levelNumber_degenerate2]
  exact ⟨by norm_num, by norm_num, rfl, by decide, by decide, by decide⟩

/-- **Example `ex:degenerate2`.**  `(α, β, ω) = (3, 2, 5)`: the multiset period length is
`λ = 2` (here `N = 26` and `D = 13`, `example_degenerate2_levelNumber`). -/
theorem example_degenerate2 : IsMultisetPeriodOf 3 2 (acceptedPoints 3 2 5) 2 := by
  rw [isMultisetPeriodOf_iff 3 2 (by decide) two_pos 5 (by norm_num), multisetPeriod,
    levelNumber_degenerate2]
  decide

/-! ### Examples `ex:set_lt`, `ex:set_eq` and `ex:set_gt` -/

/-- `N = ⌊4⌋ + ⌊6⌋ + 1 = 11` for `(α, β, ω) = (2, 3, 2)`. -/
private lemma levelNumber_set_lt :
    (⌊(2 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(2 : ℝ) * ((3 : ℕ) : ℝ)⌋ + 1).toNat = 11 :=
  levelNumber_eq (a := 4) (b := 6) (by norm_num) (by norm_num) (by decide)

/-- Example `ex:set_lt`, the case `N < D`: `⌊ωα⌋ = 4`, `⌊ωβ⌋ = 6`, `N = 4 + 6 + 1 = 11` and
`D = 13`, so `N < D`. -/
theorem example_set_lt_levelNumber :
    ⌊(2 : ℝ) * ((2 : ℕ) : ℝ)⌋ = 4 ∧ ⌊(2 : ℝ) * ((3 : ℕ) : ℝ)⌋ = 6 ∧
      (⌊(2 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(2 : ℝ) * ((3 : ℕ) : ℝ)⌋ + 1).toNat = 11 ∧
      2 ^ 2 + 3 ^ 2 = 13 ∧
      (⌊(2 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(2 : ℝ) * ((3 : ℕ) : ℝ)⌋ + 1).toNat < 2 ^ 2 + 3 ^ 2 := by
  rw [levelNumber_set_lt]
  exact ⟨by norm_num, by norm_num, rfl, by decide, by decide⟩

/-- **Example `ex:set_lt`.**  `(α, β, ω) = (2, 3, 2)`: both period lengths are `11` (here
`N = 11 < D = 13`, `example_set_lt_levelNumber`). -/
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

/-- Example `ex:set_eq`, the boundary `N = D`: `N = 5` and `D = 5`, so `N = D` and
`N / D = 1`.  Example `ex:offset` has the same `(α, β, ω)`, hence the same `D = 5`. -/
theorem example_set_eq_levelNumber :
    (⌊(3 / 2 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 / 2 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat = 5 ∧
      2 ^ 2 + 1 ^ 2 = 5 ∧
      (⌊(3 / 2 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 / 2 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat =
        2 ^ 2 + 1 ^ 2 ∧
      (⌊(3 / 2 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(3 / 2 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat /
        (2 ^ 2 + 1 ^ 2) = 1 := by
  rw [levelNumber_set_eq]
  exact ⟨rfl, by decide, by decide, by decide⟩

/-- **Example `ex:set_eq`.**  `(α, β, ω) = (2, 1, 3/2)`: both period lengths are `1` (here
`N = 5 = D`, `example_set_eq_levelNumber`). -/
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
      ¬ (3 ^ 2 + 4 ^ 2) ∣ (⌊(4 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(4 : ℝ) * ((4 : ℕ) : ℝ)⌋ + 1).toNat := by
  rw [levelNumber_set_gt]
  exact ⟨by norm_num, by norm_num, rfl, by decide, by decide, by decide, by decide⟩

/-- **Example `ex:set_gt`.**  `(α, β, ω) = (3, 4, 4)`: `λ_multiset = 29` and `λ_set = 1`
(here `N = 29` and `D = 25`, `example_set_gt_levelNumber`). -/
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

/-- Example `ex:set_gt`: the strip consists of the lattice points with level
`r = −16, …, 12`; these are the `N = 29` levels. -/
theorem example_set_gt_levels (z : ℤ × ℤ) :
    z ∈ acceptedPoints 3 4 4 ↔ invariant 3 4 z ∈ Finset.Icc (-16) 12 :=
  mem_acceptedPoints_iff_Icc four_pos (by norm_num) (by norm_num) z

/-- Example `ex:set_gt`, set side: every residue class is hit, so the set of projected
values is all of `ℤ`. -/
theorem example_set_gt_values : ptilde 3 4 '' acceptedPoints 3 4 4 = Set.univ := by
  -- `N = 29 ≥ D = 25` consecutive levels hit every class
  rw [image_ptilde_levels 3 4 (by decide) (-16) 12 _ example_set_gt_levels]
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

/-- Example `ex:set_gt` ("exactly `4` classes with multiplicity `2` and the remaining `21`
classes with multiplicity `1`"): the two numbers of classes. -/
theorem example_set_gt_counts :
    (Finset.univ.filter (fun c : ZMod (3 ^ 2 + 4 ^ 2) =>
      ((Finset.Icc (-16 : ℤ) 12).filter (fun r => c_r 3 4 (by decide) r = c)).card = 2)).card
        = 4 ∧
    (Finset.univ.filter (fun c : ZMod (3 ^ 2 + 4 ^ 2) =>
      ((Finset.Icc (-16 : ℤ) 12).filter (fun r => c_r 3 4 (by decide) r = c)).card = 1)).card
        = 21 := by
  simp only [example_set_gt_heavy, example_set_gt_light]
  decide

/-- Example `ex:set_gt`: in the `m`-stepping parametrization the heavy classes are the
cyclic interval `{9, 10, 11, 12}`. -/
theorem example_set_gt_preimages (x : ZMod (3 ^ 2 + 4 ^ 2)) :
    (18 * x = 5 ∨ 18 * x = 12 ∨ 18 * x = 16 ∨ 18 * x = 23) ↔
      x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 := by
  revert x
  decide

/-- Example `ex:set_gt`: the cyclic interval `{9, 10, 11, 12}` of the preimages has no
translational symmetry except the identity (Lemma `lem:cyclic_interval_stabilizer`): a
translation `x ↦ x + k` of `ℤ/25` that maps the interval onto itself has `k = 0`. -/
theorem example_set_gt_stabilizer (k : ZMod (3 ^ 2 + 4 ^ 2))
    (hk : ∀ x : ZMod (3 ^ 2 + 4 ^ 2),
      (x + k = 9 ∨ x + k = 10 ∨ x + k = 11 ∨ x + k = 12) ↔
        (x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12)) : k = 0 := by
  revert k
  decide

/-- Example `ex:set_gt`, multiset side: every window `[p, p + 25)` of length `D = 25` of the
`p̃`-axis contains exactly `N = 29` projected entries, counted with multiplicity. -/
theorem example_set_gt_window_count (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 3 4 4})
    (he : Monotone (fun i => ptilde 3 4 (e i))) (p : ℤ) :
    {i : ℤ | p ≤ ptilde 3 4 (e i) ∧ ptilde 3 4 (e i) < p + 25}.ncard = 29 := by
  have key := window_ncard_Ico
    (isWindowEnum_of_enumeration 3 4 (by decide) (-16) 12 _ example_set_gt_levels e he) p
  have hD : ((3 ^ 2 + 4 ^ 2 : ℕ) : ℤ) = 25 := by norm_num
  have hN : (12 + 1 - -16 : ℤ).toNat = 29 := by decide
  rw [hD, hN] at key
  exact key

/-- Example `ex:set_gt`, multiset side, for a window with a real left end: every window
`[x, x + 25)` of length `D = 25` of the `p̃`-axis, `x` real, contains exactly `N = 29`
projected entries, counted with multiplicity.  The `p̃`-values are integers, so this
window contains the same entries as `[⌈x⌉, ⌈x⌉ + 25)`. -/
theorem example_set_gt_window_count_real (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 3 4 4})
    (he : Monotone (fun i => ptilde 3 4 (e i))) (x : ℝ) :
    {i : ℤ | x ≤ (ptilde 3 4 (e i) : ℝ) ∧ (ptilde 3 4 (e i) : ℝ) < x + 25}.ncard = 29 := by
  have hset : {i : ℤ | x ≤ (ptilde 3 4 (e i) : ℝ) ∧ (ptilde 3 4 (e i) : ℝ) < x + 25} =
      {i : ℤ | ⌈x⌉ ≤ ptilde 3 4 (e i) ∧ ptilde 3 4 (e i) < ⌈x⌉ + 25} := by
    ext i
    have h25 : ⌈x⌉ + 25 = ⌈x + ((25 : ℤ) : ℝ)⌉ := (Int.ceil_add_intCast x 25).symm
    simp only [Set.mem_setOf_eq, h25, Int.ceil_le, Int.lt_ceil]
    norm_num
  rw [hset]
  exact example_set_gt_window_count e he ⌈x⌉

/-- Example `ex:set_gt`: every block of `29` gaps has four zeros and `25` ones. -/
theorem example_set_gt_block (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 3 4 4})
    (he : Monotone (fun i => ptilde 3 4 (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde 3 4 (e j)) i 29 =
      Multiset.replicate 25 1 + Multiset.replicate 4 0 := by
  have key := cor_gapvalues_ge_multiset 3 4 (by decide) four_pos 4
    (by rw [levelNumber_set_gt]; decide) e he i
  rw [levelNumber_set_gt] at key
  exact key

/-- Example `ex:set_gt`: the `29` gaps of a block sum to `D = 25`. -/
theorem example_set_gt_block_sum (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 3 4 4})
    (he : Monotone (fun i => ptilde 3 4 (e i))) (i : ℤ) :
    (gapBlock (fun j => ptilde 3 4 (e j)) i 29).sum = 25 := by
  rw [example_set_gt_block e he i]
  decide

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

/-- Example `ex:offset`: the two windows `[t − ωβ, t + ωα]` and the integers in them.  For
`t = 0` the window is `[−3/2, 3]`, and the integers in it are `−1, …, 3`; for `t = −1/4` it
is `[−7/4, 11/4]`, and the integers in it are only `−1, 0, 1, 2`. -/
theorem example_offset_window (r : ℤ) :
    ((0 : ℝ) - 3 / 2 * ((1 : ℕ) : ℝ) = -3 / 2 ∧ (0 : ℝ) + 3 / 2 * ((2 : ℕ) : ℝ) = 3) ∧
      ((-1 / 4 : ℝ) - 3 / 2 * ((1 : ℕ) : ℝ) = -7 / 4 ∧
        (-1 / 4 : ℝ) + 3 / 2 * ((2 : ℕ) : ℝ) = 11 / 4) ∧
      (((-3 / 2 : ℝ) ≤ r ∧ (r : ℝ) ≤ 3) ↔ r ∈ Finset.Icc (-1 : ℤ) 3) ∧
      (((-7 / 4 : ℝ) ≤ r ∧ (r : ℝ) ≤ 11 / 4) ↔ r ∈ Finset.Icc (-1 : ℤ) 2) := by
  have hc1 : ⌈(-3 / 2 : ℝ)⌉ = -1 := by rw [Int.ceil_eq_iff]; norm_num
  have hf1 : ⌊(3 : ℝ)⌋ = 3 := by rw [Int.floor_eq_iff]; norm_num
  have hc2 : ⌈(-7 / 4 : ℝ)⌉ = -1 := by rw [Int.ceil_eq_iff]; norm_num
  have hf2 : ⌊(11 / 4 : ℝ)⌋ = 2 := by rw [Int.floor_eq_iff]; norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [Finset.mem_Icc, ← Int.ceil_le, ← Int.le_floor, hc1, hf1]
  · rw [Finset.mem_Icc, ← Int.ceil_le, ← Int.le_floor, hc2, hf2]

/-- Example `ex:offset`, the levels of the lattice points: a lattice point lies in the strip
(`t = 0`) if and only if its level is one of `−1, …, 3`, and in the shifted strip `C_t` with
`t = −1/4` if and only if its level is one of `−1, 0, 1, 2`.  The two windows are evaluated in
`example_offset_window`. -/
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

/-- Example `ex:offset`, set convention: every block of four consecutive gaps consists of
three gaps `1` and one gap `2`. -/
theorem example_offset_block (s : ℤ → ℤ) (hs : StrictMono s)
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

/-- `N_t = 4 < D = 5`: a nondecreasing enumeration of the shifted strip of Example
`ex:offset` is strictly increasing. -/
private lemma offset_strictMono
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted 2 1 (3 / 2) (-1 / 4)})
    (he : Monotone (fun i => ptilde 2 1 (e i))) : StrictMono (fun j => ptilde 2 1 (e j)) :=
  ((isWindowEnum_of_enumeration 2 1 (by decide) (-1) 2 _ mem_offset_iff e
    he).isWindowSetEnum (by decide)).strictMono

/-- Example `ex:offset`, multiset convention: every block of four consecutive gaps consists
of three gaps `1` and one gap `2`. -/
theorem example_offset_block_multiset
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted 2 1 (3 / 2) (-1 / 4)})
    (he : Monotone (fun i => ptilde 2 1 (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde 2 1 (e j)) i 4 = {1, 1, 1, 2} :=
  example_offset_block _ (offset_strictMono e he) (range_ptilde_enumeration e) i

/-- Example `ex:offset`, set convention: the gap sequence is
`(…, 1, 1, 1, 2, 1, 1, 1, 2, …)`.  Up to a shift `k` of the index, the gap after the
position `i` is `2` if `4 ∣ i + k`, and `1` otherwise. -/
theorem example_offset_gaps (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde 2 1 '' acceptedPointsShifted 2 1 (3 / 2) (-1 / 4)) :
    ∃ k : ℤ, ∀ i : ℤ, s (i + 1) - s i = if (4 : ℤ) ∣ i + k then 2 else 1 := by
  -- the sequence `j ↦ j + ⌊j / 4⌋` lists the integers not congruent to `4` modulo `5`
  have hf : StrictMono (fun j : ℤ => j + j / 4) := by
    intro a b hab
    dsimp only
    omega
  have hrange' : Set.range s = Set.range (fun j : ℤ => j + j / 4) := by
    rw [hrange, example_offset_values]
    ext p
    have h4 : ((p : ZMod 5) = 4) ↔ p % 5 = 4 := by
      have h : (4 : ZMod 5) = ((4 : ℤ) : ZMod 5) := by norm_num
      rw [h, ZMod.intCast_eq_intCast_iff_dvd_sub]
      omega
    rw [Set.mem_setOf_eq, Set.mem_range, Ne, h4]
    constructor
    · intro hp
      exact ⟨p - p / 5, by omega⟩
    · rintro ⟨j, rfl⟩
      omega
  -- two increasing enumerations of the same set differ by a shift of the index
  obtain ⟨k, hk⟩ := exists_shift_of_strictMono hs hf hrange'
  refine ⟨k + 1, fun i => ?_⟩
  rw [hk (i + 1), hk i]
  split_ifs with h <;> omega

/-- Example `ex:offset`, multiset convention: the gap sequence is
`(…, 1, 1, 1, 2, 1, 1, 1, 2, …)`, as in `example_offset_gaps`. -/
theorem example_offset_gaps_multiset
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPointsShifted 2 1 (3 / 2) (-1 / 4)})
    (he : Monotone (fun i => ptilde 2 1 (e i))) :
    ∃ k : ℤ, ∀ i : ℤ,
      ptilde 2 1 (e (i + 1)) - ptilde 2 1 (e i) = if (4 : ℤ) ∣ i + k then 2 else 1 :=
  example_offset_gaps _ (offset_strictMono e he) (range_ptilde_enumeration e)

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

/-- Example `ex:gapvalues`: `N = 6` and `D = 13`, so `N < D`. -/
theorem example_gapvalues_levelNumber :
    (⌊(1 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(1 : ℝ) * ((3 : ℕ) : ℝ)⌋ + 1).toNat = 6 ∧
      2 ^ 2 + 3 ^ 2 = 13 ∧
      (⌊(1 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(1 : ℝ) * ((3 : ℕ) : ℝ)⌋ + 1).toNat < 2 ^ 2 + 3 ^ 2 := by
  rw [levelNumber_gapvalues]
  exact ⟨rfl, by decide, by decide⟩

/-- Example `ex:gapvalues`: the strip consists of the lattice points with level
`r = −3, …, 2`. -/
theorem example_gapvalues_levels (z : ℤ × ℤ) :
    z ∈ acceptedPoints 2 3 1 ↔ invariant 2 3 z ∈ Finset.Icc (-3) 2 :=
  mem_acceptedPoints_iff_Icc three_pos (by norm_num) (by norm_num) z

/-- Example `ex:gapvalues`, set convention: every block of six consecutive gaps consists of
one gap `1`, three gaps `2` and two gaps `3`. -/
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

/-- `N = 6 < D = 13`: a nondecreasing enumeration of the strip of Example `ex:gapvalues` is
strictly increasing. -/
private lemma gapvalues_strictMono (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 2 3 1})
    (he : Monotone (fun i => ptilde 2 3 (e i))) : StrictMono (fun j => ptilde 2 3 (e j)) :=
  ((isWindowEnum_of_enumeration 2 3 (by decide) (-3) 2 _ example_gapvalues_levels e
    he).isWindowSetEnum (by decide)).strictMono

/-- Example `ex:gapvalues`, multiset convention: every block of six consecutive gaps consists
of one gap `1`, three gaps `2` and two gaps `3`. -/
theorem example_gapvalues_block_multiset
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 2 3 1})
    (he : Monotone (fun i => ptilde 2 3 (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde 2 3 (e j)) i 6 = {1, 2, 2, 2, 3, 3} :=
  example_gapvalues_block _ (gapvalues_strictMono e he) (range_ptilde_enumeration e) i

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
  have hv : (((p : ZMod (2 ^ 2 + 3 ^ 2)).val : ℕ) : ℤ) = p % 13 := by
    rw [ZMod.val_intCast]; norm_num
  rw [hrange, image_ptilde_levels 2 3 (by decide) (-3) 2 _ example_gapvalues_levels,
    Set.mem_setOf_eq, ← card_filter_Icc_c_r, gapvalues_hit_iff]
  omega

/-- Example `ex:gapvalues`: after every value `s i` that is a multiple of `13`, the next six
values are `s i + 2`, `s i + 3`, `s i + 5`, `s i + 8`, `s i + 10` and `s i + 13`.  For
`s i = 0` these are the sorted values `0, 2, 3, 5, 8, 10, 13` of the paper
(`example_gapvalues_order_zero`). -/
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

/-- Example `ex:gapvalues`, set convention: the sorted values `0, 2, 3, 5, 8, 10, 13`.  The
value `0` occurs, and the next six values are `2, 3, 5, 8, 10, 13`. -/
theorem example_gapvalues_order_zero (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde 2 3 '' acceptedPoints 2 3 1) :
    ∃ i : ℤ, s i = 0 ∧ s (i + 1) = 2 ∧ s (i + 2) = 3 ∧ s (i + 3) = 5 ∧
      s (i + 4) = 8 ∧ s (i + 5) = 10 ∧ s (i + 6) = 13 := by
  -- `0 = p̃(0, 0)` is a projected value
  have h0 : (0 : ℤ) ∈ ptilde 2 3 '' acceptedPoints 2 3 1 :=
    ⟨(0, 0), (example_gapvalues_levels _).mpr (by decide), by decide⟩
  obtain ⟨i, hi⟩ : (0 : ℤ) ∈ Set.range s := by rw [hrange]; exact h0
  have h := example_gapvalues_order s hs hrange i (by rw [hi]; exact dvd_zero 13)
  rw [hi] at h
  exact ⟨i, hi, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Example `ex:gapvalues`, set convention: after every value `s i` that is a multiple of
`13`, the next six gaps are `2, 1, 2, 3, 2, 3`.  For `s i = 0`
(`example_gapvalues_order_zero`) these are the gaps of the sorted values
`0, 2, 3, 5, 8, 10, 13` of the paper. -/
theorem example_gapvalues_gaps (s : ℤ → ℤ) (hs : StrictMono s)
    (hrange : Set.range s = ptilde 2 3 '' acceptedPoints 2 3 1) (i : ℤ)
    (hi : (13 : ℤ) ∣ s i) :
    s (i + 1) - s i = 2 ∧ s (i + 2) - s (i + 1) = 1 ∧ s (i + 3) - s (i + 2) = 2 ∧
      s (i + 4) - s (i + 3) = 3 ∧ s (i + 5) - s (i + 4) = 2 ∧ s (i + 6) - s (i + 5) = 3 := by
  have h := example_gapvalues_order s hs hrange i hi
  omega

/-- Example `ex:gapvalues`, multiset convention: the sorted values `0, 2, 3, 5, 8, 10, 13`.
The value `0` occurs, and the next six values are `2, 3, 5, 8, 10, 13`. -/
theorem example_gapvalues_order_zero_multiset
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 2 3 1})
    (he : Monotone (fun i => ptilde 2 3 (e i))) :
    ∃ i : ℤ, ptilde 2 3 (e i) = 0 ∧ ptilde 2 3 (e (i + 1)) = 2 ∧ ptilde 2 3 (e (i + 2)) = 3 ∧
      ptilde 2 3 (e (i + 3)) = 5 ∧ ptilde 2 3 (e (i + 4)) = 8 ∧ ptilde 2 3 (e (i + 5)) = 10 ∧
      ptilde 2 3 (e (i + 6)) = 13 :=
  example_gapvalues_order_zero _ (gapvalues_strictMono e he) (range_ptilde_enumeration e)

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
      ptilde 2 3 (e (i + 6)) - ptilde 2 3 (e (i + 5)) = 3 :=
  example_gapvalues_gaps _ (gapvalues_strictMono e he) (range_ptilde_enumeration e) i hi

/-! ### The figures -/

/-- Figures `fig:construction` and `fig:tracks`, `(α, β, ω) = (2, 1, 1)`: `⌊ωα⌋ = 2`,
`⌊ωβ⌋ = 1`, `N = 2 + 1 + 1 = 4` and `D = 4 + 1 = 5`. -/
theorem figure_tracks_levelNumber :
    ⌊(1 : ℝ) * ((2 : ℕ) : ℝ)⌋ = 2 ∧ ⌊(1 : ℝ) * ((1 : ℕ) : ℝ)⌋ = 1 ∧
      (⌊(1 : ℝ) * ((2 : ℕ) : ℝ)⌋ + ⌊(1 : ℝ) * ((1 : ℕ) : ℝ)⌋ + 1).toNat = 4 ∧
      2 ^ 2 + 1 ^ 2 = 5 := by
  have h2 : ⌊(1 : ℝ) * ((2 : ℕ) : ℝ)⌋ = 2 := by norm_num
  have h1 : ⌊(1 : ℝ) * ((1 : ℕ) : ℝ)⌋ = 1 := by norm_num
  exact ⟨h2, h1, levelNumber_eq h2 h1 (by decide), by decide⟩

/-- Figure `fig:tracks`: the admissible values of the invariant are `r ∈ {−1, 0, 1, 2}`,
which give the `N = 4` tracks. -/
theorem figure_tracks_levels (z : ℤ × ℤ) :
    z ∈ acceptedPoints 2 1 1 ↔ invariant 2 1 z ∈ Finset.Icc (-1) 2 :=
  mem_acceptedPoints_iff_Icc one_pos (by norm_num) (by norm_num) z

/-- Figure `fig:construction`: for `(α, β, ω) = (2, 1, 1)` the closed strip is
`l(x) = 2x − 2 ≤ y ≤ 2x + 1 = u(x)`. -/
theorem figure_construction_strip (z : ℤ × ℤ) :
    z ∈ acceptedPoints 2 1 1 ↔ 2 * z.1 - 2 ≤ z.2 ∧ z.2 ≤ 2 * z.1 + 1 := by
  rw [figure_tracks_levels, Finset.mem_Icc]
  simp only [invariant]
  push_cast
  omega

/-- Figure `fig:construction`: the accepted lattice points with `0 ≤ x ≤ 3` are the sixteen
points drawn in the figure. -/
theorem figure_construction_points (z : ℤ × ℤ) (h0 : 0 ≤ z.1) (h3 : z.1 ≤ 3) :
    z ∈ acceptedPoints 2 1 1 ↔
      z ∈ ({(0, -2), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3),
        (2, 2), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (3, 7)} : Set (ℤ × ℤ)) := by
  obtain ⟨x, y⟩ := z
  rw [figure_construction_strip]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  dsimp only at h0 h3 ⊢
  constructor
  · -- four values of `x`, and four values of `y` for each
    rintro ⟨h1, h2⟩
    interval_cases x <;> interval_cases y <;> decide
  · intro h
    omega

/-- Figure `fig:multiset-vs-set`, `(α, β) = (1, 2)` and `ω ∈ [2, 5/2)`: `⌊ωα⌋ = 2`,
`⌊ωβ⌋ = 4`, `N = 2 + 4 + 1 = 7` and `D = 1 + 4 = 5`. -/
theorem figure_conventions_levelNumber (ω : ℝ) (h2 : 2 ≤ ω) (h52 : ω < 5 / 2) :
    ⌊ω * ((1 : ℕ) : ℝ)⌋ = 2 ∧ ⌊ω * ((2 : ℕ) : ℝ)⌋ = 4 ∧
      (⌊ω * ((1 : ℕ) : ℝ)⌋ + ⌊ω * ((2 : ℕ) : ℝ)⌋ + 1).toNat = 7 ∧ 1 ^ 2 + 2 ^ 2 = 5 := by
  have h1 : ⌊ω * ((1 : ℕ) : ℝ)⌋ = 2 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have h4 : ⌊ω * ((2 : ℕ) : ℝ)⌋ = 4 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  exact ⟨h1, h4, levelNumber_eq h1 h4 (by decide), by decide⟩

/-- Figure `fig:multiset-vs-set`: the strip consists of the lattice points with level
`r = −4, …, 2`; these are the `N = 7` levels. -/
theorem figure_conventions_levels (ω : ℝ) (h2 : 2 ≤ ω) (h52 : ω < 5 / 2) (z : ℤ × ℤ) :
    z ∈ acceptedPoints 1 2 ω ↔ invariant 1 2 z ∈ Finset.Icc (-4) 2 :=
  mem_acceptedPoints_iff_Icc two_pos (figure_conventions_levelNumber ω h2 h52).2.1
    (figure_conventions_levelNumber ω h2 h52).1 z

/-- Figure `fig:multiset-vs-set`: `m = 2`. -/
theorem figure_conventions_m : mRep 1 2 (by decide) = 2 :=
  mRep_eq_of_mul_beta 1 2 _ 2 (by norm_num) (by decide)

/-- Figure `fig:multiset-vs-set`: the residue classes `0, 1, 2, 3, 4` are hit
`1, 1, 2, 1, 2` times. -/
theorem figure_conventions_multiplicities (c : ZMod (1 ^ 2 + 2 ^ 2)) :
    ((Finset.Icc (-4 : ℤ) 2).filter (fun r => c_r 1 2 (by decide) r = c)).card =
      if c = 2 ∨ c = 4 then 2 else 1 := by
  simp only [c_r_eq_mRep_mul, figure_conventions_m]
  revert c
  decide

/-- Figure `fig:multiset-vs-set`, top (multiset convention): every block of `N = 7` gaps has
two zero gaps and five gaps `1`. -/
theorem figure_conventions_block (ω : ℝ) (h2 : 2 ≤ ω) (h52 : ω < 5 / 2)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints 1 2 ω})
    (he : Monotone (fun i => ptilde 1 2 (e i))) (i : ℤ) :
    gapBlock (fun j => ptilde 1 2 (e j)) i 7 =
      Multiset.replicate 5 1 + Multiset.replicate 2 0 := by
  have hN := (figure_conventions_levelNumber ω h2 h52).2.2.1
  have key := cor_gapvalues_ge_multiset 1 2 (by decide) two_pos ω (by rw [hN]; decide) e he i
  rw [hN] at key
  exact key

/-- Figure `fig:multiset-vs-set`, bottom (set convention): every class is hit, so all gaps
equal `1`.  The hypotheses on `ω` are the parameter set of the figure; the conclusion uses
only `N ≥ D` (Corollary `cor:gapvalues`). -/
theorem figure_conventions_set_gaps (ω : ℝ) (h2 : 2 ≤ ω) (h52 : ω < 5 / 2) (s : ℤ → ℤ)
    (hs : StrictMono s) (hrange : Set.range s = ptilde 1 2 '' acceptedPoints 1 2 ω) (i : ℤ) :
    s (i + 1) - s i = 1 :=
  cor_gapvalues_ge_set 1 2 (by decide) two_pos ω
    (by rw [(figure_conventions_levelNumber ω h2 h52).2.2.1]; decide) s hs hrange i

/-- Figure `fig:heavy-set`, `(α, β, ω) = (3, 2, 17/3)`: `⌊ωα⌋ = 17`, `⌊ωβ⌋ = ⌊34/3⌋ = 11`,
`N = 17 + 11 + 1 = 29`, `D = 9 + 4 = 13` and `N = qD + s` with `q = 2`, `s = 3`. -/
theorem figure_heavy_levelNumber :
    ⌊(17 / 3 : ℝ) * ((3 : ℕ) : ℝ)⌋ = 17 ∧ ⌊(17 / 3 : ℝ) * ((2 : ℕ) : ℝ)⌋ = 11 ∧
      (⌊(17 / 3 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(17 / 3 : ℝ) * ((2 : ℕ) : ℝ)⌋ + 1).toNat = 29 ∧
      3 ^ 2 + 2 ^ 2 = 13 ∧
      (⌊(17 / 3 : ℝ) * ((3 : ℕ) : ℝ)⌋ + ⌊(17 / 3 : ℝ) * ((2 : ℕ) : ℝ)⌋ + 1).toNat =
        2 * (3 ^ 2 + 2 ^ 2) + 3 := by
  have h17 : ⌊(17 / 3 : ℝ) * ((3 : ℕ) : ℝ)⌋ = 17 := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  have h11 : ⌊(17 / 3 : ℝ) * ((2 : ℕ) : ℝ)⌋ = 11 := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  have hN := levelNumber_eq (n := 29) h17 h11 (by decide)
  exact ⟨h17, h11, hN, by decide, hN.trans (by decide)⟩

/-- Figure `fig:heavy-set`: the strip consists of the lattice points with level
`r = −11, …, 17`; these are the `N = 29` levels. -/
theorem figure_heavy_levels (z : ℤ × ℤ) :
    z ∈ acceptedPoints 3 2 (17 / 3) ↔ invariant 3 2 z ∈ Finset.Icc (-11) 17 :=
  mem_acceptedPoints_iff_Icc two_pos figure_heavy_levelNumber.2.1 figure_heavy_levelNumber.1 z

/-- Figure `fig:heavy-set`: `m = 5`. -/
theorem figure_heavy_m : mRep 3 2 (by decide) = 5 :=
  mRep_eq_of_mul_beta 3 2 _ 5 (by norm_num) (by decide)

/-- Figure `fig:heavy-set`: in the `m`-stepping parametrization `μ̂(x) = μ(m x)` the heavy
set is `H = {2, 3, 4}`: these classes are hit `q + 1 = 3` times, the other ten `q = 2`
times. -/
theorem figure_heavy_set (x : ZMod (3 ^ 2 + 2 ^ 2)) :
    ((Finset.Icc (-11 : ℤ) 17).filter (fun r => c_r 3 2 (by decide) r = 5 * x)).card =
      if x = 2 ∨ x = 3 ∨ x = 4 then 3 else 2 := by
  simp only [c_r_eq_mRep_mul, figure_heavy_m]
  revert x
  decide

end Examples

end CutAndProject
