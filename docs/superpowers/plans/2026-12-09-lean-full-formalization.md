# Full Lean Formalization of the Paper — Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Give every theorem, lemma, proposition, corollary, mathematical remark and worked example of `LaTeX/rational_cut_and_project_gap_periods.tex` a machine-checked Lean 4 statement. Today that holds for Theorems 3.1 and 6.1, Proposition 8.1 and Lemmas 4.1–4.4 and 4.6.

**Architecture:** Eleven new files next to `Basic.lean`, `Strip.lean` and `Irrational.lean`, which stay byte-identical. The core is a window engine (`Window.lean`): both period theorems for an arbitrary modulus `D`, unit `u`, first level `r0` and number `N` of levels, for every enumeration. `Levels.lean` and `Shifted.lean` lift it to lattice points (Corollary 7.8); `Farey.lean` and `GapValues.lean` prove Corollary 7.11; `Corollaries.lean`, `Remarks.lean`, `Euclidean.lean`, `Dichotomy.lean` and `Examples.lean` cover the rest. All 194 new declarations are fixed in advance in a statement skeleton that type-checks.

**Tech Stack:** Lean 4 `v4.29.1`, Mathlib `v4.29.1` (commit `5e932f97dd25535344f80f9dd8da3aab83df0fe6`), Lake. Python 3 standard library for the check script.

**Spec:** Three files; executors read all three.

- `LaTeX/rational_cut_and_project_gap_periods.tex` — the paper, with the proofs to formalize.
- `LaTeX/statements_compendium.tex` — every formal statement verbatim, same numbering.
- `docs/superpowers/plans/2026-12-09-lean-full-formalization/Skeleton.lean` — the Lean statements. Binding.

## Global Constraints

- Work on the local branch `lean-full-formalization`, in the main working tree and not in a git worktree: the Mathlib build cache `Lean/CutAndProject/.lake` (12 GB, git-ignored) exists only there. No push, tag, release or aiXiv update without Dirk's explicit go.
- `Basic.lean` (2862 lines), `Irrational.lean` (896 lines) and `Strip.lean` (863 lines) have zero diff against `main`. Table 1 of the paper pins their line numbers. If a `private` lemma of these files is needed, prove it again in the new file.
- `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are unchanged.
- At the end of every task: `lake build` succeeds, the task's file compiles with no warning, no `sorry`, and its theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Forbidden: `sorry`, `admit`, `native_decide`, `axiom`. Allowed: `decide`, `decide +kernel`.
- Every statement of `Skeleton.lean` appears in its Lean file word for word. Whitespace may differ.
- If a statement turns out false, unprovable as stated or in need of another hypothesis: stop and report to Dirk. After his decision change `Skeleton.lean` and the Lean file in the same commit. Never weaken a statement silently.
- Extra helper declarations are allowed, `private` where possible. Theorems in `snake_case`, definitions in `camelCase`, as in the existing files.
- Docstrings are English and cite the paper's labels (`thm:main`, `cor:offset`, …), as in `Strip.lean`.
- The paper, the root `README.md` and `LaTeX/` stay untouched until Task 17, which needs Dirk's go.
- One local commit per task. Message in German, ASCII only, prefix `lean:`, as in `git log`. End it with the `Co-Authored-By` trailer the session prescribes.

## Review Focus

Failure modes that the Lean kernel does not catch. Each is pinned by statements of the skeleton or by the check script.

1. **A statement is weakened to make its proof go through.** Expected: the statement the paper makes. Pinned by `check.py statements` in every task; it compares each declaration with `Skeleton.lean`.
2. **A theorem about "every enumeration" is vacuous because no enumeration exists.** Expected: enumerations exist whenever the paper has a gap sequence. Pinned by `isWindowEnum_windowSeq`, `exists_isWindowSetEnum` (Tasks 2, 3), `exists_levels_enumeration`, `exists_levels_set_enumeration` (Task 4), `exists_shifted_enumeration`, `exists_shifted_set_enumeration` (Task 5), `cor_gapvalues_exists_farey` (Task 10), `exists_euclidean_enumeration`, `exists_euclidean_set_enumeration` (Task 13), `exists_enumeration_projectedSet`, `exists_enumeration_acceptedSet` (Task 14).
3. **A Lean definition differs from the object of the paper.** Expected: the same object. Pinned by `fareyConsecutive_iff`, `fareyConsecutive_of_det` (Task 7), `mem_acceptedPointsShifted_iff_strip`, `acceptedPointsShifted_zero`, `card_levels_shifted`, `levelCount_zero` (Task 5), `mRep_mul_beta` (Task 10), `orthProj_on_line`, `orthProj_residual_orthogonal`, `eq_orthProj_of_on_line_of_orthogonal`, `euclidDist_eq_dist` (Task 13), `acceptedPoints_eq_acceptedSet`, `tildeP_div` (Task 14), and by every example of Task 15, which evaluates the definitions on the numbers printed in the paper.
4. **Degenerate parameters: empty window (`N_t = 0`), `ω = 0`, `N = D`, slope `1`, `γ = γ'`.** Expected: the statements hold there without an extra hypothesis, or say what happens. Pinned by `IsWindowEnum.N_pos`, `IsWindowSetEnum.N_pos` (Task 2), `acceptedPointsShifted_eq_empty` (Task 5), `isMultisetPeriodOf_omega_zero`, `boundary_existsUnique`, `boundary_gap` (Task 11), `not_dvd_levelNumber_slope_one`, `exists_dvd_levelCount_slope_one` (Task 12), `gapBlockLt_of_gamma_eq`, `fareyGamma_eq_iff` (Task 8), `example_set_eq`, `example_offset_block` (Task 15; the second has `γ = γ' = 1`).
5. **An escape hatch or a changed pinned file slips in.** Expected: standard axioms only, the three old files unchanged. Pinned by `check.py axioms`, `check.py pins` in every task and `check.py final` in Task 16.

## Design Decisions

Made while writing the plan. Dirk can overrule each of them before execution starts.

1. **Scope.** All theorems, lemmas, propositions and corollaries; the mathematical content of the remarks; the worked examples. Out of scope: Remarks 3.4 and 7.14 (computational verification, empirical), the figures, Sections 1, 10 and 11 (prose, literature, open problem). Tasks 11, 12 and 15 (remarks and examples) can be struck without affecting the others, and so can Tasks 13 and 14 (Euclidean layer, dichotomy); a struck task's sections are then deleted from `Skeleton.lean`.
2. **General window engine.** Corollary 7.8 is not a special case of the existing theorems: the unshifted count `N` is never a multiple of `α + β` (Remark 7.9), a shifted count can be. So the period theorems are proved again for arbitrary `(D, u, r0, N)`, without the `(α, β, ω)`-bound sequences of `Basic.lean`.
3. **Farey sequences are self-contained.** Mathlib `v4.29.1` has none. `Farey.lean` proves the two facts the paper cites from Hardy–Wright (Theorems 28 and 30). No dependency on the companion repository `three-gap-theorem-lean`.
4. **Period lengths as predicates.** `IsMultisetPeriodOf α β S L` says that every nondecreasing enumeration of `S` has minimal gap period `L`; likewise `IsSetPeriodOf`. The corollaries about `λ` are stated with them.
5. **Euclidean distances.** An explicit `euclidDist` on `ℝ × ℝ`, with a bridge lemma to Mathlib's `EuclideanSpace ℝ (Fin 2)`. Mathlib's own distance on `ℝ × ℝ` is the maximum metric.
6. **Size.** About 4,000 new lines are expected; the formalization roughly doubles (today 4,621 lines).
7. **Paper and README.** The Lean directory's `README.md` is updated in Task 16. The paper (Section 9, Table 1), the root `README.md` and a release are Task 17 and wait for Dirk's go.
8. **No git worktree.** A worktree would lack the git-ignored `.lake` directory and would have to fetch and build Mathlib again. The branch already keeps the work away from `main`.

---

## File Structure

All paths below `Lean/CutAndProject/`.

| File | Imports | Responsibility | Skeleton sections |
|---|---|---|---|
| `CutAndProject/Periods.lean` | `Strip` | Lemma 4.5; periods of sequences with arbitrary values; the sequence `i ↦ ⌊(i + k)/q⌋` | `periods` |
| `CutAndProject/Window.lean` | `Periods` | Window engine: model sequence, `s (i + N) = s i + D`, both period theorems for arbitrary `(D, u, r0, N)` | `window_model`, `window_period` |
| `CutAndProject/Levels.lean` | `Window` | Both period theorems for the lattice points with level in `[a, b]` | `levels` |
| `CutAndProject/Shifted.lean` | `Levels` | Corollary 7.8: the window `I_t`, the count `N_t` | `shifted` |
| `CutAndProject/Corollaries.lean` | `Periods` | `λ` as a predicate; Proposition 4.7, Theorem 5.1, Corollaries 6.2, 7.1–7.4, 7.6 | `corollaries` |
| `CutAndProject/Farey.lean` | `Mathlib` | Consecutive Farey fractions: `a'b − ab' = 1`, `b + b' > N`, existence | `farey` |
| `CutAndProject/GapValues.lean` | `Farey`, `Shifted` | Corollary 7.11, Remark 7.12 | `gap_defs`, `gap_core`, `gap_strip` |
| `CutAndProject/Remarks.lean` | `Shifted`, `Corollaries` | Remarks 3.2, 3.3, 5.4, 7.9; Section 2.5; Lemmas 4.3, 4.4 in the paper's notation | `remarks_a`, `remarks_b` |
| `CutAndProject/Euclidean.lean` | `Corollaries` | Orthogonal projection, Euclidean gap sequence (Sections 2.2, 2.4) | `euclidean` |
| `CutAndProject/Dichotomy.lean` | `Euclidean`, `Irrational` | Remark 8.2; Proposition 8.1 for every enumeration | `dichotomy` |
| `CutAndProject/Examples.lean` | `GapValues`, `Remarks` | Examples 5.2, 5.3, 6.3–6.5, 7.10, 7.13 | `examples` |
| `CutAndProject.lean` (modify) | — | One import line per new file | — |
| `README.md` (modify, Task 16) | — | Scope of the formalization | — |

Plan attachments, in `docs/superpowers/plans/2026-12-09-lean-full-formalization/`:

- `Skeleton.lean` — the 194 declarations, with `sorry`. Sections are delimited by `-- @begin <section>` and `-- @end <section>`. Not part of the Lake package.
- `check.py` — `statements`, `axioms`, `pins`, `final`. Usage is in its docstring.
- `bruteforce.py` — the numerical check of the general statements quoted in the Execution Notes. No task needs it.

Every new file has this frame, in the style of `Strip.lean`:

```lean
import CutAndProject.<dependency>

/-!
# <Title>

<What the file proves, with the labels of the paper.>
-/

namespace CutAndProject

<declarations>

end CutAndProject
```

## Coverage

"Done" means: already in `Basic.lean`, `Strip.lean` or `Irrational.lean`. The rows for Examples 5.2 to 7.13, Remark 5.4, Corollary 7.3, Remarks 7.7, 7.9 and 7.12 and the lead-in of Section 7.3 were brought up to date on 2026-12-10 with the statements added after the run (see the note "Added after the run" under Execution Notes); the other rows show the plan as it was executed. The complete list of statements is in `Lean/CutAndProject/README.md`.

| Paper | Lean | Task |
|---|---|---|
| §2.1, eq. `eq:points` | `acceptedPoints` | done |
| §2.2, projection matrix, `p_x`, order by `p̃` | `orthProj`, `orthProj_on_line`, `orthProj_residual_orthogonal`, `eq_orthProj_of_on_line_of_orthogonal`, `orthProj_fst`, `orthProj_toPlane_fst`, `orthProj_toPlane`, `monotone_orthProj_fst_iff` | 13 |
| §2.3, multiset convention: zero gaps | `exists_zero_gap_iff`, `enumeration_fibre_ordConnected`, `ncard_enumeration_fibre`, `ncard_zero_gaps_add_one` | 11 |
| §2.4, enumeration exists, unique up to a shift | `exists_strip_enumeration`, `exists_shift_of_monotone`; general: `exists_equiv_of_fibre_ncard` | done / 2 |
| §2.4 and §6.1, unbounded in both directions | `ptilde_acceptedPoints_unbounded` | 11 |
| §2.4, Euclidean gap sequence has the same period | `euclidDist_orthProj`, `main_theorem_euclidean`, `set_main_theorem_euclidean` | 13 |
| Def. 2.1 `def:period` | `HasPeriodLength`; any value type: `HasPeriodLengthOf` | done / 1 |
| §2.5, `ω = 0` | `acceptedPoints_zero`, `ptilde_mul_direction`, `gap_omega_zero`, `isMultisetPeriodOf_omega_zero`, `two_le_sq_add_sq`, `levelNumber_omega_zero` | 11 |
| Thm. 3.1 `thm:main` | `main_theorem_strip`; `isMultisetPeriodOf_iff` | done / 6 |
| Rem. 3.2 `rem:N` | `card_levels`, `invariant_image_acceptedPoints` | 11 |
| Rem. 3.3 `rem:D` | `ptilde_image_level`, `euclidDist_direction_sq` | 11 / 13 |
| Rem. 3.4 | out of scope (computation) | — |
| §4.1–4.2, eq. `eq:r_range`, `eq:solution`, `eq:residue` | `mem_acceptedPoints_iff`, `ptilde_cast_eq_c_r`, `exists_point_of_residue`; `mem_acceptedPoints_iff_levels`; constant along a track: `invariant_add_direction`; the integrality condition as an equivalence: `dvd_iff_intCast_eq_c_r` | done / 4 / 11 |
| §4.2, eq. `eq:Pr` | `ptilde_image_level` | 11 |
| Lem. 4.1, Cor. 4.2 | `coprime_alpha_D`, `coprime_beta_D`, `residue_bijection`; with `c_r`: `c_r_eq_residue_bijection` | done / 11 |
| Lem. 4.3 `lem:nonuniform` | `residue_distribution_unit`; paper's notation: `residue_distribution_levels`, `non_uniform_residue_distribution_levels` | done / 11 |
| Lem. 4.4 `lem:uniform` | `uniform_residue_distribution_unit`; `uniform_residue_distribution_levels` | done / 11 |
| Lem. 4.5 `lem:minperiod_divides_periods` | `hasPeriodLength_dvd_of_isPeriod`; any value type: `hasPeriodLengthOf_dvd_of_isPeriodOf`; step of the proof (the shifts that fix a sequence form a subgroup of `ℤ`): `exists_addSubgroup_shift_fixes` | 1 |
| Lem. 4.6 `lem:cyclic_interval_stabilizer` | `cyclic_interval_stabilizer_trivial`; steps of the proof (`x₀ ∈ H`, `x₀ − 1 ∉ H`, `x₀` the only such element): `cyclic_interval_left_end`, `eq_left_end_of_pred_not_mem` | done / 3 |
| Prop. 4.7 `prop:generic_period` | `prop_generic_period`; any window: `window_main_theorem`; steps of the proof: the list `v_0 ≤ … ≤ v_{N−1}` (`residueList_length`, `windowV_lt`, `windowV_le_windowV`), the model `kD + v_j` (`windowSeq_mul_add`, `IsWindowEnum.exists_shift_eq_windowSeq`), `p̃_s^{(i+N)} = p̃_s^{(i)} + D` (`IsWindowEnum.add_N`), `N` is a period (`IsWindowEnum.isPeriod_gap`), `N` consecutive gaps sum to `D` (`sum_gapBlock`), `IsWindowEnum.sigma_of_period`, `eq_zero_of_count_hits_unit_invariant`; for lattice points: `ptilde_enumeration_eq_windowSeq`, `ptilde_enumeration_add_N`, `isPeriod_gap_levels` | 6 / 2 / 3 / 4 / 8 |
| Thm. 5.1 `thm:degenerate` | `thm_degenerate`; "each integer `N/D` times": `ptilde_enumeration_eq_ediv`; multiplicity `N/D`: `card_accepted_fibre_of_dvd`; gap pattern `0, …, 0, 1`: `gap_ediv_eq_ite`, `IsWindowEnum.exists_shift_gap_eq_ite`, `ptilde_enumeration_gap_of_dvd` | 6 / 4 / 1 / 3 / 11 |
| Ex. 5.2, 5.3 | `example_degenerate_levelNumber`, `example_degenerate`, `example_degenerate_gaps`, `example_degenerate2_levelNumber`, `example_degenerate2` | 15 |
| Rem. 5.4 `rem:boundary` | `boundary_existsUnique`, `boundary_gap`; `λ_multiset = 1`: `multiset_period_eq_one_of_eq` | 11 / 6 |
| Thm. 6.1 `thm:setperiod` | `set_main_theorem_strip`; `isSetPeriodOf_iff`; steps of the proof (`N < D`: no multiplicity above one; `N ≥ D`: every integer is a projected value): `accepted_fibre_subsingleton_of_lt`, `image_ptilde_acceptedPoints_of_ge` | done / 6 / 11 |
| Cor. 6.2 `cor:setlemultiset` | `cor_setlemultiset`; step of the proof, `λ_set ∈ {1, λ_multiset}`: `set_period_eq_one_or_eq_multiset` | 6 |
| Ex. 6.3, 6.4, 6.5 | `example_set_lt_levelNumber`, `example_set_lt`, `example_set_eq_levelNumber`, `example_set_eq`, `example_set_gt_levelNumber`, `example_set_gt`, `example_set_gt_levels`, `_values`, `_set_gaps`, `_m`, `_heavy`, `_light`, `_counts`, `_preimages`, `_stabilizer`, `_window_count`, `_block`, `_block_sum` | 15 |
| Cor. 7.1 `cor:finite` | `cor_finite`, `cor_finite_set` | 6 |
| Cor. 7.2 `cor:omega1` | `cor_omega1` | 6 |
| Cor. 7.3 `cor:small_omega` | `cor_small_omega`; the steps of its proof: `levelNumber_lt_of_lt_one`, `cor_small_omega_eq` | 6 |
| Cor. 7.4 `cor:medium_omega`, Rem. 7.5 | `cor_medium_omega`, `cor_medium_omega_sharp` | 6 |
| Cor. 7.6 `cor:large_omega`, Rem. 7.7 | `cor_large_omega`; the remark: `cor_large_omega_sharp`, `thm_degenerate`, `multiset_period_eq_one_of_eq` | 6 |
| eq. `eq:Nt` | `levelCount`, `card_levels_shifted`, `levelCount_zero` | 5 |
| Cor. 7.8 `cor:offset` | `main_theorem_shifted`, `set_main_theorem_shifted`, `acceptedPointsShifted_eq_empty` | 5 |
| Rem. 7.9 `rem:offset` | section `remarks_b` (25 statements) | 12 |
| Ex. 7.10 `ex:offset` | `example_offset_window`, `_levels`, `_levelCount`, `_m`, `_residues`, `_values`, `_periods`, `_block`, `_block_multiset`, `_gaps`, `_gaps_multiset` | 15 |
| eq. `eq:farey` (Hardy–Wright, Thm. 28, 30) | `FareyConsecutive.det_eq_one`, `FareyConsecutive.lt_den_add_den` | 7 |
| Section 7.3, lead-in (`m ∈ {1, …, D − 1}`) | `mRep`, `mRep_lt`, `mRep_pos`, `mRep_mem_Ioo` | 10 |
| Cor. 7.11 (a) `cor:gapvalues` | `exists_farey_of_unit`, `window_gap_values_lt`, `gapBlockLt_of_gamma_eq`, `cor_gapvalues_exists_farey`, `cor_gapvalues_lt_set`, `cor_gapvalues_lt_multiset` | 8, 9, 10 |
| Cor. 7.11 (b) | `window_gap_values_ge`, `window_set_gap_eq_one`, `window_ncard_Ico`, `cor_gapvalues_ge_set`, `cor_gapvalues_ge_multiset` | 8, 10 |
| Rem. 7.12 `rem:gapvalues` | `window_gap_range_lt`, `window_gap_range_ncard_le_three`, `window_gap_range_three_values` (the last two also as `…_multiset`), `window_gap_range_ncard_lt_three_iff`, `window_gap_range_ncard_eq_three_iff`, `fareyGamma_dvd_gcd_of_eq`, `fareyGamma_eq_iff`, `fareyGamma_eq_one_of_eq`, `fareyGamma_m`, `fareyGamma_sum`, `euclidDist_orthProj`, `cor_gapvalues_*_shifted`; for the lattice points: `mRep_coprime`, `rem_gapvalues_gamma_eq_iff`, `rem_gapvalues_range_*`, `rem_gapvalues_ncard_le_three_*`, `rem_gapvalues_three_values_*`, `rem_gapvalues_ncard_lt_three_iff_*`, `rem_gapvalues_ncard_eq_three_iff_*` | 8, 10, 13 |
| Ex. 7.13 `ex:gapvalues` | `example_gapvalues_levelNumber`, `_m`, `_farey`, `_between`, `_gammas`, `_levels`, `_block`, `_block_multiset`, `_residues`, `_order`, `_order_zero`, `_gaps`, `_order_zero_multiset`, `_gaps_multiset` | 15 |
| Rem. 7.14 | out of scope (computation) | — |
| Prop. 8.1 `prop:irrational` | `prop_irrational`, `tildeP_injOn_acceptedSet`; every enumeration: `no_period_of_irrational`; `orthProjReal_injective`, `no_period_euclidean_of_irrational`; signed position and order of the projected points (first sentences of the proof): `orthProjReal_eq_smul`, `orthProjReal_toPlane_eq_smul`, `orthProjReal_toPlane_fst_le_iff`; Steps 2 and 3 of the proof: `range_ell`, `ell_add_period_sub`, `projectedSet_add_period`, `window_inter_range_add_mem`, `eq_zero_of_window_inter_range_add_mem`, `sInternal_eq_zero_iff` | done / 14 |
| §8, density observation | `dense_internal_image`; the orbit `{−a m mod 1}` in `[0, 1)`: `dense_fract_orbit` | done / 14 |
| §8, footnote (`r = −β s`, the window `W`) | `invariant_eq_neg_mul_sInternal`, `sInternal_mem_W_iff`; `tildeP_div`, `acceptedPoints_eq_acceptedSet` | 14 |
| Rem. 8.2 `rem:dichotomy` | `period_dichotomy`, `period_dichotomy_multiset` | 14 |
| Figures 1 to 4 (parameter sets and the numbers of the captions) | `figure_construction_strip`, `figure_construction_points`; `figure_conventions_levelNumber`, `_levels`, `_m`, `_multiplicities`, `_block`, `_set_gaps`; `figure_tracks_levelNumber`, `_levels`; `figure_heavy_levelNumber`, `_levels`, `_m`, `_set` | 15 |

## Task Workflow

Every task runs the same cycle. Paths are relative to the repository root `cut-and-project/`.

```bash
CHECK=docs/superpowers/plans/2026-12-09-lean-full-formalization/check.py
```

- **Red.** Copy the task's skeleton sections into the file, add the import line to `Lean/CutAndProject/CutAndProject.lean`, build. The build succeeds and reports the stated number of warnings ``declaration uses `sorry` ``.
- **Green.** Replace every `sorry` by a proof, following the task's routes.
- **Verify.** All four commands give the stated output:

```bash
(cd Lean/CutAndProject && lake build 2>&1 | tail -n 1)        # Build completed successfully (… jobs).
(cd Lean/CutAndProject && lake lean CutAndProject/<File>.lean)       # no output
python3 $CHECK statements <sections>                             # last line: OK
python3 $CHECK axioms <sections> && python3 $CHECK pins         # last line of each: OK
```

`lake build` and `lake lean` apply the options of `lakefile.toml`, among them Mathlib's style linters (`weak.linter.mathlibStandardSet`) and `maxSynthPendingDepth = 3`. `lake env lean` does not, so it misses the linter warnings. Iterate on a proof with `lake lean CutAndProject/<File>.lean`.

- **Commit.** `git add` the files named in the task, then `git commit` with the task's message.

The routes name lemmas of the three existing files with their line. The Mathlib names in the routes exist in the pinned Mathlib (checked with `#check`).

---

### Task 1: `Periods.lean` — Lemma 4.5 and periods of real-valued sequences

**Files:**
- Create: `Lean/CutAndProject/CutAndProject/Periods.lean`
- Modify: `Lean/CutAndProject/CutAndProject.lean` (add `import CutAndProject.Periods`)

**Interfaces:**
- Consumes: `IsPeriod`, `HasPeriodLength` (`Basic.lean:498`, `:501`); `exists_shift_of_monotone` (`Strip.lean:377`); `isPeriod_shift` (`Strip.lean:411`) as a pattern.
- Produces: section `periods` — `hasPeriodLength_dvd_of_isPeriod`, `hasPeriodLength_unique`, `IsPeriodOf`, `HasPeriodLengthOf`, `isPeriodOf_iff_isPeriod`, `hasPeriodLengthOf_iff_hasPeriodLength`, `isPeriodOf_shift`, `isPeriodOf_comp_injective`, `hasPeriodLengthOf_comp_injective`, `exists_shift_eq_ediv`, `hasPeriodLength_gap_ediv`.

- [ ] **Step 1: Baseline.** Run `(cd Lean/CutAndProject && lake build 2>&1 | tail -n 1)`, `(cd Lean/CutAndProject && lake env lean ../../docs/superpowers/plans/2026-12-09-lean-full-formalization/Skeleton.lean 2>&1 | grep -c "declaration uses")` and `python3 $CHECK pins`. Expected: `Build completed successfully`, `165`, `OK`.
- [ ] **Step 2: Red.** Create the file with section `periods`. Expected: 7 `sorry` warnings (two of the nine lemmas are proved by `Iff.rfl` in the skeleton).
- [ ] **Step 3: Green.** Routes:
  - `hasPeriodLength_dvd_of_isPeriod`: first `f (i + k * L) = f i` for `k : ℕ` by induction. Put `r := M % L`. If `0 < r`, then `r` is a period, because `i + M = i + r + (M / L) * L` (`Nat.mod_add_div`); minimality gives `L ≤ r`, against `Nat.mod_lt`. Hence `r = 0` (`Nat.dvd_of_mod_eq_zero`).
  - `hasPeriodLength_unique`: `le_antisymm` of the two minimality clauses.
  - `isPeriodOf_shift`, `isPeriodOf_comp_injective`, `hasPeriodLengthOf_comp_injective`: substitute `i ↦ i ± k`; `hg.eq_iff`.
  - `exists_shift_eq_ediv`: `exists_shift_of_monotone` for `s` and `t := fun i => i / (q : ℤ)`. `t` is monotone (`Int.ediv_le_ediv`); its fibre over `p` is `Set.Ico (p * q) (p * q + q)`, finite with `q` elements (`Int.card_Ico`, `Set.ncard_coe_finset`).
  - `hasPeriodLength_gap_ediv`: `q` is a period by `Int.add_mul_ediv_right`. For a period `L'` with `0 < L' < q` compare the indices `q − 1` and `q − 1 − L'`: the first gap is `1` (`Int.ediv_self`, `Int.ediv_eq_zero_of_lt`), the second is `0`.
- [ ] **Step 4: Verify** with `<File>` = `Periods`, `<sections>` = `periods`.
- [ ] **Step 5: Commit.** `git add Lean/CutAndProject/CutAndProject/Periods.lean Lean/CutAndProject/CutAndProject.lean`; message `lean: Periods.lean - Lemma 4.5 und Perioden fuer beliebige Wertetypen`.

### Task 2: `Window.lean` — the model sequence of a window

**Files:**
- Create: `Lean/CutAndProject/CutAndProject/Window.lean`
- Modify: `Lean/CutAndProject/CutAndProject.lean` (add `import CutAndProject.Window`)

**Interfaces:**
- Consumes: `count_hits_unit` (`Basic.lean:248`); `blockSeq` and `blockSeq_monotone`, `blockSeq_fibre_finite`, `blockSeq_fibre_ncard` (`Strip.lean:444`–`:543`); `exists_shift_of_monotone` (`Strip.lean:377`); the proof of `exists_strip_enumeration` (`Strip.lean:787`–`:826`) as a pattern.
- Produces: section `window_model` — `blockSeq_add_N`, the structures `IsWindowEnum` and `IsWindowSetEnum`, `residueList`, `windowV`, `windowSeq`, `isWindowEnum_windowSeq`, `IsWindowEnum.N_pos`, `IsWindowSetEnum.N_pos`, `IsWindowEnum.add_N`, `exists_equiv_of_fibre_ncard`.

- [ ] **Step 1: Red.** Create the file with section `window_model`. Expected: 6 `sorry` warnings.
- [ ] **Step 2: Green.** Routes:
  - `blockSeq_add_N`: unfold; `Int.add_emod_right`, `Int.add_mul_ediv_right i 1`.
  - `isWindowEnum_windowSeq`: let `l := residueList D u r0 N`. It has length `N` (`Multiset.length_sort`, `Multiset.card_map`, `Multiset.card_range`), entries below `D` (`Multiset.mem_sort`, `Multiset.mem_map`, `ZMod.val_lt`) and is sorted (`Multiset.pairwise_sort`, `List.pairwise_iff_getElem`). So the three `blockSeq` lemmas apply. For the fibre count: the number of `k < N` with `windowV k = v` is `l.count v` (induction with `List.reverseRecOn`, `List.getD_append`, `List.count_append`), which is the number of `i < N` with `(u * (r0 + i)).val = v` (`Multiset.sort_eq`, `Multiset.coe_count`, `Multiset.count_map`). With `v = (p % D).toNat` this is the filter of `count_hits_unit` (`ZMod.val_injective`, `ZMod.intCast_mod`, `ZMod.val_cast_of_lt`).
  - `IsWindowEnum.N_pos`: for `N = 0` the fibre of `s 0` has `ncard = 0`, is finite and contains `0` (`Set.ncard_eq_zero`).
  - `IsWindowSetEnum.N_pos`: for `N = 0` the right side of `range_eq` is empty.
  - `IsWindowEnum.add_N`: `exists_shift_of_monotone` against `windowSeq`, then `blockSeq_add_N`.
  - `exists_equiv_of_fibre_ncard`: the construction of `exists_strip_enumeration` for an arbitrary type `X`: `Equiv.sigmaFiberEquiv`, `Equiv.sigmaCongrRight` with a chosen equivalence of the finite fibres (`Finite.card_eq`, `Nat.card_coe_set_eq`).
- [ ] **Step 3: Verify** with `Window`, `window_model`.
- [ ] **Step 4: Commit.** Files as created or modified; message `lean: Window.lean - Modellfolge fuer beliebige Fenster von Leveln`.

### Task 3: `Window.lean` — both period theorems for an arbitrary window

**Files:**
- Modify: `Lean/CutAndProject/CutAndProject/Window.lean` (append section `window_period`)

**Interfaces:**
- Consumes: Task 1 (`exists_shift_eq_ediv`, `hasPeriodLength_gap_ediv`), Task 2; `heavy_set_unit_is_cyclic_interval` (`Basic.lean:408`), `cyclic_interval_stabilizer_trivial` (`Basic.lean:464`), `uniform_residue_distribution_unit` (`Basic.lean:326`), `HasPeriodLength_const_one` (`Basic.lean:1964`); `hasPeriodLength_shift` (`Strip.lean:430`), `count_hits_unit_le_one`, `one_le_count_hits_unit` (`Strip.lean:616`, `:622`), `strictMono_surjective_int` (`Strip.lean:280`); the proofs of `set_sorted_unit_strictMono` and `range_set_sorted_unit` (`Strip.lean:628`–`:671`) as patterns.
- Produces: section `window_period` — `eq_zero_of_count_hits_unit_invariant`, `IsWindowEnum.sigma_of_period`, `IsWindowEnum.exists_shift_eq_ediv`, `window_main_theorem`, `IsWindowSetEnum.isWindowEnum`, `IsWindowEnum.isWindowSetEnum`, `window_set_main_theorem`, `exists_isWindowSetEnum`.

- [ ] **Step 1: Red.** Append the section. Expected: 8 `sorry` warnings.
- [ ] **Step 2: Green.** Routes:
  - `eq_zero_of_count_hits_unit_invariant`: with `q := N / D`, `r := N % D` one has `0 < r < D`. By `heavy_set_unit_is_cyclic_interval` at `x = u * y`, a residue `y` lies in the cyclic interval iff `count_hits_unit … (u * y) = q + 1`. Since `u * y + σ = u * (y + u⁻¹ * σ)`, the interval is invariant under `τ := u⁻¹ * σ`. `cyclic_interval_stabilizer_trivial` gives `τ = 0`.
  - `IsWindowEnum.sigma_of_period`: `c := s L − s 0 ≥ 0`. The map `i ↦ s (i + L) − s i` has zero increments by `hL`, so it is constant (`Int.induction_on`). Iterating gives `s (i + n * L) = s i + n * c`; `add_N` gives `s (i + n * N) = s i + n * D`. At `L * N` both apply: `N * c = L * D`. Take `σ := c.toNat`. The fibre over `p + c` is the fibre over `p` shifted by `L` (`Set.ncard_image_of_injective`); every residue is the cast of an integer (`ZMod.intCast_zmod_cast`).
  - `IsWindowEnum.exists_shift_eq_ediv`: all fibres have `N / D > 0` elements; `exists_shift_eq_ediv`.
  - `window_main_theorem`: if `D ∣ N`, the gaps are a shift of `hasPeriodLength_gap_ediv`. If not: `N` is a period by `add_N`; a period `L'` gives `σ` with `σ * N = L' * D` and `(σ : ZMod D) = 0`, so `D ∣ σ` (`ZMod.natCast_eq_zero_iff`), `σ = D * t`, `L' = t * N` with `t ≥ 1`.
  - `IsWindowSetEnum.isWindowEnum`, `IsWindowEnum.isWindowSetEnum`: counts are at most `1`; `Set.ncard_le_one`, `Set.ncard_pos`, `Monotone.strictMono_of_injective`.
  - `window_set_main_theorem`: `N < D`: previous lemma, `window_main_theorem`, `Nat.not_dvd_of_pos_of_lt`. `D ≤ N`: `range s = univ`, `strictMono_surjective_int`, `HasPeriodLength_const_one`.
  - `exists_isWindowSetEnum`: `windowSeq` for `N < D`, `id` for `D ≤ N`.
- [ ] **Step 3: Verify** with `Window`, `window_model window_period`.
- [ ] **Step 4: Commit.** Message `lean: Window.lean - Periodensaetze fuer beliebige Fenster`.

### Task 4: `Levels.lean` — lattice points with level in `[a, b]`

**Files:**
- Create: `Lean/CutAndProject/CutAndProject/Levels.lean`
- Modify: `Lean/CutAndProject/CutAndProject.lean` (add `import CutAndProject.Levels`)

**Interfaces:**
- Consumes: Tasks 2, 3; `invariant`, `ptilde` (`Strip.lean:68`, `:71`), `mem_acceptedPoints_iff`, `invariant_bounds_iff` (`:75`, `:89`), `invariant_bijOn` (`:202`), `card_fibre_of_level_interval` (`:238`); the proofs of `accepted_fibre_finite`, `ncard_accepted_fibre`, `image_ptilde_acceptedPoints`, `main_theorem_strip` (`:679`–`:781`) as patterns; `multiplier` (`Basic.lean:40`).
- Produces: section `levels` — `neZero_sq_add_sq`, `levels_fibre_finite`, `levels_fibre_ncard`, `image_ptilde_levels`, `isWindowEnum_of_enumeration`, `isWindowSetEnum_of_range`, `main_theorem_levels`, `set_main_theorem_levels`, `exists_levels_enumeration`, `exists_levels_set_enumeration`, `ptilde_enumeration_add_N`, `ptilde_enumeration_eq_ediv`, `mem_acceptedPoints_iff_levels`.

All statements take the set as `(S : Set (ℤ × ℤ)) (hS : ∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b)`. This lets the strip and the shifted strip be plugged in without rewriting under the subtype of an enumeration.

- [ ] **Step 1: Red.** Expected: 13 `sorry` warnings.
- [ ] **Step 2: Green.** Routes:
  - `neZero_sq_add_sq`: `α ^ 2 + β ^ 2 = 0` forces `α = β = 0`, against `Nat.coprime_zero_left`.
  - `levels_fibre_finite`, `levels_fibre_ncard`, `image_ptilde_levels`: as the three strip lemmas, with `hS` and `card_fibre_of_level_interval`.
  - `isWindowEnum_of_enumeration`: the steps `hinj`, `hfib`, `hsub` of `main_theorem_strip`; `Set.ncard_preimage_of_injective_subset_range`.
  - `main_theorem_levels`, `set_main_theorem_levels`: derive the instance with `neZero_sq_add_sq`, then `window_main_theorem`, `window_set_main_theorem`. No hypothesis `a ≤ b` is needed: an enumeration makes the window nonempty.
  - `exists_levels_enumeration`: `exists_equiv_of_fibre_ncard` with `X := {z // z ∈ S}`, `f := fun z => ptilde α β z.1` and `t := windowSeq …`; `0 < (b + 1 − a).toNat` from `hab`.
  - `exists_levels_set_enumeration`: `exists_isWindowSetEnum`, `image_ptilde_levels`.
  - `ptilde_enumeration_add_N`, `ptilde_enumeration_eq_ediv`: `IsWindowEnum.add_N`, `IsWindowEnum.exists_shift_eq_ediv`.
- [ ] **Step 3: Verify** with `Levels`, `levels`.
- [ ] **Step 4: Commit.** Message `lean: Levels.lean - Periodensaetze fuer Level-Intervalle [a, b]`.

### Task 5: `Shifted.lean` — Corollary 7.8

**Files:**
- Create: `Lean/CutAndProject/CutAndProject/Shifted.lean`
- Modify: `Lean/CutAndProject/CutAndProject.lean` (add `import CutAndProject.Shifted`)

**Interfaces:**
- Consumes: Task 4; `acceptedPoints` (`Strip.lean:63`).
- Produces: section `shifted` — `acceptedPointsShifted`, `levelCount`, `mem_acceptedPointsShifted_iff_levels`, `mem_acceptedPointsShifted_iff_strip`, `acceptedPointsShifted_zero`, `levelCount_zero`, `levelCount_nonneg`, `card_levels_shifted`, `acceptedPointsShifted_eq_empty`, `main_theorem_shifted`, `set_main_theorem_shifted`, `exists_shifted_enumeration`, `exists_shifted_set_enumeration`.

- [ ] **Step 1: Red.** Expected: 11 `sorry` warnings.
- [ ] **Step 2: Green.** Routes:
  - `mem_acceptedPointsShifted_iff_levels`: `Int.ceil_le`, `Int.le_floor`.
  - `mem_acceptedPointsShifted_iff_strip`: multiply by `β > 0` (`div_le_iff₀`, `le_div_iff₀`).
  - `levelCount_zero`: `Int.ceil_neg`.
  - `levelCount_nonneg`: `⌈t − ωβ⌉ ≤ ⌈t⌉ ≤ ⌊t⌋ + 1 ≤ ⌊t + ωα⌋ + 1` (`Int.ceil_le_floor_add_one`).
  - `card_levels_shifted`: the subtype is `Finset.Icc ⌈t − ωβ⌉ ⌊t + ωα⌋` (`Int.card_Icc`).
  - `acceptedPointsShifted_eq_empty`: `Finset.Icc_eq_empty`.
  - The four theorems: Task 4 with `a := ⌈t − ω * β⌉`, `b := ⌊t + ω * α⌋`; `b + 1 − a = levelCount α β ω t` by `ring`.
- [ ] **Step 3: Verify** with `Shifted`, `shifted`.
- [ ] **Step 4: Commit.** Message `lean: Shifted.lean - Korollar 7.8 (verschobenes Fenster)`.

### Task 6: `Corollaries.lean` — Corollary 6.2 and Section 7.1

**Files:**
- Create: `Lean/CutAndProject/CutAndProject/Corollaries.lean`
- Modify: `Lean/CutAndProject/CutAndProject.lean` (add `import CutAndProject.Corollaries`)

**Interfaces:**
- Consumes: Task 1 (`hasPeriodLength_unique`); `main_theorem_strip`, `exists_strip_enumeration`, `set_main_theorem_strip`, `exists_strip_set_enumeration` (`Strip.lean:758`–`:853`); `N_pos_concrete` (`Basic.lean:645`).
- Produces: section `corollaries` — `IsMultisetPeriodOf`, `IsSetPeriodOf`, `multisetPeriod`, `setPeriod`, `isMultisetPeriodOf_iff`, `isSetPeriodOf_iff`, `prop_generic_period`, `thm_degenerate`, `cor_setlemultiset`, `cor_finite`, `cor_finite_set`, `cor_omega1`, `cor_small_omega`, `cor_medium_omega`, `cor_medium_omega_sharp`, `cor_large_omega`.

`cor_medium_omega` is stated for `1 ≤ ω`; the paper has `1 < ω < 2`. The weaker hypothesis suffices.

- [ ] **Step 1: Red.** Expected: 12 `sorry` warnings.
- [ ] **Step 2: Green.** Routes:
  - The two `iff`: `←` is the strip theorem; `→` takes an enumeration from the existence theorem and uses `hasPeriodLength_unique`.
  - `cor_setlemultiset`: rewrite `Lm`, `Ls` with the two `iff`. `1 ≤ N`, `1 ≤ D`. Split into `N < D`, `N = D`, `D < N`, and on `D ∣ N`. Facts: `0 < N < D` gives `¬ D ∣ N`; `D ∣ N` and `D < N` give `2 ≤ N / D`.
  - `cor_omega1`: `N = α + β + 1` (`Int.floor_natCast`). `¬ D ∣ N`: for `(α, β) ≠ (1, 1)` one has `N < D`; for `(1, 1)`, `2 ∤ 3`.
  - `cor_small_omega`: `⌊ωα⌋ ≤ α − 1` (`Int.floor_lt`), same for `β`; `L ≤ N`.
  - `cor_medium_omega`, `cor_large_omega`: `Int.le_floor`.
  - `cor_medium_omega_sharp`: `⌊3/2⌋ = 1` by `Int.floor_eq_iff` and `norm_num`.
- [ ] **Step 3: Verify** with `Corollaries`, `corollaries`.
- [ ] **Step 4: Commit.** Message `lean: Corollaries.lean - Korollar 6.2 und Korollare 7.1 bis 7.6`.

### Task 7: `Farey.lean` — consecutive Farey fractions

**Files:**
- Create: `Lean/CutAndProject/CutAndProject/Farey.lean`
- Modify: `Lean/CutAndProject/CutAndProject.lean` (add `import CutAndProject.Farey`)

**Interfaces:**
- Consumes: Mathlib only. Independent of Tasks 1–6.
- Produces: section `farey` — `fareySet`, `FareyConsecutive`, `fareyConsecutive_iff`, `FareyConsecutive.det_eq_one`, `FareyConsecutive.lt_den_add_den`, `exists_fareyConsecutive`, `fareyConsecutive_of_det`.

- [ ] **Step 1: Red.** Expected: 5 `sorry` warnings.
- [ ] **Step 2: Green.** Write `a/b := q`, `a'/b' := q'` (numerator and reduced denominator). Routes:
  - A private core lemma gives both theorems: for `FareyConsecutive N q q'` there are integers `x`, `y` with `b * x − a * y = 1`, `N − b < y ≤ N`, `q'.num = x`, `q'.den = y`. Bezout (`Int.gcd_eq_gcd_ab`, `Rat.reduced`) gives one solution `(x₀, y₀)`; all solutions are `(x₀ + t * a, y₀ + t * b)`; pick `t` with `N − b < y ≤ N`. Then `y ≥ 1`, `r := x / y` satisfies `r − q = 1 / (b * y) > 0` and `r.den ≤ y ≤ N` (`Rat.den_dvd`). Consecutiveness gives `q' ≤ r`. If `q' < r`, then `r − q' ≥ 1 / (b' * y)` and `q' − q ≥ 1 / (b * b')`, so `1 / (b * y) ≥ (b + y) / (b * b' * y) > N / (b * b' * y) ≥ 1 / (b * y)`: contradiction. So `r = q'`, and `x`, `y` are coprime (`Rat.num_div_eq_of_coprime`, `Rat.den_div_eq_of_coprime`).
  - `exists_fareyConsecutive`: `fareySet N` is finite (image of `Finset.Icc 0 N ×ˢ Finset.Icc 1 N`). Take `q` as the maximum of its elements below `x` (contains `0`) and `q'` as the minimum of those above `x` (contains `1`). `x` itself is not an element, as `N < x.den`.
  - `fareyConsecutive_of_det`: for `r = c / d` strictly between, `c * b − a * d ≥ 1` and `a' * d − c * b' ≥ 1`, so `d = b * (a' * d − c * b') + b' * (c * b − a * d) ≥ b + b' > N`.
- [ ] **Step 3: Verify** with `Farey`, `farey`.
- [ ] **Step 4: Commit.** Message `lean: Farey.lean - Farey-Nachbarn (Hardy-Wright, Saetze 28 und 30)`.

### Task 8: `GapValues.lean` — definitions, `γ`-arithmetic, Corollary 7.11 (b)

**Files:**
- Create: `Lean/CutAndProject/CutAndProject/GapValues.lean`
- Modify: `Lean/CutAndProject/CutAndProject.lean` (add `import CutAndProject.GapValues`)

**Interfaces:**
- Consumes: Tasks 2, 3, 7; `one_le_count_hits_unit` (`Strip.lean:622`), `strictMono_surjective_int` (`:280`).
- Produces: section `gap_defs` — `gapBlock`, `fareyGamma`, `fareyGamma'`, `gapBlockLt`, `fareyGamma_pos`, `fareyGamma'_pos`, `fareyGamma_sum`, `fareyGamma_m`, `card_gapBlockLt`, `fareyGamma_eq_iff`, `fareyGamma_eq_one_of_eq`, `gapBlockLt_of_gamma_eq`, `exists_farey_of_unit`, `window_gap_values_ge`, `window_set_gap_eq_one`.

- [ ] **Step 1: Red.** Expected: 11 `sorry` warnings.
- [ ] **Step 2: Green.** Routes:
  - `fareyGamma_sum`, `fareyGamma_m`: `linear_combination` with `hF.det_eq_one`.
  - `card_gapBlockLt`, `gapBlockLt_of_gamma_eq`: `Multiset.card_add`, `Multiset.card_replicate`, `Multiset.replicate_add`; `omega` with `b ≤ N`, `b' ≤ N`, `N < b + b'`.
  - `fareyGamma_eq_iff`, `fareyGamma_eq_one_of_eq`: the argument of Remark `rem:gapvalues`. A common value divides `m` and `D`, hence `1`. Conversely `b'γ + bγ' = b + b'` with `γ, γ' ≥ 1` forces both to be `1`.
  - `exists_farey_of_unit`: `m := (u : ZMod D).val` is coprime to `D` (`ZMod.val_coe_unit_coprime`), `D ≥ 2`, so `0 < m < D` and `(m / D : ℚ).den = D > N` (`Rat.den_div_eq_of_coprime`); `exists_fareyConsecutive`.
  - `window_gap_values_ge`: every integer is a value of `s`. So each gap is `0` or `1`: a gap `≥ 2` would skip `s i + 1`. The `N` gaps of a block sum to `D` (`IsWindowEnum.add_N`, `Finset.sum_range_succ`). A multiset of `N` integers in `{0, 1}` with sum `D` is the stated one (`Multiset.induction_on`).
  - `window_set_gap_eq_one`: `range s = univ`, `strictMono_surjective_int`.
- [ ] **Step 3: Verify** with `GapValues`, `gap_defs`.
- [ ] **Step 4: Commit.** Message `lean: GapValues.lean - Definitionen und Korollar 7.11 (b)`.

### Task 9: `GapValues.lean` — Corollary 7.11 (a) for an arbitrary window

**Files:**
- Modify: `Lean/CutAndProject/CutAndProject/GapValues.lean` (append section `gap_core`)

**Interfaces:**
- Consumes: Task 8; `IsWindowSetEnum.isWindowEnum`, `IsWindowEnum.add_N` (Tasks 2, 3).
- Produces: section `gap_core` — `window_gap_values_lt`.

This is the longest proof of the plan. It follows the paper's proof of Corollary 7.11 (a). Split it into private lemmas, one per step.

- [ ] **Step 1: Red.** Expected: 1 `sorry` warning.
- [ ] **Step 2: Green.** Notation: `m := (u : ZMod D).val`, `a/b := q`, `a'/b' := q'`, `γ := fareyGamma m D q`, `γ' := fareyGamma' m D q'`. Known: `γ, γ' > 0`; `b, b' ≤ N < b + b'`; `(γ : ZMod D) = u * b` and `(γ' : ZMod D) = −(u * b')` (cast the definitions; `ZMod.natCast_zmod_val`, `ZMod.natCast_self`). Route:
  1. *Index.* For every `i` there is exactly one `j < N` with `(s i : ZMod D) = u * (r0 + j)`: existence from `hs.range_eq`, uniqueness because `u` is a unit and `N < D`. Choose `J : ℤ → ℕ` accordingly.
  2. *Predicted gap.* `h j := γ` if `j + b < N`; `γ'` if `b' ≤ j`; `γ + γ'` otherwise. The first two cases exclude each other. The successor index `j + b`, `j − b'`, `j + b − b'` is below `N` and its residue is `u * (r0 + j) + h j`.
  3. *Upper bound.* `s i + h (J i)` has a hit residue, so it is `s i'` with `i < i'`. Hence `s (i + 1) − s i ≤ h (J i)`.
  4. *`J` is injective on a block.* If `J i = J i'` and `i < i'`, then `D ∣ s i' − s i`, so `s i' ≥ s i + D = s (i + N)` and `i' ≥ i + N`. So `k ↦ J (i₀ + k)` is a bijection of `Finset.range N` (`Finset.card_image_of_injOn`, `Finset.eq_of_subset_of_card_le`).
  5. *Sums.* The `N` gaps of a block sum to `D`. The `N` values `h (J (i₀ + k))` sum to `(N − b) γ + (N − b') γ' + (b + b' − N)(γ + γ') = b'γ + bγ' = D` (`fareyGamma_sum`).
  6. *Equality.* Termwise `≤` with equal sums gives termwise equality (`Finset.sum_eq_sum_iff_of_le`).
  7. *Multisets.* `gapBlock s i₀ N` is the image of `Multiset.range N` under `h ∘ J ∘ (i₀ + ·)`, which is the image under `h`, which is `gapBlockLt` (split `range N` into `[0, N − b)`, `[N − b, b')`, `[b', N)`; `Multiset.filter_add_not`, `Multiset.map_congr`, `Multiset.map_const'`).
- [ ] **Step 3: Verify** with `GapValues`, `gap_defs gap_core`.
- [ ] **Step 4: Commit.** Message `lean: GapValues.lean - Korollar 7.11 (a) fuer beliebige Fenster`.

### Task 10: `GapValues.lean` — Remark 7.12 and the corollary for strips

**Files:**
- Modify: `Lean/CutAndProject/CutAndProject/GapValues.lean` (append section `gap_strip`)

**Interfaces:**
- Consumes: Tasks 4, 5, 8, 9; `multiplier`, `beta_unit` (`Basic.lean:40`, `:34`), `c_r_eq_multiplier_mul_r` (`Basic.lean:2523`).
- Produces: section `gap_strip` — `window_gap_range_lt`, `window_gap_range_ncard_le_three`, `window_gap_range_ncard_eq_three_iff`, `mRep`, `mRep_mul_beta`, `mRep_eq_of_mul_beta`, `cor_gapvalues_exists_farey`, and twelve wrappers `cor_gapvalues_{lt,ge}_{set,multiset}{_levels,,_shifted}`.

- [ ] **Step 1: Red.** Expected: 18 `sorry` warnings.
- [ ] **Step 2: Green.** Routes:
  - `window_gap_range_lt`: gap `i` is the first entry of the block starting at `i`; membership in `gapBlockLt` by `Multiset.mem_add`, `Multiset.mem_replicate`. The count `b + b' − N` is positive.
  - `window_gap_range_ncard_le_three`: neighbours from `exists_farey_of_unit`; the range is a subset of `{γ, γ', γ + γ'}` (`Set.ncard_le_ncard`, `Set.ncard_insert_le`).
  - `window_gap_range_ncard_eq_three_iff`: `γ + γ'` differs from `γ` and from `γ'`; case analysis.
  - `mRep_mul_beta`: unfold `mRep`, `multiplier`; `ZMod.natCast_zmod_val`, `ZMod.coe_unitOfCoprime`, `Units.inv_mul`.
  - `mRep_eq_of_mul_beta`: cancel the unit `β`; `ZMod.val_cast_of_lt`.
  - Level wrappers: `isWindowSetEnum_of_range` or `isWindowEnum_of_enumeration`, then Tasks 8, 9. For the multiset convention with `N < D` convert with `IsWindowEnum.isWindowSetEnum`.
  - Strip wrappers: `mem_acceptedPoints_iff_levels` with `a := −⌊ω * β⌋`, `b := ⌊ω * α⌋`. Shifted wrappers: `mem_acceptedPointsShifted_iff_levels`.
- [ ] **Step 3: Verify** with `GapValues`, `gap_defs gap_core gap_strip`.
- [ ] **Step 4: Commit.** Message `lean: GapValues.lean - Bemerkung 7.12 und Korollar 7.11 fuer Streifen`.

### Task 11: `Remarks.lean` — Remarks 3.2, 3.3, 5.4 and Section 2.5

**Files:**
- Create: `Lean/CutAndProject/CutAndProject/Remarks.lean`
- Modify: `Lean/CutAndProject/CutAndProject.lean` (add `import CutAndProject.Remarks`)

**Interfaces:**
- Consumes: Tasks 4, 6; `ptilde_cast_eq_c_r`, `exists_point_of_residue` (`Strip.lean:122`, `:153`), `card_filter_Icc_c_r` (`:218`), `invariant_bounds_iff` (`:89`); `residue_distribution_unit`, `uniform_residue_distribution_unit` (`Basic.lean:287`, `:326`), `count_hits_D` (`:65`), `count_hits_unit_eq_count_hits` (`:257`), `c_r` (`:2513`).
- Produces: section `remarks_a` — `card_levels`, `invariant_image_acceptedPoints`, `ptilde_image_level`, `residue_distribution_levels`, `uniform_residue_distribution_levels`, `acceptedPoints_zero`, `gap_omega_zero`, `isMultisetPeriodOf_omega_zero`, `boundary_existsUnique`, `boundary_gap`.

- [ ] **Step 1: Red.** Expected: 10 `sorry` warnings.
- [ ] **Step 2: Green.** Routes:
  - `card_levels`: `invariant_bounds_iff`, `Int.card_Icc`.
  - `invariant_image_acceptedPoints`: `⊇`: for a level `r` take `p := (c_r α β h r).val` and `exists_point_of_residue`.
  - `ptilde_image_level`: `⊆` by `ptilde_cast_eq_c_r` and `ZMod.intCast_eq_intCast_iff_dvd_sub`; `⊇` by `exists_point_of_residue`.
  - The two distribution lemmas: `card_filter_Icc_c_r`, then the lemma of `Basic.lean`.
  - `acceptedPoints_zero`: the invariant is `0`, so `αx = βy`; coprimality gives `β ∣ x` (`IsCoprime.dvd_of_dvd_mul_left`).
  - `gap_omega_zero`: `ptilde_enumeration_add_N` with `a = b = 0`.
  - `boundary_existsUnique`: the fibre has `ncard = 1` (`count_hits_D`, `Set.ncard_eq_one`).
  - `boundary_gap`: `ptilde_enumeration_eq_ediv` with `N / D = 1`.
- [ ] **Step 3: Verify** with `Remarks`, `remarks_a`.
- [ ] **Step 4: Commit.** Message `lean: Remarks.lean - Bemerkungen 3.2, 3.3, 5.4 und Abschnitt 2.5`.

### Task 12: `Remarks.lean` — Remark 7.9

**Files:**
- Modify: `Lean/CutAndProject/CutAndProject/Remarks.lean` (append section `remarks_b`)

**Interfaces:**
- Consumes: Task 5 (`levelCount`); `count_hits_unit` (`Basic.lean:248`).
- Produces: section `remarks_b` — `count_hits_unit_shift`, `levelCount_eq_or`, `exists_levelCount_eq_floor`, `exists_levelCount_eq_floor_add_one`, `exists_levelCount_eq_zero_iff`, `levelNumber_range`, `gcd_add_sq`, `add_dvd_add_sq_iff`, `exists_levelNumber_eq_D`, `not_dvd_levelNumber_slope_one`, `exists_dvd_levelCount_slope_one`.

- [ ] **Step 1: Red.** Expected: 11 `sorry` warnings.
- [ ] **Step 2: Green.** Routes:
  - `levelCount_eq_or`: with `x := t − ωβ`, `w := ω(α + β)`: `⌊w⌋ + ⌈x⌉ − 1 ≤ ⌊x + w⌋ ≤ ⌊w⌋ + ⌈x⌉` (`Int.le_floor`, `Int.floor_le`, `Int.lt_floor_add_one`, `Int.ceil_lt_add_one`, `Int.le_ceil`).
  - Witnesses: `t := ωβ + (1 − Int.fract w) / 2` for `⌊w⌋`; `t := ωβ` for `⌊w⌋ + 1`.
  - `levelNumber_range`, `→`: if `n = j(α + β)`, compare `ω` with `j`. `ω ≥ j` gives `N ≥ j(α + β) + 1`; `ω < j` gives `N ≤ j(α + β) − 1`.
  - `levelNumber_range`, `←`: `g c := c / β + c / α` in `ℕ`. For `ω := c / (αβ)`, `⌊ωα⌋ = c / β` and `⌊ωβ⌋ = c / α` (`Int.floor_eq_iff`). `g 0 = 0`; `g (c + 1) ≤ g c + 2`, with equality only if `αβ ∣ c + 1` (`Nat.succ_div`, coprimality), and then `g (c + 1)` is a multiple of `α + β`. Take the least `c` with `n − 1 ≤ g c` (`Nat.find`). If `n − 1 < g c`, the last step was a jump by `2` and `g c = n` is a multiple of `α + β`: contradiction.
  - `gcd_add_sq`: `α² + β² = (α + β)² − 2αβ` and `α + β` is coprime to `αβ` (`Nat.Coprime.mul_right`, `Nat.Coprime.gcd_mul_right_cancel_right`).
  - `exists_dvd_levelCount_slope_one`: `ω = 3/4`, `t = 1/2` gives the count `2`.
- [ ] **Step 3: Verify** with `Remarks`, `remarks_a remarks_b`.
- [ ] **Step 4: Commit.** Message `lean: Remarks.lean - Bemerkung 7.9`.

### Task 13: `Euclidean.lean` — orthogonal projection and Euclidean gaps

**Files:**
- Create: `Lean/CutAndProject/CutAndProject/Euclidean.lean`
- Modify: `Lean/CutAndProject/CutAndProject.lean` (add `import CutAndProject.Euclidean`)

**Interfaces:**
- Consumes: Task 1 (`HasPeriodLengthOf`, `hasPeriodLengthOf_comp_injective`), Task 6 (`multisetPeriod`, `setPeriod`); the four strip theorems (`Strip.lean:758`–`:853`).
- Produces: section `euclidean` — `toPlane`, `orthProj`, `euclidDist`, `euclidDist_eq_dist`, `orthProj_on_line`, `orthProj_residual_orthogonal`, `eq_orthProj_of_on_line_of_orthogonal`, `orthProj_toPlane_fst`, `orthProj_toPlane`, `euclidDist_direction_sq`, `euclidDist_orthProj`, `monotone_orthProj_fst_iff`, `main_theorem_euclidean`, `set_main_theorem_euclidean`, `exists_euclidean_enumeration`, `exists_euclidean_set_enumeration`.

The order along the line `f` is the order of the first coordinate: `β > 0`, so the line is not vertical. This is the paper's `p_x`.

- [ ] **Step 1: Red.** Expected: 13 `sorry` warnings.
- [ ] **Step 2: Green.** Routes:
  - Algebraic lemmas: `field_simp`, `ring`; `D > 0` from `hβ`.
  - `euclidDist_eq_dist`: `EuclideanSpace.dist_eq`, `Fin.sum_univ_two`, `Real.dist_eq`.
  - `euclidDist_orthProj`: by `orthProj_toPlane` the difference is `((p̃ z − p̃ w) / D) • (β, α)`; `Real.sqrt_sq_eq_abs`.
  - `main_theorem_euclidean`: the Euclidean gap is `(δ i : ℝ) / √D`, since `δ i ≥ 0`. Apply `hasPeriodLengthOf_comp_injective` with `n ↦ (n : ℝ) / √D`, then `main_theorem_strip`.
  - `set_main_theorem_euclidean`: choose accepted `z i` with `g i = orthProj α β (toPlane (z i))` and put `s i := ptilde α β (z i)`. `(g i).1 = β * s i / D` makes `s` strictly increasing with range `ptilde α β '' acceptedPoints α β ω`. Then as before with `set_main_theorem_strip`.
  - Existence: the strip enumerations, with `monotone_orthProj_fst_iff`.
- [ ] **Step 3: Verify** with `Euclidean`, `euclidean`.
- [ ] **Step 4: Commit.** Message `lean: Euclidean.lean - Orthogonalprojektion und euklidische Luecken`.

### Task 14: `Dichotomy.lean` — Remark 8.2

**Files:**
- Create: `Lean/CutAndProject/CutAndProject/Dichotomy.lean`
- Modify: `Lean/CutAndProject/CutAndProject.lean` (add `import CutAndProject.Dichotomy`)

**Interfaces:**
- Consumes: Tasks 1, 6, 13; `Irrational.lean`: `tildeP` (`:30`), `acceptedSet` (`:39`), `tildeP_injective` (`:43`), `projectedSet` (`:535`), `enumerate` (`:539`), `ell`, `gap`, `IsGapPeriod` (`:594`–`:602`), `ell_strictMono` (`:606`), `prop_irrational` (`:879`), `tildeP_injOn_acceptedSet` (`:892`); `exists_shift_of_strictMono` (`Strip.lean:299`, any ordered value type).
- Produces: section `dichotomy` — `orthProjReal`, `orthProjReal_div`, `mem_acceptedSet_iff_strip`, `acceptedPoints_eq_acceptedSet`, `tildeP_div`, `exists_coprime_of_not_irrational`, `set_main_theorem_slope`, `main_theorem_slope`, `orthProjReal_injective`, `euclidDist_orthProjReal`, `no_period_of_irrational`, `exists_period_of_rational`, `exists_enumeration_projectedSet`, `exists_enumeration_acceptedSet`, `period_dichotomy`, `period_dichotomy_multiset`, `no_period_euclidean_of_irrational`.

Inside `namespace CutAndProject` the predicate is written `Irrational a` and the definitions of the file `Irrational.acceptedSet a ω`; the skeleton shows that both resolve.

- [ ] **Step 1: Red.** Expected: 16 `sorry` warnings.
- [ ] **Step 2: Green.** Routes:
  - `mem_acceptedSet_iff_strip`, `acceptedPoints_eq_acceptedSet`, `tildeP_div`: unfold, then `linarith` or `field_simp`.
  - `exists_coprime_of_not_irrational`: `a = (q : ℝ)` for a positive `q : ℚ`; `α := q.num.toNat`, `β := q.den` (`Rat.reduced`, `Rat.num_pos`, `Rat.num_div_den`).
  - `no_period_of_irrational`: `Irrational.ell` is strictly increasing with range `projectedSet` (`Subtype.range_coe`, `OrderIso.surjective`). `exists_shift_of_strictMono` gives `s i = ell (i + k)`. A period of the gaps of `s` is an `IsGapPeriod` (`isPeriodOf_shift`), against `prop_irrational`.
  - `set_main_theorem_slope`: every `s i` is `p / β` with `p` in `ptilde α β '' acceptedPoints α β ω`. Choose `s₀ : ℤ → ℤ` with `s i = s₀ i / β`; `set_main_theorem_strip`; `hasPeriodLengthOf_comp_injective` with `n ↦ (n : ℝ) / β`.
  - `main_theorem_slope`: transport `e` along `acceptedPoints_eq_acceptedSet` (`Equiv.setCongr`), `main_theorem_strip`.
  - `exists_enumeration_acceptedSet`, irrational case: `Equiv.Set.imageOfInjOn` composed with `enumerate`.
  - `period_dichotomy`, `period_dichotomy_multiset`: cases on `Irrational a`.
  - `no_period_euclidean_of_irrational`: as `set_main_theorem_euclidean`, with `euclidDist_orthProjReal`.
- [ ] **Step 3: Verify** with `Dichotomy`, `dichotomy`.
- [ ] **Step 4: Commit.** Message `lean: Dichotomy.lean - Bemerkung 8.2 (Perioden-Dichotomie)`.

### Task 15: `Examples.lean` — the worked examples

**Files:**
- Create: `Lean/CutAndProject/CutAndProject/Examples.lean`
- Modify: `Lean/CutAndProject/CutAndProject.lean` (add `import CutAndProject.Examples`)

**Interfaces:**
- Consumes: Tasks 4–6, 8–12; `c_r` (`Basic.lean:2513`), `count_hits_unit_multiplier_eq_c_r_count` (`Basic.lean:2543`), `card_filter_Icc_c_r` (`Strip.lean:218`).
- Produces: section `examples` — three `NeZero` instances and 23 theorems in `namespace Examples`.

- [ ] **Step 1: Red.** Expected: 23 `sorry` warnings.
- [ ] **Step 2: Green.** Techniques, all tried on the pinned toolchain unless marked:
  - Floors: `norm_num` for integer products; `Int.floor_eq_iff` or `Int.ceil_eq_iff` followed by `norm_num` for `3/2`, `−7/4`, `11/4`.
  - Periods: `isMultisetPeriodOf_iff`, `isSetPeriodOf_iff` for the strip. For the shifted window unfold the predicate and apply `main_theorem_shifted`, `set_main_theorem_shifted`.
  - `mRep`: `mRep_eq_of_mul_beta`, with `decide` for the equation in `ZMod`.
  - `c_r`: rewrite it as `(mRep α β h : ZMod D) * r`, insert the value of `mRep`, then `decide`. `decide` works over `ZMod (3 ^ 2 + 4 ^ 2)`.
  - `example_gapvalues_farey`: `fareyConsecutive_of_det`; `norm_num` evaluates `Rat.num` and `Rat.den` of `3 / 5` and `2 / 3`.
  - Gap blocks: the wrappers of Task 10. For `example_offset_block` the neighbours of `3/5` in order `4` are `1/2` and `2/3`, with `γ = γ' = 1`.
  - `example_gapvalues_order` (not tried): a private lemma "if `s i + d` is in the range and no `s i + c` with `0 < c < d` is, then `s (i + 1) = s i + d`", applied six times.
  - If a `decide` exceeds its limits use `decide +kernel`. Never `native_decide`.
- [ ] **Step 3: Verify** with `Examples`, `examples`.
- [ ] **Step 4: Commit.** Message `lean: Examples.lean - die Beispiele des Papers`.

### Task 16: README of the Lean directory and final audit

**Files:**
- Modify: `Lean/CutAndProject/README.md`

**Interfaces:**
- Consumes: all previous tasks.
- Produces: an accurate README; the final audit result.

- [ ] **Step 1: Final audit.** Run `python3 $CHECK final`. Expected: 15 lines `statements …  n/n`, `axioms 167/167 …`, three `unchanged` lines, `escape none`, `OK`.
- [ ] **Step 2: Clean rebuild.** Run `(cd Lean/CutAndProject && lake clean && lake build 2>&1 | grep -E "warning|error"; lake build 2>&1 | tail -n 1)`. Expected: only `Build completed successfully (… jobs).`
- [ ] **Step 3: README.** Update the line counts and the file list (`wc -l Lean/CutAndProject/CutAndProject/*.lean`). Add one scope section per new file with its headline statements, as the existing sections do. Replace the sentence "Not formalised: the rescaling … (Corollary 6.2 and Section 7)." by what remains outside: Remarks 3.4 and 7.14. Leave the sentence about Table 1 as it is; Table 1 changes in Task 17.
- [ ] **Step 4: Commit.** Message `lean: README der Formalisierung auf den neuen Umfang gebracht`.

### Task 17: Paper, root README, release — only on Dirk's explicit go

Not part of the execution run. Listed so that nothing is forgotten.

**Files:**
- Modify: `LaTeX/rational_cut_and_project_gap_periods.tex` — Section 1 (the sentence on what the formalization verifies), Section 9 (line count "approximately 4{,}620", architecture, Table 1 `tab:lean` with rows for the new declarations and the line numbers of the new files, the paragraph "Outside the formalization"), Acknowledgments if the Lean work is described there.
- Modify: root `README.md`, section "Lean 4 formalization".

**Cautions:**
- From then on the line numbers of the new files are pinned by Table 1 as well.
- Page 22 of the paper is fragile: check the log for `Underfull \vbox` after every edit of Section 9.
- The companion paper cites this one: run `python3 check_companions.py` before a push, and tag both repositories together.
- The aiXiv record is updated only after the tag.

## Execution Notes

- Order: Tasks 1 to 16 in sequence is always valid. Task 7 depends on nothing. Task 6 needs only Task 1. Task 13 needs only Tasks 1 and 6.
- One task at a time, never two in parallel: all tasks share one working tree and one Lake build directory.
- A task's text relies on three passages outside it: Global Constraints, Task Workflow and the file frame under File Structure. Whoever implements or reviews a task reads those too.
- Largest proofs: Task 9, Task 7 (core lemma), Task 12 (`levelNumber_range`), Task 2 (`isWindowEnum_windowSeq`).
- Names the pinned Mathlib does not have (tried with `#check`), and what it has in their place: `Int.add_ediv_right` → `Int.add_mul_ediv_right`; `div_lt_div_iff`, `div_lt_div_iff_of_pos` → `div_lt_div_iff₀`, `div_le_div_iff₀`; `Rat.lt_def`, `Rat.le_def` → `Rat.lt_iff`, `Rat.le_iff`; `Set.Finite.exists_maximal_wrt` → `Finset.exists_max_image`, `Finset.exists_min_image`, or `Finset.max'_mem` with `Finset.le_max'`; `ZMod.natCast_self_eq_zero` → `ZMod.natCast_self`; `ZMod.natCast_zmod_eq_zero_iff_dvd` → `ZMod.natCast_eq_zero_iff`; `Set.ncard_coe_Finset` → `Set.ncard_coe_finset`.
- The statements for arbitrary windows (periods, `s (i + N) = s i + D`, gap values of Corollary 7.11, Remark 7.12) were checked by brute force before the plan was written: all `D ≤ 40`, all units, `N ≤ 2D + 2`, three first levels; 81,606 cases, no failure. Remark 7.9 (ii), (iii), (v) was checked the same way. The script is `bruteforce.py` in the plan attachments; it runs in about 20 seconds.
- Added after the run (2026-12-09): the run introduced seven public declarations beyond the skeleton — `levelCount_eq` (section `shifted`), `intCast_div_injective` (`euclidean`), `orthProjReal_on_line`, `orthProjReal_residual_orthogonal`, `exists_euclidean_enumeration_of_irrational` (`dichotomy`), `Examples.example_set_gt_values`, `Examples.example_set_gt_set_gaps` (`examples`). They were entered into `Skeleton.lean` afterwards, word for word, so `check.py` pins them too. The numbers in this plan describe the run as executed and are left as they were: 194 declarations, 165 `sorry` warnings, `axioms 167/167`, and the Red counts 11, 13, 16, 23 of Tasks 5, 13, 14, 15. An eighth declaration followed on the same day, on Dirk's decision: `hasPeriodLengthOf_dvd_of_isPeriodOf` (section `periods`), Lemma 4.5 for sequences with values in an arbitrary type, as the paper states it; `hasPeriodLength_dvd_of_isPeriod`, the form for integer sequences, is now its special case. With the eight additions the current values are 202 declarations, 173 warnings, `axioms 175/175`, the Red count 8 for Task 1, and 12, 14, 19, 25. Also on that day two theorems of `GapValues.lean` were renamed to match the other lemmas about `fareyGamma`: `farey_gamma_sum` became `fareyGamma_sum` and `farey_gamma_m` became `fareyGamma_m`; this plan uses the new names throughout. Finally the three `NeZero` instances of `Examples.lean` (Task 15) were deleted, there and in `Skeleton.lean`: Lean finds these instances by itself, and as global instances they reached every importer of the library. The skeleton therefore holds 199 declarations; warnings and axiom checks stay at 173 and 175. A polish wave over the proof scripts followed (the deferred minor findings of the task reviews); it changed no public statement, and added one public lemma, `IsWindowSetEnum.surjective_of_le` (section `window_period`), which replaces a block that `Window.lean` and `GapValues.lean` both carried. Current values: 200 declarations, 174 warnings, `axioms 176/176`, Red count 9 for Task 3. A second wave closed the remaining review points: `c_r_eq_mRep_mul` (equation `eq:residue` with the representative `m`) moved from `Examples.lean`, where it was private, to `GapValues.lean` as a public lemma (section `gap_strip`); nine statements for the preamble of Section 7.1 were added to `Corollaries.lean` (section `corollaries`: the set-valued forms of Corollaries 7.2 to 7.6 for `N < D`, the collapse `λ_set = 1` for `N ≥ D`, and three parameter sets at which a corollary fails for `λ_set`); ten statements for clauses of Remark 7.9 that had no statement of their own were added to `Remarks.lean` (section `remarks_b`: the index shift under a change of the first level, shifted windows with equal `N_t`, the counts only shifted windows attain, the jumps of `N` at integer `ω`, and two identities of the gcd argument). All twenty were entered into `Skeleton.lean` after the fact (220 declarations, 194 warnings, `axioms 196/196`). Later the same day the preamble of Section 7.1 was corrected in the paper and in `LaTeX/statements_compendium.tex`: the old sentence ("for `N ≥ D` … the statements below do not transfer to `λ_set`") was wrong at `N = D`, where `λ_set = λ_multiset`, and did not say that Corollary 7.3 always has `N < D`. The new text splits at `N ≤ D` / `N > D`, shows `N ≤ 2α + 2β − 1 ≤ D` for `ω < 2` unless `α = β = 1`, and concludes that Corollary 7.3 holds for `λ_set` without exception, Corollaries 7.2 and 7.4 exactly for `(α, β) ≠ (1, 1)`, and Corollary 7.6 only under `N < D` in place of `D ∤ N`. `Corollaries.lean` follows the new text (section `corollaries`): `isSetPeriodOf_iff_isMultisetPeriodOf` now assumes `N ≤ D` instead of `N < D`; `cor_omega1_set` now assumes `(α, β) ≠ (1, 1)` instead of `N < D`; new are `levelNumber_le_of_lt_two`, `levelNumber_le_sq_add_sq_of_lt_two`, `levelNumber_slope_one` and `cor_medium_omega_set_of_lt_two`. `Examples.lean` states the number of levels of Examples 6.3 to 6.5, which the new text cites (section `examples`): `example_set_lt_levelNumber`, `example_set_eq_levelNumber`, `example_set_gt_levelNumber`. In `Remarks.lean` two proof steps of `isMultisetPeriodOf_omega_zero` were made explicit, and `not_dvd_levelNumber_slope_one` is now read off from `levelNumber_slope_one`. An independent review of this change found no error; its three gaps and its style points were applied; its last point, that `cor_small_omega` and `cor_small_omega_set` need only `0 ≤ ω`, was settled on 2026-12-10 by widening Corollary 7.3 itself from `0 < ω < 1` to `0 ≤ ω < 1` in the paper and the compendium (the proof holds verbatim, and for `ω = 0` the claim is Section 2.5: `λ = 1 < Λ`), in both Lean statements (hypothesis `h0 : 0 ≤ ω`), in `Skeleton.lean` and in the check of `src/python/verify_paper.py` (same counts: the datasets contain no row with `ω = 0`). With this the four corollaries 7.2, 7.3, 7.4 and 7.6 cover every `ω ≥ 0`. Values at commit 2d9f589: 227 declarations, 201 warnings, `axioms 203/203`. Added on 2026-12-10 after two further independent reviews (one of commit 2d9f589, one of the rewritten last paragraph of Section 9.3 of the paper, which then stated that every numbered statement of Sections 2 to 8 has a Lean counterpart, with three exceptions): seven public statements for steps and numbers of the paper that so far existed only inside proofs or as private lemmas. In `Corollaries.lean` (section `corollaries`): `levelNumber_lt_of_lt_one`, the steps of the proof of Corollary 7.3 (`⌊ωα⌋ ≤ α − 1`, `⌊ωβ⌋ ≤ β − 1`, `N ≤ α + β − 1 < Λ`, `α + β − 1 < D`, `N < D`), which replaces the private `levelNumber_lt_add`; and `two_mul_add_two_mul_sub_one_le_sq_add_sq_iff`, the clause "which is at most `D` unless `α = β = 1`" of the preamble of Section 7.1 as an equivalence, from which `levelNumber_le_sq_add_sq_of_lt_two` is now derived. In `Examples.lean` (section `examples`): `example_degenerate_levelNumber` and `example_degenerate2_levelNumber` (`N = 10`, `N = 26`, and `D ∣ N`, Examples 5.2 and 5.3), `example_offset_levels` (the levels of both windows of Example 7.10), `example_gapvalues_levelNumber` (`N = 6 < D`) and `example_gapvalues_between` (`3/5 < m/D < 2/3`, Example 7.13). `check.py statements` now also compares the docstring directly above each statement; 17 docstrings of `Skeleton.lean` had drifted from the Lean files and were copied over from there. `src/python/verify_paper.py` now lets its exit status depend on the corollary and finiteness checks as well. Current values: 234 declarations, 208 warnings, `axioms 210/210`; `Corollaries.lean` 512 lines, `Examples.lean` 480, the eleven files 4,686, all fourteen 9,307. On 2026-12-10, on Dirk's decision, Remark 7.7 (`rem:degenerate_small`) of the paper was rewritten from a qualitative comment into a precise statement (the condition `D ∤ N` cannot be dropped in Corollary 7.6 either: `(2, 1, 3)` has `D ∣ N` and `λ = 2 < 4 = Λ`; in the degenerate case `λ = N/D`, which is `1` for `N = D`), and two statements were added to `Corollaries.lean` and `Skeleton.lean`: `cor_large_omega_sharp` (the counterexample) and `multiset_period_eq_one_of_eq` (`N = D` gives `λ_multiset = 1`, also the clause of Remark 5.4 that had no statement of its own). The remark left the list of exceptions, which now has two entries. After an independent review of that change, on the same day: both sharpness statements now state every clause of their remark (`cor_medium_omega_sharp`: `1 < ω < 2`, `N = D`, `λ = 1`, `1 < Λ`; `cor_large_omega_sharp`: `ω ≥ 2`, `N = 2D`, `λ = 2`, `2 < Λ`), and `multiset_period_eq_one_of_eq` and `set_period_eq_one_of_ge` no longer assume `0 ≤ ω`, which `N ≥ D > 0` forces. Also on 2026-12-10, on Dirk's decision, the parts of Remarks 7.12 and 7.9 that existed only for an abstract window were stated for the lattice points: in `GapValues.lean` the 18 statements `rem_gapvalues_range_*`, `rem_gapvalues_ncard_le_three_*` and `rem_gapvalues_ncard_eq_three_iff_*` (set and multiset convention; for an interval of levels, for the strip and for the shifted window), and in `Remarks.lean` `ptilde_enumeration_levels_add`, `set_enumeration_levels_add`, `ptilde_enumeration_shifted_of_levelCount_eq` and `set_enumeration_shifted_of_levelCount_eq` (the translation by an integer `c ≡ c_k = m k` of Remark 7.9, first sentence). Values after that step: 258 declarations, 232 warnings, `axioms 234/234`; `Corollaries.lean` 564 lines, `GapValues.lean` 1,241, `Remarks.lean` 895, the eleven files 5,155, all fourteen 9,776. Two further independent reviews followed on 2026-12-10, one of the seven statements added with commit 069abf9 and one of the changes for Remarks 7.7, 7.9 and 7.12; neither found an error, and their gaps were closed with 20 new statements and seven strengthened ones. In `Corollaries.lean`: `cor_small_omega_eq` (the last step of the proof of Corollary 7.3: for `0 ≤ ω < 1`, `D ∤ N` and `λ = N < Λ`); `two_mul_add_two_mul_sub_one_le_sq_add_sq_iff` lost its two superfluous hypotheses `0 < α`, `0 < β`. In `GapValues.lean`: `mRep_lt`, `mRep_pos`, `mRep_coprime` (`m ∈ {1, …, D − 1}` and `gcd(m, D) = 1`, which the paper uses in Section 7.3); `rem_gapvalues_gamma_eq_iff` (Remark 7.12 for the `m` of the paper: `γ = γ'` exactly when `D = b + b'`, and then `γ = γ' = 1`; the general lemmas need `gcd(m, D) = 1` as a hypothesis); `window_gap_range_three_values` and its six versions `rem_gapvalues_three_values_*` for the lattice points (if three distinct gap values occur, the largest is the sum of the other two); the docstring of `window_gap_range_lt`, which claimed that clause without stating it, was corrected; the `rem_gapvalues_*` statements for the strip and the shifted window now take their arguments in the order of the neighbouring `cor_gapvalues_*` statements. In `Examples.lean`: the six `_levelNumber` statements now also state the numbers the paper prints next to `N` (the two floors, `D` as a literal, `N / D = 2` in Examples 5.2 and 5.3, `N = 1 · D + 4` in Example 6.5); new are `example_offset_window` (the two windows `[−3/2, 3]` and `[−7/4, 11/4]` and the integers in them), `example_offset_gaps_multiset`, `example_offset_gap_sequence` and `example_offset_gap_sequence_multiset` (the gap sequence `…, 1, 1, 1, 2, …` as a sequence, in both conventions), `example_gapvalues_block_multiset`, `example_gapvalues_levels`, `example_gapvalues_order_zero` (the value `0` occurs, so the sorted values `0, 2, 3, 5, 8, 10, 13` do) and `example_gapvalues_gaps` (the gaps `2, 1, 2, 3, 2, 3`). Docstrings that described more or other than their statement were reworded (`example_offset_levels`, `example_offset_gaps`, `example_gapvalues_order`, and the summaries of the five period statements of Sections 5 and 6); the module headers of `Corollaries.lean`, `Examples.lean` and `GapValues.lean` list the new statements; in `Remarks.lean` one sentence of the module header was completed, and the docstrings of the four statements for the first sentence of Remark 7.9 now name their existence theorems. In the paper the sentence of Section 9 that gave the total as the size of "the three files" now says "the formalization comprises about 10,100 lines". Current values: 278 declarations, 252 warnings, `axioms 254/254`; `Corollaries.lean` 588 lines, `Examples.lean` 661, `GapValues.lean` 1,395, `Remarks.lean` 898, the eleven files 5,517, all fourteen 10,138. On Dirk's decision the last sentence of Remark 7.7 was then reworded in the paper and in the compendium ("which gives `λ = N/D`, in particular `λ = 1` for `N = D` (Remark 5.4)"); the docstring of `cor_large_omega_sharp` follows it. A third independent review, of the changes described in the preceding sentences, found no mathematical error; its findings were applied with 19 new statements, 15 changed ones and four renames. In `GapValues.lean`: the hypothesis `N < D` was superfluous in `window_gap_range_three_values` and its six versions for the lattice points (three distinct values occur only for `N < D`) and, by the same argument, in `window_gap_range_ncard_le_three` and its six versions (for `N ≥ D` at most two values occur, by Corollary 7.11 (b)); it was removed from all fourteen, and `window_gap_range_ncard_le_three_multiset` and `window_gap_range_three_values_multiset` state the two facts for a multiset enumeration. New are `window_gap_range_ncard_lt_three_iff` and its six versions `rem_gapvalues_ncard_lt_three_iff_*` (the sentence "Fewer than three distinct values occur exactly when a count `N − b` or `N − b'` vanishes or `γ = γ'`" in the remark's own wording; the `…_ncard_eq_three_iff` statements say the same for exactly three values), `fareyGamma_dvd_gcd_of_eq` (a common value of `γ` and `γ'` divides `gcd(m, D)`; `fareyGamma_eq_one_of_eq` is now derived from it), `mRep_mem_Ioo` (`m ∈ {1, …, D − 1}` as one statement) and `window_ncard_Ico` (every half-open interval `[p, p + D)` contains exactly `N` entries of a multiset enumeration; a step of the proof of Corollary 7.11 (b)). In `Examples.lean`: `example_set_eq_levelNumber` now also states `N / D = 1`; new for Example 6.5 are `example_set_gt_levels` (the levels `−16, …, 12`), `example_set_gt_counts` (four classes of multiplicity `2` and `21` of multiplicity `1`), `example_set_gt_stabilizer` (the cyclic interval `{9, 10, 11, 12}` has no translational symmetry except the identity), `example_set_gt_window_count` (`29` entries in every window of length `25`) and `example_set_gt_block_sum` (the gaps of a block sum to `25`); new for Example 7.13 are `example_gapvalues_order_zero_multiset` and `example_gapvalues_gaps_multiset`. Four statements for Example 7.10 were renamed, so that `_block` marks the multiset of the gaps of a block and `_gaps` the gap sequence, as for Example 7.13: `example_offset_gaps` became `example_offset_block`, `example_offset_gaps_multiset` became `example_offset_block_multiset`, `example_offset_gap_sequence` became `example_offset_gaps`, and `example_offset_gap_sequence_multiset` became `example_offset_gaps_multiset`; this plan uses the new names outside this note. Proofs: the multiset forms in `Examples.lean` are now read off from the set forms (below `D` levels a nondecreasing enumeration is strictly increasing), and `cor_small_omega_eq` names the parts of `levelNumber_lt_of_lt_one` that it uses. In `src/python/verify_paper.py` two comments were corrected (the bound of the enumeration in `strip_gaps`; `verify_omega_zero` sees 15, 17 or 19 lattice points, not "about 14"). In the paper the total in Section 9 now reads "about 10,500 lines". Current values: 297 declarations, 271 warnings, `axioms 273/273`; `Corollaries.lean` 587 lines, `Examples.lean` 723, `GapValues.lean` 1,664, `Remarks.lean` 898, the eleven files 5,847, all fourteen 10,468. Also on 2026-12-10 three independent readers compared Sections 2 to 6 and 8 of the paper with the Lean files sentence by sentence (report only); they found no false statement and no contradiction between paper and Lean. The points of their report are decided by Dirk one at a time. First point: the docstring of `euclidDist_orthProjReal` and the module header of `Dichotomy.lean` promised the signed position `p̃ / √(1 + a²)` of a projected point, while the statement is the distance between two projected points, and the sentence of the proof of Proposition 8.1 that `p̃` determines the order of the projected points had no statement for a real slope. New in `Dichotomy.lean` (section `dichotomy`): `euclidDist_unit_direction` (`(1, a) / √(1 + a²)` has length `1`), `orthProjReal_eq_smul` and `orthProjReal_toPlane_eq_smul` (the projected point is the multiple `t` of that unit vector, with `t = (x + a y) / √(1 + a²)` for a point of the plane and `t = p̃ / √(1 + a²)` for a lattice point), `orthProjReal_toPlane_fst_le_iff`, `orthProjReal_toPlane_fst_lt_iff` and `monotone_orthProjReal_fst_iff` (the order along the line is the order of `p̃`); `orthProjReal_toPlane` is now public; the docstring and the header say what is proved; the two proofs that compared first coordinates use `orthProjReal_toPlane_fst_lt_iff`. The header of `Dichotomy.lean` now also states the convention that the order along the line `y = a x` is the order of the first coordinate. An independent review of this change found no error; its two wording points (a clause of its own for `orthProjReal_toPlane`; docstrings that name the first coordinates, which the statements compare, and not only "the order along the line") were applied. Current values: 304 declarations, 278 warnings, `axioms 280/280`; `Dichotomy.lean` 487 lines, the eleven files 5,927, all fourteen 10,548. Second point, on Dirk's decision: the nine sentences of the paper that the readers had found imprecise were reworded, with no change of the mathematics (the section in which `N` is derived; the definition of a track in Remark 3.2; `k` coincident values and `k − 1` zero gaps in Section 2.3; "half-open" for the intervals and windows of length `D` in the proof of Theorem 5.1 and in Example 6.5; in the proof of Theorem 6.1 the range of `s` and the place where `D ∤ N` is stated; a congruence in place of an equality in Section 4.2; in the proof of Proposition 4.7 the order of two sentences about `τ` and the wording of what the minimality argument shows; the direction `(β, α)` in the caption of the figure of the tracks); the compendium follows in its two copies. Third point, on Dirk's decision: three places where paper and Lean stated a result for different objects now have a statement in the paper's terms. `c_r_eq_residue_bijection` (`Remarks.lean`, section `remarks_a`): the residue `c_r` is the image of the class of `r` under `residue_bijection`, which so far did not mention `c_r` (Corollary 4.2). `non_uniform_residue_distribution_levels` (`Remarks.lean`, section `remarks_a`): for `D ∤ N`, `0 < s < D`, and some class is hit `q + 1` times and some class `q` times, so the residues `c_r` are not uniformly distributed (first sentence of Lemma 4.3, which existed only for the hit counter of `Basic.lean`). `orthProj_fst` (`Euclidean.lean`, section `euclidean`): `p_x = β (βx + αy) / (α² + β²)` for every point of the plane, as Section 2.2 states it; `orthProj_toPlane_fst`, the form for lattice points, keeps its statement, and its docstring now says that it is this form. The other differences of that group are differences of the route of a proof and were left as they are (minimality in Proposition 4.7 without Lemma 4.5; the right boundary instead of the left one in Lemma 4.6). The module header of `Euclidean.lean` now also lists `intCast_div_injective`, which it had omitted. Current values: 307 declarations, 281 warnings, `axioms 283/283`; `Remarks.lean` 936 lines, `Euclidean.lean` 310, the eleven files 5,976, all fourteen 10,597. An independent review of the third point found no error. Fourth point, on Dirk's decision: ten small claims that the paper makes in passing, and the data of its four figures, got statements of their own (25 declarations). In `Remarks.lean` (section `remarks_a`): `invariant_add_direction` (Section 4.1: the invariant is constant along a track); `ptilde_mul_direction`, `two_le_sq_add_sq` and `levelNumber_omega_zero` (Section 2.5: `p̃ (k (β, α)) = k D`; `D ≥ 2`; for `ω = 0`, `N = 1` and `D ∤ N`); `ptilde_acceptedPoints_unbounded` (Sections 2.4 and 6.1: the projected values are unbounded in both directions); `exists_zero_gap_iff`, `enumeration_fibre_ordConnected`, `ncard_enumeration_fibre` and `ncard_zero_gaps_add_one` (Section 2.3, for a nondecreasing enumeration of an arbitrary set of lattice points: a zero gap occurs exactly when two distinct points have the same projected value; `k` points with the same value give `k` consecutive entries and `k − 1` zero gaps, the sentence as reworded under the second point). In `Dichotomy.lean` (section `dichotomy`): `invariant_eq_neg_mul_sInternal` and `sInternal_mem_W_iff` (footnote of Section 8: `r = −β · s(x, y)`, and `s ∈ W` corresponds to `r ∈ [−ωβ, ωα]`). In `Examples.lean` (section `examples`), which now also covers the figures: `figure_tracks_levelNumber`, `figure_tracks_levels`, `figure_construction_strip`, `figure_construction_points` (Figures 1 and 3, `(2, 1, 1)`: `N = 4`, `D = 5`, the levels `−1, …, 2`, the strip `2x − 2 ≤ y ≤ 2x + 1`, the sixteen points drawn); `figure_conventions_levelNumber`, `_levels`, `_m`, `_multiplicities`, `_block`, `_set_gaps` (Figure 2, `(1, 2)` and `ω ∈ [2, 5/2)`: `N = 7`, `D = 5`, the multiplicities `1, 1, 2, 1, 2`, two zero gaps per block, all set gaps `1`); `figure_heavy_levelNumber`, `_levels`, `_m`, `_set` (Figure 4, `(3, 2, 17/3)`: `N = 29 = 2 · 13 + 3`, `H = {2, 3, 4}`). Two further claims of that group are steps inside proofs of the paper (the orbit `{−am mod 1}` is dense; the shifts that fix a sequence form a subgroup) and are decided with the fifth point. The README of the Lean directory no longer says that the figures are not formalised: the drawings are not, their data are. An independent review of the fourth point found no false statement and four small defects, which are fixed: an unused `have` in `ptilde_acceptedPoints_unbounded` is removed; `levelNumber_omega_zero` got the fourth conjunct `multisetPeriod α β 0 = 1` (the paper sentence ends "and λ = N = 1"), and its docstring now says what the statement says; the docstring of the private `mul_direction_mem_acceptedPoints` names the multiples `k (β, α)` instead of "the lattice points on the line"; the header of `Remarks.lean` and the README say which statements of the first part are more general than the strip and name Section 6.1. The reviewer also noted that the conclusion of `figure_conventions_set_gaps` needs only `N ≥ D`; the hypotheses `2 ≤ ω < 5/2` are kept as the parameter set of the figure, and the docstring now says so. Values after the fourth point: 332 declarations, 306 warnings, `axioms 308/308`; `Remarks.lean` 1,117 lines, `Dichotomy.lean` 508, `Examples.lean` 870, the eleven files 6,325, all fourteen 10,946. Fifth point, on Dirk's decision (variant A, all thirteen items): the steps inside the paper's proofs that had no statement of their own got one (27 public declarations; no pinned file touched). `Periods.lean` (section `periods`): `gap_ediv_eq_ite` (the gap pattern `0, …, 0, 1` in the proof of Theorem `thm:degenerate`) and `exists_addSubgroup_shift_fixes` (proof of Lemma `lem:minperiod_divides_periods`: the shifts that fix a sequence form a subgroup of `ℤ`). `Window.lean`: `residueList_length`, `windowV_lt`, `windowV_le_windowV` (formerly private), `windowSeq_mul_add`, `IsWindowEnum.exists_shift_eq_windowSeq`, `IsWindowEnum.isPeriod_gap` (section `window_model`), `cyclic_interval_left_end`, `eq_left_end_of_pred_not_mem` (proof of Lemma `lem:cyclic_interval_stabilizer`) and `IsWindowEnum.exists_shift_gap_eq_ite` (section `window_period`). `GapValues.lean` (section `gap_defs`): `sum_gapBlock` (formerly private). `Levels.lean`: `ptilde_enumeration_gap_of_dvd`, `ptilde_enumeration_eq_windowSeq`, `isPeriod_gap_levels`. `Corollaries.lean`: `set_period_eq_one_or_eq_multiset` (proof of Corollary `cor:setlemultiset`). `Remarks.lean` (section `remarks_a`): `dvd_iff_intCast_eq_c_r` (equation `eq:residue` as an equivalence), `card_accepted_fibre_of_dvd`, `accepted_fibre_subsingleton_of_lt`, `image_ptilde_acceptedPoints_of_ge` (the multiplicities in the proofs of Theorems `thm:degenerate` and `thm:setperiod`). `Dichotomy.lean`: `dense_fract_orbit` (the orbit `{−a m mod 1}` is dense in `[0, 1)`; new proof from `dense_internal_image`), `range_ell` (formerly private), `ell_add_period_sub`, `projectedSet_add_period` (Step 2 of the proof of Proposition `prop:irrational`: `Λ_A + σ = Λ_A`), `window_inter_range_add_mem`, `eq_zero_of_window_inter_range_add_mem`, `sInternal_eq_zero_iff` (Step 3: `τ = 0`, hence `v = 0`). The private `telescoping_sum` of the pinned `Irrational.lean` was not opened; `ell_add_period_sub` proves the fact again from the public interface. The module headers of `Window.lean` and `Levels.lean` now also name `blockSeq_add_N`, `IsWindowSetEnum.surjective_of_le` and `neZero_sq_add_sq`, which they had omitted. An independent review of the fifth point found no false statement and six small inaccuracies; four are fixed: the case `N < D` is now stated literally as `accepted_fibre_subsingleton_of_lt` (at most one point; before, a bound on `Nat.card`, which is `0` for an infinite type), and the docstring of `card_accepted_fibre_of_dvd` names the finiteness of the fibre; the docstrings of `ell_add_period_sub` and `projectedSet_add_period`, the module header and the README say that these are steps of a proof by contradiction whose hypothesis no `λ` satisfies; the docstring of `eq_left_end_of_pred_not_mem` no longer asserts existence; the phrase "each integer repeated `q` times" is no longer set in quotation marks (the paper has `N/D`). Two hypotheses the reviewer found dispensable are kept on purpose: `hβ : 0 < β` in `accepted_fibre_subsingleton_of_lt` (for `β = 0` the statement holds only because the strip of the Lean definition is then empty; `β ≥ 1` is the standing assumption of the paper) and `hk : k < N` in `windowV_lt` (dispensable only through the default value of `getD`). Current values: 359 declarations, 333 warnings, `axioms 335/335`; `Periods.lean` 208 lines, `Window.lean` 587, `Levels.lean` 273, `Corollaries.lean` 600, `GapValues.lean` 1,667, `Remarks.lean` 1,190, `Dichotomy.lean` 688, the eleven files 6,770, all fourteen 11,391; the paper says "about 11,400 lines".
- Added after the review round of 2026-12-10 (comments 14 and 15 in `misc/`): `check.py pins` no longer compares the three pinned files with the branch `main` — on `main` itself that comparison sees only uncommitted edits, so a committed change passes unnoticed. It now compares, for each file, the hash of its bytes in the working tree (`git hash-object --no-filters`) with the blob hash at tag `v1.13` stored in `PINNED`, and the line count; "zero diff against `main`" in the Global Constraints is to be read as "byte-identical to tag `v1.13`". In the same round the module header of `GapValues.lean` was corrected for the case `γ = γ'` (entry `window_gap_range_lt`: the common value occurs as soon as one of the counts `N − b`, `N − b'` is positive). No statement, proof or declaration docstring changed in that step. Afterwards, on Dirk's decision, one public theorem was added to `Examples.lean` and entered in `Skeleton.lean` (section `examples`): `example_set_gt_window_count_real`, the window count of Example 6.5 for a window `[x, x + 25)` with a real left end, which the text of the example allows; it follows from `example_set_gt_window_count` because the `p̃`-values are integers. Current values: 360 declarations, 334 warnings, `axioms 336/336`; `Examples.lean` 886 lines, the eleven files 6,786, all fourteen 11,407; the paper still says "about 11,400 lines".
