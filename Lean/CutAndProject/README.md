# CutAndProject — Lean 4 Formalisation

This directory contains a Lean 4 formalisation of the paper `../../LaTeX/rational_cut_and_project_gap_periods.tex` on one-dimensional cut-and-project gap sequences: the two rational minimal-period theorems, the irrational aperiodicity result, and the corollaries, remarks and worked examples that accompany them.

The formalisation comprises 11,369 lines of verified code split across fourteen files in `CutAndProject/`, and contains no `sorry`, `admit`, or `axiom`. Its declarations depend on no axioms other than `propext`, `Classical.choice` and `Quot.sound`.

The statement skeleton `../../docs/superpowers/plans/2026-12-09-lean-full-formalization/Skeleton.lean` is not part of this package. It records the statements of the eleven further files as they were fixed before the proofs were written, one `sorry` per statement (333 in all); `check.py` in the same folder verifies that every one of them occurs word for word in its Lean file.

Three files (4,621 lines) prove the theorems:

* `Basic.lean` (2,862 lines) — rational case: both period theorems (multiset and set conventions) for the residue model.
* `Strip.lean` (863 lines) — rational case: the strip-to-residue reduction, and both period theorems for the accepted lattice points of the strip itself.
* `Irrational.lean` (896 lines) — irrational case: aperiodicity of the projected gap sequence for irrational slope.

Eleven files (6,748 lines) build on them and cover the corollaries, remarks and examples of the paper:

* `Periods.lean` (168 lines) — Lemma 4.5 (the minimal period divides every period), and periods of sequences with values in an arbitrary type.
* `Window.lean` (588 lines) — both period theorems for an arbitrary window of levels: any modulus `D`, multiplier `u`, first level `r0` and number `N` of levels.
* `Levels.lean` (274 lines) — both period theorems for the lattice points whose level lies in an arbitrary interval `[a, b]`.
* `Shifted.lean` (189 lines) — Corollary 7.8 (shifted window).
* `Corollaries.lean` (600 lines) — the period lengths `λ_multiset` and `λ_set` as predicates; Proposition 4.7, Theorem 5.1, Corollaries 6.2, 7.1–7.4 and 7.6 and Remarks 7.5 and 7.7 as statements about them, and the account of the set convention in the preamble of Section 7.1.
* `Farey.lean` (188 lines) — consecutive Farey fractions: Hardy–Wright, Theorems 28 and 30. Depends on Mathlib only.
* `GapValues.lean` (1,667 lines) — Corollary 7.11 (gap values and their frequencies) and Remark 7.12.
* `Remarks.lean` (1,190 lines) — Remarks 3.2, 3.3, 5.4 and 7.9, statements of Sections 2.3–2.5, 4.1, 4.2 and 6.1, Corollary 4.2 and Lemmas 4.3 and 4.4 in the notation of the paper, and the multiplicities in the proofs of Theorems 5.1 and 6.1.
* `Euclidean.lean` (310 lines) — the orthogonal projection and the Euclidean gap sequence (Sections 2.2 and 2.4).
* `Dichotomy.lean` (688 lines) — Remark 8.2 (period dichotomy), Proposition 8.1 for every enumeration, together with the existence of these enumerations, and the density observation and the proof steps of Section 8.
* `Examples.lean` (886 lines) — Examples 5.2, 5.3, 6.3–6.5, 7.10 and 7.13, and the parameter sets of Figures 1–4.

## Scope: rational case, residue model (`Basic.lean`)

The proof is structured in two parts.

The first part states an abstract typeclass `GeometricProjection` collecting four hypotheses (positivity of `N`, that `N` is a period of the difference sequence, the degenerate case `D ∣ N`, and that any period induces a residue-preserving translation). Given these hypotheses, the generic minimality argument (`generic_minimality`) and the case dispatch (`main_theorem`) are proved purely algebraically.

The second part constructs a concrete instance (`GeometricProjectionConcrete`) by defining the sorted multiset and the difference sequence explicitly, then discharges each hypothesis by a separate lemma:

* `N_pos_concrete`
* `period_N_concrete`
* `period_degenerate_concrete`
* `sigma_of_period_concrete`

The set-valued companion theorem mirrors this construction with the multiplicity function flattened to `{0, 1}`: `set_V` replaces `V`, `set_size` replaces `N`, and `set_main_theorem` / `set_main_theorem_concrete` discharge the dichotomy `N < D` versus `N ≥ D`. The unit-aware variants (`main_theorem_geometric_concrete`, `set_main_theorem_geometric_concrete`) thread the geometric multiplier `c_r ≡ -α β⁻¹ r (mod D)` through to the final statements of this file.

The geometric reduction from the strip construction to the residue multiset is represented at the combinatorial level: the sorted multiset is defined as

```
p_s(i) := V(i mod N) + (i / N) * D
```

where `V` is the quantile function of the cumulative residue distribution. The bridge lemma `count_hits_eq_sorted_count` verifies this is consistent with the residue counting function.

Thus `Basic.lean` verifies both proofs (multiset and set) for the residue model, with the geometric multiplier threaded through; the strip-to-residue reduction is proved in `Strip.lean`.

## Scope: rational case, strip level (`Strip.lean`)

`Strip.lean` connects the residue model to the geometric object of the paper and states both theorems for it. With the accepted lattice points `acceptedPoints α β ω` (the integer points `(x, y)` with `y ∈ [α/β · (x − ω), α/β · x + ω]`) and the coordinate `ptilde α β (x, y) = β x + α y`, the headline theorems are:

* `main_theorem_strip` — for every bijection `e` from `ℤ` onto the accepted lattice points for which `i ↦ ptilde (e i)` is nondecreasing, the gap sequence `ptilde (e (i + 1)) − ptilde (e i)` has minimal period `N / D` if `D ∣ N`, and `N` otherwise.
* `set_main_theorem_strip` — for every strictly increasing `s : ℤ → ℤ` whose range is the set of projected values, the gap sequence `s (i + 1) − s i` has minimal period `N` if `N < D`, and `1` otherwise.

Here `N = ⌊ωα⌋ + ⌊ωβ⌋ + 1` and `D = α² + β²`. Neither statement mentions residues or the sequences of `Basic.lean`; `exists_strip_enumeration` and `exists_strip_set_enumeration` show that such enumerations exist. The file has five parts:

1. **Strip to residues** (Sections 4.1 and 4.2 of the paper). The strip condition is a bound on the invariant `r = αx − βy` (`mem_acceptedPoints_iff`); the invariant maps the lattice points with projection `p` bijectively onto the levels `r` with `c_r ≡ p (mod D)` (`invariant_bijOn`); hence the number of accepted lattice points over `p` is the hit counter of `Basic.lean` at the residue of `p` (`card_accepted_fibre`).
2. **Uniqueness of enumerations.** Two nondecreasing `ℤ`-indexed sequences in which every value occurs the same finite number of times differ by a shift of the index (`exists_shift_of_monotone`), as do two strictly increasing sequences with the same range (`exists_shift_of_strictMono`); a shift does not change the period length (`hasPeriodLength_shift`).
3. **Block sequences.** `blockSeq` isolates the arithmetic of sequences built from blocks of length `N`.
4. **The sequences of `Basic.lean` enumerate the projected points** (`sorted_multiset_unit_monotone`, `sorted_multiset_unit_fibre_ncard`, `set_sorted_unit_strictMono`, `range_set_sorted_unit`).
5. **The theorems for the strip**, obtained from parts 1 to 4 and the two geometric theorems of `Basic.lean`.

`main_theorem_strip_of_fibres` is a variant for an arbitrary nondecreasing sequence with the multiplicities of the projected multiset. `card_fibre_of_level_interval` gives the fibre count for an arbitrary interval of levels (a shifted window); the period theorems of this file are stated for the unshifted window only, those for an arbitrary interval of levels are in `Levels.lean` and `Shifted.lean`.

Part 4 rests on four lemmas of `Basic.lean` about the quantile function `V_unit`: `V_unit_lt_D`, `V_unit_eq_iff`, `cumulative_hits_unit_mono` and `V_unit_fiber_card`.

## Scope: irrational case (`Irrational.lean`)

For positive irrational slope `a` and window parameter `ω > 0`, `Irrational.lean` proves Proposition 8.1 of the paper (Section "The Irrational Case"): the projected gap sequence has no finite period. The headline theorem is `prop_irrational`; the corollary `tildeP_injOn_acceptedSet` formalises the second clause ("multiset and set conventions coincide" because the projection is injective on `ℤ²`).

Beyond the proposition itself, the file establishes the supporting infrastructure used implicitly in the paper proof: local finiteness of `tildeP(A)`, bi-infinite unboundedness, and the resulting `ℤ`-indexed enumeration of accepted projected points (assembled via Mathlib's `orderIsoIntOfLinearSuccPredArch`). Kronecker density of `ℤ + a·ℤ ⊂ ℝ` is reduced to Mathlib's `dense_addSubgroupClosure_pair_iff`.

## Scope: periods of sequences (`Periods.lean`)

`Periods.lean` collects the general facts about periods of `ℤ`-indexed sequences that the files below use.

* `hasPeriodLengthOf_dvd_of_periodic` — Lemma 4.5: the minimal period of a sequence divides every period; the values of the sequence may lie in an arbitrary type. `hasPeriodLength_dvd_of_periodic` is the same for integer sequences. `hasPeriodLength_unique`: an integer sequence has at most one period length.
* `exists_addSubgroup_shift_fixes` — from the proof of Lemma 4.5: the integers `k` for which the index shift by `k` fixes a sequence form a subgroup of `ℤ`.
* `HasPeriodLengthOf` — the period length of Definition 2.1 for sequences with values in an arbitrary type (the Euclidean gaps are real numbers). Mathlib's `Function.Periodic f c` says that the index shift by the integer `c` fixes the sequence `f` (it holds for `c = 0`); a period, here as in Definition 2.1, is a positive such `c`. For integer sequences `HasPeriodLengthOf` is `HasPeriodLength` of `Basic.lean` (`hasPeriodLengthOf_iff_hasPeriodLength`). A shift of the index does not change the periods (`periodic_shift` of `Strip.lean`), and neither does an injective map of the values (`periodic_comp_injective`, `hasPeriodLengthOf_comp_injective`).
* `exists_shift_eq_ediv`, `gap_ediv_eq_ite`, `hasPeriodLength_gap_ediv` — the sequence that lists each integer `q` times, from the proof of Theorem 5.1 (`q = N / D`): up to a shift of the index it is `i ↦ ⌊i / q⌋`; its gap after the index `i` is `1` if `q ∣ i + 1` and `0` otherwise, which is the gap sequence `0, …, 0, 1` of the paper; and this gap sequence has minimal period `q`.

## Scope: arbitrary windows of levels (`Window.lean`)

`Strip.lean` treats the window of the strip itself, the levels `r = −⌊ωβ⌋, …, ⌊ωα⌋`. `Window.lean` fixes an arbitrary window instead: a modulus `D`, a multiplier `u ∈ (ℤ/D)ˣ`, a first level `r0` and a number `N` of consecutive levels. In the projected multiset of such a window the integer `p` has multiplicity `count_hits_unit D u r0 N p`. `IsWindowEnum D u r0 N s` says that `s : ℤ → ℤ` enumerates this multiset in nondecreasing order, and `IsWindowSetEnum D u r0 N s` that `s` enumerates the underlying set in increasing order. The headline theorems are:

* `window_main_theorem` — for every `s` with `IsWindowEnum D u r0 N s`, the gap sequence `s (i + 1) − s i` has minimal period `N / D` if `D ∣ N`, and `N` otherwise.
* `window_set_main_theorem` — for every `s` with `IsWindowSetEnum D u r0 N s`, the gap sequence has minimal period `N` if `N < D`, and `1` otherwise. `IsWindowSetEnum.surjective_of_le`: with `D ≤ N` such an `s` takes every integer.

A window with at least one level has such enumerations: `isWindowEnum_windowSeq` for the model sequence `p̃_s^{(kN + j)} = kD + v_j` from the proof of Proposition 4.7, and `exists_isWindowSetEnum`. A window without levels has none (`IsWindowEnum.N_pos`, `IsWindowSetEnum.N_pos`).

The steps of the paper's proofs are stated on their own: the list of the `v_j` has `N` entries, they lie below `D` and are nondecreasing (`residueList_length`, `windowV_lt`, `windowV_le_windowV`), and the model sequence takes the value `kD + v_j` at the index `kN + j`, `0 ≤ j < N` (`windowSeq_mul_add`); every enumeration is the model sequence up to a translation of the index (`IsWindowEnum.exists_shift_eq_windowSeq`) and satisfies `s (i + N) = s i + D` (`IsWindowEnum.add_N`), so `N` is a period of its gap sequence, whether `D` divides `N` or not (`IsWindowEnum.periodic_gap`); a period `L` of the gap sequence translates the multiset by some `σ` with `σ N = L D` (`IsWindowEnum.sigma_of_period`); for `D ∤ N` the multiplicity function is invariant under no nonzero translation (`eq_zero_of_count_hits_unit_invariant`, by Lemma 4.6; the two facts of the paper's proof of that lemma are `cyclic_interval_left_end`, for `0 < s < D` the left end `x₀` of the cyclic interval `H` lies in `H` and `x₀ − 1` does not, and `eq_left_end_of_pred_not_mem`, an element of `H` whose predecessor is not in `H` is `x₀`); for `D ∣ N` the enumeration lists every integer `N / D` times (`IsWindowEnum.exists_shift_eq_ediv`), so its gap sequence is `0, …, 0, 1` with `N / D − 1` zeros, repeated (`IsWindowEnum.exists_shift_gap_eq_ite`); and below `D` levels the set enumerations are the multiset enumerations (`IsWindowSetEnum.isWindowEnum`, `IsWindowEnum.isWindowSetEnum`). `exists_equiv_of_fibre_ncard` enumerates a type along a sequence whose fibres have the same finite sizes (Section 2.4).

## Scope: level intervals (`Levels.lean`)

`Levels.lean` lifts the theorems of `Window.lean` to lattice points. For coprime `α`, `β` and integers `a`, `b`, let `S` be the set of lattice points whose invariant `r = αx − βy` lies in `[a, b]`. Every statement takes `S` together with the hypothesis `∀ z, z ∈ S ↔ invariant α β z ∈ Finset.Icc a b`, so the strip of Section 2 (`mem_acceptedPoints_iff_levels`) and a shifted strip can be plugged in as they are. With `N = b + 1 − a` and `D = α² + β²`, the headline theorems are:

* `main_theorem_levels` — for every bijection `e` from `ℤ` onto `S` for which `i ↦ ptilde (e i)` is nondecreasing, the gap sequence has minimal period `N / D` if `D ∣ N`, and `N` otherwise.
* `set_main_theorem_levels` — for every strictly increasing `s : ℤ → ℤ` whose range is the set of projected values of `S`, the gap sequence has minimal period `N` if `N < D`, and `1` otherwise.

`exists_levels_enumeration` and `exists_levels_set_enumeration` show that such enumerations exist if `a ≤ b`. `levels_fibre_finite`, `levels_fibre_ncard` and `image_ptilde_levels` are Steps 1 and 2 of the paper for `S`: the number of points of `S` with projection `p` is the hit counter at the residue of `p`. `isWindowEnum_of_enumeration` and `isWindowSetEnum_of_range` turn the enumerations of `S` into enumerations of a window in the sense of `Window.lean`. `ptilde_enumeration_add_N` and `ptilde_enumeration_eq_ediv` state the two facts behind the periods for the lattice points: `p̃_s^{(i+N)} = p̃_s^{(i)} + D`, and for `D ∣ N` every integer is listed `N / D` times. Three further steps of the paper's proofs are stated for the lattice points as well: for `D ∣ N` the gap sequence is `0, …, 0, 1` with `N / D − 1` zeros, repeated (`ptilde_enumeration_gap_of_dvd`); up to a translation of the index, the enumerated projected values are the model sequence `p̃_s^{(kN + j)} = kD + v_j` of `Window.lean` (`ptilde_enumeration_eq_windowSeq`); and `N` is a period of the gap sequence, whether `D` divides `N` or not (`periodic_gap_levels`).

## Scope: shifted window (`Shifted.lean`)

Section 7.2 of the paper moves the window of levels. For an offset `t : ℝ`, `acceptedPointsShifted α β ω t` is the set `C_t` of lattice points whose invariant lies in `I_t = [t − ωβ, t + ωα]`, and `levelCount α β ω t = ⌊t + ωα⌋ − ⌈t − ωβ⌉ + 1` is the number `N_t` of integers in `I_t` (`card_levels_shifted`). The headline theorems are the two halves of Corollary 7.8:

* `main_theorem_shifted` — multiset convention: for every nondecreasing enumeration of `C_t`, the gap sequence has minimal period `N_t / D` if `D ∣ N_t`, and `N_t` otherwise.
* `set_main_theorem_shifted` — set convention: for every increasing enumeration of the projected values of `C_t`, the gap sequence has minimal period `N_t` if `N_t < D`, and `1` otherwise.

`exists_shifted_enumeration` and `exists_shifted_set_enumeration` show that the enumerations exist if `N_t ≥ 1`. If `N_t ≤ 0`, then `C_t = ∅` (`acceptedPointsShifted_eq_empty`), and `N_t ≥ 0` for `ω ≥ 0` (`levelCount_nonneg`). `mem_acceptedPointsShifted_iff_strip`, `acceptedPointsShifted_zero` and `levelCount_zero` identify `C_t` with the strip of Section 2 whose bounding lines are shifted by `−t/β`, with `C_0 = C` and `N_0 = N`. Both theorems are instances of the theorems of `Levels.lean` for `a = ⌈t − ωβ⌉` and `b = ⌊t + ωα⌋` (`mem_acceptedPointsShifted_iff_levels`; `levelCount_eq`: `N_t = b + 1 − a`).

## Scope: period lengths and the corollaries that compare them (`Corollaries.lean`)

`Strip.lean` proves the two period theorems for every enumeration of the strip. `Corollaries.lean` turns them into statements about the period lengths themselves. `IsMultisetPeriodOf α β S L` says that the gap sequence of every nondecreasing enumeration of the set `S` of lattice points has minimal period `L`; `IsSetPeriodOf α β S L` says the same for every increasing enumeration of the projected values of `S`. For a set without such an enumeration (for example `S = ∅`) both predicates hold for every `L`, so they say something only together with an existence theorem for the enumeration: `exists_strip_enumeration` and `exists_strip_set_enumeration` for the strip, `exists_levels_enumeration` and `exists_levels_set_enumeration` for an interval of levels, `exists_shifted_enumeration` and `exists_shifted_set_enumeration` for the shifted window. `multisetPeriod α β ω` and `setPeriod α β ω` are the right-hand sides of the two period formulas. With `N = ⌊ωα⌋ + ⌊ωβ⌋ + 1`, `D = α² + β²` and `Λ = α + β + 1`:

* `isMultisetPeriodOf_iff`, `isSetPeriodOf_iff` — Theorems 3.1 and 6.1 in this language: for the strip, `L` is the period length if and only if it is the value of the formula.
* `prop_generic_period`, `thm_degenerate` — Proposition 4.7 (`D ∤ N`) and Theorem 5.1 (`D ∣ N`).
* `multiset_period_eq_one_of_eq` — the boundary `N = D` of the degenerate case: `λ_multiset = N / D = 1` (Remark 5.4 and the last clause of Remark 7.7).
* `cor_setlemultiset` — Corollary 6.2: `λ_set ∣ λ_multiset` and `λ_set ≤ λ_multiset`, with equality if and only if `N ≤ D`. `set_period_eq_one_or_eq_multiset` is the step of its proof: for `ω ≥ 0`, `λ_set ∈ {1, λ_multiset}`.
* `cor_finite`, `cor_finite_set` — Corollary 7.1 in both conventions, together with the bound `λ ≤ N` from its proof.
* `cor_omega1`, `cor_small_omega`, `cor_medium_omega`, `cor_large_omega` — Corollaries 7.2, 7.3, 7.4 and 7.6, which compare `λ_multiset` with `Λ`. `cor_medium_omega` assumes `1 ≤ ω` where the paper has `1 < ω < 2`.
* `levelNumber_lt_of_lt_one`, `cor_small_omega_eq` — the steps of the paper's proof of Corollary 7.3: for `ω < 1` one has `⌊ωα⌋ ≤ α − 1`, `⌊ωβ⌋ ≤ β − 1`, `N ≤ α + β − 1 < Λ` and `α + β − 1 < D`, hence `N < D` (`levelNumber_lt_of_lt_one`); for `0 ≤ ω < 1` it follows that `D ∤ N` and `λ_multiset = N < Λ` (`cor_small_omega_eq`).
* `cor_medium_omega_sharp` — Remark 7.5: for `(α, β, ω) = (2, 1, 3/2)` one has `1 < ω < 2`, `N = D` and `λ_multiset = 1`, which is less than `Λ = 4`, so the condition `D ∤ N` cannot be dropped in Corollary 7.4.
* `cor_large_omega_sharp` — Remark 7.7: for the parameters `(α, β, ω) = (2, 1, 3)` of Example 5.2 one has `ω ≥ 2`, `N = 2D` and `λ_multiset = 2`, which is less than `Λ = 4`, so the condition `D ∤ N` cannot be dropped in Corollary 7.6. The general clause of the remark is `thm_degenerate` (`λ = N / D` in the degenerate case) with `multiset_period_eq_one_of_eq` (`λ = 1` for `N = D`).
* The preamble of Section 7.1, which says what these corollaries mean for `λ_set`:
  * `isSetPeriodOf_iff_isMultisetPeriodOf` — for `N ≤ D` a number is the set period length if and only if it is the multiset period length, so the statements hold verbatim for `λ_set` (Corollary 7.1 is `cor_finite_set`).
  * `set_period_eq_one_of_ge` — for `N ≥ D`, in particular for `N > D`, the set period length is `1 < Λ`, so none of the conclusions `λ = Λ`, `λ ≥ Λ`, `λ > Λ` of Corollaries 7.2, 7.4 and 7.6 holds for `λ_set`.
  * `levelNumber_le_of_lt_two`, `two_mul_add_two_mul_sub_one_le_sq_add_sq_iff`, `levelNumber_le_sq_add_sq_of_lt_two`, `levelNumber_slope_one` — where the case `N > D` occurs. For `ω < 2` one has `⌊ωα⌋ ≤ 2α − 1`, `⌊ωβ⌋ ≤ 2β − 1` and `N ≤ 2α + 2β − 1 = D + 1 − (α − 1)² − (β − 1)²`; this bound is at most `D` if and only if `(α, β) ≠ (1, 1)` (`two_mul_add_two_mul_sub_one_le_sq_add_sq_iff`, for all natural numbers `α`, `β`), hence `N ≤ D` unless `α = β = 1`. For `α = β = 1` one has `N = 2⌊ω⌋ + 1`, `D ∤ N`, and `N > D` exactly when `ω ≥ 1`.
  * `cor_small_omega_set` — Corollary 7.3 holds for `λ_set` without exception: `N < D` for all `ω < 1` (`levelNumber_lt_of_lt_one`).
  * `cor_omega1_set`, `cor_medium_omega_set_of_lt_two` — Corollaries 7.2 and 7.4 hold for `λ_set` if `(α, β) ≠ (1, 1)`; the second assumes `1 ≤ ω < 2`. `cor_omega1_set_fails` (`(α, β, ω) = (1, 1, 1)`) and `cor_medium_omega_set_fails` (`(1, 1, 3/2)`) show that both corollaries fail for `λ_set` if `α = β = 1`.
  * `cor_medium_omega_set` — Corollary 7.4 for `λ_set` in the case `N ≤ D`, for all `ω ≥ 1`: its hypothesis `N < D` says `N ≤ D` and `D ∤ N`.
  * `cor_large_omega_set` — Corollary 7.6 holds for `λ_set` under the stronger hypothesis `N < D` in place of `D ∤ N`. `cor_large_omega_set_fails` (`(3, 4, 4)`, Example 6.5) shows that it fails for `λ_set` without it. For `ω ≥ 2` both cases occur: `example_set_lt_levelNumber` (Example 6.3, `N = 11 < 13 = D`) and `example_set_gt_levelNumber` (Example 6.5, `N = 29 > 25 = D` and `D ∤ N`) in `Examples.lean`.

## Scope: consecutive Farey fractions (`Farey.lean`)

The proof of Corollary 7.11 places `m / D` strictly between two consecutive terms `a/b < a'/b'` of the Farey sequence of order `N` and uses two classical facts that the paper cites from Hardy–Wright. `Farey.lean` proves them; it depends on Mathlib only. A rational `q` is read as the fraction `a/b` with `a = q.num` and `b = q.den`.

* `fareySet`, `FareyConsecutive` — the Farey sequence of order `N` as a set, and "`q < q'` are consecutive terms of it"; `fareyConsecutive_iff` shows that the definition says "no term of the Farey sequence lies strictly between".
* `FareyConsecutive.det_eq_one` — Hardy–Wright, Theorem 28: `a'b − ab' = 1`.
* `FareyConsecutive.lt_den_add_den` — Hardy–Wright, Theorem 30: `b + b' > N`.
* `exists_fareyConsecutive` — for `N ≥ 1`, a rational in `(0, 1)` whose denominator exceeds `N` lies strictly between two consecutive terms.
* `fareyConsecutive_of_det` — the converse: two terms with `a'b − ab' = 1` and `b + b' > N` are consecutive.

## Scope: gap values and their frequencies (`GapValues.lean`)

`GapValues.lean` proves Corollary 7.11 and the mathematical claims of Remark 7.12. As in `Window.lean`, the core statements are for an arbitrary window `(D, u, r0, N)`; the number `m` of the paper is the representative `(u : ZMod D).val` of the multiplier. `gapBlock s i N` is the multiset of the `N` consecutive gaps of `s` that start at the index `i`. For Farey neighbours `q = a/b` and `q' = a'/b'` of `m / D`, `fareyGamma` and `fareyGamma'` are `γ = bm − aD` and `γ' = a'D − b'm`, and `gapBlockLt` is the predicted block: `N − b` gaps `γ`, `N − b'` gaps `γ'` and `b + b' − N` gaps `γ + γ'`.

* `window_gap_values_lt` — Corollary 7.11 (a) for an arbitrary window: for `N < D` every block of `N` consecutive gaps is `gapBlockLt`. It is stated for a set enumeration; below `D` levels the two conventions coincide. `exists_farey_of_unit` shows that the two Farey neighbours exist for `0 < N < D`, and `gapBlockLt_of_gamma_eq` is the last sentence of (a): if `γ = γ'`, there are `2N − b − b'` gaps `γ` and `b + b' − N` gaps `2γ`.
* `window_gap_values_ge`, `window_set_gap_eq_one` — Corollary 7.11 (b) for an arbitrary window: for `N ≥ D` every block of `N` consecutive multiset gaps consists of `D` ones and `N − D` zeros, and every set-valued gap equals `1`. `window_ncard_Ico` is the step of the paper's proof: every half-open interval `[p, p + D)` contains exactly `N` entries of a multiset enumeration, counted with multiplicity. `sum_gapBlock`: the `N` gaps of a block sum to `D`, for every number `N` of levels ("`N` consecutive gaps always sum to `D`", proof of Proposition 4.7).
* `cor_gapvalues_lt_set`, `cor_gapvalues_lt_multiset`, `cor_gapvalues_ge_set`, `cor_gapvalues_ge_multiset` — Corollary 7.11 of the paper, parts (a) and (b) in both conventions, for the strip of Section 2. Here `m` is `mRep α β h`, the representative in `{0, …, D − 1}` of `−αβ⁻¹` modulo `D` (`mRep_mul_beta`, `mRep_eq_of_mul_beta`), so that `c_r ≡ m r` modulo `D` (`c_r_eq_mRep_mul`, equation (11) of the paper in terms of `m`), and `cor_gapvalues_exists_farey` shows that its Farey neighbours exist. `mRep_lt` and `mRep_pos` give `m ∈ {1, …, D − 1}` for `α, β ≥ 1`, as Section 7.3 states (`mRep_mem_Ioo` is this as one statement), and `mRep_coprime` gives `gcd(m, D) = 1`.
* The same four statements for the lattice points with level in an arbitrary interval `[a, b]` (suffix `_levels`) and for the shifted window of Corollary 7.8 with `N_t` in place of `N` (suffix `_shifted`; last sentence of Remark 7.12).
* `fareyGamma_sum`, `fareyGamma_m`, `fareyGamma_dvd_gcd_of_eq`, `fareyGamma_eq_iff`, `fareyGamma_eq_one_of_eq` — the arithmetic of Remark 7.12: `b'γ + bγ' = D`, `m = a'γ + aγ'`, a common value of `γ` and `γ'` divides `gcd(m, D)`, and, if `gcd(m, D) = 1`, `γ = γ'` exactly when `D = b + b'`, in which case `γ = γ' = 1`. `rem_gapvalues_gamma_eq_iff` states the last two claims for the `m` of the paper (`mRep α β h`), for which `gcd(m, D) = 1` holds.
* `window_gap_range_lt`, `window_gap_range_ncard_le_three`, `window_gap_range_three_values`, `window_gap_range_ncard_lt_three_iff`, `window_gap_range_ncard_eq_three_iff` — Remark 7.12: for `N < D` the gap values that occur are `γ` (if `b < N`), `γ'` (if `b' < N`) and `γ + γ'`; at most three distinct values occur; if three occur, they are `x`, `y` and `x + y` for two different positive integers, so the largest is the sum of the other two; for `N < D`, fewer than three occur exactly when a count `N − b` or `N − b'` vanishes or `γ = γ'`, and three occur exactly when `b < N`, `b' < N` and `γ ≠ γ'`. The bound by three and the statement on three values need no hypothesis on `N`: for `N ≥ D` at most two values occur, by Corollary 7.11 (b). `window_gap_range_ncard_le_three_multiset` and `window_gap_range_three_values_multiset` are these two statements for a multiset enumeration.
* `rem_gapvalues_range_set`, `rem_gapvalues_ncard_le_three_set`, `rem_gapvalues_three_values_set`, `rem_gapvalues_ncard_lt_three_iff_set`, `rem_gapvalues_ncard_eq_three_iff_set`, and the same names with `multiset` in place of `set` — these five statements of Remark 7.12 for the strip of Section 2, in both conventions, with `m = mRep α β h`. The suffix `_levels` marks the versions for the lattice points with level in an arbitrary interval `[a, b]`, and the suffix `_shifted` those for the shifted window of Corollary 7.8 with `N_t` in place of `N`.

The comparison with the literature in Remark 7.12 is prose and has no Lean counterpart; its sentence on Euclidean gap lengths is `euclidDist_orthProj` in `Euclidean.lean`.

## Scope: remarks of the paper (`Remarks.lean`)

`Remarks.lean` states the remarks that interpret `N` and `D` and settle the boundary cases, in the notation of the paper (levels `r`, residues `c_r`, accepted lattice points). The statements for Remarks 3.2, 3.3 and 5.4, Sections 2.3–2.5, 4.1, 4.2 and 6.1, Corollary 4.2, Lemmas 4.3 and 4.4 and the proofs of Theorems 5.1 and 6.1 are about the strip of Section 2, its levels and the residues `c_r`. Some of them are more general than the strip: those for Lemmas 4.3 and 4.4 hold for every interval of levels, those for Section 2.3 for every set of lattice points with a nondecreasing enumeration, and `invariant_add_direction` and `ptilde_mul_direction` are identities for all lattice points and all integers `k`. The statements for Remark 7.9 are about windows of levels, the lattice points on them, and the numbers `N` and `N_t` of levels they contain.

* `card_levels`, `invariant_image_acceptedPoints` — Remark 3.2: `N` is the number of integers in `[−ωβ, ωα]`, and every one of these levels is the invariant of an accepted lattice point.
* `ptilde_image_level` — Remark 3.3: the projected values on the level `r` form the arithmetic progression `{c_r + k D}` with common difference `D`. (The second half of the remark, `D = ‖(β, α)‖²`, is `euclidDist_direction_sq` in `Euclidean.lean`.)
* `dvd_iff_intCast_eq_c_r` — Section 4.2: `D` divides `βp̃ + αr` if and only if `p̃ ≡ c_r (mod D)`; this is the integrality condition on `x` behind the congruence that defines `c_r`.
* `invariant_add_direction` — Section 4.1: the invariant `r = αx − βy` is constant along each track, since the step `(β, α)` does not change it.
* `c_r_eq_residue_bijection` — Corollary 4.2: the residue `c_r` depends only on the class of `r` modulo `D`, and on these classes the map `r ↦ c_r` is the bijection `residue_bijection` of `Basic.lean`.
* `residue_distribution_levels`, `non_uniform_residue_distribution_levels`, `uniform_residue_distribution_levels` — Lemmas 4.3 and 4.4 as statements about the residues `c_r` of an interval `[a, b]` of levels, instead of the hit counter of `Basic.lean`. The second one is the case `D ∤ N` of Lemma 4.3: `0 < s < D`, some class is hit `q + 1` times and some class `q` times, so the residues are not uniformly distributed.
* `acceptedPoints_zero`, `ptilde_mul_direction`, `gap_omega_zero`, `isMultisetPeriodOf_omega_zero` — Section 2.5 (the case `ω = 0`): the accepted lattice points are the multiples `k (β, α)`, their projected values are `k D`, all gaps equal `D`, and the period length is `1`. `two_le_sq_add_sq` and `levelNumber_omega_zero`: `D ≥ 2` for positive `α` and `β`, and for `ω = 0` we have `N = 1` and `D ∤ N`, so the right-hand side of the formula of Theorem 3.1 is `N = 1`.
* `ptilde_acceptedPoints_unbounded` — Sections 2.4 and 6.1: for `ω ≥ 0` the projected values of the accepted lattice points are unbounded in both directions.
* `exists_zero_gap_iff`, `enumeration_fibre_ordConnected`, `ncard_enumeration_fibre`, `ncard_zero_gaps_add_one` — Section 2.3 (multiset convention), for a nondecreasing enumeration of an arbitrary set of lattice points: a zero gap occurs exactly when two distinct points have the same projected value; the entries with a given value are consecutive; `k` points with the same value give `k` entries and, for finite `k ≥ 1`, `k − 1` zero gaps between them.
* `card_accepted_fibre_of_dvd`, `accepted_fibre_subsingleton_of_lt`, `image_ptilde_acceptedPoints_of_ge` — the multiplicities in the proofs of Theorems 5.1 and 6.1: if `D ∣ N`, the number of accepted lattice points with a given projected value is `N / D`; if `N < D`, at most one accepted lattice point has a given projected value; if `N ≥ D`, every integer is a projected value.
* `boundary_existsUnique`, `boundary_gap` — Remark 5.4 (the case `N = D`): every integer is a projected value with multiplicity `1`, and all gaps equal `1`. The other two clauses of the remark are in `Corollaries.lean`: `λ_multiset = 1` is `multiset_period_eq_one_of_eq`, and the agreement of the two conventions at `N = D` is the case `N = D` of `isSetPeriodOf_iff_isMultisetPeriodOf` and of `cor_setlemultiset`; `set_period_eq_one_of_ge` gives `λ_set = 1` there (Theorem 6.1, case `N ≥ D`).
* Remark 7.9:
  * `count_hits_unit_shift` — replacing the first level `r0` by `r0 + k` translates the multiplicity function by `u · k`.
  * `IsWindowEnum.exists_shift_of_first_level`, `IsWindowSetEnum.exists_shift_of_first_level` — hence the enumerations of two windows with `N` levels and the first levels `r0` and `r0'` differ by a translation by an integer `c ≡ u (r0' − r0)` and a shift of the index, in both conventions. `gap_shifted_eq_of_levelCount_eq` and `set_gap_shifted_eq_of_levelCount_eq` say this for the shifted windows of Corollary 7.8: if `N_t = N_{t'}`, the gap sequences of `C_t` and `C_{t'}` differ only by a shift of the index.
  * `ptilde_enumeration_levels_add`, `set_enumeration_levels_add` — the first sentence of the remark for the lattice points, in both conventions: the lattice points with level in `[a + k, b + k]` have the enumeration of those with level in `[a, b]` up to a translation by an integer `c ≡ c_k = m k` modulo `D` and a shift of the index. `ptilde_enumeration_shifted_of_levelCount_eq` and `set_enumeration_shifted_of_levelCount_eq` say this for the shifted windows of Corollary 7.8 with `N_t = N_{t'}`, where `k` is the difference of the first levels.
  * `levelCount_eq_or`, `exists_levelCount_eq_floor`, `exists_levelCount_eq_floor_add_one`, `exists_levelCount_eq_zero_iff` — with `w = ω(α + β)`, the shifted window contains `⌊w⌋` or `⌊w⌋ + 1` levels, both numbers occur as `t` varies, and the window is empty for some `t` exactly when `w < 1`.
  * `levelNumber_range` — the count `N` of the unshifted window takes every positive integer value except the multiples of `α + β`.
  * `exists_levelCount_eq_of_add_dvd` — the shifted windows realize counts that the unshifted window never attains: every positive multiple of `α + β` is a count `N_t` and not a count `N`.
  * `floors_jump_iff`, `levelNumber_jump_at_nat`, `levelNumber_jump_le_one` — the two floors of `N = ⌊ωα⌋ + ⌊ωβ⌋ + 1` jump simultaneously exactly at the positive integers `ω = k`, where `N` jumps from `k(α + β) − 1` to `k(α + β) + 1`; at every other `ω > 0` the jump of `N` has size at most `1`. A floor jumps at `ω` if its value there exceeds its value at every `ω' < ω`, and the value before a jump of `N` is its value on an interval `(ω − δ, ω)`.
  * `sq_add_sq_eq_add_sq_sub`, `gcd_add_mul`, `gcd_add_sq`, `add_dvd_add_sq_iff`, `exists_levelNumber_eq_D` — `D = (α + β)² − 2αβ` and `gcd(α + β, αβ) = 1` give `gcd(α + β, D) = gcd(α + β, 2)`, so `α + β` divides `D` only for `α = β = 1`, and for every other slope the unshifted window attains `N = D`.
  * `not_dvd_levelNumber_slope_one`, `exists_dvd_levelCount_slope_one` — for the slope `1` the unshifted window is never degenerate, while a shifted window can be.

## Scope: orthogonal projection and Euclidean gaps (`Euclidean.lean`)

The paper projects the accepted lattice points orthogonally onto the line `f(x) = (α/β) x` and takes the Euclidean distances between consecutive projected points (Sections 2.2 and 2.4); the other files work with the integer coordinate `p̃ = βx + αy`. `Euclidean.lean` shows that the Euclidean gap sequence is the integer one divided by `√D`, so both period theorems hold for it unchanged.

* `toPlane`, `orthProj`, `euclidDist` — a lattice point as a point of the plane, the projection matrix of Section 2.2 and the Euclidean distance; `euclidDist_eq_dist` identifies `euclidDist` with the distance of Mathlib's `EuclideanSpace ℝ (Fin 2)`.
* `orthProj_on_line`, `orthProj_residual_orthogonal`, `eq_orthProj_of_on_line_of_orthogonal` — `orthProj` is the orthogonal projection onto `f`: the only point of the line whose residual is orthogonal to the line.
* `orthProj_fst` — the first coordinate of the projection of a point `(x, y)` of the plane is the paper's `p_x = β (βx + αy) / (α² + β²)`.
* `orthProj_toPlane_fst`, `orthProj_toPlane` — the projection of a lattice point is `(p̃ / D) · (β, α)`; its first coordinate is `β p̃ / D`.
* `euclidDist_orthProj` — the Euclidean distance between two projected lattice points is the absolute difference of their values `p̃`, divided by `√D`. `monotone_orthProj_fst_iff`: the order along the line is the order of `p̃`.
* `main_theorem_euclidean`, `set_main_theorem_euclidean` — Theorems 3.1 and 6.1 for the Euclidean gap sequence: its minimal period is `multisetPeriod α β ω`, respectively `setPeriod α β ω`.
* `exists_euclidean_enumeration`, `exists_euclidean_set_enumeration` — the enumerations of these two theorems exist.

## Scope: period dichotomy (`Dichotomy.lean`)

Section 8 of the paper works with a real slope `a > 0`, the strip `a (x − ω) ≤ y ≤ a x + ω` and the projection `p̃ (x, y) = x + a y` of `Irrational.lean`. `Dichotomy.lean` connects that normalisation with the rational theory of `Strip.lean` and proves Remark 8.2: the gap sequence has a finite period if and only if the slope is rational.

* `period_dichotomy`, `period_dichotomy_multiset` — Remark 8.2 in the set and in the multiset convention, for every positive slope, `ω > 0` and every admissible enumeration. `exists_enumeration_projectedSet` and `exists_enumeration_acceptedSet` show that these enumerations exist.
* `no_period_of_irrational` — Proposition 8.1 for every increasing enumeration of the projected set, where `prop_irrational` of `Irrational.lean` treats the enumeration constructed there. `exists_period_of_rational` is the rational side (Corollary 7.1 in the notation of Section 8).
* `dense_fract_orbit` — the density observation of Section 8: for irrational `a` the orbit `{−a m mod 1 : m ∈ ℤ}` lies in `[0, 1)` and is dense there. (The density of `s(ℤ²)` in `ℝ` is `dense_internal_image` of `Irrational.lean`, which is proved through Mathlib's classification of the additive subgroups of `ℝ`.)
* `range_ell`, `ell_add_period_sub`, `projectedSet_add_period` — Step 2 of the paper's proof of Proposition 8.1: the enumeration `(ℓ_i)` of `Irrational.lean` lists the projected set `Λ_A`; if the gap sequence has the period `λ`, then `ℓ_{i+λ} − ℓ_i = σ` for all `i`, where `σ = ℓ_λ − ℓ_0 > 0`, and `Λ_A + σ = Λ_A`. The last two are steps of a proof by contradiction: by `prop_irrational` there is no such `λ`, so their hypothesis is never satisfied.
* `window_inter_range_add_mem`, `eq_zero_of_window_inter_range_add_mem`, `sInternal_eq_zero_iff` — Step 3 of that proof: `A + v ⊆ A` gives `(W ∩ s(ℤ²)) + τ ⊆ W ∩ s(ℤ²)` for `τ = s(v)`; by the density of `s(ℤ²)` a real number `τ` with `(W ∩ s(ℤ²)) + τ ⊆ W` is `0`; and for irrational `a`, `s(v) = 0` only for `v = 0`.
* `mem_acceptedSet_iff_strip`, `acceptedPoints_eq_acceptedSet`, `tildeP_div` — the two files talk about the same objects: for `a = α / β` the accepted set of `Irrational.lean` is the set of `Strip.lean`, and the two projections differ by the factor `β`. `set_main_theorem_slope` and `main_theorem_slope` are Theorems 6.1 and 3.1 in the normalisation of Section 8; `exists_coprime_of_not_irrational` writes a positive rational slope as `α / β` with coprime positive integers.
* `invariant_eq_neg_mul_sInternal`, `sInternal_mem_W_iff` — footnote of Section 8: for `a = α / β` the invariant of Section 4.1 is `r = −β · s(x, y)`, and `s ∈ W = [−aω, ω]` corresponds to `r ∈ [−ωβ, ωα]`.
* `orthProjReal`, `orthProjReal_on_line`, `orthProjReal_residual_orthogonal`, `orthProjReal_div` — the orthogonal projection onto the line `y = a x`, for every real slope `a`: the projected point lies on the line, and its residual is orthogonal to the direction `(1, a)` of the line. For `a = α / β` it is `orthProj` of `Euclidean.lean`.
* `orthProjReal_eq_smul`, `orthProjReal_toPlane_eq_smul`, `euclidDist_unit_direction` — the signed position of a projected point along the line (proof of Proposition 8.1), for every real slope `a`: the projection of a point `(x, y)` of the plane is `t · u` with the unit vector `u = (1, a) / √(1 + a²)` of the line and `t = (x + a y) / √(1 + a²)`, so `t = p̃ / √(1 + a²)` for a lattice point. `orthProjReal_toPlane` gives the projection of a lattice point in coordinates: `(p̃ / (1 + a²)) · (1, a)`.
* `orthProjReal_toPlane_fst_le_iff`, `orthProjReal_toPlane_fst_lt_iff`, `monotone_orthProjReal_fst_iff` — `p̃` determines the order of the projected lattice points along the line, which is the order of their first coordinates, for every real slope `a`.
* `orthProjReal_injective`, `euclidDist_orthProjReal` — for irrational `a` the projection is injective on `ℤ²` (Proposition 8.1, second claim). For every real slope `a`, the distance between two projected lattice points is the absolute difference of their values `p̃`, divided by `√(1 + a²)`.
* `no_period_euclidean_of_irrational` — Proposition 8.1 for the Euclidean gap sequence of every enumeration of the projected points in increasing order along the line. `exists_euclidean_enumeration_of_irrational` shows that such an enumeration exists.

## Scope: worked examples (`Examples.lean`)

`Examples.lean` evaluates the definitions of the other files on the numbers that the paper prints, so each statement also checks that a Lean definition is the object of the paper. The parameter sets of the four figures of Sections 2 and 4 are treated in the same way.

* Example 5.2, `(α, β, ω) = (2, 1, 3)`: `example_degenerate_levelNumber` (`⌊ωα⌋ = 6`, `⌊ωβ⌋ = 3`, `N = 10`, `D = 5`, `D ∣ N` and `N / D = 2`), `example_degenerate` (`λ_multiset = 2`), `example_degenerate_gaps` (the gap sequence is `0, 1, 0, 1, …`).
* Example 5.3, `(3, 2, 5)`: `example_degenerate2_levelNumber` (`⌊ωα⌋ = 15`, `⌊ωβ⌋ = 10`, `N = 26`, `D = 13`, `D ∣ N` and `N / D = 2`), `example_degenerate2` (`λ_multiset = 2`).
* Example 6.3, `(2, 3, 2)`: `example_set_lt_levelNumber` (`⌊ωα⌋ = 4`, `⌊ωβ⌋ = 6`, `N = 11 < 13 = D`), `example_set_lt` (both period lengths are `11`).
* Example 6.4, `(2, 1, 3/2)`: `example_set_eq_levelNumber` (`N = 5`, `D = 5`, hence `N = D` and `N / D = 1`), `example_set_eq` (both period lengths are `1`).
* Example 6.5, `(3, 4, 4)`: `example_set_gt_levelNumber` (`⌊ωα⌋ = 12`, `⌊ωβ⌋ = 16`, `N = 29`, `D = 25`, `N = 1 · D + 4`, hence `N > D` and `D ∤ N`), `example_set_gt` (`λ_multiset = 29`, `λ_set = 1`), `example_set_gt_levels` (the strip consists of the lattice points with level `−16, …, 12`), `example_set_gt_m` (`m = 18`), `example_set_gt_heavy` and `example_set_gt_light` (the residue classes `5, 12, 16, 23` are hit twice, the others once), `example_set_gt_counts` (so four classes are hit twice and `21` once), `example_set_gt_preimages` (their preimages under multiplication by `m` are `9, 10, 11, 12`), `example_set_gt_stabilizer` (this cyclic interval has no translational symmetry except the identity), `example_set_gt_window_count` (every window `[p, p + 25)` of the `p̃`-axis with an integer `p` contains `29` projected entries, counted with multiplicity), `example_set_gt_window_count_real` (the same for a window `[x, x + 25)` with a real left end `x`), `example_set_gt_block` (every block of `29` multiset gaps has four zeros and `25` ones), `example_set_gt_block_sum` (the gaps of a block sum to `25`), `example_set_gt_values` (the set of projected values is all of `ℤ`), `example_set_gt_set_gaps` (every set-valued gap equals `1`).
* Example 7.10, `(2, 1, 3/2)` with `t = −1/4`: `example_offset_window` (the window is `[−3/2, 3]` for `t = 0` and `[−7/4, 11/4]` for `t = −1/4`, and the integers in it are `−1, …, 3` and `−1, 0, 1, 2`), `example_offset_levels` (a lattice point lies in the strip, or in the shifted strip, if and only if its level is one of these), `example_offset_levelCount` (`N_0 = 5`, `N_t = 4`), `example_offset_m` (`m = 3`; `D = 5` is in `example_set_eq_levelNumber`, which has the same `(α, β, ω)`), `example_offset_residues` (`2, 0, 3, 1`), `example_offset_values` (the projected values are the integers not congruent to `4` modulo `5`), `example_offset_periods` (both period lengths are `4`), `example_offset_block` and `example_offset_block_multiset` (in either convention every block of four gaps is `{1, 1, 1, 2}`), `example_offset_gaps` and `example_offset_gaps_multiset` (in either convention the gap sequence is `…, 1, 1, 1, 2, 1, 1, 1, 2, …`: up to a shift `k` of the index, the gap after position `i` is `2` if `4 ∣ i + k` and `1` otherwise).
* Example 7.13, `(2, 3, 1)`: `example_gapvalues_levelNumber` (`N = 6`, `D = 13`, `N < D`), `example_gapvalues_m` (`m = 8`), `example_gapvalues_farey` (`3/5` and `2/3` are consecutive in the Farey sequence of order `6`), `example_gapvalues_between` (`3/5 < m/D = 8/13 < 2/3`), `example_gapvalues_gammas` (`γ = 1`, `γ' = 2`), `example_gapvalues_levels` (the strip consists of the lattice points with level `−3, …, 2`), `example_gapvalues_block` and `example_gapvalues_block_multiset` (in either convention every block of six gaps has one gap `1`, three gaps `2` and two gaps `3`), `example_gapvalues_residues` (`2, 10, 5, 0, 8, 3`), `example_gapvalues_order` (after a value `p` that is a multiple of `13` the next six values are `p + 2`, `p + 3`, `p + 5`, `p + 8`, `p + 10`, `p + 13`), `example_gapvalues_order_zero` (the value `0` occurs, so the sorted values `0, 2, 3, 5, 8, 10, 13` do), `example_gapvalues_gaps` (after a multiple of `13` the next six gaps are `2, 1, 2, 3, 2, 3`), `example_gapvalues_order_zero_multiset` and `example_gapvalues_gaps_multiset` (the last two statements for a multiset enumeration).
* Figures 1 and 3, `(2, 1, 1)`: `figure_tracks_levelNumber` (`⌊ωα⌋ = 2`, `⌊ωβ⌋ = 1`, `N = 4`, `D = 5`), `figure_tracks_levels` (the levels are `r = −1, 0, 1, 2`: four tracks), `figure_construction_strip` (the strip is `2x − 2 ≤ y ≤ 2x + 1`), `figure_construction_points` (the accepted lattice points with `0 ≤ x ≤ 3` are the sixteen points drawn).
* Figure 2, `(α, β) = (1, 2)` and `ω ∈ [2, 5/2)`: `figure_conventions_levelNumber` (`⌊ωα⌋ = 2`, `⌊ωβ⌋ = 4`, `N = 7`, `D = 5`), `figure_conventions_levels` (the levels are `−4, …, 2`), `figure_conventions_m` (`m = 2`), `figure_conventions_multiplicities` (the classes `0, 1, 2, 3, 4` are hit `1, 1, 2, 1, 2` times), `figure_conventions_block` (multiset convention: every block of `7` gaps has two zeros and five ones), `figure_conventions_set_gaps` (set convention: all gaps equal `1`).
* Figure 4, `(3, 2, 17/3)`: `figure_heavy_levelNumber` (`⌊ωα⌋ = 17`, `⌊ωβ⌋ = 11`, `N = 29`, `D = 13`, `N = 2 · D + 3`), `figure_heavy_levels` (the levels are `−11, …, 17`), `figure_heavy_m` (`m = 5`), `figure_heavy_set` (in the `m`-stepping parametrization the classes `2, 3, 4` are hit three times and the other ten twice).

## Outside the formalisation

The mathematical content of every numbered statement of Sections 2 to 8 of the paper has a Lean counterpart. Outside the formalisation remain:

* the reports on the computational verification, namely Remark 3.4 and the last subsection of Section 6 (both period formulas checked against the CSV datasets in `../../tests/`, one of which was generated by an independent Python implementation) and Remark 7.14 (Corollaries 7.8 and 7.11 checked by the script `../../src/python/verify_offsets_and_gaps.py`);
* the comparisons with the literature: in Remark 7.12 the identification with the three-distance theorem and the references for the description through Farey neighbours, and in Remark 8.2 the last sentence, which points to Section 10.

Also not formalised: the drawings of the figures (their parameter sets and the numbers of their captions are in `Examples.lean`), and the prose of the paper (introduction, related literature, discussion).

## Correspondence with the paper

Table 1 of the paper lists the correspondence between paper results and Lean declarations, with line numbers for `Basic.lean` and `Strip.lean` (rational case) and `Irrational.lean` (irrational case).

For the other eleven files, the scope sections above name the results of the paper next to the declarations, and the docstrings in the files cite the paper's labels (`thm:main`, `cor:offset`, …).

## Versions

* Lean: `leanprover/lean4:v4.29.1` (pinned in `lean-toolchain`).
* Mathlib: `v4.29.1`, exact commit `5e932f97dd25535344f80f9dd8da3aab83df0fe6` (pinned in `lake-manifest.json`).

## Building

Install [`elan`](https://github.com/leanprover/elan); it will pick up the toolchain pinned in `lean-toolchain` automatically. Then, from this directory:

```
lake exe cache get   # download Mathlib build cache (recommended)
lake build
```

`lake build` should report `Build completed successfully` with no warnings. Three Mathlib style linters (`linter.style.longLine`, `linter.style.maxHeartbeats`, `linter.style.induction`) are silenced in `lakefile.toml`; their fixes would shift line numbers referenced by Table 1 of the companion paper.

## Layout

```
Lean/CutAndProject/
├── CutAndProject.lean           # entry point (imports the fourteen files)
├── CutAndProject/
│   ├── Basic.lean               # rational case, residue model (2,862 lines)
│   ├── Strip.lean               # rational case, strip level (863 lines)
│   ├── Irrational.lean          # irrational case (896 lines)
│   ├── Periods.lean             # periods of sequences, Lemma 4.5 (168 lines)
│   ├── Window.lean              # period theorems for arbitrary windows (588 lines)
│   ├── Levels.lean              # period theorems for level intervals (274 lines)
│   ├── Shifted.lean             # shifted window, Corollary 7.8 (189 lines)
│   ├── Corollaries.lean         # period lengths, Corollaries 6.2, 7.1–7.4, 7.6 (600 lines)
│   ├── Farey.lean               # consecutive Farey fractions (188 lines)
│   ├── GapValues.lean           # gap values, Corollary 7.11 (1,667 lines)
│   ├── Remarks.lean             # remarks of the paper (1,190 lines)
│   ├── Euclidean.lean           # orthogonal projection, Euclidean gaps (310 lines)
│   ├── Dichotomy.lean           # period dichotomy, Remark 8.2 (688 lines)
│   └── Examples.lean            # worked examples, figures (886 lines)
├── lakefile.toml                # build configuration
├── lake-manifest.json           # exact dependency revisions
├── lean-toolchain               # Lean version
└── README.md                    # this file
```
