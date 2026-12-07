# CutAndProject — Lean 4 Formalisation

This directory contains a Lean 4 formalisation of the two rational minimal-period theorems and the irrational aperiodicity result for one-dimensional cut-and-project gap sequences proved in `../../LaTeX/rational_cut_and_project_gap_periods.tex`.

The formalisation comprises approximately 4,620 lines of verified code split across three files in `CutAndProject/`, and contains no `sorry`, `admit`, or `axiom`.

* `Basic.lean` (~2,860 lines) — rational case: both period theorems (multiset and set conventions) for the residue model.
* `Strip.lean` (~860 lines) — rational case: the strip-to-residue reduction, and both period theorems for the accepted lattice points of the strip itself.
* `Irrational.lean` (~900 lines) — irrational case: aperiodicity of the projected gap sequence for irrational slope.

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

`main_theorem_strip_of_fibres` is a variant for an arbitrary nondecreasing sequence with the multiplicities of the projected multiset. `card_fibre_of_level_interval` gives the fibre count for an arbitrary interval of levels (a shifted window); the period theorems themselves are stated for the unshifted window only.

Part 4 rests on four lemmas of `Basic.lean` about the quantile function `V_unit`: `V_unit_lt_D`, `V_unit_eq_iff`, `cumulative_hits_unit_mono` and `V_unit_fiber_card`.

Not formalised: the rescaling between the orthogonal projection and the coordinate `β x + α y`, and the corollaries of the paper (Corollary 6.2 and Section 7).

## Scope: irrational case (`Irrational.lean`)

For positive irrational slope `a` and window parameter `ω > 0`, `Irrational.lean` proves Proposition 8.1 of the paper (Section "The Irrational Case"): the projected gap sequence has no finite period. The headline theorem is `prop_irrational`; the corollary `tildeP_injOn_acceptedSet` formalises the second clause ("multiset and set conventions coincide" because the projection is injective on `ℤ²`).

Beyond the proposition itself, the file establishes the supporting infrastructure used implicitly in the paper proof: local finiteness of `tildeP(A)`, bi-infinite unboundedness, and the resulting `ℤ`-indexed enumeration of accepted projected points (assembled via Mathlib's `orderIsoIntOfLinearSuccPredArch`). Kronecker density of `ℤ + a·ℤ ⊂ ℝ` is reduced to Mathlib's `dense_addSubgroupClosure_pair_iff`.

## Correspondence with the paper

Table 1 of the paper lists the correspondence between paper results and Lean declarations, with line numbers for `Basic.lean` and `Strip.lean` (rational case) and `Irrational.lean` (irrational case).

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
├── CutAndProject.lean           # entry point (imports Basic, Irrational and Strip)
├── CutAndProject/
│   ├── Basic.lean               # rational case, residue model (~2,860 lines)
│   ├── Strip.lean               # rational case, strip level (~860 lines)
│   └── Irrational.lean          # irrational case (~900 lines)
├── lakefile.toml                # build configuration
├── lake-manifest.json           # exact dependency revisions
├── lean-toolchain               # Lean version
└── README.md                    # this file
```
