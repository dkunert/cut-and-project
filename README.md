# cut-and-project

Period length formulas for one-dimensional cut-and-project gap sequences, with
explicit rational-slope formulas and the complementary irrational
aperiodicity statement formalized in Lean 4.

## Setup

For coprime $\alpha, \beta \in \mathbb{N}$ and a window parameter
$\omega \in \mathbb{R}_{\ge 0}$, the set of accepted lattice points is

$$
C = \lbrace (x, y) \in \mathbb{Z}^2 \mid y \in [\tfrac{\alpha}{\beta}(x-\omega),\tfrac{\alpha}{\beta}x+\omega] \rbrace.
$$

After projecting orthogonally onto $f(x) = (\alpha/\beta)x$ and
sorting, the resulting sequence of consecutive gaps
$(d^{(i)})_{i \in \mathbb{Z}}$ has minimal period $\lambda$.

## Main results

With

$$
N = \lfloor\omega\alpha\rfloor + \lfloor\omega\beta\rfloor + 1,
\qquad
D = \alpha^2 + \beta^2,
$$

counting projected points with multiplicity gives

$$
\lambda_{\mathrm{multiset}} =
\begin{cases}
N & \text{if } D \nmid N, \\
N/D & \text{if } D \mid N,
\end{cases}
$$

while discarding multiplicities gives

$$
\lambda_{\mathrm{set}} =
\begin{cases}
N & \text{if } N < D, \\
1 & \text{if } N \ge D.
\end{cases}
$$

In every case $\lambda_{\mathrm{set}}$ divides $\lambda_{\mathrm{multiset}}$
(so in particular $\lambda_{\mathrm{set}} \le \lambda_{\mathrm{multiset}}$),
with equality if and only if $N \le D$.

For positive irrational slope and window parameter $\omega > 0$, the
projected set has no coincident projected values, and its gap sequence has
no finite period.

## Paper

- `LaTeX/rational_cut_and_project_gap_periods.tex` — main paper
  (statements, proofs, related-literature discussion, and Lean
  correspondence in Table 1).
- **[Download the PDF](https://github.com/dkunert/cut-and-project/releases/latest/download/rational_cut_and_project_gap_periods.pdf)**
  (built by CI from the latest tagged release).
- `LaTeX/statements_compendium.tex` — companion compendium: the formal
  statements of the main paper without proofs, under the same numbers.
  Build it with `latexmk -pdf statements_compendium.tex` in `LaTeX/`.

## Companion work

The three-gap (Steinhaus) theorem — that the gaps of
$\lbrace i\alpha/\beta \bmod 1 : 0 \le i < N \rbrace$ take **at most three
distinct lengths** — is complementary to the period results here: this work
gives the *period* of the rational gap sequence, while the three-gap theorem
bounds the *number of distinct gap lengths* in a single window. A
self-contained Lean 4 / Mathlib formalization of the three-gap theorem,
uniform in the rotation number (rational and irrational alike), is given in a
companion project:
<https://github.com/dkunert/three-gap-theorem-lean>.

## Lean 4 formalization

The paper is formalized in `Lean/CutAndProject/CutAndProject/` across
fourteen files, totaling 11,407 lines with no `sorry`, `admit`, or
`axiom`; its declarations depend on no axioms other than `propext`,
`Classical.choice` and `Quot.sound`. Three files (4,621 lines) prove the
period theorems:

- `Basic.lean` (2,862 lines) — both period theorems for the residue
  model of the rational case (multiset and set conventions).
- `Strip.lean` (863 lines) — the strip-to-residue reduction, and both
  period theorems for the accepted lattice points of the strip itself.
- `Irrational.lean` (896 lines) — Proposition 8.1 of the paper:
  for positive irrational slope and window parameter $\omega > 0$,
  the projected gap sequence has no finite period.

Eleven further files (6,786 lines) cover the corollaries, remarks and
worked examples of the paper:

- `Periods.lean`, `Window.lean`, `Levels.lean` — periods of sequences
  (Lemma 4.5), and both period theorems for an arbitrary window of
  levels and for the lattice points whose level lies in an arbitrary
  interval.
- `Shifted.lean` — Corollary 7.8 (shifted window).
- `Corollaries.lean` — Proposition 4.7, Theorem 5.1, Corollaries 6.2,
  7.1–7.4 and 7.6 and Remarks 7.5 and 7.7 as statements about the period
  lengths, and the account of the set convention in the preamble of
  Section 7.1.
- `Farey.lean`, `GapValues.lean` — consecutive Farey fractions, and
  Corollary 7.11 (gap values and their frequencies) with Remark 7.12.
- `Remarks.lean` — Remarks 3.2, 3.3, 5.4 and 7.9, statements of
  Sections 2.3–2.5, 4.1, 4.2 and 6.1, Corollary 4.2 and Lemmas 4.3 and
  4.4 in the notation of the paper, and the multiplicities in the
  proofs of Theorems 5.1 and 6.1.
- `Euclidean.lean` — the orthogonal projection, and both period
  theorems for the Euclidean gap sequence.
- `Dichotomy.lean` — Remark 8.2 (period dichotomy), and the steps of
  the proof of Proposition 8.1.
- `Examples.lean` — the worked examples, and the parameter sets of the
  figures.

[`Lean/CutAndProject/README.md`](Lean/CutAndProject/README.md) describes
every file and names its declarations next to the results of the paper.

The headline theorems for the rational case are:

- `main_theorem_strip` — multiset period. For every enumeration of the
  accepted lattice points by $\mathbb{Z}$, each point once, in
  nondecreasing order of $\tilde p = \beta x + \alpha y$, the gap
  sequence has minimal period $N/D$ if $D \mid N$, and $N$ otherwise.
- `set_main_theorem_strip` — set period. For every strictly increasing
  enumeration of the set of projected values, the gap sequence has
  minimal period $N$ if $N < D$, and $1$ otherwise.

Neither statement mentions residues. Both are derived from the
residue-model theorems `main_theorem_geometric_concrete` and
`set_main_theorem_geometric_concrete` of `Basic.lean`, which thread the
geometric residue map $c_r \equiv -\alpha\beta^{-1}r \pmod{D}$ through
to the concrete period statement. `exists_strip_enumeration` and
`exists_strip_set_enumeration` show that such enumerations exist. For
`Basic.lean`, `Strip.lean` and `Irrational.lean`, a line-by-line
correspondence between paper results and Lean declarations is given in
Table 1 of the paper.

### Architecture

The proof of the two period theorems has two layers, both
machine-checked.

**Layer 1 (`Strip.lean`):** The strip geometry and projection are
reduced to an enumeration of the residues modulo $D$ of $N$ consecutive
integers under the multiplier $m = -\alpha\beta^{-1}$ (Sections 2,
4.1 and 4.2 of the paper): for every integer $p$, the accepted lattice
points with $\beta x + \alpha y = p$ correspond bijectively to the
levels $r$ with $c_r \equiv p \pmod{D}$ (`invariant_bijOn`,
`card_accepted_fibre`).

**Layer 2 (`Basic.lean`):** Starting from the residue model, Lean
proves coprimality, residue distribution (uniform and non-uniform),
the cyclic-interval structure, the trivial stabilizer lemma, generic
minimality, the degenerate case, and the case dispatch — for both the
multiset and set conventions. The abstract typeclass
`GeometricProjection` is instantiated for the normalized residue map
($u = 1$); the concrete instance `GeometricProjectionConcrete`
discharges its four hypotheses. The geometric multiplier is handled by
dedicated theorems for an arbitrary unit $u$
(`main_theorem_unit_concrete`, `set_main_theorem_unit`), which
`main_theorem_geometric_concrete` and
`set_main_theorem_geometric_concrete` specialize to
$u = -\alpha\beta^{-1}$. The set-valued enumeration mirrors the
multiset construction with multiplicities flattened to $\{0,1\}$.

`Strip.lean` then joins the two layers: the combinatorial sequences of
Layer 2 enumerate the projected points, and such an enumeration is
unique up to a shift of the index, which does not change the period.

The eleven further files go beyond the coordinate
$\tilde p = \beta x + \alpha y$ and the window of Section 2 of the
paper. `Euclidean.lean` formalizes the passage from the orthogonal
projection to $\tilde p$ and proves both theorems for the Euclidean gap
sequences (`main_theorem_euclidean`, `set_main_theorem_euclidean`).
`Corollaries.lean` proves Corollary 6.2 and the corollaries of
Section 7.1, `Shifted.lean` proves Corollary 7.8 (`main_theorem_shifted`,
`set_main_theorem_shifted`), `GapValues.lean` proves Corollary 7.11, and
`Dichotomy.lean` proves the dichotomy of Remark 8.2.

The mathematical content of every numbered statement of Sections 2 to 8
of the paper has a Lean counterpart. Outside the formalization remain
the reports on the computational verification (Remarks 3.4 and 7.14,
and Section 6.5) and the comparisons with the literature in
Remarks 7.12 and 8.2.

### Relation to Mathlib

The proofs use classical residue counting. To the author's knowledge, the
minimal-period formula for the multiset gap sequence does not appear
explicitly in the standard references (Section 10 of the paper); this
formalization verifies it and its set-valued counterpart in Lean. The
number-theoretic core (no cut-and-project semantics) largely overlaps with
existing Mathlib:

- **Per-class residue count.** `count_hits D r0 N x` (`Basic.lean`, section
  `ResidueDistribution`) counts how many of the `N` consecutive integers
  `r0, …, r0 + N − 1` fall in residue class `x` mod `D`. Mathlib counts these
  integers in `Nat.Ico_filter_modEq_card` (interval `[r0, r0 + N)`). After
  shifting the interval to start at zero, `Nat.count_modEq_card` gives the
  closed value `⌊N/D⌋ + [v < N % D]`, where `v` is the least nonnegative
  representative of `x − r0` mod `D`. Both lemmas are in
  `Mathlib/Data/Int/CardIntervalMod.lean`. The supporting lemmas
  `count_hits_D` / `_lt_D` / `_mul_D` / `_eq` reprove the form `⌊N/D⌋ + c` with
  `c ≤ 1`; which classes receive the extra hit is `heavy_set_is_cyclic_interval`.
  The counts thus take at most two values, `⌊N/D⌋` and `⌊N/D⌋ + 1`; that is,
  they are equitable (`Set.EquitableOn`), by the characterization
  `Set.equitableOn_iff_exists_eq_eq_add_one`.
- **Aggregate distribution over `ZMod D`.** `residue_distribution` packages the
  aggregate counts (exactly `N % D` heavy classes, `D − N % D` light;
  `uniform_residue_distribution` is the `D ∣ N` case), and
  `residue_distribution_unit` adds invariance under multiplication by a unit of
  `(ZMod D)ˣ`. The abstract `n % k` / `k − n % k` split is mirrored by
  `IsEquipartition.card_large_parts_eq_mod` / `card_small_parts_eq_mod`; the
  specialization to residue classes over `ZMod D` (with the unit-invariance) does
  not appear to be packaged as a single named result, but it is a short corollary
  of the above rather than new mathematics.
- **Cyclic-interval stabilizer** (`Basic.lean`, section `Minimality`):
  `cyclic_interval_stabilizer_trivial` — a proper nonempty cyclic interval of
  residues mod `D` has trivial translation stabilizer. This one looks more
  genuinely absent from Mathlib, though niche.

In short: the per-class counting is already in Mathlib (`CardIntervalMod`); what
is specific here is the aggregate/unit-invariant packaging over `ZMod D`, kept
local. This is the author's reading of Mathlib; it has not been confirmed by
the Mathlib maintainers.

### Versions

- Lean: `leanprover/lean4:v4.29.1` (pinned in
  `Lean/CutAndProject/lean-toolchain`).
- Mathlib: `v4.29.1`, exact commit
  `5e932f97dd25535344f80f9dd8da3aab83df0fe6` (pinned in
  `Lean/CutAndProject/lake-manifest.json`).

### Building

Install [`elan`](https://github.com/leanprover/elan) (this picks up
the pinned toolchain automatically), then:

```
cd Lean/CutAndProject
lake exe cache get   # download Mathlib build cache (recommended)
lake build
```

## Code

### C (`src/c/`)

Two C codebases compute period lengths over large parameter sweeps,
used to verify the theorems empirically.

- `src/c/multiset/` — multiset period.
- `src/c/set/` — set period.

Each subdirectory has its own `constants.h` (runtime configuration:
memory limits, $x$-range, conjecture-test counts, output formats) and
a `Makefile` with targets `make all` / `make perf` / `make debug` /
`make clean`.

> **Note:** `MAX_PERIOD_ARRAY_SIZE` controls a single allocation of
> 8-byte entries; the defaults are $10^7$ ($\approx 80$ MB) in
> `src/c/multiset/` and $4 \times 10^9$ ($\approx 32$ GB) in
> `src/c/set/`. Adjust before building.

### Python (`src/python/`)

- `verify_paper.py` — checks both period theorems and the corollaries
  on the window parameter (Section 7.1 of the paper) against the
  six-column CSVs in `tests/`. No CSV row has $\omega = 0$; this
  boundary case of Corollary 7.3 is checked by direct lattice
  enumeration for all coprime $\alpha, \beta \le 12$. Pure stdlib, no
  dependencies.
- `verify_offsets_and_gaps.py` — checks the shifted-window formula
  (Corollary 7.8) and the gap values with their frequencies
  (Corollary 7.11) by direct lattice enumeration on 20,000
  pseudo-random windows with a fixed seed. Needs no input files. Pure
  stdlib, no dependencies.
- Targets: `make run` (both checks) / `make clean`.
- `recompute_broken_set_periods.py` — utility that recomputes
  `period_set` for any CSV row whose value is a negative sentinel
  (i.e. an aborted C-side run). Computes the set period from the
  residue model independently of the theorem; requires `numpy`.
- `generate_set_test_file.py` — generates an independent
  set/multiset CSV (`tests/set_theorem_balanced_test.csv`) from
  Python implementations of both period algorithms.

## Provenance

The central conjecture of this work, and the observation that it can be
proved via Bézout's lemma, come from the author's earlier work; the
first versions of the C search code were likewise written by the author,
and were subsequently developed further with AI assistance. Beyond that,
the author used ChatGPT, Gemini, and Claude as AI assistants during
mathematical exploration, drafting, proof construction, and the
creation of the Lean formalization, all under the author's direction.
The author has independently verified the mathematical content and
accepts full responsibility for the results and any errors. The
correctness of the Lean formalization rests not on this provenance but
on the Lean 4 kernel: anyone can rebuild it and inspect the axioms its
theorems depend on (only `propext`, `Classical.choice` and `Quot.sound`;
the source contains no `sorry`, `admit`, or `axiom`).

## License

MIT — see [`LICENSE`](LICENSE). © 2026 Dirk Kunert.
