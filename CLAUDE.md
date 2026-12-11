# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Project Overview

Mathematical research project on the period lengths of one-dimensional rational cut-and-project gap sequences (multiset and set conventions). The project has four components:
- **LaTeX** (`LaTeX/`): the paper `rational_cut_and_project_gap_periods.tex` and the proof-free `statements_compendium.tex`
- **Lean** (`Lean/CutAndProject/`): Lean 4 / Mathlib formalization of the paper, fourteen files in `CutAndProject/`, no `sorry`
- **C** (`src/c/multiset/` and `src/c/set/`): brute-force computation of period lengths, used to test the period formulas empirically
- **Python** (`src/python/`): verification of the paper's formulas against the CSVs in `tests/` and by direct lattice enumeration

## Build & Run Commands

### C Implementation

```bash
cd src/c/multiset
make all        # Build both performance (cnp) and debug (cnp_debug) versions
make perf       # Build optimized version only (-O3 -flto -funroll-loops -ffast-math)
make debug      # Build debug version only (-O0 -g)
make clean      # Remove binaries and object files
./cnp           # Run performance version
./cnp_debug     # Run debug version
```

### Python Implementation

```bash
cd src/python
make run        # Run verify_paper.py against tests/*.csv, then verify_offsets_and_gaps.py (Python stdlib only, no venv needed)
make clean      # Remove venv and __pycache__
```

### Lean Formalization

```bash
cd Lean/CutAndProject
lake exe cache get   # download the Mathlib build cache
lake build
python3 ../../docs/superpowers/plans/2026-12-09-lean-full-formalization/check.py final
```

`check.py final` needs a finished `lake build`. It checks that every statement of `Skeleton.lean` (same folder; statements only, one `sorry` each, not part of the Lake package) occurs word for word in its Lean file, that these theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, and that `Basic.lean`, `Irrational.lean` and `Strip.lean` are the pinned files (line count and git blob hash recorded in `check.py`).

Table 1 of the paper cites declarations of `Basic.lean`, `Irrational.lean` and `Strip.lean` by **line number**. Do not add or remove lines in these three files; if that cannot be avoided, update Table 1 in the same change.

### Paper

```bash
cd LaTeX
latexmk -pdf rational_cut_and_project_gap_periods.tex
latexmk -pdf statements_compendium.tex
```

The compendium quotes the statements of the paper; a statement changed in one file must be changed in the other.

### Companion Repository

The paper and the paper of the companion repository `three-gap-theorem-lean` cite each other by tagged version. `python3 check_companions.py` (repository root; expects the companion repository checked out next to this one) verifies both citations; run it before tagging.

## Configuration Before Running C Code

Edit `src/c/multiset/constants.h` before building/running:

- `X_MIN`, `X_MAX`: x-interval for computation (default: 0 to 1,000,000)
- `NUMBER_OF_NUMBER_OF_CONJECTURE_TESTS`: Number of random test iterations (default: 1000)
- `TASKS`: Bitwise flags selecting what `main` runs; the flag names are listed in `main.c` (as checked in: `GENERATE_CONJECTURE_DEGENERATE_CSV`)
- `CREATE_FILE_TO_FIND_A_PATTERN`: `true` writes the pattern CSV (as checked in: `true`)
- `MAX_PERIOD_ARRAY_SIZE`: Controls memory allocation of 8-byte entries (defaults: 10,000,000 ≈ 80 MB in `src/c/multiset/`, 4,000,000,000 ≈ 32 GB in `src/c/set/`)

## Architecture

### C Code Structure

**`main.c`** — Entry point: allocates aligned memory (`dx` array), then dispatches on the `TASKS` flags.

**`mathematics.h` / `mathematics.c`** — Core algorithm. Key types:
- `number_t` (`int_fast64_t`): Primary integer type
- `rational_t`: Struct with `numerator`/`denominator` fields

Key functions:
- `lambda(α, β, γ, δ, x_min, x_max, sort, dx)`: Core computation — iterates x in [x_min, x_max], finds valid y integers, computes Euclidean distances, then finds period length
- `find_period_length()`: Brute-force period detection
- `dx_alloc()`: Allocates aligned memory for distance arrays
- Rational arithmetic: `rational_add`, `rational_subtract`, `rational_floor`, `rational_ceil`, `shorten`

**`test.c`** — Unit tests for GCD, rational arithmetic, and period-finding logic.

**`conjectures.c`** — Tests the period formula (λ = N if D ∤ N, else N / D; a conjecture when the code was written, now Theorem 3.1 of the paper) on random coprime α, β and rational ω, re-checks it against a CSV, and generates the CSV of degenerate cases (D | N).

### Python Code Structure

**`verify_paper.py`** reads CSVs from `tests/` and verifies both period theorems and the window-parameter corollaries (Section 7.1) of `LaTeX/rational_cut_and_project_gap_periods.tex`. Defaults to `../../tests/multiset_and_set_new_find_patterns_51012_lines.csv`, `../../tests/multiset_and_set_degenerate_patterns_5000_lines.csv`, and `../../tests/set_theorem_balanced_test.csv`. No CSV row has ω = 0, so the script also checks that boundary case of Corollary 7.3 by direct lattice enumeration (`verify_omega_zero`, all coprime α, β ≤ 12, with ω = 1 as a control of the enumerator). Pure stdlib — no external dependencies.

**`verify_offsets_and_gaps.py`** checks the shifted-window formula (Corollary 7.8) and the gap values with their frequencies (Corollary 7.11) by direct lattice enumeration on 20,000 pseudo-random windows (fixed seed, no input files). The counts it prints are quoted in the paper (Remark 7.14, label `rem:verification_offsets`); after a change of the sampler or its settings, update that remark and the script's `QUOTED_IN_PAPER` table together. Pure stdlib — no external dependencies.

Earlier exploratory scripts (`main.py` with XGBoost / OLS / curve-fit, `anomaly.py`, `test_conjecture_7.py`, plus the older 70 977-line dataset) are archived under `experiments/src/`.

### Data Flow

C program → CSV file (`tests/*.csv`) → `verify_paper.py` → pass/fail report against the paper's claims.

The C program can generate the pattern CSV by setting `CREATE_FILE_TO_FIND_A_PATTERN true` in `constants.h`.

## Mathematical Context

The project studies cut-and-project sequences defined by coprime α, β ∈ ℕ and a window parameter ω ≥ 0. The lattice points of the strip are projected onto f(x) = (α/β)x and sorted; λ is the minimal period of the sequence of consecutive gaps. With N = ⌊ωα⌋ + ⌊ωβ⌋ + 1 and D = α² + β², the paper proves λ_multiset = N if D ∤ N and N / D if D | N (projected points counted with multiplicity), and λ_set = N if N < D and 1 if N ≥ D (multiplicities discarded). For positive irrational slope and ω > 0 the gap sequence has no finite period.
