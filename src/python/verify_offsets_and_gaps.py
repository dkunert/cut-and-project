#!/usr/bin/env python3
"""
Check the extensions of Section 7 of the paper by direct lattice enumeration.

Statement numbers are those of LaTeX/rational_cut_and_project_gap_periods.tex;
the LaTeX labels are given in brackets.

  * Corollary 7.8 [cor:offset] (shifted window).  Shift the strip
    transversally by an offset t, so that the window of the invariant
    r = alpha*x - beta*y is
        I_t = [t - omega*beta, t + omega*alpha],
    and let N_t = floor(t + omega*alpha) - ceil(t - omega*beta) + 1 be the
    number of integers in I_t.  For N_t >= 1 the claim is
        lambda_multiset = N_t        if D does not divide N_t
                        = N_t / D    if D divides N_t
        lambda_set      = N_t        if N_t <  D
                        = 1          if N_t >= D
    with D = alpha^2 + beta^2, and for N_t = 0 (no integer in the window)
    that no lattice point is accepted.

  * Corollary 7.11 [cor:gapvalues] (gap values and their frequencies).  Let
    m in {1, ..., D-1} represent -alpha * beta^(-1) modulo D.
      (a) N < D:  with the neighbours a/b < m/D < a'/b' of m/D in the Farey
          sequence of order N and
              gamma = b*m - a*D,    gamma' = a'*D - b'*m,
          every block of N consecutive gaps has N - b gaps gamma, N - b'
          gaps gamma' and b + b' - N gaps gamma + gamma'.
      (b) N >= D: every set-valued gap is 1; every block of N consecutive
          multiset gaps has D ones and N - D zeros.
    Both parts are checked for shifted windows as well (N_t in place of N).

  * The facts stated in Remarks 7.9 [rem:offset] and 7.12 [rem:gapvalues],
    and Examples 7.10 [ex:offset] and 7.13 [ex:gapvalues].

Method.  The data are produced without the residue description of the
paper: the accepted lattice points are enumerated from the strip inequality,
projected with p = beta*x + alpha*y and sorted, and the minimal period of
the gap sequence is found by brute force.  The formulas above enter only on
the expected side.  In addition, the steps of the proof of Corollary 7.11
are replayed on the residues: the two identities for the Farey neighbours,
and the claim that the proposed step h_j is the cyclic gap at x_j.

The enumerated range 0 <= p < PERIODS * D is long enough to determine the
minimal period.  The translation (x, y) -> (x + beta, y + alpha) keeps r
and adds D to p, so the gap sequence has a period n equal to the number of
entries per length D.  A word of length 2n - 1 or more that is cut from an
n-periodic sequence and repeats under a shift s < n forces the period
gcd(n, s) on the whole sequence (Fine and Wilf), so the smallest shift
found in the enumerated word is the minimal period.

Reproducibility.  Every pseudo-random choice is derived from
random.Random(SEED).random(), the one output whose sequence the Python
documentation guarantees across versions.  The windows, and the counts
printed at the end, are therefore the same on every Python 3; the script
says whether they are the counts quoted in the paper.

This is a consistency check.  The statements are proved in the paper, and
the proofs do not depend on it.

Pure standard library; no third-party dependencies, no input files.
Exit status 0 if every check passes, 1 otherwise.
"""

import random
import sys
from collections import Counter
from fractions import Fraction
from math import ceil, floor, gcd

SEED = 20261207
WINDOWS = 20000       # number of pseudo-random windows, pairwise distinct
PERIODS = 4           # the range 0 <= p < PERIODS * D is enumerated
MAX_AB = 12           # alpha, beta <= MAX_AB

# The counts quoted in the paper [rem:verification_offsets].  They belong to
# the four settings above; after a change of the settings or of the sampler,
# update the remark and this table together.
QUOTED_IN_PAPER = {
    "N_t < D": 15083,
    "N_t >= D": 3175,
    "  of which D divides N_t": 2105,
    "no integer in the window": 1742,
    "shifted (t != 0)": 17453,
}


class CheckFailed(Exception):
    """A statement of the paper did not match the enumeration."""


def require(condition, what, **context):
    if not condition:
        details = ", ".join(f"{key}={value}" for key, value in context.items())
        raise CheckFailed(f"{what}  [{details}]")


class Sampler:
    """Pseudo-random choices built on random() only (see module docstring)."""

    def __init__(self, seed):
        self._rng = random.Random(seed)

    def unit(self):
        return self._rng.random()

    def below(self, n):
        return min(n - 1, int(self._rng.random() * n))

    def between(self, low, high):
        return low + self.below(high - low + 1)

    def pick(self, items):
        return items[self.below(len(items))]


# ---------------------------------------------------------------------------
# Enumeration, straight from the definition
# ---------------------------------------------------------------------------

def accepted_values(alpha, beta, omega, t, periods=PERIODS):
    """Sorted p-values, with multiplicity, of the accepted lattice points with
    0 <= p < periods * D, and the set of levels r = alpha*x - beta*y they
    realise.

    A lattice point is accepted when
        t - omega*beta <= alpha*x - beta*y <= t + omega*alpha,
    that is, (alpha*x - hi)/beta <= y <= (alpha*x - lo)/beta.  For such a
    point p = beta*x + alpha*y lies between (D*x - alpha*hi)/beta and
    (D*x - alpha*lo)/beta, which bounds the x that can contribute.
    """
    D = alpha * alpha + beta * beta
    lo, hi = t - omega * beta, t + omega * alpha
    top = periods * D
    x_min = floor(alpha * lo / D) - 1
    x_max = ceil((beta * top + alpha * hi) / D) + 1
    values, levels = [], set()
    for x in range(x_min, x_max + 1):
        y_min = ceil((alpha * x - hi) / beta)
        y_max = floor((alpha * x - lo) / beta)
        for y in range(y_min, y_max + 1):
            p = beta * x + alpha * y
            if 0 <= p < top:
                values.append(p)
                levels.add(alpha * x - beta * y)
    values.sort()
    return values, levels


def gaps(values):
    return [right - left for left, right in zip(values, values[1:])]


def minimal_period(sequence):
    """Smallest shift that maps the finite sequence onto itself."""
    n = len(sequence)
    for shift in range(1, n):
        if all(sequence[i] == sequence[i + shift] for i in range(n - shift)):
            return shift
    return None


def tally(items):
    counts = {}
    for item in items:
        counts[item] = counts.get(item, 0) + 1
    return counts


# ---------------------------------------------------------------------------
# The expected side: the formulas as printed in the paper
# ---------------------------------------------------------------------------

def level_count(alpha, beta, omega, t):
    """N_t of equation (16) [eq:Nt]; N of equation (5) [eq:ND] for t = 0."""
    return floor(t + omega * alpha) - ceil(t - omega * beta) + 1


def expected_periods(N, D):
    multiset = N // D if N % D == 0 else N
    set_valued = N if N < D else 1
    return multiset, set_valued


def multiplier(alpha, beta):
    """The representative m in {1, ..., D-1} of -alpha * beta^(-1) mod D."""
    D = alpha * alpha + beta * beta
    inverse = next(v for v in range(1, D) if (beta * v) % D == 1)
    return (-alpha * inverse) % D


def farey_neighbours(numerator, denominator, order):
    """The consecutive terms a/b < numerator/denominator < a'/b' of the Farey
    sequence of the given order, by exhaustive search over the denominators
    (the fraction itself must not belong to that sequence)."""
    x = Fraction(numerator, denominator)
    lower, upper = Fraction(0), Fraction(1)
    for q in range(1, order + 1):
        p = floor(x * q)
        if lower < Fraction(p, q) < x:
            lower = Fraction(p, q)
        if x < Fraction(p + 1, q) < upper:
            upper = Fraction(p + 1, q)
    return lower.numerator, lower.denominator, upper.numerator, upper.denominator


def expected_gap_table(N, D, m):
    """Corollary 7.11(a): gap value -> number of occurrences, for N < D."""
    a, b, a2, b2 = farey_neighbours(m, D, N)
    gamma, gamma2 = b * m - a * D, a2 * D - b2 * m
    table = {}
    for value, count in ((gamma, N - b), (gamma2, N - b2), (gamma + gamma2, b + b2 - N)):
        require(count >= 0, "negative count in the gap table", N=N, D=D, m=m)
        if count:
            table[value] = table.get(value, 0) + count
    return table, (a, b, a2, b2, gamma, gamma2)


# ---------------------------------------------------------------------------
# One window: Corollaries 7.8 and 7.11, and the steps of the proof
# ---------------------------------------------------------------------------

def check_window(alpha, beta, omega, t, stats):
    D = alpha * alpha + beta * beta
    m = multiplier(alpha, beta)
    N = level_count(alpha, beta, omega, t)
    ctx = dict(alpha=alpha, beta=beta, omega=omega, t=t, N_t=N, D=D)

    values, levels = accepted_values(alpha, beta, omega, t)

    # Remark 7.9: a window of length w holds floor(w) or floor(w) + 1 integers.
    w = omega * (alpha + beta)
    require(N in (floor(w), floor(w) + 1), "N_t outside {floor(w), floor(w)+1}", **ctx)

    if t != 0:
        stats["shifted (t != 0)"] += 1
        if N != level_count(alpha, beta, omega, Fraction(0)):
            stats["  of which N_t differs from N"] += 1

    # Corollary 7.8, window without an integer.
    if N == 0:
        require(values == [] and not levels, "accepted points although the window contains no integer", **ctx)
        stats["no integer in the window"] += 1
        return

    # The admissible levels are N_t consecutive integers, each realised.
    r0 = min(levels)
    require(sorted(levels) == list(range(r0, r0 + N)), "levels are not N_t consecutive integers", **ctx)
    require(len(values) == PERIODS * N, "not N_t points per length D", **ctx)

    # Corollary 7.8, both period formulas.
    multiset_gaps = gaps(values)
    distinct = sorted(set(values))
    set_gaps = gaps(distinct)
    want_multiset, want_set = expected_periods(N, D)
    require(minimal_period(multiset_gaps) == want_multiset, "multiset period", **ctx)
    require(minimal_period(set_gaps) == want_set, "set period", **ctx)
    if N % D == 0:
        stats["  of which D divides N_t"] += 1

    # Section 4.2 for a shifted window: the projected multiset is the union
    # of the progressions P_r = m*r + D*Z over the levels r.
    one_period = [p for p in values if p < D]
    residues = [(m * (r0 + j)) % D for j in range(N)]
    require(one_period == sorted(residues), "projected values are not the progressions P_r", **ctx)

    block_starts = sorted({0, 1, N // 2, N - 1, N, N + 1})

    if N < D:
        # Corollary 7.11(a).
        table, (a, b, a2, b2, gamma, gamma2) = expected_gap_table(N, D, m)
        for start in block_starts:
            require(tally(multiset_gaps[start:start + N]) == table, "gap table, multiset convention", start=start, **ctx)
            require(tally(set_gaps[start:start + N]) == table, "gap table, set convention", start=start, **ctx)

        # The steps of the proof: equations (17) and (18), then h_j.
        require(a2 * b - a * b2 == 1 and b + b2 > N and 1 <= b <= N and 1 <= b2 <= N,
                "Farey neighbours, equation (17)", **ctx)
        require(gamma >= 1 and gamma2 >= 1 and b2 * gamma + b * gamma2 == D,
                "equation (18), sum", **ctx)
        require((b * m - gamma) % D == 0 and (-b2 * m - gamma2) % D == 0,
                "equation (18), congruences", **ctx)
        present = set(residues)
        require(len(present) == N, "residues are not distinct", **ctx)
        for j, x in enumerate(residues):
            if j < N - b:
                step = gamma
            elif j < b2:
                step = gamma + gamma2
            else:
                step = gamma2
            cyclic_gap = next(h for h in range(1, D + 1) if (x + h) % D in present)
            require(cyclic_gap == step, "h_j is not the cyclic gap at x_j", j=j, **ctx)

        # Remark 7.12: when fewer than three distinct values occur, and when
        # gamma = gamma'.
        require((len(table) < 3) == (N == b or N == b2 or gamma == gamma2),
                "fewer than three values without a vanishing count or gamma = gamma'", **ctx)
        require(a2 * gamma + a * gamma2 == m, "m = a'*gamma + a*gamma'", **ctx)
        require((gamma == gamma2) == (D == b + b2), "gamma = gamma' exactly for D = b + b'", **ctx)
        require(gamma != gamma2 or gamma == 1, "gamma = gamma' but not 1", **ctx)

        stats["N_t < D"] += 1
        stats[f"  with {len(table)} distinct gap value(s)"] += 1
    else:
        # Corollary 7.11(b).
        require(set(set_gaps) == {1}, "set-valued gaps are not all 1", **ctx)
        table = {value: count for value, count in ((1, D), (0, N - D)) if count}
        for start in block_starts:
            require(tally(multiset_gaps[start:start + N]) == table, "D ones and N - D zeros", start=start, **ctx)
        stats["N_t >= D"] += 1


def check_translation(alpha, beta, omega, t, h, stats):
    """Remark 7.9: moving the first level from r0 to r0 + h translates the
    projected multiset by an integer congruent to m*h modulo D."""
    D = alpha * alpha + beta * beta
    shift = (multiplier(alpha, beta) * h) % D
    base, _ = accepted_values(alpha, beta, omega, t)
    moved, _ = accepted_values(alpha, beta, omega, t + h)
    translated = [p + shift for p in base if p < D]
    require(translated == [p for p in moved if shift <= p < shift + D],
            "translation of the projected multiset", alpha=alpha, beta=beta, omega=omega, t=t, h=h)
    stats["translation checks"] += 1


# ---------------------------------------------------------------------------
# Remark 7.9 and the two examples (Remark 7.12 is checked per window)
# ---------------------------------------------------------------------------

def check_remark(pairs):
    # N is never a positive multiple of alpha + beta, it takes every other
    # positive integer value, and it jumps from k*(alpha+beta) - 1 to
    # k*(alpha+beta) + 1 at the positive integers.
    windows = 0
    for alpha, beta in pairs:
        total = alpha + beta
        D = alpha * alpha + beta * beta
        step = Fraction(1, 6 * alpha * beta)            # every jump of N is on this grid
        attained = set()
        for i in range(MAX_AB * 6 * alpha * beta + 1):  # omega = 0, ..., MAX_AB
            omega = i * step
            N = level_count(alpha, beta, omega, Fraction(0))
            require(N % total != 0, "N is a multiple of alpha + beta", alpha=alpha, beta=beta, omega=omega, N=N)
            if (alpha, beta) == (1, 1):
                require(N == 2 * floor(omega) + 1, "slope 1: N = 2*floor(omega) + 1", omega=omega, N=N)
            attained.add(N)
            windows += 1
        require(attained == {n for n in range(1, max(attained) + 1) if n % total != 0},
                "N does not take every value outside the multiples of alpha + beta", alpha=alpha, beta=beta)
        # Slope 1 is the only slope whose unshifted window never has N = D.
        require(gcd(total, D) == gcd(total, 2), "gcd(alpha + beta, D) = gcd(alpha + beta, 2)", alpha=alpha, beta=beta)
        require((D % total == 0) == ((alpha, beta) == (1, 1)), "alpha + beta divides D only for slope 1", alpha=alpha, beta=beta)
        require((D in attained) == ((alpha, beta) != (1, 1)), "N = D attained exactly for slopes other than 1", alpha=alpha, beta=beta)
        for k in range(1, 8):
            before = level_count(alpha, beta, k - step / 2, Fraction(0))
            at = level_count(alpha, beta, Fraction(k), Fraction(0))
            require((before, at) == (k * total - 1, k * total + 1), "jump of N at an integer", alpha=alpha, beta=beta, k=k)

    # Both counts floor(w) and floor(w) + 1 occur as t varies; the window
    # contains no integer for some t exactly when w < 1.
    families = 0
    for alpha, beta in pairs:
        if max(alpha, beta) > 6:
            continue
        for den in (1, 2, 3, 4, 5, 6, 7):
            for num in range(0, 21):
                omega = Fraction(num, den)
                w = omega * (alpha + beta)
                grid = 4 * omega.denominator
                seen = {level_count(alpha, beta, omega, Fraction(i, grid)) for i in range(grid)}
                require(seen == {floor(w), floor(w) + 1}, "counts attained as t varies", alpha=alpha, beta=beta, omega=omega)
                require((0 in seen) == (w < 1), "no integer in the window exactly for w < 1", alpha=alpha, beta=beta, omega=omega)
                families += 1

    # Slope 1: the degenerate case needs an offset.
    require(level_count(1, 1, Fraction(1, 2), Fraction(1, 2)) == 2, "slope 1, N_t = 2")
    values, _ = accepted_values(1, 1, Fraction(1, 2), Fraction(1, 2))
    require(minimal_period(gaps(values)) == 1, "slope 1, degenerate period")
    return windows, families


def check_examples():
    # Example 7.10: (alpha, beta, omega) = (2, 1, 3/2), t = 0 and t = -1/4.
    alpha, beta, omega = 2, 1, Fraction(3, 2)
    require(alpha * alpha + beta * beta == 5 and multiplier(alpha, beta) == 3, "Example 7.10: D, m")
    values, levels = accepted_values(alpha, beta, omega, Fraction(0))
    require(sorted(levels) == [-1, 0, 1, 2, 3], "Example 7.10: levels for t = 0")
    require(minimal_period(gaps(values)) == 1 and minimal_period(gaps(sorted(set(values)))) == 1,
            "Example 7.10: periods for t = 0")
    values, levels = accepted_values(alpha, beta, omega, Fraction(-1, 4))
    require(sorted(levels) == [-1, 0, 1, 2], "Example 7.10: levels for t = -1/4")
    require([(3 * r) % 5 for r in (-1, 0, 1, 2)] == [2, 0, 3, 1], "Example 7.10: residues")
    require(sorted({p % 5 for p in values}) == [0, 1, 2, 3], "Example 7.10: projected values")
    require(gaps(values)[:8] == [1, 1, 1, 2, 1, 1, 1, 2], "Example 7.10: gap sequence")
    require(minimal_period(gaps(values)) == 4 and minimal_period(gaps(sorted(set(values)))) == 4,
            "Example 7.10: periods for t = -1/4")

    # Example 7.13: (alpha, beta, omega) = (2, 3, 1).
    alpha, beta, omega = 2, 3, Fraction(1)
    require(level_count(alpha, beta, omega, Fraction(0)) == 6 and multiplier(alpha, beta) == 8,
            "Example 7.13: N, m")
    require(farey_neighbours(8, 13, 6) == (3, 5, 2, 3), "Example 7.13: Farey neighbours")
    require((5 * 8 - 3 * 13, 2 * 13 - 3 * 8) == (1, 2), "Example 7.13: gamma, gamma'")
    require([(8 * r) % 13 for r in range(-3, 3)] == [2, 10, 5, 0, 8, 3], "Example 7.13: residues")
    values, _ = accepted_values(alpha, beta, omega, Fraction(0))
    require(values[:7] == [0, 2, 3, 5, 8, 10, 13], "Example 7.13: sorted values")
    require(gaps(values)[:6] == [2, 1, 2, 3, 2, 3], "Example 7.13: gaps")
    require(tally(gaps(values)[:6]) == {1: 1, 2: 3, 3: 2}, "Example 7.13: frequencies")


# ---------------------------------------------------------------------------

def random_windows(pairs):
    """WINDOWS pairwise distinct pseudo-random windows (alpha, beta, omega,
    t), each with a nonzero integer h for the translation check.  Four kinds
    of width w = omega * (alpha + beta) are mixed: narrow (w < 1, often
    without an integer), typical (omega < 4), wide (w up to 3*D) and critical (w = D or
    2*D, which gives N_t = D or 2*D for most offsets, the degenerate case)."""
    sampler = Sampler(SEED)
    seen = set()
    produced = 0
    while produced < WINDOWS:
        alpha, beta = sampler.pick(pairs)
        D = alpha * alpha + beta * beta
        kind = sampler.unit()
        if kind < 0.10:
            omega = Fraction(sampler.between(0, 6), sampler.pick([7, 9, 11, 13]) * (alpha + beta))
        elif kind < 0.70:
            omega = Fraction(sampler.between(0, 40), sampler.pick([1, 2, 3, 4, 5, 7, 8])) % 4
        elif kind < 0.90:
            omega = Fraction(sampler.between(0, 3 * D), sampler.pick([1, 2, 3, 5]) * (alpha + beta))
        else:
            omega = Fraction(sampler.between(1, 2) * D, alpha + beta)
        if sampler.unit() < 0.15:
            t = Fraction(0)
        else:
            t = Fraction(sampler.between(-40, 40), sampler.pick([1, 2, 3, 4, 5, 7, 8]))
        h = sampler.pick([-9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9])
        if level_count(alpha, beta, omega, t) > 2 * D + 3:      # keep the enumeration small
            continue
        if (alpha, beta, omega, t) in seen:
            continue
        seen.add((alpha, beta, omega, t))
        produced += 1
        yield produced, alpha, beta, omega, t, h


def main():
    pairs = [(alpha, beta)
             for alpha in range(1, MAX_AB + 1)
             for beta in range(1, MAX_AB + 1)
             if gcd(alpha, beta) == 1]
    stats = Counter()

    print("=" * 70)
    print("Corollary 7.8 (shifted window), Corollary 7.11 (gap values),")
    print("Remarks 7.9 and 7.12, Examples 7.10 and 7.13: direct lattice")
    print("enumeration")
    print("=" * 70)

    try:
        check_examples()
        print("Examples 7.10 and 7.13: confirmed.")

        grid_windows, families = check_remark(pairs)
        print(f"Remark 7.9: confirmed ({grid_windows} unshifted windows on a grid,")
        print(f"            {families} families of shifted windows).")

        for index, alpha, beta, omega, t, h in random_windows(pairs):
            check_window(alpha, beta, omega, t, stats)
            if index % 5 == 0 and level_count(alpha, beta, omega, t) >= 1:
                check_translation(alpha, beta, omega, t, h, stats)
    except CheckFailed as failure:
        print()
        print(f"FAILED: {failure}")
        print()
        print("FAILURES PRESENT.")
        sys.exit(1)

    print()
    print(f"Pairwise distinct pseudo-random windows (seed {SEED},")
    print(f"{len(pairs)} coprime pairs alpha, beta <= {MAX_AB}): {WINDOWS}")
    rows = ["N_t < D", "  with 1 distinct gap value(s)", "  with 2 distinct gap value(s)",
            "  with 3 distinct gap value(s)", "N_t >= D", "  of which D divides N_t",
            "no integer in the window", "shifted (t != 0)", "  of which N_t differs from N",
            "translation checks"]
    for row in rows:
        print(f"  {row + ':':<34}{stats[row]}")
    print()
    if all(stats[row] == count for row, count in QUOTED_IN_PAPER.items()):
        print("These are the counts quoted in the paper.")
    else:
        print("NOTE: these are not the counts quoted in the paper; see QUOTED_IN_PAPER.")
    print()
    classified = stats["N_t < D"] + stats["N_t >= D"] + stats["no integer in the window"]
    if classified == WINDOWS and not set(stats) - set(rows):
        print("ALL CHECKS PASSED.")
        sys.exit(0)
    print("FAILURES PRESENT.")
    sys.exit(1)


if __name__ == "__main__":
    main()
