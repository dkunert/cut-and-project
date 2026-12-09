# Brute-force sanity check of the general statements the plan will formalize.
# Usage: python3 bruteforce.py   (standard library only, about 20 seconds)
# Expected output:
#   window cases 81606 fails 0
#   remark 7.9 (iii),(v) fails 0
#   remark 7.9 (ii) fails 0
from fractions import Fraction as F
from math import gcd, floor, ceil
from collections import Counter
import itertools, random

def farey(N):
    s = set()
    for d in range(1, N + 1):
        for c in range(0, d + 1):
            s.add(F(c, d))
    return sorted(s)

def window_values(D, m, r0, N, lo, hi):
    """sorted multiset of integers p in [lo,hi) with multiplicity #{j<N : m(r0+j) = p mod D}"""
    mu = Counter((m * (r0 + j)) % D for j in range(N))
    out = []
    for p in range(lo, hi):
        out += [p] * mu[p % D]
    return out, mu

def min_period(seq_block):
    # seq_block: one full period block (length n) of a periodic sequence; minimal period of its periodic extension
    n = len(seq_block)
    for L in range(1, n + 1):
        if n % L == 0 and all(seq_block[i] == seq_block[(i + L) % n] for i in range(n)):
            return L

fails = 0
cases = 0
for D in range(1, 41):
    for m in range(1, D + 1):
        if gcd(m, D) != 1:
            continue
        mm = m % D
        for N in range(1, 2 * D + 3):
            for r0 in (0, 1, 5):
                cases += 1
                vals, mu = window_values(D, mm, r0, N, 0, 3 * D)
                # multiset gaps over one D-block: N gaps, periodic with period N
                assert len(vals) == 3 * N
                gaps = [vals[i + 1] - vals[i] for i in range(N, 2 * N)]
                # s(i+N) = s(i) + D
                assert all(vals[i + N] == vals[i] + D for i in range(2 * N))
                lam = min_period(gaps)
                expect = N // D if N % D == 0 else N
                if lam != expect:
                    fails += 1; print("multiset period FAIL", D, m, N, r0, lam, expect)
                # set version
                svals = sorted(set(vals))
                n_set = len(svals) // 3
                sgaps = [svals[i + 1] - svals[i] for i in range(n_set, 2 * n_set)]
                slam = min_period(sgaps)
                sexp = N if N < D else 1
                if slam != sexp:
                    fails += 1; print("set period FAIL", D, m, N, r0, slam, sexp)
                # gap values
                if N < D:
                    x = F(mm, D)
                    Fs = farey(N)
                    q = max(f for f in Fs if f < x)
                    q2 = min(f for f in Fs if f > x)
                    a, b, a2, b2 = q.numerator, q.denominator, q2.numerator, q2.denominator
                    assert a2 * b - a * b2 == 1 and b + b2 > N and 1 <= b <= N and 1 <= b2 <= N
                    g, g2 = b * mm - a * D, a2 * D - b2 * mm
                    assert g > 0 and g2 > 0 and b2 * g + b * g2 == D
                    pred = Counter()
                    pred[g] += N - b; pred[g2] += N - b2; pred[g + g2] += b + b2 - N
                    pred = +pred
                    if Counter(gaps) != pred:
                        fails += 1; print("gap values FAIL", D, m, N, r0, Counter(gaps), pred)
                    # Remark 7.12: g == g2 iff D == b + b2, then both 1
                    if (g == g2) != (D == b + b2) or (g == g2 and g != 1):
                        fails += 1; print("gamma eq FAIL", D, m, N)
                    # distinct values = 3 iff b<N, b2<N, g != g2
                    if (len(set(gaps)) == 3) != (b < N and b2 < N and g != g2):
                        fails += 1; print("three values FAIL", D, m, N)
                else:
                    if Counter(gaps) != +Counter({1: D, 0: N - D}):
                        fails += 1; print("gap values (b) FAIL", D, m, N, r0)
                    if any(x != 1 for x in sgaps):
                        fails += 1; print("set gaps (b) FAIL")
print("window cases", cases, "fails", fails)

# Remark 7.9 (iii): N(omega) takes exactly the positive integers not divisible by alpha+beta
fails = 0
for al in range(1, 9):
    for be in range(1, 9):
        if gcd(al, be) != 1: continue
        attained = set()
        # N is a step function with breakpoints j/al, j/be ; sample each piece
        pts = sorted(set([F(j, al) for j in range(0, 6 * al + 1)] + [F(j, be) for j in range(0, 6 * be + 1)]))
        for w in pts:
            if w < 6:
                attained.add(floor(w * al) + floor(w * be) + 1)
        maxn = 5 * (al + be)
        expect = {n for n in range(1, maxn + 1) if n % (al + be) != 0}
        if {n for n in attained if n <= maxn} != expect:
            fails += 1; print("range FAIL", al, be)
        # gcd(al+be, D) = gcd(al+be, 2)
        if gcd(al + be, al * al + be * be) != gcd(al + be, 2):
            fails += 1; print("gcd FAIL", al, be)
print("remark 7.9 (iii),(v) fails", fails)

# Remark 7.9 (ii): N_t in {floor(w), floor(w)+1}, both occur
random.seed(1)
fails = 0
for _ in range(20000):
    al, be = random.randint(1, 12), random.randint(1, 12)
    om = F(random.randint(0, 60), random.randint(1, 13))
    t = F(random.randint(-200, 200), random.randint(1, 17))
    w = om * (al + be)
    Nt = floor(t + om * al) - ceil(t - om * be) + 1
    if Nt not in (floor(w), floor(w) + 1): fails += 1
    # t = om*be gives floor(w)+1
    t1 = om * be
    if floor(t1 + om * al) - ceil(t1 - om * be) + 1 != floor(w) + 1: fails += 1
    # t = om*be - delta, delta = (frac(w)+1)/2 gives floor(w)
    delta = (w - floor(w) + 1) / 2
    t2 = om * be - delta
    if floor(t2 + om * al) - ceil(t2 - om * be) + 1 != floor(w): fails += 1
print("remark 7.9 (ii) fails", fails)
