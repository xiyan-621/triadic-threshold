"""Exact finite propagation polynomials for k=2. Python 3.10+, no dependencies.

Run "python -B checks/finite.py" to recompute and verify the CSV. The optional
--write argument updates the file, --max-ordinary N limits the computation.
All probability, sign and rounding tests use integers or fractions.
"""
import argparse
import csv
from array import array
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from pathlib import Path

from verify import bound, bracket, decimal

CSV = Path(__file__).with_name("finite.csv")
HEAD = ["n_total", "ordinary", "isomorphism_classes", "polynomial_degree", "p10",
        "p50", "p90", "width", "scaled_median", "propagation_at_C_over_sqrt_n"]
NCLASS = {2: 2, 3: 4, 4: 11, 5: 34, 6: 156, 7: 1044}


def tables(images):
    """Convert a 21-bit graph mask to its image using three small tables."""
    images = list(images) + [0] * (21 - len(images))
    out = []
    for shift in (0, 7, 14):
        t = [0]
        for image in images[shift:shift+7]:
            t += [x | image for x in t]
        out.append(t)
    return out


def orbits(m, edges):
    # Adjacent transpositions generate every relabelling. Each orbit is
    # explored once, and its smallest integer mask represents it.
    moves = []
    index = {e: i for i, e in enumerate(edges)}
    for j in range(m-1):
        perm = list(range(m))
        perm[j], perm[j+1] = j+1, j
        images = [1 << index[tuple(sorted((perm[x], perm[y])))] for x, y in edges]
        moves.append(tables(images))
    ids = array("H", [65535]) * (1 << len(edges))
    reps = []
    for mask, idx in enumerate(ids):
        if idx != 65535:
            continue
        i = len(reps)
        reps.append(mask)
        ids[mask] = i
        queue = [mask]
        for x in queue:
            a, b, c = x & 127, (x >> 7) & 127, x >> 14
            for lo, mid, hi in moves:
                y = lo[a] | mid[b] | hi[c]
                if ids[y] == 65535:
                    ids[y] = i
                    queue.append(y)
    assert len(reps) == NCLASS[m]
    return reps, ids


def recurrence(m, k=2):
    """Coefficients in q=1-p from Triadic.finite_recurrence and escape_count."""
    edges = list(combinations(range(m), 2))
    reps, ids = orbits(m, edges)
    lo, mid, hi = tables([(1 << (m*x+y)) | (1 << (m*y+x)) for x, y in edges])
    offsets = [(m*x, m*y) for x, y in edges]
    low_bits = (1 << m) - 1
    choices = [comb(k+j, k) for j in range(m-1)]
    # A strict submask H of G has a strictly smaller representative.
    polys = []
    for rep_index, g in enumerate(reps):
        hist = Counter()
        h = g
        while h:
            h = (h-1) & g
            rows = lo[h & 127] | mid[(h >> 7) & 127] | hi[h >> 14]
            missing = g ^ h
            exponent = 0
            while missing:
                bit = missing & -missing
                x, y = offsets[bit.bit_length()-1]
                common = ((rows >> x) & (rows >> y) & low_bits).bit_count()
                exponent += choices[common]
                missing ^= bit
            assert ids[h] < rep_index
            hist[ids[h], exponent] += 1
        assert sum(hist.values()) == (1 << g.bit_count())-1
        degree = max((len(polys[i])+d-1 for i, d in hist), default=0)
        coeff = [1] + [0]*degree
        for (i, d), mult in hist.items():
            for j, val in enumerate(polys[i]):
                coeff[j+d] -= mult*val
        while coeff[-1] == 0:
            coeff.pop()
        assert sum(coeff) == int(g == 0)
        assert len(coeff)-1 <= g.bit_count()*choices[-1]
        polys.append(coeff)
    return polys[-1]


def numerator(coeff, pnum, den):
    """Evaluate den^degree * P(pnum/den) by homogeneous Horner evaluation."""
    z, scale = coeff[-1], 1
    for i in range(len(coeff)-2, -1, -1):
        scale *= den
        z = z*(den-pnum) + scale*coeff[i]
    return z, scale


def value(coeff, p):
    return Q(*numerator(coeff, p.numerator, p.denominator))


def quantile(coeff, tenths, bits=54):
    lo, hi, den = 0, 1 << bits, 1 << bits
    while hi-lo > 1:
        mid = (lo+hi)//2
        a, b = numerator(coeff, mid, den)
        if a*10 < tenths*b:
            lo = mid
        else:
            hi = mid
    a, b = Q(lo, den), Q(hi, den)
    assert value(coeff, a) < Q(tenths, 10) <= value(coeff, b)
    return a, b


def check_world_counts(coeff, trials):
    # Conversion from the q-power basis to exact counts at each number
    # of successful independent trials. Monotonicity is checked again here.
    prev = Q(0)
    for t in range(trials+1):
        worlds = sum(a*comb(trials-i, t) for i, a in enumerate(coeff))
        prob = Q(worlds, comb(trials, t))
        assert prev <= prob <= 1
        prev = prob
    assert prev == 1


def threshold_enumeration(m, k):
    """Independent polynomial check by geometric thresholds on each spine.

    A missing spine first succeeds when its common-neighbour count reaches
    j, with mass q^previous - q^current. The final option is 'never'.
    """
    edges = list(combinations(range(m), 2))
    ways = [comb(k+j, k) for j in range(m-1)]
    out = [0]*(ways[-1]*len(edges)+1)
    for thresholds in product(range(m), repeat=len(edges)):
        rows = [0]*m
        old = -1
        count = 0
        while old != count:
            old = count
            for (x, y), j in zip(edges, thresholds):
                if rows[x] >> y & 1 or (rows[x] & rows[y]).bit_count() < j:
                    continue
                rows[x] |= 1 << y
                rows[y] |= 1 << x
                count += 1
        if count != len(edges):
            continue
        poly = [1]
        for j in thresholds:
            d = ways[j-1] if j else 0
            new = [0]*(len(poly)+ways[j])
            for i, a in enumerate(poly):
                new[i+d] += a
                new[i+ways[j]] -= a
            poly = new
        for i, a in enumerate(poly):
            out[i] += a
    while out[-1] == 0:
        out.pop()
    return out


def make_row(m):
    n = m+2
    coeff = recurrence(m)
    check_world_counts(coeff, comb(m, 2)*comb(m, 2))
    if m <= 4:
        assert coeff == threshold_enumeration(m, 2)
    if m == 3:
        assert value(coeff, Q(1, 2)) == Q(13, 32)
    p10, p50, p90 = [quantile(coeff, t) for t in (1, 5, 9)]
    width = p90[0]-p10[1], p90[1]-p10[0]
    root = bracket(lambda x: x*x, Q(n))
    median = p50[0]*root[0], p50[1]*root[1]
    crit = bound(2)
    prob = value(coeff, crit[0]/root[1]), value(coeff, crit[1]/root[0])
    return [str(n), str(m), str(NCLASS[m]), str(len(coeff)-1)] + [
        decimal(x, 9) for x in (p10, p50, p90, width, median, prob)]


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--max-ordinary", type=int, choices=range(2, 8), default=7)
    args = parser.parse_args()
    rows = [HEAD]
    for m in range(2, args.max_ordinary+1):
        rows.append(make_row(m))
        print(",".join(rows[-1]), flush=True)
    if args.write:
        if args.max_ordinary != 7:
            parser.error("Updating the complete table requires --max-ordinary 7.")
        with CSV.open("w", encoding="ascii", newline="") as f:
            csv.writer(f, lineterminator="\n").writerows(rows)
    else:
        with CSV.open(encoding="ascii", newline="") as f:
            expected = list(csv.reader(f))
        assert rows == expected[:len(rows)]
        if args.max_ordinary == 7:
            assert rows == expected
        print("Finite-size table verified.")


if __name__ == "__main__":
    main()
