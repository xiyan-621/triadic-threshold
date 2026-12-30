"""Forward verification of the full two-hub model by direct exposure.

Use Python 3.10+ and the standard library. The computation in forward()
does not use terminal subgraphs, isomorphism classes from finite.py or a
codegree formula. It exposes independent books with explicit page sets.
Only the final comparison imports the terminal-graph recursion.

At a state (g, pending), edges in pending have already been certified but
have not yet been added to g. All trials with premises in g on any still
uncertified spine have failed. All its other trials are fresh. This
invariant gives a finite recursion on a growing graph. The order in which
certified edges are processed does not affect the closure for any fixed
assignment of trial outcomes.
"""
import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb


def forward(m):
    """Return the coefficients in ascending powers of q = 1-p and cache misses."""
    if not 2 <= m <= 7:
        raise ValueError("Expected 2 to 7 ordinary vertices.")
    pairs = list(combinations(range(m), 2))
    edge = {p: 1 << i for i, p in enumerate(pairs)}
    full = (1 << len(pairs)) - 1
    inc = [sum(e for p, e in edge.items() if x in p) for x in range(m)]
    affects = {bit: defaultdict(list) for bit in edge.values()}

    # Choose actual page pairs, including the permanent hubs m and m+1.
    for (a, b), f in edge.items():
        for pages in combinations([u for u in range(m + 2) if u not in (a, b)], 2):
            req = 0
            for x in pages:
                if x < m:
                    for y in (a, b):
                        req |= edge[tuple(sorted((x, y)))]
            for e in edge.values():
                if e & req:
                    affects[e][f].append(req ^ e)

    @lru_cache(None)
    def perm(order):
        return {e: edge[tuple(sorted((order[a], order[b])))]
                for (a, b), e in edge.items()}

    def relabel(g, p, size=m):
        # Degree sorting need not be canonical. We only reuse a value when
        # the *two whole edge masks* agree after a common permutation.
        order = sorted(range(size), key=lambda x: (-(g & inc[x]).bit_count(),
                                                   -(p & inc[x]).bit_count()))
        inv = list(range(m))
        for i, x in enumerate(order):
            inv[x] = i
        move = perm(tuple(inv))

        def rename(bits):
            answer = 0
            while bits:
                bit = bits & -bits
                answer |= move[bit]
                bits ^= bit
            return answer

        return rename(g), rename(p)

    def mix(g, pending, tests, end):
        """Branch only on newly available, as yet untested books."""
        if not end:
            if (g | pending) == full:
                return (1,)
            if not pending:
                return (0,)
            return visit(*relabel(g, pending))
        f, d = tests[end - 1]
        yes = mix(g, pending | f, tests, end - 1)
        no = mix(g, pending, tests, end - 1)
        if yes == no:
            return yes
        # These d newly available trials have a common spine. Sum the
        # two cases as (1-q^d) yes + q^d no, using integer coefficients.
        poly = list(yes) + [0] * (max(len(yes), len(no)) + d - len(yes))
        for i, x in enumerate(yes):
            poly[i + d] -= x
        for i, x in enumerate(no):
            poly[i + d] += x
        while len(poly) > 1 and poly[-1] == 0:
            poly.pop()
        return tuple(poly)

    @lru_cache(maxsize=450_000)
    def visit(g, pending):
        # Move one certified edge into the graph. A trial that needs e
        # becomes available now precisely when its other premises are in g.
        e = pending & -pending
        tests = []
        for f, options in affects[e].items():
            if (g | pending) & f:
                continue
            d = sum((need & g) == need for need in options)
            if d:
                tests.append((f, d))
        return mix(g | e, pending ^ e, tests, len(tests))

    # Build seed graphs one vertex at a time. Equivalent labelled prefixes
    # have equal contributions because all incident subsets are tried.
    seeds = {0: 1}
    for v in range(1, m):
        extensions = [0]
        for u in range(v):
            extensions += [mask | edge[u, v] for mask in extensions]
        nxt = defaultdict(int)
        for old, mult in seeds.items():
            for mask in extensions:
                _, p = relabel(0, old | mask, v + 1)
                nxt[p] += mult
        seeds = nxt
        edge_count = v * (v + 1) // 2
        by_size = [0] * (edge_count + 1)
        for mask, mult in seeds.items():
            by_size[mask.bit_count()] += mult
        assert by_size == [comb(edge_count, t) for t in range(edge_count + 1)]

    # A seed graph with t present edges has weight (1-q)^t q^(E-t).
    result = [0] * (len(pairs)**2 + 1)
    for p, mult in seeds.items():
        if not p:
            continue
        values = (1,) if p == full else visit(0, p)
        t = p.bit_count()
        for j in range(t + 1):
            factor = mult * (-1)**j * comb(t, j)
            for idx, x in enumerate(values):
                result[len(pairs) - t + j + idx] += factor * x
    while len(result) > 1 and result[-1] == 0:
        result.pop()
    states = visit.cache_info().misses
    visit.cache_clear()
    perm.cache_clear()
    return result, states


def main():
    from finite import recurrence

    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-ordinary", type=int, choices=range(2, 8), default=7)
    args = parser.parse_args()
    for m in range(2, args.max_ordinary + 1):
        a, count = forward(m)
        b = recurrence(m)
        if a != b:
            raise RuntimeError(f"n={m + 2}: coefficient mismatch")
        print(f"n={m + 2}  cache_misses={count}  degree={len(a) - 1}  "
              f"coefficients={len(a)}  exact match", flush=True)


if __name__ == "__main__":
    main()
