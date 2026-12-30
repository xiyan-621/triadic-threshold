"""Exact arithmetic and finite checks. Python 3.10+, standard library only.

The Lean proof does not depend on this program. Run without -O so that
assertions are enabled.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial
from random import Random


def bracket(f, target=Q(1), steps=112):
    """Bracket the unique positive solution of f(x) = target."""
    lo, hi = Q(0), Q(1)
    while f(hi) < target:
        hi *= 2
    for _ in range(steps):
        mid = (lo + hi) / 2
        if f(mid) < target:
            lo = mid
        else:
            hi = mid
    assert f(lo) <= target <= f(hi)
    return lo, hi


def bound(k, full=True):
    coeff = [Q(comb(k, j) if full else int(j in (0, k)), factorial(j))
             for j in range(k + 1)]
    def profile(x):
        return sum(w * x**(2*j) for j, w in enumerate(coeff))
    def balance(x):
        return sum((2*j-1) * w * x**(2*j) for j, w in enumerate(coeff) if j)
    lo, hi = bracket(balance)
    return lo / profile(hi), hi / profile(lo)


def proposed(k):
    # Raise the original candidate to 2k before taking rational bounds.
    target = Q(factorial(k), 2**(2*k)) * Q(2*k-1, k)**(2*k-1)
    return bracket(lambda x: x**(2*k), target)


def decimal(interval, digits=9):
    def rounded(q):
        return (q * 10**digits + Q(1, 2)) // 1
    a, b = map(rounded, interval)
    assert a == b
    d, r = divmod(a, 10**digits)
    return f"{d}.{r:0{digits}d}"


def constants():
    print("k   full           pure           candidate")
    for k in (2, 3, 4, 5, 6, 8, 10):
        full, pure, candidate = bound(k), bound(k, False), proposed(k)
        assert full[1] < pure[0] < pure[1] < candidate[0]
        assert 4*k*full[1]**2 < 1
        if k == 2:
            assert Q(336469565, 10**9) < full[0] < full[1] < Q(336469566, 10**9)
        print(f"{k:<3} {decimal(full):<14} {decimal(pure):<14} {decimal(candidate)}")


def instance(k, m):
    """Real page sets, with the k hubs numbered before m ordinary vertices."""
    hubs, ordinary = set(range(k)), range(k, k + m)
    edges = list(combinations(ordinary, 2))
    rules, labels = [], {}
    for i, e in enumerate(edges):
        available = sorted((hubs | set(ordinary)) - set(e))
        for pages in combinations(available, k):
            W = tuple(v for v in pages if v not in hubs)
            used_hubs = tuple(v for v in pages if v in hubs)
            j = len(W)
            choices = list(combinations(range(k), k-j))
            a = choices.index(used_hubs)
            assert a < comb(k, j)
            need = sum(1 << edges.index(tuple(sorted((v, w)))) for v in e for w in W)
            bit = 1 << len(rules)
            rules.append((bit, 1 << i, need, j))
            assert (e, W, a) not in labels
            labels[e, W, a] = bit
    assert len(labels) == len(edges) * comb(k + m - 2, k)
    encoded = []
    for i, e in enumerate(edges):
        for j in range(k+1):
            for W in combinations(sorted(set(ordinary)-set(e)), j):
                need = sum(1 << u for u, pair in enumerate(edges)
                           if set(pair) & set(W) and set(pair) & set(e))
                for a in range(comb(k, j)):
                    encoded.append((labels[e, W, a], 1 << i, need, j))
    assert sorted(encoded) == sorted(rules)
    return rules, encoded, (1 << len(edges)) - 1


def rounds(bits, rules, only_new):
    graph, previous, path = 0, None, [0]
    while True:
        new = graph
        for bit, spine, need, _ in rules:
            if graph & spine or not bits & bit or need & ~graph:
                continue
            if only_new and previous is not None and not need & ~previous:
                continue
            new |= spine
        if new == graph:
            return path
        previous, graph = graph, new
        path.append(graph)


def finite():
    for k in (2, 3):
        raw, encoded, all_edges = instance(k, 3)
        pure = [rule for rule in encoded if rule[-1] in (0, k)]
        total = 1 << len(raw)
        hits, pure_hits = 0, 0
        for bits in range(total):
            path = rounds(bits, raw, True)
            assert path == rounds(bits, encoded, False)
            hits += path[-1] == all_edges
            pure_hits += rounds(bits, pure, False)[-1] == all_edges
        exact = (1 + 3 * (1 - Q(1, 2**k))) / 8
        assert Q(hits, total) == exact and Q(pure_hits, total) == Q(1, 8)
        print(f"k={k}, m=3: {total} worlds, p=1/2, full={exact}, pure=1/8")
    rng = Random(261125447)
    for k, m in [(2, 4), (2, 6), (3, 5)]:
        raw, encoded, _ = instance(k, m)
        for _ in range(1024):
            bits = rng.getrandbits(len(raw))
            assert rounds(bits, raw, True) == rounds(bits, encoded, False)
        print(f"k={k}, m={m}: 1024 additional round-by-round checks")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Disable Python optimization to enable the checks.")
    constants()
    finite()
