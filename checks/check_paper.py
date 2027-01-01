"""Recheck the algebra and the printed table of Paper III with Python 3.10+.

This checks consistency of the numerical material and source files. The actual
probability and asymptotic theorems are proved in Lean independently of this file.
"""
import csv
from fractions import Fraction as Q
import math
from pathlib import Path
import re
import zipfile

from window_report import C, REPLICATES, ranks, read, summarize

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def check_algebra():
    # Difference table of f(d)^2 gives its falling-factorial coefficients.
    values = [math.comb(d + 2, 2) ** 2 for d in range(5)]
    coeff = []
    for j in range(5):
        coeff.append(Q(values[0], math.factorial(j)))
        values = [b - a for a, b in zip(values, values[1:])]
    assert coeff == [1, 8, Q(19, 2), 3, Q(1, 4)]

    # In Q[y]/(3y^2 + 4y - 2), represent a + b*y by (a,b), y = xi^2.
    def mul(*factors):
        a, b = Q(1), Q(0)
        for c, d in factors:
            a, b = a*c + 2*b*d/3, a*d + b*c - 4*b*d/3
        return a, b

    def sub(p, q):
        return p[0]-q[0], p[1]-q[1]

    def evaluate(coefs):
        a, b = Q(0), Q(0)
        for z in reversed(coefs):
            a, b = z + 2*b/3, a-4*b/3
        return a, b

    y = (0, 1)
    F = evaluate([1, 2, Q(1, 2)])
    P = evaluate(coeff)
    assert F == mul(y, (4, 2))  # tangency
    # Clear F^3 in B_*/F, after substituting C=xi/F.
    num = sub(mul(y, (5, 5), F), mul(y, (Q(1, 2), 0), sub(P, F)))
    mu = (Q(77, 64), -Q(177, 128))
    assert num == mul(mu, F, F, F)
    a, b = mu[0] - 2*mu[1]/3, mu[1]/3
    assert (a, b) == (Q(272, 128), -Q(59, 128))
    # a + b sqrt(10), with b negative. Use strict rational bounds.
    lo = Q(31622776601683, 10**13)
    hi = lo + Q(1, 10**13)
    assert lo**2 < 10 < hi**2
    assert Q(667387641016, 10**12) < a+b*hi < a+b*lo < Q(667387641017, 10**12)
    print("Exact factorial moment, tangency, radical shift and rational bounds verified.")


def bounds(left, right):
    return f"$[{math.floor(1000*left)/1000:.3f},{math.ceil(1000*right)/1000:.3f}]$"


def check_table():
    with (HERE / "window.csv").open(encoding="utf-8", newline="") as f:
        rows = list(csv.reader(f))
    assert rows[0] == "N n draws p10 p50 p90 scaled_width width_low width_high shift shift_low shift_high".split()
    assert len(rows) == len(REPLICATES) + 1
    assert sum(REPLICATES.values()) == 34700
    tails = 120 * len(REPLICATES)
    tex = []
    with zipfile.ZipFile(HERE / "window-draws.zip") as archive:
        assert sorted(archive.namelist()) == sorted(f"Complete{N}.csv" for N in REPLICATES)
        for row, (N, m) in zip(rows[1:], REPLICATES.items()):
            n = N + 2
            draws = read(zipfile.Path(archive) / f"Complete{N}.csv", N)
            assert row == list(map(str, summarize(N, draws, tails))), f"CSV mismatch, N={N}"
            # Recompute directly on the raw draws, avoiding double rounding of
            # interval endpoints and of the six-decimal columns in window.csv.
            d = [0.] + draws + [1.]
            q, low, high = {}, {}, {}
            for j in (1, 5, 9):
                r, s = ranks(m, j, tails)
                q[j] = d[math.ceil(Q(m*j, 10))]
                low[j], high[j] = d[r], d[s]
            width = n**1.25
            def shift(p):
                return n*(p-C/math.sqrt(n))
            cells = [str(N), str(m), f"${width*(q[9]-q[1]):.3f}$",
                     bounds(width*max(0, low[9]-high[1]), width*(high[9]-low[1])),
                     f"${shift(q[5]):.3f}$", bounds(shift(low[5]), shift(high[5]))]
            tex.append(" & ".join(cells) + r"\\")
    print(f"Recomputed {len(tex)} rows from {sum(REPLICATES.values()):,} draws with joint intervals.")
    return tex


def check_sources(rows):
    audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    formal = set(re.findall(r"\x60\x60Triadic\.([\w.]+)", audit))
    expected = {"r4_second_order", "r4_position_bound", "r4_shift_limit", "r4_window",
                "r4_decile_window", "r4_above_window", "r4_below_window", "r4_offset_one",
                "r4_offset_zero", "r4_at_critical", "Fine.expansion_proved",
                "Fine.correction_exact", "Fine.correction_bounds"}
    assert expected <= formal
    labels = []
    for stem in ("sharp-window", "sharp-window-zh"):
        src = (ROOT / "paper" / (stem + ".tex")).read_text(encoding="utf-8")
        assert src.count(r"\begin{document}") == src.count(r"\end{document}") == 1
        assert not re.search(r"\\(?:input|include|includegraphics|bibliography)\b", src)
        assert all(r"\lean{" + t + "}" in src for t in expected)
        assert all((ROOT / "Triadic" / (name + ".lean")).is_file()
                   for name in re.findall(r"\\src\{(\w+)\}", src))
        assert re.findall(r"^\d+ & \d+ & .*$", src, flags=re.M) == rows
        named = re.findall(r"\\label\{([^}]+)\}", src)
        assert len(set(named)) == len(named)
        assert set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", src)) <= set(named)
        labels.append(named)
        assert r"\frac{272-59\sqrt{10}}{128}" in src
    assert labels[0] == labels[1]
    print("Both standalone sources match the table, formal entries and cross-references.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O to enable assertions.")
    check_algebra()
    check_sources(check_table())
