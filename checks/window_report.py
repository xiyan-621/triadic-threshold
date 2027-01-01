"""Analyze complete-closure draws from crossing.c, using only the standard library.

One file per N, fixed sample sizes. The displayed intervals have joint coverage
at least 95% per row under independent draws. For 3 quantiles in one row there
are six tails; a union bound assigns each at most 1/120. The continuous law is
that of a finite selection of continuous edge thresholds. Monte Carlo errors
here exclude model, floating point and pseudorandom generator errors.
"""
import argparse
import csv
import math
import zipfile
from pathlib import Path

REPLICATES = {128: 8000, 256: 8000, 512: 8000, 1024: 5000, 2048: 2500,
              3072: 1000, 4096: 1000, 6144: 600, 8192: 600}
XI = math.sqrt((math.sqrt(10) - 2) / 3)
C = XI / (1 + 2 * XI**2 + XI**4 / 2)


def ranks(m, j, tails=120):
    """1-based bounds r,s, so P(Bin(m,j/10)<r or >=s) <= 2/tails."""
    weight, total = (10 - j)**m, 10**m
    acc = low = 0
    for k in range(m + 1):
        acc += weight
        if acc * tails <= total:
            low = k + 1
        if (total - acc) * tails <= total:
            return low, k + 1
        weight = weight * (m - k) * j // ((k + 1) * (10 - j))
    raise ArithmeticError("Binomial mass failed to sum to one")


def read(path, size):
    data = []
    with path.open("r", encoding="utf-8-sig", newline="") as f:
        for k, row in enumerate(csv.DictReader(f)):
            p = float(row["p"])
            if not (int(row["N"]) == size and int(row["rep"]) == k and
                    int(row["target"]) == size * (size - 1) // 2 and 0 < p < 1):
                raise ValueError(f"Unexpected data in {path}, row {k+2}")
            data.append(p)
    if len(data) != REPLICATES[size]:
        raise ValueError(f"{path}: expected {REPLICATES[size]} draws, got {len(data)}")
    return sorted(data)


def summarize(size, data, tails):
    m, n = len(data), size + 2
    sample = [0.0] + data + [1.0]
    q, low, high = {}, {}, {}
    for j in (1, 5, 9):
        r, s = ranks(m, j, tails)
        q[j] = sample[(j*m + 9) // 10]
        low[j], high[j] = sample[r], sample[s]
    z = n**1.25
    scale = lambda p: n*(p - C/math.sqrt(n))
    return [size, n, m, *(f"{q[j]:.10f}" for j in (1, 5, 9)),
            *(f"{x:.6f}" for x in (z*(q[9]-q[1]), max(0., z*(low[9]-high[1])),
                                   z*(high[9]-low[1]), scale(q[5]), scale(low[5]),
                                   scale(high[5])))]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="Raw CSV directory or window-draws.zip")
    parser.add_argument("--output", type=Path, default=Path("window.csv"))
    parser.add_argument("--joint", action="store_true",
                        help="Split the error budget over all rows as well.")
    args = parser.parse_args()
    def analyze(source):
        tails = 120 * (len(REPLICATES) if args.joint else 1)
        return [summarize(k, read(source / f"Complete{k}.csv", k), tails)
                for k in REPLICATES]

    if args.directory.is_file():
        with zipfile.ZipFile(args.directory) as archive:
            rows = analyze(zipfile.Path(archive))
    else:
        rows = analyze(args.directory)
    with args.output.open("w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["N", "n", "draws", "p10", "p50", "p90", "scaled_width",
                         "width_low", "width_high", "shift", "shift_low", "shift_high"])
        writer.writerows(rows)


if __name__ == "__main__":
    main()
