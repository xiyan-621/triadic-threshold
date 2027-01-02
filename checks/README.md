# Numerical checks

Run from the repository root with Python 3.10 or later. The programs use the standard library and require assertions to be enabled.

```sh
python -B checks/verify.py
python -B checks/finite.py
python -B checks/forward.py
```

[verify.py](verify.py) brackets the constants with rational arithmetic. It compares explicit hub subsets with numbered trials round by round. With three ordinary vertices it checks every outcome for two and three hubs. At two hubs and trial probability 1/2, the full propagation probability is 13/32 and the ordinary-only probability is 1/8.

[finite.py](finite.py) computes the full two-hub model for 2 to 7 ordinary vertices. It groups target graphs by isomorphism and sums over every labelled proper subgraph of each representative. It checks the integer coefficients against a separate enumeration for up to four ordinary vertices, then uses rational bisection and verifies rounding against [finite.csv](finite.csv). Use `--max-ordinary 4` for a short run or `--write` to regenerate the entire table.

[forward.py](forward.py) verifies every coefficient for all six rows by a second method. It starts with labelled seed graphs, then processes certified edges one at a time. It enumerates the actual pairs of pages, including hubs. If a new edge opens `d` books with the same uncertified spine, their combined failure probability is `q^d`, where `q = 1 - p`. Only the final comparison uses the terminal-graph recurrence. At nine total vertices the two algorithms agree on all 146 coefficients of the degree-145 polynomial.

The forward calculation merges states only after relabelling both the processed and pending edge sets by one permutation. When extending a seed graph by a vertex it counts every possible incident subset and checks the multiplicity for each edge count. Use `--max-ordinary 6` for a short run.

The CSV counts both hubs in `n_total`. The columns `p10`, `p50` and `p90` are trial probabilities, `width` is their outer difference, and `scaled_median` multiplies the median by the square root of the total vertex count. The final column evaluates propagation at the asymptotic leading prediction.

The recursion and its exponent are proved in [Recurrence.lean](../Triadic/Recurrence.lean) and [EscapeCount.lean](../Triadic/EscapeCount.lean). The programs and CSV are separate computational checks.

## Paper IV

```sh
python -B checks/check_limit.py
```

[check_limit.py](check_limit.py) verifies both manuscript endpoints and the [Lean enclosure](../Triadic/WidthCertificate.lean) using fractions. It brackets $\pi$ by the alternating arctangent series in Machin's formula, verifies bounds on the positive radicals by squaring, and compares two polynomial integrals with the Gaussian target. It then repeats the calculation with a finer grid, 44 and 45 terms, and integer square roots. This last calculation independently verifies the 20-place rounding in both abstracts. All of these intervals are for the asymptotic constant. The program reads no simulations.

The proof of convergence and the 20-place endpoint inequalities are checked directly in Lean. The narrower Python interval is a separate arithmetic check. The proof uses no general martingale central limit theorem as an assumption.

## Paper III

The table in the [English](../paper/sharp-window.tex) and [Chinese](../paper/sharp-window-zh.tex) manuscripts is computed from [34,700 archived draws](window-draws.zip). Recheck the shift with exact rational arithmetic, the nine rows of [window.csv](window.csv), both printed tables and the formal entry points with

```sh
python -B checks/check_paper.py
```

To write a separate copy of the summary, run

```sh
python -B checks/window_report.py checks/window-draws.zip --joint --output reproduced.csv
```

The first column is the ordinary vertex count $N$. The total is $n=N+2$. The units of the last six columns are those of $W=n^{5/4}(p_{90}-p_{10})$ and $S=n(p_{50}-C/\sqrt n)$. The predicted limit of the **signed median shift** $S$ is $-\mu$. The theorem bounds $W$ above and away from zero for sufficiently large $n$. It gives no limiting value of $W$.

[window_report.py](window_report.py) uses the empirical order statistic of rank $\lceil mu\rceil$ for $m$ draws at level $u$. Its default confidence intervals apply to each row separately. The published table uses `--joint`, which assigns at most $1/1080$ to each of the 54 binomial tails. The binomial sums use integers. Differences use opposite interval endpoints. [check_paper.py](check_paper.py) rounds the printed bounds outwards from the unrounded draws. The 95% simultaneous coverage calculation assumes independent exact draws. It does not model pseudorandom or floating-point errors.

### Simulation

[crossing.c](crossing.c) assigns one exponential clock to each ordinary pair. At a fixed $p$, the probability of surviving the next $q$ queries after any previous failures is $(1-p)^q$. This gives the same marginal closure law as independent trials on books. The joint coupling over different $p$ can differ. The stopping rule used in the archive requires the graph to become complete.

Compile with a C11 compiler. A quick check with two repetitions at $N=128$ is

```sh
cc -std=c11 -O3 checks/crossing.c -lm -o crossing
./crossing 128 2 15359 0
```

To regenerate all samples, the four arguments are $N$, the sample count in [window.csv](window.csv), the seed $15231+N$, and zero for complete closure. Save the output as `CompleteN.csv` with the numeric value of $N$ substituted. Here is a POSIX shell example, which can take many hours and uses quadratic memory. The archive suffices for the table check above.

```sh
mkdir -p draws
tail -n +2 checks/window.csv | while IFS=, read -r size total count rest
do
    ./crossing "$size" "$count" "$((15231+size))" 0 > "draws/Complete$size.csv" || exit 1
done
python -B checks/window_report.py draws --joint --output draws/reproduced.csv
```

The fast path switches to bit intersections once many edges are pending. Compile with `-DQUEUE_ONLY` for a direct check on smaller runs. The `p` column is the threshold draw. The diagnostic columns `peak_x` and `processed` depend on the processing order. Platform math libraries can cause small numerical differences. None of the formal results use these samples.
