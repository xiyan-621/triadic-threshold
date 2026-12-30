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
