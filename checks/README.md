# Numerical checks

Run from the repository root with Python 3.10 or later. Both programs use the standard library and require assertions to be enabled.

```sh
python -B checks/verify.py
python -B checks/finite.py
```

[verify.py](verify.py) brackets the constants with rational arithmetic. It compares explicit hub subsets with numbered trials round by round. With three ordinary vertices it checks every outcome for two and three hubs. At two hubs and trial probability 1/2, the full propagation probability is 13/32 and the ordinary-only probability is 1/8.

[finite.py](finite.py) computes the full two-hub model for 2 to 7 ordinary vertices. It groups target graphs by isomorphism and sums over every labelled proper subgraph of each representative. It checks the integer coefficients against a separate enumeration for up to four ordinary vertices, then uses rational bisection and verifies rounding against [finite.csv](finite.csv). Use `--max-ordinary 4` for a short run or `--write` to regenerate the entire table.

The CSV counts both hubs in `n_total`. The columns `p10`, `p50` and `p90` are trial probabilities, `width` is their outer difference, and `scaled_median` multiplies the median by the square root of the total vertex count. The final column evaluates propagation at the asymptotic leading prediction.

The recursion and its exponent are proved in [Recurrence.lean](../Triadic/Recurrence.lean) and [EscapeCount.lean](../Triadic/EscapeCount.lean). The programs and CSV are separate computational checks.
