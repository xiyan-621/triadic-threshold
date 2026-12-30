# Sharp thresholds and critical windows for independent book closure

**独立书图闭包的传播阈值与临界窗口** · Lean 4.19.0 · Mathlib v4.19.0

Two research drafts and their machine-checked theorems. The first determines the leading threshold for every fixed number of pages $k\ge 2$. The second bounds the transition width and the error in each fixed quantile, and gives an exact finite recursion.

| Paper | English | 中文 | Main Lean statements |
| --- | --- | --- | --- |
| I · Sharp propagation thresholds | [PDF, 9 pp.](paper/threshold.pdf) | [精确传播阈值，9 页](paper/threshold-zh.pdf) | [Threshold](Triadic/Rounds.lean) · [Quantiles](Triadic/Comparison.lean) |
| II · Critical windows and finite-size bounds | [PDF, 12 pp.](paper/window.pdf) | [临界窗口与有限规模偏差，12 页](paper/window-zh.pdf) | [Rates](Triadic/Rates.lean) · [Recursion](Triadic/Recurrence.lean) |

These anonymous research drafts were developed with OpenAI Codex. They have not been peer reviewed. The interpretation of earlier papers and the numerical programs are separate from the Lean proofs.

## What converges?

Set $k=r-2$. Start with $k$ universal vertices (hubs) and $n-k$ ordinary vertices, with no ordinary edges. Each unordered ordinary pair $e$ and each $k$-set of other vertices $W$ have **their own independent Bernoulli trial** of parameter $p$. A success adds $e$ once every vertex in $W$ is joined to both ends of $e$. Iterate to closure. Write $P_n(p)$ for the probability of obtaining the complete graph and $p_n(u)$ for the unique solution of $P_n(p)=u$ when there are at least two ordinary vertices and $0 < u < 1$.

In the full model a witness can include hubs throughout. For $j$ ordinary pages there are $m_j=\binom{k}{j}$ ways to choose the other pages. More generally the proofs allow fixed nonnegative integer multiplicities with $m_0=1$ and $m_k\ge 1$.

$$
F(x)=\sum_{j=0}^k m_j\frac{x^{2j}}{j!},\qquad
C=\max_{x\ge0}\frac{x}{F(x)},\qquad
\lim_{n\to\infty}\sqrt{n} p_n(u)=C.
$$

For fixed $c > 0$, the propagation probability at $p=c/\sqrt n$ tends to zero when $c < C$ and to one when $c > C$. With $r=4$ in the full model, set $z=(\sqrt{10}-2)/3$. Then

$$
C=\frac{\sqrt z}{1+2z+z^2/2},\qquad 0.336469565 < C < 0.336469566.
$$

See the [exact radical and rational enclosure](Triadic/Models.lean) and [median limit](Triadic/Median.lean).

## How wide is the transition?

For fixed $0 < u < v < 1$ there are positive constants $a,b_u,d,D$ such that for all sufficiently large $n$,

$$
C-a\frac{\sqrt{\log n}}{n^{1/(4(k+4))}}
\le \sqrt{n} p_n(u) \le
C+b_u\frac{\log n}{n^{1/(2(k+1))}},
$$

$$
d n^{-5/4} < p_n(v)-p_n(u)
\le D\frac{\sqrt{\log n}}{n^{1/2+1/(4(k+4))}}.
$$

For $r=4$ in the full model the [10% to 90% interval](Triadic/Deciles.lean) admits $d=10^{-4}$, without an effective starting value of $n$. The lower bound uses a [terminal size dichotomy](Triadic/GapLimit.lean) and a [stopped Hellinger comparison](Triadic/Information.lean). The upper bound uses a [linear bound on repeated pages](Triadic/LinearExcess.lean) and [proof trees with a growing size limit](Triadic/BudgetFamily.lean).

**What remains open here?** The exact order of the width, the sign and leading size of the median shift, and the limit of $P_n(C/\sqrt n)$. The [finite data](checks/finite.csv) for $4\le n\le9$ illustrate the distinction between a raw median and its scaled limit.

## Relation to the random triadic process

The starting point is [Tian and Yang, *Note on the random triadic process II*, Section 2 and Conjecture 4.1](https://arxiv.org/html/2611.25447v1#S2). We interpret each newly open walk with a distinguished spine as a separate trial. Paper I also treats the convention that only seeds and witnesses with all pages ordinary are allowed. A single random bit shared by several spines on an unmarked vertex set would change the probability space and is outside these results.

For every fixed $k\ge2$ the full constant is strictly less than $1/(2\sqrt k)$, so the lower comparison in Corollary 1.5 is incompatible with this full convention. Both constants lie strictly below the proposed expression. At $r=4$ the full, ordinary-only and proposed values are approximately **0.336470**, **0.677702** and **0.805927** respectively.

An [earlier formal counterexample by mattk7](https://github.com/lefttosolve2/open-math-agents/pull/131396) already refuted the universal conjectured formula at one large fixed $r$. See also the [review](https://github.com/lefttosolve2/open-math-agents/issues/186673) and [MathAudit discussion](https://mathaudit.org/paper/2611.25447). We make no priority claim.

## Reproduce the results

With Git, [Elan](https://github.com/leanprover/elan) and Python 3.10 or later, run from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean list-skipped
python -B checks/verify.py
python -B checks/finite.py
```

The project pins Lean and Mathlib. [Audit.lean](Audit.lean) checks 46 declarations against `propext`, `Classical.choice` and `Quot.sound`. [Replay.lean](Replay.lean) replays the local declarations over imported dependencies, rejects local axioms and fails if a theorem would be skipped. The verified run replayed 1,305 declarations from 82 local modules and skipped 97 unsafe or partial compiler helpers. No theorem was skipped.

[Lean guide](Triadic/README.md) · [Rebuild the papers](paper/README.md) · [Exact numerical checks](checks/README.md)

## 中文导读

第一篇确定了固定 $r\ge4$ 时的传播阈值首项。完整规则允许永久通用顶点继续充当书页，每组书脊与书页集合各做一次独立试验。固定目标传播概率 $u$ 后，收敛到常数的是 $\sqrt{n} p_n(u)$。在 $r=4$ 时，这个常数约为 **0.336469565938**。若种子之后只准使用普通顶点作书页，常数变为约 **0.677701503**。同一组顶点上的多条书脊共用一次随机抽签的模型不在本文范围内。

第二篇估计了分位数位置和窗口宽度。对 $r=4$ 的完整规则，当 $n$ 充分大时，传播概率从 10% 上升到 90% 所需的参数增量严格大于 $10^{-4}n^{-5/4}$，上界为常数倍的 $\sqrt{\log n} n^{-13/24}$。上下界仍有差距。精确窗口量级、中位数偏移方向、恰在临界点时的极限概率均有待研究。

两篇论文均为 AI 辅助的匿名研究稿，尚未经同行评议。上面的命令可以复现形式化核验和数值计算。
