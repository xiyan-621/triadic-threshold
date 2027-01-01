# Sharp thresholds and critical windows for independent book closure

**独立书图闭包的传播阈值与临界窗口** · Lean 4.19.0 · Mathlib v4.19.0

**Paper III gives matching upper and lower bounds for the two-page process.** Any two distinct fixed interior quantiles are separated by $\Theta(n^{-5/4})$. Their common displacement from the leading threshold is $-\mu/n+O(n^{-5/4})$, with $\mu=(272-59\sqrt{10})/128$. At $p=C/\sqrt n$ the propagation probability tends to one.

| Paper | English | 中文 | Main Lean statements |
| --- | --- | --- | --- |
| I · Sharp propagation thresholds | [PDF, 9 pp.](paper/threshold.pdf) | [精确传播阈值，9 页](paper/threshold-zh.pdf) | [Threshold](Triadic/Rounds.lean) · [Quantiles](Triadic/Comparison.lean) |
| II · Critical windows and finite-size bounds | [PDF, 12 pp.](paper/window.pdf) | [临界窗口与有限规模偏差，12 页](paper/window-zh.pdf) | [Rates](Triadic/Rates.lean) · [Recursion](Triadic/Recurrence.lean) |
| III · The sharp window and a second-order shift | [PDF, 14 pp.](paper/sharp-window.pdf) · [LaTeX](paper/sharp-window.tex) | [精确窗口与二阶位移，12 页](paper/sharp-window-zh.pdf) · [LaTeX](paper/sharp-window-zh.tex) | [Order and shift](Triadic/ExactWindow.lean) · [Tails](Triadic/WindowTails.lean) · [Critical point](Triadic/CriticalPoint.lean) |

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

## The two-page window

Suppose $r=4$ and both hubs are always eligible pages. For every fixed $0 < u < v < 1$, Paper III proves

$$
p_n(u)=\frac{C}{\sqrt n}-\frac{\mu}{n}+O_u(n^{-5/4}),\qquad
p_n(v)-p_n(u)=\Theta_{u,v}(n^{-5/4}).
$$

The [closed form and enclosure](Triadic/ShiftValue.lean) give $0.667387641016 < \mu < 0.667387641017$. In particular, $n(C/\sqrt n-p_n(u))\to\mu$. The displacement is larger than the entire width. It cancels when two quantiles are subtracted. The [10% to 90% interval](Triadic/ExactWindow.lean) has the eventual lower bound $10^{-4}n^{-5/4}$. The proof gives no effective starting size.

For $p=p(n)$ in $[0,1]$, define

$$
Y_n=n^{5/4}\left(p-\frac C{\sqrt n}+\frac\mu n\right).
$$

The probability $P_n(p)$ [tends to one or zero](Triadic/WindowTails.lean) as $Y_n$ tends to $+\infty$ or $-\infty$, respectively. Thus at $p=C/\sqrt n-a/n$ it [tends to one for $a<\mu$ and zero for $a>\mu$](Triadic/CriticalPoint.lean), including the limit one for $a=0$.

**Remaining questions.** Does $n^{5/4}(p_n(v)-p_n(u))$ have a limit? What is the profile at fixed $Y_n$, including the corrected centre $Y_n=0$? Do other page counts have the same width exponent? The [simulations](checks/README.md#paper-iii) illustrate finite sizes and play no role in the proof.

## General bounds from Paper II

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

The lower bound uses a [terminal size dichotomy](Triadic/GapLimit.lean) and a [stopped Hellinger comparison](Triadic/Information.lean). The upper bound uses a [linear bound on repeated pages](Triadic/LinearExcess.lean) and [proof trees with a growing size limit](Triadic/BudgetFamily.lean).

At $k=2$, Paper III improves the upper bound from $O(\sqrt{\log n}\,n^{-13/24})$ to $O(n^{-5/4})$ in the full model. Paper II also gives an [exact finite recursion](Triadic/Recurrence.lean). The [finite data](checks/finite.csv) for $4\le n\le9$ illustrate the distinction between a raw median and its scaled limit.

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
python -B checks/forward.py
python -B checks/check_paper.py
```

The project pins Lean and Mathlib. [Audit.lean](Audit.lean) checks 59 declarations against `propext`, `Classical.choice` and `Quot.sound`. [Replay.lean](Replay.lean) replays the local declarations over imported dependencies, rejects local axioms and fails if a theorem would be skipped. The verified run replayed 3,648 declarations from 251 local modules and skipped 283 unsafe or partial compiler helpers. No theorem was skipped.

[Lean guide](Triadic/README.md) · [Rebuild the papers](paper/README.md) · [Numerical checks and archived samples](checks/README.md)

## 中文导读

第一篇确定了固定 $r\ge4$ 时的传播阈值首项。完整规则允许永久通用顶点继续充当书页，每组书脊与书页集合各做一次独立试验。固定目标传播概率 $u$ 后，收敛到常数的是 $\sqrt{n} p_n(u)$。在 $r=4$ 时，这个常数约为 **0.336469565938**。若种子之后只准使用普通顶点作书页，常数变为约 **0.677701503**。同一组顶点上的多条书脊共用一次随机抽签的模型不在本文范围内。

第二篇给出一般页数下的分位数界、窗口界和有限规模精确递推。对于 $r=4$ 的完整规则，旧下界为 $n^{-5/4}$ 阶，旧上界为 $\sqrt{\log n}\,n^{-13/24}$ 阶。

[第三篇中文稿](paper/sharp-window-zh.pdf)将这个上界收紧到与下界相同的量级。任意固定的 $0 < u < v < 1$ 都满足

$$
p_n(v)-p_n(u)=\Theta_{u,v}(n^{-5/4}),\qquad
n\left(\frac C{\sqrt n}-p_n(u)\right)\longrightarrow
\frac{272-59\sqrt{10}}{128}.
$$

固定分位数共同向左移动约 $0.667387641016/n$，超过窗口本身的宽度。所以在 $C/\sqrt n$ 处，完全传播概率趋于 1。修正中心 $C/\sqrt n-\mu/n$ 处的极限概率、窗口内的极限曲线以及缩放窗口宽度是否收敛到固定数值仍未确定。

第三篇提供[中文单文件 LaTeX](paper/sharp-window-zh.tex) 和[英文单文件 LaTeX](paper/sharp-window.tex)。[主定理](Triadic/ExactWindow.lean)直接使用[已证明的漂移估计](Triadic/UniformDrift.lean)。三篇都是 AI 辅助的匿名研究稿，尚未经同行评议。上面的命令可复现形式化核验和数值计算。
