#import "figures.typ": frame-example, bands
#set document(title: "Critical windows and finite-size bounds for independent book closure", author: "Anonymous research draft")
#set page(paper: "a4", margin: (x: 25mm, top: 22mm, bottom: 22mm), header: context if counter(page).get().first() > 1 [
  #set text(size: 8.6pt, fill: rgb("46575b"))
  Critical windows and finite-size bounds #h(1fr) Combinatorics and probability
  #v(2pt)
  #line(length: 100%, stroke: 0.35pt + rgb("abb8b9"))
], footer: context [
  #set text(size: 8.5pt, fill: rgb("46575b"))
  Research draft  #h(1fr) #counter(page).display() #h(1fr) 30 December 2026
])
#set text(font: "Libertinus Serif", size: 12pt, lang: "en")
#set par(justify: true, leading: 0.68em, spacing: 0.88em)
#set heading(numbering: "1.1")
#show heading.where(level: 1): set text(size: 14.3pt, fill: rgb("174548"))
#show heading.where(level: 2): set text(size: 12pt, fill: rgb("24383c"))
#show link: set text(fill: rgb("105e66"))
#let labelit(name,body) = block(breakable:true)[*#name.* #body]
#let qed = box[$square$]
#let repo = "https://github.com/xiyan-621/triadic-threshold"
#let pf(file,body) = link(repo + "/blob/main/Triadic/" + file + ".lean",body)
#let note(body) = block(inset:(x:10pt,y:8pt),fill:rgb("f0f5f3"),breakable:false,body)
#let proofmap(body) = block(inset:(x:8pt,y:5pt),stroke:(left:1.3pt+rgb("578886")),breakable:false)[#set text(size:9.3pt,fill:rgb("37595b"))
#body]
#let supp = repo + "/tree/main/checks"
#let first = repo + "/blob/main/paper/threshold.pdf"
#align(center)[
  #text(size:19pt,weight:"bold")[Critical windows and finite-size bounds\ for independent book closure]
  #v(6pt)
  Anonymous research draft · 30 December 2026
  #v(2pt)
  #text(size:9.5pt)[AI-assisted research · Lean 4 formalization · Not peer reviewed]
]
#v(6pt)
#note[
  *Abstract.* An independent book process on $n-k$ vertices has a propagation threshold $C n^(-1/2)$. We bound two different quantities, the error in locating a fixed quantile and the distance between two distinct quantiles. A terminal graph is typically complete or has only $O(n^(3/2))$ edges. Stopping at that scale gives a lower bound of order $n^(-5/4)$ on the width via Hellinger affinity. A linear bound on repeated pages and a second moment argument for growing trees give polynomial upper bounds with logarithmic factors. We also give an exact finite recursion.
]
= Model and main result
Fix $k>=2$ and integer multiplicities $m_j>=0$ for $0<=j<=k$, with $m_0=1$ and $m_k>=1$. Put $s=sqrt(n)$ and $N=n-k$. The graph starts empty on $N$ ordinary vertices. A trial specifies a spine $e={x,y}$, a set $W$ of $j$ other vertices, and a colour from $1$ to $m_j$. Each trial succeeds independently with probability $p$. A successful trial adds $e$ once every vertex of $W$ is joined to both endpoints. Iterate to closure $G$. Write $P_(n)(p)$ for the probability that $G$ is complete. For $N>=2$ let $p_(n)(u)$ solve $P_(n)(p)=u$.

In the full version of the process motivated by Tian and Yang [1], $m_j=binom(k,j)$ accounts for the $k-j$ permanent hubs completing a book. Each spine and page set has its own trial. Our results use this independence. Define
$ w_j=m_j/(j!), quad F(x)=sum_(j=0)^k w_j x^(2j), quad C=max_(x>=0) x/F(x)=xi/F(xi). $
The maximizer $xi>0$ is unique. Our companion paper [2] proves $s p_(n)(u) -> C$ and uniqueness of each interior quantile. All logarithms here are natural.

#labelit("Theorem 1")[For fixed $0<u<v<1$ there are positive constants $a,b_u,d,D_0$ such that, for all sufficiently large $n$,
$ C-a sqrt(log n)/n^(1/(4(k+4))) <= s p_(n)(u) <= C+b_u (log n)/n^(1/(2(k+1))), $
$ d n^(-5/4) < p_(n)(v)-p_(n)(u) <= D_0 sqrt(log n)/n^(1/2+1/(4(k+4))). $
The lower-side coefficient $a$ can be chosen independently of $u$.]
For $k=2$ in the full model, $C=0.336469565938…$. Neither a matching order for the width nor the limit of $P_(n)(C/s)$ follows from these inequalities.

#pagebreak()
= A gap in the size of the terminal graph
#labelit("Theorem 2")[Fix $b>0$. There is a constant $K$ depending only on $b$ and $k$ such that, for all sufficiently large $n$ and every $p in [0,1]$ with $p s >=16b$,
$ bb(P)(G != K_N, quad abs(G)>K s^3) <= s^2 exp(-s)+s^4 exp(-b s) =: g_(b)(s). $
Here $abs(G)$ counts ordinary edges. The exceptional probability is unconditional and uniform in $p$.]

== An adaptive exploration
Query any unexamined trial whose spine is absent and whose premises hold. Complete the closure under known successes after each query. A success adds at least one new edge. If no eligible trial remains, the graph is final, since the first missing edge in any further derivation would require such a trial. Fix a deterministic order to break ties. The next answer, given the explored history, has law $"Bernoulli"(p)$.

For a fixed vertex $x$, let $Q_x$ count queries with spine incident to $x$, and $d_x$ denote its degree. At each step the conditional expected multiplier for $exp(p Q_x/2-d_x)$ is at most one. For an incident trial this follows from
$ exp(p/2)(1-p+p exp(-1)) <= exp(p/2)(1-p/2) <=1. $
For other trials the degree cannot decrease. Pad the bounded exploration by idle steps, so the terminal expectation is at most one.

Let $T_x$ count all trials on still missing spines at $x$ whose premises hold in $G$. Every such trial has been queried and has failed. Thus $T_x<=Q_x$. Markov's inequality and a union bound give, except with probability $s^2 exp(-s)$,
$ 8b T_x <= s(d_x+s) quad "for every" x. quad (1) $
This argument avoids conditioning on the realized graph.

== Expansion of all small cuts
Write $e_(G)(Y,Z)=sum_(y in Y) abs(N_(G)(y) inter Z)$ for the number of ordered incidences. For $1<=j=abs(Y)<=2s^2/3$ and $N>=11s^2/12$, the expected number of seed edges crossing from $Y$ to $Y^c$ is at least $4b s j$. For a sum $X$ of independent indicators of mean at least $4t$, one has $bb(E)exp(-X)<=exp(-2t)$, hence $bb(P)(X<t)<=exp(-t)$.

There are at most $N^j$ choices of $Y$. Since $s^2 exp(-b s)<=1$ eventually, summing $(s^2 exp(-b s))^j$ over at most $N$ sizes costs at most $s^4 exp(-b s)$. Outside this exceptional event,
$ e_(G)(Y,Y^c) >= b s abs(Y) quad "whenever" abs(Y)<=2s^2/3. quad (2) $
The uniformity permits $Y$ to depend on the entire exploration.

#pagebreak()
== From missing edges to a degree bound
Set $R=1/b^2$, $L=max(2k,4R k!)$, $D=8b R L+1$, and $K=4D$. Suppose (1) and (2) hold. For $M>=L$ we have $binom(M,k)>=(M/2)^2/(k!)>=R M$, since $k>=2$. Consequently $binom(M,k)>=R(M-L)$ for every nonnegative integer $M$.

Fix $x$, write $Y=N_(G)(x)$ and $d=abs(Y)$. If $Z$ is any set of non-neighbours distinct from $x$, all top-size trials of a fixed colour on $x y$, $y in Z$, with pages in $N_(G)(y) inter Y$, contribute to $T_x$. The trial sets are disjoint for distinct $y$. Hence
$ 8b R (e_(G)(Z,Y)-L abs(Z)) <= s(d+s). quad (3) $

Call $x$ low if $d<=2s^2/3$ and high otherwise. For a low vertex take $Z=Y^c without {x}$. By (2), $e_(G)(Z,Y)>=b s d-d$. When $b s>=2$, (3) implies
$ 4s d - 8b R L s^2 <= s(d+s), quad "hence" d<=D s. $
Two high vertices have at least $s^2/3$ common neighbours. If they were nonadjacent, the number of corresponding top-size trials would be at least $(s^2/6)^2/(k!)$ for large $s$. This contradicts (1), whose right side is at most $s(s^2+s)$. Thus the high vertices form a clique.

== A large clique forces completion
Let $U$ be the set of high vertices. If $abs(U)>=s^2/3$ and $U^c$ is nonempty, (2) applied to $U^c$ gives a low vertex $x$ with at least $b s$ neighbours in $U$. Then $Z=U without N_(G)(x)$ has size at least $s^2/4$ for large $s$. Each $y in Z$ shares those $b s$ or more neighbours with $x$, since $U$ is a clique. The left side of (3) is at least
$ 8b R (b s/2) (s^2/4) = s^3 $
for $b s>=2L$, while the right side is at most $(D+1)s^2$. This is impossible. If $U^c$ is empty the graph is complete.

Otherwise $abs(U)<s^2/3$. Each high vertex has more than $s^2/3$ low neighbours. Counting incidences from both ends yields $abs(U)s^2/3 <= N D s$, so $abs(U)<=3D s$. The sum of all degrees is at most $3D s^3 + D s^3$. This proves Theorem 2. #qed

#proofmap[The verified estimates are #pf("Failures")[#raw("row_moment")], #pf("Cut")[#raw("expansion_tail")], #pf("Gap")[#raw("gap_deterministic")] and #pf("GapLimit")[#raw("sparse_or_complete")].]

#pagebreak()
= A lower bound on the window
For an integer $M>=0$ put $Q_(M)(p)=bb(P)_(p)(abs(G)>=M)$, temporarily suppressing $n$. Use the Bernoulli affinity
$ rho(x,y)=sqrt(x y)+sqrt((1-x)(1-y)). $
#labelit("Lemma 3")[For $0<p<=q<1$,
$ -8p^2 (1-q) log rho(Q_(M)(p),Q_(M)(q)) <= M(q-p)^2. quad (4) $]

*Proof.* Write $U=sqrt(p q)$, $V=sqrt((1-p)(1-q))$ and $E=(q-p)^2/(8p^2 (1-q))$. Squaring the differences of the two square roots gives
$ 2(1-U-V) = (sqrt(q)-sqrt(p))^2+(sqrt(1-p)-sqrt(1-q))^2
  <= (q-p)^2/(4p(1-q)). $
Indeed the two denominators after rationalizing are at least $4p$ and $4(1-q)$, and $1-q+p<=1$. Thus $1-U-V<=p E<=U E$, so $V+U exp(E)>=1$.

At a common exploration history, let $x_i,y_i$ be the conditional probabilities of reaching $M$ edges under the two laws after the next answer $i=0,1$. For the unbranched probabilities $x=(1-p)x_0+p x_1$ and $y=(1-q)y_0+q y_1$, Cauchy–Schwarz applied once to the event and once to its complement gives
$ rho(x,y)>=V rho(x_0,y_0)+U rho(x_1,y_1). $
If the present graph has $j$ edges put $m=max(M-j,0)$. Induction on the number of unexamined trials gives $rho(x,y)>=exp(-m E)$. The affinity is one after reaching $M$ or when no query can add an edge. Otherwise, a failure leaves $m$ unchanged and a success decreases it by at least one. The displayed bound is therefore at least $exp(-m E)(V+U exp(E))$. Initially $m=M$, proving (4). #qed

== Passing to quantiles
Take $16b<C$ and $M=min(floor(K s^3)+1,binom(N,2))$. By Theorem 2 the difference $Q_M-P_n$ lies in $[0,g_(b)(s)]$ at both $p=p_(n)(u)$ and $q=p_(n)(v)$ for large $n$. Indeed $s p,s q -> C$. Multiply (4) by $s^2$. Its left side tends to $-8C^2 log rho(u,v)>0$, and $M<=(K+1)s^3$. Thus every positive $d$ with
$ (K+1)d^2 < -8C^2 log rho(u,v) $
works in Theorem 1. For $k=2$ in the full model take $b=1/50$. Then $K=32 thin 000 thin 004$, $rho(0.1,0.9)=3/5$ and $C>1/3$. Since $log(3/5)<=-2/5$, one may take $d=10^(-4)$. No explicit starting value of $n$ is claimed.

#proofmap[The finite estimate uses #pf("Information")[#raw("log_affinity_bound")]. The strict limiting inequality and the numerical example are #pf("Window")[#raw("window_lower")] and #pf("Deciles")[#raw("r4_deciles")].]

#pagebreak()
= Repeated pages in a derivation
We next locate the quantiles from below. Assign to every obtained edge one successful rule giving its earliest appearance. All prerequisites of that rule appeared strictly earlier. Trace the chosen rules backwards from a root edge, retaining one copy of every edge encountered. Process pending edges in a fixed order, marking their premises as discovered when enqueued. A page is *fresh* if its vertex was previously unseen. Let $f$ and $d$ denote the numbers of fresh and repeated pages, counted with multiplicity.

#labelit("Lemma 4")[If the trace has $r$ edges then for some integer $h>=0$,
$ r=1+2f+h, quad d<=(k+4)h. $]

*Proof.* Order the vertices by discovery, starting with the root pair. Break ties within a group arbitrarily. Each of the $f$ later vertices has at least two earlier neighbours. Keep the root edge and two edges to earlier neighbours at each later vertex. Call these neighbours its parents. The $1+2f$ retained edges form a graph $B$. Its induced subgraph on any $a$ vertices has at most $2a$ edges, by orienting each retained edge towards the earlier vertex. There are $h$ remaining edges.

Each page gives a triangle in the trace. Two pages cannot give the same triangle. Its spine must be the unique latest edge in forward appearance time, and the pages of a chosen rule are distinct. Spines outside $B$ thus contribute at most $k h$ pages, even when a spine has several pages.

For a retained spine classify its page triangle by its last vertex $v$ in discovery order. Besides its two parents, $v$ has $h_v$ other earlier neighbours, and $sum_v h_v=h$. Of the possible pairs of earlier neighbours, at most $1+2h_v$ touch at least one parent. If neither endpoint is a parent, the two edges from $v$ to the pair lie outside $B$. The spine must then be the edge between those earlier neighbours. At most $2h_v$ retained edges are internal to that set.

#frame-example[*Figure 1.* The solid lines are retained edges. Vertex $v$ has parents $p_1,p_2$. The dashed edges to $x,y$ lie outside $B$. If a page on these three vertices has a retained spine, it must be $x y$.]

Summing over the last vertex gives at most $f+4h$ pages with retained spine. Including all other spines yields $f+d<=f+(k+4)h$, as required. #qed

#note[*Why this matters.* The earlier estimate $d<=min(k r,2h^2)$ in [2] allowed the number of repeated pages per extra edge to grow with the size of the trace. The new bound is independent of that size. It permits a power of $n$ as the price of reusing a vertex.]
#proofmap[See #pf("Frame")[#raw("Frame.inside")] for the induced edge estimate, and #pf("LinearExcess")[#raw("Birth.linear_excess")] for the complete counting argument.]

#pagebreak()
= Lower bound on quantile locations
Let $m=k+4$, $t=n^(1/(4m))/sqrt(log n)$ and $q=1-1/t$. Take
$ L=ceil(2t log n), quad T=1+2k L, quad A=1+6k. $
Eventually $t>=4$, $T<=A t log n$, $s=(t^2 log n)^m$ and $n^2 q^L<=1$. Put
$ h_0=(2A(1+xi))/xi^2, quad z=xi(1-h_0/t), quad b=C(1-h_0/t), $
$ c=b q, quad tau=(1+xi)/(t^2 log n). $
These constants are positive for large $n$. They satisfy
$ b F(xi)=z, quad z/s<=tau^m, quad z^2+2T tau<=xi^2. quad (5) $
For the last inequality use $(1-h_0/t)^2<=1-h_0/t$ and the bound on $T$.

== Probability of a trace
Explore a single fixed root to a prescribed size $r<=T$. At each step assign each previously seen vertex weight $tau$ and each unseen vertex weight $z^2/n$. A trace of size $r$ uses at most $2r$ vertices. Discard branches that can no longer have that size. By (5) the sum of available vertex weights never exceeds $xi^2$.

A rule receives weight $b/z$ times the product of its page weights. The sum over all choices is at most $(b/z)F(xi)=1$, since the sum of products over distinct $j$-sets is at most the $j$th power of the sum divided by $j!$. Thus total path weight at depth $r$ is at most one. A completed trace uses $r$ independent trials on distinct spines. By Lemma 4 and $tau<1$, its probability is at most
$ (c/s)^r = z/s q^r (b/z)^r (z^2/n)^f (z/s)^h
 <= z/s q^r (b/z)^r (z^2/n)^f tau^d. $
It follows that the probability for that root and size is at most $(z/s)q^r$.

== Cutting off large traces
On propagation, choose earliest rules globally. If any trace has size at least $L$, a smallest such trace has size at most $1+2k(L-1)$, by considering its immediate subtraces. If none does, a specified edge has a smaller trace. Sum over sizes and at most $n^2$ possible large roots to get
$ P_(n)(c/s) <= z/s (1+n^2 q^L)/(1-q) <= 2xi t/s -> 0. $
Since $c>=C-C(h_0+1)/t$, this proves the first inequality in Theorem 1 with $a=C(h_0+1)$. The selection of rules may depend on the sample because the sum was over all admissible traces. #qed

#pagebreak()
= A growing family of proof trees
To locate a quantile from above we need a construction whose size can grow with $n$. From now on use a new $t>=4$, put $c=C(1+4/t)$, $q=1-1/t$, $p=c/s$, and again take $L=ceil(2t log n)$ and $T=1+2k L$. Fix $b_0=C/32$ in Theorem 2, and keep its $K$. We will produce more than $K s^3$ distinct edges with probability as close to one as desired.

== Budgeting the total number of trials
Define $Z_(c)(m,r)$ for $r$ pending edges and at most $m$ trials left by
$ Z_(c)(m,0)=1, quad Z_(c)(0,r+1)=0, $
$ Z_(c)(m+1,r+1)=c sum_(j=0)^k w_j Z_(c)(m,r+2j). quad (6) $
These quantities are nonnegative and nondecreasing in $c>=0$ and $m$. One unit of budget processes one edge, replacing it by $2j$ prerequisites. To split an ordered list of pending roots into two lists, process the first and all its descendants before the second. This gives
$ Z_(c)(m,r+d)<= Z_(c)(m,r)Z_(c)(m,d), $
$ Z_(c)(m+h,r+d)>= Z_(c)(m,r)Z_(c)(h,d). $
The first bound grants each list the full budget. The second restricts the two budgets separately. Both also follow by induction in (6). Hence
$ Z_(c)(1+2k L,1)>=c F(Z_(c)(L,1)), quad Z_(c)(m+1,1)<=c F(Z_(c)(m,1)). $

== A first crossing
The total weight of paths using more than $L$ steps is discounted by at least a factor $q^L$ on replacing $c$ by $q c$. In particular,
$ Z_(q c)(T,1)<= Z_(q c)(L,1)+q^L Z_(c)(T,1). $
For any $x>=0$, $C F(x)>=x$ and $F(x)>=1$, so $q c F(x)>=x+q c-C>=x+C/t$. Comparing with the previous display gives $q^L Z_(c)(T,1)>=C/t$.

Assume $t<=s$. Then $q^L<=n^(-2)$ and $Z_(c)(T,1)>16K$ for large $n$. Take the first $M<=T$ with $Z_(c)(M,1)>=16K$. By the one-step upper bound,
$ 16K <= U:=Z_(c)(M,1) <= H:=max(1,2C F(16K)). quad (7) $
All smaller budgets have one-root mass at most $H$. This is the uniform bound used below.
#proofmap[The inequalities for combining lists are #pf("Mass")[#raw("mass_product")] and #pf("Mass")[#raw("mass_join")]. The first crossing is #pf("Crossing")[#raw("budget_crossing")].]

#pagebreak()
= Labelled certificates and conditional weights
Start at an ordinary edge $e$, with its endpoints used and $e$ pending. Process one pending edge by a fixed ordering. Choose a trial on it, taking $j$ entirely unused page vertices, mark them used and replace the edge by the $2j$ prerequisites. Stop when the queue is empty or the budget runs out. Count only completed paths. Each produces a set of trials $S$, a certificate for $e$. Let $cal(F)_e$ denote this family for budget $M$.

Every inserted edge contains a new vertex, so the spines of a certificate are distinct. The trial set recovers its path because the next pending spine is determined and identifies its unique trial. If all trials in $S$ succeed, reverse processing proves $e$. Let $"supp"(S)$ consist of all trial endpoints and page vertices. Then $abs("supp"(S))<=D_1:=2+k T$.

For any marked trial set $R$ with distinct spines, set $X="supp"(R)$. We will use only $abs(X)<=D_1$. Write
$ A_(e)(R)=sum_(S in cal(F)_e) p^(abs(S without R)). $
This is the conditional expected number of successful certificates given that the trials in $R$ succeed. It requires no conditioning on the absence of other successes.

#labelit("Lemma 5")[Suppose $1<=H<=s$, $Z>=max(T,D_1+2k)$, and define
$ E=max(k,max(1,2C) H^(2k) sum_(j=0)^k m_j), quad delta=E Z^k/s. $
If $M delta<=eta<1$, then for each root $e$,
$ (1-eta) U/s <= A_(e)(emptyset), quad
 A_e(R)<= exp(eta) cases(1 & "if " e subset.eq X, U/s & "otherwise"). quad (8) $]

== Lower estimate
Put $z(m,r)=Z_(c)(m,r)/s^r$. With $r+1$ pending edges the terms in its recursion are
$ n^j/(j!) m_j p z(m,r+2j), quad 0<=j<=k. $
If $a$ vertices are unused, the actual number of choices of page sets is $binom(a,j)$. At most $D_1$ vertices have been used. For $j<=k$ the falling factorial satisfies
$ j! binom(a,j)>=(n-Z)^j >= n^(j)(1-k Z/n)>=n^(j)(1-delta). $
Here $0<=k Z/n<=delta<1$ since $M>=1$. Induction on the remaining budget gives unconditional mass at least $(1-delta)^m z(m,r)$ from a state with $r$ pending edges and room for all remaining labels. At the root $(1-delta)^M>=1-M delta>=1-eta$.

#pagebreak()
== Upper estimate under marking
Call an edge internal when both endpoints are in $X$. In a state with $m$ steps left, let $l$ count only pending edges that are not internal. We claim the conditional mass of all continuations is at most
$ (1+delta)^m z(m,l). quad (9) $
This holds for an empty queue and when the budget is exhausted. For the induction step from $m$ to $m+1$, divide out $(1+delta)^m$. The product bound and (7) give
$ z(m,l+a) <= z(m,l)(H/s)^a. $

Assign a weight $H^2$ to a page vertex in $X$ and $(H/s)^2$ to one outside. Let $omega(W)$ be the product for a chosen page set $W$. The total weight of available vertices is at most $(D_1+1)H^2<=Z H^2$. Summing $omega(W)$ over all choices of sets and colours costs at most
$ B=(sum_(j=0)^k m_j)(Z H^2)^k. $
Indeed the order-$j$ elementary symmetric sum is bounded by the $j$th power of the total weight divided by $j!$. We have $p B<=delta$ and $B/s<=delta$.

*Internal spine.* There is at most one matching trial in $R$. For it the trial costs one, all its pages are marked, and $l$ is unchanged. Its contribution is at most $z(m,l)$. For all other trials pay $p$. Each unmarked page introduces two external prerequisites. The product bound shows that the contribution for this choice is at most $p z(m,l) omega(W)$. Summing and using monotonicity in the budget proves (9).

*External spine.* Write $l+1$ for the external count before processing. No trial on this spine matches $R$. Choices avoiding $X$ add exactly $2j$ external edges. By $binom(N,j)<=n^j/(j!)$, these choices contribute at most $z(m+1,l+1)$ by (6).

A choice using a marked page creates at least one more external edge in addition to the two per unmarked page. Its contribution is at most $p z(m,l) omega(W)/s$, because $H<=s$, $H>=1$, and at least one marked page contributes the factor $H^2$. Summing gives at most $delta p z(m,l)<=delta z(m+1,l+1)$ by the seed term in (6). This proves (9). At a single root $l$ is zero or one and $(1+delta)^M<=exp(eta)$, yielding (8). #qed

#proofmap[The conditional argument is implemented in #pf("Branch")[#raw("conditioned_step")], #pf("BudgetFamily")[#raw("BookBudget.family")] and #pf("RootMass")[#raw("BookBudget.roots")].]

#pagebreak()
= Counting each edge once
Let $X_e$ be the number of successful certificates for $e$, $X=sum_e X_e$, $Y=sum_e X_e^2$, and $mu=binom(N,2) U/s$. By (7), $mu>=2K s^3$ for large $n$. The two bounds in (8) with no marking imply
$ (1-eta) mu <= bb(E) X <= exp(eta) mu. $

To estimate second moments, fix a certificate $R$ contributing to the first factor and condition on its success. For a second certificate for the same root, the total conditional mass is at most $exp(eta)$. Over all possible second roots there are at most $D_1^2$ internal ones. All other roots cost at most $exp(eta) U/s$ each. Multiply by $p^(abs(R))$ and sum to obtain
$ bb(E) Y <= exp(2eta) mu, quad bb(E) X^2 <= exp(2eta) mu (mu+D_1^2). $

Every successful certificate forces its root edge. The integer inequality $2X_e<=bold(1)_(e in G)+X_e^2$ implies $2X<=abs(G)+Y$, and $Y>=X$. Consequently
$ mu^2/4 bold(1)_(abs(G)<=K s^3) <= X^2+mu Y+mu^2-3mu X. $
When the indicator vanishes the right side is at least $(X-mu)^2$. Otherwise substitute $Y>=2X-mu/2$ and complete the square. If $D_1^2<=eta mu$, taking expectations yields
$ bb(P)(abs(G)<=K s^3)<=4(exp(2eta)(2+eta)-3(1-eta)+1)=:ell(eta). $

== Choosing the scale
Fix a target $0<u<1$. Choose $0<eta<1$ so small that $ell(eta)<(1-u)/2$, possible by continuity. Set $J=2+2k+(k+1)(1+6k)$ and choose $0<alpha<=1$ so that $E (J alpha)^(k+1)<=eta$. Now use
$ t=alpha n^(1/(2(k+1)))/(log n), quad Z=J t log n. $
Eventually $4<=t<=s$, $T<=(1+6k)t log n$ and $Z>=max(T,D_1+2k)$. Thus $M delta<=E Z^(k+1)/s<=eta$, while $D_1^2<=Z^2<=eta s<=eta mu$. Theorem 2 now gives $1-P_(n)(c/s)<=ell(eta)+g_(b_0)(s)<1-u$.

This proves the upper location bound with $b_u=4C/alpha$. Apply it at $v$ and subtract the lower location bound at $u$. The upper-side error is smaller in order since $1/(2(k+1))>1/(4(k+4))$. Together with (4) this proves Theorem 1. #qed

#pagebreak()
= An exact recursion at finite size
For a target graph $J$ on the same vertex set, keep only trials with spine in $J$. Let $f(J)$ be the probability that the restricted process fills $J$. For $H subset.eq J$ put
$ a(J,H) = sum_(e in J without H) sum_(j=0)^k m_j binom(d_(H)(e),j), $
where $d_(H)(e)$ is the number of common neighbours of the endpoints in $H$.

#labelit("Proposition 6")[The terminal probability of $H$ in the restricted process on $J$ is $f(H)(1-p)^(a(J,H))$. In particular,
$ f(J)=1-sum_(H subset.neq J) f(H)(1-p)^(a(J,H)), quad P_(n)(p)=f(K_N). $]
*Proof.* To end at $H$, the rules with spines in $H$ must fill it. Also every trial on $J without H$ whose premises hold in $H$ must fail. Conversely these events suffice, as a first edge outside $H$ would need one of those failed trials. The events concern disjoint sets of spines. Sum their product over subgraphs and separate $H=J$. The recursion starts at $f(emptyset)=1$. #qed

== Exact arithmetic for the full model at $k=2$
The following entries are rounded to six decimal places. Here $n$ includes the two hubs. The last column evaluates the probability at the leading prediction.
#align(center)[
#set text(size:10.5pt)
#table(columns:6,align:right,stroke:none,inset:5pt,
 table.hline(stroke:0.6pt+rgb("50817a")),
 table.header([$n$],[$p_(n)(0.1)$],[$p_(n)(0.5)$],[$p_(n)(0.9)$],[$s p_(n)(0.5)$],[$P_(n)(C/s)$]),
 table.hline(stroke:0.3pt+rgb("a6bdb8")),
 [4],[0.100000],[0.500000],[0.900000],[1.000000],[0.168235],
 [5],[0.276267],[0.554576],[0.817452],[1.240070],[0.019467],
 [6],[0.298208],[0.493592],[0.714638],[1.209049],[0.002836],
 [7],[0.277046],[0.429117],[0.628846],[1.135337],[0.000669],
 [8],[0.249375],[0.378091],[0.561934],[1.069404],[0.000271],
 [9],[0.224840],[0.339781],[0.508657],[1.019343],[0.000178],
 table.hline(stroke:0.6pt+rgb("50817a")))
]
#bands[*Figure 2.* The green segments run from the 10th to the 90th percentile. Dots show the median and orange ticks mark $C/s$. The horizontal axis uses the original probability parameter.]

Dyadic bisection gives intervals of width $2^(-54)$. The last column uses rational enclosures of $C$ and $s$. At $n=9$ the median happens to be close to $C$. It is the *scaled* median that converges to $C$. These data do not determine the limit of $P_(n)(C/s)$.

#pagebreak()
= Scope, verification and open problems
In the terminology of [1], $k=r-2$. Our full model assigns a separate trial to each spine with each set of pages. It allows a permanent hub to occur in a later witness. If only seeds and all-ordinary witnesses are allowed, take $m_0=m_k=1$ and all intervening multiplicities zero. Theorems 1 and 2 hold in both cases with their respective $C$. Assigning a single Bernoulli bit to an unmarked vertex set would change dependencies across spines. The proofs of (1), (4), (8) and Proposition 6 use separate coordinates.

The window and location estimates answer different questions. Translating every quantile by the same small amount changes its location and leaves every interquantile distance unchanged. In particular, the lower bound on width gives no lower bound on the median's displacement from $C/s$. Determining its sign, the correct width and the probability at exactly $C/s$ remains open here.

== Machine-checked results
The #link(repo)[Lean 4 project] uses explicit averages on finite product spaces. The following identifiers are in the #raw("Triadic") namespace.
#note[
#set text(size:10.45pt)
#pf("Rates")[#raw("book_location")] and #pf("Rates")[#raw("book_window_rates")] specialize Theorem 1 to actual sets of hub pages. #pf("Rates")[#raw("location_rates")] and #pf("Rates")[#raw("window_rates")] allow general multiplicities. #pf("Deciles")[#raw("r4_deciles")] gives the explicit coefficient in §3.

#pf("Adaptive")[#raw("adaptive_affinity")] and #pf("Information")[#raw("log_affinity_bound")] prove the stopped comparison. #pf("LowerRate")[#raw("quantitative_subcritical")] and #pf("UpperRate")[#raw("quantitative_supercritical")] give the two probability estimates used for locations.

#pf("Recurrence")[#raw("terminal_probability")], #pf("Recurrence")[#raw("finite_recurrence")] and #pf("EscapeCount")[#raw("escape_count")] establish Proposition 6 and its exponent. The Python implementation, numerical table and interpretation of earlier papers are separate from the kernel proofs.
]
The #link(supp)[companion Python program] computes integer coefficients in $q=1-p$. Isomorphic target graphs share a polynomial. Every labelled proper subgraph of a representative is still counted, with its own exponent. At $n=9$ there are $1044$ isomorphism classes on seven ordinary vertices. The resulting polynomial has degree $145$.

The table is independently checked for up to four ordinary vertices by enumerating the first successful common-neighbour count on each spine. This representation works because the successive sets of available trials are nested, with independently sampled new trials. The code compares entire polynomials. The research and formalization were assisted by OpenAI Codex.

#heading(numbering:none)[References]
#set text(size:10.5pt)
[1] F. Tian and Y. Yang. #link("https://arxiv.org/abs/2611.25447v1")[Note on the random triadic process II]. arXiv:2611.25447v1 (2026), §2, Lemma 3.5 and Conjecture 4.1.

[2] Anonymous. #link(first)[Sharp propagation thresholds for independent book closure]. Companion research draft, 29 December 2026, §§1–3 and 5.
