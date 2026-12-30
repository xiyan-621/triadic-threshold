#set document(title: "Sharp propagation thresholds for independent book closure", author: "Anonymous research draft")
#set page(paper: "a4", margin: (x: 25mm, top: 22mm, bottom: 22mm), header: context if counter(page).get().first() > 1 [
  #set text(size: 8.6pt, fill: rgb("46575b"))
  Independent book closure #h(1fr) Combinatorics and probability
  #v(2pt)
  #line(length: 100%, stroke: 0.35pt + rgb("abb8b9"))
], footer: context [
  #set text(size: 8.5pt, fill: rgb("46575b"))
  Research draft  #h(1fr) #counter(page).display() #h(1fr) 29 December 2026
])
#set text(font: "Libertinus Serif", size: 11.75pt, lang: "en")
#set par(justify: true, leading: 0.62em, spacing: 0.8em)
#set heading(numbering: "1.1")
#show heading.where(level: 1): set text(size: 14.3pt, fill: rgb("174548"))
#show heading.where(level: 2): set text(size: 12pt, fill: rgb("24383c"))
#show link: set text(fill: rgb("105e66"))
#let labelit(name,body) = block(breakable:true)[*#name.* #body]
#let qed = box[$square$]
#let repo = "https://github.com/xiyan-621/triadic-threshold"
#let pf(file,body) = link(repo + "/blob/main/Triadic/" + file + ".lean",body)
#let wedge(pic-caption) = block(inset:(x:9pt,y:7pt),stroke:0.4pt+rgb("bfd0ce"),radius:2pt)[
  #grid(columns:(180pt,1fr),column-gutter:12pt,align:horizon,
    box(width:180pt,height:86pt)[
      #let seg(a,b,c,wide,pat: "solid") = line(start:a,end:b,stroke:(paint:c,thickness:wide,dash:pat))
      #let arm = rgb("145f61")
      #let seed = rgb("ad5c27")
      #let u = (17pt,62pt)
      #let v = (163pt,62pt)
      #let w = (90pt,36pt)
      #let x = (38pt,13pt)
      #let y = (142pt,13pt)
      #place(top+left,seg(u,v,rgb("839096"),0.6pt,pat:"dashed"))
      #for (a,b) in ((u,x),(x,w),(w,y),(y,v)) {place(top+left,seg(a,b,seed,1.3pt))}
      #for a in (u,v) {place(top+left,seg(a,w,arm,1.8pt))}
      #for a in (u,v,w,x,y) {place(top+left,dx:a.at(0)-2.8pt,dy:a.at(1)-2.8pt,circle(radius:2.8pt,fill:rgb("162f35")))}
      #place(top+left,dx:11pt,dy:69pt)[$u$]
      #place(top+left,dx:160pt,dy:69pt)[$v$]
      #place(top+left,dx:86pt,dy:20pt)[$w$]
      #place(top+left,dx:26pt,dy:0pt)[$x$]
      #place(top+left,dx:149pt,dy:0pt)[$y$]
    ],
    text(size:10.1pt, pic-caption)
  )
]
#align(center)[
  #text(size:19.6pt,weight:"bold")[Sharp propagation thresholds for\ independent book closure]
  #v(6pt)
  Anonymous research draft · 29 December 2026
  #v(2pt)
  #text(size:9.5pt, style:"italic")[AI-assisted manuscript and Lean 4 formalization · Not peer reviewed]
]
#v(5pt)
#block(inset:(x:11pt,y:9pt),fill:rgb("f0f4f2"))[
  *Abstract.* A missing edge can be added through a set of common neighbours. Give each choice of edge and witness set independent trials, with a fixed multiplicity depending on the size of the set. We determine the leading constant for propagation at scale $n^(-1/2)$. A weighted count of acyclic derivations yields the lower bound. For the upper bound, a fixed-depth second moment argument supplies common neighbours, followed by independent rounds that create a clique and absorb the other vertices. With $k$ universal vertices available as witnesses throughout, the constant is strictly below $1/(2 sqrt(k))$ for all fixed $k>=2$. For $k=2$ it is $0.3364695659 dots$ by truncation.
]

= Model and main theorem
Fix an integer $k>=2$ and nonnegative integers $m_0,...,m_k$ with $m_0=1$ and $m_k>=1$. Let $U$ have $N=n-k$ vertices. The independent Bernoulli trials, each of probability $p$, are indexed by
$ (e,W,a), quad e={x,y} in binom(U,2), quad W subset.eq U without e, quad j=abs(W)<=k, quad 0<=a<m_j. $
The integer $a$ distinguishes trials with identical premises. A successful trial adds its *spine* $e$ when $x w$ and $y w$ are present for all $w in W$. Each $w$ gives one triangular page. A successful trial with $W=emptyset$ gives a seed. Start with no ordinary edges and repeatedly apply these rules to obtain the least closed graph. *Propagation* means that every pair is eventually present.

#labelit("Theorem 1")[
  Put
  $ F(x)=1+ sum_(j=1)^k m_j x^(2j)/(j!), quad c_* = max_(x>=0) x/F(x). $
  At $p=c/sqrt(n)$ with fixed $c>0$, the probability of propagation tends to zero for $c<c_*$ and to one for $c>c_*$. For each $0<u<1$, the unique rate $p_(n)(u)$ giving probability $u$ for $N>=2$ satisfies $sqrt(n) p_(n)(u) -> c_*$. No assertion is made at equality.
]

The maximum occurs at the unique positive solution $xi$ of
$ sum_(j=1)^k (2j-1) m_j x^(2j)/(j!) = 1. $
The left side increases strictly from zero to infinity. Subtracting it from one gives the numerator of the derivative of $x/F(x)$. Thus $c_*=xi/F(xi)$. The same result holds if $N$ differs from $n$ by a bounded amount. Apply the theorem with $N+k$ in place of $n$ and squeeze the rescaled parameter between nearby fixed constants.

#pagebreak()
= The two witness conventions
In the random generalized triadic process of Tian and Yang [4], put $k=r-2$. The initial graph has a clique $S$ of $k$ universal vertices joined to the independent set $U$. Only ordinary spines are missing. We use the open walks of Section 2, taking one independent trial for each pair of a spine and a $k$-element page set. The multiple trials for a single spine in Lemma 3.5 of [4] are relevant to this interpretation.

== From rounds to closure
An equivalent experiment samples all trial bits in advance. At each round, read one bit for each newly available page set of each still missing spine. A set becomes available when its last premise appears, including at time zero for an all-universal set. An old set for a still missing spine must have failed earlier. Induction therefore gives precisely the same graph in each round as applying every enabled rule with satisfied premises. A round without additions is stationary. At most $binom(N,2)$ productive rounds are possible.

In the *full* convention we take page sets anywhere outside the spine, as permitted in the definition of $W$ in [4, §2]. A set of $j$ ordinary pages has $binom(k,k-j)=binom(k,j)$ completions in $S$, all imposing the same ordinary premises. Thus $m_j=binom(k,j)$. The *ordinary-only* convention keeps the first seeds but subsequently takes every page in $U$. It has $m_0=m_k=1$ and $m_j=0$ for $0<j<k$. The latter calculation is useful because [4] also counts walks after removing $S$.

== Consequences for the proposed constant
Write $C_k$ for the full constant, $B_k$ for the ordinary-only constant and $D_k$ for the expression in Conjecture 4.1 of [4]. Theorem 1 gives
$ C_k < B_k = (2k-1)/(2k) (k!/(2k-1))^(1/(2k)) < D_k = k^(1/(2k)) B_k. $
Indeed the full polynomial strictly exceeds $1+x^(2k)/(k!)$ at any positive $x$. Evaluate at its maximizer. The equation for the ordinary-only maximizer is $(2k-1)x^(2k)=k!$. The last identity follows on simplifying the proposed expression
$ D_k=1/2 (k!)^(1/(2k)) ((2k-1)/k)^((2k-1)/(2k)). $

Also $F(x)>1+k x^2 >= 2 sqrt(k) x$ for positive $x$ in the full model. Thus $C_k<1/(2 sqrt(k))<2/5$. In particular, propagation at $p=(2/5)/sqrt(n)$ has probability tending to one for *every* fixed $r>=4$. Under this convention the strict lower comparison of Corollary 1.5 in [4] fails. For $r=4$ the exact evaluation is
$ u=(sqrt(10)-2)/3, quad C_2=sqrt(u)/(1+2u+u^2/2), quad 0.336469565<C_2<0.336469566. $

#align(center)[
  #set text(size:10pt)
  #table(columns:(0.7fr,1.2fr,1.2fr,1.2fr),align:center,stroke:none,inset:4pt,
    table.hline(stroke:0.5pt+rgb("507774")),
    table.header([$k$],[Full $C_k$],[Ordinary-only $B_k$],[Proposed $D_k$]),
    table.hline(stroke:0.3pt+rgb("9db7b4")),
    [2],[0.336469566],[0.677701503],[0.805927449],
    [3],[0.270858310],[0.859044434],[1.031658207],
    [4],[0.232990684],[1.020697858],[1.213821155],
    table.hline(stroke:0.5pt+rgb("507774")))
  #text(size:9pt,style:"italic")[Table 1. Values rounded to nine places using rational interval arithmetic.]
]

#pagebreak()
== Prior comparisons and scope
A prior formal counterexample by mattk7 [5] uses $r=2 dot 512^4+2$ and $p=min(1,128/sqrt(n))$. It rules out the proposed universal formula. MathAudit [6] discusses a finite comparison in the proof of Corollary 1.5. Here we determine both one-sided limits, with matching constants for every fixed $k>=2$ in the two independent models.

For context, retaining just one fixed choice of $k-1$ hubs together with a single ordinary page after seeding recovers the ordinary triadic process of Korándi, Peled and Sudakov [1] on $N+1$ vertices. A triangle first needs a trial when it has exactly one missing edge. It can never need a different orientation later, since its other two edges persist. Consequently one independent bit per triangle suffices for this restricted process.

Retaining all $k$ choices instead gives independent triangle probability $1-(1-p)^k$ and independent seed probability $p$. The hypergraph whose vertices are ordinary pairs and whose triples are triangles is $3$-uniform, $(N-2)$-regular and has maximum pair codegree one. Distinct vertices have disjoint links and the order is polynomial in the degree. Morrison and Noel [2, Theorem 1.3] thus give propagation if $k c^2>1/4$, by using fixed constants slightly below $c$ and $k c$. Our proof of Theorem 1 is independent of this comparison.

For page sets with at least two ordinary vertices, independence across spines matters. On four ordinary vertices a cycle of length four permits either diagonal to be justified by the other two vertices together with the same $k-2$ hubs. Sharing a bit across all spines on this vertex set changes the joint law. The random uniform hypergraph formulation of [3] uses unmarked sets and a bipartite initial graph. Our theorem concerns distinguished spines.

One small example isolates the effect of the hubs. Take $k=2$, $N=3$ and $p=1/2$. If exactly two seeds succeed, the missing edge has two possible completions using one hub each. Thus the full propagation probability is $1/8+(3/8)(3/4)=13/32$. In the ordinary-only process the missing edge has too few possible pages, giving probability $1/8$.

= Below the threshold
Fix $0<c<b<c_*$. Write $z=(b F(xi)+xi)/2$, so that $0<b F(xi)<z<xi$, and put $q=c/b$. We prove an $O(n^(-1/2))$ upper bound for the probability of propagation.

== Acyclic records
For each present edge choose one successful rule justifying its first appearance. Premises have strictly smaller appearance times. From a specified root edge trace these rules recursively, merging repeated edges. A record of size $s$ contains $s$ distinct edges and exactly one active trial per edge. A fixed record therefore costs at most $p^s$ in probability, even if the choice of justifications is made after observing the sample. We sum over possible records.

Explore in a deterministic queue order starting with the root. Read a queued edge's rule, append previously undiscovered premises in a fixed order and mark them discovered. Each edge is processed once. A page is *fresh* if its vertex has not been encountered before the step. Count fresh and old pages, with multiplicity, by $f$ and $d$. Every fresh page introduces two new edges. Denote by $H$ the number of other newly discovered edges. Then
$ s=1+2f+H. $

#pagebreak()
#labelit("Lemma 2 (excess)")[
  The old pages satisfy $d<=min(k s,2H^2)$, hence $d<=H sqrt(2k s)$.
]
*Proof.* Order vertices by discovery, with the root endpoints first and ties broken arbitrarily. Each later vertex $v$ has two earlier neighbours at birth. Its final number of earlier neighbours is $2+h_v$ with $sum_v h_v=H$. No excess is assigned to the first two vertices, whose edge is already present. Counting triangles by their last vertex gives the upper bound
$ sum_v binom(2+h_v,2) = f + (3H + sum_v h_v^2)/2 <= f + (3H+H^2)/2. $
Every page in the record determines a different triangle of the record graph. Its spine is the unique edge of greatest appearance time, and the pages for a given spine are distinct. There are $f+d$ such triangles. Subtract $f$ and use $3H<=3H^2$ for integral $H$. Finally there are at most $k s$ pages altogether. Multiply the two bounds on $d$ and take square roots. #qed

== A weighted queue
#labelit("Lemma 3")[
  Fix $R>0$. For all sufficiently large $n$, every specified root and every integer $1<=s<=R log n$, the probability that some size-$s$ record exists for the root is at most $(z/sqrt(n)) q^s$.
]
*Proof.* Put $B=1+sqrt(2 k R)$ and $tau=exp(-sqrt(log n)/(4B))$. At a prefix of an exploration ending at size $s$, give each already seen vertex price $tau$ and every unseen vertex price $z^2/n$. Write $pi(v)$ for the current price. Give a choice $(W,a)$ for the next spine weight
$ b/z product_(v in W) pi(v). $
There are at most $2s$ seen vertices, since each is incident to a discovered edge. Hence $sum_v pi(v)<=z^2+2s tau<=xi^2$ for all sufficiently large $n$, uniformly in the stated range. Indeed $(log n) tau -> 0$. Expanding the $j$th power of the total price counts each product on distinct vertices $j!$ times. Summing over legal choices at the step therefore gives at most
$ b/z sum_(j=0)^k m_j (sum_v pi(v))^j/(j!) <= (b F(xi))/z < 1. $
The sum of the products of step weights over completed paths of length $s$ is at most one, by induction on the prefix tree. We may discard paths that cannot finish at size $s$. A complete path specifies every rule in the record. Its weight is
$ M=(b/z)^s (z^2/n)^f tau^d. $
By Lemma 2, $d<=H B sqrt(log n)$. Thus $tau^d>=n^(-H/4)>=(z/sqrt(n))^H$ for all large $n$. Since $s=1+2f+H$,
$ p^s = z/sqrt(n) q^s (b/z)^s (z^2/n)^f (z/sqrt(n))^H <= z/sqrt(n) q^s M. $
Summing over the paths proves the claim, with no independence assumption between paths. #qed

#pagebreak()
== Intermediate sizes
Let $L=ceil((2 log n)/(log(b/c)))$, so $n^2 q^L<=1$. On a propagating sample choose one global system of justifications. If some record has size at least $L$, choose a smallest such record over all roots. Every immediate premise has a strictly smaller record, by acyclicity. There are at most $2k$ premises and the root record is the union of their records together with its root. Thus its size lies between $L$ and $1+2k(L-1)$, regardless of overlaps.

Take $R$ large enough for Lemma 3 to cover this interval. Summing the geometric bound over those sizes and at most $n^2$ roots gives $n^2 (z/sqrt(n)) q^L/(1-q)$. If no such record exists, a fixed pair must have a record of size less than $L$. Its probability is at most $(z/sqrt(n))/(1-q)$. The sum is $O(n^(-1/2))$, proving the lower half of Theorem 1. #qed

= Above the threshold
Fix $c_*<b<c$. Use a base sample of rate $b/sqrt(n)$, followed by independent samples called layers. For each coordinate, the union of two layers of rates $p_1,p_2$ has success probability $p_1+p_2-p_1 p_2$. Coordinates remain independent. Hence any finite sequence whose rates sum to at most $c/sqrt(n)$ is dominated by the original sample. The process is increasing in its enabled set, by induction on rounds. A fresh layer may use all premises already obtained, even if the actual first opening times in the combined sample are different.

== A supply of common neighbours
#labelit("Lemma 4")[
  Given $L$ and $delta>0$ fixed, a specified pair $u,v$ has at least $L$ common neighbours in the base closure with probability at least $1-delta$ for all sufficiently large $n$, uniformly in the choice of the pair.
]
*Proof.* An edge tree of depth at most $t$ is a seed, or a trial with $j>0$ page vertices and a tree of depth at most $t-1$ on each of its $2j$ premises. At depth zero only the seed is allowed. A wedge for $u,v$ has a new centre $w$ and two arm trees rooted at $u w$ and $v w$. Require all introduced vertices, including $w$, to be distinct and outside the root pair. The support of a trial consists of its spine and ordinary pages. If every trial succeeds the centre is a genuine common neighbour.

Let $X$ count successful wedges with both arm depths at most $t$. A wedge with $f$ free vertices needs $2f$ trials. It starts with two nodes and one centre, and each expansion adds $2j$ nodes and $j$ vertices. Every newly created edge has a fresh endpoint, so no spine recurs. A trial set recovers its wedge uniquely. Among the target edges, only the centre is adjacent to both $u$ and $v$, since no later page is attached to the absent spine $u v$. Then the trial at each arm root specifies its children, and recursion reads off the entire wedge.

#wedge[*Figure 1.* A wedge when $m_1>0$. The dashed pair $u v$ is the pair under study. Four #text(fill:rgb("ad5c27"))[seed edges] and two #text(fill:rgb("145f61"))[one-page trials] on $u w$ and $v w$ certify the centre $w$. The three free vertices $w,x,y$ require six trials.]

#pagebreak()
For fixed $t$ there are finitely many ordered shapes. Order the pages locally and distinguish the two children by their parent endpoint. Each ordered shape has $(N-2)_(underline(f))$ injective labellings, with falling factorial notation. Divide by $j!$ at every node with $j$ pages, since each labelled wedge has exactly that many local orderings. Multiplication by $(b/sqrt(n))^(2f)$ and passage to the limit give
$ bb(E) X = a_t^2 + o(1), quad a_0=b, quad a_(t+1)=b F(a_t). $
Indeed a node contributes $b$, then a choice of size, one of $m_j$ colours and $2j$ subtrees. The two arm factors multiply. As $b>c_*$, $b F(x)>x$ for all $x>=0$, so this increasing sequence cannot have a finite limit.

== Overlaps of successful wedges
*Claim.* A nonempty proper subset of a wedge's trials whose union of supports contains $s$ free vertices has at most $2s-1$ trials.

First consider one edge tree, excluding its two endpoints from $s$. We prove that a subset has at most $2s+1$ trials, with equality only for the full tree. A nonempty subset missing an endpoint from its support has at most $2s-1$. This holds for a seed. At an internal node let $q$ be the number of its page vertices visible in the selected supports. Child free counts sum to $s-q$, since descendants introduce disjoint new labels. For each visible vertex, its two children together contribute at most two beyond twice their free counts. For an invisible vertex, each nonempty child misses an endpoint and incurs a deficit of at least one. Including the root trial adds at most one. Equality requires the root trial, making every page visible, and both children in full at every page.

If a root endpoint is missing, the root trial is absent. For each visible page the child on that endpoint is empty or incurs a deficit, so the two children contribute at most one beyond twice their free counts. This gives $2s-q$ if $q>=1$. Otherwise some nonempty child misses its page endpoint. This completes the induction. In a wedge with visible centre, the two arm bounds add to $2(s-1)+2$, with equality only in the full wedge. If the centre is absent, each nonempty arm incurs a deficit. This proves the claim.

For distinct wedges sharing $s$ free vertices and $ell>0$ trials, the shared trials form a proper subset of at least one wedge. Thus $ell<=2s-1$. For each fixed overlap pattern the expected count of successful pairs with free counts $f_1,f_2$ is at most
$ O(n^(f_1+f_2-s)) (b/sqrt(n))^(2f_1+2f_2-ell) = O(n^(-1/2)). $
There are finitely many patterns. Disjoint trial sets are independent. If their centres agree but $ell=0$, the same estimate with $s>=1$ gives $O(n^(-1))$. Hence $"Var"(X)<=bb(E) X+o(1)$, and the probability of a repeated successful centre is $o(1)$. Choose $t$ so $a_t^2$ exceeds $4 L$ and $16/delta$. For large $n$, $bb(E) X>2 L$. Chebyshev bounds the chance of $X<L$ by $(4+o(1))/(bb(E) X)$. Adding the probability of a repeated centre proves Lemma 4. #qed

#pagebreak()
== Growth from most pairs to a large core
For an error allowance $0<epsilon<=1$, choose $h>0$ with $b+5h<c$ and then a fixed $A$ so large that
$ A>=16, quad A^2>=max(16k,1024 k!), quad 2/A <= min(epsilon,c-b-5h). $
In this subsection use $a$ for a scale taking values $A,2A,4A,...$, distinct from the tree coefficients. A distinct pair is *bad* at scale $a$ if its current number of common neighbours in $U$ is less than $a^2/8$. A core at this scale is a subset $B$ satisfying
$ abs(B) >= (3/4+2/a)n, quad
  max_(x in B) abs({y in B : x y " is bad"})<=n/a. $

*Pruning.* Suppose the starting set has at least $(3/4+3/a)n$ vertices and each of its distinct pairs is bad with probability at most $delta$. Delete every vertex with more than $n/a$ bad partners in this set. A failure to leave a core requires more than $n/a$ deletions, hence at least $(n/a)^2$ bad ordered pairs. Their expected number is at most $n^2 delta$. Thus the failure probability is at most $a^2 delta$. This also holds conditionally on any past history fixing the starting set. With $B=U$, $a=A$ and $delta=epsilon/A^2$, Lemma 4 and pruning produce the initial core except with probability at most $epsilon$.

*Tail bound.* If $X$ is a sum of independent indicators of total mean $mu>=4t$, then $bb(P)(X<t)<=exp(-t)$. Indeed $bb(E) exp(-X)<=exp(-(1-exp(-1))mu)<=exp(-mu/2)$, so Markov's inequality gives the assertion.

*Doubling.* Given a core at $a<sqrt(n)/4$, use a fresh layer of rate $1/(a sqrt(n))$. Every good pair has at least $a^2/8$ common neighbours, say $M$ in total. The number of available size-$k$ trials of one fixed colour is at least
$ binom(M,k) >= (a^2/16)^k/(k!) >= a^4/(256 k!) >= 4a^2. $
Here $M-k>=a^2/16$. Record whether at least one such trial succeeds, even for spines already present. Conditional on the past, records for different spines are independent. Each good pair has success probability at least
$ 1-exp(-4a/sqrt(n)) >= q, quad q=2a/sqrt(n)<1/2, $
since $exp(2q)>=1+2q$ and $(1+2q)(1-q)>=1$.

For $x,y in B$ distinct, at least $abs(B)-2-2n/a>=n/2$ vertices $z in B$ outside the pair have both $x z$ and $y z$ good. The simultaneous successes at these $z$ are independent across $z$ because their spines are all distinct. Each gives a common neighbour. The mean is at least $(n/2) q^2=2a^2$. Applying the tail bound with $t=(2a)^2/8$ bounds the chance that this pair is bad at the new scale by $exp(-t)$.

#pagebreak()
The old core has size at least $(3/4+3/(2a))n$. Pruning for scale $2a$ now costs at most
$ (2a)^2 exp(-(2a)^2/8)<=1/a. $
For example, $exp((2a)^2/24)>=2a$ for $a>=16$, and we may cube this inequality. Double until $a>=sqrt(n)/4$. Summing the conditional bounds for the first failure gives total growth error at most $2/A$. The sum of growth rates is at most $2/(A sqrt(n))$. There is no assumption of independence between different bad-pair events.

== Completing the graph
Reserve five fresh layers, each at rate $h/sqrt(n)$. Put $t=h sqrt(n)/8$. A *high-codegree step* adds every pair with at least $t$ current common neighbours, except on an event of conditional probability at most
$ n^2 exp(-D sqrt(n)), quad D=h (h/16)^2/(k!)>0. $
Indeed each such pair has at least $(h sqrt(n)/16)^k/(k!) >= (h/16)^2 n/(k!)$ available size-$k$ trials for large $n$. Use the probability of no success and a union bound over the spines. The estimate is uniform over the graph at the start of a layer.

+ *First layer.* At the stopping scale every good pair in $B$ has at least $a^2/8>=n/128>=t$ common neighbours for large $n$. Apply a high-codegree step. The same count of good partners as in the doubling argument gives at least $n/2$ common neighbours to every pair in $B$.
+ *Second layer.* A high-codegree step now gives a clique on $B$. Previous additions are retained.
+ *Third layer.* Use the fresh seeds. For each ordered pair $x,y$ with $x!=y$ and $y in B$, at least $n/2$ candidates $z in B without {x,y}$ remain. Each $y z$ is present. Seed trials for $x z$ give at least $4t$ in expectation. The tail bound and a union bound leave at least $t$ common neighbours for all such pairs except with probability $n^2 exp(-t)$.
+ *Fourth layer.* A high-codegree step fills every pair meeting $B$.
+ *Fifth layer.* Every remaining pair can now use all of $B$ as common neighbours. One more high-codegree step finishes the process.

Each of these five conditional errors is at most $epsilon$ for all sufficiently large $n$. To check the budget, sum first over the growth steps and then over the five final layers. We obtain
$ "total rate" <= (b+2/A+5h)/sqrt(n) <= c/sqrt(n), $
$ bb(P)("failure") <= epsilon + 2/A + 5epsilon <= 7epsilon. $
We fixed $b,h,epsilon,A$ and the tree depth before taking $n$ large. Since $epsilon$ can be arbitrarily small, the probability of propagation tends to one. #qed

#pagebreak()
= Quantiles and verification
Let $P_(n)(p)$ be the probability of propagation. It is a polynomial by the finite product law. For $N>=2$ it is zero at $p=0$ and one at $p=1$. Couple two parameters $0<=p<q<=1$ by using the same independent uniform labels for the trials. With $M$ trials, the event that every label lies in $(p,q]$ has probability $(q-p)^M$. On this event only the higher parameter propagates. By monotonicity,
$ P_(n)(q)-P_(n)(p) >= (q-p)^M > 0. $
Thus for every $0<u<1$ the quantile $p_(n)(u)$ exists and is unique. For any fixed $0<b<c_*<d$, the two limits give $b/sqrt(n)<p_(n)(u)<d/sqrt(n)$ eventually. This proves the quantile statement. The same monotonicity gives the sharp threshold for sequences staying a fixed relative distance to either side. A #link(repo + "/blob/main/paper/window.pdf")[companion paper] bounds the window on both sides. Its precise order and the limit at equality remain open here.

== What the formalization checks
The #link(repo)[accompanying Lean 4 project] proves Theorem 1 for $N=n-k$ using explicit finite product sums. The following names are in the #raw("Triadic") namespace.

#block(inset:(x:9pt,y:8pt),fill:rgb("f2f6f5"))[
  #set text(size:10.2pt)
  #pf("Threshold")[#raw("sharp_threshold")] proves both limits for general multiplicities.
  #pf("Rounds")[#raw("book_probability_eq")] matches the experiment with actual hub subsets, and #pf("Stopping")[#raw("completes_at")] verifies the finite round bound.
  #pf("Rounds")[#raw("book_threshold")] and #pf("Comparison")[#raw("book_quantile")] give the corresponding limits. #pf("Median")[#raw("r4_median")] gives the exact median asymptotic. #pf("Comparison")[#raw("critical_order")] compares the three constants.
]
This work was developed with OpenAI Codex. The formal proof of Lemma 4 uses finite forest counts. At fixed depth it bounds the expected number of wedges from below using any base coefficient strictly between $c_*$ and $b$, allowing slack for unused labels. It controls both intersecting certificates and repeated centres by a finite second moment bound. Neither external percolation theorems nor numerical estimates enter the proof of the two limits. The literature discussion and the interpretation of [4] remain mathematical judgments.

#heading(numbering: none)[References]
#block(inset:(left:1.3em))[
#set text(size:10.1pt)
#set par(hanging-indent:1.3em,spacing:0.53em)
[1] D. Korándi, Y. Peled and B. Sudakov. #link("https://doi.org/10.1137/15M1012487")[A random triadic process]. _SIAM Journal on Discrete Mathematics_ 30 (2016), 1–19.

[2] N. Morrison and J. A. Noel. #link("https://arxiv.org/abs/1806.02903")[A sharp threshold for bootstrap percolation in a random hypergraph]. _Electronic Journal of Probability_ 26 (2021).

[3] F. Tian and Y. Yang. #link("https://arxiv.org/abs/2212.02001")[A note on the random triadic process]. arXiv:2212.02001. See the random uniform hypergraph formulation.

[4] F. Tian and Y. Yang. #link("https://arxiv.org/abs/2611.25447v1")[Note on the random triadic process II]. arXiv:2611.25447v1 (2026), §2, Lemma 3.5, Corollary 1.5 and Conjecture 4.1.

[5] mattk7. #link("https://github.com/lefttosolve2/open-math-agents/pull/131396")[Formal counterexample for arXiv:2611.25447]. Left to Solve, proof submission 131396 (2026). See also #link("https://github.com/lefttosolve2/open-math-agents/issues/186673")[review 186673].

[6] MathAudit. #link("https://mathaudit.org/paper/2611.25447")[Audit of Note on the random triadic process II]. Discussion of Corollary 1.5, consulted 29 December 2026.
]
