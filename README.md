<p align="center"><img src="assets/icon.gif" width="512" height="384" alt=""></p>

# percolation-lean

For independent nearest-neighbour site percolation on the infinite square lattice, the Lean proof gives

$$
p_c=\lim_{k\to\infty}\lim_{n\to\infty} M_{k,n}.
$$

Each $M_{k,n}$ is an explicitly enumerable rational number. The proof establishes existence of both limits in this order. The value of this iterated limit remains unevaluated. Published finite-lattice calculations give high-precision estimates of the infinite-lattice threshold. [Mertens, Table 1](https://arxiv.org/abs/2109.12102). [Theorem statements](Solution.lean) · [Model and finite sum](SquareSite/Model.lean)

## The factorial sum

Give each vertex of $\mathbb Z^2$ an independent uniform mark in $[0,1]$. At parameter $p$, a site is open when its mark is at most $p$. Let $\theta(p)$ be the probability that the open cluster of the origin is infinite, and take $p_c=\inf\{p:\theta(p)>0\}$.

Let $B$ be the Manhattan ball of radius $n+1$ around the origin. Enumerate subsets $A\subseteq B$ as possible open-site configurations. Start the search at the origin if it is open. At each step, add all open neighbours of sites already reached. Write $S_n$ for the masks for which step $n+1$ adds no new site. For each ordered tuple $(A_1,\ldots,A_k)\in S_n^k$, set $a=\sum_i|A_i|$ and $b=k|B|-a$. Then

$$
M_{k,n}=\sum_{(A_1,\ldots,A_k)\in S_n^k}\frac{a!\,b!}{(a+b+1)!}.
$$

To see why the formula picks out the threshold, let $D_n(p)$ be the probability that the search has stopped by step $n+1$. The stopped events increase to the event that the origin cluster is finite, so $D_n(p)\to 1-\theta(p)$. Integrating $D_n(p)^k$ term by term gives the factorial sum above. After the inner limit, $(1-\theta(p))^k$ tends to one below $p_c$ and to zero above $p_c$. The value at the single point $p_c$ does not affect the integral. Dominated convergence gives the two limits. For a small exact check, the closed origin and the isolated open origin give $D_0(p)=(1-p)+p(1-p)^4$ and $M_{1,0}=8/15$. [Cluster and cylinder proofs](SquareSite/FiniteClusters.lean) · [Integral and convergence proofs](SquareSite/Moments.lean)

The order of limits has a concrete consequence. For fixed $n$, if the $n+2$ sites on the straight horizontal segment from the origin are all open, the search gains a site at step $n+1$. Thus $D_n(p)\le 1-p^{n+2}$. For every fixed $n$, Lean proves $\lim_{k\to\infty} M_{k,n}=0$. [Order-of-limits proof](SquareSite/OrderOfLimits.lean)

## The attached lower-bound argument

For the supplied thinning rule, Lean verifies that the excess mass in the specified three-child comparison is $-F(q)/708$, where

$$
F(q)=125q^7-250q^6-125q^5-2332q^4+2648q^3+2700q^2-642q-708.
$$

Its root $\alpha$ lies strictly between $0.55921$ and $0.55922$. This comparison has negative excess for every $\alpha<q\le 1$. [Comparison probabilities](SquareSite/ComparisonLaw.lean) · [Root and sign proofs](SquareSite/Comparison.lean)

When two majority slots yield exactly one recorded success, the attachment thins minority connections that use only the restricted child site. Changing their retention probability from $13/24$ to $45/83$ makes all 95 local inequalities strict at $q=279613/500000=0.559226$. Lean checks 20 descendant tests, 7 orientation-change tests, 12 same-orientation tests and 56 increasing-event tests, along with the separate root inequality. The infinite-lattice coupling needed to infer $p_c\ge 0.559226$ from those checks remains to be formalized. [Exact rational tests](SquareSite/LocalTests.lean)

There is also a ceiling on this approach. The attachment keeps every natural connection at its two-open root. At the first expanded child of that root, the largest possible success probability for a specified outgoing majority edge is $(1-q)(1+2q)/(1+q)$. Requiring this edge to dominate a Bernoulli($q$) bit implies $3q^2\le 1$, even if the probabilities for discarding available successes are changed. The ceiling concerns the exploration rule. [Marginal inequality](SquareSite/Comparison.lean)

## Verification

The project pins Lean and Mathlib to v4.36.0. From the project directory on Linux with Bubblewrap and working namespaces, run

```sh
lake exe cache get
lake build
lake env lake comparator
```

The recorded run used a Linux guest with Bubblewrap enabled. Lean's kernel and Nanoda both accepted every target. The Comparator configuration allows only `propext`, `Quot.sound` and `Classical.choice`.

**What to audit.** [Statement.lean](Statement.lean) imports only Mathlib and is the single source of truth for the model: the site-percolation model on ℤ², `theta`, `criticalProbability`, the finite moments and cluster tails, the exit tests and the two-layer comparison model. [Challenge.lean](Challenge.lean) is the Comparator challenge. It imports Statement and states the targets with `sorry`. Branches add new targets here. [Solution.lean](Solution.lean) imports Statement and the proofs in `SquareSite/`, and proves the same names. Comparator checks that every target statement, and every constant it depends on, is identical in Challenge and Solution, and that the proofs use only the permitted axioms. The old model modules (`SquareSite/Model.lean`, `ExitModel`, `ComparisonLaw`, `LocalTests`, `LayerModel`, `TransportModel`) are now one-line re-exports of Statement. Any additional model file that Challenge imports from `SquareSite/` is also part of the trusted statement until it is folded into Statement. [Comparator configuration](comparator.json) · [Verification transcript and axiom audit](verification.txt)

Created in [T3 Code](https://t3.codes).
