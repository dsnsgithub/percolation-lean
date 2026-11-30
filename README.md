<p align="center"><img src="assets/icon.gif" width="512" height="384" alt=""></p>

# percolation-lean

A Lean 4 formalization of independent nearest-neighbour site percolation on the infinite square lattice \(\mathbb Z^2\).

## Formalized bound on \(p_c\)

The best two-sided bound on the critical probability that is *unconditionally* formalized is

$$
\alpha \le p_c \le 1,
$$

where \(\alpha\) is the unique real in the interval

$$
\Bigl(\frac{35518486}{100000000},\;\frac{35518487}{100000000}\Bigr)
= (0.35518486,\; 0.35518487)
$$

satisfying \(28\alpha^3-16\alpha^4=1\). Equivalently,

$$
\frac{35518486}{100000000} < p_c \le 1.
$$

- **Lower bound.** [`SquareSite.radius_two_threshold_bound`](Challenge.lean#L49-L51) proves existence and uniqueness of this \(\alpha\) and the inequality \(\alpha\le p_c\). The exit-cost identity \(28p^3-16p^4\) on the radius-two ball is [`radius_two_exit_polynomial`](Challenge.lean#L46-L47); the general finite-domain criterion used to pass from a cost strictly below \(1\) to \(p\le p_c\) is [`finite_domain_lower_test`](Challenge.lean#L43-L44).
- **Upper bound.** Trivial: [`criticalProbability`](SquareSite/Model.lean) is defined as an element of the unit interval \([0,1]\). **No nontrivial upper bound on \(p_c\) is formalized.**

A monotone sequence of rational lower bounds, each at most \(p_c\), is also formalized ([`rational_search_bounds`](Challenge.lean#L60-L61)), but no concrete term of that sequence is evaluated to a number larger than \(\alpha\).

Separate research branches are exploring tighter bounds; no number that is not proved on `main` is stated here.

## Exact representation

Give each vertex of \(\mathbb Z^2\) an independent uniform mark in \([0,1]\). At parameter \(p\), a site is open when its mark is at most \(p\). Let \(\theta(p)\) be the probability that the open cluster of the origin is infinite, and take \(p_c=\inf\{p:\theta(p)>0\}\) (the infimum in the complete lattice \([0,1]\)).

The formalization proves

$$
p_c=\lim_{k\to\infty}\lim_{n\to\infty} M_{k,n}.
$$

Each \(M_{k,n}\) is an explicitly enumerable rational, and both limits exist in this order ([`threshold_moments_converge`](Challenge.lean#L20-L22), [`threshold_factorial_formula`](Challenge.lean#L24-L25)). The value of the iterated limit is not evaluated. High-precision numerical estimates of \(p_c\) exist in the literature (for example [Mertens, Table 1](https://arxiv.org/abs/2109.12102)) but are not formalized here. [Theorem statements](Solution.lean) · [Model and finite sum](SquareSite/Model.lean)

## The factorial sum

Let \(B\) be the Manhattan ball of radius \(n+1\) around the origin. Enumerate subsets \(A\subseteq B\) as possible open-site configurations. Start the search at the origin if it is open. At each step, add all open neighbours of sites already reached. Write \(S_n\) for the masks for which step \(n+1\) adds no new site. For each ordered tuple \((A_1,\ldots,A_k)\in S_n^k\), set \(a=\sum_i|A_i|\) and \(b=k|B|-a\). Then

$$
M_{k,n}=\sum_{(A_1,\ldots,A_k)\in S_n^k}\frac{a!\,b!}{(a+b+1)!}.
$$

To see why the formula picks out the threshold, let \(D_n(p)\) be the probability that the search has stopped by step \(n+1\). The stopped events increase to the event that the origin cluster is finite, so \(D_n(p)\to 1-\theta(p)\). Integrating \(D_n(p)^k\) term by term gives the factorial sum above. After the inner limit, \((1-\theta(p))^k\) tends to one below \(p_c\) and to zero above \(p_c\). The value at the single point \(p_c\) does not affect the integral. Dominated convergence gives the two limits. For a small exact check, the closed origin and the isolated open origin give \(D_0(p)=(1-p)+p(1-p)^4\) and \(M_{1,0}=8/15\) ([`first_moment_example`](Challenge.lean#L30)). [Cluster and cylinder proofs](SquareSite/FiniteClusters.lean) · [Integral and convergence proofs](SquareSite/Moments.lean)

The order of limits has a concrete consequence. For fixed \(n\), if the \(n+2\) sites on the straight horizontal segment from the origin are all open, the search gains a site at step \(n+1\). Thus \(D_n(p)\le 1-p^{n+2}\). For every fixed \(n\), Lean proves \(\lim_{k\to\infty} M_{k,n}=0\) ([`fixed_depth_moments`](Challenge.lean#L27-L28)). [Order-of-limits proof](SquareSite/OrderOfLimits.lean)

## Conditional results and local tests

The statements in this section are *not* unconditional bounds on \(p_c\). They either assume an unproved hypothesis, or they check a finite comparison that has not been connected to the infinite lattice.

### Results that assume a cluster-tail hypothesis (`hsub`)

Each of the following takes the hypothesis

$$
\texttt{hsub}:\qquad
\forall\, p<p_c,\quad
n\cdot\texttt{clusterTail}(n,p)\xrightarrow[n\to\infty]{}0.
$$

- [`diagonal_with_tail_estimate`](Challenge.lean#L39-L41): the diagonal moments satisfy \(M_{n,n}\to p_c\).
- [`threshold_from_finite_tests`](Challenge.lean#L56-L58): \(p_c\) equals the supremum of those \(p\) for which some ball has exit cost strictly less than \(1\).
- [`rational_search_exhaustive`](Challenge.lean#L63-L65): the rational lower-bound sequence converges to \(p_c\). (That every term is \(\le p_c\) is unconditional, as noted above.)

### Results that assume duality and a transfer hypothesis (`hdual`, `htransfer`)

[`Comparison.exploration_reduction`](Challenge.lean#L98-L101) concludes \(q\le p_c\) from \(q+p=1\), together with

- `hdual`: \(p_c+\texttt{matchingCritical}=1\),
- `htransfer`: \(0<\theta(q)\) implies \(0<\texttt{layerTheta}(p)\).

The supporting comparisons [`matching_graph_embedding`](Challenge.lean#L90-L93) and [`matching_probability_bound`](Challenge.lean#L95-L96) (namely \(\texttt{layerTheta}(p)\le\texttt{matchingTheta}(p)\)) are unconditional, but they do not by themselves bound \(p_c\).

### Kernel-checked local comparisons (not a bound on \(p_c\))

A supplied thinning comparison has excess mass \(-F(q)/708\), where

$$
F(q)=125q^7-250q^6-125q^5-2332q^4+2648q^3+2700q^2-642q-708.
$$

[`Comparison.bottleneck_polynomial`](Challenge.lean#L69) and [`Comparison.bottleneck_root`](Challenge.lean#L71-L72) locate the unique root of \(F\) in \((0.55921,0.55922)\) and prove that the slack is negative on the interval above that root. This is a fact about the comparison polynomial, not a formalized inequality for \(p_c\).

Lean also checks finite local test suites at several rational parameters:

- [`Comparison.revised_local_tests`](Challenge.lean#L78): all local tests pass at \(q=279613/500000=0.559226\) with retention \(45/83\).
- [`Comparison.fixed_rule_window`](Challenge.lean#L80-L82): the tests pass at \(q=55922789/100000000=0.55922789\), and every rational that passes with a retention in \([0,1]\) is strictly less than \(55922790/100000000\).
- [`Comparison.tuned_local_tests`](Challenge.lean#L84-L88) and [`Comparison.tuned_batch_coupling`](Challenge.lean#L103-L110): a tuned rule passes at \(q=5592361/10000000=0.5592361\).

**The infinite-lattice coupling needed to infer a lower bound \(p_c\ge 0.559226\) (or the nearby tuned values) from these checks is not formalized.** Those decimals must not be read as proved bounds on \(p_c\).

There is also a ceiling on this exploration rule. The attachment keeps every natural connection at its two-open root. At the first expanded child of that root, the largest possible success probability for a specified outgoing majority edge is \((1-q)(1+2q)/(1+q)\). Requiring this edge to dominate a Bernoulli(\(q\)) bit implies \(3q^2\le 1\), even if the probabilities for discarding available successes are changed ([`Comparison.edge_ceiling`](Challenge.lean#L74-L76)). The ceiling concerns the exploration rule, not a proved upper bound on \(p_c\).

[Comparison probabilities](SquareSite/ComparisonLaw.lean) · [Root and sign proofs](SquareSite/Comparison.lean) · [Exact rational tests](SquareSite/LocalTests.lean)

## Verification

The project pins Lean and Mathlib to v4.36.0. From the project directory on Linux with Bubblewrap and working namespaces, run

```sh
lake exe cache get
lake build
lake env lake comparator
```

Lean Comparator is configured on the 24 statements listed in [`comparator.json`](comparator.json). The 24 `sorry` placeholders in [`Challenge.lean`](Challenge.lean) are the independent specifications; [`Solution.lean`](Solution.lean) supplies their proofs. The Comparator configuration allows only the three standard axioms `propext`, `Quot.sound` and `Classical.choice`, and checks the full proof dependencies against that list, including with the external Nanoda kernel. A recorded run and a `#print axioms` audit of an earlier subset of the targets are in [`verification.txt`](verification.txt).

Created in [T3 Code](https://t3.codes).
