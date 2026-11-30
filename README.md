<p align="center"><img src="assets/icon.gif" width="512" height="384" alt=""></p>

# percolation-lean

A Lean 4 formalization of site percolation on the square lattice.

The best bound formalized so far is

$$0.3551 \le p_c \le 1.$$

The lower bound is proved in Lean ([`SquareSite.radius_two_threshold_bound`](Challenge.lean#L49-L51)). The upper bound is the trivial one for now: no tighter upper bound has been formalized. Papers on the [`docs`](https://github.com/dsnsgithub/percolation-lean/tree/docs/assets) branch claim tighter bounds, but those are not formalized yet.

## What is formalized

Each site of the infinite square lattice is open independently with probability \(p\). The critical probability \(p_c\) is the threshold at which the origin can belong to an infinite open cluster.

The formalization proves that \(p_c\) equals an iterated limit of explicitly enumerable rationals \(M_{k,n}\),

$$p_c = \lim_{k\to\infty}\lim_{n\to\infty} M_{k,n},$$

with the limits taken in that order. The value of this limit is not computed. [Theorem statements](Solution.lean) · [Model](SquareSite/Model.lean)

## Details of the lower bound

The formal theorem is a little sharper than the headline decimal. It produces a unique real \(a\) in \((0.35518486, 0.35518487)\) satisfying \(28a^3-16a^4=1\), and proves \(a \le p_c\). The headline uses \(0.3551\), which is safely below that \(a\).

The proof is a finite exit-cost test on the radius-two ball ([`radius_two_exit_polynomial`](Challenge.lean#L46-L47), [`finite_domain_lower_test`](Challenge.lean#L43-L44)).

## Conditional results and local tests

Nothing in this section is an unconditional bound on \(p_c\).

**Assuming a cluster-tail hypothesis (`hsub`).** If, below \(p_c\), the cluster tail shrinks faster than \(1/n\), then the diagonal moments tend to \(p_c\) ([`diagonal_with_tail_estimate`](Challenge.lean#L39-L41)), \(p_c\) equals the supremum of parameters that pass a finite exit-cost test ([`threshold_from_finite_tests`](Challenge.lean#L56-L58)), and a search over rationals converges to \(p_c\) ([`rational_search_exhaustive`](Challenge.lean#L63-L65)). Every term of that search is already known to be at most \(p_c\), with no extra hypothesis ([`rational_search_bounds`](Challenge.lean#L60-L61)).

**Assuming duality and transfer (`hdual`, `htransfer`).** [`Comparison.exploration_reduction`](Challenge.lean#L98-L101) would give a lower bound from those two hypotheses. Related embedding and comparison lemmas are proved unconditionally, but they do not by themselves bound \(p_c\).

**Local tests, not yet a bound on \(p_c\).** Lean checks a family of finite comparison tests at parameters around \(0.559226\). The infinite-lattice coupling that would turn those checks into \(p_c \ge 0.559226\) is not formalized, so those numbers are not proved bounds on \(p_c\). A separate ceiling on this exploration rule is also formalized; it is not an upper bound on \(p_c\). [Comparison](SquareSite/Comparison.lean) · [Local tests](SquareSite/LocalTests.lean)

## Verification

The project uses Lean and Mathlib v4.36.0. On Linux with Bubblewrap and working namespaces:

```sh
lake exe cache get
lake build
lake env lake comparator
```

[`comparator.json`](comparator.json) lists 24 theorems. [`Challenge.lean`](Challenge.lean) states them with `sorry`; [`Solution.lean`](Solution.lean) proves them. Only the three standard axioms are allowed: `propext`, `Quot.sound`, and `Classical.choice`. Comparator checks this, including with the Nanoda kernel. A recorded run is in [`verification.txt`](verification.txt).

Created in [T3 Code](https://t3.codes).
