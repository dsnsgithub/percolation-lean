<p align="center"><img src="assets/icon.gif" width="512" height="384" alt=""></p>

# Square-lattice site percolation

**Paper bounds for independent nearest-neighbour site percolation on the infinite square lattice are $\alpha \le p_c \le 0.63345$.** Our new lower bound $\alpha$ is the unique root in $(0.55921,0.55922)$ of

$$
125x^7-250x^6-125x^5-2332x^4+2648x^3+2700x^2-642x-708=0.
$$

This improves on $0.55855$, the strongest previous rigorous lower bound we found, by more than $0.00066$. The previous paper proves the upper bound $0.63345$. [Our lower-bound note](assets/square_site_percolation_bound.pdf) · [Previous bounds](https://hexagonmath.org/2611.01212v1)

**Lean proves $a \le p_c \le 1-b$.** Here $a,b$ are the unique roots in $(0,1)$ of $28a^3-16a^4=1$ and $32b^2-20b^3+4b^4=1$. In particular, $0.35518486 < p_c < 0.8123108$. These bounds use finite exit tests on the square and matching lattices. The project also proves that an explicit series of nonnegative rational terms sums to $p_c$. Evaluating that sum remains open.

[Statements.lean](Statements.lean) defines the model using only Mathlib. [Challenge.lean](Challenge.lean) imports only those definitions. [Solution.lean](Solution.lean) imports them and supplies the proofs.

Run `lake exe cache get`, `lake build` and `lake env lake comparator` on Linux with Bubblewrap. Comparator checks the proofs with Lean and Nanoda and permits only `propext`, `Quot.sound` and `Classical.choice`.
