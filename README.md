# Square-lattice site percolation

The reported bounds for independent nearest-neighbour site percolation on $\mathbb Z^2$ are **$0.5592 \le p_c \le 0.6335$**. The lower endpoint comes from the accompanying algebraic lower-bound note. The upper endpoint rounds the preprint’s $0.63345$ outward. [Lower-bound note](assets/square_site_percolation_bound.pdf) · [Upper-bound preprint](https://hexagonmath.org/2611.01212v1)

**Lean proves $0.35518486 \le p_c \le 1$.** The lower bound comes from an exact finite-domain exit test. The project also proves that an iterated limit of explicit rational factorial sums equals $p_c$. Its value remains unevaluated.

[Statements.lean](Statements.lean) defines the model using only Mathlib. [Challenge.lean](Challenge.lean) imports only those definitions. [Solution.lean](Solution.lean) imports them and supplies the proofs.

Run `lake exe cache get`, `lake build` and `lake env lake comparator` on Linux with Bubblewrap. Comparator checks the proofs with Lean and Nanoda and permits only `propext`, `Quot.sound` and `Classical.choice`.

<p align="center"><img src="assets/icon.gif" width="512" height="384" alt=""></p>
