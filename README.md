<p align="center"><img src="assets/icon.gif" width="512" height="384" alt=""></p>

# Square-lattice site percolation

**Paper bounds**  $0.55921211176 \le p_c \le 0.63345$. For independent nearest-neighbour site percolation on the infinite square lattice, our new lower bound improves on $0.55855$, the strongest previous rigorous lower bound we found. The upper bound is from the earlier paper. [Our lower-bound note](assets/square_site_percolation_bound.pdf) · [Previous bounds](https://hexagonmath.org/2611.01212v1)

**Lean bounds**  $0.35518486 < p_c < 0.8123108$. The proofs use finite exit tests on the square lattice and its matching lattice. Lean also proves that an explicit series of nonnegative rational terms sums to $p_c$. Its value remains unevaluated.

[Statements.lean](Statements.lean) defines the model using only Mathlib. [Challenge.lean](Challenge.lean) imports only those definitions. [Solution.lean](Solution.lean) imports them and supplies the proofs.

Run `lake exe cache get`, `lake build` and `lake env lake comparator` on Linux with Bubblewrap. Comparator checks the proofs with Lean and Nanoda and permits only `propext`, `Quot.sound` and `Classical.choice`.
