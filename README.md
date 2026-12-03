<p align="center"><img src="assets/icon.gif" width="512" height="384" alt=""></p>

# Site percolation threshold bounds on $\mathbb Z^2$

The new Lean proven bounds for independent nearest-neighbour site percolation on $\mathbb Z^2$ are 

### $0.56267205 \le p_c \le 0.6275$

The [previous](https://hexagonmath.org/2611.01212v1) best known bounds, which aren't formalized, are [0.55855, 0.63345].

## Auditing the Proof
[Challenge.lean](Challenge.lean) defines the proved bounds for $p_c$, only importing `Statements.lean`. 

[Statements.lean](Statements.lean) defines the square lattice and $p_c$ using only Mathlib. 

[Solution.lean](Solution.lean) imports them and supplies the proofs.

Comparator checks the proofs with Lean and Nanoda and permits only `propext`, `Quot.sound` and `Classical.choice`. 

This guarantees that so long as [Challenge.lean](Challenge.lean)/[Statements.lean](Statements.lean) are defined correctly and `lake comparator` passes, Solution.lean will prove the given statement.

Run this on a machine with at least 16GB of memory.
```
lake exe cache get
lake env lake comparator
``` 
