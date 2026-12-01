<p align="center"><img src="assets/icon.gif" width="512" height="384" alt=""></p>

# Site percolation threshold bounds on $\mathbb Z^2$

The new bounds for independent nearest-neighbour site percolation on $\mathbb Z^2$ are 

### $0.5606649 \le p_c \le 0.629$


## Progress

**Lean proves $0.3665 \le p_c \le 0.8123108$.**

[Statements.lean](Statements.lean) defines the model using only Mathlib. [Challenge.lean](Challenge.lean) imports only those definitions. [Solution.lean](Solution.lean) imports them and supplies the proofs.

Run on Linux with Bubblewrap. Comparator checks the proofs with Lean and Nanoda and permits only `propext`, `Quot.sound` and `Classical.choice`.
```
lake exe cache get
lake build
lake env lake comparator
``` 
