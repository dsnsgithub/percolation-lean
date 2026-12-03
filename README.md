<p align="center"><img src="assets/icon.gif" width="512" height="384" alt=""></p>

# Site percolation threshold bounds on $\mathbb Z^2$

The new Lean-proven bounds for independent nearest-neighbour site percolation on $\mathbb Z^2$ are 

### $0.56267205 \le p_c \le 0.6275$

The [previous](https://hexagonmath.org/2611.01212v1) best known bounds, which are not formalized, are [0.55855, 0.63345].

The exact value of $p_c$ is not known. Numerical work places it at
$p_c \approx 0.592746$ [9], so every rigorous result is an interval
straddling that value. The history below records how those intervals
have narrowed.

## A short history of the bounds for $p_c$

Independent site percolation on $\mathbb Z^2$ was introduced by
Broadbent and Hammersley [1]. A simple early argument gave only
$p_c > 1/3$; Harris's argument, combined with a comparison with bond
percolation, gave the first strong lower bound, $p_c \ge 1/2$, in
1960 [2]. (For comparison, bond percolation on the
square lattice has the exact threshold $1/2$, by Kesten [3].)

Lower bounds improved slowly for the next three decades:
$p_c > 0.503478$ (Tóth, 1985) [4], $p_c > 0.522105$ (Zuev, 1987)
[5], $p_c > 0.5416$ (Menshikov–Pelikh, 1989) [6], and
$p_c > 0.556$ (van den Berg–Ermakov, 1996) [8]. The 1996 bound stood
for thirty years.

Upper bounds followed a different route. Wierman's substitution
method gave $p_c \le 0.679492$ in 1995 [7], which remained the best
rigorous upper bound until 2024. Wierman and Oberly then reduced it
to $0.666894$ [10], and a 2024 poster by Oberly and Wierman reported
$0.662869$ [11]. Thus, at the start of 2026, the best rigorous
interval was still roughly $[0.556, 0.663]$.

The 2026 computer-assisted papers changed the pace. Ashton pushed
the lower bound to $0.5567$ [12]; Niedbala Giraudin obtained
$[0.556921, 0.6463]$ [13]; and Xu obtained $[0.55855, 0.63345]$
[14]. The interval width fell from about $0.11$ to $0.07490$ in a
few months.

The bounds proved here [15] are

$$0.56267205 \le p_c \le 0.6275,$$

which improve both endpoints of Xu's interval and reduce its width
by 13.45% (from $0.07490$ to $0.06482795$); relative to Niedbala
Giraudin's interval, the width reduction is 27.47%.

### Lower-bound milestones

| Year | Lower bound | Reference |
|------|-------------|-----------|
| 1960 | $p_c \ge 1/2$ | Harris [2] |
| 1985 | $p_c > 0.503478$ | Tóth [4] |
| 1987 | $p_c > 0.522105$ | Zuev [5] |
| 1989 | $p_c > 0.5416$ | Menshikov–Pelikh [6] |
| 1996 | $p_c > 0.556$ | van den Berg–Ermakov [8] |
| 2026 | $p_c \ge 0.5567$ | Ashton [12] |
| 2026 | $p_c \ge 0.556921$ | Niedbala Giraudin [13] |
| 2026 | $p_c \ge 0.55855$ | Xu [14] |
| 2026 | $p_c \ge 0.56267205$ | this work [15] |

### Upper-bound milestones

| Year | Upper bound | Reference |
|------|-------------|-----------|
| 1995 | $p_c \le 0.679492$ | Wierman [7] |
| 2024 | $p_c \le 0.666894$ | Wierman–Oberly [10] |
| 2024 | $p_c \le 0.662869$ | Oberly–Wierman poster [11] |
| 2026 | $p_c \le 0.6463$ | Niedbala Giraudin [13] |
| 2026 | $p_c \le 0.63345$ | Xu [14] |
| 2026 | $p_c \le 0.6275$ | this work [15] |

### How the rigorous interval narrowed

| Date | Best rigorous interval | Width |
|------|------------------------|-------|
| 1995 | $[0.5416, 0.679492]$ | $0.137892$ |
| 1996 | $[0.556, 0.679492]$ | $0.123492$ |
| 2024 | $[0.556, 0.662869]$ | $0.106869$ |
| Nov 2026 | $[0.556921, 0.6463]$ | $0.089379$ |
| Nov 2026 | $[0.55855, 0.63345]$ | $0.07490$ |
| Dec 2026 | $[0.56267205, 0.6275]$ | $0.06482795$ |

### Where the improvements came from

Lower bounds come from comparison arguments. Harris's combinatorial
argument gave the first bound near $1/2$; van den Berg and Ermakov
introduced the two-layer comparison behind the 1996 bound; the 2026
papers refine the exploration and thinning rules. The lower bound
here uses a two-type retained-mark breadth-first exploration and
seven exact two-child mass comparisons.

Upper bounds come from Wierman's substitution method: couple the
lattice to a decorated lattice whose threshold is easier to bound,
then iterate the substitution. The 2026 upper bounds use correlated
fields on finite tiles and exact integer transports. The upper bound
here is a six-step chain on $4\times4$ tiles with five intermediate
fields. Both sides here are certified by exact rational arithmetic
and checked end-to-end in Lean 4; the earlier 2026 bounds are
computer-assisted but not formalized.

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

## References

1. S. R. Broadbent and J. M. Hammersley, *Percolation processes I. Crystals and mazes*, Proc. Cambridge Philos. Soc. **53** (1957), 629–641.
2. T. E. Harris, *A lower bound for the critical probability in a certain percolation process*, Proc. Cambridge Philos. Soc. **56** (1960), 13–20.
3. H. Kesten, *The critical probability of bond percolation on the square lattice equals 1/2*, Comm. Math. Phys. **74** (1980), 41–59.
4. B. Tóth, *A lower bound for the critical probability of the square lattice site percolation*, Z. Wahrsch. Verw. Gebiete **69** (1985), 19–22.
5. S. A. Zuev, *Bounds for the percolation threshold for a square lattice*, Theory Probab. Appl. **32** (1987), 551–553.
6. M. V. Menshikov and K. D. Pelikh, *Percolation with several defect types. An estimate of critical probability for a square lattice*, Math. Notes **46** (1989), 778–785.
7. J. C. Wierman, *Substitution method critical probability bounds for the square lattice site percolation model*, Combin. Probab. Comput. **4** (1995), 181–188.
8. J. van den Berg and A. Ermakov, *A new lower bound for the critical probability of site percolation on the square lattice*, Random Structures Algorithms **8** (1996), 199–212.
9. J. L. Jacobsen, *Critical points of Potts and $O(N)$ models from eigenvalue identities in periodic Temperley–Lieb algebras*, arXiv:1507.03027 (2015).
10. J. C. Wierman and S. P. Oberly, *A new upper bound for the site percolation threshold of the square lattice*, in Combinatorics, Graph Theory and Computing, Springer Proc. Math. Stat. **462** (2024), 129–138.
11. S. P. Oberly and J. C. Wierman, *A new upper bound for the site percolation threshold of the square lattice*, Johns Hopkins University Design Day poster, 2024.
12. C. Ashton, *$p_c(\mathbb Z^2) \ge 0.5567$*, computer-assisted proof, October 2026.
13. D. Niedbala Giraudin, *Computer-assisted bounds $0.556921 \le p_c \le 0.6463$ for site percolation on the square lattice*, [Hexagon 2611.00065v1](https://hexagonmath.org/2611.00065v1), November 2026.
14. Su Xu, *Two-sided bounds for site percolation on the square lattice*, [preprint v1, Hexagon 2611.01212v1](https://hexagonmath.org/2611.01212v1), November 27, 2026.
15. D. Seung, *Formally verified bounds $0.56267205 \le p_c \le 0.6275$ for site percolation on the square lattice*, December 3, 2026. [PDF](<assets/pdf-proofs/Square Site Percolation Bounds.pdf>) 
