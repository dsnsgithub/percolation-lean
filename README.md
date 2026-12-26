<p align="center"><img src="assets/icon.gif" width="512" height="384" alt=""></p>

# Site percolation threshold bounds on $\mathbb Z^2$

The new Lean-proven bounds for independent nearest-neighbour site percolation on $\mathbb Z^2$ are 

### $0.5642 \le p_c \le 0.6198$

Proven and formalized with GPT 6.2 Astra and Gemini 4 Neon.

## Auditing the Proof
[Challenge.lean](Challenge.lean) defines the proved bounds for $p_c$, only importing `Statements.lean`. 

[Statements.lean](Statements.lean) defines the square lattice and $p_c$ using only Mathlib. 

[Solution.lean](Solution.lean) imports them and supplies the proofs.

Comparator checks the proofs with Lean and Nanoda and permits only `propext`, `Quot.sound` and `Classical.choice`. 

This guarantees that so long as [Challenge.lean](Challenge.lean)/[Statements.lean](Statements.lean) are defined correctly and `lake comparator` passes, Solution.lean will prove the given statement.

```bash
curl -LO https://github.com/Huya-Heimi/square-lattice-percolation-bounds/releases/download/v4/square-site-v4-witness.zip
sha256sum square-site-v4-witness.zip 
# Expected: 7a737fb9848862e92963a399d389c81d15103be69cc50beac1ac4574041aa6f3

unzip square-site-v4-witness.zip

# create optimized/untrusted Solution.ndjson
python scripts/export-packed.py

sha256sum Solution-8192.ndjson 
# Expected: a7c78ffb570b4a865bbdbf35cd75009c02e189a4cf2cd9ad271fb26aeb0a6a05

lake exe cache get

# verify untrusted Solution.ndjson with Comparator
lake env lake comparator --solution-from-export=Solution-8192.ndjson
```

## History of bounds for $p_c$

The [previous](https://hexagonmath.org/pdf/2611.01212v1) best known bounds as of November 2026, which are not formalized, are [0.55855, 0.63345].

The exact value of $p_c$ is not known; computer simulation places it at
$p_c \approx 0.592746$ ([Jacobsen, 2015](https://arxiv.org/abs/1507.03027)).

| Year | Lower bound | Upper bound | Paper |
|------|-------------|-------------|-------|
| 1960 | $p_c \ge 1/2$ | | [Harris](https://doi.org/10.1017/S0305004100034241) |
| 1985 | $p_c > 0.503478$ | | [Tóth](https://doi.org/10.1007/BF00532582) |
| 1987 | $p_c > 0.522105$ | | [Zuev](https://doi.org/10.1137/1132084) |
| 1989 | $p_c > 0.5416$ | | [Menshikov–Pelikh](https://doi.org/10.1007/BF01158144) |
| 1995 | | $p_c \le 0.679492$ | [Wierman](https://doi.org/10.1017/S0963548300001565) |
| 1996 | $p_c > 0.556$ | | [van den Berg–Ermakov](https://doi.org/10.1002/(SICI)1098-2418(199605)8:3%3C199::AID-RSA4%3E3.0.CO;2-T) |
| 2024 | | $p_c \le 0.666894$ | [Wierman–Oberly](https://doi.org/10.1007/978-3-031-62166-6_9) |
| 2026 | $p_c \ge 0.5567$ | | [Ashton](https://kaust-a-laut.github.io/pdfs/z2-site-lower-bound-0.5567-proof.pdf) |
| Nov 2026 | $p_c \ge 0.556921$ | $p_c \le 0.6463$ | [Niedbala Giraudin](https://hexagonmath.org/2611.00065v1) |
| Nov 2026 | $p_c \ge 0.55855$ | $p_c \le 0.63345$ | [Xu](https://hexagonmath.org/pdf/2611.01212v1) |
| Dec 3, 2026 | $p_c \ge 0.56275$ | $p_c \le 0.6275$ | [`956e451`](https://github.com/dsnsgithub/percolation-lean/tree/956e451e733ea59c45f9434bc0850ed0a99abc1e) (matches [Hexagon 2612.00400v2](https://hexagonmath.org/2612.00400v2)) |
| Dec 4, 2026 | $p_c \ge 0.564$ | $p_c \le 0.6199$ | [`7b16649`](https://github.com/dsnsgithub/percolation-lean/tree/7b16649b9eb8adfebdfea2354330d5dbc68118b0) |
| Dec 5, 2026 | $p_c \ge 0.5642$ | $p_c \le 0.6198$ | [`005d9ac`](https://github.com/dsnsgithub/percolation-lean/tree/005d9acf9d9d4884b7a47f336a50b43b9cf9a946) |

## Research
Current proofs require far more RAM (>=64GB) and CPU to compile/verify than a standard GitHub CI runner can provide.

A verified proof must run full `lake comparator` with stock nanoda and stock Lean kernel.

Future analytical solutions should help reduce the compute requirements.

| Date | Lower bound | Upper bound | Comment |
|------|-------------|-------------|--------|
| Dec 9, 2026 | $p_c \ge 0.5642$ | $p_c \le 0.5999621392$ | my unreleased [breakthrough](https://github.com/dsnsgithub/percolation-lean/blob/a0b94cbd456d49ab94741137be63e05ea588b601/assets/pdf-proofs/research/breakthrough.md) |
| Dec 12, 2026 | $p_c \ge 0.5920103$ | $p_c \le 0.59373695$ | my bounds with GPT 6.3 Astra |
| Dec 13, 2026 | $p_c \ge 0.592234395684$ | $p_c \le 0.593227235021$ | [Xu](https://github.com/Huya-Heimi/square-lattice-percolation-bounds/releases/tag/v4) + my [breakthrough](https://github.com/dsnsgithub/percolation-lean/blob/a0b94cbd456d49ab94741137be63e05ea588b601/assets/pdf-proofs/research/breakthrough.md) |
| Dec 25, 2026 |  | $p_c \le 0.593091302$ | my refinement |
