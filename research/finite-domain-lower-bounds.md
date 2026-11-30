# Finite-domain lower bounds (branch `pc/finite-domain-lower-bounds`)

Status: **stopped early** at the coordinator's request (another agent owns finite-domain lower
bounds). This note records what exists on the branch so it can be reused.

## (a) Kernel-checked, unconditional (axioms: propext, Classical.choice, Quot.sound)

`SquareSite/ExitEnumeration.lean` (builds with `lake build SquareSite.ExitEnumeration`):

* `animalsWith`, `sum_animalsWith_split`, `animalsWith_leaf`, `insert_rootedAnimal`,
  `singleton_rootedAnimal`: splitting the rooted-animal sum of `exitCost` on one site at a time.
* `explore` (Nat bitmask exploration of the origin cluster: open/closed branch on a frontier
  site; leaf weight `e*m^a*(N-m)^b*N^(n-a-b)`), all bit operations GMP-accelerated in the kernel.
* `explore_correct`, `exitCost_eq_explore`: for every domain satisfying the finite,
  kernel-decidable `DomainData pos T W n` (cell list, packed neighbour table),
  `exitCost (indexedDomain pos n) (m/N) * N^n = explore … (n+1) 1 0 (tblAt T W 0) 1 0`.
* `lower_bound_of_explore`: if that natural number is `< N^n` then
  `exitCost (indexedDomain pos n) (m/N) < 1 ∧ (m/N : ℝ) ≤ criticalProbability`.

`SquareSite/ExitTest.lean` (built; `#print axioms` = [propext, Classical.choice, Quot.sound]):
* `ballTwo_domain : indexedDomain ballTwoPos 13 = ball 2`, `ballTwo_bound` at q = 355/1000.
* `sq4_bound`: 4x4 square (origin at (1,1)) at q = 364/1000, i.e. `0.364 ≤ p_c`.

## (a') Checked by `lake env lean` but not yet built as an olean

`SquareSite/ExitBallThree.lean`: `ballThree_domain : indexedDomain … 25 = ball 3` and
`ballThree_bound : exitCost (ball 3) (31/80) < 1 ∧ 31/80 ≤ p_c` (847,472 rooted animals).
`lake env lean SquareSite/ExitBallThree.lean` finished in 83 s with no errors, but
`lake build SquareSite.ExitBallThree` was OOM-killed (exit 137) on the shared box, so no olean or
`#print axioms` output was recorded and it is not yet wired into Challenge/Solution/comparator.
Comparator/nanoda was not run on these deep `decide +kernel` runs; nanoda may need checking.

**Best bound on this branch:** 0.364 ≤ p_c (built, axioms checked). 31/80 = 0.3875 ≤ p_c is
kernel-accepted via `lake env lean` (pending a full build). Upper bound: none (trivial p_c ≤ 1).

## (b) Draft, NOT compiled

`research/ExitAvoid-draft.lean*`: a non-backtracking strengthening. `thetaAvoid A p` is the
percolation probability with the sites of `A` closed. Claimed inequality
`thetaAvoid A p ≤ exitCostAvoid d A p * max_{b ~ 0} thetaAvoid {b} p` (for `p < 1`, `0 ∈ d`, `d ∩ A = ∅`),
and `avoid_criterion`: if for each neighbour b of the origin some domain d ∌ b has
`exitCostAvoid d {b} p < 1`, then p ≤ p_c. The compile was interrupted, so this is unchecked.

## (c) Numerics (C enumerator, not proofs)

Root of exitCost = 1:
| domain | animals | root |
|---|---|---|
| ball 1 | 16 | 0.30455 |
| ball 2 | 1,057 | 0.355185 |
| ball 3 | 847,472 | 0.387516 |
| ball 4 | 9,706,756,801 | 0.410550 |
| 4x5 rect, origin (1,2) | 81,982 | 0.37556 |
| 5x6 rect, origin (2,2) | 30,067,369 | 0.39513 |

A local shape search found balls to be about optimal per animal count. Non-backtracking test (draft criterion):
ball 2 minus the removed neighbour: 0.3880 (281 animals); ball 3 shifted: 0.41408 (221,169 animals).
That beats the ordinary ball 4 at about 1/40,000 of the work. Convergence toward 0.5927 is
very slow for every DCT-type single-domain test.

Kernel cost: about 70 µs per animal in the real module, so about 10^7 animals is practical.

## Reusable for upper bounds

The verified bitmask-exploration pattern carries over to any finite cluster/crossing event.
The pattern is: a semantic split lemma on one site, plus a leaf lemma, plus the bitmask invariant
`ExploreInv`, plus a `Nat`-valued tree sum compared with `N^n`.
A crossing or dual-circuit certificate would need the same split lemma plus a different leaf
predicate, for example "a left–right open crossing exists". The polynomial evaluation at `m/N` and
the `DomainData` decidability checks can be reused unchanged.
