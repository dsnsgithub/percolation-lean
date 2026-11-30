# Literature roadmap for site p_c on Z^2 (branch `pc/literature-roadmap`)

Goal of the overall effort: a Lean proof of the exact value of `SquareSite.criticalProbability`.
No closed form is known (numerically p_c ≈ 0.59274605079210, Jacobsen 2015; Mertens–Ziff
finite-size data). No exact value is proved here. This note does three things: it surveys the
rigorous methods and bounds, it recommends routes (giving priority to UPPER bounds, since a
separate Codex effort already has the finite-witness sharpness characterisation and works on
convergent rational lower bounds), and it reports the Lean work done on this branch.

Honesty legend: **(a)** kernel-checked, unconditional; **(b)** proved in Lean but still carrying
hypotheses; **(c)** ideas, literature claims and numerics (not proved here).

## 1. What is kernel-checked on this branch

Comparator (`lake env lake comparator`, Bubblewrap available on the box) accepted all 25
targets with both the nanoda kernel and the Lean kernel; allowed axioms only
`propext, Quot.sound, Classical.choice`. Transcript: `research/literature-roadmap-comparator.txt`.
`#print axioms` on the new results gives `[propext, Classical.choice, Quot.sound]`.

New Challenge target (category a):

```lean
theorem SquareSite.sixteen_site_lower_bound : (733/2000 : ℝ) ≤ (criticalProbability : ℝ)
```

i.e. **p_c ≥ 0.3665**, improving the previous best unconditional bound on main
(`radius_two_threshold_bound`, p_c ≥ 0.35518486). It comes from `finite_exit_criterion`
applied to a 16-site domain (columns x = 0, 1 for |y| ≤ 2 plus (−1,y), (2,y) for |y| ≤ 1),
found by beam search (`research/scripts/domain_search.py`).

Supporting infrastructure (category a, all unconditional, generic in any `CommRing`):

* `SquareSite/Explore.lean`
  * `animalSum d k0 c0 p` – the animal polynomial restricted to animals extending an explored
    state (open set `k0`, closed set `c0`).
  * `exitCost_eq_animalSum : exitCost d p = p * animalSum d {(0,0)} ∅ p`
  * `animalSum_step`, `animalSum_base` – branching identity on one undecided boundary site and
    the terminal case.
  * `explore_eq_animalSum`, `exploreCost_eq_exitCost (h0 : (0,0) ∈ order) :
    exploreCost order p = exitCost order.toFinset p` – a recursive cluster exploration whose
    cost is (#rooted animals) × |d| instead of 2^|d|.
* `SquareSite/ExploreBits.lean` – the same exploration on Nat bitmasks (only
  `testBit/land/lor/2^i`, which both kernels evaluate with GMP):
  * `Bits.exitCost_eq_bexplore (t : Tables order ext adj outs) (h0 : order.head? = some (0,0)) :
    exitCost order.toFinset p = p * bexplore order.length adj outs p order.length 1 0`
  * `Tables` is a decidable certificate (order nodup, adjacency masks, exterior list) checked by
    `decide +kernel`.
* `SquareSite/ExploreBound.lean` – `sixteen_site_exit_bound`, `sixteen_site_threshold_bound`
  (also gives θ(0.3665) = 0).

Kernel cost data (useful for anyone pushing finite tests further): radius-2 diamond
(1057 leaves) ≈ 12 s; 16 sites (7482 leaves) ≈ 40 s; 18 sites (24475 leaves, root ≈ 0.3721)
checked in a scratch file in ≈ 4.5 min but peaked near 12 GB RAM, so it was not committed on
the shared box. The Finset (non-bitmask) version OOMs already at 15 sites. Exit-test roots by
domain size (numerics, category c): 13 → 0.3552, 16 → 0.3665, 18 → 0.3721, ball 3 (25) →
0.3875, 5×5 box → 0.3886. Convergence is slow (≈ +0.003 per added site), so this route alone
will not reach the 0.55–0.56 range: that needs the duality/comparison machinery below.

No nontrivial **upper** bound is formalized on this branch (or on main). Best unconditional
formalized interval on this branch: **0.3665 ≤ p_c ≤ 1**.

## 2. Survey of rigorous bounds (category c unless stated)

Values marked † are taken from the arXiv 2611.01212 preprint and the repo's docs note
(read this session); others are from memory of the literature and should be re-checked
before being quoted.

### Lower bounds
| Bound | Source | Method | Depends on | Lean effort vs. this repo |
|---|---|---|---|---|
| ≈ 0.38–0.39 | exit/Hammersley tests on finite domains (this repo) | E[#exits of origin cluster in D] < 1 | nothing (proved: `finite_exit_criterion`) | done; scaling is computational (bitmask explorer above) |
| 1/μ_SAW ≈ 0.379 | path counting | open self-avoiding paths, μ ≈ 2.638 | SAW counts / transfer-matrix bound on μ | small–medium; no better than exit tests |
| 0.503 | Tóth (1985) | comparison with matching lattice + duality | Russo duality | large (needs duality) |
| 0.5416 | Zuev (1988) | dual/upper bounds for S* | Russo duality | large |
| 0.556 † | van den Berg–Ermakov (1996) | two-layer graph L ⊂ S*, growth-process domination by independent sites | Russo duality, Strassen coupling | large; partly in repo (`matching_graph_embedding`, local tests) |
| 0.5567 † | Ashton (2026) | conditional laws on exploration tree | same | large |
| 0.556921 † | Niedbala Giraudin (2026, 2611.00065) | scalar tree messages | same | large |
| 0.55855 † | 2611.01212 Thm 1 | thinned two-layer exploration, Lemmas 2.2–2.4 | Russo duality, Strassen, infinite coupling | repo has local pieces; coupling is the gap |
| 0.55921 † | repo docs note (`square_site_percolation_bound`) | depth-first variant, degree-7 polynomial root | same | local polynomial done (`bottleneck_root`); coupling + duality missing |
| 0.559226 (local only) | repo `revised_local_tests` / `tuned_local_tests` | 95 kernel-checked local inequalities | coupling + duality (`exploration_reduction` is conditional on `hdual`, `htransfer`) | category (b) on main |

### Upper bounds
| Bound | Source | Method | Depends on | Lean effort |
|---|---|---|---|---|
| ≈ 0.8–0.9 | Peierls contour argument | count closed *-circuits around the origin | planar duality lemma (finite cluster ⇒ surrounding closed *-circuit) | medium–large; topology is the whole difficulty |
| ≈ 0.775 (25 sites, numerics here) | dual finite tests | exit test on S* at q, then p_c(S) ≤ 1−q | Russo duality (hard direction) + exit criterion on S* | see Route U1 |
| 0.679492 | Wierman (1995) | substitution method | stochastic ordering of finite substitution regions + known threshold (triangular/other) | large |
| 0.666894 † | Wierman–Oberly (2024) | substitution | same | large |
| 0.662869 † | Oberly–Wierman (2024 poster) | substitution | same | large |
| 0.6463 † | Niedbala Giraudin (2026) | two substitutions through an intermediate lattice | p_c(triangular site) = 1/2, integer transports | very large |
| 0.63345 † | 2611.01212 Thm 1 | correlated intermediate field on two offset 4×4 tilings; integer transports | p_c(triangular site) = 1/2 (Kesten/Wierman; Grimmett Thm 5.56 cited in docs note), Strassen | very large |

### Exactness / structural results (category c)
* Russo (1981): p_c(S) + p_c(S*) = 1 (also Higuchi, Kesten). Both lower routes above use it;
  every competitive upper bound also uses some exactly-solved planar threshold.
* Sharpness: Menshikov, Aizenman–Barsky; Duminil-Copin–Tassion (2016): p_c = sup{p : ∃ finite
  S ∋ 0, φ_p(S) < 1}. The Codex effort reports having the finite-witness version in Lean.
* Computer-assisted, non-rigorous-but-high-confidence: Riordan–Walters (2007),
  Balister–Bollobás–Walters (2005) – "rigorous confidence intervals" that are statistical,
  not proofs; not acceptable as Lean deliverables.
* Exact value: no closed form; 2611/docs note records that a Hankel-determinant test on the
  series of the percolation probability rules out products of < 15 simple factors. There is no
  known method that could give an exact value; "exact p_c" should be read as the iterated-limit
  formula already on main (`threshold_factorial_formula`) plus ever-tighter certified intervals.

## 3. Recommended routes

### Upper bound (priority)
Every rigorous upper bound needs one planar topological fact. That fact is the real bottleneck,
so the roadmap is:

**U0. Planar duality lemma (do first).** For a finite set A ∋ 0 in Z^2, if the open cluster of
the origin is finite then there is a closed *-connected circuit (8-adjacency) surrounding it;
equivalently the outer vertex boundary of a finite 4-connected set is *-connected.
Formalization options, from most to least tractable:
1. Timár's combinatorial proof ("Boundary-connectivity via graph theory", 2013): boundaries are
   connected in any graph whose cycle space is generated by short cycles. For Z^2 that means
   each cycle is a sum of unit squares, which is pure combinatorics (no Jordan curve).
2. A finite "Hex lemma" for boxes (open left–right crossing XOR closed *-top–bottom crossing),
   proved by Gale's game-of-Hex walk, then glue box crossings.
Effort: several thousand lines but no analysis. The `site-duality` worker may already be on
this; coordinate rather than duplicate.

**U1. Peierls + finite tests on S*.** With U0:
* (i) Peierls: P(closed *-circuit of length n around 0) ≤ n·7^(n−1)·(1−p)^n gives θ(p) > 0
  for p close to 1: the first nontrivial upper bound (roughly 0.85–0.9 after the standard
  refinement). Only counting is needed beyond U0.
* (ii) Better: generalise `Reach`/`exitCost`/`finite_exit_criterion` to an arbitrary finite-range
  neighbourhood and apply them to S*. An S* exit test passing at q, plus exponential decay of
  closed *-paths (iterate the exit test), plus U0, gives θ_S(1−q) > 0, i.e. p_c ≤ 1−q.
  Numerics (category c, `research/scripts/matching_exit.py`): 9 sites → U = 0.8123,
  16 → 0.7947, 25 → 0.7751. The bitmask explorer here works for S* after changing `neighbors`.
  Because Codex has finite-witness sharpness for S, this is the upper-bound mirror and does not
  duplicate it.
* (iii) This also gives the hard half of Russo's formula, which removes `hdual` from
  `exploration_reduction` and unlocks the 0.559 lower bound once the coupling (`htransfer`) is
  formalized.

**U2. Substitution / transport (Wierman → 2611.01212, 0.63345).** Needs U0 and a Lean proof of
p_c(triangular site) = 1/2 (itself a Kesten-type theorem: RSW + duality). The finite transports
are exactly the kind of certificate the repo already checks (`tuned_batch_coupling`), so the
finite part is cheap. The triangular threshold is the expensive part (months).

### Lower bound
The single most promising route is the existing comparison programme: formalize the
infinite-lattice coupling (Lemma 2.4 of 2611.01212: Strassen per batch + reserve-bit
replacement) to discharge `htransfer`, and Russo duality (U0 + U1(iii)) to discharge `hdual`.
That yields 0.5592 ≤ p_c with the local tests already on main. Pure finite exit tests
(this branch, Codex) are unconditional but converge slowly (≈ 0.39 at 25 sites).

## 4. Dead ends and negative findings
* The literal `decide` on `exitCost` (powerset of D) is limited to about 13 sites. The Finset
  exploration still OOMs at 15 sites; only the bitmask version scales, and memory (≈ 12 GB at
  24k leaves) is the binding constraint on the shared box. Domains beyond about 20 sites will
  need a smarter certificate (symmetry reduction, or checking a polynomial upper bound instead
  of exact evaluation).
* Small-domain exit tests on S* give upper bounds no better than about 0.77 for 25 sites, so
  they are only a stepping stone to U2-type bounds.
* SAW counting (1/μ) is dominated by exit tests of comparable cost.

## 5. Next steps
1. U0 boundary-connectivity lemma (Timár route), coordinated with `pc/site-duality`.
2. Generalise `Model`/`ExitCriterion` over the neighbourhood, so the same theorems give
   `matchingCritical` lower bounds; reuse `ExploreBits` for S*.
3. Peierls upper bound as the first formalized U < 1; then the S* exit test plus U0.
4. Optional: symmetry-reduced or polynomial-bound certificates to push the bitmask explorer
   past 20 sites with bounded memory.
