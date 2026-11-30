# Moment enclosures for p_c: what the factorial sums can and cannot certify

Branch `pc/moment-enclosures`. Module: `SquareSite/Enclosures.lean` (plus the one-definition
module `SquareSite/EnclosureModel.lean`). Numerical scripts: `scripts/moment_numerics*.py`.

Notation: `D_n(p) = stoppedProbability n p`, `T_n(p) = clusterTail n p`, `θ = theta`,
`M_{k,n} = moment k n = ∫ D_n^k`, `L_k = ∫_0^1 (1-θ(p))^k dp`, `Θ = ∫_0^1 θ(p) dp`,
`τ_n = tailMoment n = ∫ T_n` (a new explicit rational factorial sum).

## (a) Kernel-checked, unconditional (Comparator: Lean kernel and nanoda accept; axioms ⊆ {propext, Quot.sound, Classical.choice})

These 12, plus the conditional theorem in (b), are the 13 new Comparator targets (Challenge.lean / Solution.lean / comparator.json). Log: `research/moment-enclosures-comparator.log`.

| Challenge name | Statement |
|---|---|
| `moment_depth_monotone` | `Monotone (fun n ↦ moment k n)` |
| `moment_power_antitone` | `Antitone (fun k ↦ moment k n)` |
| `moment_below_extinction_moment` | `(moment k n : ℝ) ≤ ∫ p, (1 - theta p)^k` |
| `threshold_below_extinction_moment` | `(p_c : ℝ) ≤ ∫ p, (1 - theta p)^k` |
| `extinction_moments_decrease` | `Antitone (fun k ↦ ∫ p, (1 - theta p)^k)` |
| `threshold_inf_sup` | `(p_c : ℝ) = ⨅ k, ⨆ n, (moment k n : ℝ)` |
| `moment_uniform_upper_half` | `0 < ε → ∃ K, ∀ k ≥ K, ∀ n, (moment k n : ℝ) < p_c + ε` |
| `tail_moment_integral` | `(tailMoment n : ℝ) = ∫ p, clusterTail n p` |
| `tail_moment_limit` | `Tendsto (fun n ↦ (tailMoment n : ℝ)) atTop (𝓝 (∫ p, theta p))` |
| `tail_moment_above_density` | `(∫ p, theta p) ≤ tailMoment n` |
| `inner_error_bound` | `∫ (1-θ)^k ≤ moment k n + k * (tailMoment n - ∫ θ)` |
| `tail_certificate_vacuous` | `(U : ℝ) ≤ moment k n + k * ∫ p, (Iio U).indicator (clusterTail n) p` for every `U` |

Consequences, read together:

* `M_{k,n}` is a doubly monotone array (↑ in n, ↓ in k). `L_k = sup_n M_{k,n}` is a decreasing
  sequence of upper bounds for p_c converging to p_c: **p_c = inf_k sup_n M_{k,n}**. The other
  order gives `sup_n inf_k M_{k,n} = 0` (existing `fixed_depth_moments`).
* Explicit two-sided control of the inner gap: `0 ≤ L_k − M_{k,n} ≤ k(τ_n − Θ)` with
  `τ_n ↓ Θ`, so the bound tends to 0 for each fixed k.
* The upper half needs no hypothesis and is uniform in the depth: for every schedule, `limsup M_{k(n),n} ≤ p_c` when `k(n) → ∞`.

## (b) Conditional (kernel-checked, carries a hypothesis)

* `schedule_with_tail_estimate (κ) (hκ : κ → ∞) (htail : ∀ p < p_c, κ(n)·T_n(p) → 0) :
  M_{κ(n),n} → p_c`. This generalizes `diagonal_with_tail_estimate` (κ = id). The hypothesis
  is weaker for slowly growing κ (e.g. κ(n) = ⌊log n⌋ only needs T_n(p) = o(1/log n)).
  Unconditionally T_n(p) → 0 for p < p_c (θ(p) = 0), so some admissible κ exists, but an
  explicit one needs a decay *rate*, i.e. sharpness (Menshikov / Aizenman–Barsky), which is not formalized.

## Why no certified enclosure of p_c comes out of the moments (negative findings)

1. **No order relation between finite M_{k,n} and p_c.** We have `M_{k,n} ≤ L_k` and
   `p_c ≤ L_k`, nothing else. Numerically (below) every computed `M_{k,n}` with `k ≥ 1`, `n ≤ 3`
   is *below* p_c, while `M_{0,n} = 1` is above. So a finite M is not a bound on p_c in either direction.
2. **The explicit inner error needs Θ from below.** `inner_error_bound` turns into a finite
   upper certificate `p_c ≤ L_k ≤ M_{k,n} + k(τ_n − Θ_lo)` only with a rigorous lower bound
   `Θ_lo ≤ Θ = ∫θ`. A positive lower bound on Θ is itself a proof of percolation at some p, i.e.
   an upper bound on p_c from elsewhere (crossing/RSW/finite-size criteria). Circular for this track.
3. **The natural fully finite certificate is provably vacuous.** For `U ≥ p_c`,
   `p_c ≤ M_{k,n} + k∫_0^U T_n` holds, but `tail_certificate_vacuous` proves the right side is
   always `≥ U`, so it can never improve a known upper bound. (Pointwise: `D^k + k(1−D) ≥ 1`.)
4. **Locality obstruction (informal, category (c)).** `M_{k,n}` depends only on the polynomial
   `D_n`, which is determined by the graph inside the ball of radius n+2. A graph equal to Z²
   there but finite outside has the same D_n and p_c = 1; attaching a high-degree tree outside
   gives the same D_n and p_c as small as we like. Hence no inequality between p_c and finitely
   many `M_{k,n}` can be proved from D_n alone: any certificate must use global structure of Z²
   (translation invariance for exit tests on the lower side, planar duality/RSW for the upper side).
5. **Upper bound on θ is the only finite output.** `finite_moment_bounds` rearranges to
   `θ(t) ≤ 1 − ((M_{k,n} − t)/(1−t))^{1/k}`, which is never better than the direct `θ(t) ≤ T_n(t)`
   / `θ(t) ≤ 1 − D_n(t)`. An upper bound on θ does not bound p_c.

## Convergence rates (category (c): heuristics and numerics, nothing here is proved)

* Outer: `L_k − p_c = ∫_{p_c}^1 (1−θ)^k`. Since `θ(p) ≤ p` this is ≥ `(1−p_c)^{k+1}/(k+1)`
  (rigorous on paper, not formalized). With θ(p) ≈ C(p−p_c)^{5/36}, `L_k − p_c ≍ k^{−36/5}`: fast.
* Inner: for p < p_c, `1 − D_n(p)` is the probability that the chemical radius exceeds n, ≈ exp(−n/ξ_chem(p)),
  ξ_chem ~ |p−p_c|^{−ν d_min} ≈ |p−p_c|^{−1.51}. So `L_k − M_{k,n} ≈ (log k / n)^{0.66}`:
  error ε needs n ~ ε^{−1.51}, i.e. thousands of layers for 2–3 digits, against an enumeration whose size grows like exp(c n²).
* Exact enumeration (`scripts/moment_numerics.py`, `research/moment-enclosures-n3.txt`):
  number of stopped explorations 2, 17, 1058, 372337 for n = 0..3.

| n | M_{1,n} | M_{2,n} | M_{4,n} | M_{16,n} | M_{256,n} | D_n(0.5) |
|---|---|---|---|---|---|---|
| 0 | 0.53333 (=8/15) | 0.38297 | 0.26298 | 0.12211 | 0.02842 | 0.5313 |
| 1 | 0.55392 | 0.41494 | 0.30602 | 0.17403 | 0.06378 | 0.5529 |
| 2 | 0.57183 | 0.44274 | 0.34353 | 0.22087 | 0.10286 | 0.5786 |
| 3 | 0.58476 | 0.46294 | 0.37107 | 0.25680 | 0.13758 | 0.6021 |

  `D_n(1/2) → 1` in the limit, yet it is 0.60 at n = 3: the inner limit is far from converged.

## Better-behaved sequences: status

* Monotone from above: `L_k ↓ p_c` (proved) but each L_k is a supremum, not a finite number.
  A finite monotone upper sequence would need lower bounds on θ (see item 2).
* Monotone from below: already `rationalLowerBound` (exit tests); its convergence needs `hsub`.
* Unconditional diagonal: only the upper half (`moment_uniform_upper_half`). The lower half
  is equivalent in strength to a quantitative subcritical tail estimate (`schedule_with_tail_estimate`).

## Next steps

1. Combine with the crossing/finite-size worker: any formal `θ(p) ≥ c > 0` on `[U,1]` gives
   `L_k ≤ U + (1−U)(1−c)^k` (already `finite_moment_bounds`) and `Θ ≥ c(1−U)`, which makes
   `inner_error_bound` a genuine finite upper certificate for `L_k`.
2. Combine with the sharpness worker: an exponential tail `T_n(p) ≤ C e^{−cn}` for p < p_c would
   discharge `htail` for κ = id and every polynomial κ.
3. Formalize `L_k − p_c ≥ (1−p_c)^{k+1}/(k+1)` (needs `θ ≤ T_0 = p`), a rigorous lower rate.

## Box note
`lake comparator` failed initially with `bwrap: Can't create file /run/user`; creating the
empty directory `/run/user` on the box (sudo) fixed it for every worker.

Best unconditional two-sided bound on this branch: unchanged from main, 0.35518486 < a ≤ p_c ≤ 1
(no new numerical bound: this track's main result is that moment data alone cannot certify one).
