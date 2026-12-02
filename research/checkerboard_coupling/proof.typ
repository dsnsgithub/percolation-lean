#set document(title: "An algebraic lower bound and endpoint identities for square site percolation")
#set page(paper: "us-letter", margin: (x: 0.88in, top: 0.78in, bottom: 0.73in), numbering: "1")
#set text(size: 10.8pt, lang: "en")
#set par(justify: true, leading: 0.63em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 15pt)
#show math.equation: set block(above: 0.6em, below: 0.6em)
#let bbZ = $bb(Z)$
#let bbE = $bb(E)$
#let bbP = $bb(P)$
#let tab(..cells) = table(stroke: none, inset: (x: 5pt, y: 3pt), ..cells)
#align(center)[#text(size: 20pt, weight: "bold")[An algebraic lower bound and endpoint identities\ for square site percolation]
#v(0.5em)
Research note · 2 December 2026]
#v(0.5em)

For independent nearest-neighbor site percolation on the square lattice $G$, we prove
$ p_c(G) >= q_* > 0.56267205. $
Here $q_* approx 0.5626720542$ is an isolated root of an explicit polynomial of degree eleven. The previous two-layer bound in this repository is $0.561417$ [3]. The gain comes from a shared neighbor of two successful children. It permits a different distribution of connected layers for the child explored second. Seven elementary mass comparisons certify the only two-child coupling.

For the checkerboard interpolation of [1], we prove a configuration-wise open-pivotal inequality on every even-width free rectangle at $p_A=1$. We also bound the gap between the checkerboard and random-diagonal critical curves by a constant times $(1-p_A)^2$ near that endpoint. Exact free-square computations establish the first two inequalities of Conjecture 5.1 in their stated parameter ranges through width ten. The all-size and critical-curve assertions of the conjecture remain open.

= The two-layer comparison
Write $G^star$ for the square lattice with both diagonals added to every face. Russo's matching theorem gives $p_c(G)+p_c(G^star)=1$ [4]. Put $p=1-q$. We will couple an exploration with independent success probability $q$ on $G$ to connected columns of a two-layer graph at density $p$.

Use the two-layer subgraph of [3, 5]. Above each $z in #bbZ^2$ put a lower and an upper site, independently open with probability $p$. Join the sites in a column, join nearest neighbors within each layer, and join an upper site at $z$ to the lower sites at $z+e_1$ and $z+e_2$. The map
$ (x,y,j) mapsto (x-y,x+y+j), quad j in {0,1}, $
with $j=1$ for the upper layer, embeds the graph in $G^star$. Its inverse recovers $j$ by parity. Same-layer steps become diagonals, and all other edges become nearest-neighbor steps.

A step along $+e_i$ has positive sign, and a step along $-e_i$ has negative sign. Relative to a positive incoming step, write $W$ for lower only, $S$ for upper only, and $C$ for both. Interchange upper and lower for a negative incoming step. A retained mark is a nonempty subset of the actual open layers already connected to the root. We order $0,W,S,C$ by inclusion, with $0$ the empty mark.

Call an outgoing step _majority_ if its sign agrees with the incoming step and _minority_ otherwise. The newly reachable mark in a fresh column has one of two laws in its own incoming orientation:
$ mu_+ = (q^2,p q,p q,p^2), quad mu_-=(q,p q,0,p^2) $
in the order $(0,W,S,C)$. Along a majority edge, parent marks $S,C$ give $mu_+$ and $W$ gives $mu_-$. Along a minority edge, $W,C$ give $mu_+$ and $S$ gives $mu_-$. Indeed, an unfavorable parent can enter precisely when the unrestricted layer is open. If both layers are open they are joined. Fresh child columns are independent conditional on the parent mark.

#pagebreak()
= Which child has fewer available neighbors?
Start from the root conditioned to have both layers open. When expanding a successful column, assign *all* as-yet unassigned neighbors, recording a success bit for each. Expand successful columns from a queue. Each nonroot column has at most two majority slots and one minority slot, since its parent is already assigned. Two further geometric facts control the order of the queue.

*Lemma 1.* A minority child has at most one available majority slot at its expansion. If two majority children of one parent succeed, the one expanded second also has at most one available majority slot.

*Proof.* For the first claim let the parent $x$ have been reached from $x-e_i$. Its minority child is $y=x-e_j$ with $j!=i$. The neighbor $y-e_i$ of $y$ was already assigned at or before the expansion of $x-e_i$. The other sign follows by reflection. For the second claim the two children are $x+e_1$ and $x+e_2$, up to reflection. Their common neighbor $x+e_1+e_2$ is a majority neighbor of both. It is assigned by the time the first child finishes its expansion. $square$

Use type $F$ for a success allowed two majority slots, and type $L$ for a success allowed only one. In either type at most one minority slot is available. Let
$ F=(w,s,c), quad L=(v,t,d), quad c=1-w-s, quad d=1-v-t $
be probability vectors on $(W,S,C)$. For a vector $J$ write $nu_J=(p,q J_W,q J_S,q J_C)$ for the law including the failure mark. The desired *public* bits on a batch are independent Bernoulli$(q)$. Conditional on them, the retained marks of the successes are drawn as follows.

- A minority success has type $L$. A sole majority success has type $F$.
- If both majority children succeed, choose their order by a fair coin. Give the first type $F$ and the second type $L$. Conditional on this order their marks are independent.
- Give each successful child of the initial two-open root type $F$.

*Lemma 2 (exploration with retained marks).* Suppose each allowed batch of reachable marks dominates the desired batch in the coordinatewise inclusion order, after averaging over a parent mark of its specified type. Suppose also that $mu_+$ dominates $nu_F$. Then $p_c(G)>=q$.

*Proof.* Conditional on the history of public bits and orders, maintain the invariant that all queued marks are mutually independent with the indicated type laws. The root uses independent single-child couplings. At each later expansion expose fresh child columns and use the coupling kernel given the reachable vector. It can depend solely on that vector, the public state and fresh randomness. The popped mark and fresh columns are independent of the other queued marks given the public history. This gives the required joint target law. When both majority bits succeed, sample the order from its target conditional law given the retained pair; this realizes the same joint distribution as the fair-coin prescription. Revealing bits and order preserves the invariant. Inclusion of marks makes every retained site reachable along actual open sites. Lemma 1 gives the slot bound at every expansion.

At each assignment the conditional bit law is a fresh product law. Equivalently one may expose bits of an i.i.d. field on demand and draw the public order conditionally; induction gives the same public process. Force the comparison root to succeed. A terminated exploration has assigned every neighbor of every recorded success, so an infinite comparison cluster forces infinitely many connected actual columns. The conditioning on the two-open root costs only a factor $p^2>0$. If $q>p_c(G)$ this would give percolation on $G^star$ at $1-q<p_c(G^star)$, contradicting matching. $square$

#pagebreak()
= One minor child and two major children
Define $mu_z=(1-z)mu_-+z mu_+$ for $0<=z<=1$. A single-site domination $mu_z ≽ nu_J$ holds precisely when
$ p^2 >= q J_C, quad p >= q(1-J_S), quad
   p^2+z p q >= q(1-J_W), quad p+z p q >= q. $
These are the four nontrivial increasing sets of the four-mark poset. The finite stochastic domination theorem gives a coupling by inclusion [6].

*Separating the minority child.* Let $u$ be the parent's probability of mark $W$. Condition first on whether the parent is $W$. In this case the minority law is $mu_+$. In the other case it is $mu_z$ with $z=J_C/(1-u)$, where $J$ is the parent type. Couple each of these minority laws to the _same_ $nu_L$. The output is independent of the flag that the parent is $W$. Given this flag the whole majority vector is independent of the minority output, since the majority law is the same for $S$ and $C$. Consequently the minority output can be combined independently with the majority coupling. Omitting an unavailable minority slot only removes this step.

With a single majority slot, the reachable law is $mu_(1-u)$, and it suffices to dominate $nu_F$. With two majority slots the parent has type $F$, and the reachable law is
$ M=w mu_-^(⊗ 2)+(1-w)mu_+^(⊗ 2). $
Let $T$ be the target pair of Section 2. Both laws are invariant under exchanging the children. We can couple unordered pairs first. A uniform simultaneous permutation of any comparable representatives then produces the correct labeled marginals.

We require equal masses for the empty pair and for the set of pairs having no $S$ layer in either child. The latter set consists of $00,0W, W W$. These two equations read
$ w q^2+(1-w)q^4=p^2, $
$ w(1-p^2)^2+(1-w)q^2=p^2+2p q w+q^2 w v. $
Write $Delta_X=M(X)-T(X)$ for an unordered pair $X$, including both orders when distinct. It suffices that the following seven differences be nonnegative:
#align(center)[#tab(columns: (auto, auto), align: (center, left),
[$X$], [$Delta_X$],
[$W W$], [$(p q)^2-q^2 w v$],
[$0 C$], [$2[p^2(w q+(1-w)q^2)-p q c]$],
[$W S$], [$2(1-w)(p q)^2-q^2(w t+s v)$],
[$W C$], [$2p^3 q-q^2(w d+c v)$],
[$S S$], [$(1-w)(p q)^2-q^2 s t$],
[$S C$], [$2(1-w)p^3 q-q^2(s d+c t)$],
[$C C$], [$p^4-q^2 c d$],)]
Indeed the surplus of $W W$ supplies $0 W$. In the class having an $S$ layer the only remaining pair is $0 S$, and every member can be thinned to $0 S$. Equality of the class masses supplies exactly its deficit. This gives the pair coupling directly.

#pagebreak()
= An isolated algebraic lower bound
*Theorem 3.* Let $q_*$ be the root in $I=[0.56267205,0.56267206]$ of
$ P(q) = q^11-5q^10+7q^9+6q^8-28q^7+29q^6
  -3q^5-18q^4+20q^3-8q^2-q+1. $
Then $p_c(G)>=q_*$. In particular $p_c(G)>0.56267205$.

*Proof.* Take $q=q_*$ and $p=1-q$. Set
$ w=(p^2-q^4)/(q^2(1-q^2)), quad
   v=(p-q(1-w))/(p q), quad s=13/50, quad t=6/25. $
The first choice matches the empty pair. The second makes the single-majority $S$-or-$C$ inequality an equality for a type $L$ parent. Substituting the two choices into the right side minus the left side of the second class-mass equation gives
$ P(q)/(q^2 p^3(1+q)^2). $
Thus both pair class masses agree at the root.

For clarity, the numerical sign checks below use rational endpoints throughout. If $l,h$ denote the ends of $I$, direct multiplication gives
$ 2 dot 10^(-9)<P(l)<3 dot 10^(-9), quad
  -3 dot 10^(-9)<P(h)< -2 dot 10^(-9). $
Bounding each derivative monomial by its values at the two endpoints gives $-0.501<P'(q)< -0.500$ for every $q in I$. This isolates the root. Substitution into the positive products and quotients in the parameter formulas gives
$ 0.42067<w<0.42070, quad 0.45250<v<0.45261. $
For example use $( (1-h)^2-h^4 )/(h^2(1-l^2))$ as the lower endpoint for $w$, and interchange $l,h$ for its upper endpoint. Use these bounds for $w$ in the formula for $v$. Both type laws have positive entries.

For a single majority slot use the worst favorable fraction $z=1-v$. The $S$-or-$C$ constraint is exact, and each of the three other margins in the single-site test for $J=F$ exceeds $0.008$. Raising $z$ only helps, including at the root. For a minority slot both $c/(1-w)$ and $d/(1-v)$ exceed $11/20$. At $z=11/20$ all four margins in the single-site test for $J=L$ exceed $0.008$. Finally the same endpoint bounds give the following strict lower estimates for the pair surpluses.
#align(center)[#tab(columns: 8, align: center,
[$X$], [$W W$], [$0 C$], [$W S$], [$W C$], [$S S$], [$S C$], [$C C$],
[$10^5 Delta_X>$], [26], [350], [90], [730], [1520], [490], [545],
)]
For instance $Delta_(W W)>[(1-h)l]^2-h^2(0.42070)(0.45261)>26/10^5$. The other entries use the displayed mass differences in exactly this manner, taking lower endpoints in positive products and upper endpoints in subtracted products. Lemma 2 now applies. $square$

The explicit mass transfers and scalar inequalities constitute the proof. The accompanying file `verify_bound.py` repeats the rational arithmetic. At $l$ it also reconstructs reachable marks from the physical layers in both orientations, checks exact transports for every allowed batch shape, and enumerates all 166 nontrivial increasing events for the labeled majority pair. The resulting lower bound exceeds the lower endpoint of [3] by more than $0.00125505$. Combined with its upper bound this gives $0.56267205<p_c(G)<=0.6272$.

#pagebreak()
= The ceiling of this two-type comparison
*Proposition.* Among comparisons requiring the batch laws of Section 2 for the two types $F,L$, the largest feasible $q$ is exactly $q_*$. This statement allows arbitrary nonnegative entries in the two type laws and arbitrary couplings of the batches.

*Proof.* Suppose $q>q_*$ is feasible and again set $p=1-q$. Write $u=F_W$ and $v'=L_W$. Three increasing events give necessary tests. For a type $F$ parent with two majority children, test whether either child is nonempty, and whether either child carries an $S$ layer. For a type $L$ parent with one majority child, test whether that child carries an $S$ layer. Using complements for the two pair tests gives
$ u q^2+(1-u)q^4 <= p^2, $
$ u(1-p^2)^2+(1-u)q^2 <= p^2+2p q u+q^2 u v', $
$ q(1-u) <= p-v' p q. $
These conditions depend only on $u,v'$. The first forces $p>=q^2$, hence $q<5/8$, and bounds $u$ by $W=(p^2-q^4)/(q^2(1-q^2))$. The third bounds $v'$ by $V(u)=(p-q(1-u))/(p q)$.

Substituting $V(u)$ in place of $v'$ can only increase the right side of the second inequality. Its resulting excess over the left side,
$ B(u)=p^2+2p q u+q^2 u V(u)-u(1-p^2)^2-(1-u)q^2, $
is convex in $u$ with quadratic coefficient $q^2/p>0$. At $u=0$ it is $p^2-q^2<0$. Feasibility at some $u in [0,W]$ therefore requires $B(W)>=0$. The same polynomial identity as in Theorem 3 gives $B(W)=P(q)/(q^2 p^3(1+q)^2)$.

For completeness $P$ is strictly convex on $[9/16,5/8]$. Put $x=q-9/16$. Expansion of $P''(9/16+x)$ in powers of $x$ gives a constant greater than nine. Its only negative coefficients are those of degrees four, six and seven, respectively greater than $-77,-22,-269$. Thus
$ P''(9/16+x)>9-77x^4-22x^6-269x^7>8 quad (0<=x<=1/16). $
Since $P(q_*)=0$ and $P(5/8)=-108637003/8589934592<0$, convexity gives $P(q)<0$ throughout $(q_*,5/8]$. This contradicts the necessary test. $square$

The limitation has a concrete interpretation. The first test measures an empty pair of majority children. The other two measure whether the layer accessible only from a favorable parent is available in at least one child. At $q_*$ all three tests are equalities. Any improvement using this exploration must change at least one of these comparisons, for example by giving children different type laws according to more of their assigned neighborhood.

#pagebreak()
= The checkerboard endpoint on free rectangles
On a rectangle of width $n$ and height $h$ in sites, use density $a$ on even sites $A$ and $b$ on odd sites $B$. Let $R_(n,h)(a,b)$ be the probability of a nearest-neighbor open path from the left side to the right side. A site is pivotal if forcing it open and forcing it closed yield different crossing outcomes. Write $N_A,N_B$ for the numbers of _open_ pivotal sites.

*Theorem 4.* If $n>=2$ is even and all $A$ sites are open, then $N_A<=N_B$ for every configuration of $B$, for all $h>=1$. Consequently
$ partial_a R_(n,h)(1,b) <= b partial_b R_(n,h)(1,b). $
This removes the additive crossing-probability term in the free-square estimate of [2, Corollary 2.4].

*Proof.* On a crossing choose a shortest crossing path. It meets each terminal side only at its endpoint on that side. At a pivotal $A$ site away from the terminal sides, the two path neighbors must be opposite. For a turn, the other corner of the unit square is open and bypasses the site. A third open neighbor would likewise join the two opposite neighbors around the site, using two open corners. These corners lie inside the rectangle whenever the corresponding neighbors exist. Thus exactly two open $B$ neighbors are present, and both are pivotal. Their horizontal coordinates differ by zero or two in absolute value. At a pivotal $A$ on a terminal side every trimmed crossing begins or ends there and uses its unique inward $B$ neighbor. That neighbor is pivotal as well.

List the pivotal $B$ sites in path order, with formal terminals at both ends of the list. Each pivotal $A$ accounts for a different gap between consecutive entries, since its neighboring entries are immediate path neighbors (or a terminal). If there were one more pivotal $A$ than pivotal $B$, every gap would be accounted for. In particular the first pivotal $B$ would have horizontal coordinate $1$ and the last $n-2$, indexing columns from zero. There must be at least one such $B$, since no single site spans two different sides. Consecutive pivotal $B$ coordinates would have the same parity, whereas $1$ and $n-2$ have opposite parity. This excludes the extra gap. On failure both open counts vanish. Finally Russo's formula gives $a partial_a R=#bbE N_A$ and $b partial_b R=#bbE N_B$, with the polynomial derivatives valid up to the endpoint. $square$

*Proposition 5.* For $n=2k>=4$ and fixed $h>=2$, as $c$ decreases to zero,
$ R_(2k,h)(1,c)-R_(2k,h)(sqrt(c),sqrt(c))
  =(k-1)(h-1)c^k+O_(k,h)(c^(k+1/2)). $
In particular a fixed-product endpoint comparison valid for every positive $c$ fails at every such width.

*Proof.* A crossing with all $A$ open uses at least $k$ distinct $B$ sites. Between consecutive $B$ sites it advances by at most two columns, with at most one further column at each end. For exactly $k$ sites the required displacement $2k-1$ falls one short of the maximum $2k$. Either one terminal half-step is absent and all internal steps advance two columns (one mask per row), or both terminal half-steps are present and exactly one internal step advances just one column. This step also changes row by one. Choose its position in $k-1$ ways and its pair of neighboring rows in $h-1$ ways. Parity determines their order, and each mask realizes a crossing. At uniform density $sqrt(c)$ the only minimum crossings use one complete row. Subtract their $h c^k$ contribution from the first count. $square$

#pagebreak()
= A quadratic comparison of the two critical curves
Let $f(a)$ denote the critical density on $B$ for the checkerboard model with density $a$ on $A$. Write $g(a)$ for the critical site density in the model with all ordinary square edges and both diagonals inserted in each face independently with probability $a$ [1]. Here and below restrict $f$ to the region near $a=1$, where its percolating phase exists.

Rotate and rescale $B$ as in [1]. Each $A$ site is now a face gate joining all four corners if open. A diagonal is supported by its own gate. An ordinary side is supported by either of its two incident gates. The additional sides present in the random-diagonal model therefore occur precisely at pairs of closed gates.

*Theorem 6.* For $a$ sufficiently close to one,
$ 0<= f(a)-g(a) <= 49152 (1-a)^2. $
In particular the two left endpoint difference quotients differ by a quantity tending to zero. Existence of either finite left derivative implies existence and equality of the other.

*Proof.* Give each ordinary side an independent Bernoulli$(u)$ coin. Include the side if either gate or its coin is on. Sites have parameter $p$, gates parameter $a$. The endpoints $u=0,1$ recover the two models exactly. Use the event that the origin connects inside a square box to its boundary, with probability $R$. Include all gate variables needed for its boundary edges.

For side $e$ let $D_e$ be the six sites of its two incident faces. Freeze everything except these six sites, the two gates and the coin on $e$. A pivotal coin requires both gates off. If any internal filling makes the coin pivotal, then with both gates on, closing all six sites fails and opening all six succeeds. Indeed the two gates only change connections among these six sites, and activating a gate restores $e$. In a fixed order open the six sites successively with the gates on. At one step a site is pivotal with the other five in prescribed states. Writing $m=min(p,1-p)$ gives, conditional on this exterior,
$ #bbP (e " coin pivotal") <= ((1-a)^2)/(a^2 m^5)
       sum_(v in D_e) #bbP (v " site pivotal"). $
If no filling makes the coin pivotal, the inequality is immediate. Sites just outside the box may be included as unused variables. Summing counts each site at most twelve times, hence $partial_u R <= 12(1-a)^2/(a^2 m^5) partial_p R$.

For $a>=1/2$ and $p in [1/4,3/4]$ the coefficient is at most $K=49152(1-a)^2$. Integration along $(p+K(1-u),u)$ gives $R(p,1)<=R(p+K,0)$ whenever the segment stays in that window. Passing to decreasing one-arm events on growing boxes preserves the comparison of percolation probabilities. The thresholds $g(a)$ lie between $g(1)=1-p_c(G)$ and $g(0)=p_c(G)$ by matching and inclusion. By [3] this interval lies strictly inside the window. Choose $a$ sufficiently close to one and let $p$ decrease to $g(a)$ from above. We get $f(a)<=g(a)+K$. The reverse ordering follows by adding sides and $f(1)=g(1)$. $square$

This estimate controls the passage from single-gate geometry in [2, Theorem 4.1] to infinite-volume difference quotients. It uses finite-event inequalities uniformly in box size. Differentiability at the endpoint and convergence of crossing-derivative ratios are separate questions.

#pagebreak()
= The self-dual slope and the finite hierarchy
*Proposition 7.* For a free square in the random-diagonal model let $R_n^"diag"(p,r)$ be its crossing probability. At $p=1/2$ and every $r in [0,1]$,
$ partial_r R_n^"diag" <= 1/3 partial_p R_n^"diag". $
In particular every finite self-dual Russo slope of [1] is at most $1/3$.

*Proof.* Fix a face and all variables except its gate and four corners. The crossing indicators $h_0<=h_1$ for the two gate states are monotone Boolean functions on four bits. They can differ only on the two masks with exactly two diagonally opposite open corners. Let $d$ count the masks where they differ. The conditional gate influence is $d/16$. For either function its total corner influence is its edge boundary in the four-cube divided by eight. If $d>0$, the empty mask fails and the full mask succeeds. Writing $r_j$ for the number of passing masks of size $j$, the boundary equals $4+2(r_3-r_1)$ by summing $2|U|-4$ over all passing masks $U$ (internal edges cancel).

If $d=2$, all singletons fail and every triple passes, so the boundary is twelve. If $d=1$, two singletons fail and two triples pass. One passing singleton forces at least three passing triples, and two force all four. Thus the boundary is at least eight. In both cases the gate influence is at most one twelfth of the total corner influence, for either gate state and therefore for their mixture. Sum over faces; each site occurs at most four times. $square$

*Proposition 8.* For free squares of widths $n=2,4,6,8,10$, the arithmetic inequality $partial_a R_n<=partial_b R_n$ holds on $0<b<a<=1$. For the same widths $R_n(1,c)<=R_n(sqrt(c),sqrt(c))$ on $1/4<=c<=1$. This covers the entire proposed critical range at each listed width.

*Exact certificate.* With $m=n^2/2$, let $C_(i j)$ count crossing masks with $i$ open even and $j$ open odd sites, and use zero outside the table. Reflection gives $C_(i j)=C_(j i)$. In odds variables $x=a/(1-a), y=b/(1-b)$, multiply $partial_b R_n-partial_a R_n$ by $(1+x)^m(1+y)^m$. The coefficient of $x^i y^j$ is
$ D_(i j) = (j+1)C_(i,j+1)-(i+1)C_(i+1,j)+2(j-i)C_(i j)
  + (j-1-m)C_(i,j-1)-(i-1-m)C_(i-1,j). $
This follows by differentiation of the odds generating polynomial divided by its normalization. The coefficients are antisymmetric. The integer check gives $D_(i j)>=0$ for $i>j$, so pair each monomial with its transpose and use $x>y$. Continuity gives the endpoint.

For the second check put $sqrt(c)=(1+2z)/(2+2z)$, $z>=0$. Multiply the balanced-minus-endpoint difference by $(2+2z)^(2m)$. The resulting polynomial is
$ H(z)=sum_(i,j) C_(i j)(1+2z)^(i+j)
       -sum_j C_(m j)(1+2z)^(2j)(3+4z)^(m-j). $
Every coefficient is nonnegative at the indicated sizes, and $c=1$ follows directly. In particular $1-p_c(G)>=1-0.6272>1/4$ by [3].

#pagebreak()
= Reproducing the finite certificates
#align(center)[#tab(columns: (auto,auto,auto,auto), align: (center,right,right,right),
[*Width*], [*Crossing masks*], [*$D_(i j)>0$, $i>j$*], [*Positive terms in $H$*],
[2],[7],[2],[0],
[4],[22 193],[26],[13],
[6],[18 287 614 751],[130],[31],
[8],[3 888 492 110 032 895 921],[423],[57],
[10],[212 041 997 127 527 144 580 159 558 415],[1 061],[91],
)]
The companion `check_crossings.py` computes $C$ column by column. The frontier records the components of the processed subgraph meeting the last processed site in each row. All sites connected to the wired left side share one label. Closing a site removes its frontier entry. Opening it merges the components above and to its left and uses the wired label in the first column. Once the scan has left the first column, disappearance of the wired label rules out a crossing. At the last column its presence is exactly the crossing event. These rules prove the recurrence by induction on the scanned sites.

Each state stores the integer packing of a bivariate counting polynomial, with $n^2+1$ bits per coefficient. Opening a site shifts the appropriate index; no coefficient exceeds $2^(n^2)$. A separate flood fill on all $2^16$ masks of the free $4 times 4$ square cross-checks the entire bivariate table. Both companion scripts use only Python's standard library. Run them directly from the `research/checkerboard_coupling` directory. The PDF source is `proof.typ` in the same directory.

The threshold improvement in Theorem 3 comes from an infinite exploration. The finite certificates establish only the widths in Proposition 8. For Conjecture 5.1 of [1], passing from the endpoint inequality in Theorem 4 to a whole fixed-product arc, uniformly in width, remains open. The quadratic pivotal lower bound along the critical curve also remains open.

#heading(numbering: none)[References]
[1] D. Seung. _Analytical handles on square site percolation: checkerboard pivotal identities and self-dual interpolations._ Repository preprint, 1 December 2026. Conjecture 5.1 and Theorems 2.1–2.2.

[2] _Purely analytical trigonometric cubic bounds [0.554958, 0.652704] and structural obstructions for checkerboard square site percolation._ Repository preprint, version 4, 1 December 2026. Corollary 2.4 and Theorems 4.1–4.2.

[3] D. Seung. _Two-sided bounds for site percolation on the square lattice._ Repository preprint with lower endpoint $0.561417$ and upper endpoint $0.6272$, 1 December 2026.

[4] L. Russo. On the critical percolation probabilities. _Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete_ *56* (1981), 229–237. #link("https://doi.org/10.1007/BF00535742")[doi:10.1007/BF00535742].

[5] J. van den Berg and A. Ermakov. A new lower bound for the critical probability of site percolation on the square lattice. _Random Structures & Algorithms_ *8* (1996), 199–212. #link("https://ir.cwi.nl/pub/4915/")[CWI repository].

[6] V. Strassen. The existence of probability measures with given marginals. _Annals of Mathematical Statistics_ *36* (1965), 423–439. #link("https://doi.org/10.1214/aoms/1177700153")[doi:10.1214/aoms/1177700153].
