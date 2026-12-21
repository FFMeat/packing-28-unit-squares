# How a finite test implies a real exclusion

A successful test proves a **universal implication about real centers**. A grid partitions orientations into closed intervals. No tile is required to be parallel to a ray or to have an integer center. The [continuous reduction](COVER.md) shows that every real packing supplies the data required in [Discrete](Sq28/Discrete.lean). This note describes the converse use of the test, from a successful evaluation to a constraint on all such data.

## Inputs and output

Scale lengths by $4\,000\,000$. A pose has an orientation bin and a point in $\mathbb R^2$. Each of the 32 marks has an active bit. Only active marks carry a pose. Every active pose satisfies an initial box and several **unions** of closed half-planes. For each ordered pair of active poses $x,y$, some ray $d$ incident to the bin of $x$ or $y$ satisfies

$$d\cdot(x.z-y.z)\ \ge\ w(x.bin,d)+w(y.bin,d).$$

Here $w$ is the lower bound for half-width in that direction. The integer normal $d$ need not have unit length. All comparisons use its actual scale.

[SearchSound](Sq28/SearchSound.lean) proves that a successful first pass implies that any realization has exactly the reference bits and that each center lies within 1,749,996 units of its specified rounded center in each coordinate. A successful run on different bits thus proves emptiness. The proof is one-sided. A failed run gives no conclusion.

[BatchSound](Sq28/BatchSound.lean) proves a second implication. Keep the reference bits, discard the old angle constraints and restart with all 205 bins and radius 1,750,004. Any realization lands within 7,996 units of each rounded center and passes the angle test in its bin. [Targets](Sq28/Global/Targets.lean) bounds the rounding error by 4. Hence $8000/4000000=1/500$ is already enough for both center coordinates. The formal statement uses the weaker $1/250$ so that it can use the same bound on the relative sine.

## The polygon invariant

For each bin an integer cycle encloses all possible centers. Fix a true center $p$. [Cyclic](Sq28/Cyclic.lean) defines the three properties used by the rest of the proof.

1. Every vertex is within the checked magnitude range.
2. For each directed edge $a\to b$, $\det(a-p,b-p)\ge0$.
3. In every direction $f$, some vertex $a$ satisfies $f\cdot(a-p)\ge0$.

The initial box has all three properties. Property 3 implies that no actual center can survive in an empty cycle. It also bounds linear forms on the center by the extrema on the vertices.

[Clip](Sq28/Clip.lean) intersects the cycle with a union of half-planes, keeping an outer approximation. A vertex is retained if it meets at least one alternative. If all vertices fail all alternatives, property 3 applied to the normal of an alternative containing $p$ would give a retained vertex. If every vertex survives, keeping the original cycle is safe even if the union has gaps.

On a mixed edge let $a$ fail and $b$ pass. For each alternative $d\cdot z\ge t$ met at $b$, write $A=t-d\cdot a>0$ and $B=d\cdot b-t\ge0$. Its crossing is

$$q=a+\frac{A}{A+B}(b-a).$$

Choose the largest $B/A$ to place $q$ closest to $a$. Add all four corners of the unit grid cell based at the coordinatewise floor of $q$. They enclose the true crossing even if $B=0$ or one coordinate is integral. Segments from this crossing to $b$ then cover the crossings of all alternatives met at $b$. [Ratios](Sq28/Ratios.lean) verifies the ordering and [Rounding](Sq28/Rounding.lean) verifies the enclosure.

### Why the retained points still give support

[The support proof](Sq28/ClipSound.lean) works without assuming a library convex-hull routine is correct. Take an alternative $d\cdot z\ge t$ containing $p$ and suppose the entire retained point cloud lies strictly below $p$ in direction $f$. Write $D(a)=d\cdot(a-p)$ and $F(a)=f\cdot(a-p)$.

Some original vertex has $D\ge0$. A vertex with $F\ge0$ must have $D<0$, since any vertex with $D\ge0$ would have been retained. Follow the cycle across the two signs of $D$. For a crossing ordered with $D(a)<0\le D(b)$, the preceding ratio comparison and the negative signs on the cloud give

$$(-D(a))F(b)+D(b)F(a)<0.$$

If both endpoints were retained, the same inequality follows immediately. Its left side is $-\det(d,f)\det(a-p,b-p)$. The two orientations of crossing cannot both have the required sign, by property 2. This argument includes a zero endpoint gain and a zero determinant. It proves property 3 for the cloud.

The proposed hull is accepted only after size checks, a strictly oriented triangle, and a test that every cloud point lies to the left of or on each directed edge. [Enclosure](Sq28/Enclosure.lean) transfers this to $p$ and recovers property 3 for the new cycle. Sorting, area estimates and a threshold for useful progress only influence whether the checker attempts this update. A rejected proposal leaves the old region unchanged.

## Propagating a pair constraint

For a fixed source and ray, let $m_b$ be the least projection of a source vertex in bin $b$ plus its lower half-width. Compute $F$ as a lower bound on the minimum of all $m_b$, and $G$ as a lower bound on the minimum over bins incident to the ray. Record whether any incident source bin exists. The initial value of either minimum can only weaken the resulting bound when too small.

For a target bin $a$ incident to the ray, the necessary half-plane is $d\cdot x\ge F+w(a,d)$. Otherwise the source must be incident, so use $G+w(a,d)$ when available. Take a union across rays. [Bounds](Sq28/Bounds.lean), [Lines](Sq28/Lines.lean) and [Barrier](Sq28/Barrier.lean) prove that this union retains every compatible target center.

[Prune](Sq28/Prune.lean) discards a middle alternative with nonzero normal $v$ only when, for consecutive normals $u,v,w$,

$$z=\det(u,w)>0,\qquad x=\det(v,w)\ge0,\qquad y=\det(u,v)\ge0,\qquad
zt_v\ge xt_u+yt_w.$$

Since $zv=xu+yw$, a point that misses the two outer alternatives strictly misses the middle one. At least one of $x,y$ is positive because $v\ne0$. Thus pruning preserves the whole union, including ties.

[StaticSound](Sq28/StaticSound.lean), [TileSound](Sq28/TileSound.lean) and [PropagateSound](Sq28/PropagateSound.lean) preserve a realization across initialization, propagation and early exits. Skipping a distant pair or stopping a sweep early can leave extra centers. Splitting uses both closed half-planes, including their common boundary. [Search](Sq28/Search.lean) requires both child searches to succeed. It fails on an exhausted depth or node budget.

## Exact arithmetic

The pure functions in [Fixed](Sq28/Fixed.lean) use signed 64-bit words. [Arithmetic](Sq28/Arithmetic.lean) validates bounded conversions and basic operations. Conversions are checked by a round trip, including tests of coordinates, ray components, thresholds and widths. Overflow of a proposed heuristic has no logical force.

- [Wide](Sq28/Wide.lean) verifies $ax\ge by+cz$ using signed high words, low words in $[0,2^{30})$, and carries. The sign of the resulting leading word determines the comparison, including equality.
- [Interpolate](Sq28/Interpolate.lean) proves exact floor division of $w\Delta/d$ at the verified ranges. A high-word quotient estimate $q$ makes the residual $w\Delta-qd$ small enough to interpret its low 64 bits as the true signed difference. The individual products can be much larger than a word. The proof accounts for a zero high denominator and negative rounding.
- [Boundary tests](tests/Boundary.lean) include cancellation of large products, negative floors, truncation to a small value, isolated contact, deficient search budgets and a point on the common splitting line.

## Exhaustiveness and trust

[Routes](Sq28/Routes.lean) assigns each input a grid and a search schedule. The 21 bands concatenate definitionally to the complete list of blocks. For each mask the proof splits on its actual selected route. The coarse case follows by membership of a band, and each other route scans the complete list with a filter. The table of 9,094 masks has its own [coverage proof](Sq28/Global/Canonical.lean). Missing an input cannot be justified by a scheduling hint.

[Checklist](Sq28/Checklist.lean) gathers 26 equalities for the cases and one for the finer pass. [Certification](Sq28/Certification.lean) proves their sufficiency. [Results](Sq28/Results.lean) uses exactly the 27 evaluations in the `Replay` modules. [Solution](Sq28/Solution.lean) applies the resulting theorems to the packing problem. See the [verification instructions](README.md) for the compiler trust used by these computations.
