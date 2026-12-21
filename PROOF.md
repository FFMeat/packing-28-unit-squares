# Packing 28 unit squares

## Theorem and structure of the proof

A packing consists of 28 independently translated and rotated closed unit squares with pairwise disjoint interiors in a closed square of side $L$. Edges and vertices may touch. Let $s(28)$ be the least possible $L$. Write $t$ for the unique zero in $(27/100,28/100)$ of

$$
P(t)=t^6+8t^5-13t^4-4t^3+3t^2-4t+1.
$$

Put $c=(1-t^2)/(1+t^2)$, $s=2t/(1+t^2)$ and $\alpha=2\arctan t$.

**Claim.** The minimum is

$$
s(28)=L_{\star}=\frac{3+4c+3s}{c+s},
\qquad
5.8244446166740592969<L_{\star}<5.8244446166740592971.
$$

At the minimum the packing is unique up to symmetries of the container and permutation of the tiles. It is [David Ellsworth's 2025 packing](https://squaremath.org/cases/28.html). Sixteen tiles are parallel to the container, and the other twelve have the common inclination $\alpha$ up to reflection and quarter turns.

There is also a quantitative conclusion. Center the board at the origin. At $L_{\star} \le L\le B=5.82445$, a symmetry and a labeling bring all tiles within $10.14(L-L_{\star})$ of this reference. The error is the maximum of the absolute errors in the two center coordinates and in the angle in radians modulo $\pi/2$.

This is a computer-assisted argument. The finite statements to verify are explicit. The verifier performs integer or rational calculations, including all exclusions. The ordinary mathematical steps explaining why the calculations suffice are given below.

1. Construct the reference and check it algebraically.
2. Place 32 fixed marks so every possible tile on the board of side $B$ contains at least one mark **strictly** inside. Assign a closest mark to each tile. This gives 9,094 cases up to two reflections.
3. Cover every translation and angle in each case by sets that can be pruned exactly. Each node either excludes its entire case, bounds all centers relative to the reference, or splits into two closed children. The finite verification excludes all cases but one and bounds the centers in the remaining case.
4. Starting again with all orientations, pass from that center bound to a common position and angle bound $h\le 1/250$.
5. Combine necessary inequalities from contact points with nonnegative rational multipliers. At side $L_{\star}$ they give $h\le 0.928h$, forcing the exact reference. A smaller concentric container cannot contain it.

## 1. Algebraic reference

Set $u=(c,s)$, $v=(-s,c)$ and $q=(2c-s-1)/2$. With the board centered at the origin place the following seven squares.

- Four are upright, with centers $(i+1/2-L_{\star}/2,j+1/2-L_{\star}/2)$ for $(i,j)=(0,0),(1,0),(2,0),(0,1)$.
- Three have frame $u,v$ and centers $(i+1/2-q)u+(j+1/2-q)v$ for $(i,j)=(-1,0),(-2,0),(-1,1)$.

Include all four quarter-turn images of this group. This fourfold symmetry is used only to describe the reference.

One way to derive the parameters is to write $A=L_{\star}/2-1$. In the drawing a tilted corner meets the upright group, while two corners of the upright group lie on supporting lines of the inclined squares. The suggested equations are

$$
 A=(1+q)c+(2-q)s,\qquad
 Ac+(A-1)s=2+q,\qquad
 As+(A-2)c=1-q .
$$

Adding the last two gives $L_{\star}$, and substitution gives $q$ and then $P(t)=0$ in the first equation. We verify the resulting geometry directly. No contact assumption on an unknown optimizer enters the proof.

For a unit square with frame $e,Je$, where $J(x,y)=(-y,x)$, the half-width in the direction of a vector $n$ is

$$
 S_e(n)=\tfrac12\left(|n\cdot e|+|n\cdot Je|\right).
$$

For centers $x_i,x_j$ and frames $e_i,e_j$, the two interiors are disjoint exactly when some signed edge normal of either square satisfies

$$
 n\cdot(x_i-x_j)\ \ge\ S_{e_i}(n)+S_{e_j}(n). \tag{1}
$$

Indeed the difference of the two centered squares is a convex polygon whose edge directions come from the two squares. Interior overlap is equivalent to the center difference lying in the interior of that polygon. For the latter implication, any interior point of the difference polygon can be dilated a little about zero while staying in the polygon, then represented as a difference and scaled back into the two interiors. The finite list of supporting half-planes gives (1), including equality.

The file [ellsworth.py](ellsworth.py) isolates $t$ by opposite signs and a strictly negative interval bound on $P'$ throughout the isolating interval. Bisection gives a smaller rational interval. Each algebraic sign is certified by interval polynomial evaluation or an identically zero remainder after pseudodivision by $2P$. Multiplying by the nonzero leading coefficient in pseudodivision preserves zero at the root. An undetermined sign stops the check.

With $C=1-t^2$, $S=2t$, $D=1+t^2$, the common position denominator is $2(C+S)D^2>0$. The verifier checks all $28\cdot4=112$ wall inequalities and all $\binom{28}{2}=378$ pairs by (1). There are 20 wall contacts and 52 touching pairs. It also checks the displayed side enclosure and the identity

$$
 L_{\star}^6-24L_{\star}^5+212L_{\star}^4-812L_{\star}^3+1025L_{\star}^2+882L_{\star}-1615=0 .
$$

This proves attainability. The left boundary of the reference board is touched by the very first tile.

## 2. From all placements to 9,094 cases

Embed any smaller board concentrically in the board of side $B$. Place the marks in six rows, numbered from the bottom and from left to right within a row, starting at zero. For a row of length $m$, use abscissas $0.957\cdot(j-(m-1)/2)$ about the board center for $0\le j<m$.

| Height above bottom | Length | Labels |
|---|---:|---|
| $0.933$ | 5 | 0–4 |
| $1.809$ | 6 | 5–10 |
| $2.685$ | 5 | 11–15 |
| $B-2.685$ | 5 | 16–20 |
| $B-1.809$ | 6 | 21–26 |
| $B-0.933$ | 5 | 27–31 |

The staggered rows follow the 27-square method of [wlo2](https://github.com/wlo2/s27-exact-proof), with new spacings. The following covering argument is for this particular board and these marks.

**Covering lemma.** Every unit square on this board has a mark at distance less than $0.4995$ from its center in the infinity norm of its own axes.

*Verification.* A reflection of the board preserves this set of marks. For this single-tile question, use that reflection and a change of frame by quarter turns to reduce the angle to $[0,\pi/4]$. Write $a=\tan(\theta/2)$ and choose a nearest $k/N$ with $N=4096$. It suffices to take the nonnegative integers $k$ satisfying $(2N+2k-1)^2\le 8N^2$. These are 1,698 directions. The angle error is at most $1/N$ since $2\arctan$ has derivative at most two.

In the rational frame use $(C,D,E)=(N^2-k^2,2Nk,N^2+k^2)$, with cosine and sine $C/E,D/E$. The actual wall offset is $(\cos\theta+\sin\theta)/2$, whose derivative has absolute value at most $1/2$. Thus the absolute center coordinates in the board frame are at most

$$
 B/2-\max\lbrace 1/2,(C+D)/(2E)-1/(2N)\rbrace.
$$

[The cover check](rack.py) rounds this half-side outward and transforms the enlarged center domain into the rational frame. In that frame put a closed axis-aligned square of radius $0.4992$ around each mark. The check that their union contains the enlarged domain is a finite sweep. Take a bounding box of the domain. Cut it by all vertical sides of the mark squares. Across the interior of each slab, the active vertical intervals are fixed. Every gap gives an open rectangle. For each nonempty gap check for a weak separation along a signed axis of the enlarged domain. There are two axes and two signs each, giving the four comparisons in `gap`. Separation along any one of them suffices. Use integer coordinates scaled by $10^6 E$ throughout.

This proves coverage away from the finitely many slab and interval boundaries in the interior of the domain. These covered points are dense in the closed domain, and the union of the covering squares is closed. Thus all boundary points are covered as well. Returning to the actual angle multiplies the bound by at most $1+1/N$, using $|\cos z|+|\sin z|\le 1+|z|$. The result follows from $0.4992(1+1/N)<0.4995$.

For every tile choose a nearest mark in its own frame, breaking ties arbitrarily. Call the mark its label. Every chosen mark is strictly inside its tile, so all 28 labels are different. The other four marks are **unassigned**. They may be inside tiles. This distinction matters when imposing nearest-mark conditions.

There are $\binom{32}4=35{,}960$ possible sets of unassigned labels. Horizontal and vertical reflections generate a group of order four preserving the marked board. Apply a symmetry to the entire packing, including its assignment. Lexicographic minimization within each orbit gives 9,094 cases. As a cross-check, one reflection fixes four marks, hence fixes $1+6\cdot14+\binom{14}2=176$ four-element sets. The other reflection and the half-turn each fix $\binom{16}2=120$. Burnside's count is $(35960+176+120+120)/4=9094$. A board rotation by a quarter turn is not used for this reduction.

[The input generator](solver/instances.py) checks that the reference has distinct unique nearest marks by exact algebraic comparisons. Its unassigned labels are $7,12,19,24$, giving case 8958 in the zero-based enumeration. Each reference center coordinate is recorded in millionths with error strictly less than $10^{-6}$, checked by polynomial signs.

## 3. Excluding cases with integer outer bounds

This section gives the invariant of [geometry.cpp](proof/geometry.cpp). It builds on the marker method of [Li for 26 squares](https://github.com/MichaelLLi/packing-26-unit-squares) and [wlo2 for 27](https://github.com/wlo2/s27-exact-proof), the pose enclosures in [Strydom's 19-square proof](https://github.com/migaelstrydom/s19-square-packing/blob/v1.1/PROOF.md), and the support estimate in [de Winter's 20-square proof, §§3–4](https://github.com/JoostdeWinter/square-packing/blob/main/s20_proof/Geometry.md). The programs here are self-contained.

Fix a case. Each assigned mark $m_i$ identifies one tile with center $x_i$. Angles are taken modulo $\pi/2$, using the entire closed interval $[0,\pi/2]$. Every label has one convex polygon $P_{ia}$ per angular interval $I_a$, possibly empty. The polygon may degenerate to a point or segment.

**Invariant.** For each packing satisfying the case assumptions and the branch constraints, every tile $i$ has a pose in at least one $P_{ia}\times I_a$. Each split sends the whole packing into at least one child. The polygons need only be outer bounds. No compatibility between independently chosen points in them is presumed.

### 3.1. Rational rays

For each case the program checks that its integer grid runs strictly increasingly from $0$ to $Q$, with $Q\le8192$. The parameter $k$ corresponds to angle $2\arctan(k/Q)$. The integer ray and its exact length are

$$
 g(k)=(Q^2-k^2,2Qk),\qquad |g(k)|=Q^2+k^2 .
$$

Adjacent grid values $l,r$ define one closed interval. Use the two endpoint rays and all their quarter turns. The last ray of one quadrant may be represented by the first of the next, with a different positive scale.

Consider a vector $n$ in such a cone, with boundary rays $g,g'$. Write $n=\lambda g+\mu g'$ with $\lambda,\mu\ge0$. Projecting onto the angular bisector gives

$$
 |n|\ \ge\ \gamma_a(\lambda |g|+\mu |g'|),
 \qquad \gamma_a=1-\frac{(r-l)^2}{2Q^2}. \tag{2}
$$

Indeed the half-angle of the cone is at most $(r-l)/Q$ and $\cos x\ge1-x^2/2$. The opposite triangle inequality $|n|\le\lambda |g|+\mu |g'|$ will also be used. Two inequalities that fail strictly at both endpoints can therefore be combined whenever their signs and bounds permit it. In particular all equalities in the following alternatives are retained.

### 3.2. Initial polygons and static restrictions

The center unit in the code is $1/U$ with $U=4{,}000{,}000$. The half-board measures $11{,}648{,}900$ and the marker radius $R=0.4995$ measures $1{,}998{,}000$ in these units. We write the inequalities in physical units before rounding.

The distance from an owned mark in board coordinates is at most $\sqrt 2 R<0.71$ per coordinate. Intersect the coordinate box of radius $0.71$ about this mark with the permissible wall bounds. Across an angular interval the minimum of $(\cos\theta+\sin\theta)/2$ is at an endpoint by concavity. Rounding this minimum down gives an outer center box.

For each interval apply the following necessary conditions, expressed as intersections of **unions** of weak half-planes. Each union may be applied separately and repeatedly.

1. **Owned mark.** For every signed tile normal $n$, $n\cdot(m_i-x_i)\le R|n|$. At least one endpoint ray of the corresponding cone must satisfy this inequality. Otherwise the triangle inequality contradicts it at $n$.
2. **Another assigned mark $p$.** This mark is strictly inside its own tile, so it cannot be in the interior of tile $i$. For some signed normal $n$ of $i$, $n\cdot(x_i-p)\ge |n|/2$. By (2), for some endpoint $g$ of one of the four cones we must have $g\cdot(x_i-p)\ge \gamma_a|g|/2$.
3. **An unassigned mark $p$.** Being closest gives, for every signed normal $n$ of tile $i$, a signed normal $d$ of the same tile with $n\cdot(m_i-x_i)\le d\cdot(p-x_i)$. Once the relative quarter turn $d=J^k n$ is fixed, the inequality is linear in $n$. It must hold at one endpoint for that relative turn. The choice $k=0$ may be omitted if $g\cdot(m_i-p)>0$ at **both** endpoints. Otherwise the implementation skips this test. The three remaining choices at two endpoints give the union of half-planes
   $$(g-J^kg)\cdot x_i\ge g\cdot m_i-(J^kg)\cdot p.$$

Skipping any restriction, for example for distant marks, merely weakens the enclosure. It never justifies exclusion.

### 3.3. Enclosing every separating direction

Say that a grid ray is incident to an interval if, modulo a quarter turn, it is one of its endpoints. For a signed grid ray $g$ define a lower half-width $W(a,g)$, rounded **down** in scaled units.

- If incident, take $\gamma_a|g|/2$.
- Otherwise take the smaller of $S_e(g)$ at the two endpoint frames $e$ of $I_a$. Both absolute values in the half-width have fixed signs inside this interval, so their sum is a nonnegative sinusoid and is concave there.

Both formulas are rational at the grid rays. In the second formula an endpoint frame is its integer direction divided by its exact integer length.

**Pair lemma.** Suppose $i,j$ have angles in intervals $a,b$, respectively, and their interiors are disjoint. Some signed grid ray $g$ incident to at least one of $a,b$ satisfies

$$
 g\cdot x_i\ \ge\ g\cdot x_j+W(a,g)+W(b,g). \tag{3}
$$

*Proof.* Use (1) and let the separating normal come from a tile in interval $a$, interchanging the roles of the intervals if needed. Orient the normal so $x_i-x_j$ appears on the left. The support of the normal's owner is exactly $|n|/2$.

If $a=b$, both supports are at least $|n|/2$. By (2) their sum is at least the same nonnegative combination of the two discounted endpoint sums. Failure of (3) at both ends would contradict (1).

If $a\ne b$, the other tile's frame is fixed at its actual angle. Its support as a function of $n$ is linear throughout this cone. Neither signed component changes sign inside it, because a zero would put an axis of the other tile strictly inside interval $a$ modulo a quarter turn. Shared endpoints cause no problem. At each endpoint this support is bounded below by $W(b,g)$, even if that endpoint is also incident to $b$. Use (2) for the owner and linearity for the other tile. Again strict failure at both ends contradicts (1). This proves (3).

### 3.4. Turning the pair lemma into a cut

For each live tile $j$ compute, for each signed ray $g$,

$$
 F_j(g)=\min_{b\colon P_{jb}\ne\varnothing}
 \left(\min_{y\in P_{jb}}g\cdot y+W(b,g)\right).
$$

The inner minimum is attained at a vertex. Let $G_j(g)$ use only intervals $b$ incident to $g$, with an empty minimum treated as $+\infty$. Fix $i,a$. If $g$ is incident to $a$, use $T=F_j(g)$. Otherwise use $T=G_j(g)$, since $j$ must then provide the endpoint in (3). Intersect $P_{ia}$ with the union over all finite alternatives

$$
 g\cdot x_i\ge T+W(a,g).
$$

This is `Cap::update`. For a genuine packing, the interval of $j$ witnessing the invariant is included in the minimum for the ray furnished by (3). Thus a genuine pose of $i$ in its interval survives.

A redundancy test shortens the lists. Suppose consecutive rays $u,v,w$ in increasing angular order span less than $\pi$. Writing $[u,w]$ for the determinant, one has

$$
 v=\frac{[v,w]}{[u,w]}u+\frac{[u,v]}{[u,w]}w .
$$

Both coefficients are positive. If the threshold for $v$ is at least this combination of the outer thresholds, a point strictly failing both outer inequalities strictly fails the middle one. We can discard the middle alternative. The code compares cross products with no division. Rays are pushed in a single increasing turn, so the positive determinant test on $u,w$ selects exactly the required arc.

### 3.5. Integer polygons and rounding

Let $P$ be a convex polygon and $E$ a union of closed half-planes. The update `restrict_to` must contain $P\cap E$. If every vertex fails every alternative then the intersection is empty by linearity. Otherwise include all accepted vertices. For each edge the following rule suffices.

- With two accepted endpoints the whole edge is in their convex hull.
- With two rejected endpoints every alternative fails on the entire edge.
- Suppose $p$ is rejected and $q$ accepted. For a half-plane containing $q$, let $-a<0$ and $b\ge0$ be the signed gaps at $p,q$. The crossing is $(bp+aq)/(a+b)$. Choose the crossing closest to $p$ by maximizing $b/a$ with cross multiplication. The segment from there to $q$ covers all accepted parts of this edge, including a possible point contact.

For each separate half-plane, the intersection polygon has vertices among the accepted old vertices and edge crossings. The rule above therefore suffices for the whole union. It also covers a singleton or segment. For a crossing, compute the true floor of each signed rational coordinate. Include all four corners of the resulting closed lattice cell. The monotone chain hull of these points and the accepted vertices contains the required intersection. If a nonempty cut does not substantially reduce area, the implementation keeps $P$ instead. Either choice is valid. Closing an interval by deleting the polygon requires that every vertex failed all alternatives.

### 3.6. Induction over the search tree

The static conditions establish the invariant. Every individual cut preserves it. Stopping propagation after a fixed number of sweeps, processing selected neighbors, or using a previously valid bound after an outward rounding only omits potential deductions. We never require convergence of the propagation.

A split fixes one tile and an integer projection threshold. Its two children impose $d\cdot x_i\ge m$ and $d\cdot x_i\le m$ respectively. Either sign can include equality. We apply the polygon update separately to the two copies. Projection scores are used solely to choose a split. Every packing at the parent is consistent with at least one of the two children.

A terminal node has one of three meanings.

| Node | Required check |
|---|---|
| Excluded | For some label every angular interval has an empty polygon. |
| Captured | The 28 labels equal the reference labels and all center coordinates lie in the box test below. |
| Inconclusive | No helpful split, an exhausted node budget or a depth limit. |

The box test bounds each coordinate of every vertex of every live polygon relative to the rounded center of its label by $7U/16-4$ in integer units. By convexity and the exact reference rounding check, the true coordinate displacement from the reference is at most $7/16$. Capture is not asserted for any other label set. The code returns `OPEN` to the root if either child is inconclusive. A successful root is `EMPTY` if every leaf is excluded and `LOCAL` if one or more leaves were captured. Here `LOCAL` is a geometric implication, not an existence test.

**Finite check A.** [verify.py](verify.py) generates the entire case list. The first entry in [routes.json](proof/routes.json) takes all cases not explicitly listed elsewhere. The listed sets are checked for disjointness and range. Every route starts from all angles, with a full partition in [grids.json](proof/grids.json). There are no discarded pose ranges in the input. The verifier accepts the full run only after it has read exactly one result for each of the 9,094 case IDs, with 9,093 `EMPTY`, one `LOCAL` at 8958 and no `OPEN`. The finite calculation is the exhaustive search itself. Old results and timing logs never serve as input.

## 4. From a center box to angle bounds

**Finite check B.** We keep the assignment of case 8958. Restart its entire angular cover on a finer grid of 205 intervals with $Q=8192$. Impose the four coordinate inequalities per tile with radius $7U/16+4$ about its rounded center. This includes every witness from check A. The sign of the four-unit correction is reversed because we are enclosing the inputs of the new check.

Run the same deductions for up to 100 sweeps without branching. The reference exists, so loss of an entire label here is a failed verification. The check takes 18 sweeps and leaves 316 nonempty polygons summed over all 28 labels. Including the rounding allowance, the largest absolute coordinate displacement is bounded by $7031/4000000<1/250$.

For an upright reference tile each surviving interval with integer endpoints $l,r$ must satisfy

$$
 500r\le Q\qquad\text{or}\qquad 500(Q-l)\le Q+l .
$$

The first bounds the half-angle tangent by $1/500$. The second bounds the half-angle tangent of the distance to $\pi/2$ by the same number. The generator checks the upright label set against the exact assignment. For other labels it proves $270676/10^6<t<270677/10^6$. Require

$$
 10^6 l\ge Q(270677-2000),\qquad
 10^6 r\le Q(270676+2000).
$$

Thus the entire interval in half-angle tangent is within $1/500$ of $t$. The derivative bound on $2\arctan$ gives the claimed angular bound of $1/250$ radian in both cases. The unknown angles were independent throughout. The match to the particular axes of the reference is a conclusion of this computation.

## 5. Rigidity from finitely many contacts

The contact method follows [Gold14526's description of the linear test](https://github.com/jlevy/squares/issues/1260) and [application to 28 squares](https://github.com/jlevy/squares/issues/1314). The bounds, rows and rational dual certificate below can be checked independently of those computations.

Work first with $L=L_{\star}+\varepsilon$, where $0\le\varepsilon\le B-L_{\star}<54/10^7$. Write $c_i$ for a reference center, $v_i$ for the translation of this center, and $\delta_i$ for the signed change of angle modulo a quarter turn. Use the representative with $|\delta_i|\le 1/250$, as furnished by check B. A reference material vector $u$ at tile $i$ moves to $c_i+v_i+R_{\delta_i}u$, where $R$ denotes rotation. This choice of frame works for every contact on the tile at once. Define

$$
 z=(v_{0x},v_{0y},\delta_0,\ldots,v_{27x},v_{27y},\delta_{27}),
 \qquad h=\lVert z\rVert_\infty\le 1/250 .
$$

### 5.1. Which normals can separate a touching pair?

For a pair $i,j$, take the eight signed edge normals, four from each reference square. In (1) use the difference $c_j-c_i$ and subtract the two supports from the left to form the gap. Use only pairs with one distinct tight unit normal $n$ and gaps at most $-1/10$ on every other direction. The tight normal may occur twice. For each retained pair use common points $p$ taken from the corners of either square and tested for membership in both closed squares.

The centers of two touching squares are at distance at most $\sqrt2$ by their common point. For a normal rotating with its owner the change in the projected difference of centers is bounded by $\sqrt2 h+2\sqrt2 h$. Here $\lVert R_\delta-I\rVert\le|\delta|$ and each translation has length at most $\sqrt2h$. The owner's support stays at $1/2$. The other support as a function of relative angle is $(|\cos x|+|\sin x|)/2$. It is continuous and has absolute derivative at most $1/2$ in each quadrant. Its change is at most $h$ since the relative angle changes by at most $2h$. Consequently a gap initially at most $-1/10$ remains strictly negative, since

$$
 (3\sqrt2+1)h<1/10 .
$$

By (1) the pair must therefore separate on a unit normal $n'$ obtained by rotating a copy of $n$ with its owner. This works whichever copy separates. In particular $\lVert n'-n\rVert\le h$.

### 5.2. Necessary linear rows with quadratic remainders

Put $u_i=p-c_i$ and $u_j=p-c_j$. Both vectors have norm at most $1/\sqrt2$. Let $D_p$ be the image of $p$ on tile $j$ minus its image on tile $i$. Then

$$
 n'\cdot D_p\ge0,\qquad
 |D_p|\le 2\sqrt2h+2h/\sqrt2=3\sqrt2 h .
$$

The first inequality holds for every choice of material points on the two squares by the separating support planes. In particular $n\cdot D_p\ge -3\sqrt2h^2$. Integrating the second derivative of $R_\delta$ twice and using its unit operator norm gives
$\lVert R_\delta-I-\delta J\rVert\le\delta^2/2$. Thus the linear row

$$
 A_pz=n\cdot(v_j-v_i+\delta_jJu_j-\delta_iJu_i)
 \ \ge\ -(3\sqrt2+1/\sqrt2)h^2\ \ge\ -5h^2. \tag{4}
$$

For a reference vertex $p$ touching a wall of outward normal $n$, the image of $p$ may move outward by at most $\varepsilon/2$. Here we use

$$
 A_pz=-n\cdot(v_i+\delta_i Ju_i)
 \ \ge\ -h^2/(2\sqrt2)-\varepsilon/2
 \ \ge\ -(9/25)h^2-\varepsilon/2. \tag{5}
$$

Only necessary inequalities are used. None of the original contacts has been assumed to persist.

### 5.3. A rational certificate for all 84 coordinates

Collect the rows as a matrix $A$. Write $b_p=5$ on pair rows and $9/25$ on wall rows, and $w_p=0$ or $1/2$, respectively. By (4) and (5),

$$
 Az\ge -b h^2-w\varepsilon.
$$

[stress.py](stress.py) generates 40 wall rows and 76 pair rows. It checks all gap, contact and membership hypotheses by the algebraic sign tests of Section 1. For each retained coefficient $A_{pk}$ it checks an integer $a_{pk}$ with $|A_{pk}-a_{pk}/10^{10}|<10^{-10}$. Other coefficients are exactly zero.

For every signed coordinate row $e=\pm e_k$, [stress.json](proof/stress.json) gives a nonnegative row $y$ of multipliers in units of $10^{-7}$. Compute the $\ell^1$ norm of $ya/10^{10}-e$, and add $10^{-10}\sum_p y_p d_p$, where $d_p$ counts the retained coefficients of row $p$. Call this $r_e$. It bounds $\lVert yA-e\rVert_1$ from above. Therefore

$$
 ez\ge -r_e h-(yb)h^2-(yw)\varepsilon.
$$

**Finite check C.** The largest certified $r_e+(yb)/250$ across all 168 signs is exactly $46379802246017537/50000000000000000<0.928$. At $\varepsilon=0$ choose the sign and coordinate with $ez=-h$. It follows that $h\le0.928h$, hence $h=0$.

For the quantitative statement the verifier also checks $r_e<1/10000$, $yb<232$ and $yw<10$ individually. It follows that

$$
 h\le h/10000+232h^2+10\varepsilon .
$$

Given $h\le H_0\le 1/250$, substitute $h^2\le H_0 h$ and divide by $1-1/10000-232H_0>0$. With $\varepsilon\le54/10^7$ the successive valid bounds are $760,66,55$ millionths. One more division with $H_0=55/10^6$ gives $h\le 10.14\varepsilon$. All these comparisons are rational. The linear programming solver used to find candidate multipliers has no role in their verification.

## 6. Conclusion

By Section 1 the reference is feasible. For a packing at $L_{\star}$, embed it concentrically at side $B$ and assign marks as in Section 2. A symmetry from the group generated by the two reflections puts the assignment into the enumerated list. Checks A and B force the assignment and the uniform small-error bound. Section 5 gives $h=0$ at the original side. Thus every minimizer is the displayed packing up to the stated symmetries and relabelings. For $L<L_{\star}$ the same packing would also fit the concentric board of side $L_{\star}$, but the reference touches a wall of that board. No strictly smaller concentric board contains it. This proves the lower bound without having to resolve a numerical gap arbitrarily close to the endpoint.

The same reasoning proves the quantitative statement throughout $[L_{\star},B]$. In particular every feasible packing with $L\le5.82445$ has twelve inclinations within $55/10^6$ radian of $\alpha$ and sixteen within $55/10^6$ radian of zero, where inclination is the distance to the nearest multiple of a quarter turn.

## 7. Reproducing the finite part

Run `python3 -IB verify.py --jobs 2 --ledger results.txt` in a clean directory containing the files of the verifier. Use Python 3.10 or newer, with assertions enabled, and a C++17 compiler with signed 128-bit integers. No network operation, optimizer, previous run log or supplementary packing file is required. The environment variable `CXX` selects the compiler. The option `--sanitize` enables the undefined-behavior sanitizer on supporting compilers. The `--quick` option tests a small sample and cannot establish the theorem.

### Arithmetic audit

Python uses arbitrary-precision integers and rational numbers. Decimal printing and the optional multiplier search never decide a check. The global C++ replay uses only integers including for the splitting scores. The following bounds are for the generated inputs, with assertions enabled.

- $Q\le8192$ and there are at most 256 bins. The length of a ray and each component are at most $2Q^2$, and a difference of rays has components of magnitude at most $4Q^2$. All fit signed 32-bit integers. The wrap at a quarter turn uses a possibly rescaled positive ray. Homogeneity of the half-plane and support estimates permits that rescaling.
- Stored vertex coordinates have magnitude at most $16{,}000{,}000$. This holds initially and the check on each floored crossing leaves room for the additional unit. Coordinate differences fit 32 bits. A ray projection plus a support has magnitude below $2^{54}$, the sentinel for an absent support. Plane thresholds, gaps, sums of two crossing weights and dot and cross products of rays fit signed 64 bits. Summing fewer than 10,000 determinants of vertex pairs for twice an area stays below $2\cdot10^4(16{,}000{,}000)^2<2^{63}$.
- The crossing numerators, products for support rounding, determinant comparisons and comparisons of gap ratios use signed 128-bit arithmetic. In particular a product of two gaps, each of magnitude below $2^{56}$, fits. A split score cross product is bounded by $(6\cdot64{,}000{,}000\cdot256)^2(2\cdot256^2)<2^{91}$. Node counts are limited to $10^6$ per case, sweeps to 200 per node and recursive depth below 80. Diagnostic counters have no role in the geometric tests.
- The Python driver checks input ranges, coverage of the case IDs, subprocess success, output sizes and signs of the verdicts. A missing result, a cutoff, elimination of the reference or a failed bridge prevents a successful full verification.

### Full replay record

The initial complete run on Apple Silicon with Apple Clang 21.0.0, Python 3.12 and two workers took 1,439.1 seconds. There were 118,946 nodes in 9,094 full binary trees, hence 64,020 leaves. Maximum depth was 22. Exactly one leaf was captured, in case 8958. All 64,019 other leaves were excluded. The per-grid counts are below.

| Mesh | Classes | Nodes |
|---|---:|---:|
| coarse | 8,981 | 109,549 |
| focus | 78 | 5,840 |
| medium | 11 | 637 |
| fine | 14 | 1,198 |
| mixed | 6 | 614 |
| extra | 4 | 1,108 |

The SHA-256 of the generated ASCII input (marks, rounded reference centers, and all masks) is `99f933c26304ed2a4907e94973d5c8b890e6ee1e37505b96851efe3fd898a46a`. The sorted LF-delimited ledger has SHA-256 `7fd43569078a07f152be907a41f3d05c9f73e2383b14fb9a302f828b5bfad5de`. Its columns give the ID, verdict, nodes, greatest depth, captured leaves, sweeps, attempted polygon updates, accepted nonempty cuts and deletions. The hashes help identify matching runs. The proof rests on the checked calculations and their inclusion argument.

The exposition and software were developed with OpenAI Codex. The upper-bound design belongs to David Ellsworth. The links above credit the methods that informed this argument. This computer-assisted proof relies on the correctness of the implementations, compilers and hardware. It makes no priority claim.
