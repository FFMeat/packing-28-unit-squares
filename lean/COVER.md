# From a real tile to distinct labels in Lean

Theorem `Sq28.Global.label_all` in [Assignment](Sq28/Global/Assignment.lean) assigns every tile in a packing of side at most 5.82445 to a distinct, individually nearest mark among the 32 marks in [Rack](Sq28/Global/Rack.lean). The tile orientations are unrestricted. Assignments remain valid if some tiles are removed. No claim about the feasibility of any label pattern follows from this alone.

## Proof route

- [Direction](Sq28/Global/Direction.lean) parametrizes a first-quadrant unit vector by the tangent of its half angle. For parameters x and y the squared Euclidean chord length is exactly 4(x − y)² / ((1 + x²)(1 + y²)). Changing the coordinate frame across a chord of length at most δ can inflate the maximum norm by at most a factor of 1 + δ.
- [Sweep](Sq28/Global/Sweep.lean) checks a union of closed boxes in a rational coordinate frame. Its invariant is about **all real points** inside a bounding strip and the four board inequalities. In one column every surviving point above the lower frontier either lies in the current box or remains above the next frontier. A signed inequality must exclude every gap. The proofs of the column and sweep allow arbitrary processing orders.
- [Rack](Sq28/Global/Rack.lean) and [Blocks](Sq28/Global/Blocks.lean) give the exact integer bounds and cover all t from zero through one using 465 closed intervals [l/2048, z/2048]. Each midpoint uses denominator 4096. The maximum chord is bounded by (z − l)/2048. The endpoint choices only guide the computation. Lean checks every interval, its boundaries and all joins by kernel reduction.
- [Framing](Sq28/Global/Framing.lean) transfers the wall bound and the center of an actual square into that coordinate frame. The integer rounding comparisons are explicitly checked.
- [Return](Sq28/Global/Return.lean) transports the box hit back to the actual frame. [Assignment](Sq28/Global/Assignment.lean) handles the four choices of axis, picks an arbitrary nearest mark and proves injectivity using disjoint **open** interiors. The maximum coordinate error in units of 1/4000000 is 1998000, strictly less than the half-side 2000000.

## Verification

From this directory, run `python3 -IB check.py --kernel` with the shared toolchain as in [the Lean guide](README.md). A fresh build must report only the standard axioms for `Sq28.Global.label_all`. No generated table is assumed on trust. [Negative controls](tests/Cover.lean) deliberately drop one corner mark and one last angular cell. The checker runs the controls in fresh processes after the general proofs.

The proof of geometric exclusion uses the radius and the nearest-mark property. These statements are independent of the choice of angular intervals for the cover.

## From 28 assigned labels to a canonical placement

Work on the complement, four omitted labels in increasing order. For each of the 35,960 possibilities [AllMasks](Sq28/Global/AllMasks.lean) gives an address in the case list and one of the four transformations that preserve the marker set. Identity, vertical-axis reflection, half turn and horizontal-axis reflection suffice. The table is checked against the original cardinalities and actual entries with `decide +kernel`. The ordering of the input cases, their uniqueness and any Python code are unnecessary as assumptions. The argument requires coverage only.

1. [Census](Sq28/Global/Census.lean) proves that an accepted address is a member of the table. Each 16-bit slot contains four times an index plus a transformation number. The code checks the complete mask at that address. Two nested ranges quantify the last two labels of each tuple. Adjacent slices cover the second label. The first label has only 29 possibilities.
2. [Canonical](Sq28/Global/Canonical.lean) orders the four labels outside the range of an injection. This gives the correct active flags after the transformation. [Mirror](Sq28/Global/Mirror.lean) proves that these permutations act on the actual geometric markers and preserve the packing, its side length and the ordering of distances.
3. [Configuration](Sq28/Global/Configuration.lean) first mirrors, then chooses an equivalent first-quadrant axis, and finally reindexes by labels. Only active entries of the resulting function are constrained.

Run `python3 -IB tests/make_census.py` to compare the [regenerated hints](tests/make_census.py) with the checked file. [Negative controls](tests/Canonical.lean) check a mismatched entry, a bad block address, a wrong reflection and a missing list of addresses.

## Interpolation within an angle bin

[Blend](Sq28/Global/Blend.lean) gives a purely rational identity for the coefficients of a unit direction with parameter x in the cone between parameters l and r. For 0 ≤ l ≤ x ≤ r and l < r, their sum is

$$1 + \frac{2(x-l)(r-x)}{(1+lr)(1+x^2)}.$$

It lies between 1 and 1 + (r − l)²/2. Multiplication by 1 − (r − l)²/2 bounds the sum above by 1. In particular, no computation of a trigonometric function or square root is needed, including at either endpoint.

## Proof of the real semantics

[Angles](Sq28/Global/Angles.lean) verifies the six main grids and the refinement grid, including first and last cuts, strict increase and exact coverage of [0,1]. [Spin](Sq28/Global/Spin.lean) and [Rays](Sq28/Global/Rays.lean) connect integer rays to unit vectors. At a quadrant boundary the ray length may change. Only the normalized direction and positive length are used.

- [Support](Sq28/Global/Support.lean) proves linearity of the support function on a cone with no axis in its open interior. [Width](Sq28/Global/Width.lean) proves that the integer half-width never exceeds the true support and supplies the stronger incident bound. The proofs include shared endpoints.
- [Pairs](Sq28/Global/Pairs.lean) starts with the full separating-axis theorem for two tiles. A nonnegative linear combination transfers separation to an endpoint of the owner's angle interval. If both tiles belong to the same interval the discount applies to both. Otherwise the other support is linear across the cone. The order of the center difference is checked for either owner.
- [Initial](Sq28/Global/Initial.lean) proves the wall and coordinate inequalities. [Owned](Sq28/Global/Owned.lean) gives the plane disjunctions for the marked tile and its active neighbors. [Nearest](Sq28/Global/Nearest.lean) verifies the rule for every other mark, using a strict test on both endpoints before omitting the relative rotation by zero. Ties are allowed.
- [Realize](Sq28/Global/Realize.lean) assembles the full semantics at any validated grid, even for a subset of the selected markers. Labels may be inactive. The real position and bin of each active tile are retained.

## Return from the finite results

[Capture](Sq28/Global/Capture.lean) uses the two explicit hypotheses. The main outcome forces exactly the reference flags and a center radius of 1749996. The refinement starts at 1750004 with fresh bins. It yields radius 7996 and a per-bin angle test. All radii are scaled by 4000000.

[Targets](Sq28/Global/Targets.lean) checks an injective list of 28 active labels in sector order. The sign filter on the *exact* linear forms bounds each coordinate's rounding error by 4, so each actual center is within 8000 scaled units of its algebraic reference in either coordinate. This is 1/500, which is inside the common 1/250 tolerance used by the local theorem.

[Rotation](Sq28/Global/Rotation.lean) bounds the sine of the signed relative angle by 1/250 and the cosine below by zero. An upright tile in the last bin uses its clockwise quarter turn. The tilted case uses the chord bound at the isolated algebraic parameter. [Reduction](Sq28/Global/Reduction.lean) changes to these equivalent axes and recovers a matched packing on the **same** board.

The resulting theorem is

```lean
Sq28.Global.global_of_results
  (allCases : ∀ m ∈ Sq28.Discrete.canonicalMasks, Sq28.Discrete.Result m)
  (refinePass : Sq28.Discrete.BridgeResult) : Sq28.GlobalReduction
```

[Tests](tests/Global.lean) audit the dependencies and reject malformed partitions and a bad reference coordinate. The [finite checker](FINITE.md) supplies both results. [Owners](Sq28/Global/Owners.lean) keeps track of which tile received which mark. [Uniqueness](Sq28/Global/Uniqueness.lean) transports the match back to the input by one board symmetry, a permutation, and independent choices of equivalent axes.
