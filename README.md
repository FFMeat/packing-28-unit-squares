# Packing 28 unit squares in a square

This repository gives a Lean 4 proof of the minimum side length for 28 closed unit squares. Each tile may move and turn independently. Boundary contact is permitted. The interiors must be pairwise disjoint.

The optimum is the side length of [David Ellsworth’s 2025 packing](https://squaremath.org/cases/28.html). For the unique root $t$ in $(0.27,0.28)$ of

$$
t^6 + 8t^5 - 13t^4 - 4t^3 + 3t^2 - 4t + 1 = 0,
$$

a packing exists in a square of side $L$ exactly when

$$
L \ge L_{\star} = \frac{7 + 6t - t^2}{1 + 2t - t^2}
= 5.8244446166740592969586\ldots
$$

## What changes in v1.2

Ellsworth’s packing fits at $L_{\star}$. No smaller square can contain all 28 tiles. The [v1.2 theorem](kernel/CoreGoal159.lean#L1733) and the [v1.1 theorem](lean/Sq28/Solution.lean) give the same criterion for every real $L$.

In v1.1, 27 native evaluations certify the finite calculations. In v1.2 the Lean kernel checks certificates for those calculations. The complete output of `#print axioms Sq28.squares_in_squares_28` for the new proof is

```text
'Sq28.squares_in_squares_28' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The [old axiom report](results/theorem-axioms.txt) still describes v1.1. The three-axiom result covers the minimum and its attainment. The proofs of uniqueness of the optimal packing and quantitative stability below still use v1.1.

A clean rebuild from all 27 release files finished on 29 December 2026. All 9,786 proof modules and two downstream checks compiled and passed individual `leanchecker -v` replays. The [run record](kernel/VERIFICATION.md#clean-rebuild) describes the additional audit and the test in which Lean rejected a strict inequality at the minimum.

## Check the minimum

- **Read the statement.** [CheckKernel28.lean](kernel/CheckKernel28.lean) assigns the new theorem to the full geometric proposition. [PlainStatement.lean](kernel/PlainStatement.lean) derives the least feasible side and the infimum using a separate definition of feasibility.
- **Compare the statements.** From the repository root, run `python3 -IB kernel/check.py --statement`. This quick comparison needs Python 3.10 or later. It does not run Lean.
- **Check the proof.** Follow the [Lean 4.36.0 instructions](kernel/README.md). The full check requires all 27 [release files](https://github.com/FFMeat/packing-28-unit-squares/releases/tag/v1.2), totaling 10,443,929,558 bytes. The [verification notes](kernel/VERIFICATION.md) explain how the certificates are checked. See the [SHA-256 list](kernel/SHA256SUMS) for the downloads.

The two proofs export the same theorem name. Use separate output directories. The new driver is `kernel/check.py`. The older `lean/check.py --kernel` leaves the finite calculations as explicit hypotheses.

## The packing and the v1.1 uniqueness result

Every minimizing packing is equivalent to the reference under a board symmetry and a permutation of its squares. Sixteen squares are parallel to the board. The other twelve have inclination $2\arctan(t)$, about $30.2914^\circ$.

![Ellsworth’s packing and its assignment of 28 labels out of 32. The unassigned labels are 7, 12, 19 and 24.](packing-and-marks.svg)

The left panel shows the minimizing arrangement. The right shows the finite reduction on the concentric board of side 5.82445. Each tile chooses a nearest mark, measuring the larger of the two coordinate differences along its own axes. The centers of the numbered circles are the marks. The four outlined marks lie inside tiles, yet no tile chooses them. Coordinates in this illustration are rounded for display.

## Read the proof

The v1.1 theorem [`Sq28.squares_in_squares_28`](lean/Sq28/Solution.lean) contains the polynomial, the isolating interval and both directions of the feasibility criterion. Its statement uses arbitrary real translations and rotations of $[0,1]^2$ in $[0,L]^2$ and the ordinary topological interior. [The Lean guide](lean/README.md) maps the statements to their proofs. The [mathematical exposition](PROOF.md) describes the integer geometry computation. It derives a stability factor of 10.14. Lean proves the slightly tighter factor of 10.1 below with its own rational bounds.

1. Check the candidate exactly. A short algebraic description makes it possible to compare all wall clearances and all 378 pairs of tiles.
2. Give each tile a distinct mark. A proof covering all angles and center positions guarantees that at least one of 32 marks lies strictly inside each tile. Take any nearest mark in its own frame. Four labels remain unused. Reflections group the 35,960 possibilities into 9,094 cases.
3. Exclude all but one class. The [finite procedure](lean/FINITE.md) encloses the set of possible centers in each angle interval. A successful search must account for every child of every split. In the sole surviving class all centers lie within $7/16$ of the respective reference coordinates. A finer pass starts again with all angles and bounds the error in each center coordinate and relative sine by $1/250$.
4. Use exact contact inequalities. Near the reference, 168 rational combinations of 116 inequalities control both signs of the 84 translation and rotation variables. At the candidate side the maximum error $h$ satisfies $h\le 0.9281h$, which forces $h=0$. A smaller board would also give a packing at the candidate side by concentric enlargement, but the unique reference touches the boundary.

There is also a stability bound. If $L_{\star} \le L \le 5.82445$, after matching the tiles, the absolute errors in each center coordinate and in rotation (in radians) are at most $10.1(L-L_{\star})$. The inclination of 12 tiles lies strictly between $30.288^\circ$ and $30.295^\circ$. For the other 16 it is less than $0.0032^\circ$. Here inclination means distance to a multiple of a quarter turn.

## Run the formal verification

This section covers the **v1.1** proof, including uniqueness and stability. The logs in [results](results/README.md) describe that version. For the v1.2 minimum proof, use [the kernel guide](kernel/README.md#build-from-scratch-and-replay).

Use the [pinned Lean and Mathlib environment](lean/README.md#checking-the-proof) with an absolute path in `MATHLIB`. Run from the repository root. Every output path in these commands must be new.

```sh
set -e
python3 -IB lean/check.py --mathlib "$MATHLIB" --out ../checked-28 > ../lean-28.log 2>&1
tail -n 1 ../lean-28.log
```

Require exit status zero and the final `PASS. full` line. A lighter [record check](results/README.md#inspect-the-source-and-execution-record) compares the published inputs and logs without recomputing the geometry. [Verification evidence](results/README.md) gives the exact source fingerprint, proof dependencies and timings. The faster `--kernel` run proves the general arguments with the finite propositions as explicit hypotheses. The `--finite` run recomputes the finite propositions separately. Only the full command builds the final statements as well.

**Trust boundary for v1.1.** The geometry and checker soundness proofs use at most the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. For the 26 first-pass groups and one refinement, Lean uses `decide +native`. Each evaluation produces one additional named assertion visible in `#print axioms`. This adds the compiler, runtime, native implementations and C toolchain to the trusted base. The driver checks the allowed statements and dependencies. Kernel replay alone does not repeat their computation. A clean rebuild does. The formalization does not import results from either external C++ implementation.

## Run the geometric cross-checks

These commands use Python 3.10 or later and a C++17 compiler with signed 128-bit integers. There are no third-party Python packages required for verification. Set `CXX` to the compiler path if needed.

```sh
set -e
python3 -IB verify.py --jobs 2 --ledger ../primary-28.txt
cmp ../primary-28.txt results/ledger.txt
python3 -IB audit/run.py --jobs 2 --work ../secondary-28
cmp ../secondary-28/ledger.txt results/second-ledger.txt
```

Both programs agree on all 9,094 verdicts. They reach different node counts in 3,584 classes. The two implementations use the same mathematical reduction, label data, reference, angular grids and local argument. Their clipping, propagation and branching implementations differ. For quick installation checks use `--quick --sanitize` and separate output paths. Those runs cover just five cases.

## Origins and credit

- [David Ellsworth](https://squaremath.org/cases/28.html) found the configuration in 2025.
- Gold14526 developed local contact and center-isolation arguments in [#1260](https://github.com/jlevy/squares/issues/1260) and [#1314](https://github.com/jlevy/squares/issues/1314).
- [Michael Lingzhi Li](https://github.com/MichaelLLi/packing-26-unit-squares) and [wlo2](https://github.com/wlo2/s27-exact-proof) provided the precedent for assigning interior marks and splitting into cases.
- [Migael Strydom](https://github.com/migaelstrydom/s19-square-packing/blob/v1.1/PROOF.md) and [Joost de Winter](https://github.com/JoostdeWinter/square-packing/blob/main/s20_proof/Geometry.md) developed methods for bounding positions as a function of orientation and propagating separation constraints.
- [The Squares Project](https://squaremath.org/) maintains the record and earlier verification work, including [the previous lower bound](https://github.com/jlevy/squares/issues/1325).

AI systems developed the argument, implemented the Lean proofs and verification programs, ran the checks and prepared this text and illustration under the direction of **FFMeat**. The formal claims rest on the stated Lean checks and the dependencies reported for each version. Independent review of v1.2 is welcome.
