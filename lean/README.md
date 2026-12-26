# Packing 28 unit squares in a square with Lean

The goal is an exact least side for 28 closed squares, each a rotated and translated copy of $[0,1]^2$. The whole square must lie in $[0,L]^2$. The interiors must be pairwise disjoint. Edge and vertex contacts are allowed.

The main statement is `Sq28.squares_in_squares_28` in [Solution](Sq28/Solution.lean). It spells out the rotation matrices, the images of closed sets and the topological interiors. The only unknown parameters of a tile are its corner and its real angle. There are no assumptions about a contact graph, symmetry or a lower bound on the angles.

Let $t$ be the unique root in $(0.27,0.28)$ of

$$t^6+8t^5-13t^4-4t^3+3t^2-4t+1=0.$$

The criterion is

$$\text{a packing exists at side }L\quad\Longleftrightarrow\quad
\frac{7+6t-t^2}{1+2t-t^2}\le L.$$

[Root](Sq28/Root.lean) isolates the value on the left of the inequality as

$$5.8244446166740592969586<L_*<5.8244446166740592969587.$$

The [Ellsworth construction](https://squaremath.org/cases/28.html) supplies the arrangement. A finite reduction plus a rigidity argument gives the lower bound. The formalization and verification code were developed with OpenAI Codex. No priority claim is made.

## Checking the proof

Use an installed Elan toolchain `leanprover/lean4:v4.36.0` (Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and its eight locked dependencies. Use clean Git checkouts with the compiled libraries available. The verification script uses the Lean, Lake, Leanc and Leanchecker commands from that toolchain, Git, a POSIX environment and Python 3.10 or later with its standard library. The supplied [Lake configuration](lakefile.toml) records the direct dependency. No other computer-assisted packing program, optimizer or prior run is needed.

From the directory containing this file, set `MATHLIB` to the absolute path of the installed Mathlib checkout. For a fresh build with retained artifacts run

```sh
python3 -IB check.py --mathlib "$MATHLIB" --out ../checked-28
```

The output directory must be new. Omit `--out` to use an automatically removed temporary directory. The script builds one module at a time with a single Lean worker. Allow 9 to 13 hours for the full run and 5 GB of memory for Lean. The script sets no memory limit. Verify the final `PASS. full` line and a successful exit code. A full run rebuilds the [core proof reports](Sq28/Proofs.lean), runs positive and negative controls, evaluates all 27 finite statements, compiles the final proofs, checks the [final axiom reports](Sq28.lean) and replays modules individually with Leanchecker.

For diagnosis, `--kernel` rebuilds the general proofs, exact upper bound, cover, symmetry reduction, local rigidity, soundness of the finite procedure, and conditional implications. It skips the 27 large evaluations and final assembly. `--finite` recomputes the large decisions and their dependencies alone. A pass in either restricted mode by itself does not establish the final theorem. The default mode runs the full sequence in one empty directory.

## What is trusted

The core proofs use at most `propext`, `Classical.choice` and `Quot.sound`. The explicit numeric witnesses for the construction, interval cover, census, contact rows and dual certificate are kernel checked.

**The 27 large evaluations use `decide +native`.** This adds the Lean compiler, interpreter, native toolchain and runtime to the trust assumptions. Each evaluation introduces a generated declaration of the form `Sq28.Discrete.passed…._native.decide.ax_1_1`. It asserts that the decision for that specific equality reduced to true. The final theorem has no premises. Its axiom report includes these 27 declarations in addition to the standard axioms. For the mechanism see the [pinned Lean source](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Meta/Native.lean).

[The driver](check.py) restricts each evaluation file to one specific, reproducible statement and rejects unlisted native decisions. [The compilation helper](finite.py) links a fresh library solely from Lean-generated C for six pure modules. The program does not load an external search engine or read a previous result ledger. The axiom report for `Discrete.all_results` must contain exactly the 26 case dependencies beyond the standard axioms. `Discrete.bridge_result` must contain the one refinement dependency. The final reports are checked against their union. A separate temporary file also prints each generated declaration and checks its type against the expected Boolean decision. None of the proof modules import that file. Leanchecker replays the proofs relative to those declarations. To repeat the native computations one must rebuild the sources, as the default command does.

## Reading the argument

| Question | Where to look |
|---|---|
| Is the model faithful, including boundary equality? | [Original](Sq28/Original.lean) proves `Original.admissible_iff` by a homeomorphism and a translation of the board. [Plane](Sq28/Plane.lean) defines the centered model. |
| Does the upper bound hold exactly? | [Design](Sq28/Design.lean) and [Upper](Sq28/Upper.lean) check all walls and 378 unordered pairs. [Parameters](Sq28/Parameters.lean) gives identities and rational intervals for the two frames. |
| Why are finitely many tests sufficient? | [Continuous cover](COVER.md) and [finite verification](FINITE.md) describe the reductions to 9,094 label classes and the second, finer angular grid. |
| Why is there no gap just below the candidate? | [Rigidity](Sq28/Rigidity.lean) forces zero displacement at the endpoint. [Minimum](Sq28/Minimum.lean) retains the original board side, and uses an exact corner point. |
| How do the stages join? | [Checklist](Sq28/Checklist.lean), [Certification](Sq28/Certification.lean), [Results](Sq28/Results.lean), [Exact](Sq28/Exact.lean) and [Solution](Sq28/Solution.lean). |

For the separating-axis theorem, [Separation](Sq28/Separation.lean) obtains a separating normal from disjoint open interiors. [Axes](Sq28/Axes.lean) shows one of the signed axes of either square suffices. All separation inequalities permit equality.

### Why local rigidity suffices

The global reduction preserves the side $L$ while matching the input to a reference. For each matched tile choose the equivalent axis with nonnegative relative cosine and small relative sine. Set $h$ equal to the maximum of the absolute center-coordinate errors and relative sines over all 28 tiles. The match gives $h\le 1/250$.

[Motion](Sq28/Motion.lean) follows the image of a fixed material point. [Residual](Sq28/Residual.lean) proves a bound of $5h^2$ for the total error in a pair row and $9h^2/25$ for a wall row. [Contacts](Sq28/Contacts.lean) checks why a different separating direction cannot avoid such a row. Every point used in a row is certified by a geometric test. [ContactData](Sq28/ContactData.lean) checks 116 rows. [candidates.py](candidates.py) writes this file and DualData from the contact rows in `stress.py` and the multipliers in `proof/stress.json`. The proof does not depend on it.

[Coeff](Sq28/Coeff.lean) and [Combination](Sq28/Combination.lean) represent their linear combinations by exact integer forms. [Dual](Sq28/Dual.lean) gives three tests on each nonnegative combination. [DualData](Sq28/DualData.lean) checks both signs of the 84 motion coordinates using 8,319 integer multipliers with denominator $10^7$. For $L=L_*+\varepsilon$ and $\varepsilon\ge0$, the resulting maximum satisfies

$$h\le h/10000+232h^2+9.968\varepsilon.$$

At the exact side this gives $h\le0.9281h$, forcing $h=0$. A smaller board would still give a packing at the exact side by concentric enlargement. The matched configuration would then equal the reference, which has a corner on the original target boundary. It cannot fit strictly inside a smaller centered board.

### Other statements

- `Sq28.Original.optimum` states a least element, so the minimum is attained. `Sq28.s28_eq` and `Sq28.Original.minimum` give the infima in the centered and corner models.
- `Sq28.uniqueness` relates every minimizer to the design by a board symmetry, permutation and equivalent choices of axes. See [the correspondence](Sq28/Global/Uniqueness.lean).
- `Sq28.stability` bounds the absolute center-coordinate errors and the angle errors in radians after matching by $10.1(L-L_*)$ for $L\le5.82445$. [Stability](Sq28/Stability.lean) iterates the displayed inequality and converts sine to the actual angle using the nonnegative cosine.
- `Sq28.Original.optimal_tilts` identifies the exact angles of any minimizer. In the original indexing, 12 squares have inclination $\arcsin(2t/(1+t^2))$ and 16 have inclination zero.
- `Sq28.Original.count_tilts` uses the original corners and real angles. For any packing with $L\le5.82445$, exactly 12 inclinations are strictly between $30.288^\circ$ and $30.295^\circ$, and the other 16 are below $0.0032^\circ$. [Tilt](Sq28/Tilt.lean) proves the distance to a nearest multiple of $\pi/2$ and [Count](Sq28/Count.lean) returns the two groups on the original tile indices.
