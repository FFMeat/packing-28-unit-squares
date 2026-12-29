# How the proof reaches the minimum

The [v1.1 axiom report](../results/theorem-axioms.txt) lists 26 decisions about groups of label sets and one decision for the finer enclosure. All 27 used native evaluation. The new proof retains the same board, tile model, reference placement and exact threshold. It certifies the finite part with proofs checked by the Lean kernel. The old `Sq28.Solution` and native replay modules are outside the new import graph.

## Where to read the argument

1. **From geometry to a finite list.** The [geometric reduction](../PROOF.md) assigns distinct marks to the tiles. Symmetry reduces the occupied sets to 9,094 possibilities. A mask is an integer recording which marks are occupied. The kernel proof uses geometric constraints shared across masks and certified exclusions to reduce the smaller-board question further. [CoreGoal109](reading/CoreGoal109.lean) groups survivors in 72 rows. [CoreGoal121](reading/CoreGoal121.lean) proves that the list contains 1,288 masks and that any smaller packing would give a placement for a member of this list.
2. **Why search can be untrusted.** A proposed certificate supplies integer data. [Literal](Literal.lean) translates each input into a natural-number literal during elaboration. Its only file read uses a simple name, and the term returned is a numeral. [Probe](reading/Probe.lean) handles batches of inequalities. [Tally](reading/Tally.lean) requires both children of a cut. [TallySound](reading/TallySound.lean) interprets the resulting tree at the real centers of the tiles. Incorrect witness data must still pass the inequalities and the kernel's proof checks.
3. **One example.** In [Trial124C11](reading/Trial124C11.lean) the mask is `4227334078`. Two imported proofs rule out the two sides of a cut for label 17. [The proof of `Division.combine`](reading/WindowTransfer.lean) uses coverage of the cut, and `finish` removes the empty path condition. This gives a theorem that the mask is blocked. Overall, 4,475 distinct branch checks serve 4,641 branch uses.
4. **Why no case premise remains.** The invariant in [Peel128](reading/Peel128.lean) says that every original member is either still on the list or blocked. `erase` needs an actual exclusion proof. [CoreGoal159](CoreGoal159.lean#L1684) assembles the rows, proves the remaining size is zero and discharges the universal premise by emptiness. The [last theorem](CoreGoal159.lean#L1733) has no hypotheses about files, certificates, case counts or computations.

These links point to exact copies of selected release sources. The check compares every reading copy against its counterpart in the full proof inputs.

## Clean rebuild

On 29 December 2026, the submitting project completed a clean build on Linux x86-64 with Lean 4.36.0. The build started in a new output directory, restored the sources and integer inputs from all 27 release files and reused zero local project modules. It used existing copies of the pinned Lean and Mathlib dependencies.

- All 9,786 proof modules and both downstream checks compiled and passed individual named `leanchecker -v` replays. The single build finished with exit status 0 and no restart. The input graph matched before and after the build.
- A separate audit checked the inputs, compiled objects, logs and receipts. All 178,504 axiom reports used at most the three standard axioms. The minimum theorem, `Kernel28.Consumer.fromPublicStatement` and `Independent28.endpoint` each reported exactly `[propext, Classical.choice, Quot.sound]`.
- The accepted statement includes a packing at the threshold. As a control, the original assignment compiled silently. Replacing only `≤ L` with `< L` caused a type mismatch on the theorem itself. This expected rejection was tested separately from the successful build.

The [selected output](evidence.txt) identifies the input graph, endpoint and final reports. The audit checks the build records and uses the same verifier. The checks reported here were performed by the submitting project. No independent replay of v1.2 is claimed.

The build and replay used six workers and took **20 h 50 min 53 s** elapsed. The recorded user and system times sum to **117.70 CPU hours**. The largest process reached **30.9 GiB** of resident memory. That number is for one process. Total memory use can be higher with concurrent workers. These figures exclude preparation of the input files, setup of the dependencies, the later audit and the separate control.

## Earlier incremental checks

The [original incremental reports](evidence.txt) document how the proof was developed and restored before the clean build.

- The proof was built incrementally. All 9,786 required local modules compiled and passed individual named `leanchecker -v` replays. Their 178,501 axiom reports are covered by the audit. The final axiom set contains exactly `propext`, `Classical.choice` and `Quot.sound`.
- The downstream clients [CheckKernel28](CheckKernel28.lean) and [PlainStatement](PlainStatement.lean) compiled separately and passed named replays. One assigns the result to the entire v1.1 proposition. The other changes only the first import of the [v1.1 client](../audit/PlainStatement.lean). A separate comparison of compiled theorem types also matched. As a negative control, replacing the weak inequality in the first assignment by a strict inequality caused Lean to reject it.
- A restoration test used all 9,786 archived sources, the checked integer store and 9,785 verified dependencies. It built and replayed `CoreGoal159` and `CheckKernel28` again. The ten output files of these two builds matched the original objects byte for byte.

The timings below come from the earlier incremental work. They cover a different set of steps and should not be used to infer a speedup. For reproducing the result, follow the [full build and replay instructions](README.md#build-from-scratch-and-replay).

| Recorded work | CPU time | Largest observed process RSS |
|---|---:|---:|
| Compiling the theorem graph | 453,531.30 s | 3,951,600 KiB |
| Replaying those modules | 361,718.67 s | 31,285,148 KiB |
| Two additional clients, run separately | 170.57 s | 31,485,048 KiB |

These are measurements from successful steps on Linux x86-64 at different times. The table excludes search and failed attempts. The first two rows total 226.46 core-hours. Peak resident sizes of separate processes need not add up to the system peak.

## What the files mean

Each part is a standard tar archive compressed with Zstandard. Sources are stored as `src/<module>.lean`, replacing dots in module names with slashes. A source that uses external numerals is followed by one `data/<module>.bin`. Sort the distinct names of its `payload%` expressions in ASCII order. In that order, each record consists of a four-byte unsigned little-endian length and the original little-endian bytes of the natural number. Each build expands just the required records into a temporary directory. [inputs.py](inputs.py) defines the format, graph and SHA-256 computations.

The inputs contain generated Lean sources and numerical witnesses. Readers can rebuild the proof objects without repeating the original search. Generating every witness again from the statement alone is a different task. This release does not provide a deterministic search pipeline for doing that. No precompiled local proof objects, search logs, external oracle or native decision results are required.

The pinned Lean revision is `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Verification uses its kernel and the pinned Mathlib environment. A small axiom list is a property of the theorem. Replaying the project does not independently rebuild Lean or recheck every imported library. Normal precautions for running source code still apply.

## Credit

The reference configuration and mathematical antecedents are credited [in the main guide](../README.md#origins-and-credit). AI tools developed the kernel proofs, implemented and tested the checker, and prepared this account under the direction of FFMeat. The automated checks share tools and proof infrastructure. Independent review is welcome.
