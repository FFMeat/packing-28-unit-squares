# The exact minimum for 28 unit squares

The public theorem [`Sq28.squares_in_squares_28`](CoreGoal159.lean#L1733) states the same criterion as [v1.1](../lean/Sq28/Solution.lean). Its complete Lean axiom report is

```text
'Sq28.squares_in_squares_28' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Let $r$ be the unique real root in $(0.27,0.28)$ of

$$
r^6 + 8r^5 - 13r^4 - 4r^3 + 3r^2 - 4r + 1 = 0.
$$

For **every real** $L$, 28 copies of the closed unit square fit in $[0,L]^2$ if and only if

$$
L \ge \frac{7+6r-r^2}{1+2r-r^2} = 5.8244446166740593\ldots
$$

Each copy may translate and rotate independently. Interiors must be pairwise disjoint. Boundaries may touch. Equality is included. The uniqueness in this statement concerns the polynomial root. The v1.1 results about uniqueness and stability of the **packing** retain their original verification status.

The [proof guide and evidence](VERIFICATION.md) explain how the earlier 27 native decisions disappear and which checks have run. [CheckKernel28.lean](CheckKernel28.lean) uses the full geometric proposition directly. [PlainStatement.lean](PlainStatement.lean) defines the set of feasible sides separately and derives both `IsLeast` and `sInf`. Both import only `CoreGoal159`.

## Start small

Run all commands below from the repository root on a case-sensitive Linux filesystem. Use Python 3.10 or newer with its standard library. A text comparison needs no downloads beyond the repository.

```sh
python3 -IB kernel/check.py --statement
```

To check the installation, use Git, the Zstandard command `zstd`, Lean **4.36.0** with `leanchecker`, and a clean [pinned Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) including its eight locked packages and their compiled libraries. The setup assumes Elan is installed. Skip the clone and set `MATHLIB` to your existing checkout if it is already prepared.

```sh
set -e
git clone https://github.com/leanprover-community/mathlib4.git ../mathlib-28
export MATHLIB="$(cd ../mathlib-28 && pwd)"
(
  cd "$MATHLIB"
  git checkout --detach fc4f59e577feb1a4956671bc04ac18aaaf8cd842
  lake exe cache get
)
python3 -IB kernel/smoke.py --mathlib "$MATHLIB"
```

This small test builds and replays three modules, including the actual [integer reader](Literal.lean), and checks error handling and restart. It also asks Lean to check an otherwise well-formed sample with one bit of the numeral changed. Lean must reject the assignment. Neither preliminary check verifies a packing.

## Obtain and inspect the proof inputs

Download all **27** `kernel28-*.tar.zst` files from the [version 1.2 release](https://github.com/FFMeat/packing-28-unit-squares/releases/tag/v1.2) into one folder. Together they occupy **10,443,929,558 bytes** (10.44 GB). The automatic GitHub source archives omit the full proof inputs. With the [GitHub CLI](https://cli.github.com/manual/gh_release_download) the download command is

```sh
mkdir ../inputs-28
gh release download v1.2 --repo FFMeat/packing-28-unit-squares \
  --pattern 'kernel28-*.tar.zst' --dir ../inputs-28
```

The [SHA-256 list](SHA256SUMS) gives a digest for each part. The [module index](MODULES.tsv) lists the part number, source size, number of input integers and source SHA-256 for every proof module. Use the two-digit part number to inspect one file. This command prints the main theorem source from part 25.

```sh
zstd -dc ../inputs-28/kernel28-25.tar.zst | tar -xOf - src/CoreGoal159.lean
```

To verify the compressed files, all sources and integer inputs, the import graph and the final input fingerprints, run

```sh
python3 -IB kernel/check.py --inputs ../inputs-28 --verify-only
```

This step needs no Lean installation and writes no build tree. The full command below includes these checks.

## Build from scratch and replay

Allow about **100 GB free** for the downloads, restored inputs, outputs, temporary files and logs, in addition to the installed dependencies. In the [clean rebuild](VERIFICATION.md#clean-rebuild), the largest process reached 30.9 GiB of resident memory. Allow headroom for the operating system and other workers. The six-worker run took about 20 hours 51 minutes including replay. Your time and total memory use will depend on the machine and worker count.

```sh
set -e
python3 -IB kernel/check.py --inputs ../inputs-28 --mathlib "$MATHLIB" \
  --out ../checked-kernel-28 --jobs 1 > ../kernel-28.log 2>&1
tail -n 6 ../kernel-28.log
```

Use a new output directory. The example uses one worker. Increase `--jobs` to run more modules concurrently if memory permits. The driver runs modules whose local import closure exceeds 200 modules on their own. It also checks the final clients one at a time. It sets no machine-specific memory limit. Require exit status zero and this final line.

```text
PASS. kernel minimum. 9786 proof modules and 2 clients built and replayed.
```

Once input restoration succeeds, you may resume **your own trusted local build** after an interruption.

```sh
python3 -IB kernel/check.py --resume --out ../checked-kernel-28 \
  --mathlib "$MATHLIB" --jobs 1
```

The driver checks saved inputs, outputs, logs and dependency receipts before reuse. A fresh check starts with an empty directory and takes no proof objects from a previous build. Keep the v1.1 and v1.2 build trees separate. Both declare the same theorem name.
