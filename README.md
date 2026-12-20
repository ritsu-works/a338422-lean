# OEIS A338422 · Counting vertices with Lean 4

Start at four equally spaced points on a circle. Draw `n` equally spaced rays from each point, beginning with the outward radius. Stop each ray at the first other starting point it reaches. How many distinct vertices does the resulting drawing have?

[**Square.A338422**](A338422.lean) proves the vertex formula proposed by Lars Blomberg in [OEIS A338422](https://oeis.org/A338422) for all 640 integers from 3 through 642.

```lean
theorem A338422 (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 642) :
    2 * (vertexCount n : ℤ) = rhs n
```

In [Example.lean](Example.lean), when `n = 9`, the numerator is `3 × 9² + 6 × 9 + 7 = 304`, so the drawing has **152 vertices**.

## What is being checked?

- [Rays.lean](Rays.lean) defines the sources and stopped rays in the complex plane. Their sources and all distinct intersections of nonparallel traces form a set. A point shared by several rays is counted once.
- [Vertices.lean](Vertices.lean) counts that set and adds one outer vertex per unbounded ray, following the closing polygon convention in [A338421](https://oeis.org/A338421). Lean uses this combinatorial convention directly. The identification with a sufficiently large bounding circle is explained in [Proof.md](Proof.md).
- [Numbers.lean](Numbers.lean) defines `rhs` independently from the residue classes of the OEIS formula. Doubling the formula avoids division. The proof reads no sequence data.
- [Union.lean](Union.lean), [Arc.lean](Arc.lean) and [Fibres.lean](Fibres.lean) handle inclusion–exclusion and coincident segments. [Assembly.lean](Assembly.lean) converts that count into finite sums. The resulting theorem `Square.algorithm` holds for **every positive** `n`.
- [Tables.lean](Tables.lean) combines 128 blocks of five cases checked with `decide +kernel`. This final comparison with the quadratic formula uses the bounds above.

[Proof.md](Proof.md) gives a separate mathematical argument for the vertex, edge and region formulas for every integer `n ≥ 3`. **The all-n quadratic identities in that document have not been formalized in Lean.** The [C++ cross-check](extra/SquareRays.cpp) and its [results through 720](extra/counts720.csv) are independent of the Lean proof.

## Reproduce the verification

Use Bash, Git and [elan](https://github.com/leanprover/elan) with network access for the first build. From the repository root run

```bash
bash check.sh
```

The script uses Lean 4.33.1 and [the pinned Mathlib revision](lakefile.toml). It compiles 19 modules in sequence and checks [Example.lean](Example.lean) and runs [Audit.lean](Audit.lean). The script prints `PASS: Square.A338422` after checking the four named theorems and allowing only `propext`, `Classical.choice` and `Quot.sound`. The arithmetic modules take several minutes.

With that toolchain and Mathlib already on `PATH` and `LEAN_PATH`, use `bash check.sh --env`. The [local verification record](verification.txt) documents a module-by-module run with preinstalled dependencies. [Replay.lean](Replay.lean) optionally rechecks the final module against its compiled imports.

## Statement and attribution

This is an independent proposed correction to the statement discussed in [Left to Solve issue #164580](https://github.com/lefttosolve2/open-math-agents/issues/164580). The original target `a n = a n` does not express the geometric question. No claim of priority or acceptance by the maintainers is made.

The formalization adapts [flash631's A338423 definitions](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a338423.lean) and [cdev9's proof of the edge formula](https://github.com/lefttosolve2/open-math-agents/pull/241934). ChatGPT assisted with the proof, code, exposition and verification. See [NOTICE](NOTICE) for file-level credits and changes. Code is distributed under [Apache-2.0](LICENSE) and mathematical exposition under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
