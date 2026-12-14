# Weighted Linear Matroid Parity in Lean

**A deterministic arithmetic-RAM time bound of $O_\varepsilon(mn^{5/2+\varepsilon})$ for minimum-weight parity bases, formalized in Lean.**

Take a full-row-rank $m\times n$ matrix, partition its columns into pairs, and assign a weight to each pair. Can you choose whole pairs that form a basis? If so, which choice has minimum weight?

The formalization certifies **both the answer and the number of instructions executed by the same program**. The program returns a minimum-weight parity basis, or correctly reports that none exists. The bound includes the work of maintaining the search state, handling contractions and releases, and rebuilding matrix data; it is not just a count of search events.

## Start here

| If you want to… | Read |
|---|---|
| Understand the result and why the exponent is $5/2+\varepsilon$ | [English technical note](docs/TECHNICAL-NOTE.md) |
| See a concrete instance | [A four-column example](docs/EXAMPLE.md) |
| Inspect the main theorem | [Theorem entry point](Lean/PortEpochWeightedParityMain.lean) → [exact statement](Lean/FiveMachine.lean) → [machine and input](Lean/ParityCode.lean) |
| Reproduce the checks | [Verification guide](docs/VERIFICATION.md), [recorded result](VERIFICATION.txt), [replay script](replay.sh) |
| Read a Japanese overview | [日本語の証明概要](PROOF-OVERVIEW.ja.md) |

## The exact claim

For every positive integer $k$, Lean proves the existence of a finite deterministic program and a constant $A>0$, chosen independently of the input, dimensions, and coefficient field. For every legal input and admissible exact price structure, the program returns correctly in $t$ instructions with

$$
t^{2k}\le (Am)^{2k}n^{5k+2}.
$$

The resulting exponent is $5/2+1/k$ in the factor multiplying $m$. Taking $1/k\le\varepsilon$ gives the advertised family. For $m=\Theta(n)$, this is $O_\varepsilon(n^{7/2+\varepsilon})$ overall. This is not a claim at $\varepsilon=0$, a bit-complexity result, or a benchmark. The exact Lean input and output predicates are [linked above](Lean/ParityCode.lean); the top-level theorem is about parity **bases**, not arbitrary independent pair collections.

## Verification status

`WeightedLinearMatroidParity.timeBound : FiveMachine.Goal` was elaborated and replayed with Lean 4.34.1. Its reported axiom dependencies are `propext`, `Classical.choice`, and `Quot.sound`; there is no admitted lemma in the dependency chain. The repository includes a pinned build and replay procedure. A clean rebuild from the distributed source tree has **not** yet been independently verified.

## Questions worth discussing

- Which parts of the instruction accounting would make useful reusable Lean interfaces?
- How much of the weighted search could be implemented with practical matrix kernels?
- What would a faithful bit-complexity version of the result require?

See [upstream provenance](LICENSES/OAI-ORIGIN) for the bundled matrix-exponent sources.
