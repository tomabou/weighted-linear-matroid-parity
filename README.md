# Weighted Linear Matroid Parity in Lean

**A deterministic arithmetic-RAM time bound of $O_\varepsilon(mn^{5/2+\varepsilon})$ for minimum-weight parity bases, formally verified in Lean 4.**

This improves the $O(mn^3)$ bound of [Iwata and Kobayashi (STOC 2017)](https://arxiv.org/abs/1905.13371) to

$$
O_\varepsilon(mn^{5/2+\varepsilon})
$$

for every $\varepsilon > 0$, using buffered matrix updates and fast rectangular matrix multiplication.

Take a full-row-rank $m\times n$ matrix, partition its columns into pairs, and assign a weight to each pair. Can you choose whole pairs that form a basis? If so, which choice has minimum weight?

The formalization includes an explicit arithmetic-RAM instruction set and its execution semantics. Lean verifies **both the correctness and the worst-case instruction count of the same program**, rather than treating the algorithm as abstract pseudocode.

The program returns a minimum-weight parity basis, or correctly reports that none exists. The bound includes the work of maintaining the search state, handling contractions and releases, and rebuilding matrix data; it is not just a count of search events.

Both the algorithmic improvement and its formal proof were developed with the assistance of AI.

## Start here

| If you want to… | Read |
|---|---|
| Understand the result and why the exponent is $5/2+\varepsilon$ | [English technical note](docs/TECHNICAL-NOTE.md) |
| See a concrete instance | [A four-column example](docs/EXAMPLE.md) |
| Inspect the main theorem | [Theorem entry point](Lean/PortEpochWeightedParityMain.lean) → [exact statement](Lean/FiveMachine.lean) → [machine and input](Lean/ParityCode.lean) |
| Reproduce the checks | [Verification guide](docs/VERIFICATION.md), [recorded result](VERIFICATION.txt), [replay script](replay.sh) |
| Read a Japanese overview | [日本語の証明概要](PROOF-OVERVIEW.ja.md) |

## The exact claim

For each positive integer $k$, the Lean theorem provides a finite deterministic program and a positive constant $A$. Neither depends on the particular input, the matrix dimensions, or the underlying field.

On every legal input with an admissible exact price structure, the program terminates with a correct result in $t$ instructions, where

$$
t^{2k}\le (Am)^{2k}n^{5k+2}.
$$

Taking the $2k$-th root gives

$$
t\le Amn^{5/2+1/k}.
$$

Choosing $k$ so that $1/k\le\varepsilon$ gives the stated bound. When $m=\Theta(n)$, the improvement is from $O(n^4)$ to $O_\varepsilon(n^{7/2+\varepsilon})$.

The theorem does not establish the endpoint $\varepsilon=0$ or a bit-complexity bound. It concerns parity bases, rather than arbitrary independent collections of pairs. See [ParityCode.lean](Lean/ParityCode.lean) for the precise input and output specifications.

## Verification status

The main theorem is

`WeightedLinearMatroidParity.timeBound : FiveMachine.Goal`

It was checked using Lean 4.34.1. The reported axiom dependencies are:

- `propext`
- `Classical.choice`
- `Quot.sound`

There is no `sorryAx` dependency.

The repository contains the source files, a pinned toolchain, and a replay script. Independent reproduction from the distributed sources remains to be done.

## Questions worth discussing

- Can the endpoint bound $O(mn^{5/2})$ be attained?
- Which parts of the instruction accounting would make useful reusable Lean interfaces?
- How much of the weighted search could be implemented with practical matrix kernels?
- What would a faithful bit-complexity version of the result require?

## References

Satoru Iwata and Yusuke Kobayashi.
[A Weighted Linear Matroid Parity Algorithm](https://arxiv.org/abs/1905.13371).
STOC 2017.

See [upstream provenance](LICENSES/OAI-ORIGIN) for the bundled matrix-exponent sources.
