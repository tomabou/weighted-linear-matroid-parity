# Faster Weighted Linear Matroid Parity, Formally Verified in Lean

**From $O(mn^3)$ to $O_\varepsilon(mn^{5/2+\varepsilon})$ — with machine-checked correctness and instruction-level complexity guarantees.**

Weighted linear matroid parity is a fundamental problem in combinatorial optimization, generalizing both graph matching and matroid intersection.

In their landmark [STOC 2017 paper](https://arxiv.org/abs/1905.13371), Iwata and Kobayashi presented a deterministic polynomial-time algorithm for the weighted linear matroid parity problem with an arithmetic complexity of $O(mn^3)$, where $m$ is the rank of the matroid and $n$ is the size of its ground set.

This project establishes an improved deterministic arithmetic-RAM time bound:

$$
O(mn^3) \quad \longrightarrow \quad O_\varepsilon(mn^{5/2+\varepsilon})
$$

for every $\varepsilon > 0$, with a formal proof in Lean 4.

The improvement is achieved through fast rectangular matrix multiplication, buffered matrix updates, and amortized analysis of the weighted augmenting-path algorithm.

## Highlights

- **Improved asymptotic complexity:** Reduces the exponent of $n$ from $3$ to $5/2+\varepsilon$ compared with the Iwata–Kobayashi bound.
- **Deterministic algorithm:** Applies uniformly to all legal inputs under the specified arithmetic model.
- **Instruction-level formal verification:** Defines an explicit arithmetic-RAM instruction set, machine state, and operational semantics in Lean.
- **End-to-end correctness:** Proves that a finite program returns a minimum-weight parity basis or correctly reports infeasibility.
- **Machine-checked complexity:** Proves a worst-case bound on the number of instructions executed by that same program.
- **No admitted proofs:** The recorded verification of the main theorem contains no `sorryAx` dependency.

## Beyond a Mathematical Proof

This project goes beyond formalizing an abstract mathematical argument or verifying high-level pseudocode.

The formalization defines an explicit computational machine, including elementary arithmetic, memory operations, conditional branches, and program execution.

Both correctness and computational complexity are established with respect to the same operational semantics.

In particular, the complexity analysis accounts for the work required to maintain internal algorithmic state, handle blossom contractions and releases, and rebuild matrix data. It is not merely a bound on the number of high-level search operations.

The central idea is to connect the entire chain of algorithm design and analysis within a single formal framework:

```mermaid
flowchart TD
    A[Weighted Linear Matroid Parity]
    B[Algorithm Design]
    C[Finite Arithmetic-RAM Program]
    D[Formal Execution Semantics]
    E[Correctness Guarantee]
    F[Worst-Case Instruction Bound]
    A --> B
    B --> C
    C --> D
    D --> E
    D --> F
```

## The Problem

Given:

- A full-row-rank matrix $M \in \mathbb{F}^{m \times n}$ over a field $\mathbb{F}$.
- A partition of its columns into pairs.
- A weight associated with each pair.

Find a minimum-weight collection of whole pairs whose columns form a basis, or determine that no such collection exists.

The formalization concerns the minimum-weight parity basis problem.

## Complexity

| Algorithm | Arithmetic complexity |
|---|---|
| Iwata–Kobayashi (STOC 2017) | $O(mn^3)$ |
| This work | $O_\varepsilon(mn^{5/2+\varepsilon})$ |

When $m=\Theta(n)$, the corresponding bounds are:

$$
O(n^4) \quad \longrightarrow \quad O_\varepsilon(n^{7/2+\varepsilon}).
$$

The speedup relies on batching low-rank matrix updates and exploiting fast rectangular matrix multiplication, while preserving the correctness invariants of the weighted search algorithm.

## Start Here

| If you want to... | Read |
|---|---|
| Understand the algorithm and complexity improvement | [English Technical Note](docs/TECHNICAL-NOTE.md) |
| See a concrete example | [A Four-Column Example](docs/EXAMPLE.md) |
| Inspect the main theorem | [Theorem Entry Point](Lean/PortEpochWeightedParityMain.lean) |
| Read the exact formal statement | [FiveMachine.lean](Lean/FiveMachine.lean) |
| Inspect the instruction set and input specification | [ParityCode.lean](Lean/ParityCode.lean) |
| Reproduce the formal verification | [Verification Guide](docs/VERIFICATION.md) |
| Inspect the recorded verification results | [VERIFICATION.txt](VERIFICATION.txt) |
| Replay the verification | [replay.sh](replay.sh) |
| Read a Japanese overview | [日本語の証明概要](PROOF-OVERVIEW.ja.md) |

## Exact Formal Statement

For every positive integer $k$, Lean establishes the existence of a finite deterministic program and a constant $A>0$, both independent of the input, matrix dimensions, and coefficient field.

For every legal input and admissible exact price structure, the program terminates with a correct answer after $t$ instructions satisfying

$$
t^{2k} \leq (Am)^{2k}n^{5k+2}.
$$

Equivalently,

$$
t \leq Amn^{5/2+1/k}.
$$

Choosing $k$ sufficiently large so that $1/k \leq \varepsilon$ yields

$$
t = O_\varepsilon(mn^{5/2+\varepsilon}).
$$

The exact definitions of legal inputs, correct outputs, machine instructions, and execution semantics are available in the Lean source files.

The result establishes a family of bounds for every $\varepsilon>0$. It does not claim the endpoint $\varepsilon=0$.

## Formal Verification Status

The main theorem is:

```lean
WeightedLinearMatroidParity.timeBound : FiveMachine.Goal
```

The theorem was elaborated and replayed using Lean 4.34.1.

The recorded axiom dependencies are:

```text
propext
Classical.choice
Quot.sound
```

These are standard Lean axioms. The recorded dependency chain contains no `sorryAx`.

The repository includes a pinned Lean toolchain, verification instructions, and a replay script.

See:

- [Verification Guide](docs/VERIFICATION.md)
- [Recorded Verification Results](VERIFICATION.txt)
- [Replay Script](replay.sh)

An independent clean rebuild and external review of the formalization are welcome.

## Scope and Limitations

- The complexity bound is established in an arithmetic-RAM model, not a bit-complexity model.
- Arithmetic and exact price operations are interpreted according to the specified machine semantics.
- The main theorem establishes the existence of a finite program with the stated guarantees.
- The result concerns parity bases, rather than arbitrary independent parity sets.
- The repository is a formal research artifact, not a performance-optimized numerical software library.
- No empirical performance or benchmark claims are made.

## AI-Assisted Algorithm Discovery

This project was developed with substantial assistance from AI reasoning models.

Rather than using AI solely to formalize an existing theorem, the project explores a more ambitious workflow: using AI to investigate algorithmic improvements, develop mathematical arguments, construct formal programs, and verify their correctness and complexity in a proof assistant.

Lean provides a machine-checkable foundation for evaluating the resulting mathematical claims.

We believe this combination of AI-assisted algorithm discovery and formal verification is a promising direction for research in theoretical computer science.

## Open Questions

Several directions remain worth exploring:

- Can the endpoint bound $O(mn^{5/2})$ be attained?
- Can the arithmetic-RAM result be extended to a meaningful bit-complexity bound?
- Can the algorithm be translated into an efficient executable implementation?
- Can the instruction-level verification framework be reused for other combinatorial optimization problems?
- Can related techniques improve the complexity of other weighted matroid algorithms?

Independent verification, technical discussion, and contributions are welcome.

## References

- Satoru Iwata and Yusuke Kobayashi.
  **A Weighted Linear Matroid Parity Algorithm.**
  Proceedings of the 49th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2017), pp. 264–276.
  [DOI](https://doi.org/10.1145/3055399.3055436) |
  [arXiv](https://arxiv.org/abs/1905.13371)

See also [upstream provenance](LICENSES/OAI-ORIGIN) for the bundled matrix-exponent sources.
