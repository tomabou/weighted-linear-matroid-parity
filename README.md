# Weighted Linear Matroid Parity on a Word RAM, Verified in Lean

Over a fixed finite field with polynomially bounded integer weights, a deterministic program finds a minimum-weight parity basis or reports infeasibility in the same $O_{d,\varepsilon}(mn^{5/2+\varepsilon})$ time as the arithmetic-RAM algorithm, using only $\Theta(\log(n+2))$-bit words.
Lean verifies both the answer and the worst-case instruction count for the same execution of the formal machine, from encoded input and empty working memory to final output.

**[Main theorem](word-ram/Lean/WordCPUMain.lean)** · **[Technical note](word-ram/docs/TECHNICAL-NOTE.md)** · **[Reproduce the proof](word-ram/docs/VERIFICATION.md)** · **[Download the r2 ZIP](https://github.com/tomabou/weighted-linear-matroid-parity/releases/download/word-ram-v1/weighted-linear-matroid-parity-word-ram-r2.zip)**

## Why word size matters

Given a full-row-rank $m\times n$ matrix, choose whole pairs of columns that form a basis and minimize their total weight. Even a full-rank matrix can have no such basis. [Two examples](word-ram/docs/EXAMPLE.md) illustrate both outcomes.

The arithmetic RAM charges one step for an exact price comparison. But a single tie-breaking term $32^i$ takes $5i+1$ bits. How can the program compare prices when those terms outgrow a word?

The word RAM splits the tie-breaking digits into blocks. An [exact integer Gram-matrix test](word-ram/Lean/WordGram.lean) skips blocks where the two prices agree. The program inspects individual digits only in the first differing block. The time bound includes building and updating the comparison tables.

## Scope of the theorem

A [pen-and-paper simulation proof](word-ram/docs/TECHNICAL-NOTE.md#simulation-on-a-flat-word-ram) transfers the Lean result to a flat word RAM and recovers the same asymptotic bound even without a division instruction.

Fix $d\in\mathbb{N}$ and $\varepsilon>0$. There are $n=2g$ columns, and each pair has a signed integer weight satisfying $|w_i|\le(n+2)^d$. The [formal statement](word-ram/Lean/WordCPUEpsilon.lean) chooses the program and word-width function before the input. It uses $\max(1,m)$ and $\max(1,n)$ in the time bound to cover empty inputs.

The [machine](word-ram/Lean/WordCPUStage.lean) charges unit cost for operations on [encoded field elements](word-ram/Lean/WordBootFiniteCodec.lean), which is why the field is fixed. The result leaves the endpoint $\varepsilon=0$ open.

## Two independently reproducible proofs

| Version | Main declaration | Reproduction |
|---|---|---|
| [Word RAM · v1](https://github.com/tomabou/weighted-linear-matroid-parity/releases/tag/word-ram-v1) | [`deterministic_word_ram`](word-ram/Lean/WordCPUMain.lean) | [Guide](word-ram/docs/VERIFICATION.md) · [Recorded checks](word-ram/final-checks.txt) |
| [Arithmetic RAM · v1](https://github.com/tomabou/weighted-linear-matroid-parity/tree/arithmetic-ram-v1) | [`WeightedLinearMatroidParity.timeBound`](Lean/PortEpochWeightedParityMain.lean) | [Guide](docs/VERIFICATION.md) · [Recorded checks](VERIFICATION.txt) |

Both projects use Lean 4.34.1. With Git, Bash, GNU coreutils and elan installed, run either command from the repository root in a fresh checkout.

```sh
(cd word-ram && bash replay.sh)   # Word RAM
bash replay.sh                    # Arithmetic RAM
```

The [r2 verification record](word-ram/final-checks.txt) reports a source build of all 4,210 modules and a successful kernel check of the entry module. A separate corrected build passed `leanchecker --fresh WordCPUMain`. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Word RAM 日本語概要](word-ram/PROOF-OVERVIEW.ja.md) · [Arithmetic RAM 日本語概要](PROOF-OVERVIEW.ja.md) · [Arithmetic-RAM technical note](docs/TECHNICAL-NOTE.md) · [Upstream provenance](word-ram/LICENSES/OAI-ORIGIN)

The arithmetic-RAM algorithm and its formal proof were developed with AI assistance.
