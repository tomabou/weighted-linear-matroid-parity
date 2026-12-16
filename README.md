# Weighted Linear Matroid Parity on a Word RAM, Verified in Lean

**[Project website](https://tomabou.github.io/weighted-linear-matroid-intersection/) · [日本語](https://tomabou.github.io/weighted-linear-matroid-intersection/ja.html)**

Over a fixed finite field with polynomially bounded integer weights, a deterministic program finds a minimum-weight parity basis or reports infeasibility in **$O_{d,\varepsilon}(mn^{5/2+\varepsilon})$ time**, matching the arithmetic-RAM exponent using only **$\Theta(\log(n+2))$-bit words**.
Lean verifies both the answer and the worst-case instruction count for the same execution of the formal machine, from encoded input and empty working memory to final output.

**[Main theorem](word-ram/Lean/WordCPUMain.lean)** · **[Technical note](word-ram/docs/TECHNICAL-NOTE.md)** · **[Reproduce the proof](word-ram/docs/VERIFICATION.md)** · **[Download the r2 ZIP](https://github.com/tomabou/weighted-linear-matroid-parity/releases/download/word-ram-v1/weighted-linear-matroid-parity-word-ram-r2.zip)**

## Running times at a glance

Both projects study exact deterministic algorithms. Here $N$ counts columns, $r$ is the row rank and $W\ge 2$ bounds the absolute integer weights.

| Problem | Result | General bound | When $r=\Theta(N)$ |
|---|---|---|---|
| [Parity](https://github.com/tomabou/weighted-linear-matroid-parity#readme) | [Iwata–Kobayashi](https://arxiv.org/abs/1905.13371), arithmetic operations | $O(rN^3)$ | $O(N^4)$ |
| | [Lean · arithmetic RAM](https://github.com/tomabou/weighted-linear-matroid-parity/blob/main/Lean/PortEpochWeightedParityMain.lean) | $O(rN^{5/2+\varepsilon})$ | $O(N^{7/2+\varepsilon})$ |
| | **[Lean · Word RAM](https://github.com/tomabou/weighted-linear-matroid-parity/blob/main/word-ram/Lean/WordCPUMain.lean)** | **$O(rN^{5/2+\varepsilon})$** | **$O(N^{7/2+\varepsilon})$** |
| [Intersection](https://github.com/tomabou/weighted-linear-matroid-intersection#readme) | [Gabow–Xu](https://doi.org/10.1006/jcss.1996.0054), integer scaling | $O(Nr^{1.77}\log(rW))$ | $O(N^{2.77}\log(NW))$ |
| | **[Lean · Word RAM](https://github.com/tomabou/weighted-linear-matroid-intersection/blob/main/WMI/DeterministicWordRAM.lean)** | **$O(Nr^{3/2+\varepsilon})$** | **$O(N^{5/2+\varepsilon})$** |

The **Word RAM** rows count instructions on logarithmic-bit words for a fixed finite field, a fixed polynomial weight bound and any fixed $\varepsilon>0$. The table suppresses constants depending on fixed parameters. The two cited papers give historical benchmarks in their respective models.

Parity minimizes the weight of whole pairs forming a basis in one matrix. [Weighted linear matroid intersection](https://github.com/tomabou/weighted-linear-matroid-intersection#readme) maximizes the weight of a common basis in two matrices. Below, we write $m$ for $r$ and $n$ for $N$.

## What changed between the two proofs?

The [arithmetic-RAM proof](docs/TECHNICAL-NOTE.md) uses buffered matrix updates and fast rectangular matrix multiplication to reduce the exponent of $n$ from $3$ to $5/2+\varepsilon$.

The arithmetic RAM counts an exact price comparison as one instruction. Yet a single term $32^i$ used to break ties takes $5i+1$ bits. **Can we keep the time bound when a price no longer fits in one word?**

The Word RAM proof answers yes under the field and weight assumptions above. It pays for representing prices, comparing them and maintaining the comparison tables as the search changes.

## Why the cheapest pair can lose

Given a full-row-rank $m\times n$ matrix, group its columns into pairs and assign an integer weight to each pair. Choose whole pairs whose columns form a basis, minimizing their total weight.

For example, take the four standard basis vectors over $\mathbb F_3$ and arrange eight columns as follows. The weights are signed integers.

| Pair | Columns | Weight |
|---|---|---:|
| A | $e_1,e_2$ | −5 |
| B | $e_1,e_3$ | −4 |
| C | $e_3,e_4$ | 4 |
| D | $e_2,e_4$ | 1 |

Choosing A forces us to take C, for a total of $-1$. Choosing **B and D** gives $-3$, the optimum. Every other combination of two pairs repeats a column.

Even full row rank leaves open the possibility that **no parity basis exists**. If every pair contains $e_1$, all four basis vectors can occur in the matrix while every two pairs are dependent. [Work through both examples](word-ram/docs/EXAMPLE.md).

## How the program compares long prices

When primary prices tie, the search needs the first digit where two auxiliary vectors differ. The program groups digits into blocks and stores their inner products. For a block of vectors $v_i$ with coefficients $c_i$, the [Gram test](word-ram/Lean/WordGram.lean) computes

$$
c^\top Gc = \left\|\sum_i c_i v_i\right\|_2^2,
\qquad G_{ij}=\langle v_i,v_j\rangle.
$$

This sum of squares vanishes exactly when every digit of the difference in that block is zero. The calculation uses **integers**, so the test stays exact even when the matrix is over a field of characteristic two. The program skips equal blocks and scans individual digits only in the first differing block.

## Where the exponent comes from

With about $\sqrt n$ blocks of about $\sqrt n$ digits each, a two-term comparison costs $O(\sqrt n)$ instructions. Two other costs explain why this local saving survives a whole search phase.

- **Registering vectors.** A new vector needs inner products with the stored vectors in every block. Up to logarithmic factors, the phase pays for $n$ registrations at $n^{3/2}$ instructions each, alongside $n^2$ comparisons at $n^{1/2}$ instructions each.
- **Rebuilding the matrix.** The program buffers rank-one changes. A batch of about $\sqrt n$ changes pays for a rectangular matrix multiplication, leaving only $O(\sqrt n)$ rebuilds in the search.

The [amortized cost table](word-ram/docs/TECHNICAL-NOTE.md#amortized-cost-per-phase) links the counts, per-call costs and reset allowance to the Lean lemmas. The [complete phase bound](word-ram/Lean/WordGaugePulseRate.lean) also includes the work of maintaining search state and restarting after an augmentation.

There are $O(m)$ phases. For a positive integer $k$, the [fixed-program bound](word-ram/Lean/WordCPUUniform.lean) on the total instruction count $t$ is

$$
t^{2k}\le (C\max(1,m))^{2k}\max(1,n)^{5k+1}.
$$

Taking the $2k$-th root gives the exponent $5/2+1/(2k)$. Choosing $k$ with $1/(2k)\le\varepsilon$ gives the advertised bound. The maxima cover empty inputs.

## What Lean verifies

The [entry point](word-ram/Lean/WordCPUMain.lean) states

```lean
theorem deterministic_word_ram (d : Nat) (ε : ℝ) (h : 0 < ε) :
    EpsilonUniform d ε
```

For each fixed $d$ and $\varepsilon>0$, [`EpsilonUniform`](word-ram/Lean/WordCPUEpsilon.lean) chooses a finite program, a word-width function and constants before the field, dimensions and input. There are $n=2g$ columns. Each pair has weight $|w_i|\le(n+2)^d$. The machine charges unit cost for operations on [encoded field elements](word-ram/Lean/WordBootFiniteCodec.lean), which is why the logarithmic-word interpretation fixes the field.

| Question | Where to look |
|---|---|
| Which matrices are legal, and what counts as a correct answer? | [Input promise](word-ram/Lean/WordSourceAll.lean) · [Output specification](word-ram/Lean/ParityEnumerate.lean) |
| What does the machine know at startup? | [Input ROM and cold state](word-ram/Lean/WordCPUSource.lean) |
| How are loops, table accesses and division charged? | [Primitive costs](word-ram/Lean/WordRAM.lean) · [Whole-program execution](word-ram/Lean/WordCPUStage.lean) |
| Why are the answer and cost deterministic? | [Uniqueness of a finishing run](word-ram/Lean/WordCPUUnique.lean) |
| How does the proof fit together? | [English technical note](word-ram/docs/TECHNICAL-NOTE.md) · [日本語の証明概要](word-ram/PROOF-OVERVIEW.ja.md) |

**Verification boundary.** Lean checks the formal machine. A [pen-and-paper simulation lemma](word-ram/docs/TECHNICAL-NOTE.md#simulation-on-a-flat-word-ram) transfers the result to a flat word RAM. Even without division, the simulation preserves the stated exponent by using $\varepsilon/2$ in the verified theorem and absorbing a logarithmic overhead.

The theorem assumes full row rank. It leaves preprocessing of redundant rows, bit complexity for growing fields and the endpoint $\varepsilon=0$ outside its scope.

## Reproduce either proof

| Version | Main declaration | Reproduction |
|---|---|---|
| [Word RAM · v1](https://github.com/tomabou/weighted-linear-matroid-parity/releases/tag/word-ram-v1) | [`deterministic_word_ram`](word-ram/Lean/WordCPUMain.lean) | [Guide](word-ram/docs/VERIFICATION.md) · [Recorded checks](word-ram/final-checks.txt) |
| [Arithmetic RAM · v1](https://github.com/tomabou/weighted-linear-matroid-parity/tree/arithmetic-ram-v1) | [`WeightedLinearMatroidParity.timeBound`](Lean/PortEpochWeightedParityMain.lean) | [Guide](docs/VERIFICATION.md) · [Recorded checks](VERIFICATION.txt) |

Both projects use Lean 4.34.1. With Git, Bash, GNU coreutils and elan installed, run either command from the repository root in a fresh checkout.

```sh
(cd word-ram && bash replay.sh)   # Word RAM
bash replay.sh                    # Arithmetic RAM
```

The standalone r2 ZIP contains only the Word RAM project. Run `bash replay.sh` in its extracted directory. The technical note on `main` includes the simulation lemma and amortized cost table added after the release.

The [r2 verification record](word-ram/final-checks.txt) reports a source build of all 4,210 modules and a successful kernel check of the entry module. A separate corrected build passed `leanchecker --fresh WordCPUMain`. The main theorem reports only `propext`, `Classical.choice` and `Quot.sound` as axioms.

## Open questions

- Can the endpoint $O(mn^{5/2})$ be attained?
- How does the cost change if the field grows with the input or the weights have arbitrary bit length?
- Can the flat RAM simulation itself be verified in Lean?

## References and provenance

Satoru Iwata and Yusuke Kobayashi. [A Weighted Linear Matroid Parity Algorithm](https://arxiv.org/abs/1905.13371). STOC 2017.

The arithmetic-RAM algorithm and its formal proof were developed with AI assistance. See the [original Japanese overview](PROOF-OVERVIEW.ja.md) and [upstream provenance](word-ram/LICENSES/OAI-ORIGIN) for the bundled matrix-exponent sources.
