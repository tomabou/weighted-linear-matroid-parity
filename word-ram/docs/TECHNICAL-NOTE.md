# Weighted linear matroid parity on a logarithmic-word RAM

*A technical note on [`Grid.deterministic_word_ram`](../Lean/WordCPUMain.lean)*

## Abstract

The [arithmetic-RAM algorithm](https://github.com/tomabou/weighted-linear-matroid-parity) for weighted linear matroid parity uses a perturbation to break ties. The [term $32^i$](../Lean/ParityPriceDigits.lean) alone needs $5i+1$ bits in binary. Charging one instruction for every comparison of such prices would leave the running time on a logarithmic-word RAM unresolved. The Lean proof described here represents primary prices by bounded integers and compares auxiliary digit vectors using block Gram matrices. For a fixed finite field and polynomially bounded signed integer weights, it establishes a deterministic running time of $O_{d,\varepsilon}(mn^{5/2+\varepsilon})$ for every $\varepsilon>0$. The result covers the execution from the input ROM to a minimum-weight paired basis or a report of infeasibility.

## 1. Problem and theorem

Let $A\in F^{m\times n}$ have full row rank, with $n=2g$. Pair $i$ consists of columns $2i$ and $2i+1$ and has integer weight $w_i$. Write $V(B)$ for the endpoints of a set of pairs $B$. The problem is

$$
\min_B \sum_{i\in B} w_i
\quad\text{subject to}\quad
|V(B)|=m,\qquad A_{:,V(B)}\text{ nonsingular}.
$$

The rank promise does not imply feasibility. For example, if $u,v$ are independent, the two pairs $(u,u)$ and $(v,v)$ span a plane but neither pair is a basis. The answer in this case must be negative. The [output specification](../Lean/ParityEnumerate.lean) requires infeasibility for **every** selection of pairs; an abort is not an answer.

**Theorem.** Fix $d\in\mathbb N$ and $\varepsilon>0$. There are a finite program, a word-width function $b$, and constants $C_w,C_t$ such that, for every finite field with decidable equality and every input as above with $|w_i|\le(n+2)^d$, the program finishes correctly at cost $t$ satisfying

$$
L(n)\le b(n)\le C_w L(n),\qquad
t\le C_t\max(1,m)\max(1,n)^{5/2+\varepsilon},
\qquad L(n)=1+\lfloor\log_2(n+2)\rfloor.
$$

This matches the arithmetic result’s exponent under narrower input assumptions. The exact statement is [`EpsilonUniform`](../Lean/WordCPUEpsilon.lean). The program and constants precede the field, dimensions, matrix and weights in the quantifiers. [`Full`](../Lean/WordSourceAll.lean) allows zero rows and otherwise requires [`Input.Legal`](../Lean/ParityCode.lean), including the existence of an ordinary column basis. No basis is supplied to the program. Preprocessing a redundant row representation lies outside this statement.

## 2. What counts as an instruction?

The [initial state](../Lean/WordCPUSource.lean) has the dimensions in registers, blank working tables and an empty output stream. The ROM contains the matrix and integer weights. The [rational input](../Lean/WordBootInput.lean) specifies the mathematical optimization problem; rational arithmetic is not a unit-cost instruction of the price processor.

The machine has two kinds of storage. [Ordinary instructions](../Lean/WordCPU.lean) manipulate indices and encoded field elements. The [field codec](../Lean/WordBootFiniteCodec.lean) uses $1+\lfloor\log_2|F|\rfloor$ bits per field element. Field operations have unit cost, so the interpretation as a logarithmic-word machine fixes $F$. This is not a bit-complexity bound for growing fields.

In the [integer machine](../Lean/WordRAM.lean), an unsigned index is below $2^b$ and a signed value has magnitude below $2^b$. A table address has a bank tag and three index fields. Arithmetic results must fit; quotient evaluation requires a nonzero divisor and exact divisibility. [`Native.Do` and `Native.Run`](../Lean/WordCPUStage.lean) charge internal evaluation steps, including addressing and loop iterations. For instance, preparing $s$ operands costs $6s+3$ for setup plus one instruction for dispatch. [`Run.unique`](../Lean/WordCPUUnique.lean) proves that two finishing runs from the same state agree on both output and cost.

### Simulation on a flat word RAM

Lean verifies the answer and charged instruction count for the same run of the formal machine. The following lemma and corollary give the transfer to a flat word RAM by a pen-and-paper proof.

**Lemma.** Fix a finite field $F$, a weight-bound degree $d$ and $\delta>0$. Let $P$ be the finite program from the construction for these parameters. On a promised input with $n$ columns, let $t$ be its charged cost and put $L=1+\lfloor\log_2(n+2)\rfloor$. A deterministic flat RAM with zero-initialized working memory and $\Theta(L)$-bit words can return the same output on the encoded input in

* $O(L+t)$ time with unit-cost integer division, or
* $O(L(1+t))$ time without division.

The common instruction set consists of loads, stores, comparisons, branches, addition, subtraction, multiplication, bitwise operations and shifts.

**Proof.** The [width construction](../Lean/WordBootWordLength.lean) gives $b=A+BL$ for fixed constants $A,B$. Count the bits of $n+2$ by repeated right shifts, then compute $b$ and the masks for the simulated indices. This takes $O(L)$ steps and requires no size-dependent advice.

Choose the target width $CL$ for a sufficiently large fixed $C$. Pack each table address into one word by concatenating a fixed tag identifying the region and bank with three $b$-bit indices. Pad unused fields with zeros. Distinct regions have distinct tags, so this encoding is injective and takes constant time. The width also accommodates signs, arithmetic intermediates and row-major matrix offsets $in+j$. Since $m\le n$ and the verified time bound is polynomial in $n+2$, even a pointer into a buffer of $t$ emitted pairs fits in one target word.

Read matrix entries and weights directly from the encoded input. For fixed $F$, field operations and conversion to a working encoding with zero represented by the all-zero word are fixed finite lookups. Thus the [cold state](../Lean/WordCPUSource.lean) takes only a constant number of writes for the dimensions and control state.

Compile each control location of $P$ to a fixed block. Preserve the [ordinary instructions](../Lean/WordCPU.lean) by masking indices to $b$ bits and implementing natural-number decrement as zero at zero. Expand each static `prepare` list into individual copies. Compile tests to branches that evaluate only the selected arm, and `fold` and `loop` to counted iterations with fixed temporary storage at each static nesting level.

With unit-cost division, induction on the [primitive evaluation and execution rules](../Lean/WordRAM.lean) shows that each block preserves the represented state and takes constant work per charged step. The rules charge each evaluated subexpression, loop initialization and every iteration. Sequencing simply concatenates blocks. The [whole-program rules](../Lean/WordCPUStage.lean) add the dispatch cost and sum successive charges, giving $O(t)$ work. Each emission prepends a pair to the formal output. Append pairs to the buffer instead, then traverse it backwards on success or discard it on infeasibility. Each emission is charged, so this costs $O(1+t)$ in total.

Finally, every certified quotient has a nonzero divisor and zero remainder. Without division, apply binary long division to the magnitudes and restore the sign. Each of at most $b$ iterations shifts in one bit, compares and conditionally subtracts. Before subtraction the remainder is less than twice the divisor magnitude, so one extra bit suffices. Each quotient therefore costs $O(b)=O(L)$ steps. Including initialization gives both bounds. $\square$

**Corollary (division-free running time).** For any $\varepsilon>0$, instantiate the [verified theorem](../Lean/WordCPUMain.lean) with $\delta=\varepsilon/2$. Since $L=O_\varepsilon(\max(1,n)^{\varepsilon/2})$, the division-free simulation runs in

$$
O_{F,d,\varepsilon}\!\left(\max(1,m)\max(1,n)^{5/2+\varepsilon}\right).
$$

## 3. Comparing prices without materializing the perturbation

A primary price difference decides the comparison unless it vanishes. For primary coordinates, the [lattice relation](../Lean/WordPriceAxis.lean) records an integer representing **twice** a coordinate. [`localBound` and `restartBound`](../Lean/WordPriceReach.lean) control reachable states and reentry after augmentation. With $W$ bounding the input magnitudes, [`WordSize.room`](../Lean/WordPriceWidth.lean) fits $32\,\mathrm{maxPrice}(A,W)$ in a magnitude width of $32(1+\lfloor\log_2(2n+W+32)\rfloor)$. This is one component of the [overall width calculation](../Lean/WordGlobalWidth.lean).

For a tie, the machine needs the sign of a signed digit combination. One must justify the digit representation *before* using a leading-digit test: cancellation and carries can invalidate such a test for arbitrary coefficients. [Relative sender heights](../Lean/WordRelative.lean) provide bounded differences, and [`radix_agrees`](../Lean/WordTags.lean) states the radix-32 sign rule when each digit of the **combination** lies in $[-31,31]$. Indeed, a leading unit at position $j$ contributes $32^j$ in magnitude, while all lower positions together contribute at most $31\sum_{i<j}32^i=32^j-1$.

Partition the coordinates into $r$ blocks of width at most $w$, most significant first. Let $v_i$ be stored vectors, and let $z=\sum_i a_i v_i$ be a query. For block $B$, store $G^B_{ij}=\langle v_i|_B,v_j|_B\rangle$. Then

$$
a^\top G^B a=\sum_{j\in B}z_j^2.
$$

This identity is evaluated **over the integers**, even in characteristic two. The sum vanishes exactly when the entire block vanishes. Skip zero blocks, inspect the first nonzero block for its leading digit, and return equality if all blocks vanish. For $s$ terms, [`scan_reads`](../Lean/WordGram.lean) bounds reads by $rs^2+ws$. With fixed $s$ and square-root blocking, this is square-root work. The [machine scan](../Lean/WordRAMScan.lean) also charges the work around those reads. For two terms its cost bound is $8+119r+43w$ ([`two_query_cost`](../Lean/WordAuditRate.lean)). [Initialization](../Lean/WordBasisInit.lean) and [registration of new vectors](../Lean/WordRAMInsert.lean) have separate costs.

## 4. From a local comparison to a complete search

The earlier arithmetic argument supplies the optimization invariant. At termination, a competing basis gives a nonsingular exchange minor. A nonzero determinant term matches its rows and columns through supported entries. Each odd cut must be crossed, so summing the price inequalities and cancelling the dummy contribution proves that the competitor cannot cost less. See [`exchange_minor` and `exchange_price`](../Lean/TerminalOddCertificate.lean). This argument says nothing about the cost of maintaining the machine representation.

A release of a contraction illustrates the extra proof obligation. The search must act on the selected key, update the matrix and price tables, and return to the correct instruction with a state that the next iteration can read. [`markedNative`](../Lean/WordLapseMarkedNative.lean) composes three executions in the **same program**:

1. [`fastLine`](../Lean/WordGrowFastLine.lean) prepares the selected key and the replies for its children.
2. [`fastToFlags`](../Lean/WordLapseFastFlags.lean) executes the release and establishes the post-release state, including the restored price representation.
3. [`PostFlags.resume`](../Lean/WordLapsePaid.lean) pays for the remaining matrix and index updates and restores the loop invariant.

The [installed code](../Lean/WordCPUBareArm.lean) must also preserve the output stream while searching. [`bareStationMove`](../Lean/WordCPUStationMove.lean) proves the required separation from output code. This discharges the last premise of the release implementation in [`installed_release`](../Lean/WordCPUMain.lean).

## 5. Accounting and the exponent

[Buffered matrix updates](../Lean/FiveStore.lean) let the search read a base matrix plus pending corrections and combine corrections in rectangular rebuilds. The price comparison bound alone would miss these rebuilds, table maintenance and search control. The [phase argument](../Lean/WordCPUWholeProgram.lean) charges a continuing phase by

$$
t_i+\Phi_{i+1}\le\Phi_i+R,
$$

where $R$ is a phase allowance and $\Phi_i$ is nonnegative credit. Initialization pays for the first credit. Summing cancels the intermediate credits; in the large even case there are $m/2-1$ phases after the initial step. [The dispatcher](../Lean/WordGaugePulseComplete.lean) also covers zero rows, odd rank and rank two.

### Amortized cost per phase

The two main tradeoffs are visible in the products below. A phase can afford quadratically many comparisons because each inspects only a square-root number of blocks or digits. Registering a vector costs more because it updates the Gram tables against existing vectors, but there are far fewer registrations.

Fix a positive integer $k$ and write $\eta=1/(2k)$. Here $\widetilde O$ suppresses powers of $\log(n+2)$. The first two rows cover the release operations counted by [`per_phase`](../Lean/WordAuditTick.lean). The matrix row covers the search from an empty update buffer. The last row covers reentry after a continuing phase, including its own matrix work.

| Operation | Calls per phase, at most | Instructions per call | Phase contribution | Lean bounds |
|---|---:|---:|---:|---|
| Two-term Gram comparison when opening a child | $O(n^2\log n)$ | $O(\sqrt n)$ | $O(n^{5/2}\log n)$ | [`quote`](../Lean/WordAuditTick.lean), [`two_query_cost`](../Lean/WordAuditRate.lean) |
| Register a new vector | $\widetilde O(n)$ | $\widetilde O(n^{3/2})$ | $\widetilde O(n^{5/2})$ | [`registrations`](../Lean/WordAuditTick.lean), [`register_ok` and `register_price`](../Lean/WordRAMInsert.lean) |
| Rebuild the buffered matrix | $O(\sqrt n)$ | $O(n^{2+\eta})$ | $O(n^{5/2+\eta})$ | [`phase`](../Lean/WordFieldPhase.lean), [`receipt` and `fee`](../Lean/WordFieldTariff.lean), [`rate`](../Lean/StencilRepeat.lean) |
| Reset search state and reenter | $1$ | $O(n^{5/2+\eta})$ | $O(n^{5/2+\eta})$ | [`restart` and `cap_power`](../Lean/WordGaugeDirectRate.lean), [`repairsPower`](../Lean/WordGaugePulseRate.lean) |

**Comparisons and registrations.** Let $G$ denote `grand u`. Then [`sizes`](../Lean/WordAuditScan.lean) gives $n/2\le G\le 2n$. A phase has at most $76G$ [event slots](../Lean/WordCPUSource.lean). Each opened child consumes a slot and needs at most $6G\,\mathrm{depth}(6G)$ probes. [Each probe](../Lean/WordRAMScan.lean) costs at most $8+119r+43w$ instructions for $r$ blocks of width $w$.

For registration, let $\ell$ bound the [tree depth](../Lean/FiveIndexCost.lean), the parameter `d` of `registrations`, the term count plus one and the number of stored labels divided by $G$. The allowance is at most $8+6\ell$ registrations per slot, each costing at most $208Gs\ell^2$ for $s=\lfloor\sqrt G\rfloor+1$. With polylogarithmic $\ell$, [`planned_rate` and `actual_phase_subledger`](../Lean/WordAuditRate.lean) bound these charges, including dense passes, by $299060G^2s\ell^3$.

**Rebuilds and resets.** With buffer capacity $B=\lceil\sqrt n\rceil$, the search satisfies $jB+q_{\rm end}\le 56G$, where $j$ counts rebuilds and $q_{\rm end}$ counts pending factors. Thus each full batch pays for one rectangular multiplication and its refresh. [`amortize`](../Lean/WordFieldBank.lean) carries the credit for a partial batch between operations.

At the phase boundary, the [directory reset](../Lean/WordClockRestartPhase.lean) alone costs at most $710000(64n+1)^2$. It is part of the last row, which also pays for the work needed to resume the search.

The table isolates the main costs. For the complete bound, [`roundPower`](../Lean/WordGaugePulseRate.lean) combines search, boundary work and repairs at the same $k$, including control and maintenance outside the comparison counts. It bounds the phase allowance by $O(n^{5/2+\eta})$ without an extra logarithmic factor. Summing over $O(m)$ phases and including initialization gives the [fixed-program bound](../Lean/WordCPUUniform.lean)

$$
t^{2k}\le (C\max(1,m))^{2k}\max(1,n)^{5k+1}.
$$

Taking the $2k$-th root gives $5/2+1/(2k)$. [Choosing $k$](../Lean/WordCPURealEnvelope.lean) with $1/(2k)\le\varepsilon$ gives the theorem. This does not yield the endpoint $5/2$ or an exponent below it.

## 6. Audit

Start with [the theorem](../Lean/WordCPUMain.lean), then expand [its specification](../Lean/WordCPUEpsilon.lean). The recorded [final checks](../final-checks.txt) list only `propext`, `Classical.choice` and `Quot.sound` for the main theorem. All project sources were compiled in a clean project tree using pinned external dependencies, and the entry module passed kernel replay there. A separate `--fresh` check replayed the imported environment from corrected build objects. Run [`bash replay.sh`](../replay.sh) from the repository root to rebuild and check the entry module. The script's `--all` option requests a separate kernel check for every listed project module.

The theorem concerns the formal machine and its cost semantics. It is not a verified translation to a physical instruction set, a measured running time, or a claim that the constants are practical.
