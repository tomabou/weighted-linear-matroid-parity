# Weighted linear matroid parity in $O_\varepsilon(mn^{5/2+\varepsilon})$ arithmetic instructions

*A technical note on the Lean theorem [WeightedLinearMatroidParity.timeBound](../Lean/PortEpochWeightedParityMain.lean)*

## Abstract

Given a full-row-rank matrix with columns partitioned into weighted pairs, find a minimum-cost basis made of whole pairs, or report that none exists. For every fixed $\varepsilon>0$, the theorem gives a deterministic arithmetic RAM program using $O_\varepsilon(mn^{5/2+\varepsilon})$ instructions, where $m$ counts rows and $n$ counts columns. The same finite program works across input sizes and admissible fields and weight domains. The proof separates two questions: why a terminal state is optimal, and why the program reaches one within budget. An exchange minor and odd cuts answer the first. For the second, the program buffers matrix updates and charges the work of each branch to changes in a bounded execution log. The exponent comes from balancing roughly $\sqrt n$ rectangular rebuilds per augmentation against roughly $n^2$ queries and related operations at cost $O(\sqrt n)$ each.

## 1. Problem and context

Write $A\in F^{m\times n}$, $n=2g$, and let $e_i=(2i,2i+1)$ for $0\le i<g$. Each pair has a cost $c_i$. For a collection $B$ of pairs, let $V(B)$ be its endpoints and $c(B)$ the sum of its pair costs. We seek

$$
\min_B c(B)\quad\text{subject to}\quad
|V(B)|=m,\qquad A_{:,V(B)}\text{ invertible}.
$$

Full row rank guarantees an ordinary basis, not a paired one. For example, the two pairs $(u,u)$ and $(v,v)$ span a plane if $u,v$ are independent, yet neither pair is a basis. Conversely, taking each edge of a graph to the pair of coordinate vectors at its endpoints makes a paired basis exactly a perfect matching, provided there are no isolated vertices.

[Iwata and Kobayashi](https://arxiv.org/abs/1905.13371) give a deterministic polynomial-time algorithm for weighted linear matroid parity. Their analysis gives $O(n^3m)$ time over a finite field of fixed order (see [§11](https://arxiv.org/pdf/1905.13371)). For $m=\Theta(n)$, the exponent in the present arithmetic model is $7/2+\varepsilon$ rather than $4$. These are exponents in the respective analyses, not a like-for-like benchmark or a claim about the best prior bound. [Hamada and Iwata](https://arxiv.org/abs/2610.03030) study shortest augmenting paths in the **unweighted** problem. Here we allow a linear number of augmentations in the rank. We control the work *within* an augmentation rather than assuming that a cost-improving exchange is short.

## 2. The formal statement

**Theorem.** For each positive integer $k$, there exist a finite program $p_k$ and a positive integer $C_k$ such that on every legal input, the program returns a correct answer in $t$ instructions with

$$
t^{2k}\le (C_k m)^{2k}n^{5k+2}. \tag{1}
$$

The theorem statement in Lean is short because the quantifiers and the execution semantics live in [FiveMachine.lean](../Lean/FiveMachine.lean):

~~~lean
theorem timeBound : FiveMachine.Goal :=
  PortEpochBandImplemented.withRecipe PortEpochBandOfficial.recipe
~~~

Read §2 against the following definitions:

- **Input.** [ParityCode.Input.Legal](../Lean/ParityCode.lean) requires $0<m\le n$ and the existence of a basis drawn from the columns. The program starts with the dimensions $m,g$, not a supplied basis. Odd $m$ implies infeasibility.
- **Scalars.** The field has decidable equality. Prices form a linearly ordered additive integer module with the specified decidable operations, a positive unit and exact halving: $h(x)+h(x)=x$. For example, rational prices work. Integer costs may be embedded in the rationals; the integers alone do not support this halving operation. Halving is on prices, not on field elements.
- **Program.** [ParityCode.Inst and decode](../Lean/ParityCode.lean) define instructions for indexed memory, control flow, scalar arithmetic, comparisons, input and output. Input reads are bounds-checked, and inversion of zero aborts. There is no primitive determinant, matrix multiplication or optimization instruction.
- **Output.** [ParityEnumerate.Correct](../Lean/ParityEnumerate.lean) specifies a minimum paired basis for a successful selection and universal infeasibility for a negative answer. [FiveMachine.Solved](../Lean/FiveMachine.lean) requires an actual return with this specification. An abort or exhausted run cannot serve as the negative answer.

The order of quantifiers matters. The program and constant may depend on $k$, but they precede the field, price structure, dimensions and input. The theorem is not a family of advice tables indexed by $n$.

## 3. Correctness: from a search state to optimality

### 3.1 Starting without a paired basis

For even $m$, [ParityPad](../Lean/ParityPad.lean) appends an identity matrix and pairs its columns consecutively. If $L=\sum_i |c_i|$, each added pair has penalty $2L+u$, where $u>0$ is the price unit. The added pairs alone give a feasible basis. An original feasible basis costs at most $L$, whereas any basis using an added pair costs at least $-L+(2L+u)>L$. Consequently the optimum of the padded instance decides feasibility of the original instance.

The search uses a second, distinct device. [SinglePortStart](../Lean/SinglePortStart.lean) adds pairs consisting of a coordinate vector and a zero column. The coordinate vectors give an initial ordinary basis with one endpoint per such pair. No independent full-pair solution can contain a zero column. These starting pairs therefore disappear from any terminal paired basis. Neither kind of added input column should be confused with the temporary dummy rows and columns used to represent contractions below.

### 3.2 An exchange certificate

The core of [TerminalOddCertificate](../Lean/TerminalOddCertificate.lean) can be read without the search implementation. Let $B$ be the proposed paired basis of the extended instance. A matrix $M$ represents exchanges, with dummy rows $D$ and dummy columns $E$; eliminating the dummy block recovers the ordinary basis coordinates. The certificate supplies endpoint prices $a$ and cut weights $q_j\ge0$ satisfying:

1. Each cut keeps the endpoints of each instance pair together and contains an odd number of dummy endpoints.
2. The sum of the endpoint prices of a pair $e$ is $-c_e$ on $B$ and $+c_e$ off $B$.
3. Whenever $M_{xy}\ne0$, the sum of the weights of cuts separating $x,y$ is at most $a_x+a_y$.
4. The total price on dummy endpoints is $\sum_j q_j$.

**Why this suffices.** Write a competing basis as $H\cup Y$, where $B=H\cup X$ and $Y$ is disjoint from $B$. The representation and feasibility of the competitor give a nonsingular minor on rows $V(X)\cup D$ and columns $V(Y)\cup E$ (`exchange_minor`). A nonzero determinant term pairs the two sides through nonzero entries. Each cut contains an odd number of the matched endpoints: the real pairs contribute evenly, the dummies oddly. At least one matched edge therefore crosses each cut. Summing the support inequalities gives

$$
\sum_j q_j \le \sum_{xy\ \mathrm{matched}}(a_x+a_y)
= -c(X)+c(Y)+\sum_j q_j .
$$

Canceling the dummy payment yields $c(X)\le c(Y)$, as formalized by `exchange_price`. This uses a single aggregate payment, not a bijection between cuts and dummy pairs. [TerminalOddCheck.sound](../Lean/TerminalOddCheck.lean) connects the finite checks to minimum cost. The certificate is an internal proof witness; the public program returns the answer, not a certificate file.

### 3.3 How the machine reaches the certificate

The search maintains basis coordinates, price constraints and active contractions. A successful augmentation lowers the residual count by two. Other events, including price changes and the release of a contraction, may leave that count unchanged. Two inductions are therefore necessary: progress in an execution log within a search, and progress in residual count across searches.

A delicate case is a simultaneous contact and release deadline. [PortChartRoundRelease](../Lean/PortChartRoundRelease.lean) records *which* cut was selected and the zero price after the update. The release must read the selected support, perform the matrix update, remove the cut and, if needed, re-establish a contraction using available slots. A proof that some equivalent abstract state exists would not establish that the next instruction sees it. [BoardChronicleBandHotAt](../Lean/BoardChronicleBandHotAt.lean) assembles the visit, continuation and jump to the restart address in the installed code. [PortEpochBandImplemented](../Lean/PortEpochBandImplemented.lean) supplies this branch to the general assembly argument.

## 4. Accounting for the actual execution

### 4.1 Buffered matrix updates

Set $N=64n$ and $b=\lceil\sqrt n\rceil$. The logical matrix in [FiveStore.eval](../Lean/FiveStore.lean) is a sparse transformation of a base matrix plus a sum of outer products. A single entry can be evaluated by inspecting the sparse part and the buffered factors. At a rebuild, the factors can be multiplied as a rectangular block, rather than expanding each outer product into a dense matrix when it arrives. Write $R$ for the instruction allowance for that rectangular kernel at the physical scale.

To see why this helps, suppose one instead spent $\Theta(N^2)$ on each of $\Theta(N)$ rank-one changes. That would already take cubic work per search. Buffering makes individual reads more expensive but reduces the number of dense rebuilds. The proof must count both, including rebuilds forced before a buffer fills.

### 4.2 A four-component bound

[PortBill](../Lean/PortBill.lean) gives the following exact ceiling and base prices. Here $d(N)=\lfloor\log_2(2N)\rfloor+2$ from [FiveIndexCost](../Lean/FiveIndexCost.lean).

| Accounting coordinate | Ceiling | Base price |
|---|---:|---:|
| Scan and query work | $60N^2$ | $b$ |
| Added factors | $4N$ | $Nb$ |
| Rebuilds | $\lfloor 4N/b\rfloor+3$ | $N^2+R$ |
| Index paths | $14N^2 d(N)$ | $1$ |

For example, the number $f$ of rebuilds satisfies $fb\le \text{added factors}+b\cdot\text{forced resets}$. The bound on forced resets is essential: merely dividing the volume of insertions by $b$ would miss them. Taking the dot product of the columns, `PortBill.price_limit` gives the explicit inequality

$$
\text{base charge}\le 2{,}000{,}000\bigl(n^2 b+(1+\lfloor n/b\rfloor)R\bigr). \tag{2}
$$

This number is **not** the final runtime constant. [PortFuel.scale](../Lean/PortFuel.lean) multiplies the base prices by a factor of the form $c(1+\lfloor\log_2 n\rfloor)^d$ for fixed $c,d$.

### 4.3 Why repeated branches do not get repeated allowances

[PortPrefix](../Lean/PortPrefix.lean) records the current execution prefix $v$. Write $T(v)$ for its full bill and $S(v)$ for the bill with $N^2$ initialization scans reserved. An internal transition from $v$ to $w$ is charged $S(w)-S(v)$; the transition completing the search is charged $T(w)-S(v)$. For successive prefixes $v_0,\ldots,v_\ell$, the charges telescope to $T(v_\ell)-S(v_0)$. The componentwise monotonicity lemmas matter because the implementation uses natural-number subtraction.

The proof in [PortResidual.Search.rest](../Lean/PortResidual.lean) joins actual instruction segments. Each internal continuation strictly increases log size and decreases the remaining scan allowance, even if prices did not move. A support read and a later re-read must both be accounted for. A rebuild is paid from the change in the reset counter, not by claiming the whole initialization allowance again.

`Search.phase` takes a boundary of residual count $r+2$ to one of count $r$. `Search.phases` bounds the remaining work at an even boundary $r$ by $(r/2)$ times a period bound. The first augmentation and final output are also charged. This yields $O(m)$ periods in total.

## 5. From rectangular multiplication to the exponent

The rectangular estimate is an input to the *assembly lemma*, not an extra hypothesis of the main theorem. [TensorSeedOAI](../Lean/TensorSeedOAI.lean) uses the bundled [integral rank witness](../Lean/OAI/LinearAlgebra/MatrixExponent/Integral/UpperBound.lean). Integer coefficient identities can be interpreted in the input field without dividing by a characteristic-dependent scalar. [TensorOfficial.integral](../Lean/TensorOfficial.lean) supplies a rectangular and a square result; [PortEpochBandOfficial.recipe](../Lean/PortEpochBandRecipe.lean) takes the rectangular component. For the selected recipe, [PortDispatchLedger.rate](../Lean/PortDispatchLedger.lean) gives a constant $C_0$ with

$$
R^{2k}\le C_0^{2k} n^{4k+1},\qquad R\le C_0 n^{2+1/(2k)}.
$$

Since $n\ge1$, we have $b\le 2\sqrt n$ and $1+\lfloor n/b\rfloor\le 2\sqrt n$. Substitution into (2) gives

$$
n^2b+(1+\lfloor n/b\rfloor)R
\le 2n^{5/2}+2C_0n^{5/2+1/(2k)}.
$$

For fixed $d,k$, $(1+\lfloor\log_2 n\rfloor)^d\le C_{d,k}n^{1/(2k)}$; see [FiveBoundLogs](../Lean/FiveBoundLogs.lean). Multiplying by the number of periods yields $t\le C_k m n^{5/2+1/k}$, equivalently (1). Given $\varepsilon>0$, choose an integer $k\ge1/\varepsilon$. This proves the advertised bound. Letting $k$ tend to infinity **does not** supply one program or one constant for $\varepsilon=0$.

## 6. Scope and a separate reduction

The cost measure is exact arithmetic RAM instructions. It does not bound bit growth, the cost of implementing exact arithmetic on a particular processor, or the cost of extracting a practical multiplication routine. The theorem states existence for each accuracy index. It makes no claim about practical crossover sizes.

**Maximum-weight independent pairs.** This variant does not require the selected columns to span. The following mathematical reduction is not the statement of `timeBound`. After removing dependent rows, let the rank be $r>0$. Form two copies $A\oplus A$, and for each coordinate $i$ add the pair $((e_i,0),(0,e_i))$. Give original pairs in the first copy their negated weights and all other pairs cost zero.

Every independent selection can be repeated in both copies and completed using identical coordinate vectors in each: the coordinate vectors span the quotient by the selected columns, so some subset is a quotient basis. Conversely, every paired basis projects to an independent selection of original pairs in the first copy, and its cost is exactly minus their weight. The new dimensions are $2r$ by $2n+2r$; for rank zero return the empty set. This argument explains the connection without attributing a separately compiled reduction to the Lean entry point.

## 7. How to audit the result

Start with [the entry point](../Lean/PortEpochWeightedParityMain.lean) and expand [Goal, On and Solved](../Lean/FiveMachine.lean). Then inspect the [output predicate](../Lean/ParityEnumerate.lean) and [instruction decoder](../Lean/ParityCode.lean) before reading the proof. To review the mathematics independently of program layout, begin with [the exchange argument](../Lean/TerminalOddCertificate.lean). To review the exponent, begin with [the bill](../Lean/PortBill.lean), [the residual recurrence](../Lean/PortResidual.lean) and [the kernel rate](../Lean/PortDispatchLedger.lean).

The [verification guide](VERIFICATION.md) describes replay. The [recorded result](../VERIFICATION.txt) lists `propext`, `Classical.choice` and `Quot.sound` for the main declaration. The [source provenance](../LICENSES/OAI-ORIGIN) identifies the bundled tensor dependency. This note is a guide to the formal development, not an independent proof of every search invariant.

