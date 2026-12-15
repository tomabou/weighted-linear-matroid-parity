# A four-row example

This is a worked example of the specification, not a run of the formal machine. It separates “pick the cheapest pair” from “pick the cheapest feasible set of pairs.”

Work over $\mathbb F_3$, with the standard basis $e_1,\ldots,e_4$. The eight columns are grouped into four pairs:

| Pair | Columns | Integer weight |
|---|---|---:|
| A | $e_1,e_2$ | −5 |
| B | $e_1,e_3$ | −4 |
| C | $e_3,e_4$ | 4 |
| D | $e_2,e_4$ | 1 |

A parity basis must choose two pairs. Since all columns are unit vectors, the four selected columns form a basis exactly when their supports are disjoint. Thus the only feasible choices are:

| Feasible choice | Total weight |
|---|---:|
| A, C | −1 |
| B, D | **−3** |

The minimum is **B, D**, even though A has the cheapest individual weight. The weights are signed integers, not elements of $\mathbb F_3$.

## Full row rank, but no parity basis

Keep four rows and instead use the three pairs $(e_1,e_2)$, $(e_1,e_3)$ and $(e_1,e_4)$, with weight zero on each. All four unit vectors occur, so the whole matrix has rank four. Yet any two pairs share $e_1$, so any selection of two pairs has rank three. The correct result is **no parity basis**. This is why the theorem assumes full row rank without assuming that the required paired basis exists.

See the [main theorem](../Lean/WordCPUMain.lean) and [technical note](TECHNICAL-NOTE.md).
