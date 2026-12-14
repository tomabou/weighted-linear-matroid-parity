# A four-column example

Work over the rationals. Let the four columns be

```text
a1 = (1, 0)    a2 = (0, 1)    a3 = (1, 1)    a4 = (1, 2)
```

Partition them into `P = {a1,a2}` and `Q = {a3,a4}), with weights 5 and 2. Both pairs form bases (their determinants are 1), so the minimum-weight parity basis is `Q`, of weight 2. An ordinary basis that mixes one column from each pair is not a permissible answer.

For an infeasible case, replace the columns by `(1,0), (2,0), (0,1), (0,2)`, leaving the pairing unchanged. The full matrix still has row rank 2. Each individual pair is dependent, and selecting both pairs gives too many columns to be a basis, so no parity basis exists.

These are worked examples of the specification, not execution tests or benchmarks.
