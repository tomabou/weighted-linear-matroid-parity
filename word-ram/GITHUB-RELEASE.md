# GitHub release draft

## Title

Deterministic weighted linear matroid parity on a word RAM, verified in Lean

## Repository description

A Lean 4 proof of deterministic $O_\varepsilon(mn^{5/2+\varepsilon})$ time for minimum-weight parity bases over fixed finite fields on a logarithmic-word RAM.

## Release notes

This artifact formalizes a deterministic word-RAM algorithm for weighted linear matroid parity. Given a full-row-rank $m\times n$ matrix over a fixed finite field, with columns partitioned into weighted pairs, it returns a minimum-weight parity basis or correctly reports that none exists. For every fixed $\varepsilon>0$ and polynomial bound on the magnitudes of the signed integer weights, the program runs in $O_\varepsilon(mn^{5/2+\varepsilon})$ steps in the formal machine model and uses $\Theta(\log(n+2))$-bit words.

The result matches the exponent of the earlier arithmetic-RAM formalization under a different cost model. Here the theorem gives a finite program before the input is chosen, specifies the machine-word width, and certifies correctness and time on the same run. It is not an $\varepsilon=0$ claim, a strictly smaller exponent, or a performance benchmark.

Start with the README, then see [the main theorem](Lean/WordCPUMain.lean), [the technical note](docs/TECHNICAL-NOTE.md), and [the verification record](final-checks.txt). All 4,210 project modules built from source. The entry module passed `leanchecker` against that build. A separate `--fresh` run replayed all imported declarations from corrected build objects. This revision updates three proof call sites to the current field-gate interface without changing the theorem statement.

## Optional reference from the existing repository

If this project is placed in a `word-ram/` subdirectory of the existing repository, this section can be added to its top-level README after the arithmetic-RAM result:

```markdown
> **Word-RAM follow-up.** For fixed finite fields and polynomially bounded integer weights, the [Word-RAM formalization](word-ram/README.md) proves the same $O_\varepsilon(mn^{5/2+\varepsilon})$ exponent with logarithmic word width. See [the main Lean theorem](word-ram/Lean/WordCPUMain.lean).
```

Only insert that section after the relative links exist. For a separate repository or branch, replace the links with the actual public URLs after publication.
