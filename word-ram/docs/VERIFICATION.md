# Reproducing the Word-RAM proof

The entry point is [WordCPUMain.lean](../Lean/WordCPUMain.lean), declaration
`WordAudit.Clock.Agenda.Send.High.Grid.deterministic_word_ram`.
Read [EpsilonUniform](../Lean/WordCPUEpsilon.lean) for the quantifiers,
[Full](../Lean/WordSourceAll.lean) and [Input.Legal](../Lean/ParityCode.lean)
for the input promise, and [Correct](../Lean/ParityEnumerate.lean) for the
two possible outcomes. The statement concerns minimum-weight parity **bases**
on full-row-rank representations, including the zero-row case. It does not
assert a running time for reducing an arbitrary redundant-row representation.

## Build from a clean tree

Use a fresh checkout without a pre-existing project `.lake/build` directory.
The commands below assume Linux, Bash, GNU coreutils, Git and elan. Run them
from the directory containing [lakefile.toml](../lakefile.toml).

```sh
sha256sum --quiet -c sources.sha256
lean --version
lake exe cache get
bash replay.sh
```

[lean-toolchain](../lean-toolchain) selects Lean 4.34.1.
[lake-manifest.json](../lake-manifest.json) pins Mathlib and its transitive
dependencies. Mathlib is pinned to
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The optional cache command
fetches dependency artifacts, not the project proofs. Network access may be
needed to obtain the toolchain and dependencies. Do not run `lake update`
for a reproduction: that can change the resolved package versions.

[replay.sh](../replay.sh) checks the hashes and runs `lake --rehash build`.
The Lake project treats warnings as errors. It then checks the entry source
again and invokes Lean's kernel checker on the resulting module:

```sh
lake env lean -R Lean -j1 -DwarningAsError=true Lean/WordCPUMain.lean
lake env leanchecker -v WordCPUMain
```

The expected axiom report for the main declaration lists exactly
`propext`, `Classical.choice` and `Quot.sound`. A successful checker exits
with status 0. `leanchecker` is a separate replay using Lean's own kernel,
not an independently implemented proof assistant.

## Stronger replay options

* `bash replay.sh --fresh` also asks `leanchecker --fresh WordCPUMain` to replay
  all constants in the imported environment into an empty kernel environment.
  This can require substantial memory. It is **not** a substitute for compiling
  the sources from a clean tree.
* `bash replay.sh --all` instead invokes the checker separately for every
  project module in [modules.txt](../modules.txt), against its imports. This
  can be much slower than checking the final module.
* To reduce parallelism on a memory-limited machine, use
  `LEAN_NUM_THREADS=1 bash replay.sh`. For a genuinely clean rebuild, start
  in a new checkout; `--rehash` alone does not force every file to recompile.

## What was checked before packaging

[final-checks.txt](../final-checks.txt) records two separate checks:

1. All 4,210 Lean modules were built from source with warnings treated as
   errors. The project build directory started empty. External packages used
   a cache checked against all nine Git revisions in the manifest. After a
   time limit the build resumed in the same directory, keeping only work
   generated in that checkout. The entry module was elaborated again and
   `leanchecker -v WordCPUMain` passed against those newly built imports.
2. Separately, `leanchecker -v --fresh WordCPUMain` passed on an existing
   build with the three corrected proof modules recompiled. This checks all
   imported declarations in an empty kernel environment, not just the last
   theorem. This second check did not use the objects from the clean build.

Revision 2 updates the callers in [WordGiftFuseCharge](../Lean/WordGiftFuseCharge.lean),
[WordGiftLiteDispatch](../Lean/WordGiftLiteDispatch.lean) and
[WordGiftMotion](../Lean/WordGiftMotion.lean) to match the interface of
[WordFieldOne](../Lean/WordFieldOne.lean). The attachment call supplies the
existing freshness and plan proofs. The three files select the safety proof
from the stronger conjunction returned by the updated interface. Neither
the main statement nor its input or cost model changed.

[imports.tsv](../imports.tsv) lists direct imports, excluding implicit Init.
[external.txt](../external.txt) lists external modules referenced directly.
[sources.sha256](../sources.sha256) covers all Lean files, toolchain and Lake
configuration, replay script, module lists, license notices and the recorded
check log. It deliberately excludes the README and explanatory documents.
The hashes detect changes relative to this manifest, not authorship.

The sources under [Lean/OAI](../Lean/OAI/) carry the
[upstream license](../LICENSES/OAI-Apache-2.0.txt); see
[provenance](../LICENSES/OAI-ORIGIN). That notice applies to the bundled
upstream sources, not automatically to the rest of this repository.
