# Reproducing the proof

The repository targets Lean 4.34.1 and pins Mathlib by commit in [lakefile.toml](../lakefile.toml). The first build needs access to the pinned dependency and a Linux-style shell (for example Linux or WSL) with Lean/Elan, Git, and GNU core utilities installed.

From the repository root:

```bash
./replay.sh
```

The script verifies the source checksums, builds with Lake, then runs the kernel replayer on each bundled module. A clean build of this full source tree has not yet been independently verified. The separately recorded kernel replay of the top-level theorem succeeded on the compiled dependency graph. See [VERIFICATION.txt](../VERIFICATION.txt).

If the project already builds on your machine and you want just the entry-point check:

```bash
lake env lean Lean/PortEpochWeightedParityMain.lean
lake env leanchecker -v PortEpochWeightedParityMain
```

The entry point prints the theorem's axiom dependencies. The first command checks its source in the Lake environment; the second replays the compiled module.
