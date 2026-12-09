---
id: 0039
title: A scaffold module can clash with the strict library, and the gate does not sweep it
kind: pitfall
created: 2026-12-09
---
Found by T-egf-spectral-gap-so3 and its audit.
- A scaffold module that imports only part of `EGF` compiles with a duplicate name (`EGF.so3Pair`
  and `so3Pair_dense` live in `EGF.FamiliesOfRecord`); the clash surfaces only at graduation. Grep
  the whole `EGF/` for every new name, or typecheck a scratch file with `import EGF` and
  `import EGFScaffold.<Module>` together.
- `scripts/AxiomSweep.lean` sweeps only the modules the scaffold root imports (`EGFScaffold.Basic`):
  sweep a new scaffold module by hand (`#print axioms`) before reporting.
