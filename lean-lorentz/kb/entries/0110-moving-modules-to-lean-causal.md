---
id: 0110
title: "Moving modules to lean-causal: keep the names by `export`, and compare all the constants"
kind: pattern
created: 2026-12-28
---
- In lean-causal the text goes inside `namespace Causal`. Here one module without proofs keeps the old names: `namespace ODE; export Causal.ODE (flow …); end ODE` (`Lorentz/OdeDependence/Names.lean`). Add `casesOn rec recOn` for each structure. Delete the old modules and bump the pin in one commit: two copies and `open Causal` give ambiguous names.
- An exported name is an alias, not a constant. `simp`, `rw`, `unfold`, `cases` and `open Causal ODE` work with it, and `hf.exists_localFlow` finds an alias in the namespace of the type of `hf`. But dot notation on a term of a moved structure looks in the namespace of the constant: a new `h.foo` must be declared as `Causal.ODE.IsUnitCurve.foo`.
- To compare: go through `env.header.moduleData`, not `env.constants`, and keep the internal and private names: 12228 constants here, of which 8060 are not internal (counted by module; `mem_maximalAtlas_of_contMDiffOn` is in two). Drop the component `Causal` from the constants of the moved modules, in types and values.
- The state before, when its `.olean` files are gone: `git archive HEAD` in a directory outside the hub, and `lean -o` module by module with that directory first in `LEAN_PATH`. About twenty minutes for 469 modules on twelve cores. No worktree, and `.lake` is only read.
- Lake does not delete the `.olean` of a deleted module: an import of it still works under `lake env lean`, but the source is gone and `lake build` cannot build it. Remove the files by hand.
