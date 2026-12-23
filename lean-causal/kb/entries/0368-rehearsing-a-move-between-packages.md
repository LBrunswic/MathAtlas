---
id: 0368
title: "Rehearsing a hoist and the pin bump without touching .lake"
kind: pattern
created: 2026-12-23
---
- `cp -rs` the built oleans of lean-causal into a scratch LEAN_PATH entry, remove the links to be replaced (`lean -o` writes through a link), add the new modules under their future names, and compile edited copies of the consumer with `lean -o`. The entry must hold the whole root directory `Causal`: Lean resolves a root in the first entry that has it.
- To check that a moved declaration is unchanged, compare the hash of its type in both environments, the level parameters instantiated with fixed names. The order of the implicit binders is seen, the names of binders are not.
