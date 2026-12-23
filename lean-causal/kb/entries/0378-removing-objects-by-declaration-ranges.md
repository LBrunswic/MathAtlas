---
id: 0378
title: "Removing objects from the library: read the users and the line ranges off the environment"
kind: pattern
created: 2026-12-23
---
T-abs-gluing-field removed 27 objects and their theorems, 390 declarations in 44 modules, and few proofs broke.

- `campaign/T-abs-gluing-field/scratch/Graph.lean` writes, for each declaration, its line range and what its type and
  proof use, compiler auxiliaries unfolded. The users outside the list to delete are the only repairs.
- A range starts at the docstring, not at a preceding `omit … in` or `variable … in`: take that line too.
- `example`s are not in the environment; the compiler finds them.
- Dropping a namespace (`NoGluing`) is safe once no stripped name is left in the library: compare the two lists first.
