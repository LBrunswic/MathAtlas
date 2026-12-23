---
id: 0354
title: "Moving a declaration to a module with fewer imports can change its type; rebuilding a constructor on its precausality does not"
kind: pitfall
created: 2026-12-23
---
- A declaration moved to a module with fewer mathlib imports can change type by its instance path alone
  (`mem_of_le_sup_of_disjoint`: the order of `Set M`). Compare type hashes; importing the mathlib module of the
  old path restores it.
- A `Causality` rebuilt with `toPrecausality := C.toPrecausality.foo` stays definitionally equal to its
  field-by-field form: seven rebuilt constructors broke no downstream proof. Only `rw` inside the definition's own
  openness clauses needed a `change`.
