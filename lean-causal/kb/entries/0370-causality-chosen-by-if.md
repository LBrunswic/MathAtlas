---
id: 0370
title: "A causality chosen by `if` among causalities that glue inherits the field"
kind: pattern
created: 2026-12-23
---
`cauSep u` (`Causal.Ers482RestartSeparation`) is `if … then timelikeLine else spacelikeLine`: the definition stays.

- Its precausality is the same `if` on the precausalities. The two are equal after `split_ifs <;> rfl`, not by `rfl`.
- Do not rebuild it with `toPrecausality :=`: its equations `cauSep u = timelikeLine` are `if_pos`.
- For a family indexed by `Bool` see kb/0361.
