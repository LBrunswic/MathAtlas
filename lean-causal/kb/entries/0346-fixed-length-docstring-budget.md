---
id: 0346
title: A fixed-length docstring rewrite is a character budget; CurvesExtend rebuilds 160 modules
kind: pitfall
created: 2026-11-28
---
A module cited by line elsewhere (CurvesExtend, SubArc, NestedConverse) is rewritten with no line added or removed: n lines of at most 100 characters, minus the prefixes. A long backticked name cannot cross a break and wastes up to its length there, so try the phrase variants with `textwrap` (`break_long_words=False`) before writing; if none fits, shorten the glue, never the names (T-abs-curves-extend-item-one). Editing `Causal.CurvesExtend` rebuilds about 160 strict modules and 7 scaffold modules (it is imported by `Causal.Ladder.Rules` and the generated Dual): about 2 min for `make -C lean-causal check` on `taskset -c 0-11`. A whole-library constant dump needs that full build first: `lake env lean` loads stale downstream oleans without complaint.
