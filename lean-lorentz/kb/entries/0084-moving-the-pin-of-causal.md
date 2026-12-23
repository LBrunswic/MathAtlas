---
id: 0084
title: "Moving the pin of lean-causal"
kind: pattern
created: 2026-12-23
---
- Set `rev` in `lakefile.toml`, then `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update Causal`: mathlib's post-update hook runs at every `lake update`, and without the variable it fetches the cache.
- The url is the local repository: a commit of `main` that is not pushed can be pinned.
- Dump the environment before and after, and compare (`campaign/T-lor-gluing-bump/scratch/`: `Dump.lean`, `dump_cmp.py`). A type with the same text can still mean something else: `causal_defs.py` lists the definitions of lean-causal that changed and are used in a type here.
- A new `Causal.Causality` needs its field `glues`: prove it on the precausality first (`Causal.Precausality.glues_of_curves`), as `TimeOrientation.precausality_glues` and `fieldLinesPre_glues`.
