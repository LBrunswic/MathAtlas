---
id: 0082
title: "Many maximal developments of the same data, by Zorn's lemma and a crossing"
kind: pattern
created: 2026-12-23
---
- `WaveData.IsGHD.exists_isMaximalGHD` (`Lorentz/BornInfeldMghds/Zorn.lean`): for a subluminal equation and `S` connected and acausal for Minkowski's metric, a GHD is contained in a maximal one. Zorn's lemma: nothing is known of the maximal one but that it extends the given one.
- To prove two maximal developments distinct, do not compare domains. Find two smaller GHDs that take different values at a common point: every extension of the first differs there from every extension of the second, and the domains are then different too, by Theorem 4.64 on the common domain.
- An infinite family, two by two different: compare `n < m` only, and choose the parameter `n + 1` after the witness of step `n` (`IsBump.exists_family`).
- New regions of the plane `(ρ, σ)`: a past set in `V_a` and one in `V_b`, separated, have a region as union (`IsBump.isGHDRegion_union`). Near the level `η_min` the separation holds off the point of contact, on one side is enough (`IsBump.exists_sep_left`, `exists_sep_right`).
- One datum for all the regions: `IsGHDRegion.exists_developments`. A larger region gives an extension: `IsGHDRegion.lt_of_lt`.
