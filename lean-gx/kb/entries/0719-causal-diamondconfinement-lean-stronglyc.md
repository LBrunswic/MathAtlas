---
id: 0719
title: Causal/DiamondConfinement.lean (StronglyCausalOn) has no olean in lean-gx's .lake at the p
kind: pattern
created: 2026-12-04
---
Found by T-bbs-sc-escape. Causal/DiamondConfinement.lean (StronglyCausalOn) has no olean in lean-gx's .lake at the pin, so a lean-gx module cannot import it without triggering a build of a lean-causal module; state StronglyCausalOn unfolded (identical to GX.E0AbsMax.StronglyCausalOn).
