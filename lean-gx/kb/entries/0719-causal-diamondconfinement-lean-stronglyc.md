---
id: 0719
title: Causal/DiamondConfinement.lean (StronglyCausalOn) has no olean in lean-gx's .lake at the p
kind: pattern
created: 2026-12-04
---
Found by T-bbs-sc-escape. Causal/DiamondConfinement.lean (StronglyCausalOn) can be imported in GX/BTZ and GX/Lorentz since the pin 337f2ca4; StrongCausalEscape has StronglyCausalOn unfolded, which is the same by Iff.rfl (identical to GX.E0AbsMax.StronglyCausalOn).
