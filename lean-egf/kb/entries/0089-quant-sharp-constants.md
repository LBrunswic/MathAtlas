---
id: 0089
title: The worked constants on T^2 at the sharp gaps 1807/94400 and (3 - 2 sqrt 2)/4, old and new
kind: pattern
created: 2026-12-23
---
Found by T-egf-quant-sharp-constants (EGF/Quant/SharpConstants.lean) and its audits (AUDIT-2: the file clean).
- To re-instantiate the T^2 numbers at a new uniform gap g: prove HasUniformTorusGap hA g; HasUniformTorusGap.{hasQuantRate, quantitative_universality, worked, green} give uniform weights, and TorusPreservingClass/TorusEdgeLogits/TorusNearUniform.hasWorkedSampler give the classes from one numeric inequality c^k (EGF/Quant/SharpConstants.lean).
- rcases with `-` on an existential witness also clears every later hypothesis that depends on it: bind it to `_`.
