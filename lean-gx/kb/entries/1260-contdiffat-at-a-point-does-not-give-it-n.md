---
id: 1260
title: ContDiffAt ℝ ∞ at a point does not give it near the point
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-cauchy-smooth. GX/Lorentz/SmoothGraph.lean, exists_graph_of_isSpacelikeSmooth. ContDiffAt.eventually asks n ≠ ∞. State the local lemmas with « ∀ᶠ w, ContDiffAt ℝ ∞ u w » or on an open set, and apply OpenPartialHomeomorph.contDiffAt_symm at every parameter where the differential is invertible, not at the centre only.
