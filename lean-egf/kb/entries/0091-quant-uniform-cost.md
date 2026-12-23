---
id: 0091
title: The cost of lambda-preserving weights: entry flux below, the clipped Green solution above, no log M
kind: pattern
created: 2026-12-23
---
Found by T-egf-quant-uniform-cost (EGF/Quant/UniformCost.lean).
- To be sampled in B the chain starts in B or enters it: count entries (entryFlux) instead of visits; 1 + (q-k)^2/(2E) + (q-k)/2 is never below the visit bound (equality at q = 1, E = k).
- Clip the Green solution instead of truncating the series: (G phi + m)^+ has defect (I - L)n, n = (G phi + m)^- the clipped part; for phi >= -A, m = AT + s, s > 0, r = L^T G phi, int n <= |r|_2^2/(4s): no log M.
- Defects by balance: prove F_init + F_out pi + N = F_term + F_out + N pi through densities, then sub_le_of_le_add gives both errors.
