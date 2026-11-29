---
id: 0450
title: To restrict the relational Dominates to an open W, use mem_nhds_subtype to get a neighbour
kind: pattern
created: 2026-11-29
---
Found by T-bbs-s6-stablecausal. To restrict the relational Dominates to an open W, use mem_nhds_subtype to get a neighbourhood t of x in M. Apply Dominates to t ∩ W. Pull the resulting U back to Opens W, and use Causal.imageOpens_eq_inf to identify its image with U (GX.Dominates.restrict).
