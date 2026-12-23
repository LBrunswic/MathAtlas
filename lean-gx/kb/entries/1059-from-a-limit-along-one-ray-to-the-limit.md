---
id: 1059
title: From a limit along one ray to the limit of the whole half-leaf: tail_of_ray, or futureEnd_of_mem_closure at a regular photon
kind: pattern
created: 2026-12-23
---
Found by T-bbs-pospos-leaf-closure. An increasing ray c with Φ ∘ c → y does not by itself say that the half-leaf converges to y. If c is continuous and y is not in the range of the continuous Φ, use GX.PosposLeafClosure.tail_of_ray: it asks that the order be transitive and total above the base point, that each order interval from it lie in a compact set, and that an order interval between two points of a connected set K of the region lie in K. If y is a regular photon in the closure of the half-leaf, no continuity is needed: GX.LeafEndsRegular.futureEnd_of_mem_closure (pastEnd_of_mem_closure), then ConvergesTo.eventually. The first is for the apices x̄, ȳ, the second for the regular photons.
