---
id: 1341
title: To speak of Cauchy surfaces or inextendible curves in a spacetime with an interaction, use GX.CollisionCauchy.IsCauchySurfaceV and leCausality
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s6-collision-cauchy. IsCauchySurfaceFor asks a Causality of record; in a causal, Hausdorff spacetime with a non-isolated interaction there is none, because the constant curve at the interaction is time-like (IsCollisionChart.causality_false). IsCauchySurfaceV is l.2451 with the curves IsCurveV, and is IsCauchySurfaceFor without interaction, κ ≤ 0 (isCauchySurfaceV_iff). For proofs, leCausality A has the causal relation of A and an empty chronology: it is a Causality, causally arc-connected, and its inextensible curves are the maximal causal curves of A (inextensible_iff), so the lemmas of GX.CauchyTrap apply.
