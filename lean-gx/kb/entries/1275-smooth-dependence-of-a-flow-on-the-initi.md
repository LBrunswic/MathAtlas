---
id: 1275
title: Smooth dependence of a flow on the initial point: ParticleSplitting.IsLocFlow.contDiffAt
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-lens-foliation. Mathlib fabf563a has the local flow continuous in the initial point (Picard–Lindelöf), not C^∞. GX.ParticleSplitting.IsLocFlow.contDiffAt (GX/Lorentz/ParticleSplitting.lean) gives, for a C^∞ field on a Banach space in Type, a local flow C^n at (x₀, 0) in the point and the time, for every finite n. The derivative is by Gronwall (hasFDerivAt_flow_aux); then the differential of the flow is the flow of the frame field (f, Df ∘ A), and the order is raised by induction over all the spaces. ContDiffAt at order ∞ is not an open condition in mathlib: make an open-closed argument at each finite n, then contDiffAt_infty.
