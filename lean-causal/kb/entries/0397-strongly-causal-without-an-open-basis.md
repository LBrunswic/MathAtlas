---
id: 0397
title: "Strongly causal without an open causally convex basis: the lanes; and why a closed causal relation excludes it"
kind: pattern
created: 2026-12-24
---
`Causal.StronglyCausalOpen`, `Causal.StronglyCausalOpen.Lanes`.

**When the open form holds.** `StronglyCausal.stronglyCausalOpen_of_isClosed_le`: strongly causal, `≤_M` closed, `M` locally compact
and Hausdorff. Take a compact causally convex neighbourhood `H` of `p`; cut the compact set `H ∖ interior H` into `G₁` (no point after
`p`) and `G₂` (no point before `p`); `interior H ∖ (J⁻(G₁) ∪ J⁺(G₂))` is open and causally convex. So globally hyperbolic and
tarentin give it on a Hausdorff space (`GloballyHyperbolic.stronglyCausalOpen_of_tarentin`), and `causal_ladder` knows it. Do not ask
`CausallyOpen` for it (`GloballyHyperbolic.stronglyCausalOpen` does).

**When it fails.** `laneCausality`, arcs on the whole plane: globally hyperbolic, with a time function, strongly causal, not in the open
form. The arc through the next point of a lane ends arbitrarily near the landing over the previous one, so an open convex set that
contains one step contains the next (`laneCausality_step`). A convex neighbourhood that is not open leaves out the ends of the arcs.

**For a counterexample with arcs**: points on no arc are related to themselves only, so take the whole plane and no subspace; make the
arcs a tree (`ArcCoherent`). Causality and compact diamonds then follow, and a time function has to increase along each arc only.

Not settled: strongly causal and causally open in the future; the closed case without local compactness.
