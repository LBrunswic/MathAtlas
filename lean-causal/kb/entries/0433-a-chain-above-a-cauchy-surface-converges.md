---
id: 0433
title: "A strictly decreasing chain above a Cauchy surface converges: theo:geroch (iii)⇒(i) needs neither open J^± nor closed J^±(S) as hypotheses"
kind: pattern
created: 2026-12-24
---
`Causal.GerochClosedOnly` (`theo:geroch`, as ruled), `Causal.GerochClosedOnly.Chains`; T-abs-geroch-closed-only.

**The fact.** `GerochClosedOnly.exists_tendsto_of_chain_mem_Jplus` (T1, second countable, causally arc-connected, causal): a
strictly decreasing chain of points of `J⁺(S)`, `S` a Cauchy surface, has a limit, in `J⁺(S)`. The inextensible curve through the
chain meets `S` at `w`. A term `z ≤ w` is above some `σ ∈ S`; `σ = w` by acausality, so `z = w`, which two successive terms
cannot both satisfy. So `w` is below the chain, which converges along the curve.

**How to use it.** To bound a set above `S`, or to close one, build a strictly decreasing chain in `J⁺(S)`; with no limit it is a
contradiction. With tarentin: `S` and `J^±(S)` are closed (`IsCauchySurface.isClosed_of_tarentin`, `isClosed_Jplus_of_tarentin`).
With `≤` closed near every point too, `M` is globally hyperbolic (`IsCauchySurface.globallyHyperbolic_of_locallyClosedLe`; from
closed `J^±(S)` and without tarentin, `globallyHyperbolic_of_isClosed`).

**The lesson.** The first engine (kb/0280) kept of its chain only that the pasts of its terms are unbounded, and needed `J⁻` of
open sets open to carry this up to `S`. Before adding openness to a proof that follows a curve to `S`, keep in the invariant of the
chain that its terms are in `J⁺(S)`.

**What cannot be dropped.** Local causal closedness: `chronoMinkowski`. Tarentin, for the closedness of `J^±(S)`: the plane with
vertical lightlike lines (kb/0393).
