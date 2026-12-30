---
id: 0434
title: "A Cauchy surface closes the causal relation and makes a causal spacetime strongly causal"
kind: pattern
created: 2026-12-24
---
`Causal.CauchyClosedOrder` (`theo:geroch`, cited), `Causal.CauchyClosedOrder.Step`; T-abs-cauchy-closed-order.

**The theorem.** `M` metrizable, locally compact, second countable; `C` causal, causally arc-connected, tarentin; local limits
related (`LocalLimitsLe`); `S` a Cauchy surface. Then `≤` is closed (`IsCauchySurface.isClosed_le_of_tarentin`), so `C` is
strongly causal and globally hyperbolic. With `J^±(S)` closed, tarentin is not needed (`isClosed_le_of_isClosed`).

**The proof.** Let `(x, w)` be a limit of related pairs with `x ≰ w`. The last exits from a small compact `N ∋ w` have a limit
`z ≤ w` on its frontier with the same property (`CauchyClosedOrder.exists_frontier_of_mem_closure`). So a strictly decreasing chain
without limit starts at `w`, and it leaves `J⁺(S)` (kb/0433). At such a `w`, off `J⁺(S)`, the dual chain from `x` stays in `J⁻(S)`:
a contradiction.

**Use.** Do not assume strong causality beside a Cauchy surface: prove causality, and `LocalLimitsLe`, where `U` is any small open
set, not a causally convex one. Both readings of DEC-148 give it, and all are equivalent there (`tfae_closed_near`). For a chain in
sets with any property that passes to subsets: `CauchyClosedOrder.exists_antitone_chain_of_hereditary`.

**What cannot be dropped** (by hand). Causal: the timelike circle, `S` a point. Local closedness: `chronoMinkowski`. Tarentin or
`J^±(S)` closed: the lines of irrational slope on the torus, `S` one point on each: `≤` is not closed and the torus is not strongly
causal, though it is globally hyperbolic.
