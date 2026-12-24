---
id: 0402
title: "Cone fields are locally closed off the singular points: a double cone that keeps causal curves, and a common Lipschitz constant"
kind: pattern
created: 2026-12-24
---
`Causal.Cone.Reparam`, `Causal.Cone.Local`, `Causal.Cone.Timelike`, `Causal.Model.ConeFieldClosed`.

**The fact** (`ConePair.exists_opens_closure_le`). Finite dimension. At a point whose closed cone is regular or empty, a basis of open `U` has `≤_U`
closed in `U × U`. No Hausdorff, no causality, no open cone, no continuity of the cones. So the hypothesis of DEC-148 is automatic for a cone
pair without singular point (`ConePair.localLimits_le`, which is `LocalLimitsLe` unfolded). « `≤_M` closed near every point » is not: irrational
flow on the torus.

**Two tools.**
1. A form `p` with `δ‖w‖ ≤ p w` on the near cones (`ClosedConeField.exists_norm_le_form`) gives `U = {δ‖q - q₀‖ < r ± p (q - q₀)}`: a causal curve
   near `q₀` with both ends in `U` stays in `U`. One inequality passes to the future, the other to the past.
2. For a common Lipschitz constant take the parameter `p (γ t) + t` (`IsLipCurve.exists_reparam`), never `p (γ t)`: rests need not be
   collapsed. Then `exists_subseq_of_lipschitzOnWith` (Arzelà–Ascoli over `[0, 1]`) and `IsLipCurve.of_tendsto_const`.

**Where it fails.** At a point with the full cone: `not_localLimits_fullOn_wiggle`, a curve of infinite length made of singular points.

**Open cones nowhere empty** give tarentin (`ConePair.tarentin`) and, off the singular points, `J^±(x) ≠ {x}`. Of the hypotheses of `theo:geroch`
there remain metrizable and second countable, the two admissible measures, and « causal ».
