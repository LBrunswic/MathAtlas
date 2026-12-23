---
id: 0001
title: "One type `Metric`, continuous; regularity is a hypothesis"
kind: convention
created: 2026-12-23
---
`Lorentz.Metric` is continuous. Use `g.IsLocallyLipschitz` and `g.IsCkMetric n` as hypotheses and
state each theorem at the weakest one its proof uses (docs/DESIGN.md § 2, DEC-310). Do not define a
second type of metric.
