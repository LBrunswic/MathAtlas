---
id: 0006
title: "Inside namespace Lorentz, Metric means Lorentz.Metric"
kind: pitfall
created: 2026-12-23
---
`Metric.ball` and the like resolve to `Lorentz.Metric` first. Write `_root_.Metric.ball`.
