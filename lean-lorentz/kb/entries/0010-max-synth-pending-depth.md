---
id: 0010
title: "Norms on E →L E →L ℝ: set_option maxSynthPendingDepth 3"
kind: pitfall
created: 2026-12-23
---
The lakefile does not set mathlib's own option, so `IsBoundedSMul`, `NormSMulClass` or the norm of
`E →L E →L E →L ℝ` fails to synthesize. Put `set_option maxSynthPendingDepth 3` in the file.
