---
id: 0406
title: "Enlargements of a closed cone field: intersect, do not add; and patch over an exhaustion"
kind: pattern
created: 2026-12-28
---
`Causal.Cone.Enlarge.*`. `ClosedConeField.exists_open_between` (Bernard–Suhr, Lemma 2.8) and `ClosedConeField.exists_isEnlarging` (Lemma 2.9) make the open fields that `IsLipCurve.of_tendsto_timelike` takes as data. For the closed
fields of `IsLipCurve.of_tendsto` use `hull (Ω n)` (`IsEnlarging.hull_antitone`, `.iInter_hull`).

**Intersect.** To glue open cone fields do not take convex hulls of unions. Set each field full off a small closed set and intersect: a locally finite intersection of open fields is open (`OpenConeField.iInterOn`), and any
intersection of closed ones is closed. Locally, `ClosedConeField.exists_forms` separates `C` from an open field by finitely many forms of a chart; one of them is positive on the closed cone that they cut out.

**One constant for a whole tail.** `ClosedConeField.exists_norm_le_form` is for one closed field. For `hull (Ω n)`, `n ≥ n₀`: put `C` in the open field « `p > 0` near `y` » (`OpenConeField.piece`), use
`IsEnlarging.eventually_hull_subset` on a compact neighbourhood, and apply it to `hull (Ω n₀)`, which contains the next ones.

**Patching** (`ClosedConeField.exists_patched_enlargement`). `hull Ω'` in `Ω j` off the interior of `K j`, for all `j`. Keep `Ω 0` at every point: without it the field is full on the interior of `K 0`. The `Ω j` need not decrease.

**Empty cones** of `C` are allowed everywhere. An enlargement is sure to be non-empty only where `C` is.
