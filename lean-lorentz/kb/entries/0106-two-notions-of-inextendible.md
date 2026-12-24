---
id: 0106
title: "Two notions of inextendible: prove the one with the class of the metric as a parameter, then transfer"
kind: pattern
created: 2026-12-24
---
- `IsCkInextendible` (1507.00601, Definition 2.15) is about extensions of a smooth metric, on connected manifolds. For a metric that is only of class C² it holds for no reason. `IsInextendibleOfClass l k` (2312.07443, Definition 1.2) has the class `l` as a parameter: prove that one, with the setting and `IsCkMetric l` as conjuncts, and get the other with `l = ⊤` by `IsInextendibleOfClass.isCkInextendible`.
- An extension in the sense of Definition 1.2 need not be connected. To use `exists_timelikeCurve_leaving_of_isOpen`, restrict to the connected component of a boundary point: it is open and meets `range ι`.
- `IsFutureCkInextendible.isInextendibleOfClass` gives « no extension at all » from one theorem for each direction of time; `isInextendibleOfClass_iff` is the converse too.
- An example that is inextendible in one direction only shows which hypotheses belong to which direction: `milne_future_only`.
