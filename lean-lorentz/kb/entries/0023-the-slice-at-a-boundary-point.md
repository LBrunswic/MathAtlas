---
id: 0023
title: "The spacelike slice at a boundary point"
kind: pattern
created: 2026-12-23
---
- The slice at a boundary point with (3.10): TimeOrientation.exists_isSlice gives the structure IsSlice; its fields are the facts the restart uses. For another function or relation, IsPastSeparation.exists_level needs no metric.
- J+(S) is a neighbourhood of the points of J+(S) \ S for a timelike Cauchy surface: IsTimelikeCauchyOn.Jplus_diff_subset_Iplus; it discharges hsep of exists_lt_Jminus_compl_subset and spacelike_iff.
- Past forms: apply the theorem to τ.reverse and rewrite each hypothesis with reverse_causality; Jplus/Jminus of the dual are definitional.
