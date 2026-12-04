---
id: 0614
title: An uncountable discrete space for a necessity witness is a one-line type synonym `def Disc
kind: pattern
created: 2026-12-04
---
Found by T-bbs-s6-component-count. An uncountable discrete space for a necessity witness is a one-line type synonym `def DiscreteLine : Type := ℝ` with `instance : TopologicalSpace DiscreteLine := ⊥`; Cardinal.not_countable_real then closes ¬ IsLindelof univ through isLindelof_iff_countable.
