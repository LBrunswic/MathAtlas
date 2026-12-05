---
id: 0922
title: A continuous f on [a, b] that near each point lies on one of finitely many strictly increa
kind: pattern
created: 2026-12-04
---
Found by T-bbs-ds-apex-chart-orientation. A continuous f on [a, b] that near each point lies on one of finitely many strictly increasing continuous branches mod ℤ is monotone. GX.eventually_branch_sub picks the branch through the point (an integer value near an integer value is that value). GX.monotoneOn_of_branches then concludes with IsClosed.Icc_subset_of_forall_mem_nhdsWithin, which needs only the right half of the local property.
