---
id: 0523
title: SecondCountableTopology (AdSCover 2) is not a global instance; obtain it inside a proof by
kind: pattern
created: 2026-12-04
---
Found by T-bbs-ads-cauchy-embedding. SecondCountableTopology (AdSCover 2) is not a global instance; obtain it inside a proof by haveI := inferInstanceAs (SecondCountableTopology (ℝ × EuclideanSpace ℝ (Fin 2))) rather than declaring an instance in a new file, and the subtype instances then follow by inferInstance.
