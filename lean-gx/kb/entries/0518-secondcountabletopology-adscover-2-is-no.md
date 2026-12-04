---
id: 0518
title: SecondCountableTopology (AdSCover 2) is not a global instance; obtain it locally with have
kind: pattern
created: 2026-12-04
---
Found by T-bbs-ads-cauchy-record. SecondCountableTopology (AdSCover 2) is not a global instance; obtain it locally with haveI := inferInstanceAs (SecondCountableTopology (ℝ × EuclideanSpace ℝ (Fin 2))) rather than declaring a global instance in a module that may graduate.
