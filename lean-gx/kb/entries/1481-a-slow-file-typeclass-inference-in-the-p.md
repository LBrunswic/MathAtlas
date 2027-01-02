---
id: 1481
title: A slow file: « typeclass inference » in the profile. State LocallyConnectedSpace (ℂ × P), P a subspace, once as a theorem and use it as a local instance
kind: pattern
created: 2027-01-02
---
Found by T-gx-sheet-type. lean -Dprofiler=true -Dprofiler.threshold=1500 prints the cumulative times at the end. In GX/BBS/SheetType.lean most of the processor time was instance searches, and the slowest ones LocallyConnectedSpace on ℂ × P, one second or more each. theorem h : LocallyConnectedSpace (ℂ × P) := inferInstance, then attribute [local instance] h in each section: a quarter less. It is a proposition, so there is no conflict of instances. And equalities of structures on a long composite (mul_smul on prodStructure charts) can time out in isDefEq: put the algebra in a lemma over an abstract action (GX.Leaf.smul_three).
