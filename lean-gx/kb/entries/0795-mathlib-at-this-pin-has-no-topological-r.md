---
id: 0795
title: Mathlib at this pin has no topological retract
kind: pattern
created: 2026-12-04
---
Found by T-bbs-s7-static-cylinder. Mathlib at this pin has no topological retract: GX.IsRetract and GX.IsStrongDeformationRetract (GXScaffold.Lorentz.StaticCylinder) are the house definitions, with IsRetract.isClosed in a T2Space.

Mathlib already has the closedness of a Hausdorff retract as `Function.LeftInverse.isClosed_range` (Mathlib/Topology/Separation/Hausdorff.lean); `GX.IsRetract.isClosed` is that lemma in the set form.
