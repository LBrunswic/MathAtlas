---
id: 1273
title: A closed set with an open collar is a strong deformation retract iff its inclusion is a homotopy equivalence: SliceHomotopy
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-slice-homotopy. GX/Lorentz/SliceHomotopy.lean. mathlib at fabf563a has no homotopy extension property for topological spaces. IsHEquivInclusion W says that W → X is a homotopy equivalence; IsNDR W is the usual neighbourhood deformation retract pair. IsNDR.isStrongDeformationRetract_iff needs no separation axiom, isNDR_of_nhds and HasOpenCollar.isStrongDeformationRetract_iff need X normal. No extension theorem is used: if u is the function of the pair, E its homotopy, r a retraction and H a homotopy from id to r, then H(s u(x), x), H(u(x), E(s, x)), H((1 − s) u(x), r(E(1, x))), one after the other, is a homotopy at rest on W. For a slab between two push-offs H'(S), H(S) of a slice the collar is free: beyond H(S) take the image by H of the coordinates between S and H(S) (exists_larger_slab). slab_iff gives the closed slab in the strong sense and the open one in the weak sense.
