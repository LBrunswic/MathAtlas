---
id: 1282
title: To treat every variant of a cut and paste at once, state it as a property of the glued surface and prove uniqueness
kind: pattern
created: 2026-12-23
---
Found by T-bbs-pospos-gamma-general. GX.PosposRule.IsSurgery (GX/BBS/HSModelGamma.lean) says of a surface Y that it is the torus cut along a leaf and glued back by P: two open partial homeomorphisms, from the torus and from HS², and the glueing rule near the leaf. Its uniqueness (IsSurgery.exists_iso) makes the other component, the other side of the cut and another base point three short lemmas (swap, other_side, boost), and every theorem on the surface of record passes through one isomorphism (exists_reading). Two facts to reuse: an element of SO₀(1,2) that conjugates B_a to its inverse exchanges the two arcs of ∂ℍ²₊ (GX.ModelGamma.X_neg_of_conj_inv), so the sign of a boost cannot be normalised together with an arc; an HS-isomorphism that matches the orbits of two groups descends to the quotients (GX.ModelGamma.isIso_descend).
