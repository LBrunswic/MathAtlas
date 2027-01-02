---
id: 1496
title: The holonomy of a loop in a singular HS-surface, without developing map: GX.ScatterGlue.IsFrame, IsCarried, IsHol
kind: pattern
created: 2027-01-02
---
Found by T-gx-scatter-two-two. GX/BBS/ScatterTwoTwo.lean, for any SingularHSStructure. A frame at a regular point is the germ of a chart followed by an element of SO₀(1,2). It is carried along each path of regular points in one way (exists_isCarried, IsCarried.unique: the space of the germs is a covering, GX.DevSpace.isCoveringMap_pt). IsHol B γ ψ G: ψ carried along the loop γ comes back as Gψ; existsUnique_isHol; IsHol.smul: another frame conjugates all the holonomies by one element. No universal cover and no base point are needed.
