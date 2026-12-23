---
id: 1155
title: To show that nearby leaves do not cross a box twice, carry « no return » along the leaf by rectangles: ExtLeafProduct.Rect.transport, Ordered.noReturn
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ext-leaf-product. GX/BBS/HSExtLeafProduct.lean, M Hausdorff. NoReturn A S ε y: the segments {w | u ≤ w ≤ v} with u ≤ v near y stay near y (a strong causality for the leaves). If y, y′ are on one plaque of a rectangle (label, height), NoReturn at y′ gives NoReturn at y: slide u ≤ v to the height of y′ and compare by totality of the order. No tube around an arc and no induction with charts are needed (compare RegionAnnulus.label_local, which serves only at the last regular piece), and a flow box at a point of S₂ is a rectangle like the others (rect_of_isFlowBox). Needed first: segments are closed and connected (Ordered.seg_closed), hence a segment between two points of a plaque is the piece of the plaque (Rect.seg_plaque). Rect.exists_lineBox then gives the box, for U open with Ends A S ε U, for any continuous q constant on the extended leaves and separating them, with values in a set locally homeomorphic to ℝ: q need not be an end.
