---
id: 1083
title: Passing beside a space-like point of degree 2: carry « J is a neighbourhood » backwards along the leaf, LeafExtended.mem_nhds_of_extRelOn
kind: pattern
created: 2026-12-23
---
Found by T-bbs-leaf-trapped-extended. To go by a causal curve of the regular part from u to near v when the ε-leaf from u to v crosses points of S₂, do not build a path: take a set J stable under going back along future causal paths (for instance {a | A.FutPathRel a b}) that is a neighbourhood of v. LeafExtended.mem_nhds_of_extRelOn: J is then a neighbourhood of u, punctured if u ∈ S₂. The induction has one step per kind of step (leaf, enter, leave), and no order between nearby leaves is written. For the return point use LeafExtended.exists_flowBox', whose q is continuous on the whole open N. State such results for a set S of points with an ApexFlowBox.IsFlowBox, not for S₂: the past form then follows from isFlowBox_antipodal and extRelOn_antipodal_iff, with no lemma on the links of the antipodal structure.
