---
id: 1172
title: To compare two labels along a line through jumps, write the unknown one as an element of G̃ applied to the known one and take the supremum of the bad points, not a list: TurnTachyon.le_of_jumps, label_le_of_past
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ds-turn-tachyon. GX/BBS/HSTurnTachyon.lean. At each point ask for one element just before and one just after, with an inequality between them on an interval fixed by the known label (JumpAt); an element is determined by its values on an open interval (eq_of_Ioo), which carries the property from one point to the points near it. No finiteness of the jumps has to be proved: they are isolated, and may accumulate at the far end. With mu = Λ ∘ lam the interval is known; with lam = Γ ∘ mu one has to treat mu leaving the interval. The inequality of one jump, through any number of points of S₂ positive of record on one leaf, comes from exists_transport_spreads (where G₋ and G₊ send the points of the leaf) and label_le_of_past: an element that fixes the (−ε)-label v and moves to the past the points of the (−ε)-line before σ moves the ε-labels up between ε w − 1 and ε v; the second fixed point is not needed.
