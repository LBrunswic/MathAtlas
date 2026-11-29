---
id: 0439
title: Pitfall
kind: pattern
created: 2026-11-29
---
Found by T-bbs-s6-pushoff-local. Pitfall: rw [A.F.ta_smul, A.F.ta_smul, ...] fails once identical subterms were rewritten together; use simp only [F.ta_add, F.ta_smul]. And linarith does not see through (a, b, c).1: dsimp only first.
