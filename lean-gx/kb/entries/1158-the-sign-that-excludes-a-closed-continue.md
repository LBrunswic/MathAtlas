---
id: 1158
title: The sign that excludes a closed continued leaf is positivity of record, not « all of one sign »: without closed causal curve the multipliers satisfy p ≤ 1 ≤ m, and only m < p contradicts it
kind: pattern
created: 2026-12-23
---
Found by T-bbs-tachyon-cycle-positive. GX/BBS/HSTachyonCycle.lean. m, p > 0 are the factors by which the return beside a closed continued leaf multiplies its null vector, on the past and on the future side; p/m is the product of the factors of the points of S₂ met (CycleReturn.PassFactor): > 1 for a point positive of record of non-trivial holonomy, < 1 for one positive in the literal convention, 1 for trivial holonomy. That p ≤ 1 ≤ m, whatever the signs, is a step of the proof of trivialHolonomy_of_cycle and not a separate statement. For points positive in the literal convention p < m, so the proof gives nothing; that the exclusion then fails is argued by hand only (papers/bbs/NOTES-3+1.md N64 § 2). What is proved is exists_nonpositive_of_cycle: M Hausdorff and locally connected, T a de Sitter region without closed causal curve, a closed continued leaf of T through a point of S₂ of non-trivial holonomy passes through one that is not positive of record. When all the holonomies are trivial there is no contradiction either: Parabolic.surf (parabolic_instance), which is not compact.
