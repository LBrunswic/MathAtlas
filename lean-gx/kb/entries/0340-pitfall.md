---
id: 0340
title: Pitfall
kind: pattern
created: 2026-11-29
---
Found by T-bbs-singular-lines. Pitfall: `have e : T := (continuous_f).comp h` with f a long real formula and T the beta-reduced lambda can time out in isDefEq; prove the continuity of the composite directly by unfolding and fun_prop instead.
