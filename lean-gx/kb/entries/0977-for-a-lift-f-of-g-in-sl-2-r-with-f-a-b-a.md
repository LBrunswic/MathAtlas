---
id: 0977
title: For a lift f of g in SL(2,R) with f a = b, a < b
kind: pattern
created: 2026-12-04
---
Found by T-bbs-pospos-conjugacy. For a lift f of g in SL(2,R) with f a = b, a < b: (forall t, t < f t) iff g fixes no point outside proj '' [a, b] (GX.IsSLLift.forall_lt_self_iff_arc); a lift with a fixed point has t < f t + 1 everywhere (GX.IsSLLift.lt_add_one_of_apply_eq), so another lift is always fixed-point free.
