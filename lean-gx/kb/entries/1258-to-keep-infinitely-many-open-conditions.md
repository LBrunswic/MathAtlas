---
id: 1258
title: To keep infinitely many open conditions along an infinite composition: functions 1 on what must stay, 0 off where it must stay
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-cauchy-smooth. GX/Lorentz/CauchySmoothing.lean, exists_smoothing. Take the functions continuous by Urysohn on a locally finite family fixed before the recursion, and ask the step k to change each by at most 2^(−k−2). The total change stays under 1/2, so no marked point leaves. A step sees only the finitely many functions whose support meets its own, so finitely many bounds are asked.
