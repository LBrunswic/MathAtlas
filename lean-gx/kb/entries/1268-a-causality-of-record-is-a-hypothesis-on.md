---
id: 1268
title: A Causality of record is a hypothesis on the singular lines
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-acausal-slice. « Any singular structure A, C with C.toPrecausality = A.precausality » is not « any spacetime ». Causality asks that I^±_U(x) be open for every open U. By hand this fails near a line of degree ≥ 4, which has several past or future sectors, so no such C exists there. C exists, in Lean, for particle structures (adsParticleCausality). When a theorem says « the other lines are any », write « any that a Causality of record allows », and say which are known to be excluded. To carry a statement about I^±(p) from an open W to M without push-up in M, use a closed region that a causal curve enters only from itself (GX.AcausalSlice.lt_sub_of_lt).
