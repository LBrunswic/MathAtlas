---
id: 0474
title: In the only-if off the vertex, split on whether dir o Gamma meets the singular set
kind: pattern
created: 2026-11-29
---
Found by T-bbs-ctc-singular. In the only-if off the vertex, split on whether dir o Gamma meets the singular set: if it does, dir o Gamma is its own extended witness (non-constant by not_isClosedCurve_ray); if not, go through HasRegCCC and bbslem_CTC_onlyIf_reg and back by fEps 1, rather than proving non-constancy of a regular projection directly.
