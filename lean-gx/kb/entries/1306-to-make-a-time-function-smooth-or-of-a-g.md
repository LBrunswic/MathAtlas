---
id: 1306
title: To make a time function smooth or of a given form near a locus, take the smooth maximum with a second one that wins there and loses at the edge
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-time-smooth-lines. T is a time function, only continuous on a line. In a tube about a segment of the line take U(t − h(σ)), with h = 0 near 0, |h′| < 1 and h(σ) near σ, and U′ > 0: it increases along the causal curves. T(t, σ, φ) ≥ T(t − σ, axis), strictly for σ > 0, because (t − σ, axis) is on the past light cone; so U can be chosen near T on the axis plus a small constant, and the second function wins on the axis and loses at the edge of the tube. The C^∞ maximum smax of the two is again a time function, equal to T near the edge and to U(t) near the axis (GX.TimeSmoothLines.exists_modification). Nothing is asked of T on the line but continuity and strictness, so an existence theorem can be used as a black box. To glue, a strict increase along the causal curves is local (GX.TimeSmoothLines.strict_of_local): check it on an open cover. For a locally finite family of tubes, change one after the other and ask each step to keep what the previous ones gave.
