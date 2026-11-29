---
id: 0348
title: To prove a property constant along a connected set from local propagation, cover it by u =
kind: pattern
created: 2026-11-29
---
Found by T-bbs-singular-lines-type. To prove a property constant along a connected set from local propagation, cover it by u = {z | eventually P_t near z} and v = {z | exists t' != t, eventually P_t' near z}, both open by isOpen_setOf_eventually_nhds / Eventually.eventually_nhds, then use IsPreconnected directly (IsSingularLine.hasLineType_of_unique).
