---
id: 0883
title: Inside a proof whose goal mentions a set K 
kind: pattern
created: 2026-12-04
---
Found by T-bbs-wbh-circles. Inside a proof whose goal mentions a set K : Set (Link (t.vRay i)), `set p := t.vRay i` duplicates K into a shadowed copy and breaks every later use of hK; write t.vRay i in full instead.
