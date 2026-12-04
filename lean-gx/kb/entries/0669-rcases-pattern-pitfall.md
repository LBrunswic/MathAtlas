---
id: 0669
title: rcases pattern pitfall
kind: pattern
created: 2026-12-04
---
Found by T-bbs-vertex-germ-suspension. rcases pattern pitfall: clearing with `-` a variable (here the m of vertex_germ_rigidity_all) on which a later hypothesis depends silently drops that hypothesis too; name it `_m` instead.
