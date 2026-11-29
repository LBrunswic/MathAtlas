---
id: 0447
title: Pitfall
kind: pattern
created: 2026-11-29
---
Found by T-bbs-s6-pushoff. Pitfall: in obtain patterns on exists_reg_page, name t and r instead of clearing them with `-`. Clearing them silently drops the later components and the hypotheses come out as unknown identifiers.
