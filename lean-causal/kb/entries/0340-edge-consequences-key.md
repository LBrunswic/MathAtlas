---
id: 0340
title: A consequence of an edge hypothesis names it in edge_hypotheses, and may omit at
kind: convention
created: 2026-11-28
---
A `[[consequence]]` names the edge hypotheses it is a consequence of in `edge_hypotheses` (an id or a list of `[[edge_hypothesis]]` ids), and may then omit `at`; a consequence of corresponding_compact, which belongs to no node, has no `at` (T-tool-ladder-edge-consequences). `check` refuses an unknown id, a property id (with its own message), a repeat, an empty key, a malformed value and an empty `at` beside the key; the witness is still resolved namespace-exactly, `at` (when present) is still of one sort, and a consequence with neither key is still "missing at". An edge id inside `at` is refused with a hint to the key. matrix, emit-lean and dot do not read consequences, and the summary line does not change (`summary()` carries `edge_hypotheses` and `edge_consequences` counts it does not print). The key records a link, not its direction: past_boundary_chart's consequences refute the chart. So `check` does not ask that a witness mention the hypothesis's Lean name: the time-reversed forms (`FutureBoundaryChart` is `C.dual.PastBoundaryChart`) and `Iff.rfl` inline forms do not. Migrating from `under` is per entry: some `under` citations are negative ("no frontier_stays_in").
