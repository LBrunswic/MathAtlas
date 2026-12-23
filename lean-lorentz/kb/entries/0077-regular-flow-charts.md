---
id: 0077
title: "Regular flow charts from a chart of an extension: pull-backs, causally convex sets, finite covers, finite coordinate diameters"
kind: pattern
created: 2026-12-23
---
- `spacelikeDiam_lt_top_of_boundaryChart`: a chart of an extension at a boundary point, a causally convex `N` with a Cauchy hypersurface, and finitely many isometries of `N` give `diam_s(N) < ⊤`. Its data are those of Steps 1 and 2 of Theorem 4.11 of 1507.00601; `HalfSpaceInstance` shows how to give them.
- To pull a chart back by an isometric map, or restrict it to an open set, use `exists_isPullChart`; the components do not change. One lemma serves an extension, an inclusion and an isometry.
- `Metric.IsVerticalChart` is Definition 5.2 without the ends of the lines and the diameter. `exists_isFlowLineChart` restricts it to a causally convex open set: the times spent there are an interval (`ordConnected_times`), and an end of it inside the line is a point outside the set. Only the ends of the whole line are left to check.
- The part of a vertical line below its first exit from `ι(M)`: `lowerSet`, open by a tube argument (`isOpen_lowerSet`). No connected component.
- Coordinate diameters are by curves in the set (`pathDiam`). For the image of a hypersurface near a boundary point use `exists_pathDiam_image_lt_top`: in a chart the piece is a ball met with a convex set, so convex. No manifold with boundary.
- A timelike curve with no future end that starts in the past of a Cauchy hypersurface meets it: `TimeOrientation.IsMetOnce.exists_mem_of_lt`, continuous metric.
- `have h : <unfolded statement> := lemma.1 hp` can time out in a spacetime that is an open subset. Write `have h := lemma.1 hp`, then `change … at h`.
