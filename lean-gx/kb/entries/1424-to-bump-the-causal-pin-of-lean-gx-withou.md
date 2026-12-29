---
id: 1424
title: To bump the Causal pin of lean-gx without touching its .lake
kind: pattern
created: 2026-12-29
---
Found by T-gx-causal-pin-bump-glues. Copy the sources and the oleans of lean-causal to a scratch directory, compile with lean -o in dependency order with LEAN_PATH = output, Causal, mathlib packages, and compare the types of the two environments by structural hashes. The whole of GX takes 3.7 process-hours, about an hour on 8 cores. Then grep the docstrings and the kb for « pin », « newer », « not built », « later version »: the bump makes some false in files that it does not touch. chartedCausality_absolutelyMinimalOn takes the open set only; Causal.CBG.LocalModel has no curvesExtend; build a GermGeometry and take toGeometry for a Geometry from the germ extensions and the slices.
