---
id: 0383
title: "A causality known on an open set only: read it with relativeTo, or push it forward along the embedding"
kind: pattern
created: 2026-12-23
---
A lemma asks one causality of `M` for an open `W` and another open `Ũ`; what is known of `C` concerns `W` only.

- Apply the lemma to `C.relativeTo W` (`Causal.CurveComponents`): in the opens of `W` it has the relations of `C`, and in `Ũ`
  those of `C` in `Ũ ⊓ W`, plus the diagonal for `≤`. `causallyArcConnectedOn_congr` and `futureOneConnectedOn_congr_of_agreesOn`
  (`Causal.FlrwTwoCausalities`) carry the hypotheses on `W`.
- For an open embedding `ι : N → M` with no causality on `M`: `(CN.pushLocal hι).extend` is one, and `ι`, when it is not onto, is an
  `IsSpacetimeExtension` for it (`isSpacetimeExtension_pushLocal`), so the transport lemmas of `Causal.C0ExtensionSkeleton` and
  `Causal.FlrwType` apply. A time orientation of `M` is not needed.
- Two causalities that agree in an open `V` need not have the same futures of points of `V`: a curve of one may cross a part
  of the frontier which the other does not cross (`offWalls_confinement_fails`). Ask that the frontier be missed, or an agreement up
  to it.
