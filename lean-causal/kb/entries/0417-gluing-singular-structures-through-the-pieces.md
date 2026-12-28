---
id: 0417
title: "Glue singular (G,X)-structures through charts into the pieces; and a structure given with its missing fields as hypotheses"
kind: pattern
created: 2026-12-28
---
`Causal.GXSingularGlue`, `Causal.Remarks.SingularPreGeometry` (`theo:CBG`, unmarked).

**Gluing.** Take charts `σ i : N ⇀ F i` into the pieces themselves, not into the models
(`exists_singularGXStructure_of_charts_family`): the proof reads each `F i` through its maximal atlas only. Then
- the regular set is portly at no cost when the charts cover `N` and the pieces are locally connected
  (`isPortly_of_charts`);
- restriction, transport and gluing are one theorem (`exists_massStr_of_charts`), and the structure is unique
  (`singularGXStructure_ext_of_charts`);
- the causality is the generated one (`SingularGeneral.eq_generated_of_agreeOn`);
- neither Hausdorff nor connected is used.

An empty piece has no chart `Z ⇀ M i` when `Z` is not empty: drop the empty pieces first.

**A large structure with a few hard fields.** State the missing fields as `Prop`s in the structure's own words and build the
structure from them (`massGeometry hf hp`). That the structure elaborates checks that the words are the same, so the
next target has a fixed statement to prove. The hypotheses quantify over all spaces of the class: before relying on
them, look by hand for one where they fail.
