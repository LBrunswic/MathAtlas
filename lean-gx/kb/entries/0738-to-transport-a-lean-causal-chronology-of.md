---
id: 0738
title: To transport a lean-causal chronology of a restricted structure to the static time, rewrit
kind: pattern
created: 2026-12-04
---
Found by T-bbs-s6-closure-lemma. To transport a lean-causal chronology of a restricted structure to the static time, rewrite the record Causality of A.restrictOpens Mc as ((A.adsParticleCausality hA).restrict Mc).toSubtype with causality_eq_of_toPrecausality_eq and toPrecausality_restrict_toSubtype, then isCausalIso_restrict_of_chartIso and IsCausalIso.lt_top_iff; the result unfolds definitionally to staticLt, whose first field is the strict time inequality.
