---
id: 1063
title: The end of a half-leaf that accumulates at x: prove the sink property at x, then LeafSink.futureEnd_of_sink
kind: pattern
created: 2026-12-23
---
Found by T-bbs-leaf-sink-btz. To show that a future half-leaf with x in its closure converges to x, and that no past half-leaf has x in its closure, prove only the local property: for every V ∈ 𝓝 x, ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter → ∃ z ∈ V, z ∉ A.regDeSitter ∧ FutureEnd A ε q z ∧ {w | A.IsoFutLeafRel ε q w} ⊆ V. Then apply GX.LeafSink.futureEnd_of_sink and notMem_closure_past_of_sink (for the past: pastEnd_of_sink, notMem_closure_future_of_sink). The end z may differ from x, x ∉ A.regDeSitter follows from the property, and neither compactness nor causality is used. The step from q back to p is GX.LeafSink.futureEnd_of_rel: if p →⁺ q and the future half-leaf of q converges to z ∉ A.regDeSitter, so does that of p (T2Space).
