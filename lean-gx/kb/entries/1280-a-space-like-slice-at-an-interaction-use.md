---
id: 1280
title: A space-like slice at an interaction: use the own curves of e(Σ) there, and carry it by the surgery
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-example-slice. GX/BBS/SurgerySlice.lean. The curves of record have no clause at an interaction p₀, so « edgeless » and « acausal » say nothing there. IsInteractionSlice asks them off p₀, and at p₀, for the own curves of e(Σ) (DEC-331): near p₀ the slice has only p₀ in the closed cones, and meets every time-like curve from I⁻(p₀) to I⁺(p₀). By hand the clause on the cones follows from the others, and so does « acausal » for curves through p₀. To prove something about the slice do not push it in M̂: carry it by Ψ to the spacetime without interaction (isCarriedSlice_carried), where GX.AcausalSlice applies. The closed cones of p are closed there, so no causal curve leaves them: future_trap, past_trap. A curve on the light cone is moved by isCurve_iff_of_isEmbeddingOn, which needs no open source.
