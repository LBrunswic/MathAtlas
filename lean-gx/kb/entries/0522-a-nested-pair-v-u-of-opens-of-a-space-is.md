---
id: 0522
title: A nested pair V <= U of opens of a space is read inside U as W := ⟨Subtype.val ⁻¹' V, V.is
kind: pattern
created: 2026-12-04
---
Found by T-bbs-ads-cauchy-embedding. A nested pair V <= U of opens of a space is read inside U as W := ⟨Subtype.val ⁻¹' V, V.isOpen.preimage continuous_subtype_val⟩; Causal.imageOpens W = V follows from Causal.imageOpens_eq_inf (U := V) rfl and inf_eq_left, which is what isCauchySurfaceOn_restrict_toSubtype_iff needs.
