---
id: 1414
title: For the causality of an E_{≥0}-manifold in lean-gx, massive lines included: GX.EGeZeroCausality.singularFlatAxioms (h : IsSpacetime C), then the abstract lemmas; reg_{>0}(M) is the complement of sing_0(M)
kind: pattern
created: 2026-12-29
---
Found by T-btz-egezero-causality. GX/BTZ/EGeZeroCausality.lean, namespace GX.EGeZeroCausality. (1) singularFlatAxioms h : C.SingularFlatAxioms (singType M). Then the lemmas of lean-causal and of GX/BTZ/AbsMax.lean and LocalModel.lean (E0LM.sfa_*) apply; no chart is needed. (2) regType M B is reg_B(M) of l.273; regType_pos_eq: for B the positive reals it is the complement of singType M 0, a regular point being of type 2π. (3) connectedComponentIn_sing: a component of sing(M) is a component of one sing_α(M). (4) stronglyCausal_iff_basis: StronglyCausal is l.225, the open connected causally convex sets are a basis; stronglyCausal_of_basis takes any causally convex open neighbourhoods. (5) btzrem_reg_GH takes R : Opens M with its equation; exists_opens_regType gives one. (6) « Globally hyperbolic » in the sense of l.224, a Cauchy surface: compact diamonds give one, exists_isCauchySurface; the converse is Causal.SingularBTZMaximalPaper.gh_iff, in the scaffold of lean-causal (OQ-202).
