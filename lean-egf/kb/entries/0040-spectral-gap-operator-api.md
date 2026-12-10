---
id: 0040
title: The operator-level spectral-gap API: L²₀, Koopman, Markov averages, adjoints
kind: pattern
created: 2026-12-10
---
Found by T-egf-sg-operators (EGF/SpectralGap/Operators.lean). State every gap notion on an operator, then apply it to `markovOp₀`.
- Operator-level spectral-gap API (EGF.SpectralGap.Operators, after graduation): L2Zero K mu := (K-span of Lp.const 2 mu 1)-orthogonal; mem_L2Zero_iff from L2.inner_def + Lp.coeFn_const + Submodule.mem_orthogonal_singleton_iff_inner_right; koopman := (Lp.compMeasurePreservingₗᵢ K Phi h).toContinuousLinearMap, convention U_Phi U_Psi = U_(Psi o Phi) (koopman_comp); markovOp = avgOp of koopman (constant weights, any Fintype index); restrictions to L2Zero by (T.comp V.subtypeL).codRestrict V h. State gap notions on an operator, apply them to markovOp₀.
- The adjoint of a Koopman operator without integrals: U_e* = U_e* (U_e U_(e^-1)) = (U_e* U_e) U_(e^-1) = U_(e^-1), using LinearIsometry.adjoint_comp_self and koopman_comp; on a closed subspace use ContinuousLinearMap.eq_adjoint_iff with Submodule.coe_inner. The integral of f o Phi for a non-injective Phi: integral_map hPhi.aemeasurable with AEStronglyMeasurable transported by hPhi.map_eq (MeasurePreserving.integral_comp needs a MeasurableEmbedding).
