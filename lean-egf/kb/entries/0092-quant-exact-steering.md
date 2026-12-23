---
id: 0092
title: Exact flow matching with state-dependent weights: edge flows, stopping by descent, duality with characters
kind: pattern
created: 2026-12-23
---
Found by T-egf-quant-exact-steering (EGF/Quant/ExactSteering.lean).
- Exact flows with state-dependent weights: work with edge flows J_i (flow matching iff div J = f_init - f_term, isFlowMatching_edgeFlow_iff); adding a constant eta/p to every J_i makes all weights positive without changing the divergence.
- E tau = 1 + F_out/F_init without ergodicity: exhibit a measurable u strictly decreased by every move of positive weight (lintegral_stopTime_eq_of_descent).
- To refute exact flows use duality with characters (integral_sub_le_outflow): no Lebesgue decomposition, no closed graph; recurrence of m*b from mapClusterPt_zero_atTop_nsmul (import Mathlib.Topology.Algebra.Group.SubmonoidClosure).
