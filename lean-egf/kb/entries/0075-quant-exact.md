---
id: 0075
title: Exact outflows: the Green solution, the least mass, and by the closed graph a bounded source with none on the torus
kind: pattern
created: 2026-12-23
---
Found by T-egf-quant-exact (EGF/Quant/Exact.lean) and its audit (AUDIT-1 minor). For uniform weights: with measurable state-dependent weights exact outflows exist under a gap and symmetry (EGF/Quant/ExactSteering.lean).
- The singular part of a finite flow-matching outflow is an invariant measure and its part << lambda is already flow matching (isFlowMatching_ac_part): `F_out << lambda` can be dropped from existence and minimum statements.
- Closed graph on L-infinity without the mean-zero subspace: precompose with u -> u - int u (topToL2Zero : Lp top ->L L2Zero) and use LinearMap.continuous_of_seq_closed_graph; test limits in L2 through the injective topToTwo.
- Neumann series on L2Zero: state it for an abstract Banach space first; summable_geometric_of_norm_lt_one does not unify the operator norm on L2Zero -> L2Zero directly.
