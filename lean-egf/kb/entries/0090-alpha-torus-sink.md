---
id: 0090
title: A floor on the weights is not enough on T^2: the torus sink at a common fixed point, drift in [0, infinity]
kind: pattern
created: 2026-12-23
---
Found by T-egf-alpha-torus-sink (EGF/Alpha/TorusSink.lean).
- Superharmonic functions with infinite values: prove the drift in [0, infinity] as sum c_i f_i <= v + y from f_i <= v + x_i (EGF.TorusSink.sum_four_le); no finiteness case and no subtraction.
- Near a point of UnitAddCircle work with norms, not a chart: for |u|, |v| < 1/4 the pair (|u - v|, |u + v|) is (||u| - |v||, |u| + |v|) in one of the two orders (EGF.TorusSink.norm_sub_add); null sets transfer by EGF.TorusSink.volume_normPair_preimage_ne_zero.
- A floor on measurable softmax weights gives no universality on T^2 below 1/11 at a common fixed point (EGF.not_torusWeightFloorUniversal); it does above 1/4 - 1807/1132800 = 0.248404... (EGF.torusWeightFloorUniversal_of_near_quarter).
