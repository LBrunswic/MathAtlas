---
id: 0094
title: "Causal bubbles of a Hölder metric: where K = I and where it is not"
kind: pattern
created: 2026-12-24
---
- `Lorentz.CausalBubble.holderTime ha` is Chruściel–Grant's Example 1.11, `-(du + (1 - |u|^a) dx)² + dx²`, for `a > 0`: a C⁰ spacetime of dimension 2, with push-up and causal plainness iff `a ≥ 1`, and causal for `a < 1`. Try on it any statement that claims a Lipschitz result for C⁰ metrics.
- For `0 < a < 1`, `J⁺(p)` has a causal bubble iff `u(p) ≤ 0`, but `K⁺(p) ≠ I⁺(p)` iff `u(p) < 0`. On the axis the bubble is lost by moving `p` up; below it, the bubble moves with `p`. A bubble alone decides nothing about `K` (lean-causal kb 0192).
- `≪` is open in `M × M` for every continuous metric (`TimeOrientation.isOpen_setOf_prod_lt`), so `I⁺(p) ⊆ K⁺(p)` (`TimeOrientation.Iplus_subset_Kplus`). For the other inclusion at one point, push-up on a future set that contains the points just above `p` is enough (`Kplus_eq_Iplus`).
- To bound cones by a function `wave` that is not differentiable on a line, split the curve at its zeros. A timelike curve crosses `u = 0` once, upwards (`IsTimeCurve.pos`); a causal one may stay on it, and there `wave` decreases, which is the bubble.
- A curve that keeps `u ≥ m` when `u' ≥ 0` is known only near `u = m`: `IsClosed.Icc_subset_of_forall_exists_gt` (`IsConeCurve.le_of_le`); no strict inequality and no Lipschitz field.
- Past from future when the spacetime has a time-reversing isometry `e`: `Causal.IsCausalIso C C.dual e` (`isCausalIso_neg`), then `mem_Kplus_of_isCausalIso`.
- Push-up on an open set where the metric is smoother: `rw [Causal.Causality.pushUpOn_iff_toSubtype, ← TimeOrientation.restrict_causality]`, then `causality_pushUp` of the restriction (`pushUpOn_offAxis`).
