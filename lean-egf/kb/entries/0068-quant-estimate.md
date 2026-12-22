---
id: 0068
title: Sample sizes for Algorithm 1's loss estimate: Hoeffding on path functionals, unbiased for the truncated occupation
kind: pattern
created: 2026-12-22
---
Found by T-egf-quant-estimate (EGF/Quant/Estimate.lean) and its audits (AUDIT-1 major, fixed; AUDIT-2 clean).
- Expectations of a function of the whole past of the sampler: GenerativeFlow.lintegral_past_mul_next (pathLaw_pair only sees two consecutive times); then induct on n for product weights.
- A Hoeffding sample size with no case split at zero range: apply the inequality at width w = sqrt(2 N eta^2 / log(2/delta)) >= b - a (hoeffding_pi_confidence).
- Before calling a planned form false, check its centre: an empty batch breaks a bound centred at the loss (not_kappaBatchSizeAtLoss), not one centred at the estimate's mean (klwfmEstimate_confidence_mean).
- Passing an a.e. predicate through a lemma with p : S -> Prop implicit can time out in unification: give (p := fun s => ...) explicitly.
- Summable.sum_add_tsum_nat_add' (primed) is the form that works in ENNReal; the unprimed one needs a group.
