---
id: 1279
title: A time function defined off a closed set is carried across it by its two-sided values, not by extension
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-time-across-lines. T is a time function on the regular part only and may jump at the lines. Do not extend it. For a ∈ ℝ take the points after a regular y with T y > a, and those before a regular y with T y < a: they are open, disjoint, and what is left has two sides in M (GX.TimeAcrossLines.isSided_value; the proof looks at the first step of a causal curve, exists_first_step). A step function exists under every closed set with two sides that fill M (exists_timeStep_of_isSided), and a countable sum of steps is a time function (exists_sum_of_timeSteps). No Cauchy surface is used. To state something on M* as a spacetime of its own, use A.restrictOpens A.regOpens, and isTimeFunctionFor_reg_iff to go back to relations on M. A cheap spacetime with a particle that is not globally hyperbolic: GX.TimeAcrossLines.punctured. A notion of time function needs « continuous » and « strict along every causal curve »: without the first, or with strictness along the time-like curves only, « stably causal if and only if there is a time function » is false.
