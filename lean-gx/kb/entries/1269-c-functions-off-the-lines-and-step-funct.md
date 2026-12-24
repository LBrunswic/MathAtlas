---
id: 1269
title: C^∞ functions off the lines, and step functions under a rough Cauchy surface: TimeStep
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-time-step. GX/Lorentz/TimeStep.lean. A function M → ℝ is C^∞ at a regular point if it is so read in every isomorphism to ũAdS₃ (IsSmoothAt); one chart is enough (of_chart), and dT(v) > 0 for v future causal passes from chart to chart by exists_transition. These clauses are empty at a singular point, and IsNondecAt alone is empty where T is not differentiable. To build a function that increases along the causal curves below a surface S: g(t − w) above a cap w which is over S at the edge of the chart, 0 elsewhere; ask its properties on J⁻(S) only, where near each point it is the formula or 0. A causal curve of J⁻(S) that enters the region of a cap stays there (IsCap.le_region). exists_countable_timeSteps gives countably many steps whose strict sets cover M, from any time function with Cauchy levels. Trap for a sum of them: when S is not compact a locally finite sum of caps is positive on S but not bounded below; put a factor on each cap after shrinking the cover (exists_rising). Mathlib's implicit function theorem gives C^∞ at the base point only: apply it at each nearby point and use uniqueness.
