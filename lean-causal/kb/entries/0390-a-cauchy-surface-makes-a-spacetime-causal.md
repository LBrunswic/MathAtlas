---
id: 0390
title: "A Cauchy surface makes a spacetime causal once points can be avoided: the chronal detour, and the count on the image"
kind: pattern
created: 2026-12-24
---
`Causal.CauchyCausal`, `Causal.CauchyCausal.Instances`, `Causal.Model.CauchyCausal` (`theo:geroch_mr`, unmarked).

**A loop is an inextensible curve.** For `p ≤ q ≤ p`, `p ≠ q`, `Causality.exists_inextensible_loop` gives an inextensible causal
curve over `ℝ` in the class of `p`: a periodic map with two values has no limit. It meets a Cauchy surface `S` at some `s`, and every
inextensible causal curve that meets the class of `s` passes through `s` (`IsCauchySurfaceOn.exists_forced_point`).

**To prove `IsCausal` from a Cauchy surface**, use `IsCauchySurface.isCausal_of_chronalDetour`: push-up,
`NonemptyChronalCones`, and `HasChronalDetourAt ⊤ s` at each `s ≪ s`. Do not assume `AvoidsLoopPoints`: with a Cauchy surface it is
equivalent to the conclusion.

**The detour in a chart** of a Lorentzian manifold of dimension at least 2 (by hand; in Lean for `ℝ × E`,
`static_hasChronalDetourAt`, and through charts, `ChartIso.hasChronalDetourAt`). Take `N ∋ s` open with a function `t`
strictly increasing along the causal curves of `N` and with `s` not isolated in `{t = t(s)}`. If `a ≪_N s ≪_N b`, the open set
`I⁺_N(a) ∩ I⁻_N(b)` contains `s`, hence some `m ≠ s` with `t(m) = t(s)`. A causal curve of `N` from `a` to `m`, or from `m` to `b`, is at
the time `t(s)` only at `m`, so it avoids `s`: `a ≤ b` in `N ∖ {s}`. No convexity, no straight segment.

**The count.** `IsCauchySurface` counts the points of the image, not the parameters. So `{0}` is a Cauchy surface of
`timelikeCircle`, which is not causal, though `t ↦ t mod 1` passes through `0` at every integer. Say so when you cite it as a
counterexample in dimension 1: with parameters counted, a Cauchy surface excludes loops at once.
