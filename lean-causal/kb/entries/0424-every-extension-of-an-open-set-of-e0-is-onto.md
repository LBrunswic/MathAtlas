---
id: 0424
title: "Every extension of an open set of E₀ is onto: an exit sequence and a trapped ray, without holonomy"
kind: pattern
created: 2026-12-28
---
`Causal.Remarks.SingularBTZMaximal` and its `.Extension`, `.Rays`, `.Chains`, `.Example`.

**To prove that every extension `N` of a given `X ⊆ E₀` is onto**, do not develop `N`. Take a causal curve that leaves `X` at `z₁`: its points are
a monotone sequence of `X` that converges to `z₁` in `N` (`exists_exit_sequence`). In `E₀`:
* it converges to a point of `X`: then this point is `z₁`, a contradiction;
* it converges outside `X`: exclude it by the shape of `X`, or because the Cauchy surface is then reached near the limit and not in a compact set;
* its time is not bounded: a complete vertical ray is trapped in a compact diamond of `N`, so converges, which a flat chart, or the radius at a BTZ
  point (`e0Gauge`), forbids (`no_regular_ray`, `no_axis_ray`).

The two criteria are `Dev.surjective_of_btz` and `Dev.surjective_of_cauchy`.

**Angles.** A singular line is an inextensible causal curve, so meets each Cauchy surface (`exists_mem_sing_of_isCauchySurface`): a Cauchy
extension has no new angle. A BTZ-extension adds the angle `0` only. So state a theorem on maximality for every set `A` of angles, and compare the
classes by a lemma (`isCauchyMaximalIn_iff`, `isBTZMaximalIn_iff`).

**`M₂` exists** (entry 0425), so the theorem applies to every connected globally hyperbolic `M₀`.

**An open set of `N` as an extension**, with the induced structure: `openCauchyExtension`, `openBTZExtension`.

**« Globally hyperbolic ».** For the paper it is « has a Cauchy surface »; in `CauchyExtension` and `BTZExtension` it is « causal, with compact
diamonds ». The two agree for singular flat spacetimes by files of the scaffold that wait on OQ-202 (`CausalScaffold.SingularBTZMaximalPaper`).
