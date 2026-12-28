---
id: 0410
title: "Count steps, not length: the curves of the enlargements in a compact set, and the stability of hyperbolicity"
kind: pattern
created: 2026-12-28
---
`Causal.Cone.Count.*`, `Causal.Cone.Stable` (Bernard–Suhr, arXiv 1512.08410, Lemma 5.12, Corollaries 5.13, 5.14, 1.7).

**The bound.** `C` hyperbolic, `D n` closed cone fields decreasing to it (`hull (Ω n)` for an enlarging sequence, kb/0406), `K` compact. Cover `K` by finitely many `StepChart`s (`ClosedConeField.exists_stepCharts`) and cut a curve greedily
(`IsLipCurve.exists_cut`): a full step moves by at least `r` in its chart. For `n` large no chain of `N` full steps of `D n` lies in `K` (`IsHyperbolic.exists_bound`). Otherwise the limits along `hyperfilter ℕ` form an endless chain of `C` in
`K`, which converges (kb/0408), while each of its steps moves by at least `r`. No arc length, no complete limit curve, no diagonal extraction.

**What it gives.** `IsHyperbolic.coneLe_of_mem_closure`, `exists_no_loop`, `exists_J_subset`. For one field not known to be hyperbolic: `ClosedConeField.isClosed_coneLe_of_joinedIn`. The form is asked over `K` only, so `K` may be a compact set off
which the field is wider.

**Stability.** `IsHyperbolic.exists_enlargement`. The patched field is inside the `j`-th enlargement off the interior of `K j`. To close its `≤`, do not count pieces: induct on `j`. A curve in `K (j+2)` avoids `K j`, or goes to its first point in `K j`,
stays in `K (j+1)` until its last one, however often it leaves and comes back, then goes away; and a composition of closed relations through a compact set is closed (`isClosed_comp`).

**Pitfalls.** Causal is not enough for the bound: an irrational flow on the torus. In files that open `ContDiff`, `ω` is notation.
