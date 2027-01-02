# Common brief: the four hierarchies (lecture notes `lectures/ett`, Chapter 4)

The author, 2027-01-02: the hierarchy of Section 4.7 mixes several ones, « topological », « causal: properties stated on the causality itself and in the space of causalities », « curves: […] existence of
limit of causal curves, closure of space of causal curves between two events », « clock ». No roadmap block, no paper label: the statements below are of record. Mark no label.
Everything is on `≤` alone; « causally arc-connected » is `C.forget.CausallyArcConnected` (`Causal.OneRelation`); state the theorems for it, and for `C.CausallyArcConnected` if it costs nothing. « Topological spacetime »: Hausdorff, second countable.
Rules: `docs/CAMPAIGN.md`. Only your files and your campaign directory. `taskset -c 0-15 lake env lean <file>`; at the end build your own modules, under `flock /tmp/lean-causal.build.lock`. Never `pkill`/`kill`. No git writing. No `sorry`, no
axiom; any added hypothesis is reported. If a statement is false give the counter-example. ETT layer imports only (no metric, no `Causal.Model.*`, `Causal.Minkowski`), except in `Example*` files. Docstrings: hypothesis checklist, SCOPE, Provenance. Graduation target: `Causal/Hierarchy/`.

# Target T-abs-curve-space (file `Hierarchy/CurveSpace.lean`, split if useful)

A *causal segment* from `p` to `q`: the image `c '' [0,1]` of a causal curve `c : [0,1] → M` of `M` with `c 0 = p`, `c 1 = q`. The set `𝒮(p,q)` of the causal segments has the topology of the non-empty compact sets (Vietoris, or the Hausdorff distance of
a distance of `M`: `M` is metrizable when it is locally compact, Hausdorff, second countable; `TopologicalSpace.NonemptyCompacts`; choose what mathlib has, and say that the topology does not depend on the distance if you use one).

1. **Limits of curves.** `M` locally compact spacetime, causally arc-connected, without time loop, `≤` closed in `M × M`. `Γ_n` a causal segment from `p_n` to `q_n`, all contained in one compact set, `p_n → p`, `q_n → q`. Then a subsequence of `(Γ_n)` converges, to a causal segment from `p` to `q`; and every limit of a subsequence is one.
   Proof: the compact sets of a compact metrizable space form a compact space. A limit `Γ` is connected (limit of connected compact sets), totally ordered by `≤` (`≤` closed), with least element `p` and greatest `q`. `M` is stably causal since `≤` is closed without loop (`stablyCausal_of_isClosed_le`), so it has a strict
   clock `T` (`StablyCausal.hasTimeFunction`, locally compact). `T` is injective on `Γ`, and `T(Γ) = [T p, T q]`; so `T : Γ → [T p, T q]` is a homeomorphism, and its inverse `c` is continuous, non-decreasing for `≤`. `M` is strongly causal (`stronglyCausal_of_isClosed_le`): for `s ≤ s'` near `t`, a causal curve from `c s` to `c s'` stays in a small
   causally convex neighbourhood, so `c s ≤_V c s'`: `c` is a causal curve.
2. With `T` as the parameter (the affine parameter from `T p_n` to `T q_n`), the curves converge uniformly (for a distance of `M`) along the same subsequence.
3. **Compactness of the space of curves.** `M` a spacetime, causally arc-connected, without time loop. (a) If `𝒮(p,q)` is compact for all `p, q`, then `M` is globally hyperbolic [the union of a compact family of compact sets is compact, and `J(p,q)` is this union]. (b) If `M` is tarentin and globally hyperbolic, `𝒮(p,q)` is compact for all `p,q` [`≤` is closed; `M` is locally compact, see 4]. So for `M` tarentin, causally
   arc-connected, without time loop: globally hyperbolic iff all the `𝒮(p,q)` are compact.
4. A tarentin spacetime with compact intervals is locally compact. (Look for it first.)
