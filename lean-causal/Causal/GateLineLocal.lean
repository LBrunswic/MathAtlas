import Causal.CBG.CausalConvex
import Causal.LadderLocal

/-!
# The gated line's local facts: locally push-up and not push-up; causally open in the future, locally causally open on both sides, and not causally open in the past

**Moved** (T-abs-gluing-field; DEC-167, DEC-309). A causality glues, so the objects which do not
glue are precausalities, and what is proved of them is stated on precausalities. From this module,
under the same full names unless said: `gateLine_pushUpOn`, `gateLine_locallyPushUp`,
`gateLine_not_pushUp`, `gateLine_preimage_inl_Jplus`, `gateLine_isOpen_Jplus`,
`gateLine_causallyOpenFuture`, `gateLine_preimage_inl_Jminus`, `gateLine_isOpen_Jminus`,
`gateLine_locallyCausallyOpen`, `gateLine_Jminus_star`, `gateLine_not_isOpen_Jminus_star`,
`gateLine_not_causallyOpenPast`, `gateLine_not_causallyOpen`, `gateLine_stronglyCausalOpen`,
`gateLine_stronglyCausal`, `gateLine_separates_causallyOpen`, `gateLine_separates_pushUp`, in
`Causal.NoGluing.GateLine`. Where the text below calls one of them a causality, read a precausality
with an open chronology.

Programme target `T-abs-gateline-local` (`programme/roadmap.toml:632`; layer 1, no label of
`ETT.tex`; ETT-layer imports only, no model, no metric notion). The gated line `Causal.gateLine`
(a precausality, in `Causal.NoGluing.GateLine`) is the timelike line on `ℝ ⊕ Unit` plus an isolated point
`⋆ = inr ()`: `inl a ≤_U inl b` iff `a ≤ b` and `[a, b] ⊆ U`; `inl a ≤_U ⋆` iff `a ≤ 10` and
`inl a, ⋆, inl 5 ∈ U`; `⋆ ≤_U ⋆` iff `⋆ ∈ U`; `≪` only on the line.

**`T-abs-gateline-local/1-locally-push-up`** — `gateLine_locallyPushUp`; its local form
`gateLine_pushUpOn` (push-up on every open missing `⋆` or the gate `inl 5`).
**`T-abs-gateline-local/2-not-push-up`** — `gateLine_not_pushUp` (`0 ≪ 1 ≤ ⋆`, nothing `≪ ⋆`).
**`T-abs-gateline-local/3-causally-open-future`** — `gateLine_causallyOpenFuture`, through
`gateLine_preimage_inl_Jplus` (the line part of `J⁺_U(A)` is the timelike line's).
**`T-abs-gateline-local/4-not-causally-open`** — `gateLine_Jminus_star`
(`J⁻_M(⋆) = (−∞, 10] ∪ {⋆}`), `gateLine_not_isOpen_Jminus_star`, `gateLine_not_causallyOpen`,
`gateLine_not_causallyOpenPast`.
**`T-abs-gateline-local/5-locally-causally-open`** — `gateLine_locallyCausallyOpen`; its local
form `gateLine_isOpen_Jminus` (`J⁻_U(V)` open whenever `U` misses `⋆` or the gate).
**`T-abs-gateline-local/6-separations`** — `gateLine_separates_causallyOpen` (the printed `J⁺`
form of `def:causally_open_spacetime_open` is strictly weaker than DEC-8's two-sided reading for precausalities,
with global hyperbolicity, strong causality, curves extending, local push-up and two-sided local
causal openness, and without absolute minimality), `gateLine_separates_pushUp` (local push-up and
the rest, without causal arc-connectedness and without push-up).
Beyond the target: the gated line is strongly causal, both forms (`gateLine_stronglyCausalOpen`,
`gateLine_stronglyCausal`), conjoined into both separations.

> Let $M$ be a topological spacetime. The causality of $M$ is open, and $M$ is causally open, if
> for every open subset $\U$ of $M$ and every open subset $\V\subset \U$ the set $J^+_\U(\V)$ is
> open. (`def:causally_open_spacetime_open`, `ETT.tex:694–697`; read with `J^±` by DEC-8)

> Let $M$ be a causally arc-connected topological spacetime and let $(\U_i)_{i\in I}$ be a cover
> of $M$ by open subsets each having the push-up property. Then $M$ has the push-up property.
> (`lem:pushup_local`, `ETT.tex:557–560`)

> If $M$ is absolutely minimal and if for every $p\in M$ there exists a neighbourhood $\U$ of $p$
> whose causality is open, then the causality of $M$ is open.
> (`prop:topological_spacetime_absolutely_minimal`, `ETT.tex:698–701`)

> The gated line's local facts: locally push-up and not push-up (0 ≪ 1 ≤ ⋆, nothing ≪ ⋆),
> two-sided locally causally open, causally open in the future and NOT causally open in the past
> (J⁻({⋆}) = (−∞, 10] ∪ {⋆} is not open), so that the printed J⁺-only causal openness is strictly
> weaker than DEC-8's two-sided reading — proved, or refuted by a counterexample
> (`programme/roadmap.toml:633`)

## Hypothesis checklist

| target claim | here |
|---|---|
| locally push-up: `{⋆}` and the line are opens with push-up | ✓ proved, more generally on every open missing `⋆` or the gate (`gateLine_pushUpOn`) |
| not push-up: `0 ≪ 1 ≤ ⋆`, nothing `≪ ⋆` | ✓ proved at `U = ⊤` |
| causally open in the future: `J⁺_U(V)` is its line part, open as on the timelike line, plus possibly `⋆` | ✓ proved, the line part being exactly the timelike line's `J⁺` (`gateLine_preimage_inl_Jplus`) |
| two-sided locally causally open | ✓ proved, with the line as neighbourhood of `inl a` and `{⋆}` of `⋆`; past side on every open missing `⋆` or the gate |
| not causally open in the past: `J⁻({⋆}) = (−∞, 10] ∪ {⋆}` not open | ✓ proved, with `V = {⋆}` open and `U = ⊤` |

## SCOPE (disclosed)

* **The outcome, as a finding**: the gated line has `CausallyOpenFuture`
  (`def:causally_open_spacetime_open` as printed) and not `CausallyOpen` (DEC-8's reading), so the
  printed definition is strictly weaker than the definition of record — for precausalities
  (kb/0014), since the gated line does not glue; the gap sits at one
  point, the isolated `⋆`, whose past `J⁻_M(⋆) = (−∞, 10] ∪ {⋆}` has the closed end `10`. The
  keeper's argument (`programme/roadmap.toml:642`) is confirmed in every part; nothing was
  refuted.
* **The first non-implication needs a precausality that does not glue.** The gated line is not absolutely minimal
  (`gateLine_not_absolutelyMinimalOn`) and not causally arc-connected
  (`gateLine_cauchyInclusion_not_causallyConvex`, fifth conjunct): with absolute minimality,
  local two-sided causal openness gives causal openness
  (`AbsolutelyMinimal.causallyOpen_of_locallyCausallyOpen`), and with causal arc-connectedness
  local push-up gives push-up (`lem:pushup_local`). The separations say that neither hypothesis
  can be dropped. For causal openness they say nothing about a local causality (kb/0019); for
  push-up, a witness must fail arc-connectedness, and whether absolute minimality plus local push-up
  gives push-up on a T1 space is argued (an auditor's sketch), not in Lean.
* **The opens chosen are the large ones**: push-up and past causal openness hold on every open
  missing `⋆` or the gate `inl 5` (`gateLine_pushUpOn`, `gateLine_isOpen_Jminus`). Both fail on
  `⊤`; which other opens containing both `⋆` and the gate they fail on is not stated.
* **No separation, no countability is used**; `ℝ ⊕ Unit` is Hausdorff and second countable
  (mathlib instances), one of ETT's spacetimes, so the separations are ladder `[[fails]]` with
  the ambient space. Time functions and tarentin of the gated line are
  `T-abs-gateline-witnesses`'s, in another module; not stated here.
* **Strong causality is beyond the target** (not in its `uses`): stated because it is cheap — a
  segment of the line and `{⋆}` are causally convex in `M` — and it adds `strongly_causal(_open)`
  to the `from` of each separation.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Sum

/-- The trace of an open set of the gated line on the line, as an open set of `ℝ`. -/
def gateLineTrace (U : Opens (ℝ ⊕ Unit)) : Opens ℝ :=
  ⟨inl ⁻¹' (U : Set (ℝ ⊕ Unit)), U.isOpen.preimage continuous_inl⟩

/-- The line of the gated line, as an open set. -/
def gateLineLine : Opens (ℝ ⊕ Unit) := ⟨range inl, isOpen_range_inl⟩

variable {U V W : Opens (ℝ ⊕ Unit)}

end Causal
