import Causal.CompactSlabs
import Causal.NoGluing.Curves

/-!
# Chronal neighbours in an open set, and causal relations that agree there, for precausalities

Programme target `T-abs-gluing-witnesses` (DEC-309; `lean-causal/docs/GLUING-DESIGN.md`, § 2). No
label of `ETT.tex` is certified here. ETT-layer imports only, no model, no metric notion.

> **The predicates.** […] A predicate that a restated theorem needs is stated at `Precausality`,
> in the same words, with a bridge proved by `Iff.rfl` […] (`docs/GLUING-DESIGN.md`, § 2)

* `Precausality.ChronalNeighboursOn` is `Causality.ChronalNeighboursOn` (`Causal.CompactSlabs`)
  word for word, with the bridge `Causality.chronalNeighboursOn_iff_toPrecausality`.
* `Precausality.causalCurveOn_of_agree`, `causalCurveIn_of_agree`, `inextensible_of_agree` and
  `isCauchySurfaceOn_of_agree` are the lemmas of the same names of `Causal.NestedCausalities`,
  for precausalities: two precausalities with the same causal relations on the open subsets of
  `W` have the same causal curves, the same inextensible curves and the same Cauchy surfaces of
  `W`.

## SCOPE (disclosed)

* The Cauchy surfaces are those of `Precausality.IsCauchySurfaceOn` (`Causal.NoGluing.Curves`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

universe u

variable {M : Type u} [TopologicalSpace M]

/-- **Chronal neighbours in every open subset of `W`**: `ChronalNeighbours` for the open set `W`
seen as a spacetime (kb/0001). -/
def Precausality.ChronalNeighboursOn (P : Precausality M) (W : Opens M) : Prop :=
  ∀ V : Opens M, V ≤ W → ∀ v ∈ V, (∃ p ∈ V, P.lt V p v) ∧ ∃ p ∈ V, P.lt V v p

theorem Causality.chronalNeighboursOn_iff_toPrecausality (C : Causality M) (W : Opens M) :
    C.ChronalNeighboursOn W ↔ C.toPrecausality.ChronalNeighboursOn W := Iff.rfl

namespace Precausality

variable {P Q : Precausality M} {W : Opens M} {S : Set M} {I : Set ℝ} {c : ℝ → M}

theorem chronalNeighboursOn_top : P.ChronalNeighboursOn ⊤ ↔ P.ChronalNeighbours :=
  ⟨fun h => ⟨fun V v hv => (h V le_top v hv).1, fun V v hv => (h V le_top v hv).2⟩,
    fun h V _ v hv => ⟨h.1 V v hv, h.2 V v hv⟩⟩

theorem ChronalNeighbours.chronalNeighboursOn (h : P.ChronalNeighbours) (W : Opens M) :
    P.ChronalNeighboursOn W := fun V _ v hv => ⟨h.1 V v hv, h.2 V v hv⟩

theorem causalCurveOn_of_agree (h : ∀ V : Opens M, V ≤ W → ∀ x y, P.le V x y ↔ Q.le V x y)
    {a b : ℝ} (hc : P.CausalCurveOn W c a b) : Q.CausalCurveOn W c a b where
  mem := hc.mem
  rel t ht N hN htN := by
    obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht N hN htN
    exact ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => (h N hN _ _).1 (hrel s hs s' hs' h1 h2 h3)⟩

theorem causalCurveIn_of_agree (h : ∀ V : Opens M, V ≤ W → ∀ x y, P.le V x y ↔ Q.le V x y)
    (hc : P.CausalCurveIn W I c) : Q.CausalCurveIn W I c :=
  ⟨hc.nonempty, hc.ordConnected, fun a ha b hb => causalCurveOn_of_agree h (hc.curve a ha b hb)⟩

theorem inextensible_of_agree (h : ∀ V : Opens M, V ≤ W → ∀ x y, P.le V x y ↔ Q.le V x y)
    (hc : P.Inextensible W I c) : Q.Inextensible W I c := by
  have h' : ∀ V : Opens M, V ≤ W → ∀ x y, Q.le V x y ↔ P.le V x y :=
    fun V hV x y => (h V hV x y).symm
  refine ⟨causalCurveIn_of_agree h hc.1, fun ⟨I', c', hext⟩ => hc.2 ⟨I', c', ?_⟩⟩
  exact ⟨causalCurveIn_of_agree h' hext.curve, hext.reparam, hext.grows⟩

/-- Two precausalities with the same causal relations on the open subsets of `W` have the same
Cauchy surfaces of `W`. -/
theorem isCauchySurfaceOn_of_agree (h : ∀ V : Opens M, V ≤ W → ∀ x y, P.le V x y ↔ Q.le V x y)
    (hS : P.IsCauchySurfaceOn W S) : Q.IsCauchySurfaceOn W S :=
  fun I c hc => hS I c (inextensible_of_agree (fun V hV x y => (h V hV x y).symm) hc)

end Precausality

end Causal
