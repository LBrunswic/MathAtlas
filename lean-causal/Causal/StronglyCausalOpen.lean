import Causal.GlobalHyperbolicity
import Causal.LevinTimeFunction
import Causal.StrongCausalityCriteria

/-!
# Strong causality in the open form, where the causal relation is closed

Programme target `T-abs-strongly-causal-open-separation`, the converse direction
(`programme/roadmap.toml`; layer 1: ETT-layer imports, no model, no metric notion). **No label is
marked.** It serves the two readings of `def:strongly_causal_spacetime`: `StronglyCausal`
(neighbourhoods, DEC-7) and `StronglyCausalOpen` (open neighbourhoods).

> The converse where ≤ is closed: causal, causally arc-connected, locally compact, ≤ closed gives the
> open form, no causal openness asked. (`programme/roadmap.toml`, title)

## What is proved (no `sorry`)

1. `Causality.StronglyCausal.stronglyCausalOpen_of_isClosed_le` (T2, locally compact): strongly causal
   and `≤_M` closed give the open form. In a compact causally convex neighbourhood `H` of `p`, the
   compact set `H ∖ interior H` is `G₁ ∪ G₂`, compact, with no point of `G₁` after `p` and none of `G₂`
   before `p`; `interior H ∖ (J⁻(G₁) ∪ J⁺(G₂))` is open, causally convex and contains `p`.
2. `Causality.IsCausal.stronglyCausalOpen_of_isClosed_le`: the target's converse, with
   `stronglyCausal_of_isClosed_le`.
3. `Causality.GloballyHyperbolic.stronglyCausalOpen_of_tarentin` (T2):
   `globally_hyperbolic ∧ tarentin ⇒ strongly_causal_open`. Local compactness is not asked: it follows
   from the two (`locallyCompactSpace_of_globallyHyperbolic`).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| causal, causally arc-connected | ✓ carried in 2; ⚠ weakened in 1: strong causality alone |
| locally compact, Hausdorff | ✓ carried in 1 and 2; ⚠ weakened in 3: Hausdorff only |
| `≤_M` closed | ✓ carried; needed: `Causal.laneCausality_separates` (`Causal.StronglyCausalOpen.Lanes`), on `ℝ²` |
| causally open | not asked (`GloballyHyperbolic.stronglyCausalOpen` asks it) |

## SCOPE (disclosed)

* Whether local compactness is needed in 1 and 2 is not settled.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable {C : Causality M}

/-- **Strong causality in the open form where `≤_M` is closed**: a strongly causal causality on a
locally compact Hausdorff space whose relation `≤_M` is closed in `M × M` has, at each point, a basis
of open sets causally convex in `M`. No causal openness, no tarentin, no arc-connectedness. -/
theorem StronglyCausal.stronglyCausalOpen_of_isClosed_le [LocallyCompactSpace M] [T2Space M]
    (h : C.StronglyCausal) (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) :
    C.StronglyCausalOpen := by
  intro p U hU
  have hcaus := h.isCausal
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds hU
  obtain ⟨V, hV, hVK, hVconv⟩ := h p K hK
  obtain ⟨K', hK', hK'V, hK'c⟩ := local_compact_nhds hV
  -- the hull of `K'`: compact, causally convex, a neighbourhood of `p` inside `U`
  set H : Set M := C.Jplus ⊤ K' ∩ C.Jminus ⊤ K' with hHdef
  have hHV : H ⊆ V := by
    rintro z ⟨⟨a, ha, haz⟩, ⟨b, hb, hzb⟩⟩
    exact hVconv.2 a (hK'V ha) b (hK'V hb) (mem_diamond.2 ⟨haz, hzb⟩)
  have hK'H : K' ⊆ H := fun x hx => ⟨⟨x, hx, C.le_refl trivial⟩, ⟨x, hx, C.le_refl trivial⟩⟩
  have hHc : IsCompact H := hKc.of_isClosed_subset
    ((isClosed_Jplus_of_isCompact hle hK'c).inter (isClosed_Jminus_of_isCompact hle hK'c))
    (hHV.trans hVK)
  have hpH : p ∈ interior H := mem_interior_iff_mem_nhds.2 (mem_of_superset hK' hK'H)
  have hsec₁ : IsClosed {z | C.le ⊤ p z} := hle.preimage (Continuous.prodMk_right p)
  have hsec₂ : IsClosed {z | C.le ⊤ z p} := hle.preimage (Continuous.prodMk_left p)
  -- the part of `H` off its interior, cut in two
  have hF : IsCompact (H \ interior H) := hHc.diff isOpen_interior
  obtain ⟨G₁, G₂, hG₁, hG₂, hG₁s, hG₂s, hG⟩ := hF.binary_compact_cover hsec₁.isOpen_compl
    hsec₂.isOpen_compl (fun z hz => by
      by_contra hn
      simp only [mem_union, mem_compl_iff, mem_setOf_eq, not_or, not_not] at hn
      exact hz.2 (hcaus hn.1 hn.2 ▸ hpH))
  have hO : IsOpen (interior H \ (C.Jminus ⊤ G₁ ∪ C.Jplus ⊤ G₂)) := isOpen_interior.sdiff
    ((isClosed_Jminus_of_isCompact hle hG₁).union (isClosed_Jplus_of_isCompact hle hG₂))
  refine ⟨⟨_, hO⟩, ⟨hpH, ?_⟩, fun z hz => hKU (hVK (hHV (interior_subset hz.1))),
    fun _ _ => trivial, ?_⟩
  · rintro (⟨g, hg, hpg⟩ | ⟨g, hg, hgp⟩)
    · exact hG₁s hg hpg
    · exact hG₂s hg hgp
  · rintro x ⟨hxH, hx⟩ y ⟨hyH, hy⟩ z hz
    obtain ⟨hxz, hzy⟩ := mem_diamond.1 hz
    have hz₁ : z ∉ C.Jminus ⊤ G₁ := fun ⟨g, hg, hzg⟩ => hx (Or.inl ⟨g, hg, C.le_trans hxz hzg⟩)
    have hz₂ : z ∉ C.Jplus ⊤ G₂ := fun ⟨g, hg, hgz⟩ => hy (Or.inr ⟨g, hg, C.le_trans hgz hzy⟩)
    obtain ⟨⟨a, ha, hax⟩, -⟩ := interior_subset hxH
    obtain ⟨-, ⟨b, hb, hyb⟩⟩ := interior_subset hyH
    have hzH : z ∈ H := ⟨⟨a, ha, C.le_trans hax hxz⟩, ⟨b, hb, C.le_trans hzy hyb⟩⟩
    refine ⟨?_, fun h => h.elim hz₁ hz₂⟩
    by_contra hni
    rcases (hG.subset ⟨hzH, hni⟩ : z ∈ G₁ ∪ G₂) with hg | hg
    · exact hz₁ ⟨z, hg, C.le_refl trivial⟩
    · exact hz₂ ⟨z, hg, C.le_refl trivial⟩

/-- **The converse of the target**: a causal, causally arc-connected causality on a locally compact
Hausdorff space whose relation `≤_M` is closed is strongly causal in the open form. No causal openness.
-/
theorem IsCausal.stronglyCausalOpen_of_isClosed_le [LocallyCompactSpace M] [T2Space M]
    (hcaus : C.IsCausal) (hC : C.CausallyArcConnected)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) : C.StronglyCausalOpen :=
  (stronglyCausal_of_isClosed_le hC hcaus hle).stronglyCausalOpen_of_isClosed_le hle

/-- **`globally_hyperbolic ∧ tarentin ⇒ strongly_causal_open`** (T2): `prop:GH_fortement_causal` in the
open form, without the causal openness that `GloballyHyperbolic.stronglyCausalOpen` asks, and with no
other hypothesis: `≤_M` is closed (`GloballyHyperbolic.isClosed_le`) and `M` is locally compact. -/
theorem GloballyHyperbolic.stronglyCausalOpen_of_tarentin [T2Space M] (hG : C.GloballyHyperbolic)
    (hT : C.Tarentin) : C.StronglyCausalOpen := by
  haveI : LocallyCompactSpace M := locallyCompactSpace_of_globallyHyperbolic hT hG
  exact (hG.stronglyCausal hT).stronglyCausalOpen_of_isClosed_le (hG.isClosed_le hT)

end Causality

end Causal
