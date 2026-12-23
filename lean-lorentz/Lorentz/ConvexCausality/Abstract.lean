import Lorentz.GloballyHyperbolic
import Causal.Static

/-!
# A causal space with a closed `≤`: strong causality, and no imprisoned curve

Model-free lemmas for the causality of a convex neighbourhood (programme target `T-lor-exp-convex`).
They are stated for any `Causal.Causality`; the consumers read them on the spacetime `V`.

* `Causal.Causality.stronglyCausal_of_isClosed_le`: on a locally compact Hausdorff space, a causally
  arc-connected causality that is causal and has a closed `≤` is **strongly causal** (ladder
  `strongly_causal`).
* `Causal.Causality.Inextensible.forall_notMem_of_isCompact`: an inextensible causal curve is **eventually
  outside every compact set, at both ends**, when moreover the `J^±(x)` are closed and different from `{x}`.
  `Causal.Causality.Inextensible.exists_notMem_of_isCompact`: so it leaves the set after and before each time.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `X` locally compact and Hausdorff | ✓ carried by the first statement; not used by the second |
| causally arc-connected, causal | ✓ carried |
| `≤` closed in `X × X` | ✓ carried by the first; ⚠ weakened in the second to `J^±(x)` closed for every `x` |
| strongly causal | the conclusion of the first; ✓ carried by the second |
| globally hyperbolic | not used |

## SCOPE (disclosed)

* Nothing is said of a curve that is not inextensible, nor of a compact set of a larger space: `K` is a compact
  subset of `X` itself.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter TopologicalSpace

namespace Causal.Causality

variable {X : Type*} [TopologicalSpace X] {C : Causality X}

/-- **Closed and causal gives strongly causal**, for a causally arc-connected causality on a locally
compact Hausdorff space. A causal curve from near `p` to near `p` that leaves a compact neighbourhood `K` of
`p` crosses the boundary of `K` at some `z`; in the limit `p ≤ z ≤ p`. -/
theorem stronglyCausal_of_isClosed_le [LocallyCompactSpace X] [T2Space X]
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal)
    (hcl : IsClosed {z : X × X | C.le ⊤ z.1 z.2}) : C.StronglyCausal := by
  rw [stronglyCausal_iff_diamond_subset]
  intro p U hU
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds hU
  have hF : IsCompact (frontier K) :=
    hKc.of_isClosed_subset isClosed_frontier hKc.isClosed.frontier_subset
  have h1 : ∀ᶠ q : X × X in 𝓝 (p, p), ∀ z ∈ frontier K, ¬ (C.le ⊤ q.1 z ∧ C.le ⊤ z q.2) := by
    refine hF.eventually_forall_of_forall_eventually fun z hz ↦ ?_
    have h2 : IsClosed {q : (X × X) × X | C.le ⊤ q.1.1 q.2 ∧ C.le ⊤ q.2 q.1.2} :=
      (hcl.preimage (by fun_prop : Continuous fun q : (X × X) × X ↦ (q.1.1, q.2))).inter
        (hcl.preimage (by fun_prop : Continuous fun q : (X × X) × X ↦ (q.2, q.1.2)))
    refine h2.isOpen_compl.mem_nhds fun h3 ↦ ?_
    have h4 : z = p := hcaus h3.2 h3.1
    rw [h4, frontier, Set.mem_sdiff] at hz
    exact hz.2 (mem_interior_iff_mem_nhds.2 hK)
  rw [nhds_prod_eq] at h1
  obtain ⟨V, hV, hVV⟩ := mem_prod_self_iff.1 h1
  refine ⟨V ∩ interior K, inter_mem hV (interior_mem_nhds.2 hK),
    inter_subset_right.trans (interior_subset.trans hKU), fun a ha b hb z hz ↦ ?_⟩
  rw [mem_diamond] at hz
  by_contra hzU
  obtain ⟨c, hc, h0, h2⟩ := (hC ⊤ le_rfl a z).1.1 hz.1
  have hcc : ContinuousOn c (Icc 0 1) := hc.continuousOn C.isRelFamily_le
  obtain ⟨t, ht, hq⟩ : ∃ t ∈ Icc (0 : ℝ) 1, c t ∈ frontier K := by
    by_contra hn
    push Not at hn
    obtain ⟨q, -, h3, h4⟩ := (isPreconnected_Icc.image c hcc) (interior K) Kᶜ isOpen_interior
      hKc.isClosed.isOpen_compl (by
        rintro _ ⟨t, ht, rfl⟩
        by_cases h3 : c t ∈ K
        · by_contra h4
          exact hn t ht ⟨subset_closure h3, fun h5 ↦ h4 (.inl h5)⟩
        · exact .inr h3)
      ⟨a, ⟨0, by simp, h0⟩, ha.2⟩ ⟨z, ⟨1, by simp, h2⟩, fun h ↦ hzU (hKU h)⟩
    exact h4 (interior_subset h3)
  refine hVV (mk_mem_prod ha.1 hb.1) (c t) hq ⟨?_, ?_⟩
  · exact h0 ▸ hc.le_of_le le_rfl ht.1 ht.2
  · exact C.le_trans (h2 ▸ hc.le_of_le ht.1 ht.2 le_rfl) hz.2

/-- The future half of `Inextensible.forall_notMem_of_isCompact`, for a curve over `ℝ`: a cluster point `P` in
`K` is in the causal future of the whole curve, and a causally convex neighbourhood of `P` holds the tail. -/
theorem Inextensible.eventually_notMem_of_isCompact_univ (hC : C.CausallyArcConnected)
    (hcaus : C.IsCausal) (hSC : C.StronglyCausal) (hJ : ∀ x, IsClosed (C.Jplus ⊤ {x}))
    (hJp : ∀ x, C.Jplus ⊤ {x} ≠ {x}) {d : ℝ → X} (hd : C.Inextensible ⊤ univ d) {K : Set X}
    (hK : IsCompact K) : ∀ᶠ s in atTop, d s ∉ K := by
  by_contra hn
  have hf : ∃ᶠ s in atTop, d s ∈ K := by simpa [Filter.Frequently] using hn
  obtain ⟨P, -, hP⟩ := hK.exists_mapClusterPt_of_frequently hf
  have hle : ∀ s, C.le ⊤ (d s) P := fun s ↦ by
    have h1 : P ∈ C.Jplus ⊤ {d s} := by
      refine (hJ (d s)).mem_of_frequently_of_tendsto (?_ : ∃ᶠ y in 𝓝 P, _) tendsto_id
      rw [frequently_iff]
      intro N hN
      obtain ⟨t, ht1, ht2⟩ := ((mapClusterPt_iff_frequently.1 hP N hN).and_eventually
        (eventually_ge_atTop s)).exists
      exact ⟨d t, ht1, Precausality.mem_Jplus_singleton.2 (hd.1.le_of_le trivial trivial ht2)⟩
    exact Precausality.mem_Jplus_singleton.1 h1
  refine Inextensible.not_tendsto_atTop hJ hSC hC hcaus hJp hd P fun U hU ↦ ?_
  obtain ⟨V, hV, hVU, hc⟩ := hSC P U hU
  obtain ⟨s₀, hs₀⟩ := (mapClusterPt_iff_frequently.1 hP V hV).exists
  change ∀ᶠ t in atTop, d t ∈ U
  filter_upwards [eventually_ge_atTop s₀] with t ht
  exact hVU (hc.2 _ hs₀ _ (mem_of_mem_nhds hV)
    (mem_diamond.2 ⟨hd.1.le_of_le trivial trivial ht, hle t⟩))

/-- **An inextensible causal curve is eventually outside every compact set, at both ends**, for a causal,
strongly causal, causally arc-connected causality with closed `J^±(x)` and without a causal end point. The space
need not be Hausdorff, and no global hyperbolicity is asked. -/
theorem Inextensible.forall_notMem_of_isCompact (hC : C.CausallyArcConnected)
    (hcaus : C.IsCausal) (hSC : C.StronglyCausal) (hcp : ∀ x, IsClosed (C.Jplus ⊤ {x}))
    (hcm : ∀ x, IsClosed (C.Jminus ⊤ {x}))
    (hJm : ∀ x, C.Jminus ⊤ {x} ≠ {x}) (hJp : ∀ x, C.Jplus ⊤ {x} ≠ {x}) {I : Set ℝ} {c : ℝ → X}
    (hc : C.Inextensible ⊤ I c) {K : Set X} (hK : IsCompact K) :
    (∃ t₁ ∈ I, ∀ t ∈ I, t₁ ≤ t → c t ∉ K) ∧ ∃ t₁ ∈ I, ∀ t ∈ I, t ≤ t₁ → c t ∉ K := by
  obtain ⟨ψ, hψ, -, hr, hd⟩ := hc.reparam hC hcaus hJm hJp
  have hI : ∀ s, ψ s ∈ I := fun s ↦ hr ▸ mem_range_self s
  constructor
  · obtain ⟨s, hs⟩ := eventually_atTop.1
      (hd.eventually_notMem_of_isCompact_univ hC hcaus hSC hcp hJp hK)
    refine ⟨ψ s, hI s, fun t ht hst ↦ ?_⟩
    obtain ⟨r, rfl⟩ : t ∈ range ψ := hr ▸ ht
    exact hs r (hψ.le_iff_le.1 hst)
  · have hd' := hd.dual_reverse
    rw [Set.neg_univ] at hd'
    obtain ⟨s, hs⟩ := eventually_atTop.1
      (Inextensible.eventually_notMem_of_isCompact_univ (C := C.dual)
        (dual_causallyArcConnectedOn.2 hC) (dual_isCausal.2 hcaus) (dual_stronglyCausal.2 hSC)
        hcm hJm hd' hK)
    refine ⟨ψ (-s), hI _, fun t ht hst ↦ ?_⟩
    obtain ⟨r, rfl⟩ : t ∈ range ψ := hr ▸ ht
    simpa using hs (-r) (by linarith [hψ.le_iff_le.1 hst])

/-- The curve leaves every compact set after and before each of its times. Corollary of
`Inextensible.forall_notMem_of_isCompact`. -/
theorem Inextensible.exists_notMem_of_isCompact (hC : C.CausallyArcConnected)
    (hcaus : C.IsCausal) (hSC : C.StronglyCausal) (hcp : ∀ x, IsClosed (C.Jplus ⊤ {x}))
    (hcm : ∀ x, IsClosed (C.Jminus ⊤ {x}))
    (hJm : ∀ x, C.Jminus ⊤ {x} ≠ {x}) (hJp : ∀ x, C.Jplus ⊤ {x} ≠ {x}) {I : Set ℝ} {c : ℝ → X}
    (hc : C.Inextensible ⊤ I c) {K : Set X} (hK : IsCompact K) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    (∃ t ∈ I, t₀ ≤ t ∧ c t ∉ K) ∧ ∃ t ∈ I, t ≤ t₀ ∧ c t ∉ K := by
  obtain ⟨⟨t₁, h1, h2⟩, t₂, h3, h4⟩ := hc.forall_notMem_of_isCompact hC hcaus hSC hcp hcm hJm hJp hK
  constructor
  · rcases le_total t₀ t₁ with h | h
    · exact ⟨t₁, h1, h, h2 t₁ h1 le_rfl⟩
    · exact ⟨t₀, ht₀, le_rfl, h2 t₀ ht₀ h⟩
  · rcases le_total t₂ t₀ with h | h
    · exact ⟨t₂, h3, h, h4 t₂ h3 le_rfl⟩
    · exact ⟨t₀, ht₀, le_rfl, h4 t₀ ht₀ h⟩

end Causal.Causality
