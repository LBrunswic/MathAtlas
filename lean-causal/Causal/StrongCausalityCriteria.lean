import Causal.Cauchy
import Causal.StrongCausality
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Criteria for strong causality, and no imprisoned inextensible curve

ETT programme, layer 1 (T-abs-lorentz-modelfree-hoist; ETT-layer imports only, no model, no metric). **No label
is marked.** Moved from lean-lorentz (`Lorentz/GloballyHyperbolic.lean`, the model-free lemmas, target
T-loc-c0-globally-hyperbolic; `Lorentz/ConvexCausality/Abstract.lean`, target T-lor-exp-convex), names and statements
unchanged. « O'Neill » is *Semi-Riemannian geometry*, Ch. 14.

1. `stronglyCausal_iff_diamond_subset`: **O'Neill's strong causality is ETT's**: the diamonds with vertices in `V` stay
   in `U`, `V` not being asked causally convex. `CausallyArcConnected.stronglyCausal_iff_curve`: the same with the
   causal curves with end points in `V`, O'Neill's wording.
   `isCompact_diamond_of_lt`: compact diamonds are to be checked for the pairs `p < q` only.
2. `stronglyCausal_of_isClosed_le`: on a locally compact Hausdorff space, a causally arc-connected causality that is
   causal and has a closed `≤` is **strongly causal** (ladder `strongly_causal`).
3. `Inextensible.forall_notMem_of_isCompact`: an inextensible causal curve is **eventually outside every compact set, at
   both ends**, for a strongly causal causality whose `J^±(x)` are closed and different from `{x}`;
   `Inextensible.eventually_notMem_of_isCompact_univ`, its future half for a curve over `ℝ`;
   `Inextensible.exists_notMem_of_isCompact`: so it leaves the set after and before each time.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `X` locally compact and Hausdorff | ✓ carried in 2; not used in 1 and 3 |
| causally arc-connected | ✓ carried in 2, 3 and the form with curves of 1; not used in the form with diamonds |
| causal | ✓ carried in 2, 3 and `isCompact_diamond_of_lt` |
| `≤` closed in `X × X` | ✓ carried in 2; ⚠ weakened in 3 to `J^±(x)` closed for every `x` |
| strongly causal | the conclusion of 2; ✓ carried in 3 |
| no causal end point, `J^±(x) ≠ {x}` | ✓ carried in 3 |
| globally hyperbolic | not used |

## SCOPE (disclosed)

* The causal curves are ETT's (`CausalCurveOn`), not piecewise smooth ones.
* Nothing is said of a curve that is not inextensible, nor of a compact set of a larger space: `K` is a compact subset
  of `X` itself.
* `Causal.Static` has the step « no limit at the future end » as `Inextensible.not_tendsto_atTop`. It is proved again
  here, `private`, since a layer-1 module does not import `Causal.Static`.
* Non-vacuity: `timelikeLine_forall_notMem`, on the timelike line.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter TopologicalSpace

namespace Causal.Causality

universe u

variable {X : Type u} [TopologicalSpace X] {C : Causality X}

/-! ## 1. O'Neill's strong causality; the diamonds of the pairs `p < q` -/

/-- **O'Neill's strong causality is ETT's**: it is enough that the diamonds with vertices in `V`
stay in `U`, `V` itself not being asked causally convex. The union of those diamonds is. -/
theorem stronglyCausal_iff_diamond_subset : C.StronglyCausal ↔
    ∀ p : X, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ a ∈ V, ∀ b ∈ V, C.diamond ⊤ a b ⊆ U := by
  refine ⟨fun h p U hU ↦ ?_, fun h p U hU ↦ ?_⟩
  · obtain ⟨V, hV, hVU, hc⟩ := h p U hU
    exact ⟨V, hV, hVU, fun a ha b hb ↦ (hc.2 a ha b hb).trans hVU⟩
  · obtain ⟨V, hV, -, hc⟩ := h p U hU
    refine ⟨{z | ∃ a ∈ V, ∃ b ∈ V, z ∈ C.diamond ⊤ a b}, ?_, ?_, fun _ _ ↦ trivial, ?_⟩
    · exact Filter.mem_of_superset hV fun x hx ↦
        ⟨x, hx, x, hx, mem_diamond.2 ⟨C.le_refl trivial, C.le_refl trivial⟩⟩
    · rintro z ⟨a, ha, b, hb, hz⟩
      exact hc a ha b hb hz
    · rintro x ⟨a, ha, b', _, hx⟩ y ⟨a', _, b, hb, hy⟩ z hz
      rw [mem_diamond] at hx hy hz
      exact ⟨a, ha, b, hb, mem_diamond.2 ⟨C.le_trans hx.1 hz.1, C.le_trans hz.2 hy.2⟩⟩

/-- **The same with curves**, in a causally arc-connected space: every causal curve with end points
in `V` stays in `U`. This is O'Neill's wording. -/
theorem CausallyArcConnected.stronglyCausal_iff_curve (hC : C.CausallyArcConnected) :
    C.StronglyCausal ↔ ∀ p : X, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ c : ℝ → X,
      C.CausalCurveOn ⊤ c 0 1 → c 0 ∈ V → c 1 ∈ V → ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ U := by
  rw [stronglyCausal_iff_diamond_subset]
  refine forall₃_congr fun p U _ ↦ exists_congr fun V ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h c hc h0 h1 t ht ↦ ?_, fun h a ha b hb z hz ↦ ?_⟩
  · exact h _ h0 _ h1 (mem_diamond.2 ⟨hc.le_of_le le_rfl ht.1 ht.2, hc.le_of_le ht.1 ht.2 le_rfl⟩)
  · rw [mem_diamond] at hz
    obtain ⟨c₁, hc₁, h0, h1⟩ := (hC ⊤ le_rfl a z).1.1 hz.1
    obtain ⟨c₂, hc₂, h0', h1'⟩ := (hC ⊤ le_rfl z b).1.1 hz.2
    -- `c₁` over `[0, 1]`, then `c₂` over `[1, 2]`, brought back over `[0, 1]`: `z` is at `1 / 2`
    have h₂ : CurveOn C.le ⊤ (fun t ↦ c₂ (1 * t + (-1))) 1 2 :=
      CurveOn.comp_affine one_pos (by norm_num; exact hc₂)
    have h₃ := CurveOn.concat C.isRelFamily_le hc₁ h₂ zero_le_one one_le_two
      (by simp [h1, h0'])
    have h₄ := CurveOn.comp_affine (k := 2) (m := 0) (a' := 0) (b' := 1) two_pos
      (by norm_num; exact h₃)
    have h₅ := h _ h₄ (by simpa [h0] using ha) (by norm_num; rwa [h1']) (1 / 2)
      ⟨by norm_num, by norm_num⟩
    norm_num at h₅
    rwa [h1] at h₅

/-- A space whose causality is causal has compact diamonds as soon as those of the pairs `p < q` are
compact: the others are empty or a point. -/
theorem isCompact_diamond_of_lt (hC : C.IsCausal)
    (h : ∀ p q : X, C.le ⊤ p q → p ≠ q → IsCompact (C.diamond ⊤ p q)) (p q : X) :
    IsCompact (C.diamond ⊤ p q) := by
  by_cases hpq : C.le ⊤ p q
  · by_cases hne : p = q
    · subst hne
      have : C.diamond ⊤ p p = {p} := by
        ext z
        rw [mem_diamond, mem_singleton_iff]
        exact ⟨fun hz ↦ hC hz.2 hz.1, fun hz ↦ by rw [hz]; exact ⟨hpq, hpq⟩⟩
      rw [this]
      exact isCompact_singleton
    · exact h p q hpq hne
  · have : C.diamond ⊤ p q = ∅ := by
      ext z
      rw [mem_diamond]
      exact ⟨fun hz ↦ hpq (C.le_trans hz.1 hz.2), False.elim⟩
    rw [this]
    exact isCompact_empty

/-! ## 2. A closed causal relation -/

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

/-! ## 3. No imprisoned inextensible curve -/

/-- `Inextensible.not_tendsto_atTop` of `Causal.Static`, whose module this one may not import: an inextensible curve over
`ℝ` has no limit at its future end. -/
private theorem not_tendsto_atTop (hJ : ∀ x, IsClosed (C.Jplus ⊤ {x})) (hSC : C.StronglyCausal)
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) (hJp : ∀ p, C.Jplus ⊤ {p} ≠ {p}) {c : ℝ → X}
    (hc : C.Inextensible ⊤ univ c) (P : X) : ¬ Tendsto c atTop (𝓝 P) := by
  intro hlim
  have hc' := hc.dual_reverse
  rw [Set.neg_univ] at hc'
  -- the reversed curve, run over `]0, +∞[` by `log`, would extend by its limit at `0`
  have hd : C.dual.CausalCurveIn ⊤ (Ioi 0) ((fun t ↦ c (-t)) ∘ Real.log) :=
    hc'.1.comp ⟨1, mem_Ioi.2 one_pos⟩ ordConnected_Ioi Real.strictMonoOn_log
      (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt hx) fun _ _ ↦ trivial
  have hext := extensible_of_tendsto (C := C.dual) hJ (dual_stronglyCausal.2 hSC)
    (dual_causallyArcConnectedOn.2 hC) (dual_isCausal.2 hcaus) hd (a := 0) (fun _ ht ↦ ht)
    (by rw [Ioi_insert]; exact ordConnected_Ici)
    ((hlim.comp tendsto_neg_atBot_atTop).comp Real.tendsto_log_nhdsGT_zero) (hJp P)
  exact hc'.2 (hext.of_comp (ψ := Real.exp) (Real.exp_strictMono.strictMonoOn univ)
    (fun t _ ↦ Real.exp_pos t) (fun y hy ↦ ⟨Real.log y, trivial, Real.exp_log hy⟩) fun t _ ↦ by simp)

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
  refine not_tendsto_atTop hJ hSC hC hcaus hJp hd P fun U hU ↦ ?_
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

/-! ### On the timelike line -/

/-- **Witness** (kb/0011): the hypotheses of `stronglyCausal_of_isClosed_le` and of
`Inextensible.forall_notMem_of_isCompact` hold together on the timelike line, which has inextensible curves
(`Causal.timelikeLine_inextensible_add`). -/
theorem timelikeLine_forall_notMem {I : Set ℝ} {c : ℝ → ℝ} (hc : timelikeLine.Inextensible ⊤ I c) {K : Set ℝ}
    (hK : IsCompact K) :
    (∃ t₁ ∈ I, ∀ t ∈ I, t₁ ≤ t → c t ∉ K) ∧ ∃ t₁ ∈ I, ∀ t ∈ I, t ≤ t₁ → c t ∉ K := by
  have hp : ∀ x : ℝ, timelikeLine.Jplus ⊤ {x} = Ici x := fun x ↦ by ext; simp
  have hm : ∀ x : ℝ, timelikeLine.Jminus ⊤ {x} = Iic x := fun x ↦ by ext; simp
  refine hc.forall_notMem_of_isCompact timelikeLine_causallyArcConnected timelikeLine_isCausal
    (stronglyCausal_of_isClosed_le timelikeLine_causallyArcConnected timelikeLine_isCausal ?_)
    (fun x ↦ by rw [hp]; exact isClosed_Ici) (fun x ↦ by rw [hm]; exact isClosed_Iic) (fun x h ↦ ?_)
    (fun x h ↦ ?_) hK
  · simpa using _root_.isClosed_le (continuous_fst (X := ℝ) (Y := ℝ)) continuous_snd
  · have : x - 1 ∈ ({x} : Set ℝ) := by rw [← h, hm]; exact (sub_one_lt x).le
    exact absurd this (sub_one_lt x).ne
  · have : x + 1 ∈ ({x} : Set ℝ) := by rw [← h, hp]; exact (lt_add_one x).le
    exact absurd this (lt_add_one x).ne'

end Causal.Causality
