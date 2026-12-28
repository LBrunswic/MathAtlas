import Causal.ArcConnected
import Causal.CompactJ

/-!
# A causality on a space with a dense, second countable open set

Programme target `T-loc-singular-btz-extension-exists`; this file is causal topology only. No label is marked.

**`Causality.secondCountable_of_dense`**: let `≤` be closed and antisymmetric on a locally compact space `Z`, causally
arc-connected, where each point is a limit of its chronological future. `Z` is then Hausdorff. If a dense open set `V` of `Z` is second countable, `Z` is.

For a BTZ-extension `Z` of a second countable spacetime `V` this replaces the theorem of Richards on the ends of surfaces, cited in
arXiv 2108.12631, `BTZ_1.tex:1542`: it is not needed that the missed lines are countably many, it follows.

## The argument

Let `D ⊆ V` be countable and dense, and `𝒦` a countable family of compact sets of `V` such that each non-empty open set contains one, not
empty. The open sets `I⁻(d)` and `(J⁻(K))ᶜ`, countably many, generate the topology. Let `O` be a relatively compact open neighbourhood
of `z`. For `b ∈ ∂O`, `b ≤ z`, the open set `I⁺(b) ∖ J⁺(z)` is not empty, or `b` would be above `z`; it contains some `K ∈ 𝒦`, and a point `k`
of `K`. Finitely many `I⁻(kᵢ)` cover `∂O ∩ J⁻(z)`; the rest `R` of `∂O` is compact and not below `z`, so not below some `d ∈ D ∩ O`, `d ≫ z`.
Let `z' ≪ d` be outside `O`. A causal curve from `z'` to `d` meets `∂O`, not in `R`, so in some `I⁻(kᵢ)`: `z' ∈ J⁻(Kᵢ)`. So
`I⁻(d) ∖ ⋃ J⁻(Kᵢ)`, which contains `z`, is in `O`.

## SCOPE (disclosed)

* By hand, none of these can be dropped: « dense », « closed », « antisymmetric », « each point is a limit of its chronological future », the
  curves. The first four fail with a separable surface that is not second countable (Prüfer), or with uncountably many copies of a space. Whether
  « locally compact » is needed is not settled.
* A line of BTZ points longer than `ℝ`, or uncountably many such lines, cannot be added to a second countable spacetime: this is the content.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace

universe u

variable {Z : Type u} [TopologicalSpace Z]

namespace Causality

variable {C : Causality Z}

/-- A countable family of compact sets of `V` that enters every non-empty open set of `Z`. -/
theorem exists_countable_compacts [T2Space Z] [LocallyCompactSpace Z] {V : Opens Z} [SecondCountableTopology V]
    (hV : Dense (V : Set Z)) : ∃ 𝒦 : Set (Set Z), 𝒦.Countable ∧ (∀ K ∈ 𝒦, IsCompact K) ∧
      ∀ W : Set Z, IsOpen W → W.Nonempty → ∃ K ∈ 𝒦, K ⊆ W ∧ K.Nonempty := by
  haveI : LocallyCompactSpace V := V.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  refine ⟨(fun B : Set V => Subtype.val '' closure B) '' {B ∈ countableBasis V | IsCompact (closure B)},
    ((countable_countableBasis V).mono (sep_subset _ _)).image _, ?_, fun W hW hne => ?_⟩
  · rintro _ ⟨B, ⟨-, hB⟩, rfl⟩
    exact hB.image continuous_subtype_val
  · obtain ⟨v, hvW, hvV⟩ := hV.inter_open_nonempty W hW hne
    obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds ((hW.preimage continuous_subtype_val).mem_nhds (x := (⟨v, hvV⟩ : V)) hvW)
    obtain ⟨B, hB, hvB, hBK⟩ := (isBasis_countableBasis V).mem_nhds_iff.1 hK
    have hcl : closure B ⊆ K := closure_minimal hBK hKc.isClosed
    exact ⟨_, ⟨B, ⟨hB, hKc.of_isClosed_subset isClosed_closure hcl⟩, rfl⟩, image_subset_iff.2 (hcl.trans hKW),
      ⟨_, ⟨_, subset_closure hvB, rfl⟩⟩⟩

/-- **Second countability from a dense open set.** -/
theorem secondCountable_of_dense [LocallyCompactSpace Z] (hle : IsClosed {z : Z × Z | C.le ⊤ z.1 z.2})
    (hcaus : C.IsCausal) (hC : C.CausallyArcConnected) (hZ : ∀ z, z ∈ C.Zplus) {V : Opens Z} [SecondCountableTopology V]
    (hV : Dense (V : Set Z)) : SecondCountableTopology Z := by
  haveI : T2Space Z := t2_iff_isClosed_diagonal.2 (by
    convert hle.inter (hle.preimage continuous_swap) using 1
    ext ⟨x, y⟩
    exact ⟨fun h => by obtain rfl : x = y := h; exact ⟨C.le_refl trivial, C.le_refl trivial⟩, fun h => hcaus h.1 h.2⟩)
  obtain ⟨𝒦, h𝒦c, h𝒦, h𝒦W⟩ := exists_countable_compacts hV
  -- a countable dense set
  obtain ⟨D₀, hD₀c, hD₀⟩ := TopologicalSpace.exists_countable_dense V
  let D : Set Z := Subtype.val '' D₀
  have hD : ∀ W : Set Z, IsOpen W → W.Nonempty → ∃ d ∈ D, d ∈ W := fun W hW hne => by
    obtain ⟨v, hvW, hvV⟩ := hV.inter_open_nonempty W hW hne
    obtain ⟨d, hdW, hd⟩ := hD₀.inter_open_nonempty _ (hW.preimage continuous_subtype_val) ⟨⟨v, hvV⟩, hvW⟩
    exact ⟨d, ⟨d, hd, rfl⟩, hdW⟩
  let S : Set (Set Z) := (fun d => {x | C.lt ⊤ x d}) '' D ∪ (fun K => (C.Jminus ⊤ K)ᶜ) '' 𝒦
  have hSc : S.Countable := ((hD₀c.image _).image _).union (h𝒦c.image _)
  have hSo : ∀ s ∈ S, IsOpen s := by
    rintro _ (⟨d, -, rfl⟩ | ⟨K, hK, rfl⟩)
    · exact C.isOpen_lt_left ⊤ d
    · exact (isClosed_Jminus_of_isCompact hle (h𝒦 K hK)).isOpen_compl
  -- the finite intersections are a basis
  have hbasis : IsTopologicalBasis ((fun F : Set (Set Z) => ⋂₀ F) '' {F | F.Finite ∧ F ⊆ S}) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun z O₀ hz hO₀ => ?_
    · rintro _ ⟨F, ⟨hF, hFS⟩, rfl⟩
      exact hF.isOpen_sInter fun s hs => hSo s (hFS hs)
    obtain ⟨K₀, hK₀, hK₀O, hK₀c⟩ := local_compact_nhds (hO₀.mem_nhds hz)
    set O := interior K₀ with hO
    have hzO : z ∈ O := mem_interior_iff_mem_nhds.2 hK₀
    have hFc : IsCompact (frontier O) := hK₀c.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (closure_minimal interior_subset hK₀c.isClosed))
    -- the points of the frontier below `z`
    have hb : ∀ b ∈ frontier O ∩ C.Jminus ⊤ {z}, ∃ K ∈ 𝒦, K ∩ C.Jplus ⊤ {z} = ∅ ∧ ∃ k ∈ K, C.lt ⊤ b k := by
      rintro b ⟨hbF, hbz⟩
      have hbz' : C.le ⊤ b z := Precausality.mem_Jminus_singleton.1 hbz
      have hJz : IsClosed (C.Jplus ⊤ {z}) := by
        have h1 : C.Jplus ⊤ {z} = {w | C.le ⊤ z w} := ext fun w => Precausality.mem_Jplus_singleton
        rw [h1]; exact hle.preimage (Continuous.prodMk_right z)
      have hne : ({w | C.lt ⊤ b w} \ C.Jplus ⊤ {z}).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
        have h1 : b ∈ C.Jplus ⊤ {z} := by
          rw [← hJz.closure_eq]
          refine closure_mono hempty (mem_closure_iff_nhds.2 fun U hU => ?_)
          obtain ⟨w, hw, hwU⟩ := hZ b U hU
          exact ⟨w, hwU, Precausality.mem_Iplus_singleton.1 hw⟩
        have h2 : b = z := hcaus hbz' (Precausality.mem_Jplus_singleton.1 h1)
        rw [h2, isOpen_interior.frontier_eq] at hbF
        exact hbF.2 hzO
      obtain ⟨K, hK, hKW, k, hk⟩ := h𝒦W _ ((C.isOpen_lt_right ⊤ b).sdiff hJz) hne
      exact ⟨K, hK, eq_empty_of_forall_notMem fun w hw => (hKW hw.1).2 hw.2, k, hk, (hKW hk).1⟩
    choose! K hK hKz k hk hbk using hb
    have hBc : IsCompact (frontier O ∩ C.Jminus ⊤ {z}) := hFc.inter_right (isClosed_Jminus_of_isCompact hle isCompact_singleton)
    obtain ⟨T, hTB, hT⟩ := hBc.elim_nhds_subcover (fun b => {x | C.lt ⊤ x (k b)})
      fun b hb => (C.isOpen_lt_left ⊤ (k b)).mem_nhds (hbk b hb)
    -- the rest of the frontier
    set R := frontier O \ ⋃ b ∈ T, {x | C.lt ⊤ x (k b)} with hR
    have hRc : IsCompact R := hFc.diff (isOpen_biUnion fun b _ => C.isOpen_lt_left ⊤ (k b))
    have hRJ : IsClosed (C.Jplus ⊤ R) := isClosed_Jminus_of_isCompact (C := C.dual) (hle.preimage continuous_swap) hRc
    have hzR : z ∉ C.Jplus ⊤ R := by
      rintro ⟨r, hr, hrz⟩
      exact hr.2 (hT ⟨hr.1, Precausality.mem_Jminus_singleton.2 hrz⟩)
    obtain ⟨w, hw, hwO, hwR⟩ := hZ z _ (inter_mem (isOpen_interior.mem_nhds hzO) (hRJ.isOpen_compl.mem_nhds hzR))
    obtain ⟨d, hdD, hzd, hdO, hdR⟩ := hD ({x | C.lt ⊤ z x} ∩ (O ∩ (C.Jplus ⊤ R)ᶜ))
      ((C.isOpen_lt_right ⊤ z).inter (isOpen_interior.inter hRJ.isOpen_compl)) ⟨w, Precausality.mem_Iplus_singleton.1 hw, hwO, hwR⟩
    refine ⟨⋂₀ ({{x | C.lt ⊤ x d}} ∪ (fun b => (C.Jminus ⊤ (K b))ᶜ) '' (T : Set Z)), ⟨_, ⟨?_, ?_⟩, rfl⟩, ?_, ?_⟩
    · exact (finite_singleton _).union (T.finite_toSet.image _)
    · rintro _ (rfl | ⟨b, hb, rfl⟩)
      · exact Or.inl ⟨d, hdD, rfl⟩
      · exact Or.inr ⟨K b, hK b (hTB b hb), rfl⟩
    · rintro _ (rfl | ⟨b, hb, rfl⟩)
      · exact hzd
      · rintro ⟨k', hk', hzk⟩
        exact eq_empty_iff_forall_notMem.1 (hKz b (hTB b hb)) k' ⟨hk', Precausality.mem_Jplus_singleton.2 hzk⟩
    · intro z' hz'
      refine hK₀O (interior_subset ?_)
      by_contra hz'O
      have hz'd : C.lt ⊤ z' d := hz' _ (Or.inl rfl)
      obtain ⟨c, hc, rfl, rfl⟩ := (hC ⊤ le_rfl z' d).1.1 (C.le_of_lt hz'd)
      obtain ⟨t, ht, htF⟩ : ∃ t ∈ Icc (0 : ℝ) 1, c t ∈ frontier O := by
        by_contra hno
        push Not at hno
        obtain ⟨_, -, h1, h2⟩ := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image c (CurveOn.continuousOn C.isRelFamily_le hc) O (closure O)ᶜ
          isOpen_interior isClosed_closure.isOpen_compl (by
            rintro _ ⟨t, ht, rfl⟩
            by_contra h
            rw [mem_union, not_or, notMem_compl_iff] at h
            exact hno t ht (by rw [isOpen_interior.frontier_eq]; exact ⟨h.2, h.1⟩))
          ⟨c 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hdO⟩
          ⟨c 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, fun h => hno 0 ⟨le_rfl, zero_le_one⟩ (by
            rw [isOpen_interior.frontier_eq]; exact ⟨h, hz'O⟩)⟩
        exact h2 (subset_closure h1)
      by_cases htR : c t ∈ R
      · exact hdR ⟨c t, htR, hc.le_of_le ht.1 ht.2 le_rfl⟩
      · obtain ⟨b, hb, hbt⟩ : ∃ b ∈ T, C.lt ⊤ (c t) (k b) := by
          by_contra hno
          push Not at hno
          exact htR ⟨htF, fun h => by
            obtain ⟨b, hb, h1⟩ := mem_iUnion₂.1 h
            exact hno b hb h1⟩
        exact hz' _ (Or.inr ⟨b, hb, rfl⟩) ⟨k b, hk b (hTB b hb), C.le_trans (hc.le_of_le le_rfl ht.1 ht.2) (C.le_of_lt hbt)⟩
  exact hbasis.secondCountableTopology ((countable_setOf_finite_subset hSc).image _)

end Causality

end Causal
