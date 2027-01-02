import Causal.StablyCausal
import Causal.Category.Basic
import Mathlib.Topology.Connected.LocPathConnected

/-!
# The steps of the causal hierarchy, read on curves, on intervals, and on a compact space

ETT layer: no model, no metric. Target `T-abs-hierarchy-steps` (items 3 to 8), for the lecture notes `lectures/ett`, chapter « The global
hierarchy ». No label of `ETT.tex` is marked. Only the relation `≤` is used; « causally arc-connected » is `C.forget.CausallyArcConnected`
(`Causal.OneRelation`), which every causally arc-connected causality has (`CausallyArcConnected.forget`).

* 3. **`isCausal_iff_curve`**: no time loop iff every causal curve `c : [0,1] → M` with `c 0 = c 1` is constant.
* 4. **`stronglyCausal_iff_curve_of_forget`**: strongly causal iff every neighbourhood `U` of `x` contains a neighbourhood `V` of `x` such that the
  causal curves with both ends in `V` stay in `U`.
* 5. **`Tarentin.stronglyCausal_iff_diamond`**, **`Tarentin.stronglyCausal_iff_hasBasis`**: a tarentin `M` is strongly causal iff the intervals `J(a,b)` with
  `x ∈ int J(a,b)` are a basis of neighbourhoods of `x`, for all `x`. Then their interiors are a basis of the topology
  (`Tarentin.isTopologicalBasis_openDiamond`). **The converse of this last statement is false**: `Causal.road_openDiamond_basis_not_stronglyCausal`
  (`Hierarchy/ExampleFork`). It holds if `M` is causally open (`CausallyOpen.stronglyCausal_iff_isTopologicalBasis`), or if `M` is regular and each
  interval is in the closure of its interior (`stronglyCausal_of_isTopologicalBasis_of_closure`).
* 6. **`Tarentin.not_isCausal_of_compactSpace`**: a compact, non-empty, tarentin `M` in which each event has another one after it has a time loop.
  `exists_loop_of_compactSpace` asks only that each event is in the interior of some `J⁻(q)`.
* 7. **`Tarentin.locPathConnectedSpace`**: tarentin, strongly causal, causally arc-connected implies locally path-connected.
* 8. **`LeLocallyClosed.stablyCausal_iff_hasTimeFunction`**: on a locally compact spacetime, causally arc-connected, `≤` locally closed, stably causal iff
  there is a strict clock. `HasTimeFunction.stronglyCausal_of_leLocallyClosed`. « A strict clock excludes time loops » is the library's
  `HasTimeFunction.isCausal`, with no hypothesis.

## Hypothesis checklist

| the brief | here |
|---|---|
| topological spacetime: Hausdorff, second countable | ⚠ weakened: not used in 3 to 7; carried in 8 |
| causally arc-connected | ✓ carried in 3, 4, 7, 8, on `≤` alone |
| tarentin | ✓ carried in 5, 7; ⚠ weakened in 6 (`exists_loop_of_compactSpace`); not used in 5, from right to left |
| 6: without end point | ⚠ weakened: each event has another one after it |
| 8: locally compact, `≤` locally closed | ✓ carried: `LeLocallyClosed`, the definition of the notes |

## SCOPE (disclosed)

* Item 5 of the brief reads « that is, iff the interiors of the intervals form a basis of the topology ». This is not equivalent: see above.
* « Constant » is on `[0,1]`; the library's curves are maps on `ℝ` whose values outside of the segment do not count.
* No `sorry`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology

namespace Causal.Causality

universe u

variable {M : Type u} [TopologicalSpace M] {C : Causality M}

/-! ## 3, 4. Curves -/

/-- **No time loop, with curves**: `M` has no time loop iff every closed causal curve is constant. -/
theorem isCausal_iff_curve (hC : C.forget.CausallyArcConnected) :
    C.IsCausal ↔ ∀ c : ℝ → M, C.CausalCurveOn ⊤ c 0 1 → c 0 = c 1 → ∀ t ∈ Icc (0 : ℝ) 1, c t = c 0 := by
  refine ⟨fun h c hc h01 t ht => h (h01 ▸ hc.le_of_le ht.1 ht.2 le_rfl) (hc.le_of_le le_rfl ht.1 ht.2), fun h x y hxy hyx => ?_⟩
  have hC' := forget_causallyArcConnected_iff.1 hC
  obtain ⟨c₁, hc₁, h0, h1⟩ := (hC' ⊤ x y).1 hxy
  obtain ⟨c₂, hc₂, h0', h1'⟩ := (hC' ⊤ y x).1 hyx
  -- `c₁` over `[0, 1]`, then `c₂` over `[1, 2]`, brought back over `[0, 1]`: `y` is at `1 / 2`
  have h₂ : CurveOn C.le ⊤ (fun t ↦ c₂ (1 * t + (-1))) 1 2 := CurveOn.comp_affine one_pos (by norm_num; exact hc₂)
  have h₃ := CurveOn.concat C.isRelFamily_le hc₁ h₂ zero_le_one one_le_two (by simp [h1, h0'])
  have h₄ := CurveOn.comp_affine (k := 2) (m := 0) (a' := 0) (b' := 1) two_pos (by norm_num; exact h₃)
  have h₅ := h _ h₄ (by norm_num; rw [h0, h1']) (1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at h₅
  rw [← h0, ← h1, h₅]

/-- **Strongly causal, with curves**: `CausallyArcConnected.stronglyCausal_iff_curve` with the part on `≤` of causal arc-connectedness. -/
theorem stronglyCausal_iff_curve_of_forget (hC : C.forget.CausallyArcConnected) :
    C.StronglyCausal ↔ ∀ x : M, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ ∀ c : ℝ → M,
      C.CausalCurveOn ⊤ c 0 1 → c 0 ∈ V → c 1 ∈ V → ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ U :=
  hC.stronglyCausal_iff_curve

/-! ## 5. Intervals -/

/-- If each neighbourhood of `x` contains an interval which is a neighbourhood of `x`, for all `x`, then `M` is strongly causal. -/
theorem stronglyCausal_of_diamond (h : ∀ x : M, ∀ U ∈ 𝓝 x, ∃ a b, x ∈ C.openDiamond ⊤ a b ∧ C.diamond ⊤ a b ⊆ U) : C.StronglyCausal :=
  fun x U hU => let ⟨a, b, hx, hab⟩ := h x U hU
    ⟨C.diamond ⊤ a b, mem_interior_iff_mem_nhds.1 hx, hab, causallyConvexIn_diamond⟩

/-- **A tarentin spacetime is strongly causal iff every neighbourhood of every `x` contains an interval `J(a,b)` with `x ∈ int J(a,b)`.** -/
theorem Tarentin.stronglyCausal_iff_diamond (hT : C.Tarentin) :
    C.StronglyCausal ↔ ∀ x : M, ∀ U ∈ 𝓝 x, ∃ a b, x ∈ C.openDiamond ⊤ a b ∧ C.diamond ⊤ a b ⊆ U := by
  refine ⟨fun h x U hU => ?_, stronglyCausal_of_diamond⟩
  obtain ⟨V, hV, hVU, -, hc⟩ := h x U hU
  obtain ⟨a, ha, b, hb, hx⟩ := hT x V hV
  exact ⟨a, b, hx, (hc a ha b hb).trans hVU⟩

/-- **A tarentin spacetime is strongly causal iff the intervals are a basis of neighbourhoods**, at each point. -/
theorem Tarentin.stronglyCausal_iff_hasBasis (hT : C.Tarentin) :
    C.StronglyCausal ↔ ∀ x : M, (𝓝 x).HasBasis (fun ab : M × M => x ∈ C.openDiamond ⊤ ab.1 ab.2) fun ab => C.diamond ⊤ ab.1 ab.2 := by
  rw [hT.stronglyCausal_iff_diamond]
  refine forall_congr' fun x => ⟨fun h => ⟨fun U => ⟨fun hU => ?_, fun ⟨ab, hx, hab⟩ => ?_⟩⟩, fun h U hU => ?_⟩
  · obtain ⟨a, b, hx, hab⟩ := h U hU
    exact ⟨(a, b), hx, hab⟩
  · exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hx) hab
  · obtain ⟨⟨a, b⟩, hx, hab⟩ := h.mem_iff.1 hU
    exact ⟨a, b, hx, hab⟩

/-- On a tarentin and strongly causal spacetime the interiors of the intervals are a basis of the topology. The converse is false
(`Causal.road_openDiamond_basis_not_stronglyCausal`). -/
theorem Tarentin.isTopologicalBasis_openDiamond (hT : C.Tarentin) (h : C.StronglyCausal) :
    IsTopologicalBasis {S : Set M | ∃ a b, S = C.openDiamond ⊤ a b} := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x U hx hU => ?_
  · rintro _ ⟨a, b, rfl⟩
    exact isOpen_openDiamond
  · obtain ⟨a, b, hxab, hab⟩ := hT.stronglyCausal_iff_diamond.1 h x U (hU.mem_nhds hx)
    exact ⟨_, ⟨a, b, rfl⟩, hxab, openDiamond_subset_diamond.trans hab⟩

/-- **For a causally open causality the interiors are enough**: a tarentin and causally open spacetime is strongly causal iff the interiors of the
intervals are a basis of the topology. -/
theorem CausallyOpen.stronglyCausal_iff_isTopologicalBasis (hO : C.CausallyOpen) (hT : C.Tarentin) :
    C.StronglyCausal ↔ IsTopologicalBasis {S : Set M | ∃ a b, S = C.openDiamond ⊤ a b} :=
  ⟨hT.isTopologicalBasis_openDiamond, fun h =>
    (stronglyCausalOpen_of_alexandrovTopology_eq hO h.eq_generateFrom.symm).stronglyCausal⟩

/-- On a regular space, if each interval is contained in the closure of its interior, and if the interiors of the intervals are a basis of the
topology, `M` is strongly causal. -/
theorem stronglyCausal_of_isTopologicalBasis_of_closure [RegularSpace M] (hcl : ∀ a b, C.diamond ⊤ a b ⊆ closure (C.openDiamond ⊤ a b))
    (h : IsTopologicalBasis {S : Set M | ∃ a b, S = C.openDiamond ⊤ a b}) : C.StronglyCausal := by
  refine stronglyCausal_of_diamond fun x U hU => ?_
  obtain ⟨V, ⟨hV, hVc⟩, hVU⟩ := (closed_nhds_basis x).mem_iff.1 hU
  obtain ⟨_, ⟨a, b, rfl⟩, hx, hab⟩ := h.mem_nhds_iff.1 hV
  exact ⟨a, b, hx, (hcl a b).trans ((closure_minimal hab hVc).trans hVU)⟩

/-! ## 6. A compact spacetime has a time loop -/

/-- **A compact non-empty spacetime has a time loop**, if each event is in the interior of the past of another one, and if each event has another
one after it. -/
theorem exists_loop_of_compactSpace [CompactSpace M] [Nonempty M] (hT : ∀ x : M, ∃ q, x ∈ interior (C.Jminus ⊤ {q}))
    (hE : ∀ x : M, ∃ y, y ≠ x ∧ C.le ⊤ x y) : ∃ x y : M, x ≠ y ∧ C.le ⊤ x y ∧ C.le ⊤ y x := by
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun q : M => interior (C.Jminus ⊤ {q})) (fun _ => isOpen_interior)
    fun x _ => let ⟨q, hq⟩ := hT x; mem_iUnion.2 ⟨q, hq⟩
  have hF' : ∀ x : M, ∃ q ∈ F, C.le ⊤ x q := fun x => by
    obtain ⟨q, hq⟩ := mem_iUnion.1 (hF (mem_univ x))
    obtain ⟨hqF, hx⟩ := mem_iUnion.1 hq
    exact ⟨q, hqF, Precausality.mem_Jminus_singleton.1 (interior_subset hx)⟩
  letI : Preorder M := { le := C.le ⊤, le_refl := fun _ => C.le_refl trivial, le_trans := fun _ _ _ => C.le_trans }
  obtain ⟨q₀, hq₀, -⟩ := hF' (Classical.arbitrary M)
  obtain ⟨m, hm⟩ := F.exists_maximal ⟨q₀, hq₀⟩
  obtain ⟨y, hne, hmy⟩ := hE m
  obtain ⟨q, hq, hyq⟩ := hF' y
  exact ⟨m, y, hne.symm, hmy, C.le_trans hyq (hm.2 hq (C.le_trans hmy hyq))⟩

/-- **A compact, tarentin, non-empty spacetime in which each event has another one after it has a time loop.** -/
theorem Tarentin.not_isCausal_of_compactSpace [CompactSpace M] [Nonempty M] (hT : C.Tarentin) (hE : ∀ x : M, ∃ y, y ≠ x ∧ C.le ⊤ x y) :
    ¬ C.IsCausal := fun h => by
  obtain ⟨x, y, hne, hxy, hyx⟩ := exists_loop_of_compactSpace (fun x => by
    obtain ⟨p, -, q, -, hx⟩ := hT x univ Filter.univ_mem
    exact ⟨q, interior_mono diamond_subset_Jminus hx⟩) hE
  exact hne (h hxy hyx)

/-! ## 7. Small paths -/

/-- An interval of a causally arc-connected spacetime is path-connected, if it is not empty. -/
theorem isPathConnected_diamond (hC : C.forget.CausallyArcConnected) {a b : M} (hab : C.le ⊤ a b) : IsPathConnected (C.diamond ⊤ a b) := by
  refine ⟨b, mem_diamond.2 ⟨hab, C.le_refl trivial⟩, fun {z} hz => JoinedIn.symm ?_⟩
  rw [mem_diamond] at hz
  obtain ⟨c, hc, h0, h1⟩ := (forget_causallyArcConnected_iff.1 hC ⊤ z b).1 hz.2
  refine JoinedIn.ofLine (f := c) (CurveOn.continuousOn C.isRelFamily_le hc) h0 h1 ?_
  rintro _ ⟨t, ht, rfl⟩
  exact mem_diamond.2 ⟨C.le_trans hz.1 (h0 ▸ hc.le_of_le le_rfl ht.1 ht.2), h1 ▸ hc.le_of_le ht.1 ht.2 le_rfl⟩

/-- **A tarentin, strongly causal and causally arc-connected spacetime is locally path-connected.** -/
theorem Tarentin.locPathConnectedSpace (hT : C.Tarentin) (hS : C.StronglyCausal) (hC : C.forget.CausallyArcConnected) :
    LocPathConnectedSpace M :=
  .of_bases (hT.stronglyCausal_iff_hasBasis.1 hS) fun x ab hx => by
    have hx' := mem_diamond.1 (openDiamond_subset_diamond hx)
    exact isPathConnected_diamond hC (C.le_trans hx'.1 hx'.2)

/-! ## 8. A strict clock -/

/-- The notes' « `≤` is locally closed », with the closure in `M × M`, inside a given neighbourhood. -/
theorem LeLocallyClosed.exists_closure_subset (hL : C.LeLocallyClosed) (p : M) {N : Set M} (hN : N ∈ 𝓝 p) : ∃ O : Opens M, p ∈ O ∧ (O : Set M) ⊆ N ∧
    closure {z : M × M | C.le O z.1 z.2} ∩ ((O : Set M) ×ˢ (O : Set M)) ⊆ {z : M × M | C.le O z.1 z.2} := by
  obtain ⟨O, hp, hON, hO⟩ := hL p N hN
  refine ⟨O, hp, hON, ?_⟩
  rintro ⟨x, y⟩ ⟨hz, hx, hy⟩
  have hind : IsInducing fun z : O × O => ((z.1 : M), (z.2 : M)) := IsInducing.subtypeVal.prodMap IsInducing.subtypeVal
  have h1 : ((⟨x, hx⟩, ⟨y, hy⟩) : O × O) ∈ closure {z : O × O | C.le O z.1 z.2} := by
    rw [hind.closure_eq_preimage_closure_image, mem_preimage]
    refine closure_mono ?_ hz
    rintro ⟨a, b⟩ hab
    exact ⟨(⟨a, C.le_mem_left hab⟩, ⟨b, C.le_mem_right hab⟩), hab, rfl⟩
  exact hO.closure_subset h1

/-- **Stably causal iff there is a strict clock**, on a locally compact spacetime, causally arc-connected, whose relation is locally closed. -/
theorem LeLocallyClosed.stablyCausal_iff_hasTimeFunction [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] (hL : C.LeLocallyClosed)
    (hC : C.forget.CausallyArcConnected) : C.StablyCausal ↔ C.HasTimeFunction :=
  Causality.stablyCausal_iff_hasTimeFunction (C := C.forget) hC fun p =>
    let ⟨O, hp, _, hO⟩ := hL.exists_closure_subset p Filter.univ_mem
    ⟨O, hp, hO⟩

/-- A strict clock makes a locally compact Hausdorff spacetime strongly causal, if it is causally arc-connected and locally closed. -/
theorem HasTimeFunction.stronglyCausal_of_leLocallyClosed [T2Space M] [LocallyCompactSpace M] (h : C.HasTimeFunction) (hL : C.LeLocallyClosed)
    (hC : C.forget.CausallyArcConnected) : C.StronglyCausal :=
  HasTimeFunction.stronglyCausal (C := C.forget) h hC <| localLimitsLe_of_forall_exists_closedOn (C := C.forget) fun p =>
    let ⟨O, hp, _, hO⟩ := hL.exists_closure_subset p Filter.univ_mem
    ⟨O, hp, hO⟩

open Filter in
/-- **Stably causal implies strongly causal**, on a locally compact Hausdorff space, when `≤` is given by curves. The proof is that of
`stronglyCausal_of_isClosed_le`, with the closed hull in place of `≤`. -/
theorem StablyCausal.stronglyCausal_of_arcs [LocallyCompactSpace M] [T2Space M] (hC : C.forget.CausallyArcConnected) (hS : C.StablyCausal) : C.StronglyCausal := by
  rw [stronglyCausal_iff_diamond_subset]
  intro p U hU
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds hU
  have hF : IsCompact (frontier K) := hKc.of_isClosed_subset isClosed_frontier hKc.isClosed.frontier_subset
  have hcl := C.isClosed_hull
  have h1 : ∀ᶠ q : M × M in 𝓝 (p, p), ∀ z ∈ frontier K, ¬ (C.hull q.1 z ∧ C.hull z q.2) := by
    refine hF.eventually_forall_of_forall_eventually fun z hz ↦ ?_
    have h2 : IsClosed {q : (M × M) × M | C.hull q.1.1 q.2 ∧ C.hull q.2 q.1.2} :=
      (hcl.preimage (by fun_prop : Continuous fun q : (M × M) × M ↦ (q.1.1, q.2))).inter
        (hcl.preimage (by fun_prop : Continuous fun q : (M × M) × M ↦ (q.2, q.1.2)))
    refine h2.isOpen_compl.mem_nhds fun h3 ↦ ?_
    have h4 : z = p := hS _ _ h3.2 h3.1
    rw [h4, frontier, Set.mem_sdiff] at hz
    exact hz.2 (mem_interior_iff_mem_nhds.2 hK)
  rw [nhds_prod_eq] at h1
  obtain ⟨V, hV, hVV⟩ := mem_prod_self_iff.1 h1
  refine ⟨V ∩ interior K, inter_mem hV (interior_mem_nhds.2 hK),
    inter_subset_right.trans (interior_subset.trans hKU), fun a ha b hb z hz ↦ ?_⟩
  rw [mem_diamond] at hz
  by_contra hzU
  have hzK : z ∉ K := fun h ↦ hzU (hKU h)
  rcases le_opens_or_exists_frontier (C := C.forget.dual) (dual_causallyArcConnectedOn.2 hC) hKc.isClosed (show K ⊆ ((⊤ : Opens M) : Set M) from subset_univ _) ha.2 hz.1 with
    h2 | ⟨w, hw, hzw, haw⟩
  · exact hzK h2.1
  · exact hVV (mk_mem_prod ha.1 hb.1) w hw ⟨hull_of_le haw, hull_of_le (C.le_trans hzw hz.2)⟩

end Causal.Causality
