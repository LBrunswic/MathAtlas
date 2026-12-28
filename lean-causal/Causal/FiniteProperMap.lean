import Causal.NestedClosed

/-!
# Global hyperbolicity passes to the source of a finite proper map

Programme target `T-loc-singular-two-lines` (layer 1, no model). No label of ETT is certified; cited: `def:globally_hyperbolic` — `ETT.tex:995`.

* **`Causality.GloballyHyperbolic.of_finite_proper`**: let `F : M → N` be continuous, with finite fibres, order-preserving, with values in an open causally convex `V`, and proper over `V`. If `N` is globally
  hyperbolic and tarentin, and `M` is causally arc-connected and locally closed (every point is in an open `U` where limits of pairs `≤_U` are pairs `≤`), then `M` is globally hyperbolic.
  `F` may be branched: a finite branched covering which is a morphism is the case in view.

The proof: a causal curve over one point is constant, the fibre being finite. For the diamonds, `F⁻¹(J(F p, F q))` is compact and causally convex, and a point `p` has small compact convex neighbourhoods: the part
near `p` of `F⁻¹(D)`, `D` a small diamond around `F p`. Then `Causal.NestedClosed.le_of_mem_closure`.

## SCOPE (disclosed)

* `F` is not asked to be open, nor a covering off a closed set. No Cauchy surface is given.
* That `N` is tarentin is asked for the small diamonds around `F p`; whether it can be dropped is not known.
* The case of an isometric covering of flat spacetimes, unbranched, is `Causal.Flat.Cla.gh_of_isFiniteCover` (`Causal.Flat.Cla.CoverMGH`), with its Cauchy surfaces; the case `F = id` is
  `Causality.GloballyHyperbolic.of_nested_of_localLimits`. A branched instance is `Causal.TwoLines.Dbl.globallyHyperbolic`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace Causality

namespace FiniteCover

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {C : Causality M} {D : Causality N} {F : M → N} {V : Set N}

/-- A curve of a causally arc-connected causality between two related points, between them. -/
theorem exists_curve (hC : C.CausallyArcConnected) {x y : M} (h : C.le ⊤ x y) :
    ∃ c : ℝ → M, ContinuousOn c (Icc 0 1) ∧ c 0 = x ∧ c 1 = y ∧ ∀ t ∈ Icc (0 : ℝ) 1, C.le ⊤ x (c t) ∧ C.le ⊤ (c t) y := by
  obtain ⟨c, hc, rfl, rfl⟩ := ((hC ⊤ le_rfl x y).1).1 h
  exact ⟨c, hc.continuousOn C.isRelFamily_le, rfl, rfl, fun t ht ↦ ⟨hc.le_of_le le_rfl ht.1 ht.2, hc.le_of_le ht.1 ht.2 le_rfl⟩⟩

/-- **Causal**: a loop over a point is constant. -/
theorem isCausal (hC : C.CausallyArcConnected) [T2Space M] (hfin : ∀ y, (F ⁻¹' {y}).Finite)
    (hle : ∀ x y, C.le ⊤ x y → D.le ⊤ (F x) (F y)) (hD : D.IsCausal) : C.IsCausal := by
  intro x y h1 h2
  obtain ⟨c, hc, rfl, rfl, hc'⟩ := exists_curve hC h1
  have hm : MapsTo c (Icc 0 1) (F ⁻¹' {F (c 0)}) := fun t ht ↦
    hD (hle _ _ (C.le_trans (hc' t ht).2 h2)) (hle _ _ (hc' t ht).1)
  exact isPreconnected_Icc.constant_of_mapsTo (hfin _).isDiscrete hc hm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

variable [T2Space M] [T2Space N]

/-- **Small compact causally convex neighbourhoods.** -/
theorem exists_convex_nhds (hC : C.CausallyArcConnected) (hF : Continuous F) (hVo : IsOpen V) (hFV : ∀ x, F x ∈ V)
    (hcpt : ∀ K ⊆ V, IsCompact K → IsCompact (F ⁻¹' K)) (hfin : ∀ y, (F ⁻¹' {y}).Finite)
    (hle : ∀ x y, C.le ⊤ x y → D.le ⊤ (F x) (F y)) (hG : D.GloballyHyperbolic) (hT : D.Tarentin) (p : M) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ Q ∈ 𝓝 p, Q ⊆ O ∧ IsCompact Q ∧ C.CausallyConvexIn Q ⊤ := by
  obtain ⟨A, B, hA, hB, hpA, hΦB, hAB⟩ := SeparatedNhds.of_isCompact_isCompact (isCompact_singleton (x := p))
    ((hfin (F p)).subset (sdiff_subset (t := {p}))).isCompact disjoint_sdiff_right
  have hpA' : p ∈ A := hpA rfl
  set A' := A ∩ interior O with hA'
  have hA'o : IsOpen A' := hA.inter isOpen_interior
  have hpA'' : p ∈ A' := ⟨hpA', mem_interior_iff_mem_nhds.2 hO⟩
  have hdisj : Disjoint A' B := hAB.mono_left inter_subset_left
  obtain ⟨a₀, b₀, h₀, h₀V⟩ := hG.exists_diamond_subset hT (F p) (hVo.mem_nhds (hFV p))
  -- what is over the first diamond and far from the fibre
  set R := F '' (F ⁻¹' (D.diamond ⊤ a₀ b₀) \ (A' ∪ B)) with hR
  have hRc : IsCompact R := (((hcpt _ h₀V (hG.2 a₀ b₀)).diff (hA'o.union hB)).image hF)
  have hpR : F p ∉ R := by
    rintro ⟨x, ⟨-, hx⟩, hxp⟩
    by_cases h : x = p
    · exact hx (Or.inl (h ▸ hpA''))
    · exact hx (Or.inr (hΦB ⟨hxp, h⟩))
  obtain ⟨a, b, h1, h2⟩ := hG.exists_diamond_subset hT (F p)
    (inter_mem (mem_interior_iff_mem_nhds.1 h₀) (hRc.isClosed.isOpen_compl.mem_nhds hpR))
  have hsub : F ⁻¹' (D.diamond ⊤ a b) ⊆ A' ∪ B := fun x hx ↦ by
    by_contra h
    exact (h2 hx).2 ⟨x, ⟨(h2 hx).1, h⟩, rfl⟩
  have hQ : F ⁻¹' (D.diamond ⊤ a b) ∩ A' = F ⁻¹' (D.diamond ⊤ a b) \ B := by
    ext x
    exact ⟨fun h ↦ ⟨h.1, disjoint_left.1 hdisj h.2⟩, fun h ↦ ⟨h.1, (hsub h.1).resolve_right h.2⟩⟩
  refine ⟨F ⁻¹' (D.diamond ⊤ a b) ∩ A', inter_mem (hF.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 h1)) (hA'o.mem_nhds hpA''),
    fun x hx ↦ interior_subset hx.2.2, ?_, fun _ _ ↦ trivial, fun x hx y hy z hz ↦ ?_⟩
  · rw [hQ]
    exact (hcpt _ (fun y hy ↦ h₀V (h2 hy).1) (hG.2 a b)).diff hB
  · obtain ⟨h3, h4⟩ := mem_diamond.1 hz
    obtain ⟨hx1, -⟩ := mem_diamond.1 hx.1
    obtain ⟨-, hy2⟩ := mem_diamond.1 hy.1
    obtain ⟨c, hc, rfl, rfl, hc'⟩ := exists_curve hC h3
    have hover : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ F ⁻¹' (D.diamond ⊤ a b) := fun t ht ↦
      mem_diamond.2 ⟨D.le_trans hx1 (hle _ _ (hc' t ht).1), D.le_trans (hle _ _ (C.le_trans (hc' t ht).2 h4)) hy2⟩
    have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h5 : c '' Icc 0 1 ⊆ A' := (isPreconnected_Icc.image c hc).subset_left_of_subset_union hA'o hB hdisj
      (by rintro _ ⟨t, ht, rfl⟩; exact hsub (hover t ht)) ⟨c 0, ⟨0, h0m, rfl⟩, hx.2⟩
    exact ⟨hover 1 h1m, h5 ⟨1, h1m, rfl⟩⟩

end FiniteCover

open FiniteCover in
/-- **Global hyperbolicity passes to the source of a finite proper order-preserving map.** -/
theorem Causality.GloballyHyperbolic.of_finite_proper {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
    {C : Causality M} {D : Causality N} {F : M → N} {V : Set N} (hG : D.GloballyHyperbolic) (hT : D.Tarentin)
    (hC : C.CausallyArcConnected)
    (hL : ∀ p : M, ∃ U : Opens M, p ∈ U ∧ closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆ {z : M × M | C.le ⊤ z.1 z.2})
    (hF : Continuous F) (hVo : IsOpen V) (hVc : D.CausallyConvexIn V ⊤) (hFV : ∀ x, F x ∈ V)
    (hcpt : ∀ K ⊆ V, IsCompact K → IsCompact (F ⁻¹' K)) (hfin : ∀ y, (F ⁻¹' {y}).Finite)
    (hle : ∀ x y, C.le ⊤ x y → D.le ⊤ (F x) (F y)) : C.GloballyHyperbolic := by
  refine ⟨FiniteCover.isCausal hC hfin hle hG.1, fun p q ↦ ?_⟩
  set K := F ⁻¹' (D.diamond ⊤ (F p) (F q)) with hK
  have hKc : IsCompact K := hcpt _ (hVc.2 _ (hFV p) _ (hFV q)) (hG.2 _ _)
  have hsub : C.diamond ⊤ p q ⊆ K := fun z hz ↦ mem_diamond.2 ⟨hle _ _ (mem_diamond.1 hz).1, hle _ _ (mem_diamond.1 hz).2⟩
  have hKconv : C.CausallyConvexIn K ⊤ := ⟨fun _ _ ↦ trivial, fun x hx y hy z hz ↦ mem_diamond.2
    ⟨D.le_trans (mem_diamond.1 hx).1 (hle _ _ (mem_diamond.1 hz).1), D.le_trans (hle _ _ (mem_diamond.1 hz).2) (mem_diamond.1 hy).2⟩⟩
  refine hKc.of_isClosed_subset (isClosed_of_closure_subset fun z hz ↦ ?_) hsub
  have hlim : ∀ x y : M, (x, y) ∈ closure ({z : M × M | C.le ⊤ z.1 z.2} ∩ K ×ˢ K) → C.le ⊤ x y := fun x y h ↦
    NestedClosed.le_of_mem_closure (C' := C) (fun _ _ h ↦ h) hKc hKconv
      (fun p _ O hO ↦ exists_convex_nhds hC hF hVo hFV hcpt hfin hle hG hT p hO) (fun p _ ↦ hL p) h
  have hends : ∀ w ∈ C.diamond ⊤ p q, p ∈ K ∧ q ∈ K := fun w hw ↦ by
    have h := C.le_trans (mem_diamond.1 hw).1 (mem_diamond.1 hw).2
    exact ⟨hsub (mem_diamond.2 ⟨C.le_refl trivial, h⟩), hsub (mem_diamond.2 ⟨h, C.le_refl trivial⟩)⟩
  refine mem_diamond.2 ⟨hlim _ _ ?_, hlim _ _ ?_⟩
  · exact map_mem_closure (f := fun w : M ↦ (p, w)) (by fun_prop) hz fun w hw ↦ ⟨(mem_diamond.1 hw).1, (hends w hw).1, hsub hw⟩
  · exact map_mem_closure (f := fun w : M ↦ (w, q)) (by fun_prop) hz fun w hw ↦ ⟨(mem_diamond.1 hw).2, hsub hw, (hends w hw).2⟩

end Causal
