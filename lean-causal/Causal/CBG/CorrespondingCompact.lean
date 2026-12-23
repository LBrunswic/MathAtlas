import Causal.CBG.Corresponding
import Causal.CBG.Pgcd
import Causal.GluingCompact
import Causal.CauchySliceCausal
import Causal.LevinTimeFunction
import Causal.OpenSetDictionary

/-!
# Do CGHD data keep corresponding points in a compact set? Exactly when `C` is closed

Programme target `T-abs-cbg-corresponding-compact` (`programme/roadmap.toml`; layer 1, no paper
label). The question: for `h : CGHDData 𝔊 s t U ψ S` (`U` a common Cauchy development of `M` and `N`),
is `Gluing.CorrespondingCompact (Subtype.val : U → M) (ψ ∘ Subtype.val)` (DEC-160's localisation
property of the gluing of `M` and `N` along `U`) a theorem? **No.** This file proves what the data do
give; the counterexample over the flat geometry is in `Causal.Flat.CBGCorrespondingCompact`.

## What is proved (no `sorry`)

* **The bridge** `IsCorrPair.isCorrespondingBoundaryPair_iff`: a pair `(p, q)` is a corresponding
  boundary pair of the gluing iff `p ∈ ∂U` and `Corresponds U ψ p q`. So the gluing's `C` is
  `correspondingSet U ψ` (`IsCorrPair.correspondingLeft_eq`).
* **At a point of `C` the property is a theorem** (`CGHDData.exists_isCompact_of_mem_correspondingSet`):
  near `p ∈ C` the corresponding points are the values of the germ extension of `ψ`
  (`CGHDData.ext_continue`), and `N` is weakly locally compact
  (`Causality.weaklyLocallyCompactSpace_of_globallyHyperbolic`: tarentin and compact diamonds).
* **The criterion** `CGHDData.correspondingCompact_iff`: the property holds iff `C` is closed. It can
  fail only at a point of `closure C ∖ C`.
* **Without corresponding boundary points** the property is vacuous
  (`correspondingCompact_of_correspondingSet_eq_empty`); every `CGHDData` extends to such data
  (`exists_extension_correspondingCompact`).
* **Two causally convex open sets** `S ⊆ U ⊆ W` of one globally hyperbolic `M` with Cauchy surface `S`,
  `W` connected (past-closed open sets are causally convex): `cghdData_restrict`
  (`U` is CGHD data for `M` and the spacetime `W`, by the identity; `S` is a Cauchy surface of each by
  `Causality.IsCauchySurfaceOn.of_causallyConvexIn`),
  `correspondingCompact_restrict_iff` (the property holds iff `∂U ∩ W` is closed in `M`),
  `correspondingCompact_restrict_swap` (from `W` to `M` it always holds).

## Hypothesis checklist

| hypothesis | role |
|---|---|
| `CGHDData` over a `Geometry` | `isCorrPair` (bridge), `ext_continue` (from the restart fields), `gh'` with A2 `tarentin` (local compactness of `N`) |
| `M`, `N` T2, connected, second countable | the standing hypotheses of `CGHDData.ext_continue` |
| `cghdData_restrict`: `M` globally hyperbolic with Cauchy surface `S`; `U`, `W` causally convex in `M`; `W` connected | the first four give the Cauchy surfaces and the global hyperbolicity of `U` and `W`; the last makes `W` a spacetime of the setting |

## SCOPE (disclosed)

* The compact `J⁺(ψ S) ∩ J⁻(p₀')` route (`IsCorrPair.exists_corresponds_of_le`) is not used: it bounds
  the corresponding points of the boundary points below one point of `C`, and at a point of
  `closure C ∖ C` there is no such `p₀`.
* The criterion is for the `M` side. The `N` side is the same statement for `ψ⁻¹`; the swapped
  data `CGHDData 𝔊 t s h.V ψ⁻¹ (ψ '' S)` are not built here.
* ETT layer: no model is imported, directly or transitively. `causal_ladder` does not apply: the
  property is not a property of one causality.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace

universe u

namespace CBG

/-! ### 1. The bridge between `Corresponds` and `IsCorrespondingBoundaryPair` -/

section Bridge

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {C : Causality M}
  {D : Causality N} {U : Opens M} {V : Opens N} {ψ : M → N} {g : N → M}

/-- **The bridge**: for the gluing of `M` and `N` along `U`, a corresponding boundary pair is a point
`p ∈ ∂U` with a corresponding point `q`; `q ∈ ∂ψ(U)` is automatic
(`IsCorrPair.mem_frontier_of_corresponds`). -/
theorem IsCorrPair.isCorrespondingBoundaryPair_iff [T2Space M] (h : IsCorrPair C D U V ψ g)
    {p : M} {q : N} :
    Gluing.IsCorrespondingBoundaryPair (Subtype.val : U → M) (ψ ∘ Subtype.val) p q ↔
      p ∈ frontier (U : Set M) ∧ Corresponds (U : Set M) ψ p q := by
  have hV : range (ψ ∘ (Subtype.val : U → M)) = V := by
    rw [range_comp, Subtype.range_coe]
    exact Subset.antisymm h.mapsTo.image_subset
      fun y hy => ⟨g y, h.mapsTo_inv hy, h.rightInvOn hy⟩
  have hU : range (Subtype.val : U → M) = U := Subtype.range_coe
  constructor
  · rintro ⟨hp, -, hc⟩
    rw [hU] at hp
    refine ⟨hp, fun O hO O' hO' => ?_⟩
    obtain ⟨w, hw, hw'⟩ := hc O hO O' hO'
    exact ⟨w, w.2, hw, hw'⟩
  · rintro ⟨hp, hc⟩
    refine ⟨by rwa [hU], by rw [hV]; exact h.mem_frontier_of_corresponds hp hc, ?_⟩
    intro O hO O' hO'
    obtain ⟨x, hxU, hxO, hx⟩ := hc O hO O' hO'
    exact ⟨⟨x, hxU⟩, hxO, hx⟩

/-- The set `C` of the gluing is `correspondingSet U ψ`. -/
theorem IsCorrPair.correspondingLeft_eq [T2Space M] (h : IsCorrPair C D U V ψ g) :
    Gluing.correspondingLeft (Subtype.val : U → M) (ψ ∘ Subtype.val) =
      correspondingSet (U : Set M) ψ := by
  ext p
  simp only [Gluing.correspondingLeft, correspondingSet, mem_setOf_eq,
    h.isCorrespondingBoundaryPair_iff, exists_and_left]

end Bridge

/-! ### 2. The property for CGHD data: exactly "`C` is closed" -/

section LevelA

variable {𝔊 : Geometry.{u}} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {s : 𝔊.Str M} {t : 𝔊.Str N} {U : Opens M} {ψ : M → N} {S : Set M}

namespace CGHDData

variable [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
  [T2Space N] [ConnectedSpace N] [SecondCountableTopology N]

/-- At a point `p` of `C` the corresponding points are locally in a compact set, with no further
hypothesis: near `p` they are the values of the germ extension `φ` of `ψ` (`ext_continue`), and `N` is
weakly locally compact. -/
theorem exists_isCompact_of_mem_correspondingSet (h : CGHDData 𝔊 s t U ψ S) {p : M}
    (hp : p ∈ correspondingSet (U : Set M) ψ) : ∃ O ∈ 𝓝 p, ∃ K : Set N, IsCompact K ∧
      ∀ x ∈ O, ∀ y, x ∈ frontier (U : Set M) → Corresponds (U : Set M) ψ x y → y ∈ K := by
  haveI := Causality.weaklyLocallyCompactSpace_of_globallyHyperbolic (𝔊.tarentin t h.gh') h.gh'
  obtain ⟨hpf, q, hc⟩ := hp
  obtain ⟨O, φ, hpO, hφ, hφp, heq, -⟩ := h.ext_continue hpf hc
  have hφc := (𝔊.isEMorphismOn_of_isMor hφ).continuousOn
  obtain ⟨K, hK, hKq⟩ := exists_compact_mem_nhds q
  refine ⟨O ∩ φ ⁻¹' K, inter_mem (O.isOpen.mem_nhds hpO)
    ((hφc.continuousAt (O.isOpen.mem_nhds hpO)).preimage_mem_nhds (by rwa [hφp])), K, hK, ?_⟩
  rintro x ⟨hxO, hxK⟩ y hxf hxy
  haveI : NeBot (𝓝[U] x) := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hxf)
  have ht : Tendsto ψ (𝓝[U] x) (𝓝 (φ x)) := by
    refine Tendsto.congr' ?_
      ((hφc.continuousAt (O.isOpen.mem_nhds hxO)).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [inter_mem_nhdsWithin (U : Set M) (O.isOpen.mem_nhds hxO)] with z hz
    exact heq ⟨hz.2, hz.1⟩
  have hcl : ClusterPt y (𝓝 (φ x)) :=
    ClusterPt.mono (corresponds_iff_mapClusterPt.1 hxy : ClusterPt y (map ψ (𝓝[U] x))) ht
  rw [eq_of_nhds_neBot hcl]
  exact hxK

/-- **For CGHD data the property is exactly the closedness of `C`** in `M` (equivalently in `∂U`): the
corresponding points stay locally in a compact set iff the set of boundary points of `U` having a
corresponding point is closed. `C` is always open in `∂U` (`isOpen_correspondingSet`). -/
theorem correspondingCompact_iff (h : CGHDData 𝔊 s t U ψ S) :
    Gluing.CorrespondingCompact (Subtype.val : U → M) (ψ ∘ Subtype.val) ↔
      IsClosed (correspondingSet (U : Set M) ψ) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun _ => by rw [Subsingleton.elim (correspondingSet (U : Set M) ψ) ∅]; exact isClosed_empty,
      fun _ x => (hM.false x).elim⟩
  have hP := h.isCorrPair
  constructor
  · intro hc
    rw [← hP.correspondingLeft_eq]
    exact Gluing.isClosed_correspondingLeft_of_correspondingCompact hc
  · intro hcl p _
    by_cases hp : p ∈ correspondingSet (U : Set M) ψ
    · obtain ⟨O, hO, K, hK, hOK⟩ := h.exists_isCompact_of_mem_correspondingSet hp
      refine ⟨O, hO, K, hK, fun x hx y hxy => ?_⟩
      obtain ⟨hxf, hc⟩ := hP.isCorrespondingBoundaryPair_iff.1 hxy
      exact hOK x hx y hxf hc
    · refine ⟨_, hcl.isOpen_compl.mem_nhds hp, ∅, isCompact_empty, fun x hx y hxy => ?_⟩
      obtain ⟨hxf, hc⟩ := hP.isCorrespondingBoundaryPair_iff.1 hxy
      exact absurd ⟨hxf, y, hc⟩ hx

/-- **The property for a pair without corresponding boundary points**, as a maximal one (vacuously). -/
theorem correspondingCompact_of_correspondingSet_eq_empty (h : CGHDData 𝔊 s t U ψ S)
    (he : correspondingSet (U : Set M) ψ = ∅) :
    Gluing.CorrespondingCompact (Subtype.val : U → M) (ψ ∘ Subtype.val) :=
  h.correspondingCompact_iff.2 (by rw [he]; exact isClosed_empty)

/-- Every common Cauchy sub-development extends to one with the property, which holds there vacuously: the
extension has no corresponding boundary point (`exists_extension_correspondingSet_eq_empty`). -/
theorem exists_extension_correspondingCompact (h : CGHDData 𝔊 s t U ψ S) :
    ∃ (U' : Opens M) (ψ' : M → N), U ≤ U' ∧ EqOn ψ' ψ U ∧ CGHDData 𝔊 s t U' ψ' S ∧
      Gluing.CorrespondingCompact (Subtype.val : U' → M) (ψ' ∘ Subtype.val) := by
  obtain ⟨U', ψ', hle, heq, h', he⟩ := h.exists_extension_correspondingSet_eq_empty
  exact ⟨U', ψ', hle, heq, h', h'.correspondingCompact_of_correspondingSet_eq_empty he⟩

end CGHDData

/-! ### 3. Two causally convex open sets `U ⊆ W` of one spacetime -/

/-- A total map `M → W` which is the identity on `W` (`w₀` off `W`). -/
noncomputable def corestr (W : Opens M) (w₀ : W) (x : M) : W := by
  classical exact if hx : x ∈ W then ⟨x, hx⟩ else w₀

theorem val_corestr {W : Opens M} (w₀ : W) {x : M} (hx : x ∈ W) : (corestr W w₀ x : M) = x := by
  simp only [corestr, dif_pos hx]

theorem corestr_eq {W : Opens M} (w₀ : W) {x : M} (hx : x ∈ W) : corestr W w₀ x = ⟨x, hx⟩ :=
  Subtype.ext (val_corestr w₀ hx)

theorem continuousOn_corestr (W : Opens M) (w₀ : W) : ContinuousOn (corestr W w₀) W := by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  exact continuousOn_id.congr fun x hx => val_corestr w₀ hx

variable [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]

/-- **CGHD data from two causally convex open sets.** `M` globally hyperbolic with Cauchy surface `S`,
`S ⊆ U ⊆ W` open and causally convex in `M`, `W` connected: `U` is a common Cauchy development of `M` and of the
spacetime `W` (`Geometry.restrict`), by the identity. -/
theorem cghdData_restrict (s : 𝔊.Str M) (hG : (𝔊.causality s).GloballyHyperbolic)
    (hS : (𝔊.causality s).IsCauchySurface S) {U W : Opens M} (hSU : S ⊆ U) (hUW : U ≤ W)
    (hU : (𝔊.causality s).CausallyConvexIn (U : Set M) ⊤)
    (hW : (𝔊.causality s).CausallyConvexIn (W : Set M) ⊤) [ConnectedSpace W] (w₀ : W) :
    CGHDData 𝔊 s (𝔊.restrict s W) U (corestr W w₀) S := by
  have hA := 𝔊.causallyArcConnected s hG
  have hSW : S ⊆ (W : Set M) := hSU.trans hUW
  have hm : 𝔊.IsMor s (𝔊.restrict s W) U (corestr W w₀) :=
    (𝔊.isMor_corestrict_iff s W s U _).2
      (𝔊.isMor_congr (𝔊.isMor_id s U) fun x hx => (val_corestr w₀ (hUW hx)).symm)
  have hinj : InjOn (corestr W w₀) U := fun x hx y hy hxy => by
    rw [← val_corestr w₀ (hUW hx), hxy, val_corestr w₀ (hUW hy)]
  have himg : corestr W w₀ '' S = Subtype.val ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_preimage, val_corestr w₀ (hSW hx)]; exact hx
    · intro hy
      exact ⟨y, hy, corestr_eq w₀ y.2⟩
  have hcU := hS.of_causallyConvexIn hU hSU
  have hcW := hS.of_causallyConvexIn hW hSW
  have hG' : (𝔊.causality (𝔊.restrict s W)).GloballyHyperbolic := by
    rw [𝔊.causality_restrict]
    exact Causality.globallyHyperbolic_toSubtype
      (Causality.GloballyHyperbolicOn.of_causallyConvexIn hA hG hW)
  have hcy' : (𝔊.causality (𝔊.restrict s W)).IsCauchySurface (corestr W w₀ '' S) := by
    rw [𝔊.causality_restrict, himg]
    exact Causality.isCauchySurfaceOn_iff_toSubtype.1 hcW
  have hE := 𝔊.isEMorphismOn_of_isMor hm
  have hcyV := (hE.isCauchySurfaceOn_image_iff hinj le_rfl
    (U := hE.imageOpens U le_rfl) rfl hSU).1 hcU
  have hA' := 𝔊.causallyArcConnected _ hG'
  exact
    { isMor := hm
      injOn := hinj
      gh := hG
      gh' := hG'
      ghOn := Causality.GloballyHyperbolicOn.of_causallyConvexIn hA hG hU
      ghOn' := Causality.GloballyHyperbolicOn.of_causallyConvexIn hA' hG'
        (Causality.causallyConvexIn_of_isCauchySurfaceOn hG'.1 hA'
          (Causality.curvesExtendOn_top.2 (Causality.curvesExtend_of_t1_secondCountable _))
          le_top (image_mono hSU) hcyV hcy')
      subset := hSU
      cauchy := hS
      cauchyOn := hcU
      cauchy' := hcy'
      cauchyOn' := hcyV }

omit [ConnectedSpace M] [SecondCountableTopology M] in
/-- For `U ⊆ W` and the identity, the boundary points of `U` with a corresponding point in `W` are
those in `W`. -/
theorem correspondingSet_corestr {U W : Opens M} (hUW : U ≤ W) (w₀ : W) :
    correspondingSet (U : Set M) (corestr W w₀) = frontier (U : Set M) ∩ W := by
  ext p
  constructor
  · rintro ⟨hp, q, hc⟩
    refine ⟨hp, ?_⟩
    have : p = q := by
      by_contra hne
      obtain ⟨O, O', hO, hO', hpO, hqO', hd⟩ := t2_separation hne
      obtain ⟨x, hxU, hxO, hx⟩ := hc O (hO.mem_nhds hpO) (Subtype.val ⁻¹' O')
        ((hO'.preimage continuous_subtype_val).mem_nhds hqO')
      rw [mem_preimage, val_corestr w₀ (hUW hxU)] at hx
      exact Set.disjoint_left.1 hd hxO hx
    rw [this]; exact q.2
  · rintro ⟨hp, hpW⟩
    refine ⟨hp, corestr W w₀ p, ?_⟩
    haveI : NeBot (𝓝[(U : Set M)] p) := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hp)
    exact corresponds_iff_mapClusterPt.2 (((continuousOn_corestr W w₀ p hpW).tendsto.mono_left
      (nhdsWithin_mono p hUW)).mapClusterPt)

/-- **The property for two causally convex open sets**: it holds iff `∂U ∩ W` is closed in `M`. -/
theorem correspondingCompact_restrict_iff (s : 𝔊.Str M) (hG : (𝔊.causality s).GloballyHyperbolic)
    (hS : (𝔊.causality s).IsCauchySurface S) {U W : Opens M} (hSU : S ⊆ U) (hUW : U ≤ W)
    (hU : (𝔊.causality s).CausallyConvexIn (U : Set M) ⊤)
    (hW : (𝔊.causality s).CausallyConvexIn (W : Set M) ⊤) [ConnectedSpace W] (w₀ : W) :
    Gluing.CorrespondingCompact (Subtype.val : U → M) (corestr W w₀ ∘ Subtype.val) ↔
      IsClosed (frontier (U : Set M) ∩ W) := by
  rw [(cghdData_restrict s hG hS hSU hUW hU hW w₀).correspondingCompact_iff,
    correspondingSet_corestr hUW]

omit [ConnectedSpace M] [SecondCountableTopology M] in
/-- **The other side always holds there**: from `W` to `M`, the corresponding points of the points of a
compact neighbourhood in `W` are these points themselves. -/
theorem correspondingCompact_restrict_swap {U W : Opens M} [WeaklyLocallyCompactSpace W]
    (hUW : U ≤ W) (w₀ : W) :
    Gluing.CorrespondingCompact (corestr W w₀ ∘ (Subtype.val : U → M)) Subtype.val := by
  intro y _
  obtain ⟨K, hK, hKy⟩ := exists_compact_mem_nhds y
  refine ⟨K, hKy, Subtype.val '' K, hK.image continuous_subtype_val, fun y' hy' x hx => ?_⟩
  refine ⟨y', hy', ?_⟩
  by_contra hne
  obtain ⟨O', O, hO', hO, hyO', hxO, hd⟩ := t2_separation hne
  obtain ⟨w, hw, hw'⟩ := hx.2.2 (Subtype.val ⁻¹' O')
    ((hO'.preimage continuous_subtype_val).mem_nhds hyO') O (hO.mem_nhds hxO)
  rw [mem_preimage, comp_apply, val_corestr w₀ (hUW w.2)] at hw
  exact Set.disjoint_left.1 hd hw hw'

end LevelA

end CBG

end Causal
