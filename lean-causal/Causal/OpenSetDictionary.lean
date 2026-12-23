import Causal.CompactSlabs
import Causal.Ers475CauchyForm
import Causal.GluingGeneric.Basic
import Causal.LocalOfOpens

/-!
# The properties of an open set, read on the space `↥W` or in the ambient `M`

ETT programme, layer 1 (T-abs-lorentz-modelfree-hoist; ETT-layer imports only, no model, no metric). **No label
is marked.** Moved from lean-lorentz (`Lorentz/AmbientReading/Abstract.lean`, target T-loc-quasilinear-reading, and
`IsCommonDevelopment.edge` from `Lorentz/AmbientReading/Examples.lean`), the names unchanged but for
`preimage_diamond_toSubtype`, `preimage_Jplus_toSubtype` and `preimage_Jminus_toSubtype`.

The theorems of ERS 1802.03020 in lean-causal (`Causal.ErsUniqueness`, `Causal.ErsMughd`, `Causal.CompactSlabs`)
take causalities of the ambient `M` and ask their properties *on* an open `W` (kb/0001). A model that lives on
`W` alone proves them for the space `↥W`. Two dictionaries:

1. **For a causality `C` of `M`**: each property on `W` is the property of the spacetime `(C.restrict W).toSubtype`,
   an equivalence (`…On_iff_toSubtype`). Elsewhere in the library: one direction for arc-connectedness, push-up,
   chronal neighbours, Cauchy surfaces and compact slabs (`Causal.CompactSlabs`) and for global hyperbolicity
   (`Causal.CBG.Pgcd`); the equivalence for Cauchy surfaces `S ⊆ W` (`Causal.ErsEtaleMghd`) and for absolute minimality
   (`Causal.GluingGeneric.Basic`).
   The spacetime depends on the relations of the open subsets of `W` only (`restrict_toSubtype_eq_iff`).
2. **For a causality `C` of the space `↥W`**, read in `M` by `(LocalCausality.ofOpens C).extend`: the same with `C`
   itself (`extend_ofOpens_…On`), and what holds on all of `M`:

| on `M`, for the extended causality | iff, for `C` |
|---|---|
| absolutely minimal on every open set of `M` | absolutely minimal on every open set of `↥W` |
| causally arc-connected, push-up, causally open, causal, globally hyperbolic | the same |
| chronal neighbours | the same, and `W = M` |
| tarentin | only if every point outside `W` is isolated |

So the forms *on `W`* are the ones to use for tarentin and chronal neighbours: the ladder forms on
`M` are false as soon as `W ≠ M` (and `M` has no isolated point).

3. `isCauchyLocalDevelopment_iff_toSubtype`: the four hypotheses that the ERS theorems ask of one development;
   `IsCauchySurfaceOn.closure_inter_subset`: its Cauchy surface is closed in it.
4. `IsCommonDevelopment.edge`: the three edge hypotheses of ERS Theorem 4.64 (`ers_theorem_4_64`), when `W` is itself a
   common development of `W` and `U₂`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `M` a topological space, `W` open, `C` any causality | ✓ all that the equivalences on `W` ask |
| `S ⊆ W` | ⚠ weakened: not asked |
| `M` a T1 space | only for global hyperbolicity on all of `M` (`extend_ofOpens_globallyHyperbolic_iff`) |
| `M` Hausdorff, second countable; `C` causally arc-connected, chronal neighbours | only in item 3; push-up too for the development |

## SCOPE (disclosed)

* No definition is made; causal openness on `W` is written `C.CausallyOpenFutureOn W ∧ C.dual.CausallyOpenFutureOn W`.
* `S` is any subset of `M`; its trace on `↥W` is `Subtype.val ⁻¹' S`. `S ⊆ W` is not asked.
* That a diamond of `W` lies in `W` is `causallyConvexIn_diamond.1` (`Causal.Properties`), not restated.
* `Causal.CompactSlabs` has private copies of `restrict_toSubtype_le_top_iff`, `preimage_Jplus_toSubtype` and
  `preimage_Jminus_toSubtype`; this module imports it, so they stay there. `Causal.ErsEtaleMghd` has
  `isCauchySurfaceOn_iff_toSubtype` for `S ⊆ W` (`isCauchySurfaceOn_iff_restrict_toSubtype`).
* In `IsCommonDevelopment.edge` the restart is `W` itself: the case in which Theorem 4.64 says nothing new.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology
open GluingGeneric (traceOpens imageOpens_traceOpens)

universe u

variable {M : Type u} [TopologicalSpace M] {W : Opens M}

namespace Causality

variable {C C₁ C₂ : Causality M} {S : Set M}

/-! ## 1. A causality of `M`: the open set `W` and the space `↥W` -/

section Dictionary

theorem restrict_toSubtype_le_iff {U : Opens M} (hU : U ≤ W) (x y : W) :
    ((C.restrict W).toSubtype).le (traceOpens W U) x y ↔ C.le U x y := by
  change C.le (imageOpens (traceOpens W U)) x y ↔ _
  rw [imageOpens_traceOpens hU]

theorem restrict_toSubtype_lt_iff {U : Opens M} (hU : U ≤ W) (x y : W) :
    ((C.restrict W).toSubtype).lt (traceOpens W U) x y ↔ C.lt U x y := by
  change C.lt (imageOpens (traceOpens W U)) x y ↔ _
  rw [imageOpens_traceOpens hU]

theorem restrict_toSubtype_le_top_iff (x y : W) :
    ((C.restrict W).toSubtype).le ⊤ x y ↔ C.le W x y := by
  change C.le (imageOpens (⊤ : Opens W)) x y ↔ _
  rw [imageOpens_top]

/-- **The spacetime `↥W` sees the relations of the open subsets of `W`, and nothing else.** -/
theorem restrict_toSubtype_eq_iff : (C₁.restrict W).toSubtype = (C₂.restrict W).toSubtype ↔
    ∀ U : Opens M, U ≤ W → ∀ x y, (C₁.le U x y ↔ C₂.le U x y) ∧ (C₁.lt U x y ↔ C₂.lt U x y) := by
  constructor
  · intro h U hU x y
    constructor
    · constructor <;> intro hxy
      · have := (restrict_toSubtype_le_iff hU ⟨x, hU (C₁.le_mem_left hxy)⟩ ⟨y, hU (C₁.le_mem_right hxy)⟩).2 hxy
        rw [h] at this; exact (restrict_toSubtype_le_iff hU _ _).1 this
      · have := (restrict_toSubtype_le_iff hU ⟨x, hU (C₂.le_mem_left hxy)⟩ ⟨y, hU (C₂.le_mem_right hxy)⟩).2 hxy
        rw [← h] at this; exact (restrict_toSubtype_le_iff hU _ _).1 this
    · constructor <;> intro hxy
      · have := (restrict_toSubtype_lt_iff hU ⟨x, hU (C₁.lt_mem_left hxy)⟩ ⟨y, hU (C₁.lt_mem_right hxy)⟩).2 hxy
        rw [h] at this; exact (restrict_toSubtype_lt_iff hU _ _).1 this
      · have := (restrict_toSubtype_lt_iff hU ⟨x, hU (C₂.lt_mem_left hxy)⟩ ⟨y, hU (C₂.lt_mem_right hxy)⟩).2 hxy
        rw [← h] at this; exact (restrict_toSubtype_lt_iff hU _ _).1 this
  · intro h
    apply causality_eq_of_toPrecausality
    ext V x y
    · exact (h _ (imageOpens_le V) x y).1
    · exact (h _ (imageOpens_le V) x y).2

/-- A curve of the space `↥W` is a curve of `M`. -/
theorem curveOn_val {r : Opens M → M → M → Prop} {V : Opens W} {c : ℝ → W} {a b : ℝ}
    (hc : CurveOn (fun (N : Opens W) (x y : W) => r (imageOpens N) x y) V c a b) :
    CurveOn r (imageOpens V) (fun t => (c t : M)) a b where
  mem t ht := val_mem_imageOpens.2 (hc.mem t ht)
  rel t ht N hN htN := by
    obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht (traceOpens W N)
      (fun _ hz => val_mem_imageOpens.1 (hN hz)) htN
    refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => ?_⟩
    have := hrel s hs s' hs' h1 h2 h3
    rwa [imageOpens_traceOpens (hN.trans (imageOpens_le V))] at this

theorem causallyArcConnectedOn_iff_toSubtype :
    C.CausallyArcConnectedOn W ↔ ((C.restrict W).toSubtype).CausallyArcConnected := by
  refine ⟨CausallyArcConnectedOn.toSubtype, fun h => causallyArcConnectedOn_iff.2 fun U hU p q =>
    ⟨fun hpq => ?_, fun hpq => ?_⟩⟩
  · obtain ⟨c, hc, h0, h1⟩ := (h (traceOpens W U) le_top ⟨p, hU (C.le_mem_left hpq)⟩
      ⟨q, hU (C.le_mem_right hpq)⟩).1.1 ((restrict_toSubtype_le_iff hU _ _).2 hpq)
    have := curveOn_val (r := C.le) hc
    rw [imageOpens_traceOpens hU] at this
    exact ⟨_, this, congrArg Subtype.val h0, congrArg Subtype.val h1⟩
  · obtain ⟨c, hc, h0, h1⟩ := (h (traceOpens W U) le_top ⟨p, hU (C.lt_mem_left hpq)⟩
      ⟨q, hU (C.lt_mem_right hpq)⟩).2.1 ((restrict_toSubtype_lt_iff hU _ _).2 hpq)
    have := curveOn_val (r := C.lt) hc
    rw [imageOpens_traceOpens hU] at this
    exact ⟨_, this, congrArg Subtype.val h0, congrArg Subtype.val h1⟩

theorem pushUpOn_iff_toSubtype : C.PushUpOn W ↔ ((C.restrict W).toSubtype).PushUp := by
  refine ⟨PushUpOn.toSubtype, fun h U hU x y z => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
  · have hx := hU (C.lt_mem_left h1)
    have hy := hU (C.lt_mem_right h1)
    have hz := hU (C.le_mem_right h2)
    exact (restrict_toSubtype_lt_iff hU ⟨x, hx⟩ ⟨z, hz⟩).1 ((pushUp_iff.1 h (traceOpens W U)).1
      ((restrict_toSubtype_lt_iff hU ⟨x, hx⟩ ⟨y, hy⟩).2 h1)
      ((restrict_toSubtype_le_iff hU ⟨y, hy⟩ ⟨z, hz⟩).2 h2))
  · have hx := hU (C.le_mem_left h1)
    have hy := hU (C.lt_mem_left h2)
    have hz := hU (C.lt_mem_right h2)
    exact (restrict_toSubtype_lt_iff hU ⟨x, hx⟩ ⟨z, hz⟩).1 ((pushUp_iff.1 h (traceOpens W U)).2
      ((restrict_toSubtype_le_iff hU ⟨x, hx⟩ ⟨y, hy⟩).2 h1)
      ((restrict_toSubtype_lt_iff hU ⟨y, hy⟩ ⟨z, hz⟩).2 h2))

theorem chronalNeighboursOn_iff_toSubtype :
    C.ChronalNeighboursOn W ↔ ((C.restrict W).toSubtype).ChronalNeighbours := by
  refine ⟨ChronalNeighboursOn.toSubtype, fun h V hV v hv => ⟨?_, ?_⟩⟩
  · obtain ⟨p, hp, hpv⟩ := h.1 (traceOpens W V) ⟨v, hV hv⟩ hv
    exact ⟨p, hp, (restrict_toSubtype_lt_iff hV p ⟨v, hV hv⟩).1 hpv⟩
  · obtain ⟨p, hp, hpv⟩ := h.2 (traceOpens W V) ⟨v, hV hv⟩ hv
    exact ⟨p, hp, (restrict_toSubtype_lt_iff hV ⟨v, hV hv⟩ p).1 hpv⟩

theorem preimage_diamond_toSubtype (p q : W) :
    Subtype.val ⁻¹' C.diamond W p q = ((C.restrict W).toSubtype).diamond ⊤ p q := by
  ext z
  rw [mem_preimage, mem_diamond, mem_diamond, restrict_toSubtype_le_top_iff,
    restrict_toSubtype_le_top_iff]

theorem tarentinOn_iff_toSubtype : C.TarentinOn W ↔ ((C.restrict W).toSubtype).Tarentin := by
  have hd : ∀ p q : W, Subtype.val ⁻¹' C.openDiamond W p q =
      ((C.restrict W).toSubtype).openDiamond ⊤ p q := fun p q => by
    rw [openDiamond, openDiamond, ← preimage_diamond_toSubtype]
    exact W.isOpen.isOpenMap_subtype_val.preimage_interior_eq_interior_preimage continuous_subtype_val _
  constructor
  · intro h x N hN
    obtain ⟨p, ⟨p, hp, rfl⟩, q, ⟨q, hq, rfl⟩, hx⟩ :=
      h x x.2 _ (W.isOpen.isOpenMap_subtype_val.image_mem_nhds hN)
    exact ⟨p, hp, q, hq, by rw [← hd]; exact hx⟩
  · intro h x hx N hN
    obtain ⟨p, hp, q, hq, hxd⟩ := h ⟨x, hx⟩ _ (continuous_subtype_val.continuousAt.preimage_mem_nhds hN)
    rw [← hd] at hxd
    exact ⟨p, hp, q, hq, hxd⟩

private theorem isCompact_iff_preimage {K : Set M} (hK : K ⊆ W) :
    IsCompact K ↔ IsCompact (Subtype.val ⁻¹' K : Set W) :=
  (IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hK)).symm

/-- **`W` is globally hyperbolic exactly when the spacetime `↥W` is.** -/
theorem globallyHyperbolicOn_iff_toSubtype :
    C.GloballyHyperbolicOn W ↔ ((C.restrict W).toSubtype).GloballyHyperbolic := by
  refine ⟨globallyHyperbolic_toSubtype, fun h => ⟨fun x y hxy hyx => ?_, fun p q => ?_⟩⟩
  · exact congrArg Subtype.val (h.1
      ((restrict_toSubtype_le_top_iff ⟨x, C.le_mem_left hxy⟩ ⟨y, C.le_mem_right hxy⟩).2 hxy)
      ((restrict_toSubtype_le_top_iff _ _).2 hyx))
  · rcases (C.diamond W p q).eq_empty_or_nonempty with he | ⟨z, hz⟩
    · rw [he]; exact isCompact_empty
    · have hz := mem_diamond.1 hz
      rw [isCompact_iff_preimage causallyConvexIn_diamond.1]
      have := h.2 ⟨p, C.le_mem_left hz.1⟩ ⟨q, C.le_mem_right hz.2⟩
      rwa [← preimage_diamond_toSubtype] at this

/-- **`S` is a Cauchy surface of `W` exactly when its trace is one of the spacetime `↥W`**; `S ⊆ W` is not
asked. -/
theorem isCauchySurfaceOn_iff_toSubtype :
    C.IsCauchySurfaceOn W S ↔ ((C.restrict W).toSubtype).IsCauchySurface (Subtype.val ⁻¹' S) := by
  refine ⟨IsCauchySurfaceOn.toSubtype, fun h => ?_⟩
  have key := IsEMorphismOn.isCauchySurfaceOn_image_iff (isEMorphism_val_restrict C W)
    Subtype.val_injective.injOn (V := ⊤) le_rfl (U := W)
    (by rw [Opens.coe_top, image_univ, Subtype.range_coe]) (subset_univ (Subtype.val ⁻¹' S))
  rw [image_preimage_eq_inter_range, Subtype.range_coe] at key
  exact (key.1 h).of_inter_eq (by rw [inter_assoc, inter_self])

theorem preimage_Jplus_toSubtype :
    Subtype.val ⁻¹' C.Jplus W S = ((C.restrict W).toSubtype).Jplus ⊤ (Subtype.val ⁻¹' S) := by
  ext x
  constructor
  · rintro ⟨s, hs, hsx⟩
    exact ⟨⟨s, C.le_mem_left hsx⟩, hs, (restrict_toSubtype_le_top_iff _ _).2 hsx⟩
  · rintro ⟨s, hs, hsx⟩
    exact ⟨s, hs, (restrict_toSubtype_le_top_iff _ _).1 hsx⟩

theorem preimage_Jminus_toSubtype :
    Subtype.val ⁻¹' C.Jminus W S = ((C.restrict W).toSubtype).Jminus ⊤ (Subtype.val ⁻¹' S) :=
  preimage_Jplus_toSubtype (C := C.dual)

/-- **The slabs of `W` are compact exactly when those of the spacetime `↥W` are.** -/
theorem compactSlabs_iff_toSubtype :
    C.CompactSlabs W S ↔ ((C.restrict W).toSubtype).CompactSlabs ⊤ (Subtype.val ⁻¹' S) := by
  refine ⟨fun h q => ?_, compactSlabs_of_toSubtype⟩
  have hsing : (Subtype.val ⁻¹' {q.1} : Set W) = {q} := by
    ext x; exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [← hsing, ← preimage_Jminus_toSubtype, ← preimage_Jplus_toSubtype, ← preimage_Jplus_toSubtype, ← preimage_Jminus_toSubtype,
    ← preimage_inter, ← preimage_inter]
  have hm : C.Jminus W {q.1} ∩ C.Jplus W S ⊆ W := fun x hx => by
    obtain ⟨⟨_, _, hx⟩, _⟩ := hx; exact C.le_mem_left hx
  have hp : C.Jplus W {q.1} ∩ C.Jminus W S ⊆ W := fun x hx => by
    obtain ⟨⟨_, _, hx⟩, _⟩ := hx; exact C.le_mem_right hx
  exact ⟨(isCompact_iff_preimage hm).1 (h q).1, (isCompact_iff_preimage hp).1 (h q).2⟩

theorem isAcausalOn_iff_toSubtype :
    C.IsAcausalOn W S ↔ ((C.restrict W).toSubtype).IsAcausal (Subtype.val ⁻¹' S) := by
  constructor
  · intro h x hx y hy hxy
    exact Subtype.ext (h x hx y hy ((restrict_toSubtype_le_top_iff _ _).1 hxy))
  · intro h x hx y hy hxy
    exact congrArg Subtype.val (h ⟨x, C.le_mem_left hxy⟩ hx ⟨y, C.le_mem_right hxy⟩ hy
      ((restrict_toSubtype_le_top_iff _ _).2 hxy))

theorem causallyOpenFutureOn_iff_toSubtype :
    C.CausallyOpenFutureOn W ↔ ((C.restrict W).toSubtype).CausallyOpenFuture := by
  have key : ∀ (U : Opens M) (hU : U ≤ W) (A : Set M),
      Subtype.val ⁻¹' C.Jplus U A = ((C.restrict W).toSubtype).Jplus (traceOpens W U) (Subtype.val ⁻¹' A) := by
    intro U hU A
    ext x
    constructor
    · rintro ⟨s, hs, hsx⟩
      exact ⟨⟨s, hU (C.le_mem_left hsx)⟩, hs, (restrict_toSubtype_le_iff hU _ _).2 hsx⟩
    · rintro ⟨s, hs, hsx⟩
      exact ⟨s, hs, (restrict_toSubtype_le_iff hU _ _).1 hsx⟩
  constructor
  · intro h U V hVU
    have h1 := (h (imageOpens U) (imageOpens V) (imageOpens_le U) (imageOpens_mono hVU)).preimage
      (continuous_subtype_val (p := (· ∈ W)))
    rw [key _ (imageOpens_le U)] at h1
    have e : ∀ N : Opens W, traceOpens W (imageOpens N) = N := fun N => by
      ext z; exact val_mem_imageOpens
    have e' : (Subtype.val ⁻¹' (imageOpens V : Set M) : Set W) = V := congrArg SetLike.coe (e V)
    rwa [e, e'] at h1
  · intro h U V hU hVU
    have h1 := h (traceOpens W U) (traceOpens W V) (fun _ hz => hVU hz)
    have h2 := W.isOpen.isOpenMap_subtype_val _ h1
    change IsOpen (Subtype.val '' ((C.restrict W).toSubtype).Jplus (traceOpens W U)
      (Subtype.val ⁻¹' (V : Set M))) at h2
    have hsub : C.Jplus U V ⊆ W := fun x hx => by
      obtain ⟨_, _, hx⟩ := hx; exact hU (C.le_mem_right hx)
    rwa [← key U hU, image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hsub] at h2

theorem causallyOpenOn_iff_toSubtype :
    (C.CausallyOpenFutureOn W ∧ C.dual.CausallyOpenFutureOn W) ↔
      ((C.restrict W).toSubtype).CausallyOpen :=
  and_congr causallyOpenFutureOn_iff_toSubtype (causallyOpenFutureOn_iff_toSubtype (C := C.dual))

/-- **The four hypotheses that the ERS theorems ask of one development**: `W` globally hyperbolic and tarentin,
with compact slabs under its Cauchy surface `S`. For a causally arc-connected spacetime `↥W` with push-up and
chronal neighbours they are: `↥W` is globally hyperbolic and `S` is a Cauchy surface of it. -/
theorem isCauchyLocalDevelopment_iff_toSubtype [T2Space M] [SecondCountableTopology M]
    (hC : ((C.restrict W).toSubtype).CausallyArcConnected) (hP : ((C.restrict W).toSubtype).PushUp)
    (hN : ((C.restrict W).toSubtype).ChronalNeighbours) :
    C.IsCauchyLocalDevelopment W S ↔ ((C.restrict W).toSubtype).GloballyHyperbolic ∧
      ((C.restrict W).toSubtype).IsCauchySurface (Subtype.val ⁻¹' S) := by
  refine ⟨fun h => ⟨globallyHyperbolicOn_iff_toSubtype.1 h.gh, isCauchySurfaceOn_iff_toSubtype.1 h.cauchy⟩,
    fun h => ⟨globallyHyperbolicOn_iff_toSubtype.2 h.1, tarentinOn_iff_toSubtype.2 hN.tarentin,
      compactSlabs_iff_toSubtype.2 (compactSlabs_of_isCauchySurface h.1 hC hP hN h.2),
      isCauchySurfaceOn_iff_toSubtype.2 h.2⟩⟩

/-- **A Cauchy surface is closed in its development**: the `hSclosed` of ERS Theorem 4.82. `S` is
`J⁺_W(S) ∩ J⁻_W(S)`, both closed in `W`. -/
theorem IsCauchySurfaceOn.closure_inter_subset [T2Space M] [SecondCountableTopology M]
    (hS : C.IsCauchySurfaceOn W S) (hG : C.GloballyHyperbolicOn W) (hC : C.CausallyArcConnectedOn W)
    (hN : C.ChronalNeighboursOn W) : closure S ∩ W ⊆ S := by
  obtain ⟨h1, h2⟩ := closure_Jplus_Jminus_inter_subset_of_isCauchySurfaceOn hG hC hN hS
  have hsub : S ∩ W ⊆ C.Jplus W S ∩ C.Jminus W S := fun x hx =>
    ⟨⟨x, hx.1, C.le_refl hx.2⟩, ⟨x, hx.1, C.le_refl hx.2⟩⟩
  rintro x ⟨hx, hxW⟩
  have hx' : x ∈ closure (S ∩ W) := by
    rw [mem_closure_iff_nhds] at hx ⊢
    intro N hN
    obtain ⟨y, ⟨hyN, hyW⟩, hyS⟩ := hx _ (Filter.inter_mem hN (W.isOpen.mem_nhds hxW))
    exact ⟨y, hyN, hyS, hyW⟩
  obtain ⟨s, hs, hsx⟩ := h1 ⟨closure_mono (hsub.trans inter_subset_left) hx', hxW⟩
  obtain ⟨t, ht, hxt⟩ := h2 ⟨closure_mono (hsub.trans inter_subset_right) hx', hxW⟩
  have hst : s = t := hS.eq_of_le_of_t1_secondCountable hC hs ht (C.le_trans hsx hxt)
  subst hst
  exact hG.1 hxt hsx ▸ hs

end Dictionary

/-! ### The edge hypotheses of ERS Theorem 4.64, in the case where nothing is to be extended -/

/-- When `W` itself is a common development of `W` and `U₂`, the three edge hypotheses of ERS Theorem 4.64
(`hlocal`, `hstay`, `hstep` of `ers_theorem_4_64`) hold: the restart is `W`. -/
theorem IsCommonDevelopment.edge {S : Set M} {W U₂ : Opens M} {agree : Opens M → Prop}
    (h : C.IsCommonDevelopment S W U₂ agree W) :
    (∃ O, C.IsCommonDevelopment S W U₂ agree O) ∧
    (∀ O, C.IsCommonDevelopment S W U₂ agree O → C.FrontierStaysIn W S O ((W ⊓ U₂ : Opens M) : Set M)) ∧
    ∀ O, C.IsCommonDevelopment S W U₂ agree O → C.SliceRestart W S O ((W ⊓ U₂ : Opens M) : Set M)
      fun _ ↦ ∃ O', C.IsCommonDevelopment S W U₂ agree O' ∧ O < O' := by
  refine ⟨⟨W, h⟩, fun O _ q _ ↦ ⟨fun _ x hx ↦ h.le ?_, fun _ x hx ↦ h.le ?_⟩, fun O hO p hp _ ↦
    ⟨W, h, lt_of_le_of_ne (hO.le.trans inf_le_left) ?_⟩⟩
  · obtain ⟨⟨⟨_, _, hx⟩, _⟩, _⟩ := hx; exact C.le_mem_left hx
  · obtain ⟨⟨⟨_, _, hx⟩, _⟩, _⟩ := hx; exact C.le_mem_right hx
  · rintro rfl
    exact (O.isOpen.frontier_eq ▸ hp.1).2 hp.2.1

end Causality

/-! ## 2. A causality of the space `↥W`, read in `M` -/

namespace LocalCausality

/-- The extension of a causality given on `W` has the relations of `W` back. -/
theorem extend_restrict_toSubtype (L : LocalCausality W) :
    (L.extend.restrict W).toSubtype = L.toSubtype := by
  apply causality_eq_of_toPrecausality
  ext V x y
  · exact LocalCausality.extend_le_iff (imageOpens_le V)
  · exact LocalCausality.extend_lt_iff (imageOpens_le V)

variable (C : Causality W) {S : Set M}

/-- **Reading `C` in `M` loses nothing.** -/
theorem extend_ofOpens_restrict_toSubtype : ((ofOpens C).extend.restrict W).toSubtype = C :=
  (extend_restrict_toSubtype _).trans (ofOpens_toSubtype C)

/-- **When a causality `D` of `M` is `C` on `W`**: exactly when it has the relations of the extension of `C` on the
open subsets of `W`. All the properties of `D` on `W` are then those of `C`. -/
theorem restrict_toSubtype_eq_iff_extend {D : Causality M} : (D.restrict W).toSubtype = C ↔
    ∀ U : Opens M, U ≤ W → ∀ x y, (D.le U x y ↔ (ofOpens C).extend.le U x y) ∧
      (D.lt U x y ↔ (ofOpens C).extend.lt U x y) := by
  rw [← Causality.restrict_toSubtype_eq_iff, extend_ofOpens_restrict_toSubtype]

/-! ### On `W` -/

theorem extend_ofOpens_causallyArcConnectedOn_iff :
    (ofOpens C).extend.CausallyArcConnectedOn W ↔ C.CausallyArcConnected := by
  rw [Causality.causallyArcConnectedOn_iff_toSubtype, extend_ofOpens_restrict_toSubtype]

theorem extend_ofOpens_pushUpOn_iff : (ofOpens C).extend.PushUpOn W ↔ C.PushUp := by
  rw [Causality.pushUpOn_iff_toSubtype, extend_ofOpens_restrict_toSubtype]

theorem extend_ofOpens_tarentinOn_iff : (ofOpens C).extend.TarentinOn W ↔ C.Tarentin := by
  rw [Causality.tarentinOn_iff_toSubtype, extend_ofOpens_restrict_toSubtype]

theorem extend_ofOpens_chronalNeighboursOn_iff :
    (ofOpens C).extend.ChronalNeighboursOn W ↔ C.ChronalNeighbours := by
  rw [Causality.chronalNeighboursOn_iff_toSubtype, extend_ofOpens_restrict_toSubtype]

theorem extend_ofOpens_causallyOpenOn_iff :
    ((ofOpens C).extend.CausallyOpenFutureOn W ∧ (ofOpens C).extend.dual.CausallyOpenFutureOn W) ↔
      C.CausallyOpen := by
  rw [Causality.causallyOpenOn_iff_toSubtype, extend_ofOpens_restrict_toSubtype]

/-- **`W` is globally hyperbolic in the ambient reading exactly when the spacetime is.** -/
theorem extend_ofOpens_globallyHyperbolicOn_iff :
    (ofOpens C).extend.GloballyHyperbolicOn W ↔ C.GloballyHyperbolic := by
  rw [Causality.globallyHyperbolicOn_iff_toSubtype, extend_ofOpens_restrict_toSubtype]

/-- **Cauchy surfaces are the same in the two readings.** -/
theorem extend_ofOpens_isCauchySurfaceOn_iff :
    (ofOpens C).extend.IsCauchySurfaceOn W S ↔ C.IsCauchySurface (Subtype.val ⁻¹' S) := by
  rw [Causality.isCauchySurfaceOn_iff_toSubtype, extend_ofOpens_restrict_toSubtype]

theorem extend_ofOpens_compactSlabs_iff :
    (ofOpens C).extend.CompactSlabs W S ↔ C.CompactSlabs ⊤ (Subtype.val ⁻¹' S) := by
  rw [Causality.compactSlabs_iff_toSubtype, extend_ofOpens_restrict_toSubtype]

theorem extend_ofOpens_isAcausalOn_iff :
    (ofOpens C).extend.IsAcausalOn W S ↔ C.IsAcausal (Subtype.val ⁻¹' S) := by
  rw [Causality.isAcausalOn_iff_toSubtype, extend_ofOpens_restrict_toSubtype]

/-- **A development given as a spacetime `(↥W, C)`, for the ERS theorems.** -/
theorem extend_ofOpens_isCauchyLocalDevelopment_iff [T2Space M] [SecondCountableTopology M]
    (hC : C.CausallyArcConnected) (hP : C.PushUp) (hN : C.ChronalNeighbours) :
    (ofOpens C).extend.IsCauchyLocalDevelopment W S ↔
      C.GloballyHyperbolic ∧ C.IsCauchySurface (Subtype.val ⁻¹' S) := by
  have := Causality.isCauchyLocalDevelopment_iff_toSubtype (C := (ofOpens C).extend) (W := W) (S := S)
  rw [extend_ofOpens_restrict_toSubtype] at this
  exact this hC hP hN

/-! ### On `M` -/

/-- **Absolute minimality on every open set of `M`**, those that meet the complement of `W` included. -/
theorem extend_ofOpens_glues_iff : (∀ V : Opens M, (ofOpens C).extend.AbsolutelyMinimalOn V) ↔
    ∀ V : Opens W, C.AbsolutelyMinimalOn V :=
  (LocalPrecausality.extend_glues_iff _).trans LocalPrecausality.ofOpens_glues_iff

theorem extend_ofOpens_absolutelyMinimalOn_of_causallyArcConnected (hC : C.CausallyArcConnected)
    (V : Opens M) : (ofOpens C).extend.AbsolutelyMinimalOn V :=
  (extend_ofOpens_glues_iff C).2
    (fun _ => (Causality.CausallyArcConnectedOn.mono hC le_top).absolutelyMinimalOn) V

theorem extend_le_cases {L : LocalCausality W} {U : Opens M} {x y : M} (h : L.extend.le U x y) :
    (x = y ∧ x ∈ U) ∨ L.extend.le (U ⊓ W) x y :=
  h.imp_right (extend_le_iff inf_le_right).2

theorem extend_lt_inf {L : LocalCausality W} {U : Opens M} {x y : M} (h : L.extend.lt U x y) :
    L.extend.lt (U ⊓ W) x y :=
  (extend_lt_iff inf_le_right).2 h

theorem extend_ofOpens_causallyArcConnected_iff :
    (ofOpens C).extend.CausallyArcConnected ↔ C.CausallyArcConnected := by
  rw [← extend_ofOpens_causallyArcConnectedOn_iff]
  refine ⟨fun h => Causality.CausallyArcConnectedOn.mono h le_top, fun h =>
    Causality.causallyArcConnectedOn_iff.2 fun U _ p q => ⟨fun hpq => ?_, fun hpq => ?_⟩⟩
  · rcases extend_le_cases hpq with ⟨rfl, hp⟩ | hpq
    · exact ⟨fun _ => p, Causality.causalCurveOn_const hp, rfl, rfl⟩
    · obtain ⟨c, hc, h01⟩ := (h _ inf_le_right p q).1.1 hpq
      exact ⟨c, CurveOn.mono_opens (Precausality.isRelFamily_le _) hc inf_le_left, h01⟩
  · obtain ⟨c, hc, h01⟩ := (h _ inf_le_right p q).2.1 (extend_lt_inf hpq)
    exact ⟨c, CurveOn.mono_opens (Precausality.isRelFamily_lt _) hc inf_le_left, h01⟩

theorem extend_ofOpens_pushUp_iff : (ofOpens C).extend.PushUp ↔ C.PushUp := by
  rw [← extend_ofOpens_pushUpOn_iff, ← Causality.pushUpOn_top]
  refine ⟨fun h => h.mono le_top, fun h U _ x y z => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
  · rcases extend_le_cases h2 with ⟨rfl, -⟩ | h2
    · exact h1
    · exact Precausality.lt_mono _ inf_le_left ((h _ inf_le_right).1 (extend_lt_inf h1) h2)
  · rcases extend_le_cases h1 with ⟨rfl, -⟩ | h1
    · exact h2
    · exact Precausality.lt_mono _ inf_le_left ((h _ inf_le_right).2 h1 (extend_lt_inf h2))

theorem extend_ofOpens_isCausal_iff : (ofOpens C).extend.IsCausal ↔ C.IsCausal := by
  constructor
  · intro h x y hxy hyx
    have key : ∀ a b : W, C.le ⊤ a b → (ofOpens C).extend.le ⊤ a b := fun a b hab =>
      Precausality.le_mono _ le_top ((Causality.restrict_toSubtype_le_top_iff (W := W) a b).1
        (by rwa [extend_ofOpens_restrict_toSubtype]))
    exact Subtype.ext (h (key _ _ hxy) (key _ _ hyx))
  · intro h x y hxy hyx
    rcases extend_le_cases hxy with ⟨rfl, -⟩ | hxy
    · rfl
    rcases extend_le_cases hyx with ⟨rfl, -⟩ | hyx
    · rfl
    rw [top_inf_eq] at hxy hyx
    have hx := Precausality.le_mem_left _ hxy
    have hy := Precausality.le_mem_right _ hxy
    have key := fun a b : W => (Causality.restrict_toSubtype_le_top_iff (C := (ofOpens C).extend) a b)
    rw [extend_ofOpens_restrict_toSubtype] at key
    exact congrArg Subtype.val (h ((key ⟨x, hx⟩ ⟨y, hy⟩).2 hxy) ((key ⟨y, hy⟩ ⟨x, hx⟩).2 hyx))

theorem extend_ofOpens_globallyHyperbolic_iff [T1Space M] :
    (ofOpens C).extend.GloballyHyperbolic ↔ C.GloballyHyperbolic := by
  have hd : ∀ p q : M, (ofOpens C).extend.diamond ⊤ p q =
      (ofOpens C).extend.diamond W p q ∪ ({p} ∩ {q}) := by
    intro p q
    ext z
    rw [mem_union, Causality.mem_diamond, Causality.mem_diamond]
    constructor
    · rintro ⟨h1, h2⟩
      rcases extend_le_cases h1 with ⟨rfl, -⟩ | h1 <;> rcases extend_le_cases h2 with ⟨rfl, -⟩ | h2
      · exact Or.inr ⟨rfl, rfl⟩
      · rw [top_inf_eq] at h2
        exact Or.inl ⟨Precausality.le_refl _ (Precausality.le_mem_left _ h2), h2⟩
      · rw [top_inf_eq] at h1
        exact Or.inl ⟨h1, Precausality.le_refl _ (Precausality.le_mem_right _ h1)⟩
      · rw [top_inf_eq] at h1 h2
        exact Or.inl ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨rfl, h⟩)
      · exact ⟨Precausality.le_mono _ le_top h1, Precausality.le_mono _ le_top h2⟩
      · obtain rfl : z = q := h
        exact ⟨Precausality.le_refl _ trivial, Precausality.le_refl _ trivial⟩
  constructor
  · intro h
    refine (extend_ofOpens_globallyHyperbolicOn_iff C).1 ⟨fun x y hxy hyx => h.1
      (Precausality.le_mono _ le_top hxy) (Precausality.le_mono _ le_top hyx), fun p q => ?_⟩
    rcases ((ofOpens C).extend.diamond W p q).eq_empty_or_nonempty with he | ⟨z, hz⟩
    · rw [he]; exact isCompact_empty
    · have hz := Causality.mem_diamond.1 hz
      have hp := Precausality.le_mem_left _ hz.1
      have : (ofOpens C).extend.diamond ⊤ p q = (ofOpens C).extend.diamond W p q := by
        rw [hd, union_eq_left]
        rintro x ⟨hxp, hxq⟩
        obtain rfl : x = p := hxp
        obtain rfl : x = q := hxq
        exact Causality.mem_diamond.2 ⟨Precausality.le_refl _ hp, Precausality.le_refl _ hp⟩
      rw [← this]; exact h.2 p q
  · intro h
    refine ⟨(extend_ofOpens_isCausal_iff C).2 h.1, fun p q => ?_⟩
    rw [hd]
    exact (((extend_ofOpens_globallyHyperbolicOn_iff C).2 h).2 p q).union
      ((Set.subsingleton_singleton.anti inter_subset_left).isCompact)

theorem extend_ofOpens_dual : (ofOpens C).extend.dual = (ofOpens C.dual).extend := by
  apply causality_eq_of_toPrecausality
  ext U x y
  · change ((y = x ∧ y ∈ U) ∨ ∃ (hy : y ∈ W) (hx : x ∈ W), _) ↔
      ((x = y ∧ x ∈ U) ∨ ∃ (hx : x ∈ W) (hy : y ∈ W), _)
    refine or_congr ⟨?_, ?_⟩ ⟨fun ⟨a, b, h⟩ => ⟨b, a, h⟩, fun ⟨a, b, h⟩ => ⟨b, a, h⟩⟩ <;>
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  · exact ⟨fun ⟨a, b, h⟩ => ⟨b, a, h⟩, fun ⟨a, b, h⟩ => ⟨b, a, h⟩⟩

theorem extend_ofOpens_causallyOpenFuture_iff :
    (ofOpens C).extend.CausallyOpenFuture ↔ C.CausallyOpenFuture := by
  have e := Causality.causallyOpenFutureOn_iff_toSubtype (C := (ofOpens C).extend) (W := W)
  rw [extend_ofOpens_restrict_toSubtype] at e
  rw [← e]
  refine ⟨fun h U V _ hVU => h U V hVU, fun h U V hVU => ?_⟩
  have : (ofOpens C).extend.Jplus U V =
      (V : Set M) ∪ (ofOpens C).extend.Jplus (U ⊓ W) (V ⊓ W : Opens M) := by
    ext x
    constructor
    · rintro ⟨s, hs, hsx⟩
      rcases extend_le_cases hsx with ⟨rfl, -⟩ | hsx
      · exact Or.inl hs
      · exact Or.inr ⟨s, ⟨hs, (Precausality.le_mem_left _ hsx).2⟩, hsx⟩
    · rintro (hx | ⟨s, hs, hsx⟩)
      · exact ⟨x, hx, Precausality.le_refl _ (hVU hx)⟩
      · exact ⟨s, hs.1, Precausality.le_mono _ inf_le_left hsx⟩
  rw [this]
  exact V.isOpen.union (h _ _ inf_le_right (inf_le_inf_right W hVU))

theorem extend_ofOpens_causallyOpen_iff : (ofOpens C).extend.CausallyOpen ↔ C.CausallyOpen := by
  have h := extend_ofOpens_causallyOpenFuture_iff C.dual
  rw [← extend_ofOpens_dual] at h
  exact and_congr (extend_ofOpens_causallyOpenFuture_iff C) h

/-- **The ladder form of chronal neighbours, on `M`, fails for every `W ≠ M`**: the form on `W`,
`ChronalNeighboursOn W`, is the one to ask. -/
theorem extend_ofOpens_chronalNeighbours_iff :
    (ofOpens C).extend.ChronalNeighbours ↔ C.ChronalNeighbours ∧ W = ⊤ := by
  rw [← extend_ofOpens_chronalNeighboursOn_iff]
  constructor
  · refine fun h => ⟨h.chronalNeighboursOn W, top_le_iff.1 fun x _ => ?_⟩
    obtain ⟨p, -, hp⟩ := h.2 ⊤ x trivial
    exact (Precausality.lt_mem_left _ (extend_lt_inf hp)).2
  · rintro ⟨h, hW⟩
    refine Causality.chronalNeighboursOn_top.1 ?_
    exact hW ▸ (h : (ofOpens C).extend.ChronalNeighboursOn W)

/-- **The ladder form of tarentin, on `M`, fails at every non-isolated point outside `W`.** -/
theorem isOpen_singleton_of_extend_tarentin {L : LocalCausality W} (h : L.extend.Tarentin) {x : M}
    (hx : x ∉ W) : IsOpen ({x} : Set M) := by
  obtain ⟨p, -, q, -, hpq⟩ := h x univ Filter.univ_mem
  have h1 := Causality.mem_diamond.1 (interior_subset hpq)
  have hp : p = x := by
    rcases extend_le_cases h1.1 with ⟨h, -⟩ | h
    · exact h
    · exact absurd (Precausality.le_mem_right _ h).2 hx
  have hq : x = q := by
    rcases extend_le_cases h1.2 with ⟨h, -⟩ | h
    · exact h
    · exact absurd (Precausality.le_mem_left _ h).2 hx
  subst hp; subst hq
  have : L.extend.diamond ⊤ p p ⊆ {p} := fun z hz => by
    rcases extend_le_cases (Causality.mem_diamond.1 hz).1 with ⟨h, -⟩ | h
    · exact h.symm
    · exact absurd (Precausality.le_mem_left _ h).2 hx
  rw [isOpen_iff_mem_nhds]
  rintro _ rfl
  exact Filter.mem_of_superset (isOpen_interior.mem_nhds hpq) (interior_subset.trans this)

end LocalCausality

end Causal
