import Causal.CBG.ShortGeometry
import Causal.LemmaK

/-!
# A geometry whose second relation is forgotten is still a geometry

Layer 1: no model. No paper label is certified. The theorem of the maximal Cauchy extension (`Causal.CBG.cbg`) is proved over
`Causal.CBG.Geometry`, whose conditions on the causalities speak of `≤` only. This module shows that this is a gain: in every geometry one
may replace `≪` by the empty relation. What is obtained is a geometry, to which `cbg` applies, and it does not come from a
`KGeometry`, that is, it does not satisfy the conditions asked before 2027-01-01.

## What is proved

* `Causality.forgetLt`: the causality with the same `≤` and with `≪` empty. Global hyperbolicity, Cauchy surfaces, the tarentin property,
  causal convexity and the openness of the futures are the same for both (`forgetLt_globallyHyperbolic`, …);
  `CausallyArcConnected.forgetLt`; `IsEMorphismOn.forgetLt`.
* **`CBG.Geometry.forgetLt`**: the geometry with the same structures and morphisms, and these causalities.
  `ShortGeometry.ofGeometry 𝔊.forgetLt` satisfies the short list, and is rigid with the restart property.
* **`CBG.Geometry.not_exists_kGeometry_forgetLt`**: as soon as there is one globally hyperbolic spacetime, it is not a `KGeometry`.
* `lightlikeLine_forgetLt`: the light-like line is the time-like line with `≪` forgotten. `lightlikeLine_marginSide`: it satisfies what
  the proof uses.

Flat spacetimes with `≪` forgotten, with a maximal Cauchy extension of Minkowski space: `Causal.Model.EventsGeometry`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace

universe u v

/-! ## 1. Forgetting `≪` in a causality -/

namespace Causality

variable {M : Type u} [TopologicalSpace M]

/-- **The causality with the same `≤`, and with `≪` empty.** -/
def forgetLt (C : Causality M) : Causality M where
  le := C.le
  lt _ _ _ := False
  le_mem_left := C.le_mem_left
  le_mem_right := C.le_mem_right
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl := C.le_refl
  le_trans := C.le_trans
  lt_trans h _ := h.elim
  le_mono := C.le_mono
  lt_mono _ _ _ h := h.elim
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := isOpen_empty
  isOpen_lt_left _ _ := isOpen_empty
  glues W S hS V hV x y := ⟨(C.glues W S hS V hV x y).1, fun h => h.elim⟩

variable {C : Causality M} {U V : Opens M} {S : Set M} {x y : M}

@[simp] theorem forgetLt_le : C.forgetLt.le U x y ↔ C.le U x y := Iff.rfl

@[simp] theorem not_forgetLt_lt : ¬ C.forgetLt.lt U x y := id

@[simp] theorem forgetLt_Iplus : C.forgetLt.Iplus U S = ∅ := eq_empty_of_forall_notMem fun _ ⟨_, _, h⟩ => h

@[simp] theorem forgetLt_Iminus : C.forgetLt.Iminus U S = ∅ := eq_empty_of_forall_notMem fun _ ⟨_, _, h⟩ => h

theorem forgetLt_globallyHyperbolic : C.forgetLt.GloballyHyperbolic ↔ C.GloballyHyperbolic := Iff.rfl

theorem forgetLt_globallyHyperbolicOn : C.forgetLt.GloballyHyperbolicOn U ↔ C.GloballyHyperbolicOn U := Iff.rfl

theorem forgetLt_tarentin : C.forgetLt.Tarentin ↔ C.Tarentin := Iff.rfl

theorem forgetLt_futureOpen : C.forgetLt.FutureOpen ↔ C.FutureOpen := Iff.rfl

theorem forgetLt_pastOpen : C.forgetLt.PastOpen ↔ C.PastOpen := Iff.rfl

theorem forgetLt_causalCurveIn {I : Set ℝ} {c : ℝ → M} : C.forgetLt.CausalCurveIn U I c ↔ C.CausalCurveIn U I c :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- The inextensible causal curves are the same. -/
theorem forgetLt_inextensible {I : Set ℝ} {c : ℝ → M} : C.forgetLt.Inextensible U I c ↔ C.Inextensible U I c :=
  and_congr forgetLt_causalCurveIn (not_congr
    ⟨fun ⟨I', c', h1, h2, h3⟩ => ⟨I', c', forgetLt_causalCurveIn.1 h1, h2, h3⟩,
      fun ⟨I', c', h1, h2, h3⟩ => ⟨I', c', forgetLt_causalCurveIn.2 h1, h2, h3⟩⟩)

/-- The Cauchy surfaces are the same. -/
theorem forgetLt_isCauchySurfaceOn : C.forgetLt.IsCauchySurfaceOn U S ↔ C.IsCauchySurfaceOn U S :=
  forall₂_congr fun _ _ => imp_congr forgetLt_inextensible Iff.rfl

theorem forgetLt_isCauchySurface : C.forgetLt.IsCauchySurface S ↔ C.IsCauchySurface S := forgetLt_isCauchySurfaceOn

theorem forgetLt_causallyConvexIn {A : Set M} : C.forgetLt.CausallyConvexIn A U ↔ C.CausallyConvexIn A U := Iff.rfl

/-- There is no chronal curve when `≪` is empty. -/
theorem not_chronalCurveOn_forgetLt {c : ℝ → M} : ¬ C.forgetLt.ChronalCurveOn U c 0 1 := fun hc =>
  hc.rel_of_lt C.forgetLt.isRelFamily_lt (s := 0) (s' := 1) le_rfl zero_lt_one le_rfl

/-- **Causal arc-connectedness does not depend on `≪`**: its clause on `≪` is empty here. -/
theorem CausallyArcConnected.forgetLt (hC : C.CausallyArcConnected) : C.forgetLt.CausallyArcConnected := fun U hU p q =>
  ⟨(hC U hU p q).1, fun h => h.elim, fun ⟨_, hc, _⟩ => not_chronalCurveOn_forgetLt hc⟩

end Causality

/-- An abstract morphism stays one when `≪` is forgotten. -/
theorem IsEMorphismOn.forgetLt {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {C : Causality M}
    {D : Causality N} {W : Opens M} {f : M → N} (h : IsEMorphismOn C D W f) : IsEMorphismOn C.forgetLt D.forgetLt W f where
  continuousOn := h.continuousOn
  isOpen_image := h.isOpen_image
  map_le := h.map_le
  map_lt _ _ _ _ _ _ h := h.elim
  locally x hx :=
    let ⟨V, hVW, hxV, hinj, hV⟩ := h.locally x hx
    ⟨V, hVW, hxV, hinj, fun V' hV' U hU y hy z hz => ⟨(hV V' hV' U hU y hy z hz).1, Iff.rfl⟩⟩

/-! ## 2. Forgetting `≪` in a geometry -/

namespace CBG

/-- The same structures and the same morphisms, `≪` being empty in each causality. -/
def PreGeometry.forgetLt (𝔓 : PreGeometry.{u}) : PreGeometry.{u} where
  Str := 𝔓.Str
  causality s := (𝔓.causality s).forgetLt
  IsMor := 𝔓.IsMor

namespace Geometry

/-- **A geometry whose second relation is forgotten is a geometry**, with the same structures and the same morphisms. So `cbg` applies to
it. -/
def forgetLt (𝔊 : Geometry.{u}) : Geometry.{u} where
  toPreGeometry := 𝔊.toPreGeometry.forgetLt
  isMor_mono := 𝔊.isMor_mono
  isMor_of_locally := 𝔊.isMor_of_locally
  isMor_id := 𝔊.isMor_id
  isMor_comp := 𝔊.isMor_comp
  isMor_congr := 𝔊.isMor_congr
  isEMorphismOn_of_isMor h := (𝔊.isEMorphismOn_of_isMor h).forgetLt
  absolutelyMinimalOn s W := (𝔊.causality s).forgetLt.absolutelyMinimalOn W
  isMor_inv := 𝔊.isMor_inv
  restrict := 𝔊.restrict
  isMor_corestrict_iff := 𝔊.isMor_corestrict_iff
  transport := 𝔊.transport
  isMor_transport := 𝔊.isMor_transport
  glue := 𝔊.glue
  rigid := 𝔊.rigid
  causallyArcConnected s hG := (𝔊.causallyArcConnected s hG).forgetLt
  tarentin := 𝔊.tarentin
  futureOpen := 𝔊.futureOpen
  pastOpen := 𝔊.pastOpen
  secondCountable_of_cauchy s hG S hS := 𝔊.secondCountable_of_cauchy s hG S (Causality.forgetLt_isCauchySurface.1 hS)
  restart_future s t U ψ S h hinj hG hG' hGU hGV hSU hS hSU' hS' hSV p q hp h310 hq := by
    obtain ⟨U', ψ', h1, h2, h3, h4, h5⟩ := 𝔊.restart_future s t U ψ S h hinj hG hG' hGU hGV hSU
      (Causality.forgetLt_isCauchySurface.1 hS) (Causality.forgetLt_isCauchySurfaceOn.1 hSU') (Causality.forgetLt_isCauchySurface.1 hS')
      (Causality.forgetLt_isCauchySurfaceOn.1 hSV) p q hp h310 hq
    exact ⟨U', ψ', h1, h2, h3, h4, Causality.forgetLt_isCauchySurfaceOn.2 h5⟩
  restart_past s t U ψ S h hinj hG hG' hGU hGV hSU hS hSU' hS' hSV p q hp h310 hq := by
    obtain ⟨U', ψ', h1, h2, h3, h4, h5⟩ := 𝔊.restart_past s t U ψ S h hinj hG hG' hGU hGV hSU
      (Causality.forgetLt_isCauchySurface.1 hS) (Causality.forgetLt_isCauchySurfaceOn.1 hSU') (Causality.forgetLt_isCauchySurface.1 hS')
      (Causality.forgetLt_isCauchySurfaceOn.1 hSV) p q hp h310 hq
    exact ⟨U', ψ', h1, h2, h3, h4, Causality.forgetLt_isCauchySurfaceOn.2 h5⟩

variable (𝔊 : Geometry.{u}) {M : Type u} [TopologicalSpace M]

@[simp] theorem forgetLt_toPreGeometry : 𝔊.forgetLt.toPreGeometry = 𝔊.toPreGeometry.forgetLt := rfl

theorem not_lt_forgetLt (s : 𝔊.forgetLt.Str M) (U : Opens M) (x y : M) : ¬ (𝔊.forgetLt.causality s).lt U x y := id

/-- **The gain is real**: a geometry which has a globally hyperbolic spacetime is not a `KGeometry` any more when `≪` is forgotten, since
a point is not a limit of points of the empty set `I⁺(x)`. -/
theorem not_exists_kGeometry_forgetLt [T2Space M] [ConnectedSpace M] [SecondCountableTopology M] (s : 𝔊.Str M)
    (hG : (𝔊.causality s).GloballyHyperbolic) : ¬ ∃ 𝔎 : KGeometry.{u}, 𝔎.toGeometry = 𝔊.forgetLt := by
  rw [KGeometry.exists_kGeometry_iff]
  intro h
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have hx : x ∈ closure ((𝔊.causality s).forgetLt.Iplus ⊤ {x}) := (h (M := M) s hG).2.1 x
  rw [Causality.forgetLt_Iplus, closure_empty] at hx
  exact hx

end Geometry

/-! ## 3. The light-like line -/

/-- The light-like line is the time-like line with `≪` forgotten. -/
theorem lightlikeLine_forgetLt : timelikeLine.forgetLt = lightlikeLine := rfl

/-- **Witness**: the light-like line, whose `≪` is empty, satisfies what the proof of the maximal Cauchy extension uses of each side of a
Cauchy surface. -/
theorem lightlikeLine_marginSide : MarginSide lightlikeLine {0} ∧ MarginSide lightlikeLine.dual {0} :=
  have hO := timelikeLine_causallyOpen
  ⟨.of_globallyHyperbolic (C := timelikeLine.forgetLt) timelikeLine_globallyHyperbolic timelikeLine_chronalNeighbours.tarentin
      timelikeLine_causallyArcConnected.forgetLt hO.futureOpen hO.pastOpen (Causality.forgetLt_isCauchySurface.2 timelikeLine_isCauchySurface_zero),
    .dual_of_globallyHyperbolic (C := timelikeLine.forgetLt) timelikeLine_globallyHyperbolic timelikeLine_chronalNeighbours.tarentin
      timelikeLine_causallyArcConnected.forgetLt hO.futureOpen hO.pastOpen (Causality.forgetLt_isCauchySurface.2 timelikeLine_isCauchySurface_zero)⟩

end CBG

end Causal
