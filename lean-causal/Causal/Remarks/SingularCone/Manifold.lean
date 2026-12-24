import Causal.Remarks.SingularCone.Order

/-!
# The singular flat spacetimes in the layer of cone field causality

Target `T-loc-singular-cone-hull`, part (5). No label of ETT is certified; cited: `defi:causal_Ealpha`, `defi:causal_E0` — `ETT.tex:1336–1347`.

`M` is an `E_{≥0}`-manifold with the smooth structure of `Causal.Remarks.SingularSmooth` (charts `(t, r e^{2πiθ/κ})` and `(τ, r e^{iθ})` at the singular points).

* `causalVec M`: the causal vectors of the regular part, those which a flat chart sends to future causal vectors of `E^{1,2}`. No choice of a chart: two flat charts
  differ by an isometry (`matches_flat`).
* `singularField M`: its closed hull in `T M`, one closed cone field on `M`, not built chart by chart; that it is computed in charts is a theorem (`hull_iff_of_matches`).
* **`hull_isRegular`**: the closed hull of `causalVec M` is regular at every point of `M`. `mem_hull_iff_of_modelChart`: at a singular point, in a chart, it is `|w| ≤ Λ dt`.
* **`hull_le_iff`**: `x ≤_U y` in `M`, for ETT's causality, if and only if a locally Lipschitz curve of `U` with velocity in this hull, or zero, almost everywhere goes from `x` to
  `y`. For every open `U`; no causality, Hausdorff or countability condition on `M`.

## Hypothesis checklist

| | here |
|---|---|
| an `E_{≥0}`-manifold and its causality | ✓ as ruled (DEC-25, DEC-150, DEC-151, DEC-152, DEC-167): `[SingularGXStructure (Flat.isom 2) (Minkowski 2) M]`, `C` with `IsoChartsCoverDEC25` |
| its smooth structure | ⚠ chosen: `smoothStructure hcov AxisChange.refl`, that of `brunswic2021cauchy`. The regular part does not determine it, and `hull_isRegular` depends on it: by hand, it fails on a massive line for `AxisChange.shear` (`Causal.Remarks.SingularCone`, SCOPE) |

## SCOPE (disclosed)

* Only `≤` is globalised. On `E_κ` the timelike cones too give the `≪` of the model (`SingularCone.Time`); at a BTZ point see OQ-217.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Complex
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u

namespace SingularCone

open SingularSmooth MassAModelsInstance

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]

section Charts

variable [ChartedSpace V M]

variable (M) in
/-- **The causal vectors of the regular part of `M`.** -/
def causalVec : Set (TangentBundle 𝓘(ℝ, V) M) :=
  {p | ∃ e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M, p.1 ∈ e.source ∧ tangentMap 𝓘(ℝ, V) 𝓘(ℝ, Minkowski 2) e p ∈ flatClosed}

variable [IsManifold 𝓘(ℝ, V) 1 M]

omit [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] in
theorem isC1Chart_of_mem_atlas {a : OpenPartialHomeomorph M V} (ha : a ∈ atlas V M) : IsC1Chart V V a :=
  ⟨fun x hx ↦ (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ha) x hx).contMDiffAt (a.open_source.mem_nhds hx),
    fun y hy ↦ (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ha) y hy).contMDiffAt (a.open_target.mem_nhds hy)⟩

/-- A flat chart is `C¹` with a `C¹` inverse. -/
theorem isC1Chart_flat (hat : atlas V M = smoothAtlas M AxisChange.refl) {e : OpenPartialHomeomorph M (Minkowski 2)}
    (he : e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M) : IsC1Chart V (Minkowski 2) e := by
  have h1 := isC1Chart_of_mem_atlas (M := M) (a := flatChart e) (hat ▸ Or.inl ⟨e, he, rfl⟩)
  constructor
  · intro x hx
    have h2 := h1.contMDiffAt x (by rwa [flatChart_source])
    have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, Minkowski 2) 1 (planeCoord.symm ∘ flatChart e) x :=
      (planeCoord.symm.contDiff.contMDiff.contMDiffAt).comp x h2
    exact h3.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (planeCoord.symm_apply_apply (e y)).symm)
  · intro m hm
    have hm' : planeCoord m ∈ (flatChart e).target := by
      have := (flatChart e).map_source (x := e.symm m) (by rw [flatChart_source]; exact e.map_target hm)
      rwa [show flatChart e (e.symm m) = planeCoord m from congrArg planeCoord (e.right_inv hm)] at this
    have h2 := h1.contMDiffAt_symm _ hm'
    have h3 : ContMDiffAt 𝓘(ℝ, Minkowski 2) 𝓘(ℝ, V) 1 ((flatChart e).symm ∘ planeCoord) m :=
      h2.comp m (planeCoord.contDiff.contMDiff.contMDiffAt)
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    exact (congrArg e.symm (planeCoord.symm_apply_apply y)).symm

set_option synthInstance.maxHeartbeats 200000 in
omit [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) 1 M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] in
/-- Two maps to `E^{1,2}` which differ by an isometry near `x` read the causal vectors at `x` in the same way. -/
theorem flat_congr {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [ChartedSpace G M] {e e' : M → Minkowski 2} {x : M}
    (he : MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, Minkowski 2) e x) {g : Flat.isom 2} (hg : ∀ᶠ y in 𝓝 x, e' y = g • e y)
    (v : TangentSpace 𝓘(ℝ, G) x) :
    tangentMap 𝓘(ℝ, G) 𝓘(ℝ, Minkowski 2) e' ⟨x, v⟩ ∈ flatClosed ↔ tangentMap 𝓘(ℝ, G) 𝓘(ℝ, Minkowski 2) e ⟨x, v⟩ ∈ flatClosed := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_smul (hasFDerivAt_id (𝕜 := ℝ) (e x)) g
  have h1 : HasMFDerivAt 𝓘(ℝ, G) 𝓘(ℝ, Minkowski 2) e' x (L.comp (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, Minkowski 2) e x)) :=
    (HasMFDerivAt.comp x hL.hasMFDerivAt he.hasMFDerivAt).congr_of_eventuallyEq hg
  change (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, Minkowski 2) e' x v : Minkowski 2) ∈ slopeClosed (EuclideanSpace ℝ (Fin 2)) 1 ↔
    (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, Minkowski 2) e x v : Minkowski 2) ∈ slopeClosed (EuclideanSpace ℝ (Fin 2)) 1
  rw [h1.mfderiv]
  change L (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, Minkowski 2) e x v) ∈ _ ↔ _
  rw [hLv]
  exact (linear_flat_iff g _).1

/-- **Every flat chart reads the causal vectors as those of `E^{1,2}`.** -/
theorem matches_flat (hat : atlas V M = smoothAtlas M AxisChange.refl) {e : OpenPartialHomeomorph M (Minkowski 2)}
    (he : e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M) : Matches e (causalVec M) flatClosed := by
  rintro ⟨x, v⟩ hx
  constructor
  · rintro ⟨e', he', hx', h⟩
    obtain ⟨g, hg⟩ := (isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2) M).1.1.eventually_smul_eq he' he hx' hx
    exact (flat_congr (((isC1Chart_flat hat he').contMDiffAt x hx').mdifferentiableAt one_ne_zero) hg v).2 h
  · exact fun h ↦ ⟨e, he, hx, h⟩

variable {o : Option {κ : ℝ // 0 < κ}} {f : OpenPartialHomeomorph M (MassAModel o)}

/-- **A chart into a model reads the causal vectors as those of the model.** -/
theorem matches_modelChart (hat : atlas V M = smoothAtlas M AxisChange.refl) (ho : o ≠ some twoPi)
    (hf : IsAEChart (Flat.isom 2) (Minkowski 2) f) : Matches (modelChart AxisChange.refl f) (causalVec M) (modelVec o) := by
  rintro ⟨x, v⟩ hx
  have hxf : x ∈ f.source := by rwa [modelChart_source] at hx
  set a := modelChart AxisChange.refl f with ha
  have haA : a ∈ atlas V M := hat ▸ Or.inr ⟨o, f, ho, hf, rfl⟩
  have hsing := mem_sing_iff_modelChart AxisChange.refl ho hf hxf
  by_cases hr : x ∈ Reg (Flat.isom 2) (Minkowski 2) M
  · have hz : (a x).2 ≠ 0 := fun h ↦ hsing.2 h hr
    obtain ⟨e, he, hxe⟩ := mem_support.1 hr
    obtain ⟨c, hc, hxc⟩ := mem_support.1 ((hf.mem_reg_iff hxf).1 hr)
    obtain ⟨g, hg⟩ := hf.regularOn.exists_smul_eq x ⟨hxf, hr⟩ e he c hc hxe hxc
    have hax : (modelCoord o).symm (a x) = f x := (modelCoord o).symm_apply_apply _
    have hcs : a x ∈ (flatRead o c).source := mem_flatRead_source.2 (by rwa [hax])
    -- `c ∘ f` through `a`
    have hcomp : (flatRead o c ∘ a : M → Minkowski 2) = fun y ↦ c (f y) := funext fun y ↦
      congrArg c ((modelCoord o).symm_apply_apply (f y))
    have hd1 := ((isC1Chart_flatRead hc).contMDiffAt _ hcs).mdifferentiableAt one_ne_zero
    have hd2 := ((isC1Chart_of_mem_atlas haA).contMDiffAt x hx).mdifferentiableAt one_ne_zero
    have h1 := flat_congr (((isC1Chart_flat hat he).contMDiffAt x hxe).mdifferentiableAt one_ne_zero) hg v
    rw [← hcomp, tangentMap_comp_at (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) M) hd1 hd2] at h1
    have h2 := mem_modelCone_iff_flat hc (by rwa [hax]) hz
      ((contMDiffAt_iff_contDiffAt.1 ((isC1Chart_flatRead hc).contMDiffAt _ hcs)).differentiableAt one_ne_zero).hasFDerivAt
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) a x v)
    have h3 : tangentMap 𝓘(ℝ, V) 𝓘(ℝ, Minkowski 2) (flatRead o c) (tangentMap 𝓘(ℝ, V) 𝓘(ℝ, V) a ⟨x, v⟩) ∈ flatClosed ↔
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) a x v : V) ∈ modelCone o (a x).2 := by
      refine Iff.trans (iff_of_eq (congrArg (· ∈ slopeClosed (EuclideanSpace ℝ (Fin 2)) 1) ?_)) h2.1.symm
      change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Minkowski 2) (flatRead o c) (a x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) a x v) : Minkowski 2) = _
      rw [mfderiv_eq_fderiv]
      rfl
    rw [matches_flat hat he ⟨x, v⟩ hxe, ← h1, h3]
    exact ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩
  · have hz : (a x).2 = 0 := hsing.1 hr
    exact ⟨fun ⟨e, he, hxe, _⟩ ↦ absurd (mem_support.2 ⟨e, he, hxe⟩) hr, fun h ↦ absurd hz h.1⟩

theorem flatClosed_hull : (ClosedConeField.hull flatClosed).carrier = flatClosed := by
  have : flatClosed = (slopePair (EuclideanSpace ℝ (Fin 2)) 1 1 one_pos le_rfl).causal.carrier := rfl
  rw [this, ClosedConeField.hull_carrier]

variable (M) in
/-- **The closed cone field of `M`**: the closed hull of the causal vectors of its regular part. -/
def singularField : ClosedConeField V M := .hull (causalVec M)

/-- In a flat chart the hull is the cone of `E^{1,2}`. -/
theorem matches_hull_flat (hat : atlas V M = smoothAtlas M AxisChange.refl) {e : OpenPartialHomeomorph M (Minkowski 2)}
    (he : e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M) : Matches e (singularField M).carrier flatClosed := by
  have h := hull_iff_of_matches (isC1Chart_flat hat he) (matches_flat hat he)
  rwa [flatClosed_hull] at h

/-- In a chart into a model the hull is the field of the model. -/
theorem matches_hull_modelChart (hat : atlas V M = smoothAtlas M AxisChange.refl) (ho : o ≠ some twoPi)
    (hf : IsAEChart (Flat.isom 2) (Minkowski 2) f) : Matches (modelChart AxisChange.refl f) (singularField M).carrier (modelField o).carrier := by
  have h := hull_iff_of_matches (isC1Chart_of_mem_atlas (hat ▸ Or.inr ⟨o, f, ho, hf, rfl⟩ : modelChart AxisChange.refl f ∈ atlas V M))
    (matches_modelChart hat ho hf)
  rwa [hull_modelVec] at h

/-- **At a singular point, in a chart into the model `o`, the hull is `|w| ≤ Λ dt`**: `Λ = 2` at a BTZ point, `max(1, 2π/κ)` on a line of angle `κ`. -/
theorem mem_hull_iff_of_modelChart (hat : atlas V M = smoothAtlas M AxisChange.refl) (ho : o ≠ some twoPi)
    (hf : IsAEChart (Flat.isom 2) (Minkowski 2) f) {x : M} (hx : x ∈ f.source) (hs : x ∈ Sing (Flat.isom 2) (Minkowski 2) M)
    (v : TangentSpace 𝓘(ℝ, V) x) : v ∈ coneAt (singularField M).carrier x ↔
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (modelChart AxisChange.refl f) x v : V) ≠ 0 ∧
        ‖(mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (modelChart AxisChange.refl f) x v : V).2‖ ≤
          slopeOf o * (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (modelChart AxisChange.refl f) x v : V).1 := by
  have h := matches_hull_modelChart hat ho hf ⟨x, v⟩ (by rwa [modelChart_source])
  have hz := (mem_sing_iff_modelChart AxisChange.refl ho hf hx).1 hs
  refine h.trans ?_
  change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (modelChart AxisChange.refl f) x v : V) ∈ modelCone o (modelChart AxisChange.refl f x).2 ↔ _
  rw [hz]
  exact mem_modelCone_zero_iff

end Charts

/-! ### The theorems on an `E_{≥0}`-manifold -/

/-- **The closed hull of the causal cones of the regular part of an `E_{≥0}`-manifold is regular at every point**, singular points included. -/
theorem hull_isRegular (hcov : SFALocal.MassACovered M) :
    letI := smoothStructure hcov AxisChange.refl
    haveI := isManifold_infty hcov AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    ∀ x : M, IsRegularCone (coneAt (singularField M).carrier x) := by
  letI := smoothStructure hcov AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  intro x
  by_cases hx : x ∈ Reg (Flat.isom 2) (Minkowski 2) M
  · obtain ⟨e, he, hxe⟩ := mem_support.1 hx
    refine ⟨(ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Minkowski 2) e x), fun v hv ↦ ?_⟩
    exact fst_pos_of_slopeClosed one_pos ((matches_hull_flat rfl he ⟨x, v⟩ hxe).1 hv)
  · obtain ⟨o, f, ho, hf, hxf⟩ := exists_modelChart_of_mem_sing hcov hx
    refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℂ).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (modelChart AxisChange.refl f) x), fun v hv ↦ ?_⟩
    exact fst_pos_of_mem_modelCone ((matches_hull_modelChart rfl ho hf ⟨x, v⟩ (by rwa [modelChart_source])).1 hv)

/-- **The causal order of an `E_{≥0}`-manifold is that of a closed cone field**, regular everywhere: `x ≤_U y` if and only if a locally Lipschitz curve of `U`, with velocity
almost everywhere zero or in the closed hull of the causal cones of the regular part, goes from `x` to `y`. For every open `U`. -/
theorem hull_le_iff {C : Causality M} (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    letI := smoothStructure (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl
    haveI := isManifold_infty (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    ∀ (U : Opens M) (x y : M), ConeLe (singularField M).withZero (U : Set M) x y ↔ C.le U x y := by
  have hcov := SFALocal.massACovered_of_isoChartsCover hC
  letI := smoothStructure hcov AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  have hatl := isAtlasCausality_of_isoChartsCover hC
  -- the comparison on the small open sets
  have hloc : ∀ p : M, ∃ W : Opens M, p ∈ W ∧ ∀ U ≤ W, ∀ x y : M, ConeLe (singularField M).withZero (U : Set M) x y ↔ C.le U x y := by
    intro p
    by_cases hp : p ∈ Reg (Flat.isom 2) (Minkowski 2) M
    · obtain ⟨e, he, hpe⟩ := mem_support.1 hp
      have hC1 := isC1Chart_flat (M := M) rfl he
      have hm := (matches_hull_flat (M := M) rfl he).withZero hC1
      refine ⟨chartSource e, hpe, fun U hU x y ↦ ?_⟩
      have himg : (chartImage e U : Set (Minkowski 2)) = e '' U := coe_chartImage_of_le hU
      have hle : ∀ a b : Minkowski 2, (minkowski 2).le (chartImage e U) a b ↔
          ConeLe (flatClosed ∪ zeroVec (Minkowski 2) (Minkowski 2)) (e '' U) a b := fun a b ↦ by
        rw [← slopePair_one_one_causality 2, ← himg]; rfl
      constructor
      · intro h
        exact (hatl.1 e he U hU x h.mem_left y h.mem_right).1.2 ((hle _ _).2 ((coneLe_iff_of_matches hC1 hm hU h.mem_left h.mem_right).1 h))
      · intro h
        have hx := C.le_mem_left h
        have hy := C.le_mem_right h
        exact (coneLe_iff_of_matches hC1 hm hU hx hy).2 ((hle _ _).1 ((hatl.1 e he U hU x hx y hy).1.1 h))
    · obtain ⟨o, f, ho, hf, hpf⟩ := exists_modelChart_of_mem_sing hcov hp
      set a := modelChart AxisChange.refl f with ha
      have hC1 : IsC1Chart V V a := isC1Chart_of_mem_atlas (M := M) (show a ∈ smoothAtlas M AxisChange.refl from Or.inr ⟨o, f, ho, hf, rfl⟩)
      have hm := (matches_hull_modelChart (M := M) rfl ho hf).withZero hC1
      refine ⟨chartSource f, hpf, fun U hU x y ↦ ?_⟩
      have hU' : (U : Set M) ⊆ a.source := by rw [ha, modelChart_source]; exact hU
      let aU : Opens V := ⟨a '' U, a.isOpen_image_of_subset_source U.isOpen hU'⟩
      have hopens : (modelCoord o).symm.opensCongr aU = chartImage f U := by
        apply SetLike.coe_injective
        rw [coe_opensCongr, coe_chartImage_of_le hU]
        change (modelCoord o).symm '' (a '' U) = f '' U
        rw [image_image]
        exact image_congr fun z _ ↦ (modelCoord o).symm_apply_apply (f z)
      have hle : ∀ z w : M, (massAModelCausality o).le (chartImage f U) (f z) (f w) ↔ ConeLe (modelField o).withZero (a '' U) (a z) (a w) := by
        intro z w
        rw [← hopens]
        refine Iff.trans ?_ (modelField_le_iff (U := aU)).symm
        change _ ↔ (massAModelCausality o).le ((modelCoord o).symm.opensCongr aU) ((modelCoord o).symm (modelCoord o (f z)))
          ((modelCoord o).symm (modelCoord o (f w)))
        rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
      constructor
      · intro h
        exact (hatl.2.1 o f hf U hU x h.mem_left y h.mem_right).1.2 ((hle _ _).2 ((coneLe_iff_of_matches hC1 hm hU' h.mem_left h.mem_right).1 h))
      · intro h
        have hx := C.le_mem_left h
        have hy := C.le_mem_right h
        exact (coneLe_iff_of_matches hC1 hm hU' hx hy).2 ((hle _ _).1 ((hatl.2.1 o f hf U hU x hx y hy).1.1 h))
  intro U x y
  let P : ConePair V M := .ofClosed (singularField M)
  constructor
  · exact le_imp_of_local (r := P.precausality.le) C.isRelFamily_le P.exists_curveOn_le
      fun p ↦ (hloc p).imp fun W hW ↦ ⟨hW.1, fun O hO x y ↦ (hW.2 O hO x y).1⟩
  · exact le_imp_of_local (r' := P.precausality.le) P.precausality.isRelFamily_le
      (fun O x y h ↦ ((SFALocal.causallyArcConnected C.absolutelyMinimal hC O le_top x y).1).1 h)
      fun p ↦ (hloc p).imp fun W hW ↦ ⟨hW.1, fun O hO x y ↦ (hW.2 O hO x y).2⟩

end SingularCone

end Causal
