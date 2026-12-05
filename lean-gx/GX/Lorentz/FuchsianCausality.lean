import GX.Lorentz.FuchsianParticle
import GX.Lorentz.VertexStaticChart
import GX.Lorentz.ParticleStaticCurves

/-!
# BBS § 7.1, the Causality of record of `M(S)` is the static causality of `ℝ × S`: for a hyperbolic cone structure `Σ` on `S` (of record, so its charts land in the upper sheet of `S_n`) with a compatible geodesic metric, every Causality extending the precausality of record of `M(S)` is `Causal.staticCausality S`, hence causal, and globally hyperbolic for a proper `S`; on the unoriented layer the upper clause cannot be dropped

Target `T-bbs-s7-fuchsian-causality` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N45 § 4; DEC-213, DEC-214, DEC-288 (a)–(b), DEC-289). No ledger label of
`colI_v1.tex` is certified here and nothing is marked: this is the identification of the Causality
of record of `M(S)` that DEC-288 (b) reads as « the causality of M(S) is the static causality of
ℝ × S », a step of `bbslem:spacetime_particle_corresponding_singular` (l.2802–2840) under the
readings of record. Refactored by `T-bbs-s7-cone-upper` (DEC-290, N46 § 3): the definition of
record `GX.HypConeStructure` carries the field `upper`, so the identification holds with no added
hypothesis; the forms with `IsUpper` are kept on the unoriented layer (`…_of_isUpper`).
**0 `sorry`**, standard axioms only.

> (b) the time s ∈ ℝ replaces t ∈ (−π/2, π/2) through tan t = sinh s, the metric
> h = −dt² + cos²t μ being cos²t(−ds² + μ), so the causality of M(S) is the static causality of
> ℝ × S (DEC-288)
>
> For `Σ` with a compatible metric, `[Causal.GeodesicSpace S]` and `hA : (fuchsKStructure
> Σ).IsParticleStructure` (§ 3), the claim is `(fuchsKStructure Σ).adsParticleCausality hA =
> Causal.staticCausality S`. (N45 § 4, **[r]**)

## Main declarations

* **Time orientation** (§ 1, in `GX.Lorentz.HypConeSurface`): `GX.UnorientedHypConeStructure.IsUpper`
  — every atlas chart lands in the upper sheet `hypUpper = {x₀ > 0}` of `S_n`; it holds for every
  structure of record (`GX.HypConeStructure.isUpper`, the field `upper`). On that sheet the normal
  `n` is future (`kTime p n = x₀`); on the lower sheet it is past.
* **The local agreement** (§ 2): `…agree_of_regReading` — at a regular point, read by a chart `χ`
  isometric onto the upper sheet and compatible with the atlas, the chart
  `Γ = (id × hypPlaneInv ∘ χ) ≫ fuchsAdSChart` is an `IsIso` of `M(S)` onto `ũAdS₃` (κ side,
  `IsIso.chartIso`) and a `Causal.ChartIso` from `staticCausality S` onto `adsCoverCausality`
  (static side, `chartIso_staticCausality_of_dist` then `chartIso_fuchsAdSChart`).
  `…exists_agree_of_coneReading` — at a cone point, the chart `Φ ≫ lineStaticChart` with
  `Φ = (id × φ) ≫ fuchsLineChart`, the **same** line static chart as the one `Φ` is built from:
  on the κ side `IsIso.chartIso` of `Φ` then `…PushAngle.chartIso_lineStaticChart`; on the static
  side it is the shifted Fuchsian chart `(τ − τ₀, Ψ_θ)` (`lineStaticChart_fuchsLineChart`), a
  `ChartIso` by `dist_le_iff_fuchsMap`, `dist_lt_iff_fuchsMap` and the isometry of `φ`.
  `…exists_agree_nhds_of_isUpper` assembles the three readings of `IsConeMetric` (atlas chart,
  cone chart at a cone point, cone chart at a regular point through a sector chart). These three are
  on the unoriented layer `GX.UnorientedHypConeStructure`.
* **The identification** (§ 2): **`GX.HypConeStructure.eq_staticCausality`** (every Causality of
  record is `Causal.staticCausality S`, by `Causal.Causality.eq_of_agree_on_basis`, both sides
  causally arc-connected), `…adsParticleCausality_fuchsK` (the § 6 Causality), `…isCausal_of_record`,
  `…globallyHyperbolic_of_record` (`[ProperSpace S]`, DEC-289), `…exists_agree_nhds`; no `IsUpper`
  hypothesis (the field of record). On the unoriented layer, with `IsUpper`:
  `GX.UnorientedHypConeStructure.eq_staticCausality_of_isUpper`, `…adsParticleCausality_fuchsK_of_isUpper`,
  `…isCausal_of_record_of_isUpper`, `…globallyHyperbolic_of_record_of_isUpper`.
* **Instances** (§ 3): `GX.HypPlaneCone.isUpper_self`, and
  `GX.HypPlaneCone.fuchsK_selfConeStructure_causality`: `M(HypPlaneCone θ)`, every `θ > 0` (the
  printed one cone point), has § 6 Causality `staticCausality (HypPlaneCone θ)`, causal and
  globally hyperbolic. `GX.hypPlaneUpperStructure` (no cone point, of record, in
  `GX.Lorentz.HypConeSurface`) is upper with a compatible metric.
* **On the unoriented layer the upper clause cannot be dropped** (§ 4): `GX.hypPlaneLowerStructure`,
  `HypPlaneCone (2π)` charted onto the lower sheet by `−hypPlaneOPH`, an unoriented hyperbolic cone
  structure and not one of record, has a compatible geodesic metric and is not upper; the time flip `(s, x) ↦ (−s, x)` is an `IsIso` onto `M(upper plane)` through `−1 ∈ G₋₁`
  (`GX.isIso_timeFlip_lowerUpper`), and
  `GX.adsParticleCausality_ne_staticCausality_lowerPlane`: its § 6 Causality is not
  `staticCausality`.

## Hypothesis checklist

| N45 § 4 / the target | here |
|---|---|
| `Σ` a hyperbolic cone structure, any cone points and angles (DEC-288 (a)) | ✓ any `HypConeStructure S` (of record, DEC-290) |
| « with a compatible metric » | ✓ `[MetricSpace S]`, `A.IsConeMetric` |
| `[Causal.GeodesicSpace S]`, no completeness | ✓ verbatim; completeness is not used by the identification |
| `hA : (fuchsKStructure Σ).IsParticleStructure` | ✓ any `hA` (and, more generally, every Causality `C` with `C.toPrecausality` the precausality of record) |
| the surface's time orientation (DEC-290) | ✓ by the field `upper` of `HypConeStructure` (no added hypothesis); on the unoriented layer `A.IsUpper` is a hypothesis of the `…_of_isUpper` forms, and necessary there (`adsParticleCausality_ne_staticCausality_lowerPlane`) |
| globally hyperbolic under `[ProperSpace S]` | ✓ `globallyHyperbolic_of_record` |
| causal | ✓ `isCausal_of_record` |
| instance `M(HypPlaneCone θ)` | ✓ every `θ > 0` |

## SCOPE (disclosed)

* **The upper clause.** `UnorientedHypConeStructure` admits charts onto either sheet of `S_n`; on
  the lower sheet the normal evolution runs to the past, so `M(S)` there is the time reverse of
  `ℝ × S`. The definition of record `HypConeStructure` excludes this by its field `upper`
  (DEC-290). That the field costs no generality is not proved here (N46 § 2, [r]): the changes of
  charts lie in `G_n`, which preserves each sheet, and the sector charts of the model cone land in
  the upper sheet, so near every cone point every chart is upper; a cone-point-free structure with
  lower charts gives the time reverse (only the inequality is proved here).
* **Not here.** The levels (T-bbs-s7-fuchsian-levels) and the assembly of the label
  (T-bbs-s7-fuchsian-spacetime).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports `GX.Lorentz.FuchsianParticle`,
`GX.Lorentz.VertexStaticChart` and `GX.Lorentz.ParticleStaticCurves` (DEC-33).
-/

noncomputable section

open Set Filter Topology Real NNReal

namespace GX

/-! ## 1. The time orientation of a hyperbolic cone structure

`GX.UnorientedHypConeStructure.IsUpper` and the field `GX.HypConeStructure.upper` are in
`GX.Lorentz.HypConeSurface` (DEC-290); `GX.HypConeStructure.isUpper` reads the field. -/

/-! ## 2. The local agreement -/

namespace UnorientedHypConeStructure

variable {S : Type*} [MetricSpace S] [Causal.GeodesicSpace S] (A : UnorientedHypConeStructure S)

/-- **The local agreement at a regular point.** -/
theorem agree_of_regReading {C : Causal.Causality (ℝ × S)}
    (hC : C.toPrecausality = A.fuchsK.precausality)
    (χ : OpenPartialHomeomorph S HypSn) {W : Set S} (hW : IsOpen W) (hWχ : W ⊆ χ.source)
    (hup : ∀ z ∈ W, χ z ∈ hypUpper)
    (hdist : ∀ a ∈ W, ∀ b ∈ W, dist a b = hypSnDist (χ a) (χ b))
    (hreg : ∀ y ∈ W, y ∉ A.sing)
    (hcomp : ∀ y ∈ W, ∀ e ∈ A.atlas, y ∈ e.source → ∃ g : hypGn, ∀ᶠ z in 𝓝 y, χ z = g • e z)
    (O : TopologicalSpace.Opens (ℝ × S)) (hO : (O : Set (ℝ × S)) ⊆ univ ×ˢ W) (x y : ℝ × S) :
    (C.le O x y ↔ (Causal.staticCausality S).le O x y) ∧
      (C.lt O x y ↔ (Causal.staticCausality S).lt O x y) := by
  set ψ : OpenPartialHomeomorph S (HypPlaneCone (2 * π)) :=
    (χ.restrOpen W hW).trans hypPlaneOPH.symm with hψ
  set P : OpenPartialHomeomorph (ℝ × S) (ℝ × HypPlaneCone (2 * π)) :=
    (OpenPartialHomeomorph.refl ℝ).prod ψ with hP
  set Γ : OpenPartialHomeomorph (ℝ × S) (AdSCover 2) := P.trans fuchsAdSChart with hΓ
  have hψsrc : ∀ z, z ∈ ψ.source ↔ z ∈ W := fun z => by
    simp only [hψ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source,
      OpenPartialHomeomorph.symm_source, mem_inter_iff, mem_preimage]
    refine ⟨fun h => h.1.2, fun h => ⟨⟨hWχ h, h⟩, ?_⟩⟩
    exact hup z h
  have hψapp : ∀ z, ψ z = hypPlaneInv (χ z) := fun z => rfl
  have hPsrc : ∀ q, q ∈ P.source ↔ q.2 ∈ W := fun q => by
    rw [hP, OpenPartialHomeomorph.prod_source]
    simp only [OpenPartialHomeomorph.refl_source, mem_prod, mem_univ, true_and]
    exact hψsrc q.2
  have hΓsrc : ∀ q, q ∈ Γ.source ↔ q.2 ∈ W := fun q => by
    rw [hΓ, OpenPartialHomeomorph.trans_source, fuchsAdSChart_source, preimage_univ, inter_univ]
    exact hPsrc q
  have hadsΓ : ∀ q, q.2 ∈ W → adsCover (Γ q) = normalEvol (q.1, χ q.2) := fun q hq => by
    show adsCover (fuchsAdSChart (q.1, ψ q.2)) = _
    rw [adsCover_fuchsAdSChart, hψapp, hypPlaneEmb_hypPlaneInv (hup _ hq)]
  -- the κ side: `Γ` is an isomorphism onto `ũAdS₃`
  have hiso : A.fuchsK.IsIso adsCoverStructure Γ := by
    refine ⟨fun q hq => ?_, fun q hq hqs E hE hqE e' he' hqe' => ?_⟩
    · have hqW := (hΓsrc q).1 hq
      simp only [adsCoverStructure_sing, mem_empty_iff_false, false_iff]
      rintro ⟨-, h⟩
      exact hreg _ hqW h
    · have hqW := (hΓsrc q).1 hq
      obtain ⟨e, he, rfl⟩ := hE
      change e' ∈ (gxGroupoid (kGroup (-1) 2) (kModel (-1) 2)).maximalAtlas (AdSCover 2) at he'
      rw [maximalAtlas_adsCover] at he'
      obtain ⟨g, hg⟩ := he' _ hqe'
      simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] at hg
      rw [fuchsKChart_source] at hqE
      obtain ⟨g₂, hg₂⟩ := hcomp q.2 hqW e he hqE.2
      refine ⟨g⁻¹ * hypGnToK g₂, ?_⟩
      filter_upwards [(Γ.continuousAt hq).eventually hg, Γ.open_source.mem_nhds hq,
        (continuous_snd.tendsto q).eventually hg₂] with z hz hzs hz2
      have hzW := (hΓsrc z).1 hzs
      have hz' : adsCover (Γ z) = g • e' (Γ z) := hz
      rw [hadsΓ z hzW, hz2, normalEvol_smul] at hz'
      rw [fuchsKChart_apply, mul_smul, hz', inv_smul_smul]
  have hκ : Causal.ChartIso C adsCoverCausality Γ :=
    hiso.chartIso hC (adsCoverStructure.regularCausality_toPrecausality _ _)
  -- the static side
  have hPst : Causal.ChartIso (Causal.staticCausality S)
      (Causal.staticCausality (HypPlaneCone (2 * π))) P := by
    have hd : ∀ a ∈ P.source, ∀ b ∈ P.source, dist a.2 b.2 = dist (P a).2 (P b).2 := by
      intro a ha b hb
      have ha' := (hPsrc a).1 ha
      have hb' := (hPsrc b).1 hb
      show dist a.2 b.2 = dist (ψ a.2) (ψ b.2)
      rw [hψapp, hψapp, dist_hypPlaneInv (hup _ ha') (hup _ hb'), hdist _ ha' _ hb']
      rfl
    refine chartIso_staticCausality_of_dist P (fun a ha b hb => ?_) (fun a ha b hb => ?_)
    · rw [hd a ha b hb]; rfl
    · rw [hd a ha b hb]; rfl
  have hst : Causal.ChartIso (Causal.staticCausality S) adsCoverCausality Γ :=
    E0.chartIso_trans hPst chartIso_fuchsAdSChart
  have hOΓ : O ≤ Causal.chartSource Γ := fun q hq => (hΓsrc q).2 (hO hq).2
  exact Causal.ChartIso.agree hκ hst hOΓ x y

/-- **The local agreement at a cone point.** -/
theorem exists_agree_of_coneReading {C : Causal.Causality (ℝ × S)}
    (hC : C.toPrecausality = A.fuchsK.precausality) {α : ℝ} [Fact (0 < α)]
    (φ : OpenPartialHomeomorph S (HypPlaneCone α))
    (hiso : A.toSingularChartStructure.IsIso (hypConeStructure α) φ) {W : Set S} (hW : IsOpen W)
    (hWφ : W ⊆ φ.source) (hdist : ∀ a ∈ W, ∀ b ∈ W, dist a b = dist (φ a) (φ b)) {p : S}
    (hp : p ∈ W) (hφp : φ p = HypPlaneCone.apex) (s₀ : ℝ) :
    ∃ O : TopologicalSpace.Opens (ℝ × S), (s₀, p) ∈ O ∧ ∀ O' : TopologicalSpace.Opens (ℝ × S),
      O' ≤ O → ∀ x y : ℝ × S, (C.le O' x y ↔ (Causal.staticCausality S).le O' x y) ∧
        (C.lt O' x y ↔ (Causal.staticCausality S).lt O' x y) := by
  obtain ⟨L, _, C₀, hpt, hca, -⟩ := exists_elliptic_coneAngle minkQ_pole_neg (Fact.out : 0 < α)
  obtain ⟨Δ⟩ := C₀.nonempty_devData
  have hpL : Causal.Flat.minkQ ((C₀.pt : HS 2) : Causal.Minkowski 2) < 0 := hpt ▸ minkQ_pole_neg
  obtain ⟨P⟩ := Δ.nonempty_pushAngle hpL
  obtain ⟨ε₀, hε₀, hgood⟩ := P.exists_lineStatic_radius
  obtain ⟨h, hT⟩ := hgood ε₀ le_rfl
  subst hca
  -- the chart `Φ` of the cone line, then the line static chart
  set Φ : OpenPartialHomeomorph (ℝ × S) (Susp (BiSusp L)) :=
    ((OpenPartialHomeomorph.refl ℝ).prod φ).trans (P.fuchsLineChart h hT s₀) with hΦ
  have hΦiso : A.fuchsK.IsIso (Δ.liftedSusp.kSuspStructure (-1)) Φ :=
    (isIso_fuchsKStructure_prod hiso).trans (P.isIso_fuchsLineChart h hT s₀)
  have hWo : IsOpen (univ ×ˢ W : Set (ℝ × S)) := isOpen_univ.prod hW
  set E : OpenPartialHomeomorph (ℝ × S) (ℝ × SphHemiCone C₀.coneAngle) :=
    (Φ.trans (P.lineStaticChart h hT)).restrOpen _ hWo with hE
  have hΦsrc : ∀ q, q ∈ Φ.source ↔ q.2 ∈ φ.source ∧ (q.1, φ q.2) ∈ (P.fuchsLineChart h hT s₀).source :=
    fun q => by
      rw [hΦ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source]
      simp only [OpenPartialHomeomorph.refl_source, mem_inter_iff, mem_prod, mem_univ, true_and,
        mem_preimage, OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply, id_eq]
  have hEsrc : ∀ q, q ∈ E.source ↔ q ∈ Φ.source ∧ q.2 ∈ W := fun q => by
    rw [hE, OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source]
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and]
    refine ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, ?_⟩, h'.2⟩⟩
    obtain ⟨hb, -⟩ := P.lineStaticChart_fuchsLineChart h hT s₀ ((hΦsrc q).1 h'.1).2
    exact hb
  have hEapp : ∀ q ∈ E.source, E q = ((fuchsMap C₀.coneAngle (q.1, φ q.2)).1 + -arctan (sinh s₀),
      (fuchsMap C₀.coneAngle (q.1, φ q.2)).2) := fun q hq => by
    obtain ⟨-, he⟩ := P.lineStaticChart_fuchsLineChart h hT s₀ ((hΦsrc q).1 ((hEsrc q).1 hq).1).2
    exact he
  -- the κ side
  have hTL : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines := fun _ _ =>
    ⟨L, inferInstance, C₀, Δ, OpenPartialHomeomorph.refl _, trivial,
      SingularChartStructure.isIso_refl _, hpL⟩
  have hκ : Causal.ChartIso C (Causal.staticCausality (SphHemiCone C₀.coneAngle)) E :=
    chartIso_restrOpen (E0.chartIso_trans (hΦiso.chartIso hC rfl)
      (P.chartIso_lineStaticChart h hT
        (C' := (Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hTL) rfl)) hWo
  -- the static side
  have hrel : ∀ a ∈ E.source, ∀ b ∈ E.source,
      (dist a.2 b.2 = dist (φ a.2) (φ b.2)) ∧ (E b).1 - (E a).1 =
        (fuchsMap C₀.coneAngle (b.1, φ b.2)).1 - (fuchsMap C₀.coneAngle (a.1, φ a.2)).1 ∧
        dist (E a).2 (E b).2 = dist (fuchsMap C₀.coneAngle (a.1, φ a.2)).2
          (fuchsMap C₀.coneAngle (b.1, φ b.2)).2 := by
    intro a ha b hb
    refine ⟨hdist _ ((hEsrc a).1 ha).2 _ ((hEsrc b).1 hb).2, ?_, ?_⟩
    · rw [hEapp a ha, hEapp b hb]; ring
    · rw [hEapp a ha, hEapp b hb]
  have hst : Causal.ChartIso (Causal.staticCausality S)
      (Causal.staticCausality (SphHemiCone C₀.coneAngle)) E := by
    refine chartIso_staticCausality_of_dist E (fun a ha b hb => ?_) (fun a ha b hb => ?_)
    · obtain ⟨h1, h2, h3⟩ := hrel a ha b hb
      rw [h1, h2, h3]
      exact dist_le_iff_fuchsMap (a.1, φ a.2) (b.1, φ b.2)
    · obtain ⟨h1, h2, h3⟩ := hrel a ha b hb
      rw [h1, h2, h3]
      exact dist_lt_iff_fuchsMap (a.1, φ a.2) (b.1, φ b.2)
  refine ⟨Causal.chartSource E, ?_, fun O' hO' x y => Causal.ChartIso.agree hκ hst hO' x y⟩
  show (s₀, p) ∈ E.source
  refine (hEsrc _).2 ⟨(hΦsrc _).2 ⟨hWφ hp, ?_⟩, hp⟩
  show (s₀, φ p) ∈ (P.fuchsLineChart h hT s₀).source
  rw [hφp]
  exact P.apex_mem_fuchsLineChart_source h hT s₀ hε₀

/-- **Near every point of `M(S)`, the two Causalities agree on every open subset** (an
unoriented structure, upper). -/
theorem exists_agree_nhds_of_isUpper (hM : A.IsConeMetric) (hU : A.IsUpper) {C : Causal.Causality (ℝ × S)}
    (hC : C.toPrecausality = A.fuchsK.precausality) (x : ℝ × S) :
    ∃ O : TopologicalSpace.Opens (ℝ × S), x ∈ O ∧ ∀ O' : TopologicalSpace.Opens (ℝ × S),
      O' ≤ O → ∀ a b : ℝ × S, (C.le O' a b ↔ (Causal.staticCausality S).le O' a b) ∧
        (C.lt O' a b ↔ (Causal.staticCausality S).lt O' a b) := by
  obtain ⟨s₀, w⟩ := x
  obtain ⟨V, hV, hcase⟩ := hM w
  have hwV : w ∈ interior V := mem_interior_iff_mem_nhds.2 hV
  rcases hcase with ⟨e, he, hVe, hd⟩ | ⟨α, hα, φ, hVφ, hiso, hd⟩
  · -- an atlas chart
    refine ⟨⟨univ ×ˢ interior V, isOpen_univ.prod isOpen_interior⟩, ⟨trivial, hwV⟩,
      fun O' hO' a b => A.agree_of_regReading hC e isOpen_interior
        (interior_subset.trans hVe) (fun z hz => hU e he z (hVe (interior_subset hz)))
        (fun a ha b hb => hd a (interior_subset ha) b (interior_subset hb))
        (fun y hy hys => ?_) (fun y hy e₁ he₁ hy₁ => ?_) O' hO' a b⟩
    · have : y ∈ support A.atlas := mem_support.2 ⟨e, he, hVe (interior_subset hy)⟩
      rw [A.support_eq] at this
      exact this hys
    · exact eventually_smul_eq_of_mem_gxGroupoid (A.compatible e₁ he₁ e he) hy₁
        (hVe (interior_subset hy))
  · by_cases hws : w ∈ A.sing
    · -- a cone point
      have hφw : φ w = HypPlaneCone.apex := (hiso.1 w (hVφ (mem_of_mem_nhds hV))).2 hws
      exact A.exists_agree_of_coneReading hC φ hiso isOpen_interior (interior_subset.trans hVφ)
        (fun a ha b hb => hd a (interior_subset ha) b (interior_subset hb)) hwV hφw s₀
    · -- a regular point read in a cone chart: a sector chart of the model cone
      have hαpos : 0 < α := hα.out
      have hwφ : w ∈ φ.source := hVφ (mem_of_mem_nhds hV)
      have hφw : φ w ≠ HypPlaneCone.apex := fun h' => hws ((hiso.1 w hwφ).1 h')
      have hr : 0 < HypPlaneCone.rad (φ w) := lt_of_le_of_ne (HypPlaneCone.rad_nonneg _)
        (fun h0 => hφw (HypPlaneCone.rad_eq_zero.1 h0.symm))
      set δ₁ : ℝ := min (α / 4) (π / 2) with hδ₁
      have hδ₁0 : 0 < δ₁ := lt_min (by positivity) (by positivity)
      set φ₁ : ℝ := angRep α (HypPlaneCone.dirOf (φ w)) with hφ₁
      set c := HypPlaneCone.hypSectorChart α φ₁ δ₁ (min_le_left _ _) (min_le_right _ _) with hc
      have hcmem : c ∈ (hypConeStructure α).atlas :=
        ⟨φ₁, δ₁, min_le_left _ _, min_le_right _ _, rfl⟩
      have hwsec : φ w ∈ HypPlaneCone.sector α φ₁ δ₁ := HypPlaneCone.mem_sector_self hr hδ₁0
      set W : Set S := interior V ∩ (φ.source ∩ φ ⁻¹' HypPlaneCone.sector α φ₁ δ₁) with hW
      have hWo : IsOpen W :=
        isOpen_interior.inter (φ.isOpen_inter_preimage (HypPlaneCone.isOpen_sector _ _))
      have hWw : w ∈ W := ⟨hwV, hwφ, hwsec⟩
      have hWsrc : W ⊆ (φ.trans c).source := fun z hz => by
        rw [OpenPartialHomeomorph.trans_source, hc, HypPlaneCone.hypSectorChart_source]
        exact hz.2
      have happ : ∀ z, (φ.trans c) z = c (φ z) := fun z => rfl
      refine ⟨⟨univ ×ˢ W, isOpen_univ.prod hWo⟩, ⟨trivial, hWw⟩,
        fun O' hO' a b => A.agree_of_regReading hC (φ.trans c) hWo hWsrc
          (fun z _ => ?_) (fun a ha b hb => ?_) (fun y hy hys => ?_)
          (fun y hy e₁ he₁ hy₁ => ?_) O' hO' a b⟩
      · rw [happ, hc, HypPlaneCone.hypSectorChart_apply]
        exact hypPlaneEmb_fst_pos _
      · rw [happ, happ, hd a (interior_subset ha.1) b (interior_subset hb.1), hc,
          HypPlaneCone.hypSnDist_hypSectorChart ha.2.2 hb.2.2]
      · have h1 : φ y ∈ (hypConeStructure α).sing := (hiso.1 y hy.2.1).2 hys
        rw [hypConeStructure_sing, mem_singleton_iff] at h1
        exact HypPlaneCone.apex_notMem_sector φ₁ δ₁ (by have h2 : φ y ∈ HypPlaneCone.sector α φ₁ δ₁ := hy.2.2; rwa [h1] at h2)
      · have hyreg : y ∉ A.sing := fun hys => by
          have h1 : φ y ∈ (hypConeStructure α).sing := (hiso.1 y hy.2.1).2 hys
          rw [hypConeStructure_sing, mem_singleton_iff] at h1
          exact HypPlaneCone.apex_notMem_sector φ₁ δ₁ (by have h2 : φ y ∈ HypPlaneCone.sector α φ₁ δ₁ := hy.2.2; rwa [h1] at h2)
        exact hiso.2 y hy.2.1 hyreg e₁ he₁ hy₁ c hcmem
          (by rw [hc, HypPlaneCone.hypSectorChart_source]; exact hy.2.2)

/-- **The Causality of record of `M(S)` is the static causality of `ℝ × S`**, for an unoriented
hyperbolic cone structure `Σ` on `S` with a compatible metric which is geodesic, and upper: every
Causality extending the precausality of record of `M(S)` is `Causal.staticCausality S`. -/
theorem eq_staticCausality_of_isUpper (hM : A.IsConeMetric) (hU : A.IsUpper)
    {C : Causal.Causality (ℝ × S)} (hC : C.toPrecausality = A.fuchsK.precausality) :
    C = Causal.staticCausality S := by
  refine Causal.Causality.eq_of_agree_on_basis
    {O | ∀ a b, (C.le O a b ↔ (Causal.staticCausality S).le O a b) ∧
      (C.lt O a b ↔ (Causal.staticCausality S).lt O a b)} (fun V x hx => ?_)
    (fun W => ((SingularChartStructure.causallyArcConnected hC).mono le_top).absolutelyMinimalOn)
    (fun W => (Causal.staticCausality.causallyArcConnected.mono le_top).absolutelyMinimalOn)
    (fun O hO a b => hO a b)
  obtain ⟨O, hxO, hO⟩ := A.exists_agree_nhds_of_isUpper hM hU hC x
  exact ⟨V ⊓ O, hO _ inf_le_right, inf_le_left, ⟨hx, hxO⟩⟩

/-- **The § 6 Causality of `M(S)` is `staticCausality S`** (unoriented, upper). -/
theorem adsParticleCausality_fuchsK_of_isUpper (hM : A.IsConeMetric) (hU : A.IsUpper)
    (hA : A.fuchsK.IsParticleStructure) :
    A.fuchsK.adsParticleCausality hA = Causal.staticCausality S :=
  A.eq_staticCausality_of_isUpper hM hU (A.fuchsK.adsParticleCausality_toPrecausality hA)

/-- **Every Causality of record of `M(S)` is causal** (unoriented, upper). -/
theorem isCausal_of_record_of_isUpper (hM : A.IsConeMetric) (hU : A.IsUpper)
    {C : Causal.Causality (ℝ × S)} (hC : C.toPrecausality = A.fuchsK.precausality) :
    C.IsCausal := by
  rw [A.eq_staticCausality_of_isUpper hM hU hC]
  exact Causal.staticCausality.isCausal

/-- **Every Causality of record of `M(S)` is globally hyperbolic** for a proper `S` (unoriented,
upper; DEC-289). -/
theorem globallyHyperbolic_of_record_of_isUpper [ProperSpace S] (hM : A.IsConeMetric)
    (hU : A.IsUpper) {C : Causal.Causality (ℝ × S)}
    (hC : C.toPrecausality = A.fuchsK.precausality) : C.GloballyHyperbolic := by
  rw [A.eq_staticCausality_of_isUpper hM hU hC]
  exact Causal.staticCausality.globallyHyperbolic

end UnorientedHypConeStructure

namespace HypConeStructure

variable {S : Type*} [MetricSpace S] [Causal.GeodesicSpace S] (A : HypConeStructure S)

/-- **Near every point of `M(S)`, the two Causalities agree on every open subset.** -/
theorem exists_agree_nhds (hM : A.IsConeMetric) {C : Causal.Causality (ℝ × S)}
    (hC : C.toPrecausality = A.fuchsK.precausality) (x : ℝ × S) :
    ∃ O : TopologicalSpace.Opens (ℝ × S), x ∈ O ∧ ∀ O' : TopologicalSpace.Opens (ℝ × S),
      O' ≤ O → ∀ a b : ℝ × S, (C.le O' a b ↔ (Causal.staticCausality S).le O' a b) ∧
        (C.lt O' a b ↔ (Causal.staticCausality S).lt O' a b) :=
  A.toUnorientedHypConeStructure.exists_agree_nhds_of_isUpper hM A.isUpper hC x

/-- **The Causality of record of `M(S)` is the static causality of `ℝ × S`**: for a hyperbolic
cone structure `Σ` on `S` (of record, so upper) with a compatible metric which is geodesic, every
Causality extending the precausality of record of `M(S)` is `Causal.staticCausality S`. -/
theorem eq_staticCausality (hM : A.IsConeMetric) {C : Causal.Causality (ℝ × S)}
    (hC : C.toPrecausality = A.fuchsK.precausality) : C = Causal.staticCausality S :=
  A.toUnorientedHypConeStructure.eq_staticCausality_of_isUpper hM A.isUpper hC

/-- **The § 6 Causality of `M(S)` is `staticCausality S`.** -/
theorem adsParticleCausality_fuchsK (hM : A.IsConeMetric) (hA : A.fuchsK.IsParticleStructure) :
    A.fuchsK.adsParticleCausality hA = Causal.staticCausality S :=
  A.toUnorientedHypConeStructure.adsParticleCausality_fuchsK_of_isUpper hM A.isUpper hA

/-- **Every Causality of record of `M(S)` is causal.** -/
theorem isCausal_of_record (hM : A.IsConeMetric) {C : Causal.Causality (ℝ × S)}
    (hC : C.toPrecausality = A.fuchsK.precausality) : C.IsCausal :=
  A.toUnorientedHypConeStructure.isCausal_of_record_of_isUpper hM A.isUpper hC

/-- **Every Causality of record of `M(S)` is globally hyperbolic** for a proper `S` (DEC-289:
« complete » read as `[CompleteSpace S] [Causal.GeodesicSpace S]`, with `[ProperSpace S]` where
lean-causal's global hyperbolicity is used; `ProperSpace` implies `CompleteSpace`). -/
theorem globallyHyperbolic_of_record [ProperSpace S] (hM : A.IsConeMetric)
    {C : Causal.Causality (ℝ × S)} (hC : C.toPrecausality = A.fuchsK.precausality) :
    C.GloballyHyperbolic :=
  A.toUnorientedHypConeStructure.globallyHyperbolic_of_record_of_isUpper hM A.isUpper hC

end HypConeStructure

/-! ## 3. Instances -/

namespace HypPlaneCone

variable (θ : ℝ) [Fact (0 < θ)]

/-- **The model cone is upper**: its sector charts land in the upper sheet (the field of record). -/
theorem isUpper_self : (selfConeStructure θ).IsUpper := (selfConeStructure θ).isUpper

/-- **Instance: `M(HypPlaneCone θ)`, every `θ > 0`**, the printed one cone point: its § 6
Causality is `staticCausality (HypPlaneCone θ)`, causal and globally hyperbolic. -/
theorem fuchsK_selfConeStructure_causality (hA : (selfConeStructure θ).fuchsK.IsParticleStructure) :
    (selfConeStructure θ).fuchsK.adsParticleCausality hA =
        Causal.staticCausality (HypPlaneCone θ) ∧
      ((selfConeStructure θ).fuchsK.adsParticleCausality hA).IsCausal ∧
      ((selfConeStructure θ).fuchsK.adsParticleCausality hA).GloballyHyperbolic := by
  have hC := (selfConeStructure θ).fuchsK.adsParticleCausality_toPrecausality hA
  exact ⟨(selfConeStructure θ).adsParticleCausality_fuchsK (isConeMetric_self θ) hA,
    (selfConeStructure θ).isCausal_of_record (isConeMetric_self θ) hC,
    (selfConeStructure θ).globallyHyperbolic_of_record (isConeMetric_self θ) hC⟩

end HypPlaneCone

/-! ## 4. The upper clause cannot be dropped (on the unoriented layer) -/

/-- The antipodal map is an isometry of `S_n`. -/
theorem hypSnDist_hypSnNeg (x y : HypSn) : hypSnDist (hypSnNeg x) (hypSnNeg y) = hypSnDist x y := by
  show arcosh (kPolar (-1) (-(x : KAmb 2)) (-(y : KAmb 2))) = arcosh (kPolar (-1) (x : KAmb 2) y)
  rw [kPolar_neg_right, kPolar_comm, kPolar_neg_right, neg_neg, kPolar_comm]

/-- **The lower plane**: `HypPlaneCone (2π)` with no cone point, the one chart `−hypPlaneOPH`
onto the lower sheet; an unoriented hyperbolic cone structure, **not a structure of record** (its
chart lands in the lower sheet, `hypPlaneLowerStructure_not_isUpper`). -/
def hypPlaneLowerStructure : UnorientedHypConeStructure (HypPlaneCone (2 * π)) where
  sing := ∅
  atlas := {hypPlaneOPH.trans hypSnNeg.toOpenPartialHomeomorph}
  compatible e he e' he' := by
    rw [mem_singleton_iff] at he he'
    subst he he'
    exact symm_trans_mem_gxGroupoid fun _ _ =>
      ⟨1, Eventually.of_forall fun z => (one_smul hypGn _).symm⟩
  support_eq := by simp [support, hypPlaneOPH]
  cone _ h := absurd h (notMem_empty _)

/-- Instance of `IsUpper` with no cone point (the field of record). -/
theorem hypPlaneUpperStructure_isUpper : hypPlaneUpperStructure.IsUpper :=
  hypPlaneUpperStructure.isUpper

/-- The metric of `HypPlaneCone (2π)` is compatible with the upper plane. -/
theorem hypPlaneUpperStructure_isConeMetric : hypPlaneUpperStructure.IsConeMetric := fun _ =>
  ⟨univ, univ_mem, Or.inl ⟨hypPlaneOPH, mem_singleton _, subset_univ _,
    fun a _ b _ => (hypSnDist_hypPlaneEmb a b).symm⟩⟩

/-- The metric of `HypPlaneCone (2π)` is compatible with the lower plane. -/
theorem hypPlaneLowerStructure_isConeMetric : hypPlaneLowerStructure.IsConeMetric := fun _ =>
  ⟨univ, univ_mem, Or.inl ⟨_, mem_singleton _, fun z _ => by simp [hypPlaneOPH],
    fun a _ b _ => by
    show dist a b = hypSnDist (hypSnNeg (hypPlaneEmb a)) (hypSnNeg (hypPlaneEmb b))
    rw [hypSnDist_hypSnNeg, hypSnDist_hypPlaneEmb]⟩⟩

/-- The lower plane is not upper. -/
theorem hypPlaneLowerStructure_not_isUpper : ¬ hypPlaneLowerStructure.IsUpper := by
  intro h
  have h1 := h _ (mem_singleton _) HypPlaneCone.apex (by simp [hypPlaneOPH])
  have h2 : (0 : ℝ) < -(hypPlaneEmb HypPlaneCone.apex : KAmb 2).1 := h1
  linarith [hypPlaneEmb_fst_pos HypPlaneCone.apex]

/-- The time flip `(s, x) ↦ (−s, x)` reads `M(lower plane)` in `M(upper plane)`, through `−1 ∈ G₋₁`:
`F(−s, x) = −F(s, −x)`. -/
theorem isIso_timeFlip_lowerUpper :
    hypPlaneLowerStructure.fuchsK.IsIso hypPlaneUpperStructure.fuchsK
      ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl (HypPlaneCone (2 * π)))).toOpenPartialHomeomorph := by
  refine ⟨fun x _ => ?_, fun x _ _ E hE _ E' hE' _ => ?_⟩
  · show _ ∈ univ ×ˢ (∅ : Set (HypPlaneCone (2 * π))) ↔ _ ∈ univ ×ˢ (∅ : Set (HypPlaneCone (2 * π)))
    simp
  · obtain ⟨e, he, rfl⟩ := hE
    obtain ⟨e', he', rfl⟩ := hE'
    rw [show e = hypPlaneOPH.trans hypSnNeg.toOpenPartialHomeomorph from he] 
    rw [show e' = hypPlaneOPH from he']
    refine ⟨kNegOne even_two, Eventually.of_forall fun z => ?_⟩
    apply Subtype.ext
    show normalEvolPt (-z.1) (hypPlaneEmb z.2 : KAmb 2) =
      -(normalEvolPt z.1 (-(hypPlaneEmb z.2 : KAmb 2)))
    simp only [normalEvolPt, cosh_neg, sinh_neg, neg_smul, smul_add, smul_neg, neg_add, neg_neg]

/-- **Without the upper clause the identification fails**: the lower plane carries a compatible
geodesic metric, but the § 6 Causality of `M(lower plane)` is not `staticCausality`: the time `s`
runs to the past (`kTime` of the normal `n` at a point of the lower sheet is `x₀ < 0`). -/
theorem adsParticleCausality_ne_staticCausality_lowerPlane :
    hypPlaneLowerStructure.IsConeMetric ∧ ¬ hypPlaneLowerStructure.IsUpper ∧
      ∀ hA : hypPlaneLowerStructure.fuchsK.IsParticleStructure,
        hypPlaneLowerStructure.fuchsK.adsParticleCausality hA ≠
          Causal.staticCausality (HypPlaneCone (2 * π)) := by
  refine ⟨hypPlaneLowerStructure_isConeMetric, hypPlaneLowerStructure_not_isUpper, fun hA heq => ?_⟩
  have hB := hypPlaneUpperStructure.fuchsK_isParticleStructure
  have hUp := hypPlaneUpperStructure.adsParticleCausality_fuchsK
    hypPlaneUpperStructure_isConeMetric hB
  have hν := isIso_timeFlip_lowerUpper.chartIso
    (C := hypPlaneLowerStructure.fuchsK.adsParticleCausality hA)
    (D := hypPlaneUpperStructure.fuchsK.adsParticleCausality hB) rfl rfl
  rw [heq, hUp] at hν
  set a : HypPlaneCone (2 * π) := HypPlaneCone.apex
  have h := ((hν ⊤ (fun z _ => mem_univ z) ((0 : ℝ), a) trivial ((1 : ℝ), a) trivial).1).1
    ((Causal.staticCausality.le_top_iff).2 (by simp))
  have h' := ((Causal.staticCausality.le_iff).1 h).dist_le
  simp at h'
  linarith

end GX
