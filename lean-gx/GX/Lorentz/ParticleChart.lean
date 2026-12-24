import GX.BBS.SurgeryKey
import GX.Lorentz.CylindricalCaps

/-!
# BBS § 7.2, research: the model `𝒫_θ` of a particle is a static chart, and a point of a particle of cone angle `θ` has a chart into `𝒫_θ` that is an isometry of record and a static chart

Target `T-bbs-s7-particle-chart` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N69 § 3; DEC-335); `l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`. A step towards `bbscor:hs_sphere_lemma_surgery_key_spacetime` (l.3042–3050); no label is marked. 0 `sorry`, standard axioms only.

> the identity of `𝒫_θ` is a static chart; at a point of a particle of angle `θ`, `M` has a chart in
> `𝒫_θ` that is an isometry of record and a static chart (N69 § 3)

`𝒫_θ = ℝ × H_θ` is `GX.SurgeryKey.particleStructure θ`, every `θ > 0`; its line is `ℝ × {apex}`, `σ` (`GX.SphHemiCone.rad`) the distance to it, `d` the distance of `H_θ`.

## Main declarations

* **The model.** `isStaticChart_particle`: the identity of `𝒫_θ` is a static chart (`GX.SlicePush.IsStaticChart`) about the line.
  `eq_staticCausality_iff`: `Causal.staticCausality H_θ` is the one Causality of record of `𝒫_θ`; `future_particle`: so `I⁺(z) = {w | d(z, w) < t(w) − t(z)}`, and `I^±(t₀, apex) = {±(t − t₀) > σ}`.
  `isCurve_particleGraph`: every Lipschitz graph over the time is a curve of record, causal for `c ≤ 1`, time-like for `c < 1`, through the line or not.
* **Any isometry of record `g` of an open part of `M` onto an open part of `𝒫_θ`** (`A.IsIso (particleStructure θ) g`), `A` any singular structure at κ = −1:
  - `isStaticChart_of_isIso`: `g` is a static chart about the line; in particular a `Causal.ChartIso` onto the static causality for every Causality of record;
  - `exists_isGraphAt_of_isIso`: a space-like surface of record is a strict graph in `g` at each of its points of the source, the singular ones included; `isCurve_symm_graph_of_isIso`: the clause on Lipschitz curves;
  - `rel_iff_of_isIso`, `future_iff_of_isIso`, `exists_future_iff_of_isIso`: the relations and the futures of record over a static diamond about a point of the line;
  - `coneAngle_eq_of_isIso`: `θ` is the cone angle of every singular point of the source, for every vertex reading;
  - `isEmbeddingOn_of_isIso`, `isEmbeddingOn_comp_isIso`: on subsets, « isometric » of DEC-335 (a), also for `g.symm` after an embedding.
* **Existence.** `exists_isIso_particle`: at `x` with a vertex reading over a time-like point, of cone angle `θ`, such a `g` with `g x = (t₀, apex)`, any `t₀`, and source in a given neighbourhood. `exists_particleChart`: all the clauses at once, for `A` a particle structure.
* **Use.** `exists_isPushBox_of_isIso`: the push boxes in the chart `g`, whose base has polar coordinates (`GX.CylindricalCaps.IsPolarAt`), what `GX.CylindricalCaps.isCylindrical_chartTube` asks of a chart.
* **Tools.** `isIso_lineStaticChart`: the static chart of the vertex of `e(𝔢(L))` is an isometry of record into `𝒫_α`. `isIso_particleChart`: so are the sector charts of `𝒫_θ` into `ũAdS₃`. `isStaticChart_trans`: a static chart pulls back along an isomorphism of record. `isCurve_of_local`: to be a curve of record is local in the parameter.
* **Instance** `exists_particleChart_instance`.

## The proof

The sector charts of `𝒫_α` and those of the static chart `e(𝔢(L)) → ℝ × H_α` of the library are given by one formula, `(t, x) ↦ mk t (i x)`. So that static chart is an isomorphism onto an open part of `𝒫_α`. This does not ask that `L` be over `ℍ²₊`, nor that its angle be positively oriented: the time and the angle of the static chart are those of its frame. `GX.AnnulusCollar.exists_particle_embedding_sided` is not used, nor the link at the other apex.
For the model, near a point of the line (after a time translation) or in a sector, one chart is an isomorphism both for the relations of record and for the static ones; so they agree near every point, hence on every open set (`GX.E0.chartIso_of_isoNear`). Curves are treated in the same way, by `isCurve_of_local`.

## Hypothesis checklist

| the target | here |
|---|---|
| « the identity of `𝒫_θ` […] is a static chart […] about its line » | ✓ `isStaticChart_particle`, every `θ > 0` |
| `M` a Hausdorff particle structure at κ = −1 | ✓ weakened: Hausdorff is asked for the push boxes only |
| `p` a singular point of cone angle `θ` | ✓ a vertex reading of `p` over a time-like point, of `coneAngle = θ`; unique by `coneAngle_eq_of_isIso` |
| `g p = (0, apex)` | ✓ `(t₀, apex)`, every `t₀` |
| « an isometry of record (IsIso) » | ✓ onto an open part of `𝒫_θ` |
| « sends the futures of record of a Causality to `{t − t′ > d}` » | ✓ inside open sets `V` of the source, `V` the preimage of a static diamond (SCOPE (a)); every Causality of record |
| « is a static chart about the line » | ✓ |
| « every space-like surface of record is a strict graph at its points (IsGraphAt), the line included » | ✓ at its points in the source |

## SCOPE (disclosed)

* **(a) The futures are those of `V`, not of `M`.** `I⁺(p) ∩ V` for `I⁺` in all of `M` may be larger: in the quotient of `𝒫_θ` by a time translation every point is in its own future. On `𝒫_θ` itself the statement holds in the whole space (`future_particle`). Between two slices `S₋`, `S₊` see `GX.CylindricalCaps.mem_chart_of_le`.
* **(b) No size** of the source or of the image is given; the source may be taken smaller.
* **(c) « Isometric »** is in the charts, by elements of `G₋₁`; no metric is written.
* **(d) Not here**: the corollary l.3042–3050, a slice made flat, the cylindrical neighbourhoods.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric

namespace GX.ParticleChart

open GX.SurgeryKey GX.SlicePush GX.SingularChartStructure GX.AdSCover GX.SphHemiCone

/-- `ℝ²`, the gnomonic coordinate plane of the hemisphere. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. Curves: locality, and the static graphs of `ũAdS₃` -/

section Curves

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}

/-- **To be a curve of record is local in the parameter**: `γ` is an `R`-curve if near every
`s ∈ [0, 1]` it is an `R`-curve on a subinterval `[a, b]`, reparametrised by `[0, 1]`, that is a
neighbourhood of `s` in `[0, 1]`. -/
theorem isCurve_of_local {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → M}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ a b ε : ℝ, a < b ∧ 0 < ε ∧ (∀ u ∈ parWin s ε, u ∈ Icc a b) ∧
      A.IsCurve R fun u => γ (a + (b - a) * u)) : A.IsCurve R γ := by
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∃ (β : ℝ → M) (f : ℝ → ℝ), A.IsCurve R β ∧ Continuous f ∧
      f s ∈ Icc (0 : ℝ) 1 ∧ β (f s) = γ s ∧ (∀ u v, u < v → f u < f v) ∧
      ∀ ε > 0, ∃ ε' > 0, ∀ u ∈ parWin s ε', f u ∈ parWin (f s) ε ∧ γ u = β (f u) := by
    intro s hs
    obtain ⟨a, b, ε₀, hab, hε₀, hw, hβ⟩ := h s hs
    have hba : 0 < b - a := sub_pos.2 hab
    have hsw : s ∈ parWin s ε₀ := ⟨⟨by linarith, by linarith⟩, hs⟩
    have hinv : ∀ u, a + (b - a) * ((u - a) / (b - a)) = u := fun u => by field_simp; ring
    have hI : ∀ u ∈ Icc a b, (u - a) / (b - a) ∈ Icc (0 : ℝ) 1 := fun u hu =>
      ⟨div_nonneg (by linarith [hu.1]) hba.le, (div_le_one hba).2 (by linarith [hu.2])⟩
    refine ⟨_, fun u => (u - a) / (b - a), hβ, by fun_prop, hI _ (hw s hsw), by simp only [hinv],
      fun u v huv => by simp only; gcongr, fun ε hε => ⟨min ε₀ (ε * (b - a)),
        lt_min hε₀ (mul_pos hε hba), fun u hu => ⟨⟨?_, hI u (hw u ?_)⟩, by simp only [hinv]⟩⟩⟩
    · have h1 := min_le_right ε₀ (ε * (b - a))
      have e1 : (u - a) / (b - a) - (s - a) / (b - a) = (u - s) / (b - a) := by ring
      have h2 : (u - s) / (b - a) < ε := (div_lt_iff₀ hba).2 (by linarith [hu.1.2])
      have h3 : -ε < (u - s) / (b - a) := (lt_div_iff₀ hba).2 (by linarith [hu.1.1])
      exact ⟨by linarith, by linarith⟩
    · exact parWin_subset_of_le (min_le_left _ _) hu
  refine ⟨fun s hs => ?_, fun s hs hreg => ?_, fun s hs hl => ?_⟩
  · obtain ⟨β, f, hβ, hf, hfs, hfe, -, hW⟩ := key s hs
    obtain ⟨ε', hε', hW'⟩ := hW 1 one_pos
    have h1 : ContinuousWithinAt (β ∘ f) (Icc 0 1 ∩ Ioo (s - ε') (s + ε')) s :=
      ContinuousWithinAt.comp (t := Icc 0 1) (hβ.1 _ hfs) hf.continuousAt.continuousWithinAt
        fun u hu => (hW' u ⟨hu.2, hu.1⟩).1.2
    have h2 : ContinuousWithinAt γ (Icc 0 1 ∩ Ioo (s - ε') (s + ε')) s :=
      h1.congr (fun u hu => (hW' u ⟨hu.2, hu.1⟩).2) hfe.symm
    exact (continuousWithinAt_inter (Ioo_mem_nhds (by linarith) (by linarith))).1 h2
  · obtain ⟨β, f, hβ, hf, hfs, hfe, hmono, hW⟩ := key s hs
    exact regClause_transfer hW hmono (hβ.2.1 _ hfs (by rw [hfe]; exact hreg))
  · obtain ⟨β, f, hβ, hf, hfs, hfe, hmono, hW⟩ := key s hs
    exact lineClauseS_transfer hW hmono (hβ.2.2 _ hfs (by rw [hfe]; exact hl))

/-- **A Lipschitz graph over the time is a curve of record of `ũAdS₃`**, causal for `c ≤ 1` and
time-like for `c < 1`. -/
theorem isCurve_adsGraph {c t₀ t₁ : ℝ} (hc : c ≤ 1) (ht : t₀ < t₁) {g : ℝ → AdSHemi 2}
    (hg : Causal.LipOn c g t₀ t₁) :
    adsCoverStructure.IsCurve (KLe (-1))
        (fun u => (mk (t₀ + (t₁ - t₀) * u) (g (t₀ + (t₁ - t₀) * u)).coord : AdSCover 2)) ∧
      (c < 1 → adsCoverStructure.IsCurve (KLt (-1))
        (fun u => (mk (t₀ + (t₁ - t₀) * u) (g (t₀ + (t₁ - t₀) * u)).coord : AdSCover 2))) := by
  set τ : ℝ → ℝ := fun u => t₀ + (t₁ - t₀) * u with hτ
  have hτI : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Icc t₀ t₁ := fun u hu =>
    ⟨by simp only [hτ]; nlinarith [hu.1], by simp only [hτ]; nlinarith [hu.2]⟩
  have hτc : Continuous τ := by fun_prop
  set γ : ℝ → AdSCover 2 := fun u => mk (τ u) (g (τ u)).coord with hγ
  have hcont : ContinuousOn γ (Icc 0 1) := by
    refine continuous_mk.comp_continuousOn (hτc.continuousOn.prodMk ?_)
    exact AdSHemi.continuous_coord.comp_continuousOn (hg.continuousOn.comp hτc.continuousOn hτI)
  -- near a point of the diagonal the relations are the static ones
  have hloc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ s₁ ∈ parWin s δ, ∀ s₂ ∈ parWin s δ, s₁ < s₂ →
      KLe (-1) (adsCover (γ s₁) : KAmb 2) (adsCover (γ s₂) : KAmb 2) ∧
        (c < 1 → KLt (-1) (adsCover (γ s₁) : KAmb 2) (adsCover (γ s₂) : KAmb 2)) := by
    intro s hs
    set S : Set (AdSCover 2 × AdSCover 2) :=
      {p | -1 < kPolar (-1) (adsCover p.1 : KAmb 2) (adsCover p.2 : KAmb 2) ∧
        |p.2.angle - p.1.angle| < Real.pi}
    have hS : IsOpen S := (isOpen_lt continuous_const continuous_kPolar_adsCover).inter
      (isOpen_lt ((continuous_angle.comp continuous_snd).sub
        (continuous_angle.comp continuous_fst)).abs continuous_const)
    have hmem : (γ s, γ s) ∈ S := by
      refine ⟨?_, by simp [Real.pi_pos]⟩
      show -1 < kPolar (-1) (adsCover (γ s) : KAmb 2) (adsCover (γ s) : KAmb 2)
      rw [kPolar_adsCover, sub_self, adsSphDist_self]
      norm_num
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hS.mem_nhds hmem)
    obtain ⟨δ, hδ, hδN⟩ := exists_parWin_mapsTo hcont hs (inter_mem hu hv)
    refine ⟨δ, hδ, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
    obtain ⟨hP, hπ⟩ := huv (show (γ s₁, γ s₂) ∈ u ×ˢ v from ⟨(hδN s₁ h₁).1, (hδN s₂ h₂).2⟩)
    have hlt : τ s₁ < τ s₂ := by simp only [hτ]; nlinarith
    have hd : adsSphDist (γ s₁) (γ s₂) ≤ c * (τ s₂ - τ s₁) := by
      have := hg _ (hτI s₁ h₁.2) _ (hτI s₂ h₂.2)
      rw [abs_of_neg (by linarith)] at this
      calc adsSphDist (γ s₁) (γ s₂) = dist (g (τ s₁)) (g (τ s₂)) := (AdSHemi.dist_eq _ _).symm
        _ ≤ _ := by linarith
    have ha : ∀ u, (γ u).angle = τ u := fun _ => rfl
    have h0 : 0 ≤ (γ s₂).angle - (γ s₁).angle := by rw [ha, ha]; linarith
    refine ⟨(kle_adsCover_iff hP h0 (abs_lt.1 hπ).2).2 ?_, fun hc1 =>
      (klt_adsCover_iff hP h0 (abs_lt.1 hπ).2).2 ?_⟩
    · rw [ha, ha]; nlinarith
    · rw [ha, ha]; nlinarith
  refine ⟨(adsCoverStructure_isCurve_iff (isKInvariant_kle (-1))).2 ⟨hcont, fun s hs => ?_⟩,
    fun hc1 => (adsCoverStructure_isCurve_iff (isKInvariant_klt (-1))).2 ⟨hcont, fun s hs => ?_⟩⟩
  · obtain ⟨δ, hδ, h⟩ := hloc s hs
    exact ⟨δ, hδ, fun s₁ h₁ s₂ h₂ h12 => (h s₁ h₁ s₂ h₂ h12).1⟩
  · obtain ⟨δ, hδ, h⟩ := hloc s hs
    exact ⟨δ, hδ, fun s₁ h₁ s₂ h₂ h12 => (h s₁ h₁ s₂ h₂ h12).2 hc1⟩

end Curves

/-! ## 2. The charts of `𝒫_θ` are isometries of record -/

section Model

variable {θ : ℝ} [hθ : Fact (0 < θ)]

/-- **The sector charts of `𝒫_θ` are isomorphisms of record** onto open sets of `ũAdS₃`. -/
theorem isIso_particleChart (φ₀ : ℝ) :
    (particleStructure θ).IsIso adsCoverStructure (particleChart θ φ₀) := by
  refine ⟨fun z hz => ?_, fun z hz _ e he hze e' he' hze' => ?_⟩
  · have h1 := (mem_particleChart_source.1 hz).1
    simp only [adsCoverStructure_sing, mem_empty_iff_false, false_iff]
    exact fun h => h1.ne' (mem_particle_sing_iff.1 h)
  · exact eventually_smul_eq_of_mem_gxGroupoid ((particleStructure θ).compatible e he
      ((particleChart θ φ₀).trans e') ⟨φ₀, e', he', rfl⟩) hze
      (by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hz, hze'⟩)

/-- Every regular point of `𝒫_θ` is in the source of a sector chart. -/
theorem exists_mem_particleChart_source {z : ParticleSpace θ} (hz : z ∉ (particleStructure θ).sing) :
    ∃ φ₀ : ℝ, z ∈ (particleChart θ φ₀).source := by
  obtain ⟨_, ⟨φ₀, e, -, rfl⟩, h⟩ := (particleStructure θ).exists_chart hz
  rw [OpenPartialHomeomorph.trans_source] at h
  exact ⟨φ₀, h.1⟩

/-- The sector chart is `(t, x) ↦ mk t (i x)`, `i` the sector map into the hemisphere. -/
theorem particleChart_eq_mk (φ₀ : ℝ) (z : ParticleSpace θ) : particleChart θ φ₀ z =
    mk z.1 (sphHemiConeTwoPiIso (sectorMap θ (2 * Real.pi) φ₀ z.2)).coord := rfl

/-- **The static chart of the vertex of `e(𝔢(L))` is an isometry of record onto an open part of
`𝒫_α`**, `α` the cone angle of the time-like circle `L`, whether `L` is over a point of `ℍ²₊` or of
`ℍ²₋`, and for either orientation of its angle. -/
theorem isIso_lineStaticChart {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
    (P : Δ.PushAngle) [Fact (0 < C.coneAngle)] {ε : NNReal}
    (h : Topology.IsQuotientMap (P.lineCylMap ε)) (hT : ∀ x ∈ P.lineCylDom ε, |x.1| < 1) :
    (Δ.liftedSusp.kSuspStructure (-1)).IsIso (particleStructure C.coneAngle)
      (P.lineStaticChart h hT) := by
  refine ⟨fun y hy => ?_, fun y hy hys e he hye e' he' hye' => ?_⟩
  · rw [mem_particle_sing_iff, rad_eq_zero, P.lineStaticChart_apply h hT hy]
    exact P.lineStaticHomeo_snd_eq_apex_iff h hT (-1) ⟨y, hy⟩
  · obtain ⟨φ₀, c, hc, rfl⟩ := he'
    rw [OpenPartialHomeomorph.trans_source] at hye'
    have hyU := mem_particleChart_source.1 hye'.1
    set Γ := P.regChart h hT φ₀ (width C.coneAngle) width_le_left width_le_right
    have hyΓ : y ∈ Γ.source := (P.mem_regChart_source h hT _ _ _ _).2 ⟨hy, hyU⟩
    exact (P.isIso_regChart h hT φ₀ _ width_le_left width_le_right).2 y hyΓ hys e he hye c hc hye'.2

/-- The time translation, as an isomorphism of record. -/
theorem isIso_timeShift (a : ℝ) : (particleStructure θ).IsIso (particleStructure θ)
    (SurgeryKey.timeShift θ a).toOpenPartialHomeomorph := by
  obtain ⟨ψ, h1, h2, h3⟩ := isIsometricEmbedding_timeShift (θ := θ) a
  exact (isIso_congr (φ' := (SurgeryKey.timeShift θ a).toOpenPartialHomeomorph) h1 h2).1 h3

/-- The time translation, as an isomorphism of the static causality. -/
theorem chartIso_timeShift (a : ℝ) : Causal.ChartIso (Causal.staticCausality (SphHemiCone θ))
    (Causal.staticCausality (SphHemiCone θ)) (SurgeryKey.timeShift θ a).toOpenPartialHomeomorph :=
  chartIso_staticCausality_of_dist _
    (fun p _ q _ => by
      show _ ↔ dist p.2 q.2 ≤ (q.1 + a) - (p.1 + a)
      rw [add_sub_add_right_eq_sub])
    (fun p _ q _ => by
      show _ ↔ dist p.2 q.2 < (q.1 + a) - (p.1 + a)
      rw [add_sub_add_right_eq_sub])

/-- Two causalities with one chart that is an isomorphism for both agree on its source. -/
theorem isoNear_refl_of_chartIso {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {C D : Causal.Causality X} {E : Causal.Causality Y} {k : OpenPartialHomeomorph X Y}
    (hC : Causal.ChartIso C E k) (hD : Causal.ChartIso D E k) :
    E0.IsoNear C D (OpenPartialHomeomorph.refl X) (Causal.chartSource k) := by
  intro V hV a ha b hb
  have : Causal.chartImage (OpenPartialHomeomorph.refl X) V = V := by
    apply SetLike.coe_injective
    simp [Causal.chartImage]
  rw [this]
  exact ⟨(hC V hV a ha b hb).1.trans (hD V hV a ha b hb).1.symm,
    (hC V hV a ha b hb).2.trans (hD V hV a ha b hb).2.symm⟩

theorem chartIso_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Causal.Causality X} {E : Causal.Causality Y} {k : OpenPartialHomeomorph X Y}
    (h : Causal.ChartIso C E k) : Causal.ChartIso E C k.symm := by
  have h1 := E0.IsoNear.symm (E0.isoNear_of_chartIso h le_rfl) le_rfl
  refine fun V hV => h1 V (hV.trans fun p hp => ?_)
  exact ⟨k.symm p, ⟨k.map_target hp, k.map_target hp⟩, k.right_inv hp⟩

/-- **What is proved near each point of `𝒫_θ`**: on `O` the relations of every Causality of record
are the static ones, and the Lipschitz graphs in `O` are curves of record. -/
def IsGood (O : TopologicalSpace.Opens (ParticleSpace θ)) : Prop :=
  (∀ C : Causal.Causality (ParticleSpace θ), C.toPrecausality = (particleStructure θ).precausality →
    E0.IsoNear C (Causal.staticCausality (SphHemiCone θ)) (OpenPartialHomeomorph.refl _) O) ∧
  ∀ (c a b : ℝ) (g : ℝ → SphHemiCone θ), c ≤ 1 → a < b → Causal.StaticCurve c O g a b →
    (particleStructure θ).IsCurve (KLe (-1)) (fun u => (a + (b - a) * u, g (a + (b - a) * u))) ∧
      (c < 1 → (particleStructure θ).IsCurve (KLt (-1))
        fun u => (a + (b - a) * u, g (a + (b - a) * u)))

/-- Near a regular point, by a sector chart. -/
theorem isGood_particleChart (φ₀ : ℝ) : IsGood (Causal.chartSource (particleChart θ φ₀)) := by
  refine ⟨fun C hC => isoNear_refl_of_chartIso ((isIso_particleChart φ₀).chartIso hC
    (adsCoverStructure.regularCausality_toPrecausality (hasChords_of_nonpos (by norm_num)) rfl)) ?_,
    fun c a b g hc hab hg => ?_⟩
  · have h1 := chartIso_prod_of_dist_eq (sectorPH θ (2 * Real.pi) φ₀ (width θ) width_le_left
      width_le_right) (dist_sectorPH width_le_left width_le_right)
    have h2 := chartIso_prod_of_dist_eq (X := SphHemiCone (2 * Real.pi)) (Y := AdSHemi 2)
      sphHemiConeTwoPiIso.toHomeomorph.toOpenPartialHomeomorph
      (fun a _ b _ => sphHemiConeTwoPiIso.dist_eq a b)
    have h3 : Causal.ChartIso (Causal.staticCausality (AdSHemi 2)) adsCoverCausality
        adsStaticHomeo.symm.toOpenPartialHomeomorph := by
      have h4 := ChartIso.trans_isCausalIso (Causal.chartIso_refl adsCoverCausality)
        isCausalIso_adsStaticHomeo
      rw [OpenPartialHomeomorph.refl_trans] at h4
      exact chartIso_symm h4
    exact E0.chartIso_trans h1 (E0.chartIso_trans h2 h3)
  · set Γ := particleChart θ φ₀ with hΓ
    set i : SphHemiCone θ → AdSHemi 2 := fun x =>
      sphHemiConeTwoPiIso (sectorMap θ (2 * Real.pi) φ₀ x) with hi
    have hU : ∀ τ ∈ Icc a b, g τ ∈ sector θ φ₀ (width θ) := fun τ hτ =>
      mem_particleChart_source.1 (hg.mem τ hτ)
    have hlip : Causal.LipOn c (i ∘ g) a b := fun τ hτ τ' hτ' => by
      show dist (sphHemiConeTwoPiIso _) (sphHemiConeTwoPiIso _) ≤ _
      rw [sphHemiConeTwoPiIso.dist_eq,
        dist_sectorMap width_le_left width_le_right (hU τ hτ) (hU τ' hτ')]
      exact hg.lip τ hτ τ' hτ'
    have hI : ∀ u ∈ Icc (0 : ℝ) 1, a + (b - a) * u ∈ Icc a b := fun u hu =>
      ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    have hs : ∀ u ∈ Icc (0 : ℝ) 1, (a + (b - a) * u, g (a + (b - a) * u)) ∈ Γ.source := fun u hu =>
      hg.mem _ (hI u hu)
    have tr : ∀ R : KAmb 2 → KAmb 2 → Prop, IsKInvariant (-1) R → adsCoverStructure.IsCurve R
        (fun u => (mk (a + (b - a) * u) ((i ∘ g) (a + (b - a) * u)).coord : AdSCover 2)) →
        (particleStructure θ).IsCurve R fun u => (a + (b - a) * u, g (a + (b - a) * u)) := by
      intro R hR hγ
      have h1 := ((isIso_particleChart φ₀).isCurve_symm_comp hR subset_rfl hγ fun u hu =>
        ⟨_, hs u hu, rfl⟩).1
      refine isCurve_congr_Icc h1 fun u hu => ?_
      exact (Γ.left_inv (hs u hu)).symm
    obtain ⟨h1, h2⟩ := isCurve_adsGraph hc hab hlip
    exact ⟨tr _ (isKInvariant_kle (-1)) h1, fun hc1 => tr _ (isKInvariant_klt (-1)) (h2 hc1)⟩

/-- Near a point of the line, by the static chart of the vertex of `e(𝔢(L))`. -/
theorem exists_isGood_line (t₀ : ℝ) :
    ∃ O : TopologicalSpace.Opens (ParticleSpace θ), (t₀, apex) ∈ O ∧ IsGood O := by
  obtain ⟨L, _, C, hC, hθ', -⟩ := exists_elliptic_coneAngle (p := HS.pole 2)
    (minkQ_lt_zero_of_mem_hypPiece (b := true) HS.pole_mem_hypPlus) hθ.out
  subst hθ'
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) < 0 :=
    hC ▸ minkQ_lt_zero_of_mem_hypPiece (b := true) HS.pole_mem_hypPlus
  obtain ⟨P⟩ := Δ.nonempty_pushAngle hp
  haveI := C.nonempty
  obtain ⟨ε₀, hε₀, hgood⟩ := P.exists_lineStatic_radius'
  obtain ⟨h, hT, hcos⟩ := hgood ε₀ le_rfl
  set ls := P.lineStaticChart h hT with hls
  set x₀ : Susp (BiSusp L) := Δ.suspPt ((0, ⟨0, le_rfl, Real.pi_pos.le⟩), 0)
  have hx₀ : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) := rfl
  have hx₀b : x₀ ∈ (Susp.ball ε₀ : Set (Susp (BiSusp L))) := Susp.O_subset_ball hε₀ hx₀
  have hx₀e : ls x₀ = (0, apex) := by
    rw [hls, P.lineStaticChart_apply h hT hx₀b]
    exact P.lineStaticHomeo_of_mem_O h hT ⟨x₀, hx₀b⟩ hx₀
  set W := P.lineWin h hT x₀ (Real.pi / 4) with hW
  have hWs : (W : Set (Susp (BiSusp L))) ⊆ ls.source := P.lineWin_subset_ball h hT _ _
  set T := (SurgeryKey.timeShift C.coneAngle (-t₀)).toOpenPartialHomeomorph with hTdef
  set k := T.trans ls.symm with hk
  have hTa : ∀ z, T z = (z.1 - t₀, z.2) := fun z => by rw [sub_eq_add_neg]; rfl
  have hkiso : (particleStructure C.coneAngle).IsIso (Δ.liftedSusp.kSuspStructure (-1)) k :=
    (isIso_timeShift (-t₀)).trans (isIso_lineStaticChart P h hT).symm
  have hTL : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines := fun _ _ =>
    ⟨L, inferInstance, C, Δ, OpenPartialHomeomorph.refl _, trivial,
      SingularChartStructure.isIso_refl _, hp⟩
  have hks : Causal.ChartIso (Causal.staticCausality (SphHemiCone C.coneAngle))
      ((Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hTL) k :=
    E0.chartIso_trans (chartIso_timeShift (-t₀)) (chartIso_symm (P.chartIso_lineStaticChart h hT rfl))
  have hmk : ∀ z, z ∈ k.source ↔ (z.1 - t₀, z.2) ∈ ls.target := fun z => by
    rw [hk, OpenPartialHomeomorph.trans_source]
    show z ∈ (univ : Set _) ∧ T z ∈ ls.target ↔ _
    rw [hTa]; simp
  refine ⟨⟨k.source ∩ k ⁻¹' W, k.isOpen_inter_preimage W.isOpen⟩, ⟨?_, ?_⟩, fun D hD => ?_,
    fun c a b g hc hab hg => ?_⟩
  · rw [hmk, sub_self, ← hx₀e]; exact ls.map_source hx₀b
  · show ls.symm (T (t₀, apex)) ∈ W
    rw [hTa, sub_self, ← hx₀e, ls.left_inv hx₀b]
    exact P.mem_lineWin_self h hT hx₀b (by positivity)
  · exact (isoNear_refl_of_chartIso (hkiso.chartIso hD rfl) hks).mono fun z hz => hz.1
  · have hg' : Causal.StaticCurve c (Causal.chartImage ls W : Set (ℝ × SphHemiCone C.coneAngle))
        (fun τ => g (τ + t₀)) (a - t₀) (b - t₀) := by
      refine ⟨fun τ hτ τ' hτ' => ?_, fun τ hτ => ?_⟩
      · have := hg.lip (τ + t₀) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ (τ' + t₀)
          ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
        rwa [add_sub_add_right_eq_sub] at this
      · obtain ⟨h1, h2⟩ := hg.mem (τ + t₀) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have h1 := (hmk _).1 h1
        simp only [add_sub_cancel_right] at h1
        have h2 : ls.symm (T (τ + t₀, g (τ + t₀))) ∈ W := h2
        rw [hTa] at h2
        simp only [add_sub_cancel_right] at h2
        exact ⟨_, ⟨hWs h2, h2⟩, ls.right_inv h1⟩
    obtain ⟨hle, hlt⟩ := P.isCurve_lineStaticGraph h hT hcos (le_refl (Real.pi / 4)) le_rfl hc
      (by linarith) hg'
    have hI : ∀ u ∈ Icc (0 : ℝ) 1, a + (b - a) * u ∈ Icc a b := fun u hu =>
      ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    have hs : ∀ u ∈ Icc (0 : ℝ) 1, (a + (b - a) * u, g (a + (b - a) * u)) ∈ k.source := fun u hu =>
      (hg.mem _ (hI u hu)).1
    have hval : ∀ u, k (a + (b - a) * u, g (a + (b - a) * u)) =
        P.lineStaticGraph h hT (a - t₀) (b - t₀) (fun τ => g (τ + t₀)) u := fun u => by
      show ls.symm (T _) = ls.symm _
      rw [hTa]
      have e1 : a - t₀ + (b - t₀ - (a - t₀)) * u = a + (b - a) * u - t₀ := by ring
      simp only [e1, sub_add_cancel]
    have tr : ∀ R : KAmb 2 → KAmb 2 → Prop, IsKInvariant (-1) R →
        Δ.IsCurve (-1) R (P.lineStaticGraph h hT (a - t₀) (b - t₀) fun τ => g (τ + t₀)) →
        (particleStructure C.coneAngle).IsCurve R
          fun u => (a + (b - a) * u, g (a + (b - a) * u)) := by
      intro R hR hγ
      have h1 := (hkiso.isCurve_symm_comp hR subset_rfl ((Δ.isCurve_kSuspStructure_iff hR).2 hγ)
        fun u hu => ⟨_, hs u hu, hval u⟩).1
      refine isCurve_congr_Icc h1 fun u hu => ?_
      show _ = k.symm _
      rw [← hval, k.left_inv (hs u hu)]
    exact ⟨tr _ (isKInvariant_kle (-1)) hle, fun hc1 => tr _ (isKInvariant_klt (-1)) (hlt hc1)⟩

theorem exists_isGood (z : ParticleSpace θ) :
    ∃ O : TopologicalSpace.Opens (ParticleSpace θ), z ∈ O ∧ IsGood O := by
  by_cases hz : z ∈ (particleStructure θ).sing
  · obtain ⟨t₀, y⟩ := z
    obtain rfl : y = apex := hz.2
    exact exists_isGood_line t₀
  · obtain ⟨φ₀, h⟩ := exists_mem_particleChart_source hz
    exact ⟨_, h, isGood_particleChart φ₀⟩

/-- **The identity of `𝒫_θ` is a chart isomorphism from every Causality of record onto the static
causality** of `ℝ × H_θ`. -/
theorem chartIso_refl_particle {C : Causal.Causality (ParticleSpace θ)}
    (hC : C.toPrecausality = (particleStructure θ).precausality) :
    Causal.ChartIso C (Causal.staticCausality (SphHemiCone θ)) (OpenPartialHomeomorph.refl _) := by
  refine E0.chartIso_of_isoNear (fun W => ((causallyArcConnected hC).mono le_top).absolutelyMinimalOn)
    (fun W => (Causal.staticCausality.causallyArcConnected.mono le_top).absolutelyMinimalOn)
    fun z _ => ?_
  obtain ⟨O, hz, hO⟩ := exists_isGood z
  exact ⟨O, hz, fun _ _ => trivial, hO.1 C hC⟩

/-- **The static causality is the one Causality of record of `𝒫_θ`.** -/
theorem eq_staticCausality_iff {C : Causal.Causality (ParticleSpace θ)} :
    C.toPrecausality = (particleStructure θ).precausality ↔
      C = Causal.staticCausality (SphHemiCone θ) := by
  refine ⟨fun hC => Causal.eq_of_chartIso_refl (chartIso_refl_particle hC), ?_⟩
  rintro rfl
  have h := adsParticleCausality_toPrecausality _ (isParticleStructure_particle (θ := θ))
  rw [← h, Causal.eq_of_chartIso_refl (chartIso_refl_particle h)]

/-- **The future and the past of record of a point of the line of `𝒫_θ`** are `{t − t₀ > σ}` and
`{t₀ − t > σ}`; those of any point `z` are `{t − t(z) > d(·, z)}` and its dual. -/
theorem future_particle {C : Causal.Causality (ParticleSpace θ)}
    (hC : C.toPrecausality = (particleStructure θ).precausality) (t₀ : ℝ) (z : ParticleSpace θ) :
    (C.Iplus ⊤ {z} = {w | dist z.2 w.2 < w.1 - z.1} ∧ C.Iminus ⊤ {z} = {w | dist w.2 z.2 < z.1 - w.1}) ∧
      C.Iplus ⊤ {(t₀, apex)} = {w | rad w.2 < w.1 - t₀} ∧
      C.Iminus ⊤ {(t₀, apex)} = {w | rad w.2 < t₀ - w.1} := by
  obtain rfl := eq_staticCausality_iff.1 hC
  have h1 : ∀ z : ParticleSpace θ,
      (Causal.staticCausality (SphHemiCone θ)).Iplus ⊤ {z} = {w | dist z.2 w.2 < w.1 - z.1} :=
    fun z => ext fun w => Causal.staticCausality.mem_Iplus_top
  have h2 : ∀ z : ParticleSpace θ,
      (Causal.staticCausality (SphHemiCone θ)).Iminus ⊤ {z} = {w | dist w.2 z.2 < z.1 - w.1} :=
    fun z => ext fun w => Causal.staticCausality.mem_Iminus_top
  refine ⟨⟨h1 z, h2 z⟩, h1 _, (h2 _).trans (ext fun w => ?_)⟩
  rw [mem_setOf_eq, dist_comm]
  exact Iff.rfl

/-- **Every Lipschitz graph over the time is a curve of record of `𝒫_θ`**, causal for `c ≤ 1`,
time-like for `c < 1`, whether it meets the line or not. -/
theorem isCurve_particleGraph {c a b : ℝ} {g : ℝ → SphHemiCone θ} (hc : c ≤ 1) (hab : a < b)
    (hg : Causal.LipOn c g a b) :
    (particleStructure θ).IsCurve (KLe (-1)) (fun u => (a + (b - a) * u, g (a + (b - a) * u))) ∧
      (c < 1 → (particleStructure θ).IsCurve (KLt (-1))
        fun u => (a + (b - a) * u, g (a + (b - a) * u))) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hI : ∀ u ∈ Icc (0 : ℝ) 1, a + (b - a) * u ∈ Icc a b := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hcont : ContinuousOn (fun u => ((a + (b - a) * u, g (a + (b - a) * u)) : ParticleSpace θ))
      (Icc 0 1) := by
    have h1 : Continuous fun u => a + (b - a) * u := by fun_prop
    exact h1.continuousOn.prodMk (hg.continuousOn.comp h1.continuousOn hI)
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∃ a' b' ε : ℝ, a' < b' ∧ 0 < ε ∧
      (∀ u ∈ parWin s ε, u ∈ Icc a' b') ∧ ∃ O, IsGood (θ := θ) O ∧
        Causal.StaticCurve c O g (a + (b - a) * a') (a + (b - a) * b') := by
    intro s hs
    obtain ⟨O, hz, hO⟩ := exists_isGood ((a + (b - a) * s, g (a + (b - a) * s)) : ParticleSpace θ)
    obtain ⟨δ, hδ, hδO⟩ := exists_parWin_mapsTo hcont hs (O.isOpen.mem_nhds hz)
    have h0 : 0 ≤ max 0 (s - δ / 2) := le_max_left _ _
    have h1 : min 1 (s + δ / 2) ≤ 1 := min_le_left _ _
    have h2 := le_max_right 0 (s - δ / 2)
    have h3 := min_le_right 1 (s + δ / 2)
    refine ⟨max 0 (s - δ / 2), min 1 (s + δ / 2), δ / 2, ?_, half_pos hδ, fun u hu =>
      ⟨max_le hu.2.1 hu.1.1.le, le_min hu.2.2 hu.1.2.le⟩, O, hO, fun τ hτ τ' hτ' =>
        hg τ ⟨?_, ?_⟩ τ' ⟨?_, ?_⟩, fun τ hτ => ?_⟩
    · rw [max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨one_pos, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2]
    · nlinarith [hτ.1]
    · nlinarith [hτ.2]
    · nlinarith [hτ'.1]
    · nlinarith [hτ'.2]
    · set u := (τ - a) / (b - a) with hu
      have e : a + (b - a) * u = τ := by rw [hu]; field_simp; ring
      have u1 : max 0 (s - δ / 2) ≤ u := (le_div_iff₀ hba).2 (by linarith [hτ.1])
      have u2 : u ≤ min 1 (s + δ / 2) := (div_le_iff₀ hba).2 (by linarith [hτ.2])
      have := hδO u ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      simpa only [e] using this
  have sub : ∀ a' b' u : ℝ, a + (b - a) * a' + (a + (b - a) * b' - (a + (b - a) * a')) * u =
      a + (b - a) * (a' + (b' - a') * u) := fun a' b' u => by ring
  refine ⟨isCurve_of_local fun s hs => ?_, fun hc1 => isCurve_of_local fun s hs => ?_⟩
  · obtain ⟨a', b', ε, h1, h2, h3, O, hO, hg'⟩ := key s hs
    have := (hO.2 c _ _ g hc (by nlinarith) hg').1
    simp only [sub] at this
    exact ⟨a', b', ε, h1, h2, h3, this⟩
  · obtain ⟨a', b', ε, h1, h2, h3, O, hO, hg'⟩ := key s hs
    have := (hO.2 c _ _ g hc (by nlinarith) hg').2 hc1
    simp only [sub] at this
    exact ⟨a', b', ε, h1, h2, h3, this⟩

/-! ## 3. The identity of `𝒫_θ` is a static chart -/

/-- The radius function of the static charts over `H_θ`: `tan σ`, the norm of the gnomonic
coordinate. -/
def tanRad (θ : ℝ) (x : SphHemiCone θ) : ℝ := Real.tan (rad x)

theorem isSector_particle (φ₀ : ℝ) : IsSector (particleStructure θ)
    (OpenPartialHomeomorph.refl (ParticleSpace θ)) (tanRad θ) 0 (particleChart θ φ₀)
    (sector θ φ₀ (width θ))
    (fun x => sphHemiConeTwoPiIso (sectorMap θ (2 * Real.pi) φ₀ x)) :=
  ⟨isIso_particleChart φ₀, isOpen_sector _ _, fun p hp q hq => by
      rw [sphHemiConeTwoPiIso.dist_eq]
      exact dist_sectorMap width_le_left width_le_right hp hq,
    fun p _ => by rw [sub_zero]; exact SphHemiConePoint.norm_gnomonic _,
    fun _ _ hzU => ⟨mem_particleChart_source.2 hzU, rfl⟩⟩

/-- **The identity of `𝒫_θ` is a static chart about the line**, for every `θ > 0`. -/
theorem isStaticChart_particle : IsStaticChart (particleStructure θ)
    (OpenPartialHomeomorph.refl (ParticleSpace θ)) apex (tanRad θ) 0 := by
  have hsing : ∀ y : ParticleSpace θ, y ∈ (particleStructure θ).sing ↔ y.2 = apex := fun y => by
    rw [mem_particle_sing_iff, rad_eq_zero]
  refine ⟨fun C hC => chartIso_refl_particle hC, fun y _ hy => ?_, fun y _ hy => (hsing y).1 hy,
    fun y _ y' _ he hy => (hsing y').2 (he.symm.trans ((hsing y).1 hy)),
    fun p t₀ t₁ ht _ => (isCurve_particleGraph (c := 0) (g := fun _ => p) zero_le_one ht
      fun _ _ _ _ => by simp).2 one_pos, ?_,
    fun p => Real.tan_nonneg_of_nonneg_of_le_pi_div_two (rad_nonneg p) (rad_lt p).le, ?_,
    fun ε hε => ⟨ε, hε, fun p hp => ?_⟩⟩
  · obtain ⟨φ₀, h⟩ := exists_mem_particleChart_source hy
    exact ⟨_, _, _, isSector_particle φ₀, mem_particleChart_source.1 h⟩
  · refine continuous_iff_continuousAt.2 fun p => ?_
    have hc : Real.cos (rad p) ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, rad_nonneg p], rad_lt p⟩).ne'
    exact ContinuousAt.comp (f := rad) (Real.continuousAt_tan.2 hc) continuous_rad.continuousAt
  · show Real.tan (rad apex) = 0
    rw [rad_eq_zero.2 rfl, Real.tan_zero]
  · rw [dist_comm]
    exact (Real.le_tan (rad_nonneg p) (rad_lt p)).trans_lt hp

end Model

/-! ## 4. Every isometry of record into `𝒫_θ` is a static chart -/

section Transport

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularKStructure (-1) M}

/-- **A static chart pulls back along an isomorphism of record.** `B` has a Causality of record. -/
theorem isStaticChart_trans {B : SingularKStructure (-1) N} {D : Causal.Causality N}
    (hD : D.toPrecausality = B.precausality) {ψ : OpenPartialHomeomorph M N} (hψ : A.IsIso B ψ)
    {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph N (ℝ × X)} {a : X}
    {ν : X → ℝ} {w₀ : 𝔼} (he : IsStaticChart B e a ν w₀) : IsStaticChart A (ψ.trans e) a ν w₀ := by
  have hsrc : ∀ y, y ∈ (ψ.trans e).source ↔ y ∈ ψ.source ∧ ψ y ∈ e.source := fun y => by
    rw [OpenPartialHomeomorph.trans_source]; rfl
  refine ⟨fun C hC => E0.chartIso_trans (hψ.chartIso hC hD) (he.iso D hD), fun y hy hys => ?_,
    fun y hy hys => ?_, fun y hy y' hy' h hys => ?_, fun p t₀ t₁ ht hseg => ?_, he.continuous_rad,
    he.rad_nonneg, he.rad_centre, he.small⟩
  · obtain ⟨h1, h2⟩ := (hsrc y).1 hy
    obtain ⟨Γ, U, i, hΓ, hU⟩ := he.sector (ψ y) h2 fun h => hys ((hψ.1 y h1).1 h)
    refine ⟨ψ.trans Γ, U, i, ⟨hψ.trans hΓ.isIso, hΓ.isOpen, hΓ.dist_eq, hΓ.norm_eq,
      fun z hz hzU => ?_⟩, hU⟩
    obtain ⟨h3, h4⟩ := (hsrc z).1 hz
    obtain ⟨h5, h6⟩ := hΓ.chart (ψ z) h4 hzU
    exact ⟨by rw [OpenPartialHomeomorph.trans_source]; exact ⟨h3, h5⟩, h6⟩
  · obtain ⟨h1, h2⟩ := (hsrc y).1 hy
    exact he.snd_eq (ψ y) h2 ((hψ.1 y h1).2 hys)
  · obtain ⟨h1, h2⟩ := (hsrc y).1 hy
    obtain ⟨h3, h4⟩ := (hsrc y').1 hy'
    exact (hψ.1 y' h3).1 (he.mem_sing _ h2 _ h4 h ((hψ.1 y h1).2 hys))
  · have hT : ∀ τ ∈ Icc t₀ t₁, (τ, p) ∈ e.target ∧ e.symm (τ, p) ∈ ψ.target := fun τ hτ => by
      have := hseg τ hτ
      rw [OpenPartialHomeomorph.trans_target] at this
      exact this
    refine (hψ.isCurve_symm_comp (isKInvariant_klt (-1)) subset_rfl
      (he.vert p t₀ t₁ ht fun τ hτ => (hT τ hτ).1) fun u hu => ?_).1
    have := (hT (t₀ + (t₁ - t₀) * u) ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩).2
    exact ⟨_, ψ.map_target this, ψ.right_inv this⟩

variable {θ : ℝ} [hθ : Fact (0 < θ)] {g : OpenPartialHomeomorph M (ParticleSpace θ)}

/-- **An isometry of record of an open part of `M` onto an open part of `𝒫_θ` is a static chart about
the line.** -/
theorem isStaticChart_of_isIso (hg : A.IsIso (particleStructure θ) g) :
    IsStaticChart A g apex (tanRad θ) 0 := by
  have := isStaticChart_trans (eq_staticCausality_iff.2 rfl) hg (isStaticChart_particle (θ := θ))
  rwa [OpenPartialHomeomorph.trans_refl] at this

/-- The singular points of the source are those over the apex. -/
theorem mem_sing_iff_of_isIso (hg : A.IsIso (particleStructure θ) g) {y : M} (hy : y ∈ g.source) :
    (g y).2 = apex ↔ y ∈ A.sing := by
  rw [← hg.1 y hy, mem_particle_sing_iff, rad_eq_zero]

/-- **Lipschitz graphs in the image pull back to curves of record**, in the form asked by
`GX.SlicePush.exists_isGraphAt_singular_gen`. -/
theorem isCurve_symm_graph_of_isIso (hg : A.IsIso (particleStructure θ) g)
    (V : TopologicalSpace.Opens M) (hV : (V : Set M) ⊆ g.source) (c t₀ t₁ : ℝ)
    (f : ℝ → SphHemiCone θ) (hc : c ≤ 1) (ht : t₀ < t₁)
    (hf : Causal.StaticCurve c (Causal.chartImage g V : Set (ℝ × SphHemiCone θ)) f t₀ t₁) :
    A.IsCurve (KLe (-1)) (fun u => g.symm (t₀ + (t₁ - t₀) * u, f (t₀ + (t₁ - t₀) * u))) ∧
      (c < 1 → A.IsCurve (KLt (-1))
        (fun u => g.symm (t₀ + (t₁ - t₀) * u, f (t₀ + (t₁ - t₀) * u)))) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, g.symm (t₀ + (t₁ - t₀) * u, f (t₀ + (t₁ - t₀) * u)) ∈ V := by
  obtain ⟨h1, h2⟩ := isCurve_particleGraph hc ht hf.lip
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, (t₀ + (t₁ - t₀) * u, f (t₀ + (t₁ - t₀) * u)) ∈ g '' V :=
    fun u hu => by
      obtain ⟨y, hy, hye⟩ := hf.mem (t₀ + (t₁ - t₀) * u) ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      exact ⟨y, hy.2, hye⟩
  have h3 := hg.isCurve_symm_comp (isKInvariant_kle (-1)) hV h1 hm
  exact ⟨h3.1, fun hc1 => (hg.isCurve_symm_comp (isKInvariant_klt (-1)) hV (h2 hc1) hm).1,
    fun u hu => (h3.2 u hu).1⟩

/-- **Every space-like surface of record is a strict graph in the chart at each of its points**, the
points of the line included. -/
theorem exists_isGraphAt_of_isIso (hg : A.IsIso (particleStructure θ) g) {S : Set M}
    (hS : A.IsSpacelikeSurface S) {z : M} (hzS : z ∈ S) (hz : z ∈ g.source) :
    ∃ f ρ, IsGraphAt g S z f ρ := by
  by_cases hzs : z ∈ A.sing
  · exact exists_isGraphAt_singular_gen (b := (g z).1) hS hzS hz
      (Prod.ext rfl ((mem_sing_iff_of_isIso hg hz).2 hzs)) (isStaticChart_of_isIso hg)
      (fun _ hy => mem_sing_iff_of_isIso hg hy) (isCurve_symm_graph_of_isIso hg)
  · exact exists_isGraphAt_regular (isStaticChart_of_isIso hg) hS hzS hz hzs

/-- **The relations of record over a static diamond** `D = {|t − t₀| < r − σ}` of the image are
`d ≤ t′ − t` and `d < t′ − t`, `d` the distance of `H_θ`. -/
theorem rel_iff_of_isIso (hg : A.IsIso (particleStructure θ) g) {C : Causal.Causality M}
    (hC : C.toPrecausality = A.precausality) {t₀ r : ℝ}
    (hD : ((StaticGraph.staticDiamond (apex : SphHemiCone θ) t₀ r : TopologicalSpace.Opens _) :
      Set (ℝ × SphHemiCone θ)) ⊆ g.target)
    {V : TopologicalSpace.Opens M}
    (hV : (V : Set M) = g.source ∩ g ⁻¹' ((StaticGraph.staticDiamond (apex : SphHemiCone θ) t₀ r : TopologicalSpace.Opens _) :
      Set (ℝ × SphHemiCone θ)))
    {y y' : M} (hy : y ∈ V) (hy' : y' ∈ V) :
    (C.le V y y' ↔ dist (g y).2 (g y').2 ≤ (g y').1 - (g y).1) ∧
      (C.lt V y y' ↔ dist (g y).2 (g y').2 < (g y').1 - (g y).1) := by
  have hVs : ∀ w ∈ V, w ∈ g.source ∧ g w ∈ StaticGraph.staticDiamond apex t₀ r := fun w hw => by
    rw [← SetLike.mem_coe, hV] at hw; exact hw
  have himg : Causal.chartImage g V = StaticGraph.staticDiamond apex t₀ r := by
    apply SetLike.coe_injective
    rw [Causal.coe_chartImage, hV]
    ext p
    constructor
    · rintro ⟨w, ⟨-, -, hw⟩, rfl⟩; exact hw
    · intro hp
      exact ⟨g.symm p, ⟨g.map_target (hD hp), g.map_target (hD hp), by
        rw [mem_preimage, g.right_inv (hD hp)]; exact hp⟩, g.right_inv (hD hp)⟩
  have h := (isStaticChart_of_isIso hg).iso C hC V (fun w hw => (hVs w hw).1) y hy y' hy'
  rw [himg] at h
  refine ⟨h.1.trans ⟨fun hle => Causal.staticCausality.le_top_iff.1
      ((Causal.staticCausality _).le_mono le_top hle), fun hd => ?_⟩,
    h.2.trans (StaticGraph.staticDiamond_lt_iff (hVs y hy).2 (hVs y' hy').2)⟩
  exact Causal.Causality.le_of_causallyConvexIn Causal.staticCausality.causallyArcConnected
    (StaticDomainCausal.staticDomain_causallyConvexIn (StaticGraph.lipschitzWith_diamondBound _ _)
      (StaticGraph.lipschitzWith_diamondBound _ _)) subset_rfl (hVs y hy).2 (hVs y' hy').2
    (Causal.staticCausality.le_top_iff.2 hd)

/-- **The future and the past of record of a point of the line, over a diamond about it**, are
`{t − t₀ > σ}` and `{t₀ − t > σ}`. -/
theorem future_iff_of_isIso (hg : A.IsIso (particleStructure θ) g) {C : Causal.Causality M}
    (hC : C.toPrecausality = A.precausality) {t₀ r : ℝ}
    (hD : ((StaticGraph.staticDiamond (apex : SphHemiCone θ) t₀ r : TopologicalSpace.Opens _) :
      Set (ℝ × SphHemiCone θ)) ⊆ g.target)
    {V : TopologicalSpace.Opens M}
    (hV : (V : Set M) = g.source ∩ g ⁻¹' ((StaticGraph.staticDiamond (apex : SphHemiCone θ) t₀ r : TopologicalSpace.Opens _) :
      Set (ℝ × SphHemiCone θ)))
    {x : M} (hx : x ∈ V) (hgx : g x = (t₀, apex)) {y : M} (hy : y ∈ V) :
    (C.lt V x y ↔ rad (g y).2 < (g y).1 - t₀) ∧ (C.lt V y x ↔ rad (g y).2 < t₀ - (g y).1) := by
  have h1 := (rel_iff_of_isIso hg hC hD hV hx hy).2
  have h2 := (rel_iff_of_isIso hg hC hD hV hy hx).2
  rw [hgx] at h1 h2
  rw [dist_comm] at h2
  exact ⟨h1, h2⟩

/-- **At every point of the line in the source such a diamond exists**: an open `V ∋ x` of `M` on which
the future and the past of `x` for every Causality of record are `{t − t₀ > σ}` and `{t₀ − t > σ}`, and
the relations of any two points are those of `𝒫_θ`. -/
theorem exists_future_iff_of_isIso (hg : A.IsIso (particleStructure θ) g) {x : M} (hx : x ∈ g.source)
    {t₀ : ℝ} (hgx : g x = (t₀, apex)) : ∃ r > 0, ∃ V : TopologicalSpace.Opens M, x ∈ V ∧
      g '' V = ((StaticGraph.staticDiamond (apex : SphHemiCone θ) t₀ r : TopologicalSpace.Opens _) :
        Set (ℝ × SphHemiCone θ)) ∧ (V : Set M) ⊆ g.source ∧
      ∀ C : Causal.Causality M, C.toPrecausality = A.precausality →
        (∀ y ∈ V, (C.lt V x y ↔ rad (g y).2 < (g y).1 - t₀) ∧
          (C.lt V y x ↔ rad (g y).2 < t₀ - (g y).1)) ∧
        ∀ y ∈ V, ∀ y' ∈ V, (C.le V y y' ↔ dist (g y).2 (g y').2 ≤ (g y').1 - (g y).1) ∧
          (C.lt V y y' ↔ dist (g y).2 (g y').2 < (g y').1 - (g y).1) := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (g.open_target.mem_nhds (hgx ▸ g.map_source hx))
  have hD : ((StaticGraph.staticDiamond (apex : SphHemiCone θ) t₀ r : TopologicalSpace.Opens _) :
      Set (ℝ × SphHemiCone θ)) ⊆ g.target := fun p hp => hb <| by
    rw [SetLike.mem_coe, StaticGraph.mem_staticDiamond] at hp
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, dist_comm p.2]
    exact max_lt (by linarith [dist_nonneg (x := (apex : SphHemiCone θ)) (y := p.2)])
      (by linarith [abs_nonneg (p.1 - t₀)])
  set V : TopologicalSpace.Opens M :=
    ⟨_, g.isOpen_inter_preimage (StaticGraph.staticDiamond (apex : SphHemiCone θ) t₀ r).isOpen⟩
  have hxV : x ∈ V := ⟨hx, by
    show g x ∈ StaticGraph.staticDiamond (apex : SphHemiCone θ) t₀ r
    rw [hgx, StaticGraph.mem_staticDiamond]; simpa using hr⟩
  refine ⟨r, hr, V, hxV, ?_, fun y hy => hy.1, fun C hC =>
    ⟨fun y hy => future_iff_of_isIso hg hC hD rfl hxV hgx hy,
      fun y hy y' hy' => rel_iff_of_isIso hg hC hD rfl hy hy'⟩⟩
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy.2
  · intro hp
    exact ⟨g.symm p, ⟨g.map_target (hD hp), by
      rw [mem_preimage, g.right_inv (hD hp)]; exact hp⟩, g.right_inv (hD hp)⟩

/-- **On subsets, « isometric » of DEC-335 (a)**: an isomorphism of record restricted to any subset `K` of
its source is an embedding of record of `K`. Applied to `ψ.symm`, the same for the inverse. -/
theorem isEmbeddingOn_of_isIso {κ : ℝ} {A : SingularKStructure κ M} {B : SingularKStructure κ N}
    {ψ : OpenPartialHomeomorph M N} (hψ : A.IsIso B ψ) {K : Set M} (hK : K ⊆ ψ.source) :
    IsEmbeddingOn A K B fun z => ψ z := by
  refine ⟨?_, fun z => hψ.1 z (hK z.2), fun p a ha hpa c hc hpc => ?_⟩
  · exact ψ.isOpenEmbedding_restrict.isEmbedding.comp (IsEmbedding.inclusion hK)
  · obtain ⟨e, he⟩ := hψ.2 p (hK p.2) (SurgeryKey.notMem_sing_of_mem_source ha hpa) a ha hpa c hc hpc
    exact ⟨e, continuous_subtype_val.continuousAt.eventually he⟩

/-- **An embedding of record of a subset, followed by an isomorphism of record** `ψ` defined on its image.
`GX.SurgeryKey.IsEmbeddingOn.comp` asks `ψ` to be defined everywhere; `g.symm` is not. -/
theorem isEmbeddingOn_comp_isIso {κ : ℝ} {P : Type*} [TopologicalSpace P] {A : SingularKStructure κ M}
    {B : SingularKStructure κ N} {D : SingularKStructure κ P} {K : Set M} {Φ : K → N}
    (h : IsEmbeddingOn A K B Φ) {ψ : OpenPartialHomeomorph N P} (hψ : B.IsIso D ψ)
    (hΦ : ∀ z, Φ z ∈ ψ.source) : IsEmbeddingOn A K D fun z => ψ (Φ z) := by
  have hc : IsEmbedding fun z => (⟨Φ z, hΦ z⟩ : ψ.source) := by
    refine IsEmbedding.of_comp (h.embedding.continuous.subtype_mk _) continuous_subtype_val ?_
    exact h.embedding
  refine ⟨ψ.isOpenEmbedding_restrict.isEmbedding.comp hc, fun z => (hψ.1 _ (hΦ z)).trans (h.sing z),
    fun z e he hze e'' he'' hze'' => ?_⟩
  have hreg : Φ z ∉ B.sing := fun h3 =>
    SurgeryKey.notMem_sing_of_mem_source he hze ((h.sing z).1 h3)
  obtain ⟨e', he', hze'⟩ := B.exists_chart hreg
  obtain ⟨g₁, h1⟩ := h.reads z e he hze e' he' hze'
  obtain ⟨g₂, h2⟩ := hψ.2 _ (hΦ z) hreg e' he' hze' e'' he'' hze''
  refine ⟨g₂ * g₁, ?_⟩
  filter_upwards [h1, h.embedding.continuous.continuousAt.eventually h2] with y h3 h4
  rw [mul_smul, ← h3]; exact h4

/-- **The cone angle is determined by the chart**: if an isometry of record into `𝒫_θ` sends `x` to the
line, every vertex reading of `x` is time-like of cone angle `θ`. -/
theorem coneAngle_eq_of_isIso (hg : A.IsIso (particleStructure θ) g) {x : M} (hx : x ∈ g.source)
    (hxs : x ∈ A.sing) {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
    (h : A.IsSingLinePointVia x Δ) :
    C.coneAngle = θ ∧ Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) < 0 := by
  obtain ⟨L₀, _, C₀, hC₀, hθ₀, -⟩ := exists_elliptic_coneAngle (p := HS.pole 2)
    (minkQ_lt_zero_of_mem_hypPiece (b := true) HS.pole_mem_hypPlus) hθ.out
  obtain ⟨Δ₀⟩ := C₀.nonempty_devData
  obtain ⟨φ, h1, h2, h3⟩ := isSingLinePointVia_particle Δ₀ (hC₀ ▸ HS.pole_mem_hypPlus) hθ₀
    ((hg.1 x hx).2 hxs)
  have h4 : A.IsSingLinePointVia x Δ₀ :=
    ⟨g.trans φ, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, h1⟩, h2, hg.trans h3⟩
  obtain ⟨h5, h6⟩ := h.coneAngle_eq_of_timelike h4
    (hC₀ ▸ minkQ_lt_zero_of_mem_hypPiece (b := true) HS.pole_mem_hypPlus)
  exact ⟨h5.trans hθ₀, h6⟩

/-! ## 5. The chart at a point of a particle -/

/-- **A neighbourhood of a point `x` of a particle of cone angle `θ` is isometric, in the sense of
record, to a neighbourhood of any point `(t₀, apex)` of the line of `𝒫_θ`**, by a chart with source in
any given neighbourhood of `x`. `x` has a vertex reading `Δ` over a time-like point, in `ℍ²₊` or `ℍ²₋`,
of cone angle `θ`. -/
theorem exists_isIso_particle {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    {Δ : C.DevData} {x : M} (hv : A.IsSingLinePointVia x Δ)
    (hp : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) < 0) (hC : C.coneAngle = θ) {O : Set M}
    (hO : O ∈ 𝓝 x) (t₀ : ℝ) : ∃ g : OpenPartialHomeomorph M (ParticleSpace θ),
      x ∈ g.source ∧ g.source ⊆ O ∧ g x = (t₀, apex) ∧ A.IsIso (particleStructure θ) g := by
  subst hC
  obtain ⟨φ, hxφ, hφO, hφ⟩ := hv
  haveI := C.nonempty
  obtain ⟨P⟩ := Δ.nonempty_pushAngle hp
  obtain ⟨ε₀, hε₀, hgood⟩ := P.exists_lineStatic_radius'
  obtain ⟨h, hT, -⟩ := hgood ε₀ le_rfl
  have hb : φ x ∈ (Susp.ball ε₀ : Set (Susp (BiSusp L))) := Susp.O_subset_ball hε₀ hφO
  have h1 := (hφ.trans (isIso_lineStaticChart P h hT)).trans (isIso_timeShift t₀)
  refine ⟨_, ?_, ?_, ?_, h1.restrOpen isOpen_interior (s := interior O)⟩
  · refine ⟨?_, mem_interior_iff_mem_nhds.2 hO⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    exact ⟨⟨hxφ, hb⟩, trivial⟩
  · exact fun y hy => interior_subset hy.2
  · show SurgeryKey.timeShift C.coneAngle t₀ (P.lineStaticChart h hT (φ x)) = _
    rw [P.lineStaticChart_apply h hT hb, P.lineStaticHomeo_of_mem_O h hT ⟨φ x, hb⟩ hφO,
      SurgeryKey.timeShift_apply, zero_add]

/-- **The model of a particle as a static chart.** `A` a particle structure at κ = −1, `x` a singular
point, `O` a neighbourhood of `x`, `t₀` a time. There are one `θ > 0`, the cone angle of every vertex
reading of `x`, and a chart `g` at `x`, source in `O`, `g x = (t₀, apex)`, which is
an isometry of record onto an open part of `𝒫_θ`; a static chart about the line (hence a
`Causal.ChartIso` onto the static causality from every Causality of record); whose singular points are
those over the apex; and in which every space-like surface of record is a strict graph at each of its
points. -/
theorem exists_particleChart (hA : A.IsParticleStructure) {x : M} (hx : x ∈ A.sing) {O : Set M}
    (hO : O ∈ 𝓝 x) (t₀ : ℝ) :
    ∃ (θ : ℝ) (_ : Fact (0 < θ)) (g : OpenPartialHomeomorph M (ParticleSpace θ)),
      (∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
        A.IsSingLinePointVia x Δ → C.coneAngle = θ) ∧
      x ∈ g.source ∧ g.source ⊆ O ∧ g x = (t₀, apex) ∧ A.IsIso (particleStructure θ) g ∧
      IsStaticChart A g apex (tanRad θ) 0 ∧ (∀ y ∈ g.source, (g y).2 = apex ↔ y ∈ A.sing) ∧
      ∀ S, A.IsSpacelikeSurface S → ∀ z ∈ S, z ∈ g.source → ∃ f ρ, IsGraphAt g S z f ρ := by
  obtain ⟨L, _, C, Δ, hv, hp⟩ := hA x hx
  haveI hα : Fact (0 < C.coneAngle) := ⟨C.coneAngle_pos_of_timelike hp⟩
  obtain ⟨g, h1, h2, h3, h4⟩ := exists_isIso_particle hv hp rfl hO t₀
  exact ⟨C.coneAngle, hα, g, fun L' _ C' Δ' h' => (coneAngle_eq_of_isIso h4 h1 hx h').1, h1, h2, h3, h4,
    isStaticChart_of_isIso h4, fun y hy => mem_sing_iff_of_isIso h4 hy,
    fun S hS z hzS hz => exists_isGraphAt_of_isIso h4 hS hzS hz⟩

/-- **The push boxes start from this chart**: `M` Hausdorff, `g` any isometry of record into `𝒫_θ` that
sends `x` to the line, `S ∋ x` a space-like surface of record. There is a push box at `x` in the chart
`g`, whose base has polar coordinates about the foot of `x`. -/
theorem exists_isPushBox_of_isIso [T2Space M] (hA : A.IsParticleStructure)
    (hg : A.IsIso (particleStructure θ) g) {S O : Set M} (hS : A.IsSpacelikeSurface S) {x : M}
    (hO : O ∈ 𝓝 x) (hx : x ∈ g.source) (hxs : x ∈ A.sing) (hxS : x ∈ S) :
    CylindricalCaps.IsPolarAt (g x).2 ∧ ∃ β K G V δ₀ h,
      IsPushBox A O g (g x).2 (tanRad θ) 0 β K G V δ₀ h ∧ x ∈ V ∧ S ∩ K ⊆ G := by
  have ha := (mem_sing_iff_of_isIso hg hx).2 hxs
  haveI := SphHemiCone.locallyCompactSpace (α := θ)
  exact ⟨ha ▸ CylindricalCaps.isPolarAt_apex, exists_isPushBox_of_graph hA hS hO hx hxS
    (by rw [ha]; exact isStaticChart_of_isIso hg)
    fun S' hS' z hz hze _ => exists_isGraphAt_of_isIso hg hS' hz hze⟩

end Transport

/-! ## 6. An instance -/

/-- **Instance**, all the hypotheses at once: the Fuchsian spacetime `M` of the double of the
hyperbolic triangle of angles `π/4`, Hausdorff, its Causality of record `C`, its compact Cauchy surface
`S = {t = 0}`, a point `x` of `S` on a particle of cone angle `π/2`; the chart `g` at `x` into
`𝒫_{π/2}`, the graph of `S`, and a push box in `g`. -/
theorem exists_particleChart_instance : haveI : Fact (0 < Real.pi / 2) := ⟨by positivity⟩
    ∃ (S₀ : Type) (_ : TopologicalSpace S₀) (A : SingularKStructure (-1) (ℝ × S₀))
      (C : Causal.Causality (ℝ × S₀)) (S : Set (ℝ × S₀)) (x : ℝ × S₀)
      (g : OpenPartialHomeomorph (ℝ × S₀) (ParticleSpace (Real.pi / 2))),
      T2Space (ℝ × S₀) ∧ A.IsParticleStructure ∧ A.IsCauchySurfaceFor C S ∧ x ∈ S ∧ x ∈ A.sing ∧
      x ∈ g.source ∧ g x = (0, apex) ∧ A.IsIso (particleStructure (Real.pi / 2)) g ∧
      IsStaticChart A g apex (tanRad (Real.pi / 2)) 0 ∧ (∃ f ρ, IsGraphAt g S x f ρ) ∧
      ∃ β K G V δ₀ h, IsPushBox A univ g (g x).2 (tanRad (Real.pi / 2)) 0 β K G V δ₀ h ∧ x ∈ V ∧
        S ∩ K ⊆ G := by
  haveI : Fact (0 < Real.pi / 2) := ⟨by positivity⟩
  obtain ⟨t, ht⟩ := exists_hypTriangle (fun _ => Real.pi / 4) (fun _ => by positivity)
    (by linarith [Real.pi_pos])
  obtain ⟨-, -, -, hsing, -, -, -, hC⟩ := t.fuchsK_cauchyClass
  have hrec := t.coneStructure.toPrecausality_staticCausality t.isConeMetric
  have hCS := ((hC _ hrec).2.2.2.1 0).1
  have hx : ((0 : ℝ), t.vertex 0) ∈ t.coneStructure.fuchsK.sing := by
    rw [hsing]; exact ⟨trivial, 0, rfl⟩
  have hA := t.fuchsK_isParticleStructure
  obtain ⟨L, _, K, Δ, hv, hp⟩ := hA _ hx
  haveI h2 : Fact (0 < 2 * t.α 0) := ⟨by rw [ht]; positivity⟩
  obtain ⟨c1, c2, c3⟩ := t.isConePoint_vertex 0
  have hang : K.coneAngle = Real.pi / 2 :=
    (t.coneStructure.fuchsK_coneAngle c1 c2 c3 0 hv).2.trans (by rw [ht]; ring)
  obtain ⟨g, h3, -, h4, h5⟩ := exists_isIso_particle hv hp hang univ_mem 0
  refine ⟨t.HypDouble, inferInstance, t.coneStructure.fuchsK, _, {x | x.1 = 0}, (0, t.vertex 0), g,
    inferInstance, hA, hCS, rfl, hx, h3, h4, h5, isStaticChart_of_isIso h5,
    exists_isGraphAt_of_isIso h5 hCS.2.1 rfl h3,
    (exists_isPushBox_of_isIso hA h5 hCS.2.1 univ_mem h3 hx rfl).2⟩

end GX.ParticleChart
