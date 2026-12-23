import GX.Lorentz.FuchsianCausality
import GX.Lorentz.StaticDomainCauchy
import GX.BBS.AdSSlice
import GX.BBS.CauchySurface

/-!
# BBS § 7.1, the levels `{s₀} × S` of `M(S)` are Cauchy surfaces of record: for a hyperbolic cone structure `Σ` on a complete geodesic `S` with a compatible metric, every level is a lean-causal Cauchy surface of `staticCausality S`, a space-like surface of record of `M(S)` (`C¹` space-like by an explicit computation), hence a Cauchy surface of record for every Causality of record; at a cone point, read in the static chart of the line, it is the graph of a function of the distance to the line, invariant under the rotations about the line

Target `T-bbs-s7-fuchsian-levels` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N45 § 5, N46 § 4; DEC-213, DEC-214, DEC-288 (c), DEC-289, DEC-290). No
ledger label of `colI_v1.tex` is certified here and nothing is marked: this is DEC-288 (c)'s
reading of « Level surfaces $S\times\{t\}$ are orthogonal to the singular locus » (l.2806–2807), a
step of `bbslem:spacetime_particle_corresponding_singular` (l.2802–2840) under the readings of
record. **0 `sorry`**, standard axioms only; imports strict modules only.

> Level surfaces $S\times\{t\}$ are orthogonal to the singular locus. (l.2806–2807)
>
> (c) « orthogonal to the singular locus » (the κ-layer carrying no metric, DEC-262 (b)) is read:
> the levels {s = const} are space-like surfaces and Cauchy surfaces of record, and in the static
> chart at a line point they are graphs invariant under the rotations about the line (DEC-288)
>
> « complete » is stated in Lean as [CompleteSpace S] [Causal.GeodesicSpace S] (and [ProperSpace S]
> where lean-causal's global hyperbolicity is used) (DEC-289)

## Main declarations

* **(i) Static, model-free.** `GX.staticCausality_isCauchySurface_level`: in the static spacetime
  `ℝ × X` over a complete geodesic metric space `X`, every level `{t = c}` is a Cauchy surface
  (`Causal.Causality.IsCauchySurface`): the tail argument of `GX.isCauchySurfaceOn_staticDomain`
  with no domain bound; no properness.
* **(ii) Space-like surface of record.** `GX.UnorientedHypConeStructure.fuchsK_isSpacelikeC1_level`
  (the `C¹` clause, on the unoriented layer, either sheet: in the chart `F ∘ (id × e)` the level is
  `u ↦ F(s₀, (±√(1 + |u|²), 0, u))`, whose differential has `kMetric = (|v|² − ⟨u, v⟩²/(1 + |u|²)) /
  cosh² s₀ > 0`); on the record layer `GX.HypConeStructure.toPrecausality_staticCausality`,
  `…staticLe_of_isCurve` (a causal curve of record is a static causal curve),
  `…fuchsK_isAcausal_level`, `…fuchsK_isEdgeless_level`, **`…fuchsK_isSpacelikeSurface_level`**.
* **(iii) Cauchy surfaces of record.** **`GX.HypConeStructure.isCauchySurfaceFor_level`** (every
  Causality `C` of record, every level), `…isCauchySurfaceFor_level_adsParticleCausality` (the § 6
  Causality), `…isGloballyHyperbolic_fuchsK` (`bbsdef:singular_ads_spacetime_globally` for `M(S)`,
  with completeness and no properness).
* **(iv) At a cone point.** `GX.fuchsLevelTime s σ = fuchsTime s (arsinh (tan σ · cosh s))` (the
  time of the level `s` above the point at distance `σ` from the line, `= arctan (sinh s / cosh r)`,
  `r` the hyperbolic radius); `GX.fuchsMap_image_level` (the Fuchsian chart sends the level `s` onto
  the whole graph `{τ = fuchsLevelTime s (rad q)}`), `GX.SphHemiCone.rotate` (the rotations of
  `SphHemiCone α` about the apex, isometries keeping `rad`), `GX.mem_fuchsLevelGraph_rotate`
  (the graph is rotation invariant); in the chart of a cone line of the model,
  `…PushAngle.lineStaticChart_fuchsLineChart_level` (the level read in the static chart of the line
  is the graph shifted by `τ₀ = arctan (sinh s₀)`), `…image_fuchsLineChart_level` (the image is the
  shifted graph inside the window); `GX.UnorientedHypConeStructure.exists_cone_level_graph` (at a
  cone point of any `Σ`, through `id × φ`, the isomorphism onto `e(𝔢(L))` with `L` of the cone angle).
* **Instances.** `GX.HypPlaneCone.fuchsK_selfConeStructure_levels` (`M(HypPlaneCone θ)`, every
  `θ > 0`, every level, the § 6 Causality, the level meeting the cone line, global hyperbolicity);
  `GX.exists_fuchsLineChart_level` (the model chart's hypotheses inhabited for every `θ > 0`, `s₀`,
  with `(s₀, apex) ↦ (0, apex)` and the windowed graph). Helper: `GX.kMetric_neg_one_smul`.

## Hypothesis checklist

| the target (DEC-288 (c), N45 § 5) | here |
|---|---|
| `A : HypConeStructure S` of record (upper, DEC-290) | ✓ carried; the `C¹` clause on the unoriented layer (⚠ weakened) |
| « complete » = `[CompleteSpace S] [Causal.GeodesicSpace S]` (DEC-289) | ✓ carried; no `ProperSpace` |
| `A.IsConeMetric` | ✓ carried (for the identification `C = staticCausality S`) |
| (i) Cauchy surface of `staticCausality S` | ✓ every level |
| (ii) `IsSpacelikeSurface` | ✓ every level; `C¹` by the explicit computation, not by `adsSlice` |
| (iii) `IsCauchySurfaceFor C` for every `C` of record, and for `adsParticleCausality` | ✓ |
| (iv) graph `τ = arctan(sinh s₀ / cosh r)` shifted by `τ₀`, rotation invariant | ✓ in the chart `fuchsLineChart` read by `lineStaticChart` |
| instance `M(HypPlaneCone θ)`, every level, every `θ > 0` | ✓ |

## SCOPE (disclosed)

* **(0) At a cone point of a general `Σ`** `exists_cone_level_graph` proves the inclusion of the level
  (inside the chart's source) in the shifted graph; the equality « window ∩ graph » is proved for
  the model chart only (`image_fuchsLineChart_level`). That inside the source of such a chart the level
  `s₀` is exactly the graph is in `GX.UnorientedHypConeStructure.isLevelOrthogonalAt`
  (`GX.Lorentz.FuchsianPrinted`).

* **The metric `h`** is not used here: the κ-layer carries no metric (DEC-262 (b)), and « orthogonal » is
  read as DEC-288 (c) rules. In `GX.Lorentz.FuchsianPrinted`: `h` as the pull-back of the metric of `AdS₃` by the
  normal evolution at the points of `S_n`; every level a space-like surface of record for every
  `UnorientedHypConeStructure`, with no metric on `S`; the zero derivative of `fuchsLevelTime s` at `0`.
* **Rotation invariance** is proved for the graph in the whole `ℝ × SphHemiCone θ` (the image of the
  level by the global Fuchsian chart); the window `staticWin ε` of the line static chart is not
  shown rotation invariant, so the windowed image is stated as « shifted graph ∩ window ».

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Real NNReal

namespace GX

/-! ## 1. The static levels over a complete space are Cauchy surfaces -/

section Static

variable {X : Type*} [MetricSpace X] [Causal.GeodesicSpace X]

/-- **Every level `{t = c}` of the static spacetime over a complete geodesic space is a Cauchy
surface** (lean-causal's `IsCauchySurface`: every inextensible causal curve meets it exactly once). -/
theorem staticCausality_isCauchySurface_level [CompleteSpace X] (c : ℝ) :
    (Causal.staticCausality X).IsCauchySurface {p | p.1 = c} := by
  intro I γ hγ
  obtain ⟨hpi, hfi⟩ := Causal.Causality.inextensible_iff.1 hγ
  have hle : ∀ {s s' : ℝ}, s ∈ I → s' ∈ I → s ≤ s' →
      dist (γ s).2 (γ s').2 ≤ (γ s').1 - (γ s).1 :=
    fun hs hs' h => Causal.staticLe.dist_le (hγ.1.le_of_le hs hs' h)
  -- some time is `≥ c`: otherwise the curve converges at its future end
  have hup : ∃ s ∈ I, c ≤ (γ s).1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₀, hs₀⟩ := hγ.1.nonempty
    obtain ⟨hd, hsub, htan, -, hfut⟩ := hfi.1.arctanReparam
    exact hfi.2 (hfut (staticCausality_futureExtensible_of_tail hd
      ⟨π / 2, fun u hu => (hsub hu).2.le⟩ (B := c) (fun u hu => (hcon _ (htan u hu)).le)
      (K := univ) complete_univ (F := univ) isClosed_univ (subset_univ _)
      (u₁ := Real.arctan s₀) ⟨s₀, hs₀, rfl⟩ fun _ _ _ => ⟨mem_univ _, mem_univ _⟩))
  -- some time is `≤ c`: otherwise the curve converges at its past end
  have hdown : ∃ s ∈ I, (γ s).1 ≤ c := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₀, hs₀⟩ := hγ.1.nonempty
    obtain ⟨hd, hsub, htan, hpast, -⟩ := hpi.1.arctanReparam
    exact hpi.2 (hpast (staticCausality_pastExtensible_of_tail hd
      ⟨-(π / 2), fun u hu => (hsub hu).1.le⟩ (A := c) (fun u hu => (hcon _ (htan u hu)).le)
      (K := univ) complete_univ (F := univ) isClosed_univ (subset_univ _)
      (u₁ := Real.arctan s₀) ⟨s₀, hs₀, rfl⟩ fun _ _ _ => ⟨mem_univ _, mem_univ _⟩))
  obtain ⟨s₂, hs₂, h₂⟩ := hup
  obtain ⟨s₁, hs₁, h₁⟩ := hdown
  have huniq : ∀ s ∈ I, ∀ s' ∈ I, (γ s).1 = c → (γ s').1 = c → γ s = γ s' := by
    intro s hs s' hs' h h'
    rcases le_total s s' with hss | hss
    · exact Causal.staticLe.eq_of_fst_eq (hγ.1.le_of_le hs hs' hss) (h.trans h'.symm)
    · exact (Causal.staticLe.eq_of_fst_eq (hγ.1.le_of_le hs' hs hss) (h'.trans h.symm)).symm
  have hex : ∃ s ∈ I, (γ s).1 = c := by
    rcases le_total s₁ s₂ with h12 | h12
    · have hsub : Icc s₁ s₂ ⊆ I := hγ.1.ordConnected.out hs₁ hs₂
      have hcont : ContinuousOn (fun s => (γ s).1) (Icc s₁ s₂) :=
        continuous_fst.comp_continuousOn (hγ.1.continuousOn_Icc hs₁ hs₂)
      obtain ⟨s, hs, hst⟩ := intermediate_value_Icc h12 hcont ⟨h₁, h₂⟩
      exact ⟨s, hsub hs, hst⟩
    · have := hle hs₂ hs₁ h12
      have h0 := dist_nonneg (x := (γ s₂).2) (y := (γ s₁).2)
      exact ⟨s₁, hs₁, le_antisymm h₁ (by linarith)⟩
  obtain ⟨s, hs, hsc⟩ := hex
  refine ⟨γ s, ⟨⟨s, hs, rfl⟩, hsc⟩, ?_⟩
  rintro _ ⟨⟨s', hs', rfl⟩, hs'c⟩
  exact huniq s' hs' s hs hs'c hsc

end Static

/-! ## 2. The `C¹` space-like clause of a level, on the unoriented layer -/

/-- `kMetric (−1)` is quadratic. -/
theorem kMetric_neg_one_smul (a : ℝ) (v : KAmb 2) :
    kMetric (-1) (a • v) = a ^ 2 * kMetric (-1) v := by
  simp only [kMetric, Causal.Flat.minkQ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

namespace UnorientedHypConeStructure

variable {S : Type*} [TopologicalSpace S] (A : UnorientedHypConeStructure S)

/-- **The regular part of every level `{s = c}` of `M(S)` is a `C¹` embedded space-like surface**,
in every chart of the atlas, on either sheet (no time orientation): in the chart `F ∘ (id × e)` the
level is `u ↦ F(c, (±√(1 + |u|²), 0, u))` over the open set of the sheet chart where `e` is defined;
its differential is `(cosh c)⁻¹ • dπ`, with `kMetric = (|v|² − ⟨u, v⟩²/(1 + |u|²)) / cosh² c > 0`. -/
theorem fuchsK_isSpacelikeC1_level (c : ℝ) :
    A.fuchsK.IsSpacelikeC1 ({p : ℝ × S | p.1 = c} ∩ A.fuchsK.singᶜ) := by
  rintro x ⟨hxc, -⟩ _ ⟨e, he, rfl⟩ hxe
  have hxc' : x.1 = c := hxc
  rw [fuchsKChart_source] at hxe
  have hz0 : ((e x.2 : HypSn) : KAmb 2).1 ≠ 0 := by
    have h1 := (mem_hypSnSet_iff.1 (e x.2).2).2
    intro h0
    rw [h0] at h1
    nlinarith [sq_nonneg ‖((e x.2 : HypSn) : KAmb 2).2.2‖]
  obtain ⟨c', hcos, hsin, hzσ⟩ : ∃ c' : ℝ, (Real.cos c' = 1 ∨ Real.cos c' = -1) ∧
      Real.sin c' = 0 ∧ 0 < Real.cos c' * ((e x.2 : HypSn) : KAmb 2).1 := by
    rcases hz0.lt_or_gt with hn | hp
    · exact ⟨π, Or.inr Real.cos_pi, Real.sin_pi, by rw [Real.cos_pi]; linarith⟩
    · exact ⟨0, Or.inl Real.cos_zero, Real.sin_zero, by rw [Real.cos_zero]; linarith⟩
  set k := hypSnSheetChart (Real.cos c') hcos with hk
  have hks : ∀ u, ((k.symm u : HypSn) : KAmb 2) = adsCoverMap (AdSCover.mk c' u) := by
    intro u
    show ((Real.cos c' * √(1 + ‖u‖ ^ 2), ((0 : ℝ), u)) : KAmb 2) = _
    simp only [adsCoverMap, adsRad, AdSCover.angle_mk, AdSCover.space_mk, hsin, mul_zero,
      mul_comm (Real.cos c')]
  have hkc : Continuous k.symm := continuousOn_univ.1 k.continuousOn_invFun
  set f : EuclideanSpace ℝ (Fin 2) → KAmb 2 :=
    fun u => normalEvolPt c (adsCoverMap (AdSCover.mk c' u)) with hf
  have hfd : ∀ u, HasFDerivAt f ((cosh c)⁻¹ • adsSliceDeriv c' u) u := fun u =>
    ((hasFDerivAt_adsCoverMap_mk c' u).add_const (sinh c • adsNormalVec)).const_smul (cosh c)⁻¹
  have hfc : ContDiff ℝ 1 f :=
    ((contDiff_adsCoverMap_mk c').add contDiff_const).const_smul (cosh c)⁻¹
  set V : Set (ℝ × S) := univ ×ˢ (e.source ∩ e ⁻¹' k.source) with hV
  have hVo : IsOpen V := isOpen_univ.prod (e.isOpen_inter_preimage k.open_source)
  have hxV : x ∈ V := ⟨trivial, hxe.2, hzσ⟩
  have hsrc : ∀ q ∈ e.source, q ∉ A.sing := fun q hq hqs => by
    have h : q ∈ support A.atlas := mem_support.2 ⟨e, he, hq⟩
    rw [A.support_eq] at h
    exact h hqs
  refine ⟨V, hVo.mem_nhds hxV, ?_, k.symm ⁻¹' e.target, e.open_target.preimage hkc, f,
    hfc.contDiffOn, ?_, ?_, ?_⟩
  · rw [fuchsKChart_source]
    exact prod_mono subset_rfl inter_subset_left
  · -- the inverse `q ↦ cosh c • q.2.2`
    have hinv : Function.LeftInverse (fun q : KAmb 2 => cosh c • q.2.2) f := by
      intro u
      simp only [hf, normalEvolPt_snd_snd, smul_smul, mul_inv_cancel₀ (cosh_pos c).ne', one_smul]
      rfl
    exact (Function.LeftInverse.isEmbedding hinv
      (continuous_const.smul (continuous_snd.comp continuous_snd)) hfc.continuous).comp
      Topology.IsEmbedding.subtypeVal
  · ext q
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : (k.symm u : HypSn) ∈ e.target := hu
      refine ⟨(c, e.symm (k.symm u)), ⟨⟨rfl, ?_⟩, trivial, e.map_target hu', ?_⟩, ?_⟩
      · rintro ⟨-, hs⟩
        exact hsrc _ (e.map_target hu') hs
      · show e (e.symm (k.symm u)) ∈ k.source
        rw [e.right_inv hu']
        exact k.map_target (mem_univ u)
      · show ((normalEvol (c, e (e.symm (k.symm u))) : kModel (-1) 2) : KAmb 2) = _
        rw [e.right_inv hu']
        show normalEvolPt c _ = _
        rw [hks]
    · rintro ⟨y, ⟨⟨hyc, -⟩, -, hy, hyk⟩, rfl⟩
      have hyc' : y.1 = c := hyc
      refine ⟨k (e y.2), ?_, ?_⟩
      · show (k.symm (k (e y.2)) : HypSn) ∈ e.target
        rw [k.left_inv hyk]
        exact e.map_source hy
      · show normalEvolPt c (adsCoverMap (AdSCover.mk c' (k (e y.2)))) =
          ((normalEvol (y.1, e y.2) : kModel (-1) 2) : KAmb 2)
        rw [← hks, k.left_inv hyk, hyc']
        rfl
  · intro u _ v hv
    rw [(hfd u).fderiv, smul_apply, kMetric_neg_one_smul]
    exact mul_pos (pow_pos (inv_pos.2 (cosh_pos c)) 2) (kMetric_adsSliceDeriv_pos c' u hv)

end UnorientedHypConeStructure

/-! ## 3. The levels are Cauchy surfaces of record -/

namespace HypConeStructure

variable {S : Type*} [MetricSpace S] [Causal.GeodesicSpace S] (A : HypConeStructure S)

/-- **The static causality extends the precausality of record of `M(S)`** (it is the § 6 Causality,
`adsParticleCausality_fuchsK`). -/
theorem toPrecausality_staticCausality (hM : A.IsConeMetric) :
    (Causal.staticCausality S).toPrecausality = A.fuchsK.precausality := by
  have hA := A.fuchsK_isParticleStructure
  rw [← A.adsParticleCausality_fuchsK hM hA]
  exact A.fuchsK.adsParticleCausality_toPrecausality hA

/-- **A causal curve of record of `M(S)` is a static causal curve** between any two parameters
`0 ≤ u < v ≤ 1`. -/
theorem staticLe_of_isCurve (hM : A.IsConeMetric) {γ : ℝ → ℝ × S}
    (hγ : A.fuchsK.IsCurve (KLe (-1)) γ) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    Causal.staticLe (univ : Set (ℝ × S)) (γ u) (γ v) := by
  have hj : CurveJoin (A.fuchsK.IsCurve (KLe (-1)))
      ((⊤ : TopologicalSpace.Opens (ℝ × S)) : Set (ℝ × S)) (γ u) (γ v) :=
    ⟨fun r => γ (u + (v - u) * r), hγ.comp_affine hu huv hv, fun _ _ => trivial, by simp,
      by simp⟩
  have hle : A.fuchsK.precausality.le ⊤ (γ u) (γ v) := Relation.TransGen.single hj
  rw [← A.toPrecausality_staticCausality hM] at hle
  exact hle

/-- **Every level is acausal for the causal curves of record.** -/
theorem fuchsK_isAcausal_level (hM : A.IsConeMetric) (c : ℝ) :
    A.fuchsK.IsAcausal {p : ℝ × S | p.1 = c} := by
  rintro γ hγ - h0 h1 ⟨s, hs, hne⟩
  apply hne
  have h1' : (γ 1).1 = c := h1
  have h0' : (γ 0).1 = c := h0
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]
  · have hle0 := A.staticLe_of_isCurve hM hγ le_rfl h hs.2
    have ht1 : (γ s).1 ≤ c := by
      rcases hs.2.eq_or_lt with h' | h'
      · rw [h']; exact h1'.le
      · exact (A.staticLe_of_isCurve hM hγ h.le h' le_rfl).1.trans h1'.le
    exact (hle0.eq_of_fst_eq (by linarith [hle0.1])).symm

/-- **Every level is edgeless** (with the neighbourhood all of `ℝ × S` at every point). -/
theorem fuchsK_isEdgeless_level (hM : A.IsConeMetric) (c : ℝ) :
    A.fuchsK.IsEdgeless {p : ℝ × S | p.1 = c} := by
  have hac := A.fuchsK_isAcausal_level hM c
  refine ⟨IsAchronalFor.isLocallyAchronalFor hac.isAchronal, fun x hx => ⟨univ, univ_mem, ?_⟩⟩
  rintro γ hγ - ⟨δ, hδ, -, hδ0, hδ1⟩ ⟨η, hη, -, hη0, hη1⟩
  have hx' : x.1 = c := hx
  have ha : (γ 0).1 ≤ c := by
    have := (A.staticLe_of_isCurve hM (hδ.mono fun _ _ h => KLt.kle h) le_rfl zero_lt_one
      le_rfl).1
    rw [hδ0, hδ1, hx'] at this
    exact this
  have hb : c ≤ (γ 1).1 := by
    have := (A.staticLe_of_isCurve hM (hη.mono fun _ _ h => KLt.kle h) le_rfl zero_lt_one
      le_rfl).1
    rw [hη0, hη1, hx'] at this
    exact this
  have hc : ContinuousOn (fun s => (γ s).1) (Icc 0 1) := continuous_fst.comp_continuousOn hγ.1
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc zero_le_one hc ⟨ha, hb⟩
  exact ⟨s, hs, hfs⟩

/-- **Every level is a space-like surface of record** (`bbsdef:space_like_surface_closed_edgeless`):
closed, edgeless, locally acausal, `C¹` space-like off the cone lines. -/
theorem fuchsK_isSpacelikeSurface_level (hM : A.IsConeMetric) (c : ℝ) :
    A.fuchsK.IsSpacelikeSurface {p : ℝ × S | p.1 = c} :=
  ⟨isClosed_eq continuous_fst continuous_const, A.fuchsK_isEdgeless_level hM c,
    (A.fuchsK_isAcausal_level hM c).isLocallyAcausal,
    A.toUnorientedHypConeStructure.fuchsK_isSpacelikeC1_level c⟩

/-- **Every level is a Cauchy surface of record** (`IsCauchySurfaceFor`, DEC-269 (a)) of `M(S)`, for
every Causality `C` of record, `S` complete (DEC-289: no properness). -/
theorem isCauchySurfaceFor_level [CompleteSpace S] (hM : A.IsConeMetric)
    {C : Causal.Causality (ℝ × S)} (hC : C.toPrecausality = A.fuchsK.precausality) (c : ℝ) :
    A.fuchsK.IsCauchySurfaceFor C {p : ℝ × S | p.1 = c} := by
  have hCs := A.eq_staticCausality hM hC
  subst hCs
  exact ⟨hC, A.fuchsK_isSpacelikeSurface_level hM c, A.fuchsK_isAcausal_level hM c,
    staticCausality_isAcausal_slice c,
    fun x hx y hy => (staticCausality_slice_acausal_achronal ⊤ c hx hy).2,
    staticCausality_isCauchySurface_level c⟩

/-- **Every level is a Cauchy surface of record for the § 6 Causality of `M(S)`.** -/
theorem isCauchySurfaceFor_level_adsParticleCausality [CompleteSpace S] (hM : A.IsConeMetric)
    (c : ℝ) :
    A.fuchsK.IsCauchySurfaceFor (A.fuchsK.adsParticleCausality A.fuchsK_isParticleStructure)
      {p : ℝ × S | p.1 = c} :=
  A.isCauchySurfaceFor_level hM (A.fuchsK.adsParticleCausality_toPrecausality _) c

/-- **`M(S)` is globally hyperbolic** (`bbsdef:singular_ads_spacetime_globally`, l.2465) for a
complete `S`: no properness is needed for the existence of a Cauchy surface of record. -/
theorem isGloballyHyperbolic_fuchsK [CompleteSpace S] (hM : A.IsConeMetric) :
    A.fuchsK.IsGloballyHyperbolic :=
  ⟨_, _, A.isCauchySurfaceFor_level_adsParticleCausality hM 0⟩

end HypConeStructure

/-! ## 4. At a cone point: the level is a rotation-invariant graph -/

/-- **The time of the level `s` above the point at distance `σ` from the line**, in the Fuchsian
chart: `fuchsTime s r = arctan (sinh s / cosh r)` with `r = arsinh (tan σ · cosh s)` the hyperbolic
radius of the point whose spherical radius at time `s` is `σ` (`tan σ = sinh r / cosh s`). -/
def fuchsLevelTime (s σ : ℝ) : ℝ := fuchsTime s (arsinh (tan σ * cosh s))

/-- The level time at the spherical radius of `r` is the Fuchsian time `arctan (sinh s / cosh r)`. -/
theorem fuchsLevelTime_fuchsRad (s r : ℝ) : fuchsLevelTime s (fuchsRad s r) = fuchsTime s r := by
  rw [fuchsLevelTime, fuchsRad, tan_arctan, div_mul_cancel₀ _ (cosh_pos s).ne', arsinh_sinh]

/-- The closed form `arctan (sinh s / √(1 + tan² σ cosh² s))`. -/
theorem fuchsLevelTime_eq (s σ : ℝ) :
    fuchsLevelTime s σ = arctan (sinh s / √(1 + (tan σ * cosh s) ^ 2)) := by
  rw [fuchsLevelTime, fuchsTime, cosh_arsinh]

/-- On the line the level time is `τ₀ = arctan (sinh s)`. -/
theorem fuchsLevelTime_zero (s : ℝ) : fuchsLevelTime s 0 = arctan (sinh s) := by
  rw [fuchsLevelTime, tan_zero, zero_mul, arsinh_zero, fuchsTime, cosh_zero, div_one]

/-- **The graph** `{(τ, q) | τ = fuchsLevelTime s (rad q) − τ₀}` in `ℝ × SphHemiCone α`. -/
def fuchsLevelGraph (α s τ₀ : ℝ) : Set (ℝ × SphHemiCone α) :=
  {Y | Y.1 = fuchsLevelTime s (SphHemiCone.rad Y.2) - τ₀}

/-- **The Fuchsian chart sends the level `s` onto the whole graph** of `fuchsLevelTime s ∘ rad`. -/
theorem fuchsMap_image_level {α : ℝ} (s : ℝ) :
    fuchsMap α '' {p : ℝ × HypPlaneCone α | p.1 = s} = fuchsLevelGraph α s 0 := by
  ext ⟨τ, y⟩
  constructor
  · rintro ⟨⟨s', x⟩, hs, he⟩
    simp only [mem_setOf_eq] at hs
    subst hs
    simp only [fuchsMap, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    show _ = _
    rw [rad_fuchsSpace, fuchsLevelTime_fuchsRad, sub_zero]
  · intro hY
    have hτ : τ = fuchsLevelTime s (SphHemiCone.rad y) := by
      have := hY; simp only [fuchsLevelGraph, mem_setOf_eq, sub_zero] at this; exact this
    obtain ⟨q, rfl⟩ := SphHemiCone.mk_surjective y
    rw [SphHemiCone.rad_mk] at hτ
    have htan : 0 ≤ tan q.σ := tan_nonneg_of_nonneg_of_le_pi_div_two q.σ_nonneg q.σ_lt.le
    have hr : 0 ≤ arsinh (tan q.σ * cosh s) :=
      arsinh_nonneg_iff.2 (mul_nonneg htan (cosh_pos s).le)
    refine ⟨(s, HypPlaneCone.mk ⟨arsinh (tan q.σ * cosh s), q.θ, hr⟩), rfl, ?_⟩
    simp only [fuchsMap, HypPlaneCone.rad_mk, fuchsSpace_mk]
    refine Prod.ext hτ.symm ?_
    show SphHemiCone.mk _ = SphHemiCone.mk q
    congr 1
    refine SphHemiConePoint.ext ?_ rfl
    show fuchsRad s (arsinh (tan q.σ * cosh s)) = q.σ
    rw [fuchsRad, sinh_arsinh, mul_div_cancel_right₀ _ (cosh_pos s).ne',
      arctan_tan (by linarith [q.σ_nonneg, Real.pi_pos]) q.σ_lt]

namespace SphHemiCone

variable {α : ℝ}

/-- **The rotation of `SphHemiCone α` by `a` about the apex**: `(σ, θ) ↦ (σ, θ + a)`. -/
def rotate (a : AddCircle α) : SphHemiCone α → SphHemiCone α :=
  SeparationQuotient.lift (fun p => mk ⟨p.σ, p.θ + a, p.σ_nonneg, p.σ_lt⟩) fun p q h => by
    have h' : dist p q = 0 := Metric.inseparable_iff.1 h
    refine mk_eq_mk_iff.2 ?_
    rw [SphHemiConePoint.dist_def] at h' ⊢
    simpa only [angDist, add_sub_add_right_eq_sub] using h'

theorem rotate_mk (a : AddCircle α) (p : SphHemiConePoint α) :
    rotate a (mk p) = mk ⟨p.σ, p.θ + a, p.σ_nonneg, p.σ_lt⟩ := rfl

/-- **A rotation is an isometry.** -/
theorem dist_rotate (a : AddCircle α) (x y : SphHemiCone α) :
    dist (rotate a x) (rotate a y) = dist x y := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  obtain ⟨q, rfl⟩ := mk_surjective y
  rw [rotate_mk, rotate_mk, dist_mk, dist_mk, SphHemiConePoint.dist_def,
    SphHemiConePoint.dist_def]
  simp only [angDist, add_sub_add_right_eq_sub]

/-- **A rotation keeps the distance to the apex.** -/
theorem rad_rotate (a : AddCircle α) (x : SphHemiCone α) : rad (rotate a x) = rad x := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [rotate_mk, rad_mk, rad_mk]

end SphHemiCone

/-- **The graph is invariant under the rotations about the line.** -/
theorem mem_fuchsLevelGraph_rotate {α s τ₀ : ℝ} (a : AddCircle α) (Y : ℝ × SphHemiCone α) :
    (Y.1, SphHemiCone.rotate a Y.2) ∈ fuchsLevelGraph α s τ₀ ↔ Y ∈ fuchsLevelGraph α s τ₀ := by
  simp only [fuchsLevelGraph, mem_setOf_eq, SphHemiCone.rad_rotate]

namespace GammaLinkCircle.DevData.PushAngle

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} (P : Δ.PushAngle)
  {ε : ℝ≥0} (h : Topology.IsQuotientMap (P.lineCylMap ε)) (hT : ∀ x ∈ P.lineCylDom ε, |x.1| < 1)
  (s₀ : ℝ)

/-- **Read in the static chart of the line, a point of the level `s` is on the graph shifted by
`τ₀ = arctan (sinh s₀)`**, above its Fuchsian space point. -/
theorem lineStaticChart_fuchsLineChart_level {p : ℝ × HypPlaneCone C.coneAngle}
    (hp : p ∈ (P.fuchsLineChart h hT s₀).source) :
    P.lineStaticChart h hT (P.fuchsLineChart h hT s₀ p) ∈
        fuchsLevelGraph C.coneAngle p.1 (arctan (sinh s₀)) ∧
      (P.lineStaticChart h hT (P.fuchsLineChart h hT s₀ p)).2 = fuchsSpace p.1 p.2 := by
  rw [(P.lineStaticChart_fuchsLineChart h hT s₀ hp).2]
  refine ⟨?_, rfl⟩
  show _ = _
  simp only [fuchsMap]
  rw [rad_fuchsSpace, fuchsLevelTime_fuchsRad, sub_eq_add_neg]

/-- **In the static chart of the line, the level `s` is the shifted graph inside the window**. -/
theorem image_fuchsLineChart_level (s : ℝ) :
    P.lineStaticChart h hT '' (P.fuchsLineChart h hT s₀ ''
        ((P.fuchsLineChart h hT s₀).source ∩ {p | p.1 = s})) =
      P.staticWin ε ∩ fuchsLevelGraph C.coneAngle s (arctan (sinh s₀)) := by
  ext Y
  constructor
  · rintro ⟨_, ⟨p, ⟨hp, hps⟩, rfl⟩, rfl⟩
    have hps' : p.1 = s := hps
    refine ⟨?_, ?_⟩
    · rw [← P.lineStaticChart_target h hT]
      exact (P.lineStaticChart h hT).map_source (P.lineStaticChart_fuchsLineChart h hT s₀ hp).1
    · rw [← hps']
      exact (P.lineStaticChart_fuchsLineChart_level h hT s₀ hp).1
  · rintro ⟨hW, hG⟩
    have hG' : (Y.1 + arctan (sinh s₀), Y.2) ∈ fuchsLevelGraph C.coneAngle s 0 := by
      have : Y.1 = _ := hG
      show _ = _
      rw [this, sub_zero, sub_add_cancel]
    rw [← fuchsMap_image_level] at hG'
    obtain ⟨p, hps, hpY⟩ := hG'
    have hY : ((fuchsMap C.coneAngle p).1 + -arctan (sinh s₀), (fuchsMap C.coneAngle p).2) = Y := by
      rw [hpY]; simp
    have hp : p ∈ (P.fuchsLineChart h hT s₀).source := by
      rw [mem_fuchsLineChart_source, hY]; exact hW
    refine ⟨_, ⟨p, ⟨hp, hps⟩, rfl⟩, ?_⟩
    rw [(P.lineStaticChart_fuchsLineChart h hT s₀ hp).2, hY]

end GammaLinkCircle.DevData.PushAngle

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

namespace UnorientedHypConeStructure

variable {S : Type*} [TopologicalSpace S] (A : UnorientedHypConeStructure S)

/-- **At a cone point of any `Σ`, the levels read in the static chart of the line are the shifted
graphs, invariant under the rotations about the line**: at a cone point `p`, for every time `s₀`,
there are a time-like circle `L` of the cone angle of `p`, angle data and a cone chart `φ` such that
the chart `Φ = (id × φ) ≫ fuchsLineChart` is an isomorphism of `M(S)` onto an open set of
`e(𝔢(L))` with `(s₀, p)` in its source, and every point `x` of its source, read in the static chart
of the line, lies on the graph of the level `x.1` shifted by `τ₀ = arctan (sinh s₀)`, above the
Fuchsian space point of `φ x.2` (the rotation invariance of the graph is
`mem_fuchsLevelGraph_rotate`). -/
theorem exists_cone_level_graph {p : S} (hp : p ∈ A.sing) (s₀ : ℝ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (P : Δ.PushAngle) (_ : Fact (0 < C.coneAngle)) (ε : ℝ≥0)
      (h : Topology.IsQuotientMap (P.lineCylMap ε)) (hT : ∀ x ∈ P.lineCylDom ε, |x.1| < 1)
      (φ : OpenPartialHomeomorph S (HypPlaneCone C.coneAngle)),
      Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧ p ∈ φ.source ∧ φ p = HypPlaneCone.apex ∧
        A.toSingularChartStructure.IsIso (hypConeStructure C.coneAngle) φ ∧
        (s₀, p) ∈ (((OpenPartialHomeomorph.refl ℝ).prod φ).trans
          (P.fuchsLineChart h hT s₀)).source ∧
        A.fuchsK.IsIso (Δ.liftedSusp.kSuspStructure (-1))
          (((OpenPartialHomeomorph.refl ℝ).prod φ).trans (P.fuchsLineChart h hT s₀)) ∧
        ∀ x ∈ (((OpenPartialHomeomorph.refl ℝ).prod φ).trans (P.fuchsLineChart h hT s₀)).source,
          P.lineStaticChart h hT
              ((((OpenPartialHomeomorph.refl ℝ).prod φ).trans (P.fuchsLineChart h hT s₀)) x) ∈
            fuchsLevelGraph C.coneAngle x.1 (arctan (sinh s₀)) ∧
          (P.lineStaticChart h hT
              ((((OpenPartialHomeomorph.refl ℝ).prod φ).trans (P.fuchsLineChart h hT s₀)) x)).2 =
            fuchsSpace x.1 (φ x.2) := by
  obtain ⟨α, hα, φ, hpφ, hφp, hiso⟩ := A.cone p hp
  obtain ⟨L, _, C, hpt, hca, -⟩ := exists_elliptic_coneAngle minkQ_pole_neg (Fact.out : 0 < α)
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hpt' : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 := hpt ▸ minkQ_pole_neg
  obtain ⟨P⟩ := Δ.nonempty_pushAngle hpt'
  obtain ⟨ε₀, hε₀, hgood⟩ := P.exists_lineStatic_radius
  obtain ⟨h, hT⟩ := hgood ε₀ le_rfl
  subst hca
  refine ⟨L, inferInstance, C, Δ, P, inferInstance, ε₀, h, hT, φ, hpt', hpφ, hφp, hiso, ?_,
    (isIso_fuchsKStructure_prod hiso).trans (P.isIso_fuchsLineChart h hT s₀), fun x hx => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source]
    refine ⟨⟨trivial, hpφ⟩, ?_⟩
    show (s₀, φ p) ∈ (P.fuchsLineChart h hT s₀).source
    rw [hφp]
    exact P.apex_mem_fuchsLineChart_source h hT s₀ hε₀
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source] at hx
    have hx' : (x.1, φ x.2) ∈ (P.fuchsLineChart h hT s₀).source := hx.2
    have key := P.lineStaticChart_fuchsLineChart_level h hT s₀ hx'
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply, id_eq]
    exact key

end UnorientedHypConeStructure

/-! ## 5. Instances -/

namespace HypPlaneCone

variable (θ : ℝ) [Fact (0 < θ)]

/-- **Instance: `M(HypPlaneCone θ)`, every `θ > 0`, every level** (the printed one cone point): the
level `{s = c}` is a Cauchy surface of record for the § 6 Causality, it meets the cone line at
`(c, apex)`, and `M(HypPlaneCone θ)` is globally hyperbolic (`HypPlaneCone θ` is proper, hence
complete, and geodesic). -/
theorem fuchsK_selfConeStructure_levels (c : ℝ) :
    (selfConeStructure θ).fuchsK.IsCauchySurfaceFor
        ((selfConeStructure θ).fuchsK.adsParticleCausality
          (selfConeStructure θ).fuchsK_isParticleStructure) {p | p.1 = c} ∧
      (c, apex) ∈ {p : ℝ × HypPlaneCone θ | p.1 = c} ∩ (selfConeStructure θ).fuchsK.sing ∧
      (selfConeStructure θ).fuchsK.IsGloballyHyperbolic := by
  refine ⟨(selfConeStructure θ).isCauchySurfaceFor_level_adsParticleCausality
    (isConeMetric_self θ) c, ⟨rfl, trivial, rfl⟩,
    (selfConeStructure θ).isGloballyHyperbolic_fuchsK (isConeMetric_self θ)⟩

end HypPlaneCone

/-- **Instance of the model chart's level graph, every `θ > 0`, every `s₀`**: a time-like circle of
cone angle `θ` with angle data and a radius for which the chart of the cone line is an
isomorphism, `(s₀, apex)` in its source sent to `(0, apex)` in the static chart, and the level `s₀`
read in the static chart is the shifted graph inside the window. -/
theorem exists_fuchsLineChart_level (θ : ℝ) (hθ : 0 < θ) (s₀ : ℝ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (P : Δ.PushAngle) (_ : Fact (0 < C.coneAngle)), C.coneAngle = θ ∧
      Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧ ∃ ε : ℝ≥0, 0 < ε ∧
        ∃ (h : Topology.IsQuotientMap (P.lineCylMap ε)) (hT : ∀ x ∈ P.lineCylDom ε, |x.1| < 1),
          (fuchsKStructure (hypConeStructure C.coneAngle)).IsIso
            (Δ.liftedSusp.kSuspStructure (-1)) (P.fuchsLineChart h hT s₀) ∧
          (s₀, HypPlaneCone.apex) ∈ (P.fuchsLineChart h hT s₀).source ∧
          P.lineStaticChart h hT (P.fuchsLineChart h hT s₀ (s₀, HypPlaneCone.apex)) =
            (0, SphHemiCone.apex) ∧
          P.lineStaticChart h hT '' (P.fuchsLineChart h hT s₀ ''
              ((P.fuchsLineChart h hT s₀).source ∩ {p | p.1 = s₀})) =
            P.staticWin ε ∩ fuchsLevelGraph C.coneAngle s₀ (arctan (sinh s₀)) := by
  obtain ⟨L, _, C, hpt, hca, -⟩ := exists_elliptic_coneAngle minkQ_pole_neg hθ
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 := hpt ▸ minkQ_pole_neg
  obtain ⟨P⟩ := Δ.nonempty_pushAngle hp
  haveI : Fact (0 < C.coneAngle) := ⟨hca ▸ hθ⟩
  obtain ⟨ε₀, hε₀, hgood⟩ := P.exists_lineStatic_radius
  obtain ⟨h, hT⟩ := hgood ε₀ le_rfl
  have hsrc := P.apex_mem_fuchsLineChart_source h hT s₀ hε₀
  refine ⟨L, inferInstance, C, Δ, P, inferInstance, hca, hp, ε₀, hε₀, h, hT,
    P.isIso_fuchsLineChart h hT s₀, hsrc, ?_, P.image_fuchsLineChart_level h hT s₀ s₀⟩
  rw [(P.lineStaticChart_fuchsLineChart h hT s₀ hsrc).2, fuchsMap_apex, add_neg_cancel]

end GX
