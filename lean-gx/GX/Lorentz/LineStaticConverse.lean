import GX.Lorentz.LineStaticDevRel

/-!
# BBS § 6, the static chart of a time-like line at `κ = −1`, the converse half of the comparison at a line point: on the common window about a point of the ball, a static causal (resp. chronological) curve of `ℝ × H_α` pulls back to one curve of record of `e(𝔢(L))`, so the static relations give the relations of every Causality of record

Target `T-bbs-s6-line-static-converse` (`roadmap/roadmap.toml`; kind research, paper `bbs`, no
`\label`, so nothing is marked; route `papers/bbs/NOTES-3+1.md` N39 § 1, N38 § 5; DEC-213,
DEC-214). Imports the strict `GX.Lorentz.LineStaticDevRel` only. **0 `sorry`**, standard axioms
only.

> The converse direction (step (iv)). Take a `c`-Lipschitz graph in `e(V)`, `c ≤ 1`. Pulled
> back, it is a model curve: its regular clause comes through `isIso_regChart` into `ũAdS₃`, whose
> static curves are curves of record (`adsCoverCausality_iff_static`); its line clause comes from
> the developed-value reading, strict when `c < 1`. `isCurve_of_model` with the identity makes it
> a curve of record of `V`. (N39 § 1)

## Main declarations

In the model `e(𝔢(L))` of a time-like `(Γ_p, ℓ(p))`-circle `C`, angle data `A : Δ.PushAngle`,
`α = C.coneAngle`, `e = A.lineStaticChart h hT` the static chart of the ball `Susp.ball ε`:

* **The regular clause through `ũAdS₃`** —
  `GX.GammaLinkCircle.DevData.PushAngle.adsStaticHomeo_regChart` (a sector chart followed by
  `ũAdS₃ ≅ ℝ × AdSHemi 2` is the static chart followed by the sector isometry),
  `…PushAngle.adsSphDist_regChart` (the hemisphere distance of two points of a sector chart is
  the distance of `H_α`), and **`…PushAngle.exists_nhds_rel_of_static`**: every regular point of
  the ball has a chart `e₁` of the lifted atlas and a neighbourhood `N ⊆ e₁.source` on which
  `d(x(z₁), x(z₂)) ≤ t(z₂) − t(z₁)` gives `KLe (−1) (e₁ z₁) (e₁ z₂)`, and `<` gives `KLt (−1)`
  (`isIso_regChart`, `adsCover_rel_iff_chart`, `kle_adsCover_iff`, `klt_adsCover_iff`).
* **The pulled-back graph** — `…PushAngle.lineStaticGraph h hT t₀ t₁ g`, the curve
  `u ↦ e⁻¹(t₀ + (t₁ − t₀) u, g(t₀ + (t₁ − t₀) u))` on `[0, 1]`; and
  **`…PushAngle.isCurve_lineStaticGraph`**: for `η ≤ π/4`, `V ≤ lineWin y η`, `t₀ < t₁` and a
  `c`-Lipschitz graph `g` over `[t₀, t₁]` in `e(V)`, `c ≤ 1`, it is a causal model curve
  (`Δ.IsCurve (−1) (KLe (−1))`), time-like when `c < 1` (the regular clause by
  `exists_nhds_rel_of_static`, the line clause by `devRel_iff_static_of_mem_lineWin`).
* **The converse half** — **`…PushAngle.le_of_staticLe_lineWin`**,
  **`…PushAngle.lt_of_staticLt_lineWin`** and their conjunction
  **`…PushAngle.static_to_record_lineWin`**: for every Causality `C'` of record, every open
  `V ≤ lineWin y η` (`η ≤ π/4`, `y` any point of the ball, a line point among them) and
  `a, b ∈ V`, `(staticCausality H_α).le (e(V)) (e a) (e b) → C'.le V a b`, and the same for
  `lt`: the half of `E0.IsoNear C' (staticCausality H_α) e (lineWin y η)` from the static side.
* **Instance** — `GX.GammaLinkCircle.DevData.exists_lineStaticConverse_instance`.

## Hypothesis checklist

| N39 § 1 / the target | here |
|---|---|
| the window `O_y` of `LineStaticDevRel` | ✓ `lineWin y η`, every `η ≤ π/4`, every `y` of the ball (not only line points) |
| every Causality `C'` of record | ✓ `C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (−1)).precausality` |
| every open `V ≤ O_y` | ✓ |
| `≤`: a `c`-Lipschitz graph, `c ≤ 1`; `≪`: `c < 1` | ✓ `staticLe` is one `1`-Lipschitz graph, `staticLt` one `c`-Lipschitz graph with `c < 1` |
| regular clause through `isIso_regChart` into `ũAdS₃` | ✓ read pointwise (`kle_adsCover_iff`) rather than through `adsCoverCausality_iff_static`, which compares chain relations, not clauses |
| line clause from devrel (c) | ✓ `devRel_iff_static_of_mem_lineWin` |
| the line points of the ball read at `(θ_p(s), apex)` | ⚠ carried as `hcos` (`cos θ_p(s) ≥ 0` on the line points of the ball), the hypothesis of `devRel_iff_static_of_mem_lineWin`; dischargeable by the third clause of `exists_lineStatic_radius'`; or derived from `hT` (`cos_lineTheta_nonneg_of_abs_lt_one`, `GX.Lorentz.LineStaticCausalLine`) |

## SCOPE (disclosed)

* **(a) Not here**: the forward direction (T-bbs-s6-line-static-forward) and the assembly
  `exists_isoNear_line` (T-bbs-s6-line-time, `GX.Lorentz.LineStaticCausalLine`), where `hcos` is
  derived from `hT` by `cos_lineTheta_nonneg_of_abs_lt_one`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict import.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable {Δ : C.DevData}

namespace PushAngle

variable (A : Δ.PushAngle)

section Converse

variable [Fact (0 < C.coneAngle)] {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
  (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1)

/-! ## The regular clause through `ũAdS₃` -/

/-- A sector chart followed by `ũAdS₃ ≅ ℝ × AdSHemi 2` is the static chart followed by the sector
isometry `H_α → H_{2π} ≅ AdSHemi 2`. -/
theorem adsStaticHomeo_regChart {φ₀ δ : ℝ} (hδα : δ ≤ C.coneAngle / 4)
    (hδ2 : δ ≤ 2 * Real.pi / 4) (z : Susp (BiSusp L)) :
    adsStaticHomeo (A.regChart h hT φ₀ δ hδα hδ2 z) = ((A.lineStaticChart h hT z).1,
      sphHemiConeTwoPiIso (SphHemiCone.sectorMap C.coneAngle (2 * Real.pi) φ₀
        (A.lineStaticChart h hT z).2)) := by
  show adsStaticHomeo (adsStaticHomeo.symm ((A.lineStaticChart h hT z).1, sphHemiConeTwoPiIso
    (SphHemiCone.sectorMap C.coneAngle (2 * Real.pi) φ₀ (A.lineStaticChart h hT z).2))) = _
  rw [Homeomorph.apply_symm_apply]

/-- The hemisphere distance of two points of a sector chart is the distance of their static
positions in `H_α`. -/
theorem adsSphDist_regChart {φ₀ δ : ℝ} (hδα : δ ≤ C.coneAngle / 4)
    (hδ2 : δ ≤ 2 * Real.pi / 4) {z₁ z₂ : Susp (BiSusp L)}
    (h₁ : z₁ ∈ (A.regChart h hT φ₀ δ hδα hδ2).source)
    (h₂ : z₂ ∈ (A.regChart h hT φ₀ δ hδα hδ2).source) :
    adsSphDist (A.regChart h hT φ₀ δ hδα hδ2 z₁) (A.regChart h hT φ₀ δ hδα hδ2 z₂) =
      dist (A.lineStaticChart h hT z₁).2 (A.lineStaticChart h hT z₂).2 := by
  rw [← dist_adsStaticHomeo, A.adsStaticHomeo_regChart h hT hδα hδ2,
    A.adsStaticHomeo_regChart h hT hδα hδ2]
  show dist (sphHemiConeTwoPiIso _) (sphHemiConeTwoPiIso _) = _
  rw [sphHemiConeTwoPiIso.dist_eq]
  exact SphHemiCone.dist_sectorMap hδα hδ2 ((A.mem_regChart_source h hT φ₀ δ hδα hδ2).1 h₁).2
    ((A.mem_regChart_source h hT φ₀ δ hδα hδ2).1 h₂).2

/-- **The static relations give the local relations at a regular point**: a regular point of the
ball has a chart `e₁` of the lifted atlas and a neighbourhood `N ⊆ e₁.source` on which
`d(x(z₁), x(z₂)) ≤ t(z₂) − t(z₁)` gives `KLe (−1) (e₁ z₁) (e₁ z₂)` and `<` gives `KLt (−1)`. -/
theorem exists_nhds_rel_of_static {y : Susp (BiSusp L)}
    (hy : y ∈ (Susp.ball ε : Set (Susp (BiSusp L))))
    (hys : y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing) :
    ∃ e₁ ∈ (Δ.liftedSusp.kSuspStructure (-1)).atlas, ∃ N ∈ 𝓝 y, N ⊆ e₁.source ∧
      ∀ z₁ ∈ N, ∀ z₂ ∈ N,
        (dist (A.lineStaticChart h hT z₁).2 (A.lineStaticChart h hT z₂).2 ≤
            (A.lineStaticChart h hT z₂).1 - (A.lineStaticChart h hT z₁).1 →
          KLe (-1) (e₁ z₁ : KAmb 2) (e₁ z₂ : KAmb 2)) ∧
        (dist (A.lineStaticChart h hT z₁).2 (A.lineStaticChart h hT z₂).2 <
            (A.lineStaticChart h hT z₂).1 - (A.lineStaticChart h hT z₁).1 →
          KLt (-1) (e₁ z₁ : KAmb 2) (e₁ z₂ : KAmb 2)) := by
  obtain ⟨φ₀, δ, hδα, hδ2, hyΓ⟩ := A.exists_mem_regChart_source h hT hy hys
  set Γ := A.regChart h hT φ₀ δ hδα hδ2 with hΓ
  obtain ⟨e₁, he₁, hye₁⟩ := (Δ.liftedSusp.kSuspStructure (-1)).exists_chart hys
  set e₂ := chartAt (kModel (-1) 2) (Γ y)
  have he₂ : e₂ ∈ (gxGroupoid (kGroup (-1) 2) (kModel (-1) 2)).maximalAtlas (AdSCover 2) :=
    StructureGroupoid.chart_mem_maximalAtlas _ _
  obtain ⟨g, hg⟩ := (A.isIso_regChart h hT φ₀ δ hδα hδ2).2 y hyΓ hys e₁ he₁ hye₁ e₂ he₂
    (mem_chart_source _ _)
  obtain ⟨U₁, hU₁, hU₁R⟩ := adsCover_rel_iff_chart (isKInvariant_kle (-1)) he₂
    (mem_chart_source (kModel (-1) 2) (Γ y))
  obtain ⟨U₂, hU₂, hU₂R⟩ := adsCover_rel_iff_chart (isKInvariant_klt (-1)) he₂
    (mem_chart_source (kModel (-1) 2) (Γ y))
  set S : Set (AdSCover 2 × AdSCover 2) :=
    {p | -1 < kPolar (-1) (adsCover p.1 : KAmb 2) (adsCover p.2 : KAmb 2) ∧
      |p.2.angle - p.1.angle| < Real.pi}
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_kPolar_adsCover).inter
    (isOpen_lt ((AdSCover.continuous_angle.comp continuous_snd).sub
      (AdSCover.continuous_angle.comp continuous_fst)).abs continuous_const)
  have hmem : (Γ y, Γ y) ∈ S := by
    refine ⟨?_, by simp [Real.pi_pos]⟩
    show -1 < kPolar (-1) (adsCover (Γ y) : KAmb 2) (adsCover (Γ y) : KAmb 2)
    rw [kPolar_adsCover, sub_self, adsSphDist_self]
    norm_num
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hS.mem_nhds hmem)
  have hW : U₁ ∩ U₂ ∩ (u ∩ v) ∈ 𝓝 (Γ y) := inter_mem (inter_mem hU₁ hU₂) (inter_mem hu hv)
  have hN : {z | z ∈ e₁.source ∧ z ∈ Γ.source ∧ Γ z ∈ U₁ ∩ U₂ ∩ (u ∩ v) ∧
      e₂ (Γ z) = g • e₁ z} ∈ 𝓝 y := by
    filter_upwards [e₁.open_source.mem_nhds hye₁, Γ.open_source.mem_nhds hyΓ,
      Γ.continuousAt hyΓ hW, hg] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨e₁, he₁, _, hN, fun z hz => hz.1, fun z₁ hz₁ z₂ hz₂ => ?_⟩
  obtain ⟨h1₁, h2₁, ⟨⟨hU₁₁, hU₂₁⟩, hu₁, -⟩, hg₁⟩ := hz₁
  obtain ⟨h1₂, h2₂, ⟨⟨hU₁₂, hU₂₂⟩, -, hv₂⟩, hg₂⟩ := hz₂
  obtain ⟨hP, hπ⟩ : (Γ z₁, Γ z₂) ∈ S := huv ⟨hu₁, hv₂⟩
  have hang : ∀ z, (Γ z).angle = (A.lineStaticChart h hT z).1 := fun z => by
    have := congrArg Prod.fst (A.adsStaticHomeo_regChart h hT (φ₀ := φ₀) hδα hδ2 z)
    simpa only [adsStaticHomeo_apply] using this
  have hd := A.adsSphDist_regChart h hT (φ₀ := φ₀) hδα hδ2 h2₁ h2₂
  rw [hang, hang] at hπ
  have hmod : ∀ z, (e₁ z : KAmb 2) ∈ kModel (-1) 2 := fun z => (e₁ z).2
  have hgs : ∀ z, e₂ (Γ z) = g • e₁ z → (e₂ (Γ z) : KAmb 2) =
      (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (e₁ z : KAmb 2) := fun z hz => by
    rw [hz]; rfl
  constructor
  · intro hle
    have h0 : 0 ≤ (Γ z₂).angle - (Γ z₁).angle := by
      rw [hang, hang]; exact (dist_nonneg).trans hle
    have hk := (kle_adsCover_iff hP h0 (by rw [hang, hang]; exact (abs_lt.1 hπ).2)).2
      (by rw [hd, hang, hang]; exact hle)
    have hk2 := (hU₁R _ hU₁₁ _ hU₁₂).2 hk
    rw [hgs z₁ hg₁, hgs z₂ hg₂] at hk2
    exact (isKInvariant_kle (-1) g _ _ (hmod z₁)).1 hk2
  · intro hlt
    have h0 : 0 ≤ (Γ z₂).angle - (Γ z₁).angle := by
      rw [hang, hang]; exact (dist_nonneg).trans hlt.le
    have hk := (klt_adsCover_iff hP h0 (by rw [hang, hang]; exact (abs_lt.1 hπ).2)).2
      (by rw [hd, hang, hang]; exact hlt)
    have hk2 := (hU₂R _ hU₂₁ _ hU₂₂).2 hk
    rw [hgs z₁ hg₁, hgs z₂ hg₂] at hk2
    exact (isKInvariant_klt (-1) g _ _ (hmod z₁)).1 hk2

/-! ## The pulled-back graph -/

/-- **The graph `τ ↦ (τ, g τ)` over `[t₀, t₁]` pulled back by the static chart**, on `[0, 1]`. -/
def lineStaticGraph (t₀ t₁ : ℝ) (g : ℝ → SphHemiCone C.coneAngle) (u : ℝ) :
    Susp (BiSusp L) :=
  (A.lineStaticChart h hT).symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u))

/-- **A static graph in the image of the window is a curve of record of the model**: causal for
`c ≤ 1`, time-like for `c < 1`. -/
theorem isCurve_lineStaticGraph
    (hcos : haveI := C.nonempty
      ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
        0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s))
    {y : Susp (BiSusp L)} {η : ℝ} (hη : η ≤ Real.pi / 4)
    {V : TopologicalSpace.Opens (Susp (BiSusp L))} (hV : V ≤ A.lineWin h hT y η)
    {c t₀ t₁ : ℝ} (hc : c ≤ 1) (ht : t₀ < t₁) {g : ℝ → SphHemiCone C.coneAngle}
    (hg : Causal.StaticCurve c (Causal.chartImage (A.lineStaticChart h hT) V :
      Set (ℝ × SphHemiCone C.coneAngle)) g t₀ t₁) :
    Δ.IsCurve (-1) (KLe (-1)) (A.lineStaticGraph h hT t₀ t₁ g) ∧
      (c < 1 → Δ.IsCurve (-1) (KLt (-1)) (A.lineStaticGraph h hT t₀ t₁ g)) := by
  set e := A.lineStaticChart h hT with he
  set σ := A.lineStaticGraph h hT t₀ t₁ g with hσ
  set τ : ℝ → ℝ := fun u => t₀ + (t₁ - t₀) * u with hτ
  have hτI : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Icc t₀ t₁ := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hσe : ∀ u, σ u = e.symm (τ u, g (τ u)) := fun _ => rfl
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, σ u ∈ V ∧ e (σ u) = (τ u, g (τ u)) := fun u hu => by
    obtain ⟨z, -, hzV, hze, hzs⟩ := Causal.exists_of_mem_chartImage (hg.mem _ (hτI u hu))
    rw [hσe, hzs]
    exact ⟨hzV, hze⟩
  have hcont : ContinuousOn σ (Icc 0 1) := by
    have hτc : Continuous τ := by fun_prop
    have hp : ContinuousOn (fun u => (τ u, g (τ u))) (Icc 0 1) :=
      hτc.continuousOn.prodMk (hg.lip.continuousOn.comp hτc.continuousOn hτI)
    refine (e.continuousOn_symm.comp hp fun u hu => ?_).congr fun u _ => hσe u
    rw [← (hpt u hu).2]
    exact e.map_source ((A.lineWin_subset_ball h hT y η) (hV (hpt u hu).1))
  have hdist : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, u₁ < u₂ →
      0 < (e (σ u₂)).1 - (e (σ u₁)).1 ∧
        dist (e (σ u₁)).2 (e (σ u₂)).2 ≤ c * ((e (σ u₂)).1 - (e (σ u₁)).1) := by
    intro u₁ hu₁ u₂ hu₂ h12
    rw [(hpt u₁ hu₁).2, (hpt u₂ hu₂).2]
    have hlt : τ u₁ < τ u₂ := by
      show t₀ + (t₁ - t₀) * u₁ < t₀ + (t₁ - t₀) * u₂
      nlinarith
    refine ⟨by simp only; linarith, ?_⟩
    have := hg.lip _ (hτI u₁ hu₁) _ (hτI u₂ hu₂)
    rw [abs_of_neg (by linarith)] at this
    simp only
    linarith
  have gen : ∀ (R : KAmb 2 → KAmb 2 → Prop) (P : ℝ → ℝ → Prop),
      (∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, u₁ < u₂ →
        P (dist (e (σ u₁)).2 (e (σ u₂)).2) ((e (σ u₂)).1 - (e (σ u₁)).1)) →
      (∀ y' ∈ (Susp.ball ε : Set (Susp (BiSusp L))),
        y' ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing →
        ∃ e₁ ∈ (Δ.liftedSusp.kSuspStructure (-1)).atlas, ∃ N ∈ 𝓝 y', N ⊆ e₁.source ∧
          ∀ z₁ ∈ N, ∀ z₂ ∈ N, P (dist (e z₁).2 (e z₂).2) ((e z₂).1 - (e z₁).1) →
            R (e₁ z₁ : KAmb 2) (e₁ z₂ : KAmb 2)) →
      (∀ a ∈ A.lineWin h hT y η, ∀ b ∈ A.lineWin h hT y η,
        (a ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∨
          b ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing) →
        P (dist (e a).2 (e b).2) ((e b).1 - (e a).1) → Δ.DevRel (-1) R a b) →
      Δ.IsCurve (-1) R σ := by
    intro R P hP hloc hline
    refine ⟨hcont, fun s hs hreg => ?_, fun s hs _ => ?_⟩
    · obtain ⟨e₁, he₁, N, hN, hNs, hNR⟩ := hloc (σ s)
        ((A.lineWin_subset_ball h hT y η) (hV (hpt s hs).1)) hreg
      obtain ⟨δ', hδ', hδN⟩ := exists_parWin_mapsTo hcont hs hN
      exact ⟨e₁, he₁, δ', hδ', fun s₁ h₁ => ⟨hNs (hδN s₁ h₁), fun s₂ h₂ h12 =>
        hNR _ (hδN s₁ h₁) _ (hδN s₂ h₂) (hP s₁ h₁.2 s₂ h₂.2 h12)⟩⟩
    · exact ⟨1, one_pos, fun s₁ h₁ s₂ h₂ h12 hor => hline _ (hV (hpt s₁ h₁.2).1) _
        (hV (hpt s₂ h₂.2).1) hor (hP s₁ h₁.2 s₂ h₂.2 h12)⟩
  refine ⟨gen (KLe (-1)) (· ≤ ·) (fun u₁ hu₁ u₂ hu₂ h12 => ?_)
      (fun y' hy' hys' => ?_) (fun a ha b hb hab hP => ?_), fun hc1 => ?_⟩
  · obtain ⟨h0, hd⟩ := hdist u₁ hu₁ u₂ hu₂ h12
    show _ ≤ _
    nlinarith
  · obtain ⟨e₁, he₁, N, hN, hNs, hNR⟩ := A.exists_nhds_rel_of_static h hT hy' hys'
    exact ⟨e₁, he₁, N, hN, hNs, fun z₁ hz₁ z₂ hz₂ => (hNR z₁ hz₁ z₂ hz₂).1⟩
  · exact (A.devRel_iff_static_of_mem_lineWin h hT hcos hη ha hb hab).1.2 hP
  · refine gen (KLt (-1)) (· < ·) (fun u₁ hu₁ u₂ hu₂ h12 => ?_)
      (fun y' hy' hys' => ?_) (fun a ha b hb hab hP => ?_)
    · obtain ⟨h0, hd⟩ := hdist u₁ hu₁ u₂ hu₂ h12
      show _ < _
      nlinarith
    · obtain ⟨e₁, he₁, N, hN, hNs, hNR⟩ := A.exists_nhds_rel_of_static h hT hy' hys'
      exact ⟨e₁, he₁, N, hN, hNs, fun z₁ hz₁ z₂ hz₂ => (hNR z₁ hz₁ z₂ hz₂).2⟩
    · exact (A.devRel_iff_static_of_mem_lineWin h hT hcos hη ha hb hab).2.2 hP

/-! ## The converse half of the comparison -/

/-- **Static causal relations are relations of record on the window.** -/
theorem le_of_staticLe_lineWin
    (hcos : haveI := C.nonempty
      ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
        0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s))
    {y : Susp (BiSusp L)} {η : ℝ} (hη : η ≤ Real.pi / 4)
    {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality)
    {V : TopologicalSpace.Opens (Susp (BiSusp L))} (hV : V ≤ A.lineWin h hT y η)
    {a b : Susp (BiSusp L)} (ha : a ∈ V) (hb : b ∈ V)
    (hab : (Causal.staticCausality (SphHemiCone C.coneAngle)).le
      (Causal.chartImage (A.lineStaticChart h hT) V) (A.lineStaticChart h hT a)
      (A.lineStaticChart h hT b)) :
    C'.le V a b := by
  set e := A.lineStaticChart h hT with he
  have hVs : ∀ z ∈ V, z ∈ e.source := fun z hz => (A.lineWin_subset_ball h hT y η) (hV hz)
  rw [Causal.staticCausality.le_iff] at hab
  obtain ⟨hpq, g, hg0, hg1, hgc⟩ := hab
  rcases hpq.eq_or_lt with heq | hlt
  · have hab' : e a = e b :=
      Causal.staticLe.eq_of_fst_eq ⟨hpq, g, hg0, hg1, hgc⟩ heq
    rw [e.injOn (hVs a ha) (hVs b hb) hab']
    exact C'.le_refl hb
  · have hcur := (A.isCurve_lineStaticGraph h hT hcos hη hV le_rfl hlt hgc).1
    show C'.toPrecausality.le V a b
    rw [hC']
    refine Relation.TransGen.single ⟨A.lineStaticGraph h hT (e a).1 (e b).1 g,
      (Δ.isCurve_kSuspStructure_iff (isKInvariant_kle (-1))).2 hcur, fun u hu => ?_, ?_, ?_⟩
    · have hτ : (e a).1 + ((e b).1 - (e a).1) * u ∈ Icc (e a).1 (e b).1 :=
        ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      obtain ⟨z, -, hzV, -, hzs⟩ := Causal.exists_of_mem_chartImage (hgc.mem _ hτ)
      show e.symm _ ∈ V
      rw [hzs]; exact hzV
    · show e.symm ((e a).1 + ((e b).1 - (e a).1) * 0, g ((e a).1 + ((e b).1 - (e a).1) * 0)) = a
      rw [mul_zero, add_zero, hg0, e.left_inv (hVs a ha)]
    · show e.symm ((e a).1 + ((e b).1 - (e a).1) * 1, g ((e a).1 + ((e b).1 - (e a).1) * 1)) = b
      rw [mul_one, add_sub_cancel, hg1, e.left_inv (hVs b hb)]

/-- **Static chronological relations are relations of record on the window.** -/
theorem lt_of_staticLt_lineWin
    (hcos : haveI := C.nonempty
      ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
        0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s))
    {y : Susp (BiSusp L)} {η : ℝ} (hη : η ≤ Real.pi / 4)
    {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality)
    {V : TopologicalSpace.Opens (Susp (BiSusp L))} (hV : V ≤ A.lineWin h hT y η)
    {a b : Susp (BiSusp L)} (ha : a ∈ V) (hb : b ∈ V)
    (hab : (Causal.staticCausality (SphHemiCone C.coneAngle)).lt
      (Causal.chartImage (A.lineStaticChart h hT) V) (A.lineStaticChart h hT a)
      (A.lineStaticChart h hT b)) :
    C'.lt V a b := by
  set e := A.lineStaticChart h hT with he
  have hVs : ∀ z ∈ V, z ∈ e.source := fun z hz => (A.lineWin_subset_ball h hT y η) (hV hz)
  rw [Causal.staticCausality.lt_iff] at hab
  obtain ⟨hlt, c, hc, g, hg0, hg1, hgc⟩ := hab
  have hcur := (A.isCurve_lineStaticGraph h hT hcos hη hV hc.le hlt hgc).2 hc
  show C'.toPrecausality.lt V a b
  rw [hC']
  refine Relation.TransGen.single ⟨A.lineStaticGraph h hT (e a).1 (e b).1 g,
    (Δ.isCurve_kSuspStructure_iff (isKInvariant_klt (-1))).2 hcur, fun u hu => ?_, ?_, ?_⟩
  · have hτ : (e a).1 + ((e b).1 - (e a).1) * u ∈ Icc (e a).1 (e b).1 :=
      ⟨by nlinarith [hu.1, hlt], by nlinarith [hu.2, hlt]⟩
    obtain ⟨z, -, hzV, -, hzs⟩ := Causal.exists_of_mem_chartImage (hgc.mem _ hτ)
    show e.symm _ ∈ V
    rw [hzs]; exact hzV
  · show e.symm ((e a).1 + ((e b).1 - (e a).1) * 0, g ((e a).1 + ((e b).1 - (e a).1) * 0)) = a
    rw [mul_zero, add_zero, hg0, e.left_inv (hVs a ha)]
  · show e.symm ((e a).1 + ((e b).1 - (e a).1) * 1, g ((e a).1 + ((e b).1 - (e a).1) * 1)) = b
    rw [mul_one, add_sub_cancel, hg1, e.left_inv (hVs b hb)]

/-- **The converse half of `E0.IsoNear` on the window** (T-bbs-s6-line-static-converse): for
every Causality of record, every open `V ≤ lineWin y η` (`η ≤ π/4`) and `a, b ∈ V`, the static
relations of the images give the relations of record. -/
theorem static_to_record_lineWin
    (hcos : haveI := C.nonempty
      ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
        0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s))
    {y : Susp (BiSusp L)} {η : ℝ} (hη : η ≤ Real.pi / 4)
    {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality) :
    ∀ V : TopologicalSpace.Opens (Susp (BiSusp L)), V ≤ A.lineWin h hT y η →
      ∀ a ∈ V, ∀ b ∈ V,
        ((Causal.staticCausality (SphHemiCone C.coneAngle)).le
            (Causal.chartImage (A.lineStaticChart h hT) V) (A.lineStaticChart h hT a)
            (A.lineStaticChart h hT b) → C'.le V a b) ∧
          ((Causal.staticCausality (SphHemiCone C.coneAngle)).lt
            (Causal.chartImage (A.lineStaticChart h hT) V) (A.lineStaticChart h hT a)
            (A.lineStaticChart h hT b) → C'.lt V a b) :=
  fun _ hV _ ha _ hb => ⟨A.le_of_staticLe_lineWin h hT hcos hη hC' hV ha hb,
    A.lt_of_staticLt_lineWin h hT hcos hη hC' hV ha hb⟩

end Converse

end PushAngle

/-! ## Instance -/

/-- **Instance**: the elliptic circle of cone angle `π` (a massive particle), its angle data, a
radius of `exists_lineStatic_radius'` (so `hcos` holds), the Causality of record
`adsTimelikeCausality`, the vertex `y` (a line point) and the window `W = lineWin y (π/4)`: a
point `b ≠ y` of `W` with `e y ≪ e b` in `staticCausality H_π` inside `e(W)`, and the converse
half gives `y ≪_W b`. -/
theorem exists_lineStaticConverse_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (A : Δ.PushAngle) (_ : Fact (0 < C.coneAngle)), C.coneAngle = Real.pi ∧
      ∃ ε : ℝ≥0, 0 < ε ∧ ∃ (h : Topology.IsQuotientMap (A.lineCylMap ε))
        (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1),
        (haveI := C.nonempty
         ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
          0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s)) ∧
        ∃ C' : Causal.Causality (Susp (BiSusp L)),
          C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality ∧
          ∃ y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing, ∃ b, b ≠ y ∧
            y ∈ A.lineWin h hT y (Real.pi / 4) ∧ b ∈ A.lineWin h hT y (Real.pi / 4) ∧
            (Causal.staticCausality (SphHemiCone C.coneAngle)).lt
              (Causal.chartImage (A.lineStaticChart h hT) (A.lineWin h hT y (Real.pi / 4)))
              (A.lineStaticChart h hT y) (A.lineStaticChart h hT b) ∧
            C'.lt (A.lineWin h hT y (Real.pi / 4)) y b := by
  obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hpC ▸ minkQ_pole_neg
  obtain ⟨A⟩ := Δ.nonempty_pushAngle hp
  haveI := A.fact_coneAngle_pos
  obtain ⟨ε₀, hε₀, hgood⟩ := A.exists_lineStatic_radius'
  obtain ⟨h, hT, hcos⟩ := hgood ε₀ le_rfl
  obtain ⟨δ, hδ, hdom⟩ := A.exists_mem_lineCylDom hε₀
  set y := A.pt ((0, 0, 0) : ℝ × ℝ × ℝ) with hydef
  have hyb : y ∈ (Susp.ball ε₀ : Set (Susp (BiSusp L))) :=
    (hdom _ le_rfl (by simp only [abs_zero, add_zero]; exact hδ)).2
  have hys : y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing :=
    (A.pt_mem_sing_iff (-1) (x := ((0, 0, 0) : ℝ × ℝ × ℝ)) le_rfl).2 rfl
  have hA : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines := fun _ _ =>
    ⟨L, inferInstance, C, Δ, OpenPartialHomeomorph.refl _, trivial,
      SingularChartStructure.isIso_refl _, hp⟩
  set C' := (Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hA
  have hη : (0 : ℝ) < Real.pi / 4 := by positivity
  set W := A.lineWin h hT y (Real.pi / 4)
  set e := A.lineStaticChart h hT
  have hyW : y ∈ W := A.mem_lineWin_self h hT hyb hη
  have hpW : e y ∈ Causal.chartImage e W := Causal.mem_chartImage_of_mem hyb hyW
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (Causal.chartImage e W).isOpen _ hpW
  set q : ℝ × SphHemiCone C.coneAngle := ((e y).1 + r / 2, (e y).2)
  have hseg : ∀ τ ∈ Icc (e y).1 q.1, (τ, (e y).2) ∈ Causal.chartImage e W := fun τ hτ => by
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
    have h1 : τ - (e y).1 ≤ r / 2 := by have := hτ.2; simp only [q] at this; linarith
    rw [abs_of_nonneg (by linarith [hτ.1]), max_eq_left (by linarith [hτ.1])]
    linarith
  have hqW : q ∈ Causal.chartImage e W := hseg q.1 ⟨by simp only [q]; linarith, le_rfl⟩
  obtain ⟨b, -, hbW, hbe, -⟩ := Causal.exists_of_mem_chartImage hqW
  have hlt : (Causal.staticCausality (SphHemiCone C.coneAngle)).lt (Causal.chartImage e W)
      (e y) (e b) := by
    rw [Causal.staticCausality.lt_iff, hbe]
    refine ⟨by simp only [q]; linarith, 0, zero_lt_one, fun _ => (e y).2, rfl, rfl,
      ⟨fun _ _ _ _ => by simp, fun τ hτ => hseg τ hτ⟩⟩
  have hne : b ≠ y := by
    rintro rfl
    have := congrArg Prod.fst hbe
    simp only [q] at this
    linarith
  exact ⟨L, inferInstance, C, Δ, A, inferInstance, hθ, ε₀, hε₀, h, hT, hcos, C', rfl, y, hys, b,
    hne, hyW, hbW, hlt, A.lt_of_staticLt_lineWin h hT hcos (le_refl _) rfl le_rfl hyW hbW hlt⟩

end GammaLinkCircle.DevData

end GX
