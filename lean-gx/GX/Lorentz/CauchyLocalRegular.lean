import GX.Lorentz.ParticleCauchyLocal
import GX.Lorentz.ParticleGHLocal

/-!
# BBS § 6.4, research: every point of every particle structure at κ = −1 has arbitrarily small open neighbourhoods in the Cauchy class (the regular points, beside the singular ones)

Target `T-bbs-s6-cauchy-local-regular` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`;
route `papers/bbs/NOTES-3+1.md` N43 § 4; DEC-213, DEC-214, DEC-286, DEC-287). No ledger label, so
nothing is marked. Imports the strict `GX.Lorentz.ParticleCauchyLocal` and
`GX.Lorentz.ParticleGHLocal` only (lean-causal through them, DEC-33). **0 `sorry`**, standard
axioms only.

> The regular chart of `exists_staticChartIso` is `ψ ≫ adsStaticHomeo` into `ℝ × AdSHemi 2`,
> whose time is the angle […], so `hreg` there is `Γ = ψ`. The point is not at the pole, and the
> round hemisphere's isometries fix the pole. So the diamond must be
> `StaticGraph.staticDiamond a t₀ r` about an arbitrary `(t₀, a)`, and the diamond lemmas of
> StaticParticleDomain §§ 3–4 must hold for any metric geodesic `X` whose small closed balls are
> compact. […] Together the two give a fundamental system of Cauchy-class neighbourhoods at every
> point, which is local global hyperbolicity of record. (N43 § 4, a **[r]** claim, proved here)

## Main declarations

* **§ 1, the diamond about any centre** (`X` any metric geodesic space, `a : X`):
  `GX.staticDiamond_zero_eq_staticDomain` (`D_r(a) = staticDiamond a 0 r` is the symmetric static
  domain of `r − d(a, ·)`), `GX.zero_mem_staticDiamond`, `GX.staticDiamond_subset_ball`,
  `GX.exists_staticDiamond_subset` (a small diamond with compact closed ball lies in every open
  neighbourhood of `(0, a)`), `GX.isCompact_superlevel_diamondBound`,
  `GX.isPreconnected_staticDiamond`.
* **§ 2, the diamond domain of any static chart** (`e : N → ℝ × X` a `ChartIso` from every
  Causality of record onto `staticCausality X`): `GX.chartDiamond e a r = e⁻¹(D_r(a))`,
  `GX.chartSlice` (the slice `t = 0` of `e⁻¹(W)`, any open `W`), `GX.chartDiamond_causal`,
  `GX.chartDiamond_connectedSpace`, `GX.chartDiamond_t2Space_secondCountable`; the record clauses
  for any open `W` of the target: `GX.chartPreimage_staticLe_of_isCurve`,
  `GX.isClosed_chartSlice`, `GX.chartPreimage_isAcausal_slice`,
  `GX.chartPreimage_isEdgeless_slice`, `GX.chartPreimage_isSpacelikeC1_slice` (`hreg` with any
  time offset `t₀`: `(Γ z).angle = (e z).1 + t₀`); **`GX.chartDiamond_isCauchySurfaceFor`** and
  **`GX.chartDiamond_cauchyExtensionTargets`** (`(M_r, B, D)` in the Cauchy class, the slice a
  Cauchy surface of record).
* **§ 3, the regular static chart.**
  **`GX.SingularChartStructure.exists_regularStaticChart`**: at a regular point `x`, the chart
  `(ψ ≫ adsStaticHomeo) ≫ staticShift (−θ(ψ x))` into `ℝ × AdSHemi 2`, with `(e x).1 = 0`, its
  source regular, a `ChartIso` from every Causality of record, and `hreg` with `Γ = ψ`.
* **§ 4, the target's statement.** **`GX.exists_particleCauchyLocal_regular`**: for `A` a particle
  structure at κ = −1, `x ∉ A.sing`, `N ∈ 𝓝 x`: an open connected `M' ⊆ N` containing `x`, with no
  singular point, and `T ⊆ M'` through `x` such that, for every Causality `C'` of record,
  `(M', B, D) ∈ cauchyExtensionTargets` and `B.IsCauchySurfaceFor D T`. With the singular case
  (`GX.exists_particleCauchyLocal`, strict): **`GX.exists_particleCauchyLocal_all`** (every point,
  `x` singular for `B` iff for `A`) and **`GX.hasBasis_cauchyLocal`** (the fundamental system of
  neighbourhoods: local global hyperbolicity of record).
* **§ 5, instances.** `GX.exists_particleCauchyLocal_regular_instance` (a regular point of the
  elliptic circle of cone angle `π`, whose singular set is non-empty, with `adsParticleCausality`);
  `GX.adsCover_cauchyLocal_instance` (`ũAdS₃` at `mk 0 0`).

## Hypothesis checklist (the roadmap block)

| roadmap | here |
|---|---|
| the regular chart `ψ ≫ adsStaticHomeo` into `ℝ × AdSHemi 2`, time = angle | ✓ followed by the time translation `staticShift (−θ(ψ x))`, so the point sits at `t = 0` |
| `hreg` with `Γ = ψ` | ✓ with the offset `θ(ψ x)`: `(ψ z).angle = (e z).1 + θ(ψ x)` (`chartPreimage_isSpacelikeC1_slice` reads the slice `θ = t₀`, `adsCoverStructure_isSpacelikeC1_adsSlice t₀`) |
| the diamond `StaticGraph.staticDiamond a t₀ r` about an arbitrary centre | ✓ `staticDiamond a 0 r` about `(0, a)`, `a` arbitrary, after the time translation (any centre `(t₀, a)` is its image by `staticShift t₀`) |
| StaticParticleDomain §§ 3–4 and StaticParticleCauchy § 2 for any metric geodesic `X` with compact small closed balls about `a` | ✓ §§ 1–2: `X` metric geodesic, `IsCompact (closedBall a r)`; second countability of `X` for the class's T2/second-countable clause only |
| a fundamental system of Cauchy-class neighbourhoods at every point | ✓ `exists_particleCauchyLocal_all`, `hasBasis_cauchyLocal` |
| instance | ✓ § 5 |

## SCOPE (disclosed)

* **(a) Universe.** `M : Type`, as the strict singular case (`exists_particleCauchyLocal`).
* **(b) Model-free general lemmas.** §§ 1–2 are stated for any chart into any static `ℝ × X`; they
  are candidates for lean-causal (`kb_proposals`).
* **(c) The strict singular-case lemmas** (`StaticParticleDomain` § 4, `StaticParticleCauchy` § 2)
  are not rewritten; § 2 here is their generalisation, and the singular case is consumed through
  the strict `exists_particleCauchyLocal`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Metric

namespace GX

/-! ## 1. The static diamond about any centre -/

section Diamond

variable {X : Type*} [MetricSpace X]

/-- **The diamond `D_r(a) = {|t| < r − d(a, x)}` is the symmetric static domain of
`r − d(a, ·)`.** -/
theorem staticDiamond_zero_eq_staticDomain (a : X) (r : ℝ) :
    StaticGraph.staticDiamond a 0 r = staticDomain _ _ (StaticGraph.lipschitzWith_diamondBound a r).continuous
      (StaticGraph.lipschitzWith_diamondBound a r).continuous := by
  ext p
  rw [SetLike.mem_coe, SetLike.mem_coe, StaticGraph.mem_staticDiamond, mem_staticDomain_self_iff,
    sub_zero]

/-- The centre `(0, a)` lies in `D_r(a)` for `r > 0`. -/
theorem zero_mem_staticDiamond {a : X} {r : ℝ} (hr : 0 < r) :
    ((0 : ℝ), a) ∈ StaticGraph.staticDiamond a 0 r := by
  rw [StaticGraph.mem_staticDiamond]
  simpa using hr

/-- `D_r(a)` lies in the ball of radius `r` about `(0, a)`. -/
theorem staticDiamond_subset_ball (a : X) (r : ℝ) :
    (StaticGraph.staticDiamond a 0 r : Set (ℝ × X)) ⊆ ball ((0 : ℝ), a) r := by
  intro p hp
  have hp' : |p.1 - 0| < r - dist a p.2 := StaticGraph.mem_staticDiamond.1 hp
  rw [sub_zero] at hp'
  have h0 := abs_nonneg p.1
  have hd := dist_nonneg (x := a) (y := p.2)
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, dist_comm]
  exact ⟨by linarith, by linarith⟩

/-- **The superlevel sets of `r − d(a, ·)` are compact** when `closedBall a r` is. -/
theorem isCompact_superlevel_diamondBound {a : X} {r : ℝ} (hK : IsCompact (closedBall a r))
    {c : ℝ} (hc : 0 < c) : IsCompact {x : X | c ≤ r - dist a x} := by
  refine hK.of_isClosed_subset
    (isClosed_le continuous_const (continuous_const.sub (continuous_const.dist continuous_id)))
    fun x hx => ?_
  simp only [mem_setOf_eq] at hx
  rw [mem_closedBall, dist_comm]
  linarith

/-- **A small diamond with a compact closed ball lies in every open neighbourhood of `(0, a)`**
(`X` weakly locally compact). -/
theorem exists_staticDiamond_subset [WeaklyLocallyCompactSpace X] {a : X} {V : Set (ℝ × X)}
    (hV : IsOpen V) (h0 : ((0 : ℝ), a) ∈ V) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r, r ≤ r₀ →
      (StaticGraph.staticDiamond a 0 r : Set (ℝ × X)) ⊆ V ∧ IsCompact (closedBall a r) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV _ h0
  obtain ⟨R, hR, hRc⟩ := exists_isCompact_closedBall a
  refine ⟨min δ R, lt_min hδ hR, fun r hr => ⟨?_, ?_⟩⟩
  · refine (staticDiamond_subset_ball a r).trans ((Metric.ball_subset_ball ?_).trans hball)
    exact hr.trans (min_le_left _ _)
  · exact hRc.of_isClosed_subset isClosed_closedBall
      (closedBall_subset_closedBall (hr.trans (min_le_right _ _)))

/-- **`D_r(a)` is preconnected** (`X` geodesic): every point is joined to `(0, a)` by a vertical
segment and a geodesic of the slice `t = 0` from `a`. -/
theorem isPreconnected_staticDiamond [Causal.GeodesicSpace X] (a : X) (r : ℝ) :
    IsPreconnected (StaticGraph.staticDiamond a 0 r : Set (ℝ × X)) := by
  refine isPreconnected_of_forall ((0 : ℝ), a) fun p hp => ?_
  have hp' : |p.1 - 0| < r - dist a p.2 := StaticGraph.mem_staticDiamond.1 hp
  rw [sub_zero] at hp'
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := Causal.GeodesicSpace.exists_geodesic a p.2
  set d := dist a p.2 with hd
  have hd0 : 0 ≤ d := dist_nonneg
  have hγc : ContinuousOn γ (Icc 0 1) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal d)
      fun s hs s' hs' => ?_).continuousOn
    rw [hγ s hs s' hs', Real.coe_toNNReal _ hd0, Real.dist_eq, mul_comm]
  have hrad : ∀ s ∈ Icc (0 : ℝ) 1, dist a (γ s) ≤ d := by
    intro s hs
    have h := hγ 0 ⟨le_rfl, zero_le_one⟩ s hs
    rw [hγ0] at h
    rw [h, zero_sub, abs_neg, abs_of_nonneg hs.1]
    nlinarith [hs.2]
  have h1 : IsPreconnected ((fun s => ((0 : ℝ), γ s)) '' Icc 0 1) :=
    isPreconnected_Icc.image _ (continuousOn_const.prodMk hγc)
  have h2 : IsPreconnected ((fun s : ℝ => (s * p.1, p.2)) '' Icc 0 1) :=
    isPreconnected_Icc.image _
      ((continuous_id.mul continuous_const).prodMk continuous_const).continuousOn
  have hm0 : ((0 : ℝ), a) ∈ (fun s => ((0 : ℝ), γ s)) '' Icc 0 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hγ0]⟩
  have hmp : p ∈ (fun s : ℝ => (s * p.1, p.2)) '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hm1 : ((0 : ℝ), p.2) ∈ (fun s => ((0 : ℝ), γ s)) '' Icc 0 1 :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [hγ1]⟩
  have hm2 : ((0 : ℝ), p.2) ∈ (fun s : ℝ => (s * p.1, p.2)) '' Icc 0 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  refine ⟨_ ∪ _, ?_, Or.inl hm0, Or.inr hmp, h1.union ((0 : ℝ), p.2) hm1 hm2 h2⟩
  rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) <;> refine StaticGraph.mem_staticDiamond.2 ?_
  · have := hrad s hs
    have := abs_nonneg p.1
    simp only [sub_zero, abs_zero]
    linarith
  · have : |s * p.1| ≤ |p.1| := by
      rw [abs_mul, abs_of_nonneg hs.1]
      nlinarith [abs_nonneg p.1, hs.2]
    simp only [sub_zero]
    exact lt_of_le_of_lt this hp'

end Diamond

/-! ## 2. The diamond domain of any static chart -/

section Chart

open SingularChartStructure

variable {N : Type} [TopologicalSpace N] {A : SingularKStructure (-1) N}
  {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph N (ℝ × X)}

/-- **The diamond domain** `M_r = e⁻¹(D_r(a))` of a static chart `e`. -/
abbrev chartDiamond (e : OpenPartialHomeomorph N (ℝ × X)) (a : X) (r : ℝ) : Opens N :=
  chartPreimage e (StaticGraph.staticDiamond a 0 r)

/-- **The slice `t = 0`** of `e⁻¹(W)`. -/
def chartSlice (e : OpenPartialHomeomorph N (ℝ × X)) (W : Opens (ℝ × X)) :
    Set (chartPreimage e W) :=
  {y | (e y).1 = 0}

/-- **The diamond domain is causal, globally hyperbolic, Tarentin and push-up, with the slice
`t = 0` a lean-causal Cauchy surface, acausal and achronal**, for every Causality `C'` for which
`e` is a chart isomorphism onto `staticCausality X`; `closedBall a r` compact, `D_r(a)` in the
target. -/
theorem chartDiamond_causal {C' : Causal.Causality N}
    (he : Causal.ChartIso C' (Causal.staticCausality X) e) {a : X} {r : ℝ}
    (hK : IsCompact (closedBall a r))
    (hD : (StaticGraph.staticDiamond a 0 r : Set (ℝ × X)) ⊆ e.target) :
    let D := (C'.restrict (chartDiamond e a r)).toSubtype
    D.IsCausal ∧ D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp ∧
      D.IsCauchySurface (chartSlice e (StaticGraph.staticDiamond a 0 r)) ∧
      D.IsAcausal (chartSlice e (StaticGraph.staticDiamond a 0 r)) ∧
      D.IsAchronal (chartSlice e (StaticGraph.staticDiamond a 0 r)) := by
  have hf := StaticGraph.lipschitzWith_diamondBound a r
  have key : ∀ W : Opens (ℝ × X),
      W = staticDomain _ _ hf.continuous hf.continuous → (W : Set (ℝ × X)) ⊆ e.target →
      let D := (C'.restrict (chartPreimage e W)).toSubtype
      D.IsCausal ∧ D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp ∧
        D.IsCauchySurface (chartSlice e W) ∧ D.IsAcausal (chartSlice e W) ∧
        D.IsAchronal (chartSlice e W) := by
    rintro W rfl hW
    obtain ⟨h1, h2, h3, h4⟩ := staticChartDomain_causalInputs he hf hf hW
      (fun _ h => isCompact_superlevel_diamondBound hK h)
      (fun _ h => isCompact_superlevel_diamondBound hK h)
    obtain ⟨h5, h6, h7⟩ := staticChartDomain_isCauchySurface he hf hW
      (fun _ h => (isCompact_superlevel_diamondBound hK h).isComplete)
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact key _ (staticDiamond_zero_eq_staticDomain a r) hD

/-- **The diamond domain is connected** (`0 < r`, `D_r(a)` in the target). -/
theorem chartDiamond_connectedSpace {a : X} {r : ℝ} (hr : 0 < r)
    (hD : (StaticGraph.staticDiamond a 0 r : Set (ℝ × X)) ⊆ e.target) :
    ConnectedSpace (chartDiamond e a r) := by
  have hh := e.homeomorphOfImageSubsetSource (s := (chartDiamond e a r : Set N))
    (t := (StaticGraph.staticDiamond a 0 r : Set (ℝ × X))) (chartPreimage_le_chartSource _)
    (image_chartPreimage hD)
  haveI : ConnectedSpace (StaticGraph.staticDiamond a 0 r : Set (ℝ × X)) :=
    isConnected_iff_connectedSpace.1 ⟨⟨_, zero_mem_staticDiamond hr⟩,
      isPreconnected_staticDiamond a r⟩
  exact hh.symm.surjective.connectedSpace hh.symm.continuous

omit [Causal.GeodesicSpace X] in
/-- **The diamond domain is Hausdorff and second countable** (`X` second countable), with no
hypothesis on `N`: it is homeomorphic to `D_r(a)`. -/
theorem chartDiamond_t2Space_secondCountable [SecondCountableTopology X] {a : X} {r : ℝ}
    (hD : (StaticGraph.staticDiamond a 0 r : Set (ℝ × X)) ⊆ e.target) :
    T2Space (chartDiamond e a r) ∧ SecondCountableTopology (chartDiamond e a r) := by
  have hh := e.homeomorphOfImageSubsetSource (s := (chartDiamond e a r : Set N))
    (t := (StaticGraph.staticDiamond a 0 r : Set (ℝ × X))) (chartPreimage_le_chartSource _)
    (image_chartPreimage hD)
  exact ⟨hh.isEmbedding.t2Space, hh.isEmbedding.secondCountableTopology⟩

/-- **A causal curve of record of `e⁻¹(W)` is a static causal curve** between any two parameters
`0 ≤ u < v ≤ 1`, read in `W` (any open `W` of the target). -/
theorem chartPreimage_staticLe_of_isCurve {C' : Causal.Causality N}
    (hC' : C'.toPrecausality = A.precausality)
    (he : Causal.ChartIso C' (Causal.staticCausality X) e) {W : Opens (ℝ × X)}
    (hW : (W : Set (ℝ × X)) ⊆ e.target) {γ : ℝ → chartPreimage e W}
    (hγ : (A.restrictOpens (chartPreimage e W)).IsCurve (KLe (-1)) γ) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u < v) (hv : v ≤ 1) :
    Causal.staticLe (W : Set (ℝ × X)) (e (γ u)) (e (γ v)) := by
  have hiso := isCausalIso_restrict_of_chartIso he (chartPreimage_le_chartSource _)
    (image_chartPreimage hW)
  have hj : CurveJoin ((A.restrictOpens (chartPreimage e W)).IsCurve (KLe (-1)))
      (⊤ : Opens (chartPreimage e W)) (γ u) (γ v) :=
    ⟨fun r => γ (u + (v - u) * r), hγ.comp_affine hu huv hv, fun _ _ => trivial, by simp,
      by simp⟩
  have hle : ((C'.restrict (chartPreimage e W)).toSubtype).le ⊤ (γ u) (γ v) := by
    show ((C'.restrict (chartPreimage e W)).toSubtype).toPrecausality.le _ _ _
    rw [toPrecausality_restrict_toSubtype hC']
    exact Relation.TransGen.single hj
  have h2 := hiso.le_top_iff.1 hle
  exact Causal.staticLe.mono h2 (Causal.imageOpens_le _)

omit [Causal.GeodesicSpace X] in
/-- **The slice `t = 0` is closed** in `e⁻¹(W)`. -/
theorem isClosed_chartSlice {W : Opens (ℝ × X)} : IsClosed (chartSlice e W) :=
  isClosed_eq (continuous_fst.comp (e.continuousOn.comp_continuous continuous_subtype_val
    fun y => y.2.1)) continuous_const

/-- **The slice `t = 0` is acausal for the causal curves of record.** -/
theorem chartPreimage_isAcausal_slice {C' : Causal.Causality N}
    (hC' : C'.toPrecausality = A.precausality)
    (he : Causal.ChartIso C' (Causal.staticCausality X) e) {W : Opens (ℝ × X)}
    (hW : (W : Set (ℝ × X)) ⊆ e.target) :
    (A.restrictOpens (chartPreimage e W)).IsAcausal (chartSlice e W) := by
  rintro γ hγ - h0 h1 ⟨s, hs, hne⟩
  apply hne
  have h0' : (e (γ 0)).1 = 0 := h0
  have h1' : (e (γ 1)).1 = 0 := h1
  have key : e (γ s) = e (γ 0) := by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]
    · have hle0 := chartPreimage_staticLe_of_isCurve hC' he hW hγ le_rfl h hs.2
      have ht1 : (e (γ s)).1 ≤ 0 := by
        rcases hs.2.eq_or_lt with h' | h'
        · rw [h']; exact h1'.le
        · exact (chartPreimage_staticLe_of_isCurve hC' he hW hγ h.le h' le_rfl).1.trans h1'.le
      exact (hle0.eq_of_fst_eq (by linarith [hle0.1])).symm
  exact Subtype.ext (e.injOn (γ s).2.1 (γ 0).2.1 key)

/-- **The slice `t = 0` is edgeless**, with the neighbourhood all of `e⁻¹(W)` at every point. -/
theorem chartPreimage_isEdgeless_slice {C' : Causal.Causality N}
    (hC' : C'.toPrecausality = A.precausality)
    (he : Causal.ChartIso C' (Causal.staticCausality X) e) {W : Opens (ℝ × X)}
    (hW : (W : Set (ℝ × X)) ⊆ e.target) :
    (A.restrictOpens (chartPreimage e W)).IsEdgeless (chartSlice e W) := by
  have hac := chartPreimage_isAcausal_slice hC' he hW
  refine ⟨IsAchronalFor.isLocallyAchronalFor hac.isAchronal, fun x hx => ⟨univ, univ_mem, ?_⟩⟩
  rintro γ hγ - ⟨δ, hδ, -, hδ0, hδ1⟩ ⟨η, hη, -, hη0, hη1⟩
  have hx' : (e x).1 = 0 := hx
  have ha : (e (γ 0)).1 ≤ 0 := by
    have := (chartPreimage_staticLe_of_isCurve hC' he hW (hδ.mono fun _ _ h => KLt.kle h) le_rfl
      zero_lt_one le_rfl).1
    rw [hδ0, hδ1, hx'] at this
    exact this
  have hb : 0 ≤ (e (γ 1)).1 := by
    have := (chartPreimage_staticLe_of_isCurve hC' he hW (hη.mono fun _ _ h => KLt.kle h) le_rfl
      zero_lt_one le_rfl).1
    rw [hη0, hη1, hx'] at this
    exact this
  have hc : ContinuousOn (fun s => (e (γ s : N)).1) (Icc 0 1) :=
    continuous_fst.comp_continuousOn (e.continuousOn.comp
      (continuous_subtype_val.comp_continuousOn hγ.1) fun s _ => (γ s).2.1)
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc zero_le_one hc ⟨ha, hb⟩
  exact ⟨s, hs, hfs⟩

omit [Causal.GeodesicSpace X] in
/-- **The `C¹` space-like clause off the line**: if every regular point of the source of `e` lies
in the source of an isomorphism `Γ` onto `ũAdS₃` whose time is the static time of `e` up to a
constant `t₀`, then `(t = 0) ∩ (e⁻¹(W))*` is a `C¹` embedded space-like surface (it is read in `Γ`
as the slice `θ = t₀`). -/
theorem chartPreimage_isSpacelikeC1_slice {t₀ : ℝ}
    (hreg : ∀ y ∈ e.source, y ∉ A.sing → ∃ Γ : OpenPartialHomeomorph N (AdSCover 2),
      A.IsIso adsCoverStructure Γ ∧ y ∈ Γ.source ∧
        ∀ z ∈ Γ.source, z ∈ e.source → (Γ z).angle = (e z).1 + t₀) {W : Opens (ℝ × X)} :
    (A.restrictOpens (chartPreimage e W)).IsSpacelikeC1
      (chartSlice e W ∩ (A.restrictOpens (chartPreimage e W)).singᶜ) := by
  apply IsSpacelikeC1.of_local
  rintro y ⟨-, hys⟩
  have hys' : (y : N) ∉ A.sing := hys
  obtain ⟨Γ, hΓ, hyΓ, hang⟩ := hreg y y.2.1 hys'
  have hι := A.isIso_restrictOpens_incl (chartPreimage e W) ⟨y⟩
  set Φ := ((chartPreimage e W).openPartialHomeomorphSubtypeCoe ⟨y⟩).trans Γ with hΦdef
  have hΦ : (A.restrictOpens (chartPreimage e W)).IsIso adsCoverStructure Φ := hι.trans hΓ
  have hψ := hΦ.symm
  have hΦs : ∀ x, x ∈ Φ.source ↔ (x : N) ∈ Γ.source := by
    intro x
    rw [hΦdef, OpenPartialHomeomorph.trans_source,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source]
    simp
  have hΦa : ∀ x ∈ Φ.source, (Φ x).angle = (e x).1 + t₀ := fun x hx =>
    hang x ((hΦs x).1 hx) x.2.1
  have hT' : adsCoverStructure.IsSpacelikeC1 (adsSlice t₀ ∩ Φ.symm.source) :=
    IsSpacelikeC1.of_local fun z hz => ⟨Φ.symm.source, Φ.symm.open_source, hz.2,
      adsSlice t₀ ∩ adsCoverStructure.singᶜ, adsCoverStructure_isSpacelikeC1_adsSlice t₀,
      fun w hw => ⟨hw.1.1, by simp⟩, fun w hw => ⟨hw.1.1, hw.2⟩⟩
  have hB1 := hψ.isSpacelikeC1_image inter_subset_right (fun w _ => by simp) hT'
  refine ⟨Φ.source, Φ.open_source, (hΦs y).2 hyΓ, _, hB1, ?_, ?_⟩
  · rintro x ⟨⟨hxT, -⟩, hxΦ⟩
    refine ⟨Φ x, ⟨?_, Φ.map_source hxΦ⟩, Φ.left_inv hxΦ⟩
    show (Φ x).angle = t₀
    rw [hΦa x hxΦ]
    have hxT' : (e x).1 = 0 := hxT
    rw [hxT', zero_add]
  · rintro _ ⟨⟨z, ⟨hz0, hzs⟩, rfl⟩, hxΦ⟩
    have hzx : Φ (Φ.symm z) = z := Φ.right_inv hzs
    refine ⟨?_, fun hsing => ?_⟩
    · show (e (Φ.symm z : N)).1 = 0
      have h1 := hΦa _ hxΦ
      rw [hzx] at h1
      have hz0' : z.angle = t₀ := hz0
      linarith
    · have := (hψ.1 z hzs).1 hsing
      simp at this

/-- **The slice `t = 0` of the diamond domain is a Cauchy surface of record**, for every
Causality `C'` of record. -/
theorem chartDiamond_isCauchySurfaceFor
    (hiso : ∀ C' : Causal.Causality N, C'.toPrecausality = A.precausality →
      Causal.ChartIso C' (Causal.staticCausality X) e) {t₀ : ℝ}
    (hreg : ∀ y ∈ e.source, y ∉ A.sing → ∃ Γ : OpenPartialHomeomorph N (AdSCover 2),
      A.IsIso adsCoverStructure Γ ∧ y ∈ Γ.source ∧
        ∀ z ∈ Γ.source, z ∈ e.source → (Γ z).angle = (e z).1 + t₀) {a : X} {r : ℝ}
    (hK : IsCompact (closedBall a r))
    (hD : (StaticGraph.staticDiamond a 0 r : Set (ℝ × X)) ⊆ e.target)
    {C' : Causal.Causality N} (hC' : C'.toPrecausality = A.precausality) :
    (A.restrictOpens (chartDiamond e a r)).IsCauchySurfaceFor
      ((C'.restrict (chartDiamond e a r)).toSubtype) (chartSlice e (StaticGraph.staticDiamond a 0 r)) := by
  have hac := chartPreimage_isAcausal_slice hC' (hiso C' hC') hD
  obtain ⟨-, -, -, -, hS, hacc, hach⟩ := chartDiamond_causal (hiso C' hC') hK hD
  exact ⟨toPrecausality_restrict_toSubtype hC', ⟨isClosed_chartSlice,
    chartPreimage_isEdgeless_slice hC' (hiso C' hC') hD, hac.isLocallyAchronalFor,
    chartPreimage_isSpacelikeC1_slice hreg⟩, hac, hacc, hach, hS⟩

/-- **The diamond domain of any static chart of a particle structure is a member of the Cauchy
class** (DEC-286), connected, for every Causality `C'` of record, the slice `t = 0` a Cauchy
surface of record. -/
theorem chartDiamond_cauchyExtensionTargets [SecondCountableTopology X]
    (hA : A.IsParticleStructure)
    (hiso : ∀ C' : Causal.Causality N, C'.toPrecausality = A.precausality →
      Causal.ChartIso C' (Causal.staticCausality X) e) {t₀ : ℝ}
    (hreg : ∀ y ∈ e.source, y ∉ A.sing → ∃ Γ : OpenPartialHomeomorph N (AdSCover 2),
      A.IsIso adsCoverStructure Γ ∧ y ∈ Γ.source ∧
        ∀ z ∈ Γ.source, z ∈ e.source → (Γ z).angle = (e z).1 + t₀) {a : X} {r : ℝ}
    (hr : 0 < r) (hK : IsCompact (closedBall a r))
    (hD : (StaticGraph.staticDiamond a 0 r : Set (ℝ × X)) ⊆ e.target) :
    ConnectedSpace (chartDiamond e a r) ∧
      ∀ C' : Causal.Causality N, C'.toPrecausality = A.precausality →
        cauchyExtensionTargets (chartDiamond e a r) (A.restrictOpens (chartDiamond e a r))
            ((C'.restrict (chartDiamond e a r)).toSubtype) ∧
          (A.restrictOpens (chartDiamond e a r)).IsCauchySurfaceFor
            ((C'.restrict (chartDiamond e a r)).toSubtype)
            (chartSlice e (StaticGraph.staticDiamond a 0 r)) := by
  obtain ⟨hT2, hSC⟩ := chartDiamond_t2Space_secondCountable (e := e) hD
  have hB : (A.restrictOpens (chartDiamond e a r)).IsParticleStructure := hA.restrictOpens
  refine ⟨chartDiamond_connectedSpace hr hD, fun C' hC' => ?_⟩
  have hS := chartDiamond_isCauchySurfaceFor hiso hreg hK hD hC'
  obtain ⟨hcaus, -⟩ := chartDiamond_causal (hiso C' hC') hK hD
  exact ⟨⟨⟨⟨hT2, hSC, hB⟩, hcaus⟩, _, hS⟩, hS⟩

end Chart

/-! ## 3. The regular static chart -/

namespace SingularChartStructure

variable {M : Type} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **The static chart at a regular point, centred in time** (κ = −1): for `x ∉ A.sing`, an open
partial homeomorphism `e : M → ℝ × AdSHemi 2` (the chart `ψ` onto `ũAdS₃`, then
`adsStaticHomeo`, then the time translation by `−θ(ψ x)`) with `x ∈ e.source`, `(e x).1 = 0`, no
singular point in its source, a `Causal.ChartIso` from every Causality of record onto
`staticCausality (AdSHemi 2)`, and `hreg` with `Γ = ψ` and the offset `t₀ = θ(ψ x)`. -/
theorem exists_regularStaticChart {x : M} (hx : x ∉ A.sing) :
    ∃ (e : OpenPartialHomeomorph M (ℝ × AdSHemi 2)) (t₀ : ℝ), x ∈ e.source ∧ (e x).1 = 0 ∧
      e.source ⊆ A.singᶜ ∧
      (∀ C : Causal.Causality M, C.toPrecausality = A.precausality →
        Causal.ChartIso C (Causal.staticCausality (AdSHemi 2)) e) ∧
      ∀ y ∈ e.source, y ∉ A.sing → ∃ Γ : OpenPartialHomeomorph M (AdSCover 2),
        A.IsIso adsCoverStructure Γ ∧ y ∈ Γ.source ∧
          ∀ z ∈ Γ.source, z ∈ e.source → (Γ z).angle = (e z).1 + t₀ := by
  obtain ⟨ψ, hxψ, hψs, hψ⟩ := exists_isIso_adsCover hx
  set t₀ := (ψ x).angle with ht₀
  set e : OpenPartialHomeomorph M (ℝ × AdSHemi 2) :=
    (ψ.trans adsStaticHomeo.toOpenPartialHomeomorph).trans
      (staticShift (-t₀)).toOpenPartialHomeomorph with he
  have hes : e.source = ψ.source := by simp [he]
  have hea : ∀ z, (e z).1 = (ψ z).angle - t₀ := fun z => by
    simp [he, sub_eq_add_neg]
  refine ⟨e, t₀, hes ▸ hxψ, by rw [hea, ht₀, sub_self], hes ▸ hψs, fun C hC => ?_,
    fun y hy _ => ⟨ψ, hψ, hes ▸ hy, fun z _ _ => by rw [hea]; ring⟩⟩
  exact ChartIso.trans_isCausalIso
    (ChartIso.trans_isCausalIso (hψ.chartIso hC rfl) isCausalIso_adsStaticHomeo)
    (isCausalIso_staticShift (-t₀))

end SingularChartStructure

/-! ## 4. Cauchy-class neighbourhoods at every point -/

open SingularChartStructure in
/-- **Every regular point of a particle structure has arbitrarily small open neighbourhoods in
the Cauchy class, the point on a Cauchy surface of record** (κ = −1, N43 § 4, DEC-286): for
`x ∉ A.sing` and every neighbourhood `N` of `x`, an open `M' ⊆ N` containing `x`, connected, with
no singular point, and `T ⊆ M'` containing `x`, such that for every Causality `C'` of record, with
`B = A.restrictOpens M'` and `D = (C'.restrict M').toSubtype`, `(M', B, D)` is a member of
`cauchyExtensionTargets` and `T` is a Cauchy surface of record of `B` for `D`. No Hausdorff or
countability hypothesis on `M`. -/
theorem exists_particleCauchyLocal_regular {M : Type} [TopologicalSpace M]
    {A : SingularKStructure (-1) M} (hA : A.IsParticleStructure) {x : M} (hx : x ∉ A.sing)
    {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ M' : Opens M, (M' : Set M) ⊆ N ∧ ∃ hxM : x ∈ M', ∃ T : Set M',
      (⟨x, hxM⟩ : M') ∈ T ∧ (A.restrictOpens M').sing = ∅ ∧ ConnectedSpace M' ∧
      ∀ C' : Causal.Causality M, C'.toPrecausality = A.precausality →
        cauchyExtensionTargets M' (A.restrictOpens M') ((C'.restrict M').toSubtype) ∧
          (A.restrictOpens M').IsCauchySurfaceFor ((C'.restrict M').toSubtype) T := by
  obtain ⟨e, t₀, hxs, hex0, hsrc, hiso, hreg⟩ := exists_regularStaticChart (A := A) hx
  haveI := AdSHemi.separableSpace 2
  haveI : SecondCountableTopology (AdSHemi 2) := inferInstance
  set a := (e x).2 with ha
  have hex : e x = ((0 : ℝ), a) := Prod.ext hex0 rfl
  set V := e '' (e.source ∩ interior N) with hV
  have hVo : IsOpen V := e.isOpen_image_source_inter isOpen_interior
  have h0 : ((0 : ℝ), a) ∈ V := ⟨x, ⟨hxs, mem_interior_iff_mem_nhds.2 hN⟩, hex⟩
  have hVt : V ⊆ e.target := by
    rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
    exact e.map_source hz
  obtain ⟨r, hr, hsub⟩ := exists_staticDiamond_subset hVo h0
  obtain ⟨hDV, hK⟩ := hsub r le_rfl
  have hD : (StaticGraph.staticDiamond a 0 r : Set (ℝ × AdSHemi 2)) ⊆ e.target := hDV.trans hVt
  have hxM : x ∈ chartDiamond e a r :=
    ⟨hxs, by
      show e x ∈ (StaticGraph.staticDiamond a 0 r : Set _)
      rw [hex]
      exact zero_mem_staticDiamond hr⟩
  obtain ⟨hconn, hall⟩ := chartDiamond_cauchyExtensionTargets hA hiso hreg hr hK hD
  refine ⟨chartDiamond e a r, fun y hy => ?_, hxM, chartSlice e (StaticGraph.staticDiamond a 0 r),
    hex0, ?_, hconn, hall⟩
  · obtain ⟨z, ⟨hzs, hzN⟩, hze⟩ := hDV hy.2
    rw [← e.injOn hzs hy.1 hze]
    exact interior_subset hzN
  · refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
    rw [restrictOpens_sing] at hy
    exact hsrc y.2.1 hy

open SingularChartStructure in
/-- **Every point of a particle structure has arbitrarily small open neighbourhoods in the
Cauchy class, the point on a Cauchy surface of record** (κ = −1; the regular case here, the
singular case `exists_particleCauchyLocal`): `x` is singular for the restricted structure iff it
is singular for `A`. -/
theorem exists_particleCauchyLocal_all {M : Type} [TopologicalSpace M]
    {A : SingularKStructure (-1) M} (hA : A.IsParticleStructure) (x : M) {N : Set M}
    (hN : N ∈ 𝓝 x) :
    ∃ M' : Opens M, (M' : Set M) ⊆ N ∧ ∃ hxM : x ∈ M', ∃ T : Set M',
      (⟨x, hxM⟩ : M') ∈ T ∧ ((⟨x, hxM⟩ : M') ∈ (A.restrictOpens M').sing ↔ x ∈ A.sing) ∧
      ConnectedSpace M' ∧
      ∀ C' : Causal.Causality M, C'.toPrecausality = A.precausality →
        cauchyExtensionTargets M' (A.restrictOpens M') ((C'.restrict M').toSubtype) ∧
          (A.restrictOpens M').IsCauchySurfaceFor ((C'.restrict M').toSubtype) T := by
  by_cases hx : x ∈ A.sing
  · obtain ⟨M', hM'N, hxM, T, ⟨hxT, hxs⟩, hconn, hall⟩ := exists_particleCauchyLocal hA hx hN
    exact ⟨M', hM'N, hxM, T, hxT, ⟨fun _ => hx, fun _ => hxs⟩, hconn, hall⟩
  · obtain ⟨M', hM'N, hxM, T, hxT, hempty, hconn, hall⟩ :=
      exists_particleCauchyLocal_regular hA hx hN
    refine ⟨M', hM'N, hxM, T, hxT, ⟨fun h => ?_, fun h => absurd h hx⟩, hconn, hall⟩
    rw [hempty] at h
    exact h.elim

open SingularChartStructure in
/-- **A Cauchy-class neighbourhood of `x`**: an open set `U ∋ x`, connected, such that for every
Causality `C'` of record the restriction to `U` is a member of the Cauchy class with a Cauchy
surface of record through `x`. -/
def IsCauchyNbhd {M : Type} [TopologicalSpace M] (A : SingularKStructure (-1) M) (x : M)
    (U : Set M) : Prop :=
  ∃ hU : IsOpen U, ∃ hxU : x ∈ U, ConnectedSpace U ∧ ∃ T : Set U, (⟨x, hxU⟩ : U) ∈ T ∧
    ∀ C' : Causal.Causality M, C'.toPrecausality = A.precausality →
      cauchyExtensionTargets (⟨U, hU⟩ : Opens M) (A.restrictOpens ⟨U, hU⟩)
          ((C'.restrict ⟨U, hU⟩).toSubtype) ∧
        (A.restrictOpens ⟨U, hU⟩).IsCauchySurfaceFor ((C'.restrict ⟨U, hU⟩).toSubtype) T

/-- **Local global hyperbolicity of record** (N43 § 4): at every point of a particle structure at
κ = −1, the Cauchy-class neighbourhoods form a basis of the neighbourhood filter. -/
theorem hasBasis_cauchyLocal {M : Type} [TopologicalSpace M] {A : SingularKStructure (-1) M}
    (hA : A.IsParticleStructure) (x : M) : (𝓝 x).HasBasis (IsCauchyNbhd A x) id := by
  refine ⟨fun t => ⟨fun ht => ?_, fun ⟨U, hU, hUt⟩ => ?_⟩⟩
  · obtain ⟨M', hM't, hxM, T, hxT, -, hconn, hall⟩ := exists_particleCauchyLocal_all hA x ht
    exact ⟨(M' : Set M), ⟨M'.isOpen, hxM, hconn, T, hxT, hall⟩, hM't⟩
  · obtain ⟨hUo, hxU, -⟩ := hU
    exact Filter.mem_of_superset (hUo.mem_nhds hxU) hUt

/-! ## 5. Instances -/

open SingularChartStructure in
/-- **Instance**: the elliptic circle of cone angle `π` (singular set non-empty). At a regular
point `x` of its model `e(𝔢(L))` at κ = −1, an open `M'` containing `x` with no singular point and
`T ⊆ M'` through `x`, `(M', B, D)` in the Cauchy class and `T` a Cauchy surface of record of `B`
for `D`, `D` the restriction of the Causality of record `adsParticleCausality`. -/
theorem exists_particleCauchyLocal_regular_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure),
      C.coneAngle = Real.pi ∧ (Δ.liftedSusp.kSuspStructure (-1)).sing.Nonempty ∧
      ∃ x : Susp (BiSusp L), x ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
      ∃ (M' : Opens (Susp (BiSusp L))) (hxM : x ∈ M') (T : Set M'),
        (⟨x, hxM⟩ : M') ∈ T ∧ ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M').sing = ∅ ∧
        cauchyExtensionTargets M' ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M')
          ((((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).restrict M').toSubtype) ∧
        ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M').IsCauchySurfaceFor
          ((((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).restrict M').toSubtype)
          T := by
  obtain ⟨L, _, C, Δ, hθ, h⟩ := exists_isMassiveParticleStructure
  obtain ⟨hA, x₀, hx₀⟩ := h (-1)
  have hP := hA.isParticleStructure
  obtain ⟨x, -, hx⟩ := hP.exists_notMem_sing isOpen_univ (mem_univ x₀)
  obtain ⟨M', -, hxM, T, hxT, hempty, -, hall⟩ := exists_particleCauchyLocal_regular hP hx univ_mem
  obtain ⟨hK, hS⟩ := hall _ (adsParticleCausality_toPrecausality _ hP)
  exact ⟨L, inferInstance, C, Δ, hP, hθ, ⟨x₀, hx₀⟩, x, hx, M', hxM, T, hxT, hempty, hK, hS⟩

/-- **Instance**: `ũAdS₃` (a particle structure with no singular point) at `mk 0 0`: the
Cauchy-class neighbourhoods form a basis of its neighbourhood filter. -/
theorem adsCover_cauchyLocal_instance :
    (𝓝 (AdSCover.mk 0 0 : AdSCover 2)).HasBasis
      (IsCauchyNbhd adsCoverStructure (AdSCover.mk 0 0)) id :=
  hasBasis_cauchyLocal adsCoverStructure_isParticleStructure _

end GX
