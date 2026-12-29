import GX.BBS.InteractionMaximal

/-!
# BBS § 3.6 and § 6.5: a spacetime with a Cauchy surface has the clause of record at its interactions

Target `T-bbs-s6-clause-cauchy` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`), towards the second paragraph of `bbsrem:uniqueness_maximal_globally_hyperbolic` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2773–2779). `l.` is a line of that file. 0 `sorry`, standard axioms only.

* **`bbsrem:uniqueness_maximal_globally_hyperbolic`** — `colI_v1.tex:2766` — `exists_unique_maximal_of_cauchy`, for the second paragraph, l.2773–2777; the first is `GX.InteractionExists.exists_two_maximal_extensions`; marked under DEC-352. Not certified: an `M` with no Cauchy surface before all the interactions, or none after all of them (SCOPE (b)); the reference to [colII].

> Hence, we can extend the notion of causal curves, allowing them to cross an interaction or a space-like singular line, or to go for a while along a time-like or a light-like singular line. (l.1032–1033)

> However, the uniqueness of the maximal globally hyperbolic extension holds in the case of interactions, if one stipulates than no new interactions can be introduced. (l.2773–2774)

At an interaction the causal curve of record has a clause (`GX.SingularChartStructure.IsCurveV`, DEC-269 (c)): it comes from the closed past light cone and goes to the closed future light cone. `HasClause A` says that every causal curve that is only continuous at the interactions has it. It was a hypothesis on `M` in `GX.InteractionExtension` and `GX.InteractionMaximal`. Here it is proved for every `M` with a Cauchy surface whose singular lines near the interactions are particles.

## Main declarations

* **`hasClause_of_near`**: a singular AdS spacetime with a Cauchy surface (`IsCauchySurfaceV`, the curves of record), the singular lines near its interactions being particles (`HasParticlesNear`), has `HasClause`. **`hasClause_of_cauchy`**: with `HasParticleLines`. `isCurveV_iff_of_cauchy`: the two notions of causal curve agree.
* **The second paragraph without the hypothesis** `exists_unique_maximal_of_cauchy`, `exists_greatest_of_cauchy`, `exists_two_maximal_of_cauchy`.
* **No imprisonment** `exists_limit_of_cauchy`: in a Hausdorff `M` with a Cauchy surface, a causal curve that stays in a compact subset of an open part with particles only has a limit. `exists_limit_of_isCompact`: for a Causality, from three properties of `S`: acausal, without edge, met by the curves with no limit that come back for ever to a compact set.
* **The reduction to the link** `IsApproach.valIn`: the link `Σ` is compact, its singular points are in the hyperbolic regions, no causal curve of `Σ` is imprisoned in `dS²(Σ)` (`HasNoImprisonedCurve`); then a causal curve that tends to the vertex of `e(Σ)` comes from the closed past cone, and one that leaves it goes in the closed future cone.
* **The link of an interaction** of a spacetime with a Cauchy surface: compact (`compactSpace_of_vertex`, `M` being a manifold), `hasNoImprisonedCurve_of_cauchy`, causal (`no_closed_curve_of_cauchy`).
* **Instance** `instance_clause`: every hypothesis at once, with one interaction.

## The proof

Let `c = r n` tend to the vertex, `r → 0`, `n` in `Σ`, towards the future.
*The closed future cone* is not left, and there `Q ≤ 0` decreases to its limit `0`; so `Q = 0`, the direction is constant and `r` increases, against `r → 0` (`IsApproach.false_of_valIn`). *The closed past cone* is not entered; if `c` is in it at times as late as one wants, it is always in it. Else `n` is in `dS²(Σ)` from a time on.
*One chart.* If `n` stays in a compact part of one chart, project `X_{-1}` centrally: points in causal relation are sent to points in causal relation for `ℝ^{1,2}`, a relation that adds up, and at the limit `0` is after a space-like vector (`false_of_chart`).
*Photons.* On the hyperboloid, what is after a point close to a photon of `∂ℍ²₊`, and what is before a point close to one of `∂ℍ²₋`, is close to it (`slope_dist`, `exists_photon_nhds`). So near a photon `n` would stay in one chart: `n` is in a compact part `K` of `dS²(Σ)`.
*Imprisonment.* `ε n`, at constant `Q = ε²`, is a causal curve of `M` in a compact set. If it has a limit, `n` converges and one chart is enough. Else let `Ω` be its limit set. From a point of `Ω` one goes down, and up, by a causal curve to another point of `Ω` on a sphere of a static chart; so if `S` did not meet `Ω`, a causal curve without end point would stay near `Ω` and miss `S`. Let `q ∈ S ∩ Ω`, `w ≤ q ≤ v` in `Ω` close to `q`. A vertical line through `w` meets `S`, which has no edge at `q`, strictly after `w`, and one through `v` strictly before `v`. The curve is near `v`, then near `w`: it goes from `S` to `S`, against acausality.

## Hypothesis checklist

| the target | here |
|---|---|
| `M` a Hausdorff singular AdS spacetime | ✓ `IsSingularAdSSpacetime` (Hausdorff is in it) |
| `M` has a Cauchy surface | ✓ `IsCauchySurfaceV A S₀`, any `S₀`, compact or not |
| (not in the title) the singular lines near the interactions are particles | ⚠ ADDED, `HasParticlesNear`: SCOPE (a) |
| « causal » link | ✓ not needed; derived, `no_closed_curve_of_cauchy` |
| second countable | ✓ not needed for `HasClause`; asked by the theorems on extensions (DEC-274 (a)) |

## SCOPE (disclosed)

* **(a) Particles near the interactions**: a singular point close to an interaction, and different from it, is on a time-like line, of any cone angle. It is l.2276–2277, « only massive particules », which § 6 states with « no interaction »; l.2773 allows the interactions and says nothing of other lines. With a tachyon, a photon or a BTZ-like line through the interaction nothing is claimed; far from the interactions such lines are allowed in `hasClause_of_near`.
* **(b) That `S₁` and `S₂` exist** in section 9 is presupposed by l.2775–2777, and asked; where there are none, nothing is said. « Extension » and its other readings are those of `GX.InteractionMaximal`. The particles of `M` and of its extensions have any cone angle; that the maximal extension has only cone angles `< 2π` if `M` has is not stated. In the instance `S₁` and `S₂` are not compact.
* **(c)** `HasNoImprisonedCurve` is about curves in the points of `Σ` that are neither in `ℍ²±(Σ)` nor photons, here regular points.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the strict imports. `exists_curve_of_chain` is `GX.CauchyReach.exists_curve_of_chain` in an open set.
-/

noncomputable section
open Set Filter Topology TopologicalSpace Metric
open scoped NNReal
open GX.SingularChartStructure GX.CollisionCauchy GX.InteractionExtension GX.InteractionMaximal

namespace GX.InteractionClauseCauchy

/-! ## 1. A causal curve in a compact set, of a locally static Causality -/

section Static

variable {N : Type*} [TopologicalSpace N] {C : Causal.Causality N}

/-- A ball of a static chart, in an open `O`: its two relations are those of `C` in `O`. -/
theorem exists_ball (hl : GX.CauchyTrap.IsLocStatic C) (O : Opens N) {x : N} (hx : x ∈ O) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X) (e : OpenPartialHomeomorph N (ℝ × X)) (R : ℝ), x ∈ e.source ∧ 0 < R ∧
      IsCompact (closedBall (e x) R) ∧ closedBall (e x) R ⊆ e.target ∧ (∀ p ∈ closedBall (e x) R, e.symm p ∈ O) ∧
      (∀ p ∈ closedBall (e x) R, ∀ q ∈ closedBall (e x) R, (dist p.2 q.2 ≤ q.1 - p.1 → C.le O (e.symm p) (e.symm q)) ∧
        (dist p.2 q.2 < q.1 - p.1 → C.lt O (e.symm p) (e.symm q))) ∧
      ∀ a b, C.le (Causal.chartSource e) a b → dist (e a).2 (e b).2 ≤ (e b).1 - (e a).1 := by
  obtain ⟨X, _, _, _, e, hxe, he⟩ := hl x
  obtain ⟨r₁, h₁, hsub⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm O.isOpen) (e x) ⟨e.map_source hxe, by show e.symm (e x) ∈ O; rwa [e.left_inv hxe]⟩
  obtain ⟨r₂, h₂, hcpt⟩ := Metric.exists_isCompact_closedBall (e x)
  have hr : 0 < min (r₁ / 8) r₂ := lt_min (by linarith) h₂
  have hm := min_le_left (r₁ / 8) r₂
  have hB : closedBall (e x) (min (r₁ / 8) r₂) ⊆ e.target ∩ e.symm ⁻¹' O := (closedBall_subset_ball (by linarith)).trans hsub
  refine ⟨X, _, ‹_›, e, min (r₁ / 8) r₂, hxe, hr, hcpt.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (min_le_right _ _)),
    fun p hp => (hB hp).1, fun p hp => (hB hp).2, fun p hp q hq => ?_, fun a b h => ?_⟩
  · have hp' := mem_closedBall.1 hp
    have hq' := mem_closedBall.1 hq
    have h3 : q.1 - p.1 < r₁ / 2 := by
      have a1 : |q.1 - p.1| ≤ dist q p := by rw [← Real.dist_eq]; exact le_max_left _ _
      have := dist_triangle_right q p (e x)
      linarith [le_abs_self (q.1 - p.1)]
    have hin : ball p (r₁ / 2) ⊆ e.target ∩ e.symm ⁻¹' O := fun w hw => hsub (mem_ball.2 (by linarith [mem_ball.1 hw, dist_triangle w p (e x)]))
    exact GX.CauchyTrap.rel_of_ball he (N := O) (fun w hw => (hin hw).1) (fun w hw => (hin hw).2) h3
  · have := (he _ le_rfl a (C.le_mem_left h) b (C.le_mem_right h)).1.1 h
    rw [Causal.staticCausality.le_iff] at this
    exact this.dist_le

/-- The last time off an open set. -/
theorem exists_last_off {γ : ℝ → N} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b)) {V : Set N} (hV : IsOpen V) (hab : a ≤ b) (ha : γ a ∉ V) (hb : γ b ∈ V) :
    ∃ s ∈ Ico a b, γ s ∉ V ∧ ∀ u ∈ Ioc s b, γ u ∈ V := by
  have hK : IsCompact (Icc a b ∩ γ ⁻¹' Vᶜ) := isCompact_Icc.of_isClosed_subset (hγ.preimage_isClosed_of_isClosed isClosed_Icc hV.isClosed_compl) inter_subset_left
  obtain ⟨s, ⟨hs, hsV⟩, hm⟩ := hK.exists_isGreatest ⟨a, ⟨le_rfl, hab⟩, ha⟩
  refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun e => hsV (e ▸ hb)⟩, hsV, fun u hu => ?_⟩
  by_contra hn
  exact not_le.2 hu.1 (hm ⟨⟨hs.1.trans hu.1.le, hu.2⟩, hn⟩)

/-- The first time off an open set. -/
theorem exists_first_off {γ : ℝ → N} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b)) {V : Set N} (hV : IsOpen V) (hab : a ≤ b) (ha : γ a ∈ V) (hb : γ b ∉ V) :
    ∃ s ∈ Ioc a b, γ s ∉ V ∧ ∀ u ∈ Ico a s, γ u ∈ V := by
  have hK : IsCompact (Icc a b ∩ γ ⁻¹' Vᶜ) := isCompact_Icc.of_isClosed_subset (hγ.preimage_isClosed_of_isClosed isClosed_Icc hV.isClosed_compl) inter_subset_left
  obtain ⟨s, ⟨hs, hsV⟩, hm⟩ := hK.exists_isLeast ⟨b, ⟨hab, le_rfl⟩, hb⟩
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun e => hsV (e ▸ ha), hs.2⟩, hsV, fun u hu => ?_⟩
  by_contra hn
  exact not_le.2 hu.2 (hm ⟨⟨hu.1, hu.2.le.trans hs.2⟩, hn⟩)

variable {X : Type*} [MetricSpace X] {e : OpenPartialHomeomorph N (ℝ × X)} {c₀ : ℝ × X} {r : ℝ} {d : ℝ → N}

/-- **A causal curve that stays in a compact ball of a static chart has a limit.** -/
theorem exists_limit_of_ball (hst : ∀ a b, C.le (Causal.chartSource e) a b → dist (e a).2 (e b).2 ≤ (e b).1 - (e a).1) (hK : IsCompact (closedBall c₀ r))
    (ht : closedBall c₀ r ⊆ e.target) (hd : C.CausalCurveIn ⊤ (Ici 0) d) {T : ℝ} (hT : 0 ≤ T) (h : ∀ t ≥ T, d t ∈ e.source ∧ e (d t) ∈ closedBall c₀ r) :
    ∃ z, Tendsto d atTop (𝓝 z) := by
  have hle : ∀ s t, T ≤ s → s ≤ t → dist (e (d s)).2 (e (d t)).2 ≤ (e (d t)).1 - (e (d s)).1 := fun s t hs hst' => by
    refine hst _ _ (Causal.Causality.CausalCurveOn.le_of_le ((hd.curve s (hT.trans hs) t (hT.trans (hs.trans hst'))).restrict le_rfl le_rfl le_top fun u hu => (h u (hs.trans hu.1)).1) le_rfl hst' le_rfl)
  obtain ⟨p, hp, hcl⟩ := hK.exists_mapClusterPt (u := fun t => e (d t)) (f := atTop) (by
    rw [le_principal_iff, mem_map]; filter_upwards [eventually_ge_atTop T] with t ht using (h t ht).2)
  have hfr : ∀ ε > 0, ∀ s, ∃ t ≥ s, dist (e (d t)) p < ε := fun ε hε s => by
    obtain ⟨t, h1, h2⟩ := (hcl.frequently (ball_mem_nhds p hε)).forall_exists_of_atTop s
    exact ⟨t, h1, h2⟩
  have hfst : ∀ a b : ℝ × X, |a.1 - b.1| ≤ dist a b := fun a b => by rw [← Real.dist_eq]; exact le_max_left _ _
  have hup : ∀ s ≥ T, (e (d s)).1 ≤ p.1 := fun s hs => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨t, h1, h2⟩ := hfr ε hε s
    have := hle s t hs h1
    linarith [dist_nonneg (x := (e (d s)).2) (y := (e (d t)).2), (abs_le.1 (hfst (e (d t)) p)).2]
  have hlim : Tendsto (fun t => e (d t)) atTop (𝓝 p) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨t₁, h1, h2⟩ := hfr (ε / 2) (by linarith) T
    refine ⟨t₁, fun t ht => ?_⟩
    have k1 := hle t₁ t h1 ht
    have k2 := hup t (le_trans h1 ht)
    have k3 := (abs_lt.1 ((hfst (e (d t₁)) p).trans_lt h2)).1
    have k4 : dist (e (d t₁)).2 p.2 < ε / 2 := (le_max_right _ _).trans_lt h2
    have k5 := dist_nonneg (x := (e (d t₁)).2) (y := (e (d t)).2)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, by linarith [dist_triangle_left (e (d t)).2 p.2 (e (d t₁)).2]⟩
  refine ⟨e.symm p, ((e.continuousAt_symm (ht hp)).tendsto.comp hlim).congr' ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht using e.left_inv (h t ht).1

/-- **Before and after a point of the limit set, on a sphere of a static chart, there is a point of the limit set.** -/
theorem exists_step [T2Space N] (hst : ∀ a b, C.le (Causal.chartSource e) a b → dist (e a).2 (e b).2 ≤ (e b).1 - (e a).1) (hK : IsCompact (closedBall c₀ r))
    (ht : closedBall c₀ r ⊆ e.target) (hd : C.CausalCurveIn ⊤ (Ici 0) d) (hno : ∀ z, ¬ Tendsto d atTop (𝓝 z)) {q : N} (hq : MapClusterPt q atTop d) (hqs : q ∈ e.source)
    (hqr : e q ∈ ball c₀ r) : (∃ p ∈ sphere c₀ r, MapClusterPt (e.symm p) atTop d ∧ dist p.2 (e q).2 ≤ (e q).1 - p.1) ∧
      ∃ p ∈ sphere c₀ r, MapClusterPt (e.symm p) atTop d ∧ dist (e q).2 p.2 ≤ p.1 - (e q).1 := by
  set V : Set N := e.source ∩ e ⁻¹' ball c₀ r with hV
  have hVo : IsOpen V := e.isOpen_inter_preimage isOpen_ball
  have hout : ∀ T ≥ 0, ∃ t ≥ T, d t ∉ V := fun T hT => by
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz⟩ := exists_limit_of_ball hst hK ht hd hT fun t ht' => ⟨(hcon t ht').1, ball_subset_closedBall (hcon t ht').2⟩
    exact hno z hz
  have hcont : ContinuousOn d (Ici 0) := fun x hx => by
    have h1 := (Causal.CurveOn.continuousOn C.isRelFamily_le (hd.curve 0 self_mem_Ici (x + 1) (by have : (0 : ℝ) ≤ x := hx; exact this.trans (by linarith)))) x ⟨hx, by linarith⟩
    refine h1.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show x < x + 1 by linarith))] with y hy hy' using ⟨hy, le_of_lt hy'⟩
  have hcl : closure V ⊆ e.symm '' closedBall c₀ r := closure_minimal (fun z hz => ⟨e z, ball_subset_closedBall hz.2, e.left_inv hz.1⟩)
    (hK.image_of_continuousOn (e.continuousOn_symm.mono ht)).isClosed
  have hsph : ∀ z ∈ closure V, z ∉ V → ∃ p ∈ sphere c₀ r, e.symm p = z := fun z hz hzV => by
    obtain ⟨p, hp, rfl⟩ := hcl hz
    exact ⟨p, le_antisymm (mem_closedBall.1 hp) (not_lt.1 fun h => hzV ⟨e.map_target (ht hp), by show e (e.symm p) ∈ ball c₀ r; rw [e.right_inv (ht hp)]; exact h⟩), rfl⟩
  have hsrc : ∀ p ∈ sphere c₀ r, e.symm p ∈ e.source ∧ e (e.symm p) = p := fun p hp =>
    ⟨e.map_target (ht (sphere_subset_closedBall hp)), e.right_inv (ht (sphere_subset_closedBall hp))⟩
  have hsc : IsCompact (sphere c₀ r) := hK.of_isClosed_subset isClosed_sphere sphere_subset_closedBall
  let W : ℕ → Set N := fun n => e.source ∩ e ⁻¹' (ball (e q) (1 / ((n : ℝ) + 1)) ∩ ball c₀ r)
  have hW : ∀ n, W n ∈ 𝓝 q := fun n => (e.isOpen_inter_preimage (isOpen_ball.inter isOpen_ball)).mem_nhds ⟨hqs, mem_ball_self (by positivity), hqr⟩
  have hret : ∀ n : ℕ, ∀ T, ∃ t ≥ T, d t ∈ W n := fun n T => by
    obtain ⟨t, h1, h2⟩ := (hq.frequently (hW n)).forall_exists_of_atTop T; exact ⟨t, h1, h2⟩
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → Icc a b ⊆ Ici 0 := fun ha u hu => ha.trans hu.1
  have hrel : ∀ a b, 0 ≤ a → a ≤ b → (∀ u ∈ Icc a b, d u ∈ e.source) → dist (e (d a)).2 (e (d b)).2 ≤ (e (d b)).1 - (e (d a)).1 := fun a b ha hab h =>
    hst _ _ (Causal.Causality.CausalCurveOn.le_of_le ((hd.curve a ha b (ha.trans hab)).restrict le_rfl le_rfl le_top h) le_rfl hab le_rfl)
  have hlimq : ∀ t : ℕ → ℝ, (∀ n, d (t n) ∈ W n) → Tendsto (fun n => e (d (t n))) atTop (𝓝 (e q)) := fun t h =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => le_of_lt (h n).2.1) tendsto_one_div_add_atTop_nhds_zero_nat)
  constructor
  · have key : ∀ n : ℕ, ∃ s t : ℝ, (n : ℝ) ≤ s ∧ d t ∈ W n ∧ ∃ p ∈ sphere c₀ r, e.symm p = d s ∧ dist p.2 (e (d t)).2 ≤ (e (d t)).1 - p.1 := fun n => by
      obtain ⟨T, hT, hTV⟩ := hout n n.cast_nonneg
      obtain ⟨t, htT, htW⟩ := hret n T
      have hT0 : 0 ≤ T := n.cast_nonneg.trans hT
      have htV : d t ∈ V := ⟨htW.1, htW.2.2⟩
      obtain ⟨s, hs, hsV, hsu⟩ := exists_last_off (hcont.mono (hsub hT0)) hVo htT hTV htV
      have hcs : d s ∈ closure V := by
        have h1 : Tendsto d (𝓝[>] s) (𝓝 (d s)) := ((hcont s (hT0.trans hs.1)).mono fun u hu => (hT0.trans hs.1).trans (le_of_lt hu)).tendsto
        exact mem_closure_of_tendsto h1 (by filter_upwards [Ioc_mem_nhdsGT hs.2] with u hu using hsu u hu)
      obtain ⟨p, hp, hpe⟩ := hsph _ hcs hsV
      refine ⟨s, t, hT.trans hs.1, htW, p, hp, hpe, ?_⟩
      have := hrel s t (hT0.trans hs.1) hs.2.le fun u hu => by
        rcases hu.1.eq_or_lt with h | h
        · rw [← h, ← hpe]; exact (hsrc p hp).1
        · exact (hsu u ⟨h, hu.2⟩).1
      rwa [← hpe, (hsrc p hp).2] at this
    choose s t hs htW p hp hpe hpd using key
    obtain ⟨p', hp', φ, hφ, hlim⟩ := hsc.tendsto_subseq hp
    have hsT : Tendsto (fun n => s (φ n)) atTop atTop := (tendsto_atTop_mono hs tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
    refine ⟨p', hp', MapClusterPt.of_comp hsT (Tendsto.mapClusterPt ?_), ?_⟩
    · refine ((e.continuousAt_symm (ht (sphere_subset_closedBall hp'))).tendsto.comp hlim).congr fun n => hpe (φ n)
    · have hq' := (hlimq t htW).comp hφ.tendsto_atTop
      exact le_of_tendsto_of_tendsto' (((continuous_snd.tendsto _).comp hlim).dist ((continuous_snd.tendsto _).comp hq'))
        (((continuous_fst.tendsto _).comp hq').sub ((continuous_fst.tendsto _).comp hlim)) fun n => hpd (φ n)
  · have key : ∀ n : ℕ, ∃ s t : ℝ, (n : ℝ) ≤ s ∧ d t ∈ W n ∧ ∃ p ∈ sphere c₀ r, e.symm p = d s ∧ dist (e (d t)).2 p.2 ≤ p.1 - (e (d t)).1 := fun n => by
      obtain ⟨t, htT, htW⟩ := hret n n
      have ht0 : 0 ≤ t := n.cast_nonneg.trans htT
      obtain ⟨T, hT, hTV⟩ := hout t ht0
      have htV : d t ∈ V := ⟨htW.1, htW.2.2⟩
      obtain ⟨s, hs, hsV, hsu⟩ := exists_first_off (hcont.mono (hsub ht0)) hVo hT htV hTV
      have hcs : d s ∈ closure V := by
        have h1 : Tendsto d (𝓝[<] s) (𝓝 (d s)) := by
          refine ((hcont s (ht0.trans hs.1.le)).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)))
          filter_upwards [Ico_mem_nhdsLT hs.1] with u hu using ht0.trans hu.1
        exact mem_closure_of_tendsto h1 (by filter_upwards [Ico_mem_nhdsLT hs.1] with u hu using hsu u hu)
      obtain ⟨p, hp, hpe⟩ := hsph _ hcs hsV
      refine ⟨s, t, htT.trans hs.1.le, htW, p, hp, hpe, ?_⟩
      have := hrel t s ht0 hs.1.le fun u hu => by
        rcases hu.2.eq_or_lt with h | h
        · rw [h, ← hpe]; exact (hsrc p hp).1
        · exact (hsu u ⟨hu.1, h⟩).1
      rwa [← hpe, (hsrc p hp).2] at this
    choose s t hs htW p hp hpe hpd using key
    obtain ⟨p', hp', φ, hφ, hlim⟩ := hsc.tendsto_subseq hp
    have hsT : Tendsto (fun n => s (φ n)) atTop atTop := (tendsto_atTop_mono hs tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
    refine ⟨p', hp', MapClusterPt.of_comp hsT (Tendsto.mapClusterPt ?_), ?_⟩
    · refine ((e.continuousAt_symm (ht (sphere_subset_closedBall hp'))).tendsto.comp hlim).congr fun n => hpe (φ n)
    · have hq' := (hlimq t htW).comp hφ.tendsto_atTop
      exact le_of_tendsto_of_tendsto' (((continuous_snd.tendsto _).comp hq').dist ((continuous_snd.tendsto _).comp hlim))
        (((continuous_fst.tendsto _).comp hlim).sub ((continuous_fst.tendsto _).comp hq')) fun n => hpd (φ n)

omit [MetricSpace X] in
/-- **Boxes of the limit set.** `d` stays in a compact set and has no limit, `O` is an open set around its limit points. Every limit point is inside a closed `P`; from every limit
point of `P` one goes down in `O`, and up, to a limit point of a closed `Q` disjoint from `P`. -/
theorem exists_steps [T2Space N] (hl : GX.CauchyTrap.IsLocStatic C) (hd : C.CausalCurveIn ⊤ (Ici 0) d) (hno : ∀ z, ¬ Tendsto d atTop (𝓝 z)) {O : Opens N} {x : N} (hx : x ∈ O) :
    ∃ P ∈ 𝓝 x, ∃ Q, IsClosed P ∧ IsClosed Q ∧ Disjoint P Q ∧ ∀ q ∈ P, MapClusterPt q atTop d →
      (∃ w ∈ Q, MapClusterPt w atTop d ∧ C.le O w q) ∧ ∃ v ∈ Q, MapClusterPt v atTop d ∧ C.le O q v := by
  obtain ⟨X, _, _, e, R, hxe, hR, hK, ht, -, hrel, hst⟩ := exists_ball hl O hx
  have hK2 : closedBall (e x) (R / 2) ⊆ closedBall (e x) R := closedBall_subset_closedBall (by linarith)
  have hKs : sphere (e x) R ⊆ closedBall (e x) R := sphere_subset_closedBall
  have hcl : ∀ F ⊆ closedBall (e x) R, IsClosed F → IsClosed (e.symm '' F) := fun F hF hFc =>
    ((hK.of_isClosed_subset hFc hF).image_of_continuousOn (e.continuousOn_symm.mono (hF.trans ht))).isClosed
  refine ⟨e.symm '' closedBall (e x) (R / 2), ?_, e.symm '' sphere (e x) R, hcl _ hK2 isClosed_closedBall, hcl _ hKs isClosed_sphere, ?_, ?_⟩
  · refine mem_of_superset ((e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hxe, mem_ball_self (show 0 < R / 2 by linarith)⟩) fun z hz => ⟨e z, ball_subset_closedBall hz.2, e.left_inv hz.1⟩
  · rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h⟩
    have := e.symm.injOn (ht (hKs hp')) (ht (hK2 hp)) h
    rw [this, mem_sphere] at hp'
    linarith [mem_closedBall.1 hp]
  · rintro _ ⟨p, hp, rfl⟩ hq
    have hps : e.symm p ∈ e.source := e.map_target (ht (hK2 hp))
    have hpe : e (e.symm p) = p := e.right_inv (ht (hK2 hp))
    obtain ⟨⟨w, hw, h1, h2⟩, v, hv, h3, h4⟩ := exists_step hst hK ht hd hno hq hps (by rw [hpe]; exact mem_ball.2 (by linarith [mem_closedBall.1 hp]))
    rw [hpe] at h2 h4
    exact ⟨⟨_, ⟨w, hw, rfl⟩, h1, (hrel w (hKs hw) p (hK2 hp)).1 h2⟩, _, ⟨v, hv, rfl⟩, h3, (hrel p (hK2 hp) v (hKs hv)).1 h4⟩

omit [MetricSpace X] in
/-- A chain `z 0 ≤_W z 1 ≤_W …` is on one causal curve of `W` (`GX.CauchyReach.exists_curve_of_chain`, in an open set). -/
theorem exists_curve_of_chain (hC : C.CausallyArcConnected) {W : Opens N} (z : ℕ → N) (h : ∀ n, C.le W (z n) (z (n + 1))) :
    ∃ c : ℝ → N, (∀ n : ℕ, C.CausalCurveOn W c 0 n) ∧ (∀ n : ℕ, c n = z n) := by
  choose γ hγ h0 h1 using fun n => (hC W le_top (z n) (z (n + 1))).1.1 (h n)
  have e : ∀ n m : ℕ, n ≤ m → ∀ t : ℝ, t ≤ n → GX.CauchyReach.pieces z γ m t = GX.CauchyReach.pieces z γ n t := by
    intro n m hnm t ht
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have : (n : ℝ) ≤ m := by exact_mod_cast hm
      rw [GX.CauchyReach.pieces, if_pos (ht.trans this), ih]
  have v : ∀ n : ℕ, GX.CauchyReach.pieces z γ n n = z n := by
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      rw [GX.CauchyReach.pieces, if_neg (by push_cast; linarith)]
      push_cast
      rw [add_sub_cancel_left, h1]
  have hcv : ∀ n : ℕ, C.CausalCurveOn W (GX.CauchyReach.pieces z γ n) 0 n := by
    intro n
    induction n with
    | zero => exact Causal.Causality.causalCurveOn_const (C.le_mem_left (h 0))
    | succ n ih =>
      have h2 : C.CausalCurveOn W (fun t => γ n (t - n)) n (n + 1) := by
        have h3 : C.CausalCurveOn W (γ n) ((n : ℝ) - n) (n + 1 - n) := by
          rw [sub_self, add_sub_cancel_left]; exact hγ n
        exact h3.comp_strictMonoOn (ψ := fun t : ℝ => t - n) (fun a _ b _ hab => by simpa using hab) (by fun_prop)
      have := ih.concat C.isRelFamily_le h2 (by positivity) (by linarith) (by
        simp only [sub_self]; rw [v, h0])
      exact_mod_cast this
  have q : ∀ (n : ℕ) (t : ℝ), t ≤ n → GX.CauchyReach.pieces z γ ⌈t⌉₊ t = GX.CauchyReach.pieces z γ n t := fun n t ht =>
    (e _ _ (Nat.ceil_le.2 ht) t (Nat.le_ceil t)).symm
  refine ⟨fun t => GX.CauchyReach.pieces z γ ⌈t⌉₊ t, fun n => (hcv n).congr fun t ht => (q n t ht.2).symm, fun n => ?_⟩
  show GX.CauchyReach.pieces z γ ⌈(n : ℝ)⌉₊ n = z n
  rw [q n n le_rfl, v]

omit [MetricSpace X] in
/-- A sequence that goes for ever from a closed `P i` to a closed `Q i` disjoint from it, `i` in a finite set, has no limit. -/
theorem no_limit_of_steps {ι : Type*} {F : Finset ι} {P Q : ι → Set N} (hP : ∀ i ∈ F, IsClosed (P i)) (hQ : ∀ i ∈ F, IsClosed (Q i)) (hPQ : ∀ i ∈ F, Disjoint (P i) (Q i))
    {z : ℕ → N} (hz : ∀ n, ∃ i ∈ F, z n ∈ P i ∧ z (n + 1) ∈ Q i) (w : N) : ¬ Tendsto z atTop (𝓝 w) := by
  intro hw
  have h1 : ∀ i ∈ F, ∀ᶠ n in atTop, ¬ (z n ∈ P i ∧ z (n + 1) ∈ Q i) := fun i hi => by
    by_cases hwP : w ∈ P i
    · filter_upwards [(hw.comp (tendsto_add_atTop_nat 1)).eventually ((hQ i hi).isOpen_compl.mem_nhds (disjoint_left.1 (hPQ i hi) hwP))] with n hn h using hn h.2
    · filter_upwards [hw.eventually ((hP i hi).isOpen_compl.mem_nhds hwP)] with n hn h using hn h.1
  obtain ⟨n, hn⟩ := ((Finset.eventually_all F).2 h1).exists
  obtain ⟨i, hi, h⟩ := hz n
  exact hn i hi h

omit [MetricSpace X] in
/-- **No imprisonment, for a Causality.** `S` is closed, acausal, without edge, and is met by the causal curves over `ℝ` that come back for ever, at both ends, to a
compact set and have no limit. Then a causal curve that stays in a compact set has a limit. -/
theorem exists_limit_of_isCompact [T2Space N] (hC : C.CausallyArcConnected) (hl : GX.CauchyTrap.IsLocStatic C) {S : Set N} (hS : IsClosed S)
    (hac : ∀ a ∈ S, ∀ b ∈ S, ∀ m, C.le ⊤ a m → C.le ⊤ m b → m = a ∧ m = b)
    (hedge : ∀ q ∈ S, ∃ U : Opens N, q ∈ U ∧ ∀ a b m, C.lt U a q → C.lt U q b → C.lt U a m → C.lt U m b → ∃ s ∈ S, s = m ∨ C.lt U s m ∨ C.lt U m s)
    (hmeet : ∀ E : ℝ → N, C.CausalCurveIn ⊤ univ E → (∃ K, IsCompact K ∧ ∀ n : ℕ, E n ∈ K ∧ E (-n) ∈ K) → (∀ w, ¬ Tendsto E atTop (𝓝 w)) →
      (∀ w, ¬ Tendsto E atBot (𝓝 w)) → ∃ t, E t ∈ S)
    {K : Set N} (hK : IsCompact K) (hd : C.CausalCurveIn ⊤ (Ici 0) d) (hdK : ∀ t ≥ 0, d t ∈ K) : ∃ z ∈ K, Tendsto d atTop (𝓝 z) := by
  suffices h : ∃ z, Tendsto d atTop (𝓝 z) by
    obtain ⟨z, hz⟩ := h
    exact ⟨z, hK.isClosed.mem_of_tendsto hz (by filter_upwards [eventually_ge_atTop 0] with t ht using hdK t ht), hz⟩
  by_contra hno
  push Not at hno
  set Ω : Set N := {z | MapClusterPt z atTop d} with hΩ
  have hΩK : Ω ⊆ K := fun z hz => by
    by_contra hn
    obtain ⟨t, h1, h2⟩ := (MapClusterPt.frequently hz (hK.isClosed.isOpen_compl.mem_nhds hn)).forall_exists_of_atTop 0
    exact h2 (hdK t h1)
  have hΩc : IsCompact Ω := hK.of_isClosed_subset isClosed_setOf_clusterPt hΩK
  obtain ⟨z₀, -, hz₀⟩ := hK.exists_mapClusterPt (u := d) (f := atTop) (by
    rw [le_principal_iff, mem_map]; filter_upwards [eventually_ge_atTop 0] with t ht using hdK t ht)
  -- a point of `S` is a limit point
  obtain ⟨q, hqS, hq⟩ : ∃ q ∈ S, q ∈ Ω := by
    by_contra hcon
    push Not at hcon
    let O : Opens N := ⟨Sᶜ, hS.isOpen_compl⟩
    have hO : ∀ x ∈ Ω, x ∈ O := fun x hx hxS => hcon x hxS hx
    choose! P hPx Q hPc hQc hPQ hstep using fun (x : N) (hx : x ∈ O) => exists_steps hl hd hno hx
    obtain ⟨F, hFΩ, hFc⟩ := hΩc.elim_nhds_subcover P fun x hx => hPx x (hO x hx)
    have hdown : ∀ z ∈ Ω, ∃ w ∈ Ω, C.le O w z ∧ ∃ i ∈ F, z ∈ P i ∧ w ∈ Q i := fun z hz => by
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hFc hz)
      obtain ⟨⟨w, h1, h2, h3⟩, -⟩ := hstep i (hO i (hFΩ i hi)) z hzi hz
      exact ⟨w, h2, h3, i, hi, hzi, h1⟩
    have hup : ∀ z ∈ Ω, ∃ w ∈ Ω, C.le O z w ∧ ∃ i ∈ F, z ∈ P i ∧ w ∈ Q i := fun z hz => by
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hFc hz)
      obtain ⟨-, w, h1, h2, h3⟩ := hstep i (hO i (hFΩ i hi)) z hzi hz
      exact ⟨w, h2, h3, i, hi, hzi, h1⟩
    choose! gd hd1 hd2 hd3 using hdown
    choose! gu hu1 hu2 hu3 using hup
    let zd : ℕ → N := fun n => Nat.rec z₀ (fun _ q => gd q) n
    let zu : ℕ → N := fun n => Nat.rec z₀ (fun _ q => gu q) n
    have hzd : ∀ n, zd n ∈ Ω := fun n => by
      induction n with
      | zero => exact hz₀
      | succ n ih => exact hd1 _ ih
    have hzu : ∀ n, zu n ∈ Ω := fun n => by
      induction n with
      | zero => exact hz₀
      | succ n ih => exact hu1 _ ih
    have nd := no_limit_of_steps (z := zd) (fun i hi => hPc i (hO i (hFΩ i hi))) (fun i hi => hQc i (hO i (hFΩ i hi))) (fun i hi => hPQ i (hO i (hFΩ i hi))) fun n => hd3 _ (hzd n)
    have nu := no_limit_of_steps (z := zu) (fun i hi => hPc i (hO i (hFΩ i hi))) (fun i hi => hQc i (hO i (hFΩ i hi))) (fun i hi => hPQ i (hO i (hFΩ i hi))) fun n => hu3 _ (hzu n)
    obtain ⟨cd, hcd, hcdz⟩ := exists_curve_of_chain (C := C.dual) (Causal.Causality.dual_causallyArcConnectedOn.2 hC) (W := O) zd fun n => hd2 _ (hzd n)
    obtain ⟨cu, hcu, hcuz⟩ := exists_curve_of_chain hC (W := O) zu fun n => hu2 _ (hzu n)
    have h00 : cd 0 = cu 0 := by have a := hcdz 0; have b := hcuz 0; simp only [Nat.cast_zero] at a b; rw [a, b]; rfl
    set E : ℝ → N := fun t => if t ≤ 0 then cd (-t) else cu t with hE
    have hEc : ∀ n : ℕ, C.CausalCurveOn O E (-n) n := fun n => by
      have h1 : C.CausalCurveOn O (fun t => cd (-t)) (-n) 0 := by
        exact Causal.CurveOn.neg (a := -(n : ℝ)) (b := 0) (r := C.dual.le) (W := O) (c := cd) (by rw [neg_neg, neg_zero]; exact hcd n)
      have := h1.concat C.isRelFamily_le (hcu n) (by simp) n.cast_nonneg (by simpa using h00)
      exact this
    have hEin : C.CausalCurveIn O univ E := ⟨univ_nonempty, ordConnected_univ, fun a _ b _ => by
      obtain ⟨n, hn⟩ := exists_nat_ge (max |a| |b|)
      have h1 := abs_le.1 ((le_max_left _ _).trans hn)
      have h2 := abs_le.1 ((le_max_right _ _).trans hn)
      exact (hEc n).restrict h1.1 h2.2 le_rfl fun t ht => (hEc n).mem t ⟨h1.1.trans ht.1, ht.2.trans h2.2⟩⟩
    have hEu : ∀ n : ℕ, E n = zu n := fun n => by
      show (if (n : ℝ) ≤ 0 then cd (-n) else cu n) = zu n
      split_ifs with h
      · have : (n : ℝ) = 0 := le_antisymm h n.cast_nonneg
        rw [← hcuz, this, neg_zero, h00]
      · exact hcuz n
    have hEd : ∀ n : ℕ, E (-n) = zd n := fun n => by
      show (if -(n : ℝ) ≤ 0 then cd (- -n) else cu (-n)) = zd n
      rw [if_pos (by simp), neg_neg]; exact hcdz n
    obtain ⟨t, ht⟩ := hmeet E ⟨hEin.nonempty, hEin.ordConnected, fun a ha b hb => (hEin.curve a ha b hb).mono_opens C.isRelFamily_le le_top⟩
      ⟨Ω, hΩc, fun n => ⟨by rw [hEu]; exact hzu n, by rw [hEd]; exact hzd n⟩⟩
      (fun w hw => nu w ((hw.comp tendsto_natCast_atTop_atTop).congr hEu))
      (fun w hw => nd w ((hw.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).congr hEd))
    exact hEin.mem (mem_univ t) ht
  -- limit points just before and just after it
  obtain ⟨U, hqU, hU⟩ := hedge q hqS
  obtain ⟨X, _, _, e, R, hqe, hR, hK', ht, -, hrel, hst⟩ := exists_ball hl U hqU
  have hsub : closedBall (e q) (R / 4) ⊆ closedBall (e q) R := closedBall_subset_closedBall (by linarith)
  obtain ⟨⟨p, hp, hpΩ, hpq⟩, p', hp', hpΩ', hpq'⟩ := exists_step hst (hK'.of_isClosed_subset isClosed_closedBall hsub) (hsub.trans ht) hd hno hq hqe (mem_ball_self (show 0 < R / 4 by linarith))
  have hbd : ∀ x ∈ sphere (e q) (R / 4), |x.1 - (e q).1| ≤ R / 4 ∧ dist x.2 (e q).2 ≤ R / 4 := fun x hx => by
    have := le_of_eq (mem_sphere.1 hx)
    rwa [Prod.dist_eq, max_le_iff, Real.dist_eq] at this
  have hmem : ∀ x ∈ sphere (e q) (R / 4), ∀ t : ℝ, |t - (e q).1| ≤ R → (t, x.2) ∈ closedBall (e q) R := fun x hx t h => by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq]
    exact ⟨h, by linarith [(hbd x hx).2]⟩
  have hq0 : e q ∈ closedBall (e q) R := mem_closedBall_self hR.le
  have hqq : e.symm (e q) = q := e.left_inv hqe
  have hvert : ∀ x ∈ sphere (e q) (R / 4), ∃ s ∈ S, s = e.symm x ∨ C.lt U s (e.symm x) ∨ C.lt U (e.symm x) s := fun x hx => by
    obtain ⟨k1, k2⟩ := hbd x hx
    have k3 := abs_le.1 k1
    have m1 : ((e q).1 - R / 2, x.2) ∈ closedBall (e q) R := hmem x hx _ (by rw [abs_le]; constructor <;> linarith)
    have m2 : ((e q).1 + R / 2, x.2) ∈ closedBall (e q) R := hmem x hx _ (by rw [abs_le]; constructor <;> linarith)
    have m3 : x ∈ closedBall (e q) R := hsub (sphere_subset_closedBall hx)
    refine hU (e.symm ((e q).1 - R / 2, x.2)) (e.symm ((e q).1 + R / 2, x.2)) (e.symm x) ?_ ?_ ((hrel _ m1 _ m3).2 ?_) ((hrel _ m3 _ m2).2 ?_)
    · have := (hrel _ m1 _ hq0).2 (by simp only; linarith)
      rwa [hqq] at this
    · have := (hrel _ hq0 _ m2).2 (by simp only; rw [dist_comm]; linarith)
      rwa [hqq] at this
    · simp only [dist_self]; linarith
    · simp only [dist_self]; linarith
  have hne : ∀ x ∈ sphere (e q) (R / 4), e.symm x ≠ q := fun x hx h => by
    have h1 : x = e q := by rw [← h, e.right_inv (ht (hsub (sphere_subset_closedBall hx)))]
    rw [h1, mem_sphere, dist_self] at hx; linarith
  have hle1 : C.le ⊤ (e.symm p) q := by
    have := (hrel p (hsub (sphere_subset_closedBall hp)) _ hq0).1 hpq
    rw [hqq] at this; exact C.le_mono le_top this
  have hle2 : C.le ⊤ q (e.symm p') := by
    have := (hrel _ hq0 p' (hsub (sphere_subset_closedBall hp'))).1 hpq'
    rw [hqq] at this; exact C.le_mono le_top this
  obtain ⟨s₁, hs₁, h₁⟩ : ∃ s ∈ S, C.lt ⊤ (e.symm p) s := by
    obtain ⟨s, hs, h⟩ := hvert p hp
    have k : C.le ⊤ s (e.symm p) → C.lt ⊤ (e.symm p) s := fun h => absurd (hac s hs q hqS _ h hle1).2 (hne p hp)
    rcases h with h | h | h
    · exact ⟨s, hs, k (h ▸ C.le_refl trivial)⟩
    · exact ⟨s, hs, k (C.le_of_lt (C.lt_mono le_top h))⟩
    · exact ⟨s, hs, C.lt_mono le_top h⟩
  obtain ⟨s₂, hs₂, h₂⟩ : ∃ s ∈ S, C.lt ⊤ s (e.symm p') := by
    obtain ⟨s, hs, h⟩ := hvert p' hp'
    have k : C.le ⊤ (e.symm p') s → C.lt ⊤ s (e.symm p') := fun h => absurd (hac q hqS s hs _ hle2 h).1 (hne p' hp')
    rcases h with h | h | h
    · exact ⟨s, hs, k (h ▸ C.le_refl trivial)⟩
    · exact ⟨s, hs, C.lt_mono le_top h⟩
    · exact ⟨s, hs, k (C.le_of_lt (C.lt_mono le_top h))⟩
  obtain ⟨t₁, ht₁, h1⟩ := (MapClusterPt.frequently hpΩ' ((C.isOpen_lt_right ⊤ s₂).mem_nhds h₂)).forall_exists_of_atTop 0
  have hs₂q : s₂ = e.symm p := by
    by_contra hne'
    obtain ⟨t₂, ht₂, h2, h3⟩ := (MapClusterPt.frequently hpΩ (Filter.Eventually.and ((C.isOpen_lt_left ⊤ s₁).mem_nhds h₁) (isOpen_compl_singleton.mem_nhds (Ne.symm hne')))).forall_exists_of_atTop t₁
    exact h3 (hac s₂ hs₂ s₁ hs₁ (d t₂) (C.le_trans (C.le_of_lt h1) (hd.le_of_le ht₁ (le_trans ht₁ ht₂) ht₂)) (C.le_of_lt h2)).1
  exact hne p hp (hac _ (hs₂q ▸ hs₂) q hqS (e.symm p) (C.le_refl trivial) hle1).2

end Static

/-! ## 2. No imprisonment in a spacetime with interactions that has a Cauchy surface -/

section Record

/-- A curve over `ℝ` with no limit at the two ends is inextendible. -/
theorem inextendible_of_no_limit {M : Type*} [TopologicalSpace M] {Γ : (ℝ → M) → Prop} (hcont : ∀ γ, Γ γ → ContinuousOn γ (Icc 0 1)) {c : ℝ → M}
    (h : CurveOver Γ univ c) (h1 : ∀ w, ¬ Tendsto c atTop (𝓝 w)) (h2 : ∀ w, ¬ Tendsto c atBot (𝓝 w)) : IsInextendibleFor Γ univ c := by
  refine ⟨h, ?_⟩
  rintro ⟨I', c', g1, ⟨φ, p1, p2, p3, p4⟩, t', ht', h3⟩
  have hne : ∀ t, φ t ≠ t' := fun t e => h3 t trivial (by rw [← e]; exact p4 t trivial)
  have hmono : Monotone φ := (strictMonoOn_univ.1 p1).monotone
  have hin : ∀ t, φ t ∈ I' := fun t => p2 (mem_univ t)
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0
  · have hlt : ∀ t, φ t < t' := fun t => by
      by_contra hn
      obtain ⟨u, -, hu⟩ := p3.out (mem_image_of_mem φ (mem_univ 0)) (mem_image_of_mem φ (mem_univ t)) ⟨h0.le, not_lt.1 hn⟩
      exact hne u hu
    have hb : BddAbove (range φ) := ⟨t', by rintro _ ⟨t, rfl⟩; exact (hlt t).le⟩
    have hlim := tendsto_atTop_ciSup hmono hb
    have hL : (⨆ i, φ i) ∈ Icc (φ 0) t' := ⟨le_ciSup hb 0, ciSup_le fun t => (hlt t).le⟩
    refine h1 (c' (⨆ i, φ i)) (Tendsto.congr (fun t => p4 t trivial) (((curveOver_continuousOn_Icc hcont g1 (hin 0) ht') _ hL).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)))
    filter_upwards [eventually_ge_atTop 0] with t ht using ⟨hmono ht, (hlt t).le⟩
  · have hlt : ∀ t, t' < φ t := fun t => by
      by_contra hn
      obtain ⟨u, -, hu⟩ := p3.out (mem_image_of_mem φ (mem_univ t)) (mem_image_of_mem φ (mem_univ 0)) ⟨not_lt.1 hn, le_of_lt h0⟩
      exact hne u hu
    have hb : BddBelow (range φ) := ⟨t', by rintro _ ⟨t, rfl⟩; exact (hlt t).le⟩
    have hlim := tendsto_atBot_ciInf hmono hb
    have hL : (⨅ i, φ i) ∈ Icc t' (φ 0) := ⟨le_ciInf fun t => (hlt t).le, ciInf_le hb 0⟩
    refine h2 (c' (⨅ i, φ i)) (Tendsto.congr (fun t => p4 t trivial) (((curveOver_continuousOn_Icc hcont g1 ht' (hin 0)) _ hL).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)))
    filter_upwards [eventually_le_atBot 0] with t ht using ⟨(hlt t).le, hmono ht⟩

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {S : Set M}

variable {G : Opens M}

/-- The Causality of record of an open part with particles only. -/
def partC (hG : (A.restrictOpens G).IsParticleStructure) : Causal.Causality G := (A.restrictOpens G).adsParticleCausality hG

theorem partC_record (hG : (A.restrictOpens G).IsParticleStructure) : (partC hG).toPrecausality = (A.restrictOpens G).precausality :=
  (A.restrictOpens G).adsParticleCausality_toPrecausality hG

theorem partC_inputs (hG : (A.restrictOpens G).IsParticleStructure) (b : Bool) : GX.CauchyReach.LocalInputs (dirC b (partC hG)) := by
  have h := hG.localInputs (partC_record hG)
  cases b
  · exact h.dual
  · exact h

theorem partC_curveOver_iff (hG : (A.restrictOpens G).IsParticleStructure) (b : Bool) {I : Set ℝ} {c : ℝ → G} :
    CurveOver (dir b ((A.restrictOpens G).IsCurveV (KLe (-1)))) I c ↔ (dirC b (partC hG)).CausalCurveIn ⊤ I c :=
  curveOver_iff (by norm_num) b hG.not_isInteraction (partC_record hG)

/-- A causal curve of an open part with particles only is a curve of record of `M`, in the direction `b`. -/
theorem curveOver_val (hG : (A.restrictOpens G).IsParticleStructure) (b : Bool) {I : Set ℝ} {c : ℝ → G} (h : (dirC b (partC hG)).CausalCurveIn ⊤ I c) :
    CurveOver (dir b (A.IsCurveV (KLe (-1)))) I fun t => (c t : M) := by
  by_cases hne : Nonempty (G)
  · exact curveOver_comp b (A.isIsometricEmbedding_restrictOpens (G)) ((partC_curveOver_iff hG b).2 h)
  · exact absurd ⟨c 0⟩ hne

/-- A Cauchy surface has no causal relation, in such a part, between two of its points, but the trivial one. -/
theorem eq_of_between (hG : (A.restrictOpens G).IsParticleStructure) (hS : IsCauchySurfaceV A S) (b : Bool) {x y m : G} (hx : (x : M) ∈ S) (hy : (y : M) ∈ S)
    (h1 : (dirC b (partC hG)).le ⊤ x m) (h2 : (dirC b (partC hG)).le ⊤ m y) : m = x ∧ m = y := by
  obtain ⟨γ₁, k1, a0, a1⟩ := ((partC_inputs hG b).arc ⊤ le_rfl x m).1.1 h1
  obtain ⟨γ₂, k2, b0, b1⟩ := ((partC_inputs hG b).arc ⊤ le_rfl m y).1.1 h2
  have k3 : (dirC b (partC hG)).CausalCurveOn ⊤ (fun t => γ₂ (t - 1)) 1 2 := by
    have h3 : (dirC b (partC hG)).CausalCurveOn ⊤ γ₂ ((1 : ℝ) - 1) (2 - 1) := by norm_num; exact k2
    exact h3.comp_strictMonoOn (ψ := fun t : ℝ => t - 1) (fun a _ b _ hab => by simpa using hab) (by fun_prop)
  have k4 : (dirC b (partC hG)).CausalCurveOn ⊤ _ 0 2 := k1.concat (dirC b (partC hG)).isRelFamily_le k3 zero_le_one one_le_two (by simp only [sub_self]; rw [a1, b0])
  have k5 := (curveOver_val hG b (k4.causalCurveIn_Icc zero_le_two)).2.2 0 ⟨le_rfl, zero_le_two⟩ 2 ⟨zero_le_two, le_rfl⟩ zero_lt_two
  have k6 := IsExtensionData.isAchronalFor_dir b hS.2.1 _ k5 (fun _ _ => trivial) (by simpa [a0] using hx) (by norm_num [b1]; exact hy)
  have k7 : ∀ s ∈ Icc (0 : ℝ) 1, _ := fun s hs => by_contra fun hn => k6 ⟨s, hs, hn⟩
  have e1 := k7 (1 / 2) ⟨by norm_num, by norm_num⟩
  have e2 := k7 1 ⟨zero_le_one, le_rfl⟩
  norm_num [a0, a1] at e1 e2
  rw [b1] at e2
  exact ⟨e1, e1.trans e2.symm⟩

/-- **No imprisonment.** `M` is Hausdorff and has a Cauchy surface, `G` is an open part with particles only. A causal curve that stays in a compact subset of `G` has a limit,
for the two directions of time. -/
theorem exists_limit_of_cauchy [T2Space M] (hG : (A.restrictOpens G).IsParticleStructure) (hS : IsCauchySurfaceV A S) (b : Bool) {K : Set M} (hK : IsCompact K)
    (hKi : K ⊆ G) {c : ℝ → M} (hc : CurveOver (dir b (A.IsCurveV (KLe (-1)))) (Ici 0) c) (hcK : ∀ t ≥ 0, c t ∈ K) :
    ∃ z ∈ K, Tendsto c atTop (𝓝 z) := by
  haveI : Nonempty (G) := ⟨⟨c 0, hKi (hcK 0 le_rfl)⟩⟩
  obtain ⟨g, hg, hg'⟩ := exists_inverse (κ := -1) (A.isIsometricEmbedding_restrictOpens (G))
  have hgc : ∀ t ≥ 0, ((g (c t) : G) : M) = c t := fun t ht => congrArg Subtype.val (hg ⟨c t, hKi (hcK t ht)⟩)
  have hd : (dirC b (partC hG)).CausalCurveIn ⊤ (Ici 0) (g ∘ c) := (partC_curveOver_iff hG b).1 ⟨hc.1, hc.2.1, fun x hx y hy hxy =>
    hg' b _ (hc.2.2 x hx y hy hxy) fun r hr => ⟨⟨_, hKi (hcK _ (by have : (0 : ℝ) ≤ x := hx; show 0 ≤ x + (y - x) * r; nlinarith [hr.1]))⟩, rfl⟩⟩
  have hK' : IsCompact ((Subtype.val : G → M) ⁻¹' K) := by
    have e : (Subtype.val : G → M) '' ((Subtype.val : G → M) ⁻¹' K) = K := image_preimage_eq_of_subset fun x hx => ⟨⟨x, hKi hx⟩, rfl⟩
    exact Topology.IsInducing.subtypeVal.isCompact_iff.2 (by have := hK; rw [← e] at this; exact this)
  refine Exists.elim (exists_limit_of_isCompact (partC_inputs hG b).arc (partC_inputs hG b).static (S := (Subtype.val : G → M) ⁻¹' S)
    (hS.1.1.preimage continuous_subtype_val) (fun x hx y hy m h1 h2 => eq_of_between hG hS b hx hy h1 h2) ?_ ?_ hK' hd fun t ht => by
      show ((g (c t) : G) : M) ∈ K; rw [hgc t ht]; exact hcK t ht) ?_
  · intro q hq
    obtain ⟨U₀, hU₀, hE⟩ := hS.1.2.1.2 q hq
    obtain ⟨U₁, h01, hU₁, hqU⟩ := mem_nhds_iff.1 hU₀
    have hE' := hE.mono h01
    set U : Opens (G) := ⟨Subtype.val ⁻¹' U₁, hU₁.preimage continuous_subtype_val⟩ with hU
    have hlt : ∀ x y : G, (partC hG).lt U x y → CurveJoin (A.IsCurve (KLt (-1))) U₁ x y := fun x y h => by
      obtain ⟨γ, k1, k2, k3, k4⟩ := (CauchyPrinted.transGen_curveJoin_iff_all (isKInvariant_klt (-1)) (isLocTrans_klt_of_nonpos (by norm_num))).1 ((lt_iff_of_toPrecausality (partC_record hG) U x y).1 h)
      exact ⟨_, (isCurve_restrictOpens_iff (isKInvariant_klt _)).1 k1, fun s hs => k2 s hs, congrArg Subtype.val k3, congrArg Subtype.val k4⟩
    have key : ∀ x y m : G, (partC hG).lt U x q → (partC hG).lt U q y → (partC hG).lt U x m → (partC hG).lt U m y →
        ∃ s ∈ (Subtype.val : G → M) ⁻¹' S, s = m ∨ (partC hG).lt U s m ∨ (partC hG).lt U m s := by
      intro x y m h1 h2 h3 h4
      obtain ⟨γ₁, k1, a0, a1⟩ := ((partC_inputs hG true).arc U le_top x m).2.1 h3
      obtain ⟨γ₂, k2, b0, b1⟩ := ((partC_inputs hG true).arc U le_top m y).2.1 h4
      have k3 : (partC hG).ChronalCurveOn U (fun t => γ₂ (t - 1)) 1 2 := by
        have h3 : (partC hG).ChronalCurveOn U γ₂ ((1 : ℝ) - 1) (2 - 1) := by norm_num; exact k2
        exact h3.comp_strictMonoOn (ψ := fun t : ℝ => t - 1) (fun a _ b _ hab => by simpa using hab) (by fun_prop)
      have k4 : (partC hG).ChronalCurveOn U _ 0 2 := k1.concat (partC hG).isRelFamily_lt k3 zero_le_one one_le_two (by simp only [sub_self]; rw [a1, b0])
      set Z : ℝ → G := fun t => if t ≤ 1 then γ₁ t else γ₂ (t - 1) with hZ
      have hZ0 : Z 0 = x := by simp [hZ, a0]
      have hZ1 : Z 1 = m := by simp [hZ, a1]
      have hZ2 : Z 2 = y := by simp only [hZ]; norm_num; exact b1
      have k5 := (curveOver_val hG true (Causal.Causality.CausalCurveOn.causalCurveIn_Icc (k4.causalCurveOn.mono_opens (partC hG).isRelFamily_le le_top) zero_le_two)).2.2 0 ⟨le_rfl, zero_le_two⟩ 2 ⟨zero_le_two, le_rfl⟩ zero_lt_two
      obtain ⟨s, hs, hsS⟩ := hE' _ (IsCurveV.isCurve k5) (fun s hs => k4.mem _ ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by
          have e0 : (Z (0 + (2 - 0) * 0) : M) = x := by rw [mul_zero, add_zero, hZ0]
          show (Z (0 + (2 - 0) * 0) : M) ∈ _; rw [e0]; exact hlt x q h1) (by
          have e0 : (Z (0 + (2 - 0) * 1) : M) = y := by norm_num [hZ2]
          show (Z (0 + (2 - 0) * 1) : M) ∈ _; rw [e0]; exact hlt q y h2)
      refine ⟨Z (0 + (2 - 0) * s), hsS, ?_⟩
      have h0 : 0 ≤ 0 + (2 - 0) * s := by linarith [hs.1]
      have h2' : 0 + (2 - 0) * s ≤ 2 := by linarith [hs.2]
      rcases lt_trichotomy (0 + (2 - 0) * s) 1 with h | h | h
      · exact Or.inr (Or.inl (hZ1 ▸ k4.lt_of_lt h0 h one_le_two))
      · exact Or.inl (by rw [h, hZ1])
      · exact Or.inr (Or.inr (hZ1 ▸ k4.lt_of_lt zero_le_one h h2'))
    refine ⟨U, hqU, fun x y m h1 h2 h3 h4 => ?_⟩
    cases b
    · obtain ⟨s, hs, h⟩ := key y x m h2 h1 h4 h3
      exact ⟨s, hs, h.imp_right Or.symm⟩
    · exact key x y m h1 h2 h3 h4
  · intro E hE ⟨Q, hQ, hEQ⟩ h1 h2
    have hl : ∀ (F : Filter ℝ) (u : ℕ → ℝ), Tendsto u atTop F → (∀ n, E (u n) ∈ Q) → (∀ w, ¬ Tendsto E F (𝓝 w)) → ∀ w, ¬ Tendsto (fun t => (E t : M)) F (𝓝 w) := fun F u hu hQu hn w hw => by
      obtain ⟨z, -, rfl⟩ := (hQ.image continuous_subtype_val).isClosed.mem_of_tendsto (hw.comp hu) (Eventually.of_forall fun n => mem_image_of_mem _ (hQu n))
      exact hn z (Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2 hw)
    obtain ⟨_, ⟨t, -, rfl⟩, ht⟩ := (meets_dir b).1 hS.2.2 univ _ (inextendible_of_no_limit (fun _ h => dir_continuousOn b h) (curveOver_val hG b hE)
      (hl _ _ tendsto_natCast_atTop_atTop (fun n => (hEQ n).1) h1) (hl _ (fun n : ℕ => -(n : ℝ)) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) (fun n => (hEQ n).2) h2))
    exact ⟨t, ht⟩
  · rintro z ⟨hz, hlim⟩
    refine ⟨z, hz, ((continuous_subtype_val.tendsto z).comp hlim).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht using hgc t ht

end Record

/-! ## 3. The link of an interaction is compact -/

section Link

local notation "𝕄" => Causal.Minkowski 2

variable {S : Type*} [TopologicalSpace S]

/-- **The link is compact** if the vertex of `e(Σ)` has a compact neighbourhood. -/
theorem compactSpace_of_vertex [T2Space S] {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) {Q : Set (Susp S)} (hQ : IsCompact Q) (hxQ : Q ∈ 𝓝 x) : CompactSpace S := by
  obtain ⟨ε, hε, h⟩ := (Susp.hasBasis_nhds_O hx).mem_iff.1 hxQ
  have hρ : 0 < ε / 2 := half_pos hε
  have hc := hQ.of_isClosed_subset (isClosed_eq Susp.continuous_r continuous_const) fun z (hz : z.r = ε / 2) => h (show z.r < ε from hz ▸ half_lt_self hε)
  have h1 := hc.image_of_continuousOn (f := Susp.dir) fun z hz => (Susp.continuousAt_dir (by rw [show z.r = ε / 2 from hz]; exact hρ)).continuousWithinAt
  exact ⟨h1.of_isClosed_subset isClosed_univ fun σ _ => ⟨Susp.mk (σ, ε / 2), rfl, Susp.dir_mk_of_pos hρ⟩⟩

/-! ## 4. The vectors of `ℝ^{1,2}` -/

/-- A transitive relation that holds near every parameter holds between the ends. -/
theorem rel_of_local {r : ℝ → ℝ → Prop} (htr : ∀ u v w, r u v → r v w → r u w) {p q : ℝ} (hrefl : r p p) (hpq : p ≤ q)
    (h : ∀ u ∈ Icc p q, ∃ δ > 0, ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, |x - u| < δ → |y - u| < δ → x ≤ y → r x y) : r p q := by
  choose! δ hδ hr using h
  obtain ⟨t, ht0, hmono, ⟨m, hm⟩, htmem, ht⟩ := Causal.exists_subdivision_Icc hpq (O := fun τ : Icc p q => ball (τ : ℝ) (δ τ)) (fun _ => isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hδ x hx)⟩
  have key : ∀ n, r p (t n) := fun n => by
    induction n with
    | zero => rw [ht0]; exact hrefl
    | succ n ih =>
      obtain ⟨τ, hτ⟩ := ht n
      have hle := hmono (Nat.le_succ n)
      exact htr _ _ _ ih (hr τ τ.2 _ (htmem n) _ (htmem (n + 1)) (hτ (left_mem_Icc.2 hle)) (hτ (right_mem_Icc.2 hle)) hle)
  have := key m
  rwa [hm m le_rfl] at this

theorem isClosed_isFutureCausal : IsClosed {v : 𝕄 | Causal.Flat.IsFutureCausal v} :=
  (isClosed_le continuous_const continuous_fst).inter (isClosed_le Causal.Flat.continuous_minkQ continuous_const)

/-- On the hyperboloid `{Q = 1}` the future of a point close to a photon is close to it: `y ∈ x + J⁺`, `Q x = Q y = 1`, `x₀ > 0`. -/
theorem slope_dist {x y : 𝕄} (hx : Causal.Flat.minkQ x = 1) (hy : Causal.Flat.minkQ y = 1) (h : Causal.Flat.IsFutureCausal (y - x)) (h0 : 0 < x.1) :
    0 < y.1 ∧ ‖y.1⁻¹ • y.2 - x.1⁻¹ • x.2‖ ≤ x.1⁻¹ := by
  obtain ⟨h1, h2⟩ := h
  simp only [Causal.Flat.minkQ, Prod.fst_sub, Prod.snd_sub] at hx hy h1 h2
  have hy0 : 0 < y.1 := by linarith
  refine ⟨hy0, ?_⟩
  have e1 : ‖y.2 - x.2‖ ^ 2 = ‖y.2‖ ^ 2 - 2 * inner ℝ y.2 x.2 + ‖x.2‖ ^ 2 := norm_sub_sq_real _ _
  have e2 : ‖y.1⁻¹ • y.2 - x.1⁻¹ • x.2‖ ^ 2 = y.1⁻¹ ^ 2 * ‖y.2‖ ^ 2 - 2 * (y.1⁻¹ * x.1⁻¹ * inner ℝ y.2 x.2) + x.1⁻¹ ^ 2 * ‖x.2‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  have hi : 1 + x.1 * y.1 ≤ inner ℝ y.2 x.2 := by nlinarith
  have hyx : y.1⁻¹ ≤ x.1⁻¹ := inv_anti₀ h0 (by linarith)
  have hyp : 0 < y.1⁻¹ := inv_pos.2 hy0
  have hxp : 0 < x.1⁻¹ := inv_pos.2 h0
  have k1 : y.1⁻¹ * y.1 = 1 := inv_mul_cancel₀ hy0.ne'
  have k2 : x.1⁻¹ * x.1 = 1 := inv_mul_cancel₀ h0.ne'
  refine abs_le_of_sq_le_sq' ?_ hxp.le |>.2
  rw [e2, show ‖y.2‖ ^ 2 = 1 + y.1 ^ 2 by linarith, show ‖x.2‖ ^ 2 = 1 + x.1 ^ 2 by linarith]
  have k3 : y.1⁻¹ * x.1⁻¹ * (1 + x.1 * y.1) ≤ y.1⁻¹ * x.1⁻¹ * inner ℝ y.2 x.2 := mul_le_mul_of_nonneg_left hi (by positivity)
  have k4 : y.1⁻¹ * x.1⁻¹ * (1 + x.1 * y.1) = y.1⁻¹ * x.1⁻¹ + 1 := by
    calc _ = y.1⁻¹ * x.1⁻¹ + (x.1⁻¹ * x.1) * (y.1⁻¹ * y.1) := by ring
      _ = _ := by rw [k1, k2, one_mul]
  have k5 : y.1⁻¹ ^ 2 * (1 + y.1 ^ 2) = y.1⁻¹ ^ 2 + 1 := by
    calc _ = y.1⁻¹ ^ 2 + (y.1⁻¹ * y.1) ^ 2 := by ring
      _ = _ := by rw [k1, one_pow]
  have k6 : x.1⁻¹ ^ 2 * (1 + x.1 ^ 2) = x.1⁻¹ ^ 2 + 1 := by
    calc _ = x.1⁻¹ ^ 2 + (x.1⁻¹ * x.1) ^ 2 := by ring
      _ = _ := by rw [k2, one_pow]
  rw [k5, k6]
  nlinarith

end Link

/-! ## 5. A causal curve of `e(Σ)` that comes to the vertex -/

section Approach

local notation "𝕄" => Causal.Minkowski 2

open GX.LiftedSingularHSStructure

/-- `KLe` read towards the future (`true`) or the past (`false`). -/
def rel (b : Bool) (x y : KAmb 2) : Prop := cond b (KLe (-1) x y) (KLe (-1) y x)

theorem isTrap_rel (b : Bool) : IsTrap (-1) (rel b) (CausCone b) := by cases b; exacts [isTrap_past (-1), isTrap_future (-1)]

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {b : Bool} {Λ : ℝ → Susp S} {p s : ℝ}

/-- **A causal curve of `e(Σ)`**, in the direction `b`, over `[p, s[`, off the vertex, whose radius tends to `0`. Nothing is asked at the vertex. -/
structure IsApproach (B : LiftedSingularHSStructure S) (b : Bool) (Λ : ℝ → Susp S) (p s : ℝ) : Prop where
  lt : p < s
  curve : CurveOver (dir b ((B.kSuspStructure (-1)).IsCurve (KLe (-1)))) (Ico p s) Λ
  pos : ∀ u ∈ Ico p s, 0 < (Λ u).r
  lim : Tendsto (fun u => ((Λ u).r : ℝ)) (𝓝[<] s) (𝓝 0)

namespace IsApproach

theorem sub (h : IsApproach B b Λ p s) {p' : ℝ} (hp : p' ∈ Ico p s) : IsApproach B b Λ p' s :=
  ⟨hp.2, curveOver_mono h.curve (Ico_subset_Ico_left hp.1) ⟨p', le_rfl, hp.2⟩ ordConnected_Ico, fun u hu => h.pos u ⟨hp.1.trans hu.1, hu.2⟩, h.lim⟩

/-- The curve between two of its times is a read curve. -/
theorem read (h : IsApproach B b Λ p s) (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω) {u v : ℝ} (hu : u ∈ Ico p s) (hv : v ∈ Ico p s) (huv : u < v) :
    B.IsReadCurve (-1) ω (rel b) fun r => Λ (u + (v - u) * r) := by
  have hO : ∀ r ∈ Icc (0 : ℝ) 1, Λ (u + (v - u) * r) ∉ (Susp.O : Set (Susp S)) := fun r hr => Susp.notMem_O_iff.2 (h.pos _ ⟨by nlinarith [hu.1, hr.1], by nlinarith [hv.2, hr.2]⟩)
  have h1 := h.curve.2.2 u hu v hv huv
  cases b
  · have h2 := (((isOwnCurve_iff_isCurve (fun r hr => hO (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)).2 h1).isReadCurve hB hω (isKInvariant_kle _)).rev
    simp only [sub_sub_cancel] at h2
    exact h2
  · exact ((isOwnCurve_iff_isCurve hO).2 h1).isReadCurve hB hω (isKInvariant_kle _)

/-- **The reading in a chart**, near every time. -/
theorem read_chart (h : IsApproach B b Λ p s) {u : ℝ} (hu : u ∈ Ico p s) {a : LiftedChart S} (ha : a ∈ B.atlas) (hua : (Λ u).dir ∈ a.chart.source) :
    ∃ δ > 0, ∀ x ∈ Ico p s, |x - u| < δ → (Λ x).dir ∈ a.chart.source ∧ ∀ y ∈ Ico p s, |y - u| < δ → x < y →
      rel b (kStraight (-1) (a.radial (Λ x))) (kStraight (-1) (a.radial (Λ y))) := by
  set q := (u + s) / 2 with hq
  have hq1 : u < q := by linarith [hu.2]
  have hq2 : q < s := by linarith [hu.2]
  have hpq : p < q := hu.1.trans_lt hq1
  have hd : 0 < q - p := by linarith
  have h1 := h.curve.2.2 p ⟨le_rfl, h.lt⟩ q ⟨hpq.le, hq2⟩ hpq
  have hsrc : Λ u ∈ (a.kConeChart (-1)).source := mem_kConeChart_source_iff.2 ⟨h.pos u hu, hua⟩
  have hreg : Λ u ∉ (B.kSuspStructure (-1)).sing := fun hn => notMem_sing_of_mem_chart ha hua ((mem_kSuspSing_iff_dir (h.pos u hu)).1 hn)
  have hmem : ∀ x ∈ Ico p s, |x - u| < q - u → (x - p) / (q - p) ∈ Icc (0 : ℝ) 1 := fun x hx hxu =>
    ⟨div_nonneg (by linarith [hx.1]) hd.le, (div_le_one hd).2 (by linarith [(abs_lt.1 hxu).2])⟩
  have hdist : ∀ x, |(x - p) / (q - p) - (u - p) / (q - p)| = |x - u| / (q - p) := fun x => by
    rw [← sub_div, abs_div, abs_of_pos hd]; congr 2; ring
  have hback : ∀ x, p + (q - p) * ((x - p) / (q - p)) = x := fun x => by rw [mul_div_cancel₀ _ hd.ne']; ring
  have hu0 := hmem u hu (by simpa using hq1)
  cases b
  · have h1' : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) fun t => Λ (p + (q - p) * (1 - t)) := h1
    obtain ⟨δ, hδ, hw⟩ := B.exists_read h1' (s := 1 - (u - p) / (q - p)) ⟨by linarith [hu0.2], by linarith [hu0.1]⟩ (by simp only [sub_sub_cancel, hback]; exact hreg) ha (by simp only [sub_sub_cancel, hback]; exact hsrc)
    have hin : ∀ x ∈ Ico p s, |x - u| < min (δ * (q - p)) (q - u) → 1 - (x - p) / (q - p) ∈ parWin (1 - (u - p) / (q - p)) δ := fun x hx hxu => by
      have k1 := hmem x hx (hxu.trans_le (min_le_right _ _))
      have k2 : |(x - p) / (q - p) - (u - p) / (q - p)| < δ := by rw [hdist, div_lt_iff₀ hd]; exact hxu.trans_le (min_le_left _ _)
      have k3 := abs_lt.1 k2
      exact ⟨⟨by linarith, by linarith⟩, by linarith [k1.2], by linarith [k1.1]⟩
    refine ⟨min (δ * (q - p)) (q - u), lt_min (mul_pos hδ hd) (by linarith), fun x hx hxu => ⟨?_, fun y hy hyu hxy => ?_⟩⟩
    · have := (hw _ (hin x hx hxu)).1
      simp only [sub_sub_cancel, hback] at this
      exact (mem_kConeChart_source_iff.1 this).2
    · have := (hw _ (hin y hy hyu)).2 _ (hin x hx hxu) (by have := div_lt_div_of_pos_right (show x - p < y - p by linarith) hd; linarith)
      simp only [sub_sub_cancel, hback] at this
      exact this
  · have h1' : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) fun t => Λ (p + (q - p) * t) := h1
    obtain ⟨δ, hδ, hw⟩ := B.exists_read h1' (s := (u - p) / (q - p)) hu0 (by simp only [hback]; exact hreg) ha (by simp only [hback]; exact hsrc)
    have hin : ∀ x ∈ Ico p s, |x - u| < min (δ * (q - p)) (q - u) → (x - p) / (q - p) ∈ parWin ((u - p) / (q - p)) δ := fun x hx hxu => by
      have k1 := hmem x hx (hxu.trans_le (min_le_right _ _))
      have k2 : |(x - p) / (q - p) - (u - p) / (q - p)| < δ := by rw [hdist, div_lt_iff₀ hd]; exact hxu.trans_le (min_le_left _ _)
      have k3 := abs_lt.1 k2
      exact ⟨⟨by linarith, by linarith⟩, k1⟩
    refine ⟨min (δ * (q - p)) (q - u), lt_min (mul_pos hδ hd) (by linarith), fun x hx hxu => ⟨?_, fun y hy hyu hxy => ?_⟩⟩
    · have := (hw _ (hin x hx hxu)).1
      simp only [hback] at this
      exact (mem_kConeChart_source_iff.1 this).2
    · have := (hw _ (hin x hx hxu)).2 _ (hin y hy hyu) (div_lt_div_of_pos_right (by linarith) hd)
      simp only [hback] at this
      exact this

theorem continuousOn (h : IsApproach B b Λ p s) : ContinuousOn Λ (Ico p s) := fun u hu => by
  have h1 := curveOver_continuousOn_Icc (Γ := dir b ((B.kSuspStructure (-1)).IsCurve (KLe (-1)))) (fun γ hγ => by
    cases b
    · have h2 : ContinuousOn (fun t => γ (1 - t)) (Icc 0 1) := hγ.1
      have := h2.comp (f := fun t : ℝ => 1 - t) (s := Icc (0 : ℝ) 1) (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact this.congr fun t _ => by simp
    · exact hγ.1) h.curve (left_mem_Ico.2 h.lt) (show (u + s) / 2 ∈ Ico p s from ⟨by linarith [hu.1, hu.2], by linarith [hu.2]⟩)
  refine (h1 u ⟨hu.1, by linarith [hu.2]⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show u < (u + s) / 2 by linarith [hu.2]))] with y hy hy' using ⟨hy.1, le_of_lt hy'⟩

theorem continuousOn_dir (h : IsApproach B b Λ p s) : ContinuousOn (fun u => (Λ u).dir) (Ico p s) := fun u hu =>
  (Susp.continuousAt_dir (h.pos u hu)).comp_continuousWithinAt (h.continuousOn u hu)

/-- **The cone of the direction `b` is not left.** -/
theorem trap (h : IsApproach B b Λ p s) (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω) {u v : ℝ} (hu : u ∈ Ico p s) (hv : v ∈ Ico p s) (huv : u ≤ v)
    (hK : B.ValIn ω (CausCone b) (Λ u)) : B.ValIn ω (CausCone b) (Λ v) := by
  rcases huv.eq_or_lt with rfl | hlt
  · exact hK
  have := (h.read hB hω hu hv hlt).trap_off hω (isTrap_rel b) (a := 0) (b := 1) le_rfl zero_le_one le_rfl
    (fun r hr => h.pos _ ⟨by nlinarith [hu.1, hr.1], by nlinarith [hv.2, hr.2]⟩) (by simpa using hK)
  simpa using this

/-- **The opposite cone is not entered.** -/
theorem trap_back (h : IsApproach B b Λ p s) (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω) {u v : ℝ} (hu : u ∈ Ico p s) (hv : v ∈ Ico p s) (huv : u ≤ v)
    (hK : B.ValIn ω (CausCone (!b)) (Λ v)) : B.ValIn ω (CausCone (!b)) (Λ u) := by
  rcases huv.eq_or_lt with rfl | hlt
  · exact hK
  have h1 := (h.read hB hω hu hv hlt).rev
  have e : (fun x y => rel b y x) = rel (!b) := by cases b <;> rfl
  rw [e] at h1
  have := h1.trap_off hω (isTrap_rel (!b)) (a := 0) (b := 1) le_rfl zero_le_one le_rfl
    (fun r hr => h.pos _ ⟨by nlinarith [hu.1, hr.2], by nlinarith [hv.2, hr.1]⟩) (by simpa using hK)
  simpa using this

/-- `Q` is at most quadratic in the radius, the link being compact. -/
theorem exists_valQ_bound [CompactSpace S] (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω) : ∃ C, ∀ z : Susp S, 0 < z.r → |B.valQ ω z| ≤ C * (z.r : ℝ) ^ 2 := by
  have h1 : Continuous fun σ : S => B.valQ ω (Susp.mk (σ, 1)) := continuous_iff_continuousAt.2 fun σ =>
    ContinuousAt.comp (g := B.valQ ω) (f := fun σ : S => Susp.mk (σ, 1)) (continuousAt_valQ hB hω one_pos) (Susp.continuous_mk_left 1).continuousAt
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
  refine ⟨C, fun z hz => ?_⟩
  obtain ⟨w, hw⟩ := exists_isDir (B := B) (ω := ω) z.dir
  have e1 : B.valQ ω z = (z.r : ℝ) ^ 2 * Causal.Flat.minkQ w := by
    rw [valQ_eq (v := (z.r : ℝ) • w) ⟨hz, w, hw, 1, rfl⟩, Causal.Flat.minkQ_smul]
  have hd : (Susp.mk (z.dir, 1) : Susp S).dir = z.dir := Susp.dir_mk_of_pos one_pos
  have e2 : B.valQ ω (Susp.mk (z.dir, 1)) = Causal.Flat.minkQ w := by
    rw [valQ_eq (v := w) ⟨one_pos, w, hd.symm ▸ hw, 1, by simp⟩]
  have := hC z.dir (mem_univ _)
  rw [e2, Real.norm_eq_abs] at this
  rw [e1, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

/-- **The curve does not come to the vertex from the cone of its own direction**: there `Q ≤ 0` decreases, and where it is constant the radius increases. -/
theorem false_of_valIn [CompactSpace S] (h : IsApproach B b Λ p s) (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω) {u : ℝ} (hu : u ∈ Ico p s) :
    ¬ B.ValIn ω (CausCone b) (Λ u) := by
  intro hK
  have hall : ∀ v ∈ Ico u s, B.ValIn ω (CausCone b) (Λ v) := fun v hv => h.trap hB hω hu ⟨hu.1.trans hv.1, hv.2⟩ hv.1 hK
  have hin : ∀ v ∈ Ico u s, v ∈ Ico p s := fun v hv => ⟨hu.1.trans hv.1, hv.2⟩
  -- the local statement between two times
  have hseg : ∀ x ∈ Ico u s, ∀ y ∈ Ico u s, x < y → ∀ r ∈ Icc (0 : ℝ) 1, x + (y - x) * r ∈ Ico u s := fun x hx y hy hxy r hr =>
    ⟨by nlinarith [hx.1, hr.1], by nlinarith [hy.2, hr.2]⟩
  have hdec : ∀ x ∈ Ico u s, ∀ y ∈ Ico u s, x ≤ y → B.valQ ω (Λ y) ≤ B.valQ ω (Λ x) := fun x hx y hy hxy => by
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have := le_of_pointwise (f := fun r => B.valQ ω (Λ (x + (y - x) * r))) le_rfl zero_le_one le_rfl fun r hr => by
      obtain ⟨δ, hδ, hw⟩ := (h.read hB hω (hin x hx) (hin y hy) hlt).valQ_step hω (isTrap_rel b) hr (h.pos _ (hin _ (hseg x hx y hy hlt r hr))) (hall _ (hseg x hx y hy hlt r hr))
      exact ⟨δ, hδ, fun t ht _ => ⟨fun hlt' => ((hw t ht (hall _ (hseg x hx y hy hlt t ht.2))).1 hlt').1, fun hlt' => ((hw t ht (hall _ (hseg x hx y hy hlt t ht.2))).2 hlt').1⟩⟩
    simpa using this
  have hnp : ∀ x ∈ Ico u s, B.valQ ω (Λ x) ≤ 0 := fun x hx => by
    obtain ⟨v, hv⟩ := exists_isRad (B := B) (ω := ω) (h.pos x (hin x hx))
    rw [valQ_eq hv]; exact (isTrap_rel b).nonpos (hall x hx v hv)
  haveI : (𝓝[<] s).NeBot := inferInstance
  obtain ⟨C, hC⟩ := exists_valQ_bound hB hω
  have hQ0 : Tendsto (fun x => B.valQ ω (Λ x)) (𝓝[<] s) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => C * ((Λ x).r : ℝ) ^ 2) ?_ (by have := (h.lim.pow 2).const_mul C; simpa using this)
    filter_upwards [Ico_mem_nhdsLT h.lt] with x hx using hC _ (h.pos x hx)
  have hzero : ∀ x ∈ Ico u s, B.valQ ω (Λ x) = 0 := fun x hx => le_antisymm (hnp x hx) (le_of_tendsto hQ0 (by
    filter_upwards [Ico_mem_nhdsLT hx.2] with y hy using hdec x hx y ⟨hx.1.trans hy.1, hy.2⟩ hy.1))
  have hinc : ∀ x ∈ Ico u s, ((Λ u).r : ℝ) ≤ (Λ x).r := fun x hx => by
    have hu' : u ∈ Ico u s := ⟨le_rfl, hu.2⟩
    rcases hx.1.eq_or_lt with rfl | hlt
    · exact le_rfl
    have := le_of_pointwise (f := fun r => -((Λ (u + (x - u) * r)).r : ℝ)) le_rfl zero_le_one le_rfl fun r hr => by
      obtain ⟨δ, hδ, hw⟩ := (h.read hB hω (hin u hu') (hin x hx) hlt).valQ_step hω (isTrap_rel b) hr (h.pos _ (hin _ (hseg u hu' x hx hlt r hr))) (hall _ (hseg u hu' x hx hlt r hr))
      have e : ∀ t ∈ Icc (0 : ℝ) 1, B.valQ ω (Λ (u + (x - u) * t)) = B.valQ ω (Λ (u + (x - u) * r)) := fun t ht => by
        rw [hzero _ (hseg u hu' x hx hlt t ht), hzero _ (hseg u hu' x hx hlt r hr)]
      exact ⟨δ, hδ, fun t ht _ => ⟨fun hlt' => neg_le_neg (((hw t ht (hall _ (hseg u hu' x hx hlt t ht.2))).1 hlt').2 (e t ht.2)).2,
        fun hlt' => neg_le_neg (((hw t ht (hall _ (hseg u hu' x hx hlt t ht.2))).2 hlt').2 (e t ht.2)).2⟩⟩
    simp only [mul_one, add_sub_cancel, mul_zero, add_zero] at this
    linarith
  have h0 : ((Λ u).r : ℝ) ≤ 0 := ge_of_tendsto h.lim (by filter_upwards [Ico_mem_nhdsLT hu.2] with x hx using hinc x hx)
  exact absurd (NNReal.coe_pos.2 (h.pos u hu)) (not_lt.2 h0)

end IsApproach

end Approach

/-! ## 6. In the de Sitter part: one chart, and the circles of photons -/

section DeSitter

local notation "𝕄" => Causal.Minkowski 2

open GX.LiftedSingularHSStructure

/-- The sign of a direction of time. -/
def sgn (b : Bool) : ℝ := cond b 1 (-1)

/-- The central projection of `X_{-1}` from the centre: between space-like values it sends the causal relation into that of `ℝ^{1,2}` (`rel_gnomon`); the converse is false. -/
def gnomon (v : 𝕄) : 𝕄 := (√(1 + Causal.Flat.minkQ v))⁻¹ • v

theorem rel_gnomon {b : Bool} {v w : 𝕄} (hv : 0 < Causal.Flat.minkQ v) (hw : 0 < Causal.Flat.minkQ w) (h : rel b (kStraight (-1) v) (kStraight (-1) w)) :
    Causal.Flat.IsFutureCausal (sgn b • (gnomon w - gnomon v)) := by
  have key : ∀ v w : 𝕄, 0 < Causal.Flat.minkQ v → 0 < Causal.Flat.minkQ w → KLe (-1) (kStraight (-1) v) (kStraight (-1) w) → Causal.Flat.IsFutureCausal (gnomon w - gnomon v) := by
    intro v w hv hw h
    have x1 : 0 < √(1 + Causal.Flat.minkQ v) := Real.sqrt_pos.2 (by linarith)
    have x2 : 0 < √(1 + Causal.Flat.minkQ w) := Real.sqrt_pos.2 (by linarith)
    have h1 := isFutureCausal_cert_of_nonpos (κ := -1) (by norm_num) (kStraight_mem_kE (-1) v) (kStraight_mem_kE (-1) w) h
    rw [kStraight_neg_one_of_nonneg hv.le, kStraight_neg_one_of_nonneg hw.le] at h1
    have h2 := isFutureCausal_smul_of_pos (h1 (mul_pos x1 x2).le) (inv_pos.2 (mul_pos x1 x2))
    have e : (√(1 + Causal.Flat.minkQ v) * √(1 + Causal.Flat.minkQ w))⁻¹ • (√(1 + Causal.Flat.minkQ v) • w - √(1 + Causal.Flat.minkQ w) • v) = gnomon w - gnomon v := by
      rw [gnomon, gnomon, smul_sub, smul_smul, smul_smul]; congr 2 <;> field_simp
    rwa [e] at h2
  cases b
  · have := key w v hw hv h
    simpa [sgn] using this
  · simpa [sgn] using key v w hv hw h

theorem dsHat_chart {S : Type*} [TopologicalSpace S] (a : LiftedChart S) {z : Susp S} (hz : 0 < z.r) (hza : z.dir ∈ a.chart.source) :
    dsHat (a.chart z.dir) = (√(Causal.Flat.minkQ (a.radial z)))⁻¹ • a.radial z := by
  have hc : 0 < (z.r : ℝ) * ‖a.lift z.dir‖ := mul_pos (NNReal.coe_pos.2 hz) (norm_pos_iff.2 (a.lift_ne _ hza))
  refine dsHat_of_coe_eq (inv_pos.2 hc) ?_
  rw [LiftedSingularHSStructure.radial_eq, eq_inv_smul_iff₀ hc.ne', mul_smul, ← a.lift_eq _ hza]

/-- **Close to a photon of `HS²`** the causal curves of `dS²` go, in one of the two directions of time, to points close to it. -/
theorem exists_photon_nhds {τ₀ : HS 2} (h0 : Causal.Flat.minkQ (τ₀ : 𝕄) = 0) {N : Set (HS 2)} (hN : N ∈ 𝓝 τ₀) :
    ∃ b : Bool, ∃ U ∈ 𝓝 τ₀, ∀ τ ∈ U, ∀ τ' : HS 2, cond b (DSLe τ τ') (DSLe τ' τ) → τ' ∈ N := by
  -- the sign of the photon
  have hne : (τ₀ : 𝕄).1 ≠ 0 := fun h => by
    have h1 : (τ₀ : 𝕄).2 = 0 := by simpa [Causal.Flat.minkQ, h] using h0
    exact raySphere_ne_zero τ₀ (Prod.ext h h1)
  obtain ⟨b, hb⟩ : ∃ b : Bool, 0 < sgn b * (τ₀ : 𝕄).1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨false, by simp only [sgn, cond_false]; linarith⟩
    · exact ⟨true, by simpa [sgn] using h⟩
  have hs1 : sgn b * sgn b = 1 := by cases b <;> simp [sgn]
  have hs0 : sgn b ≠ 0 := fun h => by simp [h] at hs1
  -- a point of `HS²` of the sign of `τ₀` and its slope
  let P : 𝕄 → EuclideanSpace ℝ (Fin 2) := fun v => v.1⁻¹ • v.2
  let F : EuclideanSpace ℝ (Fin 2) → HS 2 := fun x => rayNormalize τ₀ (sgn b • ((1, x) : 𝕄))
  have hF0 : ∀ x, sgn b • ((1, x) : 𝕄) ≠ 0 := fun x h => by have := congrArg Prod.fst h; simp [hs0] at this
  have hF : ∀ τ : HS 2, 0 < sgn b * (τ : 𝕄).1 → F (P τ) = τ := fun τ hτ => by
    have hτ1 : (τ : 𝕄).1 ≠ 0 := fun h => by simp [h] at hτ
    have e : sgn b • ((1, P τ) : 𝕄) = (sgn b * (τ : 𝕄).1⁻¹) • (τ : 𝕄) := by
      refine Prod.ext ?_ ?_
      · simp [hτ1]
      · simp only [P, Prod.smul_snd, smul_smul]
    have hpos : 0 < sgn b * (τ : 𝕄).1⁻¹ := by
      have : sgn b * (τ : 𝕄).1⁻¹ = (sgn b * (τ : 𝕄).1) * ((τ : 𝕄).1⁻¹) ^ 2 := by field_simp
      rw [this]; exact mul_pos hτ (by positivity)
    show rayNormalize τ₀ (sgn b • ((1, P τ) : 𝕄)) = τ
    rw [e, rayNormalize_smul_of_pos τ₀ (raySphere_ne_zero τ) hpos, rayNormalize_raySphere]
  have hFc : ContinuousAt F (P τ₀) := ContinuousAt.comp (g := rayNormalize τ₀) (f := fun x : EuclideanSpace ℝ (Fin 2) => sgn b • ((1, x) : 𝕄))
    (continuousAt_rayNormalize τ₀ (hF0 _)) (by fun_prop)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (hFc.preimage_mem_nhds (by rw [hF τ₀ hb]; exact hN))
  have c1 : Continuous fun τ : HS 2 => (τ : 𝕄).1 := continuous_fst.comp continuous_subtype_val
  have c2 : ContinuousAt (fun τ : HS 2 => P τ) τ₀ := (c1.continuousAt.inv₀ hne).smul (continuous_snd.comp continuous_subtype_val).continuousAt
  have c3 : ContinuousAt (fun τ : HS 2 => √(Causal.Flat.minkQ (τ : 𝕄)) * (sgn b * (τ : 𝕄).1)⁻¹) τ₀ :=
    (Real.continuous_sqrt.comp (Causal.Flat.continuous_minkQ.comp continuous_subtype_val)).continuousAt.mul ((continuous_const.mul c1).continuousAt.inv₀ hb.ne')
  have e1 : ∀ᶠ τ : HS 2 in 𝓝 τ₀, 0 < sgn b * (τ : 𝕄).1 ∧ dist (P τ) (P τ₀) < η / 2 ∧ √(Causal.Flat.minkQ (τ : 𝕄)) * (sgn b * (τ : 𝕄).1)⁻¹ < η / 2 :=
    ((continuous_const.mul c1).continuousAt.eventually (lt_mem_nhds hb)).and ((c2.eventually (ball_mem_nhds _ (by linarith))).and
      (c3.eventually (gt_mem_nhds (by simp only [h0, Real.sqrt_zero, zero_mul]; linarith))))
  refine ⟨b, _, e1, fun τ ⟨k1, k2, k3⟩ τ' h => ?_⟩
  -- the two points on the hyperboloid, with the sign of `τ₀`
  obtain ⟨hτ, hτ', hJ⟩ : τ ∈ HS.piece 2 .deSitter ∧ τ' ∈ HS.piece 2 .deSitter ∧ Causal.Flat.IsFutureCausal (sgn b • dsHat τ' - sgn b • dsHat τ) := by
    cases b
    · exact ⟨h.2.1, h.1, by have := h.2.2; simpa [sgn, neg_add_eq_sub] using this⟩
    · exact ⟨h.1, h.2.1, by have := h.2.2; simpa [sgn] using this⟩
  have hq : ∀ σ : HS 2, σ ∈ HS.piece 2 .deSitter → 0 < √(Causal.Flat.minkQ (σ : 𝕄)) := fun σ hσ => Real.sqrt_pos.2 hσ
  have hQ : ∀ σ : HS 2, σ ∈ HS.piece 2 .deSitter → Causal.Flat.minkQ (sgn b • dsHat σ) = 1 := fun σ hσ => by
    rw [Causal.Flat.minkQ_smul, minkQ_dsHat hσ, pow_two, hs1, one_mul]
  have hfst : ∀ σ : HS 2, (sgn b • dsHat σ).1 = (√(Causal.Flat.minkQ (σ : 𝕄)))⁻¹ * (sgn b * (σ : 𝕄).1) := fun σ => by
    simp only [dsHat, Prod.smul_fst, smul_eq_mul]; ring
  have hP : ∀ σ : HS 2, σ ∈ HS.piece 2 .deSitter → P (sgn b • dsHat σ) = P σ := fun σ hσ => by
    simp only [P, dsHat, smul_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    congr 1
    rw [mul_inv]
    have := mul_ne_zero hs0 (inv_ne_zero (hq σ hσ).ne')
    rw [mul_comm (sgn b * _)⁻¹, mul_assoc, inv_mul_cancel₀ this, mul_one]
  have hx0 : 0 < (sgn b • dsHat τ).1 := by rw [hfst]; exact mul_pos (inv_pos.2 (hq τ hτ)) k1
  obtain ⟨g1, g2⟩ := slope_dist (hQ τ hτ) (hQ τ' hτ') hJ hx0
  have g2' : dist (P τ') (P τ) ≤ √(Causal.Flat.minkQ (τ : 𝕄)) * (sgn b * (τ : 𝕄).1)⁻¹ := by
    have h1 : dist (P (sgn b • dsHat τ')) (P (sgn b • dsHat τ)) ≤ (sgn b • dsHat τ).1⁻¹ := by rw [dist_eq_norm]; exact g2
    rwa [hP τ' hτ', hP τ hτ, hfst, mul_inv, inv_inv] at h1
  have hpos' : 0 < sgn b * (τ' : 𝕄).1 := by
    rw [hfst] at g1
    exact (mul_pos_iff_of_pos_left (inv_pos.2 (hq τ' hτ'))).1 g1
  have := hball (show P τ' ∈ ball (P τ₀) η from mem_ball.2 (by linarith [dist_triangle (P τ') (P τ) (P τ₀)]))
  rw [mem_preimage, hF τ' hpos'] at this
  exact this

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {b : Bool} {Λ : ℝ → Susp S} {p s : ℝ}

theorem minkQ_lift_pos (hω : B.IsRayDir ω) {σ : S} (hσ : ∀ b, σ ∉ B.causPart b) {a : LiftedChart S} (ha : a ∈ B.atlas) (hσa : σ ∈ a.chart.source) :
    0 < Causal.Flat.minkQ (a.lift σ) := by
  have hd : B.IsDir ω σ (a.lift σ) := Or.inr ⟨a, ha, hσa, rfl⟩
  rcases minkQ_pos_or_isFutureCausal_or_neg (a.lift σ) with h | h | h
  · exact h
  · exact absurd ((hd.causCone_iff hω true).1 h) (hσ true)
  · exact absurd ((hd.causCone_iff hω false).1 h) (hσ false)

theorem mem_deSitter_of_lift {a : LiftedChart S} {σ : S} (hσa : σ ∈ a.chart.source) (h : 0 < Causal.Flat.minkQ (a.lift σ)) : a.chart σ ∈ HS.piece 2 .deSitter := by
  rw [a.lift_eq σ hσa, Causal.Flat.minkQ_smul] at h
  exact (mul_pos_iff_of_pos_left (by have := norm_pos_iff.2 (a.lift_ne σ hσa); positivity)).1 h

namespace IsApproach

theorem minkQ_radial_pos (h : IsApproach B b Λ p s) (hω : B.IsRayDir ω) (hds : ∀ u ∈ Ico p s, ∀ b, (Λ u).dir ∉ B.causPart b) {u : ℝ} (hu : u ∈ Ico p s)
    {a : LiftedChart S} (ha : a ∈ B.atlas) (hua : (Λ u).dir ∈ a.chart.source) : 0 < Causal.Flat.minkQ (a.radial (Λ u)) := by
  rw [radial_eq, Causal.Flat.minkQ_smul]
  have := NNReal.coe_pos.2 (h.pos u hu)
  exact mul_pos (by positivity) (minkQ_lift_pos hω (hds u hu) ha hua)

/-- **A curve over the de Sitter part does not come to the vertex inside one chart**: its point would be after, or before, the vertex. -/
theorem false_of_chart (h : IsApproach B b Λ p s) (hω : B.IsRayDir ω) (hds : ∀ u ∈ Ico p s, ∀ b, (Λ u).dir ∉ B.causPart b)
    {a : LiftedChart S} (ha : a ∈ B.atlas) {K : Set S} (hK : IsCompact K) (hKa : K ⊆ a.chart.source) (hin : ∀ u ∈ Ico p s, (Λ u).dir ∈ K) : False := by
  have hQ : ∀ u ∈ Ico p s, 0 < Causal.Flat.minkQ (a.radial (Λ u)) := fun u hu => h.minkQ_radial_pos hω hds hu ha (hKa (hin u hu))
  have hrel : ∀ x ∈ Ico p s, ∀ y ∈ Ico p s, x ≤ y → Causal.Flat.IsFutureCausal (sgn b • (gnomon (a.radial (Λ y)) - gnomon (a.radial (Λ x)))) := fun x hx y hy hxy => by
    refine rel_of_local (r := fun x y => Causal.Flat.IsFutureCausal (sgn b • (gnomon (a.radial (Λ y)) - gnomon (a.radial (Λ x))))) (fun u v w h1 h2 => ?_) ?_ hxy fun u hu => ?_
    · have := isFutureCausal_add h2 h1
      rwa [← smul_add, sub_add_sub_cancel] at this
    · simp [Causal.Flat.IsFutureCausal, Causal.Flat.minkQ]
    · have hsub : ∀ t ∈ Icc x y, t ∈ Ico p s := fun t ht => ⟨hx.1.trans ht.1, ht.2.trans_lt hy.2⟩
      obtain ⟨δ, hδ, hw⟩ := h.read_chart (hsub u hu) ha (hKa (hin u (hsub u hu)))
      refine ⟨δ, hδ, fun t ht t' ht' h1 h2 htt => ?_⟩
      rcases htt.eq_or_lt with rfl | hlt
      · simp [Causal.Flat.IsFutureCausal, Causal.Flat.minkQ]
      · exact rel_gnomon (hQ t (hsub t ht)) (hQ t' (hsub t' ht')) ((hw t (hsub t ht) h1).2 t' (hsub t' ht') h2 hlt)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (a.continuousOn_lift.mono hKa)
  have hlim : Tendsto (fun u => gnomon (a.radial (Λ u))) (𝓝[<] s) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun u => ((Λ u).r : ℝ) * C) ?_ (by have := h.lim.mul_const C; simpa using this)
    filter_upwards [Ico_mem_nhdsLT h.lt] with u hu
    have h1 : 1 ≤ √(1 + Causal.Flat.minkQ (a.radial (Λ u))) := Real.one_le_sqrt.2 (by linarith [hQ u hu])
    rw [gnomon, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ 1 * ‖a.radial (Λ u)‖ := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1) (norm_nonneg _)
      _ = ((Λ u).r : ℝ) * ‖a.lift (Λ u).dir‖ := by rw [one_mul, radial_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC _ (hin u hu)) (NNReal.coe_nonneg _)
  have hp : p ∈ Ico p s := ⟨le_rfl, h.lt⟩
  have h1 := isClosed_isFutureCausal.mem_of_tendsto ((hlim.sub_const (gnomon (a.radial (Λ p)))).const_smul (sgn b))
    (by filter_upwards [Ico_mem_nhdsLT h.lt] with u hu using hrel p hp u hu hu.1)
  have h2 := h1.2
  rw [zero_sub, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_neg, gnomon, Causal.Flat.minkQ_smul] at h2
  have h3 : 0 < √(1 + Causal.Flat.minkQ (a.radial (Λ p))) := Real.sqrt_pos.2 (by linarith [hQ p hp])
  have h4 : 0 < sgn b ^ 2 := by cases b <;> simp [sgn]
  exact absurd h2 (not_le.2 (mul_pos h4 (mul_pos (by positivity) (hQ p hp))))

/-- The order of `dS²`, in a chart that contains the direction between two times. -/
theorem dsLe_chart (h : IsApproach B b Λ p s) (hω : B.IsRayDir ω) (hds : ∀ u ∈ Ico p s, ∀ b, (Λ u).dir ∉ B.causPart b)
    {a : LiftedChart S} (ha : a ∈ B.atlas) {x y : ℝ} (hx : x ∈ Ico p s) (hy : y ∈ Ico p s) (hxy : x ≤ y) (hin : ∀ u ∈ Icc x y, (Λ u).dir ∈ a.chart.source) :
    cond b (DSLe (a.chart (Λ x).dir) (a.chart (Λ y).dir)) (DSLe (a.chart (Λ y).dir) (a.chart (Λ x).dir)) := by
  have hsub : ∀ t ∈ Icc x y, t ∈ Ico p s := fun t ht => ⟨hx.1.trans ht.1, ht.2.trans_lt hy.2⟩
  have hdS : ∀ t ∈ Icc x y, a.chart (Λ t).dir ∈ HS.piece 2 .deSitter := fun t ht => mem_deSitter_of_lift (hin t ht) (minkQ_lift_pos hω (hds t (hsub t ht)) ha (hin t ht))
  refine rel_of_local (r := fun x y => cond b (DSLe (a.chart (Λ x).dir) (a.chart (Λ y).dir)) (DSLe (a.chart (Λ y).dir) (a.chart (Λ x).dir))) (fun u v w h1 h2 => ?_) ?_ hxy fun u hu => ?_
  · cases b
    · exact dsLe_trans h2 h1
    · exact dsLe_trans h1 h2
  · cases b <;> exact dsLe_refl (hdS x (left_mem_Icc.2 hxy))
  · obtain ⟨δ, hδ, hw⟩ := h.read_chart (hsub u hu) ha (hin u hu)
    refine ⟨δ, hδ, fun t ht t' ht' h1 h2 htt => ?_⟩
    rcases htt.eq_or_lt with rfl | hlt
    · cases b <;> exact dsLe_refl (hdS t ht)
    have hr := (hw t (hsub t ht) h1).2 t' (hsub t' ht') h2 hlt
    have q1 := h.minkQ_radial_pos hω hds (hsub t ht) ha (hin t ht)
    have q2 := h.minkQ_radial_pos hω hds (hsub t' ht') ha (hin t' ht')
    have e1 := dsHat_chart a (h.pos t (hsub t ht)) (hin t ht)
    have e2 := dsHat_chart a (h.pos t' (hsub t' ht')) (hin t' ht')
    cases b
    · exact ⟨hdS t' ht', hdS t ht, by rw [e1, e2]; exact isFutureCausal_dsHat_of_kle q2 q1 hr⟩
    · exact ⟨hdS t ht, hdS t' ht', by rw [e1, e2]; exact isFutureCausal_dsHat_of_kle q1 q2 hr⟩

/-- **The direction does not accumulate on a photon.** -/
theorem exists_nhds_photon (h : IsApproach B b Λ p s) [T2Space S] (hω : B.IsRayDir ω) (hds : ∀ u ∈ Ico p s, ∀ b, (Λ u).dir ∉ B.causPart b)
    {a : LiftedChart S} (ha : a ∈ B.atlas) {y : S} (hy : y ∈ a.chart.source) (h0 : Causal.Flat.minkQ (a.lift y) = 0) :
    ∃ U ∈ 𝓝 y, ∀ᶠ u in 𝓝[<] s, (Λ u).dir ∉ U := by
  have h0' : Causal.Flat.minkQ ((a.chart y : HS 2) : 𝕄) = 0 := by
    rw [a.lift_eq y hy, Causal.Flat.minkQ_smul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by have := norm_pos_iff.2 (a.lift_ne y hy); positivity)
  obtain ⟨N, hN, hNt, hNc⟩ := local_compact_nhds (a.chart.open_target.mem_nhds (a.chart.map_source hy))
  obtain ⟨b', U₀, hU₀, hstay⟩ := exists_photon_nhds h0' hN
  set K : Set S := a.chart.symm '' N with hK
  have hKc : IsCompact K := hNc.image_of_continuousOn (a.chart.continuousOn_symm.mono hNt)
  have hKa : K ⊆ a.chart.source := by rintro _ ⟨τ, hτ, rfl⟩; exact a.chart.map_target (hNt hτ)
  have hKm : ∀ σ ∈ a.chart.source, a.chart σ ∈ N → σ ∈ K := fun σ hσ h => ⟨_, h, a.chart.left_inv hσ⟩
  refine ⟨a.chart.source ∩ a.chart ⁻¹' U₀, inter_mem (a.chart.open_source.mem_nhds hy) ((a.chart.continuousAt hy).preimage_mem_nhds hU₀), ?_⟩
  by_contra hcon
  have hfr : ∀ x < s, ∃ u ∈ Ioo x s, (Λ u).dir ∈ a.chart.source ∩ a.chart ⁻¹' U₀ := fun x hx => by
    obtain ⟨u, h1, h2⟩ := ((not_eventually.1 hcon).and_eventually (Ioo_mem_nhdsLT hx)).exists
    exact ⟨u, h2, not_not.1 h1⟩
  have hdc := h.continuousOn_dir
  by_cases hbb : b' = b
  · subst hbb
    obtain ⟨u₀, hu₀, hu₀U⟩ := hfr p h.lt
    have hu₀' : u₀ ∈ Ico p s := ⟨hu₀.1.le, hu₀.2⟩
    have key : ∀ v ∈ Ico u₀ s, (∀ u ∈ Icc u₀ v, (Λ u).dir ∈ a.chart.source) → (Λ v).dir ∈ K := fun v hv hin =>
      hKm _ (hin v (right_mem_Icc.2 hv.1)) (hstay _ hu₀U.2 _ (h.dsLe_chart hω hds ha hu₀' ⟨hu₀'.1.trans hv.1, hv.2⟩ hv.1 hin))
    have hall : ∀ v ∈ Ico u₀ s, (Λ v).dir ∈ a.chart.source := fun v hv => by
      by_contra hn
      have hc : ContinuousOn (fun u => (Λ u).dir) (Icc u₀ v) := hdc.mono fun u hu => ⟨hu₀'.1.trans hu.1, hu.2.trans_lt hv.2⟩
      obtain ⟨t, ht, htn, hlt⟩ := exists_first_off hc a.chart.open_source hv.1 hu₀U.1 hn
      refine htn (hKa (hKc.isClosed.mem_of_tendsto (f := fun u => (Λ u).dir) (b := 𝓝[<] t) ((hc t ⟨ht.1.le, ht.2⟩).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))) ?_))
      · filter_upwards [Ico_mem_nhdsLT ht.1] with u hu using ⟨hu.1, hu.2.le.trans ht.2⟩
      · filter_upwards [Ico_mem_nhdsLT ht.1] with u hu using key u ⟨hu.1, (hu.2.trans_le ht.2).trans hv.2⟩ fun x hx => hlt x ⟨hx.1, hx.2.trans_lt hu.2⟩
    exact (h.sub hu₀').false_of_chart hω (fun u hu => hds u ⟨hu₀'.1.trans hu.1, hu.2⟩) ha hKc hKa fun v hv => key v hv fun u hu => hall u ⟨hu.1, hu.2.trans_lt hv.2⟩
  · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
    subst hb'
    refine h.false_of_chart hω hds ha hKc hKa fun v hv => ?_
    obtain ⟨u₀, hu₀, hu₀U⟩ := hfr v hv.2
    have hu₀' : u₀ ∈ Ico p s := ⟨hv.1.trans hu₀.1.le, hu₀.2⟩
    have key : ∀ x ∈ Icc v u₀, (∀ u ∈ Icc x u₀, (Λ u).dir ∈ a.chart.source) → (Λ x).dir ∈ K := fun x hx hin => by
      refine hKm _ (hin x (left_mem_Icc.2 hx.2)) (hstay _ hu₀U.2 _ ?_)
      have := h.dsLe_chart hω hds ha ⟨hv.1.trans hx.1, hx.2.trans_lt hu₀.2⟩ hu₀' hx.2 hin
      cases b <;> exact this
    have hc : ContinuousOn (fun u => (Λ u).dir) (Icc v u₀) := hdc.mono fun u hu => ⟨hv.1.trans hu.1, hu.2.trans_lt hu₀.2⟩
    have hall2 : ∀ u ∈ Icc v u₀, (Λ u).dir ∈ a.chart.source := fun x hx => by
      by_contra hn
      have hc' := hc.mono (Icc_subset_Icc_left hx.1)
      obtain ⟨t, ht, htn, hlt⟩ := exists_last_off hc' a.chart.open_source hx.2 hn hu₀U.1
      refine htn (hKa (hKc.isClosed.mem_of_tendsto (f := fun u => (Λ u).dir) (b := 𝓝[>] t) ((hc' t ⟨ht.1, ht.2.le⟩).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))) ?_))
      · filter_upwards [Ioc_mem_nhdsGT ht.2] with u hu using ⟨ht.1.trans hu.1.le, hu.2⟩
      · filter_upwards [Ioc_mem_nhdsGT ht.2] with u hu using key u ⟨hx.1.trans (ht.1.trans hu.1.le), hu.2⟩ fun x hx => hlt x ⟨hu.1.trans_le hx.1, hx.2⟩
    exact key v ⟨le_rfl, hu₀.1.le⟩ hall2

end IsApproach

end DeSitter

/-! ## 7. The reduction to the link -/

section Reduction

local notation "𝕄" => Causal.Minkowski 2

open GX.LiftedSingularHSStructure

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {b : Bool} {Λ : ℝ → Susp S} {p s : ℝ}

/-- **No imprisonment in the de Sitter part of the link**, in the direction `b`: a causal curve of `Σ` that stays in a compact part of `dS²(Σ)` (the points that are neither
in the hyperbolic regions nor photons) has a limit. A closed causal curve of `Σ` is against it. -/
def HasNoImprisonedCurve (B : LiftedSingularHSStructure S) (b : Bool) : Prop :=
  ∀ K : Set S, IsCompact K → (∀ σ ∈ K, ∀ b', σ ∉ B.causPart b') → ∀ g : ℝ → S, B.toSingular.IsFutureCausalCurve g → (∀ t ≥ 0, g (sgn b * t) ∈ K) →
    ∃ z ∈ K, Tendsto (fun t => g (sgn b * t)) atTop (𝓝 z)

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- The de Sitter part is open, when every singular point is in a hyperbolic region. -/
theorem isOpen_compl_causPart (hω : B.IsRayDir ω) (hsing : ∀ σ ∈ B.sing, ∃ b, σ ∈ B.toSingular.hypPart b) : IsOpen {σ | ∀ b, σ ∉ B.causPart b} := by
  refine isOpen_iff_mem_nhds.2 fun σ hσ => ?_
  have hs : σ ∉ B.sing := fun h => let ⟨b, hb⟩ := hsing σ h; hσ b (Or.inl hb)
  obtain ⟨a, ha, hσa⟩ := exists_atlas_of_notMem_sing hs
  have hc : ContinuousAt (fun τ => Causal.Flat.minkQ (a.lift τ)) σ :=
    Causal.Flat.continuous_minkQ.continuousAt.comp (a.continuousOn_lift.continuousAt (a.chart.open_source.mem_nhds hσa))
  filter_upwards [a.chart.open_source.mem_nhds hσa, hc.eventually (lt_mem_nhds (minkQ_lift_pos hω hσ ha hσa))] with τ h1 h2 b h3
  have h4 := (IsDir.causCone_iff hω (Or.inr ⟨a, ha, h1, rfl⟩) b).2 h3
  exact absurd ((isTrap_rel b).nonpos h4) (not_le.2 h2)

/-- **The reduction to the link.** The link is compact, its singular points are in the hyperbolic regions, and no causal curve is imprisoned in its de Sitter part. Then a
causal curve that comes to the vertex comes from the cone opposite to its direction: for `b = true`, from the closed past cone of the vertex. -/
theorem IsApproach.valIn [T2Space S] [CompactSpace S] (h : IsApproach B b Λ p s) (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω)
    (hsing : ∀ σ ∈ B.sing, ∃ b, σ ∈ B.toSingular.hypPart b) (himp : HasNoImprisonedCurve B b) : ∀ u ∈ Ico p s, B.ValIn ω (CausCone (!b)) (Λ u) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨u₀, hu₀, hn₀⟩ := hcon
  have h1 := h.sub hu₀
  have hds : ∀ u ∈ Ico u₀ s, ∀ b', (Λ u).dir ∉ B.causPart b' := fun u hu b' hb' => by
    have hu' : u ∈ Ico p s := ⟨hu₀.1.trans hu.1, hu.2⟩
    have hv : B.ValIn ω (CausCone b') (Λ u) := (valIn_iff hω b' _).2 (Or.inr (mem_suspCone_iff.2 ⟨h.pos u hu', hb'⟩))
    rcases Bool.eq_or_eq_not b' b with rfl | rfl
    · exact h.false_of_valIn hB hω hu' hv
    · exact hn₀ (h.trap_back hB hω hu₀ hu' hu.1 hv)
  -- the direction stays in a compact part of the de Sitter part
  have hloc : ∀ y ∈ {σ | ∀ b, σ ∉ B.causPart b}ᶜ, ∃ U ∈ 𝓝 y, ∀ᶠ u in 𝓝[<] s, (Λ u).dir ∉ U := fun y hy => by
    simp only [mem_compl_iff, mem_setOf_eq, not_forall, not_not] at hy
    obtain ⟨b', hb'⟩ := hy
    by_cases hyp : ∃ b'', y ∈ B.toSingular.hypPart b''
    · obtain ⟨b'', hb''⟩ := hyp
      refine ⟨_, (B.toSingular.isOpen_hypPart b'').mem_nhds hb'', ?_⟩
      filter_upwards [Ico_mem_nhdsLT hu₀.2] with u hu hc using hds u hu b'' (Or.inl hc)
    · push Not at hyp
      obtain ⟨a, ha, hya⟩ := exists_atlas_of_notMem_sing (B := B) (σ := y) fun hs => let ⟨c, hc⟩ := hsing y hs; hyp c hc
      have hd : B.IsDir ω y (a.lift y) := Or.inr ⟨a, ha, hya, rfl⟩
      have h2 := (hd.causCone_iff hω b').2 hb'
      refine h1.exists_nhds_photon hω hds ha hya (le_antisymm ((isTrap_rel b').nonpos h2) (not_lt.1 fun hlt => hyp b' ?_))
      exact (hd.hypCone_iff hω b').1 (hypCone_of_causCone h2 hlt)
  choose! U hU hUe using hloc
  have hFc : IsCompact ({σ | ∀ b, σ ∉ B.causPart b}ᶜ : Set S) := (isOpen_compl_causPart hω hsing).isClosed_compl.isCompact
  obtain ⟨t, htF, htc⟩ := hFc.elim_nhds_subcover (fun y => interior (U y)) fun y hy => interior_mem_nhds.2 (hU y hy)
  set K : Set S := (⋃ y ∈ t, interior (U y))ᶜ with hKdef
  have hKc : IsCompact K := (isOpen_biUnion fun y _ => isOpen_interior).isClosed_compl.isCompact
  have hKds : ∀ σ ∈ K, ∀ b', σ ∉ B.causPart b' := fun σ hσ => by
    by_contra hn; exact hσ (htc hn)
  have hev : ∀ᶠ u in 𝓝[<] s, (Λ u).dir ∈ K := by
    have : ∀ᶠ u in 𝓝[<] s, ∀ y ∈ t, (Λ u).dir ∉ U y := (Finset.eventually_all t).2 fun y hy => hUe y (htF y hy)
    filter_upwards [this] with u hu hc
    obtain ⟨y, hy, hyU⟩ := mem_iUnion₂.1 hc
    exact hu y hy (interior_subset hyU)
  have hfind : ∀ {P : ℝ → Prop} {q : ℝ}, q < s → (∀ᶠ u in 𝓝[<] s, P u) → ∃ q' ∈ Ico q s, ∀ u ∈ Ico q' s, P u := fun {P q} hq hP => by
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hP
    refine ⟨max q ((l + s) / 2), ⟨le_max_left _ _, max_lt hq (by linarith [show l < s from hl])⟩, fun u hu => hsub ⟨?_, hu.2⟩⟩
    have := (le_max_right _ _).trans hu.1
    linarith [show l < s from hl]
  obtain ⟨p₁, hp₁, hin⟩ := hfind hu₀.2 hev
  have h2 := h1.sub hp₁
  have hds2 : ∀ u ∈ Ico p₁ s, ∀ b', (Λ u).dir ∉ B.causPart b' := fun u hu => hds u ⟨hp₁.1.trans hu.1, hu.2⟩
  -- the time from `0` to `∞`
  have hd : 0 < s - p₁ := sub_pos.2 h2.lt
  let β : ℝ → ℝ := fun t => s - (s - p₁) / (1 + max t 0)
  have hm1 : ∀ t : ℝ, 1 ≤ 1 + max t 0 := fun t => by linarith [le_max_right t 0]
  have hβ : ∀ t, β t ∈ Ico p₁ s := fun t => by
    have k1 : 0 < (s - p₁) / (1 + max t 0) := div_pos hd (by linarith [hm1 t])
    have k2 : (s - p₁) / (1 + max t 0) ≤ s - p₁ := div_le_self hd.le (hm1 t)
    exact ⟨by simp only [β]; linarith, by simp only [β]; linarith⟩
  have hβm : Monotone β := fun x y hxy => by
    have := div_le_div_of_nonneg_left hd.le (by linarith [hm1 x]) (show 1 + max x 0 ≤ 1 + max y 0 by gcongr)
    simp only [β]; linarith
  have hβc : Continuous β := continuous_const.sub (continuous_const.div (by fun_prop) fun t => by linarith [hm1 t])
  have hdirc : Continuous fun t => (Λ (β t)).dir := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact ((h2.continuousOn_dir _ (hβ t)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hβc.continuousAt, Eventually.of_forall hβ⟩))
  have hg : B.toSingular.IsFutureCausalCurve fun t => (Λ (β (sgn b * t))).dir := by
    refine ⟨hdirc.comp (continuous_const.mul continuous_id), fun t => ?_⟩
    have hsg : (Λ (β (sgn b * t))).dir ∉ B.sing := fun hs => let ⟨c, hc⟩ := hsing _ hs; hds2 _ (hβ _) c (Or.inl hc)
    obtain ⟨a, ha, hta⟩ := exists_atlas_of_notMem_sing hsg
    obtain ⟨δ, hδ, hw⟩ := h2.read_chart (hβ (sgn b * t)) ha hta
    have hc : Continuous fun t => β (sgn b * t) := hβc.comp (continuous_const.mul continuous_id)
    obtain ⟨ε, hε, hεw⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := t)) δ hδ
    have hnear : ∀ x ∈ Ioo (t - ε) (t + ε), |β (sgn b * x) - β (sgn b * t)| < δ := fun x hx => by
      have := hεw (x := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
      rwa [Real.dist_eq] at this
    refine ⟨a.chart, ⟨a, ha, rfl⟩, ε, hε, fun x hx => ⟨(hw _ (hβ _) (hnear x hx)).1, fun y hy hxy => ?_⟩⟩
    have hbt : ∀ x ∈ Ioo (t - ε) (t + ε), ∀ y ∈ Ioo (t - ε) (t + ε), ∀ u ∈ Icc (β (sgn b * x)) (β (sgn b * y)), (Λ u).dir ∈ a.chart.source := fun x hx y hy u hu => by
      refine (hw u ⟨(hβ _).1.trans hu.1, hu.2.trans_lt (hβ _).2⟩ ?_).1
      have k1 := abs_lt.1 (hnear x hx)
      have k2 := abs_lt.1 (hnear y hy)
      rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
    cases b
    · exact h2.dsLe_chart hω hds2 ha (hβ _) (hβ _) (hβm (by simp only [sgn, cond_false]; linarith)) (hbt y hy x hx)
    · exact h2.dsLe_chart hω hds2 ha (hβ _) (hβ _) (hβm (by simp only [sgn, cond_true]; linarith)) (hbt x hx y hy)
  have hss : ∀ t, sgn b * (sgn b * t) = t := fun t => by rw [← mul_assoc, sgn_mul_self, one_mul]
  obtain ⟨z, hzK, hz⟩ := himp K hKc hKds _ hg fun t _ => by simp only [hss]; exact hin _ (hβ t)
  simp only [hss] at hz
  -- so the direction converges, and the curve comes to the vertex inside one chart
  obtain ⟨a, ha, hza⟩ := exists_atlas_of_notMem_sing (B := B) (σ := z) fun hs => let ⟨c, hc⟩ := hsing _ hs; hKds z hzK c (Or.inl hc)
  obtain ⟨Q, hQ, hQa, hQc⟩ := local_compact_nhds (a.chart.open_source.mem_nhds hza)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hz.eventually hQ)
  refine (h2.sub (hβ T)).false_of_chart hω (fun u hu => hds2 u ⟨(hβ T).1.trans hu.1, hu.2⟩) ha hQc hQa fun u hu => ?_
  have hsu : 0 < s - u := sub_pos.2 hu.2
  have hup : p₁ ≤ u := (hβ T).1.trans hu.1
  have e : β ((s - p₁) / (s - u) - 1) = u := by
    have k1 : 0 ≤ (s - p₁) / (s - u) - 1 := by rw [sub_nonneg, one_le_div hsu]; linarith
    simp only [β, max_eq_left k1, add_sub_cancel]
    rw [div_div_cancel₀ hd.ne']; ring
  rw [← e]
  refine hT _ ?_
  have k2 : s - u ≤ (s - p₁) / (1 + max T 0) := by have := hu.1; simp only [β] at this; linarith
  have k3 : 1 + max T 0 ≤ (s - p₁) / (s - u) := by
    rw [le_div_iff₀ hsu]; rw [le_div_iff₀ (by linarith [hm1 T])] at k2; linarith
  linarith [le_max_left T 0]

end Reduction

/-! ## 8. The link of an interaction of a spacetime with a Cauchy surface -/

section Main

local notation "𝕄" => Causal.Minkowski 2

open GX.LiftedSingularHSStructure

universe u
variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {S₀ : Set M} {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {φ : OpenPartialHomeomorph M (Susp S)}

/-- **Near an interaction the singular lines are particles**: the singular points close to it, and different from it, are on time-like lines. Nothing is asked far from the
interactions. -/
def HasParticlesNear (A : SingularKStructure (-1) M) (x : M) : Prop :=
  ∀ᶠ y in 𝓝[≠] x, y ∈ A.sing → ∃ (L : Type) (_ : TopologicalSpace L) (Γ : GammaLinkCircle L) (Δ : Γ.DevData),
    A.IsSingLinePointVia y Δ ∧ Causal.Flat.minkQ ((Γ.pt : HS 2) : Causal.Minkowski 2) < 0

theorem hasParticlesNear_of_lines (hM : IsSingularAdSSpacetime M A) (hP : HasParticleLines A) (x : M) : HasParticlesNear A x := by
  filter_upwards [hP.hasIsolatedInteractions hM x] with y ⟨O, hyO, hO⟩ hy
  refine hP y hy fun hi => ?_
  haveI : Nonempty O := ⟨⟨y, hyO⟩⟩
  exact hO.not_isInteraction ⟨y, hyO⟩ ((isInteraction_iff_of_embedding (A.isIsometricEmbedding_restrictOpens O) ⟨y, hyO⟩).2 hi)

/-- The singular points of the link of an interaction are in its hyperbolic regions, when the singular lines near it are particles. -/
theorem mem_hypPart_of_particles {x : M} (hP : HasParticlesNear A x) (hB : IsLiftedSingularHSSurface S B) (hφ : A.IsIso (B.kSuspStructure (-1)) φ) (hx : x ∈ φ.source)
    (hxO : φ x ∈ (Susp.O : Set (Susp S))) {σ : S} (hσ : σ ∈ B.sing) : ∃ b, σ ∈ B.toSingular.hypPart b := by
  obtain ⟨ω, hω⟩ := exists_isRayDir hB
  obtain ⟨N, hN, hNP⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hP
  have hN' : φ.symm ⁻¹' N ∈ 𝓝 (φ x) := (φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds (by rwa [φ.left_inv hx])
  obtain ⟨ε, hε, hball⟩ := (Susp.hasBasis_nhds_O hxO).mem_iff.1 (inter_mem (φ.open_target.mem_nhds (φ.map_source hx)) hN')
  have hr : 0 < ε / 2 := half_pos hε
  have hz2 := hball (show Susp.mk (σ, ε / 2) ∈ Susp.ball ε from half_lt_self hε)
  have hz : Susp.mk (σ, ε / 2) ∈ φ.target := hz2.1
  have hys := φ.map_target hz
  have hyz := φ.right_inv hz
  have hzs : Susp.mk (σ, ε / 2) ∈ (B.kSuspStructure (-1)).sing := B.mk_mem_kSuspSing (-1) hσ _
  have hyA : φ.symm (Susp.mk (σ, ε / 2)) ∈ A.sing := (hφ.1 _ hys).1 (by rw [hyz]; exact hzs)
  have hyi : φ.symm (Susp.mk (σ, ε / 2)) ≠ x := fun h => by
    rw [← h, hyz] at hxO
    exact hr.ne' (Susp.mk_mem_O.1 hxO)
  obtain ⟨L', tL', Γ, Δ', hvia, hneg⟩ := hNP ⟨hz2.2, hyi⟩ hyA
  obtain ⟨L, tL, C, Δ, ψ, h1, h2, h3⟩ := hω σ hσ
  have hvia' : A.IsSingLinePointVia (φ.symm (Susp.mk (σ, ε / 2))) Δ := hφ.isSingLinePointVia_of hys (by rw [hyz]; exact B.isSingLinePointVia_ray (-1) hσ h1 h2 hr)
  obtain ⟨c, hc⟩ := GammaLinkCircle.exists_linkType_eq_timelike hneg
  have hCneg : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 := by
    rcases hvia.linkType_eq_or_antipode hvia' with e | e
    · exact (GammaLinkCircle.coneAngle_eq_of_linkType (e.trans hc)).2
    · exact (GammaLinkCircle.coneAngle_eq_of_linkType (b := !c) (a := Γ.coneAngle) (by rw [e, hc]; rfl)).2
  have hωneg : Causal.Flat.minkQ (ω σ) < 0 := by
    haveI := C.nonempty
    have hne : ω σ ≠ 0 := IsDir.ne_zero (B := B) hω (Or.inl ⟨hσ, rfl⟩)
    rw [h3, GammaLinkCircle.poleDir] at hne ⊢
    rw [Causal.Flat.minkQ_smul]
    exact mul_neg_of_pos_of_neg (by have := left_ne_zero_of_smul hne; positivity) hCneg
  have hd : B.IsDir ω σ (ω σ) := Or.inl ⟨hσ, rfl⟩
  rcases minkQ_pos_or_isFutureCausal_or_neg (ω σ) with h | h | h
  · linarith
  · exact ⟨true, (hd.hypCone_iff hω true).1 (hypCone_of_causCone (b := true) h hωneg)⟩
  · exact ⟨false, (hd.hypCone_iff hω false).1 (hypCone_of_causCone (b := false) h hωneg)⟩

/-- **A Cauchy surface of `M` keeps the de Sitter part of the links of its interactions free of imprisoned causal curves**: at a small constant `Q`, such a curve would be
one of `M`. -/
theorem hasNoImprisonedCurve_of_cauchy [T2Space M] {x : M} (hP : HasParticlesNear A x) (hS : IsCauchySurfaceV A S₀) (hB : IsLiftedSingularHSSurface S B)
    (hφ : A.IsIso (B.kSuspStructure (-1)) φ) (hx : x ∈ φ.source) (hxO : φ x ∈ (Susp.O : Set (Susp S))) (b : Bool) : HasNoImprisonedCurve B b := by
  intro K hK hKds g hg hgK
  obtain ⟨ω, hω⟩ := exists_isRayDir hB
  obtain ⟨ε₀, hε₀, hball⟩ := (Susp.hasBasis_nhds_O hxO).mem_iff.1 (φ.open_target.mem_nhds (φ.map_source hx))
  have hsing : ∀ σ ∈ B.sing, ∃ b, σ ∈ B.toSingular.hypPart b := fun σ hσ => mem_hypPart_of_particles hP hB hφ hx hxO hσ
  have hchart : ∀ σ ∈ K, ∃ a ∈ B.atlas, σ ∈ a.chart.source := fun σ hσ => exists_atlas_of_notMem_sing fun hs => let ⟨c, hc⟩ := hsing _ hs; hKds σ hσ c (Or.inl hc)
  have hq : ∀ σ ∈ K, 0 < B.liftQ σ ∧ ContinuousAt B.liftQ σ := fun σ hσ => by
    obtain ⟨a, ha, h⟩ := hchart σ hσ
    exact ⟨by rw [B.liftQ_eq ha h]; exact minkQ_lift_pos hω (hKds σ hσ) ha h, B.continuousAt_liftQ ha h⟩
  have hinv : ContinuousOn (fun σ => (√(B.liftQ σ))⁻¹) K := fun σ hσ =>
    ((Real.continuous_sqrt.continuousAt.comp (hq σ hσ).2).inv₀ (Real.sqrt_pos.2 (hq σ hσ).1).ne').continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hinv
  set ε : ℝ := (ε₀ : ℝ) / (2 * (|C| + 1)) with hε
  have hC1 : 0 < |C| + 1 := by positivity
  have hεp : 0 < ε := div_pos (NNReal.coe_pos.2 hε₀) (by positivity)
  have htar : ∀ σ ∈ K, B.fEps ε σ ∈ φ.target := fun σ hσ => hball (by
    show (B.fEps ε σ).r < ε₀
    rw [fEps, Susp.r_mk]
    have h1 : 0 ≤ ε / √(B.liftQ σ) := div_nonneg hεp.le (Real.sqrt_nonneg _)
    have h2 := hC σ hσ
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))] at h2
    show Real.toNNReal _ < ε₀
    rw [Real.toNNReal_lt_iff_lt_coe h1, div_eq_mul_inv]
    calc ε * (√(B.liftQ σ))⁻¹ ≤ ε * (|C| + 1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) hεp.le
      _ = ε₀ / 2 := by rw [hε]; field_simp
      _ < ε₀ := by have := NNReal.coe_pos.2 hε₀; linarith)
  have hpos : ∀ σ ∈ K, 0 < (B.fEps ε σ).r := fun σ hσ => Real.toNNReal_pos.2 (div_pos hεp (Real.sqrt_pos.2 (hq σ hσ).1))
  have hfc : ContinuousOn (B.fEps ε) K := by
    unfold fEps
    exact Susp.continuous_mk.comp_continuousOn (continuousOn_id.prodMk (continuous_real_toNNReal.comp_continuousOn (by simpa only [div_eq_mul_inv] using hinv.const_mul ε)))
  have hKM : IsCompact (φ.symm '' (B.fEps ε '' K)) := (hK.image_of_continuousOn hfc).image_of_continuousOn (φ.continuousOn_symm.mono (by rintro _ ⟨σ, hσ, rfl⟩; exact htar σ hσ))
  have hni : ∀ σ ∈ K, φ.symm (B.fEps ε σ) ∉ A.sing := fun σ hσ h => by
    have h1 := (hφ.1 _ (φ.map_target (htar σ hσ))).2 h
    rw [φ.right_inv (htar σ hσ)] at h1
    obtain ⟨c, hc⟩ := hsing _ ((mem_kSuspSing_iff_dir (hpos σ hσ)).1 h1)
    rw [show (B.fEps ε σ).dir = σ from Susp.dir_mk_of_pos (hpos σ hσ)] at hc
    exact hKds σ hσ c (Or.inl hc)
  -- the regular part of `M`
  let G : Opens M := ⟨A.singᶜ, A.isOpen_compl_sing⟩
  have hG : (A.restrictOpens G).IsParticleStructure := fun y hy => absurd hy y.2
  -- the curves of `M`
  have hcurve : ∀ (k l : ℝ), 0 ≤ k → (∀ r ∈ Icc (0 : ℝ) 1, g (k * r + l) ∈ K) → A.IsCurveV (KLe (-1)) fun r => φ.symm (B.fEps ε (g (k * r + l))) := fun k l hk hin => by
    have hg' : B.toSingular.IsFutureCausalCurve fun r => g (k * r + l) := by
      have hcm : Continuous fun r : ℝ => k * r + l := by fun_prop
      refine ⟨hg.1.comp hcm, fun r => ?_⟩
      obtain ⟨e, he, δ, hδ, hw⟩ := hg.2 (k * r + l)
      obtain ⟨δ', hδ', hw'⟩ := Metric.continuousAt_iff.1 (hcm.continuousAt (x := r)) δ hδ
      have hn : ∀ x ∈ Ioo (r - δ') (r + δ'), k * x + l ∈ Ioo (k * r + l - δ) (k * r + l + δ) := fun x hx => by
        have := hw' (x := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
        rw [Real.dist_eq, abs_lt] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      exact ⟨e, he, δ', hδ', fun x hx => ⟨(hw _ (hn x hx)).1, fun y hy hxy => (hw _ (hn x hx)).2 _ (hn y hy) (by nlinarith)⟩⟩
    have hB' : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) fun r => B.fEps ε (g (k * r + l)) := by
      refine ⟨?_, fun r _ _ => regClause_fEps (-1) hg' hεp r, fun r _ hr => absurd hr.1 (fEps_notMem_sing (-1) hg' hεp r)⟩
      exact hfc.comp hg'.1.continuousOn hin
    exact (isCurveV_iff_of_not_interaction fun r hr hi => hni _ (hin r hr) hi.1).2 (hφ.symm.isCurve (isKInvariant_kle _) hB' fun r hr => htar _ (hin r hr))
  obtain ⟨w, hw, hlim⟩ := exists_limit_of_cauchy (G := G) hG hS b hKM (by rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩; exact hni σ hσ) (c := fun t => φ.symm (B.fEps ε (g (sgn b * t))))
    ⟨⟨0, self_mem_Ici⟩, ordConnected_Ici, fun x hx y hy hxy => by
      have hin : ∀ r ∈ Icc (0 : ℝ) 1, g (sgn b * (x + (y - x) * r)) ∈ K := fun r hr => hgK _ (by have : (0 : ℝ) ≤ x := hx; show 0 ≤ _; nlinarith [hr.1])
      cases b
      · have := hcurve (y - x) (-y) (by linarith) fun r hr => by
          have := hin (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
          rw [show sgn false * (x + (y - x) * (1 - r)) = (y - x) * r + -y by simp only [sgn, cond_false]; ring] at this
          exact this
        show A.IsCurveV (KLe (-1)) fun t => φ.symm (B.fEps ε (g (sgn false * (x + (y - x) * (1 - t)))))
        have e : ∀ t, sgn false * (x + (y - x) * (1 - t)) = (y - x) * t + -y := fun t => by simp only [sgn, cond_false]; ring
        simp only [e]; exact this
      · have := hcurve (y - x) x (by linarith) fun r hr => by
          have := hin r hr
          rw [show sgn true * (x + (y - x) * r) = (y - x) * r + x by simp only [sgn, cond_true]; ring] at this
          exact this
        show A.IsCurveV (KLe (-1)) fun t => φ.symm (B.fEps ε (g (sgn true * (x + (y - x) * t))))
        have e : ∀ t, sgn true * (x + (y - x) * t) = (y - x) * t + x := fun t => by simp only [sgn, cond_true]; ring
        simp only [e]; exact this⟩
    fun t ht => ⟨_, ⟨_, hgK t ht, rfl⟩, rfl⟩
  obtain ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩ := hw
  refine ⟨σ, hσ, ?_⟩
  have h1 := (φ.continuousAt (φ.map_target (htar σ hσ))).tendsto.comp hlim
  rw [φ.right_inv (htar σ hσ)] at h1
  have h2 := (Susp.continuousAt_dir (hpos σ hσ)).tendsto.comp h1
  rw [show (B.fEps ε σ).dir = σ from Susp.dir_mk_of_pos (hpos σ hσ)] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  show (φ (φ.symm (B.fEps ε (g (sgn b * t))))).dir = _
  rw [φ.right_inv (htar _ (hgK t ht))]
  exact Susp.dir_mk_of_pos (hpos _ (hgK t ht))

/-- **A singular AdS spacetime with a Cauchy surface has the clause of record at its interactions**, the singular lines near them being particles: every causal curve that is
only continuous at an interaction comes to it from its closed past light cone and leaves it in its closed future light cone. -/
theorem hasClause_of_near (hM : IsSingularAdSSpacetime M A) (hP : ∀ x, A.IsInteraction x → HasParticlesNear A x) (hS : IsCauchySurfaceV A S₀) : HasClause A := by
  haveI : T2Space M := hM.1.t2Space
  intro γ hγ
  refine ⟨hγ, fun s hs hi => ?_⟩
  obtain ⟨S, _, B, hB, φ, hxφ, hφ⟩ := hM.2 _ hi.1
  have hxO := hi.map_mem_O hB hφ hxφ
  haveI : T2Space S := hB.1.t2Space
  haveI : CompactSpace S := by
    obtain ⟨e, he⟩ := hM.1.exists_chart (γ s)
    obtain ⟨Q₀, hQ₀, hQs₀, hQc₀⟩ := local_compact_nhds (e.image_mem_nhds he (inter_mem (φ.open_source.mem_nhds hxφ) (e.open_source.mem_nhds he)))
    have hQt : Q₀ ⊆ e.target := hQs₀.trans (by rintro _ ⟨y, hy, rfl⟩; exact e.map_source hy.2)
    set Q : Set M := e.symm '' Q₀ with hQdef
    have hQs : Q ⊆ φ.source := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hQs₀ hy
      rw [e.left_inv hz.2]; exact hz.1
    have hQc : IsCompact Q := hQc₀.image_of_continuousOn (e.continuousOn_symm.mono hQt)
    have hQ : Q ∈ 𝓝 (γ s) := by
      have := e.symm.image_mem_nhds (e.map_source he) hQ₀
      rwa [e.left_inv he] at this
    exact compactSpace_of_vertex hxO (hQc.image_of_continuousOn (φ.continuousOn.mono hQs)) (φ.image_mem_nhds hxφ hQ)
  obtain ⟨ω, hω⟩ := exists_isRayDir hB
  have hsing : ∀ σ ∈ B.sing, ∃ b, σ ∈ B.toSingular.hypPart b := fun σ hσ => mem_hypPart_of_particles (hP _ hi) hB hφ hxφ hxO hσ
  have himp := hasNoImprisonedCurve_of_cauchy (hP _ hi) hS hB hφ hxφ hxO
  obtain ⟨ε, hε, hsrc⟩ := exists_parWin_of_eventually hγ.1 hs (φ.open_source.mem_nhds hxφ)
  have hrc : ContinuousOn (fun t => ((φ (γ t)).r : ℝ)) (parWin s ε) := fun t ht =>
    (NNReal.continuous_coe.comp Susp.continuous_r).continuousAt.comp_continuousWithinAt ((φ.continuousAt (hsrc t ht)).comp_continuousWithinAt ((hγ.1 t ht.2).mono fun u hu => hu.2))
  have hcv : ∀ x ∈ parWin s ε, ∀ y ∈ parWin s ε, x < y → (B.kSuspStructure (-1)).IsCurve (KLe (-1)) fun r => φ (γ (x + (y - x) * r)) := fun x hx y hy hxy =>
    hφ.isCurve (isKInvariant_kle _) (hγ.comp_affine hx.2.1 hxy hy.2.2) fun r hr => hsrc _
      ⟨⟨by nlinarith [hx.1.1, hr.1], by nlinarith [hy.1.2, hr.2]⟩, by nlinarith [hx.2.1, hr.1], by nlinarith [hy.2.2, hr.2]⟩
  have hsub : ∀ {x y : ℝ}, x ∈ parWin s ε → y ∈ parWin s ε → Icc x y ⊆ parWin s ε := fun hx hy t ht =>
    ⟨⟨hx.1.1.trans_le ht.1, ht.2.trans_lt hy.1.2⟩, hx.2.1.trans ht.1, ht.2.trans hy.2.2⟩
  have hzc : ∀ {x y : ℝ}, x ∈ parWin s ε → y ∈ parWin s ε → IsCompact (Icc x y ∩ (fun t => ((φ (γ t)).r : ℝ)) ⁻¹' {0}) := fun hx hy =>
    isCompact_Icc.of_isClosed_subset ((hrc.mono (hsub hx hy)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hO : ∀ z : Susp S, z ∈ (Susp.O : Set (Susp S)) ↔ (z.r : ℝ) = 0 := fun z => NNReal.coe_eq_zero.symm
  -- after a passage at the vertex
  have hafter : ∀ x ∈ parWin s ε, ∀ y ∈ parWin s ε, x < y → φ (γ x) ∈ (Susp.O : Set (Susp S)) → φ (γ y) ∉ (Susp.O : Set (Susp S)) → B.ValIn ω (CausCone true) (φ (γ y)) := by
    intro x hx y hy hxy h0 h1
    obtain ⟨m, ⟨hm, hm0⟩, hmax⟩ := (hzc hx hy).exists_isGreatest ⟨x, ⟨le_rfl, hxy.le⟩, (hO _).1 h0⟩
    have hmy : m < y := lt_of_le_of_ne hm.2 fun e => h1 ((hO _).2 (e ▸ hm0))
    have hap : IsApproach B false (fun t => φ (γ (-t))) (-y) (-m) := by
      have hin : ∀ t ∈ Ico (-y) (-m), -t ∈ Ioc m y := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨by linarith, ⟨⟨-y, le_rfl, by linarith⟩, ordConnected_Ico, fun u hu v hv huv => ?_⟩, fun u hu => ?_, ?_⟩
      · have k1 := hin u hu
        have k2 := hin v hv
        have := hcv (-v) (hsub hx hy ⟨hm.1.trans k2.1.le, k2.2⟩) (-u) (hsub hx hy ⟨hm.1.trans k1.1.le, k1.2⟩) (by linarith)
        show (B.kSuspStructure (-1)).IsCurve (KLe (-1)) fun t => φ (γ (-(u + (v - u) * (1 - t))))
        convert this using 4
        ring
      · have k1 := hin u hu
        exact pos_iff_ne_zero.2 fun e => not_le.2 k1.1 (hmax ⟨⟨hm.1.trans k1.1.le, k1.2⟩, (hO _).1 e⟩)
      · have hmw := hsub hx hy hm
        have h2 : Tendsto (fun t => ((φ (γ t)).r : ℝ)) (𝓝[>] m) (𝓝 0) := by
          have := (hrc m hmw).tendsto
          rw [show ((φ (γ m)).r : ℝ) = 0 from hm0] at this
          refine this.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
          filter_upwards [Ioc_mem_nhdsGT hmy] with t ht using hsub hx hy ⟨hm.1.trans ht.1.le, ht.2⟩
        have h3 : Tendsto (fun t : ℝ => -t) (𝓝[<] (-m)) (𝓝[>] m) := tendsto_nhdsWithin_iff.2
          ⟨by have := (continuous_neg (G := ℝ)).tendsto (-m); rw [neg_neg] at this; exact this.mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with t ht; have : t < -m := ht; show m < -t; linarith⟩
        exact h2.comp h3
    have := hap.valIn hB hω hsing (himp false) (-y) ⟨le_rfl, by linarith⟩
    simpa using this
  -- before a passage at the vertex
  have hbefore : ∀ x ∈ parWin s ε, ∀ y ∈ parWin s ε, x < y → φ (γ x) ∉ (Susp.O : Set (Susp S)) → φ (γ y) ∈ (Susp.O : Set (Susp S)) → B.ValIn ω (CausCone false) (φ (γ x)) := by
    intro x hx y hy hxy h1 h0
    obtain ⟨m, ⟨hm, hm0⟩, hmin⟩ := (hzc hx hy).exists_isLeast ⟨y, ⟨hxy.le, le_rfl⟩, (hO _).1 h0⟩
    have hxm : x < m := lt_of_le_of_ne hm.1 fun e => h1 ((hO _).2 (e ▸ hm0))
    have hap : IsApproach B true (fun t => φ (γ t)) x m := by
      refine ⟨hxm, ⟨⟨x, le_rfl, hxm⟩, ordConnected_Ico, fun u hu v hv huv => hcv u (hsub hx hy ⟨hu.1, hu.2.le.trans hm.2⟩) v (hsub hx hy ⟨hv.1, hv.2.le.trans hm.2⟩) huv⟩, fun u hu => ?_, ?_⟩
      · exact pos_iff_ne_zero.2 fun e => not_le.2 hu.2 (hmin ⟨⟨hu.1, hu.2.le.trans hm.2⟩, (hO _).1 e⟩)
      · have := (hrc m (hsub hx hy hm)).tendsto
        rw [show ((φ (γ m)).r : ℝ) = 0 from hm0] at this
        refine this.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
        filter_upwards [Ico_mem_nhdsLT hxm] with t ht using hsub hx hy ⟨ht.1, ht.2.le.trans hm.2⟩
    exact hap.valIn hB hω hsing (himp true) x ⟨le_rfl, hxm⟩
  -- the clause
  refine ⟨S, _, B, φ, hφ, hxO, ε, hε, hsrc, fun s₁ h₁ s₂ h₂ h12 hone q₁ q₂ hq₁ hq₂ => ?_⟩
  have hval : ∀ (b : Bool) (z : Susp S) (q : KAmb 2), z ∉ (Susp.O : Set (Susp S)) → B.IsVDevVal (-1) z q → B.ValIn ω (CausCone b) z → baseRel (KLe (-1)) b q := by
    rintro b z q hz (⟨-, a, ha, hza, rfl⟩ | ⟨h, -⟩) hv
    · obtain ⟨k1, k2⟩ := mem_kConeChart_source_iff.1 hza
      have hm := kStraight_mem_kE (-1) (a.radial z)
      exact (mem_closedCone_iff hm.1 hm.2).1 ((kStraight_mem_closedCone_iff b _).2 (hv _ (isRad_radial ha k1 k2)))
    · exact absurd h hz
  have hbase : ∀ (z : Susp S) (q : KAmb 2), z ∈ (Susp.O : Set (Susp S)) → B.IsVDevVal (-1) z q → q = kBase 2 := by
    rintro z q hz (⟨hn, -⟩ | ⟨-, h⟩)
    · exact absurd (Or.inl hz) hn
    · exact h
  by_cases k1 : φ (γ s₁) ∈ (Susp.O : Set (Susp S)) <;> by_cases k2 : φ (γ s₂) ∈ (Susp.O : Set (Susp S))
  · rw [hbase _ _ k1 hq₁, hbase _ _ k2 hq₂]; exact kle_refl (kBase_mem _)
  · rw [hbase _ _ k1 hq₁]
    simpa [baseRel] using hval true _ _ k2 hq₂ (hafter s₁ h₁ s₂ h₂ h12 k1 k2)
  · rw [hbase _ _ k2 hq₂]
    simpa [baseRel] using hval false _ _ k1 hq₁ (hbefore s₁ h₁ s₂ h₂ h12 k1 k2)
  · exact absurd hone (not_or.2 ⟨k1, k2⟩)

/-- **`HasClause` from a Cauchy surface** (DEC-269 (c)): `M` is a singular AdS spacetime whose singular points that are not interactions are on particles, l.2276–2277. -/
theorem hasClause_of_cauchy (hM : IsSingularAdSSpacetime M A) (hP : HasParticleLines A) (hS : IsCauchySurfaceV A S₀) : HasClause A :=
  hasClause_of_near hM (fun x _ => hasParticlesNear_of_lines hM hP x) hS

/-- The two notions of causal curve, with and without the clause at the interactions, agree in such a spacetime, and so do the two notions of Cauchy surface. -/
theorem isCurveV_iff_of_cauchy (hM : IsSingularAdSSpacetime M A) (hP : HasParticleLines A) (hS : IsCauchySurfaceV A S₀) {γ : ℝ → M} :
    A.IsCurveV (KLe (-1)) γ ↔ A.IsCurve (KLe (-1)) γ := ⟨IsCurveV.isCurve, hasClause_of_cauchy hM hP hS γ⟩

/-- **The link is causal.** Where no causal curve is imprisoned, `Σ` has no closed causal curve off its singular points. -/
theorem HasNoImprisonedCurve.no_closed_curve (h : HasNoImprisonedCurve B true) (hB : IsLiftedSingularHSSurface S B) : ¬ B.toSingular.HasCCC := by
  rintro ⟨g, hg, hper, t₁, t₂, hne⟩
  obtain ⟨ω, hω⟩ := exists_isRayDir hB
  have hcov : ∀ t, g t ∈ g '' Icc 0 1 := fun t => by
    obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ one_pos t
    exact ⟨y, Ico_subset_Icc_self hy, e.symm⟩
  obtain ⟨z, -, hz⟩ := h (g '' Icc 0 1) (isCompact_Icc.image hg.1) (by
    rintro _ ⟨t, -, rfl⟩ b' hb'
    obtain ⟨a, ha, hta, -⟩ := exists_lifted_at hg t
    have h1 := liftQ_comp_pos hg t
    rw [B.liftQ_eq ha hta] at h1
    exact absurd ((isTrap_rel b').nonpos ((IsDir.causCone_iff hω (Or.inr ⟨a, ha, hta, rfl⟩) b').2 hb')) (not_le.2 h1)) g hg fun t _ => hcov _
  simp only [sgn, cond_true, one_mul] at hz
  haveI := hB.1.t2Space
  have hc : ∀ t, g t = z := fun t => by
    have h1 : Tendsto (fun n : ℕ => t + n) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    refine tendsto_nhds_unique ?_ (hz.comp h1)
    refine tendsto_const_nhds.congr fun n => ?_
    have := hper.nat_mul n t
    simpa using this.symm
  exact hne ((hc t₁).trans (hc t₂).symm)

/-- **The link of an interaction of a spacetime with a Cauchy surface is causal**, the singular lines near the interaction being particles. -/
theorem no_closed_curve_of_cauchy [T2Space M] {x : M} (hP : HasParticlesNear A x) (hS : IsCauchySurfaceV A S₀) (hB : IsLiftedSingularHSSurface S B)
    (hφ : A.IsIso (B.kSuspStructure (-1)) φ) (hx : x ∈ φ.source) (hxO : φ x ∈ (Susp.O : Set (Susp S))) : ¬ B.toSingular.HasCCC :=
  (hasNoImprisonedCurve_of_cauchy hP hS hB hφ hx hxO true).no_closed_curve hB

/-! ## 9. The maximal extension, without the hypothesis on the curves -/

variable {S₁ S₂ : Set M}

/-- **The greatest extension with no new interaction** (l.2773–2779): `GX.InteractionMaximal.exists_greatest` without `HasClause`. -/
theorem exists_greatest_of_cauchy [Nonempty M] [SecondCountableTopology M] (hM : IsSingularAdSSpacetime M A) (hP : HasParticleLines A)
    (hS₁ : IsCauchySurfaceV A S₁) (hS₂ : IsCauchySurfaceV A S₂) (h₁ : ∀ x, A.IsInteraction x → x ∉ reached false A S₁)
    (h₂ : ∀ x, A.IsInteraction x → x ∉ reached true A S₂) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (𝒳 : SingularKStructure (-1) X) (i : M → X), IsExtensionNoNew A S₁ 𝒳 i ∧ IsExtensionNoNew A S₂ 𝒳 i ∧
      ∀ (Y : Type u) (_ : TopologicalSpace Y) (𝒴 : SingularKStructure (-1) Y) (g : M → Y) (S : Set M), IsCauchySurfaceV A S → IsExtensionNoNew A S 𝒴 g →
        ∃ φ : Y → X, IsExtensionNoNew 𝒴 (g '' S) 𝒳 φ ∧ φ ∘ g = i ∧ ∀ φ' : Y → X, 𝒴.IsIsometricEmbedding 𝒳 φ' → φ' ∘ g = i → φ' = φ :=
  exists_greatest hM hP (hasClause_of_cauchy hM hP hS₁) hS₁ hS₂ h₁ h₂

/-- **The second paragraph of the remark** (l.2773–2779), `GX.InteractionMaximal.exists_unique_maximal` without `HasClause`: let `M` be a singular AdS spacetime, second
countable and not empty, whose singular points that are not interactions are on particles, with a Cauchy surface `S₁` before all the interactions and one `S₂` after all of them.
For any Cauchy surface `S` of `M` there is an extension with no new interaction that is maximal; it is the greatest one, and every other maximal one is isometric to it by one
isometry that is the identity on `M`. -/
theorem exists_unique_maximal_of_cauchy [Nonempty M] [SecondCountableTopology M] (hM : IsSingularAdSSpacetime M A) (hP : HasParticleLines A)
    (hS₁ : IsCauchySurfaceV A S₁) (hS₂ : IsCauchySurfaceV A S₂) (h₁ : ∀ x, A.IsInteraction x → x ∉ reached false A S₁)
    (h₂ : ∀ x, A.IsInteraction x → x ∉ reached true A S₂) {S : Set M} (hS : IsCauchySurfaceV A S) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (𝒳 : SingularKStructure (-1) X) (i : M → X), IsExtensionNoNew A S 𝒳 i ∧ IsMaximalNoNew 𝒳 (i '' S) ∧
      (∀ (Y : Type u) (_ : TopologicalSpace Y) (𝒴 : SingularKStructure (-1) Y) (g : M → Y), IsExtensionNoNew A S 𝒴 g →
        ∃ φ : Y → X, IsExtensionNoNew 𝒴 (g '' S) 𝒳 φ ∧ φ ∘ g = i ∧ ∀ φ' : Y → X, 𝒴.IsIsometricEmbedding 𝒳 φ' → φ' ∘ g = i → φ' = φ) ∧
      ∀ (X' : Type u) (_ : TopologicalSpace X') (𝒳' : SingularKStructure (-1) X') (i' : M → X'), IsExtensionNoNew A S 𝒳' i' → IsMaximalNoNew 𝒳' (i' '' S) →
        ∃ ψ : X' ≃ₜ X, 𝒳'.IsIso 𝒳 ψ.toOpenPartialHomeomorph ∧ ψ ∘ i' = i ∧ ψ '' (i' '' S) = i '' S ∧
          ∀ ψ' : X' ≃ₜ X, 𝒳'.IsIso 𝒳 ψ'.toOpenPartialHomeomorph → ψ' ∘ i' = i → ψ' = ψ :=
  exists_unique_maximal hM hP (hasClause_of_cauchy hM hP hS) hS₁ hS₂ h₁ h₂ hS

/-- **Two maximal extensions, each for its own interactions**: `GX.InteractionMaximal.exists_two_maximal` without `HasClause`. -/
theorem exists_two_maximal_of_cauchy [Nonempty M] [SecondCountableTopology M] (hM : IsSingularAdSSpacetime M A) (hP : HasParticleLines A)
    (hS₁ : IsCauchySurfaceV A S₁) (hS₂ : IsCauchySurfaceV A S₂) (h₁ : ∀ x, A.IsInteraction x → x ∉ reached false A S₁)
    (h₂ : ∀ x, A.IsInteraction x → x ∉ reached true A S₂) {p₀ : M} (hp₀ : A.IsInteraction p₀) :
    ∃ U : Opens M, S₂ ⊆ U ∧ (A.restrictOpens U).IsParticleStructure ∧ IsCauchySurfaceV (A.restrictOpens U) (Subtype.val ⁻¹' S₂) ∧
      ∃ (N X : Type u) (_ : TopologicalSpace N) (_ : TopologicalSpace X) (𝒩 : SingularKStructure (-1) N) (𝒳 : SingularKStructure (-1) X) (f : U → N) (i : U → X),
        (IsSingularAdSSpacetime N 𝒩 ∧ 𝒩.IsParticleStructure ∧ (A.restrictOpens U).IsIsometricEmbedding 𝒩 f ∧ IsCauchySurfaceV 𝒩 (f '' (Subtype.val ⁻¹' S₂)) ∧
          IsMaximalNoNew 𝒩 (f '' (Subtype.val ⁻¹' S₂))) ∧
        (IsSingularAdSSpacetime X 𝒳 ∧ HasParticleLines 𝒳 ∧ (A.restrictOpens U).IsIsometricEmbedding 𝒳 i ∧ IsCauchySurfaceV 𝒳 (i '' (Subtype.val ⁻¹' S₂)) ∧
          IsMaximalNoNew 𝒳 (i '' (Subtype.val ⁻¹' S₂)) ∧ ∃ x, 𝒳.IsInteraction x) ∧
        ¬ ∃ φ : X ≃ₜ N, 𝒳.IsIso 𝒩 φ.toOpenPartialHomeomorph :=
  exists_two_maximal hM hP (hasClause_of_cauchy hM hP hS₁) hS₁ hS₂ h₁ h₂ hp₀

/-- **Instance**: for every triangle `T` with vertices in `ℍ²₊`, `ℍ²₋`, `ℍ²₋`, a spacetime with one interaction that has the hypotheses of `hasClause_of_cauchy` and of
`exists_unique_maximal_of_cauchy` at once (`GX.InteractionMaximal.instance_maximal`), and the clause by `hasClause_of_cauchy`. -/
theorem instance_clause (T : GX.HSTri.HSTriangle) : ∃ (M : Type) (_ : TopologicalSpace M) (_ : Nonempty M) (_ : SecondCountableTopology M) (A : SingularKStructure (-1) M) (p₀ : M)
    (S₁ S₂ : Set M), IsSingularAdSSpacetime M A ∧ A.IsInteraction p₀ ∧ HasParticleLines A ∧ IsCauchySurfaceV A S₁ ∧ IsCauchySurfaceV A S₂ ∧
      (∀ x, A.IsInteraction x → x ∉ reached false A S₁) ∧ (∀ x, A.IsInteraction x → x ∉ reached true A S₂) ∧ HasClause A := by
  obtain ⟨M, t, n, c, A, p₀, S₁, S₂, h1, h2, -, h3, h4, h5, h6, h7, -⟩ := instance_maximal T
  exact ⟨M, t, n, c, A, p₀, S₁, S₂, h1.spacetime, (h5 p₀).2 rfl, h2, h3, h4, h6, h7, hasClause_of_cauchy h1.spacetime h2 h3⟩

end Main
end GX.InteractionClauseCauchy
