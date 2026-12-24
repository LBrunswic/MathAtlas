import GX.Lorentz.CauchyReach
import GX.Lorentz.ParticleGeroch
import GX.Lorentz.CountableCofinality
import GX.Lorentz.HypTriangleDoubleCone

/-!
# BBS § 6.5: the maximal extension of a globally hyperbolic singular AdS spacetime with massive particles is unique up to isometry

* **`bbsprop:extension2`** — `colI_v1.tex:2686` — `maximal_extension_unique_of_isCompact`;
  with « smooth » read `C^∞`, `maximal_extension_unique_smooth`.

In the readings of record DEC-273 (b) (Cauchy embedding, « maximal » and its class), DEC-269 (a) (Cauchy surface),
DEC-257 (d) (« smooth »); what DEC-283 and DEC-286 ask for the mark is proved.

Target `T-bbs-s6-cauchy-reach` (`roadmap/roadmap.toml`, paper `bbs`; route `papers/bbs/NOTES-3+1.md` N70 § 1),
points (4) and (5); points (1) to (3) are `GX.Lorentz.CauchyReach`. `l.` is a line of
`papers/bbs/legacy/labeled/colI_v1.tex`.
**0 `sorry`**, standard axioms only.

> The maximal extension of $(M, S)$ is unique up to isometry. (l.2687)

The words. « In all this section `M` denotes a singular AdS manifold admitting as singularities only massive
particules and no interaction » (l.2276–2277). « `M` is globally hyperbolic, admitting a compact Cauchy surface
`S` » (l.2578). « An isometric embedding `i : (M, S) → (M', S')` is a Cauchy embedding if `S' = i(S)` is a Cauchy
surface of `M'` » (l.2582–2583). « `(M, S)` is maximal if every Cauchy embedding `i : M → M'` into a singular AdS
spacetime is onto, i.e. an isometric homeomorphism » (l.2651). A maximal extension is « a Cauchy embedding into a
maximal globally hyperbolic singular AdS spacetime without interaction » (l.2655–2656).

## Main declarations

* **`GX.SingularChartStructure.maximal_extension_unique_of_isCompact`**: the proposition, `S` compact.
  **`maximal_extension_unique`**: `S` second countable, compact or not. `exists_maximal_extension_unique`: there is a
  maximal extension, and the others are isometric to it.
* `maximal_extension_unique_massive`: the same with « massive » read as « cone angle `< 2π` ». The two readings of
  « maximal » agree for a massive spacetime (`isMaximalCauchy_iff_isMaximalFor_massive`), because an extension of a
  massive spacetime is massive (`IsMassiveParticleStructure.of_isCauchyEmbeddingFor`).
* **`maximal_extension_unique_smooth`**: the same, `S` compact, with every Cauchy surface `C^∞` off the lines.
* `isMaximalCauchy_iff_isMaximalFor_causal`: the printed « maximal » is that of the class of DEC-279 (second
  countable targets with a causal Causality). `exists_isIso_of_isMax_causalExtensionTargets`: uniqueness there.
* **`GX.CauchyReach.globallyHyperbolic`**, point (4): one Cauchy surface, smooth or not, gives compact diamonds, and
  closed `J^±(p)` (`isClosed_Jplus_Jminus`). For an ultrafilter `f` on `J⁺(p) ∩ J⁻(q)` take the closed set of the `y`
  with `J⁻(V) ∈ f` for every neighbourhood `V` of `y`; at a point of it with no other just below, `f` converges
  (`step_back`). Strong causality is not used; it follows.
* `IsParticleStructure.isGloballyHyperbolicFor_iff`: « admits a Cauchy surface » (l.2465) is « causal with compact
  diamonds ». `noCorrCausal_cauchyExtensionTargets`: the causal inputs of `GX.Lorentz.NoCorresponding`, for the
  members with a Cauchy surface (DEC-286).
* Instances: `maximal_extension_instance` (`S` compact, three massive particles, every hypothesis at once),
  `maximal_extension_slab_instance` (the same, with an `M` strictly smaller than each of its maximal extensions),
  `maximal_extension_static_instance` (an `M` that is not maximal, two extensions found separately),
  `adsCover_isEmpty_cauchySurface` (`ũAdS₃` has no Cauchy surface).

## Hypothesis checklist

| the paper | here |
|---|---|
| `M` a singular AdS spacetime, only massive particles, no interaction (l.2276–2277) | ⚠ weakened: not asked, it follows from the embedding in `N₁`; any cone angle |
| `S` a compact Cauchy surface (l.2578) | ✓, or ⚠ weakened to second countable; of record, DEC-269 (a); `C^∞` in `maximal_extension_unique_smooth` |
| the extensions, « singular AdS … without interaction » (l.2655) | ✓ `IsSingularAdSSpacetime`, `IsParticleStructure`: Hausdorff 3-manifolds, any cone angle, or `< 2π` in the second form; second countable and causal are not asked, they follow |
| « globally hyperbolic » | ✓ `i(S)` is a Cauchy surface |
| « maximal » (l.2651) | ✓ `IsMaximalCauchy`, DEC-273 (b): against the same class; see (a), (b) |
| « unique up to isometry » | ✓ stronger: `φ : N₁ ≃ₜ N₂` an isomorphism of the structures, `φ ∘ i₁ = i₂`, `φ(i₁ S) = i₂ S` |

## SCOPE (disclosed)

* **(a) No interaction, no connectedness.** « Maximal » is against spacetimes without interaction, as the standing
  hypothesis of § 6 has it. If interactions are allowed only in the spacetimes against which `N₁`, `N₂` are maximal
  (l.2651 read alone), « maximal » asks more and the uniqueness holds a fortiori (`IsMaximalFor.mono`). If they are
  allowed in `N₁`, `N₂`, the paper denies the uniqueness (l.2767–2768), and nothing is said here. No connectedness is
  asked; for a connected `M`, « maximal » against connected spacetimes only is the same
  (`isMaximalCauchy_iff_isMaximalFor_connected`).
* **(b) Universe.** `N₁`, `N₂` and the targets of « maximal » are in the universe of `M`. This leaves out no
  spacetime up to isometry when `S` is second countable: the extensions are second countable and Hausdorff, so they
  have at most the cardinality of `ℝ`; argued, not stated in Lean.
* **(c) « Smooth »** (l.2369) is `C¹` off the lines in the definition of record (DEC-257 (d)). With `C^∞` in its place
  everywhere, in « maximal » too, the proposition is `maximal_extension_unique_smooth`: for an `S` that is `C^∞` the
  images `i(S)` are too, so the two readings of « maximal » agree (`isMaximalSmoothCauchy_iff`).
* **(d) At the singular lines** an isometry is a homeomorphism that carries lines to lines and is an isometry off them:
  no metric tensor is described there. Isometries preserve the orientation and the time orientation, the spacetimes
  of the paper being `(Isom₀(AdS₃), AdS₃)`-manifolds (l.497–498).
* **(e) The route** is not the printed one for « Hausdorff » (l.2708–2750): it is that of DEC-283, its causal
  inputs taken on the members with a Cauchy surface (DEC-286).
* **(f)** Nothing is imported from the scaffold of lean-causal, and nothing is said of `theo:geroch`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin,
through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open GX.SlicePush GX.SlicePushOff GX.CauchyTrap GX.SingularChartStructure

namespace GX.CauchyReach

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M}

/-! ## 1. Closed cones and compact diamonds -/

/-- One step back from a limit: an ultrafilter of points below every neighbourhood of `y` converges near
`y`, or `y` has a strict local predecessor with the same property. -/
theorem step_back [T2Space M] (harc : C.CausallyArcConnected) (hl : IsLocStatic C) (f : Ultrafilter M)
    {y : M} (hy : ∀ V ∈ 𝓝 y, C.Jminus ⊤ V ∈ f) (N : Opens M) (hyN : y ∈ N) :
    (∃ x ∈ N, (f : Filter M) ≤ 𝓝 x) ∨
      ∃ z, C.le N z y ∧ z ≠ y ∧ ∀ V ∈ 𝓝 z, C.Jminus ⊤ V ∈ f := by
  obtain ⟨X, _, _, _, e, hye, he⟩ := hl y
  set c := e y with hc
  obtain ⟨r₁, hr₁, hr₁N⟩ : ∃ r₁ > 0, ball c r₁ ⊆ e.target ∩ e.symm ⁻¹' N :=
    Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm N.isOpen) c
      ⟨e.map_source hye, by show e.symm (e y) ∈ N; rwa [e.left_inv hye]⟩
  obtain ⟨r₂, hr₂, hcpt⟩ := Metric.exists_isCompact_closedBall c
  set r := min (r₁ / 8) r₂ with hrd
  have hr : 0 < r := lt_min (by linarith) hr₂
  have hrr₁ : r ≤ r₁ / 8 := min_le_left _ _
  have hBt : closedBall c r ⊆ e.target ∩ e.symm ⁻¹' N := (closedBall_subset_ball (by linarith)).trans hr₁N
  have hBc : IsCompact (closedBall c r) :=
    hcpt.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (min_le_right _ _))
  have hKc : IsCompact (e.symm '' closedBall c r) :=
    hBc.image_of_continuousOn (e.continuousOn_symm.mono fun p hp => (hBt hp).1)
  -- the local relation, closed
  have hrel : ∀ p ∈ closedBall c r, dist p.2 c.2 ≤ c.1 - p.1 → C.le N (e.symm p) y := fun p hp hd => by
    have hp' := mem_closedBall.1 hp
    have h3 : c.1 - p.1 ≤ r := by
      have : |p.1 - c.1| ≤ dist p c := by rw [← Real.dist_eq]; exact le_max_left _ _
      linarith [neg_abs_le (p.1 - c.1)]
    have := (rel_of_ball he (N := N) (p := p) (q := c) (δ := r₁ / 2)
      (fun w hw => (hr₁N (mem_ball.2 (by linarith [mem_ball.1 hw, dist_triangle w p c]))).1)
      (fun w hw => (hr₁N (mem_ball.2 (by linarith [mem_ball.1 hw, dist_triangle w p c]))).2)
      (by linarith)).1 hd
    rwa [show e.symm c = y from e.left_inv hye] at this
  -- a limit with `x ≤` nearby points is `≤ y`
  have hst : ∀ q q', C.le (Causal.chartSource e) q q' → dist (e q).2 (e q').2 ≤ (e q').1 - (e q).1 := by
    intro q q' h
    have := (he _ le_rfl q (C.le_mem_left h) q' (C.le_mem_right h)).1.1 h
    rw [Causal.staticCausality.le_iff] at this
    exact this.dist_le
  set Q : Set (ℝ × X) := {p | dist p.2 c.2 ≤ c.1 - p.1} with hQ
  have hsep : ∀ p ∉ Q, ∃ V ∈ 𝓝 p, ∃ U ∈ 𝓝 c, ∀ p' ∈ V, ∀ c' ∈ U, ¬ dist p'.2 c'.2 ≤ c'.1 - p'.1 := by
    intro p hp
    have ho : IsOpen {w : (ℝ × X) × (ℝ × X) | w.2.1 - w.1.1 < dist w.1.2 w.2.2} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have hpc : c.1 - p.1 < dist p.2 c.2 := by
      by_contra h; exact hp (not_lt.1 h)
    have := ho.mem_nhds (x := (p, c)) hpc
    rw [nhds_prod_eq, mem_prod_iff] at this
    obtain ⟨V, hV, U, hU, h⟩ := this
    exact ⟨V, hV, U, hU, fun p' hp' c' hc' => not_le.2 (h (mk_mem_prod hp' hc'))⟩
  -- crossing the sphere
  have hcross : ∀ x u, C.le ⊤ x u → u ∈ e.source → e u ∈ ball c r → x ∉ e.symm '' closedBall c r →
      ∃ p, dist p c = r ∧ C.le ⊤ x (e.symm p) ∧ dist p.2 (e u).2 ≤ (e u).1 - p.1 := by
    intro x u hxu hus hu hx
    obtain ⟨γ, hγ, g0, g1⟩ := (harc ⊤ le_rfl x u).1.1 hxu
    have hcont : ContinuousOn γ (Icc 0 1) := Causal.CurveOn.continuousOn C.isRelFamily_le hγ
    let O : Set M := e.source ∩ e ⁻¹' ball c r
    have hO : IsOpen O := e.isOpen_inter_preimage isOpen_ball
    have hcl : IsClosed (Icc (0 : ℝ) 1 ∩ γ ⁻¹' Oᶜ) :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ γ ⁻¹' Oᶜ := ⟨⟨le_rfl, zero_le_one⟩, fun h => hx (by
      rw [g0] at h; exact ⟨e x, ball_subset_closedBall h.2, e.left_inv h.1⟩)⟩
    have hbd : BddAbove (Icc (0 : ℝ) 1 ∩ γ ⁻¹' Oᶜ) := ⟨1, fun s hs => hs.1.2⟩
    set s := sSup (Icc (0 : ℝ) 1 ∩ γ ⁻¹' Oᶜ) with hs
    have hsm : s ∈ Icc (0 : ℝ) 1 ∩ γ ⁻¹' Oᶜ := hcl.csSup_mem ⟨0, h0⟩ hbd
    have hs1 : s < 1 := lt_of_le_of_ne hsm.1.2 fun h => hsm.2 (by rw [h, g1]; exact ⟨hus, hu⟩)
    have hafter : ∀ t ∈ Ioc s 1, γ t ∈ O := fun t ht => by
      by_contra h
      exact not_le.2 ht.1 (le_csSup hbd ⟨⟨hsm.1.1.trans ht.1.le, ht.2⟩, h⟩)
    have hKs : γ s ∈ e.symm '' closedBall c r := by
      have h1 : Tendsto γ (𝓝[>] s) (𝓝 (γ s)) :=
        ((hcont s hsm.1).mono (fun t ht => ⟨hsm.1.1.trans (le_of_lt ht.1), ht.2⟩ : Ioc s 1 ⊆ Icc 0 1)).tendsto.mono_left
          (by rw [nhdsWithin_Ioc_eq_nhdsGT hs1])
      refine hKc.isClosed.mem_of_tendsto h1 ?_
      filter_upwards [Ioc_mem_nhdsGT hs1] with t ht
      exact ⟨e (γ t), ball_subset_closedBall (hafter t ht).2, e.left_inv (hafter t ht).1⟩
    obtain ⟨p, hp, hps⟩ := hKs
    have hpe : e (γ s) = p := by rw [← hps, e.right_inv (hBt hp).1]
    have hss : γ s ∈ e.source := hps ▸ e.map_target (hBt hp).1
    refine ⟨p, le_antisymm (mem_closedBall.1 hp) (not_lt.1 fun h => hsm.2 ⟨hss, by
      show e (γ s) ∈ ball c r; rw [hpe]; exact mem_ball.2 h⟩), ?_, ?_⟩
    · rw [hps]
      have := hγ.le_of_le le_rfl hsm.1.1 hsm.1.2
      rwa [g0] at this
    · have h3 : C.CausalCurveOn (Causal.chartSource e) γ s 1 := hγ.restrict hsm.1.1 le_rfl le_top
        fun t ht => by
          rcases ht.1.eq_or_lt with h | h
          · rw [← h]; exact hss
          · exact (hafter t ⟨h, ht.2⟩).1
      have := hst _ _ (h3.le_of_le le_rfl hs1.le le_rfl)
      rwa [g1, hpe] at this
  by_cases hKf : e.symm '' closedBall c r ∈ f
  · left
    obtain ⟨_, ⟨p, hp, rfl⟩, hfx⟩ := isCompact_iff_ultrafilter_le_nhds.1 hKc f (le_principal_iff.2 hKf)
    exact ⟨_, (hBt hp).2, hfx⟩
  right
  by_contra hno
  push Not at hno
  have hsph : IsCompact (sphere c r) := hBc.of_isClosed_subset isClosed_sphere sphere_subset_closedBall
  have hloc : ∀ p ∈ sphere c r, ∃ V ∈ 𝓝 p, ∃ U ∈ 𝓝 c, ∃ G ∈ f, ∀ p' ∈ V, p' ∈ closedBall c r → ∀ u ∈ U,
      ∀ x ∈ G, dist p'.2 u.2 ≤ u.1 - p'.1 → ¬ C.le ⊤ x (e.symm p') := by
    intro p hp
    have hpB := sphere_subset_closedBall hp
    by_cases hpQ : p ∈ Q
    · obtain ⟨V, hV, hVf⟩ := hno (e.symm p) (hrel p hpB hpQ) fun h => by
        have h1 : p = c := by rw [← e.right_inv (hBt hpB).1, h]
        rw [h1, mem_sphere, dist_self] at hp; linarith
      refine ⟨_, (e.continuousAt_symm (hBt hpB).1).preimage_mem_nhds hV, univ, univ_mem, _,
        Ultrafilter.compl_mem_iff_notMem.2 hVf, fun p' hp' _ u _ x hx _ hle => hx ?_⟩
      exact ⟨_, hp', hle⟩
    · obtain ⟨V, hV, U, hU, h⟩ := hsep p hpQ
      exact ⟨V, hV, U, hU, univ, univ_mem, fun p' hp' _ u hu _ _ hd => absurd hd (h p' hp' u hu)⟩
  choose! V hV U hU G hG hVU using hloc
  obtain ⟨t, ht, hcov⟩ := hsph.elim_nhds_subcover V hV
  have h1 : (⋂ p ∈ t, U p) ∩ ball c r ∈ 𝓝 c :=
    inter_mem ((biInter_finset_mem t).2 fun p hp => hU p (ht p hp)) (ball_mem_nhds c hr)
  have h2 : e.source ∩ e ⁻¹' ((⋂ p ∈ t, U p) ∩ ball c r) ∈ 𝓝 y :=
    inter_mem (e.open_source.mem_nhds hye) ((e.continuousAt hye).preimage_mem_nhds h1)
  have h3 := inter_mem (inter_mem (hy _ h2) (Ultrafilter.compl_mem_iff_notMem.2 hKf))
    ((biInter_finset_mem t).2 fun p hp => hG p (ht p hp))
  obtain ⟨x, ⟨⟨u, ⟨hus, hu⟩, hxu⟩, hxK⟩, hxG⟩ := f.nonempty_of_mem h3
  obtain ⟨p, hpr, hxp, hpu⟩ := hcross x u hxu hus hu.2 hxK
  obtain ⟨p₀, hp₀, hpV⟩ := mem_iUnion₂.1 (hcov (mem_sphere.2 hpr))
  exact hVU p₀ (ht p₀ hp₀) p hpV (mem_closedBall.2 hpr.le) (e u) (mem_iInter₂.1 hu.1 p₀ hp₀) x
    (mem_iInter₂.1 hxG p₀ hp₀) hpu hxp

/-- The points `y` with `J⁻(V) ∈ f` for every neighbourhood `V` of `y` form a closed set. -/
theorem limits_closed (f : Ultrafilter M) : IsClosed {y | ∀ V ∈ 𝓝 y, C.Jminus ⊤ V ∈ f} := by
  refine isClosed_iff_clusterPt.2 fun y hy V hV => ?_
  obtain ⟨W, hWV, hWo, hyW⟩ := mem_nhds_iff.1 hV
  obtain ⟨w, hw, hw'⟩ := (clusterPt_principal_iff.1 hy) W (hWo.mem_nhds hyW)
  exact mem_of_superset (hw' W (hWo.mem_nhds hw)) fun x ⟨u, hu, hxu⟩ => ⟨u, hWV hu, hxu⟩

/-- For `f` on `J⁺(p)` these points are in the closure of `J⁺(p)`. -/
theorem limits_sub (f : Ultrafilter M) {p : M} (hp : C.Jplus ⊤ {p} ∈ f) :
    {y | ∀ V ∈ 𝓝 y, C.Jminus ⊤ V ∈ f} ⊆ closure (C.Jplus ⊤ {p}) := fun y hy => by
  refine mem_closure_iff_nhds.2 fun V hV => ?_
  obtain ⟨x, ⟨_, rfl, hpx⟩, u, hu, hxu⟩ := f.nonempty_of_mem (inter_mem hp (hy V hV))
  exact ⟨u, hu, _, rfl, C.le_trans hpx hxu⟩

/-- Every `closure J⁺(p)` is in the future side of some Cauchy surface. -/
def Below (C : Causal.Causality M) : Prop :=
  ∀ p, ∃ S P F, IsSided C S P F ∧ C.IsCauchySurface S ∧ closure (C.Jplus ⊤ {p}) ⊆ F

/-- The descent among the limits of an ultrafilter on `J⁺(p)`. -/
theorem local_min [T2Space M] [SecondCountableTopology M] (harc : C.CausallyArcConnected)
    (hl : IsLocStatic C) (hpush : GX.CylindricalRetract.IsPushable C) (hb : Below C) (f : Ultrafilter M)
    {p : M} (hp : C.Jplus ⊤ {p} ∈ f) {z : M} (hz : ∀ V ∈ 𝓝 z, C.Jminus ⊤ V ∈ f) :
    ∃ q, (∀ V ∈ 𝓝 q, C.Jminus ⊤ V ∈ f) ∧ C.le ⊤ q z ∧ ∃ N : Opens M, q ∈ N ∧
      ∀ y, (∀ V ∈ 𝓝 y, C.Jminus ⊤ V ∈ f) → C.le N y q → y = q := by
  obtain ⟨S, P, F, hs, hS, hpS⟩ := hb p
  exact exists_local_max (C := C.dual) (Causal.Causality.dual_causallyArcConnectedOn.2 harc)
    hl.dual hs.dual (Causal.Causality.dual_isCauchySurfaceOn.2 hS)
    hpush.dual (limits_closed f) ((limits_sub f hp).trans hpS) hz

/-- `J⁺(p)` is closed. -/
theorem isClosed_Jplus [T2Space M] [SecondCountableTopology M] (harc : C.CausallyArcConnected)
    (hl : IsLocStatic C) (hpush : GX.CylindricalRetract.IsPushable C) (hb : Below C) (p : M) :
    IsClosed (C.Jplus ⊤ {p}) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  have hz' : ∀ V ∈ 𝓝 z, C.Jminus ⊤ V ∈ (pure p : Ultrafilter M) := fun V hV => by
    obtain ⟨u, hu, _, rfl, hpu⟩ := mem_closure_iff_nhds.1 hz V hV
    exact ⟨u, hu, hpu⟩
  have hpf : C.Jplus ⊤ {p} ∈ (pure p : Ultrafilter M) := ⟨p, rfl, C.le_refl trivial⟩
  obtain ⟨q, hq, hqz, N, hqN, hmin⟩ := local_min harc hl hpush hb _ hpf hz'
  by_cases hqp : q = p
  · exact ⟨p, rfl, hqp ▸ hqz⟩
  exfalso
  rcases step_back harc hl _ hq (N ⊓ ⟨{p}ᶜ, isOpen_compl_singleton⟩) ⟨hqN, hqp⟩ with ⟨x, hx, hfx⟩ | ⟨y, h1, h2, h3⟩
  · have h4 : ({p}ᶜ : Set M) ∈ (pure p : Ultrafilter M) := hfx (isOpen_compl_singleton.mem_nhds hx.2)
    exact h4 rfl
  · exact h2 (hmin y h3 (C.le_mono inf_le_left h1))

/-- **Compact diamonds** from Cauchy surfaces below and above every point. No strong causality. -/
theorem isCompact_diamond [T2Space M] [SecondCountableTopology M] (harc : C.CausallyArcConnected)
    (hl : IsLocStatic C) (hpush : GX.CylindricalRetract.IsPushable C) (hb : Below C) (hb' : Below C.dual)
    (p q : M) : IsCompact (C.diamond ⊤ p q) := by
  refine isCompact_iff_ultrafilter_le_nhds.2 fun f hf => ?_
  have hf' : C.Jminus ⊤ {q} ∩ C.Jplus ⊤ {p} ∈ f := le_principal_iff.1 hf
  have hD : IsClosed (C.Jminus ⊤ {q} ∩ C.Jplus ⊤ {p}) :=
    (isClosed_Jplus (C := C.dual) (Causal.Causality.dual_causallyArcConnectedOn.2 harc) hl.dual
      hpush.dual hb' q).inter (isClosed_Jplus harc hl hpush hb p)
  obtain ⟨y, hy, -, N, hyN, hmin⟩ := local_min harc hl hpush hb f (mem_of_superset hf' inter_subset_right)
    (z := q) fun V hV => mem_of_superset hf' fun x ⟨⟨_, hq, h⟩, _⟩ => ⟨q, mem_of_mem_nhds hV, hq ▸ h⟩
  rcases step_back harc hl f hy N hyN with ⟨x, -, hfx⟩ | ⟨z, h1, h2, h3⟩
  · refine ⟨x, ?_, hfx⟩
    exact hD.mem_of_tendsto (f := id) hfx (Filter.eventually_of_mem hf' fun _ h => h)
  · exact absurd (hmin z h3 h1) h2

/-- One Cauchy surface gives `Below`. -/
theorem below [T2Space M] [SecondCountableTopology M] (G : LocalInputs C) {S : Set M} (h : IsRoughCauchy C S) : Below C := by
  intro p
  obtain ⟨S₁, h1, hp⟩ := exists_isRoughCauchy_above G.dual (S := S) ⟨fun x hx y hy hxy => h.1 y hy x hx hxy,
    Causal.Causality.dual_isCauchySurfaceOn.2 h.2⟩ p
  obtain ⟨s, hs1, hsp⟩ := hp
  change C.lt ⊤ s p at hsp
  have h1' : IsRoughCauchy C S₁ := ⟨fun x hx y hy hxy => h1.1 y hy x hx hxy, Causal.Causality.dual_isCauchySurfaceOn.1 h1.2⟩
  obtain ⟨hu1, hs1'⟩ := sides G h1'
  obtain ⟨S₂, h2, t, ht, hst⟩ := exists_isRoughCauchy_above G.dual h1 s
  change C.lt ⊤ t s at hst
  have h2' : IsRoughCauchy C S₂ := ⟨fun x hx y hy hxy => h2.1 y hy x hx hxy, Causal.Causality.dual_isCauchySurfaceOn.1 h2.2⟩
  obtain ⟨hu2, hs2⟩ := sides G h2'
  refine ⟨S₂, _, _, hs2, h2'.2, fun x hx => ?_⟩
  have hsub : C.Jplus ⊤ {p} ⊆ C.Jplus ⊤ {s} := fun y ⟨_, hp, hy⟩ => ⟨s, rfl, C.le_trans (C.le_of_lt hsp) (hp ▸ hy)⟩
  have hsF : s ∈ C.Iplus ⊤ S₂ := ⟨t, ht, hst⟩
  have hF : C.Jplus ⊤ {s} ⊆ C.Iplus ⊤ S₂ := fun y ⟨_, hp, hy⟩ => ⟨t, ht, G.pushUp.lt_of_lt_of_le hst (hp ▸ hy)⟩
  have hlim : ∀ y, (∀ V ∈ 𝓝 y, C.Jminus ⊤ V ∈ (pure s : Ultrafilter M)) → y ∉ C.Iminus ⊤ S₂ := fun y hy hyP => by
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1 (limits_sub (pure s) (p := s) ⟨s, rfl, C.le_refl trivial⟩ hy) _
      (C.isOpen_Iminus.mem_nhds hyP)
    exact disjoint_left.1 hs2.disjoint hw (hF hw')
  have hxl : ∀ V ∈ 𝓝 x, C.Jminus ⊤ V ∈ (pure s : Ultrafilter M) := fun V hV => by
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff_nhds.1 (closure_mono hsub hx) V hV
    obtain ⟨_, rfl, hsu⟩ := hu'
    exact ⟨u, hu, hsu⟩
  have hxu := mem_univ x
  rw [← hu2] at hxu
  rcases hxu with (hxP | hxS) | hxF
  · exact absurd hxP (hlim x hxl)
  · exfalso
    have hxs : x ≠ s := fun h => disjoint_left.1 hs2.disjoint_future hxS (h ▸ hsF)
    rcases step_back G.arc G.static _ hxl ⟨{s}ᶜ, isOpen_compl_singleton⟩ hxs with ⟨w, hw, hfw⟩ | ⟨z, h3, h4, h5⟩
    · have h6 : ({s}ᶜ : Set M) ∈ (pure s : Ultrafilter M) := hfw (isOpen_compl_singleton.mem_nhds hw)
      exact h6 rfl
    · exact hlim z h5 ((hs2.past z x (C.le_mono le_top h3) (Or.inl hxS)).resolve_left h4)
  · exact hxF

/-! ## 2. Global hyperbolicity -/

/-- **`J⁺(p)` and `J⁻(p)` are closed**, as soon as there is one Cauchy surface. -/
theorem isClosed_Jplus_Jminus [T2Space M] [SecondCountableTopology M] (G : LocalInputs C) {S : Set M}
    (h : IsRoughCauchy C S) (p : M) : IsClosed (C.Jplus ⊤ {p}) ∧ IsClosed (C.Jminus ⊤ {p}) :=
  ⟨isClosed_Jplus G.arc G.static G.isPushable (below G h) p,
    isClosed_Jplus G.dual.arc G.dual.static G.dual.isPushable (below G.dual h.dual) p⟩

/-- **One Cauchy surface gives global hyperbolicity.** -/
theorem globallyHyperbolic [T2Space M] [SecondCountableTopology M] (G : LocalInputs C) {S : Set M} (h : IsRoughCauchy C S) :
    C.GloballyHyperbolic :=
  ⟨isCausal_of_isSided G.arc h.2 (sides G h).2, fun p q => isCompact_diamond G.arc G.static G.isPushable
    (below G h) (below G.dual (IsRoughCauchy.dual h)) p q⟩

end GX.CauchyReach

/-! ## 3. Particle structures at κ = −1 -/

namespace GX.SingularChartStructure

universe u

section Particle

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}

/-- A Causality of record of a particle structure at `κ = −1` has the inputs of `GX.CauchyReach`. -/
theorem IsParticleStructure.localInputs (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) :
    GX.CauchyReach.LocalInputs C :=
  ⟨causallyArcConnected hC, isLocStatic_particle hA hC⟩

/-- **A Cauchy surface, smooth or not, makes a particle structure globally hyperbolic**: causal, with compact
diamonds; and strongly causal. -/
theorem IsParticleStructure.globallyHyperbolic_of_isCauchySurface [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) (hach : C.IsAchronal S)
    (hS : C.IsCauchySurface S) : C.GloballyHyperbolic ∧ C.StronglyCausal := by
  have h := GX.CauchyReach.globallyHyperbolic (hA.localInputs hC) ⟨hach, hS⟩
  exact ⟨h, h.stronglyCausal (tarentin_particle hA hC)⟩

/-- **The definition of the paper and the usual one agree** (l.2465): for a Hausdorff, second countable particle
structure at `κ = −1` there is a Cauchy surface of record if and only if the Causality is globally hyperbolic,
that is, causal with compact diamonds. -/
theorem IsParticleStructure.isGloballyHyperbolicFor_iff [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) :
    A.IsGloballyHyperbolicFor C ↔ C.GloballyHyperbolic := by
  constructor
  · rintro ⟨S, hS⟩
    exact (hA.globallyHyperbolic_of_isCauchySurface hC hS.2.2.2.2.1 hS.2.2.2.2.2).1
  · intro hG
    obtain ⟨T, -, hT, hl⟩ := hA.exists_cauchyTimeFunction hC hG
    refine (GX.CauchySmoothing.exists_isTopCauchySurfaceFor_iff hA hC).1
      ⟨T ⁻¹' {0}, (GX.CauchySmoothing.isTopCauchySurfaceFor_iff hA hC).2 ⟨fun x hx y hy hxy => ?_, hl 0⟩⟩
    by_cases hne : x = y
    · subst hne
      obtain ⟨X, _, _, _, e, hxe, he⟩ := (hA.localInputs hC).static.dual x
      obtain ⟨h1, h2⟩ := tendsto_vertical he hxe
      obtain ⟨s, h3, h4, h5⟩ := ((h1.eventually ((C.isOpen_lt_right ⊤ x).mem_nhds hxy)).and h2).exists
      have h6 := hT _ _ (C.le_of_lt h3) (Ne.symm h5)
      have h7 := hT _ _ (C.le_of_lt h4) h5
      exact lt_asymm h6 h7
    · have := hT x y (C.le_of_lt hxy) hne
      rw [show T x = 0 from hx, show T y = 0 from hy] at this
      exact lt_irrefl _ this

end Particle

/-- **The causal inputs hold for the members with a Cauchy surface** (DEC-286). -/
theorem noCorrCausal_cauchyExtensionTargets : NoCorrCausal cauchyExtensionTargets.{u} :=
  noCorrCausal_of_globallyHyperbolic fun _ _ _ _ hP hD => by
    obtain ⟨⟨⟨h2, h3, h4⟩, -⟩, S, hS⟩ := hP
    exact ⟨h2, h3, h4, (h4.globallyHyperbolic_of_isCauchySurface hD hS.2.2.2.2.1 hS.2.2.2.2.2).1⟩

/-! ## 4. Two maximal extensions, in the order of the extensions -/

section Order

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}

/-- **Two maximal elements of the extensions of `(M, S)`, in the class of DEC-279, are isometric over `M`.** -/
theorem exists_isIso_of_isMax_causalExtensionTargets {e₁ e₂ : ExtensionFor causalExtensionTargets A C S}
    (h₁ : IsMax e₁) (h₂ : IsMax e₂) :
    ∃ φ : e₁.N ≃ₜ e₂.N, e₁.B.IsIso e₂.B φ.toOpenPartialHomeomorph ∧ φ ∘ e₁.i = e₂.i :=
  exists_isIso_of_isMax_of_cauchy noCorrCausal_cauchyExtensionTargets h₁ h₂

end Order

/-! ## 5. The printed classes -/

section Classes

variable {N : Type u} [TopologicalSpace N] {B : SingularKStructure (-1) N} {D : Causal.Causality N} {T : Set N}

/-- `X₋₁ = AdS₃` is locally `ℝ³`. -/
theorem exists_chart_kModel (q : kModel (-1) 2) :
    ∃ e : OpenPartialHomeomorph (kModel (-1) 2) (EuclideanSpace ℝ (Fin 3)), q ∈ e.source := by
  obtain ⟨p, rfl⟩ := surjective_adsCover q
  obtain ⟨f, hf, hfe⟩ := isCoveringMap_adsCover.isLocalHomeomorph p
  obtain ⟨c, hc⟩ := adsCover_isTopologicalManifold.exists_chart p
  refine ⟨f.symm.trans c, ?_⟩
  rw [hfe, OpenPartialHomeomorph.trans_source]
  exact ⟨f.map_source hf, by show f.symm (f p) ∈ c.source; rwa [f.left_inv hf]⟩

/-- **A Hausdorff particle structure at `κ = −1` is a singular AdS spacetime** (l.957–961): the clauses « 3-manifold »
and « locally the suspension of a singular HS-surface » follow. -/
theorem IsParticleStructure.isSingularAdSSpacetime [T2Space N] (hB : B.IsParticleStructure) :
    IsSingularAdSSpacetime N B := by
  refine ⟨⟨inferInstance, fun x => ?_⟩, fun x hx => ?_⟩
  · by_cases hx : x ∈ B.sing
    · obtain ⟨L, _, C, Δ, ⟨φ, h1, -, -⟩, -⟩ := hB x hx
      obtain ⟨c, hc⟩ := (Δ.isSingularKSpacetime (-1)).1.exists_chart (φ x)
      exact ⟨φ.trans c, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨h1, hc⟩⟩
    · obtain ⟨e, -, he⟩ := B.exists_chart hx
      obtain ⟨c, hc⟩ := exists_chart_kModel (e x)
      exact ⟨e.trans c, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨he, hc⟩⟩
  · obtain ⟨L, _, C, Δ, ⟨φ, h1, -, h3⟩, -⟩ := hB x hx
    exact ⟨_, inferInstance, _, Δ.isLiftedSingularHSSurface, φ, h1, h3⟩

/-- **With a Cauchy surface that is second countable, a Hausdorff particle structure is in the class of DEC-279**:
`N` is second countable and its Causality is causal. -/
theorem IsParticleStructure.causalExtensionTargets_of_isCauchySurfaceFor [T2Space N]
    (hB : B.IsParticleStructure) (hT : B.IsCauchySurfaceFor D T) [SecondCountableTopology T] :
    causalExtensionTargets N B D := by
  have e : D = B.adsParticleCausality hB :=
    causality_eq_of_toPrecausality_eq (hT.1.trans (B.adsParticleCausality_toPrecausality hB).symm)
  haveI : SecondCountableTopology N :=
    hB.secondCountableTopology_of_isCauchySurface_of_t2Space (e ▸ hT.2.2.2.2.2)
  exact ⟨⟨inferInstance, inferInstance, hB⟩,
    (hB.globallyHyperbolic_of_isCauchySurface hT.1 hT.2.2.2.2.1 hT.2.2.2.2.2).1.1⟩

/-- **The printed « maximal » (l.2650–2652) is that of DEC-279's class**, for a marked spacetime whose Cauchy surface
is second countable. The targets on the left are asked neither second countable nor causal. -/
theorem isMaximalCauchy_iff_isMaximalFor_causal [SecondCountableTopology T] :
    B.IsMaximalCauchy D T ↔ IsMaximalFor causalExtensionTargets B D T := by
  constructor
  · intro h
    exact IsMaximalFor.mono (fun N _ B _ hP => by
      haveI := hP.1.1
      exact ⟨hP.1.2.2.isSingularAdSSpacetime, hP.1.2.2⟩) h
  · intro h N' _ B' D' i hP hi
    haveI := particleTargets_t2Space hP
    haveI : SecondCountableTopology (i '' T) :=
      (hi.1.isOpenEmbedding.isEmbedding.homeomorphImage T).symm.secondCountableTopology
    exact h N' B' D' i (hP.2.causalExtensionTargets_of_isCauchySurfaceFor hi.2.2) hi

/-- A compact subset of a singular AdS spacetime is second countable. -/
theorem secondCountableTopology_of_isCompact (hN : IsTopologicalManifold 3 N) (hT : IsCompact T) :
    SecondCountableTopology T := by
  choose c hc using hN.exists_chart
  obtain ⟨t, -, ht⟩ := hT.elim_nhds_subcover (fun x => (c x).source) fun x _ => (c x).open_source.mem_nhds (hc x)
  haveI : ∀ x : t, SecondCountableTopology (Subtype.val ⁻¹' (c x).source : Set T) := fun x => by
    haveI : SecondCountableTopology (c x).source := (c x).toHomeomorphSourceTarget.secondCountableTopology
    have h : IsEmbedding fun y : (Subtype.val ⁻¹' (c x).source : Set T) => (⟨y.1.1, y.2⟩ : (c x).source) :=
      IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
        ((IsEmbedding.subtypeVal (p := (· ∈ T))).comp IsEmbedding.subtypeVal)
    exact h.secondCountableTopology
  exact secondCountableTopology_of_countable_cover (U := fun x : t => (Subtype.val ⁻¹' (c x).source : Set T))
    (fun x => (c x).open_source.preimage continuous_subtype_val)
    (eq_univ_of_forall fun y => by
      obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht y.2)
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hy⟩)

/-- **The class « only massive particles » with cone angles `< 2π`** (l.2276–2277, l.2296–2298). -/
def massiveTargets : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop :=
  fun N _ B _ => IsSingularAdSSpacetime N B ∧ B.IsMassiveParticleStructure

/-- `x` is on a particle of cone angle `< 2π`, read in some local model. -/
def IsMassivePoint (B : SingularKStructure (-1) N) (x : N) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
    B.IsSingLinePointVia x Δ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : Causal.Minkowski 2) < 0 ∧
      C.coneAngle < 2 * Real.pi

/-- An isometric embedding keeps the massive points. -/
theorem IsMassivePoint.of_isIsometricEmbedding {N₁ N₂ : Type*} [TopologicalSpace N₁] [TopologicalSpace N₂]
    {B₁ : SingularKStructure (-1) N₁} {B₂ : SingularKStructure (-1) N₂} {j : N₁ → N₂}
    (hj : B₁.IsIsometricEmbedding B₂ j) (h : B₁.IsMassiveParticleStructure) {x : N₁} (hx : j x ∈ B₂.sing) :
    B₂.IsMassivePoint (j x) := by
  obtain ⟨ψ, hs, rfl, hψ⟩ := hj
  have hxs : x ∈ ψ.source := hs ▸ mem_univ x
  obtain ⟨L, tL, C, Δ, ⟨φ, h1, h2, h3⟩, hp, hθ⟩ := h x ((hψ.1 x hxs).1 hx)
  refine ⟨L, tL, C, Δ, ⟨ψ.symm.trans φ, ?_, ?_, hψ.symm.trans h3⟩, hp, hθ⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨ψ.map_source hxs, by show ψ.symm (ψ x) ∈ φ.source; rwa [ψ.left_inv hxs]⟩
  · show φ (ψ.symm (ψ x)) ∈ _
    rwa [ψ.left_inv hxs]

/-- **The extensions of a massive spacetime are massive.** `M` with cone angles `< 2π`, `i` a Cauchy embedding of
`(M, S)` into a Hausdorff particle structure: every singular line of `N` meets `i(S)`, and the cone angle is
constant along a line. -/
theorem IsMassiveParticleStructure.of_isCauchyEmbeddingFor {M : Type*} [TopologicalSpace M] [T2Space N]
    {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M} {i : M → N}
    (hA : A.IsMassiveParticleStructure) (hB : B.IsParticleStructure) (hi : A.IsCauchyEmbeddingFor B C D i S) :
    B.IsMassiveParticleStructure := by
  intro x hx
  have e : D = B.adsParticleCausality hB :=
    causality_eq_of_toPrecausality_eq (hi.2.2.1.trans (B.adsParticleCausality_toPrecausality hB).symm)
  obtain ⟨y, ⟨hyx, s, hs, rfl⟩, -⟩ := hB.existsUnique_mem_component_inter (e ▸ hi.2.2.2.2.2.2.2) hx
  have hsub := connectedComponentIn_subset B.sing x
  have key : B.IsMassivePoint (i s) ↔ B.IsMassivePoint x := by
    refine isPreconnected_connectedComponentIn.induction₂ (s := connectedComponentIn B.sing x)
      (fun a b => B.IsMassivePoint a ↔ B.IsMassivePoint b) (fun a ha => ?_)
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => h.symm) hyx (mem_connectedComponentIn hx)
    obtain ⟨L, _, C', Δ, h1, h2⟩ := hB a (hsub ha)
    have hpt : ∀ b, B.IsSingLinePointVia b Δ → (B.IsMassivePoint b ↔ C'.coneAngle < 2 * Real.pi) :=
      fun b hb => ⟨fun ⟨L', _, C'', Δ', h3, _, h5⟩ => by
        rwa [(h3.coneAngle_eq_of_timelike hb h2).1] at h5, fun h => ⟨L, inferInstance, C', Δ, hb, h2, h⟩⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1.eventually, self_mem_nhdsWithin] with b hb hb'
    exact (hpt a h1).trans (hpt b (hb (hsub hb'))).symm
  exact key.1 (IsMassivePoint.of_isIsometricEmbedding hi.1 hA (hsub hyx))

/-- **For a massive spacetime the two readings of « maximal » agree**: against the spacetimes with particles of any
cone angle, and against those with cone angles `< 2π`. -/
theorem isMaximalCauchy_iff_isMaximalFor_massive (hB : B.IsMassiveParticleStructure) :
    B.IsMaximalCauchy D T ↔ IsMaximalFor massiveTargets B D T := by
  constructor
  · exact IsMaximalFor.mono fun _ _ _ _ h => ⟨h.1, h.2.isParticleStructure⟩
  · intro h N' _ B' D' i hP hi
    haveI := particleTargets_t2Space hP
    exact h N' B' D' i ⟨hP.1, hB.of_isCauchyEmbeddingFor hP.2 hi⟩ hi

end Classes

/-! ## 6. The uniqueness -/

section Uniqueness

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}

/-- **The maximal extension of `(M, S)` is unique up to isometry** (l.2686–2688), in the printed words.
`S` is a second countable Cauchy surface of `M`; `(N₁, i₁(S))` and `(N₂, i₂(S))` are extensions of `(M, S)`, that is
Cauchy embeddings into singular AdS spacetimes with only massive particles and no interaction, both maximal: every
Cauchy embedding into such a spacetime is onto. Then there is an isometric homeomorphism `N₁ → N₂` which is the
identity on `M` and carries the one Cauchy surface onto the other. -/
theorem maximal_extension_unique [SecondCountableTopology S]
    {N₁ N₂ : Type u} [TopologicalSpace N₁] [TopologicalSpace N₂] {B₁ : SingularKStructure (-1) N₁}
    {B₂ : SingularKStructure (-1) N₂} {D₁ : Causal.Causality N₁} {D₂ : Causal.Causality N₂}
    {i₁ : M → N₁} {i₂ : M → N₂}
    (hN₁ : IsSingularAdSSpacetime N₁ B₁) (hB₁ : B₁.IsParticleStructure)
    (hN₂ : IsSingularAdSSpacetime N₂ B₂) (hB₂ : B₂.IsParticleStructure)
    (h₁ : A.IsCauchyEmbeddingFor B₁ C D₁ i₁ S) (h₂ : A.IsCauchyEmbeddingFor B₂ C D₂ i₂ S)
    (hm₁ : B₁.IsMaximalCauchy D₁ (i₁ '' S)) (hm₂ : B₂.IsMaximalCauchy D₂ (i₂ '' S)) :
    ∃ φ : N₁ ≃ₜ N₂, B₁.IsIso B₂ φ.toOpenPartialHomeomorph ∧ φ ∘ i₁ = i₂ ∧ φ '' (i₁ '' S) = i₂ '' S := by
  haveI := hN₁.1.t2Space
  haveI := hN₂.1.t2Space
  haveI : SecondCountableTopology (i₁ '' S) :=
    (h₁.1.isOpenEmbedding.isEmbedding.homeomorphImage S).symm.secondCountableTopology
  haveI : SecondCountableTopology (i₂ '' S) :=
    (h₂.1.isOpenEmbedding.isEmbedding.homeomorphImage S).symm.secondCountableTopology
  let e₁ : ExtensionFor causalExtensionTargets A C S :=
    ⟨N₁, B₁, D₁, i₁, hB₁.causalExtensionTargets_of_isCauchySurfaceFor h₁.2.2, h₁⟩
  let e₂ : ExtensionFor causalExtensionTargets A C S :=
    ⟨N₂, B₂, D₂, i₂, hB₂.causalExtensionTargets_of_isCauchySurfaceFor h₂.2.2, h₂⟩
  obtain ⟨φ, h3, h4⟩ := exists_isIso_of_isMax_causalExtensionTargets (e₁ := e₁) (e₂ := e₂)
    ((ExtensionFor.isMax_iff_isMaximalFor causalExtensionTargets_sub e₁).2
      (isMaximalCauchy_iff_isMaximalFor_causal.1 hm₁))
    ((ExtensionFor.isMax_iff_isMaximalFor causalExtensionTargets_sub e₂).2
      (isMaximalCauchy_iff_isMaximalFor_causal.1 hm₂))
  have h4' : φ ∘ i₁ = i₂ := h4
  exact ⟨φ, h3, h4', by rw [← image_comp, h4']⟩

/-- **The maximal extension of `(M, S)` is unique up to isometry** (l.2686–2688), under the standing hypothesis of
§ 6.5 (l.2578), `S` compact: no countability is asked. -/
theorem maximal_extension_unique_of_isCompact (hK : IsCompact S)
    {N₁ N₂ : Type u} [TopologicalSpace N₁] [TopologicalSpace N₂] {B₁ : SingularKStructure (-1) N₁}
    {B₂ : SingularKStructure (-1) N₂} {D₁ : Causal.Causality N₁} {D₂ : Causal.Causality N₂}
    {i₁ : M → N₁} {i₂ : M → N₂}
    (hN₁ : IsSingularAdSSpacetime N₁ B₁) (hB₁ : B₁.IsParticleStructure)
    (hN₂ : IsSingularAdSSpacetime N₂ B₂) (hB₂ : B₂.IsParticleStructure)
    (h₁ : A.IsCauchyEmbeddingFor B₁ C D₁ i₁ S) (h₂ : A.IsCauchyEmbeddingFor B₂ C D₂ i₂ S)
    (hm₁ : B₁.IsMaximalCauchy D₁ (i₁ '' S)) (hm₂ : B₂.IsMaximalCauchy D₂ (i₂ '' S)) :
    ∃ φ : N₁ ≃ₜ N₂, B₁.IsIso B₂ φ.toOpenPartialHomeomorph ∧ φ ∘ i₁ = i₂ ∧ φ '' (i₁ '' S) = i₂ '' S := by
  haveI := secondCountableTopology_of_isCompact hN₁.1 (hK.image h₁.1.isOpenEmbedding.continuous)
  haveI : SecondCountableTopology S :=
    (h₁.1.isOpenEmbedding.isEmbedding.homeomorphImage S).secondCountableTopology
  exact maximal_extension_unique hN₁ hB₁ hN₂ hB₂ h₁ h₂ hm₁ hm₂

/-- **Existence and uniqueness, with the standing hypothesis of § 6.5** (l.2578): `M` a singular AdS spacetime with
only massive particles and no interaction, `S` a compact Cauchy surface. There is a maximal extension of `(M, S)`,
globally hyperbolic and second countable, and every maximal extension is isometric to it over `M`. No countability
and no causality is asked. If the cone angles of `M` are `< 2π`, so are those of the extension. -/
theorem exists_maximal_extension_unique (hM : IsSingularAdSSpacetime M A) (hA : A.IsParticleStructure)
    (hS : A.IsCauchySurfaceFor C S) (hK : IsCompact S) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (B : SingularKStructure (-1) N) (D : Causal.Causality N) (i : M → N),
      (IsSingularAdSSpacetime N B ∧ B.IsParticleStructure ∧ SecondCountableTopology N ∧ D.GloballyHyperbolic) ∧
      (A.IsMassiveParticleStructure → B.IsMassiveParticleStructure) ∧ A.IsCauchyEmbeddingFor B C D i S ∧ B.IsMaximalCauchy D (i '' S) ∧
      ∀ (N' : Type u) [TopologicalSpace N'] (B' : SingularKStructure (-1) N') (D' : Causal.Causality N')
        (i' : M → N'), IsSingularAdSSpacetime N' B' → B'.IsParticleStructure →
        A.IsCauchyEmbeddingFor B' C D' i' S → B'.IsMaximalCauchy D' (i' '' S) →
        ∃ φ : N ≃ₜ N', B.IsIso B' φ.toOpenPartialHomeomorph ∧ φ ∘ i = i' ∧ φ '' (i '' S) = i' '' S := by
  haveI := hM.1.t2Space
  haveI := secondCountableTopology_of_isCompact hM.1 hK
  obtain ⟨N, _, B, D, i, h1, h2, h3⟩ := exists_maximal_cauchyEmbedding_causalTargets
    (hA.causalExtensionTargets_of_isCauchySurfaceFor hS) hS
  haveI := h1.1.1
  haveI := h1.1.2.1
  have hB := h1.1.2.2
  haveI : SecondCountableTopology (i '' S) :=
    (h2.1.isOpenEmbedding.isEmbedding.homeomorphImage S).symm.secondCountableTopology
  have hm := isMaximalCauchy_iff_isMaximalFor_causal.2 h3
  have hN := hB.isSingularAdSSpacetime
  exact ⟨N, inferInstance, B, D, i, ⟨hN, hB, inferInstance,
    (hB.globallyHyperbolic_of_isCauchySurface h2.2.2.1 h2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2).1⟩, fun h => h.of_isCauchyEmbeddingFor hB h2, h2, hm,
    fun N' _ B' D' i' hN' hB' h2' hm' => maximal_extension_unique hN hB hN' hB' h2 h2' hm hm'⟩

/-- **The same with « massive » read as « of cone angle `< 2π` »**, for the extensions and for the spacetimes against
which they are maximal. -/
theorem maximal_extension_unique_massive [SecondCountableTopology S]
    {N₁ N₂ : Type u} [TopologicalSpace N₁] [TopologicalSpace N₂] {B₁ : SingularKStructure (-1) N₁}
    {B₂ : SingularKStructure (-1) N₂} {D₁ : Causal.Causality N₁} {D₂ : Causal.Causality N₂}
    {i₁ : M → N₁} {i₂ : M → N₂}
    (hN₁ : IsSingularAdSSpacetime N₁ B₁) (hB₁ : B₁.IsMassiveParticleStructure)
    (hN₂ : IsSingularAdSSpacetime N₂ B₂) (hB₂ : B₂.IsMassiveParticleStructure)
    (h₁ : A.IsCauchyEmbeddingFor B₁ C D₁ i₁ S) (h₂ : A.IsCauchyEmbeddingFor B₂ C D₂ i₂ S)
    (hm₁ : IsMaximalFor massiveTargets B₁ D₁ (i₁ '' S)) (hm₂ : IsMaximalFor massiveTargets B₂ D₂ (i₂ '' S)) :
    ∃ φ : N₁ ≃ₜ N₂, B₁.IsIso B₂ φ.toOpenPartialHomeomorph ∧ φ ∘ i₁ = i₂ ∧ φ '' (i₁ '' S) = i₂ '' S := by
  exact maximal_extension_unique hN₁ hB₁.isParticleStructure hN₂ hB₂.isParticleStructure h₁ h₂
    ((isMaximalCauchy_iff_isMaximalFor_massive hB₁).2 hm₁) ((isMaximalCauchy_iff_isMaximalFor_massive hB₂).2 hm₂)

end Uniqueness

/-! ## 6b. « Smooth » read `C^∞`, and « spacetime » read connected -/

section Readings

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}

/-- An isometric embedding carries a `C^∞` Cauchy surface to a `C^∞` one, if the image is a Cauchy surface. -/
theorem IsIsometricEmbedding.isSmoothCauchySurfaceFor_image {N : Type*} [TopologicalSpace N]
    {B : SingularKStructure (-1) N} {D : Causal.Causality N} {i : M → N} (hi : A.IsIsometricEmbedding B i)
    (hS : GX.CauchySmoothing.IsSmoothCauchySurfaceFor A C S) (h : B.IsCauchySurfaceFor D (i '' S)) :
    GX.CauchySmoothing.IsSmoothCauchySurfaceFor B D (i '' S) := by
  refine ⟨h, ?_⟩
  obtain ⟨ψ, hs, rfl, hψ⟩ := hi
  have e : ψ '' S ∩ B.singᶜ = ψ '' (S ∩ A.singᶜ) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, fun h' => hy ((hψ.1 x (hs ▸ mem_univ x)).2 h')⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun h' => hx' ((hψ.1 x (hs ▸ mem_univ x)).1 h')⟩
  rw [e]
  exact GX.SmoothGraph.isSpacelikeSmooth_image hψ (fun x _ => hs ▸ mem_univ x) (fun _ h => h.2) hS.2

/-- « Maximal » (l.2651) with the Cauchy surfaces `C^∞` off the lines (l.2369), on both sides of the embedding.
Meant for an `S` that is `C^∞`; for another one no embedding is tested. -/
def IsMaximalSmoothCauchy (A : SingularKStructure (-1) M) (C : Causal.Causality M) (S : Set M) : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N) (D : Causal.Causality N) (i : M → N),
    IsSingularAdSSpacetime N B → B.IsParticleStructure → A.IsIsometricEmbedding B i →
    GX.CauchySmoothing.IsSmoothCauchySurfaceFor A C S → GX.CauchySmoothing.IsSmoothCauchySurfaceFor B D (i '' S) →
    Function.Surjective i

/-- **For a `C^∞` Cauchy surface the two readings of « maximal », `C¹` and `C^∞`, agree.** -/
theorem isMaximalSmoothCauchy_iff (hS : GX.CauchySmoothing.IsSmoothCauchySurfaceFor A C S) :
    A.IsMaximalSmoothCauchy C S ↔ A.IsMaximalCauchy C S :=
  ⟨fun h N _ B D i hP hi => h N B D i hP.1 hP.2 hi.1 hS (hi.1.isSmoothCauchySurfaceFor_image hS hi.2.2),
    fun h N _ B D i h1 h2 h3 h4 h5 => h N B D i ⟨h1, h2⟩ ⟨h3, h4.1, h5.1⟩⟩

/-- **The maximal extension of `(M, S)` is unique up to isometry, « smooth » read `C^∞`** (l.2686–2688, l.2369,
l.2578): `S` compact, every Cauchy surface `C^∞` off the lines, in « maximal » too. -/
theorem maximal_extension_unique_smooth (hK : IsCompact S) (hS : GX.CauchySmoothing.IsSmoothCauchySurfaceFor A C S)
    {N₁ N₂ : Type u} [TopologicalSpace N₁] [TopologicalSpace N₂] {B₁ : SingularKStructure (-1) N₁}
    {B₂ : SingularKStructure (-1) N₂} {D₁ : Causal.Causality N₁} {D₂ : Causal.Causality N₂}
    {i₁ : M → N₁} {i₂ : M → N₂}
    (hN₁ : IsSingularAdSSpacetime N₁ B₁) (hB₁ : B₁.IsParticleStructure)
    (hN₂ : IsSingularAdSSpacetime N₂ B₂) (hB₂ : B₂.IsParticleStructure)
    (h₁ : A.IsIsometricEmbedding B₁ i₁) (h₂ : A.IsIsometricEmbedding B₂ i₂)
    (hS₁ : GX.CauchySmoothing.IsSmoothCauchySurfaceFor B₁ D₁ (i₁ '' S))
    (hS₂ : GX.CauchySmoothing.IsSmoothCauchySurfaceFor B₂ D₂ (i₂ '' S))
    (hm₁ : B₁.IsMaximalSmoothCauchy D₁ (i₁ '' S)) (hm₂ : B₂.IsMaximalSmoothCauchy D₂ (i₂ '' S)) :
    ∃ φ : N₁ ≃ₜ N₂, B₁.IsIso B₂ φ.toOpenPartialHomeomorph ∧ φ ∘ i₁ = i₂ ∧ φ '' (i₁ '' S) = i₂ '' S :=
  maximal_extension_unique_of_isCompact hK hN₁ hB₁ hN₂ hB₂ ⟨h₁, hS.1, hS₁.1⟩ ⟨h₂, hS.1, hS₂.1⟩
    ((isMaximalSmoothCauchy_iff hS₁).1 hm₁) ((isMaximalSmoothCauchy_iff hS₂).1 hm₂)

/-- A particle spacetime with a Cauchy surface inside a connected set is connected. -/
theorem IsParticleStructure.preconnectedSpace_of_isCauchySurfaceFor [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hS : A.IsCauchySurfaceFor C S) {R : Set M} (hR : IsPreconnected R)
    (hSR : S ⊆ R) : PreconnectedSpace M := by
  have G := hA.localInputs hS.1
  obtain ⟨hu, -⟩ := GX.CauchyReach.sides G ⟨hS.2.2.2.2.1, hS.2.2.2.2.2⟩
  have key : ∀ x y, C.le ⊤ x y → ∃ K : Set M, IsPreconnected K ∧ x ∈ K ∧ y ∈ K := fun x y h => by
    obtain ⟨γ, hγ, g0, g1⟩ := (G.arc ⊤ le_rfl x y).1.1 h
    exact ⟨γ '' Icc 0 1, isPreconnected_Icc.image γ (Causal.CurveOn.continuousOn C.isRelFamily_le hγ),
      ⟨0, ⟨le_rfl, zero_le_one⟩, g0⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, g1⟩⟩
  have : ∀ x : M, ∃ s ∈ S, ∃ K : Set M, IsPreconnected K ∧ x ∈ K ∧ s ∈ K := fun x => by
    have hx := mem_univ x
    rw [← hu] at hx
    rcases hx with (⟨s, hs, h⟩ | hx) | ⟨s, hs, h⟩
    · exact ⟨s, hs, key x s (C.le_of_lt h)⟩
    · exact ⟨x, hx, {x}, isPreconnected_singleton, rfl, rfl⟩
    · obtain ⟨K, a, b, c⟩ := key s x (C.le_of_lt h)
      exact ⟨s, hs, K, a, c, b⟩
  refine ⟨isPreconnected_of_forall_pair fun x _ y _ => ?_⟩
  obtain ⟨s, hs, K, a, b, c⟩ := this x
  obtain ⟨s', hs', K', a', b', c'⟩ := this y
  exact ⟨K ∪ (R ∪ K'), subset_univ _, Or.inl b, Or.inr (Or.inr b'),
    a.union s c (Or.inl (hSR hs)) (hR.union s' (hSR hs') c' a')⟩

/-- **If « spacetime » means connected, « maximal » is the same**: for a connected `M`, against all the targets of
§ 6 or the connected ones only. -/
theorem isMaximalCauchy_iff_isMaximalFor_connected [PreconnectedSpace M] [SecondCountableTopology S] :
    A.IsMaximalCauchy C S ↔
      IsMaximalFor (fun N _ B D => particleTargets N B D ∧ PreconnectedSpace N) A C S := by
  refine ⟨IsMaximalFor.mono fun _ _ _ _ h => h.1, fun h N _ B D i hP hi => h N B D i ⟨hP, ?_⟩ hi⟩
  haveI := particleTargets_t2Space hP
  haveI : SecondCountableTopology (i '' S) :=
    (hi.1.isOpenEmbedding.isEmbedding.homeomorphImage S).symm.secondCountableTopology
  haveI := (hP.2.causalExtensionTargets_of_isCauchySurfaceFor hi.2.2).1.2.1
  exact hP.2.preconnectedSpace_of_isCauchySurfaceFor hi.2.2
    (isPreconnected_range hi.1.isOpenEmbedding.continuous) (image_subset_range i S)

end Readings

end GX.SingularChartStructure

/-! ## 7. Instances -/

namespace GX.CauchyReach

open GX.SingularChartStructure

/-- **Every printed hypothesis at once, `S` compact, three massive particles.** `M = ℝ × D`, `D` the double of the
hyperbolic triangle of angles `π/4`: a singular AdS spacetime, its particles of cone angle `π/2`, with the compact
Cauchy surface `{0} × D`. It has a maximal extension, globally hyperbolic, massive, maximal in both readings, and
every other maximal extension is isometric to it over `M`. -/
theorem maximal_extension_instance :
    ∃ t : HypTriangle, t.α = (fun _ => Real.pi / 4) ∧
      IsSingularAdSSpacetime (ℝ × t.HypDouble) t.coneStructure.fuchsK ∧
      t.coneStructure.fuchsK.IsMassiveParticleStructure ∧ t.coneStructure.fuchsK.sing.Nonempty ∧
      t.coneStructure.fuchsK.IsCauchySurfaceFor (Causal.staticCausality t.HypDouble) {x | x.1 = 0} ∧
      IsCompact {x : ℝ × t.HypDouble | x.1 = 0} ∧
      ∃ (N : Type) (_ : TopologicalSpace N) (B : SingularKStructure (-1) N) (D : Causal.Causality N)
        (i : ℝ × t.HypDouble → N), IsSingularAdSSpacetime N B ∧ B.IsMassiveParticleStructure ∧
        D.GloballyHyperbolic ∧
        t.coneStructure.fuchsK.IsCauchyEmbeddingFor B (Causal.staticCausality t.HypDouble) D i {x | x.1 = 0} ∧
        B.IsMaximalCauchy D (i '' {x | x.1 = 0}) ∧ IsMaximalFor massiveTargets B D (i '' {x | x.1 = 0}) ∧
        ∀ (N' : Type) [TopologicalSpace N'] (B' : SingularKStructure (-1) N') (D' : Causal.Causality N')
          (i' : ℝ × t.HypDouble → N'), IsSingularAdSSpacetime N' B' → B'.IsParticleStructure →
          t.coneStructure.fuchsK.IsCauchyEmbeddingFor B' (Causal.staticCausality t.HypDouble) D' i'
            {x | x.1 = 0} → B'.IsMaximalCauchy D' (i' '' {x | x.1 = 0}) →
          ∃ φ : N ≃ₜ N', B.IsIso B' φ.toOpenPartialHomeomorph ∧ φ ∘ i = i' ∧
            φ '' (i '' {x | x.1 = 0}) = i' '' {x | x.1 = 0} := by
  obtain ⟨t, ht⟩ := exists_hypTriangle_pi_div_four
  obtain ⟨-, hS, hmass, hsing, -, ⟨-, S, hS'⟩, -, hC⟩ := t.fuchsK_cauchyClass
  obtain ⟨-, -, -, hl, -⟩ := hC _ hS'.1
  obtain ⟨hcs, hK, -⟩ := hl 0
  obtain ⟨N, _, B, D, i, ⟨h1, h2, -, h3⟩, h4, h5, h6, h7⟩ :=
    exists_maximal_extension_unique hS hmass.isParticleStructure hcs hK
  exact ⟨t, ht, hS, hmass, by rw [hsing]; exact ⟨(0, t.vertex 0), trivial, 0, rfl⟩, hcs, hK, N, inferInstance, B, D, i,
    h1, h4 hmass, h3, h5, h6, (isMaximalCauchy_iff_isMaximalFor_massive (h4 hmass)).1 h6, h7⟩

/-- **`S` compact, three massive particles, and every maximal extension strictly larger than `M`.** `M` is the slab
`{|t| < 1}` of `ℝ × D`, `D` the double of the hyperbolic triangle of angles `π/4`. The statement keeps of this only
« massive, with a singular point ». -/
theorem maximal_extension_slab_instance :
    ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularKStructure (-1) M) (C : Causal.Causality M) (S : Set M),
      IsSingularAdSSpacetime M A ∧ A.IsMassiveParticleStructure ∧ A.sing.Nonempty ∧
      A.IsCauchySurfaceFor C S ∧ IsCompact S ∧
      (∃ (N : Type) (_ : TopologicalSpace N) (B : SingularKStructure (-1) N) (D : Causal.Causality N) (i : M → N),
        IsSingularAdSSpacetime N B ∧ B.IsMassiveParticleStructure ∧ A.IsCauchyEmbeddingFor B C D i S ∧
        B.IsMaximalCauchy D (i '' S)) ∧
      ∀ (N : Type) [TopologicalSpace N] (B : SingularKStructure (-1) N) (D : Causal.Causality N) (i : M → N),
        A.IsCauchyEmbeddingFor B C D i S → B.IsMaximalCauchy D (i '' S) → ¬ Function.Surjective i := by
  obtain ⟨t, -⟩ := exists_hypTriangle_pi_div_four
  obtain ⟨-, hAdS, hmass, hsing, -, ⟨-, S', hS'⟩, -, hC⟩ := t.fuchsK_cauchyClass
  obtain ⟨-, -, -, hl, -⟩ := hC _ hS'.1
  obtain ⟨hcs, hK, -⟩ := hl 0
  haveI := hAdS.1.t2Space
  let W : Opens (ℝ × t.HypDouble) := staticDomain (fun _ => 1) (fun _ => 1) continuous_const continuous_const
  have hW : ∀ p : ℝ × t.HypDouble, p ∈ W ↔ -1 < p.1 ∧ p.1 < 1 := fun p => Iff.rfl
  have hSW : {x : ℝ × t.HypDouble | x.1 = 0} ⊆ W := fun p hp => by
    rw [SetLike.mem_coe, hW, show p.1 = 0 from hp]; norm_num
  have hcW : (Causal.staticCausality t.HypDouble).IsCauchySurfaceOn W {x | x.1 = 0} :=
    isCauchySurfaceOn_staticDomain_self (f := fun _ => 1) (LipschitzWith.const' 1) fun c _ =>
      (isClosed_le continuous_const continuous_const).isComplete
  haveI : Nonempty W := ⟨⟨(0, t.vertex 0), hSW rfl⟩⟩
  have hS := hcs.restrictOpens hSW hcW
  have hinc := t.coneStructure.fuchsK.isIsometricEmbedding_restrictOpens (U := W)
  have himg : (Subtype.val : W → _) '' (Subtype.val ⁻¹' {x : ℝ × t.HypDouble | x.1 = 0}) = {x | x.1 = 0} := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hSW]
  have hk : (t.coneStructure.fuchsK.restrictOpens W).IsCauchyEmbeddingFor t.coneStructure.fuchsK
      (((Causal.staticCausality t.HypDouble).restrict W).toSubtype) (Causal.staticCausality t.HypDouble)
      Subtype.val (Subtype.val ⁻¹' {x : ℝ × t.HypDouble | x.1 = 0}) := ⟨hinc, hS, by rw [himg]; exact hcs⟩
  have hKW : IsCompact (Subtype.val ⁻¹' {x : ℝ × t.HypDouble | x.1 = 0} : Set W) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, himg]; exact hK
  have hm := hmass.restrictOpens (U := W)
  have hM := hm.isParticleStructure.isSingularAdSSpacetime
  obtain ⟨N, _, B, D, i, ⟨h1, -, -, -⟩, h4, h5, h6, -⟩ :=
    exists_maximal_extension_unique hM hm.isParticleStructure hS hKW
  refine ⟨W, inferInstance, _, _, _, hM, hm, ⟨⟨(0, t.vertex 0), hSW rfl⟩, ?_⟩, hS, hKW,
    ⟨N, inferInstance, B, D, i, h1, h4 hm, h5, h6⟩, fun N _ B D i hi hmax hsurj => ?_⟩
  · rw [restrictOpens_sing, mem_preimage, hsing]
    exact ⟨trivial, 0, rfl⟩
  · obtain ⟨φ, hφ, hφI⟩ := hi.1.surjective_iff.1 hsurj
    have h7 : φ.symm '' (i '' (Subtype.val ⁻¹' {x : ℝ × t.HypDouble | x.1 = 0})) =
        Subtype.val ⁻¹' {x : ℝ × t.HypDouble | x.1 = 0} := by
      rw [← hφ, ← image_comp]; simp
    have h8 := hmax _ _ _ (Subtype.val ∘ φ.symm) ⟨hAdS, hmass.isParticleStructure⟩
      ⟨hinc.comp (isIsometricEmbedding_homeomorph_symm φ hφI), hi.2.2, by
        rw [image_comp, h7, himg]; exact hcs⟩
    obtain ⟨n, hn⟩ := h8 (2, t.vertex 0)
    have h9 := (hW _).1 (φ.symm n).2
    rw [show ((φ.symm n : W) : ℝ × t.HypDouble) = (2, t.vertex 0) from hn] at h9
    norm_num at h9

/-- **Two maximal extensions found from different extensions of an `M` that is not maximal.** `M` is the static base
of `ũAdS₃`, regular, `S` its slice, not compact; `M` is strictly smaller than its extension `e`, the static domain.
`e₁` is maximal above `M`, `e₂` maximal above `e`: they are isometric over `M`. -/
theorem maximal_extension_static_instance :
    ∃ e e₁ e₂ : ExtensionFor causalExtensionTargets adsStaticBaseStructure adsStaticBaseCausality adsStaticBaseSlice,
      adsStaticCausalStepSeq 0 < e ∧ adsStaticCausalStepSeq 0 ≤ e₁ ∧ e ≤ e₂ ∧
      e₁.B.IsMaximalCauchy e₁.D (e₁.i '' adsStaticBaseSlice) ∧
      e₂.B.IsMaximalCauchy e₂.D (e₂.i '' adsStaticBaseSlice) ∧
      ∃ φ : e₁.N ≃ₜ e₂.N, e₁.B.IsIso e₂.B φ.toOpenPartialHomeomorph ∧ φ ∘ e₁.i = e₂.i ∧
        φ '' (e₁.i '' adsStaticBaseSlice) = e₂.i '' adsStaticBaseSlice := by
  obtain ⟨-, -, -, -, -, hSc, -⟩ := adsStaticBase_geroch_lines_instance
  haveI := hSc
  obtain ⟨e₁, h1, -, h2, -⟩ := ExtensionFor.exists_le_maximal_causalTargets (adsStaticCausalStepSeq 0)
  obtain ⟨e₂, h3, -, h4, -⟩ := ExtensionFor.exists_le_maximal_causalTargets (adsStaticCausalStepSeq 1)
  haveI := e₁.mem.1.1
  haveI := e₂.mem.1.1
  haveI := e₁.mem.1.2.1
  haveI := e₂.mem.1.2.1
  have h5 := isMaximalCauchy_iff_isMaximalFor_causal.2 h2
  have h6 := isMaximalCauchy_iff_isMaximalFor_causal.2 h4
  exact ⟨_, e₁, e₂, adsStaticCausalStepSeq_lt, h1, h3, h5, h6, maximal_extension_unique
    e₁.mem.1.2.2.isSingularAdSSpacetime e₁.mem.1.2.2 e₂.mem.1.2.2.isSingularAdSSpacetime e₂.mem.1.2.2
    e₁.isCauchy e₂.isCauchy h5 h6⟩

/-- **`ũAdS₃` has no Cauchy surface**, in the definition of the paper: it is not globally hyperbolic in the usual
sense. -/
theorem adsCover_isEmpty_cauchySurface : ¬ adsCoverStructure.IsGloballyHyperbolicFor adsCoverCausality := fun h => by
  obtain ⟨⟨h2, h3, h4⟩, -⟩ := adsCover_causalExtensionTargets
  exact not_globallyHyperbolic_adsCoverCausality ((h4.isGloballyHyperbolicFor_iff rfl).1 h)

end GX.CauchyReach
