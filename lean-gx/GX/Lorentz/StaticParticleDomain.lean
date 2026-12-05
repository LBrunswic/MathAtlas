import GX.Lorentz.LineStaticCausalLine
import GX.Lorentz.StaticDomainCausal
import GX.Lorentz.StaticGraph
import GX.Lorentz.StaticDomainCauchy
import GX.Lorentz.CauchySlabsLevin
import GX.Lorentz.GerochLines
import GX.Lorentz.AdSStaticDomains
import GX.BBS.ExtensionSeq
import GX.BBS.RestrictCauchy
import GX.BBS.CauchySurface

/-!
# BBS § 6, research: a static diamond about the vertex of `e(𝔢(L))`, `L` time-like, is a globally hyperbolic particle structure at `κ = −1` with a singular line

Target `T-bbs-s6-gh-particle-domain` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N42 § 2; DEC-213, DEC-214). No ledger label, so nothing is marked.
Lives under `GX/Lorentz/` once graduated (DEC-33).

> The static chart of the vertex sends a ball of `e(𝔢(L))` onto an open set of `ℝ × H_α`
> containing `(0, apex)`. A small static diamond `D_c = {|t| < c − d(apex, ·)}` lies in that open
> set. Its preimage `M_c`, with the restricted structure and Causality, is causally isomorphic to
> `D_c`. So it is globally hyperbolic, Tarentin and push-up, and the slice `t = 0` is a
> lean-causal Cauchy surface. Its singular set is the segment of the line inside `M_c`, which is
> non-empty. (N42 § 2, a **[r]** claim, proved here)

Imports strict GX modules only (lean-causal through them). **0 `sorry`**, standard axioms only.

## Main declarations

* **§ 1, model-free.** `GX.chartPreimage` (the open set `e.source ∩ e⁻¹(V)`),
  `GX.image_chartPreimage`, and **`GX.isCausalIso_restrict_of_chartIso`**: a `Causal.ChartIso C D e`
  restricted to an open `W ≤ chartSource e` is a `Causal.IsCausalIso` of
  `(C.restrict W).toSubtype` onto `(D.restrict V).toSubtype`, `V` open with `e(W) = V`, along
  `e.homeomorphOfImageSubsetSource` (the roadmap's (2); `Causal.isCausalIso_iff_chartIso` read on
  the subtype).
* **§ 2, a static domain through a static chart** (generalised from the diamond: any
  `W = {−g < t < f}`, `f, g` 1-Lipschitz, any geodesic `X`): `GX.staticChartDomain_causalInputs`
  (causal, GH, Tarentin, push-up, compact superlevel sets), `GX.staticChartDomain_isCauchySurface`
  (`f = g` with complete superlevel sets: the slice `t = 0` is a lean-causal Cauchy surface,
  acausal and achronal).
* **§ 3, the diamond of `ℝ × H_α`.** `GX.sphDiamond α c` (`D_c`, defined as
  `GX.StaticGraph.staticDiamond apex 0 c`, so the two static diamonds of the library share one
  API; its bound `c − d(apex, ·)` is 1-Lipschitz by `GX.StaticGraph.lipschitzWith_diamondBound`),
  `GX.mem_sphDiamond`, `GX.sphDiamond_eq_staticDomain` (the symmetric static domain of
  `c − rad`), `GX.SphHemiCone.isCompact_superlevel_sub_rad` (`c ≤ π/2`), `GX.zero_apex_mem_sphDiamond`, `GX.sphDiamond_subset_ball`,
  `GX.exists_sphDiamond_subset` (the roadmap's (1): a small `D_c` lies in every open
  neighbourhood of `(0, apex)`), `GX.isPreconnected_sphDiamond`.
* **§ 4, any particle structure with a static chart** (`A : SingularKStructure (−1) N`, `e` a
  `ChartIso` from every Causality of record onto `staticCausality H_α`, reading the singular points
  of its source as `ℝ × {apex}`): `GX.diamondDomain e c` (`M_c`), `GX.diamondSlice e c` (`T`),
  `GX.diamondDomain_causal`, `GX.diamondDomain_connectedSpace`, `GX.diamondDomain_sing_nonempty`,
  `GX.diamondDomain_t2Space_secondCountable` (`M_c` is Hausdorff and second countable, being
  homeomorphic to `D_c`: no hypothesis on `N`),
  **`GX.diamondDomain_isGHParticle`** (the roadmap's (3): `(M_c, B, D) ∈ causalExtensionTargets`,
  `D` of record, `B.sing` non-empty, `D` GH, Tarentin, push-up, `T` a lean-causal Cauchy surface,
  acausal, achronal, and (K)'s conclusion by `IsParticleStructure.causalInputs_of_levin`), and
  **`GX.diamondDomain_lines_instance`** (the roadmap's (4): `T` a Cauchy surface of
  `adsParticleCausality`; the conclusions of `LineInextensible` (iv) and `GerochLines` (i)–(iii)
  at `M_c`, with `B.sing ≠ ∅`).
* **§ 5, at the vertex of `e(𝔢(L))`.**
  **`GX.GammaLinkCircle.DevData.PushAngle.exists_staticParticleDomain`** (the target's statement,
  every time-like `L`, every angle data), and the instance
  **`GX.exists_staticParticleDomain_instance`** (the elliptic circle of cone angle `π`: an open `M`
  of its model, T2, second countable, connected, `B.sing ≠ ∅`, `adsParticleCausality` globally
  hyperbolic with a lean-causal Cauchy surface; the hypotheses of `LineInextensible` (iv) and
  `GerochLines` (i)–(iii) with a non-empty singular set, as a Lean term).

## Hypothesis checklist (the roadmap block)

| roadmap | here |
|---|---|
| (1) for small `c > 0`, `D_c ⊆ e.target`; `M_c = e.source ∩ e⁻¹ D_c` | ✓ every `0 < c ≤ c₀`, `c₀ ≤ π/2` |
| (2) a `ChartIso` restricted to an open `W ≤ chartSource e` is an `IsCausalIso` | ✓ model-free |
| (3) `(M_c, B, D) ∈ causalExtensionTargets`, `B.sing` non-empty, GH, Tarentin, PushUp | ✓ every Causality `C′` of record |
| (3) `T = {(e y).1 = 0}` a Cauchy surface of `D`, acausal, achronal | ✓ |
| (4) `LineInextensible` (iv), `GerochLines` (i)–(iii) at `κ = −1`, `sing ≠ ∅` | ✓ `diamondDomain_lines_instance`, `exists_staticParticleDomain_instance` |
| (4) (K)'s data at `M_c` by `causalInputs_of_levin` | ✓ |
| the static chart of `exists_lineStaticChartIso` | ⚠ weakened: § 4 takes any chart with the three properties used |
| `N` T2 and second countable (implicit in « particle structure ») | ⚠ weakened: not assumed; `M_c` inherits both from `D_c` (`diamondDomain_t2Space_secondCountable`) |

## SCOPE (disclosed)

* The Cauchy surface of record (`IsCauchySurfaceFor`: space-like, acausal for the curves of
  record) is T-bbs-s6-gh-particle-record (N42 § 3), not here: `T` is a lean-causal Cauchy
  surface of every Causality of record, acausal and achronal for it.
* The singular point exhibited by `diamondDomain_sing_nonempty` is `e⁻¹(0, apex)`; at `e(𝔢(L))` it
  is the vertex (the chart sends the vertex to `(0, apex)` and is injective); the segment
  `B.sing` itself is not described.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports.
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

/-! ## 1. Model-free: a chart isomorphism restricted to an open set of its source -/

section ChartRestrict

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
  {C : Causal.Causality M} {D : Causal.Causality X} {e : OpenPartialHomeomorph M X}

/-- The open set `e⁻¹(V)` of the source of a chart. -/
def chartPreimage (e : OpenPartialHomeomorph M X) (V : Opens X) : Opens M :=
  ⟨e.source ∩ e ⁻¹' V, e.isOpen_inter_preimage V.isOpen⟩

theorem chartPreimage_le_chartSource (V : Opens X) : chartPreimage e V ≤ Causal.chartSource e :=
  fun _ hx => hx.1

theorem image_chartPreimage {V : Opens X} (hV : (V : Set X) ⊆ e.target) :
    e '' (chartPreimage e V : Set M) = V := by
  ext y
  constructor
  · rintro ⟨x, ⟨-, hxV⟩, rfl⟩
    exact hxV
  · intro hy
    exact ⟨e.symm y, ⟨e.map_target (hV hy), by
      show e (e.symm y) ∈ (V : Set X)
      rw [e.right_inv (hV hy)]; exact hy⟩, e.right_inv (hV hy)⟩

/-- **A chart isomorphism restricted to an open set `W` of its source is a causal isomorphism**
of the restricted Causalities read on the subtypes, onto any open `V` with `e(W) = V`. -/
theorem isCausalIso_restrict_of_chartIso (he : Causal.ChartIso C D e) {W : Opens M}
    (hW : W ≤ Causal.chartSource e) {V : Opens X} (hV : e '' (W : Set M) = V) :
    Causal.IsCausalIso (C.restrict W).toSubtype (D.restrict V).toSubtype
      (e.homeomorphOfImageSubsetSource (s := (W : Set M)) (t := (V : Set X)) hW hV) := by
  set h := e.homeomorphOfImageSubsetSource (s := (W : Set M)) (t := (V : Set X)) hW hV
  have hh : ∀ x : W, ((h x : V) : X) = e x := fun _ => rfl
  -- the image of an open set of the subtype
  have himg : ∀ U : Opens W, Causal.imageOpens (h.opensCongr U) =
      Causal.chartImage e (Causal.imageOpens U) := by
    intro U
    apply SetLike.coe_injective
    ext z
    show z ∈ Subtype.val '' (h.opensCongr U : Set V) ↔
      z ∈ e '' (e.source ∩ Subtype.val '' (U : Set W))
    rw [Causal.coe_opensCongr]
    constructor
    · rintro ⟨_, ⟨x, hxU, rfl⟩, rfl⟩
      exact ⟨x, ⟨hW x.2, x, hxU, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨-, x, hxU, rfl⟩, rfl⟩
      exact ⟨h x, ⟨x, hxU, rfl⟩, rfl⟩
  rw [Causal.isCausalIso_iff]
  intro U x y
  have hUW : Causal.imageOpens U ≤ W := Causal.imageOpens_le U
  show (C.le (Causal.imageOpens U) x y ↔ D.le (Causal.imageOpens (h.opensCongr U)) (h x) (h y)) ∧
    (C.lt (Causal.imageOpens U) x y ↔ D.lt (Causal.imageOpens (h.opensCongr U)) (h x) (h y))
  rw [himg U, hh, hh]
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · exact he (Causal.imageOpens U) (hUW.trans hW) x (Causal.val_mem_imageOpens.2 hx)
        y (Causal.val_mem_imageOpens.2 hy)
    · have hy' : e y ∉ Causal.chartImage e (Causal.imageOpens U) := by
        rintro ⟨z, ⟨hz, hzU⟩, hzy⟩
        obtain ⟨w, hwU, rfl⟩ := hzU
        have : (w : M) = y := e.injOn hz (hW y.2) hzy
        exact hy (by rw [← Subtype.ext this]; exact hwU)
      have hy'' : (y : M) ∉ Causal.imageOpens U := fun h' => hy (Causal.val_mem_imageOpens.1 h')
      exact ⟨⟨fun h' => absurd (C.le_mem_right h') hy'', fun h' => absurd (D.le_mem_right h') hy'⟩,
        ⟨fun h' => absurd (C.lt_mem_right h') hy'', fun h' => absurd (D.lt_mem_right h') hy'⟩⟩
  · have hx' : e x ∉ Causal.chartImage e (Causal.imageOpens U) := by
      rintro ⟨z, ⟨hz, hzU⟩, hzx⟩
      obtain ⟨w, hwU, rfl⟩ := hzU
      have : (w : M) = x := e.injOn hz (hW x.2) hzx
      exact hx (by rw [← Subtype.ext this]; exact hwU)
    have hx'' : (x : M) ∉ Causal.imageOpens U := fun h' => hx (Causal.val_mem_imageOpens.1 h')
    exact ⟨⟨fun h' => absurd (C.le_mem_left h') hx'', fun h' => absurd (D.le_mem_left h') hx'⟩,
      ⟨fun h' => absurd (C.lt_mem_left h') hx'', fun h' => absurd (D.lt_mem_left h') hx'⟩⟩

end ChartRestrict

/-! ## 2. A static domain inside the target of a static chart isomorphism -/

section StaticChart

variable {M : Type*} [TopologicalSpace M] {X : Type*} [MetricSpace X] [Causal.GeodesicSpace X]
  {C : Causal.Causality M} {e : OpenPartialHomeomorph M (ℝ × X)}

/-- **The causal inputs of a static domain read through a static chart**: if `e` is a chart
isomorphism onto `staticCausality X` and the static domain `W = {-g < t < f}`, `f, g` 1-Lipschitz
with compact superlevel sets, lies in its target, then the Causality restricted to `e⁻¹(W)`, on
the subtype, is causal, globally hyperbolic, Tarentin and push-up. -/
theorem staticChartDomain_causalInputs (he : Causal.ChartIso C (Causal.staticCausality X) e)
    {g f : X → ℝ} (hg : LipschitzWith 1 g) (hf : LipschitzWith 1 f)
    (hW : (staticDomain g f hg.continuous hf.continuous : Set (ℝ × X)) ⊆ e.target)
    (hcg : ∀ c : ℝ, 0 < c → IsCompact {x | c ≤ g x})
    (hcf : ∀ c : ℝ, 0 < c → IsCompact {x | c ≤ f x}) :
    let D := (C.restrict (chartPreimage e (staticDomain g f hg.continuous hf.continuous))).toSubtype
    D.IsCausal ∧ D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp := by
  intro D
  have hiso := isCausalIso_restrict_of_chartIso he (chartPreimage_le_chartSource _)
    (image_chartPreimage hW)
  obtain ⟨hG, hT, hP⟩ := StaticDomainCausal.staticDomain_causalInputs hg hf hcg hcf
  exact ⟨hiso.isCausal_iff.2 (isCausal_restrict_toSubtype Causal.staticCausality.isCausal _),
    hiso.globallyHyperbolic_iff.2 hG, hiso.tarentin_iff.2 hT, hiso.pushUp_iff.2 hP⟩

/-- **The slice `t = 0` of a symmetric static domain, read through a static chart**, is a
lean-causal Cauchy surface of the restricted Causality on the subtype, acausal and achronal;
`f` 1-Lipschitz with complete superlevel sets. -/
theorem staticChartDomain_isCauchySurface (he : Causal.ChartIso C (Causal.staticCausality X) e)
    {f : X → ℝ} (hf : LipschitzWith 1 f)
    (hW : (staticDomain f f hf.continuous hf.continuous : Set (ℝ × X)) ⊆ e.target)
    (hcf : ∀ c : ℝ, 0 < c → _root_.IsComplete {x | c ≤ f x}) :
    let D := (C.restrict (chartPreimage e (staticDomain f f hf.continuous hf.continuous))).toSubtype
    let T : Set (chartPreimage e (staticDomain f f hf.continuous hf.continuous)) :=
      {y | (e y).1 = 0}
    D.IsCauchySurface T ∧ D.IsAcausal T ∧ D.IsAchronal T := by
  intro D T
  have hiso := isCausalIso_restrict_of_chartIso he (chartPreimage_le_chartSource _)
    (image_chartPreimage hW)
  have hS : ((Causal.staticCausality X).restrict
      (staticDomain f f hf.continuous hf.continuous)).toSubtype.IsCauchySurface
      {p : staticDomain f f hf.continuous hf.continuous | (p : ℝ × X).1 = 0} := by
    rw [isCauchySurface_restrict_toSubtype_iff]
    have himg : Subtype.val ''
        {p : staticDomain f f hf.continuous hf.continuous | (p : ℝ × X).1 = 0} =
        {p : ℝ × X | p.1 = 0} ∩ (staticDomain f f hf.continuous hf.continuous : Set (ℝ × X)) := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨hp, p.2⟩
      · rintro ⟨hq, hqW⟩
        exact ⟨⟨q, hqW⟩, hq, rfl⟩
    rw [himg, isCauchySurfaceOn_inter_iff]
    exact isCauchySurfaceOn_staticDomain_self hf hcf
  have hinj : ∀ x y : chartPreimage e (staticDomain f f hf.continuous hf.continuous),
      e x = e y → x = y := fun x y hxy => Subtype.ext (e.injOn x.2.1 y.2.1 hxy)
  refine ⟨hiso.isCauchySurface_preimage_iff.1 hS, ?_, ?_⟩
  · intro x hx y hy hxy
    have h1 := hiso.le_top_iff.1 hxy
    exact hinj x y ((staticCausality_slice_acausal_achronal (Causal.imageOpens ⊤) 0
      (p := e x) (q := e y) hx hy).1 h1)
  · intro x hx y hy hxy
    have h1 := hiso.lt_top_iff.1 hxy
    exact (staticCausality_slice_acausal_achronal (Causal.imageOpens ⊤) 0
      (p := e x) (q := e y) hx hy).2 h1

end StaticChart

/-! ## 3. The static diamond `D_c = {|t| < c − d(apex, x)}` of `ℝ × H_α` -/

section Diamond

variable {α : ℝ}

/-- **The static diamond** `D_c = {(t, x) | |t| < c − d(apex, x)}` of `ℝ × H_α`: the static
diamond `GX.StaticGraph.staticDiamond` about `(0, apex)` of radius `c`. -/
def sphDiamond (α c : ℝ) : Opens (ℝ × SphHemiCone α) :=
  StaticGraph.staticDiamond SphHemiCone.apex 0 c

theorem mem_sphDiamond {c : ℝ} {p : ℝ × SphHemiCone α} :
    p ∈ sphDiamond α c ↔ |p.1| < c - SphHemiCone.rad p.2 := by
  rw [sphDiamond, StaticGraph.mem_staticDiamond, sub_zero]
  rfl

/-- **`D_c` is the symmetric static domain of `c − rad`** (`= c − d(apex, ·)`, 1-Lipschitz by
`GX.StaticGraph.lipschitzWith_diamondBound`). -/
theorem sphDiamond_eq_staticDomain (c : ℝ) :
    sphDiamond α c = staticDomain _ _ (StaticGraph.lipschitzWith_diamondBound
      (SphHemiCone.apex : SphHemiCone α) c).continuous
      (StaticGraph.lipschitzWith_diamondBound (SphHemiCone.apex : SphHemiCone α) c).continuous := by
  ext p
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_sphDiamond, mem_staticDomain_self_iff]
  rfl

/-- The vertex `(0, apex)` lies in `D_c` for `c > 0`. -/
theorem zero_apex_mem_sphDiamond {c : ℝ} (hc : 0 < c) :
    ((0 : ℝ), (SphHemiCone.apex : SphHemiCone α)) ∈ sphDiamond α c := by
  rw [mem_sphDiamond]
  simp only [abs_zero, SphHemiCone.rad, dist_self, sub_zero]
  exact hc

/-- **The superlevel sets of `c − rad` are compact** for `c ≤ π/2`. -/
theorem SphHemiCone.isCompact_superlevel_sub_rad [Fact (0 < α)] {c : ℝ} (hc : c ≤ Real.pi / 2)
    {c' : ℝ} (hc' : 0 < c') : IsCompact {x : SphHemiCone α | c' ≤ c - SphHemiCone.rad x} := by
  have h := SphHemiCone.isCompact_superlevel_timeBound (α := α) (c := c' + (Real.pi / 2 - c))
    (by linarith)
  have heq : {x : SphHemiCone α | c' ≤ c - SphHemiCone.rad x} =
      {x : SphHemiCone α | c' + (Real.pi / 2 - c) ≤ Real.pi / 2 - SphHemiCone.rad x} := by
    ext x
    simp only [mem_setOf_eq]
    constructor <;> intro hx <;> linarith
  rw [heq]
  exact h

/-- `D_c` lies in the ball of radius `c` about `(0, apex)` (product metric). -/
theorem sphDiamond_subset_ball (c : ℝ) :
    (sphDiamond α c : Set (ℝ × SphHemiCone α)) ⊆ Metric.ball (0, SphHemiCone.apex) c := by
  intro p hp
  have hp' : |p.1| < c - SphHemiCone.rad p.2 := mem_sphDiamond.1 hp
  have h0 := abs_nonneg p.1
  have hr := SphHemiCone.rad_nonneg p.2
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, dist_comm]
  exact ⟨by linarith, by unfold SphHemiCone.rad at hp'; linarith⟩

/-- **A small diamond lies in every open neighbourhood of `(0, apex)`.** -/
theorem exists_sphDiamond_subset {V : Set (ℝ × SphHemiCone α)} (hV : IsOpen V)
    (h0 : ((0 : ℝ), (SphHemiCone.apex : SphHemiCone α)) ∈ V) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ Real.pi / 2 ∧ ∀ c, c ≤ c₀ → (sphDiamond α c : Set _) ⊆ V := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV _ h0
  refine ⟨min δ (Real.pi / 2), lt_min hδ (by positivity), min_le_right _ _, fun c hc => ?_⟩
  refine (sphDiamond_subset_ball c).trans ((Metric.ball_subset_ball ?_).trans hball)
  exact hc.trans (min_le_left _ _)

/-- **`D_c` is preconnected**: every point is joined to `(0, apex)` by a vertical segment and a
geodesic of the slice `t = 0` through the apex. -/
theorem isPreconnected_sphDiamond [Fact (0 < α)] (c : ℝ) :
    IsPreconnected (sphDiamond α c : Set (ℝ × SphHemiCone α)) := by
  refine isPreconnected_of_forall ((0 : ℝ), (SphHemiCone.apex : SphHemiCone α)) fun p hp => ?_
  have hp' : |p.1| < c - SphHemiCone.rad p.2 := mem_sphDiamond.1 hp
  obtain ⟨γ, hγ0, hγ1, hγ⟩ :=
    Causal.GeodesicSpace.exists_geodesic (SphHemiCone.apex : SphHemiCone α) p.2
  set d := dist (SphHemiCone.apex : SphHemiCone α) p.2 with hd
  have hd0 : 0 ≤ d := dist_nonneg
  have hγc : ContinuousOn γ (Icc 0 1) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal d)
      fun s hs s' hs' => ?_).continuousOn
    rw [hγ s hs s' hs', Real.coe_toNNReal _ hd0, Real.dist_eq, mul_comm]
  have hrad : ∀ s ∈ Icc (0 : ℝ) 1, SphHemiCone.rad (γ s) ≤ SphHemiCone.rad p.2 := by
    intro s hs
    have h := hγ 0 ⟨le_rfl, zero_le_one⟩ s hs
    rw [hγ0] at h
    show dist _ _ ≤ d
    rw [h, zero_sub, abs_neg, abs_of_nonneg hs.1]
    nlinarith [hs.2]
  have h1 : IsPreconnected ((fun s => ((0 : ℝ), γ s)) '' Icc 0 1) :=
    isPreconnected_Icc.image _ (continuousOn_const.prodMk hγc)
  have h2 : IsPreconnected ((fun s : ℝ => (s * p.1, p.2)) '' Icc 0 1) :=
    isPreconnected_Icc.image _
      ((continuous_id.mul continuous_const).prodMk continuous_const).continuousOn
  have hm0 : ((0 : ℝ), (SphHemiCone.apex : SphHemiCone α)) ∈
      (fun s => ((0 : ℝ), γ s)) '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hγ0]⟩
  have hmp : p ∈ (fun s : ℝ => (s * p.1, p.2)) '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hm1 : ((0 : ℝ), p.2) ∈ (fun s => ((0 : ℝ), γ s)) '' Icc 0 1 :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [hγ1]⟩
  have hm2 : ((0 : ℝ), p.2) ∈ (fun s : ℝ => (s * p.1, p.2)) '' Icc 0 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  refine ⟨_ ∪ _, ?_, Or.inl hm0, Or.inr hmp, h1.union ((0 : ℝ), p.2) hm1 hm2 h2⟩
  rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) <;> refine mem_sphDiamond.2 ?_
  · have := hrad s hs
    have := abs_nonneg p.1
    simp only [abs_zero]
    linarith
  · have : |s * p.1| ≤ |p.1| := by
      rw [abs_mul, abs_of_nonneg hs.1]
      nlinarith [abs_nonneg p.1, hs.2]
    exact lt_of_le_of_lt this hp'

end Diamond

/-! ## 4. The diamond domain of a static chart of a particle structure -/

section Particle

open SingularChartStructure

variable {N : Type} [TopologicalSpace N] {A : SingularKStructure (-1) N} {α : ℝ} [Fact (0 < α)]
  {e : OpenPartialHomeomorph N (ℝ × SphHemiCone α)}

/-- **The static diamond domain** `M_c = e⁻¹(D_c)` of a static chart `e`, an open set of `N`. -/
abbrev diamondDomain (e : OpenPartialHomeomorph N (ℝ × SphHemiCone α)) (c : ℝ) : Opens N :=
  chartPreimage e (sphDiamond α c)

/-- **The slice `t = 0` of the diamond domain.** -/
def diamondSlice (e : OpenPartialHomeomorph N (ℝ × SphHemiCone α)) (c : ℝ) :
    Set (diamondDomain e c) :=
  {y | (e y).1 = 0}

/-- **The diamond domain is causal, globally hyperbolic, Tarentin and push-up, with the slice
`t = 0` a lean-causal Cauchy surface, acausal and achronal**, for every Causality `C'` of `N`
for which `e` is a chart isomorphism onto `staticCausality H_α`; `c ≤ π/2`, `D_c` in the
target (no lower bound on `c`: for `c ≤ 0`, `D_c` is empty). -/
theorem diamondDomain_causal {C' : Causal.Causality N}
    (he : Causal.ChartIso C' (Causal.staticCausality (SphHemiCone α)) e) {c : ℝ}
    (hc : c ≤ Real.pi / 2) (hD : (sphDiamond α c : Set (ℝ × SphHemiCone α)) ⊆ e.target) :
    let D := (C'.restrict (diamondDomain e c)).toSubtype
    D.IsCausal ∧ D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp ∧
      D.IsCauchySurface (diamondSlice e c) ∧ D.IsAcausal (diamondSlice e c) ∧
      D.IsAchronal (diamondSlice e c) := by
  have hf := StaticGraph.lipschitzWith_diamondBound (SphHemiCone.apex : SphHemiCone α) c
  -- read `D_c` as the symmetric static domain of `c − rad`
  have key : ∀ W : Opens (ℝ × SphHemiCone α),
      W = staticDomain _ _ hf.continuous hf.continuous → (W : Set (ℝ × SphHemiCone α)) ⊆ e.target →
      let D := (C'.restrict (chartPreimage e W)).toSubtype
      D.IsCausal ∧ D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp ∧
        D.IsCauchySurface {y | (e y).1 = 0} ∧ D.IsAcausal {y | (e y).1 = 0} ∧
        D.IsAchronal {y | (e y).1 = 0} := by
    rintro W rfl hW
    obtain ⟨h1, h2, h3, h4⟩ := staticChartDomain_causalInputs he hf hf hW
      (fun _ h => SphHemiCone.isCompact_superlevel_sub_rad hc h)
      (fun _ h => SphHemiCone.isCompact_superlevel_sub_rad hc h)
    obtain ⟨h5, h6, h7⟩ := staticChartDomain_isCauchySurface he hf hW
      (fun _ h => (SphHemiCone.isCompact_superlevel_sub_rad hc h).isComplete)
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact key _ (sphDiamond_eq_staticDomain c) hD

/-- **The diamond domain is connected** (`0 < c`, `D_c` in the target). -/
theorem diamondDomain_connectedSpace {c : ℝ} (hc : 0 < c)
    (hD : (sphDiamond α c : Set (ℝ × SphHemiCone α)) ⊆ e.target) :
    ConnectedSpace (diamondDomain e c) := by
  have hh := e.homeomorphOfImageSubsetSource (s := (diamondDomain e c : Set N))
    (t := (sphDiamond α c : Set (ℝ × SphHemiCone α))) (chartPreimage_le_chartSource _)
    (image_chartPreimage hD)
  haveI : ConnectedSpace (sphDiamond α c : Set (ℝ × SphHemiCone α)) :=
    isConnected_iff_connectedSpace.1 ⟨⟨_, zero_apex_mem_sphDiamond hc⟩, isPreconnected_sphDiamond c⟩
  exact hh.symm.surjective.connectedSpace hh.symm.continuous

omit [Fact (0 < α)] in
/-- **The diamond domain meets the singular set** when `e` reads the singular points of its
source as `ℝ × {apex}`: the preimage of `(0, apex)` is singular. -/
theorem diamondDomain_sing_nonempty
    (hsing : ∀ y ∈ e.source, (e y).2 = SphHemiCone.apex ↔ y ∈ A.sing) {c : ℝ} (hc : 0 < c)
    (hD : (sphDiamond α c : Set (ℝ × SphHemiCone α)) ⊆ e.target) :
    (A.restrictOpens (diamondDomain e c)).sing.Nonempty := by
  have h0 := hD (zero_apex_mem_sphDiamond hc)
  have hy0 := e.map_target h0
  have hey : e (e.symm ((0 : ℝ), SphHemiCone.apex)) = ((0 : ℝ), SphHemiCone.apex) := e.right_inv h0
  refine ⟨⟨e.symm ((0 : ℝ), SphHemiCone.apex), hy0, ?_⟩, ?_⟩
  · show e (e.symm ((0 : ℝ), SphHemiCone.apex)) ∈ (sphDiamond α c : Set _)
    rw [hey]
    exact zero_apex_mem_sphDiamond hc
  · rw [restrictOpens_sing]
    exact (hsing _ hy0).1 (by rw [hey])

/-- **The diamond domain of a static chart is Hausdorff and second countable**, with no hypothesis
on the ambient space: it is homeomorphic, through `e`, to `D_c ⊆ ℝ × H_α` (`H_α` σ-compact,
`SphHemiCone.instSigmaCompactSpace`). -/
theorem diamondDomain_t2Space_secondCountable {c : ℝ}
    (hD : (sphDiamond α c : Set (ℝ × SphHemiCone α)) ⊆ e.target) :
    T2Space (diamondDomain e c) ∧ SecondCountableTopology (diamondDomain e c) := by
  have hh := e.homeomorphOfImageSubsetSource (s := (diamondDomain e c : Set N))
    (t := (sphDiamond α c : Set (ℝ × SphHemiCone α))) (chartPreimage_le_chartSource _)
    (image_chartPreimage hD)
  exact ⟨hh.isEmbedding.t2Space, hh.isEmbedding.secondCountableTopology⟩

/-- **The diamond domain of a static chart of a particle structure is a globally hyperbolic
particle structure with a singular point** (N42 § 2): for `B = A.restrictOpens M_c` and every
Causality `C'` of record for `A`, `D = (C'.restrict M_c).toSubtype`: `(M_c, B, D)` is in
DEC-279's class `causalExtensionTargets`, `M_c` is connected, `B.sing` is non-empty, `D` is
globally hyperbolic, Tarentin, push-up, with the slice `t = 0` a lean-causal Cauchy surface,
acausal and achronal, and `D` has the conclusion of (K) (both slabs compact for every Cauchy
surface). -/
theorem diamondDomain_isGHParticle (hA : A.IsParticleStructure)
    (hiso : ∀ C' : Causal.Causality N, C'.toPrecausality = A.precausality →
      Causal.ChartIso C' (Causal.staticCausality (SphHemiCone α)) e)
    (hsing : ∀ y ∈ e.source, (e y).2 = SphHemiCone.apex ↔ y ∈ A.sing) {c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ Real.pi / 2) (hD : (sphDiamond α c : Set (ℝ × SphHemiCone α)) ⊆ e.target) :
    (A.restrictOpens (diamondDomain e c)).IsParticleStructure ∧
      ConnectedSpace (diamondDomain e c) ∧ (A.restrictOpens (diamondDomain e c)).sing.Nonempty ∧
      ∀ C' : Causal.Causality N, C'.toPrecausality = A.precausality →
        let D := (C'.restrict (diamondDomain e c)).toSubtype
        causalExtensionTargets (diamondDomain e c) (A.restrictOpens (diamondDomain e c)) D ∧
          D.toPrecausality = (A.restrictOpens (diamondDomain e c)).precausality ∧
          D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp ∧
          D.IsCauchySurface (diamondSlice e c) ∧ D.IsAcausal (diamondSlice e c) ∧
          D.IsAchronal (diamondSlice e c) ∧
          ∀ T : Set (diamondDomain e c), D.IsCauchySurface T →
            (∀ x, IsCompact (D.Jplus ⊤ T ∩ D.Jminus ⊤ {x})) ∧
              ∀ x, IsCompact (D.Jminus ⊤ T ∩ D.Jplus ⊤ {x}) := by
  have hB : (A.restrictOpens (diamondDomain e c)).IsParticleStructure := hA.restrictOpens
  obtain ⟨hT2, hSC⟩ := diamondDomain_t2Space_secondCountable hD
  refine ⟨hB, diamondDomain_connectedSpace hc0 hD, diamondDomain_sing_nonempty hsing hc0 hD,
    fun C' hC' => ?_⟩
  intro D
  have hD' : D.toPrecausality = (A.restrictOpens (diamondDomain e c)).precausality :=
    toPrecausality_restrict_toSubtype hC'
  obtain ⟨hcaus, hG, hT, hP, hS, hac, hach⟩ := diamondDomain_causal (hiso C' hC') hc hD
  exact ⟨⟨⟨hT2, hSC, hB⟩, hcaus⟩, hD', hG, hT, hP, hS, hac, hach,
    (hB.causalInputs_of_levin hD' hG hT hP).2.2.2⟩

/-- **The instance of `GX.Lorentz.LineInextensible` (iv) and `GX.Lorentz.GerochLines` (i)–(iii)
with a non-empty singular set**: on the diamond domain, the slice `t = 0` is a Cauchy surface of
the Causality of record `adsParticleCausality`; each component of the singular set meets it in
exactly one point, the singular points of the slice are discrete in it and countable; the
singular set is Lindelöf, the domain second countable, and second countable iff the slice is. -/
theorem diamondDomain_lines_instance (hA : A.IsParticleStructure)
    (hiso : ∀ C' : Causal.Causality N, C'.toPrecausality = A.precausality →
      Causal.ChartIso C' (Causal.staticCausality (SphHemiCone α)) e)
    (hsing : ∀ y ∈ e.source, (e y).2 = SphHemiCone.apex ↔ y ∈ A.sing) {c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ Real.pi / 2) (hD : (sphDiamond α c : Set (ℝ × SphHemiCone α)) ⊆ e.target) :
    ∃ hB : (A.restrictOpens (diamondDomain e c)).IsParticleStructure,
      ((A.restrictOpens (diamondDomain e c)).adsParticleCausality hB).IsCauchySurface
        (diamondSlice e c) ∧
      (A.restrictOpens (diamondDomain e c)).sing.Nonempty ∧
      (∀ p ∈ (A.restrictOpens (diamondDomain e c)).sing,
        ∃! x, x ∈ connectedComponentIn (A.restrictOpens (diamondDomain e c)).sing p ∩
          diamondSlice e c) ∧
      DiscreteTopology ((Subtype.val : diamondSlice e c → diamondDomain e c) ⁻¹'
        (A.restrictOpens (diamondDomain e c)).sing) ∧
      ((A.restrictOpens (diamondDomain e c)).sing ∩ diamondSlice e c).Countable ∧
      IsLindelof (A.restrictOpens (diamondDomain e c)).sing ∧
      SecondCountableTopology (diamondDomain e c) ∧
      (SecondCountableTopology (diamondDomain e c) ↔
        SecondCountableTopology (diamondSlice e c)) := by
  have hB : (A.restrictOpens (diamondDomain e c)).IsParticleStructure := hA.restrictOpens
  haveI := diamondDomain_connectedSpace hc0 hD
  obtain ⟨hT2, hSC⟩ := diamondDomain_t2Space_secondCountable hD
  have hrec : (A.restrictOpens (diamondDomain e c)).adsParticleCausality hB =
      ((A.adsParticleCausality hA).restrict (diamondDomain e c)).toSubtype :=
    causality_eq_of_toPrecausality_eq
      ((toPrecausality_restrict_toSubtype (A.adsParticleCausality_toPrecausality hA)).symm)
  have hS : ((A.restrictOpens (diamondDomain e c)).adsParticleCausality hB).IsCauchySurface
      (diamondSlice e c) := by
    rw [hrec]
    exact (diamondDomain_causal (hiso _ (A.adsParticleCausality_toPrecausality hA)) hc hD).2.2.2.2.1
  exact ⟨hB, hS, diamondDomain_sing_nonempty hsing hc0 hD,
    fun p hp => hB.existsUnique_mem_component_inter hS hp, hB.discreteTopology_sing_inter hS,
    hB.countable_sing_inter hS, hB.isLindelof_sing_of_isCauchySurface hS, hSC,
    hB.secondCountableTopology_iff_of_isCauchySurface hS⟩

end Particle

/-! ## 5. At the vertex of `e(𝔢(L))` -/

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable {Δ : C.DevData}

namespace PushAngle

open SingularChartStructure

/-- **A static diamond about the vertex of `e(𝔢(L))` is a globally hyperbolic particle structure
at `κ = −1` with a singular line** (N42 § 2, the target's statement). For angle data `A` of a
time-like line, there are a radius `ε > 0`, the static chart `e` of `exists_lineStaticChartIso`
(source `Susp.ball ε`, a `Causal.ChartIso` from every Causality of record onto
`staticCausality H_α`, `α = C.coneAngle`) and `c₀ > 0` such that, for every `0 < c ≤ c₀`, the
diamond `D_c` lies in `e.target` and `M_c = e⁻¹(D_c)` carries the conclusions of
`diamondDomain_isGHParticle` for `B = (Δ.liftedSusp.kSuspStructure (−1)).restrictOpens M_c`. -/
theorem exists_staticParticleDomain (A : Δ.PushAngle) :
    haveI := A.fact_coneAngle_pos
    ∃ ε : NNReal, 0 < ε ∧ ∃ e : OpenPartialHomeomorph (Susp (BiSusp L))
        (ℝ × SphHemiCone C.coneAngle), e.source = Susp.ball ε ∧
      (∀ C' : Causal.Causality (Susp (BiSusp L)),
        C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality →
          Causal.ChartIso C' (Causal.staticCausality (SphHemiCone C.coneAngle)) e) ∧
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
        (sphDiamond C.coneAngle c : Set (ℝ × SphHemiCone C.coneAngle)) ⊆ e.target ∧
        let B := (Δ.liftedSusp.kSuspStructure (-1)).restrictOpens (diamondDomain e c)
        B.IsParticleStructure ∧ ConnectedSpace (diamondDomain e c) ∧ B.sing.Nonempty ∧
        ∀ C' : Causal.Causality (Susp (BiSusp L)),
          C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality →
          let D := (C'.restrict (diamondDomain e c)).toSubtype
          causalExtensionTargets (diamondDomain e c) B D ∧ D.toPrecausality = B.precausality ∧
            D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp ∧
            D.IsCauchySurface (diamondSlice e c) ∧ D.IsAcausal (diamondSlice e c) ∧
            D.IsAchronal (diamondSlice e c) ∧
            ∀ T : Set (diamondDomain e c), D.IsCauchySurface T →
              (∀ x, IsCompact (D.Jplus ⊤ T ∩ D.Jminus ⊤ {x})) ∧
                ∀ x, IsCompact (D.Jminus ⊤ T ∩ D.Jplus ⊤ {x}) := by
  haveI := A.fact_coneAngle_pos
  obtain ⟨ε₀, hε₀, hgood⟩ := A.exists_lineStaticChartIso
  obtain ⟨e, hsrc, htgt, h0, -, -, hsing, -, hiso⟩ := hgood ε₀ hε₀ le_rfl
  obtain ⟨c₀, hc₀, hc₀π, hsub⟩ := exists_sphDiamond_subset htgt h0
  refine ⟨ε₀, hε₀, e, hsrc, hiso, c₀, hc₀, fun c hc hcc => ?_⟩
  have hD := hsub c hcc
  have hsing' : ∀ y ∈ e.source,
      (e y).2 = SphHemiCone.apex ↔ y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing :=
    fun y hy => hsing (-1) y (hsrc ▸ hy)
  exact ⟨hD, diamondDomain_isGHParticle (Δ.isParticleStructure (-1) A.minkQ_pt_neg) hiso hsing'
    hc (hcc.trans hc₀π) hD⟩

end PushAngle

end GammaLinkCircle.DevData

open SingularChartStructure in
/-- **Instance**: the elliptic circle of cone angle `π`. At the vertex of its model `e(𝔢(L))` at
`κ = −1`, an open set `M` with a non-empty singular set on which the restricted structure is a
particle structure, `M` T2, second countable and connected, and its Causality of record
`adsParticleCausality` globally hyperbolic with a lean-causal Cauchy surface `T`; so the
hypotheses of `LineInextensible` (iv) and `GerochLines` (i)–(iii) hold with `A.sing ≠ ∅`, and
their conclusions with them. -/
theorem exists_staticParticleDomain_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.coneAngle = Real.pi ∧
      ∃ (M : Opens (Susp (BiSusp L))) (T : Set M)
        (hB : ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).IsParticleStructure),
        T2Space M ∧ SecondCountableTopology M ∧ ConnectedSpace M ∧
        ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).sing.Nonempty ∧
        (((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).adsParticleCausality
          hB).GloballyHyperbolic ∧
        (((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).adsParticleCausality
          hB).IsCauchySurface T ∧
        (∀ p ∈ ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).sing,
          ∃! x, x ∈ connectedComponentIn
            ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).sing p ∩ T) ∧
        IsLindelof ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).sing := by
  obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hpC ▸ minkQ_pole_neg
  obtain ⟨A⟩ := Δ.nonempty_pushAngle hp
  haveI := A.fact_coneAngle_pos
  obtain ⟨ε₀, hε₀, hgood⟩ := A.exists_lineStaticChartIso
  obtain ⟨e, hsrc, htgt, h0, -, -, hsing, -, hiso⟩ := hgood ε₀ hε₀ le_rfl
  obtain ⟨c₀, hc₀, hc₀π, hsub⟩ := exists_sphDiamond_subset htgt h0
  have hD := hsub c₀ le_rfl
  have hsing' : ∀ y ∈ e.source,
      (e y).2 = SphHemiCone.apex ↔ y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing :=
    fun y hy => hsing (-1) y (hsrc ▸ hy)
  have hA := Δ.isParticleStructure (-1) hp
  obtain ⟨hB, hS, hne, huniq, -, -, hlin, hsc, -⟩ :=
    diamondDomain_lines_instance hA hiso hsing' hc₀ hc₀π hD
  obtain ⟨-, hconn, -, hrest⟩ := diamondDomain_isGHParticle hA hiso hsing' hc₀ hc₀π hD
  have hrec : ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens
      (diamondDomain e c₀)).adsParticleCausality hB =
      (((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).restrict
        (diamondDomain e c₀)).toSubtype :=
    causality_eq_of_toPrecausality_eq
      ((toPrecausality_restrict_toSubtype
        ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality_toPrecausality hA)).symm)
  have hG := (hrest _ ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality_toPrecausality
    hA)).2.2.1
  exact ⟨L, inferInstance, C, Δ, hθ, diamondDomain e c₀, diamondSlice e c₀, hB,
    (diamondDomain_t2Space_secondCountable hD).1,
    hsc, hconn, hne, hrec ▸ hG, hS, huniq, hlin⟩

end GX
