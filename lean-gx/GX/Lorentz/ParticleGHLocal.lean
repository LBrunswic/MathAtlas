import GX.Lorentz.VertexStaticChart
import GX.Lorentz.ConeSliceRegular

/-!
# BBS § 6.5, toward global hyperbolicity for the Cauchy class: the local inputs of lean-causal's Geroch engine for a particle structure at κ = −1 (local compactness, metrizability, local causal closedness), through one static chart at every point

Target `T-bbs-s6-gh-local-inputs` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N40 § 3, with N36–N39; DEC-213, DEC-214, DEC-283, DEC-286). No ledger
label of its own, so nothing is marked. Imports the strict `GX.Lorentz.VertexStaticChart` and
`GX.Lorentz.ConeSliceRegular` only (lean-causal through them, DEC-33).

> | `LocallyCompactSpace`, `MetrizableSpace` | local: charts into `AdSCover 2` and into `ℝ × H_α`
> (`ConeSliceLine.locallyCompactSpace`); metrizable from T2, local compactness and second
> countability (Urysohn). **T-bbs-s6-gh-local-inputs** |
> | `LocallyCausallyClosed` | local. A small open diamond of `ℝ × X` is causally convex, so its
> `≤_U` is `≤_⊤ ∩ U × U`, closed (`le_top_iff`); a `ChartIso` carries it.
> **T-bbs-s6-gh-local-inputs**, in the unfolded form, because the definition is in the scaffold |
> (N40 § 3, **[r]**)

The engine's variables (lean-causal `scaffold/CausalScaffold/GerochEquiv.lean` l.587):
« `variable [SecondCountableTopology M] [LocallyCompactSpace M] [MetrizableSpace M]` »; its local
causal closedness (l.108–117): « `def IsCausallyClosedOn (U : Opens M) : Prop := closure {z : M × M
| C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆ {z : M × M | C.le U z.1 z.2}` » and « `def
LocallyCausallyClosed : Prop := ∀ p : M, ∃ U : Opens M, p ∈ U ∧ C.IsCausallyClosedOn U` ». Both
are scaffold definitions of lean-causal, which a strict lean-gx module may not import; they are
stated here verbatim, unfolded.

## Main declarations

* § 1 **Model-free.** `GX.locallyCompactSpace_of_forall_openPartialHomeomorph` (a space every
  point of which lies in the source of an open partial homeomorphism into some locally compact
  space is locally compact; no separation axiom); `GX.causallyClosedNear_of_chartIso` (the
  unfolded `IsCausallyClosedOn`, in arbitrarily small neighbourhoods, is carried back through a
  `Causal.ChartIso`).
* § 2 **The static model.** `GX.staticCausality_causallyClosedNear`: in `ℝ × X`, `X` any metric
  geodesic space, every neighbourhood of every point contains an open `U` (the open vertical
  diamond `{z | d(p₂, z₂) < ε − |z₁ − p₁|}`, causally convex by the triangle inequality) on which
  `≤_U` is closed in `U × U`.
* § 3 **One static chart at every point** (κ = −1, `A` a particle structure):
  `GX.AdSHemi.separableSpace`; `GX.SingularChartStructure.exists_separableStaticChartIso` (the one
  construction; T-gx-static-diamond-dedup moved it here from `GX.Lorentz.ParticleMeasures`) and
  its corollary `GX.SingularChartStructure.exists_staticChartIso` — every `x : M` lies in the
  source of an open partial homeomorphism `e : M → ℝ × X`, `X` a locally compact (and separable)
  metric geodesic space (`AdSHemi 2`
  at a regular point, through `exists_isIso_adsCover` and `isCausalIso_adsStaticHomeo`;
  `SphHemiCone α` at a singular point, through `IsParticleStructure` and `vertexStaticChartIso`),
  which is a `Causal.ChartIso` from every Causality of record onto `staticCausality X`.
* § 4 **The local inputs** (κ = −1, `A.IsParticleStructure`, every `C` with
  `C.toPrecausality = A.precausality`):
  `GX.SingularChartStructure.locallyCompactSpace_of_isParticleStructure` (no T2 hypothesis),
  `…metrizableSpace_of_isParticleStructure` (with `T2Space` and `SecondCountableTopology`),
  `…causallyClosedNear_of_isParticleStructure` (the unfolded `IsCausallyClosedOn` in every
  neighbourhood of every point), `…locallyCausallyClosed_of_isParticleStructure` (the unfolded
  `LocallyCausallyClosed`, verbatim).
* § 5 **Instance**: `GX.exists_particleGHLocal_instance` — the elliptic local model `e(𝔢(L))` of
  cone angle `π` at κ = −1 (`exists_elliptic_pi`, as in `exists_isMassiveParticleStructure`; singular set non-empty) is
  locally compact and its § 6 Causality `adsParticleCausality` is locally causally closed.

## Hypothesis checklist

| the target (roadmap, N40 § 3) | here |
|---|---|
| `A.IsParticleStructure`, `C.toPrecausality = A.precausality` | ✓ verbatim; no Hausdorff, countability or Cauchy hypothesis except where the target names one |
| (1) `LocallyCompactSpace M`, no T2 | ✓ `locallyCompactSpace_of_isParticleStructure` |
| (1) with `T2Space`, `SecondCountableTopology`: `MetrizableSpace M` | ✓ `metrizableSpace_of_isParticleStructure` |
| (2) every `x` has an open `U ∋ x` with `closure {z | C.le U z.1 z.2} ∩ U ×ˢ U ⊆ {z | C.le U z.1 z.2}` | ✓ `locallyCausallyClosed_of_isParticleStructure`; generalised: `U` inside any given neighbourhood (`causallyClosedNear_of_isParticleStructure`) |
| instance: the elliptic local model `e(𝔢(L))` | ✓ `exists_particleGHLocal_instance` |

## SCOPE (disclosed)

* **(a) Unfolded forms.** `IsCausallyClosedOn` and `LocallyCausallyClosed` are lean-causal scaffold
  definitions; the statements here are their bodies, verbatim. Once the engine is strict
  (T-ett-geroch-engine-strict) and pinned (T-gx-causal-pin-bump-geroch), each is the definition
  by `Iff.rfl`.
* **(b) Not here**: strong causality (global; from a Cauchy surface, `GX.Lorentz.CauchyGloballyHyperbolic`), push-up and
  Tarentin (T-bbs-s6-pushup), the Cauchy class (T-bbs-s6-k-cauchy-class).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports.
-/

noncomputable section

open Set Filter Topology Metric

universe u

namespace GX

/-! ## 1. Model-free -/

section ModelFree

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]

/-- **Local compactness from charts** (no separation axiom): if every point of `M` lies in the
source of an open partial homeomorphism into some locally compact space, `M` is locally compact.
A compact neighbourhood of `e x` inside the image of a neighbourhood pulls back by `e.symm`. -/
theorem locallyCompactSpace_of_forall_openPartialHomeomorph
    (h : ∀ x : M, ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : LocallyCompactSpace Z)
      (e : OpenPartialHomeomorph M Z), x ∈ e.source) :
    LocallyCompactSpace M := by
  refine ⟨fun x n hn => ?_⟩
  obtain ⟨Z, _, _, e, hx⟩ := h x
  have ht : e '' (n ∩ e.source) ∈ 𝓝 (e x) :=
    e.image_mem_nhds hx (inter_mem hn (e.open_source.mem_nhds hx))
  obtain ⟨K, hK, hKt, hKc⟩ := local_compact_nhds ht
  have hKT : K ⊆ e.target := fun w hw => by
    obtain ⟨a, ⟨-, has⟩, rfl⟩ := hKt hw
    exact e.map_source has
  refine ⟨e.symm '' K, ?_, ?_, hKc.image_of_continuousOn (e.continuousOn_symm.mono hKT)⟩
  · have := e.symm.image_mem_nhds (e.map_source hx) hK
    rwa [e.left_inv hx] at this
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a, ⟨ha, has⟩, rfl⟩ := hKt hw
    rw [e.left_inv has]
    exact ha

/-- **Local causal closedness is carried back through a chart isomorphism**: if every
neighbourhood of `e x` in `Y` contains an open `U'` on which `≤_{U'}` is closed in `U' × U'`, so
does every neighbourhood of `x` in `M`. -/
theorem causallyClosedNear_of_chartIso {C : Causal.Causality M} {D : Causal.Causality Y}
    {e : OpenPartialHomeomorph M Y} (he : Causal.ChartIso C D e) {x : M} (hx : x ∈ e.source)
    (hD : ∀ N ∈ 𝓝 (e x), ∃ U : TopologicalSpace.Opens Y, e x ∈ U ∧ (U : Set Y) ⊆ N ∧
      closure {z : Y × Y | D.le U z.1 z.2} ∩ ((U : Set Y) ×ˢ (U : Set Y)) ⊆
        {z : Y × Y | D.le U z.1 z.2}) :
    ∀ N ∈ 𝓝 x, ∃ U : TopologicalSpace.Opens M, x ∈ U ∧ (U : Set M) ⊆ N ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
        {z : M × M | C.le U z.1 z.2} := by
  intro N hN
  have hNe : e '' (N ∩ e.source) ∈ 𝓝 (e x) :=
    e.image_mem_nhds hx (inter_mem hN (e.open_source.mem_nhds hx))
  obtain ⟨U', hxU', hU'N, hcl⟩ := hD _ hNe
  have hU'T : (U' : Set Y) ⊆ e.target := fun w hw => by
    obtain ⟨a, ⟨-, has⟩, rfl⟩ := hU'N hw
    exact e.map_source has
  let V : TopologicalSpace.Opens M := ⟨e.source ∩ e ⁻¹' U', e.isOpen_inter_preimage U'.isOpen⟩
  have hVs : V ≤ Causal.chartSource e := fun a ha => ha.1
  have himg : Causal.chartImage e V = U' := by
    apply SetLike.coe_injective
    rw [Causal.coe_chartImage]
    ext w
    constructor
    · rintro ⟨a, ⟨-, -, ha⟩, rfl⟩
      exact ha
    · intro hw
      have hwT := hU'T hw
      refine ⟨e.symm w, ⟨e.map_target hwT, e.map_target hwT, ?_⟩, e.right_inv hwT⟩
      show e (e.symm w) ∈ U'
      rw [e.right_inv hwT]
      exact hw
  have hrel : ∀ a ∈ V, ∀ b ∈ V, (C.le V a b ↔ D.le U' (e a) (e b)) := fun a ha b hb => by
    rw [← himg]
    exact (he V hVs a ha b hb).1
  refine ⟨V, ⟨hx, hxU'⟩, fun a ha => ?_, ?_⟩
  · obtain ⟨b, ⟨hbN, hbs⟩, hb⟩ := hU'N ha.2
    rw [← e.injOn hbs ha.1 hb]
    exact hbN
  · rintro ⟨a, b⟩ ⟨hcl', ha, hb⟩
    have hf : ContinuousAt (Prod.map e e) (a, b) :=
      (e.continuousAt ha.1).prodMap (e.continuousAt hb.1)
    have h2 : Prod.map e e '' {z : M × M | C.le V z.1 z.2} ⊆ {z : Y × Y | D.le U' z.1 z.2} := by
      rintro _ ⟨⟨c, d⟩, hcd, rfl⟩
      exact (hrel c (C.le_mem_left hcd) d (C.le_mem_right hcd)).1 hcd
    have h3 : (e a, e b) ∈ {z : Y × Y | D.le U' z.1 z.2} :=
      hcl ⟨closure_mono h2 (mem_closure_image hf hcl'), ha.2, hb.2⟩
    exact (hrel a ha b hb).2 h3

end ModelFree

/-! ## 2. The static model -/

section Static

variable {X : Type*} [MetricSpace X] [Causal.GeodesicSpace X]

/-- **Static spacetimes are causally closed in small open diamonds**: in `ℝ × X`, `X` a metric
geodesic space, every neighbourhood of `p` contains an open `U ∋ p` on which `≤_U` is closed in
`U × U`. -/
theorem staticCausality_causallyClosedNear (p : ℝ × X) :
    ∀ N ∈ 𝓝 p, ∃ U : TopologicalSpace.Opens (ℝ × X), p ∈ U ∧ (U : Set (ℝ × X)) ⊆ N ∧
      closure {z : (ℝ × X) × (ℝ × X) | (Causal.staticCausality X).le U z.1 z.2} ∩
          ((U : Set (ℝ × X)) ×ˢ (U : Set (ℝ × X))) ⊆
        {z : (ℝ × X) × (ℝ × X) | (Causal.staticCausality X).le U z.1 z.2} := by
  intro N hN
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  have hUo : IsOpen {z : ℝ × X | dist p.2 z.2 < z.1 - p.1 + ε ∧ dist p.2 z.2 < p.1 + ε - z.1} :=
    (isOpen_lt (continuous_const.dist continuous_snd)
        ((continuous_fst.sub continuous_const).add continuous_const)).inter
      (isOpen_lt (continuous_const.dist continuous_snd)
        ((continuous_const.add continuous_const).sub continuous_fst))
  let U : TopologicalSpace.Opens (ℝ × X) := ⟨_, hUo⟩
  have hconv : (Causal.staticCausality X).CausallyConvexIn (U : Set (ℝ × X)) ⊤ := by
    refine ⟨fun _ _ => trivial, fun a ha b hb z hz => ?_⟩
    obtain ⟨haz, hzb⟩ := Causal.Causality.mem_diamond.1 hz
    rw [Causal.staticCausality.le_top_iff] at haz hzb
    have h1 := dist_triangle p.2 a.2 z.2
    have h2 := dist_triangle p.2 b.2 z.2
    have h3 := dist_comm b.2 z.2
    obtain ⟨ha1, -⟩ := ha
    obtain ⟨-, hb2⟩ := hb
    exact ⟨by linarith, by linarith⟩
  refine ⟨U, ⟨by simp [hε], by simp [hε]⟩, fun z hz => hball ?_, ?_⟩
  · obtain ⟨hz1, hz2⟩ := hz
    have h0 := dist_nonneg (x := p.2) (y := z.2)
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, dist_comm]
    exact max_lt (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩) (by linarith)
  · rintro ⟨a, b⟩ ⟨hcl, ha, hb⟩
    have hsub : {z : (ℝ × X) × (ℝ × X) | (Causal.staticCausality X).le U z.1 z.2} ⊆
        {z | dist z.1.2 z.2.2 ≤ z.2.1 - z.1.1} := fun z hz =>
      Causal.staticCausality.le_top_iff.1 ((Causal.staticCausality X).le_mono le_top hz)
    have hclosed : IsClosed {z : (ℝ × X) × (ℝ × X) | dist z.1.2 z.2.2 ≤ z.2.1 - z.1.1} :=
      isClosed_le (continuous_fst.snd.dist continuous_snd.snd)
        (continuous_snd.fst.sub continuous_fst.fst)
    have h := (hclosed.closure_subset_iff.2 hsub) hcl
    exact Causal.Causality.le_of_causallyConvexIn Causal.staticCausality.causallyArcConnected
      hconv subset_rfl ha hb (Causal.staticCausality.le_top_iff.2 h)

end Static

/-! ## 3. One static chart at every point of a particle structure -/

/-- **The hemisphere `AdSHemi d` is separable**: the image of `ℝ^d` under the continuous surjection
`of`. (`SphHemiCone α` is separable by its σ-compactness instance,
`GX.SphHemiCone.instSigmaCompactSpace`.) -/
theorem AdSHemi.separableSpace (d : ℕ) : TopologicalSpace.SeparableSpace (AdSHemi d) :=
  (Function.Surjective.denseRange (f := AdSHemi.of (d := d)) fun y => ⟨y.coord, rfl⟩).separableSpace
    AdSHemi.continuous_of

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **A separable static chart at every point of a particle structure** (κ = −1): every `x` lies
in the source of an open partial homeomorphism `e : M → ℝ × X`, `X` a locally compact, separable
metric geodesic space (`SphHemiCone α` or `AdSHemi 2`), which is a `Causal.ChartIso` from every
Causality of record onto `staticCausality X`. -/
theorem exists_separableStaticChartIso (hA : A.IsParticleStructure) (x : M) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X) (_ : LocallyCompactSpace X)
      (_ : TopologicalSpace.SeparableSpace X) (e : OpenPartialHomeomorph M (ℝ × X)), x ∈ e.source ∧
      ∀ C : Causal.Causality M, C.toPrecausality = A.precausality →
        Causal.ChartIso C (Causal.staticCausality X) e := by
  by_cases hx : x ∈ A.sing
  · obtain ⟨L, _, C₀, Δ, ⟨φ, hyφ, hφO, hφ⟩, hp⟩ := hA x hx
    have hp' : Causal.Flat.minkQ (C₀.pt : Causal.Minkowski 2) < 0 := hp
    haveI : Fact (0 < C₀.coneAngle) := ⟨C₀.coneAngle_pos_of_timelike hp'⟩
    obtain ⟨e, hOe, he⟩ := vertexStaticChartIso L C₀ Δ hp'
    have hTL : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines := fun _ _ =>
      ⟨L, inferInstance, C₀, Δ, OpenPartialHomeomorph.refl _, trivial,
        SingularChartStructure.isIso_refl _, hp'⟩
    refine ⟨SphHemiCone C₀.coneAngle, inferInstance, inferInstance,
      SphHemiCone.locallyCompactSpace, inferInstance, φ.trans e, ⟨hyφ, hOe hφO⟩, fun C hC => ?_⟩
    exact E0.chartIso_trans
      (hφ.chartIso (D := (Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hTL) hC rfl)
      (he _ rfl)
  · obtain ⟨ψ, hxψ, -, hψ⟩ := exists_isIso_adsCover hx
    exact ⟨AdSHemi 2, inferInstance, inferInstance, inferInstance, AdSHemi.separableSpace 2,
      ψ.trans adsStaticHomeo.toOpenPartialHomeomorph, by simp [hxψ], fun C hC =>
        ChartIso.trans_isCausalIso (hψ.chartIso hC rfl) isCausalIso_adsStaticHomeo⟩

/-- **A static chart at every point of a particle structure** (κ = −1): every `x` lies in the
source of an open partial homeomorphism `e : M → ℝ × X`, `X` a locally compact metric geodesic
space, which is a `Causal.ChartIso` from every Causality of record onto `staticCausality X`
(`exists_separableStaticChartIso`, its separability forgotten). -/
theorem exists_staticChartIso (hA : A.IsParticleStructure) (x : M) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X) (_ : LocallyCompactSpace X)
      (e : OpenPartialHomeomorph M (ℝ × X)), x ∈ e.source ∧
      ∀ C : Causal.Causality M, C.toPrecausality = A.precausality →
        Causal.ChartIso C (Causal.staticCausality X) e := by
  obtain ⟨X, i₁, i₂, i₃, -, e, hx, he⟩ := exists_separableStaticChartIso hA x
  exact ⟨X, i₁, i₂, i₃, e, hx, he⟩

/-! ## 4. The local inputs of the Geroch engine -/

/-- **A particle structure is locally compact** (κ = −1; no Hausdorff hypothesis). -/
theorem locallyCompactSpace_of_isParticleStructure (hA : A.IsParticleStructure) :
    LocallyCompactSpace M := by
  refine locallyCompactSpace_of_forall_openPartialHomeomorph fun x => ?_
  obtain ⟨X, _, _, _, e, hx, -⟩ := exists_staticChartIso hA x
  exact ⟨ℝ × X, inferInstance, inferInstance, e, hx⟩

/-- **A Hausdorff second countable particle structure is metrizable** (κ = −1): regular from T2
and local compactness, then Urysohn. -/
theorem metrizableSpace_of_isParticleStructure [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) : TopologicalSpace.MetrizableSpace M := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable M

/-- **Local causal closedness in every neighbourhood** (κ = −1, every Causality of record): every
neighbourhood of every point contains an open `U` with `≤_U` closed in `U × U` (the unfolded
`IsCausallyClosedOn U` of lean-causal's `GerochEquiv`). -/
theorem causallyClosedNear_of_isParticleStructure (hA : A.IsParticleStructure)
    {C : Causal.Causality M} (hC : C.toPrecausality = A.precausality) (x : M) :
    ∀ N ∈ 𝓝 x, ∃ U : TopologicalSpace.Opens M, x ∈ U ∧ (U : Set M) ⊆ N ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
        {z : M × M | C.le U z.1 z.2} := by
  obtain ⟨X, _, _, _, e, hx, he⟩ := exists_staticChartIso hA x
  exact causallyClosedNear_of_chartIso (he C hC) hx (staticCausality_causallyClosedNear (e x))

/-- **Local causal closedness** (κ = −1, every Causality of record), the unfolded
`LocallyCausallyClosed` of lean-causal's `GerochEquiv` (l.116–117), verbatim. -/
theorem locallyCausallyClosed_of_isParticleStructure (hA : A.IsParticleStructure)
    {C : Causal.Causality M} (hC : C.toPrecausality = A.precausality) :
    ∀ p : M, ∃ U : TopologicalSpace.Opens M, p ∈ U ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
        {z : M × M | C.le U z.1 z.2} := by
  intro p
  obtain ⟨U, hpU, -, hU⟩ := causallyClosedNear_of_isParticleStructure hA hC p univ univ_mem
  exact ⟨U, hpU, hU⟩

end SingularChartStructure

/-! ## 5. Instance -/

/-- **Instance**: the elliptic local model `e(𝔢(L))` of cone angle `π` at κ = −1, a particle
structure with singular points, is locally compact; it is Hausdorff and second countable
(`t2Space_suspSusp`, `Susp.instSecondCountableTopology`), hence metrizable; and its § 6 Causality is
locally causally closed (unfolded). -/
theorem exists_particleGHLocal_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure),
      C.coneAngle = Real.pi ∧ (Δ.liftedSusp.kSuspStructure (-1)).sing.Nonempty ∧
      LocallyCompactSpace (Susp (BiSusp L)) ∧ T2Space (Susp (BiSusp L)) ∧
      SecondCountableTopology (Susp (BiSusp L)) ∧ TopologicalSpace.MetrizableSpace (Susp (BiSusp L)) ∧
      ∀ p : Susp (BiSusp L), ∃ U : TopologicalSpace.Opens (Susp (BiSusp L)), p ∈ U ∧
        closure {z : Susp (BiSusp L) × Susp (BiSusp L) |
            ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).le U z.1 z.2} ∩
            ((U : Set (Susp (BiSusp L))) ×ˢ (U : Set (Susp (BiSusp L)))) ⊆
          {z : Susp (BiSusp L) × Susp (BiSusp L) |
            ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).le U z.1 z.2} := by
  obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) < 0 := hpC ▸ minkQ_pole_neg
  haveI := C.nonempty
  have hP : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure := Δ.isParticleStructure (-1) hp
  have hys : singLine L 0 ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
    rw [Δ.kSuspStructure_sing_eq (-1)]; exact ⟨0, rfl⟩
  haveI := C.t2Space_suspSusp
  haveI := Δ.secondCountableTopology_geroch_sing hp
  exact ⟨L, inferInstance, C, Δ, hP, hθ, ⟨_, hys⟩,
    SingularChartStructure.locallyCompactSpace_of_isParticleStructure hP, inferInstance,
    inferInstance, SingularChartStructure.metrizableSpace_of_isParticleStructure hP,
    SingularChartStructure.locallyCausallyClosed_of_isParticleStructure hP
      (SingularChartStructure.adsParticleCausality_toPrecausality _ hP)⟩

end GX
