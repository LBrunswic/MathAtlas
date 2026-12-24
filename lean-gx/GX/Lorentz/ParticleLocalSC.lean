import GX.Lorentz.ParticleGHLocal

/-!
# BBS § 6.5, research, toward strong causality of the Cauchy class: arbitrarily small good open sets (locally causally closed and strongly causal as spacetimes) at every point of a particle structure at κ = −1, through one static chart, with no T2, countability or Cauchy hypothesis

Target `T-bbs-s6-particle-local-sc` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N41 § 6, with N40; DEC-213, DEC-214, DEC-283, DEC-286). No ledger label
of its own: **nothing is marked**. Imports the strict `GX.Lorentz.ParticleGHLocal` only
(lean-causal through it, DEC-33).

> At every point of a particle structure there are arbitrarily small such `W` [good: `≤_W`
> closed in `W × W` and `StronglyCausalOn W`]: `exists_staticChartIso` gives a static chart; a
> vertical diamond is causally convex (`staticCausality_causallyClosedNear`); the static model is
> strongly causal (`staticCausality.stronglyCausal`), and `StronglyCausalOn` crosses a
> `ChartIso`. (N41 § 6, **[r]**)

lean-causal's `StronglyCausalOn` and `LocallyStronglyCausal` (`Causal/DiamondConfinement.lean`
l.371–378: « `def StronglyCausalOn (W : Opens M) : Prop := ∀ p ∈ W, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧
C.CausallyConvexIn V W` », « `def LocallyStronglyCausal : Prop := ∀ p : M, ∃ W : Opens M, p ∈ W ∧
C.StronglyCausalOn W` ») live in a strict module of lean-causal that is **not built** at lean-gx's
pin (`DiamondConfinement.olean` is absent from `.lake/packages/Causal`); the statements here are
their bodies, verbatim, unfolded (as `ParticleCausalLocal` does for `TarentinOn`). Likewise the
closedness clause is the body of the scaffold `IsCausallyClosedOn` of `GerochEquiv` (l.108–113),
as in `ParticleGHLocal`.

## Main declarations

* § 1 **Model-free.** `GX.ParticleLocalSC.stronglyCausalOn_of_chartIso`: for a
  `Causal.ChartIso C D e` and an open `W ≤ chartSource e`, the unfolded `StronglyCausalOn` of
  `chartImage e W` for `D` gives that of `W` for `C` (pull back a causally convex `V'` as
  `e.source ∩ e⁻¹ V' ∩ W`; a `W`-diamond is sent into the image's diamond).
  `GX.ParticleLocalSC.stronglyCausalOn_of_stronglyCausal`: a strongly causal `C` is strongly
  causal on every open set (`stronglyCausalOn_top` and `StronglyCausalOn.mono`, unfolded).
* § 2 **The static model.** `GX.staticCausality_stronglyCausalOn`: in `ℝ × X`, `X` any metric
  geodesic space, every open set is strongly causal as a spacetime (`staticCausality.stronglyCausal`).
* § 3 **Particle structures** (κ = −1, `A.IsParticleStructure`, every `C` with
  `C.toPrecausality = A.precausality`):
  `GX.SingularChartStructure.stronglyCausalOn_of_le_staticChart` (every open subset of the source
  of a static chart is strongly causal as a spacetime),
  `…goodNear_of_isParticleStructure` (every neighbourhood of every point contains an open `W ∋ x`
  with `closure {z | C.le W z.1 z.2} ∩ W ×ˢ W ⊆ {z | C.le W z.1 z.2}` and `StronglyCausalOn W`,
  unfolded), and the corollary `…locallyStronglyCausal_of_isParticleStructure` (the unfolded
  `LocallyStronglyCausal`, verbatim).
* § 4 **Instance**: `GX.exists_particleLocalSC_instance` — the elliptic local model `e(𝔢(L))` of
  cone angle `π` at κ = −1 (`exists_elliptic_pi`, as in `exists_particleGHLocal_instance`),
  a particle structure with a non-empty singular set; its § 6 Causality `adsParticleCausality`
  has good open sets in every neighbourhood of every point.

## Hypothesis checklist

| the target (roadmap, N41 § 6) | here |
|---|---|
| (1) `Causal.ChartIso C D e`, `W ≤ chartSource e`, `D.StronglyCausalOn (chartImage e W)` ⇒ `C.StronglyCausalOn W` | ✓ verbatim (unfolded) |
| (2) every open set of `staticCausality X`, `X` metric geodesic, is `StronglyCausalOn` | ✓ |
| (3) `A.IsParticleStructure`, `C.toPrecausality = A.precausality`: every neighbourhood of every point contains an open good `W` | ✓; generalised: every open subset of a static chart's source is strongly causal |
| corollary `C.LocallyStronglyCausal` | ✓ unfolded |
| no T2, countability or Cauchy hypothesis | ✓ none |
| instance: the elliptic local model `e(𝔢(L))` | ✓ `exists_particleLocalSC_instance` |

## SCOPE (disclosed)

* **(a) Unfolded forms.** `StronglyCausalOn`, `LocallyStronglyCausal` (strict lean-causal, not
  built at the pin) and `IsCausallyClosedOn` (lean-causal scaffold) are stated by their bodies;
  once `Causal.DiamondConfinement` is built at lean-gx's pin each is the definition by `Iff.rfl`.
* **(b) Not here**: the escape (T-bbs-sc-escape), the Cauchy step (T-bbs-sc-cauchy-step) and the
  assembly of N41 § 5 (dropped: `GX.Lorentz.CauchyGloballyHyperbolic` proves it otherwise).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-! ## 1. Model-free -/

namespace ParticleLocalSC

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M}

/-- **Strong causality on an open set crosses a chart isomorphism** (the unfolded
`StronglyCausalOn` of lean-causal's `DiamondConfinement`): if `chartImage e W` is strongly causal
as a spacetime for `D`, so is `W ≤ chartSource e` for `C`. A causally convex `V′` of the image
pulls back to `e.source ∩ e⁻¹ V′ ∩ W`, causally convex in `W` because a `W`-diamond is sent by
`e` into the image's diamond. -/
theorem stronglyCausalOn_of_chartIso {Z : Type*} [TopologicalSpace Z] {D : Causal.Causality Z}
    {e : OpenPartialHomeomorph M Z} (h : Causal.ChartIso C D e)
    {W : TopologicalSpace.Opens M} (hW : W ≤ Causal.chartSource e)
    (hD : ∀ y ∈ Causal.chartImage e W, ∀ U ∈ 𝓝 y, ∃ V ∈ 𝓝 y, V ⊆ U ∧
      D.CausallyConvexIn V (Causal.chartImage e W)) :
    ∀ x ∈ W, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ C.CausallyConvexIn V W := by
  intro x hx U hU
  have hxs : x ∈ e.source := hW hx
  have hUW : U ∩ W ∈ 𝓝 x := inter_mem hU (W.isOpen.mem_nhds hx)
  obtain ⟨V', hV', hV'U, hV'c⟩ :=
    hD (e x) (Causal.mem_chartImage_of_mem hxs hx) (e '' ((U ∩ W) ∩ e.source))
      (e.image_mem_nhds hxs (inter_mem hUW (e.open_source.mem_nhds hxs)))
  refine ⟨e.source ∩ e ⁻¹' V' ∩ W, ?_, ?_, ?_⟩
  · exact inter_mem (inter_mem (e.open_source.mem_nhds hxs) (e.continuousAt hxs hV'))
      (W.isOpen.mem_nhds hx)
  · rintro z ⟨⟨hzs, hzV⟩, -⟩
    obtain ⟨w, ⟨⟨hwU, -⟩, hws⟩, hwz⟩ := hV'U hzV
    rw [← e.injOn hws hzs hwz]
    exact hwU
  · refine ⟨fun z hz => hz.2, fun a ha b hb z hz => ?_⟩
    obtain ⟨haz, hzb⟩ := Causal.Causality.mem_diamond.1 hz
    have hzW : z ∈ W := C.le_mem_right haz
    have hzs : z ∈ e.source := hW hzW
    have hd : e z ∈ D.diamond (Causal.chartImage e W) (e a) (e b) :=
      Causal.Causality.mem_diamond.2
        ⟨((h W hW a ha.2 z hzW).1).1 haz, ((h W hW z hzW b hb.2).1).1 hzb⟩
    exact ⟨⟨hzs, hV'c.2 (e a) ha.1.2 (e b) hb.1.2 hd⟩, hzW⟩

/-- **A strongly causal `C` is strongly causal on every open set** (lean-causal's
`stronglyCausalOn_top` and `StronglyCausalOn.mono`, unfolded): a set causally convex in `M` and
inside `W` is causally convex in `W`, since `J_W(p, q) ⊆ J_M(p, q)`. -/
theorem stronglyCausalOn_of_stronglyCausal (hC : C.StronglyCausal)
    (W : TopologicalSpace.Opens M) :
    ∀ x ∈ W, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ C.CausallyConvexIn V W := by
  intro x hx U hU
  obtain ⟨V, hV, hVU, hVc⟩ := hC x (U ∩ W) (inter_mem hU (W.isOpen.mem_nhds hx))
  refine ⟨V, hV, hVU.trans inter_subset_left, fun z hz => (hVU hz).2, fun a ha b hb z hz => ?_⟩
  obtain ⟨haz, hzb⟩ := Causal.Causality.mem_diamond.1 hz
  exact hVc.2 a ha b hb (Causal.Causality.mem_diamond.2 ⟨C.le_mono le_top haz, C.le_mono le_top hzb⟩)

end ParticleLocalSC

/-! ## 2. The static model -/

/-- **Every open set of a static spacetime is strongly causal as a spacetime**: in `ℝ × X`, `X`
a metric geodesic space, every open `W` satisfies the unfolded `StronglyCausalOn W`
(`staticCausality.stronglyCausal`). -/
theorem staticCausality_stronglyCausalOn {X : Type*} [MetricSpace X] [Causal.GeodesicSpace X]
    (W : TopologicalSpace.Opens (ℝ × X)) :
    ∀ x ∈ W, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ (Causal.staticCausality X).CausallyConvexIn V W :=
  ParticleLocalSC.stronglyCausalOn_of_stronglyCausal Causal.staticCausality.stronglyCausal W

/-! ## 3. Particle structures at κ = −1 -/

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **Every open subset of a static chart's source is strongly causal as a spacetime** (the
unfolded `StronglyCausalOn`), for any Causality `C` with a `ChartIso` onto `staticCausality X`. -/
theorem stronglyCausalOn_of_le_staticChart {X : Type*} [MetricSpace X] [Causal.GeodesicSpace X]
    {C : Causal.Causality M} {e : OpenPartialHomeomorph M (ℝ × X)}
    (he : Causal.ChartIso C (Causal.staticCausality X) e)
    {W : TopologicalSpace.Opens M} (hW : W ≤ Causal.chartSource e) :
    ∀ x ∈ W, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ C.CausallyConvexIn V W :=
  ParticleLocalSC.stronglyCausalOn_of_chartIso he hW
    (staticCausality_stronglyCausalOn (Causal.chartImage e W))

/-- **Good open sets in every neighbourhood** (κ = −1, `A` a particle structure, every Causality
of record; no T2, countability or Cauchy hypothesis): every neighbourhood `N` of every point `x`
contains an open `W ∋ x` on which `≤_W` is closed in `W × W` (the unfolded `IsCausallyClosedOn W`
of lean-causal's `GerochEquiv`) and which is strongly causal as a spacetime (the unfolded
`StronglyCausalOn W`). N41 § 6. -/
theorem goodNear_of_isParticleStructure (hA : A.IsParticleStructure)
    {C : Causal.Causality M} (hC : C.toPrecausality = A.precausality) (x : M) :
    ∀ N ∈ 𝓝 x, ∃ W : TopologicalSpace.Opens M, x ∈ W ∧ (W : Set M) ⊆ N ∧
      closure {z : M × M | C.le W z.1 z.2} ∩ ((W : Set M) ×ˢ (W : Set M)) ⊆
        {z : M × M | C.le W z.1 z.2} ∧
      ∀ p ∈ W, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ C.CausallyConvexIn V W := by
  intro N hN
  obtain ⟨X, _, _, _, e, hx, he⟩ := exists_staticChartIso hA x
  obtain ⟨W, hxW, hWN, hcl⟩ :=
    causallyClosedNear_of_chartIso (he C hC) hx (staticCausality_causallyClosedNear (e x))
      (N ∩ e.source) (inter_mem hN (e.open_source.mem_nhds hx))
  exact ⟨W, hxW, hWN.trans inter_subset_left, hcl,
    stronglyCausalOn_of_le_staticChart (he C hC) fun z hz => (hWN hz).2⟩

/-- **Local strong causality** (κ = −1, every Causality of record), the unfolded
`LocallyStronglyCausal` of lean-causal's `DiamondConfinement` (l.378), verbatim. -/
theorem locallyStronglyCausal_of_isParticleStructure (hA : A.IsParticleStructure)
    {C : Causal.Causality M} (hC : C.toPrecausality = A.precausality) :
    ∀ p : M, ∃ W : TopologicalSpace.Opens M, p ∈ W ∧
      ∀ q ∈ W, ∀ U ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ U ∧ C.CausallyConvexIn V W := by
  intro p
  obtain ⟨W, hpW, -, -, hW⟩ := goodNear_of_isParticleStructure hA hC p univ univ_mem
  exact ⟨W, hpW, hW⟩

end SingularChartStructure

/-! ## 4. Instance -/

/-- **Instance**: the elliptic local model `e(𝔢(L))` of cone angle `π` at κ = −1, a particle
structure with singular points; its § 6 Causality `adsParticleCausality` has, in every
neighbourhood of every point, an open set that is causally closed and strongly causal as a
spacetime (both unfolded). -/
theorem exists_particleLocalSC_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure),
      C.coneAngle = Real.pi ∧ (Δ.liftedSusp.kSuspStructure (-1)).sing.Nonempty ∧
      ∀ x : Susp (BiSusp L), ∀ N ∈ 𝓝 x, ∃ W : TopologicalSpace.Opens (Susp (BiSusp L)),
        x ∈ W ∧ (W : Set (Susp (BiSusp L))) ⊆ N ∧
        closure {z : Susp (BiSusp L) × Susp (BiSusp L) |
            ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).le W z.1 z.2} ∩
            ((W : Set (Susp (BiSusp L))) ×ˢ (W : Set (Susp (BiSusp L)))) ⊆
          {z : Susp (BiSusp L) × Susp (BiSusp L) |
            ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).le W z.1 z.2} ∧
        ∀ p ∈ W, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧
          ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).CausallyConvexIn V W := by
  obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) < 0 := hpC ▸ minkQ_pole_neg
  haveI := C.nonempty
  have hP : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure := Δ.isParticleStructure (-1) hp
  have hys : singLine L 0 ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
    rw [Δ.kSuspStructure_sing_eq (-1)]; exact ⟨0, rfl⟩
  exact ⟨L, inferInstance, C, Δ, hP, hθ, ⟨_, hys⟩,
    SingularChartStructure.goodNear_of_isParticleStructure hP
      (SingularChartStructure.adsParticleCausality_toPrecausality _ hP)⟩

end GX
