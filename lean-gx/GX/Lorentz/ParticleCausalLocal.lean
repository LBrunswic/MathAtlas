import GX.Lorentz.VertexStaticChart
import GX.Lorentz.StaticDomainCausal
import GX.Lorentz.StaticDomainCauchy
import GX.BBS.PushUpRegular
import GX.Lorentz.CauchySlabsLevin

/-!
# BBS § 6, research: every Causality of record of a particle structure at κ = −1 is Tarentin and has push-up, through the static chart at line points and the ũAdS₃ chart at regular points, with no T2, Cauchy surface or global hyperbolicity

Target `T-bbs-s6-pushup` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N40 § 1, N36 § 5, N20 § 2–3). No ledger label of its own: **nothing is
marked**. It serves (K), `GX.SingularChartStructure.NoCorrCausal`
(`GX/Lorentz/NoCorresponding.lean`), and DEC-283's Thm 3.13 route for `bbsprop:extension2`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2708–2750). Imports strict `GX` modules only
(lean-causal through them, DEC-33). **0 `sorry`**, standard axioms only.

> Both are local, and both cross a `ChartIso`. At a singular point of a particle structure the
> composite chart `φ ≫ e` of `ConeSliceLine.coneSlice_of_mem_sing` is a `ChartIso` onto
> `staticCausality H_α`. Every open set of a static spacetime is Tarentin and has push-up. So
> Tarentin and push-up hold for every Causality of record of a particle structure at κ = −1, with
> no Cauchy surface and no global hypothesis. (N40 § 1, **[r]**)

## Main declarations

* § 1 **Model-free.** `GX.ParticleCausalLocal.tarentinOn_of_chartIso`: lean-causal's
  `TarentinOn W` (unfolded: it is not in the import closure at lean-gx's pin) crosses a
  `Causal.ChartIso` on every open `W` inside the chart's source (the partial form of
  `StaticDomainCausal.tarentinOn_of_isCausalIso`); `GX.ParticleCausalLocal.tarentin_of_cover`:
  a cover by opens each Tarentin as a space makes `C` Tarentin (`le_mono`, `interior_mono`).
* § 2 `GX.adsCoverCausality_tarentinOn`: every open set of `ũAdS₃` is Tarentin as a space
  (`isCausalIso_adsStaticHomeo`, `staticCausality_tarentinOn`).
* § 3 **The static chart at a singular point**:
  `GX.SingularChartStructure.exists_chartIso_static_of_mem_sing` (κ = −1, `A` a particle
  structure, `y ∈ A.sing`): an `α > 0` and an open partial homeomorphism `Φ : M → ℝ × H_α` with
  `y ∈ Φ.source`, a `Causal.ChartIso` from **every** Causality of record onto
  `staticCausality H_α` (one `Φ` for all of them). Factored out of
  `ConeSliceLine.coneSlice_of_mem_sing` (`IsIso.chartIso`, `E0.chartIso_trans`,
  `vertexStaticChartIso`).
* § 4 **Tarentin and push-up** (κ = −1, `A.IsParticleStructure`, `C.toPrecausality =
  A.precausality`): `GX.SingularChartStructure.tarentinOn_particle` (every open `W` is Tarentin as
  a space), **`…tarentin_particle`** (`C.Tarentin`), `…locallyPushUp_particle`,
  **`…pushUp_particle`** (`C.PushUp`), and `…causalInputs_restrict_particle` (the subtype of every
  open set is Tarentin and push-up).
* § 5 **(K) reduced to global hyperbolicity**:
  `GX.SingularChartStructure.IsParticleStructure.causalInputs_of_globallyHyperbolic` (T2, second
  countable, `C` GH give the conclusion of (K)) and
  `GX.SingularChartStructure.noCorrCausal_of_globallyHyperbolic` (`NoCorrCausal P` for a class of
  T2, second countable particle structures with GH Causalities of record).
* § 6 **Instance**: `GX.exists_particleCausalLocal_instance` — the elliptic local model `e(𝔢(L))`
  of cone angle `π` at κ = −1 (`exists_isMassiveParticleStructure`), a particle structure with a
  non-empty singular set; its § 6 Causality `adsParticleCausality` is Tarentin and has push-up.

## Hypothesis checklist

| the target (roadmap, N40 § 1) | here |
|---|---|
| (1) `A.IsParticleStructure`, `C.toPrecausality = A.precausality`, `y ∈ A.sing`; `Φ` into `ℝ × SphHemiCone α`, `0 < α`, `y ∈ Φ.source`, `ChartIso C (staticCausality _) Φ` | ✓; ⚠ strengthened conclusion: one `Φ` for every `C` of record |
| (2) Tarentin crosses a `ChartIso` on opens inside the source; a cover by Tarentin opens | ✓ both, model-free |
| (3) every open set of `ũAdS₃` is Tarentin | ✓ |
| (4) `C.Tarentin` | ✓ and every open `W` Tarentin as a space |
| (5) `C.PushUp` | ✓ via `C.LocallyPushUp` and `causallyArcConnected` |
| no T2, Cauchy surface or GH hypothesis | ✓ none in § 1–4 (§ 5 carries T2, second countability and GH, those of `causalInputs_of_levin`) |
| instance: `e(𝔢(L))`, singular set non-empty | ✓ `exists_particleCausalLocal_instance` |

## SCOPE (disclosed)

* None for the statements above. Global hyperbolicity of a member of the Cauchy class, the one
  input (K) still lacks, belongs to T-bbs-s6-gh-local-inputs and the targets of N40 § 3.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports.
-/

noncomputable section

open Set Filter Topology

universe u

namespace GX

namespace ParticleCausalLocal

/-! ## 1. Model-free -/

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M}

/-- **The unfolded `TarentinOn` crosses a chart isomorphism** on every open `W` inside the
source: if every open neighbourhood in the model gives `p′, q′` with `e x` in the open diamond of
`e(W)`, their preimages `p, q` lie in the given neighbourhood and `x` lies in the open diamond of
`W` (the preimage of the model's open diamond, met with `W` and the source, is open and inside
`J_W(p, q)` by `ChartIso`). -/
theorem tarentinOn_of_chartIso {Z : Type*} [TopologicalSpace Z] {D : Causal.Causality Z}
    {e : OpenPartialHomeomorph M Z} (h : Causal.ChartIso C D e)
    {W : TopologicalSpace.Opens M} (hW : W ≤ Causal.chartSource e)
    (hD : ∀ y ∈ Causal.chartImage e W, ∀ N ∈ 𝓝 y, ∃ p ∈ N, ∃ q ∈ N,
      y ∈ D.openDiamond (Causal.chartImage e W) p q) :
    ∀ x ∈ W, ∀ N ∈ 𝓝 x, ∃ p ∈ N, ∃ q ∈ N, x ∈ C.openDiamond W p q := by
  intro x hx N hN
  have hxs : x ∈ e.source := hW hx
  have hNW : N ∩ W ∈ 𝓝 x := inter_mem hN (W.isOpen.mem_nhds hx)
  obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hy⟩ :=
    hD (e x) (Causal.mem_chartImage_of_mem hxs hx) (e '' (N ∩ W)) (e.image_mem_nhds hxs hNW)
  refine ⟨p, hp.1, q, hq.1, mem_interior.2 ⟨(e.source ∩ e ⁻¹' interior
    (D.diamond (Causal.chartImage e W) (e p) (e q))) ∩ W, fun z hz => ?_,
    (e.continuousOn.isOpen_inter_preimage e.open_source isOpen_interior).inter W.isOpen,
    ⟨⟨hxs, hy⟩, hx⟩⟩⟩
  have hzd := interior_subset hz.1.2
  rw [Causal.Causality.mem_diamond] at hzd ⊢
  exact ⟨((h W hW p hp.2 z hz.2).1).2 hzd.1, ((h W hW z hz.2 q hq.2).1).2 hzd.2⟩

/-- **Tarentin is local**: if every point has an open neighbourhood `W` that is Tarentin as a
space (lean-causal's `TarentinOn W`, unfolded), `C` is Tarentin (`J_W(p, q) ⊆ J_M(p, q)`). -/
theorem tarentin_of_cover
    (h : ∀ x : M, ∃ W : TopologicalSpace.Opens M, x ∈ W ∧
      ∀ y ∈ W, ∀ N ∈ 𝓝 y, ∃ p ∈ N, ∃ q ∈ N, y ∈ C.openDiamond W p q) :
    C.Tarentin := by
  intro x N hN
  obtain ⟨W, hxW, hW⟩ := h x
  obtain ⟨p, hp, q, hq, hx⟩ := hW x hxW N hN
  refine ⟨p, hp, q, hq, interior_mono (fun z hz => ?_) hx⟩
  rw [Causal.Causality.mem_diamond] at hz ⊢
  exact ⟨C.le_mono le_top hz.1, C.le_mono le_top hz.2⟩

end ParticleCausalLocal

/-! ## 2. `ũAdS₃` -/

/-- **Every open set of `ũAdS₃` is Tarentin as a space** (`TarentinOn W` unfolded), through the
causal isomorphism with the static spacetime over `AdSHemi 2`. -/
theorem adsCoverCausality_tarentinOn (W : TopologicalSpace.Opens (AdSCover 2)) :
    ∀ x ∈ W, ∀ N ∈ 𝓝 x, ∃ p ∈ N, ∃ q ∈ N, x ∈ adsCoverCausality.openDiamond W p q := by
  refine StaticDomainCausal.tarentinOn_of_isCausalIso isCausalIso_adsStaticHomeo ?_
  exact StaticDomainCausal.staticCausality_tarentinOn _

/-! ## 3–5. Particle structures at κ = −1 -/

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **The static chart at a singular point of a particle structure** (κ = −1): `y` reads at the
vertex of a time-like `e(𝔢(L))` through an isomorphism `φ` (`IsParticleStructure`), composed with
the static chart at the vertex (`vertexStaticChartIso`); the composite is a `Causal.ChartIso` from
every Causality of record onto `staticCausality H_α`, `α` the cone angle. -/
theorem exists_chartIso_static_of_mem_sing (hA : A.IsParticleStructure) {y : M}
    (hy : y ∈ A.sing) :
    ∃ (α : ℝ) (hα : 0 < α),
      haveI : Fact (0 < α) := ⟨hα⟩
      ∃ Φ : OpenPartialHomeomorph M (ℝ × SphHemiCone α), y ∈ Φ.source ∧
        ∀ C : Causal.Causality M, C.toPrecausality = A.precausality →
          Causal.ChartIso C (Causal.staticCausality (SphHemiCone α)) Φ := by
  obtain ⟨L, _, C₀, Δ, ⟨φ, hyφ, hφO, hφ⟩, hp⟩ := hA y hy
  have hp' : Causal.Flat.minkQ (C₀.pt : Causal.Minkowski 2) < 0 := hp
  haveI : Fact (0 < C₀.coneAngle) := ⟨C₀.coneAngle_pos_of_timelike hp'⟩
  obtain ⟨e, hOe, he⟩ := vertexStaticChartIso L C₀ Δ hp'
  have hTL : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines := fun _ _ =>
    ⟨L, inferInstance, C₀, Δ, OpenPartialHomeomorph.refl _, trivial,
      SingularChartStructure.isIso_refl _, hp'⟩
  refine ⟨C₀.coneAngle, C₀.coneAngle_pos_of_timelike hp', φ.trans e, ⟨hyφ, hOe hφO⟩,
    fun C hC => ?_⟩
  exact E0.chartIso_trans (hφ.chartIso hC rfl)
    (he ((Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hTL) rfl)

variable {C : Causal.Causality M}

/-- **Every open set of a particle structure is Tarentin as a space** (κ = −1, every Causality of
record; lean-causal's `TarentinOn W`, unfolded): the static chart at singular points, the `ũAdS₃`
chart at regular points, restricted to `W`. -/
theorem tarentinOn_particle (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (W : TopologicalSpace.Opens M) :
    ∀ x ∈ W, ∀ N ∈ 𝓝 x, ∃ p ∈ N, ∃ q ∈ N, x ∈ C.openDiamond W p q := by
  intro x hxW N hN
  by_cases hx : x ∈ A.sing
  · obtain ⟨α, hα, Φ, hxΦ, hΦ⟩ := exists_chartIso_static_of_mem_sing hA hx
    haveI : Fact (0 < α) := ⟨hα⟩
    have hT := ParticleCausalLocal.tarentinOn_of_chartIso (hΦ C hC)
      (W := W ⊓ Causal.chartSource Φ) inf_le_right
      (StaticDomainCausal.staticCausality_tarentinOn _) x ⟨hxW, hxΦ⟩ N hN
    obtain ⟨p, hp, q, hq, hxpq⟩ := hT
    refine ⟨p, hp, q, hq, interior_mono (fun z hz => ?_) hxpq⟩
    rw [Causal.Causality.mem_diamond] at hz ⊢
    exact ⟨C.le_mono inf_le_left hz.1, C.le_mono inf_le_left hz.2⟩
  · obtain ⟨ψ, hxψ, -, hψ⟩ := exists_isIso_adsCover hx
    have hT := ParticleCausalLocal.tarentinOn_of_chartIso
      (hψ.chartIso hC (adsCoverStructure.regularCausality_toPrecausality _ _))
      (W := W ⊓ Causal.chartSource ψ) inf_le_right (adsCoverCausality_tarentinOn _) x
      ⟨hxW, hxψ⟩ N hN
    obtain ⟨p, hp, q, hq, hxpq⟩ := hT
    refine ⟨p, hp, q, hq, interior_mono (fun z hz => ?_) hxpq⟩
    rw [Causal.Causality.mem_diamond] at hz ⊢
    exact ⟨C.le_mono inf_le_left hz.1, C.le_mono inf_le_left hz.2⟩

/-- **Every Causality of record of a particle structure at κ = −1 is Tarentin.** -/
theorem tarentin_particle (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) : C.Tarentin := by
  exact ParticleCausalLocal.tarentin_of_cover fun x =>
    ⟨⊤, trivial, tarentinOn_particle hA hC ⊤⟩

/-- **Local push-up** (κ = −1): push-up on the source of the static chart at singular points
(`pushUpOn_of_chartIso`, `staticCausality.pushUp`), on a `ũAdS₃` chart at regular points. -/
theorem locallyPushUp_particle (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) : C.LocallyPushUp := by
  intro x
  by_cases hx : x ∈ A.sing
  · obtain ⟨α, hα, Φ, hxΦ, hΦ⟩ := exists_chartIso_static_of_mem_sing hA hx
    haveI : Fact (0 < α) := ⟨hα⟩
    exact ⟨Causal.chartSource Φ, hxΦ,
      E0LM.pushUpOn_of_chartIso (hΦ C hC) Causal.staticCausality.pushUp⟩
  · obtain ⟨W, hxW, -, hW⟩ := exists_pushUpOn_of_notMem_sing (A := A) hx
    exact ⟨W, hxW, hW C hC⟩

/-- **Every Causality of record of a particle structure at κ = −1 has push-up**
(`pushUp_of_locallyPushUp`, causal arc-connectedness). -/
theorem pushUp_particle (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) : C.PushUp := by
  exact (causallyArcConnected hC).pushUp_of_locallyPushUp (locallyPushUp_particle hA hC)

/-- **Every open set of a particle structure, as a spacetime**, is Tarentin and has push-up. -/
theorem causalInputs_restrict_particle (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (W : TopologicalSpace.Opens M) :
    ((C.restrict W).toSubtype).Tarentin ∧ ((C.restrict W).toSubtype).PushUp :=
  ⟨StaticDomainCausal.tarentin_restrict_toSubtype (tarentinOn_particle hA hC W),
    StaticDomainCausal.pushUp_restrict_toSubtype fun U _ x y z =>
      Causal.Causality.pushUp_iff.1 (pushUp_particle hA hC) U (x := x) (y := y) (z := z)⟩

/-- **(K) for one member reduces to global hyperbolicity**: a T2, second countable particle
structure at κ = −1 whose Causality of record is globally hyperbolic has the conclusion of (K)
(`causalInputs_of_levin`, Tarentin and push-up being discharged here). -/
theorem IsParticleStructure.causalInputs_of_globallyHyperbolic [T2Space M]
    [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hG : C.GloballyHyperbolic) :
    C.GloballyHyperbolic ∧ C.Tarentin ∧ C.PushUp ∧ ∀ T : Set M, C.IsCauchySurface T →
      (∀ x, IsCompact (C.Jplus ⊤ T ∩ C.Jminus ⊤ {x})) ∧
        ∀ x, IsCompact (C.Jminus ⊤ T ∩ C.Jplus ⊤ {x}) :=
  hA.causalInputs_of_levin hC hG (tarentin_particle hA hC) (pushUp_particle hA hC)

/-- **(K) for a class reduces to global hyperbolicity**: a class all of whose members are T2,
second countable particle structures with globally hyperbolic Causalities of record satisfies
`NoCorrCausal P`. -/
theorem noCorrCausal_of_globallyHyperbolic
    {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N →
      Causal.Causality N → Prop}
    (h : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → D.toPrecausality = B.precausality →
        T2Space N ∧ SecondCountableTopology N ∧ B.IsParticleStructure ∧ D.GloballyHyperbolic) :
    NoCorrCausal P :=
  noCorrCausal_of_levin fun N _ B D hP hD => by
    obtain ⟨h2, hsc, hB, hG⟩ := h N B D hP hD
    exact ⟨h2, hsc, hB, hG, tarentin_particle hB hD, pushUp_particle hB hD⟩

end SingularChartStructure

/-! ## 6. Instance -/

/-- **Instance**: the elliptic local model `e(𝔢(L))` of cone angle `π` at κ = −1, a particle
structure with a non-empty singular set; its Causality of record `adsParticleCausality` is
Tarentin and has push-up. -/
theorem exists_particleCausalLocal_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure),
      C.coneAngle = Real.pi ∧ (Δ.liftedSusp.kSuspStructure (-1)).sing.Nonempty ∧
      ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).Tarentin ∧
      ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).PushUp := by
  obtain ⟨L, _, C, Δ, hθ, h⟩ := exists_isMassiveParticleStructure
  obtain ⟨hA, hne⟩ := h (-1)
  have hP := hA.isParticleStructure
  have hD := SingularChartStructure.adsParticleCausality_toPrecausality
    (Δ.liftedSusp.kSuspStructure (-1)) hP
  exact ⟨L, inferInstance, C, Δ, hP, hθ, hne, SingularChartStructure.tarentin_particle hP hD,
    SingularChartStructure.pushUp_particle hP hD⟩

end GX
