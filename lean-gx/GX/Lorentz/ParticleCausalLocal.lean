import GX.Lorentz.VertexStaticChart
import GX.Lorentz.StaticDomainCausal
import GX.Lorentz.StaticDomainCauchy
import GX.BBS.PushUpRegular
import GX.Lorentz.CauchySlabsLevin
import GX.Lorentz.ParticleGHLocal

/-!
# BBS § 6, research: every Causality of record of a particle structure at κ = −1 is Tarentin and has push-up, through the static chart at line points and the ũAdS₃ chart at regular points, with no T2, Cauchy surface or global hyperbolicity

Target `T-bbs-s6-pushup` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N40 § 1, N36 § 5, N20 § 2–3). No ledger label of its own: **nothing is
marked**. It serves (K), `GX.SingularChartStructure.NoCorrCausal`
(`GX/Lorentz/NoCorresponding.lean`), and DEC-283's Thm 3.13 route for `bbsprop:extension2`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2708–2750). Imports strict `GX` modules only
(lean-causal through them, DEC-33), among them `GX.Lorentz.ParticleGHLocal` for its static chart
at every point (T-gx-particle-chart-dedup). **0 `sorry`**, standard axioms only.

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
* § 3 **The static chart** is not proved here: it is
  `GX.SingularChartStructure.exists_staticChartIso` (`GX/Lorentz/ParticleGHLocal.lean`; κ = −1,
  `A` a particle structure, **every** `x : M`): an open partial homeomorphism `Φ : M → ℝ × X`,
  `X` a locally compact metric geodesic space (`SphHemiCone α` at a singular point, `AdSHemi 2`
  at a regular one), with `x ∈ Φ.source` and a `Causal.ChartIso` from every Causality of record
  onto `staticCausality X` (one `Φ` for all of them). The singular-point lemma this file once
  proved, `exists_chartIso_static_of_mem_sing`, is its singular branch and was removed
  (T-gx-particle-chart-dedup); § 4 reads every point off the one lemma, since
  `staticCausality_tarentinOn` and `staticCausality.pushUp` hold for every metric geodesic `X`.
* § 4 **Tarentin and push-up** (κ = −1, `A.IsParticleStructure`, `C.toPrecausality =
  A.precausality`): `GX.SingularChartStructure.tarentinOn_particle` (every open `W` is Tarentin as
  a space), **`…tarentin_particle`** (`C.Tarentin`), `…locallyPushUp_particle`,
  **`…pushUp_particle`** (`C.PushUp`), and `…causalInputs_restrict_particle` (the subtype of every
  open set is Tarentin and push-up).
  With it `GX.SingularChartStructure.IsCauchyEmbeddingFor.bordgh_particle`: `bbscor:bordgh`
  (marked in `GX.BBS.BordGH`) for every particle-structure target, no push-up hypothesis left.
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
| (1) `A.IsParticleStructure`, `C.toPrecausality = A.precausality`, `y ∈ A.sing`; `Φ` into `ℝ × SphHemiCone α`, `0 < α`, `y ∈ Φ.source`, `ChartIso C (staticCausality _) Φ` | ⚠ replaced (T-gx-particle-chart-dedup): `exists_staticChartIso` (`ParticleGHLocal`) states a static chart into `ℝ × X` for some locally compact metric geodesic `X`, its singular branch being this chart (not stated); ⚠ strengthened: one `Φ` for every `C` of record, and a static chart at every point |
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

variable {C : Causal.Causality M}

/-- **Every open set of a particle structure is Tarentin as a space** (κ = −1, every Causality of
record; lean-causal's `TarentinOn W`, unfolded): the static chart at every point
(`exists_staticChartIso`), restricted to `W`. -/
theorem tarentinOn_particle (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (W : TopologicalSpace.Opens M) :
    ∀ x ∈ W, ∀ N ∈ 𝓝 x, ∃ p ∈ N, ∃ q ∈ N, x ∈ C.openDiamond W p q := by
  intro x hxW N hN
  obtain ⟨X, _, _, _, Φ, hxΦ, hΦ⟩ := exists_staticChartIso hA x
  obtain ⟨p, hp, q, hq, hxpq⟩ := ParticleCausalLocal.tarentinOn_of_chartIso (hΦ C hC)
    (W := W ⊓ Causal.chartSource Φ) inf_le_right
    (StaticDomainCausal.staticCausality_tarentinOn _) x ⟨hxW, hxΦ⟩ N hN
  refine ⟨p, hp, q, hq, interior_mono (fun z hz => ?_) hxpq⟩
  rw [Causal.Causality.mem_diamond] at hz ⊢
  exact ⟨C.le_mono inf_le_left hz.1, C.le_mono inf_le_left hz.2⟩

/-- **Every Causality of record of a particle structure at κ = −1 is Tarentin.** -/
theorem tarentin_particle (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) : C.Tarentin := by
  exact ParticleCausalLocal.tarentin_of_cover fun x =>
    ⟨⊤, trivial, tarentinOn_particle hA hC ⊤⟩

/-- **Local push-up** (κ = −1): push-up on the source of the static chart at every point
(`exists_staticChartIso`, `pushUpOn_of_chartIso`, `staticCausality.pushUp`). -/
theorem locallyPushUp_particle (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) : C.LocallyPushUp := by
  intro x
  obtain ⟨X, _, _, _, Φ, hxΦ, hΦ⟩ := exists_staticChartIso hA x
  exact ⟨Causal.chartSource Φ, hxΦ,
    E0LM.pushUpOn_of_chartIso (hΦ C hC) Causal.staticCausality.pushUp⟩

/-- **Every Causality of record of a particle structure at κ = −1 has push-up**
(`pushUp_of_locallyPushUp`, causal arc-connectedness). -/
theorem pushUp_particle (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) : C.PushUp := by
  exact (causallyArcConnected hC).pushUp_of_locallyPushUp (locallyPushUp_particle hA hC)

/-- **`bbscor:bordgh` for every particle-structure target at κ = −1** (DEC-276 (a), (b)):
`IsCauchyEmbeddingFor.bordgh` with its push-up and chronal-neighbour hypotheses discharged
(`locallyPushUp_particle`, `bordgh_of_isParticleStructure`). -/
theorem IsCauchyEmbeddingFor.bordgh_particle {N : Type*} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] {B : SingularKStructure (-1) N} {D : Causal.Causality N}
    {i : M → N} {S : Set M} (h : A.IsCauchyEmbeddingFor B C D i S) (hB : B.IsParticleStructure)
    (hD : D.IsCausal) :
    frontier (range i) = bordPlus D (range i) ∪ bordMinus D (range i) ∧
      Disjoint (bordPlus D (range i)) (bordMinus D (range i)) ∧
      IsClosed (bordPlus D (range i)) ∧ IsClosed (bordMinus D (range i)) ∧
      B.IsAchronal (bordPlus D (range i)) ∧ B.IsAchronal (bordMinus D (range i)) ∧
      D.IsAchronal (bordPlus D (range i)) ∧ D.IsAchronal (bordMinus D (range i)) ∧
      B.IsEdgeless (bordPlus D (range i)) ∧ B.IsEdgeless (bordMinus D (range i)) ∧
      D.Iminus ⊤ (bordPlus D (range i)) ∩ D.Iplus ⊤ (bordMinus D (range i)) ⊆ range i ∧
      range i ∩ D.Iminus ⊤ (range i)ᶜ ⊆ D.Iminus ⊤ (bordPlus D (range i)) ∧
      range i ∩ D.Iplus ⊤ (range i)ᶜ ⊆ D.Iplus ⊤ (bordMinus D (range i)) :=
  h.bordgh_of_isParticleStructure hB hD (locallyPushUp_particle hB h.2.2.1)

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
