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

* **The general diamond lemmas, read off the strict library** (T-gx-chart-diamond-dedup moved
  them out of this file, same names): the diamond about any centre and the diamond domain of any
  static chart, `GX.staticDiamond_zero_eq_staticDomain`, `GX.zero_mem_staticDiamond`,
  `GX.staticDiamond_subset_ball`, `GX.isCompact_superlevel_diamondBound`,
  `GX.exists_staticDiamond_subset`, `GX.isPreconnected_staticDiamond`, `GX.chartDiamond`,
  `GX.chartSlice`, `GX.chartDiamond_causal`, `GX.chartDiamond_connectedSpace`,
  `GX.chartDiamond_t2Space_secondCountable` (`GX/Lorentz/StaticParticleDomain.lean` §§ 3–4), and
  the record clauses `GX.chartPreimage_staticLe_of_isCurve`, `GX.isClosed_chartSlice`,
  `GX.chartPreimage_isAcausal_slice`, `GX.chartPreimage_isEdgeless_slice`,
  `GX.chartPreimage_isSpacelikeC1_slice` (`hreg` with any time offset `t₀`:
  `(Γ z).angle = (e z).1 + t₀`), **`GX.chartDiamond_isCauchySurfaceFor`** and
  **`GX.chartDiamond_cauchyExtensionTargets`** (`GX/Lorentz/StaticParticleCauchy.lean` § 2).
  Their compactness hypothesis is the superlevel form `∀ c' > 0, IsCompact {x | c' ≤ r − d(a, x)}`;
  § 2 here supplies it from a compact `closedBall a r` through
  `isCompact_superlevel_diamondBound`.
* **§ 1, the regular static chart.**
  **`GX.SingularChartStructure.exists_regularStaticChart`**: at a regular point `x`, the chart
  `(ψ ≫ adsStaticHomeo) ≫ staticShift (−θ(ψ x))` into `ℝ × AdSHemi 2`, with `(e x).1 = 0`, its
  source regular, a `ChartIso` from every Causality of record, and `hreg` with `Γ = ψ`.
* **§ 2, the target's statement.** **`GX.exists_particleCauchyLocal_regular`**: for `A` a particle
  structure at κ = −1, `x ∉ A.sing`, `N ∈ 𝓝 x`: an open connected `M' ⊆ N` containing `x`, with no
  singular point, and `T ⊆ M'` through `x` such that, for every Causality `C'` of record,
  `(M', B, D) ∈ cauchyExtensionTargets` and `B.IsCauchySurfaceFor D T`. With the singular case
  (`GX.exists_particleCauchyLocal`, strict): **`GX.exists_particleCauchyLocal_all`** (every point,
  `x` singular for `B` iff for `A`) and **`GX.hasBasis_cauchyLocal`** (the fundamental system of
  neighbourhoods: local global hyperbolicity of record).
* **§ 3, instances.** `GX.exists_particleCauchyLocal_regular_instance` (a regular point of the
  elliptic circle of cone angle `π`, whose singular set is non-empty, with `adsParticleCausality`);
  `GX.adsCover_cauchyLocal_instance` (`ũAdS₃` at `mk 0 0`).

## Hypothesis checklist (the roadmap block)

| roadmap | here |
|---|---|
| the regular chart `ψ ≫ adsStaticHomeo` into `ℝ × AdSHemi 2`, time = angle | ✓ followed by the time translation `staticShift (−θ(ψ x))`, so the point sits at `t = 0` |
| `hreg` with `Γ = ψ` | ✓ with the offset `θ(ψ x)`: `(ψ z).angle = (e z).1 + θ(ψ x)` (`chartPreimage_isSpacelikeC1_slice` reads the slice `θ = t₀`, `adsCoverStructure_isSpacelikeC1_adsSlice t₀`) |
| the diamond `StaticGraph.staticDiamond a t₀ r` about an arbitrary centre | ✓ `staticDiamond a 0 r` about `(0, a)`, `a` arbitrary, after the time translation (any centre `(t₀, a)` is its image by `staticShift t₀`) |
| StaticParticleDomain §§ 3–4 and StaticParticleCauchy § 2 for any metric geodesic `X` with compact small closed balls about `a` | ✓ `StaticParticleDomain` §§ 3–4 and `StaticParticleCauchy` § 2 (moved there): `X` metric geodesic, compact superlevel sets of `r − d(a, ·)` (here from a compact `closedBall a r`); second countability of `X` for the class's T2/second-countable clause only |
| a fundamental system of Cauchy-class neighbourhoods at every point | ✓ `exists_particleCauchyLocal_all`, `hasBasis_cauchyLocal` |
| instance | ✓ § 3 |

## SCOPE (disclosed)

* **(a) Universe.** `M : Type`, as the strict singular case (`exists_particleCauchyLocal`).
* **(b) Model-free general lemmas.** The diamond lemmas for any chart into any static `ℝ × X`
  live in `StaticParticleDomain` §§ 3–4 and `StaticParticleCauchy` § 2, of which the singular-case
  `sphDiamond` / `diamondDomain` lemmas are the instances at `H_α`; they are candidates for
  lean-causal. The singular case is consumed through the strict `exists_particleCauchyLocal`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Metric

namespace GX

/-! ## 1. The regular static chart -/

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

/-! ## 2. Cauchy-class neighbourhoods at every point -/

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
  obtain ⟨hconn, hall⟩ := chartDiamond_cauchyExtensionTargets hA hiso hreg hr
    (fun _ => isCompact_superlevel_diamondBound hK) hD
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

/-! ## 3. Instances -/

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
