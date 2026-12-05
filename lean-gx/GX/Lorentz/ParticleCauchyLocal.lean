import GX.Lorentz.StaticParticleCauchy
import GX.Lorentz.ParticleStaticCurves

/-!
# BBS § 6.4, research: every singular point of every particle structure at κ = −1 has arbitrarily small open neighbourhoods in the Cauchy class, the point on a Cauchy surface of record

Target `T-bbs-s6-particle-cauchy-local` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N43 § 4; DEC-213, DEC-214, DEC-286, DEC-287). No ledger label, so nothing
is marked. Imports strict GX modules only (lean-causal through them, DEC-33). **0 `sorry`**,
standard axioms only.

> The one hypothesis of `StaticParticleCauchy`'s general form, `hreg`, holds for the chart of
> `exists_particleStaticChart`. That chart is `φ ≫ lineStaticChart`, and its time is
> `regChart`'s angle. So every singular point of every particle structure has arbitrarily small
> open neighbourhoods `M` that are members of `cauchyExtensionTargets`, with the point on a
> Cauchy surface of record. (N43 § 4, a **[r]** claim, proved here)

## Main declarations

* **Inputs, read off the strict library** (T-gx-static-diamond-dedup moved them out of this
  file): the instance `GX.SphHemiCone.instSigmaCompactSpace` (`GX/Lorentz/SphericalCone.lean`),
  `GX.diamondDomain_t2Space_secondCountable` (`GX/Lorentz/StaticParticleDomain.lean`: the
  diamond domain `M_c = e⁻¹(D_c)` is Hausdorff and second countable, with no hypothesis on the
  ambient space), and clause **(vii)** `hreg` of
  `GX.SingularChartStructure.exists_particleStaticChart` (`GX/Lorentz/ParticleStaticCurves.lean`:
  every regular `y ∈ e.source` lies in the source of an isomorphism `Γ` onto `ũAdS₃` with
  `(Γ z).angle = (e z).1` on `Γ.source ∩ e.source`, `Γ = φ ≫ regChart`).
* **§ 1, the target's statement.** **`GX.exists_particleCauchyLocal`**: for `A` a particle
  structure at κ = −1, `x ∈ A.sing` and `N ∈ 𝓝 x`, an open `M' ⊆ N` containing `x`, connected,
  and `T ⊆ M'` with `x ∈ T ∩ B.sing` (`B = A.restrictOpens M'`) such that, for every Causality
  `C'` of record, with `D = (C'.restrict M').toSubtype`, `(M', B, D) ∈ cauchyExtensionTargets`
  and `B.IsCauchySurfaceFor D T`. No Hausdorff or countability hypothesis on `M`.
* **§ 2, instance.** `GX.exists_particleCauchyLocal_instance`: the elliptic circle of cone angle
  `π`, at the vertex of `e(𝔢(L))`, with the Causality of record `adsParticleCausality`.

## Hypothesis checklist (the roadmap block)

| roadmap | here |
|---|---|
| (1) clause (vii) `hreg` of `exists_particleStaticChart` | ✓ clause (vii) of `exists_particleStaticChart` itself (folded in by T-gx-static-diamond-dedup) |
| `Γ = φ ≫ P.regChart …` | ✓ `exists_mem_regChart_source`, `isIso_regChart`, `IsIso.trans`, `regChart_apply` |
| (2) `A.IsParticleStructure`, `x ∈ A.sing`, `N ∈ 𝓝 x` | ✓ verbatim |
| open `M' ⊆ N`, `x ∈ M'`, `T ⊆ M'`, `x ∈ T ∩ B.sing` | ✓ (`M'` an `Opens`); also `ConnectedSpace M'` |
| every Causality `C'` of record: `cauchyExtensionTargets M' B D ∧ B.IsCauchySurfaceFor D T` | ✓ |
| `[T2Space M] [SecondCountableTopology M]`, or derived on `M'` from the chart homeomorphism | ✓ derived (the preferred form): no such hypothesis on `M` |
| `sphDiamond` only through its lemmas | ✓ `exists_sphDiamond_subset`, `zero_apex_mem_sphDiamond`, and the strict diamond-domain lemmas |
| instance: the elliptic circle of angle `π` | ✓ `exists_particleCauchyLocal_instance` |

## SCOPE (disclosed)

* **(a) Universe.** `M : Type`, as every diamond-domain lemma of `StaticParticleDomain` and
  `StaticParticleCauchy` (`N : Type`); § 2 is the instance.
* **(b) Clause (vii)** was first proved here beside the chart lemma, as
  `exists_particleStaticChart_reg`; T-gx-static-diamond-dedup folded it into
  `exists_particleStaticChart`, so one construction remains.
* **(c) The regular points** (T-bbs-s6-cauchy-local-regular) are not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports.
-/

noncomputable section

open Set Filter Topology NNReal TopologicalSpace

namespace GX

/-! ## 1. Cauchy-class neighbourhoods at every singular point -/

open SingularChartStructure in
/-- **Every singular point of a particle structure has arbitrarily small open neighbourhoods in
the Cauchy class, the point on a Cauchy surface of record** (κ = −1, N43 § 4, DEC-286): for
`x ∈ A.sing` and every neighbourhood `N` of `x`, an open `M' ⊆ N` containing `x`, connected, and
`T ⊆ M'` containing `x`, with `x` singular for `B = A.restrictOpens M'`, such that for every
Causality `C'` of record, with `D = (C'.restrict M').toSubtype`, `(M', B, D)` is a member of
`cauchyExtensionTargets` and `T` is a Cauchy surface of record of `B` for `D`. No Hausdorff or
countability hypothesis on `M`. -/
theorem exists_particleCauchyLocal {M : Type} [TopologicalSpace M]
    {A : SingularKStructure (-1) M} (hA : A.IsParticleStructure) {x : M} (hx : x ∈ A.sing)
    {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ M' : Opens M, (M' : Set M) ⊆ N ∧ ∃ hxM : x ∈ M', ∃ T : Set M',
      (⟨x, hxM⟩ : M') ∈ T ∩ (A.restrictOpens M').sing ∧ ConnectedSpace M' ∧
      ∀ C' : Causal.Causality M, C'.toPrecausality = A.precausality →
        cauchyExtensionTargets M' (A.restrictOpens M') ((C'.restrict M').toSubtype) ∧
          (A.restrictOpens M').IsCauchySurfaceFor ((C'.restrict M').toSubtype) T := by
  obtain ⟨α, hα, e, hxs, hsN, hex, hiso, -, -, -, -, -, hreg⟩ :=
    exists_particleStaticChart hA hx hN
  have h0 : ((0 : ℝ), (SphHemiCone.apex : SphHemiCone α)) ∈ e.target := hex ▸ e.map_source hxs
  obtain ⟨c, hc0, hcπ, hsub⟩ := exists_sphDiamond_subset e.open_target h0
  have hD := hsub c le_rfl
  obtain ⟨hT2, hSC⟩ := diamondDomain_t2Space_secondCountable hD
  have hB : (A.restrictOpens (diamondDomain e c)).IsParticleStructure := hA.restrictOpens
  have hxM : x ∈ diamondDomain e c :=
    ⟨hxs, by
      show e x ∈ (sphDiamond α c : Set (ℝ × SphHemiCone α))
      rw [hex]
      exact zero_apex_mem_sphDiamond hc0⟩
  refine ⟨diamondDomain e c, fun y hy => hsN hy.1, hxM, diamondSlice e c, ⟨?_, ?_⟩,
    diamondDomain_connectedSpace hc0 hD, fun C' hC' => ?_⟩
  · show (e x).1 = 0
    rw [hex]
  · show x ∈ A.sing
    exact hx
  · have hS := diamondDomain_isCauchySurfaceFor hiso hreg hcπ hD hC'
    obtain ⟨hcaus, -⟩ := diamondDomain_causal (hiso C' hC') hcπ hD
    exact ⟨⟨⟨⟨hT2, hSC, hB⟩, hcaus⟩, _, hS⟩, hS⟩

/-! ## 2. Instance -/

open SingularChartStructure in
/-- **Instance**: the elliptic circle of cone angle `π`. At the vertex `x` of its model `e(𝔢(L))`
at κ = −1 (a singular point of a particle structure), `exists_particleCauchyLocal` with `N = univ`
gives an open `M'` containing `x` and `T ⊆ M'` through `x`, `x` singular for the restricted
structure `B`, `(M', B, D)` in the Cauchy class and `T` a Cauchy surface of record of `B` for `D`,
`D` the restriction of the Causality of record `adsParticleCausality`. -/
theorem exists_particleCauchyLocal_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure),
      C.coneAngle = Real.pi ∧ ∃ x : Susp (BiSusp L), x ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
      x ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
      ∃ (M' : Opens (Susp (BiSusp L))) (hxM : x ∈ M') (T : Set M'),
        (⟨x, hxM⟩ : M') ∈ T ∩ ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M').sing ∧
        cauchyExtensionTargets M' ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M')
          ((((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).restrict M').toSubtype) ∧
        ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M').IsCauchySurfaceFor
          ((((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).restrict M').toSubtype)
          T := by
  obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) < 0 := hpC ▸ minkQ_pole_neg
  haveI := C.nonempty
  have hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure :=
    Δ.isParticleStructure (-1) hp
  have hys : singLine L 0 ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
    rw [Δ.kSuspStructure_sing_eq (-1)]; exact ⟨0, rfl⟩
  have hO : singLine L 0 ∈ (Susp.O : Set (Susp (BiSusp L))) := by
    show (singLine L 0).r = 0
    simp [singLine]
  obtain ⟨M', -, hxM, T, hxT, -, hall⟩ := exists_particleCauchyLocal hA hys univ_mem
  obtain ⟨hK, hS⟩ := hall _ ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality_toPrecausality
    hA)
  exact ⟨L, inferInstance, C, Δ, hA, hθ, singLine L 0, hO, hys, M', hxM, T, hxT, hK, hS⟩

end GX
