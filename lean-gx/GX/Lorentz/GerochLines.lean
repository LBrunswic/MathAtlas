import GX.Lorentz.LineInextensible
import GX.Topology.ComponentCount
import GX.BBS.GerochSing
import GX.BBS.ExtensionOrder

/-!
# BBS § 6.5, research: a connected Hausdorff particle structure at `κ = −1` whose Causality of record has a second countable Cauchy surface is second countable

Target `T-bbs-s6-geroch-lines` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N34 § 1; DEC-213, DEC-214). Background of `colI_v1.tex` l.2672–2674
(the inverse limit of a chain of extensions, toward `CountableCofinality`). No ledger label, so
no label is marked. **0 `sorry`**, standard axioms only. The AdS analogue of lean-causal's
`secondCountableTopology_of_isCauchySurface` (`Causal/Remarks/SingularRowsSecondCountable.lean`
(e)–(f), l.339–340: « A connected, Hausdorff `E_{≥0}`-manifold with a second countable Cauchy
surface is second countable »). It lives under `Lorentz/` because it reads
`GX.Lorentz.LineInextensible` (DEC-33); it imports strict GX modules only.

> *Assembly.* `GX.ComponentCount.isLindelof` takes, on `T` and `Σ` with `Σ` second countable as a
> subspace, three facts: each component of `T` is a neighbourhood in `T` of its points, each is
> Lindelöf, each meets `Σ` in exactly one point. At `T = A.sing`, `Σ = S` these are
> `exists_isOpen_inter_sing_subset`, `isLindelof_connectedComponentIn` and
> `existsUnique_mem_component_inter` of `GX.Lorentz.LineInextensible`. So `A.sing` is Lindelöf,
> and `GX.BBS.GerochSing`'s `secondCountableTopology_of_isLindelof_sing` concludes. Conversely a
> subspace of a second countable space is second countable. (N34 § 1, a **[r]** claim, proved
> here)

## Main declarations

* **(i)** `GX.SingularChartStructure.IsParticleStructure.isLindelof_sing_of_isCauchySurface`:
  `IsLindelof A.sing`.
* **(ii)** **`GX.SingularChartStructure.IsParticleStructure.secondCountableTopology_of_isCauchySurface`**:
  `SecondCountableTopology M`.
* **(iii)** `GX.SingularChartStructure.IsParticleStructure.secondCountableTopology_iff_of_isCauchySurface`:
  for a Cauchy surface `S` of the Causality of record, no countability asked of `S`,
  `SecondCountableTopology M ↔ SecondCountableTopology S`.
* **Instances** (§ 2). `GX.isPreconnected_adsStaticDomainOf` (every static domain
  `{|θ| < f(Y)}` with `f > 0` is preconnected), `GX.connectedSpace_adsStaticBase`;
  `GX.adsStaticBase_geroch_lines_instance`: the hypotheses of (i)–(iii) on the regular static
  base `AdsStaticBase` of `GX.BBS.ExtensionOrder` § 5 (singular set empty) with its slice
  `θ = 0`, and the conclusions there; `GX.geroch_lines_conclusion_instance`: the conclusion (ii)
  at `e(𝔢(L))`, `L` time-like.

## Hypothesis checklist

| target | here |
|---|---|
| `A : SingularKStructure (−1) M`, `hA : A.IsParticleStructure` | ✓ |
| `[T2Space M]` | ✓ (used by every input) |
| `[ConnectedSpace M]` | ✓ for (ii)–(iii); ⚠ weakened in (i): not used |
| `S` a Cauchy surface of `A.adsParticleCausality hA` | ✓ (lean-causal's `IsCauchySurface`, the last clause of `IsCauchySurfaceFor`) |
| `[SecondCountableTopology S]` | ✓ for (i)–(ii); not asked in (iii), where it is the right-hand side |

## Instances

The hypotheses of (i)–(iii), as a Lean term: `GX.adsStaticBase_geroch_lines_instance`
(`AdsStaticBase`, `adsStaticBaseStructure`, its particle structure, Hausdorff, connected, the
slice `adsStaticBaseSlice` a Cauchy surface of `adsParticleCausality`, second countable, the
singular set empty). The Cauchy surface is read off `adsStatic_isCauchyEmbeddingFor`'s
`IsCauchySurfaceFor` for `adsStaticBaseCausality`, identified with the Causality of record by
its first clause and `causality_eq_of_toPrecausality_eq`.

## SCOPE (disclosed)

* **(a)** No instance of the hypotheses with `A.sing` non-empty: no particle structure with a
  singular point is known in GX to have a Cauchy surface of record
  (`GX/BBS/CauchySurface.lean` SCOPE, `GX/Lorentz/LineInextensible.lean` SCOPE; NOTES-3+1 N34
  § 3, T-bbs-s6-gh-particle). The conclusion (ii) at a non-empty singular set is instantiated
  separately, at `e(𝔢(L))` (a space already second countable; `GerochSing` § 4).
* **(b)** `M` is connected, as in lean-causal's theorem; the disconnected chain union is
  T-bbs-s6-chain-components and T-bbs-s6-countable-cofinality.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
`51cbb004` through the strict imports.
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

/-! ## 1. The assembly -/

namespace SingularChartStructure.IsParticleStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **(i)** The singular set of a Hausdorff particle structure at `κ = −1` with a second countable
Cauchy surface `S` of the Causality of record is Lindelöf: `GX.ComponentCount.isLindelof` at
`T = A.sing`, `Σ = S`, its three hypotheses from `GX.Lorentz.LineInextensible`. -/
theorem isLindelof_sing_of_isCauchySurface [T2Space M] (hA : A.IsParticleStructure) {S : Set M}
    (hS : (A.adsParticleCausality hA).IsCauchySurface S) [SecondCountableTopology S] :
    IsLindelof A.sing :=
  ComponentCount.isLindelof (S := S) (fun _ hp => hA.exists_isOpen_inter_sing_subset hp)
    (fun p _ => hA.isLindelof_connectedComponentIn p)
    (fun _ hp => hA.existsUnique_mem_component_inter hS hp)

/-- **(ii) Geroch for particle structures**: a connected Hausdorff particle structure at
`κ = −1` whose Causality of record has a Cauchy surface `S`, second countable as a subspace, is
second countable. -/
theorem secondCountableTopology_of_isCauchySurface [T2Space M] [ConnectedSpace M]
    (hA : A.IsParticleStructure) {S : Set M} (hS : (A.adsParticleCausality hA).IsCauchySurface S)
    [SecondCountableTopology S] : SecondCountableTopology M :=
  hA.secondCountableTopology_of_isLindelof_sing (hA.isLindelof_sing_of_isCauchySurface hS)

/-- **(iii)** For a Cauchy surface `S` of the Causality of record, with no countability asked of
`S`: `M` is second countable iff `S` is (« if » (ii), « only if » a subspace). -/
theorem secondCountableTopology_iff_of_isCauchySurface [T2Space M] [ConnectedSpace M]
    (hA : A.IsParticleStructure) {S : Set M}
    (hS : (A.adsParticleCausality hA).IsCauchySurface S) :
    SecondCountableTopology M ↔ SecondCountableTopology S := by
  constructor
  · intro h
    infer_instance
  · intro h
    exact hA.secondCountableTopology_of_isCauchySurface hS

end SingularChartStructure.IsParticleStructure

/-! ## 2. Instances -/

section Instances

open AdSCover SingularChartStructure

/-- **Every static domain `{|θ| < f(Y)}` with `f > 0` is preconnected**: each point is joined to
the slice `θ = 0` by its vertical segment, and the slice is connected. -/
theorem isPreconnected_adsStaticDomainOf {d : ℕ} {f : AdSHemi d → ℝ} (hf : Continuous f)
    (hpos : ∀ y, 0 < f y) : IsPreconnected (adsStaticDomainOf f hf : Set (AdSCover d)) := by
  have hslice : IsPreconnected (range fun y : EuclideanSpace ℝ (Fin d) => mk 0 y) :=
    isPreconnected_range (continuous_mk.comp (continuous_const.prodMk continuous_id))
  refine isPreconnected_of_forall (mk 0 0) fun z hz => ?_
  have hz' : |z.angle| < f (AdSHemi.of z.space) := hz
  let seg : Set (AdSCover d) := (fun s : ℝ => mk (s * z.angle) z.space) '' Icc 0 1
  have hseg : IsPreconnected seg :=
    isPreconnected_Icc.image _ (continuous_mk.comp
      ((continuous_id.mul continuous_const).prodMk continuous_const)).continuousOn
  refine ⟨(range fun y : EuclideanSpace ℝ (Fin d) => mk 0 y) ∪ seg, ?_, ?_, ?_, ?_⟩
  · rintro w (⟨y, rfl⟩ | ⟨s, ⟨hs0, hs1⟩, rfl⟩)
    · show |(mk 0 y : AdSCover d).angle| < f (AdSHemi.of (mk 0 y : AdSCover d).space)
      rw [angle_mk, abs_zero, space_mk]
      exact hpos _
    · show |(mk (s * z.angle) z.space : AdSCover d).angle| <
        f (AdSHemi.of (mk (s * z.angle) z.space : AdSCover d).space)
      rw [angle_mk, space_mk, abs_mul, abs_of_nonneg hs0]
      calc s * |z.angle| ≤ 1 * |z.angle| := by gcongr
        _ = |z.angle| := one_mul _
        _ < _ := hz'
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by
      show mk (1 * z.angle) z.space = z
      rw [one_mul, mk_angle_space]⟩
  · exact hslice.union (mk 0 z.space) ⟨z.space, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, by
      show mk (0 * z.angle) z.space = mk 0 z.space
      rw [zero_mul]⟩ hseg

/-- The sub-domain `V = adsStaticSubdomain` is preconnected (`adsCapPole > 0`). -/
theorem isPreconnected_adsStaticSubdomain :
    IsPreconnected (adsStaticSubdomain : Set (AdSCover 2)) := by
  refine isPreconnected_adsStaticDomainOf _ fun y => ?_
  have h := adsSphDist_adsCentre_lt 0 (mk 0 y.coord : AdSCover 2)
  rw [adsSphDist_adsCentre_zero_eq_dist, space_mk] at h
  exact lt_min one_pos (by linarith)

/-- **The static base `AdsStaticBase` of `ExtensionOrder` § 5 is connected.** -/
theorem connectedSpace_adsStaticBase : ConnectedSpace AdsStaticBase := by
  have hne : (adsStaticSubdomain : Set (AdSCover 2)).Nonempty := by
    refine ⟨mk 0 0, ?_⟩
    have h := adsSphDist_adsCentre_lt 0 (mk 0 0 : AdSCover 2)
    show |(mk 0 0 : AdSCover 2).angle| < adsCapPole (AdSHemi.of (mk 0 0 : AdSCover 2).space)
    rw [angle_mk, abs_zero]
    rw [adsSphDist_adsCentre_zero_eq_dist] at h
    exact lt_min one_pos (by linarith)
  have himg : (Subtype.val : adsStaticDomain → AdSCover 2) ''
      (adsNestedOpens adsStaticDomain adsStaticSubdomain : Set adsStaticDomain) =
      adsStaticSubdomain := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨⟨z, adsStaticSubdomain_le hz⟩, hz, rfl⟩
  have hc : IsConnected
      (adsNestedOpens adsStaticDomain adsStaticSubdomain : Set adsStaticDomain) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨z, hz⟩ := hne
      rw [← himg] at hz
      obtain ⟨w, hw, -⟩ := hz
      exact ⟨w, hw⟩
    · have h := isPreconnected_adsStaticSubdomain
      rw [← himg] at h
      exact Topology.IsInducing.subtypeVal.isPreconnected_image.1 h
  exact Subtype.connectedSpace hc

/-- **Instance of the hypotheses of (i)–(iii) and of their conclusions**: the regular static
base `AdsStaticBase` (`ExtensionOrder` § 5) is a Hausdorff, connected particle structure at
`κ = −1` (singular set empty) whose slice `θ = 0` is a Cauchy surface of the Causality of record,
second countable as a subspace; so its singular set is Lindelöf, it is second countable, and the
iff holds there. -/
theorem adsStaticBase_geroch_lines_instance :
    ∃ hA : adsStaticBaseStructure.IsParticleStructure,
      T2Space AdsStaticBase ∧ ConnectedSpace AdsStaticBase ∧
      adsStaticBaseStructure.sing = ∅ ∧
      (adsStaticBaseStructure.adsParticleCausality hA).IsCauchySurface adsStaticBaseSlice ∧
      SecondCountableTopology adsStaticBaseSlice ∧
      IsLindelof adsStaticBaseStructure.sing ∧ SecondCountableTopology AdsStaticBase ∧
      (SecondCountableTopology AdsStaticBase ↔ SecondCountableTopology adsStaticBaseSlice) := by
  haveI : SecondCountableTopology (AdSCover 2) :=
    inferInstanceAs (SecondCountableTopology (ℝ × EuclideanSpace ℝ (Fin 2)))
  have hA : adsStaticBaseStructure.IsParticleStructure :=
    IsParticleStructure.restrictOpens
      (IsParticleStructure.restrictOpens adsCoverStructure_isParticleStructure)
  haveI := connectedSpace_adsStaticBase
  have hrec := adsStatic_isCauchyEmbeddingFor.2.1
  have hC : adsStaticBaseCausality = adsStaticBaseStructure.adsParticleCausality hA :=
    causality_eq_of_toPrecausality_eq
      (hrec.1.trans (adsParticleCausality_toPrecausality _ hA).symm)
  have hS : (adsStaticBaseStructure.adsParticleCausality hA).IsCauchySurface adsStaticBaseSlice :=
    hC ▸ hrec.2.2.2.2.2
  have hsing : adsStaticBaseStructure.sing = ∅ := by
    simp only [restrictOpens_sing, adsCoverStructure_sing, preimage_empty]
  exact ⟨hA, inferInstance, inferInstance, hsing, hS, inferInstance,
    hA.isLindelof_sing_of_isCauchySurface hS, hA.secondCountableTopology_of_isCauchySurface hS,
    hA.secondCountableTopology_iff_of_isCauchySurface hS⟩

/-- **Instance of the conclusion (ii) with a non-empty singular set**: at `e(𝔢(L))`, `L`
time-like, a connected Hausdorff particle structure at `κ = −1` with non-empty singular set is
second countable (`GerochSing` § 4; the Cauchy surface hypothesis is not instantiated there,
SCOPE (a)). -/
theorem geroch_lines_conclusion_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      T2Space (Susp (BiSusp L)) ∧ ConnectedSpace (Susp (BiSusp L)) ∧
      (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure ∧
      (Δ.liftedSusp.kSuspStructure (-1)).sing.Nonempty ∧
      SecondCountableTopology (Susp (BiSusp L)) := by
  obtain ⟨L, tL, C, Δ, h2, hc, h, -, hsc⟩ := exists_isParticleStructure_geroch_sing
  exact ⟨L, tL, C, Δ, h2, hc, (h (-1)).1, (h (-1)).2.1, hsc⟩

end Instances

end GX
