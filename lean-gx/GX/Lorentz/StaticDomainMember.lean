import GX.Lorentz.CauchySlabsLevin
import GX.Lorentz.StaticDomainCausal
import GX.BBS.AdSCauchyRecord
import GX.BBS.ExtensionSeq
import GX.BBS.ExtensionZorn
import GX.BBS.StableClass

/-!
# BBS § 6.5: the static domain of `ũAdS₃` is a non-empty member of `noSingTargets`, so the interface of Thm 3.13 is witnessed non-vacuously

Target `T-bbs-ads-static-domain-member` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N38 § 3, N39 § 3). No ledger label of its own: **nothing is marked**.
`GX/Lorentz/NoCorresponding.lean`'s instance `noCorrInterface_noSingTargets` had only the empty
member (`noSingTargets_pEmpty`); this file gives a non-empty one. Lives under `GX/Lorentz/` once
graduated (DEC-33). **0 `sorry`**, standard axioms only.

> (N39 § 3) Membership: `causalExtensionTargets` (T2, second countable,
> `IsParticleStructure.restrictOpens adsCoverStructure_isParticleStructure`, `D.IsCausal`), the
> empty singular set and the precausality identity. Non-vacuity: a point of `adsStaticDomain`.

## Main declarations

With `B = adsCoverStructure.restrictOpens adsStaticDomain` and
`D = (adsCoverCausality.restrict adsStaticDomain).toSubtype`:

* `GX.StaticDomainMember.adsStaticDomain_causalExtensionTargets` (DEC-279's class),
  `GX.StaticDomainMember.adsStaticDomain_sing_eq_empty`,
  `GX.StaticDomainMember.adsStaticDomain_toPrecausality` (`D` is of record for `B`);
* **`GX.StaticDomainMember.adsStaticDomain_causalInputs_K`**: `D` has the conclusion of (K)
  (GH, Tarentin, push-up, both slabs compact for every Cauchy surface), from
  `adsStaticDomain_causalInputs` and the reduction
  `GX.SingularChartStructure.IsParticleStructure.causalInputs_of_levin`
  (`GX/Lorentz/CauchySlabsLevin.lean`);
* `GX.StaticDomainMember.adsStaticDomain_noPastEndpoint_instances`: instances of the two
  « no past endpoint » hypotheses of `CauchySlabsLevin` (chronology, no isolated point);
* **`GX.StaticDomainMember.adsStaticDomain_noSingTargets`**: `(↥adsStaticDomain, B, D)` is a
  member of `noSingTargets`; **`GX.StaticDomainMember.noSingTargets_exists_nonempty`**: the
  class has a member with a non-empty carrier (`mk (5/4) 0`, `mk_five_fourths_mem_sdiff`);
* **`GX.StaticDomainMember.adsStaticDomain_thm313_instance`**:
  `noSingTargets_correspondingSet_eq_empty` applied at the member, every hypothesis discharged
  (the base extension `ExtensionFor.base`, `W` the whole space, which is a maximal common
  sub-extension of the base with itself).

## Hypothesis checklist (the roadmap block, (2))

| roadmap | here |
|---|---|
| `causalExtensionTargets`: T2, second countable, particle structure, `D.IsCausal` | ✓ proved |
| `B.sing = ∅` | ✓ proved |
| `D.toPrecausality = B.precausality` | ✓ proved (`toPrecausality_restrict_toSubtype rfl`) |
| (K) from `adsStaticDomain_causalInputs` and (1) | ✓ proved |
| non-empty carrier | ✓ `mk (5/4) 0` |
| `noSingTargets_correspondingSet_eq_empty` applies to it | ✓ at the base extension, `W = ⊤` |

## SCOPE (disclosed)

(a) The member lives in `Type`, so it witnesses `noSingTargets.{0}`; other universes would need a
`ULift`, not done.
(b) The application of Thm 3.13 in `adsStaticDomain_thm313_instance` is at the base extension
with `W` the whole space: its corresponding set is empty already because `frontier univ = ∅`.
It shows every hypothesis of the theorem dischargeable at a non-empty member, not a non-trivial
gluing.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the
package's pin.
-/

noncomputable section

open Set Topology TopologicalSpace

namespace GX

namespace StaticDomainMember

open SingularChartStructure

/-- The structure of the static domain: `ũAdS₃`'s structure restricted to it. -/
abbrev sdB : SingularKStructure (-1) adsStaticDomain := adsCoverStructure.restrictOpens adsStaticDomain

/-- The Causality of the static domain: `ũAdS₃`'s Causality restricted to it, on the subtype. -/
abbrev sdD : Causal.Causality adsStaticDomain := (adsCoverCausality.restrict adsStaticDomain).toSubtype

/-- **DEC-279's class**: T2, second countable, a particle structure, `D` causal. -/
theorem adsStaticDomain_causalExtensionTargets : causalExtensionTargets adsStaticDomain sdB sdD := by
  haveI : SecondCountableTopology (AdSCover 2) :=
    inferInstanceAs (SecondCountableTopology (ℝ × EuclideanSpace ℝ (Fin 2)))
  exact ⟨⟨inferInstance, inferInstance,
    IsParticleStructure.restrictOpens (U := adsStaticDomain) adsCoverStructure_isParticleStructure⟩,
    adsCoverCausality_restrict_isCausal adsStaticDomain⟩

/-- **No singular point.** -/
theorem adsStaticDomain_sing_eq_empty : sdB.sing = ∅ := by
  rw [restrictOpens_sing, adsCoverStructure_sing, preimage_empty]

/-- **`D` is of record for `B`.** -/
theorem adsStaticDomain_toPrecausality : sdD.toPrecausality = sdB.precausality := by
  exact toPrecausality_restrict_toSubtype rfl

/-- **(K) on the static domain**: GH, Tarentin, push-up, and both slabs compact for every Cauchy
surface. -/
theorem adsStaticDomain_causalInputs_K :
    sdD.GloballyHyperbolic ∧ sdD.Tarentin ∧ sdD.PushUp ∧ ∀ T : Set adsStaticDomain,
      sdD.IsCauchySurface T →
        (∀ x, IsCompact (sdD.Jplus ⊤ T ∩ sdD.Jminus ⊤ {x})) ∧
          ∀ x, IsCompact (sdD.Jminus ⊤ T ∩ sdD.Jplus ⊤ {x}) := by
  haveI : SecondCountableTopology (AdSCover 2) :=
    inferInstanceAs (SecondCountableTopology (ℝ × EuclideanSpace ℝ (Fin 2)))
  obtain ⟨hG, hT, hP⟩ := StaticDomainCausal.adsStaticDomain_causalInputs
  exact (IsParticleStructure.restrictOpens (U := adsStaticDomain)
    adsCoverStructure_isParticleStructure).causalInputs_of_levin adsStaticDomain_toPrecausality
    hG hT hP

/-- **Instance of the chronological route to « no past endpoint »**: `D` is chronological
(`isChronological_adsCoverCausality` restricted) and has `Z⁻`, so
`noPastEndpoint_of_mem_Zminus_of_chronological` applies; and no point of the static domain is
isolated (`IsParticleStructure.noIsolatedPoint`), the hypothesis of
`noPastEndpoint_of_mem_Zminus`. -/
theorem adsStaticDomain_noPastEndpoint_instances :
    (∀ x : adsStaticDomain, ¬ sdD.lt ⊤ x x) ∧ (∀ x : adsStaticDomain, ¬ IsOpen ({x} : Set _)) ∧
      sdD.NoPastEndpoint := by
  have hc : ∀ x : adsStaticDomain, ¬ sdD.lt ⊤ x x :=
    IsChronological.restrict isChronological_adsCoverCausality adsStaticDomain
  have hB := IsParticleStructure.restrictOpens (U := adsStaticDomain)
    adsCoverStructure_isParticleStructure
  exact ⟨hc, hB.noIsolatedPoint,
    CauchySlabsLevin.noPastEndpoint_of_mem_Zminus_of_chronological
      (fun p => (hB.mem_Zminus_inter_Zplus adsStaticDomain_toPrecausality p).1) hc⟩

/-- **The static domain of `ũAdS₃` is a member of `noSingTargets`.** -/
theorem adsStaticDomain_noSingTargets : noSingTargets.{0} adsStaticDomain sdB sdD := by
  exact ⟨adsStaticDomain_causalExtensionTargets, adsStaticDomain_sing_eq_empty,
    fun _ => adsStaticDomain_causalInputs_K⟩

/-- **The member is non-empty**: `mk (5/4) 0` lies in it. -/
theorem adsStaticDomain_nonempty : Nonempty adsStaticDomain := by
  exact ⟨⟨_, mk_five_fourths_mem_sdiff.1⟩⟩

/-- **`noSingTargets` has a member with a non-empty carrier**, so `noCorrInterface_noSingTargets`
is witnessed non-vacuously. -/
theorem noSingTargets_exists_nonempty :
    ∃ (N : Type) (_ : TopologicalSpace N) (B : SingularKStructure (-1) N) (D : Causal.Causality N),
      noSingTargets N B D ∧ D.toPrecausality = B.precausality ∧ Nonempty N := by
  exact ⟨adsStaticDomain, inferInstance, sdB, sdD, adsStaticDomain_noSingTargets,
    adsStaticDomain_toPrecausality, adsStaticDomain_nonempty⟩

/-- **Thm 3.13 applied at the member**: with `S` the slice `θ = 0`, the base extension `e` of
`(↥adsStaticDomain, B, D, S)` in `noSingTargets`, `W` the whole space (a maximal common
sub-extension of `e` with itself) and its isometric embedding `f`, every hypothesis of
`noSingTargets_correspondingSet_eq_empty` holds, and so does its conclusion. -/
theorem adsStaticDomain_thm313_instance :
    ∃ (e : ExtensionFor noSingTargets.{0} sdB sdD (Subtype.val ⁻¹' adsSlice 0))
      (W : Opens e.N) (f : W → e.N) (ψ : e.N → e.N),
      Maximal (ExtensionFor.IsCommonSub e e) W ∧
      (e.B.restrictOpens W).IsIsometricEmbedding e.B f ∧
      (∀ x (hx : e.i x ∈ W), f ⟨e.i x, hx⟩ = e.i x) ∧ (∀ w : W, ψ w = f w) ∧
      Causal.CBG.correspondingSet (W : Set e.N) ψ = ∅ ∧
        T2Space (Causal.Gluing (Subtype.val : W → e.N) f) := by
  let e : ExtensionFor noSingTargets.{0} sdB sdD (Subtype.val ⁻¹' adsSlice 0) :=
    ExtensionFor.base adsStaticDomain_noSingTargets adsStaticDomain_isCauchySurfaceFor_adsSlice
  have h0 := ExtensionFor.isCommonSub_rangeOpens e e
  have hR : e.isCauchy.1.rangeOpens = ⊤ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩
  rw [hR] at h0
  obtain ⟨-, -, f, hf, hfi⟩ := id h0
  have hmax : Maximal (ExtensionFor.IsCommonSub e e) ⊤ := ⟨h0, fun _ _ _ => le_top⟩
  refine ⟨e, ⊤, f, fun x => f ⟨x, trivial⟩, hmax, hf, hfi, fun _ => rfl, ?_⟩
  exact noSingTargets_correspondingSet_eq_empty hmax hf hfi fun _ => rfl

end StaticDomainMember

end GX
