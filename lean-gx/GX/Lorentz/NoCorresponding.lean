import GX.Lorentz.CommonSubEnlarge
import GX.Lorentz.CorrTypeAgree
import GX.Lorentz.ExtensionGlue

/-!
# BBS § 6.5, toward `bbsprop:extension2`: Sbierski's Thm 3.13 for common sub-extensions at κ = −1 over a named interface (causal inputs, germs, cone slices), the Hausdorff gluing, and two maximal extensions equivalent

Target `T-bbs-s6-no-corresponding` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N36 § 4, N37 § 1; DEC-213, DEC-214, DEC-279, DEC-283). No ledger label
of its own: **nothing is marked**. `bbsprop:extension2` (`colI_v1.tex` l.2686–2765) is proved here
**over the interface** `NoCorrInterface`, whose fields are not proved in this file (SCOPE (a)). They
are proved later, on the class of DEC-286, the last of them, (K), in
`GX.Lorentz.CauchyGloballyHyperbolic`, which marks it. Lives
under `GX/Lorentz/` (DEC-33): imports the strict `GX.Lorentz.CommonSubEnlarge`,
`GX.Lorentz.CorrTypeAgree`, `GX.Lorentz.ExtensionGlue` (lean-causal through them).
**0 `sorry`**, standard axioms only.

> The key point is to prove that $\widehat{M}$ is Hausdorff. (l.2708–2709)
>
> Up to time reversal, we can assume that $x_1$ lies in $S^+_1$ (l.2716–2717)
>
> It is a contradiction with the maximality of $(M', S')$. Hence, we have proved that
> $\widehat{M}$ is Hausdorff. (l.2750–2751)
>
> Since $\widehat{M}_i$ is a maximal extension, these projections are onto. Hence
> $\widehat{M}_1$ and $\widehat{M}_2$ are isometric. (l.2762–2763)

## Main declarations

* § 1 **past type agreement** (CorrTypeAgree gives the future):
  `GX.SingularChartStructure.IsParticleStructure.exists_segment_above` (a chronal segment of
  singular points starting at a singular point), `…mem_closure_sing_inter_Iplus_inter`,
  **`GX.SingularChartStructure.IsIso.corrPair_mem_sing_iff_past`** (at a corresponding pair for
  the dual Causalities, `p` singular iff `q` is).
* § 2 **the interface** on a class `P`: `GX.SingularChartStructure.NoCorrCausal P` (K),
  `…NoCorrGerm P past line` (A3, future/past, all pairs of the same type or line pairs only),
  `…NoCorrSlice P past line` (B4), the structure **`…NoCorrInterface P`**, with
  `…orientCausality`; **`…NoCorrInterface.of_line`**: for a class inside DEC-279's, (K), the
  germs at line pairs and the slices at line points give the interface (the regular fields
  discharged by `germExt_regular_future`/`_past` and `coneSliceFutureAt_of_notMem_sing`/`_past`).
* § 3 **the assembly**: **`…NoCorrInterface.correspondingSet_eq_empty`** (Thm 3.13: a maximal
  common sub-extension has no corresponding point; `exists_spacelike_of_pushUp` gives a corner
  point, type agreement both ways, the two germs and the slice from the interface, then
  `no_germs_of_maximal`), **`…NoCorrInterface.t2Space_gluing`** (the gluing along it is T2),
  `…NoCorrInterface.exists_mor_t2Space`, **`…NoCorrInterface.antisymmRel_of_isMax`**
  (`bbsprop:extension2` over the interface for any class inside DEC-279's, closed under
  restriction and under Hausdorff pair gluing) and **`…NoCorrInterface.exists_isIso_of_isMax`**
  (DEC-279's class: two maximal extensions isometric over `M`, if the class satisfies the
  interface).
* § 4 **instance**: `…noSingTargets` (DEC-279's class, no singular point, carrying (K)),
  **`…noCorrInterface_noSingTargets`** (the interface holds, every regular field discharged),
  `…noSingTargets_correspondingSet_eq_empty` (Thm 3.13 and T2 there),
  `…noSingTargets_pEmpty` (the empty space, a degenerate member; a non-empty member, the static
  domain of ũAdS₃, is `GX.noSingTargets_exists_nonempty` in `GX/Lorentz/StaticDomainMember.lean`).

## Hypothesis checklist (the roadmap block)

| roadmap | here |
|---|---|
| a structure on a class `P ⊆ causalExtensionTargets` | ✓ `NoCorrInterface P` (inclusion `hP` taken by the theorems that use it) |
| (K) GH, Tarentin, push-up, `J⁺(T) ∩ J⁻(x)`, `J⁻(T) ∩ J⁺(x)` compact | ✓ `NoCorrCausal`, for members whose `D` extends `B.precausality`; ⚠ the compactness asked for every Cauchy surface `T` of a member (a member carries none of its own) |
| (A3) germ at every corresponding pair of the same type, future and past, `germExt_regular_future`'s form without `Φ.source ⊆ A.singᶜ` | ✓ `NoCorrGerm P past false`; ⚠ antecedents: those of `germExt_regular_future` that (K) and membership give (GH, Tarentin, strong causality, arc-connectedness, `Z⁻`, push-up, closed `J⁺`) are dropped, which is equivalent under (K) |
| (B4) cone slice at every point, future and past, without regularity of `K` | ✓ `NoCorrSlice P past false` (`ConeSliceFutureAt`, `ConeSlicePastAt`) |
| regular fields discharged | ✓ `NoCorrInterface.of_line` |
| mixed pairs excluded by type agreement | ✓ future: `corrPair_mem_sing_iff`; past: `corrPair_mem_sing_iff_past` (new here) |
| Thm 3.13: the maximal `W` of `exists_maximal_commonSub` has empty `correspondingSet` | ✓ any maximal `W` (`correspondingSet_eq_empty`) |
| its gluing is T2 | ✓ `t2Space_gluing` |
| `bbsprop:extension2` for every class satisfying the interface | ✓ `exists_isIso_of_isMax` (DEC-279's class, through `exists_isIso_of_isMax_of_pairGlue_causal`); ⚠ for a sub-class `P`: `antisymmRel_of_isMax` carries `RestrictClosed P` and the membership of the Hausdorff pair gluing, which `ExtensionGlue` needs for any class other than DEC-279's |
| instance: the interface on a class with no singular point, or the reason disclosed | ✓ `noCorrInterface_noSingTargets`; ⚠ (K) is part of that class's definition, and its only proved member is empty (SCOPE (b)) |

## SCOPE (disclosed)

* **(a) The interface is carried, not proved, for DEC-279's class.** (K) at κ = −1 is Geroch's
  (iii)⇒(i) (N36 § 6, T-bbs-s6-cbg-causal-inputs); the germ at a pair of line points is
  T-bbs-s6-germ-ext-line; the cone slice at a line point is T-bbs-s6-cone-slice-line. Hence
  `bbsprop:extension2` is not marked here (DEC-283); all three were proved later, (K) on the members
  with a Cauchy surface (DEC-286; `GX.Lorentz.CauchyGloballyHyperbolic`).
* **(b) The instance.** `noSingTargets` carries (K) in its definition, so the instance shows the
  regular discharge and the line fields' vacuity, not (K). Here the only member proved is the
  empty space (`noSingTargets_pEmpty`), a degenerate one; the static domain of ũAdS₃ is a
  non-empty member, with (K) proved, in `GX/Lorentz/StaticDomainMember.lean`
  (`adsStaticDomain_noSingTargets`, `noSingTargets_exists_nonempty`).
* **(c) Finding on the proof, not the statement**: « Up to time reversal » (l.2716) is not free
  here: an extension's Causality must extend its structure's precausality, and the library has
  no time-reversed κ-structure to carry `D.dual` (the class itself is closed under `D ↦ D.dual`).
  Every step is proved in both
  orientations; the past type agreement (`corrPair_mem_sing_iff_past`) needs the segment of the
  line above a singular point, which is new here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the
package's pin (through `GX.Lorentz.CommonSubEnlarge`, `GX.Lorentz.CorrTypeAgree`).
-/

noncomputable section

open Set Function TopologicalSpace Topology Filter

universe u

namespace GX

/-! ## 1. Past type agreement: the segment above a singular point -/

section Segment

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {D : Causal.Causality M}

namespace SingularChartStructure.IsParticleStructure

/-- **The segment above a singular point** (the twin of `exists_segment_below`). -/
theorem exists_segment_above (hA : A.IsParticleStructure)
    (hD : D.toPrecausality = A.precausality) {x : M} (hx : x ∈ A.sing) {W : Set M}
    (hW : W ∈ 𝓝 x) :
    ∃ (γ : ℝ → M) (a b : ℝ), a < b ∧ γ a = x ∧ D.ChronalCurveOn ⊤ γ a b ∧
      ContinuousOn γ (Icc a b) ∧ ∀ t ∈ Icc a b, γ t ∈ A.sing ∩ W := by
  set R := hA.lineChart ⟨x, hx⟩
  have hxV : x ∈ R.V := hA.mem_lineChart_V ⟨x, hx⟩
  have hu : R.τ x ∈ R.J := R.mapsTo_τ ⟨hx, hxV⟩
  have hσx : R.σ (R.τ x) = x := R.σ_τ x ⟨hx, hxV⟩
  have hJ : R.J ∈ 𝓝 (R.τ x) := R.isOpen_J.mem_nhds hu
  have hcont : ContinuousAt R.σ (R.τ x) := R.continuousOn_σ.continuousAt hJ
  have hW' : R.σ ⁻¹' W ∈ 𝓝 (R.τ x) := hcont.preimage_mem_nhds (by rw [hσx]; exact hW)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hJ hW')
  have hsub : Icc (R.τ x) (R.τ x + ε / 2) ⊆ R.J ∩ R.σ ⁻¹' W := fun t ht => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2])
  refine ⟨R.σ, R.τ x, R.τ x + ε / 2, by linarith, hσx, ?_,
    R.continuousOn_σ.mono fun t ht => (hsub ht).1,
    fun t ht => ⟨(R.mapsTo_σ (hsub ht).1).1, (hsub ht).2⟩⟩
  have h := R.particle_chronalCurveOn_σ hA fun t ht => (hsub ht).1
  show Causal.CurveOn D.toPrecausality.lt ⊤ R.σ _ _
  rw [hD]
  exact h

/-- **A singular `q` is adherent to the singular points of `V` in `I⁺(q)`** (the twin of
`mem_closure_sing_inter_Iminus_inter`, read for `D.dual`). -/
theorem mem_closure_sing_inter_Iplus_inter (hA : A.IsParticleStructure)
    (hD : D.toPrecausality = A.precausality) {V : Set M} (hcv : D.dual.CausallyConvexIn V ⊤)
    {T : Set M} (hTV : T ⊆ V) {q : M} (hsep : D.dual.Jplus ⊤ T ∈ 𝓝 q) (hqV : q ∈ closure V)
    (hq : q ∈ A.sing) : q ∈ closure (A.sing ∩ D.dual.Iminus ⊤ {q} ∩ V) := by
  rw [mem_closure_iff_nhds]
  intro W hW
  obtain ⟨γ, a, b, hab, hγa, hch, -, hmem⟩ := hA.exists_segment_above hD hq (inter_mem hW hsep)
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hlt : γ b ∈ D.dual.Iminus ⊤ {q} := by
    have h := hch.lt_of_lt le_rfl hab le_rfl
    rw [hγa] at h
    simpa using h
  exact ⟨γ b, (hmem b hb).2.1, ⟨(hmem b hb).1, hlt⟩,
    Iminus_inter_Jplus_subset_of_causallyConvexIn hcv hTV hqV ⟨hlt, (hmem b hb).2.2⟩⟩

end SingularChartStructure.IsParticleStructure

end Segment

section TypeAgreePast

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {A₁ : SingularKStructure (-1) M} {A₂ : SingularKStructure (-1) N}
  {C : Causal.Causality M} {D : Causal.Causality N} {U : Opens M} {V : Opens N}
  {ψ : M → N} {g : N → M} {p : M} {q : N} {Ψ : OpenPartialHomeomorph M N}

/-- **Type agreement, past form**: `corrPair_mem_sing_iff` for the dual Causalities. -/
theorem SingularChartStructure.IsIso.corrPair_mem_sing_iff_past (hA₁ : A₁.IsParticleStructure)
    (hA₂ : A₂.IsParticleStructure) (hC : C.toPrecausality = A₁.precausality)
    (hD : D.toPrecausality = A₂.precausality) (hΨ : A₁.IsIso A₂ Ψ)
    (hUΨ : (U : Set M) ⊆ Ψ.source) (hψ : EqOn ψ Ψ U)
    (hcorr : Causal.CBG.IsCorrPair C.dual D.dual U V ψ g)
    (hcvU : C.dual.CausallyConvexIn (U : Set M) ⊤) (hcvV : D.dual.CausallyConvexIn (V : Set N) ⊤)
    [T2Space M] [T2Space N] (hGC : C.GloballyHyperbolic) (hGD : D.GloballyHyperbolic)
    (hTC : C.Tarentin) (hTD : D.Tarentin) (hPC : C.PushUp) (hPD : D.PushUp)
    (hclC : ∀ x, IsClosed (C.Jminus ⊤ {x})) (hclD : ∀ y, IsClosed (D.Jminus ⊤ {y}))
    {S : Set M} (hSU : S ⊆ U) (hsepC : C.dual.Jplus ⊤ S ∈ 𝓝 p)
    {T : Set N} (hTV : T ⊆ V) (hsepD : D.dual.Jplus ⊤ T ∈ 𝓝 q)
    (hc : Causal.CBG.Corresponds (U : Set M) ψ p q) : p ∈ A₁.sing ↔ q ∈ A₂.sing := by
  have hZ₁ : p ∈ C.dual.Zminus := (hA₁.mem_Zminus_inter_Zplus hC p).2
  have hZ₂ : q ∈ D.dual.Zminus := (hA₂.mem_Zminus_inter_Zplus hD q).2
  have hpU : p ∈ closure (U : Set M) := Causal.CBG.mem_closure_of_corresponds hc
  have hqV : q ∈ closure (V : Set N) :=
    Causal.CBG.mem_closure_of_corresponds (hcorr.corresponds_symm hc)
  have hGC' := Causal.Causality.dual_globallyHyperbolic.2 hGC
  have hGD' := Causal.Causality.dual_globallyHyperbolic.2 hGD
  have hTC' := Causal.Causality.dual_tarentin.2 hTC
  have hTD' := Causal.Causality.dual_tarentin.2 hTD
  have hPC' := Causal.Causality.dual_pushUp.2 hPC
  have hPD' := Causal.Causality.dual_pushUp.2 hPD
  constructor
  · intro hp
    exact hΨ.corrPair_mem_sing_right hUΨ hψ hcorr hcvU hcvV hGD' hTD' hZ₁ hZ₂ hPC' hPD' hclC hclD
      hTV hsepD hc (hA₁.mem_closure_sing_inter_Iplus_inter hC hcvU hSU hsepC hpU hp)
  · intro hq
    exact hΨ.corrPair_mem_sing_left hUΨ hψ hcorr hcvU hcvV hGC' hTC' hZ₁ hZ₂ hPC' hPD' hclC hclD
      hSU hsepC hc (hA₂.mem_closure_sing_inter_Iplus_inter hD hcvV hTV hsepD hqV hq)

end TypeAgreePast

/-! ## 2. The interface -/

namespace SingularChartStructure

/-- The Causality `D` read in the future (`past = false`) or in the past (`past = true`,
`D.dual`). -/
def orientCausality {N : Type*} [TopologicalSpace N] (past : Bool) (D : Causal.Causality N) : Causal.Causality N :=
  cond past D.dual D

@[simp] theorem orientCausality_future {N : Type*} [TopologicalSpace N] (D : Causal.Causality N) :
    orientCausality false D = D := rfl

@[simp] theorem orientCausality_past {N : Type*} [TopologicalSpace N] (D : Causal.Causality N) :
    orientCausality true D = D.dual := rfl

variable (P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N →
  Causal.Causality N → Prop)

/-- **(K) The causal inputs of a class**: every member `(N, B, D)` whose `D` extends the
precausality of `B` is globally hyperbolic, Tarentin, with push-up, and for every Cauchy surface
`T` the sets `J⁺(T) ∩ J⁻(x)` and `J⁻(T) ∩ J⁺(x)` are compact. -/
def NoCorrCausal : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N) (D : Causal.Causality N),
    P N B D → D.toPrecausality = B.precausality →
    D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp ∧ ∀ T : Set N, D.IsCauchySurface T →
      (∀ x, IsCompact (D.Jplus ⊤ T ∩ D.Jminus ⊤ {x})) ∧
        ∀ x, IsCompact (D.Jminus ⊤ T ∩ D.Jplus ⊤ {x})

/-- **(A3) The germ at a corresponding pair of the same type** (future for `past = false`, past
for `past = true`; at line pairs only for `line = true`), in the form of `germExt_regular_future`
(resp. `_past`) without its clause `Φ.source ⊆ A.singᶜ`: two members, `Ψ` an isomorphism with
`U ⊆ Ψ.source`, `ψ = Ψ` on `U`, `(U, V, ψ, g)` a corresponding pair, `U` and `V` causally convex,
`T ⊆ V` with `J⁺(T)` a neighbourhood of `q` (all read in the orientation), `p ↔ q` of the same
type: an isomorphism `Φ` near `p` with `Φ p = q` agreeing with `ψ` on `Φ.source ∩ U`. -/
def NoCorrGerm (past line : Bool) : Prop :=
  ∀ (N₁ : Type u) [TopologicalSpace N₁] (B₁ : SingularKStructure (-1) N₁)
    (D₁ : Causal.Causality N₁) (N₂ : Type u) [TopologicalSpace N₂]
    (B₂ : SingularKStructure (-1) N₂) (D₂ : Causal.Causality N₂),
    P N₁ B₁ D₁ → P N₂ B₂ D₂ → D₁.toPrecausality = B₁.precausality →
    D₂.toPrecausality = B₂.precausality →
    ∀ (U : Opens N₁) (V : Opens N₂) (ψ : N₁ → N₂) (g : N₂ → N₁)
      (Ψ : OpenPartialHomeomorph N₁ N₂), B₁.IsIso B₂ Ψ → (U : Set N₁) ⊆ Ψ.source → EqOn ψ Ψ U →
    Causal.CBG.IsCorrPair (orientCausality past D₁) (orientCausality past D₂) U V ψ g →
    (orientCausality past D₁).CausallyConvexIn (U : Set N₁) ⊤ →
    (orientCausality past D₂).CausallyConvexIn (V : Set N₂) ⊤ →
    ∀ (T : Set N₂), T ⊆ V → ∀ (p : N₁) (q : N₂), (orientCausality past D₂).Jplus ⊤ T ∈ 𝓝 q →
    Causal.CBG.Corresponds (U : Set N₁) ψ p q → (p ∈ B₁.sing ↔ q ∈ B₂.sing) →
    (line = true → p ∈ B₁.sing) →
    ∃ Φ : OpenPartialHomeomorph N₁ N₂, p ∈ Φ.source ∧ B₁.IsIso B₂ Φ ∧ Φ p = q ∧
      EqOn Φ ψ (Φ.source ∩ U)

/-- **(B4) The cone slice at a point** (future for `past = false`, past for `past = true`; at
line points only for `line = true`), in the form of `coneSliceFuture_of_notMem_sing` without the
regularity of `K` (`ConeSliceFutureAt`, `ConeSlicePastAt`). -/
def NoCorrSlice (past line : Bool) : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N) (D : Causal.Causality N),
    P N B D → D.toPrecausality = B.precausality → ∀ y : N, (line = true → y ∈ B.sing) →
      cond past (ConeSlicePastAt D y) (ConeSliceFutureAt D y)

/-- **The interface of Thm 3.13** on a class `P` (N36 § 4, N37 § 1): (K) the causal inputs,
(A3) the germ at every corresponding pair of the same type, future and past, (B4) the cone slice
at every point, future and past. -/
structure NoCorrInterface : Prop where
  /-- (K) -/
  causal : NoCorrCausal P
  /-- (A3), future (`false`) and past (`true`). -/
  germ : ∀ past : Bool, NoCorrGerm P past false
  /-- (B4), future (`false`) and past (`true`). -/
  slice : ∀ past : Bool, NoCorrSlice P past false

variable {P}

/-- **The regular fields are discharged**: for a class inside DEC-279's, (K), the germ at line
pairs and the slice at line points give the interface. The regular germs are
`germExt_regular_future`/`_past`, the regular slices `coneSliceFutureAt_of_notMem_sing`/`_past`. -/
theorem NoCorrInterface.of_line
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → causalExtensionTargets N B D)
    (hK : NoCorrCausal P) (hG : ∀ past : Bool, NoCorrGerm P past true)
    (hS : ∀ past : Bool, NoCorrSlice P past true) : NoCorrInterface P := by
  refine ⟨hK, fun past => ?_, fun past => ?_⟩
  · intro N₁ _ B₁ D₁ N₂ _ B₂ D₂ h₁ h₂ hD₁ hD₂ U V ψ g Ψ hΨ hUΨ hψ hcorr hcvU hcvV T hTV p q hsep
      hc hty _
    by_cases hp : p ∈ B₁.sing
    · exact hG past N₁ B₁ D₁ N₂ B₂ D₂ h₁ h₂ hD₁ hD₂ U V ψ g Ψ hΨ hUΨ hψ hcorr hcvU hcvV T hTV p q
        hsep hc hty fun _ => hp
    have hq : q ∉ B₂.sing := fun hq => hp (hty.2 hq)
    haveI : T2Space N₁ := (hP _ _ _ h₁).1.1
    haveI : T2Space N₂ := (hP _ _ _ h₂).1.1
    have hA₁ : B₁.IsParticleStructure := (hP _ _ _ h₁).1.2.2
    have hA₂ : B₂.IsParticleStructure := (hP _ _ _ h₂).1.2.2
    haveI := hA₁.locallyConnectedSpace
    obtain ⟨GH₁, Ta₁, PU₁, -⟩ := hK N₁ B₁ D₁ h₁ hD₁
    obtain ⟨GH₂, Ta₂, PU₂, -⟩ := hK N₂ B₂ D₂ h₂ hD₂
    have hZ₁ := hA₁.mem_Zminus_inter_Zplus hD₁ p
    have hZ₂ := hA₂.mem_Zminus_inter_Zplus hD₂ q
    cases past
    · obtain ⟨Φ, h1, -, h3, h4, h5⟩ := germExt_regular_future hΨ hUΨ hψ hcorr hcvU hcvV GH₂ Ta₂
        (GH₁.stronglyCausal Ta₁) (causallyArcConnected hD₁) hZ₁.1 hZ₂.1 PU₁ PU₂
        (GH₁.isClosed_Jplus_singleton Ta₁) (GH₂.isClosed_Jplus_singleton Ta₂) hTV hsep hc hp hq
      exact ⟨Φ, h1, h3, h4, h5⟩
    · obtain ⟨Φ, h1, -, h3, h4, h5⟩ := germExt_regular_past hΨ hUΨ hψ hcorr hcvU hcvV
        (Causal.Causality.dual_globallyHyperbolic.2 GH₂) (Causal.Causality.dual_tarentin.2 Ta₂)
        (Causal.Causality.dual_stronglyCausal.2 (GH₁.stronglyCausal Ta₁))
        (Causal.Causality.dual_causallyArcConnectedOn.2 (causallyArcConnected hD₁)) hZ₁.2 hZ₂.2
        (Causal.Causality.dual_pushUp.2 PU₁) (Causal.Causality.dual_pushUp.2 PU₂)
        (GH₁.isClosed_Jminus_singleton Ta₁) (GH₂.isClosed_Jminus_singleton Ta₂) hTV hsep hc hp hq
      exact ⟨Φ, h1, h3, h4, h5⟩
  · intro N _ B D h hD y _
    by_cases hy : y ∈ B.sing
    · exact hS past N B D h hD y fun _ => hy
    cases past
    · exact coneSliceFutureAt_of_notMem_sing hD hy
    · exact coneSlicePastAt_of_notMem_sing hD hy

/-! ## 3. Thm 3.13, the Hausdorff gluing, `bbsprop:extension2` over the interface -/

section Assembly

open ExtensionFor

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {C : Causal.Causality M} {S : Set M}

/-- **Thm 3.13 for common sub-extensions over the interface**: a maximal common sub-extension
`W` of `e₁`, `e₂` has an empty corresponding set. -/
theorem NoCorrInterface.correspondingSet_eq_empty (hI : NoCorrInterface P)
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → causalExtensionTargets N B D)
    {e₁ e₂ : ExtensionFor P A C S} {W : Opens e₁.N} (hmax : Maximal (IsCommonSub e₁ e₂) W)
    {f : W → e₂.N} (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f)
    (hfi : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x) {ψ : e₁.N → e₂.N}
    (hψ : ∀ w : W, ψ w = f w) :
    Causal.CBG.correspondingSet (W : Set e₁.N) ψ = ∅ := by
  haveI := (hP _ _ _ e₁.mem).1.1
  haveI := (hP _ _ _ e₁.mem).1.2.1
  haveI := (hP _ _ _ e₂.mem).1.1
  haveI := (hP _ _ _ e₂.mem).1.2.1
  have hW := hmax.1
  have hA₁ : e₁.B.IsParticleStructure := (hP _ _ _ e₁.mem).1.2.2
  have hA₂ : e₂.B.IsParticleStructure := (hP _ _ _ e₂.mem).1.2.2
  have hc₁ : e₁.D.IsCausal := (hP _ _ _ e₁.mem).2
  have hc₂ : e₂.D.IsCausal := (hP _ _ _ e₂.mem).2
  have hD₁ : e₁.D.toPrecausality = e₁.B.precausality := e₁.isCauchy.2.2.1
  have hD₂ : e₂.D.toPrecausality = e₂.B.precausality := e₂.isCauchy.2.2.1
  have hT₁ : e₁.D.IsCauchySurface (e₁.i '' S) := e₁.isCauchy.2.2.2.2.2.2.2
  have hT₂ : e₂.D.IsCauchySurface (e₂.i '' S) := e₂.isCauchy.2.2.2.2.2.2.2
  obtain ⟨G₁, Ta₁, PU₁, hcpt₁⟩ := hI.causal _ _ _ e₁.mem hD₁
  obtain ⟨G₂, Ta₂, PU₂, hcpt₂⟩ := hI.causal _ _ _ e₂.mem hD₂
  obtain ⟨k₁, k₁'⟩ := hcpt₁ _ hT₁
  obtain ⟨k₂, k₂'⟩ := hcpt₂ _ hT₂
  have harc₁ := causallyArcConnected hD₁
  have harc₂ := causallyArcConnected hD₂
  have hext₁ : e₁.D.CurvesExtend := Causal.Causality.curvesExtendOn_of_t1_secondCountable e₁.D ⊤
  have hext₂ : e₂.D.CurvesExtend := Causal.Causality.curvesExtendOn_of_t1_secondCountable e₂.D ⊤
  have hZ₁ := fun x => hA₁.mem_Zminus_inter_Zplus hD₁ x
  have hZ₂ := fun x => hA₂.mem_Zminus_inter_Zplus hD₂ x
  obtain ⟨-, g, -, hg⟩ := hW.exists_extend hf
  by_contra hne
  obtain ⟨p, hp, hcorner⟩ := hW.exists_spacelike_of_pushUp hP hf hfi hψ G₁ Ta₁ PU₁ k₁ k₁' G₂ Ta₂
    PU₂ k₂ k₂' (nonempty_iff_ne_empty.2 hne)
  obtain ⟨hpfr, q, hpq⟩ := hp
  -- the corresponding pair and its causal convexity
  have hcorr := hW.isCorrPair_of_causal hP hf hfi hψ hg
  have hcvU := hW.causallyConvexIn hc₁
  have hcvV : e₂.D.CausallyConvexIn (hf.rangeOpens : Set e₂.N) ⊤ :=
    (hW.isCauchyEmbeddingFor hf hfi).causallyConvexIn_range hc₂
  -- `ψ` as an isomorphism `Ψ` on `W`, and `g` as `Ψ⁻¹` on `f(W)`
  haveI : Nonempty W := by
    obtain ⟨y, -, hy⟩ := mem_closure_iff.1 hpfr.1 univ isOpen_univ (mem_univ p)
    exact ⟨⟨y, hy⟩⟩
  obtain ⟨Ψ, hΨs, hΨ, hΨf⟩ := hf.exists_isIso_restrictOpens
  have hUΨ : (W : Set e₁.N) ⊆ Ψ.source := hΨs ▸ subset_rfl
  have hψΨ : EqOn ψ Ψ W := fun x hx => (hψ ⟨x, hx⟩).trans (hΨf ⟨x, hx⟩).symm
  have hVΨ : (hf.rangeOpens : Set e₂.N) ⊆ Ψ.symm.source := by
    rintro _ ⟨w, rfl⟩
    rw [OpenPartialHomeomorph.symm_source, ← hΨf w]
    exact Ψ.map_source (hUΨ w.2)
  have hgΨ : EqOn g Ψ.symm (hf.rangeOpens : Set e₂.N) := by
    rintro _ ⟨w, rfl⟩
    rw [hg, ← hΨf w, Ψ.left_inv (hUΨ w.2)]
  -- the two Cauchy surfaces inside the two opens
  have hTW₁ : e₁.i '' S ⊆ W := (image_subset_range _ _).trans hW.1
  have hTV₂ : e₂.i '' S ⊆ (hf.rangeOpens : Set e₂.N) := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨⟨e₁.i x, hW.1 ⟨x, rfl⟩⟩, hfi x _⟩
  have hψT : ψ '' (e₁.i '' S) = e₂.i '' S := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, ((hψ ⟨e₁.i x, hW.1 ⟨x, rfl⟩⟩).trans (hfi x _)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e₁.i x, ⟨x, hx, rfl⟩, (hψ ⟨e₁.i x, hW.1 ⟨x, rfl⟩⟩).trans (hfi x _)⟩
  have hpW : p ∉ (W : Set e₁.N) := fun h => hpfr.2 (by rwa [W.isOpen.interior_eq])
  have hqfr := hcorr.mem_frontier_of_corresponds hpfr hpq
  have hqV : q ∉ (hf.rangeOpens : Set e₂.N) := fun h =>
    hqfr.2 (by rwa [hf.rangeOpens.isOpen.interior_eq])
  have hpq' := hcorr.corresponds_symm hpq
  have hac₁ := hT₁.isAcausal harc₁ hext₁
  have hcov₂ : e₂.D.IsCauchySurface (ψ '' (e₁.i '' S)) := by rw [hψT]; exact hT₂
  have cl₁ := G₁.isClosed_Jplus_singleton Ta₁
  have cl₂ := G₂.isClosed_Jplus_singleton Ta₂
  have cl₁' := G₁.isClosed_Jminus_singleton Ta₁
  have cl₂' := G₂.isClosed_Jminus_singleton Ta₂
  rcases hcorner with hfut | hpast
  · -- the future corner
    have hpS : p ∈ e₁.D.Jplus ⊤ (e₁.i '' S) := by
      have h : p ∈ ({p} : Set e₁.N) := rfl
      rw [← hfut] at h
      exact h.2
    have hsep₁ : e₁.D.Jplus ⊤ (e₁.i '' S) ∈ 𝓝 p :=
      Causal.Causality.Jplus_mem_nhds_of_isCauchySurface hc₁ harc₁ hext₁ hT₁
        (Jminus_subset_closure_Kminus_of_pushUp PU₁ fun x => (hZ₁ x).1) k₁'
        ⟨hpS, fun h => hpW (hTW₁ h)⟩
    have hqS : q ∈ e₂.D.Jplus ⊤ (e₂.i '' S) := by
      rw [← hψT]
      exact hcorr.mem_Jplus_of_corresponds hcvU (hZ₁ p).1 PU₂ cl₂ hpq hqV hc₁ hc₂ hac₁ hTW₁
        hsep₁ (Causal.Causality.mem_Jplus_union_Jminus_of_isCauchySurface hext₂ hcov₂ q)
    have hsep₂ : e₂.D.Jplus ⊤ (e₂.i '' S) ∈ 𝓝 q :=
      Causal.Causality.Jplus_mem_nhds_of_isCauchySurface hc₂ harc₂ hext₂ hT₂
        (Jminus_subset_closure_Kminus_of_pushUp PU₂ fun x => (hZ₂ x).1) k₂'
        ⟨hqS, fun h => hqV (hTV₂ h)⟩
    have hty : p ∈ e₁.B.sing ↔ q ∈ e₂.B.sing :=
      hΨ.corrPair_mem_sing_iff hA₁ hA₂ hD₁ hD₂ hUΨ hψΨ hcorr hcvU hcvV G₁ G₂ Ta₁ Ta₂ PU₁ PU₂
        cl₁ cl₂ hTW₁ hsep₁ hTV₂ hsep₂ hpq
    obtain ⟨Φ, hpΦ, hΦ, hΦp, hΦψ⟩ := hI.germ false e₁.N e₁.B e₁.D e₂.N e₂.B e₂.D e₁.mem e₂.mem
      hD₁ hD₂ W hf.rangeOpens ψ g Ψ hΨ hUΨ hψΨ hcorr hcvU hcvV (e₂.i '' S) hTV₂ p q hsep₂ hpq hty
      (by simp)
    obtain ⟨Φ', hqΦ', hΦ', -, hΦ'g⟩ := hI.germ false e₂.N e₂.B e₂.D e₁.N e₁.B e₁.D e₂.mem e₁.mem
      hD₂ hD₁ hf.rangeOpens W g ψ Ψ.symm hΨ.symm hVΨ hgΨ hcorr.symm hcvV hcvU (e₁.i '' S) hTW₁
      q p hsep₁ hpq' hty.symm (by simp)
    have hS : ConeSliceFutureAt e₁.D p := hI.slice false e₁.N e₁.B e₁.D e₁.mem hD₁ p (by simp)
    exact IsCommonSub.no_germs_of_maximal hP hmax hf hfi hψ hg PU₁ k₁' k₁ ⟨hpfr, q, hpq⟩ q
      ⟨Or.inl ⟨hfut, hS⟩, Φ, Φ', hpΦ, hΦ, hΦp, hΦψ, hqΦ', hΦ', hΦ'g⟩
  · -- the past corner
    have hpS : p ∈ e₁.D.Jminus ⊤ (e₁.i '' S) := by
      have h : p ∈ ({p} : Set e₁.N) := rfl
      rw [← hpast] at h
      exact h.2
    have hsep₁ : e₁.D.Jminus ⊤ (e₁.i '' S) ∈ 𝓝 p :=
      Causal.Causality.Jminus_mem_nhds_of_isCauchySurface hc₁ harc₁ hext₁ hT₁
        (Jplus_subset_closure_Kplus_of_pushUp PU₁ fun x => (hZ₁ x).2) k₁
        ⟨hpS, fun h => hpW (hTW₁ h)⟩
    have hqS : q ∈ e₂.D.Jminus ⊤ (e₂.i '' S) := by
      rw [← hψT]
      exact hcorr.dual.mem_Jplus_of_corresponds
        (Causal.Causality.dual_causallyConvexIn.2 hcvU) (hZ₁ p).2
        (Causal.Causality.dual_pushUp.2 PU₂) cl₂' hpq hqV
        (Causal.Causality.dual_isCausal.2 hc₁) (Causal.Causality.dual_isCausal.2 hc₂)
        (Causal.Causality.dual_isAcausal.2 hac₁) hTW₁ hsep₁
        (Causal.Causality.mem_Jplus_union_Jminus_of_isCauchySurface hext₂ hcov₂ q).symm
    have hsep₂ : e₂.D.Jminus ⊤ (e₂.i '' S) ∈ 𝓝 q :=
      Causal.Causality.Jminus_mem_nhds_of_isCauchySurface hc₂ harc₂ hext₂ hT₂
        (Jplus_subset_closure_Kplus_of_pushUp PU₂ fun x => (hZ₂ x).2) k₂
        ⟨hqS, fun h => hqV (hTV₂ h)⟩
    have hcvU' : e₁.D.dual.CausallyConvexIn (W : Set e₁.N) ⊤ :=
      Causal.Causality.dual_causallyConvexIn.2 hcvU
    have hcvV' : e₂.D.dual.CausallyConvexIn (hf.rangeOpens : Set e₂.N) ⊤ :=
      Causal.Causality.dual_causallyConvexIn.2 hcvV
    have hty : p ∈ e₁.B.sing ↔ q ∈ e₂.B.sing :=
      hΨ.corrPair_mem_sing_iff_past hA₁ hA₂ hD₁ hD₂ hUΨ hψΨ hcorr.dual hcvU' hcvV' G₁ G₂ Ta₁ Ta₂
        PU₁ PU₂ cl₁' cl₂' hTW₁ hsep₁ hTV₂ hsep₂ hpq
    obtain ⟨Φ, hpΦ, hΦ, hΦp, hΦψ⟩ := hI.germ true e₁.N e₁.B e₁.D e₂.N e₂.B e₂.D e₁.mem e₂.mem
      hD₁ hD₂ W hf.rangeOpens ψ g Ψ hΨ hUΨ hψΨ hcorr.dual hcvU' hcvV' (e₂.i '' S) hTV₂ p q
      hsep₂ hpq hty (by simp)
    obtain ⟨Φ', hqΦ', hΦ', -, hΦ'g⟩ := hI.germ true e₂.N e₂.B e₂.D e₁.N e₁.B e₁.D e₂.mem e₁.mem
      hD₂ hD₁ hf.rangeOpens W g ψ Ψ.symm hΨ.symm hVΨ hgΨ hcorr.symm.dual hcvV' hcvU' (e₁.i '' S)
      hTW₁ q p hsep₁ hpq' hty.symm (by simp)
    have hS : ConeSlicePastAt e₁.D p := hI.slice true e₁.N e₁.B e₁.D e₁.mem hD₁ p (by simp)
    exact IsCommonSub.no_germs_of_maximal hP hmax hf hfi hψ hg PU₁ k₁' k₁ ⟨hpfr, q, hpq⟩ q
      ⟨Or.inr ⟨hpast, hS⟩, Φ, Φ', hpΦ, hΦ, hΦp, hΦψ, hqΦ', hΦ', hΦ'g⟩

/-- **The gluing along a maximal common sub-extension is Hausdorff** over the interface. -/
theorem NoCorrInterface.t2Space_gluing (hI : NoCorrInterface P)
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → causalExtensionTargets N B D)
    {e₁ e₂ : ExtensionFor P A C S} {W : Opens e₁.N} (hmax : Maximal (IsCommonSub e₁ e₂) W)
    {f : W → e₂.N} (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f)
    (hfi : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x) :
    T2Space (Causal.Gluing (Subtype.val : W → e₁.N) f) := by
  obtain ⟨ψ, -, hψ, -⟩ := hmax.1.exists_extend hf
  exact (hmax.1.t2Space_gluing_iff_of_causal hP hf hfi hψ).2
    (hI.correspondingSet_eq_empty hP hmax hf hfi hψ)

/-- **A common member below both, with a Hausdorff gluing**, over the interface: the maximal
common sub-extension `W` of `exists_maximal_isCommonSub` read as an extension (`commonSubExt`),
with `val` and its map `f` as morphisms into `e₁` and `e₂`. -/
theorem NoCorrInterface.exists_mor_t2Space (hI : NoCorrInterface P)
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → causalExtensionTargets N B D)
    (hR : RestrictClosed P) (e₁ e₂ : ExtensionFor P A C S) :
    ∃ (e' : ExtensionFor P A C S) (j₁ : e'.N → e₁.N) (j₂ : e'.N → e₂.N),
      Mor e' e₁ j₁ ∧ Mor e' e₂ j₂ ∧ T2Space (Causal.Gluing j₁ j₂) := by
  obtain ⟨W, -, hmax⟩ := exists_maximal_isCommonSub hP e₁ e₂
  have hW := hmax.1
  obtain ⟨f, hf, hfi⟩ := hW.2.2
  have hj₁ : Mor (commonSubExt hR hW) e₁ (Subtype.val : W → e₁.N) := by
    refine ⟨?_, funext fun x => rfl⟩
    show (e₁.B.restrictOpens W).IsCauchyEmbeddingFor e₁.B ((e₁.D.restrict W).toSubtype) e₁.D
      Subtype.val (Set.codRestrict e₁.i W (fun x => hW.1 ⟨x, rfl⟩) '' S)
    rw [e₁.image_codRestrict_eq hW.1]
    exact hW.isCauchyEmbeddingFor_val
  have hj₂ : Mor (commonSubExt hR hW) e₂ f := by
    refine ⟨?_, funext fun x => hfi x _⟩
    show (e₁.B.restrictOpens W).IsCauchyEmbeddingFor e₂.B ((e₁.D.restrict W).toSubtype) e₂.D f
      (Set.codRestrict e₁.i W (fun x => hW.1 ⟨x, rfl⟩) '' S)
    rw [e₁.image_codRestrict_eq hW.1]
    exact hW.isCauchyEmbeddingFor hf hfi
  exact ⟨commonSubExt hR hW, Subtype.val, f, hj₁, hj₂, hI.t2Space_gluing hP hmax hf hfi⟩

/-- **`bbsprop:extension2` over the interface, any class**: in a class inside DEC-279's, closed
under restriction and containing the Hausdorff gluing of two of its members along a common
member, two maximal extensions are equivalent. -/
theorem NoCorrInterface.antisymmRel_of_isMax (hI : NoCorrInterface P)
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → causalExtensionTargets N B D)
    (hR : RestrictClosed P)
    (hglue : ∀ (e₁ e₂ e' : ExtensionFor P A C S) (j₁ : e'.N → e₁.N) (j₂ : e'.N → e₂.N)
      (hj₁ : Mor e' e₁ j₁) (hj₂ : Mor e' e₂ j₂) [T2Space (Causal.Gluing j₁ j₂)],
      P (Causal.Gluing j₁ j₂) (pairGlueStructure hj₁ hj₂) (pairGlueCausality hj₁ hj₂ hP))
    {e₁ e₂ : ExtensionFor P A C S} (h₁ : IsMax e₁) (h₂ : IsMax e₂) :
    AntisymmRel (· ≤ ·) e₁ e₂ := by
  obtain ⟨e', j₁, j₂, hj₁, hj₂, hT⟩ := hI.exists_mor_t2Space hP hR e₁ e₂
  exact antisymmRel_of_isMax_of_pairGlue hj₁ hj₂ hP h₁ h₂ (hglue e₁ e₂ e' j₁ j₂ hj₁ hj₂)

/-- **`bbsprop:extension2` over the interface, DEC-279's class**: if DEC-279's class satisfies
the interface, two maximal extensions are isometric over `M`. -/
theorem NoCorrInterface.exists_isIso_of_isMax (hI : NoCorrInterface causalExtensionTargets.{u})
    {e₁ e₂ : ExtensionFor causalExtensionTargets A C S} (h₁ : IsMax e₁) (h₂ : IsMax e₂) :
    ∃ φ : e₁.N ≃ₜ e₂.N, e₁.B.IsIso e₂.B φ.toOpenPartialHomeomorph ∧ φ ∘ e₁.i = e₂.i := by
  obtain ⟨e', j₁, j₂, hj₁, hj₂, hT⟩ :=
    hI.exists_mor_t2Space (fun _ _ _ _ h => h) restrictClosed_causalExtensionTargets e₁ e₂
  exact exists_isIso_of_isMax_of_pairGlue_causal hj₁ hj₂ h₁ h₂

end Assembly

end SingularChartStructure

end GX

/-! ## 4. Instance: a class with no singular point -/

namespace GX

namespace SingularChartStructure

/-- **The class of DEC-279 with no singular point, carrying (K)**: a member of
`causalExtensionTargets` with `B.sing = ∅` whose Causality, when it extends the precausality of
`B`, has the causal inputs of `NoCorrCausal`. -/
def noSingTargets : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N →
    Causal.Causality N → Prop :=
  fun N _ B D => causalExtensionTargets N B D ∧ B.sing = ∅ ∧
    (D.toPrecausality = B.precausality →
      D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp ∧ ∀ T : Set N, D.IsCauchySurface T →
        (∀ x, IsCompact (D.Jplus ⊤ T ∩ D.Jminus ⊤ {x})) ∧
          ∀ x, IsCompact (D.Jminus ⊤ T ∩ D.Jplus ⊤ {x}))

/-- **Instance of the interface**: the class `noSingTargets` satisfies it, both regular fields
discharged (`germExt_regular_future`/`_past`, `coneSliceFutureAt_of_notMem_sing`/`_past`) and the
line fields vacuous. -/
theorem noCorrInterface_noSingTargets : NoCorrInterface noSingTargets.{u} := by
  refine NoCorrInterface.of_line (fun _ _ _ _ h => h.1) (fun _ _ _ _ h hD => h.2.2 hD)
    (fun past => ?_) (fun past => ?_)
  · intro N₁ _ B₁ D₁ N₂ _ B₂ D₂ h₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ _ _ _ hline
    have hp := hline rfl
    rw [h₁.2.1] at hp
    exact hp.elim
  · intro N _ B D h _ y hline
    have hy := hline rfl
    rw [h.2.1] at hy
    exact hy.elim

/-- **The class `noSingTargets` is inhabited, degenerately**: the empty space, with the empty
structure and its Causality of record, is a member. A non-empty member (the static domain of
ũAdS₃) is `GX.noSingTargets_exists_nonempty` in `GX/Lorentz/StaticDomainMember.lean`. -/
theorem noSingTargets_pEmpty : ∃ (B : SingularKStructure (-1) PEmpty.{u + 1})
    (hB : B.IsParticleStructure), noSingTargets PEmpty.{u + 1} B (B.adsParticleCausality hB) := by
  let B : SingularKStructure (-1) PEmpty.{u + 1} :=
    { sing := ∅
      atlas := ∅
      compatible := fun e he => he.elim
      support_eq := by ext x; exact x.elim }
  have hB : B.IsParticleStructure := fun x _ => x.elim
  refine ⟨B, hB, ⟨⟨⟨inferInstance, inferInstance, hB⟩, fun x => x.elim⟩, rfl, fun _ => ?_⟩⟩
  refine ⟨⟨fun x => x.elim, fun x => x.elim⟩, fun x => x.elim, fun _ x => x.elim, fun T _ =>
    ⟨fun x => x.elim, fun x => x.elim⟩⟩

/-- **Thm 3.13 for the class `noSingTargets`** (the interface's consequence at its instance): a
maximal common sub-extension of two of its extensions has an empty corresponding set, and the
gluing along it is Hausdorff. -/
theorem noSingTargets_correspondingSet_eq_empty {M : Type u} [TopologicalSpace M]
    {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
    {e₁ e₂ : ExtensionFor noSingTargets A C S} {W : Opens e₁.N}
    (hmax : Maximal (ExtensionFor.IsCommonSub e₁ e₂) W) {f : W → e₂.N}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f)
    (hfi : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x) {ψ : e₁.N → e₂.N}
    (hψ : ∀ w : W, ψ w = f w) :
    Causal.CBG.correspondingSet (W : Set e₁.N) ψ = ∅ ∧
      T2Space (Causal.Gluing (Subtype.val : W → e₁.N) f) :=
  ⟨noCorrInterface_noSingTargets.correspondingSet_eq_empty (fun _ _ _ _ h => h.1) hmax hf hfi hψ,
    noCorrInterface_noSingTargets.t2Space_gluing (fun _ _ _ _ h => h.1) hmax hf hfi⟩

end SingularChartStructure

end GX
