import GX.Lorentz.GermExtLine
import GX.Lorentz.VertexStaticChart
import GX.Lorentz.StaticDomainMember

/-!
# BBS § 6.5, toward `bbsprop:extension2`: (K) is refuted on DEC-279's class by `ũAdS₃`, and the interface of Thm 3.13 is taken on the members with a Cauchy surface of record, to and from which extensions and maximality transfer

Target `T-bbs-s6-k-cauchy-class` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N40 § 2; DEC-213, DEC-214, DEC-279, DEC-283, **DEC-286**). No ledger
label of its own: **nothing is marked**. `bbsprop:extension2` (`colI_v1.tex` l.2686–2765) is
proved here from (K) on the Cauchy class alone; (K) there is global hyperbolicity of each member,
proved in `GX.Lorentz.CauchyGloballyHyperbolic`, which marks it. Lives under `GX/Lorentz/` once
graduated (DEC-33): imports the strict `GX.Lorentz.GermExtLine`, `GX.Lorentz.VertexStaticChart`,
`GX.Lorentz.StaticDomainMember` (lean-causal through them). **0 `sorry`**, standard axioms only.

> The key point is to prove that $\widehat{M}$ is Hausdorff. (l.2708–2709)

The Cauchy surface of record belongs to the extension, not to the class (papers/bbs/NOTES-3+1.md
N40 § 2, paraphrased; DEC-286).

## Main declarations

* § 1 **the refutation of (K) on DEC-279's class**: `GX.adsCover_causalExtensionTargets`
  (`ũAdS₃` with its structure and Causality of record is a member),
  `GX.not_globallyHyperbolic_adsCoverCausality` (its diamond `J((0, o), (2π, o))` contains
  `{π} × H`, and `H`, the open hemisphere, is not compact), and
  **`GX.SingularChartStructure.not_noCorrCausal_causalExtensionTargets`**.
* § 2 **the Cauchy class** `GX.SingularChartStructure.cauchyExtensionTargets` (DEC-279's class and
  `B.IsGloballyHyperbolicFor D`); `…ExtensionFor.toCauchy`, `…ExtensionFor.toCausal` and the
  order isomorphism **`…ExtensionFor.cauchyOrderIso`** (identity on the data; the Cauchy surface
  of record is the third clause of `isCauchy`, `…ExtensionFor.isGloballyHyperbolicFor`), so
  **`…ExtensionFor.isMax_toCauchy_iff`**, `…isMax_toCausal_iff`.
* § 3 **`bbsprop:extension2` for DEC-279's class from (K) on the Cauchy class**:
  `…NoCorrSlice.mono`, `…NoCorrGerm.mono`, `…NoCorrCausal.mono` (the interface's fields pass to a
  smaller class), `…noCorrInterface_cauchyExtensionTargets` (the interface on the Cauchy
  class from its (K) alone), `…NoCorrInterface.exists_mor_t2Space_of_sub` (Thm 3.13's Hausdorff
  gluing for the extensions of a class `P` whose targets lie in a smaller class `Q` carrying the
  interface), **`…exists_isIso_of_isMax_of_cauchy`** (two maximal extensions of DEC-279's class
  are isometric over `M`, from `NoCorrCausal cauchyExtensionTargets` alone), and
  `…exists_isIso_of_isMax_of_cauchy'` (the same for two maximal extensions of the Cauchy class).
* § 4 **instance**: `GX.StaticDomainMember.adsStaticDomain_cauchyExtensionTargets` (the static
  domain of `ũAdS₃` is a member of the Cauchy class) and
  `GX.StaticDomainMember.adsStaticDomain_cauchy_K` (it has (K)'s conclusion),
  `GX.StaticDomainMember.adsStaticDomain_toCauchy_instance` (an extension of DEC-279's class, its
  image in the Cauchy class, and back).

## Hypothesis checklist (the roadmap block)

| roadmap | here |
|---|---|
| (1) `ũAdS₃` a member of `causalExtensionTargets`, not GH, so `¬ NoCorrCausal` | ✓ at universe `0` (`AdSCover 2 : Type`) |
| (2) `cauchyExtensionTargets N B D := causalExtensionTargets N B D ∧ B.IsGloballyHyperbolicFor D` | ✓ verbatim |
| (2) maps both ways, identity on the data, monotone both ways, `IsMax` transfers | ✓ an `OrderIso` |
| (3) slice fields by monotonicity, germ fields by `noCorrGerm_line` with `hP` the projection | ✓ |
| (3) the conclusion of `exists_isIso_of_isMax_of_lineSlice` for `e₁ e₂ : ExtensionFor causalExtensionTargets A C S` | ✓ from `NoCorrCausal cauchyExtensionTargets` alone (the slices are proved, `VertexStaticChart`) |
| instance: the static domain of `ũAdS₃` in the Cauchy class | ✓ with (K)'s conclusion |

## SCOPE (disclosed)

* **(a) Universe.** The refutation is of `NoCorrCausal causalExtensionTargets.{0}`: `AdSCover 2`
  lives in `Type`. At another universe it needs a `ULift` and the transport of a singular
  κ-structure along a homeomorphism, which the library does not have.
* **(b) Not here.** (K) on the Cauchy class, i.e. global hyperbolicity of its members
  (`noCorrCausal_cauchyExtensionTargets`, `GX.Lorentz.CauchyGloballyHyperbolic`); hence `bbsprop:extension2` is not
  marked here (DEC-283, DEC-286).
* **(c) Route.** `NoCorrInterface.exists_mor_t2Space` (behind `exists_isIso_of_isMax`) needs its class closed under restriction,
  which the Cauchy class is not (an open subset of a member need carry no Cauchy surface). The
  route here uses the interface only for the Hausdorffness of the gluing along a maximal common
  sub-extension of the two given extensions, whose targets are in the Cauchy class; the common
  sub-extension and the push-out stay in DEC-279's class, which is closed under both.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the
package's pin (through `GX.Lorentz.GermExtLine`, `GX.Lorentz.StaticDomainMember`).
-/

noncomputable section

open Set Function TopologicalSpace Topology Filter Real

universe u

namespace GX

/-! ## 1. (K) is refuted on DEC-279's class -/

open AdSCover SingularChartStructure

/-- **`ũAdS₃` is a member of DEC-279's class**: Hausdorff, second countable, a particle structure
(no singular point), its Causality of record causal. -/
theorem adsCover_causalExtensionTargets :
    causalExtensionTargets (AdSCover 2) adsCoverStructure adsCoverCausality := by
  haveI : SecondCountableTopology (AdSCover 2) :=
    inferInstanceAs (SecondCountableTopology (ℝ × EuclideanSpace ℝ (Fin 2)))
  exact ⟨⟨inferInstance, inferInstance, adsCoverStructure_isParticleStructure⟩,
    adsCoverCausality_isCausal⟩

/-- **`ũAdS₃` is not globally hyperbolic**: the diamond `J((0, o), (2π, o))` contains the slice
`{π} × H` (`dist ≤ π` on the hemisphere `H`), which is not compact. -/
theorem not_globallyHyperbolic_adsCoverCausality : ¬ adsCoverCausality.GloballyHyperbolic := by
  intro hG
  set e : AdSCover 2 ≃ₜ ℝ × AdSHemi 2 := adsStaticHomeo with he
  set o : AdSHemi 2 := AdSHemi.of 0
  have hd : ∀ y y' : AdSHemi 2, dist y y' ≤ π := fun y y' => adsSphDist_le_pi _ _
  have hK := (hG.2 (e.symm (0, o)) (e.symm (2 * π, o))).image
    (continuous_snd.comp e.continuous)
  have hsub : (univ : Set (AdSHemi 2)) ⊆
      (fun z => (e z).2) '' adsCoverCausality.diamond ⊤ (e.symm (0, o)) (e.symm (2 * π, o)) := by
    intro y _
    refine ⟨e.symm (π, y), ?_, by simp⟩
    rw [Causal.Causality.mem_diamond, isCausalIso_adsStaticHomeo.le_top_iff,
      isCausalIso_adsStaticHomeo.le_top_iff, ← he, Causal.staticCausality.le_top_iff,
      Causal.staticCausality.le_top_iff]
    simp only [Homeomorph.apply_symm_apply]
    exact ⟨by linarith [hd o y], by linarith [hd y o]⟩
  have hH : IsCompact (univ : Set (AdSHemi 2)) := hK.of_isClosed_subset isClosed_univ hsub
  have hE : IsCompact (univ : Set (EuclideanSpace ℝ (Fin 2))) := by
    have h := hH.image AdSHemi.continuous_coord
    rwa [image_univ_of_surjective fun y => ⟨AdSHemi.of y, rfl⟩] at h
  exact noncompact_univ _ hE

namespace SingularChartStructure

/-- **(K) is refuted on DEC-279's class** (N40 § 2): `ũAdS₃` is a member, of record, and is not
globally hyperbolic. -/
theorem not_noCorrCausal_causalExtensionTargets : ¬ NoCorrCausal causalExtensionTargets.{0} :=
  fun hK => not_globallyHyperbolic_adsCoverCausality
    (hK _ _ _ adsCover_causalExtensionTargets rfl).1

/-! ## 2. The Cauchy class, and the transfer of extensions and maximality -/

/-- **The members of DEC-279's class with a Cauchy surface of record** (DEC-286): a member of
`causalExtensionTargets` for which `B` has a Cauchy surface for `D` (`IsGloballyHyperbolicFor`,
`bbsdef:singular_ads_spacetime_globally` for the given Causality). -/
def cauchyExtensionTargets : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N →
    Causal.Causality N → Prop :=
  fun N _ B D => causalExtensionTargets N B D ∧ B.IsGloballyHyperbolicFor D

/-- **The Cauchy class is inside DEC-279's** (`And.left`). -/
theorem cauchyExtensionTargets_sub : ∀ (N : Type u) [TopologicalSpace N]
    (B : SingularKStructure (-1) N) (D : Causal.Causality N),
    cauchyExtensionTargets N B D → causalExtensionTargets N B D :=
  fun _ _ _ _ h => h.1

namespace ExtensionFor

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {C : Causal.Causality M} {S : Set M}

/-- **The target of an extension carries a Cauchy surface of record**: `i(S)`, the third clause
of `isCauchy`. -/
theorem isGloballyHyperbolicFor {P : ∀ (N : Type u) [TopologicalSpace N],
    SingularKStructure (-1) N → Causal.Causality N → Prop} (e : ExtensionFor P A C S) :
    e.B.IsGloballyHyperbolicFor e.D :=
  ⟨_, e.isCauchy.2.2⟩

/-- **An extension of DEC-279's class read in the Cauchy class** (identity on the data). -/
def toCauchy (e : ExtensionFor causalExtensionTargets A C S) :
    ExtensionFor cauchyExtensionTargets A C S :=
  ofMem e ⟨e.mem, e.isGloballyHyperbolicFor⟩

/-- **An extension of the Cauchy class read in DEC-279's** (it forgets). -/
def toCausal (e : ExtensionFor cauchyExtensionTargets A C S) :
    ExtensionFor causalExtensionTargets A C S :=
  ofMem e e.mem.1

/-- **The extensions of DEC-279's class and of the Cauchy class are order-isomorphic**, by the
identity on the data. -/
def cauchyOrderIso :
    ExtensionFor causalExtensionTargets.{u} A C S ≃o ExtensionFor cauchyExtensionTargets.{u} A C S
    where
  toFun := toCauchy
  invFun := toCausal
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem cauchyOrderIso_apply (e : ExtensionFor causalExtensionTargets.{u} A C S) :
    cauchyOrderIso e = e.toCauchy := rfl

@[simp] theorem cauchyOrderIso_symm_apply (e : ExtensionFor cauchyExtensionTargets.{u} A C S) :
    cauchyOrderIso.symm e = e.toCausal := rfl

/-- **Maximality transfers to the Cauchy class.** -/
theorem isMax_toCauchy_iff {e : ExtensionFor causalExtensionTargets.{u} A C S} :
    IsMax e.toCauchy ↔ IsMax e :=
  cauchyOrderIso.isMax_apply

/-- **Maximality transfers from the Cauchy class.** -/
theorem isMax_toCausal_iff {e : ExtensionFor cauchyExtensionTargets.{u} A C S} :
    IsMax e.toCausal ↔ IsMax e :=
  cauchyOrderIso.symm.isMax_apply

end ExtensionFor

/-! ## 3. `bbsprop:extension2` for DEC-279's class from (K) on the Cauchy class -/

section Interface

variable {P Q : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N →
  Causal.Causality N → Prop}

/-- **(B4) passes to a smaller class.** -/
theorem NoCorrSlice.mono
    (hPQ : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → Q N B D) {past line : Bool}
    (h : NoCorrSlice Q past line) : NoCorrSlice P past line :=
  fun N _ B D hm hD y hy => h N B D (hPQ N B D hm) hD y hy

/-- **(A3) passes to a smaller class.** -/
theorem NoCorrGerm.mono
    (hPQ : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → Q N B D) {past line : Bool}
    (h : NoCorrGerm Q past line) : NoCorrGerm P past line :=
  fun N₁ _ B₁ D₁ N₂ _ B₂ D₂ h₁ h₂ => h N₁ B₁ D₁ N₂ B₂ D₂ (hPQ _ _ _ h₁) (hPQ _ _ _ h₂)

/-- **(K) passes to a smaller class.** -/
theorem NoCorrCausal.mono
    (hPQ : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → Q N B D)
    (h : NoCorrCausal Q) : NoCorrCausal P :=
  fun N _ B D hm => h N B D (hPQ N B D hm)

/-- **The interface on the Cauchy class from its (K) alone**: the slices at line points by
monotonicity from `noCorrSliceLine_causalExtensionTargets`, the germs at line pairs by
`noCorrGerm_line` with the projection, the regular fields by `NoCorrInterface.of_line`. -/
theorem noCorrInterface_cauchyExtensionTargets (hK : NoCorrCausal cauchyExtensionTargets.{u}) :
    NoCorrInterface cauchyExtensionTargets.{u} :=
  NoCorrInterface.of_lineSlice cauchyExtensionTargets_sub hK fun past =>
    (noCorrSliceLine_causalExtensionTargets past).mono cauchyExtensionTargets_sub

open ExtensionFor

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {C : Causal.Causality M} {S : Set M}

/-- **Thm 3.13's Hausdorff gluing through a smaller class**: for extensions `e₁`, `e₂` of a class
`P` inside DEC-279's and closed under restriction, whose targets lie in a class `Q` inside
DEC-279's carrying the interface, a common member below both has a Hausdorff gluing. -/
theorem NoCorrInterface.exists_mor_t2Space_of_sub (hI : NoCorrInterface Q)
    (hQ : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), Q N B D → causalExtensionTargets N B D)
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → causalExtensionTargets N B D)
    (hR : RestrictClosed P) (e₁ e₂ : ExtensionFor P A C S) (h₁ : Q e₁.N e₁.B e₁.D)
    (h₂ : Q e₂.N e₂.B e₂.D) :
    ∃ (e' : ExtensionFor P A C S) (j₁ : e'.N → e₁.N) (j₂ : e'.N → e₂.N),
      Mor e' e₁ j₁ ∧ Mor e' e₂ j₂ ∧ T2Space (Causal.Gluing j₁ j₂) := by
  obtain ⟨W, -, hmax⟩ := exists_maximal_isCommonSub hP e₁ e₂
  have hW := hmax.1
  obtain ⟨f, hf, hfi⟩ := hW.2.2
  have hmax' : Maximal (IsCommonSub (ofMem e₁ h₁) (ofMem e₂ h₂)) W := hmax
  have hT : T2Space (Causal.Gluing (Subtype.val : W → e₁.N) f) :=
    hI.t2Space_gluing hQ hmax' hf hfi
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
  exact ⟨commonSubExt hR hW, Subtype.val, f, hj₁, hj₂, hT⟩

/-- **`bbsprop:extension2` for DEC-279's class from (K) on the Cauchy class alone** (DEC-286):
two maximal extensions of DEC-279's class are isometric over `M`. The slices are proved
(`VertexStaticChart`), the germs follow from (K) (`noCorrGerm_line`). -/
theorem exists_isIso_of_isMax_of_cauchy (hK : NoCorrCausal cauchyExtensionTargets.{u})
    {e₁ e₂ : ExtensionFor causalExtensionTargets A C S} (h₁ : IsMax e₁) (h₂ : IsMax e₂) :
    ∃ φ : e₁.N ≃ₜ e₂.N, e₁.B.IsIso e₂.B φ.toOpenPartialHomeomorph ∧ φ ∘ e₁.i = e₂.i := by
  obtain ⟨e', j₁, j₂, hj₁, hj₂, hT⟩ :=
    (noCorrInterface_cauchyExtensionTargets hK).exists_mor_t2Space_of_sub cauchyExtensionTargets_sub
      (fun _ _ _ _ h => h) restrictClosed_causalExtensionTargets e₁ e₂ e₁.toCauchy.mem
      e₂.toCauchy.mem
  exact exists_isIso_of_isMax_of_pairGlue_causal hj₁ hj₂ h₁ h₂

/-- **The same for two maximal extensions of the Cauchy class** (through `cauchyOrderIso`). -/
theorem exists_isIso_of_isMax_of_cauchy' (hK : NoCorrCausal cauchyExtensionTargets.{u})
    {e₁ e₂ : ExtensionFor cauchyExtensionTargets A C S} (h₁ : IsMax e₁) (h₂ : IsMax e₂) :
    ∃ φ : e₁.N ≃ₜ e₂.N, e₁.B.IsIso e₂.B φ.toOpenPartialHomeomorph ∧ φ ∘ e₁.i = e₂.i :=
  exists_isIso_of_isMax_of_cauchy (e₁ := e₁.toCausal) (e₂ := e₂.toCausal) hK
    (isMax_toCausal_iff.2 h₁) (isMax_toCausal_iff.2 h₂)

end Interface

end SingularChartStructure

/-! ## 4. Instance: the static domain of `ũAdS₃` in the Cauchy class -/

namespace StaticDomainMember

open SingularChartStructure

/-- **The static domain of `ũAdS₃` is a member of the Cauchy class**: DEC-279's class, and the
slice `θ = 0` a Cauchy surface of record (`adsStaticDomain_isCauchySurfaceFor_adsSlice`). -/
theorem adsStaticDomain_cauchyExtensionTargets : cauchyExtensionTargets adsStaticDomain sdB sdD :=
  ⟨adsStaticDomain_causalExtensionTargets, _, adsStaticDomain_isCauchySurfaceFor_adsSlice⟩

/-- **The member has (K)'s conclusion**: `D` is of record for `B`, and GH, Tarentin, push-up and
both slabs compact for every Cauchy surface hold. -/
theorem adsStaticDomain_cauchy_K :
    cauchyExtensionTargets adsStaticDomain sdB sdD ∧ sdD.toPrecausality = sdB.precausality ∧
      sdD.GloballyHyperbolic ∧ sdD.Tarentin ∧ sdD.PushUp ∧ ∀ T : Set adsStaticDomain,
        sdD.IsCauchySurface T →
          (∀ x, IsCompact (sdD.Jplus ⊤ T ∩ sdD.Jminus ⊤ {x})) ∧
            ∀ x, IsCompact (sdD.Jminus ⊤ T ∩ sdD.Jplus ⊤ {x}) :=
  ⟨adsStaticDomain_cauchyExtensionTargets, adsStaticDomain_toPrecausality,
    adsStaticDomain_causalInputs_K⟩

/-- **An extension of DEC-279's class re-read in the Cauchy class**: the base extension of the
marked static domain `(↥adsStaticDomain, θ = 0)`, its image by `cauchyOrderIso` a member of the
Cauchy class with the same data, and back. -/
theorem adsStaticDomain_toCauchy_instance :
    ∃ e : ExtensionFor causalExtensionTargets.{0} sdB sdD (Subtype.val ⁻¹' adsSlice 0),
      cauchyExtensionTargets e.toCauchy.N e.toCauchy.B e.toCauchy.D ∧ e.toCauchy.toCausal = e ∧
        Nonempty e.N :=
  ⟨ExtensionFor.base adsStaticDomain_causalExtensionTargets
      adsStaticDomain_isCauchySurfaceFor_adsSlice,
    (ExtensionFor.base adsStaticDomain_causalExtensionTargets
      adsStaticDomain_isCauchySurfaceFor_adsSlice).toCauchy.mem, rfl, adsStaticDomain_nonempty⟩

end StaticDomainMember

end GX
