import GX.BTZ.EGeZeroExtensions
import GX.BTZ.EGeZeroCausality
import GX.BTZ.MaxExtensionGeZero

/-!
# btz §§ 5.1–5.2: the maximal common sub-BTZ-extension and the minimal common over-BTZ-extension, for every `𝔼_{≥0}`-manifold

Target `T-btz-egezero-pgcd-ppcm` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**, no hypothesis added, manifolds
connected or not, massive particles and BTZ lines.

* **`btzprop:pgcd`** — `BTZ_1.tex:1341` — `btzprop_pgcd`, with `isMaximal_tfae`.
* **`btzprop:ppcm`** — `BTZ_1.tex:1415` — `btzprop_ppcm`, with `isMinimal_tfae_of_isGH` and `printed_ppcm`.

> If $M_0,M_1$ and $M_2$ are globally hyperbolic then there exists a maximal common sub-BTZ-extension to $M_1$ and $M_2$. (l.1344)
>
> There exits a globally hyperbolic over-BTZ-extension $\ppcm$ common to $M_1$ et $M_2$ which is minimal among such extensions. Furthermore,
> $\ppcm$ is unique up to equivalence. (l.1416–1419)

The definitions are those of `GX/BTZ/EGeZeroExtensions.lean`: `BTZExtension`, `CommonSub`, `CommonOver`, their morphisms, `CommonSub.IsMaximal`.

## The proofs are not the printed ones

* **`M₁ ∧ M₂`** is the union of the images in `M₁` of *all* the common sub-extensions (`exists_isMaximal`); the text takes the globally hyperbolic domains
  only. This needs no global hyperbolicity.
* **A common over-extension.** The text glues `M₁` and `M₂` along `M₁ ∧ M₂` and proves that the gluing is Hausdorff. Here, `R = reg_{>0}(M₀)` is globally
  hyperbolic and has a maximal BTZ-extension `E` (`GX.EGeZeroBridge.btz_ext_nonneg`; in the text this theorem, l.1528, comes after the two propositions and
  uses them, in Lean its proof is another one and does not). The maximal extension of `M_i` is one of `R`, so it is `E`: both `M_i` embed in `E` (`exists_commonOver`).
* **`M₁ ∨ M₂`** is the union of the two images in `E`. In any common over-extension the two images meet along `M₁ ∧ M₂` (`range_a_eq`, `meet`), so the union
  has a morphism to every one (`Covers.exists_isMorphism`).
* **Global hyperbolicity.** The image of a globally hyperbolic manifold by a BTZ-embedding is a future set (`mem_range_of_le`). So `M₁ ∧ M₂` is causally
  convex in `M₁` (`isGH_of_isMaximal`), and a causal diamond of `M₁ ∨ M₂` is contained in one of the images (`isGH_of_cover`).

## The words, and that no choice has an effect

* **« Maximal »** (`isMaximal_tfae`), `M₁` and `M₂` globally hyperbolic: l.1336 as printed; the sense of the order, nothing strictly above; the same
  two among the globally hyperbolic ones; « the image in `M₁` is the printed `M₁ ∧ M₂` ». All are equivalent. The first two are, always
  (`isMaximal_iff_isOrderMaximal`).
* **« Minimal »**, not defined in the text (`isMinimal_tfae_of_isGH`): an injective morphism to every common over-extension; nothing strictly below; the
  same two among the globally hyperbolic ones; « `M = a(M₁) ∪ b(M₂)` » (`Covers`). All are equivalent, the first, second and last always (`isMinimal_tfae`).
* **« Unique up to equivalence »**: there is a bijective morphism, and one morphism only.
* **« Globally hyperbolic »** is `IsGH`, for the one natural causality of the manifold (`isGH_iff`); it is kept by equivalences (`isGH_iff_of_bijective`).
* **The universes** of the manifolds compared have no effect: each manifold has a copy in every universe (`exists_copy`).
* **`M₁ ∧ M₂` is globally hyperbolic**: the printed statement does not say it, the printed proof does (l.1365–1375). It is a clause of `btzprop_pgcd`.
* **The printed objects.** `printedInf` is the union of l.1351, `Glued` the quotient `(M₁ ⊔ M₂)/∼` of l.1424. `range_eq_printedInf`: the first is the
  maximal one, with the printed `φ`. `printed_ppcm`: the second is Hausdorff, has one structure, only, for which `π₁` and `π₂` are a.e. morphisms, and is
  the minimal one.

## Instance

`exists_instance`: in `N = 𝔼_α ⊔ 𝔼₀ ⊔ 𝔼₀`, `M₀ = reg_{>0}(N)`, `M₁` and `M₂` are `N` without a closed past half-line of the first,
of the second BTZ line. `M₀`, `M₁`, `M₂` are globally hyperbolic, `M₀` has massive points, there is no map `M₁ → M₂` nor `M₂ → M₁` over `M₀`, `M₁ ∧ M₂` is none of
`M₀, M₁, M₂` and `M₁ ∨ M₂` none of `M₁, M₂`.

## Hypothesis checklist

| paper | here |
|---|---|
| `M₀` an `𝔼_{≥0}`-manifold, `M₀ → M₁`, `M₀ → M₂` BTZ-extensions | ✓ `EGeZeroMfd`, `BTZExtension` |
| `M₁`, `M₂` globally hyperbolic (l.224) | ⚠ reading: `Causal.Causality.GloballyHyperbolic`, causal with compact diamonds (DEC-358) |
| `M₀` globally hyperbolic | ⚠ weakened: not used |
| maximal (l.1336) | ✓ as printed |
| minimal (l.1417) | ✓ every sense above |
| `M₁ ∨ M₂` globally hyperbolic | ✓ |

## SCOPE (disclosed)

* The steps of the printed proofs (the set `C`, l.1429–1511; `φ` extended by charts) are not formalized here. For `𝔼₀`-manifolds, `M₁` connected, the
  printed route is in `GX/BTZ/Pgcd.lean`, `PpcmHausdorff.lean`, `Ppcm.lean`.
* The relation of l.1424 is not reflexive; the quotient is by the equivalence relation it generates, which is `x = y` or `x ∼ y` (`φ` is injective).
* l.224 defines « globally hyperbolic » by a topological hypersurface. The form used here gives a Cauchy surface, as a set
  (`GX.EGeZeroCausality.exists_isCauchySurface`); that it can be taken a hypersurface, and the converse, are in the scaffold of lean-causal, with no `sorry`.
* The manifolds of the instance are not connected.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned in `lake-manifest.json`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real

namespace EGeZeroExtensions.PgcdPpcm

open IsomFamily SingSubmanifold

attribute [local instance] btzE0Structure
attribute [local instance] EGeZeroBridge.causalStr

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

universe u v w y z

/-! ## 1. Morphisms: a lemma, and copies of a manifold -/

section Copy

/-- A continuous map `φ : N → P` is an a.e. morphism when `φ ∘ k` is one, `k` and `φ ∘ k` being open embeddings, `k` an a.e. morphism whose image
contains `reg(N)`. -/
theorem isAEMorphism_of_comp {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type v} [TopologicalSpace N]
    [SingularGXStructure 𝐆 𝐗 N] {P : Type w} [TopologicalSpace P] [SingularGXStructure 𝐆 𝐗 P] {k : M → N} {f : M → P} {φ : N → P}
    (hk : IsAEMorphism 𝐆 𝐗 k) (hko : IsOpenEmbedding k) (hkr : Reg 𝐆 𝐗 N ⊆ range k) (hf : IsAEMorphism 𝐆 𝐗 f) (hfo : IsOpenEmbedding f)
    (hφ : Continuous φ) (h : φ ∘ k = f) : IsAEMorphism 𝐆 𝐗 φ := by
  refine EGeZeroBridge.isAEMorphismOf_of_charts (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 N).1 (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 P).1 hφ (isPortly_reg 𝐆 𝐗 N)
    fun p hp => ?_
  obtain ⟨m, rfl⟩ := hkr hp
  have hm := (mem_reg_iff_of_isOpenEmbedding hko hk m).1 hp
  have hφk : ∀ q, φ (k q) = f q := congrFun h
  obtain ⟨c, hc, d, hd, h1, h2, g, hg⟩ := EGeZeroBridge.exists_charts hk hko hm
  obtain ⟨c', hc', d', hd', h1', h2', g', hg'⟩ := EGeZeroBridge.exists_charts hf hfo hm
  obtain ⟨a, ha⟩ := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 M).1.1.eventually_smul_eq hc hc' h1 h1'
  refine ⟨d, hd, d', hd', h2, by rw [hφk]; exact h2', g' * a * g⁻¹, ?_⟩
  rw [← hko.map_nhds_eq, eventually_map]
  filter_upwards [hg, hg', ha] with q e1 e2 e3
  rw [hφk, e2, e1, e3, mul_smul, mul_smul, inv_smul_smul]

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {T : Type v} [TopologicalSpace T]

/-- The charts of `M`, carried to `T` by a homeomorphism. -/
def copyAtlas (e : M ≃ₜ T) : Set (OpenPartialHomeomorph T 𝐗) := (fun c => c.lift_openEmbedding e.isOpenEmbedding) '' aeAtlas 𝐆 𝐗 M

/-- They are an a.e. atlas. -/
theorem isAEAtlas_copyAtlas (e : M ≃ₜ T) : IsAEAtlas 𝐆 (copyAtlas e) := by
  constructor
  · refine isGXAtlas_of_eventually ?_
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ x hx
    exact lift_eventually _ hc hc' hx
  · refine (EGeZeroBridge.isPortly_preimage e.symm (isPortly_reg 𝐆 𝐗 M)).mono (fun x hx => ?_) (isOpen_support _)
    obtain ⟨c, hc, hxc⟩ := mem_support.1 hx
    exact mem_support.2 ⟨_, ⟨c, hc, rfl⟩, e.symm x, hxc, e.apply_symm_apply x⟩

/-- The structure of `M`, carried to `T` by a homeomorphism. -/
@[reducible] noncomputable def copyStructure (e : M ≃ₜ T) : SingularGXStructure 𝐆 𝐗 T := ⟨_, (isAEAtlas_copyAtlas e).isMaximalAEAtlas_maximalAEAtlas⟩

/-- The homeomorphism is an isomorphism for this structure. -/
theorem isAEMorphism_copy (e : M ≃ₜ T) : letI := copyStructure e; IsAEMorphism 𝐆 𝐗 e :=
  letI := copyStructure e
  isAEMorphism_of_lift e.isOpenEmbedding fun c hc => (isAEAtlas_copyAtlas e).subset_maximalAEAtlas ⟨c, hc, rfl⟩

/-- A space homeomorphic to an `𝔼_{≥0}`-manifold, with the structure carried by the homeomorphism. -/
@[reducible] noncomputable def copyMfd (M : EGeZeroMfd.{u}) (e : M ≃ₜ T) : EGeZeroMfd.{v} :=
  letI := copyStructure e
  { carrier := T
    t2 := e.symm.isEmbedding.t2Space
    sc := e.symm.isEmbedding.secondCountableTopology
    isEManifold := fun x hx => by
      have h1 := isAEMorphism_copy e
      obtain ⟨m, rfl⟩ := e.surjective x
      obtain ⟨α, hα, h⟩ := M.isEManifold m ((Set.ext_iff.1 (h1.preimage_reg_sing e.isLocalHomeomorph).2 m).1 hx)
      exact ⟨α, hα, EGeZeroBridge.hasType_image h1 e.isOpenEmbedding h⟩ }

/-- **Each `𝔼_{≥0}`-manifold has an isomorphic copy in every universe**: its points are given by the sets of a countable basis that contain them. -/
theorem exists_copy (M : EGeZeroMfd.{u}) : ∃ (M' : EGeZeroMfd.{z}) (f : M → M'), IsAEMorphism 𝐆 𝐗 f ∧ Bijective f := by
  have hinj : Injective fun x : M => {U : countableBasis M | x ∈ (U : Set M)} := fun x y h => by
    exact (isBasis_countableBasis M).eq_iff.2 fun U hU => Set.ext_iff.1 h ⟨U, hU⟩
  haveI : Small.{z} M := small_of_injective hinj
  exact ⟨copyMfd M (Shrink.homeomorph M), _, isAEMorphism_copy _, (Shrink.homeomorph M).bijective⟩

end Copy

/-! ## 2. « Globally hyperbolic » -/

section GH

/-- The causality of an `𝔼_{≥0}`-manifold: the only one that is natural (l.528, `EGeZeroMfd.existsUnique_isSpacetime`). -/
noncomputable def causality (M : EGeZeroMfd.{u}) : Causal.Causality M := M.existsUnique_isSpacetime.choose

/-- It makes `M` a spacetime of `GX.EGeZeroBridge`. -/
theorem isSpacetime_causality (M : EGeZeroMfd.{u}) : EGeZeroBridge.IsSpacetime (causality M) := M.existsUnique_isSpacetime.choose_spec.1

/-- **`M` is globally hyperbolic** (l.224, as l.1539 uses it, DEC-358): `≤` is an order and the `J⁺(p) ∩ J⁻(q)` are compact. -/
def IsGH (M : EGeZeroMfd.{u}) : Prop := (causality M).GloballyHyperbolic

/-- There is no choice in it. -/
theorem isGH_iff {M : EGeZeroMfd.{u}} {C : Causal.Causality M} (h : EGeZeroBridge.IsSpacetime C) : IsGH M ↔ C.GloballyHyperbolic := by
  rw [IsGH, M.existsUnique_isSpacetime.unique (isSpacetime_causality M) h]

variable {M : EGeZeroMfd.{u}} {N : EGeZeroMfd.{v}} {ι : M → N}

/-- `M` with its causality, in lean-causal's words. -/
theorem isMassManifold (M : EGeZeroMfd.{u}) : Causal.SingularComponents.IsMassManifold (causality M) :=
  EGeZeroBridge.isSpacetime_iff_isMassManifold.1 (isSpacetime_causality M)

/-- `M` satisfies lean-causal's `SingularFlatAxioms`. -/
theorem singularFlatAxioms (M : EGeZeroMfd.{u}) : (causality M).SingularFlatAxioms (singType M) :=
  EGeZeroCausality.singularFlatAxioms (isSpacetime_causality M)

/-- An open embedding that is an a.e. morphism keeps and reflects the relations of its image. -/
theorem le_range_iff (hι : IsAEMorphism 𝐆 𝐗 ι) (hi : Injective ι) {V : Opens N} (hV : (V : Set N) = range ι) (a b : M) :
    (causality N).le V (ι a) (ι b) ↔ (causality M).le ⊤ a b :=
  (Causal.SingularCBG.rel_range_iff (isMassManifold M).covered (isMassManifold N).covered (isMassManifold M).causality_eq
    (isMassManifold N).causality_eq (EGeZeroBridge.isAEMorphism_iff_causal.1 hι) hi hV a b).1

/-- **`M` is globally hyperbolic if and only if its image is, as an open subset of `N`.** -/
theorem isGH_iff_range (hι : IsAEMorphism 𝐆 𝐗 ι) (hi : IsOpenEmbedding ι) {V : Opens N} (hV : (V : Set N) = range ι) :
    IsGH M ↔ (causality N).GloballyHyperbolicOn V := by
  refine ⟨fun h => Causal.SingularCBG.globallyHyperbolicOn_range (isMassManifold M).covered (isMassManifold N).covered
    (isMassManifold M).causality_eq (isMassManifold N).causality_eq (EGeZeroBridge.isAEMorphism_iff_causal.1 hι) hi.injective h hV, fun h => ?_⟩
  have hrel := le_range_iff hι hi.injective hV
  refine ⟨fun a b hab hba => hi.injective (h.1 ((hrel a b).2 hab) ((hrel b a).2 hba)), fun a b => ?_⟩
  rw [hi.isEmbedding.isCompact_iff]
  convert h.2 (ι a) (ι b)
  ext p
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hc
    exact Causal.Causality.mem_diamond.2 ⟨(hrel a c).2 h1, (hrel c b).2 h2⟩
  · intro hp
    obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hp
    obtain ⟨c, rfl⟩ : p ∈ range ι := hV ▸ (causality N).le_mem_right h1
    exact ⟨c, Causal.Causality.mem_diamond.2 ⟨(hrel a c).1 h1, (hrel c b).1 h2⟩, rfl⟩

/-- A bijective a.e. morphism keeps global hyperbolicity, both ways. -/
theorem isGH_iff_of_bijective (hι : IsAEMorphism 𝐆 𝐗 ι) (hb : Bijective ι) : IsGH M ↔ IsGH N :=
  (isGH_iff_range (V := ⊤) hι (isBTZEmbedding_of_bijective hι hb).isOpenEmbedding (by rw [hb.2.range_eq]; rfl)).trans
    Causal.Causality.globallyHyperbolicOn_top

/-- An open subset, with the induced structure, is globally hyperbolic if and only if it is one as an open subset. -/
theorem isGH_opens_iff {W : Opens M} : IsGH (M.opens W) ↔ (causality M).GloballyHyperbolicOn W :=
  isGH_iff_range (M := M.opens W) (isAEMorphism_opensSingular_val W) W.isOpen.isOpenEmbedding_subtypeVal Subtype.range_coe.symm

/-- **The image of a globally hyperbolic `M` by a BTZ-embedding is a future set**; nothing is asked of `N`. -/
theorem mem_range_of_le (hι : IsBTZEmbedding ι) (hG : IsGH M) {a : M} {q : N} (h : (causality N).le ⊤ (ι a) q) : q ∈ range ι :=
  Causal.SingularCBG.mem_range_of_le (isMassManifold M).covered (isMassManifold N).covered (isMassManifold M).causality_eq
    (isMassManifold N).causality_eq (EGeZeroBridge.isAEMorphism_iff_causal.1 hι.2) hι.injective hG (by
      rw [← EGeZeroBridge.singType_eq_sing]; exact hι.3) h

/-- … and the BTZ-embedding keeps and reflects `≤`. -/
theorem le_iff (hι : IsBTZEmbedding ι) (hG : IsGH M) (a b : M) : (causality N).le ⊤ (ι a) (ι b) ↔ (causality M).le ⊤ a b :=
  (Causal.SingularCBG.rel_iff_of_btz (isMassManifold M).covered (isMassManifold N).covered (isMassManifold M).causality_eq
    (isMassManifold N).causality_eq (EGeZeroBridge.isAEMorphism_iff_causal.1 hι.2) hι.injective hG (by
      rw [← EGeZeroBridge.singType_eq_sing]; exact hι.3) a b).1

/-- What global hyperbolicity of `M` gives in `N` from the points of the image. -/
theorem order_compact_of_range (hι : IsBTZEmbedding ι) (hG : IsGH M) (a : M) (q : N) :
    ((causality N).le ⊤ (ι a) q → (causality N).le ⊤ q (ι a) → ι a = q) ∧ IsCompact ((causality N).diamond ⊤ (ι a) q) := by
  constructor
  · intro h1 h2
    obtain ⟨b, rfl⟩ := mem_range_of_le hι hG h1
    exact congrArg ι (hG.1 ((le_iff hι hG _ _).1 h1) ((le_iff hι hG _ _).1 h2))
  · by_cases hq : q ∈ range ι
    · obtain ⟨b, rfl⟩ := hq
      convert (hG.2 a b).image hι.continuous
      ext p
      constructor
      · intro hp
        obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hp
        obtain ⟨c, rfl⟩ := mem_range_of_le hι hG h1
        exact ⟨c, Causal.Causality.mem_diamond.2 ⟨(le_iff hι hG _ _).1 h1, (le_iff hι hG _ _).1 h2⟩, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hc
        exact Causal.Causality.mem_diamond.2 ⟨(le_iff hι hG _ _).2 h1, (le_iff hι hG _ _).2 h2⟩
    · convert isCompact_empty (X := N)
      refine eq_empty_of_forall_notMem fun p hp => hq ?_
      obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hp
      exact mem_range_of_le hι hG ((causality N).le_trans h1 h2)

/-- **A manifold covered by the images of two BTZ-embeddings of globally hyperbolic manifolds is globally hyperbolic** (l.1512–1518): each image is a
future set, so a causal diamond is contained in the one that contains its first point. -/
theorem isGH_of_cover {M' : EGeZeroMfd.{w}} {κ : M' → N} (hι : IsBTZEmbedding ι) (hκ : IsBTZEmbedding κ) (hG : IsGH M) (hG' : IsGH M')
    (h : range ι ∪ range κ = univ) : IsGH N := by
  have hc : ∀ p, p ∈ range ι ∨ p ∈ range κ := fun p => h.ge (mem_univ p)
  refine ⟨fun p q h1 h2 => ?_, fun p q => ?_⟩
  · obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hc p
    exacts [(order_compact_of_range hι hG a q).1 h1 h2, (order_compact_of_range hκ hG' a q).1 h1 h2]
  · obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hc p
    exacts [(order_compact_of_range hι hG a q).2, (order_compact_of_range hκ hG' a q).2]

/-- `reg_{>0}(M)` is globally hyperbolic as soon as one BTZ-extension of `M` is. -/
theorem isGH_regPos (hι : IsBTZEmbedding ι) (hG : IsGH N) : IsGH (M.opens (regPos M)) := by
  have h1 := IsBTZEmbedding.comp (M := M.opens (regPos M)) hι isBTZEmbedding_regPos
  refine (isGH_iff_range (V := regPos N) h1.2 h1.isOpenEmbedding ?_).2 (E0AbsMax.globallyHyperbolicOn_reg (singularFlatAxioms N) hG rfl)
  ext p
  constructor
  · intro hp
    obtain ⟨m, rfl⟩ : p ∈ range ι := by_contra fun h => hp (hι.3 h)
    exact ⟨⟨m, fun hm => hp (hι.mem_singType_iff.2 hm)⟩, rfl⟩
  · rintro ⟨m, rfl⟩
    exact fun hm => m.2 (hι.mem_singType_iff.1 hm)

end GH

/-! ## 3. Maximal common sub-BTZ-extensions, for all manifolds (l.1332) -/

section Sub

variable {M₀ : EGeZeroMfd.{u}} {E₁ : BTZExtension.{u, v} M₀} {E₂ : BTZExtension.{u, w} M₀}

/-- Two common sub-extensions give one map to `M₂` on the points they share in `M₁`. -/
theorem b_eq_of_a_eq {Y : CommonSub.{u, v, w, y} E₁ E₂} {Z : CommonSub.{u, v, w, z} E₁ E₂} {q : Y.E.N} {r : Z.E.N} (h : Y.a q = Z.a r) :
    Y.b q = Z.b r := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hqU, hrV, hd⟩ := t2_separation hne
  have hO := (Y.ha.isOpenEmbedding.isOpenMap _ (hU.preimage Y.hb.continuous)).inter
    (Z.ha.isOpenEmbedding.isOpenMap _ (hV.preimage Z.hb.continuous))
  obtain ⟨_, ⟨⟨q', hq', h1⟩, ⟨r', hr', h2⟩⟩, ⟨m, rfl⟩⟩ :=
    E₁.isBTZ.dense_range.inter_open_nonempty _ hO ⟨Y.a q, ⟨q, hqU, rfl⟩, ⟨r, hrV, h.symm⟩⟩
  obtain rfl : q' = Y.E.ι m := Y.ha.injective (h1.trans (congrFun Y.comm₁ m).symm)
  obtain rfl : r' = Z.E.ι m := Z.ha.injective (h2.trans (congrFun Z.comm₁ m).symm)
  have h3 : E₂.ι m ∈ U := (congrFun Y.comm₂ m) ▸ hq'
  have h4 : E₂.ι m ∈ V := (congrFun Z.comm₂ m) ▸ hr'
  exact Set.disjoint_left.1 hd h3 h4

variable (E₁ E₂) in
/-- **There is always a maximal common sub-BTZ-extension**: the union of the images in `M₁` of all the common sub-extensions. No global
hyperbolicity; `M₀` connected or not. -/
theorem exists_isMaximal : ∃ X : CommonSub.{u, v, w, v} E₁ E₂, CommonSub.IsMaximal.{u, v, w, v, z} X := by
  suffices h : ∃ X : CommonSub.{u, v, w, v} E₁ E₂, CommonSub.IsMaximal.{u, v, w, v, v} X from h.imp fun _ h => h.of_universe
  obtain ⟨B, -, -⟩ := (CommonSub.base E₁ E₂).exists_opens
  set W : Opens E₁.N := ⟨⋃ Y : CommonSub.{u, v, w, v} E₁ E₂, range Y.a, isOpen_iUnion fun Y => Y.ha.isOpenEmbedding.isOpen_range⟩
  have hmem : ∀ (Y : CommonSub.{u, v, w, v} E₁ E₂) q, Y.a q ∈ W := fun Y q => mem_iUnion.2 ⟨Y, q, rfl⟩
  have hex : ∀ x : W, ∃ (Y : CommonSub.{u, v, w, v} E₁ E₂) (q : Y.E.N), Y.a q = x := fun x => by
    obtain ⟨Y, q, h⟩ := mem_iUnion.1 x.2; exact ⟨Y, q, h⟩
  choose Yx qx hx using hex
  set φ : W → E₂.N := fun x => (Yx x).b (qx x)
  have hφY : ∀ (Y : CommonSub.{u, v, w, v} E₁ E₂) q, φ ⟨Y.a q, hmem Y q⟩ = Y.b q := fun Y q => b_eq_of_a_eq (hx _)
  have hWc : (W : Set E₁.N)ᶜ ⊆ singType E₁.N 0 :=
    (compl_subset_compl.2 (subset_iUnion (fun Y : CommonSub.{u, v, w, v} E₁ E₂ => range Y.a) B)).trans B.ha.3
  have hv : IsBTZEmbedding (Subtype.val : E₁.N.opens W → E₁.N) := (isBTZEmbedding_val_iff W).2 hWc
  have hcont : Continuous φ := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨Y, q, h⟩ : ∃ (Y : CommonSub.{u, v, w, v} E₁ E₂) (q : Y.E.N), Y.a q = x := ⟨_, _, hx x⟩
    have ho : IsOpenEmbedding (fun q => (⟨Y.a q, hmem Y q⟩ : W)) :=
      IsOpenEmbedding.of_comp _ W.isOpen.isOpenEmbedding_subtypeVal Y.ha.isOpenEmbedding
    obtain rfl : (⟨Y.a q, hmem Y q⟩ : W) = x := Subtype.ext h
    exact ho.continuousAt_iff.1 (Y.hb.continuous.congr fun q => (hφY Y q).symm).continuousAt
  have hιW : ∀ m, E₁.ι m ∈ W := fun m => mem_of_eq (hmem B (B.E.ι m)) (congrFun B.comm₁ m)
  set i : M₀ → E₁.N.opens W := fun m => ⟨E₁.ι m, hιW m⟩
  have hi : IsBTZEmbedding i := IsBTZEmbedding.of_comp (κ := Subtype.val) hv (isAEMorphism_of_val_comp W E₁.isBTZ.2) E₁.isBTZ
  have hφi : φ ∘ i = E₂.ι := funext fun m => by
    have h1 : i m = ⟨B.a (B.E.ι m), hmem B _⟩ := Subtype.ext (congrFun B.comm₁ m).symm
    rw [comp_apply, h1, hφY]; exact congrFun B.comm₂ m
  have hφa : IsAEMorphism 𝐆 𝐗 (M := E₁.N.opens W) φ :=
    isAEMorphism_of_comp hi.2 hi.isOpenEmbedding hi.reg_subset_range E₂.isBTZ.2 E₂.isBTZ.isOpenEmbedding hcont hφi
  have hφb : IsBTZEmbedding (M := E₁.N.opens W) φ := by
    refine isBTZEmbedding_iff_isOpenEmbedding.2
      ⟨isOpenEmbedding_of_injOn_reg (E₁.N.opens W).isEManifold E₂.N.isEManifold hφa fun x hx y hy h => ?_, hφa,
        (compl_subset_compl.2 (by rw [← hφi]; exact range_comp_subset_range _ _)).trans E₂.isBTZ.3⟩
    obtain ⟨m, rfl⟩ := hi.reg_subset_range hx
    obtain ⟨n, rfl⟩ := hi.reg_subset_range hy
    rw [E₂.isBTZ.injective ((congrFun hφi m).symm.trans (h.trans (congrFun hφi n)))]
  exact ⟨⟨⟨E₁.N.opens W, i, hi⟩, Subtype.val, φ, hv, hφb, rfl, hφi⟩, CommonSub.isMaximal_iff.2 fun Y =>
    ⟨fun q => ⟨Y.a q, hmem Y q⟩, isAEMorphism_of_val_comp W Y.ha.2, rfl, funext fun q => hφY Y q⟩⟩

/-- Each common sub-extension has an equivalent one with carrier in a given universe. -/
theorem sub_exists_copy (X : CommonSub.{u, v, w, y} E₁ E₂) : ∃ Y : CommonSub.{u, v, w, z} E₁ E₂, X.Equivalent Y := by
  obtain ⟨N', f, hf, hb⟩ := exists_copy.{y, z} X.E.N
  obtain ⟨g, hg, hgb, h1, -⟩ := exists_inverse hf hb
  have hg' := isBTZEmbedding_of_bijective hg hgb
  refine ⟨⟨⟨N', f ∘ X.E.ι, (isBTZEmbedding_of_bijective hf hb).comp X.E.isBTZ⟩, X.a ∘ g, X.b ∘ g, X.ha.comp hg', X.hb.comp hg', ?_, ?_⟩, f,
    ⟨hf, ?_, ?_⟩, hb⟩
  · rw [comp_assoc, ← comp_assoc g, h1, id_comp, X.comm₁]
  · rw [comp_assoc, ← comp_assoc g, h1, id_comp, X.comm₂]
  · rw [comp_assoc, h1, comp_id]
  · rw [comp_assoc, h1, comp_id]

/-- A common sub-extension equivalent to a maximal one is maximal. -/
theorem exists_isMorphism_of_equivalent {X : CommonSub.{u, v, w, y} E₁ E₂} {Y : CommonSub.{u, v, w, z} E₁ E₂}
    (hX : ∀ Z : CommonSub.{u, v, w, v} E₁ E₂, ∃ φ, Z.IsMorphism X φ) (h : X.Equivalent Y) {Z : CommonSub E₁ E₂} : ∃ φ, Z.IsMorphism Y φ := by
  obtain ⟨Z', ψ, hψ, -⟩ := sub_exists_copy.{u, v, w, _, v} Z
  obtain ⟨θ, hθ⟩ := hX Z'
  obtain ⟨χ, hχ, -⟩ := h
  exact ⟨_, hχ.comp (hθ.comp hψ)⟩

/-- **Maximal in the sense of the order** (nothing strictly above): each morphism `X → Y` is bijective. -/
def IsOrderMaximal (X : CommonSub.{u, v, w, y} E₁ E₂) : Prop :=
  ∀ (Y : CommonSub.{u, v, w, z} E₁ E₂) (φ : X.E.N → Y.E.N), X.IsMorphism Y φ → Bijective φ

/-- **« Maximal » in the sense of the order is « maximal » as printed at l.1336, always**, whatever the universe `z` of the manifolds compared. -/
theorem isMaximal_iff_isOrderMaximal {X : CommonSub.{u, v, w, y} E₁ E₂} :
    CommonSub.IsMaximal.{u, v, w, y, z} X ↔ IsOrderMaximal.{u, v, w, y, z} X := by
  refine ⟨fun h Y φ hφ => h.bijective hφ, fun h => CommonSub.isMaximal_iff.2 fun Z => ?_⟩
  obtain ⟨X₀, hX₀⟩ := exists_isMaximal.{u, v, w, v} E₁ E₂
  obtain ⟨X₁, hX₁⟩ := sub_exists_copy.{u, v, w, v, z} X₀
  obtain ⟨φ, hφ⟩ := exists_isMorphism_of_equivalent (fun Z => (hX₀ Z).imp fun _ h => h.1) hX₁ (Z := X)
  obtain ⟨ψ, hψ, -⟩ := CommonSub.Equivalent.symm ⟨φ, hφ, h X₁ φ hφ⟩
  obtain ⟨θ, hθ⟩ := exists_isMorphism_of_equivalent (fun Z => (hX₀ Z).imp fun _ h => h.1) hX₁ (Z := Z)
  exact ⟨_, hψ.comp hθ⟩

end Sub

/-! ## 4. Minimal common over-BTZ-extensions, for all manifolds (l.1417) -/

section Over

variable {M₀ : EGeZeroMfd.{u}} {E₁ : BTZExtension.{u, v} M₀} {E₂ : BTZExtension.{u, w} M₀}

/-- **A minimal common over-BTZ-extension**, l.1417, not defined in the text; here dual to l.1336: for every common over-extension `M'` there is an
injective morphism `M → M'`. -/
def IsMinimal (X : CommonOver.{u, v, w, y} E₁ E₂) : Prop := ∀ Y : CommonOver.{u, v, w, z} E₁ E₂, ∃ φ, X.IsMorphism Y φ ∧ Injective φ

/-- The same, among the globally hyperbolic ones: « minimal among such extensions ». -/
def IsMinimalGH (X : CommonOver.{u, v, w, y} E₁ E₂) : Prop := ∀ Y : CommonOver.{u, v, w, z} E₁ E₂, IsGH Y.N → ∃ φ, X.IsMorphism Y φ ∧ Injective φ

/-- **Minimal in the sense of the order**, nothing strictly below: each morphism `M' → M` is bijective. -/
def IsOrderMinimal (X : CommonOver.{u, v, w, y} E₁ E₂) : Prop :=
  ∀ (Y : CommonOver.{u, v, w, z} E₁ E₂) (φ : Y.N → X.N), Y.IsMorphism X φ → Bijective φ

/-- The same, among the globally hyperbolic ones. -/
def IsOrderMinimalGH (X : CommonOver.{u, v, w, y} E₁ E₂) : Prop :=
  ∀ (Y : CommonOver.{u, v, w, z} E₁ E₂) (φ : Y.N → X.N), IsGH Y.N → Y.IsMorphism X φ → Bijective φ

/-- `M` is the union of the images of `M₁` and `M₂`. -/
def Covers (X : CommonOver.{u, v, w, y} E₁ E₂) : Prop := range X.a ∪ range X.b = univ

/-- **The union of the images of `M₁` and `M₂`** in a common over-extension is one. -/
theorem exists_union (Z : CommonOver.{u, v, w, y} E₁ E₂) : ∃ (X : CommonOver.{u, v, w, y} E₁ E₂) (φ : X.N → Z.N), Covers X ∧ X.IsMorphism Z φ ∧
    range φ = range Z.a ∪ range Z.b := by
  set W : Opens Z.N := ⟨range Z.a ∪ range Z.b, Z.ha.isOpenEmbedding.isOpen_range.union Z.hb.isOpenEmbedding.isOpen_range⟩
  have hv : IsBTZEmbedding (Subtype.val : Z.N.opens W → Z.N) := (isBTZEmbedding_val_iff W).2 ((compl_subset_compl.2 subset_union_left).trans Z.ha.3)
  set a : E₁.N → Z.N.opens W := fun p => ⟨Z.a p, Or.inl ⟨p, rfl⟩⟩
  set b : E₂.N → Z.N.opens W := fun p => ⟨Z.b p, Or.inr ⟨p, rfl⟩⟩
  refine ⟨⟨Z.N.opens W, a, b, IsBTZEmbedding.of_comp (ι := a) (κ := Subtype.val) hv (isAEMorphism_of_val_comp W Z.ha.2) Z.ha,
    IsBTZEmbedding.of_comp (ι := b) (κ := Subtype.val) hv (isAEMorphism_of_val_comp W Z.hb.2) Z.hb, funext fun m => Subtype.ext (congrFun Z.comm m)⟩,
    Subtype.val, eq_univ_of_forall ?_, ⟨hv.2, rfl, rfl⟩, Subtype.range_coe⟩
  rintro ⟨_, ⟨p, rfl⟩ | ⟨p, rfl⟩⟩
  exacts [Or.inl ⟨p, rfl⟩, Or.inr ⟨p, rfl⟩]

/-- The points where `M₁` and `M₂` meet are the same in all the common over-extensions. -/
theorem meet {X : CommonOver.{u, v, w, y} E₁ E₂} (Y : CommonOver.{u, v, w, z} E₁ E₂) {s : E₁.N} {t : E₂.N} (h : X.a s = X.b t) : Y.a s = Y.b t := by
  obtain ⟨S, -, hS⟩ := CommonOver.exists_isMaximal.{u, v, w, y, 0} X
  obtain ⟨q, rfl⟩ : s ∈ range S.a := hS ▸ ⟨t, h.symm⟩
  obtain rfl : S.b q = t := X.hb.injective ((congrFun (X.comp_eq S) q).symm.trans h)
  exact congrFun (Y.comp_eq S) q

/-- **The union has a morphism to every common over-extension.** -/
theorem Covers.exists_isMorphism {X : CommonOver.{u, v, w, y} E₁ E₂} (hX : Covers X) (Y : CommonOver.{u, v, w, z} E₁ E₂) : ∃ φ, X.IsMorphism Y φ := by
  classical
  have hc : ∀ p, p ∈ range X.a ∨ p ∈ range X.b := fun p => Eq.ge hX (mem_univ p)
  have hex : ∀ p : X.N, ∃ q : Y.N, (∀ s, X.a s = p → Y.a s = q) ∧ ∀ t, X.b t = p → Y.b t = q := fun p => by
    obtain ⟨s, rfl⟩ | ⟨t, rfl⟩ := hc p
    · exact ⟨Y.a s, fun s' h => congrArg _ (X.ha.injective h), fun t h => (meet Y h.symm).symm⟩
    · exact ⟨Y.b t, fun s h => meet Y h, fun t' h => congrArg _ (X.hb.injective h)⟩
  choose φ h1 h2 using hex
  have ha : φ ∘ X.a = Y.a := funext fun s => (h1 _ s rfl).symm
  have hb : φ ∘ X.b = Y.b := funext fun t => (h2 _ t rfl).symm
  have hφ : Continuous φ := continuous_iff_continuousAt.2 fun p => by
    obtain ⟨s, rfl⟩ | ⟨t, rfl⟩ := hc p
    · exact X.ha.isOpenEmbedding.continuousAt_iff.1 (ha ▸ Y.ha.continuous.continuousAt)
    · exact X.hb.isOpenEmbedding.continuousAt_iff.1 (hb ▸ Y.hb.continuous.continuousAt)
  exact ⟨φ, isAEMorphism_of_comp X.ha.2 X.ha.isOpenEmbedding X.ha.reg_subset_range Y.ha.2 Y.ha.isOpenEmbedding hφ ha, ha, hb⟩

/-- Two common over-extensions covered by `M₁` and `M₂` are equivalent. -/
theorem Covers.equivalent {X : CommonOver.{u, v, w, y} E₁ E₂} {Y : CommonOver.{u, v, w, z} E₁ E₂} (hX : Covers X) (hY : Covers Y) : X.Equivalent Y := by
  obtain ⟨φ, hφ⟩ := hX.exists_isMorphism Y
  obtain ⟨ψ, hψ⟩ := hY.exists_isMorphism X
  exact ⟨φ, hφ, hφ.bijective_of_isMorphism hψ⟩

/-- A common over-extension is covered as soon as one with a morphism onto it is. -/
theorem Covers.of_surjective {X : CommonOver.{u, v, w, y} E₁ E₂} {Y : CommonOver.{u, v, w, z} E₁ E₂} (hX : Covers X) {φ : X.N → Y.N}
    (hφ : X.IsMorphism Y φ) (hs : Surjective φ) : Covers Y := by
  refine eq_univ_of_forall fun q => ?_
  obtain ⟨p, rfl⟩ := hs q
  obtain ⟨s, rfl⟩ | ⟨t, rfl⟩ : p ∈ range X.a ∪ range X.b := Eq.ge hX (mem_univ p)
  exacts [Or.inl ⟨s, (congrFun hφ.2.1 s).symm⟩, Or.inr ⟨t, (congrFun hφ.2.2 t).symm⟩]

/-- Each common over-extension has an equivalent one with carrier in a given universe. -/
theorem over_exists_copy (X : CommonOver.{u, v, w, y} E₁ E₂) : ∃ Y : CommonOver.{u, v, w, z} E₁ E₂, X.Equivalent Y := by
  obtain ⟨N', f, hf, hb⟩ := exists_copy.{y, z} X.N
  have hf' := isBTZEmbedding_of_bijective hf hb
  exact ⟨⟨N', f ∘ X.a, f ∘ X.b, hf'.comp X.ha, hf'.comp X.hb, by rw [comp_assoc, X.comm, comp_assoc]⟩, f, ⟨hf, rfl, rfl⟩, hb⟩

/-- **« Minimal » in each sense is « `M` is the union of the images of `M₁` and `M₂` »**; no global hyperbolicity. -/
theorem isMinimal_tfae (X : CommonOver.{u, v, w, y} E₁ E₂) : List.TFAE [IsMinimal.{u, v, w, y, z} X, IsOrderMinimal.{u, v, w, y, z} X, Covers X] := by
  tfae_have 3 → 1 := fun h Y => (h.exists_isMorphism Y).imp fun _ hφ => ⟨hφ, hφ.isBTZEmbedding.injective⟩
  tfae_have 1 → 2 := fun h Y φ hφ => by
    obtain ⟨ψ, hψ, -⟩ := h Y
    exact hφ.bijective_of_isMorphism hψ
  tfae_have 2 → 3 := fun h => by
    obtain ⟨Y, φ, hY, hφ, -⟩ := exists_union X
    obtain ⟨Y', χ, hχ, hb⟩ := over_exists_copy.{u, v, w, y, z} Y
    exact (hY.of_surjective hχ hb.2).of_surjective ((hφ.comp (CommonOver.Equivalent.symm ⟨χ, hχ, hb⟩).choose_spec.1))
      (h Y' _ (hφ.comp (CommonOver.Equivalent.symm ⟨χ, hχ, hb⟩).choose_spec.1)).2
  tfae_finish

/-- **With `M₁` and `M₂` globally hyperbolic the five senses of « minimal » are one**: among all the common over-extensions or among the globally
hyperbolic ones, « a morphism to each » or « nothing strictly below », or the union of the images. -/
theorem isMinimal_tfae_of_isGH (h₁ : IsGH E₁.N) (h₂ : IsGH E₂.N) (X : CommonOver.{u, v, w, y} E₁ E₂) :
    List.TFAE [IsMinimal.{u, v, w, y, z} X, IsOrderMinimal.{u, v, w, y, z} X, IsMinimalGH.{u, v, w, y, z} X, IsOrderMinimalGH.{u, v, w, y, z} X,
      Covers X] := by
  have h := isMinimal_tfae.{u, v, w, y, z} X
  -- the union, in the universe `z`
  obtain ⟨Y, φ, hY, hφ⟩ : ∃ (Y : CommonOver.{u, v, w, z} E₁ E₂) (φ : Y.N → X.N), Covers Y ∧ Y.IsMorphism X φ := by
    obtain ⟨Y, φ, hY, hφ, -⟩ := exists_union X
    obtain ⟨Y', χ, hχ, hb⟩ := over_exists_copy.{u, v, w, y, z} Y
    obtain ⟨χ', hχ', -⟩ := CommonOver.Equivalent.symm ⟨χ, hχ, hb⟩
    exact ⟨Y', _, hY.of_surjective hχ hb.2, hφ.comp hχ'⟩
  have hG : IsGH Y.N := isGH_of_cover Y.ha Y.hb h₁ h₂ hY
  tfae_have 1 ↔ 2 := h.out 0 1
  tfae_have 1 ↔ 5 := h.out 0 2
  tfae_have 1 → 3 := fun h Y _ => h Y
  tfae_have 2 → 4 := fun h Y φ _ => h Y φ
  tfae_have 4 → 5 := fun h => hY.of_surjective hφ (h Y φ hG hφ).2
  tfae_have 3 → 5 := fun h => by
    obtain ⟨ψ, hψ, -⟩ := h Y hG
    exact hY.of_surjective hφ (hφ.bijective_of_isMorphism hψ).2
  tfae_finish

end Over

/-! ## 5. A common over-extension of two globally hyperbolic BTZ-extensions -/

section MaxExtension

/-- **The maximal BTZ-extension `E` of `R`** (`GX.EGeZeroBridge.btz_ext_nonneg`): every globally hyperbolic BTZ-extension of `R` has a BTZ-embedding in
`E` over `R`, since its own maximal extension is one of `R`, by composition. -/
theorem exists_max (R : EGeZeroMfd.{u}) (hR : IsGH R) : ∃ E : BTZExtension.{u, u} R, IsGH E.N ∧
    ∀ (P : EGeZeroMfd.{u}) (ι : R → P), IsGH P → IsBTZEmbedding ι → ∃ g : P → E.N, IsBTZEmbedding g ∧ g ∘ ι = E.ι := by
  obtain ⟨N, _, _, D, φ, hD, hφ, -, hu⟩ := EGeZeroBridge.btz_ext_nonneg.{u, u, u} (isSpacetime_causality R) hR
  have hφ' := (bridge_isBTZEmbedding_iff (isSpacetime_causality R) hD).1 hφ
  refine ⟨⟨.ofSpacetime hD, φ, hφ'.2.2⟩, (isGH_iff hD).2 hφ'.2.1, fun P ι hP hι => ?_⟩
  obtain ⟨N', _, _, D', ψ, hD', hψ, hm, -⟩ := EGeZeroBridge.btz_ext_nonneg.{u, u, u} (isSpacetime_causality P) hP
  have hψ' := (bridge_isBTZEmbedding_iff (isSpacetime_causality P) hD').1 hψ
  have hψι := IsBTZEmbedding.comp (P := .ofSpacetime hD') hψ'.2.2 hι
  obtain ⟨a, ⟨ha, -, haφ⟩, -⟩ := hu N' D' (ψ ∘ ι) hD' ((bridge_isBTZEmbedding_iff (isSpacetime_causality R) hD').2 ⟨hR, hψ'.2.1, hψι⟩) hm
  exact ⟨a ∘ ψ, IsBTZEmbedding.comp (N := .ofSpacetime hD') (P := .ofSpacetime hD)
    (isBTZEmbedding_of_bijective (M := .ofSpacetime hD') (N := .ofSpacetime hD) ha a.bijective) hψ'.2.2, haφ⟩

variable {M₀ : EGeZeroMfd.{u}} {E₁ : BTZExtension.{u, v} M₀} {E₂ : BTZExtension.{u, w} M₀}

/-- **Two globally hyperbolic BTZ-extensions of `M₀` have a globally hyperbolic common over-BTZ-extension**: the maximal BTZ-extension of
`reg_{>0}(M₀)`. `M₀` is not asked globally hyperbolic: `reg_{>0}(M₀) = reg_{>0}(M₁)` is. -/
theorem exists_commonOver (h₁ : IsGH E₁.N) (h₂ : IsGH E₂.N) : ∃ Z : CommonOver.{u, v, w, u} E₁ E₂, IsGH Z.N := by
  have hr : IsBTZEmbedding (Subtype.val : M₀.opens (regPos M₀) → M₀) := isBTZEmbedding_regPos
  obtain ⟨E, hE, hu⟩ := exists_max (M₀.opens (regPos M₀)) (isGH_regPos E₁.isBTZ h₁)
  obtain ⟨P₁, f₁, hf₁, hb₁⟩ := exists_copy.{v, u} E₁.N
  obtain ⟨P₂, f₂, hf₂, hb₂⟩ := exists_copy.{w, u} E₂.N
  have hf₁' := isBTZEmbedding_of_bijective hf₁ hb₁
  have hf₂' := isBTZEmbedding_of_bijective hf₂ hb₂
  obtain ⟨g₁, hg₁, hc₁⟩ := hu P₁ (f₁ ∘ E₁.ι ∘ Subtype.val) ((isGH_iff_of_bijective hf₁ hb₁).1 h₁) (hf₁'.comp (E₁.isBTZ.comp hr))
  obtain ⟨g₂, hg₂, hc₂⟩ := hu P₂ (f₂ ∘ E₂.ι ∘ Subtype.val) ((isGH_iff_of_bijective hf₂ hb₂).1 h₂) (hf₂'.comp (E₂.isBTZ.comp hr))
  have ha := hg₁.comp hf₁'
  have hb := hg₂.comp hf₂'
  refine ⟨⟨E.N, g₁ ∘ f₁, g₂ ∘ f₂, ha, hb, ?_⟩, hE⟩
  exact hr.ext (ha.comp E₁.isBTZ).continuous (hb.comp E₂.isBTZ).continuous (hc₁.trans hc₂.symm)

end MaxExtension

/-! ## 6. The two propositions -/

section Main

variable {M₀ : EGeZeroMfd.{u}} {E₁ : BTZExtension.{u, v} M₀} {E₂ : BTZExtension.{u, w} M₀}

/-- In every common over-extension, `M₁ ∧ M₂` is the intersection. -/
theorem range_a_eq {X : CommonSub.{u, v, w, y} E₁ E₂} (hX : CommonSub.IsMaximal.{u, v, w, y, v} X) (Z : CommonOver.{u, v, w, z} E₁ E₂) :
    range X.a = Z.a ⁻¹' range Z.b := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, rfl⟩; exact ⟨X.b q, (congrFun (Z.comp_eq X) q).symm⟩
  · obtain ⟨S, -, hS⟩ := CommonOver.exists_isMaximal.{u, v, w, z, 0} Z
    obtain ⟨φ, hφ, -⟩ := hX S
    rw [← hS, ← hφ.2.1]; exact range_comp_subset_range _ _

/-- **`M₁ ∧ M₂` is globally hyperbolic** (l.1365–1375), when `M₁` and `M₂` are. The printed statement does not say it, the printed proof does. In a common
over-extension the image of `M₂` is a future set, so `M₁ ∧ M₂` is one in `M₁`. -/
theorem isGH_of_isMaximal (h₁ : IsGH E₁.N) (h₂ : IsGH E₂.N) {X : CommonSub.{u, v, w, y} E₁ E₂} (hX : CommonSub.IsMaximal.{u, v, w, y, v} X) :
    IsGH X.E.N := by
  obtain ⟨Z, -⟩ := exists_commonOver h₁ h₂
  have hr := range_a_eq hX Z
  refine (isGH_iff_range (V := ⟨range X.a, X.ha.isOpenEmbedding.isOpen_range⟩) X.ha.2 X.ha.isOpenEmbedding rfl).2
    (E0AbsMax.globallyHyperbolicOn_of_causallyConvexIn h₁ (singularFlatAxioms E₁.N).causallyArcConnected ⟨fun _ _ => trivial, fun p hp q _ s hs => ?_⟩)
  have h1 := (Causal.Causality.mem_diamond.1 hs).1
  show s ∈ range X.a
  rw [hr]
  obtain ⟨t, ht⟩ : p ∈ Z.a ⁻¹' range Z.b := hr ▸ hp
  exact mem_range_of_le Z.hb h₂ (a := t) (by rw [ht]; exact (le_iff Z.ha h₁ p s).2 h1)

variable (E₁ E₂) in
/-- The sets of l.1351: `M ⊆ M₁` open, globally hyperbolic, `i(M₀) ⊆ M`, with a BTZ-embedding `φ_M : M → M₂` that is `j ∘ i⁻¹` on `i(M₀)`. -/
def IsPrintedDomain (W : Opens E₁.N) (φ : E₁.N.opens W → E₂.N) : Prop :=
  IsGH (E₁.N.opens W) ∧ range E₁.ι ⊆ W ∧ IsBTZEmbedding φ ∧ ∀ (m : M₀) (hm : E₁.ι m ∈ W), φ ⟨E₁.ι m, hm⟩ = E₂.ι m

variable (E₁ E₂) in
/-- **The printed `M₁ ∧ M₂`** (l.1351): the union of these sets. -/
def printedInf : Set E₁.N := ⋃ W ∈ {W : Opens E₁.N | ∃ φ, IsPrintedDomain E₁ E₂ W φ}, (W : Set E₁.N)

/-- **The printed `M₁ ∧ M₂` is the maximal common sub-extension**, as a subset of `M₁`, and the printed `φ` is its map to `M₂`. -/
theorem range_eq_printedInf (h₁ : IsGH E₁.N) (h₂ : IsGH E₂.N) {X : CommonSub.{u, v, w, y} E₁ E₂} (hX : CommonSub.IsMaximal.{u, v, w, y, v} X) :
    range X.a = printedInf E₁ E₂ ∧ ∀ W φ, IsPrintedDomain E₁ E₂ W φ → ∀ q (hq : X.a q ∈ W), φ ⟨X.a q, hq⟩ = X.b q := by
  -- a printed domain is a common sub-extension
  have key : ∀ W φ, IsPrintedDomain E₁ E₂ W φ → ∃ Y : CommonSub.{u, v, w, v} E₁ E₂, ∃ e : E₁.N.opens W → Y.E.N, Y.a ∘ e = Subtype.val ∧ Y.b ∘ e = φ := by
    rintro W φ ⟨-, hW, hφ, hφi⟩
    have hv : IsBTZEmbedding (Subtype.val : E₁.N.opens W → E₁.N) := (isBTZEmbedding_val_iff W).2 ((compl_subset_compl.2 hW).trans E₁.isBTZ.3)
    set i : M₀ → E₁.N.opens W := fun m => ⟨E₁.ι m, hW ⟨m, rfl⟩⟩
    have hi : IsBTZEmbedding i := IsBTZEmbedding.of_comp (κ := Subtype.val) hv (isAEMorphism_of_val_comp W E₁.isBTZ.2) E₁.isBTZ
    exact ⟨⟨⟨E₁.N.opens W, i, hi⟩, Subtype.val, φ, hv, hφ, rfl, funext fun m => hφi m _⟩, id, rfl, rfl⟩
  refine ⟨Subset.antisymm ?_ (iUnion₂_subset ?_), fun W φ h q hq => ?_⟩
  · set W : Opens E₁.N := ⟨range X.a, X.ha.isOpenEmbedding.isOpen_range⟩
    set κ : X.E.N → E₁.N.opens W := fun q => ⟨X.a q, q, rfl⟩
    have hκ : IsAEMorphism 𝐆 𝐗 κ := isAEMorphism_of_val_comp W X.ha.2
    have hκb : Bijective κ := ⟨fun p q h => X.ha.injective (congrArg Subtype.val h), fun ⟨_, q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩
    obtain ⟨g, hg, hgb, h3, h4⟩ := exists_inverse hκ hκb
    refine subset_iUnion₂_of_subset W ⟨X.b ∘ g, (isGH_iff_of_bijective hκ hκb).1 (isGH_of_isMaximal h₁ h₂ hX), ?_,
      X.hb.comp (isBTZEmbedding_of_bijective hg hgb), fun m hm => ?_⟩ subset_rfl
    · rintro _ ⟨m, rfl⟩; exact ⟨X.E.ι m, congrFun X.comm₁ m⟩
    · have h5 : (⟨E₁.ι m, hm⟩ : W) = κ (X.E.ι m) := Subtype.ext (congrFun X.comm₁ m).symm
      rw [h5]
      exact (congrArg X.b (congrFun h3 _)).trans (congrFun X.comm₂ m)
  · rintro W ⟨φ, h⟩ p hp
    obtain ⟨Y, e, he, -⟩ := key W φ h
    obtain ⟨ψ, hψ, -⟩ := hX Y
    exact ⟨ψ (e ⟨p, hp⟩), (congrFun hψ.2.1 _).trans (congrFun he _)⟩
  · obtain ⟨Y, e, he, he'⟩ := key W φ h
    exact (congrFun he' _).symm.trans (b_eq_of_a_eq (congrFun he _))

/-- Maximal among the globally hyperbolic common sub-extensions. -/
def IsMaximalGH (X : CommonSub.{u, v, w, y} E₁ E₂) : Prop :=
  ∀ Y : CommonSub.{u, v, w, z} E₁ E₂, IsGH Y.E.N → ∃ φ : Y.E.N → X.E.N, Y.IsMorphism X φ ∧ Injective φ

/-- The same, in the sense of the order. -/
def IsOrderMaximalGH (X : CommonSub.{u, v, w, y} E₁ E₂) : Prop :=
  ∀ (Y : CommonSub.{u, v, w, z} E₁ E₂) (φ : X.E.N → Y.E.N), IsGH Y.E.N → X.IsMorphism Y φ → Bijective φ

/-- **With `M₁` and `M₂` globally hyperbolic all the senses of « maximal » are one**: l.1336 as printed, the sense of the order, both among the
globally hyperbolic ones only, and « the image in `M₁` is the printed `M₁ ∧ M₂` ». -/
theorem isMaximal_tfae (h₁ : IsGH E₁.N) (h₂ : IsGH E₂.N) (X : CommonSub.{u, v, w, y} E₁ E₂) :
    List.TFAE [CommonSub.IsMaximal.{u, v, w, y, z} X, IsOrderMaximal.{u, v, w, y, z} X, IsMaximalGH.{u, v, w, y, z} X,
      IsOrderMaximalGH.{u, v, w, y, z} X, range X.a = printedInf E₁ E₂] := by
  obtain ⟨X₀, hX₀⟩ := exists_isMaximal.{u, v, w, v} E₁ E₂
  have hG := isGH_of_isMaximal h₁ h₂ hX₀
  obtain ⟨X₁, χ, hχ, hχb⟩ := sub_exists_copy.{u, v, w, v, z} X₀
  have hG₁ : IsGH X₁.E.N := (isGH_iff_of_bijective hχ.1 hχb).1 hG
  obtain ⟨φ, hφ, -⟩ := hX₀.of_universe X
  -- `X` is maximal as soon as its morphism to `X₀` is onto
  have key : Surjective φ → CommonSub.IsMaximal.{u, v, w, y, z} X := fun hs => CommonSub.isMaximal_iff.2 fun Z => by
    obtain ⟨ψ, hψ, -⟩ := CommonSub.Equivalent.symm ⟨φ, hφ, hφ.isBTZEmbedding.injective, hs⟩
    obtain ⟨θ, hθ, -⟩ := hX₀.of_universe Z
    exact ⟨_, hψ.comp hθ⟩
  tfae_have 1 ↔ 2 := isMaximal_iff_isOrderMaximal
  tfae_have 1 → 3 := fun h Y _ => h Y
  tfae_have 2 → 4 := fun h Y φ _ => h Y φ
  tfae_have 3 → 1 := fun h => by
    obtain ⟨ψ, hψ, -⟩ := h X₁ hG₁
    exact key (hφ.bijective_of_isMorphism (hψ.comp hχ)).2
  tfae_have 4 → 1 := fun h => key fun q => by
    obtain ⟨p, hp⟩ := (h X₁ _ hG₁ (hχ.comp hφ)).2 (χ q)
    exact ⟨p, hχb.1 hp⟩
  tfae_have 1 → 5 := fun h => by
    obtain ⟨ψ, hψ, -⟩ := h X₁
    rw [← (range_eq_printedInf h₁ h₂ hX₀).1, ← hφ.2.1, (hφ.bijective_of_isMorphism (hψ.comp hχ)).2.range_comp]
  tfae_have 5 → 1 := fun h => key fun q => by
    obtain ⟨p, hp⟩ : X₀.a q ∈ range X.a := by rw [h, ← (range_eq_printedInf h₁ h₂ hX₀).1]; exact ⟨q, rfl⟩
    exact ⟨p, X₀.ha.injective ((congrFun hφ.2.1 p).trans hp)⟩
  tfae_finish

/-- `btzprop:pgcd` (`BTZ_1.tex:1341`): two globally hyperbolic BTZ-extensions `M₁`, `M₂` of `M₀` have a maximal common sub-BTZ-extension. It is globally
hyperbolic, its image in `M₁` is the printed `M₁ ∧ M₂`, and every maximal one is equivalent to it, by one morphism only. That `M₀` is globally
hyperbolic is not used; for the first clause nothing is (`exists_isMaximal`). -/
theorem btzprop_pgcd (h₁ : IsGH E₁.N) (h₂ : IsGH E₂.N) : ∃ X : CommonSub.{u, v, w, v} E₁ E₂, CommonSub.IsMaximal.{u, v, w, v, z} X ∧ IsGH X.E.N ∧
    range X.a = printedInf E₁ E₂ ∧ ∀ Y : CommonSub.{u, v, w, y} E₁ E₂, CommonSub.IsMaximal.{u, v, w, y, z} Y →
      ∃! φ : X.E.N → Y.E.N, X.IsMorphism Y φ ∧ Bijective φ := by
  obtain ⟨X, hX⟩ := exists_isMaximal.{u, v, w, v} E₁ E₂
  refine ⟨X, hX.of_universe, isGH_of_isMaximal h₁ h₂ hX, (range_eq_printedInf h₁ h₂ hX).1, fun Y hY => ?_⟩
  have h5 := ((isMaximal_tfae h₁ h₂ Y).out 0 4).1 hY
  have hY' : CommonSub.IsMaximal.{u, v, w, y, v} Y := ((isMaximal_tfae h₁ h₂ Y).out 0 4).2 h5
  obtain ⟨φ, hφ, hb⟩ := hX.of_universe.equivalent hY'
  exact ⟨φ, ⟨hφ, hb⟩, fun ψ hψ => hψ.1.unique hφ⟩

/-- `btzprop:ppcm` (`BTZ_1.tex:1415`): two globally hyperbolic BTZ-extensions `M₁`, `M₂` of `M₀` have a globally hyperbolic common over-BTZ-extension
which is minimal among such extensions, and it is unique up to equivalence, by one morphism only, « minimal » having one sense or the other
(`isMinimal_tfae_of_isGH`: they are the same). That `M₀` is globally hyperbolic is not used. -/
theorem btzprop_ppcm (h₁ : IsGH E₁.N) (h₂ : IsGH E₂.N) : ∃ X : CommonOver.{u, v, w, y} E₁ E₂, IsGH X.N ∧
    IsMinimalGH.{u, v, w, y, z} X ∧ IsOrderMinimalGH.{u, v, w, y, z} X ∧
    ∀ Y : CommonOver.{u, v, w, z} E₁ E₂, IsMinimalGH.{u, v, w, z, z} Y ∨ IsOrderMinimalGH.{u, v, w, z, z} Y →
      ∃! φ : X.N → Y.N, X.IsMorphism Y φ ∧ Bijective φ := by
  obtain ⟨Z, -⟩ := exists_commonOver h₁ h₂
  obtain ⟨U, -, hU, -, -⟩ := exists_union Z
  obtain ⟨X, χ, hχ, hb⟩ := over_exists_copy.{u, v, w, u, y} U
  have hX := hU.of_surjective hχ hb.2
  have ht := isMinimal_tfae_of_isGH.{u, v, w, y, z} h₁ h₂ X
  refine ⟨X, isGH_of_cover X.ha X.hb h₁ h₂ hX, (ht.out 2 4).2 hX, (ht.out 3 4).2 hX, fun Y hY => ?_⟩
  have ht' := isMinimal_tfae_of_isGH.{u, v, w, z, z} h₁ h₂ Y
  obtain ⟨φ, hφ, hb⟩ := hX.equivalent (hY.elim (ht'.out 2 4).1 (ht'.out 3 4).1)
  exact ⟨φ, ⟨hφ, hb⟩, fun ψ hψ => hψ.1.unique hφ⟩

/-! ### The printed `M₁ ∨ M₂` -/

/-- The relation of l.1424 on `M₁ ⊔ M₂`: `x ∼ y` if `φ(x) = y` or `φ(y) = x`, `φ : M₁ ∧ M₂ → M₂`. -/
def glueRel (X : CommonSub.{u, v, w, y} E₁ E₂) (s t : E₁.N ⊕ E₂.N) : Prop :=
  ∃ q, (s = .inl (X.a q) ∧ t = .inr (X.b q)) ∨ (t = .inl (X.a q) ∧ s = .inr (X.b q))

/-- **The printed `M₁ ∨ M₂ = (M₁ ⊔ M₂)/∼`** (l.1424), with the quotient topology; `∼` is not reflexive, the quotient is by the equivalence relation it
generates. -/
abbrev Glued (X : CommonSub.{u, v, w, y} E₁ E₂) : Type (max v w) := Quot (glueRel X)

/-- `π₁ : M₁ → M₁ ∨ M₂`. -/
def glueL (X : CommonSub.{u, v, w, y} E₁ E₂) : E₁.N → Glued X := fun p => Quot.mk _ (.inl p)

/-- `π₂ : M₂ → M₁ ∨ M₂`. -/
def glueR (X : CommonSub.{u, v, w, y} E₁ E₂) : E₂.N → Glued X := fun p => Quot.mk _ (.inr p)

/-- The printed quotient is homeomorphic to the union in any common over-extension, over `M₁` and `M₂`. -/
theorem exists_glueHomeo {X : CommonSub.{u, v, w, y} E₁ E₂} (hX : CommonSub.IsMaximal.{u, v, w, y, v} X) {Z : CommonOver.{u, v, w, z} E₁ E₂}
    (hZ : Covers Z) : ∃ h : Glued X ≃ₜ Z.N, h ∘ glueL X = Z.a ∧ h ∘ glueR X = Z.b := by
  have hX' := Z.comp_eq X
  set f : E₁.N ⊕ E₂.N → Z.N := Sum.elim Z.a Z.b with hf
  have hr : ∀ s t, glueRel X s t → f s = f t := by
    rintro _ _ ⟨q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [congrFun hX' q, (congrFun hX' q).symm]
  have hmeet : ∀ s t, Z.a s = Z.b t → (Quot.mk _ (.inl s) : Glued X) = Quot.mk _ (.inr t) := fun s t h => by
    obtain ⟨q, rfl⟩ : s ∈ range X.a := by rw [range_a_eq hX Z]; exact ⟨t, h.symm⟩
    obtain rfl : X.b q = t := Z.hb.injective ((congrFun hX' q).symm.trans h)
    exact Quot.sound ⟨q, Or.inl ⟨rfl, rfl⟩⟩
  have hfo : IsOpenMap f := Z.ha.isOpenEmbedding.isOpenMap.sumElim Z.hb.isOpenEmbedding.isOpenMap
  have hfc : Continuous f := Z.ha.continuous.sumElim Z.hb.continuous
  have hb : Bijective (Quot.lift f hr) := by
    constructor
    · rintro ⟨s | s⟩ ⟨t | t⟩ h
      · exact congrArg _ (congrArg _ (Z.ha.injective h))
      · exact hmeet s t h
      · exact (hmeet t s (Eq.symm h)).symm
      · exact congrArg _ (congrArg _ (Z.hb.injective h))
    · intro p
      obtain ⟨s, rfl⟩ | ⟨t, rfl⟩ : p ∈ range Z.a ∪ range Z.b := Eq.ge hZ (mem_univ p)
      exacts [⟨Quot.mk _ (.inl s), rfl⟩, ⟨Quot.mk _ (.inr t), rfl⟩]
  have ho : IsOpenMap (Quot.lift f hr) := fun U hU => by
    have : Quot.lift f hr '' U = f '' (Quot.mk _ ⁻¹' U) := by
      ext p
      constructor
      · rintro ⟨⟨s⟩, hs, rfl⟩; exact ⟨s, hs, rfl⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨_, hs, rfl⟩
    rw [this]; exact hfo _ (hU.preimage continuous_quot_mk)
  exact ⟨(Equiv.ofBijective _ hb).toHomeomorphOfContinuousOpen (continuous_quot_lift hr hfc) ho, rfl, rfl⟩

/-- Two structures with the same charts are equal. -/
theorem str_ext {T : Type u} [TopologicalSpace T] {s s' : SingularGXStructure 𝐆 𝐗 T} (h : s.aeAtlas = s'.aeAtlas) : s = s' := by
  cases s; cases s'; cases h; rfl

/-- **The printed `M₁ ∨ M₂` is the minimal common over-BTZ-extension** (l.1422–1520): the quotient `(M₁ ⊔ M₂)/∼` along the maximal common sub-extension is
Hausdorff, has one structure for which `π₁` and `π₂` are a.e. morphisms, is with it a globally hyperbolic `𝔼_{≥0}`-manifold, a common
over-BTZ-extension by `π₁` and `π₂`, and minimal. -/
theorem printed_ppcm (h₁ : IsGH E₁.N) (h₂ : IsGH E₂.N) {X : CommonSub.{u, v, w, y} E₁ E₂} (hX : range X.a = printedInf E₁ E₂) :
    ∃ (_ : T2Space (Glued X)) (_ : SecondCountableTopology (Glued X)) (s : SingularGXStructure 𝐆 𝐗 (Glued X))
      (hE : BTZType.IsEManifold (Glued X) {α | 0 ≤ α}) (ha : IsBTZEmbedding (glueL X)) (hb : IsBTZEmbedding (glueR X))
      (hc : glueL X ∘ E₁.ι = glueR X ∘ E₂.ι), IsGH ⟨Glued X, hE⟩ ∧
      IsMinimal.{u, v, w, max v w, z} (⟨⟨Glued X, hE⟩, glueL X, glueR X, ha, hb, hc⟩ : CommonOver.{u, v, w, max v w} E₁ E₂) ∧
      ∀ s' : SingularGXStructure 𝐆 𝐗 (Glued X), (letI := s'; IsAEMorphism 𝐆 𝐗 (glueL X)) → s' = s := by
  have hX' : CommonSub.IsMaximal.{u, v, w, y, v} X := ((isMaximal_tfae h₁ h₂ X).out 0 4).2 hX
  obtain ⟨Z₀, -⟩ := exists_commonOver h₁ h₂
  obtain ⟨Z, -, hZ, -, -⟩ := exists_union Z₀
  obtain ⟨h, hl, hr⟩ := exists_glueHomeo hX' hZ
  letI s : SingularGXStructure 𝐆 𝐗 (Glued X) := copyStructure h.symm
  haveI t2 : T2Space (Glued X) := (copyMfd Z.N h.symm).t2
  haveI sc : SecondCountableTopology (Glued X) := (copyMfd Z.N h.symm).sc
  have hE : BTZType.IsEManifold (Glued X) {α | 0 ≤ α} := (copyMfd Z.N h.symm).isEManifold
  let Q : EGeZeroMfd.{max v w} := ⟨Glued X, hE⟩
  have hQ : IsBTZEmbedding (N := Q) h.symm := isBTZEmbedding_of_bijective (N := Q) (isAEMorphism_copy h.symm) h.symm.bijective
  have hl' : h.symm ∘ Z.a = glueL X := funext fun p => by rw [← hl]; exact h.symm_apply_apply _
  have hr' : h.symm ∘ Z.b = glueR X := funext fun p => by rw [← hr]; exact h.symm_apply_apply _
  have ha : IsBTZEmbedding (N := Q) (glueL X) := hl' ▸ hQ.comp (P := Q) Z.ha
  have hb : IsBTZEmbedding (N := Q) (glueR X) := hr' ▸ hQ.comp (P := Q) Z.hb
  have hc : glueL X ∘ E₁.ι = glueR X ∘ E₂.ι := by rw [← hl', ← hr', comp_assoc, Z.comm, comp_assoc]
  have hcov : Covers (⟨Q, glueL X, glueR X, ha, hb, hc⟩ : CommonOver E₁ E₂) := by
    refine eq_univ_of_forall ?_
    rintro ⟨p | p⟩
    exacts [Or.inl ⟨p, rfl⟩, Or.inr ⟨p, rfl⟩]
  have ha₁ := ha.2
  have ha₂ := IsBTZEmbedding.isOpenEmbedding (N := Q) ha
  have ha₃ := IsBTZEmbedding.reg_subset_range (N := Q) ha
  haveI : LocallyConnectedSpace (Glued X) := hE.locallyConnectedSpace
  refine ⟨t2, sc, s, hE, ha, hb, hc, isGH_of_cover ha hb h₁ h₂ hcov, ((isMinimal_tfae _).out 0 2).2 hcov, fun s' hs' => ?_⟩
  -- the identity is an a.e. morphism for the two structures
  have h1 : IsAEMorphismOf 𝐆 s.aeAtlas s'.aeAtlas (id : Glued X → Glued X) :=
    @isAEMorphism_of_comp _ _ _ (Glued X) _ s (Glued X) _ s' _ _ _ ha₁ ha₂ ha₃ hs' ha₂ continuous_id rfl
  have h2 : IsAEMorphismOf 𝐆 s'.aeAtlas s'.aeAtlas (id : Glued X → Glued X) := letI := s'; isAEMorphism_id (M := Glued X)
  exact str_ext (IsAEMorphismOf.eq_of_isMaximalAEAtlas s'.isMaximalAEAtlas_aeAtlas s.isMaximalAEAtlas_aeAtlas h2 h1)

end Main

/-! ## 7. An instance with `M₁ ≠ M₂` -/

section Instance

/-- A globally hyperbolic `M` without a closed set `S` that contains the past of its points is globally hyperbolic. -/
theorem isGH_opens_of_past {M : EGeZeroMfd.{u}} (hG : IsGH M) {W : Opens M} (hW : ∀ p q, (causality M).le ⊤ p q → p ∈ W → q ∈ W) :
    IsGH (M.opens W) :=
  isGH_opens_iff.2 (E0AbsMax.globallyHyperbolicOn_of_causallyConvexIn hG (singularFlatAxioms M).causallyArcConnected
    ⟨fun _ _ => trivial, fun p hp _ _ _ hs => hW p _ (Causal.Causality.mem_diamond.1 hs).1 hp⟩)

/-- **The propositions are not vacuous nor trivial.** Let `N` be globally hyperbolic with two BTZ points `t₁`, `t₂` that have no common past. Take
`p₁ < t₁`, `p₂ < t₂`, `M₁ = N ∖ J⁻(p₁)`, `M₂ = N ∖ J⁻(p₂)`, `M₀ = reg_{>0}(N)`. All are globally hyperbolic, neither of `M₁`, `M₂` embeds in the other
over `M₀`, `M₁ ∧ M₂` is none of `M₀`, `M₁`, `M₂`, and `M₁ ∨ M₂` none of `M₁`, `M₂`. -/
theorem exists_instance_of {N : EGeZeroMfd.{u}} (hG : IsGH N) {t₁ t₂ : N} (h₁ : t₁ ∈ singType N 0) (h₂ : t₂ ∈ singType N 0)
    (hno : ∀ p, (causality N).le ⊤ p t₁ → (causality N).le ⊤ p t₂ → False) :
    ∃ (E₁ E₂ : BTZExtension.{u, u} (N.opens (regPos N))) (X : CommonSub.{u, u, u, u} E₁ E₂) (Z : CommonOver.{u, u, u, u} E₁ E₂),
      IsGH (N.opens (regPos N)) ∧ IsGH E₁.N ∧ IsGH E₂.N ∧
      (¬ ∃ φ : E₁.N → E₂.N, Continuous φ ∧ φ ∘ E₁.ι = E₂.ι) ∧ (¬ ∃ φ : E₂.N → E₁.N, Continuous φ ∧ φ ∘ E₂.ι = E₁.ι) ∧
      (CommonSub.IsMaximal.{u, u, u, u, z} X ∧ IsGH X.E.N ∧ ¬ Surjective X.E.ι ∧ ¬ Surjective X.a ∧ ¬ Surjective X.b) ∧
      (IsMinimal.{u, u, u, u, z} Z ∧ IsGH Z.N ∧ ¬ Surjective Z.a ∧ ¬ Surjective Z.b) := by
  have hS := singularFlatAxioms N
  set C := causality N
  obtain ⟨p₁, hp₁, hne₁⟩ : ∃ p, C.le ⊤ p t₁ ∧ p ≠ t₁ := by
    obtain ⟨⟨u, -, hu⟩, -⟩ := hS.singularPastAt t₁ h₁; exact ⟨u 0, (hu 0).1, (hu 0).2⟩
  obtain ⟨p₂, hp₂, hne₂⟩ : ∃ p, C.le ⊤ p t₂ ∧ p ≠ t₂ := by
    obtain ⟨⟨u, -, hu⟩, -⟩ := hS.singularPastAt t₂ h₂; exact ⟨u 0, (hu 0).1, (hu 0).2⟩
  -- the complement of the past of a BTZ point
  let W : N → Opens N := fun p => ⟨(C.Jminus ⊤ {p})ᶜ, (hG.isClosed_Jminus_singleton hS.tarentin p).isOpen_compl⟩
  have hWm : ∀ p q, q ∈ W p ↔ ¬ C.le ⊤ q p := fun p q => not_congr Causal.Precausality.mem_Jminus_singleton
  have hWG : ∀ p, IsGH (N.opens (W p)) := fun p => isGH_opens_of_past hG fun q r h hq => (hWm p r).2 fun h' => (hWm p q).1 hq (C.le_trans h h')
  have hWc : ∀ {p}, p ∈ singType N 0 → (W p : Set N)ᶜ ⊆ singType N 0 := fun {p} hp q hq =>
    hS.mem_sing_zero_of_le hp (not_not.1 (mt (hWm p q).2 hq))
  have hs₁ := hS.mem_sing_zero_of_le h₁ hp₁
  have hs₂ := hS.mem_sing_zero_of_le h₂ hp₂
  have hRc : (regPos N : Set N)ᶜ ⊆ singType N 0 := by show (singType N 0)ᶜᶜ ⊆ _; rw [compl_compl]
  have hRW : ∀ {p}, p ∈ singType N 0 → regPos N ≤ W p := fun hp => compl_subset_comm.1 (hWc hp)
  let E₁ : BTZExtension.{u, u} (N.opens (regPos N)) := ⟨N.opens (W p₁), _, isBTZEmbedding_opensInclusion (hRW hs₁) hRc⟩
  let E₂ : BTZExtension.{u, u} (N.opens (regPos N)) := ⟨N.opens (W p₂), _, isBTZEmbedding_opensInclusion (hRW hs₂) hRc⟩
  have hv₁ : IsBTZEmbedding (Subtype.val : N.opens (W p₁) → N) := (isBTZEmbedding_val_iff _).2 (hWc hs₁)
  have hv₂ : IsBTZEmbedding (Subtype.val : N.opens (W p₂) → N) := (isBTZEmbedding_val_iff _).2 (hWc hs₂)
  let Z : CommonOver.{u, u, u, u} E₁ E₂ := ⟨N, Subtype.val, Subtype.val, hv₁, hv₂, rfl⟩
  have hra : range Z.a = W p₁ := Subtype.range_coe
  have hrb : range Z.b = W p₂ := Subtype.range_coe
  have hG₁ : IsGH E₁.N := hWG p₁
  have hG₂ : IsGH E₂.N := hWG p₂
  -- the points
  have a11 : p₁ ∉ W p₁ := fun h => (hWm _ _).1 h (C.le_refl trivial)
  have a22 : p₂ ∉ W p₂ := fun h => (hWm _ _).1 h (C.le_refl trivial)
  have a12 : p₁ ∈ W p₂ := (hWm _ _).2 fun h => hno p₁ hp₁ (C.le_trans h hp₂)
  have a21 : p₂ ∈ W p₁ := (hWm _ _).2 fun h => hno p₂ (C.le_trans h hp₁) hp₂
  have b1 : t₁ ∈ W p₁ := (hWm _ _).2 fun h => hne₁ (hG.1 hp₁ h)
  have b2 : t₁ ∈ W p₂ := (hWm _ _).2 fun h => hno t₁ (C.le_refl trivial) (C.le_trans h hp₂)
  have hcov : Covers Z := by
    refine eq_univ_of_forall fun q => ?_
    rw [hra, hrb]
    by_contra h
    have h3 : ¬ q ∈ W p₁ ∧ ¬ q ∈ W p₂ := not_or.1 h
    rw [hWm, hWm, not_not, not_not] at h3
    exact hno q (C.le_trans h3.1 hp₁) (C.le_trans h3.2 hp₂)
  obtain ⟨X, hX⟩ := exists_isMaximal.{u, u, u, u} E₁ E₂
  have hXr := range_a_eq hX Z
  refine ⟨E₁, E₂, X, Z, isGH_regPos isBTZEmbedding_id hG, hG₁, hG₂, ?_, ?_, ⟨hX.of_universe, isGH_of_isMaximal hG₁ hG₂ hX, ?_, ?_, ?_⟩,
    ((isMinimal_tfae Z).out 0 2).2 hcov, hG, ?_, ?_⟩
  · rintro ⟨φ, hφ, h⟩
    have h3 : Z.b ∘ φ = Z.a := E₁.isBTZ.ext (hv₂.continuous.comp hφ) hv₁.continuous (by rw [comp_assoc, h]; rfl)
    exact a22 (mem_of_eq (φ ⟨p₂, a21⟩).2 (congrFun h3 ⟨p₂, a21⟩))
  · rintro ⟨φ, hφ, h⟩
    have h3 : Z.a ∘ φ = Z.b := E₂.isBTZ.ext (hv₁.continuous.comp hφ) hv₂.continuous (by rw [comp_assoc, h]; rfl)
    exact a11 (mem_of_eq (φ ⟨p₁, a12⟩).2 (congrFun h3 ⟨p₁, a12⟩))
  · intro h
    obtain ⟨q, hq⟩ : (⟨t₁, b1⟩ : W p₁) ∈ range X.a := by rw [hXr]; exact ⟨⟨t₁, b2⟩, rfl⟩
    obtain ⟨m, rfl⟩ := h q
    exact (mem_of_eq m.2 (congrArg Subtype.val ((congrFun X.comm₁ m).symm.trans hq)) : t₁ ∈ regPos N) h₁
  · intro h
    have h3 : (⟨p₂, a21⟩ : W p₁) ∈ range X.a := h _
    rw [hXr] at h3
    obtain ⟨q, hq⟩ := h3
    exact a22 (mem_of_eq q.2 hq)
  · intro h
    obtain ⟨q, hq⟩ := h ⟨p₁, a12⟩
    exact a11 (mem_of_eq (X.a q).2 ((congrFun (Z.comp_eq X) q).trans (congrArg Z.b hq)))
  · intro h
    obtain ⟨q, hq⟩ := h p₁
    exact a11 (mem_of_eq q.2 hq)
  · intro h
    obtain ⟨q, hq⟩ := h p₂
    exact a22 (mem_of_eq q.2 hq)

attribute [local instance] sumStructure

/-- For `α > 0`, `α ≠ 2π`: `N = 𝔼_α ⊔ 𝔼₀ ⊔ 𝔼₀`, a BTZ point in each `𝔼₀`. `reg_{>0}(N)` has massive points of type `α`. -/
theorem exists_two_lines {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) :
    ∃ (N : EGeZeroMfd.{0}) (t₁ t₂ : N), IsGH N ∧ t₁ ∈ singType N 0 ∧ t₂ ∈ singType N 0 ∧
      (∀ p, (causality N).le ⊤ p t₁ → (causality N).le ⊤ p t₂ → False) ∧ (singType (N.opens (regPos N)) α).Nonempty := by
  let a : AIdx := some ⟨α, h0⟩
  have ha : a ≠ twoPi := fun h => h2 (congrArg Subtype.val (Option.some_injective _ h))
  have hA := EGeZeroBridge.isSpacetime_model a
  have hO := EGeZeroBridge.isSpacetime_model none
  have hAO := EGeZeroBridge.isSpacetime_sum hA hO (EGeZeroBridge.absolutelyMinimal_sum hA.4 hO.4)
  have hN := EGeZeroBridge.isSpacetime_sum hAO hO (EGeZeroBridge.absolutelyMinimal_sum hAO.4 hO.4)
  obtain ⟨x, hx⟩ := exists_mem_sing ha
  obtain ⟨y, hy⟩ := exists_mem_sing (a := none) (by simp [twoPi])
  have hy' : y ∈ singType (EAll none) 0 := ⟨hy, EGeZeroBridge.hasType_model none y⟩
  let N : EGeZeroMfd.{0} := .ofSpacetime hN
  have hC : causality N = _ := N.existsUnique_isSpacetime.unique (isSpacetime_causality N) hN
  refine ⟨N, Sum.inl (Sum.inr y), Sum.inr y, (isGH_iff hN).2 (EGeZeroBridge.globallyHyperbolic_sum (EGeZeroBridge.globallyHyperbolic_sum
    (EGeZeroBridge.globallyHyperbolic_model a) (EGeZeroBridge.globallyHyperbolic_model none)) (EGeZeroBridge.globallyHyperbolic_model none)), ?_, ?_, ?_, ?_⟩
  · exact EGeZeroBridge.mem_singType_image isAEMorphism_inl IsOpenEmbedding.inl
      (EGeZeroBridge.mem_singType_image (M := EAll none) (N := EAll a ⊕ EAll none) isAEMorphism_inr IsOpenEmbedding.inr hy')
  · exact EGeZeroBridge.mem_singType_image (M := EAll none) (N := (EAll a ⊕ EAll none) ⊕ EAll none) isAEMorphism_inr IsOpenEmbedding.inr hy'
  · rw [hC]
    rintro (p | p) h h'
    exacts [h'.elim, h.elim]
  · have h3 : (Sum.inl (Sum.inl x) : (EAll a ⊕ EAll none) ⊕ EAll none) ∈ singType N α :=
      EGeZeroBridge.mem_singType_image isAEMorphism_inl IsOpenEmbedding.inl
        (EGeZeroBridge.mem_singType_image (M := EAll a) (N := EAll a ⊕ EAll none) isAEMorphism_inl IsOpenEmbedding.inl ⟨hx, EGeZeroBridge.hasType_model a x⟩)
    rw [IsBTZEmbedding.singType_eq_image (M := N.opens (regPos N)) isBTZEmbedding_regPos h0.ne'] at h3
    obtain ⟨m, hm, -⟩ := h3
    exact ⟨m, hm⟩

/-- **An instance of the two propositions, with massive points**, for `α > 0`, `α ≠ 2π`: `M₀`, `M₁`, `M₂` are globally hyperbolic, `M₀` has massive points
of type `α`, there is no continuous map `M₁ → M₂` nor `M₂ → M₁` over `M₀`; the maximal common sub-extension is none of `M₀`, `M₁`, `M₂`, the minimal common
over-extension none of `M₁`, `M₂`. -/
theorem exists_instance {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) :
    ∃ (M₀ : EGeZeroMfd.{0}) (E₁ E₂ : BTZExtension.{0, 0} M₀) (X : CommonSub.{0, 0, 0, 0} E₁ E₂) (Z : CommonOver.{0, 0, 0, 0} E₁ E₂),
      (singType M₀ α).Nonempty ∧ IsGH M₀ ∧ IsGH E₁.N ∧ IsGH E₂.N ∧
      (¬ ∃ φ : E₁.N → E₂.N, Continuous φ ∧ φ ∘ E₁.ι = E₂.ι) ∧ (¬ ∃ φ : E₂.N → E₁.N, Continuous φ ∧ φ ∘ E₂.ι = E₁.ι) ∧
      (CommonSub.IsMaximal.{0, 0, 0, 0, z} X ∧ IsGH X.E.N ∧ ¬ Surjective X.E.ι ∧ ¬ Surjective X.a ∧ ¬ Surjective X.b) ∧
      (IsMinimal.{0, 0, 0, 0, z} Z ∧ IsGH Z.N ∧ ¬ Surjective Z.a ∧ ¬ Surjective Z.b) := by
  obtain ⟨N, t₁, t₂, hG, h₁, h₃, hno, hα⟩ := exists_two_lines h0 h2
  obtain ⟨E₁, E₂, X, Z, h⟩ := exists_instance_of hG h₁ h₃ hno
  exact ⟨_, E₁, E₂, X, Z, hα, h⟩

end Instance
end EGeZeroExtensions.PgcdPpcm
end GX
