import GX.BTZ.E0Class
import GX.BTZ.EGeZeroExtensions
import GX.BTZ.MaxExtensionGeZero

/-!
# btz § 2.3, l.1048: Cauchy-maximal iff `𝔼_A`-maximal, for every `𝔼_A`-manifold, and then BTZ-maximal

Target `T-btz-egezero-cauchy-abs-max` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**, standard axioms, no hypothesis stands
for a theorem.

* **`btzprop:cauchy_abs_max`** — l.1048–1053, in a corrected form (DEC-364): `cauchy_abs_max_over`, `btzprop_cauchy_abs_max`, for every set `A` of
  angles, massive particles and BTZ lines. Each component of the targets `N` of l.1044 meets the image of `M`; for `M` connected, `N` is connected, as in
  the proof (l.1056). With the letter of l.1044 the row is false (`false_of_isEAMaximalLetter`).

> Let $A\subset \RR_+$ and let $M$ be a $\mass{A}$-manifold. We says that $M$ is $\mass{A}$-maximal if for every globally hyperbolic
> $\mass{A}$-manifold $N$ and for every a.e. $\mass{}$-morphism $\varphi:M\rightarrow N$ we have: $\varphi$ is an embedding $\Rightarrow$ $\varphi$ is an
> isomorphism. (l.1044–1045)
>
> Let $A\subset \RR_+$ and let $M$ be a globally hyperbolic Cauchy-compact $\mass{A}$-manifold. The following are equivalent: (i) $M$ is Cauchy-maximal
> (ii) $M$ is $\mass{A}$-maximal. (l.1048–1051)
>
> We assume without loss of generality that $M\subset N$ and that $M$ and $N$ are connected and orientable. (l.1056)

**The proof** of (i) ⇒ (ii) is that of `GX.E0AbsMax.isE0Maximal_of_isE0CauchyMaximal`: the image in `N` of a compact Cauchy surface of `M` is compact,
connected and locally Cauchy, so it is a Cauchy surface of `N`, by lean-causal's lemma K (`isCauchySurface_image`). It replaces the smooth splitting,
O'Neill's Lemma 45 and the intersection theory of l.1058–1070. (ii) ⇒ (i) is « by definition » (l.1055).

## Main declarations

* `IsEAMaximal M A` (l.1044, `N` connected), `IsEAMaximalOver M A` (`N` with each component met by `M`), `IsEAMaximalLetter M A` (no condition on `N`);
  `IsCauchyCompact`. Cauchy-maximal is `GX.E0Class.IsCauchyMaximal C A` (l.233–234).
* `btzprop_cauchy_abs_max`: `M` connected. `isEAMaximal_of_isCauchyMaximal`: (i) ⇒ (ii) for `M` not empty, connected or not.
* `cauchy_abs_max_over`: the equivalence for `M` connected or not, with `IsEAMaximalOver`. For `M` connected its targets are the connected ones.
* `false_of_isEAMaximalLetter`: no globally hyperbolic `𝔼_A`-manifold is `𝔼_A`-maximal to the letter, for `M → M ⊔ 𝕄` is an embedding.
* `isBTZMaximal_of_isCauchyMaximal`: Cauchy-compact and Cauchy-maximal, connected or not, gives BTZ-maximal (l.1273), used at l.1278.
* `Pillow`: `ℝ × P`, `P = (ℂ/ℤ[i])/±1` the flat sphere with four cone points of angle `π`, is an `𝔼_π`-manifold with four singular lines
  (`mem_sing_iff`), globally hyperbolic, with the compact Cauchy surfaces `{a} × P`.

## Hypothesis checklist

| paper | here |
|---|---|
| `A ⊂ ℝ₊` | ✓ every `A : Set ℝ`; the types are `≥ 0` by `IsSpacetime` |
| `𝔼_A`-manifold: Hausdorff, second countable, a type of `A` at each singular point (l.261–273) | ✓ `IsSpacetime C`, `IsEManifold M A`; ⚠ reading: « embeds » (l.271) is « embeds as an open subset » (DEC-350) |
| globally hyperbolic (l.224) | ⚠ reading: `GloballyHyperbolic`, causal with compact diamonds (DEC-358), for `M` and `N` |
| Cauchy-compact (l.227): a compact smooth spacelike Cauchy surface | ⚠ weakened: a compact Cauchy surface (`IsCauchyCompact`) |
| Cauchy-maximal (l.233–234) | ✓ `IsCauchyMaximal C A`: each Cauchy embedding in an `𝔼_A`-manifold, connected or not, is onto; the same for each `A` that contains the types of `M` |
| `φ` an a.e. morphism and an embedding (l.1044) | ✓ `IsEmbedding`; the same as injective (`GX.EGeZeroExtensions.isEmbedding_iff_injective`) |
| `φ` is an isomorphism | ✓ `IsIsom`: a homeomorphism, a.e. morphism in the two directions |
| `N` arbitrary (l.1044), connected (l.1056) | ⚠ corrected: connected (DEC-125 (e)), or each component met by `φ(M)` (DEC-364); needed |
| `M` connected (l.1056) | ✓ carried in `btzprop_cauchy_abs_max`; not in `cauchy_abs_max_over` |

## SCOPE (disclosed)

* For `M` not connected the right notion is `IsEAMaximalOver`: with connected targets only, (ii) ⇒ (i) fails, by hand. Take `M = {t < 0} × (P ⊔ T²)`, `T²` a
  flat torus: a connected `N` would have a Cauchy surface that meets singular lines and one that does not, so there is none, and `IsEAMaximal` is empty.
* `M` is in `Type`, as in `IsCauchyMaximal`; in (i) ⇒ (ii) and for BTZ-maximal the targets are in any universe. A second countable manifold has a copy
  in `Type`.
* Instances here, all with `A = {π}` and massive points: `exists_instance_true`, where (i) and (ii) hold; `exists_instance_false`, where both fail;
  `exists_instance_components`, not connected. None of them has a BTZ line; with six, `A = {0}`, see `GX.LevelFour.exists_level_four_maximal`. The first is
  given by the existence of a maximal Cauchy extension; that `ℝ × P` itself is Cauchy-maximal is not proved.
* `Pillow` proves that `{a} × P` is a compact Cauchy surface; not that it is smooth and spacelike (l.227), which the theorems do not ask.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned in `lake-manifest.json`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real

namespace EGeZeroAbsMax

open EGeZeroBridge IsomFamily SingSubmanifold E0Class
open Causal.SingularComponents (Pieces comp pieces_components isConnected_comp)

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

universe u v w

/-! ## 1. Definitions -/

section Defs

attribute [local instance] causalStr

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type v} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]

/-- An isomorphism: a homeomorphism which is an a.e. morphism, as its inverse. -/
def IsIsom (φ : M → N) : Prop := ∃ a : M ≃ₜ N, ⇑a = φ ∧ IsAEMorphism 𝐆 𝐗 a ∧ IsAEMorphism 𝐆 𝐗 a.symm

variable (M) in
/-- **`𝔼_A`-maximal** (`BTZ_1.tex:1044`), the targets `N` connected (l.1056): each a.e. morphism of `M` to a globally hyperbolic `𝔼_A`-manifold which is an
embedding is an isomorphism. -/
def IsEAMaximal (A : Set ℝ) : Prop :=
  ∀ (N : Type w) [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] (D : Causal.Causality N) (φ : M → N), IsSpacetime D → D.GloballyHyperbolic →
    BTZType.IsEManifold N A → ConnectedSpace N → IsAEMorphism 𝐆 𝐗 φ → IsEmbedding φ → IsIsom φ

variable (M) in
/-- The same for the targets `N`, connected or not, each component of which meets the image of `M`. -/
def IsEAMaximalOver (A : Set ℝ) : Prop :=
  ∀ (N : Type w) [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] (D : Causal.Causality N) (φ : M → N), IsSpacetime D → D.GloballyHyperbolic →
    BTZType.IsEManifold N A → (∀ y : N, (connectedComponent y ∩ range φ).Nonempty) → IsAEMorphism 𝐆 𝐗 φ → IsEmbedding φ → IsIsom φ

variable (M) in
/-- **L.1044 to the letter**: no condition on the components of the targets. No globally hyperbolic `𝔼_A`-manifold satisfies it
(`false_of_isEAMaximalLetter`). -/
def IsEAMaximalLetter (A : Set ℝ) : Prop :=
  ∀ (N : Type w) [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] (D : Causal.Causality N) (φ : M → N), IsSpacetime D → D.GloballyHyperbolic →
    BTZType.IsEManifold N A → IsAEMorphism 𝐆 𝐗 φ → IsEmbedding φ → IsIsom φ

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- **Cauchy-compact** (`BTZ_1.tex:227`), in the weakest sense: a compact Cauchy surface, neither smooth nor spacelike. -/
def IsCauchyCompact (C : Causal.Causality M) : Prop := ∃ S : Set M, C.IsCauchySurface S ∧ IsCompact S

/-- For spacetimes an injective a.e. morphism that is onto is an isomorphism. -/
theorem isIsom_of_surjective {C : Causal.Causality M} {D : Causal.Causality N} (hC : IsSpacetime C) (hD : IsSpacetime D) {φ : M → N}
    (hφ : IsAEMorphism 𝐆 𝐗 φ) (hi : Injective φ) (hs : Surjective φ) : IsIsom φ := by
  haveI := hC.t2; haveI := hD.t2
  have ho := (EGeZeroExtensions.isEmbedding_iff_injective hC.isEManifold hD.isEManifold hφ).2.2 hi
  let a : M ≃ₜ N := (Equiv.ofBijective φ ⟨hi, hs⟩).toHomeomorphOfIsInducing ho.isInducing
  exact ⟨a, rfl, hφ, IsAEMorphism.symm_of_homeomorph (φ := a) hφ⟩

/-- An isomorphism is onto. -/
theorem IsIsom.surjective {φ : M → N} (h : IsIsom φ) : Surjective φ := by
  obtain ⟨a, rfl, -⟩ := h; exact a.surjective

/-- `IsCauchyEmb` is lean-causal's `IsMassCauchyEmbedding`, for spacetimes. -/
theorem isCauchyEmb_iff_isMassCauchyEmbedding {C : Causal.Causality M} {D : Causal.Causality N} (hC : IsSpacetime C) (hD : IsSpacetime D) {φ : M → N} :
    IsCauchyEmb C D φ ↔ Causal.SingularCBG.IsMassCauchyEmbedding C D φ := by
  haveI := hC.t2; haveI := hD.t2
  constructor
  · exact fun h => ⟨h.1, h.2, isAEMorphism_iff_causal.1 h.3, h.4.injective, h.5⟩
  · intro h
    have h3 := isAEMorphism_iff_causal.2 h.3
    exact ⟨h.1, h.2, h3, (EGeZeroExtensions.isEmbedding_iff_injective hC.isEManifold hD.isEManifold h3).2.2 h.4, h.5⟩

/-- Cauchy-maximality among the `𝔼_A`-manifolds is lean-causal's `IsCauchyMax`, for an `𝔼_A`-manifold `M`: a Cauchy extension creates no type. -/
theorem isCauchyMaximal_iff_isCauchyMax {C : Causal.Causality M} (hC : IsSpacetime C) {A : Set ℝ} (hM : BTZType.IsEManifold M A) :
    IsCauchyMaximal C A ↔ Causal.SingularComponents.IsCauchyMax.{u, 0} C := by
  refine forall₂_congr fun N _ => ?_
  rw [← forall_str_iff]
  refine forall_congr' fun s => forall₂_congr fun D φ => ?_
  rw [← isSpacetime_iff_isMassManifold]
  refine forall_congr' fun hD => ?_
  rw [← isCauchyEmb_iff_isMassCauchyEmbedding hC hD]
  exact ⟨fun h hφ => h (hφ.isEManifold hD hM) hφ, fun h _ hφ => h hφ⟩

end Defs

/-! ## 2. The image of a compact Cauchy surface is a Cauchy surface -/

section Image

attribute [local instance] causalStr

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type w} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]
  {C : Causal.Causality M} {D : Causal.Causality N} {φ : M → N}

/-- The relations of `M` are those of the open set `φ(M)`. -/
theorem le_range_iff (hC : IsSpacetime C) (hD : IsSpacetime D) (hφ : IsAEMorphism 𝐆 𝐗 φ) (hi : Injective φ) {V : Opens N} (hV : (V : Set N) = range φ)
    (a b : M) : D.le V (φ a) (φ b) ↔ C.le ⊤ a b := by
  have h1 := isSpacetime_iff_isMassManifold.1 hC
  have h2 := isSpacetime_iff_isMassManifold.1 hD
  exact (Causal.SingularCBG.rel_range_iff h1.covered h2.covered h1.causality_eq h2.causality_eq (isAEMorphism_iff_causal.1 hφ) hi hV a b).1

/-- `φ` is a morphism of causalities, at every point. -/
theorem isEMorphism (hC : IsSpacetime C) (hD : IsSpacetime D) (hφ : IsAEMorphism 𝐆 𝐗 φ) (hi : Injective φ) : Causal.IsEMorphism C D φ := by
  have h1 := isSpacetime_iff_isMassManifold.1 hC
  have h2 := isSpacetime_iff_isMassManifold.1 hD
  exact Causal.SingularCBG.isEMorphism_of_injective h1.covered h2.covered h1.causality_eq h2.causality_eq (isAEMorphism_iff_causal.1 hφ) hi

/-- A globally hyperbolic spacetime has a continuous function that increases strictly along `≤`. -/
theorem exists_time {P : Type v} [TopologicalSpace P] [SingularGXStructure 𝐆 𝐗 P] {B : Causal.Causality P} (hB : IsSpacetime B)
    (hG : B.GloballyHyperbolic) : ∃ T : P → ℝ, Continuous T ∧ ∀ x y, B.le ⊤ x y → x ≠ y → T x < T y := by
  haveI := hB.t2; haveI := hB.secondCountable
  obtain ⟨T, hT, -, hTs⟩ := Causal.Causality.exists_timeFunction_of_secondCountable (EGeZeroCausality.singularFlatAxioms hB).tarentin hG
  exact ⟨T, hT, hTs⟩

/-- **The image of a Cauchy surface by an embedding is locally Cauchy** (« since `Σ_M` is spacelike », l.1060). -/
theorem isLocallyCauchy_image (hC : IsSpacetime C) (hD : IsSpacetime D) (hG : C.GloballyHyperbolic) (hGN : D.GloballyHyperbolic)
    (hφ : IsAEMorphism 𝐆 𝐗 φ) (hi : Injective φ) {S : Set M} (hS : C.IsCauchySurface S) : D.IsLocallyCauchy (φ '' S) := by
  rintro _ ⟨s, hs, rfl⟩
  haveI := hC.t2; haveI := hD.t2
  have hM := EGeZeroCausality.singularFlatAxioms hC
  have hN := EGeZeroCausality.singularFlatAxioms hD
  have hE := isEMorphism hC hD hφ hi
  have ho := (EGeZeroExtensions.isEmbedding_iff_injective hC.isEManifold hD.isEManifold hφ).2.2 hi
  let R : Opens N := ⟨range φ, ho.isOpen_range⟩
  obtain ⟨V, hV, hVR, hVc⟩ := (hGN.stronglyCausal hN.tarentin) (φ s) (R : Set N) (ho.isOpen_range.mem_nhds ⟨s, rfl⟩)
  have hO : φ ⁻¹' V ∈ 𝓝 s := ho.continuous.continuousAt.preimage_mem_nhds hV
  obtain ⟨T, hTc, hT⟩ := exists_time hC hG
  obtain ⟨W, hsW, hWO, hWc, hSW⟩ := E0AbsMax.exists_small_cauchyChart_abstract hM.tarentin hG hM.causallyArcConnected hTc hT
    (E0LM.sfa_isCompact_Jplus_inter_Jminus hM hG hTc hT hS) (E0LM.sfa_isCompact_Jminus_inter_Jplus hM hG hTc hT hS) hS hs hO
  let U : Opens N := ⟨φ '' (W : Set M), ho.isOpenMap _ W.isOpen⟩
  refine ⟨U, ⟨s, hsW, rfl⟩, ⟨subset_univ _, ?_⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z hz
    have hsub : D.diamond ⊤ (φ a) (φ b) ⊆ R := fun w hw => hVR (hVc.2 (φ a) (hWO ha) (φ b) (hWO hb) hw)
    obtain ⟨hz1, hz2⟩ := Causal.Causality.mem_diamond.1 hz
    obtain ⟨z', rfl⟩ := hsub hz
    have hfa : φ a ∈ D.diamond ⊤ (φ a) (φ b) := Causal.Causality.mem_diamond.2 ⟨D.le_refl trivial, D.le_trans hz1 hz2⟩
    have hfb : φ b ∈ D.diamond ⊤ (φ a) (φ b) := Causal.Causality.mem_diamond.2 ⟨D.le_trans hz1 hz2, D.le_refl trivial⟩
    have h1 := (le_range_iff hC hD hφ hi (V := R) rfl a z').1 (E0AbsMax.le_of_diamond_subset hN.causallyArcConnected hsub hfa hz hz1)
    have h2 := (le_range_iff hC hD hφ hi (V := R) rfl z' b).1 (E0AbsMax.le_of_diamond_subset hN.causallyArcConnected hsub hz hfb hz2)
    exact ⟨z', hWc.2 a ha b hb (Causal.Causality.mem_diamond.2 ⟨h1, h2⟩), rfl⟩
  · have himg : φ '' S ∩ (U : Set N) = φ '' (S ∩ (W : Set M)) := (image_inter hi).symm
    rw [himg]
    exact (Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff hE hi.injOn le_top rfl inter_subset_right).1 hSW

/-- **The core of the proposition** (l.1056–1070): `M`, `N` connected and globally hyperbolic, `φ : M → N` an injective a.e. morphism; the image of a compact
Cauchy surface of `M` is a Cauchy surface of `N`. -/
theorem isCauchySurface_image [ConnectedSpace M] [ConnectedSpace N] (hC : IsSpacetime C) (hD : IsSpacetime D) (hG : C.GloballyHyperbolic)
    (hGN : D.GloballyHyperbolic) (hφ : IsAEMorphism 𝐆 𝐗 φ) (hi : Injective φ) {S : Set M} (hS : C.IsCauchySurface S) (hSc : IsCompact S) :
    D.IsCauchySurface (φ '' S) := by
  haveI := hC.t2; haveI := hD.t2
  have hM := EGeZeroCausality.singularFlatAxioms hC
  have hN := EGeZeroCausality.singularFlatAxioms hD
  obtain ⟨T, hTc, hT⟩ := exists_time hC hG
  obtain ⟨T', hTc', hT'⟩ := exists_time hD hGN
  have hSn : IsConnected S := E0AbsMax.isConnected_of_isCauchySurface_abstract hM.tarentin hG hM.causallyArcConnected
    (Causal.Causality.curvesExtend_of_timeFunction hTc hT) hS hSc (hS.isAcausal_of_timeFunction hM.causallyArcConnected hTc hT)
  exact Causal.Causality.isCauchySurface_of_isLocallyCauchy_of_pushUp_of_isOpen_Jplus hN.tarentin hGN hN.causallyArcConnected hN.Jminus_ne_singleton
    hN.Jplus_ne_singleton (Causal.Causality.curvesExtend_of_timeFunction hTc' hT') hN.pushUp hN.mem_Zplus (fun V => E0LM.sfa_isOpen_Jplus hN V.isOpen)
    (hSc.image hφ.continuous) (hSn.image φ hφ.continuous.continuousOn) (isLocallyCauchy_image hC hD hG hGN hφ hi hS)

/-- So `φ` is a Cauchy embedding. -/
theorem isCauchyEmb_of_isCompact [ConnectedSpace M] [ConnectedSpace N] (hC : IsSpacetime C) (hD : IsSpacetime D) (hG : C.GloballyHyperbolic)
    (hc : IsCauchyCompact C) (hGN : D.GloballyHyperbolic) (hφ : IsAEMorphism 𝐆 𝐗 φ) (hi : Injective φ) : IsCauchyEmb C D φ := by
  haveI := hC.t2; haveI := hD.t2
  obtain ⟨S, hS, hSc⟩ := hc
  exact ⟨hG, hGN, hφ, (EGeZeroExtensions.isEmbedding_iff_injective hC.isEManifold hD.isEManifold hφ).2.2 hi, S, hS,
    isCauchySurface_image hC hD hG hGN hφ hi hS hSc⟩

/-- The same in lean-causal's words. -/
theorem isMassCauchyEmbedding_of_isCompact {M : Type} [TopologicalSpace M] [Causal.SingularGXStructure 𝐆 𝐗 M] {N : Type w} [TopologicalSpace N]
    [Causal.SingularGXStructure 𝐆 𝐗 N] {C : Causal.Causality M} {D : Causal.Causality N} {φ : M → N} [ConnectedSpace M] [ConnectedSpace N]
    (hC : Causal.SingularComponents.IsMassManifold C) (hD : Causal.SingularComponents.IsMassManifold D) (hG : C.GloballyHyperbolic)
    (hc : IsCauchyCompact C) (hGN : D.GloballyHyperbolic) (hφ : Causal.IsAEMorphism 𝐆 𝐗 φ) (hi : Injective φ) :
    Causal.SingularCBG.IsMassCauchyEmbedding C D φ := by
  letI : SingularGXStructure 𝐆 𝐗 M := (strEquiv 𝐆 𝐗 M).symm ‹_›
  letI : SingularGXStructure 𝐆 𝐗 N := (strEquiv 𝐆 𝐗 N).symm ‹_›
  have hC' : IsSpacetime C := isSpacetime_iff_isMassManifold.2 hC
  have hD' : IsSpacetime D := isSpacetime_iff_isMassManifold.2 hD
  exact (isCauchyEmb_iff_isMassCauchyEmbedding hC' hD').1 (isCauchyEmb_of_isCompact hC' hD' hG hc hGN (isAEMorphism_iff_causal.2 hφ) hi)

end Image

/-! ## 3. Component by component -/

section Components

open Causal.SingularComponents Causal.SingularCBG Causal.SingularGeneral

variable {M : Type u} [TopologicalSpace M] [Causal.SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- **The components of a Cauchy-maximal spacetime are Cauchy-maximal**, for extensions in any universe. -/
theorem surjective_of_comp (h : IsMassManifold C) (hG : C.GloballyHyperbolic) (hmax : IsCauchyMax.{u, u} C) (c : ConnectedComponents M)
    {Y : Type w} [TopologicalSpace Y] [Causal.SingularGXStructure 𝐆 𝐗 Y] {B : Causal.Causality Y} (hY : IsMassSpacetime (Ici 0) B)
    {ψ : comp h c → Y} (hψ : IsMassCauchyEmbedding (Causal.GluedCausality.onOpen C (comp h c)) B ψ) : Surjective ψ := by
  have hP := pieces_components h
  have hGc := hP.globallyHyperbolic_iff.1 hG
  haveI := countable_components h
  choose E hE using fun c => CauchyExtension.exists_isUniversal.{u, u} (hP.space c) (hGc c)
  obtain ⟨N, _, _, D, e', φ, hQ, hφ⟩ := exists_sum_map hP (fun c => (E c).isMassSpacetime (hP.space c)) fun c => ⟨(E c).isCauchy.3, (E c).isCauchy.4⟩
  have hs := hmax N D φ hQ.manifold ((hP.isCauchy_iff hQ hφ).2 fun c => (E c).isCauchy)
  obtain ⟨f, hf, hfψ⟩ := exists_hom_of_isUniversal (hP.space c) (hE c) hY hψ
  intro y
  obtain ⟨m, hm⟩ := hs (e' c (f y))
  obtain ⟨j, x, rfl⟩ := hP.cover m
  rw [hφ] at hm
  obtain rfl := hQ.disj _ _ _ _ hm
  exact ⟨x, hf.4 ((hfψ x).trans (hQ.inj _ hm))⟩

/-- **The proposition, component by component**: if `M` is Cauchy-compact and Cauchy-maximal, an embedding in a globally hyperbolic spacetime `N`, each component
of which it meets, is onto. -/
theorem surjective_of_meets {M : Type} [TopologicalSpace M] [Causal.SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {N : Type w}
    [TopologicalSpace N] [Causal.SingularGXStructure 𝐆 𝐗 N] {D : Causal.Causality N} {φ : M → N} (h : IsMassManifold C) (hG : C.GloballyHyperbolic)
    (hc : IsCauchyCompact C) (hmax : IsCauchyMax.{0, 0} C) (hN : IsMassManifold D) (hGN : D.GloballyHyperbolic) (hφ : Causal.IsAEMorphism 𝐆 𝐗 φ)
    (hi : Injective φ) (hm : ∀ y : N, (connectedComponent y ∩ range φ).Nonempty) : Surjective φ := by
  have hP := pieces_components h
  have hQ := pieces_components hN
  haveI := hN.t2
  intro y
  obtain ⟨_, hy, m, rfl⟩ := hm y
  have hφc : Continuous φ := Causal.IsAEMorphismOf.continuous hφ
  set c := ConnectedComponents.mk m
  set d := ConnectedComponents.mk (φ m)
  have hyd : y ∈ comp hN d := ConnectedComponents.coe_eq_coe'.2 (connectedComponent_eq hy ▸ mem_connectedComponent)
  have hcd : ∀ x : comp h c, φ x ∈ comp hN d := fun x =>
    ConnectedComponents.coe_eq_coe'.2 (((isConnected_comp h c).isPreconnected.image φ hφc.continuousOn).subset_connectedComponent ⟨m, rfl, rfl⟩
      ⟨x, x.2, rfl⟩)
  let f : comp h c → comp hN d := fun x => ⟨φ x, hcd x⟩
  haveI := (hP.space c).connected
  haveI := (hQ.space d).connected
  haveI := Causal.SingularRigid.locallyConnectedSpace_of_covered (massCovered_Ici.1 (hP.space c).covered)
  have hf : Causal.IsAEMorphism 𝐆 𝐗 f := isAEMorphism_codRestrict (hP.space c).covered hN.covered (hφ.comp (Causal.isAEMorphism_opensSingular_val _))
    (hi.comp Subtype.val_injective) _ hcd
  have hfi : Injective f := fun a b hab => Subtype.ext (hi (congrArg Subtype.val hab))
  obtain ⟨S, hS, hSc⟩ := hc
  have hcc : IsCauchyCompact (Causal.GluedCausality.onOpen C (comp h c)) :=
    ⟨_, hP.isCauchySurface_iff.1 hS c, (IsClosedEmbedding.mk (hP.isOpenEmbedding c).isEmbedding (hP.isClosed_im c)).isCompact_preimage hSc⟩
  obtain ⟨x, hx⟩ := surjective_of_comp h hG hmax c (hQ.space d) (isMassCauchyEmbedding_of_isCompact (hP.space c).manifold (hQ.space d).manifold
    (hP.globallyHyperbolic_iff.1 hG c) hcc (hQ.globallyHyperbolic_iff.1 hGN d) hf hfi) ⟨y, hyd⟩
  exact ⟨x, congrArg Subtype.val hx⟩

/-- A Cauchy embedding meets each component of its target. -/
theorem meets_of_cauchy {N : Type v} [TopologicalSpace N] [Causal.SingularGXStructure 𝐆 𝐗 N] {D : Causal.Causality N} {φ : M → N}
    (h : IsMassManifold C) (hN : IsMassManifold D) (hφ : IsMassCauchyEmbedding C D φ) (y : N) : (connectedComponent y ∩ range φ).Nonempty := by
  have hP := pieces_components h
  obtain ⟨c, hc, hm⟩ := exists_matching_of_cauchy hP hN hφ
  obtain ⟨j, hj⟩ := hc.2 (ConnectedComponents.mk y)
  obtain ⟨x⟩ := (hP.space j).connected.toNonempty
  exact ⟨_, ConnectedComponents.coe_eq_coe'.1 ((hm j x : _ = _).trans hj), x, rfl⟩

end Components

/-! ## 4. The proposition -/

section Main

attribute [local instance] causalStr

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {A : Set ℝ}

/-- (i) ⇒ (ii), `M` connected or not, the targets having each component met by `M`. -/
theorem isEAMaximalOver_of_isCauchyMaximal (hC : IsSpacetime C) (hM : BTZType.IsEManifold M A) (hG : C.GloballyHyperbolic) (hc : IsCauchyCompact C)
    (h : IsCauchyMaximal C A) : IsEAMaximalOver.{0, w} M A := fun _ _ _ _ _ hD hGN _ hm hφ he =>
  isIsom_of_surjective hC hD hφ he.injective (surjective_of_meets (isSpacetime_iff_isMassManifold.1 hC) hG hc ((isCauchyMaximal_iff_isCauchyMax hC hM).1 h)
    (isSpacetime_iff_isMassManifold.1 hD) hGN (isAEMorphism_iff_causal.1 hφ) he.injective hm)

/-- (ii) ⇒ (i), « by definition » (l.1055): neither compactness nor connectedness. -/
theorem isCauchyMaximal_of_isEAMaximalOver (hC : IsSpacetime C) (h : IsEAMaximalOver.{0, 0} M A) : IsCauchyMaximal C A :=
  fun N _ _ D φ hD hN hφ => (h N D φ hD hφ.2 hN (meets_of_cauchy (isSpacetime_iff_isMassManifold.1 hC) (isSpacetime_iff_isMassManifold.1 hD)
    ((isCauchyEmb_iff_isMassCauchyEmbedding hC hD).1 hφ)) hφ.3 hφ.4.isEmbedding).surjective

/-- `btzprop:cauchy_abs_max` for `M` connected or not. -/
theorem cauchy_abs_max_over (hC : IsSpacetime C) (hM : BTZType.IsEManifold M A) (hG : C.GloballyHyperbolic) (hc : IsCauchyCompact C) :
    IsCauchyMaximal C A ↔ IsEAMaximalOver.{0, 0} M A :=
  ⟨isEAMaximalOver_of_isCauchyMaximal hC hM hG hc, isCauchyMaximal_of_isEAMaximalOver hC⟩

/-- (i) ⇒ (ii), the targets connected and in any universe; `M` is not asked connected, only not empty. -/
theorem isEAMaximal_of_isCauchyMaximal [Nonempty M] (hC : IsSpacetime C) (hM : BTZType.IsEManifold M A) (hG : C.GloballyHyperbolic)
    (hc : IsCauchyCompact C) (h : IsCauchyMaximal C A) : IsEAMaximal.{0, w} M A := by
  intro N _ _ D φ hD hGN hN hNc hφ he
  refine isEAMaximalOver_of_isCauchyMaximal hC hM hG hc h N D φ hD hGN hN (fun y => ?_) hφ he
  obtain ⟨m⟩ := (inferInstance : Nonempty M)
  exact ⟨φ m, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, m, rfl⟩

/-- `btzprop:cauchy_abs_max` (`BTZ_1.tex:1048–1053`), for every `A` and every connected `𝔼_A`-manifold `M`, globally hyperbolic and Cauchy-compact: `M` is
Cauchy-maximal iff it is `𝔼_A`-maximal, among connected targets. -/
theorem btzprop_cauchy_abs_max [ConnectedSpace M] (hC : IsSpacetime C) (hM : BTZType.IsEManifold M A) (hG : C.GloballyHyperbolic)
    (hc : IsCauchyCompact C) : IsCauchyMaximal C A ↔ IsEAMaximal.{0, 0} M A :=
  ⟨isEAMaximal_of_isCauchyMaximal hC hM hG hc,
    fun h N _ _ D φ hD hN hφ => (h N D φ hD hφ.2 hN (hφ.connectedSpace hD) hφ.3 hφ.4.isEmbedding).surjective⟩

/-- **Cauchy-compact and Cauchy-maximal gives BTZ-maximal** (used at l.1278), `M` connected or not. -/
theorem isBTZMaximal_of_isCauchyMaximal (hC : IsSpacetime C) (hM : BTZType.IsEManifold M A) (hG : C.GloballyHyperbolic) (hc : IsCauchyCompact C)
    (h : IsCauchyMaximal C A) : IsBTZMaximal.{0, w} C := by
  intro N _ _ D φ hD hφ
  refine surjective_of_meets (isSpacetime_iff_isMassManifold.1 hC) hG hc ((isCauchyMaximal_iff_isCauchyMax hC hM).1 h)
    (isSpacetime_iff_isMassManifold.1 hD) hφ.2 (isAEMorphism_iff_causal.1 hφ.3) hφ.4 fun y => ?_
  haveI := hD.isEManifold.locallyConnectedSpace
  obtain ⟨n, hn, hnr⟩ := (isPortly_reg 𝐆 𝐗 N).dense.inter_open_nonempty _ isOpen_connectedComponent ⟨y, mem_connectedComponent⟩
  exact ⟨n, hn, by_contra fun hr => (hφ.5 hr).1 hnr⟩

end Main

/-! ## 5. The letter of l.1044 -/

section Letter

attribute [local instance] causalStr sumStructure

/-- The Minkowski space `𝔼_{2π}` has no singular point. -/
theorem sing_minkowski : Sing 𝐆 𝐗 (EAll twoPi) = ∅ := by
  rw [Sing, reg_twoPi, compl_univ]

/-- **Without a condition on the components of `N`, no globally hyperbolic `M` is `𝔼_A`-maximal**: `M → M ⊔ 𝕄` is an embedding which is not onto. -/
theorem false_of_isEAMaximalLetter {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {A : Set ℝ} (hC : IsSpacetime C)
    (hM : BTZType.IsEManifold M A) (hG : C.GloballyHyperbolic) (h : IsEAMaximalLetter.{u, u} M A) : False := by
  have hE := isSpacetime_model twoPi
  have hD := isSpacetime_sum hC hE (absolutelyMinimal_sum hC.4 hE.4)
  obtain ⟨x⟩ : Nonempty (EAll twoPi) := inferInstance
  have h1 := (h (M ⊕ EAll twoPi) _ Sum.inl hD (globallyHyperbolic_sum hG (globallyHyperbolic_model twoPi)) ?_ isAEMorphism_inl IsOpenEmbedding.inl.isEmbedding).surjective
  · obtain ⟨m, hm⟩ := h1 (Sum.inr x); cases hm
  · rintro (y | y) hy
    · obtain ⟨α, hα, h2⟩ := hM y ((Set.ext_iff.1 (isAEMorphism_inl.preimage_reg_sing IsOpenEmbedding.inl.isLocalHomeomorph).2 y).1 hy)
      exact ⟨α, hα, hasType_image isAEMorphism_inl IsOpenEmbedding.inl h2⟩
    · have h2 := (Set.ext_iff.1 (isAEMorphism_inr.preimage_reg_sing IsOpenEmbedding.inr.isLocalHomeomorph).2 y).1 hy
      rw [sing_minkowski] at h2; exact h2.elim

end Letter

/-! ## 6. An instance: the flat sphere with four cone points of angle `π`, times `ℝ` -/

namespace Pillow

open Causal.EAlphaSector

/-- `π > 0`. -/
local instance fact_pi : Fact (0 < π) := ⟨Real.pi_pos⟩

/-! ### The cone of angle `π` is `ℂ/±1` -/

/-- `ℂ → C_π`. -/
noncomputable def kap (z : ℂ) : Causal.Cone π := fromPlane 0 z

/-- `kap` in polar coordinates. -/
theorem kap_eq (z : ℂ) : kap z = Causal.Cone.mk ⟨‖z‖, ((Complex.arg z : ℝ) : AddCircle π), norm_nonneg z⟩ := by
  unfold kap fromPlane; congr 1; ext
  · rfl
  · exact zero_add _

/-- **The distance on the cone of angle `π`.** -/
theorem dist_kap (z w : ℂ) : dist (kap z) (kap w) = min ‖z - w‖ ‖z + w‖ := by
  rw [kap_eq, kap_eq, Causal.Cone.dist_mk, Causal.ConePoint.dist_def]
  simp only
  obtain ⟨σ, hσ, hσn⟩ := Causal.exists_addCircle_rep (((Complex.arg z : ℝ) : AddCircle π) - ((Complex.arg w : ℝ) : AddCircle π))
  have hle : |σ| ≤ π / 2 := by
    rw [hσn]
    have := AddCircle.norm_le_half_period π (x := ((Complex.arg z : ℝ) : AddCircle π) - ((Complex.arg w : ℝ) : AddCircle π)) Real.pi_ne_zero
    rwa [abs_of_pos Real.pi_pos] at this
  have hang : Causal.angDist ((Complex.arg z : ℝ) : AddCircle π) ((Complex.arg w : ℝ) : AddCircle π) = |σ| := by
    unfold Causal.angDist; rw [← hσn]; exact min_eq_left (by linarith [Real.pi_pos])
  rw [hang, Causal.coneE_abs]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, σ = Complex.arg z - Complex.arg w + n * π := by
    rw [← AddCircle.coe_sub, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hσ
    obtain ⟨n, hn⟩ := hσ
    exact ⟨n, by rw [zsmul_eq_mul] at hn; linarith⟩
  have hcos : 0 ≤ Real.cos σ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [neg_abs_le σ], (le_abs_self σ).trans hle⟩
  have hin : ∀ s : ℝ, ‖z + s * w‖ ^ 2 = ‖z‖ ^ 2 + s ^ 2 * ‖w‖ ^ 2 + 2 * s * (‖z‖ * ‖w‖ * Real.cos (Complex.arg z - Complex.arg w)) := fun s => by
    have hz := Complex.norm_mul_cos_arg z
    have hz' := Complex.norm_mul_sin_arg z
    have hw := Complex.norm_mul_cos_arg w
    have hw' := Complex.norm_mul_sin_arg w
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Real.cos_sub, show ‖z‖ * ‖w‖ * (Real.cos (Complex.arg z) * Real.cos (Complex.arg w) +
      Real.sin (Complex.arg z) * Real.sin (Complex.arg w)) = (‖z‖ * Real.cos (Complex.arg z)) * (‖w‖ * Real.cos (Complex.arg w)) +
      (‖z‖ * Real.sin (Complex.arg z)) * (‖w‖ * Real.sin (Complex.arg w)) by ring, hz, hz', hw, hw']
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h1 := hin 1
  have h2 := hin (-1)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h1 h2
  have hc : Real.cos σ = Real.cos (Complex.arg z - Complex.arg w) ∨ Real.cos σ = -Real.cos (Complex.arg z - Complex.arg w) := by
    rw [hn, Real.cos_add_int_mul_pi]
    rcases Int.even_or_odd n with h | h
    · left; rw [h.neg_one_zpow, one_mul]
    · right; rw [h.neg_one_zpow, neg_one_mul]
  have hp := mul_nonneg (norm_nonneg z) (norm_nonneg w)
  have hrad : 0 ≤ Causal.coneE ‖z‖ ‖w‖ σ := Causal.coneE_nonneg _ _ _
  have hsq := Causal.coneE_sq ‖z‖ ‖w‖ σ
  have hpc := mul_nonneg hp hcos
  rcases hc with h | h
  · rw [min_eq_left]
    · refine (sq_eq_sq₀ hrad (norm_nonneg _)).1 ?_
      rw [hsq, h2, h]; ring
    · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [h1, h2, ← h]; nlinarith
  · rw [min_eq_right]
    · refine (sq_eq_sq₀ hrad (norm_nonneg _)).1 ?_
      rw [hsq, h1, h]; ring
    · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      have h' : Real.cos (Complex.arg z - Complex.arg w) = - Real.cos σ := by linarith
      rw [h1, h2, h']; nlinarith

/-- `kap` does not see the sign. -/
theorem kap_neg (z : ℂ) : kap (-z) = kap z := dist_eq_zero.1 (by rw [dist_kap, neg_add_cancel, norm_zero]; exact min_eq_right (norm_nonneg _))

/-- The fibres of `kap` are the pairs `±z`. -/
theorem kap_eq_iff {z w : ℂ} : kap z = kap w ↔ w = z ∨ w = -z := by
  constructor
  · intro h
    have h1 : min ‖z - w‖ ‖z + w‖ = 0 := by rw [← dist_kap, h, dist_self]
    rcases min_choice ‖z - w‖ ‖z + w‖ with h2 | h2 <;> rw [h2, norm_eq_zero] at h1
    · exact Or.inl (sub_eq_zero.1 h1).symm
    · exact Or.inr (eq_neg_of_add_eq_zero_right h1)
  · rintro (rfl | rfl)
    exacts [rfl, (kap_neg z).symm]

/-- `kap` is continuous. -/
theorem continuous_kap : Continuous kap := (LipschitzWith.of_dist_le_mul (K := 1) fun z w => by
  rw [dist_kap, NNReal.coe_one, one_mul, dist_eq_norm]; exact min_le_left _ _).continuous

/-- `kap 0` is the apex. -/
theorem kap_zero : kap 0 = Causal.Cone.apex := by rw [kap_eq]; exact Causal.Cone.mk_eq_apex norm_zero

/-- The distance to the apex is the modulus. -/
theorem dist_apex_kap (z : ℂ) : dist Causal.Cone.apex (kap z) = ‖z‖ := by rw [← kap_zero, dist_kap]; simp

/-- Multiplication by a unit is a rotation. -/
theorem fromPlane_eq_kap (θ : ℝ) (u : ℂ) : fromPlane (θ : AddCircle π) u = kap (Complex.exp (θ * Complex.I) * u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [mul_zero, kap_zero]; exact Causal.Cone.mk_eq_apex norm_zero
  rw [kap_eq]; unfold fromPlane; congr 1; ext
  · simp [Complex.norm_exp_ofReal_mul_I]
  · simp only
    rw [← AddCircle.coe_add]
    have h := Complex.arg_mul_coe_angle (Complex.exp_ne_zero (θ * Complex.I)) hu
    rw [Complex.arg_exp_mul_I, ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
    obtain ⟨k, hk⟩ := h
    have h2 := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-π) θ
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨2 * (toIocDiv Real.two_pi_pos (-π) θ - k), ?_⟩
    simp only [zsmul_eq_mul] at h2 ⊢
    push_cast
    linarith

/-- `kap` is onto. -/
theorem kap_surjective : Surjective kap := fun x => by
  obtain ⟨q, rfl⟩ := Causal.Cone.mk_surjective x
  obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective q.θ
  refine ⟨Complex.exp (φ * Complex.I) * q.r, ?_⟩
  rw [← fromPlane_eq_kap, fromPlane_ofReal _ q.r_nonneg]
  congr 1; ext
  · rfl
  · exact hφ

/-- `kap` is open. -/
theorem isOpenMap_kap : IsOpenMap kap := by
  refine isOpenMap_iff_nhds_le.2 fun z s hs => ?_
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hs
  refine Metric.mem_nhds_iff.2 ⟨ε, hε, fun y hy => ?_⟩
  obtain ⟨w, rfl⟩ := kap_surjective y
  rw [Metric.mem_ball, dist_kap] at hy
  rcases min_lt_iff.1 hy with h | h
  · exact hb (by rwa [Metric.mem_ball, dist_eq_norm])
  · rw [← kap_neg]
    refine hb ?_
    rwa [Metric.mem_ball, dist_eq_norm, show -w - z = -(w + z) by ring, norm_neg]

/-! ### The flat sphere with four cone points of angle `π` -/

/-- The torus `ℂ/ℤ[i]`. -/
abbrev Torus : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- **The pillow `P = (ℂ/ℤ[i])/±1`.** -/
abbrev Pil : Type := MulAction.orbitRel.Quotient ℤˣ Torus

/-- `ℂ → P`. -/
def q (z : ℂ) : Pil := Quotient.mk'' ((z.re : AddCircle (1 : ℝ)), (z.im : AddCircle (1 : ℝ)))

/-- The action of `±1` on the torus is continuous. -/
local instance : ContinuousConstSMul ℤˣ Torus := ⟨fun u => by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [one_smul]; exact continuous_id
  · simpa only [Units.neg_smul, one_smul] using (continuous_neg : Continuous fun x : Torus => -x)⟩

/-- `P` is Hausdorff. -/
local instance : T2Space Pil := inferInstance
/-- `P` is compact. -/
local instance : CompactSpace Pil := inferInstance
/-- `P` is second countable. -/
local instance : SecondCountableTopology Pil := ContinuousConstSMul.secondCountableTopology

/-- `q` is continuous. -/
theorem continuous_q : Continuous q := (continuous_quotient_mk' : Continuous (Quotient.mk'' : Torus → Pil)).comp
  (((AddCircle.continuous_mk' 1).comp Complex.continuous_re).prodMk ((AddCircle.continuous_mk' 1).comp Complex.continuous_im))

/-- `q` is onto. -/
theorem q_surjective : Surjective q := fun y => by
  obtain ⟨⟨a, b⟩, rfl⟩ := Quotient.mk''_surjective y
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  exact ⟨⟨a, b⟩, rfl⟩

/-- `q` is open. -/
theorem isOpenMap_q : IsOpenMap q := by
  have h1 : IsOpenMap fun z : ℂ => ((z.re : AddCircle (1 : ℝ)), (z.im : AddCircle (1 : ℝ))) :=
    (QuotientAddGroup.isOpenMap_coe.prodMap QuotientAddGroup.isOpenMap_coe).comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap
  exact isOpenMap_quotient_mk'_mul.comp h1

/-- A Gaussian integer. -/
def gau (m n : ℤ) : ℂ := ⟨m, n⟩

/-- The fibres of `ℂ → P`. -/
theorem q_eq_iff {z w : ℂ} : q z = q w ↔ ∃ m n : ℤ, w = z + gau m n ∨ w = -z + gau m n := by
  have key : ∀ a b : ℝ, (a : AddCircle (1 : ℝ)) = b ↔ ∃ m : ℤ, b = a + m := fun a b => by
    rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact exists_congr fun m => ⟨fun h => by rw [zsmul_eq_mul, mul_one] at h; linarith, fun h => by rw [zsmul_eq_mul, mul_one]; linarith⟩
  have h0 : q z = q w ↔ ∃ u : ℤˣ, u • (((w.re : AddCircle (1 : ℝ)), (w.im : AddCircle (1 : ℝ))) : Torus) = ((z.re : AddCircle (1 : ℝ)), (z.im : AddCircle (1 : ℝ))) :=
    Quotient.eq''
  rw [h0]
  constructor
  · rintro ⟨u, hu⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [one_smul, Prod.ext_iff] at hu
      obtain ⟨m, hm⟩ := (key _ _).1 hu.1.symm
      obtain ⟨n, hn⟩ := (key _ _).1 hu.2.symm
      exact ⟨m, n, Or.inl (Complex.ext hm hn)⟩
    · rw [Units.neg_smul, one_smul, neg_eq_iff_eq_neg, Prod.ext_iff] at hu
      obtain ⟨m, hm⟩ := (key (-z.re) w.re).1 (by rw [AddCircle.coe_neg]; exact hu.1.symm)
      obtain ⟨n, hn⟩ := (key (-z.im) w.im).1 (by rw [AddCircle.coe_neg]; exact hu.2.symm)
      exact ⟨m, n, Or.inr (Complex.ext hm hn)⟩
  · rintro ⟨m, n, rfl | rfl⟩
    · exact ⟨1, by rw [one_smul]; exact Prod.ext ((key _ _).2 ⟨m, rfl⟩).symm ((key _ _).2 ⟨n, rfl⟩).symm⟩
    · refine ⟨-1, ?_⟩
      rw [Units.neg_smul, one_smul, neg_eq_iff_eq_neg]
      refine Prod.ext ?_ ?_
      · show _ = -((z.re : ℝ) : AddCircle (1 : ℝ)); rw [← AddCircle.coe_neg]; exact ((key _ _).2 ⟨m, rfl⟩).symm
      · show _ = -((z.im : ℝ) : AddCircle (1 : ℝ)); rw [← AddCircle.coe_neg]; exact ((key _ _).2 ⟨n, rfl⟩).symm

/-- The names of the four cone points. -/
abbrev Idx : Type := Bool × Bool

/-- The cone points: `0`, `1/2`, `i/2`, `(1+i)/2`. -/
noncomputable def cen (i : Idx) : ℂ := ⟨if i.1 then 1 / 2 else 0, if i.2 then 1 / 2 else 0⟩

/-- Twice a cone point is a Gaussian integer. -/
theorem two_cen (i : Idx) : ∃ m n : ℤ, cen i = -cen i + gau m n := by
  obtain ⟨a, b⟩ := i
  refine ⟨if a then 1 else 0, if b then 1 else 0, Complex.ext ?_ ?_⟩ <;> cases a <;> cases b <;> simp [cen, gau] <;> norm_num

/-- Sum of Gaussian integers. -/
theorem gau_add (m n m' n' : ℤ) : gau m n + gau m' n' = gau (m + m') (n + n') := Complex.ext (by simp [gau]) (by simp [gau])
/-- Opposite of a Gaussian integer. -/
theorem gau_neg (m n : ℤ) : -gau m n = gau (-m) (-n) := Complex.ext (by simp [gau]) (by simp [gau])

/-- `q` does not see the sign around a cone point. -/
theorem q_cen_neg (i : Idx) (u : ℂ) : q (cen i + -u) = q (cen i + u) := by
  obtain ⟨m, n, h⟩ := two_cen i
  refine q_eq_iff.2 ⟨m, n, Or.inr ?_⟩
  rw [neg_add, neg_neg, add_right_comm, ← h]

/-- A Gaussian integer of modulus `< 1` is `0`. -/
theorem gau_eq_zero {m n : ℤ} (h : ‖gau m n‖ < 1) : gau m n = 0 := by
  have h1 := (Complex.abs_re_le_norm (gau m n)).trans_lt h
  have h2 := (Complex.abs_im_le_norm (gau m n)).trans_lt h
  have h1' : |(m : ℝ)| < 1 := h1
  have h2' : |(n : ℝ)| < 1 := h2
  have e1 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1')
  have e2 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2')
  subst e1 e2; exact Complex.ext (by simp [gau]) (by simp [gau])

/-- Around a cone point `P` is a cone, up to the radius `1/2`. -/
theorem kap_eq_of_q_eq {i : Idx} {u v : ℂ} (hu : ‖u‖ < 1 / 2) (hv : ‖v‖ < 1 / 2) (h : q (cen i + u) = q (cen i + v)) : kap u = kap v := by
  obtain ⟨m, n, h | h⟩ := q_eq_iff.1 h
  · have h1 : gau m n = v - u := by linear_combination -h
    have h2 := gau_eq_zero (m := m) (n := n) (by rw [h1]; linarith [norm_sub_le v u])
    exact kap_eq_iff.2 (Or.inl (by rw [h2] at h1; exact (sub_eq_zero.1 h1.symm)))
  · obtain ⟨m', n', h'⟩ := two_cen i
    have h1 : gau (m + -m') (n + -n') = v + u := by rw [← gau_add, ← gau_neg]; linear_combination h' - h
    have h2 := gau_eq_zero (m := m + -m') (n := n + -n') (by rw [h1]; linarith [norm_add_le v u])
    exact kap_eq_iff.2 (Or.inr (eq_neg_of_add_eq_zero_left (h1.symm.trans h2)))

/-- Two distinct cone points are at distance `≥ 1/2`. -/
theorem half_le_norm {i j : Idx} (hij : i ≠ j) (m n : ℤ) : 1 / 2 ≤ ‖cen i - cen j + gau m n‖ := by
  have key : ∀ (a b : Bool) (m : ℤ), a ≠ b → 1 / 2 ≤ |(if a then 1 / 2 else 0 : ℝ) - (if b then 1 / 2 else 0) + m| := by
    intro a b m hab
    have h1 : (1 : ℝ) ≤ |(2 * m + (if a then 1 else 0) - (if b then 1 else 0) : ℤ)| := by
      have h2 : 2 * m + (if a then 1 else 0) - (if b then 1 else 0) ≠ 0 := by cases a <;> cases b <;> simp at hab ⊢ <;> omega
      exact_mod_cast Int.one_le_abs h2
    rw [Int.cast_abs] at h1
    rw [show (if a then 1 / 2 else 0 : ℝ) - (if b then 1 / 2 else 0) + m = ((2 * m + (if a then 1 else 0) - (if b then 1 else 0) : ℤ) : ℝ) / 2 by
      cases a <;> cases b <;> push_cast <;> simp <;> ring, abs_div, abs_two]
    linarith
  by_cases h : i.1 = j.1
  · exact (key i.2 j.2 n fun h' => hij (Prod.ext h h')).trans (Complex.abs_im_le_norm (cen i - cen j + gau m n))
  · exact (key i.1 j.1 m h).trans (Complex.abs_re_le_norm (cen i - cen j + gau m n))

/-- Each point of the plane is at distance `< 3/8` of a cone point. -/
theorem exists_cen (z : ℂ) : ∃ (i : Idx) (m n : ℤ) (u : ℂ), ‖u‖ < 3 / 8 ∧ z = cen i + u + gau m n := by
  have key : ∀ x : ℝ, ∃ (a : Bool) (m : ℤ), |x - (if a then 1 / 2 else 0) - m| ≤ 1 / 4 := by
    intro x
    have h := abs_sub_round (2 * x)
    rcases Int.even_or_odd' (round (2 * x)) with ⟨m, hm | hm⟩ <;> rw [hm] at h <;> push_cast at h <;> rw [abs_le] at h
    · exact ⟨false, m, by simp only [Bool.false_eq_true, if_false]; rw [abs_le]; constructor <;> linarith⟩
    · exact ⟨true, m, by simp only [if_true]; rw [abs_le]; constructor <;> linarith⟩
  obtain ⟨a, m, h1⟩ := key z.re
  obtain ⟨b, n, h2⟩ := key z.im
  refine ⟨(a, b), m, n, z - cen (a, b) - gau m n, ?_, by ring⟩
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  have e1 : (z - cen (a, b) - gau m n).re = z.re - (if a then 1 / 2 else 0) - m := rfl
  have e2 : (z - cen (a, b) - gau m n).im = z.im - (if b then 1 / 2 else 0) - n := rfl
  rw [e1, e2, ← abs_mul_abs_self (_ - _ - (m : ℝ)), ← abs_mul_abs_self (_ - _ - (n : ℝ))]
  nlinarith [abs_nonneg (z.re - (if a then 1 / 2 else 0) - m), abs_nonneg (z.im - (if b then 1 / 2 else 0) - n)]

/-! ### The spacetime `ℝ × P` -/

/-- `ℝ × P`. -/
abbrev Sp : Type := ℝ × Pil

/-- The neighbourhood `{r < 1/2}` of the singular line of `𝔼_π`. -/
def tube : Opens (Causal.Massive π) := ⟨{x | dist Causal.Cone.apex x.2 < 1 / 2}, isOpen_lt (continuous_const.dist continuous_snd) continuous_const⟩

/-- `C_π → P`, around the cone point `i`. -/
noncomputable def coneTo (i : Idx) (x : Causal.Cone π) : Pil := q (cen i + surjInv kap_surjective x)

/-- `coneTo i`, read on the plane. -/
theorem coneTo_kap (i : Idx) (u : ℂ) : coneTo i (kap u) = q (cen i + u) := by
  unfold coneTo
  rcases kap_eq_iff.1 (surjInv_eq kap_surjective (kap u)).symm with h | h <;> rw [h]
  exact q_cen_neg i u

/-- `coneTo i` is continuous. -/
theorem continuous_coneTo (i : Idx) : Continuous (coneTo i) :=
  (isOpenMap_kap.isQuotientMap continuous_kap kap_surjective).continuous_iff.2
    ((continuous_q.comp (continuous_const.add continuous_id)).congr fun u => (coneTo_kap i u).symm)

/-- `coneTo i` is open. -/
theorem isOpenMap_coneTo (i : Idx) : IsOpenMap (coneTo i) := fun U hU => by
  have : coneTo i '' U = q '' ((fun u => cen i + u) '' (kap ⁻¹' U)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, rfl⟩ := kap_surjective x
      exact ⟨_, ⟨u, hx, rfl⟩, (coneTo_kap i u).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨_, hu, coneTo_kap i u⟩
  rw [this]
  exact isOpenMap_q _ (isOpenMap_add_left _ _ (hU.preimage continuous_kap))

/-- **The four tubes in `ℝ × P`.** -/
noncomputable def emb (i : Idx) (x : tube) : Sp := (x.1.1, coneTo i x.1.2)

/-- The tube, read on the plane. -/
theorem mem_tube {t : ℝ} {u : ℂ} : ((t, kap u) : Causal.Massive π) ∈ tube ↔ ‖u‖ < 1 / 2 := by
  show dist _ _ < _ ↔ _
  rw [dist_apex_kap]

/-- Each point of the tube comes from the disc of radius `1/2`. -/
theorem exists_kap (x : tube) : ∃ u : ℂ, ‖u‖ < 1 / 2 ∧ (x : Causal.Massive π) = (x.1.1, kap u) := by
  obtain ⟨u, hu⟩ := kap_surjective x.1.2
  have h : (x : Causal.Massive π) = (x.1.1, kap u) := Prod.ext rfl hu.symm
  exact ⟨u, mem_tube.1 (h ▸ x.2), h⟩

/-- The tubes are embedded. -/
theorem emb_injective (i : Idx) : Injective (emb i) := fun x y h => by
  obtain ⟨u, hu, hx⟩ := exists_kap x
  obtain ⟨v, hv, hy⟩ := exists_kap y
  unfold emb at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  rw [show x.1.2 = kap u from congrArg Prod.snd hx, show y.1.2 = kap v from congrArg Prod.snd hy] at h2
  simp only [coneTo_kap] at h2
  exact Subtype.ext (by rw [hx, hy]; exact Prod.ext h1 (kap_eq_of_q_eq hu hv h2))

/-- The tubes are open in `ℝ × P`. -/
theorem isOpenEmbedding_emb (i : Idx) : IsOpenEmbedding (emb i) :=
  .of_continuous_injective_isOpenMap ((continuous_fst.comp continuous_subtype_val).prodMk ((continuous_coneTo i).comp (continuous_snd.comp continuous_subtype_val)))
    (emb_injective i) ((IsOpenMap.id.prodMap (isOpenMap_coneTo i)).comp tube.isOpen.isOpenMap_subtype_val)

/-- `emb i`, read on the plane. -/
theorem emb_mk {i : Idx} {t : ℝ} {u : ℂ} (hu : ‖u‖ < 1 / 2) : emb i ⟨(t, kap u), mem_tube.2 hu⟩ = (t, q (cen i + u)) :=
  Prod.ext rfl (coneTo_kap i u)

/-- `q` is periodic. -/
theorem q_add_gau (z : ℂ) (m n : ℤ) : q (z + gau m n) = q z := (q_eq_iff.2 ⟨m, n, Or.inl rfl⟩).symm

/-- The four tubes cover `ℝ × P`. -/
theorem exists_emb (p : Sp) : ∃ i, p ∈ range (emb i) := by
  obtain ⟨t, y⟩ := p
  obtain ⟨z, rfl⟩ := q_surjective y
  obtain ⟨i, m, n, u, hu, rfl⟩ := exists_cen z
  exact ⟨i, _, (emb_mk (show ‖u‖ < 1 / 2 by linarith)).trans (by rw [q_add_gau])⟩

/-! ### Its structure -/

attribute [local instance] Causal.EAlphaGX.singularGX

/-- The translation of the plane by `v`, read on `C_π` near a point `kap z₀`, `z₀ ≠ 0`, with `z₀ + v ≠ 0`, is an isomorphism chart of `𝔼_π`. -/
theorem exists_transl (t₀ : ℝ) {z₀ v : ℂ} (hz : z₀ ≠ 0) (hv : z₀ + v ≠ 0) :
    ∃ χ : OpenPartialHomeomorph (Causal.Massive π) (Causal.Massive π), Causal.IsAEChart 𝐆 𝐗 χ ∧ (t₀, kap z₀) ∈ χ.source ∧
      χ (t₀, kap z₀) = (t₀, kap (z₀ + v)) ∧ ∀ x ∈ χ.source, ∃ z, x.2 = kap z ∧ χ x = (x.1, kap (z + v)) := by
  have rep : ∀ z : ℂ, z ≠ 0 → ∃ k : Index π, ∃ θ : ℝ, k.1.θ = (θ : AddCircle π) ∧ kap z = Causal.Cone.mk k.1 ∧ Complex.exp (θ * Complex.I) * k.1.r = z :=
    fun z hz => ⟨⟨⟨‖z‖, ((Complex.arg z : ℝ) : AddCircle π), norm_nonneg z⟩, norm_pos_iff.2 hz⟩, Complex.arg z, rfl, kap_eq z, by
      rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I z⟩
  obtain ⟨k, θ, hk, h1, h1'⟩ := rep z₀ hz
  obtain ⟨k', θ', hk', h2, h2'⟩ := rep (z₀ + v) hv
  -- the charts, on the plane
  have src : ∀ (k : Index π) (t : ℝ), ((t, Causal.Cone.mk k.1) : Causal.Massive π) ∈ (chart k).source ∧
      chart k (t, Causal.Cone.mk k.1) = (t, Complex.orthonormalBasisOneI.repr (k.1.r : ℂ)) := fun k t => by
    refine ⟨by rw [chart_source]; exact ⟨trivial, Metric.mem_ball_self (mul_pos k.2 sin_halfAngle_pos)⟩, Prod.ext rfl ?_⟩
    show Complex.orthonormalBasisOneI.repr ((planeChart k).symm _) = _
    rw [← fromPlane_ofReal k.1.θ k.1.r_nonneg, ← planeChart_apply, (planeChart k).left_inv]
    exact Metric.mem_ball_self (mul_pos k.2 sin_halfAngle_pos)
  have hc : ∀ (k : Index π) (θ : ℝ), k.1.θ = (θ : AddCircle π) → ∀ x ∈ (chart k).source, ∃ u : ℂ,
      chart k x = (x.1, Complex.orthonormalBasisOneI.repr u) ∧ x.2 = kap (Complex.exp (θ * Complex.I) * u) := fun k θ hk x hx => by
    rw [chart_source] at hx
    refine ⟨(planeChart k).symm x.2, rfl, ?_⟩
    rw [← fromPlane_eq_kap, ← hk, ← planeChart_apply, (planeChart k).right_inv (by rw [planeChart_target]; exact hx.2)]
  set g : 𝐆 := rotIsom (-θ') * Causal.Flat.isomTrans ((0, Complex.orthonormalBasisOneI.repr v) : 𝐗) * rotIsom θ
  have hg : ∀ (t : ℝ) (u : ℂ), g • ((t, Complex.orthonormalBasisOneI.repr u) : 𝐗) =
      (t, Complex.orthonormalBasisOneI.repr (Complex.exp (-θ' * Complex.I) * (Complex.exp (θ * Complex.I) * u + v))) := fun t u => by
    have h4 : ∀ (c t : ℝ) (u : ℂ), rotIsom c • ((t, Complex.orthonormalBasisOneI.repr u) : 𝐗) =
        (t, Complex.orthonormalBasisOneI.repr (Complex.exp (c * Complex.I) * u)) := fun c t u => by rw [rotIsom_smul, planeRot_repr]
    have h3 : ∀ y : 𝐗, Causal.Flat.isomTrans ((0, Complex.orthonormalBasisOneI.repr v) : 𝐗) • y = ((0, Complex.orthonormalBasisOneI.repr v) : 𝐗) + y := fun _ => rfl
    rw [mul_smul, mul_smul, h4, h3, Prod.mk_add_mk, zero_add, ← map_add, h4, add_comm v]
    push_cast; rfl
  have he : ∀ w : ℂ, Complex.exp (θ' * Complex.I) * (Complex.exp (-θ' * Complex.I) * w) = w := fun w => by
    rw [← mul_assoc, ← Complex.exp_add]; simp
  set χ : OpenPartialHomeomorph (Causal.Massive π) (Causal.Massive π) := ((chart k).transHomeomorph (Homeomorph.smul g)).trans (chart k').symm
  have hs : ∀ x, x ∈ χ.source ↔ x ∈ (chart k).source ∧ g • chart k x ∈ (chart k').target := fun _ => Iff.rfl
  have hχ : ∀ x, χ x = (chart k').symm (g • chart k x) := fun _ => rfl
  have hb : g • chart k (t₀, kap z₀) = chart k' (t₀, kap (z₀ + v)) := by
    rw [h1, (src k t₀).2, hg, h1', h2, (src k' t₀).2, ← h2', ← mul_assoc, ← Complex.exp_add]; simp
  have hbs : (t₀, kap (z₀ + v)) ∈ (chart k').source := by rw [h2]; exact (src k' t₀).1
  refine ⟨χ, ?_, (hs _).2 ⟨by rw [h1]; exact (src k t₀).1, by rw [hb]; exact (chart k').map_source hbs⟩, by rw [hχ, hb, (chart k').left_inv hbs], fun x hx => ?_⟩
  · letI : SingularGXStructure 𝐆 𝐗 (Causal.Massive π) := (EGeZeroBridge.strEquiv 𝐆 𝐗 _).symm (Causal.EAlphaGX.singularGX π)
    refine E0Class.isAEChart_of_charts fun x hx _ => ⟨chart k, Causal.EAlphaGX.sectorAtlas_subset_aeAtlas (Causal.EAlphaGX.chart_mem_sectorAtlas k), chart k',
      Causal.EAlphaGX.sectorAtlas_subset_aeAtlas (Causal.EAlphaGX.chart_mem_sectorAtlas k'), ((hs x).1 hx).1, (chart k').map_target ((hs x).1 hx).2, g, ?_⟩
    filter_upwards [χ.open_source.mem_nhds hx] with y hy
    rw [hχ, (chart k').right_inv ((hs y).1 hy).2]
  · obtain ⟨hx1, hx2⟩ := (hs x).1 hx
    obtain ⟨u, hu, hxu⟩ := hc k θ hk x hx1
    obtain ⟨u', hu', hxu'⟩ := hc k' θ' hk' (χ x) ((chart k').map_target hx2)
    rw [hχ, (chart k').right_inv hx2, hu, hg] at hu'
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hu'
    refine ⟨_, hxu, Prod.ext (by rw [hχ, hu, hg]; exact e1.symm) ?_⟩
    rw [hxu', ← Complex.orthonormalBasisOneI.repr.injective e2, he]

/-- The model is covered by its charts. -/
theorem massCovered_model : Causal.SingularGeneral.MassCovered (Causal.Massive π) {π} := Causal.SingularGeneral.isMassSpacetime_epi.1.covered

/-- **The structure of `ℝ × P`**: the one that makes the four tubes morphisms. -/
theorem exists_str : ∃ _ : Causal.SingularGXStructure 𝐆 𝐗 Sp, Causal.SFALocal.MassACovered Sp ∧ ∀ i, Causal.SingularRigid.IsMorOn 𝐆 𝐗 (⊤ : Opens tube) (emb i) := by
  haveI : Nonempty tube := ⟨⟨(0, kap 0), mem_tube.2 (by simp)⟩⟩
  have h0 := Causal.SingularRigid.massACovered_opens massCovered_model.massACovered tube
  refine Exists.elim (Causal.SingularRigid.exists_massGlue (Z := Sp) (ι := Idx) (M := fun _ => tube) (fun _ => ⟨inferInstance, h0⟩) emb isOpenEmbedding_emb
    exists_emb ?_) fun t ht => ⟨t.1, t.2, ht⟩
  intro i j
  refine ⟨invFun (emb j) ∘ emb i, ?_, fun x hx => invFun_eq hx⟩
  rcases eq_or_ne i j with rfl | hij
  · exact (Causal.SingularRigid.isMorOn_id _).congr fun x _ => (leftInverse_invFun (emb_injective i) x).symm
  refine Causal.SingularRigid.isMorOn_corestrict_iff.2 fun x hx => ?_
  obtain ⟨y, hy⟩ : emb i x ∈ range (emb j) := hx
  obtain ⟨u, hu, hxu⟩ := exists_kap x
  obtain ⟨w, hw, hyw⟩ := exists_kap y
  have hxy : q (cen i + u) = q (cen j + w) ∧ x.1.1 = y.1.1 := by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hy
    refine ⟨?_, e1.symm⟩
    rw [← coneTo_kap, ← coneTo_kap, ← show x.1.2 = kap u from congrArg Prod.snd hxu, ← show y.1.2 = kap w from congrArg Prod.snd hyw]
    exact e2.symm
  obtain ⟨w', m, n, hw', hkw, hv⟩ : ∃ (w' : ℂ) (m n : ℤ), ‖w'‖ < 1 / 2 ∧ kap w = kap w' ∧ cen j + w' = cen i + u + gau m n := by
    obtain ⟨m, n, h | h⟩ := q_eq_iff.1 hxy.1
    · exact ⟨w, m, n, hw, rfl, h⟩
    · obtain ⟨m', n', h'⟩ := two_cen j
      exact ⟨-w, m' + -m, n' + -n, by rwa [norm_neg], (kap_neg w).symm, by rw [← gau_add, ← gau_neg]; linear_combination h' - h⟩
  have hd := half_le_norm hij m n
  set v := cen i - cen j + gau m n with hvd
  have hwv : w' = u + v := by rw [hvd]; linear_combination hv
  have hu0 : u ≠ 0 := by rintro rfl; rw [zero_add] at hwv; rw [hwv] at hw'; linarith
  have huv : u + v ≠ 0 := fun h => by rw [eq_neg_of_add_eq_zero_left h, norm_neg] at hu; linarith
  obtain ⟨χ, hχ, hxs, hxv, hf⟩ := exists_transl x.1.1 hu0 huv
  rw [← hxu] at hxs hxv
  have hval : Causal.SingularRigid.IsMorOn 𝐆 𝐗 (⊤ : Opens tube) (Subtype.val : tube → Causal.Massive π) :=
    Causal.SingularRigid.isMorOn_top_iff.2 ⟨Causal.isAEMorphism_opensSingular_val _, tube.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph⟩
  obtain ⟨θ, hθ, hxθ, he⟩ := (hχ.isMorOn.comp (W := ⟨Subtype.val ⁻¹' χ.source, χ.open_source.preimage continuous_subtype_val⟩) (hval.mono le_top)
    fun _ h => h) x hxs
  refine ⟨θ, hθ, hxθ, EventuallyEq.trans ?_ he⟩
  have hct : ContinuousAt (fun x' : tube => χ x') x := (χ.continuousAt hxs).comp continuous_subtype_val.continuousAt
  have htub : χ x ∈ tube := by rw [hxv, ← hwv, ← hkw]; exact mem_tube.2 hw
  filter_upwards [hct.preimage_mem_nhds (tube.isOpen.mem_nhds htub), (χ.open_source.preimage continuous_subtype_val).mem_nhds hxs] with x' h1 h2
  obtain ⟨z, hz, hz'⟩ := hf x' h2
  have h3 : emb j ⟨χ x', h1⟩ = emb i x' := by
    refine Prod.ext (show (χ x').1 = x'.1.1 by rw [hz']) ?_
    show coneTo j (χ x').2 = coneTo i x'.1.2
    rw [hz, show (χ x').2 = kap (z + v) from congrArg Prod.snd hz', coneTo_kap, coneTo_kap, show cen j + (z + v) = cen i + z + gau m n by rw [hvd]; ring, q_add_gau]
  show ((invFun (emb j) (emb i x') : tube) : Causal.Massive π) = χ x'
  rw [← h3, leftInverse_invFun (emb_injective j)]

/-- The structure of `ℝ × P`. -/
noncomputable local instance str : Causal.SingularGXStructure 𝐆 𝐗 Sp := Classical.choose exists_str

/-- `ℝ × P` is an `𝔼_{≥0}`-manifold. -/
theorem covered : Causal.SFALocal.MassACovered Sp := (Classical.choose_spec exists_str).1

/-- The four tubes are morphisms. -/
theorem isMorOn_emb (i : Idx) : Causal.SingularRigid.IsMorOn 𝐆 𝐗 (⊤ : Opens tube) (emb i) := (Classical.choose_spec exists_str).2 i

/-- The same, for `Causal.SingularGeneral.MassCovered`. -/
theorem covered' : Causal.SingularGeneral.MassCovered Sp (Ici 0) := Causal.SingularGeneral.massCovered_Ici.2 covered

/-- The causality of `ℝ × P`. -/
noncomputable def caus : Causal.Causality Sp := Causal.SingularGeneral.atlasCausality covered'

/-- `ℝ × P` is a spacetime. -/
theorem isMassManifold : Causal.SingularComponents.IsMassManifold caus := ⟨inferInstance, inferInstance, covered', rfl⟩

/-- The image of the tube `i`. -/
noncomputable def img (i : Idx) : Opens Sp := ⟨range (emb i), (isOpenEmbedding_emb i).isOpen_range⟩

/-- In each tube the relations are those of `𝔼_π`. -/
theorem le_img_iff (i : Idx) (a b : tube) : caus.le (img i) (emb i a) (emb i b) ↔ (Causal.massive π).le tube a b := by
  have h1 : Causal.SingularGeneral.IsMassSpacetime (Ici 0) (Causal.massive π) :=
    Causal.SingularGeneral.isMassSpacetime_epi.1.mono (singleton_subset_iff.2 Real.pi_pos.le)
  have h2 : Causal.SingularGeneral.MassCovered tube (Ici 0) :=
    Causal.SingularGeneral.massCovered_Ici.2 (Causal.SingularRigid.massACovered_opens massCovered_model.massACovered tube)
  refine (Causal.SingularCBG.rel_range_iff h2 covered' rfl rfl (Causal.SingularRigid.isMorOn_top_iff.1 (isMorOn_emb i)).1 (emb_injective i) (V := img i) rfl a b).1.trans
    (Causal.SingularCBG.rel_range_iff h2 h1.covered rfl h1.causality_eq (Causal.isAEMorphism_opensSingular_val _) Subtype.val_injective (V := tube)
    Subtype.range_coe.symm a b).1.symm

/-- A displacement in the tube is a displacement in the plane, from any lift of its origin. -/
theorem q_cen_rep {i : Idx} {u z : ℂ} (h : q z = q (cen i + u)) (v : ℂ) : ∃ w, q w = q (cen i + v) ∧ (‖z - w‖ = ‖u - v‖) := by
  obtain ⟨m, n, h1 | h1⟩ := q_eq_iff.1 h.symm
  · exact ⟨cen i + v + gau m n, q_add_gau _ _ _, by rw [h1]; congr 1; ring⟩
  · refine ⟨-(cen i + v) + gau m n, (q_eq_iff.2 ⟨m, n, Or.inr rfl⟩).symm, ?_⟩
    rw [h1, ← norm_neg]; congr 1; ring

/-- One step of the causality, seen in the plane. -/
theorem step {i : Idx} {p p' : Sp} (h : caus.le (img i) p p') {z : ℂ} (hz : q z = p.2) : ∃ w, q w = p'.2 ∧ ‖z - w‖ ≤ p'.1 - p.1 := by
  obtain ⟨a, rfl⟩ : p ∈ range (emb i) := caus.le_mem_left h
  obtain ⟨b, rfl⟩ : p' ∈ range (emb i) := caus.le_mem_right h
  have h1 := Causal.massive_le_top_iff.1 ((Causal.massive π).le_mono le_top ((le_img_iff i a b).1 h))
  obtain ⟨u, hu, ha⟩ := exists_kap a
  obtain ⟨v, hv, hb⟩ := exists_kap b
  have ha' : a.1.2 = kap u := congrArg Prod.snd ha
  have hb' : b.1.2 = kap v := congrArg Prod.snd hb
  have hz' : q z = q (cen i + u) := by rw [hz, ← coneTo_kap, ← ha']; rfl
  have hb2 : (emb i b).2 = q (cen i + v) := by rw [← coneTo_kap, ← hb']; rfl
  rw [ha', hb', dist_kap] at h1
  rw [hb2]
  show ∃ w, _ ∧ _ ≤ b.1.1 - a.1.1
  rcases min_le_iff.1 h1 with h | h
  · obtain ⟨w, hw, hn⟩ := q_cen_rep hz' v
    exact ⟨w, hw, hn.trans_le h⟩
  · obtain ⟨w, hw, hn⟩ := q_cen_rep hz' (-v)
    exact ⟨w, hw.trans (q_cen_neg i v), hn.trans_le (by rwa [sub_neg_eq_add])⟩

/-- The causality, seen in the plane: the future of `(t, z)`. -/
theorem exists_of_le {p p' : Sp} (h : caus.le ⊤ p p') {z : ℂ} (hz : q z = p.2) : ∃ w, q w = p'.2 ∧ ‖z - w‖ ≤ p'.1 - p.1 := by
  have hch := ((Causal.Precausality.absolutelyMinimal_iff.1 caus.absolutelyMinimal) (range img) (fun x _ => by
    obtain ⟨i, hi⟩ := exists_emb x; exact ⟨_, ⟨i, rfl⟩, hi⟩) ⊤ le_top p p').1 h
  clear h
  induction hch with
  | single h => obtain ⟨_, ⟨i, rfl⟩, h⟩ := h; exact step (caus.le_mono inf_le_right h) hz
  | tail _ h ih =>
    obtain ⟨w, hw, h1⟩ := ih
    obtain ⟨_, ⟨i, rfl⟩, h⟩ := h
    obtain ⟨w', hw', h2⟩ := step (caus.le_mono inf_le_right h) hw
    exact ⟨w', hw', by linarith [norm_sub_le_norm_sub_add_norm_sub z w w']⟩

/-- Short causal segments of the plane go to causally related points. -/
theorem le_of_short {t t' : ℝ} {z w : ℂ} (h : ‖z - w‖ ≤ t' - t) (h8 : t' - t ≤ 1 / 8) : caus.le ⊤ (t, q z) (t', q w) := by
  obtain ⟨i, m, n, u, hu, rfl⟩ := exists_cen z
  set v := w - cen i - gau m n with hv
  have hw : w = cen i + v + gau m n := by rw [hv]; ring
  have huv : u - v = cen i + u + gau m n - w := by rw [hv]; ring
  rw [← huv] at h
  have hv2 : ‖v‖ < 1 / 2 := by linarith [norm_le_norm_add_norm_sub' v u, norm_sub_rev u v]
  have hu2 : ‖u‖ < 1 / 2 := by linarith
  have hsub : (Causal.massive π).diamond ⊤ (t, kap u) (t', kap v) ⊆ (tube : Set (Causal.Massive π)) := fun r hr => by
    obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hr
    rw [Causal.massive_le_top_iff] at h1 h2
    have h3 := dist_triangle Causal.Cone.apex (kap u) r.2
    have h4 := dist_nonneg (x := r.2) (y := kap v)
    rw [dist_apex_kap] at h3
    show dist _ _ < _
    simp only at h1 h2
    linarith
  have h1 : (Causal.massive π).le ⊤ ((t, kap u) : Causal.Massive π) (t', kap v) :=
    Causal.massive_le_top_iff.2 (by rw [dist_kap]; exact (min_le_left _ _).trans h)
  have h2 := E0AbsMax.le_of_diamond_subset Causal.massive_causallyArcConnected hsub
    (Causal.Causality.mem_diamond.2 ⟨(Causal.massive π).le_refl trivial, h1⟩) (Causal.Causality.mem_diamond.2 ⟨h1, (Causal.massive π).le_refl trivial⟩) h1
  have h3 := caus.le_mono le_top ((le_img_iff i ⟨_, mem_tube.2 hu2⟩ ⟨_, mem_tube.2 hv2⟩).2 h2)
  rwa [emb_mk hu2, emb_mk hv2, ← q_add_gau (cen i + u) m n, ← q_add_gau (cen i + v) m n, ← hw] at h3

/-- **Causal segments of the plane go to causally related points.** -/
theorem le_of_norm_le {t t' : ℝ} {z w : ℂ} (h : ‖z - w‖ ≤ t' - t) : caus.le ⊤ (t, q z) (t', q w) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (8 * (t' - t)) (one_lt_two (α := ℝ))
  have key : ∀ (n : ℕ) (t t' : ℝ) (z w : ℂ), ‖z - w‖ ≤ t' - t → 8 * (t' - t) ≤ 2 ^ n → caus.le ⊤ (t, q z) (t', q w) := by
    intro n
    induction n with
    | zero => intro t t' z w h h8; exact le_of_short h (by rw [pow_zero] at h8; linarith)
    | succ n ih =>
      intro t t' z w h h8
      rw [pow_succ] at h8
      have h1 : z - (z + w) / 2 = (z - w) / 2 := by ring
      have h2 : (z + w) / 2 - w = (z - w) / 2 := by ring
      have h3 : ‖(z - w) / 2‖ = ‖z - w‖ / 2 := by rw [norm_div]; norm_num
      exact caus.le_trans (ih t ((t + t') / 2) z ((z + w) / 2) (by rw [h1, h3]; linarith) (by linarith))
        (ih ((t + t') / 2) t' ((z + w) / 2) w (by rw [h2, h3]; linarith) (by linarith))
  exact key n t t' z w h hn.le

/-- The past of `(t', w)`. -/
theorem exists_of_le' {p p' : Sp} (h : caus.le ⊤ p p') {w : ℂ} (hw : q w = p'.2) : ∃ z, q z = p.2 ∧ ‖z - w‖ ≤ p'.1 - p.1 := by
  obtain ⟨z, hz⟩ := q_surjective p.2
  obtain ⟨w', hw', h1⟩ := exists_of_le h hz
  obtain ⟨m, n, h2 | h2⟩ := q_eq_iff.1 (hw'.trans hw.symm)
  · exact ⟨z + gau m n, by rw [q_add_gau, hz], by rw [h2, add_sub_add_right_eq_sub]; exact h1⟩
  · refine ⟨-z + gau m n, (q_eq_iff.2 ⟨m, n, Or.inr rfl⟩).symm.trans hz, ?_⟩
    rw [h2, add_sub_add_right_eq_sub, neg_sub_neg, norm_sub_rev]; exact h1

/-- Time increases strictly. -/
theorem fst_lt {p p' : Sp} (h : caus.le ⊤ p p') (hne : p ≠ p') : p.1 < p'.1 := by
  obtain ⟨z, hz⟩ := q_surjective p.2
  obtain ⟨w, hw, h1⟩ := exists_of_le h hz
  rcases (sub_nonneg.1 ((norm_nonneg _).trans h1)).lt_or_eq with h2 | h2
  · exact h2
  · rw [h2, sub_self] at h1
    obtain rfl := sub_eq_zero.1 (norm_le_zero_iff.1 h1)
    exact absurd (Prod.ext h2 (hz.symm.trans hw)) hne

/-- Time increases. -/
theorem fst_le {p p' : Sp} (h : caus.le ⊤ p p') : p.1 ≤ p'.1 := by
  by_cases hne : p = p'
  · rw [hne]
  · exact (fst_lt h hne).le

/-- **`ℝ × P` is globally hyperbolic.** -/
theorem globallyHyperbolic : caus.GloballyHyperbolic := by
  refine ⟨fun p p' h h' => by_contra fun hne => lt_irrefl _ ((fst_lt h hne).trans (fst_lt h' (Ne.symm hne))), fun p p' => ?_⟩
  obtain ⟨z, hz⟩ := q_surjective p.2
  obtain ⟨w, hw⟩ := q_surjective p'.2
  set G : ℝ × ℂ → Sp := Prod.map id q
  have hG : Continuous G := continuous_id.prodMap continuous_q
  set R := p'.1 - p.1
  have hK : ∀ c : ℂ, IsCompact (Icc p.1 p'.1 ×ˢ Metric.closedBall c R) := fun c => isCompact_Icc.prod (isCompact_closedBall c R)
  have h1 : IsCompact (G '' ((Icc p.1 p'.1 ×ˢ Metric.closedBall z R) ∩ {x | ‖z - x.2‖ ≤ x.1 - p.1})) :=
    ((hK z).inter_right (isClosed_le (by fun_prop) (by fun_prop))).image hG
  have h2 : IsCompact (G '' ((Icc p.1 p'.1 ×ˢ Metric.closedBall w R) ∩ {x | ‖x.2 - w‖ ≤ p'.1 - x.1})) :=
    ((hK w).inter_right (isClosed_le (by fun_prop) (by fun_prop))).image hG
  convert h1.inter h2
  ext r
  constructor
  · intro hr
    obtain ⟨hr1, hr2⟩ := Causal.Causality.mem_diamond.1 hr
    have h3 : r.1 ∈ Icc p.1 p'.1 := ⟨fst_le hr1, fst_le hr2⟩
    obtain ⟨x, hx, hx'⟩ := exists_of_le hr1 hz
    obtain ⟨y, hy, hy'⟩ := exists_of_le' hr2 hw
    refine ⟨⟨(r.1, x), ⟨⟨h3, ?_⟩, hx'⟩, Prod.ext rfl hx⟩, ⟨(r.1, y), ⟨⟨h3, ?_⟩, hy'⟩, Prod.ext rfl hy⟩⟩
    · rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hx'.trans (by linarith [h3.2])
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hy'.trans (by linarith [h3.1])
  · rintro ⟨⟨x, ⟨-, hx⟩, rfl⟩, y, ⟨-, hy⟩, hyx⟩
    refine Causal.Causality.mem_diamond.2 ⟨?_, ?_⟩
    · have := le_of_norm_le hx; rwa [hz] at this
    · rw [← hyx]; have := le_of_norm_le hy; rwa [hw] at this

/-- `ℝ × P` is connected. -/
local instance : ConnectedSpace Sp :=
  haveI : ConnectedSpace Pil := q_surjective.connectedSpace continuous_q
  inferInstance

/-- The causal facts of `ℝ × P`. -/
theorem singularFlatAxioms : caus.SingularFlatAxioms (Causal.SFALocal.sing Sp) :=
  Causal.SFAManifolds.singularFlatAxioms caus.absolutelyMinimal isMassManifold.isoChartsCover

/-- **`{a} × P` is a Cauchy surface.** -/
theorem isCauchySurface_slice (a : ℝ) : caus.IsCauchySurface {p : Sp | p.1 = a} := by
  intro I γ hγ
  have hS := singularFlatAxioms
  have hle := fun u (hu : u ∈ I) u' (hu' : u' ∈ I) h => hγ.1.le_of_le hu hu' h
  have hK : ∀ b c : ℝ, IsCompact (Icc b c ×ˢ (univ : Set Pil)) := fun b c => isCompact_Icc.prod isCompact_univ
  have hex := fun b c => hγ.forall_notMem_of_isCompact hS.causallyArcConnected globallyHyperbolic.1 (globallyHyperbolic.stronglyCausal hS.tarentin)
    (globallyHyperbolic.isClosed_Jplus_singleton hS.tarentin) (globallyHyperbolic.isClosed_Jminus_singleton hS.tarentin) hS.Jminus_ne_singleton
    hS.Jplus_ne_singleton (hK b c)
  obtain ⟨u₀, hu₀⟩ := hγ.1.nonempty
  obtain ⟨s₁, hs₁, h₁⟩ : ∃ s ∈ I, (γ s).1 ≤ a := by
    by_contra hcon
    push Not at hcon
    obtain ⟨-, t₁, ht₁, h⟩ := hex a (γ u₀).1
    have hm : min t₁ u₀ ∈ I := by rcases min_choice t₁ u₀ with h' | h' <;> rw [h'] <;> assumption
    exact h _ hm (min_le_left _ _) ⟨⟨(hcon _ hm).le, fst_le (hle _ hm _ hu₀ (min_le_right _ _))⟩, trivial⟩
  obtain ⟨s₂, hs₂, h₂⟩ : ∃ s ∈ I, a ≤ (γ s).1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨t₁, ht₁, h⟩, -⟩ := hex (γ u₀).1 a
    have hm : max t₁ u₀ ∈ I := by rcases max_choice t₁ u₀ with h' | h' <;> rw [h'] <;> assumption
    exact h _ hm (le_max_left _ _) ⟨⟨fst_le (hle _ hu₀ _ hm (le_max_right _ _)), (hcon _ hm).le⟩, trivial⟩
  obtain ⟨s, hs, hsc⟩ : ∃ s ∈ I, (γ s).1 = a := by
    rcases le_total s₁ s₂ with h12 | h21
    · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc h12 (continuous_fst.comp_continuousOn (hγ.1.continuousOn_Icc hs₁ hs₂)) ⟨h₁, h₂⟩
      exact ⟨s, hγ.1.ordConnected.out hs₁ hs₂ hs, hs0⟩
    · exact ⟨s₂, hs₂, le_antisymm ((fst_le (hle s₂ hs₂ s₁ hs₁ h21)).trans h₁) h₂⟩
  refine ⟨γ s, ⟨⟨s, hs, rfl⟩, hsc⟩, ?_⟩
  rintro _ ⟨⟨s', hs', rfl⟩, hs'c⟩
  have hs'c' : (γ s').1 = a := hs'c
  by_contra hne
  rcases le_total s s' with h | h
  · exact absurd (fst_lt (hle s hs s' hs' h) (Ne.symm hne)) (by rw [hsc, hs'c']; exact lt_irrefl _)
  · exact absurd (fst_lt (hle s' hs' s hs h) hne) (by rw [hsc, hs'c']; exact lt_irrefl _)

/-- `{a} × P` is compact. -/
theorem isCompact_slice (a : ℝ) : IsCompact {p : Sp | p.1 = a} := by
  convert (isCompact_singleton (x := a)).prod (isCompact_univ (X := Pil))
  ext p; simp

/-- The points of type `α` of `ℝ × P` are those of `𝔼_π`. -/
theorem mem_sing_emb (i : Idx) (a : tube) (α : ℝ) : emb i a ∈ Causal.SFALocal.sing Sp α ↔ (a : Causal.Massive π) ∈ Causal.SFALocal.sing (Causal.Massive π) α := by
  have hval : Causal.SingularRigid.IsMorOn 𝐆 𝐗 (⊤ : Opens tube) (Subtype.val : tube → Causal.Massive π) :=
    Causal.SingularRigid.isMorOn_top_iff.2 ⟨Causal.isAEMorphism_opensSingular_val _, tube.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph⟩
  exact ((isMorOn_emb i).mem_sing_iff trivial α).symm.trans (hval.mem_sing_iff trivial α)

/-- The points of type `π` of `𝔼_π` are those of its axis. -/
theorem mem_sing_model {x : Causal.Massive π} : x ∈ Causal.SFALocal.sing (Causal.Massive π) π ↔ x.2 = Causal.Cone.apex := by
  have h := (Causal.SFALocal.sing_model (some ⟨π, Real.pi_pos⟩) π).trans (if_pos rfl)
  have h1 : Causal.Sing 𝐆 𝐗 (Causal.Massive π) = Causal.singLine π := Causal.EAlphaGX.sing_eq (by linarith [Real.pi_pos])
  exact (Set.ext_iff.1 h x).trans (Set.ext_iff.1 h1 x)

/-- **`ℝ × P` is an `𝔼_π`-manifold.** -/
theorem massCovered_pi : Causal.SingularGeneral.MassCovered Sp {π} := by
  refine Causal.SingularGeneral.massCovered_iff.2 ⟨covered, fun α ⟨x, hx⟩ => ?_⟩
  obtain ⟨i, a, rfl⟩ := exists_emb x
  exact (Causal.SingularGeneral.massCovered_iff.1 massCovered_model).2 α ⟨_, (mem_sing_emb i a α).1 hx⟩

/-- **Its singular points are the four lines `ℝ × {q (cen i)}`.** -/
theorem mem_sing_iff (p : Sp) : p ∈ Causal.SFALocal.sing Sp π ↔ ∃ i, p.2 = q (cen i) := by
  constructor
  · intro h
    obtain ⟨i, a, rfl⟩ := exists_emb p
    refine ⟨i, ?_⟩
    show coneTo i a.1.2 = _
    rw [mem_sing_model.1 ((mem_sing_emb i a π).1 h), ← kap_zero, coneTo_kap, add_zero]
  · rintro ⟨i, h⟩
    have h1 : emb i ⟨(p.1, kap 0), mem_tube.2 (by simp)⟩ = p := by rw [emb_mk (by simp), add_zero, ← h]
    rw [← h1, mem_sing_emb, mem_sing_model]
    exact kap_zero

/-- The four lines are distinct. -/
theorem q_cen_injective : Injective fun i => q (cen i) := fun i j h => by
  by_contra hij
  obtain ⟨m, n, h1 | h1⟩ := q_eq_iff.1 h
  · have := half_le_norm hij m n
    rw [show cen i - cen j + gau m n = 0 by rw [h1]; ring, norm_zero] at this; linarith
  · obtain ⟨m', n', h2⟩ := two_cen j
    have := half_le_norm hij (m' + -m) (n' + -n)
    rw [← gau_add, ← gau_neg, show cen i - cen j + (gau m' n' + -gau m n) = 0 by linear_combination h1 - h2, norm_zero] at this; linarith

/-! ### In the words of lean-gx -/

section Instance

attribute [local instance] causalStr

/-- **An `𝔼_π`-manifold, connected and globally hyperbolic, with a time function whose levels are compact Cauchy surfaces**, each with
four massive points. -/
theorem exists_pillow : ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (D : Causal.Causality N) (T : N → ℝ), IsSpacetime D ∧
    ConnectedSpace N ∧ D.GloballyHyperbolic ∧ BTZType.IsEManifold N {π} ∧ Continuous T ∧ (∀ x y, D.le ⊤ x y → x ≠ y → T x < T y) ∧
      (∀ a, IsConnected {x | T x < a}) ∧ ∀ a, D.IsCauchySurface {x | T x = a} ∧ IsCompact {x | T x = a} ∧ ({x | T x = a} ∩ singType N π).ncard = 4 := by
  letI : SingularGXStructure 𝐆 𝐗 Sp := (strEquiv 𝐆 𝐗 Sp).symm str
  refine ⟨Sp, _, inferInstance, caus, Prod.fst, isSpacetime_iff_isMassManifold.2 isMassManifold, inferInstance, globallyHyperbolic, ?_, continuous_fst,
    fun _ _ h hne => fst_lt h hne, fun a => ?_, fun a => ⟨isCauchySurface_slice a, isCompact_slice a, ?_⟩⟩
  · exact isEManifold_iff.2 massCovered_pi
  · haveI : ConnectedSpace Pil := q_surjective.connectedSpace continuous_q
    convert (isConnected_Iio (a := a)).prod (isConnected_univ (α := Pil))
    ext x; simp
  · have h1 : {x : Sp | x.1 = a} ∩ singType Sp π = range fun i : Idx => ((a, q (cen i)) : Sp) := by
      rw [singType_eq_sing]
      ext x
      constructor
      · rintro ⟨hx, h⟩
        obtain ⟨i, hi⟩ := (mem_sing_iff x).1 h
        exact ⟨i, Prod.ext (Eq.symm hx) hi.symm⟩
      · rintro ⟨i, rfl⟩; exact ⟨rfl, (mem_sing_iff _).2 ⟨i, rfl⟩⟩
    rw [h1, ← image_univ, Set.ncard_image_of_injective _ fun i j h => q_cen_injective (congrArg Prod.snd h), Set.ncard_univ]
    simp

end Instance

end Pillow

section Instances

attribute [local instance] causalStr

/-- **An instance where (i) and (ii) are false**: a connected, globally hyperbolic, Cauchy-compact `𝔼_π`-manifold with massive points, `{t < 0}` in
`ℝ × P`, which is not Cauchy-maximal. -/
theorem exists_instance_false : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (C : Causal.Causality M), IsSpacetime C ∧
    ConnectedSpace M ∧ C.GloballyHyperbolic ∧ IsCauchyCompact C ∧ BTZType.IsEManifold M {π} ∧ (singType M π).Nonempty ∧ ¬ IsCauchyMaximal C {π} ∧
      ¬ IsEAMaximal.{0, 0} M {π} := by
  obtain ⟨N, _, _, D, T, hD, hNc, hG, hA, hTc, hTs, hTn, hT⟩ := Pillow.exists_pillow
  have hS := EGeZeroCausality.singularFlatAxioms hD
  let W : Opens N := ⟨{x | T x < 0}, isOpen_lt hTc continuous_const⟩
  have hpast : ∀ x y, x ∈ W → D.le ⊤ y x → y ∈ W := fun x y hx h => by
    by_cases hne : y = x
    · exact hne ▸ hx
    · exact (hTs _ _ h hne).trans hx
  have hC : IsSpacetime (openCausality D W) := isSpacetime_opens hD W (hS.causallyArcConnected.absolutelyMinimalOn_all W)
  have hW : D.IsCauchySurfaceOn W {x | T x = -1} :=
    Causal.Causality.isCauchySurfaceOn_of_isPast hS.causallyArcConnected hG.1 hTc hTs (W := W) (fun x y => hpast x y)
      (fun x hx => show T x < 0 by rw [show T x = -1 from hx]; norm_num) (hT (-1)).1
  have hr : (Subtype.val : W → N) '' (Subtype.val ⁻¹' {x | T x = -1}) = {x | T x = -1} := by
    refine image_preimage_eq_of_subset fun x hx => ⟨⟨x, ?_⟩, rfl⟩
    show T x < 0
    rw [show T x = -1 from hx]; norm_num
  obtain ⟨x, hx, hxs⟩ := Set.nonempty_of_ncard_ne_zero (by rw [(hT (-1)).2.2]; norm_num)
  have hxW : x ∈ W := show T x < 0 by rw [show T x = -1 from hx]; norm_num
  haveI : Nonempty W := ⟨⟨x, hxW⟩⟩
  have hGW : (openCausality D W).GloballyHyperbolic := Causal.Causality.globallyHyperbolic_toSubtype
    (Causal.Causality.GloballyHyperbolicOn.of_causallyConvexIn hS.causallyArcConnected hG ⟨le_top, fun _ _ _ hq _ hz =>
      hpast _ _ hq (Causal.Causality.mem_diamond.1 hz).2⟩)
  have hSW : (openCausality D W).IsCauchySurface (Subtype.val ⁻¹' {x | T x = -1}) :=
    ((E0CBG.isEMorphismOn_of_chartIso (chartIso_opens D W)).isCauchySurfaceOn_image_iff Subtype.val_injective.injOn (V := ⊤) (U := W)
      (fun _ _ => by simp [Causal.mem_chartSource]) (by simp) (subset_univ _)).2 (hr.symm ▸ hW)
  have hφ : IsCauchyEmb (openCausality D W) D (Subtype.val : W → N) := ⟨hGW, hG, isAEMorphism_opensSingular_val W, W.isOpen.isOpenEmbedding_subtypeVal,
    _, hSW, by rw [hr]; exact (hT (-1)).1⟩
  have hWA : BTZType.IsEManifold W {π} := fun y hy => by
    haveI := hD.isEManifold.locallyConnectedSpace
    have hy' := (Set.ext_iff.1 (hφ.3.preimage_reg_sing hφ.4.isLocalHomeomorph).2 y).2 hy
    obtain ⟨α, -, h1⟩ := hC.isEManifold y hy
    obtain ⟨β, hβ, h2⟩ := hA y hy'
    exact ⟨α, (hasType_image hφ.3 hφ.4 h1).unique hy' h2 ▸ hβ, h1⟩
  have hWc : ConnectedSpace W := isConnected_iff_connectedSpace.1 (hTn 0)
  have hc : IsCauchyCompact (openCausality D W) := ⟨_, hSW, W.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_iff.2 (by
    have h := (hT (-1)).2.1
    rwa [← hr] at h)⟩
  have hns : ¬ Surjective (Subtype.val : W → N) := fun h => by
    obtain ⟨y, hy, -⟩ := Set.nonempty_of_ncard_ne_zero (by rw [(hT 0).2.2]; norm_num)
    obtain ⟨z, rfl⟩ := h y
    exact absurd z.2 (by show ¬ T z < 0; rw [show T z = 0 from hy]; exact lt_irrefl 0)
  have hnm : ¬ IsCauchyMaximal (openCausality D W) {π} := fun h => hns (h N D _ hD hA hφ)
  have hxW' : (⟨x, hxW⟩ : W) ∈ singType W π := by
    have h1 := (Set.ext_iff.1 (hφ.3.preimage_reg_sing hφ.4.isLocalHomeomorph).2 ⟨x, hxW⟩).1 hxs.1
    obtain ⟨α, rfl, h2⟩ := hWA _ h1
    exact ⟨h1, h2⟩
  exact ⟨W, _, _, _, hC, hWc, hGW, hc, hWA, ⟨_, hxW'⟩, hnm, fun h => hnm ((btzprop_cauchy_abs_max hC hWA hGW hc).2 h)⟩

/-- **An instance where (i) and (ii) are true**: a connected, globally hyperbolic, Cauchy-compact, Cauchy-maximal `𝔼_π`-manifold with massive points.
It does not satisfy the letter of l.1044. -/
theorem exists_instance_true : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (C : Causal.Causality M), IsSpacetime C ∧
    ConnectedSpace M ∧ C.GloballyHyperbolic ∧ IsCauchyCompact C ∧ BTZType.IsEManifold M {π} ∧ (singType M π).Nonempty ∧ IsCauchyMaximal C {π} ∧
      IsEAMaximal.{0, 0} M {π} ∧ IsBTZMaximal.{0, 0} C ∧ ¬ IsEAMaximalLetter.{0, 0} M {π} := by
  obtain ⟨N, _, _, D, T, hD, hNc, hG, hA, -, -, -, hT⟩ := Pillow.exists_pillow
  obtain ⟨M, _, s, C, φ, h1, h2, h3, -⟩ := Causal.SingularComponents.exists_cauchyMax.{0, 0, 0} (isSpacetime_iff_isMassManifold.1 hD) hG
  letI : SingularGXStructure 𝐆 𝐗 M := (strEquiv 𝐆 𝐗 M).symm s
  have hC : IsSpacetime C := isSpacetime_iff_isMassManifold.2 h1
  have hφ : IsCauchyEmb D C φ := (isCauchyEmb_iff_isMassCauchyEmbedding hD hC).2 h2
  have hMc := hφ.connectedSpace hC
  have hMA := hφ.isEManifold hC hA
  have hc : IsCauchyCompact C := ⟨_, isCauchySurface_image hD hC hG hφ.2 hφ.3 hφ.4.injective (hT 0).1 (hT 0).2.1,
    (hT 0).2.1.image hφ.4.continuous⟩
  have hm : IsCauchyMaximal C {π} := (isCauchyMaximal_iff_isCauchyMax hC hMA).2 h3
  obtain ⟨x, -, hx⟩ := Set.nonempty_of_ncard_ne_zero (by rw [(hT 0).2.2]; norm_num)
  exact ⟨M, _, _, C, hC, hMc, hφ.2, hc, hMA, ⟨_, mem_singType_image hφ.3 hφ.4 hx⟩, hm, (btzprop_cauchy_abs_max hC hMA hφ.2 hc).1 hm,
    isBTZMaximal_of_isCauchyMaximal hC hMA hφ.2 hc hm, false_of_isEAMaximalLetter hC hMA hφ.2⟩

/-- **An instance that is not connected**, for the forms with components. -/
theorem exists_instance_components : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (C : Causal.Causality M), IsSpacetime C ∧
    ¬ ConnectedSpace M ∧ C.GloballyHyperbolic ∧ IsCauchyCompact C ∧ BTZType.IsEManifold M {π} ∧ (singType M π).Nonempty ∧ IsCauchyMaximal C {π} ∧
      IsEAMaximalOver.{0, 0} M {π} ∧ IsBTZMaximal.{0, 0} C := by
  obtain ⟨M, _, _, C, hC, hMc, hG, ⟨S, hS, hSc⟩, hA, ⟨x, hx⟩, hm, -⟩ := exists_instance_true
  obtain ⟨s, D, hP⟩ := Causal.SingularComponents.exists_sum (J := Bool) (X := fun _ => M) (CX := fun _ => C)
    fun _ => (isSpacetime_iff_isMassManifold.1 hC).space
  letI : SingularGXStructure 𝐆 𝐗 (Σ _ : Bool, M) := (strEquiv 𝐆 𝐗 _).symm s
  have hD : IsSpacetime D := isSpacetime_iff_isMassManifold.2 hP.manifold
  have hGD : D.GloballyHyperbolic := hP.globallyHyperbolic_iff.2 fun _ => hG
  have hmor : ∀ j : Bool, IsAEMorphism 𝐆 𝐗 (@Sigma.mk Bool (fun _ => M) j) := fun j =>
    (isAEMorphism_iff_causal (f := (@Sigma.mk Bool (fun _ => M) j))).2 (hP.mor j)
  have hAD : BTZType.IsEManifold (Σ _ : Bool, M) {π} := by
    rintro ⟨j, y⟩ hy
    obtain ⟨α, hα, h2⟩ := hA y ((Set.ext_iff.1 ((hmor j).preimage_reg_sing (IsOpenEmbedding.sigmaMk).isLocalHomeomorph).2 y).1 hy)
    exact ⟨α, hα, hasType_image (hmor j) IsOpenEmbedding.sigmaMk h2⟩
  have hc : IsCauchyCompact D := by
    refine ⟨⋃ j : Bool, Sigma.mk j '' S, hP.isCauchySurface_iff.2 fun j => ?_, isCompact_iUnion fun j => hSc.image continuous_sigmaMk⟩
    convert hS
    ext y; simp
  have hm' : IsCauchyMaximal D {π} := (isCauchyMaximal_iff_isCauchyMax hD hAD).2 (Causal.SingularComponents.cauchyMax_of_pieces hP
    fun j Y _ _ B ψ hY hψ => (isCauchyMaximal_iff_isCauchyMax hC hA).1 hm Y B ψ hY.manifold hψ)
  refine ⟨_, _, _, D, hD, fun h => ?_, hGD, hc, hAD, ⟨_, mem_singType_image (hmor true) IsOpenEmbedding.sigmaMk hx⟩, hm',
    isEAMaximalOver_of_isCauchyMaximal hD hAD hGD hc hm', isBTZMaximal_of_isCauchyMaximal hD hAD hGD hc hm'⟩
  have h1 : IsClopen (range (@Sigma.mk Bool (fun _ => M) true)) := isClopen_range_sigmaMk
  rcases isClopen_iff.1 h1 with h2 | h2
  · exact (range_eq_empty_iff.1 h2).false x
  · obtain ⟨y, hy⟩ : (⟨false, x⟩ : Σ _ : Bool, M) ∈ range (Sigma.mk true) := by rw [h2]; trivial
    cases hy

end Instances

end EGeZeroAbsMax
end GX
