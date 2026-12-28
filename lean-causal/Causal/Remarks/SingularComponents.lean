import Causal.Remarks.SingularComponents.Pieces
import Causal.Remarks.SingularFlow
import Causal.BTZCauchyMaximal

/-!
# Maximal extensions of singular flat spacetimes that are not connected

Programme target `T-loc-singular-btz-components` (layer 3). No label is marked. The author's arXiv 1605.05530 does not ask its manifolds to
be connected (`BTZ_HAL_1.tex:742`, `:869`, `:1251`; l.797 adds the word where it is needed). Here `M` is a Hausdorff, second countable
`E_{≥0}`-manifold (`IsMassManifold`), maybe not connected, maybe empty, and so are all extensions and competitors.

* `IsCauchyMax`, `IsBTZMax`: every Cauchy extension, or BTZ-extension, is onto.
* **`exists_matching_of_cauchy`**, **`exists_matching_of_btz`**: in a Cauchy extension, or BTZ-extension, `N` of `M`, each component of `N`
  contains exactly one component of `M`. `exists_pieces_of_cauchy`, `exists_pieces_of_btz`: the components of an extension of `M` are extensions of the
  components of `M`; conversely, `Pieces.isCauchy_iff`, `Pieces.isBTZ_iff`.
* **`exists_cauchyMax`** (`BTZ_HAL_1.tex:959`), **`exists_btzMax`** (`BTZ_HAL_1.tex:1297`): `M` globally hyperbolic has a maximal Cauchy extension, and
  a maximal BTZ-extension; each is unique up to an isomorphism over `M`, itself unique (`eq_of_comp_eq`).
* **`cauchy_btz_cauchy_manifold`**, **`exists_cauchy_btz_cauchy_manifold`** (`BTZ_HAL_1.tex:1455`, a conjecture there, a question in the author's thesis, absent from the
  published version, arXiv 2108.12631).

## The argument

* Let `d` be a component of a Cauchy extension `N`, and `S'` the Cauchy surface of `N` that comes from `M`. `S' ∩ d` is a Cauchy surface of
  `d`, and `d` is homeomorphic to `(S' ∩ d) × ℝ`: so `S' ∩ d` is connected and not empty, and it is in the image of one component of `M`. Each
  component of `M` meets the Cauchy surface, so `d` contains no other one.
* Let `N` be a BTZ-extension. The regular points of `d` are a connected dense set, and they are in the image of `M`.
* So an extension neither joins two components, nor adds one. A maximal extension of `M` is the sum of those of its components.
* « Cauchy, BTZ, Cauchy » does not go through the components: `BTZTower.eq_top_of_maximal` does not ask that the open sets are connected.

## SCOPE (disclosed)

* Instance: `Causal.Remarks.SingularComponents.Example`, a spacetime with two components that is not BTZ-maximal.
* All angles; the statements among the `E_A`-manifolds are in `Causal.Remarks.SingularComponents.Angles`.
* « Globally hyperbolic » is causal with compact diamonds, as in `Causal.Remarks.SingularBTZMaximal.Extension`; for the paper it is « has a Cauchy surface » (l.869). The
  form with the definition of the paper is in the scaffold, `CausalScaffold.SingularBTZMaximalPaper`, on files that wait on OQ-202.
* « A union of BTZ lines » is read as a set of BTZ points (arXiv 2108.12631, `BTZ_1.tex:325`).
* In `cauchy_btz_cauchy_manifold` the competitors of the hypotheses and those of the conclusion are in one universe, any one.

## Hypothesis checklist

| `BTZ_HAL_1.tex` | here |
|---|---|
| `E_A`-manifold: Hausdorff, second countable, charts in the models (l.742) | ✓ `IsMassManifold`; not connected, as there |
| globally hyperbolic (l.869) | ⚠ reading: `GloballyHyperbolic`, causal with compact diamonds |
| Cauchy-embedding (l.937), Cauchy-maximal (l.946) | ✓ `IsMassCauchyEmbedding`, `IsCauchyMax`; the competitors not asked connected |
| BTZ-embedding (l.1252), BTZ-maximal (l.1301) | ⚠ reading of « BTZ lines » (SCOPE); `IsMassBTZEmbedding`, `IsBTZMax` |
| « unique up to isomorphism » (l.959), « up to isometry » (l.1297) | ✓ and more: over `M`, and unique |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral SingularCBG

namespace SingularComponents

universe u v v₁ v₂ v₃ w z

section Defs

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]

/-- Every Cauchy extension is onto (`BTZ_HAL_1.tex:946`). -/
def IsCauchyMax (C : Causality M) : Prop :=
  ∀ (N : Type w) [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] (D : Causality N) (φ : M → N),
    IsMassManifold D → IsMassCauchyEmbedding C D φ → Surjective φ

/-- Every BTZ-extension is onto (`BTZ_HAL_1.tex:1301`). -/
def IsBTZMax (C : Causality M) : Prop :=
  ∀ (N : Type w) [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] (D : Causality N) (φ : M → N),
    IsMassManifold D → IsMassBTZEmbedding C D φ → Surjective φ

end Defs

/-! ### The components of an extension -/

section Matching

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M} {J : Type w} {X : J → Type v}
  [∀ j, TopologicalSpace (X j)] [∀ j, SingularGXStructure (Flat.isom 2) (Minkowski 2) (X j)] {CX : ∀ j, Causality (X j)} {e : ∀ j, X j → M}
  {N : Type v₁} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {D : Causality N} {φ : M → N}

/-- If a set `T` of the image of `M` is connected and not empty in each component of `N`, and meets each piece of `M`, then the components of `N`
correspond to the pieces of `M`. -/
theorem exists_matching (h : Pieces C CX e) (hN : IsMassManifold D) (hφ : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ) (hφi : Injective φ)
    {T : Set N} (hTφ : T ⊆ range φ) (hTc : ∀ d, IsConnected (T ∩ comp hN d)) (hTj : ∀ j, ∃ x, φ (e j x) ∈ T) :
    ∃ c : J → ConnectedComponents N, Bijective c ∧ ∀ j x, φ (e j x) ∈ comp hN (c j) := by
  have ho := isOpenEmbedding_of_injective h.manifold.covered hN.covered hφ hφi
  choose x hx using hTj
  let c : J → ConnectedComponents N := fun j ↦ ConnectedComponents.mk (φ (e j (x j)))
  have hmem : ∀ j y, φ (e j y) ∈ comp hN (c j) := fun j y ↦ by
    haveI := (h.space j).connected
    have h1 : IsPreconnected (range (φ ∘ e j)) := isPreconnected_range (ho.continuous.comp (h.isOpenEmbedding j).continuous)
    exact ConnectedComponents.coe_eq_coe'.2 (h1.subset_connectedComponent ⟨x j, rfl⟩ ⟨y, rfl⟩)
  refine ⟨c, ⟨fun i j hij ↦ ?_, fun d ↦ ?_⟩, hmem⟩
  · by_contra hne
    obtain ⟨n, -, ⟨m, hm, rfl⟩, m', hm', hmm⟩ := (hTc (c i)).isPreconnected (φ '' h.im i) (φ '' (h.im i : Set M)ᶜ) (ho.isOpenMap _ (h.im i).isOpen)
      (ho.isOpenMap _ (h.isClosed_im i).isOpen_compl) (by
        rintro n ⟨hn, -⟩
        obtain ⟨m, rfl⟩ := hTφ hn
        rw [← image_union, union_compl_self]; exact ⟨m, trivial, rfl⟩)
      ⟨_, ⟨hx i, hmem i _⟩, e i (x i), ⟨_, rfl⟩, rfl⟩
      ⟨_, ⟨hx j, hij ▸ hmem j _⟩, e j (x j), fun ⟨y, hy⟩ ↦ hne (h.disj _ _ _ _ hy), rfl⟩
    exact hm' (hφi hmm ▸ hm)
  · obtain ⟨n, hn, hnd⟩ := (hTc d).nonempty
    obtain ⟨m, rfl⟩ := hTφ hn
    obtain ⟨j, y, rfl⟩ := h.cover m
    exact ⟨j, (hmem j y : ConnectedComponents.mk _ = c j).symm.trans hnd⟩

/-- A Cauchy surface of a connected spacetime is connected. -/
theorem connected_cauchySurface {Y : Type v} [TopologicalSpace Y] [SingularGXStructure (Flat.isom 2) (Minkowski 2) Y] {B : Causality Y}
    (h : IsMassSpacetime (Ici 0) B) (hc : B.IsCausal) {S : Set Y} (hS : B.IsCauchySurface S) : IsConnected S := by
  haveI := h.t2; haveI := h.secondCountable; haveI := h.connected
  obtain ⟨ψ⟩ := SingularSmooth.nonempty_homeomorph h.isoChartsCover hc hS
  haveI : ConnectedSpace (S × ℝ) := ψ.symm.surjective.connectedSpace ψ.symm.continuous
  exact isConnected_iff_connectedSpace.2 ((Prod.fst_surjective (β := ℝ)).connectedSpace continuous_fst)

/-- **Each component of a Cauchy extension contains exactly one component of `M`.** -/
theorem exists_matching_of_cauchy (h : Pieces C CX e) (hN : IsMassManifold D) (hφ : IsMassCauchyEmbedding C D φ) :
    ∃ c : J → ConnectedComponents N, Bijective c ∧ ∀ j x, φ (e j x) ∈ comp hN (c j) := by
  obtain ⟨S, hS, hS'⟩ := hφ.5
  have hP := pieces_components hN
  refine exists_matching h hN hφ.3 hφ.4 (image_subset_range φ S) (fun d ↦ ?_) fun j ↦ ?_
  · have h1 := connected_cauchySurface (hP.space d) (hP.globallyHyperbolic_iff.1 hφ.2 d).1 (hP.isCauchySurface_iff.1 hS' d)
    have h2 := h1.image Subtype.val continuous_subtype_val.continuousOn
    rwa [image_preimage_eq_inter_range, Subtype.range_coe] at h2
  · obtain ⟨x, hx⟩ := (connected_cauchySurface (h.space j) (h.globallyHyperbolic_iff.1 hφ.1 j).1 (h.isCauchySurface_iff.1 hS j)).nonempty
    exact ⟨x, _, hx, rfl⟩

/-- **Each component of a BTZ-extension contains exactly one component of `M`.** -/
theorem exists_matching_of_btz (h : Pieces C CX e) (hN : IsMassManifold D) (hφ : IsMassBTZEmbedding C D φ) :
    ∃ c : J → ConnectedComponents N, Bijective c ∧ ∀ j x, φ (e j x) ∈ comp hN (c j) := by
  have hR := isPortly_reg (Flat.isom 2) (Minkowski 2) N
  refine exists_matching h hN hφ.3 hφ.4 (T := Reg (Flat.isom 2) (Minkowski 2) N) (fun n hn ↦ ?_) (fun d ↦ ⟨?_, ?_⟩) fun j ↦ ?_
  · by_contra hr
    exact SFALocal.sing_subset 0 (hφ.5 hr) hn
  · obtain ⟨n, hn, hnr⟩ := hR.dense.inter_open_nonempty _ (comp hN d).isOpen (isConnected_comp hN d).nonempty
    exact ⟨n, hnr, hn⟩
  · rw [inter_comm]
    exact hR.isPreconnected_inter (comp hN d).isOpen (isConnected_comp hN d).isPreconnected
  · haveI := (h.space j).connected
    obtain ⟨x, hx⟩ := (isPortly_reg (Flat.isom 2) (Minkowski 2) (X j)).dense.nonempty
    refine ⟨x, ?_⟩
    have h1 := (isMorOn_top_of_injective (h.space j).covered h.manifold.covered (h.mor j) (h.inj j)).mem_reg_iff (x := x) trivial
    exact ((isMorOn_top_of_injective h.manifold.covered hN.covered hφ.3 hφ.4).mem_reg_iff (x := e j x) trivial).1 (h1.1 hx)

/-- The components of the extension, named after the pieces of `M`. -/
theorem pieces_of_matching (hN : IsMassManifold D) {c : J → ConnectedComponents N} (hc : Bijective c) :
    Pieces D (X := fun j ↦ comp hN (c j)) (fun j ↦ GluedCausality.onOpen D (comp hN (c j))) fun _ ↦ Subtype.val :=
  (pieces_components hN).reindex hc

/-- **The components of a Cauchy extension are Cauchy extensions of the pieces of `M`**, one each. -/
theorem exists_pieces_of_cauchy (h : Pieces C CX e) (hN : IsMassManifold D) (hφ : IsMassCauchyEmbedding C D φ) :
    ∃ (c : J → ConnectedComponents N) (f : ∀ j, X j → comp hN (c j)), Pieces D (X := fun j ↦ comp hN (c j))
      (fun j ↦ GluedCausality.onOpen D (comp hN (c j))) (fun _ ↦ Subtype.val) ∧ (∀ j x, φ (e j x) = f j x) ∧
        ∀ j, IsMassCauchyEmbedding (CX j) (GluedCausality.onOpen D (comp hN (c j))) (f j) := by
  obtain ⟨c, hc, hmem⟩ := exists_matching_of_cauchy h hN hφ
  have hR := pieces_of_matching hN hc
  let f : ∀ j, X j → comp hN (c j) := fun j x ↦ ⟨φ (e j x), hmem j x⟩
  have hf : ∀ j x, φ (e j x) = f j x := fun _ _ ↦ rfl
  exact ⟨c, f, hR, hf, (h.isCauchy_iff hR hf).1 hφ⟩

/-- **The components of a BTZ-extension are BTZ-extensions of the pieces of `M`**, one each. -/
theorem exists_pieces_of_btz (h : Pieces C CX e) (hN : IsMassManifold D) (hφ : IsMassBTZEmbedding C D φ) :
    ∃ (c : J → ConnectedComponents N) (f : ∀ j, X j → comp hN (c j)), Pieces D (X := fun j ↦ comp hN (c j))
      (fun j ↦ GluedCausality.onOpen D (comp hN (c j))) (fun _ ↦ Subtype.val) ∧ (∀ j x, φ (e j x) = f j x) ∧
        ∀ j, IsMassBTZEmbedding (CX j) (GluedCausality.onOpen D (comp hN (c j))) (f j) := by
  obtain ⟨c, hc, hmem⟩ := exists_matching_of_btz h hN hφ
  have hR := pieces_of_matching hN hc
  let f : ∀ j, X j → comp hN (c j) := fun j x ↦ ⟨φ (e j x), hmem j x⟩
  have hf : ∀ j x, φ (e j x) = f j x := fun _ _ ↦ rfl
  exact ⟨c, f, hR, hf, (h.isBTZ_iff hR hf).1 hφ⟩

end Matching

/-! ### Maximality and uniqueness, from the pieces -/

/-- **A morphism over `M` is unique**, when each component of `N` contains a piece of `M`: rigidity on each component. -/
theorem eq_of_comp_eq {M : Type u} {J : Type w} {X : J → Type v} [TopologicalSpace M] [∀ j, TopologicalSpace (X j)] [∀ j, Nonempty (X j)] {e : ∀ j, X j → M}
    {N : Type v₁} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {D : Causality N}
    {N' : Type v₂} [TopologicalSpace N'] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N'] {D' : Causality N'}
    (hN : IsMassManifold D) (hN' : IsMassManifold D') {φ : M → N} (ho : IsOpen (range φ)) {c : J → ConnectedComponents N} (hc : Surjective c)
    (hmem : ∀ j x, φ (e j x) ∈ comp hN (c j)) {f g : N → N'} (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f) (hfi : Injective f)
    (hg : IsAEMorphism (Flat.isom 2) (Minkowski 2) g) (hgi : Injective g) (h : f ∘ φ = g ∘ φ) : f = g := funext fun n ↦ by
  haveI := hN'.t2
  obtain ⟨j, hj⟩ := hc (ConnectedComponents.mk n)
  refine ((isMorOn_top_of_injective hN.covered hN'.covered hf hfi).mono (W' := comp hN (c j)) le_top).eqOn
    ((isMorOn_top_of_injective hN.covered hN'.covered hg hgi).mono (W' := comp hN (c j)) le_top) (isConnected_comp hN (c j)).isPreconnected
    ((comp hN (c j)).isOpen.inter ho) inter_subset_left ?_ ?_ hj.symm
  · obtain ⟨x⟩ := (inferInstance : Nonempty (X j))
    exact ⟨_, hmem j x, _, rfl⟩
  · rintro _ ⟨-, m, rfl⟩; exact congrFun h m

/-- A bijective morphism over `M` is an isomorphism over `M`. -/
theorem exists_homeomorph {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {D : Causality N}
    {N' : Type w} [TopologicalSpace N'] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N'] {D' : Causality N'} (hN : IsMassManifold D)
    (hN' : IsMassManifold D') {f : N → N'} (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f) (hb : Bijective f) :
    ∃ a : N ≃ₜ N', ⇑a = f ∧ IsAEMorphism (Flat.isom 2) (Minkowski 2) a.symm := by
  have ho := isOpenEmbedding_of_injective hN.covered hN'.covered hf hb.1
  let a : N ≃ₜ N' := (Equiv.ofBijective f hb).toHomeomorphOfIsInducing ho.isInducing
  exact ⟨a, rfl, IsAEMorphism.symm_of_homeomorph (φ := a) hf⟩

section FromPieces

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M} {J : Type w} {X : J → Type v}
  [∀ j, TopologicalSpace (X j)] [∀ j, SingularGXStructure (Flat.isom 2) (Minkowski 2) (X j)] {CX : ∀ j, Causality (X j)} {e : ∀ j, X j → M}
  {N : Type v₁} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {D : Causality N} {φ : M → N} {Y : J → Type v₁}
  [∀ j, TopologicalSpace (Y j)] [∀ j, SingularGXStructure (Flat.isom 2) (Minkowski 2) (Y j)] {DY : ∀ j, Causality (Y j)} {e' : ∀ j, Y j → N}

/-- `M` is Cauchy-maximal if each piece is, among connected spacetimes. -/
theorem cauchyMax_of_pieces (h : Pieces C CX e) (hmax : ∀ (j : J) (Y : Type z) [TopologicalSpace Y] [SingularGXStructure (Flat.isom 2) (Minkowski 2) Y]
    (B : Causality Y) (ψ : X j → Y), IsMassSpacetime (Ici 0) B → IsMassCauchyEmbedding (CX j) B ψ → Surjective ψ) : IsCauchyMax.{u, z} C :=
  fun F _ _ B ψ hF hψ n ↦ by
    obtain ⟨c, k, hR, hψk, hk⟩ := exists_pieces_of_cauchy h hF hψ
    obtain ⟨j, y, hy⟩ := hR.cover n
    obtain ⟨x, hx⟩ := hmax j _ _ _ (hR.space j) (hk j) y
    exact ⟨e j x, (hψk j x).trans ((congrArg Subtype.val hx).trans hy)⟩

/-- Uniqueness, from a morphism over each piece. -/
theorem exists_iso_of_pieces_cauchy (h : Pieces C CX e) (hQ : Pieces D DY e') {f : ∀ j, X j → Y j} (hφ : ∀ j x, φ (e j x) = e' j (f j x))
    (hU : ∀ (j : J) (Z : Type z) [TopologicalSpace Z] [SingularGXStructure (Flat.isom 2) (Minkowski 2) Z] (B : Causality Z) (ψ : X j → Z),
      IsMassSpacetime (Ici 0) B → IsMassCauchyEmbedding (CX j) B ψ → ∃ g : Z → Y j, IsMassCauchyEmbedding B (DY j) g ∧ ∀ x, g (ψ x) = f j x)
    {N' : Type z} [TopologicalSpace N'] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N'] {D' : Causality N'} {φ' : M → N'}
    (hN' : IsMassManifold D') (hφ' : IsMassCauchyEmbedding C D' φ') (hmax : IsCauchyMax.{z, v₁} D') :
    ∃! a : N' ≃ₜ N, IsAEMorphism (Flat.isom 2) (Minkowski 2) a ∧ IsAEMorphism (Flat.isom 2) (Minkowski 2) a.symm ∧ a ∘ φ' = φ := by
  obtain ⟨c, k, hR, hφk, hk⟩ := exists_pieces_of_cauchy h hN' hφ'
  choose g hgC hg using fun j ↦ hU j _ _ _ (hR.space j) (hk j)
  obtain ⟨a, ha, -, hag⟩ := hR.exists_glue hQ.manifold.covered (fun j ↦ e' j ∘ g j)
    (fun j ↦ haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 (hR.space j).covered); (hQ.mor j).comp (hgC j).3)
    (fun j ↦ (hQ.inj j).comp (hgC j).4) fun i j x y hxy ↦ hQ.disj i j _ _ hxy
  have haC : IsMassCauchyEmbedding D' D a := (hR.isCauchy_iff hQ (f := g) hag).2 hgC
  obtain ⟨b, hb, hb'⟩ := exists_homeomorph hN' hQ.manifold ha ⟨haC.4, hmax _ D a hQ.manifold haC⟩
  subst hb
  have hbφ : b ∘ φ' = φ := funext fun m ↦ by
    obtain ⟨j, x, rfl⟩ := h.cover m
    rw [hφ, comp_apply, hφk]
    exact (hag j (k j x)).trans (congrArg (e' j) (hg j x))
  refine ⟨b, ⟨ha, hb', hbφ⟩, fun b' hb₁ ↦ Homeomorph.ext fun n ↦ ?_⟩
  obtain ⟨c', hc', hmem⟩ := exists_matching_of_cauchy h hN' hφ'
  haveI := fun j ↦ (h.space j).connected.toNonempty
  exact congrFun (eq_of_comp_eq hN' hQ.manifold (isOpenEmbedding_of_injective h.manifold.covered hN'.covered hφ'.3 hφ'.4).isOpen_range hc'.2 hmem hb₁.1 b'.injective
    ha b.injective (hb₁.2.2.trans hbφ.symm)) n

/-- `M` is BTZ-maximal if each piece is, among connected spacetimes. -/
theorem btzMax_of_pieces (h : Pieces C CX e) (hmax : ∀ (j : J) (Y : Type z) [TopologicalSpace Y] [SingularGXStructure (Flat.isom 2) (Minkowski 2) Y]
    (B : Causality Y) (ψ : X j → Y), IsMassSpacetime (Ici 0) B → IsMassBTZEmbedding (CX j) B ψ → Surjective ψ) : IsBTZMax.{u, z} C :=
  fun F _ _ B ψ hF hψ n ↦ by
    obtain ⟨c, k, hR, hψk, hk⟩ := exists_pieces_of_btz h hF hψ
    obtain ⟨j, y, hy⟩ := hR.cover n
    obtain ⟨x, hx⟩ := hmax j _ _ _ (hR.space j) (hk j) y
    exact ⟨e j x, (hψk j x).trans ((congrArg Subtype.val hx).trans hy)⟩

/-- Uniqueness, from a morphism over each piece. -/
theorem exists_iso_of_pieces_btz (h : Pieces C CX e) (hQ : Pieces D DY e') {f : ∀ j, X j → Y j} (hφ : ∀ j x, φ (e j x) = e' j (f j x))
    (hU : ∀ (j : J) (Z : Type z) [TopologicalSpace Z] [SingularGXStructure (Flat.isom 2) (Minkowski 2) Z] (B : Causality Z) (ψ : X j → Z),
      IsMassSpacetime (Ici 0) B → IsMassBTZEmbedding (CX j) B ψ → ∃ g : Z → Y j, IsMassBTZEmbedding B (DY j) g ∧ ∀ x, g (ψ x) = f j x)
    {N' : Type z} [TopologicalSpace N'] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N'] {D' : Causality N'} {φ' : M → N'}
    (hN' : IsMassManifold D') (hφ' : IsMassBTZEmbedding C D' φ') (hmax : IsBTZMax.{z, v₁} D') :
    ∃! a : N' ≃ₜ N, IsAEMorphism (Flat.isom 2) (Minkowski 2) a ∧ IsAEMorphism (Flat.isom 2) (Minkowski 2) a.symm ∧ a ∘ φ' = φ := by
  obtain ⟨c, k, hR, hφk, hk⟩ := exists_pieces_of_btz h hN' hφ'
  choose g hgC hg using fun j ↦ hU j _ _ _ (hR.space j) (hk j)
  obtain ⟨a, ha, -, hag⟩ := hR.exists_glue hQ.manifold.covered (fun j ↦ e' j ∘ g j)
    (fun j ↦ haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 (hR.space j).covered); (hQ.mor j).comp (hgC j).3)
    (fun j ↦ (hQ.inj j).comp (hgC j).4) fun i j x y hxy ↦ hQ.disj i j _ _ hxy
  have haC : IsMassBTZEmbedding D' D a := (hR.isBTZ_iff hQ (f := g) hag).2 hgC
  obtain ⟨b, hb, hb'⟩ := exists_homeomorph hN' hQ.manifold ha ⟨haC.4, hmax _ D a hQ.manifold haC⟩
  subst hb
  have hbφ : b ∘ φ' = φ := funext fun m ↦ by
    obtain ⟨j, x, rfl⟩ := h.cover m
    rw [hφ, comp_apply, hφk]
    exact (hag j (k j x)).trans (congrArg (e' j) (hg j x))
  refine ⟨b, ⟨ha, hb', hbφ⟩, fun b' hb₁ ↦ Homeomorph.ext fun n ↦ ?_⟩
  obtain ⟨c', hc', hmem⟩ := exists_matching_of_btz h hN' hφ'
  haveI := fun j ↦ (h.space j).connected.toNonempty
  exact congrFun (eq_of_comp_eq hN' hQ.manifold (isOpenEmbedding_of_injective h.manifold.covered hN'.covered hφ'.3 hφ'.4).isOpen_range hc'.2 hmem hb₁.1 b'.injective
    ha b.injective (hb₁.2.2.trans hbφ.symm)) n

end FromPieces

/-! ### The maximal extensions -/

section Existence

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M}

section Connected

variable {K : Type u} [TopologicalSpace K] [SingularGXStructure (Flat.isom 2) (Minkowski 2) K] {B : Causality K} {Y : Type v} [TopologicalSpace Y]
  [SingularGXStructure (Flat.isom 2) (Minkowski 2) Y] {B' : Causality Y}

theorem surjective_of_isUniversal (hK : IsMassSpacetime (Ici 0) B) {E : CauchyExtension.{u, u} B} (hE : E.IsUniversal.{u, u, u})
    (hY : IsMassSpacetime (Ici 0) B') {ψ : E.carrier → Y} (hψ : IsMassCauchyEmbedding E.causality B' ψ) : Surjective ψ := by
  haveI := hY.t2; haveI := hY.connected
  exact (CauchyExtension.isMaximal_iff_forall_surjective.{u, u, v} hK).1 ((hE.univ hK).isMaximal hK)
    { carrier := Y, covered := hY.covered, causality := B', causality_eq := hY.causality_eq, emb := ψ, isCauchy := hψ }

theorem exists_hom_of_isUniversal (hK : IsMassSpacetime (Ici 0) B) {E : CauchyExtension.{u, u} B} (hE : E.IsUniversal.{u, u, u})
    (hY : IsMassSpacetime (Ici 0) B') {φ : K → Y} (hφ : IsMassCauchyEmbedding B B' φ) :
    ∃ f : Y → E.carrier, IsMassCauchyEmbedding B' E.causality f ∧ ∀ x, f (φ x) = E.emb x := by
  haveI := hY.t2; haveI := hY.connected
  obtain ⟨f, hf, -⟩ := (hE.univ hK) { carrier := Y, covered := hY.covered, causality := B', causality_eq := hY.causality_eq, emb := φ, isCauchy := hφ }
  exact ⟨f, hf.isMassCauchyEmbedding hK, fun x ↦ congrFun hf.2 x⟩

theorem exists_btz_of_connected (hK : IsMassSpacetime (Ici 0) B) (hG : B.GloballyHyperbolic) :
    ∃ E : BTZExtension.{u, u} B, IsMassSpacetime (Ici 0) E.causality ∧
      (∀ (Y : Type z) [TopologicalSpace Y] [SingularGXStructure (Flat.isom 2) (Minkowski 2) Y] (B' : Causality Y) (ψ : E.carrier → Y),
        IsMassSpacetime (Ici 0) B' → IsMassBTZEmbedding E.causality B' ψ → Surjective ψ) ∧
      ∀ (Y : Type v) [TopologicalSpace Y] [SingularGXStructure (Flat.isom 2) (Minkowski 2) Y] (B' : Causality Y) (φ : K → Y),
        IsMassSpacetime (Ici 0) B' → IsMassBTZEmbedding B B' φ →
          ∃ f : Y → E.carrier, IsMassBTZEmbedding B' E.causality f ∧ ∀ x, f (φ x) = E.emb x := by
  obtain ⟨E, h1, h2, h3, -⟩ := exists_maximal_btzExtension.{u, v, u, z, u} hK hG
  refine ⟨E, h1, fun Y _ _ B' ψ hY hψ ↦ ?_, fun Y _ _ B' φ hY hφ ↦ ?_⟩ <;> haveI := hY.t2 <;> haveI := hY.secondCountable
  · exact h2 { carrier := Y, covered := hY.covered, causality := B', causality_eq := hY.causality_eq, emb := ψ, isBTZ := hψ } hY.covered
  · obtain ⟨f, hf, hf', -⟩ := h3 { carrier := Y, covered := hY.covered, causality := B', causality_eq := hY.causality_eq, emb := φ, isBTZ := hφ }
    exact ⟨f, hf', fun x ↦ congrFun hf.2 x⟩

end Connected

/-- The sum of embeddings of the pieces of `M`. -/
theorem exists_sum_map {J : Type u} [Countable J] {X : J → Type v} [∀ j, TopologicalSpace (X j)] [∀ j, SingularGXStructure (Flat.isom 2) (Minkowski 2) (X j)]
    {CX : ∀ j, Causality (X j)} {e : ∀ j, X j → M} (h : Pieces C CX e) {Y : J → Type u} [∀ j, TopologicalSpace (Y j)]
    [∀ j, SingularGXStructure (Flat.isom 2) (Minkowski 2) (Y j)] {DY : ∀ j, Causality (Y j)} (hY : ∀ j, IsMassSpacetime (Ici 0) (DY j))
    {f : ∀ j, X j → Y j} (hf : ∀ j, IsAEMorphism (Flat.isom 2) (Minkowski 2) (f j) ∧ Injective (f j)) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) N) (D : Causality N) (e' : ∀ j, Y j → N) (φ : M → N),
      Pieces D DY e' ∧ ∀ j x, φ (e j x) = e' j (f j x) := by
  obtain ⟨g, D, hQ⟩ := exists_sum hY
  obtain ⟨φ, -, -, hφ⟩ := h.exists_glue hQ.manifold.covered (fun j ↦ Sigma.mk j ∘ f j)
    (fun j ↦ haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 (h.space j).covered); (hQ.mor j).comp (hf j).1)
    (fun j ↦ (hQ.inj j).comp (hf j).2) fun i j x y hxy ↦ hQ.disj i j _ _ hxy
  exact ⟨_, _, g, D, _, φ, hQ, hφ⟩

/-- **The maximal Cauchy extension, `M` not asked connected.** -/
theorem exists_cauchyMax (h : IsMassManifold C) (hG : C.GloballyHyperbolic) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) N) (D : Causality N) (φ : M → N),
      IsMassManifold D ∧ IsMassCauchyEmbedding C D φ ∧ IsCauchyMax.{u, z} D ∧
        ∀ (N' : Type v) [TopologicalSpace N'] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N'] (D' : Causality N') (φ' : M → N'),
          IsMassManifold D' → IsMassCauchyEmbedding C D' φ' → IsCauchyMax.{v, u} D' →
            ∃! a : N' ≃ₜ N, IsAEMorphism (Flat.isom 2) (Minkowski 2) a ∧ IsAEMorphism (Flat.isom 2) (Minkowski 2) a.symm ∧ a ∘ φ' = φ := by
  have hP := pieces_components h
  have hGc := hP.globallyHyperbolic_iff.1 hG
  haveI := countable_components h
  choose E hE using fun c ↦ CauchyExtension.exists_isUniversal.{u, u} (hP.space c) (hGc c)
  obtain ⟨N, _, _, D, e', φ, hQ, hφ⟩ := exists_sum_map hP (fun c ↦ (E c).isMassSpacetime (hP.space c)) fun c ↦ ⟨(E c).isCauchy.3, (E c).isCauchy.4⟩
  exact ⟨N, _, _, D, φ, hQ.manifold, (hP.isCauchy_iff hQ hφ).2 fun c ↦ (E c).isCauchy,
    cauchyMax_of_pieces hQ fun j Y _ _ B ψ hY hψ ↦ surjective_of_isUniversal (hP.space j) (hE j) hY hψ,
    fun N' _ _ D' φ' hN' hφ' hmax ↦ exists_iso_of_pieces_cauchy hP hQ hφ
      (fun j Z _ _ B ψ hY hψ ↦ exists_hom_of_isUniversal (hP.space j) (hE j) hY hψ) hN' hφ' hmax⟩

/-- **The maximal BTZ-extension, `M` not asked connected.** -/
theorem exists_btzMax (h : IsMassManifold C) (hG : C.GloballyHyperbolic) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) N) (D : Causality N) (φ : M → N),
      IsMassManifold D ∧ IsMassBTZEmbedding C D φ ∧ IsBTZMax.{u, z} D ∧
        ∀ (N' : Type v) [TopologicalSpace N'] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N'] (D' : Causality N') (φ' : M → N'),
          IsMassManifold D' → IsMassBTZEmbedding C D' φ' → IsBTZMax.{v, u} D' →
            ∃! a : N' ≃ₜ N, IsAEMorphism (Flat.isom 2) (Minkowski 2) a ∧ IsAEMorphism (Flat.isom 2) (Minkowski 2) a.symm ∧ a ∘ φ' = φ := by
  have hP := pieces_components h
  have hGc := hP.globallyHyperbolic_iff.1 hG
  haveI := countable_components h
  choose E hEs hE hU using fun c ↦ exists_btz_of_connected.{u, v, z} (hP.space c) (hGc c)
  obtain ⟨N, _, _, D, e', φ, hQ, hφ⟩ := exists_sum_map hP hEs fun c ↦ ⟨(E c).isBTZ.3, (E c).isBTZ.4⟩
  exact ⟨N, _, _, D, φ, hQ.manifold, (hP.isBTZ_iff hQ hφ).2 fun c ↦ (E c).isBTZ,
    btzMax_of_pieces hQ fun j Y _ _ B ψ hY hψ ↦ hE j Y B ψ hY hψ,
    fun N' _ _ D' φ' hN' hφ' hmax ↦ exists_iso_of_pieces_btz hP hQ hφ (fun j Z _ _ B ψ hY hψ ↦ hU j Z B ψ hY hψ) hN' hφ' hmax⟩

end Existence

/-! ### Cauchy, BTZ, Cauchy -/

section Tower

variable {M₁ : Type v₁} [TopologicalSpace M₁] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₁] {C₁ : Causality M₁}
  {M₂ : Type v₂} [TopologicalSpace M₂] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₂] {C₂ : Causality M₂}
  {M₃ : Type v₃} [TopologicalSpace M₃] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₃] {C₃ : Causality M₃}

/-- **`BTZ_HAL_1.tex:1455`, no spacetime asked connected**: `M₁` Cauchy-maximal (the maximal Cauchy extension of some `M₀`), `M₂` a BTZ-extension of
`M₁`, BTZ-maximal, `M₃` a Cauchy extension of `M₂`. Then `M₃` is BTZ-maximal; it is Cauchy-maximal by its definition. -/
theorem cauchy_btz_cauchy_manifold (h₁ : IsMassManifold C₁) (h₂ : IsMassManifold C₂) (h₃ : IsMassManifold C₃) (m₁ : IsCauchyMax.{v₁, w} C₁)
    {φ₂ : M₁ → M₂} (e₂ : IsMassBTZEmbedding C₁ C₂ φ₂) (m₂ : IsBTZMax.{v₂, w} C₂) {φ₃ : M₂ → M₃} (e₃ : IsMassCauchyEmbedding C₂ C₃ φ₃) :
    IsBTZMax.{v₃, w} C₃ := fun N _ _ D φ hN hφ ↦ by
  haveI := h₁.t2; haveI := h₁.secondCountable; haveI := hN.t2; haveI := hN.secondCountable
  haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 h₁.covered)
  haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 h₂.covered)
  set a₂ := φ ∘ φ₃ with ha₂
  set a₁ := a₂ ∘ φ₂ with ha₁
  have r₂ : IsAEMorphism (Flat.isom 2) (Minkowski 2) a₂ := hφ.3.comp e₃.3
  have r₁ : IsAEMorphism (Flat.isom 2) (Minkowski 2) a₁ := r₂.comp e₂.3
  have i₂ : Injective a₂ := hφ.4.comp e₃.4
  have i₁ : Injective a₁ := i₂.comp e₂.4
  let V₁ : Opens N := ⟨range a₁, (isOpenEmbedding_of_injective h₁.covered hN.covered r₁ i₁).isOpen_range⟩
  let V₂ : Opens N := ⟨range a₂, (isOpenEmbedding_of_injective h₂.covered hN.covered r₂ i₂).isOpen_range⟩
  let V₃ : Opens N := ⟨range φ, (isOpenEmbedding_of_injective h₃.covered hN.covered hφ.3 hφ.4).isOpen_range⟩
  obtain ⟨S₁, hS₁⟩ := SingularRowsGeroch.geroch_sing_i_imp_iii C₁.absolutelyMinimal h₁.isoChartsCover e₂.1
  obtain ⟨S₂, hS₂, hS₂'⟩ := e₃.5
  have hP : D.noPast = SFALocal.sing N 0 := ext fun x ↦ SingularRowsGeroch.Iminus_eq_empty_iff D.absolutelyMinimal hN.isoChartsCover x
  have c₁ : D.IsCauchySurfaceOn V₁ (a₁ '' S₁) := (IsEMorphismOn.isCauchySurfaceOn_image_iff
    (isEMorphism_of_injective h₁.covered hN.covered h₁.causality_eq hN.causality_eq r₁ i₁) i₁.injOn le_rfl (by rw [Opens.coe_top, image_univ]; rfl)
    (subset_univ S₁)).1 hS₁
  have c₂ : D.IsCauchySurfaceOn V₂ (a₂ '' S₂) := (IsEMorphismOn.isCauchySurfaceOn_image_iff
    (isEMorphism_of_injective h₂.covered hN.covered h₂.causality_eq hN.causality_eq r₂ i₂) i₂.injOn le_rfl (by rw [Opens.coe_top, image_univ]; rfl)
    (subset_univ S₂)).1 hS₂
  have c₃ : D.IsCauchySurfaceOn V₃ (a₂ '' S₂) := by
    rw [ha₂, image_comp]
    exact (IsEMorphismOn.isCauchySurfaceOn_image_iff (isEMorphism_of_injective h₃.covered hN.covered h₃.causality_eq hN.causality_eq hφ.3 hφ.4)
      hφ.4.injOn le_rfl (by rw [Opens.coe_top, image_univ]; rfl) (subset_univ _)).1 hS₂'
  have hT : D.BTZTower V₁ V₂ V₃ (a₁ '' S₁) (a₂ '' S₂) :=
    { le₁₂ := range_comp_subset_range _ _
      le₂₃ := range_comp_subset_range _ _
      miss₁ := by
        rintro _ ⟨x, rfl⟩ hx
        rw [hP]
        refine (mem_sing_iff_of_injective h₂.covered hN.covered r₂ i₂ x 0).1 (e₂.5 ?_)
        rintro ⟨y, rfl⟩
        exact hx ⟨y, rfl⟩
      miss₃ := fun x hx ↦ hP ▸ hφ.5 hx
      sub₁ := image_subset_range _ _
      cauchy₁ := c₁
      sub₂ := image_subset_range _ _
      cauchy₂ := c₂
      cauchy₃ := c₃ }
  have htop : V₃ = ⊤ := by
    refine hT.eq_top_of_maximal hN.arcs (SFALocal.pushUp D.absolutelyMinimal hN.isoChartsCover) (fun x ↦ ?_) hφ.2 (fun Ω h4 _ hG hS _ ↦ ?_)
      fun W h4 hG hmiss _ ↦ ?_
    · obtain ⟨y, hy, -⟩ := SFALocal.mem_Zplus hN.isoChartsCover x univ univ_mem
      exact ⟨y, hy⟩
    · have hm : ∀ x, a₁ x ∈ Ω := fun x ↦ h4 ⟨x, rfl⟩
      have hs := m₁ Ω (GluedCausality.onOpen D Ω) (fun x ↦ ⟨a₁ x, hm x⟩) (hN.onOpen Ω)
        ⟨e₂.1, Causality.globallyHyperbolic_toSubtype hG, isAEMorphism_codRestrict h₁.covered hN.covered r₁ i₁ Ω hm,
          fun _ _ h ↦ i₁ (congrArg Subtype.val h), S₁, hS₁, by
            have h5 := hS.toSubtype
            rwa [show (Subtype.val ⁻¹' (a₁ '' S₁) : Set Ω) = (fun x ↦ (⟨a₁ x, hm x⟩ : Ω)) '' S₁ from by
              ext y
              exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩⟩] at h5⟩
      refine le_antisymm (fun y hy ↦ ?_) h4
      obtain ⟨x, hx⟩ := hs ⟨y, hy⟩
      exact ⟨x, congrArg Subtype.val hx⟩
    · have hm : ∀ x, a₂ x ∈ W := fun x ↦ h4 ⟨x, rfl⟩
      have hs := m₂ W (GluedCausality.onOpen D W) (fun x ↦ ⟨a₂ x, hm x⟩) (hN.onOpen W)
        ⟨e₂.2, Causality.globallyHyperbolic_toSubtype hG, isAEMorphism_codRestrict h₂.covered hN.covered r₂ i₂ W hm,
          fun _ _ h ↦ i₂ (congrArg Subtype.val h), fun y hy ↦
            (mem_sing_iff_of_injective (hN.onOpen W).covered hN.covered (isAEMorphism_opensSingular_val W) Subtype.val_injective y 0).2
              (hP ▸ hmiss y y.2 fun ⟨x, hx⟩ ↦ hy ⟨x, Subtype.ext hx⟩)⟩
      refine le_antisymm (fun y hy ↦ ?_) h4
      obtain ⟨x, hx⟩ := hs ⟨y, hy⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  exact fun y ↦ (htop ▸ trivial : y ∈ V₃)

/-- **`BTZ_HAL_1.tex:1455` with existence, no spacetime asked connected**: `M₀` globally hyperbolic has a maximal Cauchy extension `M₁`, which has a
maximal BTZ-extension `M₂`, which has a maximal Cauchy extension `M₃`; and `M₃` is Cauchy-maximal and BTZ-maximal. -/
theorem exists_cauchy_btz_cauchy_manifold {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀]
    {C₀ : Causality M₀} (h₀ : IsMassManifold C₀) (hG : C₀.GloballyHyperbolic) :
    ∃ (M₁ : Type u) (_ : TopologicalSpace M₁) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) M₁) (C₁ : Causality M₁) (φ₁ : M₀ → M₁)
      (M₂ : Type u) (_ : TopologicalSpace M₂) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) M₂) (C₂ : Causality M₂) (φ₂ : M₁ → M₂)
      (M₃ : Type u) (_ : TopologicalSpace M₃) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) M₃) (C₃ : Causality M₃) (φ₃ : M₂ → M₃),
      (IsMassManifold C₁ ∧ IsMassCauchyEmbedding C₀ C₁ φ₁ ∧ IsCauchyMax.{u, w} C₁) ∧
        (IsMassManifold C₂ ∧ IsMassBTZEmbedding C₁ C₂ φ₂ ∧ IsBTZMax.{u, w} C₂) ∧
          (IsMassManifold C₃ ∧ IsMassCauchyEmbedding C₂ C₃ φ₃) ∧ IsCauchyMax.{u, w} C₃ ∧ IsBTZMax.{u, w} C₃ := by
  obtain ⟨M₁, t₁, g₁, C₁, φ₁, h₁, e₁, m₁, -⟩ := exists_cauchyMax.{u, u, w} h₀ hG
  obtain ⟨M₂, t₂, g₂, C₂, φ₂, h₂, e₂, m₂, -⟩ := exists_btzMax.{u, u, w} h₁ e₁.2
  obtain ⟨M₃, t₃, g₃, C₃, φ₃, h₃, e₃, m₃, -⟩ := exists_cauchyMax.{u, u, w} h₂ e₂.2
  exact ⟨M₁, t₁, g₁, C₁, φ₁, M₂, t₂, g₂, C₂, φ₂, M₃, t₃, g₃, C₃, φ₃, ⟨h₁, e₁, m₁⟩, ⟨h₂, e₂, m₂⟩, ⟨h₃, e₃⟩, m₃,
    cauchy_btz_cauchy_manifold h₁ h₂ h₃ m₁ e₂ m₂ e₃⟩

end Tower

end SingularComponents

end Causal
