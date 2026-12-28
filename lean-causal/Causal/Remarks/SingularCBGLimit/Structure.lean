import Causal.Remarks.SingularCBGLimit.Space
import Causal.CauchyEmbeddingOrder
import Causal.UnionGloballyHyperbolic
import Causal.ErsMughd

/-!
# The limit of a directed system of Cauchy extensions: structure, causality, Cauchy surface

Programme target `T-loc-singular-cbg-limit` (layer 3). No label of ETT is certified; cited: the proof of `theo:CBG` — `ETT.tex:2335–2341`, `rem:CBG_manquant` (i) — `ETT.tex:2346`.

> It admits an inductive limit $\overline{M_0}$ in the category of Hausdorff spaces endowed with a $\mass{\geq0}$-structure (`ETT.tex:2337–2338`)

* `str`, `covered`: the `E_{≥0}`-structure; the change of charts between two members is read in a third (`isAEChart_change`). `isAEMorphism_desc`, **`existsUnique_desc_isAEMorphism`**: the universal property for a.e. morphisms.
* `exists_le`: a causal relation of the limit is one in some member, a chain being finite and the family directed. **`diamond_ι`**: the diamonds of a member are those of the limit, a member being causally convex in a larger one.
* **`globallyHyperbolic`**, **`isCauchySurface`**: so the limit is globally hyperbolic, and the Cauchy surfaces of `M₀` are Cauchy surfaces of it.
* **`secondCountable`**: from the Cauchy surface of `M₀`, which is second countable (`CauchyExtension.secondCountable`: the regular part is a connected flat manifold, and each singular line meets the surface in one point, so there are countably many).
* `limitExt`: the limit as a Cauchy extension of `M₀`.

## SCOPE (disclosed)

* Nothing here uses `theo:CBG`, nor `prop:ppcm_Cauchy`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral

namespace SingularCBG

universe u v w y

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀}

namespace DirectedSystem

variable {J : Type w} {𝒟 : DirectedSystem.{u, v, w} C₀ J} {i j k : J}

/-! ### The structure -/

theorem nonempty_D (j : J) : Nonempty (𝒟.D j).carrier := by
  haveI := 𝒟.base.connected
  exact ⟨(𝒟.D j).emb (Classical.arbitrary M₀)⟩

variable (𝒟) in
/-- The chart of the limit given by a member: the inverse of `ι j`. -/
noncomputable def pieceChart (j : J) : OpenPartialHomeomorph 𝒟.Limit (𝒟.D j).carrier :=
  haveI := nonempty_D (𝒟 := 𝒟) j
  ((isOpenEmbedding_ι j).toOpenPartialHomeomorph (𝒟.ι j)).symm

theorem pieceChart_source (j : J) : (𝒟.pieceChart j).source = range (𝒟.ι j) := by simp [pieceChart]

theorem pieceChart_target (j : J) : (𝒟.pieceChart j).target = univ := by simp [pieceChart]

theorem pieceChart_symm (j : J) (x : (𝒟.D j).carrier) : (𝒟.pieceChart j).symm x = 𝒟.ι j x := by simp [pieceChart]

theorem pieceChart_ι (j : J) (x : (𝒟.D j).carrier) : 𝒟.pieceChart j (𝒟.ι j x) = x := by
  rw [← pieceChart_symm]; exact (𝒟.pieceChart j).right_inv (by rw [pieceChart_target]; trivial)

theorem isAEChart_change (i j : J) : IsAEChart (Flat.isom 2) (Minkowski 2) ((𝒟.pieceChart i).symm.trans (𝒟.pieceChart j)) := by
  obtain ⟨k, f, g, hf, hg⟩ := 𝒟.directed i j
  haveI := nonempty_D (𝒟 := 𝒟) i; haveI := nonempty_D (𝒟 := 𝒟) j
  have hF : IsAEChart (Flat.isom 2) (Minkowski 2) (hf.isOpenEmbedding.toOpenPartialHomeomorph f) :=
    isAEChart_of_isAEMorphism_of_isLocalHomeomorph hf.1.1 hf.isOpenEmbedding.isLocalHomeomorph rfl
  have hG : IsAEChart (Flat.isom 2) (Minkowski 2) (hg.isOpenEmbedding.toOpenPartialHomeomorph g) :=
    isAEChart_of_isAEMorphism_of_isLocalHomeomorph hg.1.1 hg.isOpenEmbedding.isLocalHomeomorph rfl
  have key : ∀ x ∈ ((𝒟.pieceChart i).symm.trans (𝒟.pieceChart j)).source, ∃ y, g y = f x ∧ ((𝒟.pieceChart i).symm.trans (𝒟.pieceChart j)) x = y := by
    intro x hx
    rw [OpenPartialHomeomorph.trans_source, pieceChart_source] at hx
    obtain ⟨y, hy⟩ : (𝒟.pieceChart i).symm x ∈ range (𝒟.ι j) := hx.2
    rw [pieceChart_symm] at hy
    refine ⟨y, (ι_eq_iff.1 hy).eq hg hf, ?_⟩
    change 𝒟.pieceChart j ((𝒟.pieceChart i).symm x) = y
    rw [pieceChart_symm, ← hy, pieceChart_ι]
  refine isAEChart_of_locally fun x hx ↦ ⟨_, hF.trans hG.symm, ?_, ?_⟩
  · obtain ⟨y, hy, -⟩ := key x hx
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨by simp, by simpa using ⟨y, hy⟩⟩
  · filter_upwards [((𝒟.pieceChart i).symm.trans (𝒟.pieceChart j)).open_source.mem_nhds hx] with z hz
    obtain ⟨y, hy, hy'⟩ := key z hz
    rw [hy']
    change y = (hg.isOpenEmbedding.toOpenPartialHomeomorph g).symm (f z)
    rw [← hy]
    exact (hg.isOpenEmbedding.toOpenPartialHomeomorph_left_inv g).symm

variable (𝒟) in
theorem exists_str : ∃ t : MassStr 𝒟.Limit, letI := t.1; ∀ j, IsAEChart (Flat.isom 2) (Minkowski 2) (𝒟.pieceChart j) :=
  exists_massStr_of_charts (fun j ↦ massCovered_Ici.1 (𝒟.D j).covered) 𝒟.pieceChart (fun z ↦ by
    obtain ⟨j, x, rfl⟩ := exists_ι z
    exact ⟨j, by rw [pieceChart_source]; exact mem_range_self x⟩) isAEChart_change

/-- **The limit carries an `E_{≥0}`-structure**, for which the maps `ι j` are a.e. morphisms. -/
noncomputable instance str : SingularGXStructure (Flat.isom 2) (Minkowski 2) 𝒟.Limit := 𝒟.exists_str.choose.1

theorem covered : MassCovered 𝒟.Limit (Ici 0) := massCovered_Ici.2 𝒟.exists_str.choose.2

theorem isAEChart_pieceChart (j : J) : IsAEChart (Flat.isom 2) (Minkowski 2) (𝒟.pieceChart j) := 𝒟.exists_str.choose_spec j

theorem isMorOn_ι (j : J) : IsMorOn (Flat.isom 2) (Minkowski 2) (⊤ : Opens (𝒟.D j).carrier) (𝒟.ι j) := fun x _ ↦
  ⟨(𝒟.pieceChart j).symm, (isAEChart_pieceChart j).symm, by change x ∈ (𝒟.pieceChart j).target; rw [pieceChart_target]; trivial,
    Eventually.of_forall fun y ↦ (pieceChart_symm j y).symm⟩

theorem isAEMorphism_ι (j : J) : IsAEMorphism (Flat.isom 2) (Minkowski 2) (𝒟.ι j) := (isMorOn_top_iff.1 (isMorOn_ι j)).1

/-- **The universal property, for a.e. morphisms**: the map out of the limit is an a.e. morphism when it is on each member. -/
theorem isAEMorphism_desc {Y : Type y} [TopologicalSpace Y] [SingularGXStructure (Flat.isom 2) (Minkowski 2) Y] {Φ : 𝒟.Limit → Y} (hΦ : Continuous Φ)
    (h : ∀ j, IsAEMorphism (Flat.isom 2) (Minkowski 2) (Φ ∘ 𝒟.ι j)) : IsAEMorphism (Flat.isom 2) (Minkowski 2) Φ := by
  haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 (covered (𝒟 := 𝒟)))
  have hY := isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2) Y
  have hL := isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2) 𝒟.Limit
  choose P hP hr using fun j ↦ ((isAEMorphismOf_iff hY.1).1 (h j)).2
  have hloc := isPortly_iUnion_of_local (U := fun j ↦ range (𝒟.ι j)) (V := fun j ↦ 𝒟.ι j '' P j) (fun j ↦ (isOpenEmbedding_ι j).isOpen_range)
    (fun j ↦ image_subset_range _ _) fun j ↦ by
      haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 (𝒟.D j).covered)
      have h1 := (hP j).image_of_isOpenMap (f := rangeFactorization (𝒟.ι j)) ((continuous_ι j).subtype_mk _)
        ((isOpenEmbedding_ι j).toHomeomorph.isOpenMap) rangeFactorization_surjective
      convert h1 using 1
      ext ⟨_, x, rfl⟩
      constructor
      · rintro ⟨y, hy, hxy⟩; exact ⟨y, hy, Subtype.ext hxy⟩
      · rintro ⟨y, hy, hxy⟩; exact ⟨y, hy, congrArg Subtype.val hxy⟩
  have huniv : (⋃ j, range (𝒟.ι j)) = univ := eq_univ_of_forall fun z ↦ by
    obtain ⟨j, x, rfl⟩ := exists_ι z; exact mem_iUnion.2 ⟨j, x, rfl⟩
  have hloc' := (isPortly_subtype_iff (isOpen_iUnion fun j ↦ (isOpenEmbedding_ι j).isOpen_range) (iUnion_mono fun j ↦ image_subset_range _ _)).1 hloc
  rw [huniv] at hloc'
  refine (isAEMorphismOf_iff hY.1).2 ⟨hΦ, ⋃ j, 𝒟.ι j '' P j, ⟨hloc'.1, fun z ↦ hloc'.2.1 trivial, fun W hW hWc ↦ hloc'.2.2 W hW (subset_univ _) hWc⟩, ?_⟩
  have hpt : ∀ z ∈ ⋃ j, 𝒟.ι j '' P j, ∃ e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) 𝒟.Limit, ∃ e' ∈ aeAtlas (Flat.isom 2) (Minkowski 2) Y, z ∈ e.source ∧ Φ z ∈ e'.source ∧
      ∃ g : Flat.isom 2, ∀ᶠ y in 𝓝 z, e' (Φ y) = g • e y := by
    intro z hz
    obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨e, he, hxe⟩ := mem_support.1 ((hr j).subset_support hx)
    obtain ⟨e', he', hxe'⟩ := mem_support.1 ((hr j).mapsTo hx)
    obtain ⟨g, hg⟩ := (hr j).exists_smul_eq x hx e he e' he' hxe hxe'
    refine ⟨_, (isAEChart_pieceChart j).trans_chart_mem_aeAtlas he, e', he', ?_, hxe', g, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source, pieceChart_source]
      exact ⟨mem_range_self x, by rw [mem_preimage, pieceChart_ι]; exact hxe⟩
    · rw [← (isOpenEmbedding_ι j).map_nhds_eq x, eventually_map]
      filter_upwards [hg] with y hy
      change e' (Φ (𝒟.ι j y)) = g • e (𝒟.pieceChart j (𝒟.ι j y))
      rw [pieceChart_ι]; exact hy
  exact .of_exists hL.1.1 hY.1.1 hloc'.1 (fun z hz ↦ by obtain ⟨e, he, -, -, h1, -⟩ := hpt z hz; exact mem_support.2 ⟨e, he, h1⟩)
    (fun z hz ↦ by obtain ⟨-, -, e', he', -, h1, -⟩ := hpt z hz; exact mem_support.2 ⟨e', he', h1⟩) hΦ.continuousOn hpt

/-- **The limit in the category of the text**: morphisms from the members to a space with an `E_{≥0}`-structure, compatible with the arrows, come from exactly one morphism of the limit. -/
theorem existsUnique_desc_isAEMorphism {Y : Type y} [TopologicalSpace Y] [SingularGXStructure (Flat.isom 2) (Minkowski 2) Y] (φ : ∀ j, (𝒟.D j).carrier → Y)
    (hφ : ∀ j, IsAEMorphism (Flat.isom 2) (Minkowski 2) (φ j)) (hc : ∀ i j f, (𝒟.D i).Arrow (𝒟.D j) f → φ j ∘ f = φ i) :
    ∃! Φ : 𝒟.Limit → Y, IsAEMorphism (Flat.isom 2) (Minkowski 2) Φ ∧ ∀ j, Φ ∘ 𝒟.ι j = φ j := by
  obtain ⟨Φ, ⟨h1, h2⟩, h3⟩ := existsUnique_desc φ (fun j ↦ (hφ j).continuous) hc
  exact ⟨Φ, ⟨isAEMorphism_desc h1 fun j ↦ by rw [h2 j]; exact hφ j, h2⟩, fun Ψ hΨ ↦ h3 Ψ ⟨hΨ.1.continuous, hΨ.2⟩⟩

/-! ### The causality -/

variable (𝒟) in
/-- The causality of the limit, that of `def:singular_spacetime`. -/
noncomputable def causality : Causality 𝒟.Limit := atlasCausality (covered (𝒟 := 𝒟))

variable (𝒟) in
/-- The image of a member. -/
def piece (j : J) : Opens 𝒟.Limit := ⟨range (𝒟.ι j), (isOpenEmbedding_ι j).isOpen_range⟩

theorem isEMorphism_ι (j : J) : IsEMorphism (𝒟.D j).causality 𝒟.causality (𝒟.ι j) :=
  isEMorphism_of_injective (𝒟.D j).covered covered (𝒟.D j).causality_eq rfl (isAEMorphism_ι j) (ι_injective j)

theorem coe_piece (j : J) : (𝒟.piece j : Set 𝒟.Limit) = 𝒟.ι j '' ((⊤ : Opens (𝒟.D j).carrier) : Set (𝒟.D j).carrier) := by
  rw [Opens.coe_top, image_univ]; rfl

/-- `≤` on a member is `≤` on its image. -/
theorem le_piece_iff {x y : (𝒟.D j).carrier} : 𝒟.causality.le (𝒟.piece j) (𝒟.ι j x) (𝒟.ι j y) ↔ (𝒟.D j).causality.le ⊤ x y :=
  ⟨fun h ↦ (IsEMorphismOn.rel_of_glues (isEMorphism_ι j) (ι_injective j).injOn le_top (coe_piece j) (𝒟.causality.glues _) trivial trivial).1 h,
    fun h ↦ (isEMorphism_ι j).map_le ⊤ (𝒟.piece j) le_top (fun x _ ↦ mem_range_self x) h⟩

theorem piece_mono {f} (hf : (𝒟.D i).Arrow (𝒟.D k) f) : 𝒟.piece i ≤ 𝒟.piece k := by
  rintro _ ⟨x, rfl⟩; exact ⟨f x, ι_comp hf x⟩

theorem exists_piece₂ (i j : J) : ∃ k, 𝒟.piece i ≤ 𝒟.piece k ∧ 𝒟.piece j ≤ 𝒟.piece k := by
  obtain ⟨k, f, g, hf, hg⟩ := 𝒟.directed i j
  exact ⟨k, piece_mono hf, piece_mono hg⟩

theorem iSup_piece : ⨆ j, 𝒟.piece j = ⊤ := by
  refine top_le_iff.1 fun z _ ↦ ?_
  obtain ⟨j, x, rfl⟩ := exists_ι z
  exact Opens.mem_iSup.2 ⟨j, mem_range_self x⟩

/-- **A causal relation of the limit is one in some member**: chains are finite, and the family is directed. -/
theorem exists_le {z z' : 𝒟.Limit} (h : 𝒟.causality.le ⊤ z z') : ∃ k, 𝒟.causality.le (𝒟.piece k) z z' := by
  rw [← iSup_piece] at h
  have h' := Causality.transGen_of_le_iSup (𝒟.causality.absolutelyMinimalOn _) h
  clear h
  induction h' with
  | single h => exact h
  | tail _ h ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := h
    obtain ⟨k, h1, h2⟩ := 𝒟.exists_piece₂ a b
    exact ⟨k, 𝒟.causality.le_trans (𝒟.causality.le_mono h1 ha) (𝒟.causality.le_mono h2 hb)⟩

/-- In a member with an arrow from another, the image is causally convex and the orders agree: a Cauchy embedding. -/
theorem rel_iff_arrow {f} (hf : (𝒟.D i).Arrow (𝒟.D k) f) : (𝒟.D k).causality.CausallyConvexIn (range f) ⊤ ∧
    ∀ a b, (𝒟.D i).causality.le ⊤ a b ↔ (𝒟.D k).causality.le ⊤ (f a) (f b) := by
  haveI := (𝒟.D k).secondCountable 𝒟.base
  have h := ((hf.isMassCauchyEmbedding 𝒟.base).isCauchyEmbedding (𝒟.D i).covered (𝒟.D k).covered (𝒟.D i).causality_eq (𝒟.D k).causality_eq).rel_iff
    ((𝒟.D k).isMassSpacetime 𝒟.base).singularFlatSpacetime.causallyArcConnected
  exact ⟨h.1, fun a b ↦ (h.2 a b).1⟩

/-- **Each member is causally convex in the limit, with the same diamonds.** -/
theorem diamond_ι (a b : (𝒟.D i).carrier) : 𝒟.causality.diamond ⊤ (𝒟.ι i a) (𝒟.ι i b) = 𝒟.ι i '' (𝒟.D i).causality.diamond ⊤ a b := by
  ext z
  rw [Causality.mem_diamond]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨k₁, h1⟩ := exists_le h1
    obtain ⟨k₂, h2⟩ := exists_le h2
    obtain ⟨k₃, h3, h4⟩ := 𝒟.exists_piece₂ k₁ k₂
    obtain ⟨k, f, g, hf, hg⟩ := 𝒟.directed i k₃
    have h1 := 𝒟.causality.le_mono (h3.trans (piece_mono hg)) h1
    have h2 := 𝒟.causality.le_mono (h4.trans (piece_mono hg)) h2
    obtain ⟨c, rfl⟩ := 𝒟.causality.le_mem_right h1
    rw [← ι_comp hf, le_piece_iff] at h1 h2
    obtain ⟨h5, h6⟩ := rel_iff_arrow hf
    obtain ⟨d, rfl⟩ := h5.2 _ (mem_range_self a) _ (mem_range_self b) (Causality.mem_diamond.2 ⟨h1, h2⟩)
    exact ⟨d, Causality.mem_diamond.2 ⟨(h6 _ _).2 h1, (h6 _ _).2 h2⟩, (ι_comp hf d).symm⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨h1, h2⟩ := Causality.mem_diamond.1 hd
    exact ⟨𝒟.causality.le_mono le_top (le_piece_iff.2 h1), 𝒟.causality.le_mono le_top (le_piece_iff.2 h2)⟩

/-- **The limit is globally hyperbolic**, directly from « directed ». -/
theorem globallyHyperbolic : 𝒟.causality.GloballyHyperbolic := by
  refine ⟨fun z z' h1 h2 ↦ ?_, fun z z' ↦ ?_⟩
  · obtain ⟨k₁, h1⟩ := exists_le h1
    obtain ⟨k₂, h2⟩ := exists_le h2
    obtain ⟨k, h3, h4⟩ := 𝒟.exists_piece₂ k₁ k₂
    have h1 := 𝒟.causality.le_mono h3 h1
    have h2 := 𝒟.causality.le_mono h4 h2
    obtain ⟨x, rfl⟩ := 𝒟.causality.le_mem_left h1
    obtain ⟨y, rfl⟩ := 𝒟.causality.le_mem_right h1
    rw [(𝒟.D k).isCauchy.2.1 (le_piece_iff.1 h1) (le_piece_iff.1 h2)]
  · obtain ⟨k, x, y, rfl, rfl⟩ := exists_ι₂ z z'
    rw [diamond_ι]
    exact ((𝒟.D k).isCauchy.2.2 x y).image (continuous_ι k)

/-- **The Cauchy surfaces of `M₀` are Cauchy surfaces of the limit**, directly from « directed ». -/
theorem isCauchySurface {S : Set M₀} (hS : C₀.IsCauchySurface S) : 𝒟.causality.IsCauchySurface (𝒟.emb '' S) := by
  have hSj : ∀ j, (𝒟.D j).causality.IsCauchySurface ((𝒟.D j).emb '' S) := fun j ↦
    ((isMassCauchyEmbedding_iff_forall 𝒟.base ((𝒟.D j).isMassSpacetime 𝒟.base)).1 (𝒟.D j).isCauchy).2.2.2.2 S hS
  have himg : ∀ j, 𝒟.emb '' S = 𝒟.ι j '' ((𝒟.D j).emb '' S) := fun j ↦ by rw [← image_comp, ι_comp_emb]
  have hac : 𝒟.causality.IsAcausalOn (⨆ j, 𝒟.piece j) (𝒟.emb '' S) := by
    intro z hz z' hz' h
    rw [iSup_piece] at h
    obtain ⟨k, h⟩ := exists_le h
    rw [himg k] at hz hz'
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨y, hy, rfl⟩ := hz'
    haveI := (𝒟.D k).secondCountable 𝒟.base
    rw [(hSj k).isAcausal_of_t1_secondCountable ((𝒟.D k).isMassSpacetime 𝒟.base).singularFlatSpacetime.causallyArcConnected x hx y hy (le_piece_iff.1 h)]
  have h := Causality.isCauchySurfaceOn_iSup_of_isAcausalOn (C := 𝒟.causality) (U := 𝒟.piece) (S := 𝒟.emb '' S)
    (by rw [iSup_piece]; exact fun x y ↦ @globallyHyperbolic.1 x y) hac fun j ↦ by
      rw [himg j]
      exact (IsEMorphismOn.isCauchySurfaceOn_image_iff (isEMorphism_ι j) (ι_injective j).injOn le_rfl (coe_piece j) fun _ _ ↦ trivial).1 (hSj j)
  rwa [iSup_piece] at h

/-! ### The limit as a Cauchy extension -/

variable (𝒟) in
/-- **The limit is a Cauchy extension of `M₀`.** -/
noncomputable def limitExt : CauchyExtension.{u, max w v} C₀ where
  carrier := 𝒟.Limit
  covered := covered
  causality := 𝒟.causality
  causality_eq := rfl
  emb := 𝒟.emb
  isCauchy := by
    have h := 𝒟.nonempty.some
    haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 𝒟.base.covered)
    obtain ⟨S, hS, -⟩ := (𝒟.D h).isCauchy.exists_cauchy
    refine ⟨(𝒟.D h).isCauchy.1, globallyHyperbolic, ?_, ?_, S, hS, isCauchySurface hS⟩
    · rw [← ι_comp_emb h]; exact (isAEMorphism_ι h).comp (𝒟.D h).isCauchy.3
    · rw [← ι_comp_emb h]; exact (ι_injective h).comp (𝒟.D h).isCauchy.4

theorem isHom_ι (j : J) : (𝒟.D j).IsHom 𝒟.limitExt (𝒟.ι j) := ⟨isAEMorphism_ι j, ι_comp_emb j⟩

/-- **The limit is second countable**: it has a second countable Cauchy surface, that of `M₀`. -/
theorem secondCountable : SecondCountableTopology 𝒟.Limit := 𝒟.limitExt.secondCountable 𝒟.base

theorem isMassSpacetime : IsMassSpacetime (Ici 0) 𝒟.causality := 𝒟.limitExt.isMassSpacetime 𝒟.base

end DirectedSystem

end SingularCBG

end Causal
