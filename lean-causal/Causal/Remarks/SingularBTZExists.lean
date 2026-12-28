import Causal.SecondCountableOfDense
import Causal.Remarks.SingularBTZExists.Overlap
import Causal.Remarks.SingularPreGeometry

/-!
# The maximal BTZ-extension of a singular flat spacetime

Programme target `T-loc-singular-btz-extension-exists` (layer 3). No label is marked. The author's arXiv 1605.05530, `BTZ_HAL_1.tex:1297`,
and arXiv 2108.12631, `BTZ_1.tex:1528`, massive and BTZ lines together:

> Let `A ⊂ ℝ₊`, let `M` be a globally hyperbolic `E_A`-manifold. There exists a maximal BTZ-extension `M̄` of `M`. Furthermore it is unique
> up to isometry.

* **`exists_maximal_btzExtension`**: a connected, globally hyperbolic singular flat spacetime `M₀` has a BTZ-extension that is BTZ-maximal;
  it is universal: each BTZ-extension of `M₀` has exactly one morphism over `M₀` to it; and each BTZ-maximal BTZ-extension of `M₀` is
  isomorphic to it over `M₀`, by a unique isomorphism. `exists_maximal_btzExtension_in`: existence and uniqueness among the `E_A`-manifolds, for each `A`.
* **`exists_cauchy_btz_cauchy`**, and `exists_cauchy_btz_cauchy_in` among the `E_A`-manifolds: the sentence of `BTZ_HAL_1.tex:1455`, a conjecture there, a question in the thesis, absent from
  the published version, with no hypothesis on `M₂`: the three extensions exist, and the last one is Cauchy-maximal and BTZ-maximal. For any choice of the three,
  `cauchy_btz_cauchy`. SCOPE says what separates it from the letter.
* `IsMassBTZEmbedding.secondCountable`: second countable, asked of a BTZ-extension because the paper asks it of every manifold (l.742), follows from the rest.

## The proof

A point `x` of a BTZ-extension `E` is given by the open set `E.fut x = I⁺(x) ⊆ M₀` (`fut_injective`). The maximal extension is the set of all
the `E.fut x`, for all `E` and `x`: `Total C₀`, a set of subsets of `M₀`. Each `E` is in it an open subspace, since the common part of two
extensions is open (`isOpen_common`). So all the extensions are glued at once, with no common over-extension of two of them, no direct limit
and no choice of a set of extensions.

* Hausdorff: a common limit of two pieces has one value of `fut` (`fut_eq_of_tendsto`).
* Globally hyperbolic: each piece is globally hyperbolic and misses BTZ points only, so it is a future set (`mem_range_of_le`), and a
  diamond is the diamond of one piece.
* Second countable: `M₀` is dense in it (`Causality.secondCountable_of_dense`). The papers cite a theorem of Richards on the ends of
  surfaces, or refer to Geroch. Neither is used.

A massive line plays no role: the points added are BTZ points, and only the charts at these are used.

## Hypothesis checklist

| `BTZ_HAL_1.tex:1297` | here |
|---|---|
| `M` a globally hyperbolic `E_A`-manifold | `IsMassSpacetime A C₀`. ⚠ strengthened: connected, which the paper does not write. ⚠ reading: `GloballyHyperbolic` is « causal, with compact diamonds » |
| `A ⊂ ℝ₊` | ✓ any `A`; if `0 ∉ A`, the maximal one is `M` |
| « maximal »: any BTZ-extension is surjective | ✓ `IsBTZMaximalIn`, in any universe |
| « unique up to isometry » | ✓ and more: over `M`, and unique |

## SCOPE (disclosed)

* « Globally hyperbolic » is causal with compact diamonds, for `M₀` and for every extension and competitor; for the paper it is « has a Cauchy surface » (l.869). The two theorems with the
  definition of the paper are in the scaffold, `CausalScaffold.SingularBTZMaximalPaper`, on files that wait on OQ-202.
* « BTZ-extension »: the points missed are BTZ points (arXiv 2108.12631, `BTZ_1.tex:325`).
* Connected is asked of `M₀`; it is part of `IsMassSpacetime`. The general case is `Causal.Remarks.SingularComponents`.
* An extension that is neither Cauchy nor BTZ is not spoken of.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral

namespace SingularCBG

universe u v w z z₁ z₂ z₃

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀}

/-! ### Morphisms over the base -/

namespace BTZExtension

/-- **A morphism over `M₀`**: an a.e. morphism which commutes with the embeddings of `M₀`. -/
def IsHom (E : BTZExtension.{u, v} C₀) (E' : BTZExtension.{u, w} C₀) (f : E.carrier → E'.carrier) : Prop :=
  IsAEMorphism (Flat.isom 2) (Minkowski 2) f ∧ f ∘ E.emb = E'.emb

/-- At most one morphism over `M₀`. -/
theorem IsHom.unique {E : BTZExtension.{u, v} C₀} {E' : BTZExtension.{u, w} C₀} {f g : E.carrier → E'.carrier} (hf : E.IsHom E' f)
    (hg : E.IsHom E' g) : f = g :=
  E.denseRange.equalizer (IsAEMorphismOf.continuous hf.1) (IsAEMorphismOf.continuous hg.1) (hf.2.trans hg.2.symm)

theorem isHom_id (E : BTZExtension.{u, v} C₀) : E.IsHom E id := ⟨isAEMorphism_id, rfl⟩

theorem IsHom.comp {E₁ : BTZExtension.{u, v} C₀} {E₂ : BTZExtension.{u, w} C₀} {E₃ : BTZExtension.{u, z} C₀} {f : E₁.carrier → E₂.carrier}
    {g : E₂.carrier → E₃.carrier} (hg : E₂.IsHom E₃ g) (hf : E₁.IsHom E₂ f) : E₁.IsHom E₃ (g ∘ f) := by
  haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 E₁.covered)
  exact ⟨hg.1.comp hf.1, by rw [comp_assoc, hf.2, hg.2]⟩

/-- A bijective morphism over `M₀` is an isomorphism over `M₀`. -/
theorem IsHom.exists_homeomorph {E : BTZExtension.{u, v} C₀} {E' : BTZExtension.{u, w} C₀} {f : E.carrier → E'.carrier} (hf : E.IsHom E' f)
    (hb : Bijective f) : ∃ e : E.carrier ≃ₜ E'.carrier, ⇑e = f ∧ E'.IsHom E e.symm := by
  have ho := isOpenEmbedding_of_injective E.covered E'.covered hf.1 hb.1
  let e : E.carrier ≃ₜ E'.carrier := (Equiv.ofBijective f hb).toHomeomorphOfIsInducing ho.isInducing
  refine ⟨e, rfl, IsAEMorphism.symm_of_homeomorph (φ := e) hf.1, funext fun x ↦ ?_⟩
  rw [comp_apply, Homeomorph.symm_apply_eq]
  exact (congrFun hf.2 x).symm

/-- A BTZ-extension of a BTZ-extension is one. -/
def trans (E : BTZExtension.{u, v} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) (F : BTZExtension.{v, w} E.causality) : BTZExtension.{u, w} C₀ where
  carrier := F.carrier
  covered := F.covered
  causality := F.causality
  causality_eq := F.causality_eq
  emb := F.emb ∘ E.emb
  isBTZ := by
    haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 h₀.covered)
    refine ⟨E.isBTZ.1, F.isBTZ.2, F.isBTZ.3.comp E.isBTZ.3, F.isBTZ.4.comp E.isBTZ.4, fun y hy ↦ ?_⟩
    by_cases hr : y ∈ range F.emb
    · obtain ⟨x, rfl⟩ := hr
      exact (mem_sing_iff_of_injective E.covered F.covered F.isBTZ.3 F.isBTZ.4 x 0).1
        (E.isBTZ.5 fun ⟨w, hw⟩ ↦ hy ⟨w, by rw [comp_apply, hw]⟩)
    · exact F.isBTZ.5 hr

end BTZExtension

/-! ### All the extensions, glued -/

/-- The set of the `E.fut x`, for all BTZ-extensions `E` of `M₀` and all points `x` of `E`. -/
def Total (C₀ : Causality M₀) : Type u := {Q : Set M₀ // ∃ (E : BTZExtension.{u, u} C₀) (x : E.carrier), E.fut x = Q}

namespace Total

open BTZExtension

/-- An extension, in the glued space. -/
def piece (E : BTZExtension.{u, u} C₀) (x : E.carrier) : Total C₀ := ⟨E.fut x, E, x, rfl⟩

/-- A set is open when its trace on each extension is. -/
instance : TopologicalSpace (Total C₀) where
  IsOpen s := ∀ E : BTZExtension.{u, u} C₀, IsOpen (piece E ⁻¹' s)
  isOpen_univ _ := isOpen_univ
  isOpen_inter _ _ hs ht E := (hs E).inter (ht E)
  isOpen_sUnion S hS E := by
    rw [preimage_sUnion]
    exact isOpen_biUnion fun s hs ↦ hS s hs E

theorem isOpen_iff {s : Set (Total C₀)} : IsOpen s ↔ ∀ E : BTZExtension.{u, u} C₀, IsOpen (piece E ⁻¹' s) := Iff.rfl

theorem piece_eq_iff {E E' : BTZExtension.{u, u} C₀} {x : E.carrier} {y : E'.carrier} : piece E x = piece E' y ↔ E.fut x = E'.fut y :=
  Subtype.ext_iff

theorem piece_injective (E : BTZExtension.{u, u} C₀) : Injective (piece E) := fun _ _ h ↦ E.fut_injective (piece_eq_iff.1 h)

theorem exists_piece (q : Total C₀) : ∃ (E : BTZExtension.{u, u} C₀) (x : E.carrier), piece E x = q := by
  obtain ⟨_, E, x, rfl⟩ := q; exact ⟨E, x, rfl⟩

theorem preimage_range_piece (E E' : BTZExtension.{u, u} C₀) : piece E ⁻¹' range (piece E') = E.common E' := by
  ext x
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, (piece_eq_iff.1 hy).symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, piece_eq_iff.2 hy.symm⟩⟩

variable (h₀ : IsMassSpacetime (Ici 0) C₀)

include h₀

/-- **Each extension is an open subspace.** -/
theorem isOpenEmbedding_piece (E : BTZExtension.{u, u} C₀) : IsOpenEmbedding (piece E) := by
  refine .of_continuous_injective_isOpenMap (continuous_def.2 fun s hs ↦ hs E) (piece_injective E) fun U hU ↦ isOpen_iff.2 fun E' ↦ ?_
  obtain ⟨θ, hθ⟩ := exists_isCounterpart h₀ E' E
  have hmor := isMorOn_counterpart h₀ hθ
  have h1 : piece E' ⁻¹' (piece E '' U) = E'.common E ∩ θ ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      have h2 := piece_eq_iff.1 hxy
      have hy : y ∈ E'.common E := ⟨x, h2.symm⟩
      refine ⟨hy, ?_⟩
      rw [mem_preimage, ← E.fut_injective (h2.trans (hθ y hy))]; exact hx
    · rintro ⟨hy, hyU⟩
      exact ⟨θ y, hyU, piece_eq_iff.2 (hθ y hy).symm⟩
  rw [h1]
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  exact inter_mem ((isOpen_common h₀ E' E).mem_nhds hy.1) ((hmor.continuousAt hy.1).preimage_mem_nhds (hU.mem_nhds hy.2))

theorem piece_emb (E E' : BTZExtension.{u, u} C₀) (m : M₀) : piece E (E.emb m) = piece E' (E'.emb m) := by
  rw [piece_eq_iff, E.fut_emb h₀, E'.fut_emb h₀]

/-- **Hausdorff.** -/
theorem t2Space : T2Space (Total C₀) := by
  refine ⟨fun q q' hne ↦ ?_⟩
  obtain ⟨E, x, rfl⟩ := exists_piece q
  obtain ⟨E', x', rfl⟩ := exists_piece q'
  by_contra hsep
  obtain ⟨U, hU⟩ := (𝓝 x).exists_antitone_basis
  obtain ⟨V, hV⟩ := (𝓝 x').exists_antitone_basis
  have hint : ∀ n, ∃ a ∈ U n, ∃ b ∈ V n, piece E a = piece E' b := fun n ↦ by
    by_contra hno
    push Not at hno
    refine hsep ⟨piece E '' interior (U n), piece E' '' interior (V n), (isOpenEmbedding_piece h₀ E).isOpenMap _ isOpen_interior,
      (isOpenEmbedding_piece h₀ E').isOpenMap _ isOpen_interior, ⟨x, mem_interior_iff_mem_nhds.2 (hU.1.mem_of_mem trivial), rfl⟩,
      ⟨x', mem_interior_iff_mem_nhds.2 (hV.1.mem_of_mem trivial), rfl⟩, disjoint_left.2 ?_⟩
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact hno a (interior_subset ha) b (interior_subset hb) hab.symm
  choose a ha b hb hab using hint
  exact hne (piece_eq_iff.2 (fut_eq_of_tendsto h₀.covered (hU.tendsto ha) (hV.tendsto hb)
    (Eventually.of_forall fun n ↦ piece_eq_iff.1 (hab n))))

/-- **The structure**, for which each extension is embedded by a morphism. -/
theorem exists_str : ∃ t : massPreGeometry.{u}.Str (Total C₀), letI := t.1;
    ∀ E : BTZExtension.{u, u} C₀, IsMorOn (Flat.isom 2) (Minkowski 2) (⊤ : Opens E.carrier) (piece E) := by
  -- one extension for each point
  choose E x hx using fun q : Total C₀ ↦ exists_piece q
  let s : ∀ q : Total C₀, massPreGeometry.{u}.Str (E q).carrier := fun q ↦ ⟨(E q).gx, massCovered_Ici.1 (E q).covered⟩
  obtain ⟨t, ht⟩ := exists_massGlue s (fun q ↦ piece (E q)) (fun q ↦ isOpenEmbedding_piece h₀ (E q)) (fun q ↦ ⟨q, x q, hx q⟩) fun i j ↦ by
    obtain ⟨θ, hθ⟩ := exists_isCounterpart h₀ (E i) (E j)
    have h1 : ∀ y, piece (E i) y ∈ range (piece (E j)) → y ∈ (E i).common (E j) := fun y hy ↦ by
      rw [← preimage_range_piece]; exact hy
    exact ⟨θ, fun y hy ↦ isMorOn_counterpart h₀ hθ y (h1 y hy), fun y hy ↦ piece_eq_iff.2 (hθ y (h1 y hy)).symm⟩
  refine ⟨t, fun F y _ ↦ ?_⟩
  letI := t.1
  -- `piece F` is `piece (E q)` after the counterpart, `q` the point
  set q := piece F y with hq
  obtain ⟨θ, hθ⟩ := exists_isCounterpart h₀ F (E q)
  have hy : y ∈ F.common (E q) := ⟨x q, (piece_eq_iff.1 (hx q)).symm⟩
  have h2 : IsMorOn (Flat.isom 2) (Minkowski 2) (⊤ : Opens (E q).carrier) (piece (E q)) := ht q
  refine ((h2.comp (isMorOn_counterpart h₀ hθ) fun _ _ ↦ trivial).congr fun y' hy' ↦ ?_) y hy
  exact piece_eq_iff.2 (hθ y' hy').symm

theorem locallyCompactSpace : LocallyCompactSpace (Total C₀) := ⟨fun q n hn ↦ by
  obtain ⟨E, x, rfl⟩ := exists_piece q
  haveI := E.axioms.locallyCompact
  have ho := isOpenEmbedding_piece h₀ E
  obtain ⟨K, hK, hKn, hKc⟩ := local_compact_nhds (ho.continuous.continuousAt.preimage_mem_nhds hn)
  exact ⟨piece E '' K, ho.isOpenMap.image_mem_nhds hK, image_subset_iff.2 hKn, hKc.image ho.continuous⟩⟩

end Total

/-! ### Second countable is a consequence -/

/-- **A BTZ-extension need not be asked second countable**: a Hausdorff `E_{≥0}`-manifold, globally hyperbolic, in which a second countable
one embeds and misses BTZ points only, is second countable. -/
theorem IsMassBTZEmbedding.secondCountable {N : Type v} [TopologicalSpace N] [T2Space N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N]
    {D : Causality N} {φ : M₀ → N} [SecondCountableTopology M₀] (h₀ : MassCovered M₀ (Ici 0)) (hN : MassCovered N (Ici 0)) (hD : D = atlasCausality hN)
    (h : IsMassBTZEmbedding C₀ D φ) : SecondCountableTopology N := by
  have hiso := (eq_atlasCausality_iff_isoChartsCover hN).1 hD
  haveI := SFALocal.locallyCompactSpace (massCovered_Ici.1 hN)
  have ho := isOpenEmbedding_of_injective h₀ hN h.3 h.4
  let V : Opens N := ⟨range φ, ho.isOpen_range⟩
  haveI : SecondCountableTopology V := ho.isEmbedding.toHomeomorph.symm.secondCountableTopology
  have hV : Dense (V : Set N) := (isPortly_reg (Flat.isom 2) (Minkowski 2) N).dense.mono fun x hx ↦ by
    by_contra hr; exact SFALocal.sing_subset 0 (h.5 hr) hx
  exact Causality.secondCountable_of_dense (Causality.CausallyCompact.isClosed_le (SFALocal.tarentin hiso) h.2.2) h.2.1
    (SFALocal.causallyArcConnected D.absolutelyMinimal hiso) (SFALocal.mem_Zplus hiso) hV

/-! ### The maximal extension -/

/-- **There is a universal BTZ-extension**: the glued space. -/
theorem exists_universal_btzExtension (h₀ : IsMassSpacetime (Ici 0) C₀) (hG : C₀.GloballyHyperbolic) :
    ∃ X : BTZExtension.{u, u} C₀, ∀ E : BTZExtension.{u, u} C₀, ∃ f, E.IsHom X f ∧ Injective f := by
  haveI := Total.t2Space h₀
  haveI := Total.locallyCompactSpace h₀
  haveI := h₀.secondCountable
  obtain ⟨t, ht⟩ := Total.exists_str h₀
  letI := t.1
  have hcov : MassCovered (Total C₀) (Ici 0) := massCovered_Ici.2 t.2
  set D : Causality (Total C₀) := atlasCausality hcov with hD
  have hiso := (eq_atlasCausality_iff_isoChartsCover hcov).1 hD
  have hac := SFALocal.causallyArcConnected D.absolutelyMinimal hiso
  have hm : ∀ E : BTZExtension.{u, u} C₀, IsAEMorphism (Flat.isom 2) (Minkowski 2) (Total.piece E) := fun E ↦ (isMorOn_top_iff.1 (ht E)).1
  -- each piece misses BTZ points only
  have hmiss : ∀ E : BTZExtension.{u, u} C₀, (range (Total.piece E))ᶜ ⊆ SFALocal.sing (Total C₀) 0 := fun E q hq ↦ by
    obtain ⟨E', y, rfl⟩ := Total.exists_piece q
    refine (mem_sing_iff_of_injective E'.covered hcov (hm E') (Total.piece_injective E') y 0).1 (E'.isBTZ.5 ?_)
    rintro ⟨m, rfl⟩
    exact hq ⟨E.emb m, Total.piece_emb h₀ E E' m⟩
  have hrange : ∀ (E : BTZExtension.{u, u} C₀) {x : E.carrier} {q : Total C₀}, D.le ⊤ (Total.piece E x) q → q ∈ range (Total.piece E) :=
    fun E _ _ h ↦ mem_range_of_le E.covered hcov E.causality_eq hD (hm E) (Total.piece_injective E) E.isBTZ.2 (hmiss E) h
  have hrel : ∀ (E : BTZExtension.{u, u} C₀) (x y : E.carrier), D.le ⊤ (Total.piece E x) (Total.piece E y) ↔ E.causality.le ⊤ x y :=
    fun E x y ↦ (rel_iff_of_btz E.covered hcov E.causality_eq hD (hm E) (Total.piece_injective E) E.isBTZ.2 (hmiss E) x y).1
  -- globally hyperbolic
  have hGD : D.GloballyHyperbolic := by
    refine ⟨fun q q' h1 h2 ↦ ?_, fun q q' ↦ ?_⟩
    · obtain ⟨E, x, rfl⟩ := Total.exists_piece q
      obtain ⟨y, rfl⟩ := hrange E h1
      exact congrArg _ (E.isBTZ.2.1 ((hrel E x y).1 h1) ((hrel E y x).1 h2))
    · obtain ⟨E, x, rfl⟩ := Total.exists_piece q
      by_cases h1 : D.le ⊤ (Total.piece E x) q'
      · obtain ⟨y, rfl⟩ := hrange E h1
        have h2 : D.diamond ⊤ (Total.piece E x) (Total.piece E y) = Total.piece E '' E.causality.diamond ⊤ x y := by
          ext r
          constructor
          · intro hr
            obtain ⟨h3, h4⟩ := Causality.mem_diamond.1 hr
            obtain ⟨c, rfl⟩ := hrange E h3
            exact ⟨c, Causality.mem_diamond.2 ⟨(hrel E x c).1 h3, (hrel E c y).1 h4⟩, rfl⟩
          · rintro ⟨c, hc, rfl⟩
            obtain ⟨h3, h4⟩ := Causality.mem_diamond.1 hc
            exact Causality.mem_diamond.2 ⟨(hrel E x c).2 h3, (hrel E c y).2 h4⟩
        rw [h2]
        exact (E.isBTZ.2.2 x y).image (Total.isOpenEmbedding_piece h₀ E).continuous
      · convert isCompact_empty (X := Total C₀)
        refine eq_empty_of_forall_notMem fun r hr ↦ h1 ?_
        obtain ⟨h3, h4⟩ := Causality.mem_diamond.1 hr
        exact D.le_trans h3 h4
  -- second countable: `M₀` is dense
  let E₀ := BTZExtension.self h₀ hG
  let j : M₀ → Total C₀ := Total.piece E₀
  have hj : IsOpenEmbedding j := Total.isOpenEmbedding_piece h₀ E₀
  let V : Opens (Total C₀) := ⟨range j, hj.isOpen_range⟩
  haveI : SecondCountableTopology V := hj.isEmbedding.toHomeomorph.symm.secondCountableTopology
  have hdense : Dense (V : Set (Total C₀)) := fun q ↦ by
    obtain ⟨E, x, rfl⟩ := Total.exists_piece q
    have h1 := image_closure_subset_closure_image (Total.isOpenEmbedding_piece h₀ E).continuous (mem_image_of_mem (Total.piece E) (E.denseRange x))
    refine closure_mono ?_ h1
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨m, Total.piece_emb h₀ E₀ E m⟩
  haveI : SecondCountableTopology (Total C₀) := Causality.secondCountable_of_dense
    (Causality.CausallyCompact.isClosed_le (SFALocal.tarentin hiso) hGD.2) hGD.1 hac (SFALocal.mem_Zplus hiso) hdense
  let X : BTZExtension.{u, u} C₀ :=
    { carrier := Total C₀, covered := hcov, causality := D, causality_eq := hD, emb := j
      isBTZ := ⟨hG, hGD, hm E₀, Total.piece_injective E₀, hmiss E₀⟩ }
  exact ⟨X, fun E ↦ ⟨Total.piece E, ⟨hm E, funext fun m ↦ Total.piece_emb h₀ E E₀ m⟩, Total.piece_injective E⟩⟩

/-- **The maximal BTZ-extension** (`BTZ_HAL_1.tex:1297`, `BTZ_1.tex:1528`), for all angles: a connected, globally hyperbolic singular flat
spacetime `M₀` has a BTZ-extension `X`, itself a singular flat spacetime, that is BTZ-maximal; each BTZ-extension of `M₀` has exactly one
morphism over `M₀` to `X`, a BTZ-embedding; and each BTZ-maximal one is isomorphic to `X` over `M₀`, by a unique isomorphism. -/
theorem exists_maximal_btzExtension (h₀ : IsMassSpacetime (Ici 0) C₀) (hG : C₀.GloballyHyperbolic) :
    ∃ X : BTZExtension.{u, u} C₀, IsMassSpacetime (Ici 0) X.causality ∧ IsBTZMaximalIn.{u, z} (Ici 0) X.causality ∧
      (∀ E : BTZExtension.{u, v} C₀, ∃ f, E.IsHom X f ∧ IsMassBTZEmbedding E.causality X.causality f ∧ ∀ g, E.IsHom X g → g = f) ∧
      ∀ E : BTZExtension.{u, w} C₀, IsBTZMaximalIn.{w, z₁} (Ici 0) E.causality →
        ∃! e : E.carrier ≃ₜ X.carrier, E.IsHom X e ∧ X.IsHom E e.symm := by
  obtain ⟨X, hX⟩ := exists_universal_btzExtension h₀ hG
  have hmax : IsBTZMaximalIn.{u, u} (Ici 0) X.causality := fun F _ ↦ by
    obtain ⟨f, hf, -⟩ := hX (X.trans h₀ F)
    have h1 : X.IsHom (X.trans h₀ F) F.emb := ⟨F.isBTZ.3, rfl⟩
    exact fun y ↦ ⟨f y, congrFun ((h1.comp hf).unique (X.trans h₀ F).isHom_id) y⟩
  have huniv : ∀ {E : BTZExtension.{u, w} C₀}, ∃ f, E.IsHom X f := fun {E} ↦ by
    obtain ⟨E', e, he, -, hc⟩ := E.exists_copy.{u, w, u} h₀
    obtain ⟨f, hf, -⟩ := hX E'
    have he' : E.IsHom E' e := ⟨he, hc⟩
    exact ⟨f ∘ e, hf.comp he'⟩
  refine ⟨X, X.isMassSpacetime h₀, hmax.univ (X.isMassSpacetime h₀), fun E ↦ ?_, fun E hE ↦ ?_⟩
  · obtain ⟨E', e, he, -, hc⟩ := E.exists_copy.{u, v, u} h₀
    obtain ⟨f, hf, hfi⟩ := hX E'
    have he' : E.IsHom E' e := ⟨he, hc⟩
    have hk := hf.comp he'
    exact ⟨f ∘ e, hk, ⟨E.isBTZ.2, X.isBTZ.2, hk.1, hfi.comp e.injective, fun y hy ↦ X.isBTZ.5 fun ⟨m, hm⟩ ↦
      hy ⟨E.emb m, (congrFun hk.2 m).trans hm⟩⟩, fun g hg ↦ hg.unique hk⟩
  · obtain ⟨f, hf⟩ := huniv (E := E)
    obtain ⟨e, he, he'⟩ := hf.exists_homeomorph
      ((E.forall_bijective_iff_isBTZMaximalIn h₀).2 (hE.univ (E.isMassSpacetime h₀)) X f hf.1 hf.2)
    subst he
    exact ⟨e, ⟨hf, he'⟩, fun k hk ↦ Homeomorph.ext fun x ↦ congrFun (hk.1.unique hf) x⟩

/-- **Among the `E_A`-manifolds**, for each set `A` of angles: existence, and uniqueness up to a unique isomorphism over `M₀`. -/
theorem exists_maximal_btzExtension_in {A : Set ℝ} (h₀ : IsMassSpacetime A C₀) (hG : C₀.GloballyHyperbolic) :
    ∃ X : BTZExtension.{u, u} C₀, IsMassSpacetime A X.causality ∧ IsBTZMaximalIn.{u, z} A X.causality ∧
      ∀ E : BTZExtension.{u, w} C₀, MassCovered E.carrier A → IsBTZMaximalIn.{w, z₁} A E.causality →
        ∃! e : E.carrier ≃ₜ X.carrier, E.IsHom X e ∧ X.IsHom E e.symm := by
  have h₀' := (isMassSpacetime_iff_sing.1 h₀).1
  by_cases h0 : (0 : ℝ) ∈ A
  · obtain ⟨X, hX, hmax, -, huniq⟩ := exists_maximal_btzExtension.{u, u, w, z, z₁} h₀' hG
    have hc := X.massCovered h₀.covered h0
    exact ⟨X, isMassSpacetime_iff_sing.2 ⟨hX, (massCovered_iff.1 hc).2⟩, (isBTZMaximalIn_iff hc h0).2 hmax,
      fun E hE hEm ↦ huniq E ((isBTZMaximalIn_iff hE h0).1 hEm)⟩
  · refine ⟨BTZExtension.self h₀' hG, h₀, isBTZMaximalIn_of_notMem h0, fun E hE _ ↦ ?_⟩
    have hs : Surjective E.emb := fun y ↦ by
      by_contra hy; exact h0 ((massCovered_iff.1 hE).2 0 ⟨y, E.isBTZ.5 hy⟩)
    have hh : (BTZExtension.self h₀' hG).IsHom E E.emb := ⟨E.isBTZ.3, rfl⟩
    obtain ⟨e, he, he'⟩ := hh.exists_homeomorph ⟨E.isBTZ.4, hs⟩
    exact ⟨e.symm, ⟨he', by rw [Homeomorph.symm_symm, he]; exact hh⟩, fun k hk ↦ Homeomorph.ext fun x ↦ congrFun (hk.1.unique he') x⟩

/-! ### The statement of `BTZ_HAL_1.tex:1455`, with the existence of the three extensions -/

/-- **Cauchy, BTZ, Cauchy, with existence**: a connected, globally hyperbolic singular flat spacetime `M₀` has a maximal Cauchy extension
`M₁`; `M₁` has a BTZ-maximal BTZ-extension `M₂`; `M₂` has a maximal Cauchy extension `M₃`; and `M₃` is Cauchy-maximal and BTZ-maximal. For any
other choice of the three, `cauchy_btz_cauchy`. -/
theorem exists_cauchy_btz_cauchy (h₀ : IsMassSpacetime (Ici 0) C₀) (hG : C₀.GloballyHyperbolic) :
    ∃ (E₁ : CauchyExtension.{u, u} C₀) (E₂ : BTZExtension.{u, u} E₁.causality) (E₃ : CauchyExtension.{u, u} E₂.causality),
      E₁.IsMaximal.{u, u, z₁} ∧ IsBTZMaximalIn.{u, z₂} (Ici 0) E₂.causality ∧ E₃.IsMaximal.{u, u, z₃} ∧
        (∀ F : CauchyExtension.{u, w} E₃.causality, Surjective F.emb) ∧ ∀ F : BTZExtension.{u, w} E₃.causality, Surjective F.emb := by
  obtain ⟨E₁, h₁, hM₁, -⟩ := CauchyExtension.exists_maximal_cauchyExtension.{u, u, z₁} h₀ hG
  obtain ⟨E₂, hM₂, h₂, -, -⟩ := exists_maximal_btzExtension.{u, u, u, z₂, u} hM₁ E₁.isCauchy.2
  obtain ⟨E₃, h₃, -, -⟩ := CauchyExtension.exists_maximal_cauchyExtension.{u, u, z₃} hM₂ E₂.isBTZ.2
  obtain ⟨h4, h5⟩ := cauchy_btz_cauchy h₀ E₁ h₁ E₂ (fun F ↦ h₂ F F.covered) E₃ h₃
  exact ⟨E₁, E₂, E₃, h₁, h₂, h₃, h4, h5⟩

/-- **Cauchy, BTZ, Cauchy, with existence, among the `E_A`-manifolds**, for each set `A` of angles: the sentence of `BTZ_HAL_1.tex:1455`. -/
theorem exists_cauchy_btz_cauchy_in {A : Set ℝ} (h₀ : IsMassSpacetime A C₀) (hG : C₀.GloballyHyperbolic) :
    ∃ (E₁ : CauchyExtension.{u, u} C₀) (E₂ : BTZExtension.{u, u} E₁.causality) (E₃ : CauchyExtension.{u, u} E₂.causality),
      IsMassSpacetime A E₁.causality ∧ IsMassSpacetime A E₂.causality ∧ IsMassSpacetime A E₃.causality ∧
        IsCauchyMaximalIn.{u, z₁} A E₁.causality ∧ IsBTZMaximalIn.{u, z₂} A E₂.causality ∧
          IsCauchyMaximalIn.{u, w} A E₃.causality ∧ IsBTZMaximalIn.{u, w} A E₃.causality := by
  have h₀' := (isMassSpacetime_iff_sing.1 h₀).1
  have key : ∀ {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M}
      (hM : IsMassSpacetime A C) (E : CauchyExtension.{u, u} C), IsMassSpacetime A E.causality := fun hM E ↦
    isMassSpacetime_iff_sing.2 ⟨E.isMassSpacetime (isMassSpacetime_iff_sing.1 hM).1, (massCovered_iff.1 (E.massCovered hM)).2⟩
  obtain ⟨E₁, h₁, -, -⟩ := CauchyExtension.exists_maximal_cauchyExtension.{u, u, z₁} h₀' hG
  have hM₁ := key h₀ E₁
  obtain ⟨E₂, hM₂, h₂, -⟩ := exists_maximal_btzExtension_in.{u, u, z₂, u} hM₁ E₁.isCauchy.2
  have hM₂' := (isMassSpacetime_iff_sing.1 hM₂).1
  obtain ⟨E₃, h₃, -, -⟩ := CauchyExtension.exists_maximal_cauchyExtension.{u, u, u} hM₂' E₂.isBTZ.2
  have g₁ := (isCauchyMaximalIn_iff hM₁).2 ((E₁.isMaximal_iff_isCauchyMaximalIn h₀').1 h₁)
  have g₃ := (isCauchyMaximalIn_iff (key hM₂ E₃)).2 ((E₃.isMaximal_iff_isCauchyMaximalIn hM₂').1 h₃)
  exact ⟨E₁, E₂, E₃, hM₁, hM₂, key hM₂ E₃, g₁, h₂, cauchy_btz_cauchy_in h₀ E₁ g₁ E₂ h₂ E₃ g₃⟩

end SingularCBG

end Causal
