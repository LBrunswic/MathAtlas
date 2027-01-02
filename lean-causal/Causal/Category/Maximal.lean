import Causal.CBG.Maximal
import Causal.CBG.ShortGeometry
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Skeletal
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The category of the Cauchy extensions of a spacetime

Target `T-abs-category-germs`, items 6–9; layer 1: no model. No paper label is certified. Lecture notes `lectures/ett`, chapter « The
categorical view », for Chapter « Maximal Cauchy extensions » (`thm:common-part`, `thm:pushout`, `thm:cbg`, `ex:kink`).

Let `M₀` be a space with a structure `s₀`. The objects of `CauchyExt h s₀` are the Cauchy extensions of `M₀` (`Dev`), the morphisms their
embeddings (`Dev.IsMorphism`); `h : 𝔓.Categorical` says that identities and composites are morphisms and that morphisms are continuous, which is
true in every geometry (`ShortGeometry.categorical`, `Geometry.categorical`) and in `causalPreGeometry`, where there is no rigidity.

## What is proved

* **Rigidity makes it thin**: `CauchyExt.isThin_of_rigid`, in a `ShortGeometry` with no restart; `CauchyExt.isThin` in a `Geometry`, which is rigid
  and has the restart property (`ShortGeometry.exists_geometry_iff`).
* **The amalgam makes it directed**: `CauchyExt.exists_hom_hom`, `CauchyExt.isFilteredOrEmpty`, `CauchyExt.isFiltered`.
* **A maximal extension is a terminal object**: `CauchyExt.isUniversal_iff_isTerminal` (no property of the geometry), **`CauchyExt.hasTerminal`**
  (Choquet-Bruhat, Geroch). It is the colimit of the diagram of all the extensions: `CauchyExt.isUniversal_iff_isColimit_id` for the identity functor,
  `CauchyExt.isColimitOfIsUniversal` for every functor, hence `CauchyExt.isColimit_forget` for the topological spaces.
* **The amalgam along the greatest common part is the least upper bound**: `CauchyExt.isColimitAmalgam` (binary coproduct), `CauchyExt.isLUB_amalgam`
  (least upper bound in the ordered set of the classes of extensions). It is a pushout: `CauchyExt.isPushout_amalgam` (extensions),
  `CauchyExt.isPushout_amalgam_top` (topological spaces), `CauchyExt.existsUnique_amalgam_desc` (spaces with a structure).
* **The greatest common part is a fibre product**, in every common extension: `mem_mcghdOpens_iff_of_isMorphism`, `eqOn_mcghd_of_isMorphism`,
  `CauchyExt.isPullback_common` (extensions), `CauchyExt.isPullback_common_top` (topological spaces). It is the greatest lower bound:
  `CauchyExt.isLimitCommon`, `CauchyExt.isGLB_common`.
* **Without rigidity**: for all the local isomorphisms of causalities as morphisms, and the half-line in the line, `not_isThin_causal` (two different
  embeddings of an extension in itself, both homeomorphisms), `not_hasTerminal_causal`.

## Hypothesis checklist

| the notes | here |
|---|---|
| embeddings of Cauchy extensions, over a rigid geometry with restart | ✓ `CauchyExt`; `isThin_of_rigid` without restart |
| the greatest common part is a fibre product, by rigidity alone | ⚠ the proof here goes through the amalgam, so it uses restart |

## SCOPE (disclosed)

* `M₀` is asked connected where its common parts are used, non-empty for the rest; for `hasTerminal`, connected, Hausdorff, second countable, globally
  hyperbolic, with a Cauchy surface, as in `cbg`.
* The category is large: its objects are in `Type (u+1)`, its morphisms in `Type u`.
* The fibre product is proved here through the amalgam, which uses the restart property.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Function TopologicalSpace CategoryTheory CategoryTheory.Limits

universe u v w

namespace Causal

namespace CBG

/-! ## 1. The category -/

/-- What makes a category of the spaces with a structure: identities and composites are morphisms. And the morphisms are continuous. -/
structure PreGeometry.Categorical (𝔓 : PreGeometry.{u}) : Prop where
  isMor_id : ∀ {M : Type u} [TopologicalSpace M] (s : 𝔓.Str M), 𝔓.IsMor s s ⊤ id
  isMor_comp : ∀ {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] {s : 𝔓.Str M} {t : 𝔓.Str N} {r : 𝔓.Str P}
    {f : M → N} {g : N → P}, 𝔓.IsMor t r ⊤ g → 𝔓.IsMor s t ⊤ f → 𝔓.IsMor s r ⊤ (g ∘ f)
  continuous : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : 𝔓.Str M} {t : 𝔓.Str N} {f : M → N}, 𝔓.IsMor s t ⊤ f → Continuous f

theorem ShortGeometry.categorical (𝔖 : ShortGeometry.{u}) : 𝔖.toPreGeometry.Categorical where
  isMor_id s := 𝔖.isMor_id s ⊤
  isMor_comp hg hf := 𝔖.isMor_comp hg hf fun _ _ => trivial
  continuous hf := continuousOn_univ.1 (𝔖.isEMorphismOn_of_isMor hf).continuousOn

theorem Geometry.categorical (𝔊 : Geometry.{u}) : 𝔊.toPreGeometry.Categorical := (ShortGeometry.ofGeometry 𝔊).categorical

theorem causalPreGeometry_categorical : causalPreGeometry.{u}.Categorical where
  isMor_id _ := IsEMorphism.id
  isMor_comp hg hf := IsEMorphism.comp hg hf
  continuous hf := continuousOn_univ.1 (IsEMorphismOn.continuousOn hf)

/-- **The Cauchy extensions of `M₀`**, as the objects of a category. -/
structure CauchyExt {𝔓 : PreGeometry.{u}} (h : 𝔓.Categorical) {M₀ : Type u} [TopologicalSpace M₀] (s₀ : 𝔓.Str M₀) where
  /-- The extension. -/
  dev : Dev 𝔓 s₀

/-- An embedding of extensions is injective. (It is `Dev.IsMorphism.injective` of `Causal.CBG.ETTSection4`, which imports the models.) -/
private theorem injective_of_isMorphism {𝔊 : Geometry.{u}} {M₀ : Type u} [TopologicalSpace M₀] {s₀ : 𝔊.Str M₀} {N N' : Dev 𝔊.toPreGeometry s₀}
    {f : N.carrier → N'.carrier} (hf : N.IsMorphism N' f) : Injective f := by
  obtain ⟨T, hTc, hTs⟩ := N.causality_hasTimeFunction
  obtain ⟨S, hS, -⟩ := N.isCauchyEmbedding.exists_cauchy
  have himg : f '' (N.emb '' S) = N'.emb '' S := by
    rw [← image_comp]; exact image_congr fun x _ => congrFun hf.2 x
  have hinjS : InjOn f (N.emb '' S) := by
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ hab
    have : N'.emb a = N'.emb b := (congrFun hf.2 a).symm.trans (hab.trans (congrFun hf.2 b))
    rw [N'.isCauchyEmbedding.injective this]
  have hac : (𝔊.causality N'.str).IsAcausal (f '' (N.emb '' S)) := by
    rw [himg]
    exact (N'.isCauchyEmbedding.isCauchySurface_image hS).isAcausal N'.causality_causallyArcConnected N'.causality_curvesExtend
  have hI := injOn_of_injOn_cauchy (𝔊.isEMorphismOn_of_isMor hf.1) hTc hTs (N.isCauchyEmbedding.isCauchySurface_image hS) hinjS hac
    N'.causality_globallyHyperbolic.1
  exact fun x y hxy => hI trivial trivial hxy

namespace CauchyExt

section Pre

variable {𝔓 : PreGeometry.{u}} {h : 𝔓.Categorical} {M₀ : Type u} [TopologicalSpace M₀] {s₀ : 𝔓.Str M₀}

/-- **The category of the Cauchy extensions**: a morphism is an embedding of extensions. -/
instance : Category.{u} (CauchyExt h s₀) where
  Hom E E' := {f : E.dev.carrier → E'.dev.carrier // E.dev.IsMorphism E'.dev f}
  id E := ⟨id, h.isMor_id _, rfl⟩
  comp f g := ⟨g.1 ∘ f.1, h.isMor_comp g.2.1 f.2.1, by rw [comp_assoc, f.2.2, g.2.2]⟩

theorem hom_ext {E E' : CauchyExt h s₀} {f g : E ⟶ E'} (hfg : f.1 = g.1) : f = g := Subtype.ext hfg

@[simp] theorem id_val (E : CauchyExt h s₀) : (𝟙 E : E ⟶ E).1 = id := rfl

@[simp] theorem comp_val {E E' E'' : CauchyExt h s₀} (f : E ⟶ E') (g : E' ⟶ E'') : (f ≫ g).1 = g.1 ∘ f.1 := rfl

/-- The underlying topological spaces. -/
def forgetTop (h : 𝔓.Categorical) (s₀ : 𝔓.Str M₀) : CauchyExt h s₀ ⥤ TopCat.{u} where
  obj E := TopCat.of E.dev.carrier
  map f := TopCat.ofHom ⟨f.1, h.continuous f.2.1⟩

/-- **A maximal extension is a terminal object**, and conversely. -/
theorem isUniversal_iff_isTerminal {E : CauchyExt h s₀} : E.dev.IsUniversal ↔ Nonempty (IsTerminal E) := by
  constructor
  · intro hE
    refine ⟨IsTerminal.ofUniqueHom (fun X => ⟨(hE X.dev).choose, (hE X.dev).choose_spec.1⟩) fun X m => hom_ext ?_⟩
    exact (hE X.dev).choose_spec.2 _ m.2
  · rintro ⟨hE⟩ N
    refine ⟨(hE.from ⟨N⟩).1, (hE.from ⟨N⟩).2, fun g hg => ?_⟩
    exact congrArg Subtype.val (hE.hom_ext (⟨g, hg⟩ : (⟨N⟩ : CauchyExt h s₀) ⟶ E) (hE.from ⟨N⟩))

/-- A maximal extension as a terminal object. -/
noncomputable def isTerminalOfIsUniversal {E : CauchyExt h s₀} (hE : E.dev.IsUniversal) : IsTerminal E :=
  (isUniversal_iff_isTerminal.1 hE).some

/-- **A maximal extension is the colimit of the diagram of all the extensions**, and this diagram is the identity functor. -/
theorem isUniversal_iff_isColimit_id {E : CauchyExt h s₀} :
    E.dev.IsUniversal ↔ ∃ c : Cocone (𝟭 (CauchyExt h s₀)), c.pt = E ∧ Nonempty (IsColimit c) := by
  rw [isUniversal_iff_isTerminal]
  constructor
  · rintro ⟨hE⟩
    exact ⟨_, rfl, ⟨colimitOfDiagramTerminal hE (𝟭 _)⟩⟩
  · rintro ⟨c, rfl, ⟨hc⟩⟩
    have h1 : c.ι.app c.pt = 𝟙 c.pt := hc.hom_ext fun j => by
      exact (c.ι.naturality (c.ι.app j)).trans rfl
    refine ⟨IsTerminal.ofUniqueHom (fun X => c.ι.app X) fun X m => ?_⟩
    have h2 : m ≫ c.ι.app c.pt = c.ι.app X := (c.ι.naturality m).trans (Category.comp_id _)
    exact ((Category.comp_id m).symm.trans (congrArg (m ≫ ·) h1.symm)).trans h2

/-- **For every functor `F` on the extensions, `F(M̄)` is the colimit of the diagram `F`**, if `M̄` is a maximal extension. -/
noncomputable def isColimitOfIsUniversal {D : Type v} [Category.{w} D] (F : CauchyExt h s₀ ⥤ D) {E : CauchyExt h s₀} (hE : E.dev.IsUniversal) :
    IsColimit (coconeOfDiagramTerminal (isTerminalOfIsUniversal hE) F) := colimitOfDiagramTerminal _ F

/-- **A maximal extension is, as a topological space, the colimit of all the extensions.** -/
theorem isColimit_forget {E : CauchyExt h s₀} (hE : E.dev.IsUniversal) :
    ∃ c : Cocone (forgetTop h s₀), c.pt = TopCat.of E.dev.carrier ∧ Nonempty (IsColimit c) :=
  ⟨_, rfl, ⟨isColimitOfIsUniversal (forgetTop h s₀) hE⟩⟩

end Pre

/-! ## 2. Rigidity: at most one embedding -/

/-- **Rigidity makes the category of the extensions thin**: there is at most one embedding of an extension in another one. -/
theorem isThin_of_rigid {𝔖 : ShortGeometry.{u}} (hR : 𝔖.Rigid) {M₀ : Type u} [TopologicalSpace M₀] [Nonempty M₀] (s₀ : 𝔖.Str M₀) :
    Quiver.IsThin (CauchyExt 𝔖.categorical s₀) := by
  refine fun E E' => ⟨fun f g => hom_ext (funext fun z => ?_)⟩
  let O := (𝔖.isEMorphismOn_of_isMor E.dev.isMor).imageOpens ⊤ le_rfl
  refine hR E.dev.str E'.dev.str ⊤ (by rw [Opens.coe_top]; exact isConnected_univ) f.1 g.1 f.2.1 g.2.1 O le_top
    ⟨E.dev.emb (Classical.arbitrary M₀), Classical.arbitrary M₀, trivial, rfl⟩ ?_ (show z ∈ (⊤ : Opens _) from trivial)
  rintro _ ⟨x, -, rfl⟩
  exact (congrFun f.2.2 x).trans (congrFun g.2.2 x).symm

variable {𝔊 : Geometry.{u}} {M₀ : Type u} [TopologicalSpace M₀] {s₀ : 𝔊.Str M₀}

instance isThin [Nonempty M₀] : Quiver.IsThin (CauchyExt 𝔊.categorical s₀) :=
  isThin_of_rigid (𝔖 := ShortGeometry.ofGeometry 𝔊) (ShortGeometry.rigid_ofGeometry 𝔊) s₀

/-! ## 3. The amalgam -/

section Amalgam

variable [ConnectedSpace M₀] (E₁ E₂ : CauchyExt 𝔊.categorical s₀)

/-- The greatest common part of two extensions, as an extension. -/
noncomputable def common : CauchyExt 𝔊.categorical s₀ := ⟨mcghdDev E₁.dev E₂.dev⟩

/-- The inclusion of the greatest common part in the first extension. -/
noncomputable def commonFst : common E₁ E₂ ⟶ E₁ := ⟨_, mcghdDev_isMorphism_val⟩

/-- The embedding of the greatest common part in the second extension. -/
noncomputable def commonSnd : common E₁ E₂ ⟶ E₂ := ⟨_, mcghdDev_isMorphism_map⟩

/-- **The amalgam of two extensions** along their greatest common part. -/
noncomputable def amalgam : CauchyExt 𝔊.categorical s₀ := ⟨ppcmDev E₁.dev E₂.dev mcghdMap_injOn⟩

/-- The first extension in the amalgam. -/
noncomputable def amalgamInl : E₁ ⟶ amalgam E₁ E₂ := ⟨_, ppcmDev_isMorphism₁ mcghdMap_injOn⟩

/-- The second extension in the amalgam. -/
noncomputable def amalgamInr : E₂ ⟶ amalgam E₁ E₂ := ⟨_, ppcmDev_isMorphism₂ mcghdMap_injOn⟩

/-- **Two extensions embed in a third one.** -/
theorem exists_hom_hom : ∃ E : CauchyExt 𝔊.categorical s₀, Nonempty (E₁ ⟶ E) ∧ Nonempty (E₂ ⟶ E) :=
  ⟨amalgam E₁ E₂, ⟨amalgamInl E₁ E₂⟩, ⟨amalgamInr E₁ E₂⟩⟩

/-- **The category of the extensions is directed.** -/
instance isFilteredOrEmpty : IsFilteredOrEmpty (CauchyExt 𝔊.categorical s₀) where
  cocone_objs E E' := ⟨amalgam E E', amalgamInl E E', amalgamInr E E', trivial⟩
  cocone_maps _ Y _ _ := ⟨Y, 𝟙 Y, Subsingleton.elim _ _⟩

/-- **The amalgam is the coproduct of the two extensions.** -/
noncomputable def isColimitAmalgam : IsColimit (BinaryCofan.mk (amalgamInl E₁ E₂) (amalgamInr E₁ E₂)) :=
  BinaryCofan.IsColimit.mk _
    (fun {Q} g₁ g₂ => ⟨(ppcmDev_desc mcghdMap_injOn Q.dev g₁.2 g₂.2).choose, (ppcmDev_desc mcghdMap_injOn Q.dev g₁.2 g₂.2).choose_spec.1.1⟩)
    (fun _ _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ _ _ => Subsingleton.elim _ _)

instance hasBinaryCoproducts : HasBinaryCoproducts (CauchyExt 𝔊.categorical s₀) :=
  haveI : ∀ {X Y : CauchyExt 𝔊.categorical s₀}, HasColimit (pair X Y) := fun {X Y} => ⟨⟨_, isColimitAmalgam X Y⟩⟩
  hasBinaryCoproducts_of_hasColimit_pair _

/-- **The greatest common part is the product of the two extensions.** -/
noncomputable def isLimitCommon : IsLimit (BinaryFan.mk (commonFst E₁ E₂) (commonSnd E₁ E₂)) :=
  BinaryFan.IsLimit.mk _
    (fun {X} b c => ⟨fun x => ⟨b.1 x, (mcghd_factor X.dev b.2 (injective_of_isMorphism b.2) c.2).1 x⟩,
      (𝔊.isMor_corestrict_iff E₁.dev.str _ X.dev.str ⊤ _).2 b.2.1, funext fun a => Subtype.ext (congrFun b.2.2 a)⟩)
    (fun _ _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ _ _ => Subsingleton.elim _ _)

/-- **The amalgam is the least upper bound**, in the ordered set of the isomorphism classes of extensions. -/
theorem isLUB_amalgam : IsLUB {(toThinSkeleton _).obj E₁, (toThinSkeleton _).obj E₂} ((toThinSkeleton _).obj (amalgam E₁ E₂)) := by
  refine ⟨?_, fun a => Quotient.inductionOn a fun Q hQ => ?_⟩
  · rintro _ (rfl | rfl)
    · exact ⟨amalgamInl E₁ E₂⟩
    · exact ⟨amalgamInr E₁ E₂⟩
  · obtain ⟨g₁⟩ : Nonempty (E₁ ⟶ Q) := hQ (Or.inl rfl)
    obtain ⟨g₂⟩ : Nonempty (E₂ ⟶ Q) := hQ (Or.inr rfl)
    exact ⟨(BinaryCofan.IsColimit.desc' (isColimitAmalgam E₁ E₂) g₁ g₂).1⟩

/-- **The greatest common part is the greatest lower bound**, in the ordered set of the isomorphism classes of extensions. -/
theorem isGLB_common : IsGLB {(toThinSkeleton _).obj E₁, (toThinSkeleton _).obj E₂} ((toThinSkeleton _).obj (common E₁ E₂)) := by
  refine ⟨?_, fun a => Quotient.inductionOn a fun Q hQ => ?_⟩
  · rintro _ (rfl | rfl)
    · exact ⟨commonFst E₁ E₂⟩
    · exact ⟨commonSnd E₁ E₂⟩
  · obtain ⟨g₁⟩ : Nonempty (Q ⟶ E₁) := hQ (Or.inl rfl)
    obtain ⟨g₂⟩ : Nonempty (Q ⟶ E₂) := hQ (Or.inr rfl)
    exact ⟨(BinaryFan.IsLimit.lift' (isLimitCommon E₁ E₂) g₁ g₂).1⟩

/-- **The amalgam is the pushout of the extensions along their greatest common part.** -/
theorem isPushout_amalgam : IsPushout (commonFst E₁ E₂) (commonSnd E₁ E₂) (amalgamInl E₁ E₂) (amalgamInr E₁ E₂) :=
  .of_isColimit' ⟨Subsingleton.elim _ _⟩ (PushoutCocone.IsColimit.mk _
    (fun s => (BinaryCofan.IsColimit.desc' (isColimitAmalgam E₁ E₂) s.inl s.inr).1)
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _) (fun _ _ _ _ => Subsingleton.elim _ _))

/-- **It is a pushout of topological spaces.** -/
theorem isPushout_amalgam_top : IsPushout ((forgetTop _ _).map (commonFst E₁ E₂)) ((forgetTop _ _).map (commonSnd E₁ E₂))
    ((forgetTop _ _).map (amalgamInl E₁ E₂)) ((forgetTop _ _).map (amalgamInr E₁ E₂)) := by
  have hw : ∀ s : PushoutCocone ((forgetTop _ _).map (commonFst E₁ E₂)) ((forgetTop _ _).map (commonSnd E₁ E₂)),
      ∀ u : mcghdOpens E₁.dev E₂.dev, s.inl.hom u.1 = s.inr.hom (mcghdMap E₁.dev E₂.dev u.1) :=
    fun s u => congrArg (fun k => k.hom u) s.condition
  refine .of_isColimit' ⟨by rw [← Functor.map_comp, ← Functor.map_comp, (isPushout_amalgam E₁ E₂).w]⟩ (PushoutCocone.IsColimit.mk _
    (fun s => TopCat.ofHom ⟨Gluing.desc s.inl.hom s.inr.hom (hw s), Gluing.continuous_desc s.inl.hom.continuous s.inr.hom.continuous⟩)
    (fun _ => rfl) (fun _ => rfl) fun s m h₁ h₂ => ?_)
  refine TopCat.hom_ext (ContinuousMap.coe_injective ?_)
  exact Gluing.eq_desc (h := hw s) (fun x => congrArg (fun k => k.hom x) h₁) (fun y => congrArg (fun k => k.hom y) h₂)

/-- **It is a pushout of spaces with a structure**: two morphisms to any space `Q`, not asked to be an extension, which agree on the greatest common
part, define one morphism on the amalgam. -/
theorem existsUnique_amalgam_desc {Q : Type u} [TopologicalSpace Q] {t : 𝔊.Str Q} {g₁ : E₁.dev.carrier → Q} {g₂ : E₂.dev.carrier → Q}
    (hg₁ : 𝔊.IsMor E₁.dev.str t ⊤ g₁) (hg₂ : 𝔊.IsMor E₂.dev.str t ⊤ g₂) (hg : g₁ ∘ (commonFst E₁ E₂).1 = g₂ ∘ (commonSnd E₁ E₂).1) :
    ∃! k : (amalgam E₁ E₂).dev.carrier → Q, 𝔊.IsMor (amalgam E₁ E₂).dev.str t ⊤ k ∧ k ∘ (amalgamInl E₁ E₂).1 = g₁ ∧
      k ∘ (amalgamInr E₁ E₂).1 = g₂ := by
  haveI : Nonempty E₁.dev.carrier := ⟨E₁.dev.emb (Classical.arbitrary M₀)⟩
  haveI : Nonempty E₂.dev.carrier := ⟨E₂.dev.emb (Classical.arbitrary M₀)⟩
  let k : (amalgam E₁ E₂).dev.carrier → Q := Gluing.desc g₁ g₂ fun u => congrFun hg u
  refine ⟨k, ⟨?_, rfl, rfl⟩, fun k' ⟨_, h₁, h₂⟩ => Gluing.eq_desc (fun x => congrFun h₁ x) fun y => congrFun h₂ y⟩
  -- near a point of the image of an extension, `k` is the map on this extension after the inverse of the embedding
  have key : ∀ {E : CauchyExt 𝔊.categorical s₀} (i : E ⟶ amalgam E₁ E₂) (_ : Nonempty E.dev.carrier) {g : E.dev.carrier → Q},
      𝔊.IsMor E.dev.str t ⊤ g → k ∘ i.1 = g → ∀ x, ∃ V : Opens (amalgam E₁ E₂).dev.carrier, V ≤ ⊤ ∧ i.1 x ∈ V ∧
        𝔊.IsMor (amalgam E₁ E₂).dev.str t V k := by
    intro E i _ g hg hi x
    have hinj := injective_of_isMorphism i.2
    refine ⟨(𝔊.isEMorphismOn_of_isMor i.2.1).imageOpens ⊤ le_rfl, le_top, ⟨x, trivial, rfl⟩,
      𝔊.isMor_congr (𝔊.isMor_comp hg (𝔊.isMor_inv i.2.1 hinj.injOn) fun _ _ => trivial) ?_⟩
    rintro _ ⟨x', -, rfl⟩
    show g (invFunOn _ _ (i.1 x')) = k (i.1 x')
    rw [hinj.injOn.leftInvOn_invFunOn (show x' ∈ ((⊤ : Opens E.dev.carrier) : Set E.dev.carrier) from trivial)]
    exact (congrFun hi x').symm
  refine 𝔊.isMor_of_locally fun z _ => ?_
  rcases Gluing.exists_ι z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact key (amalgamInl E₁ E₂) inferInstance hg₁ rfl x
  · exact key (amalgamInr E₁ E₂) inferInstance hg₂ rfl y

end Amalgam

end CauchyExt

/-! ## 4. The greatest common part is a fibre product -/

section Fibre

variable {𝔊 : Geometry.{u}} {M₀ : Type u} [TopologicalSpace M₀] [ConnectedSpace M₀] {s₀ : 𝔊.Str M₀} {N₁ N₂ Q : Dev 𝔊.toPreGeometry s₀}
  {e₁ : N₁.carrier → Q.carrier} {e₂ : N₂.carrier → Q.carrier}

/-- **Two points are the same in a common extension iff they are the same point of the greatest common part.** -/
theorem eq_iff_mcghd_of_isMorphism (h₁ : N₁.IsMorphism Q e₁) (h₂ : N₂.IsMorphism Q e₂) {x : N₁.carrier} {y : N₂.carrier} :
    e₁ x = e₂ y ↔ x ∈ mcghdOpens N₁ N₂ ∧ mcghdMap N₁ N₂ x = y := by
  obtain ⟨P, f₁, f₂, -, -, -, -, -, heq, hdesc⟩ := exists_ppcm N₁ N₂
  obtain ⟨k, ⟨hk, hk₁, hk₂⟩, -⟩ := hdesc Q e₁ e₂ h₁ h₂
  rw [← heq, ← hk₁, ← hk₂]
  exact (injective_of_isMorphism hk).eq_iff

/-- **The greatest common part, seen in a common extension `Q`**: it is the part of `M₁` which is in `M₂`. -/
theorem mem_mcghdOpens_iff_of_isMorphism (h₁ : N₁.IsMorphism Q e₁) (h₂ : N₂.IsMorphism Q e₂) {x : N₁.carrier} :
    x ∈ mcghdOpens N₁ N₂ ↔ e₁ x ∈ range e₂ :=
  ⟨fun hx => ⟨_, ((eq_iff_mcghd_of_isMorphism h₁ h₂).2 ⟨hx, rfl⟩).symm⟩, fun ⟨_, hy⟩ => ((eq_iff_mcghd_of_isMorphism h₁ h₂).1 hy.symm).1⟩

/-- and its morphism is the identity of `Q`. -/
theorem eqOn_mcghd_of_isMorphism (h₁ : N₁.IsMorphism Q e₁) (h₂ : N₂.IsMorphism Q e₂) :
    EqOn (e₂ ∘ mcghdMap N₁ N₂) e₁ (mcghdOpens N₁ N₂) := fun _ hx => ((eq_iff_mcghd_of_isMorphism h₁ h₂).2 ⟨hx, rfl⟩).symm

namespace CauchyExt

variable {E₁ E₂ E : CauchyExt 𝔊.categorical s₀} (f₁ : E₁ ⟶ E) (f₂ : E₂ ⟶ E)

/-- **The greatest common part is the fibre product over every common extension**, in the category of the extensions. -/
theorem isPullback_common : IsPullback (commonFst E₁ E₂) (commonSnd E₁ E₂) f₁ f₂ :=
  .of_isLimit' ⟨Subsingleton.elim _ _⟩ (PullbackCone.IsLimit.mk _
    (fun s => (BinaryFan.IsLimit.lift' (isLimitCommon E₁ E₂) s.fst s.snd).1)
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _) (fun _ _ _ _ => Subsingleton.elim _ _))

/-- **It is the fibre product of the topological spaces.** -/
theorem isPullback_common_top : IsPullback ((forgetTop _ _).map (commonFst E₁ E₂)) ((forgetTop _ _).map (commonSnd E₁ E₂))
    ((forgetTop _ _).map f₁) ((forgetTop _ _).map f₂) := by
  have hw : ∀ (s : PullbackCone ((forgetTop _ _).map f₁) ((forgetTop _ _).map f₂)) (z : s.pt),
      s.fst.hom z ∈ mcghdOpens E₁.dev E₂.dev ∧ mcghdMap E₁.dev E₂.dev (s.fst.hom z) = s.snd.hom z :=
    fun s z => (eq_iff_mcghd_of_isMorphism f₁.2 f₂.2).1 (congrArg (fun k => k.hom z) s.condition)
  refine .of_isLimit' ⟨by rw [← Functor.map_comp, ← Functor.map_comp, (isPullback_common f₁ f₂).w]⟩ (PullbackCone.IsLimit.mk _
    (fun s => TopCat.ofHom ⟨fun z => ⟨s.fst.hom z, (hw s z).1⟩, s.fst.hom.continuous.subtype_mk _⟩)
    (fun _ => rfl) (fun s => TopCat.hom_ext (ContinuousMap.ext fun z => (hw s z).2)) fun s m h₁ _ => ?_)
  exact TopCat.hom_ext (ContinuousMap.ext fun z => Subtype.ext (congrArg (fun k => k.hom z) h₁))

end CauchyExt

end Fibre

/-! ## 5. The maximal extension -/

namespace CauchyExt

variable {𝔊 : Geometry.{u}} {M₀ : Type u} [TopologicalSpace M₀] [T2Space M₀] [ConnectedSpace M₀] [SecondCountableTopology M₀] (s₀ : 𝔊.Str M₀)

/-- The extensions form a directed category, non-empty. -/
theorem isFiltered (hGH : (𝔊.causality s₀).GloballyHyperbolic) {S : Set M₀} (hS : (𝔊.causality s₀).IsCauchySurface S) :
    IsFiltered (CauchyExt 𝔊.categorical s₀) where
  nonempty := ⟨⟨Dev.self 𝔊 s₀ hGH hS⟩⟩

/-- **The category of the extensions has a terminal object**: the maximal extension (Choquet-Bruhat, Geroch). -/
theorem hasTerminal (hGH : (𝔊.causality s₀).GloballyHyperbolic) {S : Set M₀} (hS : (𝔊.causality s₀).IsCauchySurface S) :
    HasTerminal (CauchyExt 𝔊.categorical s₀) := by
  obtain ⟨Mbar, hM⟩ := cbg s₀ hGH hS
  exact (isTerminalOfIsUniversal (E := ⟨Mbar⟩) hM).hasTerminal

end CauchyExt

/-! ## 6. Without rigidity -/

/-- The half-line in the line, as an object of the category of the extensions for the local isomorphisms of causalities. -/
noncomputable def halfLineExt : CauchyExt (𝔓 := causalPreGeometry.{0}) causalPreGeometry_categorical (M₀ := ℝ) timelikeLine := ⟨halfLineDev⟩

/-- The kink, `x ↦ x` for `x ≤ 0` and `x ↦ 2x` for `x ≥ 0`, is an embedding of the extension in itself. -/
theorem isMorphism_kinkIso : halfLineDev.IsMorphism halfLineDev kinkIso :=
  ⟨OrderIso.isEMorphism_timelikeLine kinkIso, funext kinkIso_halfLineEmb⟩

/-- **Two different embeddings of an extension in itself**: the identity and the kink, which is a homeomorphism. -/
theorem exists_hom_ne_halfLineExt : ∃ f g : halfLineExt ⟶ halfLineExt, f ≠ g ∧ IsIso f ∧ IsIso g := by
  have hsymm : halfLineDev.IsMorphism halfLineDev kinkIso.symm :=
    ⟨OrderIso.isEMorphism_timelikeLine kinkIso.symm, funext fun x => by
      show kinkIso.symm (halfLineEmb x) = halfLineEmb x
      rw [OrderIso.symm_apply_eq, kinkIso_halfLineEmb]⟩
  refine ⟨𝟙 _, ⟨_, isMorphism_kinkIso⟩, fun h => ?_, inferInstance,
    ⟨⟨_, hsymm⟩, CauchyExt.hom_ext (funext fun x => kinkIso.symm_apply_apply x), CauchyExt.hom_ext (funext fun x => kinkIso.apply_symm_apply x)⟩⟩
  have h1 : (1 : ℝ) = kinkIso 1 := congrFun (congrArg Subtype.val h) (1 : ℝ)
  rw [kinkIso_apply, if_neg (by norm_num)] at h1
  norm_num at h1

/-- **Without rigidity the category of the extensions is not thin.** -/
theorem not_isThin_causal : ¬ Quiver.IsThin (CauchyExt (𝔓 := causalPreGeometry.{0}) causalPreGeometry_categorical (M₀ := ℝ) timelikeLine) := by
  obtain ⟨f, g, hfg, -⟩ := exists_hom_ne_halfLineExt
  exact fun h => hfg ((h _ _).elim f g)

/-- **Without rigidity there may be no terminal object**, no maximal extension. -/
theorem not_hasTerminal_causal : ¬ HasTerminal (CauchyExt (𝔓 := causalPreGeometry.{0}) causalPreGeometry_categorical (M₀ := ℝ) timelikeLine) :=
  fun _ => not_exists_isUniversal_halfLineDev ⟨_, CauchyExt.isUniversal_iff_isTerminal.2 ⟨terminalIsTerminal⟩⟩

end CBG

end Causal
