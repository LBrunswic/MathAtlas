import Causal.Category.LocalProduct
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The category of the spaces with a causality: limits and colimits

Layer 1: no model. No paper label is certified. Lecture notes `lectures/ett`, chapter « The categorical view ».

* `CausTop.{u}`: the objects are the topological spaces with a causality whose `≪` is empty, so that `≤` is the only datum; the morphisms are the causal maps. `CausTop.of C` is the
  object of a causality `C` (its `≪` is forgotten), `CausTop.ofHom` the morphism of a causal map. `CausTop.forget : CausTop ⥤ TopCat`.
* **`CausTop.isLimitLiftCone`**: the limit of a diagram is the limit of the spaces with the initial causality. **`CausTop.isColimitLiftCocone`**: the colimit is the colimit of the spaces with
  the final causality. `CausTop.nonempty_isLimit_iff`, `CausTop.nonempty_isColimit_iff`: there are no other limits and colimits.
* **Instances**: `HasLimits CausTop`, `HasColimits CausTop`, `PreservesLimits CausTop.forget`, `PreservesColimits CausTop.forget`. They hold for the diagrams of every shape for which `TopCat` has limits or colimits.
* **`CausTop.botAdjunction`**: the functor `X ↦ (X, ⊥)` is left adjoint to `forget`. **`CausTop.topAdjunction`**: `X ↦ (X, ⊤)` is right adjoint to `forget`.
* **`CausTop.isPushout_gluing`**: the square of an amalgam (`Gluing`, `IsGluingCausality`) is a pushout in `CausTop`.

## Hypothesis checklist

| the brief | here |
|---|---|
| all small limits and colimits | ✓ `HasLimits`, `HasColimits` in the universe of the spaces |
| the square of an amalgam | ✓ the causality of the common part `W` is any one for which `j₁`, `j₂` are causal; the two maps are open embeddings, as in `Gluing` |

## SCOPE (disclosed)

* The objects are not asked to be Hausdorff nor second countable. The colimits are those of `TopCat`.
* The morphisms are continuous and not asked to be open, and they do not see `≪`: `Spacetime` (`Causal.Morphism`) is another category.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology CategoryTheory CategoryTheory.Limits

universe u v w

namespace Causal

/-- **The spaces with a causality**, on `≤` alone: the causality has an empty `≪`. -/
structure CausTop where
  /-- The space. -/
  carrier : Type u
  [top : TopologicalSpace carrier]
  /-- The causality. -/
  causality : Causality carrier
  lt_empty : ∀ U x y, ¬ causality.lt U x y

attribute [instance] CausTop.top

namespace CausTop

/-- The morphisms: the causal maps. -/
@[ext] structure Hom (A B : CausTop.{u}) where
  /-- The map. -/
  toFun : A.carrier → B.carrier
  causalMap : CausalMap A.causality B.causality toFun

instance : Category CausTop.{u} where
  Hom := Hom
  id _ := ⟨id, CausalMap.id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.causalMap.comp f.causalMap⟩

/-- A morphism, as a structure. -/
def hom {A B : CausTop.{u}} (f : A ⟶ B) : Hom A B := f

/-- A causal map, as a morphism. -/
def ofHom {A B : CausTop.{u}} (f : A.carrier → B.carrier) (hf : CausalMap A.causality B.causality f) : A ⟶ B := Hom.mk f hf

@[simp] theorem hom_ofHom {A B : CausTop.{u}} (f : A.carrier → B.carrier) (hf : CausalMap A.causality B.causality f) : (hom (ofHom f hf)).toFun = f := rfl

@[simp] theorem hom_comp {A B C : CausTop.{u}} (f : A ⟶ B) (g : B ⟶ C) : (hom (f ≫ g)).toFun = (hom g).toFun ∘ (hom f).toFun := rfl

@[simp] theorem hom_id (A : CausTop.{u}) : (hom (𝟙 A)).toFun = id := rfl

theorem hom_ext {A B : CausTop.{u}} {f g : A ⟶ B} (h : (hom f).toFun = (hom g).toFun) : f = g := Hom.ext h

/-- The object of a causality. Its `≪` is forgotten. -/
def of {M : Type u} [TopologicalSpace M] (C : Causality M) : CausTop.{u} := ⟨M, C.forget, C.not_forget_lt⟩

/-- The morphisms between the objects of two causalities are the causal maps. -/
def homEquiv {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] (C : Causality M) (D : Causality N) :
    (of C ⟶ of D) ≃ {f : M → N // CausalMap C D f} where
  toFun f := ⟨(hom f).toFun, causalMap_forget_iff.1 (hom f).causalMap⟩
  invFun f := ofHom f.1 (causalMap_forget_iff.2 f.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The forgetful functor** to the topological spaces. -/
def forget : CausTop.{u} ⥤ TopCat.{u} where
  obj A := TopCat.of A.carrier
  map f := TopCat.ofHom ⟨(hom f).toFun, (hom f).causalMap.continuous⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem forget_map_apply {A B : CausTop.{u}} (f : A ⟶ B) (x : A.carrier) : (forget.map f).hom x = (hom f).toFun x := rfl

instance : forget.{u}.Faithful where
  map_injective h := hom_ext (funext fun x => congrArg (fun k => k.hom x) h)

/-! ## 1. Limits -/

section Limits

variable {J : Type v} [Category.{w} J] (F : J ⥤ CausTop.{u})

/-- The maps of a cone of spaces. -/
def leg (c : Cone (F ⋙ forget)) (j : J) : c.pt → (F.obj j).carrier := fun x => (c.π.app j).hom x

theorem continuous_leg (c : Cone (F ⋙ forget)) (j : J) : Continuous (leg F c j) := (c.π.app j).hom.continuous

/-- A cone of spaces over the diagram `F`, with the initial causality. -/
def liftCone (c : Cone (F ⋙ forget)) : Cone F where
  pt := ⟨c.pt, Causality.initial (leg F c) fun j => (F.obj j).causality, fun _ _ _ => id⟩
  π :=
    { app := fun j => ofHom (B := F.obj j) (leg F c j) (Causality.causalMap_initial (leg F c) (continuous_leg F c) (fun j => (F.obj j).causality) j)
      naturality := fun _ _ φ => hom_ext (funext fun x => congrArg (fun k => k.hom x) (c.π.naturality φ)) }

/-- **The limit of a diagram is the limit of the spaces, with the initial causality.** -/
def isLimitLiftCone {c : Cone (F ⋙ forget)} (hc : IsLimit c) : IsLimit (liftCone F c) where
  lift s := ofHom (A := s.pt) (B := (liftCone F c).pt) (hc.lift (forget.mapCone s)).hom
    ((Causality.causalMap_initial_iff (leg F c) (continuous_leg F c) (fun j => (F.obj j).causality) (hc.lift (forget.mapCone s)).hom.continuous).2 fun j => by
      have : leg F c j ∘ (hc.lift (forget.mapCone s)).hom = (hom (s.π.app j)).toFun :=
        funext fun x => congrArg (fun k => k.hom x) (hc.fac (forget.mapCone s) j)
      rw [this]
      exact (hom (s.π.app j)).causalMap)
  fac s j := hom_ext (funext fun x => congrArg (fun k => k.hom x) (hc.fac (forget.mapCone s) j))
  uniq s m hm := forget.map_injective (hc.uniq (forget.mapCone s) (forget.map m) fun j => congrArg forget.map (hm j))

instance [HasLimitsOfShape J TopCat.{u}] : HasLimitsOfShape J CausTop.{u} where
  has_limit F := ⟨⟨⟨_, isLimitLiftCone F (limit.isLimit (F ⋙ forget))⟩⟩⟩

instance [HasLimitsOfShape J TopCat.{u}] : PreservesLimitsOfShape J forget.{u} where
  preservesLimit {F} := preservesLimit_of_preserves_limit_cone (isLimitLiftCone F (limit.isLimit (F ⋙ forget))) (limit.isLimit (F ⋙ forget))

/-- **`CausTop` has all small limits.** -/
instance instHasLimits : HasLimits CausTop.{u} := ⟨fun _ _ => inferInstance⟩

/-- **The forgetful functor preserves them.** -/
instance : PreservesLimits forget.{u} := ⟨fun {_} _ => inferInstance⟩

/-- **The limit cones are the limit cones of spaces with the initial causality.** -/
theorem nonempty_isLimit_iff [HasLimitsOfShape J TopCat.{u}] (c : Cone F) : Nonempty (IsLimit c) ↔
    Nonempty (IsLimit (forget.mapCone c)) ∧ c.pt.causality = Causality.initial (fun j => (hom (c.π.app j)).toFun) fun j => (F.obj j).causality := by
  constructor
  · rintro ⟨h⟩
    have h' := isLimitOfPreserves forget h
    refine ⟨⟨h'⟩, Causality.eq_of_below c.pt.lt_empty (fun _ _ _ => id) (Causality.below_initial _ _ fun j => (hom (c.π.app j)).causalMap) ?_⟩
    have e : forget.map (h.lift (liftCone F (forget.mapCone c))) = 𝟙 (forget.obj c.pt) := h'.hom_ext fun j =>
       (congrArg forget.map (h.fac (liftCone F (forget.mapCone c)) j)).trans (Category.id_comp (forget.map (c.π.app j))).symm
    have h1 := (hom (h.lift (liftCone F (forget.mapCone c)))).causalMap
    have h2 : (hom (h.lift (liftCone F (forget.mapCone c)))).toFun = id := funext fun x => congrArg (fun k => k.hom x) e
    rw [h2] at h1
    exact Causality.below_iff_causalMap_id.2 h1
  · rintro ⟨⟨h⟩, e⟩
    refine ⟨(isLimitLiftCone F h).ofIsoLimit (Cone.ext ⟨ofHom id ?_, ofHom id ?_, rfl, rfl⟩ fun j => rfl)⟩
    · exact Causality.below_iff_causalMap_id.1 (by rw [e]; exact Causality.Below.refl _)
    · exact Causality.below_iff_causalMap_id.1 (by rw [e]; exact Causality.Below.refl _)

end Limits

/-! ## 2. Colimits -/

section Colimits

variable {J : Type v} [Category.{w} J] (F : J ⥤ CausTop.{u})

/-- The maps of a cocone of spaces. -/
def coleg (c : Cocone (F ⋙ forget)) (j : J) : (F.obj j).carrier → c.pt := fun x => (c.ι.app j).hom x

theorem continuous_coleg (c : Cocone (F ⋙ forget)) (j : J) : Continuous (coleg F c j) := (c.ι.app j).hom.continuous

/-- A cocone of spaces over the diagram `F`, with the final causality. -/
def liftCocone (c : Cocone (F ⋙ forget)) : Cocone F where
  pt := ⟨c.pt, Causality.final (coleg F c) (continuous_coleg F c) fun j => (F.obj j).causality, fun _ _ _ => id⟩
  ι :=
    { app := fun j => ofHom (A := F.obj j) (coleg F c j) (Causality.causalMap_final (coleg F c) (continuous_coleg F c) (fun j => (F.obj j).causality) j)
      naturality := fun _ _ φ => hom_ext (funext fun x => congrArg (fun k => k.hom x) (c.ι.naturality φ)) }

/-- **The colimit of a diagram is the colimit of the spaces, with the final causality.** -/
def isColimitLiftCocone {c : Cocone (F ⋙ forget)} (hc : IsColimit c) : IsColimit (liftCocone F c) where
  desc s := ofHom (A := (liftCocone F c).pt) (B := s.pt) (hc.desc (forget.mapCocone s)).hom
    ((Causality.causalMap_final_iff (coleg F c) (continuous_coleg F c) (fun j => (F.obj j).causality) (hc.desc (forget.mapCocone s)).hom.continuous).2 fun j => by
      have : (hc.desc (forget.mapCocone s)).hom ∘ coleg F c j = (hom (s.ι.app j)).toFun :=
        funext fun x => congrArg (fun k => k.hom x) (hc.fac (forget.mapCocone s) j)
      rw [this]
      exact (hom (s.ι.app j)).causalMap)
  fac s j := hom_ext (funext fun x => congrArg (fun k => k.hom x) (hc.fac (forget.mapCocone s) j))
  uniq s m hm := forget.map_injective (hc.uniq (forget.mapCocone s) (forget.map m) fun j => congrArg forget.map (hm j))

instance [HasColimitsOfShape J TopCat.{u}] : HasColimitsOfShape J CausTop.{u} where
  has_colimit F := ⟨⟨⟨_, isColimitLiftCocone F (colimit.isColimit (F ⋙ forget))⟩⟩⟩

instance [HasColimitsOfShape J TopCat.{u}] : PreservesColimitsOfShape J forget.{u} where
  preservesColimit {F} := preservesColimit_of_preserves_colimit_cocone (isColimitLiftCocone F (colimit.isColimit (F ⋙ forget))) (colimit.isColimit (F ⋙ forget))

/-- **`CausTop` has all small colimits.** -/
instance instHasColimits : HasColimits CausTop.{u} := ⟨fun _ _ => inferInstance⟩

/-- **The forgetful functor preserves them.** -/
instance : PreservesColimits forget.{u} := ⟨fun {_} _ => inferInstance⟩

/-- **The colimit cocones are the colimit cocones of spaces with the final causality.** -/
theorem nonempty_isColimit_iff [HasColimitsOfShape J TopCat.{u}] (c : Cocone F) : Nonempty (IsColimit c) ↔
    Nonempty (IsColimit (forget.mapCocone c)) ∧
      c.pt.causality = Causality.final (fun j => (hom (c.ι.app j)).toFun) (fun j => (hom (c.ι.app j)).causalMap.continuous) fun j => (F.obj j).causality := by
  constructor
  · rintro ⟨h⟩
    have h' := isColimitOfPreserves forget h
    refine ⟨⟨h'⟩, Causality.eq_of_below c.pt.lt_empty (fun _ _ _ => id) ?_ (Causality.final_below _ _ _ fun j => (hom (c.ι.app j)).causalMap)⟩
    have e : forget.map (h.desc (liftCocone F (forget.mapCocone c))) = 𝟙 (forget.obj c.pt) := h'.hom_ext fun j =>
       (congrArg forget.map (h.fac (liftCocone F (forget.mapCocone c)) j)).trans (Category.comp_id (forget.map (c.ι.app j))).symm
    have h1 := (hom (h.desc (liftCocone F (forget.mapCocone c)))).causalMap
    have h2 : (hom (h.desc (liftCocone F (forget.mapCocone c)))).toFun = id := funext fun x => congrArg (fun k => k.hom x) e
    rw [h2] at h1
    exact Causality.below_iff_causalMap_id.2 h1
  · rintro ⟨⟨h⟩, e⟩
    refine ⟨(isColimitLiftCocone F h).ofIsoColimit (Cocone.ext ⟨ofHom id ?_, ofHom id ?_, rfl, rfl⟩ fun j => rfl)⟩
    · exact Causality.below_iff_causalMap_id.1 (by rw [e]; exact Causality.Below.refl _)
    · exact Causality.below_iff_causalMap_id.1 (by rw [e]; exact Causality.Below.refl _)

end Colimits

/-! ## 3. The two adjoints of the forgetful functor -/

/-- The functor `X ↦ (X, ⊥)`: `x ≤_U y` iff `x = y`. -/
def botFunctor : TopCat.{u} ⥤ CausTop.{u} where
  obj X := ⟨X, Causality.bot X, fun _ _ _ => id⟩
  map f := ofHom f.hom (Causality.causalMap_bot _ f.hom.continuous)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `X ↦ (X, ⊤)`: the largest causality. -/
def topFunctor : TopCat.{u} ⥤ CausTop.{u} where
  obj X := ⟨X, Causality.top X, fun _ _ _ => id⟩
  map f := ofHom f.hom (Causality.causalMap_top _ f.hom.continuous)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **`X ↦ (X, ⊥)` is left adjoint to the forgetful functor.** -/
def botAdjunction : botFunctor.{u} ⊣ forget.{u} := Adjunction.mkOfHomEquiv
  { homEquiv := fun _ _ =>
      { toFun := fun f => TopCat.ofHom ⟨(hom f).toFun, (hom f).causalMap.continuous⟩
        invFun := fun f => ofHom f.hom (Causality.causalMap_bot _ f.hom.continuous)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    homEquiv_naturality_left_symm := fun _ _ => rfl
    homEquiv_naturality_right := fun _ _ => rfl }

/-- **`X ↦ (X, ⊤)` is right adjoint to the forgetful functor.** -/
def topAdjunction : forget.{u} ⊣ topFunctor.{u} := Adjunction.mkOfHomEquiv
  { homEquiv := fun _ _ =>
      { toFun := fun f => ofHom f.hom (Causality.causalMap_top _ f.hom.continuous)
        invFun := fun f => TopCat.ofHom ⟨(hom f).toFun, (hom f).causalMap.continuous⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    homEquiv_naturality_left_symm := fun _ _ => rfl
    homEquiv_naturality_right := fun _ _ => rfl }

/-! ## 4. The amalgam is a pushout -/

/-- **The square of an amalgam is a pushout in `CausTop`**: `W → X`, `W → Y` are morphisms which are open embeddings, and `C` is a causality of the amalgam which restricts to those of
`X` and `Y`. -/
theorem isPushout_gluing {W X Y : CausTop.{u}} (j₁ : W ⟶ X) (j₂ : W ⟶ Y) (hj₁ : IsOpenEmbedding (hom j₁).toFun) (hj₂ : IsOpenEmbedding (hom j₂).toFun)
    {C : Causality (Gluing (hom j₁).toFun (hom j₂).toFun)} (hC : Gluing.IsGluingCausality hj₁ hj₂ C X.causality Y.causality) :
    IsPushout j₁ j₂ (ofHom (B := of C) (Gluing.ι₁ _ _) ⟨hC.localIsoLe_ι₁.continuous, hC.localIsoLe_ι₁.causalMap.map_le⟩)
      (ofHom (B := of C) (Gluing.ι₂ _ _) ⟨hC.localIsoLe_ι₂.continuous, hC.localIsoLe_ι₂.causalMap.map_le⟩) := by
  refine ⟨⟨hom_ext (funext fun w => Gluing.ι₁_j₁ w)⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => ?_) (fun s => ?_) (fun s => ?_) fun s m h₁ h₂ => ?_⟩⟩
  · have hw : ∀ w, (hom s.inl).toFun ((hom j₁).toFun w) = (hom s.inr).toFun ((hom j₂).toFun w) := fun w => congrArg (fun k => (hom k).toFun w) s.condition
    have hc := Gluing.continuous_desc (h := hw) (hom s.inl).causalMap.continuous (hom s.inr).causalMap.continuous
    exact ofHom (A := of C) (Gluing.desc _ _ hw) ⟨hc, ((Gluing.causalMap_iff hC hc).2 ⟨(hom s.inl).causalMap, (hom s.inr).causalMap⟩).map_le⟩
  · rfl
  · rfl
  · exact hom_ext (Gluing.eq_desc (g₁ := (hom s.inl).toFun) (g₂ := (hom s.inr).toFun)
      (h := fun w => congrArg (fun k => (hom k).toFun w) s.condition) (fun x => congrArg (fun k => (hom k).toFun x) h₁) fun y => congrArg (fun k => (hom k).toFun y) h₂)

end CausTop

end Causal
