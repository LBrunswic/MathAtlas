import Causal.Remarks.SingularCBG.Extension

/-!
# Directed systems of Cauchy extensions and their limit: the space

Programme target `T-loc-singular-cbg-limit` (layer 3). No label of ETT is certified; cited: the proof of `theo:CBG` — `ETT.tex:2335–2341`.

> It admits an inductive limit $\overline{M_0}$ in the category of Hausdorff spaces endowed with a $\mass{\geq0}$-structure (`ETT.tex:2337–2338`)

* `CauchyExtension.Arrow`: an injective morphism over `M₀`; it is an open embedding, and a Cauchy embedding (`Arrow.isMassCauchyEmbedding`). There is one at most between two extensions (rigidity).
* `DirectedSystem C₀ J`: a non-empty family of Cauchy extensions, any two with arrows to a third.
* **`DirectedSystem.Limit`**: the disjoint union, two points being identified when they agree in some member (`Rel`). The canonical maps `ι j` are open embeddings (`isOpenEmbedding_ι`).
* **`existsUnique_desc`**: the universal property for continuous maps to any topological space.
* **`t2Space`**: Hausdorff, two points lying in one Hausdorff open piece (`exists_ι₂`). `connectedSpace`.

## SCOPE (disclosed)

* Nothing here uses `theo:CBG`, nor `prop:ppcm_Cauchy`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral

namespace SingularCBG

universe u v w y

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀}

namespace CauchyExtension

/-- **An arrow of the system**: an injective morphism over `M₀`. -/
def Arrow (E E' : CauchyExtension.{u, v} C₀) (f : E.carrier → E'.carrier) : Prop := E.IsHom E' f ∧ Injective f

variable {E E' E'' : CauchyExtension.{u, v} C₀} {f : E.carrier → E'.carrier} {g : E'.carrier → E''.carrier}

theorem Arrow.id : E.Arrow E id := ⟨E.isHom_id, injective_id⟩

theorem Arrow.comp (hg : E'.Arrow E'' g) (hf : E.Arrow E' f) : E.Arrow E'' (g ∘ f) := ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

theorem Arrow.isOpenEmbedding (hf : E.Arrow E' f) : IsOpenEmbedding f := isOpenEmbedding_of_injective E.covered E'.covered hf.1.1 hf.2

/-- An arrow is a Cauchy embedding (from « injective »; no use of `theo:CBG`). -/
theorem Arrow.isMassCauchyEmbedding (hf : E.Arrow E' f) (h₀ : IsMassSpacetime (Ici 0) C₀) : IsMassCauchyEmbedding E.causality E'.causality f := by
  obtain ⟨S, hS, hS'⟩ := E.isCauchy.exists_cauchy
  refine ⟨E.isCauchy.2, E'.isCauchy.2, hf.1.1, hf.2, _, hS', ?_⟩
  rw [← image_comp, hf.1.2]
  exact ((isMassCauchyEmbedding_iff_forall h₀ (E'.isMassSpacetime h₀)).1 E'.isCauchy).2.2.2.2 S hS

end CauchyExtension

/-- **A directed system of Cauchy extensions of `M₀`**: any two members have arrows to a third. -/
structure DirectedSystem (C₀ : Causality M₀) (J : Type w) where
  /-- The members. -/
  D : J → CauchyExtension.{u, v} C₀
  base : IsMassSpacetime (Ici 0) C₀
  nonempty : Nonempty J
  directed : ∀ i j, ∃ k f g, (D i).Arrow (D k) f ∧ (D j).Arrow (D k) g

namespace DirectedSystem

variable {J : Type w} (𝒟 : DirectedSystem.{u, v, w} C₀ J)

/-- Two points are identified when they have the same image in some member. -/
def Rel (p q : Σ j, (𝒟.D j).carrier) : Prop :=
  ∃ k f g, (𝒟.D p.1).Arrow (𝒟.D k) f ∧ (𝒟.D q.1).Arrow (𝒟.D k) g ∧ f p.2 = g q.2

variable {𝒟}

theorem arrow_eq {i j : J} {f g : (𝒟.D i).carrier → (𝒟.D j).carrier} (hf : (𝒟.D i).Arrow (𝒟.D j) f) (hg : (𝒟.D i).Arrow (𝒟.D j) g) : f = g :=
  hf.1.unique 𝒟.base hg.1

/-- The identification is read in any member to which both have arrows. -/
theorem Rel.eq {p q : Σ j, (𝒟.D j).carrier} (h : 𝒟.Rel p q) {k : J} {f g} (hf : (𝒟.D p.1).Arrow (𝒟.D k) f) (hg : (𝒟.D q.1).Arrow (𝒟.D k) g) : f p.2 = g q.2 := by
  obtain ⟨k', f', g', hf', hg', he⟩ := h
  obtain ⟨l, a, b, ha, hb⟩ := 𝒟.directed k k'
  refine ha.2 ?_
  have h1 := congrFun (arrow_eq (ha.comp hf) (hb.comp hf')) p.2
  have h2 := congrFun (arrow_eq (ha.comp hg) (hb.comp hg')) q.2
  simp only [comp_apply] at h1 h2
  rw [h1, h2, he]

variable (𝒟)

theorem rel_equivalence : Equivalence 𝒟.Rel where
  refl p := ⟨p.1, id, id, .id, .id, rfl⟩
  symm := fun ⟨k, f, g, hf, hg, h⟩ ↦ ⟨k, g, f, hg, hf, h.symm⟩
  trans := by
    rintro p q s ⟨k, f, g, hf, hg, h⟩ ⟨k', g', r, hg', hr, h'⟩
    obtain ⟨l, a, b, ha, hb⟩ := 𝒟.directed k k'
    refine ⟨l, a ∘ f, b ∘ r, ha.comp hf, hb.comp hr, ?_⟩
    have h1 := congrFun (arrow_eq (ha.comp hg) (hb.comp hg')) q.2
    simp only [comp_apply] at h1 ⊢
    rw [h, h1, h']

instance setoid : Setoid (Σ j, (𝒟.D j).carrier) := ⟨𝒟.Rel, 𝒟.rel_equivalence⟩

/-- **The inductive limit**, as a topological space: the quotient of the disjoint union. -/
def Limit : Type (max w v) := Quotient 𝒟.setoid

instance : TopologicalSpace 𝒟.Limit := inferInstanceAs (TopologicalSpace (Quotient 𝒟.setoid))

/-- The canonical maps. -/
def ι (j : J) (x : (𝒟.D j).carrier) : 𝒟.Limit := Quotient.mk 𝒟.setoid ⟨j, x⟩

variable {𝒟} {i j k : J}

theorem ι_eq_iff {x : (𝒟.D i).carrier} {y : (𝒟.D j).carrier} : 𝒟.ι i x = 𝒟.ι j y ↔ 𝒟.Rel ⟨i, x⟩ ⟨j, y⟩ := Quotient.eq (r := 𝒟.setoid)

theorem ι_comp {f : (𝒟.D i).carrier → (𝒟.D k).carrier} (hf : (𝒟.D i).Arrow (𝒟.D k) f) (x : (𝒟.D i).carrier) : 𝒟.ι k (f x) = 𝒟.ι i x :=
  ι_eq_iff.2 ⟨k, id, f, .id, hf, rfl⟩

theorem ι_injective (j : J) : Injective (𝒟.ι j) := fun _ _ h ↦ (ι_eq_iff.1 h).eq (f := id) (g := id) .id .id

theorem exists_ι (z : 𝒟.Limit) : ∃ j x, 𝒟.ι j x = z := by
  obtain ⟨⟨j, x⟩, rfl⟩ := Quotient.exists_rep z
  exact ⟨j, x, rfl⟩

/-- **Two points of a directed union lie in one piece.** -/
theorem exists_ι₂ (z z' : 𝒟.Limit) : ∃ k x x', 𝒟.ι k x = z ∧ 𝒟.ι k x' = z' := by
  obtain ⟨i, x, rfl⟩ := exists_ι z
  obtain ⟨j, y, rfl⟩ := exists_ι z'
  obtain ⟨k, f, g, hf, hg⟩ := 𝒟.directed i j
  exact ⟨k, f x, g y, ι_comp hf x, ι_comp hg y⟩

theorem continuous_ι (j : J) : Continuous (𝒟.ι j) := continuous_quot_mk.comp continuous_sigmaMk

theorem isOpenEmbedding_ι (j : J) : IsOpenEmbedding (𝒟.ι j) := by
  refine .of_continuous_injective_isOpenMap (continuous_ι j) (ι_injective j) fun U hU ↦ ?_
  refine isOpen_coinduced.2 (isOpen_sigma_iff.2 fun i ↦ ?_)
  obtain ⟨k, f, g, hf, hg⟩ := 𝒟.directed i j
  have h : Sigma.mk i ⁻¹' (Quot.mk _ ⁻¹' (𝒟.ι j '' U)) = f ⁻¹' (g '' U) := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨y, hy, ((ι_eq_iff (x := y) (y := x)).1 hxy).eq hg hf⟩
    · rintro ⟨y, hy, hxy⟩
      exact ⟨y, hy, (ι_eq_iff (x := y) (y := x)).2 ⟨k, g, f, hg, hf, hxy⟩⟩
  exact h ▸ (hg.isOpenEmbedding.isOpenMap U hU).preimage hf.isOpenEmbedding.continuous

/-- **The universal property, for maps to any topological space.** -/
theorem existsUnique_desc {Y : Type y} [TopologicalSpace Y] (φ : ∀ j, (𝒟.D j).carrier → Y) (hφ : ∀ j, Continuous (φ j))
    (hc : ∀ i j f, (𝒟.D i).Arrow (𝒟.D j) f → φ j ∘ f = φ i) : ∃! Φ : 𝒟.Limit → Y, Continuous Φ ∧ ∀ j, Φ ∘ 𝒟.ι j = φ j := by
  let Φ : 𝒟.Limit → Y := Quotient.lift (s := 𝒟.setoid) (fun p ↦ φ p.1 p.2) (by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, f, g, hf, hg, h⟩
    have h1 := congrFun (hc _ _ f hf) x
    have h2 := congrFun (hc _ _ g hg) y
    simp only [comp_apply] at h1 h2 h ⊢
    rw [← h1, ← h2, h])
  refine ⟨Φ, ⟨continuous_quot_lift _ (continuous_sigma hφ), fun j ↦ rfl⟩, fun Ψ hΨ ↦ funext fun z ↦ ?_⟩
  obtain ⟨j, x, rfl⟩ := exists_ι z
  exact congrFun (hΨ.2 j) x

/-- **The limit is Hausdorff**, directly from « directed ». -/
instance t2Space : T2Space 𝒟.Limit := ⟨fun z z' hz ↦ by
  obtain ⟨k, x, x', rfl, rfl⟩ := exists_ι₂ z z'
  obtain ⟨U, V, hU, hV, hx, hx', hd⟩ := t2_separation (fun h : x = x' ↦ hz (h ▸ rfl))
  have he := isOpenEmbedding_ι (𝒟 := 𝒟) k
  exact ⟨_, _, he.isOpenMap U hU, he.isOpenMap V hV, mem_image_of_mem _ hx, mem_image_of_mem _ hx', (disjoint_image_iff he.injective).2 hd⟩⟩

/-- The map `M₀ → M̄₀`, through any member. -/
theorem ι_emb (i j : J) : 𝒟.ι i ∘ (𝒟.D i).emb = 𝒟.ι j ∘ (𝒟.D j).emb := by
  obtain ⟨k, f, g, hf, hg⟩ := 𝒟.directed i j
  funext x
  have h1 := congrFun hf.1.2 x
  have h2 := congrFun hg.1.2 x
  simp only [comp_apply] at h1 h2 ⊢
  rw [← ι_comp hf, ← ι_comp hg, h1, h2]

variable (𝒟) in
/-- **`M₀ → M̄₀`.** -/
noncomputable def emb : M₀ → 𝒟.Limit := 𝒟.ι 𝒟.nonempty.some ∘ (𝒟.D 𝒟.nonempty.some).emb

theorem ι_comp_emb (j : J) : 𝒟.ι j ∘ (𝒟.D j).emb = 𝒟.emb := ι_emb _ _

instance connectedSpace : ConnectedSpace 𝒟.Limit := by
  haveI := 𝒟.base.connected
  obtain ⟨m⟩ : Nonempty M₀ := inferInstance
  refine connectedSpace_iff_univ.2 ⟨⟨𝒟.emb m, trivial⟩, isPreconnected_of_forall (𝒟.emb m) fun z _ ↦ ?_⟩
  obtain ⟨j, x, rfl⟩ := exists_ι z
  exact ⟨range (𝒟.ι j), subset_univ _, ⟨(𝒟.D j).emb m, congrFun (ι_comp_emb j) m⟩, mem_range_self x, isPreconnected_range (continuous_ι j)⟩

end DirectedSystem

end SingularCBG

end Causal
