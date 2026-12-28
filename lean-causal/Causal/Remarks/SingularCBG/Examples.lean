import Causal.Remarks.SingularCBG
import Causal.Remarks.SingularSplit
import Causal.Remarks.SingularSmoothTime.Models
import Causal.Remarks.SingularRowsCauchyExt

/-!
# Cauchy extensions that are not onto, at a BTZ line and at a massive line

Programme target `T-loc-singular-cbg` (layer 3), instances of `theo:CBG`. No label of ETT is certified.

* `exists_time`: a globally hyperbolic singular flat spacetime `N` has a function `T`, continuous, strictly increasing along `≤`, whose levels are Cauchy surfaces, and whose sets `{T < a}` are connected.
* **`exists_not_surjective`**: around every point `x` of `N` there is a proper open set `W = {T < a}` which is a globally hyperbolic singular flat spacetime, with `N` as a Cauchy extension. So **the maximal extension of `W` is larger than `W`**.
  The point `x` has in `W` the type it has in `N`. `exists_not_surjective_of_isCompact`: the same around a compact set.
* `not_surjective_of_isUniversal`: that the maximal extension is larger. `exists_not_surjective_model`: in a model, around a point of its singular line: a BTZ point in `E₀`, a massive point in `E_κ`, `κ > 0`, `κ ≠ 2π`.

## SCOPE (disclosed)

* The examples are in the universe `0`, that of the models.
* A globally hyperbolic spacetime with a massive line and BTZ lines is in `Causal.Remarks.SingularTwoLines`, with a Cauchy extension that is not onto (`TwoLines.exists_not_surjective_two_lines`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral

namespace SingularCBG

variable {N : Type} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {C : Causality N}

/-- A Cauchy time function whose sets `{T < a}` are connected. -/
theorem exists_time (h : IsMassSpacetime (Ici 0) C) (hG : C.GloballyHyperbolic) :
    ∃ T : N → ℝ, Continuous T ∧ (∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) ∧ (∀ a, C.IsCauchySurface (T ⁻¹' {a})) ∧ Surjective T ∧
      ∀ a, IsConnected {x | T x < a} := by
  haveI := h.t2; haveI := h.secondCountable; haveI := h.connected
  obtain ⟨T, h1, h2, h3, -, h4, h5⟩ := SingularSmoothTime.exists_smooth_cauchyTimeFunction h.isoChartsCover hG
  obtain ⟨-, φ, -, -, -, -, -, -, h6⟩ := SingularSplit.exists_smooth_splitting_along h.isoChartsCover hG.1 T h1 h2 h4 h5
  have h6' : ∀ a, ∃ ψ : (T ⁻¹' {a} : Set N) × ℝ ≃ₜ N, ∀ x t, T (ψ (x, t)) = a + t := fun a ↦ by
    obtain ⟨hS, ψ, -, h7, -⟩ := h6 a
    letI := SingularSmooth.smoothStructure (SFALocal.massACovered_of_isoChartsCover h.isoChartsCover) SingularSmooth.AxisChange.refl
    letI := SmoothSplit.levelStructure hS
    exact ⟨ψ.toHomeomorph, h7⟩
  refine ⟨T, h4.1.continuous, h3, h5, fun a ↦ ?_, fun a ↦ ?_⟩ <;> obtain ⟨ψ, h7⟩ := h6' a
  · obtain ⟨q⟩ : Nonempty ((T ⁻¹' {a} : Set N) × ℝ) := (inferInstance : Nonempty N).map ψ.symm
    exact ⟨q.1, q.1.2⟩
  · haveI : ConnectedSpace ((T ⁻¹' {a} : Set N) × ℝ) := ψ.symm.surjective.connectedSpace ψ.symm.continuous
    haveI : ConnectedSpace (T ⁻¹' {a} : Set N) := (Prod.fst_surjective (β := ℝ)).connectedSpace continuous_fst
    have h8 : {x | T x < a} = ψ '' (univ ×ˢ Iio 0) := by
      ext y
      constructor
      · intro hy
        obtain ⟨⟨x, t⟩, rfl⟩ := ψ.surjective y
        have h9 : T (ψ (x, t)) = a + t := h7 x t
        have hy' : T (ψ (x, t)) < a := hy
        exact ⟨(x, t), ⟨trivial, show t < 0 by linarith⟩, rfl⟩
      · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
        have h9 : T (ψ (x, t)) = a + t := h7 x t
        have ht' : t < 0 := ht
        change T (ψ (x, t)) < a
        linarith
    rw [h8]
    exact (isConnected_univ.prod isConnected_Iio).image _ ψ.continuous.continuousOn

/-- **A Cauchy extension that is not onto, around any compact set** `K`: `K` is in a proper open set `W` of `N`, itself a globally hyperbolic singular flat spacetime, of which `N` is a Cauchy extension by the inclusion. -/
theorem exists_not_surjective_of_isCompact (h : IsMassSpacetime (Ici 0) C) (hG : C.GloballyHyperbolic) {K : Set N} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ W : Opens N, K ⊆ W ∧ W ≠ ⊤ ∧ IsMassSpacetime (Ici 0) (GluedCausality.onOpen C W) ∧
      IsMassCauchyEmbedding (GluedCausality.onOpen C W) C (Subtype.val : W → N) := by
  haveI := h.t2; haveI := h.secondCountable
  obtain ⟨T, hTc, hTs, hlev, hsurj, hconn⟩ := exists_time h hG
  obtain ⟨x, -, hx⟩ := hK.exists_isMaxOn hne hTc.continuousOn
  let W : Opens N := ⟨{y | T y < T x + 1}, isOpen_lt hTc continuous_const⟩
  haveI : ConnectedSpace W := isConnected_iff_connectedSpace.1 (hconn (T x + 1))
  have hW := h.onOpen W
  have hac : C.CausallyArcConnected := h.singularFlatSpacetime.causallyArcConnected
  have hpast : ∀ y z, y ∈ W → C.le ⊤ z y → z ∈ W := fun y z hy hzy ↦ by
    rcases eq_or_ne z y with rfl | hne
    · exact hy
    · exact (hTs z y hzy hne).trans hy
  have himg : imageOpens (⊤ : Opens W) = W := by
    apply SetLike.coe_injective
    change (Subtype.val : W → N) '' ((⊤ : Opens W) : Set W) = W
    rw [Opens.coe_top, image_univ, Subtype.range_coe]
  have hle : ∀ y z : W, (GluedCausality.onOpen C W).le ⊤ y z ↔ C.le ⊤ y z := fun y z ↦ by
    change C.le (imageOpens ⊤) y z ↔ _
    rw [himg]
    exact Causality.le_iff_le_top_of_isPast hac hpast z.2
  -- `W` is globally hyperbolic
  have hGW : (GluedCausality.onOpen C W).GloballyHyperbolic := by
    refine ⟨fun y z h1 h2 ↦ Subtype.ext (hG.1 ((hle _ _).1 h1) ((hle _ _).1 h2)), fun p q ↦ ?_⟩
    have hd : (GluedCausality.onOpen C W).diamond ⊤ p q = Subtype.val ⁻¹' (C.diamond ⊤ (p : N) q) := by
      ext z; simp only [mem_preimage, Causality.mem_diamond, hle]
    have hsub : C.diamond ⊤ (p : N) q ⊆ W := fun z hz ↦ hpast q z q.2 (Causality.mem_diamond.1 hz).2
    rw [hd, Subtype.isCompact_iff, SingularRowsCauchyExt.image_val_preimage hsub]
    exact hG.2 p q
  have hval : IsAEMorphism (Flat.isom 2) (Minkowski 2) (Subtype.val : W → N) := isAEMorphism_opensSingular_val W
  have hE := isEMorphism_of_injective hW.covered h.covered hW.causality_eq h.causality_eq hval Subtype.val_injective
  have hlW : T ⁻¹' {T x} ⊆ W := fun y hy ↦ by
    have hy' : T y = T x := hy
    change T y < T x + 1; linarith
  refine ⟨W, fun y hy ↦ lt_of_le_of_lt (hx hy) (lt_add_one (T x)), fun ht ↦ ?_, hW, hGW, hG, hval, Subtype.val_injective, Subtype.val ⁻¹' (T ⁻¹' {T x}), ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hsurj (T x + 1)
    have h1 : y ∈ W := ht ▸ trivial
    exact lt_irrefl _ (hy ▸ (show T y < T x + 1 from h1))
  · refine (IsEMorphismOn.isCauchySurfaceOn_image_iff hE Subtype.val_injective.injOn le_rfl (U := W) ?_ (fun _ _ ↦ trivial)).2 ?_
    · rw [Opens.coe_top, image_univ, Subtype.range_coe]
    · rw [SingularRowsCauchyExt.image_val_preimage hlW]
      exact Causality.isCauchySurfaceOn_of_isPast hac hG.1 hTc hTs hpast hlW (hlev _)
  · rw [SingularRowsCauchyExt.image_val_preimage hlW]; exact hlev _

/-- **The same around any point.** -/
theorem exists_not_surjective (h : IsMassSpacetime (Ici 0) C) (hG : C.GloballyHyperbolic) (x : N) :
    ∃ W : Opens N, x ∈ W ∧ W ≠ ⊤ ∧ IsMassSpacetime (Ici 0) (GluedCausality.onOpen C W) ∧
      IsMassCauchyEmbedding (GluedCausality.onOpen C W) C (Subtype.val : W → N) :=
  (exists_not_surjective_of_isCompact h hG isCompact_singleton (singleton_nonempty x)).imp fun _ hW ↦ ⟨hW.1 rfl, hW.2⟩

/-- **So `theo:CBG` says something**: a proper `W` as above is not its own maximal Cauchy extension. -/
theorem not_surjective_of_isUniversal (h : IsMassSpacetime (Ici 0) C) {W : Opens N} (hWne : W ≠ ⊤) (hW : IsMassSpacetime (Ici 0) (GluedCausality.onOpen C W))
    (he : IsMassCauchyEmbedding (GluedCausality.onOpen C W) C (Subtype.val : W → N)) {E : CauchyExtension.{0, 0} (GluedCausality.onOpen C W)}
    (hE : E.IsUniversal.{0, 0, 0}) : ¬ Surjective E.emb := by
  haveI := h.t2; haveI := h.connected
  let F : CauchyExtension.{0, 0} (GluedCausality.onOpen C W) :=
    { carrier := N, covered := h.covered, causality := C, causality_eq := h.causality_eq, emb := Subtype.val, isCauchy := he }
  obtain ⟨f, hf, -⟩ := hE F
  intro hs
  refine hWne (SetLike.coe_injective (eq_univ_of_forall fun y ↦ ?_))
  obtain ⟨w, hw⟩ := hs (f y)
  have h1 : f (w : N) = E.emb w := congrFun hf.2 w
  have h2 : (w : N) = y := hf.injective hW (h1.trans hw)
  exact h2 ▸ w.2

section Models

open MassAModelsInstance

/-- **The models**: around a singular point of a model with a singular line, a proper globally hyperbolic `W`, where the point has the same type. -/
theorem exists_not_surjective_model (o : Option {κ : ℝ // 0 < κ}) {x : MassAModel o} {α : ℝ} (hx : x ∈ SFALocal.sing (MassAModel o) α) :
    ∃ W : Opens (MassAModel o), ∃ hx' : x ∈ W, W ≠ ⊤ ∧ IsMassSpacetime (Ici 0) (GluedCausality.onOpen (massAModelCausality o) W) ∧
      IsMassCauchyEmbedding (GluedCausality.onOpen (massAModelCausality o) W) (massAModelCausality o) (Subtype.val : W → MassAModel o) ∧
      (⟨x, hx'⟩ : W) ∈ SFALocal.sing W α := by
  have h : IsMassSpacetime (Ici 0) (massAModelCausality o) := (isMassSpacetime_model_iff o _).2 (Or.inl (SFALocal.angle_nonneg o))
  obtain ⟨W, h1, h2, h3, h4⟩ := exists_not_surjective h (SingularSmoothTime.massAModel_globallyHyperbolic o) x
  exact ⟨W, h1, h2, h3, h4, ((isMorOn_top_of_injective h3.covered h.covered h4.3 h4.4).mem_sing_iff (x := ⟨x, h1⟩) trivial α).2 hx⟩

end Models

end SingularCBG

end Causal
