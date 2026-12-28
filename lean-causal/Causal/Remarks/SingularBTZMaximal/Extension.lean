import Causal.Remarks.SingularCBG

/-!
# BTZ-extensions of singular flat spacetimes, and the angles of an extension

Programme target `T-loc-singular-btz-cauchy-maximal` (layer 3). No label is marked. The words are those of the author's arXiv
1605.05530, `BTZ_HAL_1.tex`:

> Let `M₁, M₂` be two globally hyperbolic `E_A` manifolds and `φ : M₁ → M₂` a morphism of `E_A`-structure. If `φ` is injective and the
> complement of its image in `M₂` is a union (possibly empty) of BTZ lines then `φ` is a BTZ-embedding and `M₂` is a BTZ-extension of
> `M₁`. (l.1252–1255)

> we mean that a spacetime is BTZ-maximal if any BTZ-extension is surjective (l.1301)

« A union of BTZ lines » is read as in the published version, « the complement of the image of `ι` only contains singular points of type
`E_0` » (arXiv 2108.12631, `BTZ_1.tex:325`). With whole lines only, the uniqueness of the maximal BTZ-extension (l.1297) would fail, by hand:
`E₀`, and `E₀` without the half line `{r = 0, τ ≤ 0}`, would be two maximal ones of `Reg(E₀)`, the first adding half a line to the second.

* `IsMassBTZEmbedding C D φ`, `BTZExtension C₀`: the definitions. The target is Hausdorff and second countable (l.742). It is not asked
  connected: it is, when `M₀` is (`BTZExtension.connected`), so it is a singular flat spacetime (`BTZExtension.isMassSpacetime`).
* `IsCauchyMaximalIn A C`, `IsBTZMaximalIn A C`: every Cauchy extension, or BTZ-extension, that is an `E_A`-manifold is onto.
* **The angles.** `CauchyExtension.massCovered`: a Cauchy extension of an `E_A`-manifold is one, since each singular line of the
  extension meets the Cauchy surface. `BTZExtension.massCovered`: so is a BTZ-extension, if `0 ∈ A`. Hence, for an `E_A`-spacetime,
  « maximal among the `E_A`-manifolds » is « maximal among all singular flat spacetimes »: `isCauchyMaximalIn_iff`, and
  `isBTZMaximalIn_iff` if `0 ∈ A`. If `0 ∉ A`, every `E_A`-manifold is BTZ-maximal among the `E_A`-manifolds (`isBTZMaximalIn_of_notMem`).
* `BTZExtension.exists_copy`, `IsCauchyMaximalIn.univ`, `IsBTZMaximalIn.univ`: the universe of the extensions does not matter.

## SCOPE (disclosed)

* « Globally hyperbolic » is `GloballyHyperbolic` (causal, compact diamonds), as in ETT and in `CauchyExtension`. For the paper it is « has
  a Cauchy surface » (l.869), and the two are equivalent by a theorem it cites (l.885). The first gives the second
  (`SingularRowsGeroch.geroch_sing_i_imp_iii`); the converse is not in the strict library, and is proved in the scaffold, on files that wait on
  OQ-202 (`CausalScaffold.SingularBTZMaximalPaper`).
* Second countable is asked of a BTZ-extension because the paper asks it of every `E_A`-manifold (l.742). It follows from the rest:
  `IsMassBTZEmbedding.secondCountable` (`Causal.Remarks.SingularBTZExists`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral

namespace SingularCBG

universe u v w z

section Morphism

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {φ : M → N} {A : Set ℝ}
  {C : Causality M} {D : Causality N}

/-- **A BTZ-embedding** (`BTZ_HAL_1.tex:1252`): between globally hyperbolic spacetimes, an injective a.e. morphism whose image misses
BTZ points only. -/
structure IsMassBTZEmbedding (C : Causality M) (D : Causality N) (φ : M → N) : Prop where
  globallyHyperbolic_source : C.GloballyHyperbolic
  globallyHyperbolic_target : D.GloballyHyperbolic
  isAEMorphism : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ
  injective : Injective φ
  compl_range_subset : (range φ)ᶜ ⊆ SFALocal.sing N 0

/-- An injective a.e. morphism keeps the type of a point. -/
theorem mem_sing_iff_of_injective (hM : MassCovered M (Ici 0)) (hN : MassCovered N (Ici 0))
    (hφ : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ) (hinj : Injective φ) (x : M) (α : ℝ) :
    x ∈ SFALocal.sing M α ↔ φ x ∈ SFALocal.sing N α :=
  (isMorOn_top_of_injective hM hN hφ hinj).mem_sing_iff (x := x) trivial α

/-- The angles of `M` are among those of a manifold in which `M` embeds. -/
theorem massCovered_of_injective (hM : MassCovered M (Ici 0)) (hN : MassCovered N A) (hφ : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ)
    (hinj : Injective φ) : MassCovered M A := by
  refine massCovered_iff.2 ⟨massCovered_Ici.1 hM, fun α ⟨x, hx⟩ ↦ (massCovered_iff.1 hN).2 α ⟨φ x, ?_⟩⟩
  exact (mem_sing_iff_of_injective hM (massCovered_Ici.2 hN.massACovered) hφ hinj x α).1 hx

/-- The BTZ locus has empty interior. -/
theorem dense_compl_sing_zero [T2Space N] [SecondCountableTopology N] (hC : IsoChartsCoverDEC25 (Flat.isom 2) D (minkowski 2) massAModelCausality) :
    Dense (SFALocal.sing N 0)ᶜ :=
  interior_eq_empty_iff_dense_compl.1 ((SFAManifolds.singularFlatAxioms D.absolutelyMinimal hC).interior_sing 0 le_rfl)

end Morphism

/-! ### The angles of a Cauchy extension -/

section Angles

variable {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {D : Causality N}

/-- **A singular line meets every Cauchy surface**, at a point of the same type. -/
theorem exists_mem_sing_of_isCauchySurface [T2Space N] [SecondCountableTopology N]
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) D (minkowski 2) massAModelCausality) {S : Set N} (hS : D.IsCauchySurface S) {α : ℝ}
    (h : (SFALocal.sing N α).Nonempty) : (S ∩ SFALocal.sing N α).Nonempty := by
  obtain ⟨p, hp⟩ := h
  have hax := SFAManifolds.singularFlatAxioms D.absolutelyMinimal hC
  have hα : 0 ≤ α := by
    by_contra h0
    rw [SFALocal.sing_of_neg (not_le.1 h0)] at hp
    exact hp
  obtain ⟨γ, hγ, hr⟩ : ∃ γ : ℝ → N, D.Inextensible ⊤ univ γ ∧ range γ = connectedComponentIn (SFALocal.sing N α) p := by
    rcases hα.eq_or_lt with rfl | h0
    · obtain ⟨γ, -, -, h1, h2⟩ := hax.line p hp
      exact ⟨γ, h1, h2⟩
    · obtain ⟨γ, -, -, h1, -, h2⟩ := hax.massive_line α h0 p hp
      exact ⟨γ, h1, h2⟩
  obtain ⟨x, ⟨⟨t, -, rfl⟩, hx⟩, -⟩ := hS _ _ hγ
  exact ⟨_, hx, connectedComponentIn_subset _ _ (hr ▸ mem_range_self t)⟩

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀} {A : Set ℝ}

/-- **A Cauchy extension has no new angle.** -/
theorem CauchyExtension.massCovered (E : CauchyExtension.{u, v} C₀) (h₀ : IsMassSpacetime A C₀) : MassCovered E.carrier A := by
  have h₀' := (isMassSpacetime_iff_sing.1 h₀).1
  have hE := E.isMassSpacetime h₀'
  haveI := hE.secondCountable
  refine massCovered_iff.2 ⟨massCovered_Ici.1 E.covered, fun α hα ↦ ?_⟩
  obtain ⟨S, -, hS⟩ := E.isCauchy.exists_cauchy
  obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := exists_mem_sing_of_isCauchySurface hE.isoChartsCover hS hα
  exact (isMassSpacetime_iff_sing.1 h₀).2 α
    ⟨x, (mem_sing_iff_of_injective h₀'.covered E.covered E.isCauchy.3 E.isCauchy.4 x α).2 hx⟩

end Angles

/-! ### BTZ-extensions -/

/-- **A BTZ-extension of `(M₀, C₀)`**: a Hausdorff, second countable `E_{≥0}`-manifold with the causality of `def:singular_spacetime`, and a
BTZ-embedding of `M₀`. Its carrier is in any universe `v`. That it is connected is not asked, but proved (`BTZExtension.connected`). -/
structure BTZExtension {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] (C₀ : Causality M₀) where
  /-- The manifold. -/
  carrier : Type v
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [sc : SecondCountableTopology carrier]
  [gx : SingularGXStructure (Flat.isom 2) (Minkowski 2) carrier]
  /-- It is an `E_{≥0}`-manifold. -/
  covered : MassCovered carrier (Ici 0)
  /-- Its causality. -/
  causality : Causality carrier
  /-- The causality is that of `def:singular_spacetime`. -/
  causality_eq : causality = atlasCausality covered
  /-- The BTZ-embedding of `M₀`. -/
  emb : M₀ → carrier
  isBTZ : IsMassBTZEmbedding C₀ causality emb

attribute [instance] BTZExtension.top BTZExtension.t2 BTZExtension.sc BTZExtension.gx

namespace BTZExtension

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀} {A : Set ℝ}

theorem isoChartsCover (E : BTZExtension.{u, v} C₀) :
    IsoChartsCoverDEC25 (Flat.isom 2) E.causality (minkowski 2) massAModelCausality :=
  (eq_atlasCausality_iff_isoChartsCover E.covered).1 E.causality_eq

theorem isOpenEmbedding (E : BTZExtension.{u, v} C₀) (h₀ : MassCovered M₀ (Ici 0)) : IsOpenEmbedding E.emb :=
  isOpenEmbedding_of_injective h₀ E.covered E.isBTZ.3 E.isBTZ.4

/-- The image of `M₀` is dense. -/
theorem denseRange (E : BTZExtension.{u, v} C₀) : DenseRange E.emb :=
  (dense_compl_sing_zero E.isoChartsCover).mono fun _ hx ↦ by
    by_contra h; exact hx (E.isBTZ.5 h)

/-- **A BTZ-extension of a connected spacetime is connected.** -/
theorem connected (E : BTZExtension.{u, v} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) : ConnectedSpace E.carrier := by
  haveI := h₀.connected
  have h := (isPreconnected_range (E.isOpenEmbedding h₀.covered).continuous).closure
  rw [E.denseRange.closure_range] at h
  haveI : Nonempty E.carrier := (inferInstance : Nonempty M₀).map E.emb
  exact { isPreconnected_univ := h, toNonempty := inferInstance }

/-- **A BTZ-extension is a singular flat spacetime.** -/
theorem isMassSpacetime (E : BTZExtension.{u, v} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) : IsMassSpacetime (Ici 0) E.causality :=
  ⟨E.connected h₀, inferInstance, inferInstance, E.covered, E.causality_eq⟩

/-- **A BTZ-extension has no new angle, but `0`.** -/
theorem massCovered (E : BTZExtension.{u, v} C₀) (h₀ : MassCovered M₀ A) (h0 : (0 : ℝ) ∈ A) : MassCovered E.carrier A := by
  have h₀' : MassCovered M₀ (Ici 0) := massCovered_Ici.2 h₀.massACovered
  refine massCovered_iff.2 ⟨massCovered_Ici.1 E.covered, fun α ⟨y, hy⟩ ↦ ?_⟩
  by_cases hr : y ∈ range E.emb
  · obtain ⟨x, rfl⟩ := hr
    exact (massCovered_iff.1 h₀).2 α ⟨x, (mem_sing_iff_of_injective h₀' E.covered E.isBTZ.3 E.isBTZ.4 x α).2 hy⟩
  · obtain ⟨o, e, he, hye⟩ := massCovered_Ici.1 E.covered y (SFALocal.sing_subset α hy)
    have hs := SFALocal.sing_subset α hy
    rw [← (SFALocal.mem_sing_iff_of_mem_source he hye hs α).1 hy, (SFALocal.mem_sing_iff_of_mem_source he hye hs 0).1 (E.isBTZ.5 hr)]
    exact h0

/-- **Universes**: every BTZ-extension is isomorphic to one whose carrier is in any given universe. -/
theorem exists_copy (E : BTZExtension.{u, v} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) :
    ∃ (E' : BTZExtension.{u, w} C₀) (e : E.carrier ≃ₜ E'.carrier), IsAEMorphism (Flat.isom 2) (Minkowski 2) e ∧
      IsAEMorphism (Flat.isom 2) (Minkowski 2) e.symm ∧ e ∘ E.emb = E'.emb := by
  have hE := E.isMassSpacetime h₀
  obtain ⟨K, e, he, he'⟩ := (CauchyExtension.self hE E.isBTZ.2).exists_copy.{v, v, w} hE
  haveI := K.secondCountable hE
  have hKe : ⇑e = K.emb := he.2
  haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 h₀.covered)
  refine ⟨{ carrier := K.carrier, covered := K.covered, causality := K.causality, causality_eq := K.causality_eq, emb := e ∘ E.emb
            isBTZ := ⟨E.isBTZ.1, K.isCauchy.2, he.1.comp E.isBTZ.3, e.injective.comp E.isBTZ.4, fun y hy ↦ ?_⟩ }, e, he.1, he'.1, rfl⟩
  have h1 : e.symm y ∉ range E.emb := fun ⟨x, hx⟩ ↦ hy ⟨x, by rw [comp_apply, hx]; exact e.apply_symm_apply y⟩
  exact (mem_sing_iff_of_injective K.covered E.covered he'.1 e.symm.injective y 0).2 (E.isBTZ.5 h1)

/-- **`M₀` as a BTZ-extension of itself.** -/
def self (h₀ : IsMassSpacetime (Ici 0) C₀) (hG : C₀.GloballyHyperbolic) : BTZExtension.{u, u} C₀ :=
  haveI := h₀.t2; haveI := h₀.secondCountable
  { carrier := M₀, covered := h₀.covered, causality := C₀, causality_eq := h₀.causality_eq, emb := id
    isBTZ := ⟨hG, hG, isAEMorphism_id, injective_id, by rw [range_id, compl_univ]; exact empty_subset _⟩ }

end BTZExtension

/-! ### Maximal among the `E_A`-manifolds -/

section Maximal

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M} {A : Set ℝ}

/-- **Cauchy-maximal among the `E_A`-manifolds** (`BTZ_HAL_1.tex:946`, `:959`): every Cauchy extension that is an `E_A`-manifold is onto. -/
def IsCauchyMaximalIn (A : Set ℝ) (C : Causality M) : Prop :=
  ∀ F : CauchyExtension.{u, z} C, MassCovered F.carrier A → Surjective F.emb

/-- **BTZ-maximal among the `E_A`-manifolds** (`BTZ_HAL_1.tex:1301`): every BTZ-extension that is an `E_A`-manifold is onto. -/
def IsBTZMaximalIn (A : Set ℝ) (C : Causality M) : Prop :=
  ∀ F : BTZExtension.{u, z} C, MassCovered F.carrier A → Surjective F.emb

/-- The universe of the extensions does not matter. -/
theorem IsCauchyMaximalIn.univ (h : IsCauchyMaximalIn.{u, z} A C) (hM : IsMassSpacetime (Ici 0) C) : IsCauchyMaximalIn.{u, w} A C := fun F hF ↦ by
  obtain ⟨F', e, he, he'⟩ := F.exists_copy.{u, w, z} hM
  have := h F' (massCovered_of_injective F'.covered hF he'.1 e.symm.injective)
  rw [← he.2] at this
  intro y
  obtain ⟨x, hx⟩ := this (e y)
  exact ⟨x, e.injective hx⟩

theorem IsBTZMaximalIn.univ (h : IsBTZMaximalIn.{u, z} A C) (hM : IsMassSpacetime (Ici 0) C) : IsBTZMaximalIn.{u, w} A C := fun F hF ↦ by
  obtain ⟨F', e, -, he', hc⟩ := F.exists_copy.{u, w, z} hM
  have := h F' (massCovered_of_injective F'.covered hF he' e.symm.injective)
  rw [← hc] at this
  intro y
  obtain ⟨x, hx⟩ := this (e y)
  exact ⟨x, e.injective hx⟩

/-- **For an `E_A`-spacetime, Cauchy-maximal among the `E_A`-manifolds is Cauchy-maximal.** -/
theorem isCauchyMaximalIn_iff (hM : IsMassSpacetime A C) : IsCauchyMaximalIn.{u, z} A C ↔ IsCauchyMaximalIn.{u, z} (Ici 0) C :=
  ⟨fun h F _ ↦ h F (F.massCovered hM), fun h F _ ↦ h F F.covered⟩

/-- **For an `E_A`-spacetime with `0 ∈ A`, BTZ-maximal among the `E_A`-manifolds is BTZ-maximal.** -/
theorem isBTZMaximalIn_iff (hM : MassCovered M A) (h0 : (0 : ℝ) ∈ A) : IsBTZMaximalIn.{u, z} A C ↔ IsBTZMaximalIn.{u, z} (Ici 0) C :=
  ⟨fun h F _ ↦ h F (F.massCovered hM h0), fun h F _ ↦ h F F.covered⟩

/-- If `0 ∉ A` there is no BTZ point to add. -/
theorem isBTZMaximalIn_of_notMem (h0 : (0 : ℝ) ∉ A) : IsBTZMaximalIn.{u, z} A C := fun F hF y ↦ by
  by_contra hy
  exact h0 ((massCovered_iff.1 hF).2 0 ⟨y, F.isBTZ.5 hy⟩)

/-- The maximal Cauchy extensions of `theo:CBG` are the Cauchy extensions that are Cauchy-maximal. -/
theorem CauchyExtension.isMaximal_iff_isCauchyMaximalIn (E : CauchyExtension.{u, v} C) (hM : IsMassSpacetime (Ici 0) C) :
    E.IsMaximal.{u, v, z} ↔ IsCauchyMaximalIn.{v, z} (Ici 0) E.causality :=
  (CauchyExtension.isMaximal_iff_forall_surjective hM).trans ⟨fun h F _ ↦ h F, fun h F ↦ h F F.covered⟩

/-- **A maximal BTZ-extension of `M`, tested over `M`, is a BTZ-extension that is BTZ-maximal**: the two readings of « the maximal
BTZ-extension of `M` ». A morphism over `M` is only asked to be an a.e. morphism. -/
theorem BTZExtension.forall_bijective_iff_isBTZMaximalIn (E : BTZExtension.{u, v} C) (hM : IsMassSpacetime (Ici 0) C) :
    (∀ (F : BTZExtension.{u, z} C) (f : E.carrier → F.carrier), IsAEMorphism (Flat.isom 2) (Minkowski 2) f → f ∘ E.emb = F.emb →
      Bijective f) ↔ IsBTZMaximalIn.{v, z} (Ici 0) E.causality := by
  constructor
  · intro h F _
    haveI := locallyConnectedSpace_of_covered (massCovered_Ici.1 hM.covered)
    refine (h { carrier := F.carrier, covered := F.covered, causality := F.causality, causality_eq := F.causality_eq, emb := F.emb ∘ E.emb
                isBTZ := ⟨E.isBTZ.1, F.isBTZ.2, F.isBTZ.3.comp E.isBTZ.3, F.isBTZ.4.comp E.isBTZ.4, fun y hy ↦ ?_⟩ } F.emb F.isBTZ.3 rfl).2
    by_cases hr : y ∈ range F.emb
    · obtain ⟨x, rfl⟩ := hr
      exact (mem_sing_iff_of_injective E.covered F.covered F.isBTZ.3 F.isBTZ.4 x 0).1
        (E.isBTZ.5 fun ⟨w, hw⟩ ↦ hy ⟨w, by rw [comp_apply, hw]⟩)
    · exact F.isBTZ.5 hr
  · intro h F f hf hc
    have hfo : IsOpenMap f := BranchedOpen.isOpenMap_of_isAEMorphism (massCovered_Ici.1 E.covered) (massCovered_Ici.1 F.covered) hf
    have hEo := E.isOpenEmbedding hM.covered
    -- `f` is injective, being so on a dense open set
    have hinj : Injective f := by
      intro x y hxy
      by_contra hne
      obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := t2_separation hne
      have hfc : Continuous f := IsAEMorphismOf.continuous hf
      have hO : IsOpen (f '' U ∩ f '' V) := (hfo U hU).inter (hfo V hV)
      -- a point of `f(U ∩ M) ∩ f(V)`, then one of `f(U ∩ M) ∩ f(V ∩ M)`
      obtain ⟨a, ⟨haU, haV⟩, haM⟩ := E.denseRange.inter_open_nonempty _ (hU.inter ((hfo V hV).preimage hfc))
        ⟨x, hxU, show f x ∈ f '' V from ⟨y, hyV, hxy.symm⟩⟩
      obtain ⟨b, hbV, hba⟩ := haV
      obtain ⟨b', ⟨hbV', hb'⟩, hbM⟩ := E.denseRange.inter_open_nonempty _
        (hV.inter ((hfo _ (hU.inter hEo.isOpen_range)).preimage hfc)) ⟨b, hbV, show f b ∈ f '' _ from ⟨a, ⟨haU, haM⟩, hba.symm⟩⟩
      obtain ⟨a', ⟨haU', m, rfl⟩, ha'⟩ := hb'
      obtain ⟨m', rfl⟩ := hbM
      have h1 : F.emb m = F.emb m' := by rw [← hc]; exact ha'
      exact disjoint_left.1 hd haU' (F.isBTZ.4 h1 ▸ hbV')
    refine ⟨hinj, h { carrier := F.carrier, covered := F.covered, causality := F.causality, causality_eq := F.causality_eq, emb := f
                      isBTZ := ⟨E.isBTZ.2, F.isBTZ.2, hf, hinj, fun y hy ↦ F.isBTZ.5 fun ⟨x, hx⟩ ↦ hy ⟨E.emb x, ?_⟩⟩ } F.covered⟩
    rw [← hx, ← hc]; rfl

end Maximal

end SingularCBG

end Causal
