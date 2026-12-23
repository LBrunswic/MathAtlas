import Lorentz.PrintedDefinitions.Basic

/-!
# Sbierski's Remark 2.5: isometry classes of developments, and the two notions of common development

Target T-loc-vacuum-definitions (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 2. No label is marked.
Source: Sbierski, arXiv:1309.7591, `papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex:388–399`.

> The diffeomorphism invariance of the Einstein equations implies that if $M$ is a GHD of certain initial data, then so is any
> spacetime that is isometric to $M$. […] Definitions 2.2 and 2.3 also descend to the isometry classes of GHDs, i.e., they do not
> depend on the chosen representative of the isometry class. (Remark 2.5 (1))

> […] given any CGHD $U$ of $M$ and $M'$ in the sense of Definition 2.3, we can isometrically embed $U$ into $M$ by using the isometric
> embedding that is provided by $M$ being an extension of $U$. […] while Definition 2.3 is symmetric in $M$ and $M'$ […], the symmetry is
> broken in Definition 2.4. (Remark 2.5 (2))

* `GHD.IsIsometric M N`: a diffeomorphism that preserves the metric, the time orientation and the embedding of the data; an equivalence
  relation, `GHD.isometrySetoid`.
* `GHD.isGHD_of_isometry`: **a spacetime isometric to a GHD is a GHD of the same data**, its Ricci-flatness included.
* `GHD.isExtension_congr`, `GHD.isCGHD_congr`: **Defs 2.2 and 2.3 do not depend on the representative**.
  `GHD.IsometryClass.IsExtension`, `GHD.IsometryClass.IsCGHD`: the relations on the classes.
* `GHD.IsCGHD.comm`: **Def 2.3 is symmetric**.
* `GHD.IsCGHD.exists_isCGHDIn`: **a CGHD in the sense of 2.3 is, by its embedding in `M`, isometric to one in the sense of 2.4**;
  `GHD.IsCGHDIn.isCGHD`: conversely, 2.4 gives 2.3. `GHD.exists_isCGHD_iff`.
* `GHD.IsExtension.isIsometric`: two developments, each an extension of the other, are isometric.

## Hypothesis checklist

| paper | here |
|---|---|
| « isometric to `M` » | ✓ a diffeomorphism that preserves the metric (footnote of Def 2.2); ⚠ read as in Def 2.2: it also preserves the time orientation and commutes with the embeddings of the data. The paper writes `M` for the triple `(M, g, ι)` (`:379`), which suggests it. Without the last condition Def 2.2 does not descend (`Examples.lean`, `not_descends_without_data`); nor, by hand, without the first |
| « the diffeomorphism invariance of the Einstein equations » | ✓ proved: `Ric = 0` is kept by isometries |

## SCOPE (disclosed)

* **That the isometry class of a GHD is a proper class is not stated**: in type theory `GHD E D` is in the universe above that of the
  spacetimes, but that a class is not in bijection with a set would need many distinct types of one size, and Lean does not decide whether
  two types of the same size are equal.
  So the label of the remark is not marked. Everything else it claims is proved here, but for one sentence, on the
  uniqueness « in the strict meaning »: `GHD.existsUnique_isometryClass_of_ghd` (`Lorentz/VacuumUniqueness/Theorems.lean`), for data that have a development, with
  nothing cited; `VacuumLocalTheory.existsUnique_isometryClass`, for all data, from Theorem 2.6.
* « The symmetry is broken in Def 2.4 » is in the types: `IsCGHDIn M M' U` asks `U : Opens M`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

open Causal.CBG

universe u w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

namespace GHD

variable {D : VacuumData.{u} K} {M M' N N' U U' : GHD E D}

/-! ### Isometries -/

/-- **`M` and `N` are isometric GHDs**: there is an isometry, « a diffeomorphism that preserves the metric » (`Maximal_GHD2.tex:371`), that
preserves the time orientation and the embeddings of the initial data. -/
def IsIsometric (M N : GHD E D) : Prop :=
  ∃ Φ : M.carrier ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N.carrier, M.metric.IsIsometricMap N.metric Φ ∧
    M.orientation.PreservesTimeOrientation N.orientation Φ ∧ Φ ∘ M.emb = N.emb

/-- An isometry of GHDs is a surjective map of Def 2.2. -/
theorem isIsometric_iff : M.IsIsometric N ↔ ∃ ψ, IsExtensionMap M N ψ ∧ Surjective ψ := by
  constructor
  · rintro ⟨Φ, h1, h2, h3⟩
    exact ⟨Φ, ⟨isMorOn_top_iff.2 ⟨Φ.contMDiff, h1, h2⟩, Φ.injective, h3⟩, Φ.surjective⟩
  · rintro ⟨ψ, h, hs⟩
    obtain ⟨Φ, rfl⟩ := h.isMorOn.toIsIsometricOn.exists_diffeomorph (by simp) ⟨h.injective, hs⟩
    exact ⟨Φ, (isMorOn_top_iff.1 h.isMorOn).2.1, (isMorOn_top_iff.1 h.isMorOn).2.2, h.comp_eq⟩

theorem IsIsometric.refl (M : GHD E D) : M.IsIsometric M := isIsometric_iff.2 ⟨id, M.isExtensionMap_id, surjective_id⟩

theorem IsIsometric.trans (h : M.IsIsometric N) (h' : N.IsIsometric N') : M.IsIsometric N' := by
  obtain ⟨ψ, h1, h2⟩ := isIsometric_iff.1 h
  obtain ⟨χ, h3, h4⟩ := isIsometric_iff.1 h'
  exact isIsometric_iff.2 ⟨χ ∘ ψ, h3.comp h1, h4.comp h2⟩

/-- **Two GHDs that are extensions of each other are isometric.** -/
theorem IsExtension.isIsometric (h : N.IsExtension M) (h' : M.IsExtension N) : M.IsIsometric N := by
  obtain ⟨ψ, h1⟩ := h
  obtain ⟨χ, h2⟩ := h'
  have h3 : ψ ∘ χ = id := (h1.comp h2).eq N.isExtensionMap_id
  exact isIsometric_iff.2 ⟨ψ, h1, fun y ↦ ⟨χ y, congrFun h3 y⟩⟩

/-- The inverse of a surjective map of Def 2.2 is one. -/
theorem IsExtensionMap.exists_inverse {ψ : M.carrier → N.carrier} (h : IsExtensionMap M N ψ) (hs : Surjective ψ) :
    ∃ χ, IsExtensionMap N M χ := by
  haveI : Nonempty M.carrier := inferInstance
  have hl : LeftInverse (invFunOn ψ (⊤ : Opens M.carrier)) ψ := fun x ↦
    h.injective.injOn.leftInvOn_invFunOn (show x ∈ ((⊤ : Opens M.carrier) : Set M.carrier) from trivial)
  have hr : RightInverse (invFunOn ψ (⊤ : Opens M.carrier)) ψ := hl.rightInverse_of_surjective hs
  refine ⟨_, (h.isMorOn.inv rfl (by simp) h.injective.injOn).mono (fun y _ ↦ ?_), hr.injective, ?_⟩
  · obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, trivial, rfl⟩
  · rw [← h.comp_eq, ← comp_assoc, hl.comp_eq_id, id_comp]

theorem IsIsometric.isExtension (h : M.IsIsometric N) : N.IsExtension M :=
  let ⟨ψ, h1, _⟩ := isIsometric_iff.1 h; ⟨ψ, h1⟩

theorem IsIsometric.isExtension' (h : M.IsIsometric N) : M.IsExtension N :=
  let ⟨_, h1, h2⟩ := isIsometric_iff.1 h; h1.exists_inverse h2

theorem IsIsometric.symm (h : M.IsIsometric N) : N.IsIsometric M := h.isExtension'.isIsometric h.isExtension

theorem isIsometric_iff_isExtension : M.IsIsometric N ↔ N.IsExtension M ∧ M.IsExtension N :=
  ⟨fun h ↦ ⟨h.isExtension, h.isExtension'⟩, fun h ↦ h.1.isIsometric h.2⟩

/-! ### The diffeomorphism invariance -/

/-- **A spacetime isometric to a GHD is a GHD of the same initial data** (Remark 2.5 (1), `Maximal_GHD2.tex:392`): `N` is a topological space with a smooth
time-oriented Lorentzian structure `t`, and `Φ : M → N` a diffeomorphism that preserves the metric and the time orientation. Then `N` is
Hausdorff and connected, `t` is Ricci-flat, and `(N, t, Φ ∘ ι)` is a GHD of `D`. -/
theorem isGHD_of_isometry (M : GHD E D) {N : Type u} [TopologicalSpace N] (t : LorentzStructure E ∞ ∞ N) :
    letI := t.cs; haveI := t.man1
    ∀ Φ : M.carrier ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N, M.metric.IsIsometricMap t.g Φ → M.orientation.PreservesTimeOrientation t.τ Φ →
      T2Space N ∧ ConnectedSpace N ∧ ∃ ht : t.InClass (fun M _ _ _ g ↦ IsRicciFlat M g),
        IsGHD D.data (E := E) (P := fun M _ _ _ g ↦ IsRicciFlat M g) ⟨t, ht⟩ (Φ ∘ M.emb) := by
  letI := t.cs; haveI := t.man1; haveI := t.man
  intro Φ hΦ hτ
  have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  have h3i : (3 : ℕ∞ω) ≤ ∞ := show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  have hi : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hm : M.orientation.IsMorOn t.τ ∞ ⊤ Φ :=
    ⟨⟨Φ.contMDiff.contMDiffOn, fun x _ ↦ hΦ.val_mfderiv x⟩, fun x _ ↦ hτ x⟩
  haveI : T2Space N := Φ.toHomeomorph.t2Space
  have a := M.isDevelopmentOf
  have hsurj : ((⊤ : Opens N) : Set N) = Φ '' ((⊤ : Opens M.carrier) : Set M.carrier) := by
    rw [Opens.coe_top, Opens.coe_top, image_univ]; exact Φ.surjective.range_eq.symm
  have hι : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ (Φ ∘ M.emb) := Φ.contMDiff.comp a.contMDiff
  have hd : ∀ x (v : TangentSpace 𝓘(ℝ, K) x), mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) (Φ ∘ M.emb) x v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (M.emb x) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) M.emb x v) := fun x v ↦ by
    rw [mfderiv_comp x (Φ.contMDiff.mdifferentiable hi _) (a.contMDiff.mdifferentiable hi _)]; rfl
  have hs : t.g.IsSpacelikeHypersurface K (Φ ∘ M.emb) := by
    refine ⟨hι.of_le (by simp), Φ.injective.comp a.isEmbedding.injective, M.finrank_add_one, fun x v hv ↦ ?_⟩
    rw [hd]
    exact (hΦ.val_mfderiv _ _ _).symm ▸ a.isSpacelikeHypersurface.val_pos x v hv
  have hdev : t.τ.IsDevelopmentOf K ⊤ (Φ ∘ M.emb) := by
    refine ⟨hι, Φ.toHomeomorph.isEmbedding.comp a.isEmbedding, hs, subset_univ _, ?_, ?_⟩
    · exact Causal.Causality.globallyHyperbolicOn_top.2
        ((Metric.IsIsometricMap.isCausalIso (e := Φ.toHomeomorph) hΦ rfl hτ).globallyHyperbolic_iff.1 M.globallyHyperbolic)
    · rw [range_comp]
      exact a.isTimelikeCauchyOn.image rfl hi hm Φ.injective.injOn hsurj (subset_univ _)
  have hP : IsRicciFlat N t.g := (isLocalClass_isRicciFlat (E := E) h2i h3i).of_isometry M.metric t.g M.isCkMetric t.isCk Φ hΦ
    M.isRicciFlat
  haveI : IsManifold 𝓘(ℝ, E) 2 N := .of_le h2i
  haveI : IsManifold 𝓘(ℝ, E) 2 M.carrier := .of_le h2i
  haveI : IsManifold 𝓘(ℝ, K) 2 D.carrier := .of_le h2i
  have hdata : ∀ x, a.isSpacelikeHypersurface.SameDataAt M.orientation hs t.τ x := fun x ↦
    a.isSpacelikeHypersurface.sameDataAt_of_isMorOn M.orientation hs t.τ (M.isCkMetric.of_le (by simp)) (t.isCk.of_le (by simp))
      (a.contMDiff.of_le h2i) (hι.of_le h2i) h2i hm trivial .rfl
  exact ⟨inferInstance, Φ.toHomeomorph.surjective.connectedSpace Φ.toHomeomorph.continuous, hP, hdev,
    fun x v w ↦ ((hdata x).induced_eq v w).trans (M.isGHD.induced_eq x v w),
    fun x v w ↦ ((hdata x).second_eq v w).trans (M.isGHD.second_eq x v w)⟩

/-! ### Defs 2.2 and 2.3 descend to the isometry classes -/

/-- **Def 2.2 does not depend on the representatives of the isometry classes.** -/
theorem isExtension_congr (h : M.IsIsometric N) (h' : M'.IsIsometric N') : M'.IsExtension M ↔ N'.IsExtension N :=
  ⟨fun a ↦ h'.isExtension.trans (a.trans h.isExtension'), fun a ↦ h'.isExtension'.trans (a.trans h.isExtension)⟩

/-- **Def 2.3 does not depend on the representatives of the isometry classes.** -/
theorem isCGHD_congr (hU : U.IsIsometric U') (h : M.IsIsometric N) (h' : M'.IsIsometric N') :
    U.IsCGHD M M' ↔ U'.IsCGHD N N' :=
  and_congr (isExtension_congr hU h) (isExtension_congr hU h')

variable (E D) in
/-- Isometry of GHDs is an equivalence relation. -/
def isometrySetoid : Setoid (GHD E D) where
  r := IsIsometric
  iseqv := ⟨.refl, .symm, .trans⟩

variable (E D) in
/-- **The isometry classes of the GHDs** of the initial data `D`. -/
def IsometryClass : Type (u + 1) := Quotient (isometrySetoid E D)

/-- The isometry class of a GHD. -/
def isometryClass (M : GHD E D) : IsometryClass E D := Quotient.mk (isometrySetoid E D) M

theorem isometryClass_eq_iff : M.isometryClass = N.isometryClass ↔ M.IsIsometric N :=
  ⟨fun h ↦ Quotient.exact (s := isometrySetoid E D) h, fun h ↦ Quotient.sound (s := isometrySetoid E D) h⟩

/-- **Def 2.2 on the isometry classes.** -/
def IsometryClass.IsExtension : IsometryClass E D → IsometryClass E D → Prop :=
  Quotient.lift₂ (s₁ := isometrySetoid E D) (s₂ := isometrySetoid E D) (fun M' M : GHD E D ↦ M'.IsExtension M)
    fun _ _ _ _ h' h ↦ propext (isExtension_congr h h')

/-- **Def 2.3 on the isometry classes.** -/
def IsometryClass.IsCGHD (c a b : IsometryClass E D) : Prop := a.IsExtension c ∧ b.IsExtension c

theorem isometryClass_isExtension : M'.isometryClass.IsExtension M.isometryClass ↔ M'.IsExtension M := Iff.rfl

theorem isometryClass_isCGHD : U.isometryClass.IsCGHD M.isometryClass M'.isometryClass ↔ U.IsCGHD M M' := Iff.rfl

/-! ### The two notions of common development -/

/-- **Def 2.3 is symmetric in `M` and `M'`.** -/
theorem IsCGHD.comm : U.IsCGHD M M' ↔ U.IsCGHD M' M := and_comm

/-- The image of an extension map `ψ : W → M` is an open sub-development `V` of `M`, and `ψ : W → V` is an isometry. -/
theorem IsExtensionMap.exists_isSubGHD {ψ : U.carrier → M.carrier} (h : IsExtensionMap U M ψ) :
    ∃ (V : Opens M.carrier) (hV : M.IsSubGHD V), (V : Set M.carrier) = range ψ ∧ U.IsIsometric (M.restrict V hV) := by
  let V : Opens M.carrier := ⟨range ψ, h.isOpenEmbedding.isOpen_range⟩
  have hV : M.IsSubGHD V := isSubGHD_iff.2 (h.isDevelopmentOf_image rfl)
  let f : U.carrier → (M.restrict V hV).carrier := fun x ↦ ⟨ψ x, mem_range_self x⟩
  refine ⟨V, hV, rfl, isIsometric_iff.2 ⟨f, ⟨?_, fun x y hxy ↦ h.injective (congrArg Subtype.val hxy), ?_⟩, ?_⟩⟩
  · exact (TimeOrientation.IsMorOn.corestrict_iff (τM := M.orientation) (V := V) (n := ∞) (by simp)).2 h.isMorOn
  · exact funext fun x ↦ Subtype.ext (congrFun h.comp_eq x)
  · rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩

/-- **A CGHD `U` in the sense of Def 2.3 gives one in the sense of Def 2.4** (Remark 2.5 (2), `Maximal_GHD2.tex:395`): for « the isometric embedding
that is provided by `M` being an extension of `U` », `ψ`, the image `V = ψ(U) ⊆ M` is a CGHD in the sense of Def 2.4, and `(V, g|_V, ι)` is
isometric to `U`. -/
theorem IsCGHD.exists_isCGHDIn (h : U.IsCGHD M M') {ψ : U.carrier → M.carrier} (hψ : IsExtensionMap U M ψ) :
    ∃ (V : Opens M.carrier) (hV : M.IsSubGHD V), (V : Set M.carrier) = range ψ ∧ U.IsIsometric (M.restrict V hV) ∧
      M.IsCGHDIn M' V := by
  obtain ⟨V, hV, h1, h2⟩ := hψ.exists_isSubGHD
  exact ⟨V, hV, h1, h2, hV, h.2.trans h2.isExtension'⟩

/-- **A CGHD in the sense of Def 2.4 is one in the sense of Def 2.3.** -/
theorem IsCGHDIn.isCGHD {V : Opens M.carrier} (h : M.IsCGHDIn M' V) : ∃ hV : M.IsSubGHD V, (M.restrict V hV).IsCGHD M M' :=
  let ⟨hV, h1⟩ := h; ⟨hV, ⟨_, isExtensionMap_val hV⟩, h1⟩

/-- Two GHDs have a CGHD in one sense exactly when they have one in the other. -/
theorem exists_isCGHD_iff : (∃ U : GHD E D, U.IsCGHD M M') ↔ ∃ V, M.IsCGHDIn M' V := by
  constructor
  · rintro ⟨U, h⟩
    obtain ⟨V, -, -, -, h1⟩ := h.exists_isCGHDIn h.1.choose_spec
    exact ⟨V, h1⟩
  · rintro ⟨V, h⟩
    exact ⟨_, h.isCGHD.choose_spec⟩

end GHD

end Lorentz
