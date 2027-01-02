import GX.Singular.Compare
import GX.BBS.GerochSing
import GX.BBS.SingularLinesType
import GX.BBS.AdSPhotonSingular
import GX.Lorentz.HypConeHSApex

/-!
# A singular spacetime of constant curvature `κ` is a singular `(G_κ, X_κ)`-manifold, every `κ`; its singular set is the set of the marked points that are not removable

Target `T-gx-singular-compare`, item (4) (`roadmap/roadmap.toml`; research target, kind `research`, no
ledger label). 0 `sorry`, standard axioms only. No row of a paper is claimed. The general comparison is
`GX.Singular.Compare`.

*bbs* marks the singular points of a spacetime (`GX.IsSingularKSpacetime κ M A`: a 3-manifold `M` with a
presentation `A`, each marked point having a neighbourhood isomorphic to an open set of a cone `e(Σ)`).
*gx* asks for one maximal almost everywhere atlas. Here the first gives the second, for every `κ`, with no
further hypothesis, collisions included.

## Main declarations

* **The marks are skeletal**: `GX.IsSingularKSpacetime.isSkeletal_sing`. Each marked point has small open
  neighbourhoods whose unmarked part is connected, `…exists_isConnected_reg_subset`. At the vertex of a
  cone `e(Σ)`, `Σ` is connected because `M` is a 3-manifold
  (`GX.connectedSpace_of_openPartialHomeomorph_susp`), and `𝒮` does not separate it
  (`GX.IsLiftedSingularHSSurface.isConnected_compl_sing`). `X_κ` is locally path connected, every `κ`
  (`GX.locPathConnectedSpace_kModel`).
* **The corollary**: `GX.IsSingularKSpacetime.toSingularGXStructure`, and
  `GX.IsSingularKSpacetime.existsUnique_singularGXStructure`: one and only one
  `SingularGXStructure (kGroup κ 2) (kModel κ 2) M` contains the charts of `A`, and its singular set is the
  set of the marked points that are not removable. Isomorphisms: `GX.IsSingularKSpacetime.isIso_iff`.
* **Read on the links**, at a point of a singular line of link `𝔢(L)`, every `κ` and every type of `L`:
  removable iff `L` is the link `ℓ(p)` of a regular point,
  `GX.SingularChartStructure.IsSingLinePointVia.isRemovable_iff`; regular in fact iff the holonomy of `L` is
  `1`, `….isRegularInFact_iff`. So the point is singular iff `L` is not regular
  (`GX.IsSingularKSpacetime.mem_sing_iff_link`); on a time-like line iff the angle is not `2π`
  (`….mem_sing_iff_coneAngle`). Lines of angle less than `2π`, or of holonomy not `1`, are found again:
  `….sing_eq_of_massive`, `….sing_eq_of_hol`.
* **Regular in fact is weaker than removable.** The marked points that are not regular in fact are
  singular (`GX.IsSingularKSpacetime.subset_sing`), but the equality is false for every `κ`: on the line of
  angle `4π` every point is regular in fact and none is removable
  (`GX.coneApex_isRegularInFact_and_hasNoRemovableMark`).
* **Instances.** The cone over `HS²` marked at its vertex: the mark is removable, the singular set is empty,
  and the identity to the cone without mark is an isomorphism of manifolds and not of presentations
  (`GX.hs2_isRemovable`). The line of angle `θ`, every `θ > 0`: nothing is removable if `θ ≠ 2π`, everything
  is if `θ = 2π` (`GX.lineOfAngle_sing`). One spacetime with a massive particle where nothing is removable:
  `GX.exists_hasNoRemovableMark`.

## Hypothesis checklist

| target | here |
|---|---|
| « the singular spacetimes of bbs (`IsSingularKSpacetime`, every `κ`) » | ✓ the definition of record, with no added hypothesis; the centred and the literal variants imply it |
| « the complement of `sing` is portly » | ✓ proved (`isSkeletal_sing`) |
| « whose singular set is the set of points of `A.sing` not regular in fact » | ⚠ false with `IsRegularInFact` (angle `4π`); true with `IsRemovable`, proved; one inclusion holds with `IsRegularInFact` |

## SCOPE (disclosed)

* **(a)** `GX.SingularChartStructure.IsRegularInFact` asks a map which reads in `G_κ` near each unmarked point, and
  nothing at the marked ones; `IsRemovable` asks a chart. They agree on a singular line except when its
  holonomy is `1` and its link is not regular.
* **(b)** At a collision the criterion is `IsRemovable` itself; no reading on the surface `Σ` is given.
* **(c)** Not proved: that a singular κ-spacetime whose removable marks are forgotten is again one in the sense
  of `IsSingularKSpacetime` (its local models would be the cones `e(Σ)` with fewer marks).
* **(d)** `M` is a 3-manifold, so Hausdorff and locally connected, and *bbs* asks no more. *gx* also asks its
  singular manifolds to have a countable basis (`GX.SingGXCat`); this is not used here, and has to be added
  to `M` to make it an object of that category.
* **(e)** Only isomorphisms are compared. The morphisms of *bbs* (`GX.SingularChartStructure.IsMorphism`) ask
  `F⁻¹(𝒮′) = 𝒮`; an almost everywhere morphism may send a regular point to a singular one.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The model `X_κ` is locally connected -/

/-- **`X_κ` is locally path connected, every `κ`**: it is a quotient of the open set of `ℝ × ℝ^{1,d}`
where the form is positive, by `v ↦ v / √(form v)`. -/
instance locPathConnectedSpace_kModel (κ : ℝ) (d : ℕ) : LocPathConnectedSpace (kModel κ d) := by
  have hc : Continuous (kForm (d := d) κ) := by
    unfold kForm Causal.Flat.minkQ
    fun_prop
  set U : Set (KAmb d) := {v | 0 < kForm κ v}
  have hU : IsOpen U := isOpen_lt continuous_const hc
  haveI : LocPathConnectedSpace U := hU.locPathConnectedSpace
  let f : U → kModel κ d := fun v => ⟨(√(kForm κ v.1))⁻¹ • v.1, by
    show kForm κ _ = 1
    rw [kForm_smul_eq, inv_pow, Real.sq_sqrt (le_of_lt v.2), inv_mul_cancel₀ (ne_of_gt v.2)]⟩
  let g : kModel κ d → U := fun p => ⟨p.1, by
    show 0 < kForm κ p.1
    rw [show kForm κ p.1 = 1 from p.2]; exact one_pos⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact ((Real.continuous_sqrt.comp (hc.comp continuous_subtype_val)).inv₀ fun v =>
      (Real.sqrt_pos.2 v.2).ne').smul continuous_subtype_val
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  have hfg : Function.LeftInverse f g := fun p => Subtype.ext (by
    show (√(kForm κ p.1))⁻¹ • p.1 = p.1
    rw [show kForm κ p.1 = 1 from p.2, Real.sqrt_one, inv_one, one_smul])
  exact (Topology.IsQuotientMap.of_inverse hg hf hfg).locPathConnectedSpace

/-! ## 2. The marks of a singular κ-spacetime are skeletal -/

section Skeletal

/-- A punctured small neighbourhood in a topological 3-manifold is connected. -/
theorem IsTopologicalManifold.exists_isPreconnected_diff_singleton {M : Type*} [TopologicalSpace M]
    (hM : IsTopologicalManifold 3 M) (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V \ {x}) := by
  obtain ⟨e, hx⟩ := hM.exists_chart x
  have h3 : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  obtain ⟨V, h1, h2, h4, -, h5⟩ := exists_nhds_of_chart (S := {x}) e hx (fun r hr hrt => by
    have heq : Metric.ball (e x) r ∩ e.symm ⁻¹' {x}ᶜ = Metric.ball (e x) r \ {e x} := by
      ext z
      refine and_congr_right fun hz => not_congr ?_
      show e.symm z = x ↔ z = e x
      constructor
      · rintro h; rw [← h, e.right_inv (hrt hz)]
      · rintro rfl; exact e.left_inv hx
    rw [heq]
    exact ⟨nonempty_ball_diff_countable _ hr (countable_singleton _),
      isPreconnected_ball_diff_countable h3 _ _ (countable_singleton _)⟩) U hU
  exact ⟨V, h4, h1, h2, h5⟩

/-- **The link of the vertex of a cone is connected** as soon as the cone is a 3-manifold near the
vertex: a punctured neighbourhood of the vertex is connected, and projects onto `Σ`. -/
theorem connectedSpace_of_openPartialHomeomorph_susp {M S : Type*} [TopologicalSpace M]
    [TopologicalSpace S] (hM : IsTopologicalManifold 3 M) (φ : OpenPartialHomeomorph M (Susp S))
    {x : M} (hx : x ∈ φ.source) (hO : φ x ∈ (Susp.O : Set (Susp S))) : ConnectedSpace S := by
  obtain ⟨q₀, hq₀⟩ := Susp.mk_surjective (φ x)
  have σ₀ : S := q₀.1
  obtain ⟨V, hVs, hVo, hxV, hVc⟩ :=
    hM.exists_isPreconnected_diff_singleton x (φ.open_source.mem_nhds hx)
  have hWo : IsOpen (φ '' V) := φ.isOpen_image_of_subset_source hVo hVs
  obtain ⟨ε, hε, hεV⟩ := Susp.exists_ball_subset_of_isOpen hWo hO ⟨x, hxV, rfl⟩
  have hW : IsPreconnected (φ '' (V \ {x})) :=
    hVc.image _ (φ.continuousOn.mono (sdiff_subset.trans hVs))
  have hpos : φ '' (V \ {x}) ⊆ {z : Susp S | 0 < z.r} := by
    rintro _ ⟨y, ⟨hyV, hyx⟩, rfl⟩
    refine (pos_iff_ne_zero (a := (φ y).r)).2 fun h0 => hyx (φ.injOn (hVs hyV) hx ?_)
    exact Susp.eq_of_mem_O h0 hO
  have huniv : suspProj σ₀ '' (φ '' (V \ {x})) = univ := by
    refine eq_univ_of_forall fun σ => ?_
    have h2 : (0 : ℝ≥0) < ε / 2 := half_pos hε
    obtain ⟨y, hyV, hy⟩ := hεV (show Susp.mk (σ, ε / 2) ∈ Susp.ball ε from half_lt_self hε.ne')
    refine ⟨_, ⟨y, ⟨hyV, ?_⟩, rfl⟩, by rw [hy, suspProj_mk σ₀ h2]⟩
    rintro rfl
    rw [hy] at hO
    exact h2.ne' (Susp.mk_mem_O.1 hO)
  have h := hW.image _ ((continuousOn_suspProj σ₀).mono hpos)
  rw [huniv] at h
  exact { isPreconnected_univ := h, toNonempty := ⟨σ₀⟩ }

/-- **The regular part of a connected singular HS-surface is connected**: a closed discrete set does
not separate a surface. -/
theorem IsLiftedSingularHSSurface.isConnected_compl_sing {S : Type*} [TopologicalSpace S]
    [ConnectedSpace S] {B : LiftedSingularHSStructure S} (hB : IsLiftedSingularHSSurface S B) :
    IsConnected B.singᶜ := by
  refine isConnected_compl_of_forall_nhds_isConnected_diff fun σ hσ U hU => ?_
  have h2 : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  obtain ⟨O, hO, hOB⟩ : ∃ O ∈ 𝓝 σ, O ∩ B.sing = {σ} := by
    haveI := hB.2.1
    obtain ⟨O, hO, hOB⟩ := mem_nhds_induced _ _ _ |>.1
      (show ({⟨σ, hσ⟩} : Set B.sing) ∈ 𝓝 (⟨σ, hσ⟩ : B.sing) from
        (isOpen_discrete _).mem_nhds rfl)
    refine ⟨O, hO, Subset.antisymm (fun y hy => ?_) ?_⟩
    · exact congrArg Subtype.val (hOB (show (⟨y, hy.2⟩ : B.sing) ∈ Subtype.val ⁻¹' O from hy.1))
    · rintro _ rfl; exact ⟨mem_of_mem_nhds hO, hσ⟩
  obtain ⟨e, hx⟩ := hB.1.exists_chart σ
  obtain ⟨V, hVo, hσV, hVU, hne, hpc⟩ := exists_nhds_of_chart (S := {σ}) e hx (fun r hr hrt => by
    have heq : Metric.ball (e σ) r ∩ e.symm ⁻¹' {σ}ᶜ = Metric.ball (e σ) r \ {e σ} := by
      ext z
      refine and_congr_right fun hz => not_congr ?_
      show e.symm z = σ ↔ z = e σ
      constructor
      · rintro h; rw [← h, e.right_inv (hrt hz)]
      · rintro rfl; exact e.left_inv hx
    rw [heq]
    exact ⟨nonempty_ball_diff_countable _ hr (countable_singleton _),
      isPreconnected_ball_diff_countable h2 _ _ (countable_singleton _)⟩) _ (inter_mem hU hO)
  refine ⟨V, hVU.trans inter_subset_left, hVo, hσV, ?_⟩
  have : V \ B.sing = V ∩ {σ}ᶜ := by
    ext y
    refine and_congr_right fun hy => not_congr ⟨fun h => ?_, fun h => ?_⟩
    · exact hOB.subset ⟨(hVU hy).2, h⟩
    · rw [show y = σ from h]; exact hσ
  rw [this]
  exact ⟨hne, hpc⟩

/-- **The regular part of a ball about the vertex of `e(Σ)`** is the cone over `Σ ∖ 𝒮`, cut at the
radius of the ball. -/
theorem LiftedSingularHSStructure.ball_diff_sing {S : Type*} [TopologicalSpace S]
    (B : LiftedSingularHSStructure S) (κ : ℝ) (ε : ℝ≥0) :
    Susp.ball ε \ (B.kSuspStructure κ).sing = suspCone B.singᶜ ∩ Susp.ball ε := by
  have h : (B.kSuspStructure κ).singᶜ = suspCone B.singᶜ := B.compl_kSuspSing
  rw [← h, sdiff_eq, inter_comm]

/-- **Each marked point of a singular κ-spacetime has arbitrarily small open neighbourhoods whose
unmarked part is connected and not empty**, every `κ`. Off the vertex of its local model the point is on
a singular line; at the vertex, `Σ` is connected because `M` is a 3-manifold, and `𝒮` does not
separate it. -/
theorem IsSingularKSpacetime.exists_isConnected_reg_subset {κ : ℝ} {M : Type*} [TopologicalSpace M]
    {A : SingularKStructure κ M} (h : IsSingularKSpacetime κ M A) {x : M} (hx : x ∈ A.sing)
    {U : Set M} (hU : U ∈ 𝓝 x) : ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ A.sing) := by
  obtain ⟨S, _, B, hB, φ, hxφ, hφ⟩ := h.2 x hx
  by_cases hO : φ x ∈ (Susp.O : Set (Susp S))
  · haveI := connectedSpace_of_openPartialHomeomorph_susp h.1 φ hxφ hO
    refine hφ.exists_isConnected_reg_subset hxφ (fun W hW => ?_) hU
    obtain ⟨ε, hε, hεW⟩ := (Susp.hasBasis_nhds_O hO).mem_iff.1 hW
    refine ⟨Susp.ball ε, hεW, Susp.isOpen_ball ε, Susp.O_subset_ball hε hO, ?_⟩
    rw [B.ball_diff_sing κ ε]
    exact isConnected_suspCone_ball hB.isConnected_compl_sing hε
  · exact (hφ.isSingLinePoint_of_notMem_O hB hxφ hx hO).exists_isConnected_reg_subset hU

/-- **The marked set of a singular κ-spacetime is skeletal**, every `κ`, collisions included, with no
further hypothesis. -/
theorem IsSingularKSpacetime.isSkeletal_sing {κ : ℝ} {M : Type*} [TopologicalSpace M]
    {A : SingularKStructure κ M} (h : IsSingularKSpacetime κ M A) : IsSkeletal A.sing :=
  A.isSkeletal_sing_of_local fun _ hx _ hU => h.exists_isConnected_reg_subset hx hU

end Skeletal

/-! ## 3. A singular κ-spacetime is a singular `(G_κ, X_κ)`-manifold -/

section Main

variable {κ : ℝ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularKStructure κ M}
  {B : SingularKStructure κ N}

/-- **The singular `(G_κ, X_κ)`-manifold of a singular κ-spacetime**: its maximal almost everywhere
atlas. -/
@[reducible] def IsSingularKSpacetime.toSingularGXStructure (h : IsSingularKSpacetime κ M A) :
    SingularGXStructure (kGroup κ 2) (kModel κ 2) M :=
  A.toSingularGXStructure h.isSkeletal_sing

/-- **One structure, and its singular set**: for every `κ`, a singular κ-spacetime `(M, A)` has one
and only one maximal almost everywhere `(G_κ, X_κ)`-atlas which contains the charts of `A`, that of
`toSingularGXStructure`; its singular set is the set of the marked points that are not removable. -/
theorem IsSingularKSpacetime.existsUnique_singularGXStructure (h : IsSingularKSpacetime κ M A) :
    (∃! T : SingularGXStructure (kGroup κ 2) (kModel κ 2) M, A.atlas ⊆ T.aeAtlas) ∧
      A.atlas ⊆ h.toSingularGXStructure.aeAtlas ∧
      (letI := h.toSingularGXStructure
       Sing (kGroup κ 2) (kModel κ 2) M = {x ∈ A.sing | ¬ A.IsRemovable x}) := by
  have hsub := (SingularChartStructure.isAEAtlas h.isSkeletal_sing).subset_maximalAEAtlas
  refine ⟨⟨h.toSingularGXStructure, hsub, fun T hT => ?_⟩, hsub,
    SingularChartStructure.sing_toSingularGXStructure h.isSkeletal_sing⟩
  obtain ⟨⟨𝓜, -, hu⟩, -⟩ := existsUnique_maximalAEAtlas_of_isSkeletal h.isSkeletal_sing
    (isGXAtlas_of_symm_trans_mem A.compatible) A.support_eq
  exact SingularGXStructure.ext_aeAtlas ((hu _ ⟨T.isMaximalAEAtlas_aeAtlas, hT⟩).trans
    (hu _ ⟨h.toSingularGXStructure.isMaximalAEAtlas_aeAtlas, hsub⟩).symm)

/-- A removable point is regular in fact: the compatible chart is the map asked for. The converse is
false, `GX.coneApex_isRegularInFact_and_hasNoRemovableMark`. -/
theorem SingularChartStructure.IsRemovable.isRegularInFact {x : M} (h : A.IsRemovable x) :
    A.IsRegularInFact x := by
  obtain ⟨ψ, hx, hψ⟩ := h
  refine ⟨ψ.source, ψ.open_source.mem_nhds hx, ψ, fun y hy _ e he hye => ?_⟩
  obtain ⟨g, hg⟩ := hψ e he y ⟨hy, hye⟩
  exact ⟨g⁻¹, by filter_upwards [hg] with z hz; rw [hz, inv_smul_smul]⟩

/-- **The marked points that are not regular in fact are singular**: one inclusion, every `κ`. The
other one is false (`GX.coneApex_isRegularInFact_and_hasNoRemovableMark`): on a line of angle `4π` the
developing map extends, and no chart does. -/
theorem IsSingularKSpacetime.subset_sing (h : IsSingularKSpacetime κ M A) :
    letI := h.toSingularGXStructure
    {x ∈ A.sing | ¬ A.IsRegularInFact x} ⊆ Sing (kGroup κ 2) (kModel κ 2) M := by
  rw [h.existsUnique_singularGXStructure.2.2]
  exact fun x hx => ⟨hx.1, fun hr => hx.2 hr.isRegularInFact⟩

/-- A point that has a link whose holonomy is not `1` is not removable. -/
theorem SingularChartStructure.IsSingLinePointVia.no_removable_of_hol {x : M} {L : Type}
    [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} (h : A.IsSingLinePointVia x Δ)
    (hhol : Δ.hol ≠ 1) : ¬ A.IsRemovable x :=
  fun hr => h.no_regular_extension hhol hr.isRegularInFact

/-- **Nothing is forgotten when the holonomies are not trivial**: if each marked point has a link whose
holonomy is not `1`, the singular set is the marked set. -/
theorem IsSingularKSpacetime.sing_eq_of_hol (h : IsSingularKSpacetime κ M A)
    (hhol : ∀ x ∈ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L)
      (Δ : C.DevData), A.IsSingLinePointVia x Δ ∧ Δ.hol ≠ 1) :
    letI := h.toSingularGXStructure
    Sing (kGroup κ 2) (kModel κ 2) M = A.sing :=
  (SingularChartStructure.sing_toSingularGXStructure_eq_iff h.isSkeletal_sing).2 fun x hx => by
    obtain ⟨L, _, C, Δ, h1, h2⟩ := hhol x hx
    exact h1.no_removable_of_hol h2

/-- **Isomorphisms**: a homeomorphism between singular κ-spacetimes is an isomorphism in the sense of
the marks iff it is one of singular `(G_κ, X_κ)`-manifolds and respects the marks; if no mark is
removable, the second clause holds of itself. -/
theorem IsSingularKSpacetime.isIso_iff (hA : IsSingularKSpacetime κ M A)
    (hB : IsSingularKSpacetime κ N B) (f : M ≃ₜ N) :
    letI := hA.toSingularGXStructure
    letI := hB.toSingularGXStructure
    (A.IsIso B f.toOpenPartialHomeomorph ↔
      IsAEMorphism (kGroup κ 2) (kModel κ 2) f ∧ ∀ x, f x ∈ B.sing ↔ x ∈ A.sing) ∧
    (A.HasNoRemovableMark → B.HasNoRemovableMark →
      (A.IsIso B f.toOpenPartialHomeomorph ↔ IsAEMorphism (kGroup κ 2) (kModel κ 2) f)) :=
  ⟨SingularChartStructure.isIso_iff_isAEMorphism hA.isSkeletal_sing hB.isSkeletal_sing f,
    fun h1 h2 => SingularChartStructure.isIso_iff_isAEMorphism_of_hasNoRemovableMark
      hA.isSkeletal_sing hB.isSkeletal_sing h1 h2 f⟩

end Main

/-! ## 4. The cone over `HS²` marked at its vertex: the mark is removable -/

section HS2

/-- The chart `[σ, r] ↦ Ξ_κ(r σ)` of the whole cone `e(HS²)`, vertex included. -/
def hs2ConeChart (κ : ℝ) : OpenPartialHomeomorph (Susp (HS 2)) (kModel κ 2) :=
  (sphereSusp (HS.pole 2)).toOpenPartialHomeomorph.trans (kStraightChart κ)

theorem hs2ConeChart_source (κ : ℝ) : (hs2ConeChart κ).source = univ := by
  rw [hs2ConeChart, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source]
  exact univ_inter _

theorem isCompatibleChart_hs2ConeChart (κ : ℝ) :
    (LiftedSingularHSStructure.hs2.kSuspStructure κ).IsCompatibleChart (hs2ConeChart κ) := by
  rintro _ ⟨a, rfl, rfl⟩ y -
  refine ⟨1, Eventually.of_forall fun z => ?_⟩
  obtain ⟨q, rfl⟩ := Susp.mk_surjective z
  rw [one_smul]
  rfl

/-- **The mark of the cone `e(HS²)` is removable**, every `κ`. The cone with its vertex marked is a
singular κ-spacetime whose singular set, as a singular `(G_κ, X_κ)`-manifold, is empty; and the
identity of `e(HS²)`, from the marked cone to the same cone without mark, is an isomorphism of singular
`(G_κ, X_κ)`-manifolds which is not one for the marks. -/
theorem hs2_isRemovable (κ : ℝ) :
    ∃ h : IsSingularKSpacetime κ (Susp (HS 2)) (LiftedSingularHSStructure.hs2.kSuspStructure κ),
      (LiftedSingularHSStructure.hs2.kSuspStructure κ).sing = Susp.O ∧
      (Susp.O : Set (Susp (HS 2))).Nonempty ∧
      (∀ x, (LiftedSingularHSStructure.hs2.kSuspStructure κ).IsRemovable x) ∧
      (letI := h.toSingularGXStructure
       Sing (kGroup κ 2) (kModel κ 2) (Susp (HS 2)) = ∅) ∧
      (LiftedSingularHSStructure.hs2.kSuspStructure κ).IsCompatible
        h.toSingularGXStructure.toChartStructure ∧
      ¬ (LiftedSingularHSStructure.hs2.kSuspStructure κ).IsIso
        h.toSingularGXStructure.toChartStructure (OpenPartialHomeomorph.refl _) := by
  have h := (isSingularKSpacetimeCentred_hs2 κ).1.isSingularKSpacetime
  have hs := (isSingularKSpacetimeCentred_hs2 κ).2.2
  have hne : (Susp.O : Set (Susp (HS 2))).Nonempty := ⟨Susp.mk (HS.pole 2, 0), rfl⟩
  have hr : ∀ x, (LiftedSingularHSStructure.hs2.kSuspStructure κ).IsRemovable x := fun x =>
    ⟨_, by rw [hs2ConeChart_source]; trivial, isCompatibleChart_hs2ConeChart κ⟩
  have he : (letI := h.toSingularGXStructure
      Sing (kGroup κ 2) (kModel κ 2) (Susp (HS 2)) = ∅) := by
    rw [h.existsUnique_singularGXStructure.2.2]
    exact eq_empty_iff_forall_notMem.2 fun x hx => hx.2 (hr x)
  refine ⟨h, hs, hne, hr, he,
    SingularChartStructure.isCompatible_toChartStructure h.isSkeletal_sing, fun hi => ?_⟩
  have h2 := (SingularChartStructure.isIso_refl_iff.1 hi).2
  rw [hs] at h2
  rw [h2] at hne
  exact hne.ne_empty he

end HS2

/-! ## 5. The radial map of a global lift is a homeomorphism -/

section Radial

variable {S : Type*} [TopologicalSpace S]

omit [TopologicalSpace S] in
/-- The radial map `[σ, r] ↦ r V(σ)` of a map `V : Σ → ℝ^{1,2}`, on the cone over `Σ`. -/
def coneMap (V : S → 𝕄) : Susp S → 𝕄 :=
  Quotient.lift (fun q : S × ℝ≥0 => (q.2 : ℝ) • V q.1) (by
    rintro x y (rfl | ⟨h1, h2⟩)
    · rfl
    · show (x.2 : ℝ) • V x.1 = (y.2 : ℝ) • V y.1
      rw [h1, h2, NNReal.coe_zero, zero_smul, zero_smul])

omit [TopologicalSpace S] in
theorem coneMap_mk (V : S → 𝕄) (q : S × ℝ≥0) : coneMap V (Susp.mk q) = (q.2 : ℝ) • V q.1 := rfl

/-- **The cone over a sphere with a global lift is `ℝ^{1,2}`**: if `Σ` is compact and not empty and the
directions of `V` define a homeomorphism of `Σ` onto `HS²`, then `[σ, r] ↦ r V(σ)` is a homeomorphism,
vertex included. -/
theorem exists_homeomorph_coneMap [CompactSpace S] [Nonempty S] {V : S → 𝕄} (hV : Continuous V)
    (hV0 : ∀ σ, V σ ≠ 0) (F : S ≃ₜ HS 2) (hF : ∀ σ, V σ = ‖V σ‖ • ((F σ : HS 2) : 𝕄)) :
    ∃ Ψ : Susp S ≃ₜ 𝕄, ∀ z, Ψ z = coneMap V z := by
  let a : LiftedChart S := ⟨F.toOpenPartialHomeomorph, V, hV.continuousOn, fun σ _ => hV0 σ,
    fun σ _ => hF σ⟩
  have hsrc : a.radialChart.source = {z : Susp S | z ∉ (Susp.O : Set (Susp S))} := by
    ext z
    obtain ⟨q, rfl⟩ := Susp.mk_surjective z
    constructor
    · rintro ⟨q', ⟨-, hq'⟩, he⟩ h0
      rw [← he] at h0
      exact (ne_of_gt (show (0 : ℝ≥0) < q'.2 from hq')) (Susp.mk_mem_O.1 h0)
    · intro h
      exact ⟨q, ⟨trivial, pos_iff_ne_zero.2 fun h0 => h (Susp.mk_mem_O.2 h0)⟩, rfl⟩
  have htgt : a.radialChart.target = {u : 𝕄 | u ≠ 0} := by
    ext u; exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  have hO : ∀ z ∈ (Susp.O : Set (Susp S)), coneMap V z = 0 := fun z hz => by
    obtain ⟨q, rfl⟩ := Susp.mk_surjective z
    rw [coneMap_mk, Susp.mk_mem_O.1 hz, NNReal.coe_zero, zero_smul]
  have h0O : a.radialChart.symm 0 ∈ (Susp.O : Set (Susp S)) := by
    show Real.toNNReal (‖(0 : 𝕄)‖ / _) = 0
    rw [norm_zero, zero_div, Real.toNNReal_zero]
  obtain ⟨σm, -, hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hV.norm.continuousOn
  obtain ⟨σM, -, hM⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hV.norm.continuousOn
  have hm0 : 0 < ‖V σm‖ := norm_pos_iff.2 (hV0 σm)
  have hM0 : 0 < ‖V σM‖ := norm_pos_iff.2 (hV0 σM)
  refine ⟨{ toFun := coneMap V, invFun := a.radialChart.symm, left_inv := fun z => ?_,
            right_inv := fun u => ?_, continuous_toFun := ?_, continuous_invFun := ?_ },
    fun _ => rfl⟩
  · by_cases hz : z ∈ (Susp.O : Set (Susp S))
    · rw [hO z hz]; exact Susp.eq_of_mem_O h0O hz
    · exact a.radialChart.left_inv (by rw [hsrc]; exact hz)
  · by_cases hu : u = 0
    · rw [hu]; exact hO _ h0O
    · exact a.radialChart.right_inv (by rw [htgt]; exact hu)
  · refine Susp.continuous_of (fun q _ => ?_) fun z hz W hW => ?_
    · exact ((NNReal.continuous_coe.comp continuous_snd).smul
        (hV.comp continuous_fst)).continuousAt
    · rw [hO z hz] at hW
      obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.1 hW
      refine ⟨(δ / ‖V σM‖).toNNReal, Real.toNNReal_pos.2 (div_pos hδ hM0), fun y hy => hδW ?_⟩
      obtain ⟨q, rfl⟩ := Susp.mk_surjective y
      have hq : (q.2 : ℝ) < δ / ‖V σM‖ := Real.lt_toNNReal_iff_coe_lt.1 hy
      rw [mem_ball_zero_iff, coneMap_mk, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg q.2)]
      calc (q.2 : ℝ) * ‖V q.1‖ ≤ q.2 * ‖V σM‖ := mul_le_mul_of_nonneg_left (hM (mem_univ q.1)) q.2.2
        _ < δ := (lt_div_iff₀ hM0).1 hq
  · refine continuous_iff_continuousAt.2 fun u => ?_
    by_cases hu : u = 0
    · subst hu
      refine (Susp.hasBasis_nhds_O h0O).tendsto_right_iff.2 fun ε hε => ?_
      filter_upwards [Metric.ball_mem_nhds (0 : 𝕄) (mul_pos (NNReal.coe_pos.2 hε) hm0)] with u hu
      rw [mem_ball_zero_iff] at hu
      show Real.toNNReal (‖u‖ / ‖V (F.symm (rayNormalize (HS.pole 2) u))‖) < ε
      rw [Real.toNNReal_lt_iff_lt_coe (by positivity)]
      refine lt_of_le_of_lt (div_le_div_of_nonneg_left (norm_nonneg u) hm0 (hm (mem_univ _))) ?_
      exact (div_lt_iff₀ hm0).2 hu
    · exact a.radialChart.continuousAt_symm (by rw [htgt]; exact hu)

end Radial

/-! ## 6. A point of a singular line is removable iff its link is the link of a regular point -/

section Link

/-- **The suspension map of a lift whose directions describe `ℓ(p)` once is a bijection** onto
`HS²`. -/
theorem bijective_suspMap {p : HS 2} {L : Type*} [TopologicalSpace L] [Nonempty L] {W : L → 𝕄}
    (hW : ∀ σ, tpMk p (W σ) ≠ 0) (hb : Function.Bijective fun σ => dirOf p (W σ)) :
    Function.Bijective (suspMap p W) := by
  have key : ∀ (σ : L) (t : Icc (0 : ℝ) Real.pi), BiSusp.mk σ t = BiSusp.north L ∨
      BiSusp.mk σ t = BiSusp.south L ∨ (0 < (t : ℝ) ∧ (t : ℝ) < Real.pi) := fun σ t => by
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · exact Or.inl (BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨h0.symm, rfl⟩)))
    rcases eq_or_lt_of_le t.2.2 with hπ | hπ
    · exact Or.inr (Or.inl (BiSusp.mk_eq_mk.2 (Or.inr (Or.inr ⟨hπ, rfl⟩))))
    · exact Or.inr (Or.inr ⟨h0, hπ⟩)
  have hin : ∀ (σ : L) (t : Icc (0 : ℝ) Real.pi), 0 < (t : ℝ) → (t : ℝ) < Real.pi →
      suspMap p W (BiSusp.mk σ t) ≠ p ∧ suspMap p W (BiSusp.mk σ t) ≠ -p := fun σ t h0 hπ =>
    (tpMk_ne_zero_iff p).1 (tpMk_arcPt_ne_zero p (hW σ) h0 hπ)
  constructor
  · intro x y hxy
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
    obtain ⟨τ, u, rfl⟩ := BiSusp.mk_surjective y
    rcases key σ t with h | h | ⟨h0, hπ⟩ <;> rcases key τ u with h' | h' | ⟨h0', hπ'⟩
    · rw [h, h']
    · rw [h, h', suspMap_north, suspMap_south] at hxy; exact absurd hxy.symm (neg_ne_self_hs p)
    · rw [h, suspMap_north] at hxy; exact absurd hxy.symm (hin τ u h0' hπ').1
    · rw [h, h', suspMap_north, suspMap_south] at hxy; exact absurd hxy (neg_ne_self_hs p)
    · rw [h, h']
    · rw [h, suspMap_south] at hxy; exact absurd hxy.symm (hin τ u h0' hπ').2
    · rw [h', suspMap_north] at hxy; exact absurd hxy (hin σ t h0 hπ).1
    · rw [h', suspMap_south] at hxy; exact absurd hxy (hin σ t h0 hπ).2
    · rw [suspMap_mk, suspMap_mk] at hxy
      have hd : dirOf p (W σ) = dirOf p (W τ) := by
        rw [← dirOf_arcPt p (hW σ) h0 hπ, hxy, dirOf_arcPt p (hW τ) h0' hπ']
      obtain rfl := hb.1 hd
      have ht : (t : ℝ) = u := by
        rw [← arcAngle_arcPt p (hW σ) h0 hπ, hxy, arcAngle_arcPt p (hW σ) h0' hπ']
      rw [Subtype.ext ht]
  · intro y
    by_cases h1 : y = p
    · exact ⟨_, (suspMap_north W).trans h1.symm⟩
    by_cases h2 : y = -p
    · exact ⟨_, (suspMap_south W).trans h2.symm⟩
    have hy : tpMk p (y : 𝕄) ≠ 0 := (tpMk_ne_zero_iff p).2 ⟨h1, h2⟩
    obtain ⟨σ, hσ⟩ := hb.2 (dirOf p (y : 𝕄))
    obtain ⟨h0, hπ⟩ := arcAngle_mem p hy (hW σ)
    exact ⟨BiSusp.mk σ ⟨_, h0.le, hπ.le⟩, arcPt_arcAngle p hy (hW σ) hσ.symm⟩

namespace GammaLinkCircle.DevData

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)

/-- The lift of the developing map, read on `L` (a choice of a point of the line over each point of
`L`; no choice matters when the holonomy is `1`, `descLift_E`). -/
def descLift (σ : L) : 𝕄 := Δ.vlift (Function.surjInv Δ.periodic.surjective σ)

theorem tpMk_descLift_ne (σ : L) : tpMk C.pt (Δ.descLift σ) ≠ 0 := Δ.tpMk_vlift_ne _

variable {Δ}

/-- With trivial holonomy the lift descends to `L`. -/
theorem descLift_E (h : Δ.hol = 1) (s : ℝ) : Δ.descLift (Δ.E s) = Δ.vlift s := by
  obtain ⟨n, hn⟩ := Δ.periodic.fiber _ s (Function.surjInv_eq Δ.periodic.surjective (Δ.E s))
  show Δ.vlift (Function.surjInv Δ.periodic.surjective (Δ.E s)) = _
  conv_rhs => rw [hn, Δ.vlift_add_int, h, one_zpow]
  rfl

theorem dirOf_descLift_E (h : Δ.hol = 1) (s : ℝ) : dirOf C.pt (Δ.descLift (Δ.E s)) = Δ.d s := by
  rw [descLift_E h, Δ.dirOf_vlift]

theorem continuous_descLift (h : Δ.hol = 1) : Continuous Δ.descLift := by
  have hq : Topology.IsQuotientMap Δ.E :=
    Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap.isQuotientMap
      Δ.periodic.isCoveringMap.continuous Δ.periodic.surjective
  rw [hq.continuous_iff]
  exact Δ.continuous_vlift.congr fun s => (descLift_E h s).symm

variable (Δ) in
/-- **The developing map of `e(𝔢(L))`**, read on the cone itself: `[[σ, t], r] ↦
Ξ_κ(r (cos t · p + sin t · w(σ)))`. -/
def descDev (κ : ℝ) (z : Susp (BiSusp L)) : kModel κ 2 :=
  kStraightChart κ (coneMap (suspVec C.pt Δ.descLift) z)

theorem descDev_kPt (h : Δ.hol = 1) (κ : ℝ) {x : ℝ × ℝ × ℝ} (ht0 : 0 ≤ x.2.1)
    (htπ : x.2.1 ≤ Real.pi) (hr : 0 ≤ x.2.2) : (Δ.descDev κ (Δ.kPt x) : KAmb 2) = Δ.kDev κ x := by
  rw [← Δ.kStraight_kPt_eq κ ht0 htπ hr, ← descLift_E h]
  rfl

/-- **With trivial holonomy the developing map is defined on the whole cone**, and it reads in each
chart as an element of `G_κ`. -/
theorem eventually_eq_smul_descDev (h : Δ.hol = 1) (κ : ℝ)
    {e : OpenPartialHomeomorph (Susp (BiSusp L)) (kModel κ 2)}
    (he : e ∈ (Δ.liftedSusp.kSuspStructure κ).atlas) {y : Susp (BiSusp L)} (hy : y ∈ e.source) :
    ∃ g : kGroup κ 2, ∀ᶠ z in 𝓝 y, e z = g • Δ.descDev κ z := by
  have hys := SingularChartStructure.notMem_sing_of_mem_atlas he hy
  have hys' : y ∈ (Δ.liftedSusp.kSuspSing)ᶜ := hys
  rw [LiftedSingularHSStructure.compl_kSuspSing] at hys'
  obtain ⟨⟨b, r⟩, ⟨hb, hr⟩, rfl⟩ := hys'
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective b
  obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
  have ht := (BiSusp.notMem_poles_iff.1 hb)
  rw [BiSusp.ht_mk] at ht
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  have hx : Δ.kPt (s, (t : ℝ), (r : ℝ)) = Susp.mk (BiSusp.mk (Δ.E s) t, r) := by
    simp only [kPt, projIcc_val, Real.toNNReal_coe]
  rw [← hx] at hy ⊢
  obtain ⟨g, hg⟩ := eventually_kChart_lift (Δ := Δ) he (ŝ := fun x : ℝ × ℝ × ℝ => x.1)
    (τ := fun x : ℝ × ℝ × ℝ => projIcc 0 Real.pi Real.pi_pos.le x.2.1)
    (ρ := fun x : ℝ × ℝ × ℝ => x.2.2.toNNReal) (x₀ := (s, (t : ℝ), (r : ℝ))) continuous_fst hy
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 hg
  set R : Set (ℝ × ℝ × ℝ) := {x | 0 < x.2.1 ∧ x.2.1 < Real.pi ∧ 0 < x.2.2}
  have hR : IsOpen R := (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
    ((isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)))
  refine ⟨kLinGroup κ 2 (g : Causal.Flat.lorentz 2), ?_⟩
  filter_upwards [(Δ.isOpen_image_kPt (hOo.inter hR) fun x hx => hx.2).mem_nhds
    ⟨_, ⟨hxO, ht.1, ht.2, hr'⟩, rfl⟩]
  rintro _ ⟨x, ⟨hxO', hx1, hx2, hx3⟩, rfl⟩
  apply Subtype.ext
  show (e (Δ.kPt x) : KAmb 2) = kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.descDev κ (Δ.kPt x))
  rw [descDev_kPt h κ hx1.le hx2.le hx3.le, ← Δ.kStraight_kPt_eq κ hx1.le hx2.le hx3.le]
  exact hO hxO'

/-- **The regular link, read on a developing map**: `L` is the link of a regular point iff its
holonomy is `1` and its developing map describes `ℓ(p)` once. -/
theorem isRegular_iff : C.IsRegular ↔
    Δ.hol = 1 ∧ ∀ s s', Δ.d s = Δ.d s' → Δ.E s = Δ.E s' := by
  letI := C.atlas
  haveI := C.hasGroupoid
  have hEl : IsLocalHomeomorph Δ.E := Δ.periodic.isCoveringMap.isLocalHomeomorph
  constructor
  · rintro ⟨φ, _hpt, hφ⟩
    have hφ' : IsGXMorphism (GammaP C.pt) (Link C.pt) φ := hφ
    have hdev : C.IsDevAlong Δ.E (φ ∘ Δ.E) := fun s => by
      obtain ⟨A, hA⟩ := hφ'.exists_smul_eq (Δ.E s)
      exact ⟨A, hEl.continuous.continuousAt.eventually hA⟩
    obtain ⟨A, hA, -⟩ := hdev.existsUnique_eq_smul hEl Δ.dev
    refine ⟨eq_of_smul_eq_smul (α := Link C.pt) fun σ => ?_, fun s s' hs => ?_⟩
    · obtain ⟨s, hs⟩ := (φ.surjective.comp Δ.periodic.surjective) (A⁻¹ • σ)
      have hσ : Δ.d s = σ := by rw [hA, hs, smul_inv_smul]
      rw [one_smul, ← hσ, ← Δ.d_add_one, hA, hA]
      simp only [Function.comp_apply, Δ.periodic.add_one]
    · rw [hA, hA] at hs
      exact φ.injective (smul_left_cancel A hs)
  · rintro ⟨h, hinj⟩
    have hdE : ∀ s, dirOf C.pt (Δ.descLift (Δ.E s)) = Δ.d s := dirOf_descLift_E h
    have hq : Topology.IsQuotientMap Δ.E := hEl.isOpenMap.isQuotientMap hEl.continuous
      Δ.periodic.surjective
    set D : L → Link C.pt := fun σ => dirOf C.pt (Δ.descLift σ)
    have hDE : D ∘ Δ.E = Δ.d := funext hdE
    have hDc : Continuous D := by
      rw [hq.continuous_iff, hDE]; exact Δ.isLocalHomeomorph_d.continuous
    have hDo : IsOpenMap D := by
      intro U hU
      have : D '' U = Δ.d '' (Δ.E ⁻¹' U) := by
        rw [← hDE, image_comp, image_preimage_eq _ Δ.periodic.surjective]
      rw [this]; exact Δ.isLocalHomeomorph_d.isOpenMap _ (hU.preimage hEl.continuous)
    have hDi : Function.Injective D := fun σ τ hστ => by
      obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
      obtain ⟨s', rfl⟩ := Δ.periodic.surjective τ
      exact hinj s s' ((hdE s).symm.trans (hστ.trans (hdE s')))
    have hDs : Function.Surjective D := fun σ => by
      obtain ⟨θ, D₀, -, hD₀, -, hr⟩ := Δ.exists_lift_onto_of_hol_eq_one h
      obtain ⟨t, ht⟩ := linkCover_surjective C.pt θ σ
      obtain ⟨s, hs⟩ : t ∈ range D₀ := by rw [hr]; trivial
      exact ⟨Δ.E s, (hdE s).trans (by rw [← hD₀, hs, ht])⟩
    let φ : L ≃ₜ Link C.pt := (Equiv.ofBijective D ⟨hDi, hDs⟩).toHomeomorphOfContinuousOpen hDc hDo
    refine ⟨φ, rfl, ?_⟩
    show @IsGXMorphism _ _ _ _ _ _ _ _ _ _ (chartedSpaceSelf (Link C.pt)) φ
    refine ⟨φ.continuous, fun σ => ?_⟩
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    obtain ⟨A, hA⟩ := Δ.dev s
    refine ⟨A, Δ.eventually_of_eventually_E ?_⟩
    filter_upwards [hA] with s' hs'
    exact (hdE s').trans hs'

/-- **When the link is that of a regular point, no mark of `e(𝔢(L))` is needed**: every point is
removable, through one chart defined on the whole cone. -/
theorem isRemovable_of_isRegular (hC : C.IsRegular) (κ : ℝ) (z : Susp (BiSusp L)) :
    (Δ.liftedSusp.kSuspStructure κ).IsRemovable z := by
  obtain ⟨h, hinj⟩ := (Δ.isRegular_iff).1 hC
  haveI : Nonempty L := C.nonempty
  haveI : Nonempty (BiSusp L) := ⟨BiSusp.north L⟩
  haveI : CompactSpace (BiSusp L) := C.suspHomeomorph.symm.compactSpace
  have hWne := Δ.tpMk_descLift_ne
  have hWc := continuous_descLift h
  have hbij : Function.Bijective fun σ => dirOf C.pt (Δ.descLift σ) := by
    constructor
    · intro σ τ hστ
      obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
      obtain ⟨s', rfl⟩ := Δ.periodic.surjective τ
      exact hinj s s' ((dirOf_descLift_E h s).symm.trans (hστ.trans (dirOf_descLift_E h s')))
    · intro σ
      obtain ⟨θ, D₀, -, hD₀, -, hr⟩ := Δ.exists_lift_onto_of_hol_eq_one h
      obtain ⟨t, ht⟩ := linkCover_surjective C.pt θ σ
      obtain ⟨s, hs⟩ : t ∈ range D₀ := by rw [hr]; trivial
      exact ⟨Δ.E s, by show dirOf C.pt _ = σ; rw [dirOf_descLift_E h, ← hD₀, hs, ht]⟩
  have hFc : Continuous (suspMap C.pt Δ.descLift) := by
    refine BiSusp.continuous_lift _ _ (continuous_iff_continuousAt.2 fun q => ?_)
    exact (continuousAt_arcPt C.pt (hWne q.1) q.2).comp
      (f := fun q : L × Icc (0 : ℝ) Real.pi => (Δ.descLift q.1, (q.2 : ℝ)))
      ((hWc.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
  have hVc : Continuous (suspVec C.pt Δ.descLift) := by
    refine BiSusp.continuous_lift _ _ ?_
    unfold arcVec
    exact ((Real.continuous_cos.comp (continuous_subtype_val.comp continuous_snd)).smul
      continuous_const).add ((Real.continuous_sin.comp
        (continuous_subtype_val.comp continuous_snd)).smul (hWc.comp continuous_fst))
  let F : BiSusp L ≃ₜ HS 2 := hFc.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_suspMap hWne hbij))
  have hV0 : ∀ y, suspVec C.pt Δ.descLift y ≠ 0 := fun y => by
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
    exact arcVec_ne_zero C.pt (hWne σ) t
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_coneMap hVc hV0 F fun y => by
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
    have hv := arcVec_ne_zero C.pt (hWne σ) t
    show arcVec C.pt (Δ.descLift σ) t =
      ‖arcVec C.pt (Δ.descLift σ) t‖ • ((arcPt C.pt (Δ.descLift σ) t : HS 2) : 𝕄)
    rw [arcPt, coe_rayNormalize _ hv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
  refine ⟨Ψ.toOpenPartialHomeomorph.trans (kStraightChart κ), ?_, fun e he y hy => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source]
    exact ⟨trivial, trivial⟩
  · obtain ⟨g, hg⟩ := eventually_eq_smul_descDev h κ he hy.2
    refine ⟨g, ?_⟩
    filter_upwards [hg] with z hz
    rw [hz]
    show g • kStraightChart κ (coneMap _ z) = g • kStraightChart κ (Ψ z)
    rw [hΨ]

/-- **When the vertex of `e(𝔢(L))` is removable, the link is that of a regular point.** -/
theorem isRegular_of_isRemovable {κ : ℝ} {z : Susp (BiSusp L)}
    (hz : z ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hr : (Δ.liftedSusp.kSuspStructure κ).IsRemovable z) : C.IsRegular := by
  have h : Δ.hol = 1 := by
    by_contra hne
    exact (show (Δ.liftedSusp.kSuspStructure κ).IsSingLinePointVia z Δ from
      ⟨OpenPartialHomeomorph.refl _, trivial, hz,
        (Δ.liftedSusp.kSuspStructure κ).isIso_refl⟩).no_removable_of_hol hne hr
  refine (Δ.isRegular_iff).2 ⟨h, fun s s' hss' => ?_⟩
  obtain ⟨ψ, hzψ, hψ⟩ := hr
  obtain ⟨ε, hε, hεψ⟩ := Susp.exists_ball_subset_of_isOpen ψ.open_source hz hzψ
  -- one element of `G_κ` between the chart and the developing map, on the regular part of the ball
  have hconn := (Δ.isConnected_ball_diff_sing κ hε).isPreconnected
  obtain ⟨g, hg⟩ := exists_smul_eq_on_of_isPreconnected (G := kGroup κ 2) (e := ψ)
    (F := Δ.descDev κ) hconn (sdiff_subset.trans hεψ) fun y hy => by
      obtain ⟨e, he, hye⟩ := (Δ.liftedSusp.kSuspStructure κ).exists_chart hy.2
      obtain ⟨a, ha⟩ := eventually_eq_smul_descDev h κ he hye
      obtain ⟨b, hb⟩ := hψ e he y ⟨hεψ hy.1, hye⟩
      refine ⟨a⁻¹ * b, ?_⟩
      filter_upwards [ha, hb] with w h1 h2
      rw [mul_smul, ← h2, h1, inv_smul_smul]
  -- two points of the same image
  have hπ := Real.pi_pos
  have h2 : (0 : ℝ) < Real.pi / 2 := by positivity
  have h2' : Real.pi / 2 < Real.pi := by linarith
  have hw := Δ.tpMk_descLift_ne (Δ.E s)
  have hw' := Δ.tpMk_descLift_ne (Δ.E s')
  set y₀ : HS 2 := arcPt C.pt (Δ.descLift (Δ.E s)) (Real.pi / 2) with hy₀
  have hy₀' : tpMk C.pt (y₀ : 𝕄) ≠ 0 := tpMk_arcPt_ne_zero C.pt hw h2 h2'
  have hdir : dirOf C.pt (y₀ : 𝕄) = dirOf C.pt (Δ.descLift (Δ.E s')) := by
    rw [hy₀, dirOf_arcPt C.pt hw h2 h2', dirOf_descLift_E h, dirOf_descLift_E h, hss']
  obtain ⟨ht0, htπ⟩ := arcAngle_mem C.pt hy₀' hw'
  have hat := arcPt_arcAngle C.pt hy₀' hw' hdir
  set t' := arcAngle C.pt y₀ (Δ.descLift (Δ.E s'))
  set v := arcVec C.pt (Δ.descLift (Δ.E s)) (Real.pi / 2)
  set v' := arcVec C.pt (Δ.descLift (Δ.E s')) t'
  have hv : 0 < ‖v‖ := norm_pos_iff.2 (arcVec_ne_zero C.pt hw _)
  have hv' : 0 < ‖v'‖ := norm_pos_iff.2 (arcVec_ne_zero C.pt hw' _)
  have hvv : ‖v'‖⁻¹ • v' = ‖v‖⁻¹ • v := by
    have := congrArg (Subtype.val : HS 2 → 𝕄) hat
    rw [hy₀, arcPt, arcPt, coe_rayNormalize _ (arcVec_ne_zero C.pt hw' _),
      coe_rayNormalize _ (arcVec_ne_zero C.pt hw _)] at this
    exact this
  set m := ‖v‖⁻¹ + ‖v'‖⁻¹
  have hm : 0 < m := by positivity
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  have hr1 : 0 < ε / (2 * m) * ‖v‖⁻¹ := by positivity
  have hr2 : 0 < ε / (2 * m) * ‖v'‖⁻¹ := by positivity
  have hsum : ε / (2 * m) * ‖v‖⁻¹ + ε / (2 * m) * ‖v'‖⁻¹ = ε / 2 := by
    rw [← mul_add]; show _ * m = _; field_simp
  have hmem : ∀ x : ℝ × ℝ × ℝ, 0 < x.2.1 → x.2.1 < Real.pi → 0 < x.2.2 → x.2.2 < ε →
      Δ.kPt x ∈ Susp.ball ε \ (Δ.liftedSusp.kSuspStructure κ).sing := fun x h1 h2 h3 h4 =>
    ⟨(Real.toNNReal_lt_iff_lt_coe h3.le).2 h4, Δ.kPt_notMem_sing κ h1 h2 h3⟩
  have ha := hmem (s, Real.pi / 2, ε / (2 * m) * ‖v‖⁻¹) h2 h2' hr1 (by
    show ε / (2 * m) * ‖v‖⁻¹ < ε; linarith)
  have hb := hmem (s', t', ε / (2 * m) * ‖v'‖⁻¹) ht0 htπ hr2 (by
    show ε / (2 * m) * ‖v'‖⁻¹ < ε; linarith)
  have hab : Δ.descDev κ (Δ.kPt (s, Real.pi / 2, ε / (2 * m) * ‖v‖⁻¹)) =
      Δ.descDev κ (Δ.kPt (s', t', ε / (2 * m) * ‖v'‖⁻¹)) := by
    apply Subtype.ext
    rw [descDev_kPt h κ h2.le h2'.le hr1.le, descDev_kPt h κ ht0.le htπ.le hr2.le]
    show kStraight κ ((ε / (2 * m) * ‖v‖⁻¹) • arcVec C.pt (Δ.vlift s) (Real.pi / 2)) =
      kStraight κ ((ε / (2 * m) * ‖v'‖⁻¹) • arcVec C.pt (Δ.vlift s') t')
    rw [← descLift_E h, ← descLift_E h]
    show kStraight κ ((ε / (2 * m) * ‖v‖⁻¹) • v) = kStraight κ ((ε / (2 * m) * ‖v'‖⁻¹) • v')
    rw [mul_smul, mul_smul, hvv]
  rw [hg _ ha, hg _ hb] at hab
  have hpt := ψ.injOn (hεψ ha.1) (hεψ hb.1) (smul_left_cancel g hab)
  exact (Δ.kPt_inj ⟨h2, h2', hr1⟩ ⟨ht0, htπ, hr2⟩ hpt).1

end GammaLinkCircle.DevData

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M} {x : M} {L : Type}
  [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}

/-- **A point of a singular line is removable iff its link is the link `ℓ(p)` of a regular point**,
every `κ`, every type of link. -/
theorem SingularChartStructure.IsSingLinePointVia.isRemovable_iff (h : A.IsSingLinePointVia x Δ) :
    A.IsRemovable x ↔ C.IsRegular := by
  obtain ⟨φ, hx, hO, hφ⟩ := h
  rw [← hφ.isRemovable_iff hx]
  exact ⟨GammaLinkCircle.DevData.isRegular_of_isRemovable hO,
    fun hC => GammaLinkCircle.DevData.isRemovable_of_isRegular hC κ _⟩

/-- **A point of a singular line is regular in fact iff its link has trivial holonomy**, every `κ`:
this is the converse of `GX.SingularChartStructure.IsSingLinePointVia.no_regular_extension`. -/
theorem SingularChartStructure.IsSingLinePointVia.isRegularInFact_iff (h : A.IsSingLinePointVia x Δ) :
    A.IsRegularInFact x ↔ Δ.hol = 1 := by
  refine ⟨fun hr => by_contra fun hne => h.no_regular_extension hne hr, fun hhol => ?_⟩
  obtain ⟨φ, hx, -, hφ⟩ := h
  refine ⟨φ.source, φ.open_source.mem_nhds hx, Δ.descDev κ ∘ φ, fun y hy hys e he hye => ?_⟩
  have hys' : φ y ∉ (Δ.liftedSusp.kSuspStructure κ).sing := fun hs => hys ((hφ.1 y hy).1 hs)
  obtain ⟨e', he', hye'⟩ := (Δ.liftedSusp.kSuspStructure κ).exists_chart hys'
  obtain ⟨a, ha⟩ := GammaLinkCircle.DevData.eventually_eq_smul_descDev hhol κ he' hye'
  obtain ⟨b, hb⟩ := hφ.2 y hy hys e he hye e' he' hye'
  refine ⟨a⁻¹ * b, ?_⟩
  filter_upwards [(φ.continuousAt hy).eventually ha, hb] with z h1 h2
  rw [Function.comp_apply, mul_smul, ← h2, h1, inv_smul_smul]

/-- **The singular set, read on the links**: a point of a singular line of a singular κ-spacetime is
singular, for the maximal atlas, iff its link is not the link of a regular point. -/
theorem IsSingularKSpacetime.mem_sing_iff_link (hA : IsSingularKSpacetime κ M A)
    (h : A.IsSingLinePointVia x Δ) :
    letI := hA.toSingularGXStructure
    x ∈ Sing (kGroup κ 2) (kModel κ 2) M ↔ ¬ C.IsRegular := by
  rw [hA.existsUnique_singularGXStructure.2.2, ← h.isRemovable_iff]
  refine ⟨fun hx => hx.2, fun hr => ⟨?_, hr⟩⟩
  by_contra hx
  exact hr (SingularChartStructure.isRemovable_of_notMem hx)

/-- **A time-like line**: its points are singular iff its angle is not `2π`. -/
theorem IsSingularKSpacetime.mem_sing_iff_coneAngle (hA : IsSingularKSpacetime κ M A)
    (h : A.IsSingLinePointVia x Δ) (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) :
    letI := hA.toSingularGXStructure
    x ∈ Sing (kGroup κ 2) (kModel κ 2) M ↔ C.coneAngle ≠ 2 * Real.pi := by
  rw [hA.mem_sing_iff_link h, ne_eq, GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hp]

/-- **Massive particles are never removable**: in a singular κ-spacetime all of whose marked points are
on lines of angle less than `2π`, the singular set is the marked set. -/
theorem IsSingularKSpacetime.sing_eq_of_massive (hA : IsSingularKSpacetime κ M A)
    (hm : A.IsMassiveParticleStructure) :
    letI := hA.toSingularGXStructure
    Sing (kGroup κ 2) (kModel κ 2) M = A.sing := by
  refine (SingularChartStructure.sing_toSingularGXStructure_eq_iff hA.isSkeletal_sing).2
    fun x hx hr => ?_
  obtain ⟨L, _, C, Δ, h, -, hθ⟩ := hm x hx
  exact hθ.ne (h.isRemovable_iff.1 hr).coneAngle_eq

end Link

/-! ## 7. The line of angle `θ` -/

section ConeApex

variable (θ : ℝ) [hθ : Fact (0 < θ)] (κ : ℝ)

/-- The spacetime with one time-like line of angle `θ`, every `κ`: `e(𝔢(ℝ/θℤ))`, the line marked. -/
abbrev lineOfAngle : SingularKStructure κ (Susp (BiSusp (AddCircle θ))) :=
  (coneApexDevData θ).liftedSusp.kSuspStructure κ

theorem isSingularKSpacetime_lineOfAngle :
    IsSingularKSpacetime κ (Susp (BiSusp (AddCircle θ))) (lineOfAngle θ κ) :=
  (coneApexDevData θ).isSingularKSpacetime κ

theorem isRegular_coneApexCircle_iff : (coneApexCircle θ).IsRegular ↔ θ = 2 * Real.pi := by
  rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike (C := coneApexCircle θ) minkQ_pole_neg,
    coneAngle_coneApexCircle]

/-- **The line of angle `θ`**, `θ > 0`, every `κ`. Its marks form a line. If `θ ≠ 2π` none of them is
removable, and the singular set is the line; if `θ = 2π` all are, and the singular set is empty. -/
theorem lineOfAngle_sing :
    (lineOfAngle θ κ).sing = range (singLine (AddCircle θ)) ∧
      (θ ≠ 2 * Real.pi → (lineOfAngle θ κ).HasNoRemovableMark ∧
        (letI := (isSingularKSpacetime_lineOfAngle θ κ).toSingularGXStructure
         Sing (kGroup κ 2) (kModel κ 2) (Susp (BiSusp (AddCircle θ))) =
          range (singLine (AddCircle θ)))) ∧
      (θ = 2 * Real.pi → (∀ x, (lineOfAngle θ κ).IsRemovable x) ∧
        (letI := (isSingularKSpacetime_lineOfAngle θ κ).toSingularGXStructure
         Sing (kGroup κ 2) (kModel κ 2) (Susp (BiSusp (AddCircle θ))) = ∅)) := by
  have hs := (coneApexDevData θ).kSuspStructure_sing_eq κ
  have hA := isSingularKSpacetime_lineOfAngle θ κ
  refine ⟨hs, fun hne => ?_, fun he => ?_⟩
  · have hn : (lineOfAngle θ κ).HasNoRemovableMark := fun x hx hr => by
      rw [hs] at hx
      obtain ⟨s, rfl⟩ := hx
      exact hne ((isRegular_coneApexCircle_iff θ).1
        (((coneApexDevData θ).isSingLinePointVia_singLine κ s).isRemovable_iff.1 hr))
    refine ⟨hn, ?_⟩
    rw [← hs]
    exact (SingularChartStructure.sing_toSingularGXStructure_eq_iff hA.isSkeletal_sing).2 hn
  · have hr : ∀ x, (lineOfAngle θ κ).IsRemovable x := fun x =>
      GammaLinkCircle.DevData.isRemovable_of_isRegular ((isRegular_coneApexCircle_iff θ).2 he) κ x
    refine ⟨hr, ?_⟩
    rw [hA.existsUnique_singularGXStructure.2.2]
    exact eq_empty_iff_forall_notMem.2 fun x hx => hx.2 (hr x)

/-- **Regular in fact is weaker than removable**: on the line of angle `4π`, every `κ`, every point is
regular in fact (the developing map of the complement of the line extends to the line), and no mark is
removable. So the marked points that are not regular in fact form the empty set, and the singular set
is the whole line. -/
theorem coneApex_isRegularInFact_and_hasNoRemovableMark :
    haveI : Fact (0 < 4 * Real.pi) := ⟨by positivity⟩
    (∀ x, (lineOfAngle (4 * Real.pi) κ).IsRegularInFact x) ∧
      (lineOfAngle (4 * Real.pi) κ).HasNoRemovableMark ∧
      (letI := (isSingularKSpacetime_lineOfAngle (4 * Real.pi) κ).toSingularGXStructure
       {x ∈ (lineOfAngle (4 * Real.pi) κ).sing | ¬ (lineOfAngle (4 * Real.pi) κ).IsRegularInFact x} ≠
        Sing (kGroup κ 2) (kModel κ 2) (Susp (BiSusp (AddCircle (4 * Real.pi))))) := by
  haveI : Fact (0 < 4 * Real.pi) := ⟨by positivity⟩
  have hne : 4 * Real.pi ≠ 2 * Real.pi := by
    have := Real.pi_pos; intro h; linarith
  obtain ⟨hs, h1, -⟩ := lineOfAngle_sing (4 * Real.pi) κ
  have hhol : (coneApexDevData (4 * Real.pi)).hol = 1 := by
    show coneApexRot (4 * Real.pi) = 1
    have hexp : Circle.exp (4 * Real.pi) = 1 := by
      rw [show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, Circle.exp_add, Circle.exp_two_pi,
        one_mul]
    refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun v => ?_))
    show minkSpaceRot (Circle.exp (4 * Real.pi)) v = v
    rw [hexp, minkSpaceRot_apply]
    simp [spaceRot]
  have hr : ∀ x, (lineOfAngle (4 * Real.pi) κ).IsRegularInFact x := fun x => by
    by_cases hx : x ∈ (lineOfAngle (4 * Real.pi) κ).sing
    · rw [hs] at hx
      obtain ⟨s, rfl⟩ := hx
      exact ((coneApexDevData (4 * Real.pi)).isSingLinePointVia_singLine κ s).isRegularInFact_iff.2
        hhol
    · exact SingularChartStructure.isRegularInFact_of_notMem hx
  refine ⟨hr, (h1 hne).1, fun h => ?_⟩
  rw [(h1 hne).2] at h
  obtain ⟨-, h2⟩ := h.symm.subset (mem_range_self 0)
  exact h2 (hr _)

/-- **An instance where nothing is removable**, every `κ`: the line of angle `π`, a massive particle. The
maximal atlas finds the line, and the two notions of isomorphism agree for this spacetime. -/
theorem exists_hasNoRemovableMark :
    ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularKStructure κ M)
      (h : IsSingularKSpacetime κ M A), A.IsMassiveParticleStructure ∧ A.sing.Nonempty ∧
      A.HasNoRemovableMark ∧
      (letI := h.toSingularGXStructure
       Sing (kGroup κ 2) (kModel κ 2) M = A.sing) := by
  haveI : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hπ := Real.pi_pos
  have hne : Real.pi ≠ 2 * Real.pi := by intro h; linarith
  obtain ⟨hs, h1, -⟩ := lineOfAngle_sing Real.pi κ
  refine ⟨_, inferInstance, lineOfAngle Real.pi κ, isSingularKSpacetime_lineOfAngle Real.pi κ,
    fun x hx => ?_, by rw [hs]; exact range_nonempty _, (h1 hne).1, (h1 hne).2.trans hs.symm⟩
  rw [hs] at hx
  obtain ⟨s, rfl⟩ := hx
  exact ⟨_, inferInstance, _, coneApexDevData Real.pi,
    (coneApexDevData Real.pi).isSingLinePointVia_singLine κ s, minkQ_pole_neg, by
      rw [coneAngle_coneApexCircle]; linarith⟩

end ConeApex

end GX
