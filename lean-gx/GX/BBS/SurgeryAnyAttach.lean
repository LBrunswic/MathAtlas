import GX.BBS.SurgeryAnyTime
import GX.BBS.InteractionClauseCauchy

/-!
# The future of a collision is added to a spacetime, and the Cauchy surface stays one

Research target `T-gx-surgery-any-collision` (`roadmap/roadmap.toml`), third file of four, for `thm:surgery` and `thm:freedom` of `lectures/particles/13-anti-de-sitter.tex`. No ledger label is claimed. 0 `sorry`.

## Main declarations (namespace `GX.SurgeryAnyCollision`)

* `IsPlace A B V δ r Φ`, **a place for a collision** in a spacetime `N`: an open part of `N` is, by `Φ`, a tube about the vertex `o` of `e(Σ)` less the closed future cone of `o`, and the images of the smaller closed tubes are closed in `N`.
* `exists_attached`, `IsAttached`: then `X = N ∪ tube` is a Hausdorff, second countable singular AdS spacetime, in which the collision is added with its future.
* `IsAttached.isCauchySurfaceV`, **the initial surface**: a Cauchy surface `Z` of `N` which stays away from the future cone is a Cauchy surface of `X`, for the causal curves of record. `IsAttached.past_set`: `N` is a past set of `X`. `IsAttached.hasClause`: the clause at the new collision is
  automatic. `N` may have other collisions.
* `extensible_of_future`: no causal curve is trapped in the closed future cone of `o`, it goes on in the past.
* **The place of a point of a particle.** `M` is globally hyperbolic without collision, `p` a point of a particle of angle `θ`. `exists_cone_tube`: in a small tube the future of `p` is its closed cone. `exists_place`: if `e(Σ)` is read in `𝒫_θ` off a part of the open future cone,
  `notAfter hA hZ p = M ∖ J⁺(p)` has a place for the collision. `eventually_notMem`: a closed set without point after `p` stays away from the future cone.

## The proof

*Hausdorff.* A sequence of the overlap which converges in the tube stays in a smaller closed tube, so its limit in `N`, if any, is in the overlap.
*The surface is met.* An inextensible causal curve of `X` which is once in `N` was always in `N` before. Its part in `N` is inextensible in `N` (`GX.InteractionExtension.inextendible_first`), so it meets `Z`. A curve which is never in `N` is in the closed future cone, where the time function of
`SurgeryAnyTime.lean` increases. Followed to the past it is at `o`, or it tends to `o`, or it stays in a compact set off `o`, where there is no imprisonment. In the three cases it goes on.
*The tube of `p`.* A causal curve from `p` which leaves the tube leaves it by the top, where a time function of `M` is larger than near `p`; so it does not come back.

## Hypothesis checklist

| the target | here |
|---|---|
| « a particle spacetime » | ✓ for `exists_place`: `IsParticleStructure`, a Cauchy surface of record, any angles; ⚠ Hausdorff and second countable (DEC-338 (a)). For `exists_attached`: any singular AdS spacetime `N` |
| « the initial surface before it » | ✓ no point of `Z` is after `p` |
| « a Cauchy surface » of a spacetime with a collision | ✓ `GX.CollisionCauchy.IsCauchySurfaceV`, l.2451 of BBS for the curves of record |

## SCOPE (disclosed)

* **(a)** `exists_place` is for the scatterings in which one particle arrives. If several arrive, the past cone of `p` has to be changed too, and a place in such a spacetime is not built here. `exists_attached` and `isCauchySurfaceV` do not ask it.
* **(b)** Smoothness of `Z` in `X` is that of record, `C¹` off the lines; `Z` is not changed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. The gluing follows `GX.CollisionGlue.exists_collision`, `extensible_of_future` follows `GX.CollisionCauchy.IsCollisionChart.extensible_of_past`, and `meets` and `isCauchySurfaceV` follow `GX.InteractionExtension.IsExtensionData`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped NNReal
open GX.SphHemiCone GX.SurgeryKey GX.AdSCover GX.SurgeryExample GX.SurgerySlice GX.SliceFlat
open GX.SingularChartStructure GX.CylindricalRetract GX.CauchySmoothing GX.CollisionGlue GX.CollisionCauchy GX.ConeValue GX.InextensibleCurves
open GX.AnnulusNormalForm (leafSign leafSign_sq)

namespace GX.SurgeryAnyCollision

universe u v

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The future cone of the collision is attached to a spacetime -/

section Attach

variable {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {θ : ℝ} [hθ0 : Fact (0 < θ)] {β : Set Bool}
  {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} {V : Susp S → 𝕄} {δ r : ℝ} {N : Type u} [TopologicalSpace N] {A : SingularKStructure (-1) N} {Φ : OpenPartialHomeomorph (Susp S) N}

/-- **The tube about the vertex** of `e(Σ)`: static time less than `δ`, distance to the line less than `r`. -/
def tube (V : Susp S → 𝕄) (δ r : ℝ) : Set (Susp S) := {z | |tm (V z)| < δ ∧ rd (V z) < r}

/-- **A place for a collision** in a spacetime `N`: `Φ` is an isomorphism of record from the tube of `e(Σ)` less the closed future cone of the vertex onto an open part of `N`, and the image of every smaller closed
tube is closed in `N`: `N` has no point where the vertex or the future cone should be. -/
structure IsPlace (A : SingularKStructure (-1) N) (B : LiftedSingularHSStructure S) (V : Susp S → 𝕄) (δ r : ℝ) (Φ : OpenPartialHomeomorph (Susp S) N) : Prop where
  iso : (B.kSuspStructure (-1)).IsIso A Φ
  source : Φ.source = {z | z ∈ tube V δ r ∧ tm (V z) < rd (V z)}
  closed : ∀ δ' < δ, ∀ r' < r, IsClosed (Φ '' {z | z ∈ Φ.source ∧ |tm (V z)| ≤ δ' ∧ rd (V z) ≤ r'})
  pos : 0 < δ ∧ δ ≤ r ∧ r < Real.pi / 2

/-- **`N` with the closed future cone of the vertex**: `i` embeds `N`, `K` reads the tube of `e(Σ)`; they cover `X`, they agree through `Φ`, and a point of the tube is in `N` if and only if it is not in the closed future cone. -/
structure IsAttached {X : Type*} [TopologicalSpace X] (A : SingularKStructure (-1) N) (B : LiftedSingularHSStructure S) (V : Susp S → 𝕄) (δ r : ℝ) (Φ : OpenPartialHomeomorph (Susp S) N)
    (Ax : SingularKStructure (-1) X) (i : N → X) (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X) : Prop where
  spacetime : IsSingularAdSSpacetime X Ax
  countable : SecondCountableTopology X
  emb : A.IsIsometricEmbedding Ax i
  iso : (B.kSuspStructure (-1)).IsIso Ax K
  source : K.source = tube V δ r
  cover : ∀ x, x ∈ range i ∨ x ∈ K.target
  glue : ∀ z ∈ Φ.source, K z = i (Φ z)
  mem_iff : ∀ z ∈ K.source, K z ∈ range i ↔ tm (V z) < rd (V z)
  vertex : ∀ z ∈ (Susp.O : Set (Susp S)), K z = p₀
  interaction : Ax.IsInteraction p₀

theorem isOpen_tube [CompactSpace S] (h : IsModel B ω β J V) : IsOpen (tube V δ r) :=
  (isOpen_lt (continuous_tm.comp h.continuous).abs continuous_const).inter (isOpen_lt (continuous_rd.comp h.continuous) continuous_const)

theorem IsPlace.mem_tube (hP : IsPlace A B V δ r Φ) (h : IsModel B ω β J V) {z : Susp S} (hz : z ∈ (Susp.O : Set (Susp S))) : z ∈ tube V δ r := by
  show |tm (V z)| < δ ∧ rd (V z) < r
  rw [h.vertex hz, tm_zero, rd_zero, abs_zero]; exact ⟨hP.pos.1, hP.pos.1.trans_le hP.pos.2.1⟩

theorem exists_attached [T2Space N] [SecondCountableTopology N] [Nonempty S] (hN : IsSingularAdSSpacetime N A) (hB : IsLiftedSingularHSSurface S B) (hS : Nonempty (S ≃ₜ Sph2)) (h : IsModel B ω β J V)
    (hI : ∀ x ∈ (Susp.O : Set (Susp S)), (B.kSuspStructure (-1)).IsInteraction x) (hP : IsPlace A B V δ r Φ) (hne : Φ.source.Nonempty) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (Ax : SingularKStructure (-1) X) (i : N → X) (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X), IsAttached A B V δ r Φ Ax i K p₀ := by
  haveI : CompactSpace S := hS.some.symm.compactSpace
  have hE := LiftedSingularHSStructure.isSingularKSpacetime (-1) hB hS.some
  haveI : T2Space (Susp S) := hE.1.t2Space
  let C₀ : Opens (Susp S) := ⟨tube V δ r, isOpen_tube h⟩
  let W : Opens (Susp S) := ⟨Φ.source, Φ.open_source⟩
  have hWC : W ≤ C₀ := fun z hz => by have : z ∈ Φ.source := hz; rw [hP.source] at this; exact this.1
  obtain ⟨o⟩ : Nonempty (Susp.O : Set (Susp S)) := ⟨⟨Susp.mk (Classical.arbitrary S, 0), rfl⟩⟩
  have hOC : ∀ x ∈ (Susp.O : Set (Susp S)), x ∈ C₀ := fun x hx => hP.mem_tube h hx
  haveI : Nonempty C₀ := ⟨⟨_, hOC _ o.2⟩⟩
  haveI : Nonempty W := by obtain ⟨z, hz⟩ := hne; exact ⟨⟨z, hz⟩⟩
  have h₁ : ((B.kSuspStructure (-1)).restrictOpens W).IsIsoEmbedding A fun y : W => Φ y := by
    have k1 := isIsoEmbedding_restrict hP.iso (W := W) (V := ⊤) subset_rfl fun _ _ => trivial
    exact k1.comp (A.isIsoEmbedding_restrictOpens_val ⊤ (h := ⟨⟨Φ (Classical.arbitrary W), trivial⟩⟩))
  have h₂ := (B.kSuspStructure (-1)).isIsoEmbedding_opensIncl hWC
  set j₁ : W → N := fun z => Φ z with hj₁
  have i₁ := h₁.isOpenEmbedding.injective
  have i₂ := h₂.isOpenEmbedding.injective
  have hc1 := continuous_tm.comp (h.continuous.comp (continuous_subtype_val (p := (· ∈ C₀))))
  have hc2 := continuous_rd.comp (h.continuous.comp (continuous_subtype_val (p := (· ∈ C₀))))
  -- Hausdorff
  have hT : T2Space (Causal.Gluing j₁ (opensIncl hWC)) := by
    refine (Causal.Gluing.t2Space_iff h₁.isOpenEmbedding h₂.isOpenEmbedding).2 ⟨inferInstance, inferInstance, ?_⟩
    rw [← closure_subset_iff_isClosed]
    rintro ⟨a, b⟩ hab
    obtain ⟨hb1, hb2⟩ : |tm (V b)| < δ ∧ rd (V b) < r := b.2
    obtain ⟨δ', hδ1, hδ2⟩ := exists_between hb1
    obtain ⟨r', hr1, hr2⟩ := exists_between hb2
    have hNo : IsOpen {q : N × C₀ | |tm (V q.2)| < δ' ∧ rd (V q.2) < r'} :=
      (isOpen_lt (hc1.comp continuous_snd).abs continuous_const).inter (isOpen_lt (hc2.comp continuous_snd) continuous_const)
    have ha : a ∈ Φ '' {z | z ∈ Φ.source ∧ |tm (V z)| ≤ δ' ∧ rd (V z) ≤ r'} := by
      have k1 := hNo.inter_closure ⟨show ((a, b) : N × C₀) ∈ _ from ⟨hδ1, hr1⟩, hab⟩
      have k2 : ({q : N × C₀ | |tm (V q.2)| < δ' ∧ rd (V q.2) < r'} ∩ Causal.Gluing.graph j₁ (opensIncl hWC)) ⊆ (fun q : N × C₀ => q.1) ⁻¹' (Φ '' {z | z ∈ Φ.source ∧ |tm (V z)| ≤ δ' ∧ rd (V z) ≤ r'}) := by
        rintro _ ⟨⟨k3, k4⟩, w, rfl⟩
        exact ⟨w, ⟨w.2, le_of_lt k3, le_of_lt k4⟩, rfl⟩
      exact closure_minimal k2 ((hP.closed δ' hδ2 r' hr2).preimage continuous_fst) k1
    obtain ⟨z, ⟨hz, -, -⟩, hza⟩ := ha
    let w₀ : W := ⟨z, hz⟩
    have hw₀ : j₁ w₀ = a := hza
    have hwb : opensIncl hWC w₀ = b := by
      by_contra hne
      obtain ⟨O₁, O₂, hO₁, hO₂, k1, k2, hd⟩ := t2_separation hne
      have k3 : j₁ '' (opensIncl hWC ⁻¹' O₁) ∈ 𝓝 a := by
        rw [← hw₀]
        exact (h₁.isOpenEmbedding.isOpenMap _ (hO₁.preimage h₂.isOpenEmbedding.continuous)).mem_nhds ⟨w₀, k1, rfl⟩
      obtain ⟨_, ⟨⟨w₁, k4, k5⟩, k6⟩, w₂, rfl⟩ := mem_closure_iff_nhds.1 hab _ (prod_mem_nhds k3 (hO₂.mem_nhds k2))
      obtain rfl := i₁ k5
      exact disjoint_left.1 hd k4 k6
    exact ⟨w₀, Prod.ext hw₀ hwb⟩
  haveI : Nonempty N := ⟨j₁ (Classical.arbitrary W)⟩
  set Ax := SingularChartStructure.glue h₁ h₂ with hAx
  have hI₂ : ((B.kSuspStructure (-1)).restrictOpens C₀).IsIso Ax _ := SingularChartStructure.isIso_glue_ι₂ h₁ h₂
  obtain ⟨K, K1, K2, K3, K4⟩ := exists_reading (N := C₀) inferInstance (isIsoEmbedding_glue_ι₂ h₁ h₂)
  refine ⟨_, inferInstance, Ax, Causal.Gluing.ι₁ j₁ (opensIncl hWC), K, K o, ?_, ?_, isIsoEmbedding_glue_ι₁ h₁ h₂, K4, K1, fun x => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · exact isSingularKSpacetime_glue h₁ h₂ hT hN (hE.restrictOpens C₀)
  · haveI : SecondCountableTopology (Susp S) := (suspHomeoR3 hS.some).secondCountableTopology
    have e₁ := (isIsoEmbedding_glue_ι₁ h₁ h₂).isOpenEmbedding
    have e₂ := (isIsoEmbedding_glue_ι₂ h₁ h₂).isOpenEmbedding
    let U : Bool → Set (Causal.Gluing j₁ (opensIncl hWC)) := fun b => if b then range (Causal.Gluing.ι₁ j₁ (opensIncl hWC)) else range (Causal.Gluing.ι₂ j₁ (opensIncl hWC))
    haveI : ∀ b, SecondCountableTopology (U b) := fun b => by
      cases b
      · exact e₂.isEmbedding.toHomeomorph.symm.secondCountableTopology
      · exact e₁.isEmbedding.toHomeomorph.symm.secondCountableTopology
    refine secondCountableTopology_of_countable_cover (U := U) (fun b => ?_) (eq_univ_of_forall fun x => mem_iUnion.2 ?_)
    · cases b
      exacts [e₂.isOpen_range, e₁.isOpen_range]
    · rcases Causal.Gluing.exists_ι x with ⟨u, rfl⟩ | ⟨c, rfl⟩
      exacts [⟨true, mem_range_self u⟩, ⟨false, mem_range_self c⟩]
  · rcases Causal.Gluing.exists_ι x with ⟨u, rfl⟩ | ⟨c, rfl⟩
    exacts [Or.inl (mem_range_self u), Or.inr (K2 ▸ mem_range_self c)]
  · have e : K z = _ := K3 ⟨z, hWC hz⟩
    rw [e]; exact (Causal.Gluing.ι₁_j₁ (j₁ := j₁) (j₂ := opensIncl hWC) ⟨z, hz⟩).symm
  · have hz' : z ∈ C₀ := by rw [K1] at hz; exact hz
    have e : K z = _ := K3 ⟨z, hz'⟩
    rw [e]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨w, -, k2⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff i₁ i₂).1 hu
      have k3 : (w : Susp S) = z := congrArg Subtype.val k2
      have k4 : (w : Susp S) ∈ Φ.source := w.2
      rw [hP.source] at k4
      rw [← k3]; exact k4.2
    · intro hlt
      have hzW : z ∈ W := by show z ∈ Φ.source; rw [hP.source]; exact ⟨hz', hlt⟩
      exact ⟨Φ z, Causal.Gluing.ι₁_j₁ (j₁ := j₁) (j₂ := opensIncl hWC) ⟨z, hzW⟩⟩
  · rw [Susp.eq_of_mem_O hz o.2]
  · refine isInteraction_of_isIso K4 (by rw [K1]; exact hOC _ o.2) (hI _ o.2)

end Attach

/-! ## 2. A causal curve in the closed future cone goes on in the past -/

section Trapped

variable {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {θ : ℝ} [hθ0 : Fact (0 < θ)] {β : Set Bool}
  {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} {V : Susp S → 𝕄} {δ r : ℝ}

/-- **From the vertex a causal curve goes in every open set**, and one comes to it. -/
theorem exists_curve_vertex (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω) (hI : ∀ x ∈ (Susp.O : Set (Susp S)), (B.kSuspStructure (-1)).IsInteraction x) (b : Bool)
    (hne : (B.toSingular.hypPart b).Nonempty) {N : Set (Susp S)} (hN : IsOpen N) {x₀ : Susp S} (hx₀ : x₀ ∈ (Susp.O : Set (Susp S))) (hxN : x₀ ∈ N) :
    ∃ γ, (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ ∧ γ (if b then 0 else 1) = x₀ ∧ γ (if b then 1 else 0) ∉ (Susp.O : Set (Susp S)) ∧ ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ N := by
  obtain ⟨y, hy, hys⟩ := (dense_compl_sing hB).inter_open_nonempty _ (B.toSingular.isOpen_hypPart b) hne
  have hyr : y ∈ B.hypRegion b := ⟨hys, fun a ha hya => (LiftedSingularHSStructure.IsDir.hypCone_iff hω (Or.inr ⟨a, ha, hya, rfl⟩) b).2 hy⟩
  obtain ⟨γ, hγ, h0, -⟩ := B.suspCone_subset_vRadial hx₀ b (y := Susp.mk (y, 1)) ⟨(y, 1), ⟨hyr, (one_pos : (0 : ℝ≥0) < 1)⟩, rfl⟩
  have hint : ∀ x ∈ (Susp.O : Set (Susp S)), ¬ (B.kSuspStructure (-1)).IsSingLinePoint x := fun x hx => (isInteraction_iff.1 (hI x hx)).2
  have hγc : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ := (B.isCurveV_of_isVCurve hint hγ).isCurve.mono fun _ _ => KLt.kle
  have i0 : (if b then (0 : ℝ) else 1) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
  have hs0 : γ (if b then 0 else 1) ∈ (B.kSuspStructure (-1)).sing := Or.inl (h0 ▸ hx₀)
  obtain ⟨hO, ε, hε, hcl⟩ := hγ.2.2 _ i0 hs0
  obtain ⟨ε', hε', hw⟩ := exists_parWin_mapsTo hγ.1 i0 (hN.mem_nhds (h0 ▸ hxN))
  obtain ⟨d, hd0, hd1, hdε, hdε'⟩ : ∃ d, 0 < d ∧ d ≤ 1 ∧ d < ε ∧ d < ε' :=
    ⟨min 1 (min (ε / 2) (ε' / 2)), lt_min one_pos (lt_min (by linarith) (by linarith)), min_le_left _ _,
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith), ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)⟩
  cases b
  · simp only [Bool.false_eq_true, if_false] at *
    refine ⟨fun s => γ (1 - d + (1 - (1 - d)) * s), hγc.comp_affine (by linarith) (by linarith) le_rfl, by simp [h0], fun h1 => ?_, fun s hs => hw _ ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
    · simp only [mul_zero, add_zero] at h1
      exact not_klt_kBase_self (hcl (1 - d) ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ 1 ⟨⟨by linarith, by linarith⟩, i0⟩ (by linarith) (Or.inr hO) _ _ (Or.inr ⟨h1, rfl⟩) (Or.inr ⟨hO, rfl⟩))
    all_goals nlinarith [hs.1, hs.2]
  · simp only [if_true] at *
    refine ⟨fun s => γ (0 + (d - 0) * s), hγc.comp_affine le_rfl hd0 hd1, by simp [h0], fun h1 => ?_, fun s hs => hw _ ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
    · simp only [sub_zero, mul_one, zero_add] at h1
      exact not_klt_kBase_self (hcl 0 ⟨⟨by linarith, by linarith⟩, i0⟩ d ⟨⟨by linarith, by linarith⟩, hd0.le, hd1⟩ hd0 (Or.inl hO) _ _
        (Or.inr ⟨hO, rfl⟩) (Or.inr ⟨h1, rfl⟩))
    all_goals nlinarith [hs.1, hs.2]

/-- `e(Σ)` less its vertex is a spacetime of particles. -/
theorem isParticleStructure_off (hB : IsLiftedSingularHSSurface S B) (ht : ∀ σ ∈ B.sing, ∃ b, σ ∈ B.toSingular.singPiece (hypPiece b)) {Y : Opens (Susp S)}
    (hY : ∀ z ∈ Y, z ∉ (Susp.O : Set (Susp S))) : ((B.kSuspStructure (-1)).restrictOpens Y).IsParticleStructure := by
  intro z hz
  have hzs : (z : Susp S) ∈ (B.kSuspStructure (-1)).sing := hz
  have hr := Susp.notMem_O_iff.1 (hY z z.2)
  have hσ : (z : Susp S).dir ∈ B.sing := (LiftedSingularHSStructure.mem_kSuspSing_iff_dir hr).1 hzs
  obtain ⟨L, tL, C, Δ, h1, h2⟩ := BigBangFuture.exists_ray_link hB (-1) hσ
  obtain ⟨b, hb⟩ := ht _ hσ
  exact ⟨L, tL, C, Δ, (h2 z (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, rfl⟩)).restrictOpens, minkQ_lt_zero_of_mem_hypPiece ((SingularHSStructure.mem_singPiece_hypPiece_iff.1 hb).2 L tL C h1)⟩

/-- **No causal curve is trapped in the closed future cone of the vertex**: one that stays in it goes on in the past. -/
theorem extensible_of_future [T2Space S] [CompactSpace S] [T2Space (Susp S)] (hB : IsLiftedSingularHSSurface S B) (ht : ∀ σ ∈ B.sing, ∃ b, σ ∈ B.toSingular.singPiece (hypPiece b)) (h : IsModel B ω β J V)
    (hI : ∀ x ∈ (Susp.O : Set (Susp S)), (B.kSuspStructure (-1)).IsInteraction x) (hne : (B.toSingular.hypPart false).Nonempty)
    (hpos : 0 < δ ∧ δ ≤ r ∧ r < Real.pi / 2) {C₀ : Opens (Susp S)} (hC₀ : (C₀ : Set (Susp S)) = tube V δ r) {I : Set ℝ} {c : ℝ → C₀}
    (hc : (leCausality ((B.kSuspStructure (-1)).restrictOpens C₀)).CausalCurveIn ⊤ I c) (hκ : ∀ s ∈ I, rd (V (c s)) ≤ tm (V (c s))) :
    (leCausality ((B.kSuspStructure (-1)).restrictOpens C₀)).Extensible ⊤ I c := by
  set E₀ := (B.kSuspStructure (-1)).restrictOpens C₀ with hE₀
  have hmem : ∀ z : C₀, |tm (V z)| < δ ∧ rd (V z) < r := fun z => by have : (z : Susp S) ∈ (C₀ : Set (Susp S)) := z.2; rw [hC₀] at this; exact this
  have hmem' : ∀ z : Susp S, |tm (V z)| < δ → rd (V z) < r → z ∈ C₀ := fun z h1 h2 => by rw [← SetLike.mem_coe, hC₀]; exact ⟨h1, h2⟩
  have hOC : ∀ x ∈ (Susp.O : Set (Susp S)), x ∈ C₀ := fun x hx => hmem' x (by rw [h.vertex hx, tm_zero, abs_zero]; exact hpos.1) (by rw [h.vertex hx, rd_zero]; exact hpos.1.trans_le hpos.2.1)
  have hπ : ∀ z : C₀, |tm (V z)| < Real.pi / 2 := fun z => (hmem z).1.trans (hpos.2.1.trans_lt hpos.2.2)
  have hstrict : ∀ x y : C₀, (leCausality E₀).le ⊤ x y → x = y ∨ tm (V x) < tm (V y) := fun x y hxy => by
    obtain ⟨γ, hγ, -, rfl, rfl⟩ := (CollisionCauchy.le_iff (by norm_num)).1 hxy
    rcases h.strict (fun s => (γ s : Susp S)) ((isCurve_restrictOpens_iff (isKInvariant_kle _)).1 hγ) 0 1 le_rfl zero_le_one le_rfl (fun s _ => hπ _) with h1 | h1
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr h1
  have hcaus : (leCausality E₀).IsCausal := fun x y h1 h2 => by
    rcases hstrict x y h1 with h3 | h3
    · exact h3
    rcases hstrict y x h2 with h4 | h4
    · exact h4.symm
    · exact absurd h3 (not_lt.2 h4.le)
  have hmono : ∀ s ∈ I, ∀ s' ∈ I, s ≤ s' → tm (V (c s)) ≤ tm (V (c s')) := fun s hs s' hs' h1 => by
    rcases hstrict _ _ (hc.le_of_le hs hs' h1) with e | e
    · rw [e]
    · exact e.le
  have htm0 : ∀ s ∈ I, 0 ≤ tm (V (c s)) := fun s hs => (rd_nonneg _).trans (hκ s hs)
  obtain ⟨s₁, hs₁⟩ := hc.nonempty
  haveI hSne : Nonempty S := ⟨(c s₁ : Susp S).dir⟩
  have hOv : Susp.mk (Classical.arbitrary S, 0) ∈ (Susp.O : Set (Susp S)) := rfl
  set o : C₀ := ⟨Susp.mk (Classical.arbitrary S, 0), hOC _ hOv⟩ with ho
  haveI : Nonempty C₀ := ⟨o⟩
  have hoI : E₀.IsInteraction o := by
    have hR := (B.kSuspStructure (-1)).isIso_restrictOpens_incl C₀ inferInstance
    have h1 := isInteraction_of_isIso hR.symm (z := (o : Susp S)) (by rw [OpenPartialHomeomorph.symm_source, Opens.openPartialHomeomorphSubtypeCoe_target]; exact o.2) (hI _ hOv)
    have e : (C₀.openPartialHomeomorphSubtypeCoe inferInstance).symm (o : Susp S) = o := (C₀.openPartialHomeomorphSubtypeCoe inferInstance).left_inv (x := o) (by rw [Opens.openPartialHomeomorphSubtypeCoe_source]; trivial)
    rwa [e] at h1
  have hzero : ∀ s ∈ I, tm (V (c s)) ≤ 0 → c s = o := fun s hs h1 => by
    have h2 := h.mem_O_of_tm_rd (z := c s) (le_antisymm h1 (htm0 s hs)) (le_antisymm ((hκ s hs).trans h1) (rd_nonneg _))
    exact Subtype.ext (Susp.eq_of_mem_O h2 hOv)
  -- a point before the vertex
  obtain ⟨q, hq, hqne⟩ : ∃ q, (leCausality E₀).le ⊤ q o ∧ q ≠ o := by
    obtain ⟨γ, hγ, h0, h1, h2⟩ := exists_curve_vertex hB h.rays hI false hne C₀.isOpen hOv (hOC _ hOv)
    simp only [Bool.false_eq_true, if_false] at h0 h1
    classical
    let γ' : ℝ → C₀ := fun s => if hs : γ s ∈ C₀ then ⟨γ s, hs⟩ else o
    have hγ' : ∀ s ∈ Icc (0 : ℝ) 1, (γ' s : Susp S) = γ s := fun s hs => by simp only [γ', dif_pos (show γ s ∈ C₀ from h2 s hs)]
    have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine ⟨γ' 0, (CollisionCauchy.le_iff (by norm_num)).2 ⟨γ', (isCurve_restrictOpens_iff (isKInvariant_kle _)).2 (isCurve_congr hγ hγ'), fun _ _ => trivial, rfl, Subtype.ext ((hγ' 1 i1).trans h0)⟩, fun e => h1 ?_⟩
    rw [← hγ' 0 i0, e]; exact hOv
  by_cases hv : ∃ s ∈ I, c s = o
  · obtain ⟨s₀, hs₀, hsv⟩ := hv
    refine GX.CauchyTrap.extensible_of_le_past causallyArcConnected hcaus hc hq hqne fun N hN => ⟨s₀, hs₀, fun s hs hss => ?_⟩
    have h1 : c s = o := hzero s hs (by
      have := hmono s hs s₀ hs₀ hss
      rwa [hsv, h.vertex hOv, tm_zero] at this)
    rw [h1]; exact (leCausality E₀).le_refl hN
  push Not at hv
  by_cases hlim : ∀ a > 0, ∃ s ∈ I, tm (V (c s)) < a
  · -- the curve comes from the vertex
    refine GX.CauchyTrap.extensible_of_le_past causallyArcConnected hcaus hc hq hqne
      (InteractionMaximal.le_of_tendsto_start (by norm_num) hoI hc (fun b hb => ?_) fun N hN => ?_)
    · refine hv b hb.1 (hzero b hb.1 ?_)
      by_contra hn
      obtain ⟨s, hs, h1⟩ := hlim _ (not_le.1 hn)
      exact absurd (hmono b hb.1 s hs (hb.2 hs)) (not_le.2 h1)
    · have hNo : IsOpen (Subtype.val '' (N : Set C₀)) := C₀.isOpen.isOpenMap_subtype_val _ N.isOpen
      obtain ⟨ε, hε, h1⟩ := h.exists_tube_subset hNo hOv ⟨o, hN, rfl⟩
      obtain ⟨s₀, hs₀, h2⟩ := hlim ε hε
      refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
      have h3 := hmono s hs s₀ hs₀ hss
      obtain ⟨z, hz, hz'⟩ := h1 (c s) (by rw [abs_of_nonneg (htm0 s hs)]; linarith) (by linarith [hκ s hs])
      rw [← Subtype.ext hz']; exact hz
  -- the curve stays in a compact set off the vertex
  push Not at hlim
  obtain ⟨ℓ, hℓ, hle⟩ := hlim
  let Y : Opens (Susp S) := ⟨(C₀ : Set (Susp S)) \ Susp.O, C₀.isOpen.sdiff (isClosed_singleton.preimage Susp.continuous_r)⟩
  have hcO : ∀ s ∈ I, (c s : Susp S) ∈ Y := fun s hs => ⟨(c s).2, fun h1 => hv s hs (Subtype.ext (Susp.eq_of_mem_O h1 hOv))⟩
  haveI hYne : Nonempty Y := ⟨⟨_, hcO s₁ hs₁⟩⟩
  classical
  let d : ℝ → Y := fun s => if hs : s ∈ I then ⟨_, hcO s hs⟩ else ⟨_, hcO s₁ hs₁⟩
  have hd : ∀ s ∈ I, (d s : Susp S) = c s := fun s hs => by simp only [d, dif_pos hs]
  set AY := (B.kSuspStructure (-1)).restrictOpens Y with hAY
  have hpart : AY.IsParticleStructure := isParticleStructure_off hB ht fun z hz => hz.2
  let CY := AY.adsParticleCausality hpart
  have hCY : CY.toPrecausality = AY.precausality := rfl
  have hYt : ∀ z : Y, |tm (V z)| < Real.pi / 2 := fun z => hπ ⟨z, z.2.1⟩
  have hstrY : ∀ x y : Y, CY.le ⊤ x y → x ≠ y → tm (V x) < tm (V y) := fun x y hxy hne => by
    obtain ⟨γ, hγ, -, rfl, rfl⟩ := (GX.CauchyPrinted.transGen_curveJoin_iff_all (isKInvariant_kle (-1)) (isLocTrans_kle_of_nonpos (by norm_num))).1
      ((le_iff_of_toPrecausality hCY _ _ _).1 hxy)
    exact (h.strict (fun s => (γ s : Susp S)) ((isCurve_restrictOpens_iff (isKInvariant_kle _)).1 hγ) 0 1 le_rfl zero_le_one le_rfl (fun s _ => hYt _)).resolve_left fun e => hne (Subtype.ext e)
  have hdc : IsCausalCurveOver AY I d := by
    refine ⟨hc.nonempty, hc.ordConnected, fun a ha b hb hab => (isCurve_restrictOpens_iff (isKInvariant_kle _)).2 ?_⟩
    have hin : ∀ u ∈ Icc (0 : ℝ) 1, a + (b - a) * u ∈ I := fun u hu => hc.ordConnected.out ha hb ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    exact isCurve_congr ((isCurve_restrictOpens_iff (isKInvariant_kle _)).1 (((CollisionCauchy.causalCurveIn_iff (by norm_num)).1 hc).2.2 a ha b hb hab)) fun u hu => hd _ (hin u hu)
  set t₁ := tm (V (c s₁)) with ht₁
  have hcV := h.continuous
  have ht₁δ : t₁ < δ := (abs_lt.1 (hmem (c s₁)).1).2
  have hcomp : IsCompact {z : Y | ℓ ≤ tm (V z) ∧ tm (V z) ≤ t₁ ∧ rd (V z) ≤ tm (V z)} := by
    have h3 := h.isCompact_tube (δ := t₁) (r := t₁) (by linarith [hpos.2.1, hpos.2.2]) (by linarith [hpos.2.1, hpos.2.2])
    have h4 : IsCompact {z : Susp S | ℓ ≤ tm (V z) ∧ tm (V z) ≤ t₁ ∧ rd (V z) ≤ tm (V z)} := by
      refine h3.of_isClosed_subset ((isClosed_le continuous_const (continuous_tm.comp hcV)).inter
        ((isClosed_le (continuous_tm.comp hcV) continuous_const).inter (isClosed_le (continuous_rd.comp hcV) (continuous_tm.comp hcV)))) fun z hz => ⟨abs_le.2 ⟨by linarith [hz.1, hz.2.1], hz.2.1⟩, hz.2.2.trans hz.2.1⟩
    refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 h4
    intro z hz
    rw [Subtype.range_coe]
    refine ⟨hmem' z (abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2.1]⟩) (by linarith [hz.2.1, hz.2.2, hpos.2.1]), fun hzO => ?_⟩
    have := hz.1
    rw [h.vertex hzO, tm_zero] at this
    linarith
  have hloc : GX.CauchyReach.LocalInputs CY.dual := GX.CauchyReach.LocalInputs.dual ⟨GX.SingularChartStructure.causallyArcConnected hCY, GX.CauchyTrap.isLocStatic_particle hpart hCY⟩
  have hdc' : CY.CausalCurveIn ⊤ I d := (InextensibleCurves.causalCurveIn_iff (by norm_num) hCY).2 hdc
  have hext : CY.Extensible ⊤ I d := by
    refine Causal.Causality.Extensible.of_dual_reverse (extensible_of_compact (C := CY.dual) hloc.arc (Causal.Causality.dual_isCausal.2 fun x y h1 h2 => by
      by_contra hne
      exact absurd (hstrY x y h1 hne) (not_lt.2 (hstrY y x h2 (Ne.symm hne)).le)) hloc.static (f := fun z => -tm (V z)) ((continuous_tm.comp hcV).comp continuous_subtype_val).neg
      (fun x y hxy hne => neg_lt_neg (hstrY y x hxy hne.symm)) hcomp hdc'.reverse (s₁ := -s₁) (by simpa using hs₁) fun s hs hss => ?_)
    have hs' : -s ∈ I := hs
    show ℓ ≤ tm (V (d (-s))) ∧ tm (V (d (-s))) ≤ t₁ ∧ rd (V (d (-s))) ≤ tm (V (d (-s)))
    rw [hd _ hs']
    exact ⟨hle _ hs', hmono _ hs' _ hs₁ (by linarith), hκ _ hs'⟩
  have hext' : ∃ I' c', StrictlyExtends AY I d I' c' := by
    obtain ⟨I', c', h1⟩ := hext
    exact ⟨I', c', (InextensibleCurves.strictlyExtends_iff (by norm_num) hCY).1 h1⟩
  -- back in the tube
  have hYC : Y ≤ C₀ := fun z hz => hz.1
  obtain ⟨ψ, hψs, hψ, hψi⟩ := (B.kSuspStructure (-1)).isIsoEmbedding_opensIncl hYC
  have h1 := extensible_of_isIso (by norm_num) hψi hψs hext'
  refine h1.of_comp (ψ := id) strictMonoOn_id (mapsTo_id _) (surjOn_id _) fun s hs => ?_
  show ψ (d s) = c s
  rw [hψ]; exact Subtype.ext (hd s hs)

end Trapped

/-! ## 3. The Cauchy surface stays a Cauchy surface -/

section Cauchy

open GX.InteractionExtension

/-- The clause at an interaction is seen on a piece of the curve. -/
theorem vertexClause_of_piece {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {γ : ℝ → M} {a b s : ℝ} (hab : a < b)
    (ha : a < s ∨ a ≤ 0) (hb : s < b ∨ 1 ≤ b) (has : a ≤ s) (hsb : s ≤ b) (h : A.IsCurveV (KLe (-1)) fun r => γ (a + (b - a) * r)) (hi : A.IsInteraction (γ s)) : A.VertexClause (KLe (-1)) γ s := by
  have hk : 0 < b - a := sub_pos.2 hab
  have hw := affine_window (γ := γ) (a := 0) (b := 1) one_pos hab (s := s) (by rcases ha with h | h; exacts [Or.inl (by linarith), Or.inr h]) (by rcases hb with h | h; exacts [Or.inl (by linarith), Or.inr h])
  have e : γ s = (fun r => γ (a + (b - a) * r)) ((0 + (1 - 0) * s - a) / (b - a)) := by
    show _ = γ (a + (b - a) * _); rw [mul_div_cancel₀ _ hk.ne']; congr 1; ring
  refine vertexClause_transfer (γ := fun r => γ (a + (b - a) * r)) (t := (0 + (1 - 0) * s - a) / (b - a)) e (f := fun u => (0 + (1 - 0) * u - a) / (b - a)) (fun ε hε => ?_)
    (fun u v huv => div_lt_div_of_pos_right (by linarith) hk) (h.2 _ ⟨div_nonneg (by linarith) hk.le, (div_le_one hk).2 (by linarith)⟩ (e ▸ hi))
  obtain ⟨ε', h1, h2⟩ := hw ε hε
  refine ⟨ε', h1, fun u hu => ⟨(h2 u hu).1, ?_⟩⟩
  have := (h2 u hu).2
  simpa using this

variable {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {θ : ℝ} [hθ0 : Fact (0 < θ)] {β : Set Bool}
  {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} {V : Susp S → 𝕄} {δ r : ℝ} {N : Type u} [TopologicalSpace N] {A : SingularKStructure (-1) N} {Φ : OpenPartialHomeomorph (Susp S) N}
  {X : Type v} [TopologicalSpace X] {Ax : SingularKStructure (-1) X} {i : N → X} {K : OpenPartialHomeomorph (Susp S) X} {p₀ : X}

namespace IsAttached

variable (H : IsAttached A B V δ r Φ Ax i K p₀) (hP : IsPlace A B V δ r Φ) (h : IsModel B ω β J V)
include H

theorem tube_of {x : X} (hx : x ∈ K.target) : |tm (V (K.symm x))| < δ ∧ rd (V (K.symm x)) < r := by
  have := K.map_target hx
  rwa [H.source] at this

theorem mem_iff' {x : X} (hx : x ∈ K.target) : x ∈ range i ↔ tm (V (K.symm x)) < rd (V (K.symm x)) := by
  have := H.mem_iff _ (K.map_target hx)
  rwa [K.right_inv hx] at this

include hP h in
/-- In the tube, no causal curve goes from the closed future cone into `N`. -/
theorem first_of_later [CompactSpace S] {γ : ℝ → X} (hγ : Ax.IsCurve (KLe (-1)) γ) (h2 : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K.target) (h1 : γ 1 ∈ range i) : γ 0 ∈ range i := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [H.mem_iff' (h2 0 i0)]
  rw [H.mem_iff' (h2 1 i1)] at h1
  by_contra hn
  have hc := H.iso.symm.isCurve (isKInvariant_kle _) hγ h2
  exact absurd (h.fut_stay (γ := K.symm ∘ γ) hc le_rfl zero_le_one le_rfl (fun s hs => (H.tube_of (h2 s hs)).1.trans (hP.pos.2.1.trans_lt hP.pos.2.2)) (not_lt.1 hn)) (not_le.2 h1)

include h in
/-- A point of `N` in the tube is not an interaction, and `p₀` is not in `N`. -/
theorem notInteraction [CompactSpace S] (hB : IsLiftedSingularHSSurface S B) {x : X} (hx : x ∈ range i) (hx' : x ∈ K.target) : ¬ Ax.IsInteraction x := fun hi => by
  have h1 := hi.map_mem_O hB H.iso.symm hx'
  have h2 := (H.mem_iff' hx').1 hx
  rw [h.vertex h1, tm_zero, rd_zero] at h2
  exact lt_irrefl _ h2

include hP h in
/-- **The clause at the interactions is automatic in `X`**, if it is in `N`. -/
theorem hasClause [CompactSpace S] (hB : IsLiftedSingularHSSurface S B) (hcl : HasClause A) : HasClause Ax := by
  intro γ hγ
  refine ⟨hγ, fun s hs hi => ?_⟩
  by_cases hx : γ s ∈ range i
  · obtain ⟨g, hg, hg'⟩ := exists_inverse H.emb
    obtain ⟨ε, hε, hw⟩ := exists_parWin_mapsTo hγ.1 hs (H.emb.isOpenEmbedding.isOpen_range.mem_nhds hx)
    set a := max 0 (s - ε / 2) with ha
    set b := min 1 (s + ε / 2) with hb
    have has : a ≤ s := max_le hs.1 (by linarith)
    have hsb : s ≤ b := le_min hs.2 (by linarith)
    have hab : a < b := max_lt (lt_min one_pos (by linarith [hs.1])) (lt_min (by linarith [hs.2]) (by linarith))
    have hcur := hγ.comp_affine (le_max_left _ _ : 0 ≤ a) hab (min_le_left _ _)
    have hin : ∀ u ∈ Icc (0 : ℝ) 1, γ (a + (b - a) * u) ∈ range i := fun u hu => by
      have k1 : a ≤ a + (b - a) * u := by nlinarith [hu.1]
      have k2 : a + (b - a) * u ≤ b := by nlinarith [hu.2]
      refine hw _ ⟨⟨?_, ?_⟩, (le_max_left _ _).trans k1, k2.trans (min_le_left _ _)⟩
      · linarith [le_max_right 0 (s - ε / 2)]
      · linarith [min_le_right 1 (s + ε / 2)]
    obtain ⟨ψ, hψs, hψ, hψi⟩ := H.emb
    have hV : Ax.IsCurveV (KLe (-1)) fun r => γ (a + (b - a) * r) := by
      have ht : ∀ u ∈ Icc (0 : ℝ) 1, γ (a + (b - a) * u) ∈ ψ.target := fun u hu => by
        obtain ⟨y, hy⟩ := hin u hu
        rw [← hy, ← hψ]; exact ψ.map_source (hψs ▸ mem_univ y)
      have k1 := hcl _ (hψi.symm.isCurve (isKInvariant_kle _) hcur ht)
      refine isCurveV_congr (isCurveV_of_isIso hψi k1 fun u _ => hψs ▸ mem_univ _) fun u hu => ?_
      exact (ψ.right_inv (ht u hu)).symm
    refine vertexClause_of_piece hab ?_ ?_ has hsb hV hi
    · rcases max_choice 0 (s - ε / 2) with e | e
      · exact Or.inr (ha.trans e).le
      · exact Or.inl (by rw [ha, e]; linarith)
    · rcases min_choice 1 (s + ε / 2) with e | e
      · exact Or.inr (hb.trans e).ge
      · exact Or.inl (by rw [hb, e]; linarith)
  · have hsK : γ s ∈ K.target := (H.cover _).resolve_left hx
    obtain ⟨ε, hε, hw⟩ := exists_parWin_mapsTo hγ.1 hs (K.open_target.mem_nhds hsK)
    refine ⟨S, inferInstance, B, K.symm, H.iso.symm, hi.map_mem_O hB H.iso.symm hsK, ε, hε, hw, fun s₁ h₁ s₂ h₂ h12 hor q₁ q₂ hq₁ hq₂ => ?_⟩
    have hsub : ∀ u ∈ Icc s₁ s₂, γ u ∈ K.target := fun u hu => hw u (parWin_ordConnected h₁ h₂ hu)
    have hc : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) fun u => K.symm (γ (s₁ + (s₂ - s₁) * u)) :=
      H.iso.symm.isCurve (isKInvariant_kle _) (hγ.comp_affine h₁.2.1 h12 h₂.2.2) fun u hu => hsub _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    have e0 : s₁ + (s₂ - s₁) * 0 = s₁ := by ring
    have e1 : s₁ + (s₂ - s₁) * 1 = s₂ := by ring
    refine h.kle_of_vertex hc le_rfl one_pos le_rfl (fun u hu => (H.tube_of (hsub _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩)).1.trans (hP.pos.2.1.trans_lt hP.pos.2.2)) ?_ (q₁ := q₁) (q₂ := q₂) ?_ ?_
    · simpa only [e0, e1] using hor
    · simpa only [e0] using hq₁
    · simpa only [e1] using hq₂

include hP h in
/-- **`N` is a past set of `X`.** -/
theorem past_set [CompactSpace S] {γ : ℝ → X} (hγ : Ax.IsCurveV (KLe (-1)) γ) (h1 : γ 1 ∈ range i) : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range i := fun _ hs =>
  mem_of_later (Γ := Ax.IsCurveV (KLe (-1))) (fun _ hγ => hγ.1.1) H.emb.isOpenEmbedding.isOpen_range K.open_target (eq_univ_of_forall fun x => H.cover x)
    (fun _ hγ h2 h1 => H.first_of_later hP h hγ.1 h2 h1) (curveOver_dir true hγ) hs ⟨zero_le_one, le_rfl⟩ hs.2 h1

include hP h in
/-- **Every inextendible causal curve of `X` meets the Cauchy surface of `N`.** -/
theorem meets [T2Space S] [CompactSpace S] [T2Space (Susp S)] (hB : IsLiftedSingularHSSurface S B) (ht : ∀ σ ∈ B.sing, ∃ b, σ ∈ B.toSingular.singPiece (hypPiece b))
    (hI : ∀ x ∈ (Susp.O : Set (Susp S)), (B.kSuspStructure (-1)).IsInteraction x) (hne : (B.toSingular.hypPart false).Nonempty) (hcl : HasClause A) {Z : Set N} (hZ : IsCauchySurfaceV A Z)
    {I : Set ℝ} {c : ℝ → X} (hc : IsInextendibleFor (Ax.IsCurveV (KLe (-1))) I c) : (c '' I ∩ i '' Z).Nonempty := by
  haveI : T2Space X := H.spacetime.1.t2Space
  have o₁ := H.emb.isOpenEmbedding.isOpen_range
  have hcov : range i ∪ K.target = univ := eq_univ_of_forall fun x => H.cover x
  have hfut : ∀ γ, Ax.IsCurveV (KLe (-1)) γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K.target) → γ 1 ∈ range i → γ 0 ∈ range i := fun _ hγ h2 h1 => H.first_of_later hP h hγ.1 h2 h1
  have hsub : ∀ {J : Set ℝ}, J.OrdConnected → ∀ a ∈ J, ∀ b ∈ J, a < b → ∀ s ∈ Icc (0 : ℝ) 1, a + (b - a) * s ∈ J := fun hJ a ha b hb hab _ hs =>
    hJ.out ha hb ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  by_cases hn : {t ∈ I | c t ∈ range i}.Nonempty
  · obtain ⟨g, hg, hg'⟩ := exists_inverse H.emb
    set I₁ := {t ∈ I | c t ∈ range i} with hI₁
    have hgc : ∀ t ∈ I₁, i (g (c t)) = c t := fun t ht => by obtain ⟨x, hx⟩ := ht.2; rw [← hx, hg]
    have ho : I₁.OrdConnected := ⟨fun x hx y hy z hz => ⟨hc.1.2.1.out hx.1 hy.1 hz,
      mem_of_later (Γ := Ax.IsCurveV (KLe (-1))) (fun _ hγ => hγ.1.1) o₁ K.open_target hcov hfut hc.1 (hc.1.2.1.out hx.1 hy.1 hz) hy.1 hz.2 hy.2⟩⟩
    have hc₁ : CurveOver (A.IsCurveV (KLe (-1))) I₁ (g ∘ c) := ⟨hn, ho, fun a ha b' hb hab =>
      hg' true _ (hc.1.2.2 a ha.1 b' hb.1 hab) fun _ hs => (hsub ho a ha b' hb hab _ hs).2⟩
    have hin : IsInextendibleFor (A.IsCurveV (KLe (-1))) I₁ (g ∘ c) := by
      refine ⟨hc₁, ?_⟩
      rintro ⟨I', c', k1, ⟨φ, p1, p2, p3, p4⟩, t', ht', k3⟩
      obtain ⟨t, ht, ht2, e⟩ := inextendible_first (Γ := Ax.IsCurveV (KLe (-1))) (fun _ hγ => hγ.1.1) (fun _ _ => isCurveV_congr)
        (fun I c t₀ ht₀ hP' ho h₁ h₂ => curveOver_concat (by norm_num) true ht₀ (H.notInteraction h hB hP'.1 hP'.2) ho h₁ h₂)
        o₁ K.open_target hcov hfut hc (curveOver_comp true H.emb k1) (fun t _ => mem_range_self _) p1 p2 p3
        (fun t ht ht2 => by show i (c' (φ t)) = c t; rw [p4 t ⟨ht, ht2⟩]; exact hgc t ⟨ht, ht2⟩) ht' hn
      exact k3 t ⟨ht, ht2⟩ (H.emb.isOpenEmbedding.injective (e.trans (hgc t ⟨ht, ht2⟩).symm))
    obtain ⟨x, ⟨t, ht, rfl⟩, hx⟩ := hZ.2.2 I₁ _ hin
    exact ⟨c t, ⟨t, ht.1, rfl⟩, _, hx, hgc t ht⟩
  · -- the curve is in the closed future cone
    exfalso
    have hnM : ∀ t ∈ I, c t ∉ range i := fun t ht h1 => hn ⟨t, ht, h1⟩
    have hK : ∀ t ∈ I, c t ∈ K.target := fun t ht => (H.cover _).resolve_left (hnM t ht)
    have hCl := H.hasClause hP h hB hcl
    have eV : Ax.IsCurveV (KLe (-1)) = Ax.IsCurve (KLe (-1)) := funext fun γ => propext ⟨fun h => h.isCurve, hCl γ⟩
    rw [eV, isInextendibleFor_iff, ← CollisionCauchy.inextensible_iff (by norm_num)] at hc
    obtain ⟨hc1, hc2⟩ := hc
    let C₀ : Opens (Susp S) := ⟨tube V δ r, isOpen_tube h⟩
    have hKC : ∀ z, z ∈ K.source ↔ z ∈ C₀ := fun z => by rw [H.source]; rfl
    have hcC : ∀ s ∈ I, K.symm (c s) ∈ C₀ := fun s hs => (hKC _).1 (K.map_target (hK s hs))
    obtain ⟨s₁, hs₁⟩ := hc1.nonempty
    haveI : Nonempty C₀ := ⟨⟨_, hcC s₁ hs₁⟩⟩
    classical
    let d : ℝ → C₀ := fun s => if hs : s ∈ I then ⟨_, hcC s hs⟩ else ⟨_, hcC s₁ hs₁⟩
    have hd : ∀ s ∈ I, (d s : Susp S) = K.symm (c s) := fun s hs => by simp only [d, dif_pos hs]
    have hdc : (leCausality ((B.kSuspStructure (-1)).restrictOpens C₀)).CausalCurveIn ⊤ I d := by
      refine (CollisionCauchy.causalCurveIn_iff (by norm_num)).2 ⟨hc1.nonempty, hc1.ordConnected, fun a ha b hb hab => (isCurve_restrictOpens_iff (isKInvariant_kle _)).2 ?_⟩
      have hin := hsub hc1.ordConnected a ha b hb hab
      refine isCurve_congr (H.iso.symm.isCurve (isKInvariant_kle _) (((CollisionCauchy.causalCurveIn_iff (by norm_num)).1 hc1).2.2 a ha b hb hab) fun u hu => hK _ (hin u hu)) fun u hu => ?_
      exact hd _ (hin u hu)
    have hext := extensible_of_future hB ht h hI hne hP.pos (C₀ := C₀) rfl hdc fun s hs => by
      rw [hd s hs]
      by_contra hh
      exact hnM s hs ((H.mem_iff' (hK s hs)).2 (not_le.1 hh))
    obtain ⟨ψ, hψs, hψ, hψi⟩ := (B.kSuspStructure (-1)).isIsometricEmbedding_restrictOpens C₀
    have h1 := extensible_of_isIso (by norm_num) (hψi.trans H.iso) (by
      rw [OpenPartialHomeomorph.trans_source, hψs, univ_inter]
      exact eq_univ_of_forall fun z => by rw [mem_preimage, hψ]; exact (hKC _).2 z.2) (by
      obtain ⟨I', c', k1, k2, k3⟩ := hext
      exact ⟨I', c', (CollisionCauchy.causalCurveIn_iff (by norm_num)).1 k1, k2, k3⟩)
    refine hc2 (h1.of_comp (ψ := id) strictMonoOn_id (mapsTo_id _) (surjOn_id _) fun s hs => ?_)
    show K (ψ (d s)) = c s
    rw [hψ, hd s hs, K.right_inv (hK s hs)]

include hP h in
/-- **The Cauchy surface of `N` is a Cauchy surface of `X`**, if it stays away from the closed future cone. -/
theorem isCauchySurfaceV [T2Space S] [CompactSpace S] [T2Space (Susp S)] (hB : IsLiftedSingularHSSurface S B) (ht : ∀ σ ∈ B.sing, ∃ b, σ ∈ B.toSingular.singPiece (hypPiece b))
    (hI : ∀ x ∈ (Susp.O : Set (Susp S)), (B.kSuspStructure (-1)).IsInteraction x) (hne : (B.toSingular.hypPart false).Nonempty) (hcl : HasClause A) {Z : Set N} (hZ : IsCauchySurfaceV A Z)
    (hZκ : ∀ z ∈ tube V δ r, rd (V z) ≤ tm (V z) → ∀ᶠ z' in 𝓝 z, z' ∈ Φ.source → Φ z' ∉ Z) : IsCauchySurfaceV Ax (i '' Z) := by
  refine ⟨?_, ?_, fun I c hc => H.meets hP h hB ht hI hne hcl hZ hc⟩
  · have hclo : IsClosed (i '' Z) := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      by_cases hxi : x ∈ range i
      · obtain ⟨y, rfl⟩ := hxi
        have hy : y ∉ Z := fun hy => hx ⟨y, hy, rfl⟩
        refine mem_of_superset (H.emb.isOpenEmbedding.isOpenMap.image_mem_nhds (hZ.1.1.isOpen_compl.mem_nhds hy)) ?_
        rintro _ ⟨y', hy', rfl⟩ ⟨y'', hy'', e⟩
        exact hy' (H.emb.isOpenEmbedding.injective e ▸ hy'')
      · have hxK := (H.cover x).resolve_left hxi
        have h1 := hZκ (K.symm x) (H.tube_of hxK) (by by_contra hh; exact hxi ((H.mem_iff' hxK).2 (not_le.1 hh)))
        filter_upwards [(K.continuousAt_symm hxK).eventually h1, K.open_target.mem_nhds hxK] with x' k1 k2
        rintro ⟨y, hy, rfl⟩
        have k3 : K.symm (i y) ∈ Φ.source := by
          rw [hP.source]; exact ⟨H.tube_of k2, (H.mem_iff' k2).1 (mem_range_self y)⟩
        have k4 := H.glue _ k3
        rw [K.right_inv k2] at k4
        exact k1 k3 (H.emb.isOpenEmbedding.injective k4 ▸ hy)
    obtain ⟨ψ, h1, h2, h3⟩ := H.emb
    rw [← h2] at hclo ⊢
    exact h3.isSpacelikeSurface_image (fun x _ => h1 ▸ mem_univ x) hZ.1 hclo
  · intro γ hγ _ h0 h1 ⟨s, hs, hne⟩
    have hm := H.past_set hP h hγ (image_subset_range _ _ h1)
    obtain ⟨g, hg, hg'⟩ := exists_inverse H.emb
    have hgm : ∀ {z}, z ∈ i '' Z → g z ∈ Z := by rintro _ ⟨x, hx, rfl⟩; rw [hg]; exact hx
    refine hZ.2.1 (g ∘ γ) (hg' true γ hγ hm) (fun _ _ => trivial) (hgm h0) (hgm h1) ⟨s, hs, fun e => hne ?_⟩
    obtain ⟨x, hx⟩ := hm s hs
    obtain ⟨x₀, hx₀⟩ := hm 0 ⟨le_rfl, zero_le_one⟩
    have e' : g (γ s) = g (γ 0) := e
    rw [← hx, ← hx₀, hg, hg] at e'
    rw [← hx, ← hx₀, e']

end IsAttached

end Cauchy

/-! ## 4. The future of a point of a particle, in a small tube -/

section Base

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {θ : ℝ} [hθ0 : Fact (0 < θ)] {ψ : OpenPartialHomeomorph M (ParticleSpace θ)} {p : M} {ρ : ℝ}

omit hθ0 in
/-- The small cylinders are a basis at a point of the line. -/
theorem exists_cyl {O : Set (ParticleSpace θ)} (hO : O ∈ 𝓝 ((0 : ℝ), (apex : SphHemiCone θ))) : ∃ ρ > 0, ρ < Real.pi / 2 ∧ {w : ParticleSpace θ | |w.1| ≤ ρ ∧ rad w.2 ≤ ρ} ⊆ O := by
  have hπ := Real.pi_pos
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1 hO
  refine ⟨min (d / 2) 1, lt_min (by linarith) one_pos, (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]), fun w hw => hball ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, dist_apex]
  have := min_le_left (d / 2) 1
  exact max_lt (by linarith [hw.1]) (by linarith [hw.2])

/-- **In a small tube the future of `p` is its closed cone.** `M` is globally hyperbolic: a causal curve which leaves the tube from its top cannot come back near `p`, by a time function. -/
theorem exists_cone_tube [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) (hG : A.IsGloballyHyperbolicFor C) (hψ : A.IsIso (particleStructure θ) ψ) (hp : p ∈ ψ.source) (h0 : ψ p = (0, apex)) :
    ∃ r₀ > 0, r₀ < Real.pi / 2 ∧ {w : ParticleSpace θ | |w.1| ≤ r₀ ∧ rad w.2 ≤ r₀} ⊆ ψ.target ∧
      ∀ x ∈ ψ.source, |(ψ x).1| ≤ r₀ → rad (ψ x).2 ≤ r₀ → (C.le ⊤ p x ↔ rad (ψ x).2 ≤ (ψ x).1) := by
  obtain ⟨τ, t1, t2, -, -, -, -, t7⟩ := GX.SmoothTimeFunction.bbsprop_ghtime hA hG
  have hC : C.toPrecausality = A.precausality := (t7 0).1.1
  have hτc : Continuous τ := t1.1.continuous
  have hpt : ((0 : ℝ), (apex : SphHemiCone θ)) ∈ ψ.target := h0 ▸ ψ.map_source hp
  obtain ⟨ρ, hρ, hρπ, hρt⟩ := exists_cyl (ψ.open_target.mem_nhds hpt)
  -- the lid
  set Λ : Set (ParticleSpace θ) := {w | w.1 = ρ ∧ rad w.2 ≤ ρ} with hΛ
  have hΛs : Λ ⊆ {w | |w.1| ≤ ρ ∧ rad w.2 ≤ ρ} := fun w hw => ⟨by rw [hw.1, abs_of_pos hρ], hw.2⟩
  have hΛc : IsCompact Λ := (InteractionMaximalInstance.isCompact_box hρπ).of_isClosed_subset ((isClosed_eq continuous_fst continuous_const).inter (isClosed_le (continuous_rad.comp continuous_snd) continuous_const)) hΛs
  have hΛτ : ∀ w ∈ Λ, τ p < τ (ψ.symm w) := fun w hw => by
    refine t2 _ _ (InteractionMaximalInstance.le_of_cone_future hC hψ hp h0 hρt hw.1.le (hw.1.symm ▸ hw.2)) fun e => ?_
    have h1 := ψ.right_inv (hρt (hΛs hw))
    rw [← e, h0] at h1
    have h2 : w.1 = 0 := (congrArg Prod.fst h1).symm
    rw [hw.1] at h2; linarith
  obtain ⟨m, hm, hmΛ⟩ : ∃ m, τ p < m ∧ ∀ w ∈ Λ, m ≤ τ (ψ.symm w) := by
    have hcont : ContinuousOn (fun w => τ (ψ.symm w)) Λ := hτc.comp_continuousOn (ψ.continuousOn_symm.mono (hΛs.trans hρt))
    have hne : Λ.Nonempty := ⟨(ρ, apex), rfl, by show rad apex ≤ ρ; rw [rad_eq_zero.2 rfl]; exact hρ.le⟩
    obtain ⟨w₀, hw₀, hmin⟩ := hΛc.exists_isMinOn hne hcont
    exact ⟨_, hΛτ w₀ hw₀, fun w hw => hmin hw⟩
  obtain ⟨r₁, hr₁, -, h1⟩ := exists_cyl (O := ψ.symm ⁻¹' {x | τ x < m}) ((ψ.continuousAt_symm hpt).preimage_mem_nhds ((isOpen_lt hτc continuous_const).mem_nhds (by
    rw [← h0, ψ.left_inv hp]; exact hm)))
  refine ⟨min ρ r₁, lt_min hρ hr₁, (min_le_left _ _).trans_lt hρπ, fun w hw => hρt ⟨hw.1.trans (min_le_left _ _), hw.2.trans (min_le_left _ _)⟩, fun x hx hx1 hx2 => ⟨fun hpx => ?_, fun hcone => ?_⟩⟩
  swap
  · have := InteractionMaximalInstance.le_of_cone_future hC hψ hp h0 hρt (w := ψ x) ((le_abs_self _).trans (hx1.trans (min_le_left _ _))) hcone
    rwa [ψ.left_inv hx] at this
  have hτx : τ x < m := by
    have := h1 (show ψ x ∈ _ from ⟨hx1.trans (min_le_right _ _), hx2.trans (min_le_right _ _)⟩)
    rw [mem_preimage, ψ.left_inv hx] at this; exact this
  obtain ⟨γ, hγ, -, g0, g1⟩ := (GX.CauchyPrinted.transGen_curveJoin_iff_all (isKInvariant_kle (-1)) (isLocTrans_kle_of_nonpos (by norm_num))).1 ((le_iff_of_toPrecausality hC _ _ _).1 hpx)
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hrad0 : rad (apex : SphHemiCone θ) = 0 := rad_eq_zero.2 rfl
  -- while the curve is in the chart it is in the cone
  have hcone : ∀ s ∈ Icc (0 : ℝ) 1, (∀ u ∈ Icc 0 s, γ u ∈ ψ.source) → rad (ψ (γ s)).2 ≤ (ψ (γ s)).1 := fun s hs hin => by
    rcases hs.1.eq_or_lt with e | e
    · rw [← e, g0, h0, hrad0]
    · have k1 := dist_le_of_isCurve_sub hψ hγ le_rfl e hs.2 hin
      have k2 := rad_le_add_dist (ψ (γ 0)).2 (ψ (γ s)).2
      rw [g0, h0, hrad0] at k2
      rw [g0, h0] at k1
      have k1 : dist (apex : SphHemiCone θ) (ψ (γ s)).2 ≤ (ψ (γ s)).1 - 0 := k1
      have k2 : rad (ψ (γ s)).2 ≤ 0 + dist (apex : SphHemiCone θ) (ψ (γ s)).2 := k2
      linarith
  set O : Set M := ψ.source ∩ ψ ⁻¹' {w | |w.1| < ρ ∧ rad w.2 < ρ} with hO
  have hOo : IsOpen O := ψ.isOpen_inter_preimage ((isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt (continuous_rad.comp continuous_snd) continuous_const))
  have hE : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' Oᶜ) := isCompact_Icc.of_isClosed_subset (hγ.1.preimage_isClosed_of_isClosed isClosed_Icc hOo.isClosed_compl) inter_subset_left
  by_cases hemp : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ O
  · have := hcone 1 i1 fun u hu => (hemp u hu).1
    rwa [g1] at this
  exfalso
  push Not at hemp
  obtain ⟨s₀, hs₀, hs₀O⟩ := hemp
  obtain ⟨σ, ⟨hσ, hσO⟩, hmin⟩ := hE.exists_isLeast ⟨s₀, hs₀, hs₀O⟩
  have hpO : γ 0 ∈ O := by rw [g0]; exact ⟨hp, by rw [mem_preimage, h0]; exact ⟨by rw [abs_zero]; exact hρ, by rw [hrad0]; exact hρ⟩⟩
  have hσ0 : 0 < σ := lt_of_le_of_ne hσ.1 fun e => hσO (e ▸ hpO)
  have hin : ∀ u ∈ Ico 0 σ, γ u ∈ O := fun u hu => by
    by_contra hn
    exact absurd (hmin ⟨⟨hu.1, hu.2.le.trans hσ.2⟩, hn⟩) (not_le.2 hu.2)
  have hF : IsClosed (ψ.symm '' {w : ParticleSpace θ | |w.1| ≤ ρ ∧ rad w.2 ≤ ρ}) := ((InteractionMaximalInstance.isCompact_box hρπ).image_of_continuousOn (ψ.continuousOn_symm.mono hρt)).isClosed
  have hσF : γ σ ∈ ψ.symm '' {w : ParticleSpace θ | |w.1| ≤ ρ ∧ rad w.2 ≤ ρ} := by
    have hle : 𝓝[<] σ ≤ 𝓝[Icc (0 : ℝ) 1] σ := by
      refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
      filter_upwards [Ico_mem_nhdsLT hσ0] with u hu using ⟨hu.1, hu.2.le.trans hσ.2⟩
    haveI : (𝓝[<] σ).NeBot := inferInstance
    refine hF.mem_of_tendsto ((hγ.1 σ hσ).mono_left hle) ?_
    filter_upwards [Ico_mem_nhdsLT hσ0] with u hu
    obtain ⟨k1, k2, k3⟩ := hin u hu
    exact ⟨ψ (γ u), ⟨le_of_lt k2, le_of_lt k3⟩, ψ.left_inv k1⟩
  obtain ⟨w, hw, hwσ⟩ := hσF
  have hσs : γ σ ∈ ψ.source := by rw [← hwσ]; exact ψ.map_target (hρt hw)
  have hψσ : ψ (γ σ) = w := by rw [← hwσ, ψ.right_inv (hρt hw)]
  have h3 := hcone σ hσ fun u hu => by
    rcases hu.2.eq_or_lt with e | e
    · rw [e]; exact hσs
    · exact (hin u ⟨hu.1, e⟩).1
  rw [hψσ] at h3
  have hwρ : w.1 = ρ := by
    refine le_antisymm ((le_abs_self _).trans hw.1) ?_
    by_contra hn
    push Not at hn
    exact hσO ⟨hσs, by rw [mem_preimage, hψσ]; exact ⟨by rw [abs_of_nonneg ((rad_nonneg _).trans h3)]; exact hn, h3.trans_lt hn⟩⟩
  have h4 := hmΛ w ⟨hwρ, hw.2⟩
  rw [hwσ] at h4
  have h5 : C.le ⊤ (γ σ) x := by rw [← g1]; exact le_of_curve hC hγ hσ.1 hσ.2 le_rfl
  have h6 : τ (γ σ) ≤ τ x := by
    by_cases e : γ σ = x
    · rw [e]
    · exact (t2 _ _ h5 e).le
  linarith

end Base

/-! ## 5. The place of `p` in `M ∖ J⁺(p)` -/

section Place

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {θ : ℝ} [hθ0 : Fact (0 < θ)] {ψ : OpenPartialHomeomorph M (ParticleSpace θ)} {p : M}
  {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {β : Set Bool} {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} {V : Susp S → 𝕄} {r₀ δ r : ℝ}

/-- **The part of `M` which is not after `p`.** -/
def notAfter [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) {Z : Set M} (hZ : A.IsCauchySurfaceFor C Z) (p : M) : Opens M :=
  ⟨{x | C.le ⊤ p x}ᶜ, by
    have h1 := (GX.CauchyReach.isClosed_Jplus_Jminus (hA.localInputs hZ.1) ⟨hZ.2.2.2.2.1, hZ.2.2.2.2.2⟩ p).1
    have h2 : {x | C.le ⊤ p x} = C.Jplus ⊤ {p} := by
      ext x; exact ⟨fun h2 => ⟨p, rfl, h2⟩, fun ⟨q, hq, h2⟩ => by rw [mem_singleton_iff.1 hq] at h2; exact h2⟩
    rw [h2]; exact h1.isOpen_compl⟩

theorem mem_notAfter [T2Space M] [SecondCountableTopology M] {hA : A.IsParticleStructure} {Z : Set M} {hZ : A.IsCauchySurfaceFor C Z} {x : M} : x ∈ notAfter hA hZ p ↔ ¬ C.le ⊤ p x := Iff.rfl

/-- What is used of a small tube about `p`. -/
structure IsConeTube (A : SingularKStructure (-1) M) (C : Causal.Causality M) (ψ : OpenPartialHomeomorph M (ParticleSpace θ)) (p : M) (r₀ : ℝ) : Prop where
  iso : A.IsIso (particleStructure θ) ψ
  mem : p ∈ ψ.source
  zero : ψ p = (0, apex)
  small : 0 < r₀ ∧ r₀ < Real.pi / 2
  target : {w : ParticleSpace θ | |w.1| ≤ r₀ ∧ rad w.2 ≤ r₀} ⊆ ψ.target
  cone : ∀ x ∈ ψ.source, |(ψ x).1| ≤ r₀ → rad (ψ x).2 ≤ r₀ → (C.le ⊤ p x ↔ rad (ψ x).2 ≤ (ψ x).1)

/-- **The vertex of `e(Σ)` at the place of `p`**: if only a part of the future disc of `Σ` is not read, `M ∖ J⁺(p)` has a place for the collision. The map is `ψ⁻¹ ∘ J`. -/
theorem exists_place [T2Space M] [SecondCountableTopology M] [CompactSpace S] {hA : A.IsParticleStructure} {Z : Set M} {hZ : A.IsCauchySurfaceFor C Z} (hT : IsConeTube A C ψ p r₀)
    (h : IsModel B ω β J V) (hβ : ∀ b ∈ β, b = true) (hδ : 0 < δ) (hδr : δ ≤ r) (hr : r ≤ r₀) (hN : Nonempty (notAfter hA hZ p)) :
    ∃ Φ : OpenPartialHomeomorph (Susp S) (notAfter hA hZ p), IsPlace (A.restrictOpens (notAfter hA hZ p)) B V δ r Φ ∧ (∀ z ∈ Φ.source, z ∈ J.source ∧ ((Φ z : notAfter hA hZ p) : M) = ψ.symm (J z)) ∧
      ∀ x : notAfter hA hZ p, (x : M) ∈ ψ.source → |(ψ x).1| < δ → rad (ψ x).2 < r → ∃ z ∈ Φ.source, Φ z = x := by
  set N₀ := notAfter hA hZ p with hN₀
  let W : Opens (Susp S) := ⟨{z | z ∈ tube V δ r ∧ tm (V z) < rd (V z)}, (isOpen_tube h).inter (isOpen_lt (continuous_tm.comp h.continuous) (continuous_rd.comp h.continuous))⟩
  have hWJ : ∀ z ∈ W, z ∈ J.source := fun z hz => by
    by_contra hn
    have h1 : tm (V z) < rd (V z) := hz.2
    rcases h.rd_lt_of_off hn with h2 | ⟨b, hb, h2⟩
    · rw [h.vertex h2, tm_zero, rd_zero] at h1; exact lt_irrefl _ h1
    · rw [hβ b hb] at h2
      simp only [leafSign, cond_true] at h2; linarith
  have hJt : ∀ z ∈ W, J z ∈ ψ.target ∧ |(J z).1| ≤ r₀ ∧ rad (J z).2 ≤ r₀ := fun z hz => by
    obtain ⟨k1, k2⟩ := h.coord z (hWJ z hz)
    obtain ⟨⟨k3, k4⟩, -⟩ := hz
    have k5 : |(J z).1| ≤ r₀ := by rw [k1]; linarith
    have k6 : rad (J z).2 ≤ r₀ := by rw [k2]; linarith
    exact ⟨hT.target ⟨k5, k6⟩, k5, k6⟩
  have hnot : ∀ z ∈ W, ψ.symm (J z) ∈ N₀ := fun z hz => by
    obtain ⟨k1, k2, k3⟩ := hJt z hz
    obtain ⟨k4, k5⟩ := h.coord z (hWJ z hz)
    rw [mem_notAfter, hT.cone _ (ψ.map_target k1) (by rw [ψ.right_inv k1]; exact k2) (by rw [ψ.right_inv k1]; exact k3), ψ.right_inv k1, k4, k5, not_le]
    exact hz.2
  let F := (J.trans ψ.symm).trans (N₀.openPartialHomeomorphSubtypeCoe hN).symm
  have hF : ∀ z, F z = (N₀.openPartialHomeomorphSubtypeCoe hN).symm (ψ.symm (J z)) := fun z => rfl
  have hsub : ∀ x ∈ N₀, (((N₀.openPartialHomeomorphSubtypeCoe hN).symm x : N₀) : M) = x := fun x hx =>
    (N₀.openPartialHomeomorphSubtypeCoe hN).right_inv (by rw [Opens.openPartialHomeomorphSubtypeCoe_target]; exact hx)
  have hFs : ∀ z ∈ W, z ∈ F.source := fun z hz => by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨⟨hWJ z hz, (hJt z hz).1⟩, ?_⟩
    rw [mem_preimage, OpenPartialHomeomorph.symm_source, Opens.openPartialHomeomorphSubtypeCoe_target]; exact hnot z hz
  have hFi : (B.kSuspStructure (-1)).IsIso (A.restrictOpens N₀) F := (h.iso.trans hT.iso.symm).trans (A.isIso_restrictOpens_incl N₀ hN).symm
  have hsrc : (F.restrOpen W W.isOpen).source = W := by
    rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_eq_right.2 fun z hz => hFs z hz
  have hval : ∀ z ∈ W, ((F z : N₀) : M) = ψ.symm (J z) := fun z hz => hsub _ (hnot z hz)
  -- a point of the tube which is not after `p` is reached
  have hreach : ∀ x : N₀, (x : M) ∈ ψ.source → |(ψ x).1| < δ → rad (ψ x).2 < r → ∃ z ∈ W, F z = x ∧ tm (V z) = (ψ x).1 ∧ rd (V z) = rad (ψ x).2 := fun x hx h1 h2 => by
    have h3 : (ψ x).1 < rad (ψ x).2 := by
      have := x.2
      rw [mem_notAfter, hT.cone _ hx (by linarith) (by linarith), not_le] at this; exact this
    have h4 : ψ x ∈ J.target := by
      by_contra hn
      rcases h.target (ψ x) (by linarith [hT.small.2]) hn with h5 | ⟨b, hb, h5⟩
      · rw [h5, show rad (apex : SphHemiCone θ) = 0 from rad_eq_zero.2 rfl] at h3; exact lt_irrefl _ h3
      · rw [hβ b hb] at h5
        simp only [leafSign, cond_true] at h5; linarith
    obtain ⟨k1, k2⟩ := h.coord _ (J.map_target h4)
    rw [J.right_inv h4] at k1 k2
    have h5 : J.symm (ψ x) ∈ W := ⟨⟨by rw [← k1]; exact h1, by rw [← k2]; exact h2⟩, by rw [← k1, ← k2]; exact h3⟩
    exact ⟨_, h5, Subtype.ext (by rw [hval _ h5, J.right_inv h4, ψ.left_inv hx]), k1.symm, k2.symm⟩
  refine ⟨F.restrOpen W W.isOpen, ⟨isIso_restrOpen hFi W, hsrc, fun δ' hδ' r' hr' => ?_, hδ, hδr, hr.trans_lt hT.small.2⟩, fun z hz => ?_, fun x h1 h2 h3 => ?_⟩
  · have hK : IsClosed (ψ.symm '' {w : ParticleSpace θ | |w.1| ≤ δ' ∧ rad w.2 ≤ r'}) :=
      ((InteractionMaximalInstance.isCompact_box (by linarith [hT.small.2])).image_of_continuousOn (ψ.continuousOn_symm.mono fun w hw => hT.target ⟨hw.1.trans (by linarith), hw.2.trans (by linarith)⟩)).isClosed
    convert hK.preimage (continuous_subtype_val (p := (· ∈ N₀))) using 1
    ext x
    constructor
    · rintro ⟨z, ⟨hz, k1, k2⟩, rfl⟩
      rw [hsrc] at hz
      obtain ⟨k3, k4⟩ := h.coord z (hWJ z hz)
      exact ⟨J z, ⟨by rw [k3]; exact k1, by rw [k4]; exact k2⟩, (hval z hz).symm⟩
    · rintro ⟨w, ⟨k1, k2⟩, k3⟩
      have hwt : w ∈ ψ.target := hT.target ⟨k1.trans (by linarith), k2.trans (by linarith)⟩
      have e : ψ x = w := by rw [← k3, ψ.right_inv hwt]
      obtain ⟨z, hz, h1, h2, h3⟩ := hreach x (k3 ▸ ψ.map_target hwt) (by rw [e]; linarith) (by rw [e]; linarith)
      exact ⟨z, ⟨by rw [hsrc]; exact hz, by rw [h2, e]; exact k1, by rw [h3, e]; exact k2⟩, h1⟩
  · rw [hsrc] at hz; exact ⟨hWJ z hz, hval z hz⟩
  · obtain ⟨z, hz, k1, -⟩ := hreach x h1 h2 h3
    exact ⟨z, by rw [hsrc]; exact hz, k1⟩

/-- Near the vertex the chart `J` goes to the point `(0, c)` of the line. -/
theorem tendsto_J [CompactSpace S] (h : IsModel B ω β J V) {z₀ : Susp S} (hz₀ : z₀ ∈ (Susp.O : Set (Susp S))) : Tendsto J (𝓝[J.source] z₀) (𝓝 ((0 : ℝ), (apex : SphHemiCone θ))) := by
  rw [Prod.tendsto_iff]
  have h1 : Tendsto (fun z => tm (V z)) (𝓝[J.source] z₀) (𝓝 0) := by
    have : Tendsto (fun z => tm (V z)) (𝓝[J.source] z₀) (𝓝 (tm (V z₀))) := ((continuous_tm.comp h.continuous).tendsto z₀).mono_left nhdsWithin_le_nhds
    rwa [h.vertex hz₀, tm_zero] at this
  have h2 : Tendsto (fun z => rd (V z)) (𝓝[J.source] z₀) (𝓝 0) := by
    have : Tendsto (fun z => rd (V z)) (𝓝[J.source] z₀) (𝓝 (rd (V z₀))) := ((continuous_rd.comp h.continuous).tendsto z₀).mono_left nhdsWithin_le_nhds
    rwa [h.vertex hz₀, rd_zero] at this
  refine ⟨h1.congr' ?_, tendsto_iff_dist_tendsto_zero.2 (h2.congr' ?_)⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz using (h.coord z hz).1.symm
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [dist_apex]; exact (h.coord z hz).2.symm

/-- A closed set which does not meet the future of `p` stays away from the closed future cone. -/
theorem eventually_notMem [T2Space M] [SecondCountableTopology M] [CompactSpace S] {hA : A.IsParticleStructure} {Z : Set M} {hZ : A.IsCauchySurfaceFor C Z} (hT : IsConeTube A C ψ p r₀)
    (h : IsModel B ω β J V) (hβ : ∀ b ∈ β, b = true) (hr : r ≤ r₀) (hδ : δ ≤ r₀) {Φ : OpenPartialHomeomorph (Susp S) (notAfter hA hZ p)} (hP : IsPlace (A.restrictOpens (notAfter hA hZ p)) B V δ r Φ)
    (hΦ : ∀ z ∈ Φ.source, z ∈ J.source ∧ ((Φ z : notAfter hA hZ p) : M) = ψ.symm (J z)) {Y : Set M} (hY : IsClosed Y) (hYp : ∀ y ∈ Y, ¬ C.le ⊤ p y) :
    ∀ z ∈ tube V δ r, rd (V z) ≤ tm (V z) → ∀ᶠ z' in 𝓝 z, z' ∈ Φ.source → Φ z' ∉ (Subtype.val ⁻¹' Y : Set (notAfter hA hZ p)) := by
  intro z hz hzκ
  have hpt : ((0 : ℝ), (apex : SphHemiCone θ)) ∈ ψ.target := hT.zero ▸ ψ.map_source hT.mem
  by_cases hO : z ∈ (Susp.O : Set (Susp S))
  · have h1 : Tendsto (fun z' => ψ.symm (J z')) (𝓝[J.source] z) (𝓝 p) := by
      have := (ψ.continuousAt_symm hpt).tendsto.comp (tendsto_J h hO)
      rwa [← hT.zero, ψ.left_inv hT.mem] at this
    have h2 := h1.eventually (hY.isOpen_compl.mem_nhds fun hp => hYp p hp (C.le_refl trivial))
    filter_upwards [eventually_nhdsWithin_iff.1 h2] with z' k1 k2 k3
    obtain ⟨k4, k5⟩ := hΦ z' k2
    have k3 : ((Φ z' : notAfter hA hZ p) : M) ∈ Y := k3
    rw [k5] at k3
    exact k1 k4 k3
  by_cases hJ : z ∈ J.source
  · obtain ⟨k1, k2⟩ := h.coord z hJ
    have k3 : J z ∈ ψ.target := hT.target ⟨by rw [k1]; linarith [hz.1], by rw [k2]; linarith [hz.2]⟩
    have k4 : C.le ⊤ p (ψ.symm (J z)) := by
      rw [hT.cone _ (ψ.map_target k3) (by rw [ψ.right_inv k3, k1]; linarith [hz.1]) (by rw [ψ.right_inv k3, k2]; linarith [hz.2]), ψ.right_inv k3, k1, k2]; exact hzκ
    have k5 : ContinuousAt (fun z' => ψ.symm (J z')) z := (ψ.continuousAt_symm k3).comp (J.continuousAt hJ)
    filter_upwards [k5.eventually (hY.isOpen_compl.mem_nhds fun hp => hYp _ hp k4)] with z' l1 l2 l3
    have l3 : ((Φ z' : notAfter hA hZ p) : M) ∈ Y := l3
    rw [(hΦ z' l2).2] at l3
    exact l1 l3
  · rcases h.rd_lt_of_off hJ with h1 | ⟨b, hb, h1⟩
    · exact absurd h1 hO
    rw [hβ b hb] at h1
    simp only [leafSign, cond_true, one_mul] at h1
    filter_upwards [(continuous_rd.comp h.continuous).continuousAt.eventually_lt (continuous_tm.comp h.continuous).continuousAt h1] with z' l1 l2
    rw [hP.source] at l2
    have l1 : rd (V z') < tm (V z') := l1
    exact absurd l1 (not_lt.2 (le_of_lt l2.2))

end Place

end GX.SurgeryAnyCollision
