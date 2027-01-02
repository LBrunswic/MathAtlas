import GX.BBS.SurgeryAnyTime
import GX.BBS.ScatterTwist

/-!
# Two scatterings with the same past disc are the same outside the future cone

Research target `T-gx-surgery-any-collision` (`roadmap/roadmap.toml`), second file of four, for `thm:surgery` and `thm:freedom` of `lectures/particles/13-anti-de-sitter.tex`. No ledger label is claimed. 0 `sorry`.

> neither `D₊` nor the twist plays a role. So this part is the same for `Σ` and `Σ'` (proof of `thm:freedom`, (1))

## Main declarations (namespace `GX.SurgeryAnyCollision`)

* `exists_half_iso`: `Σ`, `Σ'` two causally regular spheres with time-like singular points, and an isomorphism `P` of their past discs. There is an isomorphism of `Σ` less a compact part of its future disc onto `Σ'` less a compact part of its future disc, which is `P` on the closed past disc.
* `exists_factor_of_iso`: on the lifts such an isomorphism is an element of `SO₀(1,2)` up to one continuous factor `ρ > 0`, the singular points included.
* `exists_reading_of_iso`: if `Σ'` is the sphere of directions `Σ_θ` of a point of a particle of angle `θ`, the map `[y, r] ↦ [ψ y, ρ(y) r]` followed by the embedding `modelEmb θ` of `e(Σ_θ)` in `𝒫_θ` is a reading of `e(Σ)`, in the sense of `IsReading`. What is not read is where `ψ` is
  not defined, in the future cone (`β = {true}`), in the past cone, or in both.
* `quad_apex`, `sign_apex`: the square and the time coordinate on `Σ_θ`.

## The proof

`P` is projective on the circle of light, so it extends to the annulus (`GX.AnnulusIso.exists_iso`) and a little in the future disc (`GX.AnnulusCollar.exists_annulus_extension`). The two maps have the same germ along the past circle (`GX.ScatterGlue.germ_of_circle`).
For `ρ`: near the points which are not time-like it is the factor of `GX.AnnulusIso.IsAnnulusIso.exists_radius`; at the time-like points, the singular ones included, `ρ²` is the quotient of the squares.

## Hypothesis checklist

| the text | here |
|---|---|
| « scatterings with the past disc `D₋` » | ✓ `IsRegularSphere`, `GX.Thierry.RegularPicture`, and `GX.ScatterGlue.IsDiscMap` between the past discs |
| « the closed annulus […] is the same » | ✓ with a collar in the future disc |

## SCOPE (disclosed)

* **(a)** The compact parts which are left out are not explicit.
* **(b)** `exists_reading_of_iso` is stated for a part left out in either cone; in this target it is used for the future cone only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. The first part of `exists_half_iso` is that of `GX.ScatterGlue.exists_extend`.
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

/-! ## 1. Two scatterings with the same past disc are the same, off a compact part of the future discs -/

section Half

open GX.EndsProjective (HasHolonomy IsProjectiveEnds IsEndMap)
open GX.AnnulusIso (IsRegularSphere)
open GX.ScatterGlue

/-- A map which is, near every point of an open set, an isomorphism, and is injective there, is an isomorphism. -/
theorem exists_isIso_of_local {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : SingularHSStructure X} {A' : SingularHSStructure Y} (D : Opens X) (hne : Nonempty D) {f : X → Y} (hinj : InjOn f D)
    (hloc : ∀ x ∈ D, ∃ ψ : OpenPartialHomeomorph X Y, x ∈ ψ.source ∧ A.IsIso A' ψ ∧ f =ᶠ[𝓝 x] ψ) :
    ∃ Ψ : OpenPartialHomeomorph X Y, Ψ.source = D ∧ Ψ.target = f '' D ∧ (∀ x ∈ D, Ψ x = f x) ∧ A.IsIso A' Ψ := by
  have hcont : Continuous fun x : D => f x := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨ψ, h5, -, h6⟩ := hloc x x.2
    exact ((ψ.continuousAt h5).congr h6.symm).comp continuous_subtype_val.continuousAt
  have hopen : IsOpenMap fun x : D => f x := by
    refine isOpenMap_iff_nhds_le.2 fun x => ?_
    obtain ⟨ψ, h5, -, h6⟩ := hloc x x.2
    have e1 : map (fun y : D => f y) (𝓝 x) = map f (𝓝 (x : X)) := by
      rw [← map_nhds_subtype_coe_eq_nhds x.2 (D.isOpen.mem_nhds x.2), map_map]; rfl
    rw [e1, map_congr h6, ψ.map_nhds_eq h5, h6.self_of_nhds]
  have hE : IsOpenEmbedding fun x : D => f x := .of_continuous_injective_isOpenMap hcont (fun x y h => Subtype.ext (hinj x.2 y.2 h)) hopen
  let Ψ := (D.openPartialHomeomorphSubtypeCoe hne).symm.trans (hE.toOpenPartialHomeomorph _)
  have hΨs : Ψ.source = D := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, Opens.openPartialHomeomorphSubtypeCoe_target, IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
  have hΨ : ∀ x ∈ D, Ψ x = f x := fun x hx => by
    have e : (((D.openPartialHomeomorphSubtypeCoe hne).symm x : D) : X) = x := (D.openPartialHomeomorphSubtypeCoe hne).right_inv (by rw [Opens.openPartialHomeomorphSubtypeCoe_target]; exact hx)
    show f ((D.openPartialHomeomorphSubtypeCoe hne).symm x : D) = f x
    rw [e]
  refine ⟨Ψ, hΨs, ?_, hΨ, fun x hx => ?_, fun x hx hxs e he hxe e' he' hxe' => ?_⟩
  · rw [← Ψ.image_source_eq_target, hΨs]; exact image_congr hΨ
  · rw [hΨs] at hx
    obtain ⟨ψ, h5, h6, h7⟩ := hloc x hx
    rw [hΨ x hx, h7.self_of_nhds]; exact h6.1 x h5
  · rw [hΨs] at hx
    obtain ⟨ψ, h5, h6, h7⟩ := hloc x hx
    rw [hΨ x hx, h7.self_of_nhds] at hxe'
    obtain ⟨g, hg⟩ := h6.2 x h5 hxs e he hxe e' he' hxe'
    refine ⟨g, ?_⟩
    filter_upwards [hg, h7, D.isOpen.mem_nhds hx] with y l1 l2 l3
    rw [hΨ y l3, l2]; exact l1

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {B : SingularHSStructure S} {B' : SingularHSStructure S'} {T Hm Hp Cm Cp : Set S} {T' Hm' Hp' Cm' Cp' : Set S'} {P₁ : OpenPartialHomeomorph S S'}

/-- **The same past disc**: an isomorphism of the past discs extends to an isomorphism of everything but a compact part of the future discs. -/
theorem exists_half_iso (hS : IsRegularSphere B) (hP : Thierry.RegularPicture B T Hm Hp Cm Cp) (hS' : IsRegularSphere B') (hP' : Thierry.RegularPicture B' T' Hm' Hp' Cm' Cp')
    (h₁ : IsDiscMap B B' Hm Hm' P₁) :
    ∃ ψ : OpenPartialHomeomorph S S', B.IsIso B' ψ ∧ (∀ x, x ∉ ψ.source → x ∈ Hp) ∧ (∀ y, y ∉ ψ.target → y ∈ Hp') ∧ ∀ x ∈ closure Hm, x ∈ ψ.source ∧ ψ x = P₁ x := by
  classical
  obtain ⟨d₁, d₂⟩ := lightDiscs hS hP
  obtain ⟨d₁', d₂'⟩ := lightDiscs hS' hP'
  haveI := hS.surface.1.t2Space
  haveI := hS'.surface.1.t2Space
  haveI : CompactSpace S := hS.sphere.some.symm.compactSpace
  haveI : CompactSpace S' := hS'.sphere.some.symm.compactSpace
  obtain ⟨y1, y2, hTs, hTc⟩ := hS.annulus hP
  obtain ⟨y1', y2', hTs', hTc'⟩ := hS'.annulus hP'
  obtain ⟨o1, o2, o3, o4⟩ := IsReplaced.parts_old hP
  obtain ⟨o1', o2', o3', o4'⟩ := IsReplaced.parts_old hP'
  obtain ⟨E, D, hE⟩ := d₁.exists_cov
  set k := h₁.circ d₁ d₁'
  have hE' : Cov B' Cm' false (k ∘ E) D := (h₁.isProj_circ d₁ d₁').cov hE d₁.regular
  have s1 := (DeSitterSide.isSidePair_iff_isDev y1 d₁.regular).2 ((cov_iff_isDev d₁).1 hE)
  have s1' := (DeSitterSide.isSidePair_iff_isDev y1' d₁'.regular).2 ((cov_iff_isDev d₁').1 hE')
  have hT0 : T ∩ B.sing = ∅ := subset_empty_iff.1 fun x hx => hTs ▸ (⟨subset_closure hx.1, hx.2⟩ : x ∈ closure T ∩ B.sing)
  obtain ⟨f, hf, -⟩ := ((AnnulusNormalForm.hasNormalForm_of_hyps y1 hT0 (AnnulusNormalForm.nonisolated_of_closure hTs)).2 E D s1).2.1
  obtain ⟨E₁, E₁', φ, t1, t1', hφ, hl⟩ := AnnulusIso.exists_iso (g := 1) y1 y2 y1' y2' s1 s1' hf hf (by simp)
  have hTo : IsOpen T := hP.annulus.1
  have hTne : T.Nonempty := by obtain ⟨e⟩ := hP.annulus.2; exact ⟨_, (e.symm (1, 0)).2⟩
  obtain ⟨Θ, a1, a2, a3, a4, a5, a6, a7, a8⟩ := AnnulusCollar.exists_annulus_extension hφ hTo hTne hTs hTs'
  have hCmT : Cm ⊆ closure T := fun z hz => hTc ▸ Or.inl (Or.inr hz)
  have hTcl : T ⊆ closure T := subset_closure
  have e₁ : ∀ z ∈ Cm, P₁ z = Θ z := fun z hz => by
    obtain ⟨a, ha⟩ := hE.cover.surjective ⟨z, hz⟩
    have ha' : (E a : S) = z := congrArg Subtype.val ha
    have h5 := hl.photon a a rfl ⟨z, hCmT hz⟩ ha'.symm
    rw [a3 ⟨z, hCmT hz⟩, h5]
    show P₁ z = P₁ (E a)
    rw [ha']
  have hHmo : IsOpen Hm := hP.disc_past.1
  have hreg : ∀ x ∈ Θ.source, x ∈ Hm ↔ Θ x ∈ Hm' := fun x hx => by
    have k1 : x ∉ B.sing := a5 x hx
    have k2 : Θ x ∉ B'.sing := a6 _ (Θ.map_source hx)
    rw [← o1, ← o1']
    constructor
    · rintro (h | h)
      · exact Or.inl ((a8 x hx _).2 h)
      · exact absurd (B.singPiece_subset_sing _ h) k1
    · rintro (h | h)
      · exact Or.inl ((a8 x hx _).1 h)
      · exact absurd (B'.singPiece_subset_sing _ h) k2
  have c1 := h₁.image_closure d₁ d₁'
  have c2 := h₁.image_circle d₁ d₁'
  have hout : ∀ x ∈ Θ.source, x ∉ closure Hm → Θ x ∉ closure Hm' := fun x hx hxn hc => by
    rcases d₁'.mem_closure.1 hc with h | h
    · exact hxn (subset_closure ((hreg x hx).2 h))
    · rw [← c2] at h
      obtain ⟨z, hz, hzx⟩ := h
      rw [e₁ z hz] at hzx
      exact hxn (d₁.mem_closure.2 (Or.inr (Θ.injOn (a1 (hCmT hz)) hx hzx ▸ hz)))
  let F : S → S' := fun x => if x ∈ closure Hm then P₁ x else Θ x
  have v1 : ∀ x ∈ closure Hm, F x = P₁ x := fun x hx => if_pos hx
  have v2 : ∀ x, x ∉ closure Hm → F x = Θ x := fun x hx => if_neg hx
  let D₀ : Opens S := ⟨Hm ∪ Θ.source, hHmo.union Θ.open_source⟩
  have hne : Nonempty D₀ := by obtain ⟨x, hx⟩ := hTne; exact ⟨⟨x, Or.inr (a1 (hTcl hx))⟩⟩
  have hDs : ∀ x ∈ D₀, x ∉ closure Hm → x ∈ Θ.source := fun x hx hn => (show x ∈ Hm ∪ Θ.source from hx).resolve_left fun h => hn (subset_closure h)
  have hinj : InjOn F D₀ := fun x hx y hy hxy => by
    by_cases h : x ∈ closure Hm <;> by_cases h' : y ∈ closure Hm
    · rw [v1 x h, v1 y h'] at hxy; exact P₁.injOn (h₁.source h) (h₁.source h') hxy
    · rw [v1 x h, v2 y h'] at hxy
      exact absurd (hxy ▸ c1 ▸ mem_image_of_mem P₁ h) (hout y (hDs y hy h') h')
    · rw [v2 x h, v1 y h'] at hxy
      exact absurd (hxy ▸ c1 ▸ mem_image_of_mem P₁ h') (hout x (hDs x hx h) h)
    · rw [v2 x h, v2 y h'] at hxy; exact Θ.injOn (hDs x hx h) (hDs y hy h') hxy
  have hloc : ∀ x ∈ D₀, ∃ ψ : OpenPartialHomeomorph S S', x ∈ ψ.source ∧ B.IsIso B' ψ ∧ F =ᶠ[𝓝 x] ψ := fun x hx => by
    by_cases h : x ∈ closure Hm
    · rcases d₁.mem_closure.1 h with h2 | h2
      · exact ⟨P₁, h₁.source h, h₁.iso, mem_of_superset (hHmo.mem_nhds h2) fun y hy => v1 y (subset_closure hy)⟩
      · refine ⟨P₁, h₁.source h, h₁.iso, ?_⟩
        have hg := germ_of_circle hE d₁.regular h₁.iso a4 h2 (fun z hz => h₁.source (d₁.mem_closure.2 (Or.inr hz))) (fun z hz => a1 (hCmT hz)) e₁
        filter_upwards [hg] with y l1
        by_cases hy : y ∈ closure Hm
        · exact v1 y hy
        · rw [v2 y hy]; exact l1.symm
    · exact ⟨Θ, hDs x hx h, a4, mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds h) fun y hy => v2 y hy⟩
  obtain ⟨Ψ, h1, h2, h3, h4⟩ := exists_isIso_of_local D₀ hne hinj hloc
  have hclD : ∀ x ∈ closure Hm, x ∈ D₀ := fun x hx => by
    rcases d₁.mem_closure.1 hx with h | h
    · exact Or.inl h
    · exact Or.inr (a1 (hCmT h))
  refine ⟨Ψ, h4, fun x hx => ?_, fun y hy => ?_, fun x hx => ⟨by rw [h1]; exact hclD x hx, (h3 x (hclD x hx)).trans (v1 x hx)⟩⟩
  · rw [h1] at hx
    have hx : ¬ (x ∈ Hm ∨ x ∈ Θ.source) := hx
    push Not at hx
    rcases IsReplaced.mem_cases hP x with h | h | h | h | h
    · exact absurd (a1 (hTcl h)) hx.2
    · exact absurd h hx.1
    · exact h
    · exact absurd (a1 (hCmT h)) hx.2
    · exact absurd (a1 (hTc ▸ Or.inr h)) hx.2
  · rw [h2] at hy
    have hclT' : ∀ y ∈ closure T', y ∈ F '' D₀ := fun y hy' => by
      have k1 := Θ.map_target (a2 hy')
      have k2 := Θ.right_inv (a2 hy')
      have k3 : Θ.symm y ∈ closure T := (a7 _ k1).1 (k2.symm ▸ hy')
      refine ⟨Θ.symm y, Or.inr k1, ?_⟩
      by_cases h : Θ.symm y ∈ closure Hm
      · rw [v1 _ h]
        rcases d₁.mem_closure.1 h with h5 | h5
        · exfalso
          rw [← o1] at h5
          rcases h5 with h5 | h5
          · have h6 : Θ.symm y ∈ T ∪ Cm ∪ Cp := by rw [hTc]; exact k3
            have h5' : Θ.symm y ∈ B.hypPart false := Or.inl h5
            rcases h6 with (h6 | h6) | h6
            · exact Set.disjoint_left.1 (B.disjoint_hypPart_dsPart false) h5' (o3 ▸ h6)
            · exact (o4 ▸ Or.inl h6 : Θ.symm y ∈ B.photonPart) (Or.inl (Or.inr h5'))
            · exact (o4 ▸ Or.inr h6 : Θ.symm y ∈ B.photonPart) (Or.inl (Or.inr h5'))
          · exact a5 _ k1 (B.singPiece_subset_sing _ h5)
        · rw [e₁ _ h5, k2]
      · rw [v2 _ h, k2]
    rcases IsReplaced.mem_cases hP' y with h | h | h | h | h
    · exact absurd (hclT' y (subset_closure h)) hy
    · have h5 : y ∈ P₁ '' Hm := by rw [h₁.image]; exact h
      obtain ⟨x, hx, rfl⟩ := h5
      exact absurd ⟨x, Or.inl hx, v1 x (subset_closure hx)⟩ hy
    · exact h
    · exact absurd (hclT' y (hTc' ▸ Or.inl (Or.inr h))) hy
    · exact absurd (hclT' y (hTc' ▸ Or.inr h)) hy

end Half

/-! ## 2. The surface of directions of a point of a particle -/

section Apex

variable {θ : ℝ} [hθ0 : Fact (0 < θ)] {ω : BiSusp (AddCircle θ) → 𝕄}

/-- A point of a closed cone which is time-like is in the open one. -/
theorem mem_hypPart_of_causPart {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} (hω : B.IsRayDir ω) {b : Bool} {y : S} (h : y ∈ B.causPart b) (hq : quad B ω y < 0) : y ∈ B.toSingular.hypPart b := by
  have h1 : (0 : ℝ≥0) < (Susp.mk (y, 1) : Susp S).r := one_pos
  obtain ⟨v, hv⟩ := LiftedSingularHSStructure.exists_isRad (B := B) (ω := ω) h1
  rw [quad, B.valQ_eq hv] at hq
  have hd : (Susp.mk (y, 1) : Susp S).dir = y := Susp.dir_mk_of_pos one_pos
  exact hd ▸ (hv.hypCone_iff hω b).1 ⟨(hv.causCone_iff hω b).2 (hd.symm ▸ h), hq⟩

theorem apex_pt_mem : (coneApexCircle θ).pt ∈ HS.piece 2 .hypPlus := HS.pole_mem_hypPlus

theorem exists_ang (x : BiSusp (AddCircle θ)) : ∃ (s : ℝ) (t : Icc (0 : ℝ) Real.pi), x = BiSusp.mk ((coneApexDevData θ).E s) t := by
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
  obtain ⟨s, rfl⟩ := (coneApexDevData θ).periodic.surjective σ
  exact ⟨s, t, rfl⟩

theorem quad_apex (hω : (coneApexDevData θ).liftedSusp.IsRayDir ω) (x : BiSusp (AddCircle θ)) :
    quad (coneApexDevData θ).liftedSusp ω x = -Real.cos (BiSusp.ht x) ^ 2 + Real.sin (BiSusp.ht x) ^ 2 := by
  obtain ⟨s, t, rfl⟩ := exists_ang x
  have h := valQ_suspPt (coneApexDevData θ) hω ((s, t), 1)
  have e : (coneApexDevData θ).suspPt ((s, t), 1) = Susp.mk (BiSusp.mk ((coneApexDevData θ).E s) t, 1) := rfl
  rw [e] at h
  obtain ⟨k1, k2⟩ := suspDev_coneApex (θ := θ) ((s, t), 1)
  rw [quad, h, BiSusp.ht_mk]
  show -(_ : ℝ) ^ 2 + ‖_‖ ^ 2 = _
  rw [k1, k2]; simp

/-- The time coordinate has the sign of the part. -/
theorem sign_apex (hω : (coneApexDevData θ).liftedSusp.IsRayDir ω) {b : Bool} {x : BiSusp (AddCircle θ)} (hx : x ∈ (coneApexDevData θ).liftedSusp.causPart b) :
    0 < leafSign b * Real.cos (BiSusp.ht x) := by
  have hq := quad_apex hω x
  have hv : ∃ v : 𝕄, CausCone b v ∧ v.1 = Real.cos (BiSusp.ht x) := by
    obtain ⟨s, t, rfl⟩ := exists_ang x
    obtain ⟨k1, -⟩ := suspDev_coneApex (θ := θ) ((s, t), 1)
    rw [NNReal.coe_one, one_mul] at k1
    refine ⟨(coneApexDevData θ).suspDev ((s, t), 1), ?_, by rw [k1, BiSusp.ht_mk]⟩
    have e1 : (coneApexDevData θ).suspDev ((s, t), 1) = arcVec (coneApexCircle θ).pt ((coneApexDevData θ).vlift s) t := by
      show ((1 : ℝ≥0) : ℝ) • _ = _
      rw [NNReal.coe_one, one_smul]
    by_cases hneg : quad (coneApexDevData θ).liftedSusp ω (BiSusp.mk ((coneApexDevData θ).E s) t) < 0
    · have h1 := mem_hypPart_of_causPart hω hx hneg
      rw [(coneApexDevData θ).toSingular_liftedSusp, AnnulusCollar.mem_hypPart_iff_arcPt _ apex_pt_mem, arcPt,
        GX.rayNormalize_mem_hypPiece_iff _ (arcVec_ne_zero _ ((coneApexDevData θ).tpMk_vlift_ne s) t)] at h1
      rw [e1]; exact h1.causCone
    · have hreg : BiSusp.mk ((coneApexDevData θ).E s) t ∉ (coneApexDevData θ).liftedSusp.sing := fun hs => by
        have h2 : BiSusp.mk ((coneApexDevData θ).E s) t ∈ BiSusp.poles (AddCircle θ) := hs
        apply hneg
        rw [hq, Real.sin_eq_zero_iff_cos_eq.2 (by rcases h2 with h3 | h3 <;> rw [h3] <;> simp)]
        have : Real.cos (BiSusp.ht (BiSusp.mk ((coneApexDevData θ).E s) t)) ^ 2 = 1 := by rcases h2 with h3 | h3 <;> rw [h3] <;> simp
        rw [this]; norm_num
      obtain ⟨a, ha, hya⟩ := LiftedSingularHSStructure.exists_atlas_of_notMem_sing hreg
      have hz : Susp.mk (BiSusp.mk ((coneApexDevData θ).E s) t, 1) ∈ (a.kConeChart (-1)).source := LiftedSingularHSStructure.mem_kConeChart_source_iff.2 ⟨one_pos, by rw [Susp.dir_mk_of_pos one_pos]; exact hya⟩
      obtain ⟨g, hg⟩ := GammaLinkCircle.DevData.eventually_kChart_lift (Δ := coneApexDevData θ) (κ := -1) (X := Unit) (x₀ := ()) ⟨a, ha, rfl⟩ (ŝ := fun _ => s) continuous_const (τ := fun _ => t) (ρ := fun _ => 1) hz
      have h1 := hg.self_of_nhds
      rw [LiftedChart.coe_kConeChart, ← kStraight_lorentz (-1) (g : Causal.Flat.lorentz 2).2] at h1
      have h2 : a.radial (Susp.mk (BiSusp.mk ((coneApexDevData θ).E s) t, 1)) = ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((coneApexDevData θ).suspDev ((s, t), 1)) := kStraight_injective (-1) h1
      have h3 := LiftedSingularHSStructure.isRad_radial (ω := ω) ha (z := Susp.mk (BiSusp.mk ((coneApexDevData θ).E s) t, (1 : ℝ≥0))) one_pos (by rw [Susp.dir_mk_of_pos one_pos]; exact hya)
      have h4 := (h3.causCone_iff hω b).2 (by rw [Susp.dir_mk_of_pos one_pos]; exact hx)
      rw [h2, LiftedSingularHSStructure.causCone_lorentz] at h4
      exact h4
  obtain ⟨v, h1, h2⟩ := hv
  rw [← h2]
  have h3 : v.1 ≠ 0 := fun h0 => by
    have hc : Real.cos (BiSusp.ht x) = 0 := h2.symm.trans h0
    have h4 : 0 < quad (coneApexDevData θ).liftedSusp ω x := by
      have := Real.sin_sq_add_cos_sq (BiSusp.ht x)
      rw [hq]; rw [hc] at this ⊢; linarith
    have h5 : quad (coneApexDevData θ).liftedSusp ω x ≤ 0 := by
      have k1 : (0 : ℝ≥0) < (Susp.mk (x, 1) : Susp _).r := one_pos
      obtain ⟨w, hw⟩ := LiftedSingularHSStructure.exists_isRad (B := (coneApexDevData θ).liftedSusp) (ω := ω) k1
      have k2 := (hw.causCone_iff hω b).2 (by rw [Susp.dir_mk_of_pos one_pos]; exact hx)
      rw [quad, LiftedSingularHSStructure.valQ_eq hw]
      cases b
      · have := k2.2; rwa [Causal.Flat.minkQ_neg] at this
      · exact k2.2
    linarith
  cases b
  · have h4 : 0 ≤ -v.1 := h1.1
    simp only [leafSign, cond_false]
    rcases h4.eq_or_lt with h5 | h5
    · exact absurd (by linarith) h3
    · linarith
  · have h4 : 0 ≤ v.1 := h1.1
    simp only [leafSign, cond_true]
    rcases h4.eq_or_lt with h5 | h5
    · exact absurd h5.symm h3
    · linarith

end Apex

/-! ## 3. The factor between the lifts -/

section Factor

open GX.AnnulusIso (IsAnnulusIso IsRegularSphere)

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'} {ω : S → 𝕄} {ω' : S' → 𝕄}

theorem quad_lift {a : LiftedChart S} (ha : a ∈ B.atlas) {y : S} (hy : y ∈ a.chart.source) : quad B ω y = Causal.Flat.minkQ (a.lift y) := by
  rw [quad, valQ_mk_of_mem ha hy one_pos, NNReal.coe_one, one_smul]

/-- An isomorphism of surfaces of directions is, on the lifts, an element of `SO₀(1,2)` up to one continuous positive factor `ρ`; at the time-like points the squares give the factor, the singular points included. -/
theorem exists_factor_of_iso [CompactSpace S] [T2Space S] [T2Space S'] (hB : IsLiftedSingularHSSurface S B) (hB' : IsLiftedSingularHSSurface S' B') (hω : B.IsRayDir ω) (hω' : B'.IsRayDir ω')
    {ψ : OpenPartialHomeomorph S S'} (hψ : B.toSingular.IsIso B'.toSingular ψ) (hs : ∀ y ∈ B.sing, quad B ω y < 0) (hout : ∀ y, y ∉ ψ.source → quad B ω y < 0) {D : Set S} (hD : IsOpen D) (hDψ : closure D ⊆ ψ.source) :
    ∃ ρ : S → ℝ≥0, Continuous ρ ∧ (∀ y, 0 < ρ y) ∧ (∀ y ∈ D, quad B ω y = ((ρ y : ℝ≥0) : ℝ) ^ 2 * quad B' ω' (ψ y)) ∧
      ∀ y ∈ D, ∀ a ∈ B.atlas, y ∈ a.chart.source → ∀ b ∈ B'.atlas, ψ y ∈ b.chart.source →
        ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y' in 𝓝 y, ((ρ y' : ℝ≥0) : ℝ) • b.lift (ψ y') = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y') := by
  classical
  have hN := continuous_quad hB hω
  have hN' := continuous_quad hB' hω'
  have hneg : ∀ y ∈ ψ.source, quad B ω y < 0 → quad B' ω' (ψ y) < 0 := fun y hy h => by
    obtain ⟨b, hb⟩ := (quad_neg_iff hω y).1 h
    exact (quad_neg_iff hω' _).2 ⟨b, (ScatterGlue.hypPart_iff hψ hy b).2 hb⟩
  -- a neighbourhood of the points which are not time-like, without singular point
  have hK₀ : IsClosed {y | 0 ≤ quad B ω y} := isClosed_le continuous_const hN
  have hU : IsOpen (ψ.source ∩ B.singᶜ) := ψ.open_source.inter B.toSingular.isClosed_sing.isOpen_compl
  obtain ⟨O, hO, hKO, hOU⟩ := normal_exists_closure_subset hK₀ hU fun y hy => ⟨by by_contra hn; exact absurd (hout y hn) (not_lt.2 hy), fun hn => absurd (hs y hn) (not_lt.2 hy)⟩
  have hOψ : closure O ⊆ ψ.source := hOU.trans inter_subset_left
  have hc : IsCompact (closure O) := isClosed_closure.isCompact
  have hcl : ψ '' closure O = closure (ψ '' O) :=
    Subset.antisymm (ψ.continuousOn.mono hOψ).image_closure (closure_minimal (image_mono subset_closure) (hc.image_of_continuousOn (ψ.continuousOn.mono hOψ)).isClosed)
  let φ : closure O ≃ₜ closure (ψ '' O) := ψ.homeomorphOfImageSubsetSource hOψ hcl
  have hφ : ∀ p : closure O, (φ p : S') = ψ p := fun _ => rfl
  have hiso : IsAnnulusIso B.toSingular B'.toSingular O ∅ ∅ (ψ '' O) ∅ ∅ φ := by
    refine ⟨fun p => ?_, fun _ => Iff.rfl, fun _ => Iff.rfl, fun p e he hpe e' he' hpe' => ?_⟩
    · rw [hφ]
      exact ⟨fun ⟨q, hq, hqp⟩ => ψ.injOn (hOψ (subset_closure hq)) (hOψ p.2) hqp ▸ hq, fun h => ⟨_, h, rfl⟩⟩
    · obtain ⟨g, hg⟩ := hψ.2 p (hOψ p.2) (hOU p.2).2 e he hpe e' he' hpe'
      exact ⟨g, continuous_subtype_val.continuousAt.eventually hg⟩
  obtain ⟨ρ₁, m, m', h1, h2, h3, h4⟩ := hiso.exists_radius (B := B) (B' := B') rfl rfl hO hc (eq_empty_of_forall_notMem fun y hy => (hOU hy.1).2 hy.2) (eq_empty_of_forall_notMem fun y hy => by
    rw [← hcl] at hy
    obtain ⟨⟨q, hq, rfl⟩, hy⟩ := hy
    exact (hOU hq).2 ((hψ.1 q (hOψ hq)).1 hy))
  have hρ₁ : ∀ p : closure O, 0 < ((ρ₁ p : ℝ≥0) : ℝ) := fun p => NNReal.coe_pos.2 (h2.trans_le (h3 p).1)
  have hrel : ∀ p : closure O, quad B ω p = ((ρ₁ p : ℝ≥0) : ℝ) ^ 2 * quad B' ω' (ψ p) := fun p => by
    obtain ⟨a, ha, hpa⟩ := LiftedSingularHSStructure.exists_atlas_of_notMem_sing (B := B) (σ := (p : S)) (hOU p.2).2
    obtain ⟨b, hb, hpb⟩ := LiftedSingularHSStructure.exists_atlas_of_notMem_sing (B := B') (σ := ψ p) fun h => (hOU p.2).2 ((hψ.1 p (hOψ p.2)).1 h)
    obtain ⟨G, hG⟩ := h4 p a ha hpa b hb hpb
    have h5 := congrArg Causal.Flat.minkQ hG.self_of_nhds
    rw [Causal.Flat.minkQ_smul, Causal.Flat.lorentz.minkQ_apply G.2] at h5
    rw [quad_lift ha hpa, quad_lift hb hpb]; exact h5.symm
  let f : S → ℝ := fun y => if h : y ∈ O then ((ρ₁ ⟨y, subset_closure h⟩ : ℝ≥0) : ℝ) else √(quad B ω y / quad B' ω' (ψ y))
  have f1 : ∀ y (h : y ∈ O), f y = ((ρ₁ ⟨y, subset_closure h⟩ : ℝ≥0) : ℝ) := fun y h => dif_pos h
  have f2 : ∀ y ∈ ψ.source, quad B ω y < 0 → f y = √(quad B ω y / quad B' ω' (ψ y)) := fun y hy h => by
    by_cases hyO : y ∈ O
    · have h5 := hrel ⟨y, subset_closure hyO⟩
      have h5 : quad B ω y = ((ρ₁ ⟨y, subset_closure hyO⟩ : ℝ≥0) : ℝ) ^ 2 * quad B' ω' (ψ y) := h5
      rw [f1 y hyO, h5, mul_div_assoc, div_self (hneg y hy h).ne, mul_one, Real.sqrt_sq (hρ₁ _).le]
    · exact dif_neg hyO
  have hcase : ∀ y, y ∈ O ∨ quad B ω y < 0 := fun y => by
    by_cases h : 0 ≤ quad B ω y
    · exact Or.inl (hKO h)
    · exact Or.inr (not_le.1 h)
  have fpos : ∀ y ∈ ψ.source, 0 < f y := fun y hy => by
    rcases hcase y with h | h
    · rw [f1 y h]; exact hρ₁ _
    · rw [f2 y hy h]; exact Real.sqrt_pos.2 (div_pos_of_neg_of_neg h (hneg y hy h))
  have fsq : ∀ y ∈ ψ.source, quad B ω y = f y ^ 2 * quad B' ω' (ψ y) := fun y hy => by
    rcases hcase y with h | h
    · rw [f1 y h]; exact hrel ⟨y, subset_closure h⟩
    · rw [f2 y hy h, Real.sq_sqrt (div_pos_of_neg_of_neg h (hneg y hy h)).le, div_mul_cancel₀ _ (hneg y hy h).ne]
  have fcont : ContinuousOn f ψ.source := fun y hy => by
    refine ContinuousAt.continuousWithinAt ?_
    rcases hcase y with h | h
    · have k1 : ContinuousAt (fun z : O => f z) ⟨y, h⟩ := by
        have : (fun z : O => f z) = fun z : O => ((ρ₁ (inclusion subset_closure z) : ℝ≥0) : ℝ) := funext fun z => f1 z z.2
        rw [this]; exact (NNReal.continuous_coe.comp (h1.comp (continuous_inclusion subset_closure))).continuousAt
      rw [ContinuousAt, ← map_nhds_subtype_coe_eq_nhds h (hO.mem_nhds h), tendsto_map'_iff]; exact k1
    · have k1 : ContinuousAt (fun y => √(quad B ω y / quad B' ω' (ψ y))) y :=
        Real.continuous_sqrt.continuousAt.comp (hN.continuousAt.div (hN'.continuousAt.comp (ψ.continuousAt hy)) (hneg y hy h).ne)
      refine k1.congr ?_
      filter_upwards [ψ.open_source.mem_nhds hy, hN.continuousAt.eventually (gt_mem_nhds h)] with z l1 l2 using (f2 z l1 l2).symm
  -- an extension to the whole surface
  let F : C(closure D, ℝ) := ⟨fun y => Real.log (f y), continuous_iff_continuousAt.2 fun y =>
    ((fcont.continuousAt (ψ.open_source.mem_nhds (hDψ y.2))).comp continuous_subtype_val.continuousAt).log (fpos y (hDψ y.2)).ne'⟩
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq isClosed_closure F
  have hGf : ∀ y ∈ closure D, Real.exp (G y) = f y := fun y hy => by
    have h5 : G y = Real.log (f y) := congrArg (fun k : C(closure D, ℝ) => k ⟨y, hy⟩) hG
    rw [h5, Real.exp_log (fpos y (hDψ hy))]
  refine ⟨fun y => ⟨Real.exp (G y), (Real.exp_pos _).le⟩, (Real.continuous_exp.comp G.continuous).subtype_mk _, fun y => Real.exp_pos _, fun y hy => ?_, fun y hy a ha hya b hb hyb => ?_⟩
  · show _ = Real.exp (G y) ^ 2 * _
    rw [hGf y (subset_closure hy)]; exact fsq y (hDψ (subset_closure hy))
  · have hyψ := hDψ (subset_closure hy)
    have hev : ∀ᶠ y' in 𝓝 y, Real.exp (G y') = f y' := by filter_upwards [hD.mem_nhds hy] with y' h using hGf y' (subset_closure h)
    rcases hcase y with h | h
    · obtain ⟨g, hg⟩ := h4 ⟨y, subset_closure h⟩ a ha hya b hb hyb
      refine ⟨g, ?_⟩
      have k1 : ∀ᶠ z : O in 𝓝 ⟨y, h⟩, f z • b.lift (ψ z) = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift z) := by
        filter_upwards [(continuous_inclusion (subset_closure (s := O))).continuousAt.eventually hg] with z hz
        rw [f1 z z.2]; exact hz
      have k2 : ∀ᶠ z in 𝓝 y, f z • b.lift (ψ z) = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift z) := by
        rw [← map_nhds_subtype_coe_eq_nhds h (hO.mem_nhds h), eventually_map]; exact k1
      filter_upwards [k2, hev] with z l1 l2
      show Real.exp (G z) • _ = _
      rw [l2]; exact l1
    · obtain ⟨g, hg⟩ := hψ.2 y hyψ (LiftedSingularHSStructure.notMem_sing_of_mem_chart ha hya) _ ⟨a, ha, rfl⟩ hya _ ⟨b, hb, rfl⟩ hyb
      refine ⟨g, ?_⟩
      filter_upwards [hg, hev, ψ.open_source.mem_nhds hyψ, hN.continuousAt.eventually (gt_mem_nhds h), a.chart.open_source.mem_nhds hya, (ψ.continuousAt hyψ).preimage_mem_nhds (b.chart.open_source.mem_nhds hyb)] with z l1 l2 l3 l4 l5 l6
      show Real.exp (G z) • _ = _
      have n1 := a.lift_ne z l5
      have n2 := b.lift_ne _ l6
      have n3 : (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift z) ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 n1
      rw [b.chart_eq_rayNormalize l6 (HS.pole 2), a.chart_eq_rayNormalize l5 (HS.pole 2), lorentz_smul_rayNormalize g n1] at l1
      have l1 := congrArg Subtype.val l1
      rw [coe_rayNormalize _ n2, coe_rayNormalize _ n3] at l1
      set k : ℝ := ‖(g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift z)‖ * ‖b.lift (ψ z)‖⁻¹ with hk
      have hk0 : 0 < k := mul_pos (norm_pos_iff.2 n3) (inv_pos.2 (norm_pos_iff.2 n2))
      have hkz : (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift z) = k • b.lift (ψ z) := by
        rw [hk, mul_smul, l1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 n3), one_smul]
      have l7 := congrArg Causal.Flat.minkQ hkz
      rw [Causal.Flat.minkQ_smul, Causal.Flat.lorentz.minkQ_apply g.2, ← quad_lift (ω := ω) ha l5, ← quad_lift (ω := ω') hb l6, fsq z l3] at l7
      have l8 : f z = k := (pow_left_inj₀ (fpos z l3).le hk0.le two_ne_zero).1 (mul_right_cancel₀ (hneg z l3 l4).ne l7)
      rw [l2, l8, hkz]

end Factor

/-! ## 4. The reading of `e(Σ)` from an isomorphism of a part of `Σ` -/

section Reading

open GX.AnnulusIso (IsRegularSphere)

variable {θ : ℝ} [hθ0 : Fact (0 < θ)]

/-- The embedding of `e(Σ_θ)` in `𝒫_θ`, `Σ_θ` the surface of directions of a point of a particle of angle `θ`; it is fixed once and for all. -/
def modelEmb (θ : ℝ) [Fact (0 < θ)] : Susp (BiSusp (AddCircle θ)) → ParticleSpace θ := (exists_modelEmbedding (θ := θ)).choose

theorem modelEmb_spec : ((coneApexDevData θ).liftedSusp.kSuspStructure (-1)).IsIsometricEmbedding (particleStructure θ) (modelEmb θ) ∧
      (∀ x ∈ (Susp.O : Set (Susp (BiSusp (AddCircle θ)))), modelEmb θ x = (0, apex)) ∧ range (modelEmb θ) = coneDomain θ ∧
      ∀ (x : BiSusp (AddCircle θ)) (r : ℝ≥0) (v : 𝕄), v.1 = (r : ℝ) * Real.cos (BiSusp.ht x) → ‖v.2‖ = (r : ℝ) * Real.sin (BiSusp.ht x) →
        (modelEmb θ (Susp.mk (x, r))).1 = tm v ∧ rad (modelEmb θ (Susp.mk (x, r))).2 = rd v := (exists_modelEmbedding (θ := θ)).choose_spec

variable {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {β : Set Bool}

/-- **From an isomorphism `ψ` of a part of `Σ` onto a part of `Σ_θ` to a reading of `e(Σ)` in `𝒫_θ`**: what is not in the domain or in the image of `ψ` is in the future disc, or in the past disc, as `β` says. The reading is
`[y, r] ↦ [ψ y, ρ(y) r]` followed by the embedding of `e(Σ_θ)` in `𝒫_θ`. -/
theorem exists_reading_of_iso (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hω : B.IsRayDir ω) {ψ : OpenPartialHomeomorph S (BiSusp (AddCircle θ))}
    (hψ : B.toSingular.IsIso (coneApexDevData θ).suspStructure ψ) (hout : ∀ y, y ∉ ψ.source → ∃ b ∈ β, y ∈ B.toSingular.hypPart b) (hout' : ∀ x, x ∉ ψ.target → ∃ b ∈ β, x ∈ (coneApexDevData θ).suspStructure.hypPart b) :
    ∃ (D : Set S) (m₀ : S → ℝ) (J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)) (ρ : S → ℝ≥0), IsReading B ω β D m₀ J ∧ D ⊆ ψ.source ∧ (∀ y, 0 < ρ y) ∧
      ∀ z ∈ J.source, J z = modelEmb θ (Susp.mk (ψ z.dir, ρ z.dir * z.r)) := by
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  haveI : T2Space S := hB.1.t2Space
  set Δ := coneApexDevData θ with hΔ
  obtain ⟨jE, jO, jr, jc⟩ := modelEmb_spec (θ := θ)
  obtain ⟨ω', hω'⟩ := LiftedSingularHSStructure.exists_isRayDir Δ.isLiftedSingularHSSurface
  haveI : T2Space (BiSusp (AddCircle θ)) := Δ.isLiftedSingularHSSurface.1.t2Space
  have hψ' : B.toSingular.IsIso Δ.liftedSusp.toSingular ψ := by rw [Δ.toSingular_liftedSusp]; exact hψ
  -- a smaller domain
  let Uβ : Set S := ⋃ b ∈ β, B.toSingular.hypPart b
  have hUβ : IsOpen Uβ := isOpen_biUnion fun b _ => B.toSingular.isOpen_hypPart b
  obtain ⟨D, hD, hKD, hDψ⟩ := normal_exists_closure_subset hUβ.isClosed_compl ψ.open_source fun y hy => by
    by_contra hn
    obtain ⟨b, hb, h1⟩ := hout y hn
    exact hy (mem_biUnion hb h1)
  have hDoff : ∀ y, y ∉ D → ∃ b ∈ β, y ∈ B.toSingular.hypPart b := fun y hy => by
    by_contra hn
    push Not at hn
    exact hy (hKD fun h => by simp only [Uβ, mem_iUnion] at h; obtain ⟨b, hb, h1⟩ := h; exact hn b hb h1)
  have hDs : D ⊆ ψ.source := subset_closure.trans hDψ
  have hsn : ∀ y ∈ B.sing, quad B ω y < 0 := fun y hy => by
    obtain ⟨b, hb⟩ := hA.timelike y hy
    exact (quad_neg_iff hω y).2 ⟨b, Or.inr hb⟩
  obtain ⟨ρ, r1, r2, r3, r4⟩ := exists_factor_of_iso hB Δ.isLiftedSingularHSSurface hω hω' hψ' hsn (fun y hy => by
    obtain ⟨b, -, h⟩ := hout y hy
    exact (quad_neg_iff hω y).2 ⟨b, h⟩) hD hDψ
  obtain ⟨jh, j1, j2, j3⟩ := jE
  have j2' : ∀ z, jh z = modelEmb θ z := fun z => congrFun j2 z
  let ψD := ψ.restrOpen D hD
  have hψDs : ψD.source = D := by rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_eq_right.2 hDs
  let m₀ : S → ℝ := fun y => ((ρ y : ℝ≥0) : ℝ) * Real.cos (BiSusp.ht (ψ y))
  let J := (suspPH ψD r1 r2).trans jh
  have hJi : (B.kSuspStructure (-1)).IsIso (particleStructure θ) J := (isIso_suspPH (ψ := ψD) r1 r2 (-1) (fun y hy => hψ'.1 y (hDs (hψDs.subset hy))) (fun y hy => r4 y (hψDs.subset hy))).trans j3
  have hjs : ∀ z, z ∈ jh.source := fun z => j1 ▸ mem_univ z
  have hsrc : J.source = suspCone D := by
    rw [OpenPartialHomeomorph.trans_source, j1, preimage_univ, inter_univ, ← hψDs]; rfl
  have hJ : ∀ z ∈ J.source, J z = modelEmb θ (Susp.mk (ψ z.dir, ρ z.dir * z.r)) := fun z _ => j2' _
  have hquad : ∀ y ∈ D, quad B ω y = -(m₀ y) ^ 2 + (((ρ y : ℝ≥0) : ℝ) * Real.sin (BiSusp.ht (ψ y))) ^ 2 := fun y hy => by
    rw [r3 y hy, quad_apex hω']; simp only [m₀]; ring
  have hsin : ∀ x : BiSusp (AddCircle θ), 0 ≤ Real.sin (BiSusp.ht x) := fun x => by
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
    rw [BiSusp.ht_mk]; exact Real.sin_nonneg_of_nonneg_of_le_pi t.2.1 t.2.2
  refine ⟨D, m₀, J, ρ, ⟨hD, hJi, hsrc, ?_, hDoff, fun y hy hq h0 => ?_, fun y hy => ?_, fun b y hyb hy => ?_, fun z hz => ?_, fun w hw hwt => ?_⟩, hDs, r2, hJ⟩
  · exact (NNReal.continuous_coe.comp r1).continuousOn.mul (Real.continuous_cos.comp_continuousOn ((BiSusp.continuous_ht).comp_continuousOn (ψ.continuousOn.mono hDs)))
  · have h1 := hquad y hy
    rw [hq, h0] at h1
    have h2 : ((ρ y : ℝ≥0) : ℝ) * Real.sin (BiSusp.ht (ψ y)) = 0 := by nlinarith
    have hρ0 : ((ρ y : ℝ≥0) : ℝ) ≠ 0 := (NNReal.coe_pos.2 (r2 y)).ne'
    have h3 : Real.cos (BiSusp.ht (ψ y)) = 0 := (mul_eq_zero.1 h0).resolve_left hρ0
    have h4 := (mul_eq_zero.1 h2).resolve_left hρ0
    have := Real.sin_sq_add_cos_sq (BiSusp.ht (ψ y))
    rw [h3, h4] at this; norm_num at this
  · rw [hquad y hy]; nlinarith [sq_nonneg (((ρ y : ℝ≥0) : ℝ) * Real.sin (BiSusp.ht (ψ y)))]
  · have h1 : ψ y ∈ Δ.liftedSusp.causPart b := by
      by_cases hq : quad B ω y < 0
      · exact Or.inl ((ScatterGlue.hypPart_iff hψ' (hDs hy) b).2 (mem_hypPart_of_causPart hω hyb hq))
      have hys : y ∉ B.sing := fun h => hq (hsn y h)
      obtain ⟨a, ha, hya⟩ := LiftedSingularHSStructure.exists_atlas_of_notMem_sing hys
      obtain ⟨c, hc, hyc⟩ := LiftedSingularHSStructure.exists_atlas_of_notMem_sing (B := Δ.liftedSusp) (σ := ψ y) fun h => hys ((hψ'.1 y (hDs hy)).1 h)
      obtain ⟨g, hg⟩ := r4 y hy a ha hya c hc hyc
      have k1 := (LiftedSingularHSStructure.IsDir.causCone_iff hω (Or.inr ⟨a, ha, hya, rfl⟩) b).2 hyb
      rw [← LiftedSingularHSStructure.causCone_lorentz g, ← hg.self_of_nhds, causCone_smul (NNReal.coe_pos.2 (r2 y))] at k1
      exact (LiftedSingularHSStructure.IsDir.causCone_iff hω' (Or.inr ⟨c, hc, hyc, rfl⟩) b).1 k1
    have h2 := sign_apex hω' h1
    have e : leafSign b * m₀ y = ((ρ y : ℝ≥0) : ℝ) * (leafSign b * Real.cos (BiSusp.ht (ψ y))) := by simp only [m₀]; ring
    rw [e]; exact mul_pos (NNReal.coe_pos.2 (r2 y)) h2
  · have hzD : z.dir ∈ D := (LiftedSingularHSStructure.mem_suspCone_iff.1 (hsrc ▸ hz)).2
    rw [hJ z hz]
    refine jc _ _ _ ?_ ?_
    · show (z.r : ℝ) * m₀ z.dir = _
      rw [NNReal.coe_mul]; simp only [m₀]; ring
    · show ‖(z.r : ℝ) • EuclideanSpace.single 0 (√(m₀ z.dir ^ 2 + quad B ω z.dir))‖ = _
      have e : m₀ z.dir ^ 2 + quad B ω z.dir = (((ρ z.dir : ℝ≥0) : ℝ) * Real.sin (BiSusp.ht (ψ z.dir))) ^ 2 := by rw [hquad _ hzD]; ring
      rw [e, Real.sqrt_sq (mul_nonneg (NNReal.coe_nonneg _) (hsin _)), norm_smul, PiLp.norm_single, Real.norm_of_nonneg z.r.coe_nonneg, Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (hsin _)), NNReal.coe_mul]; ring
  · have hwd : w ∈ range (modelEmb θ) := by rw [jr]; exact mem_coneDomain_of_lt hw
    obtain ⟨z', rfl⟩ := hwd
    obtain ⟨⟨x, s⟩, rfl⟩ := Susp.mk_surjective z'
    rcases eq_zero_or_pos s with h | h
    · exact Or.inl (jO _ h)
    right
    -- `x` is not in the image of `D`
    have hx : x ∉ ψ '' D := by
      rintro ⟨y, hy, rfl⟩
      refine hwt ?_
      have h1 : Susp.mk (y, s / ρ y) ∈ J.source := by rw [hsrc]; exact ⟨(y, s / ρ y), ⟨hy, div_pos h (r2 y)⟩, rfl⟩
      have h2 := J.map_source h1
      rw [hJ _ h1, Susp.dir_mk_of_pos (div_pos h (r2 y))] at h2
      have e : ρ y * (Susp.mk (y, s / ρ y) : Susp S).r = s := by
        show ρ y * (s / ρ y) = s
        rw [mul_div_cancel₀ _ (r2 y).ne']
      rwa [e] at h2
    have hxb : ∃ b ∈ β, x ∈ Δ.liftedSusp.toSingular.hypPart b := by
      by_cases hxt : x ∈ ψ.target
      · have h1 := ψ.map_target hxt
        obtain ⟨b, hb, h2⟩ := hDoff (ψ.symm x) fun h2 => hx ⟨_, h2, ψ.right_inv hxt⟩
        refine ⟨b, hb, ?_⟩
        have h3 := (ScatterGlue.hypPart_iff hψ' h1 b).2 h2
        rwa [ψ.right_inv hxt] at h3
      · rw [Δ.toSingular_liftedSusp]; exact hout' x hxt
    obtain ⟨b, hb, h1⟩ := hxb
    refine ⟨b, hb, ?_⟩
    have hs : (0 : ℝ) < s := NNReal.coe_pos.2 h
    let v : 𝕄 := ((s : ℝ) * Real.cos (BiSusp.ht x), EuclideanSpace.single 0 ((s : ℝ) * Real.sin (BiSusp.ht x)))
    have v2 : ‖v.2‖ = (s : ℝ) * Real.sin (BiSusp.ht x) := by
      show ‖EuclideanSpace.single _ _‖ = _
      rw [PiLp.norm_single, Real.norm_of_nonneg (mul_nonneg hs.le (hsin x))]
    obtain ⟨e1, e2⟩ := jc x s v rfl v2
    rw [e1, e2]
    have hq : Causal.Flat.minkQ v < 0 := by
      have k1 := (quad_neg_iff hω' x).2 ⟨b, h1⟩
      rw [quad_apex hω'] at k1
      show -((s : ℝ) * Real.cos (BiSusp.ht x)) ^ 2 + ‖v.2‖ ^ 2 < 0
      rw [v2]
      have : -((s : ℝ) * Real.cos (BiSusp.ht x)) ^ 2 + ((s : ℝ) * Real.sin (BiSusp.ht x)) ^ 2 = (s : ℝ) ^ 2 * (-Real.cos (BiSusp.ht x) ^ 2 + Real.sin (BiSusp.ht x) ^ 2) := by ring
      rw [this]; exact mul_neg_of_pos_of_neg (pow_pos hs 2) k1
    have h3 := (rd_lt_abs_tm_iff v).2 hq
    have h4 := sign_apex hω' (Or.inl h1 : x ∈ Δ.liftedSusp.causPart b)
    cases b
    · simp only [leafSign, cond_false] at h4 ⊢
      have h5 : tm v < 0 := (tm_neg_iff v).2 (by show (s : ℝ) * Real.cos (BiSusp.ht x) < 0; exact mul_neg_of_pos_of_neg hs (by linarith))
      rw [abs_of_neg h5] at h3; linarith
    · simp only [leafSign, cond_true] at h4 ⊢
      have h5 : 0 < tm v := (tm_pos_iff v).2 (by show 0 < (s : ℝ) * Real.cos (BiSusp.ht x); exact mul_pos hs (by linarith))
      rw [abs_of_pos h5] at h3; linarith

end Reading

end GX.SurgeryAnyCollision
