import GX.BBS.ScatterGlue
import GX.BBS.ScatterPairAngle

/-!
# The collisions made of two given discs form a circle, whose length is the total angle

Research target `T-gx-scatter-twist` (`roadmap/roadmap.toml`), for Chapter 8 of `lectures/particles`. Source:
`lectures/particles/audit/dossier-5-scattering.md`, S5 and § 10, F5. No ledger label is claimed. 0 `sorry`.

> The scattering spheres with past disc `D₋` and future disc `D₊` are the gluings by a projective isomorphism `h : C₋ → C₊`, and two of them are
> isomorphic if and only if the `h` differ by an isometry of `D₋` and one of `D₊`. The set of the `h` is a circle of length `Θ`: it is a torsor under
> `ℝ/Θℤ`. (dossier 5, S5)

## Main declarations (namespace `GX.ScatterGlue`)

* `IsCollision A₁ A₂ H₁ H₂ h ε B T F₁ F₂`: a collision made of the discs `H₁`, `H₂` and of the gluing `h`, for the family `ε` of light rays; the conclusion
  of `exists_collision`. `IsDiscMap`: an isomorphism near a closed disc which carries it onto a closed disc; for one disc, an isometry.
* `iso_iff`, **the first half**: two collisions with the same discs are isomorphic if and only if `h' ∘ u₁ = u₂ ∘ h` on the past circle, for an isometry
  `u₁` of the past disc and an isometry `u₂` of the future one. `iso_iff_of_discs`: the same with the restrictions `u₁`, `u₂` given. `iso_of_eq`: the collision is
  determined by `h`. `exists_extend`: two regular spheres with isometric discs and the same gluing are isomorphic.
* `IsAngle A Z b Θ P`: the angle on a circle of light, `P : ℝ/Θℤ ≃ Z`; `exists_isAngle`: it exists, `Θ` being the real angle.
* `exists_gluings`, **the second half**: for elliptic circles of angle `Θ` the projective isomorphisms are the translations of the angle, in bijection with
  `ℝ/Θℤ`. `existsUnique_twist`: two of them differ by exactly one rotation.
* `IsRigid A H`: an isometry which fixes the particles is the identity. `named_iso_iff`: if the two discs are rigid, an isomorphism which respects the
  particles exists if and only if `h = h'`.
* `exists_circle`, **the circle**: every `s ∈ ℝ/Θℤ` is the gluing of a collision, every collision has one gluing, and for rigid discs and named particles two of
  them are isomorphic if and only if `s = s'`.
* `IsCollision.leaf_eq`, `IsCollision.isProj`, `IsCollision.hasHolonomy`: the collision determines `h`; `h` is projective; the circles keep their holonomy.
* `otherFamily`, `IsCollision.other_family`, `turn_eq_iff`: the other family of rays gives `h` preceded by the turn of `−2π`, the same map only if `2π` is a multiple
  of `Θ`.
* Instances: `GX.ScatterGlue.exists_pair_disc`, in `ScatterTwistRigid.lean`, gives a past disc of two particles; with its mirror image (`IsLightDisc.neg`, `IsRigid.neg`) for the
  future disc, all the hypotheses of `exists_circle` hold at once.

## The proof

*Isomorphisms.* The annulus is the strip modulo the holonomy, so the isometry of the past discs extends to it (`GX.AnnulusIso.exists_iso`), and it follows the rays; this gives
the map of the future circle, equal to the isometry of the future discs by hypothesis. Three isomorphisms which agree on the circles agree near them, since an element of
`SO₀(1,2)` is determined on an arc of `∂ℍ²` (`germ_of_circle`).
*The circle.* A projective map lifts to an element of `G̃` which commutes with `R̃(Θ)`. If `Θ` is not a multiple of `2π` it is a `R̃(s)` (`eq_rot_of_commute`).

## Hypothesis checklist

| dossier | here |
|---|---|
| « the same discs » | ✓ `IsLightDisc`, a region with a collar |
| « isomorphic » | ✓ a homeomorphism which is an isomorphism of HS-structures: it is read in `SO₀(1,2)`, so it keeps the orientation, and the past and the future. A reflection is not one, SCOPE (e) |
| « isometry of `D₋` » | ✓ `IsDiscMap`, defined near the closed disc; an isomorphism of collisions gives one, `exists_discMap_of_iso` |
| « a circle of length `Θ`, a torsor under `ℝ/Θℤ` » | ⚠ elliptic holonomies only. For a power of `δ` the centraliser is all of `G̃`, and the gluings are not a circle |
| « a disc with two particles has no isometry » | a hypothesis, `IsRigid`; proved for the discs of `GX.HSTri.HSTriangle`, `isRigid_triangle` |

## SCOPE (disclosed)

* **(a)** That every disc with at least two particles is rigid is by hand in the dossier (point 4), and not proved here.
* **(b)** Rigid means: the identity is the only isometry which fixes every particle. Without names an isometry may exchange two particles of the same angle. `IsRigid` is used for the names
  only, in `named_iso_iff` and in clause (2) of `exists_circle`. It is needed there: a disc with one particle has all its rotations, and by `iso_iff` all its collisions
  with a given disc are isomorphic.
* **(c)** `ℝ/Θℤ` is compared with the set of the gluings as a set; no topology is put on the set of the collisions.
* **(d)** `otherFamily` was written by the auditor of `T-gx-scatter-glue` (`campaign/T-gx-scatter-glue/AUDIT-1.json`), and read again here.
* **(e)** By hand: a disc of two particles is its own reflection, so the reflection of the collision of gluing `s` is a collision of the same two discs. For the family `1`, and the
  angles counted from a particle of each disc, its gluing is `2π − s`. It is another collision here, if `2s ≠ 2π` modulo `Θ`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on `GX.BBS.ScatterGlue` and `GX.BBS.ScatterPairAngle`.
-/

noncomputable section

open Set Filter Topology

namespace GX.ScatterGlue

open GX.EndsProjective (HasHolonomy IsProjectiveEnds IsEndMap)
open GX.AnnulusIso (IsRegularSphere IsAnnulusIso)
open GX.LeafEndsRegular (FutureEnd PastEnd ConvergesTo)
open GX.HypExpDisc (bdPt lorentz_eq_of_arc)

/-! ## 1. Isomorphisms and light rays, isomorphisms and circles -/

section Transport

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {B : SingularHSStructure S} {B' : SingularHSStructure S'}
  {φ : OpenPartialHomeomorph S S'} {ε : ℝ}

/-- An isomorphism defined on the de Sitter part carries the oriented leaves. -/
theorem isoFutLeafRel_map (hε : ε ^ 2 = 1) (hφ : B.IsIso B' φ) (hd : B.regDeSitter ⊆ φ.source) {x y : S} (h : B.IsoFutLeafRel ε x y) :
    B'.IsoFutLeafRel ε (φ x) (φ y) := by
  have one : ∀ {x y}, B.IsoFutArc ε x y → B'.IsoFutLeafRel ε (φ x) (φ y) := by
    rintro x y ⟨e, he, hed, c, a, b, hab, hcc, rfl, rfl, hl, hle⟩
    exact hφ.isoFutLeafRel_of_arc hε he hab hcc hed
      (fun t ht => ⟨hd ⟨e, he, (hl t ht).1, isoLeaf_subset_deSitter hε hed (hl t ht).2⟩, hl t ht⟩) hle
  induction h with
  | single h => exact one h
  | tail _ h ih => exact SingularHSStructure.isoFutLeafRel_trans ih (one h)

/-- Both ends of a leaf are de Sitter points. -/
theorem mem_regDeSitter_of_rel (hε : ε ^ 2 = 1) {x y : S} (h : B.IsoFutLeafRel ε x y) : x ∈ B.regDeSitter ∧ y ∈ B.regDeSitter := by
  have one : ∀ {x y}, B.IsoFutArc ε x y → x ∈ B.regDeSitter ∧ y ∈ B.regDeSitter := by
    rintro x y ⟨e, he, hed, c, a, b, hab, -, rfl, rfl, hl, -⟩
    exact ⟨⟨e, he, (hl a ⟨le_rfl, hab⟩).1, hed⟩, ⟨e, he, (hl b ⟨hab, le_rfl⟩).1, isoLeaf_subset_deSitter hε hed (hl b ⟨hab, le_rfl⟩).2⟩⟩
  induction h with
  | single h => exact one h
  | tail _ h ih => exact ⟨ih.1, (one h).2⟩

theorem rel_iff (hε : ε ^ 2 = 1) (hφ : B.IsIso B' φ) (hd : B.regDeSitter ⊆ φ.source) (hd' : B'.regDeSitter ⊆ φ.target) {x y : S} (hx : x ∈ φ.source)
    (hy : y ∈ φ.source) : B'.IsoFutLeafRel ε (φ x) (φ y) ↔ B.IsoFutLeafRel ε x y := by
  refine ⟨fun h => ?_, isoFutLeafRel_map hε hφ hd⟩
  have := isoFutLeafRel_map hε hφ.symm hd' h
  rwa [φ.left_inv hx, φ.left_inv hy] at this

/-- The transport of a half-leaf, for the order `R` or the opposite one. -/
theorem convergesTo_map {R : S → S → Prop} {R' : S' → S' → Prop} {p z : S} (hp : p ∈ φ.source) (hz : z ∈ φ.source)
    (h1 : ∀ x ∈ φ.source, ∀ y ∈ φ.source, R' (φ x) (φ y) ↔ R x y) (h2 : ∀ y, R p y → y ∈ φ.source) (h3 : ∀ y, R' (φ p) y → y ∈ φ.target)
    (h : ConvergesTo R p z) : ConvergesTo R' (φ p) (φ z) := by
  obtain ⟨c, hc, h0, hord, him, hlim⟩ := h
  have hs : ∀ s, 0 ≤ s → c s ∈ φ.source := fun s hs => h2 _ (him ▸ mem_image_of_mem c hs : c s ∈ {w | R p w})
  refine ⟨φ ∘ c, φ.continuousOn.comp hc fun s hs' => hs s hs', congrArg φ h0, fun s hs1 s' hs2 => ?_, ?_, (φ.continuousAt hz).tendsto.comp hlim⟩
  · exact (h1 _ (hs s hs1) _ (hs s' hs2)).trans (hord s hs1 s' hs2)
  · ext w
    constructor
    · rintro ⟨s, hs1, rfl⟩
      exact (h1 _ hp _ (hs s hs1)).2 (him ▸ mem_image_of_mem c hs1 : c s ∈ {w | R p w})
    · intro hw
      have hwt := h3 w hw
      have h5 : R p (φ.symm w) := (h1 _ hp _ (φ.map_target hwt)).1 (by rw [φ.right_inv hwt]; exact hw)
      obtain ⟨s, hs1, hs2⟩ := (him ▸ h5 : φ.symm w ∈ c '' Ici 0)
      exact ⟨s, hs1, by show φ (c s) = w; rw [hs2, φ.right_inv hwt]⟩

/-- **An isomorphism carries the ends of the light rays.** -/
theorem ends_map (hε : ε ^ 2 = 1) (hφ : B.IsIso B' φ) (hd : B.regDeSitter ⊆ φ.source) (hd' : B'.regDeSitter ⊆ φ.target) {p z : S} (hp : p ∈ φ.source)
    (hz : z ∈ φ.source) : (FutureEnd B ε p z → FutureEnd B' ε (φ p) (φ z)) ∧ (PastEnd B ε p z → PastEnd B' ε (φ p) (φ z)) :=
  ⟨convergesTo_map hp hz (fun _ hx _ hy => rel_iff hε hφ hd hd' hx hy) (fun _ h => hd (mem_regDeSitter_of_rel hε h).2)
      fun _ h => hd' (mem_regDeSitter_of_rel hε h).2,
    convergesTo_map hp hz (fun _ hx _ hy => rel_iff hε hφ hd hd' hy hx) (fun _ h => hd (mem_regDeSitter_of_rel hε h).1)
      fun _ h => hd' (mem_regDeSitter_of_rel hε h).1⟩

/-- **Two isomorphisms which agree on a circle of light agree near it.** -/
theorem germ_of_circle {Z : Set S} {b : Bool} {E : ℝ → Z} {D : ℝ → ℝ} (hc : Cov B Z b E D) (hns : ∀ z ∈ Z, z ∉ B.sing) {ψ ψ' : OpenPartialHomeomorph S S'}
    (h : B.IsIso B' ψ) (h' : B.IsIso B' ψ') {q : S} (hq : q ∈ Z) (h1 : Z ⊆ ψ.source) (h1' : Z ⊆ ψ'.source) (he : ∀ z ∈ Z, ψ z = ψ' z) : ψ =ᶠ[𝓝 q] ψ' := by
  have hqs := hns q hq
  obtain ⟨e, he0, hqe⟩ := B.exists_chart hqs
  obtain ⟨e', he0', hqe'⟩ := B'.exists_chart (x := ψ q) fun hs => hqs ((h.1 q (h1 hq)).1 hs)
  obtain ⟨g, hg⟩ := h.2 q (h1 hq) hqs e he0 hqe e' he0' hqe'
  obtain ⟨g', hg'⟩ := h'.2 q (h1' hq) hqs e he0 hqe e' he0' (he q hq ▸ hqe')
  obtain ⟨a, ha⟩ := hc.cover.surjective ⟨q, hq⟩
  have ha' : (E a : S) = q := congrArg Subtype.val ha
  obtain ⟨G, hG⟩ := hc.reads e he0 a (by rw [ha']; exact hqe)
  have hE : Continuous fun a' => (E a' : S) := continuous_subtype_val.comp hc.cover.isCoveringMap.continuous
  have hEa : Tendsto (fun a' => (E a' : S)) (𝓝 a) (𝓝 q) := ha' ▸ hE.tendsto a
  have hgg : g * G = g' * G := lorentz_eq_of_arc (b := b) (a := a) hc.isOpenMap (by
    filter_upwards [hG, hEa.eventually hg, hEa.eventually hg'] with a' l1 l2 l3
    rw [mul_smul, mul_smul, ← l1, ← l2, ← l3, he _ (E a').2])
  obtain rfl : g = g' := mul_right_cancel hgg
  filter_upwards [hg, hg', (ψ.continuousAt (h1 hq)).preimage_mem_nhds (e'.open_source.mem_nhds hqe'),
    (ψ'.continuousAt (h1' hq)).preimage_mem_nhds (e'.open_source.mem_nhds (he q hq ▸ hqe'))] with y l1 l2 l3 l4
  exact e'.injOn l3 l4 (l1.trans l2.symm)

end Transport

/-! ## 2. Two spheres with isometric discs -/

section Extend

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {B : SingularHSStructure S} {B' : SingularHSStructure S'}
  {T Hm Hp Cm Cp : Set S} {T' Hm' Hp' Cm' Cp' : Set S'} {P₁ P₂ : OpenPartialHomeomorph S S'} {ε : ℝ}

/-- Near a closed disc: an isomorphism which carries a light disc onto a light disc. -/
structure IsDiscMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (A : SingularHSStructure X) (A' : SingularHSStructure Y) (H : Set X) (H' : Set Y)
    (P : OpenPartialHomeomorph X Y) : Prop where
  iso : A.IsIso A' P
  source : closure H ⊆ P.source
  image : P '' H = H'

namespace IsDiscMap

variable {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W] {A : SingularHSStructure X} {A' : SingularHSStructure Y}
  {A'' : SingularHSStructure W} {H Z : Set X} {H' Z' : Set Y} {H'' : Set W} {P : OpenPartialHomeomorph X Y} {Q : OpenPartialHomeomorph Y W} {b : Bool}

theorem image_closure (h : IsDiscMap A A' H H' P) (l : IsLightDisc A H Z b) (l' : IsLightDisc A' H' Z' b) : P '' closure H = closure H' := by
  haveI := l'.surface.1.t2Space
  have hc : IsCompact (P '' closure H) := l.compact.image_of_continuousOn (P.continuousOn.mono h.source)
  refine subset_antisymm ?_ (closure_minimal ?_ hc.isClosed)
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : P x ∈ closure (P '' H) := by
      have := (P.continuousAt (h.source hx)).continuousWithinAt (s := H)
      exact this.mem_closure_image hx
    rwa [h.image] at h1
  · rw [← h.image]; exact image_mono subset_closure

theorem image_circle (h : IsDiscMap A A' H H' P) (l : IsLightDisc A H Z b) (l' : IsLightDisc A' H' Z' b) : P '' Z = Z' := by
  have hcl := h.image_closure l l'
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 : P x ∈ closure H' := hcl ▸ mem_image_of_mem P (l.mem_closure.2 (Or.inr hx))
    refine (l'.mem_closure.1 h1).resolve_left fun h2 => ?_
    rw [← h.image] at h2
    obtain ⟨x', hx', he⟩ := h2
    rw [P.injOn (h.source (subset_closure hx')) (h.source (l.mem_closure.2 (Or.inr hx))) he] at hx'
    exact l.disjoint hx' hx
  · intro hy
    have h1 : y ∈ closure H' := l'.mem_closure.2 (Or.inr hy)
    rw [← hcl] at h1
    obtain ⟨x, hx, rfl⟩ := h1
    refine ⟨x, (l.mem_closure.1 hx).resolve_left fun h2 => l'.disjoint (h.image ▸ mem_image_of_mem P h2) hy, rfl⟩

theorem closure_target (h : IsDiscMap A A' H H' P) (l : IsLightDisc A H Z b) (l' : IsLightDisc A' H' Z' b) : closure H' ⊆ P.target := by
  rw [← h.image_closure l l']
  rintro _ ⟨x, hx, rfl⟩
  exact P.map_source (h.source hx)

theorem symm (h : IsDiscMap A A' H H' P) (l : IsLightDisc A H Z b) (l' : IsLightDisc A' H' Z' b) : IsDiscMap A' A H' H P.symm := by
  refine ⟨h.iso.symm, h.closure_target l l', ?_⟩
  rw [← h.image]
  ext x
  constructor
  · rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
    rw [P.left_inv (h.source (subset_closure hx'))]; exact hx'
  · intro hx
    exact ⟨P x, ⟨x, hx, rfl⟩, P.left_inv (h.source (subset_closure hx))⟩

theorem trans (h : IsDiscMap A A' H H' P) (h' : IsDiscMap A' A'' H' H'' Q) (l : IsLightDisc A H Z b) (l' : IsLightDisc A' H' Z' b) :
    IsDiscMap A A'' H H'' (P.trans Q) := by
  refine ⟨h.iso.trans h'.iso, fun x hx => ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨h.source hx, h'.source (h.image_closure l l' ▸ mem_image_of_mem P hx)⟩
  · rw [← h'.image, ← h.image, image_image]; rfl

/-- The map of the circles. -/
def circ (h : IsDiscMap A A' H H' P) (l : IsLightDisc A H Z b) (l' : IsLightDisc A' H' Z' b) : Z ≃ₜ Z' where
  toFun z := ⟨P z, h.image_circle l l' ▸ mem_image_of_mem P z.2⟩
  invFun z := ⟨P.symm z, (h.symm l l').image_circle l' l ▸ mem_image_of_mem P.symm z.2⟩
  left_inv z := Subtype.ext (P.left_inv (h.source (l.mem_closure.2 (Or.inr z.2))))
  right_inv z := Subtype.ext (P.right_inv (h.closure_target l l' (l'.mem_closure.2 (Or.inr z.2))))
  continuous_toFun := (P.continuousOn.comp_continuous continuous_subtype_val fun z => h.source (l.mem_closure.2 (Or.inr z.2))).subtype_mk _
  continuous_invFun := (P.continuousOn_symm.comp_continuous continuous_subtype_val fun z => h.closure_target l l' (l'.mem_closure.2 (Or.inr z.2))).subtype_mk _

theorem coe_circ (h : IsDiscMap A A' H H' P) (l : IsLightDisc A H Z b) (l' : IsLightDisc A' H' Z' b) (z : Z) : (h.circ l l' z : Y) = P z := rfl

/-- It is projective. -/
theorem isProj_circ (h : IsDiscMap A A' H H' P) (l : IsLightDisc A H Z b) (l' : IsLightDisc A' H' Z' b) : IsProj A A' b b (h.circ l l') :=
  fun z e he hz e' he' hz' => by
  obtain ⟨g, hg⟩ := h.iso.2 z (h.source (l.mem_closure.2 (Or.inr z.2))) (l.regular z z.2) e he hz e' he' hz'
  exact ⟨g, (continuous_subtype_val.continuousAt.eventually hg).mono fun y hy => by rw [sg_self]; exact hy⟩

end IsDiscMap

/-- **Two regular spheres, and isomorphisms `P₁`, `P₂` of their past and of their future discs which respect the maps of the `ε`-rays.** Then there is one
isomorphism of the spheres, equal to `P₁` and to `P₂` on the closed discs. -/
theorem exists_extend (hS : IsRegularSphere B) (hP : Thierry.RegularPicture B T Hm Hp Cm Cp) (hS' : IsRegularSphere B') (hP' : Thierry.RegularPicture B' T' Hm' Hp' Cm' Cp')
    (h₁ : IsDiscMap B B' Hm Hm' P₁) (h₂ : IsDiscMap B B' Hp Hp' P₂) (hε : ε ^ 2 = 1)
    (hc : ∀ p ∈ T, ∀ p' ∈ T', ∀ z ∈ Cm, ∀ w ∈ Cp, PastEnd B ε p z → FutureEnd B ε p w → PastEnd B' ε p' (P₁ z) → FutureEnd B' ε p' (P₂ w)) :
    ∃ Φ : S ≃ₜ S', B.IsIso B' Φ.toOpenPartialHomeomorph ∧ (∀ x ∈ closure Hm, Φ x = P₁ x) ∧ ∀ x ∈ closure Hp, Φ x = P₂ x := by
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
  -- an isomorphism `Θ` near the closed annulus, equal to `P₁` on the past circle
  obtain ⟨E, D, hE⟩ := d₁.exists_cov
  set k := h₁.circ d₁ d₁'
  have hE' : Cov B' Cm' false (k ∘ E) D := (h₁.isProj_circ d₁ d₁').cov hE d₁.regular
  have s1 := (DeSitterSide.isSidePair_iff_isDev y1 d₁.regular).2 ((cov_iff_isDev d₁).1 hE)
  have s1' := (DeSitterSide.isSidePair_iff_isDev y1' d₁'.regular).2 ((cov_iff_isDev d₁').1 hE')
  have hT0 : T ∩ B.sing = ∅ := subset_empty_iff.1 fun x hx => hTs ▸ (⟨subset_closure hx.1, hx.2⟩ : x ∈ closure T ∩ B.sing)
  obtain ⟨f, hf, -⟩ := ((AnnulusNormalForm.hasNormalForm_of_hyps y1 hT0 (AnnulusNormalForm.nonisolated_of_closure hTs)).2 E D s1).2.1
  obtain ⟨E₁, E₁', φ, t1, t1', hφ, hl⟩ := AnnulusIso.exists_iso (g := 1) y1 y2 y1' y2' s1 s1' hf hf (by simp)
  have hTo : IsOpen T := hP.annulus.1
  have hTo' : IsOpen T' := hP'.annulus.1
  have hTne : T.Nonempty := by obtain ⟨e⟩ := hP.annulus.2; exact ⟨_, (e.symm (1, 0)).2⟩
  obtain ⟨Θ, a1, a2, a3, a4, a5, a6, a7, a8⟩ := AnnulusCollar.exists_annulus_extension hφ hTo hTne hTs hTs'
  have hCmT : Cm ⊆ closure T := fun z hz => hTc ▸ Or.inl (Or.inr hz)
  have hCpT : Cp ⊆ closure T := fun z hz => hTc ▸ Or.inr hz
  have hTcl : T ⊆ closure T := subset_closure
  have e₁ : ∀ z ∈ Cm, P₁ z = Θ z := fun z hz => by
    obtain ⟨a, ha⟩ := hE.cover.surjective ⟨z, hz⟩
    have ha' : (E a : S) = z := congrArg Subtype.val ha
    have h5 := hl.photon a a rfl ⟨z, hCmT hz⟩ ha'.symm
    rw [a3 ⟨z, hCmT hz⟩, h5]
    show P₁ z = P₁ (E a)
    rw [ha']
  have hdT : B.regDeSitter ⊆ Θ.source := fun y hy => a1 (hTcl (o3 ▸ Or.inl hy))
  have hdT' : B'.regDeSitter ⊆ Θ.target := fun y hy => a2 (subset_closure (o3' ▸ Or.inl hy))
  have hΘT : ∀ p ∈ T, Θ p ∈ T' := fun p hp => by
    rw [a3 ⟨p, hTcl hp⟩]; exact (hφ.region ⟨p, hTcl hp⟩).2 hp
  obtain ⟨h₀, hh₀, -⟩ := EndsProjective.existsUnique_projectiveEnds y1 y2 hε
  have e₂ : ∀ w ∈ Cp, P₂ w = Θ w := fun w hw => by
    obtain ⟨p, hp, hpz⟩ := hh₀.leaf (h₀.symm ⟨w, hw⟩)
    have hpw : FutureEnd B ε p w := by
      have := (hh₀.ends p hp _).1 hpz
      rwa [h₀.apply_symm_apply] at this
    have hzC : ((h₀.symm ⟨w, hw⟩ : Cm) : S) ∈ Cm := (h₀.symm ⟨w, hw⟩).2
    have l1 := (ends_map hε a4 hdT hdT' (a1 (hTcl hp)) (a1 (hCmT hzC))).2 hpz
    have l2 := (ends_map hε a4 hdT hdT' (a1 (hTcl hp)) (a1 (hCpT hw))).1 hpw
    rw [← e₁ _ hzC] at l1
    exact DeSitterSide.futureEnd_unique (hc p hp _ (hΘT p hp) _ hzC w hw hpz hpw l1) l2
  -- the two closed discs, and the annulus
  have hmp : ∀ x, x ∈ closure Hm → x ∉ closure Hp := fun x hx hx' => by
    have hd := Set.disjoint_left.1 (B.disjoint_hypPart)
    rw [o1, o2] at hd
    rcases d₁.mem_closure.1 hx with l1 | l1 <;> rcases d₂.mem_closure.1 hx' with l2 | l2
    · exact hd l2 l1
    · exact d₂.subset_photon l2 (Or.inl (Or.inr (o1 ▸ l1)))
    · exact d₁.subset_photon l1 (Or.inl (Or.inl (o2 ▸ l2)))
    · exact Set.disjoint_left.1 hP.disjoint l1 l2
  have hmp' : ∀ x, x ∈ closure Hm' → x ∉ closure Hp' := fun x hx hx' => by
    have hd := Set.disjoint_left.1 (B'.disjoint_hypPart)
    rw [o1', o2'] at hd
    rcases d₁'.mem_closure.1 hx with l1 | l1 <;> rcases d₂'.mem_closure.1 hx' with l2 | l2
    · exact hd l2 l1
    · exact d₂'.subset_photon l2 (Or.inl (Or.inr (o1' ▸ l1)))
    · exact d₁'.subset_photon l1 (Or.inl (Or.inl (o2' ▸ l2)))
    · exact Set.disjoint_left.1 hP'.disjoint l1 l2
  have hT3 : ∀ x ∈ T, x ∉ closure Hm ∧ x ∉ closure Hp := fun x hx => by
    have hxd : x ∈ B.dsPart := o3 ▸ hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases d₁.mem_closure.1 h with l | l
      · exact Set.disjoint_left.1 (B.disjoint_hypPart_dsPart false) (o1 ▸ l) hxd
      · exact d₁.subset_photon l (Or.inr hxd)
    · rcases d₂.mem_closure.1 h with l | l
      · exact Set.disjoint_left.1 (B.disjoint_hypPart_dsPart true) (o2 ▸ l) hxd
      · exact d₂.subset_photon l (Or.inr hxd)
  have hT3' : ∀ x ∈ T', x ∉ closure Hm' ∧ x ∉ closure Hp' := fun x hx => by
    have hxd : x ∈ B'.dsPart := o3' ▸ hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases d₁'.mem_closure.1 h with l | l
      · exact Set.disjoint_left.1 (B'.disjoint_hypPart_dsPart false) (o1' ▸ l) hxd
      · exact d₁'.subset_photon l (Or.inr hxd)
    · rcases d₂'.mem_closure.1 h with l | l
      · exact Set.disjoint_left.1 (B'.disjoint_hypPart_dsPart true) (o2' ▸ l) hxd
      · exact d₂'.subset_photon l (Or.inr hxd)
  have hcov : ∀ x, x ∈ closure Hm ∨ x ∈ closure Hp ∨ x ∈ T := fun x => by
    rcases IsReplaced.mem_cases hP x with h | h | h | h | h
    exacts [Or.inr (Or.inr h), Or.inl (subset_closure h), Or.inr (Or.inl (subset_closure h)), Or.inl (d₁.mem_closure.2 (Or.inr h)),
      Or.inr (Or.inl (d₂.mem_closure.2 (Or.inr h)))]
  have hcov' : ∀ x, x ∈ closure Hm' ∨ x ∈ closure Hp' ∨ x ∈ T' := fun x => by
    rcases IsReplaced.mem_cases hP' x with h | h | h | h | h
    exacts [Or.inr (Or.inr h), Or.inl (subset_closure h), Or.inr (Or.inl (subset_closure h)), Or.inl (d₁'.mem_closure.2 (Or.inr h)),
      Or.inr (Or.inl (d₂'.mem_closure.2 (Or.inr h)))]
  have c1 := h₁.image_closure d₁ d₁'
  have c2 := h₂.image_closure d₂ d₂'
  let Φ : S → S' := fun x => if x ∈ closure Hm then P₁ x else if x ∈ closure Hp then P₂ x else Θ x
  have v1 : ∀ x ∈ closure Hm, Φ x = P₁ x := fun x hx => if_pos hx
  have v2 : ∀ x ∈ closure Hp, Φ x = P₂ x := fun x hx => by
    show ite _ _ _ = _
    rw [if_neg fun h => hmp x h hx, if_pos hx]
  have v3 : ∀ x ∈ closure T, Φ x = Θ x := fun x hx => by
    rcases (hTc ▸ hx : x ∈ T ∪ Cm ∪ Cp) with (h | h) | h
    · show ite _ _ _ = _
      rw [if_neg (hT3 x h).1, if_neg (hT3 x h).2]
    · rw [v1 x (d₁.mem_closure.2 (Or.inr h)), e₁ x h]
    · rw [v2 x (d₂.mem_closure.2 (Or.inr h)), e₂ x h]
  -- near every point it is an isomorphism
  have hloc : ∀ x, ∃ ψ : OpenPartialHomeomorph S S', x ∈ ψ.source ∧ B.IsIso B' ψ ∧ Φ =ᶠ[𝓝 x] ψ := fun x => by
    obtain ⟨Em, Dm, hEm⟩ := d₂.exists_cov
    rcases IsReplaced.mem_cases hP x with h | h | h | h | h
    · exact ⟨Θ, a1 (hTcl h), a4, mem_of_superset (hTo.mem_nhds h) fun y hy => v3 y (hTcl hy)⟩
    · exact ⟨P₁, h₁.source (subset_closure h), h₁.iso, mem_of_superset (hP.disc_past.1.mem_nhds h) fun y hy => v1 y (subset_closure hy)⟩
    · exact ⟨P₂, h₂.source (subset_closure h), h₂.iso, mem_of_superset (hP.disc_future.1.mem_nhds h) fun y hy => v2 y (subset_closure hy)⟩
    · have hx := d₁.mem_closure.2 (Or.inr h)
      refine ⟨P₁, h₁.source hx, h₁.iso, ?_⟩
      have hg := germ_of_circle hE d₁.regular h₁.iso a4 h (fun z hz => h₁.source (d₁.mem_closure.2 (Or.inr hz))) (fun z hz => a1 (hCmT hz)) e₁
      filter_upwards [hg, isClosed_closure.isOpen_compl.mem_nhds (hmp x hx)] with y l1 l2
      by_cases hy : y ∈ closure Hm
      · exact v1 y hy
      · rw [v3 y (((hcov y).resolve_left hy).resolve_left l2 |> hTcl)]; exact l1.symm
    · have hx := d₂.mem_closure.2 (Or.inr h)
      refine ⟨P₂, h₂.source hx, h₂.iso, ?_⟩
      have hg := germ_of_circle hEm d₂.regular h₂.iso a4 h (fun z hz => h₂.source (d₂.mem_closure.2 (Or.inr hz))) (fun z hz => a1 (hCpT hz)) e₂
      filter_upwards [hg, isClosed_closure.isOpen_compl.mem_nhds (fun h' => hmp x h' hx)] with y l1 l2
      by_cases hy : y ∈ closure Hp
      · exact v2 y hy
      · rw [v3 y (((hcov y).resolve_left l2).resolve_left hy |> hTcl)]; exact l1.symm
  have hcont : Continuous Φ := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨ψ, h5, -, h6⟩ := hloc x
    exact (ψ.continuousAt h5).congr h6.symm
  have m1 : ∀ x ∈ closure Hm, Φ x ∈ closure Hm' := fun x hx => by rw [v1 x hx, ← c1]; exact mem_image_of_mem P₁ hx
  have m2 : ∀ x ∈ closure Hp, Φ x ∈ closure Hp' := fun x hx => by rw [v2 x hx, ← c2]; exact mem_image_of_mem P₂ hx
  have m3 : ∀ x ∈ T, Φ x ∈ T' := fun x hx => by rw [v3 x (hTcl hx)]; exact hΘT x hx
  have hinj : Function.Injective Φ := fun x y hxy => by
    rcases hcov x with h | h | h <;> rcases hcov y with h' | h' | h'
    · rw [v1 x h, v1 y h'] at hxy; exact P₁.injOn (h₁.source h) (h₁.source h') hxy
    · exact absurd (hxy ▸ m2 y h') (hmp' _ (m1 x h))
    · exact absurd (m1 x h) (hxy ▸ (hT3' _ (m3 y h')).1)
    · exact absurd (m2 x h) (hmp' _ (hxy ▸ m1 y h'))
    · rw [v2 x h, v2 y h'] at hxy; exact P₂.injOn (h₂.source h) (h₂.source h') hxy
    · exact absurd (m2 x h) (hxy ▸ (hT3' _ (m3 y h')).2)
    · exact absurd (hxy ▸ m1 y h') (hT3' _ (m3 x h)).1
    · exact absurd (hxy ▸ m2 y h') (hT3' _ (m3 x h)).2
    · rw [v3 x (hTcl h), v3 y (hTcl h')] at hxy; exact Θ.injOn (a1 (hTcl h)) (a1 (hTcl h')) hxy
  have hsurj : Function.Surjective Φ := fun y => by
    rcases hcov' y with h | h | h
    · obtain ⟨x, hx, rfl⟩ := (c1 ▸ h : y ∈ P₁ '' closure Hm)
      exact ⟨x, v1 x hx⟩
    · obtain ⟨x, hx, rfl⟩ := (c2 ▸ h : y ∈ P₂ '' closure Hp)
      exact ⟨x, v2 x hx⟩
    · have hx := (φ.symm ⟨y, subset_closure h⟩).2
      refine ⟨_, (v3 _ hx).trans ?_⟩
      rw [a3 ⟨_, hx⟩, Subtype.coe_eta, φ.apply_symm_apply]
  let Ψ : S ≃ₜ S' := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hinj, hsurj⟩) hcont
  have hΨ : ∀ x, Ψ x = Φ x := fun _ => rfl
  refine ⟨Ψ, ⟨fun x _ => ?_, fun x _ hxs e he hxe e' he' hxe' => ?_⟩, v1, v2⟩
  · obtain ⟨ψ, h5, h6, h7⟩ := hloc x
    show Φ x ∈ _ ↔ _
    rw [h7.self_of_nhds]; exact h6.1 x h5
  · obtain ⟨ψ, h5, h6, h7⟩ := hloc x
    have hxe2 : Φ x ∈ e'.source := hxe'
    rw [h7.self_of_nhds] at hxe2
    obtain ⟨g, hg⟩ := h6.2 x h5 hxs e he hxe e' he' hxe2
    refine ⟨g, ?_⟩
    filter_upwards [hg, h7] with y l1 l2
    show e' (Φ y) = _
    rw [l2]; exact l1

end Extend

/-! ## 3. Two collisions made of the same discs -/

section Collision

variable {X Y S S' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace S'] {A₁ : SingularHSStructure X}
  {A₂ : SingularHSStructure Y} {H₁ Z₁ : Set X} {H₂ Z₂ : Set Y} {h h' : Z₁ ≃ₜ Z₂} {ε : ℝ}

/-- **A collision made of the discs `H₁`, `H₂` and of the gluing `h`**, for the family `ε` of light rays: what `GX.ScatterGlue.exists_collision` gives. -/
structure IsCollision (A₁ : SingularHSStructure X) (A₂ : SingularHSStructure Y) (H₁ : Set X) (H₂ : Set Y) (h : Z₁ ≃ₜ Z₂) (ε : ℝ) (B : SingularHSStructure S)
    (T : Set S) (F₁ : OpenPartialHomeomorph X S) (F₂ : OpenPartialHomeomorph Y S) : Prop where
  regular : IsRegularSphere B
  source₁ : closure H₁ ⊆ F₁.source
  source₂ : closure H₂ ⊆ F₂.source
  iso₁ : A₁.IsIso B F₁
  iso₂ : A₂.IsIso B F₂
  picture : Thierry.RegularPicture B T (F₁ '' H₁) (F₂ '' H₂) (F₁ '' Z₁) (F₂ '' Z₂)
  ends : ∀ p ∈ T, ∀ z : Z₁, PastEnd B ε p (F₁ z) ↔ FutureEnd B ε p (F₂ (h z))

/-- There is one for every projective `h`. -/
theorem exists_isCollision (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (hh : IsProj A₁ A₂ false true h)
    {f : GTilde} (hf : HasHolonomy A₁ Z₁ f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hε : ε ^ 2 = 1) :
    ∃ (S : Type) (_ : TopologicalSpace S) (B : SingularHSStructure S) (T : Set S) (F₁ : OpenPartialHomeomorph X S) (F₂ : OpenPartialHomeomorph Y S),
      IsCollision A₁ A₂ H₁ H₂ h ε B T F₁ F₂ := by
  obtain ⟨S, _, B, T, F₁, F₂, r1, r2, r3, r4, r5, r6, r7⟩ := exists_collision h₁ h₂ hh hf he hε
  exact ⟨S, inferInstance, B, T, F₁, F₂, r1, r2, r3, r4, r5, r6, r7⟩

variable {B : SingularHSStructure S} {B' : SingularHSStructure S'} {T : Set S} {T' : Set S'} {F₁ : OpenPartialHomeomorph X S} {F₂ : OpenPartialHomeomorph Y S}
  {F₁' : OpenPartialHomeomorph X S'} {F₂' : OpenPartialHomeomorph Y S'}

namespace IsCollision

theorem disc₁ (C : IsCollision A₁ A₂ H₁ H₂ h ε B T F₁ F₂) : IsDiscMap A₁ B H₁ (F₁ '' H₁) F₁ := ⟨C.iso₁, C.source₁, rfl⟩

theorem disc₂ (C : IsCollision A₁ A₂ H₁ H₂ h ε B T F₁ F₂) : IsDiscMap A₂ B H₂ (F₂ '' H₂) F₂ := ⟨C.iso₂, C.source₂, rfl⟩

/-- **The ray which comes from `F₁ z`** goes to `F₂ (h z)`, and there is one. -/
theorem exists_ray (C : IsCollision A₁ A₂ H₁ H₂ h ε B T F₁ F₂) (hε : ε ^ 2 = 1) (z : Z₁) :
    ∃ p ∈ T, PastEnd B ε p (F₁ z) ∧ FutureEnd B ε p (F₂ (h z)) := by
  obtain ⟨y1, y2, -, -⟩ := C.regular.annulus C.picture
  obtain ⟨h₀, hh₀, -⟩ := EndsProjective.existsUnique_projectiveEnds y1 y2 hε
  obtain ⟨p, hp, hpz⟩ := hh₀.leaf ⟨F₁ z, mem_image_of_mem F₁ z.2⟩
  exact ⟨p, hp, hpz, (C.ends p hp z).1 hpz⟩

end IsCollision

/-- **Two collisions with the same discs: isomorphisms with given restrictions to the discs.** `u₁`, `u₂` isometries of the two discs (isomorphisms defined near
the closed disc). There is an isomorphism `Φ` of the collisions which is `u₁` on the past disc and `u₂` on the future one, if and only if
`h' ∘ u₁ = u₂ ∘ h` on the past circle. -/
theorem iso_iff_of_discs (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (C : IsCollision A₁ A₂ H₁ H₂ h ε B T F₁ F₂)
    (C' : IsCollision A₁ A₂ H₁ H₂ h' ε B' T' F₁' F₂') (hε : ε ^ 2 = 1) {u₁ : OpenPartialHomeomorph X X} {u₂ : OpenPartialHomeomorph Y Y}
    (hu₁ : IsDiscMap A₁ A₁ H₁ H₁ u₁) (hu₂ : IsDiscMap A₂ A₂ H₂ H₂ u₂) :
    (∃ Φ : S ≃ₜ S', B.IsIso B' Φ.toOpenPartialHomeomorph ∧ (∀ x ∈ closure H₁, Φ (F₁ x) = F₁' (u₁ x)) ∧ ∀ x ∈ closure H₂, Φ (F₂ x) = F₂' (u₂ x)) ↔
      ∀ z : Z₁, (h' (hu₁.circ h₁ h₁ z) : Y) = u₂ (h z) := by
  haveI := C'.regular.surface.1.t2Space
  haveI := C.regular.surface.1.t2Space
  have q1 : ∀ z ∈ Z₁, z ∈ closure H₁ := fun z hz => h₁.mem_closure.2 (Or.inr hz)
  have q2 : ∀ z ∈ Z₂, z ∈ closure H₂ := fun z hz => h₂.mem_closure.2 (Or.inr hz)
  constructor
  · rintro ⟨Φ, hΦ, g1, g2⟩ z
    obtain ⟨p, hp, k1, k2⟩ := C.exists_ray hε z
    have E := fun w => ends_map (φ := Φ.toOpenPartialHomeomorph) hε hΦ (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (p := p) (z := w) (mem_univ _) (mem_univ _)
    have l1 : PastEnd B' ε (Φ p) (F₁' (u₁ z)) := by rw [← g1 _ (q1 z z.2)]; exact (E _).2 k1
    have l2 : FutureEnd B' ε (Φ p) (F₂' (u₂ (h z))) := by rw [← g2 _ (q2 _ (h z).2)]; exact (E _).1 k2
    have hp' : Φ p ∈ T' := by
      have o := (IsReplaced.parts_old C.picture).2.2.1
      have o' := (IsReplaced.parts_old C'.picture).2.2.1
      rw [← o'] ; exact (dsPart_iff hΦ (mem_univ p)).2 (o ▸ hp)
    have l3 := (C'.ends _ hp' (hu₁.circ h₁ h₁ z)).1 l1
    have l4 := DeSitterSide.futureEnd_unique l3 l2
    exact F₂'.injOn (C'.source₂ (q2 _ (h' _).2)) (C'.source₂ (hu₂.image_closure h₂ h₂ ▸ mem_image_of_mem u₂ (q2 _ (h z).2))) l4
  · intro hc
    obtain ⟨d₁, d₂⟩ := lightDiscs C.regular C.picture
    obtain ⟨d₁', d₂'⟩ := lightDiscs C'.regular C'.picture
    have P₁ := (C.disc₁.symm h₁ d₁).trans (hu₁.trans C'.disc₁ h₁ h₁) d₁ h₁
    have P₂ := (C.disc₂.symm h₂ d₂).trans (hu₂.trans C'.disc₂ h₂ h₂) d₂ h₂
    obtain ⟨Φ, hΦ, g1, g2⟩ := exists_extend C.regular C.picture C'.regular C'.picture P₁ P₂ hε (by
      rintro p hp p' hp' _ ⟨z, hz, rfl⟩ w hw k1 k2 k3
      have k4 := (C.ends p hp ⟨z, hz⟩).1 k1
      obtain rfl := DeSitterSide.futureEnd_unique k4 k2
      have e1 : (F₁.symm.trans (u₁.trans F₁')) (F₁ z) = F₁' (u₁ z) := by
        show F₁' (u₁ (F₁.symm (F₁ z))) = _
        rw [F₁.left_inv (C.source₁ (q1 z hz))]
      have e2 : (F₂.symm.trans (u₂.trans F₂')) (F₂ (h ⟨z, hz⟩)) = F₂' (u₂ (h ⟨z, hz⟩)) := by
        show F₂' (u₂ (F₂.symm (F₂ _))) = _
        rw [F₂.left_inv (C.source₂ (q2 _ (h _).2))]
      rw [e1] at k3
      rw [e2, ← hc ⟨z, hz⟩]
      exact (C'.ends p' hp' (hu₁.circ h₁ h₁ ⟨z, hz⟩)).1 k3)
    refine ⟨Φ, hΦ, fun x hx => ?_, fun x hx => ?_⟩
    · rw [g1 _ (C.disc₁.image_closure h₁ d₁ ▸ mem_image_of_mem F₁ hx)]
      show F₁' (u₁ (F₁.symm (F₁ x))) = _
      rw [F₁.left_inv (C.source₁ hx)]
    · rw [g2 _ (C.disc₂.image_closure h₂ d₂ ▸ mem_image_of_mem F₂ hx)]
      show F₂' (u₂ (F₂.symm (F₂ x))) = _
      rw [F₂.left_inv (C.source₂ hx)]

/-- An isomorphism of the collisions gives an isometry of each disc. -/
theorem exists_discMap_of_iso {H Z : Set X} {b : Bool} {A : SingularHSStructure X} {F : OpenPartialHomeomorph X S} {F' : OpenPartialHomeomorph X S'} (l : IsLightDisc A H Z b)
    (hF : IsDiscMap A B H (F '' H) F) (hF' : IsDiscMap A B' H (F' '' H) F') (hb : F '' H = B.hypPart b) (hb' : F' '' H = B'.hypPart b)
    {Z₀ : Set S} {Z₀' : Set S'} (d : IsLightDisc B (F '' H) Z₀ b) (d' : IsLightDisc B' (F' '' H) Z₀' b)
    {Φ : S ≃ₜ S'} (hΦ : B.IsIso B' Φ.toOpenPartialHomeomorph) :
    ∃ u : OpenPartialHomeomorph X X, IsDiscMap A A H H u ∧ ∀ x ∈ closure H, Φ (F x) = F' (u x) := by
  have hm : IsDiscMap B B' (F '' H) (F' '' H) Φ.toOpenPartialHomeomorph := by
    refine ⟨hΦ, fun _ _ => mem_univ _, ?_⟩
    rw [hb, hb']
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hypPart_iff hΦ (mem_univ x) b).2 hx
    · intro hy
      refine ⟨Φ.symm y, (hypPart_iff hΦ (mem_univ _) b).1 ?_, Φ.apply_symm_apply y⟩
      show Φ (Φ.symm y) ∈ _
      rw [Φ.apply_symm_apply]; exact hy
  refine ⟨F.trans (Φ.toOpenPartialHomeomorph.trans F'.symm), hF.trans (hm.trans (hF'.symm l d') d d') l d, fun x hx => ?_⟩
  have h1 : Φ (F x) ∈ F'.target := by
    apply hF'.closure_target l d'
    have := hm.image_closure d d'
    rw [← this, ← hF.image_closure l d]
    exact mem_image_of_mem _ (mem_image_of_mem F hx)
  exact (F'.right_inv h1).symm

/-- **Two collisions made of the same two discs are isomorphic if and only if their gluings differ by isometries of the discs.** -/
theorem iso_iff (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (C : IsCollision A₁ A₂ H₁ H₂ h ε B T F₁ F₂)
    (C' : IsCollision A₁ A₂ H₁ H₂ h' ε B' T' F₁' F₂') (hε : ε ^ 2 = 1) :
    (∃ Φ : S ≃ₜ S', B.IsIso B' Φ.toOpenPartialHomeomorph) ↔
      ∃ (u₁ : OpenPartialHomeomorph X X) (u₂ : OpenPartialHomeomorph Y Y) (hu₁ : IsDiscMap A₁ A₁ H₁ H₁ u₁) (_ : IsDiscMap A₂ A₂ H₂ H₂ u₂),
        ∀ z : Z₁, (h' (hu₁.circ h₁ h₁ z) : Y) = u₂ (h z) := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨d₁, d₂⟩ := lightDiscs C.regular C.picture
    obtain ⟨d₁', d₂'⟩ := lightDiscs C'.regular C'.picture
    obtain ⟨o1, o2, -, -⟩ := IsReplaced.parts_old C.picture
    obtain ⟨o1', o2', -, -⟩ := IsReplaced.parts_old C'.picture
    obtain ⟨u₁, hu₁, k1⟩ := exists_discMap_of_iso h₁ C.disc₁ C'.disc₁ o1.symm o1'.symm d₁ d₁' hΦ
    obtain ⟨u₂, hu₂, k2⟩ := exists_discMap_of_iso h₂ C.disc₂ C'.disc₂ o2.symm o2'.symm d₂ d₂' hΦ
    exact ⟨u₁, u₂, hu₁, hu₂, (iso_iff_of_discs h₁ h₂ C C' hε hu₁ hu₂).1 ⟨Φ, hΦ, k1, k2⟩⟩
  · rintro ⟨u₁, u₂, hu₁, hu₂, hc⟩
    obtain ⟨Φ, hΦ, -⟩ := (iso_iff_of_discs h₁ h₂ C C' hε hu₁ hu₂).2 hc
    exact ⟨Φ, hΦ⟩

/-- The identity is an isometry of a disc. -/
theorem isDiscMap_refl {A : SingularHSStructure X} (H : Set X) : IsDiscMap A A H H (OpenPartialHomeomorph.refl X) :=
  ⟨A.isIso_refl, fun _ _ => mem_univ _, image_id H⟩

/-- **The collision is determined by `h`**: two collisions with the same discs and the same gluing are isomorphic, by an isomorphism which is the identity of the
discs. -/
theorem iso_of_eq (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (C : IsCollision A₁ A₂ H₁ H₂ h ε B T F₁ F₂)
    (C' : IsCollision A₁ A₂ H₁ H₂ h ε B' T' F₁' F₂') (hε : ε ^ 2 = 1) :
    ∃ Φ : S ≃ₜ S', B.IsIso B' Φ.toOpenPartialHomeomorph ∧ (∀ x ∈ closure H₁, Φ (F₁ x) = F₁' x) ∧ ∀ x ∈ closure H₂, Φ (F₂ x) = F₂' x :=
  (iso_iff_of_discs h₁ h₂ C C' hε (isDiscMap_refl H₁) (isDiscMap_refl H₂)).2 fun _ => rfl

/-- **A rigid disc**: an isometry which fixes every particle is the identity. -/
def IsRigid (A : SingularHSStructure X) (H : Set X) : Prop :=
  ∀ u : OpenPartialHomeomorph X X, IsDiscMap A A H H u → (∀ x ∈ H, x ∈ A.sing → u x = x) → ∀ x ∈ closure H, u x = x

/-- **For rigid discs and named particles, the collisions are the gluings**: an isomorphism which respects the names exists if and only if `h = h'`. -/
theorem named_iso_iff (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (C : IsCollision A₁ A₂ H₁ H₂ h ε B T F₁ F₂)
    (C' : IsCollision A₁ A₂ H₁ H₂ h' ε B' T' F₁' F₂') (hε : ε ^ 2 = 1) (r₁ : IsRigid A₁ H₁) (r₂ : IsRigid A₂ H₂) :
    (∃ Φ : S ≃ₜ S', B.IsIso B' Φ.toOpenPartialHomeomorph ∧ (∀ x ∈ H₁, x ∈ A₁.sing → Φ (F₁ x) = F₁' x) ∧ ∀ x ∈ H₂, x ∈ A₂.sing → Φ (F₂ x) = F₂' x) ↔
      h = h' := by
  constructor
  · rintro ⟨Φ, hΦ, n1, n2⟩
    obtain ⟨d₁, d₂⟩ := lightDiscs C.regular C.picture
    obtain ⟨d₁', d₂'⟩ := lightDiscs C'.regular C'.picture
    obtain ⟨o1, o2, -, -⟩ := IsReplaced.parts_old C.picture
    obtain ⟨o1', o2', -, -⟩ := IsReplaced.parts_old C'.picture
    obtain ⟨u₁, hu₁, k1⟩ := exists_discMap_of_iso h₁ C.disc₁ C'.disc₁ o1.symm o1'.symm d₁ d₁' hΦ
    obtain ⟨u₂, hu₂, k2⟩ := exists_discMap_of_iso h₂ C.disc₂ C'.disc₂ o2.symm o2'.symm d₂ d₂' hΦ
    have q1 : ∀ x ∈ closure H₁, u₁ x = x := r₁ u₁ hu₁ fun x hx hxs => by
      have hx' := subset_closure hx
      exact F₁'.injOn (C'.source₁ (hu₁.image_closure h₁ h₁ ▸ mem_image_of_mem u₁ hx')) (C'.source₁ hx') ((k1 x hx').symm.trans (n1 x hx hxs))
    have q2 : ∀ x ∈ closure H₂, u₂ x = x := r₂ u₂ hu₂ fun x hx hxs => by
      have hx' := subset_closure hx
      exact F₂'.injOn (C'.source₂ (hu₂.image_closure h₂ h₂ ▸ mem_image_of_mem u₂ hx')) (C'.source₂ hx') ((k2 x hx').symm.trans (n2 x hx hxs))
    have hc := (iso_iff_of_discs h₁ h₂ C C' hε hu₁ hu₂).1 ⟨Φ, hΦ, k1, k2⟩
    refine Homeomorph.ext fun z => Subtype.ext ?_
    have e1 : hu₁.circ h₁ h₁ z = z := Subtype.ext (q1 z (h₁.mem_closure.2 (Or.inr z.2)))
    have := hc z
    rw [e1, q2 _ (h₂.mem_closure.2 (Or.inr (h z).2))] at this
    exact this.symm
  · rintro rfl
    obtain ⟨Φ, hΦ, n1, n2⟩ := iso_of_eq h₁ h₂ C C' hε
    exact ⟨Φ, hΦ, fun x hx _ => n1 x (subset_closure hx), fun x hx _ => n2 x (subset_closure hx)⟩

end Collision

/-! ## 4. The circle of light of an elliptic disc, and the projective maps -/

section Param

open GX.ConeRecutCircle (lor lor_mul lor_surjective bdPt_apply bdPt_add_int)
open GX.Scatter (IsMat exists_isMat isMat_rot)
open scoped MatrixGroups

/-- **The centraliser of a turn in `G̃`**: an element which commutes with `R̃(Θ)`, `Θ` not a multiple of `2π`, is a `R̃(s)`. -/
theorem eq_rot_of_commute {Θ : ℝ} (hΘ : Real.sin (Θ / 2) ≠ 0) {γ : GTilde} (h : γ * GTilde.rot Θ = GTilde.rot Θ * γ) : ∃ s, γ = GTilde.rot s := by
  obtain ⟨A, hA⟩ := exists_isMat γ
  have h1 : A * slRot (Θ / 2) = slRot (Θ / 2) * A := (hA.mul (isMat_rot Θ)).unique (by rw [h]; exact (isMat_rot Θ).mul hA)
  have h2 := congrArg (fun M : SL(2, ℝ) => (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h1
  have h3 := congrArg (fun M : SL(2, ℝ) => (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h1
  simp [slRot, Matrix.mul_apply, Fin.sum_univ_two] at h2 h3
  have e1 : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -(A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := mul_right_cancel₀ hΘ (by linarith)
  have e2 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := mul_right_cancel₀ hΘ (by linarith)
  have hdet := sl_det A
  rw [e1, e2] at hdet
  set p := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set q := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  -- the angle of `(p, q)`
  have hz : ‖(⟨p, q⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]; show p * p + q * q = 1; linarith
  have hz0 : (⟨p, q⟩ : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  set α := Complex.arg (⟨p, q⟩ : ℂ)
  have c1 : Real.cos α = p := by rw [Complex.cos_arg hz0, hz, div_one]
  have c2 : Real.sin α = q := by rw [Complex.sin_arg, hz, div_one]
  have hAα : A = slRot α := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · show p = Real.cos α; rw [c1]
    · show (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -Real.sin α; rw [e1, c2]
    · show q = Real.sin α; rw [c2]
    · show (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = Real.cos α; rw [e2, c1]
  have h4 : GTilde.toPSL γ = GTilde.toPSL (GTilde.rot (2 * α)) := by
    rw [hA.toPSL_eq, hAα, GTilde.toPSL_rot, show 2 * α / 2 = α by ring]
  have h5 : γ * (GTilde.rot (2 * α))⁻¹ ∈ GTilde.toPSL.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h4, mul_inv_cancel]
  rw [GTilde.ker_toPSL, Subgroup.mem_zpowers_iff] at h5
  obtain ⟨n, hn⟩ := h5
  refine ⟨2 * α + 2 * Real.pi * n, GTilde.ext' fun x => ?_⟩
  have h6 : γ = GTilde.delta ^ n * GTilde.rot (2 * α) := by rw [hn, inv_mul_cancel_right]
  rw [h6, GTilde.coe_mul_apply, GTilde.delta_zpow_apply, GTilde.rot_apply, GTilde.rot_apply]
  field_simp
  ring

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : SingularHSStructure X} {A' : SingularHSStructure Y} {H Z : Set X} {H' Z' : Set Y}
  {b b' : Bool} {Θ : ℝ}

/-- **The angle on a circle of light.** `P : ℝ/Θℤ ≃ Z`, such that in every chart the point of angle `t` is the point `t/2π` of `ℝP̃¹`, up to one element of
`SO₀(1,2)` near each point: so `Z` is the circle of length `Θ`. The unit is the radian: `2π` is one turn of `ℝP¹`. The sense is that of the developed point, the same one around
the annulus for a past circle and for a future circle. `P` is unique up to a translation (an origin) if `Θ` is not a multiple of `2π`. -/
def IsAngle (A : SingularHSStructure X) (Z : Set X) (b : Bool) (Θ : ℝ) (P : AddCircle Θ ≃ₜ Z) : Prop :=
  ∀ t : ℝ, ∀ e ∈ A.atlas, (P (t : AddCircle Θ) : X) ∈ e.source → ∃ G : Causal.Flat.lorentz 2, ∀ᶠ t' : ℝ in 𝓝 t, e (P (t' : AddCircle Θ)) = G • bdPt b (t' / (2 * Real.pi))

/-- The developing pair in the frame where the holonomy is `R̃(Θ)`. -/
theorem exists_cov_rot (h : IsLightDisc A H Z b) {f : GTilde} (hf : HasHolonomy A Z f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1)
    (hθ : GTilde.angle f = Θ) : ∃ (E : ℝ → Z) (D : ℝ → ℝ), Cov A Z b E D ∧ StrictMono D ∧ ∀ a, D (a + 1) = D a + Θ / (2 * Real.pi) := by
  obtain ⟨g, hg⟩ := GTilde.isRotLift_angle he
  rw [hθ] at hg
  obtain ⟨E, D, hE, hDm, hDf⟩ : ∃ (E : ℝ → Z) (D : ℝ → ℝ), Cov A Z b E D ∧ StrictMono D ∧ ∀ a, D (a + 1) = f (D a) := by
    letI := A.regChartedSpace
    haveI := A.hasGroupoid_reg
    obtain ⟨hC, E, D, h1, h2, h3, h4, h5⟩ := hf
    letI := hC.rp1ChartedSpace
    haveI := hC.rp1_hasGroupoid
    exact ⟨AnnulusFullTurn.regSetHomeo h.regular ∘ E, D, (cov_iff_isDev h).2 ⟨hC, h1, h2, h4⟩, h3, h5⟩
  have ho : IsOpenMap fun x : ℝ => g⁻¹ x :=
    (show IsOpenMap ((Homeomorph.smul g⁻¹ : ℝ ≃ₜ ℝ) : ℝ → ℝ) from (Homeomorph.smul g⁻¹).isOpenMap)
  refine ⟨E, fun a => g⁻¹ (D a), ⟨hE.cover, (GTilde.continuous _).comp hE.cont, ho.comp hE.isOpenMap, fun e he a ha => ?_⟩, (GTilde.strictMono _).comp hDm, fun a => ?_⟩
  · obtain ⟨G, hG⟩ := hE.reads e he a ha
    refine ⟨G * lor g, ?_⟩
    filter_upwards [hG] with a' l1
    rw [l1, mul_smul, ← bdPt_apply, GTilde.apply_inv_apply]
  · show g⁻¹ (D (a + 1)) = _
    rw [hDf, hg, GTilde.coe_mul_apply, GTilde.coe_mul_apply, GTilde.inv_apply_apply, GTilde.rot_apply]

/-- **Every circle of light with an elliptic lifted holonomy has an angle**, of length the real angle. -/
theorem exists_isAngle (h : IsLightDisc A H Z b) {f : GTilde} (hf : HasHolonomy A Z f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1)
    (hθ : GTilde.angle f = Θ) : ∃ P : AddCircle Θ ≃ₜ Z, IsAngle A Z b Θ P := by
  have hΘ : 0 < Θ := hθ ▸ angle_pos hf he
  haveI : Fact (0 < Θ) := ⟨hΘ⟩
  haveI := h.surface.1.t2Space
  have hpi := Real.pi_pos
  obtain ⟨E, D₁, hE, hD₁m, hD₁⟩ := exists_cov_rot h hf he hθ
  have hD₁c : Continuous D₁ := hE.cont
  have hτ : 0 < Θ / (2 * Real.pi) := by positivity
  have hD₁n : ∀ (n : ℕ) a, D₁ (a + n) = D₁ a + n * (Θ / (2 * Real.pi)) := fun n => by
    induction n with
    | zero => intro a; simp
    | succ n ih => intro a; rw [Nat.cast_succ, ← add_assoc, hD₁, ih]; ring
  have hD₁z : ∀ (n : ℤ) a, D₁ (a + n) = D₁ a + n * (Θ / (2 * Real.pi)) := fun n a => by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa using hD₁n m a
    · have := hD₁n m (a - m)
      rw [sub_add_cancel] at this
      push_cast; rw [← sub_eq_add_neg, this]; ring
  have hsurj : Function.Surjective D₁ := fun y => by
    obtain ⟨n, hn⟩ := Archimedean.arch (|y - D₁ 0|) hτ
    rw [nsmul_eq_mul] at hn
    have l1 := hD₁z n 0
    have l2 := hD₁z (-n) 0
    push_cast at l1 l2
    have := intermediate_value_univ (0 + (-(n : ℝ))) (0 + (n : ℝ)) hD₁c
    exact this ⟨by rw [l2]; linarith [neg_abs_le (y - D₁ 0)], by rw [l1]; linarith [le_abs_self (y - D₁ 0)]⟩
  let J : ℝ ≃o ℝ := hD₁m.orderIsoOfSurjective D₁ hsurj
  have hJ : ∀ a, J a = D₁ a := fun _ => rfl
  let P₀ : ℝ → Z := fun t => E (J.symm (t / (2 * Real.pi)))
  have hP₀ : ∀ a, P₀ (2 * Real.pi * D₁ a) = E a := fun a => by
    show E (J.symm _) = _
    rw [mul_div_cancel_left₀ _ (by positivity), ← hJ, J.symm_apply_apply]
  have hP₀c : Continuous P₀ := hE.cover.isCoveringMap.continuous.comp (J.symm.toHomeomorph.continuous.comp (continuous_id.div_const _))
  have hJs : ∀ x, D₁ (J.symm x) = x := fun x => J.apply_symm_apply x
  have hfib : ∀ t t', P₀ t = P₀ t' ↔ ∃ n : ℤ, t' = t + n * Θ := fun t t' => by
    constructor
    · intro hh
      obtain ⟨n, hn⟩ := hE.cover.fiber _ _ hh
      refine ⟨n, ?_⟩
      have := congrArg D₁ hn
      rw [hJs, hD₁z, hJs] at this
      field_simp at this
      linarith
    · rintro ⟨n, rfl⟩
      have : J.symm ((t + n * Θ) / (2 * Real.pi)) = J.symm (t / (2 * Real.pi)) + n := by
        apply hD₁m.injective
        rw [hJs, hD₁z, hJs]; field_simp
      show E _ = E _
      rw [this, hE.cover.add_int]
  have hper : Function.Periodic P₀ Θ := fun t => ((hfib t (t + Θ)).2 ⟨1, by push_cast; ring⟩).symm
  let P₁ : AddCircle Θ → Z := hper.lift
  have hP₁ : ∀ t : ℝ, P₁ t = P₀ t := fun t => hper.lift_coe t
  have hP₁c : Continuous P₁ := by
    refine continuous_coinduced_dom.2 ?_
    exact hP₀c
  have hbij : Function.Bijective P₁ := by
    constructor
    · intro x y hxy
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective y
      have h5 : P₀ t = P₀ t' := hxy
      obtain ⟨n, hn⟩ := (hfib t t').1 h5
      have : ((t' : ℝ) : AddCircle Θ) = (t : AddCircle Θ) := by
        rw [hn, AddCircle.coe_add, show (n : ℝ) * Θ = n • Θ by simp, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
      exact this.symm
    · intro z
      obtain ⟨a, rfl⟩ := hE.cover.surjective z
      exact ⟨((2 * Real.pi * D₁ a : ℝ) : AddCircle Θ), hP₀ a⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective P₁ hbij) hP₁c, fun t e he ht => ?_⟩
  have ht' : (P₀ t : X) ∈ e.source := ht
  obtain ⟨G, hG⟩ := hE.reads e he (J.symm (t / (2 * Real.pi))) ht'
  refine ⟨G, ?_⟩
  have hc : Continuous fun t' : ℝ => J.symm (t' / (2 * Real.pi)) := J.symm.toHomeomorph.continuous.comp (continuous_id.div_const _)
  filter_upwards [hc.continuousAt.eventually hG] with t' l1
  have l2 := hJs (t' / (2 * Real.pi))
  rw [l2] at l1
  exact l1

/-- The angle gives a developing pair. -/
theorem IsAngle.reads_real {P : AddCircle Θ ≃ₜ Z} (hP : IsAngle A Z b Θ P) (t s : ℝ) {e : OpenPartialHomeomorph X (HS 2)} (he : e ∈ A.atlas)
    (ht : (P ((t + s : ℝ) : AddCircle Θ) : X) ∈ e.source) :
    ∃ G : Causal.Flat.lorentz 2, ∀ᶠ t' : ℝ in 𝓝 t, e (P ((t' + s : ℝ) : AddCircle Θ)) = G • bdPt b (t' / (2 * Real.pi)) := by
  obtain ⟨G, hG⟩ := hP (t + s) e he ht
  refine ⟨G * lor (GTilde.rot s), ?_⟩
  have hc : ContinuousAt (fun t' : ℝ => t' + s) t := by fun_prop
  filter_upwards [hc.eventually hG] with t' l1
  rw [l1, mul_smul, ← bdPt_apply, GTilde.rot_apply, add_div]

theorem isOpenMap_param (P : AddCircle Θ ≃ₜ Z) : IsOpenMap fun t : ℝ => P (t : AddCircle Θ) := P.isOpenMap.comp QuotientAddGroup.isOpenMap_coe

/-- The developed points along `ℝ` determine the element. -/
theorem lorentz_eq_of_real {t : ℝ} {G G' : Causal.Flat.lorentz 2}
    (h : ∀ᶠ t' : ℝ in 𝓝 t, G • bdPt b (t' / (2 * Real.pi)) = G' • bdPt b (t' / (2 * Real.pi))) : G = G' :=
  lorentz_eq_of_arc (D := fun t' : ℝ => t' / (2 * Real.pi)) (a := t)
    (by
      have : IsOpenMap ((Homeomorph.mulRight₀ (2 * Real.pi)⁻¹ (by positivity) : ℝ ≃ₜ ℝ) : ℝ → ℝ) := Homeomorph.isOpenMap _
      exact this) h

/-- A continuous `κ` which reads, near each point, as an element of `SO₀(1,2)` of the developed line, is an element of `G̃`. -/
theorem exists_gtilde {κ : ℝ → ℝ} (hκ : Continuous κ)
    (h : ∀ t, ∃ G : Causal.Flat.lorentz 2, ∀ᶠ t' : ℝ in 𝓝 t, bdPt b (κ t') = G • bdPt b (t' / (2 * Real.pi))) :
    ∃ γ : GTilde, ∀ t, κ t = γ (t / (2 * Real.pi)) := by
  choose G hG using h
  -- the element is locally constant
  have hloc : IsLocallyConstant G := IsLocallyConstant.iff_eventually_eq G |>.2 fun t => by
    filter_upwards [eventually_eventually_nhds.2 (hG t)] with t₁ ht₁
    exact lorentz_eq_of_real (b := b) (t := t₁) (by filter_upwards [hG t₁, ht₁] with t' l1 l2; rw [← l1, ← l2])
  have hconst : ∀ t, G t = G 0 := fun t => hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)
  obtain ⟨γ, hγ⟩ := lor_surjective (G 0)
  have h1 : ∀ t, bdPt b (κ t) = bdPt b (γ (t / (2 * Real.pi))) := fun t => by
    rw [bdPt_apply, hγ, ← hconst t]; exact (hG t).self_of_nhds
  have h2 : ∀ t, ∃ n : ℤ, κ t - γ (t / (2 * Real.pi)) = n := fun t => by
    have h3 : RP1.proj (κ t) = RP1.proj (γ (t / (2 * Real.pi))) := (rp1ToBd b).injective (Subtype.ext (h1 t))
    obtain ⟨n, hn⟩ := RP1.proj_eq_proj_iff.1 h3
    exact ⟨n, by rw [hn]; ring⟩
  have hc : Continuous fun t => κ t - γ (t / (2 * Real.pi)) := hκ.sub ((GTilde.continuous γ).comp (continuous_id.div_const _))
  obtain ⟨n, hn⟩ := h2 0
  refine ⟨GTilde.delta ^ n * γ, fun t => ?_⟩
  have h4 := int_valued_eq_of_isPreconnected isPreconnected_univ hc.continuousOn (fun t _ => h2 t) (mem_univ t) (mem_univ 0)
  rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply]
  linarith

variable {P : AddCircle Θ ≃ₜ Z} {P' : AddCircle Θ ≃ₜ Z'}

/-- A translation is projective. -/
theorem isProj_of_add (hP : IsAngle A Z b Θ P) (hP' : IsAngle A' Z' b' Θ P') {h : Z ≃ₜ Z'} {s : ℝ}
    (hh : ∀ x, h (P x) = P' (x + (s : AddCircle Θ))) : IsProj A A' b b' h := fun z e he hz e' he' hz' => by
  obtain ⟨x, rfl⟩ := P.surjective z
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hh' : ∀ t' : ℝ, h (P (t' : AddCircle Θ)) = P' ((t' + s : ℝ) : AddCircle Θ) := fun t' => hh _
  obtain ⟨G, hG⟩ := hP t e he hz
  obtain ⟨G', hG'⟩ := hP'.reads_real t s he' (by rw [← hh' t]; exact hz')
  refine ⟨G' * G⁻¹, mem_of_superset ((isOpenMap_param P).image_mem_nhds (inter_mem hG hG')) ?_⟩
  rintro _ ⟨t', ⟨l1, l2⟩, rfl⟩
  have l1 : e (P (t' : AddCircle Θ)) = G • bdPt b (t' / (2 * Real.pi)) := l1
  have l2 : e' (P' ((t' + s : ℝ) : AddCircle Θ)) = G' • bdPt b' (t' / (2 * Real.pi)) := l2
  show e' (h (P (t' : AddCircle Θ))) = sg b b' ((G' * G⁻¹) • e (P (t' : AddCircle Θ)))
  rw [hh', l2, l1, mul_smul, inv_smul_smul, sg_smul, ← bdPt_sg]

/-- **The projective isomorphisms are the translations of the angle**, if `Θ` is not a multiple of `2π`. -/
theorem isProj_iff_add (hZ : ∀ z ∈ Z, z ∉ A.sing) (hZ' : ∀ z ∈ Z', z ∉ A'.sing) (h0 : 0 < Θ) (hΘ : Real.sin (Θ / 2) ≠ 0) (hP : IsAngle A Z b Θ P)
    (hP' : IsAngle A' Z' b' Θ P') (h : Z ≃ₜ Z') : IsProj A A' b b' h ↔ ∃ s : ℝ, ∀ x, h (P x) = P' (x + (s : AddCircle Θ)) := by
  refine ⟨fun hh => ?_, fun ⟨s, hs⟩ => isProj_of_add hP hP' hs⟩
  haveI : Fact (0 < Θ) := ⟨h0⟩
  have hpi := Real.pi_pos
  -- a lift of `h` to the line of the angles
  have hc : Continuous fun t : ℝ => AddCircle.toCircle (P'.symm (h (P (t : AddCircle Θ)))) :=
    AddCircle.continuous_toCircle.comp (P'.symm.continuous.comp (h.continuous.comp (P.continuous.comp (AddCircle.continuous_mk' Θ))))
  obtain ⟨κ₀, hκ₀⟩ := RP1.exists_lift ⟨_, hc⟩
  have hκ : ∀ t : ℝ, h (P (t : AddCircle Θ)) = P' ((Θ * κ₀ t : ℝ) : AddCircle Θ) := fun t => by
    rw [← P'.symm_apply_eq]
    apply AddCircle.injective_toCircle h0.ne'
    have := hκ₀ t
    rw [show AddCircle.toCircle (P'.symm (h (P (t : AddCircle Θ)))) = RP1.proj (κ₀ t) from this.symm, AddCircle.toCircle_apply_mk]
    show Circle.exp _ = Circle.exp _
    congr 1
    field_simp
  let κ : ℝ → ℝ := fun t => Θ * κ₀ t / (2 * Real.pi)
  have hκc : Continuous κ := (continuous_const.mul κ₀.continuous).div_const _
  obtain ⟨γ, hγ⟩ := exists_gtilde (b := b') hκc fun t => by
    obtain ⟨e, he, hte⟩ := A.exists_chart (hZ _ (P (t : AddCircle Θ)).2)
    obtain ⟨e', he', hte'⟩ := A'.exists_chart (hZ' _ (h (P (t : AddCircle Θ))).2)
    obtain ⟨G, hG⟩ := hP t e he hte
    obtain ⟨G₁, hG₁⟩ := hh _ e he hte e' he' hte'
    obtain ⟨G₂, hG₂⟩ := hP' (Θ * κ₀ t) e' he' (by rw [← hκ]; exact hte')
    refine ⟨G₂⁻¹ * (G₁ * G), ?_⟩
    have hPc : ContinuousAt (fun t' : ℝ => P (t' : AddCircle Θ)) t := (P.continuous.comp (AddCircle.continuous_mk' Θ)).continuousAt
    have hκ0 : ContinuousAt (fun t' : ℝ => Θ * κ₀ t') t := (continuous_const.mul κ₀.continuous).continuousAt
    filter_upwards [hG, hPc.eventually hG₁, hκ0.eventually hG₂] with t' l1 l2 l3
    rw [hκ, l3, l1] at l2
    show bdPt b' (Θ * κ₀ t' / (2 * Real.pi)) = _
    rw [mul_smul, eq_inv_smul_iff, l2, sg_smul, sg_smul, ← bdPt_sg, mul_smul]
  have hγ' : ∀ t : ℝ, Θ * κ₀ t = 2 * Real.pi * γ (t / (2 * Real.pi)) := fun t => by
    have := hγ t
    show _ = _
    rw [← this]
    show _ = 2 * Real.pi * (Θ * κ₀ t / (2 * Real.pi))
    field_simp
  -- it commutes with the period
  have hper : ∀ t, ∃ m : ℤ, κ₀ (t + Θ) - κ₀ t = m := fun t => by
    have l1 := hκ (t + Θ)
    rw [AddCircle.coe_add_period, hκ t] at l1
    have l2 := P'.injective l1
    rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at l2
    obtain ⟨m, hm⟩ := l2
    refine ⟨m, mul_left_cancel₀ h0.ne' ?_⟩
    rw [zsmul_eq_mul] at hm; linarith
  obtain ⟨m, hm⟩ := hper 0
  have hm' : ∀ t, κ₀ (t + Θ) = κ₀ t + m := fun t => by
    have hcc : Continuous fun t => κ₀ (t + Θ) - κ₀ t := (κ₀.continuous.comp (continuous_id.add continuous_const)).sub κ₀.continuous
    have := int_valued_eq_of_isPreconnected isPreconnected_univ hcc.continuousOn (fun t _ => hper t) (mem_univ t) (mem_univ 0)
    linarith
  have hcomm : γ * GTilde.rot Θ = GTilde.rot (m * Θ) * γ := GTilde.ext' fun x => by
    have l1 := hγ' (2 * Real.pi * x + Θ)
    have l2 := hγ' (2 * Real.pi * x)
    rw [hm', mul_add, l2, mul_div_cancel_left₀ _ (by positivity), show (2 * Real.pi * x + Θ) / (2 * Real.pi) = x + Θ / (2 * Real.pi) by field_simp] at l1
    rw [GTilde.coe_mul_apply, GTilde.coe_mul_apply, GTilde.rot_apply, GTilde.rot_apply]
    have l3 : 2 * Real.pi * (γ x + m * Θ / (2 * Real.pi)) = 2 * Real.pi * γ (x + Θ / (2 * Real.pi)) := by rw [← l1]; field_simp
    exact (mul_left_cancel₀ (by positivity) l3).symm
  have hm1 : (m : ℝ) * Θ = Θ := by
    have l1 : γ * GTilde.rot Θ * γ⁻¹ = GTilde.rot (m * Θ) := by rw [hcomm, mul_inv_cancel_right]
    have l2 := congrArg GTilde.angle l1
    rw [GTilde.angle_conj, GTilde.angle_rot, GTilde.angle_rot] at l2
    exact l2.symm
  rw [hm1] at hcomm
  obtain ⟨s, rfl⟩ := eq_rot_of_commute hΘ hcomm
  refine ⟨s, fun x => ?_⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have l1 := hκ t
  rw [hγ' t, GTilde.rot_apply, show 2 * Real.pi * (t / (2 * Real.pi) + s / (2 * Real.pi)) = t + s by field_simp] at l1
  exact l1

/-- The sine for an elliptic element. -/
theorem sin_ne_zero_of_isElliptic {f : GTilde} (he : GTilde.IsElliptic f) : Real.sin (GTilde.angle f / 2) ≠ 0 := by
  obtain ⟨A₀, hA₀⟩ := exists_isMat f
  have h1 := hA₀.trace_eq he
  have h2 : PSL2.trSq (GTilde.toPSL f) < 4 := he
  rw [hA₀.toPSL_eq, PSL2.trSq_mk, h1] at h2
  intro h3
  have := Real.sin_sq_add_cos_sq (GTilde.angle f / 2)
  rw [h3] at this
  nlinarith

/-- **The gluings form a circle of length `Θ`.** `Z`, `Z'` two circles of light with elliptic lifted holonomies of the same real angle `Θ`, with their angles `P`, `P'`. The
projective isomorphisms `Z ≃ Z'` are in bijection with `ℝ/Θℤ`: to `s` corresponds the one which sends the point of angle `x` to the point of angle `x + s`. -/
theorem exists_gluings (h : IsLightDisc A H Z b) (h' : IsLightDisc A' H' Z' b') (h0 : 0 < Θ) (hΘ : Real.sin (Θ / 2) ≠ 0) (hP : IsAngle A Z b Θ P)
    (hP' : IsAngle A' Z' b' Θ P') : ∃ e : AddCircle Θ ≃ {k : Z ≃ₜ Z' // IsProj A A' b b' k}, ∀ s x, (e s).1 (P x) = P' (x + s) := by
  have mk : ∀ s : AddCircle Θ, IsProj A A' b b' (P.symm.trans ((Homeomorph.addRight s).trans P')) := fun s => by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
    exact isProj_of_add hP hP' (s := t) fun x => by
      show P' (P.symm (P x) + _) = _
      rw [P.symm_apply_apply]; rfl
  have hk : ∀ s x, (P.symm.trans ((Homeomorph.addRight s).trans P')) (P x) = P' (x + s) := fun s x => by
    show P' (P.symm (P x) + s) = _
    rw [P.symm_apply_apply]
  refine ⟨Equiv.ofBijective (fun s => ⟨_, mk s⟩) ⟨fun s s' hss => ?_, fun ⟨k, hk'⟩ => ?_⟩, hk⟩
  · have l1 := congrArg (fun k : {k : Z ≃ₜ Z' // IsProj A A' b b' k} => k.1 (P 0)) hss
    simp only [hk, zero_add] at l1
    exact P'.injective l1
  · obtain ⟨s, hs⟩ := (isProj_iff_add h.regular h'.regular h0 hΘ hP hP' k).1 hk'
    refine ⟨(s : AddCircle Θ), Subtype.ext (Homeomorph.ext fun z => ?_)⟩
    obtain ⟨x, rfl⟩ := P.surjective z
    exact (hk _ x).trans (hs x).symm

/-- **The torsor**: two gluings differ by exactly one rotation of the past circle. -/
theorem existsUnique_twist (h : IsLightDisc A H Z b) (h' : IsLightDisc A' H' Z' b') (h0 : 0 < Θ) (hΘ : Real.sin (Θ / 2) ≠ 0) (hP : IsAngle A Z b Θ P)
    (hP' : IsAngle A' Z' b' Θ P') {k k' : Z ≃ₜ Z'} (hk : IsProj A A' b b' k) (hk' : IsProj A A' b b' k') : ∃! s : AddCircle Θ, ∀ x, k' (P x) = k (P (x + s)) := by
  obtain ⟨s, hs⟩ := (isProj_iff_add h.regular h'.regular h0 hΘ hP hP' k).1 hk
  obtain ⟨s', hs'⟩ := (isProj_iff_add h.regular h'.regular h0 hΘ hP hP' k').1 hk'
  refine ⟨(s' : AddCircle Θ) - s, fun x => by rw [hs, hs']; congr 1; abel, fun t ht => ?_⟩
  have l1 := ht 0
  rw [hs, hs'] at l1
  have l2 := P'.injective l1
  rw [zero_add, zero_add] at l2
  rw [l2]; abel

end Param

/-! ## 5. The two families of light rays -/

section Rays

open GX.AnnulusNormalForm (strip closedStrip)

/-- **The other family of rays** (written by the auditor of `T-gx-scatter-glue`): it gives the same map of the circles followed by the turn of `−2π`, if `D` increases. `(E, D)` is a covering of the past circle with its
developing map, in which `δ`, the turn of `2π`, is `x ↦ x + 1`; `h` is the map of the rays of the family `1`, `h'` that of the family `−1`. -/
theorem otherFamily {S : Type*} [TopologicalSpace S] {B : SingularHSStructure S} {T Hm Hp Cm Cp : Set S} (hS : IsRegularSphere B) (hP : Thierry.RegularPicture B T Hm Hp Cm Cp) {h h' : Cm ≃ₜ Cp} (hh : IsProjectiveEnds B T Cm Cp 1 h)
    (hh' : IsProjectiveEnds B T Cm Cp (-1) h') {E : ℝ → Cm} {D : ℝ → ℝ} (hE : Cov B Cm false E D) {a a' : ℝ} (ha : D a' = D a + 1) : h' (E a') = h (E a) := by
  haveI := hS.surface.1.t2Space
  obtain ⟨d₁, -⟩ := lightDiscs hS hP
  obtain ⟨y1, y2, -, hcl⟩ := hS.annulus hP
  have e1 : DeSitterSide.IsSidePair B T Cm false E D := (DeSitterSide.isSidePair_iff_isDev y1 d₁.regular).2 ((cov_iff_isDev d₁).1 hE)
  have e2 := (hh.pair E D).1 e1
  obtain ⟨K, hK⟩ := SideLocal.Hyps.of_deSitterSide y2
  obtain ⟨f, hf, -⟩ := hK.existsUnique_holonomy e2
  obtain ⟨E', Ψ, -, hΨ⟩ := AnnulusNormalForm.exists_form y2 y1 e2 hf
  -- `E'` is `E`
  have hEE : ∀ c, E' c = E c := fun c => by
    have hw : (D c, D c - 1 / 2) ∈ strip := ⟨by simp only; linarith, by simp only; linarith⟩
    obtain ⟨l1, l2⟩ := hΨ.leaf _ hw c rfl
    have l3 : PastEnd B 1 (Ψ (D c, D c - 1 / 2)) (E c) := (hh.ends _ (hΨ.mapsTo hw) _).2 l1
    have l2 : PastEnd B 1 (Ψ (D c, D c - 1 / 2)) (E' c) := l2
    rw [EndsProjective.pastEnd_iff_neg (one_pow 2)] at l2 l3
    exact Subtype.ext (DeSitterSide.futureEnd_unique l2 l3)
  obtain ⟨ι, hι, -⟩ := hh'.proj
  -- the segment `y = D a`, `x → D a + 1`
  have hm : ∀ x ∈ Ioc (D a) (D a + 1), (x, D a) ∈ closedStrip := fun x hx => ⟨by simp only; linarith [hx.2], hx.1.le⟩
  let c : Ioc (D a) (D a + 1) → ↥(T ∪ Cm ∪ Cp) := fun x => ⟨Ψ (x, D a), hcl ▸ hΨ.mapsTo_closed (hm x x.2)⟩
  have hc : Continuous c := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun x : Ioc (D a) (D a + 1) => hΨ.mapsTo_closed.restrict Ψ closedStrip (closure T) ⟨(x, D a), hm x x.2⟩ :=
      hΨ.homeo_closed.continuous.comp (by fun_prop)
    exact continuous_subtype_val.comp h1
  let x₁ : Ioc (D a) (D a + 1) := ⟨D a + 1, by linarith, le_rfl⟩
  have h2 : ∀ x : Ioc (D a) (D a + 1), (x : ℝ) < D a + 1 → ι (c x) = h (E a) := fun x hx => by
    have hw : ((x : ℝ), D a) ∈ strip := ⟨by simp only; linarith, x.2.1⟩
    have h3 : FutureEnd B (-1) (Ψ (x, D a)) (h (E a)) := hΨ.leaf_neg _ hw a rfl
    exact Subtype.ext (DeSitterSide.futureEnd_unique (hι.ends (c x) (hΨ.mapsTo hw)) h3)
  have h4 : ι (c x₁) = h (E a) := by
    have h5 : IsClosed {x : Ioc (D a) (D a + 1) | ι (c x) = h (E a)} := isClosed_eq (hι.cont.comp hc) continuous_const
    have h6 : x₁ ∈ closure {x : Ioc (D a) (D a + 1) | (x : ℝ) < D a + 1} := by
      refine mem_closure_iff_seq_limit.2 ⟨fun n => ⟨D a + 1 - 1 / ((n : ℝ) + 2), ?_, ?_⟩, fun n => ?_, ?_⟩
      · have : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
        linarith
      · have : 0 < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      · show D a + 1 - 1 / ((n : ℝ) + 2) < D a + 1
        have : 0 < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      · refine tendsto_subtype_rng.2 ?_
        have h7 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
        simpa using (tendsto_const_nhds (x := D a + 1)).sub h7
    exact h5.closure_subset_iff.2 (fun x hx => h2 x hx) h6
  have h8 : (c x₁ : S) = E a' := by
    have := hΨ.side' a'
    rw [ha, hEE] at this
    rw [← this]
    show Ψ (D a + 1, D a) = _
    congr 2; ring
  have h9 : (c x₁ : S) ∈ Cm := h8 ▸ (E a').2
  have h10 := hh'.proj_eq ι hι (c x₁) h9
  rw [h4] at h10
  rw [h10]
  congr 1
  exact Subtype.ext h8.symm

variable {X Y S : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] {A₁ : SingularHSStructure X} {A₂ : SingularHSStructure Y}
  {B : SingularHSStructure S} {H₁ Z₁ : Set X} {H₂ Z₂ : Set Y} {T : Set S} {F₁ : OpenPartialHomeomorph X S} {F₂ : OpenPartialHomeomorph Y S} {h : Z₁ ≃ₜ Z₂}
  {ε Θ : ℝ}

/-- The angle as a developing pair. -/
theorem IsAngle.cov {b : Bool} {P : AddCircle Θ ≃ₜ Z₁} (hP : IsAngle A₁ Z₁ b Θ P) (h0 : 0 < Θ) :
    Cov A₁ Z₁ b (fun a : ℝ => P ((Θ * a : ℝ) : AddCircle Θ)) fun a => Θ * a / (2 * Real.pi) := by
  have hpi := Real.pi_pos
  have hc : Continuous fun a : ℝ => Θ * a := by fun_prop
  refine ⟨?_, by fun_prop, ?_, fun e he a ha => ?_⟩
  · have h1 := isPeriodicCover_of_homeomorph (P.symm.trans (AddCircle.homeomorphCircle h0.ne'))
    convert h1 using 1
    funext a
    show P _ = P ((AddCircle.homeomorphCircle h0.ne').symm (RP1.proj a))
    congr 1
    rw [eq_comm, Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    show Circle.exp _ = Circle.exp _
    congr 1; field_simp
  · have h1 : IsOpenMap ((Homeomorph.mulRight₀ (Θ / (2 * Real.pi)) (by positivity) : ℝ ≃ₜ ℝ) : ℝ → ℝ) := Homeomorph.isOpenMap _
    convert h1 using 1
    funext a
    show _ = a * (Θ / (2 * Real.pi)); ring
  · obtain ⟨G, hG⟩ := hP _ e he ha
    exact ⟨G, hc.continuousAt.eventually hG⟩

namespace IsCollision

/-- **The map of the rays of the library is `h`**: the collision determines its gluing. -/
theorem leaf_eq (C : IsCollision A₁ A₂ H₁ H₂ h ε B T F₁ F₂) {h₀ : ↥(F₁ '' Z₁) ≃ₜ ↥(F₂ '' Z₂)} (hh₀ : IsProjectiveEnds B T (F₁ '' Z₁) (F₂ '' Z₂) ε h₀) (z : Z₁) :
    (h₀ ⟨F₁ z, mem_image_of_mem _ z.2⟩ : S) = F₂ (h z) := by
  haveI := C.regular.surface.1.t2Space
  obtain ⟨p, hp, hz⟩ := hh₀.leaf ⟨F₁ z, mem_image_of_mem _ z.2⟩
  exact DeSitterSide.futureEnd_unique ((hh₀.ends p hp _).1 hz) ((C.ends p hp z).1 hz)

/-- The gluing of a collision is projective. -/
theorem isProj (C : IsCollision A₁ A₂ H₁ H₂ h ε B T F₁ F₂) (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (hε : ε ^ 2 = 1) :
    IsProj A₁ A₂ false true h := by
  obtain ⟨d₁, d₂⟩ := lightDiscs C.regular C.picture
  obtain ⟨h₀, ⟨hh₀, hp₀⟩, -⟩ := isProj_of_leaves C.regular C.picture hε
  obtain ⟨E, D, hE⟩ := h₁.exists_cov
  have e1 := (C.disc₁.isProj_circ h₁ d₁).cov hE h₁.regular
  have e2 := hp₀.cov e1 d₁.regular
  have e3 := ((C.disc₂.symm h₂ d₂).isProj_circ d₂ h₂).cov e2 d₂.regular
  refine isProj_of_cov hE ?_
  convert e3 using 1
  funext a
  refine Subtype.ext ?_
  show (h (E a) : Y) = F₂.symm (h₀ ⟨F₁ (E a), _⟩)
  rw [C.leaf_eq hh₀, F₂.left_inv (C.source₂ (h₂.mem_closure.2 (Or.inr (h _).2)))]

/-- The circles keep their lifted holonomy in the collision. -/
theorem hasHolonomy (C : IsCollision A₁ A₂ H₁ H₂ h ε B T F₁ F₂) (h₁ : IsLightDisc A₁ H₁ Z₁ false) {f : GTilde} (hf : HasHolonomy A₁ Z₁ f) :
    HasHolonomy B (F₁ '' Z₁) f := by
  obtain ⟨d₁, -⟩ := lightDiscs C.regular C.picture
  exact (C.disc₁.isProj_circ h₁ d₁).hasHolonomy h₁ d₁ hf

/-- **The same sphere for the other family**: its rays of the family `−1` give the gluing `h` preceded by the turn of `−2π`. -/
theorem other_family (C : IsCollision A₁ A₂ H₁ H₂ h 1 B T F₁ F₂) (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h0 : 0 < Θ) {P : AddCircle Θ ≃ₜ Z₁} (hP : IsAngle A₁ Z₁ false Θ P) :
    IsCollision A₁ A₂ H₁ H₂ ((P.symm.trans ((Homeomorph.addRight (-((2 * Real.pi : ℝ) : AddCircle Θ))).trans P)).trans h) (-1) B T F₁ F₂ := by
  have hpi := Real.pi_pos
  obtain ⟨d₁, d₂⟩ := lightDiscs C.regular C.picture
  obtain ⟨y1, y2, -, -⟩ := C.regular.annulus C.picture
  obtain ⟨h₀, hh₀, -⟩ := EndsProjective.existsUnique_projectiveEnds y1 y2 (one_pow 2)
  obtain ⟨h₀', hh₀', -⟩ := EndsProjective.existsUnique_projectiveEnds y1 y2 (by norm_num : (-1 : ℝ) ^ 2 = 1)
  have hE := (C.disc₁.isProj_circ h₁ d₁).cov (hP.cov h0) h₁.regular
  refine ⟨C.regular, C.source₁, C.source₂, C.iso₁, C.iso₂, C.picture, fun p hp z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have l1 := otherFamily C.regular C.picture hh₀ hh₀' hE (a := (t - 2 * Real.pi) / Θ) (a' := t / Θ) (by field_simp; ring)
  have l2 := congrArg Subtype.val l1
  have e1 : Θ * (t / Θ) = t := by field_simp
  have e2 : Θ * ((t - 2 * Real.pi) / Θ) = t - 2 * Real.pi := by field_simp
  have l3 : (h₀' ⟨F₁ (P (t : AddCircle Θ)), mem_image_of_mem _ (P (t : AddCircle Θ)).2⟩ : S) = F₂ (h (P ((t - 2 * Real.pi : ℝ) : AddCircle Θ))) := by
    rw [← C.leaf_eq hh₀]
    convert l2 using 3
    · refine Subtype.ext ?_
      show F₁ _ = F₁ (P ((Θ * (t / Θ) : ℝ) : AddCircle Θ)); rw [e1]
    · refine Subtype.ext ?_
      show F₁ _ = F₁ (P ((Θ * ((t - 2 * Real.pi) / Θ) : ℝ) : AddCircle Θ)); rw [e2]
  have l4 := hh₀'.ends p hp ⟨F₁ (P (t : AddCircle Θ)), mem_image_of_mem _ (P (t : AddCircle Θ)).2⟩
  rw [l3] at l4
  refine l4.trans ?_
  have e3 : ((P.symm.trans ((Homeomorph.addRight (-((2 * Real.pi : ℝ) : AddCircle Θ))).trans P)).trans h) (P (t : AddCircle Θ)) = h (P ((t - 2 * Real.pi : ℝ) : AddCircle Θ)) := by
    show h (P (P.symm (P _) + _)) = _
    rw [P.symm_apply_apply, sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg]; rfl
  exact (show _ ↔ _ by rw [← e3])

end IsCollision

/-- The two families give the same gluing if and only if `2π` is a multiple of `Θ`. -/
theorem turn_eq_iff {P : AddCircle Θ ≃ₜ Z₁} : (P.symm.trans ((Homeomorph.addRight (-((2 * Real.pi : ℝ) : AddCircle Θ))).trans P)).trans h = h ↔
    ∃ n : ℤ, 2 * Real.pi = n * Θ := by
  have e : ∀ x, ((P.symm.trans ((Homeomorph.addRight (-((2 * Real.pi : ℝ) : AddCircle Θ))).trans P)).trans h) (P x) = h (P (x + -((2 * Real.pi : ℝ) : AddCircle Θ))) := fun x => by
    show h (P (P.symm (P x) + _)) = _
    rw [P.symm_apply_apply]; rfl
  have h1 : ((2 * Real.pi : ℝ) : AddCircle Θ) = 0 ↔ ∃ n : ℤ, 2 * Real.pi = n * Θ := by
    rw [AddCircle.coe_eq_zero_iff]
    exact exists_congr fun n => by rw [zsmul_eq_mul]; exact eq_comm
  rw [← h1]
  constructor
  · intro hh
    have := e 0
    rw [hh, zero_add] at this
    have := P.injective (h.injective this)
    exact neg_eq_zero.1 this.symm
  · intro h2
    refine Homeomorph.ext fun z => ?_
    obtain ⟨x, rfl⟩ := P.surjective z
    rw [e, h2, neg_zero, add_zero]

end Rays

/-! ## 6. The circle of the collisions of two given discs -/

section Circle

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A₁ : SingularHSStructure X} {A₂ : SingularHSStructure Y} {H₁ Z₁ : Set X} {H₂ Z₂ : Set Y}
  {ε Θ : ℝ}

/-- **The collisions of two discs form a circle of length `Θ`.** `H₁`, `H₂` a past and a future disc, whose circles of light have elliptic lifted holonomies of the same real angle
`Θ`, with their angles `P₁`, `P₂`. For `s ∈ ℝ/Θℤ` let `e s` be the gluing which sends the angle `x` to `x + s`. Then
(1) for every `s` there is a collision of gluing `e s`, and every collision made of the two discs has one of these gluings;
(2) if the discs are rigid, two of them, of gluings `e s`, `e s'`, have an isomorphism which respects the particles if and only if `s = s'`. -/
theorem exists_circle (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) {f f' : GTilde} (hf : HasHolonomy A₁ Z₁ f) (hf' : HasHolonomy A₂ Z₂ f')
    (he : GTilde.IsElliptic f) (he' : GTilde.IsElliptic f') (hθ : GTilde.angle f = Θ) (hθ' : GTilde.angle f' = Θ) (hε : ε ^ 2 = 1) :
    ∃ (P₁ : AddCircle Θ ≃ₜ Z₁) (P₂ : AddCircle Θ ≃ₜ Z₂) (e : AddCircle Θ → (Z₁ ≃ₜ Z₂)), IsAngle A₁ Z₁ false Θ P₁ ∧ IsAngle A₂ Z₂ true Θ P₂ ∧
      (∀ s x, e s (P₁ x) = P₂ (x + s)) ∧
      (∀ s, ∃ (S : Type) (_ : TopologicalSpace S) (B : SingularHSStructure S) (T : Set S) (F₁ : OpenPartialHomeomorph X S) (F₂ : OpenPartialHomeomorph Y S),
        IsCollision A₁ A₂ H₁ H₂ (e s) ε B T F₁ F₂) ∧
      (∀ (S : Type) (_ : TopologicalSpace S) (B : SingularHSStructure S) (T : Set S) (F₁ : OpenPartialHomeomorph X S) (F₂ : OpenPartialHomeomorph Y S) (h : Z₁ ≃ₜ Z₂),
        IsCollision A₁ A₂ H₁ H₂ h ε B T F₁ F₂ → ∃! s, h = e s) ∧
      (IsRigid A₁ H₁ → IsRigid A₂ H₂ → ∀ (S S' : Type) (_ : TopologicalSpace S) (_ : TopologicalSpace S') (B : SingularHSStructure S) (B' : SingularHSStructure S')
        (T : Set S) (T' : Set S') (F₁ : OpenPartialHomeomorph X S) (F₂ : OpenPartialHomeomorph Y S) (F₁' : OpenPartialHomeomorph X S') (F₂' : OpenPartialHomeomorph Y S') (s s' : AddCircle Θ),
        IsCollision A₁ A₂ H₁ H₂ (e s) ε B T F₁ F₂ → IsCollision A₁ A₂ H₁ H₂ (e s') ε B' T' F₁' F₂' →
        ((∃ Φ : S ≃ₜ S', B.IsIso B' Φ.toOpenPartialHomeomorph ∧ (∀ x ∈ H₁, x ∈ A₁.sing → Φ (F₁ x) = F₁' x) ∧ ∀ x ∈ H₂, x ∈ A₂.sing → Φ (F₂ x) = F₂' x) ↔ s = s')) := by
  obtain ⟨P₁, hP₁⟩ := exists_isAngle h₁ hf (Or.inl he) hθ
  obtain ⟨P₂, hP₂⟩ := exists_isAngle h₂ hf' (Or.inl he') hθ'
  have h0 : 0 < Θ := hθ ▸ angle_pos hf (Or.inl he)
  obtain ⟨e, hes⟩ := exists_gluings h₁ h₂ h0 (hθ ▸ sin_ne_zero_of_isElliptic he) hP₁ hP₂
  refine ⟨P₁, P₂, fun s => (e s).1, hP₁, hP₂, hes, fun s => exists_isCollision h₁ h₂ (e s).2 hf (Or.inl he) hε, fun S _ B T F₁ F₂ h C => ?_,
    fun r₁ r₂ S S' _ _ B B' T T' F₁ F₂ F₁' F₂' s s' C C' => ?_⟩
  · refine ⟨e.symm ⟨h, C.isProj h₁ h₂ hε⟩, by simp only [Equiv.apply_symm_apply], fun s hs => ?_⟩
    rw [Equiv.eq_symm_apply]; exact Subtype.ext hs.symm
  · rw [named_iso_iff h₁ h₂ C C' hε r₁ r₂]
    exact ⟨fun h => e.injective (Subtype.ext h), fun h => by rw [h]⟩

end Circle

end GX.ScatterGlue
