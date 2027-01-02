import GX.BBS.ThierryLiteralSphere
import GX.BBS.ClosedDiscs

/-!
# A disc with its circle of light put in the place of another one

Research target `T-gx-scatter-glue` (`roadmap/roadmap.toml`), the tools; the theorem is in `ScatterGlue.lean`. Source:
`lectures/particles/audit/dossier-5-scattering.md`, S5 and § 10, F4. No ledger label is claimed. 0 `sorry`.

> The scattering spheres with past disc `D₋` and future disc `D₊` are the gluings by a projective isomorphism `h : C₋ → C₊`.
> (dossier 5, S5)

## Main declarations (namespace `GX.ScatterGlue`)

* `IsLightDisc A H Z b`: **a disc with its circle of light**. In a singular HS-surface, a hyperbolic region `H` of sign `b` which is an
  open disc, with compact closure, and whose frontier `Z` is a circle without singular point. The cone points of `H` are free.
  `IsLightDisc.isPhotonCircle`: `Z` is a circle of photons of the library; `IsLightDisc.exists_collar`: near `Z` there is no other
  hyperbolic region and no other photon.
* `IsProj A A' b b' h`: **a projective isomorphism** of two circles of light, in the charts `e' (h y) = ± G • e y`, `G ∈ SO₀(1,2)`.
  `exists_isProj`: it exists if the lifted holonomies are conjugate; `IsProj.hasHolonomy`: it carries the lifted holonomies.
  `Cov A Z b E D`: a covering of the circle with its developing map, `isProj_of_cov`, `IsProj.cov`.
* `exists_collarIso`: **the collar**. Between two circles of the same sign, a projective isomorphism is the restriction of an isomorphism of
  neighbourhoods, which matches the discs, the circles and the outsides.
* `HasCollar`, `IsLightDisc.exists_closedBall`, `exists_discHomeo`: the closed discs are closed balls; a homeomorphism of the circles extends.
* `exists_replace`: **the map of a disc**, an open homeomorphism which is a homeomorphism of the closed discs and an isomorphism outside.
* `splice`, `splice_isIso_left`, `splice_isIso_right`: two structures on two open parts of one space, equal on the overlap.

## The proof

*The collar.* Near a point `z` of the circle a projective map is one element `G` of `SO₀(1,2)`, which extends it to a neighbourhood of `z`. At a
common point of the circle two of these extensions have the same germ, since `G` is determined by its action on an arc of `∂ℍ²`
(`GX.HypExpDisc.lorentz_eq_of_arc`). So they glue (`GX.AnnulusCollar.exists_homeo_of_germs`).
*No quotient.* The new surface has the space of the old one. The disc `H` is sent onto the old disc `H'` by a homeomorphism which is no isometry;
it is continued outside by the collar, where it is one; then the structure of `H` is carried by it.

## Hypothesis checklist

| dossier | here |
|---|---|
| « a complete hyperbolic metric which has `a` named cone points of angles `θ_i`, no cusp, and a circle at infinity » (S2) | ⚠ read: `IsLightDisc`, a region of a HS-surface with a collar of its circle. No cusp: the frontier is the circle |
| « projective isomorphism » | ✓ `IsProj`; the same as `GX.EndsProjective.IsProjIso` where that one is defined, `GX.ScatterGlue.isProj_iff_isProjIso` |

## SCOPE (disclosed)

* **(a) The collar is part of the datum.** That an open disc with a complete hyperbolic metric and a circle at infinity is a region of a HS-surface
  in this sense is not proved here. By hand it is true, and the collar is no restriction: outside the shortest loop around the cone points the disc is
  made of half-strips and sectors of `ℍ²`, which continue across `∂ℍ²` (`campaign/T-gx-scatter-glue/AUDIT-1.json`, `lecture`).
* **(b)** The surface around `H` need not be compact, nor causal; nothing is asked of its other regions.
* **(c)** The homeomorphism of the closed discs comes from `GX.CollaredDisc.exists_homeo_extending`; it is not explicit.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.ThierryLiteralSphere`, `GX.BBS.ClosedDiscs`.
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups

namespace GX.ScatterGlue

open GX.AnnulusFullTurn (regSet regSetHomeo)
open GX.EndsProjective (HasHolonomy IsProjectiveEnds)

/-! ## 1. Two structures on one space -/

section Splice

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {A : SingularHSStructure X} {A' : SingularHSStructure S}
  {F : OpenPartialHomeomorph X S} {V : Set S}

/-- `F` restricted to the points which go to `V`. -/
def cut (F : OpenPartialHomeomorph X S) {V : Set S} (hV : IsOpen V) : OpenPartialHomeomorph X S :=
  F.trans (OpenPartialHomeomorph.ofSet V hV)

theorem mem_cut (hV : IsOpen V) {x : X} : x ∈ (cut F hV).source ↔ x ∈ F.source ∧ F x ∈ V := by
  rw [cut, OpenPartialHomeomorph.trans_source]; rfl

theorem cut_apply (hV : IsOpen V) (x : X) : cut F hV x = F x := rfl

/-- **The splice**: on `S`, the structure of `X` carried by `F`, and the structure `A'` on the open `V`. -/
def splice (A : SingularHSStructure X) (A' : SingularHSStructure S) (F : OpenPartialHomeomorph X S) (hV : IsOpen V)
    (hc : F.target ∪ V = univ) (hi : A.IsIso A' (cut F hV)) : SingularHSStructure S where
  sing := F '' (F.source ∩ A.sing) ∪ (V ∩ A'.sing)
  atlas := {c | ∃ e ∈ A.atlas, c = F.symm.trans e} ∪ {c | ∃ e' ∈ A'.atlas, c = e'.restrOpen V hV}
  compatible := by
    -- the change from the first kind to the second one
    have key : ∀ e ∈ A.atlas, ∀ e' ∈ A'.atlas, ∀ y ∈ (F.symm.trans e).source ∩ (e'.restrOpen V hV).source,
        ∃ g : Causal.Flat.lorentz 2, ∀ᶠ z in 𝓝 y, (e'.restrOpen V hV) z = g • (F.symm.trans e) z := by
      rintro e he e' he' y ⟨h1, h2⟩
      rw [OpenPartialHomeomorph.trans_source] at h1
      have hy : y ∈ F.target := h1.1
      have hx : F.symm y ∈ F.source := F.map_target hy
      have hxe : F.symm y ∈ e.source := h1.2
      have hxc : F.symm y ∈ (cut F hV).source := (mem_cut hV).2 ⟨hx, by rw [F.right_inv hy]; exact h2.2⟩
      obtain ⟨g, hg⟩ := hi.2 _ hxc (AnnulusCollar.notMem_sing (A := A.toChart) he hxe) e he hxe e' he'
        (by rw [cut_apply, F.right_inv hy]; exact h2.1)
      refine ⟨g, ?_⟩
      filter_upwards [(F.continuousAt_symm hy).eventually hg, F.open_target.mem_nhds hy] with z h3 h4
      rw [cut_apply, F.right_inv h4] at h3
      exact h3
    rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) _ (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩)
    · refine symm_trans_mem_gxGroupoid fun y hy => ?_
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source] at hy
      obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hy.1.2 hy.2.2
      exact ⟨g, (F.continuousAt_symm hy.1.1).eventually hg⟩
    · exact symm_trans_mem_gxGroupoid (key e he e' he')
    · refine symm_trans_mem_gxGroupoid fun y hy => ?_
      obtain ⟨g, hg⟩ := key e' he' e he y hy.symm
      refine ⟨g⁻¹, ?_⟩
      filter_upwards [hg] with z hz
      rw [hz, inv_smul_smul]
    · refine symm_trans_mem_gxGroupoid fun y hy => ?_
      exact eventually_smul_eq_of_mem_gxGroupoid (A'.compatible e he e' he') hy.1.1 hy.2.1
  support_eq := by
    ext y
    rw [mem_support, mem_compl_iff]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩, hy⟩
      · rw [OpenPartialHomeomorph.trans_source] at hy
        have hyt : y ∈ F.target := hy.1
        have hns := AnnulusCollar.notMem_sing (A := A.toChart) he hy.2
        rintro (⟨x, ⟨hx, hxs⟩, rfl⟩ | ⟨h1, h2⟩)
        · rw [F.left_inv hx] at hns; exact hns hxs
        · refine hns ((hi.1 (F.symm y) ((mem_cut hV).2 ⟨F.map_target hyt, by rwa [F.right_inv hyt]⟩)).1 ?_)
          rw [cut_apply, F.right_inv hyt]; exact h2
      · have hns := AnnulusCollar.notMem_sing (A := A'.toChart) he hy.1
        rintro (⟨x, ⟨hx, hxs⟩, rfl⟩ | ⟨h1, h2⟩)
        · exact hns ((hi.1 x ((mem_cut hV).2 ⟨hx, hy.2⟩)).2 hxs)
        · exact hns h2
    · intro hy
      rcases (hc ▸ mem_univ y : y ∈ F.target ∪ V) with h | h
      · obtain ⟨e, he, hxe⟩ := A.exists_chart (x := F.symm y) fun hs =>
          hy (Or.inl ⟨_, ⟨F.map_target h, hs⟩, F.right_inv h⟩)
        exact ⟨_, Or.inl ⟨e, he, rfl⟩, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨h, hxe⟩⟩
      · obtain ⟨e, he, hxe⟩ := A'.exists_chart (x := y) fun hs => hy (Or.inr ⟨h, hs⟩)
        exact ⟨_, Or.inr ⟨e, he, rfl⟩, ⟨hxe, h⟩⟩

variable {hV : IsOpen V} {hc : F.target ∪ V = univ} {hi : A.IsIso A' (cut F hV)}

/-- `F` is an isomorphism from `X` to the splice. -/
theorem splice_isIso_left : A.IsIso (splice A A' F hV hc hi) F := by
  refine ⟨fun x hx => ⟨?_, fun h => Or.inl ⟨x, ⟨hx, h⟩, rfl⟩⟩, fun x hx hxs e he hxe c hcA hxc => ?_⟩
  · rintro (⟨x', ⟨hx', h⟩, hxx⟩ | ⟨h1, h2⟩)
    · rwa [← F.injOn hx' hx hxx]
    · exact (hi.1 x ((mem_cut hV).2 ⟨hx, h1⟩)).1 h2
  · have h0 : F.symm.trans e ∈ (splice A A' F hV hc hi).atlas := Or.inl ⟨e, he, rfl⟩
    have h1 : F x ∈ (F.symm.trans e).source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨F.map_source hx, by show F.symm (F x) ∈ e.source; rw [F.left_inv hx]; exact hxe⟩
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid ((splice A A' F hV hc hi).compatible _ h0 c hcA) h1 hxc
    refine ⟨g, ?_⟩
    filter_upwards [(F.continuousAt hx).eventually hg, F.open_source.mem_nhds hx] with y h2 h3
    rw [h2]
    show g • e (F.symm (F y)) = _
    rw [F.left_inv h3]

/-- The identity of `V` is an isomorphism from `A'` to the splice. -/
theorem splice_isIso_right : A'.IsIso (splice A A' F hV hc hi) (OpenPartialHomeomorph.ofSet V hV) := by
  refine ⟨fun x hx => ⟨?_, fun h => Or.inr ⟨hx, h⟩⟩, fun x hx hxs e he hxe c hcA hxc => ?_⟩
  · rintro (⟨x', ⟨hx', h⟩, hxx⟩ | ⟨h1, h2⟩)
    · have hxx' : F x' = x := hxx
      subst hxx'
      exact (hi.1 x' ((mem_cut hV).2 ⟨hx', hx⟩)).2 h
    · exact h2
  · exact eventually_smul_eq_of_mem_gxGroupoid
      ((splice A A' F hV hc hi).compatible _ (Or.inr ⟨e, he, rfl⟩) c hcA) ⟨hxe, hx⟩ hxc

end Splice

/-! ## 2. Light discs, and projective maps of circles of light -/

open GX.HypExpDisc (bdPt continuous_bdPt bdPt_mem lorentz_eq_of_arc)
open GX.AnnulusFullTurn (IsDev)

/-- `σ` if the signs are equal, `−σ` if not. -/
def sg (b b' : Bool) (σ : HS 2) : HS 2 := if b = b' then σ else -σ

theorem sg_self (b : Bool) (σ : HS 2) : sg b b σ = σ := if_pos rfl

theorem sg_smul (b b' : Bool) (G : Causal.Flat.lorentz 2) (σ : HS 2) : sg b b' (G • σ) = G • sg b b' σ := by
  unfold sg; split_ifs
  · rfl
  · rw [hs_smul_neg]

theorem bdPt_sg (b b' : Bool) (x : ℝ) : bdPt b' x = sg b b' (bdPt b x) := by
  cases b <;> cases b' <;> simp only [sg, if_true, if_false, reduceCtorEq]
  · show (rp1ToBdPlus _ : HS 2) = -(rp1ToBdMinus _ : HS 2)
    show _ = -(-(rp1ToBdPlus _ : HS 2))
    rw [neg_neg]
  · rfl

section Disc

variable {X : Type*} [TopologicalSpace X] {A : SingularHSStructure X} {H Z : Set X} {b : Bool}

/-- **A disc with its circle of light**, of sign `b` (`false` past, `true` future): `H` is a hyperbolic region of a
singular HS-surface `X`, an open disc, its closure is compact, its frontier `Z` is a circle without singular point.
The singular points of `H` are free: particles of any angle. -/
structure IsLightDisc (A : SingularHSStructure X) (H Z : Set X) (b : Bool) : Prop where
  surface : IsSingularHSSurface X A
  region : H ∈ A.hypRegions b
  disc : IsOpenDisk H
  compact : IsCompact (closure H)
  frontier : frontier H = Z
  circle : IsCircle Z
  regular : ∀ z ∈ Z, z ∉ A.sing

namespace IsLightDisc

variable (h : IsLightDisc A H Z b)
include h

theorem subset_photon : Z ⊆ A.photonPart :=
  h.frontier ▸ RegionFrontier.IsRegion.frontier_subset h.surface (Or.inr ⟨b, h.region⟩)

theorem nonempty : Z.Nonempty := by
  obtain ⟨φ⟩ := h.circle
  exact ⟨_, (φ.symm 1).2⟩

theorem isConnected : IsConnected Z := by
  obtain ⟨φ⟩ := h.circle
  haveI : ConnectedSpace Z := φ.symm.surjective.connectedSpace φ.symm.continuous
  exact isConnected_iff_connectedSpace.2 inferInstance

theorem isCompact : IsCompact Z := by
  obtain ⟨φ⟩ := h.circle
  haveI := φ.symm.compactSpace
  exact isCompact_iff_compactSpace.2 inferInstance

/-- The two sides of the circle. -/
theorem exists_sides : ∃ D, PhotonSides.Sides A Z b D H := by
  obtain ⟨b', D, H', hS⟩ := PhotonSides.sides_of_isPreconnected h.surface h.isConnected.isPreconnected h.nonempty h.subset_photon
    (fun x hx => AnnulusFullTurn.not_highDegree (h.regular x hx))
    fun x hx => HypDegreeLightlike.nonisolated_of_circle h.subset_photon h.circle hx
  obtain ⟨z, hz⟩ := h.nonempty
  obtain ⟨rfl, rfl⟩ := hS.hyp_unique b H h.region ⟨z, hz, frontier_subset_closure (h.frontier ▸ hz)⟩
  exact ⟨D, hS⟩

theorem subset_bd : Z ⊆ A.regPiece (bdPiece b) := fun z hz => by
  obtain ⟨D, hS⟩ := h.exists_sides
  exact (hS.sign hz).resolve_right fun hs => h.regular z hz (SingularHSStructure.singPiece_subset_sing _ hs)

/-- Near the circle: no singular point; a hyperbolic point is in `H`, a photon is in `Z`. -/
theorem exists_collar : ∃ W, IsOpen W ∧ Z ⊆ W ∧ (∀ x ∈ W, x ∉ A.sing) ∧ (∀ x ∈ W, ∀ b', x ∈ A.hypPart b' → x ∈ H) ∧
    ∀ x ∈ W, x ∈ A.photonPart → x ∈ Z := by
  obtain ⟨D, hS⟩ := h.exists_sides
  obtain ⟨W, hW, hZW, -, hWH⟩ := hS.collar
  have hWh : ∀ x ∈ W, ∀ b', x ∈ A.hypPart b' → x ∈ H := fun x hx b' hb' =>
    hWH ⟨hx, PhotonSides.hypPart_subset_hypAll b' hb'⟩
  refine ⟨W ∩ A.singᶜ, hW.inter A.isOpen_compl_sing, fun z hz => ⟨hZW hz, h.regular z hz⟩, fun x hx => hx.2,
    fun x hx => hWh x hx.1, fun x hx hxP => ?_⟩
  -- a regular photon is a limit of hyperbolic points
  obtain ⟨e, he, hxe⟩ := A.exists_chart hx.2
  have hcl : x ∈ closure H := by
    have h1 : ∃ b', e x ∈ closure (HS.piece 2 (hypPiece b')) := by
      rcases (SingularHSStructure.mem_photonPart_iff_of_notMem_sing hx.2).1 hxP e he hxe with h1 | h1
      · exact ⟨true, by rw [HypExpDisc.closure_hyp]; exact Or.inr h1⟩
      · exact ⟨false, by rw [HypExpDisc.closure_hyp]; exact Or.inr h1⟩
    obtain ⟨b', h1⟩ := h1
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    have h2 : e '' (interior V ∩ W ∩ e.source) ∈ 𝓝 (e x) :=
      (e.isOpen_image_of_subset_source ((isOpen_interior.inter hW).inter e.open_source) inter_subset_right).mem_nhds
        ⟨x, ⟨⟨mem_interior_iff_mem_nhds.2 hV, hx.1⟩, hxe⟩, rfl⟩
    obtain ⟨_, ⟨y, ⟨⟨hy1, hy2⟩, hy3⟩, rfl⟩, hy4⟩ := mem_closure_iff_nhds.1 h1 _ h2
    exact ⟨y, interior_subset hy1, hWh y hy2 b' (Or.inl ⟨e, he, hy3, hy4⟩)⟩
  rw [← h.frontier]
  exact RegionFrontier.IsRegion.subset_frontier h.surface (Or.inr ⟨b, h.region⟩) (singleton_subset_iff.2 hxP)
    (singleton_subset_iff.2 hcl) rfl

/-- **The circle is a circle of photons of record.** -/
theorem isPhotonCircle : letI := A.regChartedSpace; haveI := A.hasGroupoid_reg; IsPhotonCircle (regSet A Z) := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  obtain ⟨W, hW, hZW, -, -, hWP⟩ := h.exists_collar
  refine ⟨fun x hx => (A.mem_photonPart_iff_isPhoton x).1 (h.subset_photon hx), fun x hx => ?_, ?_⟩
  · filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hW.mem_nhds (hZW hx))] with y hy hyP
    exact hWP y hy ((A.mem_photonPart_iff_isPhoton y).2 hyP)
  · obtain ⟨φ⟩ := h.circle
    exact ⟨(regSetHomeo h.regular).trans φ⟩

end IsLightDisc

/-- **A covering of the circle `Z` with its developing map**: `E : ℝ → Z` of period `1`, `D : ℝ → ℝP̃¹ = ℝ`, read in the charts
of `A`: `e (E a') = G • bdPt b (D a')` near each `a`, `G ∈ SO₀(1,2)`. -/
structure Cov (A : SingularHSStructure X) (Z : Set X) (b : Bool) (E : ℝ → Z) (D : ℝ → ℝ) : Prop where
  cover : IsPeriodicCover E
  cont : Continuous D
  isOpenMap : IsOpenMap D
  reads : ∀ e ∈ A.atlas, ∀ a, (E a : X) ∈ e.source → ∃ G : Causal.Flat.lorentz 2, ∀ᶠ a' in 𝓝 a, e (E a') = G • bdPt b (D a')

theorem cov_iff_isDev (h : IsLightDisc A H Z b) {E : ℝ → Z} {D : ℝ → ℝ} :
    Cov A Z b E D ↔ IsDev A Z ((regSetHomeo h.regular).symm ∘ E) D := by
  constructor
  · intro hc
    exact (AnnulusFullTurn.isDev_iff h.isPhotonCircle h.subset_bd).2
      ⟨EndsProjective.isPeriodicCover_homeomorph_comp _ hc.cover, hc.cont, fun e he a ha => hc.reads e he a ha⟩
  · intro hd
    obtain ⟨h1, h2, h3⟩ := (AnnulusFullTurn.isDev_iff h.isPhotonCircle h.subset_bd).1 hd
    refine ⟨(EndsProjective.isPeriodicCover_comp_iff _).1 h1, h2, AnnulusFullTurn.isOpenMap_of_isDev hd, fun e he a ha => h3 e he a ha⟩

end Disc

section Proj

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : SingularHSStructure X} {A' : SingularHSStructure Y} {Z : Set X} {Z' : Set Y} {b b' : Bool}

/-- **A projective isomorphism of two circles of light** `Z`, `Z'` of signs `b`, `b'`: a homeomorphism read in the charts, near
each point, by one element `G` of `SO₀(1,2)`, which acts on `∂ℍ²±` by projective maps: `e' (h y) = ± G • e y`, with the sign `−`
if the signs are different (`∂ℍ²₊` and `∂ℍ²₋` are identified by the antipodal map, each of them is `ℝP¹`). Such an `h` keeps the sense in which the
developed point of `ℝP¹` increases: on a sphere the two circles are run in the same sense around the annulus, not as the boundaries of their discs. -/
def IsProj (A : SingularHSStructure X) (A' : SingularHSStructure Y) (b b' : Bool) (h : Z ≃ₜ Z') : Prop :=
  ∀ z : Z, ∀ e ∈ A.atlas, (z : X) ∈ e.source → ∀ e' ∈ A'.atlas, (h z : Y) ∈ e'.source →
    ∃ G : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 z, e' (h y) = sg b b' (G • e y)

variable {h : Z ≃ₜ Z'} {E : ℝ → Z} {D : ℝ → ℝ}

/-- A projective map carries a developing pair, with the same `D`. -/
theorem IsProj.cov (hh : IsProj A A' b b' h) (hc : Cov A Z b E D) (hns : ∀ z ∈ Z, z ∉ A.sing) : Cov A' Z' b' (h ∘ E) D := by
  refine ⟨EndsProjective.isPeriodicCover_homeomorph_comp h hc.cover, hc.cont, hc.isOpenMap, fun e' he' a ha => ?_⟩
  obtain ⟨e, he, hae⟩ := A.exists_chart (hns (E a) (E a).2)
  obtain ⟨G, hG⟩ := hc.reads e he a hae
  obtain ⟨G', hG'⟩ := hh (E a) e he hae e' he' ha
  refine ⟨G' * G, ?_⟩
  filter_upwards [hG, hc.cover.isCoveringMap.continuous.continuousAt.eventually hG'] with a' h1 h2
  rw [Function.comp_apply, h2, h1, bdPt_sg b b', ← sg_smul, mul_smul]

/-- And a homeomorphism which does so for one pair is projective. -/
theorem isProj_of_cov (hc : Cov A Z b E D) (hc' : Cov A' Z' b' (h ∘ E) D) : IsProj A A' b b' h := fun z e he hze e' he' hze' => by
  obtain ⟨a, rfl⟩ := hc.cover.surjective z
  obtain ⟨G, hG⟩ := hc.reads e he a hze
  obtain ⟨G', hG'⟩ := hc'.reads e' he' a hze'
  refine ⟨G' * G⁻¹, mem_of_superset (hc.cover.isCoveringMap.isOpenMap.image_mem_nhds (inter_mem hG hG')) ?_⟩
  rintro _ ⟨a', ⟨h1, h2⟩, rfl⟩
  have h1 : e (E a') = G • bdPt b (D a') := h1
  have h2 : e' (h (E a')) = G' • bdPt b' (D a') := h2
  show e' (h (E a')) = sg b b' ((G' * G⁻¹) • e (E a'))
  rw [h1, h2, mul_smul, inv_smul_smul, sg_smul, ← bdPt_sg]

variable {H : Set X} {H' : Set Y}

/-- **Circles with conjugate lifted holonomies have a projective isomorphism.** -/
theorem exists_isProj (hZ : IsLightDisc A H Z b) (hZ' : IsLightDisc A' H' Z' b') {f f' : GTilde} (hf : HasHolonomy A Z f)
    (hf' : HasHolonomy A' Z' f') (hc : ∃ g : GTilde, f' = g * f * g⁻¹) : ∃ h : Z ≃ₜ Z', IsProj A A' b b' h := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  letI := A'.regChartedSpace
  haveI := A'.hasGroupoid_reg
  obtain ⟨hC, hf⟩ := hf
  obtain ⟨hC', hf'⟩ := hf'
  letI := hC.rp1ChartedSpace
  haveI := hC.rp1_hasGroupoid
  letI := hC'.rp1ChartedSpace
  haveI := hC'.rp1_hasGroupoid
  obtain ⟨φ, hφ⟩ := exists_rp1Iso_of_conj hf hf' hc
  obtain ⟨E, D, h1, -⟩ := AnnulusFullTurn.exists_isDevPair_of_holonomy hf
  let h : Z ≃ₜ Z' := (regSetHomeo hZ.regular).symm.trans (φ.trans (regSetHomeo hZ'.regular))
  have h2 : Cov A Z b (regSetHomeo hZ.regular ∘ E) D := (cov_iff_isDev hZ).2 ⟨hC, h1⟩
  refine ⟨h, isProj_of_cov h2 ((cov_iff_isDev hZ').2 ⟨hC', ?_⟩)⟩
  exact ⟨EndsProjective.isPeriodicCover_homeomorph_comp φ h1.1, h1.2.1, h1.2.2.comp_rp1Iso hφ h1.1.isCoveringMap.continuous⟩

/-- **A projective isomorphism carries the lifted holonomies.** -/
theorem IsProj.hasHolonomy (hZ : IsLightDisc A H Z b) (hZ' : IsLightDisc A' H' Z' b') (hh : IsProj A A' b b' h) {f : GTilde} :
    HasHolonomy A Z f → HasHolonomy A' Z' f := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  letI := A'.regChartedSpace
  haveI := A'.hasGroupoid_reg
  rintro ⟨hC, E, D, h1, h2, h3, h4, h5⟩
  letI := hC.rp1ChartedSpace
  haveI := hC.rp1_hasGroupoid
  have hc : Cov A Z b (regSetHomeo hZ.regular ∘ E) D := (cov_iff_isDev hZ).2 ⟨hC, h1, h2, h4⟩
  obtain ⟨hC', k1, k2, k3⟩ := (cov_iff_isDev hZ').1 (hh.cov hc hZ.regular)
  exact ⟨hC', _, D, k1, h2, h3, k3, h5⟩

end Proj

/-! ### The parts of a surface are carried by an isomorphism -/

section Parts

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : SingularHSStructure X} {B : SingularHSStructure Y}
  {φ : OpenPartialHomeomorph X Y}

theorem hypPart_iff (hφ : A.IsIso B φ) {x : X} (hx : x ∈ φ.source) (b : Bool) : φ x ∈ B.hypPart b ↔ x ∈ A.hypPart b :=
  or_congr (AnnulusCollar.mem_regPiece_iff_of_isIso hφ hx _) (ConeRecut.singPiece_iff_of_isIso hφ hx _)

theorem dsPart_iff (hφ : A.IsIso B φ) {x : X} (hx : x ∈ φ.source) : φ x ∈ B.dsPart ↔ x ∈ A.dsPart :=
  or_congr (AnnulusCollar.mem_regPiece_iff_of_isIso hφ hx _) (ConeRecut.singPiece_iff_of_isIso hφ hx _)

theorem photonPart_iff (hφ : A.IsIso B φ) {x : X} (hx : x ∈ φ.source) : φ x ∈ B.photonPart ↔ x ∈ A.photonPart :=
  not_congr (or_congr (or_congr (hypPart_iff hφ hx true) (hypPart_iff hφ hx false)) (dsPart_iff hφ hx))

end Parts

/-! ## 3. The collar: a projective map extends to an isomorphism of neighbourhoods -/

section Collar

/-- A compact part of a surface has an open neighbourhood which is a paracompact space. -/
theorem exists_paracompact_nhds {X : Type*} [TopologicalSpace X] (hX : IsTopologicalSurface X) {K : Set X} (hK : IsCompact K) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ ParacompactSpace O := by
  haveI := hX.t2Space
  choose e he using hX.exists_chart
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => (e x).source) fun x _ => (e x).open_source.mem_nhds (he x)
  have hO : IsOpen (⋃ x ∈ t, (e x).source) := isOpen_biUnion fun x _ => (e x).open_source
  refine ⟨_, hO, ht, ?_⟩
  have h1 : ∀ x, IsSigmaCompact (e x).source := fun x => by
    haveI : LocallyCompactSpace (e x).target := (e x).open_target.locallyCompactSpace
    haveI : SigmaCompactSpace (e x).target := inferInstance
    exact isSigmaCompact_iff_sigmaCompactSpace.2 (e x).toHomeomorphSourceTarget.isClosedEmbedding.sigmaCompactSpace
  have h2 : IsSigmaCompact (⋃ x ∈ t, (e x).source) := by
    have : (⋃ x ∈ t, (e x).source) = ⋃ x : t, (e x).source := by rw [iUnion_subtype]
    rw [this]; exact isSigmaCompact_iUnion _ fun x => h1 x
  haveI := isSigmaCompact_iff_sigmaCompactSpace.1 h2
  haveI : LocallyCompactSpace (⋃ x ∈ t, (e x).source : Set X) := ⟨fun ⟨x, hx⟩ n hn => by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
    haveI : LocallyCompactSpace (e y).target := (e y).open_target.locallyCompactSpace
    haveI : LocallyCompactSpace (e y).source := (e y).toHomeomorphSourceTarget.isClosedEmbedding.locallyCompactSpace
    let j : (e y).source → (⋃ x ∈ t, (e x).source : Set X) := inclusion (subset_biUnion_of_mem (u := fun x => (e x).source) hy)
    have hj : IsOpenEmbedding j := ⟨.inclusion _, by
      rw [range_inclusion]; exact (e y).open_source.preimage continuous_subtype_val⟩
    obtain ⟨m, hm, hmn, hmc⟩ := local_compact_nhds (hj.continuous.continuousAt.preimage_mem_nhds (x := ⟨x, hxy⟩) hn)
    exact ⟨j '' m, hj.isOpenMap.image_mem_nhds hm, image_subset_iff.2 hmn, hmc.image hj.continuous⟩⟩
  infer_instance

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {A : SingularHSStructure X} {A' : SingularHSStructure S} {H Z : Set X} {H' Z' : Set S}
  {b : Bool} {k : Z ≃ₜ Z'} {E : ℝ → Z} {D : ℝ → ℝ}

/-- **The collar.** A projective isomorphism `k` between two circles of light of the same sign is the restriction of an isomorphism
`Θ` between neighbourhoods, which matches the discs, the circles and the outsides. The reason: an element of `SO₀(1,2)` is
determined by its action on an arc of `∂ℍ²`, so the germs along the circle agree. -/
theorem exists_collarIso (hZ : IsLightDisc A H Z b) (hZ' : IsLightDisc A' H' Z' b) (hc : Cov A Z b E D) (hc' : Cov A' Z' b (k ∘ E) D) :
    ∃ Θ : OpenPartialHomeomorph X S, Z ⊆ Θ.source ∧ Z' ⊆ Θ.target ∧ (∀ z : Z, Θ z = k z) ∧ A.IsIso A' Θ ∧ (∀ x ∈ Θ.source, x ∉ A.sing) ∧
      (∀ x ∈ Θ.source, Θ x ∈ H' ↔ x ∈ H) ∧ ∀ x ∈ Θ.source, Θ x ∈ Z' ↔ x ∈ Z := by
  haveI := hZ.surface.1.t2Space
  haveI := hZ'.surface.1.t2Space
  have hread := isProj_of_cov hc hc'
  -- the local extensions
  have ex : ∀ p : Z, ∃ ψ : OpenPartialHomeomorph X S, (p : X) ∈ ψ.source ∧ A.IsIso A' ψ ∧ ∀ q : Z, (q : X) ∈ ψ.source → ψ q = k q := fun p => by
    obtain ⟨e, he, hpe⟩ := A.exists_chart (hZ.regular p p.2)
    obtain ⟨e', he', hpe'⟩ := A'.exists_chart (hZ'.regular (k p) (k p).2)
    obtain ⟨g, hg⟩ := hread p e he hpe e' he' hpe'
    simp only [sg_self] at hg
    have h1 := hg.and ((continuous_subtype_val.comp k.continuous).continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hpe'))
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 h1
    have h2 : A.IsIso A' ((e.trans (Homeomorph.smul g).toOpenPartialHomeomorph).trans e'.symm) :=
      AnnulusCollar.isIso_of_chart (A := A.toChart) (A' := A'.toChart) he he' g
    set ψ₀ := (e.trans (Homeomorph.smul g).toOpenPartialHomeomorph).trans e'.symm
    have h3 : (p : X) ∈ ψ₀.source := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
      refine ⟨⟨hpe, trivial⟩, ?_⟩
      show g • e p ∈ e'.target
      rw [← hg.self_of_nhds]; exact e'.map_source hpe'
    refine ⟨ψ₀.restrOpen V hVo, ⟨h3, hpV⟩, ⟨fun x hx => h2.1 x hx.1, fun x hx => h2.2 x hx.1⟩, fun q hq => ?_⟩
    obtain ⟨h4, h5⟩ := hV q hq.2 q rfl
    show e'.symm (g • e q) = k q
    rw [← h4]; exact e'.left_inv h5
  choose ψ h1 h2 h3 using ex
  -- two of them have the same germ at each point of the circle
  have hgerm : ∀ p q : Z, (q : X) ∈ (ψ p).source → ψ p =ᶠ[𝓝 (q : X)] ψ q := fun p q hq => by
    have hqs := hZ.regular q q.2
    have hkq := h3 p q hq
    have hkq' := h3 q q (h1 q)
    obtain ⟨e, he, hqe⟩ := A.exists_chart hqs
    obtain ⟨e', he', hqe'⟩ := A'.exists_chart (hZ'.regular (k q) (k q).2)
    obtain ⟨g, hg⟩ := (h2 p).2 q hq hqs e he hqe e' he' (by rw [hkq]; exact hqe')
    obtain ⟨g', hg'⟩ := (h2 q).2 q (h1 q) hqs e he hqe e' he' (by rw [hkq']; exact hqe')
    obtain ⟨a, rfl⟩ := hc.cover.surjective q
    obtain ⟨G, hG⟩ := hc.reads e he a hqe
    have hE : Continuous fun a' => (E a' : X) := continuous_subtype_val.comp hc.cover.isCoveringMap.continuous
    have hgg : g * G = g' * G := lorentz_eq_of_arc (b := b) (a := a) hc.isOpenMap (by
      filter_upwards [hG, hE.continuousAt.eventually hg, hE.continuousAt.eventually hg',
        hE.continuousAt.preimage_mem_nhds ((ψ p).open_source.mem_nhds hq),
        hE.continuousAt.preimage_mem_nhds ((ψ (E a)).open_source.mem_nhds (h1 _))] with a' l1 l2 l3 l4 l5
      rw [mul_smul, mul_smul, ← l1, ← l2, ← l3, h3 p (E a') l4, h3 (E a) (E a') l5])
    obtain rfl : g = g' := mul_right_cancel hgg
    filter_upwards [hg, hg', ((ψ p).continuousAt hq).preimage_mem_nhds (e'.open_source.mem_nhds (by rw [hkq]; exact hqe')),
      ((ψ (E a)).continuousAt (h1 _)).preimage_mem_nhds (e'.open_source.mem_nhds (by rw [hkq']; exact hqe'))] with y l1 l2 l3 l4
    exact e'.injOn l3 l4 (l1.trans l2.symm)
  obtain ⟨O, hO, hZO, hOp⟩ := exists_paracompact_nhds hZ.surface.1 hZ.isCompact
  obtain ⟨O', hO', hZO', hOp'⟩ := exists_paracompact_nhds hZ'.surface.1 hZ'.isCompact
  obtain ⟨Θ, k1, -, -, k2, k3⟩ := AnnulusCollar.exists_homeo_of_germs hO hO' hZO (hZ.isCompact.isClosed.preimage continuous_subtype_val) hZO'
    (hZ'.isCompact.isClosed.preimage continuous_subtype_val) hZ.nonempty k h1 (fun p => h3 p p (h1 p)) hgerm
  have hΘ : A.IsIso A' Θ := ⟨fun x hx => by
    obtain ⟨p, l1, l2⟩ := k3 x hx
    rw [l2.self_of_nhds]; exact (h2 p).1 x l1, fun x hx hxs e he hxe e' he' hxe' => by
    obtain ⟨p, l1, l2⟩ := k3 x hx
    rw [l2.self_of_nhds] at hxe'
    obtain ⟨g, hg⟩ := (h2 p).2 x l1 hxs e he hxe e' he' hxe'
    refine ⟨g, ?_⟩
    filter_upwards [hg, l2] with y l3 l4
    rw [l4]; exact l3⟩
  -- shrink to the collars of the two circles
  obtain ⟨W, hW, hZW, w1, w2, w3⟩ := hZ.exists_collar
  obtain ⟨W', hW', hZW', w1', w2', w3'⟩ := hZ'.exists_collar
  have hN : IsOpen (W ∩ (Θ.source ∩ Θ ⁻¹' W')) := hW.inter (Θ.isOpen_inter_preimage hW')
  have hsrc : ∀ x, x ∈ (Θ.restrOpen _ hN).source ↔ x ∈ Θ.source ∧ x ∈ W ∧ Θ x ∈ W' := fun x =>
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, h.1, h.2.2⟩⟩
  have hZs : Z ⊆ (Θ.restrOpen _ hN).source := fun z hz => (hsrc z).2 ⟨k1 hz, hZW hz, by
    rw [k2 ⟨z, hz⟩]; exact hZW' (k _).2⟩
  refine ⟨Θ.restrOpen _ hN, hZs, fun y hy => ?_, k2, ⟨fun x hx => hΘ.1 x hx.1, fun x hx => hΘ.2 x hx.1⟩, fun x hx => w1 x hx.2.1,
    fun x hx => ?_, fun x hx => ?_⟩
  · have h4 : (Θ.restrOpen _ hN) (k.symm ⟨y, hy⟩) = y := by
      show Θ _ = y
      rw [k2, k.apply_symm_apply]
    rw [← h4]; exact (Θ.restrOpen _ hN).map_source (hZs (k.symm _).2)
  · obtain ⟨l1, l2, l3⟩ := (hsrc x).1 hx
    show Θ x ∈ H' ↔ _
    constructor
    · intro hy
      have hy' : Θ x ∈ A'.hypPart b := PhotonSides.hypRegions_subset hZ'.region hy
      exact w2 x l2 b ((hypPart_iff hΘ l1 b).1 hy')
    · intro hy
      exact w2' _ l3 b ((hypPart_iff hΘ l1 b).2 (PhotonSides.hypRegions_subset hZ.region hy))
  · obtain ⟨l1, l2, l3⟩ := (hsrc x).1 hx
    show Θ x ∈ Z' ↔ _
    constructor
    · intro hy
      exact w3 x l2 ((photonPart_iff hΘ l1).1 (hZ'.subset_photon hy))
    · intro hy
      exact w3' _ l3 ((photonPart_iff hΘ l1).2 (hZ.subset_photon hy))

end Collar

/-! ## 4. The closed discs -/

section Closed

open GX.CollaredDisc (o)
open Metric (closedBall)

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {A : SingularHSStructure X} {A' : SingularHSStructure S} {H Z : Set X} {H' Z' : Set S}
  {b : Bool}

/-- The circle has a collar in the closed disc. -/
def HasCollar (H Z : Set X) : Prop := ∃ c : Circle × Ico (0 : ℝ) 1 → closure H, IsOpenEmbedding c ∧ ∀ x : closure H, (∃ u, c (u, o) = x) ↔ (x : X) ∈ Z

theorem IsLightDisc.mem_closure (h : IsLightDisc A H Z b) {x : X} : x ∈ closure H ↔ x ∈ H ∨ x ∈ Z := by
  rw [closure_eq_self_union_frontier, h.frontier]; rfl

theorem IsLightDisc.disjoint (h : IsLightDisc A H Z b) {x : X} (hx : x ∈ H) : x ∉ Z := fun hz => by
  rw [← h.frontier, h.disc.1.frontier_eq] at hz; exact hz.2 hx

/-- The collar is carried by an isomorphism of neighbourhoods of the circles. -/
theorem HasCollar.pull (hZ : IsLightDisc A H Z b) (hZ' : IsLightDisc A' H' Z' b) (hc : HasCollar H' Z') {Θ : OpenPartialHomeomorph X S}
    (h1 : Z ⊆ Θ.source) (h2 : Z' ⊆ Θ.target) (h3 : ∀ x ∈ Θ.source, Θ x ∈ H' ↔ x ∈ H) (h4 : ∀ x ∈ Θ.source, Θ x ∈ Z' ↔ x ∈ Z) :
    HasCollar H Z := by
  obtain ⟨c, hc, hcZ⟩ := hc
  have hcl : ∀ x ∈ Θ.source, Θ x ∈ closure H' ↔ x ∈ closure H := fun x hx => by
    rw [hZ'.mem_closure, hZ.mem_closure, h3 x hx, h4 x hx]
  -- a shorter collar, in the target of `Θ`
  have hopen : IsOpen {p : Circle × Ico (0 : ℝ) 1 | (c p : S) ∈ Θ.target} :=
    Θ.open_target.preimage (continuous_subtype_val.comp hc.continuous)
  obtain ⟨u, v, -, hv, hu, hov, huv⟩ := generalized_tube_lemma (s := (univ : Set Circle)) isCompact_univ (t := {o}) isCompact_singleton hopen (by
    rintro ⟨w, x⟩ ⟨-, hx⟩
    obtain rfl : x = o := hx
    exact h2 ((hcZ (c (w, o))).1 ⟨w, rfl⟩))
  obtain ⟨δ, hδ, hδv⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x : Ico (0 : ℝ) 1, (x : ℝ) < δ → x ∈ v := by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hv o (hov rfl)
    refine ⟨δ, hδ, fun x hx => hb ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    show |(x : ℝ) - 0| < δ
    rw [sub_zero, abs_of_nonneg x.2.1]; exact hx
  set r : ℝ := min (δ / 2) (1 / 2) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 2 := min_le_right _ _
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  let m : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1 := fun x => ⟨r * x, mul_nonneg hr0.le x.2.1, by nlinarith [x.2.1, x.2.2]⟩
  have hm : IsOpenEmbedding m := by
    have hmc : Continuous m := by fun_prop
    refine .of_continuous_injective_isOpenMap hmc (fun x y hxy => Subtype.ext (mul_left_cancel₀ hr0.ne' (congrArg Subtype.val hxy))) fun U hU => ?_
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    have e : m '' (Subtype.val ⁻¹' V) = {x : Ico (0 : ℝ) 1 | (x : ℝ) < r ∧ r⁻¹ * (x : ℝ) ∈ V} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨by show r * (y : ℝ) < r; nlinarith [y.2.2], ?_⟩
        show r⁻¹ * (r * (y : ℝ)) ∈ V
        rw [← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]; exact hy
      · rintro ⟨hx, hxV⟩
        refine ⟨⟨r⁻¹ * (x : ℝ), mul_nonneg (inv_nonneg.2 hr0.le) x.2.1, ?_⟩, hxV, Subtype.ext ?_⟩
        · rw [inv_mul_lt_iff₀ hr0, mul_one]; exact hx
        · show r * (r⁻¹ * (x : ℝ)) = x
          rw [← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
    rw [e]
    exact (isOpen_lt continuous_subtype_val continuous_const).inter
      (hV.preimage (continuous_const.mul continuous_subtype_val))
  have ho : m o = o := Subtype.ext (mul_zero r)
  let c₁ : Circle × Ico (0 : ℝ) 1 → closure H' := c ∘ Prod.map id m
  have hc₁ : IsOpenEmbedding c₁ := hc.comp (IsOpenEmbedding.id.prodMap hm)
  have hct : ∀ p, (c₁ p : S) ∈ Θ.target := fun p => huv ⟨hu (mem_univ _), hδv _ (by
    show r * (p.2 : ℝ) < δ; nlinarith [p.2.2.1, p.2.2.2])⟩
  have hs : ∀ p, Θ.symm (c₁ p) ∈ closure H := fun p => (hcl _ (Θ.map_target (hct p))).1 (by rw [Θ.right_inv (hct p)]; exact (c₁ p).2)
  let c₂ : Circle × Ico (0 : ℝ) 1 → closure H := fun p => ⟨Θ.symm (c₁ p), hs p⟩
  have hc₂ : Continuous c₂ := (Θ.continuousOn_symm.comp_continuous (continuous_subtype_val.comp hc₁.continuous) hct).subtype_mk _
  refine ⟨c₂, .of_continuous_injective_isOpenMap hc₂ (fun p q hpq => hc₁.injective (Subtype.ext ?_)) fun U hU => ?_, fun x => ?_⟩
  · exact Θ.symm.injOn (hct p) (hct q) (congrArg Subtype.val hpq)
  · -- the image of an open set is the trace of an open set
    obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 (hc₁.isOpenMap U hU)
    have hW : IsOpen (Θ.source ∩ Θ ⁻¹' V) := Θ.isOpen_inter_preimage hV
    have : c₂ '' U = Subtype.val ⁻¹' (Θ.source ∩ Θ ⁻¹' V) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨Θ.map_target (hct p), ?_⟩
        show Θ (Θ.symm (c₁ p)) ∈ V
        rw [Θ.right_inv (hct p)]
        have : c₁ p ∈ Subtype.val ⁻¹' V := by rw [hVU]; exact ⟨p, hp, rfl⟩
        exact this
      · rintro ⟨hx1, hx2⟩
        have : (⟨Θ x, (hcl _ hx1).2 x.2⟩ : closure H') ∈ c₁ '' U := by rw [← hVU]; exact hx2
        obtain ⟨p, hp, hpx⟩ := this
        refine ⟨p, hp, Subtype.ext ?_⟩
        show Θ.symm (c₁ p) = x
        rw [hpx]; exact Θ.left_inv hx1
    rw [this]; exact hW.preimage continuous_subtype_val
  · have e : ∀ u, (c₂ (u, o) : X) = Θ.symm (c (u, o)) := fun u => by
      show Θ.symm (c (u, m o)) = _
      rw [ho]
    have hct' : ∀ u, (c (u, o) : S) ∈ Θ.target := fun u => h2 ((hcZ _).1 ⟨u, rfl⟩)
    constructor
    · rintro ⟨u, rfl⟩
      rw [e, ← h4 _ (Θ.map_target (hct' u)), Θ.right_inv (hct' u)]
      exact (hcZ _).1 ⟨u, rfl⟩
    · intro hx
      have hxs := h1 hx
      obtain ⟨u, hu⟩ := (hcZ ⟨Θ x, (hcl _ hxs).2 x.2⟩).2 ((h4 _ hxs).2 hx)
      refine ⟨u, Subtype.ext ?_⟩
      rw [e, hu]; exact Θ.left_inv hxs

/-- A light disc with a collar is a closed disc, with any parametrisation of its circle. -/
theorem IsLightDisc.exists_closedBall (h : IsLightDisc A H Z b) (hc : HasCollar H Z) (ψ : Z ≃ₜ Circle) :
    ∃ g : closure H ≃ₜ closedBall (0 : ℂ) 1, (∀ z (hz : z ∈ closure H) (hz' : z ∈ Z), (g ⟨z, hz⟩ : ℂ) = ψ ⟨z, hz'⟩) ∧ ∀ x, ‖(g x : ℂ)‖ = 1 ↔ (x : X) ∈ Z := by
  obtain ⟨c, hc, hcZ⟩ := hc
  haveI := h.surface.1.t2Space
  haveI : CompactSpace (closure H) := isCompact_iff_compactSpace.1 h.compact
  have hZH : Z ⊆ closure H := fun z hz => h.mem_closure.2 (Or.inr hz)
  let j : (Subtype.val ⁻¹' Z : Set (closure H)) ≃ₜ Z :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun z => ⟨⟨z, hZH z.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hD : Nonempty (((Subtype.val ⁻¹' Z : Set (closure H))ᶜ : Set (closure H)) ≃ₜ ℂ) := by
    obtain ⟨φ⟩ := h.disc.2
    let i : ((Subtype.val ⁻¹' Z : Set (closure H))ᶜ : Set (closure H)) ≃ₜ H :=
      { toFun := fun x => ⟨x.1.1, (h.mem_closure.1 x.1.2).resolve_right x.2⟩
        invFun := fun x => ⟨⟨x, subset_closure x.2⟩, h.disjoint x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨i.trans (φ.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph)⟩
  obtain ⟨g, g1, g2⟩ := CollaredDisc.exists_homeo_extending hc (Z := Subtype.val ⁻¹' Z) (by ext x; exact hcZ x) hD (j.trans ψ)
  exact ⟨g, fun z hz hz' => g1 ⟨⟨z, hz⟩, hz'⟩, g2⟩

/-- **Two closed light discs**: a homeomorphism of the circles extends to the closed discs. -/
theorem exists_discHomeo (hZ : IsLightDisc A H Z b) (hZ' : IsLightDisc A' H' Z' b) (hc : HasCollar H Z) (hc' : HasCollar H' Z') (k : Z ≃ₜ Z') :
    ∃ g : closure H ≃ₜ closure H', (∀ z (hz : z ∈ closure H) (hz' : z ∈ Z), (g ⟨z, hz⟩ : S) = k ⟨z, hz'⟩) ∧ ∀ x, (g x : S) ∈ Z' ↔ (x : X) ∈ Z := by
  obtain ⟨ψ⟩ := hZ'.circle
  obtain ⟨g₁, h1, h2⟩ := hZ.exists_closedBall hc (k.trans ψ)
  obtain ⟨g₂, h3, h4⟩ := hZ'.exists_closedBall hc' ψ
  have hk : ∀ z (hz : z ∈ Z), (k ⟨z, hz⟩ : S) ∈ closure H' := fun z hz => hZ'.mem_closure.2 (Or.inr (k ⟨z, hz⟩).2)
  refine ⟨g₁.trans g₂.symm, fun z hz hz' => ?_, fun x => ?_⟩
  · have : g₁ ⟨z, hz⟩ = g₂ ⟨k ⟨z, hz'⟩, hk z hz'⟩ := Subtype.ext (by rw [h1 z hz hz', h3 _ _ (k _).2]; rfl)
    show (g₂.symm (g₁ ⟨z, hz⟩) : S) = _
    rw [this, g₂.symm_apply_apply]
  · rw [← h2, ← h4]
    show ‖(g₂ (g₂.symm (g₁ x)) : ℂ)‖ = 1 ↔ _
    rw [g₂.apply_symm_apply]

end Closed

/-! ## 5. The map of a disc with its collar -/

section DiscMap

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {A : SingularHSStructure X} {A' : SingularHSStructure S} {H Z : Set X} {H' Z' : Set S}
  {b : Bool}

/-- Two maps, one on `C`, the other on the complement, which agree at `x`. -/
theorem continuousAt_piece {C : Set X} [DecidablePred (· ∈ C)] {f₁ f₂ : X → S} {x : X} (h1 : ContinuousWithinAt f₁ C x) (h2 : ContinuousWithinAt f₂ Cᶜ x)
    (e1 : x ∈ closure C → f₁ x = C.piecewise f₁ f₂ x) (e2 : x ∈ closure Cᶜ → f₂ x = C.piecewise f₁ f₂ x) : ContinuousAt (C.piecewise f₁ f₂) x := by
  rw [← continuousWithinAt_univ, ← union_compl_self C]
  refine ContinuousWithinAt.union ?_ ?_
  · by_cases hx : x ∈ closure C
    · have h3 : ContinuousWithinAt (C.piecewise f₁ f₂) C x := by
        show Tendsto _ _ (𝓝 _)
        rw [← e1 hx]
        exact h1.congr' (eventually_nhdsWithin_of_forall fun y hy => (piecewise_eq_of_mem _ _ _ hy).symm)
      exact h3
    · rw [mem_closure_iff_nhdsWithin_neBot, not_neBot] at hx
      show Tendsto _ _ _
      rw [hx]; exact tendsto_bot
  · by_cases hx : x ∈ closure Cᶜ
    · have h3 : ContinuousWithinAt (C.piecewise f₁ f₂) Cᶜ x := by
        show Tendsto _ _ (𝓝 _)
        rw [← e2 hx]
        exact h2.congr' (eventually_nhdsWithin_of_forall fun y hy => (piecewise_eq_of_notMem _ _ _ hy).symm)
      exact h3
    · rw [mem_closure_iff_nhdsWithin_neBot, not_neBot] at hx
      show Tendsto _ _ _
      rw [hx]; exact tendsto_bot

/-- **The map of a disc.** `g` a homeomorphism of the closed discs, `Θ` an isomorphism near the circles, equal to `g` on the circle.
Then there is an open homeomorphism `F`, equal to `g` on the closed disc and to `Θ` outside. -/
theorem exists_discMap (hZ : IsLightDisc A H Z b) (hZ' : IsLightDisc A' H' Z' b) (g : closure H ≃ₜ closure H') (hg : ∀ x, (g x : S) ∈ Z' ↔ (x : X) ∈ Z)
    {Θ : OpenPartialHomeomorph X S} (h1 : Z ⊆ Θ.source) (h2 : Z' ⊆ Θ.target) (h3 : ∀ x ∈ Θ.source, Θ x ∈ H' ↔ x ∈ H) (h4 : ∀ x ∈ Θ.source, Θ x ∈ Z' ↔ x ∈ Z)
    (hgΘ : ∀ z (hz : z ∈ closure H), z ∈ Z → (g ⟨z, hz⟩ : S) = Θ z) :
    ∃ F : OpenPartialHomeomorph X S, F.source = H ∪ Θ.source ∧ F.target = H' ∪ Θ.target ∧ (∀ x (hx : x ∈ closure H), F x = g ⟨x, hx⟩) ∧
      ∀ x ∉ closure H, F x = Θ x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hZ.nonempty
  have hx₀' : x₀ ∈ closure H := hZ.mem_closure.2 (Or.inr hx₀)
  let g₁ : X → S := fun x => if hx : x ∈ closure H then g ⟨x, hx⟩ else g ⟨x₀, hx₀'⟩
  let g₂ : S → X := fun y => if hy : y ∈ closure H' then g.symm ⟨y, hy⟩ else x₀
  have hg₁ : ∀ x (hx : x ∈ closure H), g₁ x = g ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hg₂ : ∀ y (hy : y ∈ closure H'), g₂ y = g.symm ⟨y, hy⟩ := fun y hy => dif_pos hy
  let F := (closure H).piecewise g₁ Θ
  let G := (closure H').piecewise g₂ Θ.symm
  have hF₁ : ∀ x (hx : x ∈ closure H), F x = g ⟨x, hx⟩ := fun x hx => (piecewise_eq_of_mem _ _ _ hx).trans (hg₁ x hx)
  have hF₂ : ∀ x ∉ closure H, F x = Θ x := fun x hx => piecewise_eq_of_notMem _ _ _ hx
  have hG₁ : ∀ y (hy : y ∈ closure H'), G y = g.symm ⟨y, hy⟩ := fun y hy => (piecewise_eq_of_mem _ _ _ hy).trans (hg₂ y hy)
  have hG₂ : ∀ y ∉ closure H', G y = Θ.symm y := fun y hy => piecewise_eq_of_notMem _ _ _ hy
  have hcl : ∀ x ∈ Θ.source, Θ x ∈ closure H' ↔ x ∈ closure H := fun x hx => by
    rw [hZ'.mem_closure, hZ.mem_closure, h3 x hx, h4 x hx]
  have hcl' : ∀ y ∈ Θ.target, Θ.symm y ∈ closure H ↔ y ∈ closure H' := fun y hy => by
    rw [← hcl _ (Θ.map_target hy), Θ.right_inv hy]
  have hgH : ∀ x : closure H, (x : X) ∈ H → (g x : S) ∈ H' := fun x hx =>
    (hZ'.mem_closure.1 (g x).2).resolve_right fun h => hZ.disjoint hx ((hg x).1 h)
  have hgH' : ∀ y : closure H', (y : S) ∈ H' → (g.symm y : X) ∈ H := fun y hy =>
    (hZ.mem_closure.1 (g.symm y).2).resolve_right fun h => hZ'.disjoint hy (by
      have := (hg (g.symm y)).2 h
      rwa [g.apply_symm_apply] at this)
  have hsymmZ : ∀ z (hz : z ∈ closure H'), z ∈ Z' → (g.symm ⟨z, hz⟩ : X) = Θ.symm z := fun z hz hzZ => by
    have h5 : (g.symm ⟨z, hz⟩ : X) ∈ Z := by rw [← hg, g.apply_symm_apply]; exact hzZ
    have h6 := hgΘ _ (g.symm ⟨z, hz⟩).2 h5
    have h7 : (g (g.symm ⟨z, hz⟩) : S) = z := by rw [g.apply_symm_apply]
    rw [show (⟨(g.symm ⟨z, hz⟩ : X), (g.symm ⟨z, hz⟩).2⟩ : closure H) = g.symm ⟨z, hz⟩ from rfl, h7] at h6
    exact (Θ.left_inv (h1 h5)).symm.trans (congrArg Θ.symm h6.symm)
  have hc₁ : ContinuousOn g₁ (closure H) := continuousOn_iff_continuous_restrict.2 (by
    have : (closure H).restrict g₁ = fun x => (g x : S) := funext fun x => hg₁ x x.2
    rw [this]; exact continuous_subtype_val.comp g.continuous)
  have hc₂ : ContinuousOn g₂ (closure H') := continuousOn_iff_continuous_restrict.2 (by
    have : (closure H').restrict g₂ = fun x => (g.symm x : X) := funext fun x => hg₂ x x.2
    rw [this]; exact continuous_subtype_val.comp g.symm.continuous)
  let P : OpenPartialHomeomorph X S :=
    { toFun := F
      invFun := G
      source := H ∪ Θ.source
      target := H' ∪ Θ.target
      map_source' := fun x hx => by
        by_cases hc : x ∈ closure H
        · show F x ∈ _
          rw [hF₁ x hc]
          rcases hZ.mem_closure.1 hc with h | h
          · exact Or.inl (hgH _ h)
          · exact Or.inr (h2 ((hg _).2 h))
        · have hxs : x ∈ Θ.source := hx.resolve_left fun h => hc (subset_closure h)
          show F x ∈ _
          rw [hF₂ x hc]; exact Or.inr (Θ.map_source hxs)
      map_target' := fun y hy => by
        by_cases hc : y ∈ closure H'
        · show G y ∈ _
          rw [hG₁ y hc]
          rcases hZ'.mem_closure.1 hc with h | h
          · exact Or.inl (hgH' _ h)
          · exact Or.inr (h1 (by rw [← hg, g.apply_symm_apply]; exact h))
        · have hys : y ∈ Θ.target := hy.resolve_left fun h => hc (subset_closure h)
          show G y ∈ _
          rw [hG₂ y hc]; exact Or.inr (Θ.map_target hys)
      left_inv' := fun x hx => by
        show G (F x) = x
        by_cases hc : x ∈ closure H
        · rw [hF₁ x hc, hG₁ _ (g _).2, Subtype.coe_eta, g.symm_apply_apply]
        · have hxs : x ∈ Θ.source := hx.resolve_left fun h => hc (subset_closure h)
          rw [hF₂ x hc, hG₂ _ (fun h => hc ((hcl x hxs).1 h)), Θ.left_inv hxs]
      right_inv' := fun y hy => by
        show F (G y) = y
        by_cases hc : y ∈ closure H'
        · rw [hG₁ y hc, hF₁ _ (g.symm _).2, Subtype.coe_eta, g.apply_symm_apply]
        · have hys : y ∈ Θ.target := hy.resolve_left fun h => hc (subset_closure h)
          rw [hG₂ y hc, hF₂ _ (fun h => hc ((hcl' y hys).1 h)), Θ.right_inv hys]
      open_source := hZ.disc.1.union Θ.open_source
      open_target := hZ'.disc.1.union Θ.open_target
      continuousOn_toFun := fun x hx => by
        refine ContinuousAt.continuousWithinAt ?_
        by_cases hH : x ∈ H
        · refine ((hc₁ x (subset_closure hH)).continuousAt (mem_of_superset (hZ.disc.1.mem_nhds hH) subset_closure)).congr ?_
          filter_upwards [hZ.disc.1.mem_nhds hH] with y hy
          exact (piecewise_eq_of_mem _ _ _ (subset_closure hy)).symm
        have hxs := hx.resolve_left hH
        refine continuousAt_piece ?_ (Θ.continuousAt hxs).continuousWithinAt (fun h => ?_) fun h => ?_
        · by_cases hc : x ∈ closure H
          · exact hc₁ x hc
          · show Tendsto _ _ _
            have h5 : 𝓝[closure H] x = ⊥ := by
              rw [← not_neBot, ← mem_closure_iff_nhdsWithin_neBot, closure_closure]; exact hc
            rw [h5]; exact tendsto_bot
        · rw [closure_closure] at h
          exact (piecewise_eq_of_mem _ _ _ h).symm
        · by_cases hc : x ∈ closure H
          · rw [piecewise_eq_of_mem _ _ _ hc, hg₁ x hc]
            exact (hgΘ x hc ((hZ.mem_closure.1 hc).resolve_left hH)).symm
          · exact (piecewise_eq_of_notMem _ _ _ hc).symm
      continuousOn_invFun := fun x hx => by
        refine ContinuousAt.continuousWithinAt ?_
        by_cases hH : x ∈ H'
        · refine ((hc₂ x (subset_closure hH)).continuousAt (mem_of_superset (hZ'.disc.1.mem_nhds hH) subset_closure)).congr ?_
          filter_upwards [hZ'.disc.1.mem_nhds hH] with y hy
          exact (piecewise_eq_of_mem _ _ _ (subset_closure hy)).symm
        have hxs := hx.resolve_left hH
        refine continuousAt_piece ?_ (Θ.continuousAt_symm hxs).continuousWithinAt (fun h => ?_) fun h => ?_
        · by_cases hc : x ∈ closure H'
          · exact hc₂ x hc
          · show Tendsto _ _ _
            have h5 : 𝓝[closure H'] x = ⊥ := by
              rw [← not_neBot, ← mem_closure_iff_nhdsWithin_neBot, closure_closure]; exact hc
            rw [h5]; exact tendsto_bot
        · rw [closure_closure] at h
          exact (piecewise_eq_of_mem _ _ _ h).symm
        · by_cases hc : x ∈ closure H'
          · rw [piecewise_eq_of_mem _ _ _ hc, hg₂ x hc]
            exact (hsymmZ x hc ((hZ'.mem_closure.1 hc).resolve_left hH)).symm
          · exact (piecewise_eq_of_notMem _ _ _ hc).symm }
  exact ⟨P, rfl, rfl, hF₁, hF₂⟩

/-- **A disc put in the place of another one.** `k : Z ≃ Z'` projective (given by two developing pairs with the same `D`), both circles of sign
`b`, `O` an open neighbourhood of `closure H'`. There is an open homeomorphism `F` from a neighbourhood of `closure H` into `O`, which sends `H` onto
`H'`, is `k` on the circle, and is an isomorphism from `A` to `A'` outside the closed discs. -/
theorem exists_replace (hZ : IsLightDisc A H Z b) (hZ' : IsLightDisc A' H' Z' b) (hcol : HasCollar H' Z') {k : Z ≃ₜ Z'} {E : ℝ → Z} {D : ℝ → ℝ}
    (hc : Cov A Z b E D) (hc' : Cov A' Z' b (k ∘ E) D) {O : Set S} (hO : IsOpen O) (hHO : closure H' ⊆ O) :
    ∃ F : OpenPartialHomeomorph X S, closure H ⊆ F.source ∧ closure H' ⊆ F.target ∧ F.target ⊆ O ∧ (∀ x ∈ F.source, F x ∈ H' ↔ x ∈ H) ∧
      (∀ z : Z, F z = k z) ∧ A.IsIso A' (cut F (isClosed_closure (s := H')).isOpen_compl) ∧ ∀ x ∈ F.source, F x ∈ closure H' ↔ x ∈ closure H := by
  obtain ⟨Θ₀, h1, h2, h3, h4, h5, h6, h7⟩ := exists_collarIso hZ hZ' hc hc'
  -- shrink the collar into `O`
  have hN : IsOpen (Θ₀.source ∩ Θ₀ ⁻¹' O) := Θ₀.isOpen_inter_preimage hO
  set Θ := Θ₀.restrOpen _ hN
  have hsrc : ∀ x ∈ Θ.source, x ∈ Θ₀.source ∧ Θ₀ x ∈ O := fun x hx => ⟨hx.1, hx.2.2⟩
  have hZO : Z' ⊆ O := fun z hz => hHO (hZ'.mem_closure.2 (Or.inr hz))
  have k1 : Z ⊆ Θ.source := fun z hz => ⟨h1 hz, h1 hz, by show Θ₀ z ∈ O; rw [h3 ⟨z, hz⟩]; exact hZO (k _).2⟩
  have k2 : Z' ⊆ Θ.target := fun y hy => by
    have h8 : Θ (k.symm ⟨y, hy⟩) = y := by
      show Θ₀ _ = y
      rw [h3, k.apply_symm_apply]
    rw [← h8]; exact Θ.map_source (k1 (k.symm _).2)
  have k3 : Θ.target ⊆ O := fun y hy => by
    have h8 := (hsrc _ (Θ.map_target hy)).2
    have h9 : Θ₀ (Θ.symm y) = y := Θ.right_inv hy
    rwa [h9] at h8
  obtain ⟨g, g1, g2⟩ := exists_discHomeo hZ hZ' (hcol.pull hZ hZ' h1 h2 h6 h7) hcol k
  obtain ⟨F, f1, f2, f3, f4⟩ := exists_discMap hZ hZ' g g2 k1 k2 (fun x hx => h6 x (hsrc x hx).1) (fun x hx => h7 x (hsrc x hx).1)
    fun z hz hzZ => (g1 z hz hzZ).trans (h3 ⟨z, hzZ⟩).symm
  have hcl : ∀ x ∈ F.source, F x ∈ closure H' ↔ x ∈ closure H := fun x hx => by
    by_cases hc : x ∈ closure H
    · rw [f3 x hc]; exact iff_of_true (g _).2 hc
    · have hxs : x ∈ Θ.source := (f1 ▸ hx).resolve_left fun h => hc (subset_closure h)
      have hx0 := (hsrc x hxs).1
      rw [f4 x hc, show Θ x = Θ₀ x from rfl, hZ'.mem_closure, hZ.mem_closure, h6 x hx0, h7 x hx0]
  have hHs : closure H ⊆ F.source := fun x hx => by
    rw [f1]
    rcases hZ.mem_closure.1 hx with h | h
    exacts [Or.inl h, Or.inr (k1 h)]
  refine ⟨F, hHs, fun y hy => ?_, ?_, fun x hx => ?_, fun z => ?_, ?_, hcl⟩
  · rw [f2]
    rcases hZ'.mem_closure.1 hy with h | h
    exacts [Or.inl h, Or.inr (k2 h)]
  · rw [f2]; exact union_subset (subset_closure.trans hHO) k3
  · by_cases hc : x ∈ closure H
    · rw [f3 x hc]
      have h8 := g2 ⟨x, hc⟩
      constructor
      · intro h; exact (hZ.mem_closure.1 hc).resolve_right fun h9 => hZ'.disjoint h (h8.2 h9)
      · intro h; exact (hZ'.mem_closure.1 (g _).2).resolve_right fun h9 => hZ.disjoint h (h8.1 h9)
    · exact iff_of_false (fun h => hc ((hcl x hx).1 (subset_closure h))) fun h => hc (subset_closure h)
  · have hz : (z : X) ∈ closure H := hZ.mem_closure.2 (Or.inr z.2)
    rw [f3 _ hz]; exact g1 _ hz z.2
  · have key : ∀ x ∈ (cut F (isClosed_closure (s := H')).isOpen_compl).source, x ∈ Θ₀.source ∧ ∀ᶠ y in 𝓝 x, F y = Θ₀ y := fun x hx => by
      obtain ⟨hx1, hx2⟩ := (mem_cut _).1 hx
      have hc : x ∉ closure H := fun h => hx2 ((hcl x hx1).2 h)
      refine ⟨(hsrc x ((f1 ▸ hx1).resolve_left fun h => hc (subset_closure h))).1, ?_⟩
      filter_upwards [(isClosed_closure (s := H)).isOpen_compl.mem_nhds hc] with y hy
      exact f4 y hy
    refine ⟨fun x hx => ?_, fun x hx hxs e he hxe e' he' hxe' => ?_⟩
    · obtain ⟨l1, l2⟩ := key x hx
      rw [cut_apply, l2.self_of_nhds]; exact h4.1 x l1
    · obtain ⟨l1, l2⟩ := key x hx
      rw [cut_apply, l2.self_of_nhds] at hxe'
      obtain ⟨g, hg⟩ := h4.2 x l1 hxs e he hxe e' he' hxe'
      refine ⟨g, ?_⟩
      filter_upwards [hg, l2] with y l3 l4
      rw [cut_apply, l4]; exact l3

end DiscMap

end GX.ScatterGlue
