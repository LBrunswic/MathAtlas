import GX.BBS.ScatterGlueDisc
import GX.Lorentz.HSTriangle

/-!
# Two discs and a projective isomorphism of their circles of light make a collision

Research target `T-gx-scatter-glue` (`roadmap/roadmap.toml`), for Chapter 8 of `lectures/particles`. Source:
`lectures/particles/audit/dossier-5-scattering.md`, S5 and § 10, F4. No ledger label is claimed. 0 `sorry`.

> The scattering spheres with past disc `D₋` and future disc `D₊` are the gluings by a projective isomorphism `h : C₋ → C₊` […].
> The leaves of the first family of light rays give an isomorphism `h : C₋ → C₊`. (dossier 5, S5)

## Main declarations (namespace `GX.ScatterGlue`)

* `exists_collision`, the theorem. A past disc `H₁` and a future disc `H₂` with their circles of light `Z₁`, `Z₂` (`IsLightDisc`), a projective
  isomorphism `h : Z₁ ≃ₜ Z₂`, a lifted holonomy of `Z₁` which is elliptic or a power of `δ`, and `ε = ±1`, a family of light rays. There is a
  surface `(S, B)`, with open homeomorphisms `F₁`, `F₂` near the closed discs, which are isomorphisms, such that: `B` is
  `GX.AnnulusIso.IsRegularSphere`, that is a causal HS-sphere, causally regular (situation 1), all singular points time-like; its picture is
  `F₁(H₁)`, `F₂(H₂)`, `F₁(Z₁)`, `F₂(Z₂)` and one annulus `T`; the `ε`-ray of `p ∈ T` comes from `F₁ z` iff it goes to `F₂ (h z)`.
* `exists_isProj_of_angle`: if both circles are elliptic (or powers of `δ`) of the same real angle, such `h` exist.
* `isProj_of_leaves`, **the converse**: in every such sphere the two discs are light discs, and the map of the `ε`-rays is projective. So
  each of them gives such data. It is the sphere made from them, `GX.ScatterGlue.iso_of_eq` (`ScatterTwist.lean`).
* `isProj_iff_isProjIso`: `IsProj` is `GX.EndsProjective.IsProjIso` for the two circles of one surface.
* `exists_replaced`, `IsReplaced`: the gluing on a given regular sphere, whose annulus is kept; `IsReplaced.isRegularSphere`, `IsReplaced.picture`,
  `IsReplaced.ends`.
* **Instances.** `two_into_two`: two particles of angles `2β₁`, `2β₂` into two particles of angles `2β'₁`, `2β'₂`, if `β₁ + β₂` and `β'₁ + β'₂` are
  greater than `π + γ`; exactly four singular points. The total angle is `2γ` by the construction; the statement does not say it. `example_two_into_two`: `270°, 270°` into `252°, 288°`, total angle `144°`.

## The proof

Let `Θ` be the angle of `Z₁`. The suspension `S` of a circle of cone angle `Θ` is a regular sphere whose circles have the same angle. Take `k : Z₁ ≃ C₋(S)`
projective, `h₀ : C₋(S) ≃ C₊(S)` the map of the rays of `S`, and `k' = h₀ k h⁻¹`. Replace the two discs of `S` by `H₁` along `k` and by `H₂` along `k'`
(`GX.ScatterGlue.exists_replace`). The space, the parts and the annulus do not change, so neither do the regions nor the rays; a closed causal curve
would be in the annulus.

## Hypothesis checklist

| target | here |
|---|---|
| « a past disc and a future disc » | ✓ `IsLightDisc`, a region with a collar of its circle; any particles in it |
| « whose circles of light have conjugate lifted holonomies » | a consequence of `h` (`IsProj.hasHolonomy`); it gives the existence of `h` (`exists_isProj`) |
| « without fixed point » | ⚠ strengthened: elliptic, or a power of `δ`. SCOPE (a) |
| « a projective isomorphism `h` » | ✓ `IsProj` |
| « one causal HS-sphere in situation 1 » | ✓ `IsRegularSphere`, `GX.Thierry.RegularPicture` |
| « whose light rays of the first family induce `h` » | ✓ for either family `ε = ±1` |

## SCOPE (disclosed)

* **(a) The holonomies left out**: those without fixed point which are not elliptic nor central, `δ^k g` with `k ≥ 1` and `g` a boost or a null turn
  with a fixed point. The construction is `exists_replaced`, and works for them on any regular sphere with this holonomy; no such sphere is given here.
  By S2 of the dossier a disc whose particles have angles less than `2π` has no such circle.
* **(b)** That `S` is unique for given `h` is `GX.ScatterGlue.iso_of_eq`, in `ScatterTwist.lean`.
* **(c)** The spheres with a tachyon in the annulus, or a photon on a circle, are not concerned.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on `GX.BBS.ScatterGlueDisc`, and for the instances on the strict
`GX.Lorentz.HSTriangle`.
-/

noncomputable section

open Set Filter Topology

namespace GX.ScatterGlue

open GX.EndsProjective (HasHolonomy IsProjectiveEnds IsEndMap)
open GX.AnnulusIso (IsRegularSphere)
open GX.LeafEndsRegular (FutureEnd PastEnd)

/-! ## 1. A structure which is changed in the two discs only -/

section Same

variable {S : Type*} [TopologicalSpace S] {A' B : SingularHSStructure S} {V : Set S} {ε : ℝ}

/-- An isomorphism followed by the identity of an open set which contains its target. -/
theorem isIso_id {X : Type*} [TopologicalSpace X] {A : SingularHSStructure X} {φ : OpenPartialHomeomorph X S} (hφ : A.IsIso A' φ) (hV : IsOpen V)
    (hi : A'.IsIso B (OpenPartialHomeomorph.ofSet V hV)) (hφV : φ.target ⊆ V) : A.IsIso B φ := by
  refine ⟨fun x hx => (hi.1 (φ x) (hφV (φ.map_source hx))).trans (hφ.1 x hx), fun x hx hxs e he hxe e' he' hxe' => ?_⟩
  have hys : φ x ∉ A'.sing := fun h => hxs ((hφ.1 x hx).1 h)
  obtain ⟨c, hc, hxc⟩ := A'.exists_chart hys
  obtain ⟨g, hg⟩ := hφ.2 x hx hxs e he hxe c hc hxc
  obtain ⟨g', hg'⟩ := hi.2 (φ x) (hφV (φ.map_source hx)) hys c hc hxc e' he' hxe'
  refine ⟨g' * g, ?_⟩
  filter_upwards [hg, (φ.continuousAt hx).eventually hg'] with y h1 h2
  rw [mul_smul, ← h1]; exact h2

theorem isIso_id_mono (hV : IsOpen V) (hi : A'.IsIso B (OpenPartialHomeomorph.ofSet V hV)) {V' : Set S} (hV' : IsOpen V') (h : V' ⊆ V) :
    A'.IsIso B (OpenPartialHomeomorph.ofSet V' hV') :=
  ⟨fun x hx => hi.1 x (h hx), fun x hx => hi.2 x (h hx)⟩

theorem isIso_id_symm (hV : IsOpen V) (hi : A'.IsIso B (OpenPartialHomeomorph.ofSet V hV)) : B.IsIso A' (OpenPartialHomeomorph.ofSet V hV) :=
  hi.symm

/-- **The leaves depend only on the de Sitter part.** -/
theorem isoFutLeafRel_le (hε : ε ^ 2 = 1) (hV : IsOpen V) (hi : A'.IsIso B (OpenPartialHomeomorph.ofSet V hV)) (hd : A'.regDeSitter ⊆ V) {x y : S}
    (h : A'.IsoFutLeafRel ε x y) : B.IsoFutLeafRel ε x y := by
  have one : ∀ {x y}, A'.IsoFutArc ε x y → B.IsoFutLeafRel ε x y := by
    rintro x y ⟨e, he, hed, c, a, b, hab, hcc, rfl, rfl, hl, hle⟩
    exact hi.isoFutLeafRel_of_arc hε he hab hcc hed
      (fun t ht => ⟨hd ⟨e, he, (hl t ht).1, isoLeaf_subset_deSitter hε hed (hl t ht).2⟩, hl t ht⟩) hle
  induction h with
  | single h => exact one h
  | tail _ h ih => exact SingularHSStructure.isoFutLeafRel_trans ih (one h)

theorem isoFutLeafRel_eq (hε : ε ^ 2 = 1) (hV : IsOpen V) (hi : A'.IsIso B (OpenPartialHomeomorph.ofSet V hV)) (hd : A'.regDeSitter ⊆ V)
    (hd' : B.regDeSitter ⊆ V) : B.IsoFutLeafRel ε = A'.IsoFutLeafRel ε := by
  funext x y
  exact propext ⟨isoFutLeafRel_le hε hV (isIso_id_symm hV hi) hd', isoFutLeafRel_le hε hV hi hd⟩

theorem futureEnd_iff (hε : ε ^ 2 = 1) (hV : IsOpen V) (hi : A'.IsIso B (OpenPartialHomeomorph.ofSet V hV)) (hd : A'.regDeSitter ⊆ V)
    (hd' : B.regDeSitter ⊆ V) (p z : S) : (FutureEnd B ε p z ↔ FutureEnd A' ε p z) ∧ (PastEnd B ε p z ↔ PastEnd A' ε p z) := by
  unfold FutureEnd PastEnd
  rw [isoFutLeafRel_eq hε hV hi hd hd']
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **A closed causal curve stays in the de Sitter part.** -/
theorem hasCCC_of (hV : IsOpen V) (hi : A'.IsIso B (OpenPartialHomeomorph.ofSet V hV)) (hd' : B.regDeSitter ⊆ V) (h : B.HasCCC) : A'.HasCCC := by
  obtain ⟨γ, ⟨hc, hγ⟩, hp, hne⟩ := h
  refine ⟨γ, ⟨hc, fun s => ?_⟩, hp, hne⟩
  obtain ⟨c, hcB, δ, hδ, h1⟩ := hγ s
  have hs : s ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  have hsc := (h1 s hs).1
  have hds : γ s ∈ B.regDeSitter := ⟨c, hcB, hsc, ((h1 s hs).2 s hs le_rfl).1⟩
  have hsV := hd' hds
  have hsB : γ s ∉ B.sing := ((B.mem_regDeSitter_iff).1 hds).1
  obtain ⟨e, he, hse⟩ := A'.exists_chart fun h => hsB ((hi.1 _ hsV).2 h)
  obtain ⟨g, hg⟩ := (isIso_id_symm hV hi).2 (γ s) hsV hsB c hcB hsc e he hse
  obtain ⟨δ', hδ', hb⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually (hg.and (e.open_source.mem_nhds hse)))
  have hm : ∀ t ∈ Ioo (s - min δ δ') (s + min δ δ'), t ∈ Ioo (s - δ) (s + δ) ∧ e (γ t) = g • c (γ t) ∧ γ t ∈ e.source := fun t ht => by
    have h2 := hb (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_right δ δ'])
    exact ⟨⟨by linarith [ht.1, min_le_left δ δ'], by linarith [ht.2, min_le_left δ δ']⟩, h2⟩
  refine ⟨e, he, min δ δ', lt_min hδ hδ', fun t ht => ⟨(hm t ht).2.2, fun t' ht' htt => ?_⟩⟩
  rw [(hm t ht).2.1, (hm t' ht').2.1, dsLe_smul_iff]
  exact (h1 t (hm t ht).1).2 t' (hm t' ht').1 htt

end Same

/-! ## 2. The two discs of a regular sphere are replaced -/

section Replace

variable {X Y S : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] {A₁ : SingularHSStructure X} {A₂ : SingularHSStructure Y}
  {A' B : SingularHSStructure S} {H₁ Z₁ : Set X} {H₂ Z₂ : Set Y} {T Hm Hp Cm Cp V : Set S}

theorem discrete_iff {W : Type*} [TopologicalSpace W] (K : Set W) : DiscreteTopology K ↔ ∀ x ∈ K, ∃ U, IsOpen U ∧ U ∩ K = {x} := by
  constructor
  · intro hK x hx
    obtain ⟨U, hU, hUx⟩ := isOpen_induced_iff.1 (isOpen_discrete ({⟨x, hx⟩} : Set K))
    refine ⟨U, hU, subset_antisymm ?_ ?_⟩
    · rintro y ⟨hy, hyK⟩
      have : (⟨y, hyK⟩ : K) ∈ Subtype.val ⁻¹' U := hy
      rw [hUx] at this; exact congrArg Subtype.val this
    · rintro _ rfl
      exact ⟨(hUx ▸ mem_singleton _ : (⟨_, hx⟩ : K) ∈ Subtype.val ⁻¹' U), hx⟩
  · intro h
    refine discreteTopology_iff_isOpen_singleton.2 fun ⟨x, hx⟩ => ?_
    obtain ⟨U, hU, hUx⟩ := h x hx
    refine isOpen_induced_iff.2 ⟨U, hU, ?_⟩
    ext ⟨y, hy⟩
    constructor
    · intro hyU
      have : y ∈ U ∩ K := ⟨hyU, hy⟩
      rw [hUx] at this; exact Subtype.ext this
    · intro hyx
      have : y = x := congrArg Subtype.val hyx
      subst this
      exact (hUx ▸ mem_singleton y : y ∈ U ∩ K).1

/-- A time-like singular point is of no high degree. -/
theorem no_highDegree {b : Bool} {x : S} (hx : x ∈ B.sing) (h : x ∈ B.hypPart b) : ¬ B.HasHighDegreeAt x := by
  have h1 : x ∈ B.singPiece (hypPiece b) := h.resolve_left fun h => B.regPiece_subset_compl_sing _ h hx
  obtain ⟨L, _, C, hC, hp⟩ := h1
  rintro ⟨L', _, C', hC', hd⟩
  obtain ⟨c, hc⟩ := GammaLinkCircle.exists_linkType_eq_timelike (minkQ_lt_zero_of_mem_hypPiece hp)
  rw [hC.linkType_eq hC', hc] at hd
  simp [LinkType.IsHighDegree] at hd

/-- What the replacement of the discs of `A'` by `H₁`, `H₂` gives. -/
structure IsReplaced (A₁ : SingularHSStructure X) (A₂ : SingularHSStructure Y) (A' B : SingularHSStructure S) (H₁ Z₁ : Set X) (H₂ Z₂ : Set Y)
    (T Hm Hp Cm Cp V : Set S) (F₁ : OpenPartialHomeomorph X S) (F₂ : OpenPartialHomeomorph Y S) : Prop where
  isOpen : IsOpen V
  ds : T ⊆ V
  iso : ∀ hV : IsOpen V, A'.IsIso B (OpenPartialHomeomorph.ofSet V hV)
  iso₁ : A₁.IsIso B F₁
  iso₂ : A₂.IsIso B F₂
  source₁ : closure H₁ ⊆ F₁.source
  source₂ : closure H₂ ⊆ F₂.source
  target₁ : closure Hm ⊆ F₁.target
  target₂ : closure Hp ⊆ F₂.target
  disc₁ : ∀ x ∈ F₁.source, F₁ x ∈ Hm ↔ x ∈ H₁
  disc₂ : ∀ x ∈ F₂.source, F₂ x ∈ Hp ↔ x ∈ H₂
  closed₁ : ∀ x ∈ F₁.source, F₁ x ∈ closure Hm ↔ x ∈ closure H₁
  closed₂ : ∀ x ∈ F₂.source, F₂ x ∈ closure Hp ↔ x ∈ closure H₂

variable {F₁ : OpenPartialHomeomorph X S} {F₂ : OpenPartialHomeomorph Y S}

namespace IsReplaced

variable (h : IsReplaced A₁ A₂ A' B H₁ Z₁ H₂ Z₂ T Hm Hp Cm Cp V F₁ F₂) (hS : IsRegularSphere A') (hP : Thierry.RegularPicture A' T Hm Hp Cm Cp)
  (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true)

include hP in
theorem parts_old : A'.hypPart false = Hm ∧ A'.hypPart true = Hp ∧ A'.dsPart = T ∧ A'.photonPart = Cm ∪ Cp :=
  ⟨by rw [← A'.sUnion_hypRegions, hP.past, sUnion_singleton], by rw [← A'.sUnion_hypRegions, hP.future, sUnion_singleton],
    by rw [← A'.sUnion_dsRegions, hP.ds, sUnion_singleton], hP.photons⟩

include hP in
theorem mem_cases (y : S) : y ∈ T ∨ y ∈ Hm ∨ y ∈ Hp ∨ y ∈ Cm ∨ y ∈ Cp := by
  have := hP.cover ▸ mem_univ y
  simp only [mem_union] at this
  tauto

include h hP h₁ h₂ in
/-- **The parts of the new structure are those of the old one.** -/
theorem parts : B.hypPart false = Hm ∧ B.hypPart true = Hp ∧ B.dsPart = T ∧ B.photonPart = Cm ∪ Cp := by
  obtain ⟨p1, p2, p3, p4⟩ := parts_old hP
  have i1 : T ⊆ B.dsPart := fun y hy => (dsPart_iff (h.iso h.isOpen) (h.ds hy)).2 (p3 ▸ hy)
  have i2 : Hm ⊆ B.hypPart false := fun y hy => by
    have hyt := h.target₁ (subset_closure hy)
    have hx := F₁.map_target hyt
    have e := F₁.right_inv hyt
    rw [← e, hypPart_iff h.iso₁ hx]
    exact PhotonSides.hypRegions_subset h₁.region ((h.disc₁ _ hx).1 (by rw [e]; exact hy))
  have i3 : Hp ⊆ B.hypPart true := fun y hy => by
    have hyt := h.target₂ (subset_closure hy)
    have hx := F₂.map_target hyt
    have e := F₂.right_inv hyt
    rw [← e, hypPart_iff h.iso₂ hx]
    exact PhotonSides.hypRegions_subset h₂.region ((h.disc₂ _ hx).1 (by rw [e]; exact hy))
  have i4 : Cm ⊆ B.photonPart := fun y hy => by
    have hyc : y ∈ frontier Hm := hP.frontier_past ▸ hy
    have hyt := h.target₁ hyc.1
    have hx := F₁.map_target hyt
    have e := F₁.right_inv hyt
    have hHo : IsOpen Hm := hP.disc_past.1
    have hc := (h.closed₁ _ hx).1 (by rw [e]; exact hyc.1)
    rw [← e, photonPart_iff h.iso₁ hx]
    refine h₁.subset_photon ((h₁.mem_closure.1 hc).resolve_left fun h5 => ?_)
    have h6 := (h.disc₁ _ hx).2 h5
    rw [e] at h6
    rw [hHo.frontier_eq] at hyc; exact hyc.2 h6
  have i5 : Cp ⊆ B.photonPart := fun y hy => by
    have hyc : y ∈ frontier Hp := hP.frontier_future ▸ hy
    have hyt := h.target₂ hyc.1
    have hx := F₂.map_target hyt
    have e := F₂.right_inv hyt
    have hHo : IsOpen Hp := hP.disc_future.1
    have hc := (h.closed₂ _ hx).1 (by rw [e]; exact hyc.1)
    rw [← e, photonPart_iff h.iso₂ hx]
    refine h₂.subset_photon ((h₂.mem_closure.1 hc).resolve_left fun h5 => ?_)
    have h6 := (h.disc₂ _ hx).2 h5
    rw [e] at h6
    rw [hHo.frontier_eq] at hyc; exact hyc.2 h6
  have d1 : ∀ y, y ∈ B.hypPart true → y ∉ B.hypPart false := fun _ h h' => Set.disjoint_left.1 B.disjoint_hypPart h h'
  have d2 : ∀ b y, y ∈ B.hypPart b → y ∉ B.dsPart := fun b _ h h' => Set.disjoint_left.1 (B.disjoint_hypPart_dsPart b) h h'
  have d3 : ∀ y, y ∈ B.photonPart → y ∉ B.hypPart true ∧ y ∉ B.hypPart false ∧ y ∉ B.dsPart := fun y hy =>
    ⟨fun h => hy (Or.inl (Or.inl h)), fun h => hy (Or.inl (Or.inr h)), fun h => hy (Or.inr h)⟩
  refine ⟨subset_antisymm (fun y hy => ?_) i2, subset_antisymm (fun y hy => ?_) i3, subset_antisymm (fun y hy => ?_) i1,
    subset_antisymm (fun y hy => ?_) (union_subset i4 i5)⟩
  · rcases mem_cases hP y with h | h | h | h | h
    exacts [absurd (i1 h) (d2 _ y hy), h, absurd hy (d1 y (i3 h)), absurd hy (d3 y (i4 h)).2.1, absurd hy (d3 y (i5 h)).2.1]
  · rcases mem_cases hP y with h | h | h | h | h
    exacts [absurd (i1 h) (d2 _ y hy), absurd (i2 h) (d1 y hy), h, absurd hy (d3 y (i4 h)).1, absurd hy (d3 y (i5 h)).1]
  · rcases mem_cases hP y with h | h | h | h | h
    exacts [h, absurd hy (d2 _ y (i2 h)), absurd hy (d2 _ y (i3 h)), absurd hy (d3 y (i4 h)).2.2, absurd hy (d3 y (i5 h)).2.2]
  · rcases mem_cases hP y with h | h | h | h | h
    exacts [absurd (i1 h) (d3 y hy).2.2, absurd (i2 h) (d3 y hy).2.1, absurd (i3 h) (d3 y hy).1, Or.inl h, Or.inr h]

include h hP h₁ h₂ in
theorem regions : B.hypRegions false = {Hm} ∧ B.hypRegions true = {Hp} ∧ B.dsRegions = {T} := by
  obtain ⟨p1, p2, p3, -⟩ := parts_old hP
  obtain ⟨q1, q2, q3, -⟩ := h.parts hP h₁ h₂
  refine ⟨?_, ?_, ?_⟩
  · rw [← hP.past]; unfold SingularHSStructure.hypRegions; rw [q1, p1]
  · rw [← hP.future]; unfold SingularHSStructure.hypRegions; rw [q2, p2]
  · rw [← hP.ds]; unfold SingularHSStructure.dsRegions; rw [q3, p3]

include h hS hP h₁ h₂ in
/-- The singular points are in the two discs. -/
theorem sing_cases {y : S} (hy : y ∈ B.sing) : y ∈ Hm ∨ y ∈ Hp := by
  have hT : ∀ z ∈ closure T, z ∉ A'.sing := fun z hz hzs => by
    have := (hS.annulus hP).2.2.1
    exact (this ▸ (⟨hz, hzs⟩ : z ∈ closure T ∩ A'.sing) : z ∈ (∅ : Set S))
  have hph : ∀ z ∈ B.photonPart, z ∈ Cm ∨ z ∈ Cp := fun z hz => by rw [(h.parts hP h₁ h₂).2.2.2] at hz; exact hz
  rcases mem_cases hP y with h5 | h5 | h5 | h5 | h5
  · exact absurd (((h.iso h.isOpen).1 y (h.ds h5)).1 hy) (hT y (subset_closure h5))
  · exact Or.inl h5
  · exact Or.inr h5
  · exfalso
    have hyc : y ∈ frontier Hm := hP.frontier_past ▸ h5
    have hyt := h.target₁ hyc.1
    have hx := F₁.map_target hyt
    have e := F₁.right_inv hyt
    have hc := (h.closed₁ _ hx).1 (by rw [e]; exact hyc.1)
    rw [hP.disc_past.1.frontier_eq] at hyc
    have hz := (h₁.mem_closure.1 hc).resolve_left fun h6 => hyc.2 (by have := (h.disc₁ _ hx).2 h6; rwa [e] at this)
    exact h₁.regular _ hz ((h.iso₁.1 _ hx).1 (by rw [e]; exact hy))
  · exfalso
    have hyc : y ∈ frontier Hp := hP.frontier_future ▸ h5
    have hyt := h.target₂ hyc.1
    have hx := F₂.map_target hyt
    have e := F₂.right_inv hyt
    have hc := (h.closed₂ _ hx).1 (by rw [e]; exact hyc.1)
    rw [hP.disc_future.1.frontier_eq] at hyc
    have hz := (h₂.mem_closure.1 hc).resolve_left fun h6 => hyc.2 (by have := (h.disc₂ _ hx).2 h6; rwa [e] at this)
    exact h₂.regular _ hz ((h.iso₂.1 _ hx).1 (by rw [e]; exact hy))

/-- At the image of a singular point: it is isolated, and it has a link. -/
theorem sing_local {W : Type*} [TopologicalSpace W] {A₀ : SingularHSStructure W} (hA : IsSingularHSSurface W A₀) {F : OpenPartialHomeomorph W S} (hF : A₀.IsIso B F) {y : S}
    (hy : y ∈ F.target) (hys : y ∈ B.sing) : (∃ U, IsOpen U ∧ U ∩ B.sing = {y}) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (φ : OpenPartialHomeomorph S (BiSusp L)), y ∈ φ.source ∧ B.IsIso Δ.suspStructure φ := by
  have hx := F.map_target hy
  have e := F.right_inv hy
  have hxs : F.symm y ∈ A₀.sing := (hF.1 _ hx).1 (by rw [e]; exact hys)
  constructor
  · obtain ⟨U, hU, hUx⟩ := (discrete_iff _).1 hA.2.1 _ hxs
    refine ⟨F '' (F.source ∩ U), F.isOpen_image_source_inter hU, subset_antisymm ?_ ?_⟩
    · rintro _ ⟨⟨w, ⟨hw, hwU⟩, rfl⟩, hws⟩
      have : w ∈ U ∩ A₀.sing := ⟨hwU, (hF.1 w hw).1 hws⟩
      rw [hUx] at this
      rw [mem_singleton_iff, show w = F.symm y from this, e]
    · intro w hw
      rw [mem_singleton_iff.1 hw]
      exact ⟨⟨F.symm y, ⟨hx, (hUx ▸ mem_singleton _ : F.symm y ∈ U ∩ A₀.sing).1⟩, e⟩, hys⟩
  · obtain ⟨L, _, C, Δ, φ, h1, h2⟩ := hA.2.2 _ hxs
    exact ⟨L, inferInstance, C, Δ, F.symm.trans φ, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hy, h1⟩, hF.symm.trans h2⟩

include h hS hP h₁ h₂ in
/-- **The new surface is a causal HS-sphere in situation 1, with time-like singular points.** -/
theorem isRegularSphere : IsRegularSphere B := by
  obtain ⟨q1, q2, q3, q4⟩ := h.parts hP h₁ h₂
  obtain ⟨r1, r2, r3⟩ := h.regions hP h₁ h₂
  have hsing : ∀ x ∈ B.sing, ∃ b, x ∈ B.hypPart b := fun x hx => by
    rcases h.sing_cases hS hP h₁ h₂ hx with h5 | h5
    exacts [⟨false, q1 ▸ h5⟩, ⟨true, q2 ▸ h5⟩]
  have hloc : ∀ y ∈ B.sing, (∃ U, IsOpen U ∧ U ∩ B.sing = {y}) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (φ : OpenPartialHomeomorph S (BiSusp L)), y ∈ φ.source ∧ B.IsIso Δ.suspStructure φ := fun y hy => by
    rcases h.sing_cases hS hP h₁ h₂ hy with h5 | h5
    · exact sing_local h₁.surface h.iso₁ (h.target₁ (subset_closure h5)) hy
    · exact sing_local h₂.surface h.iso₂ (h.target₂ (subset_closure h5)) hy
  refine ⟨⟨hS.surface.1, (discrete_iff _).2 fun y hy => (hloc y hy).1, fun y hy => (hloc y hy).2⟩, ⟨fun x hx => ?_, fun hc => ?_⟩,
    hS.sphere, ?_, fun x hx => ?_⟩
  · obtain ⟨b, hb⟩ := hsing x hx
    exact no_highDegree hx hb
  · refine hS.causal.2 (hasCCC_of h.isOpen (h.iso h.isOpen) (fun y hy => h.ds ?_) hc)
    rw [← q3]; exact Or.inl hy
  · refine ⟨T, Hm, Hp, r3, r1, r2, hP.annulus, hP.disc_past, hP.disc_future, ?_, ?_⟩
    · obtain ⟨φ⟩ := hP.adj_past.circle
      exact ⟨_, hP.adj_past.subset (φ.symm 1).2⟩
    · obtain ⟨φ⟩ := hP.adj_future.circle
      exact ⟨_, hP.adj_future.subset (φ.symm 1).2⟩
  · obtain ⟨b, hb⟩ := hsing x hx
    exact ⟨b, hb.resolve_left fun h => B.regPiece_subset_compl_sing _ h hx⟩

include h hS hP h₁ h₂ in
/-- **The picture is the same**, as sets. -/
theorem picture : Thierry.RegularPicture B T Hm Hp Cm Cp := by
  obtain ⟨-, -, q3, q4⟩ := h.parts hP h₁ h₂
  obtain ⟨r1, r2, r3⟩ := h.regions hP h₁ h₂
  have hadj : ∀ {H Z}, PosposBothAssembly.IsAdjacentAlong A' T H Z → PosposBothAssembly.IsAdjacentAlong B T H Z := fun hH =>
    ⟨by have := hH.component; rw [hP.photons] at this; rwa [q4], hH.circle, hH.subset⟩
  refine ⟨r3, r1, r2, hP.annulus, hP.disc_past, hP.disc_future, fun x hx hb => ?_, hadj hP.adj_past, hadj hP.adj_future, hP.frontier_past,
    hP.frontier_future, hP.frontier_ds, hP.disjoint, q4, hP.cover⟩
  obtain ⟨L, _, C, hC, -⟩ := hb
  have hT := (hS.annulus hP).2.2.1
  exact (hT ▸ (⟨subset_closure hx, ((h.iso h.isOpen).1 x (h.ds hx)).1 hC.mem_sing⟩ : x ∈ closure T ∩ A'.sing) : x ∈ (∅ : Set S))

include h hP h₁ h₂ in
/-- **The leaves are the same.** -/
theorem ends {ε : ℝ} (hε : ε ^ 2 = 1) (p z : S) : (FutureEnd B ε p z ↔ FutureEnd A' ε p z) ∧ (PastEnd B ε p z ↔ PastEnd A' ε p z) :=
  futureEnd_iff hε h.isOpen (h.iso h.isOpen) (fun _ hy => h.ds ((parts_old hP).2.2.1 ▸ Or.inl hy))
    (fun _ hy => h.ds ((h.parts hP h₁ h₂).2.2.1 ▸ Or.inl hy)) p z

end IsReplaced

end Replace

/-! ## 3. The gluing -/

section Main

variable {X Y S : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] {A₁ : SingularHSStructure X} {A₂ : SingularHSStructure Y}
  {A' : SingularHSStructure S} {H₁ Z₁ : Set X} {H₂ Z₂ : Set Y} {T Hm Hp Cm Cp : Set S}

/-- The two discs of a regular sphere are light discs. -/
theorem lightDiscs (hS : IsRegularSphere A') (hP : Thierry.RegularPicture A' T Hm Hp Cm Cp) : IsLightDisc A' Hm Cm false ∧ IsLightDisc A' Hp Cp true := by
  haveI : CompactSpace S := hS.sphere.some.symm.compactSpace
  obtain ⟨-, -, h1, h2⟩ := hS.annulus hP
  have hns : ∀ z ∈ closure T, z ∉ A'.sing := fun z hz hzs => (h1 ▸ (⟨hz, hzs⟩ : z ∈ closure T ∩ A'.sing) : z ∈ (∅ : Set S))
  exact ⟨⟨hS.surface, by rw [hP.past]; rfl, hP.disc_past, isClosed_closure.isCompact, hP.frontier_past, hP.adj_past.circle,
      fun z hz => hns z (h2 ▸ Or.inl (Or.inr hz))⟩,
    ⟨hS.surface, by rw [hP.future]; rfl, hP.disc_future, isClosed_closure.isCompact, hP.frontier_future, hP.adj_future.circle,
      fun z hz => hns z (h2 ▸ Or.inr hz)⟩⟩

/-- **The gluing on a given sphere.** `S` a regular sphere, the circles of which have collars; `h₀` the map of its `ε`-leaves; `H₁`, `H₂` two light discs,
past and future; `k : Z₁ ≃ Cm` and `h : Z₁ ≃ Z₂` projective. The two discs of `S` are replaced so that the leaves induce `h`. -/
theorem exists_replaced (hS : IsRegularSphere A') (hP : Thierry.RegularPicture A' T Hm Hp Cm Cp) (c₁ : HasCollar Hm Cm) (c₂ : HasCollar Hp Cp)
    (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) {h : Z₁ ≃ₜ Z₂} (hh : IsProj A₁ A₂ false true h)
    {k : Z₁ ≃ₜ Cm} (hk : IsProj A₁ A' false false k) {E : ℝ → Z₁} {D : ℝ → ℝ} (hE : Cov A₁ Z₁ false E D) {ε : ℝ} (hε : ε ^ 2 = 1) :
    ∃ (B : SingularHSStructure S) (F₁ : OpenPartialHomeomorph X S) (F₂ : OpenPartialHomeomorph Y S) (V : Set S),
      IsReplaced A₁ A₂ A' B H₁ Z₁ H₂ Z₂ T Hm Hp Cm Cp V F₁ F₂ ∧ (∀ z : Z₁, F₁ z = k z) ∧
      (∀ z : Z₁, F₂ (h z) ∈ Cp) ∧ ∀ p ∈ T, ∀ z : Z₁, PastEnd B ε p (F₁ z) ↔ FutureEnd B ε p (F₂ (h z)) := by
  obtain ⟨d₁, d₂⟩ := lightDiscs hS hP
  obtain ⟨y1, y2, hTs, hTc⟩ := hS.annulus hP
  haveI : T2Space S := hS.surface.1.t2Space
  obtain ⟨h₀, hh₀, -⟩ := EndsProjective.existsUnique_projectiveEnds y1 y2 hε
  -- the developing pairs
  have e₁ : Cov A' Cm false (k ∘ E) D := hk.cov hE h₁.regular
  have e₂ : Cov A' Cp true (h₀ ∘ k ∘ E) D := (cov_iff_isDev d₂).2
    ((DeSitterSide.isSidePair_iff_isDev y2 d₂.regular).1 ((hh₀.pair _ _).1 ((DeSitterSide.isSidePair_iff_isDev y1 d₁.regular).2 ((cov_iff_isDev d₁).1 e₁))))
  have e₃ : Cov A₂ Z₂ true (h ∘ E) D := hh.cov hE h₁.regular
  let k' : Z₂ ≃ₜ Cp := h.symm.trans (k.trans h₀)
  have hk' : ∀ z, k' (h z) = h₀ (k z) := fun z => by show h₀ (k (h.symm (h z))) = _; rw [h.symm_apply_apply]
  have e₄ : Cov A' Cp true (k' ∘ h ∘ E) D := by
    have : k' ∘ h ∘ E = h₀ ∘ k ∘ E := funext fun a => hk' (E a)
    rw [this]; exact e₂
  -- the two closed discs are disjoint
  have hmp : Disjoint (closure Hm) (closure Hp) := by
    rw [Set.disjoint_left]
    intro y hy hy'
    have o1 := IsReplaced.parts_old hP
    have hd := Set.disjoint_left.1 (A'.disjoint_hypPart)
    rw [o1.1, o1.2.1] at hd
    rcases d₁.mem_closure.1 hy with l1 | l1 <;> rcases d₂.mem_closure.1 hy' with l2 | l2
    · exact hd l2 l1
    · exact d₂.subset_photon l2 (Or.inl (Or.inr (o1.1 ▸ l1)))
    · exact d₁.subset_photon l1 (Or.inl (Or.inl (o1.2.1 ▸ l2)))
    · exact Set.disjoint_left.1 hP.disjoint l1 l2
  have hV₁ : IsOpen (closure Hm)ᶜ := isClosed_closure.isOpen_compl
  have hV₂ : IsOpen (closure Hp)ᶜ := isClosed_closure.isOpen_compl
  obtain ⟨F₁, a1, a2, a3, a4, a5, a6, a7⟩ := exists_replace h₁ d₁ c₁ hE e₁ hV₂ hmp.subset_compl_right
  obtain ⟨F₂, b1, b2, b3, b4, b5, b6, b7⟩ := exists_replace h₂ d₂ c₂ e₃ e₄ hV₁ hmp.subset_compl_left
  -- the two splices
  have hc₁ : F₁.target ∪ (closure Hm)ᶜ = univ := eq_univ_of_forall fun y => by
    by_cases hy : y ∈ closure Hm
    exacts [Or.inl (a2 hy), Or.inr hy]
  have hc₂ : F₂.target ∪ (closure Hp)ᶜ = univ := eq_univ_of_forall fun y => by
    by_cases hy : y ∈ closure Hp
    exacts [Or.inl (b2 hy), Or.inr hy]
  let B₁ := splice A₁ A' F₁ hV₁ hc₁ a6
  have i1 : A₁.IsIso B₁ F₁ := splice_isIso_left
  have i2 : A'.IsIso B₁ (OpenPartialHomeomorph.ofSet _ hV₁) := splice_isIso_right
  have i3 : A₂.IsIso B₁ (cut F₂ hV₂) := isIso_id b6 hV₁ i2 fun y hy => by
    have : y ∈ F₂.target := by rw [cut, OpenPartialHomeomorph.trans_target] at hy; exact hy.2
    exact b3 this
  let B := splice A₂ B₁ F₂ hV₂ hc₂ i3
  have j1 : A₂.IsIso B F₂ := splice_isIso_left
  have j2 : B₁.IsIso B (OpenPartialHomeomorph.ofSet _ hV₂) := splice_isIso_right
  have j3 : A₁.IsIso B F₁ := isIso_id i1 hV₂ j2 a3
  have hV : IsOpen ((closure Hm)ᶜ ∩ (closure Hp)ᶜ) := hV₁.inter hV₂
  have j4 : A'.IsIso B (OpenPartialHomeomorph.ofSet _ hV) :=
    isIso_id (isIso_id_mono hV₁ i2 hV inter_subset_left) hV₂ j2 inter_subset_right
  have hTV : T ⊆ (closure Hm)ᶜ ∩ (closure Hp)ᶜ := fun y hy => by
    have o1 := IsReplaced.parts_old hP
    have hyd : y ∈ A'.dsPart := o1.2.2.1 ▸ hy
    constructor
    · intro hc
      rcases d₁.mem_closure.1 hc with l | l
      · exact Set.disjoint_left.1 (A'.disjoint_hypPart_dsPart false) (o1.1 ▸ l) hyd
      · exact d₁.subset_photon l (Or.inr hyd)
    · intro hc
      rcases d₂.mem_closure.1 hc with l | l
      · exact Set.disjoint_left.1 (A'.disjoint_hypPart_dsPart true) (o1.2.1 ▸ l) hyd
      · exact d₂.subset_photon l (Or.inr hyd)
  have R : IsReplaced A₁ A₂ A' B H₁ Z₁ H₂ Z₂ T Hm Hp Cm Cp _ F₁ F₂ := ⟨hV, hTV, fun _ => j4, j3, j1, a1, b1, a2, b2, a4, b4, a7, b7⟩
  refine ⟨B, F₁, F₂, _, R, a5, fun z => ?_, fun p hp z => ?_⟩
  · rw [b5]; exact (k' _).2
  · rw [(R.ends hP h₁ h₂ hε _ _).1, (R.ends hP h₁ h₂ hε _ _).2, a5, b5, hk']
    exact hh₀.ends p hp (k z)

/-- The circles of the model sphere `𝔢(L)` have collars. -/
theorem hasCollar_susp {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .hypPlus)
    {T Hm Hp Cm Cp : Set (BiSusp L)} (hP : Thierry.RegularPicture Δ.suspStructure T Hm Hp Cm Cp) : HasCollar Hm Cm ∧ HasCollar Hp Cp := by
  have hS := AnnulusIso.isRegularSphere_susp Δ hp
  haveI : T2Space (BiSusp L) := hS.surface.1.t2Space
  obtain ⟨d₁, d₂⟩ := lightDiscs hS hP
  obtain ⟨o1, o2, -, o4⟩ := IsReplaced.parts_old hP
  have hph : Δ.suspStructure.photonPart ⊆ Δ.suspStructure.singᶜ := fun y hy => by
    rw [o4] at hy
    exact hy.elim (d₁.regular y) (d₂.regular y)
  have hdis : ∀ {H Z H' Z' : Set (BiSusp L)} {b : Bool}, IsLightDisc Δ.suspStructure H Z b → IsLightDisc Δ.suspStructure H' Z' (!b) → Disjoint Z Z' →
      Disjoint Z (closure H') := fun {H Z H' Z' b} l l' hZ => by
    rw [Set.disjoint_left]
    intro y hy hy'
    rcases l'.mem_closure.1 hy' with h5 | h5
    · have h6 := PhotonSides.hypRegions_subset l'.region h5
      cases b
      · exact l.subset_photon hy (Or.inl (Or.inl h6))
      · exact l.subset_photon hy (Or.inl (Or.inr h6))
    · exact Set.disjoint_left.1 hZ hy h5
  have key := fun (b : Bool) {Z Z' : Set (BiSusp L)} => CollaredDisc.exists_collar (A := Δ.suspStructure) Δ hp
    (Θ := OpenPartialHomeomorph.ofSet _ Δ.suspStructure.isOpen_compl_sing) (fun _ h => h) (fun _ h => h) (fun _ _ _ => Iff.rfl) hph hph (Z := Z) (Z' := Z') (b := b)
  constructor
  · have := key false d₁.isConnected d₁.isCompact.isClosed d₂.isCompact.isClosed hP.disjoint o4 (by rw [o1]; exact fun z hz => d₁.mem_closure.2 (Or.inr hz))
      (by show Disjoint Cm (closure (Δ.suspStructure.hypPart true)); rw [o2]; exact hdis d₁ d₂ hP.disjoint)
    rw [o1] at this; exact this
  · have := key true d₂.isConnected d₂.isCompact.isClosed d₁.isCompact.isClosed hP.disjoint.symm (by rw [o4, union_comm])
      (by rw [o2]; exact fun z hz => d₂.mem_closure.2 (Or.inr hz)) (by show Disjoint Cp (closure (Δ.suspStructure.hypPart false)); rw [o1]; exact hdis d₂ d₁ hP.disjoint.symm)
    rw [o2] at this; exact this

/-- An elliptic or central lifted holonomy of a circle has a positive real angle. -/
theorem angle_pos {f : GTilde} (hf : HasHolonomy A₁ Z₁ f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) : 0 < GTilde.angle f := by
  letI := A₁.regChartedSpace
  haveI := A₁.hasGroupoid_reg
  obtain ⟨hC, E, D, -, -, hm, -, hD⟩ := hf
  have h0 : D 0 < f (D 0) := by rw [← hD]; exact hm (by norm_num)
  refine GTilde.angle_pos_of_forall_ne (fun x hx => ?_) h0
  rcases he with he | he
  · exact he.apply_ne x hx
  · have h1 : f ∈ GTilde.toPSL.ker := he
    rw [GTilde.ker_toPSL, Subgroup.mem_zpowers_iff] at h1
    obtain ⟨n, rfl⟩ := h1
    rw [GTilde.delta_zpow_apply] at hx h0
    linarith

/-- The images of a disc and of its circle. -/
theorem image_disc {W S : Type*} [TopologicalSpace W] [TopologicalSpace S] {A₀ : SingularHSStructure W} {A' : SingularHSStructure S} {H Z : Set W} {b : Bool} {H' Z' : Set S}
    {F : OpenPartialHomeomorph W S} (l : IsLightDisc A₀ H Z b) (l' : IsLightDisc A' H' Z' b) (s1 : closure H ⊆ F.source) (s2 : closure H' ⊆ F.target)
    (s3 : ∀ x ∈ F.source, F x ∈ H' ↔ x ∈ H) (s4 : ∀ x ∈ F.source, F x ∈ closure H' ↔ x ∈ closure H) : F '' H = H' ∧ F '' Z = Z' := by
  have s5 : ∀ x ∈ F.source, F x ∈ Z' ↔ x ∈ Z := fun x hx => by
    constructor
    · intro h5
      exact (l.mem_closure.1 ((s4 x hx).1 (l'.mem_closure.2 (Or.inr h5)))).resolve_left fun h6 => l'.disjoint ((s3 x hx).2 h6) h5
    · intro h5
      exact (l'.mem_closure.1 ((s4 x hx).2 (l.mem_closure.2 (Or.inr h5)))).resolve_left fun h6 => l.disjoint ((s3 x hx).1 h6) h5
  constructor
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (s3 x (s1 (subset_closure hx))).2 hx
    · intro hy
      have hyt := s2 (subset_closure hy)
      exact ⟨F.symm y, (s3 _ (F.map_target hyt)).1 (by rw [F.right_inv hyt]; exact hy), F.right_inv hyt⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (s5 x (s1 (l.mem_closure.2 (Or.inr hx)))).2 hx
    · intro hy
      have hyt := s2 (l'.mem_closure.2 (Or.inr hy))
      exact ⟨F.symm y, (s5 _ (F.map_target hyt)).1 (by rw [F.right_inv hyt]; exact hy), F.right_inv hyt⟩

/-- **Two discs and a projective isomorphism of their circles of light make a collision.**
`H₁` a past disc, `H₂` a future disc, with their circles of light `Z₁`, `Z₂` (`IsLightDisc`); `h : Z₁ ≃ₜ Z₂` a projective isomorphism; the lifted
holonomy of `Z₁` elliptic, or a power of `δ`; `ε = ±1` a family of light rays. There is a sphere `(S, B)` with two open homeomorphisms
`F₁`, `F₂` from neighbourhoods of the closed discs such that
(1) `B` is a causal HS-sphere, causally regular (situation 1 of the classification), all its singular points are time-like;
(2) its picture is: past disc `F₁(H₁)`, future disc `F₂(H₂)`, circles `F₁(Z₁)` and `F₂(Z₂)`, one annulus `T`; `F₁`, `F₂` are isomorphisms;
(3) the ray of the family `ε` through `p ∈ T` comes from `F₁ z` if and only if it goes to `F₂ (h z)`.
Each `F₁ z` is the past end of a ray, so the sphere determines `h`, once the family is chosen. The other family gives `h` followed by the turn
of `−2πε`, which is another map if `2π` is not a multiple of the total angle (`GX.ScatterGlue.IsCollision.other_family`, `turn_eq_iff`). -/
theorem exists_collision (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) {h : Z₁ ≃ₜ Z₂} (hh : IsProj A₁ A₂ false true h)
    {f : GTilde} (hf : HasHolonomy A₁ Z₁ f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) {ε : ℝ} (hε : ε ^ 2 = 1) :
    ∃ (S : Type) (_ : TopologicalSpace S) (B : SingularHSStructure S) (T : Set S) (F₁ : OpenPartialHomeomorph X S) (F₂ : OpenPartialHomeomorph Y S),
      IsRegularSphere B ∧ closure H₁ ⊆ F₁.source ∧ closure H₂ ⊆ F₂.source ∧ A₁.IsIso B F₁ ∧ A₂.IsIso B F₂ ∧
      Thierry.RegularPicture B T (F₁ '' H₁) (F₂ '' H₂) (F₁ '' Z₁) (F₂ '' Z₂) ∧
      ∀ p ∈ T, ∀ z : Z₁, PastEnd B ε p (F₁ z) ↔ FutureEnd B ε p (F₂ (h z)) := by
  obtain ⟨L, _, C, Δ, T, Hm, Hp, Cm, Cp, hp, hθ, hS, hP⟩ := LiteralSphere.exists_model (angle_pos hf he)
  obtain ⟨c₁, c₂⟩ := hasCollar_susp Δ hp hP
  obtain ⟨d₁, d₂⟩ := lightDiscs hS hP
  obtain ⟨y1, -, -, -⟩ := hS.annulus hP
  -- the past circle of the model has the same holonomy, up to conjugation
  obtain ⟨f', hf', he', hθ'⟩ := AnnulusIso.isEllipticOfAngle_susp Δ (minkQ_lt_zero_of_mem_hypPiece (b := true) hp) y1
  have hf'' := (AnnulusIso.hasSideHolonomy_iff_hasHolonomy y1 d₁.regular).1 hf'
  obtain ⟨k, hk⟩ := exists_isProj h₁ d₁ hf hf'' (GTilde.exists_conj_of_angle_eq he he' (by rw [hθ', hθ]))
  obtain ⟨E₀, D, hD⟩ := AnnulusFullTurn.exists_isDev h₁.isPhotonCircle
  have hE : Cov A₁ Z₁ false (AnnulusFullTurn.regSetHomeo h₁.regular ∘ E₀) D := (cov_iff_isDev h₁).2 (by
    have : (AnnulusFullTurn.regSetHomeo h₁.regular).symm ∘ AnnulusFullTurn.regSetHomeo h₁.regular ∘ E₀ = E₀ := by ext s; simp
    rw [this]; exact hD)
  obtain ⟨B, F₁, F₂, V, R, r1, r2, r3⟩ := exists_replaced hS hP c₁ c₂ h₁ h₂ hh hk hE hε
  obtain ⟨m1, m2⟩ := image_disc h₁ d₁ R.source₁ R.target₁ R.disc₁ R.closed₁
  obtain ⟨m3, m4⟩ := image_disc h₂ d₂ R.source₂ R.target₂ R.disc₂ R.closed₂
  refine ⟨BiSusp L, inferInstance, B, T, F₁, F₂, R.isRegularSphere hS hP h₁ h₂, R.source₁, R.source₂, R.iso₁, R.iso₂, ?_, r3⟩
  rw [m1, m2, m3, m4]
  exact R.picture hS hP h₁ h₂

end Main

/-! ## 4. The projective maps of record, and the converse -/

section Record

variable {X Y S : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] {A : SingularHSStructure X} {A₂ : SingularHSStructure Y}
  {H₁ Z₁ H₂ Z₂ : Set X}

/-- Every light disc has a developing pair of its circle. -/
theorem IsLightDisc.exists_cov {b : Bool} (h : IsLightDisc A H₁ Z₁ b) : ∃ E D, Cov A Z₁ b E D := by
  obtain ⟨E₀, D, hD⟩ := AnnulusFullTurn.exists_isDev h.isPhotonCircle
  refine ⟨AnnulusFullTurn.regSetHomeo h.regular ∘ E₀, D, (cov_iff_isDev h).2 ?_⟩
  have : (AnnulusFullTurn.regSetHomeo h.regular).symm ∘ AnnulusFullTurn.regSetHomeo h.regular ∘ E₀ = E₀ := by ext s; simp
  rw [this]; exact hD

/-- **`IsProj` is the library's notion**, `GX.EndsProjective.IsProjIso`, where that one is defined: for the past and the future circle of one surface. -/
theorem isProj_iff_isProjIso (h₁ : IsLightDisc A H₁ Z₁ false) (h₂ : IsLightDisc A H₂ Z₂ true) (h : Z₁ ≃ₜ Z₂) :
    IsProj A A false true h ↔ EndsProjective.IsProjIso A Z₁ Z₂ h := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  obtain ⟨E, D, hE⟩ := h₁.exists_cov
  constructor
  · intro hh
    obtain ⟨hC, l1⟩ := (cov_iff_isDev h₁).1 hE
    obtain ⟨hC', l2⟩ := (cov_iff_isDev h₂).1 (hh.cov hE h₁.regular)
    letI := hC.rp1ChartedSpace
    letI := hC'.rp1ChartedSpace
    exact ⟨h₁.regular, h₂.regular, hC, hC', EndsProjective.isGXMorphism_both _ l1.1 l1.2.2 l2.2.2⟩
  · rintro ⟨_, _, hC, hC', l1, -⟩
    letI := hC.rp1ChartedSpace
    haveI := hC.rp1_hasGroupoid
    letI := hC'.rp1ChartedSpace
    haveI := hC'.rp1_hasGroupoid
    obtain ⟨_, l2⟩ := (cov_iff_isDev h₁).1 hE
    exact isProj_of_cov hE ((cov_iff_isDev h₂).2 ⟨hC', EndsProjective.isPeriodicCover_homeomorph_comp
      ((AnnulusFullTurn.regSetHomeo h₁.regular).trans (h.trans (AnnulusFullTurn.regSetHomeo h₂.regular).symm)) l2.1, l2.2.1,
      l2.2.2.comp_rp1Iso l1 l2.1.isCoveringMap.continuous⟩)

/-- **The converse**: in every causally regular sphere with time-like singular points the two discs are light discs, and the map of the
`ε`-leaves between their circles is projective. So every such sphere gives two discs and an `h`. If the holonomy of its circles is elliptic or a power of
`δ`, they are data for `GX.ScatterGlue.exists_collision`; the sphere made from them is the given one, `GX.ScatterGlue.iso_of_eq`. -/
theorem isProj_of_leaves {A' : SingularHSStructure S} {T Hm Hp Cm Cp : Set S} (hS : IsRegularSphere A') (hP : Thierry.RegularPicture A' T Hm Hp Cm Cp)
    {ε : ℝ} (hε : ε ^ 2 = 1) : ∃! h : Cm ≃ₜ Cp, IsProjectiveEnds A' T Cm Cp ε h ∧ IsProj A' A' false true h := by
  obtain ⟨d₁, d₂⟩ := lightDiscs hS hP
  obtain ⟨y1, y2, -, -⟩ := hS.annulus hP
  obtain ⟨h₀, hh₀, hu⟩ := EndsProjective.existsUnique_projectiveEnds y1 y2 hε
  exact ⟨h₀, ⟨hh₀, (isProj_iff_isProjIso d₁ d₂ h₀).2 (hh₀.isProjIso y1 y2 d₁.regular d₂.regular)⟩, fun h hh => hu h hh.1⟩

/-- **Two discs of the same total angle make collisions**: if the lifted holonomies of the two circles are elliptic, or powers of `δ`, with the same real
angle, there are projective isomorphisms `h` of the circles; each of them gives a collision by `GX.ScatterGlue.exists_collision`. Conversely a
projective `h` carries the lifted holonomies. -/
theorem exists_isProj_of_angle {H₂ Z₂ : Set Y} (h₁ : IsLightDisc A H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) {f f' : GTilde}
    (hf : HasHolonomy A Z₁ f) (hf' : HasHolonomy A₂ Z₂ f') (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1)
    (he' : GTilde.IsElliptic f' ∨ GTilde.toPSL f' = 1) (hθ : GTilde.angle f = GTilde.angle f') : ∃ h : Z₁ ≃ₜ Z₂, IsProj A A₂ false true h :=
  exists_isProj h₁ h₂ hf hf' (GTilde.exists_conj_of_angle_eq he he' hθ)

end Record

/-! ## 5. Instances: two particles into two -/

section Instances

open GX.HSTri

variable {X : Type*} [TopologicalSpace X] {A : SingularHSStructure X} {H Z : Set X} {b : Bool}

/-- **The mirror image** of a light disc, for the antipodal structure: a past disc gives a future disc. -/
theorem IsLightDisc.neg (h : IsLightDisc A H Z b) : IsLightDisc A.neg H Z (!b) :=
  ⟨h.surface.neg, by rw [SingularHSStructure.hypRegions_neg, Bool.not_not]; exact h.region, h.disc, h.compact, h.frontier, h.circle, h.regular⟩

/-- The identity of the circle is projective from a disc to its mirror image. -/
theorem isProj_neg : IsProj A A.neg b (!b) (Homeomorph.refl Z) := fun z e he hz e' he' hz' => by
  obtain ⟨c, hc, rfl⟩ := he'
  rw [SingularHSStructure.negChart_source] at hz'
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he c hc) hz hz'
  refine ⟨g, ?_⟩
  filter_upwards [continuous_subtype_val.continuousAt.eventually hg] with y hy
  rw [SingularHSStructure.negChart_apply]
  show -(c y) = _
  rw [hy, sg, if_neg (by cases b <;> simp)]

/-- A singular point with a time-like link of cone angle `θ`: a particle of angle `θ`. -/
def HasParticle (A : SingularHSStructure X) (x : X) (θ : ℝ) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧ Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) < 0 ∧ C.coneAngle = θ

/-- **Two particles into two.** `γ > 0`, `β_i, β'_i < π`, `β₁ + β₂ > π + γ` and `β'₁ + β'₂ > π + γ`. There is a collision, a causal sphere causally regular,
with exactly four singular points: in the past disc two particles of angles `2β₁`, `2β₂`, in the future disc two particles of angles `2β'₁`,
`2β'₂`. In the proof the two discs are those of the spheres « two into one » of `GX.HSTri.HSTriangle`, and the total angle is `2γ`; the
statement does not say it. -/
theorem two_into_two {γ : ℝ} (hγ : 0 < γ) {β β' : Fin 2 → ℝ} (hβ : ∀ i, β i < Real.pi) (hβ' : ∀ i, β' i < Real.pi) (h1 : γ + Real.pi < β 0 + β 1)
    (h2 : γ + Real.pi < β' 0 + β' 1) : ∃ (S : Type) (_ : TopologicalSpace S) (B : SingularHSStructure S) (p q : Fin 2 → S),
      IsRegularSphere B ∧ B.sing = range p ∪ range q ∧ Function.Injective p ∧ Function.Injective q ∧
      (∀ i, p i ∈ B.hypPart false ∧ HasParticle B (p i) (2 * β i)) ∧ ∀ i, q i ∈ B.hypPart true ∧ HasParticle B (q i) (2 * β' i) := by
  -- the past disc of a triangle, and its circle
  have key : ∀ {β : Fin 2 → ℝ}, (∀ i, β i < Real.pi) → γ + Real.pi < β 0 + β 1 → ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M) (H Z : Set M)
      (v : Fin 2 → M) (f : GTilde), IsLightDisc A H Z false ∧ HasHolonomy A Z f ∧ (GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) ∧ GTilde.angle f = 2 * γ ∧
        Function.Injective v ∧ A.sing ∩ H = range v ∧ ∀ i, HasParticle A (v i) (2 * β i) := by
    intro β hβ h1
    obtain ⟨T, t0, t1, t2⟩ := (HSTriangle.exists_angles_iff γ (β 0) (β 1)).2 ⟨hγ, hβ 0, hβ 1, h1⟩
    have hS := T.isRegularSphere
    obtain ⟨U, Hm, Hp, Cm, Cp, hP⟩ := hS.exists_picture
    obtain ⟨d₁, d₂⟩ := lightDiscs hS hP
    obtain ⟨y1, y2, -, -⟩ := hS.annulus hP
    obtain ⟨h₀, hh₀, -⟩ := EndsProjective.existsUnique_projectiveEnds y1 y2 (one_pow 2)
    have hf := ((hh₀.isProjIso y1 y2 d₁.regular d₂.regular).invariants.1 _).2 (T.hasHolonomy hP)
    obtain ⟨o1, o2, -, -⟩ := IsReplaced.parts_old hP
    have hv : ∀ i : Fin 2, vertex i.succ ∈ T.double.hypPart false := fun i => Or.inr (by
      have := T.vertex_mem_singPiece i.succ
      rwa [sgV, decide_eq_false (Fin.succ_ne_zero i)] at this)
    refine ⟨Dbl, inferInstance, T.double, Hm, Cm, fun i => vertex i.succ, _, d₁, hf, AnnulusIso.isElliptic_or_central_rot _, by rw [GTilde.angle_rot, t0],
      fun i j hij => Fin.succ_injective _ (vertex_injective hij), subset_antisymm ?_ ?_, fun i => ?_⟩
    · rintro _ ⟨⟨i, rfl⟩, hi⟩
      refine Fin.cases (fun hi => ?_) (fun j _ => ⟨j, rfl⟩) i hi
      have h0 : vertex 0 ∈ T.double.hypPart true := Or.inr (by have := T.vertex_mem_singPiece 0; rwa [sgV, decide_eq_true rfl] at this)
      rw [← o1] at hi
      exact absurd hi (Set.disjoint_left.1 T.double.disjoint_hypPart h0)
    · rintro _ ⟨i, rfl⟩
      exact ⟨⟨_, rfl⟩, o1 ▸ hv i⟩
    · refine ⟨_, inferInstance, _, T.isApexLink i.succ, minkQ_ellLink _ _, ?_⟩
      rw [coneAngle_ellLink]
      fin_cases i
      · show 2 * T.angle 1 = 2 * β 0; rw [t1]
      · show 2 * T.angle 2 = 2 * β 1; rw [t2]
  obtain ⟨M, _, A, H, Z, v, f, d, hf, he, hθ, v1, v2, v3⟩ := key hβ h1
  obtain ⟨M', _, A', H', Z', v', f', d', hf', he', hθ', v1', v2', v3'⟩ := key hβ' h2
  -- the mirror image of the second one is a future disc, with the same holonomy
  have dn : IsLightDisc A'.neg H' Z' true := d'.neg
  have hfn : HasHolonomy A'.neg Z' f' := (isProj_neg (A := A') (b := false)).hasHolonomy d' dn hf'
  obtain ⟨h, hh⟩ := exists_isProj_of_angle d dn hf hfn he he' (hθ.trans hθ'.symm)
  obtain ⟨S, _, B, T, F₁, F₂, r1, r2, r3, r4, r5, r6, -⟩ := exists_collision d dn hh hf he (one_pow 2)
  obtain ⟨o1, o2, -, -⟩ := IsReplaced.parts_old r6
  have hvH : ∀ i, v i ∈ H := fun i => (v2 ▸ mem_range_self i : v i ∈ A.sing ∩ H).2
  have hvH' : ∀ i, v' i ∈ H' := fun i => (v2' ▸ mem_range_self i : v' i ∈ A'.sing ∩ H').2
  have hvs : ∀ i, v i ∈ A.sing := fun i => (v2 ▸ mem_range_self i : v i ∈ A.sing ∩ H).1
  have hvs' : ∀ i, v' i ∈ A'.sing := fun i => (v2' ▸ mem_range_self i : v' i ∈ A'.sing ∩ H').1
  refine ⟨S, inferInstance, B, F₁ ∘ v, F₂ ∘ v', r1, subset_antisymm (fun y hy => ?_) ?_, fun i j hij => v1 (F₁.injOn (r2 (subset_closure (hvH i))) (r2 (subset_closure (hvH j))) hij),
    fun i j hij => v1' (F₂.injOn (r3 (subset_closure (hvH' i))) (r3 (subset_closure (hvH' j))) hij), fun i => ⟨o1 ▸ ⟨_, hvH i, rfl⟩, ?_⟩, fun i => ⟨o2 ▸ ⟨_, hvH' i, rfl⟩, ?_⟩⟩
  · obtain ⟨b, hb⟩ := r1.timelike y hy
    have hb' : y ∈ B.hypPart b := Or.inr hb
    cases b
    · rw [o1] at hb'
      obtain ⟨x, hx, rfl⟩ := hb'
      have hxs := (r4.1 x (r2 (subset_closure hx))).1 hy
      have : x ∈ range v := v2 ▸ ⟨hxs, hx⟩
      obtain ⟨i, rfl⟩ := this
      exact Or.inl ⟨i, rfl⟩
    · rw [o2] at hb'
      obtain ⟨x, hx, rfl⟩ := hb'
      have hxs : x ∈ A'.sing := (r5.1 x (r3 (subset_closure hx))).1 hy
      have : x ∈ range v' := v2' ▸ ⟨hxs, hx⟩
      obtain ⟨i, rfl⟩ := this
      exact Or.inr ⟨i, rfl⟩
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (r4.1 _ (r2 (subset_closure (hvH i)))).2 (hvs i)
    · exact (r5.1 _ (r3 (subset_closure (hvH' i)))).2 (hvs' i)
  · obtain ⟨L, _, C, l1, l2, l3⟩ := v3 i
    exact ⟨L, inferInstance, C, (ConeRecut.isApexLink_iff_of_isIso r4 (r2 (subset_closure (hvH i))) C).2 l1, l2, l3⟩
  · obtain ⟨L, _, C, l1, l2, l3⟩ := v3' i
    exact ⟨L, inferInstance, C.neg, (ConeRecut.isApexLink_iff_of_isIso r5 (r3 (subset_closure (hvH' i))) C.neg).2 l1.neg, by
      show Causal.Flat.minkQ (((-C.pt : HS 2)) : Causal.Minkowski 2) < 0
      rw [coe_neg_sphere, Causal.Flat.minkQ_neg]; exact l2, (GammaLinkCircle.coneAngle_neg C).trans l3⟩

/-- **The numbers of the course**: two particles of `270°` come in; two particles of `252°` and `288°` go out. The total angle is `144° = 4π/5` by the
construction; the statement does not say it. By hand the relative rapidities are given by `cosh η = 1.6180`, `cosh η' = 1.6498`. -/
theorem example_two_into_two : ∃ (S : Type) (_ : TopologicalSpace S) (B : SingularHSStructure S) (p q : Fin 2 → S),
    IsRegularSphere B ∧ B.sing = range p ∪ range q ∧ Function.Injective p ∧ Function.Injective q ∧
    (∀ i, p i ∈ B.hypPart false ∧ HasParticle B (p i) (3 * Real.pi / 2)) ∧
    q 0 ∈ B.hypPart true ∧ HasParticle B (q 0) (7 * Real.pi / 5) ∧ q 1 ∈ B.hypPart true ∧ HasParticle B (q 1) (8 * Real.pi / 5) := by
  have hpi := Real.pi_pos
  obtain ⟨S, _, B, p, q, h1, h2, h3, h4, h5, h6⟩ := two_into_two (γ := 2 * Real.pi / 5) (by positivity) (β := fun _ => 3 * Real.pi / 4)
    (β' := ![7 * Real.pi / 10, 4 * Real.pi / 5]) (fun _ => by linarith) (fun i => by fin_cases i <;> simp <;> linarith) (by linarith) (by simp; linarith)
  refine ⟨S, inferInstance, B, p, q, h1, h2, h3, h4, fun i => ?_, (h6 0).1, ?_, (h6 1).1, ?_⟩
  · have := h5 i
    rwa [show 2 * (3 * Real.pi / 4) = 3 * Real.pi / 2 by ring] at this
  · have := (h6 0).2
    simp only [Matrix.cons_val_zero] at this
    rwa [show 2 * (7 * Real.pi / 10) = 7 * Real.pi / 5 by ring] at this
  · have := (h6 1).2
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
    rwa [show 2 * (4 * Real.pi / 5) = 8 * Real.pi / 5 by ring] at this

end Instances

end GX.ScatterGlue
