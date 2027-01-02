import GX.BBS.ScatterPairLeast
import GX.BBS.ScatterTwoTwo

/-!
# A disc of two particles is the one of a triangle: the scattering space for one or two particles on each side

Research target `T-gx-scatter-pair-double` (`roadmap/roadmap.toml`), for the introduction and Chapter 8 of `lectures/particles`. Third file, after `GX.BBS.ScatterPairCut` and `GX.BBS.ScatterPairLeast`. Source:
`lectures/particles/audit/dossier-5-scattering.md`, § 4.1 to § 4.3 and § 10, F7. No ledger label is claimed. 0 `sorry`.

> Every disc with two particles is a double: of the convex region of `ℍ²` bounded by the segment `[p₁p₂]` of length `η` and two half-lines which make the angles `β₁`, `β₂` with it. (dossier 5, § 4.1)
> `𝒮(2β₁, 2β₂; 2γ)` is one point if `γ + π < β₁ + β₂`, and is empty if not. (§ 4.2) Two into two: an open annulus, with the coordinates `Θ` and the twist `s ∈ ℝ/Θℤ`. (§ 4.3)

## Main declarations (namespace `GX.ScatterPair`)

* `exists_triangle`, **the disc is the one of a triangle**: a past disc with its circle of light, elliptic of real angle `Θ`, and exactly two particles of angles `2β`, `2β'` less than `2π`. Then `β + β' > π + Θ/2`, and there are
  a triangle `T` of `HS²` of angles `Θ/2`, `β`, `β'` and an isomorphism, defined near the closed disc, onto the past disc of the double of `T`, which keeps the names of the particles. By `GX.HSTri.HSTriangle.cos_angle_zero`, `cos (Θ/2) = Δ`
  for the distance `η` of the two past vertices of `T`, the relative rapidity; `GX.Scatter.existsUnique_rapidity`: one `η` for each `Θ`.
* `exists_isDiscMap_two`, **uniqueness**: two such discs with the same three angles are isomorphic, with the names; past or future.
* `exists_isDiscMap_one`: for discs with one particle, every projective map of the circles extends to the discs.
* `two_into_one_unique`, **two into one**: two causally regular spheres with two past particles and a future one, of the same three angles, are isomorphic, with the names. Existence: `GX.HSTri.HSTriangle.exists_angles_iff`.
* `two_into_two_classification`, **two into two, the whole scattering space**: each collision has one total angle `Θ`, with `β₀ + β₁ > π + Θ/2` and `β'₀ + β'₁ > π + Θ/2`, and is the collision of twist `s` of the family
  `GX.ScatterGlue.TwoTwo Θ β β'` for one and only one `s ∈ ℝ/Θℤ`. These families exist for all these `Θ`: `GX.ScatterGlue.nonempty_twoTwo`. So, for named particles of given angles, the collisions are the pairs `(Θ, s)`.
* `lt_of_regular`: on a causally regular sphere the holonomies of the circles have no fixed point, so that no hypothesis on the circles is needed for spheres.
* `triangle_data`, `seenOutward_edge`: in the double of a triangle each past particle is seen outward, along the edge from the vertex of angle `Θ/2`.

## The proof

*The disc.* By the two other files, one of the two particles is seen from the photon behind it, at a distance which the three angles give. In the disc of a triangle this is true for both, along the edges. So the two discs are cut
in the same way, the holonomies after the cut are equal, the last particle is at the centre of this holonomy in both, and after the second cut both are `ℍ²`. No metric is compared, and no disc is written as a double.
*Near the circle.* An isomorphism of the closed discs is projective on the circles, and the collar (`GX.ScatterGlue.exists_collarIso`) extends it.
*The collisions.* The two discs of a collision are those of the family, so the collision is a gluing of them, and the gluings are the rotations (`GX.ScatterGlue.isProj_iff_add`).

## Hypothesis checklist

| target | here |
|---|---|
| « every disc with its circle of light, of elliptic type » | ✓ `GX.ScatterGlue.IsLightDisc`, a region with a collar; `GX.GTilde.IsElliptic` |
| « exactly two massive particles of angles less than `2π` » | ✓ `H ∩ 𝒮 = {x, x'}`, `x ≠ x'`, `β, β' ∈ ]0, π[` |
| « half of the double of a triangle » | ✓ the past disc of `GX.HSTri.SideTriangle.double`. That it is the double of the region of ℍ² between the segment and two half-lines is by hand |
| « determined by the two angles and the total angle » | ✓ with names, for both signs |
| « when two particles make one, the three angles determine the collision » | ✓ `two_into_one_unique` |

## SCOPE (disclosed)

* **(a) The hyperbolic circle** (two particles which make a black hole) and the parabolic one are not treated: the development of the circle is not onto, and the cuts do not end at `ℍ²`.
* **(b) The names** are kept. Without names see SCOPE (b) of `GX.BBS.ScatterTwoTwo`.
* **(c) A set, not a space.** The correspondence with the pairs `(Θ, s)` is a bijection for each choice of a family `D` for each `Θ`; no topology is put on the collisions. That another family changes `s` by a constant is by hand: by `exists_isDiscMap_two` its discs are the same, and an
  angle on a circle is unique up to an origin.
* **(d)** One triangle up to isometry for given angles: `GX.PairTable`. An isomorphism keeps the orientation.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on `GX.BBS.ScatterPairLeast`, `GX.BBS.ScatterTwoTwo` and the strict `GX.Lorentz.HSTriangle`.
-/

noncomputable section

open Set Filter Topology

namespace GX.ScatterPair

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt bdPt_mem)
open GX.ConeRecutCircle
open GX.ScatterGlue (HasParticle IsLightDisc Cov IsDiscMap)
open GX.EndsProjective (HasHolonomy)

/-! ## 10. From the closed disc to a neighbourhood -/

section Extend

universe u w

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde}
  {N : Type w} [TopologicalSpace N] {B : SingularHSStructure N} {K W : Set N} {E₂ : ℝ → N} {D₂ : ℝ → ℝ} {Φ : M → N}

/-- A disc with its circle of light, elliptic, in the frame where the holonomy is a rotation about the centre. -/
theorem exists_isDevDisc (l : IsLightDisc A H Z b) {f : GTilde} (hf : HasHolonomy A Z f) (he : GTilde.IsElliptic f) :
    ∃ (E : ℝ → Z) (D : ℝ → ℝ), Cov A Z b E D ∧ IsDevDisc A H Z b (fun s => (E s : M)) D (GTilde.rot (GTilde.angle f)) := by
  have hπ := Real.pi_pos
  obtain ⟨E, D, h1, h2, h3⟩ := ScatterGlue.exists_cov_rot l hf (Or.inl he) rfl
  have h0 := ScatterGlue.angle_pos hf (Or.inl he)
  have hP := ScatterProduct.isHypSidePair_of_cov l h1
  have h4 : ∀ s, D (s + 1) = GTilde.rot (GTilde.angle f) (D s) := fun s => by rw [h3, GTilde.rot_apply]
  refine ⟨E, D, h1, l.surface, l.region, l.compact, hP, h2, surjective_of_lt hP.contD h4 fun y => ?_, h4, fun s => l.regular _ (E s).2⟩
  rw [GTilde.rot_apply]
  have : 0 < GTilde.angle f / (2 * Real.pi) := by positivity
  linarith

/-- **An isomorphism of the closed discs is defined near them.** -/
theorem IsSame.exists_isDiscMap (s : IsSame A H E D B K E₂ D₂ Φ) (l : IsLightDisc A H Z b) (l₂ : IsLightDisc B K W b) (h : IsDevDisc A H Z b E D f) (h₂ : IsDevDisc B K W b E₂ D₂ f)
    {E₀ : ℝ → Z} (hE₀ : Cov A Z b E₀ D) (hEE : ∀ u, (E₀ u : M) = E u) :
    ∃ P : OpenPartialHomeomorph M N, IsDiscMap A B H K P ∧ ∀ m ∈ closure H, P m = Φ m := by
  classical
  haveI := l.surface.1.t2Space
  haveI := l₂.surface.1.t2Space
  have hHo := l.surface.isOpen_of_mem_hypRegions l.region
  have hKo := l₂.surface.isOpen_of_mem_hypRegions l₂.region
  have hZcl : ∀ z ∈ Z, z ∈ closure H := fun z hz => l.mem_closure.2 (Or.inr hz)
  have hZr : ∀ z ∈ Z, ∃ u, E u = z := fun z hz => by rw [← h.pair.range] at hz; exact hz
  -- the inverse of `D₂`
  have hD₂h : ∃ g : ℝ ≃ₜ ℝ, ∀ t, g t = D₂ t := by
    refine ⟨(h₂.mono.orderIsoOfSurjective D₂ h₂.onto).toHomeomorph, fun t => rfl⟩
  obtain ⟨g, hg⟩ := hD₂h
  have hgD : ∀ u, D₂ (g.symm (D u)) = D u := fun u => by rw [← hg, g.apply_symm_apply]
  have hΦE : ∀ u, Φ (E u) = E₂ (g.symm (D u)) := fun u => s.circle _ _ (hgD u).symm
  -- the map of the circles
  have hΦZ : ∀ z ∈ Z, Φ z ∈ W := fun z hz => by
    obtain ⟨u, rfl⟩ := hZr z hz
    rw [hΦE, ← h₂.pair.range]; exact mem_range_self _
  haveI : CompactSpace Z := isCompact_iff_compactSpace.1 l.isCompact
  let k : Z ≃ₜ W := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun z : Z => (⟨Φ z, hΦZ z z.2⟩ : W)) ⟨fun z z' hzz => Subtype.ext (s.inj (hZcl z z.2) (hZcl z' z'.2) (congrArg Subtype.val hzz)), fun w => by
      obtain ⟨t, ht⟩ : (w : N) ∈ range E₂ := by rw [h₂.pair.range]; exact w.2
      obtain ⟨u, hu⟩ := h.onto (D₂ t)
      refine ⟨⟨E u, h.pair.range ▸ mem_range_self u⟩, Subtype.ext ?_⟩
      show Φ (E u) = w
      rw [s.circle u t hu, ht]⟩) ((s.cont.comp_continuous continuous_subtype_val fun z => hZcl z z.2).subtype_mk _)
  have hk : ∀ z : Z, (k z : N) = Φ z := fun _ => rfl
  have hc₂ : Cov B W b (k ∘ E₀) D := by
    refine ⟨EndsProjective.isPeriodicCover_homeomorph_comp k hE₀.cover, hE₀.cont, hE₀.isOpenMap, fun e he a hae => ?_⟩
    have e1 : ∀ u, (((k ∘ E₀) u : W) : N) = E₂ (g.symm (D u)) := fun u => by
      show (k (E₀ u) : N) = _
      rw [hk, hEE, hΦE]
    rw [e1] at hae
    obtain ⟨N', k', hk'⟩ := h₂.pair.side (g.symm (D a))
    obtain ⟨V, hVo, hV, -, -, G, hG⟩ := hk'.exists_chart_eq he hae univ_mem
    refine ⟨G, ?_⟩
    have hcc : Continuous fun u => g.symm (D u) := g.symm.continuous.comp hE₀.cont
    have h2 : Continuous fun t => bdPt b (D₂ t) := (continuous_bdPt b).comp h₂.pair.contD
    filter_upwards [hcc.continuousAt.eventually hk'.eq, hcc.continuousAt.eventually (h2.continuousAt.preimage_mem_nhds (hVo.mem_nhds hV))] with u h3 h4
    rw [e1, ← h3]
    have := (hG _ ⟨h4, bdPt_mem_closure b _⟩).2
    rw [show (rp1ToBd b (RP1.proj (D₂ (g.symm (D u)))) : HS 2) = bdPt b (D₂ (g.symm (D u))) from rfl, this, hgD]
  obtain ⟨Θ, t1, t2, t3, t4, t5, t6, t7⟩ := ScatterGlue.exists_collarIso l l₂ hE₀ hc₂
  -- near the circle the two maps are equal
  have hnear : ∀ z ∈ Z, ∀ᶠ m in 𝓝 z, m ∈ H → Θ m = Φ m := by
    intro z hz
    obtain ⟨u, rfl⟩ := hZr z hz
    obtain ⟨N', k₁, hk₁⟩ := h.pair.side u
    obtain ⟨e, he, hue⟩ := A.exists_chart (h.reg u)
    have hcomp := s.comp_isSideMap h.pair.isOpenMap h₂.pair.contD (hgD u).symm hk₁
    obtain ⟨V, hVo, huV, hVN, -, G, hG⟩ := hk₁.exists_chart_eq he hue (V := univ) univ_mem
    -- `k₁` in the source of `Θ`
    have h1 := hk₁.tendsto (Θ.open_source.mem_nhds (t1 hz))
    obtain ⟨O, hO, hOO⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    obtain ⟨O', hO'O, hO'o, huO'⟩ := mem_nhds_iff.1 hO
    have hk₂ := hk₁.mono (hk₁.isOpen.inter hO'o) ⟨hk₁.mem, huO'⟩ inter_subset_left
    have hsrc : ∀ σ ∈ (N' ∩ O') ∩ closure (HS.piece 2 (hypPiece b)), k₁ σ ∈ Θ.source := fun σ hσ => hOO ⟨hO'O hσ.1.2, hσ.2⟩
    have hsub : (N' ∩ O') ∩ HS.piece 2 (hypPiece b) ⊆ (N' ∩ O') ∩ closure (HS.piece 2 (hypPiece b)) := inter_subset_inter_right _ subset_closure
    have hside : IsSideMap B K b E₂ D₂ (g.symm (D u)) (N' ∩ O') fun σ => Θ (k₁ σ) := by
      refine ⟨hk₂.isOpen, by rw [hgD]; exact hk₂.mem, Θ.continuousOn.comp hk₂.cont hsrc, fun σ hσ τ hτ hst => hk₂.inj hσ hτ (Θ.injOn (hsrc σ hσ) (hsrc τ hτ) hst), ?_,
        fun σ hσ => (t6 _ (hsrc σ (hsub hσ))).2 (hk₂.maps hσ), ?_⟩
      · refine ⟨(Θ.continuousOn.comp hk₂.cont hsrc).mono hsub, fun σ hσ => ?_⟩
        have hσs := hsrc σ (hsub hσ)
        have hr := (hk₂.hs.2 σ hσ).1
        refine ⟨fun hc => hr ((t4.1 _ hσs).1 hc), fun e' he' hσe' => ?_⟩
        obtain ⟨e₁, he₁, hσe₁⟩ := A.exists_chart hr
        obtain ⟨G₁, hG₁⟩ := (hk₂.hs.2 σ hσ).2 e₁ he₁ hσe₁
        obtain ⟨g₁, hg₁⟩ := t4.2 _ hσs hr e₁ he₁ hσe₁ e' he' hσe'
        refine ⟨g₁ * G₁, ?_⟩
        have hc : Tendsto k₁ (𝓝[(N' ∩ O') ∩ HS.piece 2 (hypPiece b)] σ) (𝓝 (k₁ σ)) := hk₂.hs.1 σ hσ
        filter_upwards [hG₁, hc.eventually hg₁] with τ m1 m2
        rw [m2, m1, mul_smul]
      · have h3 : ∀ᶠ y in 𝓝 (D₂ (g.symm (D u))), ∃ u', D u' = y ∧ k₁ (bdPt b (D u')) = E u' := by
          rw [hgD]
          filter_upwards [h.pair.isOpenMap.image_mem_nhds hk₁.eq] with y hy
          obtain ⟨u', h4, h5⟩ := hy
          exact ⟨u', h5, h4⟩
        filter_upwards [h₂.pair.contD.continuousAt.eventually h3] with v hv
        obtain ⟨u', h4, h5⟩ := hv
        show Θ (k₁ (bdPt b (D₂ v))) = E₂ v
        have hz' : E u' ∈ Z := h.pair.range ▸ mem_range_self u'
        rw [← h4, h5, show Θ (E u') = k ⟨E u', hz'⟩ from t3 ⟨E u', hz'⟩, hk]
        exact s.circle u' v h4
    have g1 := h₂.pair.germ_eq l₂.surface hside hcomp
    rw [hgD] at g1
    -- read in the chart
    have hGu : e (E u) = G • bdPt b (D u) := by rw [← hk₁.apply]; exact (hG _ ⟨huV, bdPt_mem_closure b _⟩).2
    have hcG : Tendsto (fun m => G⁻¹ • e m) (𝓝 (E u)) (𝓝 (bdPt b (D u))) := by
      have h4 := ((continuous_const_smul G⁻¹ : Continuous fun σ : HS 2 => G⁻¹ • σ).tendsto (e (E u))).comp (e.continuousAt hue)
      rwa [hGu, inv_smul_smul] at h4
    obtain ⟨Q, hQ, hQQ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 g1
    filter_upwards [hcG.eventually hQ, hcG.eventually (hVo.mem_nhds huV), e.open_source.mem_nhds hue] with m m1 m2 m3 hm
    have hmh : G⁻¹ • e m ∈ HS.piece 2 (hypPiece b) := by
      obtain ⟨y, -, rfl⟩ := l.region
      have h5 : m ∈ A.hypPart b := connectedComponentIn_subset _ _ hm
      have h6 : m ∉ A.sing := fun hc => by
        have : e.source ⊆ A.singᶜ := fun q hq => by rw [← A.support_eq]; exact mem_support.2 ⟨e, he, hq⟩
        exact this m3 hc
      have h7 := h5.resolve_right fun hc => h6 (A.singPiece_subset_sing _ hc)
      rw [HS.smul_mem_piece_iff, HS.mem_piece_iff_region]
      exact (SingularHSStructure.mem_regPiece_iff_region he m3).1 h7
    obtain ⟨h5, h6⟩ := hG _ ⟨m2, subset_closure hmh⟩
    rw [smul_inv_smul] at h6
    have h7 : k₁ (G⁻¹ • e m) = m := e.injOn h5 m3 h6
    have h8 : Θ (k₁ (G⁻¹ • e m)) = Φ (k₁ (G⁻¹ • e m)) := hQQ ⟨m1, hmh⟩
    rwa [h7] at h8
  -- the glued map
  choose! O hO using fun z (hz : z ∈ Z) => mem_nhds_iff.1 (hnear z hz)
  set Ω' : Set M := ⋃ z ∈ Z, O z ∩ Θ.source
  have hΩ'o : IsOpen Ω' := isOpen_biUnion fun z hz => (hO z hz).2.1.inter Θ.open_source
  have hZΩ : Z ⊆ Ω' := fun z hz => mem_biUnion hz ⟨(hO z hz).2.2, t1 hz⟩
  have hΩ's : Ω' ⊆ Θ.source := fun m hm => by obtain ⟨z, hz, hm⟩ := mem_iUnion₂.1 hm; exact hm.2
  have hΩ'e : ∀ m ∈ Ω', m ∈ H → Θ m = Φ m := fun m hm hmH => by obtain ⟨z, hz, hm⟩ := mem_iUnion₂.1 hm; exact (hO z hz).1 hm.1 hmH
  let F : M → N := fun m => if m ∈ H then Φ m else Θ m
  have hFH : ∀ m ∈ H, F m = Φ m := fun m hm => if_pos hm
  have hFΩ : ∀ m ∈ Ω', F m = Θ m := fun m hm => by
    by_cases hmH : m ∈ H
    · rw [hFH m hmH, hΩ'e m hm hmH]
    · exact if_neg hmH
  have hΦK : ∀ m ∈ H, Φ m ∈ K := fun m hm => s.image ▸ mem_image_of_mem Φ hm
  have hinj : InjOn F (H ∪ Ω') := by
    have key : ∀ m ∈ H, ∀ m' ∈ Ω', F m = F m' → m = m' := fun m hm m' hm' hmm => by
      by_cases hm'H : m' ∈ H
      · rw [hFH m hm, hFH m' hm'H] at hmm
        exact s.inj (subset_closure hm) (subset_closure hm'H) hmm
      · rw [hFH m hm, hFΩ m' hm'] at hmm
        exact absurd ((t6 m' (hΩ's hm')).1 (hmm ▸ hΦK m hm)) hm'H
    rintro m (hm | hm) m' (hm' | hm') hmm
    · rw [hFH m hm, hFH m' hm'] at hmm
      exact s.inj (subset_closure hm) (subset_closure hm') hmm
    · exact key m hm m' hm' hmm
    · exact (key m' hm' m hm hmm.symm).symm
    · rw [hFΩ m hm, hFΩ m' hm'] at hmm
      exact Θ.injOn (hΩ's hm) (hΩ's hm') hmm
  have hevH : ∀ m ∈ H, F =ᶠ[𝓝 m] Φ := fun m hm => by filter_upwards [hHo.mem_nhds hm] with q hq using hFH q hq
  have hevΩ : ∀ m ∈ Ω', F =ᶠ[𝓝 m] Θ := fun m hm => by filter_upwards [hΩ'o.mem_nhds hm] with q hq using hFΩ q hq
  have hclK : closure K ⊆ Φ '' closure H := by
    have h1 : IsCompact (Φ '' closure H) := l.compact.image_of_continuousOn s.cont
    refine closure_minimal ?_ h1.isClosed
    rw [← s.image]; exact image_mono subset_closure
  have hmap : ∀ m ∈ H ∪ Ω', map F (𝓝 m) = 𝓝 (F m) := by
    rintro m (hm | hm)
    · rw [map_congr (hevH m hm), hFH m hm]
      haveI : CompactSpace (closure H) := isCompact_iff_compactSpace.1 l.compact
      have hce : IsClosedEmbedding ((closure H).restrict Φ) := (continuousOn_iff_continuous_restrict.1 s.cont).isClosedEmbedding fun q q' hqq => Subtype.ext (s.inj q.2 q'.2 hqq)
      have h1 := hce.isEmbedding.map_nhds_eq ⟨m, subset_closure hm⟩
      have h2 : map ((closure H).restrict Φ) (𝓝 ⟨m, subset_closure hm⟩) = map Φ (𝓝 m) := by
        rw [restrict_eq, ← Filter.map_map, ← nhdsWithin_eq_map_subtype_coe (subset_closure hm), nhdsWithin_eq_nhds.2 (mem_of_superset (hHo.mem_nhds hm) subset_closure)]
      rw [← h2, h1, range_restrict]
      exact nhdsWithin_eq_nhds.2 (mem_of_superset (hKo.mem_nhds (hΦK m hm)) (subset_closure.trans hclK))
    · rw [map_congr (hevΩ m hm), hFΩ m hm]
      exact Θ.map_nhds_eq (hΩ's hm)
  haveI : Nonempty M := ⟨E 0⟩
  obtain ⟨P, p1, p2, p3⟩ := ConeRecut.exists_chart_of_map_nhds (hHo.union hΩ'o) hinj hmap
  have hcl : closure H ⊆ H ∪ Ω' := fun m hm => (l.mem_closure.1 hm).imp id fun hm => hZΩ hm
  have hPΦ : ∀ m ∈ closure H, P m = Φ m := fun m hm => by
    rw [p3]
    rcases l.mem_closure.1 hm with hm | hm
    · exact hFH m hm
    · rw [hFΩ m (hZΩ hm), show Θ m = k ⟨m, hm⟩ from t3 ⟨m, hm⟩, hk]
  refine ⟨P, ⟨⟨fun m hm => ?_, fun m hm hms e he hme e' he' hme' => ?_⟩, by rw [p1]; exact hcl, ?_⟩, hPΦ⟩
  · rw [p3]; rw [p1] at hm
    rcases hm with hm | hm
    · rw [hFH m hm]; exact s.sing m hm
    · rw [hFΩ m hm]; exact t4.1 m (hΩ's hm)
  · rw [p3] at hme'; rw [p1] at hm
    rcases hm with hm | hm
    · obtain ⟨G, hG⟩ := s.iso m hm hms e he hme e' he' (by rw [← hFH m hm]; exact hme')
      refine ⟨G, ?_⟩
      filter_upwards [hG, hevH m hm] with q h1 h2
      rw [p3, h2, h1]
    · obtain ⟨G, hG⟩ := t4.2 m (hΩ's hm) hms e he hme e' he' (by rw [← hFΩ m hm]; exact hme')
      refine ⟨G, ?_⟩
      filter_upwards [hG, hevΩ m hm] with q h1 h2
      rw [p3, h2, h1]
  · rw [← s.image]; exact image_congr fun m hm => hPΦ m (subset_closure hm)

end Extend

end

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt bdPt_mem)
open GX.ConeRecut (pol sector)
open GX.ConeRecutCircle
open GX.ScatterGlue (HasParticle IsLightDisc Cov IsDiscMap IsAngle)
open GX.EndsProjective (HasHolonomy)
open GX.HSTri GX.TorusPillow

local notation "𝕄" => Causal.Minkowski 2

/-! ## 11. The disc of a triangle -/

section Triangle

variable (T : HSTriangle) {j j' : Fin 3} {γ : ℝ} [hF : Fact (0 < 2 * γ)] (h : T.toSideTriangle.IsPolar 0 j j' γ)

/-- The height `3π/4`. -/
def h34 : Icc (0 : ℝ) Real.pi := ⟨3 * Real.pi / 4, by positivity, by linarith [Real.pi_pos]⟩

theorem polarPt_h34 (a : ℝ) : polarPt a (3 * Real.pi / 4) = bdPt false ((a + Real.pi) / (2 * Real.pi)) := by
  have hπ := Real.pi_pos
  obtain ⟨c, hc, e⟩ := polarPt_eq_smul a (3 * Real.pi / 4)
  have h1 : Real.cos (3 * Real.pi / 4) = -(√2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have h2 : Real.sin (3 * Real.pi / 4) = √2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have h3 : (bdPt false ((a + Real.pi) / (2 * Real.pi)) : 𝕄) = mink3 (-1) (Real.cos a) (Real.sin a) := by
    rw [coe_bdPt, show 2 * Real.pi * ((a + Real.pi) / (2 * Real.pi)) = a + Real.pi by field_simp, Real.cos_add_pi, Real.sin_add_pi]
    apply mink3_ext <;> simp [sgn]
  have h4 : (polarPt a (3 * Real.pi / 4) : 𝕄) = (c * (√2 / 2)) • (bdPt false ((a + Real.pi) / (2 * Real.pi)) : 𝕄) := by
    rw [e, h3, h1, h2]
    apply mink3_ext
    · simp
    · simp; ring
    · simp; ring
  have h5 : 0 < c * (√2 / 2) := by positivity
  have h6 := congrArg norm h4
  rw [norm_smul, norm_raySphere, norm_raySphere, mul_one, Real.norm_of_nonneg h5.le] at h6
  rw [← h6, one_smul] at h4
  exact Subtype.ext h4

include h in
/-- The past photons are over the triangle less the side opposite to `v₀`. -/
theorem mem_Pv (σ : AddCircle (2 * γ)) : BiSusp.mk σ h34 ∈ T.toSideTriangle.Pv 0 γ := by
  have hπ := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * γ := hF.out
  have hnorm : ‖σ‖ ≤ γ := by
    have := AddCircle.norm_le_half_period (2 * γ) hF.out.ne' (x := σ)
    rw [abs_of_pos hF.out] at this; linarith
  show 0 < T.toSideTriangle.μ 0 (polarPt ‖σ‖ (3 * Real.pi / 4))
  by_contra hneg
  push Not at hneg
  have hs : Real.sin (3 * Real.pi / 4) = √2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  obtain ⟨c, c', hc, hc', e1, e2⟩ := h.μ_signs ‖σ‖ (3 * Real.pi / 4)
  have p1 : 0 ≤ T.toSideTriangle.μ j (polarPt ‖σ‖ (3 * Real.pi / 4)) := by
    rw [e1, hs]
    have := Real.sin_nonneg_of_nonneg_of_le_pi (norm_nonneg σ) (by linarith [h.lt])
    positivity
  have p2 : 0 ≤ T.toSideTriangle.μ j' (polarPt ‖σ‖ (3 * Real.pi / 4)) := by
    rw [e2, hs]
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := γ - ‖σ‖) (by linarith) (by linarith [h.lt, norm_nonneg σ])
    positivity
  have h12 : 0 ≤ T.toSideTriangle.μ 1 (polarPt ‖σ‖ (3 * Real.pi / 4)) ∧ 0 ≤ T.toSideTriangle.μ 2 (polarPt ‖σ‖ (3 * Real.pi / 4)) := by
    have hjj := h.hjj'
    have hj0 := h.hj
    have hj0' := h.hj'
    revert p1 p2 hjj hj0 hj0'
    clear e1 e2 h
    fin_cases j <;> fin_cases j' <;> simp <;> tauto
  have h3 := T.past_of_μ hneg h12.1 h12.2 (raySphere_ne_zero _)
  rw [polarPt_h34] at h3
  have h4 := h3.2
  rw [Causal.Flat.minkQ_neg, HypFirstCone.minkQ_bd (bdPt_mem false _)] at h4
  exact lt_irrefl _ h4

/-- The points of the past circle. -/
def cir (σ : AddCircle (2 * γ)) : Dbl := T.toSideTriangle.polar γ (BiSusp.mk σ h34)

include h in
theorem cir_read {a : ℝ} (ha : a ∈ Ioo (-γ) γ) : cir T (a : AddCircle (2 * γ)) ∈ U j ∧ T.toSideTriangle.devK j (cir T (a : AddCircle (2 * γ))) = bdPt false ((a + Real.pi) / (2 * Real.pi)) := by
  have hπ := Real.pi_pos
  rw [← polarPt_h34]
  exact h.read_side ha (mem_Pv T h _) (by show (0 : ℝ) < 3 * Real.pi / 4; positivity)

include h in
theorem cir_read' {a : ℝ} (ha : a ∈ Ioo 0 (2 * γ)) : cir T (a : AddCircle (2 * γ)) ∈ U j' ∧ T.toSideTriangle.devK j' (cir T (a : AddCircle (2 * γ))) = bdPt false ((a + Real.pi) / (2 * Real.pi)) := by
  have hπ := Real.pi_pos
  rw [← polarPt_h34]
  exact h.read_side' ha (mem_Pv T h _) (by show (0 : ℝ) < 3 * Real.pi / 4; positivity)

include h in
/-- **The past circle, with its angle.** -/
theorem exists_isAngle_cir {Ud Hm Hp Cm Cp : Set Dbl} (hP : Thierry.RegularPicture T.double Ud Hm Hp Cm Cp) :
    ∃ P : AddCircle (2 * γ) ≃ₜ Cm, IsAngle T.double Cm false (2 * γ) P ∧ ∀ σ, (P σ : Dbl) = cir T σ := by
  have hπ := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * γ := hF.out
  have hA := T.isRegularSphere
  obtain ⟨d₁, d₂⟩ := ScatterGlue.lightDiscs hA hP
  obtain ⟨o1, o2, o3, o4⟩ := ScatterGlue.IsReplaced.parts_old hP
  -- the past photons are in `Cm`
  have hCm : ∀ z ∈ T.double.regPiece (bdPiece false), z ∈ Cm := fun z hz => by
    have hzs := T.double.regPiece_subset_compl_sing _ hz
    have hph : z ∈ T.double.photonPart := (TorusAdjacent.mem_photonPart_iff_regPiece hzs).2 ⟨false, hz⟩
    have : z ∈ Cm ∪ Cp := o4 ▸ hph
    refine this.resolve_right fun hp => ?_
    have h1 := d₂.subset_bd hp
    exact absurd (PhotonSides.bdPart_sign_unique hph (Or.inl hz) (Or.inl h1)) (by decide)
  have hread : ∀ σ : AddCircle (2 * γ), ∃ k : Fin 3, ∃ a : ℝ, (a : AddCircle (2 * γ)) = σ ∧ cir T σ ∈ U k ∧ ∀ᶠ a' : ℝ in 𝓝 a, cir T (a' : AddCircle (2 * γ)) ∈ U k ∧
      T.toSideTriangle.devK k (cir T (a' : AddCircle (2 * γ))) = bdPt false ((a' + Real.pi) / (2 * Real.pi)) := by
    intro σ
    obtain ⟨a, ha, rfl⟩ : ∃ a ∈ Ico (-γ) (-γ + 2 * γ), (a : AddCircle (2 * γ)) = σ := by
      obtain ⟨a, ha⟩ := (AddCircle.equivIco (2 * γ) (-γ)).symm.surjective σ
      exact ⟨a, a.2, ha⟩
    have hγ := h.pos
    rcases ha.1.eq_or_lt with h0 | h0
    · refine ⟨j', γ, ?_, ?_, ?_⟩
      · rw [← h0, ← sub_eq_zero, ← AddCircle.coe_sub, show γ - -γ = 2 * γ by ring, AddCircle.coe_period]
      · have e : (a : AddCircle (2 * γ)) = (γ : AddCircle (2 * γ)) := by
          rw [← h0, eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, show γ - -γ = 2 * γ by ring, AddCircle.coe_period]
        rw [e]; exact (cir_read' T h ⟨hγ, by linarith⟩).1
      · filter_upwards [Ioo_mem_nhds hγ (show γ < 2 * γ by linarith)] with a' ha' using cir_read' T h ha'
    · have ha' : a ∈ Ioo (-γ) γ := ⟨h0, by linarith [ha.2]⟩
      refine ⟨j, a, rfl, (cir_read T h ha').1, ?_⟩
      filter_upwards [Ioo_mem_nhds ha'.1 ha'.2] with a' ha' using cir_read T h ha'
  have hmem : ∀ σ, cir T σ ∈ Cm := fun σ => by
    obtain ⟨k, a, rfl, h1, h2⟩ := hread σ
    refine hCm _ ⟨T.toSideTriangle.devK k, ⟨k, rfl⟩, by rw [SideTriangle.devK_source]; exact h1, ?_⟩
    rw [h2.self_of_nhds.2]; exact bdPt_mem false _
  have hcont : Continuous (cir T (γ := γ)) := by
    have h1 : Continuous fun σ : AddCircle (2 * γ) => BiSusp.mk σ h34 := BiSusp.continuous_mk'.comp (continuous_id.prodMk continuous_const)
    exact (h.continuousOn_polar.mono SideTriangle.IsPolar.Pv_subset).comp_continuous h1 fun σ => mem_Pv T h σ
  have hinj : Function.Injective (cir T (γ := γ)) := fun σ σ' hσ => by
    have h1 := h.injOn_polar (mem_Pv T h σ) (mem_Pv T h σ') hσ
    rcases BiSusp.mk_eq_mk.1 h1 with h2 | h2 | h2
    · exact h2.1
    · have h3 : 3 * Real.pi / 4 = 0 := h2.1
      linarith
    · have h3 : 3 * Real.pi / 4 = Real.pi := h2.1
      linarith
  have hsur : ∀ z ∈ Cm, ∃ σ, cir T (γ := γ) σ = z := fun z hz => by
    have hz0 : 0 < bary z 0 := by
      by_contra hc
      have h1 := T.side_subset_hypPart hc
      exact d₁.subset_photon hz (Or.inl (Or.inr h1))
    have hzi : z ∈ T.toSideTriangle.polar γ '' T.toSideTriangle.Pv 0 γ := by rw [h.image_polar]; exact hz0
    obtain ⟨x, hx, rfl⟩ := hzi
    obtain ⟨a, s, ha, rfl⟩ := exists_rep x
    have hzr := d₁.subset_bd hz
    have hzs := d₁.regular _ hz
    have hs0 : 0 < (s : ℝ) := by
      refine lt_of_le_of_ne s.2.1 fun h0 => hzs ?_
      have e1 : BiSusp.mk (a : AddCircle (2 * γ)) s = BiSusp.north (AddCircle (2 * γ)) := BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨h0.symm, rfl⟩))
      rw [e1, h.polar_north]; exact ⟨0, rfl⟩
    have hsπ := h.lt_pi hx
    have key : ∀ (k : Fin 3) (a' : ℝ), T.toSideTriangle.polar γ (BiSusp.mk (a : AddCircle (2 * γ)) s) ∈ U k →
        T.toSideTriangle.devK k (T.toSideTriangle.polar γ (BiSusp.mk (a : AddCircle (2 * γ)) s)) = polarPt a' s → (s : ℝ) = 3 * Real.pi / 4 := by
      intro k a' k1 k2
      have k3 := (SingularHSStructure.mem_regPiece_iff_region (A := T.double) (e := T.toSideTriangle.devK k) ⟨k, rfl⟩ (by rw [SideTriangle.devK_source]; exact k1)).1 hzr
      rw [k2, ← HS.mem_piece_iff_region] at k3
      obtain ⟨c, hc, e⟩ := polarPt_eq_smul a' s
      have k4 : Causal.Flat.minkQ (polarPt a' s : 𝕄) = 0 := HypFirstCone.minkQ_bd k3
      have k5 : (polarPt a' s : 𝕄).1 < 0 := k3.2
      rw [e, Causal.Flat.minkQ_smul, minkQ_coords] at k4
      rw [e] at k5
      simp only [mink3_fst, mink3_snd_zero, mink3_snd_one, Prod.smul_fst, smul_eq_mul] at k4 k5
      have k6 : Real.cos s < 0 := by nlinarith
      have k7 : Real.cos (2 * s) = 0 := by
        have k8 := (mul_eq_zero.1 k4).resolve_left (by positivity)
        rw [Real.cos_two_mul']
        have := Real.sin_sq_add_cos_sq a'
        nlinarith [this]
      have k8 : Real.pi / 2 < s := by
        by_contra hc
        push Not at hc
        linarith [Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith : -(Real.pi / 2) ≤ (s : ℝ)) hc]
      obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 k7
      have k9 : n = 1 := by
        have m1 : (0 : ℝ) < n := by nlinarith
        have m2 : (n : ℝ) < 2 := by nlinarith
        have m3 : 0 < n := by exact_mod_cast m1
        have m4 : n < 2 := by exact_mod_cast m2
        omega
      rw [k9] at hn; push_cast at hn; linarith
    have hs : s = h34 := Subtype.ext (by
      have hγ := h.pos
      rcases ha.1.eq_or_lt with h0 | h0
      · have e2 : (a : AddCircle (2 * γ)) = (γ : AddCircle (2 * γ)) := by
          rw [← h0, eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, show γ - -γ = 2 * γ by ring, AddCircle.coe_period]
        rw [e2] at hx key
        obtain ⟨k1, k2⟩ := h.read_side' (a := γ) ⟨hγ, by linarith⟩ hx hs0
        exact key j' γ k1 k2
      · obtain ⟨k1, k2⟩ := h.read_side (a := a) ⟨h0, ha.2⟩ hx hs0
        exact key j a k1 k2)
    exact ⟨(a : AddCircle (2 * γ)), by rw [hs]; rfl⟩
  haveI : CompactSpace (AddCircle (2 * γ)) := inferInstance
  let P : AddCircle (2 * γ) ≃ₜ Cm := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (fun σ => (⟨cir T σ, hmem σ⟩ : Cm))
    ⟨fun σ σ' hσ => hinj (congrArg Subtype.val hσ), fun z => by obtain ⟨σ, hσ⟩ := hsur z z.2; exact ⟨σ, Subtype.ext hσ⟩⟩) (hcont.subtype_mk _)
  refine ⟨P, fun t e he hte => ?_, fun _ => rfl⟩
  have hte : cir T (t : AddCircle (2 * γ)) ∈ e.source := hte
  obtain ⟨k, a, ha, h1, h2⟩ := hread (t : AddCircle (2 * γ))
  have hk : cir T (t : AddCircle (2 * γ)) ∈ (T.toSideTriangle.devK k).source := by rw [SideTriangle.devK_source]; exact h1
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (T.double.compatible (T.toSideTriangle.devK k) ⟨k, rfl⟩ e he) hk hte
  -- `t = a + 2γ n`
  obtain ⟨n, hn⟩ : ∃ n : ℤ, t - a = n * (2 * γ) := by
    have h3 : ((t - a : ℝ) : AddCircle (2 * γ)) = 0 := by rw [AddCircle.coe_sub, ha, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h3
    exact ⟨n, by rw [← hn, zsmul_eq_mul]⟩
  have hper : ∀ t' : ℝ, ((t' - n * (2 * γ) : ℝ) : AddCircle (2 * γ)) = (t' : AddCircle (2 * γ)) := fun t' => by
    rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]; exact ⟨n, by rw [zsmul_eq_mul]⟩
  have hc1 : Tendsto (fun t' : ℝ => t' - n * (2 * γ)) (𝓝 t) (𝓝 a) := by
    have := (by fun_prop : Continuous fun t' : ℝ => t' - n * (2 * γ)).tendsto t
    rwa [show t - n * (2 * γ) = a by linarith] at this
  have hc2 : Continuous fun t' : ℝ => cir T (t' : AddCircle (2 * γ)) := hcont.comp (AddCircle.continuous_mk' _)
  refine ⟨g * lor (GTilde.rot (Real.pi - n * (2 * γ))), ?_⟩
  filter_upwards [hc1.eventually h2, hc2.continuousAt.eventually hg] with t' k1 k2
  have k3 := k1.2
  rw [hper] at k3
  show e (cir T (t' : AddCircle (2 * γ))) = _
  rw [k2, k3, mul_smul, ← bdPt_apply, GTilde.rot_apply]
  congr 2; ring

end Triangle

end

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt bdPt_mem)
open GX.ConeRecut (pol sector polVec hatVec dirVec)
open GX.ConeRecutCircle
open GX.ScatterGlue (HasParticle IsLightDisc Cov IsDiscMap IsAngle)
open GX.EndsProjective (HasHolonomy)
open GX.HSTri GX.TorusPillow

local notation "𝕄" => Causal.Minkowski 2

section Edge

variable (T : HSTriangle) {γ : ℝ} [hF : Fact (0 < 2 * γ)] {k w : Fin 3} {a₀ x y : ℝ}

theorem rfold_add (k : Fin 3) {u v : 𝕄} (hu : Causal.Flat.minkB (T.n k) u = 0) {c s : ℝ} (hs : 0 < s) :
    T.toSideTriangle.rfold k (c • u + s • v) = c • u + s • T.toSideTriangle.rfold k v := by
  have h1 : Causal.Flat.minkB (T.n k) (c • u + s • v) = s * Causal.Flat.minkB (T.n k) v := by
    rw [Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_right, hu]; ring
  have h2 : T.toSideTriangle.σ k u = u := T.toSideTriangle.σ_of_minkB_eq_zero hu
  unfold SideTriangle.rfold
  rw [h1]
  by_cases hv : 0 ≤ Causal.Flat.minkB (T.n k) v
  · rw [if_pos hv, if_pos (mul_nonneg hs.le hv)]
  · rw [if_neg hv, if_neg (fun h => hv (nonneg_of_mul_nonneg_right h hs)), map_add, map_smul, map_smul, h2]

theorem rfold_smul (k : Fin 3) {c : ℝ} (hc : 0 < c) (v : 𝕄) : T.toSideTriangle.rfold k (c • v) = c • T.toSideTriangle.rfold k v := by
  have := rfold_add T k (u := 0) (v := v) (c := 1) (by rw [Causal.Flat.minkB_comm]; simp [Causal.Flat.minkB]) hc
  simpa using this

/-- **Along an edge the particle is seen outward.** `k` is the side through `v₀` in the direction `a₀`, `w` its other vertex. -/
theorem seenOutward_edge {Ud Hm Hp Cm Cp : Set Dbl} (hP : Thierry.RegularPicture T.double Ud Hm Hp Cm Cp) {P : AddCircle (2 * γ) ≃ₜ Cm} (hPc : ∀ σ, (P σ : Dbl) = cir T σ)
    (hk0 : (0 : Fin 3) ≠ k) (hw0 : (0 : Fin 3) ≠ w) (hkw : k ≠ w) (hv0 : T.v 0 = mink3 1 0 0) (hv : T.v w = mink3 x (y * Real.cos a₀) (y * Real.sin a₀)) (hy : 0 < y) (hx : x < 0) (hxy : x ^ 2 = 1 + y ^ 2)
    (hr : ∀ᶠ a : ℝ in 𝓝 a₀, cir T (a : AddCircle (2 * γ)) ∈ U k ∧ T.toSideTriangle.devK k (cir T (a : AddCircle (2 * γ))) = bdPt false ((a + Real.pi) / (2 * Real.pi)))
    (hpair : IsHypSidePair T.double Cm Hm false (fun s : ℝ => (P ((2 * γ * s : ℝ) : AddCircle (2 * γ)) : Dbl)) fun s => (2 * γ * s + Real.pi) / (2 * Real.pi)) :
    SeenOutward T.double Hm Cm false (fun s : ℝ => (P ((2 * γ * s : ℝ) : AddCircle (2 * γ)) : Dbl)) (fun s => (2 * γ * s + Real.pi) / (2 * Real.pi)) (vertex w) := by
  have hπ := Real.pi_pos
  have h2γ : (0 : ℝ) < 2 * γ := hF.out
  have hA := T.isRegularSphere
  obtain ⟨d₁, d₂⟩ := ScatterGlue.lightDiscs hA hP
  obtain ⟨o1, o2, o3, o4⟩ := ScatterGlue.IsReplaced.parts_old hP
  set t := T.toSideTriangle with ht
  have he : t.devK k ∈ T.double.atlas := ⟨k, rfl⟩
  have hJ : ∀ r, (t.devK k).symm r = t.chartMap k r := fun _ => rfl
  have htar : (t.devK k).target = t.Vv k := rfl
  set J : HS 2 → Dbl := ⇑(t.devK k).symm
  have hJhs : IsHSMap T.double (t.Vv k) J := HypFirstCone.isHSMap_symm he (by rw [htar])
  have hJi : InjOn J (t.Vv k) := by rw [← htar]; exact (t.devK k).symm.injOn
  have hxy' : y < -x := by nlinarith
  have hw1 : Causal.Flat.minkB (T.n k) (T.v w) = 0 := T.orth w k hkw
  have h01 : Causal.Flat.minkB (T.n k) (T.v 0) = 0 := T.orth 0 k hk0.symm
  have hv1 : (T.v w).1 = x := by rw [hv, mink3_fst]
  have hx0 : x ≠ 0 := hx.ne
  have hγ0 : γ ≠ 0 := by intro h0; rw [h0] at h2γ; simp at h2γ
  have hvw0 : T.v w ≠ 0 := fun h0 => by have := congrArg Prod.fst h0; rw [hv, mink3_fst] at this; exact hx.ne this
  have hunit : Causal.Flat.minkQ (T.v w) = -1 := T.v_unit w
  -- the position
  set X : HS 2 := DSTriangle.ray (T.v w) with hXdef
  have hXv : (X : 𝕄) = ‖T.v w‖⁻¹ • T.v w := coe_rayNormalize _ hvw0
  have hn : 0 < ‖T.v w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hvw0)
  have hXh : X ∈ HS.piece 2 (hypPiece false) := by
    show Causal.Flat.IsFutureTimelike (-(X : 𝕄))
    refine ⟨?_, ?_⟩
    · rw [hXv, Prod.fst_neg, Prod.smul_fst, smul_eq_mul, hv1]; nlinarith [mul_neg_of_pos_of_neg hn hx]
    · rw [hXv, Causal.Flat.minkQ_neg, Causal.Flat.minkQ_smul, hunit]; nlinarith [sq_pos_of_pos hn]
  have hX1 : (X : 𝕄).1 = -1 := (fst_of_hyp hXh).1
  have hnx : ‖T.v w‖⁻¹ * x = -1 := by rw [hXv, Prod.smul_fst, smul_eq_mul, hv1] at hX1; exact hX1
  -- the photon
  set v₁ : ℝ := a₀ / (2 * γ)
  have hv₁ : 2 * γ * v₁ = a₀ := by simp only [v₁]; field_simp
  set p₀ : HS 2 := bdPt false ((a₀ + Real.pi) / (2 * Real.pi)) with hp₀
  have hDv : bdPt false ((2 * γ * v₁ + Real.pi) / (2 * Real.pi)) = p₀ := by rw [hv₁]
  have hp₀v : (p₀ : 𝕄) = (1 / y) • T.v w + ((-x - y) / y) • T.v 0 := by
    rw [hp₀, coe_bdPt, show 2 * Real.pi * ((a₀ + Real.pi) / (2 * Real.pi)) = a₀ + Real.pi by field_simp, Real.cos_add_pi, Real.sin_add_pi, hv, hv0]
    apply mink3_ext
    · simp [sgn]; field_simp; ring
    · simp [sgn]; field_simp
    · simp [sgn]; field_simp
  have hread0 := hr.self_of_nhds
  have hp₀V : p₀ ∈ t.Vv k := by
    have h1 : t.devRay k (cir T (a₀ : AddCircle (2 * γ))) ∈ t.Vv k := (t.devRay_mem_iff k _).2 hread0.1
    rwa [← t.devK_apply hread0.1, hread0.2] at h1
  have hJE : ∀ᶠ s : ℝ in 𝓝 v₁, J (bdPt false ((2 * γ * s + Real.pi) / (2 * Real.pi))) = P ((2 * γ * s : ℝ) : AddCircle (2 * γ)) := by
    have h1 : Tendsto (fun s : ℝ => 2 * γ * s) (𝓝 v₁) (𝓝 a₀) := by
      have := (by fun_prop : Continuous fun s : ℝ => 2 * γ * s).tendsto v₁
      rwa [hv₁] at this
    filter_upwards [h1.eventually hr] with s hs
    rw [← hs.2, hPc]
    exact (t.devK k).left_inv (by rw [SideTriangle.devK_source]; exact hs.1)
  have hJH : ∀ σ ∈ t.Vv k ∩ HS.piece 2 (hypPiece false), J σ ∈ Hm := fun σ hσ => by
    rw [← o1]
    refine Or.inl ⟨t.devK k, he, (t.devK k).map_target hσ.1, ?_⟩
    rw [(t.devK k).right_inv hσ.1]; exact hσ.2
  have hJside : IsSideMap T.double Hm false (fun s : ℝ => (P ((2 * γ * s : ℝ) : AddCircle (2 * γ)) : Dbl)) (fun s => (2 * γ * s + Real.pi) / (2 * Real.pi)) v₁ (t.Vv k) J :=
    ⟨t.isOpen_Vv k, by show bdPt false ((2 * γ * v₁ + Real.pi) / (2 * Real.pi)) ∈ _; rw [hDv]; exact hp₀V, hJhs.1.mono inter_subset_left, hJi.mono inter_subset_left, hJhs.mono inter_subset_left,
      hJH, hJE⟩
  have hvs : vertex w ∈ T.double.hypPart false := Or.inr (by
    have := T.vertex_mem_singPiece w
    rwa [sgV, decide_eq_false hw0.symm] at this)
  refine ⟨v₁, X, J, ⟨hXh, ⟨o1 ▸ hvs, ⟨w, rfl⟩⟩, hJE, fun N k' hk' => by have g1 := hpair.germ_eq d₁.surface hJside hk'; exact g1, fun F => ?_⟩, ?_⟩
  swap
  · refine ⟨y / (-x), (div_pos hy (by linarith)).le, ?_⟩
    have h1 : ‖T.v w‖⁻¹ = -1 / x := by rw [eq_div_iff hx.ne]; exact hnx
    rw [hXv, h1, show 2 * Real.pi * ((2 * γ * v₁ + Real.pi) / (2 * Real.pi)) = a₀ + Real.pi by rw [hv₁]; field_simp, Real.cos_add_pi, Real.sin_add_pi, hv]
    apply mink3_ext
    · simp [sgn]; field_simp
    · simp [sgn]; field_simp
    · simp [sgn]; field_simp
  -- the sector
  obtain ⟨q, hq⟩ := exists_angle F hXh
  have hq : IsPolar false F q := hq
  set φ₀ := q⁻¹ ((a₀ + Real.pi) / (2 * Real.pi)) * (2 * Real.pi) with hφ₀
  have hφ₁ : pol F (Real.pi / 4, φ₀) = p₀ := by rw [← hq, hφ₀, mul_div_cancel_right₀ _ (by positivity), GTilde.apply_inv_apply]
  -- the vectors
  set c : ℝ := |F.κ|⁻¹ * ‖T.v w‖⁻¹
  have hκ : 0 < |F.κ| := abs_pos.2 F.hκ
  have hc : 0 < c := mul_pos (inv_pos.2 hκ) hn
  have hhat : hatVec F = c • T.v w := by rw [hatVec, hXv, smul_smul]
  have hs2 : Real.cos (Real.pi / 4) = √2 / 2 := Real.cos_pi_div_four
  have hs2' : Real.sin (Real.pi / 4) = √2 / 2 := Real.sin_pi_div_four
  have h2 : (0 : ℝ) < √2 := by positivity
  set d : ℝ := ‖polVec F (Real.pi / 4) φ₀‖
  have hd : 0 < d := norm_pos_iff.2 (ConeRecut.polVec_ne_zero F _ _)
  have hpv : polVec F (Real.pi / 4) φ₀ = d • (p₀ : 𝕄) := by
    rw [← hφ₁, pol, coe_rayNormalize _ (ConeRecut.polVec_ne_zero F _ _), smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have hW₀ : dirVec F φ₀ = (√2 * d * (1 / y) - c) • T.v w + (√2 * d * ((-x - y) / y)) • T.v 0 := by
    have h3 : (√2 / 2) • hatVec F + (√2 / 2) • dirVec F φ₀ = d • (p₀ : 𝕄) := by rw [← hpv, polVec, hs2, hs2']
    have h4 : dirVec F φ₀ = (√2 * d) • (p₀ : 𝕄) - hatVec F := by
      have h5 := congrArg (fun v : 𝕄 => √2 • v) h3
      simp only [smul_add, smul_smul] at h5
      have h6 : √2 * (√2 / 2) = 1 := by rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
      rw [h6, one_smul, one_smul] at h5
      rw [← h5]; abel
    rw [h4, hhat, hp₀v]; module
  set B₀ : ℝ → ℝ := fun φ => t.μ 0 (t.rfold k (dirVec F φ))
  set B₁ : ℝ → ℝ := fun φ => t.μ w (t.rfold k (dirVec F φ))
  have hdc : Continuous (dirVec F) := by
    have h3 : dirVec F = fun φ => hatVec F - hatVec F + dirVec F φ := by funext φ; simp
    have h4 : Continuous fun φ : ℝ => mink3 0 (Real.cos φ) (Real.sin φ) := by
      unfold mink3
      refine continuous_const.prodMk ?_
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    unfold ConeRecut.dirVec
    exact (LinearMap.continuous_of_finiteDimensional ((F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄).toLinearMap).comp h4
  have hB₀c : Continuous B₀ := (t.continuous_μ 0).comp ((t.continuous_rfold k).comp hdc)
  have hB₁c : Continuous B₁ := (t.continuous_μ w).comp ((t.continuous_rfold k).comp hdc)
  have hμlin : ∀ (i : Fin 3) (u v : 𝕄) (r s : ℝ), t.μ i (r • u + s • v) = r * t.μ i u + s * t.μ i v := fun i u v r s => by
    unfold SideTriangle.μ
    rw [Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_right]; ring
  have hμ0w : t.μ 0 (T.v w) = 0 := by rw [SideTriangle.μ_eq_zero_iff]; exact T.orth w 0 hw0
  have hμww : t.μ w (T.v w) = 1 := div_self (T.inside w).ne'
  have hμ00 : t.μ 0 (T.v 0) = 1 := div_self (T.inside 0).ne'
  have hμw0 : t.μ w (T.v 0) = 0 := by rw [SideTriangle.μ_eq_zero_iff]; exact T.orth 0 w hw0.symm
  have hrW₀ : t.rfold k (dirVec F φ₀) = dirVec F φ₀ := by
    have h3 : Causal.Flat.minkB (T.n k) (dirVec F φ₀) = 0 := by
      rw [hW₀, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_right, hw1, h01]; ring
    exact if_pos h3.ge
  have hB₀0 : 0 < B₀ φ₀ := by
    show 0 < t.μ 0 (t.rfold k (dirVec F φ₀))
    rw [hrW₀, hW₀, hμlin, hμ0w, hμ00]
    have : 0 < √2 * d * ((-x - y) / y) := mul_pos (mul_pos h2 hd) (div_pos (by linarith) hy)
    linarith
  have hB₁0 : -c < B₁ φ₀ := by
    show -c < t.μ w (t.rfold k (dirVec F φ₀))
    rw [hrW₀, hW₀, hμlin, hμww, hμw0]
    have : 0 < √2 * d * (1 / y) := by positivity
    linarith
  obtain ⟨β, hβ1, hβ2⟩ := exists_between hB₁0
  -- the height
  obtain ⟨T₁, hT1, hT2, hT3⟩ : ∃ T₁, Real.pi / 4 < T₁ ∧ T₁ < 3 * Real.pi / 4 ∧ 0 < c * Real.cos T₁ + β * Real.sin T₁ := by
    have h3 : Continuous fun s => c * Real.cos s + β * Real.sin s := by fun_prop
    have h4 : 0 < c * Real.cos (Real.pi / 4) + β * Real.sin (Real.pi / 4) := by rw [hs2, hs2']; nlinarith
    have h5 : ∀ᶠ s in 𝓝[>] (Real.pi / 4), 0 < c * Real.cos s + β * Real.sin s := nhdsWithin_le_nhds (h3.continuousAt.eventually (lt_mem_nhds h4))
    obtain ⟨s, h6, h7⟩ := (h5.and (Ioo_mem_nhdsGT (show Real.pi / 4 < 3 * Real.pi / 4 by linarith))).exists
    exact ⟨s, h7.1, h7.2, h6⟩
  have hmemV : ∀ s ∈ Ioo 0 T₁, ∀ φ, 0 < B₀ φ → β < B₁ φ → pol F (s, φ) ∈ t.Vv k := by
    intro s hs φ h3 h4
    have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2])
    have hnv := inv_pos.2 (norm_pos_iff.2 (ConeRecut.polVec_ne_zero F s φ))
    have h5 : t.rfold k (pol F (s, φ) : 𝕄) = ‖polVec F s φ‖⁻¹ • ((Real.cos s * c) • T.v w + Real.sin s • t.rfold k (dirVec F φ)) := by
      have h6 : (pol F (s, φ) : 𝕄) = ‖polVec F s φ‖⁻¹ • polVec F s φ := coe_rayNormalize _ (ConeRecut.polVec_ne_zero F s φ)
      rw [h6, rfold_smul T k hnv]
      have h7 : polVec F s φ = (Real.cos s * c) • T.v w + Real.sin s • dirVec F φ := by rw [polVec, hhat, smul_smul]
      rw [show t.rfold k (polVec F s φ) = (Real.cos s * c) • T.v w + Real.sin s • t.rfold k (dirVec F φ) by rw [h7]; exact rfold_add T k hw1 hsin]
    intro l hl
    have hl' : l = 0 ∨ l = w := by
      revert hl hk0 hw0 hkw; clear * -; revert k w l; decide
    rw [h5, SideTriangle.μ_smul, hμlin]
    refine mul_pos hnv ?_
    rcases hl' with rfl | rfl
    · rw [hμ0w]; have := mul_pos hsin h3; linarith
    · rw [hμww]
      have h8 : 0 < c * Real.cos s + β * Real.sin s := by
        have hsT : 0 < Real.sin T₁ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have h9 : Real.sin T₁ * (c * Real.cos s + β * Real.sin s) = c * Real.sin (T₁ - s) + Real.sin s * (c * Real.cos T₁ + β * Real.sin T₁) := by rw [Real.sin_sub]; ring
        have h10 : 0 < Real.sin (T₁ - s) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.2]) (by linarith [hs.1])
        exact pos_of_mul_pos_right (by rw [h9]; positivity) hsT.le
      have h11 := mul_lt_mul_of_pos_left h4 hsin
      show 0 < Real.cos s * c * 1 + Real.sin s * B₁ φ
      linarith
  refine ⟨φ₀, by rw [hφ₁]; exact hDv.symm, ?_, fun ε hε => ?_⟩
  · -- the limit
    have hXK : X ∈ t.Kv k := fun l hl => by
      have h3 : t.rfold k (X : 𝕄) = X := by
        refine if_pos ?_
        rw [hXv, Causal.Flat.minkB_smul_right, hw1, mul_zero]
      rw [h3, hXv, SideTriangle.μ_smul]
      refine mul_nonneg hn.le ?_
      have hl' : l = 0 ∨ l = w := by
        revert hl hk0 hw0 hkw; clear * -; revert k w l; decide
      rcases hl' with rfl | rfl
      · rw [hμ0w]
      · rw [hμww]; exact zero_le_one
    have h4 : J X = vertex w := by
      rw [hJ]
      refine (eq_vertex_iff _ w).2 fun l hl => ?_
      have h3 : t.rfold k (X : 𝕄) = X := by
        refine if_pos ?_
        rw [hXv, Causal.Flat.minkB_smul_right, hw1, mul_zero]
      rw [SideTriangle.chartMap, bary_mkD (t.nrm_rfold_mem hXK), t.bc_nrm_eq_zero_iff (t.rfold_mem hXK) (t.rfold_ne_zero k X), h3, hXv, SideTriangle.μ_smul]
      have h5 : t.μ l (T.v w) = 0 := by rw [SideTriangle.μ_eq_zero_iff]; exact T.orth w l hl
      rw [h5, mul_zero]
    have h5 : ContinuousWithinAt J (t.Kv k) X := (t.continuousOn_chartMap k) X hXK
    have h6 : Tendsto (fun s => pol F (s, φ₀)) (𝓝[>] 0) (𝓝[t.Kv k] X) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h7 : Tendsto (fun s : ℝ => pol F (s, φ₀)) (𝓝 0) (𝓝 (pol F (0, φ₀))) :=
          ((ConeRecut.continuous_pol F).comp (continuous_id.prodMk continuous_const)).tendsto 0
        rw [ConeRecut.pol_zero] at h7
        exact h7.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < T₁ by linarith)] with s hs
        exact t.Vv_subset_Kv k (hmemV s hs φ₀ hB₀0 hβ2)
    have h7 := h5.tendsto.comp h6
    rw [h4] at h7; exact h7
  · have h3 : ∀ᶠ φ in 𝓝 φ₀, 0 < B₀ φ ∧ β < B₁ φ := (hB₀c.continuousAt.eventually (lt_mem_nhds hB₀0)).and (hB₁c.continuousAt.eventually (lt_mem_nhds hβ2))
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 h3
    set ω := min (δ / 2) (ε / 4)
    have hω : 0 < ω := lt_min (by linarith) (by linarith)
    have hω1 : ω ≤ δ / 2 := min_le_left _ _
    have hω2 : ω ≤ ε / 4 := min_le_right _ _
    have hsub : sector F (Ioo (φ₀ - ω) (φ₀ + ω)) T₁ ⊆ t.Vv k := by
      rintro _ ⟨⟨s, φ⟩, ⟨hs, hφ⟩, rfl⟩
      have h5 := @h4 φ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hφ.1, hφ.2])
      exact hmemV s hs φ h5.1 h5.2
    refine ⟨φ₀ - ω, φ₀ + ω, T₁, ⟨by linarith, by linarith⟩, by linarith, hT1, hT2.le, hJhs.mono hsub, hJi.mono hsub, fun φ hφ => ?_⟩
    -- the photons of the sector are in the circle
    have h5 : pol F (Real.pi / 4, φ) ∈ t.Vv k := hsub ⟨(Real.pi / 4, φ), ⟨⟨by positivity, hT1⟩, hφ⟩, rfl⟩
    have h6 : J (pol F (Real.pi / 4, φ)) ∈ T.double.regPiece (bdPiece false) := by
      refine ⟨t.devK k, he, (t.devK k).map_target h5, ?_⟩
      rw [(t.devK k).right_inv h5]
      exact (ConeRecut.pol_mem_bdPiece_iff F hXh (by positivity) (by linarith) φ).2 rfl
    have hzs := T.double.regPiece_subset_compl_sing _ h6
    have hph : J (pol F (Real.pi / 4, φ)) ∈ T.double.photonPart := (TorusAdjacent.mem_photonPart_iff_regPiece hzs).2 ⟨false, h6⟩
    have h7 : J (pol F (Real.pi / 4, φ)) ∈ Cm ∪ Cp := o4 ▸ hph
    refine h7.resolve_right fun hp => ?_
    exact absurd (PhotonSides.bdPart_sign_unique hph (Or.inl h6) (Or.inl (d₂.subset_bd hp))) (by decide)

end Edge

end

section

open GX.HypExpDisc (IsHypSidePair bdPt)
open GX.ConeRecutCircle
open GX.ScatterGlue (HasParticle IsLightDisc Cov IsDiscMap IsAngle)
open GX.EndsProjective (HasHolonomy)
open GX.HSTri GX.TorusPillow

local notation "𝕄" => Causal.Minkowski 2

section Main

/-- A triangle with given angles, its future vertex at the pole. -/
theorem exists_polar_triangle {γ β₁ β₂ : ℝ} (h0 : 0 < γ) (h1 : β₁ < Real.pi) (h2 : β₂ < Real.pi) (h3 : γ + Real.pi < β₁ + β₂) :
    ∃ T : HSTriangle, T.angle 0 = γ ∧ T.angle 1 = β₁ ∧ T.angle 2 = β₂ ∧ ∃ j j', T.toSideTriangle.IsPolar 0 j j' γ := by
  obtain ⟨T, e0, e1, e2⟩ := (HSTriangle.exists_angles_iff γ β₁ β₂).2 ⟨h0, h1, h2, h3⟩
  obtain ⟨g, j, j', h⟩ := T.toSideTriangle.exists_isPolar (i := 0) (T.v_unit 0) T.future
  have hang : ∀ i, (T.map g).angle i = T.angle i := fun i => by
    show Real.arccos (-Causal.Flat.minkB ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.n (i + 1))) ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.n (i + 2)))) = _
    rw [Scatter.minkB_lorentz]; rfl
  exact ⟨T.map g, by rw [hang, e0], by rw [hang, e1], by rw [hang, e2], j, j', by rw [← e0]; exact h⟩

/-- **Both past particles of the double of a triangle are seen outward.** -/
theorem triangle_data (T : HSTriangle) {j j' : Fin 3} {γ : ℝ} (h : T.toSideTriangle.IsPolar 0 j j' γ) {Ud Hm Hp Cm Cp : Set Dbl}
    (hP : Thierry.RegularPicture T.double Ud Hm Hp Cm Cp) :
    ∃ (E₀ : ℝ → Cm) (D : ℝ → ℝ), Cov T.double Cm false E₀ D ∧ IsDevDisc T.double Hm Cm false (fun s => (E₀ s : Dbl)) D (GTilde.rot (2 * γ)) ∧ Massive T.double Hm ∧
      (∀ i : Fin 3, i ≠ 0 → SeenOutward T.double Hm Cm false (fun s => (E₀ s : Dbl)) D (vertex i)) ∧ Hm ∩ T.double.sing = {vertex 1, vertex 2} ∧
      ∀ i : Fin 3, HasParticle T.double (vertex i) (2 * T.angle i) := by
  have hπ := Real.pi_pos
  have hγ := h.pos
  haveI : Fact (0 < 2 * γ) := ⟨by linarith⟩
  have hA := T.isRegularSphere
  obtain ⟨d₁, d₂⟩ := ScatterGlue.lightDiscs hA hP
  obtain ⟨o1, o2, -, -⟩ := ScatterGlue.IsReplaced.parts_old hP
  obtain ⟨P, hPa, hPc⟩ := exists_isAngle_cir T h hP
  have hcov := hPa.cov (by linarith : (0 : ℝ) < 2 * γ)
  have hpair₀ := ScatterProduct.isHypSidePair_of_cov d₁ hcov
  have hpair : IsHypSidePair T.double Cm Hm false (fun s : ℝ => (P ((2 * γ * s : ℝ) : AddCircle (2 * γ)) : Dbl)) fun s => (2 * γ * s + Real.pi) / (2 * Real.pi) := by
    have := isHypSidePair_smul hpair₀ (GTilde.rot Real.pi)
    convert this using 1
    funext s; rw [GTilde.rot_apply]; ring
  have hpart : ∀ i : Fin 3, HasParticle T.double (vertex i) (2 * T.angle i) := fun i => ⟨_, inferInstance, _, T.isApexLink i, minkQ_ellLink _ _, coneAngle_ellLink _ _⟩
  have hvm : ∀ i : Fin 3, i ≠ 0 → vertex i ∈ Hm := fun i hi => o1 ▸ Or.inr (by
    have := T.vertex_mem_singPiece i
    rwa [sgV, decide_eq_false hi] at this)
  have hv0 : vertex 0 ∉ Hm := fun hc => by
    have h0 : vertex 0 ∈ T.double.hypPart true := Or.inr (by have := T.vertex_mem_singPiece 0; rwa [sgV, decide_eq_true rfl] at this)
    rw [← o1] at hc
    exact Set.disjoint_left.1 T.double.disjoint_hypPart h0 hc
  have hsing : Hm ∩ T.double.sing = {vertex 1, vertex 2} := by
    ext z
    constructor
    · rintro ⟨hz, ⟨i, rfl⟩⟩
      fin_cases i
      · exact absurd hz hv0
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hvm 1 (by decide), ⟨1, rfl⟩⟩
      · exact ⟨hvm 2 (by decide), ⟨2, rfl⟩⟩
  have hcov' : Cov T.double Cm false (fun a : ℝ => P ((2 * γ * a : ℝ) : AddCircle (2 * γ))) fun s => (2 * γ * s + Real.pi) / (2 * Real.pi) := by
    refine ⟨hcov.cover, hpair.contD, hpair.isOpenMap, fun e he a hae => ?_⟩
    obtain ⟨G, hG⟩ := hcov.reads e he a hae
    refine ⟨G * lor (GTilde.rot (-Real.pi)), ?_⟩
    filter_upwards [hG] with a' ha'
    rw [ha', mul_smul, ← bdPt_apply, GTilde.rot_apply]
    congr 2; ring
  have hmono : StrictMono fun s : ℝ => (2 * γ * s + Real.pi) / (2 * Real.pi) := fun s t hst => by
    show (2 * γ * s + Real.pi) / (2 * Real.pi) < (2 * γ * t + Real.pi) / (2 * Real.pi)
    gcongr
  have hhol : ∀ s : ℝ, (2 * γ * (s + 1) + Real.pi) / (2 * Real.pi) = GTilde.rot (2 * γ) ((2 * γ * s + Real.pi) / (2 * Real.pi)) := fun s => by rw [GTilde.rot_apply]; ring
  -- the coordinates of the vertices
  have hT0 : T.v 0 = mink3 1 0 0 := by
    have h1 : T.v 0 = ((HS.pole 2 : HS 2) : 𝕄) := h.pole
    rw [h1]
    show Causal.Flat.timeUnit 2 = _
    rw [timeUnit_eq]
  have hpast : ∀ i : Fin 3, i ≠ 0 → (T.v i).1 < 0 := fun i hi => by
    fin_cases i
    · exact absurd rfl hi
    · exact T.past₁
    · exact T.past₂
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ h.lt
  have hnj : T.n j = mink3 0 0 1 := h.side
  have hnj' : T.n j' = mink3 0 (Real.sin γ) (-Real.cos γ) := h.side'
  -- the two edges
  have s1 : SeenOutward T.double Hm Cm false (fun s : ℝ => (P ((2 * γ * s : ℝ) : AddCircle (2 * γ)) : Dbl)) (fun s => (2 * γ * s + Real.pi) / (2 * Real.pi)) (vertex j') := by
    have k1 : (T.v j').2 1 = 0 := by
      have := T.orth j' j h.hjj'
      rw [hnj, minkB_coords] at this; simpa using this
    have k2 := T.inside j'
    rw [hnj', minkB_coords] at k2
    simp only [mink3_fst, mink3_snd_zero, mink3_snd_one, k1] at k2
    have k3 : 0 < (T.v j').2 0 := by
      have : 0 < Real.sin γ * (T.v j').2 0 := by linarith
      exact pos_of_mul_pos_right this hsγ.le
    have k4 := T.v_unit j'
    rw [minkQ_coords, k1] at k4
    refine seenOutward_edge T hP hPc (k := j) (w := j') (a₀ := 0) (x := (T.v j').1) (y := (T.v j').2 0) h.hj h.hj' h.hjj' hT0 ?_ k3 (hpast j' h.hj'.symm) (by linarith) ?_ hpair
    · apply mink3_ext
      · simp
      · simp
      · simp [k1]
    · filter_upwards [Ioo_mem_nhds (show -γ < 0 by linarith) hγ] with a ha using cir_read T h ha
  have s2 : SeenOutward T.double Hm Cm false (fun s : ℝ => (P ((2 * γ * s : ℝ) : AddCircle (2 * γ)) : Dbl)) (fun s => (2 * γ * s + Real.pi) / (2 * Real.pi)) (vertex j) := by
    have k1 : Real.sin γ * (T.v j).2 0 = Real.cos γ * (T.v j).2 1 := by
      have := T.orth j j' h.hjj'.symm
      rw [hnj', minkB_coords] at this
      simp only [mink3_fst, mink3_snd_zero, mink3_snd_one] at this; linarith
    have k2 := T.inside j
    rw [hnj, minkB_coords] at k2
    simp only [mink3_fst, mink3_snd_zero, mink3_snd_one] at k2
    set y := Real.cos γ * (T.v j).2 0 + Real.sin γ * (T.v j).2 1 with hy
    have hcs := Real.cos_sq_add_sin_sq γ
    have e0 : (T.v j).2 0 = y * Real.cos γ := by rw [hy]; linear_combination (-(T.v j).2 0) * hcs + Real.sin γ * k1
    have e1 : (T.v j).2 1 = y * Real.sin γ := by rw [hy]; linear_combination (-(T.v j).2 1) * hcs - Real.cos γ * k1
    have k3 : 0 < y := by
      have : 0 < y * Real.sin γ := by rw [← e1]; linarith
      exact pos_of_mul_pos_left this hsγ.le
    have k4 := T.v_unit j
    rw [minkQ_coords, e0, e1] at k4
    refine seenOutward_edge T hP hPc (k := j') (w := j) (a₀ := γ) (x := (T.v j).1) (y := y) h.hj' h.hj h.hjj'.symm hT0 ?_ k3 (hpast j h.hj.symm) (by linear_combination (-1) * k4 + y ^ 2 * hcs) ?_ hpair
    · apply mink3_ext
      · simp
      · simp [e0]
      · simp [e1]
    · filter_upwards [Ioo_mem_nhds hγ (show γ < 2 * γ by linarith)] with a ha using cir_read' T h ha
  refine ⟨_, _, hcov', ⟨d₁.surface, d₁.region, d₁.compact, hpair, hmono, surjective_of_lt hpair.contD hhol fun y => ?_, hhol, fun s => d₁.regular _ (P _).2⟩, fun z hz => ?_, fun i hi => ?_, hsing, hpart⟩
  · rw [GTilde.rot_apply]
    have : 0 < 2 * γ / (2 * Real.pi) := by positivity
    linarith
  · obtain ⟨i, rfl⟩ := hz.2
    exact ⟨_, hpart i, (T.cone_lt i).le⟩
  · have hi' : i = j ∨ i = j' := by
      have h1 := h.hj; have h2 := h.hj'; have h3 := h.hjj'
      clear * - hi h1 h2 h3; revert i j j'; decide
    rcases hi' with rfl | rfl
    · exact s2
    · exact s1

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {f : GTilde} {x x' : M} {β β' : ℝ}

/-- The data of a past disc of two particles. -/
theorem exists_dev_two (l : IsLightDisc A H Z false) (hf : HasHolonomy A Z f) (he : GTilde.IsElliptic f) (hx : HasParticle A x (2 * β)) (hx' : HasParticle A x' (2 * β')) (hβ : β ∈ Ioo 0 Real.pi)
    (hβ' : β' ∈ Ioo 0 Real.pi) (hne : x ≠ x') (h1 : H ∩ A.sing = {x, x'}) : ∃ (E₀ : ℝ → Z) (D : ℝ → ℝ), Cov A Z false E₀ D ∧
      IsDevDisc A H Z false (fun s => (E₀ s : M)) D (GTilde.rot (GTilde.angle f)) ∧ Massive A H ∧ Real.sin (GTilde.angle f / 2) ≠ 0 ∧
      (SeenOutward A H Z false (fun s => (E₀ s : M)) D x ∨ SeenOutward A H Z false (fun s => (E₀ s : M)) D x') ∧ 0 < GTilde.angle f ∧ GTilde.angle f / 2 + Real.pi < β + β' := by
  obtain ⟨E₀, D, hE, h⟩ := exists_isDevDisc l hf he
  have hM : Massive A H := fun z hz => by
    rw [h1] at hz
    rcases hz with rfl | rfl
    · exact ⟨_, hx, by linarith [hβ.2]⟩
    · exact ⟨_, hx', by linarith [hβ'.2]⟩
  have h0 := ScatterGlue.angle_pos hf (Or.inl he)
  have hs := ScatterGlue.sin_ne_zero_of_isElliptic he
  have he' : GTilde.IsElliptic (GTilde.rot (GTilde.angle f)) := by
    obtain ⟨g, hg⟩ := GTilde.isRotLift_angle (Or.inl he)
    have h2 : PSL2.trSq (GTilde.toPSL f) < 4 := he
    rw [hg] at h2
    show PSL2.trSq _ < 4
    rw [map_mul, map_mul, map_inv, PSL2.trSq_conj] at h2
    exact h2
  have ho := exists_seenOutward h hM hx hx' hβ hβ' hne h1 hs
  refine ⟨E₀, D, hE, h, hM, hs, ho, h0, ?_⟩
  rcases ho with ⟨v, X, j, r, -⟩ | ⟨v, X, j, r, -⟩
  · obtain ⟨Y, P, P', hY, hXY, k1, k2, k3⟩ := r.pair h hM hx (by linarith [hβ.2]) hx' (by linarith [hβ'.2]) hne h1
    exact (angles_of_pair hβ hβ' k1 k2 (fun e => hXY (eq_of_ctr_eq r.mem_hyp hY e)) h0 he' k3).1
  · obtain ⟨Y, P, P', hY, hXY, k1, k2, k3⟩ := r.pair h hM hx' (by linarith [hβ'.2]) hx (by linarith [hβ.2]) hne.symm (by rw [h1, pair_comm])
    have := (angles_of_pair hβ' hβ k1 k2 (fun e => hXY (eq_of_ctr_eq r.mem_hyp hY e)) h0 he' k3).1
    linarith

/-- **Every past disc of two particles is the one of a triangle.** `H` is a past disc with its circle of light `Z`, elliptic of real angle `Θ`, and exactly two particles `x`, `x'` of angles `2β`, `2β'` less than `2π`.
For every triangle of `HS²` of angles `Θ/2`, `β`, `β'` whose first vertex is at the pole there is an isomorphism, defined near the closed disc, onto the past disc of its double, and it keeps the names. -/
theorem exists_isDiscMap_polar (l : IsLightDisc A H Z false) (hf : HasHolonomy A Z f) (he : GTilde.IsElliptic f) (hx : HasParticle A x (2 * β)) (hx' : HasParticle A x' (2 * β')) (hβ : β ∈ Ioo 0 Real.pi)
    (hβ' : β' ∈ Ioo 0 Real.pi) (hne : x ≠ x') (h1 : H ∩ A.sing = {x, x'}) (T : HSTriangle) {j j' : Fin 3} (t1 : T.angle 1 = β) (t2 : T.angle 2 = β')
    (h : T.toSideTriangle.IsPolar 0 j j' (GTilde.angle f / 2)) {Ud Hm Hp Cm Cp : Set Dbl} (hP : Thierry.RegularPicture T.double Ud Hm Hp Cm Cp) :
    ∃ P : OpenPartialHomeomorph M Dbl, IsDiscMap A T.double H Hm P ∧ P x = vertex 1 ∧ P x' = vertex 2 := by
  obtain ⟨E₀, D, hE, hd, hM, hs, ho, h0, h3⟩ := exists_dev_two l hf he hx hx' hβ hβ' hne h1
  obtain ⟨E₂, D₂, hE₂, hd₂, hM₂, ho₂, hs₂, hp₂⟩ := triangle_data T h hP
  obtain ⟨d₁, -⟩ := ScatterGlue.lightDiscs T.isRegularSphere hP
  rw [show 2 * (GTilde.angle f / 2) = GTilde.angle f by ring] at hd₂
  have p1 := hp₂ 1
  have p2 := hp₂ 2
  rw [t1] at p1
  rw [t2] at p2
  have hv12 : vertex 1 ≠ vertex 2 := fun e => absurd (vertex_injective e) (by decide)
  have key : ∃ (c : ℝ) (Φ : M → Dbl), IsSame A H (fun s => (E₀ s : M)) D T.double Hm (fun s => (E₂ s : Dbl)) (fun s => GTilde.rot c (D₂ s)) Φ ∧ Φ x = vertex 1 ∧ Φ x' = vertex 2 := by
    rcases ho with ho | ho
    · exact same_of_seenOutward hd hM hd₂ hM₂ hx hx' p1 p2 hβ hβ' hne hv12 h1 hs₂ hs ho (ho₂ 1 (by decide))
    · obtain ⟨c, Φ, k1, k2, k3⟩ := same_of_seenOutward hd hM hd₂ hM₂ hx' hx p2 p1 hβ' hβ hne.symm hv12.symm (by rw [h1, pair_comm]) (by rw [hs₂, pair_comm]) hs ho (ho₂ 2 (by decide))
      exact ⟨c, Φ, k1, k3, k2⟩
  obtain ⟨c, Φ, k1, k2, k3⟩ := key
  obtain ⟨P, q1, q2⟩ := k1.exists_isDiscMap l d₁ hd (hd₂.rotate c) hE fun _ => rfl
  have hxm : x ∈ closure H := subset_closure (h1 ▸ Or.inl rfl : x ∈ H ∩ A.sing).1
  have hxm' : x' ∈ closure H := subset_closure (h1 ▸ Or.inr rfl : x' ∈ H ∩ A.sing).1
  exact ⟨P, q1, by rw [q2 x hxm, k2], by rw [q2 x' hxm', k3]⟩

end Main

end

section

open GX.HypExpDisc (IsHypSidePair bdPt)
open GX.ConeRecutCircle
open GX.ScatterGlue (HasParticle IsLightDisc Cov IsDiscMap IsAngle IsProj lightDiscs)
open GX.EndsProjective (HasHolonomy IsProjectiveEnds)
open GX.AnnulusIso (IsRegularSphere)
open GX.LeafEndsRegular (FutureEnd PastEnd)
open GX.HSTri

/-! ## 12. The theorems -/

section Discs

universe u w

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {f f' : GTilde} {x x' : M} {β β' : ℝ}
  {N : Type w} [TopologicalSpace N] {B : SingularHSStructure N} {K W : Set N} {y y' : N}

theorem _root_.GX.ScatterGlue.HasParticle.neg {θ : ℝ} (h : HasParticle A x θ) : HasParticle A.neg x θ := by
  obtain ⟨L, _, C, l1, l2, l3⟩ := h
  exact ⟨L, inferInstance, C.neg, l1.neg, by
    show Causal.Flat.minkQ (((-C.pt : HS 2)) : Causal.Minkowski 2) < 0
    rw [coe_neg_sphere, Causal.Flat.minkQ_neg]; exact l2, (GammaLinkCircle.coneAngle_neg C).trans l3⟩

theorem _root_.GX.ScatterGlue.IsDiscMap.of_neg {P : OpenPartialHomeomorph M N} (h : IsDiscMap A.neg B.neg H K P) : IsDiscMap A B H K P := by
  refine ⟨?_, h.source, h.image⟩
  have h1 : A.neg.neg.IsIso B.neg.neg P := h.iso.neg
  have h2 : A.IsIso A.neg.neg (OpenPartialHomeomorph.refl M) := A.isIso_neg_neg
  have h3 : B.neg.neg.IsIso B (OpenPartialHomeomorph.refl N) := B.isIso_neg_neg'
  have h4 := h2.trans (h1.trans h3)
  rwa [OpenPartialHomeomorph.trans_refl, OpenPartialHomeomorph.refl_trans] at h4

/-- **Every past disc of two particles is the one of a triangle**: `H` a past disc with its circle of light `Z`, elliptic of real angle `Θ`, and exactly two particles `x`, `x'`, of angles `2β`, `2β'` less than `2π`. Then
`β + β' > π + Θ/2`, and there is a triangle `T` of `HS²` of angles `Θ/2`, `β`, `β'` and an isomorphism, defined near the closed disc, from `H` onto the past disc of the double of `T`, which sends `x`, `x'` to the vertices `1`, `2`. -/
theorem exists_triangle (l : IsLightDisc A H Z false) (hf : HasHolonomy A Z f) (he : GTilde.IsElliptic f) (hx : HasParticle A x (2 * β)) (hx' : HasParticle A x' (2 * β')) (hβ : β ∈ Ioo 0 Real.pi)
    (hβ' : β' ∈ Ioo 0 Real.pi) (hne : x ≠ x') (h1 : H ∩ A.sing = {x, x'}) :
    GTilde.angle f / 2 + Real.pi < β + β' ∧ ∃ T : HSTriangle, T.angle 0 = GTilde.angle f / 2 ∧ T.angle 1 = β ∧ T.angle 2 = β' ∧
      (∃ Z', IsLightDisc T.double (T.double.hypPart false) Z' false) ∧
      ∃ P : OpenPartialHomeomorph M Dbl, IsDiscMap A T.double H (T.double.hypPart false) P ∧ P x = vertex 1 ∧ P x' = vertex 2 := by
  obtain ⟨-, -, -, -, -, -, -, h0, h3⟩ := exists_dev_two l hf he hx hx' hβ hβ' hne h1
  obtain ⟨T, t0, t1, t2, j, j', h⟩ := exists_polar_triangle (show 0 < GTilde.angle f / 2 by linarith) hβ.2 hβ'.2 h3
  obtain ⟨Ud, Hm, Hp, Cm, Cp, hP⟩ := T.isRegularSphere.exists_picture
  obtain ⟨P, p1, p2, p3⟩ := exists_isDiscMap_polar l hf he hx hx' hβ hβ' hne h1 T t1 t2 h hP
  have o1 := (ScatterGlue.IsReplaced.parts_old hP).1
  exact ⟨h3, T, t0, t1, t2, ⟨Cm, o1.symm ▸ (lightDiscs T.isRegularSphere hP).1⟩, P, o1.symm ▸ p1, p2, p3⟩

/-- **A disc of two particles is determined by its two angles and its total angle**, with the names of the particles; for both signs. -/
theorem exists_isDiscMap_two (l : IsLightDisc A H Z b) (l' : IsLightDisc B K W b) (hf : HasHolonomy A Z f) (hf' : HasHolonomy B W f') (he : GTilde.IsElliptic f) (he' : GTilde.IsElliptic f')
    (hff : GTilde.angle f = GTilde.angle f') (hx : HasParticle A x (2 * β)) (hx' : HasParticle A x' (2 * β')) (hy : HasParticle B y (2 * β)) (hy' : HasParticle B y' (2 * β')) (hβ : β ∈ Ioo 0 Real.pi)
    (hβ' : β' ∈ Ioo 0 Real.pi) (hne : x ≠ x') (hne' : y ≠ y') (h1 : H ∩ A.sing = {x, x'}) (h1' : K ∩ B.sing = {y, y'}) :
    ∃ P : OpenPartialHomeomorph M N, IsDiscMap A B H K P ∧ P x = y ∧ P x' = y' := by
  have key : ∀ {A : SingularHSStructure M} {B : SingularHSStructure N}, IsLightDisc A H Z false → IsLightDisc B K W false → HasHolonomy A Z f → HasHolonomy B W f' → HasParticle A x (2 * β) →
      HasParticle A x' (2 * β') → HasParticle B y (2 * β) → HasParticle B y' (2 * β') → H ∩ A.sing = {x, x'} → K ∩ B.sing = {y, y'} →
      ∃ P : OpenPartialHomeomorph M N, IsDiscMap A B H K P ∧ P x = y ∧ P x' = y' := by
    intro A B l l' hf hf' hx hx' hy hy' h1 h1'
    obtain ⟨-, -, -, -, -, -, -, h0, h3⟩ := exists_dev_two l hf he hx hx' hβ hβ' hne h1
    obtain ⟨T, t0, t1, t2, j, j', h⟩ := exists_polar_triangle (show 0 < GTilde.angle f / 2 by linarith) hβ.2 hβ'.2 h3
    obtain ⟨Ud, Hm, Hp, Cm, Cp, hP⟩ := T.isRegularSphere.exists_picture
    obtain ⟨P, p1, p2, p3⟩ := exists_isDiscMap_polar l hf he hx hx' hβ hβ' hne h1 T t1 t2 h hP
    obtain ⟨Q, q1, q2, q3⟩ := exists_isDiscMap_polar l' hf' he' hy hy' hβ hβ' hne' h1' T t1 t2 (by rw [← hff]; exact h) hP
    have d₁ := (lightDiscs T.isRegularSphere hP).1
    have hym : y ∈ Q.source := q1.source (subset_closure (h1' ▸ Or.inl rfl : y ∈ K ∩ B.sing).1)
    have hym' : y' ∈ Q.source := q1.source (subset_closure (h1' ▸ Or.inr rfl : y' ∈ K ∩ B.sing).1)
    refine ⟨P.trans Q.symm, p1.trans (q1.symm l' d₁) l d₁, ?_, ?_⟩
    · show Q.symm (P x) = y
      rw [p2, ← q2, Q.left_inv hym]
    · show Q.symm (P x') = y'
      rw [p3, ← q3, Q.left_inv hym']
  cases b
  · exact key l l' hf hf' hx hx' hy hy' h1 h1'
  · have m1 : HasHolonomy A.neg Z f := (ScatterGlue.isProj_neg (A := A) (b := true)).hasHolonomy l l.neg hf
    have m2 : HasHolonomy B.neg W f' := (ScatterGlue.isProj_neg (A := B) (b := true)).hasHolonomy l' l'.neg hf'
    obtain ⟨P, p1, p2⟩ := key l.neg l'.neg m1 m2 hx.neg hx'.neg hy.neg hy'.neg h1 h1'
    exact ⟨P, p1.of_neg, p2⟩

/-- **A projective map between the circles of two discs with one particle of the same angle less than `2π` extends to the discs.** -/
theorem exists_isDiscMap_one (l : IsLightDisc A H Z b) (l' : IsLightDisc B K W b) (hf : HasHolonomy A Z f) (hlt : ∀ t, t < f t) {k : Z ≃ₜ W} (hk : IsProj A B b b k) {θ : ℝ} (hx : HasParticle A x θ)
    (hy : HasParticle B y θ) (hθ0 : 0 < θ) (hθ : θ < 2 * Real.pi) (h1 : H ∩ A.sing = {x}) (h1' : K ∩ B.sing = {y}) :
    ∃ P : OpenPartialHomeomorph M N, IsDiscMap A B H K P ∧ P x = y ∧ ∀ z : Z, P z = k z := by
  obtain ⟨E, D, hE, hm, hD⟩ := ScatterProduct.exists_pair l hf
  have hE' := hk.cov hE l.regular
  have hP := ScatterProduct.isHypSidePair_of_cov l hE
  have hP' := ScatterProduct.isHypSidePair_of_cov l' hE'
  have hs := surjective_of_lt hP.contD hD hlt
  have d : IsDevDisc A H Z b (fun s => (E s : M)) D f := ⟨l.surface, l.region, l.compact, hP, hm, hs, hD, fun s => l.regular _ (E s).2⟩
  have d' : IsDevDisc B K W b (fun s => ((k ∘ E) s : N)) D f := ⟨l'.surface, l'.region, l'.compact, hP', hm, hs, hD, fun s => l'.regular _ ((k ∘ E) s).2⟩
  have hM : Massive A H := fun z hz => by rw [h1] at hz; exact ⟨θ, hz ▸ hx, hθ.le⟩
  have hM' : Massive B K := fun z hz => by rw [h1'] at hz; exact ⟨θ, hz ▸ hy, hθ.le⟩
  obtain ⟨Φ, k1, k2⟩ := same_of_one d hM d' hM' hx hy hθ0 hθ h1 h1'
  obtain ⟨P, p1, p2⟩ := k1.exists_isDiscMap l l' d d' hE fun _ => rfl
  refine ⟨P, p1, by rw [p2 x (subset_closure (h1 ▸ rfl : x ∈ H ∩ A.sing).1), k2], fun z => ?_⟩
  obtain ⟨s, rfl⟩ := hE.cover.surjective z
  rw [p2 _ (l.mem_closure.2 (Or.inr (E s).2)), k1.circle s s rfl]; rfl

end Discs

section Spheres

universe u w

variable {S : Type u} [TopologicalSpace S] {B : SingularHSStructure S} {Td Hm Hp Cm Cp : Set S} {f : GTilde}

/-- **On a causally regular sphere the holonomies of the two circles have no fixed point.** -/
theorem lt_of_regular (hS : IsRegularSphere B) (hP : Thierry.RegularPicture B Td Hm Hp Cm Cp) (hf : HasHolonomy B Cm f ∨ HasHolonomy B Cp f) (t : ℝ) : t < f t := by
  haveI : CompactSpace S := hS.sphere.some.symm.compactSpace
  obtain ⟨d₁, d₂⟩ := lightDiscs hS hP
  obtain ⟨-, -, hTs, -⟩ := hS.annulus hP
  have hT : Td ∈ B.dsRegions := by rw [hP.ds]; rfl
  have hc : ¬ ∃ γ : ℝ → S, B.IsClosedCausalCurve γ ∧ range γ ⊆ Td := fun ⟨γ, h1, _⟩ => hS.causal.2 ⟨γ, h1⟩
  have key : ∀ {H Z : Set S} {b : Bool}, IsLightDisc B H Z b → PosposBothAssembly.IsAdjacentAlong B Td H Z → HasHolonomy B Z f → t < f t := by
    intro H Z b l ha hf
    have h1 := (AnnulusFullTurn.not_degreeZero_of_adjacent hS.surface hT hTs hc ha).2
    have h2 : ∀ x, f x ≠ x := fun x hx => h1 (by
      letI := B.regChartedSpace
      haveI := B.hasGroupoid_reg
      obtain ⟨hC, h3⟩ := hf
      exact ⟨hC, f, h3, x, hx⟩)
    obtain ⟨E, D, -, hm, hD⟩ := ScatterProduct.exists_pair l hf
    exact GTilde.lt_apply_of_forall_ne h2 (show D 0 < f (D 0) by rw [← hD]; exact hm (by norm_num)) t
  rcases hf with hf | hf
  · exact key d₁ hP.adj_past hf
  · exact key d₂ hP.adj_future hf

end Spheres

end

section

open GX.HypExpDisc (IsHypSidePair bdPt)
open GX.ConeRecutCircle
open GX.ScatterGlue (HasParticle IsLightDisc Cov IsDiscMap IsAngle IsProj lightDiscs IsCollision TwoTwo)
open GX.EndsProjective (HasHolonomy IsProjectiveEnds)
open GX.AnnulusIso (IsRegularSphere)
open GX.LeafEndsRegular (FutureEnd PastEnd)

section Collisions

universe u w

variable {S : Type u} [TopologicalSpace S] {B : SingularHSStructure S} {Td Hm Hp Cm Cp : Set S} {f f' : GTilde}
  {S' : Type w} [TopologicalSpace S'] {B' : SingularHSStructure S'} {Td' Hm' Hp' Cm' Cp' : Set S'}

/-- A past circle and a future one have one lifted holonomy. -/
theorem exists_hasHolonomy (hS : IsRegularSphere B) (hP : Thierry.RegularPicture B Td Hm Hp Cm Cp) : ∃ f, HasHolonomy B Cm f ∧ HasHolonomy B Cp f := by
  obtain ⟨d₁, d₂⟩ := lightDiscs hS hP
  obtain ⟨h₀, ⟨-, hp₀⟩, -⟩ := ScatterGlue.isProj_of_leaves hS hP (one_pow 2)
  have hC := d₁.isPhotonCircle
  letI := B.regChartedSpace
  haveI := B.hasGroupoid_reg
  obtain ⟨f, hf⟩ := hC.exists_hasLiftedHolonomy
  have h1 : HasHolonomy B Cm f := ⟨hC, hf⟩
  exact ⟨f, h1, hp₀.hasHolonomy d₁ d₂ h1⟩

/-- The real angle of a circle is determined. -/
theorem angle_unique {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {Z : Set M} (hf : HasHolonomy A Z f) (hf' : HasHolonomy A Z f') : GTilde.angle f = GTilde.angle f' := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  obtain ⟨hC, h1⟩ := hf
  obtain ⟨hC', h2⟩ := hf'
  letI := hC.rp1ChartedSpace
  haveI := hC.rp1_hasGroupoid
  obtain ⟨h, rfl⟩ := h1.conj h2
  rw [GTilde.angle_conj]

theorem disc_sing (hP : Thierry.RegularPicture B Td Hm Hp Cm Cp) {P Q : Set S} (hs : B.sing = P ∪ Q) (h1 : P ⊆ B.hypPart false) (h2 : Q ⊆ B.hypPart true) :
    Hm ∩ B.sing = P ∧ Hp ∩ B.sing = Q := by
  obtain ⟨o1, o2, -, -⟩ := ScatterGlue.IsReplaced.parts_old hP
  rw [o1] at h1
  rw [o2] at h2
  have hd : ∀ x, x ∈ Hp → x ∉ Hm := fun x hx hx' => Set.disjoint_left.1 B.disjoint_hypPart (by rw [o2]; exact hx) (by rw [o1]; exact hx')
  constructor
  · ext x
    rw [hs]
    exact ⟨fun ⟨hx, hx'⟩ => hx'.resolve_right fun hq => hd x (h2 hq) hx, fun hx => ⟨h1 hx, Or.inl hx⟩⟩
  · ext x
    rw [hs]
    exact ⟨fun ⟨hx, hx'⟩ => hx'.resolve_left fun hq => hd x hx (h1 hq), fun hx => ⟨h2 hx, Or.inr hx⟩⟩

theorem range_two {α : Type*} (p : Fin 2 → α) : range p = {p 0, p 1} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> exact mem_range_self _

/-- The circle of a disc of one particle of angle `2γ < 2π` is elliptic of real angle `2γ`. -/
theorem angle_of_one {H Z : Set S} {b : Bool} {q : S} {γ : ℝ} (hγ : γ ∈ Ioo 0 Real.pi) (l : IsLightDisc B H Z b) (hf : HasHolonomy B Z f) (hlt : ∀ t, t < f t) (h1 : H ∩ B.sing = {q})
    (hq : HasParticle B q (2 * γ)) : GTilde.IsElliptic f ∧ GTilde.angle f = 2 * γ := by
  obtain ⟨L, P, pt, n1, n2, n3, rfl⟩ := ScatterProduct.holonomy_eq_total l hf hlt (θ := fun _ => 2 * γ) fun x hx => by
    rw [h1] at hx; exact ⟨hx ▸ hq, by linarith [hγ.2]⟩
  have hL : L = [q] := by
    have h2 : ∀ x, x ∈ L ↔ x = q := fun x => by
      have : x ∈ L ↔ x ∈ H ∩ B.sing := by rw [← n2]; rfl
      rw [this, h1]; rfl
    have h3 : L.Perm [q] := (List.perm_ext_iff_of_nodup n1 (List.nodup_singleton q)).2 fun x => by rw [h2, List.mem_singleton]
    exact List.perm_singleton.1 h3
  subst hL
  have h4 := (n3 q (List.mem_singleton.2 rfl)).isRotLift
  rw [List.map_cons, List.map_nil, Scatter.total_singleton]
  exact ⟨(h4.isSlow (by linarith [hγ.1]) (by linarith [hγ.2])).1, h4.angle_eq⟩

/-- **Two into one: the three angles determine the collision.** `B` and `B'` are causally regular spheres, whose singular points are two past particles of angles `2β₀`, `2β₁` and a future one of angle `2γ`, all in `]0, 2π[`.
Then `β₀ + β₁ > π + γ`, and there is an isomorphism of `B` onto `B'` which keeps the names of the three particles. -/
theorem two_into_one_unique (hS : IsRegularSphere B) (hS' : IsRegularSphere B') {β : Fin 2 → ℝ} {γ : ℝ} (hβ : ∀ i, β i ∈ Ioo 0 Real.pi) (hγ : γ ∈ Ioo 0 Real.pi) {p : Fin 2 → S} {q : S} {p' : Fin 2 → S'} {q' : S'}
    (hpi : Function.Injective p) (hpi' : Function.Injective p') (hs : B.sing = range p ∪ {q}) (hs' : B'.sing = range p' ∪ {q'}) (hp : ∀ i, p i ∈ B.hypPart false ∧ HasParticle B (p i) (2 * β i))
    (hp' : ∀ i, p' i ∈ B'.hypPart false ∧ HasParticle B' (p' i) (2 * β i)) (hq : q ∈ B.hypPart true ∧ HasParticle B q (2 * γ)) (hq' : q' ∈ B'.hypPart true ∧ HasParticle B' q' (2 * γ)) :
    γ + Real.pi < β 0 + β 1 ∧ ∃ Φ : S ≃ₜ S', B.IsIso B' Φ.toOpenPartialHomeomorph ∧ (∀ i, Φ (p i) = p' i) ∧ Φ q = q' := by
  haveI := hS.surface.1.t2Space
  haveI := hS'.surface.1.t2Space
  have hπ := Real.pi_pos
  obtain ⟨Td, Hm, Hp, Cm, Cp, hP⟩ := hS.exists_picture
  obtain ⟨Td', Hm', Hp', Cm', Cp', hP'⟩ := hS'.exists_picture
  obtain ⟨d₁, d₂⟩ := lightDiscs hS hP
  obtain ⟨d₁', d₂'⟩ := lightDiscs hS' hP'
  obtain ⟨s1, s2⟩ := disc_sing hP hs (by rintro _ ⟨i, rfl⟩; exact (hp i).1) (by rintro _ rfl; exact hq.1)
  obtain ⟨s1', s2'⟩ := disc_sing hP' hs' (by rintro _ ⟨i, rfl⟩; exact (hp' i).1) (by rintro _ rfl; exact hq'.1)
  obtain ⟨f, f1, f2⟩ := exists_hasHolonomy hS hP
  obtain ⟨f', f1', f2'⟩ := exists_hasHolonomy hS' hP'
  obtain ⟨e1, e2⟩ := angle_of_one hγ d₂ f2 (lt_of_regular hS hP (Or.inr f2)) s2 hq.2
  obtain ⟨e1', e2'⟩ := angle_of_one hγ d₂' f2' (lt_of_regular hS' hP' (Or.inr f2')) s2' hq'.2
  have hbound := (exists_triangle d₁ f1 e1 (hp 0).2 (hp 1).2 (hβ 0) (hβ 1) (hpi.ne (by decide)) (by rw [s1, range_two])).1
  rw [e2] at hbound
  -- the past discs
  obtain ⟨P₁, t1, t2, t3⟩ := exists_isDiscMap_two d₁ d₁' f1 f1' e1 e1' (e2.trans e2'.symm) (hp 0).2 (hp 1).2 (hp' 0).2 (hp' 1).2 (hβ 0) (hβ 1) (hpi.ne (by decide)) (hpi'.ne (by decide))
    (by rw [s1, range_two]) (by rw [s1', range_two])
  -- the map of the future circles along the rays
  obtain ⟨h₀, ⟨hh₀, hp₀⟩, -⟩ := ScatterGlue.isProj_of_leaves hS hP (one_pow 2)
  obtain ⟨h₀', ⟨hh₀', hp₀'⟩, -⟩ := ScatterGlue.isProj_of_leaves hS' hP' (one_pow 2)
  set c₁ := t1.circ d₁ d₁'
  set k : Cp ≃ₜ Cp' := (h₀.symm.trans c₁).trans h₀' with hk
  have hkp : IsProj B B' true true k := by
    obtain ⟨E, D, hE⟩ := d₁.exists_cov
    have g1 := hp₀.cov hE d₁.regular
    have g2 := hp₀'.cov ((t1.isProj_circ d₁ d₁').cov hE d₁.regular) d₁'.regular
    refine ScatterGlue.isProj_of_cov g1 ?_
    convert g2 using 1
    funext s
    show h₀' (c₁ (h₀.symm (h₀ (E s)))) = _
    rw [h₀.symm_apply_apply]; rfl
  obtain ⟨P₂, r1, r2, r3⟩ := exists_isDiscMap_one d₂ d₂' f2 (lt_of_regular hS hP (Or.inr f2)) hkp hq.2 hq'.2 (by linarith [hγ.1]) (by linarith [hγ.2]) s2 s2'
  obtain ⟨Φ, m1, m2, m3⟩ := ScatterGlue.exists_extend hS hP hS' hP' t1 r1 (one_pow 2) (by
    intro x hx x' hx' z hz w hw a1 a2 a3
    have b1 : w = h₀ ⟨z, hz⟩ := DeSitterSide.futureEnd_unique a2 ((hh₀.ends x hx ⟨z, hz⟩).1 a1)
    have b2 : P₂ w = h₀' (c₁ ⟨z, hz⟩) := by
      have h3 := r3 ⟨w, hw⟩
      have h4 : k ⟨w, hw⟩ = h₀' (c₁ ⟨z, hz⟩) := by
        show h₀' (c₁ (h₀.symm ⟨w, hw⟩)) = _
        rw [show (⟨w, hw⟩ : Cp) = h₀ ⟨z, hz⟩ from Subtype.ext b1, h₀.symm_apply_apply]
      rw [h4] at h3; exact h3
    rw [b2]
    exact (hh₀'.ends x' hx' (c₁ ⟨z, hz⟩)).1 a3)
  have hpm : ∀ i, p i ∈ Hm ∩ B.sing := fun i => by rw [s1]; exact mem_range_self i
  have hqm : q ∈ Hp ∩ B.sing := by rw [s2]; rfl
  refine ⟨by linarith, Φ, m1, fun i => ?_, by rw [m3 q (subset_closure hqm.1), r2]⟩
  rw [m2 _ (subset_closure (hpm i).1)]
  fin_cases i
  · exact t2
  · exact t3

/-- An isomorphism of spheres carries the past disc to the past disc. -/
theorem past_isDiscMap {D : SingularHSStructure S'} (Φ : S ≃ₜ S') (hΦ : B.IsIso D Φ.toOpenPartialHomeomorph) (hP : Thierry.RegularPicture B Td Hm Hp Cm Cp)
    (hP' : Thierry.RegularPicture D Td' Hm' Hp' Cm' Cp') : IsDiscMap B D Hm Hm' Φ.toOpenPartialHomeomorph := by
  have o1 := (ScatterGlue.IsReplaced.parts_old hP).1
  have o1' := (ScatterGlue.IsReplaced.parts_old hP').1
  refine ⟨hΦ, fun _ _ => trivial, ?_⟩
  have h1 : ∀ z, Φ z ∈ D.hypPart false ↔ z ∈ B.hypPart false := fun z =>
    or_congr (ConeRecut.regPiece_iff_of_isIso hΦ (z := z) trivial _) (ConeRecut.singPiece_iff_of_isIso hΦ (z := z) trivial _)
  rw [← o1, ← o1']
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩; exact (h1 z).2 hz
  · intro hw
    exact ⟨Φ.symm w, (h1 _).1 (by rw [Φ.apply_symm_apply]; exact hw), Φ.apply_symm_apply w⟩

/-- **Two into two: the scattering space.** `B` is a causally regular sphere whose singular points are two past particles `p` of angles `2β₀`, `2β₁` and two future ones `q` of angles `2β'₀`, `2β'₁`, all in `]0, 2π[`.
Then there is one number `Θ > 0`, its total angle, with `Θ/2 + π < β₀ + β₁` and `Θ/2 + π < β'₀ + β'₁`, such that in every family `D` of collisions `GX.ScatterGlue.TwoTwo Θ β β'` there is one and only one `s ∈ ℝ/Θℤ` such that
`B` is isomorphic to the collision of twist `s`, with the names of the four particles; and for no other `Θ'` is `B` isomorphic to a collision of such a family. There is a family for each `Θ` with these inequalities
(`GX.ScatterGlue.nonempty_twoTwo`). So, one family being chosen for each `Θ`, the collisions of named particles up to isomorphism are the pairs `(Θ, s)`; the isomorphisms keep the orientation. -/
theorem two_into_two_classification (hS : IsRegularSphere B) {β β' : Fin 2 → ℝ} (hβ : ∀ i, β i ∈ Ioo 0 Real.pi) (hβ' : ∀ i, β' i ∈ Ioo 0 Real.pi) {p q : Fin 2 → S} (hpi : Function.Injective p)
    (hqi : Function.Injective q) (hs : B.sing = range p ∪ range q) (hp : ∀ i, p i ∈ B.hypPart false ∧ HasParticle B (p i) (2 * β i)) (hq : ∀ i, q i ∈ B.hypPart true ∧ HasParticle B (q i) (2 * β' i)) :
    ∃ Θ : ℝ, 0 < Θ ∧ Θ / 2 + Real.pi < β 0 + β 1 ∧ Θ / 2 + Real.pi < β' 0 + β' 1 ∧
      (∀ D : TwoTwo Θ β β', ∃! s : AddCircle Θ, ∃ Φ : S ≃ₜ D.S s, B.IsIso (D.B s) Φ.toOpenPartialHomeomorph ∧ (∀ i, Φ (p i) = D.F₁ s (D.v i)) ∧ ∀ i, Φ (q i) = D.F₂ s (D.w i)) ∧
      ∀ (Θ' : ℝ) (D : TwoTwo Θ' β β') (s : AddCircle Θ') (Φ : S ≃ₜ D.S s), B.IsIso (D.B s) Φ.toOpenPartialHomeomorph → Θ' = Θ := by
  haveI := hS.surface.1.t2Space
  have hπ := Real.pi_pos
  obtain ⟨Td, Hm, Hp, Cm, Cp, hP⟩ := hS.exists_picture
  obtain ⟨d₁, d₂⟩ := lightDiscs hS hP
  obtain ⟨s1, s2⟩ := disc_sing hP hs (by rintro _ ⟨i, rfl⟩; exact (hp i).1) (by rintro _ ⟨i, rfl⟩; exact (hq i).1)
  obtain ⟨f, f1, f2⟩ := exists_hasHolonomy hS hP
  have hlt := lt_of_regular hS hP (Or.inl f1)
  have s1' : Hm ∩ B.sing = {p 0, p 1} := by rw [s1, range_two]
  have s2' : Hp ∩ B.sing = {q 0, q 1} := by rw [s2, range_two]
  have hslow : Scatter.IsSlow f := by
    classical
    refine ScatterProduct.isSlow_of_lt d₁ f1 hlt ⟨p 0, by rw [s1]; exact mem_range_self 0⟩ (θ := fun x => if x = p 0 then 2 * β 0 else 2 * β 1) fun x hx => ?_
    rw [s1'] at hx
    rcases hx with rfl | rfl
    · simp only [if_true]; exact ⟨(hp 0).2, by linarith [(hβ 0).1], by linarith [(hβ 0).2]⟩
    · rw [if_neg (hpi.ne (by decide))]; exact ⟨(hp 1).2, by linarith [(hβ 1).1], by linarith [(hβ 1).2]⟩
  have he := hslow.1
  have h3 := (exists_triangle d₁ f1 he (hp 0).2 (hp 1).2 (hβ 0) (hβ 1) (hpi.ne (by decide)) s1').1
  have m2 : HasHolonomy B.neg Cp f := (ScatterGlue.isProj_neg (A := B) (b := true)).hasHolonomy d₂ d₂.neg f2
  have h4 := (exists_triangle d₂.neg m2 he (hq 0).2.neg (hq 1).2.neg (hβ' 0) (hβ' 1) (hqi.ne (by decide)) s2').1
  refine ⟨GTilde.angle f, hslow.2.1, h3, h4, fun D => ?_, fun Θ' D s Φ hΦ => ?_⟩
  · obtain ⟨g, g1, g2, g3⟩ := D.total
    have t1 : D.H₁ ∩ D.A₁.sing = {D.v 0, D.v 1} := by rw [inter_comm, D.sing₁, range_two]
    have t2 : D.H₂ ∩ D.A₂.sing = {D.w 0, D.w 1} := by rw [inter_comm, D.sing₂, range_two]
    have g1' : HasHolonomy D.A₂ D.Z₂ g := (ScatterGlue.isProj_of_add D.angle₁ D.angle₂ (s := 0) (h := D.glue 0) fun x => by rw [D.glue_apply]; rfl).hasHolonomy D.disc₁ D.disc₂ g1
    obtain ⟨P₁, a1, a2, a3⟩ := exists_isDiscMap_two D.disc₁ d₁ g1 f1 g2 he g3 (D.particle₁ 0) (D.particle₁ 1) (hp 0).2 (hp 1).2 (hβ 0) (hβ 1) (D.inj₁.ne (by decide)) (hpi.ne (by decide)) t1 s1'
    obtain ⟨P₂, b1, b2, b3⟩ := exists_isDiscMap_two D.disc₂ d₂ g1' f2 g2 he g3 (D.particle₂ 0) (D.particle₂ 1) (hq 0).2 (hq 1).2 (hβ' 0) (hβ' 1) (D.inj₂.ne (by decide)) (hqi.ne (by decide)) t2 s2'
    obtain ⟨h₀, ⟨hh₀, hp₀⟩, -⟩ := ScatterGlue.isProj_of_leaves hS hP (one_pow 2)
    set c₁ := a1.circ D.disc₁ d₁
    set c₂ := b1.circ D.disc₂ d₂
    set h : D.Z₁ ≃ₜ D.Z₂ := (c₁.trans h₀).trans c₂.symm with hh
    have hP₂h : ∀ z : D.Z₁, P₂ (h z) = h₀ (c₁ z) := fun z => by
      have : c₂ (h z) = h₀ (c₁ z) := by show c₂ (c₂.symm _) = _; rw [c₂.apply_symm_apply]; rfl
      rw [← this]; rfl
    have C : IsCollision D.A₁ D.A₂ D.H₁ D.H₂ h 1 B Td P₁ P₂ := by
      refine ⟨hS, a1.source, b1.source, a1.iso, b1.iso, ?_, fun x hx z => ?_⟩
      · rw [a1.image, b1.image, a1.image_circle D.disc₁ d₁, b1.image_circle D.disc₂ d₂]; exact hP
      · rw [hP₂h]; exact hh₀.ends x hx (c₁ z)
    obtain ⟨s, hs'⟩ := (ScatterGlue.isProj_iff_add D.disc₁.regular D.disc₂.regular D.pos D.sin_ne D.angle₁ D.angle₂ h).1 (C.isProj D.disc₁ D.disc₂ (one_pow 2))
    have hglue : h = D.glue (s : AddCircle (GTilde.angle f)) := by
      ext z
      obtain ⟨x, rfl⟩ := D.P₁.surjective z
      rw [hs' x, D.glue_apply]
    rw [hglue] at C
    obtain ⟨Φ, k1, k2, k3⟩ := ScatterGlue.iso_of_eq D.disc₁ D.disc₂ C (D.collision s) (one_pow 2)
    have q1 : ∀ i, P₁ (D.v i) = p i := fun i => by fin_cases i; exacts [a2, a3]
    have q2 : ∀ i, P₂ (D.w i) = q i := fun i => by fin_cases i; exacts [b2, b3]
    refine ⟨s, ⟨Φ, k1, fun i => ?_, fun i => ?_⟩, fun s' ⟨Φ', l1, l2, l3⟩ => ?_⟩
    · rw [← q1, k2 _ (subset_closure (D.v_mem i))]
    · rw [← q2, k3 _ (subset_closure (D.w_mem i))]
    · refine ((D.named_iso_iff s' s).1 ⟨Φ'.symm.trans Φ, ?_, fun i => ?_, fun i => ?_⟩)
      · rw [Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.symm_toOpenPartialHomeomorph]
        exact l1.symm.trans k1
      · show Φ (Φ'.symm _) = _
        rw [← l2, Φ'.symm_apply_apply, ← q1, k2 _ (subset_closure (D.v_mem i))]
      · show Φ (Φ'.symm _) = _
        rw [← l3, Φ'.symm_apply_apply, ← q2, k3 _ (subset_closure (D.w_mem i))]
  · have C := D.collision s
    obtain ⟨d, -⟩ := lightDiscs C.regular C.picture
    obtain ⟨g, g1, g2, g3⟩ := D.total
    have n1 := C.hasHolonomy D.disc₁ g1
    have n2 := ((past_isDiscMap Φ hΦ hP C.picture).isProj_circ d₁ d).hasHolonomy d₁ d f1
    rw [← g3, angle_unique n1 n2]

end Collisions

end

end GX.ScatterPair
