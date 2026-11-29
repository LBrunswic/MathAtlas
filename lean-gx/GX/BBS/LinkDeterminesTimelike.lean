import GX.BBS.LinkDeterminesDescent
import GX.BBS.HSCheminsing

/-!
# BBS l.850–853, step (1) of the converse at time-like apices and at light-like apices of one piece, and the kind of an apex as a germ invariant

Target `T-bbs-link-determines-timelike` (`roadmap/roadmap.toml`; kind research, paper `bbs`, no
`\label`; DEC-228 (b)). `papers/bbs/legacy/labeled/colI_v1.tex`, l.850–853.

> We invite the reader to convince himself that the $\R\PP^1$-structure and the additional data
> of $i^\pm(L)$ determine the $(\Gamma_p, \ell(p))$-structure on the link, hence the HS-singular
> point up to HS-isomorphism. (l.850–853)

## Main declarations

* **(i) time-like apices.** `GX.GammaLinkCircle.IsLiftedDev.apply_ne_of_timelike`: at a time-like
  `p` the lifted holonomy of a lifted developing pair has no fixed point (elliptic, or central
  `δⁿ` with `n ≠ 0`). Hence `GX.GammaLinkCircle.DevData.exists_lift_onto_of_timelike`: the
  developing map lifts through `linkCover` to a strictly monotone map onto `ℝP̃¹` (its range is a
  component of `{x | x < f x}`, `GX.IsLiftedDevPair.isComp`, which is `ℝ` when `f` has no fixed
  point). So time-like pairs join the proved cases: `…isIsoMoved_of_germIso_timelike`.
* **The holonomies of germ-isomorphic apices are conjugate**:
  `GX.GammaLinkCircle.DevData.exists_conj_hol_of_isIso`, `G ρ G⁻¹ = ρ′ᵐ` for one
  `G ∈ SO₀(1,2)` and one `m ∈ ℤ` (steps 1–5 and the deck step of the strict
  `apex_reading_deSitter`, which need no hypothesis on `p`, `p′`).
* **(ii) the kind of an apex is a germ invariant**:
  `GX.GammaLinkCircle.DevData.sign_minkQ_eq_of_germIso`, `sign Q(p) = sign Q(p′)` (time-like,
  de Sitter, light-like). Where a developing map is onto `ℝP̃¹` (time-like, trivial holonomy, by
  (i) and `exists_lift_onto_of_hol_eq_one`), the apex reading gives `G p = p′`; de Sitter
  against light-like with non-trivial holonomies is excluded by the conjugacy
  (`…hol_eq_one_of_germIso_deSitter_null`: `ρ` would fix the null vector `G⁻¹ p′`, and an element of `Γ_p`,
  `p ∈ dS²`, fixing a vector off `ℝ p` is `1`, `GX.eq_one_of_apply_eq_self_of_deSitter`). Forms by
  pieces: `…mem_deSitter_iff_of_germIso`, `…timelike_iff_of_germIso`, `…null_iff_of_germIso`.
* **The converse off light-like pairs**: `…isIsoMoved_of_germIso_of_not_null`, the converse of
  l.850–853 whenever the two apices are not both light-like.
* **Beyond the dispatch: two light-like apices of one piece.** `GX.eq_or_eq_neg_of_smul_eq_of_null`
  (at a light-like `p`, the null fixed points in `HS²` of `A ∈ Γ_p ∖ {1}` are `±p`), hence
  `…apex_reading_null_inj` (`G p = p′` when `p`, `p′` are light-like in one piece, `−p′` lying in
  the other) and `…isIsoMoved_of_germIso_null`; assembled, `…isIsoMoved_of_germIso_of_not_opposite`:
  the converse for every pair except light-like apices in opposite pieces (`p ∈ ∂ℍ²₊`, `p′ ∈ ∂ℍ²₋`
  or conversely). The piece up to the antipode: `…region_eq_or_swap_of_germIso`.
* **Opposite light-like pieces**: `GX.GammaLinkCircle.IsIsoMoved.region_eq` (a move keeps the
  piece), `GX.GammaLinkCircle.not_isIsoMoved_of_opposite`, and
  `…isIsoMoved_of_germIso_iff_of_opposite`: there the converse is equivalent to « no germ
  isomorphism ».
* **Instances** `GX.exists_timelike_round_trip`, `GX.exists_lightlike_round_trip` (both round
  trips) and `GX.exists_misner_timelike_not_germIso`; on the way, `…hol_ne_one_of_timelike` (a
  time-like circle whose cone angle is not in `2πℤ` has non-trivial holonomy for every developing
  data), `…hol_ne_one_of_delta_mul` and `GX.GammaLinkCircle.linkType_degree_lt_one_of_timelike`.

All proved, 0 `sorry`.

## Hypothesis checklist

| BBS | here |
|---|---|
| « the HS-singular point up to HS-isomorphism » (l.852) | ✓ `GermIso` of the apices (OQ-126) |
| germs ⇒ links, time-like apices | ✓ in full (`isIsoMoved_of_germIso_timelike`) |
| germs ⇒ links, apices of different kinds | ✓ excluded: the kind (sign of `Q`) is a germ invariant |
| germs ⇒ links, two light-like apices of one piece | ✓ in full (`isIsoMoved_of_germIso_null`) |
| germs ⇒ links, light-like apices of opposite pieces, degree `0` | ✗ open, `GXScaffold.BBS.LinkDeterminesOpen`'s `sorry` |

## SCOPE (disclosed)

* **(a)** The kind of an apex is read as the sign of `Q(p)` (reading of the dispatch: « its HS
  piece up to the antipode `±p` », DEC-213 widened, definitional): `ℍ²₊` and `ℍ²₋` have the same
  kind, as have `∂ℍ²₊` and `∂ℍ²₋`; `region_eq_or_swap_of_germIso` is the piece form. That a germ
  isomorphism keeps the piece itself is proved wherever a reading `G p = p′` is (every case but
  light-like apices of degree `0` in opposite pieces, where `G p = −p′` is not excluded).
* **(b)** The planner's route for (ii) through the pieces met by the punctured neighbourhoods is
  not the one taken: an extreme BTZ-like apex (`p ∈ ∂ℍ²₊`, image `i⁻ ∖ T`) and a BTZ-like de
  Sitter apex both develop their punctured neighbourhoods into `dS²` only, so those pieces do not
  separate them. The conjugacy of the holonomies does.
* **(c)** `exists_conj_hol_of_isIso` repeats steps 1–5 of the strict `apex_reading_deSitter`
  (whose statement does not expose the conjugacy), and `apex_reading_null_inj` the proof of
  `apex_reading_deSitter_inj` with the step `G p = p′` replaced; a later refactor may factor them.
* **(d)** `isIsoMoved_of_germIso_null` has an instance at degree `2` (`exists_lightlike_round_trip`,
  a round trip, with non-trivial holonomy, `hol_ne_one_of_delta_mul`) and none at degree `0`:
  light-like circles of degree `0` (cuspidal, extreme BTZ-like) are not shown to occur
  (DEC-229 (b)).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Time-like apices: the developing map is onto `ℝP̃¹` -/

section Timelike

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **At a time-like `p` the lifted holonomy has no fixed point**: it is elliptic, or central
`δⁿ` with `n ≠ 0` (`D s < f (D s)`). -/
theorem GammaLinkCircle.IsLiftedDev.apply_ne_of_timelike {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} {E : ℝ → L}
    {D : ℝ → ℝ} {f : GTilde} (h : C.IsLiftedDev θ E D f)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (x : ℝ) : f x ≠ x := by
  intro hx
  rcases h.isElliptic_of_timelike hp with he | he
  · exact he.apply_ne x hx
  · have hk : f ∈ GTilde.toPSL.ker := he
    rw [GTilde.ker_toPSL, Subgroup.mem_zpowers_iff] at hk
    obtain ⟨n, rfl⟩ := hk
    have h0 := h.lt_apply 0
    rw [GTilde.delta_zpow_apply] at hx h0
    have hn : (n : ℝ) = 0 := by linarith
    rw [hn] at h0
    linarith

end Timelike

namespace GammaLinkCircle.DevData

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **A time-like apex has its developing maps onto `ℝP̃¹`** (route (i) of
`T-bbs-link-determines-timelike`): every developing data lifts through `linkCover` to a strictly
monotone map onto `ℝ`. -/
theorem exists_lift_onto_of_timelike (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) :
    ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (D₀ : ℝ → ℝ), Continuous D₀ ∧
      (∀ s, linkCover C.pt θ (D₀ s) = Δ.d s) ∧ (StrictMono D₀ ∨ StrictAnti D₀) ∧
      range D₀ = univ := by
  set θ := tpHSEquiv C.pt
  obtain ⟨D₀, f₀, hD₀c, hD₀, hf₀⟩ := Δ.exists_lift θ
  refine ⟨θ, D₀, hD₀c, hD₀, ?_⟩
  letI := C.rp1ChartedSpace θ
  haveI := C.rp1_hasGroupoid θ
  rcases Δ.isLiftedDev_or hD₀c hD₀ hf₀ with h | h
  · exact ⟨Or.inl h.2.2.1, h.isLiftedDevPair.isComp.eq_univ (h.apply_ne_of_timelike hp)⟩
  · refine ⟨Or.inr ?_, ?_⟩
    · intro a b hab
      have := h.2.2.1 (neg_lt_neg hab)
      simpa only [Function.comp_apply, neg_neg] using this
    · have hr := h.isLiftedDevPair.isComp.eq_univ (h.apply_ne_of_timelike hp)
      refine eq_univ_of_forall fun y => ?_
      obtain ⟨s, hs⟩ : y ∈ range (D₀ ∘ Neg.neg) := hr ▸ trivial
      exact ⟨-s, hs⟩

/-- **The converse at a time-like apex** (l.850–853, DEC-228 (b)): if the apices of `𝔢(L)` and
`𝔢(L′)` have HS-isomorphic germs and one of `p`, `p′` is time-like, `L` and `L′` are isomorphic
through a move. -/
theorem isIsoMoved_of_germIso_timelike (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L'))
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∨ Causal.Flat.minkQ (C'.pt : 𝕄) < 0) :
    C.IsIsoMoved C' := by
  rcases hp with hp | hp
  · obtain ⟨θ, D₀, hD₀c, hD₀, hD₀m, hD₀u⟩ := Δ.exists_lift_onto_of_timelike hp
    exact Δ.isIsoMoved_of_germIso_of_cases Δ' h (Or.inr (Or.inr ⟨θ, D₀, hD₀c, hD₀, hD₀m, hD₀u⟩))
  · obtain ⟨θ, D₀, hD₀c, hD₀, hD₀m, hD₀u⟩ := Δ'.exists_lift_onto_of_timelike hp
    exact Δ.isIsoMoved_of_germIso_of_cases Δ' h (Or.inr (Or.inl ⟨θ, D₀, hD₀c, hD₀, hD₀m, hD₀u⟩))

/-! ## 2. The holonomies of germ-isomorphic apices are conjugate -/

/-- **The holonomies of germ-isomorphic apices are conjugate in `SO₀(1,2)`**: an HS-isomorphism
`φ` from a neighbourhood of `p̄ ∈ 𝔢(L)` with `φ(p̄) = p̄′` gives one `G ∈ SO₀(1,2)` and one
`m ∈ ℤ` with `G ρ G⁻¹ = ρ′ᵐ`. No hypothesis on `p` or `p′`. -/
theorem exists_conj_hol_of_isIso [Nonempty L] (Δ : C.DevData) (Δ' : C'.DevData)
    {φ : OpenPartialHomeomorph (BiSusp L) (BiSusp L')} (hN : BiSusp.north L ∈ φ.source)
    (hφ : Δ.suspStructure.IsIso Δ'.suspStructure φ) :
    ∃ (G : Causal.Flat.lorentz 2) (m : ℤ),
      G * (Δ.hol : Causal.Flat.lorentz 2) * G⁻¹ = ((Δ'.hol ^ m : GammaP C'.pt) :
        Causal.Flat.lorentz 2) := by
  haveI : CompactSpace L := by obtain ⟨e⟩ := C.isCircle; exact e.symm.compactSpace
  -- 1. the punctured cone `L̃ × ]0, δ[`, parametrised by `ℝ × ℝ`
  obtain ⟨δ, hδ, hδπ, hδU⟩ := BiSusp.exists_ht_lt_subset φ.open_source hN
  set τ : ℝ → ℝ := coneHt δ
  have hτ0 : ∀ r, 0 < τ r := coneHt_pos hδ
  have hτδ : ∀ r, τ r < δ := coneHt_lt hδ
  have hτπ : ∀ r, τ r < Real.pi := fun r => (hτδ r).trans hδπ
  have hτc : Continuous τ := continuous_coneHt δ
  set τI : ℝ → Icc (0 : ℝ) Real.pi := fun r => ⟨τ r, (hτ0 r).le, (hτπ r).le⟩
  have hτIc : Continuous τI := hτc.subtype_mk _
  set M : ℝ × ℝ → BiSusp L := fun x => BiSusp.mk (Δ.E x.1) (τI x.2)
  have hMc : Continuous M := BiSusp.continuous_mk'.comp
    ((Δ.periodic.isCoveringMap.continuous.comp continuous_fst).prodMk (hτIc.comp continuous_snd))
  have hMs : ∀ x, M x ∈ φ.source := fun x => hδU _ _ (hτδ x.2)
  have hMreg : ∀ x, M x ∉ BiSusp.poles L := fun x =>
    BiSusp.notMem_poles_iff.2 ⟨hτ0 x.2, hτπ x.2⟩
  set Z : ℝ × ℝ → BiSusp L' := fun x => φ (M x)
  have hZc : Continuous Z := φ.continuousOn.comp_continuous hMc hMs
  have hZreg : ∀ x, Z x ∉ BiSusp.poles L' := fun x h => hMreg x ((hφ.1 _ (hMs x)).1 h)
  -- 2. its lift to the covering of `𝔢(L′) ∖ {±C.pt̄′}`
  obtain ⟨S', T', hS'c, hT'c, hT', hZe⟩ := Δ'.exists_lift_sheet hZc hZreg
  set dev : ℝ × ℝ → HS 2 := fun x => arcPt C.pt (Δ.vlift x.1) (τ x.2)
  set dev' : ℝ × ℝ → HS 2 := fun x => arcPt C'.pt (Δ'.vlift (S' x)) (T' x)
  -- 3. local readings
  have hchart : ∀ x₁ : ℝ × ℝ, ∃ e ∈ Δ.suspAtlas, ∃ g : GammaP C.pt, M x₁ ∈ e.source ∧
      ∀ᶠ x in 𝓝 x₁, M x ∈ e.source ∧ e (M x) = (g : Causal.Flat.lorentz 2) • dev x := by
    intro x₁
    obtain ⟨e, he, hxe⟩ := Δ.suspStructure.exists_chart (hMreg x₁)
    obtain ⟨g, hg⟩ := eventually_chart_lift' (Δ := Δ) (ŝ := Prod.fst) (τ := τI ∘ Prod.snd) he
      continuous_fst (x₀ := x₁) (hτ0 x₁.2) (hτπ x₁.2) hxe
    exact ⟨e, he, g, hxe, (show ∀ᶠ x in 𝓝 x₁, M x ∈ e.source from
      hMc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe)).and hg⟩
  have hloc : ∀ x₁ : ℝ × ℝ, ∃ G : Causal.Flat.lorentz 2, ∀ᶠ x in 𝓝 x₁, dev' x = G • dev x := by
    intro x₁
    obtain ⟨e, he, g, hxe, hg⟩ := hchart x₁
    obtain ⟨e', he', hxe'⟩ := Δ'.suspStructure.exists_chart (hZreg x₁)
    obtain ⟨g₀, hg₀⟩ := hφ.2 (M x₁) (hMs x₁) (hMreg x₁) e he hxe e' he' hxe'
    obtain ⟨g', hg'⟩ := eventually_chart_lift' (Δ := Δ') (ŝ := S') (τ := T') he' hS'c
      (x₀ := x₁) (hT' x₁).1 (hT' x₁).2 (by rw [← hZe x₁]; exact hxe')
    refine ⟨((g' : Causal.Flat.lorentz 2))⁻¹ * g₀ * (g : Causal.Flat.lorentz 2), ?_⟩
    filter_upwards [hg, hg', hMc.continuousAt.eventually hg₀] with x h1 h2 h3
    rw [← hZe x] at h2
    have h3' : e' (Z x) = g₀ • e (M x) := h3
    rw [h2, h1.2] at h3'
    rw [mul_smul, mul_smul, ← h3', inv_smul_smul]
  -- 4. uniqueness of the reading (rigidity)
  have huniq : ∀ (x₁ : ℝ × ℝ) (G₁ G₂ : Causal.Flat.lorentz 2), (∀ᶠ x in 𝓝 x₁, dev' x = G₁ • dev x) →
      (∀ᶠ x in 𝓝 x₁, dev' x = G₂ • dev x) → G₁ = G₂ := by
    intro x₁ G₁ G₂ h₁ h₂
    obtain ⟨e, he, g, hxe, hg⟩ := hchart x₁
    obtain ⟨u, v, hu, hxu, hv, hxv, huv⟩ := mem_nhds_prod_iff'.1 (h₁.and (h₂.and hg))
    obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv x₁.2 hxv
    set J : Set ℝ := Ioo (τ (x₁.2 - ε / 2)) (τ (x₁.2 + ε / 2))
    have hJ : ∀ t ∈ J, ∃ r ∈ v, τ r = t := by
      intro t ht
      obtain ⟨r, hr, hrt⟩ := intermediate_value_Icc (by linarith : x₁.2 - ε / 2 ≤ x₁.2 + ε / 2)
        hτc.continuousOn ⟨ht.1.le, ht.2.le⟩
      refine ⟨r, hεv ?_, hrt⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2]
    set W : Set (BiSusp L) := BiSusp.mk' '' ((Δ.E '' u) ×ˢ {t : Icc (0 : ℝ) Real.pi | (t : ℝ) ∈ J})
    have hWo : IsOpen W := by
      refine BiSusp.isOpen_image_mk' ((Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap u
        hu).prod (isOpen_Ioo.preimage continuous_subtype_val)) ?_
      rintro ⟨σ, t⟩ ⟨-, ht⟩
      obtain ⟨r, -, hr⟩ := hJ _ ht
      exact ⟨trivial, hr ▸ hτ0 r, hr ▸ hτπ r⟩
    have hWM : ∀ y ∈ W, ∃ x ∈ u ×ˢ v, y = M x := by
      rintro _ ⟨⟨σ, t⟩, ⟨⟨a, ha, rfl⟩, ht⟩, rfl⟩
      obtain ⟨r, hr, hrt⟩ := hJ _ ht
      refine ⟨(a, r), ⟨ha, hr⟩, ?_⟩
      show BiSusp.mk (Δ.E a) t = BiSusp.mk (Δ.E a) (τI r)
      congr 1
      exact Subtype.ext hrt.symm
    have hWs : W ⊆ e.source := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hWM y hy
      exact (huv hx).2.2.1
    have hmid : τ (x₁.2 - ε / 2) < τ x₁.2 ∧ τ x₁.2 < τ (x₁.2 + ε / 2) :=
      ⟨strictMono_coneHt hδ (by linarith), strictMono_coneHt hδ (by linarith)⟩
    have hx₁W : M x₁ ∈ W := ⟨(Δ.E x₁.1, τI x₁.2), ⟨⟨x₁.1, hxu, rfl⟩, hmid⟩, rfl⟩
    set V : Set (HS 2) := (fun z => ((g : Causal.Flat.lorentz 2))⁻¹ • z) '' (e '' W)
    have hVo : IsOpen V := isOpenMap_smul _ _ (e.isOpen_image_of_subset_source hWo hWs)
    refine hs_eq_of_eqOn hVo ⟨_, _, ⟨M x₁, hx₁W, rfl⟩, rfl⟩ ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hWM y hy
    obtain ⟨hx1, hx2, -, hx3⟩ := huv hx
    show G₁ • ((g : Causal.Flat.lorentz 2))⁻¹ • e (M x) = G₂ • ((g : Causal.Flat.lorentz 2))⁻¹ • e (M x)
    rw [hx3, inv_smul_smul, ← hx1, ← hx2]
  -- 5. one reading on the connected sheet
  obtain ⟨G, hG0⟩ := hloc (0, 0)
  have hglob : ∀ x, dev' x = G • dev x := by
    set U : Set (ℝ × ℝ) := {x | ∀ᶠ y in 𝓝 x, dev' y = G • dev y}
    have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx
    have hUc : IsClosed U := by
      refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
      obtain ⟨Gx, hGx⟩ := hloc x
      filter_upwards [eventually_eventually_nhds.2 hGx] with y hy hyU
      apply hx
      have := huniq y _ _ hy hyU
      show ∀ᶠ y in 𝓝 x, dev' y = G • dev y
      rw [← this]; exact hGx
    have hU : U = univ := IsClopen.eq_univ ⟨hUc, hUo⟩ ⟨(0, 0), hG0⟩
    intro x
    have hx : x ∈ U := hU ▸ trivial
    exact hx.self_of_nhds
  -- 7. the deck transformations: `S′(s + 1, r) = S′(s, r) + m₀`
  have hZ1 : ∀ x : ℝ × ℝ, Z (x.1 + 1, x.2) = Z x := fun x => by
    have : M (x.1 + 1, x.2) = M x := by
      show BiSusp.mk (Δ.E (x.1 + 1)) _ = BiSusp.mk (Δ.E x.1) _
      rw [Δ.periodic.add_one]
    show φ (M _) = φ (M _)
    rw [this]
  have hSE : ∀ x : ℝ × ℝ, Δ'.E (S' (x.1 + 1, x.2)) = Δ'.E (S' x) ∧
      T' (x.1 + 1, x.2) = T' x := fun x => by
    have h := hZ1 x
    rw [hZe, hZe] at h
    have := BiSusp.mk'_injOn_regSet ⟨trivial, hT' _⟩ ⟨trivial, hT' _⟩ h
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  obtain ⟨m₀, hm₀⟩ := Δ'.periodic.fiber (S' (0, 0)) (S' ((0 : ℝ) + 1, 0)) (hSE (0, 0)).1.symm
  have hS1 : ∀ x : ℝ × ℝ, S' (x.1 + 1, x.2) = S' x + m₀ := by
    have heq := Δ'.periodic.isCoveringMap.eq_of_comp_eq
      (g₁ := fun x : ℝ × ℝ => S' (x.1 + 1, x.2)) (g₂ := fun x => S' x + m₀)
      (hS'c.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
      (hS'c.add continuous_const)
      (funext fun x => by
        simp only [Function.comp_apply]
        rw [(hSE x).1, Δ'.periodic.add_int]) (0, 0) hm₀
    exact fun x => congrFun heq x
  have hdev1 : ∀ x : ℝ × ℝ, dev (x.1 + 1, x.2) = (Δ.hol : Causal.Flat.lorentz 2) • dev x :=
    fun x => by
      show arcPt C.pt (Δ.vlift (x.1 + 1)) (τ x.2) = _
      rw [Δ.vlift_add_one, smul_arcPt _ Δ.hol (Δ.tpMk_vlift_ne _)]
  have hdev'1 : ∀ x : ℝ × ℝ, dev' (x.1 + 1, x.2) =
      ((Δ'.hol ^ m₀ : GammaP C'.pt) : Causal.Flat.lorentz 2) • dev' x := fun x => by
    show arcPt C'.pt (Δ'.vlift (S' (x.1 + 1, x.2))) (T' (x.1 + 1, x.2)) = _
    rw [hS1, (hSE x).2, Δ'.vlift_add_int, smul_arcPt _ _ (Δ'.tpMk_vlift_ne _)]
  -- the holonomies are conjugate: `G ρ G⁻¹ = ρ′ ^ m₀`
  set X : Causal.Flat.lorentz 2 := ((Δ'.hol ^ m₀ : GammaP C'.pt) : Causal.Flat.lorentz 2)
  set Y : Causal.Flat.lorentz 2 := G * (Δ.hol : Causal.Flat.lorentz 2) * G⁻¹
  have hYX : Y = X := by
    have h1 : ∀ x : ℝ × ℝ, Y • dev' x = X • dev' x := fun x => by
      rw [← hdev'1, hglob, hglob, hdev1]
      simp only [Y, mul_smul, inv_smul_smul]
    have h2 : ∀ x : ℝ × ℝ, dev' x = (Y⁻¹ * X * G) • dev x := fun x => by
      rw [mul_smul, mul_smul, ← hglob, ← h1, inv_smul_smul]
    have := huniq (0, 0) G (Y⁻¹ * X * G) (Eventually.of_forall hglob) (Eventually.of_forall h2)
    have h3 : Y⁻¹ * X = 1 := by
      have := congrArg (· * G⁻¹) this
      simpa [mul_assoc] using this.symm
    exact (inv_mul_eq_one.1 h3)
  exact ⟨G, m₀, hYX⟩

/-- **A de Sitter apex germ-isomorphic to a light-like apex has trivial holonomy** (so a de
Sitter apex and a light-like apex with non-trivial holonomy have non-isomorphic germs). -/
theorem hol_eq_one_of_germIso_deSitter_null (Δ : C.DevData) (Δ' : C'.DevData)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hp' : Causal.Flat.minkQ (C'.pt : 𝕄) = 0)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L')) :
    Δ.hol = 1 := by
  haveI := C.nonempty
  haveI := C'.nonempty
  obtain ⟨φ, hN, -, hφ⟩ := h
  obtain ⟨G, m, hYX⟩ := Δ.exists_conj_hol_of_isIso Δ' hN hφ
  set X : Causal.Flat.lorentz 2 := ((Δ'.hol ^ m : GammaP C'.pt) : Causal.Flat.lorentz 2)
  set v : 𝕄 := ((G⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (C'.pt : 𝕄)
  have e : (Δ.hol : Causal.Flat.lorentz 2) * G⁻¹ = G⁻¹ * X := by
    rw [← hYX]; group
  have hv : ((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v = v := by
    show (((Δ.hol : Causal.Flat.lorentz 2) * G⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (C'.pt : 𝕄) = v
    rw [e, lorentz_mul_apply, gammaP_coe_apply_pt]
  have hQv : Causal.Flat.minkQ v = 0 := by
    rw [Causal.Flat.lorentz.minkQ_apply (G⁻¹ : Causal.Flat.lorentz 2).2, hp']
  have hv0 : v ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero C'.pt)
  have htp : tpMk C.pt v ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff C.pt).1 h0
    have hQp : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
    rw [hc, Causal.Flat.minkQ_smul] at hQv
    have hc0 : c = 0 := by
      rcases mul_eq_zero.1 hQv with h | h
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
      · exact absurd h hQp.ne'
    exact hv0 (by rw [hc, hc0, zero_smul])
  exact eq_one_of_apply_eq_self_of_deSitter hp hv htp

/-! ## 3. The kind of an apex is a germ invariant -/

/-- A move keeps the sign of `Q`. -/
theorem _root_.GX.sign_minkQ_of_smul_eq (G : Causal.Flat.lorentz 2) {p p' : HS 2}
    (h : G • p = p') :
    SignType.sign (Causal.Flat.minkQ (p : 𝕄)) = SignType.sign (Causal.Flat.minkQ (p' : 𝕄)) := by
  have h1 : ((G • p : HS 2) : 𝕄) = (p' : 𝕄) := congrArg Subtype.val h
  rw [← h1, coe_hs_smul, Causal.Flat.minkQ_smul, Causal.Flat.lorentz.minkQ_apply G.2, sign_mul,
    sign_pos (pow_pos (inv_pos.2 (norm_apply_pos G p)) 2), one_mul]

/-- Germ-isomorphic apices have the same kind when the developing map of `L′` is onto `ℝP̃¹`
(the apex reading gives `G p = p′`). -/
theorem sign_minkQ_eq_of_onto (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L'))
    (hon : ∃ (θ' : TpHS C'.pt ≃ₗ[ℝ] ℂ) (D₀ : ℝ → ℝ), Continuous D₀ ∧
        (∀ s, linkCover C'.pt θ' (D₀ s) = Δ'.d s) ∧ (StrictMono D₀ ∨ StrictAnti D₀) ∧
        range D₀ = univ) :
    SignType.sign (Causal.Flat.minkQ (C.pt : 𝕄)) =
      SignType.sign (Causal.Flat.minkQ (C'.pt : 𝕄)) := by
  haveI := C.nonempty
  haveI := C'.nonempty
  obtain ⟨φ, hN, hφN, hφ⟩ := h
  obtain ⟨θ', D₀, hD₀c, hD₀, hD₀m, hD₀u⟩ := hon
  have h0 : BiSusp.ht (φ (BiSusp.north L)) = 0 := by rw [hφN]; rfl
  obtain ⟨G, hG, -⟩ := Δ.apex_reading Δ' hN hφ h0 hD₀c hD₀ hD₀m hD₀u
  exact sign_minkQ_of_smul_eq G hG

/-- **The kind of an apex is a germ invariant** (route (ii) of `T-bbs-link-determines-timelike`):
germ-isomorphic apices `p̄`, `p̄′` have `sign Q(p) = sign Q(p′)` (time-like, de Sitter or
light-like; SCOPE (a)). -/
theorem sign_minkQ_eq_of_germIso (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L')) :
    SignType.sign (Causal.Flat.minkQ (C.pt : 𝕄)) =
      SignType.sign (Causal.Flat.minkQ (C'.pt : 𝕄)) := by
  haveI := C.nonempty
  haveI := C'.nonempty
  by_cases tp : Causal.Flat.minkQ (C.pt : 𝕄) < 0
  · exact (Δ'.sign_minkQ_eq_of_onto Δ h.symm (Δ.exists_lift_onto_of_timelike tp)).symm
  by_cases tp' : Causal.Flat.minkQ (C'.pt : 𝕄) < 0
  · exact Δ.sign_minkQ_eq_of_onto Δ' h (Δ'.exists_lift_onto_of_timelike tp')
  by_cases h1 : Δ.hol = 1
  · exact (Δ'.sign_minkQ_eq_of_onto Δ h.symm (Δ.exists_lift_onto_of_hol_eq_one h1)).symm
  by_cases h1' : Δ'.hol = 1
  · exact Δ.sign_minkQ_eq_of_onto Δ' h (Δ'.exists_lift_onto_of_hol_eq_one h1')
  push Not at tp tp'
  rcases tp.eq_or_lt with hq | hq <;> rcases tp'.eq_or_lt with hq' | hq'
  · rw [← hq, ← hq']
  · exact absurd (Δ'.hol_eq_one_of_germIso_deSitter_null Δ hq' hq.symm h.symm) h1'
  · exact absurd (Δ.hol_eq_one_of_germIso_deSitter_null Δ' hq hq'.symm h) h1
  · rw [sign_pos hq, sign_pos hq']

/-- **The converse of l.850–853 off light-like pairs** (DEC-228 (b)): if the apices of `𝔢(L)` and
`𝔢(L′)` have HS-isomorphic germs and are not both light-like, `L` and `L′` are isomorphic through a
move. -/
theorem isIsoMoved_of_germIso_of_not_null (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L'))
    (hn : ¬ (Causal.Flat.minkQ (C.pt : 𝕄) = 0 ∧ Causal.Flat.minkQ (C'.pt : 𝕄) = 0)) :
    C.IsIsoMoved C' := by
  by_cases tp : Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∨ Causal.Flat.minkQ (C'.pt : 𝕄) < 0
  · exact Δ.isIsoMoved_of_germIso_timelike Δ' h tp
  push Not at tp
  have hs := Δ.sign_minkQ_eq_of_germIso Δ' h
  have hp : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := by
    rcases tp.1.eq_or_lt with hq | hq
    · rw [← hq, sign_zero] at hs
      exact absurd ⟨hq.symm, (sign_eq_zero_iff.1 hs.symm)⟩ hn
    · exact hq
  have hp' : 0 < Causal.Flat.minkQ (C'.pt : 𝕄) := by
    rw [sign_pos hp] at hs
    exact sign_eq_one_iff.1 hs.symm
  exact Δ.isIsoMoved_of_germIso_of_deSitter Δ' h hp hp'

/-- **The de Sitter kind is a germ invariant.** -/
theorem mem_deSitter_iff_of_germIso (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L')) :
    C.pt ∈ HS.piece 2 .deSitter ↔ C'.pt ∈ HS.piece 2 .deSitter := by
  have hs := Δ.sign_minkQ_eq_of_germIso Δ' h
  show 0 < Causal.Flat.minkQ (C.pt : 𝕄) ↔ 0 < Causal.Flat.minkQ (C'.pt : 𝕄)
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, hs]

/-- **The time-like kind is a germ invariant.** -/
theorem timelike_iff_of_germIso (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L')) :
    Causal.Flat.minkQ (C.pt : 𝕄) < 0 ↔ Causal.Flat.minkQ (C'.pt : 𝕄) < 0 := by
  have hs := Δ.sign_minkQ_eq_of_germIso Δ' h
  rw [← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, hs]

/-- **The light-like kind is a germ invariant.** -/
theorem null_iff_of_germIso (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L')) :
    Causal.Flat.minkQ (C.pt : 𝕄) = 0 ↔ Causal.Flat.minkQ (C'.pt : 𝕄) = 0 := by
  have hs := Δ.sign_minkQ_eq_of_germIso Δ' h
  rw [← sign_eq_zero_iff, ← sign_eq_zero_iff (a := Causal.Flat.minkQ (C'.pt : 𝕄)), hs]

/-- **The piece of an apex up to the antipode is a germ invariant** (the reading of
`T-bbs-link-determines-timelike`, SCOPE (a)): `p′` lies in the piece of `p` or in that of `−p`
(`HS.region_neg`). -/
theorem region_eq_or_swap_of_germIso (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L')) :
    HS.region C'.pt = HS.region C.pt ∨ HS.region C'.pt = HS.region (-C.pt) := by
  rw [HS.region_neg]
  have h1 := Δ.mem_deSitter_iff_of_germIso Δ' h
  have h2 := Δ.timelike_iff_of_germIso Δ' h
  have h3 := Δ.null_iff_of_germIso Δ' h
  have key : ∀ q : HS 2, (HS.region q = .deSitter ↔ 0 < Causal.Flat.minkQ (q : 𝕄)) ∧
      ((HS.region q = .hypPlus ∨ HS.region q = .hypMinus) ↔ Causal.Flat.minkQ (q : 𝕄) < 0) ∧
      ((HS.region q = .bdPlus ∨ HS.region q = .bdMinus) ↔ Causal.Flat.minkQ (q : 𝕄) = 0) := by
    intro q
    unfold HS.region
    by_cases a : 0 < Causal.Flat.minkQ (q : 𝕄)
    · rw [if_pos a]
      simp [a, a.not_gt, a.ne']
    · rw [if_neg a]
      by_cases b : Causal.Flat.minkQ (q : 𝕄) < 0
      · rw [if_pos b]
        split_ifs <;> simp [a, b, b.ne]
      · rw [if_neg b]
        have c : Causal.Flat.minkQ (q : 𝕄) = 0 := le_antisymm (not_lt.1 a) (not_lt.1 b)
        split_ifs <;> simp [c]
  have k := key C.pt
  have k' := key C'.pt
  rw [HS.mem_piece_iff_region, HS.mem_piece_iff_region] at h1
  cases hr : HS.region C.pt <;> cases hr' : HS.region C'.pt <;> simp_all [HSPiece.swap]

/-! ## 4. Two light-like apices in the same piece -/

/-- **At a light-like `p`, the null fixed points in `HS²` of `A ∈ Γ_p ∖ {1}` are `±p`**: a fixed
`q` off the ray of `p` has a direction fixed by `A`, hence tangent (`GX.GammaP.smul_eq_iff_of_null`),
so `B(p, q) = 0`, and two orthogonal null vectors are proportional. -/
theorem _root_.GX.eq_or_eq_neg_of_smul_eq_of_null {p : HS 2}
    (hp : Causal.Flat.minkQ (p : 𝕄) = 0) {A : GammaP p} (hA : A ≠ 1) {q : HS 2}
    (hq : (A : Causal.Flat.lorentz 2) • q = q) (hQ : Causal.Flat.minkQ (q : 𝕄) = 0) :
    q = p ∨ q = -p := by
  by_cases h0 : tpMk p (q : 𝕄) = 0
  · obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p).1 h0
    have hn : |c| = 1 := by
      have := norm_raySphere q
      rw [hc, norm_smul, norm_raySphere, mul_one, Real.norm_eq_abs] at this
      exact this
    rcases abs_eq (zero_le_one' ℝ) |>.1 hn with h1 | h1
    · exact Or.inl (Subtype.ext (by rw [hc, h1, one_smul]))
    · exact Or.inr (Subtype.ext (by rw [hc, h1, coe_neg_sphere, neg_one_smul]))
  · exfalso
    have hσ : A • dirOf p (q : 𝕄) = dirOf p (q : 𝕄) := by
      have h1 : (((A : Causal.Flat.lorentz 2) • q : HS 2) : 𝕄) = (q : 𝕄) := congrArg Subtype.val hq
      rw [coe_hs_smul] at h1
      have hAq : tpMk p (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (q : 𝕄)) ≠ 0 := by
        rw [tpMk_gammaP]; exact (LinearEquiv.map_ne_zero_iff _).2 h0
      rw [← dirOf_gammaP p A h0]
      conv_rhs => rw [← h1]
      rw [dirOf_smul_of_pos p hAq (inv_pos.2 (norm_apply_pos _ q))]
    have ht := (GammaP.smul_eq_iff_of_null hp hA _).1 hσ
    have ht' : nullPairing p (dirOf p (q : 𝕄) : TpHS p) = 0 := ht
    rw [coe_dirOf p h0, map_smul, nullPairing_mk p hp] at ht'
    have hB : Causal.Flat.minkB (p : 𝕄) (q : 𝕄) = 0 :=
      (smul_eq_zero.1 ht').resolve_left (inv_ne_zero (norm_ne_zero_iff.2 h0))
    obtain ⟨c, hc⟩ := Causal.Flat.eq_smul_of_null_orth hp (raySphere_ne_zero p) hQ hB
    exact h0 ((tpMk_eq_zero_iff p).2 ⟨c, hc⟩)

/-- **The apex reading at two light-like apices of one piece, with its descent**
(`apex_reading_deSitter_inj`, whose proof is followed; `G p = p′` from the conjugacy
`G ρ G⁻¹ = ρ′ᵐ`: `G p` is a null fixed point of `ρ′ᵐ ≠ 1`, so `G p = ±p′`
(`GX.eq_or_eq_neg_of_smul_eq_of_null`), and `−p′` lies in the other light-like piece, while
`G p` lies in the piece of `p`, that of `p′`). -/
theorem apex_reading_null_inj [Nonempty L] (Δ : C.DevData) (Δ' : C'.DevData)
    {φ : OpenPartialHomeomorph (BiSusp L) (BiSusp L')} (hN : BiSusp.north L ∈ φ.source)
    (hφ : Δ.suspStructure.IsIso Δ'.suspStructure φ) (h0 : BiSusp.ht (φ (BiSusp.north L)) = 0)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (hp' : Causal.Flat.minkQ (C'.pt : 𝕄) = 0)
    (hreg : HS.region C.pt = HS.region C'.pt)
    (hhol : Δ.hol ≠ 1) :
    ∃ (G : Causal.Flat.lorentz 2) (hG : G • C.pt = C'.pt) (ψ : ℝ → ℝ) (m : ℤ), Continuous ψ ∧
      (∀ s, ψ (s + 1) = ψ s + m) ∧ (∀ s, Δ'.d (ψ s) = linkMove G hG (Δ.d s)) ∧
      ∀ s₁ s₂, Δ'.E (ψ s₁) = Δ'.E (ψ s₂) → Δ.E s₁ = Δ.E s₂ := by
  haveI : CompactSpace L := by obtain ⟨e⟩ := C.isCircle; exact e.symm.compactSpace
  -- 1. the punctured cone `L̃ × ]0, δ[`, parametrised by `ℝ × ℝ`
  obtain ⟨δ, hδ, hδπ, hδU⟩ := BiSusp.exists_ht_lt_subset φ.open_source hN
  set τ : ℝ → ℝ := coneHt δ
  have hτ0 : ∀ r, 0 < τ r := coneHt_pos hδ
  have hτδ : ∀ r, τ r < δ := coneHt_lt hδ
  have hτπ : ∀ r, τ r < Real.pi := fun r => (hτδ r).trans hδπ
  have hτc : Continuous τ := continuous_coneHt δ
  set τI : ℝ → Icc (0 : ℝ) Real.pi := fun r => ⟨τ r, (hτ0 r).le, (hτπ r).le⟩
  have hτIc : Continuous τI := hτc.subtype_mk _
  set M : ℝ × ℝ → BiSusp L := fun x => BiSusp.mk (Δ.E x.1) (τI x.2)
  have hMc : Continuous M := BiSusp.continuous_mk'.comp
    ((Δ.periodic.isCoveringMap.continuous.comp continuous_fst).prodMk (hτIc.comp continuous_snd))
  have hMs : ∀ x, M x ∈ φ.source := fun x => hδU _ _ (hτδ x.2)
  have hMreg : ∀ x, M x ∉ BiSusp.poles L := fun x =>
    BiSusp.notMem_poles_iff.2 ⟨hτ0 x.2, hτπ x.2⟩
  set Z : ℝ × ℝ → BiSusp L' := fun x => φ (M x)
  have hZc : Continuous Z := φ.continuousOn.comp_continuous hMc hMs
  have hZreg : ∀ x, Z x ∉ BiSusp.poles L' := fun x h => hMreg x ((hφ.1 _ (hMs x)).1 h)
  -- 2. its lift to the covering of `𝔢(L′) ∖ {±C.pt̄′}`
  obtain ⟨S', T', hS'c, hT'c, hT', hZe⟩ := Δ'.exists_lift_sheet hZc hZreg
  set dev : ℝ × ℝ → HS 2 := fun x => arcPt C.pt (Δ.vlift x.1) (τ x.2)
  set dev' : ℝ × ℝ → HS 2 := fun x => arcPt C'.pt (Δ'.vlift (S' x)) (T' x)
  -- 3. local readings
  have hchart : ∀ x₁ : ℝ × ℝ, ∃ e ∈ Δ.suspAtlas, ∃ g : GammaP C.pt, M x₁ ∈ e.source ∧
      ∀ᶠ x in 𝓝 x₁, M x ∈ e.source ∧ e (M x) = (g : Causal.Flat.lorentz 2) • dev x := by
    intro x₁
    obtain ⟨e, he, hxe⟩ := Δ.suspStructure.exists_chart (hMreg x₁)
    obtain ⟨g, hg⟩ := eventually_chart_lift' (Δ := Δ) (ŝ := Prod.fst) (τ := τI ∘ Prod.snd) he
      continuous_fst (x₀ := x₁) (hτ0 x₁.2) (hτπ x₁.2) hxe
    exact ⟨e, he, g, hxe, (show ∀ᶠ x in 𝓝 x₁, M x ∈ e.source from
      hMc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe)).and hg⟩
  have hloc : ∀ x₁ : ℝ × ℝ, ∃ G : Causal.Flat.lorentz 2, ∀ᶠ x in 𝓝 x₁, dev' x = G • dev x := by
    intro x₁
    obtain ⟨e, he, g, hxe, hg⟩ := hchart x₁
    obtain ⟨e', he', hxe'⟩ := Δ'.suspStructure.exists_chart (hZreg x₁)
    obtain ⟨g₀, hg₀⟩ := hφ.2 (M x₁) (hMs x₁) (hMreg x₁) e he hxe e' he' hxe'
    obtain ⟨g', hg'⟩ := eventually_chart_lift' (Δ := Δ') (ŝ := S') (τ := T') he' hS'c
      (x₀ := x₁) (hT' x₁).1 (hT' x₁).2 (by rw [← hZe x₁]; exact hxe')
    refine ⟨((g' : Causal.Flat.lorentz 2))⁻¹ * g₀ * (g : Causal.Flat.lorentz 2), ?_⟩
    filter_upwards [hg, hg', hMc.continuousAt.eventually hg₀] with x h1 h2 h3
    rw [← hZe x] at h2
    have h3' : e' (Z x) = g₀ • e (M x) := h3
    rw [h2, h1.2] at h3'
    rw [mul_smul, mul_smul, ← h3', inv_smul_smul]
  -- 4. uniqueness of the reading (rigidity)
  have huniq : ∀ (x₁ : ℝ × ℝ) (G₁ G₂ : Causal.Flat.lorentz 2), (∀ᶠ x in 𝓝 x₁, dev' x = G₁ • dev x) →
      (∀ᶠ x in 𝓝 x₁, dev' x = G₂ • dev x) → G₁ = G₂ := by
    intro x₁ G₁ G₂ h₁ h₂
    obtain ⟨e, he, g, hxe, hg⟩ := hchart x₁
    obtain ⟨u, v, hu, hxu, hv, hxv, huv⟩ := mem_nhds_prod_iff'.1 (h₁.and (h₂.and hg))
    obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv x₁.2 hxv
    set J : Set ℝ := Ioo (τ (x₁.2 - ε / 2)) (τ (x₁.2 + ε / 2))
    have hJ : ∀ t ∈ J, ∃ r ∈ v, τ r = t := by
      intro t ht
      obtain ⟨r, hr, hrt⟩ := intermediate_value_Icc (by linarith : x₁.2 - ε / 2 ≤ x₁.2 + ε / 2)
        hτc.continuousOn ⟨ht.1.le, ht.2.le⟩
      refine ⟨r, hεv ?_, hrt⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2]
    set W : Set (BiSusp L) := BiSusp.mk' '' ((Δ.E '' u) ×ˢ {t : Icc (0 : ℝ) Real.pi | (t : ℝ) ∈ J})
    have hWo : IsOpen W := by
      refine BiSusp.isOpen_image_mk' ((Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap u
        hu).prod (isOpen_Ioo.preimage continuous_subtype_val)) ?_
      rintro ⟨σ, t⟩ ⟨-, ht⟩
      obtain ⟨r, -, hr⟩ := hJ _ ht
      exact ⟨trivial, hr ▸ hτ0 r, hr ▸ hτπ r⟩
    have hWM : ∀ y ∈ W, ∃ x ∈ u ×ˢ v, y = M x := by
      rintro _ ⟨⟨σ, t⟩, ⟨⟨a, ha, rfl⟩, ht⟩, rfl⟩
      obtain ⟨r, hr, hrt⟩ := hJ _ ht
      refine ⟨(a, r), ⟨ha, hr⟩, ?_⟩
      show BiSusp.mk (Δ.E a) t = BiSusp.mk (Δ.E a) (τI r)
      congr 1
      exact Subtype.ext hrt.symm
    have hWs : W ⊆ e.source := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hWM y hy
      exact (huv hx).2.2.1
    have hmid : τ (x₁.2 - ε / 2) < τ x₁.2 ∧ τ x₁.2 < τ (x₁.2 + ε / 2) :=
      ⟨strictMono_coneHt hδ (by linarith), strictMono_coneHt hδ (by linarith)⟩
    have hx₁W : M x₁ ∈ W := ⟨(Δ.E x₁.1, τI x₁.2), ⟨⟨x₁.1, hxu, rfl⟩, hmid⟩, rfl⟩
    set V : Set (HS 2) := (fun z => ((g : Causal.Flat.lorentz 2))⁻¹ • z) '' (e '' W)
    have hVo : IsOpen V := isOpenMap_smul _ _ (e.isOpen_image_of_subset_source hWo hWs)
    refine hs_eq_of_eqOn hVo ⟨_, _, ⟨M x₁, hx₁W, rfl⟩, rfl⟩ ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hWM y hy
    obtain ⟨hx1, hx2, -, hx3⟩ := huv hx
    show G₁ • ((g : Causal.Flat.lorentz 2))⁻¹ • e (M x) = G₂ • ((g : Causal.Flat.lorentz 2))⁻¹ • e (M x)
    rw [hx3, inv_smul_smul, ← hx1, ← hx2]
  -- 5. one reading on the connected sheet
  obtain ⟨G, hG0⟩ := hloc (0, 0)
  have hglob : ∀ x, dev' x = G • dev x := by
    set U : Set (ℝ × ℝ) := {x | ∀ᶠ y in 𝓝 x, dev' y = G • dev y}
    have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx
    have hUc : IsClosed U := by
      refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
      obtain ⟨Gx, hGx⟩ := hloc x
      filter_upwards [eventually_eventually_nhds.2 hGx] with y hy hyU
      apply hx
      have := huniq y _ _ hy hyU
      show ∀ᶠ y in 𝓝 x, dev' y = G • dev y
      rw [← this]; exact hGx
    have hU : U = univ := IsClopen.eq_univ ⟨hUc, hUo⟩ ⟨(0, 0), hG0⟩
    intro x
    have hx : x ∈ U := hU ▸ trivial
    exact hx.self_of_nhds
  -- 6. directions
  have hdir : ∀ x, dirOf C'.pt (dev' x : 𝕄) = Δ'.d (S' x) := fun x => by
    rw [dirOf_arcPt C'.pt (Δ'.tpMk_vlift_ne _) (hT' x).1 (hT' x).2, Δ'.dirOf_vlift]
  -- 7. the radial segment over `s = 0`: `G C.pt = C.pt′`
  set c : ℝ → ℝ × ℝ := fun r => (0, r)
  have hdev_lim : Tendsto (fun r => dev (c r)) atBot (𝓝 C.pt) := by
    have h1 : Tendsto (fun r => ((Δ.vlift 0, τ r) : 𝕄 × ℝ)) atBot (𝓝 (Δ.vlift 0, 0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_coneHt δ)
    have h := (continuousAt_arcPt C.pt (Δ.tpMk_vlift_ne 0) 0).tendsto.comp h1
    rw [arcPt_zero] at h
    exact h
  have hdev'_lim : Tendsto (fun r => dev' (c r)) atBot (𝓝 (G • C.pt)) := by
    have := ((continuous_const_smul G).tendsto C.pt).comp hdev_lim
    refine this.congr (fun r => ?_)
    simp only [Function.comp_apply]; exact (hglob (c r)).symm
  have hT'_lim : Tendsto (fun r => (T' (c r) : ℝ)) atBot (𝓝 0) := by
    have hMlim : Tendsto (fun r => M (c r)) atBot (𝓝 (BiSusp.north L)) := by
      have h1 : Tendsto τI atBot (𝓝 ⟨0, le_rfl, Real.pi_pos.le⟩) :=
        tendsto_subtype_rng.2 (tendsto_coneHt δ)
      have h2 : Continuous fun t : Icc (0 : ℝ) Real.pi => BiSusp.mk (Δ.E 0) t :=
        BiSusp.continuous_mk'.comp (continuous_const.prodMk continuous_id)
      have h3 := (h2.tendsto _).comp h1
      have h4 : BiSusp.mk (Δ.E 0) ⟨0, le_rfl, Real.pi_pos.le⟩ = BiSusp.north L :=
        BiSusp.eq_north_of_ht rfl
      rw [h4] at h3; exact h3
    have hZlim := (BiSusp.continuous_ht.tendsto _).comp ((φ.continuousAt hN).tendsto.comp hMlim)
    rw [h0] at hZlim
    refine hZlim.congr (fun r => ?_)
    simp only [Function.comp_apply]
    show BiSusp.ht (Z (c r)) = _
    rw [hZe, BiSusp.ht_mk]
  -- 7. the deck transformations: `S′(s + 1, r) = S′(s, r) + m₀`
  have hZ1 : ∀ x : ℝ × ℝ, Z (x.1 + 1, x.2) = Z x := fun x => by
    have : M (x.1 + 1, x.2) = M x := by
      show BiSusp.mk (Δ.E (x.1 + 1)) _ = BiSusp.mk (Δ.E x.1) _
      rw [Δ.periodic.add_one]
    show φ (M _) = φ (M _)
    rw [this]
  have hSE : ∀ x : ℝ × ℝ, Δ'.E (S' (x.1 + 1, x.2)) = Δ'.E (S' x) ∧
      T' (x.1 + 1, x.2) = T' x := fun x => by
    have h := hZ1 x
    rw [hZe, hZe] at h
    have := BiSusp.mk'_injOn_regSet ⟨trivial, hT' _⟩ ⟨trivial, hT' _⟩ h
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  obtain ⟨m₀, hm₀⟩ := Δ'.periodic.fiber (S' (0, 0)) (S' ((0 : ℝ) + 1, 0)) (hSE (0, 0)).1.symm
  have hS1 : ∀ x : ℝ × ℝ, S' (x.1 + 1, x.2) = S' x + m₀ := by
    have heq := Δ'.periodic.isCoveringMap.eq_of_comp_eq
      (g₁ := fun x : ℝ × ℝ => S' (x.1 + 1, x.2)) (g₂ := fun x => S' x + m₀)
      (hS'c.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
      (hS'c.add continuous_const)
      (funext fun x => by
        simp only [Function.comp_apply]
        rw [(hSE x).1, Δ'.periodic.add_int]) (0, 0) hm₀
    exact fun x => congrFun heq x
  have hdev1 : ∀ x : ℝ × ℝ, dev (x.1 + 1, x.2) = (Δ.hol : Causal.Flat.lorentz 2) • dev x :=
    fun x => by
      show arcPt C.pt (Δ.vlift (x.1 + 1)) (τ x.2) = _
      rw [Δ.vlift_add_one, smul_arcPt _ Δ.hol (Δ.tpMk_vlift_ne _)]
  have hdev'1 : ∀ x : ℝ × ℝ, dev' (x.1 + 1, x.2) =
      ((Δ'.hol ^ m₀ : GammaP C'.pt) : Causal.Flat.lorentz 2) • dev' x := fun x => by
    show arcPt C'.pt (Δ'.vlift (S' (x.1 + 1, x.2))) (T' (x.1 + 1, x.2)) = _
    rw [hS1, (hSE x).2, Δ'.vlift_add_int, smul_arcPt _ _ (Δ'.tpMk_vlift_ne _)]
  -- the holonomies are conjugate: `G ρ G⁻¹ = ρ′ ^ m₀`
  set X : Causal.Flat.lorentz 2 := ((Δ'.hol ^ m₀ : GammaP C'.pt) : Causal.Flat.lorentz 2)
  set Y : Causal.Flat.lorentz 2 := G * (Δ.hol : Causal.Flat.lorentz 2) * G⁻¹
  have hYX : Y = X := by
    have h1 : ∀ x : ℝ × ℝ, Y • dev' x = X • dev' x := fun x => by
      rw [← hdev'1, hglob, hglob, hdev1]
      simp only [Y, mul_smul, inv_smul_smul]
    have h2 : ∀ x : ℝ × ℝ, dev' x = (Y⁻¹ * X * G) • dev x := fun x => by
      rw [mul_smul, mul_smul, ← hglob, ← h1, inv_smul_smul]
    have := huniq (0, 0) G (Y⁻¹ * X * G) (Eventually.of_forall hglob) (Eventually.of_forall h2)
    have h3 : Y⁻¹ * X = 1 := by
      have := congrArg (· * G⁻¹) this
      simpa [mul_assoc] using this.symm
    exact (inv_mul_eq_one.1 h3)
  -- `q = G p` is fixed by `ρ′ ^ m₀ ≠ 1`
  have hX1 : Δ'.hol ^ m₀ ≠ 1 := by
    intro h1
    apply hhol
    have hX : X = 1 := by simp only [X, h1]; rfl
    rw [← hYX] at hX
    have : (Δ.hol : Causal.Flat.lorentz 2) = 1 := by
      have := congrArg (fun Z => G⁻¹ * Z * G) hX
      simpa [Y, mul_assoc] using this
    exact Subtype.ext this
  have hqfix : X • (G • C.pt) = G • C.pt := by
    rw [← hYX]
    simp only [Y, mul_smul, inv_smul_smul, gammaP_smul_pt]
  have hqQ : Causal.Flat.minkQ ((G • C.pt : HS 2) : 𝕄) = 0 := by
    rw [coe_hs_smul, Causal.Flat.minkQ_smul, Causal.Flat.lorentz.minkQ_apply G.2, hp, mul_zero]
  -- `G p = ±p′`, and `−p′` lies in the other light-like piece
  have hG : G • C.pt = C'.pt := by
    rcases eq_or_eq_neg_of_smul_eq_of_null hp' hX1 hqfix hqQ with h | h
    · exact h
    · exfalso
      have h1 := HS.region_smul G C.pt
      rw [h, HS.region_neg, hreg] at h1
      have hr : HS.region C'.pt = .bdPlus ∨ HS.region C'.pt = .bdMinus := by
        unfold HS.region
        rw [hp']
        simp only [lt_irrefl, if_false]
        split_ifs <;> simp
      rcases hr with e | e <;> rw [e] at h1 <;> exact absurd h1 (by decide)
  -- 8. the map of the coverings
  have hGq : tpMk C'.pt ((G : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt) = 0 := tpMk_apply_eq_zero_of_smul_eq hG
  set ψ : ℝ → ℝ := fun s => S' (s, 0)
  have hψc : Continuous ψ := hS'c.comp (continuous_id.prodMk continuous_const)
  have hψd : ∀ s, Δ'.d (ψ s) = linkMove G hG (Δ.d s) := fun s => by
    show Δ'.d (S' (s, 0)) = _
    rw [← hdir (s, 0), hglob (s, 0), ← Δ.dirOf_vlift s, linkMove_dirOf G hG (Δ.tpMk_vlift_ne s)]
    exact dirOf_smul_arcPt hGq (Δ.tpMk_vlift_ne s) (hτ0 0) (hτπ 0)
  have hψE : ∀ s, Δ'.E (ψ (s + 1)) = Δ'.E (ψ s) := fun s => by
    have hM1 : M (s + 1, 0) = M (s, 0) := by
      show BiSusp.mk (Δ.E (s + 1)) _ = BiSusp.mk (Δ.E s) _
      rw [Δ.periodic.add_one]
    have hZ1 : Z (s + 1, 0) = Z (s, 0) := by
      show φ (M _) = φ (M _)
      rw [hM1]
    rw [hZe, hZe] at hZ1
    exact congrArg Prod.fst (BiSusp.mk'_injOn_regSet ⟨trivial, hT' _⟩ ⟨trivial, hT' _⟩ hZ1)
  obtain ⟨m, hm⟩ := Δ'.periodic.fiber (ψ 0) (ψ (0 + 1)) (hψE 0).symm
  have heq := Δ'.periodic.isCoveringMap.eq_of_comp_eq (g₁ := fun s => ψ (s + 1))
    (g₂ := fun s => ψ s + m) (hψc.comp (continuous_add_const 1)) (hψc.add continuous_const)
    (funext fun s => by
      simp only [Function.comp_apply]
      rw [hψE, Δ'.periodic.add_int]) 0 hm
  -- 9. the radial segments go to radial segments, and `E s ↦ E′ (ψ s)` is injective
  have hdconst : ∀ s r, Δ'.d (S' (s, r)) = Δ'.d (S' (s, 0)) := fun s r => by
    rw [← hdir (s, r), ← hdir (s, 0), hglob (s, r), hglob (s, 0)]
    exact (dirOf_smul_arcPt hGq (Δ.tpMk_vlift_ne s) (hτ0 r) (hτπ r)).trans
      (dirOf_smul_arcPt hGq (Δ.tpMk_vlift_ne s) (hτ0 0) (hτπ 0)).symm
  have hrad := radial_const Δ' hS'c hdconst
  have hinj := radial_inj Δ Δ' hN h0 (τI := τI) (fun r => ⟨hτ0 r, hτπ r⟩) (tendsto_coneHt δ)
    (fun s r => hMs (s, r)) hT'c hT' hZe hrad
  exact ⟨G, hG, ψ, m, hψc, fun s => congrFun heq s, hψd, hinj⟩

/-- **The converse at two light-like apices of one piece** (l.850–853, DEC-228 (b)): if the
apices of `𝔢(L)` and `𝔢(L′)` have HS-isomorphic germs, `p`, `p′` light-like and in the same piece
(both in `∂ℍ²₊` or both in `∂ℍ²₋`), `L` and `L′` are isomorphic through a move. -/
theorem isIsoMoved_of_germIso_null (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L'))
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (hp' : Causal.Flat.minkQ (C'.pt : 𝕄) = 0)
    (hreg : HS.region C.pt = HS.region C'.pt) : C.IsIsoMoved C' := by
  haveI := C.nonempty
  haveI := C'.nonempty
  by_cases hhol : Δ.hol = 1
  · exact Δ.isIsoMoved_of_germIso_of_cases Δ' h
      (Or.inr (Or.inr (Δ.exists_lift_onto_of_hol_eq_one hhol)))
  obtain ⟨φ, hN, hφN, hφ⟩ := h
  have h0 : BiSusp.ht (φ (BiSusp.north L)) = 0 := by rw [hφN]; rfl
  exact Δ.isIsoMoved_of_reading Δ' (Δ.apex_reading_null_inj Δ' hN hφ h0 hp hp' hreg hhol)

/-- **The converse of l.850–853 off opposite light-like pairs** (DEC-228 (b)): if the apices of
`𝔢(L)` and `𝔢(L′)` have HS-isomorphic germs, `L` and `L′` are isomorphic through a move, unless
`p` and `p′` are light-like in opposite pieces (one in `∂ℍ²₊`, the other in `∂ℍ²₋`, i.e. `p′` in
the piece of `−p`). -/
theorem isIsoMoved_of_germIso_of_not_opposite (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L'))
    (hn : ¬ (Causal.Flat.minkQ (C.pt : 𝕄) = 0 ∧ Causal.Flat.minkQ (C'.pt : 𝕄) = 0 ∧
      HS.region C'.pt = HS.region (-C.pt))) :
    C.IsIsoMoved C' := by
  by_cases hnull : Causal.Flat.minkQ (C.pt : 𝕄) = 0 ∧ Causal.Flat.minkQ (C'.pt : 𝕄) = 0
  · rcases Δ.region_eq_or_swap_of_germIso Δ' h with hr | hr
    · exact Δ.isIsoMoved_of_germIso_null Δ' h hnull.1 hnull.2 hr.symm
    · exact absurd ⟨hnull.1, hnull.2, hr⟩ hn
  · exact Δ.isIsoMoved_of_germIso_of_not_null Δ' h hnull

/-- **A move keeps the piece**: links isomorphic through a move have apices in one piece. -/
theorem _root_.GX.GammaLinkCircle.IsIsoMoved.region_eq {L L' : Type*} [TopologicalSpace L]
    [TopologicalSpace L'] {C : GammaLinkCircle L} {C' : GammaLinkCircle L'}
    (h : C.IsIsoMoved C') : HS.region C'.pt = HS.region C.pt := by
  obtain ⟨B, hB, -⟩ := h
  rw [← hB, HS.region_smul]

/-- **Light-like apices in opposite pieces are never isomorphic through a move**: no
`B ∈ SO₀(1,2)` maps `∂ℍ²₊` to `∂ℍ²₋` (`HS.region_smul`). -/
theorem _root_.GX.GammaLinkCircle.not_isIsoMoved_of_opposite {L L' : Type*} [TopologicalSpace L]
    [TopologicalSpace L'] {C : GammaLinkCircle L} {C' : GammaLinkCircle L'}
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (hr : HS.region C'.pt = HS.region (-C.pt)) :
    ¬ C.IsIsoMoved C' := by
  intro h
  have e := h.region_eq
  rw [hr, HS.region_neg] at e
  have hn : HS.region C.pt = .bdPlus ∨ HS.region C.pt = .bdMinus := by
    unfold HS.region
    rw [hp]
    simp only [lt_irrefl, if_false]
    split_ifs <;> simp
  rcases hn with h1 | h1 <;> rw [h1] at e <;> exact absurd e (by decide)

/-- **At light-like apices in opposite pieces, the converse is « no germ isomorphism »**: there
`GermIso → IsIsoMoved` holds iff the apices are not germ-isomorphic (`not_isIsoMoved_of_opposite`).
-/
theorem isIsoMoved_of_germIso_iff_of_opposite (Δ : C.DevData) (Δ' : C'.DevData)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (hr : HS.region C'.pt = HS.region (-C.pt)) :
    (haveI := C.nonempty; haveI := C'.nonempty
      (Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L') →
        C.IsIsoMoved C') ↔
      ¬ Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L')) := by
  haveI := C.nonempty
  haveI := C'.nonempty
  exact ⟨fun h g => GammaLinkCircle.not_isIsoMoved_of_opposite hp hr (h g), fun h g => (h g).elim⟩

/-! ## 5. Instances -/

/-- **A circle with an oriented lifted pair of holonomy `δᵏ g`, `k ≠ 0`, `g` with a fixed point and
`toPSL g ≠ 1`, has non-trivial holonomy for every developing data**: with trivial holonomy the
lifted holonomy of a lift of `Δ.d` would be `δ²ⁿ` (its lift is onto, being fixed-point free),
while it is conjugate to `δᵏ g`, whose image in `PSL(2,ℝ)` is `toPSL g ≠ 1`. -/
theorem hol_ne_one_of_delta_mul (Δ : C.DevData) {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
    (hθ : IsOrientedTangent C.pt θ) {E : ℝ → L} {D : ℝ → ℝ} {k : ℤ} {g : GTilde}
    (h₀ : C.IsLiftedDev θ E D (GTilde.delta ^ k * g)) (hk : k ≠ 0) (hg : ∃ x, g x = x)
    (hg1 : GTilde.toPSL g ≠ 1) : Δ.hol ≠ 1 := by
  intro h1
  obtain ⟨D₁, f₁, hD₁c, hD₁, hf₁⟩ := Δ.exists_lift θ
  obtain ⟨n, hn⟩ := linkCover_lift_eq (p := C.pt) (θ := θ) (hD₁c.comp (continuous_add_const 1))
    hD₁c (fun s => by
      simp only [Function.comp_apply]
      rw [hD₁, hD₁, Δ.d_add_one, h1, one_smul])
  have hfx : ∀ x ∈ range D₁, f₁ x = x + 2 * n := by
    rintro _ ⟨s, rfl⟩
    rw [← hf₁]
    exact hn s
  letI := C.rp1ChartedSpace θ
  haveI := C.rp1_hasGroupoid θ
  have hfe : range D₁ = univ → f₁ = GTilde.delta ^ (2 * n) := fun hr => GTilde.ext' fun x => by
    rw [GTilde.delta_zpow_apply, hfx x (hr ▸ trivial)]; push_cast; ring
  -- a pair conjugate to `δᵏ g`: fixed-point free, and `toPSL ≠ 1`
  have key : ∀ {E₁ : ℝ → L} {D₂ : ℝ → ℝ} {F : GTilde}, C.IsLiftedDev θ E₁ D₂ F →
      range D₂ = univ ∧ GTilde.toPSL F ≠ 1 := by
    intro E₁ D₂ F hF
    obtain ⟨-, κ, -, -, hκ⟩ := h₀.relate hθ hθ hF
    have hκ' := GTilde.conj_delta_mul (f := GTilde.delta ^ k * g) (g := g) rfl κ
    rw [← hκ] at hκ'
    refine ⟨hF.isLiftedDevPair.isComp.eq_univ
      (GTilde.apply_ne_of_degree_ne_zero hk (GTilde.fixed_conj hg κ) hκ'), ?_⟩
    rw [GTilde.toPSL_eq_of_delta_mul hκ'.symm.symm |>.symm, map_mul, map_mul, map_inv]
    intro he
    apply hg1
    have := congrArg (fun z => (GTilde.toPSL κ)⁻¹ * z * GTilde.toPSL κ) he
    simpa [mul_assoc] using this
  rcases Δ.isLiftedDev_or hD₁c hD₁ hf₁ with h | h
  · obtain ⟨hr, hne⟩ := key h
    exact hne (by rw [hfe hr, map_zpow, GTilde.toPSL_delta, one_zpow])
  · obtain ⟨hr', hne⟩ := key h
    have hr : range D₁ = univ := by
      refine eq_univ_of_forall fun y => ?_
      obtain ⟨s, hs⟩ : y ∈ range (D₁ ∘ Neg.neg) := hr' ▸ trivial
      exact ⟨-s, hs⟩
    exact hne (by rw [hfe hr, ← zpow_neg, map_zpow, GTilde.toPSL_delta, one_zpow])

/-- **A time-like apex whose cone angle is not a multiple of `2π` has non-trivial holonomy**, for
every developing data (with trivial holonomy the lifted holonomy is `δ²ⁿ`, cone angle `± 2πn`). -/
theorem hol_ne_one_of_timelike (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0)
    (hc : ∀ n : ℤ, C.coneAngle ≠ 2 * Real.pi * n) : Δ.hol ≠ 1 := by
  intro h1
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨D, f, hDc, hD, hf⟩ := Δ.exists_lift θ
  obtain ⟨n, hn⟩ := linkCover_lift_eq (p := C.pt) (θ := θ) (hDc.comp (continuous_add_const 1))
    hDc (fun s => by
      simp only [Function.comp_apply]
      rw [hD, hD, Δ.d_add_one, h1, one_smul])
  have hfx : ∀ x ∈ range D, f x = x + 2 * n := by
    rintro _ ⟨s, rfl⟩
    rw [← hf]
    exact hn s
  letI := C.rp1ChartedSpace θ
  haveI := C.rp1_hasGroupoid θ
  have hfe : range D = univ → f = GTilde.delta ^ (2 * n) := fun hr => GTilde.ext' fun x => by
    rw [GTilde.delta_zpow_apply, hfx x (hr ▸ trivial)]; push_cast; ring
  rcases Δ.isLiftedDev_or hDc hD hf with h | h
  · have hr := h.isLiftedDevPair.isComp.eq_univ (h.apply_ne_of_timelike hp)
    have e := C.coneAngle_eq hθ h
    rw [hfe hr, GTilde.angle_delta_zpow] at e
    exact hc n (by rw [e]; push_cast; ring)
  · have hr' := h.isLiftedDevPair.isComp.eq_univ (h.apply_ne_of_timelike hp)
    have hr : range D = univ := by
      refine eq_univ_of_forall fun y => ?_
      obtain ⟨s, hs⟩ : y ∈ range (D ∘ Neg.neg) := hr' ▸ trivial
      exact ⟨-s, hs⟩
    have e := C.coneAngle_eq hθ h
    rw [hfe hr, ← zpow_neg, GTilde.angle_delta_zpow] at e
    exact hc (-n) (by rw [e]; push_cast; ring)

/-- **A time-like apex has degree `0`** (`exists_lift_onto_of_degree` does not apply to it). -/
theorem _root_.GX.GammaLinkCircle.linkType_degree_lt_one_of_timelike {L : Type*}
    [TopologicalSpace L] {C : GammaLinkCircle L} (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) :
    C.linkType.degree < 1 := by
  by_contra hk
  push Not at hk
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
  obtain ⟨-, -, -, h1, h2⟩ := h.exists_of_one_le_degree hθ hk
  have hr : HS.region C.pt = .hypPlus ∨ HS.region C.pt = .hypMinus := by
    unfold HS.region
    rw [if_neg (not_lt.2 hp.le), if_pos hp]
    split_ifs <;> simp
  rcases hr with hr | hr
  · exact h1 hr
  · exact h2 hr

end GammaLinkCircle.DevData

/-- **Instance (1) of `T-bbs-link-determines-timelike`: a round trip through the time-like
case.** At every time-like `p` there is a circle `L` at `p` (the circle `ℝ/⟨δ³⟩` of
`GX.HSCheminsing.exists_mass_neg`, holonomy the half-turn of `Γ_p`, an elliptic element of
`SO₀(1,2)`; cone angle `3π`, not regular) such that for every move `B` and all developing data of
`L` and of its image `L_B` under `B`: the apices have HS-isomorphic germs
(`germIso_north_of_isIsoMoved`); none of the previously proved cases applies (`p`, `B p` not de
Sitter; degree `< 1` on both sides; non-trivial holonomies on both sides); and the new time-like
case `isIsoMoved_of_germIso_timelike` returns `L ≅ L_B` through a move. The returned
`IsIsoMoved` is the input `isIsoVia_moveBy`: the instance is a round trip, it certifies that the
hypotheses of the time-like converse are met on a genuine pair outside the earlier cases, not a
new isomorphism. -/
theorem exists_timelike_round_trip {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) < 0)
    (B : Causal.Flat.lorentz 2) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.coneAngle = 3 * Real.pi ∧ ¬ C.IsRegular ∧
      (haveI := C.nonempty
        ∀ (Δ : C.DevData) (Δ' : (C.moveBy B).DevData),
          Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L) ∧
          C.pt ∉ HS.piece 2 .deSitter ∧ (C.moveBy B).pt ∉ HS.piece 2 .deSitter ∧
          ¬ 1 ≤ C.linkType.degree ∧ ¬ 1 ≤ (C.moveBy B).linkType.degree ∧
          Δ.hol ≠ 1 ∧ Δ'.hol ≠ 1 ∧ C.IsIsoMoved (C.moveBy B)) := by
  obtain ⟨L, _, C, hCp, hca, -, hreg, -⟩ := HSCheminsing.exists_mass_neg hp
  haveI := C.nonempty
  have hq : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hCp ▸ hp
  have hq' : Causal.Flat.minkQ ((C.moveBy B).pt : 𝕄) < 0 := by
    have := sign_minkQ_of_smul_eq B (p := C.pt) rfl
    rw [sign_eq_neg_one_iff.2 hq] at this
    exact sign_eq_neg_one_iff.1 this.symm
  have hc : ∀ n : ℤ, C.coneAngle ≠ 2 * Real.pi * n := fun n hn => by
    rw [hca] at hn
    have h3 : (3 : ℝ) = 2 * n := by nlinarith [Real.pi_pos]
    have h3' : (3 : ℤ) = 2 * n := by exact_mod_cast h3
    omega
  have hmv : C.IsIsoMoved (C.moveBy B) := ⟨B, rfl, Homeomorph.refl L, C.isIsoVia_moveBy B⟩
  have hB' : B⁻¹ • (C.moveBy B).pt = C.pt := inv_smul_smul B C.pt
  refine ⟨L, inferInstance, C, hCp, hca, hreg, fun Δ Δ' => ?_⟩
  have hg := Δ.germIso_north_of_isIsoMoved Δ' hmv
  have hhol' : Δ'.hol ≠ 1 := by
    intro h1
    apply GammaLinkCircle.DevData.hol_ne_one_of_timelike (Δ'.move ((C.isIsoVia_moveBy B).symm hB'))
      hq hc
    apply Subtype.ext
    show B⁻¹ * ((Δ'.hol : GammaP (C.moveBy B).pt) : Causal.Flat.lorentz 2) * B⁻¹⁻¹ = 1
    rw [h1]
    simp
  exact ⟨hg, fun h => hq.not_gt (h : 0 < Causal.Flat.minkQ (C.pt : 𝕄)),
    fun h => hq'.not_gt (h : 0 < Causal.Flat.minkQ ((C.moveBy B).pt : 𝕄)),
    (GammaLinkCircle.linkType_degree_lt_one_of_timelike hq).not_ge,
    (GammaLinkCircle.linkType_degree_lt_one_of_timelike hq').not_ge, Δ.hol_ne_one_of_timelike hq hc, hhol',
    Δ.isIsoMoved_of_germIso_timelike Δ' hg (Or.inl hq)⟩

/-- **Instance (3): a round trip through the same-piece light-like case.** At every light-like
`p` there is a light-like circle `L` of degree `2` at `p` (`GX.exists_lightlike_degree_two_mul`,
lifted holonomy `δ² g`, `g` parabolic with a fixed point) such that for every move `B` and all
developing data of `L` and of its image `L_B`: the apices have HS-isomorphic germs, `p` and `B p`
are light-like in one piece, the holonomy of `L` is not trivial (so `isIsoMoved_of_germIso_null`
runs through `apex_reading_null_inj`, not through its trivial-holonomy shortcut), and it returns
`L ≅ L_B` through a move. Like instance (1) this is a round trip: the returned `IsIsoMoved` is the
input `isIsoVia_moveBy`; it certifies that the hypotheses are met on a genuine pair, not a new
isomorphism. (Degree `2` is onto `ℝP̃¹`, so `isIsoMoved_of_germIso_of_cases` also applies; no
degree-`0` instance is given, SCOPE (d).) -/
theorem exists_lightlike_round_trip {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0)
    (B : Causal.Flat.lorentz 2) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.linkType.degree = 2 ∧
      (haveI := C.nonempty
        ∀ (Δ : C.DevData) (Δ' : (C.moveBy B).DevData),
          Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L) ∧
          Causal.Flat.minkQ (C.pt : 𝕄) = 0 ∧ Causal.Flat.minkQ ((C.moveBy B).pt : 𝕄) = 0 ∧
          HS.region C.pt = HS.region (C.moveBy B).pt ∧ Δ.hol ≠ 1 ∧
          C.IsIsoMoved (C.moveBy B)) := by
  obtain ⟨⟨L, _, C, θ, E, D, g, hCp, hθ, h₀, hg, hpar, -⟩, -⟩ :=
    exists_lightlike_degree_two_mul hp (k := 1) le_rfl
  haveI := C.nonempty
  have hq : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := hCp ▸ hp
  have hq' : Causal.Flat.minkQ ((C.moveBy B).pt : 𝕄) = 0 := by
    have := sign_minkQ_of_smul_eq B (p := C.pt) rfl
    rw [hq, sign_zero] at this
    exact sign_eq_zero_iff.1 this.symm
  have hreg : HS.region C.pt = HS.region (C.moveBy B).pt := (HS.region_smul B C.pt).symm
  have hdeg : C.linkType.degree = 2 := by
    have := h₀.linkType_degree hθ (k := 2) (by norm_num) hg (by norm_num) (by
      have hr : HS.region C.pt = .bdPlus ∨ HS.region C.pt = .bdMinus := by
        unfold HS.region
        rw [hq]
        simp only [lt_irrefl, if_false]
        split_ifs <;> simp
      rcases hr with hr | hr <;> rw [hr] <;> decide)
    exact this
  have hmv : C.IsIsoMoved (C.moveBy B) := ⟨B, rfl, Homeomorph.refl L, C.isIsoVia_moveBy B⟩
  refine ⟨L, inferInstance, C, hCp, hdeg, fun Δ Δ' => ?_⟩
  have hg' := Δ.germIso_north_of_isIsoMoved Δ' hmv
  exact ⟨hg', hq, hq', hreg, Δ.hol_ne_one_of_delta_mul hθ h₀ (by norm_num) hg hpar.2,
    Δ.isIsoMoved_of_germIso_null Δ' hg' hq hq' hreg⟩

/-- **Instance (2) of `T-bbs-link-determines-timelike`: a Misner apex and an elliptic apex are
not germ-isomorphic.** For every `p ∈ dS²` and every time-like `p′`: the Misner circle `L` at `p`
(`GX.exists_isMisnerOf`) and the elliptic circle `L′` of cone angle `3π` at `p′`
(`GX.HSCheminsing.exists_mass_neg`) have, for all developing data, apices with non-isomorphic
germs (the kind is a germ invariant, `sign_minkQ_eq_of_germIso`). -/
theorem exists_misner_timelike_not_germIso {p p' : HS 2} (hp : p ∈ HS.piece 2 .deSitter)
    (hp' : Causal.Flat.minkQ (p' : 𝕄) < 0) :
    ∃ (L L' : Type) (_ : TopologicalSpace L) (_ : TopologicalSpace L') (C : GammaLinkCircle L)
      (C' : GammaLinkCircle L') (b : Bool), C.pt = p ∧ C.IsMisnerOf b ∧ C'.pt = p' ∧
      C'.coneAngle = 3 * Real.pi ∧ ¬ C'.IsRegular ∧
      (haveI := C.nonempty; haveI := C'.nonempty
        ∀ (Δ : C.DevData) (Δ' : C'.DevData),
          ¬ Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L')) := by
  obtain ⟨L, _, C, b, hCp, hC, -⟩ := exists_isMisnerOf hp
  obtain ⟨L', _, C', hC'p, hca, -, hreg, -⟩ := HSCheminsing.exists_mass_neg hp'
  haveI := C.nonempty
  haveI := C'.nonempty
  refine ⟨L, L', inferInstance, inferInstance, C, C', b, hCp, hC, hC'p, hca, hreg,
    fun Δ Δ' h => ?_⟩
  have hq : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hC.1
  have hq' : Causal.Flat.minkQ (C'.pt : 𝕄) < 0 := hC'p ▸ hp'
  have hs := Δ.sign_minkQ_eq_of_germIso Δ' h
  rw [sign_pos hq, sign_neg hq'] at hs
  exact absurd hs (by decide)

end GX
