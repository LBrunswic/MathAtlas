import GX.BBS.LinkDeterminesTimelike

/-!
# BBS l.850–853, step (1) of the converse at light-like apices of opposite pieces: `G p = p′` for every germ isomorphism of light-like apices with non-trivial holonomy

Target `T-bbs-link-determines-converse` (`roadmap/roadmap.toml`; kind research, paper `bbs`, no
`\label`; DEC-228 (b)). Route: `papers/bbs/NOTES-3+1.md`, N13 § 2. `papers/bbs/legacy/labeled/colI_v1.tex`,
l.850–853.

> We invite the reader to convince himself that the $\R\PP^1$-structure and the additional data
> of $i^\pm(L)$ determine the $(\Gamma_p, \ell(p))$-structure on the link, hence the HS-singular
> point up to HS-isomorphism. (l.850–853)

## Main declarations

* `GX.tpMk_apply_eq_zero_of_smul_eq_neg`: `B p = −p′` gives `B p ∈ ℝ p′` (beside the strict
  `tpMk_apply_eq_zero_of_smul_eq`).
* `GX.GammaLinkCircle.DevData.apex_reading_null_any`: the apex reading, with its descent, at two
  light-like apices with `ρ ≠ 1`, **with no hypothesis on the pieces**. The proof of the strict
  `apex_reading_null_inj` up to `G p = ±p′` (`GX.eq_or_eq_neg_of_smul_eq_of_null`), then: in both
  cases `G p ∈ ℝ p′`, so the developed directions of a lifted radial segment are constant and the
  segment stays in one fibre (`radial_const`); hence `dev′ (0, r) = arcPt p′ w (T′ (0, r)) → p′`
  for one fixed `w` as `r → −∞` (`T′ (0, r) → 0`, the apex goes to the apex), while
  `dev′ (0, r) = G dev (0, r) → G p`: so `G p = p′`, and `G p = −p′` never happens.
* `…smul_pt_eq_of_germIso_null`: the general statement, `G p = p′` for one `G ∈ SO₀(1,2)`.
* `…isIsoMoved_of_germIso_null_any`: the converse of l.850–853 at every pair of light-like apices.
* `…not_germIso_of_opposite`: **no germ isomorphism between light-like apices in opposite pieces**
  (`p ∈ ∂ℍ²₊`, `p′ ∈ ∂ℍ²₋` or conversely), every holonomy, every degree. This closes the tagged
  `sorry` of `GX.BBS.LinkDeterminesOpen` (`false_of_germIso_opposite`).
* `…region_eq_of_germIso`: **the piece of an apex is a germ invariant** (all five pieces; in
  particular future and past cuspidal apices are never HS-isomorphic), strengthening the strict
  `region_eq_or_swap_of_germIso`.
* Instance `GX.exists_lightlike_antipode_not_germIso`: the degree-`2` light-like circle of
  `exists_lightlike_round_trip` (non-trivial holonomy for every developing data) and its antipode,
  in the opposite piece, have developing data, and no two of them give isomorphic apex germs.

All proved, 0 `sorry`.

## Hypothesis checklist

| BBS | here |
|---|---|
| « the HS-singular point up to HS-isomorphism » (l.852) | ✓ `GermIso` of the apices (OQ-126) |
| germs ⇒ links, two light-like apices, any pieces | ✓ in full (`isIsoMoved_of_germIso_null_any`) |
| germs ⇒ links, light-like apices of opposite pieces | ✓ vacuously: no germ isomorphism (`not_germIso_of_opposite`) |

## SCOPE (disclosed)

* **(a)** `apex_reading_null_any` repeats steps 1–7 of the strict `apex_reading_null_inj` (whose
  statement carries the piece hypothesis `hreg`, used there only to discard `−p′`); the strict
  statement is not changed. A later refactor may factor the two proofs.
* **(b)** The instance is at degree `2`, where opposite pieces were already excluded by the strict
  library (a developing map onto `ℝP̃¹` gives a reading `G p = p′`); the newly covered pairs are of
  degree `0` with non-trivial holonomy (cuspidal, extreme BTZ-like), and light-like circles of
  degree `0` are not shown to occur (DEC-229 (b)). The statement `not_germIso_of_opposite` covers
  every degree, so the instance does exhibit its hypotheses on a genuine pair.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- `tpMk p′ (B p) = 0` when `B • p = −p′`: `B p` is on the line of `p′` (the antipodal companion of
`tpMk_apply_eq_zero_of_smul_eq`). -/
theorem tpMk_apply_eq_zero_of_smul_eq_neg {p p' : HS 2} {B : Causal.Flat.lorentz 2}
    (h : B • p = -p') : tpMk p' ((B : 𝕄 ≃ₗ[ℝ] 𝕄) p) = 0 := by
  have h1 : tpMk p' ((B • p : HS 2) : 𝕄) = 0 := by
    rw [h, coe_neg_sphere]
    exact (tpMk_eq_zero_iff p').2 ⟨-1, (neg_one_smul ℝ _).symm⟩
  rw [tpMk_coe_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_left (inv_ne_zero (norm_ne_zero_iff.2
    ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero _))))

namespace GammaLinkCircle.DevData

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **The apex reading at two light-like apices with non-trivial holonomy, in any pieces, with its
descent** (N13 § 2): an HS-isomorphism `φ` of a neighbourhood of the apex `p̄` of `𝔢(L)` with
`φ(p̄) = p̄′`, `p`, `p′` light-like, `ρ ≠ 1`, reads as one `G ∈ SO₀(1,2)` with `G p = p′` (never
`−p′`: the lifted radial segments stay in one fibre, so the developed radial segment over `s = 0`
tends to `p′`), a lift `ψ` of the map of the links, and an injective descent. -/
theorem apex_reading_null_any [Nonempty L] (Δ : C.DevData) (Δ' : C'.DevData)
    {φ : OpenPartialHomeomorph (BiSusp L) (BiSusp L')} (hN : BiSusp.north L ∈ φ.source)
    (hφ : Δ.suspStructure.IsIso Δ'.suspStructure φ) (h0 : BiSusp.ht (φ (BiSusp.north L)) = 0)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (hp' : Causal.Flat.minkQ (C'.pt : 𝕄) = 0)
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
  -- 7. the limits along the radial segment over `s = 0`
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
  -- the deck transformations: `S′(s + 1, r) = S′(s, r) + m₀`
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
  -- `G p = ±p′` (`eq_or_eq_neg_of_smul_eq_of_null`); no hypothesis on the pieces
  have hpm := eq_or_eq_neg_of_smul_eq_of_null hp' hX1 hqfix hqQ
  -- 8. in both cases `G p ∈ ℝ p′`, so the lifted radial segments stay in one fibre
  have hGq : tpMk C'.pt ((G : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt) = 0 := by
    rcases hpm with h | h
    · exact tpMk_apply_eq_zero_of_smul_eq h
    · exact tpMk_apply_eq_zero_of_smul_eq_neg h
  have hdconst : ∀ s r, Δ'.d (S' (s, r)) = Δ'.d (S' (s, 0)) := fun s r => by
    rw [← hdir (s, r), ← hdir (s, 0), hglob (s, r), hglob (s, 0)]
    exact (dirOf_smul_arcPt hGq (Δ.tpMk_vlift_ne s) (hτ0 r) (hτπ r)).trans
      (dirOf_smul_arcPt hGq (Δ.tpMk_vlift_ne s) (hτ0 0) (hτπ 0)).symm
  have hrad := radial_const Δ' hS'c hdconst
  -- 9. hence `dev′ (0, r) → p′`, and `G p = p′`
  have hG : G • C.pt = C'.pt := by
    have hlim : Tendsto (fun r => dev' (c r)) atBot (𝓝 C'.pt) := by
      have h1 : Tendsto (fun r => ((Δ'.vlift (S' (0, 0)), (T' (c r) : ℝ)) : 𝕄 × ℝ)) atBot
          (𝓝 (Δ'.vlift (S' (0, 0)), 0)) := tendsto_const_nhds.prodMk_nhds hT'_lim
      have h2 := (continuousAt_arcPt C'.pt (Δ'.tpMk_vlift_ne (S' (0, 0))) 0).tendsto.comp h1
      rw [arcPt_zero] at h2
      refine h2.congr fun r => ?_
      simp only [Function.comp_apply]
      show _ = arcPt C'.pt (Δ'.vlift (S' (0, r))) (T' (0, r))
      rw [hrad 0 r]
    exact tendsto_nhds_unique hdev'_lim hlim
  -- 10. the map of the coverings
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
  -- 11. `E s ↦ E′ (ψ s)` is injective
  have hinj := radial_inj Δ Δ' hN h0 (τI := τI) (fun r => ⟨hτ0 r, hτπ r⟩) (tendsto_coneHt δ)
    (fun s r => hMs (s, r)) hT'c hT' hZe hrad
  exact ⟨G, hG, ψ, m, hψc, fun s => congrFun heq s, hψd, hinj⟩


/-- **`G p = p′` for every germ isomorphism of light-like apices with non-trivial holonomy**
(N13 § 2, in either piece): if the apices of `𝔢(L)` and `𝔢(L′)` have HS-isomorphic germs, `p`,
`p′` light-like and `ρ ≠ 1`, some `G ∈ SO₀(1,2)` sends `p` to `p′` (the reading of
`apex_reading_null_any`). -/
theorem smul_pt_eq_of_germIso_null (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L'))
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (hp' : Causal.Flat.minkQ (C'.pt : 𝕄) = 0)
    (hhol : Δ.hol ≠ 1) : ∃ G : Causal.Flat.lorentz 2, G • C.pt = C'.pt := by
  haveI := C.nonempty
  obtain ⟨φ, hN, hφN, hφ⟩ := h
  have h0 : BiSusp.ht (φ (BiSusp.north L)) = 0 := by rw [hφN]; rfl
  obtain ⟨G, hG, -⟩ := Δ.apex_reading_null_any Δ' hN hφ h0 hp hp' hhol
  exact ⟨G, hG⟩

/-- **The converse at every pair of light-like apices** (l.850–853, DEC-228 (b)): if the apices
of `𝔢(L)` and `𝔢(L′)` have HS-isomorphic germs and `p`, `p′` are light-like, in any pieces, `L` and
`L′` are isomorphic through a move. -/
theorem isIsoMoved_of_germIso_null_any (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L'))
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (hp' : Causal.Flat.minkQ (C'.pt : 𝕄) = 0) :
    C.IsIsoMoved C' := by
  haveI := C.nonempty
  haveI := C'.nonempty
  by_cases hhol : Δ.hol = 1
  · exact Δ.isIsoMoved_of_germIso_of_cases Δ' h
      (Or.inr (Or.inr (Δ.exists_lift_onto_of_hol_eq_one hhol)))
  obtain ⟨φ, hN, hφN, hφ⟩ := h
  have h0 : BiSusp.ht (φ (BiSusp.north L)) = 0 := by rw [hφN]; rfl
  exact Δ.isIsoMoved_of_reading Δ' (Δ.apex_reading_null_any Δ' hN hφ h0 hp hp' hhol)

/-- **No germ isomorphism between light-like apices in opposite pieces** (N13 § 2): if `p` is
light-like and `p′` lies in the piece of `−p` (`p ∈ ∂ℍ²₊`, `p′ ∈ ∂ℍ²₋` or conversely), the apices
of `𝔢(L)` and `𝔢(L′)` are not HS-isomorphic, for every holonomy and every degree. -/
theorem not_germIso_of_opposite (Δ : C.DevData) (Δ' : C'.DevData)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (hr : HS.region C'.pt = HS.region (-C.pt)) :
    ¬ (haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L')) := by
  intro h
  exact GammaLinkCircle.not_isIsoMoved_of_opposite hp hr
    (Δ.isIsoMoved_of_germIso_null_any Δ' h hp ((Δ.null_iff_of_germIso Δ' h).1 hp))

/-- **The piece of an apex is a germ invariant** (all five pieces of `HS²`): HS-isomorphic apex
germs have `p′` in the piece of `p`. In particular a future cuspidal apex (`p ∈ ∂ℍ²₊`) and a past
cuspidal one (`p′ ∈ ∂ℍ²₋`) are never HS-isomorphic. -/
theorem region_eq_of_germIso (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L')) :
    HS.region C'.pt = HS.region C.pt := by
  by_cases hn : Causal.Flat.minkQ (C.pt : 𝕄) = 0 ∧ Causal.Flat.minkQ (C'.pt : 𝕄) = 0
  · exact (Δ.isIsoMoved_of_germIso_null_any Δ' h hn.1 hn.2).region_eq
  · exact (Δ.isIsoMoved_of_germIso_of_not_null Δ' h hn).region_eq

end GammaLinkCircle.DevData

/-- **Instance: a light-like circle and its antipode, in opposite pieces, have no isomorphic apex
germs.** At every light-like `p` the degree-`2` circle `L` of `exists_lightlike_round_trip` (at
`p`, non-trivial holonomy for every developing data) and its antipode `L⁻` (at `−p`, in the other
light-like piece) both carry developing data, and no developing data of `L` and of `L⁻` give
HS-isomorphic apex germs (`not_germIso_of_opposite`). -/
theorem exists_lightlike_antipode_not_germIso {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.linkType.degree = 2 ∧ C.antipode.pt = -p ∧
      HS.region C.antipode.pt = HS.region (-C.pt) ∧ HS.region C.antipode.pt ≠ HS.region C.pt ∧
      Nonempty C.DevData ∧ Nonempty C.antipode.DevData ∧
      (haveI := C.nonempty
        ∀ (Δ : C.DevData) (Δ' : C.antipode.DevData), Δ.hol ≠ 1 ∧
          ¬ Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L)) := by
  obtain ⟨L, _, C, hCp, hdeg, hC⟩ := exists_lightlike_round_trip hp 1
  haveI := C.nonempty
  have hq : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := hCp ▸ hp
  have hr : HS.region C.antipode.pt = HS.region (-C.pt) := by rw [GammaLinkCircle.antipode_pt]
  have hne : HS.region C.antipode.pt ≠ HS.region C.pt := by
    rw [hr, HS.region_neg]
    have hn : HS.region C.pt = .bdPlus ∨ HS.region C.pt = .bdMinus := by
      unfold HS.region
      rw [hq]
      simp only [lt_irrefl, if_false]
      split_ifs <;> simp
    rcases hn with e | e <;> rw [e] <;> decide
  obtain ⟨Δ₁⟩ := C.nonempty_devData
  obtain ⟨Δ₁'⟩ := (C.moveBy 1).nonempty_devData
  refine ⟨L, inferInstance, C, hCp, hdeg, by rw [GammaLinkCircle.antipode_pt, hCp], hr, hne,
    ⟨Δ₁⟩, C.antipode.nonempty_devData, fun Δ Δ' => ⟨(hC Δ Δ₁').2.2.2.2.1,
      Δ.not_germIso_of_opposite Δ' hq hr⟩⟩

end GX
