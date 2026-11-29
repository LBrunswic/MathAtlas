import GX.BBS.LinkDetermines

/-!
# BBS l.850–853, the descent step of the converse (DEC-228 (b)): an apex reading of an HS-isomorphism of apex germs descends to a moved isomorphism of the links, so that isomorphic germs give isomorphic links at de Sitter apices and wherever a developing map is onto ℝP̃¹

Target `T-bbs-link-determines-descent` (`roadmap/roadmap.toml`; kind research, paper `bbs`; no
`\label`, so no ledger row is certified here). `papers/bbs/legacy/labeled/colI_v1.tex`,
l.850–853. 0 `sorry`. Imports the strict `GX.BBS.LinkDetermines` only. Step (2) of the converse
of `GXScaffold.BBS.LinkDeterminesOpen` (its SCOPE (a)), which now rests on step (1) alone.

> We invite the reader to convince himself that the $\R\PP^1$-structure and the additional data
> of $i^\pm(L)$ determine the $(\Gamma_p, \ell(p))$-structure on the link, hence the HS-singular
> point up to HS-isomorphism. (l.850–853)

## Main declarations (all proved, 0 `sorry`)

* **The descent** `GX.GammaLinkCircle.DevData.descent_of_reading`: a reading `(G, ψ, m)`
  (`G • p = p′`, `ψ (s + 1) = ψ s + m`, `d′ ∘ ψ = [G] ∘ d`) whose map `E s ↦ E′ (ψ s)` is
  injective has `m = ±1` (`…unit_of_reading`: `ψ` is injective, `…injective_of_reading`, as
  `d′ ∘ ψ` is a local homeomorphism, `…isLocalHomeomorph_d`; `|m| ≥ 2` gives by the IVT a `t ∈ ]0, 1[`
  with `E′ (ψ t) = E′ (ψ 0)`) and descends to a homeomorphism `f : L ≃ₜ L′`, `f (E s) = E′ (ψ s)`,
  an isomorphism through `G` (`…exists_isIsoVia_of_reading`, chart by chart:
  `A′⁻¹ (G A G⁻¹)`). Hence `…isIsoMoved_of_reading`.
* **The readings, with the injectivity**: `…apex_reading_deSitter_inj` and `…apex_reading_inj`
  (the proofs of `apex_reading_deSitter` and `apex_reading`, followed by step 9): `φ` sends the
  radial segment over `E s` into the one over `E′ (ψ s)` (`GX.GammaLinkCircle.DevData.radial_const`),
  and two such segments meet at one height, so `φ` injective makes `E s ↦ E′ (ψ s)` injective
  (`…radial_inj`).
* **The converse where a reading exists**: `…isIsoMoved_of_germIso_deSitter` (`p, p′ ∈ dS²`,
  `ρ ≠ 1`), `…isIsoMoved_of_germIso_onto` (a lift of `d′` onto `ℝP̃¹`),
  `…isIsoMoved_of_germIso_degree` (`L′` of degree `≥ 1`, `…exists_lift_onto_of_degree`),
  `…isIsoMoved_of_germIso_of_deSitter` (`p, p′ ∈ dS²`, every holonomy: `ρ = 1` makes `d` onto,
  `…exists_lift_onto_of_hol_eq_one`), `…isIsoMoved_of_germIso_of_cases` (both de Sitter, or
  either developing map onto, through `φ` or `φ⁻¹`); `GX.GammaLinkCircle.IsIsoVia.symm`,
  `GX.GammaLinkCircle.IsIsoMoved.symm`.
* **The iff statements**: `…germIso_north_iff_of_deSitter`, `…germIso_north_iff_of_degree`, and
  for singular HS-structures `GX.SingularHSStructure.germIso_iff_isIsoMoved_of_deSitter`,
  `…germIso_iff_isIsoMoved_of_degree`.
* **The instances** `GX.exists_misner_descent`: at every `p ∈ dS²` and for every move `B`, the
  Misner circle `L` of `GX.exists_isMisnerOf` and its image `L_B` under `B`
  (`GX.GammaLinkCircle.moveBy`, `…isIsoVia_moveBy`) meet the hypotheses of the de Sitter converse,
  which turns the germ isomorphism of `germIso_north_of_isIsoMoved` back into `IsIsoMoved`; `L`
  and `L⁻` meet them too. Instance (1) is circular: its conclusion is its own input
  (`isIsoVia_moveBy`), so it shows only that the hypotheses of the de Sitter converse can be met
  on a genuine pair. With `L⁻`, the converse with `IsMisnerOf.not_isIsoMoved` re-derives
  `IsMisnerOf.not_germIso` (`GX.GammaLinkCircle.IsMisnerOf.not_germIso_of_descent`).

## Hypothesis checklist

| BBS | here |
|---|---|
| « the HS-singular point up to HS-isomorphism » (l.852) | ✓ `GermIso` of the apices (OQ-126), for points through `IsApexLink` |
| « determine the `(Γ_p, ℓ(p))`-structure » (l.851) | ✓ moved isomorphisms `IsIsoVia` through `SO₀(1,2)` (DEC-228 (a)) |
| germs ⇒ links, the descent (step (2)) | ✓ in full, from one reading of `φ` (the reading of `φ⁻¹` is not needed: `m = ±1` comes from the injectivity of `φ`) |
| germs ⇒ links, the reading (step (1)) | ⚠ both apices de Sitter (every holonomy), or one developing map onto `ℝP̃¹`; the rest is `LinkDeterminesOpen`'s `sorry` |

## SCOPE (disclosed)

* **(a)** The converse is not proved when no apex reading is (step (1)): neither developing map
  onto `ℝP̃¹` and the apices not both de Sitter. That branch holds the light-like apices of degree
  `0` (cuspidal, extreme BTZ-like), the time-like apices (their developing maps are not shown onto
  here: `LinkType.degree` is `0` for them, so `exists_lift_onto_of_degree` does not apply), and de
  Sitter apices of degree `0` with non-trivial holonomy paired with a non-de-Sitter apex.
  `LinkDeterminesOpen` keeps that `sorry`.
* **(b)** The dispatch's form « from the readings of `φ` and `φ⁻¹` » is replaced by « from the
  reading of `φ`, with the injectivity of `φ` on the radial segments »: two readings stated as
  bare existentials do not remember `φ`, and the injectivity is what gives `m = ±1`.
* **(c)** `apex_reading_deSitter_inj` and `apex_reading_inj` repeat the proofs of the strict
  `apex_reading_deSitter` and `apex_reading` (whose statements do not expose the lifted sheet),
  adding step 9; a later refactor may factor the shared steps 1–6.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

section Symm

variable {L L' : Type*} [TopologicalSpace L] [TopologicalSpace L']

/-- **Moved isomorphisms invert**: `φ⁻¹` is an isomorphism through `B⁻¹`. -/
theorem GammaLinkCircle.IsIsoVia.symm {C : GammaLinkCircle L} {C' : GammaLinkCircle L'}
    {B : Causal.Flat.lorentz 2} {hB : B • C.pt = C'.pt} {φ : L ≃ₜ L'}
    (h : C.IsIsoVia C' B hB φ) (hB' : B⁻¹ • C'.pt = C.pt) : C'.IsIsoVia C B⁻¹ hB' φ.symm := by
  intro x'
  obtain ⟨A, hA⟩ := h (φ.symm x')
  refine ⟨gammaMove B⁻¹ hB' A⁻¹, ?_⟩
  have ht : Tendsto φ.symm (𝓝 x') (𝓝 (φ.symm x')) := φ.symm.continuous.tendsto x'
  filter_upwards [ht.eventually hA] with y' hy'
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at hy'
  rw [hy', ← linkMove_smul, inv_smul_smul, linkMove_inv_linkMove]

/-- **Isomorphism through a move is symmetric.** -/
theorem GammaLinkCircle.IsIsoMoved.symm {C : GammaLinkCircle L} {C' : GammaLinkCircle L'}
    (h : C.IsIsoMoved C') : C'.IsIsoMoved C := by
  obtain ⟨B, hB, φ, hφ⟩ := h
  have hB' : B⁻¹ • C'.pt = C.pt := by rw [← hB, inv_smul_smul]
  exact ⟨B⁻¹, hB', φ.symm, hφ.symm hB'⟩

end Symm

namespace GammaLinkCircle.DevData

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-! ## 1. The descent of a reading -/

/-- **The developing map of developing data is a local homeomorphism.** -/
theorem isLocalHomeomorph_d (Δ : C.DevData) : IsLocalHomeomorph Δ.d := by
  letI := C.atlas
  have hEl := Δ.periodic.isCoveringMap.isLocalHomeomorph
  letI := pullbackChartedSpace (X := Link C.pt) hEl
  exact ((C.isDevAlong_iff_isGXMorphism hEl).1 Δ.dev).isLocalHomeomorph

/-- **The map of the coverings of a reading is injective**: `d′ ∘ ψ = [G] ∘ d` is a local
homeomorphism, so `ψ` is an open continuous map `ℝ → ℝ`. -/
theorem injective_of_reading (Δ : C.DevData) (Δ' : C'.DevData) {G : Causal.Flat.lorentz 2}
    {hG : G • C.pt = C'.pt} {ψ : ℝ → ℝ} (hψc : Continuous ψ)
    (hψd : ∀ s, Δ'.d (ψ s) = linkMove G hG (Δ.d s)) : Function.Injective ψ := by
  have h1 : IsLocalHomeomorph (Δ'.d ∘ ψ) := by
    have : Δ'.d ∘ ψ = linkMove G hG ∘ Δ.d := funext hψd
    rw [this]
    exact (linkMove G hG).isLocalHomeomorph.comp Δ.isLocalHomeomorph_d
  have hψl : IsLocalHomeomorph ψ := IsLocalHomeomorph.of_comp h1 Δ'.isLocalHomeomorph_d hψc
  exact injective_of_isOpenMap_real hψc hψl.isOpenMap

/-- **`m = ±1`** for a reading whose map `E s ↦ E′ (ψ s)` is injective. -/
theorem unit_of_reading (Δ : C.DevData) (Δ' : C'.DevData) {G : Causal.Flat.lorentz 2}
    {hG : G • C.pt = C'.pt} {ψ : ℝ → ℝ} {m : ℤ} (hψc : Continuous ψ)
    (hψm : ∀ s, ψ (s + 1) = ψ s + m) (hψd : ∀ s, Δ'.d (ψ s) = linkMove G hG (Δ.d s))
    (hinj : ∀ s₁ s₂, Δ'.E (ψ s₁) = Δ'.E (ψ s₂) → Δ.E s₁ = Δ.E s₂) : m = 1 ∨ m = -1 := by
  have hinjψ := Δ.injective_of_reading Δ' hψc hψd
  have hm0 : m ≠ 0 := fun h0 => by
    have := hψm 0
    rw [h0, Int.cast_zero, add_zero, zero_add] at this
    exact one_ne_zero (hinjψ this)
  by_contra hne
  push Not at hne
  have h01 : ψ 1 = ψ 0 + m := by simpa using hψm 0
  obtain ⟨t, ht, η, hη, hψt⟩ : ∃ t ∈ Icc (0 : ℝ) 1, ∃ η : ℤ, (η = 1 ∨ η = -1) ∧
      ψ t = ψ 0 + η := by
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · have h2 : (m : ℝ) ≤ -2 := by exact_mod_cast (show m ≤ -2 by omega)
      obtain ⟨t, ht, hψt⟩ := intermediate_value_Icc' zero_le_one hψc.continuousOn
        (show ψ 0 + ((-1 : ℤ) : ℝ) ∈ Icc (ψ 1) (ψ 0) from ⟨by push_cast; linarith, by
          push_cast; linarith⟩)
      exact ⟨t, ht, -1, Or.inr rfl, hψt⟩
    · have h2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      obtain ⟨t, ht, hψt⟩ := intermediate_value_Icc zero_le_one hψc.continuousOn
        (show ψ 0 + ((1 : ℤ) : ℝ) ∈ Icc (ψ 0) (ψ 1) from ⟨by push_cast; linarith, by
          push_cast; linarith⟩)
      exact ⟨t, ht, 1, Or.inl rfl, hψt⟩
  have hEt : Δ.E 0 = Δ.E t := hinj 0 t (by rw [hψt, Δ'.periodic.add_int])
  obtain ⟨k, hk⟩ := Δ.periodic.fiber 0 t hEt
  rw [zero_add] at hk
  have hk0 : (0 : ℝ) ≤ k := hk ▸ ht.1
  have hk1 : (k : ℝ) ≤ 1 := hk ▸ ht.2
  have hk0' : (0 : ℤ) ≤ k := by exact_mod_cast hk0
  have hk1' : k ≤ (1 : ℤ) := by exact_mod_cast hk1
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · rw [hk, Int.cast_zero] at hψt
    have : (η : ℝ) = 0 := by linarith
    rcases hη with rfl | rfl <;> norm_num at this
  · rw [hk, Int.cast_one, h01] at hψt
    have : (m : ℝ) = η := by linarith
    have : m = η := by exact_mod_cast this
    omega

/-- **The descent**: a reading with `m = ±1` descends to a homeomorphism `f : L ≃ₜ L′`,
`f (E s) = E′ (ψ s)`, which is an isomorphism through `G` (`IsIsoVia`). -/
theorem exists_isIsoVia_of_reading (Δ : C.DevData) (Δ' : C'.DevData) {G : Causal.Flat.lorentz 2}
    {hG : G • C.pt = C'.pt} {ψ : ℝ → ℝ} {m : ℤ} (hψc : Continuous ψ)
    (hψm : ∀ s, ψ (s + 1) = ψ s + m) (hψd : ∀ s, Δ'.d (ψ s) = linkMove G hG (Δ.d s))
    (hm : m = 1 ∨ m = -1) :
    ∃ f : L ≃ₜ L', (∀ s, f (Δ.E s) = Δ'.E (ψ s)) ∧ C.IsIsoVia C' G hG f := by
  haveI : CompactSpace L := by obtain ⟨e⟩ := C.isCircle; exact e.symm.compactSpace
  haveI : T2Space L' := by obtain ⟨e⟩ := C'.isCircle; exact e.isEmbedding.t2Space
  have hinjψ := Δ.injective_of_reading Δ' hψc hψd
  have hψn := add_int_of_add_one hψm
  have hmm : (m : ℝ) * m = 1 := by rcases hm with rfl | rfl <;> norm_num
  obtain ⟨g, hgc, hg⟩ := Δ.periodic.exists_descend (f := fun s => Δ'.E (ψ s))
    (Δ'.periodic.isCoveringMap.continuous.comp hψc) (fun s => by
      show Δ'.E (ψ (s + 1)) = Δ'.E (ψ s); rw [hψm, Δ'.periodic.add_int])
  have hginj : Function.Injective g := by
    intro x y hxy
    obtain ⟨s₁, rfl⟩ := Δ.periodic.surjective x
    obtain ⟨s₂, rfl⟩ := Δ.periodic.surjective y
    rw [hg, hg] at hxy
    obtain ⟨n, hn⟩ := Δ'.periodic.fiber _ _ hxy
    have h1 : ψ (s₁ + ((m * n : ℤ) : ℝ)) = ψ s₂ := by
      rw [hψn, hn]; push_cast; rw [← mul_assoc, hmm, one_mul]
    rw [← hinjψ h1, Δ.periodic.add_int]
  have hψs : Function.Surjective ψ := by
    intro y
    have e0 : ∀ n : ℤ, ψ (n : ℝ) = ψ 0 + m * n := fun n => by
      have := hψn n 0
      rwa [zero_add] at this
    rcases hm with rfl | rfl
    · set n := ⌊y - ψ 0⌋
      have h1 := Int.floor_le (y - ψ 0)
      have h2 := Int.lt_floor_add_one (y - ψ 0)
      have e1 := e0 n
      have e2 := e0 (n + 1)
      push_cast at e1 e2
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (n : ℝ) ≤ n + 1 by linarith)
        hψc.continuousOn (show y ∈ Icc (ψ n) (ψ (n + 1)) from
          ⟨by rw [e1]; linarith, by rw [e2]; linarith⟩)
      exact ⟨t, ht⟩
    · set n := ⌊y - ψ 0⌋
      have h1 := Int.floor_le (y - ψ 0)
      have h2 := Int.lt_floor_add_one (y - ψ 0)
      have e1 := e0 (-n)
      have e2 := e0 (-n - 1)
      push_cast at e1 e2
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (show (-n - 1 : ℝ) ≤ -n by linarith)
        hψc.continuousOn (show y ∈ Icc (ψ (-n)) (ψ (-n - 1)) from
          ⟨by rw [e1]; linarith, by rw [e2]; linarith⟩)
      exact ⟨t, ht⟩
  have hgs : Function.Surjective g := by
    intro y
    obtain ⟨t, rfl⟩ := Δ'.periodic.surjective y
    obtain ⟨s, rfl⟩ := hψs t
    exact ⟨Δ.E s, hg s⟩
  set f : L ≃ₜ L' := hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hginj, hgs⟩)
  have hf : ∀ s, f (Δ.E s) = Δ'.E (ψ s) := hg
  refine ⟨f, hf, fun x => ?_⟩
  obtain ⟨s, rfl⟩ := Δ.periodic.surjective x
  obtain ⟨A, hA⟩ := Δ.dev s
  obtain ⟨A', hA'⟩ := Δ'.dev (ψ s)
  refine ⟨A'⁻¹ * gammaMove G hG A, ?_⟩
  apply Δ.periodic.eventually_of_eventually (P := fun y =>
    @chartAt (Link C'.pt) _ L' _ C'.atlas (f (Δ.E s)) (f y) =
      (A'⁻¹ * gammaMove G hG A) • linkMove G hG (@chartAt (Link C.pt) _ L _ C.atlas (Δ.E s) y))
  filter_upwards [hA, hψc.continuousAt.eventually hA'] with s' h1 h2
  show @chartAt (Link C'.pt) _ L' _ C'.atlas (f (Δ.E s)) (f (Δ.E s')) =
      (A'⁻¹ * gammaMove G hG A) • linkMove G hG (@chartAt (Link C.pt) _ L _ C.atlas (Δ.E s) (Δ.E s'))
  rw [hf, hf, mul_smul, ← linkMove_smul, ← h1, ← hψd, h2, inv_smul_smul]

/-! ## 2. Radial segments, and the injectivity of the descended map -/

/-- **A lifted family whose developed directions are constant along `r` is constant along `r`**
(`d′` is a local homeomorphism, `ℝ` is connected). -/
theorem radial_const (Δ' : C'.DevData) {S' : ℝ × ℝ → ℝ} (hS'c : Continuous S')
    (hd : ∀ s r, Δ'.d (S' (s, r)) = Δ'.d (S' (s, 0))) (s r : ℝ) : S' (s, r) = S' (s, 0) := by
  set f : ℝ → ℝ := fun r => S' (s, r)
  have hfc : Continuous f := hS'c.comp (continuous_const.prodMk continuous_id)
  have hlc : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun r₀ => ?_
    obtain ⟨e, hxe, hde⟩ := Δ'.isLocalHomeomorph_d (f r₀)
    filter_upwards [hfc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe)] with r hr
    apply e.injOn hr hxe
    rw [← hde]
    show Δ'.d (S' (s, r)) = Δ'.d (S' (s, r₀))
    rw [hd, hd s r₀]
  exact hlc.apply_eq_of_preconnectedSpace r 0

/-- **The descended map is injective**: if the radial segments over `E s` go to the radial
segments over `E′ (S′ (s, 0))` (`hZe`, `hrad`), an equality `E′ (S′ (s₁, 0)) = E′ (S′ (s₂, 0))`
gives two points of the two segments at one height with one image, hence, `φ` being injective,
`E s₁ = E s₂`. -/
theorem radial_inj [Nonempty L] (Δ : C.DevData) (Δ' : C'.DevData)
    {φ : OpenPartialHomeomorph (BiSusp L) (BiSusp L')} (hN : BiSusp.north L ∈ φ.source)
    (h0 : BiSusp.ht (φ (BiSusp.north L)) = 0) {τI : ℝ → Icc (0 : ℝ) Real.pi}
    (hτ : ∀ r, 0 < (τI r : ℝ) ∧ (τI r : ℝ) < Real.pi)
    (hτlim : Tendsto (fun r => (τI r : ℝ)) atBot (𝓝 0))
    (hMs : ∀ s r, BiSusp.mk (Δ.E s) (τI r) ∈ φ.source) {S' : ℝ × ℝ → ℝ}
    {T' : ℝ × ℝ → Icc (0 : ℝ) Real.pi} (hT'c : Continuous T')
    (hT' : ∀ x, 0 < (T' x : ℝ) ∧ (T' x : ℝ) < Real.pi)
    (hZe : ∀ x : ℝ × ℝ, φ (BiSusp.mk (Δ.E x.1) (τI x.2)) = BiSusp.mk (Δ'.E (S' x)) (T' x))
    (hrad : ∀ s r, S' (s, r) = S' (s, 0)) (s₁ s₂ : ℝ)
    (h : Δ'.E (S' (s₁, 0)) = Δ'.E (S' (s₂, 0))) : Δ.E s₁ = Δ.E s₂ := by
  have hZe' : ∀ s r, φ (BiSusp.mk (Δ.E s) (τI r)) = BiSusp.mk (Δ'.E (S' (s, r))) (T' (s, r)) :=
    fun s r => hZe (s, r)
  have hcont : ∀ s, Continuous fun r => (T' (s, r) : ℝ) := fun s =>
    continuous_subtype_val.comp (hT'c.comp (continuous_const.prodMk continuous_id))
  have hlim : ∀ s, Tendsto (fun r => (T' (s, r) : ℝ)) atBot (𝓝 0) := by
    intro s
    have hMlim : Tendsto (fun r => BiSusp.mk (Δ.E s) (τI r)) atBot (𝓝 (BiSusp.north L)) := by
      have h1 : Tendsto τI atBot (𝓝 ⟨0, le_rfl, Real.pi_pos.le⟩) := tendsto_subtype_rng.2 hτlim
      have h2 : Continuous fun t : Icc (0 : ℝ) Real.pi => BiSusp.mk (Δ.E s) t :=
        BiSusp.continuous_mk'.comp (continuous_const.prodMk continuous_id)
      have h3 := (h2.tendsto _).comp h1
      have h4 : BiSusp.mk (Δ.E s) ⟨0, le_rfl, Real.pi_pos.le⟩ = BiSusp.north L :=
        BiSusp.eq_north_of_ht rfl
      rw [h4] at h3; exact h3
    have hZlim := (BiSusp.continuous_ht.tendsto _).comp ((φ.continuousAt hN).tendsto.comp hMlim)
    rw [h0] at hZlim
    refine hZlim.congr (fun r => ?_)
    simp only [Function.comp_apply]
    rw [hZe' s r, BiSusp.ht_mk]
  have key : ∀ u v, Δ'.E (S' (u, 0)) = Δ'.E (S' (v, 0)) → (T' (u, 0) : ℝ) ≤ T' (v, 0) →
      Δ.E u = Δ.E v := by
    intro u v huv hle
    obtain ⟨r₀, hr₀⟩ := eventually_atBot.1 ((hlim v).eventually (gt_mem_nhds (hT' (u, 0)).1))
    have hr : (T' (v, min r₀ 0) : ℝ) < T' (u, 0) := hr₀ _ (min_le_left _ _)
    obtain ⟨r₂, -, hT⟩ := intermediate_value_Icc (min_le_right r₀ 0) (hcont v).continuousOn
      ⟨hr.le, hle⟩
    have hTeq : T' (v, r₂) = T' (u, 0) := Subtype.ext hT
    have hφ : φ (BiSusp.mk (Δ.E u) (τI 0)) = φ (BiSusp.mk (Δ.E v) (τI r₂)) := by
      rw [hZe' u 0, hZe' v r₂, hrad v r₂, ← huv, hTeq]
    have h1 := φ.injOn (hMs u 0) (hMs v r₂) hφ
    have h2 := BiSusp.mk'_injOn_regSet ⟨trivial, hτ 0⟩ ⟨trivial, hτ r₂⟩ h1
    exact congrArg Prod.fst h2
  rcases le_total (T' (s₁, 0) : ℝ) (T' (s₂, 0)) with hle | hle
  · exact key s₁ s₂ h hle
  · exact (key s₂ s₁ h.symm hle).symm

/-! ## 3. The two apex readings, with the injectivity of the descended map -/

/-- **The apex reading at de Sitter apices, with its descent** (`apex_reading_deSitter`, whose
proof is followed, completed by step 9): the reading `(G, ψ, m)` of `φ`, and moreover the map
`E s ↦ E′ (ψ s)` is injective, `φ` sending the radial segment over `E s` into the one over
`E′ (ψ s)`. -/
theorem apex_reading_deSitter_inj [Nonempty L] (Δ : C.DevData) (Δ' : C'.DevData)
    {φ : OpenPartialHomeomorph (BiSusp L) (BiSusp L')} (hN : BiSusp.north L ∈ φ.source)
    (hφ : Δ.suspStructure.IsIso Δ'.suspStructure φ) (h0 : BiSusp.ht (φ (BiSusp.north L)) = 0)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hp' : C'.pt ∈ HS.piece 2 .deSitter)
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
  have hqQ : 0 < Causal.Flat.minkQ ((G • C.pt : HS 2) : 𝕄) := by
    rw [coe_hs_smul, Causal.Flat.minkQ_smul, Causal.Flat.lorentz.minkQ_apply G.2]
    have hQp : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
    have := inv_pos.2 (norm_apply_pos G C.pt)
    positivity
  -- `B(G p, p′) ≥ 0`: the radial segment of `𝔢(L′)` stays on the side `B(·, p′) > 0`
  have hqB : 0 ≤ Causal.Flat.minkB ((G • C.pt : HS 2) : 𝕄) (C'.pt : 𝕄) := by
    obtain ⟨K, hK⟩ := exists_bound_of_periodic
      (b := fun s => Causal.Flat.minkB (Δ'.vlift s) (C'.pt : 𝕄))
      ((continuous_minkB_left _).comp Δ'.continuous_vlift) (fun s => by
        show Causal.Flat.minkB (Δ'.vlift (s + 1)) _ = Causal.Flat.minkB (Δ'.vlift s) _
        rw [Δ'.vlift_add_one]
        conv_lhs => rw [← gammaP_coe_apply_pt Δ'.hol]
        exact Causal.Flat.lorentz.minkB_apply (Δ'.hol : Causal.Flat.lorentz 2).2 _ _)
    have hQp' : 0 < Causal.Flat.minkQ (C'.pt : 𝕄) := hp'
    have hlim0 : Tendsto (fun t : ℝ => Real.cos t * Causal.Flat.minkQ (C'.pt : 𝕄) -
        Real.sin t * K) (𝓝 0) (𝓝 (Causal.Flat.minkQ (C'.pt : 𝕄))) := by
      have : Continuous (fun t : ℝ => Real.cos t * Causal.Flat.minkQ (C'.pt : 𝕄) -
          Real.sin t * K) := by fun_prop
      have h := this.tendsto 0
      simpa using h
    have hev0 := (hlim0.comp hT'_lim).eventually (lt_mem_nhds hQp')
    have hpos : ∀ᶠ r in atBot, 0 < Causal.Flat.minkB ((dev' (c r) : HS 2) : 𝕄) (C'.pt : 𝕄) := by
      filter_upwards [Filter.Eventually.filter_mono le_rfl hev0] with r hr
      simp only [Function.comp_apply] at hr
      have hT0 := hT' (c r)
      show 0 < Causal.Flat.minkB ((arcPt C'.pt (Δ'.vlift (S' (c r))) (T' (c r)) : HS 2) : 𝕄) _
      rw [arcPt, coe_rayNormalize _ (arcVec_ne_zero _ (Δ'.tpMk_vlift_ne _) _),
        Causal.Flat.minkB_smul_left, arcVec, Causal.Flat.minkB_add_left,
        Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_left,
        ← Causal.Flat.minkQ_eq_minkB]
      have hs : 0 < Real.sin (T' (c r)) := Real.sin_pos_of_pos_of_lt_pi hT0.1 hT0.2
      have hb := (abs_le.1 (hK (S' (c r)))).1
      have hn : 0 < ‖arcVec C'.pt (Δ'.vlift (S' (c r))) (T' (c r))‖⁻¹ :=
        inv_pos.2 (norm_pos_iff.2 (arcVec_ne_zero _ (Δ'.tpMk_vlift_ne _) _))
      have : 0 < Real.cos (T' (c r)) * Causal.Flat.minkQ (C'.pt : 𝕄) +
          Real.sin (T' (c r)) * Causal.Flat.minkB (Δ'.vlift (S' (c r))) (C'.pt : 𝕄) := by
        nlinarith
      positivity
    have hcl : Tendsto (fun r => Causal.Flat.minkB ((dev' (c r) : HS 2) : 𝕄) (C'.pt : 𝕄)) atBot
        (𝓝 (Causal.Flat.minkB ((G • C.pt : HS 2) : 𝕄) (C'.pt : 𝕄))) :=
      ((continuous_minkB_left _).comp continuous_subtype_val).continuousAt.tendsto.comp
        hdev'_lim
    exact ge_of_tendsto hcl (hpos.mono fun r hr => hr.le)
  have hG : G • C.pt = C'.pt :=
    eq_of_smul_eq_of_deSitter hp' hX1 hqfix hqQ hqB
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
/-- **The apex reading for a developing map of `L′` onto `ℝP̃¹`, with its descent**
(`apex_reading`, whose proof is followed, completed by step 9). -/
theorem apex_reading_inj [Nonempty L] (Δ : C.DevData) (Δ' : C'.DevData)
    {φ : OpenPartialHomeomorph (BiSusp L) (BiSusp L')} (hN : BiSusp.north L ∈ φ.source)
    (hφ : Δ.suspStructure.IsIso Δ'.suspStructure φ) (h0 : BiSusp.ht (φ (BiSusp.north L)) = 0)
    {θ' : TpHS C'.pt ≃ₗ[ℝ] ℂ} {D₀ : ℝ → ℝ} (hD₀c : Continuous D₀)
    (hD₀ : ∀ s, linkCover C'.pt θ' (D₀ s) = Δ'.d s)
    (hD₀m : StrictMono D₀ ∨ StrictAnti D₀) (hD₀u : range D₀ = univ) :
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
  obtain ⟨v, hv⟩ : ∃ v : Link C'.pt, Tendsto (fun r => Δ'.d (S' (c r))) atBot (𝓝 v) := by
    by_cases hq : tpMk C'.pt ((G : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt) = 0
    · refine ⟨dirOf C'.pt ((G : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift 0)), tendsto_const_nhds.congr fun r => ?_⟩
      rw [← hdir (c r), hglob (c r)]
      exact (dirOf_smul_arcPt hq (Δ.tpMk_vlift_ne 0) (hτ0 r) (hτπ r)).symm
    · have hq' : tpMk C'.pt ((G • C.pt : HS 2) : 𝕄) ≠ 0 := by
        rw [tpMk_coe_smul]
        exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 ((LinearEquiv.map_ne_zero_iff _).2
          (raySphere_ne_zero _)))) hq
      have hcont : ContinuousAt (fun y : HS 2 => dirOf C'.pt (y : 𝕄)) (G • C.pt) := by
        have hopen : IsOpen {w : 𝕄 | tpMk C'.pt w ≠ 0} :=
          isOpen_ne_fun (continuous_tpMk C'.pt) continuous_const
        exact ((continuousOn_dirOf C'.pt).continuousAt (hopen.mem_nhds hq')).comp
          continuous_subtype_val.continuousAt
      refine ⟨_, (hcont.tendsto.comp hdev'_lim).congr fun r => ?_⟩
      simp only [Function.comp_apply]; exact hdir _
  have hvv : v ≠ -v := (neg_ne_self_link C'.pt v).symm
  have hev : ∀ᶠ r in atBot, linkCover C'.pt θ' (D₀ (S' (c r))) ≠ -v := by
    filter_upwards [hv.eventually (isOpen_ne.mem_nhds hvv)] with r hr
    rw [hD₀]; exact hr
  obtain ⟨r₁, hr₁⟩ := Filter.eventually_atBot.1 hev
  obtain ⟨a, b, hab⟩ := bounded_of_linkCover_ne (θ := θ')
    (hD₀c.comp (hS'c.comp (continuous_const.prodMk continuous_id))) hr₁
  obtain ⟨sa, hsa⟩ : ∃ sa, D₀ sa = a := by
    have : a ∈ range D₀ := by rw [hD₀u]; trivial
    exact this
  obtain ⟨sb, hsb⟩ : ∃ sb, D₀ sb = b := by
    have : b ∈ range D₀ := by rw [hD₀u]; trivial
    exact this
  have hSb : ∀ r ≤ r₁, S' (c r) ∈ Icc (min sa sb) (max sa sb) := by
    intro r hr
    obtain ⟨h1, h2⟩ := hab r hr
    rw [← hsa] at h1
    rw [← hsb] at h2
    rcases hD₀m with hm | hm
    · exact ⟨(min_le_left _ _).trans ((StrictMono.le_iff_le hm).1 h1),
        ((StrictMono.le_iff_le hm).1 h2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans ((StrictAnti.le_iff_ge hm).1 h2),
        ((StrictAnti.le_iff_ge hm).1 h1).trans (le_max_left _ _)⟩
  have hlim' : Tendsto (fun r => dev' (c r)) atBot (𝓝 C'.pt) :=
    tendsto_arcPt_of_bounded Δ'.continuous_vlift Δ'.tpMk_vlift_ne
      (Filter.eventually_atBot.2 ⟨r₁, hSb⟩) hT'_lim
  have hG : G • C.pt = C'.pt := tendsto_nhds_unique hdev'_lim hlim'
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

/-! ## 4. The converse where a reading exists -/

/-- **The descent, assembled** (DEC-228 (b), step (2) of the converse of l.850–853): a reading
`(G, ψ, m)` of an apex germ isomorphism whose map `E s ↦ E′ (ψ s)` is injective has `m = ±1`,
and `ψ` descends to a homeomorphism `f : L ≃ₜ L′`, `f (E s) = E′ (ψ s)`, an isomorphism through
`G` (`IsIsoVia`). -/
theorem descent_of_reading (Δ : C.DevData) (Δ' : C'.DevData) {G : Causal.Flat.lorentz 2}
    {hG : G • C.pt = C'.pt} {ψ : ℝ → ℝ} {m : ℤ} (hψc : Continuous ψ)
    (hψm : ∀ s, ψ (s + 1) = ψ s + m) (hψd : ∀ s, Δ'.d (ψ s) = linkMove G hG (Δ.d s))
    (hinj : ∀ s₁ s₂, Δ'.E (ψ s₁) = Δ'.E (ψ s₂) → Δ.E s₁ = Δ.E s₂) :
    (m = 1 ∨ m = -1) ∧
      ∃ f : L ≃ₜ L', (∀ s, f (Δ.E s) = Δ'.E (ψ s)) ∧ C.IsIsoVia C' G hG f := by
  have hm := Δ.unit_of_reading Δ' hψc hψm hψd hinj
  exact ⟨hm, Δ.exists_isIsoVia_of_reading Δ' hψc hψm hψd hm⟩

/-- A reading with injective descent gives links isomorphic through a move. -/
theorem isIsoMoved_of_reading (Δ : C.DevData) (Δ' : C'.DevData)
    (h : ∃ (G : Causal.Flat.lorentz 2) (hG : G • C.pt = C'.pt) (ψ : ℝ → ℝ) (m : ℤ),
      Continuous ψ ∧ (∀ s, ψ (s + 1) = ψ s + m) ∧ (∀ s, Δ'.d (ψ s) = linkMove G hG (Δ.d s)) ∧
      ∀ s₁ s₂, Δ'.E (ψ s₁) = Δ'.E (ψ s₂) → Δ.E s₁ = Δ.E s₂) :
    C.IsIsoMoved C' := by
  obtain ⟨G, hG, ψ, m, hψc, hψm, hψd, hinj⟩ := h
  obtain ⟨-, f, -, hf⟩ := Δ.descent_of_reading Δ' hψc hψm hψd hinj
  exact ⟨G, hG, f, hf⟩

/-- **The converse at de Sitter apices** (l.850–853, DEC-228 (b)): if the apices `p̄` of `𝔢(L)`
and `p̄′` of `𝔢(L′)` have HS-isomorphic germs, `p, p′ ∈ dS²` and the holonomy of `L` is not
trivial, then `L` and `L′` are isomorphic through a move. -/
theorem isIsoMoved_of_germIso_deSitter (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L'))
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hp' : C'.pt ∈ HS.piece 2 .deSitter)
    (hhol : Δ.hol ≠ 1) : C.IsIsoMoved C' := by
  haveI := C.nonempty
  haveI := C'.nonempty
  obtain ⟨φ, hN, hφN, hφ⟩ := h
  have h0 : BiSusp.ht (φ (BiSusp.north L)) = 0 := by rw [hφN]; rfl
  exact Δ.isIsoMoved_of_reading Δ' (Δ.apex_reading_deSitter_inj Δ' hN hφ h0 hp hp' hhol)

/-- **The converse when the developing map of `L′` is onto `ℝP̃¹`** (l.850–853, DEC-228 (b)):
the developing map of `Δ′` lifts through `linkCover` to a strictly monotone `D₀` onto `ℝ` (every
type of degree `≥ 1`, `isIsoMoved_of_germIso_degree`, and every trivial holonomy; a time-like
apex is covered only once its developing map is shown onto, which is not formalized). -/
theorem isIsoMoved_of_germIso_onto (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L'))
    {θ' : TpHS C'.pt ≃ₗ[ℝ] ℂ} {D₀ : ℝ → ℝ} (hD₀c : Continuous D₀)
    (hD₀ : ∀ s, linkCover C'.pt θ' (D₀ s) = Δ'.d s)
    (hD₀m : StrictMono D₀ ∨ StrictAnti D₀) (hD₀u : range D₀ = univ) : C.IsIsoMoved C' := by
  haveI := C.nonempty
  haveI := C'.nonempty
  obtain ⟨φ, hN, hφN, hφ⟩ := h
  have h0 : BiSusp.ht (φ (BiSusp.north L)) = 0 := by rw [hφN]; rfl
  exact Δ.isIsoMoved_of_reading Δ' (Δ.apex_reading_inj Δ' hN hφ h0 hD₀c hD₀ hD₀m hD₀u)

/-- **A circle of degree `≥ 1` has its developing maps onto `ℝP̃¹`**: every developing data
lifts through `linkCover` to a strictly monotone map onto `ℝ`. -/
theorem exists_lift_onto_of_degree (Δ : C.DevData) (hk : 1 ≤ C.linkType.degree) :
    ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (D₀ : ℝ → ℝ), Continuous D₀ ∧
      (∀ s, linkCover C.pt θ (D₀ s) = Δ.d s) ∧ (StrictMono D₀ ∨ StrictAnti D₀) ∧
      range D₀ = univ := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨D₀, f₀, hD₀c, hD₀, hf₀⟩ := Δ.exists_lift θ
  refine ⟨θ, D₀, hD₀c, hD₀, ?_⟩
  rcases Δ.isLiftedDev_or hD₀c hD₀ hf₀ with h | h
  · obtain ⟨g, hg, hfg, -, -⟩ := h.exists_of_one_le_degree hθ hk
    exact ⟨Or.inl h.2.2.1, h.range_eq_univ (by omega) hg hfg⟩
  · obtain ⟨g, hg, hfg, -, -⟩ := h.exists_of_one_le_degree hθ hk
    refine ⟨Or.inr ?_, ?_⟩
    · intro a b hab
      have := h.2.2.1 (neg_lt_neg hab)
      simpa only [Function.comp_apply, neg_neg] using this
    · have hr := h.range_eq_univ (by omega) hg hfg
      refine eq_univ_of_forall fun y => ?_
      obtain ⟨s, hs⟩ : y ∈ range (D₀ ∘ Neg.neg) := hr ▸ trivial
      exact ⟨-s, hs⟩

/-- **A developing map with trivial holonomy lifts onto `ℝP̃¹`** (any `p`): a lift `D₀` through
`linkCover` of a `1`-periodic local homeomorphism `d` has `D₀ (s + 1) = D₀ s + 2n`, `n ≠ 0` as
`D₀` is injective, so `D₀` is onto. -/
theorem exists_lift_onto_of_hol_eq_one (Δ : C.DevData) (h1 : Δ.hol = 1) :
    ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (D₀ : ℝ → ℝ), Continuous D₀ ∧
      (∀ s, linkCover C.pt θ (D₀ s) = Δ.d s) ∧ (StrictMono D₀ ∨ StrictAnti D₀) ∧
      range D₀ = univ := by
  set θ := tpHSEquiv C.pt
  have hdc : Continuous Δ.d := Δ.isLocalHomeomorph_d.continuous
  obtain ⟨e₀, he₀⟩ := linkCover_surjective C.pt θ (Δ.d 0)
  obtain ⟨D₀, ⟨-, hD₀⟩, -⟩ := (isCoveringMap_linkCover C.pt θ).existsUnique_continuousMap_lifts
    ⟨Δ.d, hdc⟩ 0 e₀ he₀
  have hD : ∀ s, linkCover C.pt θ (D₀ s) = Δ.d s := fun s => congrFun hD₀ s
  have hDl : IsLocalHomeomorph D₀ := IsLocalHomeomorph.of_comp (by
      have : linkCover C.pt θ ∘ D₀ = Δ.d := funext hD
      rw [this]; exact Δ.isLocalHomeomorph_d)
    (isCoveringMap_linkCover C.pt θ).isLocalHomeomorph D₀.continuous
  have hinj := injective_of_isOpenMap_real D₀.continuous hDl.isOpenMap
  obtain ⟨n, hn⟩ := linkCover_lift_eq (p := C.pt) (θ := θ)
    (D₀.continuous.comp (continuous_add_const 1)) D₀.continuous (fun s => by
      simp only [Function.comp_apply]
      rw [hD, hD, Δ.d_add_one, h1, one_smul])
  replace hn : ∀ s, D₀ (s + 1) = D₀ s + 2 * n := hn
  have hn0 : n ≠ 0 := fun h0 => by
    have := hn 0
    rw [h0, Int.cast_zero, mul_zero, add_zero, zero_add] at this
    exact one_ne_zero (hinj this)
  have hDn := add_int_of_add_one (χ := D₀) (ε := 2 * (n : ℝ)) hn
  refine ⟨θ, D₀, D₀.continuous, hD, D₀.continuous.strictMono_of_inj hinj, ?_⟩
  refine eq_univ_of_forall fun y => mem_range_of_exists_le_of_exists_ge D₀.continuous ?_ ?_
  all_goals
    set K : ℤ := ⌈|y - D₀ 0|⌉
    have hK : |y - D₀ 0| ≤ K := Int.le_ceil _
    have hK1 := le_abs_self (y - D₀ 0)
    have hK2 := neg_abs_le (y - D₀ 0)
    have e1 := hDn K 0
    have e2 := hDn (-K) 0
    rw [zero_add] at e1 e2
    push_cast at e1 e2
    rcases lt_or_gt_of_ne hn0 with hneg | hpos
    · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      first
        | exact ⟨(K : ℝ), by rw [e1]; nlinarith⟩
        | exact ⟨(-K : ℝ), by rw [e2]; nlinarith⟩
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      first
        | exact ⟨(-K : ℝ), by rw [e2]; nlinarith⟩
        | exact ⟨(K : ℝ), by rw [e1]; nlinarith⟩

/-- **The converse when `L′` has degree `≥ 1`** (l.850–853, DEC-228 (b)). -/
theorem isIsoMoved_of_germIso_degree (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L'))
    (hk : 1 ≤ C'.linkType.degree) : C.IsIsoMoved C' := by
  obtain ⟨θ', D₀, hD₀c, hD₀, hD₀m, hD₀u⟩ := Δ'.exists_lift_onto_of_degree hk
  exact Δ.isIsoMoved_of_germIso_onto Δ' h hD₀c hD₀ hD₀m hD₀u

/-- **The converse at de Sitter apices, every holonomy** (l.850–853, DEC-228 (b)): for
`p, p′ ∈ dS²`, HS-isomorphic apex germs give links isomorphic through a move. Non-trivial holonomy
is `isIsoMoved_of_germIso_deSitter`; trivial holonomy makes the developing map of `L` onto `ℝP̃¹`
(`exists_lift_onto_of_hol_eq_one`), and the onto reading applies to `φ⁻¹`. -/
theorem isIsoMoved_of_germIso_of_deSitter (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L'))
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hp' : C'.pt ∈ HS.piece 2 .deSitter) :
    C.IsIsoMoved C' := by
  haveI := C.nonempty
  haveI := C'.nonempty
  by_cases hhol : Δ.hol = 1
  · obtain ⟨θ, D₀, hD₀c, hD₀, hD₀m, hD₀u⟩ := Δ.exists_lift_onto_of_hol_eq_one hhol
    exact (Δ'.isIsoMoved_of_germIso_onto Δ h.symm hD₀c hD₀ hD₀m hD₀u).symm
  · exact Δ.isIsoMoved_of_germIso_deSitter Δ' h hp hp' hhol

/-- **The converse wherever a reading is proved** (l.850–853, DEC-228 (b)): both apices de
Sitter, or one of the two developing maps onto `ℝP̃¹` (through `φ` or through `φ⁻¹`). -/
theorem isIsoMoved_of_germIso_of_cases (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L'))
    (hc : (C.pt ∈ HS.piece 2 .deSitter ∧ C'.pt ∈ HS.piece 2 .deSitter) ∨
      (∃ (θ' : TpHS C'.pt ≃ₗ[ℝ] ℂ) (D₀ : ℝ → ℝ), Continuous D₀ ∧
        (∀ s, linkCover C'.pt θ' (D₀ s) = Δ'.d s) ∧ (StrictMono D₀ ∨ StrictAnti D₀) ∧
        range D₀ = univ) ∨
      (∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (D₀ : ℝ → ℝ), Continuous D₀ ∧
        (∀ s, linkCover C.pt θ (D₀ s) = Δ.d s) ∧ (StrictMono D₀ ∨ StrictAnti D₀) ∧
        range D₀ = univ)) :
    C.IsIsoMoved C' := by
  haveI := C.nonempty
  haveI := C'.nonempty
  rcases hc with ⟨hp, hp'⟩ | ⟨θ', D₀, hD₀c, hD₀, hD₀m, hD₀u⟩ | ⟨θ, D₀, hD₀c, hD₀, hD₀m, hD₀u⟩
  · exact Δ.isIsoMoved_of_germIso_of_deSitter Δ' h hp hp'
  · exact Δ.isIsoMoved_of_germIso_onto Δ' h hD₀c hD₀ hD₀m hD₀u
  · exact (Δ'.isIsoMoved_of_germIso_onto Δ h.symm hD₀c hD₀ hD₀m hD₀u).symm

/-- **The link determines the HS-singularity at de Sitter apices** (l.850–853, DEC-228 (b)): for
`p, p′ ∈ dS²`, the apices of `𝔢(L)` and `𝔢(L′)` have HS-isomorphic germs iff `L` and `L′` are
isomorphic through a move of `SO₀(1,2)`. -/
theorem germIso_north_iff_of_deSitter (Δ : C.DevData) (Δ' : C'.DevData)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hp' : C'.pt ∈ HS.piece 2 .deSitter) :
    (haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L')) ↔
      C.IsIsoMoved C' := by
  haveI := C.nonempty
  haveI := C'.nonempty
  exact ⟨fun h => Δ.isIsoMoved_of_germIso_of_deSitter Δ' h hp hp',
    Δ.germIso_north_of_isIsoMoved Δ'⟩

/-- **The link determines the HS-singularity when one link has degree `≥ 1`** (l.850–853,
DEC-228 (b)). -/
theorem germIso_north_iff_of_degree (Δ : C.DevData) (Δ' : C'.DevData)
    (hk : 1 ≤ C.linkType.degree ∨ 1 ≤ C'.linkType.degree) :
    (haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L')) ↔
      C.IsIsoMoved C' := by
  haveI := C.nonempty
  haveI := C'.nonempty
  refine ⟨fun h => Δ.isIsoMoved_of_germIso_of_cases Δ' h ?_, Δ.germIso_north_of_isIsoMoved Δ'⟩
  rcases hk with hk | hk
  · exact Or.inr (Or.inr (Δ.exists_lift_onto_of_degree hk))
  · exact Or.inr (Or.inl (Δ'.exists_lift_onto_of_degree hk))

end GammaLinkCircle.DevData


/-! ## 5. Singular HS-structures -/

section Singular

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- Two points with links `L`, `L′` at their apices: their germs are those of the apices of
`𝔢(L)` and `𝔢(L′)` for some developing data. -/
theorem SingularHSStructure.germIso_iff_of_isApexLink {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {A : SingularHSStructure M} {B : SingularHSStructure N} {x : M} {y : N}
    (hx : A.IsApexLink x C) (hy : B.IsApexLink y C') :
    haveI := C.nonempty
    haveI := C'.nonempty
    ∃ (Δ : C.DevData) (Δ' : C'.DevData), (A.GermIso x B y ↔
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L')) := by
  haveI := C.nonempty
  haveI := C'.nonempty
  obtain ⟨Δ, φ, hxφ, hφ, h0⟩ := hx
  obtain ⟨Δ', φ', hyφ, hφ', h0'⟩ := hy
  have gx : A.GermIso x Δ.suspStructure (BiSusp.north L) :=
    ⟨φ, hxφ, BiSusp.eq_north_of_ht h0, hφ⟩
  have gy : B.GermIso y Δ'.suspStructure (BiSusp.north L') :=
    ⟨φ', hyφ, BiSusp.eq_north_of_ht h0', hφ'⟩
  exact ⟨Δ, Δ', fun h => (gx.symm.trans h).trans gy, fun h => (gx.trans h).trans gy.symm⟩

/-- **The link determines the HS-singularity at de Sitter points** (l.850–853, DEC-228 (b)), for
singular HS-structures: two points `x ∈ Σ`, `y ∈ Σ′` with links `L`, `L′` at `p, p′ ∈ dS²` have
HS-isomorphic germs iff `L` and `L′` are isomorphic through a move of `SO₀(1,2)`. -/
theorem SingularHSStructure.germIso_iff_isIsoMoved_of_deSitter {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] {A : SingularHSStructure M}
    {B : SingularHSStructure N} {x : M} {y : N} (hx : A.IsApexLink x C) (hy : B.IsApexLink y C')
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hp' : C'.pt ∈ HS.piece 2 .deSitter) :
    A.GermIso x B y ↔ C.IsIsoMoved C' := by
  obtain ⟨Δ, Δ', e⟩ := SingularHSStructure.germIso_iff_of_isApexLink hx hy
  rw [e]
  exact Δ.germIso_north_iff_of_deSitter Δ' hp hp'

/-- **The link determines the HS-singularity when one link has degree `≥ 1`** (l.850–853,
DEC-228 (b)), for singular HS-structures. -/
theorem SingularHSStructure.germIso_iff_isIsoMoved_of_degree {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] {A : SingularHSStructure M}
    {B : SingularHSStructure N} {x : M} {y : N} (hx : A.IsApexLink x C) (hy : B.IsApexLink y C')
    (hk : 1 ≤ C.linkType.degree ∨ 1 ≤ C'.linkType.degree) :
    A.GermIso x B y ↔ C.IsIsoMoved C' := by
  obtain ⟨Δ, Δ', e⟩ := SingularHSStructure.germIso_iff_of_isApexLink hx hy
  rw [e]
  exact Δ.germIso_north_iff_of_degree Δ' hk

end Singular

/-! ## 6. The instances -/

section Instance

variable {L : Type*} [TopologicalSpace L]

/-- `ℓ(B p)` charted over `ℓ(p)` by the single chart `[B] : ℓ(p) ≅ ℓ(B p)`. -/
@[reducible] def linkMoveChartedSpace (B : Causal.Flat.lorentz 2) (p : HS 2) :
    ChartedSpace (Link (B • p)) (Link p) :=
  (linkMove B rfl).toOpenPartialHomeomorph.singletonChartedSpace (by simp)

theorem linkMove_chart_eq (B : Causal.Flat.lorentz 2) (p : HS 2) :
    ∀ c ∈ @ChartedSpace.atlas (Link (B • p)) _ (Link p) _ (linkMoveChartedSpace B p),
      ⇑c = linkMove B rfl := by
  rintro c rfl
  rfl

/-- **The image of a `(Γ_p, ℓ(p))`-circle under a move `B`**: the `(Γ_{Bp}, ℓ(Bp))`-circle with
the charts of `L` followed by `[B] : ℓ(p) ≅ ℓ(B p)`. -/
def GammaLinkCircle.moveBy (C : GammaLinkCircle L) (B : Causal.Flat.lorentz 2) :
    GammaLinkCircle L where
  pt := B • C.pt
  atlas := @ChartedSpace.comp (Link (B • C.pt)) _ (Link C.pt) _ L _
    (linkMoveChartedSpace B C.pt) C.atlas
  hasGroupoid :=
    @hasGroupoid_comp_of_equivariant (GammaP C.pt) (GammaP (B • C.pt)) (Link C.pt)
      (Link (B • C.pt)) L _ _ _ _ _ _ _ _ _ C.atlas C.hasGroupoid (linkMoveChartedSpace B C.pt)
      (linkMove B rfl) (linkMove_chart_eq B C.pt) (gammaMove B rfl) (linkMove_smul B rfl)
  isCircle := C.isCircle

/-- **A circle is isomorphic to its image under `B`, through `B`** (the identity of `L`). -/
theorem GammaLinkCircle.isIsoVia_moveBy (C : GammaLinkCircle L) (B : Causal.Flat.lorentz 2) :
    C.IsIsoVia (C.moveBy B) B rfl (Homeomorph.refl L) := fun x =>
  ⟨1, Eventually.of_forall fun y => by rw [one_smul]; rfl⟩

end Instance

section Instance2

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **Misner apices of opposite chiralities have non-isomorphic germs, through the descent**
(the consistency check of `T-bbs-link-determines-descent`): the de Sitter converse
`isIsoMoved_of_germIso_deSitter` and `IsMisnerOf.not_isIsoMoved` re-derive
`IsMisnerOf.not_germIso`; its hypotheses hold for every Misner pair. -/
theorem GammaLinkCircle.IsMisnerOf.not_germIso_of_descent {b : Bool} (hC : C.IsMisnerOf b)
    (hC' : C'.IsMisnerOf (!b)) (Δ : C.DevData) (Δ' : C'.DevData) :
    C.pt ∈ HS.piece 2 .deSitter ∧ C'.pt ∈ HS.piece 2 .deSitter ∧ Δ.hol ≠ 1 ∧
      (haveI := C.nonempty
       haveI := C'.nonempty
       ¬ Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L')) := by
  have hhol := Δ.hol_ne_one_of_spacelike hC.1 fun s => (hC.2 Δ s).1
  exact ⟨hC.1, hC'.1, hhol, fun h =>
    hC.not_isIsoMoved hC' (Δ.isIsoMoved_of_germIso_deSitter Δ' h hC.1 hC'.1 hhol)⟩

end Instance2

/-- **`T-bbs-link-determines-descent`, the instances** (DEC-228 (b)). At every `p ∈ dS²`, for the
Misner circle `L` of `GX.exists_isMisnerOf` (chirality `b`) and every move `B`:
(1) for all developing data of `L` and of its image `L_B` under `B` (`GammaLinkCircle.moveBy`),
the hypotheses of the de Sitter converse hold (`p, B p ∈ dS²`, non-trivial holonomy, the germ
isomorphism of `germIso_north_of_isIsoMoved`), and it returns `L ≅ L_B` through a move. This is
circular: the returned `IsIsoMoved` is the input `isIsoVia_moveBy`, so (1) only certifies that the
hypotheses of `isIsoMoved_of_germIso_deSitter` can be met on a genuine pair;
(2) for all developing data of `L` and of `L⁻` (`IsMisnerOf.antipode`), the hypotheses hold and
the germs are not isomorphic (`IsMisnerOf.not_germIso_of_descent`). -/
theorem exists_misner_descent {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter)
    (B : Causal.Flat.lorentz 2) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (b : Bool), C.pt = p ∧
      C.IsMisnerOf b ∧ (C.moveBy B).IsMisnerOf b ∧ C.antipode.IsMisnerOf (!b) ∧
      (haveI := C.nonempty
        ∀ (Δ : C.DevData) (Δ' : (C.moveBy B).DevData),
          Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L) ∧
          C.pt ∈ HS.piece 2 .deSitter ∧ (C.moveBy B).pt ∈ HS.piece 2 .deSitter ∧
          Δ.hol ≠ 1 ∧ C.IsIsoMoved (C.moveBy B)) ∧
      (haveI := C.nonempty
        ∀ (Δ : C.DevData) (Δ' : C.antipode.DevData),
          C.pt ∈ HS.piece 2 .deSitter ∧ C.antipode.pt ∈ HS.piece 2 .deSitter ∧ Δ.hol ≠ 1 ∧
          ¬ Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L)) := by
  obtain ⟨L, _, C, b, hCp, hC, hC'⟩ := exists_isMisnerOf hp
  haveI := C.nonempty
  have hmv : C.IsIsoMoved (C.moveBy B) := ⟨B, rfl, Homeomorph.refl L, C.isIsoVia_moveBy B⟩
  have hp' : (C.moveBy B).pt ∈ HS.piece 2 .deSitter := smul_mem_deSitter B hC.1
  refine ⟨L, inferInstance, C, b, hCp, hC, (C.isIsoVia_moveBy B).isMisnerOf hC, hC',
    fun Δ Δ' => ?_, fun Δ Δ' => hC.not_germIso_of_descent hC' Δ Δ'⟩
  have hg := Δ.germIso_north_of_isIsoMoved Δ' hmv
  have hhol := Δ.hol_ne_one_of_spacelike hC.1 fun s => (hC.2 Δ s).1
  exact ⟨hg, hC.1, hp', hhol, Δ.isIsoMoved_of_germIso_deSitter Δ' hg hC.1 hp' hhol⟩

end GX
