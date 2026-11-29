import GX.BBS.SuspIndependence

/-!
# BBS l.850–853: the link determines the HS-singularity (DEC-228 (b)): isomorphic links give isomorphic apex germs, and Misner apices split in two by chirality

Target `T-bbs-link-determines` (`roadmap/roadmap.toml`; kind research, paper `bbs`; no `\label`,
so no ledger row is certified here). `papers/bbs/legacy/labeled/colI_v1.tex`, l.850–853 and the
Misner item l.876–878. 0 `sorry` in this file; the open converse is stated in
`GXScaffold.BBS.LinkDeterminesOpen` (1 tagged `sorry`). Imports strict modules only
(`GX.BBS.SuspIndependence`, hence the HS chain, `HSApexDegree`, `HSAntipodal`).

> We invite the reader to convince himself that the $\R\PP^1$-structure and the additional data
> of $i^\pm(L)$ determine the $(\Gamma_p, \ell(p))$-structure on the link, hence the HS-singular
> point up to HS-isomorphism. (l.850–853)

> If $I$ is a component of $\ell(p) \setminus (i^+(\ell(p)) \cup i^-(\ell(p)))$,
> then $L=i^+(L) = i^-(L)=\emptyset$. The singularity is a \textit{Misner singularity}. (l.876–878)

DEC-228 (b): « the link determines the HS-singularity » becomes a target, with the Misner type
split in two by chirality under moved-`p` isomorphisms (comparisons across apices use moved-`p`
isomorphisms `GX.GammaLinkCircle.IsIsoVia`, DEC-228 (a)).

## Main declarations (all proved, 0 `sorry`)

* **Germs and moved isomorphisms.** `GX.SingularHSStructure.GermIso` (an HS-isomorphism of a
  neighbourhood of `x` sending `x` to `y`; `.symm`, `.trans`); `GX.GammaLinkCircle.IsIsoMoved`
  (some `B ∈ SO₀(1,2)`, `B p = p′`, and some `L ≃ L′` with `IsIsoVia`).
* **Isomorphic links give isomorphic suspensions**:
  `GX.GammaLinkCircle.DevData.exists_isIso_of_isIsoVia` — for every pair of developing data an
  HS-isomorphism of the whole `𝔢(L) ≅ 𝔢(L′)` sending `p̄ ↦ p̄′`, `−p̄ ↦ −p̄′`: `𝔢(φ)` for the
  developing data moved along `φ` (`GX.GammaLinkCircle.DevData.move`,
  `…isIso_mapHomeo_move`: in cone charts it is `A′ B ρⁿ A⁻¹`, through
  `GX.smul_arcPt_of_apply`), followed by `GX.GammaLinkCircle.DevData.exists_isIso_apices`. Hence
  `…germIso_north_of_isIsoMoved` and, for singular HS-structures,
  `GX.SingularHSStructure.germIso_of_isIsoMoved` (via `IsApexLink.germIso`).
* **The apex reading at de Sitter apices in every degree**:
  `GX.GammaLinkCircle.DevData.apex_reading_deSitter` — `GX.GammaLinkCircle.DevData.apex_reading`
  without « developing map onto `ℝP̃¹` », for `p, p′ ∈ dS²` and non-trivial holonomy:
  `G ρ G⁻¹ = ρ′ᵐ` from the deck transformations, and `G p` is the only fixed point `p′` of
  `ρ′ᵐ ≠ 1` in `dS² ∩ {B(·, p′) ≥ 0}` (`GX.eq_of_smul_eq_of_deSitter`, through
  `GX.eq_one_of_apply_eq_self_of_deSitter`: an element of `Γ_p` fixing a vector off `ℝp` is `1`).
* **Chirality under moves**: `GX.chirality_linkMove_pos_iff` (every move `G • p = p′` keeps the
  sign of `vol3(p, π_p σ, e_t)` on space-like directions; `GX.chirality_smul_linkMove_pos_iff` is
  `p′ = −p`), `GX.exists_dsProj_linkMove`, `GX.gammaP_smul_eq_linkMove`.
* **Misner circles split in two by chirality**: `GX.GammaLinkCircle.IsMisnerOf C b`
  (`p ∈ dS²`, every developed direction space-like, chirality positive iff `b`), read on any one
  developing map (`…isMisnerOf_of_isDevAlong`), well defined (`IsMisnerOf.unique`), invariant
  under moved isomorphisms (`GX.GammaLinkCircle.IsIsoVia.isMisnerOf`, `IsMisnerOf.isIsoMoved`),
  reversed by the antipode (`IsMisnerOf.antipode`); opposite chiralities are not moved-isomorphic
  (`IsMisnerOf.not_isIsoMoved`) and their apices have **non-isomorphic germs**
  (`IsMisnerOf.not_germIso`); the two apices of `𝔢(L)`, `L` Misner, have non-isomorphic germs
  (`IsMisnerOf.not_germIso_north_south`); Misner holonomy is non-trivial
  (`…DevData.hol_ne_one_of_spacelike`).
* **The instance** (`GX.exists_isMisnerOf`, `GX.exists_misner_not_germIso`): at every `p ∈ dS²`
  a Misner circle `L` and its antipodal circle `L⁻` (the two Misner circles with antipodal arcs of
  `bbsrem:p_p`'s finding), not moved-isomorphic, whose apices have non-isomorphic germs for all
  developing data.

## Hypothesis checklist

| BBS | here |
|---|---|
| « the HS-singular point up to HS-isomorphism » (l.852) | ✓ `GermIso` of the apices, `SingularHSStructure.IsIso` (OQ-126) |
| « determine the `(Γ_p, ℓ(p))`-structure » (l.851) | ✓ moved isomorphisms `IsIsoVia` through `SO₀(1,2)` (DEC-228 (a)) |
| links ⇒ germs | ✓ every type, every developing data, the whole suspension |
| germs ⇒ links | ⚠ only `G p = p′` and `d′ ∘ ψ = [G] ∘ d` (here at de Sitter apices with `ρ ≠ 1`; `HSApexDegree` for developing maps onto); the full converse is `LinkDeterminesOpen`'s `sorry` |
| « the `ℝP¹`-structure and `i^±(L)` determine » (l.850–851) | ✗ refuted for Misner links: chirality is a further invariant. The `(Γ_p, ℓ(p))`-structure half is refuted whatever the group (`not_isIsoMoved` with `IsMisnerOf.antipode`); the germ half is refuted with `SO₀(1,2)` as the group of record (DEC-228 (a), `IsMisnerOf.not_germIso`), while under `SO(1,2)` the two Misner germs are isomorphic (`GX.exists_misner_isIsoViaSO_antipode`) (`bbsrem:p_p`'s finding, OQ-131 (b)) |
| Misner, « I is a component » (l.876–878) | ✓ read as « every developed direction space-like » (`IsMisnerOf`), the interior of a component (HSSingularities' finding) |

## SCOPE (disclosed)

* **(a)** The converse « isomorphic germs ⇒ links isomorphic through a move » is stated, not
  proved (`GXScaffold.BBS.LinkDeterminesOpen`, its SCOPE (a)); only its first step, one `G` with
  `G p = p′` matching the developing maps, is proved, at de Sitter apices with non-trivial
  holonomy (here) and for developing maps onto `ℝP̃¹` (`HSApexDegree`).
* **(b)** « Splits in two »: chirality is proved to be an invariant taking both values, so the
  Misner type of each holonomy splits into at least two classes; that circles of equal chirality
  and conjugate holonomy are moved-isomorphic (exactly two) is not formalized.
* **(c)** The two chiralities are exhibited at `p` and at `−p` (`L` and `L⁻`); moved
  isomorphisms do not see the base point.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.IPm`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Germs of singular HS-structures, and moved isomorphisms of links -/

namespace SingularHSStructure

variable {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- **`x ∈ Σ` and `y ∈ Σ'` have HS-isomorphic germs** (l.852, « the HS-singular point up to
HS-isomorphism »): an HS-isomorphism of a neighbourhood of `x` onto an open set of `Σ'`, sending
`x` to `y`. -/
def GermIso (A : SingularHSStructure M) (x : M) (B : SingularHSStructure N) (y : N) : Prop :=
  ∃ φ : OpenPartialHomeomorph M N, x ∈ φ.source ∧ φ x = y ∧ A.IsIso B φ

/-- Every point has the germ of itself (the hypotheses of `GermIso` are inhabited). -/
theorem GermIso.refl (A : SingularHSStructure M) (x : M) : A.GermIso x A x :=
  ⟨OpenPartialHomeomorph.refl M, trivial, rfl, ⟨fun _ _ => Iff.rfl,
    fun y _ _ e he hye e' he' hye' => by
      obtain ⟨g, hg⟩ := symm_trans_mem_gxGroupoid_iff.1 (A.compatible e he e' he') y ⟨hye, hye'⟩
      exact ⟨g, hg⟩⟩⟩

theorem GermIso.symm {A : SingularHSStructure M} {x : M} {B : SingularHSStructure N} {y : N}
    (h : A.GermIso x B y) : B.GermIso y A x := by
  obtain ⟨φ, hx, rfl, hφ⟩ := h
  exact ⟨φ.symm, φ.map_source hx, φ.left_inv hx, hφ.symm⟩

theorem GermIso.trans {A : SingularHSStructure M} {x : M} {B : SingularHSStructure N} {y : N}
    {D : SingularHSStructure P} {z : P} (h₁ : A.GermIso x B y) (h₂ : B.GermIso y D z) :
    A.GermIso x D z := by
  obtain ⟨φ, hx, rfl, hφ⟩ := h₁
  obtain ⟨ψ, hy, rfl, hψ⟩ := h₂
  exact ⟨φ.trans ψ, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, hy⟩, rfl, hφ.trans hψ⟩

end SingularHSStructure

/-- **The links are isomorphic through a move** (DEC-228 (a), OQ-120 (a)): some
`B ∈ SO₀(1,2)` with `B p = p′` and some homeomorphism `L ≃ L′` which is an isomorphism of
`(Γ_p, ℓ(p))`-circles through `B` (`GX.GammaLinkCircle.IsIsoVia`). -/
def GammaLinkCircle.IsIsoMoved {L L' : Type*} [TopologicalSpace L] [TopologicalSpace L']
    (C : GammaLinkCircle L) (C' : GammaLinkCircle L') : Prop :=
  ∃ (B : Causal.Flat.lorentz 2) (h : B • C.pt = C'.pt) (φ : L ≃ₜ L'), C.IsIsoVia C' B h φ

/-! ## 2. Moves of `HS²` and of the segments `𝔢(v)` -/

section Moves

/-- A move `B` with `B • p = p′` sends the vector `p` to `‖B p‖ p′`. -/
theorem apply_eq_norm_smul_of_smul_eq {B : Causal.Flat.lorentz 2} {p p' : HS 2}
    (h : B • p = p') : (B : 𝕄 ≃ₗ[ℝ] 𝕄) p = ‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) p‖ • (p' : 𝕄) := by
  have h1 : ((B • p : HS 2) : 𝕄) = (p' : 𝕄) := congrArg Subtype.val h
  rw [coe_hs_smul] at h1
  have hne : (B : 𝕄 ≃ₗ[ℝ] 𝕄) p ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero p)
  rw [← h1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hne), one_smul]

theorem lorentz_mul_apply (X Y : Causal.Flat.lorentz 2) (v : 𝕄) :
    ((X * Y : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v =
      (X : 𝕄 ≃ₗ[ℝ] 𝕄) ((Y : 𝕄 ≃ₗ[ℝ] 𝕄) v) := rfl

theorem norm_apply_pos (B : Causal.Flat.lorentz 2) (p : HS 2) :
    0 < ‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) p‖ :=
  norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero p))

/-- **A move sends a segment to a segment**: if `M p = c p′` (`c > 0`), then
`M · [cos t p + sin t w] = [cos t p′ + sin t c⁻¹ M w]`. -/
theorem smul_arcPt_of_apply {M : Causal.Flat.lorentz 2} {p p' : HS 2} {c : ℝ} (hc : 0 < c)
    (hMp : (M : 𝕄 ≃ₗ[ℝ] 𝕄) p = c • (p' : 𝕄)) {w : 𝕄} (hw : tpMk p w ≠ 0) (t : ℝ) :
    M • arcPt p w t = arcPt p' (c⁻¹ • (M : 𝕄 ≃ₗ[ℝ] 𝕄) w) t := by
  have hv := arcVec_ne_zero p hw t
  have hMv : (M : 𝕄 ≃ₗ[ℝ] 𝕄) (arcVec p w t) = c • arcVec p' (c⁻¹ • (M : 𝕄 ≃ₗ[ℝ] 𝕄) w) t := by
    rw [arcVec, arcVec, map_add, map_smul, map_smul, hMp, smul_add, smul_comm c (Real.cos t),
      smul_comm c (Real.sin t), smul_inv_smul₀ hc.ne']
  have hv' : arcVec p' (c⁻¹ • (M : 𝕄 ≃ₗ[ℝ] 𝕄) w) t ≠ 0 := by
    intro h0
    have := ((M : 𝕄 ≃ₗ[ℝ] 𝕄).map_ne_zero_iff).2 hv
    rw [hMv, h0, smul_zero] at this
    exact this rfl
  apply Subtype.ext
  rw [coe_hs_smul, arcPt, arcPt, coe_rayNormalize _ hv, coe_rayNormalize _ hv', map_smul,
    normalize_smul_pos (inv_pos.2 (norm_pos_iff.2 hv)), hMv, normalize_smul_pos hc]

end Moves

/-! ## 3. Isomorphic links give isomorphic suspensions -/

section Converse

variable {L L' : Type*} [TopologicalSpace L] [TopologicalSpace L']

namespace BiSusp

/-- `[σ, t] ↦ [φ σ, t]` as a homeomorphism `BiSusp L ≃ BiSusp L′`. -/
def mapHomeo (φ : L ≃ₜ L') : BiSusp L ≃ₜ BiSusp L' where
  toFun := map φ
  invFun := map φ.symm
  left_inv x := by
    obtain ⟨σ, t, rfl⟩ := mk_surjective x
    rw [map_mk, map_mk, Homeomorph.symm_apply_apply]
  right_inv x := by
    obtain ⟨σ, t, rfl⟩ := mk_surjective x
    rw [map_mk, map_mk, Homeomorph.apply_symm_apply]
  continuous_toFun := continuous_map φ.continuous
  continuous_invFun := continuous_map φ.symm.continuous

theorem mapHomeo_mk (φ : L ≃ₜ L') (σ : L) (t : Icc (0 : ℝ) Real.pi) :
    mapHomeo φ (mk σ t) = mk (φ σ) t := map_mk _ _ _

theorem mapHomeo_north [Nonempty L] [Nonempty L'] (φ : L ≃ₜ L') :
    mapHomeo φ (north L) = north L' := by
  rw [north, mapHomeo_mk, north, mk_eq_mk]
  exact Or.inr (Or.inl ⟨rfl, rfl⟩)

theorem mapHomeo_south [Nonempty L] [Nonempty L'] (φ : L ≃ₜ L') :
    mapHomeo φ (south L) = south L' := by
  rw [south, mapHomeo_mk, south, mk_eq_mk]
  exact Or.inr (Or.inr ⟨rfl, rfl⟩)

end BiSusp

variable {C : GammaLinkCircle L} {C' : GammaLinkCircle L'}

namespace GammaLinkCircle.DevData

/-- **Developing data moved along an isomorphism through a move**: covering `φ ∘ E`, developing
map `[B] ∘ d`, holonomy `B ρ B⁻¹`, lift `‖B p‖⁻¹ B w`. -/
def move (Δ : C.DevData) {B : Causal.Flat.lorentz 2} {hB : B • C.pt = C'.pt} {φ : L ≃ₜ L'}
    (h : C.IsIsoVia C' B hB φ) : C'.DevData where
  E := φ ∘ Δ.E
  periodic := ⟨Δ.periodic.isCoveringMap.homeomorph_comp φ, φ.surjective.comp Δ.periodic.surjective,
    fun s => by simp only [Function.comp_apply, Δ.periodic.add_one],
    fun s t hst => Δ.periodic.fiber s t (φ.injective hst)⟩
  d := linkMove B hB ∘ Δ.d
  dev := fun s => by
    have hEc := Δ.periodic.isCoveringMap.continuous
    obtain ⟨A₀, hA₀⟩ := h (Δ.E s)
    obtain ⟨A₁, hA₁⟩ := Δ.dev s
    refine ⟨gammaMove B hB A₁ * A₀⁻¹, ?_⟩
    filter_upwards [hA₁, hEc.continuousAt.eventually hA₀] with s' h1 h2
    simp only [Function.comp_apply] at h1 h2 ⊢
    rw [h1, linkMove_smul, mul_smul, h2, inv_smul_smul]
  hol := gammaMove B hB Δ.hol
  d_add_one s := by
    simp only [Function.comp_apply]
    rw [Δ.d_add_one, linkMove_smul]
  vlift s := ‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt‖⁻¹ • (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift s)
  continuous_vlift := continuous_const.smul ((LinearMap.continuous_of_finiteDimensional
    ((B : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)).comp Δ.continuous_vlift)
  tpMk_vlift_ne s := by
    rw [show tpMk C'.pt (‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt‖⁻¹ • (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift s)) =
      ‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt‖⁻¹ • tpMk C'.pt ((B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift s)) from
      Submodule.Quotient.mk_smul _ _ _, ← tpMove_mk B hB]
    exact smul_ne_zero (inv_ne_zero (norm_apply_pos B C.pt).ne')
      ((LinearEquiv.map_ne_zero_iff _).2 (Δ.tpMk_vlift_ne s))
  dirOf_vlift s := by
    have hBw : tpMk C'.pt ((B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift s)) ≠ 0 := by
      rw [← tpMove_mk B hB]; exact (LinearEquiv.map_ne_zero_iff _).2 (Δ.tpMk_vlift_ne s)
    simp only [Function.comp_apply]
    rw [dirOf_smul_of_pos _ hBw (inv_pos.2 (norm_apply_pos B C.pt)),
      ← linkMove_dirOf B hB (Δ.tpMk_vlift_ne s), Δ.dirOf_vlift]
  vlift_add_one s := by
    show ‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt‖⁻¹ • (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift (s + 1)) =
      (((gammaMove B hB Δ.hol : GammaP C'.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        (‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt‖⁻¹ • (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift s))
    rw [map_smul, coe_gammaMove, Δ.vlift_add_one]
    congr 1
    show _ = (B : 𝕄 ≃ₗ[ℝ] 𝕄) (((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (((B⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift s))))
    rw [lorentz_inv_apply]

theorem move_E (Δ : C.DevData) {B : Causal.Flat.lorentz 2} {hB : B • C.pt = C'.pt}
    {φ : L ≃ₜ L'} (h : C.IsIsoVia C' B hB φ) : (Δ.move h).E = φ ∘ Δ.E := rfl

/-- **`𝔢(φ)` is an HS-isomorphism** `𝔢(L) ≅ 𝔢(L′)` for the moved developing data: in cone
charts it reads as the element `A′ B ρⁿ A⁻¹ ∈ SO₀(1,2)`. -/
theorem isIso_mapHomeo_move (Δ : C.DevData) {B : Causal.Flat.lorentz 2}
    {hB : B • C.pt = C'.pt} {φ : L ≃ₜ L'} (h : C.IsIsoVia C' B hB φ) :
    Δ.suspStructure.IsIso (Δ.move h).suspStructure (BiSusp.mapHomeo φ).toOpenPartialHomeomorph := by
  refine ⟨fun x _ => BiSusp.map_mem_poles_iff φ x, fun x _ _ e he hxe e' he' hxe' => ?_⟩
  obtain ⟨c, W, hW, hl, rfl⟩ := he
  obtain ⟨c', W', hW', hl', rfl⟩ := he'
  obtain ⟨q, hq, rfl⟩ := hxe
  have hq' : (BiSusp.mapHomeo φ) (BiSusp.mk' q) ∈ (suspChart c' W' hW').source := hxe'
  rw [suspChart_source] at hq'
  obtain ⟨q', hq'1, hq'2⟩ := hq'
  have hmk : (BiSusp.mapHomeo φ) (BiSusp.mk' q) = BiSusp.mk' (φ q.1, q.2) :=
    BiSusp.mapHomeo_mk φ q.1 q.2
  rw [hmk] at hq'2
  have hqe : q' = (φ q.1, q.2) := BiSusp.mk'_injOn_regSet ⟨trivial, hq'1.2⟩ ⟨trivial, hq.2⟩ hq'2
  have hφσ : φ q.1 ∈ c'.source := by have := hq'1.1; rw [hqe] at this; exact this
  obtain ⟨s, hs, A, hA⟩ := hl q.1 hq.1
  obtain ⟨s', hs', A', hA'⟩ := hl' (φ q.1) hφσ
  have hss : Δ.E s' = Δ.E s := φ.injective (by rw [hs]; exact hs')
  obtain ⟨n, hn⟩ := Δ.periodic.fiber s s' hss.symm
  -- the element of `SO₀(1,2)`
  set c₀ : ℝ := ‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt‖
  set M : Causal.Flat.lorentz 2 := (A' : Causal.Flat.lorentz 2) * B *
    ((Δ.hol ^ n : GammaP C.pt) : Causal.Flat.lorentz 2) * ((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2)
  have hMp : (M : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt = c₀ • (C'.pt : 𝕄) := by
    simp only [M, lorentz_mul_apply]
    rw [gammaP_coe_apply_pt, gammaP_coe_apply_pt, apply_eq_norm_smul_of_smul_eq hB, map_smul,
      gammaP_coe_apply_pt]
  -- `W′ ∘ φ = c₀⁻¹ M W` near `q.1`
  have hev : ∀ᶠ s'' in 𝓝 s, W' (φ (Δ.E s'')) =
      c₀⁻¹ • (M : 𝕄 ≃ₗ[ℝ] 𝕄) (W (Δ.E s'')) := by
    have hA'' : ∀ᶠ s'' in 𝓝 s, W' (φ (Δ.E (s'' + n))) =
        ((A' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((Δ.move h).vlift (s'' + n)) := by
      have ht : Tendsto (fun s'' => s'' + (n : ℝ)) (𝓝 s) (𝓝 s') := by
        rw [hn]
        exact (continuous_add_const _).tendsto s
      exact ht.eventually hA'
    filter_upwards [hA, hA''] with s'' h1 h2
    rw [show W' (φ (Δ.E s'')) = W' (φ (Δ.E (s'' + n))) by rw [Δ.periodic.add_int], h2]
    show ((A' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (c₀⁻¹ • (B : 𝕄 ≃ₗ[ℝ] 𝕄)
      (Δ.vlift (s'' + n))) = _
    rw [Δ.vlift_add_int n s'', h1, map_smul]
    congr 1
    simp only [M, lorentz_mul_apply]
    rw [gammaP_coe_inv_apply]
  have hevσ : ∀ᶠ σ'' in 𝓝 q.1, W' (φ σ'') = c₀⁻¹ • (M : 𝕄 ≃ₗ[ℝ] 𝕄) (W σ'') := by
    rw [← hs]
    exact Δ.eventually_of_eventually_E hev
  refine ⟨M, ?_⟩
  rw [BiSusp.nhds_mk ⟨trivial, hq.2⟩, eventually_map]
  have hqc : ∀ᶠ q'' in 𝓝 q, q''.1 ∈ c.source :=
    continuous_fst.continuousAt.eventually (c.open_source.mem_nhds hq.1)
  have hσ' : ∀ᶠ q'' in 𝓝 q, W' (φ q''.1) = c₀⁻¹ • (M : 𝕄 ≃ₗ[ℝ] 𝕄) (W q''.1) :=
    continuous_fst.continuousAt.eventually hevσ
  filter_upwards [hqc, hσ'] with q'' h1 h2
  show suspMap C'.pt W' (BiSusp.mapHomeo φ (BiSusp.mk' q'')) = M • suspMap C.pt W (BiSusp.mk' q'')
  rw [BiSusp.mk'_eq_mk, BiSusp.mapHomeo_mk, suspMap_mk, suspMap_mk, h2,
    smul_arcPt_of_apply (norm_apply_pos B C.pt) hMp (hW.tpMk_ne _ h1)]

end GammaLinkCircle.DevData

end Converse

/-! ## 5. Fixed points at a de Sitter point -/

section DeSitterFixed

variable {p : HS 2}

/-- **At `p ∈ dS²`, an element of `Γ_p` fixing a vector `v ∉ ℝ p` is the identity.** Off the
light cone it fixes a non-null direction (`GX.eq_one_of_smul_eq_of_deSitter`); on it, its
`SL(2,ℝ)`-matrix has the eigenvalue `1`, hence trace `2`, while an element `≠ ±1` fixing the two
null directions is hyperbolic (`|tr| > 2`). -/
theorem eq_one_of_apply_eq_self_of_deSitter (hp : p ∈ HS.piece 2 .deSitter) {A : GammaP p}
    {v : 𝕄} (hv : ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v = v) (hv0 : tpMk p v ≠ 0) :
    A = 1 := by
  have hσ : A • dirOf p v = dirOf p v := by
    rw [← dirOf_gammaP p A hv0, hv]
  by_cases hσ0 : Causal.Flat.minkQ (dsProj p (dirOf p v)) ≠ 0
  · exact eq_one_of_smul_eq_of_deSitter hp hσ hσ0
  push Not at hσ0
  set θ := tpHSEquiv p
  have hTv : GammaP.tangent A (tpMk p v) = tpMk p v := by rw [← tpMk_gammaP, hv]
  by_cases h1 : pslMk (gammaToSL p θ A) = 1
  · obtain ⟨r, -, hT⟩ := (GammaP.pslMk_gammaToSL_eq_one_iff θ A).1 h1
    have hr : r = 1 := by
      have h0 : (r - 1) • tpMk p v = 0 := by rw [sub_smul, ← hT, hTv, one_smul, sub_self]
      have := (smul_eq_zero.1 h0).resolve_right hv0
      linarith
    exact gammaP_eq_one_of_tangent p (fun z => by rw [hT, hr, one_smul])
  · exfalso
    obtain ⟨n₁, n₂, h₁, h₂, h12⟩ := exists_two_null hp
    have hfix : ∀ {τ : Link p}, A • τ = τ →
        pslMk (gammaToSL p θ A) • linkToRP1 p θ τ = linkToRP1 p θ τ := fun hτ => by
      rw [← linkToRP1_smul, hτ]
    have hθne : ∀ τ : Link p, θ τ ≠ 0 := fun τ =>
      (LinearEquiv.map_ne_zero_iff θ).2 (raySphere_ne_zero τ)
    have hne : linkToRP1 p θ n₁ ≠ linkToRP1 p θ n₂ := fun he => by
      obtain ⟨c, hc⟩ := (RP1.mk_eq_mk_iff (hθne n₁) (hθne n₂)).1 he
      exact h12 c (θ.injective (by rw [map_smul, hc, Complex.real_smul]))
    have hhyp := PSL2.isHyperbolic_of_two_fixed h1 (hfix (smul_eq_of_deSitter hp h₁ A))
      (hfix (smul_eq_of_deSitter hp h₂ A)) hne
    have hz : θ (tpMk p v) ≠ 0 := (LinearEquiv.map_ne_zero_iff θ).2 hv0
    have heig : slLin (gammaToSL p θ A) (θ (tpMk p v)) = ((1 : ℝ) : ℂ) * θ (tpMk p v) := by
      rw [slLin_gammaToSL, LinearEquiv.symm_apply_apply, hTv, Complex.ofReal_one, one_mul]
    have htr := GammaP.sl_trace_of_eigen _ hz heig
    have h4 : (4 : ℝ) < PSL2.trSq (pslMk (gammaToSL p θ A)) := hhyp
    rw [PSL2.trSq_mk] at h4
    nlinarith

/-- **The only fixed point of `A ∈ Γ_p ∖ {1}` in `dS² ∩ {B(·, p) ≥ 0}` is `p`** (`p ∈ dS²`). -/
theorem eq_of_smul_eq_of_deSitter (hp : p ∈ HS.piece 2 .deSitter) {A : GammaP p} (hA : A ≠ 1)
    {q : HS 2} (hq : (A : Causal.Flat.lorentz 2) • q = q)
    (hQ : 0 < Causal.Flat.minkQ (q : 𝕄)) (hB : 0 ≤ Causal.Flat.minkB (q : 𝕄) (p : 𝕄)) : q = p := by
  set A' : 𝕄 ≃ₗ[ℝ] 𝕄 := ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
  have hQp : 0 < Causal.Flat.minkQ (p : 𝕄) := hp
  have hq1 : (((A : Causal.Flat.lorentz 2) • q : HS 2) : 𝕄) = (q : 𝕄) := congrArg Subtype.val hq
  rw [coe_hs_smul] at hq1
  set l : ℝ := ‖A' q‖
  have hl : 0 < l := norm_apply_pos _ q
  have hAq : A' q = l • (q : 𝕄) := by
    symm
    conv_lhs => rw [← hq1]
    rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  have hAp : A' p = p := A.2
  have hBB : Causal.Flat.minkB (A' q) (A' p) = Causal.Flat.minkB (q : 𝕄) p :=
    Causal.Flat.lorentz.minkB_apply (A : Causal.Flat.lorentz 2).2 _ _
  rw [hAq, hAp, Causal.Flat.minkB_smul_left] at hBB
  have hcase : Causal.Flat.minkB (q : 𝕄) p = 0 ∨ l = 1 := by
    have : (l - 1) * Causal.Flat.minkB (q : 𝕄) p = 0 := by linear_combination hBB
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl h
  have hqp : tpMk p (q : 𝕄) = 0 → q = p := by
    intro h0
    obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p).1 h0
    have hn : |c| = 1 := by
      have := norm_raySphere q
      rw [hc, norm_smul, norm_raySphere, mul_one, Real.norm_eq_abs] at this
      exact this
    have hc0 : 0 ≤ c := by
      rw [hc, Causal.Flat.minkB_smul_left, ← Causal.Flat.minkQ_eq_minkB] at hB
      by_contra hneg
      push Not at hneg
      nlinarith
    have hc1 : c = 1 := by rw [abs_of_nonneg hc0] at hn; exact hn
    exact Subtype.ext (by rw [hc, hc1, one_smul])
  by_cases h0 : tpMk p (q : 𝕄) = 0
  · exact hqp h0
  exfalso
  rcases hcase with hB0 | hl1
  · -- a fixed direction off the light cone
    have hσ : A • dirOf p (q : 𝕄) = dirOf p (q : 𝕄) := by
      rw [← dirOf_gammaP p A h0]
      show dirOf p (A' q) = _
      rw [hAq, dirOf_smul_of_pos p h0 hl]
    refine hA (eq_one_of_smul_eq_of_deSitter hp hσ ?_)
    rw [dsProj_dirOf p h0, Causal.Flat.minkQ_smul, perpLin_apply, Causal.Flat.minkB_comm (p : 𝕄),
      hB0, zero_smul, sub_zero,
      Causal.Flat.minkQ_smul]
    have h1 : 0 < ‖tpMk p (q : 𝕄)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 h0)
    positivity
  · rw [hl1, one_smul] at hAq
    exact hA (eq_one_of_apply_eq_self_of_deSitter hp hAq h0)

end DeSitterFixed

/-! ## 6. The apex reading at de Sitter apices, in every degree -/

section ReadingDeSitter

/-- A continuous `1`-periodic function is bounded. -/
theorem exists_bound_of_periodic {b : ℝ → ℝ} (hc : Continuous b) (hb : ∀ s, b (s + 1) = b s) :
    ∃ K, ∀ s, |b s| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨K, fun s => ?_⟩
  obtain ⟨y, hy, hys⟩ := (show Function.Periodic b 1 from hb).exists_mem_Ico₀ one_pos s
  rw [hys, ← Real.norm_eq_abs]
  exact hK y (Ico_subset_Icc_self hy)

theorem continuous_minkB_left (w : 𝕄) : Continuous fun v : 𝕄 => Causal.Flat.minkB v w := by
  unfold Causal.Flat.minkB
  fun_prop

/-- `Γ_p` fixes `p`. -/
theorem gammaP_smul_pt {p : HS 2} (A : GammaP p) : (A : Causal.Flat.lorentz 2) • p = p := by
  apply Subtype.ext
  rw [coe_hs_smul, gammaP_coe_apply_pt, norm_raySphere, inv_one, one_smul]

namespace GammaLinkCircle.DevData

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **The apex reading at de Sitter apices, in every degree.** Let `φ` be an HS-isomorphism
from a neighbourhood of the apex `p̄` of `𝔢(L)` into `𝔢(L′)`, with `φ(p̄) = p̄′`, where
`p, p′ ∈ dS²` and the holonomy of `L` is not trivial. Then `φ` reads as one `G ∈ SO₀(1,2)` with
`G p = p′` and sends the radial segment over `E s` to the one over `E′ (ψ s)`,
`d′ ∘ ψ = [G] ∘ d`. This is `GX.GammaLinkCircle.DevData.apex_reading` without its hypothesis
« developing map onto `ℝP̃¹` » (degree `≠ 0`), which fails for the degree-`0` types (BTZ-like,
Misner): `G p = p′` is obtained instead from the deck transformations, `G ρ G⁻¹ = ρ′ᵐ`, so that
`G p` is a fixed point of `ρ′ᵐ ≠ 1` on the side `B(·, p′) ≥ 0` of `dS²`, which is `p′` only
(`GX.eq_of_smul_eq_of_deSitter`). -/
theorem apex_reading_deSitter [Nonempty L] (Δ : C.DevData) (Δ' : C'.DevData)
    {φ : OpenPartialHomeomorph (BiSusp L) (BiSusp L')} (hN : BiSusp.north L ∈ φ.source)
    (hφ : Δ.suspStructure.IsIso Δ'.suspStructure φ) (h0 : BiSusp.ht (φ (BiSusp.north L)) = 0)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hp' : C'.pt ∈ HS.piece 2 .deSitter)
    (hhol : Δ.hol ≠ 1) :
    ∃ (G : Causal.Flat.lorentz 2) (hG : G • C.pt = C'.pt) (ψ : ℝ → ℝ) (m : ℤ), Continuous ψ ∧
      (∀ s, ψ (s + 1) = ψ s + m) ∧ ∀ s, Δ'.d (ψ s) = linkMove G hG (Δ.d s) := by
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
  exact ⟨G, hG, ψ, m, hψc, fun s => congrFun heq s, hψd⟩

end GammaLinkCircle.DevData


end ReadingDeSitter

/-! ## 7. Chirality under moves, and Misner circles -/

section Chirality

/-- **A move keeps the projection to `p^⊥` up to a positive factor**: for `G • p = p′`,
`π_{p′}([G] σ) = k · G π_p(σ)` with `k > 0`. -/
theorem exists_dsProj_linkMove (G : Causal.Flat.lorentz 2) {p p' : HS 2} (h : G • p = p')
    (σ : Link p) : ∃ k : ℝ, 0 < k ∧ dsProj p' ((linkMove G h σ : Link p') : TpHS p') =
      k • (G : 𝕄 ≃ₗ[ℝ] 𝕄) (dsProj p σ) := by
  set w := liftT p σ
  have hσw : (σ : TpHS p) = tpMk p w := (tpMk_liftT p σ).symm
  set c₀ := ‖(G : 𝕄 ≃ₗ[ℝ] 𝕄) p‖
  have hc₀ : 0 < c₀ := norm_apply_pos G p
  have hGp : (G : 𝕄 ≃ₗ[ℝ] 𝕄) p = c₀ • (p' : 𝕄) := apply_eq_norm_smul_of_smul_eq h
  have hQ : Causal.Flat.minkQ (p : 𝕄) = c₀ ^ 2 * Causal.Flat.minkQ (p' : 𝕄) := by
    rw [← Causal.Flat.lorentz.minkQ_apply G.2 (p : 𝕄), hGp, Causal.Flat.minkQ_smul]
  have hB : Causal.Flat.minkB (p : 𝕄) w =
      c₀ * Causal.Flat.minkB (p' : 𝕄) ((G : 𝕄 ≃ₗ[ℝ] 𝕄) w) := by
    rw [← Causal.Flat.lorentz.minkB_apply G.2 (p : 𝕄) w, hGp, Causal.Flat.minkB_smul_left]
  have hx : tpMove G h σ ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero σ)
  have hproj : (G : 𝕄 ≃ₗ[ℝ] 𝕄) (dsProj p σ) = c₀ ^ 2 • dsProj p' (tpMove G h σ) := by
    rw [hσw, tpMove_mk, dsProj_mk, dsProj_mk, perpLin_apply, perpLin_apply, map_sub, map_smul,
      map_smul, hGp, hQ, hB, smul_sub, smul_smul, smul_smul, smul_smul]
    congr 2; ring
  refine ⟨‖tpMove G h σ‖⁻¹ * (c₀ ^ 2)⁻¹, mul_pos (inv_pos.2 (norm_pos_iff.2 hx))
    (inv_pos.2 (by positivity)), ?_⟩
  rw [coe_linkMove, map_smul, hproj, smul_smul, mul_assoc, inv_mul_cancel₀
    (by positivity : c₀ ^ 2 ≠ 0), mul_one]

/-- **A move `G ∈ SO₀(1,2)` keeps the sign of the chirality** of a space-like direction at a
de Sitter point, `G • p = p′` (the general form of `GX.chirality_smul_linkMove_pos_iff`, which
is the case `p′ = −p`). -/
theorem chirality_linkMove_pos_iff (G : Causal.Flat.lorentz 2) {p p' : HS 2} (h : G • p = p')
    (hp : p ∈ HS.piece 2 .deSitter) {σ : Link p}
    (hσ : 0 < Causal.Flat.minkQ (dsProj p σ)) :
    0 < chirality p' (linkMove G h σ) ↔ 0 < chirality p σ := by
  obtain ⟨k, hk, hτ⟩ := exists_dsProj_linkMove G h σ
  set c₀ := ‖(G : 𝕄 ≃ₗ[ℝ] 𝕄) p‖
  have hc₀ : 0 < c₀ := norm_apply_pos G p
  have hp' : (p' : 𝕄) = c₀⁻¹ • (G : 𝕄 ≃ₗ[ℝ] 𝕄) p := by
    rw [apply_eq_norm_smul_of_smul_eq h, smul_smul, inv_mul_cancel₀ hc₀.ne', one_smul]
  have hT' : Causal.Flat.IsFutureTimelike
      (((G⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Causal.Flat.timeUnit 2)) :=
    (Causal.Flat.lorentz.isFutureTimelike_apply_iff (G⁻¹).2).2 isFutureTimelike_timeUnit
  have hvol : chirality p' (linkMove G h σ) = c₀⁻¹ * k *
      vol3 p (dsProj p σ) (((G⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Causal.Flat.timeUnit 2)) := by
    rw [chirality, hτ, hp', vol3_smul_left, vol3_smul_mid]
    conv_lhs => rw [← lorentz_apply_inv G (Causal.Flat.timeUnit 2)]
    rw [vol3_lorentz, mul_assoc]
  rw [hvol, mul_pos_iff_of_pos_left (mul_pos (inv_pos.2 hc₀) hk)]
  exact ((vol3_pos_iff_of_spacelike hp hσ (minkB_dsProj p σ) isFutureTimelike_timeUnit hT').2).symm

/-- `Γ_p` acts on `ℓ(p)` as the moves fixing `p`. -/
theorem gammaP_smul_eq_linkMove {p : HS 2} (A : GammaP p) (σ : Link p) :
    A • σ = linkMove (A : Causal.Flat.lorentz 2) (gammaP_smul_pt A) σ := by
  have hT : ∀ z : TpHS p, GammaP.tangent A z = tpMove (A : Causal.Flat.lorentz 2)
      (gammaP_smul_pt A) z := fun z => by
    induction z using Submodule.Quotient.induction_on with
    | H w => rfl
  apply Subtype.ext
  rw [coe_linkMove, gammaP_smul_def, coe_linRaySmul, hT]

end Chirality

/-! ## 8. Misner circles split in two by chirality -/

section Misner

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **The developing map of any developing data is, pointwise, a `Γ_p`-translate of any
developing map along a periodic covering.** -/
theorem GammaLinkCircle.IsDevAlong.exists_eq_smul_of_devData {E : ℝ → L}
    (hE : IsPeriodicCover E) {d : ℝ → Link C.pt} (hd : C.IsDevAlong E d) (Δ : C.DevData)
    (s' : ℝ) : ∃ (A : GammaP C.pt) (s : ℝ), Δ.d s' = A • d s := by
  obtain ⟨ψ, -, -, -, hψE⟩ := hE.exists_rel Δ.periodic
  have hEl := Δ.periodic.isCoveringMap.isLocalHomeomorph
  have hcomp : E ∘ ψ = Δ.E := funext fun s => (hψE s).symm
  have hdev : C.IsDevAlong Δ.E (d ∘ ψ) := hcomp ▸ hd.comp_reparam ψ.continuous
  obtain ⟨A, hA, -⟩ := hdev.existsUnique_eq_smul hEl Δ.dev
  exact ⟨A, ψ s', hA s'⟩

/-- `Γ_p` keeps the space-like directions. -/
theorem minkQ_dsProj_gammaP_smul_pos {p : HS 2} (A : GammaP p) {σ : Link p}
    (hσ : 0 < Causal.Flat.minkQ (dsProj p σ)) :
    0 < Causal.Flat.minkQ (dsProj p ((A • σ : Link p) : TpHS p)) := by
  rw [dsProj_smul, Causal.Flat.minkQ_smul, Causal.Flat.lorentz.minkQ_apply
    (A : Causal.Flat.lorentz 2).2]
  have : 0 < ‖GammaP.tangent A σ‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero σ)))
  positivity

/-- **A Misner circle of chirality `b`** (l.876–878, DEC-228 (b)): `p ∈ dS²`, every developed
direction (of every developing data) is space-like (the developed image lies in a space-like
component of `ℓ(p) ∖ (i⁺ ∪ i⁻)`, `GX.GammaLinkCircle.IsLiftedDev.spacelike_degree_zero_misner`),
and its chirality `vol3 (p, π_p σ, e_t)` (`GX.chirality`) is positive iff `b = true`. -/
def GammaLinkCircle.IsMisnerOf (C : GammaLinkCircle L) (b : Bool) : Prop :=
  C.pt ∈ HS.piece 2 .deSitter ∧ ∀ (Δ : C.DevData) (s : ℝ),
    0 < Causal.Flat.minkQ (dsProj C.pt (Δ.d s)) ∧ (0 < chirality C.pt (Δ.d s) ↔ b = true)

/-- **Misner of chirality `b` read on one developing map along a periodic covering.** -/
theorem GammaLinkCircle.isMisnerOf_of_isDevAlong (hp : C.pt ∈ HS.piece 2 .deSitter)
    {E : ℝ → L} (hE : IsPeriodicCover E) {d : ℝ → Link C.pt} (hd : C.IsDevAlong E d)
    (hS : ∀ s, 0 < Causal.Flat.minkQ (dsProj C.pt (d s))) {b : Bool}
    (hb : 0 < chirality C.pt (d 0) ↔ b = true) : C.IsMisnerOf b := by
  have hdc : Continuous d := hd.continuous hE.isCoveringMap.continuous
  have hcst := pos_iff_pos_of_ne_zero ((continuous_chirality C.pt).comp hdc)
    (fun s => chirality_ne_zero hp (hS s))
  refine ⟨hp, fun Δ s' => ?_⟩
  obtain ⟨A, s, hs⟩ := hd.exists_eq_smul_of_devData hE Δ s'
  rw [hs]
  refine ⟨minkQ_dsProj_gammaP_smul_pos A (hS s), ?_⟩
  rw [gammaP_smul_eq_linkMove, chirality_linkMove_pos_iff _ _ hp (hS s), ← hb]
  exact hcst s 0

/-- The chirality of a Misner circle is well defined. -/
theorem GammaLinkCircle.IsMisnerOf.unique {b b' : Bool} (h : C.IsMisnerOf b)
    (h' : C.IsMisnerOf b') : b = b' := by
  obtain ⟨Δ⟩ := C.nonempty_devData
  have h1 := (h.2 Δ 0).2
  have h2 := (h'.2 Δ 0).2
  cases b <;> cases b' <;> simp_all

theorem neg_mem_deSitter {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    -p ∈ HS.piece 2 .deSitter := by
  show 0 < Causal.Flat.minkQ ((-p : HS 2) : 𝕄)
  rw [coe_neg_hs, Causal.Flat.minkQ_neg]
  exact hp

/-- **The antipodal link of a Misner circle is Misner of the opposite chirality**
(`GX.chirality_linkNeg`): the link at `−p̄` of `𝔢(L)`. -/
theorem GammaLinkCircle.IsMisnerOf.antipode {b : Bool} (h : C.IsMisnerOf b) :
    C.antipode.IsMisnerOf (!b) := by
  obtain ⟨Δ⟩ := C.nonempty_devData
  refine C.antipode.isMisnerOf_of_isDevAlong (neg_mem_deSitter h.1) Δ.antipode.periodic
    Δ.antipode.dev (fun s => ?_) ?_
  · show 0 < Causal.Flat.minkQ (dsProj (-C.pt) ((linkNeg C.pt (Δ.d s) : Link (-C.pt)) :
      TpHS (-C.pt)))
    rw [coe_linkNeg, dsProj_tpNeg]
    exact (h.2 Δ s).1
  · show 0 < chirality (-C.pt) (linkNeg C.pt (Δ.d 0)) ↔ _
    rw [chirality_linkNeg]
    have h1 := (h.2 Δ 0).2
    have h0 := chirality_ne_zero h.1 (h.2 Δ 0).1
    cases b
    · simp only [Bool.false_eq_true, iff_false, not_lt] at h1
      simp only [Bool.not_false, iff_true]
      exact neg_pos.2 (lt_of_le_of_ne h1 h0)
    · simp only [iff_true] at h1
      simp only [Bool.not_true, Bool.false_eq_true, iff_false, not_lt]
      linarith

theorem smul_mem_deSitter (G : Causal.Flat.lorentz 2) {p : HS 2}
    (hp : p ∈ HS.piece 2 .deSitter) : G • p ∈ HS.piece 2 .deSitter := by
  show 0 < Causal.Flat.minkQ ((G • p : HS 2) : 𝕄)
  rw [coe_hs_smul, Causal.Flat.minkQ_smul, Causal.Flat.lorentz.minkQ_apply G.2]
  have hQ : 0 < Causal.Flat.minkQ (p : 𝕄) := hp
  have := inv_pos.2 (norm_apply_pos G p)
  positivity

/-- **The chirality is an invariant of moved isomorphisms** (DEC-228 (b)): a circle isomorphic
through a move to a Misner circle of chirality `b` is Misner of chirality `b`. -/
theorem GammaLinkCircle.IsIsoVia.isMisnerOf {B : Causal.Flat.lorentz 2}
    {hB : B • C.pt = C'.pt} {φ : L ≃ₜ L'} (h : C.IsIsoVia C' B hB φ) {b : Bool}
    (hC : C.IsMisnerOf b) : C'.IsMisnerOf b := by
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp' : C'.pt ∈ HS.piece 2 .deSitter := hB ▸ smul_mem_deSitter B hC.1
  have hS : ∀ s, 0 < Causal.Flat.minkQ (dsProj C'.pt ((Δ.move h).d s)) := fun s => by
    obtain ⟨k, hk, hτ⟩ := exists_dsProj_linkMove B hB (Δ.d s)
    show 0 < Causal.Flat.minkQ (dsProj C'.pt ((linkMove B hB (Δ.d s) : Link C'.pt) :
      TpHS C'.pt))
    rw [hτ, Causal.Flat.minkQ_smul, Causal.Flat.lorentz.minkQ_apply B.2]
    have := (hC.2 Δ s).1
    positivity
  refine C'.isMisnerOf_of_isDevAlong hp' (Δ.move h).periodic (Δ.move h).dev hS ?_
  show 0 < chirality C'.pt (linkMove B hB (Δ.d 0)) ↔ _
  rw [chirality_linkMove_pos_iff B hB hC.1 (hC.2 Δ 0).1]
  exact (hC.2 Δ 0).2

theorem GammaLinkCircle.IsMisnerOf.isIsoMoved {C' : GammaLinkCircle L'} {b : Bool}
    (hC : C.IsMisnerOf b) (h : C.IsIsoMoved C') : C'.IsMisnerOf b := by
  obtain ⟨B, hB, φ, hφ⟩ := h
  exact hφ.isMisnerOf hC

/-- **Misner circles of opposite chiralities are not isomorphic through any move.** -/
theorem GammaLinkCircle.IsMisnerOf.not_isIsoMoved {b : Bool} (hC : C.IsMisnerOf b)
    (hC' : C'.IsMisnerOf (!b)) : ¬ C.IsIsoMoved C' := fun h => by
  have := (hC.isIsoMoved h).unique hC'
  cases b <;> simp at this

/-- **A Misner developing map has non-trivial holonomy**: with `ρ = 1` the developing map would
be a periodic local homeomorphism `ℝ → ℓ(p)`, onto the circle `ℓ(p)` (open and compact image),
hence onto its null directions. -/
theorem GammaLinkCircle.DevData.hol_ne_one_of_spacelike (Δ : C.DevData)
    (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hS : ∀ s, 0 < Causal.Flat.minkQ (dsProj C.pt (Δ.d s))) : Δ.hol ≠ 1 := by
  intro h1
  letI := C.atlas
  have hEl := Δ.periodic.isCoveringMap.isLocalHomeomorph
  have hdl : IsLocalHomeomorph Δ.d := by
    letI := pullbackChartedSpace (X := Link C.pt) hEl
    exact ((C.isDevAlong_iff_isGXMorphism hEl).1 Δ.dev).isLocalHomeomorph
  have hper : ∀ s, Δ.d (s + 1) = Δ.d s := fun s => by rw [Δ.d_add_one, h1, one_smul]
  have hrange : range Δ.d = Δ.d '' Icc 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨s, rfl⟩
      obtain ⟨y, hy, hys⟩ := (show Function.Periodic Δ.d 1 from hper).exists_mem_Ico₀ one_pos s
      exact ⟨y, Ico_subset_Icc_self hy, hys.symm⟩
    · exact image_subset_range _ _
  have hcl : IsClosed (range Δ.d) := by
    rw [hrange]; exact (isCompact_Icc.image hdl.continuous).isClosed
  have hop : IsOpen (range Δ.d) := hdl.isOpenMap.isOpen_range
  haveI : ConnectedSpace (Link C.pt) :=
    (linkCover_surjective C.pt (tpHSEquiv C.pt)).connectedSpace
      (isCoveringMap_linkCover C.pt (tpHSEquiv C.pt)).continuous
  have huniv := IsClopen.eq_univ ⟨hcl, hop⟩ (range_nonempty _)
  obtain ⟨n₁, -, h₁, -, -⟩ := exists_two_null hp
  obtain ⟨s, hs⟩ : n₁ ∈ range Δ.d := huniv ▸ trivial
  have := hS s
  rw [hs, h₁] at this
  exact lt_irrefl _ this

/-- **Misner apices of opposite chiralities have non-isomorphic germs** (DEC-228 (b), the
instance of `T-bbs-link-determines`): for Misner circles `L`, `L′` of opposite chiralities, no
HS-isomorphism of a neighbourhood of `p̄` in `𝔢(L)` sends `p̄` to `p̄′` in `𝔢(L′)`. By the apex
reading at de Sitter apices (`apex_reading_deSitter`), such an isomorphism reads as one
`G ∈ SO₀(1,2)`, `G p = p′`, carrying the developed directions of `L` to those of `L′`; `G` keeps
the chirality (`GX.chirality_linkMove_pos_iff`). -/
theorem GammaLinkCircle.IsMisnerOf.not_germIso {b : Bool} (hC : C.IsMisnerOf b)
    (hC' : C'.IsMisnerOf (!b)) (Δ : C.DevData) (Δ' : C'.DevData) :
    haveI := C.nonempty
    haveI := C'.nonempty
    ¬ Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L') := by
  haveI := C.nonempty
  haveI := C'.nonempty
  rintro ⟨φ, hN, hφN, hφ⟩
  have h0 : BiSusp.ht (φ (BiSusp.north L)) = 0 := by rw [hφN]; rfl
  obtain ⟨G, hG, ψ, -, -, -, hψd⟩ := Δ.apex_reading_deSitter Δ' hN hφ h0 hC.1 hC'.1
    (Δ.hol_ne_one_of_spacelike hC.1 fun s => (hC.2 Δ s).1)
  have h1 := (hC'.2 Δ' (ψ 0)).2
  rw [hψd, chirality_linkMove_pos_iff G hG hC.1 (hC.2 Δ 0).1, (hC.2 Δ 0).2] at h1
  cases b <;> simp at h1

/-- **The two apices of the suspension of a Misner circle have non-isomorphic germs**
(`bbsrem:p_p`'s Misner finding, at the level of HS-singularities): for every developing data of a
Misner circle `L`, no HS-isomorphism of a neighbourhood of `p̄` in `𝔢(L)` sends `p̄` to `−p̄`. The
link at `−p̄` is the antipodal circle `L⁻` (`GX.GammaLinkCircle.DevData.isIso_flip`), Misner of
the opposite chirality. -/
theorem GammaLinkCircle.IsMisnerOf.not_germIso_north_south {b : Bool} (hC : C.IsMisnerOf b)
    (Δ : C.DevData) :
    haveI := C.nonempty
    ¬ Δ.suspStructure.GermIso (BiSusp.north L) Δ.suspStructure (BiSusp.south L) := by
  haveI := C.nonempty
  intro h
  have hflip : Δ.suspStructure.GermIso (BiSusp.south L) Δ.antipode.suspStructure
      (BiSusp.north L) :=
    ⟨(BiSusp.flip (S := L)).toOpenPartialHomeomorph, trivial, BiSusp.flip_south, Δ.isIso_flip⟩
  exact hC.not_germIso hC.antipode Δ Δ.antipode (h.trans hflip)

end Misner

/-! ## 4. Main statements -/

section Main

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **Isomorphic links give isomorphic suspensions** (l.850–853, the direction « the link
determines the HS-singular point »): an isomorphism `φ : L ≃ L′` through a move `B` gives, for
every developing data, an HS-isomorphism `𝔢(L) ≅ 𝔢(L′)` of the whole suspensions sending `p̄` to
`p̄′` and `−p̄` to `−p̄′`. -/
theorem GammaLinkCircle.DevData.exists_isIso_of_isIsoVia (Δ : C.DevData) (Δ' : C'.DevData)
    {B : Causal.Flat.lorentz 2} {hB : B • C.pt = C'.pt} {φ : L ≃ₜ L'}
    (h : C.IsIsoVia C' B hB φ) :
    haveI := C.nonempty
    haveI := C'.nonempty
    ∃ F : BiSusp L ≃ₜ BiSusp L', F (BiSusp.north L) = BiSusp.north L' ∧
      F (BiSusp.south L) = BiSusp.south L' ∧
      Δ.suspStructure.IsIso Δ'.suspStructure F.toOpenPartialHomeomorph := by
  haveI := C.nonempty
  haveI := C'.nonempty
  obtain ⟨F, hFN, hFS, hF⟩ := (Δ.move h).exists_isIso_apices Δ'
  refine ⟨(BiSusp.mapHomeo φ).trans F, ?_, ?_, ?_⟩
  · rw [Homeomorph.trans_apply, BiSusp.mapHomeo_north, hFN]
  · rw [Homeomorph.trans_apply, BiSusp.mapHomeo_south, hFS]
  · rw [Homeomorph.trans_toOpenPartialHomeomorph]
    exact (Δ.isIso_mapHomeo_move h).trans hF

/-- **Isomorphic links through a move give HS-isomorphic germs at the apices** (l.850–853, the
direction « the link determines the HS-singular point », proved in full). -/
theorem GammaLinkCircle.DevData.germIso_north_of_isIsoMoved (Δ : C.DevData) (Δ' : C'.DevData)
    (h : C.IsIsoMoved C') :
    haveI := C.nonempty
    haveI := C'.nonempty
    Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L') := by
  haveI := C.nonempty
  haveI := C'.nonempty
  obtain ⟨B, hB, φ, hφ⟩ := h
  obtain ⟨F, hFN, -, hF⟩ := Δ.exists_isIso_of_isIsoVia Δ' hφ
  exact ⟨F.toOpenPartialHomeomorph, trivial, hFN, hF⟩

/-- **The apex germ of a point is that of the apex of its link**: `x ∈ Σ` with a link `L` at the
apex (`GX.SingularHSStructure.IsApexLink`) has the germ of `p̄ ∈ 𝔢(L)`. -/
theorem SingularHSStructure.IsApexLink.germIso {M : Type*} [TopologicalSpace M]
    {A : SingularHSStructure M} {x : M} (hx : A.IsApexLink x C) :
    haveI := C.nonempty
    ∃ Δ : C.DevData, A.GermIso x Δ.suspStructure (BiSusp.north L) := by
  haveI := C.nonempty
  obtain ⟨Δ, φ, hxφ, hφ, h0⟩ := hx
  exact ⟨Δ, φ, hxφ, BiSusp.eq_north_of_ht h0, hφ⟩

/-- **Isomorphic links through a move give HS-isomorphic germs** (l.850–853), for singular
HS-structures: points `x ∈ Σ`, `y ∈ Σ′` whose links at the apices are isomorphic through a move
of `SO₀(1,2)` have HS-isomorphic germs. -/
theorem SingularHSStructure.germIso_of_isIsoMoved {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {A : SingularHSStructure M} {B : SingularHSStructure N} {x : M} {y : N}
    (hx : A.IsApexLink x C) (hy : B.IsApexLink y C') (h : C.IsIsoMoved C') :
    A.GermIso x B y := by
  haveI := C.nonempty
  haveI := C'.nonempty
  obtain ⟨Δ, gx⟩ := hx.germIso
  obtain ⟨Δ', gy⟩ := hy.germIso
  exact (gx.trans (Δ.germIso_north_of_isIsoMoved Δ' h)).trans gy.symm

end Main

/-! ## 9. The instance: Misner circles of both chiralities, and non-isomorphic germs -/

section Instance

/-- **Misner circles of both chiralities exist** (at every `p ∈ dS²`, and at `−p` with the
opposite chirality): the circle of `GX.exists_misner`, of some chirality `b`, and its antipodal
circle `L⁻`, the link at `−p̄` of `𝔢(L)`, of chirality `!b`. -/
theorem exists_isMisnerOf {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (b : Bool), C.pt = p ∧
      C.IsMisnerOf b ∧ C.antipode.IsMisnerOf (!b) := by
  obtain ⟨L, _, C, hCp, θ, E, D, f, -, h, -, -, hS⟩ := exists_misner hp
  have hS' : ∀ s, 0 < Causal.Flat.minkQ (dsProj C.pt ((linkCover C.pt θ ∘ D) s)) := fun s =>
    hS ⟨D s, mem_range_self s, rfl⟩
  have hC : C.IsMisnerOf (decide (0 < chirality C.pt ((linkCover C.pt θ ∘ D) 0))) :=
    C.isMisnerOf_of_isDevAlong (hCp ▸ hp) h.1 h.2.2.2.1 hS' (by simp)
  exact ⟨L, inferInstance, C, _, hCp, hC, hC.antipode⟩

/-- **`T-bbs-link-determines`, the instance** (DEC-228 (b); `bbsrem:p_p`'s finding on l.850–853):
at every `p ∈ dS²` there is a Misner circle `L`, at `p`, such that `L` and its antipodal circle
`L⁻` (the two Misner circles with antipodal arcs, the same lifted holonomy and `i^± = ∅`) are
isomorphic through no move, and, for all developing data, the apices `p̄` of `𝔢(L)` and `p̄` of
`𝔢(L⁻)` have non-isomorphic germs, as have the two apices `p̄` and `−p̄` of `𝔢(L)`. -/
theorem exists_misner_not_germIso {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      ¬ C.IsIsoMoved C.antipode ∧
      (haveI := C.nonempty
        ∀ (Δ : C.DevData) (Δ' : C.antipode.DevData),
          ¬ Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L)) ∧
      (haveI := C.nonempty
        ∀ Δ : C.DevData,
          ¬ Δ.suspStructure.GermIso (BiSusp.north L) Δ.suspStructure (BiSusp.south L)) := by
  obtain ⟨L, _, C, b, hCp, hC, hC'⟩ := exists_isMisnerOf hp
  exact ⟨L, inferInstance, C, hCp, hC.not_isIsoMoved hC', fun Δ Δ' => hC.not_germIso hC' Δ Δ',
    fun Δ => hC.not_germIso_north_south Δ⟩

/-- **The hypotheses of `IsIsoMoved` and of `exists_isIso_of_isIsoVia` are inhabited**: at
`p ∈ dS²`, the regular link `ℓ(p)` and its antipodal circle (through the half-turn
`GX.exists_smul_eq_neg`, `GX.regular_isIsoVia_antipode`), so that the apices of `𝔢(ℓ(p))` and
`𝔢(ℓ(p)⁻)` have isomorphic germs for all developing data. -/
theorem regular_isIsoMoved_antipode {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    (GammaLinkCircle.regular p).IsIsoMoved (GammaLinkCircle.regular p).antipode ∧
      ∀ (Δ : (GammaLinkCircle.regular p).DevData)
        (Δ' : (GammaLinkCircle.regular p).antipode.DevData),
        haveI := (GammaLinkCircle.regular p).nonempty
        Δ.suspStructure.GermIso (BiSusp.north (Link p)) Δ'.suspStructure
          (BiSusp.north (Link p)) := by
  obtain ⟨B, hB⟩ := exists_smul_eq_neg hp
  obtain ⟨φ, hφ⟩ := regular_isIsoVia_antipode p B hB
  have h : (GammaLinkCircle.regular p).IsIsoMoved (GammaLinkCircle.regular p).antipode :=
    ⟨B, hB, φ, hφ⟩
  exact ⟨h, fun Δ Δ' => Δ.germIso_north_of_isIsoMoved Δ' h⟩

end Instance

end GX
