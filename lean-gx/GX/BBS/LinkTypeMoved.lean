import GX.BBS.LinkDeterminesDescent
import GX.BBS.HSRemarkReadings
import GX.BBS.HSClassification
import GX.BBS.FutPastLine

/-!
# The type of a `(Γ_p, ℓ(p))`-circle is invariant under moved isomorphisms

Target `T-bbs-linktype-moved` (`roadmap/roadmap.toml`, kind research, no label; DEC-228 (a) for
moved isomorphisms, DEC-214). Source: the step of `GXScaffold.BBS.SingularLinesTypeOpen` SCOPE (a)
« the invariance of `LinkType` under moved isomorphisms (`IsIsoMoved`), which no file states »,
and `papers/bbs/legacy/labeled/colI_v1.tex` l.785 (« mutually non isomorphic »), l.855–922 (the
types). Imports strict modules only: `GX.BBS.LinkDeterminesDescent` (`IsIsoMoved`, `moveBy`),
`GX.BBS.HSRemarkReadings` (`tangentAlong`, `IsIsoVia.isLiftedDev`), `GX.BBS.HSClassification`
(`LinkType`, `PairType`, `HasType`), `GX.BBS.FutPastLine` (a time-like circle, for the instance).
Nothing is marked: there is no label.

## Main declarations (0 `sorry`)

* **Moves keep the pieces of `ℓ(p)`.** For `B ∈ SO₀(1,2)`, `B • p = p′`, at **every** `p`:
  `GX.linkMove_mem_iPlus_iff_all`, `GX.linkMove_mem_iMinus_iff_all` (`i^±`, at de Sitter and at
  light-like points alike; the strict `GX.linkMove_mem_iPlus_iff` is the de Sitter case of the
  first), `GX.linkMove_mem_tangentDirs_iff` (the two tangent directions of `∂ℍ²±`),
  `GX.minkQ_dsProj_linkMove_pos_iff` (space-like directions), through
  `GX.nullPairing_tpMove` (`B(p′, B w) = ‖B p‖⁻¹ B(p, w)`) and `GX.dsProj_linkMove_eq`.
* **A move keeps the type read on a pair**: `GX.PairType.move`, `PairType p θ D f t →
  PairType p′ (θ ∘ [B]⁻¹) D f t`, every type `t` (the same `D`, the same lifted holonomy `f`, so
  the cone angle, the δ-power and the hyperbolic/parabolic factor are unchanged; the region by
  `HS.region_smul`; the images `i^±`, `i^± ∖ T` and the space-like arc by the lemmas above; the
  sign clauses by `linkMove_mem_iPlus_iff_all`).
* **The invariance.** `GX.GammaLinkCircle.IsIsoVia.hasType`, `…IsIsoVia.linkType_eq` (through a
  given move), **`GX.GammaLinkCircle.IsIsoMoved.linkType_eq`** (`C.IsIsoMoved C′ →
  C′.linkType = C.linkType`), `…IsIsoMoved.hasType_iff`, and the move itself
  `GX.GammaLinkCircle.linkType_moveBy` (`(C.moveBy B).linkType = C.linkType`).
* **Instances** `GX.exists_linkType_moved_instances`: (1) the time-like circle of
  `GX.exists_timelike_line_futpast` (`Q(p₀) < 0`), of type `timelike true a`, and its image under
  the boost `B = HS.boost 0 1 ∈ SO₀(1,2)`, which fixes no time-like point (`B p₀ ≠ p₀`, from
  `HS.boost_fixed_cases`), also of type `timelike true a`; (2) for every `k ≥ 1` and both signs
  `s`, a light-like circle of degree `2k` at the base point `(1, e₀)` of `∂ℍ²₊` (from
  `GX.exists_hasType_listed`) and its image under the boost `HS.boost 1 1`, which moves that point,
  both of type `lightlike true s (2k)`. Each pair is moved-isomorphic (`isIsoVia_moveBy`); the
  type of the image is derived by `IsIsoVia.hasType`, not assumed.

## Hypothesis checklist

| SCOPE (a) step (`SingularLinesTypeOpen`) | here |
|---|---|
| moved isomorphisms (`IsIsoMoved`, DEC-228 (a)) | ✓ carried, `B ∈ SO₀(1,2)` as in the strict definition, nothing added |
| « the type » (every `LinkType`, l.855–922 and `trivialHolonomy`) | ✓ all 13 constructors, `GX.PairType.move` |
| the form for a given move (`IsIsoVia`) and for `moveBy` | ✓ `IsIsoVia.linkType_eq`, `linkType_moveBy` |
| instances (planner: time-like `timelike b θ`; light-like of degree `k ≥ 1`) | ⚠ future time-like circles only (`b = true`) and light-like degrees `2k` only (`k ≥ 1`), which are the instances the strict library supplies (`exists_timelike_line_futpast`, `exists_hasType_listed`). The light-like degree is necessarily even (`HasType.degree_even`) |

## SCOPE (disclosed)

* **(a)** Moves are elements of `SO₀(1,2)` (`Causal.Flat.lorentz 2`, DEC-228 (a)): orthochronous
  (used for `i^±`) of determinant `1` (used for the orientation of `θ ∘ [B]⁻¹`). A time-reversing
  move exchanges `i⁺` and `i⁻` and is not covered (as in `HSRemarkReadings` SCOPE (c)).
* **(b)** This closes the second half of step (2) of `SingularLinesTypeOpen` SCOPE (a) only; its
  tagged `sorry` still needs the descent (1) and the converse of l.850–853.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.IPm`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Moves keep the pieces of `ℓ(p)` -/

section Move

variable {p p' : HS 2} (B : Causal.Flat.lorentz 2)

/-- `B(p′, B w) = ‖B p‖⁻¹ · B(p, w)`, read on `T_p HS²` (and both sides vanish off `∂ℍ²±`). -/
theorem nullPairing_tpMove (h : B • p = p') (z : TpHS p) :
    nullPairing p' (tpMove B h z) = ‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) p‖⁻¹ * nullPairing p z := by
  subst h
  by_cases hp : Causal.Flat.minkQ (p : 𝕄) = 0
  · have hp' : Causal.Flat.minkQ ((B • p : HS 2) : 𝕄) = 0 := by
      rw [coe_hs_smul, Causal.Flat.minkQ_smul, Causal.Flat.lorentz.minkQ_apply B.2, hp, mul_zero]
    induction z using Submodule.Quotient.induction_on with
    | H w =>
      show nullPairing (B • p) (tpMove B rfl (tpMk p w)) = _ * nullPairing p (tpMk p w)
      rw [tpMove_mk, nullPairing_mk _ hp', nullPairing_mk _ hp, coe_hs_smul,
        Causal.Flat.minkB_smul_left, Causal.Flat.lorentz.minkB_apply B.2]
  · have hp' : Causal.Flat.minkQ ((B • p : HS 2) : 𝕄) ≠ 0 := by
      rw [coe_hs_smul, Causal.Flat.minkQ_smul, Causal.Flat.lorentz.minkQ_apply B.2]
      exact mul_ne_zero (pow_ne_zero _ (moveFactor_pos B p).ne') hp
    rw [nullPairing, dif_neg hp', nullPairing, dif_neg hp]
    simp

/-- `nullPairing` of a moved direction: a positive multiple. -/
theorem nullPairing_linkMove (h : B • p = p') (σ : Link p) :
    ∃ c : ℝ, 0 < c ∧ nullPairing p' (linkMove B h σ : TpHS p') = c * nullPairing p σ := by
  refine ⟨‖tpMove B h σ‖⁻¹ * ‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) p‖⁻¹, mul_pos (inv_pos.2 (norm_pos_iff.2
    ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero σ)))) (moveFactor_pos B p), ?_⟩
  rw [coe_linkMove, map_smul, nullPairing_tpMove, smul_eq_mul, mul_assoc]

/-- `π_{p′}` of a moved direction: a positive multiple of `B ∘ π_p`. -/
theorem dsProj_linkMove_eq (h : B • p = p') (σ : Link p) :
    ∃ c : ℝ, 0 < c ∧ dsProj p' (linkMove B h σ : TpHS p') = c • (B : 𝕄 ≃ₗ[ℝ] 𝕄) (dsProj p σ) := by
  refine ⟨‖tpMove B h σ‖⁻¹ * (‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) p‖⁻¹) ^ 2, mul_pos (inv_pos.2 (norm_pos_iff.2
    ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero σ)))) (pow_pos (moveFactor_pos B p) 2),
    ?_⟩
  rw [coe_linkMove, map_smul, dsProj_tpMove, smul_smul]

/-- A move keeps the space-like directions. -/
theorem minkQ_dsProj_linkMove_pos_iff (h : B • p = p') (σ : Link p) :
    0 < Causal.Flat.minkQ (dsProj p' (linkMove B h σ : TpHS p')) ↔
      0 < Causal.Flat.minkQ (dsProj p σ) := by
  obtain ⟨c, hc, e⟩ := dsProj_linkMove_eq B h σ
  rw [e, Causal.Flat.minkQ_smul, Causal.Flat.lorentz.minkQ_apply B.2]
  exact mul_pos_iff_of_pos_left (pow_pos hc 2)

/-- **A move keeps `i⁺`**, at every point. -/
theorem linkMove_mem_iPlus_iff_all (h : B • p = p') (σ : Link p) :
    linkMove B h σ ∈ iPlus p' ↔ σ ∈ iPlus p := by
  have hr : HS.region p' = HS.region p := h ▸ HS.region_smul B p
  obtain ⟨c, hc, e⟩ := nullPairing_linkMove B h σ
  rcases hk : HS.region p with _ | _ | _ | _ | _
  · simp only [iPlus, hr, hk, mem_empty_iff_false]
  · simp only [iPlus, hr, hk, mem_empty_iff_false]
  · exact linkMove_mem_iPlus_iff B (HS.mem_piece_iff_region.2 hk) h σ
  · have hp : p ∈ HS.piece 2 .bdPlus := HS.mem_piece_iff_region.2 hk
    have hp' : p' ∈ HS.piece 2 .bdPlus := HS.mem_piece_iff_region.2 (hr.trans hk)
    simp only [iPlus, hr, hk, lightDomain_hypPlus_eq hp, lightDomain_hypPlus_eq hp',
      mem_setOf_eq, e]
    exact ⟨fun h1 => neg_of_mul_neg_right h1 hc.le, fun h1 => mul_neg_of_pos_of_neg hc h1⟩
  · have hp : p ∈ HS.piece 2 .bdMinus := HS.mem_piece_iff_region.2 hk
    have hp' : p' ∈ HS.piece 2 .bdMinus := HS.mem_piece_iff_region.2 (hr.trans hk)
    simp only [iPlus, hr, hk, lightDomain_deSitter_eq hp.1, lightDomain_deSitter_eq hp'.1,
      mem_setOf_eq, e]
    exact mul_nonneg_iff_of_pos_left hc

/-- **A move keeps `i⁻`**, at every point. -/
theorem linkMove_mem_iMinus_iff_all (h : B • p = p') (σ : Link p) :
    linkMove B h σ ∈ iMinus p' ↔ σ ∈ iMinus p := by
  have hr : HS.region p' = HS.region p := h ▸ HS.region_smul B p
  obtain ⟨c, hc, e⟩ := nullPairing_linkMove B h σ
  rcases hk : HS.region p with _ | _ | _ | _ | _
  · simp only [iMinus, hr, hk, mem_empty_iff_false]
  · simp only [iMinus, hr, hk, mem_empty_iff_false]
  · simp only [iMinus, hr, hk]
    show Causal.Flat.IsFutureTimelike (-dsProj p' (linkMove B h σ : TpHS p')) ↔
      Causal.Flat.IsFutureTimelike (-dsProj p σ)
    obtain ⟨d, hd, e'⟩ := dsProj_linkMove_eq B h σ
    rw [e', ← smul_neg, ← map_neg]
    have key : ∀ v : 𝕄,
        Causal.Flat.IsFutureTimelike (d • v) ↔ Causal.Flat.IsFutureTimelike v := by
      intro v
      simp only [Causal.Flat.IsFutureTimelike, Prod.smul_fst, smul_eq_mul, Causal.Flat.minkQ_smul]
      exact ⟨fun ⟨a, b⟩ => ⟨pos_of_mul_pos_right a hd.le, neg_of_mul_neg_right b (by positivity)⟩,
        fun ⟨a, b⟩ => ⟨mul_pos hd a, mul_neg_of_pos_of_neg (by positivity) b⟩⟩
    rw [key, Causal.Flat.lorentz.isFutureTimelike_apply_iff B.2]
  · have hp : p ∈ HS.piece 2 .bdPlus := HS.mem_piece_iff_region.2 hk
    have hp' : p' ∈ HS.piece 2 .bdPlus := HS.mem_piece_iff_region.2 (hr.trans hk)
    simp only [iMinus, hr, hk, lightDomain_deSitter_eq hp.1, lightDomain_deSitter_eq hp'.1,
      mem_setOf_eq, e]
    exact mul_nonneg_iff_of_pos_left hc
  · have hp : p ∈ HS.piece 2 .bdMinus := HS.mem_piece_iff_region.2 hk
    have hp' : p' ∈ HS.piece 2 .bdMinus := HS.mem_piece_iff_region.2 (hr.trans hk)
    simp only [iMinus, hr, hk, lightDomain_hypMinus_eq hp, lightDomain_hypMinus_eq hp',
      mem_setOf_eq, e]
    exact ⟨fun h1 => neg_of_mul_neg_right h1 hc.le, fun h1 => mul_neg_of_pos_of_neg hc h1⟩

/-- **A move keeps the tangent directions of `∂ℍ²±`.** -/
theorem linkMove_mem_tangentDirs_iff (h : B • p = p') (σ : Link p) :
    linkMove B h σ ∈ tangentDirs p' ↔ σ ∈ tangentDirs p := by
  obtain ⟨c, hc, e⟩ := nullPairing_linkMove B h σ
  simp only [tangentDirs, mem_setOf_eq, e, mul_eq_zero, hc.ne', false_or]

end Move

/-! ## 2. A move keeps the type read on a lifted developing pair -/

/-- **A move keeps the type read on a pair**: `(θ, D, f)` at `p` and `(θ ∘ [B]⁻¹, D, f)` at
`p′ = B • p` read the same type. -/
theorem PairType.move (B : Causal.Flat.lorentz 2) {p p' : HS 2} (h : B • p = p')
    {θ : TpHS p ≃ₗ[ℝ] ℂ} {D : ℝ → ℝ} {f : GTilde} {t : LinkType} (ht : PairType p θ D f t) :
    PairType p' (tangentAlong B h θ) D f t := by
  have hr : HS.region p' = HS.region p := h ▸ HS.region_smul B p
  have hcov : ∀ s, linkCover p' (tangentAlong B h θ) s = linkMove B h (linkCover p θ s) :=
    fun s => (linkMove_linkCover_along B h θ s).symm
  have himg : linkCover p' (tangentAlong B h θ) '' range D =
      linkMove B h '' (linkCover p θ '' range D) := by
    rw [image_image]
    simp only [hcov]
  have hset : ∀ (S : Set (Link p)) (T : Set (Link p')), (∀ σ, linkMove B h σ ∈ T ↔ σ ∈ S) →
      linkMove B h '' S = T := by
    intro S T H
    ext τ
    refine ⟨?_, fun hτ => ⟨(linkMove B h).symm τ, (H _).1 (by simpa using hτ), by simp⟩⟩
    rintro ⟨σ, hσ, rfl⟩
    exact (H σ).2 hσ
  have hP := linkMove_mem_iPlus_iff_all B h
  have hM := linkMove_mem_iMinus_iff_all B h
  have hT := linkMove_mem_tangentDirs_iff B h
  have hMT : ∀ σ, linkMove B h σ ∈ iMinus p' \ tangentDirs p' ↔ σ ∈ iMinus p \ tangentDirs p :=
    fun σ => by simp only [Set.mem_sdiff, hM, hT]
  have hPT : ∀ σ, linkMove B h σ ∈ iPlus p' \ tangentDirs p' ↔ σ ∈ iPlus p \ tangentDirs p :=
    fun σ => by simp only [Set.mem_sdiff, hP, hT]
  rcases t with ⟨b, a⟩ | _ | _ | _ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _, k⟩ | ⟨b, _ | _, k⟩ | k <;>
    dsimp only [PairType] at ht ⊢
  · exact ⟨hr.trans ht.1, ht.2⟩
  · exact ⟨hr.trans ht.1, ht.2.1, ht.2.2.1, by rw [himg, ht.2.2.2]; exact hset _ _ hP⟩
  · exact ⟨hr.trans ht.1, ht.2.1, ht.2.2.1, by rw [himg, ht.2.2.2]; exact hset _ _ hM⟩
  · refine ⟨hr.trans ht.1, ht.2.1, ht.2.2.1, ?_⟩
    rw [himg]
    rintro _ ⟨σ, hσ, rfl⟩
    exact (minkQ_dsProj_linkMove_pos_iff B h σ).2 (ht.2.2.2 hσ)
  · exact ⟨hr.trans ht.1, ht.2.1, ht.2.2.1, by rw [himg, ht.2.2.2]; exact hset _ _ hM⟩
  · exact ⟨hr.trans ht.1, ht.2.1, ht.2.2.1, by rw [himg, ht.2.2.2]; exact hset _ _ hP⟩
  · exact ⟨hr.trans ht.1, ht.2.1, ht.2.2.1, by rw [himg, ht.2.2.2]; exact hset _ _ hPT⟩
  · exact ⟨hr.trans ht.1, ht.2.1, ht.2.2.1, by rw [himg, ht.2.2.2]; exact hset _ _ hMT⟩
  · obtain ⟨h1, hk, g, hg, hgh, hfg, hs⟩ := ht
    exact ⟨hr.trans h1, hk, g, hg, hgh, hfg, fun s hs' =>
      hs s ((hP _).1 (by rwa [← hcov]))⟩
  · obtain ⟨h1, hk, g, hg, hgh, hfg, hs⟩ := ht
    exact ⟨hr.trans h1, hk, g, hg, hgh, hfg, fun s hs' =>
      hs s ((hP _).1 (by rwa [← hcov]))⟩
  · exact ⟨hr.trans ht.1, ht.2⟩
  · exact ⟨hr.trans ht.1, ht.2⟩
  · exact ⟨by rw [hr]; exact ht.1, by rw [hr]; exact ht.2.1, ht.2.2⟩

/-! ## 3. The invariance -/

section Invariance

variable {L L' : Type*} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **The type is invariant under an isomorphism through a move `B`.** -/
theorem GammaLinkCircle.IsIsoVia.hasType {B : Causal.Flat.lorentz 2} {h : B • C.pt = C'.pt}
    {φ : L ≃ₜ L'} (hφ : C.IsIsoVia C' B h φ) {t : LinkType} (ht : C.HasType t) : C'.HasType t := by
  obtain ⟨θ, hθ, E, D, f, h0, hp⟩ := ht
  exact ⟨tangentAlong B h θ, isOrientedTangent_tangentAlong B h hθ, φ ∘ E, D, f,
    hφ.isLiftedDev h0, PairType.move B h hp⟩

theorem GammaLinkCircle.IsIsoVia.linkType_eq {B : Causal.Flat.lorentz 2} {h : B • C.pt = C'.pt}
    {φ : L ≃ₜ L'} (hφ : C.IsIsoVia C' B h φ) : C'.linkType = C.linkType := by
  exact GammaLinkCircle.hasType_iff.1 (hφ.hasType C.hasType_linkType)

/-- **`T-bbs-linktype-moved`: moved-isomorphic circles have the same type.** -/
theorem GammaLinkCircle.IsIsoMoved.linkType_eq (hC : C.IsIsoMoved C') :
    C'.linkType = C.linkType := by
  obtain ⟨B, h, φ, hφ⟩ := hC
  exact hφ.linkType_eq

theorem GammaLinkCircle.IsIsoMoved.hasType_iff (hC : C.IsIsoMoved C') {t : LinkType} :
    C'.HasType t ↔ C.HasType t := by
  rw [GammaLinkCircle.hasType_iff, GammaLinkCircle.hasType_iff, hC.linkType_eq]

/-- **The image of a circle under a move has its type.** -/
theorem GammaLinkCircle.linkType_moveBy (C : GammaLinkCircle L) (B : Causal.Flat.lorentz 2) :
    (C.moveBy B).linkType = C.linkType := by
  exact (C.isIsoVia_moveBy B).linkType_eq

end Invariance

/-! ## 4. Instances -/

/-- **The instances**: a time-like circle and its image under the boost `HS.boost 0 1`, which
moves its point, both of type `timelike true a`; for every `k ≥ 1` and every sign `s`, a
light-like circle of degree `2k` at the base point of `∂ℍ²₊` and its image under the boost
`HS.boost 1 1`, which moves that point, both of type `lightlike true s (2k)`. -/
theorem exists_linkType_moved_instances :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (a : ℝ)
        (B : Causal.Flat.lorentz 2),
      B • C.pt ≠ C.pt ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧
        C.HasType (.timelike true a) ∧ (C.moveBy B).HasType (.timelike true a) ∧
        C.IsIsoMoved (C.moveBy B)) ∧
    ∀ (s : Bool) (k : ℕ), 1 ≤ k →
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (B : Causal.Flat.lorentz 2),
        B • C.pt ≠ C.pt ∧ HS.region C.pt = .bdPlus ∧
          C.HasType (.lightlike true s (2 * k)) ∧
          (C.moveBy B).HasType (.lightlike true s (2 * k)) ∧ C.IsIsoMoved (C.moveBy B) := by
  refine ⟨?_, fun s k hk => ?_⟩
  · obtain ⟨L, _, C, -, a, ht, hp, -⟩ := exists_timelike_line_futpast
    set B : Causal.Flat.lorentz 2 := HS.boost (d := 2) 0 1
    refine ⟨L, inferInstance, C, a, B, fun hfix => ?_, hp, ht, (C.isIsoVia_moveBy B).hasType ht,
      ⟨B, rfl, Homeomorph.refl L, C.isIsoVia_moveBy B⟩⟩
    obtain ⟨h1, h2⟩ := HS.boost_fixed_cases one_ne_zero hfix
    rw [minkQ_two] at hp
    by_cases hq : ((C.pt : HS 2) : 𝕄).2 1 = 0
    · rcases h2 hq with e | e
      · have : ((C.pt : HS 2) : 𝕄).1 = -((C.pt : HS 2) : 𝕄).2 0 := by linarith
        rw [this, hq] at hp
        nlinarith
      · have : ((C.pt : HS 2) : 𝕄).1 = ((C.pt : HS 2) : 𝕄).2 0 := by linarith
        rw [this, hq] at hp
        nlinarith
    · obtain ⟨e1, e2⟩ := h1 hq
      rw [e1, e2] at hp
      nlinarith [sq_nonneg (((C.pt : HS 2) : 𝕄).2 1)]
  · set p : HS 2 := HS.base (d := 2) (by norm_num) .bdPlus
    have hr : HS.region p = .bdPlus := HS.region_eq_of_mem (HS.base_mem _ _)
    obtain ⟨L, _, C, hCp, ht⟩ := exists_hasType_listed.2 true p hr s k hk
    set B : Causal.Flat.lorentz 2 := HS.boost (d := 2) 1 1
    refine ⟨L, inferInstance, C, B, fun hfix => ?_, hCp ▸ hr, ht,
      (C.isIsoVia_moveBy B).hasType ht, ⟨B, rfl, Homeomorph.refl L, C.isIsoVia_moveBy B⟩⟩
    rw [hCp] at hfix
    have e := congrArg (fun q : HS 2 => (q : 𝕄).2 1) hfix
    simp only [coe_hs_smul] at e
    simp [B, p, HS.boost_apply, HS.base, HS.nullPt, Causal.Flat.nullVec, HS.axisPt] at e
    exact (lt_max_of_lt_left (abs_pos.2 (Real.cosh_pos 1).ne') : (0 : ℝ) < _).ne' e

end GX
