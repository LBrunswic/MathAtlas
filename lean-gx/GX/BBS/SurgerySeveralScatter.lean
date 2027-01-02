import GX.BBS.SurgerySeveralExchange
import GX.BBS.SurgeryAnyCollision

/-!
# All the scatterings with one past, and what an isometry between two of them says

Research target `T-gx-surgery-several-particles` (`roadmap/roadmap.toml`), third file of four, for `thm:freedom` of `lectures/particles/13-anti-de-sitter.tex`. No ledger label is claimed. 0 `sorry`.

> If `ψ` extends to an isometry from `M_Σ` to `M_Σ'`, there is an isomorphism from `Σ` to `Σ'` which is the identity on `D₋`. (`thm:freedom` (2))

## Main declarations (namespace `GX.SurgerySeveral`)

* `exists_exchange`: every point of a particle of angle `θ` has a tube in which both cones can be exchanged, for every `Σ` of angle `θ`. `IsExchange.exists_attached_before`: the spacetime which is not after the collision has a place for `e(Σ)`.
* `IsTransfer.exists_place`, **one place for all**: if a spacetime has the place of `e(Σ')`, it has the place of every `e(Σ)` whose surface of directions agrees with `Σ'` off a part of the future disc. So the past disc decides of the place, and not the outgoing particles.
* `IsScattering`, **a scattering with a given past**: `N` is a spacetime with a Cauchy surface `Y₀` and rays `R x` which arrive, for `x` in the past disc `H₁`. `X` has one collision `p₀`; what is not after `p₀` is exactly `N`; `Y₀` is a Cauchy surface of `X`; the directions at `p₀` are the discs `H₁` and `H₂` glued by `h`; and the ray of `x ∈ H₁` is that of `N`.
  `exists_scattering`: one for every future disc of the same angle and every gluing.
* `scattering_of_common`, `scattering_of_isometry`, **the freedom**: two scatterings with the same `N`, `Y₀`, `R`, in one Hausdorff spacetime, by embeddings which agree near `Y₀`. Then they agree on `N`, the collisions are one point, and `h' = u ∘ h` for an isometry `u` of the future disc. `gluing_eq_of_scattering`: with the names of the outgoing particles and a rigid future disc, `h = h'`.
* `iso_of_embedding`, `gluing_eq_of_embedding`, **any isometry**: an isometry, with no condition near an initial surface, sends the collision to the collision and gives an isomorphism of the surfaces of directions. If both discs are rigid and the names are kept, or known from the angles (`KeepsNames`), then `h = h'`.
* `ThreeParticles`, `isInteraction_of_collision`: with three particles, at least one on each side, the vertex is a collision.

## The proof

*The place.* The surfaces of directions of `Σ` and `Σ'` agree off compact parts of the future discs (`GX.SurgeryAnyCollision.exists_half_iso`), so a part of `e(Σ)` off the future cone is isometric to one of `e(Σ')` (`GX.SurgeryAnyCollision.exists_factor_of_iso`). A point of the closed future cone of `e(Σ)` goes to a point of that of `e(Σ')`, which is in the spacetime `X'` and not in `N`; `X'` is
Hausdorff, so nothing of `N` is a limit there: this is the closure condition of a place.
*The freedom.* As in `GX.SurgeryAnyCollision.exists_iso_of_common`.

## Hypothesis checklist

| the target | here |
|---|---|
| « the same exchanged surface » | ✓ the same `N`, `Y₀`, `R` in both scatterings |
| « near which the isometry is the identity » | ✓ it commutes with the two inclusions of `N` on an open set which contains `Y₀` |
| « a fixed past disc » | ✓ `IsScattering.past`: the rays of `H₁` are the same rays of `N` |
| « a fixed rigid future disc » | ✓ `GX.ScatterGlue.IsRigid` |

## SCOPE (disclosed)

* **(a)** That a disc of two particles is rigid is `GX.ScatterPair.isRigid_two`. For three particles or more it is not proved, and it is a hypothesis.
* **(b)** What is added after the collision has no fixed size; so two scatterings with the same gluing need not be isometric, and « isometry » is « isometric embedding of one into the other ».

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. `exists_scattering` follows `GX.SurgeryAnyCollision.exists_breaking` and `exists_universe`, `scattering_of_common` follows `exists_iso_of_common` and `gluing_of_common`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped NNReal
open GX.SphHemiCone GX.SurgeryKey GX.AdSCover GX.SurgeryExample GX.SurgerySlice GX.SliceFlat
open GX.SingularChartStructure GX.CylindricalRetract GX.CauchySmoothing GX.CollisionGlue GX.CollisionCauchy GX.ConeValue GX.InextensibleCurves
open GX.ConeSlice GX.ConeSliceSmooth GX.AnnulusCollar GX.SmoothGraph GX.RadialGraph GX.SurgeryAnyCollision
open GX.AnnulusNormalForm (leafSign leafSign_sq)

namespace GX.SurgerySeveral

universe u v

local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The place of another `e(Σ)` with the same past disc -/

section Transfer

open GX.InteractionExtension
open GX.AnnulusIso (IsRegularSphere)

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'} {ω : S → 𝕄} {ω' : S' → 𝕄} {θ θ' : ℝ} {β β' : Set Bool}
  {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} {V : Susp S → 𝕄} {J' : OpenPartialHomeomorph (Susp S') (ParticleSpace θ')} {V' : Susp S' → 𝕄} {ψ : OpenPartialHomeomorph S S'} {D : Set S} {ρ : S → ℝ≥0}

/-- A causal vector is in the closed cone. -/
theorem rd_le_of_nonpos {v : 𝕄} (hQ : Causal.Flat.minkQ v ≤ 0) : rd v ≤ |tm v| := by
  have hQ' : Causal.Flat.minkQ v = -v.1 ^ 2 + ‖v.2‖ ^ 2 := rfl
  by_cases h : v.1 = 0
  · have h1 : ‖v.2‖ ^ 2 ≤ 0 := by rw [hQ', h] at hQ; linarith
    have h2 : v = 0 := Prod.ext h (norm_eq_zero.1 (by nlinarith [norm_nonneg v.2]))
    rw [h2, rd_zero, tm_zero, abs_zero]
  have hc : Continuous fun ε : ℝ => ((v.1 + v.1 * ε, v.2) : 𝕄) := by fun_prop
  have h1 : Tendsto (fun ε : ℝ => rd ((v.1 + v.1 * ε, v.2) : 𝕄)) (𝓝[>] 0) (𝓝 (rd v)) := by
    have := ((continuous_rd.comp hc).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun ε : ℝ => |tm ((v.1 + v.1 * ε, v.2) : 𝕄)|) (𝓝[>] 0) (𝓝 |tm v|) := by
    have := (((continuous_tm.comp hc).abs).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Function.comp_def] using this
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  refine ((rd_lt_abs_tm_iff _).2 ?_).le
  show -(v.1 + v.1 * ε) ^ 2 + ‖v.2‖ ^ 2 < 0
  have h3 : 0 < v.1 ^ 2 * ε := mul_pos (by positivity) hε
  nlinarith [mul_pos h3 hε]

/-- **In the tube of a model the closed future cone is that of the vertex**: the directions in the closed future disc. -/
theorem after_iff [hθ0 : Fact (0 < θ)] (h : IsModel B ω β J V) {z : Susp S} (hz : |tm (V z)| < Real.pi / 2) : rd (V z) ≤ tm (V z) ↔ z ∈ (Susp.O : Set (Susp S)) ∨ z.dir ∈ B.causPart true := by
  rcases eq_zero_or_pos z.r with h0 | h0
  · refine iff_of_true ?_ (Or.inl h0)
    rw [h.vertex (show z ∈ (Susp.O : Set (Susp S)) from h0), tm_zero, rd_zero]
  obtain ⟨v, hv⟩ := LiftedSingularHSStructure.exists_isRad (B := B) (ω := ω) h0
  constructor
  · intro hc
    right
    have hfut := isFutureCausal_of_rd_le hc (abs_lt.1 hz).2
    have hQ : Causal.Flat.minkQ v ≤ 0 := by rw [← B.valQ_eq hv, ← h.quad]; exact hfut.2
    rcases minkQ_pos_or_isFutureCausal_or_neg v with h3 | h3 | h3
    · exact absurd hQ (not_le.2 h3)
    · exact (hv.causCone_iff h.rays true).1 h3
    · have h4 := h.sign false z (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨h0, (hv.causCone_iff h.rays false).1 h3⟩)
      have h5 := hfut.1
      rw [leafSign_false] at h4; linarith
  · rintro (h1 | h1)
    · exact absurd (show z.r = 0 from h1) h0.ne'
    have h4 := h.sign true z (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨h0, h1⟩)
    rw [leafSign_true, one_mul] at h4
    have h5 : 0 < tm (V z) := (tm_pos_iff _).2 h4
    have h6 : CausCone true v := (hv.causCone_iff h.rays true).2 h1
    have h7 : Causal.Flat.minkQ (V z) ≤ 0 := by rw [h.quad, B.valQ_eq hv]; exact h6.2
    have h8 := rd_le_of_nonpos h7
    rwa [abs_of_pos h5] at h8

/-- The same for the closed past cone, off the vertex. -/
theorem before_iff [hθ0 : Fact (0 < θ)] (h : IsModel B ω β J V) {z : Susp S} (hz : |tm (V z)| < Real.pi / 2) (h0 : 0 < z.r) : (rd (V z) ≤ -tm (V z) ∧ tm (V z) < 0) ↔ z.dir ∈ B.causPart false := by
  obtain ⟨v, hv⟩ := LiftedSingularHSStructure.exists_isRad (B := B) (ω := ω) h0
  constructor
  · rintro ⟨hc, hlt⟩
    have h1 : Causal.Flat.minkQ (V z) ≤ 0 := by rw [← Causal.Flat.minkQ_neg]; exact (isFutureCausal_neg_of_rd_le hc (by linarith [(abs_lt.1 hz).1])).2
    have hQ : Causal.Flat.minkQ v ≤ 0 := by rw [← B.valQ_eq hv, ← h.quad]; exact h1
    rcases minkQ_pos_or_isFutureCausal_or_neg v with h3 | h3 | h3
    · exact absurd hQ (not_le.2 h3)
    · have h4 := h.sign true z (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨h0, (hv.causCone_iff h.rays true).1 h3⟩)
      rw [leafSign_true, one_mul] at h4
      exact absurd ((tm_pos_iff _).2 h4) (not_lt.2 hlt.le)
    · exact (hv.causCone_iff h.rays false).1 h3
  · intro h1
    have h4 := h.sign false z (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨h0, h1⟩)
    rw [leafSign_false, neg_one_mul, neg_pos] at h4
    have h5 : tm (V z) < 0 := (tm_neg_iff _).2 h4
    have h6 : CausCone false v := (hv.causCone_iff h.rays false).2 h1
    have h7 : Causal.Flat.minkQ (V z) ≤ 0 := by rw [h.quad, B.valQ_eq hv, ← Causal.Flat.minkQ_neg]; exact h6.2
    have h8 := rd_le_of_nonpos h7
    rw [abs_of_neg h5] at h8
    exact ⟨h8, h5⟩

/-- The closed cones are kept by an isomorphism whose factor reads the lifts. -/
theorem causPart_iff_of_lift (hω : B.IsRayDir ω) (hω' : B'.IsRayDir ω') (hψ : B.toSingular.IsIso B'.toSingular ψ) (hs : ∀ y ∈ B.sing, quad B ω y < 0) {y : S} (hy : y ∈ ψ.source) (r2 : ∀ y, 0 < ρ y)
    (r4 : ∀ a ∈ B.atlas, y ∈ a.chart.source → ∀ b ∈ B'.atlas, ψ y ∈ b.chart.source → ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y' in 𝓝 y, ((ρ y' : ℝ≥0) : ℝ) • b.lift (ψ y') = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y')) (b : Bool) :
    ψ y ∈ B'.causPart b ↔ y ∈ B.causPart b := by
  by_cases hq : quad B ω y < 0
  · have hq' : quad B' ω' (ψ y) < 0 := by
      obtain ⟨c, hc⟩ := (quad_neg_iff hω y).1 hq
      exact (quad_neg_iff hω' _).2 ⟨c, (ScatterGlue.hypPart_iff hψ hy c).2 hc⟩
    exact ⟨fun h => Or.inl ((ScatterGlue.hypPart_iff hψ hy b).1 (mem_hypPart_of_causPart hω' h hq')), fun h => Or.inl ((ScatterGlue.hypPart_iff hψ hy b).2 (mem_hypPart_of_causPart hω h hq))⟩
  have hys : y ∉ B.sing := fun h => hq (hs y h)
  obtain ⟨a, ha, hya⟩ := LiftedSingularHSStructure.exists_atlas_of_notMem_sing hys
  obtain ⟨c, hc, hyc⟩ := LiftedSingularHSStructure.exists_atlas_of_notMem_sing (B := B') (σ := ψ y) fun h => hys ((hψ.1 y hy).1 h)
  obtain ⟨g, hg⟩ := r4 a ha hya c hc hyc
  rw [← LiftedSingularHSStructure.IsDir.causCone_iff hω (Or.inr ⟨a, ha, hya, rfl⟩) b, ← LiftedSingularHSStructure.IsDir.causCone_iff hω' (Or.inr ⟨c, hc, hyc, rfl⟩) b,
    ← LiftedSingularHSStructure.causCone_lorentz (b := b) g (v := a.lift y), ← hg.self_of_nhds, causCone_smul (NNReal.coe_pos.2 (r2 y))]

/-- **An isomorphism of surfaces of directions off a compact part of the future disc**, and its suspension. -/
structure IsTransfer (B : LiftedSingularHSStructure S) (B' : LiftedSingularHSStructure S') (ψ : OpenPartialHomeomorph S S') (D : Set S) (ρ : S → ℝ≥0) (Ξ : OpenPartialHomeomorph (Susp S) (Susp S')) : Prop where
  isOpen : IsOpen D
  off : ∀ y, y ∉ D → y ∈ B.toSingular.hypPart true
  cont : Continuous ρ
  pos : ∀ y, 0 < ρ y
  iso : (B.kSuspStructure (-1)).IsIso (B'.kSuspStructure (-1)) Ξ
  source : Ξ.source = suspCone D
  form : ∀ z, Ξ z = Susp.mk (ψ z.dir, ρ z.dir * z.r)
  caus : ∀ y ∈ D, ψ y ∈ B'.causPart true ↔ y ∈ B.causPart true

theorem exists_transfer [CompactSpace S] [T2Space S'] (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hB' : IsLiftedSingularHSSurface S' B') (hψ : B.toSingular.IsIso B'.toSingular ψ)
    (hout : ∀ y, y ∉ ψ.source → y ∈ B.toSingular.hypPart true) : ∃ (D : Set S) (ρ : S → ℝ≥0) (Ξ : OpenPartialHomeomorph (Susp S) (Susp S')), IsTransfer B B' ψ D ρ Ξ := by
  haveI : T2Space S := hB.1.t2Space
  obtain ⟨ω, hω⟩ := LiftedSingularHSStructure.exists_isRayDir hB
  obtain ⟨ω', hω'⟩ := LiftedSingularHSStructure.exists_isRayDir hB'
  obtain ⟨D, hD, hKD, hDψ⟩ := normal_exists_closure_subset (B.toSingular.isOpen_hypPart true).isClosed_compl ψ.open_source fun y hy => by
    by_contra hn
    exact hy (hout y hn)
  have hDs : D ⊆ ψ.source := subset_closure.trans hDψ
  have hsn : ∀ y ∈ B.sing, quad B ω y < 0 := fun y hy => by
    obtain ⟨b, hb⟩ := hA.timelike y hy
    exact (quad_neg_iff hω y).2 ⟨b, Or.inr hb⟩
  obtain ⟨ρ, r1, r2, -, r4⟩ := exists_factor_of_iso hB hB' hω hω' hψ hsn (fun y hy => (quad_neg_iff hω y).2 ⟨true, hout y hy⟩) hD hDψ
  have hψDs : (ψ.restrOpen D hD).source = D := by rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_eq_right.2 hDs
  refine ⟨D, ρ, suspPH (ψ.restrOpen D hD) r1 r2, hD, fun y hy => by_contra fun h => hy (hKD h), r1, r2, isIso_suspPH (ψ := ψ.restrOpen D hD) r1 r2 (-1) (fun y hy => hψ.1 y (hDs (hψDs.subset hy))) (fun y hy => r4 y (hψDs.subset hy)), ?_, fun z => rfl,
    fun y hy => causPart_iff_of_lift hω hω' hψ hsn (hDs hy) r2 (r4 y hy) true⟩
  show suspCone (ψ.restrOpen D hD).source = _
  rw [hψDs]

end Transfer

section Place

open GX.InteractionExtension

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'} {ω : S → 𝕄} {ω' : S' → 𝕄} {θ θ' : ℝ} [hθ0 : Fact (0 < θ)] [hθ0' : Fact (0 < θ')] {β β' : Set Bool}
  {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} {V : Susp S → 𝕄} {J' : OpenPartialHomeomorph (Susp S') (ParticleSpace θ')} {V' : Susp S' → 𝕄} {ψ : OpenPartialHomeomorph S S'} {D : Set S} {ρ : S → ℝ≥0}
  {Ξ : OpenPartialHomeomorph (Susp S) (Susp S')} {N : Type u} [TopologicalSpace N] {A : SingularKStructure (-1) N} {Φ' : OpenPartialHomeomorph (Susp S') N} {X : Type v} [TopologicalSpace X] {Ax : SingularKStructure (-1) X}
  {i : N → X} {K : OpenPartialHomeomorph (Susp S') X} {p₀ : X} {r₀ δ : ℝ}

/-- Near the vertex the suspension goes to the vertex. -/
theorem IsTransfer.tendsto_V [CompactSpace S] [CompactSpace S'] (t : IsTransfer B B' ψ D ρ Ξ) (h' : IsModel B' ω' β' J' V') {z : Susp S} (hz : z ∈ (Susp.O : Set (Susp S))) : Tendsto (fun z => V' (Ξ z)) (𝓝 z) (𝓝 0) := by
  obtain ⟨W, hW, -, hVW⟩ := h'.hom
  obtain ⟨Q, hQ⟩ := (isCompact_range hW).isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := (isCompact_range t.cont).bddAbove
  have h1 : ∀ z, V' (Ξ z) = ((ρ z.dir : ℝ) * z.r) • W (ψ z.dir) := fun z => by
    rw [t.form]
    rcases eq_zero_or_pos z.r with h0 | h0
    · rw [h'.vertex (show (Susp.mk (ψ z.dir, ρ z.dir * z.r) : Susp S').r = 0 by show ρ z.dir * z.r = 0; rw [h0, mul_zero]), h0, NNReal.coe_zero, mul_zero, zero_smul]
    · rw [hVW, Susp.dir_mk_of_pos (mul_pos (t.pos _) h0)]; rfl
  have h2 : Tendsto (fun z : Susp S => ((R : ℝ) * z.r) * Q) (𝓝 z) (𝓝 0) := by
    have : Tendsto (fun z : Susp S => ((R : ℝ) * z.r) * Q) (𝓝 z) (𝓝 (((R : ℝ) * z.r) * Q)) := (((NNReal.continuous_coe.comp Susp.continuous_r).const_mul (R : ℝ)).mul_const Q).tendsto z
    rwa [show z.r = 0 from hz, NNReal.coe_zero, mul_zero, zero_mul] at this
  refine squeeze_zero_norm (fun z => ?_) h2
  rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h3 : ρ z.dir ≤ R := hR (mem_range_self _)
  have h4 := hQ _ (mem_range_self (ψ z.dir))
  have h5 : (ρ z.dir : ℝ) ≤ R := NNReal.coe_le_coe.2 h3
  exact mul_le_mul (mul_le_mul_of_nonneg_right h5 (NNReal.coe_nonneg _)) h4 (norm_nonneg _) (by positivity)

/-- A small tube goes in the tube. -/
theorem IsTransfer.exists_small [CompactSpace S] [CompactSpace S'] [Nonempty S] (t : IsTransfer B B' ψ D ρ Ξ) (h : IsModel B ω β J V) (h' : IsModel B' ω' β' J' V') (hr₀ : 0 < r₀) :
    ∃ δ₁ > 0, ∀ z, |tm (V z)| ≤ δ₁ → rd (V z) ≤ δ₁ → Ξ z ∈ tube V' r₀ r₀ := by
  have hO : Susp.mk (Classical.arbitrary S, 0) ∈ (Susp.O : Set (Susp S)) := rfl
  have h1 : IsOpen {v : 𝕄 | |tm v| < r₀ ∧ rd v < r₀} := (isOpen_lt continuous_tm.abs continuous_const).inter (isOpen_lt continuous_rd continuous_const)
  have h2 := (t.tendsto_V h' hO).eventually (h1.mem_nhds (show |tm (0 : 𝕄)| < r₀ ∧ rd (0 : 𝕄) < r₀ by rw [tm_zero, rd_zero, abs_zero]; exact ⟨hr₀, hr₀⟩))
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 h2
  obtain ⟨ε, hε, h3⟩ := h.exists_tube_subset hUo hO hxU
  exact ⟨ε, hε, fun z k1 k2 => hU (h3 z k1 k2)⟩

/-- **A point of the closed future cone is not a limit of the glued part**, or its limits are not in `N`. -/
theorem IsTransfer.limit [CompactSpace S] [CompactSpace S'] (t : IsTransfer B B' ψ D ρ Ξ) (h : IsModel B ω β J V) (h' : IsModel B' ω' β' J' V') (H : IsAttached A B' V' r₀ r₀ Φ' Ax i K p₀)
    (hP' : IsPlace A B' V' r₀ r₀ Φ') (hδ : δ < Real.pi / 2) (hsm : ∀ z, |tm (V z)| ≤ δ → rd (V z) ≤ δ → Ξ z ∈ tube V' r₀ r₀) {z : Susp S} (hz : z ∈ tube V δ δ) (hc : rd (V z) ≤ tm (V z)) :
    (∀ᶠ z' in 𝓝 z, ¬ (z' ∈ tube V δ δ ∧ tm (V z') < rd (V z'))) ∨ ∃ q, q ∉ range i ∧ Tendsto (fun z => K (Ξ z)) (𝓝 z) (𝓝 q) := by
  by_cases hO : z ∈ (Susp.O : Set (Susp S))
  · right
    have hS' : (Susp.mk (ψ z.dir, 0) : Susp S') ∈ (Susp.O : Set (Susp S')) := rfl
    have ho : Susp.mk (ψ z.dir, 0) ∈ K.source := by rw [H.source]; exact hP'.mem_tube h' hS'
    refine ⟨p₀, ?_, ?_⟩
    · rw [← H.vertex _ hS', H.mem_iff _ ho, h'.vertex hS', tm_zero, rd_zero]; exact lt_irrefl _
    · have h1 : Tendsto (fun z => Ξ z) (𝓝 z) (𝓝 (Susp.mk (ψ z.dir, 0))) := by
        intro U hU
        obtain ⟨U', hU', hUo, hxU⟩ := mem_nhds_iff.1 hU
        obtain ⟨ε, hε, h3⟩ := h'.exists_tube_subset hUo hS' hxU
        have h4 : IsOpen {v : 𝕄 | |tm v| < ε ∧ rd v < ε} := (isOpen_lt continuous_tm.abs continuous_const).inter (isOpen_lt continuous_rd continuous_const)
        rw [mem_map]
        filter_upwards [(t.tendsto_V h' hO).eventually (h4.mem_nhds (show |tm (0 : 𝕄)| < ε ∧ rd (0 : 𝕄) < ε by rw [tm_zero, rd_zero, abs_zero]; exact ⟨hε, hε⟩))] with z' k1
        exact hU' (h3 _ k1.1.le k1.2.le)
      have h2 := (K.continuousAt ho).tendsto.comp h1
      rwa [H.vertex _ hS'] at h2
  have hd := ((after_iff h (hz.1.trans hδ)).1 hc).resolve_left hO
  have hr := Susp.notMem_O_iff.1 hO
  by_cases hD : z.dir ∈ D
  · right
    have hzs : z ∈ Ξ.source := by rw [t.source]; exact LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, hD⟩
    have h1 := hsm z hz.1.le hz.2.le
    have h2 : K.source = tube V' r₀ r₀ := H.source
    refine ⟨K (Ξ z), ?_, ((K.continuousAt (h2 ▸ h1)).comp (Ξ.continuousAt hzs))⟩
    rw [H.mem_iff _ (h2 ▸ h1), not_lt, after_iff h' (h1.1.trans_le (hP'.pos.2.2.le))]
    right
    rw [t.form, Susp.dir_mk_of_pos (mul_pos (t.pos _) hr)]
    exact (t.caus _ hD).2 hd
  · left
    have h1 : z ∈ suspCone (B.toSingular.hypPart true) := LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, t.off _ hD⟩
    filter_upwards [(SurgeryKey.isOpen_suspCone (B.toSingular.isOpen_hypPart true)).mem_nhds h1] with z' k1 k2
    exact absurd ((after_iff h (k2.1.1.trans hδ)).2 (Or.inr (Or.inl (LiftedSingularHSStructure.mem_suspCone_iff.1 k1).2))) (not_le.2 k2.2)

/-- **The place of `e(Σ)` in `N`**, when `N` has one for `e(Σ')` and the directions of `Σ` and `Σ'` agree off the future discs. -/
theorem IsTransfer.exists_place [CompactSpace S] [CompactSpace S'] [T2Space X] (t : IsTransfer B B' ψ D ρ Ξ) (h : IsModel B ω β J V) (h' : IsModel B' ω' β' J' V') (H : IsAttached A B' V' r₀ r₀ Φ' Ax i K p₀)
    (hP' : IsPlace A B' V' r₀ r₀ Φ') (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) (hsm : ∀ z, |tm (V z)| ≤ δ → rd (V z) ≤ δ → Ξ z ∈ tube V' r₀ r₀) :
    ∃ Φ : OpenPartialHomeomorph (Susp S) N, IsPlace A B V δ δ Φ ∧ ∀ z ∈ Φ.source, i (Φ z) = K (Ξ z) := by
  let W : Opens (Susp S) := ⟨{z | z ∈ tube V δ δ ∧ tm (V z) < rd (V z)}, (isOpen_tube h).inter (isOpen_lt (continuous_tm.comp h.continuous) (continuous_rd.comp h.continuous))⟩
  have hWΞ : ∀ z ∈ W, z ∈ Ξ.source ∧ Ξ z ∈ K.source ∧ K (Ξ z) ∈ range i := fun z hz => by
    have h1 : ¬ (z ∈ (Susp.O : Set (Susp S)) ∨ z.dir ∈ B.causPart true) := fun h2 => not_le.2 hz.2 ((after_iff h (hz.1.1.trans hδ)).2 h2)
    rw [not_or] at h1
    have hr := Susp.notMem_O_iff.1 h1.1
    have hD : z.dir ∈ D := by_contra fun h2 => h1.2 (Or.inl (t.off _ h2))
    have h2 := hsm z hz.1.1.le hz.1.2.le
    refine ⟨by rw [t.source]; exact LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, hD⟩, by rw [H.source]; exact h2, ?_⟩
    rw [H.mem_iff _ (by rw [H.source]; exact h2), ← not_le, after_iff h' (h2.1.trans_le (hP'.pos.2.2.le))]
    rintro (h3 | h3)
    · rw [t.form] at h3
      exact (mul_pos (t.pos _) hr).ne' h3
    · rw [t.form, Susp.dir_mk_of_pos (mul_pos (t.pos _) hr)] at h3
      exact h1.2 ((t.caus _ hD).1 h3)
  obtain ⟨χ, c1, c2, c3⟩ := H.emb
  have hχ : ∀ n, χ n = i n := fun n => congrFun c2 n
  have hχt : ∀ x ∈ range i, x ∈ χ.target := by rintro _ ⟨n, rfl⟩; rw [← hχ]; exact χ.map_source (c1 ▸ mem_univ n)
  let G := (Ξ.trans K).trans χ.symm
  have hGs : ∀ z ∈ W, z ∈ G.source := fun z hz => by
    obtain ⟨k1, k2, k3⟩ := hWΞ z hz
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    exact ⟨⟨k1, k2⟩, hχt _ k3⟩
  have hsrc : (G.restrOpen W W.isOpen).source = W := by rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_eq_right.2 hGs
  have hval : ∀ z ∈ W, i (G z) = K (Ξ z) := fun z hz => by
    show i (χ.symm (K (Ξ z))) = _
    rw [← hχ, χ.right_inv (hχt _ (hWΞ z hz).2.2)]
  have hGi : (B.kSuspStructure (-1)).IsIso A G := (t.iso.trans H.iso).trans c3.symm
  refine ⟨G.restrOpen W W.isOpen, ⟨isIso_restrOpen hGi W, hsrc, fun δ' hδ' r' hr' => ?_, hδ0, le_rfl, hδ⟩, fun z hz => hval z (by rw [hsrc] at hz; exact hz)⟩
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rw [hsrc] at hx
  -- a limit of points of the image comes from a limit in the compact tube
  set Y : Set (Susp S) := {z | z ∈ (W : Set (Susp S)) ∧ |tm (V z)| ≤ δ' ∧ rd (V z) ≤ r'} with hY
  have hYc : IsCompact {z | |tm (V z)| ≤ δ' ∧ rd (V z) ≤ r'} := h.isCompact_tube (hδ'.trans hδ) (hr'.trans hδ)
  have hne : (comap G (𝓝 x) ⊓ 𝓟 Y).NeBot := by
    rw [inf_principal_neBot_iff]
    rintro U ⟨U', hU', hUU⟩
    obtain ⟨_, k1, z, hz, rfl⟩ := mem_closure_iff_nhds.1 hx U' hU'
    exact ⟨z, hUU k1, hz⟩
  obtain ⟨z, hz, hcl⟩ := hYc (f := comap G (𝓝 x) ⊓ 𝓟 Y) (inf_le_right.trans (principal_mono.2 fun z hz => hz.2))
  have hzt : z ∈ tube V δ δ := ⟨hz.1.trans_lt hδ', hz.2.trans_lt hr'⟩
  haveI hne2 : (𝓝 z ⊓ (comap G (𝓝 x) ⊓ 𝓟 Y)).NeBot := hcl
  have hW1 : ∀ᶠ z' in 𝓝 z ⊓ (comap G (𝓝 x) ⊓ 𝓟 Y), z' ∈ W := (inf_le_right.trans inf_le_right : _ ≤ 𝓟 Y) (mem_principal.2 fun z hz => hz.1)
  have hix : Tendsto (fun z => K (Ξ z)) (𝓝 z ⊓ (comap G (𝓝 x) ⊓ 𝓟 Y)) (𝓝 (i x)) := by
    have h1 : Tendsto G (𝓝 z ⊓ (comap G (𝓝 x) ⊓ 𝓟 Y)) (𝓝 x) := tendsto_comap.mono_left (inf_le_right.trans inf_le_left)
    refine ((H.emb.isOpenEmbedding.continuous.tendsto x).comp h1).congr' ?_
    filter_upwards [hW1] with z' hz' using hval z' hz'
  by_cases hzc : rd (V z) ≤ tm (V z)
  · exfalso
    rcases t.limit h h' H hP' hδ hsm hzt hzc with h1 | ⟨q, h1, h2⟩
    · obtain ⟨z', k1, k2⟩ := ((h1.filter_mono inf_le_left).and hW1).exists
      exact k1 k2
    · exact h1 (tendsto_nhds_unique (h2.mono_left inf_le_left) hix ▸ mem_range_self x)
  · have hzW : z ∈ W := ⟨hzt, not_le.1 hzc⟩
    obtain ⟨k1, k2, k3⟩ := hWΞ z hzW
    have h1 : Tendsto (fun z => K (Ξ z)) (𝓝 z) (𝓝 (K (Ξ z))) := (K.continuousAt k2).comp (Ξ.continuousAt k1)
    have h2 := tendsto_nhds_unique (h1.mono_left inf_le_left) hix
    refine ⟨z, ⟨by rw [hsrc]; exact hzW, hz⟩, ?_⟩
    exact H.emb.isOpenEmbedding.injective ((hval z hzW).trans h2)

/-- A closed set of `X` without a point after the collision stays away from the closed future cone of `e(Σ)`. -/
theorem IsTransfer.eventually_notMem [CompactSpace S] [CompactSpace S'] (t : IsTransfer B B' ψ D ρ Ξ) (h : IsModel B ω β J V) (h' : IsModel B' ω' β' J' V') (H : IsAttached A B' V' r₀ r₀ Φ' Ax i K p₀)
    (hP' : IsPlace A B' V' r₀ r₀ Φ') (hsm : ∀ z, |tm (V z)| ≤ δ → rd (V z) ≤ δ → Ξ z ∈ tube V' r₀ r₀) {Φ : OpenPartialHomeomorph (Susp S) N} (hP : IsPlace A B V δ δ Φ)
    (hΦ : ∀ z ∈ Φ.source, i (Φ z) = K (Ξ z)) {Y : Set X} (hY : IsClosed Y) (hYi : Y ⊆ range i) :
    ∀ z ∈ tube V δ δ, rd (V z) ≤ tm (V z) → ∀ᶠ z' in 𝓝 z, z' ∈ Φ.source → Φ z' ∉ (i ⁻¹' Y : Set N) := by
  intro z hz hc
  rcases t.limit h h' H hP' hP.pos.2.2 hsm hz hc with h1 | ⟨q, h1, h2⟩
  · filter_upwards [h1] with z' k1 k2
    rw [hP.source] at k2
    exact absurd k2 k1
  · filter_upwards [h2.eventually (hY.isOpen_compl.mem_nhds fun h3 => h1 (hYi h3))] with z' k1 k2 k3
    rw [mem_preimage, hΦ z' k2] at k3
    exact k1 k3

end Place

/-! ## 2. The spacetime before the collision has the place of `e(Σ)` -/

section Attach

open GX.InteractionExtension
open GX.AnnulusIso (IsRegularSphere)
open GX.EndsProjective (HasHolonomy)

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {θ : ℝ} [hθ0 : Fact (0 < θ)] {ψ : OpenPartialHomeomorph M (ParticleSpace θ)} {p : M}
  {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {β : Set Bool} {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} {V : Susp S → 𝕄} {r₀ d : ℝ} {E F : Set (Susp S)} {Z : Set M}
  {hA : A.IsParticleStructure} {hZ : A.IsCauchySurfaceFor C Z} {Φ : OpenPartialHomeomorph (Susp S) (offCones hA hZ p)} {X : Type u} [TopologicalSpace X] {Ax : SingularKStructure (-1) X} {i : offCones hA hZ p → X}
  {K : OpenPartialHomeomorph (Susp S) X} {p₀ : X}

/-- **`X` is the spacetime before the collision with the tube of `e(Σ)` attached at its place.** -/
theorem IsExchange.exists_attached_before (H : IsExchange hA hZ ψ p B ω β J V r₀ d E F Φ Ax i K p₀) (hne : Nonempty H.before_) :
    ∃ Φ' : OpenPartialHomeomorph (Susp S) H.before_, IsPlace (Ax.restrictOpens H.before_) B V r₀ r₀ Φ' ∧ IsAttached (Ax.restrictOpens H.before_) B V r₀ r₀ Φ' Ax (Subtype.val : H.before_ → X) K p₀ := by
  haveI := H.t2
  haveI := H.compactSpace
  set χ := H.before_.openPartialHomeomorphSubtypeCoe hne with hχ
  have hχs : ∀ x : H.before_, x ∈ χ.source := fun x => by rw [hχ, Opens.openPartialHomeomorphSubtypeCoe_source]; trivial
  have hχt : ∀ x : X, x ∈ χ.target ↔ x ∈ H.before_ := fun x => by rw [hχ, Opens.openPartialHomeomorphSubtypeCoe_target]; rfl
  have hχv : ∀ x ∈ H.before_, ((χ.symm x : H.before_) : X) = x := fun x hx => χ.right_inv ((hχt x).2 hx)
  have hsrc : (K.trans χ.symm).source = {z | z ∈ SurgeryAnyCollision.tube V r₀ r₀ ∧ tm (V z) < rd (V z)} := by
    ext z
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    · rintro ⟨h1, h2⟩
      have h2 : K z ∈ χ.target := h2
      exact ⟨H.glued.source ▸ h1, (H.K_mem_iff h1).1 ((hχt _).1 h2)⟩
    · rintro ⟨h1, h2⟩
      have h1 : z ∈ K.source := by rw [H.glued.source]; exact h1
      exact ⟨h1, (hχt _).2 ((H.K_mem_iff h1).2 h2)⟩
  have hval : ∀ z ∈ (K.trans χ.symm).source, (((K.trans χ.symm) z : H.before_) : X) = K z := fun z hz => by
    rw [hsrc] at hz
    exact hχv _ ((H.K_mem_iff (by rw [H.glued.source]; exact hz.1)).2 hz.2)
  refine ⟨K.trans χ.symm, ⟨H.glued.iso.trans (Ax.isIso_restrictOpens_incl H.before_ hne).symm, hsrc, fun δ' hδ' r' hr' => ?_, H.pos⟩,
    ⟨H.glued.spacetime, H.glued.countable, Ax.isIsometricEmbedding_restrictOpens _, H.glued.iso, H.glued.source, fun x => ?_, fun z hz => (hval z hz).symm, fun z hz => ?_, H.glued.vertex, H.glued.interaction⟩⟩
  · have hsub : {z | |tm (V z)| ≤ δ' ∧ rd (V z) ≤ r'} ⊆ K.source := fun z hz => by rw [H.glued.source]; exact ⟨hz.1.trans_lt hδ', hz.2.trans_lt hr'⟩
    have hc := ((H.model.isCompact_tube (hδ'.trans H.pos.2.2) (hr'.trans H.pos.2.2)).image_of_continuousOn (K.continuousOn.mono hsub)).isClosed
    convert hc.preimage (continuous_subtype_val (p := (· ∈ H.before_))) using 1
    ext x
    constructor
    · rintro ⟨z, ⟨hz, h1⟩, rfl⟩
      exact ⟨z, h1, (hval z hz).symm⟩
    · rintro ⟨z, h1, h2⟩
      have hz : z ∈ (K.trans χ.symm).source := by
        rw [hsrc]
        exact ⟨⟨h1.1.trans_lt hδ', h1.2.trans_lt hr'⟩, (H.K_mem_iff (hsub h1)).1 (by rw [h2]; exact x.2)⟩
      exact ⟨z, ⟨hz, h1⟩, Subtype.ext ((hval z hz).trans h2)⟩
  · rw [Subtype.range_coe]
    rcases H.glued.cover x with ⟨n, rfl⟩ | h
    · exact Or.inl (H.i_mem n)
    · exact Or.inr h
  · rw [Subtype.range_coe]; exact H.K_mem_iff hz

omit [T2Space M] [SecondCountableTopology M] hθ0 in
theorem exists_rad {s : ℝ} (h0 : 0 ≤ s) (h1 : s < Real.pi / 2) : ∃ y : SphHemiCone θ, rad y = s := ⟨SphHemiCone.mk ⟨s, 0, h0, h1⟩, SphHemiCone.rad_mk _⟩

/-- **Every particle has a tube in which the two cones can be exchanged**, for any `Σ` of its angle, with a surface as near to `p` as one wants. -/
theorem exists_exchange (hA : A.IsParticleStructure) (hG : A.IsGloballyHyperbolicFor C) {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData}
    (hv : A.IsSingLinePointVia p Δ) (hQ : Causal.Flat.minkQ (Γ.pt : 𝕄) < 0) (hθ : Γ.coneAngle = θ) (hB : IsLiftedSingularHSSurface S B) (hS : IsRegularSphere B.toSingular) {T' Hm Hp Cm Cp : Set S}
    (hP : Thierry.RegularPicture B.toSingular T' Hm Hp Cm Cp) {f : GTilde} (hf : HasHolonomy B.toSingular Cp f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hfθ : GTilde.angle f = θ)
    (hI : ∀ x ∈ (Susp.O : Set (Susp S)), (B.kSuspStructure (-1)).IsInteraction x) :
    ∃ (ψ : OpenPartialHomeomorph M (ParticleSpace θ)) (r₀ : ℝ) (ω : S → 𝕄) (J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)) (V : Susp S → 𝕄), IsDoubleTube A C ψ p r₀ ∧ ∃ d₀ > 0, ∀ d, 0 < d → d < d₀ →
      ∃ (Z : Set M) (hZ : A.IsCauchySurfaceFor C Z) (E F : Set (Susp S)) (Φ : OpenPartialHomeomorph (Susp S) (offCones hA hZ p)) (X : Type u) (_ : TopologicalSpace X) (Ax : SingularKStructure (-1) X) (i : offCones hA hZ p → X)
        (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X), IsExchange hA hZ ψ p B ω univ J V r₀ d E F Φ Ax i K p₀ := by
  haveI : CompactSpace S := hS.sphere.some.symm.compactSpace
  haveI : Nonempty S := ⟨hS.sphere.some.symm (Classical.arbitrary _)⟩
  obtain ⟨ψ, r₀, hT, r₁, hr₁, hb⟩ := exists_surfaces_before hA hG hv hQ hθ
  obtain ⟨ω, J, V, h, hsl⟩ := exists_slices hB hS hP hf he hfθ
  obtain ⟨d₀, hd₀, hsl⟩ := hsl r₀ hT.small.1 hT.small.2
  refine ⟨ψ, r₀, ω, J, V, hT, min r₁ d₀, lt_min hr₁ hd₀, fun d hd hdd => ?_⟩
  obtain ⟨Z, hbZ⟩ := hb d hd (hdd.trans_le (min_le_left _ _))
  obtain ⟨E, F, hEF⟩ := hsl d hd (hdd.trans_le (min_le_right _ _))
  have hZ := hbZ.cauchy.1
  have hr₀ := hT.small.1
  -- a point of the tube in neither cone
  obtain ⟨y, hy⟩ := exists_rad (θ := θ) (s := r₀ / 2) (by linarith) (by linarith [hT.small.2])
  have hw : ((0, y) : ParticleSpace θ) ∈ ψ.target := hT.target ⟨by show |(0 : ℝ)| ≤ r₀; rw [abs_zero]; exact hr₀.le, by show rad y ≤ r₀; rw [hy]; linarith⟩
  have hxN : ψ.symm (0, y) ∈ offCones hA hZ p := by
    rw [hT.mem_off_iff (ψ.map_target hw) (by rw [ψ.right_inv hw]; show |(0 : ℝ)| ≤ r₀; rw [abs_zero]; exact hr₀.le) (by rw [ψ.right_inv hw]; show rad y ≤ r₀; rw [hy]; linarith), ψ.right_inv hw]
    show |(0 : ℝ)| < rad y
    rw [abs_zero, hy]; linarith
  have hN : Nonempty (offCones hA hZ p) := ⟨⟨_, hxN⟩⟩
  obtain ⟨Φ, k1, k2, k3, k4, k5⟩ := exists_place_off (hZ := hZ) hT h (δ := r₀) le_rfl le_rfl hN
  have hne : Φ.source.Nonempty := by
    obtain ⟨z, hz, -⟩ := k5 ⟨_, hxN⟩ (ψ.map_target hw) (by show |(ψ (ψ.symm (0, y))).1| < r₀; rw [ψ.right_inv hw]; show |(0 : ℝ)| < r₀; rw [abs_zero]; exact hr₀) (by show rad (ψ (ψ.symm (0, y))).2 < r₀; rw [ψ.right_inv hw]; show rad y < r₀; rw [hy]; linarith)
    exact ⟨z, hz⟩
  obtain ⟨X, tX, Ax, i, K, p₀, hgl⟩ := exists_glued (hA.isSingularAdSSpacetime.restrictOpens (offCones hA hZ p)) hB hS.sphere h hI ⟨hr₀, le_rfl, hT.small.2⟩ k1 (by rw [k2]; exact fun z hz => hz.1) k3 hne
  exact ⟨Z, hZ, E, F, Φ, X, tX, Ax, i, K, p₀, hT, hbZ, hB, hS.timelike, hS.sphere, h, hEF, k2, k4, k5, hgl⟩

end Attach

/-! ## 3. The scatterings of several particles with one past -/

section Scattering

open GX.InteractionExtension
open GX.AnnulusIso (IsRegularSphere)
open GX.EndsProjective (HasHolonomy)
open GX.ScatterGlue

variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y] {A₁ : SingularHSStructure W} {A₂ : SingularHSStructure Y} {H₁ Z₁ : Set W} {H₂ Z₂ : Set Y} {ε : ℝ}
  {N : Type u} [TopologicalSpace N] {A : SingularKStructure (-1) N} {Y₀ : Set N} {R : W → ℝ≥0 → N}

/-- **A scattering with a given past.** `N`, with its surface `Y₀`, is the spacetime which is not after the collision; the particles arrive along the rays `R x`, for `x` in the closed past disc `H₁`. `X` is a spacetime with one interaction `p₀`; its part which is not after `p₀` is `N`, in which `Y₀` is a
Cauchy surface of `X`; the directions at `p₀` form the collision of the disc `H₁` and of the future disc `H₂` by the gluing `h` of their circles of light, and the ray of `x ∈ H₁` is that of `N`. -/
structure IsScattering (A : SingularKStructure (-1) N) (Y₀ : Set N) (R : W → ℝ≥0 → N) (A₁ : SingularHSStructure W) (A₂ : SingularHSStructure Y) (H₁ : Set W) (H₂ : Set Y) (h : Z₁ ≃ₜ Z₂) (ε : ℝ)
    {S : Type} [TopologicalSpace S] (B : LiftedSingularHSStructure S) (F₁ : OpenPartialHomeomorph W S) (F₂ : OpenPartialHomeomorph Y S) {X : Type v} [TopologicalSpace X] (Ax : SingularKStructure (-1) X) (e : N → X)
    (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X) : Prop where
  lifted : IsLiftedSingularHSSurface S B
  collision : ∃ T, IsCollision A₁ A₂ H₁ H₂ h ε B.toSingular T F₁ F₂
  t2 : T2Space X
  countable : SecondCountableTopology X
  spacetime : IsOneInteractionSpacetime Ax p₀
  emb : A.IsIsometricEmbedding Ax e
  after : ∀ x, x ∉ range e ↔ x ∈ Ax.causalFutureV p₀
  cauchy : IsCauchySurfaceV Ax (e '' Y₀)
  clause : HasClause Ax
  chart : (B.kSuspStructure (-1)).IsIso Ax K
  vertex : ∀ z ∈ (Susp.O : Set (Susp S)), z ∈ K.source ∧ K z = p₀
  past : ∀ x ∈ closure H₁, ∃ k : ℝ≥0, 0 < k ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), K (Susp.mk (F₁ x, s)) = e (R x (k * s))

/-- **At least three particles at the collision**, one on each side. -/
def ThreeParticles (A₁ : SingularHSStructure W) (A₂ : SingularHSStructure Y) (H₁ : Set W) (H₂ : Set Y) : Prop :=
  ∃ a ∈ H₁ ∩ A₁.sing, ∃ b ∈ H₂ ∩ A₂.sing, (∃ a' ∈ H₁ ∩ A₁.sing, a' ≠ a) ∨ ∃ b' ∈ H₂ ∩ A₂.sing, b' ≠ b

theorem isInteraction_of_collision {h : Z₁ ≃ₜ Z₂} {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {T : Set S} {F₁ : OpenPartialHomeomorph W S} {F₂ : OpenPartialHomeomorph Y S}
    (Co : IsCollision A₁ A₂ H₁ H₂ h ε B.toSingular T F₁ F₂) (h3 : ThreeParticles A₁ A₂ H₁ H₂) : ∀ x ∈ (Susp.O : Set (Susp S)), (B.kSuspStructure (-1)).IsInteraction x := fun x hx => by
  obtain ⟨o1, o2, -, -⟩ := IsReplaced.parts_old Co.picture
  have hs₁ : ∀ x ∈ H₁, x ∈ F₁.source := fun x hx => Co.source₁ (subset_closure hx)
  have hs₂ : ∀ x ∈ H₂, x ∈ F₂.source := fun x hx => Co.source₂ (subset_closure hx)
  have hne : ∀ x ∈ H₁, ∀ y ∈ H₂, F₁ x ≠ F₂ y := fun x hx y hy e => by
    have k1 : F₁ x ∈ B.toSingular.hypPart false := o1 ▸ mem_image_of_mem F₁ hx
    have k2 : F₂ y ∈ B.toSingular.hypPart true := o2 ▸ mem_image_of_mem F₂ hy
    exact Set.disjoint_left.1 B.toSingular.disjoint_hypPart k2 (e ▸ k1)
  have g1 : ∀ x ∈ H₁ ∩ A₁.sing, F₁ x ∈ B.sing := fun x hx => (Co.iso₁.1 _ (hs₁ _ hx.1)).2 hx.2
  have g2 : ∀ y ∈ H₂ ∩ A₂.sing, F₂ y ∈ B.sing := fun y hy => (Co.iso₂.1 _ (hs₂ _ hy.1)).2 hy.2
  obtain ⟨a, ha, b, hb, ⟨a', ha', hn⟩ | ⟨b', hb', hn⟩⟩ := h3
  · exact isInteraction_vertex_of_three (-1) (g1 a ha) (g1 a' ha') (g2 b hb) (fun e => hn (F₁.injOn (hs₁ _ ha'.1) (hs₁ _ ha.1) e.symm)) (hne _ ha.1 _ hb.1) (hne _ ha'.1 _ hb.1) hx
  · exact isInteraction_vertex_of_three (-1) (g1 a ha) (g2 b hb) (g2 b' hb') (hne _ ha.1 _ hb.1) (hne _ ha.1 _ hb'.1) (fun e => hn (F₂.injOn (hs₂ _ hb'.1) (hs₂ _ hb.1) e.symm)) hx

/-- The future circle of a collision has the lifted holonomy of the past disc. -/
theorem hasHolonomy_future {h : Z₁ ≃ₜ Z₂} {S : Type} [TopologicalSpace S] {B : SingularHSStructure S} {T : Set S} {F₁ : OpenPartialHomeomorph W S} {F₂ : OpenPartialHomeomorph Y S}
    (Co : IsCollision A₁ A₂ H₁ H₂ h ε B T F₁ F₂) (h₁ : IsLightDisc A₁ H₁ Z₁ false) {f : GTilde} (hf : HasHolonomy A₁ Z₁ f) : HasHolonomy B (F₂ '' Z₂) f := by
  obtain ⟨d₁, d₂⟩ := lightDiscs Co.regular Co.picture
  obtain ⟨h₀, ⟨-, hp₀⟩, -⟩ := ScatterGlue.isProj_of_leaves Co.regular Co.picture (one_pow 2)
  exact hp₀.hasHolonomy d₁ d₂ (Co.hasHolonomy h₁ hf)

variable {S₀ : Type} [TopologicalSpace S₀] {B₀ : LiftedSingularHSStructure S₀} {ω₀ : S₀ → 𝕄} {θ : ℝ} [hθ0 : Fact (0 < θ)] {β₀ : Set Bool} {J₀ : OpenPartialHomeomorph (Susp S₀) (ParticleSpace θ)} {V₀ : Susp S₀ → 𝕄} {r₀ : ℝ}
  {Φ₀ : OpenPartialHomeomorph (Susp S₀) N} {X₀ : Type u} [TopologicalSpace X₀] {Ax₀ : SingularKStructure (-1) X₀} {i₀ : N → X₀} {K₀ : OpenPartialHomeomorph (Susp S₀) X₀} {o₀ : X₀} {T₀ : Set S₀}
  {Y' : Type} [TopologicalSpace Y'] {A₂' : SingularHSStructure Y'} {H₂' Z₂' : Set Y'} {ε' : ℝ} {h₀ : Z₁ ≃ₜ Z₂'} {G₁ : OpenPartialHomeomorph W S₀} {G₂ : OpenPartialHomeomorph Y' S₀}

/-- **Every future disc and every gluing give a scattering.** `N` has the place of one collision with the past disc `H₁`: then for every future disc `H₂` and every gluing `h` there is a scattering with the same `N`, the same Cauchy surface and the same arriving rays. -/
theorem exists_scattering [T2Space N] [SecondCountableTopology N] (hN : A.IsParticleStructure) (hY : IsCauchySurfaceV A Y₀) (hB₀ : IsLiftedSingularHSSurface S₀ B₀) (h₀' : IsModel B₀ ω₀ β₀ J₀ V₀) (H₀ : IsAttached A B₀ V₀ r₀ r₀ Φ₀ Ax₀ i₀ K₀ o₀)
    (hP₀ : IsPlace A B₀ V₀ r₀ r₀ Φ₀) (hYc : IsClosed (i₀ '' Y₀)) (Co₀ : IsCollision A₁ A₂' H₁ H₂' h₀ ε' B₀.toSingular T₀ G₁ G₂)
    (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (h3 : ThreeParticles A₁ A₂ H₁ H₂) {f : GTilde} (hf : HasHolonomy A₁ Z₁ f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hfθ : GTilde.angle f = θ) (hε : ε ^ 2 = 1)
    {h : Z₁ ≃ₜ Z₂} (hh : IsProj A₁ A₂ false true h) :
    ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (F₁ : OpenPartialHomeomorph W S) (F₂ : OpenPartialHomeomorph Y S) (X : Type u) (_ : TopologicalSpace X) (Ax : SingularKStructure (-1) X) (e : N → X)
      (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X), IsScattering A Y₀ (fun x s => Φ₀ (Susp.mk (G₁ x, s))) A₁ A₂ H₁ H₂ h ε B F₁ F₂ Ax e K p₀ := by
  obtain ⟨S, tS, B₁, T, F₁, F₂, Co⟩ := exists_isCollision h₁ h₂ hh hf he hε
  haveI : CompactSpace S := Co.regular.sphere.some.symm.compactSpace
  haveI : CompactSpace S₀ := Co₀.regular.sphere.some.symm.compactSpace
  haveI : T2Space S₀ := hB₀.1.t2Space
  obtain ⟨B, hBe, hB⟩ := Co.regular.surface.exists_lifted
  subst hBe
  haveI : T2Space S := hB.1.t2Space
  haveI hSne : Nonempty S := ⟨Co.regular.sphere.some.symm (Classical.arbitrary _)⟩
  have hE := LiftedSingularHSStructure.isSingularKSpacetime (-1) hB Co.regular.sphere.some
  haveI : T2Space (Susp S) := hE.1.t2Space
  haveI : T2Space X₀ := H₀.spacetime.1.t2Space
  have hI := isInteraction_of_collision Co h3
  obtain ⟨d₁, d₂⟩ := lightDiscs Co.regular Co.picture
  obtain ⟨d₁', d₂'⟩ := lightDiscs Co₀.regular Co₀.picture
  obtain ⟨o1, o2, -, -⟩ := IsReplaced.parts_old Co.picture
  -- the two surfaces of directions agree off the future discs
  have hdm : IsDiscMap B.toSingular B₀.toSingular (F₁ '' H₁) (G₁ '' H₁) (F₁.symm.trans G₁) := (Co.disc₁.symm h₁ d₁).trans Co₀.disc₁ d₁ h₁
  obtain ⟨ψ, c1, c2, -, c4⟩ := exists_half_iso Co.regular Co.picture Co₀.regular Co₀.picture hdm
  obtain ⟨D, ρ, Ξ, t⟩ := exists_transfer hB Co.regular hB₀ c1 fun y hy => o2 ▸ c2 y hy
  obtain ⟨ω, J, V, hV, -⟩ := exists_slices hB Co.regular Co.picture (hasHolonomy_future Co h₁ hf) he hfθ
  obtain ⟨δ₁, hδ₁, hsm⟩ := t.exists_small hV h₀' hP₀.pos.1
  set δ := min δ₁ 1 with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ one_pos
  have hδπ : δ < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
  have hsm' : ∀ z, |tm (V z)| ≤ δ → rd (V z) ≤ δ → Ξ z ∈ SurgeryAnyCollision.tube V₀ r₀ r₀ := fun z k1 k2 => hsm z (k1.trans (min_le_left _ _)) (k2.trans (min_le_left _ _))
  obtain ⟨Φ, hPl, hΦ⟩ := t.exists_place hV h₀' H₀ hP₀ hδ0 hδπ hsm'
  -- the rays of the past disc
  have hray : ∀ x ∈ closure H₁, ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), Susp.mk (F₁ x, s) ∈ Φ.source ∧ Φ (Susp.mk (F₁ x, s)) = Φ₀ (Susp.mk (G₁ x, ρ (F₁ x) * s)) := fun x hx => by
    have hxc : F₁ x ∈ closure (F₁ '' H₁) := by rw [← Co.disc₁.image_closure h₁ d₁]; exact mem_image_of_mem F₁ hx
    have hyc : F₁ x ∈ B.causPart false := by
      rcases d₁.mem_closure.1 hxc with h2 | h2
      · exact Or.inl (o1 ▸ h2)
      · exact Or.inr (Or.inl (d₁.subset_bd h2))
    have hyp : F₁ x ∉ B.toSingular.hypPart true := fun h2 => by
      rcases d₁.mem_closure.1 hxc with h3 | h3
      · exact Set.disjoint_left.1 B.toSingular.disjoint_hypPart h2 (o1 ▸ h3)
      · exact d₁.subset_photon h3 (Or.inl (Or.inl h2))
    have hc : Continuous fun s : ℝ≥0 => Susp.mk (F₁ x, s) := Susp.continuous_mk.comp (continuous_const.prodMk continuous_id)
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), Susp.mk (F₁ x, s) ∈ SurgeryAnyCollision.tube V δ δ :=
      ((hc.tendsto 0).eventually ((isOpen_tube hV).mem_nhds (hPl.mem_tube hV (show Susp.mk (F₁ x, 0) ∈ (Susp.O : Set (Susp S)) from rfl)))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hev, self_mem_nhdsWithin] with s h2 hs
    have hs : 0 < s := hs
    have hd : (Susp.mk (F₁ x, s) : Susp S).dir = F₁ x := Susp.dir_mk_of_pos hs
    have h3 : Susp.mk (F₁ x, s) ∈ Φ.source := by
      rw [hPl.source]
      have h4 := hV.sign false (Susp.mk (F₁ x, s)) (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hs, by rw [hd]; exact hyc⟩)
      rw [leafSign_false] at h4
      exact ⟨h2, ((tm_neg_iff _).2 (by linarith)).trans_le (rd_nonneg _)⟩
    refine ⟨h3, ?_⟩
    have h4 := hΦ _ h3
    have h5 : ψ (F₁ x) = G₁ x := by
      rw [(c4 _ hxc).2]
      show G₁ (F₁.symm (F₁ x)) = _
      rw [F₁.left_inv (Co.source₁ hx)]
    have h6 : Ξ (Susp.mk (F₁ x, s)) = Susp.mk (G₁ x, ρ (F₁ x) * s) := by rw [t.form, hd, h5]; rfl
    rw [h6] at h4
    have h7 := hsm' _ h2.1.le h2.2.le
    rw [h6] at h7
    have h8 : Susp.mk (G₁ x, ρ (F₁ x) * s) ∈ K₀.source := by rw [H₀.source]; exact h7
    have h9 : Susp.mk (G₁ x, ρ (F₁ x) * s) ∈ Φ₀.source := by
      rw [hP₀.source]; exact ⟨h7, (H₀.mem_iff _ h8).1 (h4 ▸ mem_range_self _)⟩
    rw [H₀.glue _ h9] at h4
    exact H₀.emb.isOpenEmbedding.injective h4
  have hx₁ : ∃ x, x ∈ closure H₁ := by obtain ⟨a, ha, -⟩ := h3; exact ⟨a, subset_closure ha.1⟩
  have hΦne : Φ.source.Nonempty := by
    obtain ⟨x, hx⟩ := hx₁
    obtain ⟨s, hs, -⟩ := (hray x hx).exists
    exact ⟨_, hs⟩
  obtain ⟨X, tX, Ax, e, K, p₀, H⟩ := exists_attached hN.isSingularAdSSpacetime hB Co.regular.sphere hV hI hPl hΦne
  haveI : T2Space X := H.spacetime.1.t2Space
  have hclN : HasClause A := hasClause_of_particles hN
  have hO : Susp.mk (Classical.arbitrary S, 0) ∈ (Susp.O : Set (Susp S)) := rfl
  have hHmne : (B.toSingular.hypPart false).Nonempty := by
    obtain ⟨a, ha, -⟩ := h3
    exact ⟨F₁ a, o1 ▸ mem_image_of_mem F₁ ha.1⟩
  have hYe := t.eventually_notMem hV h₀' H₀ hP₀ hsm' hPl hΦ hYc (image_subset_range _ _)
  rw [H₀.emb.isOpenEmbedding.injective.preimage_image] at hYe
  refine ⟨S, tS, B, F₁, F₂, X, tX, Ax, e, K, p₀, hB, ⟨T, Co⟩, inferInstance, H.countable, ⟨H.spacetime, H.interaction, fun x hx hne => ?_⟩, H.emb, fun x => H.notMem_iff hPl hV hB hI hclN hO,
    H.isCauchySurfaceV hPl hV hB Co.regular.timelike hI hHmne hclN hY hYe, H.hasClause hPl hV hB hclN, H.iso, fun z hz => ⟨by rw [H.source]; exact hPl.mem_tube hV hz, H.vertex z hz⟩, fun x hx => ⟨ρ (F₁ x), t.pos _, ?_⟩⟩
  · by_cases hxi : x ∈ range e
    · obtain ⟨n, rfl⟩ := hxi
      obtain ⟨χe, k1, k2, k3⟩ := H.emb
      have k4 : n ∈ χe.source := k1 ▸ mem_univ n
      have k5 : χe n = e n := congrFun k2 n
      obtain ⟨L, tL, Γ, Δ, l1, l2⟩ := hN n ((k3.1 n k4).1 (k5.symm ▸ hx))
      refine ⟨L, tL, Γ, Δ, isSingLinePointVia_of_isIso k3.symm (by rw [← k5]; exact χe.map_source k4) ?_, l2⟩
      rw [← k5, χe.left_inv k4]; exact l1
    · have hxK := (H.cover x).resolve_left hxi
      have k1 := K.map_target hxK
      have k2 := K.right_inv hxK
      have hzO : K.symm x ∉ (Susp.O : Set (Susp S)) := fun h1 => hne (k2.symm.trans (H.vertex _ h1))
      have hr := Susp.notMem_O_iff.1 hzO
      have hσ : (K.symm x).dir ∈ B.sing := (LiftedSingularHSStructure.mem_kSuspSing_iff_dir (κ := -1) hr).1 ((H.iso.1 _ k1).1 (k2.symm ▸ hx))
      obtain ⟨L, tL, Γ, Δ, l1, l2⟩ := BigBangFuture.exists_ray_link hB (-1) hσ
      obtain ⟨b, hb⟩ := Co.regular.timelike _ hσ
      exact ⟨L, tL, Γ, Δ, isSingLinePointVia_of_isIso H.iso.symm hxK (l2 _ (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, rfl⟩)),
        minkQ_lt_zero_of_mem_hypPiece ((SingularHSStructure.mem_singPiece_hypPiece_iff.1 hb).2 L tL Γ l1)⟩
  · filter_upwards [hray x hx] with s hs
    rw [H.glue _ hs.1, hs.2]

end Scattering

/-! ## 4. The freedom: what an isometry which is the identity near the initial surface says -/

section Freedom

open GX.InteractionExtension GX.InteractionMaximal
open GX.AnnulusIso (IsRegularSphere)
open GX.EndsProjective (HasHolonomy)
open GX.ScatterGlue

variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y] {A₁ : SingularHSStructure W} {A₂ : SingularHSStructure Y} {H₁ Z₁ : Set W} {H₂ Z₂ : Set Y} {ε : ℝ}
  {N : Type u} [TopologicalSpace N] {A : SingularKStructure (-1) N} {Y₀ : Set N} {R : W → ℝ≥0 → N} {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'}
  {F₁ : OpenPartialHomeomorph W S} {F₂ : OpenPartialHomeomorph Y S} {F₁' : OpenPartialHomeomorph W S'} {F₂' : OpenPartialHomeomorph Y S'} {X : Type v} {X' : Type v} [TopologicalSpace X] [TopologicalSpace X']
  {Ax : SingularKStructure (-1) X} {Ax' : SingularKStructure (-1) X'} {e : N → X} {e' : N → X'} {K : OpenPartialHomeomorph (Susp S) X} {K' : OpenPartialHomeomorph (Susp S') X'} {p₀ : X} {p₀' : X'} {h h' : Z₁ ≃ₜ Z₂}

/-- **What a common spacetime says of two scatterings with one past.** They are in one Hausdorff spacetime, by embeddings which agree near the initial surface. Then the embeddings agree on all that is not after the collision, the two collisions are one point, and `h' = u ∘ h` for an isometry `u` of the
future disc: the ray of `x` is the ray of `u x`. -/
theorem scattering_of_common [T2Space N] [SecondCountableTopology N] (hN : A.IsParticleStructure) (hY : IsCauchySurfaceV A Y₀) (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (hε : ε ^ 2 = 1)
    (U : IsScattering A Y₀ R A₁ A₂ H₁ H₂ h ε B F₁ F₂ Ax e K p₀) (U' : IsScattering A Y₀ R A₁ A₂ H₁ H₂ h' ε B' F₁' F₂' Ax' e' K' p₀') {Q : Type*} [TopologicalSpace Q] [T2Space Q] {AQ : SingularKStructure (-1) Q} {j : X → Q} {j' : X' → Q}
    (hj : Ax.IsIsometricEmbedding AQ j) (hj' : Ax'.IsIsometricEmbedding AQ j') (hid : ∃ O : Set N, IsOpen O ∧ Y₀ ⊆ O ∧ ∀ x ∈ O, j (e x) = j' (e' x)) :
    j ∘ e = j' ∘ e' ∧ j p₀ = j' p₀' ∧ ∃ u : OpenPartialHomeomorph Y Y, IsDiscMap A₂ A₂ H₂ H₂ u ∧ (∀ z : Z₁, (h' z : Y) = u (h z)) ∧
      ∀ x ∈ closure H₂, ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), ∃ s', 0 < s' ∧ Susp.mk (F₂' (u x), s') ∈ K'.source ∧ j (K (Susp.mk (F₂ x, s))) = j' (K' (Susp.mk (F₂' (u x), s'))) := by
  haveI := U.t2
  haveI := U'.t2
  obtain ⟨T, Co⟩ := U.collision
  obtain ⟨T', Co'⟩ := U'.collision
  obtain ⟨d₁, d₂⟩ := lightDiscs Co.regular Co.picture
  obtain ⟨d₁', d₂'⟩ := lightDiscs Co'.regular Co'.picture
  haveI : CompactSpace S := Co.regular.sphere.some.symm.compactSpace
  haveI : CompactSpace S' := Co'.regular.sphere.some.symm.compactSpace
  have he : j ∘ e = j' ∘ e' := by
    obtain ⟨O, hO, hYO, h1⟩ := hid
    refine embedding_eq_of_near hN.isSingularAdSSpacetime (fun x hx _ => hN x hx) hY (hj.comp U.emb) (hj'.comp U'.emb) fun z hz => ?_
    filter_upwards [hO.mem_nhds (hYO hz)] with x hx using h1 x hx
  -- the two readings near the vertices
  have hread : ∀ x ∈ closure H₁, ∃ k : ℝ≥0, 0 < k ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), j (K (Susp.mk (F₁ x, s))) = j' (K' (Susp.mk (F₁' x, k * s))) := fun x hx => by
    obtain ⟨k₁, k3, k4⟩ := U.past x hx
    obtain ⟨k₂, k3', k4'⟩ := U'.past x hx
    have hk : 0 < k₁ / k₂ := div_pos k3 k3'
    refine ⟨k₁ / k₂, hk, ?_⟩
    have ht : Tendsto (fun s : ℝ≥0 => k₁ / k₂ * s) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ≥0 => k₁ / k₂ * s) (𝓝 0) (𝓝 (k₁ / k₂ * 0)) := (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hk hs
    filter_upwards [k4, ht.eventually k4'] with s h1 h2
    rw [h1, h2, ← mul_assoc, mul_div_cancel₀ _ k3'.ne']
    exact congrFun he _
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ closure H₁ := by
    obtain ⟨φ⟩ := h₁.disc.2
    exact ⟨_, subset_closure (φ.symm 0).2⟩
  obtain ⟨k₀, -, hlim⟩ := hread x₀ hx₀
  have hO : Susp.mk (F₁ x₀, 0) ∈ (Susp.O : Set (Susp S)) := rfl
  have hO' : Susp.mk (F₁' x₀, 0) ∈ (Susp.O : Set (Susp S')) := rfl
  have hc : ∀ (y : S), Continuous fun s : ℝ≥0 => Susp.mk (y, s) := fun y => Susp.continuous_mk.comp (continuous_const.prodMk continuous_id)
  have hc' : ∀ (y : S') (k : ℝ≥0), Continuous fun s : ℝ≥0 => Susp.mk (y, k * s) := fun y k => Susp.continuous_mk.comp (continuous_const.prodMk (continuous_const.mul continuous_id))
  have k2 := U.vertex
  have k2' := U'.vertex
  have hΨp : j p₀ = j' p₀' := by
    have h1 : Tendsto (fun s : ℝ≥0 => j (K (Susp.mk (F₁ x₀, s)))) (𝓝[>] 0) (𝓝 (j p₀)) := by
      have h2 : ContinuousAt K (Susp.mk (F₁ x₀, 0)) := K.continuousAt (k2 _ hO).1
      have h3 := (hj.isOpenEmbedding.continuous.tendsto _).comp (h2.tendsto.comp ((hc (F₁ x₀)).tendsto 0))
      rw [(k2 _ hO).2] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ≥0 => j' (K' (Susp.mk (F₁' x₀, k₀ * s)))) (𝓝[>] 0) (𝓝 (j' p₀')) := by
      have h3 : ContinuousAt K' (Susp.mk (F₁' x₀, 0)) := K'.continuousAt (k2' _ hO').1
      have h4 : Tendsto (fun s : ℝ≥0 => Susp.mk (F₁' x₀, k₀ * s)) (𝓝 0) (𝓝 (Susp.mk (F₁' x₀, 0))) := by
        have := (hc' (F₁' x₀) k₀).tendsto 0
        rwa [mul_zero] at this
      have h5 := (hj'.isOpenEmbedding.continuous.tendsto _).comp (h3.tendsto.comp h4)
      rw [(k2' _ hO').2] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (h1.congr' hlim) h2
  refine ⟨he, hΨp, ?_⟩
  -- the germ at the collision
  obtain ⟨Ψ₀, q1, q2, q3⟩ := hj
  have q2' : ∀ x, Ψ₀ x = j x := fun x => congrFun q2 x
  have hs : ∀ x, x ∈ Ψ₀.source := fun x => q1 ▸ mem_univ x
  obtain ⟨Ψ₁, q1', q2'', q3'⟩ := hj'
  have q4 : ∀ x, Ψ₁ x = j' x := fun x => congrFun q2'' x
  have hs' : ∀ x, x ∈ Ψ₁.source := fun x => q1' ▸ mem_univ x
  let L := Ψ₁.symm.trans K'.symm
  have hL : ∀ z ∈ K'.source, j' (K' z) ∈ L.source ∧ L (j' (K' z)) = z := fun z hz => by
    have e1 : Ψ₁.symm (j' (K' z)) = K' z := by rw [← q4, Ψ₁.left_inv (hs' _)]
    refine ⟨?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨by rw [← q4]; exact Ψ₁.map_source (hs' _), by show Ψ₁.symm _ ∈ K'.target; rw [e1]; exact K'.map_source hz⟩
    · show K'.symm (Ψ₁.symm _) = z
      rw [e1, K'.left_inv hz]
  have hLs : ∀ q ∈ L.source, L q ∈ K'.source ∧ j' (K' (L q)) = q := fun q hq => by
    rw [OpenPartialHomeomorph.trans_source] at hq
    refine ⟨K'.map_target hq.2, ?_⟩
    show j' (K' (K'.symm (Ψ₁.symm q))) = q
    rw [K'.right_inv hq.2, ← q4, Ψ₁.right_inv hq.1]
  let G := (K.trans Ψ₀).trans L
  have hG : ∀ z, G z = L (j (K z)) := fun z => congrArg L (q2' _)
  have hGi : (B.kSuspStructure (-1)).IsIso (B'.kSuspStructure (-1)) G := (U.chart.trans q3).trans (q3'.symm.trans U'.chart.symm)
  have hoG : Susp.mk (F₁ x₀, 0) ∈ G.source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    refine ⟨⟨(k2 _ hO).1, hs _⟩, ?_⟩
    show Ψ₀ (K (Susp.mk (F₁ x₀, 0))) ∈ L.source
    rw [q2', (k2 _ hO).2, hΨp, ← (k2' _ hO').2]; exact (hL _ (k2' _ hO').1).1
  have hGo : G (Susp.mk (F₁ x₀, 0)) ∈ (Susp.O : Set (Susp S')) := by
    rw [hG, (k2 _ hO).2, hΨp, ← (k2' _ hO').2, (hL _ (k2' _ hO').1).2]; exact hO'
  obtain ⟨f, ρf, hρf, a, b, ha, hlo, hhi, hf, hgerm⟩ := SphereOfCollision.vertex_germ_eq_scaledSusp (-1) U.lifted U'.lifted hoG hO hGo hGi
  have hnear : ∀ y, ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), G (Susp.mk (y, s)) = Susp.mk (f y, ρf y * s) ∧ Susp.mk (y, s) ∈ G.source := fun y => by
    have hmk0 : Susp.mk (y, 0) = Susp.mk (F₁ x₀, 0) := Susp.eq_of_mem_O (x := Susp.mk (y, 0)) rfl hO
    have := (hc y).tendsto 0
    rw [hmk0] at this
    exact (this.eventually (hgerm.and (G.open_source.mem_nhds hoG))).filter_mono nhdsWithin_le_nhds
  have hfi := hf.isIso fun x => ha.trans_le (hlo x)
  -- on the past disc `f` is the identity
  have hf1 : ∀ x ∈ closure H₁, f (F₁ x) = F₁' x := fun x hx => by
    obtain ⟨k, hk, h1⟩ := hread x hx
    have hmk0' : Susp.mk (F₁' x, 0) ∈ K'.source := (k2' _ rfl).1
    have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), Susp.mk (F₁' x, k * s) ∈ K'.source := by
      have := (hc' (F₁' x) k).tendsto 0
      rw [mul_zero] at this
      exact (this.eventually (K'.open_source.mem_nhds hmk0')).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, l1, ⟨l2, -⟩, l3, l4⟩ := (h1.and ((hnear (F₁ x)).and (h3.and self_mem_nhdsWithin))).exists
    have l4 : 0 < s := l4
    rw [hG, l1, (hL _ l3).2] at l2
    exact (congrArg Prod.fst (Susp.eq_of_mk_eq_of_pos l2 (mul_pos hk l4))).symm
  have hf2 : ∀ y, ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), ∃ s', 0 < s' ∧ Susp.mk (f y, s') ∈ K'.source ∧ j (K (Susp.mk (y, s))) = j' (K' (Susp.mk (f y, s'))) := fun y => by
    filter_upwards [hnear y, self_mem_nhdsWithin] with s h1 h2
    have h3 := h1.2
    rw [OpenPartialHomeomorph.trans_source] at h3
    have h4 : Ψ₀ (K (Susp.mk (y, s))) ∈ L.source := h3.2
    rw [q2'] at h4
    refine ⟨ρf y * s, mul_pos (ha.trans_le (hlo y)) h2, ?_, ?_⟩
    · rw [← h1.1, hG]; exact (hLs _ h4).1
    · rw [← h1.1, hG, (hLs _ h4).2]
  obtain ⟨o1, o2, -, -⟩ := IsReplaced.parts_old Co.picture
  obtain ⟨o1', o2', -, -⟩ := IsReplaced.parts_old Co'.picture
  obtain ⟨u, hu, huf⟩ := exists_discMap_of_iso h₂ Co.disc₂ Co'.disc₂ o2.symm o2'.symm d₂ d₂' hfi
  refine ⟨u, hu, (iso_iff_of_discs h₁ h₂ Co Co' hε (isDiscMap_refl _) hu).1 ⟨f, hfi, hf1, huf⟩, fun x hx => ?_⟩
  have := hf2 (F₂ x)
  rwa [huf x hx] at this

/-- **What an isometry of two scatterings says of the gluings**, when it is the identity near the initial surface. -/
theorem scattering_of_isometry [T2Space N] [SecondCountableTopology N] (hN : A.IsParticleStructure) (hY : IsCauchySurfaceV A Y₀) (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (hε : ε ^ 2 = 1)
    (U : IsScattering A Y₀ R A₁ A₂ H₁ H₂ h ε B F₁ F₂ Ax e K p₀) (U' : IsScattering A Y₀ R A₁ A₂ H₁ H₂ h' ε B' F₁' F₂' Ax' e' K' p₀') {Ψ : X → X'} (hΨ : Ax.IsIsometricEmbedding Ax' Ψ)
    (hid : ∃ O : Set N, IsOpen O ∧ Y₀ ⊆ O ∧ ∀ x ∈ O, Ψ (e x) = e' x) :
    Ψ ∘ e = e' ∧ Ψ p₀ = p₀' ∧ ∃ u : OpenPartialHomeomorph Y Y, IsDiscMap A₂ A₂ H₂ H₂ u ∧ (∀ z : Z₁, (h' z : Y) = u (h z)) ∧
      ∀ x ∈ closure H₂, ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), ∃ s', 0 < s' ∧ Susp.mk (F₂' (u x), s') ∈ K'.source ∧ Ψ (K (Susp.mk (F₂ x, s))) = K' (Susp.mk (F₂' (u x), s')) := by
  haveI := U'.t2
  exact scattering_of_common hN hY h₁ h₂ hε U U' hΨ (IsIsometricEmbedding.id Ax') hid

/-- **The gluing is seen from before the collision.** If the isometry keeps the names of the outgoing particles, or if these are told apart by their angles, and the future disc is rigid, the two gluings are equal. -/
theorem gluing_eq_of_scattering [T2Space N] [SecondCountableTopology N] (hN : A.IsParticleStructure) (hY : IsCauchySurfaceV A Y₀) (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (hε : ε ^ 2 = 1)
    (U : IsScattering A Y₀ R A₁ A₂ H₁ H₂ h ε B F₁ F₂ Ax e K p₀) (U' : IsScattering A Y₀ R A₁ A₂ H₁ H₂ h' ε B' F₁' F₂' Ax' e' K' p₀') {Ψ : X → X'} (hΨ : Ax.IsIsometricEmbedding Ax' Ψ)
    (hid : ∃ O : Set N, IsOpen O ∧ Y₀ ⊆ O ∧ ∀ x ∈ O, Ψ (e x) = e' x) (hrig : IsRigid A₂ H₂)
    (hn : (∀ x ∈ H₂, x ∈ A₂.sing → ∃ᶠ s in 𝓝[>] (0 : ℝ≥0), ∃ s', 0 < s' ∧ Susp.mk (F₂' x, s') ∈ K'.source ∧ Ψ (K (Susp.mk (F₂ x, s))) = K' (Susp.mk (F₂' x, s'))) ∨
      ∀ x ∈ H₂ ∩ A₂.sing, ∀ y ∈ H₂ ∩ A₂.sing, (∀ α, HasParticle A₂ x α → HasParticle A₂ y α) → x = y) : h = h' := by
  obtain ⟨-, -, u, hu, h3, h4⟩ := scattering_of_isometry hN hY h₁ h₂ hε U U' hΨ hid
  have h5 : ∀ x ∈ closure H₂, u x = x := by
    rcases hn with hn | hn
    · refine hrig u hu fun x hx hxs => ?_
      obtain ⟨s, ⟨s₁, k1, k2, k3⟩, s₂, -, k5, k6⟩ := ((hn x hx hxs).and_eventually (h4 x (subset_closure hx))).exists
      have k7 := Susp.eq_of_mk_eq_of_pos (K'.injOn k2 k5 (k3.symm.trans k6)) k1
      obtain ⟨T', Co'⟩ := U'.collision
      have k8 : u x ∈ H₂ := by
        have := mem_image_of_mem u hx
        rwa [hu.image] at this
      exact (F₂'.injOn (Co'.source₂ (subset_closure hx)) (Co'.source₂ (subset_closure k8)) (congrArg Prod.fst k7)).symm
    · exact eq_of_angles hrig hn hu
  exact Homeomorph.ext fun z => Subtype.ext (by rw [h3 z, h5 _ (h₂.mem_closure.2 (Or.inr (h z).2))])

end Freedom

/-! ## 5. Any isometry, when several particles arrive -/

section Absolute

open GX.InteractionExtension
open GX.AnnulusIso (IsRegularSphere)
open GX.ScatterGlue

variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y] {A₁ : SingularHSStructure W} {A₂ : SingularHSStructure Y} {H₁ Z₁ : Set W} {H₂ Z₂ : Set Y} {ε : ℝ}
  {N N' : Type u} [TopologicalSpace N] [TopologicalSpace N'] {A : SingularKStructure (-1) N} {A' : SingularKStructure (-1) N'} {Y₀ : Set N} {Y₀' : Set N'} {R : W → ℝ≥0 → N} {R' : W → ℝ≥0 → N'}
  {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'}
  {F₁ : OpenPartialHomeomorph W S} {F₂ : OpenPartialHomeomorph Y S} {F₁' : OpenPartialHomeomorph W S'} {F₂' : OpenPartialHomeomorph Y S'} {X : Type v} {X' : Type v} [TopologicalSpace X] [TopologicalSpace X']
  {Ax : SingularKStructure (-1) X} {Ax' : SingularKStructure (-1) X'} {e : N → X} {e' : N' → X'} {K : OpenPartialHomeomorph (Susp S) X} {K' : OpenPartialHomeomorph (Susp S') X'} {p₀ : X} {p₀' : X'} {h h' : Z₁ ≃ₜ Z₂}

/-- **Any isometry sends the collision to the collision, and its directions to directions**: with no condition near an initial surface, there is an isomorphism `f` of the surfaces of directions, and the ray of `y` goes to the ray of `f y`. The initial data of the two scatterings can be different. -/
theorem iso_of_embedding (U : IsScattering A Y₀ R A₁ A₂ H₁ H₂ h ε B F₁ F₂ Ax e K p₀) (U' : IsScattering A' Y₀' R' A₁ A₂ H₁ H₂ h' ε B' F₁' F₂' Ax' e' K' p₀') {Ψ : X → X'} (hΨ : Ax.IsIsometricEmbedding Ax' Ψ) :
    Ψ p₀ = p₀' ∧ ∃ f : S ≃ₜ S', B.toSingular.IsIso B'.toSingular f.toOpenPartialHomeomorph ∧
      ∀ y, ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), ∃ s', 0 < s' ∧ Susp.mk (f y, s') ∈ K'.source ∧ Ψ (K (Susp.mk (y, s))) = K' (Susp.mk (f y, s')) := by
  haveI := U.t2
  haveI := U'.t2
  obtain ⟨T, Co⟩ := U.collision
  haveI : CompactSpace S := Co.regular.sphere.some.symm.compactSpace
  obtain ⟨y₀⟩ : Nonempty S := ⟨Co.regular.sphere.some.symm (Classical.arbitrary _)⟩
  obtain ⟨T', Co'⟩ := U'.collision
  haveI : CompactSpace S' := Co'.regular.sphere.some.symm.compactSpace
  obtain ⟨y₀'⟩ : Nonempty S' := ⟨Co'.regular.sphere.some.symm (Classical.arbitrary _)⟩
  obtain ⟨Ψ₀, q1, q2, q3⟩ := hΨ
  have q2' : ∀ x, Ψ₀ x = Ψ x := fun x => congrFun q2 x
  have hs : ∀ x, x ∈ Ψ₀.source := fun x => q1 ▸ mem_univ x
  have hΨp : Ψ p₀ = p₀' := by
    by_contra hne
    have h1 := isInteraction_of_isIso q3 (hs p₀) U.spacetime.interaction
    rw [q2'] at h1
    obtain ⟨k1, k2⟩ := isInteraction_iff.1 h1
    obtain ⟨L, tL, Γ, Δ, h2, -⟩ := U'.spacetime.particles _ k1 hne
    exact k2 ⟨k1, L, inferInstance, Γ, Δ, h2⟩
  refine ⟨hΨp, ?_⟩
  have hO : Susp.mk (y₀, 0) ∈ (Susp.O : Set (Susp S)) := rfl
  have hO' : Susp.mk (y₀', 0) ∈ (Susp.O : Set (Susp S')) := rfl
  let G := (K.trans Ψ₀).trans K'.symm
  have hG : ∀ z, G z = K'.symm (Ψ (K z)) := fun z => congrArg K'.symm (q2' _)
  have hGi : (B.kSuspStructure (-1)).IsIso (B'.kSuspStructure (-1)) G := (U.chart.trans q3).trans U'.chart.symm
  have hoG : Susp.mk (y₀, 0) ∈ G.source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    refine ⟨⟨(U.vertex _ hO).1, hs _⟩, ?_⟩
    show Ψ₀ (K (Susp.mk (y₀, 0))) ∈ K'.target
    rw [q2', (U.vertex _ hO).2, hΨp, ← (U'.vertex _ hO').2]; exact K'.map_source (U'.vertex _ hO').1
  have hGo : G (Susp.mk (y₀, 0)) ∈ (Susp.O : Set (Susp S')) := by
    rw [hG, (U.vertex _ hO).2, hΨp, ← (U'.vertex _ hO').2, K'.left_inv (U'.vertex _ hO').1]; exact hO'
  obtain ⟨f, ρf, hρf, a, b, ha, hlo, hhi, hf, hgerm⟩ := SphereOfCollision.vertex_germ_eq_scaledSusp (-1) U.lifted U'.lifted hoG hO hGo hGi
  refine ⟨f, hf.isIso fun x => ha.trans_le (hlo x), fun y => ?_⟩
  have hc : Continuous fun s : ℝ≥0 => Susp.mk (y, s) := Susp.continuous_mk.comp (continuous_const.prodMk continuous_id)
  have hmk0 : Susp.mk (y, 0) = Susp.mk (y₀, 0) := Susp.eq_of_mem_O (x := Susp.mk (y, 0)) rfl hO
  have h1 := hc.tendsto 0
  rw [hmk0] at h1
  filter_upwards [(h1.eventually (hgerm.and (G.open_source.mem_nhds hoG))).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s h2 h3
  have h4 := h2.2
  rw [OpenPartialHomeomorph.trans_source] at h4
  have h5 : Ψ₀ (K (Susp.mk (y, s))) ∈ K'.target := h4.2
  rw [q2'] at h5
  have h6 : K'.symm (Ψ (K (Susp.mk (y, s)))) = Susp.mk (f y, ρf y * s) := (hG _).symm.trans h2.1
  refine ⟨ρf y * s, mul_pos (ha.trans_le (hlo y)) h3, ?_, ?_⟩
  · rw [← h6]; exact K'.map_target h5
  · rw [← h6, K'.right_inv h5]

/-- The names of the particles of a disc are kept by `Ψ`, or they are told apart by their angles. In the second case nothing is asked of `Ψ`. -/
def KeepsNames (A : SingularHSStructure W) (H : Set W) (F : OpenPartialHomeomorph W S) (F' : OpenPartialHomeomorph W S') (K : OpenPartialHomeomorph (Susp S) X) (K' : OpenPartialHomeomorph (Susp S') X') (Ψ : X → X') : Prop :=
  (∀ x ∈ H, x ∈ A.sing → ∃ᶠ s in 𝓝[>] (0 : ℝ≥0), ∃ s', 0 < s' ∧ Susp.mk (F' x, s') ∈ K'.source ∧ Ψ (K (Susp.mk (F x, s))) = K' (Susp.mk (F' x, s'))) ∨
    ∀ x ∈ H ∩ A.sing, ∀ y ∈ H ∩ A.sing, (∀ α, HasParticle A x α → HasParticle A y α) → x = y

/-- An isometry of a rigid disc which comes from an isomorphism which keeps the names is the identity. -/
theorem eq_id_of_names {H : Set W} {A : SingularHSStructure W} {F : OpenPartialHomeomorph W S} {F' : OpenPartialHomeomorph W S'} {f : S ≃ₜ S'} (hs : closure H ⊆ F'.source) (hrig : IsRigid A H)
    {Ψ : X → X'}
    (hray : ∀ y, ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), ∃ s', 0 < s' ∧ Susp.mk (f y, s') ∈ K'.source ∧ Ψ (K (Susp.mk (y, s))) = K' (Susp.mk (f y, s')))
    (hn : KeepsNames A H F F' K K' Ψ) {u : OpenPartialHomeomorph W W} (hu : IsDiscMap A A H H u) (huf : ∀ x ∈ closure H, f (F x) = F' (u x)) : ∀ x ∈ closure H, u x = x := by
  rcases hn with hn | hn
  · refine hrig u hu fun x hx hxs => ?_
    obtain ⟨s, ⟨s₁, k1, k2, k3⟩, s₂, -, k5, k6⟩ := ((hn x hx hxs).and_eventually (hray (F x))).exists
    have k7 := Susp.eq_of_mk_eq_of_pos (K'.injOn k2 k5 (k3.symm.trans k6)) k1
    have k8 : u x ∈ H := by
      have := mem_image_of_mem u hx
      rwa [hu.image] at this
    have k9 : F' x = f (F x) := congrArg Prod.fst k7
    rw [huf x (subset_closure hx)] at k9
    exact (F'.injOn (hs (subset_closure hx)) (hs (subset_closure k8)) k9).symm
  · exact eq_of_angles hrig hn hu

/-- **The circle is absolute when both discs are rigid.** An isometry of a scattering into another one, with no condition near an initial surface, which keeps the names of the arriving and of the outgoing particles (or these are told apart by their angles): the two gluings are equal. -/
theorem gluing_eq_of_embedding (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (hε : ε ^ 2 = 1) (r₁ : IsRigid A₁ H₁) (r₂ : IsRigid A₂ H₂) (U : IsScattering A Y₀ R A₁ A₂ H₁ H₂ h ε B F₁ F₂ Ax e K p₀)
    (U' : IsScattering A' Y₀' R' A₁ A₂ H₁ H₂ h' ε B' F₁' F₂' Ax' e' K' p₀') {Ψ : X → X'} (hΨ : Ax.IsIsometricEmbedding Ax' Ψ) (hn₁ : KeepsNames A₁ H₁ F₁ F₁' K K' Ψ) (hn₂ : KeepsNames A₂ H₂ F₂ F₂' K K' Ψ) : h = h' := by
  obtain ⟨-, f, hfi, hray⟩ := iso_of_embedding U U' hΨ
  obtain ⟨T, Co⟩ := U.collision
  obtain ⟨T', Co'⟩ := U'.collision
  obtain ⟨d₁, d₂⟩ := lightDiscs Co.regular Co.picture
  obtain ⟨d₁', d₂'⟩ := lightDiscs Co'.regular Co'.picture
  obtain ⟨o1, o2, -, -⟩ := IsReplaced.parts_old Co.picture
  obtain ⟨o1', o2', -, -⟩ := IsReplaced.parts_old Co'.picture
  obtain ⟨u₁, hu₁, huf₁⟩ := exists_discMap_of_iso h₁ Co.disc₁ Co'.disc₁ o1.symm o1'.symm d₁ d₁' hfi
  obtain ⟨u₂, hu₂, huf₂⟩ := exists_discMap_of_iso h₂ Co.disc₂ Co'.disc₂ o2.symm o2'.symm d₂ d₂' hfi
  have e₁ := eq_id_of_names Co'.source₁ r₁ hray hn₁ hu₁ huf₁
  have e₂ := eq_id_of_names Co'.source₂ r₂ hray hn₂ hu₂ huf₂
  have h3 := (iso_iff_of_discs h₁ h₂ Co Co' hε hu₁ hu₂).1 ⟨f, hfi, huf₁, huf₂⟩
  refine Homeomorph.ext fun z => Subtype.ext ?_
  have h4 := h3 z
  rw [e₂ _ (h₂.mem_closure.2 (Or.inr (h z).2))] at h4
  rw [← h4, show hu₁.circ h₁ h₁ z = z from Subtype.ext (e₁ _ (h₁.mem_closure.2 (Or.inr z.2)))]

end Absolute

end GX.SurgerySeveral
