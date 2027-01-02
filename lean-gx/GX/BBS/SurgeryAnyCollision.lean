import GX.BBS.SurgeryAnyReading
import GX.BBS.SurgeryAnyAttach
import GX.BBS.InteractionExists
import GX.BBS.ScatterPairMore
import GX.BBS.SphereOfCollision

/-!
# A collision in the place of a point of a particle, and what the initial surface does not know

Research target `T-gx-surgery-any-collision` (`roadmap/roadmap.toml`), last file of four, for `thm:surgery` and `thm:freedom` of `lectures/particles/13-anti-de-sitter.tex`. No ledger label is claimed. 0 `sorry`.

> The scatterings `Σ_s`, `s ∈ ℝ/Θℤ` […] give a circle of spacetimes, which have the same initial surface, and no two of them are isometric by an isometry which extends `ψ` and respects the names of the particles. (`thm:freedom`)

## Main declarations (namespace `GX.SurgeryAnyCollision`)

* `surgery_any_collision`, **the surgery**. `M` is a globally hyperbolic AdS spacetime without collision, `Z` a Cauchy surface, `p` a point of a particle of angle `θ < 2π`, and no point of `Z` is after `p`. `Σ` is a causal, causally regular sphere with time-like singular points: one in the past disc, of angle `θ`,
  and at least two in the future disc. Then there is a spacetime with exactly one collision, in the place of `p`, with the surface of directions `Σ`, and `Z` is a Cauchy surface of it (`IsUniverse`): the particle breaks in any way, into any number of particles.
  `exists_universe`: the same for every angle `θ > 0`, from an isomorphism of the past discs.
* `IsUniverse`: what is not after `p` in `M` is embedded in the new spacetime, the rest is the future of the collision, and on the past disc the embedding is the identity. `IsAttached.notMem_iff`.
* `exists_iso_of_common`, **the freedom**: if a Hausdorff spacetime contains two such universes, with the same points near `Z`, the collisions are one point and there is an isomorphism `Σ → Σ'` which is the identity on the past disc.
* `IsBreaking`: the universe made with the gluing `h` of the past disc of the particle with a given future disc. `gluing_of_common`, `gluing_of_isometry`: then `h' = u ∘ h`, `u` an isometry of the future disc. `gluing_eq_of_isometry`: with the names, and a rigid future disc, `h = h'`.
  `exists_isometry_iff`, **the exact answer**: a universe with the gluing `h` has an isometry over `Z` into some universe with the gluing `h'` if and only if `h' = u ∘ h` for an isometry `u` of the future disc. « Some »: two universes with the
  same gluing need not be isometric, the size of what is added is not fixed.
* `exists_circle_of_universes`, **the circle**: a universe for each `s ∈ ℝ/θℤ`; two by two not isometric over `Z` with the names of the outgoing particles, for a rigid future disc; without names if their angles are different.
* `exists_half_turn`, `isBreaking_half_turn`: two outgoing particles of the same angle: without names, `s` and `s + θ/2` are the same universe.
* `instance_circle`, `instance_surgery`: `M = ℝ × ℍ²_θ`, every `θ ∈ ]0, 2π[`, and two outgoing particles: all the hypotheses of `exists_circle_of_universes` at once, and those of `surgery_any_collision`.

## The proof

*Freedom.* Two embeddings which agree near a Cauchy surface are equal, as in `GX.InteractionExists.IsCauchyExtension.embedding_unique`. The point `[y, s]`, `y` in the past disc, tends to the collision when `s → 0`, so the collisions correspond, and near them the isometry is `[y, r] ↦ [f y, ρ(y) r]`
(`GX.SphereOfCollision.vertex_germ_eq_scaledSusp`). Then `GX.ScatterGlue.iso_iff_of_discs`.
*The converse.* If `h' = u ∘ h`, the same spacetime is a universe for `h'`, with another chart at the collision.

## Hypothesis checklist

| the target | here |
|---|---|
| « any scattering of total angle `Θ` » | ⚠ one particle arrives, the one of `M`; any future disc. SCOPE (a) |
| « the initial surface before it » | ✓ every Cauchy surface `Z` without point after `p`; they exist, `exists_surface_before` |
| « with one past disc » | ✓ `IsUniverse.past`: the embeddings of the past disc are the same |
| « isomorphic over the initial surface only if the scatterings are the same » | ✓ up to an isometry of the future disc, which cannot be avoided: `exists_isometry_iff` |
| `M` | ✓ `IsParticleStructure`, `IsCauchySurfaceFor`; ⚠ Hausdorff and second countable (DEC-338 (a)) |

## SCOPE (disclosed)

* **(a) One arriving particle.** If several particles arrive, the past cone of `p` is changed and `Z`, which meets it, is not in the new spacetime: « the given initial surface is still a Cauchy surface » has no meaning, and another surface has to be built. Not here, except `exists_attached` (`SurgeryAnyAttach.lean`),
  which adds the future of any collision to a spacetime which has a place for it, and keeps its Cauchy surface.
* **(b) Rigid**: that a future disc of two particles is rigid is `GX.ScatterPair.isRigid_two`, with `GX.ScatterGlue.IsRigid.neg`. For three particles or more it is not proved.
* **(c)** The universes are not maximal; each has a maximal extension (`GX.InteractionExists.exists_maximal_extension`), and by `exists_iso_of_common` the extensions of two different ones are different.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. `eq_id_of_circle` follows `GX.ScatterGlue.eq_id_of_germ`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped NNReal
open GX.SphHemiCone GX.SurgeryKey GX.AdSCover GX.SurgeryExample GX.SurgerySlice GX.SliceFlat
open GX.SingularChartStructure GX.CylindricalRetract GX.CauchySmoothing GX.CollisionGlue GX.CollisionCauchy GX.ConeValue GX.InextensibleCurves
open GX.AnnulusNormalForm (leafSign leafSign_sq)

namespace GX.SurgeryAnyCollision

universe u v

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. A collision in the place of a point of a particle -/

section Main

open GX.InteractionExtension
open GX.AnnulusIso (IsRegularSphere)
open GX.ScatterGlue

variable {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {θ : ℝ} [hθ0 : Fact (0 < θ)] {β : Set Bool}
  {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} {V : Susp S → 𝕄} {δ r : ℝ}

/-- The ray to a point of the closed future cone stays in the tube. -/
theorem ray_mem_tube (h : IsModel B ω β J V) (hδr : δ ≤ r) (hr : r < Real.pi / 2) {y : S} {s : ℝ≥0} (hs : Susp.mk (y, s) ∈ tube V δ r) (hc : rd (V (Susp.mk (y, s))) ≤ tm (V (Susp.mk (y, s)))) {s' : ℝ≥0} (hs' : s' ≤ s) :
    Susp.mk (y, s') ∈ tube V δ r ∧ rd (V (Susp.mk (y, s'))) ≤ tm (V (Susp.mk (y, s'))) := by
  have hO0 : ∀ z ∈ (Susp.O : Set (Susp S)), z ∈ tube V δ r ∧ rd (V z) ≤ tm (V z) := fun z hz => by
    have h0 : 0 < δ := (abs_nonneg _).trans_lt hs.1
    refine ⟨?_, by rw [h.vertex hz, tm_zero, rd_zero]⟩
    show |tm (V z)| < δ ∧ rd (V z) < r
    rw [h.vertex hz, tm_zero, rd_zero, abs_zero]; exact ⟨h0, h0.trans_le hδr⟩
  rcases eq_zero_or_pos s' with h0 | h0
  · exact hO0 _ h0
  have hspos : 0 < s := h0.trans_le hs'
  obtain ⟨W, -, hW0, hVW⟩ := h.hom
  have e : ∀ t : ℝ≥0, 0 < t → V (Susp.mk (y, t)) = (t : ℝ) • W y := fun t ht => by
    rw [hVW, Susp.dir_mk_of_pos ht]; rfl
  have hsR : (0 : ℝ) < s := NNReal.coe_pos.2 hspos
  have hs'R : (0 : ℝ) < s' := NNReal.coe_pos.2 h0
  have hle : (s' : ℝ) ≤ s := NNReal.coe_le_coe.2 hs'
  have hδπ : δ < Real.pi / 2 := hδr.trans_lt hr
  have ht2 : |tm (V (Susp.mk (y, s)))| < Real.pi / 2 := hs.1.trans hδπ
  have hfut := isFutureCausal_of_rd_le hc (abs_lt.1 ht2).2
  rw [e s hspos] at hfut
  have hWc : Causal.Flat.IsFutureCausal (W y) := (isFutureCausal_smul hsR).1 hfut
  have ht1 : |tm (V (Susp.mk (y, s')))| < Real.pi / 2 := by
    rw [abs_tm_lt_iff] at ht2 ⊢
    rw [e s hspos, Causal.Flat.minkQ_smul] at ht2
    rw [e s' h0, Causal.Flat.minkQ_smul]
    refine ht2.trans_le (kStrX_strictAnti.antitone ?_)
    have h1 : (s' : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := pow_le_pow_left₀ hs'R.le hle 2
    nlinarith [hWc.2]
  have hmono : tm (V (Susp.mk (y, s'))) ≤ tm (V (Susp.mk (y, s))) := by
    rcases hle.eq_or_lt with h1 | h1
    · rw [NNReal.coe_injective h1]
    · have h2 := kle_kStraight_smul hWc h1 (mul_nonneg hs'R.le hsR.le)
      rw [← e s' h0, ← e s hspos] at h2
      rcases tm_lt_of_kle h2 ht1 ht2 with h3 | h3
      · rw [h3]
      · exact h3.le
  -- the closed future cone
  have hQ' : Causal.Flat.minkQ (V (Susp.mk (y, s'))) ≤ 0 := by
    rw [e s' h0, Causal.Flat.minkQ_smul]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hWc.2
  have ht0 : 0 ≤ tm (V (Susp.mk (y, s'))) := by
    by_contra hn
    have h3 := (tm_neg_iff _).1 (not_le.1 hn)
    rw [e s' h0] at h3
    have h4 : 0 ≤ (s' : ℝ) * (W y).1 := mul_nonneg hs'R.le hWc.1
    exact absurd h3 (not_lt.2 h4)
  have hcone : rd (V (Susp.mk (y, s'))) ≤ tm (V (Susp.mk (y, s'))) := by
    rcases hQ'.lt_or_eq with h1 | h1
    · have := (rd_lt_abs_tm_iff _).2 h1
      rw [abs_of_nonneg ht0] at this; exact this.le
    · -- on the light cone the two are equal
      have h2 : ∀ v : 𝕄, Causal.Flat.minkQ v = 0 → |tm v| < Real.pi / 2 → rd v = |tm v| := fun v hv hv' => by
        have k1 : |tm v| ≤ rd v := (abs_angle_le_iff v).2 hv.ge
        have k2 := adsRad_cos_tm v
        rw [hv, mul_zero, kStrX_of_nonpos le_rfl, sub_zero, Real.sqrt_one] at k2
        have k3 : Real.cos (rd v) = 1 / adsRad (adsConeLift 1 v).space := by
          show Real.cos (Real.arctan _) = _
          rw [Real.cos_arctan]; rfl
        have k4 : Real.cos (rd v) = Real.cos |tm v| := by
          rw [k3, Real.cos_abs]; exact (eq_div_of_mul_eq (adsRad_pos _).ne' (by rw [mul_comm]; exact k2)).symm
        exact Real.injOn_cos ⟨rd_nonneg v, by linarith [Real.arctan_lt_pi_div_two ‖(adsConeLift 1 v).space‖, Real.pi_pos, show rd v = Real.arctan ‖(adsConeLift 1 v).space‖ from rfl]⟩ ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩ k4
      rw [h2 _ h1 ht1, abs_of_nonneg ht0]
  have hlt : tm (V (Susp.mk (y, s))) < δ := (abs_lt.1 hs.1).2
  exact ⟨⟨by rw [abs_of_nonneg ht0]; linarith, by linarith⟩, hcone⟩

variable {N : Type u} [TopologicalSpace N] {A : SingularKStructure (-1) N} {Φ : OpenPartialHomeomorph (Susp S) N} {X : Type v} [TopologicalSpace X] {Ax : SingularKStructure (-1) X} {i : N → X}
  {K : OpenPartialHomeomorph (Susp S) X} {p₀ : X}

/-- **What is added is the future of the collision**: a point of `X` is not in `N` if and only if a causal curve goes from `p₀` to it. -/
theorem IsAttached.notMem_iff [CompactSpace S] (H : IsAttached A B V δ r Φ Ax i K p₀) (hP : IsPlace A B V δ r Φ) (h : IsModel B ω β J V) (hB : IsLiftedSingularHSSurface S B)
    (hI : ∀ x ∈ (Susp.O : Set (Susp S)), (B.kSuspStructure (-1)).IsInteraction x) (hcl : HasClause A) {o : Susp S} (ho : o ∈ (Susp.O : Set (Susp S))) {x : X} : x ∉ range i ↔ x ∈ Ax.causalFutureV p₀ := by
  have hoK : o ∈ K.source := by rw [H.source]; exact hP.mem_tube h ho
  have hp₀ : p₀ ∉ range i := fun h1 => by
    rw [← H.vertex o ho, H.mem_iff o hoK, h.vertex ho, tm_zero, rd_zero] at h1; exact lt_irrefl _ h1
  constructor
  · intro hx
    have hxK := (H.cover x).resolve_left hx
    have hz := H.tube_of hxK
    have hc : rd (V (K.symm x)) ≤ tm (V (K.symm x)) := by by_contra hh; exact hx ((H.mem_iff' hxK).2 (not_le.1 hh))
    set z := K.symm x with hzdef
    have hKz : K z = x := K.right_inv hxK
    rcases eq_zero_or_pos z.r with h0 | h0
    · have hCl := H.hasClause hP h hB hcl
      obtain ⟨γ, hγ, -, k1, k2⟩ := (CollisionCauchy.le_iff (by norm_num)).1 ((leCausality Ax).le_refl (show p₀ ∈ (⊤ : Opens X) from trivial))
      exact ⟨γ, hCl γ hγ, k1, by rw [k2, ← hKz, H.vertex z h0]⟩
    · have hzd : z.dir ∈ B.causPart true := by
        obtain ⟨v, hv⟩ := LiftedSingularHSStructure.exists_isRad (B := B) (ω := ω) h0
        have hfut := isFutureCausal_of_rd_le hc ((abs_lt.1 hz.1).2.trans (hP.pos.2.1.trans_lt hP.pos.2.2))
        have hQ : Causal.Flat.minkQ v ≤ 0 := by rw [← B.valQ_eq hv, ← h.quad]; exact hfut.2
        rcases minkQ_pos_or_isFutureCausal_or_neg v with h3 | h3 | h3
        · exact absurd hQ (not_le.2 h3)
        · exact (hv.causCone_iff h.rays true).1 h3
        · have h4 := h.sign false z (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨h0, (hv.causCone_iff h.rays false).1 h3⟩)
          have h5 := hfut.1
          simp only [leafSign, cond_false] at h4; linarith
      have hz0 : (0 : ℝ) < z.r := NNReal.coe_pos.2 h0
      have hown := LiftedSingularHSStructure.isOwnCurve_rayCurve_kle hB hzd hz0
      have hint : ∀ x ∈ (Susp.O : Set (Susp S)), ¬ (B.kSuspStructure (-1)).IsSingLinePoint x := fun x hx => (isInteraction_iff.1 (hI x hx)).2
      have hcur := hown.isCurveV hB hint
      have hrad : ∀ s ∈ Icc (0 : ℝ) 1, LiftedSingularHSStructure.rayCurve true z.dir z.r s ∈ K.source := fun s hs => by
        rw [H.source]
        refine (ray_mem_tube h hP.pos.2.1 hP.pos.2.2 (y := z.dir) (s := z.r) (by rw [Susp.mk_dir_r]; exact hz) (by rw [Susp.mk_dir_r]; exact hc) ?_).1
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (GammaLinkCircle.DevData.radPar_nonneg true hz0 hs)]
        show GammaLinkCircle.DevData.radPar true z.r s ≤ z.r
        simp only [GammaLinkCircle.DevData.radPar, if_true]
        nlinarith [hs.2]
      refine ⟨K ∘ LiftedSingularHSStructure.rayCurve true z.dir z.r, isCurveV_of_isIso H.iso hcur hrad, ?_, ?_⟩
      · refine H.vertex _ ?_
        show Real.toNNReal _ = 0
        simp [GammaLinkCircle.DevData.radPar]
      · show K (Susp.mk (z.dir, Real.toNNReal _)) = x
        simp only [GammaLinkCircle.DevData.radPar, if_true, one_mul, Real.toNNReal_coe]
        rw [Susp.mk_dir_r, hKz]
  · rintro ⟨γ, hγ, h0, h1⟩ hx
    exact hp₀ (h0 ▸ H.past_set hP h hγ (h1.symm ▸ hx) 0 ⟨le_rfl, zero_le_one⟩)

end Main

/-! ## 2. The theorem, for one arriving particle -/

section Universe

open GX.InteractionExtension
open GX.AnnulusIso (IsRegularSphere)
open GX.ScatterGlue

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {Z : Set M} {p : M} {θ : ℝ} [hθ0 : Fact (0 < θ)] {ψ : OpenPartialHomeomorph M (ParticleSpace θ)}

/-- **A universe with the collision `Σ` in the place of `p`.** `M` is a spacetime without collision, `Z` a Cauchy surface, `p` a point, `ψ` a chart at `p` into the model of a particle; `N₀` is the part of `M` which is not
after `p`. `X` is a spacetime with one collision `p₀`, which has the surface of directions `Σ`; `e` embeds `N₀` in `X`, and what is not in the image is the future of `p₀`; the surface `Z`, which is in `N₀`, is a Cauchy surface of `X`.
`K` reads a neighbourhood of the vertex of `e(Σ)` in `X`. `past`: on the closed past disc `H` of `Σ`, which `P` identifies with the one of `p`, the embedding is the identity: the point `[y, s]` near `p₀` is the point `[P y, ρ(y) s]` near `p`, for one
positive function `ρ`. -/
structure IsUniverse (A : SingularKStructure (-1) M) (C : Causal.Causality M) (Z : Set M) (p : M) (ψ : OpenPartialHomeomorph M (ParticleSpace θ)) (N₀ : Opens M) {S : Type} [TopologicalSpace S]
    (B : LiftedSingularHSStructure S) (H : Set S) (P : OpenPartialHomeomorph S (BiSusp (AddCircle θ))) {X : Type u} [TopologicalSpace X] (Ax : SingularKStructure (-1) X) (e : N₀ → X)
    (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X) : Prop where
  mem : ∀ x, x ∈ N₀ ↔ ¬ C.le ⊤ p x
  t2 : T2Space X
  countable : SecondCountableTopology X
  spacetime : IsOneInteractionSpacetime Ax p₀
  emb : (A.restrictOpens N₀).IsIsometricEmbedding Ax e
  after : ∀ x, x ∉ range e ↔ x ∈ Ax.causalFutureV p₀
  subset : Z ⊆ N₀
  common : IsCauchySurfaceV (A.restrictOpens N₀) (Subtype.val ⁻¹' Z)
  cauchy : IsCauchySurfaceV Ax (e '' (Subtype.val ⁻¹' Z))
  clause : HasClause Ax
  chart : (B.kSuspStructure (-1)).IsIso Ax K
  vertex : ∀ z ∈ (Susp.O : Set (Susp S)), z ∈ K.source ∧ K z = p₀
  past : ∃ ρ : S → ℝ≥0, (∀ y, 0 < ρ y) ∧ ∀ y ∈ closure H, ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), ∃ x : N₀, K (Susp.mk (y, s)) = e x ∧ (x : M) = ψ.symm (modelEmb θ (Susp.mk (P y, ρ y * s)))

/-- The past disc of a particle of angle `θ`. -/
def pastDisc (θ : ℝ) [Fact (0 < θ)] : Set (BiSusp (AddCircle θ)) := (coneApexDevData θ).suspStructure.hypPart false

/-- **A collision in the place of a point of a particle.** `M` is globally hyperbolic without collision, `Z` is a Cauchy surface, `p` is a point of a particle of angle `θ` (`ψ` is a chart at `p`), and no point of `Z` is after `p`. Let `Σ` be any
scattering whose past disc is the one of a particle of angle `θ`: one particle arrives, and it breaks in any way, into any number of particles. Then there is a spacetime with one collision, whose surface of directions is `Σ`, in the place of `p`, in
which `Z` is still a Cauchy surface (`IsUniverse`). -/
theorem exists_universe [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) (hZ : A.IsCauchySurfaceFor C Z) {r₀ : ℝ} (hT : IsConeTube A C ψ p r₀) (hp : ∀ z ∈ Z, ¬ C.le ⊤ p z)
    {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} (hB : IsLiftedSingularHSSurface S B) (hreg : IsRegularSphere B.toSingular) {T Hm Hp Cm Cp : Set S}
    (hP : Thierry.RegularPicture B.toSingular T Hm Hp Cm Cp) (hI : ∀ x ∈ (Susp.O : Set (Susp S)), (B.kSuspStructure (-1)).IsInteraction x)
    {P : OpenPartialHomeomorph S (BiSusp (AddCircle θ))} (h₁ : IsDiscMap B.toSingular (coneApexDevData θ).suspStructure Hm (pastDisc θ) P) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (Ax : SingularKStructure (-1) X) (e : notAfter hA hZ p → X) (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X), IsUniverse A C Z p ψ (notAfter hA hZ p) B Hm P Ax e K p₀ := by
  haveI : CompactSpace S := hreg.sphere.some.symm.compactSpace
  haveI : T2Space S := hB.1.t2Space
  have hE := LiftedSingularHSStructure.isSingularKSpacetime (-1) hB hreg.sphere.some
  haveI : T2Space (Susp S) := hE.1.t2Space
  obtain ⟨ω, hω⟩ := LiftedSingularHSStructure.exists_isRayDir hB
  have hAM : IsSingularAdSSpacetime M A := hA.isSingularAdSSpacetime
  -- `Σ` and the surface of directions of `p`, off the future discs
  have hreg' := AnnulusIso.isRegularSphere_susp (coneApexDevData θ) apex_pt_mem
  obtain ⟨T', Hm', Hp', Cm', Cp', hP'⟩ := hreg'.exists_picture
  have hHm' : pastDisc θ = Hm' := (IsReplaced.parts_old hP').1
  have hHp' := (IsReplaced.parts_old hP').2.1
  have hHm := (IsReplaced.parts_old hP).1
  have hHp := (IsReplaced.parts_old hP).2.1
  rw [hHm'] at h₁
  obtain ⟨χ, c1, c2, c3, c4⟩ := exists_half_iso hreg hP hreg' hP' h₁
  obtain ⟨D, m₀, J₀, ρ, hR, hDχ, hρ, hJ₀⟩ := exists_reading_of_iso (β := {true}) hB hreg hω c1 (fun y hy => ⟨true, rfl, hHp ▸ c2 y hy⟩) fun x hx => ⟨true, rfl, hHp' ▸ c3 x hx⟩
  obtain ⟨V, D', hD', hD'D, hD'f, h⟩ := exists_model hB hω hreg.timelike hR
  set J := J₀.restrOpen (suspCone D') hD' with hJ
  have hβ : ∀ b ∈ ({true} : Set Bool), b = true := fun b hb => hb
  -- the place
  have hr₀ := hT.small.1
  have hx₀ : ψ.symm (-(r₀ / 2), (apex : SphHemiCone θ)) ∈ notAfter hA hZ p ∧ ψ.symm (-(r₀ / 2), (apex : SphHemiCone θ)) ∈ ψ.source ∧ ψ (ψ.symm (-(r₀ / 2), (apex : SphHemiCone θ))) = (-(r₀ / 2), apex) := by
    have hrad0 : rad (apex : SphHemiCone θ) = 0 := rad_eq_zero.2 rfl
    have h1 : ((-(r₀ / 2), apex) : ParticleSpace θ) ∈ ψ.target := hT.target ⟨by show |(-(r₀ / 2))| ≤ r₀; rw [abs_neg, abs_of_pos (by linarith)]; linarith, by show rad apex ≤ r₀; rw [hrad0]; exact hr₀.le⟩
    refine ⟨?_, ψ.map_target h1, ψ.right_inv h1⟩
    rw [mem_notAfter, hT.cone _ (ψ.map_target h1) (by rw [ψ.right_inv h1]; show |(-(r₀ / 2))| ≤ r₀; rw [abs_neg, abs_of_pos (by linarith)]; linarith) (by rw [ψ.right_inv h1]; show rad apex ≤ r₀; rw [hrad0]; exact hr₀.le), ψ.right_inv h1]
    show ¬ rad (apex : SphHemiCone θ) ≤ -(r₀ / 2)
    rw [hrad0]; linarith
  have hN : Nonempty (notAfter hA hZ p) := ⟨⟨_, hx₀.1⟩⟩
  obtain ⟨Φ, hPl, hΦ, hreach⟩ := exists_place (hZ := hZ) hT h hβ hr₀ le_rfl le_rfl hN
  have hΦne : Φ.source.Nonempty := by
    obtain ⟨z, hz, -⟩ := hreach ⟨_, hx₀.1⟩ hx₀.2.1 (by rw [hx₀.2.2]; show |(-(r₀ / 2))| < r₀; rw [abs_neg, abs_of_pos (by linarith)]; linarith) (by
      rw [hx₀.2.2]; show rad (apex : SphHemiCone θ) < r₀; rw [show rad (apex : SphHemiCone θ) = 0 from rad_eq_zero.2 rfl]; exact hr₀)
    exact ⟨z, hz⟩
  haveI : Nonempty S := by obtain ⟨z, -⟩ := hΦne; exact ⟨z.dir⟩
  have hO : Susp.mk (Classical.arbitrary S, 0) ∈ (Susp.O : Set (Susp S)) := rfl
  obtain ⟨X, tX, Ax, i, K, p₀, H⟩ := exists_attached (hAM.restrictOpens (notAfter hA hZ p)) hB hreg.sphere h hI hPl hΦne
  haveI : T2Space X := H.spacetime.1.t2Space
  have hAN : (A.restrictOpens (notAfter hA hZ p)).IsParticleStructure := hA.restrictOpens
  have hclN : HasClause (A.restrictOpens (notAfter hA hZ p)) := hasClause_of_particles hAN
  have hZN : Z ⊆ notAfter hA hZ p := fun z hz => hp z hz
  have hZV : IsCauchySurfaceV A Z := (isCauchySurfaceV_iff (by norm_num) hA.not_isInteraction hZ.1).2 hZ
  have hcom : IsCauchySurfaceV (A.restrictOpens (notAfter hA hZ p)) (Subtype.val ⁻¹' Z) := by
    refine isCauchySurfaceV_part (hasClause_of_particles hA) hZV (A.isIsometricEmbedding_restrictOpens _) (by rw [Subtype.range_coe]; exact hZN) false fun γ hγ h0 s hs => ?_
    rw [Subtype.range_coe] at h0 ⊢
    refine fun h1 => h0 (C.le_trans h1 ?_)
    have hγ' : A.IsCurveV (KLe (-1)) fun t => γ (1 - t) := hγ
    have h2 := le_of_curve hZ.1 hγ'.1 (s := 0) (s' := 1) le_rfl zero_le_one le_rfl
    have h3 := le_of_curve hZ.1 hγ'.1 (s := 1 - s) (s' := 1) (by linarith [hs.2]) (by linarith [hs.1]) le_rfl
    simpa using h3
  have hHmne : (B.toSingular.hypPart false).Nonempty := by
    rw [hHm]; obtain ⟨φ⟩ := hP.disc_past.2; exact ⟨_, (φ.symm 0).2⟩
  refine ⟨X, tX, Ax, i, K, p₀, fun x => Iff.rfl, inferInstance, H.countable, ⟨H.spacetime, H.interaction, fun x hx hne => ?_⟩, H.emb, fun x => H.notMem_iff hPl h hB hI hclN hO, hZN, hcom,
    H.isCauchySurfaceV hPl h hB hreg.timelike hI hHmne hclN hcom (eventually_notMem hT h hβ le_rfl le_rfl hPl hΦ hZ.2.1.1 hp), H.hasClause hPl h hB hclN, H.iso, fun z hz => ⟨by rw [H.source]; exact hPl.mem_tube h hz, H.vertex z hz⟩, ρ, hρ, fun y hy => ?_⟩
  · by_cases hxi : x ∈ range i
    · obtain ⟨n, rfl⟩ := hxi
      obtain ⟨χe, k1, k2, k3⟩ := H.emb
      have k4 : n ∈ χe.source := k1 ▸ mem_univ n
      have k5 : χe n = i n := congrFun k2 n
      obtain ⟨L, tL, Γ, Δ, l1, l2⟩ := hAN n ((k3.1 n k4).1 (k5.symm ▸ hx))
      refine ⟨L, tL, Γ, Δ, isSingLinePointVia_of_isIso k3.symm (by rw [← k5]; exact χe.map_source k4) ?_, l2⟩
      rw [← k5, χe.left_inv k4]; exact l1
    · have hxK := (H.cover x).resolve_left hxi
      have k1 := K.map_target hxK
      have k2 := K.right_inv hxK
      have hzO : K.symm x ∉ (Susp.O : Set (Susp S)) := fun h1 => hne (k2.symm.trans (H.vertex _ h1))
      have hr := Susp.notMem_O_iff.1 hzO
      have hσ : (K.symm x).dir ∈ B.sing := (LiftedSingularHSStructure.mem_kSuspSing_iff_dir (κ := -1) hr).1 ((H.iso.1 _ k1).1 (k2.symm ▸ hx))
      obtain ⟨L, tL, Γ, Δ, l1, l2⟩ := BigBangFuture.exists_ray_link hB (-1) hσ
      obtain ⟨b, hb⟩ := hreg.timelike _ hσ
      exact ⟨L, tL, Γ, Δ, isSingLinePointVia_of_isIso H.iso.symm hxK (l2 _ (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, rfl⟩)),
        minkQ_lt_zero_of_mem_hypPiece ((SingularHSStructure.mem_singPiece_hypPiece_iff.1 hb).2 L tL Γ l1)⟩
  · obtain ⟨d₁, d₂⟩ := lightDiscs hreg hP
    have hyc : y ∈ B.causPart false := by
      rcases d₁.mem_closure.1 hy with h2 | h2
      · exact Or.inl (hHm ▸ h2)
      · exact Or.inr (Or.inl (d₁.subset_bd h2))
    have hyp : y ∉ B.toSingular.hypPart true := fun h2 => by
      rcases d₁.mem_closure.1 hy with h3 | h3
      · exact Set.disjoint_left.1 B.toSingular.disjoint_hypPart h2 (hHm ▸ h3)
      · exact d₁.subset_photon h3 (Or.inl (Or.inl h2))
    have hc : Continuous fun s : ℝ≥0 => Susp.mk (y, s) := Susp.continuous_mk.comp (continuous_const.prodMk continuous_id)
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), Susp.mk (y, s) ∈ tube V r₀ r₀ :=
      ((hc.tendsto 0).eventually ((isOpen_tube h).mem_nhds (hPl.mem_tube h (show Susp.mk (y, 0) ∈ (Susp.O : Set (Susp S)) from rfl)))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hev, self_mem_nhdsWithin] with s h2 hs
    have hs : 0 < s := hs
    have hd : (Susp.mk (y, s) : Susp S).dir = y := Susp.dir_mk_of_pos hs
    have h3 : Susp.mk (y, s) ∈ Φ.source := by
      rw [hPl.source]
      have h4 := h.sign false (Susp.mk (y, s)) (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hs, by rw [hd]; exact hyc⟩)
      simp only [leafSign, cond_false] at h4
      exact ⟨h2, ((tm_neg_iff _).2 (by linarith)).trans_le (rd_nonneg _)⟩
    obtain ⟨h4, h5⟩ := hΦ _ h3
    refine ⟨Φ (Susp.mk (y, s)), H.glue _ h3, h5.trans (congrArg ψ.symm ?_)⟩
    have h6 : Susp.mk (y, s) ∈ J₀.source := by rw [hJ, OpenPartialHomeomorph.restrOpen_source] at h4; exact h4.1
    have h7 : J (Susp.mk (y, s)) = J₀ (Susp.mk (y, s)) := rfl
    rw [h7, hJ₀ _ h6, hd, (c4 y hy).2]; rfl

end Universe

/-! ## 3. What the initial surface does not know -/

section Freedom

open GX.InteractionExtension GX.InteractionMaximal
open GX.AnnulusIso (IsRegularSphere)
open GX.ScatterGlue

/-- **Two isometric embeddings of a spacetime which agree near a Cauchy surface are equal.** -/
theorem embedding_eq_of_near {N : Type u} {Y : Type v} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [TopologicalSpace Y] [T2Space Y] {A : SingularKStructure (-1) N} {𝒴 : SingularKStructure (-1) Y}
    (hN : IsSingularAdSSpacetime N A) (hL : HasParticleLines A) {Z : Set N} (hZ : IsCauchySurfaceV A Z) {φ φ' : N → Y} (hφ : A.IsIsometricEmbedding 𝒴 φ) (hφ' : A.IsIsometricEmbedding 𝒴 φ')
    (h : ∀ z ∈ Z, φ =ᶠ[𝓝 z] φ') : φ = φ' := by
  set W := interior {y | φ y = φ' y}
  have hWc : IsClopen W := ⟨hφ.isClosed_interior_eqSet hφ' (InteractionExists.dense_reg hN hL) fun x _ => by
    obtain ⟨V, -, h1, h2, h3⟩ := InteractionExists.exists_connected_reg hN hL x univ_mem
    exact ⟨V, h1, h2, h3.isPreconnected⟩, isOpen_interior⟩
  have hZW : Z ⊆ W := fun z hz => mem_interior_iff_mem_nhds.2 (h z hz)
  have hcl := InteractionClauseCauchy.hasClause_of_cauchy hN hL hZ
  have key : ∀ x y : N, (leCausality A).le ⊤ x y → (x ∈ W ↔ y ∈ W) := fun x y hxy => by
    obtain ⟨γ, hγ, -, rfl, rfl⟩ := (CollisionCauchy.le_iff (by norm_num)).1 hxy
    have hpre := isPreconnected_Icc.image γ hγ.1
    have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    exact ⟨fun h1 => hpre.subset_isClopen hWc ⟨_, ⟨0, i0, rfl⟩, h1⟩ ⟨1, i1, rfl⟩, fun h1 => hpre.subset_isClopen hWc ⟨_, ⟨1, i1, rfl⟩, h1⟩ ⟨0, i0, rfl⟩⟩
  funext y
  have hy : y ∈ W := by
    rcases before_or_after hcl hZ y with ⟨s, hs, h1⟩ | ⟨s, hs, h1⟩
    · exact (key _ _ h1).2 (hZW hs)
    · exact (key _ _ h1).1 (hZW hs)
  exact interior_subset (s := {y | φ y = φ' y}) hy

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {Z : Set M} {p : M} {θ : ℝ} [hθ0 : Fact (0 < θ)] {ψ : OpenPartialHomeomorph M (ParticleSpace θ)}
  {N₀ : Opens M} {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'} {H Y : Set S} {H' Y' : Set S'}
  {P : OpenPartialHomeomorph S (BiSusp (AddCircle θ))} {P' : OpenPartialHomeomorph S' (BiSusp (AddCircle θ))} {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X']
  {Ax : SingularKStructure (-1) X} {Ax' : SingularKStructure (-1) X'} {e : N₀ → X} {e' : N₀ → X'} {K : OpenPartialHomeomorph (Susp S) X} {K' : OpenPartialHomeomorph (Susp S') X'} {p₀ : X} {p₀' : X'}

/-- **The freedom at a collision.** Two universes with the same spacetime `M` before the collision, the same initial surface `Z`, the same point `p` and the same past disc, and two scatterings `Σ`, `Σ'`. Suppose that a Hausdorff spacetime `Q` contains both, by isometric embeddings `j`, `j'`
which agree near `Z`. Then they agree on all that is not after `p`, the two collisions are one point, and there is an isomorphism `f` from `Σ` to `Σ'` which is the identity on the past disc: `f` is the map of the directions at the collision, the ray of `y` is the ray of `f y`. -/
theorem exists_iso_of_common [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) [CompactSpace S] [CompactSpace S'] (hB : IsLiftedSingularHSSurface S B) (hB' : IsLiftedSingularHSSurface S' B')
    (U : IsUniverse A C Z p ψ N₀ B H P Ax e K p₀) (U' : IsUniverse A C Z p ψ N₀ B' H' P' Ax' e' K' p₀') (hne : H.Nonempty) (hH : P '' closure H = P' '' closure H')
    {Q : Type v} [TopologicalSpace Q] [T2Space Q] {AQ : SingularKStructure (-1) Q} {j : X → Q} {j' : X' → Q} (hj : Ax.IsIsometricEmbedding AQ j) (hj' : Ax'.IsIsometricEmbedding AQ j') (hid : ∃ W : Set M, IsOpen W ∧ Z ⊆ W ∧ ∀ x : N₀, (x : M) ∈ W → j (e x) = j' (e' x)) :
    j ∘ e = j' ∘ e' ∧ j p₀ = j' p₀' ∧ ∃ f : S ≃ₜ S', B.toSingular.IsIso B'.toSingular f.toOpenPartialHomeomorph ∧ (∀ y ∈ closure H, f y ∈ closure H' ∧ P' (f y) = P y) ∧
      ∀ y, ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), ∃ s', 0 < s' ∧ Susp.mk (f y, s') ∈ K'.source ∧ j (K (Susp.mk (y, s))) = j' (K' (Susp.mk (f y, s'))) := by
  haveI := U.t2
  haveI := U'.t2
  have hpart : (A.restrictOpens N₀).IsParticleStructure := hA.restrictOpens
  have he : j ∘ e = j' ∘ e' := by
    obtain ⟨W, hW, hZW, h1⟩ := hid
    refine embedding_eq_of_near hpart.isSingularAdSSpacetime (fun x hx _ => hpart x hx) U.common (hj.comp U.emb) (hj'.comp U'.emb) fun z hz => ?_
    filter_upwards [(hW.preimage continuous_subtype_val).mem_nhds (hZW hz)] with x hx using h1 x hx
  obtain ⟨ρ, k3, k4⟩ := U.past
  obtain ⟨ρ', k3', k4'⟩ := U'.past
  have k1 := U.chart
  have k2 := U.vertex
  have k1' := U'.chart
  have k2' := U'.vertex
  -- the two readings near the vertices
  have hread : ∀ y ∈ closure H, ∃ y' ∈ closure H', P' y' = P y ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), j (K (Susp.mk (y, s))) = j' (K' (Susp.mk (y', ρ y / ρ' y' * s))) := fun y hy => by
    obtain ⟨y', hy', hyy⟩ : P y ∈ P' '' closure H' := hH ▸ mem_image_of_mem P hy
    refine ⟨y', hy', hyy, ?_⟩
    have hk : 0 < ρ y / ρ' y' := div_pos (k3 y) (k3' y')
    have ht : Tendsto (fun s : ℝ≥0 => ρ y / ρ' y' * s) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ≥0 => ρ y / ρ' y' * s) (𝓝 0) (𝓝 (ρ y / ρ' y' * 0)) := (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hk hs
    filter_upwards [k4 y hy, ht.eventually (k4' y' hy')] with s h1 h2
    obtain ⟨x, h3, h4⟩ := h1
    obtain ⟨x', h5, h6⟩ := h2
    have hxx : x = x' := Subtype.ext (by
      rw [h4, h6, hyy, ← mul_assoc, mul_div_cancel₀ _ (k3' y').ne'])
    rw [h3, h5, ← hxx]; exact congrFun he x
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨y₀', -, -, hlim⟩ := hread y₀ (subset_closure hy₀)
  have hO : Susp.mk (y₀, 0) ∈ (Susp.O : Set (Susp S)) := rfl
  have hO' : Susp.mk (y₀', 0) ∈ (Susp.O : Set (Susp S')) := rfl
  have hc : ∀ (y : S), Continuous fun s : ℝ≥0 => Susp.mk (y, s) := fun y => Susp.continuous_mk.comp (continuous_const.prodMk continuous_id)
  have hc' : ∀ (y : S') (k : ℝ≥0), Continuous fun s : ℝ≥0 => Susp.mk (y, k * s) := fun y k => Susp.continuous_mk.comp (continuous_const.prodMk (continuous_const.mul continuous_id))
  have hΨp : j p₀ = j' p₀' := by
    have h1 : Tendsto (fun s : ℝ≥0 => j (K (Susp.mk (y₀, s)))) (𝓝[>] 0) (𝓝 (j p₀)) := by
      have h2 : ContinuousAt K (Susp.mk (y₀, 0)) := K.continuousAt (k2 _ hO).1
      have h3 := (hj.isOpenEmbedding.continuous.tendsto _).comp (h2.tendsto.comp ((hc y₀).tendsto 0))
      rw [(k2 _ hO).2] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ≥0 => j' (K' (Susp.mk (y₀', ρ y₀ / ρ' y₀' * s)))) (𝓝[>] 0) (𝓝 (j' p₀')) := by
      have h3 : ContinuousAt K' (Susp.mk (y₀', 0)) := K'.continuousAt (k2' _ hO').1
      have h4 : Tendsto (fun s : ℝ≥0 => Susp.mk (y₀', ρ y₀ / ρ' y₀' * s)) (𝓝 0) (𝓝 (Susp.mk (y₀', 0))) := by
        have := (hc' y₀' (ρ y₀ / ρ' y₀')).tendsto 0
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
  have hGi : (B.kSuspStructure (-1)).IsIso (B'.kSuspStructure (-1)) G := (k1.trans q3).trans (q3'.symm.trans k1'.symm)
  have hoG : Susp.mk (y₀, 0) ∈ G.source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    refine ⟨⟨(k2 _ hO).1, hs _⟩, ?_⟩
    show Ψ₀ (K (Susp.mk (y₀, 0))) ∈ L.source
    rw [q2', (k2 _ hO).2, hΨp, ← (k2' _ hO').2]; exact (hL _ (k2' _ hO').1).1
  have hGo : G (Susp.mk (y₀, 0)) ∈ (Susp.O : Set (Susp S')) := by
    rw [hG, (k2 _ hO).2, hΨp, ← (k2' _ hO').2, (hL _ (k2' _ hO').1).2]; exact hO'
  obtain ⟨f, ρf, hρf, a, b, ha, hlo, hhi, hf, hgerm⟩ := SphereOfCollision.vertex_germ_eq_scaledSusp (-1) hB hB' hoG hO hGo hGi
  have hnear : ∀ y, ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), G (Susp.mk (y, s)) = Susp.mk (f y, ρf y * s) ∧ Susp.mk (y, s) ∈ G.source := fun y => by
    have hmk0 : Susp.mk (y, 0) = Susp.mk (y₀, 0) := Susp.eq_of_mem_O (x := Susp.mk (y, 0)) rfl hO
    have := (hc y).tendsto 0
    rw [hmk0] at this
    exact (this.eventually (hgerm.and (G.open_source.mem_nhds hoG))).filter_mono nhdsWithin_le_nhds
  refine ⟨f, hf.isIso fun x => ha.trans_le (hlo x), fun y hy => ?_, fun y => ?_⟩
  · obtain ⟨y', hy', hyy, h1⟩ := hread y hy
    have hmk0' : Susp.mk (y', 0) ∈ K'.source := (k2' _ rfl).1
    have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), Susp.mk (y', ρ y / ρ' y' * s) ∈ K'.source := by
      have := (hc' y' (ρ y / ρ' y')).tendsto 0
      rw [mul_zero] at this
      exact (this.eventually (K'.open_source.mem_nhds hmk0')).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, l1, ⟨l2, -⟩, l3, l4⟩ := (h1.and ((hnear y).and (h3.and self_mem_nhdsWithin))).exists
    have l4 : 0 < s := l4
    rw [hG, l1, (hL _ l3).2] at l2
    have l6 := Susp.eq_of_mk_eq_of_pos l2 (mul_pos (div_pos (k3 y) (k3' y')) l4)
    have l7 : y' = f y := congrArg Prod.fst l6
    rw [← l7]; exact ⟨hy', hyy⟩
  · filter_upwards [hnear y, self_mem_nhdsWithin] with s h1 h2
    have h3 := h1.2
    rw [OpenPartialHomeomorph.trans_source] at h3
    have h4 : Ψ₀ (K (Susp.mk (y, s))) ∈ L.source := h3.2
    rw [q2'] at h4
    refine ⟨ρf y * s, mul_pos (ha.trans_le (hlo y)) h2, ?_, ?_⟩
    · rw [← h1.1, hG]; exact (hLs _ h4).1
    · rw [← h1.1, hG, (hLs _ h4).2]

end Freedom

/-! ## 4. The circle of universes -/

section Circle

open GX.InteractionExtension
open GX.AnnulusIso (IsRegularSphere)
open GX.EndsProjective (HasHolonomy)
open GX.ScatterGlue

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {Z : Set M} {p : M}

/-- At a point of a particle there is a small tube in which the future of the point is its closed cone. -/
theorem exists_coneTube [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) (hG : A.IsGloballyHyperbolicFor C) {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData}
    (hv : A.IsSingLinePointVia p Δ) (hQ : Causal.Flat.minkQ (Γ.pt : 𝕄) < 0) {θ : ℝ} [Fact (0 < θ)] (hθ : Γ.coneAngle = θ) :
    ∃ (ψ : OpenPartialHomeomorph M (ParticleSpace θ)) (r₀ : ℝ), IsConeTube A C ψ p r₀ := by
  obtain ⟨ψ, h1, -, h2, h3⟩ := ParticleChart.exists_isIso_particle hv hQ hθ univ_mem 0
  obtain ⟨r₀, h4, h5, h6, h7⟩ := exists_cone_tube hA hG h3 h1 h2
  exact ⟨ψ, r₀, h3, h1, h2, ⟨h4, h5⟩, h6, h7⟩

variable {θ : ℝ} [hθ0 : Fact (0 < θ)]

/-- The past disc of a particle of angle `θ` is a light disc, whose circle has the lifted holonomy `R̃(θ)`. -/
theorem exists_pastCircle (θ : ℝ) [Fact (0 < θ)] : ∃ Z₁ : Set (BiSusp (AddCircle θ)), IsLightDisc (coneApexDevData θ).suspStructure (pastDisc θ) Z₁ false ∧ HasHolonomy (coneApexDevData θ).suspStructure Z₁ (GTilde.rot θ) := by
  have hreg := AnnulusIso.isRegularSphere_susp (coneApexDevData θ) apex_pt_mem
  obtain ⟨T, Hm, Hp, Cm, Cp, hP⟩ := hreg.exists_picture
  obtain ⟨d₁, -⟩ := lightDiscs hreg hP
  obtain ⟨y1, -, -, -⟩ := hreg.annulus hP
  have h1 := (AnnulusIso.hasSideHolonomy_iff_hasHolonomy y1 d₁.regular).1 (AnnulusIso.hasSideHolonomy_susp (coneApexDevData θ) (minkQ_lt_zero_of_mem_hypPiece (b := true) apex_pt_mem) y1)
  rw [coneAngle_coneApexCircle] at h1
  refine ⟨Cm, ?_, h1⟩
  rw [pastDisc, (IsReplaced.parts_old hP).1]; exact d₁

variable {ψ : OpenPartialHomeomorph M (ParticleSpace θ)} {N₀ : Opens M} {Y : Type} [TopologicalSpace Y] {A₂ : SingularHSStructure Y} {H₂ Z₂ : Set Y} {Z₁ : Set (BiSusp (AddCircle θ))} {ε : ℝ}

/-- **The particle breaks at `p`**: a universe in which the collision is made of the past disc of a particle of angle `θ`, of the future disc `H₂` and of the gluing `h` of their circles of light. -/
structure IsBreaking (A : SingularKStructure (-1) M) (C : Causal.Causality M) (Z : Set M) (p : M) (ψ : OpenPartialHomeomorph M (ParticleSpace θ)) (N₀ : Opens M) (A₂ : SingularHSStructure Y) (H₂ : Set Y) (h : Z₁ ≃ₜ Z₂) (ε : ℝ)
    {S : Type} [TopologicalSpace S] (B : LiftedSingularHSStructure S) (F₁ : OpenPartialHomeomorph (BiSusp (AddCircle θ)) S) (F₂ : OpenPartialHomeomorph Y S) {X : Type u} [TopologicalSpace X] (Ax : SingularKStructure (-1) X) (e : N₀ → X)
    (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X) : Prop where
  lifted : IsLiftedSingularHSSurface S B
  collision : ∃ T, IsCollision (coneApexDevData θ).suspStructure A₂ (pastDisc θ) H₂ h ε B.toSingular T F₁ F₂
  isUniverse : IsUniverse A C Z p ψ N₀ B (F₁ '' pastDisc θ) F₁.symm Ax e K p₀

/-- **Every gluing gives a universe with the initial surface `Z`**, if there are at least two outgoing particles. -/
theorem exists_breaking [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) (hZ : A.IsCauchySurfaceFor C Z) {r₀ : ℝ} (hT : IsConeTube A C ψ p r₀) (hp : ∀ z ∈ Z, ¬ C.le ⊤ p z)
    (h₁ : IsLightDisc (coneApexDevData θ).suspStructure (pastDisc θ) Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) {q₁ q₂ : Y} (hq₁ : q₁ ∈ H₂ ∧ q₁ ∈ A₂.sing) (hq₂ : q₂ ∈ H₂ ∧ q₂ ∈ A₂.sing) (hq : q₁ ≠ q₂)
    {h : Z₁ ≃ₜ Z₂} (hh : IsProj (coneApexDevData θ).suspStructure A₂ false true h) {f : GTilde} (hf : HasHolonomy (coneApexDevData θ).suspStructure Z₁ f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hε : ε ^ 2 = 1) :
    ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (F₁ : OpenPartialHomeomorph (BiSusp (AddCircle θ)) S) (F₂ : OpenPartialHomeomorph Y S) (X : Type u) (_ : TopologicalSpace X) (Ax : SingularKStructure (-1) X)
      (e : notAfter hA hZ p → X) (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X), IsBreaking A C Z p ψ (notAfter hA hZ p) A₂ H₂ h ε B F₁ F₂ Ax e K p₀ := by
  obtain ⟨S, tS, B₀, T, F₁, F₂, Co⟩ := exists_isCollision h₁ h₂ hh hf he hε
  haveI : CompactSpace S := Co.regular.sphere.some.symm.compactSpace
  haveI := Co.regular.surface.1.t2Space
  obtain ⟨B, hBe, hB⟩ := Co.regular.surface.exists_lifted
  subst hBe
  obtain ⟨d₁, d₂⟩ := lightDiscs Co.regular Co.picture
  have hdm : IsDiscMap B.toSingular (coneApexDevData θ).suspStructure (F₁ '' pastDisc θ) (pastDisc θ) F₁.symm := Co.disc₁.symm h₁ d₁
  -- three singular lines through the vertex
  have hsouth : BiSusp.south (AddCircle θ) ∈ pastDisc θ := (poles_mem_hypPart (coneApexDevData θ) apex_pt_mem).2
  have hsing : BiSusp.south (AddCircle θ) ∈ (coneApexDevData θ).suspStructure.sing := (coneApexDevData θ).isApexLink_south.mem_sing
  have hs₁ : ∀ x ∈ pastDisc θ, x ∈ F₁.source := fun x hx => Co.source₁ (subset_closure hx)
  have hs₂ : ∀ x ∈ H₂, x ∈ F₂.source := fun x hx => Co.source₂ (subset_closure hx)
  obtain ⟨o1, o2, -, -⟩ := IsReplaced.parts_old Co.picture
  have hne : ∀ x ∈ H₂, F₁ (BiSusp.south (AddCircle θ)) ≠ F₂ x := fun x hx e3 => by
    have k1 : F₁ (BiSusp.south (AddCircle θ)) ∈ B.toSingular.hypPart false := o1 ▸ mem_image_of_mem F₁ hsouth
    have k2 : F₂ x ∈ B.toSingular.hypPart true := o2 ▸ mem_image_of_mem F₂ hx
    exact Set.disjoint_left.1 B.toSingular.disjoint_hypPart k2 (e3 ▸ k1)
  have hI : ∀ x ∈ (Susp.O : Set (Susp S)), (B.kSuspStructure (-1)).IsInteraction x := fun x hx =>
    isInteraction_vertex_of_three (-1) (a₁ := F₁ (BiSusp.south (AddCircle θ))) (a₂ := F₂ q₁) (a₃ := F₂ q₂) ((Co.iso₁.1 _ (hs₁ _ hsouth)).2 hsing) ((Co.iso₂.1 _ (hs₂ _ hq₁.1)).2 hq₁.2) ((Co.iso₂.1 _ (hs₂ _ hq₂.1)).2 hq₂.2)
      (hne _ hq₁.1) (hne _ hq₂.1) (fun e3 => hq (F₂.injOn (hs₂ _ hq₁.1) (hs₂ _ hq₂.1) e3)) hx
  obtain ⟨X, tX, Ax, e, K, p₀, U⟩ := exists_universe hA hZ hT hp hB Co.regular Co.picture hI hdm
  exact ⟨S, tS, B, F₁, F₂, X, tX, Ax, e, K, p₀, hB, ⟨T, Co⟩, U⟩

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'} {F₁ : OpenPartialHomeomorph (BiSusp (AddCircle θ)) S} {F₂ : OpenPartialHomeomorph Y S}
  {F₁' : OpenPartialHomeomorph (BiSusp (AddCircle θ)) S'} {F₂' : OpenPartialHomeomorph Y S'} {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X'] {Ax : SingularKStructure (-1) X} {Ax' : SingularKStructure (-1) X'} {e : N₀ → X} {e' : N₀ → X'}
  {K : OpenPartialHomeomorph (Susp S) X} {K' : OpenPartialHomeomorph (Susp S') X'} {p₀ : X} {p₀' : X'} {h h' : Z₁ ≃ₜ Z₂}

/-- **What a common spacetime says of the gluings.** A universe with the gluing `h` and one with the gluing `h'` are in one Hausdorff spacetime, by embeddings which agree near the initial surface. Then `h' = u ∘ h`, for an isometry `u` of the future disc:
`u` is the map of the outgoing directions, the ray of `x` is the ray of `u x`. -/
theorem gluing_of_common [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) (h₁ : IsLightDisc (coneApexDevData θ).suspStructure (pastDisc θ) Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (hε : ε ^ 2 = 1)
    (U : IsBreaking A C Z p ψ N₀ A₂ H₂ h ε B F₁ F₂ Ax e K p₀) (U' : IsBreaking A C Z p ψ N₀ A₂ H₂ h' ε B' F₁' F₂' Ax' e' K' p₀') {Q : Type v} [TopologicalSpace Q] [T2Space Q] {AQ : SingularKStructure (-1) Q} {j : X → Q} {j' : X' → Q}
    (hj : Ax.IsIsometricEmbedding AQ j) (hj' : Ax'.IsIsometricEmbedding AQ j') (hid : ∃ W : Set M, IsOpen W ∧ Z ⊆ W ∧ ∀ x : N₀, (x : M) ∈ W → j (e x) = j' (e' x)) :
    ∃ u : OpenPartialHomeomorph Y Y, IsDiscMap A₂ A₂ H₂ H₂ u ∧ (∀ z : Z₁, (h' z : Y) = u (h z)) ∧
      ∀ x ∈ closure H₂, ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), ∃ s', 0 < s' ∧ Susp.mk (F₂' (u x), s') ∈ K'.source ∧ j (K (Susp.mk (F₂ x, s))) = j' (K' (Susp.mk (F₂' (u x), s'))) := by
  obtain ⟨hB, ⟨T, Co⟩, V⟩ := U
  obtain ⟨hB', ⟨T', Co'⟩, V'⟩ := U'
  obtain ⟨d₁, d₂⟩ := lightDiscs Co.regular Co.picture
  obtain ⟨d₁', d₂'⟩ := lightDiscs Co'.regular Co'.picture
  haveI : CompactSpace S := Co.regular.sphere.some.symm.compactSpace
  haveI : CompactSpace S' := Co'.regular.sphere.some.symm.compactSpace
  have hsouth : BiSusp.south (AddCircle θ) ∈ pastDisc θ := (poles_mem_hypPart (coneApexDevData θ) apex_pt_mem).2
  have c1 := (Co.disc₁.symm h₁ d₁).image_closure d₁ h₁
  have c1' := (Co'.disc₁.symm h₁ d₁').image_closure d₁' h₁
  obtain ⟨-, -, f, hf, hf1, hf2⟩ := exists_iso_of_common hA hB hB' V V' ⟨_, mem_image_of_mem F₁ hsouth⟩ (c1.trans c1'.symm) hj hj' hid
  -- on the past disc `f` is the identity
  have hf1' : ∀ x ∈ closure (pastDisc θ), f (F₁ x) = F₁' x := fun x hx => by
    have k1 : F₁ x ∈ closure (F₁ '' pastDisc θ) := by rw [← Co.disc₁.image_closure h₁ d₁]; exact mem_image_of_mem F₁ hx
    obtain ⟨k2, k3⟩ := hf1 _ k1
    rw [F₁.left_inv (Co.source₁ hx)] at k3
    have k4 : f (F₁ x) ∈ F₁'.target := Co'.disc₁.closure_target h₁ d₁' k2
    have k5 := F₁'.right_inv k4
    rw [k3] at k5; exact k5.symm
  obtain ⟨o1, o2, -, -⟩ := IsReplaced.parts_old Co.picture
  obtain ⟨o1', o2', -, -⟩ := IsReplaced.parts_old Co'.picture
  obtain ⟨u, hu, huf⟩ := exists_discMap_of_iso h₂ Co.disc₂ Co'.disc₂ o2.symm o2'.symm d₂ d₂' hf
  refine ⟨u, hu, (iso_iff_of_discs h₁ h₂ Co Co' hε (isDiscMap_refl _) hu).1 ⟨f, hf, hf1', huf⟩, fun x hx => ?_⟩
  have := hf2 (F₂ x)
  rwa [huf x hx] at this

/-- **What an isometry of two universes says of the gluings.** `Ψ` is an isometry from a universe with the gluing `h` into one with the gluing `h'`, and it is the identity near the initial surface. Then `h' = u ∘ h`, for an isometry `u` of the future disc:
`u` is the map of the outgoing directions, `Ψ` sends the ray of `x` to the ray of `u x`. -/
theorem gluing_of_isometry [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) (h₁ : IsLightDisc (coneApexDevData θ).suspStructure (pastDisc θ) Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (hε : ε ^ 2 = 1)
    (U : IsBreaking A C Z p ψ N₀ A₂ H₂ h ε B F₁ F₂ Ax e K p₀) (U' : IsBreaking A C Z p ψ N₀ A₂ H₂ h' ε B' F₁' F₂' Ax' e' K' p₀') {Ψ : X → X'} (hΨ : Ax.IsIsometricEmbedding Ax' Ψ)
    (hid : ∃ W : Set M, IsOpen W ∧ Z ⊆ W ∧ ∀ x : N₀, (x : M) ∈ W → Ψ (e x) = e' x) :
    ∃ u : OpenPartialHomeomorph Y Y, IsDiscMap A₂ A₂ H₂ H₂ u ∧ (∀ z : Z₁, (h' z : Y) = u (h z)) ∧
      ∀ x ∈ closure H₂, ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), ∃ s', 0 < s' ∧ Susp.mk (F₂' (u x), s') ∈ K'.source ∧ Ψ (K (Susp.mk (F₂ x, s))) = K' (Susp.mk (F₂' (u x), s')) := by
  haveI := U'.isUniverse.t2
  exact gluing_of_common hA h₁ h₂ hε U U' hΨ (IsIsometricEmbedding.id Ax') hid

/-- **The outgoing directions are seen from before the collision.** If the isometry keeps the names of the outgoing particles, and the future disc is rigid (an isometry of it which fixes its particles is the identity), the two gluings are equal. -/
theorem gluing_eq_of_isometry [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) (h₁ : IsLightDisc (coneApexDevData θ).suspStructure (pastDisc θ) Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (hε : ε ^ 2 = 1)
    (U : IsBreaking A C Z p ψ N₀ A₂ H₂ h ε B F₁ F₂ Ax e K p₀) (U' : IsBreaking A C Z p ψ N₀ A₂ H₂ h' ε B' F₁' F₂' Ax' e' K' p₀') {Ψ : X → X'} (hΨ : Ax.IsIsometricEmbedding Ax' Ψ)
    (hid : ∃ W : Set M, IsOpen W ∧ Z ⊆ W ∧ ∀ x : N₀, (x : M) ∈ W → Ψ (e x) = e' x) (hrig : IsRigid A₂ H₂)
    (hnames : ∀ x ∈ H₂, x ∈ A₂.sing → ∃ᶠ s in 𝓝[>] (0 : ℝ≥0), ∃ s', 0 < s' ∧ Susp.mk (F₂' x, s') ∈ K'.source ∧ Ψ (K (Susp.mk (F₂ x, s))) = K' (Susp.mk (F₂' x, s'))) : h = h' := by
  obtain ⟨u, hu, h3, h4⟩ := gluing_of_isometry hA h₁ h₂ hε U U' hΨ hid
  have hfix : ∀ x ∈ H₂, x ∈ A₂.sing → u x = x := fun x hx hxs => by
    obtain ⟨s, ⟨s₁, k1, k2, k3⟩, s₂, -, k5, k6⟩ := ((hnames x hx hxs).and_eventually (h4 x (subset_closure hx))).exists
    have k7 := Susp.eq_of_mk_eq_of_pos (K'.injOn k2 k5 (k3.symm.trans k6)) k1
    obtain ⟨T', Co'⟩ := U'.collision
    have k8 : u x ∈ H₂ := by
      have := mem_image_of_mem u hx
      rwa [hu.image] at this
    exact (F₂'.injOn (Co'.source₂ (subset_closure hx)) (Co'.source₂ (subset_closure k8)) (congrArg Prod.fst k7)).symm
  have h5 := hrig u hu hfix
  exact Homeomorph.ext fun z => Subtype.ext (by rw [h3 z, h5 _ (h₂.mem_closure.2 (Or.inr (h z).2))])

end Circle

/-! ## 5. Two gluings which differ by an isometry of the future disc give the same universe -/

section Same

open GX.InteractionExtension
open GX.AnnulusIso (IsRegularSphere)
open GX.ScatterGlue

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {Z : Set M} {p : M} {θ : ℝ} [hθ0 : Fact (0 < θ)]
  {ψ : OpenPartialHomeomorph M (ParticleSpace θ)} {N₀ : Opens M} {Y : Type} [TopologicalSpace Y] {A₂ : SingularHSStructure Y} {H₂ Z₂ : Set Y} {Z₁ : Set (BiSusp (AddCircle θ))} {ε : ℝ}
  {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'} {F₁ : OpenPartialHomeomorph (BiSusp (AddCircle θ)) S} {F₂ : OpenPartialHomeomorph Y S}
  {F₁' : OpenPartialHomeomorph (BiSusp (AddCircle θ)) S'} {F₂' : OpenPartialHomeomorph Y S'} {X : Type u} [TopologicalSpace X] {Ax : SingularKStructure (-1) X} {e : N₀ → X}
  {K : OpenPartialHomeomorph (Susp S) X} {p₀ : X} {h h' : Z₁ ≃ₜ Z₂}

/-- An isomorphism of the surfaces of directions gives one of the suspensions, `[y, r] ↦ [f y, ρ(y) r]`, the vertex included. -/
theorem exists_susp_iso [CompactSpace S] [Nonempty S] (hS : IsRegularSphere B.toSingular) (hB : IsLiftedSingularHSSurface S B) (hB' : IsLiftedSingularHSSurface S' B') {f : S ≃ₜ S'} (hf : B.toSingular.IsIso B'.toSingular f.toOpenPartialHomeomorph) :
    ∃ (Ξ : Susp S ≃ₜ Susp S') (ρ : S → ℝ≥0), (B.kSuspStructure (-1)).IsIso (B'.kSuspStructure (-1)) Ξ.toOpenPartialHomeomorph ∧ (∀ y, 0 < ρ y) ∧ ∀ y r, Ξ (Susp.mk (y, r)) = Susp.mk (f y, ρ y * r) := by
  haveI := hB.1.t2Space
  haveI := hB'.1.t2Space
  obtain ⟨ω, hω⟩ := LiftedSingularHSStructure.exists_isRayDir hB
  obtain ⟨ω', hω'⟩ := LiftedSingularHSStructure.exists_isRayDir hB'
  obtain ⟨ρ, r1, r2, -, r4⟩ := exists_factor_of_iso hB hB' hω hω' hf (fun y hy => by
    obtain ⟨b, hb⟩ := hS.timelike y hy
    exact (quad_neg_iff hω y).2 ⟨b, Or.inr hb⟩) (fun y hy => absurd (mem_univ y) hy) isOpen_univ (fun _ _ => mem_univ _)
  obtain ⟨y₀, -, hlo⟩ := isCompact_univ.exists_isMinOn univ_nonempty r1.continuousOn
  obtain ⟨y₁, -, hhi⟩ := isCompact_univ.exists_isMaxOn univ_nonempty r1.continuousOn
  have hsc : B.IsScaledLiftedIso B' f ρ := ⟨fun x => hf.1 x (mem_univ x), fun x _ a ha hxa b hb hxb => r4 x (mem_univ x) a ha hxa b hb hxb⟩
  exact ⟨(Susp.scaleHomeo r1 (r2 y₀) (fun y => hlo (mem_univ y)) (fun y => hhi (mem_univ y))).trans (suspCongr f), ρ, hsc.kSusp_isIso (-1) r1 (r2 y₀) _ _, r2, fun _ _ => rfl⟩

/-- **The same universe for two gluings**: if `h' = u ∘ h`, `u` an isometry of the future disc, a universe with the gluing `h` is one with the gluing `h'`, for another chart at the collision. -/
theorem isBreaking_of_eq [T2Space M] (h₁ : IsLightDisc (coneApexDevData θ).suspStructure (pastDisc θ) Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (hε : ε ^ 2 = 1)
    (U : IsBreaking A C Z p ψ N₀ A₂ H₂ h ε B F₁ F₂ Ax e K p₀) (hB' : IsLiftedSingularHSSurface S' B') {T' : Set S'} (Co' : IsCollision (coneApexDevData θ).suspStructure A₂ (pastDisc θ) H₂ h' ε B'.toSingular T' F₁' F₂')
    {u : OpenPartialHomeomorph Y Y} (hu : IsDiscMap A₂ A₂ H₂ H₂ u) (hh : ∀ z : Z₁, (h' z : Y) = u (h z)) : ∃ K' : OpenPartialHomeomorph (Susp S') X, IsBreaking A C Z p ψ N₀ A₂ H₂ h' ε B' F₁' F₂' Ax e K' p₀ := by
  obtain ⟨hB, ⟨T, Co⟩, V⟩ := U
  obtain ⟨d₁, d₂⟩ := lightDiscs Co.regular Co.picture
  obtain ⟨d₁', d₂'⟩ := lightDiscs Co'.regular Co'.picture
  haveI : CompactSpace S := Co.regular.sphere.some.symm.compactSpace
  haveI : Nonempty S := ⟨Co.regular.sphere.some.symm (Classical.arbitrary _)⟩
  obtain ⟨f, hf, hf1, -⟩ := (iso_iff_of_discs h₁ h₂ Co Co' hε (isDiscMap_refl _) hu).2 hh
  have hf1 : ∀ x ∈ closure (pastDisc θ), f (F₁ x) = F₁' x := hf1
  obtain ⟨Ξ, ρ, k1, k2, k3⟩ := exists_susp_iso Co.regular hB hB' hf
  have hO : ∀ z ∈ (Susp.O : Set (Susp S')), Ξ.symm z ∈ (Susp.O : Set (Susp S)) := fun z hz => by
    have h5 : Ξ (Susp.mk (Classical.arbitrary S, 0)) = z := by rw [k3]; exact Susp.eq_of_mem_O (show ρ _ * 0 = 0 from mul_zero _) hz
    rw [← h5, Ξ.symm_apply_apply]; rfl
  refine ⟨Ξ.symm.toOpenPartialHomeomorph.trans K, hB', ⟨T', Co'⟩, ?_⟩
  obtain ⟨ρ', l3, l4⟩ := V.past
  refine { V with
    chart := k1.symm.trans V.chart
    vertex := fun z hz => ⟨?_, (V.vertex _ (hO z hz)).2⟩
    past := ⟨fun y' => ρ' (f.symm y') / ρ (f.symm y'), fun y' => div_pos (l3 _) (k2 _), fun y' hy' => ?_⟩ }
  · rw [OpenPartialHomeomorph.trans_source]; exact ⟨mem_univ _, (V.vertex _ (hO z hz)).1⟩
  · obtain ⟨x, hx, rfl⟩ : y' ∈ F₁' '' closure (pastDisc θ) := by rw [Co'.disc₁.image_closure h₁ d₁']; exact hy'
    have e1 : f.symm (F₁' x) = F₁ x := by rw [← hf1 x hx, f.symm_apply_apply]
    have hy : F₁ x ∈ closure (F₁ '' pastDisc θ) := by rw [← Co.disc₁.image_closure h₁ d₁]; exact mem_image_of_mem F₁ hx
    have ht : Tendsto (fun s : ℝ≥0 => s / ρ (F₁ x)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ≥0 => s / ρ (F₁ x)) (𝓝 0) (𝓝 (0 / ρ (F₁ x))) := (continuous_id.div_const _).tendsto 0
        rw [zero_div] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using div_pos hs (k2 _)
    filter_upwards [ht.eventually (l4 _ hy)] with s hs
    obtain ⟨n, m1, m2⟩ := hs
    refine ⟨n, ?_, ?_⟩
    · have e2 : Ξ (Susp.mk (F₁ x, s / ρ (F₁ x))) = Susp.mk (F₁' x, s) := by
        rw [k3, hf1 x hx, mul_div_cancel₀ _ (k2 _).ne']
      show K (Ξ.symm (Susp.mk (F₁' x, s))) = _
      rw [← e2, Ξ.symm_apply_apply]; exact m1
    · rw [m2, e1, F₁.left_inv (Co.source₁ hx), F₁'.left_inv (Co'.source₁ hx), div_mul_eq_mul_div, mul_div_assoc]

/-- **When are two universes the same?** `U` is a universe with the gluing `h`, and `h'` is another gluing. There is a universe with the gluing `h'` and an isometry of the first one into it, which is the identity near the initial surface, if and only if `h'` is `h`
followed by an isometry of the future disc. -/
theorem exists_isometry_iff [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) (h₁ : IsLightDisc (coneApexDevData θ).suspStructure (pastDisc θ) Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (hε : ε ^ 2 = 1)
    (U : IsBreaking A C Z p ψ N₀ A₂ H₂ h ε B F₁ F₂ Ax e K p₀) (hB' : IsLiftedSingularHSSurface S' B') {T' : Set S'} (Co' : IsCollision (coneApexDevData θ).suspStructure A₂ (pastDisc θ) H₂ h' ε B'.toSingular T' F₁' F₂') :
    (∃ (X' : Type u) (_ : TopologicalSpace X') (Ax' : SingularKStructure (-1) X') (e' : N₀ → X') (K' : OpenPartialHomeomorph (Susp S') X') (p₀' : X') (Ψ : X → X'), IsBreaking A C Z p ψ N₀ A₂ H₂ h' ε B' F₁' F₂' Ax' e' K' p₀' ∧
        Ax.IsIsometricEmbedding Ax' Ψ ∧ ∃ W : Set M, IsOpen W ∧ Z ⊆ W ∧ ∀ x : N₀, (x : M) ∈ W → Ψ (e x) = e' x) ↔
      ∃ u : OpenPartialHomeomorph Y Y, IsDiscMap A₂ A₂ H₂ H₂ u ∧ ∀ z : Z₁, (h' z : Y) = u (h z) := by
  constructor
  · rintro ⟨X', tX', Ax', e', K', p₀', Ψ, U', hΨ, hid⟩
    obtain ⟨u, hu, h3, -⟩ := gluing_of_isometry hA h₁ h₂ hε U U' hΨ hid
    exact ⟨u, hu, h3⟩
  · rintro ⟨u, hu, hh⟩
    obtain ⟨K', U'⟩ := isBreaking_of_eq h₁ h₂ hε U hB' Co' hu hh
    exact ⟨X, inferInstance, Ax, e, K', p₀, id, U', IsIsometricEmbedding.id Ax, univ, isOpen_univ, subset_univ _, fun _ _ => rfl⟩

end Same

/-! ## 6. The statements with particles, and the circle -/

section Particles

open GX.InteractionExtension
open GX.AnnulusIso (IsRegularSphere)
open GX.EndsProjective (HasHolonomy)
open GX.ScatterGlue

/-- The past disc of a particle of angle `θ` has one particle, of angle `θ`. -/
theorem pastDisc_sing (θ : ℝ) [Fact (0 < θ)] : pastDisc θ ∩ (coneApexDevData θ).suspStructure.sing = {BiSusp.south (AddCircle θ)} ∧ HasParticle (coneApexDevData θ).suspStructure (BiSusp.south (AddCircle θ)) θ := by
  have hsouth : BiSusp.south (AddCircle θ) ∈ pastDisc θ := (poles_mem_hypPart (coneApexDevData θ) apex_pt_mem).2
  have hnorth : BiSusp.north (AddCircle θ) ∈ (coneApexDevData θ).suspStructure.hypPart true := (poles_mem_hypPart (coneApexDevData θ) apex_pt_mem).1
  refine ⟨Subset.antisymm ?_ ?_, _, _, (coneApexCircle θ).antipode, (coneApexDevData θ).isApexLink_south, ?_, ?_⟩
  · rintro x ⟨hx, hxs⟩
    have hxs : x ∈ BiSusp.poles (AddCircle θ) := hxs
    rcases hxs with h | h
    · rw [BiSusp.eq_north_of_ht h] at hx
      exact absurd hx (Set.disjoint_left.1 (coneApexDevData θ).suspStructure.disjoint_hypPart hnorth)
    · exact BiSusp.eq_south_of_ht h
  · rintro _ rfl; exact ⟨hsouth, (coneApexDevData θ).isApexLink_south.mem_sing⟩
  · rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, Causal.Flat.minkQ_neg]; exact minkQ_lt_zero_of_mem_hypPiece (b := true) apex_pt_mem
  · rw [GammaLinkCircle.coneAngle_antipode]; exact coneAngle_coneApexCircle

/-- **One arriving particle is enough to know the past disc**: a scattering with one past particle, of angle `θ < 2π`, has the past disc of a particle of angle `θ`. -/
theorem exists_discMap_one {θ : ℝ} [hθ0 : Fact (0 < θ)] (hθ : θ < 2 * Real.pi) {S : Type} [TopologicalSpace S] {B : SingularHSStructure S} (hS : IsRegularSphere B) {T Hm Hp Cm Cp : Set S}
    (hP : Thierry.RegularPicture B T Hm Hp Cm Cp) {x : S} (h1 : Hm ∩ B.sing = {x}) (hx : HasParticle B x θ) : ∃ P, IsDiscMap B (coneApexDevData θ).suspStructure Hm (pastDisc θ) P := by
  obtain ⟨Z₁, l₁, hf₁⟩ := exists_pastCircle θ
  obtain ⟨s1, s2⟩ := pastDisc_sing θ
  obtain ⟨d₁, -⟩ := lightDiscs hS hP
  obtain ⟨f, f1, -⟩ := ScatterPair.exists_hasHolonomy hS hP
  have hlt := ScatterPair.lt_of_regular hS hP (Or.inl f1)
  have hx' : HasParticle B x (2 * (θ / 2)) := by rwa [mul_div_cancel₀ _ two_ne_zero]
  obtain ⟨e1, e2⟩ := ScatterPair.angle_of_one ⟨by linarith [hθ0.out], by linarith⟩ d₁ f1 hlt h1 hx'
  obtain ⟨k, hk⟩ := exists_isProj d₁ l₁ f1 hf₁ (GTilde.exists_conj_of_angle_eq (Or.inl e1) (AnnulusIso.isElliptic_or_central_rot θ) (by rw [e2, GTilde.angle_rot]; ring))
  obtain ⟨P, h2, -⟩ := ScatterPair.exists_isDiscMap_one d₁ l₁ f1 hlt hk hx s2 hθ0.out hθ h1 s1
  exact ⟨P, h2⟩

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {Z : Set M} {p : M}

/-- There are Cauchy surfaces before every point. -/
theorem exists_surface_before [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) (hG : A.IsGloballyHyperbolicFor C) (p : M) : ∃ Z, A.IsCauchySurfaceFor C Z ∧ ∀ z ∈ Z, ¬ C.le ⊤ p z := by
  obtain ⟨τ, -, t2, -, -, -, -, t7⟩ := GX.SmoothTimeFunction.bbsprop_ghtime hA hG
  refine ⟨τ ⁻¹' {τ p - 1}, (t7 _).1, fun z hz h => ?_⟩
  have hz : τ z = τ p - 1 := hz
  by_cases e : p = z
  · rw [← e] at hz; linarith
  · have := t2 _ _ h e; linarith

/-- **The surgery, for every scattering in which one particle arrives.** `M` is a globally hyperbolic spacetime without collision, `Z` a Cauchy surface, `p` a point of a particle of angle `θ < 2π`, such that no point of `Z` is after `p`. `Σ` is a causal sphere of
directions, causally regular, whose singular points are time-like: exactly one in the past, of angle `θ`, and at least two in the future, of any angles. Then there is a spacetime with exactly one collision, in the place of `p`, whose surface of directions is `Σ`; the part of `M` which is not
after `p` is in it, what is added is the future of the collision, and `Z` is still a Cauchy surface. -/
theorem surgery_any_collision [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) (hZ : A.IsCauchySurfaceFor C Z) {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData}
    (hv : A.IsSingLinePointVia p Δ) (hQ : Causal.Flat.minkQ (Γ.pt : 𝕄) < 0) (hθ : Γ.coneAngle < 2 * Real.pi) (hp : ∀ z ∈ Z, ¬ C.le ⊤ p z)
    {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} (hB : IsLiftedSingularHSSurface S B) (hS : IsRegularSphere B.toSingular) {x y₁ y₂ : S} (h1 : B.toSingular.hypPart false ∩ B.sing = {x})
    (hx : HasParticle B.toSingular x Γ.coneAngle) (hy₁ : y₁ ∈ B.toSingular.hypPart true ∩ B.sing) (hy₂ : y₂ ∈ B.toSingular.hypPart true ∩ B.sing) (hy : y₁ ≠ y₂) :
    haveI : Fact (0 < Γ.coneAngle) := ⟨Γ.coneAngle_pos_of_timelike hQ⟩
    ∃ (ψ : OpenPartialHomeomorph M (ParticleSpace Γ.coneAngle)) (N₀ : Opens M) (P : OpenPartialHomeomorph S (BiSusp (AddCircle Γ.coneAngle))) (X : Type u) (_ : TopologicalSpace X) (Ax : SingularKStructure (-1) X) (e : N₀ → X)
      (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X), A.IsIso (particleStructure Γ.coneAngle) ψ ∧ p ∈ ψ.source ∧ ψ p = (0, apex) ∧ IsDiscMap B.toSingular (coneApexDevData Γ.coneAngle).suspStructure (B.toSingular.hypPart false) (pastDisc Γ.coneAngle) P ∧
        IsUniverse A C Z p ψ N₀ B (B.toSingular.hypPart false) P Ax e K p₀ := by
  haveI : Fact (0 < Γ.coneAngle) := ⟨Γ.coneAngle_pos_of_timelike hQ⟩
  obtain ⟨T, Hm, Hp, Cm, Cp, hP⟩ := hS.exists_picture
  have hHm := (IsReplaced.parts_old hP).1
  obtain ⟨P, hPm⟩ := exists_discMap_one hθ hS hP (hHm ▸ h1) hx
  obtain ⟨ψ, r₀, hT⟩ := exists_coneTube hA ⟨Z, hZ⟩ hv hQ rfl
  have hxm : x ∈ B.toSingular.hypPart false ∩ B.sing := h1 ▸ rfl
  have hne : ∀ y ∈ B.toSingular.hypPart true ∩ B.sing, x ≠ y := fun y hy' e3 => Set.disjoint_left.1 B.toSingular.disjoint_hypPart hy'.1 (e3 ▸ hxm.1)
  have hI : ∀ z ∈ (Susp.O : Set (Susp S)), (B.kSuspStructure (-1)).IsInteraction z := fun z hz => by
    haveI : CompactSpace S := hS.sphere.some.symm.compactSpace
    haveI := hB.1.t2Space
    exact isInteraction_vertex_of_three (-1) hxm.2 hy₁.2 hy₂.2 (hne _ hy₁) (hne _ hy₂) hy hz
  obtain ⟨X, tX, Ax, e, K, p₀, U⟩ := exists_universe hA hZ hT hp hB hS hP hI hPm
  exact ⟨ψ, _, P, X, tX, Ax, e, K, p₀, hT.iso, hT.mem, hT.zero, hHm ▸ hPm, hHm ▸ U⟩

variable {θ : ℝ} [hθ0 : Fact (0 < θ)] {ψ : OpenPartialHomeomorph M (ParticleSpace θ)} {Y : Type} [TopologicalSpace Y] {A₂ : SingularHSStructure Y} {H₂ Z₂ : Set Y} {ε : ℝ}

/-- If no two outgoing particles have the same angle, and the future disc is rigid, every isometry of it is the identity. -/
theorem eq_of_angles (hrig : IsRigid A₂ H₂) (hang : ∀ x ∈ H₂ ∩ A₂.sing, ∀ y ∈ H₂ ∩ A₂.sing, (∀ α, HasParticle A₂ x α → HasParticle A₂ y α) → x = y) {u : OpenPartialHomeomorph Y Y} (hu : IsDiscMap A₂ A₂ H₂ H₂ u) :
    ∀ x ∈ closure H₂, u x = x := by
  refine hrig u hu fun x hx hxs => ?_
  have hxu := hu.source (subset_closure hx)
  have h1 : u x ∈ H₂ := by
    have := mem_image_of_mem u hx
    rwa [hu.image] at this
  exact (hang x ⟨hx, hxs⟩ (u x) ⟨h1, (hu.iso.1 x hxu).2 hxs⟩ fun α h2 => h2.map hu.iso hxu).symm

/-- **The circle of universes.** `M` is a globally hyperbolic spacetime without collision, `Z` a Cauchy surface, `p` a point of a particle of angle `θ` (`ψ` is a chart at `p`), no point of `Z` is after `p`. `H₂` is a future disc with its circle of light, elliptic of the same angle `θ`, with at
least two particles, and rigid: an isometry which fixes the particles is the identity. The gluings of the past disc of the particle with `H₂` are the `g s`, `s ∈ ℝ/θℤ`, the ray of angle `x` arrives at the angle `x + s`. Then
(1) for every `s` there is a universe in which the particle breaks at `p` with the gluing `g s`, and `Z` is a Cauchy surface of it (`IsBreaking`, `IsUniverse`);
(2) if an isometry of a universe of gluing `g s` into one of gluing `g s'` is the identity near `Z` and keeps the names of the outgoing particles, `s = s'`;
(3) if the outgoing particles have different angles, one does not need the names. -/
theorem exists_circle_of_universes [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) (hZ : A.IsCauchySurfaceFor C Z) {r₀ : ℝ} (hT : IsConeTube A C ψ p r₀) (hp : ∀ z ∈ Z, ¬ C.le ⊤ p z)
    (h₂ : IsLightDisc A₂ H₂ Z₂ true) {f : GTilde} (hf : HasHolonomy A₂ Z₂ f) (he : GTilde.IsElliptic f) (hθ : GTilde.angle f = θ) {q₁ q₂ : Y} (hq₁ : q₁ ∈ H₂ ∧ q₁ ∈ A₂.sing) (hq₂ : q₂ ∈ H₂ ∧ q₂ ∈ A₂.sing) (hq : q₁ ≠ q₂)
    (hrig : IsRigid A₂ H₂) (hε : ε ^ 2 = 1) :
    ∃ (Z₁ : Set (BiSusp (AddCircle θ))) (P₁ : AddCircle θ ≃ₜ Z₁) (P₂ : AddCircle θ ≃ₜ Z₂) (g : AddCircle θ → (Z₁ ≃ₜ Z₂)), IsLightDisc (coneApexDevData θ).suspStructure (pastDisc θ) Z₁ false ∧
      IsAngle (coneApexDevData θ).suspStructure Z₁ false θ P₁ ∧ IsAngle A₂ Z₂ true θ P₂ ∧ (∀ s x, g s (P₁ x) = P₂ (x + s)) ∧
      (∀ s, ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (F₁ : OpenPartialHomeomorph (BiSusp (AddCircle θ)) S) (F₂ : OpenPartialHomeomorph Y S) (X : Type u) (_ : TopologicalSpace X) (Ax : SingularKStructure (-1) X)
        (e : notAfter hA hZ p → X) (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X), IsBreaking A C Z p ψ (notAfter hA hZ p) A₂ H₂ (g s) ε B F₁ F₂ Ax e K p₀) ∧
      ∀ (s s' : AddCircle θ) (S S' : Type) (_ : TopologicalSpace S) (_ : TopologicalSpace S') (B : LiftedSingularHSStructure S) (B' : LiftedSingularHSStructure S') (F₁ : OpenPartialHomeomorph (BiSusp (AddCircle θ)) S) (F₂ : OpenPartialHomeomorph Y S)
        (F₁' : OpenPartialHomeomorph (BiSusp (AddCircle θ)) S') (F₂' : OpenPartialHomeomorph Y S') (X X' : Type u) (_ : TopologicalSpace X) (_ : TopologicalSpace X') (Ax : SingularKStructure (-1) X) (Ax' : SingularKStructure (-1) X')
        (e : notAfter hA hZ p → X) (e' : notAfter hA hZ p → X') (K : OpenPartialHomeomorph (Susp S) X) (K' : OpenPartialHomeomorph (Susp S') X') (p₀ : X) (p₀' : X') (Ψ : X → X'),
        IsBreaking A C Z p ψ (notAfter hA hZ p) A₂ H₂ (g s) ε B F₁ F₂ Ax e K p₀ → IsBreaking A C Z p ψ (notAfter hA hZ p) A₂ H₂ (g s') ε B' F₁' F₂' Ax' e' K' p₀' → Ax.IsIsometricEmbedding Ax' Ψ →
        (∃ W : Set M, IsOpen W ∧ Z ⊆ W ∧ ∀ x : notAfter hA hZ p, (x : M) ∈ W → Ψ (e x) = e' x) →
        ((∀ x ∈ H₂, x ∈ A₂.sing → ∃ᶠ t in 𝓝[>] (0 : ℝ≥0), ∃ t', 0 < t' ∧ Susp.mk (F₂' x, t') ∈ K'.source ∧ Ψ (K (Susp.mk (F₂ x, t))) = K' (Susp.mk (F₂' x, t'))) ∨
          ∀ x ∈ H₂ ∩ A₂.sing, ∀ y ∈ H₂ ∩ A₂.sing, (∀ α, HasParticle A₂ x α → HasParticle A₂ y α) → x = y) → s = s' := by
  obtain ⟨Z₁, l₁, hf₁⟩ := exists_pastCircle θ
  have hc : GTilde.IsElliptic (GTilde.rot θ) ∨ GTilde.toPSL (GTilde.rot θ) = 1 := AnnulusIso.isElliptic_or_central_rot θ
  obtain ⟨P₁, hP₁⟩ := exists_isAngle l₁ hf₁ hc (GTilde.angle_rot θ)
  obtain ⟨P₂, hP₂⟩ := exists_isAngle h₂ hf (Or.inl he) hθ
  obtain ⟨g, hg⟩ := exists_gluings l₁ h₂ hθ0.out (hθ ▸ sin_ne_zero_of_isElliptic he) hP₁ hP₂
  refine ⟨Z₁, P₁, P₂, fun s => (g s).1, l₁, hP₁, hP₂, hg, fun s => exists_breaking hA hZ hT hp l₁ h₂ hq₁ hq₂ hq (g s).2 hf₁ hc hε, ?_⟩
  intro s s' S S' _ _ B B' F₁ F₂ F₁' F₂' X X' _ _ Ax Ax' e e' K K' p₀ p₀' Ψ U U' hΨ hid hn
  refine g.injective (Subtype.ext ?_)
  rcases hn with hn | hn
  · exact gluing_eq_of_isometry hA l₁ h₂ hε U U' hΨ hid hrig hn
  · obtain ⟨u, hu, h3, -⟩ := gluing_of_isometry hA l₁ h₂ hε U U' hΨ hid
    exact Homeomorph.ext fun z => Subtype.ext (by rw [h3 z, eq_of_angles hrig hn hu _ (h₂.mem_closure.2 (Or.inr ((g s).1 z).2))])

end Particles

/-! ## 7. Two outgoing particles of the same angle: the half-turn -/

section HalfTurn

open GX.InteractionExtension
open GX.AnnulusIso (IsRegularSphere)
open GX.EndsProjective (HasHolonomy)
open GX.ScatterGlue

/-- An isometry of a light disc which is the identity on the circle of light is the identity. -/
theorem eq_id_of_circle {Y : Type*} [TopologicalSpace Y] {A : SingularHSStructure Y} {H Z : Set Y} {b : Bool} (h : IsLightDisc A H Z b) (hcount : (A.sing ∩ H).Countable) {u : OpenPartialHomeomorph Y Y}
    (hu : IsDiscMap A A H H u) (hc : ∀ z ∈ Z, u z = z) : ∀ x ∈ closure H, u x = x := by
  haveI := h.surface.1.t2Space
  have hHo : IsOpen H := h.disc.1
  obtain ⟨E, D, hE⟩ := h.exists_cov
  obtain ⟨z₀, hz₀⟩ := h.nonempty
  have hz₀c : z₀ ∈ closure H := h.mem_closure.2 (Or.inr hz₀)
  have hg := germ_of_circle hE h.regular hu.iso (A.isIso_refl) hz₀ (fun z hz => hu.source (h.mem_closure.2 (Or.inr hz))) (fun z _ => mem_univ z) hc
  have hreg : ∀ᶠ y in 𝓝 z₀, y ∉ A.sing := A.isOpen_compl_sing.mem_nhds (h.regular z₀ hz₀)
  obtain ⟨x₀, hx₀H, hx₀g, hx₀s⟩ : ∃ x₀ ∈ H, (∀ᶠ y in 𝓝 x₀, u y = y) ∧ x₀ ∉ A.sing := by
    have h1 : ∀ᶠ x in 𝓝 z₀, (∀ᶠ y in 𝓝 x, u y = y) ∧ x ∉ A.sing := (eventually_eventually_nhds.2 hg).and hreg
    obtain ⟨x, hx, hxH⟩ := mem_closure_iff_nhds.1 hz₀c _ h1
    exact ⟨x, hxH, hx.1, hx.2⟩
  have hcon : IsPreconnected (H \ A.sing) ∧ H ⊆ closure (H \ A.sing) := by
    obtain ⟨φ⟩ := h.disc.2
    have hc : (φ '' (Subtype.val ⁻¹' A.sing : Set H)).Countable := by
      refine (Set.Countable.image ?_ _)
      refine Set.Countable.preimage_of_injOn (s := A.sing ∩ H) ?_ Subtype.val_injective.injOn |>.mono ?_
      · exact hcount
      · intro y hy; exact ⟨hy, y.2⟩
    have h1 := (hc.isConnected_compl_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank]; simp)).isPreconnected
    have h2 := h1.image (fun y => (φ.symm y : Y)) (continuous_subtype_val.comp φ.symm.continuous).continuousOn
    have e : (fun y => (φ.symm y : Y)) '' (φ '' (Subtype.val ⁻¹' A.sing : Set H))ᶜ = H \ A.sing := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(φ.symm w).2, fun hs => hw ⟨φ.symm w, hs, φ.apply_symm_apply w⟩⟩
      · rintro ⟨hy, hys⟩
        refine ⟨φ ⟨y, hy⟩, ?_, by simp⟩
        rintro ⟨w, hw, hwy⟩
        rw [φ.injective hwy] at hw; exact hys hw
    refine ⟨e ▸ h2, fun x hx => ?_⟩
    have hd : Dense (φ '' (Subtype.val ⁻¹' A.sing : Set H))ᶜ := hc.dense_compl ℝ
    have h3 := (continuous_subtype_val.comp φ.symm.continuous).range_subset_closure_image_dense hd ⟨φ ⟨x, hx⟩, rfl⟩
    have e' : (Subtype.val ∘ φ.symm) '' (φ '' (Subtype.val ⁻¹' A.sing : Set H))ᶜ = H \ A.sing := e
    rw [e'] at h3
    simpa using h3
  set O : Set Y := {x | ∀ᶠ y in 𝓝 x, u y = y} with hO
  have hOo : IsOpen O := isOpen_setOf_eventually_nhds
  have hlim : ∀ (G : Set Y) (x : Y), (∀ y ∈ G, u y = y) → x ∈ closure G → x ∈ closure H → u x = x := fun G x hG hxG hxH => by
    have h3 : Tendsto u (𝓝[G] x) (𝓝 (u x)) := (u.continuousAt (hu.source hxH)).tendsto.mono_left nhdsWithin_le_nhds
    haveI := mem_closure_iff_nhdsWithin_neBot.1 hxG
    refine tendsto_nhds_unique h3 ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy using (hG y hy).symm
  have hsub : H \ A.sing ⊆ O := by
    refine hcon.1.subset_of_closure_inter_subset hOo ⟨x₀, ⟨hx₀H, hx₀s⟩, hx₀g⟩ ?_
    rintro x ⟨hxO, hxH, hxs⟩
    have hux := hlim O x (fun y hy => hy.self_of_nhds) hxO (subset_closure hxH)
    exact AnnulusCollar.eventuallyEq_of_isIso (A := A.toChart) (A' := A.toChart) (ψ := u) (ψ' := OpenPartialHomeomorph.refl Y) hu.iso A.isIso_refl (hu.source (subset_closure hxH)) (mem_univ _) hxs hux hOo hxO
      (Eventually.of_forall fun y hy => hy.self_of_nhds)
  exact fun x hx => hlim (H \ A.sing) x (fun y hy => (hsub hy).self_of_nhds) (closure_minimal hcon.2 isClosed_closure hx) hx

/-- The only element of order two of the circle. -/
theorem eq_half {θ : ℝ} {t : AddCircle θ} (ht : t + t = 0) (hne : t ≠ 0) : t = ((θ / 2 : ℝ) : AddCircle θ) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  have h1 : ((r + r : ℝ) : AddCircle θ) = 0 := ht
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff θ).1 h1
  rw [zsmul_eq_mul] at hn
  rcases Int.even_or_odd' n with ⟨m, hm | hm⟩
  · refine absurd ?_ hne
    refine (AddCircle.coe_eq_zero_iff θ).2 ⟨m, ?_⟩
    rw [zsmul_eq_mul]; rw [hm] at hn; push_cast at hn; linarith
  · rw [← sub_eq_zero]
    have e : ((r : ℝ) : AddCircle θ) - ((θ / 2 : ℝ) : AddCircle θ) = ((r - θ / 2 : ℝ) : AddCircle θ) := (AddCircle.coe_sub θ _ _).symm
    show ((r : ℝ) : AddCircle θ) - _ = 0
    rw [e]
    refine (AddCircle.coe_eq_zero_iff θ).2 ⟨m, ?_⟩
    rw [zsmul_eq_mul]; rw [hm] at hn; push_cast at hn; linarith

variable {θ : ℝ} [hθ0 : Fact (0 < θ)] {Y : Type} [TopologicalSpace Y] {A₂ : SingularHSStructure Y} {H₂ Z₂ : Set Y} {ε : ℝ}

/-- **The half-turn.** A light disc with two particles of the same angle has an isometry which exchanges them; on the circle of light it is the turn of half of the length. -/
theorem exists_half_turn {b : Bool} (l : IsLightDisc A₂ H₂ Z₂ b) {f : GTilde} (hf : HasHolonomy A₂ Z₂ f) (he : GTilde.IsElliptic f) (hθ : GTilde.angle f = θ) {x x' : Y} {α : ℝ} (hα : α ∈ Ioo 0 Real.pi) (hx : HasParticle A₂ x (2 * α))
    (hx' : HasParticle A₂ x' (2 * α)) (hne : x ≠ x') (h1 : H₂ ∩ A₂.sing = {x, x'}) (hrig : IsRigid A₂ H₂) {P₂ : AddCircle θ ≃ₜ Z₂} (hP₂ : IsAngle A₂ Z₂ b θ P₂) :
    ∃ u : OpenPartialHomeomorph Y Y, IsDiscMap A₂ A₂ H₂ H₂ u ∧ u x = x' ∧ u x' = x ∧ ∀ a, u (P₂ a) = P₂ (a + ((θ / 2 : ℝ) : AddCircle θ)) := by
  obtain ⟨u, hu, u1, u2⟩ := ScatterPair.exists_isDiscMap_two l l hf hf he he rfl hx hx' hx' hx hα hα hne hne.symm h1 (by rw [h1, pair_comm])
  have hsin : Real.sin (θ / 2) ≠ 0 := hθ ▸ sin_ne_zero_of_isElliptic he
  obtain ⟨t, ht⟩ := hu.exists_rotation l hθ0.out hsin hP₂
  have h2 := hu.two_rotation l hrig (v := ![x, x']) (by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij hne.symm
    · rfl) (by rw [inter_comm, h1, ScatterPair.range_two]; rfl) ht
  have h3 : t ≠ 0 := fun h0 => by
    have h4 := eq_id_of_circle l (by rw [inter_comm, h1]; exact (finite_insert.2 (finite_singleton x') |>.countable)) hu (fun z hz => by
      obtain ⟨a, ha⟩ := P₂.surjective ⟨z, hz⟩
      have := ht a
      rw [h0, add_zero, ha] at this; exact this) x (subset_closure (h1 ▸ Or.inl rfl : x ∈ H₂ ∩ A₂.sing).1)
    exact hne (h4.symm.trans u1)
  exact ⟨u, hu, u1, u2, fun a => by rw [ht, eq_half h2 h3]⟩

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {Z : Set M} {p : M} {ψ : OpenPartialHomeomorph M (ParticleSpace θ)} {N₀ : Opens M} {Z₁ : Set (BiSusp (AddCircle θ))}
  {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'} {F₁ : OpenPartialHomeomorph (BiSusp (AddCircle θ)) S} {F₂ : OpenPartialHomeomorph Y S}
  {F₁' : OpenPartialHomeomorph (BiSusp (AddCircle θ)) S'} {F₂' : OpenPartialHomeomorph Y S'} {X : Type u} [TopologicalSpace X] {Ax : SingularKStructure (-1) X} {e : N₀ → X} {K : OpenPartialHomeomorph (Susp S) X} {p₀ : X} {h h' : Z₁ ≃ₜ Z₂}

/-- **Without names the circle has half the length**, if the two outgoing particles have the same angle `2α`: a universe with the gluing `x ↦ x + s` is also one with the gluing `x ↦ x + s + θ/2`. So the names are needed in `exists_circle_of_universes`, (2). -/
theorem isBreaking_half_turn [T2Space M] (h₁ : IsLightDisc (coneApexDevData θ).suspStructure (pastDisc θ) Z₁ false) (l : IsLightDisc A₂ H₂ Z₂ true) {f : GTilde} (hf : HasHolonomy A₂ Z₂ f) (he : GTilde.IsElliptic f) (hθ : GTilde.angle f = θ)
    {x x' : Y} {α : ℝ} (hα : α ∈ Ioo 0 Real.pi) (hx : HasParticle A₂ x (2 * α)) (hx' : HasParticle A₂ x' (2 * α)) (hne : x ≠ x') (hs : H₂ ∩ A₂.sing = {x, x'}) (hrig : IsRigid A₂ H₂) {P₁ : AddCircle θ ≃ₜ Z₁} {P₂ : AddCircle θ ≃ₜ Z₂}
    (hP₂ : IsAngle A₂ Z₂ true θ P₂) {s : AddCircle θ} (hh : ∀ a, h (P₁ a) = P₂ (a + s)) (hh' : ∀ a, h' (P₁ a) = P₂ (a + (s + ((θ / 2 : ℝ) : AddCircle θ)))) (hε : ε ^ 2 = 1)
    (U : IsBreaking A C Z p ψ N₀ A₂ H₂ h ε B F₁ F₂ Ax e K p₀) (hB' : IsLiftedSingularHSSurface S' B') {T' : Set S'} (Co' : IsCollision (coneApexDevData θ).suspStructure A₂ (pastDisc θ) H₂ h' ε B'.toSingular T' F₁' F₂') :
    ∃ K' : OpenPartialHomeomorph (Susp S') X, IsBreaking A C Z p ψ N₀ A₂ H₂ h' ε B' F₁' F₂' Ax e K' p₀ := by
  obtain ⟨u, hu, -, -, h4⟩ := exists_half_turn l hf he hθ hα hx hx' hne hs hrig hP₂
  refine isBreaking_of_eq h₁ l hε U hB' Co' hu fun z => ?_
  obtain ⟨a, rfl⟩ := P₁.surjective z
  rw [hh', hh, h4, add_assoc]

end HalfTurn

/-! ## 8. An instance -/

section Instance

open GX.InteractionExtension
open GX.EndsProjective (HasHolonomy)
open GX.ScatterGlue

/-- **All the hypotheses of `exists_circle_of_universes` hold at once**, for every angle `θ ∈ ]0, 2π[`: `M = ℝ × ℍ²_θ`, `ℍ²_θ` the hyperbolic plane with one cone point of angle `θ`, `p = (0, apex)`, and a future disc with two particles. So one initial surface `Z`, which is before `p`, is a Cauchy surface of
a universe with the gluing `g s` for every `s ∈ ℝ/θℤ`. -/
theorem instance_circle {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) : haveI : Fact (0 < θ) := ⟨h0⟩
    let A := (HypPlaneCone.selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    let p : ℝ × HypPlaneCone θ := (0, HypPlaneCone.apex)
    ∃ (_ : T2Space (ℝ × HypPlaneCone θ)) (_ : SecondCountableTopology (ℝ × HypPlaneCone θ)) (hA : A.IsParticleStructure) (Z : Set (ℝ × HypPlaneCone θ)) (hZ : A.IsCauchySurfaceFor C Z) (ψ : OpenPartialHomeomorph (ℝ × HypPlaneCone θ) (ParticleSpace θ)) (r₀ : ℝ)
      (Y : Type) (_ : TopologicalSpace Y) (A₂ : SingularHSStructure Y) (H₂ Z₂ : Set Y) (f : GTilde) (q : Fin 2 → Y), (∀ z ∈ Z, ¬ C.le ⊤ p z) ∧ IsConeTube A C ψ p r₀ ∧
        IsLightDisc A₂ H₂ Z₂ true ∧ HasHolonomy A₂ Z₂ f ∧ GTilde.IsElliptic f ∧ GTilde.angle f = θ ∧ Function.Injective q ∧ (∀ i, q i ∈ H₂ ∧ q i ∈ A₂.sing) ∧ IsRigid A₂ H₂ ∧
        ∃ (Z₁ : Set (BiSusp (AddCircle θ))) (g : AddCircle θ → (Z₁ ≃ₜ Z₂)), ∀ s, ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (F₁ : OpenPartialHomeomorph (BiSusp (AddCircle θ)) S) (F₂ : OpenPartialHomeomorph Y S) (X : Type)
          (_ : TopologicalSpace X) (Ax : SingularKStructure (-1) X) (e : notAfter hA hZ p → X) (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X), IsBreaking A C Z p ψ (notAfter hA hZ p) A₂ H₂ (g s) 1 B F₁ F₂ Ax e K p₀ := by
  haveI : Fact (0 < θ) := ⟨h0⟩
  intro A C p
  obtain ⟨a1, a2, a3, -, a4, -, -, ⟨L, _, Γ, Δ, a6, a7, a8⟩, -⟩ := GX.SurgeryCorollary.surgery_corollary_smooth_instance θ h0
  have hG : A.IsGloballyHyperbolicFor C := ⟨_, a4.1⟩
  obtain ⟨Z, hZ, hp⟩ := exists_surface_before a3 hG p
  obtain ⟨ψ, r₀, hT⟩ := exists_coneTube a3 hG a6 a7 a8
  obtain ⟨Y, tY, A₀, H, Z₀, v, f, b1, b2, b3, b4, b5, b6, -, b8⟩ := exists_pair_disc (γ := θ / 2) (by linarith) (β := fun _ => (θ / 2 + 3 * Real.pi) / 4) (fun _ => by linarith) (by linarith)
  have hv : ∀ i, v i ∈ A₀.sing ∩ H := fun i => b6 ▸ mem_range_self i
  have hf := (isProj_neg (A := A₀) (b := false)).hasHolonomy b1 b1.neg b2
  have hθ : GTilde.angle f = θ := by rw [b4]; ring
  have hq : ∀ i, v i ∈ H ∧ v i ∈ A₀.neg.sing := fun i => ⟨(hv i).2, (hv i).1⟩
  obtain ⟨Z₁, -, -, g, -, -, -, -, h7, -⟩ := exists_circle_of_universes a3 hZ hT hp b1.neg hf b3 hθ (hq 0) (hq 1) (b5.ne (by decide)) b8.neg (one_pow 2)
  exact ⟨a1, a2, a3, Z, hZ, ψ, r₀, Y, tY, A₀.neg, H, Z₀, f, v, hp, hT, b1.neg, hf, b3, hθ, b5, hq, b8.neg, Z₁, g, h7⟩

open GX.AnnulusIso (IsRegularSphere) in
/-- **All the hypotheses of `surgery_any_collision` hold at once**, for every `θ ∈ ]0, 2π[`: `M = ℝ × ℍ²_θ`, `p = (0, apex)`, `Σ` a scattering of one particle of angle `θ` into two. -/
theorem instance_surgery {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) : haveI : Fact (0 < θ) := ⟨h0⟩
    let A := (HypPlaneCone.selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    let p : ℝ × HypPlaneCone θ := (0, HypPlaneCone.apex)
    T2Space (ℝ × HypPlaneCone θ) ∧ SecondCountableTopology (ℝ × HypPlaneCone θ) ∧ A.IsParticleStructure ∧ ∃ (Z : Set (ℝ × HypPlaneCone θ)) (L : Type) (_ : TopologicalSpace L) (Γ : GammaLinkCircle L) (Δ : Γ.DevData)
      (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (x y₁ y₂ : S), A.IsCauchySurfaceFor C Z ∧ (∀ z ∈ Z, ¬ C.le ⊤ p z) ∧ A.IsSingLinePointVia p Δ ∧ Causal.Flat.minkQ (Γ.pt : Causal.Minkowski 2) < 0 ∧
        Γ.coneAngle < 2 * Real.pi ∧ IsLiftedSingularHSSurface S B ∧ IsRegularSphere B.toSingular ∧ B.toSingular.hypPart false ∩ B.sing = {x} ∧ HasParticle B.toSingular x Γ.coneAngle ∧
        y₁ ∈ B.toSingular.hypPart true ∩ B.sing ∧ y₂ ∈ B.toSingular.hypPart true ∩ B.sing ∧ y₁ ≠ y₂ := by
  haveI : Fact (0 < θ) := ⟨h0⟩
  intro A C p
  obtain ⟨-, -, -, -, -, -, -, ⟨L, _, Γ, Δ, a6, a7, a8⟩, -⟩ := GX.SurgeryCorollary.surgery_corollary_smooth_instance θ h0
  obtain ⟨t1, t2, hA, Z, hZ, ψ, r₀, Y, _, A₂, H₂, Z₂, f, q, hp, hT, b1, -, -, -, b5, b6, -, Z₁, g, hg⟩ := instance_circle h0 h2
  obtain ⟨S, _, B, F₁, F₂, X, _, Ax, e, K, p₀, U⟩ := hg 0
  obtain ⟨T, Co⟩ := U.collision
  obtain ⟨o1, o2, -, -⟩ := IsReplaced.parts_old Co.picture
  obtain ⟨s1, s2⟩ := pastDisc_sing θ
  have hsm : BiSusp.south (AddCircle θ) ∈ pastDisc θ ∩ (coneApexDevData θ).suspStructure.sing := s1 ▸ rfl
  have hq : ∀ i, F₂ (q i) ∈ B.toSingular.hypPart true ∩ B.sing := fun i =>
    ⟨o2 ▸ mem_image_of_mem F₂ (b6 i).1, (Co.iso₂.1 _ (Co.source₂ (subset_closure (b6 i).1))).2 (b6 i).2⟩
  refine ⟨t1, t2, hA, Z, L, _, Γ, Δ, S, _, B, F₁ (BiSusp.south (AddCircle θ)), F₂ (q 0), F₂ (q 1), hZ, hp, a6, a7, a8 ▸ h2, U.lifted, Co.regular, ?_, ?_, hq 0, hq 1, fun he => ?_⟩
  · ext y
    constructor
    · rintro ⟨hy, hys⟩
      rw [o1] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have hz' : z ∈ pastDisc θ ∩ (coneApexDevData θ).suspStructure.sing := ⟨hz, (Co.iso₁.1 _ (Co.source₁ (subset_closure hz))).1 hys⟩
      rw [s1] at hz'
      rw [mem_singleton_iff.1 hz']; rfl
    · rintro rfl
      exact ⟨o1 ▸ mem_image_of_mem F₁ hsm.1, (Co.iso₁.1 _ (Co.source₁ (subset_closure hsm.1))).2 hsm.2⟩
  · rw [a8]; exact s2.map Co.iso₁ (Co.source₁ (subset_closure hsm.1))
  · exact absurd (b5 (F₂.injOn (Co.source₂ (subset_closure (b6 0).1)) (Co.source₂ (subset_closure (b6 1).1)) he)) (by decide)

end Instance

end GX.SurgeryAnyCollision
