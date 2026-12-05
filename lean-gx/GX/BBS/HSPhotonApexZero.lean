import GX.BBS.HSCuspExtreme
import GX.BBS.HSApexDegreeZero

/-!
# BBS § 5 opening, research: at a light-like apex of degree `0` (cuspidal or extreme BTZ-like), the apex is an isolated point of the photons

Target `T-bbs-photon-apex-zero` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md`
N55 § 1, the degree-`0` half of T-bbs-photon-apex). `papers/bbs/legacy/labeled/colI_v1.tex`
l.1866–1868. No label is marked: the § 5 opening carries no `\label`. Imports the strict
`GX.BBS.HSCuspExtreme` and `GX.BBS.HSApexDegreeZero` only (no `Causal.*`, DEC-33).

> *Photons:* a photon is a point corresponding in every HS-chart to points in $\partial\HH^2_\pm$.
> Observe that a photon might be singular, *i.e.* corresponds to a light-like singularity (a
> massless particle or an extreme BTZ-like singularity). The set of photons, denoted
> $\mathcal{P}(\Sigma)$, or simply $\mathcal{P}$ in the non-ambiguous situations, is the disjoint
> union of a finite number of isolated points (extreme BTZ-like singularities or cuspidal
> singularities) and of a compact embedded one dimensional manifold, *i.e.* a finite union of
> circles. (l.1866–1873, line breaks dropped)

This file proves the « isolated points (extreme BTZ-like singularities or cuspidal
singularities) » of l.1871–1872: each such singular point is a photon isolated in `𝒫`.

## Main declarations (all proved, 0 `sorry`, no axiom)

* **(1) `Q` along a segment from a light-like point.** `GX.minkQ_arcVec_of_null`: at `Q(p) = 0`,
  `Q(cos t p + sin t w) = sin t (2 cos t B(p, w) + sin t Q(w))` (the light-like twin of
  `GX.minkQ_arcVec`). `GX.HS.minkQ_eq_zero_iff_mem_bd`: a ray is light-like iff it lies in
  `∂ℍ²₊ ∪ ∂ℍ²₋`. `GX.minkQ_arcPt_ne_zero_of_null`: if `|B(p, w)| ≥ c > 0` and `|Q(w)| ≤ K`, then
  `arcPt p w t` is not light-like as soon as `0 < t < π` and `sin t < min (1/2) (c/(K+1))`.
* **(2) No light-like regular point near the apices.**
  `GX.GammaLinkCircle.DevData.exists_ht_minkQ_ne_zero`: at a light-like `p`, if the developing map
  of `Δ` avoids `tangentDirs p`, there is `δ ∈ (0, π)` such that every regular point `q` of `𝔢(L)`
  with `ht q < δ` **or** `ht q > π − δ` has `Q(e q) ≠ 0` in every chart `e ∈ Δ.suspAtlas` (the route
  of `GX.GammaLinkCircle.DevData.exists_ht_lt_region`: `Int.fract` to a period `[0, 1]`, the chart
  `g • arcPt p (Δ.vlift s) t`, `g ∈ Γ_p` keeping the piece; `s ↦ B(p, Δ.vlift s)` has no zero
  because `nullPairing (Δ.d s) = ‖·‖⁻¹ B(p, Δ.vlift s)`, so on `[0, 1]` its absolute value is
  `≥ c > 0`). Both apices are handled at once, through `sin t = sin (π − t)`.
* **(3) The light-like degree-`0` types avoid the tangent directions.**
  `GX.GammaLinkCircle.DevData.notMem_tangentDirs_of_cuspExtreme`: for `C.HasType t`,
  `t.IsCuspExtreme`, and every `Δ : C.DevData`, `Δ.d s ∉ tangentDirs C.pt` for every `s` (a lift of
  `Δ.d` is a lifted developing pair along `Δ.E` or reversed, `DevData.exists_lift`,
  `DevData.isLiftedDev_or`; its type is `t`, `HasType.pairType`, so its holonomy is parabolic
  with a fixed point and its image is `{B(p, ·) < 0}` or `{B(p, ·) > 0}`,
  `IsLiftedDev.null_degree_zero`).
* **(4) The apices are isolated photons.** `GX.GammaLinkCircle.DevData.photonPart_isolated`: under
  the hypotheses of (2), `p̄` (`BiSusp.north`) has a neighbourhood `U` with
  `U ∩ 𝒫(𝔢(L)) = {p̄}`, and `−p̄` (`BiSusp.south`) likewise; `p̄` is a photon because every link at
  `p̄` lies in the piece of `p` (`IsApexLink.region_eq_all`), `−p̄` through its link `C.antipode`
  at `−p`. `GX.GammaLinkCircle.DevData.cuspExtreme_photon_isolated`: the same, with its height `δ`,
  for every circle of type `.cuspidal b` or `.extremeBTZ b` and every `Δ`.
* **(4′) In every singular HS-structure.**
  `GX.SingularHSStructure.IsApexLink.photon_isolated_of_cuspExtreme`: a point `x` of any singular
  HS-structure with a link at `p̄` of type `.cuspidal b` or `.extremeBTZ b` is a photon, and some
  neighbourhood of `x` meets the photon part in `{x}` (the transfer through the chart `φ` of the
  link, as in `exists_isOpen_of_mem_singPiece`).
* **Instances.** `GX.exists_isApexLink_cuspExtreme`: the hypotheses of (4′) for each of the four
  types. `GX.exists_cuspExtreme_photon_isolated b`: at a point `p` of `∂ℍ²₊` (`b = true`)
  or `∂ℍ²₋` (`b = false`), for each of `.cuspidal b`, `.extremeBTZ b`, a circle at `p` with
  developing data whose suspension is a singular HS-surface, with its height `δ` and `p̄`, `−p̄`
  isolated photons (through `GX.exists_cuspExtreme_hsSphere`).

## Hypothesis checklist

| N55 § 1 / BBS | here |
|---|---|
| `Q(p) = 0`, the developed directions avoid `tangentDirs p` | ✓ carried in (2), (4); for the cuspidal / extreme BTZ-like types both are proved, (3) |
| « regular point of height `< δ` » | ✓ and beyond: also height `> π − δ` (the apex `−p̄`) |
| « every chart » | ✓ every `e ∈ Δ.suspAtlas` with `q ∈ e.source` |
| « `e q ∉ ∂ℍ²±` » | ✓ as `Q(e q) ≠ 0`, equivalent by `HS.minkQ_eq_zero_iff_mem_bd` |
| « likewise at `BiSusp.south` through `C.antipode` » | ✓ at `south`; the estimate is the same (`sin (π − t) = sin t`), the photon `−p̄` through `C.antipode` |
| « a closed connected positive causal HS-surface » (l.1863) | ⚠ weakened: not used; (2) and (4) hold for every developing data of every light-like circle avoiding the tangent directions, (4′) in every `SingularHSStructure` |

## SCOPE (disclosed)

* **(a)** Degree `≥ 1` (the arcs of photons through `p̄`, T-bbs-photon-apex-arcs) and the global
  photon part (« a finite union of circles and points », T-bbs-photon-apex) are not claimed here.
* **(b)** The « massless particle » of l.1868 is a light-like singularity of degree `2`
  (`bbsrem:photon`, l.1457–1458); it is expected not to be isolated in `𝒫` (planned, N55 § 1: the
  arcs, not proved) and is left to T-bbs-photon-apex-arcs. Finiteness of the isolated points (« a finite number ») is
  part of the global claim, (a).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
the strict `GX.BBS` modules only (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The quadratic form along a segment from a light-like point -/

/-- **`Q` along the segment from a light-like `p`**: `Q(cos t p + sin t w) =
sin t (2 cos t B(p, w) + sin t Q(w))` (the light-like twin of `GX.minkQ_arcVec`). -/
theorem minkQ_arcVec_of_null {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0) (w : 𝕄) (t : ℝ) :
    Causal.Flat.minkQ (arcVec p w t) = Real.sin t *
      (2 * Real.cos t * Causal.Flat.minkB (p : 𝕄) w + Real.sin t * Causal.Flat.minkQ w) := by
  have h1 := Causal.Flat.minkQ_eq_minkB (p : 𝕄)
  have h2 := Causal.Flat.minkQ_eq_minkB w
  rw [Causal.Flat.minkQ_eq_minkB, arcVec]
  simp only [Causal.Flat.minkB_add_left, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_left,
    Causal.Flat.minkB_smul_right]
  rw [Causal.Flat.minkB_comm w (p : 𝕄), ← h1, ← h2, hp]
  ring

/-- **A ray is light-like iff it lies in `∂ℍ²₊ ∪ ∂ℍ²₋`.** -/
theorem HS.minkQ_eq_zero_iff_mem_bd (σ : HS 2) :
    Causal.Flat.minkQ (σ : 𝕄) = 0 ↔ σ ∈ HS.piece 2 .bdPlus ∪ HS.piece 2 .bdMinus := by
  constructor
  · intro h0
    have hm := HS.mem_piece_region σ
    cases hr : HS.region σ <;> rw [hr] at hm
    · exact absurd h0 (minkQ_lt_zero_of_mem_hypPiece (b := true) hm).ne
    · exact absurd h0 (minkQ_lt_zero_of_mem_hypPiece (b := false) hm).ne
    · exact absurd h0 (show 0 < Causal.Flat.minkQ (σ : 𝕄) from hm).ne'
    · exact Or.inl hm
    · exact Or.inr hm
  · rintro (h | h)
    · exact h.1
    · exact h.1

/-- **The core estimate**: at a light-like `p`, if `|B(p, w)| ≥ c > 0` and `|Q(w)| ≤ K`, every point
`arcPt p w t`, `0 < t < π`, with `sin t < min (1/2) (c/(K+1))` is not light-like. -/
theorem minkQ_arcPt_ne_zero_of_null {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0) {w : 𝕄}
    {c K t : ℝ} (hc : 0 < c) (hB : c ≤ |Causal.Flat.minkB (p : 𝕄) w|)
    (hK : |Causal.Flat.minkQ w| ≤ K) (ht0 : 0 < t) (htπ : t < Real.pi)
    (hs : Real.sin t < min (1 / 2) (c / (K + 1))) :
    Causal.Flat.minkQ ((arcPt p w t : HS 2) : 𝕄) ≠ 0 := by
  set B := Causal.Flat.minkB (p : 𝕄) w
  set Q := Causal.Flat.minkQ w
  have hs0 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hK
  have hs1 : Real.sin t < 1 / 2 := hs.trans_le (min_le_left _ _)
  have hs2 : Real.sin t < c / (K + 1) := hs.trans_le (min_le_right _ _)
  have hs2' : Real.sin t * (K + 1) < c := (lt_div_iff₀ (by linarith)).1 hs2
  have hcos : 1 / 2 ≤ |Real.cos t| := by
    by_contra hlt
    rw [not_le] at hlt
    have hsc := Real.sin_sq_add_cos_sq t
    have hc2 : Real.cos t ^ 2 < 1 / 4 := by
      have := abs_lt.1 hlt
      nlinarith [this.1, this.2]
    nlinarith
  have hX : |2 * Real.cos t * B| ≥ c := by
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [abs_nonneg B, abs_nonneg (Real.cos t)]
  have hY : |Real.sin t * Q| < c := by
    rw [abs_mul, abs_of_pos hs0]
    nlinarith
  have hv : Causal.Flat.minkQ (arcVec p w t) ≠ 0 := by
    rw [minkQ_arcVec_of_null hp]
    refine mul_ne_zero hs0.ne' fun h0 => ?_
    have : 2 * Real.cos t * B = -(Real.sin t * Q) := by linarith
    rw [this, abs_neg] at hX
    linarith
  have hv0 : arcVec p w t ≠ 0 := fun h => hv (by rw [h]; simp [Causal.Flat.minkQ])
  rw [arcPt, coe_rayNormalize _ hv0, Causal.Flat.minkQ_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.2 hv0))) hv

namespace GammaLinkCircle.DevData

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **(2) Near both apices, no regular point of `𝔢(L)` is light-like**: at a light-like `p`, if the
developing map avoids the two tangent directions, there is `δ ∈ (0, π)` such that every regular
point of height `< δ` or `> π − δ` is read off `∂ℍ²±` by every chart. -/
theorem exists_ht_minkQ_ne_zero (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0)
    (hT : ∀ s, Δ.d s ∉ tangentDirs C.pt) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧ ∀ q : BiSusp L, q ∉ BiSusp.poles L →
      (BiSusp.ht q < δ ∨ Real.pi - δ < BiSusp.ht q) →
      ∀ e ∈ Δ.suspAtlas, q ∈ e.source → Causal.Flat.minkQ ((e q : HS 2) : 𝕄) ≠ 0 := by
  set p := C.pt
  set f : ℝ → ℝ := fun s => Causal.Flat.minkB (p : 𝕄) (Δ.vlift s) with hf
  have hfc : Continuous f := by
    simp only [hf, Causal.Flat.minkB]
    have := Δ.continuous_vlift
    fun_prop
  have hf0 : ∀ s, f s ≠ 0 := fun s h0 => hT s (by
    show nullPairing p (Δ.d s) = 0
    rw [← Δ.dirOf_vlift s, nullPairing_dirOf p hp (Δ.tpMk_vlift_ne s)]
    exact mul_eq_zero_of_right _ h0)
  have hQc : Continuous fun s => |Causal.Flat.minkQ (Δ.vlift s)| :=
    (Causal.Flat.continuous_minkQ.comp Δ.continuous_vlift).abs
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hIne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨s₀, -, hs₀⟩ := hI.exists_isMinOn hIne (hfc.abs.continuousOn)
  obtain ⟨s₁, -, hs₁⟩ := hI.exists_isMaxOn hIne hQc.continuousOn
  set c := |f s₀|
  set K := |Causal.Flat.minkQ (Δ.vlift s₁)|
  have hc : 0 < c := abs_pos.2 (hf0 s₀)
  have hK0 : 0 ≤ K := abs_nonneg _
  set δ := min (1 / 2) (c / (K + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hc (by linarith))
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  refine ⟨δ, hδ, by linarith [Real.pi_gt_three], fun q hqp hq e he hqe => ?_⟩
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective q
  obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
  have h0 := BiSusp.notMem_poles_iff.1 hqp
  rw [BiSusp.ht_mk] at h0 hq
  have hE : Δ.E (Int.fract s) = Δ.E s := by
    rw [← Δ.periodic.add_int (Int.fract s) ⌊s⌋, Int.fract_add_floor]
  rw [← hE] at hqe ⊢
  obtain ⟨g, hg⟩ := Δ.eventually_chart_lift' (X := Unit) (x₀ := ()) he
    (ŝ := fun _ => Int.fract s) continuous_const (τ := fun _ => t) h0.1 h0.2 hqe
  rw [hg.self_of_nhds]
  have hmem : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hsin : Real.sin t < δ := by
    rcases hq with hq | hq
    · exact (Real.sin_le h0.1.le).trans_lt hq
    · rw [← Real.sin_pi_sub]
      exact (Real.sin_le (by linarith [h0.2])).trans_lt (by linarith)
  have hne := minkQ_arcPt_ne_zero_of_null hp hc (hs₀ hmem) (hs₁ hmem) h0.1 h0.2 hsin
  intro hz
  rw [Ne, HS.minkQ_eq_zero_iff_mem_bd] at hne
  rw [HS.minkQ_eq_zero_iff_mem_bd] at hz
  rcases hz with hz | hz
  · exact hne (Or.inl ((HS.smul_mem_piece_iff _).1 hz))
  · exact hne (Or.inr ((HS.smul_mem_piece_iff _).1 hz))

/-- **(4) The apices are isolated photons**: at a light-like `p`, if the developing map avoids the
tangent directions, `p̄` and `−p̄` are photons of `𝔢(L)` and each has a neighbourhood meeting the
photon part in itself only. -/
theorem photonPart_isolated (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0)
    (hT : ∀ s, Δ.d s ∉ tangentDirs C.pt) :
    haveI := C.nonempty
    (∃ U ∈ 𝓝 (BiSusp.north L), U ∩ Δ.suspStructure.photonPart = {BiSusp.north L}) ∧
      (∃ U ∈ 𝓝 (BiSusp.south L), U ∩ Δ.suspStructure.photonPart = {BiSusp.south L}) := by
  haveI := C.nonempty
  obtain ⟨δ, hδ, hδπ, hreg⟩ := Δ.exists_ht_minkQ_ne_zero hp hT
  have hnot : ∀ q : BiSusp L, q ∉ BiSusp.poles L →
      (BiSusp.ht q < δ ∨ Real.pi - δ < BiSusp.ht q) → q ∉ Δ.suspStructure.photonPart := by
    intro q hqp hq hph
    have hs : q ∉ Δ.suspStructure.sing := hqp
    obtain ⟨e, he, hqe⟩ := Δ.suspStructure.exists_chart hs
    have hbd := (SingularHSStructure.mem_photonPart_iff_of_notMem_sing hs).1 hph e he hqe
    exact hreg q hqp hq e he hqe ((HS.minkQ_eq_zero_iff_mem_bd _).2 hbd)
  have hlink : ∀ (x : BiSusp L) {L₀ : Type} [TopologicalSpace L₀] {C₀ : GammaLinkCircle L₀},
      Δ.suspStructure.IsApexLink x C₀ → Causal.Flat.minkQ (C₀.pt : 𝕄) = 0 →
        x ∈ Δ.suspStructure.photonPart := by
    intro x L₀ _ C₀ h₀ hq₀
    refine (SingularHSStructure.mem_photonPart_iff_of_mem_sing h₀.mem_sing).2
      fun L' _ C' hC' => ?_
    have hr := h₀.region_eq_all hC'
    rcases (HS.minkQ_eq_zero_iff_mem_bd _).1 hq₀ with hb | hb
    · exact Or.inl (HS.mem_piece_iff_region.2 (hr.trans (HS.region_eq_of_mem hb)))
    · exact Or.inr (HS.mem_piece_iff_region.2 (hr.trans (HS.region_eq_of_mem hb)))
  have hpa : Causal.Flat.minkQ ((C.antipode.pt : HS 2) : 𝕄) = 0 := by
    rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, Causal.Flat.minkQ_neg]; exact hp
  have hN : BiSusp.ht (BiSusp.north L) = 0 := rfl
  have hS : BiSusp.ht (BiSusp.south L) = Real.pi := rfl
  refine ⟨⟨{q | BiSusp.ht q < δ},
    (isOpen_lt BiSusp.continuous_ht continuous_const).mem_nhds (show _ < δ by rw [hN]; exact hδ),
    ?_⟩, ⟨{q | Real.pi - δ < BiSusp.ht q},
    (isOpen_lt continuous_const BiSusp.continuous_ht).mem_nhds
      (show _ < BiSusp.ht _ by rw [hS]; linarith), ?_⟩⟩
  · ext q
    constructor
    · rintro ⟨hq, hph⟩
      by_cases hqp : q ∈ BiSusp.poles L
      · rcases hqp with h | h
        · exact BiSusp.eq_north_of_ht h
        · exfalso
          have h' : BiSusp.ht q < δ := hq
          rw [show BiSusp.ht q = Real.pi from h] at h'
          linarith
      · exact absurd hph (hnot q hqp (Or.inl hq))
    · rintro rfl
      exact ⟨show _ < δ by rw [hN]; exact hδ, hlink _ Δ.isApexLink_north hp⟩
  · ext q
    constructor
    · rintro ⟨hq, hph⟩
      by_cases hqp : q ∈ BiSusp.poles L
      · rcases hqp with h | h
        · exfalso
          have h' : Real.pi - δ < BiSusp.ht q := hq
          rw [show BiSusp.ht q = 0 from h] at h'
          linarith
        · exact BiSusp.eq_south_of_ht h
      · exact absurd hph (hnot q hqp (Or.inr hq))
    · rintro rfl
      exact ⟨show _ < BiSusp.ht _ by rw [hS]; linarith, hlink _ Δ.isApexLink_south hpa⟩

end GammaLinkCircle.DevData

namespace GammaLinkCircle

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **(3) A cuspidal or extreme BTZ-like developing map avoids the tangent directions**, for every
developing data. -/
theorem DevData.notMem_tangentDirs_of_cuspExtreme (Δ : C.DevData) {t : LinkType}
    (ht : t.IsCuspExtreme) (hC : C.HasType t) (s : ℝ) : Δ.d s ∉ tangentDirs C.pt := by
  have hp := (cuspExtreme_data ht hC).1
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨D, f, hDc, hD, hf⟩ := Δ.exists_lift θ
  have key : ∀ {E' : ℝ → L} {D' : ℝ → ℝ} {f' : GTilde}, C.IsLiftedDev θ E' D' f' →
      ∀ σ ∈ linkCover C.pt θ '' range D', σ ∉ tangentDirs C.pt := by
    intro E' D' f' h σ hσ hT
    have hpt := hC.pairType hθ h
    obtain ⟨hpar, hfix⟩ : GTilde.IsParabolic f' ∧ ∃ x, f' x = x := by
      obtain ⟨b, rfl | rfl⟩ := ht <;> cases b <;> exact ⟨hpt.2.1, hpt.2.2.1⟩
    have h0 : nullPairing C.pt σ = 0 := hT
    rcases h.null_degree_zero hp hpar hfix with hi | hi <;> rw [hi] at hσ
    · exact (show nullPairing C.pt σ < 0 from hσ).ne h0
    · exact (show 0 < nullPairing C.pt σ from hσ).ne' h0
  rcases Δ.isLiftedDev_or hDc hD hf with h | h
  · exact key h _ ⟨D s, ⟨s, rfl⟩, hD s⟩
  · exact key h _ ⟨D s, ⟨-s, by simp⟩, hD s⟩

/-- **The cuspidal / extreme BTZ-like apices are isolated photons** (l.1866–1868): for a circle of
type `.cuspidal b` or `.extremeBTZ b` and every developing data, `p̄` and `−p̄` are photons of
`𝔢(L)`, isolated in its photon part, with an explicit height `δ`. -/
theorem DevData.cuspExtreme_photon_isolated (Δ : C.DevData) {t : LinkType}
    (ht : t.IsCuspExtreme) (hC : C.HasType t) :
    haveI := C.nonempty
    (∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧ ∀ q : BiSusp L, q ∉ BiSusp.poles L →
      (BiSusp.ht q < δ ∨ Real.pi - δ < BiSusp.ht q) →
      ∀ e ∈ Δ.suspAtlas, q ∈ e.source → Causal.Flat.minkQ ((e q : HS 2) : 𝕄) ≠ 0) ∧
    (∃ U ∈ 𝓝 (BiSusp.north L), U ∩ Δ.suspStructure.photonPart = {BiSusp.north L}) ∧
      (∃ U ∈ 𝓝 (BiSusp.south L), U ∩ Δ.suspStructure.photonPart = {BiSusp.south L}) := by
  have hp := (cuspExtreme_data ht hC).1
  have hT := Δ.notMem_tangentDirs_of_cuspExtreme ht hC
  exact ⟨Δ.exists_ht_minkQ_ne_zero hp hT, Δ.photonPart_isolated hp hT⟩

end GammaLinkCircle

/-! ## In every singular HS-structure -/

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

/-- **A point with a cuspidal or extreme BTZ-like link at `p̄` is an isolated photon**, in every
singular HS-structure (l.1866–1868, the « points » among the photons): it is a photon, and some
neighbourhood meets the photon part in it only. -/
theorem IsApexLink.photon_isolated_of_cuspExtreme {x : M} {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (h : A.IsApexLink x C) {t : LinkType} (ht : t.IsCuspExtreme)
    (hC : C.HasType t) : ∃ U ∈ 𝓝 x, U ∩ A.photonPart = {x} := by
  obtain ⟨Δ, φ, hxφ, hφ, h0⟩ := id h
  haveI := C.nonempty
  have hp := (GammaLinkCircle.cuspExtreme_data ht hC).1
  obtain ⟨δ, hδ, hδπ, hreg⟩ :=
    Δ.exists_ht_minkQ_ne_zero hp (Δ.notMem_tangentDirs_of_cuspExtreme ht hC)
  have hxU : x ∈ φ.source ∩ φ ⁻¹' {q | BiSusp.ht q < δ} :=
    ⟨hxφ, show BiSusp.ht (φ x) < δ by rw [h0]; exact hδ⟩
  have hph : x ∈ A.photonPart := by
    refine (mem_photonPart_iff_of_mem_sing h.mem_sing).2 fun L' _ C' hC' => ?_
    have hr := h.region_eq_all hC'
    rcases (HS.minkQ_eq_zero_iff_mem_bd _).1 hp with hb | hb
    · exact Or.inl (HS.mem_piece_iff_region.2 (hr.trans (HS.region_eq_of_mem hb)))
    · exact Or.inr (HS.mem_piece_iff_region.2 (hr.trans (HS.region_eq_of_mem hb)))
  refine ⟨φ.source ∩ φ ⁻¹' {q | BiSusp.ht q < δ},
    (φ.isOpen_inter_preimage (isOpen_lt BiSusp.continuous_ht continuous_const)).mem_nhds hxU, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hyph⟩
    by_cases hys : y ∈ A.sing
    · have hpole : φ y ∈ BiSusp.poles L := (hφ.1 y hy.1).2 hys
      have hy0 : BiSusp.ht (φ y) = 0 := by
        rcases hpole with h' | h'
        · exact h'
        · exact absurd (h' ▸ hy.2 : Real.pi < δ) (not_lt.2 hδπ.le)
      have hxy : φ y = φ x := by
        rw [BiSusp.eq_north_of_ht hy0, BiSusp.eq_north_of_ht h0]
      exact φ.injOn hy.1 hxφ hxy
    · exfalso
      obtain ⟨e, he, hye⟩ := A.exists_chart hys
      have hnp : φ y ∉ BiSusp.poles L := fun h' => hys ((hφ.1 y hy.1).1 h')
      have hsupp : φ y ∈ support Δ.suspAtlas := by rw [Δ.support_suspAtlas]; exact hnp
      obtain ⟨e', he', hye'⟩ := mem_support.1 hsupp
      obtain ⟨g, hg⟩ := hφ.2 y hy.1 hys e he hye e' he' hye'
      have hQ := hreg (φ y) hnp (Or.inl hy.2) e' he' hye'
      have hbd := (mem_photonPart_iff_of_notMem_sing hys).1 hyph e he hye
      rw [hg.self_of_nhds] at hQ
      refine hQ ((HS.minkQ_eq_zero_iff_mem_bd _).2 ?_)
      rcases hbd with hb | hb
      · exact Or.inl ((HS.smul_mem_piece_iff _).2 hb)
      · exact Or.inr ((HS.smul_mem_piece_iff _).2 hb)
  · rintro rfl
    exact ⟨hxU, hph⟩

end SingularHSStructure

/-! ## Instances -/

/-- **Instance**: for each `b`, at a point `p` with `HS.region p = bdPiece b` (`∂ℍ²₊` for `true`,
`∂ℍ²₋` for `false`), each of the two types `.cuspidal b`, `.extremeBTZ b` has a circle at `p` and
developing data whose suspension is a singular HS-sphere with its height `δ` and `p̄`, `−p̄`
isolated photons. -/
theorem exists_cuspExtreme_photon_isolated (b : Bool) :
    ∃ p : HS 2, HS.region p = bdPiece b ∧ ∀ t : LinkType, (t = .cuspidal b ∨ t = .extremeBTZ b) →
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
        C.pt = p ∧ C.HasType t ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
        (∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧ ∀ q : BiSusp L, q ∉ BiSusp.poles L →
          (BiSusp.ht q < δ ∨ Real.pi - δ < BiSusp.ht q) →
          ∀ e ∈ Δ.suspAtlas, q ∈ e.source → Causal.Flat.minkQ ((e q : HS 2) : 𝕄) ≠ 0) ∧
        (∃ U ∈ 𝓝 (@BiSusp.north L C.nonempty),
          U ∩ Δ.suspStructure.photonPart = {@BiSusp.north L C.nonempty}) ∧
        (∃ U ∈ 𝓝 (@BiSusp.south L C.nonempty),
          U ∩ Δ.suspStructure.photonPart = {@BiSusp.south L C.nonempty}) := by
  obtain ⟨p, hr, hall⟩ := exists_cuspExtreme_hsSphere b
  refine ⟨p, hr, fun t ht => ?_⟩
  obtain ⟨L, _, C, Δ, hCp, hC, hS, -⟩ := hall t ht
  obtain ⟨h1, h2, h3⟩ := Δ.cuspExtreme_photon_isolated ⟨b, ht⟩ hC
  exact ⟨L, inferInstance, C, Δ, hCp, hC, hS, h1, h2, h3⟩

/-- **Instance of the hypotheses of `IsApexLink.photon_isolated_of_cuspExtreme`**: for each `b` and
each `t ∈ {cuspidal b, extremeBTZ b}`, the apex `p̄` of a suspension has a link `C` at `p̄` of type
`t` (and is therefore an isolated photon). -/
theorem exists_isApexLink_cuspExtreme (b : Bool) (t : LinkType)
    (ht : t = .cuspidal b ∨ t = .extremeBTZ b) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      Δ.suspStructure.IsApexLink (@BiSusp.north L C.nonempty) C ∧ t.IsCuspExtreme ∧
        C.HasType t ∧
        ∃ U ∈ 𝓝 (@BiSusp.north L C.nonempty),
          U ∩ Δ.suspStructure.photonPart = {@BiSusp.north L C.nonempty} := by
  obtain ⟨p, -, hall⟩ := exists_cuspExtreme_hsSphere b
  obtain ⟨L, _, C, Δ, -, hC, -⟩ := hall t ht
  haveI := C.nonempty
  exact ⟨L, inferInstance, C, Δ, Δ.isApexLink_north, ⟨b, ht⟩, hC,
    Δ.isApexLink_north.photon_isolated_of_cuspExtreme ⟨b, ht⟩ hC⟩

end GX
