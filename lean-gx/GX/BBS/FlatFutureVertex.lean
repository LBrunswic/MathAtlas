import GX.BBS.CTCOwn
import GX.BBS.InteractionFutures

/-!
# The future, the past and the closed causal curves at the vertex of `e(Σ)`, for every curvature

Target `T-gx-flat-futures` (`roadmap/roadmap.toml`; research target, kind `research`, no ledger label), part (2): Theorem « What is read on the surface » of Chapter 6 of
`lectures/particles`, flat case. 0 `sorry`, standard axioms only. No row of a paper is claimed.

The strict library has these statements for `κ = −1` (`GX.BBS.VertexOwnFutures`, `GX.BBS.CTCOwn`, `GX.BBS.InteractionFutures`). There, the inclusions `⊆` and the fact that a causal
curve does not leave the closed cone are proved for every `κ`; `κ = −1` is used for the radial curves only, and for the dilation which brings a closed curve near
the vertex. Here the first point is done for every `κ`, the second one for `κ = 0`.

## Main declarations

* `GX.klt_kStraight_ray`, `GX.kle_kStraight_null`: a time-like ray of the vertex is chronological on each side of it, a light-like one is causal, for every `κ`.
* **`GX.LiftedSingularHSStructure.ownChronFuture_vertex_all`**, `ownChronPast_vertex_all`: `I^±(p₀) = e(ℍ²±(Σ))`; **`ownCausalFuture_vertex_all`**,
  `ownCausalPast_vertex_all`: `J^±(p₀) = {p₀} ∪ e(ℍ²±(Σ) ∪ ∂ℍ²±(Σ))`. Every `κ`.
* **`GX.interaction_futures_all`**: the local future and the local past of an interaction of a singular spacetime of curvature `κ`, in the balls of a local model.
* `GX.LiftedSingularHSStructure.scale c`: the homothety `[σ, r] ↦ [σ, c r]`; `IsOwnCurve.scale`: for `κ = 0` it keeps the curves, through the vertex and along the singular
  rays too; `IsClosedOwnCurve.exists_near_vertex_flat`.
* **`GX.IsSingularHSSurface.bbslem_CTC_flat`**, `κ = 0`: the cone `e(Σ)` has a closed causal curve iff the de Sitter region of `Σ` has one; and then there are some in every
  neighbourhood of the vertex.
* Instances: `GX.exists_hs2_flat`, `GX.exists_misner_flat`; the hypotheses of `interaction_futures_all` hold for every `κ` for the cone over `HS²` with its vertex
  declared singular, `GX.isInteraction_hs2_vertex`.

## Hypothesis checklist

| target | here |
|---|---|
| `Σ` a surface of directions | ⚠ as for `κ = −1`: `IsLiftedSingularHSSurface S B`, and for the closed curves `S` paracompact |
| homeomorphic to the sphere | ⚠ weakened: not asked; compact, and this is proved, in `interaction_futures_all` |
| `I^±(o)`, `J⁺(o)` | ✓ with `J⁻(o)` also |
| « a closed causal curve in `e(Σ)` iff there is one in `Σ₀` » | ⚠ reading: extended closed causal curves, singular points allowed (DEC-272 (c)), SCOPE (c); for the curves in `Σ₀ ∖ 𝒮` it is `HasCCC` |
| « then every neighbourhood of `o` contains one » | ✓ |

## SCOPE (disclosed)

* **(a)** The length of the closed curves near the vertex, which `GX.IsSingularHSSurface.bbslem_CTC` bounds for `κ = −1`, is not treated for `κ = 0`.
* **(b)** The second clause is for `κ = 0` and, in the strict library, for `κ = −1`. For the closed curves which avoid the singular points it is there for every `κ`
  (`GX.IsSingularHSSurface.bbslem_CTC_if`).
* **(c)** An extended causal curve of `Σ` (`IsExtClosedCausalCurve`) is a curve `σ` with a radius `r` such that `[σ, r]` is a causal curve of `e(Σ)`. The notes define the causal curves of `Σ₀` by the unit
  vectors, at the singular points too. That a curve of the one kind is of the other is not proved here; it is, by hand, in the proof of the theorem in the notes. For the curves which avoid the
  singular points the last clause of `bbslem_CTC_flat` compares them.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The rays of the vertex, for every `κ` -/

section Ray

theorem kMetric_eq_div {κ : ℝ} (hκ : κ ≠ 0) (v : KAmb 2) : kMetric κ v = kForm κ v / κ := by
  simp only [kMetric, kForm]; field_simp

theorem kStraight_zero_kappa (u : 𝕄) : kStraight 0 u = (1, u) := by
  simp [kStraight, kStrX_of_nonpos, kStrM_of_nonpos]

/-- **At `κ = 0` the relations are those of `ℝ^{1,2}`.** -/
theorem klt_kStraight_zero_iff (u v : 𝕄) : KLt 0 (kStraight 0 u) (kStraight 0 v) ↔ Causal.Flat.IsFutureTimelike (v - u) := by
  rw [kStraight_zero_kappa, kStraight_zero_kappa]
  have hP : kPolar 0 ((1, u) : KAmb 2) (1, v) = 1 := by simp [kPolar]
  unfold KLt
  rw [hP, one_smul]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨by simpa [kTime] using h2, by simpa [kMetric] using h1⟩
  · intro h
    exact ⟨by norm_num, by simpa [kMetric] using h.2, by simpa [kTime] using h.1⟩

theorem kle_kStraight_zero_iff (u v : 𝕄) : KLe 0 (kStraight 0 u) (kStraight 0 v) ↔ Causal.Flat.IsFutureCausal (v - u) := by
  rw [kStraight_zero_kappa, kStraight_zero_kappa]
  have hP : kPolar 0 ((1, u) : KAmb 2) (1, v) = 1 := by simp [kPolar]
  unfold KLe IsKFuture
  rw [hP, one_smul]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨by simpa [kTime] using h2, by simpa [kMetric] using h1⟩
  · intro h
    exact ⟨by norm_num, by simpa [kMetric] using h.2, by simpa [kTime] using h.1⟩

/-- **A time-like ray of the vertex is chronological on each side of it**, for every `κ`. -/
theorem klt_kStraight_ray (κ : ℝ) {w : 𝕄} (hw : Causal.Flat.IsFutureTimelike w) {t₁ t₂ : ℝ} (h12 : t₁ < t₂) (h0 : 0 ≤ t₁ * t₂) :
    KLt κ (kStraight κ (t₁ • w)) (kStraight κ (t₂ • w)) := by
  have hwt := hw.1
  have hQ := hw.2
  have h21 : 0 < t₂ - t₁ := by linarith
  have hB' : Causal.Flat.minkB w w = Causal.Flat.minkQ w := (Causal.Flat.minkQ_eq_minkB w).symm
  have hm : ∀ u : 𝕄, kStraight κ u ∈ kModel κ 2 := fun u => kE_subset _ (kStraight_mem_kE _ _)
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · set c := κ * Causal.Flat.minkQ w with hc'
    have hc : 0 < c := mul_pos_of_neg_of_neg hκ hQ
    have hy : ∀ t : ℝ, κ * Causal.Flat.minkQ (t • w) = c * t ^ 2 := fun t => by
      rw [Causal.Flat.minkQ_smul]; simp only [c]; ring
    have hy0 : ∀ t : ℝ, 0 ≤ c * t ^ 2 := fun t => by positivity
    have hD1 : 0 < 4 + c * t₁ ^ 2 := by positivity
    have hD2 : 0 < 4 + c * t₂ ^ 2 := by positivity
    have h4 : 0 < 4 + c * t₁ * t₂ := by nlinarith
    have hP : kPolar κ (kStraight κ (t₁ • w)) (kStraight κ (t₂ • w)) =
        (4 - c * t₁ ^ 2) / (4 + c * t₁ ^ 2) * ((4 - c * t₂ ^ 2) / (4 + c * t₂ ^ 2)) +
          c * (4 / (4 + c * t₁ ^ 2) * t₁ * (4 / (4 + c * t₂ ^ 2) * t₂)) := by
      simp only [kStraight, kPolar, hy, kStrX_of_nonneg (hy0 _), kStrM_of_nonneg (hy0 _), Causal.Flat.minkB_smul_left,
        Causal.Flat.minkB_smul_right, hB']
      linear_combination (-(4 / (4 + c * t₁ ^ 2) * t₁ * (4 / (4 + c * t₂ ^ 2) * t₂))) * hc'
    have h5 : kPolar κ (kStraight κ (t₁ • w)) (kStraight κ (t₂ • w)) + 1 =
        2 * (4 + c * t₁ * t₂) ^ 2 / ((4 + c * t₁ ^ 2) * (4 + c * t₂ ^ 2)) := by rw [hP]; field_simp; ring
    have h6 : 1 - kPolar κ (kStraight κ (t₁ • w)) (kStraight κ (t₂ • w)) =
        8 * c * (t₂ - t₁) ^ 2 / ((4 + c * t₁ ^ 2) * (4 + c * t₂ ^ 2)) := by rw [hP]; field_simp; ring
    have h5' : 0 < kPolar κ (kStraight κ (t₁ • w)) (kStraight κ (t₂ • w)) + 1 := by rw [h5]; positivity
    have h6' : 0 < 1 - kPolar κ (kStraight κ (t₁ • w)) (kStraight κ (t₂ • w)) := by rw [h6]; positivity
    refine ⟨by linarith, ?_, ?_⟩
    · rw [kMetric_eq_div hκ.ne, kForm_sub_smul (hm _) (hm _)]
      exact div_neg_of_pos_of_neg (by nlinarith) hκ
    · have h7 : kTime κ (kStraight κ (t₁ • w)) (kStraight κ (t₂ • w) -
          kPolar κ (kStraight κ (t₁ • w)) (kStraight κ (t₂ • w)) • kStraight κ (t₁ • w)) =
          4 * w.1 * (t₂ - t₁) * (4 + c * t₁ * t₂) / ((4 + c * t₁ ^ 2) * (4 + c * t₂ ^ 2)) := by
        simp only [kTime, hκ.le, if_true, kStraight, hy, kStrX_of_nonneg (hy0 _), kStrM_of_nonneg (hy0 _), Prod.fst_sub,
          Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp
        ring
      rw [h7]; positivity
  · rw [klt_kStraight_zero_iff, ← sub_smul]
    exact isFutureTimelike_smul h21 hw
  · set c := -(κ * Causal.Flat.minkQ w) with hc'
    have hc : 0 < c := by rw [hc', neg_pos]; exact mul_neg_of_pos_of_neg hκ hQ
    have hy : ∀ t : ℝ, κ * Causal.Flat.minkQ (t • w) = -(c * t ^ 2) := fun t => by
      rw [Causal.Flat.minkQ_smul]; simp only [c]; ring
    have hy0 : ∀ t : ℝ, -(c * t ^ 2) ≤ 0 := fun t => neg_nonpos.2 (by positivity)
    set X₁ := √(1 + c * t₁ ^ 2) with hX1
    set X₂ := √(1 + c * t₂ ^ 2) with hX2
    have hp1 : 0 < 1 + c * t₁ ^ 2 := by positivity
    have hp2 : 0 < 1 + c * t₂ ^ 2 := by positivity
    have e1 : X₁ ^ 2 = 1 + c * t₁ ^ 2 := Real.sq_sqrt hp1.le
    have e2 : X₂ ^ 2 = 1 + c * t₂ ^ 2 := Real.sq_sqrt hp2.le
    have p1 : 0 < X₁ := Real.sqrt_pos.2 hp1
    have p2 : 0 < X₂ := Real.sqrt_pos.2 hp2
    have hP : kPolar κ (kStraight κ (t₁ • w)) (kStraight κ (t₂ • w)) = X₁ * X₂ - c * t₁ * t₂ := by
      simp only [kStraight, kPolar, hy, kStrX_of_nonpos (hy0 _), kStrM_of_nonpos (hy0 _), Causal.Flat.minkB_smul_left,
        Causal.Flat.minkB_smul_right, hB', sub_neg_eq_add, one_mul, ← hX1, ← hX2]
      linear_combination (-(t₁ * t₂)) * hc'
    have h5 : 1 < X₁ * X₂ - c * t₁ * t₂ := by
      have h6 : (1 + c * t₁ * t₂) ^ 2 < (X₁ * X₂) ^ 2 := by
        rw [mul_pow, e1, e2]; nlinarith [mul_pos hc (pow_pos h21 2)]
      have h7 := abs_lt_of_sq_lt_sq h6 (by positivity)
      linarith [(abs_lt.1 h7).2]
    refine ⟨by rw [hP]; linarith, ?_, ?_⟩
    · rw [kMetric_eq_div hκ.ne', kForm_sub_smul (hm _) (hm _), hP]
      exact div_neg_of_neg_of_pos (by nlinarith) hκ
    · have h7 : kTime κ (kStraight κ (t₁ • w)) (kStraight κ (t₂ • w) -
          kPolar κ (kStraight κ (t₁ • w)) (kStraight κ (t₂ • w)) • kStraight κ (t₁ • w)) =
          (t₂ - (X₁ * X₂ - c * t₁ * t₂) * t₁) * w.1 := by
        rw [hP]
        simp only [kTime, not_le.2 hκ, if_false, kStraight, hy, kStrM_of_nonpos (hy0 _), Prod.snd_sub, Prod.fst_sub, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, one_mul]
        ring
      rw [h7]
      refine mul_pos ?_ hwt
      -- `t₂ X₁² - X₁ X₂ t₁ = X₁ (t₂ X₁ - t₁ X₂)`
      have h8 : t₂ - (X₁ * X₂ - c * t₁ * t₂) * t₁ = X₁ * (t₂ * X₁ - t₁ * X₂) := by linear_combination (-t₂) * e1
      rw [h8]
      refine mul_pos p1 (sub_pos.2 ?_)
      rcases le_or_gt 0 t₁ with h | h
      · have : 0 < t₂ := lt_of_le_of_lt h h12
        refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
        rw [mul_pow, mul_pow, e1, e2]; nlinarith
      · have h2 : t₂ ≤ 0 := by nlinarith
        have : (-t₂ * X₁) < (-t₁ * X₂) := by
          refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) p2.le) ?_
          rw [mul_pow, mul_pow, e1, e2]; nlinarith
        linarith

/-- **A light-like ray of the vertex is causal**, for every `κ`. -/
theorem kle_kStraight_null (κ : ℝ) {w : 𝕄} (hw : Causal.Flat.IsFutureCausal w) (h : Causal.Flat.minkQ w = 0) {t₁ t₂ : ℝ}
    (h12 : t₁ ≤ t₂) : KLe κ (kStraight κ (t₁ • w)) (kStraight κ (t₂ • w)) := by
  have hy : ∀ t : ℝ, kStraight κ (t • w) = (1, t • w) := fun t => by
    simp [kStraight, Causal.Flat.minkQ_smul, h, kStrX_of_nonpos, kStrM_of_nonpos]
  have hP : kPolar κ ((1, t₁ • w) : KAmb 2) (1, t₂ • w) = 1 := by
    simp [kPolar, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB, h]
  have hv : (((1 : ℝ), t₂ • w) : KAmb 2) - (1 : ℝ) • (1, t₁ • w) = (0, (t₂ - t₁) • w) := by
    rw [one_smul, Prod.mk_sub_mk, sub_self, sub_smul]
  rw [hy, hy]
  refine ⟨by rw [hP]; norm_num, ?_⟩
  rw [hP, hv]
  refine ⟨by simp [kMetric, Causal.Flat.minkQ_smul, h], ?_⟩
  have : 0 ≤ (t₂ - t₁) * w.1 := mul_nonneg (by linarith) hw.1
  unfold kTime
  split_ifs <;> simpa using this

open GammaLinkCircle.DevData

theorem klt_radial_all (κ : ℝ) {b : Bool} {w : 𝕄} (hw : HypCone b w) {r : ℝ} (hr : 0 < r) {s₁ s₂ : ℝ}
    (h1 : s₁ ∈ Icc (0 : ℝ) 1) (h2 : s₂ ∈ Icc (0 : ℝ) 1) (h12 : s₁ < s₂) :
    KLt κ (kStraight κ (radPar b r s₁ • w)) (kStraight κ (radPar b r s₂ • w)) := by
  cases b
  · simp only [radPar, Bool.false_eq_true, if_false]
    have e : ∀ s : ℝ, ((1 - s) * r) • w = (-((1 - s) * r)) • (-w) := fun s => by
      rw [neg_smul, smul_neg, neg_neg]
    rw [e, e]
    refine klt_kStraight_ray κ hw (by nlinarith) ?_
    have : 0 ≤ (1 - s₁) * r := mul_nonneg (by linarith [h1.2]) hr.le
    have : 0 ≤ (1 - s₂) * r := mul_nonneg (by linarith [h2.2]) hr.le
    nlinarith
  · simp only [radPar, if_true]
    refine klt_kStraight_ray κ hw (by nlinarith) ?_
    have : 0 ≤ s₁ * r := mul_nonneg h1.1 hr.le
    have : 0 ≤ s₂ * r := mul_nonneg h2.1 hr.le
    nlinarith

theorem kle_radial_all (κ : ℝ) {b : Bool} {w : 𝕄} (hw : CausCone b w) {r : ℝ} (hr : 0 < r) {s₁ s₂ : ℝ}
    (h1 : s₁ ∈ Icc (0 : ℝ) 1) (h2 : s₂ ∈ Icc (0 : ℝ) 1) (h12 : s₁ < s₂) :
    KLe κ (kStraight κ (radPar b r s₁ • w)) (kStraight κ (radPar b r s₂ • w)) := by
  by_cases hQ : Causal.Flat.minkQ w < 0
  · exact (klt_radial_all κ (hypCone_of_causCone hw hQ) hr h1 h2 h12).kle
  · cases b
    · have h0 : Causal.Flat.minkQ (-w) = 0 := le_antisymm hw.2 (by rw [Causal.Flat.minkQ_neg]; exact not_lt.1 hQ)
      simp only [radPar, Bool.false_eq_true, if_false]
      have e : ∀ s : ℝ, ((1 - s) * r) • w = (-((1 - s) * r)) • (-w) := fun s => by
        rw [neg_smul, smul_neg, neg_neg]
      rw [e, e]
      exact kle_kStraight_null κ hw h0 (by nlinarith)
    · simp only [radPar, if_true]
      exact kle_kStraight_null κ hw (le_antisymm hw.2 (not_lt.1 hQ)) (by nlinarith)

end Ray

/-! ## 2. The future and the past of the vertex, for every `κ` -/

namespace LiftedSingularHSStructure

section Vertex

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S}

theorem isOwnCurve_rayCurve_klt_all (κ : ℝ) (hB : IsLiftedSingularHSSurface S B) {b : Bool} {σ : S}
    (hσ : σ ∈ B.toSingular.hypPart b) {r : ℝ} (hr : 0 < r) : B.IsOwnCurve κ (KLt κ) (rayCurve b σ r) := by
  obtain ⟨ω, hω⟩ := exists_isRayDir hB
  exact isOwnCurve_rayCurve hω hr fun w hw s₁ h₁ s₂ h₂ h12 => klt_radial_all κ ((hw.hypCone_iff hω b).2 hσ) hr h₁ h₂ h12

theorem isOwnCurve_rayCurve_kle_all (κ : ℝ) (hB : IsLiftedSingularHSSurface S B) {b : Bool} {σ : S}
    (hσ : σ ∈ B.causPart b) {r : ℝ} (hr : 0 < r) : B.IsOwnCurve κ (KLe κ) (rayCurve b σ r) := by
  obtain ⟨ω, hω⟩ := exists_isRayDir hB
  exact isOwnCurve_rayCurve hω hr fun w hw s₁ h₁ s₂ h₂ h12 => kle_radial_all κ ((hw.causCone_iff hω b).2 hσ) hr h₁ h₂ h12

/-- **`I⁺` of the vertex**, every `κ`: `I⁺(p₀) = e(ℍ²₊(Σ))`, singular points included. -/
theorem ownChronFuture_vertex_all (κ : ℝ) (hB : IsLiftedSingularHSSurface S B) {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.ownChronFuture κ x = suspCone (B.toSingular.hypPart true) := by
  refine (ownChronFuture_subset hB _ hx).antisymm ?_
  rintro _ ⟨⟨σ, r⟩, ⟨hσ, hr⟩, rfl⟩
  exact ⟨_, isOwnCurve_rayCurve_klt_all κ hB (b := true) hσ (NNReal.coe_pos.2 hr),
    Susp.eq_of_mem_O (by simpa using rayCurve_start true σ (r : ℝ)) hx, by simpa using rayCurve_end true σ r⟩

/-- **`I⁻` of the vertex**, every `κ`: `I⁻(p₀) = e(ℍ²₋(Σ))`. -/
theorem ownChronPast_vertex_all (κ : ℝ) (hB : IsLiftedSingularHSSurface S B) {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.ownChronPast κ x = suspCone (B.toSingular.hypPart false) := by
  refine (ownChronPast_subset hB _ hx).antisymm ?_
  rintro _ ⟨⟨σ, r⟩, ⟨hσ, hr⟩, rfl⟩
  exact ⟨_, isOwnCurve_rayCurve_klt_all κ hB (b := false) hσ (NNReal.coe_pos.2 hr),
    by simpa using rayCurve_end false σ r, Susp.eq_of_mem_O (by simpa using rayCurve_start false σ (r : ℝ)) hx⟩

/-- **`J⁺` of the vertex**, every `κ`: `J⁺(p₀) = {p₀} ∪ e(ℍ²₊(Σ) ∪ ∂ℍ²₊(Σ))`. -/
theorem ownCausalFuture_vertex_all (κ : ℝ) (hB : IsLiftedSingularHSSurface S B) {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.ownCausalFuture κ x = insert x (suspCone (B.causPart true)) := by
  refine Subset.antisymm (fun y hy => ?_) ?_
  · rcases ownCausalFuture_subset hB _ hx hy with h | h
    · exact Or.inl (Susp.eq_of_mem_O h hx)
    · exact Or.inr h
  · rintro _ (rfl | ⟨⟨σ, r⟩, ⟨hσ, hr⟩, rfl⟩)
    · exact ⟨_, B.isOwnCurve_const _ _, rfl, rfl⟩
    · exact ⟨_, isOwnCurve_rayCurve_kle_all κ hB (b := true) hσ (NNReal.coe_pos.2 hr),
        Susp.eq_of_mem_O (by simpa using rayCurve_start true σ (r : ℝ)) hx, by simpa using rayCurve_end true σ r⟩

/-- **`J⁻` of the vertex**, every `κ`: `J⁻(p₀) = {p₀} ∪ e(ℍ²₋(Σ) ∪ ∂ℍ²₋(Σ))`. -/
theorem ownCausalPast_vertex_all (κ : ℝ) (hB : IsLiftedSingularHSSurface S B) {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.ownCausalPast κ x = insert x (suspCone (B.causPart false)) := by
  refine Subset.antisymm (fun y hy => ?_) ?_
  · rcases ownCausalPast_subset hB _ hx hy with h | h
    · exact Or.inl (Susp.eq_of_mem_O h hx)
    · exact Or.inr h
  · rintro _ (rfl | ⟨⟨σ, r⟩, ⟨hσ, hr⟩, rfl⟩)
    · exact ⟨_, B.isOwnCurve_const _ _, rfl, rfl⟩
    · exact ⟨_, isOwnCurve_rayCurve_kle_all κ hB (b := false) hσ (NNReal.coe_pos.2 hr),
        by simpa using rayCurve_end false σ r, Susp.eq_of_mem_O (by simpa using rayCurve_start false σ (r : ℝ)) hx⟩

end Vertex

/-! ## 3. The homotheties of `e(Σ)` at `κ = 0` -/

section Scale

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {c : ℝ≥0}

/-- **The homothety of `e(Σ)`**: `[σ, r] ↦ [σ, c r]`. -/
def scale (c : ℝ≥0) (z : Susp S) : Susp S := Susp.mk (z.dir, c * z.r)

omit [TopologicalSpace S] in
theorem scale_r (z : Susp S) : (scale c z).r = c * z.r := rfl

omit [TopologicalSpace S] in
theorem scale_dir (hc : 0 < c) {z : Susp S} (hz : 0 < z.r) : (scale c z).dir = z.dir := Susp.dir_mk_of_pos (q := (z.dir, _)) (mul_pos hc hz)

omit [TopologicalSpace S] in
theorem scale_mem_O_iff (hc : 0 < c) (z : Susp S) : scale c z ∈ (Susp.O : Set (Susp S)) ↔ z ∈ (Susp.O : Set (Susp S)) := by
  show c * z.r = 0 ↔ z.r = 0
  simp [hc.ne']

theorem continuous_scale (hc : 0 < c) : Continuous (scale c : Susp S → Susp S) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases (zero_le : 0 ≤ z.r).eq_or_lt with h | h
  · have h1 : z ∈ (Susp.O : Set (Susp S)) := h.symm
    refine (Susp.hasBasis_nhds_O h1).tendsto_iff (Susp.hasBasis_nhds_O ((scale_mem_O_iff hc z).2 h1)) |>.2 fun δ hδ => ?_
    refine ⟨δ / c, div_pos hδ hc, fun y hy => ?_⟩
    show c * y.r < δ
    rw [mul_comm]; exact (lt_div_iff₀ hc).1 hy
  · exact Susp.continuous_mk.continuousAt.comp
      ((Susp.continuousAt_dir h).prodMk (continuousAt_const.mul Susp.continuous_r.continuousAt))

omit [TopologicalSpace S] in
theorem scale_injective (hc : 0 < c) : Function.Injective (scale c : Susp S → Susp S) := fun z z' h => by
  have h1 : z.r = z'.r := mul_left_cancel₀ hc.ne' (congrArg Susp.r h)
  by_cases h0 : 0 < z.r
  · have h2 := congrArg Susp.dir h
    rw [scale_dir hc h0, scale_dir hc (h1 ▸ h0)] at h2
    rw [← Susp.mk_dir_r z, ← Susp.mk_dir_r z', h1, h2]
  · have h2 : z.r = 0 := le_antisymm (not_lt.1 h0) zero_le
    exact Susp.eq_of_mem_O h2 (h1.symm.trans h2)

theorem radial_scale (hc : 0 < c) {z : Susp S} (hz : 0 < z.r) (a : LiftedChart S) : a.radial (scale c z) = (c : ℝ) • a.radial z := by
  rw [radial_eq, radial_eq, scale_dir hc hz, scale_r, NNReal.coe_mul, smul_smul]

theorem scale_mem_source_iff (hc : 0 < c) {a : LiftedChart S} {z : Susp S} :
    scale c z ∈ (a.kConeChart 0).source ↔ z ∈ (a.kConeChart 0).source := by
  rw [mem_kConeChart_source_iff, mem_kConeChart_source_iff, scale_r]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : 0 < z.r := pos_of_mul_pos_right h1 zero_le
    exact ⟨h3, by rwa [scale_dir hc h3] at h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mul_pos hc h1, by rwa [scale_dir hc h1]⟩

theorem scale_mem_sing_iff (hc : 0 < c) (z : Susp S) : scale c z ∈ (B.kSuspStructure 0).sing ↔ z ∈ (B.kSuspStructure 0).sing := by
  rcases (zero_le : 0 ≤ z.r).eq_or_lt with h | h
  · have h1 : z ∈ (Susp.O : Set (Susp S)) := h.symm
    exact iff_of_true (Or.inl ((scale_mem_O_iff hc z).2 h1)) (Or.inl h1)
  · rw [mem_kSuspSing_iff_dir (z := scale c z) (mul_pos hc h), scale_dir hc h, mem_kSuspSing_iff_dir h]

/-- **The homotheties keep the own curves**, `κ = 0`, for the time-like and the causal ones. -/
theorem IsOwnCurve.scale (hB : IsLiftedSingularHSSurface S B) {R : KAmb 2 → KAmb 2 → Prop} (hRi : IsKInvariant 0 R)
    (hc : 0 < c) (hR : ∀ u v : 𝕄, R (kStraight 0 u) (kStraight 0 v) → R (kStraight 0 ((c : ℝ) • u)) (kStraight 0 ((c : ℝ) • v)))
    {Γ : ℝ → Susp S} (h : B.IsOwnCurve 0 R Γ) : B.IsOwnCurve 0 R fun s => scale c (Γ s) := by
  haveI := hB.2.1
  obtain ⟨ω, hω⟩ := exists_isRayDir hB
  refine ⟨(continuous_scale hc).comp_continuousOn h.1, fun s hs => ⟨fun hn => ?_, fun hn hl => ?_, fun h0 => ?_⟩⟩
  · obtain ⟨_, ⟨a, ha, rfl⟩, δ, hδ, hw⟩ := (h.2 s hs).1 fun h' => hn ((scale_mem_sing_iff hc _).2 h')
    refine ⟨_, ⟨a, ha, rfl⟩, δ, hδ, fun u hu => ⟨(scale_mem_source_iff hc).2 (hw u hu).1, fun v hv huv => ?_⟩⟩
    have h1 := (mem_kConeChart_source_iff.1 (hw u hu).1).1
    have h2 := (mem_kConeChart_source_iff.1 (hw v hv).1).1
    have h3 := (hw u hu).2 v hv huv
    rw [LiftedChart.coe_kConeChart, LiftedChart.coe_kConeChart] at h3 ⊢
    rw [radial_scale hc h1, radial_scale hc h2]
    exact hR _ _ h3
  · have hO : Γ s ∉ (Susp.O : Set (Susp S)) := fun h' => hn ((scale_mem_O_iff hc _).2 h')
    have hr : 0 < (Γ s).r := Susp.notMem_O_iff.1 hO
    have hsA := (scale_mem_sing_iff hc _).1 hl.1
    have hσ := (mem_kSuspSing_iff_dir hr).1 hsA
    obtain ⟨-, -, -, -, -, L', tL', C', Δ', -, -, -, hv⟩ := B.isSingLinePoint_of_notMem_O 0 hB hsA hO
    have hcl' := (h.2 s hs).2.1 hO ⟨hsA, L', tL', C', Δ', hv⟩
    obtain ⟨L, _, C, Δ, φ, hσφ, hφ, hωσ⟩ := hω _ hσ
    have hψ := hφ.kSusp_isIso 0
    have hψsrc : ∀ {z : Susp S}, 0 < z.r → z.dir ∈ φ.source → z ∈ (Susp.posChart φ).source :=
      fun {z} h1 h2 => ⟨(z.dir, z.r), ⟨h2, h1⟩, Susp.mk_dir_r z⟩
    obtain ⟨ε, hε, hcl⟩ := CauchyPrinted.lineClause_in_model hψ hRi hs (h.1 s hs) hsA (hψsrc hr hσφ) hcl'
    have hdir := Susp.continuousAt_dir hr
    obtain ⟨δ₁, hδ₁, hw⟩ := exists_parWin_of_eventually h.1 hs (((hdir.eventually (φ.open_source.mem_nhds hσφ)).and
      (hdir.eventually (eventually_sing_eq hσ))).and ((isOpen_lt continuous_const Susp.continuous_r).mem_nhds hr))
    refine ⟨L, inferInstance, C, Δ, Susp.posChart φ, hψ, min ε δ₁, lt_min hε hδ₁, fun u hu => ?_, fun t ht u hu htu hor q₁ q₂ hq₁ hq₂ => ?_⟩
    · obtain ⟨⟨h1, -⟩, h3⟩ := hw u (parWin_mono (min_le_right _ _) hu)
      exact hψsrc (mul_pos hc h3) (by rw [scale_dir hc h3]; exact h1)
    · have key : ∀ u ∈ parWin s (min ε δ₁), ∀ q', Δ.IsDevVal 0 (Susp.posChart φ (LiftedSingularHSStructure.scale c (Γ u))) q' →
          ∃ v, Δ.IsDevVal 0 (Susp.posChart φ (Γ u)) (kStraight 0 v) ∧ q' = kStraight 0 ((c : ℝ) • v) := fun u hu q' hq' => by
        obtain ⟨⟨h1, h2⟩, h3⟩ := hw u (parWin_mono (min_le_right _ _) hu)
        obtain ⟨v, -, h4, h5⟩ := exists_devVal_of_scaled hφ h3 h1 (fun h' => by rw [h2 h']; exact hωσ) (NNReal.coe_pos.2 hc)
          (scale_dir hc h3) (by rw [scale_r, NNReal.coe_mul]) hq'
        exact ⟨v, h4, h5⟩
      obtain ⟨v₁, k1, rfl⟩ := key t ht q₁ hq₁
      obtain ⟨v₂, k2, rfl⟩ := key u hu q₂ hq₂
      rw [scale_mem_sing_iff hc, scale_mem_sing_iff hc] at hor
      exact hR _ _ (hcl t (parWin_mono (min_le_left _ _) ht) u (parWin_mono (min_le_left _ _) hu) htu hor _ _ k1 k2)
  · obtain ⟨ε, hε, hw⟩ := (h.2 s hs).2.2 ((scale_mem_O_iff hc _).1 h0)
    have key : ∀ z : Susp S, ∀ q', B.IsVDevVal 0 (LiftedSingularHSStructure.scale c z) q' →
        ∃ v, B.IsVDevVal 0 z (kStraight 0 v) ∧ q' = kStraight 0 ((c : ℝ) • v) := by
      rintro z q' (⟨h1, a, ha, h2, rfl⟩ | ⟨h1, rfl⟩)
      · have h3 := (scale_mem_source_iff hc).1 h2
        refine ⟨a.radial z, Or.inl ⟨fun h' => h1 ((scale_mem_sing_iff hc z).2 h'), a, ha, h3, (LiftedChart.coe_kConeChart _ _ _).symm⟩, ?_⟩
        rw [LiftedChart.coe_kConeChart, radial_scale hc (mem_kConeChart_source_iff.1 h3).1]
      · exact ⟨0, Or.inr ⟨(scale_mem_O_iff hc z).1 h1, kStraight_zero 0⟩, by rw [smul_zero, kStraight_zero]⟩
    refine ⟨ε, hε, fun s₁ h₁ s₂ h₂ h12 hor q₁ q₂ hq₁ hq₂ => ?_⟩
    obtain ⟨v₁, k1, rfl⟩ := key _ q₁ hq₁
    obtain ⟨v₂, k2, rfl⟩ := key _ q₂ hq₂
    rw [scale_mem_O_iff hc, scale_mem_O_iff hc] at hor
    exact hR _ _ (hw s₁ h₁ s₂ h₂ h12 hor _ _ k1 k2)

/-- **The homothety of a closed own causal curve is one**, `κ = 0`. -/
theorem IsClosedOwnCurve.scale (hB : IsLiftedSingularHSSurface S B) (hc : 0 < c) {Γ : ℝ → Susp S} (h : B.IsClosedOwnCurve 0 (KLe 0) Γ) :
    B.IsClosedOwnCurve 0 (KLe 0) fun s => scale c (Γ s) := by
  obtain ⟨h1, h2, s₁, hs₁, s₂, hs₂, hne⟩ := h
  refine ⟨h1.scale hB (isKInvariant_kle 0) hc fun u v h => ?_, by simp only [h2], s₁, hs₁, s₂, hs₂, fun e => hne (scale_injective hc e)⟩
  rw [kle_kStraight_zero_iff] at h ⊢
  rw [← smul_sub]
  exact isFutureCausal_smul_of_pos h (NNReal.coe_pos.2 hc)

/-- **Near the vertex**, `κ = 0`: a homothety of small ratio brings a closed causal curve into every neighbourhood of the vertex. -/
theorem IsClosedOwnCurve.exists_near_vertex_flat (hB : IsLiftedSingularHSSurface S B) {Γ : ℝ → Susp S}
    (hΓ : B.IsClosedOwnCurve 0 (KLe 0) Γ) {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) {U : Set (Susp S)} (hU : U ∈ 𝓝 x) :
    ∃ c : ℝ≥0, 0 < c ∧ B.IsClosedOwnCurve 0 (KLe 0) (fun s => LiftedSingularHSStructure.scale c (Γ s)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, LiftedSingularHSStructure.scale c (Γ s) ∈ U := by
  obtain ⟨δ, hδ, hU'⟩ := (Susp.hasBasis_nhds_O hx).mem_iff.1 hU
  obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) (Susp.continuous_r.comp_continuousOn hΓ.1.1)
  have h1 : 0 < (Γ s₀).r + 1 := by positivity
  refine ⟨δ / ((Γ s₀).r + 1), div_pos hδ h1, hΓ.scale hB (div_pos hδ h1), fun s hs => hU' ?_⟩
  show δ / ((Γ s₀).r + 1) * (Γ s).r < δ
  have h2 : (Γ s).r ≤ (Γ s₀).r := hmax hs
  calc δ / ((Γ s₀).r + 1) * (Γ s).r ≤ δ / ((Γ s₀).r + 1) * (Γ s₀).r := by gcongr
    _ < δ / ((Γ s₀).r + 1) * ((Γ s₀).r + 1) := by gcongr; exact lt_add_one _
    _ = δ := div_mul_cancel₀ _ h1.ne'

end Scale

end LiftedSingularHSStructure

/-- **The closed causal curves of a flat cone `e(Σ)`.** `A` is a singular HS-surface on a paracompact space `S`. It has a lifted structure `B`, and for
every such `B` which is a lifted singular HS-surface: `e(Σ)` has a closed own causal curve (not constant, the vertex and the rays over `𝒮`
allowed) iff `Σ` has an extended closed causal curve with values in the de Sitter region; if so, there are some in every neighbourhood of the vertex;
and `Σ` has an extended closed causal curve in `dS²(Σ) ∖ 𝒮` iff it has a closed causal curve in the sense of `HasCCC`. -/
theorem IsSingularHSSurface.bbslem_CTC_flat {S : Type*} [TopologicalSpace S] [ParacompactSpace S] {A : SingularHSStructure S}
    (hA : IsSingularHSSurface S A) :
    (∃ B : LiftedSingularHSStructure S, B.toSingular = A ∧ IsLiftedSingularHSSurface S B) ∧
    ∀ B : LiftedSingularHSStructure S, B.toSingular = A → IsLiftedSingularHSSurface S B →
      ((∃ Γ, B.IsClosedOwnCurve 0 (KLe 0) Γ) ↔ ∃ σ, B.IsExtClosedCausalCurve 0 σ ∧ ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ A.dsPart) ∧
      ((∃ Γ, B.IsClosedOwnCurve 0 (KLe 0) Γ) → ∀ x ∈ (Susp.O : Set (Susp S)), ∀ U ∈ 𝓝 x,
        ∃ Γ, B.IsClosedOwnCurve 0 (KLe 0) Γ ∧ ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ U) ∧
      ((∃ σ, B.IsExtClosedCausalCurve 0 σ ∧ ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ A.dsPart \ A.sing) ↔ A.HasCCC) := by
  refine ⟨hA.exists_lifted, ?_⟩
  rintro B rfl hB
  refine ⟨LiftedSingularHSStructure.exists_isClosedOwnCurve_iff hB 0, ?_,
    LiftedSingularHSStructure.exists_isExtClosedCausalCurve_reg_iff hB 0⟩
  rintro ⟨Γ, hΓ⟩ x hx U hU
  obtain ⟨c, -, h1, h2⟩ := hΓ.exists_near_vertex_flat hB hx hU
  exact ⟨_, h1, h2⟩

/-! ## 4. At an interaction of a singular spacetime of curvature `κ` -/

section Interaction

open LiftedSingularHSStructure

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S}

/-- In the ball `U_ε` of a local model at an interaction, for every `κ`: the local future is `e(ℍ⁺)`, the local past `e(ℍ⁻)`. -/
theorem futInSurf_ball_eq_all [CompactSpace S] {A : SingularKStructure κ M} (hB : IsLiftedSingularHSSurface S B)
    {φ : OpenPartialHomeomorph M (Susp S)} (hφ : A.IsIso (B.kSuspStructure κ) φ) {x : M} (hx : x ∈ φ.source)
    (hi : A.IsInteraction x) {ε : ℝ≥0} (hε : Susp.ball ε ⊆ φ.target) :
    A.FutInSurf (KLt κ) (φ.source ∩ φ ⁻¹' Susp.ball ε) x =
        φ.source ∩ φ ⁻¹' (suspCone (B.toSingular.hypPart true) ∩ Susp.ball ε) ∧
      A.PastInSurf (KLt κ) (φ.source ∩ φ ⁻¹' Susp.ball ε) x =
        φ.source ∩ φ ⁻¹' (suspCone (B.toSingular.hypPart false) ∩ Susp.ball ε) := by
  have hO := hi.map_mem_O hB hφ hx
  have e0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have e1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlt := isKInvariant_klt κ
  refine ⟨Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨γ, hγ, hU, h0', rfl⟩
    obtain ⟨Γ, h1, -, h3, h4⟩ := (mem_futInSurf_iff hB hφ hx hi hε hlt hx (hU 1 e1).1).1 ⟨γ, hγ, hU, h0', rfl⟩
    exact ⟨(hU 1 e1).1, ownChronFuture_subset hB κ hO ⟨Γ, h1, h3, h4⟩, (hU 1 e1).2⟩
  · rintro y ⟨hy, ⟨⟨σ, r⟩, ⟨hσ, hr⟩, he⟩, hyε⟩
    have hrε : r < ε := by have h' : φ y ∈ Susp.ball ε := hyε; rw [← he] at h'; exact h'
    exact (mem_futInSurf_iff hB hφ hx hi hε hlt hx hy).2
      ⟨_, isOwnCurve_rayCurve_klt_all κ hB (b := true) hσ (NNReal.coe_pos.2 hr), fun s hs => rayCurve_mem_ball true σ hr hrε hs,
        Susp.eq_of_mem_O (by simpa using rayCurve_start true σ (r : ℝ)) hO, by simpa [he] using rayCurve_end true σ r⟩
  · rintro y ⟨γ, hγ, hU, rfl, h0'⟩
    obtain ⟨Γ, h1, -, h3, h4⟩ := (mem_futInSurf_iff hB hφ hx hi hε hlt (hU 0 e0).1 hx).1 ⟨γ, hγ, hU, rfl, h0'⟩
    exact ⟨(hU 0 e0).1, ownChronPast_subset hB κ hO ⟨Γ, h1, h3, h4⟩, (hU 0 e0).2⟩
  · rintro y ⟨hy, ⟨⟨σ, r⟩, ⟨hσ, hr⟩, he⟩, hyε⟩
    have hrε : r < ε := by have h' : φ y ∈ Susp.ball ε := hyε; rw [← he] at h'; exact h'
    exact (mem_futInSurf_iff hB hφ hx hi hε hlt hy hx).2
      ⟨_, isOwnCurve_rayCurve_klt_all κ hB (b := false) hσ (NNReal.coe_pos.2 hr), fun s hs => rayCurve_mem_ball false σ hr hrε hs,
        by simpa [he] using rayCurve_end false σ r, Susp.eq_of_mem_O (by simpa using rayCurve_start false σ (r : ℝ)) hO⟩

/-- **At every interaction of a singular spacetime of curvature `κ`**, flat ones included. An interaction `x` has a local model
`e(Σ_x)`, `Σ_x` a compact singular HS-surface, `x` at the vertex; and in every such model, in every ball `U_ε` contained in it, the local future
of `x` is `e(ℍ⁺_x)` and its local past `e(ℍ⁻_x)`. -/
theorem interaction_futures_all {A : SingularKStructure κ M} (hM : IsSingularKSpacetime κ M A) {x : M} (hi : A.IsInteraction x) :
    (∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (φ : OpenPartialHomeomorph M (Susp S)),
      IsLiftedSingularHSSurface S B ∧ x ∈ φ.source ∧ A.IsIso (B.kSuspStructure κ) φ) ∧
    ∀ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (φ : OpenPartialHomeomorph M (Susp S)),
      IsLiftedSingularHSSurface S B → x ∈ φ.source → A.IsIso (B.kSuspStructure κ) φ →
        CompactSpace S ∧ φ x ∈ (Susp.O : Set (Susp S)) ∧ (∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ Susp.ball ε₀ ⊆ φ.target) ∧
        ∀ ε : ℝ≥0, Susp.ball ε ⊆ φ.target →
          A.FutInSurf (KLt κ) (φ.source ∩ φ ⁻¹' Susp.ball ε) x =
              φ.source ∩ φ ⁻¹' (suspCone (B.toSingular.hypPart true) ∩ Susp.ball ε) ∧
            A.PastInSurf (KLt κ) (φ.source ∩ φ ⁻¹' Susp.ball ε) x =
              φ.source ∩ φ ⁻¹' (suspCone (B.toSingular.hypPart false) ∩ Susp.ball ε) := by
  haveI := hM.1.locallyCompact
  refine ⟨?_, fun S _ B φ hB hx hφ => ?_⟩
  · obtain ⟨S, tS, B, hB, φ, hx, hφ⟩ := hM.2 x hi.1
    exact ⟨S, tS, B, φ, hB, hx, hφ⟩
  · have hO := hi.map_mem_O hB hφ hx
    haveI := compactSpace_of_model hx hO
    exact ⟨inferInstance, hO, (Susp.hasBasis_nhds_O hO).mem_iff.1 (φ.open_target.mem_nhds (φ.map_source hx)),
      fun ε hε => futInSurf_ball_eq_all hB hφ hx hi hε⟩

end Interaction

/-! ## 5. Instances -/

section Instances

open LiftedSingularHSStructure

/-- **A Misner link, flat**: every hypothesis holds for `Σ = 𝔢(L)`; there is a closed own causal curve in every neighbourhood of the vertex of the flat cone. -/
theorem exists_misner_flat : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType .misner ∧
    ParacompactSpace (BiSusp L) ∧ IsSingularHSSurface (BiSusp L) Δ.liftedSusp.toSingular ∧ IsLiftedSingularHSSurface (BiSusp L) Δ.liftedSusp ∧
    (Susp.O : Set (Susp (BiSusp L))).Nonempty ∧ ∀ x ∈ (Susp.O : Set (Susp (BiSusp L))), ∀ U ∈ 𝓝 x,
      ∃ Γ, Δ.liftedSusp.IsClosedOwnCurve 0 (KLe 0) Γ ∧ ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ U := by
  obtain ⟨L, _, C, Δ, hC, hO, hreg⟩ := exists_misner_hasRegCCC
  haveI := C.nonempty
  have φ := Classical.choice C.isCircle
  haveI := HyphypNonPositive.compactSpace_biSusp φ
  have hB := Δ.isLiftedSingularHSSurface
  haveI := hB.isSingularHSSurface.1.t2Space
  obtain ⟨Γ, hΓ, hns⟩ := (hreg 0).1
  have h1 : Δ.liftedSusp.IsClosedOwnCurve 0 (KLe 0) Γ :=
    (isClosedOwnCurve_iff hB).2 ⟨hΓ, fun s hs hO => hns s hs (Or.inl hO)⟩
  exact ⟨L, inferInstance, C, Δ, hC, inferInstance, hB.isSingularHSSurface, hB, hO, fun x hx U hU =>
    ((hB.isSingularHSSurface.bbslem_CTC_flat).2 _ rfl hB).2.1 ⟨Γ, h1⟩ x hx U hU⟩

/-- **`ℝ^{1,2}` as the flat cone over `HS²`**: the future of the vertex is not empty. -/
theorem exists_hs2_flat : ∃ x : Susp (HS 2), x ∈ (Susp.O : Set (Susp (HS 2))) ∧ Susp.mk (HS.pole 2, 1) ∈ hs2.ownChronFuture 0 x ∧
    hs2.ownChronFuture 0 x = suspCone (hs2.toSingular.hypPart true) := by
  have hx : Susp.mk (HS.pole 2, 0) ∈ (Susp.O : Set (Susp (HS 2))) := rfl
  have h := ownChronFuture_vertex_all 0 isLiftedSingularHSSurface_hs2 hx
  refine ⟨_, hx, ?_, h⟩
  rw [h]
  refine ⟨(HS.pole 2, 1), ⟨Or.inl ((mem_regPiece_iff_lift (B := hs2) (a := LiftedChart.hs2) rfl trivial _).2 ?_),
    show (0 : ℝ≥0) < 1 from one_pos⟩, rfl⟩
  exact ⟨by simp [LiftedChart.hs2, HS.pole], minkQ_pole_neg⟩

end Instances

end GX
