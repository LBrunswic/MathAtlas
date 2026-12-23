import GX.Lorentz.HSTorusPillowApex
import GX.Spherical.S3Model
import GX.BBS.LiftExistence

/-!
# BBS `bbsdef:Hcausal`, the « in other words » is false for HS-spheres: the quotient `S` of the regular HS-torus by its involution is homeomorphic to `𝕊²`

Research target `T-bbs-hcausal-pillow-sphere` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`
N61 § 6); DEC-231 (« the version for closed HS-surfaces and HS-spheres is a distinct statement »).
It concerns the sentence after `` `bbsdef:Hcausal` `` (`colI_v1.tex` l.1120–1125). **No label is
marked**: the definition (l.1114–1118) and the statement of record, the singular-line form
(`GX.GammaLinkCircle.isCausalLine_iff`), are not touched. 0 `sorry`, standard axioms only.

> In other words, a singular HS-surface is causal if the following singularity types are excluded:
> - space-like or light-like singularities of degree $\geq 4$,
> - Misner singularities. (l.1120–1125)
>
> […] each cone $e(\Sigma)$ must be a 3-ball, i.e. each surface $\Sigma$ must be
> actually homeomorphic to the 2-sphere. (l.963–964)

## Main declarations (namespace `GX.TorusPillow`)

* **(1) Coordinates on `Ω`.** With `(t, x, y)` the point of `HS²` and `q = minkQ`, the ratio
  `ρ = x/√(x² + |q|)` (`…ratio`) and the pair `(a, b)` (`…sqA`, `…sqB`): `(1, ρ)` on `closure ℍ²₊`,
  `(ρ, 1)` on `{X ≥ 0}`, `(−1, −ρ)` on `closure ℍ²₋`, `(−ρ, −1)` on `{X ≤ 0}` (`X = GX.hsTorusX`, on
  `closure dS²`). It runs on the boundary of the square `[−1, 1]²` (`…sq_mem`), is continuous on
  `Ω` across the photons (`…continuousOn_sq`), invariant under every boost `B_c` (`…sq_boost`), and
  `(a, b) ∘ R_π = (a, −b)` (`…sq_rotPi`). On `Γ = Ω ∩ {F = 0}` the point is
  `(a, ab, b√(1 − a²))` (`…coe_of_F_eq_zero`), and `Γ` is onto the boundary of the square
  (`…exists_of_square`); so `(F, a, b)` separates the points of `Ω` (`…eq_of_coords`).
* **(2) The map to `𝕊²`.** With `w = (a + ib)/|a + ib|`, `…toSphere σ` is
  `(cos (πF/ζ), Re w, sin (πF/ζ) Im w)`, normalized. The unnormalized point lies on
  `z² = (1 − x²)(1 − y²)`, `|x|, |y| ≤ 1` (`…vec_surface`), which every ray from `0` meets exactly
  once (`…ray_unique`, `…ray_exists`). `…toSphere` is continuous, onto, and its fibres are those of
  `Ω → S` (**`…toSphere_eq_iff`**).
* **(3) `S ≃ₜ 𝕊²`**: **`…pillowHomeo`**, for every `ζ > 0`, with `pillowHomeo (cls σ) = toSphere σ`
  (`…pillowHomeo_cls`), by compactness of `S`. The four cone points go to `(cos kπ, ±1, 0)/√2`
  (`…coe_pillowHomeo_conePt`).
* **Assembly** **`…pillow_sphere_spec`** (every `ζ > 0`); **the refutation**
  **`…not_forall_sphere_isCausal_of_not_isExcluded`**; instance `…pillow_sphere_one_instance`
  (`ζ = 1`).
* **`S` is a link**: `…exists_isSingularAdSSpacetime_pillow`, the suspension `e(S)` is a singular AdS
  spacetime (`GX.IsSingularHSSurface.exists_isSingularAdSSpacetime`, for a lift of the structure).

## Hypothesis checklist

| BBS / N61 § 6 | here |
|---|---|
| « a singular HS-surface » (l.1120) | ✓ `GX.IsSingularHSSurface`, compact and connected; the printed « oriented » (l.949) is not a field of it and is not stated: SCOPE (c) |
| « homeomorphic to the 2-sphere » (l.963–964, l.2176) | ✓ `Nonempty (S ≃ₜ GX.Sph2)`, the unit sphere of `ℝ³`, as for `𝔢(L)` in the strict library (`GX.GammaLinkCircle.DevData.btz_hsSphere`) |
| « the following singularity types are excluded » (l.1121–1124) | ✓ `GX.TorusPillow.IsExcluded`, for every local model at every singular point, at either apex |
| « is causal » (l.1116) | ✓ `GX.SingularHSStructure.IsCausal`; it fails by its second clause, « no CCC » |
| the points of `𝒮` are singular (DEC-226 (a)) | ✓ `¬ IsRegular` in every local model |
| positive (l.1862) | ✓ `IsPositive` and `IsPositiveGlue` |

## SCOPE (disclosed)

* **(a) What is refuted.** The sentence of l.1120–1125 read for HS-spheres. The reading for singular
  lines, the one of record (DEC-231 (e)), is true and proved. `GX.Lorentz.HSTorusPillowApex` refutes
  the reading for closed surfaces. Just before the definition, l.1109–1112 restrict attention to
  HS-surfaces without CCC: under that restriction the sentence is true, but then it says nothing about
  CCCs. What is refuted is the sentence as a criterion on the singularity types.
* **(b) What is not contradicted.** `bbsthm:thierry` (l.2175–2176) assumes `Σ` causal. That `S`
  is the link of a point of a singular AdS spacetime (l.957–964) is
  `exists_isSingularAdSSpacetime_pillow`.
* **(c) Orientation** (« oriented surface », l.949) is argued, not formalized: every chart change of
  `S` is in `SO₀(1,2)`, which preserves the orientation of `HS²`, since `τ` is induced by
  `R_π ∈ SO₀(1,2)`; and the orientation extends over the four points.
* **(d) Route.** The roadmap's three steps (`Ω ≃ₜ ℝ × Γ`, `Γ ≃ₜ Circle`, the quotient of the torus)
  are replaced by one continuous map with the right fibres; the homeomorphism `Γ ≃ₜ Circle` is not
  stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`Continuous.homeoOfEquivCompactToT2`; builds on the strict `GX.Lorentz.HSTorusPillowApex`,
`GX.Spherical.S3Model` (`Sph2`) and `GX.BBS.LiftExistence`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX.TorusPillow

open GX.TorusSwap

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The boost-invariant coordinates `(a, b)` -/

section Square

/-- The boost-invariant ratio `ρ = x₁/√(x₁² + |q|)`, `q = minkQ`. -/
def ratio (σ : HS 2) : ℝ :=
  (σ : 𝕄).2 0 / √((σ : 𝕄).2 0 ^ 2 + |Causal.Flat.minkQ (σ : 𝕄)|)

/-- The first coordinate: `±1` on `closure ℍ²±`, `ρ` on `D_I`, `−ρ` on `D_J`. -/
def sqA (σ : HS 2) : ℝ :=
  if Causal.Flat.minkQ (σ : 𝕄) ≤ 0 then (if 0 ≤ (σ : 𝕄).1 then 1 else -1)
  else (if 0 ≤ hsTorusX σ then ratio σ else -ratio σ)

/-- The second coordinate: `±ρ` on `closure ℍ²±`, `1` on `D_I`, `−1` on `D_J`. -/
def sqB (σ : HS 2) : ℝ :=
  if Causal.Flat.minkQ (σ : 𝕄) ≤ 0 then (if 0 ≤ (σ : 𝕄).1 then ratio σ else -ratio σ)
  else (if 0 ≤ hsTorusX σ then 1 else -1)

theorem fst_sq_of_minkQ_nonpos {σ : HS 2} (h : Causal.Flat.minkQ (σ : 𝕄) ≤ 0) :
    (σ : 𝕄).1 ^ 2 = 1 := by
  have hm := HS.max_abs_fst_norm_snd σ
  rw [minkQ_coords] at h
  have h1 := norm_sq_snd_two (σ : 𝕄)
  have h2 : ‖(σ : 𝕄).2‖ ≤ |(σ : 𝕄).1| := by
    refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
    rw [sq_abs]; linarith
  rw [max_eq_left h2] at hm
  rw [← sq_abs, hm, one_pow]

theorem sq_plus_hyp {σ : HS 2} (h : Causal.Flat.minkQ (σ : 𝕄) ≤ 0) (ht : 0 ≤ (σ : 𝕄).1) :
    sqA σ = 1 ∧ sqB σ = ratio σ := by
  simp [sqA, sqB, h, ht]

theorem sq_minus_hyp {σ : HS 2} (h : Causal.Flat.minkQ (σ : 𝕄) ≤ 0) (ht : (σ : 𝕄).1 ≤ 0) :
    sqA σ = -1 ∧ sqB σ = -ratio σ := by
  have h1 := fst_sq_of_minkQ_nonpos h
  have h2 : ¬ 0 ≤ (σ : 𝕄).1 := fun h0 => by
    rw [le_antisymm ht h0] at h1; norm_num at h1
  simp [sqA, sqB, h, h2]

/-- On the photons of `Ω`: `X = x₀ x₁`, and `ρ` is the sign of `x₁`. -/
theorem photon_coord {σ : HS 2} (h : Causal.Flat.minkQ (σ : 𝕄) = 0) :
    hsTorusX σ = (σ : 𝕄).1 * (σ : 𝕄).2 0 ∧ ratio σ = (σ : 𝕄).2 0 / |(σ : 𝕄).2 0| := by
  have h1 := fst_sq_of_minkQ_nonpos h.le
  constructor
  · simp [hsTorusX, nullDir, h1]
  · rw [ratio, h, abs_zero, add_zero, Real.sqrt_sq_eq_abs]

theorem pm_of_sq {t : ℝ} (h : t ^ 2 = 1) : t = 1 ∨ t = -1 := by
  have : (t - 1) * (t + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

theorem sq_I {σ : HS 2} (hΩ : σ ∈ hsTorusOmega) (h : 0 ≤ Causal.Flat.minkQ (σ : 𝕄))
    (hX : 0 ≤ hsTorusX σ) : sqA σ = ratio σ ∧ sqB σ = 1 := by
  rcases h.lt_or_eq with h | h
  · simp [sqA, sqB, not_le.2 h, hX]
  · obtain ⟨h1, h2⟩ := photon_coord h.symm
    have hX' : 0 < hsTorusX σ := lt_of_le_of_ne hX
      (Ne.symm ((mem_hsTorusOmega_iff_of_mem_closedDS h.le).1 hΩ))
    rw [h1] at hX'
    rcases pm_of_sq (fst_sq_of_minkQ_nonpos h.symm.le) with ht | ht
    · have hx : 0 < (σ : 𝕄).2 0 := by rw [ht] at hX'; linarith
      obtain ⟨e1, e2⟩ := sq_plus_hyp h.symm.le (by rw [ht]; norm_num)
      rw [e1, e2, h2, abs_of_pos hx, div_self hx.ne']; exact ⟨rfl, rfl⟩
    · have hx : (σ : 𝕄).2 0 < 0 := by rw [ht] at hX'; linarith
      obtain ⟨e1, e2⟩ := sq_minus_hyp h.symm.le (by rw [ht]; norm_num)
      rw [e1, e2, h2, abs_of_neg hx, div_neg, div_self hx.ne]; norm_num

theorem sq_J {σ : HS 2} (hΩ : σ ∈ hsTorusOmega) (h : 0 ≤ Causal.Flat.minkQ (σ : 𝕄))
    (hX : hsTorusX σ ≤ 0) : sqA σ = -ratio σ ∧ sqB σ = -1 := by
  have hX' : hsTorusX σ < 0 := lt_of_le_of_ne hX
    ((mem_hsTorusOmega_iff_of_mem_closedDS h).1 hΩ)
  rcases h.lt_or_eq with h | h
  · simp [sqA, sqB, not_le.2 h, not_le.2 hX']
  · obtain ⟨h1, h2⟩ := photon_coord h.symm
    rw [h1] at hX'
    rcases pm_of_sq (fst_sq_of_minkQ_nonpos h.symm.le) with ht | ht
    · have hx : (σ : 𝕄).2 0 < 0 := by rw [ht] at hX'; linarith
      obtain ⟨e1, e2⟩ := sq_plus_hyp h.symm.le (by rw [ht]; norm_num)
      rw [e1, e2, h2, abs_of_neg hx, div_neg, div_self hx.ne]; norm_num
    · have hx : 0 < (σ : 𝕄).2 0 := by rw [ht] at hX'; linarith
      obtain ⟨e1, e2⟩ := sq_minus_hyp h.symm.le (by rw [ht]; norm_num)
      rw [e1, e2, h2, abs_of_pos hx, div_self hx.ne']; exact ⟨rfl, rfl⟩

/-- `ρ ∘ R_π = −ρ`. -/
theorem ratio_rotPi (σ : HS 2) : ratio (rotPi • σ) = -ratio σ := by
  rw [ratio, ratio, minkQ_rotPi_smul, coe_rotPi_smul, rotPi_apply]
  simp [neg_div]

/-- **`R_π` fixes `a` and negates `b`** on `Ω`. -/
theorem sq_rotPi {σ : HS 2} (hΩ : σ ∈ hsTorusOmega) :
    sqA (rotPi • σ) = sqA σ ∧ sqB (rotPi • σ) = -sqB σ := by
  have hΩ' := rotPi_smul_mem_hsTorusOmega_iff.2 hΩ
  have hq := minkQ_rotPi_smul σ
  have ht : ((rotPi • σ : HS 2) : 𝕄).1 = (σ : 𝕄).1 := by rw [coe_rotPi_smul, rotPi_apply]
  have hr := ratio_rotPi σ
  have hX := hsTorusX_rotPi_smul σ
  rcases le_total (Causal.Flat.minkQ (σ : 𝕄)) 0 with h | h
  · rcases le_total 0 (σ : 𝕄).1 with h1 | h1
    · obtain ⟨a1, b1⟩ := sq_plus_hyp h h1
      obtain ⟨a2, b2⟩ := sq_plus_hyp (hq.trans_le h) (h1.trans_eq ht.symm)
      rw [a1, b1, a2, b2, hr]; exact ⟨rfl, rfl⟩
    · obtain ⟨a1, b1⟩ := sq_minus_hyp h h1
      obtain ⟨a2, b2⟩ := sq_minus_hyp (hq.trans_le h) (ht.trans_le h1)
      rw [a1, b1, a2, b2, hr]; exact ⟨rfl, rfl⟩
  · rcases le_total 0 (hsTorusX σ) with h1 | h1
    · obtain ⟨a1, b1⟩ := sq_I hΩ h h1
      obtain ⟨a2, b2⟩ := sq_J hΩ' (h.trans_eq hq.symm) (by rw [hX]; linarith)
      rw [a1, b1, a2, b2, hr, neg_neg]; exact ⟨rfl, rfl⟩
    · obtain ⟨a1, b1⟩ := sq_J hΩ h h1
      obtain ⟨a2, b2⟩ := sq_I hΩ' (h.trans_eq hq.symm) (by rw [hX]; linarith)
      rw [a1, b1, a2, b2, hr, neg_neg]; exact ⟨rfl, rfl⟩

/-- **`a` and `b` are invariant under every boost** `HS.boost 1 c`, on `Ω`. -/
theorem sq_boost (c : ℝ) {σ : HS 2} (hΩ : σ ∈ hsTorusOmega) :
    sqA (HS.boost (1 : Fin 2) c • σ) = sqA σ ∧ sqB (HS.boost (1 : Fin 2) c • σ) = sqB σ := by
  have hΩ' := boost_one_smul_mem_hsTorusOmega c hΩ
  obtain ⟨k, hk, hkB⟩ := HS.exists_coe_smul (HS.boost (1 : Fin 2) c) σ
  have hq : Causal.Flat.minkQ ((HS.boost (1 : Fin 2) c • σ : HS 2) : 𝕄) =
      k ^ 2 * Causal.Flat.minkQ (σ : 𝕄) := by
    rw [hkB, Causal.Flat.minkQ_smul, Causal.Flat.lorentz.minkQ_apply (HS.boost (1 : Fin 2) c).2]
  have hx : ((HS.boost (1 : Fin 2) c • σ : HS 2) : 𝕄).2 0 = k * (σ : 𝕄).2 0 := by
    rw [hkB, Prod.smul_snd, PiLp.smul_apply, boost_one_snd_zero, smul_eq_mul]
  have ht : ((HS.boost (1 : Fin 2) c • σ : HS 2) : 𝕄).1 = k / 2 *
      (Real.exp c * ((σ : 𝕄).1 + (σ : 𝕄).2 1) + Real.exp (-c) * ((σ : 𝕄).1 - (σ : 𝕄).2 1)) := by
    rw [hkB, eq_mink3 (σ : 𝕄), boost_one_mink3, Prod.smul_fst, smul_eq_mul]
    simp only [mink3_fst, mink3_snd_one, Real.cosh_eq, Real.sinh_eq]
    ring
  have hr : ratio (HS.boost (1 : Fin 2) c • σ) = ratio σ := by
    rw [ratio, ratio, hq, hx, abs_mul, abs_of_pos (pow_pos hk 2),
      show (k * (σ : 𝕄).2 0) ^ 2 + k ^ 2 * |Causal.Flat.minkQ (σ : 𝕄)| =
        k ^ 2 * ((σ : 𝕄).2 0 ^ 2 + |Causal.Flat.minkQ (σ : 𝕄)|) by ring,
      Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le, mul_div_mul_left _ _ hk.ne']
  have hk2 : 0 < k ^ 2 := pow_pos hk 2
  have e1 := Real.exp_pos c
  have e2 := Real.exp_pos (-c)
  rcases le_total (Causal.Flat.minkQ (σ : 𝕄)) 0 with h | h
  · have h' := hq.trans_le (mul_nonpos_of_nonneg_of_nonpos hk2.le h)
    have hy : |(σ : 𝕄).2 1| ≤ |(σ : 𝕄).1| := by
      rw [minkQ_coords] at h
      exact sq_le_sq.1 (by nlinarith [sq_nonneg ((σ : 𝕄).2 0)])
    rcases le_total 0 (σ : 𝕄).1 with h1 | h1
    · rw [abs_of_nonneg h1, abs_le] at hy
      obtain ⟨a1, b1⟩ := sq_plus_hyp h h1
      obtain ⟨a2, b2⟩ := sq_plus_hyp h' (by
        rw [ht]
        exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg e1.le (by linarith [hy.1]))
          (mul_nonneg e2.le (by linarith [hy.2]))))
      rw [a1, b1, a2, b2, hr]; exact ⟨rfl, rfl⟩
    · rw [abs_of_nonpos h1, abs_le] at hy
      obtain ⟨a1, b1⟩ := sq_minus_hyp h h1
      obtain ⟨a2, b2⟩ := sq_minus_hyp h' (by
        rw [ht]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (add_nonpos (mul_nonpos_of_nonneg_of_nonpos e1.le (by linarith [hy.2]))
            (mul_nonpos_of_nonneg_of_nonpos e2.le (by linarith [hy.1]))))
      rw [a1, b1, a2, b2, hr]; exact ⟨rfl, rfl⟩
  · have h' : 0 ≤ Causal.Flat.minkQ ((HS.boost (1 : Fin 2) c • σ : HS 2) : 𝕄) := by
      rw [hq]; exact mul_nonneg hk2.le h
    obtain ⟨m, hm, hX⟩ := hsTorusX_boost c (σ := σ) h
    rcases le_total 0 (hsTorusX σ) with h1 | h1
    · obtain ⟨a1, b1⟩ := sq_I hΩ h h1
      obtain ⟨a2, b2⟩ := sq_I hΩ' h' (by rw [hX]; exact mul_nonneg hm.le h1)
      rw [a1, b1, a2, b2, hr]; exact ⟨rfl, rfl⟩
    · obtain ⟨a1, b1⟩ := sq_J hΩ h h1
      obtain ⟨a2, b2⟩ := sq_J hΩ' h' (by
        rw [hX]; exact mul_nonpos_of_nonneg_of_nonpos hm.le h1)
      rw [a1, b1, a2, b2, hr]; exact ⟨rfl, rfl⟩

/-- On `Ω`, `x₁` and `q` do not vanish together. -/
theorem ratio_den_pos {σ : HS 2} (hΩ : σ ∈ hsTorusOmega) :
    0 < (σ : 𝕄).2 0 ^ 2 + |Causal.Flat.minkQ (σ : 𝕄)| := by
  rcases eq_or_ne (Causal.Flat.minkQ (σ : 𝕄)) 0 with h | h
  · have hX := (mem_hsTorusOmega_iff_of_mem_closedDS (σ := σ) h.symm.le).1 hΩ
    rw [(photon_coord h).1] at hX
    have := right_ne_zero_of_mul hX
    positivity
  · positivity

theorem continuousOn_ratio : ContinuousOn ratio hsTorusOmega := by
  have hq : Continuous fun σ : HS 2 => Causal.Flat.minkQ (σ : 𝕄) :=
    Causal.Flat.continuous_minkQ.comp continuous_subtype_val
  have hx : Continuous fun σ : HS 2 => (σ : 𝕄).2 0 :=
    (PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp continuous_subtype_val)
  exact hx.continuousOn.div ((hx.pow 2).add hq.abs).sqrt.continuousOn fun σ hσ =>
    (Real.sqrt_pos.2 (ratio_den_pos hσ)).ne'

/-- Gluing along two closed sets, inside any set. -/
theorem continuousOn_glue {X : Type*} [TopologicalSpace X] {f : X → ℝ} {s C D : Set X}
    (hC : IsClosed C) (hD : IsClosed D) (hs : ∀ x, x ∈ C ∨ x ∈ D) (h1 : ContinuousOn f (s ∩ C))
    (h2 : ContinuousOn f (s ∩ D)) : ContinuousOn f s := by
  intro x hx
  have key : ∀ {E : Set X}, IsClosed E → ContinuousOn f (s ∩ E) →
      ContinuousWithinAt f (s ∩ E) x := by
    intro E hE h
    by_cases hxE : x ∈ E
    · exact h x ⟨hx, hxE⟩
    · exact continuousWithinAt_of_notMem_closure fun h' =>
        hxE (hE.closure_subset_iff.2 inter_subset_right h')
  exact ((key hC h1).union (key hD h2)).mono fun y hy =>
    (hs y).imp (fun h => ⟨hy, h⟩) fun h => ⟨hy, h⟩

/-- **`a` and `b` are continuous on `Ω`**, across the photons. -/
theorem continuousOn_sq : ContinuousOn sqA hsTorusOmega ∧ ContinuousOn sqB hsTorusOmega := by
  have hq : Continuous fun σ : HS 2 => Causal.Flat.minkQ (σ : 𝕄) :=
    Causal.Flat.continuous_minkQ.comp continuous_subtype_val
  have ht : Continuous fun σ : HS 2 => (σ : 𝕄).1 := continuous_fst.comp continuous_subtype_val
  have c0 := continuous_const (X := HS 2) (y := (0 : ℝ))
  have key : ∀ f : HS 2 → ℝ,
      ContinuousOn f (hsTorusOmega ∩ {σ | Causal.Flat.minkQ (σ : 𝕄) ≤ 0} ∩ {σ | 0 ≤ (σ : 𝕄).1}) →
      ContinuousOn f (hsTorusOmega ∩ {σ | Causal.Flat.minkQ (σ : 𝕄) ≤ 0} ∩ {σ | (σ : 𝕄).1 ≤ 0}) →
      ContinuousOn f (hsTorusOmega ∩ {σ | 0 ≤ Causal.Flat.minkQ (σ : 𝕄)} ∩ {σ | 0 ≤ hsTorusX σ}) →
      ContinuousOn f (hsTorusOmega ∩ {σ | 0 ≤ Causal.Flat.minkQ (σ : 𝕄)} ∩ {σ | hsTorusX σ ≤ 0}) →
      ContinuousOn f hsTorusOmega := fun f h1 h2 h3 h4 =>
    continuousOn_glue (isClosed_le hq c0) (isClosed_le c0 hq)
      (fun σ => le_total (Causal.Flat.minkQ (σ : 𝕄)) 0)
      (continuousOn_glue (isClosed_le c0 ht) (isClosed_le ht c0)
        (fun σ => le_total 0 (σ : 𝕄).1) h1 h2)
      (continuousOn_glue (isClosed_le c0 continuous_hsTorusX)
        (isClosed_le continuous_hsTorusX c0) (fun σ => le_total 0 (hsTorusX σ)) h3 h4)
  have hr := continuousOn_ratio
  exact ⟨key _
      (continuousOn_const.congr fun σ h => (sq_plus_hyp h.1.2 h.2).1)
      (continuousOn_const.congr fun σ h => (sq_minus_hyp h.1.2 h.2).1)
      ((hr.mono fun σ h => h.1.1).congr fun σ h => (sq_I h.1.1 h.1.2 h.2).1)
      ((hr.mono fun σ h => h.1.1).neg.congr fun σ h => (sq_J h.1.1 h.1.2 h.2).1),
    key _
      ((hr.mono fun σ h => h.1.1).congr fun σ h => (sq_plus_hyp h.1.2 h.2).2)
      ((hr.mono fun σ h => h.1.1).neg.congr fun σ h => (sq_minus_hyp h.1.2 h.2).2)
      (continuousOn_const.congr fun σ h => (sq_I h.1.1 h.1.2 h.2).2)
      (continuousOn_const.congr fun σ h => (sq_J h.1.1 h.1.2 h.2).2)⟩

theorem ratio_sq_le (σ : HS 2) : ratio σ ^ 2 ≤ 1 := by
  rw [ratio, div_pow, Real.sq_sqrt (by positivity)]
  exact div_le_one_of_le₀ (by linarith [abs_nonneg (Causal.Flat.minkQ (σ : 𝕄))]) (by positivity)

/-- **`(a, b)` lies on the boundary of the square `[−1, 1]²`.** -/
theorem sq_mem {σ : HS 2} (hΩ : σ ∈ hsTorusOmega) :
    sqA σ ^ 2 ≤ 1 ∧ sqB σ ^ 2 ≤ 1 ∧ (sqA σ ^ 2 = 1 ∨ sqB σ ^ 2 = 1) := by
  have hr := ratio_sq_le σ
  rcases le_total (Causal.Flat.minkQ (σ : 𝕄)) 0 with h | h
  · rcases le_total 0 (σ : 𝕄).1 with h1 | h1
    · obtain ⟨a1, b1⟩ := sq_plus_hyp h h1
      rw [a1, b1]; norm_num [hr]
    · obtain ⟨a1, b1⟩ := sq_minus_hyp h h1
      rw [a1, b1]; norm_num [hr]
  · rcases le_total 0 (hsTorusX σ) with h1 | h1
    · obtain ⟨a1, b1⟩ := sq_I hΩ h h1
      rw [a1, b1]; norm_num [hr]
    · obtain ⟨a1, b1⟩ := sq_J hΩ h h1
      rw [a1, b1]; norm_num [hr]

/-- **On `Γ = Ω ∩ {F = 0}` the point is `(a, ab, b√(1 − a²))`.** -/
theorem coe_of_F_eq_zero {σ : HS 2} (hΩ : σ ∈ hsTorusOmega) (hF : hsTorusF σ = 0) :
    (σ : 𝕄) = mink3 (sqA σ) (sqA σ * sqB σ) (sqB σ * √(1 - sqA σ ^ 2)) := by
  have hPM : hsTorusP σ = hsTorusM σ := by
    refine Real.log_injOn_pos hΩ.1 hΩ.2 ?_
    rw [hsTorusF] at hF; linarith
  rcases lt_or_ge (Causal.Flat.minkQ (σ : 𝕄)) 0 with h | h
  · have ht2 := fst_sq_of_minkQ_nonpos h.le
    have ht := pm_of_sq ht2
    rw [hsTorusP_of_minkQ_neg h, hsTorusM_of_minkQ_neg h, ← sq_eq_sq_iff_abs_eq_abs] at hPM
    have hy : (σ : 𝕄).2 1 = 0 := by
      have h0 : (σ : 𝕄).1 * (σ : 𝕄).2 1 = 0 := by
        simp only [dsMisnerV, hsTorusW] at hPM; linear_combination hPM / 4
      refine (mul_eq_zero.1 h0).resolve_left fun h1 => ?_
      rw [h1] at ht2; norm_num at ht2
    have hr : ratio σ = (σ : 𝕄).2 0 := by
      have hs : (σ : 𝕄).2 0 ^ 2 + |Causal.Flat.minkQ (σ : 𝕄)| = 1 := by
        rw [abs_of_neg h, minkQ_coords, hy]; linear_combination ht2
      rw [ratio, hs, Real.sqrt_one, div_one]
    rcases ht with ht | ht
    · obtain ⟨a1, b1⟩ := sq_plus_hyp h.le (by rw [ht]; norm_num)
      rw [a1, b1, hr]
      exact mink3_ext (by simp [ht]) (by simp) (by simp [hy])
    · obtain ⟨a1, b1⟩ := sq_minus_hyp h.le (by rw [ht]; norm_num)
      rw [a1, b1, hr]
      exact mink3_ext (by simp [ht]) (by simp) (by simp [hy])
  · have hc := HS.closedDS_coord (σ := σ) h
    have hs := hsTorusX_sq_add_Y_sq (σ := σ) h
    rw [hsTorusP_of_mem_closedDS h, hsTorusM_of_mem_closedDS h] at hPM
    have hY : hsTorusY σ = 0 := by linarith
    have hl := leafPt_nullDir (ε := 1) (one_pow 2) hc.2
    have hx : (σ : 𝕄).2 0 = (σ : 𝕄).1 * hsTorusX σ := by
      have := congrArg (fun v : 𝕄 => v.2 0) hl
      change _ = _ at this
      simp only [leafPt, mink3_snd_zero] at this
      change (σ : 𝕄).1 * hsTorusX σ - 1 * √(1 - (σ : 𝕄).1 ^ 2) * hsTorusY σ = _ at this
      rw [hY] at this; linarith
    have hy : (σ : 𝕄).2 1 = √(1 - (σ : 𝕄).1 ^ 2) * hsTorusX σ := by
      have := congrArg (fun v : 𝕄 => v.2 1) hl
      simp only [leafPt, mink3_snd_one] at this
      change (σ : 𝕄).1 * hsTorusY σ + 1 * √(1 - (σ : 𝕄).1 ^ 2) * hsTorusX σ = _ at this
      rw [hY] at this; linarith
    have hX2 : hsTorusX σ ^ 2 = 1 := by rw [hY] at hs; linarith
    have hr : ratio σ = (σ : 𝕄).2 0 := by
      have hs : (σ : 𝕄).2 0 ^ 2 + |Causal.Flat.minkQ (σ : 𝕄)| = 1 := by
        rw [abs_of_nonneg h, minkQ_coords, add_assoc (-(σ : 𝕄).1 ^ 2), hc.1, hx]
        linear_combination (σ : 𝕄).1 ^ 2 * hX2
      rw [ratio, hs, Real.sqrt_one, div_one]
    rcases pm_of_sq hX2 with hX | hX
    · obtain ⟨a1, b1⟩ := sq_I hΩ h (by rw [hX]; norm_num)
      rw [a1, b1, hr]
      rw [hX] at hx hy
      exact mink3_ext (by simp [hx]) (by simp) (by simp [hx, hy])
    · obtain ⟨a1, b1⟩ := sq_J hΩ h (by rw [hX]; norm_num)
      rw [a1, b1, hr]
      rw [hX] at hx hy
      exact mink3_ext (by simp [hx]) (by simp) (by simp [hx, hy])

/-- **`Γ` is onto the boundary of the square.** -/
theorem exists_of_square {a b : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (h : a ^ 2 = 1 ∨ b ^ 2 = 1) :
    ∃ σ ∈ hsTorusOmega, hsTorusF σ = 0 ∧ sqA σ = a ∧ sqB σ = b := by
  have hs : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hn : ‖mink3 a (a * b) (b * √(1 - a ^ 2))‖ = 1 := by
    have h2 : ‖(mink3 a (a * b) (b * √(1 - a ^ 2))).2‖ = |b| := by
      rw [← abs_norm, ← sq_eq_sq_iff_abs_eq_abs, norm_sq_snd_two, mink3_snd_zero, mink3_snd_one]
      linear_combination b ^ 2 * hs
    rw [Prod.norm_def, h2, mink3_fst, Real.norm_eq_abs]
    have habs : ∀ {c : ℝ}, c ^ 2 = 1 → |c| = 1 := fun {c} h =>
      (pow_eq_one_iff_of_nonneg (abs_nonneg c) two_ne_zero).1 (by rw [sq_abs, h])
    have ha' := (sq_le_one_iff_abs_le_one _).1 ha
    have hb' := (sq_le_one_iff_abs_le_one _).1 hb
    rcases h with h | h
    · rw [habs h]; exact max_eq_left hb'
    · rw [habs h]; exact max_eq_right ha'
  let σ : HS 2 := ⟨_, mem_sphere_zero_iff_norm.2 hn⟩
  have h0 : (σ : 𝕄).1 = a := rfl
  have h1 : (σ : 𝕄).2 0 = a * b := mink3_snd_zero _ _ _
  have h2 : (σ : 𝕄).2 1 = b * √(1 - a ^ 2) := mink3_snd_one _ _ _
  have hq : Causal.Flat.minkQ (σ : 𝕄) = b ^ 2 - a ^ 2 := by
    rw [minkQ_coords, h0, h1, h2]; linear_combination b ^ 2 * hs
  have hX : hsTorusX σ = b := by
    simp only [hsTorusX, nullDir, mink3_snd_zero, h0, h1, h2]; linear_combination b * hs
  have hY : hsTorusY σ = 0 := by
    simp only [hsTorusY, nullDir, mink3_snd_one, h0, h1, h2]; ring
  have hΩ : σ ∈ hsTorusOmega := by
    rcases lt_or_ge (Causal.Flat.minkQ (σ : 𝕄)) 0 with h' | h'
    · exact mem_hsTorusOmega_of_minkQ_neg h'
    · rw [mem_hsTorusOmega_iff_of_mem_closedDS h', hX]
      rintro rfl
      rw [hq] at h'
      rcases h with h | h <;> nlinarith
  refine ⟨σ, hΩ, ?_, ?_⟩
  · rcases lt_or_ge (Causal.Flat.minkQ (σ : 𝕄)) 0 with h' | h'
    · have ha1 : a ^ 2 = 1 := by
        rw [hq] at h'; exact h.resolve_right fun hb1 => by linarith
      rw [hsTorusF, hsTorusP_of_minkQ_neg h', hsTorusM_of_minkQ_neg h']
      simp [dsMisnerV, hsTorusW, h2, ha1]
    · rw [hsTorusF, hsTorusP_of_mem_closedDS h', hsTorusM_of_mem_closedDS h', hY]; simp
  · have hr : ratio σ = a * b := by
      have : (σ : 𝕄).2 0 ^ 2 + |Causal.Flat.minkQ (σ : 𝕄)| = 1 := by
        rw [h1, hq]
        rcases h with h | h
        · rw [abs_of_nonpos (by linarith)]; linear_combination (b ^ 2 + 1) * h
        · rw [abs_of_nonneg (by linarith)]; linear_combination (a ^ 2 + 1) * h
      rw [ratio, this, Real.sqrt_one, div_one, h1]
    rcases h with h | h
    · have hq' : Causal.Flat.minkQ (σ : 𝕄) ≤ 0 := by rw [hq]; linarith
      rcases pm_of_sq h with rfl | rfl
      · obtain ⟨a1, b1⟩ := sq_plus_hyp hq' (by rw [h0]; norm_num)
        rw [a1, b1, hr]; norm_num
      · obtain ⟨a1, b1⟩ := sq_minus_hyp hq' (by rw [h0]; norm_num)
        rw [a1, b1, hr]; norm_num
    · have hq' : 0 ≤ Causal.Flat.minkQ (σ : 𝕄) := by rw [hq]; linarith
      rcases pm_of_sq h with rfl | rfl
      · obtain ⟨a1, b1⟩ := sq_I hΩ hq' (by rw [hX]; norm_num)
        rw [a1, b1, hr]; norm_num
      · obtain ⟨a1, b1⟩ := sq_J hΩ hq' (by rw [hX]; norm_num)
        rw [a1, b1, hr]; norm_num

/-- **`(F, a, b)` separates the points of `Ω`**: two points with the same `(a, b)` differ by the
boost by half the difference of `F`. -/
theorem eq_of_coords {σ τ : HS 2} (hσ : σ ∈ hsTorusOmega) (hτ : τ ∈ hsTorusOmega)
    {c : ℝ} (hF : hsTorusF τ = hsTorusF σ + 2 * c) (hA : sqA τ = sqA σ) (hB : sqB τ = sqB σ) :
    τ = HS.boost (1 : Fin 2) c • σ := by
  have key : ∀ {υ : HS 2}, υ ∈ hsTorusOmega →
      ((HS.boost (1 : Fin 2) (-(hsTorusF υ / 2)) • υ : HS 2) : 𝕄) =
        mink3 (sqA υ) (sqA υ * sqB υ) (sqB υ * √(1 - sqA υ ^ 2)) := by
    intro υ hυ
    obtain ⟨h1, h2⟩ := sq_boost (-(hsTorusF υ / 2)) hυ
    rw [coe_of_F_eq_zero (boost_one_smul_mem_hsTorusOmega _ hυ)
      (by rw [hsTorusF_boost _ hυ]; ring), h1, h2]
  have h : HS.boost (1 : Fin 2) (-(hsTorusF τ / 2)) • τ =
      HS.boost (1 : Fin 2) (-(hsTorusF σ / 2)) • σ :=
    Subtype.ext (by rw [key hτ, key hσ, hA, hB])
  have h2 := congrArg (HS.boost (1 : Fin 2) (hsTorusF τ / 2) • ·) h
  simp only [boost_smul_boost_smul] at h2
  rw [add_neg_cancel, boost_one_zero, one_smul] at h2
  rw [h2, hF]
  congr 2; ring

end Square

/-! ## 2. The map to the sphere -/

section Sphere

variable {ζ : ℝ}

/-- The angle `πF/ζ`: `B_ζ` turns it by `2π`, `R_π` changes its sign. -/
def ang (σ : HSTorus ζ) : ℝ := Real.pi / ζ * hsTorusF σ.val

/-- `1/√(a² + b²)`, the factor taking the boundary of the square to the unit circle. -/
def sqN (σ : HS 2) : ℝ := (√(sqA σ ^ 2 + sqB σ ^ 2))⁻¹

theorem sqN_pos {σ : HS 2} (hΩ : σ ∈ hsTorusOmega) : 0 < sqN σ := by
  refine inv_pos.2 (Real.sqrt_pos.2 ?_)
  rcases (sq_mem hΩ).2.2 with h | h <;> rw [h] <;> positivity

theorem sqN_spec {σ : HS 2} (hΩ : σ ∈ hsTorusOmega) :
    (sqN σ * sqA σ) ^ 2 + (sqN σ * sqB σ) ^ 2 = 1 := by
  have h : 0 < sqA σ ^ 2 + sqB σ ^ 2 := by
    rcases (sq_mem hΩ).2.2 with h | h <;> rw [h] <;> positivity
  rw [sqN, mul_pow, mul_pow, ← mul_add, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- `cos (πF/ζ)`. -/
def vecX (σ : HSTorus ζ) : ℝ := Real.cos (ang σ)

/-- `Re w`, `w = (a + ib)/|a + ib|`. -/
def vecY (σ : HSTorus ζ) : ℝ := sqN σ.val * sqA σ.val

/-- `sin (πF/ζ) · Im w`. -/
def vecZ (σ : HSTorus ζ) : ℝ := Real.sin (ang σ) * (sqN σ.val * sqB σ.val)

/-- The point `(x, y, z)` of `ℝ³ = ℝ ⊕ ℂ`. -/
def vec3 (x y z : ℝ) : Euc3 := WithLp.toLp 2 (x, (⟨y, z⟩ : ℂ))

theorem norm_vec3_sq (x y z : ℝ) : ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [vec3, norm_toLp_sq, Complex.sq_norm, Complex.normSq_mk]; ring

theorem vec3_inj {x y z x' y' z' : ℝ} (h : vec3 x y z = vec3 x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  have h1 := congrArg (fun v : Euc3 => v.fst) h
  have h2 := congrArg (fun v : Euc3 => v.snd.re) h
  have h3 := congrArg (fun v : Euc3 => v.snd.im) h
  exact ⟨h1, h2, h3⟩

theorem smul_vec3 (l x y z : ℝ) : l • vec3 x y z = vec3 (l * x) (l * y) (l * z) := by
  have : (l • (⟨y, z⟩ : ℂ)) = ⟨l * y, l * z⟩ := by apply Complex.ext <;> simp
  rw [vec3, ← WithLp.toLp_smul, Prod.smul_mk, this]; rfl

theorem continuous_vec3 : Continuous fun p : ℝ × ℝ × ℝ => vec3 p.1 p.2.1 p.2.2 := by
  refine (WithLp.prod_continuous_toLp 2 ℝ ℂ).comp (continuous_fst.prodMk ?_)
  have : (fun p : ℝ × ℝ × ℝ => (⟨p.2.1, p.2.2⟩ : ℂ)) =
      fun p => (p.2.1 : ℂ) + (p.2.2 : ℂ) * Complex.I :=
    funext fun p => Complex.mk_eq_add_mul_I _ _
  rw [this]; fun_prop

/-- **The image lies on the pillow surface** `z² = (1 − x²)(1 − y²)`, `|x|, |y| ≤ 1`. -/
theorem vec_surface (σ : HSTorus ζ) : vecX σ ^ 2 ≤ 1 ∧ vecY σ ^ 2 ≤ 1 ∧
    vecZ σ ^ 2 = (1 - vecX σ ^ 2) * (1 - vecY σ ^ 2) := by
  have h1 := sqN_spec σ.val_mem
  have h2 := Real.sin_sq_add_cos_sq (ang σ)
  refine ⟨Real.cos_sq_le_one _, ?_, ?_⟩
  · rw [vecY]; linarith [sq_nonneg (sqN σ.val * sqB σ.val)]
  · rw [vecX, vecY, vecZ, mul_pow, show 1 - Real.cos (ang σ) ^ 2 = Real.sin (ang σ) ^ 2 by linarith,
      show 1 - (sqN σ.val * sqA σ.val) ^ 2 = (sqN σ.val * sqB σ.val) ^ 2 by linarith]

theorem vec3_ne_zero {x y z : ℝ} (h : z ^ 2 = (1 - x ^ 2) * (1 - y ^ 2)) : vec3 x y z ≠ 0 := by
  intro h0
  have h1 := norm_vec3_sq x y z
  rw [h0, norm_zero] at h1
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  rw [hx, hy] at h h1
  linarith

theorem ray_aux {l x y z : ℝ} (hl : 1 ≤ l) (hx : (l * x) ^ 2 ≤ 1) (hy : (l * y) ^ 2 ≤ 1)
    (h : z ^ 2 = (1 - x ^ 2) * (1 - y ^ 2))
    (h' : (l * z) ^ 2 = (1 - (l * x) ^ 2) * (1 - (l * y) ^ 2)) : l = 1 := by
  by_contra hne
  have hl1 : 1 < l := lt_of_le_of_ne hl (Ne.symm hne)
  have hm : 1 < l ^ 2 := by nlinarith
  rw [mul_pow] at hx hy
  rw [mul_pow, mul_pow, mul_pow] at h'
  have h1 : (1 - l ^ 2 * x ^ 2) * (1 - l ^ 2 * y ^ 2) ≤ (1 - x ^ 2) * (1 - y ^ 2) :=
    mul_le_mul (by nlinarith [sq_nonneg x]) (by nlinarith [sq_nonneg y]) (by linarith)
      (by nlinarith [sq_nonneg x])
  have hz : z ^ 2 = 0 := by nlinarith [sq_nonneg z]
  have hx1 : 0 < 1 - x ^ 2 := by nlinarith [sq_nonneg x]
  have hy1 : 0 < 1 - y ^ 2 := by nlinarith [sq_nonneg y]
  have := mul_pos hx1 hy1
  linarith

/-- **A ray from `0` meets the pillow surface once.** -/
theorem ray_unique {l x y z : ℝ} (hl : 0 < l) (hx : x ^ 2 ≤ 1) (hy : y ^ 2 ≤ 1)
    (hx' : (l * x) ^ 2 ≤ 1) (hy' : (l * y) ^ 2 ≤ 1)
    (h : z ^ 2 = (1 - x ^ 2) * (1 - y ^ 2))
    (h' : (l * z) ^ 2 = (1 - (l * x) ^ 2) * (1 - (l * y) ^ 2)) : l = 1 := by
  rcases le_total 1 l with h1 | h1
  · exact ray_aux h1 hx' hy' h h'
  · have e : ∀ w : ℝ, l⁻¹ * (l * w) = w := fun w => inv_mul_cancel_left₀ hl.ne' w
    have := ray_aux (l := l⁻¹) (x := l * x) (y := l * y) (z := l * z) ((one_le_inv₀ hl).2 h1)
      (by rw [e]; exact hx) (by rw [e]; exact hy) h' (by rw [e, e, e]; exact h)
    exact inv_eq_one.1 this

/-- **Every ray from `0` meets the pillow surface.** -/
theorem ray_exists {p q r : ℝ} (h : p ^ 2 + q ^ 2 + r ^ 2 = 1) :
    ∃ l : ℝ, 0 < l ∧ (l * p) ^ 2 ≤ 1 ∧ (l * q) ^ 2 ≤ 1 ∧
      (l * r) ^ 2 = (1 - (l * p) ^ 2) * (1 - (l * q) ^ 2) := by
  set m := max (p ^ 2) (q ^ 2) with hm
  have hpm : p ^ 2 ≤ m := le_max_left _ _
  have hqm : q ^ 2 ≤ m := le_max_right _ _
  rcases (sq_nonneg p |>.trans hpm).eq_or_lt with h0 | h0
  · have hp : p ^ 2 = 0 := le_antisymm (hpm.trans h0.symm.le) (sq_nonneg p)
    have hq : q ^ 2 = 0 := le_antisymm (hqm.trans h0.symm.le) (sq_nonneg q)
    refine ⟨1, one_pos, ?_, ?_, ?_⟩ <;> simp only [one_mul, hp, hq] <;> linarith
  · let f : ℝ → ℝ := fun μ => (1 - μ * p ^ 2) * (1 - μ * q ^ 2) - μ * r ^ 2
    have hf : ContinuousOn f (Icc 0 m⁻¹) := by fun_prop
    have h1 : f m⁻¹ ≤ 0 := by
      have h2 : (1 - m⁻¹ * p ^ 2) * (1 - m⁻¹ * q ^ 2) = 0 := by
        rcases max_choice (p ^ 2) (q ^ 2) with h3 | h3
        · rw [← h3, ← hm, inv_mul_cancel₀ h0.ne']; ring
        · rw [show q ^ 2 = m by rw [hm, h3], inv_mul_cancel₀ h0.ne']; ring
      have : 0 ≤ m⁻¹ * r ^ 2 := by positivity
      simp only [f, h2]; linarith
    obtain ⟨μ, ⟨hμ0, hμ1⟩, hμ⟩ := intermediate_value_Icc' (inv_pos.2 h0).le hf
      (show (0 : ℝ) ∈ Icc (f m⁻¹) (f 0) from ⟨h1, by simp [f]⟩)
    have hμpos : 0 < μ := lt_of_le_of_ne hμ0 fun h => by
      rw [← h] at hμ; simp [f] at hμ
    have hs : √μ ^ 2 = μ := Real.sq_sqrt hμ0
    have hb : ∀ {w : ℝ}, w ≤ m → μ * w ≤ 1 := fun {w} hw => by
      calc μ * w ≤ μ * m := mul_le_mul_of_nonneg_left hw hμ0
        _ ≤ m⁻¹ * m := mul_le_mul_of_nonneg_right hμ1 h0.le
        _ = 1 := inv_mul_cancel₀ h0.ne'
    refine ⟨√μ, Real.sqrt_pos.2 hμpos, ?_, ?_, ?_⟩
    · rw [mul_pow, hs]; exact hb hpm
    · rw [mul_pow, hs]; exact hb hqm
    · rw [mul_pow, mul_pow, mul_pow, hs]; simp only [f] at hμ; linarith

/-- **The map `Ω → 𝕊²`**: `(cos (πF/ζ), Re w, sin (πF/ζ) Im w)`, normalized. -/
def toSphere (σ : HSTorus ζ) : Sph2 :=
  ⟨‖vec3 (vecX σ) (vecY σ) (vecZ σ)‖⁻¹ • vec3 (vecX σ) (vecY σ) (vecZ σ),
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (vec3_ne_zero (vec_surface σ).2.2))⟩

theorem continuous_toSphere : Continuous (toSphere : HSTorus ζ → Sph2) := by
  have hF : Continuous (ang : HSTorus ζ → ℝ) := continuous_const.mul HSTorus.continuous_logF
  have hA : Continuous fun σ : HSTorus ζ => sqA σ.val :=
    continuousOn_iff_continuous_restrict.1 continuousOn_sq.1
  have hB : Continuous fun σ : HSTorus ζ => sqB σ.val :=
    continuousOn_iff_continuous_restrict.1 continuousOn_sq.2
  have hN : Continuous fun σ : HSTorus ζ => sqN σ.val :=
    ((hA.pow 2).add (hB.pow 2)).sqrt.inv₀ fun σ h => (sqN_pos σ.val_mem).ne' (by
      rw [sqN]; exact inv_eq_zero.2 h)
  have hV : Continuous fun σ : HSTorus ζ => vec3 (vecX σ) (vecY σ) (vecZ σ) :=
    continuous_vec3.comp ((Real.continuous_cos.comp hF).prodMk
      ((hN.mul hA).prodMk ((Real.continuous_sin.comp hF).mul (hN.mul hB))))
  exact ((hV.norm.inv₀ fun σ => norm_ne_zero_iff.2 (vec3_ne_zero (vec_surface σ).2.2)).smul
    hV).subtype_mk _

/-- `toSphere` remembers the three coordinates. -/
theorem toSphere_eq_iff_vec {σ τ : HSTorus ζ} : toSphere σ = toSphere τ ↔
    vecX τ = vecX σ ∧ vecY τ = vecY σ ∧ vecZ τ = vecZ σ := by
  constructor
  · intro h
    have h1 : ‖vec3 (vecX σ) (vecY σ) (vecZ σ)‖⁻¹ • vec3 (vecX σ) (vecY σ) (vecZ σ) =
        ‖vec3 (vecX τ) (vecY τ) (vecZ τ)‖⁻¹ • vec3 (vecX τ) (vecY τ) (vecZ τ) :=
      congrArg Subtype.val h
    have hs := vec_surface σ
    have ht := vec_surface τ
    have n1 := norm_pos_iff.2 (vec3_ne_zero hs.2.2)
    have n2 := norm_pos_iff.2 (vec3_ne_zero ht.2.2)
    set N := ‖vec3 (vecX σ) (vecY σ) (vecZ σ)‖
    set N' := ‖vec3 (vecX τ) (vecY τ) (vecZ τ)‖
    have h2 : (N' * N⁻¹) • vec3 (vecX σ) (vecY σ) (vecZ σ) =
        vec3 (vecX τ) (vecY τ) (vecZ τ) := by
      rw [mul_smul, h1, smul_smul, mul_inv_cancel₀ n2.ne', one_smul]
    rw [smul_vec3] at h2
    obtain ⟨e1, e2, e3⟩ := vec3_inj h2
    rw [← e1, ← e2, ← e3] at ht
    have hl := ray_unique (mul_pos n2 (inv_pos.2 n1)) hs.1 hs.2.1 ht.1 ht.2.1 hs.2.2 ht.2.2
    rw [hl, one_mul] at e1 e2 e3
    exact ⟨e1.symm, e2.symm, e3.symm⟩
  · rintro ⟨h1, h2, h3⟩
    refine Subtype.ext ?_
    simp only [toSphere, h1, h2, h3]

/-- On the boundary of the square, the direction of `(a, b)` determines `(a, b)`. -/
theorem square_ray {l a b a' b' : ℝ} (hl : 0 < l) (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1)
    (h : a ^ 2 = 1 ∨ b ^ 2 = 1) (ha' : a' ^ 2 ≤ 1) (hb' : b' ^ 2 ≤ 1)
    (h' : a' ^ 2 = 1 ∨ b' ^ 2 = 1) (e1 : a' = l * a) (e2 : b' = l * b) : a' = a ∧ b' = b := by
  have hl2 : l ^ 2 = 1 := by
    rw [e1, mul_pow] at ha' h'
    rw [e2, mul_pow] at hb' h'
    have h0 := sq_nonneg l
    refine le_antisymm ?_ ?_
    · rcases h with h | h
      · rw [h, mul_one] at ha'; exact ha'
      · rw [h, mul_one] at hb'; exact hb'
    · rcases h' with h' | h' <;> nlinarith
  have : l = 1 := (pow_eq_one_iff_of_nonneg hl.le two_ne_zero).1 hl2
  rw [e1, e2, this, one_mul, one_mul]; exact ⟨rfl, rfl⟩

theorem ang_eq_iff (hζ : 0 < ζ) {f f' : ℝ} {n : ℤ} :
    Real.pi / ζ * f' = 2 * n * Real.pi + Real.pi / ζ * f ↔ f' = f + 2 * (n * ζ) := by
  have hπ := Real.pi_pos.ne'
  have hζ' := hζ.ne'
  constructor
  · intro h
    field_simp at h
    linarith
  · rintro rfl
    field_simp
    ring

/-- **The fibres of `Ω → 𝕊²` are those of `Ω → S`** (the orbits of `⟨B_ζ, R_π⟩`). -/
theorem toSphere_eq_iff (hζ : 0 < ζ) {σ τ : HSTorus ζ} :
    toSphere σ = toSphere τ ↔ cls σ = cls τ := by
  have hσ := σ.val_mem
  have hτ := τ.val_mem
  rw [toSphere_eq_iff_vec, cls_eq_iff]
  constructor
  · rintro ⟨hX, hY, hZ⟩
    have hYN : sqN τ.val * sqA τ.val = sqN σ.val * sqA σ.val := hY
    have hs := sqN_spec hσ
    have ht := sqN_spec hτ
    -- the two ways to conclude
    have fin1 : ∀ n : ℤ, ang τ = 2 * n * Real.pi + ang σ →
        sqN τ.val * sqB τ.val = sqN σ.val * sqB σ.val →
        ∃ n : ℤ, τ.val = HS.boost (1 : Fin 2) (n * ζ) • σ.val := by
      intro n hn hb
      obtain ⟨a1, b1⟩ := square_ray (l := (sqN τ.val)⁻¹ * sqN σ.val)
        (mul_pos (inv_pos.2 (sqN_pos hτ)) (sqN_pos hσ)) (sq_mem hσ).1 (sq_mem hσ).2.1
        (sq_mem hσ).2.2 (sq_mem hτ).1 (sq_mem hτ).2.1 (sq_mem hτ).2.2
        (by rw [mul_assoc, ← hYN, inv_mul_cancel_left₀ (sqN_pos hτ).ne'])
        (by rw [mul_assoc, ← hb, inv_mul_cancel_left₀ (sqN_pos hτ).ne'])
      exact ⟨n, eq_of_coords hσ hτ ((ang_eq_iff hζ).1 hn) a1 b1⟩
    have fin2 : ∀ n : ℤ, ang τ = 2 * n * Real.pi - ang σ →
        sqN τ.val * sqB τ.val = -(sqN σ.val * sqB σ.val) →
        ∃ n : ℤ, τ.val = HS.boost (1 : Fin 2) (n * ζ) • rotPi • σ.val := by
      intro n hn hb
      obtain ⟨a1, b1⟩ := square_ray (l := (sqN τ.val)⁻¹ * sqN σ.val) (b := -sqB σ.val)
        (mul_pos (inv_pos.2 (sqN_pos hτ)) (sqN_pos hσ)) (sq_mem hσ).1
        (by rw [neg_sq]; exact (sq_mem hσ).2.1)
        (by rw [neg_sq]; exact (sq_mem hσ).2.2) (sq_mem hτ).1 (sq_mem hτ).2.1 (sq_mem hτ).2.2
        (by rw [mul_assoc, ← hYN, inv_mul_cancel_left₀ (sqN_pos hτ).ne'])
        (by rw [mul_assoc, mul_neg, ← hb, inv_mul_cancel_left₀ (sqN_pos hτ).ne'])
      obtain ⟨r1, r2⟩ := sq_rotPi hσ
      refine ⟨n, eq_of_coords (rotPi_smul_mem_hsTorusOmega_iff.2 hσ) hτ ((ang_eq_iff hζ).1 ?_)
        (a1.trans r1.symm) (b1.trans r2.symm)⟩
      rw [hsTorusF_rotPi_smul, mul_neg, ← sub_eq_add_neg]; exact hn
    have hb2 : (sqN τ.val * sqB τ.val) ^ 2 = (sqN σ.val * sqB σ.val) ^ 2 := by
      rw [hYN] at ht; linarith
    have hZ' : Real.sin (ang τ) * (sqN τ.val * sqB τ.val) =
      Real.sin (ang σ) * (sqN σ.val * sqB σ.val) := hZ
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 (show Real.cos (ang σ) = Real.cos (ang τ) from
      hX.symm)
    · have hsin : Real.sin (ang τ) = Real.sin (ang σ) := by
        rw [hk, show 2 * (k : ℝ) * Real.pi + ang σ = ang σ + k * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hb2 with hb | hb
      · exact Or.inl (fin1 k hk hb)
      · rw [hsin, hb] at hZ'
        have h0 : Real.sin (ang σ) * (sqN σ.val * sqB σ.val) = 0 := by linarith
        rcases mul_eq_zero.1 h0 with h0 | h0
        · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
          exact Or.inr (fin2 (k + m) (by rw [hk, ← hm]; push_cast; ring) hb)
        · exact Or.inl (fin1 k hk (by rw [hb, h0, neg_zero]))
    · have hsin : Real.sin (ang τ) = -Real.sin (ang σ) := by
        rw [hk, show 2 * (k : ℝ) * Real.pi - ang σ = -ang σ + k * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi, Real.sin_neg]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hb2 with hb | hb
      · rw [hsin, hb] at hZ'
        have h0 : Real.sin (ang σ) * (sqN σ.val * sqB σ.val) = 0 := by linarith
        rcases mul_eq_zero.1 h0 with h0 | h0
        · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
          exact Or.inl (fin1 (k - m) (by rw [hk, ← hm]; push_cast; ring) hb)
        · exact Or.inr (fin2 k hk (by rw [hb, h0, neg_zero]))
      · exact Or.inr (fin2 k hk hb)
  · have hN : ∀ {υ υ' : HS 2}, sqA υ' = sqA υ → (sqB υ') ^ 2 = sqB υ ^ 2 → sqN υ' = sqN υ :=
      fun h1 h2 => by rw [sqN, sqN, h1, h2]
    rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · obtain ⟨a1, b1⟩ := sq_boost (n * ζ) hσ
      rw [← hn] at a1 b1
      have hF : ang τ = ang σ + n * (2 * Real.pi) := by
        have := (ang_eq_iff hζ (n := n)).2 (hn ▸ hsTorusF_boost (n * ζ) hσ)
        rw [ang, this, ang]; ring
      have hN1 := hN a1 (by rw [b1])
      refine ⟨?_, ?_, ?_⟩
      · rw [vecX, vecX, hF, Real.cos_add_int_mul_two_pi]
      · rw [vecY, vecY, hN1, a1]
      · rw [vecZ, vecZ, hN1, b1, hF, Real.sin_add_int_mul_two_pi]
    · have hσ' := rotPi_smul_mem_hsTorusOmega_iff.2 hσ
      obtain ⟨a1, b1⟩ := sq_boost (n * ζ) hσ'
      obtain ⟨r1, r2⟩ := sq_rotPi hσ
      rw [← hn, r1] at a1
      rw [← hn, r2] at b1
      have hF : ang τ = -ang σ + n * (2 * Real.pi) := by
        have := (ang_eq_iff hζ (n := n)).2 (hn ▸ hsTorusF_boost (n * ζ) hσ')
        rw [hsTorusF_rotPi_smul] at this
        rw [ang, this, ang]; ring
      have hN1 := hN a1 (by rw [b1, neg_sq])
      refine ⟨?_, ?_, ?_⟩
      · rw [vecX, vecX, hF, Real.cos_add_int_mul_two_pi, Real.cos_neg]
      · rw [vecY, vecY, hN1, a1]
      · rw [vecZ, vecZ, hN1, b1, hF, Real.sin_add_int_mul_two_pi, Real.sin_neg]; ring

/-- **The pillow surface is attained.** -/
theorem exists_vec (hζ : 0 < ζ) {x y z : ℝ} (hx : x ^ 2 ≤ 1) (hy : y ^ 2 ≤ 1)
    (h : z ^ 2 = (1 - x ^ 2) * (1 - y ^ 2)) :
    ∃ σ : HSTorus ζ, vecX σ = x ∧ vecY σ = y ∧ vecZ σ = z := by
  have hx1 := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hx)
  obtain ⟨b, hb, hbz⟩ : ∃ b : ℝ, b ^ 2 = 1 - y ^ 2 ∧ √(1 - x ^ 2) * b = z := by
    have h1 : √(1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
    have h2 : √(1 - x ^ 2) * √(1 - y ^ 2) = |z| := by
      rw [← Real.sqrt_mul (by linarith), ← h, Real.sqrt_sq_eq_abs]
    rcases le_total 0 z with hz | hz
    · exact ⟨_, h1, by rw [h2, abs_of_nonneg hz]⟩
    · exact ⟨-√(1 - y ^ 2), by rw [neg_sq, h1], by rw [mul_neg, h2, abs_of_nonpos hz, neg_neg]⟩
  set m := max |y| |b| with hm
  have hym : |y| ≤ m := le_max_left _ _
  have hbm : |b| ≤ m := le_max_right _ _
  have hm0 : 0 < m := by
    rcases (abs_nonneg y |>.trans hym).eq_or_lt with h0 | h0
    · rw [← h0] at hym hbm
      rw [abs_nonpos_iff.1 hym, abs_nonpos_iff.1 hbm] at hb
      norm_num at hb
    · exact h0
  have hle : ∀ {w : ℝ}, |w| ≤ m → (m⁻¹ * w) ^ 2 ≤ 1 := fun {w} hw => by
    rw [sq_le_one_iff_abs_le_one, abs_mul, abs_of_pos (inv_pos.2 hm0), inv_mul_le_iff₀ hm0, mul_one]
    exact hw
  have heq : ∀ {w : ℝ}, |w| = m → (m⁻¹ * w) ^ 2 = 1 := fun {w} hw => by
    rw [← sq_abs, abs_mul, abs_of_pos (inv_pos.2 hm0), hw, inv_mul_cancel₀ hm0.ne', one_pow]
  obtain ⟨σ₀, hσ₀, hF₀, hA, hB⟩ := exists_of_square (hle hym) (hle hbm)
    ((max_choice |y| |b|).imp (fun h => heq (h.symm.trans hm.symm)) fun h =>
      heq (h.symm.trans hm.symm))
  obtain ⟨hA', hB'⟩ := sq_boost (ζ / Real.pi * Real.arccos x / 2) hσ₀
  let σ : HSTorus ζ := HSTorus.mk ζ _
    (boost_one_smul_mem_hsTorusOmega (ζ / Real.pi * Real.arccos x / 2) hσ₀)
  have hang : ang σ = Real.arccos x := by
    show Real.pi / ζ * hsTorusF (HS.boost (1 : Fin 2) _ • σ₀) = _
    rw [hsTorusF_boost _ hσ₀, hF₀]
    have := Real.pi_pos.ne'
    have := hζ.ne'
    field_simp
    ring
  have hσA : sqA σ.val = m⁻¹ * y := hA'.trans hA
  have hσB : sqB σ.val = m⁻¹ * b := hB'.trans hB
  have hN : sqN σ.val = m := by
    rw [sqN, hσA, hσB, show (m⁻¹ * y) ^ 2 + (m⁻¹ * b) ^ 2 = (m⁻¹) ^ 2 * (y ^ 2 + b ^ 2) by ring, hb,
      add_sub_cancel, mul_one, Real.sqrt_sq (inv_pos.2 hm0).le, inv_inv]
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [vecX, hang, Real.cos_arccos hx1.1 hx1.2]
  · rw [vecY, hN, hσA, mul_inv_cancel_left₀ hm0.ne']
  · rw [vecZ, hN, hσB, mul_inv_cancel_left₀ hm0.ne', hang, Real.sin_arccos, hbz]

theorem surjective_toSphere (hζ : 0 < ζ) : Function.Surjective (toSphere : HSTorus ζ → Sph2) := by
  intro u
  have hu : (u : Euc3) = vec3 (u : Euc3).fst (u : Euc3).snd.re (u : Euc3).snd.im := rfl
  have hn : ‖(u : Euc3)‖ = 1 := norm_eq_of_mem_sphere u
  have h1 := norm_vec3_sq (u : Euc3).fst (u : Euc3).snd.re (u : Euc3).snd.im
  rw [← hu, hn, one_pow] at h1
  obtain ⟨l, hl, hx, hy, hz⟩ := ray_exists h1.symm
  obtain ⟨σ, e1, e2, e3⟩ := exists_vec hζ hx hy hz
  refine ⟨σ, Subtype.ext ?_⟩
  simp only [toSphere, e1, e2, e3]
  rw [← smul_vec3, ← hu, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hl,
    inv_smul_smul₀ hl.ne']

theorem surjective_cls : Function.Surjective (cls : HSTorus ζ → Pillow ζ) := by
  intro x
  induction x using Quotient.inductionOn with
  | h t =>
  induction t using Quotient.inductionOn with
  | h σ => exact ⟨σ, rfl⟩

theorem exists_homeomorph (hζ : 0 < ζ) :
    ∃ Φ : Pillow ζ ≃ₜ Sph2, ∀ σ, Φ (cls σ) = toSphere σ := by
  haveI := compactSpace_pillow hζ
  have hq : Topology.IsQuotientMap (cls : HSTorus ζ → Pillow ζ) :=
    isOpenMap_cls.isQuotientMap continuous_cls surjective_cls
  let f : Pillow ζ → Sph2 := fun x => toSphere (Function.surjInv surjective_cls x)
  have hf : ∀ σ, f (cls σ) = toSphere σ := fun σ =>
    (toSphere_eq_iff hζ).2 (Function.surjInv_eq surjective_cls _)
  have hc : Continuous f := hq.continuous_iff.2 (by
    rw [show f ∘ cls = toSphere from funext hf]; exact continuous_toSphere)
  have hb : Function.Bijective f := by
    refine ⟨fun x y h => ?_, fun u => ?_⟩
    · obtain ⟨σ, rfl⟩ := surjective_cls x
      obtain ⟨τ, rfl⟩ := surjective_cls y
      rw [hf, hf] at h
      exact (toSphere_eq_iff hζ).1 h
    · obtain ⟨σ, rfl⟩ := surjective_toSphere hζ u
      exact ⟨cls σ, hf σ⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hc, hf⟩

/-- **`S ≃ₜ 𝕊²`**, for every `ζ > 0`: the homeomorphism induced by `…toSphere`. -/
def pillowHomeo (hζ : 0 < ζ) : Pillow ζ ≃ₜ Sph2 := (exists_homeomorph hζ).choose

theorem pillowHomeo_cls (hζ : 0 < ζ) (σ : HSTorus ζ) : pillowHomeo hζ (cls σ) = toSphere σ :=
  (exists_homeomorph hζ).choose_spec σ

end Sphere

/-! ## 3. Assembly: the « in other words » is false for HS-spheres -/

section Assembly

variable {ζ : ℝ}

/-- The coordinates `(a, b) = (±1, 0)` of `±pole`. -/
theorem sq_polePt (b : Bool) : sqA (polePt b) = (bif b then 1 else -1) ∧ sqB (polePt b) = 0 := by
  have hq := (minkQ_lt_zero_of_mem_hypPiece (polePt_mem b)).le
  have hr : ratio (polePt b) = 0 := by
    have : ((polePt b : HS 2) : 𝕄).2 0 = 0 := by
      cases b
      · show ((-HS.pole 2 : HS 2) : 𝕄).2 0 = 0
        rw [coe_neg_hs]; simp [HS.pole]
      · show ((HS.pole 2 : HS 2) : 𝕄).2 0 = 0
        simp [HS.pole]
    rw [ratio, this, zero_div]
  cases b
  · obtain ⟨h1, h2⟩ := sq_minus_hyp hq (by
      show ((-HS.pole 2 : HS 2) : 𝕄).1 ≤ 0
      rw [coe_neg_hs]; simp [HS.pole])
    rw [h1, h2, hr, neg_zero]; exact ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := sq_plus_hyp hq (by
      show 0 ≤ ((HS.pole 2 : HS 2) : 𝕄).1
      simp [HS.pole])
    rw [h1, h2, hr]; exact ⟨rfl, rfl⟩

/-- **The four cone points go to the corners** `(cos kπ, ±1, 0)/√2` of the pillow. -/
theorem coe_pillowHomeo_conePt (hζ : 0 < ζ) (b : Bool) (k : ℤ) :
    ((pillowHomeo hζ (conePt ζ b k) : Sph2) : Euc3) =
      (√2)⁻¹ • vec3 (Real.cos (k * Real.pi)) (bif b then 1 else -1) 0 := by
  obtain ⟨h1, h2⟩ := sq_boost (k * (ζ / 2)) (polePt_mem_omega b)
  rw [← conePtUp_val, (sq_polePt b).1] at h1
  rw [← conePtUp_val, (sq_polePt b).2] at h2
  have hN : sqN (conePtUp ζ b k).val = 1 := by rw [sqN, h1, h2]; cases b <;> simp
  have hang : ang (conePtUp ζ b k) = k * Real.pi := by
    rw [ang, conePtUp_logF]; field_simp
  have hX : vecX (conePtUp ζ b k) = Real.cos (k * Real.pi) := by rw [vecX, hang]
  have hY : vecY (conePtUp ζ b k) = bif b then 1 else -1 := by rw [vecY, hN, h1, one_mul]
  have hZ : vecZ (conePtUp ζ b k) = 0 := by rw [vecZ, h2, mul_zero, mul_zero]
  have hn : ‖vec3 (Real.cos (k * Real.pi)) (bif b then 1 else -1) 0‖ = √2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_vec3_sq]
    have hs := Real.sin_sq_add_cos_sq (k * Real.pi)
    rw [Real.sin_int_mul_pi] at hs
    congr 1
    cases b <;> norm_num <;> linarith
  rw [conePt, pillowHomeo_cls]
  simp only [toSphere, hX, hY, hZ, hn]

/-- At a singular point of `S`, in any local model `𝔢(L)` of `S` and at either apex, `L` is of no
excluded type and is not regular. -/
theorem sing_spec (hζ : 0 < ζ) {x : Pillow ζ} (hx : x ∈ (pillow hζ).sing) {L : Type}
    [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)
    {φ : OpenPartialHomeomorph (Pillow ζ) (BiSusp L)} (hxφ : x ∈ φ.source)
    (hφ : (pillow hζ).IsIso Δ.suspStructure φ) :
    ¬ IsExcluded C.linkType ∧ ¬ C.linkType.IsHighDegree ∧ ¬ C.IsRegular := by
  obtain ⟨h1, h2⟩ := not_isExcluded_of_isIso hζ hx Δ hxφ hφ
  refine ⟨h1, h2, ?_⟩
  haveI := C.nonempty
  obtain ⟨b, k, rfl⟩ := exists_conePt_of_mem_sing hζ hx
  rcases (hφ.1 _ hxφ).2 hx with h0 | h0
  · exact (linkType_of_isApexLink hζ ⟨Δ, φ, hxφ, hφ, h0⟩).2.2
  · have hC := SingularHSStructure.isApexLink_antipode_of_south Δ hxφ hφ (BiSusp.eq_south_of_ht h0)
    obtain ⟨-, h3, -⟩ := linkType_of_isApexLink hζ hC
    intro hreg
    rw [GammaLinkCircle.coneAngle_antipode, hreg.coneAngle_eq] at h3
    linarith [Real.pi_pos]

/-- **`S` is an HS-sphere which is not causal**, for every `ζ > 0`: a compact connected singular
HS-surface homeomorphic to `𝕊²`, positive in both conventions, with exactly four singular points,
none of a type excluded at l.1123–1124 (in any local model, at either apex) and none regular, and
with a closed causal curve. -/
theorem pillow_sphere_spec (hζ : 0 < ζ) :
    Nonempty (Pillow ζ ≃ₜ Sph2) ∧ CompactSpace (Pillow ζ) ∧ ConnectedSpace (Pillow ζ) ∧
      IsSingularHSSurface (Pillow ζ) (pillow hζ) ∧ (pillow hζ).sing.ncard = 4 ∧
      (pillow hζ).IsPositive ∧ (pillow hζ).IsPositiveGlue ∧
      (∀ x ∈ (pillow hζ).sing, ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L)
        (Δ : C.DevData) (φ : OpenPartialHomeomorph (Pillow ζ) (BiSusp L)), x ∈ φ.source →
        (pillow hζ).IsIso Δ.suspStructure φ →
          ¬ IsExcluded C.linkType ∧ ¬ C.linkType.IsHighDegree ∧ ¬ C.IsRegular) ∧
      (pillow hζ).IsClosedCausalCurve (loop ζ) ∧ ¬ (pillow hζ).IsCausal :=
  ⟨⟨pillowHomeo hζ⟩, compactSpace_pillow hζ, connectedSpace_pillow ζ,
    isSingularHSSurface_pillow hζ, ncard_pillow_sing hζ, isPositive_pillow hζ,
    isPositiveGlue_pillow hζ, fun _ hx _ _ _ Δ _ hxφ hφ => sing_spec hζ hx Δ hxφ hφ,
    isClosedCausalCurve_loop hζ, not_isCausal_pillow hζ⟩

/-- **`S` is the link of a point of a singular AdS spacetime** (l.957–964): for some lift `B` of the
structure of `S`, the suspension `e(S)` with its structure at `κ = −1` is one. -/
theorem exists_isSingularAdSSpacetime_pillow (hζ : 0 < ζ) :
    ∃ B : LiftedSingularHSStructure (Pillow ζ), B.toSingular = pillow hζ ∧
      IsSingularAdSSpacetime (Susp (Pillow ζ)) (B.kSuspStructure (-1)) :=
  (isSingularHSSurface_pillow hζ).exists_isSingularAdSSpacetime (pillowHomeo hζ)

/-- **The « in other words » of l.1120–1125 is false for HS-spheres**, positive ones included, all
of whose points of `𝒮` are genuine singularities: excluding space-like and light-like
singularities of degree `≥ 4` (trivial holonomies `δᵏ`, `k ≥ 4`, too) and Misner singularities does
not make a singular HS-surface homeomorphic to the 2-sphere causal. -/
theorem not_forall_sphere_isCausal_of_not_isExcluded :
    ¬ ∀ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M),
      Nonempty (M ≃ₜ Sph2) → CompactSpace M → ConnectedSpace M → IsSingularHSSurface M A →
      A.sing.Nonempty → A.IsPositive → A.IsPositiveGlue →
      (∀ x ∈ A.sing, ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L)
        (Δ : C.DevData) (φ : OpenPartialHomeomorph M (BiSusp L)), x ∈ φ.source →
        A.IsIso Δ.suspStructure φ → ¬ IsExcluded C.linkType ∧ ¬ C.linkType.IsHighDegree ∧
          ¬ C.IsRegular) → A.IsCausal := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, h9⟩ := pillow_sphere_spec one_pos
  exact h9 (h _ _ _ h1 h2 h3 h4 (Set.nonempty_of_ncard_ne_zero (by rw [h5]; norm_num)) h6 h7 h8)

/-- **The instance `ζ = 1`**: `S ≃ₜ 𝕊²` takes the four singular points, the classes of `(1, 0, 0)`,
`(1, 0, tanh ½)`, `(−1, 0, 0)`, `(−1, 0, −tanh ½)` (`GX.TorusPillow.pillow_one_instance`), to
`(±1, ±1, 0)/√2`; and `S` is a singular HS-surface with a closed causal curve. -/
theorem pillow_sphere_one_instance :
    ((pillowHomeo one_pos (conePt 1 true 0) : Sph2) : Euc3) = (√2)⁻¹ • vec3 1 1 0 ∧
      ((pillowHomeo one_pos (conePt 1 true 1) : Sph2) : Euc3) = (√2)⁻¹ • vec3 (-1) 1 0 ∧
      ((pillowHomeo one_pos (conePt 1 false 0) : Sph2) : Euc3) = (√2)⁻¹ • vec3 1 (-1) 0 ∧
      ((pillowHomeo one_pos (conePt 1 false 1) : Sph2) : Euc3) = (√2)⁻¹ • vec3 (-1) (-1) 0 ∧
      IsSingularHSSurface (Pillow 1) (pillow one_pos) ∧
      (pillow one_pos).IsClosedCausalCurve (loop 1) ∧ ¬ (pillow one_pos).IsCausal := by
  refine ⟨?_, ?_, ?_, ?_, isSingularHSSurface_pillow _, isClosedCausalCurve_loop _,
    not_isCausal_pillow _⟩ <;> rw [coe_pillowHomeo_conePt] <;> simp

end Assembly

end GX.TorusPillow
