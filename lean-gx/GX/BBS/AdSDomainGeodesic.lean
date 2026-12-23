import GX.BBS.AdSCoverFutures

/-!
# The domain `E(c̃) = I⁺(c̃) ∩ I⁻(c̃₊)` between the lifted space-like geodesic of record `c̃ = adsInstLift` and its conjugate `c̃₊`: `E(c̃) = {0 < θ < π, |y₂| < r sin θ}`, the union of the two light-like wedges around `c̃` and `c̃₊` and the lifted plane `θ = π/2` (l.487–491, exact as printed)

Target `T-bbs-ads-btz-domain` (`roadmap/roadmap.toml`, kind `research`; DEC-213, DEC-214,
**DEC-275 (b)**; route `papers/bbs/NOTES-3+1.md` N18 § 2). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.480–491 (background prose in
`sub:backgroundads`, no ledger label; the domain is used at l.1379–1381,
`bbsrem:open_domain_intersection_future`). No label is marked. 0 `sorry`, standard axioms only;
imports the strict `GX.BBS.AdSCoverFutures` (with `AdSConjugate`, `AdSGeodesics`,
`AdSCoverCausality`).

> Let $c$ be such a space-like geodesic, consider an affine chart ${\mathcal A}_0$
> centered at a point in $c$ (therefore, $c$ is the segment joining two points in the
> hyperboloid). [...] The intersection between the future of $c$ and the past of $c_+$ is the
> union of: a wedge between two light-like half-planes both containing $c$ in their boundary,
> a wedge between two light-like half-planes both containing $c_+$ in their boundary, the
> space-like 2-plane between ${\mathcal A}_0$ and ${\mathcal A}_1$. (l.482–491)

## Main declarations

* **The geodesic of record** (DEC-275 (b)). `c̃ = adsInstLift = {(0, b e₁)}`
  (**`GX.adsInstLift_eq_range`**, `GX.adsGeodPt b = (0, b e₁)`), `c̃₊ = adsConjGeod c̃ = {(π, b e₁)}`
  (**`GX.adsConjGeod_adsInstLift_eq_range`**).
* **The distance to `c̃`.** `cos d(Y_{(0, b e₁)}, Y_w) = (1 + b y₁)/(√(1 + b²) r)`
  (`GX.cos_adsSphDist_adsGeodPt`); by Cauchy–Schwarz it is largest at the foot `b = y₁`
  (`GX.adsSphDist_adsGeodPt_foot_le`), where it is `√(1 + y₁²)/r`
  (`GX.cos_adsSphDist_adsGeodPt_foot`); **`GX.adsSphDist_foot_lt_iff`**: `δ(w) < φ` iff `0 < φ`
  and (`π/2 ≤ φ` or `|y₂| < r sin φ`).
* **The future and the past.** **`GX.mem_iplus_adsInstLift_iff`**:
  `I⁺(c̃) = {0 < θ ∧ (π/2 ≤ θ ∨ |y₂| < r sin θ)}` (through `GX.mem_iplus_adsInstLift_iff_dist`,
  `δ(w) < θ`); **`GX.mem_iminus_adsConjGeod_iff`**: `I⁻(c̃₊) = {θ < π ∧ (θ ≤ π/2 ∨ |y₂| < r sin θ)}`
  (`GX.mem_iminus_adsConjGeod_iff_dist`, `δ(w) < π − θ`). Both at `U = ⊤`.
* **The domain.** `GX.adsGeodDomain = I⁺(c̃) ∩ I⁻(c̃₊)`; **`GX.mem_adsGeodDomain_iff`**:
  `E(c̃) = {0 < θ < π, |y₂| < r sin θ}`, i.e. `|y₂| < t` for `π w = (x₀, t, y)`
  (`GX.mem_adsGeodDomain_iff_time`).
* **The pieces.** `GX.adsGeodDomain_inter_adsChart_zero`, `GX.adsGeodDomain_inter_adsChart_one`:
  `E ∩ 𝒜_i = {w ∈ 𝒜_i | |y₂| < t}`, `i = 0, 1`; `GX.adsGeodDomain_inter_plane`: the whole lifted
  plane `θ = π/2` lies in `E`; **`GX.adsGeodDomain_eq`**: `E` is the union of the three.
* **In the quadric.** The normals `GX.adsWedgeNormal s = (0, (1, s e₂))` are light-like for
  `s = ±1` (`GX.kForm_adsWedgeNormal`), and `X ∩ H_s`, `H_s = n_s^⊥ = {t = s y₂}`
  (`GX.adsWedgeH`), are light-like totally geodesic planes (**`GX.adsWedgeH_lightlike`**:
  `IsKTotGeodPlane`, `IsKDegenerate`, AdSGeodesics' notions); `|y₂| < t` is the wedge
  `{t − y₂ > 0} ∩ {t + y₂ > 0}` between them (`GX.abs_lt_iff_adsWedge`); their common edge in
  `{x₀ > 0}` is exactly `π(c̃)` and in `{x₀ < 0}` exactly `π(c̃₊)` (**`GX.adsWedge_edge`**, through
  `GX.mem_kModel_adsWedgeH_iff`); `π(E ∩ 𝒜₀)`, `π(E ∩ 𝒜₁)` are the wedges of the two halves
  (`GX.image_adsGeodDomain_inter_adsChart_zero`, `_one`), and `π {θ = π/2}` is the half `t > 0`
  of the space-like totally geodesic plane `X ∩ {x₀ = 0}` (`adsInst_spacelikeTG`), in no `𝒜_n`
  (`GX.image_adsGeodDomain_plane`).
* **The printed statement** (**`GX.adsGeodDomain_printed`**): all of the above in one theorem;
  l.488–491 is **exact as printed** at the geodesic of record (no finding).
* **Instance** (`GX.adsGeodDomain_instance`): `p̃₀ ∈ c̃` and `p̃₀ ∉ E`; `(π/4, 0) ∈ E ∩ 𝒜₀`,
  `(3π/4, 0) ∈ E ∩ 𝒜₁`, `(π/2, 0) ∈ E` in no `𝒜_n`; `(π/4, e₂)` lies on `H₁` (`r sin θ = 1 = y₂`)
  and not in `E`.

## Hypothesis checklist

| BBS | here |
|---|---|
| `ũAdS₃`, its causality | ✓ `AdSCover 2`, `adsCoverCausality` (DEC-213) |
| « a space-like geodesic `c` », « an affine chart `𝒜₀` centered at a point in `c` » (l.481–483) | ⚠ normalised (DEC-275 (b)): `c̃ = adsInstLift`, through `p̃₀`, in the charts `𝒜_n` of `p̃₀`; the general `c` is this one up to an isometry of `G₋₁` carrying `(p, c)` to `(p₀, c)`, given by `GX.adsGeneralGeodesic_printed` (`GX.BBS.AdSGeneralGeodesic`) and not used here (SCOPE (a)) |
| `c₊`, first conjugate points in the future of points of `c` (l.485) | ✓ `adsConjGeod c̃` (DEC-273 (a); `adsConjGeod_eq_firstConj`, AdSConjugate) |
| « the future of `c` », « the past of `c₊` » (l.487) | ⚠ reading: `I⁺_⊤(c̃)`, `I⁻_⊤(c̃₊)` (chronological; « open domain », l.1379), as `adsDomainE` (AdSCoverFutures) |
| « a wedge between two light-like half-planes both containing `c` in their boundary » (l.489) | ✓ `π(E ∩ 𝒜₀) = X ∩ {x₀ > 0} ∩ {t − y₂ > 0} ∩ {t + y₂ > 0}`, the half-spaces bounded by the light-like totally geodesic planes `X ∩ H_{±1}`, whose edge in `{x₀ > 0}` is `π(c̃)`; a wedge read as this intersection of two half-spaces (SCOPE (b)) |
| the same around `c₊` (l.490) | ✓ the same in `{x₀ < 0}` with edge `π(c̃₊)` |
| « the space-like 2-plane between `𝒜₀` and `𝒜₁` » (l.491) | ✓ the whole lifted plane `θ = π/2` is in `E`; it projects onto the half `t > 0` of the space-like totally geodesic plane `X ∩ {x₀ = 0}` and lies in no `𝒜_n` |
| « is the union of » (l.487) | ✓ `adsGeodDomain_eq`: nothing else |

## SCOPE (disclosed)

* **(a) The normalisation.** Everything is at `c̃ = adsInstLift` (DEC-275 (b)), as AdSConjugate
  SCOPE (d) and AdSCoverFutures SCOPE (c). For an arbitrary space-like geodesic `c`, some isometry of `ũAdS₃`
  carries `c̃`, `c̃₊`, `E(c̃)` to `c`, `c₊`, `I⁺(c) ∩ I⁻(c₊)` (`GX.adsGeneralGeodesic_printed`,
  `GX.BBS.AdSGeneralGeodesic`); the decomposition of l.487–491 is not restated there.
* **(b) Wedges and half-planes.** A wedge is read as the intersection of the two open
  half-spaces `{t ∓ y₂ > 0}` with the half `±x₀ > 0` of the quadric; its light-like
  half-planes are the pieces `t = ±y₂ ≥ 0` of `X ∩ H_{±1}`; the topological frontier of the
  wedge is not computed.
* **(c) Not here.** `Q₁ ∩ Q₂`, the domains `P_i`, and the gluing of `W` along `γ₀` (item (iii))
  stay in T-bbs-ads-btz-lines; the fundamental domain of `bbsrem:open_domain_intersection_future`
  is not touched.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Real

namespace GX

open AdSCover

/-! ## 1. The geodesic of record and its conjugate -/

/-- The point `(0, b e₁)` of `ũAdS₃`, over `(√(1 + b²), 0, b e₁)`. -/
def adsGeodPt (b : ℝ) : AdSCover 2 := mk 0 (b • eSp 0)

/-- `‖b e₁‖ = |b|`. -/
theorem norm_smul_eSp (b : ℝ) (i : Fin 2) : ‖b • eSp i‖ = |b| := by
  rw [norm_smul, eSp, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

/-- **`c̃ = adsInstLift = {(0, b e₁) | b ∈ ℝ}`.** -/
theorem adsInstLift_eq_range : adsInstLift = range adsGeodPt := by
  have hS := adsInst_spacelike.2.2.1
  ext z
  constructor
  · rintro ⟨hz0, hzP⟩
    rw [hS] at hzP
    obtain ⟨a, b, hq, -⟩ := hzP
    have ht : adsRad z.space * Real.sin z.angle = 0 := congrArg (fun q : KAmb 2 => q.2.1) hq
    have hy : z.space = b • eSp 0 := congrArg (fun q : KAmb 2 => q.2.2) hq
    have hsin : Real.sin z.angle = 0 :=
      (mul_eq_zero.1 ht).resolve_left (adsRad_pos _).ne'
    have hθ : z.angle = 0 := by
      have h1 := hz0.1
      have h2 := hz0.2
      simp only [Int.cast_zero, zero_sub, zero_add] at h1 h2
      rcases lt_trichotomy z.angle 0 with h | h | h
      · have := Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith [pi_pos])
        linarith
      · exact h
      · have := Real.sin_pos_of_pos_of_lt_pi h (by linarith [pi_pos])
        linarith
    exact ⟨b, ext_iff'.2 ⟨hθ.symm, hy.symm⟩⟩
  · rintro ⟨b, rfl⟩
    refine ⟨⟨by simp [adsGeodPt, pi_pos], by simp [adsGeodPt, pi_pos]⟩, ?_⟩
    rw [hS]
    refine ⟨adsRad (b • eSp 0), b, ?_, ?_⟩
    · simp [adsGeodPt, adsCoverMap]
    · rw [adsRad_sq, norm_smul_eSp, sq_abs]; ring

/-- **`c̃₊ = adsConjGeod c̃ = {(π, b e₁) | b ∈ ℝ}`.** -/
theorem adsConjGeod_adsInstLift_eq_range :
    adsConjGeod adsInstLift = range fun b : ℝ => mk π (b • eSp 0) := by
  rw [adsInstLift_eq_range, adsConjGeod, ← range_comp]
  ext w
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨-b, ext_iff'.2 ⟨by simp [adsNegLift, adsGeodPt], by simp [adsNegLift, adsGeodPt, neg_smul]⟩⟩
  · rintro ⟨b, rfl⟩
    exact ⟨-b, ext_iff'.2 ⟨by simp [adsNegLift, adsGeodPt], by simp [adsNegLift, adsGeodPt, neg_smul]⟩⟩

/-! ## 2. The distance from `Y_w` to the half great circle of `c̃` -/

/-- `cos d(Y_{(0, b e₁)}, Y_w) = (1 + b y₁)/(√(1 + b²) r)`. -/
theorem cos_adsSphDist_adsGeodPt (b : ℝ) (w : AdSCover 2) :
    Real.cos (adsSphDist (adsGeodPt b) w) =
      (1 + b * w.space 0) / (√(1 + b ^ 2) * adsRad w.space) := by
  rw [cos_adsSphDist]
  have h1 : (adsGeodPt b).space = b • eSp 0 := rfl
  have h2 : adsRad (b • eSp 0) = √(1 + b ^ 2) := by
    rw [adsRad, norm_smul_eSp, sq_abs]
  rw [h1, h2, real_inner_smul_left, eSp, EuclideanSpace.inner_single_left]
  simp

/-- **The foot of `w` on `c̃`**: `cos d(Y_{(0, y₁ e₁)}, Y_w) = √(1 + y₁²)/r`. -/
theorem cos_adsSphDist_adsGeodPt_foot (w : AdSCover 2) :
    Real.cos (adsSphDist (adsGeodPt (w.space 0)) w) = √(1 + w.space 0 ^ 2) / adsRad w.space := by
  rw [cos_adsSphDist_adsGeodPt]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + w.space 0 ^ 2 by positivity)
  have hs := Real.sqrt_pos.2 (show (0 : ℝ) < 1 + w.space 0 ^ 2 by positivity)
  have hr := adsRad_pos w.space
  field_simp
  linear_combination -h

/-- **The distance to `c̃` is attained at the foot `b = y₁`** (Cauchy–Schwarz). -/
theorem adsSphDist_adsGeodPt_foot_le (b : ℝ) (w : AdSCover 2) :
    adsSphDist (adsGeodPt (w.space 0)) w ≤ adsSphDist (adsGeodPt b) w := by
  rw [← cos_le_cos_iff_of_mem (adsSphDist_nonneg _ _) (adsSphDist_le_pi _ _)
    (adsSphDist_nonneg _ _) (adsSphDist_le_pi _ _), cos_adsSphDist_adsGeodPt,
    cos_adsSphDist_adsGeodPt_foot]
  have hr := adsRad_pos w.space
  have hb := Real.sqrt_pos.2 (show (0 : ℝ) < 1 + b ^ 2 by positivity)
  rw [div_le_div_iff₀ (mul_pos hb hr) hr]
  have hcs : 1 + b * w.space 0 ≤ √(1 + b ^ 2) * √(1 + w.space 0 ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [sq_nonneg (b - w.space 0)]
  have := mul_le_mul_of_nonneg_right hcs hr.le
  nlinarith

/-- **The angle criterion**: `δ(w) < φ` iff `0 < φ` and (`π/2 ≤ φ` or `|y₂| < r sin φ`), where
`δ(w) = d(Y_w, c̃)` is the distance to the foot. -/
theorem adsSphDist_foot_lt_iff (w : AdSCover 2) (φ : ℝ) :
    adsSphDist (adsGeodPt (w.space 0)) w < φ ↔
      0 < φ ∧ (π / 2 ≤ φ ∨ |w.space 1| < adsRad w.space * Real.sin φ) := by
  set δ := adsSphDist (adsGeodPt (w.space 0)) w with hδ
  have hδ0 : 0 ≤ δ := adsSphDist_nonneg _ _
  have hδπ : δ ≤ π := adsSphDist_le_pi _ _
  have hr := adsRad_pos w.space
  have hs1 := Real.sqrt_pos.2 (show (0 : ℝ) < 1 + w.space 0 ^ 2 by positivity)
  have hs1sq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + w.space 0 ^ 2 by positivity)
  have hrsq : adsRad w.space ^ 2 = 1 + w.space 0 ^ 2 + w.space 1 ^ 2 := by
    rw [adsRad_sq, Causal.Flat.norm_sq_fin_two]; ring
  have hc : Real.cos δ = √(1 + w.space 0 ^ 2) / adsRad w.space := cos_adsSphDist_adsGeodPt_foot w
  have hδ2 : δ < π / 2 := by
    by_contra h
    rw [not_lt] at h
    have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
    rw [hc] at this
    have : 0 < √(1 + w.space 0 ^ 2) / adsRad w.space := div_pos hs1 hr
    linarith
  by_cases hφ0 : φ ≤ 0
  · constructor
    · intro h; linarith
    · rintro ⟨h, -⟩; linarith
  by_cases hφ2 : π / 2 ≤ φ
  · exact ⟨fun _ => ⟨by linarith, Or.inl hφ2⟩, fun _ => by linarith⟩
  rw [not_le] at hφ0; rw [not_le] at hφ2
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  rw [← cos_lt_cos_iff_of_mem hφ0.le (by linarith) hδ0 hδπ, hc, lt_div_iff₀ hr]
  have key : Real.cos φ * adsRad w.space < √(1 + w.space 0 ^ 2) ↔
      |w.space 1| < adsRad w.space * Real.sin φ := by
    rw [← pow_lt_pow_iff_left₀ (mul_pos hcos hr).le hs1.le two_ne_zero, hs1sq,
      ← abs_of_pos (mul_pos hr hsin), ← sq_lt_sq]
    have := Real.sin_sq_add_cos_sq φ
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [key]
  exact ⟨fun h => ⟨hφ0, Or.inr h⟩, fun ⟨_, h⟩ => h.resolve_left (not_le.2 hφ2)⟩

/-! ## 3. The future of `c̃`, the past of `c̃₊` -/

/-- **`I⁺(c̃)`**: `w ∈ I⁺(c̃)` iff `d(Y_w, c̃) < θ`. -/
theorem mem_iplus_adsInstLift_iff_dist (w : AdSCover 2) :
    w ∈ adsCoverCausality.Iplus ⊤ adsInstLift ↔ adsSphDist (adsGeodPt (w.space 0)) w < w.angle := by
  constructor
  · rintro ⟨x, hx, hlt⟩
    rw [adsInstLift_eq_range] at hx
    obtain ⟨b, rfl⟩ := hx
    have h := (adsCoverCausality_lt_iff_adsSphDist (U := ⊤) fun _ _ _ => trivial).1 hlt
    have h0 : (adsGeodPt b).angle = 0 := rfl
    rw [h0, sub_zero] at h
    exact (adsSphDist_adsGeodPt_foot_le b w).trans_lt h
  · intro h
    refine ⟨adsGeodPt (w.space 0), by rw [adsInstLift_eq_range]; exact ⟨_, rfl⟩, ?_⟩
    refine (adsCoverCausality_lt_iff_adsSphDist (U := ⊤) fun _ _ _ => trivial).2 ?_
    have h0 : (adsGeodPt (w.space 0)).angle = 0 := rfl
    rwa [h0, sub_zero]

/-- **`I⁺(c̃) = {0 < θ ∧ (π/2 ≤ θ ∨ |y₂| < r sin θ)}`.** -/
theorem mem_iplus_adsInstLift_iff (w : AdSCover 2) :
    w ∈ adsCoverCausality.Iplus ⊤ adsInstLift ↔
      0 < w.angle ∧ (π / 2 ≤ w.angle ∨ |w.space 1| < adsRad w.space * Real.sin w.angle) := by
  rw [mem_iplus_adsInstLift_iff_dist, adsSphDist_foot_lt_iff]

/-- **`I⁻(c̃₊)`**: `w ∈ I⁻(c̃₊)` iff `d(Y_w, c̃) < π − θ`. -/
theorem mem_iminus_adsConjGeod_iff_dist (w : AdSCover 2) :
    w ∈ adsCoverCausality.Iminus ⊤ (adsConjGeod adsInstLift) ↔
      adsSphDist (adsGeodPt (w.space 0)) w < π - w.angle := by
  have hd : ∀ b : ℝ, adsSphDist w (mk π (b • eSp 0)) = adsSphDist (adsGeodPt b) w := fun b => by
    rw [adsSphDist_comm]; rfl
  constructor
  · rintro ⟨x, hx, hlt⟩
    rw [adsConjGeod_adsInstLift_eq_range] at hx
    obtain ⟨b, rfl⟩ := hx
    have h := (adsCoverCausality_lt_iff_adsSphDist (U := ⊤) fun _ _ _ => trivial).1 hlt
    rw [hd, angle_mk] at h
    exact (adsSphDist_adsGeodPt_foot_le b w).trans_lt h
  · intro h
    refine ⟨mk π (w.space 0 • eSp 0), by
      rw [adsConjGeod_adsInstLift_eq_range]; exact ⟨_, rfl⟩, ?_⟩
    refine (adsCoverCausality_lt_iff_adsSphDist (U := ⊤) fun _ _ _ => trivial).2 ?_
    rwa [hd, angle_mk]

/-- **`I⁻(c̃₊) = {θ < π ∧ (θ ≤ π/2 ∨ |y₂| < r sin θ)}`.** -/
theorem mem_iminus_adsConjGeod_iff (w : AdSCover 2) :
    w ∈ adsCoverCausality.Iminus ⊤ (adsConjGeod adsInstLift) ↔
      w.angle < π ∧ (w.angle ≤ π / 2 ∨ |w.space 1| < adsRad w.space * Real.sin w.angle) := by
  rw [mem_iminus_adsConjGeod_iff_dist, adsSphDist_foot_lt_iff, Real.sin_pi_sub]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨by linarith, Or.inl (by linarith)⟩
    · exact ⟨by linarith, Or.inr h2⟩
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨by linarith, Or.inl (by linarith)⟩
    · exact ⟨by linarith, Or.inr h2⟩

/-! ## 4. The domain `E(c̃)` -/

/-- **`E(c̃) = I⁺(c̃) ∩ I⁻(c̃₊)`** (l.487–488, l.1379), `c̃ = adsInstLift`, `c̃₊ = adsConjGeod c̃`. -/
def adsGeodDomain : Set (AdSCover 2) :=
  adsCoverCausality.Iplus ⊤ adsInstLift ∩ adsCoverCausality.Iminus ⊤ (adsConjGeod adsInstLift)

/-- `|y₂| < r`. -/
theorem abs_space_one_lt_adsRad (y : EuclideanSpace ℝ (Fin 2)) : |y 1| < adsRad y := by
  have h := norm_lt_adsRad y
  have h2 : y 1 ^ 2 ≤ ‖y‖ ^ 2 := by rw [Causal.Flat.norm_sq_fin_two]; nlinarith [sq_nonneg (y 0)]
  have h3 : |y 1| ≤ ‖y‖ := by
    rw [← abs_norm]; exact sq_le_sq.1 h2
  exact h3.trans_lt h

/-- **`E(c̃) = {0 < θ < π, |y₂| < r sin θ}`.** -/
theorem mem_adsGeodDomain_iff (w : AdSCover 2) :
    w ∈ adsGeodDomain ↔
      0 < w.angle ∧ w.angle < π ∧ |w.space 1| < adsRad w.space * Real.sin w.angle := by
  rw [adsGeodDomain, mem_inter_iff, mem_iplus_adsInstLift_iff, mem_iminus_adsConjGeod_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
    refine ⟨h0, h2, ?_⟩
    rcases h1 with h1 | h1
    · rcases h3 with h3 | h3
      · have he : w.angle = π / 2 := le_antisymm h3 h1
        rw [he, Real.sin_pi_div_two, mul_one]
        exact abs_space_one_lt_adsRad _
      · exact h3
    · exact h1
  · rintro ⟨h0, h2, h⟩
    exact ⟨⟨h0, Or.inr h⟩, ⟨h2, Or.inr h⟩⟩

/-- **In the ambient coordinates** `π w = (x₀, t, y)`: `E(c̃) = {0 < θ < π, |y₂| < t}`. -/
theorem mem_adsGeodDomain_iff_time (w : AdSCover 2) :
    w ∈ adsGeodDomain ↔
      0 < w.angle ∧ w.angle < π ∧ |(adsCover w : KAmb 2).2.2 1| < (adsCover w : KAmb 2).2.1 := by
  exact mem_adsGeodDomain_iff w

/-! ## 5. The three pieces -/

/-- `|y₂| < r sin θ` forces `sin θ > 0`. -/
theorem sin_angle_pos_of_abs_space_lt (w : AdSCover 2)
    (h : |w.space 1| < adsRad w.space * Real.sin w.angle) : 0 < Real.sin w.angle := by
  have := (abs_nonneg (w.space 1)).trans_lt h
  exact pos_of_mul_pos_right this (adsRad_pos _).le

/-- **`E(c̃) ∩ 𝒜₀ = {w ∈ 𝒜₀ | |y₂| < t}`.** -/
theorem adsGeodDomain_inter_adsChart_zero :
    adsGeodDomain ∩ adsChart 0 =
      {w | w ∈ adsChart 0 ∧ |(adsCover w : KAmb 2).2.2 1| < (adsCover w : KAmb 2).2.1} := by
  ext w
  simp only [mem_inter_iff, mem_setOf_eq, mem_adsGeodDomain_iff, coe_adsCover, adsCoverMap]
  have hpi := pi_pos
  constructor
  · rintro ⟨⟨-, -, h⟩, hw⟩; exact ⟨hw, h⟩
  · rintro ⟨hw, h⟩
    have hs := sin_angle_pos_of_abs_space_lt w h
    have h1 := hw.1
    have h2 := hw.2
    simp only [Int.cast_zero, zero_sub, zero_add] at h1 h2
    refine ⟨⟨?_, by linarith, h⟩, hw⟩
    by_contra h0
    rw [not_lt] at h0
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 (by linarith)
    linarith

/-- **`E(c̃) ∩ 𝒜₁ = {w ∈ 𝒜₁ | |y₂| < t}`.** -/
theorem adsGeodDomain_inter_adsChart_one :
    adsGeodDomain ∩ adsChart 1 =
      {w | w ∈ adsChart 1 ∧ |(adsCover w : KAmb 2).2.2 1| < (adsCover w : KAmb 2).2.1} := by
  ext w
  simp only [mem_inter_iff, mem_setOf_eq, mem_adsGeodDomain_iff, coe_adsCover, adsCoverMap]
  have hpi := pi_pos
  constructor
  · rintro ⟨⟨-, -, h⟩, hw⟩; exact ⟨hw, h⟩
  · rintro ⟨hw, h⟩
    have hs := sin_angle_pos_of_abs_space_lt w h
    have h1 := hw.1
    have h2 := hw.2
    simp only [Int.cast_one] at h1 h2
    refine ⟨⟨by linarith, ?_, h⟩, hw⟩
    by_contra h0
    rw [not_lt] at h0
    have h3 := Real.sin_nonneg_of_nonneg_of_le_pi (x := w.angle - π) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h3
    linarith

/-- **The whole lifted plane `θ = π/2` lies in `E(c̃)`.** -/
theorem adsGeodDomain_inter_plane :
    adsGeodDomain ∩ {w | w.angle = π / 2} = {w | w.angle = π / 2} := by
  refine inter_eq_right.2 fun w hw => ?_
  have hw : w.angle = π / 2 := hw
  rw [mem_adsGeodDomain_iff, hw, Real.sin_pi_div_two, mul_one]
  exact ⟨by linarith [pi_pos], by linarith [pi_pos], abs_space_one_lt_adsRad _⟩

/-- **`E(c̃)` is the union of the three pieces** (l.488–491). -/
theorem adsGeodDomain_eq :
    adsGeodDomain =
      {w | w ∈ adsChart 0 ∧ |(adsCover w : KAmb 2).2.2 1| < (adsCover w : KAmb 2).2.1} ∪
        {w | w ∈ adsChart 1 ∧ |(adsCover w : KAmb 2).2.2 1| < (adsCover w : KAmb 2).2.1} ∪
          {w | w.angle = π / 2} := by
  rw [← adsGeodDomain_inter_adsChart_zero, ← adsGeodDomain_inter_adsChart_one,
    ← adsGeodDomain_inter_plane, ← inter_union_distrib_left, ← inter_union_distrib_left]
  refine (inter_eq_left.2 fun w hw => ?_).symm
  obtain ⟨h0, hπ, -⟩ := (mem_adsGeodDomain_iff w).1 hw
  rcases lt_trichotomy w.angle (π / 2) with h | h | h
  · left; left
    refine ⟨?_, ?_⟩ <;> simp only [Int.cast_zero, zero_sub, zero_add] <;> linarith [pi_pos]
  · right; exact h
  · left; right
    refine ⟨?_, ?_⟩ <;> simp only [Int.cast_one] <;> linarith [pi_pos]

/-! ## 6. The pieces in the quadric: two light-like wedges and the space-like plane -/

/-- **The light-like normal** `n_s = (0, (1, s e₂))`, `s = ±1`: `kPolar n_s q = t − s y₂`. -/
def adsWedgeNormal (s : ℝ) : KAmb 2 := ((0 : ℝ), ((1 : ℝ), s • eSp 1))

/-- **The hyperplane** `H_s = n_s^⊥ = {t = s y₂}`. -/
def adsWedgeH (s : ℝ) : Submodule ℝ (KAmb 2) := LinearMap.ker (kPolarBil (-1) 2 (adsWedgeNormal s))

theorem kPolar_adsWedgeNormal (s : ℝ) (q : KAmb 2) :
    kPolar (-1) (adsWedgeNormal s) q = q.2.1 - s * q.2.2 1 := by
  simp only [kPolar, adsWedgeNormal, Causal.Flat.minkB, real_inner_smul_left, eSp,
    EuclideanSpace.inner_single_left]
  simp
  ring

theorem mem_adsWedgeH {s : ℝ} {q : KAmb 2} : q ∈ adsWedgeH s ↔ q.2.1 = s * q.2.2 1 := by
  rw [adsWedgeH, LinearMap.mem_ker, kPolarBil_apply, kPolar_adsWedgeNormal, sub_eq_zero]

/-- **`n_{±1}` is light-like** (`F₋₁(n_s) = 1 − s²`). -/
theorem kForm_adsWedgeNormal (s : ℝ) : kForm (-1) (adsWedgeNormal s) = 1 - s ^ 2 := by
  simp only [kForm, adsWedgeNormal, Causal.Flat.minkQ, norm_smul_eSp, sq_abs]
  ring

/-- **`X ∩ H_{±1}` is a light-like totally geodesic plane** (`IsKDegenerate`, AdSGeodesics). -/
theorem adsWedgeH_lightlike {s : ℝ} (hs : s ^ 2 = 1) :
    IsKTotGeodPlane (-1) (kSection (-1) (adsWedgeH s)) ∧ IsKDegenerate (-1) (adsWedgeH s) := by
  have h3 : Module.finrank ℝ (adsWedgeH s) = 3 := by
    set f := kPolarBil (-1) 2 (adsWedgeNormal s)
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 (fun x => ⟨((0 : ℝ), (x, (0 : EuclideanSpace ℝ (Fin 2)))), by
        simp [f, kPolar_adsWedgeNormal]⟩),
      finrank_top, Module.finrank_self, finrank_kAmb] at h1
    have h2 : Module.finrank ℝ (LinearMap.ker f) = 3 := by omega
    exact h2
  have hb : kBase 2 ∈ kSection (-1) (adsWedgeH s) :=
    ⟨by show kForm (-1) (kBase 2) = 1; simp [kBase, kForm, Causal.Flat.minkQ],
      mem_adsWedgeH.2 (by simp [kBase])⟩
  refine ⟨⟨_, h3, ⟨_, hb⟩, rfl⟩, adsWedgeNormal s, ?_, ?_, fun w hw => ?_⟩
  · rw [mem_adsWedgeH]
    have h1 : (adsWedgeNormal s).2.2 1 = s := by simp [adsWedgeNormal, eSp]
    have h2 : (adsWedgeNormal s).2.1 = 1 := rfl
    rw [h1, h2]
    linear_combination -hs
  · intro h
    have := congrArg (fun q : KAmb 2 => q.2.1) h
    simp [adsWedgeNormal] at this
  · have := LinearMap.mem_ker.1 hw
    rwa [kPolarBil_apply] at this

/-- **The wedge** `{t − y₂ > 0, t + y₂ > 0} = {|y₂| < t}`, between the hyperplanes `H_{±1}`. -/
theorem abs_lt_iff_adsWedge (q : KAmb 2) :
    |q.2.2 1| < q.2.1 ↔ 0 < kPolar (-1) (adsWedgeNormal 1) q ∧ 0 < kPolar (-1) (adsWedgeNormal (-1)) q := by
  rw [kPolar_adsWedgeNormal, kPolar_adsWedgeNormal, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- `X ∩ H₁ ∩ H₋₁ = {(a, 0, b e₁) | a² − b² = 1}`: the plane `{t = y₂ = 0}` of `c`. -/
theorem mem_kModel_adsWedgeH_iff (q : KAmb 2) :
    (q ∈ kModel (-1) 2 ∧ q ∈ adsWedgeH 1 ∧ q ∈ adsWedgeH (-1)) ↔
      ∃ a b : ℝ, q = (a, ((0 : ℝ), b • eSp 0)) ∧ a ^ 2 - b ^ 2 = 1 := by
  simp only [mem_adsWedgeH, one_mul, neg_one_mul]
  constructor
  · rintro ⟨hq, h1, h2⟩
    have ht : q.2.1 = 0 := by linarith
    have hy1 : q.2.2 1 = 0 := by linarith
    have hy : q.2.2 = q.2.2 0 • eSp 0 := by
      ext i
      fin_cases i
      · simp [eSp]
      · simp [eSp, hy1]
    refine ⟨q.1, q.2.2 0, ?_, ?_⟩
    · rw [← hy, ← ht]
    · have hF : kForm (-1) q = 1 := hq
      simp only [kForm, Causal.Flat.minkQ, Causal.Flat.norm_sq_fin_two, ht, hy1] at hF
      linarith
  · rintro ⟨a, b, rfl, hab⟩
    refine ⟨?_, by simp [eSp], by simp [eSp]⟩
    show kForm (-1) _ = 1
    simp only [kForm, Causal.Flat.minkQ, norm_smul_eSp, sq_abs]
    linarith

/-- **The edge of the wedges**: in each half `{±x₀ > 0}` of the quadric, `H₁ ∩ H₋₁` is exactly
`π(c̃)` (resp. `π(c̃₊)`); so both light-like half-planes contain `c` (resp. `c₊`) in their
boundary. -/
theorem adsWedge_edge :
    {q | q ∈ kModel (-1) 2 ∧ 0 < q.1 ∧ q ∈ adsWedgeH 1 ∧ q ∈ adsWedgeH (-1)} =
        (fun z => (adsCover z : KAmb 2)) '' adsInstLift ∧
      {q | q ∈ kModel (-1) 2 ∧ q.1 < 0 ∧ q ∈ adsWedgeH 1 ∧ q ∈ adsWedgeH (-1)} =
        (fun z => (adsCover z : KAmb 2)) '' adsConjGeod adsInstLift := by
  have hc := adsInst_conjugate
  rw [hc.1, hc.2.2.2.1]
  constructor
  · ext q
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨hq, ha, h1, h2⟩
      obtain ⟨a, b, rfl, hab⟩ := (mem_kModel_adsWedgeH_iff q).1 ⟨hq, h1, h2⟩
      exact ⟨a, b, rfl, hab, ha⟩
    · rintro ⟨a, b, rfl, hab, ha⟩
      obtain ⟨hq, h1, h2⟩ := (mem_kModel_adsWedgeH_iff _).2 ⟨a, b, rfl, hab⟩
      exact ⟨hq, ha, h1, h2⟩
  · ext q
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨hq, ha, h1, h2⟩
      obtain ⟨a, b, rfl, hab⟩ := (mem_kModel_adsWedgeH_iff q).1 ⟨hq, h1, h2⟩
      exact ⟨a, b, rfl, hab, ha⟩
    · rintro ⟨a, b, rfl, hab, ha⟩
      obtain ⟨hq, h1, h2⟩ := (mem_kModel_adsWedgeH_iff _).2 ⟨a, b, rfl, hab⟩
      exact ⟨hq, ha, h1, h2⟩

/-- **The first piece in the quadric**: `π(E ∩ 𝒜₀) = {q ∈ X | x₀ > 0, |y₂| < t}`, the wedge in
the half `x₀ > 0` around `c`. -/
theorem image_adsGeodDomain_inter_adsChart_zero :
    (fun z => (adsCover z : KAmb 2)) '' (adsGeodDomain ∩ adsChart 0) =
      {q | q ∈ kModel (-1) 2 ∧ 0 < q.1 ∧ |q.2.2 1| < q.2.1} := by
  rw [adsGeodDomain_inter_adsChart_zero]
  ext q
  constructor
  · rintro ⟨w, ⟨hw, h⟩, rfl⟩
    have hpos := mem_kAffineHalf_adsCover hw
    simp only [kAffineHalf, mem_setOf_eq] at hpos
    refine ⟨adsCoverMap_mem w, ?_, h⟩
    simp only [zpow_zero, one_mul] at hpos
    show 0 < (adsCover w : KAmb 2).1
    linarith
  · rintro ⟨hq, h1, h2⟩
    set qq : kModel (-1) 2 := ⟨q, hq⟩
    have hqq : qq ∈ kAffineHalf 0 := by
      show 0 < (-1 : ℝ) ^ (0 : ℤ) * q.1
      simp only [zpow_zero, one_mul]
      linarith
    have he : (adsCover (adsChartInv 0 qq) : KAmb 2) = q := by
      rw [adsCover_adsChartInv hqq]
    exact ⟨adsChartInv 0 qq, ⟨adsChartInv_mem 0 qq, by rw [he]; exact h2⟩, he⟩

/-- **The second piece in the quadric**: `π(E ∩ 𝒜₁) = {q ∈ X | x₀ < 0, |y₂| < t}`, the wedge in
the half `x₀ < 0` around `c₊`. -/
theorem image_adsGeodDomain_inter_adsChart_one :
    (fun z => (adsCover z : KAmb 2)) '' (adsGeodDomain ∩ adsChart 1) =
      {q | q ∈ kModel (-1) 2 ∧ q.1 < 0 ∧ |q.2.2 1| < q.2.1} := by
  rw [adsGeodDomain_inter_adsChart_one]
  ext q
  constructor
  · rintro ⟨w, ⟨hw, h⟩, rfl⟩
    have hpos := mem_kAffineHalf_adsCover hw
    simp only [kAffineHalf, mem_setOf_eq] at hpos
    refine ⟨adsCoverMap_mem w, ?_, h⟩
    simp only [zpow_one, neg_one_mul] at hpos
    show (adsCover w : KAmb 2).1 < 0
    linarith
  · rintro ⟨hq, h1, h2⟩
    set qq : kModel (-1) 2 := ⟨q, hq⟩
    have hqq : qq ∈ kAffineHalf 1 := by
      show 0 < (-1 : ℝ) ^ (1 : ℤ) * q.1
      simp only [zpow_one, neg_one_mul]
      linarith
    have he : (adsCover (adsChartInv 1 qq) : KAmb 2) = q := by
      rw [adsCover_adsChartInv hqq]
    exact ⟨adsChartInv 1 qq, ⟨adsChartInv_mem 1 qq, by rw [he]; exact h2⟩, he⟩

/-- **The third piece in the quadric**: `π {θ = π/2} = X ∩ p₀^⊥ ∩ {t > 0}`, the half of the
space-like totally geodesic plane `X ∩ {x₀ = 0}` (`adsInst_spacelikeTG`) between `𝒜₀` and `𝒜₁`,
and it lies in no `𝒜_n`. -/
theorem image_adsGeodDomain_plane :
    (fun z => (adsCover z : KAmb 2)) '' {w : AdSCover 2 | w.angle = π / 2} =
        {q | q ∈ kSection (-1) adsInstH0 ∧ 0 < q.2.1} ∧
      ∀ w : AdSCover 2, w.angle = π / 2 → w ∉ ⋃ n, adsChart n := by
  have hpi := pi_pos
  refine ⟨?_, fun w hw => ?_⟩
  · ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw : w.angle = π / 2 := hw
      refine ⟨⟨adsCoverMap_mem w, ?_⟩, ?_⟩
      · simp [adsInstH0, adsCoverMap, hw]
      · simp only [coe_adsCover, adsCoverMap, hw, Real.sin_pi_div_two, mul_one]
        exact adsRad_pos _
    · rintro ⟨⟨hq, hq0⟩, ht⟩
      have h0 : q.1 = 0 := by simpa [adsInstH0] using hq0
      have hF : kForm (-1) q = 1 := hq
      simp only [kForm, Causal.Flat.minkQ, h0] at hF
      have ht' : q.2.1 = adsRad q.2.2 := by
        rw [adsRad, ← Real.sqrt_sq ht.le]
        congr 1
        linarith
      refine ⟨mk (π / 2) q.2.2, rfl, ?_⟩
      simp only [coe_adsCover, adsCoverMap, angle_mk, space_mk, Real.cos_pi_div_two,
        Real.sin_pi_div_two, mul_zero, mul_one]
      rw [← ht', ← h0]
  · rw [not_mem_iUnion_adsChart_iff]
    simp [adsCoverMap, hw]

/-! ## 7. The printed statement (l.487–491) -/

/-- **l.487–491, at the geodesic of record** (DEC-275 (b)): `E(c̃) = I⁺(c̃) ∩ I⁻(c̃₊)` is the
union of `E ∩ 𝒜₀`, `E ∩ 𝒜₁` and the lifted plane `θ = π/2`; `π(E ∩ 𝒜₀)` is the wedge
`{t − y₂ > 0, t + y₂ > 0}` of the half `x₀ > 0` between the light-like totally geodesic planes
`X ∩ H_{±1}` (`H_s = {t = s y₂}`), whose common edge there is `π(c̃)`; `π(E ∩ 𝒜₁)` the same wedge
of the half `x₀ < 0`, with edge `π(c̃₊)`; the third piece projects onto the half `t > 0` of the
space-like totally geodesic plane `X ∩ {x₀ = 0}` separating `𝒜₀` from `𝒜₁`, and lies in no
`𝒜_n`. -/
theorem adsGeodDomain_printed :
    adsGeodDomain =
        (adsGeodDomain ∩ adsChart 0) ∪ (adsGeodDomain ∩ adsChart 1) ∪ {w | w.angle = π / 2} ∧
      (fun z => (adsCover z : KAmb 2)) '' (adsGeodDomain ∩ adsChart 0) =
        {q | q ∈ kModel (-1) 2 ∧ 0 < q.1 ∧
          0 < kPolar (-1) (adsWedgeNormal 1) q ∧ 0 < kPolar (-1) (adsWedgeNormal (-1)) q} ∧
      (fun z => (adsCover z : KAmb 2)) '' (adsGeodDomain ∩ adsChart 1) =
        {q | q ∈ kModel (-1) 2 ∧ q.1 < 0 ∧
          0 < kPolar (-1) (adsWedgeNormal 1) q ∧ 0 < kPolar (-1) (adsWedgeNormal (-1)) q} ∧
      (∀ s : ℝ, s ^ 2 = 1 →
        IsKTotGeodPlane (-1) (kSection (-1) (adsWedgeH s)) ∧ IsKDegenerate (-1) (adsWedgeH s)) ∧
      {q | q ∈ kModel (-1) 2 ∧ 0 < q.1 ∧ q ∈ adsWedgeH 1 ∧ q ∈ adsWedgeH (-1)} =
        (fun z => (adsCover z : KAmb 2)) '' adsInstLift ∧
      {q | q ∈ kModel (-1) 2 ∧ q.1 < 0 ∧ q ∈ adsWedgeH 1 ∧ q ∈ adsWedgeH (-1)} =
        (fun z => (adsCover z : KAmb 2)) '' adsConjGeod adsInstLift ∧
      (fun z => (adsCover z : KAmb 2)) '' (adsGeodDomain ∩ {w | w.angle = π / 2}) =
        {q | q ∈ kSection (-1) adsInstH0 ∧ 0 < q.2.1} ∧
      IsKTotGeodPlane (-1) (kSection (-1) adsInstH0) ∧ IsKSpacelikeTGPlane (-1) adsInstH0 ∧
      ∀ w ∈ adsGeodDomain ∩ {w | w.angle = π / 2}, w ∉ ⋃ n, adsChart n := by
  have hwedge : ∀ A : Set (KAmb 2), {q | q ∈ kModel (-1) 2 ∧ q ∈ A ∧ |q.2.2 1| < q.2.1} =
      {q | q ∈ kModel (-1) 2 ∧ q ∈ A ∧
        0 < kPolar (-1) (adsWedgeNormal 1) q ∧ 0 < kPolar (-1) (adsWedgeNormal (-1)) q} := by
    intro A
    ext q
    simp only [mem_setOf_eq, abs_lt_iff_adsWedge]
  have h0 := hwedge {q | 0 < q.1}
  have h1 := hwedge {q | q.1 < 0}
  simp only [mem_setOf_eq] at h0 h1
  refine ⟨?_, ?_, ?_, fun s hs => adsWedgeH_lightlike hs, adsWedge_edge.1, adsWedge_edge.2, ?_,
    adsInst_spacelikeTG.1, adsInst_spacelikeTG.2, fun w hw => image_adsGeodDomain_plane.2 w hw.2⟩
  · rw [adsGeodDomain_inter_adsChart_zero, adsGeodDomain_inter_adsChart_one]
    exact adsGeodDomain_eq
  · rw [image_adsGeodDomain_inter_adsChart_zero, h0]
  · rw [image_adsGeodDomain_inter_adsChart_one, h1]
  · rw [adsGeodDomain_inter_plane]; exact image_adsGeodDomain_plane.1

/-! ## 8. Instance -/

/-- **Instance.** `p̃₀ ∈ c̃` is not in `E(c̃)`; `(π/4, 0) ∈ E ∩ 𝒜₀`, `(3π/4, 0) ∈ E ∩ 𝒜₁`,
`(π/2, 0) ∈ E` in no `𝒜_n`; the point `(π/4, e₂)`, on the boundary half-plane `t = y₂`
(`r sin θ = 1 = y₂`), is not in `E`. -/
theorem adsGeodDomain_instance :
    adsCentre 0 ∈ adsInstLift ∧ adsCentre 0 ∉ adsGeodDomain ∧
      mk (π / 4) 0 ∈ adsGeodDomain ∩ adsChart 0 ∧
      mk (3 * π / 4) 0 ∈ adsGeodDomain ∩ adsChart 1 ∧
      mk (π / 2) 0 ∈ adsGeodDomain ∧ mk (π / 2) (0 : EuclideanSpace ℝ (Fin 2)) ∉ ⋃ n, adsChart n ∧
      (adsCover (mk (π / 4) (eSp 1)) : KAmb 2) ∈ adsWedgeH 1 ∧
      mk (π / 4) (eSp 1) ∉ adsGeodDomain := by
  have hpi := pi_pos
  have hr : adsRad (eSp 1) = √2 := by
    rw [adsRad, eSp, EuclideanSpace.single, PiLp.norm_single, norm_one]; norm_num
  have hrs : adsRad (eSp 1) * Real.sin (π / 4) = 1 := by
    rw [hr, Real.sin_pi_div_four]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linarith
  have hy : (eSp 1) 1 = 1 := by simp [eSp]
  refine ⟨adsInst_conjugate.2.1, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, (image_adsGeodDomain_plane.2 _ rfl), ?_, ?_⟩
  · rw [mem_adsGeodDomain_iff]
    rintro ⟨h, -⟩
    simp [adsCentre] at h
  · rw [mem_adsGeodDomain_iff]
    refine ⟨by simp; linarith, by simp; linarith, ?_⟩
    simp only [space_mk, angle_mk, PiLp.zero_apply, abs_zero]
    exact mul_pos (adsRad_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · constructor <;> simp <;> linarith
  · rw [mem_adsGeodDomain_iff]
    refine ⟨by simp; linarith, by simp; linarith, ?_⟩
    simp only [space_mk, angle_mk, PiLp.zero_apply, abs_zero]
    exact mul_pos (adsRad_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · constructor <;> simp <;> linarith
  · have h : mk (π / 2) (0 : EuclideanSpace ℝ (Fin 2)) ∈ {w : AdSCover 2 | w.angle = π / 2} := rfl
    rw [← adsGeodDomain_inter_plane] at h
    exact h.1
  · rw [mem_adsWedgeH]
    simp only [coe_adsCover, adsCoverMap, angle_mk, space_mk, one_mul]
    rw [hrs, hy]
  · rw [mem_adsGeodDomain_iff]
    rintro ⟨-, -, h⟩
    simp only [space_mk, angle_mk] at h
    rw [hrs, hy, abs_one] at h
    exact lt_irrefl _ h

end GX
