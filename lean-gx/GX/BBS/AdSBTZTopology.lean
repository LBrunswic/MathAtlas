import GX.BBS.AdSBTZQuotient

/-!
# The homeomorphism type of the static BTZ black hole `E/⟨γ₀⟩` (BBS § 3.7, l.1385–1386): `E ≃ₜ {x₀² − y₁² < 1} × ℝ` equivariantly, hence `E/⟨γ₀⟩ ≃ₜ {x₀² − y₁² < 1} × ℝ/ζℤ ≃ₜ (]−1, 1[ × S¹) × ℝ`, the product of the annulus by the real line

Target `T-bbs-ads-btz-topology` (`roadmap/roadmap.toml`, kind `research`, no ledger label of its
own; route `papers/bbs/NOTES-3+1.md` N26 § 3; SCOPE (b) of `T-bbs-ads-btz-quotient`). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, `bbsrem:open_domain_intersection_future` (l.1378–1390).
No label is marked (`bbsrem:open_domain_intersection_future` also asserts the fundamental domain
`W̄ ∖ P₁` and the homeomorphism type of `ℬ`, not built here; SCOPE). 0 `sorry`, standard axioms
only; imports the strict `GX.BBS.AdSBTZQuotient` only.

> This quotient is precisely a static BTZ black-hole [...] It is homeomorphic to the product of
> the annulus by the real line. (l.1384–1386)

## Main declarations

* **The coordinates.** `GX.adsBTZCoord w = ((x₀, y₁), φ)`, `φ = adsRapidity w`; on `E` the pair
  `(x₀, y₁)` lies in the strip `GX.adsBTZStrip = {x₀² − y₁² < 1}` (`GX.adsBTZCoord_mem`), since
  there `t² − y₂² = 1 − x₀² + y₁² > 0`. The inverse is `GX.adsBTZLift`,
  `((x₀, y₁), φ) ↦ adsLiftE (x₀, ρ cosh φ, (y₁, ρ sinh φ))`, `ρ = √(1 − x₀² + y₁²)`
  (`GX.adsBTZLift_spec`).
* **`E ≃ₜ {x₀² − y₁² < 1} × ℝ`**: **`GX.adsBTZDomainHomeo ζ`**, carrying `γ₀ⁿ` to the
  translation by `nζ` on the factor `ℝ` (**`GX.adsBTZDomainHomeo_smul`**).
* **`E/⟨γ₀⟩ ≃ₜ {x₀² − y₁² < 1} × ℝ/ζℤ`** (every `ζ`): **`GX.adsBTZOrbitsHomeo ζ`**,
  `[w] ↦ ((x₀, y₁), φ mod ζ)` (`GX.adsBTZOrbitsHomeo_orbitMk`), built from the equivariance and the
  openness of `ℝ → ℝ/ζℤ`; for `ζ ≠ 0` the invariants `adsBTZInv` of `T-bbs-ads-btz-quotient` factor
  through it (**`GX.adsBTZInv_eq_orbitsHomeo`**, `ℝ/ζℤ ≃ₜ S¹` by `AddCircle.homeomorphCircle`).
* **The strip** `{x₀² − y₁² < 1} ≃ₜ ]−1, 1[ × ℝ` by `(x₀, y₁) ↦ (x₀/√(1 + y₁²), y₁)`
  (`GX.adsBTZStripHomeo`), and `]−1, 1[ ≃ₜ ℝ` (`GX.adsBTZIooHomeo`, mathlib's `orderIsoIooNegOneOne`).
* **The printed form**: **`GX.adsBTZAnnulusHomeo hζ`**
  `: E/⟨γ₀⟩ ≃ₜ (]−1, 1[ × Circle) × ℝ`, the annulus `]−1, 1[ × S¹` times the real line, and
  **`GX.adsBTZPlaneHomeo hζ`** `: E/⟨γ₀⟩ ≃ₜ (ℝ × ℝ) × Circle`. All of it in one theorem:
  **`GX.adsBTZTopology_printed`**.
* **Instance** (`GX.adsBTZTopology_instance`, `ζ = 1`): the base point `(π/2, 0)` has
  coordinates `((0, 0), 0)`, its image by `γ₀` the coordinates `((0, 0), 1)`.

## Hypothesis checklist

| BBS / roadmap | here |
|---|---|
| `E/⟨γ₀⟩` (l.1383) | ✓ `Orbits (Multiplicative ℤ) (AdSBTZDomain ζ)` with the quotient topology, the space of `GX.adsBTZ` of `T-bbs-ads-btz-quotient` |
| `ζ ≠ 0` | ✓ needed only for `ℝ/ζℤ ≃ₜ S¹` (the annulus and `ℝ² × S¹` forms, and the factorisation of `adsBTZInv`); `adsBTZDomainHomeo` and `adsBTZOrbitsHomeo` hold for every `ζ` (at `ζ = 0` the action is trivial and `ℝ/0ℤ ≃ₜ ℝ`) |
| « the annulus » (l.1385) | ⚠ reading: the open annulus `]−1, 1[ × S¹` (homeomorphic to `{1 < |z| < 2} ⊂ ℂ`); « homeomorphic to the product of the annulus by the real line » is `≃ₜ (]−1, 1[ × Circle) × ℝ` |

## SCOPE (disclosed)

* **(a) Not here**: the fundamental domain `W̄ ∖ P₁`, the singular spacetime `ℬ` and its
  homeomorphism type « product of a 2-sphere with the real line » (l.1387–1388).
* **(b)** Everything is at the geodesic of record `c̃ = adsInstLift` (DEC-275 (b)), as in
  `GX.BBS.AdSBTZQuotient` (SCOPE (c) there).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `AddCircle.homeomorphCircle`,
`orderIsoIooNegOneOne`, `QuotientAddGroup.isOpenMap_coe`, `Equiv.toHomeomorphOfContinuousOpen`.
-/

noncomputable section

open Set Filter Topology Real

namespace GX

open AdSCover AdSBTZDomain

/-! ## 1. The coordinates `(x₀, y₁, φ)` of `E` and their inverse -/

/-- **The strip** `{(x₀, y₁) | x₀² − y₁² < 1}`. -/
def adsBTZStrip : Set (ℝ × ℝ) := {p | p.1 ^ 2 - p.2 ^ 2 < 1}

/-- The coordinates `((x₀, y₁), φ)` of a point of `ũAdS₃`, `φ` the rapidity. -/
def adsBTZCoord (w : AdSCover 2) : (ℝ × ℝ) × ℝ :=
  (((adsCoverMap w).1, w.space 0), adsRapidity w)

/-- **On `E`, `x₀² − y₁² < 1`**: `x₀² − y₁² = 1 − (t² − y₂²)` and `|y₂| < t`. -/
theorem adsBTZCoord_mem {w : AdSCover 2} (hw : w ∈ adsGeodDomain) :
    (adsBTZCoord w).1 ∈ adsBTZStrip := by
  obtain ⟨hm, hp⟩ := adsGeod_lightcone_pos hw
  have q := (mem_kModel_neg_one_two_iff _).1 (adsCover w).2
  simp only [coe_adsCover] at q
  have hs : (adsCoverMap w).2.2 = w.space := rfl
  rw [hs, adsRad_sq_two] at q
  change (adsCoverMap w).1 ^ 2 - w.space 0 ^ 2 < 1
  nlinarith [mul_pos hm hp]

/-- **A point of `E` is determined by its coordinates.** -/
theorem adsBTZCoord_injOn : InjOn adsBTZCoord adsGeodDomain := fun _ hz _ hw h =>
  eq_of_mem_adsGeodDomain hz hw (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.1.2) h)
    (congrArg Prod.snd h)

/-- The radius `ρ = √(1 − x₀² + y₁²)` of the hyperbola `t² − y₂² = ρ²`. -/
def adsBTZRho (p : ℝ × ℝ) : ℝ := √(1 - p.1 ^ 2 + p.2 ^ 2)

/-- The ambient point `(x₀, ρ cosh φ, (y₁, ρ sinh φ))`. -/
def adsBTZAmb (p : (ℝ × ℝ) × ℝ) : KAmb 2 :=
  (p.1.1, (adsBTZRho p.1 * Real.cosh p.2,
    (WithLp.toLp 2 ![p.1.2, adsBTZRho p.1 * Real.sinh p.2] : EuclideanSpace ℝ (Fin 2))))

/-- **The inverse of the coordinates**: the point of `E` over `(x₀, ρ cosh φ, (y₁, ρ sinh φ))`. -/
def adsBTZLift (p : (ℝ × ℝ) × ℝ) : AdSCover 2 := adsLiftE (adsBTZAmb p)

/-- **The inverse lands in `E` and has the prescribed coordinates.** -/
theorem adsBTZLift_spec {p : (ℝ × ℝ) × ℝ} (hp : p.1 ∈ adsBTZStrip) :
    adsBTZLift p ∈ adsGeodDomain ∧ adsBTZCoord (adsBTZLift p) = p := by
  obtain ⟨⟨x, y⟩, φ⟩ := p
  simp only [adsBTZStrip, mem_setOf_eq] at hp
  have hρ2 : 0 < 1 - x ^ 2 + y ^ 2 := by linarith
  have hρ : 0 < adsBTZRho (x, y) := Real.sqrt_pos.2 hρ2
  have hρsq : adsBTZRho (x, y) ^ 2 = 1 - x ^ 2 + y ^ 2 := Real.sq_sqrt hρ2.le
  set ρ := adsBTZRho (x, y)
  have e1 := Real.cosh_add_sinh φ
  have e2 := Real.cosh_sub_sinh φ
  have p1 := Real.exp_pos φ
  have p2 := Real.exp_pos (-φ)
  have h0 : (adsBTZAmb ((x, y), φ)).1 = x := rfl
  have ht0 : (adsBTZAmb ((x, y), φ)).2.1 = ρ * Real.cosh φ := rfl
  have hy0 : (adsBTZAmb ((x, y), φ)).2.2 0 = y := rfl
  have hy1 : (adsBTZAmb ((x, y), φ)).2.2 1 = ρ * Real.sinh φ := rfl
  have hq : adsBTZAmb ((x, y), φ) ∈ kModel (-1) 2 := by
    rw [mem_kModel_neg_one_two_iff, adsRad_sq_two, h0, ht0, hy0, hy1]
    linear_combination ρ ^ 2 * Real.cosh_sq_sub_sinh_sq φ + hρsq
  have ht : 0 < (adsBTZAmb ((x, y), φ)).2.1 := mul_pos hρ (Real.cosh_pos φ)
  obtain ⟨h1, h2, h3⟩ := adsLiftE_spec hq ht
  have hc : adsCoverMap (adsBTZLift ((x, y), φ)) = adsBTZAmb ((x, y), φ) := h1
  have hs : (adsBTZLift ((x, y), φ)).space = (adsBTZAmb ((x, y), φ)).2.2 := rfl
  refine ⟨?_, ?_⟩
  · rw [mem_adsGeodDomain_iff_time]
    refine ⟨h2, h3, ?_⟩
    rw [coe_adsCover, hc, hy1, ht0, abs_lt]
    constructor
    · nlinarith [mul_pos hρ p1]
    · nlinarith [mul_pos hρ p2]
  · have hN : ρ * Real.cosh φ + ρ * Real.sinh φ = ρ * Real.exp φ := by rw [← e1]; ring
    have hD : ρ * Real.cosh φ - ρ * Real.sinh φ = ρ * Real.exp (-φ) := by rw [← e2]; ring
    have hE : ρ * Real.exp φ / (ρ * Real.exp (-φ)) = Real.exp (2 * φ) := by
      rw [mul_div_mul_left _ _ hρ.ne', ← Real.exp_sub]; ring_nf
    unfold adsBTZCoord adsRapidity
    rw [hc, hs, h0, hy0, hy1, ht0, hN, hD, hE, Real.log_exp]
    ext <;> simp

theorem continuous_adsBTZAmb : Continuous adsBTZAmb := by
  have hρ : Continuous fun p : (ℝ × ℝ) × ℝ => adsBTZRho p.1 := by
    unfold adsBTZRho; fun_prop
  unfold adsBTZAmb
  refine continuous_fst.fst.prodMk ((hρ.mul (Real.continuous_cosh.comp continuous_snd)).prodMk ?_)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst.snd
  · exact hρ.mul (Real.continuous_sinh.comp continuous_snd)

theorem continuous_adsBTZLift : Continuous adsBTZLift :=
  continuous_adsLiftE.comp continuous_adsBTZAmb

/-! ## 2. `E ≃ₜ {x₀² − y₁² < 1} × ℝ`, equivariantly -/

/-- **`E ≃ₜ {x₀² − y₁² < 1} × ℝ`** through `(x₀, y₁, φ)`. -/
def adsBTZDomainHomeo (ζ : ℝ) : AdSBTZDomain ζ ≃ₜ adsBTZStrip × ℝ where
  toFun w := (⟨(adsBTZCoord w.pt).1, adsBTZCoord_mem w.pt_mem⟩, (adsBTZCoord w.pt).2)
  invFun p := AdSBTZDomain.mk (adsBTZLift ((p.1 : ℝ × ℝ), p.2))
    (adsBTZLift_spec (p := ((p.1 : ℝ × ℝ), p.2)) p.1.2).1
  left_inv w := by
    apply AdSBTZDomain.ext
    have h := adsBTZLift_spec (p := adsBTZCoord w.pt) (adsBTZCoord_mem w.pt_mem)
    exact adsBTZCoord_injOn h.1 w.pt_mem h.2
  right_inv p := by
    have h := (adsBTZLift_spec (p := ((p.1 : ℝ × ℝ), p.2)) p.1.2).2
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext_iff.2 ⟨Subtype.ext h1, h2⟩
  continuous_toFun := by
    have h1 : Continuous fun w : AdSBTZDomain ζ => (adsBTZCoord w.pt).1 :=
      (continuous_fst.comp (continuous_adsCoverMap.comp AdSBTZDomain.continuous_pt)).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_space.comp AdSBTZDomain.continuous_pt))
    exact (h1.subtype_mk _).prodMk (continuous_adsRapidity_pt ζ)
  continuous_invFun := AdSBTZDomain.continuous_mk (continuous_adsBTZLift.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) _

theorem adsBTZDomainHomeo_apply (ζ : ℝ) (w : AdSBTZDomain ζ) :
    adsBTZDomainHomeo ζ w = (⟨(adsBTZCoord w.pt).1, adsBTZCoord_mem w.pt_mem⟩,
      (adsBTZCoord w.pt).2) := rfl

/-- **`γ₀ⁿ` is the translation by `nζ`** on the factor `ℝ`. -/
theorem adsBTZDomainHomeo_smul (ζ : ℝ) (n : Multiplicative ℤ) (w : AdSBTZDomain ζ) :
    adsBTZDomainHomeo ζ (n • w) =
      ((adsBTZDomainHomeo ζ w).1, (adsBTZDomainHomeo ζ w).2 + n.toAdd * ζ) := by
  rw [adsBTZDomainHomeo_apply, adsBTZDomainHomeo_apply]
  refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_
  · change (adsCoverMap (n • w).pt).1 = (adsCoverMap w.pt).1
    rw [pt_smul, adsCoverMap_fst_adsBTZMap _ w.pt_mem]
  · change (n • w).pt.space 0 = w.pt.space 0
    rw [pt_smul, space_zero_adsBTZMap]
  · exact adsRapidity_pt_smul n w

/-! ## 3. `E/⟨γ₀⟩ ≃ₜ {x₀² − y₁² < 1} × ℝ/ζℤ` -/

/-- The map `E → {x₀² − y₁² < 1} × ℝ/ζℤ`, `w ↦ ((x₀, y₁), φ mod ζ)`. -/
def adsBTZOrbitsAux (ζ : ℝ) (w : AdSBTZDomain ζ) : adsBTZStrip × AddCircle ζ :=
  ((adsBTZDomainHomeo ζ w).1, ((adsBTZDomainHomeo ζ w).2 : AddCircle ζ))

/-- It is constant on orbits. -/
theorem adsBTZOrbitsAux_smul (ζ : ℝ) (n : Multiplicative ℤ) (w : AdSBTZDomain ζ) :
    adsBTZOrbitsAux ζ (n • w) = adsBTZOrbitsAux ζ w := by
  unfold adsBTZOrbitsAux
  rw [adsBTZDomainHomeo_smul]
  refine Prod.ext rfl (QuotientAddGroup.eq_iff_sub_mem.2
    (AddSubgroup.mem_zmultiples_iff.2 ⟨n.toAdd, ?_⟩))
  simp [zsmul_eq_mul]

/-- The induced map on the orbit space. -/
def adsBTZOrbitsFun (ζ : ℝ) :
    Orbits (Multiplicative ℤ) (AdSBTZDomain ζ) → adsBTZStrip × AddCircle ζ :=
  Quotient.lift (adsBTZOrbitsAux ζ) fun a b h => by
    obtain ⟨n, hn⟩ := h
    rw [← hn, adsBTZOrbitsAux_smul]

theorem adsBTZOrbitsFun_injective (ζ : ℝ) : Function.Injective (adsBTZOrbitsFun ζ) := by
  rintro ⟨x⟩ ⟨y⟩ h
  change adsBTZOrbitsAux ζ x = adsBTZOrbitsAux ζ y at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 h2)
  apply Quotient.sound
  refine ⟨Multiplicative.ofAdd k, (adsBTZDomainHomeo ζ).injective ?_⟩
  rw [adsBTZDomainHomeo_smul]
  refine Prod.ext h1.symm ?_
  simp only [toAdd_ofAdd]
  rw [zsmul_eq_mul] at hk
  linarith

theorem adsBTZOrbitsFun_surjective (ζ : ℝ) : Function.Surjective (adsBTZOrbitsFun ζ) := by
  rintro ⟨s, θ⟩
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨orbitMk _ ((adsBTZDomainHomeo ζ).symm (s, φ)), ?_⟩
  change adsBTZOrbitsAux ζ _ = _
  simp [adsBTZOrbitsAux]

theorem continuous_adsBTZOrbitsFun (ζ : ℝ) : Continuous (adsBTZOrbitsFun ζ) :=
  Continuous.quotient_lift ((adsBTZDomainHomeo ζ).continuous.fst.prodMk
    (continuous_quot_mk.comp (adsBTZDomainHomeo ζ).continuous.snd)) _

theorem isOpenMap_adsBTZOrbitsFun (ζ : ℝ) : IsOpenMap (adsBTZOrbitsFun ζ) := by
  intro U hU
  have h : adsBTZOrbitsFun ζ '' U = Prod.map id ((↑) : ℝ → AddCircle ζ) ''
      (adsBTZDomainHomeo ζ '' (orbitMk (Multiplicative ℤ) ⁻¹' U)) := by
    rw [image_image]
    ext p
    constructor
    · rintro ⟨o, ho, rfl⟩
      obtain ⟨w, rfl⟩ := Quotient.exists_rep o
      exact ⟨w, ho, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨orbitMk _ w, hw, rfl⟩
  rw [h]
  exact (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe) _
    ((adsBTZDomainHomeo ζ).isOpenMap _ (hU.preimage continuous_quot_mk))

/-- **`E/⟨γ₀⟩ ≃ₜ {x₀² − y₁² < 1} × ℝ/ζℤ`**, `[w] ↦ ((x₀, y₁), φ mod ζ)`. It holds for every `ζ`
(at `ζ = 0` both sides are `E`, up to the trivial quotients). -/
def adsBTZOrbitsHomeo (ζ : ℝ) :
    Orbits (Multiplicative ℤ) (AdSBTZDomain ζ) ≃ₜ adsBTZStrip × AddCircle ζ :=
  (Equiv.ofBijective _ ⟨adsBTZOrbitsFun_injective ζ, adsBTZOrbitsFun_surjective ζ⟩)
    |>.toHomeomorphOfContinuousOpen (continuous_adsBTZOrbitsFun ζ) (isOpenMap_adsBTZOrbitsFun ζ)

theorem adsBTZOrbitsHomeo_orbitMk (ζ : ℝ) (w : AdSBTZDomain ζ) :
    adsBTZOrbitsHomeo ζ (orbitMk (Multiplicative ℤ) w) =
      ((adsBTZDomainHomeo ζ w).1, ((adsBTZDomainHomeo ζ w).2 : AddCircle ζ)) := rfl

/-- **The invariants `adsBTZInv` of `T-bbs-ads-btz-quotient` factor through
`adsBTZOrbitsHomeo`** and `ℝ/ζℤ ≃ₜ S¹` (`ζ ≠ 0`). -/
theorem adsBTZInv_eq_orbitsHomeo {ζ : ℝ} (hζ : ζ ≠ 0) (w : AdSBTZDomain ζ) :
    adsBTZInv ζ w =
      (((adsBTZOrbitsHomeo ζ (orbitMk _ w)).1 : ℝ × ℝ).1,
        ((adsBTZOrbitsHomeo ζ (orbitMk _ w)).1 : ℝ × ℝ).2,
        AddCircle.homeomorphCircle hζ (adsBTZOrbitsHomeo ζ (orbitMk _ w)).2) := by
  rw [adsBTZOrbitsHomeo_orbitMk, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  simp only [adsBTZInv, adsBTZDomainHomeo_apply, adsBTZCoord]
  congr 3
  ring

/-! ## 4. The strip, the annulus, the printed form -/

/-- `√(1 + y²) > 0`. -/
theorem adsBTZ_sqrt_pos (y : ℝ) : 0 < √(1 + y ^ 2) := Real.sqrt_pos.2 (by positivity)

/-- `x₀/√(1 + y₁²) ∈ ]−1, 1[` on the strip. -/
theorem adsBTZStrip_div_mem (p : adsBTZStrip) :
    (p : ℝ × ℝ).1 / √(1 + (p : ℝ × ℝ).2 ^ 2) ∈ Ioo (-1 : ℝ) 1 := by
  have hp : (p : ℝ × ℝ).1 ^ 2 - (p : ℝ × ℝ).2 ^ 2 < 1 := p.2
  have hs := adsBTZ_sqrt_pos (p : ℝ × ℝ).2
  have hsq : √(1 + (p : ℝ × ℝ).2 ^ 2) ^ 2 = 1 + (p : ℝ × ℝ).2 ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨h1, h2⟩ := abs_lt_of_sq_lt_sq' (a := (p : ℝ × ℝ).1) (by rw [hsq]; linarith) hs.le
  exact ⟨by rw [lt_div_iff₀ hs]; linarith, by rw [div_lt_one hs]; exact h2⟩

/-- `(u √(1 + y²), y)` lies in the strip for `u ∈ ]−1, 1[`. -/
theorem adsBTZStrip_mul_mem (q : Ioo (-1 : ℝ) 1 × ℝ) :
    ((q.1 : ℝ) * √(1 + q.2 ^ 2), q.2) ∈ adsBTZStrip := by
  have hsq : √(1 + q.2 ^ 2) ^ 2 = 1 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
  have h1 := q.1.2.1
  have h2 := q.1.2.2
  have hu : (q.1 : ℝ) ^ 2 < 1 := by nlinarith
  change ((q.1 : ℝ) * √(1 + q.2 ^ 2)) ^ 2 - q.2 ^ 2 < 1
  rw [mul_pow, hsq]
  nlinarith [sq_nonneg q.2]

/-- **`{x₀² − y₁² < 1} ≃ₜ ]−1, 1[ × ℝ`** by `(x₀, y₁) ↦ (x₀/√(1 + y₁²), y₁)`. -/
def adsBTZStripHomeo : adsBTZStrip ≃ₜ Ioo (-1 : ℝ) 1 × ℝ where
  toFun p := (⟨(p : ℝ × ℝ).1 / √(1 + (p : ℝ × ℝ).2 ^ 2), adsBTZStrip_div_mem p⟩, (p : ℝ × ℝ).2)
  invFun q := ⟨((q.1 : ℝ) * √(1 + q.2 ^ 2), q.2), adsBTZStrip_mul_mem q⟩
  left_inv p := Subtype.ext (Prod.ext
    (div_mul_cancel₀ _ (adsBTZ_sqrt_pos (p : ℝ × ℝ).2).ne') rfl)
  right_inv q := Prod.ext (Subtype.ext (mul_div_cancel_right₀ _ (adsBTZ_sqrt_pos q.2).ne')) rfl
  continuous_toFun := by
    have hs : Continuous fun p : adsBTZStrip => √(1 + (p : ℝ × ℝ).2 ^ 2) := by fun_prop
    refine ((((continuous_fst.comp continuous_subtype_val).div hs fun p =>
      (adsBTZ_sqrt_pos _).ne').subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val))
  continuous_invFun := by
    have hs : Continuous fun q : Ioo (-1 : ℝ) 1 × ℝ => √(1 + q.2 ^ 2) := by fun_prop
    exact (((continuous_subtype_val.comp continuous_fst).mul hs).prodMk continuous_snd).subtype_mk _

/-- `]−1, 1[ ≃ₜ ℝ` (`orderIsoIooNegOneOne`). -/
def adsBTZIooHomeo : Ioo (-1 : ℝ) 1 ≃ₜ ℝ := (orderIsoIooNegOneOne ℝ).toHomeomorph.symm

/-- **`E/⟨γ₀⟩ ≃ₜ (]−1, 1[ × S¹) × ℝ`, the product of the annulus `]−1, 1[ × S¹` by the real line**
(l.1385–1386), `ζ ≠ 0`. -/
def adsBTZAnnulusHomeo {ζ : ℝ} (hζ : ζ ≠ 0) :
    Orbits (Multiplicative ℤ) (AdSBTZDomain ζ) ≃ₜ (Ioo (-1 : ℝ) 1 × Circle) × ℝ :=
  (adsBTZOrbitsHomeo ζ).trans ((adsBTZStripHomeo.prodCongr (AddCircle.homeomorphCircle hζ)).trans
    ((Homeomorph.prodAssoc _ _ _).trans (((Homeomorph.refl _).prodCongr
      (Homeomorph.prodComm _ _)).trans (Homeomorph.prodAssoc _ _ _).symm)))

/-- **`E/⟨γ₀⟩ ≃ₜ ℝ² × S¹`** (`ζ ≠ 0`). -/
def adsBTZPlaneHomeo {ζ : ℝ} (hζ : ζ ≠ 0) :
    Orbits (Multiplicative ℤ) (AdSBTZDomain ζ) ≃ₜ (ℝ × ℝ) × Circle :=
  (adsBTZOrbitsHomeo ζ).trans ((adsBTZStripHomeo.trans
    (adsBTZIooHomeo.prodCongr (Homeomorph.refl ℝ))).prodCongr (AddCircle.homeomorphCircle hζ))

/-! ## 5. The statement in one piece, and an instance -/

/-- **BBS § 3.7, l.1385–1386, the homeomorphism type of `E/⟨γ₀⟩`**, for every `ζ ≠ 0`:
`E ≃ₜ {x₀² − y₁² < 1} × ℝ` through `(x₀, y₁, φ)`, carrying `γ₀ⁿ` to the translation by `nζ`;
`E/⟨γ₀⟩ ≃ₜ {x₀² − y₁² < 1} × ℝ/ζℤ`, through which the invariants `adsBTZInv` factor;
`{x₀² − y₁² < 1} ≃ₜ ]−1, 1[ × ℝ`; `E/⟨γ₀⟩ ≃ₜ (]−1, 1[ × S¹) × ℝ`, the product of the annulus by
the real line; and `E/⟨γ₀⟩ ≃ₜ ℝ² × S¹`. -/
theorem adsBTZTopology_printed {ζ : ℝ} (hζ : ζ ≠ 0) :
    (∀ (n : Multiplicative ℤ) (w : AdSBTZDomain ζ), adsBTZDomainHomeo ζ (n • w) =
      ((adsBTZDomainHomeo ζ w).1, (adsBTZDomainHomeo ζ w).2 + n.toAdd * ζ)) ∧
    (∀ w : AdSBTZDomain ζ, adsBTZOrbitsHomeo ζ (orbitMk (Multiplicative ℤ) w) =
      ((adsBTZDomainHomeo ζ w).1, ((adsBTZDomainHomeo ζ w).2 : AddCircle ζ))) ∧
    (∀ w : AdSBTZDomain ζ, adsBTZInv ζ w =
      (((adsBTZOrbitsHomeo ζ (orbitMk _ w)).1 : ℝ × ℝ).1,
        ((adsBTZOrbitsHomeo ζ (orbitMk _ w)).1 : ℝ × ℝ).2,
        AddCircle.homeomorphCircle hζ (adsBTZOrbitsHomeo ζ (orbitMk _ w)).2)) ∧
    Nonempty (adsBTZStrip ≃ₜ Ioo (-1 : ℝ) 1 × ℝ) ∧
    Nonempty (Orbits (Multiplicative ℤ) (AdSBTZDomain ζ) ≃ₜ (Ioo (-1 : ℝ) 1 × Circle) × ℝ) ∧
    Nonempty (Orbits (Multiplicative ℤ) (AdSBTZDomain ζ) ≃ₜ (ℝ × ℝ) × Circle) :=
  ⟨adsBTZDomainHomeo_smul ζ, adsBTZOrbitsHomeo_orbitMk ζ, adsBTZInv_eq_orbitsHomeo hζ,
    ⟨adsBTZStripHomeo⟩, ⟨adsBTZAnnulusHomeo hζ⟩, ⟨adsBTZPlaneHomeo hζ⟩⟩

/-- `(0, 0)` lies in the strip. -/
theorem zero_mem_adsBTZStrip : ((0 : ℝ), (0 : ℝ)) ∈ adsBTZStrip := by
  simp [adsBTZStrip]

/-- **Instance** (`ζ = 1`): the base point `(π/2, 0)` of `E` has coordinates `((0, 0), 0)`, its
image by `γ₀` the coordinates `((0, 0), 1)`, and both have the image `((0, 0), 0 mod 1)` in
`{x₀² − y₁² < 1} × ℝ/ℤ`. -/
theorem adsBTZTopology_instance :
    adsBTZDomainHomeo 1 (adsBTZBase 1) = (⟨(0, 0), zero_mem_adsBTZStrip⟩, 0) ∧
      adsBTZDomainHomeo 1 (Multiplicative.ofAdd (1 : ℤ) • adsBTZBase 1) =
        (⟨(0, 0), zero_mem_adsBTZStrip⟩, 1) ∧
      adsBTZOrbitsHomeo 1 (orbitMk _ (Multiplicative.ofAdd (1 : ℤ) • adsBTZBase 1)) =
        (⟨(0, 0), zero_mem_adsBTZStrip⟩, ((0 : ℝ) : AddCircle (1 : ℝ))) := by
  have h0 : adsBTZDomainHomeo 1 (adsBTZBase 1) = (⟨(0, 0), zero_mem_adsBTZStrip⟩, 0) := by
    rw [adsBTZDomainHomeo_apply]
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) adsBTZ_instance.1
    · simp [adsBTZCoord, adsBTZBase, adsCoverMap]
    · simp [adsBTZCoord, adsBTZBase]
  refine ⟨h0, ?_, ?_⟩
  · rw [adsBTZDomainHomeo_smul, h0]; simp
  · rw [orbitMk_smul, adsBTZOrbitsHomeo_orbitMk, h0]

end GX
