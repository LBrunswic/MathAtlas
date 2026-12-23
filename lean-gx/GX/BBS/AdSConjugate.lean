import GX.BBS.AdSCoverCausality
import GX.BBS.AdSGeodesics

/-!
# The conjugate geodesic of record `c̃₊ = adsNegLift '' c̃` in `ũAdS₃`: the first conjugate point of `z` is `adsNegLift z`, reached by a time-like geodesic; `c̃₊` projects onto the antipodal branch of `X ∩ P`, lies in `𝒜_{n+1}` when `c̃ ⊆ 𝒜_n`, and lies in every plane section containing `c̃`; `X ∩ P^⊥` is the focal geodesic at proper time `π/2`

Target `T-bbs-ads-conjugate` (`roadmap/roadmap.toml`, kind `research`; DEC-213, DEC-214, and
**DEC-273 (a)**, which corrects DEC-266 (c); route `papers/bbs/NOTES-3+1.md` N16 § 1). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.458–468, l.485–487, l.1210–1213 (background prose, no
ledger label). No label is marked.

> The center of ${\mathcal A}_1$ is \textit{the first conjugate point $p^+$ of $p$ in the
> future.} It has the property that any other point in the future of $p$ and conjugate to $p$
> lies in the future of $p^+$. (l.467–468)
>
> The set comprising first conjugate points in the future of points in $c$ is a space-like
> geodesic $c_+$, contained in the chart ${\mathcal A}_1$. Every time-like 2-plane containing
> $c$ contains also $c_+$, and \textit{vice versa.} (l.485–487)

0 `sorry`, standard axioms only; imports the strict `GX.BBS.AdSCoverCausality` and
`GX.BBS.AdSGeodesics`.

## Main declarations

* **The refocusing geodesic** (every `d`). For `z = (θ, y)`, `GX.adsConjDir z = (−sin θ, cos θ, 0)`
  is a unit time-like vector `B₋₁`-orthogonal to `π z` (`GX.adsConjDir_props`), and
  `GX.adsConjCurve z` is the lift through `z` of the time-like geodesic
  `t ↦ cos t · π z + sin t · v`, `t = πs ∈ [0, π]` (`GX.adsCover_adsConjCurve`), its angle
  `θ + arccos(r cos t / ρ(t))` increasing from `θ` to `θ + π` (`GX.adsConj_trig`). **`GX.isCausalCurve_adsConjCurve`**:
  it is a future time-like curve from `z` to `adsNegLift z`; at `t = π/2` it passes over `v`
  (`GX.adsCover_adsConjCurve_half`), the focal point.
* **`z ≪ adsNegLift z`** for `adsCoverCausality`, every `z` (**`GX.adsCoverCausality_lt_adsNegLift`**).
* **Conjugate points.** `GX.adsConjPoints z`: the points other than `z` over `±π z`, where every
  time-like geodesic of `π z` refocuses (`cos π · π z + sin π · v = −π z`); they are exactly
  `(θ + kπ, (−1)ᵏ y)`, `k ≠ 0` (`GX.mem_adsConjPoints_iff`), at `z = p̃₀` the centres of the
  `𝒜_n`, `n ≠ 0` (`GX.mem_adsConjPoints_adsCentre_zero_iff`, AdSCover's reading). **`GX.adsConj_future`**:
  every conjugate point of `z` in a causal future `J⁺_U(z)` is `adsNegLift z` or in its
  chronological future (l.467–468 at every `z`). `GX.IsAdsFirstConj z w` (the first conjugate
  point of `z` in the future, l.467) holds iff `w = adsNegLift z` (**`GX.isAdsFirstConj_iff`**).
* **The conjugate geodesic of record** (DEC-273 (a)). `GX.adsConjGeod c̃ = adsNegLift '' c̃`;
  **`GX.adsConjGeod_eq_firstConj`**: it is the set of first conjugate points in the future of
  points of `c̃` (the printed definition, l.485); **`GX.adsCover_adsConjGeod`**: `π '' c̃₊ = −π '' c̃`,
  so `π '' c̃₊ ⊆ X ∩ P` when `π '' c̃ ⊆ X ∩ P` (`GX.adsConjGeod_subset_kSection`); **`GX.adsConjGeod_subset_adsChart`**:
  `c̃ ⊆ 𝒜_n ⇒ c̃₊ ⊆ 𝒜_{n+1}`; **`GX.adsConjGeod_subset_kSection_iff`**: for every subspace `V`
  (every time-like totally geodesic plane among them), `π⁻¹(X ∩ V)` contains `c̃` iff it contains
  `c̃₊`.
* **The focal geodesic** `X ∩ P^⊥` (AdSGeodesics § 5's `kPerp`, renamed in prose only, DEC-273 (a)).
  At the instance: `X ∩ adsInstPerp ⊆ {x₀ = 0}`, so its lifts lie in no `𝒜_n`
  (`GX.adsInstPerp_not_mem_adsChart`), and the time-like totally geodesic plane `X ∩ {y₂ = 0}`
  contains `c` but not `X ∩ P^⊥` (`GX.adsInstPerp_not_subset_adsInstH1`): `X ∩ P^⊥` has neither
  printed property of `c₊`.
* **Instance** (`GX.adsInst_conjugate`). `c̃ = adsChartInv 0 '' (branch a > 0)` of
  `adsInst_spacelike`'s hyperbola: `c̃ ⊆ 𝒜₀` projects onto the branch `a > 0`, `adsCentre 0 ∈ c̃`;
  `c̃₊ = {w ∈ 𝒜₁ | π w ∈ X ∩ P}` projects onto the branch `a < 0`, and
  `adsNegLift (adsCentre 0) = adsCentre 1`.

## Hypothesis checklist

| BBS | here |
|---|---|
| conjugate points of `p` (l.458–465) | ⚠ reading (AdSCover's, transported to every `z`): the points `≠ z` over `±π z`, where every time-like geodesic of `π z` refocuses; exactly `(θ + kπ, (−1)ᵏ y)`, `k ≠ 0` |
| « the first conjugate point `p⁺` of `p` in the future » (l.467) | ✓ at every `z`: `adsNegLift z`, `z ≪ adsNegLift z`, the only conjugate point every other one in `J⁺(z)` is chronologically after (`isAdsFirstConj_iff`) |
| « any other point in the future of `p` and conjugate to `p` lies in the future of `p⁺` » (l.467–468) | ✓ at every `z`, `J⁺_U` for every open `U`, conclusion `≪_⊤` (`adsConj_future`) |
| « the set comprising first conjugate points in the future of points in `c` … `c₊` » (l.485) | ✓ DEC-273 (a): `adsConjGeod c̃ = adsNegLift '' c̃` = that set (`adsConjGeod_eq_firstConj`) |
| « is a space-like geodesic » (l.485) | ⚠ in the quadric: `π '' c̃₊ = −π '' c̃ ⊆ X ∩ P`, the antipodal branch of the same space-like geodesic; in `ũAdS` the image of `c̃` by the isometry `adsNegLift` (`isGXMorphism_adsNegLift`); in `ũAdS₃` itself: `GX.IsAdsSpacelikeGeod.adsConjGeod` (`GX.BBS.AdSGeneralGeodesic`; SCOPE (a)) |
| « contained in the chart `𝒜₁` » (l.486) | ⚠ normalised: the paper's `𝒜₀ = 𝒜(p)` is centred at a point `p` of `c`; here the charts are the `𝒜_n` of `p̃₀`, and `c̃ ⊆ 𝒜_n ⇒ c̃₊ ⊆ 𝒜_{n+1}`, every `n`; the paper's case is this one up to an isometry of `G₋₁` carrying `p` to `p₀`, given by `GX.adsGeneralGeodesic_printed` (`GX.BBS.AdSGeneralGeodesic`) and not used here (SCOPE (d)); some space-like geodesics, e.g. the lifts of `X ∩ adsInstPerp`, lie in no `𝒜_n` of `p̃₀` |
| « Every time-like 2-plane containing `c` contains also `c₊`, and vice versa » (l.486–487) | ✓ for every subspace `V`, time-like or not: `c̃ ⊆ π⁻¹(X ∩ V) ↔ c̃₊ ⊆ π⁻¹(X ∩ V)`; a plane of `ũAdS` read as the full preimage `π⁻¹(X ∩ V)` (SCOPE (b)) |
| `c₊` a component of `Q₁ ∩ Q₂` (l.1210–1213) | ✗ not here; `GX.AdSBTZData.P₁_spec` (`GX.BBS.AdSGeneralGeodesic`) |

## SCOPE (disclosed)

* **(a) Geodesics of `ũAdS`.** Only the geodesics of the quadric are used here (DEC-263 (b),
  `IsKGeodesic`; the space-like geodesics of `ũAdS₃` are `GX.IsAdsSpacelikeGeod`,
  `GX.BBS.AdSGeneralGeodesic`); « `c₊` is a space-like geodesic » is proved as « `π '' c̃₊` lies in the same
  space-like geodesic `X ∩ P` as `π '' c̃` » and « `c̃₊` is the image of `c̃` by the isometry
  `adsNegLift` ».
* **(b) Planes of `ũAdS`.** A totally geodesic plane of `ũAdS` is read as `π⁻¹(X ∩ V)`; its
  connectedness (true for time-like `V`, a cover of `AdS₂`) is not proved and not used.
* **(c) `d`.** The curve and the conjugate points are at every `d`; the Causality statements at
  `d = 2` (`adsCoverCausality`).
* **(d) The chart normalisation.** `adsConjGeod_subset_adsChart` is stated for the charts `𝒜_n` of
  `p̃₀`, not for the chart `𝒜(p)` centred at a point of `c`. An isometry carrying `(p̃₀, c̃)` to `(p, c)`, for every
  space-like geodesic `c` and `p ∈ c`, is `GX.adsGeneralGeodesic_printed` (`GX.BBS.AdSGeneralGeodesic`); the
  inclusion for `𝒜(p)` is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology Real

namespace GX

open AdSCover

variable {d : ℕ}

/-! ## 1. The refocusing geodesic from `z` to `adsNegLift z` -/

/-- **The time-like direction at `π z`**: `(−sin θ, cos θ, 0)`, the rotation direction. -/
def adsConjDir (z : AdSCover d) : KAmb d := (-Real.sin z.angle, (Real.cos z.angle, 0))

/-- **The lifted refocusing geodesic**: `s ↦ (θ + arccos(r cos πs / ρ), cos πs · y)`, with
`r = adsRad y`, `ρ = adsRad (cos πs · y)`. -/
def adsConjCurve (z : AdSCover d) (s : ℝ) : AdSCover d :=
  mk (z.angle + Real.arccos (adsRad z.space * Real.cos (π * s) /
    adsRad (Real.cos (π * s) • z.space))) (Real.cos (π * s) • z.space)

/-- `v = adsConjDir z` is unit time-like (`F₋₁(v) = 1`) and `B₋₁`-orthogonal to `π z`. -/
theorem adsConjDir_props (z : AdSCover d) :
    kForm (-1) (adsConjDir z) = 1 ∧ kPolar (-1) (adsCover z : KAmb d) (adsConjDir z) = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [kForm, adsConjDir, Causal.Flat.minkQ, norm_zero]
    nlinarith [Real.sin_sq_add_cos_sq z.angle]
  · simp only [kPolar, adsConjDir, coe_adsCover, adsCoverMap, Causal.Flat.minkB, inner_zero_right]
    ring

/-- The trigonometry of the lift: with `ρ² = r²c² + σ²`, `σ ≥ 0`, the angle `arccos(rc/ρ)`. -/
theorem adsConj_trig (θ : ℝ) {r ρ c σ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ^ 2 = r ^ 2 * c ^ 2 + σ ^ 2)
    (hσ : 0 ≤ σ) :
    ρ * Real.cos (θ + Real.arccos (r * c / ρ)) = c * (r * Real.cos θ) + σ * -Real.sin θ ∧
      ρ * Real.sin (θ + Real.arccos (r * c / ρ)) = c * (r * Real.sin θ) + σ * Real.cos θ := by
  have hX1 : -1 ≤ r * c / ρ := by
    rw [le_div_iff₀ hρ]; nlinarith [sq_nonneg (r * c + ρ), sq_nonneg σ]
  have hX2 : r * c / ρ ≤ 1 := by
    rw [div_le_iff₀ hρ]; nlinarith [sq_nonneg (r * c - ρ), sq_nonneg σ]
  have hcos : Real.cos (Real.arccos (r * c / ρ)) = r * c / ρ := Real.cos_arccos hX1 hX2
  have hsin : Real.sin (Real.arccos (r * c / ρ)) = σ / ρ := by
    rw [Real.sin_arccos]
    have : 1 - (r * c / ρ) ^ 2 = (σ / ρ) ^ 2 := by
      field_simp; linear_combination hρ2
    rw [this, Real.sqrt_sq (div_nonneg hσ hρ.le)]
  rw [Real.cos_add, Real.sin_add, hcos, hsin]
  have := hρ.ne'
  constructor
  · field_simp; ring
  · field_simp

/-- **The curve lies over the geodesic** `cos t · π z + sin t · v`, `t = πs`, for `s ∈ [0, 1]`. -/
theorem adsCover_adsConjCurve (z : AdSCover d) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (adsCover (adsConjCurve z s) : KAmb d) =
      Real.cos (π * s) • (adsCover z : KAmb d) + Real.sin (π * s) • adsConjDir z := by
  have hsn : 0 ≤ Real.sin (π * s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos, hs.1]) (by nlinarith [pi_pos, hs.2])
  have hρ2 : adsRad (Real.cos (π * s) • z.space) ^ 2 =
      adsRad z.space ^ 2 * Real.cos (π * s) ^ 2 + Real.sin (π * s) ^ 2 := by
    have h1 := adsRad_sq (Real.cos (π * s) • z.space)
    have h2 := adsRad_sq z.space
    have h3 := Real.sin_sq_add_cos_sq (π * s)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
    rw [h1, h2]; linear_combination (-1 : ℝ) * h3
  obtain ⟨e1, e2⟩ := adsConj_trig z.angle (adsRad_pos (Real.cos (π * s) • z.space)) hρ2 hsn
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show adsRad (Real.cos (π * s) • z.space) * Real.cos (z.angle + Real.arccos
      (adsRad z.space * Real.cos (π * s) / adsRad (Real.cos (π * s) • z.space))) = _
    rw [e1]; simp [adsConjDir, adsCoverMap]
  · show adsRad (Real.cos (π * s) • z.space) * Real.sin (z.angle + Real.arccos
      (adsRad z.space * Real.cos (π * s) / adsRad (Real.cos (π * s) • z.space))) = _
    rw [e2]; simp [adsConjDir, adsCoverMap]
  · show Real.cos (π * s) • z.space = _
    simp [adsConjDir, adsCoverMap]

/-- **It is a future time-like curve from `z` to `adsNegLift z`.** -/
theorem isCausalCurve_adsConjCurve (z : AdSCover d) :
    AdSCover.IsCausalCurve (KLt (-1)) (adsConjCurve z) ∧ adsConjCurve z 0 = z ∧
      adsConjCurve z 1 = adsNegLift z := by
  have hp : kForm (-1) (adsCover z : KAmb d) = 1 := (adsCover z).2
  obtain ⟨hv, hpv⟩ := adsConjDir_props z
  refine ⟨⟨Continuous.continuousOn ?_, fun s _ => ⟨1 / 2, by norm_num,
    fun s₁ hs₁ s₂ hs₂ h12 => ?_⟩⟩, ?_, ?_⟩
  · unfold adsConjCurve
    refine continuous_mk.comp (Continuous.prodMk ?_ ?_)
    · refine continuous_const.add (Real.continuous_arccos.comp ?_)
      exact Continuous.div (by fun_prop) (continuous_adsRad.comp (by fun_prop))
        (fun _ => (adsRad_pos _).ne')
    · fun_prop
  · rw [klt_neg_one_iff (adsCover _).2 (adsCover _).2, adsCover_adsConjCurve z hs₁.2,
      adsCover_adsConjCurve z hs₂.2]
    have hP : kPolar (-1) (Real.cos (π * s₁) • (adsCover z : KAmb d) + Real.sin (π * s₁) • adsConjDir z)
        (Real.cos (π * s₂) • (adsCover z : KAmb d) + Real.sin (π * s₂) • adsConjDir z) =
        Real.cos (π * s₂ - π * s₁) := by
      rw [kPolar_lin_left, kPolar_lin_right, kPolar_lin_right, kPolar_self, kPolar_self, hp, hv,
        hpv, kPolar_comm, hpv, Real.cos_sub]
      ring
    have hT : adsTime (Real.cos (π * s₁) • (adsCover z : KAmb d) + Real.sin (π * s₁) • adsConjDir z)
        (Real.cos (π * s₂) • (adsCover z : KAmb d) + Real.sin (π * s₂) • adsConjDir z) =
        adsRad z.space * Real.sin (π * s₂ - π * s₁) := by
      simp only [adsTime, coe_adsCover, adsCoverMap, adsConjDir, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.sin_sub]
      linear_combination (adsRad z.space * (Real.cos (π * s₁) * Real.sin (π * s₂) -
        Real.sin (π * s₁) * Real.cos (π * s₂))) * Real.sin_sq_add_cos_sq z.angle
    rw [hP, hT]
    have hpi := pi_pos
    have h0 : 0 < π * s₂ - π * s₁ := by nlinarith
    have h1 : π * s₂ - π * s₁ < π := by nlinarith [hs₁.1.1, hs₂.1.2]
    refine ⟨?_, ?_, mul_pos (adsRad_pos _) (Real.sin_pos_of_pos_of_lt_pi h0 h1)⟩
    · rw [← Real.cos_pi]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl h1
    · rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1.le h0
  · refine ext_iff'.2 ⟨?_, ?_⟩
    · simp only [adsConjCurve, angle_mk, mul_zero, Real.cos_zero, one_smul, mul_one,
        div_self (adsRad_pos _).ne', Real.arccos_one, add_zero]
    · simp [adsConjCurve]
  · refine ext_iff'.2 ⟨?_, ?_⟩
    · simp only [adsConjCurve, adsNegLift, angle_mk, mul_one, Real.cos_pi, neg_one_smul,
        adsRad_neg, mul_neg, neg_div, div_self (adsRad_pos _).ne', Real.arccos_neg_one]
    · simp [adsConjCurve, adsNegLift]

/-- **At proper time `π/2` it passes over the focal point `v`.** -/
theorem adsCover_adsConjCurve_half (z : AdSCover d) :
    (adsCover (adsConjCurve z (1 / 2)) : KAmb d) = adsConjDir z := by
  rw [adsCover_adsConjCurve z ⟨by norm_num, by norm_num⟩,
    show π * (1 / 2) = π / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- **`z ≪ adsNegLift z`** in `ũAdS₃`, for every `z`. -/
theorem adsCoverCausality_lt_adsNegLift (z : AdSCover 2) :
    adsCoverCausality.lt ⊤ z (adsNegLift z) := by
  obtain ⟨hγ, h0, h1⟩ := isCausalCurve_adsConjCurve z
  rw [adsCoverCausality_lt_iff]
  exact Relation.TransGen.single ⟨_, hγ, fun _ _ => trivial, h0, h1⟩

/-! ## 2. Conjugate points -/

/-- **The conjugate points of `z`**: the points other than `z` over `±π z` (every time-like
geodesic `cos t · π z + sin t · v` of `π z` passes through `−π z` at `t = π` and `π z` at `2π`). -/
def adsConjPoints (z : AdSCover d) : Set (AdSCover d) :=
  {w | w ≠ z ∧ ((adsCover w : KAmb d) = adsCover z ∨
    (adsCover w : KAmb d) = -(adsCover z : KAmb d))}

/-- **They are `(θ + kπ, (−1)ᵏ y)`, `k ≠ 0`.** -/
theorem mem_adsConjPoints_iff {z w : AdSCover d} :
    w ∈ adsConjPoints z ↔
      ∃ k : ℤ, k ≠ 0 ∧ w = mk (z.angle + k * π) (((-1 : ℝ) ^ k) • z.space) := by
  have hpi := pi_pos
  have hcoe : ∀ a b : AdSCover d, (adsCover a : KAmb d) = adsCover b ↔ adsCover a = adsCover b :=
    fun a b => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hev : ∀ n : ℤ, (-1 : ℝ) ^ (2 * n) = 1 := fun n => by rw [zpow_mul]; norm_num
  constructor
  · rintro ⟨hne, h | h⟩
    · obtain ⟨hy, n, hn⟩ := adsCover_eq_iff.1 ((hcoe _ _).1 h).symm
      refine ⟨2 * n, fun h0 => hne ?_, ext_iff'.2 ⟨?_, ?_⟩⟩
      · have : n = 0 := by omega
        subst this
        exact ext_iff'.2 ⟨by simpa using hn, hy.symm⟩
      · simp only [angle_mk, hn]; push_cast; ring
      · simp [hev, hy]
    · rw [← adsCover_adsNegLift] at h
      obtain ⟨hy, n, hn⟩ := adsCover_eq_iff.1 ((hcoe _ _).1 h).symm
      refine ⟨2 * n + 1, by omega, ext_iff'.2 ⟨?_, ?_⟩⟩
      · simp only [angle_mk, hn, adsNegLift]; push_cast; ring
      · simp only [space_mk, ← hy, adsNegLift]
        rw [zpow_add_one₀ (by norm_num), hev]
        simp
  · rintro ⟨k, hk, rfl⟩
    refine ⟨fun h => hk ?_, ?_⟩
    · have := congrArg angle h
      simp only [angle_mk] at this
      have : (k : ℝ) * π = 0 := by linarith
      exact_mod_cast (mul_eq_zero.1 this).resolve_right hpi.ne'
    obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' k
    · left
      refine (hcoe _ _).2 (adsCover_eq_iff.2 ⟨?_, n, ?_⟩).symm
      · simp [hev]
      · simp only [angle_mk]; push_cast; ring
    · right
      rw [← adsCover_adsNegLift]
      refine (hcoe _ _).2 (adsCover_eq_iff.2 ⟨?_, n, ?_⟩).symm
      · simp only [space_mk, adsNegLift]
        rw [zpow_add_one₀ (by norm_num), hev]
        simp
      · simp only [angle_mk, adsNegLift]; push_cast; ring

/-- **At `p̃₀` they are the centres of the `𝒜_n`, `n ≠ 0`** (AdSCover's conjugate points). -/
theorem mem_adsConjPoints_adsCentre_zero_iff {w : AdSCover d} :
    w ∈ adsConjPoints (adsCentre 0) ↔ ∃ n : ℤ, n ≠ 0 ∧ w = adsCentre n := by
  rw [mem_adsConjPoints_iff]
  simp [adsCentre]

theorem adsNegLift_mem_adsConjPoints (z : AdSCover d) : adsNegLift z ∈ adsConjPoints z := by
  refine mem_adsConjPoints_iff.2 ⟨1, one_ne_zero, ?_⟩
  simp [adsNegLift]

/-- **Every conjugate point of `z` in its causal future is `adsNegLift z` or chronologically after
it** (l.467–468, at every `z`, `J⁺_U` for every open `U`). -/
theorem adsConj_future {z w : AdSCover 2} {U : TopologicalSpace.Opens (AdSCover 2)}
    (hw : w ∈ adsConjPoints z) (hzw : adsCoverCausality.le U z w) :
    w = adsNegLift z ∨ adsCoverCausality.lt ⊤ (adsNegLift z) w := by
  obtain ⟨k, hk, rfl⟩ := mem_adsConjPoints_iff.1 hw
  have hpi := pi_pos
  have hle := angle_le_of_adsCoverCausality_le hzw
  simp only [angle_mk] at hle
  have hk0 : 0 ≤ k := by
    have : (0 : ℝ) ≤ k := by nlinarith
    exact_mod_cast this
  set pts : ℤ → AdSCover 2 := fun m => mk (z.angle + m * π) (((-1 : ℝ) ^ m) • z.space)
  have hstep : ∀ m, adsNegLift (pts m) = pts (m + 1) := fun m => by
    refine ext_iff'.2 ⟨?_, ?_⟩
    · simp only [pts, adsNegLift, angle_mk]; push_cast; ring
    · simp only [pts, adsNegLift, space_mk]
      rw [zpow_add_one₀ (by norm_num)]
      simp
  have h1 : pts 1 = adsNegLift z := by simp [pts, adsNegLift]
  have hchain : ∀ j : ℕ, adsCoverCausality.lt ⊤ (pts 1) (pts (j + 2)) := by
    intro j
    induction j with
    | zero =>
      have := hstep 1
      norm_num at this
      rw [Nat.cast_zero, zero_add, ← this]
      exact adsCoverCausality_lt_adsNegLift _
    | succ j ih =>
      have := hstep (j + 2)
      rw [show ((j + 1 : ℕ) : ℤ) + 2 = (j : ℤ) + 2 + 1 by push_cast; ring, ← this]
      exact adsCoverCausality.lt_trans ih (adsCoverCausality_lt_adsNegLift _)
  rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk2
  · exact Or.inl h1
  right
  show adsCoverCausality.lt ⊤ (adsNegLift z) (pts k)
  rw [← h1]
  have := hchain (k - 2).toNat
  rwa [show ((k - 2).toNat : ℤ) + 2 = k by omega] at this

/-- **`w` is the first conjugate point of `z` in the future** (l.467): a conjugate point in the
chronological future of `z` which every other conjugate point of `z` in a causal future of `z`
lies chronologically after. -/
def IsAdsFirstConj (z w : AdSCover 2) : Prop :=
  w ∈ adsConjPoints z ∧ adsCoverCausality.lt ⊤ z w ∧
    ∀ w' ∈ adsConjPoints z, ∀ U : TopologicalSpace.Opens (AdSCover 2),
      adsCoverCausality.le U z w' → w' = w ∨ adsCoverCausality.lt ⊤ w w'

/-- **The first conjugate point of `z` in the future is `adsNegLift z`**, for every `z`. -/
theorem isAdsFirstConj_iff {z w : AdSCover 2} : IsAdsFirstConj z w ↔ w = adsNegLift z := by
  constructor
  · rintro ⟨hw, hlt, hall⟩
    rcases adsConj_future hw (adsCoverCausality.le_of_lt hlt) with h | h
    · exact h
    rcases hall _ (adsNegLift_mem_adsConjPoints z) ⊤
        (adsCoverCausality.le_of_lt (adsCoverCausality_lt_adsNegLift z)) with h' | h'
    · exact h'.symm
    · exact absurd ((angle_lt_of_adsCoverCausality_lt h).trans
        (angle_lt_of_adsCoverCausality_lt h')) (lt_irrefl _)
  · rintro rfl
    exact ⟨adsNegLift_mem_adsConjPoints z, adsCoverCausality_lt_adsNegLift z,
      fun w' hw' U h => adsConj_future hw' h⟩

/-! ## 3. The conjugate geodesic of record (DEC-273 (a)) -/

/-- **The conjugate geodesic** `c̃₊ = adsNegLift '' c̃` of a set `c̃ ⊆ ũAdS`. -/
def adsConjGeod (c : Set (AdSCover d)) : Set (AdSCover d) := adsNegLift '' c

/-- **`c̃₊` is the set of first conjugate points in the future of points of `c̃`** (l.485). -/
theorem adsConjGeod_eq_firstConj (c : Set (AdSCover 2)) :
    adsConjGeod c = {w | ∃ z ∈ c, IsAdsFirstConj z w} := by
  ext w
  simp only [adsConjGeod, mem_image, mem_setOf_eq, isAdsFirstConj_iff]
  exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩⟩

/-- **`π '' c̃₊ = −(π '' c̃)`**: the antipodal set. -/
theorem adsCover_adsConjGeod (c : Set (AdSCover d)) :
    (fun w => (adsCover w : KAmb d)) '' adsConjGeod c = -((fun w => (adsCover w : KAmb d)) '' c) := by
  ext q
  simp only [adsConjGeod, mem_image, Set.mem_neg, exists_exists_and_eq_and, adsCover_adsNegLift]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, by simp⟩
  · rintro ⟨z, hz, h⟩; exact ⟨z, hz, by rw [h, neg_neg]⟩

/-- **`π '' c̃₊ ⊆ X ∩ P` when `π '' c̃ ⊆ X ∩ P`** (`P` any subspace; for a 2-plane, the same
geodesic). -/
theorem adsConjGeod_subset_kSection {c : Set (AdSCover d)} {P : Submodule ℝ (KAmb d)}
    (hc : ∀ z ∈ c, (adsCover z : KAmb d) ∈ kSection (-1) P) :
    ∀ w ∈ adsConjGeod c, (adsCover w : KAmb d) ∈ kSection (-1) P := by
  rintro _ ⟨z, hz, rfl⟩
  rw [adsCover_adsNegLift]
  exact neg_mem_kSection (hc z hz)

/-- **`c̃ ⊆ 𝒜_n ⇒ c̃₊ ⊆ 𝒜_{n+1}`** (l.486 at `n = 0`). -/
theorem adsConjGeod_subset_adsChart {c : Set (AdSCover d)} {n : ℤ} (hc : c ⊆ adsChart n) :
    adsConjGeod c ⊆ adsChart (n + 1) := by
  rintro _ ⟨z, hz, rfl⟩
  exact (adsNegLift_mem_adsChart_iff n z).2 (hc hz)

/-- **Every plane section through `c̃` contains `c̃₊`, and vice versa** (l.486–487; for every
subspace `V`, the time-like totally geodesic planes among them). -/
theorem adsConjGeod_subset_kSection_iff (c : Set (AdSCover d)) (V : Submodule ℝ (KAmb d)) :
    (∀ z ∈ c, (adsCover z : KAmb d) ∈ kSection (-1) V) ↔
      ∀ w ∈ adsConjGeod c, (adsCover w : KAmb d) ∈ kSection (-1) V := by
  refine ⟨adsConjGeod_subset_kSection, fun h z hz => ?_⟩
  have := neg_mem_kSection (h _ ⟨z, hz, rfl⟩)
  rwa [adsCover_adsNegLift, neg_neg] at this

/-! ## 4. The focal geodesic `X ∩ P^⊥` at the instance -/

/-- **`X ∩ P^⊥` lies on `{x₀ = 0}`, so its lifts lie in no `𝒜_n`.** -/
theorem adsInstPerp_not_mem_adsChart :
    kSection (-1) adsInstPerp ⊆ {q | q.1 = 0} ∧
      ∀ z : AdSCover 2, (adsCover z : KAmb 2) ∈ kSection (-1) adsInstPerp → z ∉ ⋃ n, adsChart n := by
  have hS := adsInst_spacelike.2.2.2.2.1
  have h1 : kSection (-1) adsInstPerp ⊆ {q | q.1 = 0} := by
    rw [hS]; rintro _ ⟨t, s, rfl, -⟩; rfl
  exact ⟨h1, fun z hz => (not_mem_iUnion_adsChart_iff z).2 (h1 hz)⟩

/-- **A time-like totally geodesic plane through `c` not containing `X ∩ P^⊥`**: `X ∩ {y₂ = 0}`. -/
theorem adsInstPerp_not_subset_adsInstH1 :
    IsKTotGeodPlane (-1) (kSection (-1) adsInstH1) ∧ IsKTimelikeTGPlane (-1) adsInstH1 ∧
      adsInstP ≤ adsInstH1 ∧ ¬ kSection (-1) adsInstPerp ⊆ kSection (-1) adsInstH1 := by
  have hmem : ∀ v : KAmb 2, v ∈ adsInstH1 ↔ v.2.2 1 = 0 := fun v => by simp [adsInstH1]
  refine ⟨adsInst_timelikeTG.1, adsInst_timelikeTG.2, ?_, fun h => ?_⟩
  · exact span_pair_le ((hmem _).2 (by simp [kBase])) ((hmem _).2 (by simp [eSp]))
  · have hq : ((0 : ℝ), ((5 / 4 : ℝ), (3 / 4 : ℝ) • eSp 1)) ∈ kSection (-1) adsInstPerp := by
      rw [adsInst_spacelike.2.2.2.2.1]
      exact ⟨5 / 4, 3 / 4, rfl, by norm_num⟩
    have := (hmem _).1 (h hq).2
    simp [eSp] at this

/-- **The focal point of `p̃₀` along the rotation direction** is `(0, (1, 0)) ∈ X ∩ P^⊥`. -/
theorem adsConjDir_adsCentre_zero :
    adsConjDir (adsCentre (d := 2) 0) = ((0 : ℝ), ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) ∧
      adsConjDir (adsCentre (d := 2) 0) ∈ kSection (-1) adsInstPerp := by
  have h : adsConjDir (adsCentre (d := 2) 0) =
      ((0 : ℝ), ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) := by
    simp [adsConjDir, adsCentre]
  exact ⟨h, h ▸ adsInst_spacelike.2.2.2.2.2.2.1⟩

/-! ## 5. Instance -/

/-- The lift in `𝒜₀` of the branch `a > 0` of `c = X ∩ span(p₀, (0, (0, e₁)))`. -/
def adsInstLift : Set (AdSCover 2) :=
  {z | z ∈ adsChart 0 ∧ (adsCover z : KAmb 2) ∈ kSection (-1) adsInstP}

/-- **The instance**: `c̃ ⊆ 𝒜₀` lies over the branch `a > 0` and onto it, through `p̃₀`;
`c̃₊ ⊆ 𝒜₁` is the lift in `𝒜₁` of `X ∩ P`, over the branch `a < 0` and onto it;
`adsNegLift (adsCentre 0) = adsCentre 1`. -/
theorem adsInst_conjugate :
    (fun z => (adsCover z : KAmb 2)) '' adsInstLift =
        {q | ∃ a b : ℝ, q = (a, ((0 : ℝ), b • eSp 0)) ∧ a ^ 2 - b ^ 2 = 1 ∧ 0 < a} ∧
      adsCentre 0 ∈ adsInstLift ∧
      adsConjGeod adsInstLift =
        {w | w ∈ adsChart 1 ∧ (adsCover w : KAmb 2) ∈ kSection (-1) adsInstP} ∧
      (fun w => (adsCover w : KAmb 2)) '' adsConjGeod adsInstLift =
        {q | ∃ a b : ℝ, q = (a, ((0 : ℝ), b • eSp 0)) ∧ a ^ 2 - b ^ 2 = 1 ∧ a < 0} ∧
      adsNegLift (adsCentre (d := 2) 0) = adsCentre 1 := by
  have hS := adsInst_spacelike.2.2.1
  have hlift : (fun z => (adsCover z : KAmb 2)) '' adsInstLift =
      {q | ∃ a b : ℝ, q = (a, ((0 : ℝ), b • eSp 0)) ∧ a ^ 2 - b ^ 2 = 1 ∧ 0 < a} := by
    ext q
    constructor
    · rintro ⟨z, ⟨hz0, hzP⟩, rfl⟩
      rw [hS] at hzP
      obtain ⟨a, b, hq, hab⟩ := hzP
      have hpos := mem_kAffineHalf_adsCover hz0
      simp only [kAffineHalf, mem_setOf_eq, zpow_zero, one_mul] at hpos
      refine ⟨a, b, hq, hab, ?_⟩
      have : (adsCover z : KAmb 2).1 = a := by rw [hq]
      linarith
    · rintro ⟨a, b, rfl, hab, ha⟩
      have hqP : ((a, ((0 : ℝ), b • eSp 0)) : KAmb 2) ∈ kSection (-1) adsInstP := by
        rw [hS]; exact ⟨a, b, rfl, hab⟩
      set qq : kModel (-1) 2 := ⟨_, hqP.1⟩
      have hqq : qq ∈ kAffineHalf 0 := by
        show 0 < (-1 : ℝ) ^ (0 : ℤ) * a
        simpa using ha
      refine ⟨adsChartInv 0 qq, ⟨adsChartInv_mem 0 qq, ?_⟩, ?_⟩
      · rw [adsCover_adsChartInv hqq]; exact hqP
      · simp only; rw [adsCover_adsChartInv hqq]
  have hgeod : adsConjGeod adsInstLift =
      {w | w ∈ adsChart 1 ∧ (adsCover w : KAmb 2) ∈ kSection (-1) adsInstP} := by
    ext w
    constructor
    · rintro hw
      refine ⟨?_, adsConjGeod_subset_kSection (fun z hz => hz.2) w hw⟩
      simpa using adsConjGeod_subset_adsChart (n := 0) (fun z hz => hz.1) hw
    · rintro ⟨hw1, hwP⟩
      have he : adsNegLift (mk (w.angle - π) (-w.space)) = w :=
        ext_iff'.2 ⟨by simp [adsNegLift], by simp [adsNegLift]⟩
      refine ⟨mk (w.angle - π) (-w.space), ⟨?_, ?_⟩, he⟩
      · exact (adsNegLift_mem_adsChart_iff 0 _).1 (by rw [he]; simpa using hw1)
      · have := neg_mem_kSection hwP
        rwa [← he, adsCover_adsNegLift, neg_neg] at this
  refine ⟨hlift, ⟨adsCentre_mem 0, ?_⟩, hgeod, ?_, ?_⟩
  · rw [adsCover_adsCentre]
    simpa using adsInst_spacelike.2.2.2.2.2.1
  · rw [adsCover_adsConjGeod, hlift]
    ext q
    simp only [Set.mem_neg, mem_setOf_eq]
    constructor
    · rintro ⟨a, b, hq, hab, ha⟩
      refine ⟨-a, -b, ?_, by linear_combination hab, by linarith⟩
      rw [← neg_neg q, hq]
      simp [neg_smul]
    · rintro ⟨a, b, rfl, hab, ha⟩
      refine ⟨-a, -b, ?_, by linear_combination hab, by linarith⟩
      simp [neg_smul]
  · exact ext_iff'.2 ⟨by simp [adsNegLift, adsCentre], by simp [adsNegLift, adsCentre]⟩

end GX
