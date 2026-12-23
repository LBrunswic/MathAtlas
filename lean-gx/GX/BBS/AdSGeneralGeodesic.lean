import GX.BBS.AdSBTZSpace
import GX.BBS.HSTorusSwap

/-!
# The general data of the tachyon and of the BTZ space (BBS § 3.7): every space-like geodesic `c` of `ũAdS₃`, every isometry `γ₀ ≠ id` fixing `c` pointwise and every time-like plane through `c` are the image, by one isometry of `ũAdS₃`, of the data of record `(adsInstLift, adsBTZGamma ζ, P(φ₁))` with one `ζ > 0`

Target `T-bbs-ads-general-geodesic` (`roadmap/roadmap.toml`, kind `research`, no ledger label of its own;
route `papers/bbs/NOTES-3+1.md` N63 § 5; DEC-263 (b), DEC-273 (a), DEC-275 (b), DEC-280 (a), DEC-315).
Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.1195–1223 and l.1370–1372, the data of
`bbsrem:open_domain_intersection_future` (l.1379–1390). No label is marked. 0 `sorry`, standard axioms only.
It lifts the normalisation of DEC-275 (b), « up to an isometry the library does not provide ».

> Consider a space-like geodesic $c$  in $\uAdS_3$, and two time-like totally geodesic planes $Q_1$,
> $Q_2$ containing $c$. (l.1195–1196)
>
> The union $c \cup c_+ \cup P_1 \cup P_2$ disconnects $\uAdS_3$. One of these components, denoted $W$, is
> contained in the future of $c$ and the past of $c_+$. (l.1216–1219)
>
> Consider the same data $(c, c_{+}, P_{1}, P_{2})$ […] but now remove $D$, and glue the boundaries
> $P_{1}$, $P_{2}$ of $W$ by a hyperbolic element $\gamma_{0}$ fixing every point in $c$. (l.1370–1372)

## Main declarations

* **Isometries.** `GX.IsAdsLift g φ`: the homeomorphism `φ` of `ũAdS₃` lifts `g ∈ G₋₁ = kGroup (−1) 2`
  (`det = 1`, time orientation preserved). It is an isomorphism of `adsCoverStructure`
  (`GX.IsAdsLift.isIso`), preserves `≪_U` and `≤_U` (`GX.IsAdsLift.lt_iff`, `le_iff`), the first conjugate point
  in the future (`GX.IsAdsLift.isAdsFirstConj`), hence commutes with `adsNegLift`
  (**`GX.IsAdsLift.adsNegLift_comm`**), so `φ(c₊) = φ(c)₊` (`GX.IsAdsLift.image_adsConjGeod`).
* **Transitivity.** `G₋₁` is transitive on the pairs `(p, v)`, `p ∈ X₋₁`, `v` a unit space-like tangent
  vector at `p` (**`GX.exists_kGroup_frame`**).
* **(1) The geodesics.** `GX.IsAdsSpacelikeGeod c`: `c` is a component of `π⁻¹(X₋₁ ∩ P)`, `P` a space-like
  2-plane; equivalently the range of a continuous lift of a whole unit-speed geodesic
  `s ↦ cosh s · p + sinh s · v` (**`GX.isAdsSpacelikeGeod_iff_exists_curve`**), equivalently the image of
  `adsInstLift` by an isometry (**`GX.isAdsSpacelikeGeod_iff_exists_lift`**). The statement of the target:
  **`GX.adsGeneralGeodesic_printed`**.
* **(2) `γ₀`.** An element of `G₋₁` fixing `p₀` and `e₁` is an `adsBTZGamma ζ` (`GX.exists_adsBTZGamma_of_fix`); every
  `γ ≠ 1` fixing `X₋₁ ∩ P` pointwise is `g γ_ζ g⁻¹` for one `ζ > 0`, `g` as in (1)
  (**`GX.exists_conj_adsBTZGamma`**).
* **(3) The data.** `GX.AdSBTZData`: `c`, `Q₁` and `γ₀`; from them `c₊`, `E`, `P₁ = E ∩ Q₁`, `Q₂ = γ₀ Q₁`,
  `P₂ = E ∩ Q₂ = γ₀ P₁`, the cut, `W`, `D` (`AdSBTZData.other`), the space `ℬ` (`AdSBTZData.Space`, DEC-315).
  `W` is the only component of the complement of the cut contained in `E`
  (`GX.AdSBTZData.isComponent_W_iff`), `D` the only other one, containing `I⁺(c₊) ∪ I⁻(c)`
  (`…isComponent_other`); `c`, `c₊` are components of `Q₁ ∩ Q₂`, `P₁` is a component of `Q₁ ∖ Q₂` and
  `P̄₁ = P₁ ∪ c ∪ c₊` (`…P₁_spec`). For two distinct time-like planes `V₁`, `V₂` through `c` there is exactly one
  datum with `Q₁ = V₁`, `Q₂ = V₂` (**`GX.existsUnique_adsBTZData`**): `γ₀` is determined by `(c, Q₁, Q₂)`.
* **The transport, for consumers.** `GX.AdSBTZData.Normal φ₁ ζ`: an isometry `φ` carrying the data of record
  `(φ₁, ζ)`, `ζ > 0`, to the datum; one exists for one `ζ` and every `φ₁` (**`GX.AdSBTZData.exists_normal`**,
  `…normal_zeta_unique`). `φ` carries every object of record to the general one (`Normal.image_…`),
  intertwines `adsBTZMap ζ` and `γ₀` on `E ∪ c ∪ c₊` (`Normal.γ₀_apply`), and induces a homeomorphism
  **`GX.AdSBTZData.Normal.spaceHomeo`** `: AdSBTZSpace φ₁ ζ ≃ₜ ℬ`, `[p] ↦ [φ p]`, carrying the lines to the lines.
  All of it in one theorem: **`GX.adsGeneralData_printed`**.
* **`ζ < 0` and the orientation of `c`.** `γ_{−ζ} = ρ γ_ζ ρ⁻¹`, `ρ` the half-turn `(x₀, t, y) ↦ (x₀, t, −y)`
  (`GX.adsBTZGamma_neg_conj`). An isometry preserving `c̃` either preserves its orientation and commutes with
  every `γ_ζ`, or reverses it and conjugates `γ_ζ` to `γ_{−ζ}` (**`GX.IsAdsLift.preserves_adsInstLift`**). So `φ` in (3)
  keeps `c` and `c₊`, past and future, and the orientation of `ũAdS₃`, but the orientation of `c` that it
  induces is not free: it is the one for which `γ₀` increases the rapidity. The lift of `ρ`
  exchanges the light-like planes `H₁`, `H₋₁` through `c̃` (**`GX.exists_isAdsLift_adsRhoGamma`**).
* **The indexation of l.1201–1207.** `GX.adsIndexation_sign` computes, at `p₀`, two orientation determinants of the
  normal plane of `c̃` directed by `ε e₁`; both change sign with `ε`. It follows (argued, SCOPE (d)) that the
  light-like plane through which a counterclockwise loop enters the future of `c̃` is `H₁` for one orientation of
  `c̃` and `H₋₁` for the other: reversing `c` exchanges the indices 1 and 2. This exchange does not change the
  construction: `(c, Q₂, γ₀⁻¹)` has the same `c₊`, `E`, cut, `W`, `D` and the same pairs `p ∼ γ₀ p`
  (**`GX.AdSBTZData.swap_spec`**).
* **Instances.** The geodesic `{(0, b e₂)}` over `span(p₀, (0, (0, e₂)))`, with `γ` the boost of `(t, y₁)`, `ζ = 1`
  (`GX.adsGeneralGeodesic_instance`, **`GX.adsGeneralData_instance_e2`**); `adsBTZGamma (−1)` at the geodesic of record,
  with `P₂ = P(−1)`, `W = W(−1, 1)`, `ζ = 1` (**`GX.adsGeneralData_instance_neg`**).

## Hypothesis checklist

| BBS | here |
|---|---|
| « a space-like geodesic `c` in `ũAdS₃` » (l.1195) | ✓ every one: `IsAdsSpacelikeGeod` (DEC-263 (b), geodesics are plane sections, l.414); equivalent to the ranges of the lifted unit-speed geodesics defined on the whole of `ℝ` |
| « two time-like totally geodesic planes `Q₁`, `Q₂` containing `c` » (l.1195–1196) | ✓ `π⁻¹(X₋₁ ∩ Q_i)`, `finrank Q_i = 3`, `IsKTimelikeTGPlane`, distinct (`existsUnique_adsBTZData`, `P₁_spec`) |
| `L₁`, `L₂` (l.1197–1198) | ✓ the two light-like totally geodesic planes containing `c` (`Normal.lightlike_planes_iff`) |
| « an open domain `P_i` bounded by `c` and another component `c₊` of `Q₁ ∩ Q₂` » (l.1211–1212) | ✓ `P_i = E ∩ Q_i`, proved to be a component of `Q₁ ∖ Q₂` with closure `P₁ ∪ c ∪ c₊` (for `P₂`: `swap_spec`) |
| `c₊` the first conjugate points in the future of points of `c` (l.1213–1214) | ✓ `adsConjGeod c` (DEC-273 (a)) |
| « One of these components, denoted `W` », « `D` the other » (l.1216–1220) | ✓ `isComponent_W_iff`, `isComponent_other` |
| « a hyperbolic element `γ₀` fixing every point in `c` » (l.1372), « a hyperbolic isometry of `ũAdS₃` » (l.1221) | ⚠ weakened: every isometry `γ₀ ≠ id` of `ũAdS₃` (lift of an element of `G₋₁`) fixing every point of `c`; that it is conjugate to a boost `γ_ζ`, `ζ > 0`, is proved |
| « glue the boundaries `P₁`, `P₂` » (l.1372) | ✓ `P₂ = γ₀ P₁` (`image_P₁`) |
| `Isom₀` (l.393–394) | ⚠ reading: `kGroup (−1) 2` (KappaModel, SCOPE (a)) and its lifts |

## SCOPE (disclosed)

* **(a)** The statements on `ℬ` (its singular AdS structure, the types of its lines, its product
  decomposition) are not transported here: they are in `GX.BBS.AdSGeneralBTZ`. This file gives the homeomorphism
  `Normal.spaceHomeo` and the isomorphism `IsAdsLift.isIso` they are transported by.
* **(b)** That every automorphism of the `(G₋₁, X₋₁)`-structure of `ũAdS₃` is an `IsAdsLift` is not proved (the
  converse is `IsAdsLift.isGXMorphism`).
* **(c)** `adsBTZMap ζ` is a map of record on `E ∪ c̃ ∪ c̃₊` only; the general `γ₀` is a homeomorphism of `ũAdS₃`.
* **(d)** `adsIndexation_sign` is the computation at `p₀`, for the geodesic of record; the orientation of `𝒫`, the
  counterclockwise loops of l.1202–1205 and « enters through » are not formalized, so what is said of them is
  argued from the two signs.
* **(e)** Of the components of `Q₁ ∩ Q₂` (l.1209–1210, « infinitely many ») only `c` and `c₊` are identified.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`IsCoveringMap.eq_of_comp_eq`, `IsCoveringMap.eqOn_of_comp_eqOn`, `Homeomorph.image_connectedComponentIn`,
`Quot.congr`; lean-causal through `GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real Module

namespace GX

open AdSCover

/-! ## 1. Elements of `G₋₁`: transitivity on the unit space-like tangent vectors -/

/-- `diag(1, AB) = diag(1, A) diag(1, B)`. -/
theorem kLinGroup_mul (A B : Causal.Flat.lorentz 2) :
    kLinGroup (-1) 2 (A * B) = kLinGroup (-1) 2 A * kLinGroup (-1) 2 B := rfl

theorem kLinGroup_apply (A : Causal.Flat.lorentz 2) (q : KAmb 2) :
    ((kLinGroup (-1) 2 A : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) q =
      (q.1, (A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) q.2) := rfl

/-- `(gh) q = g (h q)`. -/
theorem kGroup_mul_apply (g h : kGroup (-1) 2) (q : KAmb 2) :
    ((g * h : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) q =
      (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) q) := rfl

theorem kGroup_inv_apply_eq_iff (g : kGroup (-1) 2) (p q : KAmb 2) :
    ((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) p = q ↔
      p = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) q := by
  change (g : KAmb 2 ≃ₗ[ℝ] KAmb 2).symm p = q ↔ _
  rw [LinearEquiv.symm_apply_eq]

theorem kGroup_ext {g h : kGroup (-1) 2}
    (H : ∀ q, (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) q = (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) q) : g = h :=
  Subtype.ext (LinearEquiv.ext H)

/-- `G₋₁` preserves `F₋₁`. -/
theorem kForm_kGroup (g : kGroup (-1) 2) (q : KAmb 2) :
    kForm (-1) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) q) = kForm (-1) q := g.2.1 q

/-- `G₋₁` preserves `B₋₁`. -/
theorem kPolar_kGroup (g : kGroup (-1) 2) (p q : KAmb 2) :
    kPolar (-1) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) p) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) q) = kPolar (-1) p q :=
  kPolar_map (g := ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2)) g.2.1 p q

/-- **`SO₀(1,2)` is transitive on the future sheet `{Q = −1, t > 0}`.** -/
theorem exists_lorentz_timeUnit {u : Causal.Minkowski 2} (hu : Causal.Flat.minkQ u = -1)
    (h0 : 0 < u.1) : ∃ A : Causal.Flat.lorentz 2,
      (A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (Causal.Flat.timeUnit 2) = u := by
  obtain ⟨n, hn⟩ := HS.exists_eq_norm_smul (d := 2) (by norm_num) u.2
  obtain ⟨R, hR⟩ := HS.exists_rot_axis (d := 2) le_rfl n
  refine ⟨HS.rot R * HS.boost ⟨0, by norm_num⟩ (Real.arsinh ‖u.2‖), ?_⟩
  change (HS.rot R : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2)
    ((HS.boost (d := 2) ⟨0, by norm_num⟩ (Real.arsinh ‖u.2‖) :
      Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (Causal.Flat.timeUnit 2)) = u
  rw [HS.boost_apply_timeUnit, HS.rot_apply, Real.sinh_arsinh, Real.cosh_arsinh]
  refine Prod.ext ?_ ?_
  · simp only [Causal.Flat.minkQ] at hu
    simp only
    rw [show 1 + ‖u.2‖ ^ 2 = u.1 ^ 2 by linarith, Real.sqrt_sq h0.le]
  · simp only [map_smul]
    rw [hR]; exact hn.symm

/-- **`SO₀(1,2)` is transitive on `dS² = {Q = 1}`.** -/
theorem exists_lorentz_spaceUnit {u : Causal.Minkowski 2} (hu : Causal.Flat.minkQ u = 1) :
    ∃ A : Causal.Flat.lorentz 2,
      (A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) ((0 : ℝ), eSp 0) = u := by
  obtain ⟨n, hn⟩ := HS.exists_eq_norm_smul (d := 2) (by norm_num) u.2
  obtain ⟨R, hR⟩ := HS.exists_rot_axis (d := 2) le_rfl n
  refine ⟨HS.rot R * HS.boost ⟨0, by norm_num⟩ (Real.arsinh u.1), ?_⟩
  change (HS.rot R : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2)
    ((HS.boost (d := 2) ⟨0, by norm_num⟩ (Real.arsinh u.1) :
      Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (Causal.Flat.spaceUnit ⟨0, by norm_num⟩)) = u
  rw [HS.boost_apply_spaceUnit, HS.rot_apply, Real.sinh_arsinh, Real.cosh_arsinh]
  refine Prod.ext rfl ?_
  simp only [map_smul]
  rw [hR]
  simp only [Causal.Flat.minkQ] at hu
  rw [show 1 + u.1 ^ 2 = ‖u.2‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  exact hn.symm

theorem kRotElt_apply (α : ℝ) (q : KAmb 2) :
    ((kRotElt α : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) q =
      (Real.cos α * q.1 - Real.sin α * q.2.1, (Real.sin α * q.1 + Real.cos α * q.2.1, q.2.2)) := by
  change kRot (Circle.exp α) q = _
  rw [kRot_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- **`G₋₁` is transitive on the points of `X₋₁`.** -/
theorem exists_kGroup_kBase {p : KAmb 2} (hp : p ∈ kModel (-1) 2) :
    ∃ g : kGroup (-1) 2, (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = p := by
  obtain ⟨w, hw⟩ := surjective_adsCover (d := 2) ⟨p, hp⟩
  have hpw : p = adsCoverMap w := (congrArg Subtype.val hw).symm
  obtain ⟨A, hA⟩ := exists_lorentz_timeUnit (u := (adsRad w.space, w.space))
    (by simp only [Causal.Flat.minkQ]; rw [adsRad_sq]; ring) (adsRad_pos _)
  refine ⟨kRotElt (w.angle - π / 2) * kLinGroup (-1) 2 A * kRotElt (π / 2), ?_⟩
  rw [kGroup_mul_apply, kGroup_mul_apply, kRotElt_apply, kLinGroup_apply]
  have hA' : (A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2)
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) = (adsRad w.space, w.space) := hA
  rw [kRotElt_apply, hpw]
  simp [kBase, adsCoverMap, Real.cos_sub, Real.sin_sub, mul_comm, hA']

/-- **`G₋₁` is transitive on the unit space-like tangent vectors of `X₋₁`**: every `(p, v)`,
`p ∈ X₋₁`, `F₋₁(v) = −1`, `B₋₁(p, v) = 0`, is the image of `(p₀, e₁)`. -/
theorem exists_kGroup_frame {p v : KAmb 2} (hp : p ∈ kModel (-1) 2) (hv : kForm (-1) v = -1)
    (hpv : kPolar (-1) p v = 0) : ∃ g : kGroup (-1) 2,
      (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = p ∧ (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1 = v := by
  obtain ⟨g, hg⟩ := exists_kGroup_kBase hp
  set v' := (g : KAmb 2 ≃ₗ[ℝ] KAmb 2).symm v with hv'
  have hgv : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) v' = v := LinearEquiv.apply_symm_apply _ _
  have h1 : v'.1 = 0 := by
    have := kPolar_kGroup g (kBase 2) v'
    rw [hg, hgv, hpv, kPolar_kBase] at this
    exact this.symm
  have h2 : Causal.Flat.minkQ v'.2 = 1 := by
    have := kForm_kGroup g v'
    rw [hgv, hv, kForm, h1] at this
    linarith
  obtain ⟨A, hA⟩ := exists_lorentz_spaceUnit h2
  refine ⟨g * kLinGroup (-1) 2 A, ?_, ?_⟩
  · rw [kGroup_mul_apply, kLinGroup_apply]
    simpa [kBase] using hg
  · rw [kGroup_mul_apply, kLinGroup_apply]
    change (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((0 : ℝ), (A : Causal.Minkowski 2 ≃ₗ[ℝ] _) ((0 : ℝ), eSp 0)) = v
    rw [hA, ← hgv]
    exact congrArg _ (Prod.ext h1.symm rfl)

/-! ## 2. The pointwise stabiliser of `c`, and the elements reversing `c` -/

/-- **An element of `SO₀(1,2)` fixing `e₁` is a boost of `span(t, y₂)`.** -/
theorem exists_boost_of_fix {A : Causal.Flat.lorentz 2}
    (hA : (A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (mink3 0 1 0) = mink3 0 1 0) :
    ∃ ζ : ℝ, A = HS.boost 1 ζ := by
  set A' : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2 := A.1
  have hB : ∀ u v, Causal.Flat.minkB (A' u) (A' v) = Causal.Flat.minkB u v :=
    fun u v => Causal.Flat.lorentz.minkB_apply A.2 u v
  have b1 := hB (mink3 1 0 0) (mink3 0 1 0)
  have b2 := hB (mink3 0 0 1) (mink3 0 1 0)
  have b3 := hB (mink3 1 0 0) (mink3 1 0 0)
  have b4 := hB (mink3 1 0 0) (mink3 0 0 1)
  have b5 := vol3_lorentz A (mink3 1 0 0) (mink3 0 1 0) (mink3 0 0 1)
  change vol3 (A' _) (A' _) (A' _) = _ at b5
  have b6 := (Causal.Flat.lorentz.isFutureCausal_apply A.2 (v := mink3 1 0 0)
    ⟨by simp, by rw [minkQ_coords]; simp⟩).1
  change 0 ≤ (A' _).1 at b6
  rw [hA] at b1 b2 b5
  rw [vol3_basis] at b5
  rw [vol3_eq] at b5
  simp only [minkB_coords, mink3_fst, mink3_snd_zero, mink3_snd_one] at b1 b2 b3 b4 b5
  set a := (A' (mink3 1 0 0)).1
  set y := (A' (mink3 1 0 0)).2 1
  set b := (A' (mink3 0 0 1)).1
  set z := (A' (mink3 0 0 1)).2 1
  have hx1 : (A' (mink3 1 0 0)).2 0 = 0 := by linarith
  have hx2 : (A' (mink3 0 0 1)).2 0 = 0 := by linarith
  rw [hx1] at b3 b4 b5
  have ha : a = Real.cosh (Real.arsinh y) := by
    rw [Real.cosh_arsinh, show 1 + y ^ 2 = a ^ 2 by linarith, Real.sqrt_sq b6]
  have hy : y = Real.sinh (Real.arsinh y) := (Real.sinh_arsinh y).symm
  have hdet : a * z - y * b = 1 := by linarith
  have hort : a * b = y * z := by linarith
  have ha2 : a ^ 2 - y ^ 2 = 1 := by linarith
  have hb : b = y := by linear_combination (-b) * ha2 + y * hdet + a * hort
  have hz : z = a := by linear_combination (-z) * ha2 + a * hdet + y * hort
  refine ⟨Real.arsinh y, Subtype.ext (LinearEquiv.ext fun v => ?_)⟩
  change A' v = (HS.boost (1 : Fin 2) (Real.arsinh y) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) v
  have hv : v = v.1 • mink3 1 0 0 + v.2 0 • mink3 0 1 0 + v.2 1 • mink3 0 0 1 :=
    mink3_ext (by simp) (by simp) (by simp)
  have e1 : A' v = v.1 • A' (mink3 1 0 0) + v.2 0 • mink3 0 1 0 + v.2 1 • A' (mink3 0 0 1) := by
    conv_lhs => rw [hv]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hA]
  rw [e1]
  conv_rhs => rw [eq_mink3 v]
  rw [boost_one_mink3, ← ha, ← hy]
  refine mink3_ext ?_ ?_ ?_
  · change v.1 * a + v.2 0 * 0 + v.2 1 * b = _
    rw [hb, mink3_fst]; ring
  · change v.1 * (A' (mink3 1 0 0)).2 0 + v.2 0 * _ + v.2 1 * (A' (mink3 0 0 1)).2 0 = _
    rw [hx1, hx2]; simp
  · change v.1 * y + v.2 0 * _ + v.2 1 * z = _
    rw [hz]; simp; ring

theorem adsBTZE1_eq : adsBTZE1 = ((0 : ℝ), mink3 0 1 0) :=
  Prod.ext rfl (mink3_ext rfl (by simp [adsBTZE1, eSp]) (by simp [adsBTZE1, eSp]))

/-- `γ_ζ p₀ = p₀` (`GX.adsBTZGamma_kBase` of `GX.BBS.AdSBTZLineChart`, not imported). -/
private theorem adsBTZGamma_apply_kBase (ζ : ℝ) :
    (adsBTZGamma ζ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = kBase 2 := by
  rw [adsBTZGamma_apply]; simp [kBase]

theorem adsBTZGamma_adsBTZE1 (ζ : ℝ) :
    (adsBTZGamma ζ : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1 = adsBTZE1 := by
  rw [adsBTZGamma_apply]; simp [adsBTZE1, eSp]

/-- **The pointwise stabiliser of `c` in `G₋₁` is the one-parameter group of the boosts `γ_ζ`**:
an element fixing `p₀` and `e₁` is `adsBTZGamma ζ` for some `ζ`. -/
theorem exists_adsBTZGamma_of_fix {γ : kGroup (-1) 2}
    (h0 : (γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = kBase 2)
    (h1 : (γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1 = adsBTZE1) : ∃ ζ : ℝ, γ = adsBTZGamma ζ := by
  obtain ⟨A, hA, h⟩ := exists_kLin_of_mem_kStab (κ := -1) (mem_kStab_iff.2 ⟨γ.2, h0⟩)
  rw [h, adsBTZE1_eq, kLin_apply] at h1
  obtain ⟨ζ, hζ⟩ := exists_boost_of_fix (A := ⟨A, hA⟩) (congrArg Prod.snd h1)
  exact ⟨ζ, Subtype.ext (h.trans (congrArg (fun B : Causal.Flat.lorentz 2 =>
    kLin (B : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2)) hζ))⟩

/-- `ζ ↦ γ_ζ` is injective. -/
theorem adsBTZGamma_injective : Function.Injective adsBTZGamma := by
  intro a b h
  by_contra hne
  refine adsBTZGamma_ne_one (sub_ne_zero.2 hne) ?_
  rw [sub_eq_add_neg, adsBTZGamma_add, h, ← adsBTZGamma_add, add_neg_cancel, adsBTZGamma_zero]

/-- **The half-turn `ρ = diag(1, R_π)`**, `(x₀, t, y) ↦ (x₀, t, −y)`, an element of `G₋₁`. -/
def adsRhoGamma : kGroup (-1) 2 := kLinGroup (-1) 2 TorusSwap.rotPi

theorem adsRhoGamma_apply (q : KAmb 2) :
    (adsRhoGamma : KAmb 2 ≃ₗ[ℝ] KAmb 2) q = (q.1, (q.2.1, -q.2.2)) := rfl

/-- **`ρ γ_ζ = γ_{−ζ} ρ`.** -/
theorem adsRhoGamma_mul (ζ : ℝ) : adsRhoGamma * adsBTZGamma ζ = adsBTZGamma (-ζ) * adsRhoGamma := by
  rw [adsRhoGamma, adsBTZGamma, adsBTZGamma, ← kLinGroup_mul, ← kLinGroup_mul,
    TorusSwap.rotPi_mul_boost]

theorem adsRhoGamma_mul_self : adsRhoGamma * adsRhoGamma = 1 := by
  rw [adsRhoGamma, ← kLinGroup_mul, TorusSwap.rotPi_mul_self]; rfl

/-- **The translation `τ_s` along `c`**: the boost of rapidity `s` of the plane `(x₀, y₁)`, the
conjugate by the quarter turn of `(x₀, t)` of the boost of `(t, y₁)`. -/
def adsTauGamma (s : ℝ) : kGroup (-1) 2 :=
  kRotElt (-(π / 2)) * kLinGroup (-1) 2 (HS.boost 0 s) * kRotElt (π / 2)

theorem boost_zero_mink3 (a t x y : ℝ) :
    (HS.boost (0 : Fin 2) a : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (mink3 t x y) =
      mink3 (Real.cosh a * t + Real.sinh a * x) (Real.cosh a * x + Real.sinh a * t) y := by
  apply mink3_ext <;>
  simp [HS.boost, Causal.Flat.stdBoost, Causal.Flat.boost_apply,
    Causal.Flat.boostLin_apply, Causal.Flat.minkB, Causal.Flat.timeUnit, Causal.Flat.spaceUnit,
    EuclideanSpace.inner_single_right] <;> ring

theorem adsTauGamma_apply (s : ℝ) (q : KAmb 2) :
    (adsTauGamma s : KAmb 2 ≃ₗ[ℝ] KAmb 2) q =
      (Real.cosh s * q.1 + Real.sinh s * q.2.2 0,
        mink3 q.2.1 (Real.cosh s * q.2.2 0 + Real.sinh s * q.1) (q.2.2 1)) := by
  rw [adsTauGamma, kGroup_mul_apply, kGroup_mul_apply, kRotElt_apply, kLinGroup_apply,
    kRotElt_apply]
  simp only [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul,
    one_mul, add_zero, zero_sub, sub_neg_eq_add, zero_add, neg_mul]
  rw [eq_mink3 ((q.1, q.2.2) : Causal.Minkowski 2), boost_zero_mink3]
  refine Prod.ext ?_ (mink3_ext ?_ ?_ ?_) <;> simp

/-- `τ_s` commutes with the `γ_ζ`. -/
theorem adsTauGamma_comm (s ζ : ℝ) :
    adsTauGamma s * adsBTZGamma ζ = adsBTZGamma ζ * adsTauGamma s := by
  refine kGroup_ext fun q => ?_
  rw [kGroup_mul_apply, kGroup_mul_apply, adsTauGamma_apply, adsTauGamma_apply, adsBTZGamma_apply,
    adsBTZGamma_apply]
  refine Prod.ext ?_ (mink3_ext ?_ ?_ ?_) <;> simp

/-- `τ_{−s} τ_s = 1`. -/
theorem adsTauGamma_neg_mul (s : ℝ) : adsTauGamma (-s) * adsTauGamma s = 1 := by
  refine kGroup_ext fun q => ?_
  have h := Real.cosh_sq_sub_sinh_sq s
  rw [kGroup_mul_apply, adsTauGamma_apply, adsTauGamma_apply]
  simp only [Real.cosh_neg, Real.sinh_neg, mink3_fst, mink3_snd_zero, mink3_snd_one]
  refine Prod.ext ?_ (mink3_ext rfl ?_ ?_)
  · change _ = q.1
    linear_combination q.1 * h
  · change (mink3 _ _ _).2 0 = q.2.2 0
    rw [mink3_snd_zero]
    linear_combination q.2.2 0 * h
  · change (mink3 _ _ _).2 1 = q.2.2 1
    rw [mink3_snd_one]

/-! ## 3. Isometries of `ũAdS₃`: the lifts of the elements of `G₋₁` -/

/-- **`φ` is a lift of `g ∈ G₋₁` to `ũAdS₃`**: `π ∘ φ = g • π`. These homeomorphisms are the
isometries of `ũAdS₃` of record (orientation and time orientation preserved). -/
def IsAdsLift (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2) : Prop :=
  ∀ z, adsCover (φ z) = g • adsCover z

namespace IsAdsLift

variable {g h : kGroup (-1) 2} {φ ψ : AdSCover 2 ≃ₜ AdSCover 2}

/-- In the ambient space, `π (φ z) = g (π z)`. -/
theorem coe (hφ : IsAdsLift g φ) (z : AdSCover 2) :
    (adsCover (φ z) : KAmb 2) = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsCover z : KAmb 2) :=
  congrArg Subtype.val (hφ z)

theorem trans (hφ : IsAdsLift g φ) (hψ : IsAdsLift h ψ) : IsAdsLift (h * g) (φ.trans ψ) :=
  fun z => by rw [Homeomorph.trans_apply, hψ, hφ, mul_smul]

theorem symm (hφ : IsAdsLift g φ) : IsAdsLift g⁻¹ φ.symm := fun z => by
  rw [eq_inv_smul_iff, ← hφ, Homeomorph.apply_symm_apply]

/-- **`φ` is a `(G₋₁, X₋₁)`-morphism.** -/
theorem isGXMorphism (hφ : IsAdsLift g φ) :
    IsGXMorphism (kGroup (-1) 2) (kModel (-1) 2) φ :=
  isGXMorphism_of_comp_eq_smul_pullback _ φ.continuous g hφ

/-- **`φ` is an isomorphism of the structure of record of `ũAdS₃`** (`adsCoverStructure`). -/
theorem isIso (hφ : IsAdsLift g φ) :
    adsCoverStructure.IsIso adsCoverStructure φ.toOpenPartialHomeomorph := by
  refine ⟨fun x _ => Iff.rfl, fun x _ _ f hf hxe f' hf' hxe' => ?_⟩
  change φ x ∈ f'.source at hxe'
  have hf1 : f ∈ gxPullbackAtlas (kGroup (-1) 2) (kModel (-1) 2) (adsCover (d := 2)) := by
    rw [← maximalAtlas_adsCover]; exact hf
  have hf2 : f' ∈ gxPullbackAtlas (kGroup (-1) 2) (kModel (-1) 2) (adsCover (d := 2)) := by
    rw [← maximalAtlas_adsCover]; exact hf'
  obtain ⟨g₁, hg₁⟩ := hf1 x hxe
  obtain ⟨g₂, hg₂⟩ := hf2 (φ x) hxe'
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] at hg₁ hg₂
  have e₂ : ∀ᶠ y in 𝓝 x, adsCover (φ y) = g₂ • f' (φ y) := φ.continuous.continuousAt.eventually hg₂
  refine ⟨g₂⁻¹ * g * g₁, (hg₁.and e₂).mono fun y ⟨h1, h2⟩ => ?_⟩
  change f' (φ y) = (g₂⁻¹ * g * g₁) • f y
  rw [hφ, h1] at h2
  rw [mul_smul, mul_smul, h2, inv_smul_smul]

/-- `φ` maps the curves of record of every invariant relation to curves of record. -/
theorem isCausalCurve (hφ : IsAdsLift g φ) {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant (-1) R)
    {γ : ℝ → AdSCover 2} (hγ : AdSCover.IsCausalCurve R γ) :
    AdSCover.IsCausalCurve R (φ ∘ γ) := by
  refine ⟨φ.continuous.comp_continuousOn hγ.1, fun s hs => ?_⟩
  obtain ⟨ε, hε, H⟩ := hγ.2 s hs
  refine ⟨ε, hε, fun a ha b hb hab => ?_⟩
  change R (adsCover (φ (γ a)) : KAmb 2) (adsCover (φ (γ b)) : KAmb 2)
  rw [hφ.coe, hφ.coe]
  exact (hR g _ _ (adsCover _).2).2 (H a ha b hb hab)

/-- The image of an open set of `ũAdS₃`. -/
def imageOpens (φ : AdSCover 2 ≃ₜ AdSCover 2) (U : Opens (AdSCover 2)) : Opens (AdSCover 2) :=
  ⟨φ '' U, φ.isOpenMap U U.isOpen⟩

theorem transGen_curveJoin (hφ : IsAdsLift g φ) {R : KAmb 2 → KAmb 2 → Prop}
    (hR : IsKInvariant (-1) R) {U V : Set (AdSCover 2)} (hUV : MapsTo φ U V) {x y : AdSCover 2}
    (h : Relation.TransGen (CurveJoin (AdSCover.IsCausalCurve R) U) x y) :
    Relation.TransGen (CurveJoin (AdSCover.IsCausalCurve R) V) (φ x) (φ y) := by
  refine Relation.TransGen.lift φ ?_ h
  rintro a b ⟨γ, hγ, hU, rfl, rfl⟩
  exact ⟨φ ∘ γ, hφ.isCausalCurve hR hγ, fun s hs => hUV (hU s hs), rfl, rfl⟩

theorem transGen_curveJoin_iff (hφ : IsAdsLift g φ) {R : KAmb 2 → KAmb 2 → Prop}
    (hR : IsKInvariant (-1) R) (U : Set (AdSCover 2)) (x y : AdSCover 2) :
    Relation.TransGen (CurveJoin (AdSCover.IsCausalCurve R) (φ '' U)) (φ x) (φ y) ↔
      Relation.TransGen (CurveJoin (AdSCover.IsCausalCurve R) U) x y := by
  refine ⟨fun h => ?_, hφ.transGen_curveJoin hR (mapsTo_image φ U)⟩
  have := hφ.symm.transGen_curveJoin hR (V := U) (by rintro _ ⟨u, hu, rfl⟩; simpa using hu) h
  simpa using this

/-- **`φ` preserves the chronological relation**: `φ x ≪_{φ U} φ y ↔ x ≪_U y`. -/
theorem lt_iff (hφ : IsAdsLift g φ) (U : Opens (AdSCover 2)) (x y : AdSCover 2) :
    adsCoverCausality.lt (imageOpens φ U) (φ x) (φ y) ↔ adsCoverCausality.lt U x y := by
  rw [adsCoverCausality_lt_iff, adsCoverCausality_lt_iff]
  exact hφ.transGen_curveJoin_iff (isKInvariant_klt (-1)) U x y

/-- **`φ` preserves the causal relation**: `φ x ≤_{φ U} φ y ↔ x ≤_U y`. -/
theorem le_iff (hφ : IsAdsLift g φ) (U : Opens (AdSCover 2)) (x y : AdSCover 2) :
    adsCoverCausality.le (imageOpens φ U) (φ x) (φ y) ↔ adsCoverCausality.le U x y := by
  rw [adsCoverCausality_le_iff, adsCoverCausality_le_iff]
  exact hφ.transGen_curveJoin_iff (isKInvariant_kle (-1)) U x y

theorem imageOpens_top (φ : AdSCover 2 ≃ₜ AdSCover 2) : imageOpens φ ⊤ = ⊤ :=
  Opens.ext (by simp [imageOpens])

theorem lt_top_iff (hφ : IsAdsLift g φ) (x y : AdSCover 2) :
    adsCoverCausality.lt ⊤ (φ x) (φ y) ↔ adsCoverCausality.lt ⊤ x y := by
  have := hφ.lt_iff ⊤ x y
  rwa [imageOpens_top] at this

theorem le_top_iff (hφ : IsAdsLift g φ) (x y : AdSCover 2) :
    adsCoverCausality.le ⊤ (φ x) (φ y) ↔ adsCoverCausality.le ⊤ x y := by
  have := hφ.le_iff ⊤ x y
  rwa [imageOpens_top] at this

/-- `φ(I⁺(A)) = I⁺(φ(A))`. -/
theorem image_iplus (hφ : IsAdsLift g φ) (A : Set (AdSCover 2)) :
    φ '' adsCoverCausality.Iplus ⊤ A = adsCoverCausality.Iplus ⊤ (φ '' A) := by
  ext w
  constructor
  · rintro ⟨y, ⟨x, hx, h⟩, rfl⟩
    exact ⟨φ x, mem_image_of_mem φ hx, (hφ.lt_top_iff x y).2 h⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    refine ⟨φ.symm w, ⟨x, hx, (hφ.lt_top_iff _ _).1 ?_⟩, φ.apply_symm_apply w⟩
    rwa [φ.apply_symm_apply]

/-- `φ(I⁻(A)) = I⁻(φ(A))`. -/
theorem image_iminus (hφ : IsAdsLift g φ) (A : Set (AdSCover 2)) :
    φ '' adsCoverCausality.Iminus ⊤ A = adsCoverCausality.Iminus ⊤ (φ '' A) := by
  ext w
  constructor
  · rintro ⟨y, ⟨x, hx, h⟩, rfl⟩
    exact ⟨φ x, mem_image_of_mem φ hx, (hφ.lt_top_iff y x).2 h⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    refine ⟨φ.symm w, ⟨x, hx, (hφ.lt_top_iff _ _).1 ?_⟩, φ.apply_symm_apply w⟩
    rwa [φ.apply_symm_apply]

/-- `φ` maps the conjugate points of `z` to those of `φ z`. -/
theorem mem_adsConjPoints (hφ : IsAdsLift g φ) {z w : AdSCover 2} (hw : w ∈ adsConjPoints z) :
    φ w ∈ adsConjPoints (φ z) := by
  refine ⟨fun h => hw.1 (φ.injective h), ?_⟩
  rw [hφ.coe, hφ.coe]
  rcases hw.2 with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, map_neg])

/-- **`φ` maps the first conjugate point in the future of `z` to that of `φ z`**: it preserves the
conjugate points and the time order. -/
theorem isAdsFirstConj (hφ : IsAdsLift g φ) {z w : AdSCover 2} (h : IsAdsFirstConj z w) :
    IsAdsFirstConj (φ z) (φ w) := by
  refine ⟨hφ.mem_adsConjPoints h.1, (hφ.lt_top_iff z w).2 h.2.1, fun w' hw' U hU => ?_⟩
  have h1 := hφ.symm.mem_adsConjPoints hw'
  rw [φ.symm_apply_apply] at h1
  have h2 := (hφ.symm.le_iff U (φ z) w').2 hU
  rw [φ.symm_apply_apply] at h2
  rcases h.2.2 _ h1 _ h2 with h3 | h3
  · exact Or.inl (by rw [← h3, φ.apply_symm_apply])
  · have := (hφ.lt_top_iff _ _).2 h3
    rw [φ.apply_symm_apply] at this
    exact Or.inr this

/-- **`φ` commutes with `z ↦ z⁺`**, the first conjugate point in the future (`adsNegLift`). -/
theorem adsNegLift_comm (hφ : IsAdsLift g φ) (z : AdSCover 2) :
    φ (adsNegLift z) = adsNegLift (φ z) :=
  isAdsFirstConj_iff.1 (hφ.isAdsFirstConj (isAdsFirstConj_iff.2 rfl))

/-- **`φ(c₊) = φ(c)₊`.** -/
theorem image_adsConjGeod (hφ : IsAdsLift g φ) (A : Set (AdSCover 2)) :
    φ '' adsConjGeod A = adsConjGeod (φ '' A) := by
  rw [adsConjGeod, adsConjGeod, image_image, image_image]
  exact image_congr fun z _ => hφ.adsNegLift_comm z

/-- `φ(π⁻¹(X ∩ V)) = π⁻¹(X ∩ g V)`, for every subspace `V`. -/
theorem image_preimage_plane (hφ : IsAdsLift g φ) (V : Submodule ℝ (KAmb 2)) :
    φ '' {w | (adsCover w : KAmb 2) ∈ V} =
      {w | (adsCover w : KAmb 2) ∈ V.map ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2)} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, (hφ.coe z).symm⟩
  · rintro ⟨q, hq, h⟩
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    have h2 := hφ.coe (φ.symm w)
    rw [φ.apply_symm_apply, ← h] at h2
    have h3 : q = (adsCover (φ.symm w) : KAmb 2) := (g : KAmb 2 ≃ₗ[ℝ] KAmb 2).injective h2
    show (adsCover (φ.symm w) : KAmb 2) ∈ V
    rw [← h3]; exact hq

/-- A lift of `1` with a fixed point is the identity. -/
theorem eq_refl_of_fix (hφ : IsAdsLift 1 φ) {z : AdSCover 2} (hz : φ z = z) :
    φ = Homeomorph.refl _ := by
  obtain ⟨n, hn, -⟩ := existsUnique_adsDeck φ.continuous (fun z => by rw [hφ, one_smul])
  have h1 := congrArg AdSCover.angle ((hn z).symm.trans hz)
  rw [angle_adsDeck] at h1
  have h2 : (n : ℝ) = 0 := by
    have : 2 * π * (n : ℝ) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  refine Homeomorph.ext fun w => ?_
  rw [hn w]
  exact ext_iff'.2 ⟨by rw [angle_adsDeck, h2]; simp, rfl⟩

/-- **Two lifts of one `g` that agree at one point are equal.** -/
theorem eq_of_apply_eq (hφ : IsAdsLift g φ) (hψ : IsAdsLift g ψ) {z : AdSCover 2}
    (hz : φ z = ψ z) : φ = ψ := by
  have h1 : IsAdsLift 1 (φ.trans ψ.symm) := by
    have := hφ.trans hψ.symm
    rwa [inv_mul_cancel] at this
  have h2 := h1.eq_refl_of_fix (z := z) (by simp [hz])
  refine Homeomorph.ext fun w => ?_
  have := congrArg (fun f : AdSCover 2 ≃ₜ AdSCover 2 => ψ (f w)) h2
  simpa using this

/-- **`g` is determined by a lift.** -/
theorem gElt_unique (hφ : IsAdsLift g φ) (hφ' : IsAdsLift h φ) : g = h := by
  refine kGroup_ext fun q => ?_
  have key : ∀ q ∈ kModel (-1) 2, (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) q = (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) q := by
    intro q hq
    obtain ⟨z, hz⟩ := surjective_adsCover (d := 2) ⟨q, hq⟩
    have := (hφ.coe z).symm.trans (hφ'.coe z)
    rwa [hz] at this
  -- every vector is a combination of points of `X₋₁`
  have k0 := key (kBase 2) (kBase_mem _)
  have kt : ((0 : ℝ), mink3 1 0 0) ∈ kModel (-1) 2 := by
    show kForm (-1) _ = 1
    simp [kForm, minkQ_coords]
  have hs : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have k1 : ((√2 : ℝ), mink3 0 1 0) ∈ kModel (-1) 2 := by
    show kForm (-1) _ = 1
    simp only [kForm, minkQ_coords, mink3_fst, mink3_snd_zero, mink3_snd_one, hs]; norm_num
  have k2 : ((√2 : ℝ), mink3 0 0 1) ∈ kModel (-1) 2 := by
    show kForm (-1) _ = 1
    simp only [kForm, minkQ_coords, mink3_fst, mink3_snd_zero, mink3_snd_one, hs]; norm_num
  have hq : q = (q.1 - √2 * q.2.2 0 - √2 * q.2.2 1) • kBase 2 + q.2.1 • ((0 : ℝ), mink3 1 0 0) +
      q.2.2 0 • ((√2 : ℝ), mink3 0 1 0) + q.2.2 1 • ((√2 : ℝ), mink3 0 0 1) := by
    refine Prod.ext ?_ (mink3_ext ?_ ?_ ?_)
    · simp [kBase]; ring
    · simp [kBase]
    · simp [kBase]
    · simp [kBase]
  rw [hq]
  simp only [map_add, map_smul, k0, key _ kt, key _ k1, key _ k2]

end IsAdsLift

/-- **Every `g ∈ G₋₁` has a lift with a prescribed value at one point.** -/
theorem exists_isAdsLift (g : kGroup (-1) 2) {z₀ e₀ : AdSCover 2}
    (he : adsCover e₀ = g • adsCover z₀) :
    ∃ φ : AdSCover 2 ≃ₜ AdSCover 2, IsAdsLift g φ ∧ φ z₀ = e₀ := by
  obtain ⟨φ, hφ, -, hu⟩ := exists_adsLift (d := 2) g
  obtain ⟨ψ, hψ0, hψ⟩ := exists_adsLift_cont g z₀ e₀ he
  obtain ⟨n, hn, -⟩ := hu ψ ψ.continuous hψ
  refine ⟨(adsDeck n).trans φ, fun z => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, hφ, adsCover_adsDeck]
  · rw [Homeomorph.trans_apply, ← hn, hψ0]

/-- The lift of `−1`, `z ↦ z⁺`, as a homeomorphism. -/
theorem exists_isAdsLift_adsNegLift :
    ∃ ν : AdSCover 2 ≃ₜ AdSCover 2, IsAdsLift (kNegOne even_two) ν ∧ ∀ z, ν z = adsNegLift z := by
  have h : ∀ z : AdSCover 2, adsCover (adsNegLift z) = (kNegOne even_two : kGroup (-1) 2) • adsCover z :=
    fun z => Subtype.ext (adsCover_adsNegLift z)
  obtain ⟨ν, hν, h0⟩ := exists_isAdsLift _ (h (mk 0 0))
  obtain ⟨φ, hφ, -, hu⟩ := exists_adsLift (d := 2) (kNegOne even_two)
  refine ⟨ν, hν, fun z => ?_⟩
  have hc : Continuous (adsNegLift (d := 2)) := by unfold adsNegLift; fun_prop
  exact congrFun (isCoveringMap_adsCover.eq_of_comp_eq ν.continuous hc
    (funext fun z => (hν z).trans (h z).symm) (mk 0 0) h0) z

/-! ## 4. The space-like geodesics of `ũAdS₃` -/

/-- **A (complete) space-like geodesic of `ũAdS₃`**: a connected component of `π⁻¹(X₋₁ ∩ P)`, `P` a
space-like 2-plane (DEC-263 (b): the geodesics of `X₋₁` are its plane sections; the geodesics of
the cover are the components of their preimages). -/
def IsAdsSpacelikeGeod (c : Set (AdSCover 2)) : Prop :=
  ∃ P : Submodule ℝ (KAmb 2), finrank ℝ P = 2 ∧ IsKSpacelikePlane (-1) P ∧
    ∃ z : AdSCover 2, (adsCover z : KAmb 2) ∈ kSection (-1) P ∧
      c = connectedComponentIn {w | (adsCover w : KAmb 2) ∈ kSection (-1) P} z

theorem adsCover_mem_kSection_iff {P : Submodule ℝ (KAmb 2)} {w : AdSCover 2} :
    (adsCover w : KAmb 2) ∈ kSection (-1) P ↔ (adsCover w : KAmb 2) ∈ P :=
  ⟨fun h => h.2, fun h => ⟨(adsCover w).2, h⟩⟩

theorem adsRad_smul_eSp (b : ℝ) (i : Fin 2) : adsRad (b • eSp i) = √(1 + b ^ 2) := by
  rw [adsRad, norm_smul_eSp, sq_abs]

/-- `π (0, sinh s · e₁) = cosh s · p₀ + sinh s · e₁`. -/
theorem adsCover_adsGeodPt_sinh (s : ℝ) :
    (adsCover (adsGeodPt (Real.sinh s)) : KAmb 2) =
      Real.cosh s • kBase 2 + Real.sinh s • adsBTZE1 := by
  rw [coe_adsCover, adsCoverMap_adsGeodPt, adsRad_smul_eSp, show 1 + Real.sinh s ^ 2 =
    Real.cosh s ^ 2 by rw [Real.cosh_sq]; ring, Real.sqrt_sq (Real.cosh_pos s).le]
  simp [kBase, adsBTZE1]

theorem continuous_adsGeodPt : Continuous adsGeodPt := by
  unfold adsGeodPt; fun_prop

theorem adsCentre_zero_eq : (adsCentre 0 : AdSCover 2) = adsGeodPt 0 := by
  simp [adsCentre, adsGeodPt]

theorem adsCover_adsCentre_zero : (adsCover (adsCentre 0 : AdSCover 2) : KAmb 2) = kBase 2 := by
  rw [adsCover_adsCentre]; simp

theorem adsCover_eq_smul_centre {g : kGroup (-1) 2} {z : AdSCover 2}
    (h : (adsCover z : KAmb 2) = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2)) :
    adsCover z = g • adsCover (adsCentre 0) := Subtype.ext (by
  rw [h, ← adsCover_adsCentre_zero]; rfl)

theorem adsInstP_eq : adsInstP = Submodule.span ℝ {kBase 2, adsBTZE1} := rfl

theorem finrank_adsInstP : finrank ℝ adsInstP = 2 :=
  finrank_kSpan fun h => by
    have := congrArg (fun x : Causal.Minkowski 2 => x.2 0) h
    simp [eSp] at this

/-- **`c̃` of record is the component of `p̃₀` in `π⁻¹(X ∩ span(p₀, e₁))`.** -/
theorem connectedComponentIn_adsInstP :
    connectedComponentIn {w : AdSCover 2 | (adsCover w : KAmb 2) ∈ kSection (-1) adsInstP}
      (adsCentre 0) = adsInstLift := by
  have hpi := pi_pos
  have hsub : adsInstLift ⊆ {w : AdSCover 2 | (adsCover w : KAmb 2) ∈ kSection (-1) adsInstP} :=
    fun z hz => hz.2
  have h0 : adsCentre 0 ∈ adsInstLift := adsInst_conjugate.2.1
  refine Subset.antisymm ?_ (IsPreconnected.subset_connectedComponentIn ?_ h0 hsub)
  · have hO : IsOpen {w : AdSCover 2 | w.angle < -(π / 2) ∨ π / 2 < w.angle} :=
      (isOpen_lt continuous_angle continuous_const).union (isOpen_lt continuous_const continuous_angle)
    have h1 : connectedComponentIn
        {w : AdSCover 2 | (adsCover w : KAmb 2) ∈ kSection (-1) adsInstP} (adsCentre 0) ⊆
          adsChart 0 := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_adsChart 0) hO
        ?_ ?_ ⟨_, mem_connectedComponentIn (hsub h0), adsCentre_mem 0⟩
      · rw [Set.disjoint_left]
        rintro w ⟨h1, h2⟩ (h | h) <;> push_cast at h1 h2 <;> linarith
      · intro w hw
        have hwP := connectedComponentIn_subset _ _ hw
        rw [mem_setOf_eq, adsInst_spacelike.2.2.1] at hwP
        obtain ⟨a, b, hq, hab⟩ := hwP
        have ha : adsRad w.space * Real.cos w.angle = a := congrArg Prod.fst hq
        by_cases h1 : w.angle < -(π / 2)
        · exact Or.inr (Or.inl h1)
        by_cases h2 : π / 2 < w.angle
        · exact Or.inr (Or.inr h2)
        left
        have hc : Real.cos w.angle ≠ 0 := by
          intro h; rw [h, mul_zero] at ha; rw [← ha] at hab; nlinarith [sq_nonneg b]
        refine ⟨?_, ?_⟩ <;> push_cast
        · refine lt_of_le_of_ne (by linarith) fun h => hc ?_
          rw [← h, show ((0 : ℝ) - 1 / 2) * π = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
        · refine lt_of_le_of_ne (by linarith) fun h => hc ?_
          rw [h, show ((0 : ℝ) + 1 / 2) * π = π / 2 by ring, Real.cos_pi_div_two]
    exact fun w hw => ⟨h1 hw, (connectedComponentIn_subset _ _ hw :
      w ∈ {w : AdSCover 2 | (adsCover w : KAmb 2) ∈ kSection (-1) adsInstP})⟩
  · rw [adsInstLift_eq_range]
    exact isPreconnected_range continuous_adsGeodPt

/-- `c̃` of record is a space-like geodesic. -/
theorem isAdsSpacelikeGeod_adsInstLift : IsAdsSpacelikeGeod adsInstLift :=
  ⟨adsInstP, finrank_adsInstP, adsInst_spacelike.2.1, adsCentre 0, adsInst_conjugate.2.1.2,
    connectedComponentIn_adsInstP.symm⟩

/-- The image `g V` of a subspace. -/
def kMap (g : kGroup (-1) 2) (V : Submodule ℝ (KAmb 2)) : Submodule ℝ (KAmb 2) :=
  V.map ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2)

theorem mem_kMap {g : kGroup (-1) 2} {V : Submodule ℝ (KAmb 2)} {q : KAmb 2} :
    (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) q ∈ kMap g V ↔ q ∈ V := by
  constructor
  · rintro ⟨q', hq', h⟩
    rwa [← (g : KAmb 2 ≃ₗ[ℝ] KAmb 2).injective h]
  · exact fun h => ⟨q, h, rfl⟩

theorem kMap_mul (g h : kGroup (-1) 2) (V : Submodule ℝ (KAmb 2)) :
    kMap (g * h) V = kMap g (kMap h V) := by
  rw [kMap, kMap, kMap, ← Submodule.map_comp]; rfl

theorem kMap_one (V : Submodule ℝ (KAmb 2)) : kMap 1 V = V := Submodule.map_id V

theorem kMap_injective (g : kGroup (-1) 2) : Function.Injective (kMap g) := fun V W h => by
  have := congrArg (kMap g⁻¹) h
  rwa [← kMap_mul, ← kMap_mul, inv_mul_cancel, kMap_one, kMap_one] at this

theorem finrank_kMap (g : kGroup (-1) 2) (V : Submodule ℝ (KAmb 2)) :
    finrank ℝ (kMap g V) = finrank ℝ V :=
  LinearEquiv.finrank_map_eq (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) V

theorem isKSpacelikePlane_kMap (g : kGroup (-1) 2) {P : Submodule ℝ (KAmb 2)}
    (h : IsKSpacelikePlane (-1) P) : IsKSpacelikePlane (-1) (kMap g P) := by
  obtain ⟨⟨u, hu, h1⟩, v, hv, h2⟩ := h
  exact ⟨⟨_, mem_kMap.2 hu, by rwa [kForm_kGroup]⟩, _, mem_kMap.2 hv, by rwa [kForm_kGroup]⟩

theorem isKTimelikeTGPlane_kMap (g : kGroup (-1) 2) {V : Submodule ℝ (KAmb 2)}
    (h : IsKTimelikeTGPlane (-1) V) : IsKTimelikeTGPlane (-1) (kMap g V) := by
  obtain ⟨P, hPV, hP2, hP⟩ := h
  refine ⟨kMap g P, Submodule.map_mono hPV, (finrank_kMap g P).trans hP2, ?_⟩
  rintro _ ⟨v, hv, rfl⟩ hv0
  change 0 < kForm (-1) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) v)
  rw [kForm_kGroup]
  exact hP v hv fun h => hv0 (by rw [h, map_zero])

theorem isKDegenerate_kMap (g : kGroup (-1) 2) {V : Submodule ℝ (KAmb 2)}
    (h : IsKDegenerate (-1) V) : IsKDegenerate (-1) (kMap g V) := by
  obtain ⟨v, hv, hv0, hk⟩ := h
  refine ⟨_, mem_kMap.2 hv, fun h => hv0 ?_, ?_⟩
  · exact (LinearEquiv.map_eq_zero_iff _).1 h
  · rintro _ ⟨w, hw, rfl⟩
    exact (kPolar_kGroup g v w).trans (hk w hw)

namespace IsAdsLift

variable {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2}

theorem image_plane (hφ : IsAdsLift g φ) (V : Submodule ℝ (KAmb 2)) :
    φ '' {w | (adsCover w : KAmb 2) ∈ V} = {w | (adsCover w : KAmb 2) ∈ kMap g V} :=
  hφ.image_preimage_plane V

theorem image_section (hφ : IsAdsLift g φ) (V : Submodule ℝ (KAmb 2)) :
    φ '' {w | (adsCover w : KAmb 2) ∈ kSection (-1) V} =
      {w | (adsCover w : KAmb 2) ∈ kSection (-1) (kMap g V)} := by
  simp only [adsCover_mem_kSection_iff]; exact hφ.image_plane V

/-- **An isometry maps space-like geodesics to space-like geodesics.** -/
theorem isAdsSpacelikeGeod (hφ : IsAdsLift g φ) {c : Set (AdSCover 2)}
    (hc : IsAdsSpacelikeGeod c) : IsAdsSpacelikeGeod (φ '' c) := by
  obtain ⟨P, hP2, hP, z, hz, rfl⟩ := hc
  refine ⟨kMap g P, (finrank_kMap g P).trans hP2, isKSpacelikePlane_kMap g hP, φ z, ?_, ?_⟩
  · have := mem_image_of_mem φ (show z ∈ {w | (adsCover w : KAmb 2) ∈ kSection (-1) P} from hz)
    rwa [hφ.image_section] at this
  · rw [φ.image_connectedComponentIn (show z ∈ {w | (adsCover w : KAmb 2) ∈ kSection (-1) P} from hz),
      hφ.image_section]

/-- A lift taking `p̃₀` to `z`, `g span(p₀, e₁) = P`, takes `c̃` of record onto the component of `z` in
`π⁻¹(X ∩ P)`. -/
theorem image_adsInstLift (hφ : IsAdsLift g φ) {P : Submodule ℝ (KAmb 2)} (hP : kMap g adsInstP = P)
    {z : AdSCover 2} (hz : φ (adsCentre 0) = z) :
    φ '' adsInstLift = connectedComponentIn {w | (adsCover w : KAmb 2) ∈ kSection (-1) P} z := by
  rw [← connectedComponentIn_adsInstP, φ.image_connectedComponentIn
    (show adsCentre 0 ∈ {w : AdSCover 2 | (adsCover w : KAmb 2) ∈ kSection (-1) adsInstP} from
      adsInst_conjugate.2.1.2), hφ.image_section, hP, hz]

end IsAdsLift

/-- `g span(p₀, e₁) = P` when `g p₀, g e₁ ∈ P` and `dim P = 2`. -/
theorem kMap_adsInstP_eq {g : kGroup (-1) 2} {P : Submodule ℝ (KAmb 2)} (hP2 : finrank ℝ P = 2)
    (h0 : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) ∈ P)
    (h1 : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1 ∈ P) : kMap g adsInstP = P := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [finrank_kMap, finrank_adsInstP, hP2])
  rw [kMap, adsInstP_eq, Submodule.map_span_le]
  rintro _ (rfl | rfl)
  · exact h0
  · exact h1

/-- **A unit tangent vector** of a space-like 2-plane at each of its points in `X₋₁`. -/
theorem exists_unit_tangent {P : Submodule ℝ (KAmb 2)} (hP2 : finrank ℝ P = 2)
    (hP : IsKSpacelikePlane (-1) P) {p : KAmb 2} (hp : p ∈ kSection (-1) P) :
    ∃ v ∈ P, kForm (-1) v = -1 ∧ kPolar (-1) p v = 0 := by
  obtain ⟨w, hw, hw0⟩ := exists_ne_zero_mem_kTangentAt hP2 hp.1 hp.2
  obtain ⟨hwP, hpw⟩ := mem_kTangentAt.1 hw
  have hF : kForm (-1) w < 0 := ((kMetric_sign (by norm_num) w).1).1
    (((kPlane_type_iff (by norm_num) hP2 hp hw hw0).1).1 hP)
  refine ⟨(√(-kForm (-1) w))⁻¹ • w, P.smul_mem _ hwP, ?_, ?_⟩
  · rw [kForm_smul_eq, inv_pow, Real.sq_sqrt (by linarith)]
    have := hF.ne
    rw [inv_neg, neg_mul, inv_mul_cancel₀ this]
  · rw [← kPolarBil_apply, map_smul, kPolarBil_apply, hpw, smul_zero]

/-- **(1), at one point.** For a space-like 2-plane `P` and `z ∈ π⁻¹(X ∩ P)`, some `g ∈ G₋₁` has a
lift `φ` with `φ p̃₀ = z`, `g span(p₀, e₁) = P` and `φ(c̃) =` the component of `z`. -/
theorem exists_isAdsLift_plane {P : Submodule ℝ (KAmb 2)} (hP2 : finrank ℝ P = 2)
    (hP : IsKSpacelikePlane (-1) P) {z : AdSCover 2} (hz : (adsCover z : KAmb 2) ∈ kSection (-1) P) :
    ∃ (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2), IsAdsLift g φ ∧ φ (adsCentre 0) = z ∧
      kMap g adsInstP = P ∧
      φ '' adsInstLift = connectedComponentIn {w | (adsCover w : KAmb 2) ∈ kSection (-1) P} z := by
  obtain ⟨v, hvP, hv, hpv⟩ := exists_unit_tangent hP2 hP hz
  obtain ⟨g, h0, h1⟩ := exists_kGroup_frame hz.1 hv hpv
  obtain ⟨φ, hφ, hφz⟩ := exists_isAdsLift g (z₀ := adsCentre 0) (e₀ := z) (adsCover_eq_smul_centre h0.symm)
  have hmap := kMap_adsInstP_eq hP2 (h0 ▸ hz.2) (h1 ▸ hvP)
  exact ⟨g, φ, hφ, hφz, hmap, hφ.image_adsInstLift hmap hφz⟩

/-- **Every space-like geodesic of `ũAdS₃` is the image of `c̃` of record by an isometry, and
conversely.** -/
theorem isAdsSpacelikeGeod_iff_exists_lift {c : Set (AdSCover 2)} :
    IsAdsSpacelikeGeod c ↔
      ∃ (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2), IsAdsLift g φ ∧ φ '' adsInstLift = c := by
  constructor
  · rintro ⟨P, hP2, hP, z, hz, rfl⟩
    obtain ⟨g, φ, hφ, -, -, h⟩ := exists_isAdsLift_plane hP2 hP hz
    exact ⟨g, φ, hφ, h⟩
  · rintro ⟨g, φ, hφ, rfl⟩
    exact hφ.isAdsSpacelikeGeod isAdsSpacelikeGeod_adsInstLift

/-- **`c₊` is a space-like geodesic** (l.485, l.1213–1214). -/
theorem IsAdsSpacelikeGeod.adsConjGeod {c : Set (AdSCover 2)} (hc : IsAdsSpacelikeGeod c) :
    IsAdsSpacelikeGeod (adsConjGeod c) := by
  obtain ⟨ν, hν, h⟩ := exists_isAdsLift_adsNegLift
  have : GX.adsConjGeod c = ν '' c := image_congr fun z _ => (h z).symm
  rw [this]
  exact hν.isAdsSpacelikeGeod hc

/-- **The complete geodesics, parametrised**: `c` is a space-like geodesic of `ũAdS₃` iff it is the
range of a continuous lift `γ : ℝ → ũAdS₃` of a unit-speed space-like geodesic
`s ↦ cosh s · p + sinh s · v` of `X₋₁` (`p ∈ X₋₁`, `F₋₁(v) = −1`, `v ⟂ p`), defined for all `s`. -/
theorem isAdsSpacelikeGeod_iff_exists_curve {c : Set (AdSCover 2)} :
    IsAdsSpacelikeGeod c ↔ ∃ p v : KAmb 2, p ∈ kModel (-1) 2 ∧ kForm (-1) v = -1 ∧
      kPolar (-1) p v = 0 ∧ ∃ γ : ℝ → AdSCover 2, Continuous γ ∧
        (∀ s, (adsCover (γ s) : KAmb 2) = Real.cosh s • p + Real.sinh s • v) ∧ c = range γ := by
  have hinst : ∀ (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2), IsAdsLift g φ →
      Continuous (fun s => φ (adsGeodPt (Real.sinh s))) ∧
      (∀ s, (adsCover (φ (adsGeodPt (Real.sinh s))) : KAmb 2) =
        Real.cosh s • (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) +
          Real.sinh s • (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1) ∧
      φ '' adsInstLift = range fun s => φ (adsGeodPt (Real.sinh s)) := by
    intro g φ hφ
    refine ⟨φ.continuous.comp (continuous_adsGeodPt.comp Real.continuous_sinh), fun s => ?_, ?_⟩
    · rw [hφ.coe, adsCover_adsGeodPt_sinh, map_add, map_smul, map_smul]
    · rw [adsInstLift_eq_range, ← range_comp]
      ext w; constructor
      · rintro ⟨b, rfl⟩; exact ⟨Real.arsinh b, by simp⟩
      · rintro ⟨s, rfl⟩; exact ⟨Real.sinh s, rfl⟩
  constructor
  · intro hc
    obtain ⟨g, φ, hφ, rfl⟩ := isAdsSpacelikeGeod_iff_exists_lift.1 hc
    obtain ⟨h1, h2, h3⟩ := hinst g φ hφ
    refine ⟨_, _, kGroup_mem_kModel g.2 (kBase_mem _), ?_, ?_, _, h1, h2, h3⟩
    · rw [kForm_kGroup]; simp [kForm, adsBTZE1, Causal.Flat.minkQ, eSp]
    · rw [kPolar_kGroup, kPolar_kBase]; rfl
  · rintro ⟨p, v, hp, hv, hpv, γ, hγ, hγs, rfl⟩
    obtain ⟨g, h0, h1⟩ := exists_kGroup_frame hp hv hpv
    have hγ0 : (adsCover (γ 0) : KAmb 2) = p := by simpa using hγs 0
    obtain ⟨φ, hφ, hφz⟩ := exists_isAdsLift g (z₀ := adsCentre 0) (e₀ := γ 0)
      (adsCover_eq_smul_centre (hγ0.trans h0.symm))
    obtain ⟨k1, k2, k3⟩ := hinst g φ hφ
    have he : γ = fun s => φ (adsGeodPt (Real.sinh s)) :=
      isCoveringMap_adsCover.eq_of_comp_eq hγ k1
        (funext fun s => Subtype.ext ((hγs s).trans
          (((k2 s).trans (by rw [h0, h1])).symm))) 0
        (by simp only [Real.sinh_zero]; rw [← adsCentre_zero_eq, hφz])
    rw [he, ← k3]
    exact hφ.isAdsSpacelikeGeod isAdsSpacelikeGeod_adsInstLift

/-! ## 5. The general `γ₀`: the pointwise stabiliser of a general `c`, and the orientation of `c` -/

theorem kBase_mem_adsInstP : kBase 2 ∈ adsInstP := Submodule.subset_span (by simp)

theorem adsBTZE1_mem_adsInstP : adsBTZE1 ∈ adsInstP := by
  rw [adsInstP_eq]; exact Submodule.subset_span (by simp)

/-- If `γ ∈ G₋₁` fixes `g (π z)` for every `z ∈ c̃` of record, it fixes `g p₀` and `g e₁`. -/
theorem apply_eq_of_fix_section {γ g : kGroup (-1) 2}
    (h : ∀ z ∈ adsInstLift, (γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsCover z)) =
      (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsCover z)) :
    (γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2)) =
        (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) ∧
      (γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1) =
        (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1 := by
  have h0 := h (adsCentre 0) adsInst_conjugate.2.1
  rw [adsCover_adsCentre_zero] at h0
  have h1 := h (adsGeodPt (Real.sinh 1)) (by rw [adsInstLift_eq_range]; exact ⟨_, rfl⟩)
  rw [adsCover_adsGeodPt_sinh] at h1
  simp only [map_add, map_smul, h0, add_right_inj] at h1
  exact ⟨h0, smul_right_injective _ (Real.sinh_pos_iff.2 one_pos).ne' h1⟩

/-- **The general `γ₀` in a frame, with the sign.** If `γ ∈ G₋₁`, `γ ≠ 1`, fixes `g p₀` and `g e₁`, there
are `ε = ±1` and `ζ > 0` with `γ = g' γ_ζ g'⁻¹`, `g' = g` for `ε = 1` and `g' = g ρ` for `ε = −1`. In
both cases `g' p₀ = g p₀`, and `g' e₁ = ε g e₁`. -/
theorem exists_conj_of_fix {γ g : kGroup (-1) 2} (hγ : γ ≠ 1)
    (h0 : (γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2)) =
        (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2))
    (h1 : (γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1) =
        (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1) :
    ∃ (g' : kGroup (-1) 2) (ζ : ℝ), 0 < ζ ∧ γ = g' * adsBTZGamma ζ * g'⁻¹ ∧
      (g' = g ∨ g' = g * adsRhoGamma) ∧
      (g' : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) ∧
      ((g' : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1 = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1 ∨
        (g' : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1 = -(g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1) := by
  obtain ⟨η, hη⟩ := exists_adsBTZGamma_of_fix (γ := g⁻¹ * γ * g)
    (by rw [mul_assoc, kGroup_mul_apply, kGroup_mul_apply, h0, kGroup_inv_apply_eq_iff])
    (by rw [mul_assoc, kGroup_mul_apply, kGroup_mul_apply, h1, kGroup_inv_apply_eq_iff])
  have hγη : γ = g * adsBTZGamma η * g⁻¹ := by rw [← hη]; group
  rcases lt_trichotomy η 0 with hn | h | hp
  · refine ⟨g * adsRhoGamma, -η, by linarith, ?_, Or.inr rfl, ?_, Or.inr ?_⟩
    · rw [mul_assoc g adsRhoGamma, adsRhoGamma_mul, neg_neg, hγη]
      group
    · rw [kGroup_mul_apply, adsRhoGamma_apply]; simp [kBase]
    · rw [kGroup_mul_apply, adsRhoGamma_apply, ← map_neg]
      congr 1; simp [adsBTZE1]
  · exact absurd (by rw [hγη, h, adsBTZGamma_zero]; group) hγ
  · exact ⟨g, η, hp, hγη, Or.inl rfl, rfl, Or.inl rfl⟩

/-- **The isometries preserving `c̃`, and the orientation of `c`.** Let `φ` be a lift of `g` with
`φ(c̃) = c̃`. For one `ε = ±1` and one `s`, `φ (0, sinh u · e₁) = (0, sinh (s + εu) · e₁)` for every `u`, and
`g γ_ζ = γ_{εζ} g` for every `ζ`: an isometry preserving `c̃` and its orientation (`ε = 1`) commutes with
every `γ_ζ`; one reversing the orientation of `c̃` (`ε = −1`) conjugates `γ_ζ` to `γ_{−ζ}`. -/
theorem IsAdsLift.preserves_adsInstLift {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2}
    (hφ : IsAdsLift g φ) (hc : φ '' adsInstLift = adsInstLift) :
    ∃ s ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (∀ u, φ (adsGeodPt (Real.sinh u)) = adsGeodPt (Real.sinh (s + ε * u))) ∧
      ∀ ζ, g * adsBTZGamma ζ = adsBTZGamma (ε * ζ) * g := by
  have hmem : ∀ b, ∃ s, φ (adsGeodPt b) = adsGeodPt (Real.sinh s) := fun b => by
    have : φ (adsGeodPt b) ∈ adsInstLift := by
      rw [← hc, adsInstLift_eq_range]; exact ⟨_, ⟨b, rfl⟩, rfl⟩
    rw [adsInstLift_eq_range] at this
    obtain ⟨b', hb'⟩ := this
    exact ⟨Real.arsinh b', by rw [Real.sinh_arsinh, hb']⟩
  obtain ⟨s, hs⟩ := hmem 0
  obtain ⟨s₁, hs₁⟩ := hmem (Real.sinh 1)
  have e0 : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = Real.cosh s • kBase 2 + Real.sinh s • adsBTZE1 := by
    rw [← adsCover_adsCentre_zero, ← hφ.coe, adsCentre_zero_eq, hs, adsCover_adsGeodPt_sinh]
    rw [← adsCentre_zero_eq, adsCover_adsCentre_zero]
  have hs1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.2 one_pos).ne'
  -- `g e₁ = a p₀ + b e₁`
  obtain ⟨a, b, e1⟩ : ∃ a b : ℝ, (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1 = a • kBase 2 + b • adsBTZE1 := by
    have h := hφ.coe (adsGeodPt (Real.sinh 1))
    rw [hs₁, adsCover_adsGeodPt_sinh, adsCover_adsGeodPt_sinh, map_add, map_smul, map_smul, e0] at h
    refine ⟨(Real.cosh s₁ - Real.cosh 1 * Real.cosh s) / Real.sinh 1,
      (Real.sinh s₁ - Real.cosh 1 * Real.sinh s) / Real.sinh 1, ?_⟩
    refine smul_right_injective _ hs1 ?_
    simp only
    rw [← sub_eq_iff_eq_add'] at h
    rw [← h, smul_add (Real.sinh 1), smul_smul (Real.sinh 1), smul_smul (Real.sinh 1),
      mul_div_cancel₀ _ hs1, mul_div_cancel₀ _ hs1]
    module
  have q0 : ∀ x y : ℝ, kForm (-1) (x • kBase 2 + y • adsBTZE1) = x ^ 2 - y ^ 2 := fun x y => by
    simp only [kForm, minkQ_coords]
    simp [kBase, adsBTZE1, eSp]; ring
  have p0 : ∀ x y x' y' : ℝ, kPolar (-1) (x • kBase 2 + y • adsBTZE1)
      (x' • kBase 2 + y' • adsBTZE1) = x * x' - y * y' := fun x y x' y' => by
    simp only [kPolar, minkB_coords]
    simp [kBase, adsBTZE1, eSp]; ring
  have hF : a ^ 2 - b ^ 2 = -1 := by
    rw [← q0, ← e1, kForm_kGroup]; simp [kForm, adsBTZE1, Causal.Flat.minkQ, eSp]
  have hO : Real.cosh s * a - Real.sinh s * b = 0 := by
    rw [← p0, ← e0, ← e1, kPolar_kGroup, kPolar_kBase]; rfl
  have hcs := Real.cosh_sq_sub_sinh_sq s
  set ε := b * Real.cosh s - a * Real.sinh s with hε
  have ha : a = ε * Real.sinh s := by
    rw [hε]; linear_combination (-a) * hcs + Real.cosh s * hO
  have hb : b = ε * Real.cosh s := by
    rw [hε]; linear_combination (-b) * hcs + Real.sinh s * hO
  have hε2 : ε ^ 2 = 1 := by
    rw [ha, hb] at hF; linear_combination (-ε ^ 2) * hcs - hF
  have hε1 : ε = 1 ∨ ε = -1 := 
    sq_eq_sq_iff_eq_or_eq_neg.1 (hε2.trans (one_pow 2).symm)
  have hu : ∀ u, φ (adsGeodPt (Real.sinh u)) = adsGeodPt (Real.sinh (s + ε * u)) := by
    intro u
    obtain ⟨s', hs'⟩ := hmem (Real.sinh u)
    rw [hs']
    have h := hφ.coe (adsGeodPt (Real.sinh u))
    rw [hs', adsCover_adsGeodPt_sinh, adsCover_adsGeodPt_sinh, map_add, map_smul, map_smul, e0, e1,
      ha, hb] at h
    have h2 : Real.sinh s' = Real.cosh u * Real.sinh s + Real.sinh u * (ε * Real.cosh s) := by
      have := congrArg (fun q : KAmb 2 => q.2.2 0) h
      simpa [kBase, adsBTZE1, eSp] using this
    have h3 : Real.sinh (s + ε * u) = Real.sinh s' := by
      rw [h2, Real.sinh_add]
      rcases hε1 with h | h <;> rw [h] <;> simp <;> ring
    rw [h3]
  refine ⟨s, ε, hε1, hu, fun ζ => ?_⟩
  -- `h = τ_{−s} g` fixes `p₀` and maps `e₁` to `ε e₁`
  have t0 : ∀ x y : ℝ, (adsTauGamma (-s) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (x • kBase 2 + y • adsBTZE1) =
      (Real.cosh s * x - Real.sinh s * y) • kBase 2 +
        (Real.cosh s * y - Real.sinh s * x) • adsBTZE1 := fun x y => by
    rw [adsTauGamma_apply]
    refine Prod.ext ?_ (mink3_ext ?_ ?_ ?_) <;> simp [kBase, adsBTZE1, eSp] <;> ring
  have k0 : ((adsTauGamma (-s) * g : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = kBase 2 := by
    rw [kGroup_mul_apply, e0, t0, show Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s = 1 by
      linarith, show Real.cosh s * Real.sinh s - Real.sinh s * Real.cosh s = 0 by ring]
    simp
  have k1 : ((adsTauGamma (-s) * g : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1 =
      ε • adsBTZE1 := by
    rw [kGroup_mul_apply, e1, t0, ha, hb,
      show Real.cosh s * (ε * Real.sinh s) - Real.sinh s * (ε * Real.cosh s) = 0 by ring,
      show Real.cosh s * (ε * Real.cosh s) - Real.sinh s * (ε * Real.sinh s) = ε by
        linear_combination ε * hcs]
    simp
  have hg : g = adsTauGamma s * (adsTauGamma (-s) * g) := by
    have := adsTauGamma_neg_mul (-s)
    rw [neg_neg] at this
    rw [← mul_assoc, this, one_mul]
  have key : (adsTauGamma (-s) * g) * adsBTZGamma ζ =
      adsBTZGamma (ε * ζ) * (adsTauGamma (-s) * g) := by
    set h := adsTauGamma (-s) * g
    rcases hε1 with h1 | h1
    · rw [h1, one_smul] at k1
      obtain ⟨α, hα⟩ := exists_adsBTZGamma_of_fix k0 k1
      rw [hα, h1, one_mul, ← adsBTZGamma_add, ← adsBTZGamma_add, add_comm]
    · obtain ⟨α, hα⟩ := exists_adsBTZGamma_of_fix (γ := adsRhoGamma * h)
        (by rw [kGroup_mul_apply, k0, adsRhoGamma_apply]; simp [kBase])
        (by rw [kGroup_mul_apply, k1, adsRhoGamma_apply, h1]; simp [adsBTZE1])
      have hh : h = adsRhoGamma * adsBTZGamma α := by
        rw [← hα, ← mul_assoc, adsRhoGamma_mul_self, one_mul]
      rw [hh, h1, neg_one_mul, mul_assoc, ← adsBTZGamma_add, add_comm, adsBTZGamma_add, ← mul_assoc,
        adsRhoGamma_mul, mul_assoc]
  rw [hg, mul_assoc, key, ← mul_assoc, adsTauGamma_comm, mul_assoc]

/-- **`ζ > 0` is an invariant of `(c, γ₀)`**: if `g γ_ζ g⁻¹ = g' γ_{ζ'} g'⁻¹`, `ζ, ζ' > 0`, with lifts of `g`,
`g'` taking `c̃` to the same geodesic, then `ζ = ζ'`. -/
theorem adsBTZGamma_zeta_unique {g g' : kGroup (-1) 2} {φ φ' : AdSCover 2 ≃ₜ AdSCover 2} (hφ : IsAdsLift g φ)
    (hφ' : IsAdsLift g' φ') (hc : φ '' adsInstLift = φ' '' adsInstLift) {ζ ζ' : ℝ} (hζ : 0 < ζ)
    (hζ' : 0 < ζ') (h : g * adsBTZGamma ζ * g⁻¹ = g' * adsBTZGamma ζ' * g'⁻¹) : ζ = ζ' := by
  have hψ := hφ.trans hφ'.symm
  obtain ⟨-, ε, hε, -, hcomm⟩ := hψ.preserves_adsInstLift (by
    change (φ'.symm ∘ φ) '' adsInstLift = adsInstLift
    rw [image_comp, hc, ← image_comp, Homeomorph.symm_comp_self, image_id])
  have h2 : adsBTZGamma ζ' = adsBTZGamma (ε * ζ) := by
    have e1 : g'⁻¹ * g * adsBTZGamma ζ = adsBTZGamma ζ' * (g'⁻¹ * g) := by
      have : g'⁻¹ * (g * adsBTZGamma ζ * g⁻¹) * g = g'⁻¹ * (g' * adsBTZGamma ζ' * g'⁻¹) * g := by rw [h]
      calc g'⁻¹ * g * adsBTZGamma ζ = g'⁻¹ * (g * adsBTZGamma ζ * g⁻¹) * g := by group
        _ = _ := this
        _ = _ := by group
    exact mul_right_cancel (e1.symm.trans (hcomm ζ))
  have h3 := adsBTZGamma_injective h2
  rcases hε with rfl | rfl
  · linarith
  · linarith

/-- **(2) The general `γ₀`.** Let `P` be a space-like 2-plane, `γ ∈ G₋₁`, `γ ≠ 1`, fixing `X ∩ P`
pointwise, and `z` a point over `X ∩ P`. Then for one `ζ > 0`, `γ = g γ_ζ g⁻¹` for some `g ∈ G₋₁` with a lift
`φ` taking `p̃₀` to `z` and `c̃` onto the component of `z` in `π⁻¹(X ∩ P)`; and `ζ` is the same for all such
`(g, φ)`. -/
theorem exists_conj_adsBTZGamma {P : Submodule ℝ (KAmb 2)} (hP2 : finrank ℝ P = 2)
    (hP : IsKSpacelikePlane (-1) P) {γ : kGroup (-1) 2} (hγ : γ ≠ 1)
    (hfix : ∀ q ∈ kSection (-1) P, (γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) q = q)
    {z : AdSCover 2} (hz : (adsCover z : KAmb 2) ∈ kSection (-1) P) :
    ∃ ζ : ℝ, 0 < ζ ∧
      (∃ (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2), IsAdsLift g φ ∧ φ (adsCentre 0) = z ∧
        φ '' adsInstLift = connectedComponentIn {w | (adsCover w : KAmb 2) ∈ kSection (-1) P} z ∧
        γ = g * adsBTZGamma ζ * g⁻¹) ∧
      ∀ (ζ' : ℝ) (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2), 0 < ζ' → IsAdsLift g φ →
        φ '' adsInstLift = connectedComponentIn {w | (adsCover w : KAmb 2) ∈ kSection (-1) P} z →
        γ = g * adsBTZGamma ζ' * g⁻¹ → ζ' = ζ := by
  obtain ⟨g, φ, hφ, hφz, hmap, himg⟩ := exists_isAdsLift_plane hP2 hP hz
  obtain ⟨h0, h1⟩ := apply_eq_of_fix_section (γ := γ) (g := g) fun w hw => by
    rw [← hφ.coe]
    refine hfix _ ?_
    have : φ w ∈ connectedComponentIn {w | (adsCover w : KAmb 2) ∈ kSection (-1) P} z := by
      rw [← himg]; exact mem_image_of_mem φ hw
    exact (connectedComponentIn_subset _ _ this :
      φ w ∈ {w | (adsCover w : KAmb 2) ∈ kSection (-1) P})
  obtain ⟨g', ζ, hζ, hγ', -, k0, k1⟩ := exists_conj_of_fix hγ h0 h1
  have hb : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = (adsCover z : KAmb 2) := by
    rw [← adsCover_adsCentre_zero, ← hφ.coe, hφz]
  obtain ⟨φ', hφ', hφ'z⟩ := exists_isAdsLift g' (z₀ := adsCentre 0) (e₀ := z)
    (adsCover_eq_smul_centre (by rw [k0, hb]))
  have hE : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1 ∈ P := by
    rw [← hmap]; exact mem_kMap.2 adsBTZE1_mem_adsInstP
  have hmap' : kMap g' adsInstP = P := kMap_adsInstP_eq hP2 (by rw [k0, hb]; exact hz.2) (by
    rcases k1 with k1 | k1 <;> rw [k1]
    · exact hE
    · exact P.neg_mem hE)
  have himg' := hφ'.image_adsInstLift hmap' hφ'z
  exact ⟨ζ, hζ, ⟨g', φ', hφ', hφ'z, himg', hγ'⟩, fun ζ' g₁ φ₁ hζ' hφ₁ h₁ h₂ =>
    adsBTZGamma_zeta_unique hφ₁ hφ' (h₁.trans himg'.symm) hζ' hζ (h₂.symm.trans hγ')⟩

/-! ## 6. Complements at the geodesic of record -/

/-- `γ_a V_φ = V_{φ + a}`. -/
theorem kMap_adsBTZGamma_planeSub (a φ : ℝ) :
    kMap (adsBTZGamma a) (adsBTZPlaneSub φ) = adsBTZPlaneSub (φ + a) := by
  have key : ∀ q, (adsBTZGamma a : KAmb 2 ≃ₗ[ℝ] KAmb 2) q ∈ adsBTZPlaneSub (φ + a) ↔
      q ∈ adsBTZPlaneSub φ := fun q => by
    have h := Real.cosh_sq_sub_sinh_sq a
    have ht : ((adsBTZGamma a : KAmb 2 ≃ₗ[ℝ] KAmb 2) q).2.1 =
        Real.cosh a * q.2.1 + Real.sinh a * q.2.2 1 := by rw [adsBTZGamma_apply]
    have hy : ((adsBTZGamma a : KAmb 2 ≃ₗ[ℝ] KAmb 2) q).2.2 1 =
        Real.cosh a * q.2.2 1 + Real.sinh a * q.2.1 := by rw [adsBTZGamma_apply]; simp; ring
    rw [mem_adsBTZPlaneSub, mem_adsBTZPlaneSub, ht, hy, Real.sinh_add, Real.cosh_add]
    have e : (Real.cosh a * q.2.1 + Real.sinh a * q.2.2 1) *
        (Real.sinh φ * Real.cosh a + Real.cosh φ * Real.sinh a) -
        (Real.cosh a * q.2.2 1 + Real.sinh a * q.2.1) *
        (Real.cosh φ * Real.cosh a + Real.sinh φ * Real.sinh a) =
        q.2.1 * Real.sinh φ - q.2.2 1 * Real.cosh φ := by
      linear_combination (q.2.1 * Real.sinh φ - q.2.2 1 * Real.cosh φ) * h
    rw [e]
  ext q
  constructor
  · rintro ⟨q', hq', rfl⟩; exact (key q').2 hq'
  · intro hq
    refine ⟨(adsBTZGamma a : KAmb 2 ≃ₗ[ℝ] KAmb 2).symm q, (key _).1 ?_, ?_⟩
    · rwa [LinearEquiv.apply_symm_apply]
    · exact LinearEquiv.apply_symm_apply _ q

/-- `ρ V_φ = V_{−φ}`. -/
theorem kMap_adsRhoGamma_planeSub (φ : ℝ) :
    kMap adsRhoGamma (adsBTZPlaneSub φ) = adsBTZPlaneSub (-φ) := by
  have key : ∀ q, (adsRhoGamma : KAmb 2 ≃ₗ[ℝ] KAmb 2) q ∈ adsBTZPlaneSub (-φ) ↔
      q ∈ adsBTZPlaneSub φ := fun q => by
    rw [mem_adsBTZPlaneSub, mem_adsBTZPlaneSub, adsRhoGamma_apply, Real.sinh_neg, Real.cosh_neg]
    simp only [PiLp.neg_apply]
    constructor <;> intro h <;> linarith
  ext q
  constructor
  · rintro ⟨q', hq', rfl⟩; exact (key q').2 hq'
  · intro hq
    refine ⟨(adsRhoGamma : KAmb 2 ≃ₗ[ℝ] KAmb 2).symm q, (key _).1 ?_, ?_⟩
    · rwa [LinearEquiv.apply_symm_apply]
    · exact LinearEquiv.apply_symm_apply _ q

theorem finrank_adsWedgeH (s : ℝ) : finrank ℝ (adsWedgeH s) = 3 := by
  set f := kPolarBil (-1) 2 (adsWedgeNormal s)
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 (fun x => ⟨((0 : ℝ), (x, (0 : EuclideanSpace ℝ (Fin 2)))), by
      simp [f, kPolar_adsWedgeNormal]⟩), finrank_top, Module.finrank_self, finrank_kAmb] at h1
  have h2 : finrank ℝ (LinearMap.ker f) = 3 := by omega
  exact h2

/-- `ρ` exchanges the two light-like planes through `c`: `ρ H_s = H_{−s}`. -/
theorem kMap_adsRhoGamma_adsWedgeH (s : ℝ) :
    kMap adsRhoGamma (adsWedgeH s) = adsWedgeH (-s) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_
    (by rw [finrank_kMap, finrank_adsWedgeH, finrank_adsWedgeH])
  rintro _ ⟨q, hq, rfl⟩
  have h := mem_adsWedgeH.1 hq
  rw [mem_adsWedgeH]
  change q.2.1 = -s * (-q.2.2) 1
  rw [h, PiLp.neg_apply]; ring

theorem adsWedgeH_one_ne : adsWedgeH 1 ≠ adsWedgeH (-1) := by
  intro h
  have h1 : ((0 : ℝ), ((1 : ℝ), eSp 1)) ∈ adsWedgeH 1 := mem_adsWedgeH.2 (by simp [eSp])
  rw [h, mem_adsWedgeH] at h1
  simp [eSp] at h1
  linarith

/-- The light-like planes `H_{±1}` contain `c̃` of record. -/
theorem adsInstLift_subset_adsWedgeH (s : ℝ) :
    ∀ z ∈ adsInstLift, (adsCover z : KAmb 2) ∈ kSection (-1) (adsWedgeH s) := by
  intro z hz
  rw [adsInstLift_eq_range] at hz
  obtain ⟨b, rfl⟩ := hz
  rw [adsCover_mem_kSection_iff, mem_adsWedgeH, coe_adsCover, adsCoverMap_adsGeodPt]
  simp [eSp]

/-- **The light-like totally geodesic planes through `c̃` of record are `H₁` and `H₋₁`** (l.1197–1198). -/
theorem eq_adsWedgeH {V : Submodule ℝ (KAmb 2)} (h3 : finrank ℝ V = 3)
    (hD : IsKDegenerate (-1) V)
    (hc : ∀ z ∈ adsInstLift, (adsCover z : KAmb 2) ∈ kSection (-1) V) :
    V = adsWedgeH 1 ∨ V = adsWedgeH (-1) := by
  obtain ⟨h0, h1⟩ := adsBTZ_base_mem hc
  obtain ⟨n, hn, hn0, hk⟩ := hD
  have k0 := hk _ h0
  have k1 := hk _ h1
  have k2 := hk _ hn
  simp only [kPolar, minkB_coords] at k0 k1 k2
  simp [kBase, adsBTZE1, eSp] at k0 k1
  rw [k0, k1] at k2
  have k3 : (n.2.1 - n.2.2 1) * (n.2.1 + n.2.2 1) = 0 := by linarith
  have key : ∀ s : ℝ, s ^ 2 = 1 → n.2.2 1 = s * n.2.1 → V = adsWedgeH s := by
    intro s hs hsn
    refine Submodule.eq_of_le_of_finrank_eq (fun w hw => ?_) (h3.trans (finrank_adsWedgeH s).symm)
    have hw' := hk w hw
    simp only [kPolar, minkB_coords] at hw'
    rw [k0, k1, hsn] at hw'
    have ht : n.2.1 ≠ 0 := fun h => hn0 (by
      rw [h, mul_zero] at hsn
      exact Prod.ext k0 (mink3_ext h (by simpa using k1) (by simpa using hsn)))
    rw [mem_adsWedgeH]
    have : n.2.1 * (w.2.1 - s * w.2.2 1) = 0 := by linear_combination hw'
    have := (mul_eq_zero.1 this).resolve_left ht
    linarith
  rcases mul_eq_zero.1 k3 with h | h
  · exact Or.inl (key 1 (by norm_num) (by linarith))
  · exact Or.inr (key (-1) (by norm_num) (by linarith))

/-- `π` is injective on `c̃` of record. -/
theorem injOn_adsCover_adsInstLift : InjOn adsCover adsInstLift := fun z hz w hw h => by
  rw [← adsChartInv_adsCover hz.1, h, adsChartInv_adsCover hw.1]

/-- **The lift of `γ_ζ` fixing one point of `c̃` fixes `c̃` pointwise.** -/
theorem IsAdsLift.fix_adsInstLift {ζ : ℝ} {φ : AdSCover 2 ≃ₜ AdSCover 2}
    (hφ : IsAdsLift (adsBTZGamma ζ) φ) (h0 : φ (adsCentre 0) = adsCentre 0) :
    ∀ w ∈ adsInstLift, φ w = w := by
  have hmap : kMap (adsBTZGamma ζ) adsInstP = adsInstP := kMap_adsInstP_eq finrank_adsInstP
    (by rw [adsBTZGamma_apply_kBase]; exact kBase_mem_adsInstP)
    (by rw [adsBTZGamma_adsBTZE1]; exact adsBTZE1_mem_adsInstP)
  have himg := hφ.image_adsInstLift hmap h0
  rw [connectedComponentIn_adsInstP] at himg
  intro w hw
  refine injOn_adsCover_adsInstLift (himg ▸ mem_image_of_mem φ hw) hw ?_
  rw [hφ]
  rw [adsInstLift_eq_range] at hw
  obtain ⟨b, rfl⟩ := hw
  exact adsBTZGamma_fixes_geod ζ b

/-- **A lift of `γ_ζ` fixing `c̃` pointwise is `adsBTZMap ζ` on `E ∪ c̃ ∪ c̃₊`** (the map of record, defined
there). -/
theorem IsAdsLift.eq_adsBTZMap {ζ : ℝ} {φ : AdSCover 2 ≃ₜ AdSCover 2}
    (hφ : IsAdsLift (adsBTZGamma ζ) φ) (hfix : ∀ w ∈ adsInstLift, φ w = w) {w : AdSCover 2}
    (hw : w ∈ adsGeodDomain ∪ (adsInstLift ∪ adsConjGeod adsInstLift)) : φ w = adsBTZMap ζ w := by
  rcases hw with hw | hw
  · have hc : φ '' adsInstLift = adsInstLift := by
      rw [image_congr hfix, image_id']
    have hE : φ w ∈ adsGeodDomain := by
      have : φ '' adsGeodDomain = adsGeodDomain := by
        rw [adsGeodDomain, image_inter φ.injective, hφ.image_iplus, hφ.image_iminus,
          hφ.image_adsConjGeod, hc]
      rw [← this]; exact mem_image_of_mem φ hw
    exact eq_adsBTZMap_of_adsCover_eq ζ hw hE (hφ w)
  · rw [adsBTZMap_eq_self_of_mem_line ζ hw]
    rcases hw with hw | ⟨z, hz, rfl⟩
    · exact hfix w hw
    · rw [hφ.adsNegLift_comm, hfix z hz]

/-- `P(φ)` is preconnected. -/
theorem isPreconnected_adsBTZHalfPlane (φ : ℝ) : IsPreconnected (adsBTZHalfPlane φ) := by
  have : adsBTZHalfPlane φ = adsBTZLift '' (adsBTZStrip ×ˢ {φ}) := by
    ext w
    constructor
    · rintro ⟨hw, hr⟩
      exact ⟨adsBTZCoord w, ⟨adsBTZCoord_mem hw, hr⟩, adsBTZLift_adsBTZCoord hw⟩
    · rintro ⟨p, ⟨hp, hr⟩, rfl⟩
      have h := adsBTZLift_spec hp
      exact ⟨h.1, (congrArg Prod.snd h.2).trans hr⟩
  rw [this]
  exact ((starConvex_adsBTZStrip.isPathConnected (by simp [adsBTZStrip] :
    (0 : ℝ × ℝ) ∈ adsBTZStrip)).isConnected.isPreconnected.prod isPreconnected_singleton).image _
    continuous_adsBTZLift.continuousOn

/-- `V_φ ∩ V_ψ = span(p₀, e₁)`, `φ ≠ ψ`. -/
theorem adsBTZPlaneSub_inf {φ ψ : ℝ} (h : φ ≠ ψ) :
    adsBTZPlaneSub φ ⊓ adsBTZPlaneSub ψ = adsInstP := by
  ext q
  rw [Submodule.mem_inf, mem_adsBTZPlaneSub, mem_adsBTZPlaneSub]
  constructor
  · rintro ⟨h1, h2⟩
    have hs : Real.sinh (φ - ψ) ≠ 0 := fun h0 => h (by
      have := Real.sinh_injective (h0.trans Real.sinh_zero.symm); linarith)
    have ht : q.2.1 = 0 := by
      have : q.2.1 * Real.sinh (φ - ψ) = 0 := by
        rw [Real.sinh_sub]; linear_combination Real.cosh ψ * h1 - Real.cosh φ * h2
      exact (mul_eq_zero.1 this).resolve_right hs
    have hy : q.2.2 1 = 0 := by
      have : q.2.2 1 * Real.sinh (φ - ψ) = 0 := by
        rw [Real.sinh_sub]; linear_combination Real.sinh ψ * h1 - Real.sinh φ * h2
      exact (mul_eq_zero.1 this).resolve_right hs
    refine mem_kSpan.2 ⟨q.1, q.2.2 0, Prod.ext rfl (mink3_ext ?_ ?_ ?_)⟩ <;> simp [ht, hy, eSp]
  · intro hq
    obtain ⟨a, b, rfl⟩ := mem_kSpan.1 hq
    simp [eSp]

/-- **`P(φ)` is a component of `π⁻¹(V_φ) ∖ π⁻¹(V_ψ)`** (`ψ ≠ φ`): the plane cut along its intersection
with the other plane, which is `π⁻¹(X ∩ P)` (l.1209–1213). -/
theorem connectedComponentIn_adsBTZHalfPlane {φ ψ : ℝ} (h : φ ≠ ψ) {w : AdSCover 2}
    (hw : w ∈ adsBTZHalfPlane φ) :
    connectedComponentIn {w : AdSCover 2 | (adsCover w : KAmb 2) ∈ adsBTZPlaneSub φ ∧
      (adsCover w : KAmb 2) ∉ adsBTZPlaneSub ψ} w = adsBTZHalfPlane φ := by
  have hpi := pi_pos
  set S := {w : AdSCover 2 | (adsCover w : KAmb 2) ∈ adsBTZPlaneSub φ ∧
      (adsCover w : KAmb 2) ∉ adsBTZPlaneSub ψ}
  have hS : ∀ v ∈ S, Real.sin v.angle ≠ 0 := by
    rintro v ⟨h1, h2⟩ h0
    have ht : (adsCoverMap v).2.1 = 0 := by simp [adsCoverMap, h0]
    have hy : (adsCoverMap v).2.2 1 = 0 := by
      have := mem_adsBTZPlaneSub.1 h1
      rw [coe_adsCover, ht] at this
      have : (adsCoverMap v).2.2 1 * Real.cosh φ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (Real.cosh_pos φ).ne'
    exact h2 (mem_adsBTZPlaneSub.2 (by rw [coe_adsCover, ht, hy]; ring))
  have hsub : adsBTZHalfPlane φ ⊆ S := by
    intro v hv
    rw [← adsBTZPlaneSub_inter] at hv
    refine ⟨hv.2, fun h2 => ?_⟩
    have := (adsBTZPlaneSub_inter ψ).subset ⟨hv.1, h2⟩
    rw [adsBTZPlaneSub_inter] at hv
    exact h (hv.2.symm.trans this.2)
  refine Subset.antisymm ?_ ((isPreconnected_adsBTZHalfPlane φ).subset_connectedComponentIn hw hsub)
  have hθ := (mem_adsGeodDomain_iff w).1 hw.1
  have hA : IsOpen {v : AdSCover 2 | 0 < v.angle ∧ v.angle < π} :=
    (isOpen_lt continuous_const continuous_angle).inter (isOpen_lt continuous_angle continuous_const)
  have hB : IsOpen {v : AdSCover 2 | v.angle < 0 ∨ π < v.angle} :=
    (isOpen_lt continuous_angle continuous_const).union (isOpen_lt continuous_const continuous_angle)
  have h1 := isPreconnected_connectedComponentIn.subset_left_of_subset_union (s :=
    connectedComponentIn S w) hA hB (by
      rw [Set.disjoint_left]; rintro v ⟨h1, h2⟩ (h | h) <;> linarith)
    (fun v hv => by
      have hs := hS v (connectedComponentIn_subset _ _ hv)
      rcases lt_trichotomy v.angle 0 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact absurd (by rw [h, Real.sin_zero]) hs
      rcases lt_trichotomy v.angle π with h' | h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact absurd (by rw [h', Real.sin_pi]) hs
      · exact Or.inr (Or.inr h')) ⟨w, mem_connectedComponentIn (hsub hw), hθ.1, hθ.2.1⟩
  intro v hv
  have hvS := connectedComponentIn_subset _ _ hv
  rw [← adsBTZPlaneSub_angle]
  exact ⟨(h1 hv).1, (h1 hv).2, hvS.1⟩

/-- **`P(φ)` is bounded by `c̃` and `c̃₊`**: its closure in `ũAdS₃` is `P(φ) ∪ c̃ ∪ c̃₊` (l.1211). -/
theorem closure_adsBTZHalfPlane (φ : ℝ) :
    closure (adsBTZHalfPlane φ) = adsBTZHalfPlane φ ∪ (adsInstLift ∪ adsConjGeod adsInstLift) := by
  have hpi := pi_pos
  apply Subset.antisymm
  · set K : Set (AdSCover 2) := {w | 0 ≤ w.angle ∧ w.angle ≤ π ∧
      (adsCoverMap w).2.1 * Real.sinh φ - w.space 1 * Real.cosh φ = 0}
    have hK : IsClosed K := by
      have hc : Continuous fun w : AdSCover 2 => (adsCoverMap w).2.1 :=
        continuous_snd.fst.comp continuous_adsCoverMap
      have hy : Continuous fun w : AdSCover 2 => w.space 1 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_space
      exact (isClosed_le continuous_const continuous_angle).inter
        ((isClosed_le continuous_angle continuous_const).inter
          (isClosed_eq ((hc.mul continuous_const).sub (hy.mul continuous_const)) continuous_const))
    have hsub : adsBTZHalfPlane φ ⊆ K := by
      intro w hw
      rw [← adsBTZPlaneSub_angle] at hw
      exact ⟨hw.1.le, hw.2.1.le, mem_adsBTZPlaneSub.1 hw.2.2⟩
    intro w hw
    obtain ⟨h0, h1, h2⟩ := closure_minimal hsub hK hw
    by_cases hθ : 0 < w.angle ∧ w.angle < π
    · left
      rw [← adsBTZPlaneSub_angle]
      exact ⟨hθ.1, hθ.2, mem_adsBTZPlaneSub.2 h2⟩
    · right
      have he : w.angle = 0 ∨ w.angle = π := by
        by_contra hne; push Not at hne
        exact hθ ⟨lt_of_le_of_ne h0 (Ne.symm hne.1), lt_of_le_of_ne h1 hne.2⟩
      have ht : (adsCoverMap w).2.1 = 0 := by
        rcases he with h | h <;> simp [adsCoverMap, h]
      rw [ht] at h2
      have hy : w.space 1 = 0 := by
        have : w.space 1 * Real.cosh φ = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (Real.cosh_pos φ).ne'
      have hsp := adsBTZ_space_eq hy
      rw [adsConjGeod_adsInstLift_eq_range, adsInstLift_eq_range]
      rcases he with h | h
      · exact Or.inl ⟨w.space 0, ext_iff'.2 ⟨by simp [adsGeodPt, h], by simp [adsGeodPt, ← hsp]⟩⟩
      · exact Or.inr ⟨w.space 0, ext_iff'.2 ⟨by simp [h], by simp [← hsp]⟩⟩
  · refine union_subset subset_closure ?_
    have key : ∀ (b ε : ℝ), (ε = 1 ∨ ε = -1) →
        mk (Real.arccos ε) (b • eSp 0) ∈ closure (adsBTZHalfPlane φ) := by
      intro b ε hε
      have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hb : 0 ≤ 1 + b ^ 2 := by positivity
      set g : ℝ → AdSCover 2 := fun s => adsBTZLift ((s * (ε * √(1 + b ^ 2)), b), φ)
      have hg : Continuous g :=
        continuous_adsBTZLift.comp (((continuous_id.mul continuous_const).prodMk
          continuous_const).prodMk continuous_const)
      have hmaps : MapsTo g (Ioo 0 1) (adsBTZHalfPlane φ) := by
        intro s hs
        have h := adsBTZLift_spec (p := ((s * (ε * √(1 + b ^ 2)), b), φ)) (by
          show (s * (ε * √(1 + b ^ 2))) ^ 2 - b ^ 2 < 1
          rw [mul_pow, mul_pow, hε2, one_mul, Real.sq_sqrt hb]
          have : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
          nlinarith)
        exact ⟨h.1, congrArg Prod.snd h.2⟩
      have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
      have := map_mem_closure hg h1 hmaps
      rwa [show g 1 = _ by simp only [g, one_mul]; exact adsBTZLift_edge b φ hε] at this
    rw [adsConjGeod_adsInstLift_eq_range, adsInstLift_eq_range]
    rintro _ (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · have := key b 1 (Or.inl rfl)
      rwa [Real.arccos_one] at this
    · have := key b (-1) (Or.inr rfl)
      rwa [Real.arccos_neg_one] at this

/-! ## 7. The data `(c, c₊, P₁, P₂, Q₁, Q₂, W, D, γ₀)` of l.1195–1223 and l.1370–1372 -/

/-- **The data of l.1370–1372**: a space-like geodesic `c` of `ũAdS₃`, a time-like totally geodesic plane
`Q₁` (the lifted plane `π⁻¹(X ∩ Q₁)`) containing `c`, and an isometry `γ₀ ≠ id` of `ũAdS₃`, the lift of
`γ ∈ G₋₁`, fixing every point of `c`. The other data are defined from these. -/
@[ext] structure AdSBTZData where
  /-- The space-like geodesic `c`. -/
  c : Set (AdSCover 2)
  isGeod : IsAdsSpacelikeGeod c
  /-- The 3-plane of the time-like totally geodesic plane `Q₁`. -/
  Q₁ : Submodule ℝ (KAmb 2)
  finrank_Q₁ : finrank ℝ Q₁ = 3
  timelike_Q₁ : IsKTimelikeTGPlane (-1) Q₁
  c_subset_Q₁ : ∀ z ∈ c, (adsCover z : KAmb 2) ∈ kSection (-1) Q₁
  /-- The linear part of `γ₀`. -/
  γ : kGroup (-1) 2
  /-- The isometry `γ₀` of `ũAdS₃`. -/
  γ₀ : AdSCover 2 ≃ₜ AdSCover 2
  isLift : IsAdsLift γ γ₀
  ne_refl : γ₀ ≠ Homeomorph.refl _
  fix : ∀ z ∈ c, γ₀ z = z

namespace AdSBTZData

variable (D : AdSBTZData)

/-- **`c₊`**, the set of the first conjugate points in the future of the points of `c`
(`adsConjGeod_eq_firstConj`; l.485, l.1213–1214). -/
def cf : Set (AdSCover 2) := adsConjGeod D.c

/-- **`E = I⁺(c) ∩ I⁻(c₊)`** (l.1379–1380). -/
def E : Set (AdSCover 2) :=
  adsCoverCausality.Iplus ⊤ D.c ∩ adsCoverCausality.Iminus ⊤ D.cf

/-- **`P₁ = E ∩ Q₁`** (the reading of record, `GX.BBS.AdSBTZFundamental`). -/
def P₁ : Set (AdSCover 2) := D.E ∩ {w | (adsCover w : KAmb 2) ∈ D.Q₁}

/-- `Q₂ = γ₀ Q₁`. -/
def Q₂ : Submodule ℝ (KAmb 2) := kMap D.γ D.Q₁

/-- **`P₂ = E ∩ Q₂`**; it is `γ₀ P₁` (`image_P₁`). -/
def P₂ : Set (AdSCover 2) := D.E ∩ {w | (adsCover w : KAmb 2) ∈ D.Q₂}

/-- **The cut** `c ∪ c₊ ∪ P₁ ∪ P₂` (l.1216). -/
def cut : Set (AdSCover 2) := D.c ∪ D.cf ∪ D.P₁ ∪ D.P₂

/-- **`W`**: the points off the cut whose component lies in the future of `c` and the past of `c₊`
(l.1218–1219). It is one component, the only one with this property (`isComponent_W_iff`). -/
def W : Set (AdSCover 2) := {w | w ∈ D.cutᶜ ∧ connectedComponentIn D.cutᶜ w ⊆ D.E}

/-- **`D`**, « the other component » (l.1219–1220): the points off the cut and off `W`. -/
def other : Set (AdSCover 2) := {w | w ∈ D.cutᶜ ∧ w ∉ D.W}

/-- **The gluing relation**: `p ∼ γ₀ p`, `p ∈ P₁`, on the closure of `W` (l.1371–1372; DEC-315). -/
def glueRel (x y : closure D.W) : Prop := (x : AdSCover 2) ∈ D.P₁ ∧ (y : AdSCover 2) = D.γ₀ x

/-- **The space `ℬ` of the data** (DEC-315): the closure of `W` with `p ∼ γ₀ p` on `P₁`. -/
def Space : Type := Quot D.glueRel

instance : TopologicalSpace D.Space := inferInstanceAs (TopologicalSpace (Quot D.glueRel))

/-- The class map. -/
def toSpace (p : closure D.W) : D.Space := Quot.mk _ p

/-- The line `c` of `ℬ`. -/
def pastLine : Set D.Space := D.toSpace '' {p | (p : AdSCover 2) ∈ D.c}

/-- The line `c₊` of `ℬ`. -/
def futureLine : Set D.Space := D.toSpace '' {p | (p : AdSCover 2) ∈ D.cf}

theorem image_c : D.γ₀ '' D.c = D.c := by rw [image_congr D.fix, image_id']

/-- **`γ₀` fixes every point of `c₊`** (l.1221–1223, « fixing every point in `c` and `c₊` »). -/
theorem fix_cf : ∀ z ∈ D.cf, D.γ₀ z = z := by
  rintro _ ⟨z, hz, rfl⟩
  rw [D.isLift.adsNegLift_comm, D.fix z hz]

/-- `γ₀(E) = E`. -/
theorem image_E : D.γ₀ '' D.E = D.E := by
  rw [E, cf, image_inter D.γ₀.injective, D.isLift.image_iplus, D.isLift.image_iminus,
    D.isLift.image_adsConjGeod, D.image_c]

/-- **`γ₀ P₁ = P₂`.** -/
theorem image_P₁ : D.γ₀ '' D.P₁ = D.P₂ := by
  rw [P₁, image_inter D.γ₀.injective, D.image_E, D.isLift.image_plane]; rfl

/-- `γ ≠ 1`. -/
theorem γ_ne_one : D.γ ≠ 1 := by
  intro h
  obtain ⟨P, -, -, z, hz, hc⟩ := D.isGeod
  have hzc : z ∈ D.c := by
    rw [hc]
    exact mem_connectedComponentIn
      (show z ∈ {w | (adsCover w : KAmb 2) ∈ kSection (-1) P} from hz)
  exact D.ne_refl ((h ▸ D.isLift).eq_refl_of_fix (D.fix z hzc))

/-- **A normal form of the data**: an isometry `φ` (a lift of `g`) carrying the data of record
`(c̃, V_{φ₁}, γ_ζ)`, `ζ > 0`, to the data `D`. -/
structure Normal (φ₁ ζ : ℝ) where
  /-- The element of `G₋₁`. -/
  g : kGroup (-1) 2
  /-- Its lift. -/
  φ : AdSCover 2 ≃ₜ AdSCover 2
  isLift : IsAdsLift g φ
  ζ_pos : 0 < ζ
  image_c : φ '' adsInstLift = D.c
  map_Q₁ : kMap g (adsBTZPlaneSub φ₁) = D.Q₁
  conj : D.γ = g * adsBTZGamma ζ * g⁻¹

/-- **(3) Every datum has a normal form**, with a prescribed `φ₁`: there is `ζ > 0` such that for every
`φ₁` some isometry carries the data of record `(φ₁, ζ)` to `D`. -/
theorem exists_normal : ∃ ζ : ℝ, 0 < ζ ∧ ∀ φ₁ : ℝ, Nonempty (D.Normal φ₁ ζ) := by
  obtain ⟨P, hP2, hP, z, hz, hc⟩ := D.isGeod
  obtain ⟨g, φ, hφ, hφz, hmap, himg⟩ := exists_isAdsLift_plane hP2 hP hz
  rw [← hc] at himg
  obtain ⟨h0, h1⟩ := apply_eq_of_fix_section (γ := D.γ) (g := g) fun w hw => by
    rw [← hφ.coe, ← D.isLift.coe, D.fix _ (himg ▸ mem_image_of_mem φ hw)]
  obtain ⟨g', ζ, hζ, hγ', -, k0, k1⟩ := exists_conj_of_fix D.γ_ne_one h0 h1
  have hb : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = (adsCover z : KAmb 2) := by
    rw [← adsCover_adsCentre_zero, ← hφ.coe, hφz]
  have hE : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1 ∈ P := by
    rw [← hmap]; exact mem_kMap.2 adsBTZE1_mem_adsInstP
  have hE' : (g' : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1 ∈ P := by
    rcases k1 with k1 | k1 <;> rw [k1]
    · exact hE
    · exact P.neg_mem hE
  -- the plane `g'⁻¹ Q₁` is some `V_ψ`
  have hQ : ∀ w ∈ adsInstLift, (adsCover w : KAmb 2) ∈ kSection (-1) (kMap g'⁻¹ D.Q₁) := by
    obtain ⟨φ', hφ', hφ'z⟩ := exists_isAdsLift g' (z₀ := adsCentre 0) (e₀ := z)
      (adsCover_eq_smul_centre (by rw [k0, hb]))
    have himg' := hφ'.image_adsInstLift (kMap_adsInstP_eq hP2 (by rw [k0, hb]; exact hz.2) hE') hφ'z
    intro w hw
    have h2 := D.c_subset_Q₁ (φ' w) (by rw [hc, ← himg']; exact mem_image_of_mem φ' hw)
    rw [adsCover_mem_kSection_iff] at h2 ⊢
    rw [← mem_kMap (g := g'), ← kMap_mul, mul_inv_cancel, kMap_one, ← hφ'.coe]
    exact h2
  obtain ⟨ψ, hψ, -⟩ := eq_adsBTZPlaneSub ((finrank_kMap _ _).trans D.finrank_Q₁)
    (isKTimelikeTGPlane_kMap _ D.timelike_Q₁) hQ
  refine ⟨ζ, hζ, fun φ₁ => ?_⟩
  set g₂ := g' * adsBTZGamma (ψ - φ₁)
  have m0 : (g₂ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = (adsCover z : KAmb 2) := by
    rw [kGroup_mul_apply, adsBTZGamma_apply_kBase, k0, hb]
  have m1 : (g₂ : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1 ∈ P := by
    rw [kGroup_mul_apply, adsBTZGamma_adsBTZE1]; exact hE'
  obtain ⟨φ₂, hφ₂, hφ₂z⟩ := exists_isAdsLift g₂ (z₀ := adsCentre 0) (e₀ := z)
    (adsCover_eq_smul_centre m0.symm)
  refine ⟨⟨g₂, φ₂, hφ₂, hζ, ?_, ?_, ?_⟩⟩
  · rw [hφ₂.image_adsInstLift (kMap_adsInstP_eq hP2 (by rw [m0]; exact hz.2) m1) hφ₂z, hc]
  · rw [kMap_mul, kMap_adsBTZGamma_planeSub, show φ₁ + (ψ - φ₁) = ψ by ring, ← hψ, ← kMap_mul,
      mul_inv_cancel, kMap_one]
  · have hcomm : adsBTZGamma (ψ - φ₁) * adsBTZGamma ζ * (adsBTZGamma (ψ - φ₁))⁻¹ =
        adsBTZGamma ζ := by
      rw [← adsBTZGamma_add, add_comm, adsBTZGamma_add, mul_inv_cancel_right]
    calc D.γ = g' * (adsBTZGamma (ψ - φ₁) * adsBTZGamma ζ * (adsBTZGamma (ψ - φ₁))⁻¹) * g'⁻¹ := by
          rw [hcomm, hγ']
      _ = g₂ * adsBTZGamma ζ * g₂⁻¹ := by simp only [g₂]; group

namespace Normal

variable {D} {φ₁ ζ : ℝ} (N : D.Normal φ₁ ζ)

include N

/-- **`φ(c̃₊) = c₊`.** -/
theorem image_cf : N.φ '' adsConjGeod adsInstLift = D.cf := by
  rw [N.isLift.image_adsConjGeod, N.image_c]; rfl

/-- **`φ(E(c̃)) = E`.** -/
theorem image_E : N.φ '' adsGeodDomain = D.E := by
  rw [adsGeodDomain, image_inter N.φ.injective, N.isLift.image_iplus, N.isLift.image_iminus,
    N.image_cf, N.image_c]; rfl

/-- The intertwining on `E ∪ c̃ ∪ c̃₊`: **`γ₀ (φ w) = φ (γ_ζ w)`**, `γ_ζ` the map of record `adsBTZMap ζ`. -/
theorem γ₀_apply {w : AdSCover 2} (hw : w ∈ adsGeodDomain ∪ (adsInstLift ∪ adsConjGeod adsInstLift)) :
    D.γ₀ (N.φ w) = N.φ (adsBTZMap ζ w) := by
  have h := (N.isLift.trans D.isLift).trans N.isLift.symm
  rw [N.conj, show N.g⁻¹ * (N.g * adsBTZGamma ζ * N.g⁻¹ * N.g) = adsBTZGamma ζ by group] at h
  have h2 := h.eq_adsBTZMap (fun v hv => by
    change N.φ.symm (D.γ₀ (N.φ v)) = v
    rw [D.fix _ (N.image_c ▸ mem_image_of_mem N.φ hv), N.φ.symm_apply_apply]) hw
  change N.φ.symm (D.γ₀ (N.φ w)) = _ at h2
  rw [← h2, N.φ.apply_symm_apply]

/-- **`φ(P(φ₁)) = P₁`.** -/
theorem image_P₁ : N.φ '' adsBTZHalfPlane φ₁ = D.P₁ := by
  rw [← adsBTZPlaneSub_inter, image_inter N.φ.injective, N.image_E, P₁, ← N.map_Q₁]
  exact congrArg _ (N.isLift.image_plane _)

theorem map_Q₂ : kMap N.g (adsBTZPlaneSub (φ₁ + ζ)) = D.Q₂ := by
  rw [Q₂, ← N.map_Q₁, N.conj, ← kMap_mul, inv_mul_cancel_right, kMap_mul, kMap_adsBTZGamma_planeSub]

/-- **`φ(P(φ₁ + ζ)) = P₂`.** -/
theorem image_P₂ : N.φ '' adsBTZHalfPlane (φ₁ + ζ) = D.P₂ := by
  rw [← adsBTZPlaneSub_inter, image_inter N.φ.injective, N.image_E, P₂, ← N.map_Q₂]
  exact congrArg _ (N.isLift.image_plane _)

/-- `φ` maps the cut of record onto the cut. -/
theorem image_cut : N.φ '' adsBTZCut φ₁ ζ = D.cut := by
  rw [adsBTZCut, image_union, image_union, image_union, N.image_c, N.image_cf, N.image_P₁,
    N.image_P₂]; rfl

theorem image_compl_cut : N.φ '' (adsBTZCut φ₁ ζ)ᶜ = D.cutᶜ := by
  rw [image_compl_eq N.φ.bijective, N.image_cut]

theorem image_component {w : AdSCover 2} (hw : w ∈ (adsBTZCut φ₁ ζ)ᶜ) :
    N.φ '' connectedComponentIn (adsBTZCut φ₁ ζ)ᶜ w = connectedComponentIn D.cutᶜ (N.φ w) := by
  rw [N.φ.image_connectedComponentIn hw, N.image_compl_cut]

omit N in
/-- `D` of record is not in `E(c̃)`: it contains the points `θ < 0`. -/
theorem not_adsBTZOther_subset (hζ : 0 < ζ) : ¬ adsBTZOther φ₁ ζ ⊆ adsGeodDomain := fun h => by
  have h1 : (AdSCover.mk (-1) 0 : AdSCover 2) ∈ adsBTZOther φ₁ ζ :=
    (mem_adsBTZOther_iff φ₁ hζ _).2 (Or.inl (by simp))
  have := ((mem_adsGeodDomain_iff _).1 (h h1)).1
  simp at this
  linarith

/-- **`φ(W(φ₁, ζ)) = W`.** -/
theorem image_W : N.φ '' adsBTZW φ₁ ζ = D.W := by
  have hsub : ∀ A : Set (AdSCover 2), N.φ '' A ⊆ D.E ↔ A ⊆ adsGeodDomain := fun A => by
    rw [← N.image_E, image_subset_image_iff N.φ.injective]
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hvF := adsBTZW_subset_compl_cut φ₁ ζ hv
    refine ⟨N.image_compl_cut ▸ mem_image_of_mem N.φ hvF, ?_⟩
    rw [← N.image_component hvF, connectedComponentIn_adsBTZCut hv, hsub]
    exact fun x hx => hx.1
  · rintro ⟨hw, hE⟩
    rw [← N.image_compl_cut] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [← N.image_component hv, hsub] at hE
    refine mem_image_of_mem N.φ ?_
    have hv' := hv
    rw [(compl_adsBTZCut_eq φ₁ ζ).1] at hv'
    rcases hv' with h | h
    · exact h
    · rw [connectedComponentIn_adsBTZCut_other N.ζ_pos h] at hE
      exact absurd hE (not_adsBTZOther_subset N.ζ_pos)

/-- **`φ(D(φ₁, ζ)) = D`**, the other component. -/
theorem image_other : N.φ '' adsBTZOther φ₁ ζ = D.other := by
  obtain ⟨hc, hd⟩ := compl_adsBTZCut_eq φ₁ ζ
  have h1 : adsBTZOther φ₁ ζ = (adsBTZCut φ₁ ζ)ᶜ \ adsBTZW φ₁ ζ := by
    rw [hc, union_sdiff_left, sdiff_eq_left.2 hd.symm]
  rw [h1, image_sdiff N.φ.injective, N.image_compl_cut, N.image_W]; rfl

/-- `φ` maps the closure of `W(φ₁, ζ)` onto that of `W`. -/
theorem image_closure_W : N.φ '' closure (adsBTZW φ₁ ζ) = closure D.W := by
  rw [N.φ.image_closure, N.image_W]

/-- **`φ` as a homeomorphism `W̄(φ₁, ζ) ≃ₜ W̄`.** -/
def closureHomeo : closure (adsBTZW φ₁ ζ) ≃ₜ closure D.W :=
  N.φ.subtype fun a => by
    rw [← N.image_closure_W]; exact (N.φ.injective.mem_set_image).symm

@[simp] theorem coe_closureHomeo (x : closure (adsBTZW φ₁ ζ)) :
    (N.closureHomeo x : AdSCover 2) = N.φ x := rfl

/-- **`φ` carries the gluing of record to the gluing of the data.** -/
theorem glueRel_iff (x y : closure (adsBTZW φ₁ ζ)) :
    D.glueRel (N.closureHomeo x) (N.closureHomeo y) ↔ adsBTZGlueRel φ₁ ζ x y := by
  unfold glueRel adsBTZGlueRel
  rw [coe_closureHomeo, coe_closureHomeo, ← N.image_P₁, N.φ.injective.mem_set_image]
  refine and_congr_right fun hx => ?_
  rw [N.γ₀_apply (Or.inl hx.1), N.φ.injective.eq_iff]

/-- **The homeomorphism `ℬ(φ₁, ζ) ≃ₜ ℬ` induced by `φ`**, `[p] ↦ [φ p]`, from the space of record
`AdSBTZSpace φ₁ ζ`. -/
def spaceHomeo : AdSBTZSpace φ₁ ζ ≃ₜ D.Space where
  toEquiv := Quot.congr N.closureHomeo.toEquiv fun x y => (N.glueRel_iff x y).symm
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp N.closureHomeo.continuous)
  continuous_invFun := continuous_quot_lift _
    (continuous_quot_mk.comp N.closureHomeo.symm.continuous)

theorem spaceHomeo_mk (p : closure (adsBTZW φ₁ ζ)) :
    N.spaceHomeo (AdSBTZSpace.mk φ₁ ζ p) = D.toSpace (N.closureHomeo p) := rfl

/-- It carries the line `c` onto the line `c`. -/
theorem spaceHomeo_image_pastLine :
    N.spaceHomeo '' AdSBTZSpace.pastLine φ₁ ζ = D.pastLine := by
  ext q
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨N.closureHomeo p, N.image_c ▸ mem_image_of_mem N.φ hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨_, ⟨N.closureHomeo.symm p, ?_, rfl⟩, ?_⟩
    · have h : (p : AdSCover 2) ∈ N.φ '' adsInstLift := by rw [N.image_c]; exact hp
      rw [← N.closureHomeo.apply_symm_apply p, coe_closureHomeo, N.φ.injective.mem_set_image] at h
      exact h
    · rw [spaceHomeo_mk, N.closureHomeo.apply_symm_apply]

/-- It carries the line `c₊` onto the line `c₊`. -/
theorem spaceHomeo_image_futureLine :
    N.spaceHomeo '' AdSBTZSpace.futureLine φ₁ ζ = D.futureLine := by
  ext q
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨N.closureHomeo p, N.image_cf ▸ mem_image_of_mem N.φ hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨_, ⟨N.closureHomeo.symm p, ?_, rfl⟩, ?_⟩
    · have h : (p : AdSCover 2) ∈ N.φ '' adsConjGeod adsInstLift := by rw [N.image_cf]; exact hp
      rw [← N.closureHomeo.apply_symm_apply p, coe_closureHomeo, N.φ.injective.mem_set_image] at h
      exact h
    · rw [spaceHomeo_mk, N.closureHomeo.apply_symm_apply]

/-- **The light-like planes `L₁`, `L₂`** (l.1197–1198): the light-like totally geodesic planes containing `c`
are exactly `g H₋₁` and `g H₁`, and they are distinct. -/
theorem lightlike_planes_iff (V : Submodule ℝ (KAmb 2)) :
    (finrank ℝ V = 3 ∧ IsKDegenerate (-1) V ∧ ∀ z ∈ D.c, (adsCover z : KAmb 2) ∈ kSection (-1) V) ↔
      V = kMap N.g (adsWedgeH (-1)) ∨ V = kMap N.g (adsWedgeH 1) := by
  have hc : ∀ U : Submodule ℝ (KAmb 2), (∀ z ∈ D.c, (adsCover z : KAmb 2) ∈ kSection (-1) (kMap N.g U)) ↔
      ∀ z ∈ adsInstLift, (adsCover z : KAmb 2) ∈ kSection (-1) U := fun U => by
    rw [← N.image_c, forall_mem_image]
    refine forall₂_congr fun z _ => ?_
    rw [adsCover_mem_kSection_iff, adsCover_mem_kSection_iff, N.isLift.coe, mem_kMap]
  constructor
  · rintro ⟨h3, hd, hV⟩
    have e : V = kMap N.g (kMap N.g⁻¹ V) := by rw [← kMap_mul, mul_inv_cancel, kMap_one]
    rw [e, hc] at hV
    rcases eq_adsWedgeH ((finrank_kMap _ _).trans h3) (isKDegenerate_kMap _ hd) hV with h | h
    · exact Or.inr (by rw [← h, ← e])
    · exact Or.inl (by rw [← h, ← e])
  · have key : ∀ s : ℝ, s ^ 2 = 1 → V = kMap N.g (adsWedgeH s) →
        finrank ℝ V = 3 ∧ IsKDegenerate (-1) V ∧
          ∀ z ∈ D.c, (adsCover z : KAmb 2) ∈ kSection (-1) V := by
      rintro s hs rfl
      exact ⟨(finrank_kMap _ _).trans (finrank_adsWedgeH s),
        isKDegenerate_kMap _ (adsWedgeH_lightlike hs).2, (hc _).2 (adsInstLift_subset_adsWedgeH s)⟩
    rintro (h | h)
    · exact key _ (by norm_num) h
    · exact key _ (by norm_num) h

end Normal

/-- **`ζ` is an invariant of the data.** -/
theorem normal_zeta_unique {φ₁ ζ φ₁' ζ' : ℝ} (N : D.Normal φ₁ ζ) (N' : D.Normal φ₁' ζ') : ζ = ζ' :=
  adsBTZGamma_zeta_unique N.isLift N'.isLift (N.image_c.trans N'.image_c.symm) N.ζ_pos N'.ζ_pos
    (N.conj.symm.trans N'.conj)

/-- **`W` is the component of the complement of the cut contained in `E`**, the only one
(l.1216–1219). -/
theorem isComponent_W_iff (S : Set (AdSCover 2)) :
    ((∃ w ∈ D.cutᶜ, S = connectedComponentIn D.cutᶜ w) ∧ S ⊆ D.E) ↔ S = D.W := by
  obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
  obtain ⟨N⟩ := hN 0
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hS⟩
    have hwW : w ∈ D.W := ⟨hw, hS⟩
    rw [← N.image_W] at hwW
    obtain ⟨v, hv, rfl⟩ := hwW
    rw [← N.image_component (adsBTZW_subset_compl_cut _ _ hv), connectedComponentIn_adsBTZCut hv,
      N.image_W]
  · rintro rfl
    obtain ⟨v, hv⟩ := (isConnected_adsBTZW 0 hζ).nonempty
    have hvF := adsBTZW_subset_compl_cut _ _ hv
    refine ⟨⟨N.φ v, N.image_compl_cut ▸ mem_image_of_mem N.φ hvF, ?_⟩, ?_⟩
    · rw [← N.image_component hvF, connectedComponentIn_adsBTZCut hv, N.image_W]
    · rw [← N.image_W, ← N.image_E]
      exact image_mono fun x hx => hx.1

/-- **`D` is the component of the complement of the cut other than `W`; it contains the future of `c₊`
and the past of `c`** (l.1219–1220). -/
theorem isComponent_other :
    (∀ S : Set (AdSCover 2), ((∃ w ∈ D.cutᶜ, S = connectedComponentIn D.cutᶜ w) ∧ S ≠ D.W) ↔
      S = D.other) ∧
      adsCoverCausality.Iplus ⊤ D.cf ∪ adsCoverCausality.Iminus ⊤ D.c ⊆ D.other := by
  obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
  obtain ⟨N⟩ := hN 0
  refine ⟨fun S => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨w, hw, rfl⟩, hS⟩
    have hwo : w ∈ D.other := ⟨hw, fun h => hS ((D.isComponent_W_iff _).1 ⟨⟨w, hw, rfl⟩, h.2⟩)⟩
    rw [← N.image_other] at hwo
    obtain ⟨v, hv, rfl⟩ := hwo
    have hvF : v ∈ (adsBTZCut 0 ζ)ᶜ := by rw [(compl_adsBTZCut_eq 0 ζ).1]; exact Or.inr hv
    rw [← N.image_component hvF, connectedComponentIn_adsBTZCut_other hζ hv, N.image_other]
  · rintro rfl
    obtain ⟨v, hv⟩ := (isConnected_adsBTZOther 0 hζ).nonempty
    have hvF : v ∈ (adsBTZCut 0 ζ)ᶜ := by rw [(compl_adsBTZCut_eq 0 ζ).1]; exact Or.inr hv
    refine ⟨⟨N.φ v, N.image_compl_cut ▸ mem_image_of_mem N.φ hvF, ?_⟩, ?_⟩
    · rw [← N.image_component hvF, connectedComponentIn_adsBTZCut_other hζ hv, N.image_other]
    · rw [← N.image_other, ← N.image_W]
      exact fun h => (components_compl_adsBTZCut 0 hζ).2 (N.φ.injective.image_injective h).symm
  · rw [← N.image_other, ← N.image_cf, ← N.image_c, ← N.isLift.image_iplus, ← N.isLift.image_iminus,
      ← image_union]
    exact image_mono (iplus_iminus_subset_adsBTZOther 0 hζ)

/-- **The half-planes `P₁` and the components of `Q₁ ∩ Q₂`** (l.1209–1214): `c` and `c₊` are components of
`Q₁ ∩ Q₂`, `c₊` is a space-like geodesic in the future of `c`; `P₁` is a component of `Q₁ ∖ Q₂`, hence meets
no component of `Q₁ ∩ Q₂`, and its closure is `P₁ ∪ c ∪ c₊`. -/
theorem P₁_spec :
    D.Q₂ ≠ D.Q₁ ∧
    (∀ z ∈ D.c, connectedComponentIn {w | (adsCover w : KAmb 2) ∈ kSection (-1) (D.Q₁ ⊓ D.Q₂)} z =
      D.c) ∧
    (∀ z ∈ D.cf, connectedComponentIn {w | (adsCover w : KAmb 2) ∈ kSection (-1) (D.Q₁ ⊓ D.Q₂)} z =
      D.cf) ∧
    IsAdsSpacelikeGeod D.cf ∧ D.cf ⊆ adsCoverCausality.Iplus ⊤ D.c ∧
    D.P₁.Nonempty ∧
    (∀ z ∈ D.P₁, connectedComponentIn {w | (adsCover w : KAmb 2) ∈ D.Q₁ ∧
      (adsCover w : KAmb 2) ∉ D.Q₂} z = D.P₁) ∧
    closure D.P₁ = D.P₁ ∪ (D.c ∪ D.cf) := by
  obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
  obtain ⟨N⟩ := hN 0
  have hne : (0 : ℝ) ≠ 0 + ζ := by linarith
  have hinf : D.Q₁ ⊓ D.Q₂ = kMap N.g adsInstP := by
    rw [← adsBTZPlaneSub_inf hne, ← N.map_Q₁, ← N.map_Q₂]
    exact (Submodule.map_inf _ (N.g : KAmb 2 ≃ₗ[ℝ] KAmb 2).injective).symm
  have hcomp : ∀ z ∈ D.c, connectedComponentIn
      {w | (adsCover w : KAmb 2) ∈ kSection (-1) (D.Q₁ ⊓ D.Q₂)} z = D.c := by
    intro z hz
    have h1 := N.isLift.image_adsInstLift hinf.symm (z := N.φ (adsCentre 0)) rfl
    rw [N.image_c] at h1
    rw [h1] at hz
    rw [← connectedComponentIn_eq hz, ← h1]
  refine ⟨fun h => ?_, hcomp, ?_, D.isGeod.adsConjGeod, ?_, ?_, ?_, ?_⟩
  · rw [← N.map_Q₁, ← N.map_Q₂] at h
    exact hne (adsBTZPlaneSub_injective (kMap_injective _ h)).symm
  · obtain ⟨ν, hν, hνz⟩ := exists_isAdsLift_adsNegLift
    have himg : ν '' D.c = D.cf := image_congr fun z _ => hνz z
    have hneg : kMap (kNegOne even_two) (D.Q₁ ⊓ D.Q₂) = D.Q₁ ⊓ D.Q₂ := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ (finrank_kMap _ _)
      rintro _ ⟨q, hq, rfl⟩
      exact Submodule.neg_mem _ hq
    intro z hz
    rw [← himg] at hz ⊢
    obtain ⟨y, hy, rfl⟩ := hz
    have hyS : y ∈ {w | (adsCover w : KAmb 2) ∈ kSection (-1) (D.Q₁ ⊓ D.Q₂)} := by
      have : y ∈ connectedComponentIn
          {w | (adsCover w : KAmb 2) ∈ kSection (-1) (D.Q₁ ⊓ D.Q₂)} y := by rw [hcomp y hy]; exact hy
      exact connectedComponentIn_subset _ _ this
    conv_rhs => rw [← hcomp y hy, ν.image_connectedComponentIn hyS, hν.image_section, hneg]
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, adsCoverCausality_lt_adsNegLift z⟩
  · rw [← N.image_P₁]; exact ⟨_, mem_image_of_mem _ (adsBTZLift_mem_halfPlane 0)⟩
  · intro z hz
    rw [← N.image_P₁] at hz ⊢
    obtain ⟨y, hy, rfl⟩ := hz
    have hS : N.φ '' {w | (adsCover w : KAmb 2) ∈ adsBTZPlaneSub 0 ∧
        (adsCover w : KAmb 2) ∉ adsBTZPlaneSub (0 + ζ)} =
        {w | (adsCover w : KAmb 2) ∈ D.Q₁ ∧ (adsCover w : KAmb 2) ∉ D.Q₂} := by
      have := image_sdiff N.φ.injective {w | (adsCover w : KAmb 2) ∈ adsBTZPlaneSub 0}
        {w | (adsCover w : KAmb 2) ∈ adsBTZPlaneSub (0 + ζ)}
      rw [N.isLift.image_plane, N.isLift.image_plane, N.map_Q₁, N.map_Q₂] at this
      exact this
    have hyS : y ∈ {w | (adsCover w : KAmb 2) ∈ adsBTZPlaneSub 0 ∧
        (adsCover w : KAmb 2) ∉ adsBTZPlaneSub (0 + ζ)} := by
      have : y ∈ connectedComponentIn {w | (adsCover w : KAmb 2) ∈ adsBTZPlaneSub 0 ∧
        (adsCover w : KAmb 2) ∉ adsBTZPlaneSub (0 + ζ)} y := by
        rw [connectedComponentIn_adsBTZHalfPlane hne hy]; exact hy
      exact connectedComponentIn_subset _ _ this
    rw [← hS, ← N.φ.image_connectedComponentIn hyS, connectedComponentIn_adsBTZHalfPlane hne hy]
  · rw [← N.image_P₁, ← N.φ.image_closure, closure_adsBTZHalfPlane, image_union, image_union, N.image_c,
      N.image_cf]

end AdSBTZData

/-! ## 8. `γ₀` from `(c, Q₁, Q₂)`; the rapidity `ζ` -/

theorem IsAdsSpacelikeGeod.isPreconnected {c : Set (AdSCover 2)} (hc : IsAdsSpacelikeGeod c) :
    IsPreconnected c := by
  obtain ⟨P, -, -, z, -, rfl⟩ := hc
  exact isPreconnected_connectedComponentIn

/-- **The lift that « fixes every point in `c` »** (l.1372): if `g` fixes every point of `π(c)` and its lift
`φ` fixes one point of `c`, then `φ` fixes every point of `c`. -/
theorem IsAdsLift.fix_of_fix_point {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2}
    (hφ : IsAdsLift g φ) {c : Set (AdSCover 2)} (hc : IsAdsSpacelikeGeod c)
    (hg : ∀ z ∈ c, g • adsCover z = adsCover z) {z₀ : AdSCover 2} (hz₀ : z₀ ∈ c)
    (h : φ z₀ = z₀) : ∀ z ∈ c, φ z = z :=
  isCoveringMap_adsCover.eqOn_of_comp_eqOn hc.isPreconnected φ.continuous.continuousOn
    continuousOn_id (fun z hz => (hφ z).trans (hg z hz)) hz₀ h

/-- **For every space-like geodesic `c` and every two distinct time-like totally geodesic planes `V₁`, `V₂`
containing it, there is exactly one datum with `Q₁ = V₁`, `Q₂ = V₂`**: exactly one isometry `γ₀` of `ũAdS₃`
fixes every point of `c` and takes `V₁` to `V₂` (then `P₁` to `P₂`). So the data `(c, Q₁, Q₂)` of l.1195–1196
and the data `(c, Q₁, γ₀)` are the same, and `γ₀` is not a further choice. -/
theorem existsUnique_adsBTZData {c : Set (AdSCover 2)} (hc : IsAdsSpacelikeGeod c)
    {V₁ V₂ : Submodule ℝ (KAmb 2)} (h₁ : finrank ℝ V₁ = 3) (h₂ : finrank ℝ V₂ = 3)
    (t₁ : IsKTimelikeTGPlane (-1) V₁) (t₂ : IsKTimelikeTGPlane (-1) V₂)
    (c₁ : ∀ z ∈ c, (adsCover z : KAmb 2) ∈ kSection (-1) V₁)
    (c₂ : ∀ z ∈ c, (adsCover z : KAmb 2) ∈ kSection (-1) V₂) (hne : V₁ ≠ V₂) :
    ∃! D : AdSBTZData, D.c = c ∧ D.Q₁ = V₁ ∧ D.Q₂ = V₂ := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨g, φ, hφ, himg⟩ := isAdsSpacelikeGeod_iff_exists_lift.1 hc
    have key : ∀ V : Submodule ℝ (KAmb 2), finrank ℝ V = 3 → IsKTimelikeTGPlane (-1) V →
        (∀ z ∈ c, (adsCover z : KAmb 2) ∈ kSection (-1) V) →
        ∃ a, V = kMap g (adsBTZPlaneSub a) := by
      intro V h3 ht hV
      obtain ⟨a, ha, -⟩ := eq_adsBTZPlaneSub ((finrank_kMap g⁻¹ V).trans h3)
        (isKTimelikeTGPlane_kMap _ ht) (fun w hw => by
          have h2 := hV (φ w) (himg ▸ mem_image_of_mem φ hw)
          rw [adsCover_mem_kSection_iff] at h2 ⊢
          rw [← mem_kMap (g := g), ← kMap_mul, mul_inv_cancel, kMap_one, ← hφ.coe]
          exact h2)
      exact ⟨a, by rw [← ha, ← kMap_mul, mul_inv_cancel, kMap_one]⟩
    obtain ⟨a₁, rfl⟩ := key V₁ h₁ t₁ c₁
    obtain ⟨a₂, rfl⟩ := key V₂ h₂ t₂ c₂
    have ha : a₂ - a₁ ≠ 0 := fun h => hne (by rw [sub_eq_zero.1 h])
    obtain ⟨Γ, hΓ, hΓ0⟩ := exists_isAdsLift (adsBTZGamma (a₂ - a₁)) (z₀ := adsCentre 0)
      (e₀ := adsCentre 0) (adsCover_eq_smul_centre (by
        rw [adsBTZGamma_apply_kBase, adsCover_adsCentre_zero]))
    have hfix := hΓ.fix_adsInstLift hΓ0
    have hL := (hφ.symm.trans hΓ).trans hφ
    refine ⟨⟨c, hc, _, h₁, t₁, c₁, _, _, hL, fun h => ?_, ?_⟩, rfl, rfl, ?_⟩
    · have h1 := (h ▸ hL).gElt_unique (h := 1) (fun z => by simp)
      refine adsBTZGamma_ne_one ha ?_
      calc adsBTZGamma (a₂ - a₁) = g⁻¹ * (g * (adsBTZGamma (a₂ - a₁) * g⁻¹)) * g := by group
        _ = 1 := by rw [h1]; group
    · intro z hz
      rw [← himg] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      change φ (Γ (φ.symm (φ w))) = φ w
      rw [φ.symm_apply_apply, hfix w hw]
    · change kMap _ (kMap g _) = _
      rw [← kMap_mul, show g * (adsBTZGamma (a₂ - a₁) * g⁻¹) * g = g * adsBTZGamma (a₂ - a₁) by group,
        kMap_mul, kMap_adsBTZGamma_planeSub, show a₁ + (a₂ - a₁) = a₂ by ring]
  · rintro D D' ⟨hc₁, hQ₁, hQ₂⟩ ⟨hc₁', hQ₁', hQ₂'⟩
    obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
    obtain ⟨N⟩ := hN 0
    have hcc : D'.c = D.c := hc₁'.trans hc₁.symm
    obtain ⟨h0, h1⟩ := apply_eq_of_fix_section (γ := D'.γ) (g := N.g) fun w hw => by
      rw [← N.isLift.coe, ← D'.isLift.coe, D'.fix _ (by
        rw [hcc, ← N.image_c]; exact mem_image_of_mem N.φ hw)]
    obtain ⟨η, hη⟩ := exists_adsBTZGamma_of_fix (γ := N.g⁻¹ * D'.γ * N.g)
      (by rw [mul_assoc, kGroup_mul_apply, kGroup_mul_apply, h0, kGroup_inv_apply_eq_iff])
      (by rw [mul_assoc, kGroup_mul_apply, kGroup_mul_apply, h1, kGroup_inv_apply_eq_iff])
    have hγη : D'.γ = N.g * adsBTZGamma η * N.g⁻¹ := by rw [← hη]; group
    have hηζ : η = ζ := by
      have e : D'.Q₂ = D.Q₂ := hQ₂'.trans hQ₂.symm
      rw [← N.map_Q₂, AdSBTZData.Q₂, hQ₁'.trans hQ₁.symm, ← N.map_Q₁, hγη, ← kMap_mul,
        inv_mul_cancel_right, kMap_mul, kMap_adsBTZGamma_planeSub] at e
      have := adsBTZPlaneSub_injective (kMap_injective _ e)
      linarith
    have hγγ : D.γ = D'.γ := by rw [hγη, hηζ, N.conj]
    have hz : N.φ (adsCentre 0) ∈ D.c := N.image_c ▸ mem_image_of_mem _ adsInst_conjugate.2.1
    refine AdSBTZData.ext hcc.symm (hQ₁.trans hQ₁'.symm) hγγ ?_
    exact D.isLift.eq_of_apply_eq (hγγ ▸ D'.isLift) (z := N.φ (adsCentre 0))
      ((D.fix _ hz).trans (D'.fix _ (hcc ▸ hz)).symm)

/-- **`ζ` read on `γ₀`**: `B(n, γ n) = cosh ζ · F(n)` for every `n` orthogonal to `c`. -/
theorem AdSBTZData.Normal.cosh_zeta {D : AdSBTZData} {φ₁ ζ : ℝ} (N : D.Normal φ₁ ζ) {n : KAmb 2}
    (hn : ∀ z ∈ D.c, kPolar (-1) (adsCover z : KAmb 2) n = 0) :
    kPolar (-1) n ((D.γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) n) = Real.cosh ζ * kForm (-1) n := by
  set m := (N.g : KAmb 2 ≃ₗ[ℝ] KAmb 2).symm n
  have hm : (N.g : KAmb 2 ≃ₗ[ℝ] KAmb 2) m = n := LinearEquiv.apply_symm_apply _ _
  have hz : ∀ z ∈ adsInstLift, kPolar (-1) (adsCover z : KAmb 2) m = 0 := fun z hz => by
    rw [← kPolar_kGroup N.g, hm, ← N.isLift.coe]
    exact hn _ (N.image_c ▸ mem_image_of_mem N.φ hz)
  have m0 : m.1 = 0 := by
    have := hz _ adsInst_conjugate.2.1
    rwa [adsCover_adsCentre_zero, kPolar_kBase] at this
  have m1 : m.2.2 0 = 0 := by
    have := hz (adsGeodPt (Real.sinh 1)) (by rw [adsInstLift_eq_range]; exact ⟨_, rfl⟩)
    rw [adsCover_adsGeodPt_sinh, kPolar_lin_left, kPolar_kBase, m0] at this
    simp only [kPolar, minkB_coords] at this
    simp [adsBTZE1, eSp] at this
    exact this
  have e : (D.γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) n =
      (N.g : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((adsBTZGamma ζ : KAmb 2 ≃ₗ[ℝ] KAmb 2) m) := by
    rw [N.conj, kGroup_mul_apply, kGroup_mul_apply]
    congr 2
  rw [e, ← hm, kPolar_kGroup, kForm_kGroup, adsBTZGamma_apply]
  simp only [kPolar, kForm, minkB_coords, minkQ_coords, m0, m1]
  simp [m1]
  ring

/-! ## 9. The half-turn `ρ`: what it preserves, and the indexation of l.1201–1207 -/

/-- **The lift `(θ, y) ↦ (θ, −y)` of `ρ`.** It is an isometry of `ũAdS₃` (orientation and time orientation
preserved) with `r(c̃) = c̃`, reversing `c̃` (`(0, b e₁) ↦ (0, −b e₁)`), `r(c̃₊) = c̃₊`, `r(E) = E`; it exchanges the
two light-like planes `H₁`, `H₋₁` containing `c̃` and maps `P(φ)` onto `P(−φ)`, `W(φ₁, ζ)` onto
`W(−φ₁ − ζ, ζ)`. -/
theorem exists_isAdsLift_adsRhoGamma :
    ∃ r : AdSCover 2 ≃ₜ AdSCover 2, IsAdsLift adsRhoGamma r ∧
      (∀ w, r w = AdSCover.mk w.angle (-w.space)) ∧
      (∀ b, r (adsGeodPt b) = adsGeodPt (-b)) ∧
      r '' adsInstLift = adsInstLift ∧ r '' adsConjGeod adsInstLift = adsConjGeod adsInstLift ∧
      r '' adsGeodDomain = adsGeodDomain ∧
      kMap adsRhoGamma (adsWedgeH 1) = adsWedgeH (-1) ∧
      kMap adsRhoGamma (adsWedgeH (-1)) = adsWedgeH 1 ∧ adsWedgeH 1 ≠ adsWedgeH (-1) ∧
      (∀ φ, r '' adsBTZHalfPlane φ = adsBTZHalfPlane (-φ)) ∧
      ∀ φ₁ ζ, r '' adsBTZW φ₁ ζ = adsBTZW (-φ₁ - ζ) ζ := by
  have hcov : ∀ w : AdSCover 2, adsCover (AdSCover.mk w.angle (-w.space)) = adsRhoGamma • adsCover w :=
    fun w => Subtype.ext (by
      change adsCoverMap _ = (adsRhoGamma : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsCoverMap w)
      rw [adsRhoGamma_apply]
      simp [adsCoverMap, adsRad_neg])
  obtain ⟨r, hr, hr0⟩ := exists_isAdsLift adsRhoGamma (hcov (adsCentre 0))
  have hrw : ∀ w, r w = AdSCover.mk w.angle (-w.space) := fun w =>
    congrFun (isCoveringMap_adsCover.eq_of_comp_eq r.continuous (by fun_prop)
      (funext fun z => (hr z).trans (hcov z).symm) (adsCentre 0) hr0) w
  have hgeod : ∀ b, r (adsGeodPt b) = adsGeodPt (-b) := fun b => by
    rw [hrw]; exact ext_iff'.2 ⟨rfl, by simp [adsGeodPt, neg_smul]⟩
  have hc : r '' adsInstLift = adsInstLift := by
    rw [adsInstLift_eq_range, ← range_comp]
    ext w; constructor
    · rintro ⟨b, rfl⟩; exact ⟨-b, (hgeod b).symm⟩
    · rintro ⟨b, rfl⟩; exact ⟨-b, by change r _ = _; rw [hgeod, neg_neg]⟩
  have hE : r '' adsGeodDomain = adsGeodDomain := by
    rw [adsGeodDomain, image_inter r.injective, hr.image_iplus, hr.image_iminus,
      hr.image_adsConjGeod, hc]
  have hP : ∀ φ, r '' adsBTZHalfPlane φ = adsBTZHalfPlane (-φ) := fun φ => by
    rw [← adsBTZPlaneSub_inter, image_inter r.injective, hE, ← adsBTZPlaneSub_inter,
      ← kMap_adsRhoGamma_planeSub]
    exact congrArg _ (hr.image_plane _)
  refine ⟨r, hr, hrw, hgeod, hc, by rw [hr.image_adsConjGeod, hc], hE, kMap_adsRhoGamma_adsWedgeH 1,
    by rw [kMap_adsRhoGamma_adsWedgeH, neg_neg], adsWedgeH_one_ne, hP, fun φ₁ ζ => ?_⟩
  have hU : ∀ a b, adsBTZW a b = ⋃ φ ∈ Ioo a (a + b), adsBTZHalfPlane φ := fun a b => by
    ext w; simp only [mem_iUnion, exists_prop]
    exact ⟨fun h => ⟨_, h.2, h.1, rfl⟩, fun ⟨φ, h, hw, hφ⟩ => ⟨hw, hφ ▸ h⟩⟩
  rw [hU, hU, image_iUnion₂]
  simp only [hP]
  ext w; simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨φ, h, hw⟩; exact ⟨-φ, ⟨by linarith [h.2], by linarith [h.1]⟩, hw⟩
  · rintro ⟨φ, h, hw⟩; exact ⟨-φ, ⟨by linarith [h.2], by linarith [h.1]⟩, by rwa [neg_neg]⟩

/-- **The order of the planes around `c̃`, for the two orientations of `c̃`** (l.1201–1207). At `p₀`, orient `c̃`
by `ε e₁`, `ε = ±1`; the induced orientation of the normal plane is the sign of
`det(p₀, ε e₁, a, b) = vol3 (ε e₁) a b`. For the time-like directions `(cosh φ, sinh φ · e₂)` of the `V_φ` it is
`−ε sinh (ψ − φ)`; from the future light-like direction `(1, s e₂)` of `H_s`, `s = ±1`, to the future
time-like direction `(1, 0)` it is `ε s`. The theorem is these two values. Argued from them, the loops being
not formalized: the light-like plane through which a counterclockwise loop enters the future of `c̃` is `H_ε`,
so reversing the orientation of `c̃` exchanges `L₁` and `L₂`, and the order of `Q₁`, `Q₂`. -/
theorem adsIndexation_sign (ε φ ψ s : ℝ) :
    vol3 (mink3 0 ε 0) (mink3 (Real.cosh φ) 0 (Real.sinh φ)) (mink3 (Real.cosh ψ) 0 (Real.sinh ψ)) =
        -(ε * Real.sinh (ψ - φ)) ∧
      vol3 (mink3 0 ε 0) (mink3 1 0 s) (mink3 1 0 0) = ε * s := by
  constructor
  · rw [vol3_eq, Real.sinh_sub]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; ring
  · rw [vol3_eq]; simp

namespace AdSBTZData

/-- **The data read in the other order**, `(c, Q₂, γ₀⁻¹)`. -/
def swap (D : AdSBTZData) : AdSBTZData where
  c := D.c
  isGeod := D.isGeod
  Q₁ := D.Q₂
  finrank_Q₁ := (finrank_kMap _ _).trans D.finrank_Q₁
  timelike_Q₁ := isKTimelikeTGPlane_kMap _ D.timelike_Q₁
  c_subset_Q₁ := fun z hz => by
    have h := D.c_subset_Q₁ z hz
    rw [adsCover_mem_kSection_iff] at h ⊢
    rw [← D.fix z hz, D.isLift.coe]
    exact mem_kMap.2 h
  γ := D.γ⁻¹
  γ₀ := D.γ₀.symm
  isLift := D.isLift.symm
  ne_refl := fun h => D.ne_refl (by
    have := congrArg Homeomorph.symm h
    simpa using this)
  fix := fun z hz => D.γ₀.symm_apply_eq.2 (D.fix z hz).symm

/-- **Exchanging the indices 1 and 2**: exchanging `Q₁` and `Q₂` and replacing `γ₀` by `γ₀⁻¹` exchanges `P₁`
and `P₂` and keeps `c₊`, `E`, the cut, `W`, `D` and the identified pairs of points. (Reversing the orientation of
`c` has this effect on the indexation of l.1203–1205; that is argued, no orientation occurs in the statement.) -/
theorem swap_spec (D : AdSBTZData) :
    D.swap.cf = D.cf ∧ D.swap.E = D.E ∧ D.swap.P₁ = D.P₂ ∧ D.swap.P₂ = D.P₁ ∧
      D.swap.cut = D.cut ∧ D.swap.W = D.W ∧ D.swap.other = D.other ∧
      ∀ p q : AdSCover 2, (p ∈ D.swap.P₁ ∧ q = D.swap.γ₀ p) ↔ (q ∈ D.P₁ ∧ p = D.γ₀ q) := by
  have hQ : D.swap.Q₂ = D.Q₁ := by
    change kMap D.γ⁻¹ (kMap D.γ D.Q₁) = D.Q₁
    rw [← kMap_mul, inv_mul_cancel, kMap_one]
  have hP₂ : D.swap.P₂ = D.P₁ := by rw [P₂, hQ]; rfl
  have hcut : D.swap.cut = D.cut := by
    rw [cut, hP₂]; exact union_right_comm _ _ _
  have hW : D.swap.W = D.W := by rw [W, hcut]; rfl
  refine ⟨rfl, rfl, rfl, hP₂, hcut, hW, by rw [other, hcut, hW]; rfl, fun p q => ?_⟩
  change (p ∈ D.P₂ ∧ q = D.γ₀.symm p) ↔ _
  rw [← D.image_P₁]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, rfl⟩; rw [D.γ₀.symm_apply_apply]; exact ⟨hx, rfl⟩
  · rintro ⟨hq, rfl⟩; exact ⟨mem_image_of_mem _ hq, (D.γ₀.symm_apply_apply q).symm⟩

end AdSBTZData

/-- **`ζ < 0`**: `γ_{−ζ} = ρ γ_ζ ρ⁻¹`. No isometry preserving `c̃` and its orientation conjugates `γ_ζ` to
`γ_{−ζ}`, `ζ ≠ 0`. -/
theorem adsBTZGamma_neg_conj (ζ : ℝ) :
    adsBTZGamma (-ζ) = adsRhoGamma * adsBTZGamma ζ * adsRhoGamma⁻¹ ∧
      (ζ ≠ 0 → ∀ (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2), IsAdsLift g φ →
        φ '' adsInstLift = adsInstLift → adsBTZGamma (-ζ) = g * adsBTZGamma ζ * g⁻¹ →
        ∃ s, ∀ u, φ (adsGeodPt (Real.sinh u)) = adsGeodPt (Real.sinh (s - u))) := by
  refine ⟨by rw [adsRhoGamma_mul, mul_inv_cancel_right], fun hζ g φ hφ hc h => ?_⟩
  obtain ⟨s, ε, hε, hu, hcomm⟩ := hφ.preserves_adsInstLift hc
  rcases hε with rfl | rfl
  · rw [hcomm, one_mul, mul_inv_cancel_right] at h
    have := adsBTZGamma_injective h
    exact absurd (by linarith : ζ = 0) hζ
  · exact ⟨s, fun u => by rw [hu]; congr 2; ring⟩

/-! ## 10. The statements in one piece -/

/-- **(1) A general space-like geodesic.** For every space-like 2-plane `P` and every point `z` over
`X₋₁ ∩ P`, `c̃` the component of `z` in `π⁻¹(X₋₁ ∩ P)`: some `g ∈ G₋₁` has a lift `φ` with `φ(c̃_rec) = c̃`
(`c̃_rec = adsInstLift`) and `φ(c̃_rec₊) = c̃₊`; `φ` preserves `≪_U` and `≤_U` for every open `U`, is an
isomorphism of `ũAdS₃`, and `φ(E(c̃_rec)) = I⁺(c̃) ∩ I⁻(c̃₊)`. -/
theorem adsGeneralGeodesic_printed {P : Submodule ℝ (KAmb 2)} (hP2 : finrank ℝ P = 2)
    (hP : IsKSpacelikePlane (-1) P) {z : AdSCover 2} (hz : (adsCover z : KAmb 2) ∈ kSection (-1) P) :
    let c := connectedComponentIn {w | (adsCover w : KAmb 2) ∈ kSection (-1) P} z
    ∃ (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2), (∀ w, adsCover (φ w) = g • adsCover w) ∧
      IsGXMorphism (kGroup (-1) 2) (kModel (-1) 2) φ ∧
      adsCoverStructure.IsIso adsCoverStructure φ.toOpenPartialHomeomorph ∧
      kMap g adsInstP = P ∧ φ (adsCentre 0) = z ∧
      φ '' adsInstLift = c ∧ φ '' adsConjGeod adsInstLift = adsConjGeod c ∧
      (∀ (U : Opens (AdSCover 2)) (x y : AdSCover 2),
        (adsCoverCausality.lt (IsAdsLift.imageOpens φ U) (φ x) (φ y) ↔ adsCoverCausality.lt U x y) ∧
        (adsCoverCausality.le (IsAdsLift.imageOpens φ U) (φ x) (φ y) ↔ adsCoverCausality.le U x y)) ∧
      φ '' adsGeodDomain =
        adsCoverCausality.Iplus ⊤ c ∩ adsCoverCausality.Iminus ⊤ (adsConjGeod c) := by
  intro c
  obtain ⟨g, φ, hφ, hφz, hmap, himg⟩ := exists_isAdsLift_plane hP2 hP hz
  have hcf : φ '' adsConjGeod adsInstLift = adsConjGeod c := by rw [hφ.image_adsConjGeod, himg]
  refine ⟨g, φ, hφ, hφ.isGXMorphism, hφ.isIso, hmap, hφz, himg, hcf,
    fun U x y => ⟨hφ.lt_iff U x y, hφ.le_iff U x y⟩, ?_⟩
  rw [adsGeodDomain, image_inter φ.injective, hφ.image_iplus, hφ.image_iminus, hcf, himg]

/-- **(3) All the data of l.1370–1372.** For every datum `(c, Q₁, γ₀)` there is one `ζ > 0` such that, for
every `φ₁`, some isometry `φ` of `ũAdS₃` carries the data of record to it: `c̃`, `c̃₊`, `E(c̃)`, `P(φ₁)`,
`P(φ₁ + ζ)`, the cut, `W(φ₁, ζ)`, its closure and `D(φ₁, ζ)` to `c`, `c₊`, `E`, `P₁`, `P₂ = γ₀ P₁`, the cut, `W`, its
closure and `D`; `γ₀ ∘ φ = φ ∘ γ_ζ` on `E(c̃) ∪ c̃ ∪ c̃₊`; the light-like planes containing `c` are `g H₋₁`, `g H₁`; and
`[p] ↦ [φ p]` is a homeomorphism of the space of record `AdSBTZSpace φ₁ ζ` onto the space `ℬ` of the datum,
carrying the lines `c`, `c₊` to the lines `c`, `c₊`. -/
theorem adsGeneralData_printed (D : AdSBTZData) :
    ∃! ζ : ℝ, 0 < ζ ∧ ∀ φ₁ : ℝ, ∃ (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2),
      IsAdsLift g φ ∧ adsCoverStructure.IsIso adsCoverStructure φ.toOpenPartialHomeomorph ∧
      D.γ = g * adsBTZGamma ζ * g⁻¹ ∧
      (φ '' adsInstLift = D.c ∧ φ '' adsConjGeod adsInstLift = D.cf ∧ φ '' adsGeodDomain = D.E) ∧
      (kMap g (adsBTZPlaneSub φ₁) = D.Q₁ ∧ kMap g (adsBTZPlaneSub (φ₁ + ζ)) = D.Q₂) ∧
      (φ '' adsBTZHalfPlane φ₁ = D.P₁ ∧ φ '' adsBTZHalfPlane (φ₁ + ζ) = D.P₂ ∧ D.γ₀ '' D.P₁ = D.P₂) ∧
      (φ '' adsBTZCut φ₁ ζ = D.cut ∧ φ '' adsBTZW φ₁ ζ = D.W ∧
        φ '' closure (adsBTZW φ₁ ζ) = closure D.W ∧ φ '' adsBTZOther φ₁ ζ = D.other) ∧
      (∀ w ∈ adsGeodDomain ∪ (adsInstLift ∪ adsConjGeod adsInstLift),
        D.γ₀ (φ w) = φ (adsBTZMap ζ w)) ∧
      (∀ V : Submodule ℝ (KAmb 2), (finrank ℝ V = 3 ∧ IsKDegenerate (-1) V ∧
        ∀ z ∈ D.c, (adsCover z : KAmb 2) ∈ kSection (-1) V) ↔
          V = kMap g (adsWedgeH (-1)) ∨ V = kMap g (adsWedgeH 1)) ∧
      ∃ Ψ : AdSBTZSpace φ₁ ζ ≃ₜ D.Space,
        (∀ (p : closure (adsBTZW φ₁ ζ)) (q : closure D.W), (q : AdSCover 2) = φ p →
          Ψ (AdSBTZSpace.mk φ₁ ζ p) = D.toSpace q) ∧
        Ψ '' AdSBTZSpace.pastLine φ₁ ζ = D.pastLine ∧
        Ψ '' AdSBTZSpace.futureLine φ₁ ζ = D.futureLine := by
  obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
  refine ⟨ζ, ⟨hζ, fun φ₁ => ?_⟩, ?_⟩
  · obtain ⟨N⟩ := hN φ₁
    refine ⟨N.g, N.φ, N.isLift, N.isLift.isIso, N.conj, ⟨N.image_c, N.image_cf, N.image_E⟩,
      ⟨N.map_Q₁, N.map_Q₂⟩, ⟨N.image_P₁, N.image_P₂, D.image_P₁⟩,
      ⟨N.image_cut, N.image_W, N.image_closure_W, N.image_other⟩, fun w hw => N.γ₀_apply hw,
      N.lightlike_planes_iff, N.spaceHomeo, fun p q hq => ?_, N.spaceHomeo_image_pastLine,
      N.spaceHomeo_image_futureLine⟩
    rw [N.spaceHomeo_mk]
    exact congrArg D.toSpace (Subtype.ext (hq.symm ▸ N.coe_closureHomeo p))
  · rintro ζ' ⟨hζ', h⟩
    obtain ⟨g, φ, hφ, -, hconj, ⟨hc, -, -⟩, ⟨hQ, -⟩, -⟩ := h 0
    obtain ⟨N⟩ := hN 0
    exact D.normal_zeta_unique (⟨g, φ, hφ, hζ', hc, hQ, hconj⟩ : D.Normal 0 ζ') N

/-! ## 11. Instances -/

/-- The geodesic `{(0, b e₂)}` of `ũAdS₃`, over `X₋₁ ∩ span(p₀, e₂)`. -/
def adsGeodE2 : Set (AdSCover 2) := range fun b : ℝ => AdSCover.mk 0 (b • eSp 1)

/-- **`{(0, b e₂)}` is a space-like geodesic, the component of `p̃₀` over `span(p₀, (0, (0, e₂)))`; it is not
`c̃` of record.** -/
theorem adsGeodE2_spec : IsAdsSpacelikeGeod adsGeodE2 ∧ adsGeodE2 ≠ adsInstLift ∧
    finrank ℝ (kSpan ((0 : ℝ), eSp 1)) = 2 ∧ IsKSpacelikePlane (-1) (kSpan ((0 : ℝ), eSp 1)) ∧
    adsGeodE2 = connectedComponentIn
      {w | (adsCover w : KAmb 2) ∈ kSection (-1) (kSpan ((0 : ℝ), eSp 1))} (adsCentre 0) := by
  have hσ : ((0 : ℝ), eSp 1) ≠ (0 : Causal.Minkowski 2) := fun h => by
    have := congrArg (fun x : Causal.Minkowski 2 => x.2 1) h
    simp [eSp] at this
  have h2 := finrank_kSpan hσ
  have hs : IsKSpacelikePlane (-1) (kSpan ((0 : ℝ), eSp 1)) :=
    ((kSpan_type_iff (by norm_num) hσ).1).2 (by simp [Causal.Flat.minkQ, eSp])
  have hcomp : adsGeodE2 = connectedComponentIn
      {w | (adsCover w : KAmb 2) ∈ kSection (-1) (kSpan ((0 : ℝ), eSp 1))} (adsCentre 0) := by
    obtain ⟨R, hR⟩ := HS.exists_rot_axis (d := 2) le_rfl ⟨eSp 1, mem_sphere_zero_iff_norm.2 (by simp [eSp])⟩
    have hR' : (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] _) (eSp 0) = eSp 1 := hR
    set g := kLinGroup (-1) 2 (HS.rot R)
    have hcov : ∀ w : AdSCover 2, adsCover (AdSCover.mk w.angle
        ((R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] _) w.space)) = g • adsCover w := fun w => Subtype.ext (by
      change adsCoverMap _ = ((adsCoverMap w).1, _)
      simp [adsCoverMap, adsRad, HS.rot_apply])
    obtain ⟨φ, hφ, hφ0⟩ := exists_isAdsLift g (hcov (adsCentre 0))
    have hφw : ∀ w, φ w = AdSCover.mk w.angle ((R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] _) w.space) :=
      fun w => congrFun (isCoveringMap_adsCover.eq_of_comp_eq φ.continuous
        (AdSCover.continuous_mk' continuous_angle ((LinearIsometryEquiv.continuous _).comp
          continuous_space)) (funext fun z => (hφ z).trans (hcov z).symm) (adsCentre 0) hφ0) w
    have h0 : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = kBase 2 := by
      rw [kLinGroup_apply, HS.rot_apply]; simp [kBase]
    have h1 : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1 = ((0 : ℝ), ((0 : ℝ), eSp 1)) := by
      rw [kLinGroup_apply, HS.rot_apply]
      simp only [adsBTZE1]; rw [hR']
    have hmap : kMap g adsInstP = kSpan ((0 : ℝ), eSp 1) := kMap_adsInstP_eq h2
      (by rw [h0]; exact Submodule.subset_span (by simp))
      (by rw [h1]; exact Submodule.subset_span (by simp))
    rw [← hφ.image_adsInstLift hmap (z := adsCentre 0) (by rw [hφw]; simp [adsCentre]),
      adsInstLift_eq_range, ← range_comp, adsGeodE2]
    congr 1
    funext b
    change _ = φ (adsGeodPt b)
    rw [hφw]
    simp only [adsGeodPt, angle_mk, space_mk, map_smul, hR']
  refine ⟨hcomp ▸ ⟨_, h2, hs, adsCentre 0, ?_, rfl⟩, fun h => ?_, h2, hs, hcomp⟩
  · rw [adsCover_adsCentre_zero]; exact kBase_mem_kSection_kSpan _ _
  · have h1 : (AdSCover.mk 0 ((1 : ℝ) • eSp 1) : AdSCover 2) ∈ adsInstLift := h ▸ ⟨1, rfl⟩
    rw [adsInstLift_eq_range] at h1
    obtain ⟨b, hb⟩ := h1
    have := congrArg (fun w : AdSCover 2 => w.space 1) hb
    simp [adsGeodPt, eSp] at this

/-- **Instance of (1) and (2)**: `P = span(p₀, (0, (0, e₂)))`, `z = p̃₀`, `γ` the boost of rapidity `1` of
`(t, y₁)` satisfy their hypotheses, and `γ ≠ 1`. -/
theorem adsGeneralGeodesic_instance :
    let P := kSpan ((0 : ℝ), eSp 1)
    let γ := kLinGroup (-1) 2 (HS.boost 0 1)
    finrank ℝ P = 2 ∧ IsKSpacelikePlane (-1) P ∧
      (adsCover (adsCentre 0 : AdSCover 2) : KAmb 2) ∈ kSection (-1) P ∧ γ ≠ 1 ∧
      ∀ q ∈ kSection (-1) P, (γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) q = q := by
  intro P γ
  have hγ : ∀ q : KAmb 2, (γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) q = (q.1,
      mink3 (Real.cosh 1 * q.2.1 + Real.sinh 1 * q.2.2 0)
        (Real.cosh 1 * q.2.2 0 + Real.sinh 1 * q.2.1) (q.2.2 1)) := fun q => by
    rw [kLinGroup_apply]
    conv_lhs => rw [eq_mink3 q.2, boost_zero_mink3]
  refine ⟨adsGeodE2_spec.2.2.1, adsGeodE2_spec.2.2.2.1, ?_, fun h => ?_, fun q hq => ?_⟩
  · rw [adsCover_adsCentre_zero]; exact kBase_mem_kSection_kSpan _ _
  · have h1 := hγ ((0 : ℝ), mink3 1 0 0)
    rw [h] at h1
    have := congrArg (fun q : KAmb 2 => q.2.2 0) h1
    simp at this
    exact (Real.sinh_pos_iff.2 one_pos).ne' this.symm
  · obtain ⟨a, b, rfl⟩ := mem_kSpan.1 hq.2
    rw [hγ]
    refine Prod.ext rfl (mink3_ext ?_ ?_ ?_) <;> simp [eSp]

/-- The time-like plane `{y₁ = 0} = span(p₀, e_t, e₂)`. -/
def adsPlaneY1 : Submodule ℝ (KAmb 2) :=
  LinearMap.ker ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap ∘ₗ
    (LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))) ∘ₗ (LinearMap.snd ℝ ℝ (Causal.Minkowski 2)))

theorem mem_adsPlaneY1 {v : KAmb 2} : v ∈ adsPlaneY1 ↔ v.2.2 0 = 0 := by simp [adsPlaneY1]

theorem adsPlaneY1_spec : finrank ℝ adsPlaneY1 = 3 ∧ IsKTimelikeTGPlane (-1) adsPlaneY1 := by
  constructor
  · set f := ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap ∘ₗ
      (LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))) ∘ₗ (LinearMap.snd ℝ ℝ (Causal.Minkowski 2)))
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 (fun x => ⟨(0, (0, EuclideanSpace.single 0 x)), by simp [f]⟩),
      finrank_top, Module.finrank_self, finrank_kAmb] at h1
    have h2 : finrank ℝ (LinearMap.ker f) = 3 := by omega
    exact h2
  · have hσ : ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) ≠ 0 := fun h => by
      have := congrArg Prod.fst h; simp at this
    refine ⟨_, fun v hv => ?_, finrank_kSpan hσ, adsInst_timelike.1⟩
    obtain ⟨a, b, rfl⟩ := mem_kSpan.1 hv
    exact mem_adsPlaneY1.2 (by simp)

/-- **Instance 1: the geodesic over `span(p₀, (0, (0, e₂)))`.** With `Q₁ = {y₁ = 0}` and `γ` the boost of
rapidity `1` of `(t, y₁)`, there is a datum with `c = {(0, b e₂)}`; its `ζ` is `1`, and its `W`, `P₁`, `ℬ` are the
images of those of record `(φ₁, 1)`, every `φ₁`. -/
theorem adsGeneralData_instance_e2 :
    ∃ D : AdSBTZData, D.c = adsGeodE2 ∧ D.Q₁ = adsPlaneY1 ∧
      D.γ = kLinGroup (-1) 2 (HS.boost 0 1) ∧ ∀ φ₁, Nonempty (D.Normal φ₁ 1) := by
  set γ := kLinGroup (-1) 2 (HS.boost 0 1)
  have hγ : ∀ q : KAmb 2, (γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) q = (q.1,
      mink3 (Real.cosh 1 * q.2.1 + Real.sinh 1 * q.2.2 0)
        (Real.cosh 1 * q.2.2 0 + Real.sinh 1 * q.2.1) (q.2.2 1)) := fun q => by
    rw [kLinGroup_apply]
    conv_lhs => rw [eq_mink3 q.2, boost_zero_mink3]
  have hfixc : ∀ z ∈ adsGeodE2, γ • adsCover z = adsCover z := by
    rintro _ ⟨b, rfl⟩
    refine Subtype.ext ?_
    change (γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsCoverMap _) = adsCoverMap _
    rw [hγ]
    refine Prod.ext rfl (mink3_ext ?_ ?_ ?_) <;> simp [adsCoverMap, eSp]
  have hmem0 : (adsCentre 0 : AdSCover 2) ∈ adsGeodE2 := ⟨0, by simp [adsCentre]⟩
  obtain ⟨Γ, hΓ, hΓ0⟩ := exists_isAdsLift γ (z₀ := adsCentre 0) (e₀ := adsCentre 0)
    (hfixc _ hmem0).symm
  have hn : (γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((0 : ℝ), mink3 1 0 0) =
      ((0 : ℝ), mink3 (Real.cosh 1) (Real.sinh 1) 0) := by rw [hγ]; simp
  have hs1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.2 one_pos).ne'
  let D : AdSBTZData := ⟨adsGeodE2, adsGeodE2_spec.1, adsPlaneY1, adsPlaneY1_spec.1,
    adsPlaneY1_spec.2, by
      rintro _ ⟨b, rfl⟩
      rw [adsCover_mem_kSection_iff, mem_adsPlaneY1]
      simp [adsCoverMap, eSp], γ, Γ, hΓ, fun h => by
        have h1 := (h ▸ hΓ).gElt_unique (h := 1) (fun z => by simp)
        rw [h1] at hn
        have := congrArg (fun q : KAmb 2 => q.2.2 0) hn
        simp at this
        exact hs1 this.symm,
    hΓ.fix_of_fix_point adsGeodE2_spec.1 hfixc hmem0 hΓ0⟩
  obtain ⟨ζ, hζ, hN⟩ := D.exists_normal
  have h1 : ζ = 1 := by
    obtain ⟨N⟩ := hN 0
    have h := N.cosh_zeta (n := ((0 : ℝ), mink3 1 0 0)) (by
      rintro _ ⟨b, rfl⟩
      simp only [kPolar, minkB_coords]
      simp [adsCoverMap, eSp])
    change kPolar (-1) _ ((γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) _) = _ at h
    rw [hn] at h
    simp only [kPolar, kForm, minkB_coords, minkQ_coords] at h
    simp at h
    exact Real.cosh_injOn hζ.le (mem_Ici.2 zero_le_one) h.symm
  exact ⟨D, rfl, rfl, rfl, h1 ▸ hN⟩

/-- **Instance 2: `ζ < 0` at the geodesic of record.** There is a datum with `c = c̃`, `Q₁ = V₀`,
`γ = γ_{−1}`: its `P₂` is `P(−1)`, its `W` is `W(−1, 1) = {−1 < φ < 0}`, and its `ζ` is `1`: it is the image of the
data of record `(φ₁, 1)` by an isometry, for every `φ₁` (for `φ₁ = 0` the proof uses the lift of `ρ`). -/
theorem adsGeneralData_instance_neg :
    ∃ D : AdSBTZData, D.c = adsInstLift ∧ D.Q₁ = adsBTZPlaneSub 0 ∧ D.γ = adsBTZGamma (-1) ∧
      D.P₁ = adsBTZHalfPlane 0 ∧ D.P₂ = adsBTZHalfPlane (-1) ∧ D.W = adsBTZW (-1) 1 ∧
      ∀ φ₁, Nonempty (D.Normal φ₁ 1) := by
  obtain ⟨Γ, hΓ, hΓ0⟩ := exists_isAdsLift (adsBTZGamma (-1)) (z₀ := adsCentre 0) (e₀ := adsCentre 0)
    (adsCover_eq_smul_centre (by rw [adsBTZGamma_apply_kBase, adsCover_adsCentre_zero]))
  let D : AdSBTZData := ⟨adsInstLift, isAdsSpacelikeGeod_adsInstLift, adsBTZPlaneSub 0,
    (adsBTZPlaneSub_spec 0).1, (adsBTZPlaneSub_spec 0).2.2.1, (adsBTZPlaneSub_spec 0).2.2.2,
    adsBTZGamma (-1), Γ, hΓ, fun h =>
      adsBTZGamma_ne_one (by norm_num) ((h ▸ hΓ).gElt_unique (h := 1) (fun z => by simp)),
    hΓ.fix_adsInstLift hΓ0⟩
  obtain ⟨r, hr, -, -, hc, -, -, -, -, -, hP, hW⟩ := exists_isAdsLift_adsRhoGamma
  let N : D.Normal 0 1 := ⟨adsRhoGamma, r, hr, one_pos, hc,
    by rw [kMap_adsRhoGamma_planeSub, neg_zero], (adsBTZGamma_neg_conj 1).1⟩
  obtain ⟨ζ, -, hN⟩ := D.exists_normal
  have h1 : ζ = 1 := by obtain ⟨N'⟩ := hN 0; exact D.normal_zeta_unique N' N
  refine ⟨D, rfl, rfl, rfl, ?_, ?_, ?_, h1 ▸ hN⟩
  · rw [← N.image_P₁]; exact (hP 0).trans (by rw [neg_zero])
  · rw [← N.image_P₂]; exact (hP (0 + 1)).trans (by rw [zero_add])
  · rw [← N.image_W]; exact (hW 0 1).trans (by norm_num)

end GX
