import GX.BBS.VertexOwnFutures
import GX.BBS.HSLeafEndsRegular

/-!
# BBS § 3.6, `bbslem:CTC`, for the causal curves of the suspension `e(Σ)` itself: `e(Σ)` has a closed causal curve iff the de Sitter region of `Σ` has one, the vertex and the singular rays allowed; and then every neighbourhood of the vertex contains closed causal curves of arbitrarily small length

Target `T-bbs-ctc-own` (`roadmap/roadmap.toml`; DEC-213, DEC-231 (a), DEC-253 (a), DEC-256 (b), DEC-272 (c),
DEC-275 (a), DEC-331, DEC-333; `papers/bbs/NOTES-3+1.md` N67 § 5). 0 `sorry`, standard axioms only.

* **`bbslem:CTC`** — `colI_v1.tex:1066` — the three clauses of the lemma, `κ = −1`, in the readings of the
  checklist: `GX.IsSingularHSSurface.bbslem_CTC` (for `A`), `GX.LiftedSingularHSStructure.bbslem_CTC` (for a
  lifted `B`).

> Let $\Sigma$ be a singular HS-surface. Then the singular AdS-manifold $e(\Sigma)$ contains closed
> causal curves (CCC in short) if and only if the de Sitter region of $\Sigma$ contains CCC. Moreover, if
> it is the case, every neighborhood of the vertex of $e(\Sigma)$ contains a CCC of arbitrarly small
> length. (l.1068–1070)
>
> Since $\lambda(\epsilon)$ tends to $0$ with $\epsilon$, it follows that if $\Sigma$ has a CCC, then
> $e(\Sigma)$ has a CCC of arbitrarily short length. (l.1094–1095)

## The printed clauses and their declarations

`B` is a lifted singular HS-surface with `B.toSingular = A`; `p₀` is the vertex.

| printed | declaration |
|---|---|
| « `e(Σ)` contains CCC » iff « the de Sitter region of `Σ` contains CCC » | first clause of `bbslem_CTC`, that is `GX.LiftedSingularHSStructure.exists_isClosedOwnCurve_iff` (`GX.BBS.VertexOwnFutures`) at `κ = −1` |
| « every neighborhood of the vertex contains a CCC » | second clause: every `U ∈ 𝓝 x`, `x ∈ Susp.O`; for a given closed `Γ`, `IsClosedOwnCurve.exists_near_vertex` (same directions as `Γ`) |
| « of arbitrarly small length » | second clause: for every `ε > 0`, such a curve in `U` with an inscribed polygon of length `< ε`, so `ownLength Γ < ε` |

## Main declarations

* **The dilation in `ℝ^{1,2}`** (§ 1): `GX.dilFactor c q`; `GX.sqrt_one_add_dil`, `GX.dil_half_tanh` (it is
  `tanh (ρ/2) ↦ c tanh (ρ/2)`, `cosh ρ = √(1 + Q)`); `GX.kPolar_dil` (`P′ − 1 = 4c² (P − 1)/(N₁ N₂)`);
  **`GX.kle_dil`** (it keeps `KLe (−1)` on `{Q ≥ 0}`, `0 < c ≤ 1`); `GX.one_sub_le_kPolar_dil`.
* **The dilation of `e(Σ)`** (§ 2): `GX.LiftedSingularHSStructure.dil`; `continuousAt_valQ` (off the vertex, at
  the points of the rays over `𝒮` too), `continuous_dil` (on `e(Σ)`), `dil_mem_suspCone`, `injOn_dil`,
  `dil_r_le`; `exists_devVal_of_scaled`, `exists_devVal` (developed values in a local model at a singular
  point).
* **The length** (§ 3): `IsChord`, `IsPolygon`, `ownLength`.
* **Along the curves** (§ 4): `exists_window_reg`, `exists_window_ray`, `IsOwnCurve.exists_window`;
  `IsOwnCurve.dil`, `IsClosedOwnCurve.dil`; `exists_dil_mem_ball`, `exists_dil_polygon`;
  `IsClosedOwnCurve.exists_near_vertex`.
* **The lemma** (§ 5): `LiftedSingularHSStructure.bbslem_CTC`, `exists_isExtClosedCausalCurve_reg_iff` (every
  `κ`), `IsSingularHSSurface.bbslem_CTC`.
* **Instances** (§ 6): `GX.exists_misner_ctc_own` (both sides hold), `GX.exists_elliptic_no_ctc_own` (neither;
  `𝒮` and `dS²(Σ)` not empty), `GX.ownLength_poleCurve` (a causal curve of length `1/2`).

## Hypothesis checklist

| BBS | here |
|---|---|
| `Σ` a singular HS-surface (l.1068) | ⚠ `IsSingularHSSurface S A` with `S` paracompact (DEC-253 (a)), used only for the existence of `B` |
| « the singular AdS-manifold `e(Σ)` » | ✓ `B.kSuspStructure (−1)`, for every `B` with `B.toSingular = A` which is a lifted singular HS-surface (DEC-331 (c)) |
| « `e(Σ)` contains CCC » | ⚠ reading DEC-331 (a): `IsClosedOwnCurve (−1) (KLe (−1))`, closed, not constant; the rays over `𝒮` allowed, the vertex with the clause read in `e(Σ)` |
| « the de Sitter region of `Σ` contains CCC » | ⚠ reading DEC-331 (d): `IsExtClosedCausalCurve (−1)` (DEC-272 (c), closed radius DEC-275 (a)) with values in `dsPart`, singular points included |
| « every neighborhood of the vertex » | ✓ every `U ∈ 𝓝 x` |
| « of arbitrarly small length » | ⚠ reading DEC-333: `ownLength` as small as one likes, SCOPE (b), for curves inside the given neighbourhood of the vertex (DEC-256 (b)) |

## SCOPE (disclosed)

* **(a) The curves of `Σ`.** An extended closed causal curve of `Σ` is a `σ` with a radius `r` such that
  `[σ, r]` is a causal curve of `e(Σ)`. So for the curves through `𝒮` the « if » is the definition, and the
  content of the « only if » is that a closed curve avoids the vertex and its light cone, that `σ` is in `dS²(Σ)`
  and that it is not constant. For the curves in `dS²(Σ) ∖ 𝒮` the notion is, for existence, the intrinsic one,
  `HasCCC`: third clause of `IsSingularHSSurface.bbslem_CTC`.
* **(b) The length.** The paper defines no length for a causal curve of `e(Σ)`; its proof multiplies the norms
  of tangent vectors by `λ(ε)` (l.1091–1092). Here (DEC-333) it is the infimum of the lengths of the inscribed
  polygons whose sides are causal geodesics of `AdS₃`, read in one chart, or in one local model with one end
  on the singular line. For a curve without an inscribed polygon the value is `0` by convention, so the theorem
  also gives the polygon; a curve through the vertex need not have one, and a closed own causal curve always has
  one (compiled in `campaign/T-bbs-ctc-own/AUDIT-1.json`, `probe_exists_polygon`; not in this file). As every
  Lorentzian length, it is `0` on a broken light-like curve, so that a small length alone says little of the
  shape of a curve: `IsClosedOwnCurve.exists_near_vertex` gives it for curves with the directions of a given one.
  That a finer polygon is not longer, and that for a differentiable curve the length is the integral of
  `√(−g)`, are not proved.
* **(c) The construction.** The paper pushes the curve of `Σ` to the points at distance `ε` from the vertex
  (`f_ε`, l.1089–1095). Here the closed curve of `e(Σ)` is dilated and stays over the same directions; no
  projection to a hypersurface is used.
* **(d) `κ = −1`** in the second clause; the first holds for every `κ` (`exists_isClosedOwnCurve_iff`).
* **(e) Instances.** The closed curve given for the Misner instance is that of `GX.exists_misner_own`, which
  meets no ray over `𝒮`; one which meets such a ray
  comes from `GX.ExtLeafCCC.parabolic_instance` (`GX.BBS.ExtLeafCCC`), over a regular point declared singular.
* **(f) Not here.** What « CCC » means at l.1116 and l.2044 (OQ-193); the metric of l.1080–1081.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The dilation in `ℝ^{1,2}`, read through `Ξ₋₁` -/

section Algebra

/-- The denominator `(X + 1) − c² (X − 1)`, `X = √(1 + q)`. -/
def dilDen (c q : ℝ) : ℝ := (√(1 + q) + 1) - c ^ 2 * (√(1 + q) - 1)

/-- **The factor of the dilation**: `2c / ((X + 1) − c² (X − 1))`, `X = √(1 + q)`. At `q = sinh² ρ`
it is `sinh ρ′ / sinh ρ` with `tanh (ρ′/2) = c tanh (ρ/2)`. -/
def dilFactor (c q : ℝ) : ℝ := 2 * c / dilDen c q

theorem dilDen_pos {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (q : ℝ) : 0 < dilDen c q := by
  have h := Real.sqrt_nonneg (1 + q)
  have : c ^ 2 ≤ 1 := pow_le_one₀ hc.le hc1
  unfold dilDen; nlinarith [pow_pos hc 2]

theorem two_le_dilDen {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {q : ℝ} (hq : 0 ≤ q) :
    2 ≤ dilDen c q := by
  have h : 1 ≤ √(1 + q) := Real.one_le_sqrt.2 (by linarith)
  have : c ^ 2 ≤ 1 := pow_le_one₀ hc.le hc1
  unfold dilDen; nlinarith

theorem dilFactor_pos {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (q : ℝ) : 0 < dilFactor c q :=
  div_pos (by linarith) (dilDen_pos hc hc1 q)

/-- The factor is at most `c` outside the open time-like cones. -/
theorem dilFactor_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {q : ℝ} (hq : 0 ≤ q) :
    dilFactor c q ≤ c := by
  have h := two_le_dilDen hc hc1 hq
  rw [dilFactor, div_le_iff₀ (by linarith)]; nlinarith

theorem dilFactor_one (q : ℝ) : dilFactor 1 q = 1 := by
  unfold dilFactor dilDen; ring_nf

theorem continuous_dilFactor {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : Continuous (dilFactor c) := by
  have h : Continuous fun q : ℝ => √(1 + q) := (continuous_const.add continuous_id).sqrt
  exact continuous_const.div ((h.add continuous_const).sub (continuous_const.mul
    (h.sub continuous_const))) fun q => (dilDen_pos hc hc1 q).ne'

/-- The identity behind the dilation: `cosh ρ′ = ((X + 1) + c² (X − 1)) / ((X + 1) − c² (X − 1))`. -/
theorem sqrt_one_add_dil {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {q : ℝ} (hq : 0 ≤ q) :
    √(1 + dilFactor c q ^ 2 * q) = ((√(1 + q) + 1) + c ^ 2 * (√(1 + q) - 1)) / dilDen c q := by
  have hN := dilDen_pos hc hc1 q
  have h1 : 1 ≤ √(1 + q) := Real.one_le_sqrt.2 (by linarith)
  have hs : √(1 + q) ^ 2 = 1 + q := Real.sq_sqrt (by linarith)
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (div_nonneg (by nlinarith [sq_nonneg c]) hN.le)]
  have hN' := hN.ne'
  rw [dilFactor]
  field_simp
  unfold dilDen
  generalize √(1 + q) = X at *
  obtain rfl : q = X ^ 2 - 1 := by linarith
  ring

/-- **The dilation is `tanh (ρ/2) ↦ c tanh (ρ/2)`**, squared: `tanh² (ρ/2) = (X − 1)/(X + 1)` with
`X = cosh ρ = √(1 + q)`, `q = sinh² ρ`. -/
theorem dil_half_tanh {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {q : ℝ} (hq : 0 ≤ q) :
    (√(1 + dilFactor c q ^ 2 * q) - 1) / (√(1 + dilFactor c q ^ 2 * q) + 1) =
      c ^ 2 * ((√(1 + q) - 1) / (√(1 + q) + 1)) := by
  have hN := (dilDen_pos hc hc1 q).ne'
  rw [sqrt_one_add_dil hc hc1 hq, div_sub_one hN, div_add_one hN, div_div_div_cancel_right₀ hN,
    show √(1 + q) + 1 + c ^ 2 * (√(1 + q) - 1) + dilDen c q = 2 * (√(1 + q) + 1) by
      unfold dilDen; ring,
    show √(1 + q) + 1 + c ^ 2 * (√(1 + q) - 1) - dilDen c q = 2 * (c ^ 2 * (√(1 + q) - 1)) by
      unfold dilDen; ring, mul_div_mul_left _ _ two_ne_zero, mul_div_assoc]

theorem kStraight_neg_one_of_nonneg {v : 𝕄} (h : 0 ≤ Causal.Flat.minkQ v) :
    kStraight (-1) v = (√(1 + Causal.Flat.minkQ v), v) := by
  have h' : -1 * Causal.Flat.minkQ v ≤ 0 := by linarith
  simp only [kStraight, kStrX_of_nonpos h', kStrM_of_nonpos h', one_smul]
  congr 2; ring

/-- The time components of two causal vectors with `⟨w, w′⟩ < 0` do not have opposite signs. -/
theorem mul_fst_nonneg_of_causal {w w' : 𝕄} (h : Causal.Flat.minkQ w ≤ 0)
    (h' : Causal.Flat.minkQ w' ≤ 0) (hB : Causal.Flat.minkB w w' < 0) : 0 ≤ w.1 * w'.1 := by
  by_contra hn
  push Not at hn
  simp only [Causal.Flat.minkQ] at h h'
  simp only [Causal.Flat.minkB] at hB
  have h1 : ‖w.2‖ ≤ |w.1| := by
    simpa using sq_le_sq.1 (show ‖w.2‖ ^ 2 ≤ w.1 ^ 2 by linarith)
  have h2 : ‖w'.2‖ ≤ |w'.1| := by
    simpa using sq_le_sq.1 (show ‖w'.2‖ ^ 2 ≤ w'.1 ^ 2 by linarith)
  have h3 := abs_le.1 (abs_real_inner_le_norm w.2 w'.2)
  have h4 : ‖w.2‖ * ‖w'.2‖ ≤ |w.1| * |w'.1| :=
    mul_le_mul h1 h2 (norm_nonneg _) (abs_nonneg _)
  rw [← abs_mul, abs_of_neg hn] at h4
  linarith

/-- **The polar after the dilation**: `P′ − 1 = 4 c² (P − 1) / (N₁ N₂)`. -/
theorem kPolar_dil {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {u v : 𝕄} (hu : 0 ≤ Causal.Flat.minkQ u)
    (hv : 0 ≤ Causal.Flat.minkQ v) :
    kPolar (-1) (kStraight (-1) (dilFactor c (Causal.Flat.minkQ u) • u))
        (kStraight (-1) (dilFactor c (Causal.Flat.minkQ v) • v)) - 1 =
      4 * c ^ 2 * (kPolar (-1) (kStraight (-1) u) (kStraight (-1) v) - 1) /
        (dilDen c (Causal.Flat.minkQ u) * dilDen c (Causal.Flat.minkQ v)) := by
  have hN₁ := (dilDen_pos hc hc1 (Causal.Flat.minkQ u)).ne'
  have hN₂ := (dilDen_pos hc hc1 (Causal.Flat.minkQ v)).ne'
  rw [kStraight_neg_one_of_nonneg hu, kStraight_neg_one_of_nonneg hv, kStraight_neg_one_of_nonneg
    (by rw [Causal.Flat.minkQ_smul]; positivity), kStraight_neg_one_of_nonneg
    (by rw [Causal.Flat.minkQ_smul]; positivity)]
  simp only [kPolar, Causal.Flat.minkQ_smul, Causal.Flat.minkB_smul_left,
    Causal.Flat.minkB_smul_right, sqrt_one_add_dil hc hc1 hu, sqrt_one_add_dil hc hc1 hv]
  simp only [dilFactor]
  field_simp
  unfold dilDen
  ring

/-- **The dilation keeps the relation** (`κ = −1`): two points outside the open time-like cones of `p₀`
related by `KLe` stay related after the distances to `p₀` have been changed by
`tanh (ρ′/2) = c tanh (ρ/2)`, `0 < c ≤ 1`. -/
theorem kle_dil {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {u v : 𝕄} (hu : 0 ≤ Causal.Flat.minkQ u)
    (hv : 0 ≤ Causal.Flat.minkQ v) (h : KLe (-1) (kStraight (-1) u) (kStraight (-1) v)) :
    KLe (-1) (kStraight (-1) (dilFactor c (Causal.Flat.minkQ u) • u))
      (kStraight (-1) (dilFactor c (Causal.Flat.minkQ v) • v)) := by
  have hm := fun w : 𝕄 => (kStraight_mem_kE (-1) w).1
  rw [kle_neg_one_iff (hm _) (hm _)] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  have hP := kPolar_dil hc hc1 hu hv
  have hN₁ := dilDen_pos hc hc1 (Causal.Flat.minkQ u)
  have hN₂ := dilDen_pos hc hc1 (Causal.Flat.minkQ v)
  have hN := mul_pos hN₁ hN₂
  have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ hc.le hc1
  have hc0 : 0 < c ^ 2 := pow_pos hc 2
  have hX₁ : 1 ≤ √(1 + Causal.Flat.minkQ u) := Real.one_le_sqrt.2 (by linarith)
  have hX₂ : 1 ≤ √(1 + Causal.Flat.minkQ v) := Real.one_le_sqrt.2 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · -- `−1 < P′`
    have key : -2 * (dilDen c (Causal.Flat.minkQ u) * dilDen c (Causal.Flat.minkQ v)) <
        4 * c ^ 2 * (kPolar (-1) (kStraight (-1) u) (kStraight (-1) v) - 1) := by
      have e : dilDen c (Causal.Flat.minkQ u) * dilDen c (Causal.Flat.minkQ v) =
          4 * c ^ 2 + (1 - c ^ 2) * ((√(1 + Causal.Flat.minkQ u) + 1) *
            (√(1 + Causal.Flat.minkQ v) + 1) - c ^ 2 * ((√(1 + Causal.Flat.minkQ u) - 1) *
            (√(1 + Causal.Flat.minkQ v) - 1))) := by unfold dilDen; ring
      have h0 : 0 ≤ (√(1 + Causal.Flat.minkQ u) + 1) * (√(1 + Causal.Flat.minkQ v) + 1) -
          c ^ 2 * ((√(1 + Causal.Flat.minkQ u) - 1) * (√(1 + Causal.Flat.minkQ v) - 1)) := by
        have := mul_nonneg (sub_nonneg.2 hX₁) (sub_nonneg.2 hX₂)
        nlinarith
      have := mul_nonneg (sub_nonneg.2 hc2) h0
      nlinarith
    have : -2 < 4 * c ^ 2 * (kPolar (-1) (kStraight (-1) u) (kStraight (-1) v) - 1) /
        (dilDen c (Causal.Flat.minkQ u) * dilDen c (Causal.Flat.minkQ v)) :=
      (lt_div_iff₀ hN).2 key
    linarith
  · have : 4 * c ^ 2 * (kPolar (-1) (kStraight (-1) u) (kStraight (-1) v) - 1) /
        (dilDen c (Causal.Flat.minkQ u) * dilDen c (Causal.Flat.minkQ v)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
        hN.le
    linarith
  · -- the time orientation
    rw [kStraight_neg_one_of_nonneg hu, kStraight_neg_one_of_nonneg hv] at h2 h3
    rw [kStraight_neg_one_of_nonneg (by rw [Causal.Flat.minkQ_smul]; positivity),
      kStraight_neg_one_of_nonneg (by rw [Causal.Flat.minkQ_smul]; positivity)]
    simp only [kPolar] at h2
    simp only [adsTime, Causal.Flat.minkQ_smul, sqrt_one_add_dil hc hc1 hu,
      sqrt_one_add_dil hc hc1 hv, Prod.smul_fst, smul_eq_mul] at h3 ⊢
    have hs₁ : √(1 + Causal.Flat.minkQ u) ^ 2 = 1 + Causal.Flat.minkQ u :=
      Real.sq_sqrt (by linarith)
    have hs₂ : √(1 + Causal.Flat.minkQ v) ^ 2 = 1 + Causal.Flat.minkQ v :=
      Real.sq_sqrt (by linarith)
    have hBuv := Causal.Flat.minkB_comm u v
    set X := √(1 + Causal.Flat.minkQ u)
    set Y := √(1 + Causal.Flat.minkQ v)
    set β := Causal.Flat.minkB u v
    have hq₁ : Causal.Flat.minkB u u = X ^ 2 - 1 := by rw [← Causal.Flat.minkQ_eq_minkB]; linarith
    have hq₂ : Causal.Flat.minkB v v = Y ^ 2 - 1 := by rw [← Causal.Flat.minkQ_eq_minkB]; linarith
    have hβ : X * Y - 1 ≤ β := by linarith
    set w : 𝕄 := (X + 1) • v - (Y + 1) • u
    set w' : 𝕄 := (X - 1) • v - (Y - 1) • u
    have eB : ∀ a b a' b' : ℝ, Causal.Flat.minkB (a • v - b • u) (a' • v - b' • u) =
        a * a' * (Y ^ 2 - 1) - (a * b' + b * a') * β + b * b' * (X ^ 2 - 1) := by
      intro a b a' b'
      simp only [Causal.Flat.minkB_sub_left, Causal.Flat.minkB_sub_right,
        Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, hq₁, hq₂, ← hBuv]
      ring
    have hw : Causal.Flat.minkQ w ≤ 0 := by
      rw [Causal.Flat.minkQ_eq_minkB, eB, show (X + 1) * (X + 1) * (Y ^ 2 - 1) -
        ((X + 1) * (Y + 1) + (Y + 1) * (X + 1)) * β + (Y + 1) * (Y + 1) * (X ^ 2 - 1) =
        (X + 1) * (Y + 1) * (2 * (X * Y - 1 - β)) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hw' : Causal.Flat.minkQ w' ≤ 0 := by
      rw [Causal.Flat.minkQ_eq_minkB, eB, show (X - 1) * (X - 1) * (Y ^ 2 - 1) -
        ((X - 1) * (Y - 1) + (Y - 1) * (X - 1)) * β + (Y - 1) * (Y - 1) * (X ^ 2 - 1) =
        (X - 1) * (Y - 1) * (2 * (X * Y - 1 - β)) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sub_nonneg.2 hX₁) (sub_nonneg.2 hX₂)) (by linarith)
    have hww : Causal.Flat.minkB w w' ≤ -2 * (X - Y) ^ 2 := by
      have h0 : 0 ≤ X * Y - 1 := by nlinarith
      rw [eB, show (X + 1) * (X - 1) * (Y ^ 2 - 1) - ((X + 1) * (Y - 1) + (Y + 1) * (X - 1)) * β +
        (Y + 1) * (Y - 1) * (X ^ 2 - 1) = -2 * (X - Y) ^ 2 - 2 * ((X * Y - 1) * (β - (X * Y - 1)))
        by ring]
      linarith [mul_nonneg h0 (sub_nonneg.2 hβ)]
    have hw1 : w.1 = (X + 1) * v.1 - (Y + 1) * u.1 := rfl
    have hw1' : w'.1 = (X - 1) * v.1 - (Y - 1) * u.1 := rfl
    have hsum : 0 ≤ w.1 + w'.1 := by rw [hw1, hw1']; linarith
    have hprod : 0 ≤ w.1 * w'.1 := by
      rcases eq_or_ne X Y with hXY | hXY
      · rw [hw1, hw1', ← hXY]
        have : ((X + 1) * v.1 - (X + 1) * u.1) * ((X - 1) * v.1 - (X - 1) * u.1) =
          (X ^ 2 - 1) * (v.1 - u.1) ^ 2 := by ring
        rw [this]; exact mul_nonneg (by nlinarith) (sq_nonneg _)
      · refine mul_fst_nonneg_of_causal hw hw' (hww.trans_lt ?_)
        have := pow_pos (abs_pos.2 (sub_ne_zero.2 hXY)) 2
        rw [sq_abs] at this; linarith
    have hw0 : 0 ≤ w.1 := by by_contra hn; push Not at hn; nlinarith
    have hfin : 0 ≤ w.1 + c ^ 2 * w'.1 := by nlinarith
    have e : ((X + 1) + c ^ 2 * (X - 1)) / dilDen c (Causal.Flat.minkQ u) *
          (dilFactor c (Causal.Flat.minkQ v) * v.1) -
        ((Y + 1) + c ^ 2 * (Y - 1)) / dilDen c (Causal.Flat.minkQ v) *
          (dilFactor c (Causal.Flat.minkQ u) * u.1) =
        2 * c * (w.1 + c ^ 2 * w'.1) /
          (dilDen c (Causal.Flat.minkQ u) * dilDen c (Causal.Flat.minkQ v)) := by
      have h1 := hN₁.ne'
      have h2 := hN₂.ne'
      rw [hw1, hw1', dilFactor, dilFactor]
      field_simp
      ring
    rw [e]
    positivity

/-- **After the dilation the polar is close to `1`**, uniformly. -/
theorem one_sub_le_kPolar_dil {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {u v : 𝕄}
    (hu : 0 ≤ Causal.Flat.minkQ u) (hv : 0 ≤ Causal.Flat.minkQ v)
    (h : KLe (-1) (kStraight (-1) u) (kStraight (-1) v)) :
    1 - 2 * c ^ 2 ≤ kPolar (-1) (kStraight (-1) (dilFactor c (Causal.Flat.minkQ u) • u))
      (kStraight (-1) (dilFactor c (Causal.Flat.minkQ v) • v)) := by
  have hP := kPolar_dil hc hc1 hu hv
  have hN := mul_le_mul (two_le_dilDen hc hc1 hu) (two_le_dilDen hc hc1 hv) (by norm_num)
    (by linarith [two_le_dilDen hc hc1 hu])
  have : -(2 * c ^ 2) ≤ 4 * c ^ 2 * (kPolar (-1) (kStraight (-1) u) (kStraight (-1) v) - 1) /
      (dilDen c (Causal.Flat.minkQ u) * dilDen c (Causal.Flat.minkQ v)) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [h.1, mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 2 * c ^ 2),
      mul_pos (pow_pos hc 2) (by linarith [h.1] :
        0 < kPolar (-1) (kStraight (-1) u) (kStraight (-1) v) + 1)]
  linarith

end Algebra

namespace LiftedSingularHSStructure

/-! ## 2. The dilation of `e(Σ)` -/

section Dil

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄}

/-- **The dilation of `e(Σ)` of ratio `c`**: `[σ, r] ↦ [σ, r′]`, `r′ = dilFactor c Q · r`, `Q` that of the
developed value (`valQ`), which is positive over `dS²(Σ)` (`valQ_pos`); there, with `Q = sinh² ρ`, it is
`tanh (ρ/2) ↦ c tanh (ρ/2)` (`dil_half_tanh`). -/
def dil (B : LiftedSingularHSStructure S) (ω : S → 𝕄) (c : ℝ) (z : Susp S) : Susp S :=
  Susp.mk (z.dir, Real.toNNReal (dilFactor c (B.valQ ω z) * z.r))

variable {c : ℝ}

theorem coe_dil_r (hc : 0 < c) (hc1 : c ≤ 1) (z : Susp S) :
    ((B.dil ω c z).r : ℝ) = dilFactor c (B.valQ ω z) * z.r :=
  Real.coe_toNNReal _ (mul_nonneg (dilFactor_pos hc hc1 _).le (NNReal.coe_nonneg _))

theorem dil_r_pos (hc : 0 < c) (hc1 : c ≤ 1) {z : Susp S} (hz : 0 < z.r) :
    0 < (B.dil ω c z).r :=
  Real.toNNReal_pos.2 (mul_pos (dilFactor_pos hc hc1 _) (NNReal.coe_pos.2 hz))

theorem dil_dir (hc : 0 < c) (hc1 : c ≤ 1) {z : Susp S} (hz : 0 < z.r) :
    (B.dil ω c z).dir = z.dir :=
  Susp.dir_mk_of_pos (q := (z.dir, _)) (dil_r_pos (B := B) (ω := ω) hc hc1 hz)

/-- The dilation in a cone chart. -/
theorem radial_dil (hc : 0 < c) (hc1 : c ≤ 1) {z : Susp S} (hz : 0 < z.r) (a : LiftedChart S) :
    a.radial (B.dil ω c z) = dilFactor c (B.valQ ω z) • a.radial z := by
  rw [radial_eq, radial_eq, coe_dil_r hc hc1, dil_dir hc hc1 hz, smul_smul]

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}

/-- **The developed values in a local model at a singular point, after a change of radius**: those of
`[σ, l r]` are the `Ξ (l v)`, `Ξ v` a developed value of `[σ, r]`. -/
theorem exists_devVal_of_scaled {κ : ℝ} {φ : OpenPartialHomeomorph S (BiSusp L)}
    (hφ : B.IsLiftedIso Δ.liftedSusp φ) {z z' : Susp S} (hz : 0 < z.r) (hzφ : z.dir ∈ φ.source)
    (hω : z.dir ∈ B.sing → ω z.dir = C.poleDir (φ z.dir)) {l : ℝ} (hl : 0 < l)
    (hd : z'.dir = z.dir) (hr : (z'.r : ℝ) = l * z.r) {q' : KAmb 2}
    (hq' : Δ.IsDevVal κ (Susp.posChart φ z') q') :
    ∃ v, B.IsRad ω z v ∧ Δ.IsDevVal κ (Susp.posChart φ z) (kStraight κ v) ∧
      q' = kStraight κ (l • v) := by
  have hψe : ∀ z : Susp S, Susp.posChart φ z = Susp.mk (φ z.dir, z.r) := fun z =>
    Susp.map_eq_mk φ z
  have hz' : 0 < z'.r := NNReal.coe_pos.1 (hr ▸ mul_pos hl (NNReal.coe_pos.2 hz))
  have hyr : ∀ z : Susp S, (Susp.posChart φ z).r = z.r := fun z => by rw [hψe]; rfl
  have hyd : ∀ {z : Susp S}, 0 < z.r → (Susp.posChart φ z).dir = φ z.dir := fun {z} h => by
    rw [hψe]; exact Susp.dir_mk_of_pos h
  have hsing : ∀ {z : Susp S}, 0 < z.r → z.dir ∈ φ.source →
      (Susp.posChart φ z ∈ (Δ.liftedSusp.kSuspStructure κ).sing ↔ z.dir ∈ B.sing) := fun h1 h2 => by
    rw [mem_kSuspSing_iff_dir (by rw [hyr]; exact h1), hyd h1]; exact hφ.1 _ h2
  rcases hq' with ⟨hn, _, ⟨b, hb, rfl⟩, hsrc, rfl⟩ | ⟨hs, rfl⟩
  · have hzs : z.dir ∉ B.sing := fun h => hn ((hsing hz' (hd ▸ hzφ)).2 (hd ▸ h))
    have hub : φ z.dir ∈ b.chart.source := by
      have := (mem_kConeChart_source_iff.1 hsrc).2
      rwa [hyd hz', hd] at this
    obtain ⟨a, ha, hua⟩ := exists_atlas_of_notMem_sing hzs
    obtain ⟨g, hg⟩ := hφ.2 _ hzφ hzs a ha hua b hb hub
    have e : b.radial (Susp.posChart φ z) = (z.r : ℝ) • b.lift (φ z.dir) := by
      rw [radial_eq, hyr, hyd hz]
    refine ⟨b.radial (Susp.posChart φ z), ⟨hz, _, Or.inr ⟨a, ha, hua, rfl⟩, g, ?_⟩,
      Or.inl ⟨fun h => hzs ((hsing hz hzφ).1 h), _, ⟨b, hb, rfl⟩,
        mem_kConeChart_source_iff.2 ⟨by rw [hyr]; exact hz, by rw [hyd hz]; exact hub⟩, rfl⟩, ?_⟩
    · rw [e, hg.self_of_nhds, map_smul]
    · rw [LiftedChart.coe_kConeChart, e, radial_eq, hyr, hyd hz', hd, hr, smul_smul]
  · have hzs : z.dir ∈ B.sing := by rw [← hd]; exact (hsing hz' (hd ▸ hzφ)).1 hs
    refine ⟨(z.r : ℝ) • ω z.dir, ⟨hz, _, Or.inl ⟨hzs, rfl⟩, 1, rfl⟩,
      Or.inr ⟨(hsing hz hzφ).2 hzs, ?_⟩, ?_⟩
    · rw [hψe, C.lineVal_mk_pole, hω hzs]
    · rw [hψe, C.lineVal_mk_pole, hd, hω hzs, hr, smul_smul]

/-- Every point near a ray over `𝒮` has a developed value in the local model. -/
theorem exists_devVal {κ : ℝ} {φ : OpenPartialHomeomorph S (BiSusp L)}
    (hφ : B.IsLiftedIso Δ.liftedSusp φ) {z : Susp S} (hz : 0 < z.r) (hzφ : z.dir ∈ φ.source)
    (hω : z.dir ∈ B.sing → ω z.dir = C.poleDir (φ z.dir)) :
    ∃ v, B.IsRad ω z v ∧ Δ.IsDevVal κ (Susp.posChart φ z) (kStraight κ v) := by
  obtain ⟨q, hq⟩ : ∃ q, Δ.IsDevVal κ (Susp.posChart φ z) q := by
    by_cases h : Susp.posChart φ z ∈ (Δ.liftedSusp.kSuspStructure κ).sing
    · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
    · obtain ⟨e, he, hze⟩ := mem_support.1
        (show Susp.posChart φ z ∈ support (Δ.liftedSusp.kSuspStructure κ).atlas by
          rw [(Δ.liftedSusp.kSuspStructure κ).support_eq]; exact h)
      exact ⟨_, Or.inl ⟨h, e, he, hze, rfl⟩⟩
  obtain ⟨v, h1, h2, -⟩ := exists_devVal_of_scaled hφ hz hzφ hω one_pos rfl (one_mul _).symm hq
  exact ⟨v, h1, h2⟩

/-- **`Q` of the developed value is continuous off the vertex**, at the points of the rays over `𝒮` too. -/
theorem continuousAt_valQ (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω) {z : Susp S}
    (hz : 0 < z.r) : ContinuousAt (B.valQ ω) z := by
  haveI := hB.2.1
  have hdir := Susp.continuousAt_dir hz
  have hrpos : ∀ᶠ y in 𝓝 z, 0 < y.r :=
    Susp.continuous_r.continuousAt.eventually (lt_mem_nhds hz)
  by_cases hσ : z.dir ∈ B.sing
  · obtain ⟨L, _, C, Δ, φ, hσφ, hφ, hωσ⟩ := hω _ hσ
    obtain ⟨v₀, hv₀, hd₀⟩ := exists_devVal (κ := -1) hφ hz hσφ (fun _ => hωσ)
    intro W hW
    rw [valQ_eq hv₀] at hW
    have hzs : Susp.posChart φ z ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing :=
      ((hφ.kSusp_isIso (-1)).1 _ ⟨(z.dir, z.r), ⟨hσφ, hz⟩, Susp.mk_dir_r z⟩).2
        ((mem_kSuspSing_iff_dir hz).2 hσ)
    have hlv : C.lineVal (-1) (Susp.posChart φ z) = kStraight (-1) v₀ := by
      rcases hd₀ with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd hzs h
      · exact h.symm
    have hopen : IsOpen {q : KAmb 2 | -1 < q.1} := isOpen_lt continuous_const continuous_fst
    have hN : kStraightInv ⁻¹' (Causal.Flat.minkQ ⁻¹' W) ∈
        𝓝 (C.lineVal (-1) (Susp.posChart φ z)) := by
      rw [hlv]
      refine (continuousOn_kStraightInv.continuousAt
        (hopen.mem_nhds (kStraight_mem_kE (-1) v₀).2)).preimage_mem_nhds ?_
      rw [kStraightInv_kStraight]
      exact Causal.Flat.continuous_minkQ.continuousAt.preimage_mem_nhds hW
    have hψz : z ∈ (Susp.posChart φ).source := ⟨(z.dir, z.r), ⟨hσφ, hz⟩, Susp.mk_dir_r z⟩
    show ∀ᶠ y in 𝓝 z, B.valQ ω y ∈ W
    filter_upwards [((Susp.posChart φ).continuousAt hψz).eventually
      (CauchyPrinted.eventually_devVal_near_gammaP Δ hzs hN), hrpos,
      hdir.eventually (φ.open_source.mem_nhds hσφ), hdir.eventually (eventually_sing_eq hσ)]
      with y h1 h2 h3 h4
    obtain ⟨v, hv, hd⟩ := exists_devVal (κ := -1) hφ h2 h3 (fun h => by rw [h4 h]; exact hωσ)
    obtain ⟨A, hA⟩ := h1 _ hd
    rw [mem_preimage, ← kStraight_lorentz (-1) (A : Causal.Flat.lorentz 2).2,
      kStraightInv_kStraight, mem_preimage,
      Causal.Flat.lorentz.minkQ_apply (A : Causal.Flat.lorentz 2).2] at hA
    rw [valQ_eq hv]; exact hA
  · obtain ⟨a, ha, hsa⟩ := exists_atlas_of_notMem_sing hσ
    have hza : z ∈ (a.kConeChart (-1)).source := mem_kConeChart_source_iff.2 ⟨hz, hsa⟩
    have h1 : ContinuousAt (fun y => Causal.Flat.minkQ (a.radial y)) z :=
      Causal.Flat.continuous_minkQ.continuousAt.comp
        (a.radialChart.continuousAt (a.mem_radialChart_source hza))
    refine h1.congr ?_
    filter_upwards [hrpos, hdir.eventually (a.chart.open_source.mem_nhds hsa)] with y h2 h3
    exact (valQ_eq (isRad_radial ha h2 h3)).symm

/-- **The dilation is continuous on `e(Σ)`**, at the vertex and at the points of the rays over `𝒮` too. -/
theorem continuous_dil (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω) (hc : 0 < c)
    (hc1 : c ≤ 1) : Continuous (B.dil ω c) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ (Susp.O : Set (Susp S))
  · have h0 : z.r = 0 := hz
    have hz' : B.dil ω c z ∈ (Susp.O : Set (Susp S)) := by
      show Real.toNNReal _ = 0
      rw [h0]; simp
    refine (Susp.hasBasis_nhds_O hz').tendsto_right_iff.2 fun ε hε => ?_
    have hε2 : (0 : ℝ≥0) < ε / 2 := by positivity
    filter_upwards [Susp.continuous_r.continuousAt.eventually
      (gt_mem_nhds (show z.r < ε / 2 by rw [h0]; exact hε2))] with y hy
    show (B.dil ω c y).r < ε
    rw [← NNReal.coe_lt_coe, coe_dil_r hc hc1]
    have hN : 1 ≤ dilDen c (B.valQ ω y) := by
      have h := Real.sqrt_nonneg (1 + B.valQ ω y)
      have : c ^ 2 ≤ 1 := pow_le_one₀ hc.le hc1
      unfold dilDen; nlinarith [pow_pos hc 2]
    have hf : dilFactor c (B.valQ ω y) ≤ 2 := by
      rw [dilFactor, div_le_iff₀ (by linarith)]; linarith
    have hy' : (y.r : ℝ) < ε / 2 := by exact_mod_cast hy
    have := mul_le_mul_of_nonneg_right hf (NNReal.coe_nonneg y.r)
    linarith
  · have hr := Susp.notMem_O_iff.1 hz
    exact Susp.continuous_mk.continuousAt.comp ((Susp.continuousAt_dir hr).prodMk
      (continuous_real_toNNReal.continuousAt.comp
        (((continuous_dilFactor hc hc1).continuousAt.comp (continuousAt_valQ hB hω hr)).mul
          (NNReal.continuous_coe.comp Susp.continuous_r).continuousAt)))

/-- Over the de Sitter part the developed values are space-like. -/
theorem valQ_pos (hω : B.IsRayDir ω) {z : Susp S} (hz : z ∈ suspCone B.toSingular.dsPart) :
    0 < B.valQ ω z := by
  obtain ⟨h1, h2⟩ := mem_suspCone_iff.1 hz
  obtain ⟨v, hv⟩ := exists_isRad (B := B) (ω := ω) h1
  rw [valQ_eq hv]
  have key : ∀ b, ¬ CausCone b v := fun b h =>
    Set.disjoint_left.1 (B.disjoint_causPart_dsPart b) ((hv.causCone_iff hω b).1 h) h2
  rcases minkQ_pos_or_isFutureCausal_or_neg v with h | h | h
  · exact h
  · exact absurd h (key true)
  · exact absurd h (key false)

/-- **The dilation maps `e(dS²(Σ))` into itself.** -/
theorem dil_mem_suspCone (hc : 0 < c) (hc1 : c ≤ 1) {H : Set S} {z : Susp S}
    (hz : z ∈ suspCone H) : B.dil ω c z ∈ suspCone H := by
  obtain ⟨h1, h2⟩ := mem_suspCone_iff.1 hz
  exact mem_suspCone_iff.2 ⟨dil_r_pos hc hc1 h1, by rw [dil_dir hc hc1 h1]; exact h2⟩

/-- Over the de Sitter part the radius is multiplied by at most `c`. -/
theorem dil_r_le (hω : B.IsRayDir ω) (hc : 0 < c) (hc1 : c ≤ 1) {z : Susp S}
    (hz : z ∈ suspCone B.toSingular.dsPart) : ((B.dil ω c z).r : ℝ) ≤ c * z.r := by
  rw [coe_dil_r hc hc1]
  exact mul_le_mul_of_nonneg_right (dilFactor_le hc hc1 (valQ_pos hω hz).le) (NNReal.coe_nonneg _)

/-- **The dilation is injective on `e(dS²(Σ))`.** -/
theorem injOn_dil (hω : B.IsRayDir ω) (hc : 0 < c) (hc1 : c ≤ 1) :
    InjOn (B.dil ω c) (suspCone B.toSingular.dsPart) := by
  intro z hz z' hz' h
  have hr := (mem_suspCone_iff.1 hz).1
  have hr' := (mem_suspCone_iff.1 hz').1
  have hd : z.dir = z'.dir := by
    rw [← dil_dir (B := B) (ω := ω) hc hc1 hr, h, dil_dir hc hc1 hr']
  have hq := valQ_pos hω hz
  have hq' := valQ_pos hω hz'
  have hrr : dilFactor c (B.valQ ω z) * z.r = dilFactor c (B.valQ ω z') * z'.r := by
    rw [← coe_dil_r hc hc1, h, coe_dil_r hc hc1]
  obtain ⟨w, hw⟩ := exists_isDir (B := B) (ω := ω) z.dir
  have e : B.valQ ω z = (z.r : ℝ) ^ 2 * Causal.Flat.minkQ w := by
    rw [valQ_eq (v := (z.r : ℝ) • w) ⟨hr, w, hw, 1, rfl⟩, Causal.Flat.minkQ_smul]
  have e' : B.valQ ω z' = (z'.r : ℝ) ^ 2 * Causal.Flat.minkQ w := by
    rw [valQ_eq (v := (z'.r : ℝ) • w) ⟨hr', w, hd ▸ hw, 1, rfl⟩, Causal.Flat.minkQ_smul]
  have hR : (0 : ℝ) < z.r := NNReal.coe_pos.2 hr
  have hR' : (0 : ℝ) < z'.r := NNReal.coe_pos.2 hr'
  -- the values `cosh ρ′` agree, so the values `cosh ρ` do
  have hX := sqrt_one_add_dil hc hc1 hq.le
  have hX' := sqrt_one_add_dil hc hc1 hq'.le
  have hE : dilFactor c (B.valQ ω z) ^ 2 * B.valQ ω z =
      dilFactor c (B.valQ ω z') ^ 2 * B.valQ ω z' := by
    calc _ = (dilFactor c (B.valQ ω z) * z.r) ^ 2 * Causal.Flat.minkQ w := by rw [e]; ring
      _ = (dilFactor c (B.valQ ω z') * z'.r) ^ 2 * Causal.Flat.minkQ w := by rw [hrr]
      _ = _ := by rw [e']; ring
  rw [hE, hX'] at hX
  have hN := (dilDen_pos hc hc1 (B.valQ ω z)).ne'
  have hN' := (dilDen_pos hc hc1 (B.valQ ω z')).ne'
  rw [div_eq_div_iff hN' hN] at hX
  have hs : √(1 + B.valQ ω z) = √(1 + B.valQ ω z') := by
    unfold dilDen at hX
    have : 4 * c ^ 2 * (√(1 + B.valQ ω z') - √(1 + B.valQ ω z)) = 0 := by linear_combination hX
    have hc2 : 4 * c ^ 2 ≠ 0 := by positivity
    linarith [(mul_eq_zero.1 this).resolve_left hc2]
  have hQ : B.valQ ω z = B.valQ ω z' := by
    have h1 := Real.sq_sqrt (show 0 ≤ 1 + B.valQ ω z by linarith)
    have h2 := Real.sq_sqrt (show 0 ≤ 1 + B.valQ ω z' by linarith)
    rw [hs, h2] at h1; linarith
  rw [hQ] at hrr
  exact Susp.eq_of_dir_eq_of_r_eq hd
    (NNReal.coe_injective (mul_left_cancel₀ (dilFactor_pos hc hc1 _).ne' hrr))

end Dil

/-! ## 3. The Lorentzian length of a curve of `e(Σ)` off the vertex, `κ = −1` -/

section Length

variable {S : Type*} [TopologicalSpace S]

/-- **A chord of `Γ` on `[s, t]`, of length `ℓ`** (`κ = −1`): the ends of `Γ|[s, t]` have developed values
`q s`, `q t` in `AdS₃`, read together in one reading of the whole arc, and `ℓ = arccos ⟨q s, q t⟩` is the
length of the causal geodesic from `q s` to `q t` (`⟨·, ·⟩ = kPolar (−1)`). The reading is one cone chart, in
which any two points of the arc are `KLe`-related in the order of the parameters; or one local model
`e(𝔢(L))`, one end of the arc being on the singular line and `KLe`-related to every other point of it. -/
def IsChord (B : LiftedSingularHSStructure S) (Γ : ℝ → Susp S) (s t ℓ : ℝ) : Prop :=
  ∃ q : ℝ → KAmb 2, ℓ = Real.arccos (kPolar (-1) (q s) (q t)) ∧
    ((∃ a ∈ B.atlas, ∀ u ∈ Icc s t, Γ u ∈ (a.kConeChart (-1)).source ∧
        q u = (a.kConeChart (-1) (Γ u) : KAmb 2) ∧ ∀ v ∈ Icc s t, u < v → KLe (-1) (q u) (q v)) ∨
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
        (φ : OpenPartialHomeomorph (Susp S) (Susp (BiSusp L))),
        (B.kSuspStructure (-1)).IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ ∧
        (∀ u ∈ Icc s t, Γ u ∈ φ.source ∧ Δ.IsDevVal (-1) (φ (Γ u)) (q u)) ∧
        ((Γ s ∈ (B.kSuspStructure (-1)).sing ∧ ∀ u ∈ Ioc s t, KLe (-1) (q s) (q u)) ∨
          Γ t ∈ (B.kSuspStructure (-1)).sing ∧ ∀ u ∈ Ico s t, KLe (-1) (q u) (q t)))

/-- **A polygon inscribed in `Γ|[s, t]`, of length `ℓ`**: finitely many chords, end to end. -/
inductive IsPolygon (B : LiftedSingularHSStructure S) (Γ : ℝ → Susp S) (s : ℝ) : ℝ → ℝ → Prop
  | nil : IsPolygon B Γ s s 0
  | snoc {t u ℓ ℓ' : ℝ} : IsPolygon B Γ s t ℓ → t < u → B.IsChord Γ t u ℓ' →
      IsPolygon B Γ s u (ℓ + ℓ')

/-- **The Lorentzian length of `Γ` on `[0, 1]`** (`κ = −1`): the infimum of the lengths of the inscribed
polygons. It is meant for a causal curve which has an inscribed polygon; without one the value is `0` by
convention. -/
def ownLength (B : LiftedSingularHSStructure S) (Γ : ℝ → Susp S) : ℝ :=
  sInf {ℓ | B.IsPolygon Γ 0 1 ℓ}

variable {B : LiftedSingularHSStructure S} {Γ : ℝ → Susp S}

theorem IsPolygon.nonneg {s t ℓ : ℝ} (h : B.IsPolygon Γ s t ℓ) : 0 ≤ ℓ := by
  induction h with
  | nil => exact le_rfl
  | snoc _ _ hc ih =>
    obtain ⟨q, rfl, -⟩ := hc
    exact add_nonneg ih (Real.arccos_nonneg _)

theorem IsPolygon.ownLength_le {ℓ : ℝ} (h : B.IsPolygon Γ 0 1 ℓ) : B.ownLength Γ ≤ ℓ :=
  csInf_le ⟨0, fun _ h => h.nonneg⟩ h

theorem ownLength_nonneg (B : LiftedSingularHSStructure S) (Γ : ℝ → Susp S) : 0 ≤ B.ownLength Γ :=
  Real.sInf_nonneg fun _ h => h.nonneg

end Length

/-! ## 4. The dilation along a causal curve of `e(dS²(Σ))` -/

section Curves

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄}
variable {Γ : ℝ → Susp S}

/-- The dilated curve near a regular parameter: one chart, one window for every ratio `c`. -/
theorem exists_window_reg (hω : B.IsRayDir ω) (hds : ∀ s ∈ Icc (0 : ℝ) 1,
      Γ s ∈ suspCone B.toSingular.dsPart) {s : ℝ}
    (h : (B.kSuspStructure (-1)).RegClause (KLe (-1)) Γ s) :
    ∃ δ > 0, ∀ c : ℝ, 0 < c → c ≤ 1 →
      (B.kSuspStructure (-1)).RegClause (KLe (-1)) (fun u => B.dil ω c (Γ u)) s ∧
      ∀ t ∈ parWin s δ, ∀ u ∈ parWin s δ, t < u →
        ∃ ℓ ≤ Real.arccos (1 - 2 * c ^ 2), B.IsChord (fun u => B.dil ω c (Γ u)) t u ℓ := by
  obtain ⟨_, ⟨a, ha, rfl⟩, δ, hδ, hw⟩ := h
  refine ⟨δ, hδ, fun c hc hc1 => ?_⟩
  have hr : ∀ u ∈ parWin s δ, 0 < (Γ u).r := fun u hu => (mem_suspCone_iff.1 (hds u hu.2)).1
  have hQ : ∀ u ∈ parWin s δ, B.valQ ω (Γ u) = Causal.Flat.minkQ (a.radial (Γ u)) := fun u hu =>
    valQ_eq (isRad_radial ha (hr u hu) (mem_kConeChart_source_iff.1 (hw u hu).1).2)
  have hQ0 : ∀ u ∈ parWin s δ, 0 ≤ Causal.Flat.minkQ (a.radial (Γ u)) := fun u hu =>
    hQ u hu ▸ (valQ_pos hω (hds u hu.2)).le
  have hval : ∀ u ∈ parWin s δ, (a.kConeChart (-1) (B.dil ω c (Γ u)) : KAmb 2) = kStraight (-1)
      (dilFactor c (Causal.Flat.minkQ (a.radial (Γ u))) • a.radial (Γ u)) := fun u hu => by
    rw [LiftedChart.coe_kConeChart, radial_dil hc hc1 (hr u hu), hQ u hu]
  have hsrc : ∀ u ∈ parWin s δ, B.dil ω c (Γ u) ∈ (a.kConeChart (-1)).source := fun u hu =>
    mem_kConeChart_source_iff.2 ⟨dil_r_pos hc hc1 (hr u hu), by
      rw [dil_dir hc hc1 (hr u hu)]; exact (mem_kConeChart_source_iff.1 (hw u hu).1).2⟩
  have hrel : ∀ u ∈ parWin s δ, ∀ v ∈ parWin s δ, u < v →
      KLe (-1) (a.kConeChart (-1) (B.dil ω c (Γ u)) : KAmb 2)
        (a.kConeChart (-1) (B.dil ω c (Γ v)) : KAmb 2) := fun u hu v hv huv => by
    rw [hval u hu, hval v hv]
    exact kle_dil hc hc1 (hQ0 u hu) (hQ0 v hv) ((hw u hu).2 v hv huv)
  refine ⟨⟨_, ⟨a, ha, rfl⟩, δ, hδ, fun u hu => ⟨hsrc u hu, fun v hv => hrel u hu v hv⟩⟩,
    fun t ht u hu htu => ?_⟩
  have hsub : ∀ v ∈ Icc t u, v ∈ parWin s δ := fun v hv =>
    ⟨⟨ht.1.1.trans_le hv.1, hv.2.trans_lt hu.1.2⟩, ht.2.1.trans hv.1, hv.2.trans hu.2.2⟩
  refine ⟨_, ?_, fun v => (a.kConeChart (-1) (B.dil ω c (Γ v)) : KAmb 2), rfl, Or.inl ⟨a, ha,
    fun v hv => ⟨hsrc v (hsub v hv), rfl, fun v' hv' => hrel v (hsub v hv) v' (hsub v' hv')⟩⟩⟩
  refine Real.arccos_le_arccos ?_
  beta_reduce
  rw [hval t ht, hval u hu]
  exact one_sub_le_kPolar_dil hc hc1 (hQ0 t ht) (hQ0 u hu) ((hw t ht).2 u hu htu)

/-- The dilated curve near a parameter on a ray over `𝒮`: one local model, one window for every
ratio `c`. -/
theorem exists_window_ray [DiscreteTopology B.sing] (hω : B.IsRayDir ω)
    (hc : ContinuousOn Γ (Icc 0 1)) (hds : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ suspCone B.toSingular.dsPart)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hσ : (Γ s).dir ∈ B.sing)
    (h : (B.kSuspStructure (-1)).LineClauseS (KLe (-1)) Γ s) :
    ∃ δ > 0, ∀ c : ℝ, 0 < c → c ≤ 1 →
      (B.kSuspStructure (-1)).LineClauseS (KLe (-1)) (fun u => B.dil ω c (Γ u)) s ∧
      ∀ t ∈ parWin s δ, ∀ u ∈ parWin s δ, t < u → t = s ∨ u = s →
        ∃ ℓ ≤ Real.arccos (1 - 2 * c ^ 2), B.IsChord (fun u => B.dil ω c (Γ u)) t u ℓ := by
  obtain ⟨L, _, C, Δ, φ, hσφ, hφ, hωσ⟩ := hω _ hσ
  have hr : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (Γ u).r := fun u hu => (mem_suspCone_iff.1 (hds u hu)).1
  have hψ := hφ.kSusp_isIso (-1)
  have hψsrc : ∀ {z : Susp S}, 0 < z.r → z.dir ∈ φ.source → z ∈ (Susp.posChart φ).source :=
    fun {z} h1 h2 => ⟨(z.dir, z.r), ⟨h2, h1⟩, Susp.mk_dir_r z⟩
  obtain ⟨ε, hε, hcl⟩ := CauchyPrinted.lineClause_in_model hψ (isKInvariant_kle (-1)) hs (hc s hs)
    ((mem_kSuspSing_iff_dir (hr s hs)).2 hσ) (hψsrc (hr s hs) hσφ) h
  have hdir := Susp.continuousAt_dir (hr s hs)
  obtain ⟨δ₁, hδ₁, hw⟩ := exists_parWin_of_eventually hc hs
    ((hdir.eventually (φ.open_source.mem_nhds hσφ)).and (hdir.eventually (eventually_sing_eq hσ)))
  refine ⟨min ε δ₁, lt_min hε hδ₁, fun c hc0 hc1 => ?_⟩
  have hWε : ∀ u ∈ parWin s (min ε δ₁), u ∈ parWin s ε := fun u => fun h =>
    parWin_mono (min_le_left _ _) h
  have hWφ : ∀ u ∈ parWin s (min ε δ₁), (Γ u).dir ∈ φ.source := fun u hu =>
    (hw u (parWin_mono (min_le_right _ _) hu)).1
  have hWω : ∀ u ∈ parWin s (min ε δ₁), (Γ u).dir ∈ B.sing →
      ω (Γ u).dir = C.poleDir (φ (Γ u).dir) := fun u hu h => by
    rw [(hw u (parWin_mono (min_le_right _ _) hu)).2 h]; exact hωσ
  have hsing : ∀ u ∈ Icc (0 : ℝ) 1, (B.dil ω c (Γ u) ∈ (B.kSuspStructure (-1)).sing ↔
      Γ u ∈ (B.kSuspStructure (-1)).sing) := fun u hu => by
    rw [mem_kSuspSing_iff_dir (dil_r_pos hc0 hc1 (hr u hu)), dil_dir hc0 hc1 (hr u hu),
      mem_kSuspSing_iff_dir (hr u hu)]
  have hsrc : ∀ u ∈ parWin s (min ε δ₁), B.dil ω c (Γ u) ∈ (Susp.posChart φ).source := fun u hu =>
    hψsrc (dil_r_pos hc0 hc1 (hr u hu.2)) (by rw [dil_dir hc0 hc1 (hr u hu.2)]; exact hWφ u hu)
  -- the relation for the dilated pairs, and the bound of the polar
  have hrel : ∀ t ∈ parWin s (min ε δ₁), ∀ u ∈ parWin s (min ε δ₁), t < u →
      (B.dil ω c (Γ t) ∈ (B.kSuspStructure (-1)).sing ∨
        B.dil ω c (Γ u) ∈ (B.kSuspStructure (-1)).sing) → ∀ q₁ q₂,
      Δ.IsDevVal (-1) (Susp.posChart φ (B.dil ω c (Γ t))) q₁ →
      Δ.IsDevVal (-1) (Susp.posChart φ (B.dil ω c (Γ u))) q₂ →
        KLe (-1) q₁ q₂ ∧ 1 - 2 * c ^ 2 ≤ kPolar (-1) q₁ q₂ := by
    intro t ht u hu htu hor q₁ q₂ hq₁ hq₂
    rw [hsing t ht.2, hsing u hu.2] at hor
    obtain ⟨v₁, hv₁, hd₁, rfl⟩ := exists_devVal_of_scaled hφ (hr t ht.2) (hWφ t ht) (hWω t ht)
      (dilFactor_pos hc0 hc1 _) (dil_dir hc0 hc1 (hr t ht.2)) (coe_dil_r hc0 hc1 _) hq₁
    obtain ⟨v₂, hv₂, hd₂, rfl⟩ := exists_devVal_of_scaled hφ (hr u hu.2) (hWφ u hu) (hWω u hu)
      (dilFactor_pos hc0 hc1 _) (dil_dir hc0 hc1 (hr u hu.2)) (coe_dil_r hc0 hc1 _) hq₂
    have hk := hcl t (hWε t ht) u (hWε u hu) htu hor _ _ hd₁ hd₂
    have h1 := (valQ_pos hω (hds t ht.2)).le
    have h2 := (valQ_pos hω (hds u hu.2)).le
    rw [valQ_eq hv₁] at h1 ⊢
    rw [valQ_eq hv₂] at h2 ⊢
    exact ⟨kle_dil hc0 hc1 h1 h2 hk, one_sub_le_kPolar_dil hc0 hc1 h1 h2 hk⟩
  refine ⟨⟨L, inferInstance, C, Δ, Susp.posChart φ, hψ, _, lt_min hε hδ₁, hsrc,
    fun t ht u hu htu hor q₁ q₂ h₁ h₂ => (hrel t ht u hu htu hor q₁ q₂ h₁ h₂).1⟩,
    fun t ht u hu htu hor => ?_⟩
  have hss : B.dil ω c (Γ s) ∈ (B.kSuspStructure (-1)).sing :=
    (hsing s hs).2 ((mem_kSuspSing_iff_dir (hr s hs)).2 hσ)
  have hsub : ∀ v ∈ Icc t u, v ∈ parWin s (min ε δ₁) := fun v hv =>
    ⟨⟨ht.1.1.trans_le hv.1, hv.2.trans_lt hu.1.2⟩, ht.2.1.trans hv.1, hv.2.trans hu.2.2⟩
  have hex : ∀ v, ∃ q, v ∈ Icc t u → Δ.IsDevVal (-1) (Susp.posChart φ (B.dil ω c (Γ v))) q := by
    intro v
    by_cases hv : v ∈ Icc t u
    · have hv' := hsub v hv
      have hrv := hr v hv'.2
      obtain ⟨w, -, hw⟩ := exists_devVal (ω := ω) (κ := -1) hφ
        (dil_r_pos (B := B) (ω := ω) hc0 hc1 hrv)
        (by rw [dil_dir hc0 hc1 hrv]; exact hWφ v hv')
        (by rw [dil_dir hc0 hc1 hrv]; exact hWω v hv')
      exact ⟨_, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose q hq using hex
  have ht' : t ∈ Icc t u := ⟨le_rfl, htu.le⟩
  have hu' : u ∈ Icc t u := ⟨htu.le, le_rfl⟩
  have hor' : B.dil ω c (Γ t) ∈ (B.kSuspStructure (-1)).sing ∨
      B.dil ω c (Γ u) ∈ (B.kSuspStructure (-1)).sing := by
    rcases hor with rfl | rfl
    · exact Or.inl hss
    · exact Or.inr hss
  refine ⟨_, Real.arccos_le_arccos (hrel t ht u hu htu hor' _ _ (hq t ht') (hq u hu')).2, q, rfl,
    Or.inr ⟨L, inferInstance, C, Δ, Susp.posChart φ, hψ,
      fun v hv => ⟨hsrc v (hsub v hv), hq v hv⟩, ?_⟩⟩
  rcases hor' with h | h
  · exact Or.inl ⟨h, fun v hv => (hrel t ht v (hsub v ⟨hv.1.le, hv.2⟩) hv.1 (Or.inl h) _ _
      (hq t ht') (hq v ⟨hv.1.le, hv.2⟩)).1⟩
  · exact Or.inr ⟨h, fun v hv => (hrel v (hsub v ⟨hv.1, hv.2.le⟩) u hu hv.2 (Or.inr h) _ _
      (hq v ⟨hv.1, hv.2.le⟩) (hq u hu')).1⟩

/-- Near every parameter of an own causal curve of `e(dS²(Σ))`: the clause of the dilated curves, and
their short chords, in a window which does not depend on the ratio. -/
theorem IsOwnCurve.exists_window (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω)
    (hΓ : B.IsOwnCurve (-1) (KLe (-1)) Γ)
    (hds : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ suspCone B.toSingular.dsPart) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ∃ δ > 0, ∀ c : ℝ, 0 < c → c ≤ 1 →
      ((Γ s).dir ∉ B.sing →
        (B.kSuspStructure (-1)).RegClause (KLe (-1)) (fun u => B.dil ω c (Γ u)) s) ∧
      ((Γ s).dir ∈ B.sing →
        (B.kSuspStructure (-1)).LineClauseS (KLe (-1)) (fun u => B.dil ω c (Γ u)) s) ∧
      ∀ t ∈ parWin s δ, ∀ u ∈ parWin s δ, t < u → t = s ∨ u = s →
        ∃ ℓ ≤ Real.arccos (1 - 2 * c ^ 2), B.IsChord (fun u => B.dil ω c (Γ u)) t u ℓ := by
  haveI := hB.2.1
  have hr := (mem_suspCone_iff.1 (hds s hs)).1
  by_cases hσ : (Γ s).dir ∈ B.sing
  · have hsA := (mem_kSuspSing_iff_dir (κ := -1) hr).2 hσ
    have hO := Susp.notMem_O_iff.2 hr
    obtain ⟨-, -, -, -, -, L, tL, C, Δ, -, -, -, hv⟩ := B.isSingLinePoint_of_notMem_O (-1) hB hsA hO
    obtain ⟨δ, hδ, h⟩ := exists_window_ray hω hΓ.1 hds hs hσ
      ((hΓ.2 s hs).2.1 hO ⟨hsA, L, tL, C, Δ, hv⟩)
    exact ⟨δ, hδ, fun c hc hc1 => ⟨fun h => absurd hσ h, fun _ => (h c hc hc1).1, (h c hc hc1).2⟩⟩
  · obtain ⟨δ, hδ, h⟩ := exists_window_reg hω hds
      ((hΓ.2 s hs).1 fun h => hσ ((mem_kSuspSing_iff_dir hr).1 h))
    exact ⟨δ, hδ, fun c hc hc1 => ⟨fun _ => (h c hc hc1).1, fun h => absurd h hσ,
      fun t ht u hu htu _ => (h c hc hc1).2 t ht u hu htu⟩⟩

/-- **The dilation sends the own causal curves of `e(dS²(Σ))` to own causal curves**, the parameters on
the rays over `𝒮` included (`κ = −1`, `0 < c ≤ 1`). -/
theorem IsOwnCurve.dil (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω)
    (hΓ : B.IsOwnCurve (-1) (KLe (-1)) Γ)
    (hds : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ suspCone B.toSingular.dsPart) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) : B.IsOwnCurve (-1) (KLe (-1)) fun s => B.dil ω c (Γ s) := by
  refine ⟨(continuous_dil hB hω hc hc1).comp_continuousOn hΓ.1, fun s hs => ?_⟩
  obtain ⟨δ, -, h⟩ := hΓ.exists_window hB hω hds hs
  obtain ⟨h1, h2, -⟩ := h c hc hc1
  have hr := (mem_suspCone_iff.1 (hds s hs)).1
  have hr' := dil_r_pos (B := B) (ω := ω) hc hc1 hr
  refine ⟨fun hn => h1 fun hσ => hn ?_, fun _ hl => h2 ?_, fun hO => absurd hO
    (Susp.notMem_O_iff.2 hr')⟩
  · exact (mem_kSuspSing_iff_dir hr').2 (by rw [dil_dir hc hc1 hr]; exact hσ)
  · have := (mem_kSuspSing_iff_dir hr').1 hl.1
    rwa [dil_dir hc hc1 hr] at this

/-- **The dilation of a closed own causal curve is one**, with the same directions. -/
theorem IsClosedOwnCurve.dil (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω)
    (hΓ : B.IsClosedOwnCurve (-1) (KLe (-1)) Γ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    B.IsClosedOwnCurve (-1) (KLe (-1)) (fun s => B.dil ω c (Γ s)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (B.dil ω c (Γ s)).dir = (Γ s).dir := by
  have hds := hΓ.mem_suspCone_dsPart hB
  obtain ⟨h, h01, s₁, hs₁, s₂, hs₂, hne⟩ := hΓ
  exact ⟨⟨h.dil hB hω hds hc hc1, by simp only [h01], s₁, hs₁, s₂, hs₂, fun e =>
    hne (injOn_dil hω hc hc1 (hds s₁ hs₁) (hds s₂ hs₂) e)⟩,
    fun s hs => dil_dir hc hc1 (mem_suspCone_iff.1 (hds s hs)).1⟩

/-- **Close to the vertex**: for `c` small the dilated curve is in the ball `{r < δ}`. -/
theorem exists_dil_mem_ball (hω : B.IsRayDir ω) (hc : ContinuousOn Γ (Icc 0 1))
    (hds : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ suspCone B.toSingular.dsPart) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ c₀ > 0, ∀ c : ℝ, 0 < c → c ≤ 1 → c < c₀ → ∀ s ∈ Icc (0 : ℝ) 1,
      B.dil ω c (Γ s) ∈ (Susp.ball δ : Set (Susp S)) := by
  obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) ((NNReal.continuous_coe.comp Susp.continuous_r).comp_continuousOn hc)
  have hR : (0 : ℝ) < (Γ s₀).r := NNReal.coe_pos.2 (mem_suspCone_iff.1 (hds s₀ hs₀)).1
  refine ⟨δ / (Γ s₀).r, div_pos (NNReal.coe_pos.2 hδ) hR, fun c h0 h1 hlt s hs => ?_⟩
  show (B.dil ω c (Γ s)).r < δ
  rw [← NNReal.coe_lt_coe]
  have hle : ((Γ s).r : ℝ) ≤ (Γ s₀).r := hmax hs
  calc ((B.dil ω c (Γ s)).r : ℝ) ≤ c * (Γ s).r := dil_r_le hω h0 h1 (hds s hs)
    _ ≤ c * (Γ s₀).r := mul_le_mul_of_nonneg_left hle h0.le
    _ < δ := (lt_div_iff₀ hR).1 hlt

/-- **Of arbitrarily small length**: for `c` small the dilated curve has an inscribed polygon of length
less than `ε`. -/
theorem exists_dil_polygon (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω)
    (hΓ : B.IsOwnCurve (-1) (KLe (-1)) Γ)
    (hds : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ suspCone B.toSingular.dsPart) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ > 0, ∀ c : ℝ, 0 < c → c ≤ 1 → c < c₀ → ∃ ℓ < ε,
      B.IsPolygon (fun s => B.dil ω c (Γ s)) 0 1 ℓ := by
  -- the chords are short for `c` small
  have harc : ∀ η > 0, ∃ c₀ > 0, ∀ c : ℝ, 0 < c → c < c₀ → Real.arccos (1 - 2 * c ^ 2) < η := by
    intro η hη
    have h : ContinuousAt (fun c : ℝ => Real.arccos (1 - 2 * c ^ 2)) 0 :=
      (Real.continuous_arccos.comp (by fun_prop)).continuousAt
    obtain ⟨c₀, hc₀, hb⟩ := Metric.eventually_nhds_iff.1 (h.eventually (gt_mem_nhds
      (show Real.arccos (1 - 2 * (0 : ℝ) ^ 2) < η by simpa using hη)))
    exact ⟨c₀, hc₀, fun c h1 h2 => hb (by rw [Real.dist_eq, sub_zero, abs_of_pos h1]; exact h2)⟩
  have key := Icc_subset_of_step {t | ∀ ε > 0, ∃ c₀ > 0, ∀ c : ℝ, 0 < c → c ≤ 1 → c < c₀ → ∃ ℓ < ε,
      B.IsPolygon (fun s => B.dil ω c (Γ s)) 0 t ℓ} ?_ ?_ ?_
  · exact key ⟨zero_le_one, le_rfl⟩ ε hε
  · exact fun ε hε => ⟨1, one_pos, fun c _ _ _ => ⟨0, hε, .nil⟩⟩
  · intro s hs hT
    obtain ⟨δ, hδ, hw⟩ := hΓ.exists_window hB hω hds hs
    refine ⟨δ, hδ, fun u hu hsu huδ => ?_⟩
    rcases hsu.eq_or_lt with rfl | hsu
    · exact hT
    intro ε hε
    obtain ⟨c₁, hc₁, h1⟩ := hT (ε / 2) (by linarith)
    obtain ⟨c₂, hc₂, h2⟩ := harc (ε / 2) (by linarith)
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun c h0 hc1 hlt => ?_⟩
    obtain ⟨ℓ, hℓ, hp⟩ := h1 c h0 hc1 (hlt.trans_le (min_le_left _ _))
    obtain ⟨ℓ', hℓ', hch⟩ := (hw c h0 hc1).2.2 s (mem_parWin_self hs hδ) u
      ⟨⟨by linarith, huδ⟩, hu⟩ hsu (Or.inl rfl)
    have := h2 c h0 (hlt.trans_le (min_le_right _ _))
    exact ⟨ℓ + ℓ', by linarith, .snoc hp hsu hch⟩
  · intro s hs hT
    obtain ⟨δ, hδ, hw⟩ := hΓ.exists_window hB hω hds ⟨hs.1.le, hs.2⟩
    obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hs.1 (show s - δ < s by linarith))
    have hu0 := (le_max_left _ _).trans_lt hu1
    have huδ := (le_max_right _ _).trans_lt hu1
    intro ε hε
    obtain ⟨c₁, hc₁, h1⟩ := hT u ⟨hu0.le, hu2⟩ (ε / 2) (by linarith)
    obtain ⟨c₂, hc₂, h2⟩ := harc (ε / 2) (by linarith)
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun c h0 hc1 hlt => ?_⟩
    obtain ⟨ℓ, hℓ, hp⟩ := h1 c h0 hc1 (hlt.trans_le (min_le_left _ _))
    obtain ⟨ℓ', hℓ', hch⟩ := (hw c h0 hc1).2.2 u ⟨⟨huδ, by linarith⟩, hu0.le, by linarith [hs.2]⟩ s
      (mem_parWin_self ⟨hs.1.le, hs.2⟩ hδ) hu2 (Or.inr rfl)
    have := h2 c h0 (hlt.trans_le (min_le_right _ _))
    exact ⟨ℓ + ℓ', by linarith, .snoc hp hu2 hch⟩

/-- **The « Moreover »** (l.1069–1070), for a given closed own causal curve `Γ`, the rays over `𝒮`
allowed: in every neighbourhood of the vertex, and with length less than any `ε > 0`, there is a closed own
causal curve with the directions of `Γ`. -/
theorem IsClosedOwnCurve.exists_near_vertex (hB : IsLiftedSingularHSSurface S B)
    (hΓ : B.IsClosedOwnCurve (-1) (KLe (-1)) Γ) {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S)))
    {U : Set (Susp S)} (hU : U ∈ 𝓝 x) {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ' : ℝ → Susp S, B.IsClosedOwnCurve (-1) (KLe (-1)) Γ' ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Γ' s ∈ U ∧ (Γ' s).dir = (Γ s).dir) ∧
      (∃ ℓ < ε, B.IsPolygon Γ' 0 1 ℓ) ∧ B.ownLength Γ' < ε := by
  obtain ⟨ω, hω⟩ := exists_isRayDir hB
  have hds := hΓ.mem_suspCone_dsPart hB
  obtain ⟨δ, hδ, hU'⟩ := (Susp.hasBasis_nhds_O hx).mem_iff.1 hU
  obtain ⟨c₁, hc₁, h1⟩ := exists_dil_mem_ball hω hΓ.1.1 hds hδ
  obtain ⟨c₂, hc₂, h2⟩ := exists_dil_polygon hB hω hΓ.1 hds hε
  obtain ⟨c, hc, hlt⟩ := exists_between (lt_min one_pos (lt_min hc₁ hc₂))
  have k1 : c ≤ 1 := hlt.le.trans (min_le_left _ _)
  have k2 := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have k3 := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨h3, h4⟩ := hΓ.dil hB hω hc k1
  obtain ⟨ℓ, hℓ, hp⟩ := h2 c hc k1 k3
  exact ⟨_, h3, fun s hs => ⟨hU' (h1 c hc k1 k2 s hs), h4 s hs⟩, ⟨ℓ, hℓ, hp⟩,
    hp.ownLength_le.trans_lt hℓ⟩

end Curves

/-! ## 5. The lemma -/

section Main

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S}

/-- **The lemma for a lifted singular HS-surface** (`κ = −1`): `e(Σ)` has a closed own causal curve iff
`Σ` has an extended closed causal curve with values in `dS²(Σ)`; and then in every neighbourhood of the
vertex there is, for every `ε > 0`, a closed own causal curve of `e(Σ)` of Lorentzian length less than `ε`. -/
theorem bbslem_CTC (hB : IsLiftedSingularHSSurface S B) :
    ((∃ Γ, B.IsClosedOwnCurve (-1) (KLe (-1)) Γ) ↔ ∃ σ, B.IsExtClosedCausalCurve (-1) σ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ B.toSingular.dsPart) ∧
    ((∃ Γ, B.IsClosedOwnCurve (-1) (KLe (-1)) Γ) → ∀ x ∈ (Susp.O : Set (Susp S)), ∀ U ∈ 𝓝 x,
      ∀ ε > 0, ∃ Γ, B.IsClosedOwnCurve (-1) (KLe (-1)) Γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ U) ∧
        (∃ ℓ < ε, B.IsPolygon Γ 0 1 ℓ) ∧ B.ownLength Γ < ε) := by
  refine ⟨exists_isClosedOwnCurve_iff hB (-1), ?_⟩
  rintro ⟨Γ, hΓ⟩ x hx U hU ε hε
  obtain ⟨Γ', h1, h2, h3⟩ := hΓ.exists_near_vertex hB hx hU hε
  exact ⟨Γ', h1, fun s hs => (h2 s hs).1, h3⟩

/-- **The extended closed causal curves of `dS²(Σ) ∖ 𝒮`** are, for existence, the closed causal curves
of `Σ` in the sense of `HasCCC`, every `κ`. -/
theorem exists_isExtClosedCausalCurve_reg_iff (hB : IsLiftedSingularHSSurface S B) (κ : ℝ) :
    (∃ σ, B.IsExtClosedCausalCurve κ σ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ B.toSingular.dsPart \ B.toSingular.sing) ↔ B.toSingular.HasCCC := by
  rw [← B.hasExtRegCCC_iff_hasCCC κ]
  exact ⟨fun ⟨σ, h, k⟩ => ⟨σ, h, fun s hs => (k s hs).2⟩,
    fun ⟨σ, h, k⟩ => ⟨σ, h, fun s hs => ⟨h.mem_dsPart hB s hs, k s hs⟩⟩⟩

end Main

end LiftedSingularHSStructure

/-- **The lemma `bbslem:CTC` of l.1068–1070, for the causal curves of `e(Σ)` itself.** `A` is a singular HS-surface on a
paracompact space `S`. It has a lifted structure `B`, and for every such `B` which is a lifted singular
HS-surface: `e(Σ)` has a closed own causal curve (not constant, the vertex and the rays over `𝒮` allowed) iff
`Σ` has an extended closed causal curve with values in the de Sitter region `dS²(Σ)`; if so, every
neighbourhood of the vertex contains such closed curves of `e(Σ)`, of Lorentzian length as small as one likes;
and `Σ` has an extended closed causal curve in `dS²(Σ) ∖ 𝒮` iff it has a closed causal curve in the sense
of `HasCCC`. -/
theorem IsSingularHSSurface.bbslem_CTC {S : Type*} [TopologicalSpace S] [ParacompactSpace S]
    {A : SingularHSStructure S} (hA : IsSingularHSSurface S A) :
    (∃ B : LiftedSingularHSStructure S, B.toSingular = A ∧ IsLiftedSingularHSSurface S B) ∧
    ∀ B : LiftedSingularHSStructure S, B.toSingular = A → IsLiftedSingularHSSurface S B →
      ((∃ Γ, B.IsClosedOwnCurve (-1) (KLe (-1)) Γ) ↔ ∃ σ, B.IsExtClosedCausalCurve (-1) σ ∧
        ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ A.dsPart) ∧
      ((∃ Γ, B.IsClosedOwnCurve (-1) (KLe (-1)) Γ) → ∀ x ∈ (Susp.O : Set (Susp S)), ∀ U ∈ 𝓝 x,
        ∀ ε > 0, ∃ Γ, B.IsClosedOwnCurve (-1) (KLe (-1)) Γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ U) ∧
          (∃ ℓ < ε, B.IsPolygon Γ 0 1 ℓ) ∧ B.ownLength Γ < ε) ∧
      ((∃ σ, B.IsExtClosedCausalCurve (-1) σ ∧ ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ A.dsPart \ A.sing) ↔
        A.HasCCC) := by
  refine ⟨hA.exists_lifted, ?_⟩
  rintro B rfl hB
  exact ⟨(LiftedSingularHSStructure.bbslem_CTC hB).1, (LiftedSingularHSStructure.bbslem_CTC hB).2,
    LiftedSingularHSStructure.exists_isExtClosedCausalCurve_reg_iff hB (-1)⟩

/-! ## 6. Instances -/

section Instances

open LiftedSingularHSStructure

/-- When the two apices of `𝔢(L)` are in `ℍ²₊` and `ℍ²₋`, no point of the de Sitter part is singular. -/
theorem notMem_sing_of_dsPart_of_poles {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (Δ : C.DevData) [Nonempty L] (hN : BiSusp.north L ∈ Δ.suspStructure.hypPart true)
    (hS : BiSusp.south L ∈ Δ.suspStructure.hypPart false) {x : BiSusp L}
    (hx : x ∈ Δ.suspStructure.dsPart) : x ∉ Δ.suspStructure.sing := by
  intro h
  have h' : x ∈ BiSusp.poles L := h
  rw [BiSusp.poles_eq] at h'
  rcases h' with rfl | rfl
  · exact Set.disjoint_left.1 (Δ.suspStructure.disjoint_hypPart_dsPart true) hN hx
  · exact Set.disjoint_left.1 (Δ.suspStructure.disjoint_hypPart_dsPart false) hS hx

/-- **Instance 1, `Σ = 𝔢(L)`, `L` Misner**: every hypothesis holds, both sides of the equivalence hold, and
every neighbourhood of the vertex (there is one vertex) contains closed own causal curves of length
less than any `ε > 0`. -/
theorem exists_misner_ctc_own :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType .misner ∧ ParacompactSpace (BiSusp L) ∧
      IsSingularHSSurface (BiSusp L) Δ.liftedSusp.toSingular ∧
      IsLiftedSingularHSSurface (BiSusp L) Δ.liftedSusp ∧ Δ.liftedSusp.sing.Nonempty ∧
      (Susp.O : Set (Susp (BiSusp L))).Nonempty ∧
      (∃ Γ, Δ.liftedSusp.IsClosedOwnCurve (-1) (KLe (-1)) Γ) ∧
      (∃ σ, Δ.liftedSusp.IsExtClosedCausalCurve (-1) σ ∧
        ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ Δ.liftedSusp.toSingular.dsPart) ∧
      ∀ x ∈ (Susp.O : Set (Susp (BiSusp L))), ∀ U ∈ 𝓝 x, ∀ ε > 0,
        ∃ Γ, Δ.liftedSusp.IsClosedOwnCurve (-1) (KLe (-1)) Γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ U) ∧
          (∃ ℓ < ε, Δ.liftedSusp.IsPolygon Γ 0 1 ℓ) ∧ Δ.liftedSusp.ownLength Γ < ε := by
  obtain ⟨L, _, C, Δ, σ, Γ, hC, hB, hσ, -, hΓ, -⟩ := exists_misner_own
  haveI := C.nonempty
  have φ := Classical.choice C.isCircle
  haveI := HyphypNonPositive.compactSpace_biSusp φ
  haveI := hB.isSingularHSSurface.1.t2Space
  have h := LiftedSingularHSStructure.bbslem_CTC hB
  exact ⟨L, inferInstance, C, Δ, hC, inferInstance, hB.isSingularHSSurface, hB, ⟨σ, hσ⟩,
    ⟨Susp.mk (σ, 0), rfl⟩, ⟨Γ, hΓ⟩, h.1.1 ⟨Γ, hΓ⟩, h.2 ⟨Γ, hΓ⟩⟩

/-- **Instance 2, `Σ = 𝔢(L)`, `L` elliptic** of any cone angle `θ > 0`: every hypothesis holds, `𝒮 ≠ ∅`, and
both sides of the equivalence fail. -/
theorem exists_elliptic_no_ctc_own {θ : ℝ} (hθ : 0 < θ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.coneAngle = θ ∧ ParacompactSpace (BiSusp L) ∧
      IsSingularHSSurface (BiSusp L) Δ.liftedSusp.toSingular ∧
      IsLiftedSingularHSSurface (BiSusp L) Δ.liftedSusp ∧ Δ.liftedSusp.sing.Nonempty ∧
      Δ.liftedSusp.toSingular.dsPart.Nonempty ∧
      (¬ ∃ Γ, Δ.liftedSusp.IsClosedOwnCurve (-1) (KLe (-1)) Γ) ∧
      ¬ ∃ σ, Δ.liftedSusp.IsExtClosedCausalCurve (-1) σ := by
  obtain ⟨L, _, C, Δ, hpt, hang, -, hN, hS⟩ := exists_susp_elliptic_hypPart hθ
  haveI := C.nonempty
  have φ := Classical.choice C.isCircle
  haveI := HyphypNonPositive.compactSpace_biSusp φ
  have hB := Δ.isLiftedSingularHSSurface
  haveI := hB.isSingularHSSurface.1.t2Space
  have hno : ¬ ∃ σ, Δ.liftedSusp.IsExtClosedCausalCurve (-1) σ := by
    rintro ⟨σ, hσ⟩
    have hds := hσ.mem_dsPart hB
    have := (exists_isExtClosedCausalCurve_reg_iff hB (-1)).1 ⟨σ, hσ, fun s hs => ⟨hds s hs, by
      have := hds s hs
      rw [Δ.toSingular_liftedSusp] at this ⊢
      exact notMem_sing_of_dsPart_of_poles Δ hN hS this⟩⟩
    rw [Δ.toSingular_liftedSusp] at this
    exact Δ.not_hasCCC_of_timelike (minkQ_lt_zero_of_mem_hypPiece (b := true) hpt) this
  refine ⟨L, inferInstance, C, Δ, hang, inferInstance, hB.isSingularHSSurface, hB,
    ⟨BiSusp.north L, Or.inl (by rw [BiSusp.north, BiSusp.ht_mk])⟩, ?_, fun h => ?_, hno⟩
  · haveI := HyphypNonPositive.connectedSpace_biSusp φ
    rw [Δ.toSingular_liftedSusp]
    have hs : Δ.suspStructure.sing ⊆
        Δ.suspStructure.hypPart true ∪ Δ.suspStructure.hypPart false := by
      rw [show Δ.suspStructure.sing = {BiSusp.north L, BiSusp.south L} from BiSusp.poles_eq]
      rintro x (rfl | rfl)
      · exact Or.inl hN
      · exact Or.inr hS
    obtain ⟨_, x, hx, rfl⟩ := LeafEndsRegular.dsRegions_nonempty_of_hyp hs ⟨_, hN⟩ ⟨_, hS⟩
    exact ⟨x, hx⟩
  · obtain ⟨σ, hσ, -⟩ := (LiftedSingularHSStructure.bbslem_CTC hB).1.1 h
    exact hno ⟨σ, hσ⟩

/-- The point of the test curve at `s`: on the ray of the pole of `HS²`, at the proper time
`(1 + s) / 2` from the vertex (`kConeChart_poleCurve`). -/
def poleCurve (s : ℝ) : Susp (HS 2) :=
  Susp.mk (HS.pole 2, Real.toNNReal (2 * Real.tan ((1 + s) / 4)))

theorem kConeChart_poleCurve {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    poleCurve s ∈ (LiftedChart.hs2.kConeChart (-1)).source ∧
      (LiftedChart.hs2.kConeChart (-1) (poleCurve s) : KAmb 2) =
        (Real.cos ((1 + s) / 2), Real.sin ((1 + s) / 2), 0) := by
  have hπ := Real.pi_gt_three
  have h0 : 0 < (1 + s) / 4 := by linarith [hs.1]
  have h1 : (1 + s) / 4 < Real.pi / 2 := by linarith [hs.2]
  have ht : 0 < 2 * Real.tan ((1 + s) / 4) := by linarith [Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1]
  have hc : 0 < Real.cos ((1 + s) / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  refine ⟨?_, ?_⟩
  · rw [LiftedChart.kConeChart_source]
    exact ⟨(HS.pole 2, _), ⟨trivial, Real.toNNReal_pos.2 ht⟩, rfl⟩
  have hv : ∀ r : ℝ, r • (LiftedChart.hs2.lift (HS.pole 2)) = ((r, 0) : 𝕄) := fun r => by
    show r • (((1, 0) : 𝕄)) = _
    simp
  rw [poleCurve, LiftedChart.kConeChart_mk, Real.coe_toNNReal _ ht.le, hv]
  have hQ : -1 * Causal.Flat.minkQ ((2 * Real.tan ((1 + s) / 4), 0) : 𝕄) =
      (2 * Real.tan ((1 + s) / 4)) ^ 2 := by simp [Causal.Flat.minkQ]
  rw [show (1 + s) / 2 = 2 * ((1 + s) / 4) by ring]
  generalize (1 + s) / 4 = a at *
  have hcs := Real.sin_sq_add_cos_sq a
  have hden : 4 + (2 * Real.tan a) ^ 2 = 4 / Real.cos a ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp; linear_combination 4 * hcs
  rw [kStraight, hQ, kStrX_of_pos (by positivity), kStrM_of_pos (by positivity), hden]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (4 - (2 * Real.tan a) ^ 2) / (4 / Real.cos a ^ 2) = Real.cos (2 * a)
    rw [Real.tan_eq_sin_div_cos, Real.cos_two_mul]; field_simp; linear_combination -4 * hcs
  · show 4 / (4 / Real.cos a ^ 2) * (2 * Real.tan a) = Real.sin (2 * a)
    rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]; field_simp
  · show _ • (0 : EuclideanSpace ℝ (Fin 2)) = 0
    simp

theorem kPolar_circle (α β : ℝ) : kPolar (-1) ((Real.cos α, Real.sin α, 0) : KAmb 2)
    (Real.cos β, Real.sin β, 0) = Real.cos (β - α) := by
  simp [kPolar, Causal.Flat.minkB, Real.cos_sub]; ring

theorem kle_poleCurve {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) :
    KLe (-1) (LiftedChart.hs2.kConeChart (-1) (poleCurve s) : KAmb 2)
      (LiftedChart.hs2.kConeChart (-1) (poleCurve t) : KAmb 2) := by
  have hπ := Real.pi_gt_three
  have e := (kConeChart_poleCurve hs).2
  have e' := (kConeChart_poleCurve ht).2
  rw [kle_neg_one_iff (LiftedChart.hs2.kConeChart (-1) (poleCurve s)).2
    (LiftedChart.hs2.kConeChart (-1) (poleCurve t)).2, e, e', kPolar_circle]
  have h0 : 0 < Real.cos ((1 + t) / 2 - (1 + s) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
  refine ⟨by linarith, Real.cos_le_one _, ?_⟩
  have h1 : adsTime ((Real.cos ((1 + s) / 2), Real.sin ((1 + s) / 2), 0) : KAmb 2)
      (Real.cos ((1 + t) / 2), Real.sin ((1 + t) / 2), 0) =
      Real.sin ((1 + t) / 2 - (1 + s) / 2) := by
    simp only [adsTime, Real.sin_sub]; ring
  rw [h1]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hs.1, ht.2])

/-- **Instance 3, a test of the length**: in `e(HS²)`, the geodesic from the proper time `1/2` to the
proper time `1` on the ray of the pole is an own causal curve of length `1/2`; every inscribed polygon
has this length, and there is one. -/
theorem ownLength_poleCurve :
    hs2.IsOwnCurve (-1) (KLe (-1)) poleCurve ∧ hs2.IsPolygon poleCurve 0 1 (1 / 2) ∧
      (∀ ℓ, hs2.IsPolygon poleCurve 0 1 ℓ → ℓ = 1 / 2) ∧ hs2.ownLength poleCurve = 1 / 2 := by
  have hπ := Real.pi_gt_three
  have hsing : ∀ s ∈ Icc (0 : ℝ) 1, poleCurve s ∉ (hs2.kSuspStructure (-1)).sing := fun s hs => by
    rw [← mem_compl_iff, ← (hs2.kSuspStructure (-1)).support_eq]
    exact mem_support.2 ⟨_, ⟨_, rfl, rfl⟩, (kConeChart_poleCurve hs).1⟩
  have hchord : ∀ {t u : ℝ}, 0 ≤ t → t < u → u ≤ 1 → Real.arccos (kPolar (-1)
      (LiftedChart.hs2.kConeChart (-1) (poleCurve t) : KAmb 2)
      (LiftedChart.hs2.kConeChart (-1) (poleCurve u) : KAmb 2)) = (u - t) / 2 := by
    intro t u h0 htu h1
    rw [(kConeChart_poleCurve ⟨h0, htu.le.trans h1⟩).2,
      (kConeChart_poleCurve ⟨h0.trans htu.le, h1⟩).2, kPolar_circle,
      Real.arccos_cos (by linarith) (by linarith)]
    ring
  have hpoly : ∀ {t ℓ : ℝ}, hs2.IsPolygon poleCurve 0 t ℓ → t ≤ 1 → 0 ≤ t ∧ ℓ = t / 2 := by
    intro t ℓ h
    induction h with
    | nil => intro _; simp
    | @snoc t u ℓ ℓ' _ htu hc ih =>
      intro hu
      obtain ⟨h0, rfl⟩ := ih (htu.le.trans hu)
      obtain ⟨q, rfl, ⟨a, rfl, hq⟩ | ⟨L, _, C, Δ, φ, -, -, h | h⟩⟩ := hc
      · refine ⟨h0.trans htu.le, ?_⟩
        rw [(hq t ⟨le_rfl, htu.le⟩).2.1, (hq u ⟨htu.le, le_rfl⟩).2.1, hchord h0 htu hu]
        ring
      · exact absurd h.1 (hsing t ⟨h0, htu.le.trans hu⟩)
      · exact absurd h.1 (hsing u ⟨h0.trans htu.le, hu⟩)
  have hex : hs2.IsPolygon poleCurve 0 1 (1 / 2) := by
    have := IsPolygon.snoc (B := hs2) (Γ := poleCurve) (s := 0) .nil one_pos
      (ℓ' := (1 - 0) / 2) ⟨fun u => (LiftedChart.hs2.kConeChart (-1) (poleCurve u) : KAmb 2),
        (hchord le_rfl one_pos le_rfl).symm, Or.inl ⟨_, rfl, fun u hu =>
          ⟨(kConeChart_poleCurve hu).1, rfl, fun v hv huv => kle_poleCurve hu hv huv⟩⟩⟩
    convert this using 1; norm_num
  have hall : ∀ ℓ, hs2.IsPolygon poleCurve 0 1 ℓ → ℓ = 1 / 2 := fun ℓ h => (hpoly h le_rfl).2
  refine ⟨⟨?_, fun s hs => ⟨fun _ => ⟨_, ⟨_, rfl, rfl⟩, 1, one_pos, fun u hu =>
    ⟨(kConeChart_poleCurve hu.2).1, fun v hv huv => kle_poleCurve hu.2 hv.2 huv⟩⟩,
    fun _ h => absurd h.1 (hsing s hs), fun hO => absurd (Or.inl hO) (hsing s hs)⟩⟩, hex, hall, ?_⟩
  · refine Susp.continuous_mk.comp_continuousOn (continuousOn_const.prodMk
      (continuous_real_toNNReal.comp_continuousOn (continuousOn_const.mul
        (Real.continuousOn_tan.comp (by fun_prop) fun s hs => ?_))))
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩).ne'
  · rw [ownLength, show {ℓ | hs2.IsPolygon poleCurve 0 1 ℓ} = {1 / 2} from
      eq_singleton_iff_unique_mem.2 ⟨hex, hall⟩, csInf_singleton]

end Instances

end GX
