import GX.BBS.PushOffLocal
import GX.BBS.LineProperTime

/-!
# BBS § 6, the graph-cylinder chart of a time-like line point at `κ = −1`: the coordinates `(T, ρ, φ)` of `GX.BBS.PushOffLocal` chart a whole neighbourhood of the vertex of `e(𝔢(L))`, de Sitter annulus and line included, as a quotient map whose fibres are the deck orbits of the holonomy

Target `T-bbs-s6-line-cylinder-chart` (`roadmap/roadmap.toml`; kind research, paper `bbs`, no
`\label`, so nothing is marked; route `papers/bbs/NOTES-3+1.md` N37 § 5, split from
T-bbs-s6-line-time; DEC-213, DEC-214). Imports the strict `GX.BBS.PushOffLocal` and
`GX.BBS.LineProperTime` only. **0 `sorry`**, standard axioms only.

> In the graph chart `pushGr M = (√(1 + Q M), M)`, every point near `p₀` has a graph point `M`.
> The points of `e(ℍ^±)` are those with `M` time-like. The de Sitter annulus is `M` space-like,
> `ρ > |T|`, and the line is `ρ = 0`. Nothing in the graph chart singles out time-like `M`.
> (N37 § 5)

## Main declarations

In the model `e(𝔢(L))` of a time-like `(Γ_p, ℓ(p))`-circle, with angle data
`A : Δ.PushAngle` (frame `F`, page section `ψ`; `A.pt x` the point over `x = (T, ρ, φ)`):

* **(i) Every point near the vertex is over some `x`** —
  `GX.GammaLinkCircle.DevData.PushAngle.exists_pt_eq_all`: every `y` with `r(y) (|κ| + K) ≤ 1`
  is `A.pt x`, `ρ ≥ 0`, `|T| ≤ r(y)(|κ| + K)`, `ρ ≤ r(y) K`, and `ρ > 0` exactly when `y` is regular.
  No hypothesis `y ∈ suspCone (hypPart b)`: the de Sitter annulus (`Q(M) = ρ² − T² > 0`,
  `…minkQ_M`) and the line are covered. The page form `…exists_pt_eq_page` takes the angle `φ`
  as given (any `φ` with `ψ φ = s`), and `…exists_pt_eq_window` puts `φ` in one period window.
  `…pt_mem_sing_iff`: for `ρ ≥ 0`, `A.pt x` is singular iff `ρ = 0`.
* **(ii) The fibres** — `…pt_eq_pt_iff`: for `ρ, ρ' ≥ 0`,
  `A.pt x = A.pt x' ↔ T = T' ∧ ρ = ρ' ∧ (ρ = 0 ∨ ∃ n : ℤ, ψ φ' = ψ φ + n)`, the deck action
  `s ↦ s + n` of the holonomy on the page parameter `s = ψ φ`. Global in `(T, ρ)`: the factor
  `lam` of `kStraightInv ∘ pushGr` is antitone in `Q` (`…lam_antitone`) and
  `M ↦ lam M • M` is injective on frame invariants (`…eq_of_lam_mul`).
* **(iii) The line** — `…pt_sin_lineTheta`: for every line parameter `s` with
  `cos θ_p(s) ≥ 0` and every `φ`, `A.pt (sin θ_p(s), 0, φ) = singLine L s` (`θ_p = GX.lineTheta`,
  the proper time of `GX.BBS.LineProperTime`); `…exists_singLine_of_abs_le`: for `|T| ≤ 1`,
  `A.pt (T, 0, φ)` is the line point of proper time `arcsin T`; `…lineTheta_lt_iff_sin_lt`: on
  that arc `T = sin θ` is strictly increasing in `θ`; `…tendsto_pt_line`: the line points are
  the limits `ρ → 0⁺` of regular points.
* **(iv) The chart** — `…lineCylDom ε = {x | ρ ≥ 0, A.pt x ∈ Susp.ball ε}` and
  `…lineCylMap ε : lineCylDom ε → Susp.ball ε`; `…exists_isQuotientMap_lineCylMap`: for small `ε`
  it is a quotient map, so `…lineCylHomeo` is a homeomorphism from the quotient of the domain
  by `(ii)`'s relation (`…lineCylMap_eq_iff`) onto the neighbourhood `Susp.ball ε` of the vertex,
  regular points to `ρ > 0`; `…exists_mem_lineCylDom` (the domain contains
  `{ρ ≥ 0, |T| + ρ < δ}`, a neighbourhood of the line segment `{ρ = 0, |T| < δ}` in `{ρ ≥ 0}`) and
  `…isOpen_pt_preimage_ball` (it is relatively open in `{ρ ≥ 0}`).
* **Instance** — `…exists_lineCyl_instance`: the elliptic circle of cone angle `π` of
  `PushOffLocal` § 7, with angle data, a quotient chart, and a regular point of the de Sitter
  annulus (`|T| < ρ`) in its domain.

## Hypothesis checklist

| N37 § 5 / the target | here |
|---|---|
| `κ = −1`, `Q(p) < 0`, angle data `A : Δ.PushAngle` | ✓ carried (`Q(p) < 0` is implied by the frame of `A`) |
| (i) « every regular point near the vertex, in `e(ℍ^±)` or in the de Sitter annulus » | ✓ every point, regular or not, with `r(y)(|κ| + K) ≤ 1`; `ρ > 0` iff regular |
| (i) « `|T|` and `ρ` controlled by the radius of `y` » | ✓ the bounds of `exists_pt_eq`, same constants |
| (ii) « `T = T'`, `ρ = ρ'`, `φ, φ'` differ by the deck action of the holonomy » | ✓ read as `ψ φ' − ψ φ ∈ ℤ` (the deck group of `E` acting on the page parameter); for `ρ = 0` the angle is free |
| (iii) « the line points are the limits `ρ → 0`, `T` a strictly monotone function of `θ` » | ✓ `T = sin θ` on the arc `cos θ ≥ 0`, which contains the line near the vertex |
| (iv) « a homeomorphism from a neighbourhood of `{ρ = 0}` in the quotient onto a neighbourhood of the vertex » | ✓ `IsQuotientMap` of `lineCylMap ε`, and `IsQuotientMap.homeomorph` |

## SCOPE (disclosed)

* **(a) The quotient is the kernel of the chart.** (iv) is stated as the homeomorphism
  `Quotient (Setoid.ker (lineCylMap ε)) ≃ₜ Susp.ball ε`; the kernel relation is (ii)'s
  (`lineCylMap_eq_iff`). The quotient is not identified here with `ℝ × H_α` or any named space:
  that, and the change `sinh ρ_s = ρ`, `sin t cosh ρ_s = T` to static coordinates, stay in
  T-bbs-s6-line-time (N37 § 5).
* **(b) The domain** is `{ρ ≥ 0} ∩ pt⁻¹(Susp.ball ε)` over every angle `φ ∈ ℝ`, not a box; it
  contains `{ρ ≥ 0, |T| + ρ < δ}`. The proof of the quotient property runs through a compact
  window (`|T| ≤ 1`, `ρ ≤ K/(|κ| + K)`, one period of `ψ`), a closed map into the Hausdorff
  `e(𝔢(L))`.
* **(c) Not here.** The causal comparison with `staticCausality H_α` (T-bbs-s6-line-time), the
  spherical cone `H_α` (T-bbs-s6-spherical-cone).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable {Δ : C.DevData}

namespace PushAngle

variable (A : Δ.PushAngle)

/-! ## 1. The frame invariants of the graph coordinate, and the factor `lam` -/

theorem ta_M (x : ℝ × ℝ × ℝ) : A.F.ta (A.M x) = x.1 := TFrame.ta_vecOf _ _ _

theorem norm_cz_M {x : ℝ × ℝ × ℝ} (hx : 0 ≤ x.2.1) : ‖A.F.cz (A.M x)‖ = x.2.1 := by
  simp only [M, TFrame.cz_vecOf, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hx]

/-- **The type of the graph coordinate**: `Q(M) = ρ² − T²`; the de Sitter annulus is `|T| < ρ`. -/
theorem minkQ_M {x : ℝ × ℝ × ℝ} (hx : 0 ≤ x.2.1) :
    Causal.Flat.minkQ (A.M x) = -x.1 ^ 2 + x.2.1 ^ 2 := by
  rw [A.F.minkQ_eq, A.ta_M, A.norm_cz_M hx]

theorem β_mul (x : ℝ × ℝ × ℝ) :
    A.β x * ‖A.F.cz (Δ.vlift (A.s x))‖ = lam (A.M x) * x.2.1 := by
  unfold β
  exact div_mul_cancel₀ _ (A.norm_cz_pos x).ne'

theorem α_mul (x : ℝ × ℝ × ℝ) :
    A.α x * A.F.κ + A.β x * A.F.ta (Δ.vlift (A.s x)) = lam (A.M x) * x.1 := by
  unfold α
  rw [div_mul_cancel₀ _ A.F.hκ]
  ring

theorem β_eq_zero {x : ℝ × ℝ × ℝ} (hx : x.2.1 = 0) : A.β x = 0 := by
  simp [β, hx]

/-- `lam` is antitone in `Q`. -/
theorem lam_antitone {M M' : 𝕄} (h : Causal.Flat.minkQ M ≤ Causal.Flat.minkQ M') :
    lam M' ≤ lam M := by
  unfold lam
  refine div_le_div_of_nonneg_left two_pos.le (lt_of_lt_of_le one_pos (one_le_lam_den M)) ?_
  have := Real.sqrt_le_sqrt (by linarith : 1 + Causal.Flat.minkQ M ≤ 1 + Causal.Flat.minkQ M')
  linarith [min_le_min_right (1 : ℝ) this]

theorem lam_eq_one {M : 𝕄} (h : 0 ≤ Causal.Flat.minkQ M) : lam M = 1 := by
  unfold lam
  have : 1 ≤ √(1 + Causal.Flat.minkQ M) := by
    have := Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + Causal.Flat.minkQ M)
    rwa [Real.sqrt_one] at this
  rw [min_eq_right this]
  norm_num

theorem lam_congr {M M' : 𝕄} (h : Causal.Flat.minkQ M = Causal.Flat.minkQ M') : lam M = lam M' := by
  unfold lam; rw [h]

/-- The one-sided step of `eq_of_lam_mul`. -/
theorem lam_not_lt_of_rel {M M' : 𝕄}
    (h : lam M ^ 2 * Causal.Flat.minkQ M = lam M' ^ 2 * Causal.Flat.minkQ M') :
    ¬ lam M < lam M' := by
  intro hlt
  have h0 := lam_pos M
  have h0' := lam_pos M'
  rcases le_or_gt 0 (Causal.Flat.minkQ M) with hq | hq
  · have h1 := lam_eq_one hq
    have hq' : 0 ≤ Causal.Flat.minkQ M' := by
      by_contra hn
      rw [not_le] at hn
      have : lam M' ^ 2 * Causal.Flat.minkQ M' < 0 := mul_neg_of_pos_of_neg (by positivity) hn
      nlinarith
    rw [h1, lam_eq_one hq'] at hlt
    exact lt_irrefl _ hlt
  · have hle : Causal.Flat.minkQ M ≤ Causal.Flat.minkQ M' := by
      by_contra hn
      rw [not_le] at hn
      have e1 : lam M' ^ 2 * Causal.Flat.minkQ M' < lam M' ^ 2 * Causal.Flat.minkQ M :=
        mul_lt_mul_of_pos_left hn (by positivity)
      have e2 : lam M ^ 2 < lam M' ^ 2 := by nlinarith
      have e3 : lam M' ^ 2 * Causal.Flat.minkQ M < lam M ^ 2 * Causal.Flat.minkQ M :=
        mul_lt_mul_of_neg_right e2 hq
      linarith
    exact absurd (lam_antitone hle) (not_le.2 hlt)

/-- **`M ↦ lam M • M` is injective on frame invariants**: if `lam M · (T, ρ) = lam M' · (T', ρ')`
with `Q(M) = ρ² − T²`, `Q(M') = ρ'² − T'²`, then `(T, ρ) = (T', ρ')`. -/
theorem eq_of_lam_mul {M M' : 𝕄} {T T' ρ ρ' : ℝ}
    (hQ : Causal.Flat.minkQ M = -T ^ 2 + ρ ^ 2) (hQ' : Causal.Flat.minkQ M' = -T' ^ 2 + ρ' ^ 2)
    (h1 : lam M * T = lam M' * T') (h2 : lam M * ρ = lam M' * ρ') : T = T' ∧ ρ = ρ' := by
  have hrel : lam M ^ 2 * Causal.Flat.minkQ M = lam M' ^ 2 * Causal.Flat.minkQ M' := by
    rw [hQ, hQ']
    linear_combination (-(lam M * T + lam M' * T')) * h1 + (lam M * ρ + lam M' * ρ') * h2
  have hl : lam M = lam M' :=
    le_antisymm (not_lt.1 (lam_not_lt_of_rel hrel.symm)) (not_lt.1 (lam_not_lt_of_rel hrel))
  have hp := lam_pos M'
  rw [hl] at h1 h2
  exact ⟨mul_left_cancel₀ hp.ne' h1, mul_left_cancel₀ hp.ne' h2⟩

/-! ## 2. (i) Every point near the vertex, de Sitter annulus and line included -/

/-- **The page form of (i)**: the point `[[E s, t], r]` (any `t ∈ [0, π]`, regular or not) is
the point over `(T, ρ, φ₀)` for every `φ₀` with `ψ φ₀ = s`, with `ρ ≥ 0` and the bounds of
`exists_pt_eq`. -/
theorem exists_pt_eq_page {m K : ℝ}
    (hb : ∀ s : ℝ, m ≤ ‖A.F.cz (Δ.vlift s)‖ ∧ ‖A.F.cz (Δ.vlift s)‖ ≤ K ∧
      |A.F.ta (Δ.vlift s)| ≤ K) {φ₀ s : ℝ} (hφ₀ : A.ψ φ₀ = s) (t : Icc (0 : ℝ) Real.pi)
    (r : ℝ≥0) (hr : (r : ℝ) * (|A.F.κ| + K) ≤ 1) :
    ∃ T ρ : ℝ, A.pt (T, ρ, φ₀) = Susp.mk (BiSusp.mk (Δ.E s) t, r) ∧ 0 ≤ ρ ∧
      |T| ≤ r * (|A.F.κ| + K) ∧ ρ ≤ r * K := by
  have hr0 : (0 : ℝ) ≤ r := r.2
  have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi t.2.1 t.2.2
  set α₀ := (r : ℝ) * Real.cos t
  set β₀ := (r : ℝ) * Real.sin t
  have hβ₀ : 0 ≤ β₀ := mul_nonneg hr0 hsin
  set V : 𝕄 := α₀ • (C.pt : 𝕄) + β₀ • Δ.vlift s with hV
  have hy : pagePt (Δ.E s) α₀ β₀ = Susp.mk (BiSusp.mk (Δ.E s) t, r) := pagePt_mk _ _ _
  obtain ⟨-, hK2, hK3⟩ := hb s
  have hκ0 := abs_nonneg A.F.κ
  have htaV : A.F.ta V = α₀ * A.F.κ + β₀ * A.F.ta (Δ.vlift s) := by
    rw [hV, A.F.ta_add, A.F.ta_smul, A.F.ta_smul, A.F.ta_p]
  have hczV : A.F.cz V = β₀ * A.F.cz (Δ.vlift s) := by
    rw [hV, A.F.cz_add, A.F.cz_smul, A.F.cz_smul, A.F.cz_p, mul_zero, zero_add]
  have hα₀ : |α₀| ≤ r := by
    simp only [α₀, abs_mul, abs_of_nonneg hr0]
    exact mul_le_of_le_one_right hr0 (Real.abs_cos_le_one t)
  have hβ₀r : β₀ ≤ r := mul_le_of_le_one_right hr0 (Real.sin_le_one t)
  have htaVb : |A.F.ta V| ≤ r * (|A.F.κ| + K) := by
    rw [htaV]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul α₀, abs_mul β₀, abs_of_nonneg hβ₀]
    have h1 : |α₀| * |A.F.κ| ≤ r * |A.F.κ| := mul_le_mul_of_nonneg_right hα₀ hκ0
    have h2 : β₀ * |A.F.ta (Δ.vlift s)| ≤ r * K := mul_le_mul hβ₀r hK3 (abs_nonneg _) hr0
    linarith
  set q := kStraight (-1) V with hq
  set k := kStrM ((-1) * Causal.Flat.minkQ V) with hk
  have hk0 : 0 < k := kStrM_pos _
  have hk1 : k ≤ 1 := kStrM_le_one _
  have hM₀ : q.2 = k • V := rfl
  have hyQ : (-1) * Causal.Flat.minkQ V ≤ 4 := by
    rw [A.F.minkQ_eq]
    have := sq_abs (A.F.ta V)
    have h1 : |A.F.ta V| ≤ 1 := htaVb.trans hr
    nlinarith [abs_nonneg (A.F.ta V), sq_nonneg ‖A.F.cz V‖]
  have hq1 : 0 ≤ q.1 := kStrX_nonneg hyQ
  have hqM : q ∈ kModel (-1) 2 := kE_subset _ (kStraight_mem_kE (-1) V)
  have hgr : pushGr q.2 = q := by
    have hF : q.1 ^ 2 + (-1) * Causal.Flat.minkQ q.2 = 1 := hqM
    refine Prod.ext ?_ rfl
    show √(1 + Causal.Flat.minkQ q.2) = q.1
    rw [show 1 + Causal.Flat.minkQ q.2 = q.1 ^ 2 by linarith, Real.sqrt_sq hq1]
  have hczw := A.cz_vlift φ₀
  rw [hφ₀] at hczw
  set N := ‖A.F.cz (Δ.vlift s)‖ with hN
  have hNpos : 0 < N := norm_pos_iff.2 (Δ.cz_vlift_ne A.F s)
  have hczM : A.F.cz q.2 = ((k * β₀ * N : ℝ) : ℂ) * (Circle.exp φ₀ : ℂ) := by
    rw [hM₀, A.F.cz_smul, hczV, hczw]; push_cast; ring
  have hkβN : 0 ≤ k * β₀ * N := mul_nonneg (mul_nonneg hk0.le hβ₀) hNpos.le
  have hnM : ‖A.F.cz q.2‖ = k * β₀ * N := by
    rw [hczM, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hkβN]
  refine ⟨A.F.ta q.2, ‖A.F.cz q.2‖, ?_, norm_nonneg _, ?_, ?_⟩
  · set x : ℝ × ℝ × ℝ := (A.F.ta q.2, ‖A.F.cz q.2‖, φ₀)
    have hMx : A.M x = q.2 := by
      refine A.F.eq_of_ta_cz (by simp [M, x]) ?_
      simp only [M, x, TFrame.cz_vecOf]
      rw [hnM, hczM]
    have hsx : A.s x = s := hφ₀
    have hlam : lam (A.M x) • A.M x = V := by
      rw [hMx, ← kStraightInv_pushGr, hgr, hq, kStraightInv_kStraight]
    have hβx : A.β x = β₀ := by
      have h1 := congrArg (fun v => ‖A.F.cz v‖) hlam
      simp only [A.F.cz_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lam_pos _)] at h1
      rw [hczV, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ₀, hMx] at h1
      simp only [β, hsx, hMx]
      show lam q.2 * ‖A.F.cz q.2‖ / N = β₀
      rw [h1, mul_div_assoc, div_self hNpos.ne', mul_one]
    have hαx : A.α x = α₀ := by
      have h2 := A.lam_smul_M x
      rw [hlam, hβx, hsx, hV] at h2
      have h3 := congrArg A.F.ta h2
      simp only [A.F.ta_add, A.F.ta_smul] at h3
      have hX : A.F.ta ((C.pt : HS 2) : 𝕄) ≠ 0 := by
        have := A.F.ta_p; rw [this]; exact A.F.hκ
      have : α₀ * A.F.ta ((C.pt : HS 2) : 𝕄) = A.α x * A.F.ta ((C.pt : HS 2) : 𝕄) := by
        linarith
      exact (mul_right_cancel₀ hX this).symm
    show pagePt (Δ.E (A.s x)) (A.α x) (A.β x) = _
    rw [hsx, hαx, hβx, hy]
  · rw [hM₀, A.F.ta_smul, abs_mul, abs_of_pos hk0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hk1).trans htaVb
  · rw [hnM]
    have h1 : k * β₀ ≤ r := by nlinarith
    exact mul_le_mul h1 hK2 hNpos.le hr0

/-- For `ρ ≥ 0`, the point over `x` is singular exactly on the line `ρ = 0`. -/
theorem pt_mem_sing_iff (κ : ℝ) {x : ℝ × ℝ × ℝ} (hx : 0 ≤ x.2.1) :
    A.pt x ∈ (Δ.liftedSusp.kSuspStructure κ).sing ↔ x.2.1 = 0 := by
  have hβ0 : 0 ≤ A.β x := div_nonneg (mul_nonneg (lam_pos _).le hx) (A.norm_cz_pos x).le
  rw [Δ.sing_eq, pt, pagePt_mem_sing_iff _ _ hβ0]
  constructor
  · intro h
    by_contra hne
    exact (A.β_pos (lt_of_le_of_ne hx (Ne.symm hne))).ne' h
  · exact A.β_eq_zero

/-- **(i) Every point near the vertex is over some `x`**, regular points (in `e(ℍ^±)` or in the
de Sitter annulus) with `ρ > 0`, singular ones with `ρ = 0`. -/
theorem exists_pt_eq_all (κ : ℝ) {m K : ℝ}
    (hb : ∀ s : ℝ, m ≤ ‖A.F.cz (Δ.vlift s)‖ ∧ ‖A.F.cz (Δ.vlift s)‖ ≤ K ∧
      |A.F.ta (Δ.vlift s)| ≤ K) {y : Susp (BiSusp L)} (hr : (y.r : ℝ) * (|A.F.κ| + K) ≤ 1) :
    ∃ x : ℝ × ℝ × ℝ, A.pt x = y ∧ 0 ≤ x.2.1 ∧ |x.1| ≤ y.r * (|A.F.κ| + K) ∧
      x.2.1 ≤ y.r * K ∧ (0 < x.2.1 ↔ y ∉ (Δ.liftedSusp.kSuspStructure κ).sing) := by
  obtain ⟨⟨z, r⟩, rfl⟩ := Susp.mk_surjective y
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective z
  obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
  obtain ⟨φ₀, hφ₀⟩ := A.surj s
  simp only [Susp.r_mk] at hr ⊢
  obtain ⟨T, ρ, h, hρ, hT, hρK⟩ := A.exists_pt_eq_page hb hφ₀ t r hr
  refine ⟨(T, ρ, φ₀), h, hρ, hT, hρK, ?_⟩
  rw [← h, A.pt_mem_sing_iff κ hρ]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne hρ (Ne.symm h)⟩

/-- (i) with the angle in one period window `uIcc φ₀ φ₁`, `ψ φ₁ = ψ φ₀ + 1`. -/
theorem exists_pt_eq_window {m K : ℝ}
    (hb : ∀ s : ℝ, m ≤ ‖A.F.cz (Δ.vlift s)‖ ∧ ‖A.F.cz (Δ.vlift s)‖ ≤ K ∧
      |A.F.ta (Δ.vlift s)| ≤ K) {φ₀ φ₁ : ℝ} (h01 : A.ψ φ₁ = A.ψ φ₀ + 1)
    {y : Susp (BiSusp L)} (hr : (y.r : ℝ) * (|A.F.κ| + K) ≤ 1) :
    ∃ x : ℝ × ℝ × ℝ, A.pt x = y ∧ 0 ≤ x.2.1 ∧ |x.1| ≤ y.r * (|A.F.κ| + K) ∧
      x.2.1 ≤ y.r * K ∧ x.2.2 ∈ uIcc φ₀ φ₁ := by
  obtain ⟨⟨z, r⟩, rfl⟩ := Susp.mk_surjective y
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective z
  obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
  simp only [Susp.r_mk] at hr ⊢
  set c := A.ψ φ₀
  set s' := s + ((-⌊s - c⌋ : ℤ) : ℝ) with hs'
  have hE : Δ.E s' = Δ.E s := Δ.periodic.add_int s _
  have hs'c : s' ∈ uIcc (A.ψ φ₀) (A.ψ φ₁) := by
    rw [h01, uIcc_of_le (by linarith)]
    have e : s' = c + Int.fract (s - c) := by
      rw [hs', Int.fract]; push_cast; ring
    rw [e]
    exact ⟨by linarith [Int.fract_nonneg (s - c)], by linarith [Int.fract_lt_one (s - c)]⟩
  obtain ⟨φ, hφ, hψ⟩ := intermediate_value_uIcc A.continuous_ψ.continuousOn hs'c
  obtain ⟨T, ρ, h, hρ, hT, hρK⟩ := A.exists_pt_eq_page hb hψ t r hr
  rw [hE] at h
  exact ⟨(T, ρ, φ), h, hρ, hT, hρK, hφ⟩

/-! ## 3. (ii) The fibres: the deck action of the holonomy -/

/-- On a regular point (`b > 0`), the page is determined by the point. -/
theorem page_eq_of_pagePt_eq {σ σ' : L} {a a' b b' : ℝ} (hb : 0 < b)
    (h : pagePt σ a b = pagePt σ' a' b') : σ = σ' := by
  have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
  have hr : 0 < Real.toNNReal √(a ^ 2 + b ^ 2) := Real.toNNReal_pos.2 (Real.sqrt_pos.2 hpos)
  unfold pagePt at h
  have h1 := congrArg Prod.fst (Susp.eq_of_mk_eq_of_pos h hr)
  have hs := sin_upAngle hpos hb.le
  have hne : b / √(a ^ 2 + b ^ 2) ≠ 0 := (div_pos hb (Real.sqrt_pos.2 hpos)).ne'
  rcases BiSusp.mk_eq_mk.1 h1 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · exact e
  · exfalso
    have e' : upAngle a b = 0 := e
    rw [e', Real.sin_zero] at hs
    exact hne hs.symm
  · exfalso
    have e' : upAngle a b = Real.pi := e
    rw [e', Real.sin_pi] at hs
    exact hne hs.symm

/-- The frame invariants of the lift are invariant under the deck action. -/
theorem vlift_inv (n : ℤ) (s : ℝ) :
    A.F.ta (Δ.vlift (s + n)) = A.F.ta (Δ.vlift s) ∧
      ‖A.F.cz (Δ.vlift (s + n))‖ = ‖A.F.cz (Δ.vlift s)‖ := by
  obtain ⟨u, hu, hrot⟩ := A.F.exists_rot (Δ.hol ^ n)
  rw [Δ.vlift_add_int n s, (hrot _).1, (hrot _).2, norm_mul, hu, one_mul]
  exact ⟨rfl, rfl⟩

/-- **(ii) The fibres of the chart**: for `ρ, ρ' ≥ 0`, `A.pt x = A.pt x'` iff `T = T'`, `ρ = ρ'`
and either `ρ = 0` (a line point, every angle) or the page parameters `ψ φ`, `ψ φ'` differ by an
integer (the deck action of the holonomy). -/
theorem pt_eq_pt_iff {x x' : ℝ × ℝ × ℝ} (hx : 0 ≤ x.2.1) (hx' : 0 ≤ x'.2.1) :
    A.pt x = A.pt x' ↔ x.1 = x'.1 ∧ x.2.1 = x'.2.1 ∧
      (x.2.1 = 0 ∨ ∃ n : ℤ, A.ψ x'.2.2 = A.ψ x.2.2 + n) := by
  have hQ := A.minkQ_M hx
  have hQ' := A.minkQ_M hx'
  have hβ0 : 0 ≤ A.β x := div_nonneg (mul_nonneg (lam_pos _).le hx) (A.norm_cz_pos x).le
  have hβ0' : 0 ≤ A.β x' := div_nonneg (mul_nonneg (lam_pos _).le hx') (A.norm_cz_pos x').le
  constructor
  · intro h
    have hsing : x.2.1 = 0 ↔ x'.2.1 = 0 := by
      rw [← A.pt_mem_sing_iff (-1) hx, ← A.pt_mem_sing_iff (-1) hx', h]
    have hα : A.α x = A.α x' := by
      have := congrArg pageA h
      rwa [pt, pt, pageA_pagePt _ hβ0, pageA_pagePt _ hβ0'] at this
    have h1 := A.α_mul x
    have h2 := A.α_mul x'
    rcases hx.eq_or_lt with h0 | h0
    · have h0' : x'.2.1 = 0 := hsing.1 h0.symm
      rw [A.β_eq_zero h0.symm] at h1
      rw [A.β_eq_zero h0'] at h2
      have hT : lam (A.M x) * x.1 = lam (A.M x') * x'.1 := by
        linear_combination -h1 + h2 + A.F.κ * hα
      have hρ : lam (A.M x) * x.2.1 = lam (A.M x') * x'.2.1 := by
        rw [← h0, h0']; ring
      exact ⟨(eq_of_lam_mul hQ hQ' hT hρ).1, h0.symm.trans h0'.symm, Or.inl h0.symm⟩
    · have h0' : 0 < x'.2.1 := lt_of_le_of_ne hx' (fun e => h0.ne' (hsing.2 e.symm))
      have hβ : A.β x = A.β x' := by
        have := congrArg pageB h
        rwa [pt, pt, pageB, pageLift_pagePt _ _ _ hβ0, pageLift_pagePt _ _ _ hβ0'] at this
      have hσ : Δ.E (A.s x) = Δ.E (A.s x') := page_eq_of_pagePt_eq (A.β_pos h0) h
      obtain ⟨n, hn⟩ := Δ.periodic.fiber _ _ hσ
      obtain ⟨hta, hcz⟩ := A.vlift_inv n (A.s x)
      rw [← hn] at hta hcz
      rw [hta] at h2
      have hT : lam (A.M x) * x.1 = lam (A.M x') * x'.1 := by
        linear_combination -h1 + h2 + A.F.κ * hα + A.F.ta (Δ.vlift (A.s x)) * hβ
      have g1 := A.β_mul x
      have g2 := A.β_mul x'
      rw [hcz] at g2
      have hρ : lam (A.M x) * x.2.1 = lam (A.M x') * x'.2.1 := by
        linear_combination -g1 + g2 + ‖A.F.cz (Δ.vlift (A.s x))‖ * hβ
      obtain ⟨hT', hρ'⟩ := eq_of_lam_mul hQ hQ' hT hρ
      exact ⟨hT', hρ', Or.inr ⟨n, hn⟩⟩
  · rintro ⟨hT, hρ, h0 | ⟨n, hn⟩⟩
    · have hl : lam (A.M x) = lam (A.M x') := lam_congr (by rw [hQ, hQ', hT, hρ])
      have hβ := A.β_eq_zero h0
      have hβ' := A.β_eq_zero (hρ ▸ h0)
      have h1 := A.α_mul x
      have h2 := A.α_mul x'
      rw [hβ] at h1
      rw [hβ'] at h2
      have hα : A.α x = A.α x' := by
        apply mul_right_cancel₀ A.F.hκ
        linear_combination h1 - h2 + x.1 * hl + lam (A.M x') * hT
      rw [pt, pt, hβ, hβ', hα]
      exact pagePt_zero_right _ _ _
    · have hs : A.s x' = A.s x + n := hn
      have hE : Δ.E (A.s x') = Δ.E (A.s x) := by rw [hs]; exact Δ.periodic.add_int _ _
      obtain ⟨hta, hcz⟩ := A.vlift_inv n (A.s x)
      have hl : lam (A.M x) = lam (A.M x') := lam_congr (by rw [hQ, hQ', hT, hρ])
      have hβ : A.β x = A.β x' := by
        simp only [β]
        rw [hs, hcz, hl, hρ]
      have hα : A.α x = A.α x' := by
        simp only [α]
        rw [hs, hta, hl, hT, hβ]
      rw [pt, pt, hα, hβ, hE]

/-! ## 4. (iii) The line points -/

/-- The point `p` of angle data is time-like: `Q(p) = −κ²`. -/
theorem minkQ_pt_eq : Causal.Flat.minkQ (C.pt : 𝕄) = -A.F.κ ^ 2 := by
  rw [A.F.minkQ_eq, A.F.ta_p, A.F.cz_p, norm_zero]; ring

include A in
theorem minkQ_pt_neg : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := by
  rw [A.minkQ_pt_eq]
  have := pow_pos (abs_pos.2 A.F.hκ) 2
  rw [sq_abs] at this
  linarith

/-- The future unit vector of the line has frame coordinates `(1, 0)`. -/
theorem cz_lineUnit : A.F.cz (lineUnit (C.pt : 𝕄)) = 0 := by
  unfold lineUnit; rw [A.F.cz_smul, A.F.cz_p, mul_zero]

theorem ta_lineUnit : A.F.ta (lineUnit (C.pt : 𝕄)) = 1 := by
  have hQ := A.minkQ_pt_neg
  have hft := (A.F.isFutureTimelike_iff _).1 (isFutureTimelike_lineUnit hQ).1
  rw [A.cz_lineUnit, norm_zero] at hft
  have hs2 : √(-Causal.Flat.minkQ (C.pt : 𝕄)) ^ 2 = A.F.κ ^ 2 := by
    rw [Real.sq_sqrt (by linarith), A.minkQ_pt_eq]; ring
  have hsne : √(-Causal.Flat.minkQ (C.pt : 𝕄)) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hsq : A.F.ta (lineUnit (C.pt : 𝕄)) ^ 2 = 1 := by
    unfold lineUnit
    rw [A.F.ta_smul, A.F.ta_p, mul_pow, div_pow, hs2]
    have := timeSign_mul_self (C.pt : 𝕄)
    have hκ2 : A.F.κ ^ 2 ≠ 0 := pow_ne_zero 2 A.F.hκ
    rw [div_mul_cancel₀ _ hκ2, sq, this]
  have h : (A.F.ta (lineUnit (C.pt : 𝕄)) - 1) * (A.F.ta (lineUnit (C.pt : 𝕄)) + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · linarith

/-- **(iii) The line in the chart**: for a line parameter `s` with `cos θ_p(s) ≥ 0` and every angle
`φ`, the point over `(sin θ_p(s), 0, φ)` is the line point `singLine L s`. -/
theorem pt_sin_lineTheta {s : ℝ} (hs : 0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s)) (φ : ℝ) :
    haveI := C.nonempty
    A.pt (Real.sin (lineTheta (C.pt : 𝕄) s), 0, φ) = singLine L s := by
  haveI := C.nonempty
  have hQ := A.minkQ_pt_neg
  have hM : A.M (Real.sin (lineTheta (C.pt : 𝕄) s), 0, φ) =
      Real.sin (lineTheta (C.pt : 𝕄) s) • lineUnit (C.pt : 𝕄) := by
    refine A.F.eq_of_ta_cz (by rw [A.ta_M, A.F.ta_smul, A.ta_lineUnit, mul_one]) ?_
    rw [A.F.cz_smul, A.cz_lineUnit, mul_zero]
    simp [M]
  have hQU : Causal.Flat.minkQ (lineUnit (C.pt : 𝕄)) = -1 := by
    rw [A.F.minkQ_eq, A.ta_lineUnit, A.cz_lineUnit, norm_zero]; ring
  have hgr : pushGr (A.M (Real.sin (lineTheta (C.pt : 𝕄) s), 0, φ)) =
      kStraight (-1) (s • (C.pt : 𝕄)) := by
    rw [kStraight_neg_one_smul hQ s, hM]
    refine Prod.ext ?_ rfl
    show √(1 + Causal.Flat.minkQ (Real.sin (lineTheta (C.pt : 𝕄) s) • lineUnit (C.pt : 𝕄))) =
      Real.cos (lineTheta (C.pt : 𝕄) s)
    rw [Causal.Flat.minkQ_smul, hQU]
    rw [show 1 + Real.sin (lineTheta (C.pt : 𝕄) s) ^ 2 * -1 =
        Real.cos (lineTheta (C.pt : 𝕄) s) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (lineTheta (C.pt : 𝕄) s)], Real.sqrt_sq hs]
  have hlam : lam (A.M (Real.sin (lineTheta (C.pt : 𝕄) s), 0, φ)) •
      A.M (Real.sin (lineTheta (C.pt : 𝕄) s), 0, φ) = s • (C.pt : 𝕄) := by
    rw [← kStraightInv_pushGr, hgr, kStraightInv_kStraight]
  have h2 := A.lam_smul_M (Real.sin (lineTheta (C.pt : 𝕄) s), 0, φ)
  rw [hlam, A.β_eq_zero rfl, zero_smul, add_zero] at h2
  have hα : A.α (Real.sin (lineTheta (C.pt : 𝕄) s), 0, φ) = s := by
    have := congrArg A.F.ta h2
    rw [A.F.ta_smul, A.F.ta_smul, A.F.ta_p] at this
    exact (mul_right_cancel₀ A.F.hκ this).symm
  rw [pt, A.β_eq_zero rfl, hα, singLine_eq_pagePt]

/-- For `|T| ≤ 1`, the point over `(T, 0, φ)` is the line point of proper time `arcsin T`. -/
theorem exists_singLine_of_abs_le {T : ℝ} (hT : |T| ≤ 1) (φ : ℝ) :
    haveI := C.nonempty
    ∃ s : ℝ, lineTheta (C.pt : 𝕄) s = Real.arcsin T ∧
      0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s) ∧ Real.sin (lineTheta (C.pt : 𝕄) s) = T ∧
      A.pt (T, 0, φ) = singLine L s := by
  haveI := C.nonempty
  have hT1 := abs_le.1 hT
  have hmem : Real.arcsin T ∈ Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [Real.neg_pi_div_two_le_arcsin T, Real.pi_pos],
      by linarith [Real.arcsin_le_pi_div_two T, Real.pi_pos]⟩
  rw [← range_lineTheta A.minkQ_pt_neg] at hmem
  obtain ⟨s, hs⟩ := hmem
  have hc : 0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s) := by rw [hs]; exact Real.cos_arcsin_nonneg T
  have hsin : Real.sin (lineTheta (C.pt : 𝕄) s) = T := by rw [hs, Real.sin_arcsin hT1.1 hT1.2]
  refine ⟨s, hs, hc, hsin, ?_⟩
  have := A.pt_sin_lineTheta hc φ
  rwa [hsin] at this

/-- **`T` is a strictly increasing function of the proper time** on the arc `cos θ ≥ 0`. -/
theorem lineTheta_lt_iff_sin_lt {θ θ' : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi)
    (hθ' : θ' ∈ Ioo (-Real.pi) Real.pi) (hc : 0 ≤ Real.cos θ) (hc' : 0 ≤ Real.cos θ') :
    θ < θ' ↔ Real.sin θ < Real.sin θ' := by
  have key : ∀ {u : ℝ}, u ∈ Ioo (-Real.pi) Real.pi → 0 ≤ Real.cos u →
      u ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro u hu hcu
    constructor
    · by_contra h
      rw [not_le] at h
      have : Real.cos u < 0 := by
        rw [← Real.cos_neg]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [hu.1])
      linarith
    · by_contra h
      rw [not_le] at h
      have : Real.cos u < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith [hu.2])
      linarith
  exact (Real.strictMonoOn_sin.lt_iff_lt (key hθ hc) (key hθ' hc')).symm

/-- The line points are the limits `ρ → 0⁺` of regular points. -/
theorem tendsto_pt_line (T φ : ℝ) :
    Tendsto (fun ρ : ℝ => A.pt (T, ρ, φ)) (𝓝[>] 0) (𝓝 (A.pt (T, 0, φ))) :=
  ((A.continuous_pt.comp (by fun_prop : Continuous fun ρ : ℝ => (T, ρ, φ))).tendsto 0).mono_left
    nhdsWithin_le_nhds

/-! ## 5. (iv) The chart as a quotient map -/

/-- The chart domain: `ρ ≥ 0` and the point within radius `ε` of the vertex. -/
def lineCylDom (ε : ℝ≥0) : Set (ℝ × ℝ × ℝ) :=
  {x | 0 ≤ x.2.1 ∧ A.pt x ∈ (Susp.ball ε : Set (Susp (BiSusp L)))}

/-- The chart map onto `Susp.ball ε`. -/
def lineCylMap (ε : ℝ≥0) (x : A.lineCylDom ε) : (Susp.ball ε : Set (Susp (BiSusp L))) :=
  ⟨A.pt x.1, x.2.2⟩

theorem continuous_lineCylMap (ε : ℝ≥0) : Continuous (A.lineCylMap ε) :=
  (A.continuous_pt.comp continuous_subtype_val).subtype_mk _

/-- The domain is relatively open in `{ρ ≥ 0}`. -/
theorem isOpen_pt_preimage_ball (ε : ℝ≥0) :
    IsOpen (A.pt ⁻¹' (Susp.ball ε : Set (Susp (BiSusp L)))) :=
  (Susp.isOpen_ball ε).preimage A.continuous_pt

/-- The kernel relation of the chart is (ii)'s. -/
theorem lineCylMap_eq_iff (ε : ℝ≥0) (x x' : A.lineCylDom ε) :
    A.lineCylMap ε x = A.lineCylMap ε x' ↔ x.1.1 = x'.1.1 ∧ x.1.2.1 = x'.1.2.1 ∧
      (x.1.2.1 = 0 ∨ ∃ n : ℤ, A.ψ x'.1.2.2 = A.ψ x.1.2.2 + n) := by
  rw [← A.pt_eq_pt_iff x.2.1 x'.2.1]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- **The domain contains a neighbourhood of the line segment** `{ρ = 0, |T| < δ}` in `{ρ ≥ 0}`. -/
theorem exists_mem_lineCylDom {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ × ℝ × ℝ, 0 ≤ x.2.1 → |x.1| + x.2.1 < δ → x ∈ A.lineCylDom ε := by
  obtain ⟨m, K, hm, hK, hb⟩ := Δ.exists_bounds_vlift A.F
  have hc : 0 < (2 + 2 * K / m) / |A.F.κ| + 2 / m := by
    have : 0 ≤ (2 + 2 * K / m) / |A.F.κ| := by positivity
    have : 0 < 2 / m := by positivity
    linarith
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  refine ⟨ε / ((2 + 2 * K / m) / |A.F.κ| + 2 / m), div_pos hε' hc, fun x hx hxδ => ⟨hx, ?_⟩⟩
  show (A.pt x).r < ε
  have h1 := A.pt_r_le hm hK hb hx
  rw [lt_div_iff₀ hc] at hxδ
  have h2 : ((A.pt x).r : ℝ) < ε := by linarith
  exact_mod_cast h2

/-- **(iv) The chart is a quotient map** onto the neighbourhood `Susp.ball ε` of the vertex, for
every `ε` up to some `ε₀ > 0`. -/
theorem exists_isQuotientMap_lineCylMap :
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ ε : ℝ≥0, ε ≤ ε₀ → Topology.IsQuotientMap (A.lineCylMap ε) := by
  obtain ⟨m, K, hm, hK, hb⟩ := Δ.exists_bounds_vlift A.F
  haveI : T2Space (BiSusp L) := C.t2Space_susp
  have hc : 0 < |A.F.κ| + K := by positivity
  refine ⟨Real.toNNReal (1 / (|A.F.κ| + K)), Real.toNNReal_pos.2 (by positivity),
    fun ε hε => ?_⟩
  have hε' : (ε : ℝ) ≤ 1 / (|A.F.κ| + K) := by
    have := NNReal.coe_le_coe.2 hε
    rwa [Real.coe_toNNReal _ (by positivity)] at this
  obtain ⟨φ₁, hφ₁⟩ := A.surj (A.ψ 0 + 1)
  set Kc : Set (ℝ × ℝ × ℝ) := Icc (-1) 1 ×ˢ (Icc 0 (K / (|A.F.κ| + K)) ×ˢ uIcc 0 φ₁) with hKc_def
  have hKc : IsCompact Kc := isCompact_Icc.prod (isCompact_Icc.prod isCompact_uIcc)
  haveI : CompactSpace Kc := isCompact_iff_compactSpace.1 hKc
  set g : Kc → Susp (BiSusp L) := fun z => A.pt z.1 with hg_def
  have hg : Continuous g := A.continuous_pt.comp continuous_subtype_val
  have hgc : IsClosedMap g := hg.isClosedMap
  set U : Set (Susp (BiSusp L)) := Susp.ball ε with hU
  have hq : Topology.IsQuotientMap (U.restrictPreimage g) := by
    refine (hgc.restrictPreimage U).isQuotientMap hg.restrictPreimage ?_
    rintro ⟨y, hy⟩
    have hyr : (y.r : ℝ) < ε := by exact_mod_cast (hy : y.r < ε)
    have hy0 : (0 : ℝ) ≤ y.r := y.r.2
    have hyc : (y.r : ℝ) * (|A.F.κ| + K) < 1 := by
      have := mul_lt_mul_of_pos_right (hyr.trans_le hε') hc
      rwa [div_mul_cancel₀ _ hc.ne'] at this
    obtain ⟨x, hx, hρ, hT, hρK, hφ⟩ := A.exists_pt_eq_window hb hφ₁ hyc.le
    have hxK : x ∈ Kc := by
      refine ⟨abs_le.1 (hT.trans hyc.le), ⟨hρ, ?_⟩, hφ⟩
      rw [le_div_iff₀ hc]
      have : (y.r : ℝ) * K * (|A.F.κ| + K) ≤ K := by nlinarith
      nlinarith
    refine ⟨⟨⟨x, hxK⟩, ?_⟩, Subtype.ext hx⟩
    show A.pt x ∈ U
    rw [hx]; exact hy
  let incl : (g ⁻¹' U) → A.lineCylDom ε := fun z => ⟨z.1.1, z.1.2.2.1.1, z.2⟩
  have hincl : Continuous incl :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hcomp : A.lineCylMap ε ∘ incl = U.restrictPreimage g := rfl
  exact Topology.IsQuotientMap.of_comp hincl (A.continuous_lineCylMap ε) (hcomp ▸ hq)

/-- **(iv) The homeomorphism** from the quotient of the chart domain by (ii)'s relation onto the
neighbourhood `Susp.ball ε` of the vertex. -/
def lineCylHomeo {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε)) :
    Quotient (Setoid.ker (A.lineCylMap ε)) ≃ₜ (Susp.ball ε : Set (Susp (BiSusp L))) :=
  Topology.IsQuotientMap.homeomorph (f := ⟨A.lineCylMap ε, A.continuous_lineCylMap ε⟩) h

theorem lineCylHomeo_mk {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
    (x : A.lineCylDom ε) : A.lineCylHomeo h (Quotient.mk _ x) = A.lineCylMap ε x :=
  rfl

end PushAngle

/-! ## 6. Instance -/

/-- **Instance**: the elliptic circle of cone angle `π` (time-like, a massive particle) with
developing data and angle data; its graph-cylinder chart is a quotient map near the vertex, and
its domain holds a regular point of the de Sitter annulus (`|T| < ρ`). -/
theorem exists_lineCyl_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (A : Δ.PushAngle), C.coneAngle = Real.pi ∧ Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧
      ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ (∀ ε : ℝ≥0, ε ≤ ε₀ → Topology.IsQuotientMap (A.lineCylMap ε)) ∧
        ∃ x ∈ A.lineCylDom ε₀, |x.1| < x.2.1 ∧
          A.pt x ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
  obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hpC ▸ minkQ_pole_neg
  obtain ⟨A⟩ := Δ.nonempty_pushAngle hp
  obtain ⟨ε₀, hε₀, hq⟩ := A.exists_isQuotientMap_lineCylMap
  obtain ⟨δ, hδ, hdom⟩ := A.exists_mem_lineCylDom hε₀
  have h2 : (0 : ℝ) < δ / 2 := by linarith
  refine ⟨L, inferInstance, C, Δ, A, hθ, hp, ε₀, hε₀, hq, (0, δ / 2, 0),
    hdom _ h2.le ?_, ?_, A.pt_notMem_sing h2⟩
  · show |(0 : ℝ)| + δ / 2 < δ
    rw [abs_zero]; linarith
  · show |(0 : ℝ)| < δ / 2
    rw [abs_zero]; exact h2

end GammaLinkCircle.DevData

end GX
