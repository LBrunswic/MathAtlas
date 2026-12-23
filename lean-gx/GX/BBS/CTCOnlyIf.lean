import GX.BBS.CTCVertex
import GX.BBS.CausalFutPast

/-!
# BBS § 3.6, `bbslem:CTC`, the « only if » half for the curves of the regular part: a closed causal curve of `e(Σ)` meeting no singular point cannot enter the closed future or past of the vertex, and projects radially to a closed causal curve of `Σ ∖ 𝒮`, at every κ

Target `T-bbs-ctc` (`roadmap/roadmap.toml`; DEC-213, DEC-214, DEC-231 (a), DEC-253 (a),
DEC-256 (b)). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.1066–1101. Imports the strict
`GX.BBS.CTCVertex` (the « if » half, `f_ε`, `IsClosedCurve`) and `GX.BBS.CausalFutPast`
(`Icc_subset_of_step`). 0 `sorry`, standard axioms only.

* `bbslem:CTC` — `colI_v1.tex:1066` — partial, unmarked: with CTCVertex's « if » half, the
  equivalence « `e(Σ)` has a closed causal curve meeting no singular point iff `Σ` has a closed
  causal curve » is proved for every lifted singular HS-structure and every `κ`
  (`GX.LiftedSingularHSStructure.bbslem_CTC_iff_reg`), and for every paracompact singular
  HS-surface (`GX.IsSingularHSSurface.bbslem_CTC_reg`), in the reading of SCOPE (a); the closed
  causal curves of `e(Σ)` through its singular set are not covered here (`GX.BBS.CTCSingular`,
  `GX.BBS.VertexOwnFutures`).

> Let $\Sigma$ be a singular HS-surface. Then the singular AdS-manifold $e(\Sigma)$ contains closed
> causal curves (CCC in short) if and only if the de Sitter region of $\Sigma$ contains CCC.
> (l.1067–1068)
>
> As we have already observed, the future of $\bar{p}$ is the suspension $e(\HH^+_{\bar{p}})$.
> Its boundary is ruled by future oriented lighlike lines, singular or not. It follows, as in the
> regular case, that any future oriented time-like line entering in the future of $\bar{p}$ remains
> trapped therein and cannot escape anymore: such a curve cannot be part of a CCC. Furthermore, the
> future $e(\HH^+_{\bar{p}})$ is isometric to the product $\HH^+_{\bar{p}} \times ]0, +\infty[$
> equipped with the singular Lorentz metric $-dt^2 + \cos^2(t) g_{hyp}$, where $g_{hyp}$ is the
> singular hyperbolic metric with cone singularities on $\HH^+_{\bar{p}}$ induced by the
> HS-structure. The coordinate $t$ induces a time function, strictly increasing along causal
> curves. Therefore, $e(\HH^+_{\bar{p}})$ contains no CCC. (l.1075–1084)
>
> It follows that CCC in $e(\Sigma)$ avoid the future of $\bar{p}$. Similarly, they avoid the past
> of $\bar{p}$: every CCC are entirely contained in the suspension $e(\dS^2_{\bar{p}})$ of the de
> Sitter region of $\Sigma$. (l.1085–1087)
>
> Conversely, if $e(\Sigma)$ has a CCC, it can be projected along the radial directions on a
> surface corresponding to a fixed value of $t$, keeping it causal, as can be seen from the explicit
> form of the metric on $e(\Sigma)$ above. It follows that, when $e(\Sigma)$ has a CCC, $\Sigma$
> also has one. (l.1096–1100)

## Main declarations

* **Minkowski algebra** (§ 1): `GX.minkB_nonpos_of_isFutureCausal`, `GX.isFutureCausal_add`,
  `GX.eq_zero_of_minkB_nonneg`, `GX.eq_smul_of_minkQ_eq` (two future causal vectors of one
  hyperboloid `{Q = q ≤ 0}` with `⟨x, y⟩ ≥ q` are equal, or on one null ray),
  `GX.isFutureCausal_sub_of_smul_sub` (on `{Q = 1}`, a future causal `α s₂ − β s₁`, `α, β > 0`,
  forces `s₂ − s₁` future causal).
* **The chord lemmas of `Ξ_κ`** (§ 2, every `κ`, read on `u ∈ ℝ^{1,2}`): the certificates
  `GX.isFutureCausal_cert_of_nonpos` (`κ ≤ 0`: `a₀ b_w − b₀ a_w` future causal when `a₀ b₀ ≥ 0`)
  and `GX.isFutureCausal_cert_of_pos` (`κ > 0`: the space part of the tangent vector); the
  **projection lemma** `GX.isFutureCausal_dsHat_of_kle` (a `KLe` chord over the de Sitter region
  `Q > 0` has future causal hyperboloid points: l.1096–1100, global), with `GX.eq_of_kle_smul` (no
  `KLe` chord along one space-like ray); the **trapping and the time function**
  `GX.eventually_kle_future` (near the diagonal over a nonzero future causal `v`: the chord ends
  future causal, `Q` does not increase, and is constant only on the null ray, outwards:
  l.1076–1084; pointwise `GX.kle_future_core`, the time function `x₀` of `κ < 0`
  `GX.fst_le_of_kle_neg`, the equality case `GX.eq_smul_of_kle`), its past form
  `GX.eventually_kle_past`, through the reflection `GX.kRefl` (`ρ(x₀, w) = (x₀, −w)`,
  `Ξ_κ(−u) = ρ Ξ_κ(u)`) and `GX.kle_kRefl` (`KLe κ a b ⇒ KLe κ (ρ b) (ρ a)`; the reversal is exact for
  every `κ`, but for `κ > 0` only the form under the near-diagonal hypothesis the proof uses is
  formalized).
* **Closed causal curves of the regular part** (§ 3): `GX.SingularChartStructure.HasRegCCC`.
* **Tools** (§ 4): `GX.antitoneOn_of_local`, `GX.eq_zero_of_local_const`, `GX.dsLe_trans`; the
  radial value of a cone chart (`LiftedChart.coe_kConeChart`, `…r_eq_of_radial_eq`,
  `…eq_of_radial_eq`, `LiftedSingularHSStructure.exists_radial_eq`: the radial values change by
  `SO₀(1,2)`); the chart-free reading `LiftedSingularHSStructure.exists_read`;
  `LiftedChart.exists_window`; **the cone argument** `LiftedSingularHSStructure.false_of_cone` (a
  closed curve meeting a closed invariant cone which its chords trap, with the time function `Q`,
  is constant); **the projection** `LiftedSingularHSStructure.hasCCC_of_dS`.
* `bbslem:CTC` (partial): `GX.LiftedSingularHSStructure.bbslem_CTC_onlyIf_reg` (« only if »), the
  equivalence `…bbslem_CTC_iff_reg`, the « Moreover » in the regular part `…bbslem_CTC_if_reg`;
  `GX.bbslem_CTC_onlyIf_reg_of_toSingular`, `GX.IsSingularHSSurface.bbslem_CTC_reg` (paracompact
  `Σ`, DEC-253 (a)).
* **Instances** (§ 5): `GX.exists_timelike_not_hasRegCCC` (`e(𝔢(L))`, `L` time-like: no closed
  causal curve in the regular part, every `κ`), `GX.exists_misner_hasRegCCC` (`L` Misner: one,
  inside every neighbourhood of the vertex, every `κ`).

## Hypothesis checklist

| BBS | here |
|---|---|
| `Σ` a singular HS-surface (l.1067) | ✓ any lifted singular HS-structure `B` (no surface hypothesis used); for `IsSingularHSSurface.bbslem_CTC_reg`, ⚠ strengthened (DEC-253 (a): paracompact; lift existence) |
| `e(Σ)` (l.1067) | ✓ `B.kSuspStructure κ`, every `κ` (DEC-214); the paper's `κ = −1` included |
| « `e(Σ)` contains CCC » (l.1067) | ⚠ reading, SCOPE (a): a closed causal curve of `e(Σ)` (`IsClosedCurve (KLe κ)`) meeting no singular point (`HasRegCCC`) |
| « the de Sitter region of `Σ` contains CCC » (l.1068) | ✓ `B.toSingular.HasCCC` (DEC-256 (b), as in CTCVertex) |
| « trapped therein » (l.1076–1078) | ✓ `eventually_kle_future`, `eventually_kle_past`, along the curve `false_of_cone` |
| « `]0, +∞[` », « `−dt² + cos²(t) g_hyp` » (l.1080–1081) | ⚠ imprecise as printed, SCOPE (b); the time function used is `Q(u)` |
| « projected along the radial directions … keeping it causal » (l.1096–1097) | ✓ `t ↦ σ(t)`, `Γ(t) = [σ(t), r(t)]`, `isFutureCausal_dsHat_of_kle` |

## SCOPE (disclosed)

* **(a) The curves of record.** « only if » is proved for the closed causal curves of `e(Σ)`
  (FutPast's `IsCurve (KLe κ)` on `[0, 1]`, closed and not constant: CTCVertex's `IsClosedCurve`)
  meeting no point of `(B.kSuspStructure κ).sing` (neither the vertex nor a ray over `𝒮`). The
  conclusion is HSCausal's `HasCCC`, a curve of `Σ ∖ 𝒮`, which the projection of a curve through a
  ray over `s ∈ 𝒮` would leave; and at the vertex FutPast's curves only pass continuously, so the
  trapping has no clause to run on (the former reading); under the curve of record through interactions,
  `IsCurveV` (DEC-269 (c)), no closed causal curve passes through the vertex:
  `GX.BBS.InteractionClause` (`not_isClosedVCurve_vertex`, `bbslem_CTC_onlyIf_vertex`); for `M`'s curves the
  open half is scaffold `InteractionClauseOpen`. The curves through the singular set:
  `GX.BBS.CTCSingular` (the rays over `𝒮`) and `GX.BBS.VertexOwnFutures` (the rays and the vertex).
* **(b) The metric of l.1080–1081.** In AdS the future of `p̄` is `ℍ⁺ × ]0, π[` with
  `−dt² + sin²(t) g_hyp`, `t` the proper time from `p̄`; the printed `]0, +∞[` and `cos²(t)`
  (which vanishes at `t = π/2`) are imprecise. Only the time function is used: here `Q(u)`, i.e.
  `x₀ = cos t` at `κ = −1` (and `x₀` itself for `κ < 0`, `fst_le_of_kle_neg`), with no metric (the
  κ-layer carries charts, not a metric). Near the diagonal suffices, and is what the curves need.
* **(c) Not here.** The length statement of the « Moreover » (`GX.BBS.CTCOwn`, `κ = −1`, `Σ` a lifted
  singular HS-surface); the
  isometry `e(ℍ⁺) ≅ ℍ⁺ × ]0, π[` itself (only its causal consequences are proved).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Minkowski algebra -/

section Mink

/-- The space part of a future causal vector is bounded by its time part. -/
theorem norm_snd_le_of_isFutureCausal {x : 𝕄} (hx : Causal.Flat.IsFutureCausal x) :
    ‖x.2‖ ≤ x.1 := by
  have h := (Causal.Flat.minkQ_le_zero_iff).1 hx.2
  nlinarith [norm_nonneg x.2, hx.1]

/-- Two future causal vectors pair non-positively. -/
theorem minkB_nonpos_of_isFutureCausal {x y : 𝕄} (hx : Causal.Flat.IsFutureCausal x)
    (hy : Causal.Flat.IsFutureCausal y) : Causal.Flat.minkB x y ≤ 0 := by
  have h1 := norm_snd_le_of_isFutureCausal hx
  have h2 := norm_snd_le_of_isFutureCausal hy
  have h3 := real_inner_le_norm x.2 y.2
  unfold Causal.Flat.minkB
  nlinarith [norm_nonneg x.2, norm_nonneg y.2]

/-- The closed future cone is closed under addition. -/
theorem isFutureCausal_add {x y : 𝕄} (hx : Causal.Flat.IsFutureCausal x)
    (hy : Causal.Flat.IsFutureCausal y) : Causal.Flat.IsFutureCausal (x + y) := by
  refine ⟨by simp only [Prod.fst_add]; linarith [hx.1, hy.1], ?_⟩
  rw [Causal.Flat.minkQ_add]
  linarith [minkB_nonpos_of_isFutureCausal hx hy, hx.2, hy.2]

/-- A future time-like `x` pairs negatively with every nonzero future causal `z`. -/
theorem eq_zero_of_minkB_nonneg {x z : 𝕄} (hx : Causal.Flat.IsFutureTimelike x)
    (hz : Causal.Flat.IsFutureCausal z) (h : 0 ≤ Causal.Flat.minkB x z) : z = 0 := by
  have hxq := (Causal.Flat.minkQ_lt_zero_iff).1 hx.2
  have hx' : ‖x.2‖ < x.1 := by nlinarith [norm_nonneg x.2, hx.1]
  have h2 := norm_snd_le_of_isFutureCausal hz
  have h3 := real_inner_le_norm x.2 z.2
  unfold Causal.Flat.minkB at h
  have hz1 : z.1 ≤ 0 := by
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg x.2, norm_nonneg z.2]
  exact Causal.Flat.eq_zero_of_fst_eq_zero (le_antisymm hz1 hz.1) hz.2

/-- **Equality on a hyperboloid**: two future causal vectors with `Q x = Q y = q` and
`⟨x, y⟩ ≥ q` (`x − y` causal) are equal when `q < 0`; when `q = 0` they lie on one null ray, and
`y` is outwards if `y₀ ≥ x₀`. -/
theorem eq_smul_of_minkQ_eq {x y : 𝕄} (hx : Causal.Flat.IsFutureCausal x)
    (hy : Causal.Flat.IsFutureCausal y) (hx0 : x ≠ 0)
    (hq : Causal.Flat.minkQ y = Causal.Flat.minkQ x)
    (hB : Causal.Flat.minkQ x ≤ Causal.Flat.minkB x y)
    (ht : Causal.Flat.minkQ x = 0 → x.1 ≤ y.1) : ∃ c : ℝ, 1 ≤ c ∧ y = c • x := by
  rcases hx.2.lt_or_eq with hneg | hzero
  · -- time-like: `x = y`
    refine ⟨1, le_rfl, ?_⟩
    have hxt : Causal.Flat.IsFutureTimelike x := ⟨lt_of_le_of_ne hx.1 fun h0 =>
      (Causal.Flat.minkQ_nonneg_of_fst_eq_zero h0.symm).not_gt hneg, hneg⟩
    have hyt : Causal.Flat.IsFutureTimelike y := ⟨lt_of_le_of_ne hy.1 fun h0 =>
      (Causal.Flat.minkQ_nonneg_of_fst_eq_zero h0.symm).not_gt (hq ▸ hneg), hq ▸ hneg⟩
    rcases le_total 0 (x - y).1 with hz | hz
    · have hzc : Causal.Flat.IsFutureCausal (x - y) := by
        refine ⟨hz, ?_⟩
        rw [Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_sub_left, Causal.Flat.minkB_sub_right,
          Causal.Flat.minkB_sub_right, ← Causal.Flat.minkQ_eq_minkB,
          ← Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_comm y x]
        linarith
      have h0 : 0 ≤ Causal.Flat.minkB y (x - y) := by
        rw [Causal.Flat.minkB_sub_right, ← Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_comm]
        linarith
      have := eq_zero_of_minkB_nonneg hyt hzc h0
      rw [one_smul]; exact (sub_eq_zero.1 this).symm
    · have hzc : Causal.Flat.IsFutureCausal (y - x) := by
        refine ⟨by simp only [Prod.fst_sub] at hz ⊢; linarith, ?_⟩
        rw [Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_sub_left, Causal.Flat.minkB_sub_right,
          Causal.Flat.minkB_sub_right, ← Causal.Flat.minkQ_eq_minkB,
          ← Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_comm y x]
        linarith
      have h0 : 0 ≤ Causal.Flat.minkB x (y - x) := by
        rw [Causal.Flat.minkB_sub_right, ← Causal.Flat.minkQ_eq_minkB]
        linarith
      have := eq_zero_of_minkB_nonneg hxt hzc h0
      rw [one_smul]; exact sub_eq_zero.1 this
  · -- null: one ray
    have hq0 : Causal.Flat.minkQ y = 0 := hq.trans hzero
    have hB0 : Causal.Flat.minkB x y = 0 :=
      le_antisymm (minkB_nonpos_of_isFutureCausal hx hy) (hzero ▸ hB)
    have hnx : ‖x.2‖ = x.1 := by
      have : ‖x.2‖ ^ 2 = x.1 ^ 2 := by
        have := hzero; unfold Causal.Flat.minkQ at this; linarith
      exact (sq_eq_sq₀ (norm_nonneg _) hx.1).1 this
    have hny : ‖y.2‖ = y.1 := by
      have : ‖y.2‖ ^ 2 = y.1 ^ 2 := by
        have := hq0; unfold Causal.Flat.minkQ at this; linarith
      exact (sq_eq_sq₀ (norm_nonneg _) hy.1).1 this
    have hx1 : 0 < x.1 := lt_of_le_of_ne hx.1 fun h0 =>
      hx0 (Causal.Flat.eq_zero_of_fst_eq_zero h0.symm hx.2)
    have hin : inner ℝ x.2 y.2 = ‖x.2‖ * ‖y.2‖ := by
      unfold Causal.Flat.minkB at hB0; rw [hnx, hny]; linarith
    have hpar := (inner_eq_norm_mul_iff_real).1 hin
    refine ⟨y.1 / x.1, ?_, ?_⟩
    · rw [le_div_iff₀ hx1, one_mul]; exact ht hzero
    · refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst, smul_eq_mul]; field_simp
      · simp only [Prod.smul_snd]
        rw [hnx, hny] at hpar
        rw [div_eq_inv_mul, mul_smul, hpar, smul_smul, inv_mul_cancel₀ hx1.ne', one_smul]

/-- **The hyperboloid lemma**: on `{Q = 1}`, if `α s₂ − β s₁` is future causal for some
`α, β > 0`, so is `s₂ − s₁`. -/
theorem isFutureCausal_sub_of_smul_sub {s₁ s₂ : 𝕄} (h₁ : Causal.Flat.minkQ s₁ = 1)
    (h₂ : Causal.Flat.minkQ s₂ = 1) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : Causal.Flat.IsFutureCausal (α • s₂ - β • s₁)) :
    Causal.Flat.IsFutureCausal (s₂ - s₁) := by
  set B := Causal.Flat.minkB s₁ s₂ with hBdef
  have e1 : Causal.Flat.minkB s₁ s₁ = 1 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact h₁
  have e2 : Causal.Flat.minkB s₂ s₂ = 1 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact h₂
  have e21 : Causal.Flat.minkB s₂ s₁ = B := Causal.Flat.minkB_comm _ _
  have hQw : Causal.Flat.minkQ (α • s₂ - β • s₁) = α ^ 2 + β ^ 2 - 2 * α * β * B := by
    simp only [Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_sub_left,
      Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right,
      e1, e2, e21]
    ring
  have hB1 : 1 ≤ B := by
    have := h.2; rw [hQw] at this
    nlinarith [sq_nonneg (α - β), mul_pos hα hβ]
  have hQv : Causal.Flat.minkQ (s₂ - s₁) = 2 - 2 * B := by
    simp only [Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_sub_left,
      Causal.Flat.minkB_sub_right, e1, e2, e21]
    ring
  refine ⟨?_, by rw [hQv]; linarith⟩
  by_contra hneg
  push Not at hneg
  have hv : Causal.Flat.IsFutureCausal (-(s₂ - s₁)) :=
    ⟨by simp only [Prod.fst_neg]; linarith, by rw [Causal.Flat.minkQ_neg, hQv]; linarith⟩
  have hp := minkB_nonpos_of_isFutureCausal h hv
  have hBp : Causal.Flat.minkB (α • s₂ - β • s₁) (-(s₂ - s₁)) = (α + β) * (B - 1) := by
    simp only [Causal.Flat.minkB_neg_right, Causal.Flat.minkB_sub_left,
      Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_left, e1, e2, e21]
    ring
  rw [hBp] at hp
  have hB : B = 1 := by nlinarith
  have hab : α = β := by
    have := h.2; rw [hQw, hB] at this; nlinarith [sq_nonneg (α - β)]
  have := h.1
  simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, hab] at this hneg
  nlinarith


end Mink

/-! ## 2. The chord lemmas of `Ξ_κ` -/

section Chord

theorem kle_polar_le {κ : ℝ} {a b : KAmb 2} (ha : a ∈ kModel κ 2) (hb : b ∈ kModel κ 2)
    (h : KLe κ a b) :
    (κ < 0 → kPolar κ a b ≤ 1) ∧ (0 < κ → 1 ≤ kPolar κ a b) := by
  have hm := h.2.1
  have hf := kForm_sub_smul ha hb
  have hP := h.1
  refine ⟨fun hκ => ?_, fun hκ => ?_⟩
  · have e := kappa_mul_kMetric hκ.ne (b - kPolar κ a b • a)
    rw [hf] at e
    have : 0 ≤ κ * kMetric κ (b - kPolar κ a b • a) := mul_nonneg_of_nonpos_of_nonpos hκ.le hm
    nlinarith
  · have e := kappa_mul_kMetric hκ.ne' (b - kPolar κ a b • a)
    rw [hf] at e
    have : κ * kMetric κ (b - kPolar κ a b • a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.le hm
    nlinarith

theorem kTime_sub_smul_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) (c : ℝ) (a b : KAmb 2) :
    kTime κ a (b - c • a) = a.1 * b.2.1 - b.1 * a.2.1 := by
  simp only [kTime, if_pos hκ, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

theorem kTime_of_pos {κ : ℝ} (hκ : 0 < κ) (a v : KAmb 2) : kTime κ a v = v.2.1 := by
  simp only [kTime, if_neg (not_le.2 hκ)]

/-- **The certificate for `κ ≤ 0`**: `a₀ b_w − b₀ a_w` is future causal when `a₀ b₀ ≥ 0`. -/
theorem isFutureCausal_cert_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) {a b : KAmb 2} (ha : a ∈ kE κ 2)
    (hb : b ∈ kE κ 2) (h : KLe κ a b) (hab : 0 ≤ a.1 * b.1) :
    Causal.Flat.IsFutureCausal (a.1 • b.2 - b.1 • a.2) := by
  have ht := h.2.2
  rw [kTime_sub_smul_of_nonpos hκ] at ht
  refine ⟨by simpa [Prod.fst_sub, Prod.smul_fst] using ht, ?_⟩
  rcases hκ.lt_or_eq with hκ | rfl
  · have hP := (kle_polar_le ha.1 hb.1 h).1 hκ
    have ea : kForm κ a = 1 := ha.1
    have eb : kForm κ b = 1 := hb.1
    simp only [kForm] at ea eb
    have hid : κ * Causal.Flat.minkQ (a.1 • b.2 - b.1 • a.2) =
        a.1 ^ 2 + b.1 ^ 2 - 2 * a.1 * b.1 * kPolar κ a b := by
      simp only [kPolar, Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_sub_left,
        Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_left,
        Causal.Flat.minkB_smul_right] at ea eb ⊢
      rw [Causal.Flat.minkB_comm b.2 a.2]
      linear_combination a.1 ^ 2 * eb + b.1 ^ 2 * ea
    have : 0 ≤ κ * Causal.Flat.minkQ (a.1 • b.2 - b.1 • a.2) := by
      rw [hid]; nlinarith [sq_nonneg (a.1 - b.1)]
    by_contra hc
    push Not at hc
    nlinarith
  · have ha1 : a.1 = 1 := mem_kE_zero_iff.1 ha
    have hb1 : b.1 = 1 := mem_kE_zero_iff.1 hb
    have hm := h.2.1
    have hP : kPolar 0 a b = 1 := by simp [kPolar, ha1, hb1]
    rw [hP, one_smul] at hm
    simpa [kMetric, ha1, hb1, Prod.snd_sub] using hm

/-- **The certificate for `κ > 0`**: the space part of the tangent vector is future causal. -/
theorem isFutureCausal_cert_of_pos {κ : ℝ} (hκ : 0 < κ) {a b : KAmb 2} (h : KLe κ a b) :
    Causal.Flat.IsFutureCausal (b.2 - kPolar κ a b • a.2) := by
  have hm := h.2.1
  have ht := h.2.2
  rw [kTime_of_pos hκ] at ht
  refine ⟨by simpa [Prod.snd_sub, Prod.smul_snd] using ht, ?_⟩
  simp only [kMetric, Prod.snd_sub, Prod.smul_snd] at hm
  have : 0 ≤ (b - kPolar κ a b • a).1 ^ 2 / κ := div_nonneg (sq_nonneg _) hκ.le
  linarith

theorem kStraight_fst (κ : ℝ) (u : 𝕄) :
    (kStraight κ u).1 = kStrX (κ * Causal.Flat.minkQ u) := rfl

/-- The hyperboloid points of a future causal `α u₂ − β u₁` over the de Sitter region. -/
theorem isFutureCausal_dsHat_of_smul_sub {u₁ u₂ : 𝕄} (h₁ : 0 < Causal.Flat.minkQ u₁)
    (h₂ : 0 < Causal.Flat.minkQ u₂) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : Causal.Flat.IsFutureCausal (α • u₂ - β • u₁)) :
    Causal.Flat.IsFutureCausal ((√(Causal.Flat.minkQ u₂))⁻¹ • u₂ -
      (√(Causal.Flat.minkQ u₁))⁻¹ • u₁) := by
  have r₁ := Real.sqrt_pos.2 h₁
  have r₂ := Real.sqrt_pos.2 h₂
  have hq : ∀ {u : 𝕄}, 0 < Causal.Flat.minkQ u →
      Causal.Flat.minkQ ((√(Causal.Flat.minkQ u))⁻¹ • u) = 1 := fun {u} hu => by
    rw [Causal.Flat.minkQ_smul, inv_pow, Real.sq_sqrt hu.le, inv_mul_cancel₀ hu.ne']
  refine isFutureCausal_sub_of_smul_sub (hq h₁) (hq h₂) (mul_pos hα r₂) (mul_pos hβ r₁) ?_
  rw [smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ r₂.ne', mul_assoc,
    mul_inv_cancel₀ r₁.ne', mul_one, mul_one]
  exact h

theorem isFutureCausal_dsHat_of_kle {κ : ℝ} {u₁ u₂ : 𝕄} (h₁ : 0 < Causal.Flat.minkQ u₁)
    (h₂ : 0 < Causal.Flat.minkQ u₂) (h : KLe κ (kStraight κ u₁) (kStraight κ u₂)) :
    Causal.Flat.IsFutureCausal ((√(Causal.Flat.minkQ u₂))⁻¹ • u₂ -
      (√(Causal.Flat.minkQ u₁))⁻¹ • u₁) := by
  have ha := kStraight_mem_kE κ u₁
  have hb := kStraight_mem_kE κ u₂
  rcases le_or_gt κ 0 with hκ | hκ
  · have hy₁ : κ * Causal.Flat.minkQ u₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hκ h₁.le
    have hy₂ : κ * Causal.Flat.minkQ u₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hκ h₂.le
    have hX₁ : 0 < (kStraight κ u₁).1 := by
      rw [kStraight_fst, kStrX_of_nonpos hy₁]; exact Real.sqrt_pos.2 (by linarith)
    have hX₂ : 0 < (kStraight κ u₂).1 := by
      rw [kStraight_fst, kStrX_of_nonpos hy₂]; exact Real.sqrt_pos.2 (by linarith)
    have hc := isFutureCausal_cert_of_nonpos hκ ha hb h (mul_pos hX₁ hX₂).le
    rw [kStraight_snd, kStraight_snd, kStrM_of_nonpos hy₁, kStrM_of_nonpos hy₂, one_smul,
      one_smul] at hc
    exact isFutureCausal_dsHat_of_smul_sub h₁ h₂ hX₁ hX₂ hc
  · have hc := isFutureCausal_cert_of_pos hκ h
    have hP := (kle_polar_le ha.1 hb.1 h).2 hκ
    rw [kStraight_snd, kStraight_snd, smul_smul] at hc
    exact isFutureCausal_dsHat_of_smul_sub h₁ h₂ (kStrM_pos _)
      (mul_pos (by linarith) (kStrM_pos _)) hc

theorem kForm_smul_ctc (κ c : ℝ) (p : KAmb 2) : kForm κ (c • p) = c ^ 2 * kForm κ p := by
  simp only [kForm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Causal.Flat.minkQ_smul]; ring

theorem eq_of_kle_smul {κ : ℝ} {u : 𝕄} (hu : 0 < Causal.Flat.minkQ u) {c : ℝ} (hc : 0 < c)
    (h : KLe κ (kStraight κ u) (kStraight κ (c • u))) : c = 1 := by
  have ha := kStraight_mem_kE κ u
  have hb := kStraight_mem_kE κ (c • u)
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
  have hQc : Causal.Flat.minkQ (c • u) = c ^ 2 * Causal.Flat.minkQ u := Causal.Flat.minkQ_smul _ _
  -- a future causal multiple of the space-like `u` is `0`
  have hzero : ∀ {k : ℝ}, Causal.Flat.IsFutureCausal (k • u) → k = 0 := fun {k} hk => by
    have := hk.2; rw [Causal.Flat.minkQ_smul] at this
    have : k ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg k]) (sq_nonneg k)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · have hy₁ : κ * Causal.Flat.minkQ u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hκ.le hu.le
    have hy₂ : κ * Causal.Flat.minkQ (c • u) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hκ.le (by rw [hQc]; positivity)
    have hX₁ : 0 < (kStraight κ u).1 := by
      rw [kStraight_fst, kStrX_of_nonpos hy₁]; exact Real.sqrt_pos.2 (by linarith)
    have hX₂ : 0 < (kStraight κ (c • u)).1 := by
      rw [kStraight_fst, kStrX_of_nonpos hy₂]; exact Real.sqrt_pos.2 (by linarith)
    have hcert := isFutureCausal_cert_of_nonpos hκ.le ha hb h (mul_pos hX₁ hX₂).le
    rw [kStraight_snd, kStraight_snd, kStrM_of_nonpos hy₁, kStrM_of_nonpos hy₂, one_smul,
      one_smul, smul_smul, ← sub_smul] at hcert
    have hk := hzero hcert
    rw [kStraight_fst, kStraight_fst, kStrX_of_nonpos hy₁, kStrX_of_nonpos hy₂, hQc] at hk
    have e : √(1 - κ * Causal.Flat.minkQ u) * c = √(1 - κ * (c ^ 2 * Causal.Flat.minkQ u)) := by
      linarith
    have e2 := congrArg (· ^ 2) e
    simp only [mul_pow, Real.sq_sqrt (show (0:ℝ) ≤ 1 - κ * Causal.Flat.minkQ u by linarith),
      Real.sq_sqrt (show (0:ℝ) ≤ 1 - κ * (c ^ 2 * Causal.Flat.minkQ u) by nlinarith)] at e2
    have : c ^ 2 = 1 := by linarith
    nlinarith
  · have hcert := isFutureCausal_cert_of_nonpos le_rfl ha hb h (by
      rw [kStraight_fst, kStraight_fst]; simp [kStrX_of_nonpos])
    simp only [kStraight_fst, kStraight_snd, zero_mul, kStrX_of_nonpos le_rfl,
      kStrM_of_nonpos le_rfl, sub_zero, Real.sqrt_one, one_smul] at hcert
    rw [show c • u - u = (c - 1) • u by rw [sub_smul, one_smul]] at hcert
    have := hzero hcert
    linarith
  · have hcert := isFutureCausal_cert_of_pos hκ h
    rw [kStraight_snd, kStraight_snd, smul_smul, smul_smul, ← sub_smul] at hcert
    have hk := hzero hcert
    set a := kStraight κ u
    set b := kStraight κ (c • u)
    set P := kPolar κ a b
    have ht2 : (b - P • a).2 = 0 := by
      simp only [Prod.snd_sub, Prod.smul_snd, b, a, kStraight_snd, smul_smul, ← sub_smul, hk,
        zero_smul]
    have hm : kMetric κ (b - P • a) ≤ 0 := h.2.1
    simp only [kMetric, ht2, Causal.Flat.minkQ_zero, add_zero] at hm
    have ht1 : (b - P • a).1 = 0 := by
      have : (b - P • a).1 ^ 2 / κ = 0 :=
        le_antisymm hm (div_nonneg (sq_nonneg _) hκ.le)
      rw [div_eq_zero_iff] at this
      rcases this with h0 | h0
      · exact pow_eq_zero_iff two_ne_zero |>.1 h0
      · exact absurd h0 hκ.ne'
    have hbP : b = P • a := sub_eq_zero.1 (Prod.ext ht1 ht2)
    have hP1 : P = 1 := by
      have e := congrArg (kForm κ) hbP
      rw [kForm_smul_ctc, show kForm κ b = 1 from hb.1, show kForm κ a = 1 from ha.1] at e
      have := (kle_polar_le ha.1 hb.1 h).2 hκ
      nlinarith
    rw [hP1, one_smul] at hbP
    have := congrArg kStraightInv hbP
    rw [kStraightInv_kStraight, kStraightInv_kStraight] at this
    have h1 : (c - 1) • u = 0 := by rw [sub_smul, one_smul, this, sub_self]
    rcases smul_eq_zero.1 h1 with h1 | h1
    · linarith
    · exact absurd h1 hu0


theorem kStrX_strictAnti : StrictAnti kStrX := by
  intro y₁ y₂ h
  rcases le_or_gt y₂ 0 with h2 | h2
  · rw [kStrX_of_nonpos h2, kStrX_of_nonpos (h.le.trans h2)]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  · rcases le_or_gt y₁ 0 with h1 | h1
    · rw [kStrX_of_nonpos h1]
      have : kStrX y₂ < 1 := (GammaLinkCircle.DevData.kStrX_lt_one_iff y₂).2 h2
      have : 1 ≤ √(1 - y₁) := Real.le_sqrt_of_sq_le (by linarith)
      linarith
    · rw [kStrX_of_pos h1, kStrX_of_pos h2, div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith

theorem isFutureCausal_smul_nonneg {v : 𝕄} (hv : Causal.Flat.IsFutureCausal v) {c : ℝ}
    (hc : 0 ≤ c) : Causal.Flat.IsFutureCausal (c • v) := by
  rcases hc.lt_or_eq with hc | rfl
  · exact isFutureCausal_smul_of_pos hv hc
  · simp [Causal.Flat.IsFutureCausal, Causal.Flat.minkQ]

theorem isFutureCausal_of_smul {v : 𝕄} {c : ℝ} (hc : 0 < c)
    (h : Causal.Flat.IsFutureCausal (c • v)) : Causal.Flat.IsFutureCausal v := by
  have := isFutureCausal_smul_of_pos h (inv_pos.2 hc)
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this

theorem IsFutureTimelike.isFutureCausal' {v : 𝕄} (h : Causal.Flat.IsFutureTimelike v) :
    Causal.Flat.IsFutureCausal v := ⟨h.1.le, h.2.le⟩

/-- **The time function for `κ < 0`** (the polar `x₀` with `p₀` does not increase). -/
theorem fst_le_of_kle_neg {κ : ℝ} (hκ : κ < 0) {a b : KAmb 2} (ha : a ∈ kE κ 2)
    (hb : b ∈ kE κ 2) (h : KLe κ a b) (hfa : Causal.Flat.IsFutureCausal a.2)
    (hfb : Causal.Flat.IsFutureCausal b.2)
    (hs : (0 ≤ a.1 ∧ 0 ≤ b.1) ∨ (0 < a.2.1 ∧ 0 < b.2.1)) : b.1 ≤ a.1 := by
  have hP := (kle_polar_le ha.1 hb.1 h).1 hκ
  have ea : kForm κ a = 1 := ha.1
  have eb : kForm κ b = 1 := hb.1
  simp only [kForm] at ea eb
  have hpa : κ * Causal.Flat.minkB (a.1 • b.2 - b.1 • a.2) a.2 = a.1 * kPolar κ a b - b.1 := by
    simp only [kPolar, Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_sub_left,
      Causal.Flat.minkB_smul_left] at ea ⊢
    rw [Causal.Flat.minkB_comm b.2 a.2]
    linear_combination (-b.1) * ea
  have hpb : κ * Causal.Flat.minkB (a.1 • b.2 - b.1 • a.2) b.2 = a.1 - b.1 * kPolar κ a b := by
    simp only [kPolar, Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_sub_left,
      Causal.Flat.minkB_smul_left] at eb ⊢
    linear_combination a.1 * eb
  have ht := h.2.2
  rw [kTime_sub_smul_of_nonpos hκ.le] at ht
  by_cases hab : 0 ≤ a.1 * b.1
  · have hw := isFutureCausal_cert_of_nonpos hκ.le ha hb h hab
    rcases le_total 0 a.1 with ha0 | ha0
    · have h1 := minkB_nonpos_of_isFutureCausal hw hfa
      have : 0 ≤ a.1 * kPolar κ a b - b.1 := by rw [← hpa]; nlinarith
      nlinarith
    · have h1 := minkB_nonpos_of_isFutureCausal hw hfb
      have : 0 ≤ a.1 - b.1 * kPolar κ a b := by rw [← hpb]; nlinarith
      have hb0 : b.1 ≤ 0 := by
        rcases ha0.lt_or_eq with ha0 | ha0
        · by_contra hc; push Not at hc; nlinarith
        · by_contra hc
          push Not at hc
          rw [ha0] at ht
          have hat : a.2.1 = 0 := le_antisymm (by nlinarith) hfa.1
          have h0 := Causal.Flat.eq_zero_of_fst_eq_zero hat hfa.2
          rw [h0, Causal.Flat.minkQ_zero, ha0] at ea
          norm_num at ea
      nlinarith
  · push Not at hab
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · nlinarith
    · rcases lt_or_gt_of_ne (show a.1 ≠ 0 by rintro h0; rw [h0] at hab; simp at hab) with h0 | h0
      · have : 0 < b.1 := by by_contra hc; push Not at hc; nlinarith
        nlinarith
      · have : b.1 < 0 := by by_contra hc; push Not at hc; nlinarith
        linarith

/-- **Equality case**: two future causal `u₁ ≠ 0`, `u₂` with `Q(u₁) = Q(u₂)` and `KLe` lie on one
ray, `u₂ = c u₁`, `c ≥ 1`. -/
theorem eq_smul_of_kle {κ : ℝ} {u₁ u₂ : 𝕄} (h₁ : Causal.Flat.IsFutureCausal u₁)
    (h₂ : Causal.Flat.IsFutureCausal u₂) (h0 : u₁ ≠ 0)
    (hq : Causal.Flat.minkQ u₂ = Causal.Flat.minkQ u₁)
    (h : KLe κ (kStraight κ u₁) (kStraight κ u₂)) : ∃ c : ℝ, 1 ≤ c ∧ u₂ = c • u₁ := by
  have ha := kStraight_mem_kE κ u₁
  have hb := kStraight_mem_kE κ u₂
  set q := Causal.Flat.minkQ u₁ with hqdef
  set X := kStrX (κ * q)
  set M := kStrM (κ * q)
  have hXM : X ^ 2 + M ^ 2 * (κ * q) = 1 := kStrX_sq_add _
  have e₁ : kStraight κ u₁ = (X, M • u₁) := rfl
  have e₂ : kStraight κ u₂ = (X, M • u₂) := by
    show (kStrX (κ * Causal.Flat.minkQ u₂), kStrM (κ * Causal.Flat.minkQ u₂) • u₂) = _
    rw [hq]
  set B := Causal.Flat.minkB u₁ u₂
  have hPol : kPolar κ (kStraight κ u₁) (kStraight κ u₂) = X ^ 2 + κ * M ^ 2 * B := by
    rw [e₁, e₂]
    simp only [kPolar, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right]
    ring
  have hM := kStrM_pos (κ * q)
  have hBq : q ≤ B := by
    rcases lt_trichotomy κ 0 with hκ | rfl | hκ
    · have := (kle_polar_le ha.1 hb.1 h).1 hκ
      rw [hPol] at this
      have hk : κ * M ^ 2 < 0 := mul_neg_of_neg_of_pos hκ (pow_pos hM 2)
      nlinarith
    · have hX : X = 1 := by simp [X, kStrX_of_nonpos]
      have hM1 : M = 1 := by simp [M, kStrM_of_nonpos]
      have hm := h.2.1
      rw [hPol, hX, hM1] at hm
      rw [e₁, e₂, hX, hM1] at hm
      simp only [kMetric, div_zero, zero_add, one_pow, mul_one, zero_mul, add_zero, one_smul,
        Prod.snd_sub] at hm
      rw [Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_sub_left, Causal.Flat.minkB_sub_right,
        Causal.Flat.minkB_sub_right, ← Causal.Flat.minkQ_eq_minkB,
        ← Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_comm u₂ u₁, hq] at hm
      linarith
    · have := (kle_polar_le ha.1 hb.1 h).2 hκ
      rw [hPol] at this
      have hk : 0 < κ * M ^ 2 := mul_pos hκ (pow_pos hM 2)
      nlinarith
  refine eq_smul_of_minkQ_eq h₁ h₂ h0 hq hBq fun hq0 => ?_
  have hB0 : B = 0 := le_antisymm (minkB_nonpos_of_isFutureCausal h₁ h₂) (hq0 ▸ hBq)
  have hq0' : q = 0 := hq0
  have hX : X = 1 := by
    simp only [X, hq0', mul_zero, kStrX_of_nonpos le_rfl, sub_zero, Real.sqrt_one]
  have hM1 : M = 1 := by simp only [M, hq0', mul_zero, kStrM_of_nonpos le_rfl]
  have hP1 : kPolar κ (kStraight κ u₁) (kStraight κ u₂) = 1 := by rw [hPol, hX, hB0]; ring
  have ht := h.2.2
  rw [hP1, e₁, e₂, hX, hM1, one_smul, one_smul, one_smul] at ht
  unfold kTime at ht
  split_ifs at ht
  · simp only [Prod.snd_sub, Prod.fst_sub, sub_self, zero_mul, sub_zero, one_mul] at ht
    linarith
  · simp only [Prod.snd_sub, Prod.fst_sub] at ht
    linarith

/-- **Trapping and the time function, pointwise.** -/
theorem kle_future_core {κ : ℝ} {u₁ u₂ : 𝕄} (h₁ : Causal.Flat.IsFutureCausal u₁) (h0 : u₁ ≠ 0)
    (h : KLe κ (kStraight κ u₁) (kStraight κ u₂))
    (hn : κ < 0 → (Causal.Flat.IsFutureTimelike u₁ ∧ Causal.Flat.IsFutureTimelike u₂) ∨
      (0 < kStrX (κ * Causal.Flat.minkQ u₁) ∧ 0 < kStrX (κ * Causal.Flat.minkQ u₂))) :
    Causal.Flat.IsFutureCausal u₂ ∧ Causal.Flat.minkQ u₂ ≤ Causal.Flat.minkQ u₁ ∧
      (Causal.Flat.minkQ u₂ = Causal.Flat.minkQ u₁ → ∃ c : ℝ, 1 ≤ c ∧ u₂ = c • u₁) := by
  have ha := kStraight_mem_kE κ u₁
  have hb := kStraight_mem_kE κ u₂
  have hfa : Causal.Flat.IsFutureCausal (kStraight κ u₁).2 :=
    isFutureCausal_smul_of_pos h₁ (kStrM_pos _)
  suffices hf : Causal.Flat.IsFutureCausal u₂ ∧ Causal.Flat.minkQ u₂ ≤ Causal.Flat.minkQ u₁ from
    ⟨hf.1, hf.2, fun hq => eq_smul_of_kle h₁ hf.1 h0 hq h⟩
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · -- `κ < 0`
    have trap : Causal.Flat.IsFutureCausal u₂ := by
      rcases hn hκ with ⟨-, h2⟩ | ⟨hX₁, hX₂⟩
      · exact ⟨h2.1.le, h2.2.le⟩
      · have hw := isFutureCausal_cert_of_nonpos hκ.le ha hb h (mul_pos hX₁ hX₂).le
        have hs : Causal.Flat.IsFutureCausal ((kStraight κ u₁).1 • (kStraight κ u₂).2) := by
          have := isFutureCausal_add hw (isFutureCausal_smul_of_pos hfa hX₂)
          simp only [kStraight_fst] at this hw ⊢
          rwa [sub_add_cancel] at this
        exact isFutureCausal_of_smul (kStrM_pos _) (isFutureCausal_of_smul hX₁ hs)
    refine ⟨trap, ?_⟩
    have hfb : Causal.Flat.IsFutureCausal (kStraight κ u₂).2 :=
      isFutureCausal_smul_of_pos trap (kStrM_pos _)
    have hs : (0 ≤ (kStraight κ u₁).1 ∧ 0 ≤ (kStraight κ u₂).1) ∨
        (0 < (kStraight κ u₁).2.1 ∧ 0 < (kStraight κ u₂).2.1) := by
      rcases hn hκ with ⟨h1, h2⟩ | ⟨hX₁, hX₂⟩
      · right
        simp only [kStraight_snd, Prod.smul_fst, smul_eq_mul]
        exact ⟨mul_pos (kStrM_pos _) h1.1, mul_pos (kStrM_pos _) h2.1⟩
      · exact Or.inl ⟨hX₁.le, hX₂.le⟩
    have hle := fst_le_of_kle_neg hκ ha hb h hfa hfb hs
    rw [kStraight_fst, kStraight_fst] at hle
    by_contra hc
    push Not at hc
    have := kStrX_strictAnti (show κ * Causal.Flat.minkQ u₂ < κ * Causal.Flat.minkQ u₁ by
      nlinarith)
    linarith
  · -- `κ = 0`
    have hw := isFutureCausal_cert_of_nonpos le_rfl ha hb h (by
      rw [kStraight_fst, kStraight_fst]; simp [kStrX_of_nonpos])
    simp only [kStraight_fst, kStraight_snd, zero_mul, kStrX_of_nonpos le_rfl,
      kStrM_of_nonpos le_rfl, sub_zero, Real.sqrt_one, one_smul] at hw
    have e : u₂ = (u₂ - u₁) + u₁ := by abel
    refine ⟨e ▸ isFutureCausal_add hw h₁, ?_⟩
    rw [e, Causal.Flat.minkQ_add]
    have := minkB_nonpos_of_isFutureCausal hw h₁
    linarith [hw.2]
  · -- `κ > 0`
    have hP := (kle_polar_le ha.1 hb.1 h).2 hκ
    have hw := isFutureCausal_cert_of_pos hκ h
    have hb2 : Causal.Flat.IsFutureCausal (kStraight κ u₂).2 := by
      have := isFutureCausal_add hw (isFutureCausal_smul_of_pos hfa (by linarith : (0:ℝ) < _))
      rwa [sub_add_cancel] at this
    have trap : Causal.Flat.IsFutureCausal u₂ := isFutureCausal_of_smul (kStrM_pos _) hb2
    refine ⟨trap, ?_⟩
    -- the time function `x₀` does not decrease
    have htan := kPolar_tangent ha.1 (kStraight κ u₂)
    set a := kStraight κ u₁
    set b := kStraight κ u₂
    set P := kPolar κ a b
    have hy₁ : κ * Causal.Flat.minkQ u₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.le h₁.2
    have hX₁ : 1 ≤ a.1 := by
      show 1 ≤ kStrX _
      rw [kStrX_of_nonpos hy₁]; exact Real.le_sqrt_of_sq_le (by linarith)
    have hBt := minkB_nonpos_of_isFutureCausal hfa hw
    simp only [kPolar, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at htan
    have ht0 : 0 ≤ b.1 - P * a.1 := by
      have : a.1 * (b.1 - P * a.1) = -(κ * Causal.Flat.minkB a.2 (b.2 - P • a.2)) := by
        linarith
      have h2 : 0 ≤ a.1 * (b.1 - P * a.1) := by rw [this]; nlinarith
      by_contra hc
      push Not at hc
      nlinarith
    have hle : a.1 ≤ b.1 := by nlinarith
    by_contra hc
    push Not at hc
    have := kStrX_strictAnti (show κ * Causal.Flat.minkQ u₁ < κ * Causal.Flat.minkQ u₂ by
      nlinarith)
    exact absurd hle (not_le.2 this)


theorem eventually_kle_future {κ : ℝ} {v : 𝕄} (hv : Causal.Flat.IsFutureCausal v) (hv0 : v ≠ 0) :
    ∀ᶠ p in 𝓝 (v, v), Causal.Flat.IsFutureCausal p.1 →
      KLe κ (kStraight κ p.1) (kStraight κ p.2) →
        Causal.Flat.IsFutureCausal p.2 ∧ Causal.Flat.minkQ p.2 ≤ Causal.Flat.minkQ p.1 ∧
          (Causal.Flat.minkQ p.2 = Causal.Flat.minkQ p.1 → ∃ c : ℝ, 1 ≤ c ∧ p.2 = c • p.1) := by
  have hne : ∀ᶠ p : 𝕄 × 𝕄 in 𝓝 (v, v), p.1 ≠ 0 :=
    (continuous_fst.tendsto (v, v)).eventually (isOpen_ne.mem_nhds hv0)
  rcases lt_or_ge κ 0 with hκ | hκ
  · rcases hv.2.lt_or_eq with hq | hq
    · have hvt : Causal.Flat.IsFutureTimelike v :=
        ⟨lt_of_le_of_ne hv.1 fun h0 => (Causal.Flat.minkQ_nonneg_of_fst_eq_zero h0.symm).not_gt hq,
          hq⟩
      have hU : IsOpen {x : 𝕄 | Causal.Flat.IsFutureTimelike x} :=
        (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt Causal.Flat.continuous_minkQ continuous_const)
      have h1 : ∀ᶠ p : 𝕄 × 𝕄 in 𝓝 (v, v), Causal.Flat.IsFutureTimelike p.1 :=
        (continuous_fst.tendsto (v, v)).eventually (hU.mem_nhds hvt)
      have h2 : ∀ᶠ p : 𝕄 × 𝕄 in 𝓝 (v, v), Causal.Flat.IsFutureTimelike p.2 :=
        (continuous_snd.tendsto (v, v)).eventually (hU.mem_nhds hvt)
      filter_upwards [hne, h1, h2] with p h0 ht1 ht2 hp1 hk
      exact kle_future_core hp1 h0 hk fun _ => Or.inl ⟨ht1, ht2⟩
    · have hc : Continuous fun x : 𝕄 => kStrX (κ * Causal.Flat.minkQ x) :=
        continuous_kStrX.comp (continuous_const.mul Causal.Flat.continuous_minkQ)
      have hv1 : 0 < kStrX (κ * Causal.Flat.minkQ v) := by
        rw [hq, mul_zero, kStrX_of_nonpos le_rfl]; norm_num
      have h1 : ∀ᶠ p : 𝕄 × 𝕄 in 𝓝 (v, v), 0 < kStrX (κ * Causal.Flat.minkQ p.1) :=
        ((hc.comp continuous_fst).tendsto (v, v)).eventually (Ioi_mem_nhds hv1)
      have h2 : ∀ᶠ p : 𝕄 × 𝕄 in 𝓝 (v, v), 0 < kStrX (κ * Causal.Flat.minkQ p.2) :=
        ((hc.comp continuous_snd).tendsto (v, v)).eventually (Ioi_mem_nhds hv1)
      filter_upwards [hne, h1, h2] with p h0 hx1 hx2 hp1 hk
      exact kle_future_core hp1 h0 hk fun _ => Or.inr ⟨hx1, hx2⟩
  · filter_upwards [hne] with p h0 hp1 hk
    exact kle_future_core hp1 h0 hk fun h => absurd h (not_lt.2 hκ)

/-- The reflection `ρ(x₀, w) = (x₀, −w)` of the ambient space. -/
def kRefl (a : KAmb 2) : KAmb 2 := (a.1, -a.2)

theorem kStraight_neg (κ : ℝ) (u : 𝕄) : kStraight κ (-u) = kRefl (kStraight κ u) := by
  simp [kStraight, kRefl, Causal.Flat.minkQ_neg, smul_neg]

theorem kPolar_kRefl (κ : ℝ) (a b : KAmb 2) : kPolar κ (kRefl a) (kRefl b) = kPolar κ a b := by
  simp [kPolar, kRefl, Causal.Flat.minkB_neg_left, Causal.Flat.minkB_neg_right]

theorem kMetric_kRefl (κ : ℝ) (v : KAmb 2) : kMetric κ (kRefl v) = kMetric κ v := by
  simp [kMetric, kRefl, Causal.Flat.minkQ_neg]

theorem kRefl_sub_smul (c : ℝ) (a b : KAmb 2) : kRefl a - c • kRefl b = kRefl (a - c • b) := by
  simp only [kRefl, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_neg, neg_sub_neg, neg_sub, true_and]

/-- **The reflection reverses `KLe`**: `KLe κ a b ⇒ KLe κ (ρ b) (ρ a)`. The reversal is exact for
every `κ` (for `κ > 0`, `kTime = v_t` is a global time orientation and `P ≥ 1` forces it); the
hypothesis `κ (P² − 1) a_t² < 1` (`P = ⟨a, b⟩`, used only when `κ > 0`) is what this proof uses,
and the exact `κ > 0` reversal is not formalized here. -/
theorem kle_kRefl {κ : ℝ} {a b : KAmb 2} (ha : a ∈ kE κ 2) (hb : b ∈ kE κ 2) (h : KLe κ a b)
    (hn : 0 < κ → κ * (kPolar κ a b ^ 2 - 1) * a.2.1 ^ 2 < 1) : KLe κ (kRefl b) (kRefl a) := by
  have hP : kPolar κ (kRefl b) (kRefl a) = kPolar κ a b := by
    rw [kPolar_kRefl, kPolar_comm]
  set P := kPolar κ a b with hPdef
  have hm : kMetric κ (a - P • b) = kMetric κ (b - P • a) := by
    rcases eq_or_ne κ 0 with rfl | hκ
    · have ha1 : a.1 = 1 := mem_kE_zero_iff.1 ha
      have hb1 : b.1 = 1 := mem_kE_zero_iff.1 hb
      have hP1 : P = 1 := by simp [hPdef, kPolar, ha1, hb1]
      rw [hP1, one_smul, one_smul]
      simp only [kMetric, div_zero, zero_add, Prod.snd_sub]
      rw [← Causal.Flat.minkQ_neg, neg_sub]
    · have e1 := kappa_mul_kMetric hκ (a - P • b)
      have e2 := kappa_mul_kMetric hκ (b - P • a)
      rw [show P = kPolar κ b a from kPolar_comm _ _ _, kForm_sub_smul hb.1 ha.1] at e1
      rw [kForm_sub_smul ha.1 hb.1] at e2
      rw [← kPolar_comm] at e1
      exact mul_left_cancel₀ hκ (e1.trans e2.symm)
  refine ⟨by rw [hP]; exact h.1, ?_, ?_⟩
  · rw [hP, kRefl_sub_smul, kMetric_kRefl, hm]; exact h.2.1
  · rw [hP, kRefl_sub_smul]
    rcases le_or_gt κ 0 with hκ | hκ
    · have ht := h.2.2
      rw [kTime_sub_smul_of_nonpos hκ] at ht
      rw [← kRefl_sub_smul, kTime_sub_smul_of_nonpos hκ]
      simp only [kRefl, Prod.fst_neg]
      linarith
    · have ht := h.2.2
      rw [kTime_of_pos hκ] at ht
      rw [kTime_of_pos hκ]
      simp only [kRefl, Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
        Prod.fst_neg, Prod.snd_sub, Prod.fst_sub] at ht ⊢
      have hP1 := (kle_polar_le ha.1 hb.1 h).2 hκ
      set τ := b.2.1 - P * a.2.1 with hτ
      set A := a.2.1
      -- `P² − 1 ≤ κ τ²`
      have hq : P ^ 2 - 1 ≤ κ * τ ^ 2 := by
        have e := kappa_mul_kMetric hκ.ne' (b - P • a)
        rw [kForm_sub_smul ha.1 hb.1] at e
        have hm2 := h.2.1
        simp only [kMetric, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at hm2 e
        have hQ : -τ ^ 2 ≤ Causal.Flat.minkQ (b.2 - P • a.2) := by
          simp only [Causal.Flat.minkQ, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
          nlinarith [sq_nonneg ‖(b.2 - P • a.2).2‖]
        have : κ * ((b.1 - P * a.1) ^ 2 / κ) = (b.1 - P * a.1) ^ 2 := by field_simp
        nlinarith [sq_nonneg (b.1 - P * a.1)]
      have hgoal : -(A - P * b.2.1) = P * τ + (P ^ 2 - 1) * A := by rw [hτ]; ring
      rw [hgoal]
      by_contra hc
      push Not at hc
      have hn' := hn hκ
      have hP2 : 0 < P ^ 2 - 1 := by
        by_contra h0
        push Not at h0
        have : (P ^ 2 - 1) * A ≥ 0 ∨ True := Or.inr trivial
        have hPm : P ^ 2 - 1 = 0 := le_antisymm h0 (by nlinarith)
        rw [hPm, zero_mul, add_zero] at hc
        nlinarith
      have hA : A < 0 := by
        by_contra hA; push Not at hA
        nlinarith [mul_nonneg hP2.le hA]
      have h3 : P * τ < (P ^ 2 - 1) * (-A) := by linarith
      have h4 : (P * τ) ^ 2 < ((P ^ 2 - 1) * (-A)) ^ 2 := by
        have : 0 ≤ P * τ := mul_nonneg (by linarith) ht
        exact pow_lt_pow_left₀ h3 this two_ne_zero
      have h5 : P ^ 2 * (P ^ 2 - 1) ≤ κ * (P * τ) ^ 2 := by
        have : P ^ 2 * (P ^ 2 - 1) ≤ P ^ 2 * (κ * τ ^ 2) :=
          mul_le_mul_of_nonneg_left hq (sq_nonneg P)
        nlinarith
      have h6 : P ^ 2 * (P ^ 2 - 1) < κ * ((P ^ 2 - 1) * (-A)) ^ 2 := by nlinarith
      have h7 : P ^ 2 < κ * (P ^ 2 - 1) * A ^ 2 := by
        have : P ^ 2 * (P ^ 2 - 1) < (κ * (P ^ 2 - 1) * A ^ 2) * (P ^ 2 - 1) := by
          nlinarith
        exact lt_of_mul_lt_mul_right this hP2.le
      nlinarith

theorem eventually_kle_past {κ : ℝ} {v : 𝕄} (hv : Causal.Flat.IsFutureCausal (-v)) (hv0 : v ≠ 0) :
    ∀ᶠ p in 𝓝 (v, v), Causal.Flat.IsFutureCausal (-p.1) →
      KLe κ (kStraight κ p.2) (kStraight κ p.1) →
        Causal.Flat.IsFutureCausal (-p.2) ∧ Causal.Flat.minkQ p.2 ≤ Causal.Flat.minkQ p.1 ∧
          (Causal.Flat.minkQ p.2 = Causal.Flat.minkQ p.1 → ∃ c : ℝ, 1 ≤ c ∧ p.2 = c • p.1) := by
  have hF := eventually_kle_future (κ := κ) hv (neg_ne_zero.2 hv0)
  have hφ : Tendsto (fun p : 𝕄 × 𝕄 => (-p.1, -p.2)) (𝓝 (v, v)) (𝓝 (-v, -v)) :=
    ((continuous_fst.neg).prodMk (continuous_snd.neg)).tendsto' _ _ rfl
  have hcB : Continuous fun p : 𝕄 × 𝕄 => Causal.Flat.minkB p.1 p.2 := by
    unfold Causal.Flat.minkB; fun_prop
  have hg : Continuous fun p : 𝕄 × 𝕄 =>
      κ * (kPolar κ (kStraight κ p.2) (kStraight κ p.1) ^ 2 - 1) * (kStraight κ p.2).2.1 ^ 2 := by
    have hk1 := (continuous_kStraight (d := 2) κ).comp
      (continuous_fst : Continuous (Prod.fst : 𝕄 × 𝕄 → 𝕄))
    have hk2 := (continuous_kStraight (d := 2) κ).comp
      (continuous_snd : Continuous (Prod.snd : 𝕄 × 𝕄 → 𝕄))
    unfold kPolar
    refine (continuous_const.mul (((((continuous_fst.comp hk2).mul (continuous_fst.comp hk1)).add
      (continuous_const.mul (hcB.comp ((continuous_snd.comp hk2).prodMk
        (continuous_snd.comp hk1))))).pow 2).sub continuous_const)).mul
      ((continuous_fst.comp (continuous_snd.comp hk2)).pow 2)
  have hg0 : κ * (kPolar κ (kStraight κ v) (kStraight κ v) ^ 2 - 1) *
      (kStraight κ v).2.1 ^ 2 < 1 := by
    rw [kPolar_self, show kForm κ (kStraight κ v) = 1 from (kStraight_mem_kE κ v).1]; norm_num
  filter_upwards [hφ.eventually hF, (hg.tendsto (v, v)).eventually (Iio_mem_nhds hg0)] with
    p hp hgp hp1 hk
  have hk' := kle_kRefl (kStraight_mem_kE κ p.2) (kStraight_mem_kE κ p.1) hk fun _ => hgp
  rw [← kStraight_neg, ← kStraight_neg] at hk'
  obtain ⟨h1, h2, h3⟩ := hp hp1 hk'
  refine ⟨h1, by simpa using h2, fun hq => ?_⟩
  obtain ⟨c, hc, e⟩ := h3 (by simpa using hq)
  exact ⟨c, hc, by rw [smul_neg] at e; exact neg_inj.1 e⟩

end Chord


/-! ## 3. Closed causal curves of the regular part of `e(Σ)` -/

section Reg

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

/-- **`M` has a closed causal curve in its regular part**: a closed causal curve
(`IsClosedCurve (KLe κ)`) meeting no singular point on `[0, 1]`. -/
def SingularChartStructure.HasRegCCC (A : SingularKStructure κ M) : Prop :=
  ∃ γ : ℝ → M, A.IsClosedCurve (KLe κ) γ ∧ ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ A.sing

end Reg

/-! ## 4. Tools: curves on `[0, 1]`, cone charts, the cone argument, the projection -/

section Tools

/-- `max 0 (min 1 t)`. -/
def ctcClamp (t : ℝ) : ℝ := max 0 (min 1 t)

theorem ctcClamp_mem (t : ℝ) : ctcClamp t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem ctcClamp_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ctcClamp t = t := by
  simp [ctcClamp, ht.1, ht.2]

theorem ctcClamp_mono : Monotone ctcClamp := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

theorem abs_ctcClamp_sub_le (s t : ℝ) : |ctcClamp t - ctcClamp s| ≤ |t - s| := by
  unfold ctcClamp
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max 1 t 1 s).trans ?_
  simp

/-- **A locally non-increasing function on `[0, 1]` is non-increasing.** -/
theorem antitoneOn_of_local {f : ℝ → ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ s₁ ∈ parWin s δ, ∀ s₂ ∈ parWin s δ, s₁ < s₂ →
      f s₂ ≤ f s₁) :
    ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, s₁ ≤ s₂ → f s₂ ≤ f s₁ := by
  have hm : Monotone fun t => -f (ctcClamp t) := by
    refine monotone_of_local fun s => ?_
    obtain ⟨δ, hδ, hw⟩ := h (ctcClamp s) (ctcClamp_mem s)
    refine ⟨δ, hδ, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
    have hw' : ∀ t ∈ Ioo (s - δ) (s + δ), ctcClamp t ∈ parWin (ctcClamp s) δ := fun t ht => by
      refine ⟨?_, ctcClamp_mem t⟩
      have := abs_ctcClamp_sub_le s t
      have : |t - s| < δ := abs_sub_lt_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
      constructor <;> linarith [abs_lt.1 (lt_of_le_of_lt (abs_ctcClamp_sub_le s t) this)]
    rcases (ctcClamp_mono h12).lt_or_eq with hlt | heq
    · exact neg_le_neg (hw _ (hw' s₁ h₁) _ (hw' s₂ h₂) hlt)
    · simp only [heq, le_refl]
  intro s₁ hs₁ s₂ hs₂ h12
  have := hm h12
  simp only [ctcClamp_of_mem hs₁, ctcClamp_of_mem hs₂] at this
  linarith

/-- **A locally constant curve on `[0, 1]` is constant.** -/
theorem eq_zero_of_local_const {X : Type*} {Γ : ℝ → X}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ s₁ ∈ parWin s δ, ∀ s₂ ∈ parWin s δ, s₁ < s₂ →
      Γ s₁ = Γ s₂) :
    ∀ s ∈ Icc (0 : ℝ) 1, Γ s = Γ 0 := by
  have key := Icc_subset_of_step {t | Γ t = Γ 0} rfl ?_ ?_
  · exact fun s hs => key hs
  · intro s hs hsT
    obtain ⟨δ, hδ, hw⟩ := h s hs
    refine ⟨δ, hδ, fun t ht hst htδ => ?_⟩
    rcases hst.lt_or_eq with hlt | rfl
    · show Γ t = Γ 0
      rw [← (hw s ⟨⟨by linarith, by linarith⟩, hs⟩ t ⟨⟨by linarith, by linarith⟩, ht⟩ hlt)]
      exact hsT
    · exact hsT
  · intro s hs hT
    obtain ⟨δ, hδ, hw⟩ := h s ⟨hs.1.le, hs.2⟩
    set t := max (s - δ / 2) (s / 2)
    have ht0 : 0 ≤ t := le_max_of_le_right (by linarith [hs.1])
    have hts : t < s := max_lt (by linarith) (by linarith [hs.1])
    have hmem : t ∈ parWin s δ :=
      ⟨⟨by simp only [t]; exact lt_max_of_lt_left (by linarith), by linarith⟩,
        ht0, by linarith [hs.2]⟩
    show Γ s = Γ 0
    rw [← hw t hmem s ⟨⟨by linarith, by linarith⟩, hs.1.le, hs.2⟩ hts]
    exact hT t ⟨ht0, hts⟩

theorem dsLe_trans {σ τ υ : HS 2} (h₁ : DSLe σ τ) (h₂ : DSLe τ υ) : DSLe σ υ := by
  refine ⟨h₁.1, h₂.2.1, ?_⟩
  have := isFutureCausal_add h₂.2.2 h₁.2.2
  rwa [sub_add_sub_cancel] at this

end Tools

namespace LiftedChart

variable {S : Type*} [TopologicalSpace S] (a : LiftedChart S)

theorem coe_kConeChart (κ : ℝ) (z : Susp S) :
    (a.kConeChart κ z : KAmb 2) = kStraight κ (a.radial z) := rfl

theorem exists_of_mem_source {κ : ℝ} {z : Susp S} (hz : z ∈ (a.kConeChart κ).source) :
    ∃ σ ∈ a.chart.source, ∃ r : ℝ≥0, 0 < r ∧ z = Susp.mk (σ, r) := by
  rw [kConeChart_source] at hz
  obtain ⟨q, ⟨h1, h2⟩, rfl⟩ := hz
  exact ⟨q.1, h1, q.2, h2, rfl⟩

theorem radial_ne_zero {κ : ℝ} {z : Susp S} (hz : z ∈ (a.kConeChart κ).source) :
    a.radial z ≠ 0 := by
  obtain ⟨σ, hσ, r, hr, rfl⟩ := a.exists_of_mem_source hz
  rw [radial_mk]
  exact smul_ne_zero (NNReal.coe_pos.2 hr).ne' (a.lift_ne σ hσ)

theorem mem_radialChart_source {κ : ℝ} {z : Susp S} (hz : z ∈ (a.kConeChart κ).source) :
    z ∈ a.radialChart.source := by
  rwa [radialChart_source, ← kConeChart_source κ]

/-- **Scaling the radial value**: `a.radial z' = c • a.radial z`, `c > 0`, gives
`r(z') = c r(z)`. -/
theorem r_eq_of_radial_eq {κ : ℝ} {z z' : Susp S} (hz : z ∈ (a.kConeChart κ).source)
    (hz' : z' ∈ (a.kConeChart κ).source) {c : ℝ} (hc : 0 < c)
    (h : a.radial z' = c • a.radial z) : ((z'.r : ℝ≥0) : ℝ) = c * z.r := by
  obtain ⟨σ, hσ, r, hr, rfl⟩ := a.exists_of_mem_source hz
  set w : Susp S := Susp.mk (σ, Real.toNNReal (c * r))
  have hcr : 0 < c * (r : ℝ) := mul_pos hc (NNReal.coe_pos.2 hr)
  have hw : w ∈ a.radialChart.source := by
    rw [radialChart_source]
    exact ⟨(σ, Real.toNNReal (c * r)), ⟨hσ, show (0 : ℝ≥0) < _ from Real.toNNReal_pos.2 hcr⟩, rfl⟩
  have hrad : a.radialChart w = a.radialChart z' := by
    show a.radial w = a.radial z'
    rw [h, radial_mk, radial_mk, Real.coe_toNNReal _ hcr.le, smul_smul]
  have := a.radialChart.injOn hw (a.mem_radialChart_source hz') hrad
  rw [← this, Susp.r_mk, Susp.r_mk, Real.coe_toNNReal _ hcr.le]

theorem eq_of_radial_eq {κ : ℝ} {z z' : Susp S} (hz : z ∈ (a.kConeChart κ).source)
    (hz' : z' ∈ (a.kConeChart κ).source) (h : a.radial z' = a.radial z) : z' = z :=
  a.radialChart.injOn (a.mem_radialChart_source hz') (a.mem_radialChart_source hz) h

end LiftedChart

namespace LiftedSingularHSStructure

variable {S : Type*} [TopologicalSpace S] (B : LiftedSingularHSStructure S)

/-- **The radial values change by `SO₀(1,2)`.** -/
theorem exists_radial_eq {κ : ℝ} {a b : LiftedChart S} (ha : a ∈ B.atlas) (hb : b ∈ B.atlas)
    {z : Susp S} (hza : z ∈ (a.kConeChart κ).source) (hzb : z ∈ (b.kConeChart κ).source) :
    ∃ g : Causal.Flat.lorentz 2, b.radial z = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.radial z) := by
  obtain ⟨σ, hσ, r, hr, rfl⟩ := a.exists_of_mem_source hza
  obtain ⟨σ', hσ', r', hr', he⟩ := b.exists_of_mem_source hzb
  obtain ⟨he1, -⟩ := Prod.ext_iff.1 (Susp.eq_of_mk_eq_of_pos he hr)
  simp only at he1
  subst he1
  obtain ⟨g, hg⟩ := B.compatible a ha b hb σ ⟨hσ, hσ'⟩
  refine ⟨g, ?_⟩
  rw [LiftedChart.radial_mk, LiftedChart.radial_mk, hg.self_of_nhds, map_smul]


/-- **The chart-free reading of a causal curve**: at a regular parameter, the chords of the curve
read in *any* cone chart containing the point are `KLe`. -/
theorem exists_read {κ : ℝ} {Γ : ℝ → Susp S} (hΓ : (B.kSuspStructure κ).IsCurve (KLe κ) Γ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hreg : Γ s ∉ (B.kSuspStructure κ).sing) {a : LiftedChart S}
    (ha : a ∈ B.atlas) (hza : Γ s ∈ (a.kConeChart κ).source) :
    ∃ δ > 0, ∀ s₁ ∈ parWin s δ, Γ s₁ ∈ (a.kConeChart κ).source ∧ ∀ s₂ ∈ parWin s δ, s₁ < s₂ →
      KLe κ (kStraight κ (a.radial (Γ s₁))) (kStraight κ (a.radial (Γ s₂))) := by
  obtain ⟨e, he, ε, hε, hw⟩ := hΓ.2.1 s hs hreg
  have hse : Γ s ∈ e.source := (hw s ⟨⟨by linarith, by linarith⟩, hs⟩).1
  have he' : a.kConeChart κ ∈ (B.kSuspStructure κ).atlas := mem_image_of_mem _ ha
  obtain ⟨g, hg⟩ :=
    eventually_smul_eq_of_mem_gxGroupoid ((B.kSuspStructure κ).compatible e he _ he') hse hza
  have hev : ∀ᶠ z in 𝓝 (Γ s), a.kConeChart κ z = g • e z ∧ z ∈ (a.kConeChart κ).source :=
    hg.and ((a.kConeChart κ).open_source.mem_nhds hza)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hΓ.1 s hs).preimage_mem_nhdsWithin hev)
  have hin : ∀ t ∈ parWin s (min ε δ₀), t ∈ parWin s ε ∧
      a.kConeChart κ (Γ t) = g • e (Γ t) ∧ Γ t ∈ (a.kConeChart κ).source := fun t ht => by
    have h1 : t ∈ parWin s ε := ⟨⟨by linarith [ht.1.1, min_le_left ε δ₀],
      by linarith [ht.1.2, min_le_left ε δ₀]⟩, ht.2⟩
    have h2 : t ∈ Metric.ball s δ₀ ∩ Icc 0 1 := by
      refine ⟨?_, ht.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [ht.1.1, ht.1.2, min_le_right ε δ₀]
    exact ⟨h1, hball h2⟩
  refine ⟨min ε δ₀, lt_min hε hδ₀, fun s₁ h₁ => ⟨(hin s₁ h₁).2.2, fun s₂ h₂ h12 => ?_⟩⟩
  have hk := (hw s₁ (hin s₁ h₁).1).2 s₂ (hin s₂ h₂).1 h12
  rw [← LiftedChart.coe_kConeChart, ← LiftedChart.coe_kConeChart, (hin s₁ h₁).2.1,
    (hin s₂ h₂).2.1]
  exact (kle_smul_iff g (e (Γ s₁)).2 _).2 hk

end LiftedSingularHSStructure

namespace LiftedChart

variable {S : Type*} [TopologicalSpace S] (a : LiftedChart S)

/-- **A window of parameters** on which a property true near the diagonal over the radial value
at `s` holds for every pair. -/
theorem exists_window {κ : ℝ} {Γ : ℝ → Susp S} (hc : ContinuousOn Γ (Icc 0 1)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hz : Γ s ∈ (a.kConeChart κ).source) {P : 𝕄 → 𝕄 → Prop}
    (hP : ∀ᶠ p in 𝓝 (a.radial (Γ s), a.radial (Γ s)), P p.1 p.2) :
    ∃ δ > 0, ∀ s₁ ∈ parWin s δ, ∀ s₂ ∈ parWin s δ, P (a.radial (Γ s₁)) (a.radial (Γ s₂)) := by
  set u : ℝ → 𝕄 := fun t => a.radial (Γ t)
  have hu : ContinuousWithinAt u (Icc 0 1) s :=
    (a.radialChart.continuousAt (a.mem_radialChart_source hz)).comp_continuousWithinAt (hc s hs)
  have ht : Tendsto (fun p : ℝ × ℝ => (u p.1, u p.2)) (𝓝[Icc 0 1] s ×ˢ 𝓝[Icc 0 1] s)
      (𝓝 (u s, u s)) := by
    rw [nhds_prod_eq]; exact Filter.Tendsto.prodMap hu.tendsto hu.tendsto
  obtain ⟨t, htm, htP⟩ :=
    (Filter.eventually_prod_self_iff (r := fun x y => P (u x) (u y))).1 (ht.eventually hP)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 htm
  have hin : ∀ x ∈ parWin s δ, x ∈ t := fun x hx => by
    refine hsub ⟨?_, hx.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hx.1.1, hx.1.2]
  exact ⟨δ, hδ, fun s₁ h₁ s₂ h₂ => htP s₁ (hin s₁ h₁) s₂ (hin s₂ h₂)⟩

end LiftedChart


namespace LiftedChart

variable {S : Type*} [TopologicalSpace S] (a : LiftedChart S)

theorem r_pos_of_mem_source {κ : ℝ} {z : Susp S} (hz : z ∈ (a.kConeChart κ).source) :
    (0 : ℝ) < (z.r : ℝ) := by
  obtain ⟨σ, -, r, hr, rfl⟩ := a.exists_of_mem_source hz
  rw [Susp.r_mk]; exact NNReal.coe_pos.2 hr

end LiftedChart

namespace LiftedSingularHSStructure

variable {S : Type*} [TopologicalSpace S] (B : LiftedSingularHSStructure S)

/-- **The cone argument** (l.1076–1084): a closed curve of the regular part of `e(Σ)`, read in the
cone charts as an `R`-curve, which meets a closed, `SO₀(1,2)`-invariant cone `Cone` that `R`
traps near the diagonal with the time function `Q` (constant only along a ray, outwards), is
constant. -/
theorem false_of_cone (κ : ℝ) (Cone : 𝕄 → Prop) (R : KAmb 2 → KAmb 2 → Prop)
    (hCcl : IsClosed {v : 𝕄 | Cone v})
    (hCinv : ∀ (g : Causal.Flat.lorentz 2) (v : 𝕄), Cone ((g : 𝕄 ≃ₗ[ℝ] 𝕄) v) ↔ Cone v)
    (hH : ∀ v : 𝕄, Cone v → v ≠ 0 → ∀ᶠ p in 𝓝 (v, v), Cone p.1 →
      R (kStraight κ p.1) (kStraight κ p.2) → Cone p.2 ∧
        Causal.Flat.minkQ p.2 ≤ Causal.Flat.minkQ p.1 ∧
          (Causal.Flat.minkQ p.2 = Causal.Flat.minkQ p.1 → ∃ c : ℝ, 1 ≤ c ∧ p.2 = c • p.1))
    {Γ : ℝ → Susp S} (hc : ContinuousOn Γ (Icc 0 1)) (h01 : Γ 0 = Γ 1)
    (hnc : ∃ s ∈ Icc (0 : ℝ) 1, Γ s ≠ Γ 0)
    (hcov : ∀ s ∈ Icc (0 : ℝ) 1, ∃ a ∈ B.atlas, Γ s ∈ (a.kConeChart κ).source)
    (hread : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ B.atlas, Γ s ∈ (a.kConeChart κ).source →
      ∃ δ > 0, ∀ s₁ ∈ parWin s δ, Γ s₁ ∈ (a.kConeChart κ).source ∧ ∀ s₂ ∈ parWin s δ, s₁ < s₂ →
        R (kStraight κ (a.radial (Γ s₁))) (kStraight κ (a.radial (Γ s₂))))
    (hmeet : ∃ s ∈ Icc (0 : ℝ) 1, ∃ a ∈ B.atlas, Γ s ∈ (a.kConeChart κ).source ∧
      Cone (a.radial (Γ s))) : False := by
  have hinv : ∀ {t : ℝ} {a b : LiftedChart S}, a ∈ B.atlas → b ∈ B.atlas →
      Γ t ∈ (a.kConeChart κ).source → Γ t ∈ (b.kConeChart κ).source →
      Cone (a.radial (Γ t)) → Cone (b.radial (Γ t)) := fun ha hb hza hzb h => by
    obtain ⟨g, hg⟩ := B.exists_radial_eq ha hb hza hzb
    rw [hg, hCinv]; exact h
  have hQinv : ∀ {t : ℝ} {a b : LiftedChart S}, a ∈ B.atlas → b ∈ B.atlas →
      Γ t ∈ (a.kConeChart κ).source → Γ t ∈ (b.kConeChart κ).source →
      Causal.Flat.minkQ (b.radial (Γ t)) = Causal.Flat.minkQ (a.radial (Γ t)) :=
    fun ha hb hza hzb => by
      obtain ⟨g, hg⟩ := B.exists_radial_eq ha hb hza hzb
      rw [hg, Causal.Flat.lorentz.minkQ_apply g.2]
  set T := {t : ℝ | ∀ a ∈ B.atlas, Γ t ∈ (a.kConeChart κ).source → Cone (a.radial (Γ t))}
    with hTdef
  have win : ∀ {s δ₁ δ₂ : ℝ}, ∀ t ∈ parWin s (min δ₁ δ₂), t ∈ parWin s δ₁ ∧ t ∈ parWin s δ₂ :=
    fun {s δ₁ δ₂} t ht =>
      ⟨⟨⟨by linarith [ht.1.1, min_le_left δ₁ δ₂], by linarith [ht.1.2, min_le_left δ₁ δ₂]⟩, ht.2⟩,
       ⟨⟨by linarith [ht.1.1, min_le_right δ₁ δ₂], by linarith [ht.1.2, min_le_right δ₁ δ₂]⟩,
        ht.2⟩⟩
  -- the window at a point of `T`
  have key : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ T → ∃ a ∈ B.atlas, ∃ δ > 0, ∀ s₁ ∈ parWin s δ,
      Γ s₁ ∈ (a.kConeChart κ).source ∧ ∀ s₂ ∈ parWin s δ, s₁ < s₂ →
        Cone (a.radial (Γ s₁)) → Cone (a.radial (Γ s₂)) ∧
          Causal.Flat.minkQ (a.radial (Γ s₂)) ≤ Causal.Flat.minkQ (a.radial (Γ s₁)) ∧
          (Causal.Flat.minkQ (a.radial (Γ s₂)) = Causal.Flat.minkQ (a.radial (Γ s₁)) →
            ∃ c : ℝ, 1 ≤ c ∧ a.radial (Γ s₂) = c • a.radial (Γ s₁)) := by
    intro s hs hsT
    obtain ⟨a, ha, hza⟩ := hcov s hs
    obtain ⟨δ₁, hδ₁, hr⟩ := hread s hs a ha hza
    obtain ⟨δ₂, hδ₂, hw⟩ := a.exists_window hc hs hza (P := fun x y => Cone x →
      R (kStraight κ x) (kStraight κ y) → Cone y ∧
        Causal.Flat.minkQ y ≤ Causal.Flat.minkQ x ∧
          (Causal.Flat.minkQ y = Causal.Flat.minkQ x → ∃ c : ℝ, 1 ≤ c ∧ y = c • x))
      (hH _ (hsT a ha hza) (a.radial_ne_zero hza))
    refine ⟨a, ha, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s₁ h₁ => ?_⟩
    refine ⟨(hr s₁ (win s₁ h₁).1).1, fun s₂ h₂ h12 hC => ?_⟩
    exact hw s₁ (win s₁ h₁).2 s₂ (win s₂ h₂).2 hC ((hr s₁ (win s₁ h₁).1).2 s₂ (win s₂ h₂).1 h12)
  -- `T` is open to the right
  have hstep : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ T →
      ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1, s ≤ u → u < s + ε → u ∈ T := by
    intro s hs hsT
    obtain ⟨a, ha, δ, hδ, hk⟩ := key s hs hsT
    refine ⟨δ, hδ, fun u hu hsu huδ => ?_⟩
    rcases hsu.lt_or_eq with hlt | rfl
    · have hs' : s ∈ parWin s δ := ⟨⟨by linarith, by linarith⟩, hs⟩
      have hu' : u ∈ parWin s δ := ⟨⟨by linarith, by linarith⟩, hu⟩
      have hC := ((hk s hs').2 u hu' hlt (hsT a ha (hk s hs').1)).1
      exact fun b hb hzb => hinv ha hb (hk u hu').1 hzb hC
    · exact hsT
  -- `T` is closed to the left
  have hlim : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ η > 0,
      (∀ u ∈ Ioo (s - η) s, u ∈ Icc (0 : ℝ) 1 → u ∈ T) → s ∈ T := by
    intro s hs η hη hT
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    obtain ⟨a, ha, hza⟩ := hcov s hs'
    suffices h : Cone (a.radial (Γ s)) from fun b hb hzb => hinv ha hb hza hzb h
    set l := max (s - η) 0
    have hl : l < s := max_lt (by linarith) hs.1
    have hu : ContinuousWithinAt (fun t => a.radial (Γ t)) (Icc 0 1) s :=
      (a.radialChart.continuousAt (a.mem_radialChart_source hza)).comp_continuousWithinAt
        (hc s hs')
    have hsub : Ioo l s ⊆ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨(le_max_right _ _).trans ht.1.le, ht.2.le.trans hs.2⟩
    haveI : (𝓝[Ioo l s] s).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hl]; infer_instance
    refine hCcl.mem_of_tendsto (hu.mono hsub).tendsto ?_
    have hsrc : ∀ᶠ t in 𝓝[Ioo l s] s, Γ t ∈ (a.kConeChart κ).source :=
      ((hc s hs').mono hsub).tendsto.eventually ((a.kConeChart κ).open_source.mem_nhds hza)
    filter_upwards [hsrc, self_mem_nhdsWithin] with t h1 h2
    exact hT t ⟨lt_of_le_of_lt (le_max_left _ _) h2.1, h2.2⟩ (hsub h2) a ha h1
  -- the curve stays in `T`
  obtain ⟨s₀, hs₀, a₀, ha₀, hz₀, hC₀⟩ := hmeet
  have hs₀T : s₀ ∈ T := fun b hb hzb => hinv ha₀ hb hz₀ hzb hC₀
  have h1T : (1 : ℝ) ∈ T := by
    have := Icc_subset_of_step {t | t ≤ s₀ ∨ t ∈ T} (Or.inl hs₀.1) ?_ ?_
      (right_mem_Icc.2 zero_le_one)
    · rcases this with h | h
      · rwa [le_antisymm hs₀.2 h] at hs₀T
      · exact h
    · intro s hs hsT'
      by_cases hsT : s ∈ T
      · obtain ⟨ε, hε, h⟩ := hstep s hs hsT
        exact ⟨ε, hε, fun u hu h1 h2 => Or.inr (h u hu h1 h2)⟩
      · have hlt : s < s₀ := by
          rcases hsT' with h | h
          · exact lt_of_le_of_ne h fun e => hsT (e ▸ hs₀T)
          · exact absurd h hsT
        exact ⟨s₀ - s, by linarith, fun u _ _ h2 => Or.inl (by linarith)⟩
    · intro s hs hT'
      by_cases hss : s ≤ s₀
      · exact Or.inl hss
      · push Not at hss
        right
        refine hlim s hs (s - s₀) (by linarith) fun u hu hu' => ?_
        rcases hT' u ⟨hu'.1, hu.2⟩ with h | h
        · exact absurd h (by linarith [hu.1])
        · exact h
  have h0T : (0 : ℝ) ∈ T := by
    show ∀ a ∈ B.atlas, Γ 0 ∈ (a.kConeChart κ).source → Cone (a.radial (Γ 0))
    rw [h01]; exact h1T
  have hall : Icc (0 : ℝ) 1 ⊆ T := Icc_subset_of_step T h0T hstep fun s hs hT =>
    hlim s hs s hs.1 fun u hu _ => hT u ⟨by linarith [hu.1], hu.2⟩
  -- the time function `Q` is constant
  classical
  set qv : ℝ → ℝ := fun t => if h : ∃ a ∈ B.atlas, Γ t ∈ (a.kConeChart κ).source then
    Causal.Flat.minkQ ((Classical.choose h).radial (Γ t)) else 0 with hqvdef
  have hqv : ∀ t, ∀ a ∈ B.atlas, Γ t ∈ (a.kConeChart κ).source →
      qv t = Causal.Flat.minkQ (a.radial (Γ t)) := fun t a ha hz => by
    have h : ∃ a ∈ B.atlas, Γ t ∈ (a.kConeChart κ).source := ⟨a, ha, hz⟩
    simp only [hqvdef, dif_pos h]
    obtain ⟨hb, hzb⟩ := Classical.choose_spec h
    exact hQinv ha hb hz hzb
  have hq01 : qv 0 = qv 1 := by simp only [hqvdef, h01]
  have hqa := antitoneOn_of_local (f := qv) fun s hs => by
    obtain ⟨a, ha, δ, hδ, hk⟩ := key s hs (hall hs)
    refine ⟨δ, hδ, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
    rw [hqv s₂ a ha (hk s₂ h₂).1, hqv s₁ a ha (hk s₁ h₁).1]
    exact ((hk s₁ h₁).2 s₂ h₂ h12 (hall h₁.2 a ha (hk s₁ h₁).1)).2.1
  have hqc : ∀ s ∈ Icc (0 : ℝ) 1, qv s = qv 0 := fun s hs =>
    le_antisymm (hqa 0 (left_mem_Icc.2 zero_le_one) s hs hs.1)
      (hq01 ▸ hqa s hs 1 (right_mem_Icc.2 zero_le_one) hs.2)
  -- along the curve, `u(s₂) = c u(s₁)`, `c ≥ 1`
  have hray : ∀ s ∈ Icc (0 : ℝ) 1, ∃ a ∈ B.atlas, ∃ δ > 0, ∀ s₁ ∈ parWin s δ, ∀ s₂ ∈ parWin s δ,
      s₁ < s₂ → Γ s₁ ∈ (a.kConeChart κ).source ∧ Γ s₂ ∈ (a.kConeChart κ).source ∧
        ∃ c : ℝ, 1 ≤ c ∧ a.radial (Γ s₂) = c • a.radial (Γ s₁) := by
    intro s hs
    obtain ⟨a, ha, δ, hδ, hk⟩ := key s hs (hall hs)
    refine ⟨a, ha, δ, hδ, fun s₁ h₁ s₂ h₂ h12 => ⟨(hk s₁ h₁).1, (hk s₂ h₂).1, ?_⟩⟩
    refine ((hk s₁ h₁).2 s₂ h₂ h12 (hall h₁.2 a ha (hk s₁ h₁).1)).2.2 ?_
    rw [← hqv s₂ a ha (hk s₂ h₂).1, ← hqv s₁ a ha (hk s₁ h₁).1, hqc s₂ h₂.2, hqc s₁ h₁.2]
  -- the radius is constant
  set ρ : ℝ → ℝ := fun t => ((Γ t).r : ℝ)
  have hρa := antitoneOn_of_local (f := fun t => -ρ t) fun s hs => by
    obtain ⟨a, ha, δ, hδ, hk⟩ := hray s hs
    refine ⟨δ, hδ, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
    obtain ⟨hz₁, hz₂, c, hc1, hc⟩ := hk s₁ h₁ s₂ h₂ h12
    have e := a.r_eq_of_radial_eq hz₁ hz₂ (by linarith) hc
    have := a.r_pos_of_mem_source hz₁
    show -((Γ s₂).r : ℝ) ≤ -((Γ s₁).r : ℝ)
    rw [e]; nlinarith
  have hρ01 : ρ 0 = ρ 1 := by simp only [ρ, h01]
  have hρc : ∀ s ∈ Icc (0 : ℝ) 1, ρ s = ρ 0 := fun s hs => by
    have h1 := hρa 0 (left_mem_Icc.2 zero_le_one) s hs hs.1
    have h2 := hρa s hs 1 (right_mem_Icc.2 zero_le_one) hs.2
    linarith
  -- so the curve is locally constant, hence constant
  have hconst := eq_zero_of_local_const (Γ := Γ) fun s hs => by
    obtain ⟨a, ha, δ, hδ, hk⟩ := hray s hs
    refine ⟨δ, hδ, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
    obtain ⟨hz₁, hz₂, c, hc1, hc⟩ := hk s₁ h₁ s₂ h₂ h12
    have e := a.r_eq_of_radial_eq hz₁ hz₂ (by linarith) hc
    have hp := a.r_pos_of_mem_source hz₁
    have e' : ρ s₂ = ρ s₁ := by rw [hρc s₂ h₂.2, hρc s₁ h₁.2]
    have hc' : c = 1 := by
      simp only [ρ] at e'
      rw [e] at e'
      have : (c - 1) * ((Γ s₁).r : ℝ) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    rw [hc', one_smul] at hc
    exact (a.eq_of_radial_eq hz₁ hz₂ hc).symm
  obtain ⟨s, hs, hne⟩ := hnc
  exact hne (hconst s hs)


/-- **The radial projection** (l.1096–1100): a closed curve of the regular part of `e(Σ)` over the
de Sitter region, with `KLe` chords, projects to a closed causal curve of `Σ ∖ 𝒮`. -/
theorem hasCCC_of_dS (κ : ℝ) {Γ : ℝ → Susp S} (hc : ContinuousOn Γ (Icc 0 1)) (h01 : Γ 0 = Γ 1)
    (hnc : ∃ s ∈ Icc (0 : ℝ) 1, Γ s ≠ Γ 0)
    (hcov : ∀ s ∈ Icc (0 : ℝ) 1, ∃ a ∈ B.atlas, Γ s ∈ (a.kConeChart κ).source)
    (hread : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ B.atlas, Γ s ∈ (a.kConeChart κ).source →
      ∃ δ > 0, ∀ s₁ ∈ parWin s δ, Γ s₁ ∈ (a.kConeChart κ).source ∧ ∀ s₂ ∈ parWin s δ, s₁ < s₂ →
        KLe κ (kStraight κ (a.radial (Γ s₁))) (kStraight κ (a.radial (Γ s₂))))
    (hdS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ B.atlas, Γ s ∈ (a.kConeChart κ).source →
      0 < Causal.Flat.minkQ (a.radial (Γ s))) : B.toSingular.HasCCC := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨a₀, ha₀, hz₀⟩ := hcov 0 h0I
  obtain ⟨σ₀, -, -, -, -⟩ := a₀.exists_of_mem_source hz₀
  set π : Susp S → S := suspProj σ₀
  have hπ : ∀ {a : LiftedChart S} {z : Susp S}, z ∈ (a.kConeChart κ).source →
      π z ∈ a.chart.source ∧ a.radial z = ((z.r : ℝ≥0) : ℝ) • a.lift (π z) := fun {a z} hz => by
    obtain ⟨σ, hσ, r, hr, rfl⟩ := a.exists_of_mem_source hz
    rw [show π (Susp.mk (σ, r)) = σ from suspProj_mk σ₀ hr, LiftedChart.radial_mk, Susp.r_mk]
    exact ⟨hσ, rfl⟩
  have hds : ∀ {a : LiftedChart S} {z : Susp S}, z ∈ (a.kConeChart κ).source →
      0 < Causal.Flat.minkQ (a.radial z) → a.chart (π z) ∈ HS.piece 2 .deSitter ∧
        dsHat (a.chart (π z)) = (√(Causal.Flat.minkQ (a.radial z)))⁻¹ • a.radial z :=
    fun {a z} hz hq => by
      obtain ⟨hσ, he⟩ := hπ hz
      set c : ℝ := ((z.r : ℝ≥0) : ℝ) * ‖a.lift (π z)‖
      have hcpos : 0 < c := mul_pos (a.r_pos_of_mem_source hz) (norm_pos_iff.2 (a.lift_ne _ hσ))
      have hcoe : ((a.chart (π z) : HS 2) : 𝕄) = c⁻¹ • a.radial z := by
        rw [he, a.lift_eq _ hσ, smul_smul, smul_smul, eq_comm]
        convert one_smul ℝ ((a.chart (π z) : HS 2) : 𝕄) using 2
        simp only [c]; field_simp
        exact div_self hcpos.ne'
      refine ⟨?_, dsHat_of_coe_eq (inv_pos.2 hcpos) hcoe⟩
      show 0 < Causal.Flat.minkQ ((a.chart (π z) : HS 2) : 𝕄)
      rw [hcoe, Causal.Flat.minkQ_smul]; positivity
  set σ' : ℝ → S := fun t => π (Γ t)
  have hDS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ B.atlas, Γ s ∈ (a.kConeChart κ).source → ∃ δ > 0,
      ∀ s₁ ∈ parWin s δ, σ' s₁ ∈ a.chart.source ∧ a.chart (σ' s₁) ∈ HS.piece 2 .deSitter ∧
        ∀ s₂ ∈ parWin s δ, s₁ ≤ s₂ → DSLe (a.chart (σ' s₁)) (a.chart (σ' s₂)) := by
    intro s hs a ha hz
    obtain ⟨δ, hδ, hr⟩ := hread s hs a ha hz
    refine ⟨δ, hδ, fun s₁ h₁ => ?_⟩
    have hz₁ := (hr s₁ h₁).1
    have hq₁ := hdS s₁ h₁.2 a ha hz₁
    refine ⟨(hπ hz₁).1, (hds hz₁ hq₁).1, fun s₂ h₂ h12 => ?_⟩
    rcases h12.lt_or_eq with hlt | rfl
    · have hz₂ := (hr s₂ h₂).1
      have hq₂ := hdS s₂ h₂.2 a ha hz₂
      refine ⟨(hds hz₁ hq₁).1, (hds hz₂ hq₂).1, ?_⟩
      rw [(hds hz₁ hq₁).2, (hds hz₂ hq₂).2]
      exact isFutureCausal_dsHat_of_kle hq₁ hq₂ ((hr s₁ h₁).2 s₂ h₂ hlt)
    · exact dsLe_refl (hds hz₁ hq₁).1
  have hσc : ContinuousOn σ' (Icc 0 1) := (continuousOn_suspProj σ₀).comp hc fun t ht => by
    obtain ⟨a, -, hz⟩ := hcov t ht
    exact NNReal.coe_pos.1 (a.r_pos_of_mem_source hz)
  have h01' : σ' 0 = σ' 1 := by simp only [σ', h01]
  have hmem0 : ∀ δ > 0, (0 : ℝ) ∈ parWin 0 δ := fun δ hδ => ⟨⟨by linarith, by linarith⟩, h0I⟩
  have hmem1 : ∀ δ > 0, (1 : ℝ) ∈ parWin 1 δ := fun δ hδ => ⟨⟨by linarith, by linarith⟩, h1I⟩
  refine ⟨σ' ∘ Int.fract, ⟨hσc.comp_fract'' h01', fun t => ?_⟩, fun t => ?_, ?_⟩
  · -- the chords of the projection
    by_cases hft : Int.fract t = 0
    · have htz : t = (⌊t⌋ : ℝ) := by
        have := Int.floor_add_fract t; rw [hft, add_zero] at this; exact this.symm
      obtain ⟨δ₀, hδ₀, hw₀⟩ := hDS 0 h0I a₀ ha₀ hz₀
      obtain ⟨δ₁, hδ₁, hw₁⟩ := hDS 1 h1I a₀ ha₀ (h01 ▸ hz₀)
      set ε := min (min δ₀ δ₁) 1
      have hε : 0 < ε := lt_min (lt_min hδ₀ hδ₁) one_pos
      have hε0 : ε ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
      have hε1 : ε ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
      have hε2 : ε ≤ 1 := min_le_right _ _
      have hloc : ∀ t' ∈ Ioo (t - ε) (t + ε),
          (t ≤ t' ∧ Int.fract t' = t' - t ∧ t' - t ∈ parWin 0 δ₀) ∨
            (t' < t ∧ Int.fract t' = t' - t + 1 ∧ t' - t + 1 ∈ parWin 1 δ₁) := by
        intro t' ht'
        rcases le_or_gt t t' with h | h
        · refine Or.inl ⟨h, Int.fract_eq_iff.2 ⟨by linarith, by linarith [ht'.2], ⌊t⌋, ?_⟩, ?_⟩
          · rw [← htz]; ring
          · exact ⟨⟨by linarith, by linarith [ht'.2]⟩, by linarith, by linarith [ht'.2]⟩
        · refine Or.inr ⟨h, Int.fract_eq_iff.2 ⟨by linarith [ht'.1], by linarith, ⌊t⌋ - 1, ?_⟩,
            ?_⟩
          · push_cast; rw [← htz]; ring
          · exact ⟨⟨by linarith [ht'.1], by linarith⟩, by linarith [ht'.1], by linarith⟩
      refine ⟨a₀.chart, ⟨a₀, ha₀, rfl⟩, ε, hε, fun t₁ h₁ => ?_⟩
      have hsrc : σ' (Int.fract t₁) ∈ a₀.chart.source := by
        rcases hloc t₁ h₁ with ⟨-, e, hm⟩ | ⟨-, e, hm⟩
        · rw [e]; exact (hw₀ _ hm).1
        · rw [e]; exact (hw₁ _ hm).1
      refine ⟨hsrc, fun t₂ h₂ h12 => ?_⟩
      show DSLe (a₀.chart (σ' (Int.fract t₁))) (a₀.chart (σ' (Int.fract t₂)))
      rcases hloc t₁ h₁ with ⟨ht₁, e₁, hm₁⟩ | ⟨ht₁, e₁, hm₁⟩ <;>
        rcases hloc t₂ h₂ with ⟨ht₂, e₂, hm₂⟩ | ⟨ht₂, e₂, hm₂⟩ <;> rw [e₁, e₂]
      · exact (hw₀ _ hm₁).2.2 _ hm₂ (by linarith)
      · linarith
      · have hA := (hw₁ _ hm₁).2.2 1 (hmem1 δ₁ hδ₁) hm₁.2.2
        have hB := (hw₀ 0 (hmem0 δ₀ hδ₀)).2.2 _ hm₂ hm₂.2.1
        rw [← h01'] at hA
        exact dsLe_trans hA hB
      · exact (hw₁ _ hm₁).2.2 _ hm₂ (by linarith)
    · have hs0 : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm hft)
      have hs1 := Int.fract_lt_one t
      set s := Int.fract t
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
      obtain ⟨a, ha, hz⟩ := hcov s hsI
      obtain ⟨δ, hδ, hw⟩ := hDS s hsI a ha hz
      set ε := min δ (min s (1 - s))
      have hε : 0 < ε := lt_min hδ (lt_min hs0 (by linarith))
      have hεδ : ε ≤ δ := min_le_left _ _
      have hεs : ε ≤ s := (min_le_right _ _).trans (min_le_left _ _)
      have hεs' : ε ≤ 1 - s := (min_le_right _ _).trans (min_le_right _ _)
      have ht : t = (⌊t⌋ : ℝ) + s := (Int.floor_add_fract t).symm
      have hloc : ∀ t' ∈ Ioo (t - ε) (t + ε),
          Int.fract t' = t' - ⌊t⌋ ∧ t' - ⌊t⌋ ∈ parWin s δ := by
        intro t' ht'
        refine ⟨Int.fract_eq_iff.2 ⟨by linarith [ht'.1], by linarith [ht'.2], ⌊t⌋, by ring⟩,
          ⟨⟨by linarith [ht'.1], by linarith [ht'.2]⟩, by linarith [ht'.1], by linarith [ht'.2]⟩⟩
      refine ⟨a.chart, ⟨a, ha, rfl⟩, ε, hε, fun t₁ h₁ => ?_⟩
      obtain ⟨e₁, hm₁⟩ := hloc t₁ h₁
      refine ⟨by show σ' (Int.fract t₁) ∈ _; rw [e₁]; exact (hw _ hm₁).1, fun t₂ h₂ h12 => ?_⟩
      obtain ⟨e₂, hm₂⟩ := hloc t₂ h₂
      show DSLe (a.chart (σ' (Int.fract t₁))) (a.chart (σ' (Int.fract t₂)))
      rw [e₁, e₂]
      exact (hw _ hm₁).2.2 _ hm₂ (by linarith)
  · show σ' (Int.fract (t + 1)) = σ' (Int.fract t)
    rw [Int.fract_add_one]
  · -- the projection is not constant
    by_contra hcon
    push Not at hcon
    have hσ0 : ∀ s ∈ Icc (0 : ℝ) 1, σ' s = σ' 0 := fun s hs => by
      rcases hs.2.lt_or_eq with hlt | rfl
      · have := hcon s 0
        simp only [Function.comp, Int.fract_zero] at this
        rwa [Int.fract_eq_self.2 ⟨hs.1, hlt⟩] at this
      · exact h01'.symm
    have hconst := eq_zero_of_local_const (Γ := Γ) fun s hs => by
      obtain ⟨a, ha, hz⟩ := hcov s hs
      obtain ⟨δ, hδ, hr⟩ := hread s hs a ha hz
      refine ⟨δ, hδ, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
      have hz₁ := (hr s₁ h₁).1
      have hz₂ := (hr s₂ h₂).1
      have hp₁ := a.r_pos_of_mem_source hz₁
      have hp₂ := a.r_pos_of_mem_source hz₂
      set c := ((Γ s₂).r : ℝ) / ((Γ s₁).r : ℝ)
      have hcpos : 0 < c := div_pos hp₂ hp₁
      have hrad : a.radial (Γ s₂) = c • a.radial (Γ s₁) := by
        rw [(hπ hz₂).2, (hπ hz₁).2, smul_smul]
        have e : π (Γ s₂) = π (Γ s₁) := (hσ0 s₂ h₂.2).trans (hσ0 s₁ h₁.2).symm
        rw [e]; congr 1; simp only [c]; field_simp
      have hk := (hr s₁ h₁).2 s₂ h₂ h12
      rw [hrad] at hk
      have hc1 := eq_of_kle_smul (hdS s₁ h₁.2 a ha hz₁) hcpos hk
      rw [hc1, one_smul] at hrad
      exact (a.eq_of_radial_eq hz₁ hz₂ hrad).symm
    obtain ⟨s, hs, hne⟩ := hnc
    exact hne (hconst s hs)

/-- **`bbslem:CTC`, « only if », for the curves of the regular part** (every lifted `B`, every
`κ`): a closed causal curve of `e(Σ)` meeting no singular point avoids the closed future and past
cones of the vertex (trapping and the time function) and projects radially to a closed causal
curve of `Σ ∖ 𝒮`. -/
theorem bbslem_CTC_onlyIf_reg (κ : ℝ) (h : (B.kSuspStructure κ).HasRegCCC) :
    B.toSingular.HasCCC := by
  obtain ⟨Γ, ⟨hΓ, h01, s₁, hs₁, s₂, hs₂, hne⟩, hreg⟩ := h
  have hc := hΓ.1
  have hnc : ∃ s ∈ Icc (0 : ℝ) 1, Γ s ≠ Γ 0 := by
    by_contra hn
    push Not at hn
    exact hne ((hn s₁ hs₁).trans (hn s₂ hs₂).symm)
  have hcov : ∀ s ∈ Icc (0 : ℝ) 1, ∃ a ∈ B.atlas, Γ s ∈ (a.kConeChart κ).source := by
    intro s hs
    have := hreg s hs
    rw [← mem_compl_iff, ← (B.kSuspStructure κ).support_eq] at this
    obtain ⟨_, ⟨a, ha, rfl⟩, hz⟩ := mem_support.1 this
    exact ⟨a, ha, hz⟩
  have hread : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ B.atlas, Γ s ∈ (a.kConeChart κ).source →
      ∃ δ > 0, ∀ s₁ ∈ parWin s δ, Γ s₁ ∈ (a.kConeChart κ).source ∧ ∀ s₂ ∈ parWin s δ, s₁ < s₂ →
        KLe κ (kStraight κ (a.radial (Γ s₁))) (kStraight κ (a.radial (Γ s₂))) :=
    fun s hs a ha hz => B.exists_read hΓ hs (hreg s hs) ha hz
  have hFcl : IsClosed {v : 𝕄 | Causal.Flat.IsFutureCausal v} :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le Causal.Flat.continuous_minkQ continuous_const)
  by_cases hF : ∃ s ∈ Icc (0 : ℝ) 1, ∃ a ∈ B.atlas, Γ s ∈ (a.kConeChart κ).source ∧
      Causal.Flat.IsFutureCausal (a.radial (Γ s))
  · -- the future of the vertex traps the curve
    exact (B.false_of_cone κ Causal.Flat.IsFutureCausal (KLe κ) hFcl
      (fun g v => Causal.Flat.lorentz.isFutureCausal_apply_iff g.2)
      (fun v hv hv0 => eventually_kle_future hv hv0) hc h01 hnc hcov hread hF).elim
  by_cases hP : ∃ s ∈ Icc (0 : ℝ) 1, ∃ a ∈ B.atlas, Γ s ∈ (a.kConeChart κ).source ∧
      Causal.Flat.IsFutureCausal (-a.radial (Γ s))
  · -- the past of the vertex: the reversed curve
    exfalso
    have hI : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine B.false_of_cone κ (fun v => Causal.Flat.IsFutureCausal (-v)) (fun x y => KLe κ y x)
      (hFcl.preimage continuous_neg) (fun g v => by
        show Causal.Flat.IsFutureCausal (-((g : 𝕄 ≃ₗ[ℝ] 𝕄) v)) ↔ Causal.Flat.IsFutureCausal (-v)
        rw [← map_neg]; exact Causal.Flat.lorentz.isFutureCausal_apply_iff g.2)
      (fun v hv hv0 => eventually_kle_past hv hv0) (Γ := fun t => Γ (1 - t))
      (hc.comp (continuousOn_const.sub continuousOn_id) hI) (by simp [h01]) ?_
      (fun t ht => hcov _ (hI t ht)) ?_ ?_
    · obtain ⟨s, hs, hne⟩ := hnc
      exact ⟨1 - s, hI s hs, by simp only [sub_sub_cancel, sub_zero]; rw [← h01]; exact hne⟩
    · intro t ht a ha hz
      obtain ⟨δ, hδ, hr⟩ := hread (1 - t) (hI t ht) a ha hz
      have hm : ∀ x ∈ parWin t δ, 1 - x ∈ parWin (1 - t) δ := fun x hx =>
        ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, hI x hx.2⟩
      exact ⟨δ, hδ, fun t₁ h₁ => ⟨(hr _ (hm t₁ h₁)).1, fun t₂ h₂ h12 =>
        (hr _ (hm t₂ h₂)).2 _ (hm t₁ h₁) (by linarith)⟩⟩
    · obtain ⟨s, hs, a, ha, hz, hp⟩ := hP
      exact ⟨1 - s, hI s hs, a, ha, by simpa using hz, by simpa using hp⟩
  · -- the curve lies over the de Sitter region: project it
    refine B.hasCCC_of_dS κ hc h01 hnc hcov hread fun s hs a ha hz => ?_
    by_contra hq
    push Not at hq
    rcases le_total 0 (a.radial (Γ s)).1 with h | h
    · exact hF ⟨s, hs, a, ha, hz, h, hq⟩
    · exact hP ⟨s, hs, a, ha, hz, by simpa using h, by simpa using hq⟩

/-- **`bbslem:CTC` for the curves of the regular part**: `e(Σ)` has a closed causal curve meeting
no singular point iff `Σ` has a closed causal curve (every `B`, every `κ`). -/
theorem bbslem_CTC_iff_reg (κ : ℝ) :
    (B.kSuspStructure κ).HasRegCCC ↔ B.toSingular.HasCCC :=
  ⟨B.bbslem_CTC_onlyIf_reg κ, fun ⟨_, hγ⟩ => ⟨_, B.isClosedCurve_fEps κ hγ one_pos,
    fun s _ => fEps_notMem_sing κ hγ.1 one_pos s⟩⟩

/-- **The « Moreover », in the regular part**: if `Σ` has a closed causal curve, every
neighbourhood of the vertex of `e(Σ)` contains a closed causal curve meeting no singular point. -/
theorem bbslem_CTC_if_reg (κ : ℝ) (h : B.toSingular.HasCCC) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) {U : Set (Susp S)} (hU : U ∈ 𝓝 x) :
    ∃ Γ : ℝ → Susp S, (B.kSuspStructure κ).IsClosedCurve (KLe κ) Γ ∧
      (∀ s, Γ s ∉ (B.kSuspStructure κ).sing) ∧ ∀ s, Γ s ∈ U := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨δ, hδ, hU'⟩ := (Susp.hasBasis_nhds_O hx).mem_iff.1 hU
  obtain ⟨ε, hε, hball⟩ := B.exists_fEps_mem_ball hγ hδ
  exact ⟨_, B.isClosedCurve_fEps κ hγ hε, fun s => fEps_notMem_sing κ hγ.1 hε s,
    fun s => hU' (hball s)⟩

end LiftedSingularHSStructure

section Surface

variable {S : Type*} [TopologicalSpace S] {A : SingularHSStructure S}

/-- **`bbslem:CTC`, « only if », for every lifted structure of `Σ`.** -/
theorem bbslem_CTC_onlyIf_reg_of_toSingular (κ : ℝ) {B : LiftedSingularHSStructure S}
    (hB : B.toSingular = A) (h : (B.kSuspStructure κ).HasRegCCC) : A.HasCCC :=
  hB ▸ B.bbslem_CTC_onlyIf_reg κ h

/-- **`bbslem:CTC` for the curves of the regular part, for a paracompact singular HS-surface**
(DEC-253 (a)): `e(Σ)` exists, and it has a closed causal curve meeting no singular point iff `Σ` has
a closed causal curve. -/
theorem IsSingularHSSurface.bbslem_CTC_reg [ParacompactSpace S] (hA : IsSingularHSSurface S A)
    (κ : ℝ) :
    ∃ B : LiftedSingularHSStructure S, B.toSingular = A ∧ IsLiftedSingularHSSurface S B ∧
      ((B.kSuspStructure κ).HasRegCCC ↔ A.HasCCC) := by
  obtain ⟨B, hB, hl⟩ := hA.exists_lifted
  exact ⟨B, hB, hl, hB ▸ B.bbslem_CTC_iff_reg κ⟩

end Surface

/-! ## 5. Instances -/

/-- **Instance: a time-like line** (every `κ`): `e(𝔢(L))`, `L` time-like, has no closed causal
curve in its regular part (its de Sitter part has none, `hasCCC_iff_misner`). -/
theorem exists_timelike_not_hasRegCCC :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (a : ℝ),
      C.HasType (.timelike true a) ∧ ∀ κ : ℝ, ¬ (Δ.liftedSusp.kSuspStructure κ).HasRegCCC := by
  obtain ⟨L, _, C, Δ, a, ht, hp, -⟩ := exists_timelike_line_futpast
  refine ⟨L, inferInstance, C, Δ, a, ht, fun κ h => ?_⟩
  have := Δ.liftedSusp.bbslem_CTC_onlyIf_reg κ h
  rw [Δ.toSingular_liftedSusp] at this
  exact Δ.not_hasCCC_of_timelike hp this

/-- **Instance: a Misner line** (every `κ`): `e(𝔢(L))`, `L` Misner, has a closed causal curve in
its regular part, inside every neighbourhood of the vertex (l.1059–1063). -/
theorem exists_misner_hasRegCCC :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType .misner ∧ (Susp.O : Set (Susp (BiSusp L))).Nonempty ∧
        ∀ κ : ℝ, (Δ.liftedSusp.kSuspStructure κ).HasRegCCC ∧
          ∀ x ∈ (Susp.O : Set (Susp (BiSusp L))), ∀ U ∈ 𝓝 x, ∃ Γ : ℝ → Susp (BiSusp L),
            (Δ.liftedSusp.kSuspStructure κ).IsClosedCurve (KLe κ) Γ ∧
              (∀ s, Γ s ∉ (Δ.liftedSusp.kSuspStructure κ).sing) ∧ ∀ s, Γ s ∈ U := by
  obtain ⟨L, _, C, Δ, hC, -, -, hccc⟩ := exists_misner_futpast
  haveI := C.nonempty
  have h : Δ.liftedSusp.toSingular.HasCCC := by rw [Δ.toSingular_liftedSusp]; exact hccc
  exact ⟨L, inferInstance, C, Δ, hC, ⟨Susp.mk (BiSusp.north L, 0), rfl⟩, fun κ =>
    ⟨(Δ.liftedSusp.bbslem_CTC_iff_reg κ).2 h, fun x hx U hU =>
      Δ.liftedSusp.bbslem_CTC_if_reg κ h hx hU⟩⟩

end GX
