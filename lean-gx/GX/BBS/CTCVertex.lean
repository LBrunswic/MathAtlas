import GX.BBS.FutPast
import GX.BBS.LiftExistence

/-!
# BBS § 3.6, `bbslem:CTC`, the « if » half: a closed causal curve of `Σ` gives closed causal curves of `e(Σ)` inside every neighbourhood of its vertex, at every κ; time-like curves give time-like ones, and a Misner line has CTCs at its vertex

Target `T-bbs-ctc-if` (`roadmap/roadmap.toml`; DEC-213, DEC-214, DEC-252, DEC-253 (a)). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.1059–1063 and l.1066–1101. Imports the strict
`GX.BBS.FutPast` (curves of a singular κ-spacetime, `KLe`, `KLt`; with `GX.BBS.HSFutPast`,
`GX.BBS.HSCausal`, `GX.BBS.SingularAdS`) and `GX.BBS.LiftExistence`. 0 `sorry`, standard axioms only.

* `bbslem:CTC` — `colI_v1.tex:1066` — partial, unmarked: the « if » half and its « Moreover » are
  proved for every lifted singular HS-structure `B` and every `κ`
  (`GX.LiftedSingularHSStructure.bbslem_CTC_if`), so for every paracompact singular HS-surface
  (`GX.IsSingularHSSurface.bbslem_CTC_if`, DEC-253 (a)), in the readings of SCOPE (a)–(b); the
  « only if » half (l.1095–1099) is not here (target T-bbs-ctc).

> Let $\Sigma$ be a singular HS-surface. Then the singular AdS-manifold $e(\Sigma)$ contains closed
> causal curves (CCC in short) if and only if the de Sitter region of $\Sigma$ contains CCC.
> Moreover, if it is the case, every neighborhood of the vertex of $e(\Sigma)$ contains a CCC of
> arbitrarly small length. (l.1067–1070)
>
> For any real number $\epsilon$, let $f_\epsilon: \dS^2_{\bar{p}} \to e(\dS^2_{\bar{p}})$ be the map
> associating to $v$ in the de Sitter region the point at distance $\epsilon$ to $\bar{p}$ on the
> space-like geodesic $r(v)$. (l.1088–1089)
>
> Since $\lambda(\epsilon)$ tends to $0$ with $\epsilon$, it follows that if $\Sigma$ has a CCC, then
> $e(\Sigma)$ has a CCC of arbitrarily short length. (l.1093–1094)
>
> Besides, any neighborhood of such a point contains closed time-like curves (CTC in short).
> (l.1059–1060)

## Main declarations

* **The computation** (every `κ`): `GX.kle_kStraight_of_minkQ_eq`: two points `u₁, u₂` of the
  hyperboloid `{Q = c}` of `ℝ^{1,2}`, `c ≥ 0`, with `u₂ − u₁` future causal, straightened by `Ξ_κ`,
  are `KLe κ`-related as soon as they are close (the two inequalities `hP`, `hT`, automatic near
  the diagonal; `hP` is the first conjugate point, `hT` only matters for `κ > 0`); its time-like form
  `GX.klt_kStraight_of_minkQ_eq`. The metric of the tangent part is `−M²(b − c)(1 + P)`.
* **Closed curves of a singular κ-spacetime**: `GX.SingularChartStructure.IsClosedCurve A R γ`
  (an `R`-curve on `[0, 1]` of FutPast, `γ 0 = γ 1`, not constant on `[0, 1]`; `R = KLe κ`: causal,
  `R = KLt κ`: time-like), `GX.SingularChartStructure.HasCCC`.
* **`f_ε`** (l.1088): `GX.LiftedSingularHSStructure.fEps B ε σ = [σ, ε / √Q(V(σ))]`, the point of
  the ray over `σ` whose lift has Minkowski norm `ε`; in a cone chart it is `Ξ_κ(ε · σ̂)`, `σ̂` the
  point of `σ` on `{Q = 1}` (`kConeChart_fEps`; `liftQ` is `Q(V(σ))`, chart-independent:
  `liftQ_eq`). At `κ = −1` it is the point at AdS distance `asinh ε` from `p̄`.
* **The « if » half**: `isClosedCurve_fEps` (a CCC `γ` of `Σ` gives the CCC `f_ε ∘ γ` of `e(Σ)`,
  every `ε > 0`, every `κ`), through `regClause_fEps_of` (one construction for both relations);
  `exists_fEps_mem_ball` (`f_ε ∘ γ` in `{r < δ}` for `ε` small); **`bbslem_CTC_if`**,
  `hasCCC_kSuspStructure`, `GX.bbslem_CTC_if_of_toSingular` (every `B` with `B.toSingular = A`),
  `GX.IsSingularHSSurface.bbslem_CTC_if` (paracompact `Σ`, through lift existence).
* **Time-like**: `GX.DSLt`, `GX.SingularHSStructure.IsFutureTimelikeCurve`, `…IsClosedTimelikeCurve`,
  `…HasCTC` (`HasCTC.hasCCC`); `LiftedSingularHSStructure.isClosedCurve_fEps_lt`, `ctc_near_vertex`.
* **Instance, l.1059–1063**: `GX.GammaLinkCircle.DevData.hasCTC_of_misner` (the curve of HSCausal's
  `hasCCC_of_misner` is time-like: `dsLt_yPt`, `hyperbola_sq_lt`, `isFutureTimelike_frame`);
  `…ccc_near_vertex_of_misner`, `…ctc_near_vertex_of_misner`; `GX.exists_misner_ctc_near_vertex`
  (a Misner circle exists, the vertex exists, and every neighbourhood of it contains a CTC and a CCC
  of `e(𝔢(L))`, every `κ`).

## Hypothesis checklist

| BBS | here |
|---|---|
| `Σ` a singular HS-surface (l.1067) | ✓ any lifted singular HS-structure `B` (no surface hypothesis used); for the surface-level corollary `IsSingularHSSurface.bbslem_CTC_if`, ⚠ strengthened (DEC-253 (a): paracompact; lift existence) |
| `e(Σ)` (l.1067) | ✓ `B.kSuspStructure κ` of SingularAdS (DEC-251/252), every `κ` (DEC-214); the paper's `κ = −1` included |
| « the de Sitter region of `Σ` contains CCC » (l.1068) | ⚠ reading: `B.toSingular.HasCCC` (HSCausal's CCC, in `Σ ∖ 𝒮`, read in `dS²` by its charts), SCOPE (a) |
| « contains CCC » (l.1067) | ✓ `(B.kSuspStructure κ).HasCCC`, FutPast's causal curves (`KLe κ`), closed on `[0, 1]` |
| « every neighborhood of the vertex » (l.1069) | ✓ every `U ∈ 𝓝 x`, `x ∈ Susp.O`; the curve lies in `U` |
| « of arbitrarly small length » (l.1070) | ⚠ reading (DEC-213): read here as « inside every neighbourhood of the vertex », SCOPE (b); with a Lorentzian length (DEC-333), for `Σ` a lifted singular HS-surface and `κ = −1`: `GX.BBS.CTCOwn` |
| « for any real number `ε` » (l.1088) | ⚠ `ε > 0` (imprecise as printed: `ε = 0` is the vertex, `ε < 0` no point) |
| CTCs near a Misner point (l.1059–1060) | ✓ at the vertex of `e(𝔢(L))`, every `κ`; ⚠ other points of the line not here, SCOPE (c) |

## SCOPE (disclosed)

* **(a) CCCs of `Σ`.** The hypothesis is HSCausal's `HasCCC`: a CCC of the regular part, read in
  the charts as a future causal curve of `dS²` (so it lies in the de Sitter region). A causal curve of
  `Σ` through singular points of `𝒮` is not counted here; for these, `κ = −1`, `Σ` a lifted singular
  HS-surface: `GX.LiftedSingularHSStructure.bbslem_CTC` (`GX.BBS.CTCOwn`).
* **(b) Length.** l.1090–1094 measure the length of `f_ε ∘ γ` by the conformal factor `λ(ε)`; the
  singular κ-structures carry charts, not a metric, so « arbitrarily small length » is read as
  « inside every neighbourhood of the vertex » (the reading the planner took, DEC-213); at `κ = −1`
  `f_ε` is the point at distance `asinh ε` on `r(v)`, the paper's `f_{asinh ε}`.
* **(c) Not here.** The « only if » half (the radial projection l.1095–1099; T-bbs-ctc); that the
  image of `f_ε` is locally a rescaled de Sitter space (l.1089–1092: only its causal consequence is
  proved); CTCs at points of a Misner line other than the vertex (the centring translation `centrePH`
  of SingularLines does not carry curves yet, FutPast SCOPE (c)).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The computation: a causal curve on a hyperboloid of `ℝ^{1,2}`, straightened -/

/-- **The key computation** (every `κ`): a future causal chord of the hyperboloid `{Q = c}`,
straightened, is `KLe κ`, near the diagonal. -/
theorem kle_kStraight_of_minkQ_eq {κ c : ℝ} (hc : 0 ≤ c) {u₁ u₂ : 𝕄}
    (h₁ : Causal.Flat.minkQ u₁ = c) (h₂ : Causal.Flat.minkQ u₂ = c)
    (hf : Causal.Flat.IsFutureCausal (u₂ - u₁))
    (hP : -2 < κ * kStrM (κ * c) ^ 2 * (Causal.Flat.minkB u₁ u₂ - c))
    (hT : κ * kStrM (κ * c) ^ 2 * |u₁.1| * (u₂ - u₁).1 ≤ 2) :
    KLe κ (kStraight κ u₁) (kStraight κ u₂) := by
  set X := kStrX (κ * c) with hXdef
  set M := kStrM (κ * c) with hMdef
  have hXM : X ^ 2 + M ^ 2 * (κ * c) = 1 := kStrX_sq_add _
  have e₁ : kStraight κ u₁ = (X, M • u₁) := by simp only [kStraight, h₁, hXdef, hMdef]
  have e₂ : kStraight κ u₂ = (X, M • u₂) := by simp only [kStraight, h₂, hXdef, hMdef]
  rw [e₁, e₂]
  set b := Causal.Flat.minkB u₁ u₂ with hb
  have hQ : ∀ v w : 𝕄, Causal.Flat.minkQ (v - w) =
      Causal.Flat.minkQ v - 2 * Causal.Flat.minkB v w + Causal.Flat.minkQ w := fun v w => by
    simp only [Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_sub_left,
      Causal.Flat.minkB_sub_right]
    rw [Causal.Flat.minkB_comm w v]; ring
  have hQd : Causal.Flat.minkQ (u₂ - u₁) = 2 * c - 2 * b := by
    rw [hQ, h₁, h₂, Causal.Flat.minkB_comm, ← hb]; ring
  have hD : c ≤ b := by have := hf.2; rw [hQd] at this; linarith
  set m := M ^ 2 with hm
  have hm0 : 0 ≤ m := sq_nonneg M
  set P := 1 + κ * m * (b - c) with hPdef
  have hPol : kPolar κ ((X, M • u₁) : KAmb 2) (X, M • u₂) = P := by
    simp only [kPolar, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right]
    rw [← hb, hPdef, hm]; linear_combination hXM
  refine ⟨by rw [hPol]; linarith, ?_, ?_⟩
  · unfold kMetric
    rw [hPol]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_smul]
    have e3 : M • u₂ - (P * M) • u₁ = M • (u₂ - P • u₁) := by
      rw [smul_sub, smul_smul, mul_comm P M]
    rw [e3, Causal.Flat.minkQ_smul, hQ, Causal.Flat.minkQ_smul, Causal.Flat.minkB_smul_right, h₁, h₂,
      Causal.Flat.minkB_comm, ← hb]
    have h1 : (X - P * X) ^ 2 / κ = X ^ 2 * κ * m ^ 2 * (b - c) ^ 2 := by
      rcases eq_or_ne κ 0 with h0 | h0
      · simp [hPdef, h0]
      · rw [div_eq_iff h0, show X - P * X = X * (1 - P) by ring, mul_pow]
        simp only [hPdef]; ring
    rw [h1, ← hm]
    have hX2 : X ^ 2 = 1 - m * (κ * c) := by rw [hm]; linarith
    rw [hX2]
    have : (1 - m * (κ * c)) * κ * m ^ 2 * (b - c) ^ 2 + m * (c - 2 * (P * b) + P ^ 2 * c) =
        -(m * (b - c)) * (1 + P) := by simp only [hPdef]; ring
    rw [this]
    have : 0 ≤ (m * (b - c)) * (1 + P) :=
      mul_nonneg (mul_nonneg hm0 (by linarith)) (by simp only [hPdef]; linarith)
    linarith
  · rw [hPol]
    have ht := hf.1
    simp only [Prod.fst_sub] at ht
    unfold kTime
    split_ifs with hκ
    · simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hy : κ * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hκ hc
      have hX0 : 0 ≤ X := by rw [hXdef, kStrX_of_nonpos hy]; exact Real.sqrt_nonneg _
      have : X * (M * u₂.1 - P * (M * u₁.1)) - (X - P * X) * (M * u₁.1) =
          X * M * (u₂.1 - u₁.1) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg hX0 (kStrM_pos _).le) ht
    · have hκ : 0 < κ := not_le.1 hκ
      simp only [Prod.snd_sub, Prod.smul_snd, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      -- `M (Δt − κ m (b − c) u₁ₜ)`
      have hbc : b - c ≤ (u₂.1 - u₁.1) ^ 2 / 2 := by
        have hq : Causal.Flat.minkQ (u₂ - u₁) = -(u₂.1 - u₁.1) ^ 2 + ‖(u₂ - u₁).2‖ ^ 2 := by
          simp [Causal.Flat.minkQ]
        rw [hQd] at hq
        nlinarith [sq_nonneg ‖(u₂ - u₁).2‖]
      have hT' : κ * m * |u₁.1| * (u₂.1 - u₁.1) ≤ 2 := by
        simpa [hm, Prod.fst_sub] using hT
      have hk : 0 ≤ κ * m := mul_nonneg hκ.le hm0
      have key : κ * m * (b - c) * u₁.1 ≤ u₂.1 - u₁.1 := by
        have h1 : κ * m * (b - c) * u₁.1 ≤ κ * m * (b - c) * |u₁.1| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hk (by linarith))
        have h2 : κ * m * (b - c) * |u₁.1| ≤ κ * m * ((u₂.1 - u₁.1) ^ 2 / 2) * |u₁.1| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbc hk) (abs_nonneg _)
        have h3 : κ * m * ((u₂.1 - u₁.1) ^ 2 / 2) * |u₁.1| =
            (κ * m * |u₁.1| * (u₂.1 - u₁.1)) * (u₂.1 - u₁.1) / 2 := by ring
        have h4 : (κ * m * |u₁.1| * (u₂.1 - u₁.1)) * (u₂.1 - u₁.1) ≤ 2 * (u₂.1 - u₁.1) :=
          mul_le_mul_of_nonneg_right hT' ht
        linarith
      have : M * u₂.1 - P * (M * u₁.1) = M * ((u₂.1 - u₁.1) - κ * m * (b - c) * u₁.1) := by
        simp only [hPdef]; ring
      rw [this]
      exact mul_nonneg (kStrM_pos _).le (by linarith)

/-- **The key computation, chronological form**: a future time-like chord gives `KLt`. -/
theorem klt_kStraight_of_minkQ_eq {κ c : ℝ} (hc : 0 ≤ c) {u₁ u₂ : 𝕄}
    (h₁ : Causal.Flat.minkQ u₁ = c) (h₂ : Causal.Flat.minkQ u₂ = c)
    (hf : Causal.Flat.IsFutureTimelike (u₂ - u₁))
    (hP : -2 < κ * kStrM (κ * c) ^ 2 * (Causal.Flat.minkB u₁ u₂ - c))
    (hT : κ * kStrM (κ * c) ^ 2 * |u₁.1| * (u₂ - u₁).1 < 2) :
    KLt κ (kStraight κ u₁) (kStraight κ u₂) := by
  set X := kStrX (κ * c) with hXdef
  set M := kStrM (κ * c) with hMdef
  have hXM : X ^ 2 + M ^ 2 * (κ * c) = 1 := kStrX_sq_add _
  have e₁ : kStraight κ u₁ = (X, M • u₁) := by simp only [kStraight, h₁, hXdef, hMdef]
  have e₂ : kStraight κ u₂ = (X, M • u₂) := by simp only [kStraight, h₂, hXdef, hMdef]
  rw [e₁, e₂]
  set b := Causal.Flat.minkB u₁ u₂ with hb
  have hQ : ∀ v w : 𝕄, Causal.Flat.minkQ (v - w) =
      Causal.Flat.minkQ v - 2 * Causal.Flat.minkB v w + Causal.Flat.minkQ w := fun v w => by
    simp only [Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_sub_left,
      Causal.Flat.minkB_sub_right]
    rw [Causal.Flat.minkB_comm w v]; ring
  have hQd : Causal.Flat.minkQ (u₂ - u₁) = 2 * c - 2 * b := by
    rw [hQ, h₁, h₂, Causal.Flat.minkB_comm, ← hb]; ring
  have hD : c < b := by have := hf.2; rw [hQd] at this; linarith
  set m := M ^ 2 with hm
  have hm0 : 0 < m := pow_pos (kStrM_pos _) 2
  set P := 1 + κ * m * (b - c) with hPdef
  have hPol : kPolar κ ((X, M • u₁) : KAmb 2) (X, M • u₂) = P := by
    simp only [kPolar, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right]
    rw [← hb, hPdef, hm]; linear_combination hXM
  refine ⟨by rw [hPol]; linarith, ?_, ?_⟩
  · unfold kMetric
    rw [hPol]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_smul]
    have e3 : M • u₂ - (P * M) • u₁ = M • (u₂ - P • u₁) := by
      rw [smul_sub, smul_smul, mul_comm P M]
    rw [e3, Causal.Flat.minkQ_smul, hQ, Causal.Flat.minkQ_smul, Causal.Flat.minkB_smul_right, h₁, h₂,
      Causal.Flat.minkB_comm, ← hb]
    have h1 : (X - P * X) ^ 2 / κ = X ^ 2 * κ * m ^ 2 * (b - c) ^ 2 := by
      rcases eq_or_ne κ 0 with h0 | h0
      · simp [hPdef, h0]
      · rw [div_eq_iff h0, show X - P * X = X * (1 - P) by ring, mul_pow]
        simp only [hPdef]; ring
    rw [h1, ← hm]
    have hX2 : X ^ 2 = 1 - m * (κ * c) := by rw [hm]; linarith
    rw [hX2]
    have : (1 - m * (κ * c)) * κ * m ^ 2 * (b - c) ^ 2 + m * (c - 2 * (P * b) + P ^ 2 * c) =
        -(m * (b - c)) * (1 + P) := by simp only [hPdef]; ring
    rw [this]
    have : 0 < (m * (b - c)) * (1 + P) :=
      mul_pos (mul_pos hm0 (by linarith)) (by simp only [hPdef]; linarith)
    linarith
  · rw [hPol]
    have ht := hf.1
    simp only [Prod.fst_sub] at ht
    have ht' : 0 < u₂.1 - u₁.1 := by linarith
    unfold kTime
    split_ifs with hκ
    · simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hy : κ * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hκ hc
      have hX0 : 0 < X := by
        rw [hXdef, kStrX_of_nonpos hy]; exact Real.sqrt_pos.2 (by linarith)
      have : X * (M * u₂.1 - P * (M * u₁.1)) - (X - P * X) * (M * u₁.1) =
          X * M * (u₂.1 - u₁.1) := by ring
      rw [this]
      exact mul_pos (mul_pos hX0 (kStrM_pos _)) ht'
    · have hκ : 0 < κ := not_le.1 hκ
      simp only [Prod.snd_sub, Prod.smul_snd, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      have hbc : b - c ≤ (u₂.1 - u₁.1) ^ 2 / 2 := by
        have hq : Causal.Flat.minkQ (u₂ - u₁) = -(u₂.1 - u₁.1) ^ 2 + ‖(u₂ - u₁).2‖ ^ 2 := by
          simp [Causal.Flat.minkQ]
        rw [hQd] at hq
        nlinarith [sq_nonneg ‖(u₂ - u₁).2‖]
      have hT' : κ * m * |u₁.1| * (u₂.1 - u₁.1) < 2 := by
        simpa [hm, Prod.fst_sub] using hT
      have hk : 0 ≤ κ * m := mul_nonneg hκ.le hm0.le
      have key : κ * m * (b - c) * u₁.1 < u₂.1 - u₁.1 := by
        have h1 : κ * m * (b - c) * u₁.1 ≤ κ * m * (b - c) * |u₁.1| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hk (by linarith))
        have h2 : κ * m * (b - c) * |u₁.1| ≤ κ * m * ((u₂.1 - u₁.1) ^ 2 / 2) * |u₁.1| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbc hk) (abs_nonneg _)
        have h3 : κ * m * ((u₂.1 - u₁.1) ^ 2 / 2) * |u₁.1| =
            (κ * m * |u₁.1| * (u₂.1 - u₁.1)) * (u₂.1 - u₁.1) / 2 := by ring
        have h4 : (κ * m * |u₁.1| * (u₂.1 - u₁.1)) * (u₂.1 - u₁.1) < 2 * (u₂.1 - u₁.1) :=
          mul_lt_mul_of_pos_right hT' ht'
        linarith
      have : M * u₂.1 - P * (M * u₁.1) = M * ((u₂.1 - u₁.1) - κ * m * (b - c) * u₁.1) := by
        simp only [hPdef]; ring
      rw [this]
      exact mul_pos (kStrM_pos _) (by linarith)

/-! ## 2. Closed causal curves of a singular κ-spacetime -/

section Closed

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

/-- **A closed `R`-curve** of a singular κ-spacetime: an `R`-curve on `[0, 1]` (FutPast),
closed, not constant. -/
def SingularChartStructure.IsClosedCurve (A : SingularKStructure κ M) (R : KAmb 2 → KAmb 2 → Prop)
    (γ : ℝ → M) : Prop :=
  A.IsCurve R γ ∧ γ 0 = γ 1 ∧ ∃ s₁ ∈ Icc (0 : ℝ) 1, ∃ s₂ ∈ Icc (0 : ℝ) 1, γ s₁ ≠ γ s₂

/-- **`M` has a closed causal curve.** -/
def SingularChartStructure.HasCCC (A : SingularKStructure κ M) : Prop :=
  ∃ γ : ℝ → M, A.IsClosedCurve (KLe κ) γ

end Closed

/-! ## 3. The map `f_ε` -/

theorem continuousAt_dsHat {τ : HS 2} (hτ : τ ∈ HS.piece 2 .deSitter) : ContinuousAt dsHat τ := by
  have hq : 0 < Causal.Flat.minkQ (τ : 𝕄) := hτ
  unfold dsHat
  exact ((Real.continuous_sqrt.comp (Causal.Flat.continuous_minkQ.comp
    continuous_subtype_val)).continuousAt.inv₀ (Real.sqrt_pos.2 hq).ne').smul
    continuous_subtype_val.continuousAt

theorem isFutureCausal_smul_of_pos {v : 𝕄} (hv : Causal.Flat.IsFutureCausal v) {c : ℝ} (hc : 0 < c) :
    Causal.Flat.IsFutureCausal (c • v) := by
  refine ⟨?_, ?_⟩
  · simp only [Prod.smul_fst, smul_eq_mul]
    exact mul_nonneg hc.le hv.1
  · rw [Causal.Flat.minkQ_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hv.2



namespace LiftedSingularHSStructure

variable {S : Type*} [TopologicalSpace S] (B : LiftedSingularHSStructure S)

open Classical in
/-- **`Q(V(σ))`**, the Minkowski square of the lift of `σ` in any lifted chart at `σ` (`liftQ_eq`:
chart-independent, the lifts changing by `SO₀(1,2)`); `1` on `𝒮`, where it is not used. -/
def liftQ (σ : S) : ℝ :=
  if h : ∃ a ∈ B.atlas, σ ∈ a.chart.source then Causal.Flat.minkQ ((Classical.choose h).lift σ)
  else 1

theorem liftQ_eq {a : LiftedChart S} (ha : a ∈ B.atlas) {σ : S} (hσ : σ ∈ a.chart.source) :
    B.liftQ σ = Causal.Flat.minkQ (a.lift σ) := by
  have h : ∃ a ∈ B.atlas, σ ∈ a.chart.source := ⟨a, ha, hσ⟩
  unfold liftQ
  rw [dif_pos h]
  obtain ⟨hb, hbσ⟩ := Classical.choose_spec h
  obtain ⟨g, hg⟩ := B.compatible _ hb a ha σ ⟨hbσ, hσ⟩
  rw [hg.self_of_nhds, Causal.Flat.lorentz.minkQ_apply g.2]

/-- **`f_ε`** (l.1088): the point `[σ, ε / √Q(V(σ))]` of the ray over `σ` whose lift has
Minkowski norm `ε`; in a cone chart, `Ξ_κ(ε σ̂)` (`kConeChart_fEps`). -/
def fEps (ε : ℝ) (σ : S) : Susp S := Susp.mk (σ, Real.toNNReal (ε / √(B.liftQ σ)))

theorem kConeChart_fEps (κ : ℝ) {a : LiftedChart S} (ha : a ∈ B.atlas) {σ : S}
    (hσ : σ ∈ a.chart.source) {ε : ℝ} (hε : 0 ≤ ε) :
    (a.kConeChart κ (B.fEps ε σ) : KAmb 2) = kStraight κ (ε • dsHat (a.chart σ)) := by
  rw [fEps, LiftedChart.kConeChart_mk]
  simp only
  rw [Real.coe_toNNReal _ (div_nonneg hε (Real.sqrt_nonneg _)), B.liftQ_eq ha hσ]
  congr 1
  have hl : a.lift σ = ‖a.lift σ‖ • ((a.chart σ : HS 2) : 𝕄) := a.lift_eq σ hσ
  have hn : 0 < ‖a.lift σ‖ := norm_pos_iff.2 (a.lift_ne σ hσ)
  have hq : Causal.Flat.minkQ (a.lift σ) =
      ‖a.lift σ‖ ^ 2 * Causal.Flat.minkQ ((a.chart σ : HS 2) : 𝕄) := by
    have := congrArg Causal.Flat.minkQ hl
    rwa [Causal.Flat.minkQ_smul] at this
  rw [hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le, dsHat, smul_smul]
  conv_lhs => arg 2; rw [hl]
  rw [smul_smul]
  congr 1
  rcases eq_or_ne (√(Causal.Flat.minkQ ((a.chart σ : HS 2) : 𝕄))) 0 with h0 | h0
  · simp [h0]
  · field_simp

theorem liftQ_pos {a : LiftedChart S} (ha : a ∈ B.atlas) {σ : S} (hσ : σ ∈ a.chart.source)
    (hds : a.chart σ ∈ HS.piece 2 .deSitter) : 0 < B.liftQ σ := by
  have hl : a.lift σ = ‖a.lift σ‖ • ((a.chart σ : HS 2) : 𝕄) := a.lift_eq σ hσ
  have hn : 0 < ‖a.lift σ‖ := norm_pos_iff.2 (a.lift_ne σ hσ)
  have hq : Causal.Flat.minkQ (a.lift σ) =
      ‖a.lift σ‖ ^ 2 * Causal.Flat.minkQ ((a.chart σ : HS 2) : 𝕄) := by
    have := congrArg Causal.Flat.minkQ hl
    rwa [Causal.Flat.minkQ_smul] at this
  rw [B.liftQ_eq ha hσ, hq]
  exact mul_pos (pow_pos hn 2) hds

theorem continuousAt_liftQ {a : LiftedChart S} (ha : a ∈ B.atlas) {σ : S}
    (hσ : σ ∈ a.chart.source) : ContinuousAt B.liftQ σ := by
  have hc : ContinuousAt (fun τ => Causal.Flat.minkQ (a.lift τ)) σ :=
    Causal.Flat.continuous_minkQ.continuousAt.comp
      (a.continuousOn_lift.continuousAt (a.chart.open_source.mem_nhds hσ))
  refine hc.congr ?_
  filter_upwards [a.chart.open_source.mem_nhds hσ] with τ hτ
  exact (B.liftQ_eq ha hτ).symm

variable {B} in
/-- A future causal curve of `B.toSingular`, read in a lifted chart of `B`. -/
theorem exists_lifted_window {γ : ℝ → S} (hγ : B.toSingular.IsFutureCausalCurve γ) (s : ℝ) :
    ∃ a ∈ B.atlas, ∃ δ > 0, ∀ s₁ ∈ Ioo (s - δ) (s + δ), γ s₁ ∈ a.chart.source ∧
      ∀ s₂ ∈ Ioo (s - δ) (s + δ), s₁ ≤ s₂ → DSLe (a.chart (γ s₁)) (a.chart (γ s₂)) := by
  obtain ⟨_, ⟨a, ha, rfl⟩, δ, hδ, h⟩ := hγ.2 s
  exact ⟨a, ha, δ, hδ, h⟩

variable {B} in
theorem exists_lifted_at {γ : ℝ → S} (hγ : B.toSingular.IsFutureCausalCurve γ) (s : ℝ) :
    ∃ a ∈ B.atlas, γ s ∈ a.chart.source ∧ a.chart (γ s) ∈ HS.piece 2 .deSitter := by
  obtain ⟨a, ha, δ, hδ, h⟩ := exists_lifted_window hγ s
  have hs : s ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  exact ⟨a, ha, (h s hs).1, ((h s hs).2 s hs le_rfl).1⟩

variable {B} in
theorem continuous_liftQ_comp {γ : ℝ → S} (hγ : B.toSingular.IsFutureCausalCurve γ) :
    Continuous fun s => B.liftQ (γ s) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  obtain ⟨a, ha, hs, -⟩ := exists_lifted_at hγ s
  exact (B.continuousAt_liftQ ha hs).comp hγ.1.continuousAt

variable {B} in
theorem liftQ_comp_pos {γ : ℝ → S} (hγ : B.toSingular.IsFutureCausalCurve γ) (s : ℝ) :
    0 < B.liftQ (γ s) := by
  obtain ⟨a, ha, hs, hds⟩ := exists_lifted_at hγ s
  exact B.liftQ_pos ha hs hds

theorem fEps_mem_source {a : LiftedChart S} {σ : S} (hσ : σ ∈ a.chart.source) (κ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hq : 0 < B.liftQ σ) : B.fEps ε σ ∈ (a.kConeChart κ).source := by
  rw [LiftedChart.kConeChart_source]
  exact ⟨_, ⟨hσ, show (0 : ℝ≥0) < _ from Real.toNNReal_pos.2 (div_pos hε (Real.sqrt_pos.2 hq))⟩,
    rfl⟩

variable {B} in
/-- **The regular clause of `f_ε ∘ γ`, for any relation**: a curve of `Σ` whose chords, read in
lifted charts on the hyperboloid `{Q = 1}`, satisfy a scale-invariant relation `Rm` of `ℝ^{1,2}`,
and a relation `R` of `X_κ` which the straightened chords of `{Q = ε²}` satisfy near the diagonal
(`hkey`), give the regular clause of `R` at every parameter. -/
theorem regClause_fEps_of (κ : ℝ) (R : KAmb 2 → KAmb 2 → Prop) (Rm : 𝕄 → Prop)
    (hRm : ∀ v, Rm v → ∀ c : ℝ, 0 < c → Rm (c • v)) {ε : ℝ} (hε : 0 < ε)
    (hkey : ∀ u₁ u₂ : 𝕄, Causal.Flat.minkQ u₁ = ε ^ 2 → Causal.Flat.minkQ u₂ = ε ^ 2 →
      Rm (u₂ - u₁) → -2 < κ * kStrM (κ * ε ^ 2) ^ 2 * (Causal.Flat.minkB u₁ u₂ - ε ^ 2) →
      κ * kStrM (κ * ε ^ 2) ^ 2 * |u₁.1| * (u₂ - u₁).1 < 2 → R (kStraight κ u₁) (kStraight κ u₂))
    {γ : ℝ → S} (hc : Continuous γ)
    (hw₀ : ∀ s, ∃ a ∈ B.atlas, ∃ δ > 0, ∀ s₁ ∈ Ioo (s - δ) (s + δ), γ s₁ ∈ a.chart.source ∧
      a.chart (γ s₁) ∈ HS.piece 2 .deSitter ∧ ∀ s₂ ∈ Ioo (s - δ) (s + δ), s₁ < s₂ →
        Rm (dsHat (a.chart (γ s₂)) - dsHat (a.chart (γ s₁)))) (s : ℝ) :
    (B.kSuspStructure κ).RegClause R (fun t => B.fEps ε (γ t)) s := by
  obtain ⟨a, ha, δ₁, hδ₁, hw⟩ := hw₀ s
  have hs : s ∈ Ioo (s - δ₁) (s + δ₁) := ⟨by linarith, by linarith⟩
  have hds : a.chart (γ s) ∈ HS.piece 2 .deSitter := (hw s hs).2.1
  set u : ℝ → 𝕄 := fun t => ε • dsHat (a.chart (γ t)) with hu
  have hcχ : ContinuousAt (fun t => a.chart (γ t)) s :=
    (a.chart.continuousAt (hw s hs).1).comp hc.continuousAt
  have hcd : ContinuousAt (fun t => dsHat (a.chart (γ t))) s :=
    ContinuousAt.comp (g := dsHat) (f := fun t => a.chart (γ t)) (continuousAt_dsHat hds) hcχ
  have hcu : ContinuousAt u s := continuousAt_const.smul hcd
  have hcB : Continuous fun p : 𝕄 × 𝕄 => Causal.Flat.minkB p.1 p.2 := by
    unfold Causal.Flat.minkB
    fun_prop
  have hu2 : ContinuousAt (fun p : ℝ × ℝ => (u p.1, u p.2)) (s, s) :=
    (hcu.comp_of_eq continuousAt_fst rfl).prodMk (hcu.comp_of_eq continuousAt_snd rfl)
  have hF : ContinuousAt (fun p : ℝ × ℝ => Causal.Flat.minkB (u p.1) (u p.2)) (s, s) :=
    ContinuousAt.comp (f := fun p : ℝ × ℝ => (u p.1, u p.2))
      (g := fun p : 𝕄 × 𝕄 => Causal.Flat.minkB p.1 p.2) hcB.continuousAt hu2
  set M := kStrM (κ * ε ^ 2) with hM
  have hQs : Causal.Flat.minkQ (u s) = ε ^ 2 := by
    simp only [hu, Causal.Flat.minkQ_smul, minkQ_dsHat hds, mul_one]
  have hG : ContinuousAt (fun p : ℝ × ℝ =>
      κ * M ^ 2 * (Causal.Flat.minkB (u p.1) (u p.2) - ε ^ 2)) (s, s) :=
    continuousAt_const.mul (hF.sub continuousAt_const)
  have hG0 : -2 < κ * M ^ 2 * (Causal.Flat.minkB (u s) (u s) - ε ^ 2) := by
    rw [← Causal.Flat.minkQ_eq_minkB, hQs, sub_self, mul_zero]; norm_num
  have hct : ContinuousAt (fun t => (u t).1) s := continuous_fst.continuousAt.comp hcu
  have hH : ContinuousAt (fun p : ℝ × ℝ => κ * M ^ 2 * |(u p.1).1| * (u p.2 - u p.1).1) (s, s) := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => (u p.1).1) (s, s) :=
      hct.comp_of_eq continuousAt_fst rfl
    have h2 : ContinuousAt (fun p : ℝ × ℝ => (u p.2).1) (s, s) :=
      hct.comp_of_eq continuousAt_snd rfl
    exact (continuousAt_const.mul h1.abs).mul (h2.sub h1)
  have hH0 : κ * M ^ 2 * |(u s).1| * (u s - u s).1 < 2 := by simp
  obtain ⟨δ₀, hδ₀, hF'⟩ := Metric.eventually_nhds_iff.1
    ((hG.eventually (Ioi_mem_nhds hG0)).and (hH.eventually (Iio_mem_nhds hH0)))
  refine ⟨a.kConeChart κ, mem_image_of_mem _ ha, min δ₁ δ₀, lt_min hδ₁ hδ₀, fun s₁ h₁ => ?_⟩
  have h₁' : s₁ ∈ Ioo (s - δ₁) (s + δ₁) :=
    ⟨by linarith [h₁.1.1, min_le_left δ₁ δ₀], by linarith [h₁.1.2, min_le_left δ₁ δ₀]⟩
  refine ⟨B.fEps_mem_source (hw s₁ h₁').1 κ hε (B.liftQ_pos ha (hw s₁ h₁').1 (hw s₁ h₁').2.1),
    fun s₂ h₂ h12 => ?_⟩
  have h₂' : s₂ ∈ Ioo (s - δ₁) (s + δ₁) :=
    ⟨by linarith [h₂.1.1, min_le_left δ₁ δ₀], by linarith [h₂.1.2, min_le_left δ₁ δ₀]⟩
  have hle := (hw s₁ h₁').2.2 s₂ h₂' h12
  rw [B.kConeChart_fEps κ ha (hw s₁ h₁').1 hε.le, B.kConeChart_fEps κ ha (hw s₂ h₂').1 hε.le]
  have hQ : ∀ t ∈ Ioo (s - δ₁) (s + δ₁), Causal.Flat.minkQ (u t) = ε ^ 2 := fun t ht => by
    simp only [hu, Causal.Flat.minkQ_smul, minkQ_dsHat (hw t ht).2.1, mul_one]
  have hd : dist (s₁, s₂) (s, s) < δ₀ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_lt (abs_sub_lt_iff.2 ⟨?_, ?_⟩) (abs_sub_lt_iff.2 ⟨?_, ?_⟩) <;>
      linarith [h₁.1.1, h₁.1.2, h₂.1.1, h₂.1.2, min_le_right δ₁ δ₀]
  refine hkey _ _ (hQ s₁ h₁') (hQ s₂ h₂') ?_ (hF' hd).1 (hF' hd).2
  show Rm (ε • dsHat (a.chart (γ s₂)) - ε • dsHat (a.chart (γ s₁)))
  rw [← smul_sub]
  exact hRm _ hle ε hε

variable {B} in
/-- **The regular clause of `f_ε ∘ γ`** (causal), at every parameter. -/
theorem regClause_fEps (κ : ℝ) {γ : ℝ → S}
    (hγ : B.toSingular.IsFutureCausalCurve γ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    (B.kSuspStructure κ).RegClause (KLe κ) (fun t => B.fEps ε (γ t)) s := by
  refine regClause_fEps_of κ (KLe κ) Causal.Flat.IsFutureCausal
    (fun v hv c hc => isFutureCausal_smul_of_pos hv hc) hε
    (fun u₁ u₂ h₁ h₂ hf hP hT => kle_kStraight_of_minkQ_eq (sq_nonneg ε) h₁ h₂ hf hP hT.le)
    hγ.1 (fun s => ?_) s
  obtain ⟨a, ha, δ, hδ, hw⟩ := exists_lifted_window hγ s
  exact ⟨a, ha, δ, hδ, fun s₁ h₁ => ⟨(hw s₁ h₁).1, ((hw s₁ h₁).2 s₁ h₁ le_rfl).1,
    fun s₂ h₂ h12 => ((hw s₁ h₁).2 s₂ h₂ h12.le).2.2⟩⟩

variable {B} in
/-- `f_ε ∘ γ` avoids the singular set of `e(Σ)`. -/
theorem fEps_notMem_sing (κ : ℝ) {γ : ℝ → S} (hc : B.toSingular.IsFutureCausalCurve γ) {ε : ℝ}
    (hε : 0 < ε) (s : ℝ) : B.fEps ε (γ s) ∉ (B.kSuspStructure κ).sing := by
  obtain ⟨a, ha, hs, -⟩ := exists_lifted_at hc s
  rw [← mem_compl_iff, ← (B.kSuspStructure κ).support_eq]
  exact mem_support.2 ⟨_, mem_image_of_mem _ ha, B.fEps_mem_source hs κ hε (liftQ_comp_pos hc s)⟩

/-- **`f_ε` along a closed causal curve.** -/
theorem isClosedCurve_fEps (κ : ℝ) {γ : ℝ → S}
    (hγ : B.toSingular.IsClosedCausalCurve γ) {ε : ℝ} (hε : 0 < ε) :
    (B.kSuspStructure κ).IsClosedCurve (KLe κ) fun s => B.fEps ε (γ s) := by
  obtain ⟨hc, hper, t₁, t₂, hne⟩ := hγ
  have hcont : Continuous fun s => B.fEps ε (γ s) := by
    unfold fEps
    refine Susp.continuous_mk.comp (hc.1.prodMk (continuous_real_toNNReal.comp
      (continuous_const.div (Real.continuous_sqrt.comp (continuous_liftQ_comp hc)) fun s =>
        (Real.sqrt_pos.2 (liftQ_comp_pos hc s)).ne')))
  have hreg : ∀ s, (fun s => B.fEps ε (γ s)) s ∉ (B.kSuspStructure κ).sing :=
    fun s => fEps_notMem_sing κ hc hε s
  refine ⟨⟨hcont.continuousOn, fun s _ _ => regClause_fEps κ hc hε s,
    fun s _ h => absurd h.1 (hreg s)⟩, ?_, ?_⟩
  · show B.fEps ε (γ 0) = B.fEps ε (γ 1)
    have := hper 0
    rw [zero_add] at this
    rw [this]
  · obtain ⟨y₁, hy₁, e₁⟩ := hper.exists_mem_Ico₀ one_pos t₁
    obtain ⟨y₂, hy₂, e₂⟩ := hper.exists_mem_Ico₀ one_pos t₂
    refine ⟨y₁, Ico_subset_Icc_self hy₁, y₂, Ico_subset_Icc_self hy₂, fun h => hne ?_⟩
    have h' := Susp.eq_of_mk_eq_of_pos h
      (Real.toNNReal_pos.2 (div_pos hε (Real.sqrt_pos.2 (liftQ_comp_pos hc y₁))))
    rw [e₁, e₂]
    exact (Prod.ext_iff.1 h').1

/-- **Close to the vertex**: for `ε` small, `f_ε ∘ γ` lies in the ball `{r < δ}`. -/
theorem exists_fEps_mem_ball {γ : ℝ → S} (hγ : B.toSingular.IsClosedCausalCurve γ) {δ : ℝ≥0}
    (hδ : 0 < δ) : ∃ ε > 0, ∀ s, B.fEps ε (γ s) ∈ (Susp.ball δ : Set (Susp S)) := by
  obtain ⟨hc, hper, -⟩ := hγ
  set ρ : ℝ → ℝ := fun s => (√(B.liftQ (γ s)))⁻¹ with hρ
  have hρc : Continuous ρ := (Real.continuous_sqrt.comp (continuous_liftQ_comp hc)).inv₀
    fun s => (Real.sqrt_pos.2 (liftQ_comp_pos hc s)).ne'
  obtain ⟨s₀, -, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) hρc.continuousOn
  have hR : 0 < ρ s₀ := inv_pos.2 (Real.sqrt_pos.2 (liftQ_comp_pos hc s₀))
  refine ⟨(δ : ℝ) / (2 * ρ s₀), div_pos (NNReal.coe_pos.2 hδ) (by positivity), fun s => ?_⟩
  obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ one_pos s
  have hle : ρ y ≤ ρ s₀ := hmax (Ico_subset_Icc_self hy)
  show (B.fEps _ (γ s)).r < δ
  rw [e, fEps, Susp.r_mk]
  have hpos : 0 ≤ (δ : ℝ) / (2 * ρ s₀) / √(B.liftQ (γ y)) :=
    div_nonneg (div_nonneg δ.2 (by positivity)) (Real.sqrt_nonneg _)
  rw [Real.toNNReal_lt_iff_lt_coe hpos, div_eq_mul_inv]
  have hρy : (√(B.liftQ (γ y)))⁻¹ = ρ y := rfl
  rw [hρy]
  have hd : 0 < (δ : ℝ) := NNReal.coe_pos.2 hδ
  calc (δ : ℝ) / (2 * ρ s₀) * ρ y ≤ (δ : ℝ) / (2 * ρ s₀) * ρ s₀ :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (δ : ℝ) / 2 := by field_simp
    _ < δ := by linarith

/-- **`bbslem:CTC`, the « if » half with its « Moreover »** (every lifted `B`, every `κ`): if `Σ` has
a CCC, every neighbourhood of the vertex of `e(Σ)` contains a CCC of `e(Σ)`, namely `f_ε ∘ γ`. -/
theorem bbslem_CTC_if (κ : ℝ) (h : B.toSingular.HasCCC) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) {U : Set (Susp S)} (hU : U ∈ 𝓝 x) :
    ∃ Γ : ℝ → Susp S, (B.kSuspStructure κ).IsClosedCurve (KLe κ) Γ ∧ ∀ s, Γ s ∈ U := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨δ, hδ, hU'⟩ := (Susp.hasBasis_nhds_O hx).mem_iff.1 hU
  obtain ⟨ε, hε, hball⟩ := B.exists_fEps_mem_ball hγ hδ
  exact ⟨_, B.isClosedCurve_fEps κ hγ hε, fun s => hU' (hball s)⟩

/-- **`e(Σ)` has a closed causal curve** when the de Sitter region of `Σ` has one. -/
theorem hasCCC_kSuspStructure (κ : ℝ) (h : B.toSingular.HasCCC) : (B.kSuspStructure κ).HasCCC := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨_, B.isClosedCurve_fEps κ hγ one_pos⟩

end LiftedSingularHSStructure

/-! ## 4. For every paracompact singular HS-surface (DEC-253 (a)) -/

section Surface

variable {S : Type*} [TopologicalSpace S] {A : SingularHSStructure S}

/-- **`bbslem:CTC`, the « if » half, for every lifted structure of `Σ`**: whatever the radial
trivialisation `B` of `Σ` (`B.toSingular = A`), a CCC of `Σ` gives CCCs of `e(Σ)` inside every
neighbourhood of the vertex. -/
theorem bbslem_CTC_if_of_toSingular (κ : ℝ) (h : A.HasCCC) {B : LiftedSingularHSStructure S}
    (hB : B.toSingular = A) {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) {U : Set (Susp S)}
    (hU : U ∈ 𝓝 x) :
    ∃ Γ : ℝ → Susp S, (B.kSuspStructure κ).IsClosedCurve (KLe κ) Γ ∧ ∀ s, Γ s ∈ U :=
  B.bbslem_CTC_if κ (hB ▸ h) hx hU

/-- **`bbslem:CTC`, the « if » half, for a paracompact singular HS-surface** (lift existence,
`GX.IsSingularHSSurface.exists_lifted`): `e(Σ)` exists, and it has CCCs inside every
neighbourhood of its vertex as soon as `Σ` has a CCC. -/
theorem IsSingularHSSurface.bbslem_CTC_if [ParacompactSpace S] (hA : IsSingularHSSurface S A)
    (κ : ℝ) (h : A.HasCCC) :
    ∃ B : LiftedSingularHSStructure S, B.toSingular = A ∧ IsLiftedSingularHSSurface S B ∧
      (B.kSuspStructure κ).HasCCC ∧
      ∀ x ∈ (Susp.O : Set (Susp S)), ∀ U ∈ 𝓝 x,
        ∃ Γ : ℝ → Susp S, (B.kSuspStructure κ).IsClosedCurve (KLe κ) Γ ∧ ∀ s, Γ s ∈ U := by
  obtain ⟨B, hB, hl⟩ := hA.exists_lifted
  exact ⟨B, hB, hl, B.hasCCC_kSuspStructure κ (hB ▸ h),
    fun x hx U hU => bbslem_CTC_if_of_toSingular κ h hB hx hU⟩

end Surface

/-! ## 5. Closed time-like curves -/

/-- **`τ` lies in the chronological future of `σ` in `dS²`**: the chord of their points on the
hyperboloid `{Q = 1}` is future time-like. -/
def DSLt (σ τ : HS 2) : Prop :=
  σ ∈ HS.piece 2 .deSitter ∧ τ ∈ HS.piece 2 .deSitter ∧
    Causal.Flat.IsFutureTimelike (dsHat τ - dsHat σ)

theorem dsLt_smul_iff (A : Causal.Flat.lorentz 2) {σ τ : HS 2} :
    DSLt (A • σ) (A • τ) ↔ DSLt σ τ := by
  unfold DSLt
  rw [HS.smul_mem_piece_iff, HS.smul_mem_piece_iff]
  refine and_congr_right fun hσ => and_congr_right fun hτ => ?_
  rw [dsHat_smul A hσ, dsHat_smul A hτ, ← map_sub,
    Causal.Flat.lorentz.isFutureTimelike_apply_iff A.2]

theorem DSLt.dsLe {σ τ : HS 2} (h : DSLt σ τ) : DSLe σ τ := ⟨h.1, h.2.1, h.2.2.1.le, h.2.2.2.le⟩

theorem dsLe_refl {σ : HS 2} (h : σ ∈ HS.piece 2 .deSitter) : DSLe σ σ :=
  ⟨h, h, by simp [Causal.Flat.IsFutureCausal, Causal.Flat.minkQ]⟩

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M)

/-- **A future time-like curve** of a singular HS-surface: continuous, and near every parameter
in the source of a chart of `A`, in which it reads in `dS²` with future time-like chords. -/
def IsFutureTimelikeCurve (γ : ℝ → M) : Prop :=
  Continuous γ ∧ ∀ s, ∃ e ∈ A.atlas, ∃ ε > 0, ∀ s₁ ∈ Ioo (s - ε) (s + ε), γ s₁ ∈ e.source ∧
    e (γ s₁) ∈ HS.piece 2 .deSitter ∧
      ∀ s₂ ∈ Ioo (s - ε) (s + ε), s₁ < s₂ → DSLt (e (γ s₁)) (e (γ s₂))

/-- **A closed time-like curve** (CTC): a future time-like curve of period `1`, not constant. -/
def IsClosedTimelikeCurve (γ : ℝ → M) : Prop :=
  A.IsFutureTimelikeCurve γ ∧ Function.Periodic γ 1 ∧ ∃ s₁ s₂, γ s₁ ≠ γ s₂

/-- `Σ` **has a CTC**. -/
def HasCTC : Prop := ∃ γ : ℝ → M, A.IsClosedTimelikeCurve γ

variable {A}

theorem IsFutureTimelikeCurve.isFutureCausalCurve {γ : ℝ → M} (h : A.IsFutureTimelikeCurve γ) :
    A.IsFutureCausalCurve γ := by
  refine ⟨h.1, fun s => ?_⟩
  obtain ⟨e, he, ε, hε, hw⟩ := h.2 s
  refine ⟨e, he, ε, hε, fun s₁ h₁ => ⟨(hw s₁ h₁).1, fun s₂ h₂ h12 => ?_⟩⟩
  rcases h12.lt_or_eq with h12 | rfl
  · exact ((hw s₁ h₁).2.2 s₂ h₂ h12).dsLe
  · exact dsLe_refl (hw s₁ h₁).2.1

theorem IsClosedTimelikeCurve.isClosedCausalCurve {γ : ℝ → M} (h : A.IsClosedTimelikeCurve γ) :
    A.IsClosedCausalCurve γ := ⟨h.1.isFutureCausalCurve, h.2⟩

theorem HasCTC.hasCCC (h : A.HasCTC) : A.HasCCC :=
  let ⟨γ, hγ⟩ := h; ⟨γ, hγ.isClosedCausalCurve⟩

end SingularHSStructure

namespace LiftedSingularHSStructure

variable {S : Type*} [TopologicalSpace S] (B : LiftedSingularHSStructure S)

/-- **`f_ε` along a closed time-like curve**: a closed time-like curve of `e(Σ)`. -/
theorem isClosedCurve_fEps_lt (κ : ℝ) {γ : ℝ → S} (hγ : B.toSingular.IsClosedTimelikeCurve γ)
    {ε : ℝ} (hε : 0 < ε) :
    (B.kSuspStructure κ).IsClosedCurve (KLt κ) fun s => B.fEps ε (γ s) := by
  obtain ⟨⟨h1, -, -⟩, h4, h5⟩ := B.isClosedCurve_fEps κ hγ.isClosedCausalCurve hε
  have hc := hγ.1.isFutureCausalCurve
  refine ⟨⟨h1, fun s _ _ => ?_, fun s _ h => absurd h.1 (fEps_notMem_sing κ hc hε s)⟩, h4, h5⟩
  refine regClause_fEps_of κ (KLt κ) Causal.Flat.IsFutureTimelike
    (fun v hv c hc => isFutureTimelike_smul hc hv) hε
    (fun u₁ u₂ h₁ h₂ hf hP hT => klt_kStraight_of_minkQ_eq (sq_nonneg ε) h₁ h₂ hf hP hT)
    hγ.1.1 (fun s => ?_) s
  obtain ⟨_, ⟨a, ha, rfl⟩, δ, hδ, hw⟩ := hγ.1.2 s
  exact ⟨a, ha, δ, hδ, fun s₁ h₁ => ⟨(hw s₁ h₁).1, (hw s₁ h₁).2.1,
    fun s₂ h₂ h12 => ((hw s₁ h₁).2.2 s₂ h₂ h12).2.2⟩⟩

/-- **CTCs near the vertex**: if `Σ` has a closed time-like curve, every neighbourhood of the
vertex of `e(Σ)` contains a closed time-like curve of `e(Σ)`, at every `κ`. -/
theorem ctc_near_vertex (κ : ℝ) (h : B.toSingular.HasCTC) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) {U : Set (Susp S)} (hU : U ∈ 𝓝 x) :
    ∃ Γ : ℝ → Susp S, (B.kSuspStructure κ).IsClosedCurve (KLt κ) Γ ∧ ∀ s, Γ s ∈ U := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨δ, hδ, hU'⟩ := (Susp.hasBasis_nhds_O hx).mem_iff.1 hU
  obtain ⟨ε, hε, hball⟩ := B.exists_fEps_mem_ball hγ.isClosedCausalCurve hδ
  exact ⟨_, B.isClosedCurve_fEps_lt κ hγ hε, fun s => hU' (hball s)⟩

end LiftedSingularHSStructure

/-! ## 6. Instance: a Misner singular line -/

section Misner

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **At the vertex of `e(𝔢(L))`, `L` Misner** (l.1059–1063), every `κ`: every neighbourhood of
the vertex contains a closed causal curve. -/
theorem GammaLinkCircle.DevData.ccc_near_vertex_of_misner (Δ : C.DevData)
    (h : C.linkType = .misner) (κ : ℝ) {x : Susp (BiSusp L)}
    (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) {U : Set (Susp (BiSusp L))} (hU : U ∈ 𝓝 x) :
    ∃ Γ : ℝ → Susp (BiSusp L),
      (Δ.liftedSusp.kSuspStructure κ).IsClosedCurve (KLe κ) Γ ∧ ∀ s, Γ s ∈ U := by
  have hc : Δ.liftedSusp.toSingular.HasCCC := by
    rw [Δ.toSingular_liftedSusp]; exact Δ.hasCCC_of_misner h
  exact Δ.liftedSusp.bbslem_CTC_if κ hc hx hU

theorem hyperbola_sq_lt {a₁ a₂ b₁ b₂ : ℝ} (h₁ : b₁ ^ 2 = 1 + a₁ ^ 2) (h₂ : b₂ ^ 2 = 1 + a₂ ^ 2)
    (hb : 0 < b₁ * b₂) (ha : a₁ ≠ a₂) : (b₂ - b₁) ^ 2 < (a₂ - a₁) ^ 2 := by
  have hsq : (1 + a₁ * a₂) ^ 2 < (b₁ * b₂) ^ 2 := by
    rw [mul_pow, h₁, h₂]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 ha)]
  have := (abs_lt_of_sq_lt_sq' hsq hb.le).2
  nlinarith

/-- `α e₀ + β j` is future time-like when `|β| < α`. -/
theorem isFutureTimelike_frame {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) {α β : ℝ}
    (hα : 0 < α) (hαβ : β ^ 2 < α ^ 2) :
    Causal.Flat.IsFutureTimelike (α • GammaP.dsE₀ p + β • jVec p) := by
  obtain ⟨h0, h1, h01, -, -, hf⟩ := GammaP.dsFrame hp
  refine ⟨?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, jVec, mul_zero, add_zero]
    exact mul_pos hα hf.1
  · rw [Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul,
      Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, h0, h1, h01]
    nlinarith

/-- **Along the Misner curve, the order of `a` is the chronological order.** -/
theorem GammaLinkCircle.DevData.dsLt_yPt {Δ : C.DevData} (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hQu : ∀ s, 0 < Causal.Flat.minkQ (Δ.uVec s)) {s₁ s₂ : ℝ} (h : Δ.aC s₁ < Δ.aC s₂) :
    DSLt (Δ.yPt s₁) (Δ.yPt s₂) := by
  refine ⟨yPt_mem hp hQu s₁, yPt_mem hp hQu s₂, ?_⟩
  rw [dsHat_yPt hp hQu, dsHat_yPt hp hQu, uHat_eq hp hQu s₁, uHat_eq hp hQu s₂]
  have : Δ.aC s₂ • GammaP.dsE₀ C.pt + Δ.bC s₂ • jVec C.pt -
      (Δ.aC s₁ • GammaP.dsE₀ C.pt + Δ.bC s₁ • jVec C.pt) =
      (Δ.aC s₂ - Δ.aC s₁) • GammaP.dsE₀ C.pt + (Δ.bC s₂ - Δ.bC s₁) • jVec C.pt := by module
  rw [this]
  exact isFutureTimelike_frame hp (by linarith)
    (hyperbola_sq_lt (bC_sq hp hQu s₁) (bC_sq hp hQu s₂) (bC_mul_pos hp hQu s₁ s₂) h.ne)

/-- **A Misner `𝔢(L)` has a closed time-like curve** (l.1059–1063): the curve of
`GX.GammaLinkCircle.DevData.hasCCC_of_misner` is time-like. -/
theorem GammaLinkCircle.DevData.hasCTC_of_misner (Δ : C.DevData) (h : C.linkType = .misner) :
    Δ.suspStructure.HasCTC := by
  have hm : C.HasType .misner := C.hasType_iff.2 h
  have hp : C.pt ∈ HS.piece 2 .deSitter := by
    obtain ⟨θ, -, E', D', f, -, hr, -⟩ := hm
    exact HS.mem_piece_iff_region.2 hr
  have hQu := Δ.minkQ_uVec_pos_of_misner hm
  obtain ⟨κ, hκ, hmono⟩ :=
    exists_sign_strictMonoOn (continuous_aC hp hQu) (aC_locally_injOn hp hQu)
  have hloc : ∀ s, ∃ e ∈ Δ.suspAtlas, ∃ g : GammaP C.pt, ∃ ε > 0,
      StrictMonoOn (fun x => Δ.aC (κ * x)) (Ioo (s - ε) (s + ε)) ∧
      ∀ s' ∈ Ioo (s - ε) (s + ε), Δ.cccCurve κ s' ∈ e.source ∧
        e (Δ.cccCurve κ s') = (g : Causal.Flat.lorentz 2) • Δ.yPt (κ * s') := by
    intro s
    have hx : Δ.bPt (κ * s) ∈ support Δ.suspAtlas := by
      rw [Δ.support_suspAtlas]; exact cccCurve_notMem_poles hp κ s
    obtain ⟨e, he, hxe⟩ := mem_support.1 hx
    obtain ⟨g, hg⟩ := eventually_chart_bPt hp he hxe
    have hg' := ((continuous_const_mul κ).tendsto s).eventually hg
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 hg'
    obtain ⟨ε₁, hε₁, hm₁⟩ := hmono s
    refine ⟨e, he, g, min ε₀ ε₁, lt_min hε₀ hε₁,
      hm₁.mono fun y hy => ⟨by linarith [hy.1, min_le_right ε₀ ε₁],
        by linarith [hy.2, min_le_right ε₀ ε₁]⟩, fun s' hs' => ?_⟩
    have : s' ∈ Metric.ball s ε₀ := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hs'.1, min_le_left ε₀ ε₁], by linarith [hs'.2, min_le_left ε₀ ε₁]⟩
    exact hball this
  refine ⟨Δ.cccCurve κ, ⟨continuous_cccCurve hp κ, fun s => ?_⟩, cccCurve_periodic hp hκ, ?_⟩
  · obtain ⟨e, he, g, ε, hε, hm, hd⟩ := hloc s
    refine ⟨e, he, ε, hε, fun s₁ h₁ => ⟨(hd s₁ h₁).1, ?_, fun s₂ h₂ h12 => ?_⟩⟩
    · rw [(hd s₁ h₁).2, HS.smul_mem_piece_iff]
      exact yPt_mem hp hQu _
    · rw [(hd s₁ h₁).2, (hd s₂ h₂).2, dsLt_smul_iff]
      exact Δ.dsLt_yPt hp hQu (hm h₁ h₂ h12)
  · obtain ⟨e, he, g, ε, hε, hm, hd⟩ := hloc 0
    have h0 : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
    have h1 : ε / 2 ∈ Ioo (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
    refine ⟨0, ε / 2, fun heq => ?_⟩
    have hy : Δ.yPt (κ * 0) = Δ.yPt (κ * (ε / 2)) := by
      have := congrArg e heq
      rw [(hd 0 h0).2, (hd _ h1).2] at this
      exact smul_left_cancel _ this
    have ha : Δ.aC (κ * 0) = Δ.aC (κ * (ε / 2)) := by
      simp only [aC]
      rw [← dsHat_yPt hp hQu, ← dsHat_yPt hp hQu, hy]
    exact absurd ha (hm h0 h1 (by linarith)).ne

/-- **At the vertex of `e(𝔢(L))`, `L` Misner** (l.1059–1063: « any neighborhood of such a point
contains closed time-like curves »), every `κ`: every neighbourhood of the vertex contains a closed
time-like curve. -/
theorem GammaLinkCircle.DevData.ctc_near_vertex_of_misner (Δ : C.DevData)
    (h : C.linkType = .misner) (κ : ℝ) {x : Susp (BiSusp L)}
    (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) {U : Set (Susp (BiSusp L))} (hU : U ∈ 𝓝 x) :
    ∃ Γ : ℝ → Susp (BiSusp L),
      (Δ.liftedSusp.kSuspStructure κ).IsClosedCurve (KLt κ) Γ ∧ ∀ s, Γ s ∈ U := by
  have hc : Δ.liftedSusp.toSingular.HasCTC := by
    rw [Δ.toSingular_liftedSusp]; exact Δ.hasCTC_of_misner h
  exact Δ.liftedSusp.ctc_near_vertex κ hc hx hU

/-- **Instance** (l.1059–1063): a Misner `(Γ_p, ℓ(p))`-circle exists, and at the vertex of its
`e(𝔢(L))`, at every `κ`, every neighbourhood contains a closed time-like curve, hence a closed
causal curve. -/
theorem exists_misner_ctc_near_vertex :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType .misner ∧ (Susp.O : Set (Susp (BiSusp L))).Nonempty ∧
        ∀ (κ : ℝ) (x : Susp (BiSusp L)), x ∈ (Susp.O : Set (Susp (BiSusp L))) →
          ∀ U ∈ 𝓝 x, (∃ Γ : ℝ → Susp (BiSusp L),
            (Δ.liftedSusp.kSuspStructure κ).IsClosedCurve (KLt κ) Γ ∧ ∀ s, Γ s ∈ U) ∧
            ∃ Γ : ℝ → Susp (BiSusp L),
              (Δ.liftedSusp.kSuspStructure κ).IsClosedCurve (KLe κ) Γ ∧ ∀ s, Γ s ∈ U := by
  obtain ⟨L, _, C, Δ, hC, -, -, -⟩ := exists_misner_futpast
  haveI := C.nonempty
  have h : C.linkType = .misner := C.hasType_linkType.unique hC
  exact ⟨L, inferInstance, C, Δ, hC, ⟨Susp.mk (BiSusp.north L, 0), rfl⟩, fun κ x hx U hU =>
    ⟨Δ.ctc_near_vertex_of_misner h κ hx hU, Δ.ccc_near_vertex_of_misner h κ hx hU⟩⟩

end Misner

end GX
