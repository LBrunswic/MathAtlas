import GX.BBS.SingularLines
import GX.BBS.HSFutPast

/-!
# BBS § 3.6: causal curves through the singular points of a singular κ-spacetime, `I^±` and `J^±`; at `κ = −1` the local future and past of a point of a singular line are `e(ℍ^±(𝔢(L)))`, with the counts of `bbsprop:classising`

Target `T-bbs-futpast` (`roadmap/roadmap.toml`; DEC-213, DEC-214, DEC-229, DEC-231 (a), DEC-252,
DEC-253 (b)). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.1019–1059 (`sub.futpast`). Imports the
strict `GX.BBS.SingularLines` (with `GX.BBS.SingularAdS`) and `GX.BBS.HSFutPast`. 0 `sorry`,
standard axioms only.

* `bbsprop:classising` — `colI_v1.tex:531` — partial, unmarked: its link half is HSClassification's
  (OQ-135, DEC-229); its causal clauses are proved here **in the spacetime** at the vertex of every
  local model `e(𝔢(L))`, `κ = −1`, for the causality of record of the model
  (`GX.GammaLinkCircle.DevData.bbsprop_classising_spacetime`, `…chron_count`), from l.1040–1042
  (`GX.GammaLinkCircle.DevData.chronFuture_vertex`, `…chronPast_vertex`); in an arbitrary singular AdS
  spacetime only the inclusion `φ⁻¹(e(ℍ^±)) ⊆ I^±(x)` near `x` is proved here
  (`GX.SingularChartStructure.IsSingLinePointVia.image_subset`): SCOPE (b). The label is marked in
  `GX.BBS.ClassisingPrinted`.

> Hence, we can extend the notion of causal curves, allowing them to cross an interaction or a
> space-like singular line, or to go for a while along a time-like or a light-like singular line.
> (l.1032–1034)
>
> Once introduced this notion one can define the future $I^+(x)$ of a point $x$ as the set of final
> extremities of future oriented time-like curves starting from $x$. Similarly, one defines the past
> $I^-(x)$, and the causal past/future $J^\pm(x)$. (l.1035–1037)
>
> It is easy to see that the local future of $x$ in $e(\Sigma_{x})$, which is locally isometric to
> $M$, is the open domain $e(\HH^+_{x}) \subset e(\Sigma_{x})$. Similarly, the past of $x$ in
> $e(\Sigma_{x})$ is $e(\HH^-_{x})$. (l.1040–1042)

## Main declarations

* **The local relations of `X_κ`** (every `κ`, DEC-214): `GX.KLe κ a b` (`b` in the causal future
  of `a` before the first conjugate point: `⟨a, b⟩ > −1`, tangent part `b − ⟨a, b⟩ a` future
  causal), `GX.KLt` (future time-like); `G_κ`-invariant (`GX.kle_smul_iff`, `GX.klt_smul_iff`). At
  `κ = −1`: `−1 < ⟨a, b⟩ ≤ 1` and `ω(a, b) ≥ 0`, `ω` the area form of the `(x₀, t)`-plane
  (`GX.kle_neg_one_iff`, `GX.klt_neg_one_iff`); time reversal (`GX.kle_adsRev_iff`); **the barrier
  lemma** `GX.klt_kBase_of_kle` (achronality of the light cone of `p₀`: `⟨q₁, q⟩ > 1`) and its past
  form; the radial geodesics are chronological (`GX.klt_kStraight_smul`).
* **Curves** (§ 2): in a singular κ-spacetime `GX.SingularChartStructure.IsCurve A R γ` on `[0, 1]`
  (`R = KLt κ`: time-like, `R = KLe κ`: causal), read in a chart at a regular parameter
  (`RegClause`), in **some** local model `e(𝔢(L))` at a parameter on a singular line, only
  continuous through an interaction; `chronFuture`, `chronPast`, `causalFuture`, `causalPast` are
  `I⁺, I⁻, J⁺, J⁻`. In the model `e(𝔢(L))`: `GX.GammaLinkCircle.DevData.IsCurve`, the line read
  through its canonical development `GX.GammaLinkCircle.lineVal` (`IsDevVal`, `LineClause`), and
  `DevData.chronFuture` etc.; the model's curves are curves of `e(𝔢(L))` as a singular κ-spacetime
  (`…chronFuture_subset_structure`) and of every spacetime through any local model
  (`GX.SingularChartStructure.isCurve_of_model`).
* **l.1040–1042** (§ 3, `κ = −1`): `chronFuture_vertex`, `chronPast_vertex`, every `L`, every `Δ`:
  `⊆` by the barrier lemma along the curve (`isFut_start`, `isFut_step`, `…Ioc_subset_of_init`),
  the developed values near the line controlled by `eventually_isDevVal_near`; `⊇` by the radial
  curves (`suspCone_subset_radial`), along the singular line for a time-like line.
* **Counts** (§ 4–5): `GX.nonempty_connectedComponents_suspCone_equiv` (`e(H)` has the components
  of `H`), `chron_count`, `bbsprop_classising_spacetime` (the clauses l.1043–1059).
* **Instances.** `GX.exists_spacelike_four_spacetime` (degree `4`: two future and two past
  components), `GX.exists_misner_spacetime` (no future, no past); the radial curves are curves
  (`suspCone_subset_radial`).

## Hypothesis checklist

| BBS | here |
|---|---|
| `M` a singular AdS spacetime (l.1026) | ⚠ special case: the definitions for any singular κ-structure (DEC-214); the equality and the counts in the local model `e(𝔢(L))` at `κ = −1`, in an arbitrary `M` only the inclusion `φ⁻¹(e(ℍ^±)) ⊆ I^±(x)` (SCOPE (b)) |
| « extend the notion of causal curves » (l.1032–1034) | ⚠ definitional choice, SCOPE (a) |
| `I^±(x)`, `J^±(x)` (l.1035–1037) | ✓ the final (initial) extremities of future time-like (causal) curves on `[0, 1]` |
| « the local future of `x` in `e(Σ_x)` » (l.1040) | ✓ `I⁺` computed in `e(𝔢(L))` itself, the whole model (no shrinking needed); ⚠ `x` the vertex: SCOPE (c) |
| `ℍ^±_x` (l.1039) | ✓ `hypPart` of HSFutPast, the apices by `±p` |
| « open domain `e(ℍ⁺_x)` » (l.1041) | ✓ the equality; openness at the apices of a time-like line not proved (HSFutPast SCOPE (b)) |
| l.1043–1059, the clauses by type | ✓ `bbsprop_classising_spacetime`; « bounded by light-like geodesics », the annulus × ℝ of l.1049–1052 and the CTCs of l.1059–1063 not here |

## SCOPE (disclosed)

* **(a) The causal curves through singular points** (l.1032–1034 give no definition). Of record
  (DEC-213, generality): at a parameter on a singular line the curve is read in **some** local model
  `e(𝔢(L))`, where a pair of parameters one of which is on the line is related through the
  canonical development of the line (`lineVal`, fixed by every chart change); interactions are
  crossed continuously, with no clause (the former reading; the curve of record through interactions,
  with the vertex clause, is `IsCurveV`, DEC-269 (c), `GX.BBS.InteractionClause`). « Go for a while along » a line is then automatic: along a
  space-like line no two points are related, so a curve only crosses it; along a time-like (light-like)
  line a time-like (causal) curve may run. The model's own notion (`DevData.IsCurve`) is the one the
  equality l.1040–1042 is proved for.
* **(b) Germ independence.** In an arbitrary spacetime the inclusion `φ⁻¹(e(ℍ^±)) ⊆ I^±(x)` (near
  `x`) is proved for every local model `φ`; the converse needs that two local models at `x` read the
  same developed relations near `x` (an isomorphism of `e(𝔢(L))` germs at the vertices fixes `p₀` in
  the charts): not here, proved in `GX.BBS.FutPastConverseAll`.
* **(c) The point `x`.** The theorems are at the vertex; another point of the line is centred by the
  translation `centrePH` of SingularLines; that the translations keep the model's curves is in
  `GX.BBS.FutPastLine`.
  The causal futures `J^±` are defined, not computed. No future BTZ-like circle is built
  here (`GX.exists_hasType_btzFuture` gives one); the BTZ clause is proved for every such circle; « no future » has the
  Misner instance.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`
through `GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The local causal relations of `X_κ` -/

section Rel

variable {d : ℕ}

/-- **The local causal relation of `X_κ`** (every `κ`): `b` is in the causal future of `a` in the
normal neighbourhood of `a`, read through the tangent part `b − ⟨a, b⟩ a` of `b` at `a`: the polar
`⟨a, b⟩` exceeds `−1` (before the first conjugate point) and the tangent part is future causal. -/
def KLe (κ : ℝ) (a b : KAmb d) : Prop :=
  -1 < kPolar κ a b ∧ IsKFuture κ a (b - kPolar κ a b • a)

/-- **The local chronological relation of `X_κ`**: the tangent part is future time-like. -/
def KLt (κ : ℝ) (a b : KAmb d) : Prop :=
  -1 < kPolar κ a b ∧ kMetric κ (b - kPolar κ a b • a) < 0 ∧
    0 < kTime κ a (b - kPolar κ a b • a)

theorem kPolar_self (κ : ℝ) (a : KAmb d) : kPolar κ a a = kForm κ a := by
  simp only [kPolar, kForm, Causal.Flat.minkQ_eq_minkB]; ring

theorem kPolar_comm (κ : ℝ) (a b : KAmb d) : kPolar κ a b = kPolar κ b a := by
  simp only [kPolar, Causal.Flat.minkB_comm]; ring

theorem kPolar_tangent {κ : ℝ} {a : KAmb d} (ha : a ∈ kModel κ d) (b : KAmb d) :
    kPolar κ a (b - kPolar κ a b • a) = 0 := by
  have h1 : kPolar κ a a = 1 := by rw [kPolar_self]; exact ha
  simp only [kPolar, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_right] at h1 ⊢
  linear_combination (-(a.1 * b.1 + κ * Causal.Flat.minkB a.2 b.2)) * h1

theorem KLt.kle {κ : ℝ} {a b : KAmb d} (h : KLt κ a b) : KLe κ a b :=
  ⟨h.1, h.2.1.le, h.2.2.le⟩

/-- **`G_κ` preserves the local causal relation.** -/
theorem kle_smul_iff {κ : ℝ} (g : kGroup κ d) {a : KAmb d} (ha : a ∈ kModel κ d) (b : KAmb d) :
    KLe κ ((g : KAmb d ≃ₗ[ℝ] KAmb d) a) ((g : KAmb d ≃ₗ[ℝ] KAmb d) b) ↔ KLe κ a b := by
  obtain ⟨hF, hM, -, hT⟩ := g.2
  set G : KAmb d ≃ₗ[ℝ] KAmb d := (g : KAmb d ≃ₗ[ℝ] KAmb d)
  have hP : kPolar κ (G a) (G b) = kPolar κ a b :=
    kPolar_map (g := (G : KAmb d →ₗ[ℝ] KAmb d)) hF a b
  have hv : G b - kPolar κ a b • G a = G (b - kPolar κ a b • a) := by
    rw [map_sub, map_smul]
  have hGa : G a ∈ kModel κ d := kGroup_mem_kModel g.2 ha
  have htan := kPolar_tangent ha b
  unfold KLe
  rw [hP, hv]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => hT a ha _ htan h⟩
  -- the inverse direction, through `g⁻¹`
  obtain ⟨hF', hM', -, hT'⟩ := (g⁻¹).2
  have hGa' : G a ∈ kModel κ d := hGa
  have htan' : kPolar κ (G a) (G (b - kPolar κ a b • a)) = 0 := by
    have := kPolar_map (g := (G : KAmb d →ₗ[ℝ] KAmb d)) hF a (b - kPolar κ a b • a)
    simp only [LinearEquiv.coe_coe] at this
    rw [this, htan]
  have := hT' (G a) hGa' _ htan' h
  have e : ∀ x, ((g⁻¹ : kGroup κ d) : KAmb d ≃ₗ[ℝ] KAmb d) (G x) = x := fun x => by
    show (G.symm) (G x) = x
    exact G.symm_apply_apply x
  rwa [e, e] at this

theorem klt_smul_iff {κ : ℝ} (g : kGroup κ d) {a : KAmb d} (ha : a ∈ kModel κ d) (b : KAmb d) :
    KLt κ ((g : KAmb d ≃ₗ[ℝ] KAmb d) a) ((g : KAmb d ≃ₗ[ℝ] KAmb d) b) ↔ KLt κ a b := by
  obtain ⟨hF, hM, -, hT⟩ := g.2
  set G : KAmb d ≃ₗ[ℝ] KAmb d := (g : KAmb d ≃ₗ[ℝ] KAmb d)
  have hP : kPolar κ (G a) (G b) = kPolar κ a b :=
    kPolar_map (g := (G : KAmb d →ₗ[ℝ] KAmb d)) hF a b
  have hv : G b - kPolar κ a b • G a = G (b - kPolar κ a b • a) := by
    rw [map_sub, map_smul]
  have hGa : G a ∈ kModel κ d := kGroup_mem_kModel g.2 ha
  have htan := kPolar_tangent ha b
  have hmet : kMetric κ (G (b - kPolar κ a b • a)) = kMetric κ (b - kPolar κ a b • a) :=
    hM a ha _ htan
  have htan' : kPolar κ (G a) (G (b - kPolar κ a b • a)) = 0 := by
    have := kPolar_map (g := (G : KAmb d →ₗ[ℝ] KAmb d)) hF a (b - kPolar κ a b • a)
    simp only [LinearEquiv.coe_coe] at this
    rw [this, htan]
  unfold KLt
  rw [hP, hv, hmet]
  refine and_congr_right fun _ => and_congr_right fun hneg => ?_
  set v := b - kPolar κ a b • a
  -- time orientation: a time-like vector has `kTime ≠ 0`, and `G_κ` preserves `kTime ≥ 0`
  have pos_of : ∀ {p w : KAmb d}, p ∈ kModel κ d → kPolar κ p w = 0 → kMetric κ w < 0 →
      0 ≤ kTime κ p w → 0 < kTime κ p w := fun {p w} hp hw hm ht => by
    rcases ht.lt_or_eq with h | h
    · exact h
    · have := eq_zero_of_kTime_eq_zero hp hw hm.le h.symm
      rw [this, kMetric] at hm
      simp at hm
  constructor
  · intro h
    obtain ⟨hF', -, -, hT'⟩ := (g⁻¹).2
    have h' := hT' (G a) hGa _ htan' ⟨by rw [hmet]; exact hneg.le, h.le⟩
    have e : ∀ x, ((g⁻¹ : kGroup κ d) : KAmb d ≃ₗ[ℝ] KAmb d) (G x) = x := fun x => by
      show (G.symm) (G x) = x
      exact G.symm_apply_apply x
    rw [e, e] at h'
    exact pos_of ha htan hneg h'.2
  · intro h
    exact pos_of hGa htan' (by rw [hmet]; exact hneg) (hT a ha _ htan ⟨hneg.le, h.le⟩).2

/-! ### At `κ = −1` -/

/-- The time form `ω(a, b) = a₀ b_t − b₀ a_t` of AdS (the area form of the `(x₀, t)`-plane). -/
def adsTime (a b : KAmb d) : ℝ := a.1 * b.2.1 - b.1 * a.2.1

theorem kForm_sub_smul' (κ c : ℝ) (a b : KAmb d) :
    kForm κ (b - c • a) = kForm κ b - 2 * c * kPolar κ a b + c ^ 2 * kForm κ a := by
  simp only [kForm, kPolar, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_sub_right,
    Causal.Flat.minkB_sub_left, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_left]
  rw [Causal.Flat.minkB_comm b.2 a.2]
  ring

theorem kForm_sub_smul {κ : ℝ} {a b : KAmb d} (ha : a ∈ kModel κ d) (hb : b ∈ kModel κ d) :
    kForm κ (b - kPolar κ a b • a) = 1 - kPolar κ a b ^ 2 := by
  have h1 : kForm κ a = 1 := ha
  have h2 : kForm κ b = 1 := hb
  rw [kForm_sub_smul', h1, h2]
  ring

theorem kMetric_neg_one_eq (v : KAmb d) : kMetric (-1) v = -kForm (-1) v := by
  simp only [kMetric, kForm, div_neg, div_one]; ring

theorem kTime_tangent (c : ℝ) (a b : KAmb d) :
    kTime (-1) a (b - c • a) = adsTime a b := by
  simp only [kTime, show (-1 : ℝ) ≤ 0 by norm_num, if_true, adsTime, Prod.fst_sub,
    Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- **`KLe` at `κ = −1`**: `−1 < ⟨a, b⟩ ≤ 1` and `ω(a, b) ≥ 0`. -/
theorem kle_neg_one_iff {a b : KAmb d} (ha : a ∈ kModel (-1) d) (hb : b ∈ kModel (-1) d) :
    KLe (-1) a b ↔ -1 < kPolar (-1) a b ∧ kPolar (-1) a b ≤ 1 ∧ 0 ≤ adsTime a b := by
  unfold KLe IsKFuture
  rw [kMetric_neg_one_eq, kForm_sub_smul ha hb, kTime_tangent]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by nlinarith, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by nlinarith, h3⟩

/-- **`KLt` at `κ = −1`**: `−1 < ⟨a, b⟩ < 1` and `ω(a, b) > 0`. -/
theorem klt_neg_one_iff {a b : KAmb d} (ha : a ∈ kModel (-1) d) (hb : b ∈ kModel (-1) d) :
    KLt (-1) a b ↔ -1 < kPolar (-1) a b ∧ kPolar (-1) a b < 1 ∧ 0 < adsTime a b := by
  unfold KLt
  rw [kMetric_neg_one_eq, kForm_sub_smul ha hb, kTime_tangent]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by nlinarith, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by nlinarith, h3⟩

theorem adsTime_kBase_left (q : KAmb d) : adsTime (kBase d) q = q.2.1 := by
  simp [adsTime, kBase]

theorem adsTime_kBase_right (q : KAmb d) : adsTime q (kBase d) = -q.2.1 := by
  simp [adsTime, kBase]

theorem kForm_neg_one (q : KAmb d) :
    kForm (-1) q = q.1 ^ 2 + q.2.1 ^ 2 - ‖q.2.2‖ ^ 2 := by
  simp only [kForm, Causal.Flat.minkQ]; ring

/-- **The local future of `p₀`**: `KLe(p₀, q)` iff `x₀ > −1` and `q_w` is future causal. -/
theorem kle_kBase_iff {q : KAmb d} (hq : q ∈ kModel (-1) d) :
    KLe (-1) (kBase d) q ↔ -1 < q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2.1 := by
  rw [kle_neg_one_iff (kBase_mem _) hq, kPolar_kBase, adsTime_kBase_left]

theorem klt_kBase_iff {q : KAmb d} (hq : q ∈ kModel (-1) d) :
    KLt (-1) (kBase d) q ↔ -1 < q.1 ∧ q.1 < 1 ∧ 0 < q.2.1 := by
  rw [klt_neg_one_iff (kBase_mem _) hq, kPolar_kBase, adsTime_kBase_left]

/-- **The barrier lemma** (at `κ = −1`): a point `q` of the closed local future of `p₀` which lies
in the causal future of a point `q₁` of its open local future lies in the open local future. On
the light cone of `p₀` (`x₀ = 1`) this is the achronality of the cone: `⟨q₁, q⟩ > 1`. -/
theorem klt_kBase_of_kle {q₁ q : KAmb d} (h₁ : q₁ ∈ kModel (-1) d) (h : q ∈ kModel (-1) d)
    (hq₁ : KLt (-1) (kBase d) q₁) (h1q : KLe (-1) q₁ q) (hq : KLe (-1) (kBase d) q) :
    KLt (-1) (kBase d) q := by
  rw [klt_kBase_iff h₁] at hq₁
  rw [kle_kBase_iff h] at hq
  rw [klt_kBase_iff h]
  rw [kle_neg_one_iff h₁ h] at h1q
  obtain ⟨ha1, ha2, hm⟩ := hq₁
  obtain ⟨hq1, hq2, hn⟩ := hq
  obtain ⟨-, hc, hω⟩ := h1q
  have e₁ : kForm (-1) q₁ = 1 := h₁
  have e : kForm (-1) q = 1 := h
  rw [kForm_neg_one] at e₁ e
  have hns := norm_nonneg q.2.2
  have hms := norm_nonneg q₁.2.2
  rcases hq2.lt_or_eq with hlt | heq
  · refine ⟨hq1, hlt, ?_⟩
    rcases hn.lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      rw [← h0] at e
      nlinarith
  · exfalso
    simp only [adsTime] at hω
    rw [heq] at hω e
    simp only [kPolar, Causal.Flat.minkB] at hc
    rw [heq] at hc
    set a := q₁.1
    set μ := q₁.2.1
    set nt := q.2.1
    set σ := ‖q₁.2.2‖
    have hnt : ‖q.2.2‖ = nt := by
      have : ‖q.2.2‖ ^ 2 = nt ^ 2 := by nlinarith
      have h' := (sq_eq_sq₀ hns hn).1 this
      exact h'
    have hCS : inner ℝ q₁.2.2 q.2.2 ≤ σ * nt := by
      rw [← hnt]; exact real_inner_le_norm _ _
    have hnt0 : 0 < a * nt := by nlinarith
    have hσ2 : σ ^ 2 = μ ^ 2 - (1 - a ^ 2) := by nlinarith
    have hσμ : σ < μ := by nlinarith
    have hnt1 : 0 < nt := by
      rcases hn.lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0] at hnt0; simp at hnt0
    have ha0 : 0 < a := by nlinarith
    have k1 : μ * (μ - σ) ≤ a * nt * (μ - σ) := by nlinarith
    have k2 : 1 - a ^ 2 ≤ 2 * μ * (μ - σ) := by nlinarith
    have k3 : a * nt * μ - a * inner ℝ q₁.2.2 q.2.2 ≥ a * nt * (μ - σ) := by nlinarith
    nlinarith

/-- The time reversal `(x₀, t, x) ↦ (x₀, −t, x)` of AdS. -/
def adsRev (a : KAmb d) : KAmb d := (a.1, (-a.2.1, a.2.2))

theorem adsRev_mem {a : KAmb d} (ha : a ∈ kModel (-1) d) : adsRev a ∈ kModel (-1) d := by
  have : kForm (-1) a = 1 := ha
  show kForm (-1) (adsRev a) = 1
  rw [kForm_neg_one] at this ⊢
  simp only [adsRev]; linarith [this]

theorem kPolar_adsRev (a b : KAmb d) : kPolar (-1) (adsRev a) (adsRev b) = kPolar (-1) a b := by
  simp only [kPolar, adsRev, Causal.Flat.minkB]; ring

theorem adsTime_adsRev (a b : KAmb d) : adsTime (adsRev a) (adsRev b) = -adsTime a b := by
  simp only [adsTime, adsRev]; ring

@[simp] theorem adsRev_kBase : adsRev (kBase d) = kBase d := by simp [adsRev, kBase]

/-- **Time reversal reverses the local relations.** -/
theorem kle_adsRev_iff {a b : KAmb d} (ha : a ∈ kModel (-1) d) (hb : b ∈ kModel (-1) d) :
    KLe (-1) (adsRev b) (adsRev a) ↔ KLe (-1) a b := by
  rw [kle_neg_one_iff (adsRev_mem hb) (adsRev_mem ha), kle_neg_one_iff ha hb, kPolar_adsRev,
    adsTime_adsRev, kPolar_comm (-1) b a]
  simp only [adsTime]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by linarith⟩

theorem klt_adsRev_iff {a b : KAmb d} (ha : a ∈ kModel (-1) d) (hb : b ∈ kModel (-1) d) :
    KLt (-1) (adsRev b) (adsRev a) ↔ KLt (-1) a b := by
  rw [klt_neg_one_iff (adsRev_mem hb) (adsRev_mem ha), klt_neg_one_iff ha hb, kPolar_adsRev,
    adsTime_adsRev, kPolar_comm (-1) b a]
  simp only [adsTime]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by linarith⟩

/-- **The barrier lemma, past version.** -/
theorem klt_kBase_of_kle' {q₁ q : KAmb d} (h₁ : q₁ ∈ kModel (-1) d) (h : q ∈ kModel (-1) d)
    (hq₁ : KLt (-1) q₁ (kBase d)) (h1q : KLe (-1) q q₁) (hq : KLe (-1) q (kBase d)) :
    KLt (-1) q (kBase d) := by
  have hb := kBase_mem (d := d) (-1)
  rw [← klt_adsRev_iff h₁ hb, adsRev_kBase] at hq₁
  rw [← kle_adsRev_iff h h₁] at h1q
  rw [← kle_adsRev_iff h hb, adsRev_kBase] at hq
  rw [← klt_adsRev_iff h hb, adsRev_kBase]
  exact klt_kBase_of_kle (adsRev_mem h₁) (adsRev_mem h) hq₁ h1q hq

/-- `KLt(p₀, q) ∧ KLt(q, p₀)` is impossible. -/
theorem not_klt_kBase_and {q : KAmb d} (hq : q ∈ kModel (-1) d) :
    ¬ (KLt (-1) (kBase d) q ∧ KLe (-1) q (kBase d)) := by
  rintro ⟨h1, h2⟩
  rw [klt_kBase_iff hq] at h1
  rw [kle_neg_one_iff hq (kBase_mem _), adsTime_kBase_right] at h2
  linarith [h1.2.2, h2.2.2]

end Rel

/-! ## 2. Causal curves through singular points -/

section Curves

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

/-- A window `(s − ε, s + ε) ∩ [0, 1]` of the parameter interval. -/
def parWin (s ε : ℝ) : Set ℝ := Ioo (s - ε) (s + ε) ∩ Icc 0 1

/-- **The clause at a regular parameter**: near `s` the curve lies in one chart of `A`, and reads
there as a curve monotone for the local relation `R` of `X_κ`. -/
def SingularChartStructure.RegClause (A : SingularKStructure κ M) (R : KAmb 2 → KAmb 2 → Prop)
    (γ : ℝ → M) (s : ℝ) : Prop :=
  ∃ e ∈ A.atlas, ∃ ε > 0, ∀ s₁ ∈ parWin s ε, γ s₁ ∈ e.source ∧
    ∀ s₂ ∈ parWin s ε, s₁ < s₂ → R (e (γ s₁) : KAmb 2) (e (γ s₂) : KAmb 2)

/-- The `α`-coordinate `r cos t` of a point `[[σ, t], r]` of `susp(BiSusp L)` on its page. -/
def pageA {L : Type*} [TopologicalSpace L] : Susp (BiSusp L) → ℝ :=
  pageLift (fun _ a _ => a) (fun _ _ _ => rfl)

/-- The `β`-coordinate `r sin t ≥ 0`. -/
def pageB {L : Type*} [TopologicalSpace L] : Susp (BiSusp L) → ℝ :=
  pageLift (fun _ _ b => b) (fun _ _ _ => rfl)

/-- `susp(H) ∖ {vertex}`, the cone `e(H)` over `H ⊆ Σ` (vertex excluded). -/
def suspCone {S : Type*} (H : Set S) : Set (Susp S) := Susp.mk '' (H ×ˢ Ioi 0)

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **The development of the singular line of `e(𝔢(L))`**: the point `[±p̄, r]` (page coordinate
`α = ±r`) goes to `Ξ_κ(α p)`, the vertex to `p₀`. Canonical: every chart change of `e(𝔢(L))`
fixes it. -/
def GammaLinkCircle.lineVal (C : GammaLinkCircle L) (κ : ℝ) (z : Susp (BiSusp L)) : KAmb 2 :=
  kStraight κ (pageA z • (C.pt : 𝕄))

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- **The developed values of a point of `e(𝔢(L))`**: at a regular point, its values in the charts;
on the singular line, the development `lineVal` of the line. -/
def IsDevVal (κ : ℝ) (y : Susp (BiSusp L)) (q : KAmb 2) : Prop :=
  (y ∉ (Δ.liftedSusp.kSuspStructure κ).sing ∧ ∃ e ∈ (Δ.liftedSusp.kSuspStructure κ).atlas,
      y ∈ e.source ∧ q = (e y : KAmb 2)) ∨
    (y ∈ (Δ.liftedSusp.kSuspStructure κ).sing ∧ q = C.lineVal κ y)

/-- **The clause at a parameter on the singular line of `e(𝔢(L))`**: near `s`, every pair of
parameters `s₁ < s₂` one of which is on the line is `R`-related through the developed values (the
line read through its canonical development, the other point in any chart). It lets a curve cross
the line, or run along it (a time-like or light-like line), but not run along a space-like line
(two points of it are never related). -/
def LineClause (κ : ℝ) (R : KAmb 2 → KAmb 2 → Prop) (γ : ℝ → Susp (BiSusp L)) (s : ℝ) : Prop :=
  ∃ ε > 0, ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε, s₁ < s₂ →
    (γ s₁ ∈ (Δ.liftedSusp.kSuspStructure κ).sing ∨ γ s₂ ∈ (Δ.liftedSusp.kSuspStructure κ).sing) →
    ∀ q₁ q₂, Δ.IsDevVal κ (γ s₁) q₁ → Δ.IsDevVal κ (γ s₂) q₂ → R q₁ q₂

/-- **An `R`-curve of `e(𝔢(L))`** on `[0, 1]` (`R = KLt κ`: future time-like; `R = KLe κ`: future
causal): continuous, read in the charts at its regular parameters, through the developed line at
its singular ones. -/
def IsCurve (κ : ℝ) (R : KAmb 2 → KAmb 2 → Prop) (γ : ℝ → Susp (BiSusp L)) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ (Δ.liftedSusp.kSuspStructure κ).sing →
      (Δ.liftedSusp.kSuspStructure κ).RegClause R γ s) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (Δ.liftedSusp.kSuspStructure κ).sing → Δ.LineClause κ R γ s

/-- **`I⁺(x)` in `e(𝔢(L))`**: the final extremities of the future time-like curves from `x`. -/
def chronFuture (κ : ℝ) (x : Susp (BiSusp L)) : Set (Susp (BiSusp L)) :=
  {y | ∃ γ, Δ.IsCurve κ (KLt κ) γ ∧ γ 0 = x ∧ γ 1 = y}

/-- **`I⁻(x)`**: the initial extremities of the future time-like curves ending at `x`. -/
def chronPast (κ : ℝ) (x : Susp (BiSusp L)) : Set (Susp (BiSusp L)) :=
  {y | ∃ γ, Δ.IsCurve κ (KLt κ) γ ∧ γ 0 = y ∧ γ 1 = x}

/-- **`J⁺(x)`**: the final extremities of the future causal curves from `x`. -/
def causalFuture (κ : ℝ) (x : Susp (BiSusp L)) : Set (Susp (BiSusp L)) :=
  {y | ∃ γ, Δ.IsCurve κ (KLe κ) γ ∧ γ 0 = x ∧ γ 1 = y}

/-- **`J⁻(x)`.** -/
def causalPast (κ : ℝ) (x : Susp (BiSusp L)) : Set (Susp (BiSusp L)) :=
  {y | ∃ γ, Δ.IsCurve κ (KLe κ) γ ∧ γ 0 = y ∧ γ 1 = x}

end GammaLinkCircle.DevData

/-- **A future `R`-curve of a singular κ-spacetime** (`R = KLt κ`: time-like, `R = KLe κ`:
causal), on `[0, 1]`: continuous; at a regular parameter read in a chart of `A`; at a parameter
on a singular line read, near it, in **some** local model `e(𝔢(L))` (an isomorphism `φ` onto an
open subset of it) as a curve of the model (`GX.GammaLinkCircle.DevData.LineClause`); through an
interaction it only passes continuously (the former reading, DEC-255 (a); the curve of record through
interactions is `GX.SingularChartStructure.IsCurveV` of `GX.BBS.InteractionClause`, with the vertex clause,
DEC-269 (c), equal to this one off interactions; l.1031–1034: « allowing them to cross an interaction or
a space-like singular line, or to go for a while along a time-like or a light-like singular
line »). -/
def SingularChartStructure.IsCurve (A : SingularKStructure κ M) (R : KAmb 2 → KAmb 2 → Prop)
    (γ : ℝ → M) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ A.sing → A.RegClause R γ s) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, A.IsSingLinePoint (γ s) →
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
        (φ : OpenPartialHomeomorph M (Susp (BiSusp L))),
        A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ ∧ ∃ ε > 0, (∀ s₁ ∈ parWin s ε, γ s₁ ∈ φ.source) ∧
          ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε, s₁ < s₂ → (γ s₁ ∈ A.sing ∨ γ s₂ ∈ A.sing) →
            ∀ q₁ q₂, Δ.IsDevVal κ (φ (γ s₁)) q₁ → Δ.IsDevVal κ (φ (γ s₂)) q₂ → R q₁ q₂

namespace SingularChartStructure

variable (A : SingularKStructure κ M)

/-- **`I⁺(x)`** (l.1035–1037): the final extremities of the future time-like curves from `x`. -/
def chronFuture (x : M) : Set M := {y | ∃ γ, A.IsCurve (KLt κ) γ ∧ γ 0 = x ∧ γ 1 = y}

/-- **`I⁻(x)`** (l.1037). -/
def chronPast (x : M) : Set M := {y | ∃ γ, A.IsCurve (KLt κ) γ ∧ γ 0 = y ∧ γ 1 = x}

/-- **`J⁺(x)`** (l.1037). -/
def causalFuture (x : M) : Set M := {y | ∃ γ, A.IsCurve (KLe κ) γ ∧ γ 0 = x ∧ γ 1 = y}

/-- **`J⁻(x)`** (l.1037). -/
def causalPast (x : M) : Set M := {y | ∃ γ, A.IsCurve (KLe κ) γ ∧ γ 0 = y ∧ γ 1 = x}

end SingularChartStructure

end Curves

/-! ## 3. The local future and past of the vertex of `e(𝔢(L))` at `κ = −1` -/

section Vertex

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)

theorem kStrX_of_nonneg {y : ℝ} (hy : 0 ≤ y) : kStrX y = (4 - y) / (4 + y) := by
  rcases hy.lt_or_eq with h | h
  · exact kStrX_of_pos h
  · subst h; rw [kStrX_of_nonpos le_rfl]; norm_num

theorem kStrM_of_nonneg {y : ℝ} (hy : 0 ≤ y) : kStrM y = 4 / (4 + y) := by
  rcases hy.lt_or_eq with h | h
  · exact kStrM_of_pos h
  · subst h; rw [kStrM_of_nonpos le_rfl]; norm_num

/-- **A time-like geodesic through `p₀`**: `t ↦ Ξ₋₁(t w)`, `w` future time-like, is
chronological on each side of `p₀`. -/
theorem klt_kStraight_smul {w : 𝕄} (hw : Causal.Flat.IsFutureTimelike w) {t₁ t₂ : ℝ}
    (h12 : t₁ < t₂) (h0 : 0 ≤ t₁ * t₂) :
    KLt (-1) (kStraight (-1) (t₁ • w)) (kStraight (-1) (t₂ • w)) := by
  rw [klt_neg_one_iff (kE_subset _ (kStraight_mem_kE _ _)) (kE_subset _ (kStraight_mem_kE _ _))]
  set c := -Causal.Flat.minkQ w
  have hc : 0 < c := by simp only [c]; linarith [hw.2]
  have hy : ∀ t : ℝ, (-1) * Causal.Flat.minkQ (t • w) = c * t ^ 2 := fun t => by
    rw [Causal.Flat.minkQ_smul]; simp only [c]; ring
  have hy0 : ∀ t : ℝ, 0 ≤ c * t ^ 2 := fun t => by positivity
  simp only [kStraight, kPolar, adsTime, hy, kStrX_of_nonneg (hy0 _), kStrM_of_nonneg (hy0 _)]
  have hB : Causal.Flat.minkB (t₁ • w) (t₂ • w) = -(t₁ * t₂ * c) := by
    rw [Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB]
    simp only [c]; ring
  simp only [Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right] at hB ⊢
  have hD1 : 0 < 4 + c * t₁ ^ 2 := by positivity
  have hD2 : 0 < 4 + c * t₂ ^ 2 := by positivity
  have hwt := hw.1
  have hB' : Causal.Flat.minkB w w = -c := by
    rw [← Causal.Flat.minkQ_eq_minkB]; simp only [c]; ring
  rw [hB']
  simp only [Prod.smul_fst, smul_eq_mul]
  have h4 : 0 < 4 + c * t₁ * t₂ := by nlinarith
  have h21 : 0 < t₂ - t₁ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have key : ∀ E : ℝ, E + 1 = 2 * (4 + c * t₁ * t₂) ^ 2 /
        ((4 + c * t₁ ^ 2) * (4 + c * t₂ ^ 2)) → -1 < E := fun E h => by
      have : 0 < 2 * (4 + c * t₁ * t₂) ^ 2 / ((4 + c * t₁ ^ 2) * (4 + c * t₂ ^ 2)) := by
        positivity
      linarith
    apply key
    field_simp
    ring
  · have key : ∀ E : ℝ, 1 - E = 8 * c * (t₂ - t₁) ^ 2 /
        ((4 + c * t₁ ^ 2) * (4 + c * t₂ ^ 2)) → E < 1 := fun E h => by
      have : 0 < 8 * c * (t₂ - t₁) ^ 2 / ((4 + c * t₁ ^ 2) * (4 + c * t₂ ^ 2)) := by
        positivity
      linarith
    apply key
    field_simp
    ring
  · have key : ∀ E : ℝ, E = 4 * w.1 * (t₂ - t₁) * (4 + c * t₁ * t₂) /
        ((4 + c * t₁ ^ 2) * (4 + c * t₂ ^ 2)) → 0 < E := fun E h => by
      rw [h]; positivity
    apply key
    field_simp
    ring

/-- The time sign: `t` for the future (`b = true`), `−t` for the past. -/
def tSign (b : Bool) (x : ℝ) : ℝ := if b then x else -x

theorem continuous_tSign (b : Bool) : Continuous (tSign b) := by
  cases b
  · exact continuous_neg
  · exact continuous_id

/-- The open local future (`b = true`) or past (`b = false`) of `p₀`, in coordinates. -/
def openCone (b : Bool) : Set (KAmb 2) := {q | -1 < q.1 ∧ q.1 < 1 ∧ 0 < tSign b q.2.1}

/-- Its closure in `E_κ(p₀)`, in coordinates. -/
def closedCone (b : Bool) : Set (KAmb 2) := {q | q.1 ≤ 1 ∧ 0 ≤ tSign b q.2.1}

theorem isOpen_openCone (b : Bool) : IsOpen (openCone b) := by
  have h1 : Continuous fun q : KAmb 2 => q.1 := continuous_fst
  have h2 : Continuous fun q : KAmb 2 => tSign b q.2.1 :=
    (continuous_tSign b).comp (continuous_fst.comp continuous_snd)
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    (isOpen_lt continuous_const h2))

theorem isClosed_closedCone (b : Bool) : IsClosed (closedCone b) := by
  have h1 : Continuous fun q : KAmb 2 => q.1 := continuous_fst
  have h2 : Continuous fun q : KAmb 2 => tSign b q.2.1 :=
    (continuous_tSign b).comp (continuous_fst.comp continuous_snd)
  exact (isClosed_le h1 continuous_const).inter (isClosed_le continuous_const h2)

/-- The relation to `p₀` of the cones: `KLt(p₀, q)` for the future, `KLt(q, p₀)` for the past. -/
def baseRel (R : KAmb 2 → KAmb 2 → Prop) (b : Bool) (q : KAmb 2) : Prop :=
  if b then R (kBase 2) q else R q (kBase 2)

theorem mem_openCone_iff {b : Bool} {q : KAmb 2} (hq : q ∈ kModel (-1) 2) :
    q ∈ openCone b ↔ baseRel (KLt (-1)) b q := by
  cases b
  · simp only [baseRel, Bool.false_eq_true, if_false]
    rw [klt_neg_one_iff hq (kBase_mem _), kPolar_comm, kPolar_kBase, adsTime_kBase_right]
    simp [openCone, tSign]
  · simp only [baseRel, if_true]
    rw [klt_kBase_iff hq]
    simp [openCone, tSign]

theorem mem_closedCone_iff {b : Bool} {q : KAmb 2} (hq : q ∈ kModel (-1) 2) (h1 : -1 < q.1) :
    q ∈ closedCone b ↔ baseRel (KLe (-1)) b q := by
  cases b
  · simp only [baseRel, Bool.false_eq_true, if_false]
    rw [kle_neg_one_iff hq (kBase_mem _), kPolar_comm, kPolar_kBase, adsTime_kBase_right]
    simp [closedCone, tSign, h1]
  · simp only [baseRel, if_true]
    rw [kle_kBase_iff hq]
    simp [closedCone, tSign, h1]

theorem openCone_subset_closedCone (b : Bool) : openCone b ⊆ closedCone b :=
  fun _ h => ⟨h.2.1.le, h.2.2.le⟩

theorem kLin_kBase (A : 𝕄 ≃ₗ[ℝ] 𝕄) : kLin A (kBase 2) = kBase 2 := by
  simp [kLin_apply, kBase]

/-- The cones are invariant under `diag(1, A)`, `A ∈ SO₀(1,2)`, on `X₋₁`. -/
theorem kLin_mem_openCone_iff (A : Causal.Flat.lorentz 2) {b : Bool} {q : KAmb 2}
    (hq : q ∈ kModel (-1) 2) :
    kLin (A : 𝕄 ≃ₗ[ℝ] 𝕄) q ∈ openCone b ↔ q ∈ openCone b := by
  have hq' : kLin (A : 𝕄 ≃ₗ[ℝ] 𝕄) q ∈ kModel (-1) 2 :=
    kGroup_mem_kModel (kLin_mem_kGroup (-1) A.2) hq
  rw [mem_openCone_iff hq, mem_openCone_iff hq']
  have hs := fun x y => klt_smul_iff (κ := (-1 : ℝ)) (kLinGroup (-1) 2 A) (a := x) (b := y)
  cases b
  · simp only [baseRel, Bool.false_eq_true, if_false]
    have := hs q (kBase 2) hq
    simp only [kLinGroup] at this
    rw [kLin_kBase] at this
    exact this
  · simp only [baseRel, if_true]
    have := hs (kBase 2) q (kBase_mem _)
    simp only [kLinGroup] at this
    rw [kLin_kBase] at this
    exact this

theorem kLin_mem_closedCone_iff (A : Causal.Flat.lorentz 2) {b : Bool} {q : KAmb 2}
    (hq : q ∈ kModel (-1) 2) (h1 : -1 < q.1) :
    kLin (A : 𝕄 ≃ₗ[ℝ] 𝕄) q ∈ closedCone b ↔ q ∈ closedCone b := by
  have hq' : kLin (A : 𝕄 ≃ₗ[ℝ] 𝕄) q ∈ kModel (-1) 2 :=
    kGroup_mem_kModel (kLin_mem_kGroup (-1) A.2) hq
  rw [mem_closedCone_iff hq h1, mem_closedCone_iff hq' (by simpa using h1)]
  have hs := fun x y => kle_smul_iff (κ := (-1 : ℝ)) (kLinGroup (-1) 2 A) (a := x) (b := y)
  cases b
  · simp only [baseRel, Bool.false_eq_true, if_false]
    have := hs q (kBase 2) hq
    simp only [kLinGroup] at this
    rw [kLin_kBase] at this
    exact this
  · simp only [baseRel, if_true]
    have := hs (kBase 2) q (kBase_mem _)
    simp only [kLinGroup] at this
    rw [kLin_kBase] at this
    exact this

/-- **The barrier lemma for the cones** (future and past). -/
theorem mem_openCone_of_barrier {b : Bool} {q₁ q : KAmb 2} (h₁ : q₁ ∈ kModel (-1) 2)
    (h : q ∈ kModel (-1) 2) (hq1 : -1 < q.1) (hq₁ : q₁ ∈ openCone b)
    (hrel : if b then KLe (-1) q₁ q else KLe (-1) q q₁) (hq : q ∈ closedCone b) :
    q ∈ openCone b := by
  rw [mem_openCone_iff h₁] at hq₁
  rw [mem_closedCone_iff h hq1] at hq
  rw [mem_openCone_iff h]
  cases b
  · simp only [baseRel, Bool.false_eq_true, if_false] at hq₁ hq hrel ⊢
    exact klt_kBase_of_kle' h₁ h hq₁ hrel hq
  · simp only [baseRel, if_true] at hq₁ hq hrel ⊢
    exact klt_kBase_of_kle h₁ h hq₁ hrel hq

theorem pageA_mk (σ : L) (t : Icc (0 : ℝ) Real.pi) (r : ℝ≥0) :
    pageA (Susp.mk (BiSusp.mk σ t, r)) = (r : ℝ) * Real.cos t := rfl

theorem pageB_mk (σ : L) (t : Icc (0 : ℝ) Real.pi) (r : ℝ≥0) :
    pageB (Susp.mk (BiSusp.mk σ t, r)) = (r : ℝ) * Real.sin t := rfl

theorem continuous_pageA [CompactSpace L] : Continuous (pageA : Susp (BiSusp L) → ℝ) :=
  continuous_pageLift (by fun_prop)

theorem continuous_pageB [CompactSpace L] : Continuous (pageB : Susp (BiSusp L) → ℝ) :=
  continuous_pageLift (by fun_prop)

theorem pageA_of_mem_O {x : Susp (BiSusp L)} (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    pageA x = 0 := by
  obtain ⟨⟨y, r⟩, rfl⟩ := Susp.mk_surjective x
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
  have hr : r = 0 := hx
  rw [pageA_mk, hr, NNReal.coe_zero, zero_mul]

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

theorem sing_eq (κ : ℝ) : (Δ.liftedSusp.kSuspStructure κ).sing =
    Susp.O ∪ Susp.mk '' (BiSusp.poles L ×ˢ univ) := rfl

theorem pageB_of_mem_sing {κ : ℝ} {z : Susp (BiSusp L)}
    (hz : z ∈ (Δ.liftedSusp.kSuspStructure κ).sing) : pageB z = 0 := by
  rcases hz with hz | ⟨⟨y, r⟩, ⟨hy, -⟩, rfl⟩
  · obtain ⟨⟨y, r⟩, rfl⟩ := Susp.mk_surjective z
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
    have hr : r = 0 := hz
    rw [pageB_mk, hr, NNReal.coe_zero, zero_mul]
  · obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
    change BiSusp.ht (BiSusp.mk σ t) = 0 ∨ BiSusp.ht (BiSusp.mk σ t) = Real.pi at hy
    rw [BiSusp.ht_mk] at hy
    show pageB (Susp.mk (BiSusp.mk σ t, r)) = 0
    rw [pageB_mk]
    rcases hy with h | h <;> rw [h] <;> simp

/-- The vertex is singular. -/
theorem mem_sing_of_mem_O {κ : ℝ} {x : Susp (BiSusp L)}
    (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) : x ∈ (Δ.liftedSusp.kSuspStructure κ).sing :=
  Or.inl hx

/-- **The points of a chart of `e(𝔢(L))`.** -/
theorem exists_of_mem_atlas {κ : ℝ} {e : OpenPartialHomeomorph (Susp (BiSusp L)) (kModel κ 2)}
    (he : e ∈ (Δ.liftedSusp.kSuspStructure κ).atlas) {y : Susp (BiSusp L)} (hy : y ∈ e.source) :
    ∃ (c : OpenPartialHomeomorph L (Link C.pt)) (W : L → 𝕄) (hW : IsConeLift c W),
      Δ.IsLiftOf c W ∧ e = (liftedConeChart c W hW).kConeChart κ ∧
      ∃ (σ : L) (t : Icc (0 : ℝ) Real.pi) (r : ℝ≥0), σ ∈ c.source ∧ 0 < (t : ℝ) ∧
        (t : ℝ) < Real.pi ∧ 0 < r ∧ y = Susp.mk (BiSusp.mk σ t, r) := by
  obtain ⟨a, ⟨c, W, hW, hl, rfl⟩, rfl⟩ := he
  refine ⟨c, W, hW, hl, rfl, ?_⟩
  rw [LiftedChart.kConeChart_source] at hy
  obtain ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩ := hy
  change x ∈ (suspChart c W hW).source at hx
  rw [suspChart_source] at hx
  obtain ⟨q, ⟨hq1, hq2, hq3⟩, rfl⟩ := hx
  exact ⟨q.1, q.2, r, hq1, hq2, hq3, hr, rfl⟩

/-- **A chart value, normalised**: in any chart, the value at `[[σ, t], r]` is, up to an element
of `Γ_p`, `Ξ_κ(α p + β w(s))` with `(α, β)` the page coordinates and `s ∈ [0, 1]` (a fundamental
domain of the covering). -/
theorem exists_kLin_chart_eq {κ : ℝ} {e : OpenPartialHomeomorph (Susp (BiSusp L)) (kModel κ 2)}
    (he : e ∈ (Δ.liftedSusp.kSuspStructure κ).atlas) {y : Susp (BiSusp L)} (hy : y ∈ e.source) :
    ∃ (g : GammaP C.pt) (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧
      kLin (((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)) (e y : KAmb 2) =
        kStraight κ (pageA y • (C.pt : 𝕄) + pageB y • Δ.vlift s) := by
  obtain ⟨c, W, hW, hl, rfl, σ, t, r, hσ, -, -, -, rfl⟩ := Δ.exists_of_mem_atlas he hy
  obtain ⟨s₀, hs₀, A, hA⟩ := hl σ hσ
  have hW0 : W σ = ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift s₀) := by
    have := hA.self_of_nhds; rwa [hs₀] at this
  set n : ℤ := ⌊s₀⌋
  set s := s₀ - n
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨by simp only [s, n]; linarith [Int.floor_le s₀],
    by simp only [s, n]; linarith [Int.lt_floor_add_one s₀]⟩
  have hv : Δ.vlift s₀ = (((Δ.hol ^ n : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (Δ.vlift s) := by
    rw [← Δ.vlift_add_int n s]; congr 1; simp only [s]; ring
  set h : GammaP C.pt := A * Δ.hol ^ n
  have hWh : W σ = ((h : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift s) := by
    rw [hW0, hv, gammaP_coe_mul_apply]
  refine ⟨h⁻¹, s, hs, ?_⟩
  have hp : (((h⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (C.pt : 𝕄) = C.pt :=
    (h⁻¹).2
  rw [LiftedChart.kConeChart_mk, ← kStraight_lorentz κ ((h⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2).2]
  congr 1
  show (((h⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      ((r : ℝ) • suspVec C.pt W (BiSusp.mk σ t)) = _
  rw [suspVec_mk, arcVec, hWh, map_smul, map_add, map_smul, map_smul, hp, gammaP_coe_inv_apply,
    pageA_mk, pageB_mk, smul_add, smul_smul, smul_smul]

/-- **Two charts at a regular point differ by `diag(1, A)`**, `A ∈ SO₀(1,2)`. -/
theorem exists_kLin_of_mem_atlas {κ : ℝ} {e e' : OpenPartialHomeomorph (Susp (BiSusp L)) (kModel κ 2)}
    (he : e ∈ (Δ.liftedSusp.kSuspStructure κ).atlas) (he' : e' ∈ (Δ.liftedSusp.kSuspStructure κ).atlas)
    {y : Susp (BiSusp L)} (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    ∃ A : Causal.Flat.lorentz 2, (e' y : KAmb 2) = kLin (A : 𝕄 ≃ₗ[ℝ] 𝕄) (e y : KAmb 2) := by
  obtain ⟨a, ha, rfl⟩ := he
  obtain ⟨b, hb, rfl⟩ := he'
  rw [LiftedChart.kConeChart_source] at hy hy'
  obtain ⟨q, hq, rfl⟩ := hy
  obtain ⟨q', hq', hqq'⟩ := hy'
  have hqe : q' = q := Susp.eq_of_mk_eq_of_pos hqq' hq'.2
  rw [hqe] at hq'
  obtain ⟨g, hg⟩ := Δ.liftedSusp.compatible a ha b hb q.1 ⟨hq.1, hq'.1⟩
  have hev := LiftedChart.kConeChart_eventually_eq κ hg hq.2
  refine ⟨g, ?_⟩
  rw [show Susp.mk q = Susp.mk (q.1, q.2) from rfl, hev.self_of_nhds]
  rfl

/-- The developed values lie in `E_κ(p₀) ⊆ X_κ`. -/
theorem IsDevVal.mem {κ : ℝ} {y : Susp (BiSusp L)} {q : KAmb 2} (h : Δ.IsDevVal κ y q) :
    q ∈ kModel κ 2 ∧ -1 < q.1 := by
  rcases h with ⟨-, e, he, hy, rfl⟩ | ⟨-, rfl⟩
  · refine ⟨(e y).2, ?_⟩
    obtain ⟨a, -, rfl⟩ := he
    rw [LiftedChart.kConeChart_source] at hy
    obtain ⟨q, -, rfl⟩ := hy
    rw [LiftedChart.kConeChart_mk]
    exact (kStraight_mem_kE κ _).2
  · exact ⟨kE_subset κ (kStraight_mem_kE κ _), (kStraight_mem_kE κ _).2⟩

theorem exists_isDevVal (κ : ℝ) (y : Susp (BiSusp L)) : ∃ q, Δ.IsDevVal κ y q := by
  by_cases hy : y ∈ (Δ.liftedSusp.kSuspStructure κ).sing
  · exact ⟨_, Or.inr ⟨hy, rfl⟩⟩
  · obtain ⟨e, he, hye⟩ := (Δ.liftedSusp.kSuspStructure κ).exists_chart hy
    exact ⟨_, Or.inl ⟨hy, e, he, hye, rfl⟩⟩

/-- **Near a point of the singular line, the developed values are near its development**, up to
`diag(1, A)`, `A ∈ SO₀(1,2)`: the page coordinates are continuous and the lift `w` is bounded on
the fundamental domain `[0, 1]`. -/
theorem eventually_isDevVal_near (κ : ℝ) {z : Susp (BiSusp L)}
    (hz : z ∈ (Δ.liftedSusp.kSuspStructure κ).sing) {N : Set (KAmb 2)}
    (hN : N ∈ 𝓝 (C.lineVal κ z)) :
    ∀ᶠ y in 𝓝 z, ∀ q, Δ.IsDevVal κ y q → ∃ A : Causal.Flat.lorentz 2,
      kLin (A : 𝕄 ≃ₗ[ℝ] 𝕄) q ∈ N := by
  haveI : CompactSpace L := by obtain ⟨e⟩ := C.isCircle; exact e.symm.compactSpace
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Δ.continuous_vlift.continuousOn (s := Icc (0 : ℝ) 1))
  have hpre := (continuous_kStraight κ).continuousAt.preimage_mem_nhds hN
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hpre
  set P := ‖(C.pt : 𝕄)‖
  have hP : 0 ≤ P := norm_nonneg _
  set δ := η / (2 * (P + |K| + 1))
  have hden : 0 < 2 * (P + |K| + 1) := by positivity
  have hδ : 0 < δ := div_pos hη hden
  have hδη : δ * P + δ * |K| < η := by
    have : δ * (2 * (P + |K| + 1)) = η := div_mul_cancel₀ η hden.ne'
    nlinarith [abs_nonneg K]
  have hA := (continuous_pageA.tendsto z).eventually (Metric.ball_mem_nhds (pageA z) hδ)
  have hB := (continuous_pageB.tendsto z).eventually (Metric.ball_mem_nhds (pageB z) hδ)
  filter_upwards [hA, hB] with y hyA hyB
  rw [Real.dist_eq] at hyA hyB
  rw [Δ.pageB_of_mem_sing hz, sub_zero] at hyB
  have key : ∀ v : 𝕄, ‖v‖ ≤ |K| → pageA y • (C.pt : 𝕄) + pageB y • v ∈
      Metric.ball (pageA z • (C.pt : 𝕄)) η := fun v hv => by
    rw [Metric.mem_ball, dist_eq_norm]
    have e1 : pageA y • (C.pt : 𝕄) + pageB y • v - pageA z • (C.pt : 𝕄) =
        (pageA y - pageA z) • (C.pt : 𝕄) + pageB y • v := by rw [sub_smul]; abel
    rw [e1]
    calc ‖(pageA y - pageA z) • (C.pt : 𝕄) + pageB y • v‖
        ≤ ‖(pageA y - pageA z) • (C.pt : 𝕄)‖ + ‖pageB y • v‖ := norm_add_le _ _
      _ = |pageA y - pageA z| * P + |pageB y| * ‖v‖ := by rw [norm_smul, norm_smul]; rfl
      _ ≤ δ * P + δ * |K| := by
          gcongr
      _ < η := hδη
  intro q hq
  rcases hq with ⟨-, e, he, hye, rfl⟩ | ⟨-, rfl⟩
  · obtain ⟨g, s, hs, h⟩ := Δ.exists_kLin_chart_eq he hye
    refine ⟨(g : Causal.Flat.lorentz 2), ?_⟩
    rw [h]
    exact hball (key _ ((hK s hs).trans (le_abs_self K)))
  · refine ⟨1, ?_⟩
    have h1 : kLin (((1 : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)) (C.lineVal κ y) =
        C.lineVal κ y := by simp [kLin_apply]
    rw [h1, GammaLinkCircle.lineVal]
    have := key 0 (by simp)
    rw [smul_zero, add_zero] at this
    exact hball this

/-- **A point of the open local future (`b = true`) or past of the vertex**: at a regular point,
its values in every chart lie in the open cone of `p₀`; on the line, its development does. -/
def IsFut (b : Bool) (y : Susp (BiSusp L)) : Prop :=
  (y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧ ∀ e ∈ (Δ.liftedSusp.kSuspStructure (-1)).atlas,
      y ∈ e.source → (e y : KAmb 2) ∈ openCone b) ∨
    (y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧ C.lineVal (-1) y ∈ openCone b)

theorem IsFut.dev {b : Bool} {y : Susp (BiSusp L)} (h : Δ.IsFut b y) {q : KAmb 2}
    (hq : Δ.IsDevVal (-1) y q) : q ∈ openCone b := by
  rcases h with ⟨hy, h⟩ | ⟨hy, h⟩ <;> rcases hq with ⟨hy', e, he, hye, rfl⟩ | ⟨hy', rfl⟩
  · exact h e he hye
  · exact absurd hy' hy
  · exact absurd hy hy'
  · exact h

theorem isFut_of_dev {b : Bool} {y : Susp (BiSusp L)}
    (h : ∀ q, Δ.IsDevVal (-1) y q → q ∈ openCone b) : Δ.IsFut b y := by
  by_cases hy : y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing
  · exact Or.inr ⟨hy, h _ (Or.inr ⟨hy, rfl⟩)⟩
  · exact Or.inl ⟨hy, fun e he hye => h _ (Or.inl ⟨hy, e, he, hye, rfl⟩)⟩

theorem notMem_sing_of_mem_source {κ : ℝ} {e : OpenPartialHomeomorph (Susp (BiSusp L)) (kModel κ 2)}
    (he : e ∈ (Δ.liftedSusp.kSuspStructure κ).atlas) {y : Susp (BiSusp L)} (hy : y ∈ e.source) :
    y ∉ (Δ.liftedSusp.kSuspStructure κ).sing := by
  have : y ∈ support (Δ.liftedSusp.kSuspStructure κ).atlas := mem_support.2 ⟨e, he, hy⟩
  rw [(Δ.liftedSusp.kSuspStructure κ).support_eq] at this
  exact this

/-- **The open local future (past) of the vertex is open.** -/
theorem isOpen_isFut (b : Bool) : IsOpen {y | Δ.IsFut b y} := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  by_cases hs : y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing
  · have hlv : C.lineVal (-1) y ∈ openCone b := by
      rcases hy with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd hs h
      · exact h
    filter_upwards [Δ.eventually_isDevVal_near (-1) hs ((isOpen_openCone b).mem_nhds hlv)]
      with y' hy'
    refine Δ.isFut_of_dev fun q hq => ?_
    obtain ⟨A, hA⟩ := hy' q hq
    exact (kLin_mem_openCone_iff A (IsDevVal.mem Δ hq).1).1 hA
  · obtain ⟨e, he, hye⟩ := (Δ.liftedSusp.kSuspStructure (-1)).exists_chart hs
    have hcont : ∀ᶠ y' in 𝓝 y, (e y' : KAmb 2) ∈ openCone b := by
      have hc : ContinuousAt (fun y' => (e y' : KAmb 2)) y :=
        continuous_subtype_val.continuousAt.comp (e.continuousAt hye)
      have hy0 : (e y : KAmb 2) ∈ openCone b := by
        rcases hy with ⟨-, h⟩ | ⟨h, -⟩
        · exact h e he hye
        · exact absurd h hs
      exact hc.preimage_mem_nhds ((isOpen_openCone b).mem_nhds hy0)
    filter_upwards [hcont, e.open_source.mem_nhds hye] with y' h1 h2
    refine Or.inl ⟨Δ.notMem_sing_of_mem_source he h2, fun e' he' hy'e' => ?_⟩
    obtain ⟨A, hA⟩ := Δ.exists_kLin_of_mem_atlas he he' h2 hy'e'
    rw [hA]
    exact (kLin_mem_openCone_iff A (e y').2).2 h1

/-- **Its closure lies in the closed cone**: every developed value of a point of the closure of
the open local future (past) of the vertex lies in the closed cone of `p₀`. -/
theorem mem_closedCone_of_mem_closure {b : Bool} {y : Susp (BiSusp L)}
    (hy : y ∈ closure {y | Δ.IsFut b y}) {q : KAmb 2} (hq : Δ.IsDevVal (-1) y q) :
    q ∈ closedCone b := by
  rw [mem_closure_iff_nhds] at hy
  by_contra hqc
  have hN : (closedCone b)ᶜ ∈ 𝓝 q := (isClosed_closedCone b).isOpen_compl.mem_nhds hqc
  rcases hq with ⟨-, e, he, hye, rfl⟩ | ⟨hs, rfl⟩
  · have hc : ContinuousAt (fun y' => (e y' : KAmb 2)) y :=
      continuous_subtype_val.continuousAt.comp (e.continuousAt hye)
    obtain ⟨y', ⟨h1, h2⟩, h3⟩ := hy _ (inter_mem (hc.preimage_mem_nhds hN)
      (e.open_source.mem_nhds hye))
    exact h1 (openCone_subset_closedCone b (IsFut.dev Δ h3
      (Or.inl ⟨Δ.notMem_sing_of_mem_source he h2, e, he, h2, rfl⟩)))
  · obtain ⟨y', h1, h2⟩ := hy _ (Δ.eventually_isDevVal_near (-1) hs hN)
    obtain ⟨q', hq'⟩ := Δ.exists_isDevVal (-1) y'
    obtain ⟨A, hA⟩ := h1 q' hq'
    have hm := IsDevVal.mem Δ hq'
    exact hA ((kLin_mem_closedCone_iff A hm.1 hm.2).2
      (openCone_subset_closedCone b (IsFut.dev Δ h2 hq')))

theorem mem_piece_hypPiece_iff (σ : HS 2) (b : Bool) :
    σ ∈ HS.piece 2 (hypPiece b) ↔ HypCone b (σ : 𝕄) := by
  cases b <;> exact Iff.rfl

theorem kStrX_lt_one_iff (y : ℝ) : kStrX y < 1 ↔ 0 < y := by
  rcases le_or_gt y 0 with hy | hy
  · rw [kStrX_of_nonpos hy]
    constructor
    · intro h
      have := Real.one_le_sqrt.2 (show (1 : ℝ) ≤ 1 - y by linarith)
      linarith
    · intro h; linarith
  · rw [kStrX_of_pos hy, div_lt_one (by positivity)]
    constructor <;> intro _ <;> linarith

/-- **The cone of `p₀` read through `Ξ₋₁`**: `Ξ₋₁(u)` lies in the open future (past) cone iff `u`
is future (past) time-like. -/
theorem kStraight_mem_openCone_iff (b : Bool) (u : 𝕄) :
    kStraight (-1) u ∈ openCone b ↔ HypCone b u := by
  have hM := kStrM_pos ((-1) * Causal.Flat.minkQ u)
  simp only [openCone, kStraight, mem_setOf_eq, Prod.smul_fst, smul_eq_mul]
  rw [kStrX_lt_one_iff]
  have hX := neg_one_lt_kStrX ((-1) * Causal.Flat.minkQ u)
  cases b
  · simp only [tSign, Bool.false_eq_true, if_false, HypCone, Causal.Flat.IsFutureTimelike,
      Prod.fst_neg]
    have hQ : Causal.Flat.minkQ (-u) = Causal.Flat.minkQ u := by
      rw [show -u = (-1 : ℝ) • u by simp, Causal.Flat.minkQ_smul]; ring
    rw [hQ]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨by nlinarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hX, by linarith, by nlinarith⟩
  · simp only [tSign, if_true, HypCone, Causal.Flat.IsFutureTimelike]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨by nlinarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hX, by linarith, by positivity⟩

theorem mem_suspCone_mk_iff {S : Type*} {H : Set S} {x : S} {r : ℝ≥0} (hr : 0 < r) :
    Susp.mk (x, r) ∈ suspCone H ↔ x ∈ H := by
  constructor
  · rintro ⟨q, ⟨hq, hq'⟩, he⟩
    have := Susp.eq_of_mk_eq_of_pos he hq'
    rw [this] at hq
    exact hq
  · intro hx
    exact ⟨(x, r), ⟨hx, hr⟩, rfl⟩

theorem notMem_suspCone_of_mem_O {S : Type*} {H : Set S} {y : Susp S}
    (hy : y ∈ (Susp.O : Set (Susp S))) : y ∉ suspCone H := by
  rintro ⟨q, ⟨-, hq⟩, rfl⟩
  exact (ne_of_gt hq) hy

/-- **The open local future (past) of the vertex is `e(ℍ^±(𝔢(L)))`.** -/
theorem isFut_iff (b : Bool) (y : Susp (BiSusp L)) :
    Δ.IsFut b y ↔ y ∈ suspCone (Δ.hypPart b) := by
  haveI : Nonempty L := C.nonempty
  by_cases hs : y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing
  · have hF : Δ.IsFut b y ↔ C.lineVal (-1) y ∈ openCone b :=
      ⟨fun h => IsFut.dev Δ h (Or.inr ⟨hs, rfl⟩), fun h => Or.inr ⟨hs, h⟩⟩
    rw [hF]
    rcases hs with hO | ⟨⟨x, r⟩, ⟨hx, -⟩, rfl⟩
    · rw [GammaLinkCircle.lineVal, pageA_of_mem_O hO, zero_smul, kStraight_zero]
      simp only [notMem_suspCone_of_mem_O hO, iff_false]
      simp [openCone, kBase]
    · rcases eq_zero_or_pos r with hr | hr
      · have hO : Susp.mk (x, r) ∈ (Susp.O : Set (Susp (BiSusp L))) := hr
        rw [GammaLinkCircle.lineVal, pageA_of_mem_O hO, zero_smul, kStraight_zero]
        simp only [notMem_suspCone_of_mem_O hO, iff_false]
        simp [openCone, kBase]
      · rw [mem_suspCone_mk_iff hr, GammaLinkCircle.lineVal, kStraight_mem_openCone_iff]
        change x ∈ BiSusp.poles L at hx
        rw [BiSusp.poles_eq] at hx
        rcases hx with rfl | rfl
        · rw [Δ.north_mem_hypPart_iff, mem_piece_hypPiece_iff]
          have : pageA (Susp.mk (BiSusp.north L, r)) = r := by
            unfold BiSusp.north; rw [pageA_mk]; simp
          rw [this, hypCone_smul (NNReal.coe_pos.2 hr)]
        · rw [Δ.south_mem_hypPart_iff, mem_piece_hypPiece_iff, coe_neg_sphere]
          have : pageA (Susp.mk (BiSusp.south L, r)) = -r := by
            unfold BiSusp.south; rw [pageA_mk]; simp
          rw [this, show (-(r : ℝ)) • (C.pt : 𝕄) = (r : ℝ) • (-(C.pt : 𝕄)) by simp,
            hypCone_smul (NNReal.coe_pos.2 hr)]
  · obtain ⟨e, he, hye⟩ := (Δ.liftedSusp.kSuspStructure (-1)).exists_chart hs
    have key : ∀ e ∈ (Δ.liftedSusp.kSuspStructure (-1)).atlas, y ∈ e.source →
        ((e y : KAmb 2) ∈ openCone b ↔ y ∈ suspCone (Δ.hypPart b)) := fun e he hye => by
      obtain ⟨a, ha, rfl⟩ := he
      have hye' := hye
      rw [LiftedChart.kConeChart_source] at hye'
      obtain ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩ := hye'
      rw [LiftedChart.kConeChart_mk, kStraight_mem_openCone_iff, mem_suspCone_mk_iff hr,
        hypCone_smul (NNReal.coe_pos.2 hr)]
      have hχ : a.chart ∈ Δ.suspAtlas := by
        rw [← Δ.chart_image_liftedAtlas]; exact ⟨a, ha, rfl⟩
      rw [Δ.mem_hypPart_iff_chart hχ hx b, mem_piece_hypPiece_iff, a.lift_eq x hx,
        hypCone_smul (norm_pos_iff.2 (a.lift_ne x hx))]
    constructor
    · intro h
      exact (key e he hye).1 (IsFut.dev Δ h (Or.inl ⟨hs, e, he, hye, rfl⟩))
    · intro h
      exact Or.inl ⟨hs, fun e' he' hye' => (key e' he' hye').2 h⟩

theorem isFut_of_chart {b : Bool} {y : Susp (BiSusp L)}
    {e : OpenPartialHomeomorph (Susp (BiSusp L)) (kModel (-1) 2)}
    (he : e ∈ (Δ.liftedSusp.kSuspStructure (-1)).atlas) (hy : y ∈ e.source)
    (h : (e y : KAmb 2) ∈ openCone b) : Δ.IsFut b y := by
  refine Or.inl ⟨Δ.notMem_sing_of_mem_source he hy, fun e' he' hy' => ?_⟩
  obtain ⟨A, hA⟩ := Δ.exists_kLin_of_mem_atlas he he' hy hy'
  rw [hA]
  exact (kLin_mem_openCone_iff A (e y).2).2 h

/-- **The step of the barrier argument**: a point of a time-like curve in the closure of the open
local future (past) of the vertex, reached from it along the curve, lies in it. -/
theorem isFut_step {b : Bool} {γ : ℝ → Susp (BiSusp L)} (hγ : Δ.IsCurve (-1) (KLt (-1)) γ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hcl : γ s ∈ closure {y | Δ.IsFut b y})
    (hnb : ∀ ε > 0, ∃ w ∈ parWin s ε, (if b then w < s else s < w) ∧ Δ.IsFut b (γ w)) :
    Δ.IsFut b (γ s) := by
  have hsW : ∀ ε > 0, s ∈ parWin s ε := fun ε hε => ⟨⟨by linarith, by linarith⟩, hs⟩
  by_cases hsing : γ s ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing
  · obtain ⟨ε, hε, hcl'⟩ := hγ.2.2 s hs hsing
    obtain ⟨w, hw, hord, hfw⟩ := hnb ε hε
    obtain ⟨q₁, hq₁⟩ := Δ.exists_isDevVal (-1) (γ w)
    have hq : Δ.IsDevVal (-1) (γ s) (C.lineVal (-1) (γ s)) := Or.inr ⟨hsing, rfl⟩
    have hm₁ := IsDevVal.mem Δ hq₁
    have hm := IsDevVal.mem Δ hq
    refine Or.inr ⟨hsing, mem_openCone_of_barrier hm₁.1 hm.1 hm.2 (IsFut.dev Δ hfw hq₁) ?_
      (Δ.mem_closedCone_of_mem_closure hcl hq)⟩
    cases b
    · simp only [Bool.false_eq_true, if_false] at hord ⊢
      exact (hcl' s (hsW ε hε) w hw hord (Or.inl hsing) _ _ hq hq₁).kle
    · simp only [if_true] at hord ⊢
      exact (hcl' w hw s (hsW ε hε) hord (Or.inr hsing) _ _ hq₁ hq).kle
  · obtain ⟨e, he, ε, hε, hreg⟩ := hγ.2.1 s hs hsing
    obtain ⟨w, hw, hord, hfw⟩ := hnb ε hε
    have hes := (hreg s (hsW ε hε)).1
    have hew := (hreg w hw).1
    have hq₁ : Δ.IsDevVal (-1) (γ w) (e (γ w) : KAmb 2) :=
      Or.inl ⟨Δ.notMem_sing_of_mem_source he hew, e, he, hew, rfl⟩
    have hq : Δ.IsDevVal (-1) (γ s) (e (γ s) : KAmb 2) := Or.inl ⟨hsing, e, he, hes, rfl⟩
    refine Δ.isFut_of_chart he hes (mem_openCone_of_barrier (e (γ w)).2 (e (γ s)).2
      (IsDevVal.mem Δ hq).2 (IsFut.dev Δ hfw hq₁) ?_ (Δ.mem_closedCone_of_mem_closure hcl hq))
    cases b
    · simp only [Bool.false_eq_true, if_false] at hord ⊢
      exact ((hreg s (hsW ε hε)).2 w hw hord).kle
    · simp only [if_true] at hord ⊢
      exact ((hreg w hw).2 s (hsW ε hε) hord).kle

/-- **The start**: right after leaving the vertex (right before reaching it), a time-like curve
is in the open local future (past) of the vertex: the clause at the vertex. -/
theorem isFut_start {b : Bool} {γ : ℝ → Susp (BiSusp L)} (hγ : Δ.IsCurve (-1) (KLt (-1)) γ)
    {x : Susp (BiSusp L)} (hx : x ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hγx : γ (if b then 0 else 1) = x) :
    ∃ ε > 0, ∀ w ∈ parWin (if b then 0 else 1) ε, w ≠ (if b then 0 else 1) → Δ.IsFut b (γ w) := by
  set s₀ : ℝ := if b then 0 else 1
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := by
    simp only [s₀]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hsing : γ s₀ ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := hγx ▸ Δ.mem_sing_of_mem_O hx
  obtain ⟨ε, hε, hcl⟩ := hγ.2.2 s₀ hs₀ hsing
  have hs₀W : s₀ ∈ parWin s₀ ε := ⟨⟨by linarith, by linarith⟩, hs₀⟩
  have hlv : C.lineVal (-1) (γ s₀) = kBase 2 := by
    rw [hγx, GammaLinkCircle.lineVal, pageA_of_mem_O hx, zero_smul, kStraight_zero]
  have hq₀ : Δ.IsDevVal (-1) (γ s₀) (kBase 2) := Or.inr ⟨hsing, hlv.symm⟩
  refine ⟨ε, hε, fun w hw hne => Δ.isFut_of_dev fun q hq => ?_⟩
  rw [mem_openCone_iff (IsDevVal.mem Δ hq).1]
  cases b
  · simp only [Bool.false_eq_true, if_false, s₀] at hw hne hcl hq₀ hs₀W ⊢
    simp only [baseRel, Bool.false_eq_true, if_false]
    have hw1 : w < 1 := lt_of_le_of_ne hw.2.2 hne
    exact hcl w hw 1 hs₀W hw1 (Or.inr hsing) _ _ hq hq₀
  · simp only [if_true, s₀] at hw hne hcl hq₀ hs₀W ⊢
    simp only [baseRel, if_true]
    have hw0 : 0 < w := lt_of_le_of_ne hw.2.1 (Ne.symm hne)
    exact hcl 0 hs₀W w hw hw0 (Or.inl hsing) _ _ hq₀ hq

/-- **A connectedness lemma on `]0, 1]`**: a set containing `]0, ε[`, relatively open, and
containing every `s` with `]0, s[` inside it, contains `]0, 1]`. -/
theorem Ioc_subset_of_init (T : Set ℝ) (ha : ∃ ε > 0, ∀ s ∈ Ioc (0 : ℝ) 1, s < ε → s ∈ T)
    (hb : ∀ s ∈ Ioc (0 : ℝ) 1, s ∈ T → ∃ η > 0, ∀ u ∈ Ioc (0 : ℝ) 1, |u - s| < η → u ∈ T)
    (hc : ∀ s ∈ Ioc (0 : ℝ) 1, (∀ u ∈ Ioo (0 : ℝ) s, u ∈ T) → s ∈ T) : Ioc 0 1 ⊆ T := by
  intro s₀ hs₀
  by_contra hT
  obtain ⟨ε, hε, hεT⟩ := ha
  set X := {u ∈ Ioc (0 : ℝ) 1 | u ∉ T}
  have hX : X.Nonempty := ⟨s₀, hs₀, hT⟩
  have hXb : BddBelow X := ⟨0, fun u hu => hu.1.1.le⟩
  set m := sInf X
  have hmε : ε ≤ m := le_csInf hX fun u hu => by
    by_contra h; exact hu.2 (hεT u hu.1 (not_le.1 h))
  have hm1 : m ≤ s₀ := csInf_le hXb ⟨hs₀, hT⟩
  have hmI : m ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, hm1.trans hs₀.2⟩
  have hmT : m ∈ T := hc m hmI fun u hu => by
    by_contra h
    have := csInf_le hXb ⟨⟨hu.1, hu.2.le.trans hmI.2⟩, h⟩
    linarith [hu.2]
  obtain ⟨η, hη, hηT⟩ := hb m hmI hmT
  have : m + η ≤ m := le_csInf hX fun u hu => by
    have hmu : m ≤ u := csInf_le hXb hu
    by_contra h
    exact hu.2 (hηT u hu.1 (by rw [abs_of_nonneg (by linarith)]; linarith))
  linarith

theorem exists_left_pt {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∃ u, 0 < u ∧ u < s ∧ s - ε < u := by
  refine ⟨max (s / 2) (s - ε / 2), lt_max_of_lt_left (by linarith), max_lt (by linarith)
    (by linarith), lt_max_of_lt_right (by linarith)⟩

theorem eventually_icc_of_continuousOn {γ : ℝ → Susp (BiSusp L)} (hγ : ContinuousOn γ (Icc 0 1))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : Set (Susp (BiSusp L))} (ht : t ∈ 𝓝 (γ s)) :
    ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1, |u - s| < ε → γ u ∈ t := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 ((hγ s hs).preimage_mem_nhdsWithin ht)
  exact ⟨ε, hε, fun u hu hus => h ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact hus, hu⟩⟩

/-- **l.1040–1042, `⊆`: the future**: a future time-like curve from the vertex ends in
`e(ℍ⁺(𝔢(L)))`. -/
theorem chronFuture_subset {x : Susp (BiSusp L)} (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    Δ.chronFuture (-1) x ⊆ suspCone (Δ.hypPart true) := by
  rintro y ⟨γ, hγ, h0, h1⟩
  rw [← h1, ← Δ.isFut_iff]
  have key : Ioc (0 : ℝ) 1 ⊆ {s | Δ.IsFut true (γ s)} := by
    refine Ioc_subset_of_init _ ?_ ?_ ?_
    · obtain ⟨ε, hε, h⟩ := Δ.isFut_start (b := true) hγ hx (by simpa using h0)
      refine ⟨ε, hε, fun s hs hsε => h s ?_ ?_⟩
      · simp only [if_true]
        exact ⟨⟨by linarith [hs.1], by linarith⟩, hs.1.le, hs.2⟩
      · simp only [if_true]; exact hs.1.ne'
    · intro s hs h
      obtain ⟨ε, hε, hu⟩ := eventually_icc_of_continuousOn hγ.1 ⟨hs.1.le, hs.2⟩
        ((Δ.isOpen_isFut true).mem_nhds h)
      exact ⟨ε, hε, fun u hu' hus => hu u ⟨hu'.1.le, hu'.2⟩ hus⟩
    · intro s hs hT
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      refine Δ.isFut_step hγ hsI ?_ fun ε hε => ?_
      · rw [mem_closure_iff_nhds]
        intro t ht
        obtain ⟨ε, hε, hu⟩ := eventually_icc_of_continuousOn hγ.1 hsI ht
        obtain ⟨u, hu0, hus, hεu⟩ := exists_left_pt hs.1 hε
        exact ⟨γ u, hu u ⟨hu0.le, (hus.trans_le hs.2).le⟩
          (by rw [abs_of_neg (by linarith)]; linarith), hT u ⟨hu0, hus⟩⟩
      · obtain ⟨u, hu0, hus, hεu⟩ := exists_left_pt hs.1 hε
        refine ⟨u, ⟨⟨hεu, by linarith⟩, hu0.le, (hus.trans_le hs.2).le⟩, ?_, hT u ⟨hu0, hus⟩⟩
        simpa using hus
  exact key ⟨zero_lt_one, le_rfl⟩

/-- **l.1040–1042, `⊆`: the past**: a future time-like curve ending at the vertex starts in
`e(ℍ⁻(𝔢(L)))`. -/
theorem chronPast_subset {x : Susp (BiSusp L)} (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    Δ.chronPast (-1) x ⊆ suspCone (Δ.hypPart false) := by
  rintro y ⟨γ, hγ, h0, h1⟩
  rw [← h0, ← Δ.isFut_iff]
  have key : Ioc (0 : ℝ) 1 ⊆ {s | Δ.IsFut false (γ (1 - s))} := by
    refine Ioc_subset_of_init _ ?_ ?_ ?_
    · obtain ⟨ε, hε, h⟩ := Δ.isFut_start (b := false) hγ hx (by simpa using h1)
      refine ⟨ε, hε, fun s hs hsε => h (1 - s) ?_ ?_⟩
      · simp only [Bool.false_eq_true, if_false]
        exact ⟨⟨by linarith, by linarith [hs.1]⟩, by linarith [hs.2], by linarith [hs.1]⟩
      · simp only [Bool.false_eq_true, if_false]; linarith [hs.1]
    · intro s hs h
      obtain ⟨ε, hε, hu⟩ := eventually_icc_of_continuousOn hγ.1
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ ((Δ.isOpen_isFut false).mem_nhds h)
      refine ⟨ε, hε, fun u hu' hus => hu (1 - u) ⟨by linarith [hu'.2], by linarith [hu'.1]⟩ ?_⟩
      rw [show 1 - u - (1 - s) = -(u - s) by ring, abs_neg]; exact hus
    · intro s hs hT
      have hsI : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      refine Δ.isFut_step hγ hsI ?_ fun ε hε => ?_
      · rw [mem_closure_iff_nhds]
        intro t ht
        obtain ⟨ε, hε, hu⟩ := eventually_icc_of_continuousOn hγ.1 hsI ht
        obtain ⟨u, hu0, hus, hεu⟩ := exists_left_pt hs.1 hε
        refine ⟨γ (1 - u), hu (1 - u) ⟨by linarith [hs.2], by linarith⟩ ?_, hT u ⟨hu0, hus⟩⟩
        rw [show 1 - u - (1 - s) = s - u by ring, abs_of_pos (by linarith)]; linarith
      · obtain ⟨u, hu0, hus, hεu⟩ := exists_left_pt hs.1 hε
        refine ⟨1 - u, ⟨⟨by linarith, by linarith⟩, by linarith [hs.2], by linarith⟩, ?_,
          hT u ⟨hu0, hus⟩⟩
        simp only [Bool.false_eq_true, if_false]; linarith
  have := key ⟨zero_lt_one, le_rfl⟩
  simpa using this

/-- The radial parameter of the radial curve to `[σ, r]` (future, from the vertex) or from it
(past, to the vertex). -/
def radPar (b : Bool) (r s : ℝ) : ℝ := if b then s * r else (1 - s) * r

theorem continuous_radPar (b : Bool) (r : ℝ) : Continuous (radPar b r) := by
  unfold radPar; cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

/-- **Radial chronology**: along `s ↦ Ξ₋₁(radPar s · w)`, `w ∈ ℍ^±`, the curve is chronological. -/
theorem klt_radial {b : Bool} {w : 𝕄} (hw : HypCone b w) {r : ℝ} (hr : 0 < r) {s₁ s₂ : ℝ}
    (h1 : s₁ ∈ Icc (0 : ℝ) 1) (h2 : s₂ ∈ Icc (0 : ℝ) 1) (h12 : s₁ < s₂) :
    KLt (-1) (kStraight (-1) (radPar b r s₁ • w)) (kStraight (-1) (radPar b r s₂ • w)) := by
  cases b
  · simp only [radPar, Bool.false_eq_true, if_false]
    have e : ∀ s : ℝ, ((1 - s) * r) • w = (-((1 - s) * r)) • (-w) := fun s => by
      rw [neg_smul, smul_neg, neg_neg]
    rw [e, e]
    refine klt_kStraight_smul hw (by nlinarith) ?_
    have : 0 ≤ (1 - s₁) * r := mul_nonneg (by linarith [h1.2]) hr.le
    have : 0 ≤ (1 - s₂) * r := mul_nonneg (by linarith [h2.2]) hr.le
    nlinarith
  · simp only [radPar, if_true]
    refine klt_kStraight_smul hw (by nlinarith) ?_
    have : 0 ≤ s₁ * r := mul_nonneg h1.1 hr.le
    have : 0 ≤ s₂ * r := mul_nonneg h2.1 hr.le
    nlinarith

theorem radPar_nonneg (b : Bool) {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ radPar b r s := by
  unfold radPar; cases b <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact mul_nonneg (by linarith [hs.2]) hr.le
  · exact mul_nonneg hs.1 hr.le

theorem radPar_injective (b : Bool) {r : ℝ} (hr : 0 < r) : Function.Injective (radPar b r) := by
  intro s s' h
  unfold radPar at h; cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at h
  · have := mul_right_cancel₀ hr.ne' h; linarith
  · exact mul_right_cancel₀ hr.ne' h

theorem hypCone_lift_iff {a : LiftedChart (BiSusp L)} (ha : a ∈ Δ.liftedAtlas) {x : BiSusp L}
    (hx : x ∈ a.chart.source) (b : Bool) : HypCone b (a.lift x) ↔ x ∈ Δ.hypPart b := by
  have hχ : a.chart ∈ Δ.suspAtlas := by
    rw [← Δ.chart_image_liftedAtlas]; exact ⟨a, ha, rfl⟩
  rw [Δ.mem_hypPart_iff_chart hχ hx b, mem_piece_hypPiece_iff, a.lift_eq x hx,
    hypCone_smul (norm_pos_iff.2 (a.lift_ne x hx))]

theorem devVal_of_mem_O {κ : ℝ} {y : Susp (BiSusp L)} (hy : y ∈ (Susp.O : Set (Susp (BiSusp L))))
    {q : KAmb 2} (h : Δ.IsDevVal κ y q) : q = kBase 2 := by
  rcases h with ⟨hs, -⟩ | ⟨-, rfl⟩
  · exact absurd (Δ.mem_sing_of_mem_O hy) hs
  · rw [GammaLinkCircle.lineVal, pageA_of_mem_O hy, zero_smul, kStraight_zero]

/-- The developed values along the ray over a regular point of `ℍ^±(𝔢(L))`. -/
theorem devVal_ray_reg {κ : ℝ} {x : BiSusp L} (hxp : x ∉ BiSusp.poles L) {b : Bool}
    (hx : x ∈ Δ.hypPart b) {t : ℝ} (ht : 0 < t) {q : KAmb 2}
    (h : Δ.IsDevVal κ (Susp.mk (x, Real.toNNReal t)) q) :
    ∃ w, HypCone b w ∧ q = kStraight κ (t • w) := by
  rcases h with ⟨-, e, he, hye, rfl⟩ | ⟨hs, -⟩
  · obtain ⟨a, ha, rfl⟩ := he
    have hye' := hye
    rw [LiftedChart.kConeChart_source] at hye'
    obtain ⟨q', ⟨hq1, hq2⟩, he'⟩ := hye'
    have := Susp.eq_of_mk_eq_of_pos he' hq2
    rw [this] at hq1
    refine ⟨a.lift x, (Δ.hypCone_lift_iff ha hq1 b).2 hx, ?_⟩
    rw [LiftedChart.kConeChart_mk, Real.coe_toNNReal _ ht.le]
  · exfalso
    rcases hs with hO | ⟨q', ⟨hq', -⟩, he'⟩
    · exact (ne_of_gt (Real.toNNReal_pos.2 ht)) hO
    · have := Susp.eq_of_mk_eq_of_pos he'.symm (Real.toNNReal_pos.2 ht)
      rw [← this] at hq'
      exact hxp hq'

/-- The developed values along the singular ray over an apex in `ℍ^±(𝔢(L))`. -/
theorem devVal_ray_pole {κ : ℝ} {x : BiSusp L} (hxp : x ∈ BiSusp.poles L) {b : Bool}
    (hx : x ∈ Δ.hypPart b) :
    ∃ w, HypCone b w ∧ ∀ t : ℝ, 0 ≤ t → ∀ q, Δ.IsDevVal κ (Susp.mk (x, Real.toNNReal t)) q →
      q = kStraight κ (t • w) := by
  haveI : Nonempty L := C.nonempty
  have hsing : ∀ t : ℝ, Susp.mk (x, Real.toNNReal t) ∈ (Δ.liftedSusp.kSuspStructure κ).sing :=
    fun t => Or.inr ⟨(x, _), ⟨hxp, trivial⟩, rfl⟩
  have hdev : ∀ t q, Δ.IsDevVal κ (Susp.mk (x, Real.toNNReal t)) q →
      q = C.lineVal κ (Susp.mk (x, Real.toNNReal t)) := fun t q h => by
    rcases h with ⟨hs, -⟩ | ⟨-, rfl⟩
    · exact absurd (hsing t) hs
    · rfl
  have hxp' := hxp
  change x ∈ BiSusp.poles L at hxp'
  rw [BiSusp.poles_eq] at hxp'
  rcases hxp' with rfl | rfl
  · refine ⟨(C.pt : 𝕄), ?_, fun t ht q hq => ?_⟩
    · rw [← mem_piece_hypPiece_iff, ← Δ.north_mem_hypPart_iff]; exact hx
    · rw [hdev t q hq, GammaLinkCircle.lineVal]
      unfold BiSusp.north; rw [pageA_mk, Real.coe_toNNReal _ ht]; simp
  · refine ⟨-(C.pt : 𝕄), ?_, fun t ht q hq => ?_⟩
    · rw [← coe_neg_sphere, ← mem_piece_hypPiece_iff, ← Δ.south_mem_hypPart_iff]; exact hx
    · rw [hdev t q hq, GammaLinkCircle.lineVal]
      unfold BiSusp.south; rw [pageA_mk, Real.coe_toNNReal _ ht]; simp

/-- **l.1040–1042, `⊇`**: every point of `e(ℍ⁺(𝔢(L)))` (resp. `e(ℍ⁻)`) is reached from (resp.
reaches) the vertex along the radial time-like curve, which runs along the singular line when the
point is on it (a time-like line). -/
theorem suspCone_subset_radial {x₀ : Susp (BiSusp L)} (hx₀ : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (b : Bool) {y : Susp (BiSusp L)} (hy : y ∈ suspCone (Δ.hypPart b)) :
    ∃ γ, Δ.IsCurve (-1) (KLt (-1)) γ ∧ γ (if b then 0 else 1) = x₀ ∧
      γ (if b then 1 else 0) = y ∧ ∀ s ∈ Icc (0 : ℝ) 1, (γ s).r ≤ y.r := by
  obtain ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩ := hy
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  set γ : ℝ → Susp (BiSusp L) := fun s => Susp.mk (x, Real.toNNReal (radPar b (r : ℝ) s))
  have hγc : Continuous γ := Susp.continuous_mk.comp (continuous_const.prodMk
    (continuous_real_toNNReal.comp (continuous_radPar b _)))
  have hstart : radPar b (r : ℝ) (if b then 0 else 1) = 0 := by
    cases b <;> simp [radPar]
  have hend : radPar b (r : ℝ) (if b then 1 else 0) = r := by
    cases b <;> simp [radPar]
  have hO : ∀ s, radPar b (r : ℝ) s = 0 → γ s ∈ (Susp.O : Set (Susp (BiSusp L))) := fun s h => by
    show Real.toNNReal _ = 0; rw [h, Real.toNNReal_zero]
  refine ⟨γ, ⟨hγc.continuousOn, ?_, ?_⟩, Susp.eq_of_mem_O (hO _ hstart) hx₀, ?_, ?_⟩
  · -- the regular clause: one chart along the ray
    intro s hs hsing
    have hxp : x ∉ BiSusp.poles L := fun h => hsing (Or.inr ⟨(x, _), ⟨h, trivial⟩, rfl⟩)
    have hpos : 0 < radPar b (r : ℝ) s := by
      rcases (radPar_nonneg b hr' hs).lt_or_eq with h | h
      · exact h
      · exact absurd (Δ.mem_sing_of_mem_O (hO s h.symm)) hsing
    obtain ⟨_, ⟨a, ha, rfl⟩, hxa⟩ := mem_support.1
      (show x ∈ support (LiftedChart.chart '' Δ.liftedSusp.atlas) by
        rw [Δ.liftedSusp.support_eq]; exact hxp)
    refine ⟨a.kConeChart (-1), ⟨a, ha, rfl⟩, radPar b (r : ℝ) s / r, div_pos hpos hr',
      fun s₁ hs₁ => ?_⟩
    have hpos₁ : 0 < radPar b (r : ℝ) s₁ := by
      have hw := hs₁.1
      rw [mem_Ioo] at hw
      unfold radPar at hpos hw ⊢
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hpos hw ⊢ <;>
        rw [mul_div_cancel_right₀ _ hr'.ne'] at hw
      · exact mul_pos (by linarith [hw.2]) hr'
      · exact mul_pos (by linarith [hw.1]) hr'
    have hsrc : ∀ s', 0 < radPar b (r : ℝ) s' → γ s' ∈ (a.kConeChart (-1)).source := fun s' h => by
      rw [LiftedChart.kConeChart_source]
      exact ⟨(x, Real.toNNReal (radPar b (r : ℝ) s')), ⟨hxa, Real.toNNReal_pos.2 h⟩, rfl⟩
    refine ⟨hsrc s₁ hpos₁, fun s₂ hs₂ h12 => ?_⟩
    have hval : ∀ s', 0 ≤ radPar b (r : ℝ) s' → ((a.kConeChart (-1)) (γ s') : KAmb 2) =
        kStraight (-1) (radPar b (r : ℝ) s' • a.lift x) := fun s' h => by
      show ((a.kConeChart (-1)) (Susp.mk (x, _)) : KAmb 2) = _
      rw [LiftedChart.kConeChart_mk, Real.coe_toNNReal _ h]
    rw [hval s₁ (radPar_nonneg b hr' hs₁.2), hval s₂ (radPar_nonneg b hr' hs₂.2)]
    exact klt_radial ((Δ.hypCone_lift_iff ha hxa b).2 hx) hr' hs₁.2 hs₂.2 h12
  · -- the line clause
    intro s hs hsing
    refine ⟨1, one_pos, fun s₁ hs₁ s₂ hs₂ h12 hone q₁ q₂ hq₁ hq₂ => ?_⟩
    by_cases hxp : x ∈ BiSusp.poles L
    · obtain ⟨w, hw, hdev⟩ := Δ.devVal_ray_pole (κ := -1) hxp hx
      rw [hdev _ (radPar_nonneg b hr' hs₁.2) q₁ hq₁, hdev _ (radPar_nonneg b hr' hs₂.2) q₂ hq₂]
      exact klt_radial hw hr' hs₁.2 hs₂.2 h12
    · -- off the apices, the only singular parameter is the vertex
      have hz : ∀ s' ∈ Icc (0 : ℝ) 1, γ s' ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing →
          radPar b (r : ℝ) s' = 0 := fun s' hs' h => by
        have hr0 : Real.toNNReal (radPar b (r : ℝ) s') = 0 := by
          rcases h with h | ⟨q', ⟨hq', -⟩, he'⟩
          · exact h
          · rcases eq_zero_or_pos q'.2 with h0 | h0
            · have := congrArg Susp.r he'
              simp only [Susp.r_mk, γ] at this
              rw [← this]; exact h0
            · exfalso
              have := Susp.eq_of_mk_eq_of_pos he' h0
              rw [this] at hq'
              exact hxp hq'
        exact le_antisymm (Real.toNNReal_eq_zero.1 hr0) (radPar_nonneg b hr' hs')
      have hdv : ∀ s' ∈ Icc (0 : ℝ) 1, ∀ q, Δ.IsDevVal (-1) (γ s') q →
          (radPar b (r : ℝ) s' = 0 → q = kBase 2) ∧
          (0 < radPar b (r : ℝ) s' → ∃ w, HypCone b w ∧
            q = kStraight (-1) (radPar b (r : ℝ) s' • w)) := fun s' hs' q hq =>
        ⟨fun h0 => Δ.devVal_of_mem_O (hO s' h0) hq,
          fun hp => Δ.devVal_ray_reg hxp hx hp hq⟩
      have hne : radPar b (r : ℝ) s₁ ≠ radPar b (r : ℝ) s₂ := fun h =>
        h12.ne (radPar_injective b hr' h)
      have hb0 : ∀ w : 𝕄, kBase 2 = kStraight (-1) ((0 : ℝ) • w) := fun w => by
        rw [zero_smul, kStraight_zero]
      rcases hone with h1 | h2
      · have z1 := hz s₁ hs₁.2 h1
        have p2 : 0 < radPar b (r : ℝ) s₂ :=
          lt_of_le_of_ne (radPar_nonneg b hr' hs₂.2) (z1 ▸ hne)
        obtain ⟨w, hw, rfl⟩ := (hdv s₂ hs₂.2 q₂ hq₂).2 p2
        rw [(hdv s₁ hs₁.2 q₁ hq₁).1 z1, hb0 w, ← z1]
        exact klt_radial hw hr' hs₁.2 hs₂.2 h12
      · have z2 := hz s₂ hs₂.2 h2
        have p1 : 0 < radPar b (r : ℝ) s₁ :=
          lt_of_le_of_ne (radPar_nonneg b hr' hs₁.2) (fun h => hne (h.symm.trans z2.symm))
        obtain ⟨w, hw, rfl⟩ := (hdv s₁ hs₁.2 q₁ hq₁).2 p1
        rw [(hdv s₂ hs₂.2 q₂ hq₂).1 z2, hb0 w, ← z2]
        exact klt_radial hw hr' hs₁.2 hs₂.2 h12
  · show Susp.mk (x, Real.toNNReal (radPar b (r : ℝ) (if b then 1 else 0))) = _
    rw [hend, Real.toNNReal_coe]
  · intro s hs
    show Real.toNNReal (radPar b (r : ℝ) s) ≤ r
    rw [Real.toNNReal_le_iff_le_coe]
    unfold radPar
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true]
    · nlinarith [hs.1]
    · nlinarith [hs.2]

end GammaLinkCircle.DevData

namespace GammaLinkCircle.DevData

/-- **l.1040–1042 at a singular-line point** (the vertex of `e(𝔢(L))`, `κ = −1`): the local future
of the vertex is `e(ℍ⁺(𝔢(L)))`, its local past `e(ℍ⁻(𝔢(L)))`. -/
theorem chronFuture_vertex {x : Susp (BiSusp L)} (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    Δ.chronFuture (-1) x = suspCone (Δ.hypPart true) := by
  refine (Δ.chronFuture_subset hx).antisymm fun y hy => ?_
  obtain ⟨γ, hγ, h0, h1, -⟩ := Δ.suspCone_subset_radial hx true hy
  exact ⟨γ, hγ, by simpa using h0, by simpa using h1⟩

theorem chronPast_vertex {x : Susp (BiSusp L)} (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    Δ.chronPast (-1) x = suspCone (Δ.hypPart false) := by
  refine (Δ.chronPast_subset hx).antisymm fun y hy => ?_
  obtain ⟨γ, hγ, h0, h1, -⟩ := Δ.suspCone_subset_radial hx false hy
  exact ⟨γ, hγ, by simpa using h1, by simpa using h0⟩

end GammaLinkCircle.DevData

end Vertex

/-! ## 4. Counting: the components of `e(H)` are those of `H` -/

section Count

variable {S : Type*} [TopologicalSpace S]

/-- The projection `susp(Σ) ∖ {vertex} → Σ`, extended by `σ₀` at the vertex. -/
def suspProj (σ₀ : S) : Susp S → S :=
  Quotient.lift (fun q : S × ℝ≥0 => if q.2 = 0 then σ₀ else q.1) (by
    rintro x y (rfl | ⟨h1, h2⟩)
    · rfl
    · show (if x.2 = 0 then σ₀ else x.1) = if y.2 = 0 then σ₀ else y.1
      rw [if_pos h1, if_pos h2])

omit [TopologicalSpace S] in
theorem suspProj_mk (σ₀ : S) {q : S × ℝ≥0} (hq : 0 < q.2) : suspProj σ₀ (Susp.mk q) = q.1 := by
  show (if q.2 = 0 then σ₀ else q.1) = q.1
  rw [if_neg hq.ne']

theorem continuousOn_suspProj (σ₀ : S) :
    ContinuousOn (suspProj σ₀) {z : Susp S | 0 < z.r} := by
  intro z hz
  obtain ⟨q, rfl⟩ := Susp.mk_surjective z
  refine ContinuousAt.continuousWithinAt ?_
  unfold ContinuousAt
  rw [Susp.nhds_mk_of_pos hz, tendsto_map'_iff]
  rw [suspProj_mk σ₀ hz]
  refine Tendsto.congr' ?_ (continuous_fst.tendsto q)
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz] with q' hq'
  exact (suspProj_mk σ₀ hq').symm

/-- **`e(H)` has the components of `H`**: the cone over `H` is `H × ]0, ∞[`, and `]0, ∞[` is
connected. -/
theorem nonempty_connectedComponents_suspCone_equiv [Nonempty S] (H : Set S) :
    Nonempty (ConnectedComponents (suspCone H) ≃ ConnectedComponents H) := by
  set σ₀ : S := Classical.arbitrary S
  have hpos : ∀ z ∈ suspCone H, 0 < z.r := by
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩; exact hq
  have hmemH : ∀ z : suspCone H, suspProj σ₀ z.1 ∈ H := by
    rintro ⟨_, ⟨q, ⟨hq1, hq2⟩, rfl⟩⟩
    show suspProj σ₀ (Susp.mk q) ∈ H
    rw [suspProj_mk σ₀ hq2]; exact hq1
  set g : suspCone H → H := fun z => ⟨suspProj σ₀ z.1, hmemH z⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    exact (continuousOn_suspProj σ₀).comp_continuous continuous_subtype_val
      fun z => hpos z.1 z.2
  have hmk : ∀ (x : H) (r : ℝ≥0), 0 < r → Susp.mk ((x : S), r) ∈ suspCone H := fun x r hr =>
    ⟨((x : S), r), ⟨x.2, hr⟩, rfl⟩
  set h : H → suspCone H := fun x => ⟨Susp.mk ((x : S), 1), hmk x 1 one_pos⟩
  have hh : Continuous h := by
    refine Continuous.subtype_mk ?_ _
    exact Susp.continuous_mk.comp (continuous_subtype_val.prodMk continuous_const)
  have hgh : ∀ x, g (h x) = x := fun x => by
    apply Subtype.ext
    show suspProj σ₀ (Susp.mk ((x : S), 1)) = x
    rw [suspProj_mk σ₀ one_pos]
  have hhg : ∀ z : suspCone H, (ConnectedComponents.mk (h (g z)) : ConnectedComponents _) =
      ConnectedComponents.mk z := fun z => by
    obtain ⟨_, ⟨q, ⟨hq1, hq2⟩, rfl⟩⟩ := z
    rw [ConnectedComponents.coe_eq_coe']
    -- the ray `r ↦ [q.1, r]`, `r > 0`, is connected
    set ray : Ioi (0 : ℝ≥0) → suspCone H := fun r => ⟨Susp.mk (q.1, r.1), hmk ⟨q.1, hq1⟩ r.1 r.2⟩
    have hray : Continuous ray := by
      refine Continuous.subtype_mk ?_ _
      exact Susp.continuous_mk.comp (continuous_const.prodMk continuous_subtype_val)
    have hconn : IsPreconnected (range ray) := by
      haveI : PreconnectedSpace (Ioi (0 : ℝ≥0)) :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioi
      exact isPreconnected_range hray
    have h1 : h (g ⟨Susp.mk q, ⟨q, ⟨hq1, hq2⟩, rfl⟩⟩) ∈ range ray := by
      refine ⟨⟨1, Set.mem_Ioi.2 one_pos⟩, Subtype.ext ?_⟩
      show Susp.mk (q.1, 1) = Susp.mk (suspProj σ₀ (Susp.mk q), 1)
      rw [suspProj_mk σ₀ hq2]
    have h2 : (⟨Susp.mk q, ⟨q, ⟨hq1, hq2⟩, rfl⟩⟩ : suspCone H) ∈ range ray :=
      ⟨⟨q.2, hq2⟩, rfl⟩
    exact hconn.subset_connectedComponent h2 h1
  refine ⟨⟨hg.connectedComponentsMap, hh.connectedComponentsMap, fun c => ?_, fun c => ?_⟩⟩
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk]
    exact hhg z
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, hgh]

omit [TopologicalSpace S] in
theorem suspCone_empty : suspCone (∅ : Set S) = ∅ := by
  simp [suspCone]

theorem isConnected_suspCone {H : Set S} (hH : IsConnected H) : IsConnected (suspCone H) := by
  have : IsConnected (H ×ˢ Ioi (0 : ℝ≥0)) :=
    hH.prod ⟨⟨1, Set.mem_Ioi.2 one_pos⟩, isPreconnected_Ioi⟩
  exact this.image _ Susp.continuous_mk.continuousOn

end Count

/-! ## 5. `bbsprop:classising`, the causal clauses, in the spacetime -/

section Assembly

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- **The counts in the spacetime** (l.1043–1059): at the vertex `x` of `e(𝔢(L))`, `κ = −1`, the
local future `I⁺(x)` has `t.futureCount` components and the local past `I⁻(x)` `t.pastCount`, `t`
the type of `L`. -/
theorem chron_count {t : LinkType} (ht : C.HasType t) {x : Susp (BiSusp L)}
    (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    Nonempty (ConnectedComponents (Δ.chronFuture (-1) x) ≃ Fin t.futureCount) ∧
      Nonempty (ConnectedComponents (Δ.chronPast (-1) x) ≃ Fin t.pastCount) := by
  haveI : Nonempty L := C.nonempty
  haveI : Nonempty (BiSusp L) := ⟨BiSusp.north L⟩
  obtain ⟨⟨eF⟩, ⟨eP⟩⟩ := Δ.hypPart_count ht
  rw [Δ.chronFuture_vertex hx, Δ.chronPast_vertex hx]
  obtain ⟨cF⟩ := nonempty_connectedComponents_suspCone_equiv (Δ.hypPart true)
  obtain ⟨cP⟩ := nonempty_connectedComponents_suspCone_equiv (Δ.hypPart false)
  exact ⟨⟨cF.trans eF⟩, ⟨cP.trans eP⟩⟩

/-- **`bbsprop:classising`, the causal clauses, at a point of a singular line of an AdS spacetime**
(the vertex of `e(𝔢(L))`, `κ = −1`; l.537–545 and l.1040–1059), for the causality of § 3.6
(`GX.GammaLinkCircle.DevData.chronFuture`, `…chronPast`):
* time-like lines: `I⁺(x)`, `I⁻(x)` nonempty and connected;
* space-like or light-like lines of degree `2`: the same;
* future BTZ-like lines, extreme or not: no future, a connected past;
* past BTZ-like lines, extreme or not: no past, a connected future;
* Misner lines: no future and no past;
* degree `k ≥ 4` (and trivial holonomy `δᵏ`): `k/2` components each, so a non-connected future. -/
theorem bbsprop_classising_spacetime {t : LinkType} (ht : C.HasType t) {x : Susp (BiSusp L)}
    (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    (t.toLine = .timelike →
      IsConnected (Δ.chronFuture (-1) x) ∧ IsConnected (Δ.chronPast (-1) x)) ∧
    (t.toLine = .spacelike 2 ∨ t.toLine = .lightlike 2 →
      IsConnected (Δ.chronFuture (-1) x) ∧ IsConnected (Δ.chronPast (-1) x)) ∧
    (t.toLine = .btzFuture ∨ t.toLine = .extremeBTZ true →
      Δ.chronFuture (-1) x = ∅ ∧ IsConnected (Δ.chronPast (-1) x)) ∧
    (t.toLine = .btzPast ∨ t.toLine = .extremeBTZ false →
      Δ.chronPast (-1) x = ∅ ∧ IsConnected (Δ.chronFuture (-1) x)) ∧
    (t.toLine = .misner → Δ.chronFuture (-1) x = ∅ ∧ Δ.chronPast (-1) x = ∅) ∧
    (∀ k : ℤ, 4 ≤ k →
      (t.toLine = .spacelike k ∨ t.toLine = .lightlike k ∨ t.toLine = .trivialHolonomy k) →
      Nonempty (ConnectedComponents (Δ.chronFuture (-1) x) ≃ Fin (k / 2).toNat) ∧
      Nonempty (ConnectedComponents (Δ.chronPast (-1) x) ≃ Fin (k / 2).toNat) ∧
      ¬ IsPreconnected (Δ.chronFuture (-1) x) ∧ ¬ IsPreconnected (Δ.chronPast (-1) x)) := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Δ.bbsprop_classising_futpast ht
  obtain ⟨hF, hP⟩ := Δ.chron_count ht hx
  simp only [LinkType.futureCount, LinkType.pastCount] at hF hP
  rw [Δ.chronFuture_vertex hx] at hF
  rw [Δ.chronPast_vertex hx] at hP
  rw [Δ.chronFuture_vertex hx, Δ.chronPast_vertex hx]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun k hk h => ?_⟩
  · exact ⟨isConnected_suspCone (h1 h).1, isConnected_suspCone (h1 h).2⟩
  · exact ⟨isConnected_suspCone (h2 h).1, isConnected_suspCone (h2 h).2⟩
  · rw [(h3 h).1, suspCone_empty]; exact ⟨rfl, isConnected_suspCone (h3 h).2⟩
  · rw [(h4 h).1, suspCone_empty]; exact ⟨rfl, isConnected_suspCone (h4 h).2⟩
  · rw [(h5 h).1, (h5 h).2, suspCone_empty]; exact ⟨rfl, rfl⟩
  · have h2k : 2 ≤ (k / 2).toNat := by omega
    rcases h with h | h | h <;> rw [h] at hF hP <;>
      exact ⟨hF, hP, not_isPreconnected_of_equiv_fin h2k hF, not_isPreconnected_of_equiv_fin h2k hP⟩

end GammaLinkCircle.DevData

/-- **Instance: a space-like singular line of degree `4`** (at any `p ∈ dS²`, positive): at the
vertex of `e(𝔢(L))`, `κ = −1`, the local future and the local past have exactly two components
each (l.1053–1055). -/
theorem exists_spacelike_four_spacetime :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.spacelike true 4) ∧ ∀ x ∈ (Susp.O : Set (Susp (BiSusp L))),
        Nonempty (ConnectedComponents (Δ.chronFuture (-1) x) ≃ Fin 2) ∧
        Nonempty (ConnectedComponents (Δ.chronPast (-1) x) ≃ Fin 2) ∧
        ¬ IsPreconnected (Δ.chronFuture (-1) x) ∧ ¬ IsPreconnected (Δ.chronPast (-1) x) := by
  obtain ⟨L, _, C, Δ, hC, -⟩ := exists_spacelike_four_futpast
  refine ⟨L, inferInstance, C, Δ, hC, fun x hx => ?_⟩
  obtain ⟨-, -, -, -, -, h⟩ := Δ.bbsprop_classising_spacetime hC hx
  exact h 4 le_rfl (Or.inl rfl)

/-- **Instance: a Misner singular line** (at any `p ∈ dS²`): at the vertex, no future and no past
(l.1059). -/
theorem exists_misner_spacetime :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType .misner ∧ ∀ x ∈ (Susp.O : Set (Susp (BiSusp L))),
        Δ.chronFuture (-1) x = ∅ ∧ Δ.chronPast (-1) x = ∅ := by
  obtain ⟨L, _, C, Δ, hC, -⟩ := exists_misner_futpast
  refine ⟨L, inferInstance, C, Δ, hC, fun x hx => ?_⟩
  obtain ⟨-, -, -, -, h, -⟩ := Δ.bbsprop_classising_spacetime hC hx
  exact h rfl

end Assembly

/-! ## 6. The model's curves in a singular κ-spacetime -/

section Transport

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]
variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- A relation on `X_κ` invariant under `G_κ` (`KLe κ`, `KLt κ`). -/
def IsKInvariant (κ : ℝ) (R : KAmb 2 → KAmb 2 → Prop) : Prop :=
  ∀ (g : kGroup κ 2) (a b : KAmb 2), a ∈ kModel κ 2 →
    (R ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) a) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) b) ↔ R a b)

theorem isKInvariant_kle (κ : ℝ) : IsKInvariant κ (KLe κ) := fun g _ b ha => kle_smul_iff g ha b

theorem isKInvariant_klt (κ : ℝ) : IsKInvariant κ (KLt κ) := fun g _ b ha => klt_smul_iff g ha b

/-- **A curve of a local model, carried into a singular κ-spacetime by an isomorphism `φ`**
onto an open subset of `e(𝔢(L))`, is a curve of the spacetime. -/
theorem SingularChartStructure.isCurve_of_model {A : SingularKStructure κ M} {Δ : C.DevData}
    {φ : OpenPartialHomeomorph M (Susp (BiSusp L))} (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ)
    {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) {γ : ℝ → Susp (BiSusp L)}
    (hγ : Δ.IsCurve κ R γ) (hT : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ φ.target) :
    A.IsCurve R (φ.symm ∘ γ) := by
  have hsrc : ∀ s ∈ Icc (0 : ℝ) 1, φ.symm (γ s) ∈ φ.source := fun s hs => φ.map_target (hT s hs)
  have hinv : ∀ s ∈ Icc (0 : ℝ) 1, φ (φ.symm (γ s)) = γ s := fun s hs => φ.right_inv (hT s hs)
  have hsing : ∀ s ∈ Icc (0 : ℝ) 1, (φ.symm (γ s) ∈ A.sing ↔
      γ s ∈ (Δ.liftedSusp.kSuspStructure κ).sing) := fun s hs => by
    rw [← hφ.1 _ (hsrc s hs), hinv s hs]
  have hcont : ContinuousOn (φ.symm ∘ γ) (Icc 0 1) :=
    φ.continuousOn_symm.comp hγ.1 fun s hs => hT s hs
  refine ⟨hcont, fun s hs hreg => ?_, fun s hs hline => ?_⟩
  · have hreg' : γ s ∉ (Δ.liftedSusp.kSuspStructure κ).sing := fun h => hreg ((hsing s hs).2 h)
    obtain ⟨e', he', ε, hε, hw⟩ := hγ.2.1 s hs hreg'
    obtain ⟨e, he, hxe⟩ := A.exists_chart hreg
    have hxe' : φ (φ.symm (γ s)) ∈ e'.source := by
      rw [hinv s hs]; exact (hw s ⟨⟨by linarith, by linarith⟩, hs⟩).1
    obtain ⟨g, hg⟩ := hφ.2 _ (hsrc s hs) hreg e he hxe e' he' hxe'
    obtain ⟨ε₂, hε₂, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((hcont s hs).preimage_mem_nhdsWithin (inter_mem hg (e.open_source.mem_nhds hxe)))
    refine ⟨e, he, min ε ε₂, lt_min hε hε₂, fun s₁ hs₁ => ?_⟩
    have hW : ∀ u ∈ parWin s (min ε ε₂), u ∈ parWin s ε ∧ (e' (φ (φ.symm (γ u))) =
        g • e (φ.symm (γ u)) ∧ φ.symm (γ u) ∈ e.source) := fun u hu => by
      refine ⟨⟨⟨by linarith [hu.1.1, min_le_left ε ε₂], by linarith [hu.1.2, min_le_left ε ε₂]⟩,
        hu.2⟩, hball ⟨?_, hu.2⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1.1, min_le_right ε ε₂], by linarith [hu.1.2, min_le_right ε ε₂]⟩
    refine ⟨(hW s₁ hs₁).2.2, fun s₂ hs₂ h12 => ?_⟩
    have h := (hw s₁ (hW s₁ hs₁).1).2 s₂ (hW s₂ hs₂).1 h12
    rw [← hinv s₁ hs₁.2, ← hinv s₂ hs₂.2, (hW s₁ hs₁).2.1, (hW s₂ hs₂).2.1] at h
    exact (hR g _ _ (e (φ.symm (γ s₁))).2).1 h
  · have hs' : γ s ∈ (Δ.liftedSusp.kSuspStructure κ).sing := (hsing s hs).1 hline.1
    obtain ⟨ε, hε, hw⟩ := hγ.2.2 s hs hs'
    refine ⟨L, inferInstance, C, Δ, φ, hφ, ε, hε, fun s₁ hs₁ => hsrc s₁ hs₁.2,
      fun s₁ hs₁ s₂ hs₂ h12 hor q₁ q₂ hq₁ hq₂ => ?_⟩
    simp only [Function.comp_apply, hinv s₁ hs₁.2, hinv s₂ hs₂.2] at hq₁ hq₂
    refine hw s₁ hs₁ s₂ hs₂ h12 ?_ q₁ q₂ hq₁ hq₂
    simp only [Function.comp_apply] at hor
    rcases hor with h | h
    · exact Or.inl ((hsing s₁ hs₁.2).1 h)
    · exact Or.inr ((hsing s₂ hs₂.2).1 h)

/-- **The curves of `e(𝔢(L))` are curves of `e(𝔢(L))` as a singular κ-spacetime** (the identity
is a local model). -/
theorem GammaLinkCircle.DevData.chronFuture_subset_structure (Δ : C.DevData) (x : Susp (BiSusp L)) :
    Δ.chronFuture κ x ⊆ (Δ.liftedSusp.kSuspStructure κ).chronFuture x := by
  rintro y ⟨γ, hγ, h0, h1⟩
  refine ⟨γ, ?_, h0, h1⟩
  have := (Δ.liftedSusp.kSuspStructure κ).isCurve_of_model
    ((Δ.liftedSusp.kSuspStructure κ).isIso_refl) (isKInvariant_klt κ) hγ (fun _ _ => trivial)
  exact this

theorem GammaLinkCircle.DevData.chronPast_subset_structure (Δ : C.DevData) (x : Susp (BiSusp L)) :
    Δ.chronPast κ x ⊆ (Δ.liftedSusp.kSuspStructure κ).chronPast x := by
  rintro y ⟨γ, hγ, h0, h1⟩
  refine ⟨γ, ?_, h0, h1⟩
  have := (Δ.liftedSusp.kSuspStructure κ).isCurve_of_model
    ((Δ.liftedSusp.kSuspStructure κ).isIso_refl) (isKInvariant_klt κ) hγ (fun _ _ => trivial)
  exact this

/-- **At a singular-line point of a singular AdS spacetime, the image of `e(ℍ^±(𝔢(L)))` near the
vertex lies in the local future (past)** (l.1040–1042, `⊇`, in every singular AdS spacetime): for
`x` a singular-line point with link `𝔢(L)` through `φ`, there is `ε > 0` with
`φ⁻¹(e(ℍ⁺(𝔢(L))) ∩ {r < ε}) ⊆ I⁺(x)`, and the same for the past. -/
theorem SingularChartStructure.IsSingLinePointVia.image_subset {A : SingularKStructure (-1) M}
    {x : M} {Δ : C.DevData} (hv : A.IsSingLinePointVia x Δ) :
    ∃ φ : OpenPartialHomeomorph M (Susp (BiSusp L)), x ∈ φ.source ∧
      A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ ∧ ∃ ε > 0,
        φ.symm '' (suspCone (Δ.hypPart true) ∩ Susp.ball ε) ⊆ A.chronFuture x ∧
        φ.symm '' (suspCone (Δ.hypPart false) ∩ Susp.ball ε) ⊆ A.chronPast x := by
  obtain ⟨φ, hx, hO, hφ⟩ := hv
  obtain ⟨ε, hε, hball⟩ := Susp.exists_ball_subset_of_isOpen φ.open_target hO (φ.map_source hx)
  refine ⟨φ, hx, hφ, ε, hε, ?_, ?_⟩ <;> rintro _ ⟨y, ⟨hy, hyε⟩, rfl⟩
  · obtain ⟨γ, hγ, h0, h1, hr⟩ := Δ.suspCone_subset_radial hO true hy
    have hT : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ φ.target := fun s hs =>
      hball (lt_of_le_of_lt (hr s hs) hyε)
    refine ⟨φ.symm ∘ γ, A.isCurve_of_model hφ (isKInvariant_klt _) hγ hT, ?_, ?_⟩
    · simp only [Function.comp_apply, if_true] at h0 ⊢; rw [h0, φ.left_inv hx]
    · simp only [Function.comp_apply, if_true] at h1 ⊢; rw [h1]
  · obtain ⟨γ, hγ, h0, h1, hr⟩ := Δ.suspCone_subset_radial hO false hy
    have hT : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ φ.target := fun s hs =>
      hball (lt_of_le_of_lt (hr s hs) hyε)
    refine ⟨φ.symm ∘ γ, A.isCurve_of_model hφ (isKInvariant_klt _) hγ hT, ?_, ?_⟩
    · simp only [Function.comp_apply, Bool.false_eq_true, if_false] at h1 ⊢; rw [h1]
    · simp only [Function.comp_apply, Bool.false_eq_true, if_false] at h0 ⊢; rw [h0, φ.left_inv hx]

end Transport

end GX
