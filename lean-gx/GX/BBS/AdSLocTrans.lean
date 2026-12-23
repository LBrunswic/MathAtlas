import GX.BBS.SingularCausality

/-!
# BBS § 6, the local reverse triangle inequality of `X_κ`, `κ < 0`: `KLe κ` and `KLt κ` are transitive near the diagonal, so concatenation holds and, in a regular κ-structure, the chain relations of DEC-260 are the printed single-curve ones

Target `T-bbs-ads-loc-trans` (`roadmap/roadmap.toml`; research target, no label; DEC-213,
DEC-214, DEC-260). It closes the two `κ < 0` tagged sorrys of
`GXScaffold.BBS.SingularCausalityOpen` (`isLocTrans_kle_of_neg`, `isLocTrans_klt_of_neg`, now
proved from `isLocTrans_kle_neg`, `isLocTrans_klt_neg`) and the `κ < 0` half of
`SingularCausality` SCOPE (c). Imports the strict `GX.BBS.SingularCausality` only. 0 `sorry`,
standard axioms only. No label: nothing is marked.

## Main declarations

* `GX.kle_neg_iff`: `KLe κ a b ↔ −1 < ⟨a, b⟩ ≤ 1 ∧ ω(a, b) ≥ 0` for every `κ < 0`
  (`kle_neg_one_iff` at every negative κ; the strict form is `klt_neg_iff`).
* **The reverse Cauchy–Schwarz inequality** `GX.kPolar_nonpos_of_opposite`: at `b ∈ X_κ`, a past
  and a future causal tangent vector have `⟨v, w⟩ ≤ 0`; through `kForm_nonpos_of_perp` (`F_κ ≤ 0` on
  `{b, J(b)}^⊥`, `J = GX.kRotField` the Killing field of the `(x₀, t)`-rotation) and
  `kPolar_sq_le_of_nonpos` (Cauchy–Schwarz for a non-positive form, by the discriminant).
* **The reverse triangle inequality** `GX.kPolar_le_mul_of_kle`: `a ≤ b ≤ c` (`KLe κ`) gives
  `⟨a, c⟩ ≤ ⟨a, b⟩⟨b, c⟩`, **globally** on `X_κ` (`⟨a, c⟩ = ⟨b, a⟩⟨b, c⟩ + ⟨a_b, c_b⟩`,
  `kPolar_eq_mul_add_tangent`).
* **Transitivity** `GX.kle_trans_of_neg`, `GX.klt_trans_of_neg`: under `⟨a, c⟩ > −1` and the planar
  products `GX.kPlaneDot` (`⟨u_a, u_b⟩` of the `(x₀, t)`-plane) non-negative, the time form by the
  planar identity `kPlaneDot_mul_adsTime`.
* **Near the diagonal** `GX.isLocTrans_kle_neg`, `GX.isLocTrans_klt_neg` (`GX.IsLocTrans`), the
  neighbourhood `exists_nhds_kPolar_kPlaneDot`.
* **Consequences**: `SingularChartStructure.IsCurve.concat_kle_of_neg`, `…concat_klt_of_neg`
  (concatenation at a junction off the singular lines, `κ < 0`); in a regular κ-structure, `κ < 0`,
  `regularCausality_le_iff_of_neg`, `regularCausality_lt_iff_of_neg`: `x ≤_U y` (`x ≪_U y`) iff
  one future causal (time-like) curve inside `U` joins them (the `κ < 0` forms of
  `flatCausality_le_iff`, `flatCausality_lt_iff`).
* **The instance** `GX.adsLocTrans_instance`: `p₀ ≪ q₁ ≪ q₂` at angles `0`, `θ`, `2θ`
  (`cos θ = 4/5`) on the time-like geodesic `x₀² + t² = 1`, `y = 0` of AdS through `p₀`, every
  hypothesis of `klt_trans_of_neg` met, `p₀ ≪ q₂` concluded.

## Hypothesis checklist

| roadmap row / SingularCausalityOpen tag | here |
|---|---|
| « −1 < ⟨a, b⟩ ≤ 1, ω(a, b) ≥ 0 and the same for (b, c), all three points close » | ✓ `isLocTrans_kle_neg`; « close » made explicit as `⟨a, c⟩ > −1`, `⟨u_a, u_b⟩, ⟨u_b, u_c⟩ ≥ 0` (`kle_trans_of_neg`) |
| « ⟨a, c⟩ ≤ 1 and ω(a, c) ≥ 0 » | ✓ `⟨a, c⟩ ≤ ⟨a, b⟩⟨b, c⟩ ≤ 1` (no closeness used), `ω(a, c) ≥ 0` |
| the strict form, `KLt κ` | ✓ `isLocTrans_klt_neg`, `klt_trans_of_neg` (`⟨u_b, u_c⟩ > 0`) |
| every `κ < 0` | ✓ carried; no reduction to `κ = −1` needed (the computation runs at every `κ < 0`) |

## SCOPE (disclosed)

* The route is not the planner's (moving `b` to `p₀` by `G_κ`): the proof decomposes `a`, `c`
  along `b` and its tangent space directly, so it uses no transitivity of `G_κ` on `X_κ`.
* The polar bound `⟨a, c⟩ ≤ 1` is global; closeness is needed only for `⟨a, c⟩ > −1` and for the
  time form `ω(a, c) ≥ 0` (two quarter-turns of the `(x₀, t)`-circle compose to at most a
  half-turn). Junctions at a singular-line point are not treated here: `GX.BBS.CauchyPrinted`
  (`GX.CauchyPrinted.isCurve_concat`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`
through `GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology Relation

namespace GX

/-- The Euclidean dot product of the `(x₀, t)`-plane of `X_κ`, `κ < 0`. -/
def kPlaneDot (κ : ℝ) (a b : KAmb 2) : ℝ := a.1 * b.1 - κ * (a.2.1 * b.2.1)

/-- The Killing field of the `(x₀, t)`-rotation at `b`. -/
def kRotField (κ : ℝ) (b : KAmb 2) : KAmb 2 := (κ * b.2.1, (b.1, 0))

theorem kPolar_add_left (κ : ℝ) (a b c : KAmb 2) :
    kPolar κ (a + b) c = kPolar κ a c + kPolar κ b c := by
  simp only [kPolar, Prod.fst_add, Prod.snd_add, Causal.Flat.minkB_add_left]; ring

theorem kPolar_add_right (κ : ℝ) (a b c : KAmb 2) :
    kPolar κ a (b + c) = kPolar κ a b + kPolar κ a c := by
  simp only [kPolar, Prod.fst_add, Prod.snd_add, Causal.Flat.minkB_add_right]; ring

theorem kPolar_smul_left (κ r : ℝ) (a b : KAmb 2) :
    kPolar κ (r • a) b = r * kPolar κ a b := by
  simp only [kPolar, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Causal.Flat.minkB_smul_left]; ring

theorem kPolar_smul_right (κ r : ℝ) (a b : KAmb 2) :
    kPolar κ a (r • b) = r * kPolar κ a b := by
  simp only [kPolar, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Causal.Flat.minkB_smul_right]; ring

theorem kPolar_kRotField (κ : ℝ) (v b : KAmb 2) :
    kPolar κ v (kRotField κ b) = κ * adsTime v b := by
  simp [kPolar, kRotField, adsTime, Causal.Flat.minkB]; ring

theorem kForm_kRotField (κ : ℝ) (b : KAmb 2) :
    kForm κ (kRotField κ b) = -κ * kPlaneDot κ b b := by
  simp [kForm, kRotField, kPlaneDot, Causal.Flat.minkQ]; ring


theorem one_le_kPlaneDot_self {κ : ℝ} (hκ : κ < 0) {b : KAmb 2} (hb : b ∈ kModel κ 2) :
    1 ≤ kPlaneDot κ b b := by
  have h : kForm κ b = 1 := hb
  simp only [kForm, Causal.Flat.minkQ] at h
  simp only [kPlaneDot]
  nlinarith [sq_nonneg ‖b.2.2‖]

theorem adsTime_add_left (a b c : KAmb 2) : adsTime (a + b) c = adsTime a c + adsTime b c := by
  simp only [adsTime, Prod.fst_add, Prod.snd_add]; ring

theorem adsTime_smul_left (r : ℝ) (a c : KAmb 2) : adsTime (r • a) c = r * adsTime a c := by
  simp only [adsTime, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem adsTime_self (a : KAmb 2) : adsTime a a = 0 := by
  simp only [adsTime]; ring

theorem adsTime_swap (a b : KAmb 2) : adsTime b a = -adsTime a b := by
  simp only [adsTime]; ring

/-- **The planar identity** `|u_b|² ω(a, c) = ⟨u_a, u_b⟩ ω(b, c) + ω(a, b) ⟨u_b, u_c⟩` of the
`(x₀, t)`-plane. -/
theorem kPlaneDot_mul_adsTime (κ : ℝ) (a b c : KAmb 2) :
    kPlaneDot κ b b * adsTime a c =
      kPlaneDot κ a b * adsTime b c + adsTime a b * kPlaneDot κ b c := by
  simp only [kPlaneDot, adsTime]; ring

/-- **`F_κ ≤ 0` on `{b, J(b)}^⊥`**, `κ < 0`: a vector orthogonal to `b` and to the Killing field
`J(b)` is space-like or zero. -/
theorem kForm_nonpos_of_perp {κ : ℝ} (hκ : κ < 0) {b : KAmb 2} (hb : b ∈ kModel κ 2)
    {x : KAmb 2} (h₁ : kPolar κ b x = 0) (h₂ : kPolar κ x (kRotField κ b) = 0) :
    kForm κ x ≤ 0 := by
  rw [kPolar_kRotField] at h₂
  have hω : adsTime x b = 0 := (mul_eq_zero.1 h₂).resolve_left hκ.ne
  have hR := one_le_kPlaneDot_self hκ hb
  have hbF : kForm κ b = 1 := hb
  simp only [kForm, Causal.Flat.minkQ] at hbF ⊢
  simp only [kPolar, Causal.Flat.minkB] at h₁
  simp only [adsTime] at hω
  simp only [kPlaneDot] at hR
  set s := inner ℝ b.2.2 x.2.2
  have hcs : s * s ≤ ‖b.2.2‖ ^ 2 * ‖x.2.2‖ ^ 2 := by
    have := real_inner_mul_inner_self_le b.2.2 x.2.2
    rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  -- `R (x₀² − κ x_t²) = (κ s)²`, `R = b₀² − κ b_t² = 1 − κ ‖b_y‖²`
  have hL : (b.1 ^ 2 - κ * b.2.1 ^ 2) * (x.1 ^ 2 - κ * x.2.1 ^ 2) = κ ^ 2 * s ^ 2 := by
    have e1 : b.1 * x.1 - κ * (b.2.1 * x.2.1) = -κ * s := by linear_combination h₁
    have e2 : (b.1 ^ 2 - κ * b.2.1 ^ 2) * (x.1 ^ 2 - κ * x.2.1 ^ 2) =
        (b.1 * x.1 - κ * (b.2.1 * x.2.1)) ^ 2 - κ * (x.1 * b.2.1 - b.1 * x.2.1) ^ 2 := by ring
    rw [e2, e1, hω]; ring
  have hRe : b.1 ^ 2 - κ * b.2.1 ^ 2 = 1 - κ * ‖b.2.2‖ ^ 2 := by linear_combination hbF
  have hRp : 0 < b.1 ^ 2 - κ * b.2.1 ^ 2 := by nlinarith
  have key : (b.1 ^ 2 - κ * b.2.1 ^ 2) * (x.1 ^ 2 + κ * (-x.2.1 ^ 2 + ‖x.2.2‖ ^ 2)) ≤ 0 := by
    have e : (b.1 ^ 2 - κ * b.2.1 ^ 2) * (x.1 ^ 2 + κ * (-x.2.1 ^ 2 + ‖x.2.2‖ ^ 2)) =
        κ ^ 2 * s ^ 2 + κ * (1 - κ * ‖b.2.2‖ ^ 2) * ‖x.2.2‖ ^ 2 := by
      rw [show x.1 ^ 2 + κ * (-x.2.1 ^ 2 + ‖x.2.2‖ ^ 2) = (x.1 ^ 2 - κ * x.2.1 ^ 2) +
        κ * ‖x.2.2‖ ^ 2 by ring, mul_add, hL, hRe]
      ring
    rw [e]
    have hk2 : 0 ≤ κ ^ 2 := sq_nonneg κ
    nlinarith [mul_le_mul_of_nonneg_left hcs hk2, sq_nonneg ‖x.2.2‖]
  exact nonpos_of_mul_nonpos_right key hRp

/-- **Cauchy–Schwarz for a non-positive form**: if `F_κ ≤ 0` on the line `x + ℝ y`, then
`⟨x, y⟩² ≤ F(x) F(y)`. -/
theorem kPolar_sq_le_of_nonpos {κ : ℝ} {x y : KAmb 2} (h : ∀ t : ℝ, kForm κ (x + t • y) ≤ 0) :
    kPolar κ x y ^ 2 ≤ kForm κ x * kForm κ y := by
  have hq : ∀ t : ℝ, 0 ≤ (-kForm κ y) * (t * t) + (-2 * kPolar κ x y) * t + (-kForm κ x) := by
    intro t
    have e : kForm κ (x + t • y) = kForm κ x + 2 * t * kPolar κ x y + t ^ 2 * kForm κ y := by
      rw [← kPolar_self, show x + t • y = (1 : ℝ) • x + t • y by rw [one_smul], kPolar_comb]
      ring
    have := h t
    rw [e] at this
    linarith
  have hd := discrim_le_zero hq
  simp only [discrim] at hd
  nlinarith

/-- **The reverse Cauchy–Schwarz inequality in `T_b X_κ`**, `κ < 0`: two causal tangent vectors at
`b`, one past and one future (the time orientation `ω(·, b)`), have `⟨v, w⟩ ≤ 0`. -/
theorem kPolar_nonpos_of_opposite {κ : ℝ} (hκ : κ < 0) {b : KAmb 2} (hb : b ∈ kModel κ 2)
    {v w : KAmb 2} (hv : kPolar κ b v = 0) (hw : kPolar κ b w = 0) (hFv : 0 ≤ kForm κ v)
    (hFw : 0 ≤ kForm κ w) (htv : 0 ≤ adsTime v b) (htw : adsTime w b ≤ 0) :
    kPolar κ v w ≤ 0 := by
  set J := kRotField κ b
  set φ := kForm κ J
  set p := kPolar κ v J
  set q := kPolar κ w J
  have hφ : 0 < φ := by
    rw [show φ = -κ * kPlaneDot κ b b from kForm_kRotField κ b]
    nlinarith [one_le_kPlaneDot_self hκ hb]
  have hbJ : kPolar κ b J = 0 := by
    rw [kPolar_kRotField, adsTime_self, mul_zero]
  have hp : p ≤ 0 := by
    rw [show p = κ * adsTime v b from kPolar_kRotField κ v b]; nlinarith
  have hq0 : 0 ≤ q := by
    rw [show q = κ * adsTime w b from kPolar_kRotField κ w b]; nlinarith
  have hJJ : kPolar κ J J = φ := kPolar_self κ J
  -- the projections to `{b, J}^⊥`
  set vs := φ • v + (-p) • J
  set ws := φ • w + (-q) • J
  have hperp : ∀ t : ℝ, kForm κ (vs + t • ws) ≤ 0 := by
    intro t
    refine kForm_nonpos_of_perp hκ hb ?_ ?_
    · simp only [vs, ws, kPolar_add_right, kPolar_smul_right, hv, hw, hbJ]; ring
    · show kPolar κ (vs + t • ws) J = 0
      simp only [vs, ws, kPolar_add_left, kPolar_smul_left, hJJ]; ring
  have hCS := kPolar_sq_le_of_nonpos hperp
  have hFvs : kForm κ vs ≤ 0 := by simpa using hperp 0
  have hFws : kForm κ ws ≤ 0 := by
    have h := kForm_nonpos_of_perp hκ hb (x := ws) ?_ ?_
    · exact h
    · simp only [ws, kPolar_add_right, kPolar_smul_right, hw, hbJ]; ring
    · show kPolar κ ws J = 0
      simp only [ws, kPolar_add_left, kPolar_smul_left, hJJ]; ring
  have eP : kPolar κ vs ws = φ * (φ * kPolar κ v w - p * q) := by
    simp only [vs, ws, kPolar_add_left, kPolar_add_right, kPolar_smul_left, kPolar_smul_right,
      hJJ, kPolar_comm κ J w, p, q]
    ring
  have eFv : kForm κ vs = φ * (φ * kForm κ v - p ^ 2) := by
    rw [← kPolar_self κ vs, ← kPolar_self κ v]
    simp only [vs, kPolar_add_left, kPolar_add_right, kPolar_smul_left, kPolar_smul_right,
      hJJ, kPolar_comm κ J v, p]
    ring
  have eFw : kForm κ ws = φ * (φ * kForm κ w - q ^ 2) := by
    rw [← kPolar_self κ ws, ← kPolar_self κ w]
    simp only [ws, kPolar_add_left, kPolar_add_right, kPolar_smul_left, kPolar_smul_right,
      hJJ, kPolar_comm κ J w, q]
    ring
  rw [eP, eFv, eFw] at hCS
  rw [eFv] at hFvs
  rw [eFw] at hFws
  set X := φ * kPolar κ v w - p * q
  set A := φ * kForm κ v - p ^ 2
  set B := φ * kForm κ w - q ^ 2
  have hA0 : A ≤ 0 := nonpos_of_mul_nonpos_right hFvs hφ
  have hB0 : B ≤ 0 := nonpos_of_mul_nonpos_right hFws hφ
  have hAp : -p ^ 2 ≤ A := by have := mul_nonneg hφ.le hFv; simp only [A]; linarith
  have hBq : -q ^ 2 ≤ B := by have := mul_nonneg hφ.le hFw; simp only [B]; linarith
  have hφ2 : 0 < φ ^ 2 := by positivity
  have hX : X ^ 2 ≤ A * B := by
    have e : (φ * X) ^ 2 = φ ^ 2 * X ^ 2 := by ring
    have e' : φ * A * (φ * B) = φ ^ 2 * (A * B) := by ring
    rw [e, e'] at hCS
    exact le_of_mul_le_mul_left hCS hφ2
  have hAB : A * B ≤ (p * q) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right (neg_le.2 hAp) (neg_nonneg.2 hB0)]
  have hpq : p * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp hq0
  have hXle : X ≤ -(p * q) := by nlinarith
  have : φ * kPolar κ v w ≤ 0 := by simp only [X] at hXle; linarith
  exact nonpos_of_mul_nonpos_right this hφ

/-- **`KLe κ` for `κ < 0`**: `−1 < ⟨a, b⟩ ≤ 1` and `ω(a, b) ≥ 0` (`kle_neg_one_iff` at every
`κ < 0`). -/
theorem kle_neg_iff {κ : ℝ} (hκ : κ < 0) {a b : KAmb 2} (ha : a ∈ kModel κ 2)
    (hb : b ∈ kModel κ 2) :
    KLe κ a b ↔ -1 < kPolar κ a b ∧ kPolar κ a b ≤ 1 ∧ 0 ≤ adsTime a b := by
  have hM : kMetric κ (b - kPolar κ a b • a) = (1 - kPolar κ a b ^ 2) / κ := by
    rw [← kForm_tangent ha hb, ← kappa_mul_kMetric hκ.ne, mul_div_cancel_left₀ _ hκ.ne]
  have hT : kTime κ a (b - kPolar κ a b • a) = adsTime a b := by
    simp only [kTime, hκ.le, if_true, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, adsTime]
    ring
  unfold KLe IsKFuture
  rw [hM, hT, div_nonpos_iff]
  constructor
  · rintro ⟨h1, h, ht⟩
    rcases h with ⟨h2, -⟩ | ⟨-, h2⟩
    · exact ⟨h1, by nlinarith, ht⟩
    · exact absurd h2 (not_le.2 hκ)
  · rintro ⟨h1, h2, ht⟩
    exact ⟨h1, Or.inl ⟨by nlinarith, hκ.le⟩, ht⟩

/-- **The polar form through a middle point**: `⟨a, c⟩ = ⟨b, a⟩⟨b, c⟩ + ⟨a_b, c_b⟩`, with
`a_b = a − ⟨b, a⟩ b`, `c_b = c − ⟨b, c⟩ b` the tangent parts at `b`. -/
theorem kPolar_eq_mul_add_tangent {κ : ℝ} {b : KAmb 2} (hb : b ∈ kModel κ 2) (a c : KAmb 2) :
    kPolar κ a c = kPolar κ b a * kPolar κ b c +
      kPolar κ (a - kPolar κ b a • b) (c - kPolar κ b c • b) := by
  have hbb : kPolar κ b b = 1 := by rw [kPolar_self]; exact hb
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul]
  simp only [kPolar_add_left, kPolar_add_right, kPolar_smul_left, kPolar_smul_right, hbb,
    kPolar_comm κ a b]
  ring

theorem adsTime_tangent_left (c : ℝ) (a b : KAmb 2) : adsTime (a - c • b) b = adsTime a b := by
  rw [sub_eq_add_neg, ← neg_smul, adsTime_add_left, adsTime_smul_left, adsTime_self]; ring

/-- **The reverse triangle inequality of `X_κ`**, `κ < 0`, in its polar form: for
`a ≤ b ≤ c` (`KLe κ`), `⟨a, c⟩ ≤ ⟨a, b⟩ ⟨b, c⟩`. Global: no closeness is needed. -/
theorem kPolar_le_mul_of_kle {κ : ℝ} (hκ : κ < 0) {a b c : KAmb 2} (ha : a ∈ kModel κ 2)
    (hb : b ∈ kModel κ 2) (hc : c ∈ kModel κ 2) (hab : KLe κ a b) (hbc : KLe κ b c) :
    kPolar κ a c ≤ kPolar κ a b * kPolar κ b c := by
  obtain ⟨h1, h2, h3⟩ := (kle_neg_iff hκ ha hb).1 hab
  obtain ⟨h1', h2', h3'⟩ := (kle_neg_iff hκ hb hc).1 hbc
  have hneg := kPolar_nonpos_of_opposite hκ hb (kPolar_tangent hb a) (kPolar_tangent hb c)
    (by rw [kForm_tangent hb ha, kPolar_comm]; nlinarith)
    (by rw [kForm_tangent hb hc]; nlinarith)
    (by rw [adsTime_tangent_left]; exact h3)
    (by rw [adsTime_tangent_left, adsTime_swap]; linarith)
  rw [kPolar_eq_mul_add_tangent hb a c, show kPolar κ b a * kPolar κ b c =
    kPolar κ a b * kPolar κ b c by rw [kPolar_comm κ b a]]
  linarith

/-- **`KLe κ` is transitive** (`κ < 0`) for three points of `X_κ` with `⟨a, c⟩ > −1` and the
planar products `⟨u_a, u_b⟩`, `⟨u_b, u_c⟩` non-negative: true near the diagonal. -/
theorem kle_trans_of_neg {κ : ℝ} (hκ : κ < 0) {a b c : KAmb 2} (ha : a ∈ kModel κ 2)
    (hb : b ∈ kModel κ 2) (hc : c ∈ kModel κ 2) (hab : KLe κ a b) (hbc : KLe κ b c)
    (hac : -1 < kPolar κ a c) (hD₁ : 0 ≤ kPlaneDot κ a b) (hD₂ : 0 ≤ kPlaneDot κ b c) :
    KLe κ a c := by
  have hle := kPolar_le_mul_of_kle hκ ha hb hc hab hbc
  obtain ⟨h1, h2, h3⟩ := (kle_neg_iff hκ ha hb).1 hab
  obtain ⟨h1', h2', h3'⟩ := (kle_neg_iff hκ hb hc).1 hbc
  refine (kle_neg_iff hκ ha hc).2 ⟨hac, by nlinarith, ?_⟩
  have hR := one_le_kPlaneDot_self hκ hb
  have e := kPlaneDot_mul_adsTime κ a b c
  have : 0 ≤ kPlaneDot κ b b * adsTime a c := by rw [e]; positivity
  exact (mul_nonneg_iff_of_pos_left (by linarith)).1 this

/-- **`KLt κ` is transitive** (`κ < 0`) for three points of `X_κ` with `⟨a, c⟩ > −1`,
`⟨u_a, u_b⟩ ≥ 0` and `⟨u_b, u_c⟩ > 0`: true near the diagonal. -/
theorem klt_trans_of_neg {κ : ℝ} (hκ : κ < 0) {a b c : KAmb 2} (ha : a ∈ kModel κ 2)
    (hb : b ∈ kModel κ 2) (hc : c ∈ kModel κ 2) (hab : KLt κ a b) (hbc : KLt κ b c)
    (hac : -1 < kPolar κ a c) (hD₁ : 0 ≤ kPlaneDot κ a b) (hD₂ : 0 < kPlaneDot κ b c) :
    KLt κ a c := by
  have hle := kPolar_le_mul_of_kle hκ ha hb hc hab.kle hbc.kle
  obtain ⟨h1, h3⟩ := (klt_neg_iff hκ ha hb).1 hab
  obtain ⟨h1', h3'⟩ := (klt_neg_iff hκ hb hc).1 hbc
  have hx1 : kPolar κ a b < 1 := by nlinarith
  have hx2 : -1 < kPolar κ a b := by nlinarith
  have hy1 : kPolar κ b c < 1 := by nlinarith
  have hy2 : -1 < kPolar κ b c := by nlinarith
  have hlt : kPolar κ a c < 1 := by nlinarith
  refine (klt_neg_iff hκ ha hc).2 ⟨by nlinarith, ?_⟩
  have hR := one_le_kPlaneDot_self hκ hb
  have e := kPlaneDot_mul_adsTime κ a b c
  have : 0 < kPlaneDot κ b b * adsTime a c := by
    rw [e]
    have h3a : 0 < adsTime a b := h3
    have h3b : 0 < adsTime b c := h3'
    have := mul_nonneg hD₁ h3b.le
    have := mul_pos h3a hD₂
    linarith
  exact (mul_pos_iff_of_pos_left (by linarith)).1 this

theorem continuous_kPolar_pair (κ : ℝ) :
    Continuous fun z : KAmb 2 × KAmb 2 => kPolar κ z.1 z.2 := by
  simp only [kPolar, Causal.Flat.minkB]; fun_prop

theorem continuous_kPlaneDot_pair (κ : ℝ) :
    Continuous fun z : KAmb 2 × KAmb 2 => kPlaneDot κ z.1 z.2 := by
  simp only [kPlaneDot]; fun_prop

/-- **The normal neighbourhood** of a point `p` of `X_κ`, `κ < 0`: a neighbourhood `N` of `p` in
which any two points have `⟨a, b⟩ > −1` and `⟨u_a, u_b⟩ > 0`. -/
theorem exists_nhds_kPolar_kPlaneDot {κ : ℝ} (hκ : κ < 0) {p : KAmb 2} (hp : p ∈ kModel κ 2) :
    ∃ N ∈ 𝓝 p, ∀ a ∈ N, ∀ b ∈ N, -1 < kPolar κ a b ∧ 0 < kPlaneDot κ a b := by
  have hS : IsOpen {z : KAmb 2 × KAmb 2 | -1 < kPolar κ z.1 z.2 ∧ 0 < kPlaneDot κ z.1 z.2} :=
    (isOpen_lt continuous_const (continuous_kPolar_pair κ)).inter
      (isOpen_lt continuous_const (continuous_kPlaneDot_pair κ))
  have hpp : (p, p) ∈ {z : KAmb 2 × KAmb 2 | -1 < kPolar κ z.1 z.2 ∧ 0 < kPlaneDot κ z.1 z.2} := by
    have h1 : kPolar κ p p = 1 := by rw [kPolar_self]; exact hp
    refine ⟨by simp only [h1]; norm_num, ?_⟩
    have := one_le_kPlaneDot_self hκ hp
    show 0 < kPlaneDot κ p p
    linarith
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hS.mem_nhds hpp)
  exact ⟨u ∩ v, inter_mem hu hv, fun a ha b hb => huv (show (a, b) ∈ u ×ˢ v from ⟨ha.1, hb.2⟩)⟩

/-- **`KLe κ` is transitive near the diagonal of `X_κ`, `κ < 0`.** -/
theorem isLocTrans_kle_neg {κ : ℝ} (hκ : κ < 0) : IsLocTrans κ (KLe κ) := by
  intro p hp
  obtain ⟨N, hN, hP⟩ := exists_nhds_kPolar_kPlaneDot hκ hp
  exact ⟨N, hN, fun a ha b hb c hc h₁ h₂ => kle_trans_of_neg hκ ha.2 hb.2 hc.2 h₁ h₂
    (hP a ha.1 c hc.1).1 (hP a ha.1 b hb.1).2.le (hP b hb.1 c hc.1).2.le⟩

/-- **`KLt κ` is transitive near the diagonal of `X_κ`, `κ < 0`.** -/
theorem isLocTrans_klt_neg {κ : ℝ} (hκ : κ < 0) : IsLocTrans κ (KLt κ) := by
  intro p hp
  obtain ⟨N, hN, hP⟩ := exists_nhds_kPolar_kPlaneDot hκ hp
  exact ⟨N, hN, fun a ha b hb c hc h₁ h₂ => klt_trans_of_neg hκ ha.2 hb.2 hc.2 h₁ h₂
    (hP a ha.1 c hc.1).1 (hP a ha.1 b hb.1).2.le (hP b hb.1 c hc.1).2⟩

namespace SingularChartStructure

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}

/-- **Concatenation of causal curves**, `κ < 0`, at a junction which is not a singular-line
point. -/
theorem IsCurve.concat_kle_of_neg (hκ : κ < 0) {γ₁ γ₂ : ℝ → M} (h₁ : A.IsCurve (KLe κ) γ₁)
    (h₂ : A.IsCurve (KLe κ) γ₂) (hj : γ₁ 1 = γ₂ 0) (hjl : ¬ A.IsSingLinePoint (γ₁ 1)) :
    A.IsCurve (KLe κ) (concatPath γ₁ γ₂) :=
  h₁.concat (isKInvariant_kle κ) (isLocTrans_kle_neg hκ) h₂ hj hjl

/-- **Concatenation of time-like curves**, `κ < 0`, at a junction which is not a singular-line
point. -/
theorem IsCurve.concat_klt_of_neg (hκ : κ < 0) {γ₁ γ₂ : ℝ → M} (h₁ : A.IsCurve (KLt κ) γ₁)
    (h₂ : A.IsCurve (KLt κ) γ₂) (hj : γ₁ 1 = γ₂ 0) (hjl : ¬ A.IsSingLinePoint (γ₁ 1)) :
    A.IsCurve (KLt κ) (concatPath γ₁ γ₂) :=
  h₁.concat (isKInvariant_klt κ) (isLocTrans_klt_neg hκ) h₂ hj hjl

theorem not_isSingLinePoint_of_sing_eq_empty (hA : A.sing = ∅) (x : M) :
    ¬ A.IsSingLinePoint x := fun h => by
  have := h.1
  rw [hA] at this
  exact notMem_empty x this

/-- **In a regular κ-structure, `κ < 0`, the chains are single curves**: `x ≤_U y` iff one
future causal curve inside `U` joins `x` to `y` (the printed relation). -/
theorem regularCausality_le_iff_of_neg (hκ : κ < 0) (hA : A.sing = ∅)
    {U : TopologicalSpace.Opens M} {x y : M} :
    (A.regularCausality (hasChords_neg hκ) hA).le U x y ↔ y ∈ A.FutIn (KLe κ) U x :=
  transGen_curveJoin_iff (isKInvariant_kle κ) (isLocTrans_kle_neg hκ)
    (not_isSingLinePoint_of_sing_eq_empty hA)

/-- **`x ≪_U y` iff one future time-like curve inside `U` joins them**, in a regular
κ-structure, `κ < 0`. -/
theorem regularCausality_lt_iff_of_neg (hκ : κ < 0) (hA : A.sing = ∅)
    {U : TopologicalSpace.Opens M} {x y : M} :
    (A.regularCausality (hasChords_neg hκ) hA).lt U x y ↔ y ∈ A.FutIn (KLt κ) U x :=
  transGen_curveJoin_iff (isKInvariant_klt κ) (isLocTrans_klt_neg hκ)
    (not_isSingLinePoint_of_sing_eq_empty hA)

end SingularChartStructure

/-! ### The instance -/

/-- Three rational points of the time-like geodesic `x₀² + t² = 1`, `y = 0`, of AdS through
`p₀`: angles `0`, `θ`, `2θ` with `(cos θ, sin θ) = (4/5, 3/5)`. -/
def adsLocPt (x₀ t : ℝ) : KAmb 2 := (x₀, (t, 0))

theorem adsLocPt_mem {x₀ t : ℝ} (h : x₀ ^ 2 + t ^ 2 = 1) : adsLocPt x₀ t ∈ kModel (-1) 2 := by
  show kForm (-1) (adsLocPt x₀ t) = 1
  simp [kForm, adsLocPt, Causal.Flat.minkQ]; linarith

/-- **The instance**: `p₀ ≪ q₁ ≪ q₂` on the time-like geodesic through `p₀`, every hypothesis of
`klt_trans_of_neg` (and so of `kle_trans_of_neg`) met, and the conclusion `p₀ ≪ q₂`. -/
theorem adsLocTrans_instance :
    KLt (-1) (adsLocPt 1 0) (adsLocPt (4 / 5) (3 / 5)) ∧
      KLt (-1) (adsLocPt (4 / 5) (3 / 5)) (adsLocPt (7 / 25) (24 / 25)) ∧
      -1 < kPolar (-1) (adsLocPt 1 0) (adsLocPt (7 / 25) (24 / 25)) ∧
      0 < kPlaneDot (-1) (adsLocPt 1 0) (adsLocPt (4 / 5) (3 / 5)) ∧
      0 < kPlaneDot (-1) (adsLocPt (4 / 5) (3 / 5)) (adsLocPt (7 / 25) (24 / 25)) ∧
      KLt (-1) (adsLocPt 1 0) (adsLocPt (7 / 25) (24 / 25)) := by
  have m0 := adsLocPt_mem (x₀ := 1) (t := 0) (by norm_num)
  have m1 := adsLocPt_mem (x₀ := 4 / 5) (t := 3 / 5) (by norm_num)
  have m2 := adsLocPt_mem (x₀ := 7 / 25) (t := 24 / 25) (by norm_num)
  have h01 : KLt (-1) (adsLocPt 1 0) (adsLocPt (4 / 5) (3 / 5)) := by
    rw [klt_neg_iff (by norm_num) m0 m1]
    simp [kPolar, adsLocPt, Causal.Flat.minkB]; norm_num
  have h12 : KLt (-1) (adsLocPt (4 / 5) (3 / 5)) (adsLocPt (7 / 25) (24 / 25)) := by
    rw [klt_neg_iff (by norm_num) m1 m2]
    simp [kPolar, adsLocPt, Causal.Flat.minkB]; norm_num
  have hP : -1 < kPolar (-1) (adsLocPt 1 0) (adsLocPt (7 / 25) (24 / 25)) := by
    simp [kPolar, adsLocPt, Causal.Flat.minkB]; norm_num
  have hD1 : 0 < kPlaneDot (-1) (adsLocPt 1 0) (adsLocPt (4 / 5) (3 / 5)) := by
    simp [kPlaneDot, adsLocPt]
  have hD2 : 0 < kPlaneDot (-1) (adsLocPt (4 / 5) (3 / 5)) (adsLocPt (7 / 25) (24 / 25)) := by
    simp [kPlaneDot, adsLocPt]; norm_num
  exact ⟨h01, h12, hP, hD1, hD2, klt_trans_of_neg (by norm_num) m0 m1 m2 h01 h12 hP hD1.le hD2⟩

end GX
