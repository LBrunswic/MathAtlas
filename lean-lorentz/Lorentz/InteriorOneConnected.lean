import Lorentz.ExteriorOneConnected.Time
import Lorentz.Schwarzschild
import Lorentz.TimelikeDiameter

/-!
# The Schwarzschild interior is future one-connected

Programme target T-loc-schw-interior-one-connected (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`.

* **`schwprop:IntFutCon`** — Proposition 6.5, `:1500–1503`, proof `:1505–1555`: `Lorentz.Schwarzschild.interior_isFutureOneConnected`, `k = ∞`.

> The interior of the Schwarzschild spacetime $(\Mext, \gext)$ is future one-connected.

`(\Mint, \gint)`, that is `(M_int, g_int)`, is meant: the proof is about it, and so is its use at `:1623`.

* **`interior_isFutureOneConnected`**: for every `d ≥ 3` and `m > 0`, any two future-directed timelike curves of `(M_int, g_int)` with the same ends are timelike homotopic with fixed ends (Definition 2.13).
  The curves and those of the homotopy are piecewise of class C^k, `k ≠ 0` a natural number or `∞`; the paper's is `k = ∞`.
* `interior_below_isFutureOneConnected`: the same for the spacetime `M_int ∩ {r < r̃}`, every `r̃`. The Proposition does not ask it; the paper says that it needs no more than this, for some `r̃ > 0`
  (`:1517`). `r` decreases along the curves of the homotopy.
* `intLine_isFutureOneConnected`: `(ℝ × ]0, r₊[) × ℝ` with `-D dt² + D⁻¹ dr² + r² dφ²` is future one-connected.
* `exists_rate_of_deriv_pos`: a function whose one-sided derivatives are positive, on closed pieces, increases at a rate bounded below.
* `interior_two_curves_homotopic`: an instance.

## The proof, and the printed one

The paper parametrises the curves by `r`, straightens their angular part under the assumption (Asump), `:1513–1515`, that they avoid the antipode of an end, and takes convex combinations of `t` and `φ`
(`:1541–1554`). Here the angular part is `WarpedProduct.isFutureOneConnected_of_line`, which has no such assumption; so Lemma 6.2 is not used. The parametrisation by `r` is a change of time
(`timelikeHomotopic_comp_time`), up to an affine map: `r′ < 0` has a negative upper bound by compactness. The convex combinations are the printed ones: at the same `r` and `r′`, the condition
`|D| t′² + r² φ′² < |D|⁻¹ r′²` is convex in `(t′, φ′)`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried, `[Fact (3 ≤ d)]`, `[Fact (0 < m)]` |
| (Asump), in the detailed proof | ✓ not used |
| piecewise smooth curves (Definition 2.1) | ⚠ weakened: piecewise of class C^k, `k : ℕ∞`, `k ≠ 0` |

## SCOPE (disclosed)

* The homotopies are Sbierski's. ETT's future one-connectedness, with chronal curves, is not here (T-lor-chronal-polygons).
* The analytic class `k = ω` is not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Module Function
open scoped Manifold ContDiff Lorentz.WarpedProduct Lorentz.Schwarzschild

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

/-- **Positive one-sided derivatives give a rate**: if on each side of each time of `[a, b]` there is a closed piece on which `h` is of class C¹ with a positive derivative, then
`h(t) - h(s) ≥ κ (t - s)` for `s ≤ t` in `[a, b]`, for some `κ > 0`. -/
theorem exists_rate_of_deriv_pos {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hl : ∀ t ∈ Ioc a b, ∃ x ∈ Ico a t, ContDiffOn ℝ 1 h (Icc x t) ∧ ∀ s ∈ Icc x t, 0 < derivWithin h (Icc x t) s)
    (hr : ∀ t ∈ Ico a b, ∃ x ∈ Ioc t b, ContDiffOn ℝ 1 h (Icc t x) ∧ ∀ s ∈ Icc t x, 0 < derivWithin h (Icc t x) s) :
    ∃ κ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → κ * (t - s) ≤ h t - h s := by
  let Q : ℝ → ℝ → Prop := fun x y ↦ ∃ κ > 0, ∀ s ∈ Icc x y, ∀ t ∈ Icc x y, s ≤ t → κ * (t - s) ≤ h t - h s
  have hsub : ∀ {x y x' y' : ℝ}, Icc x' y' ⊆ Icc x y → Q x y → Q x' y' := fun hs ⟨κ, h1, h2⟩ ↦ ⟨κ, h1, fun s hs' t ht ↦ h2 s (hs hs') t (hs ht)⟩
  -- on a piece, the least value of the derivative
  have key : ∀ x y, x < y → ContDiffOn ℝ 1 h (Icc x y) → (∀ s ∈ Icc x y, 0 < derivWithin h (Icc x y) s) → Q x y := fun x y hxy h1 h2 ↦ by
    obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hxy.le) (h1.continuousOn_derivWithin (uniqueDiffOn_Icc hxy) le_rfl)
    refine ⟨derivWithin h (Icc x y) z, h2 z hz, (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv h1.continuousOn ((h1.differentiableOn one_ne_zero).mono interior_subset) fun w hw ↦ ?_⟩
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hw)]
    exact hmin (interior_subset hw)
  refine interval_induction (Q := Q) hab ?_ (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rintro x y z - hxy hyz - ⟨κ, h1, h2⟩ ⟨κ', h1', h2'⟩
    refine ⟨min κ κ', lt_min h1 h1', fun s hs t ht hst ↦ ?_⟩
    have e1 := fun {w : ℝ} (hw : 0 ≤ w) ↦ mul_le_mul_of_nonneg_right (min_le_left κ κ') hw
    have e2 := fun {w : ℝ} (hw : 0 ≤ w) ↦ mul_le_mul_of_nonneg_right (min_le_right κ κ') hw
    rcases le_total t y with h | h
    · exact (e1 (sub_nonneg.2 hst)).trans (h2 s ⟨hs.1, hst.trans h⟩ t ⟨ht.1, h⟩ hst)
    · rcases le_total y s with h' | h'
      · exact (e2 (sub_nonneg.2 hst)).trans (h2' s ⟨h', hs.2⟩ t ⟨h, ht.2⟩ hst)
      · linarith [h2 s ⟨hs.1, h'⟩ y ⟨hxy.le, le_rfl⟩ h', h2' y ⟨le_rfl, hyz.le⟩ t ⟨h, ht.2⟩ h, e1 (sub_nonneg.2 h'), e2 (sub_nonneg.2 h)]
  · obtain ⟨x, hx, h1, h2⟩ := hl t ht
    exact ⟨x, hx, fun y hy ↦ hsub (Icc_subset_Icc hy.1 le_rfl) (key x t hx.2 h1 h2)⟩
  · obtain ⟨x, hx, h1, h2⟩ := hr t ht
    exact ⟨x, hx, fun y hy ↦ hsub (Icc_subset_Icc le_rfl hy.2) (key t x hx.1 h1 h2)⟩

namespace Schwarzschild

variable (d : ℕ) (m : ℝ) [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)]

/-! ### The spacetime of dimension `2 + 1` -/

/-- The time orientation by `-∂_r` of the metric `-D dt² + D⁻¹ dr² + r² dφ²` on `(ℝ × ]0, r₊[) × ℝ`. -/
abbrev intLineTime : TimeOrientation
    (WarpedProduct.warpedMetric (intPlaneMetric d m) WarpedProduct.flatLine (fun p ↦ p.1.2) (continuous_snd.comp continuous_subtype_val) fun p ↦ p.2.1) :=
  WarpedProduct.warpedTime WarpedProduct.flatLine (continuous_snd.comp continuous_subtype_val) (fun p ↦ p.2.1) (intPlaneTime d m)

variable {d m} {k : ℕ∞} {a b : ℝ}

/-- The future timelike segments in the coordinates `t`, `r`, `φ`: `r′ < 0` and `|D| t′² + r² φ′² < |D|⁻¹ r′²`. -/
theorem isTimelikeSegment_intLine_iff (hk : k ≠ 0) (hab : a < b) {c : ℝ → intPlane d m × ℝ} : (intLineTime d m).IsTimelikeSegment k c a b ↔
    (ContDiffOn ℝ k (fun s ↦ (c s).1.1.1) (Icc a b) ∧ ContDiffOn ℝ k (fun s ↦ (c s).1.1.2) (Icc a b) ∧ ContDiffOn ℝ k (fun s ↦ (c s).2) (Icc a b)) ∧
      ∀ s ∈ Icc a b, derivWithin (fun s ↦ (c s).1.1.2) (Icc a b) s < 0 ∧
        -D d m (c s).1.1.2 * derivWithin (fun s ↦ (c s).1.1.1) (Icc a b) s ^ 2 + (c s).1.1.2 ^ 2 * derivWithin (fun s ↦ (c s).2) (Icc a b) s ^ 2 <
          -(D d m (c s).1.1.2)⁻¹ * derivWithin (fun s ↦ (c s).1.1.2) (Icc a b) s ^ 2 := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  refine (WarpedProduct.isTimelikeSegment_line_iff (β := fun s ↦ (c s).1) (θ := fun s ↦ (c s).2) hk' hab).trans ?_
  have hpl : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) k (fun s ↦ (c s).1) (Icc a b) ↔ ContDiffOn ℝ k (fun s ↦ (c s).1.1.1) (Icc a b) ∧ ContDiffOn ℝ k (fun s ↦ (c s).1.1.2) (Icc a b) := by
    rw [← contMDiffOn_curve_opens_iff, contMDiffOn_iff_contDiffOn]
    exact ⟨fun h ↦ ⟨contDiff_fst.comp_contDiffOn h, contDiff_snd.comp_contDiffOn h⟩, fun h ↦ h.1.prodMk h.2⟩
  rw [TimeOrientation.IsTimelikeSegment, hpl]
  have key : ContDiffOn ℝ k (fun s ↦ (c s).1.1.1) (Icc a b) → ContDiffOn ℝ k (fun s ↦ (c s).1.1.2) (Icc a b) → ∀ s ∈ Icc a b,
      (Metric.velocityOn (E := ℝ × ℝ) (fun s ↦ (c s).1) (Icc a b) s : ℝ × ℝ) =
        (derivWithin (fun s ↦ (c s).1.1.1) (Icc a b) s, derivWithin (fun s ↦ (c s).1.1.2) (Icc a b) s) := fun h1 h2 s hs ↦ by
    refine (Metric.velocityOn_opens (E := ℝ × ℝ) (c := fun s ↦ (c s).1) (J := Icc a b) (t := s)).symm.trans ?_
    refine (velocityOn_eq_derivWithin _ _ _).trans ?_
    exact ((h1.differentiableOn hk' s hs).hasDerivWithinAt.prodMk (h2.differentiableOn hk' s hs).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab s hs)
  have eq : ContDiffOn ℝ k (fun s ↦ (c s).1.1.1) (Icc a b) → ContDiffOn ℝ k (fun s ↦ (c s).1.1.2) (Icc a b) → ∀ s ∈ Icc a b,
      ((intPlaneTime d m).IsFutureTimelike (Metric.velocityOn (E := ℝ × ℝ) (fun s ↦ (c s).1) (Icc a b) s) ∧
        (c s).1.1.2 ^ 2 * derivWithin (fun s ↦ (c s).2) (Icc a b) s ^ 2 < -(intPlaneMetric d m).form (c s).1
          (Metric.velocityOn (E := ℝ × ℝ) (fun s ↦ (c s).1) (Icc a b) s) (Metric.velocityOn (E := ℝ × ℝ) (fun s ↦ (c s).1) (Icc a b) s) ↔
        derivWithin (fun s ↦ (c s).1.1.2) (Icc a b) s < 0 ∧
        -D d m (c s).1.1.2 * derivWithin (fun s ↦ (c s).1.1.1) (Icc a b) s ^ 2 + (c s).1.1.2 ^ 2 * derivWithin (fun s ↦ (c s).2) (Icc a b) s ^ 2 <
          -(D d m (c s).1.1.2)⁻¹ * derivWithin (fun s ↦ (c s).1.1.2) (Icc a b) s ^ 2) := fun h1 h2 s hs ↦ by
    refine Iff.trans (iff_of_eq (congrArg (fun v : ℝ × ℝ ↦ (intPlaneTime d m).IsFutureTimelike (x := (c s).1) v ∧
      (c s).1.1.2 ^ 2 * derivWithin (fun s ↦ (c s).2) (Icc a b) s ^ 2 < -(intPlaneMetric d m).form (c s).1 v v) (key h1 h2 s hs))) ?_
    rw [intPlaneTime_isFutureTimelike_iff]
    change _ ∧ _ < -planeForm d m (c s).1.1 _ _ ↔ _
    rw [planeForm_apply]
    have h0 : 0 ≤ (c s).1.1.2 ^ 2 * derivWithin (fun s ↦ (c s).2) (Icc a b) s ^ 2 := by positivity
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by nlinarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by nlinarith⟩
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
    exact ⟨⟨h1, h2, h4⟩, fun s hs ↦ (eq h1 h2 s hs).1 ⟨h3 s hs, h5 s hs⟩⟩
  · rintro ⟨⟨h1, h2, h4⟩, h5⟩
    exact ⟨⟨⟨h1, h2⟩, fun s hs ↦ ((eq h1 h2 s hs).2 (h5 s hs)).1⟩, h4, fun s hs ↦ ((eq h1 h2 s hs).2 (h5 s hs)).2⟩

/-- Along a future timelike curve over `[0, 1]`, `r` decreases at a rate bounded below. -/
theorem exists_rate_intLine (hk : k ≠ 0) {c : ℝ → intPlane d m × ℝ} (hc : (intLineTime d m).IsPiecewiseTimelike k (Icc 0 1) c) :
    ∃ κ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → κ * (t - s) ≤ (c s).1.1.2 - (c t).1.1.2 := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  have key : ∀ {x y : ℝ}, x < y → (intLineTime d m).IsTimelikeSegment k c x y →
      ContDiffOn ℝ 1 (fun s ↦ -(c s).1.1.2) (Icc x y) ∧ ∀ s ∈ Icc x y, 0 < derivWithin (fun s ↦ -(c s).1.1.2) (Icc x y) s := fun {x y} hxy h ↦ by
    obtain ⟨⟨-, h2, -⟩, h4⟩ := (isTimelikeSegment_intLine_iff hk hxy).1 h
    refine ⟨h2.neg.of_le (ENat.one_le_iff_ne_zero_withTop.2 hk'), fun s hs ↦ ?_⟩
    have h5 : derivWithin (fun s ↦ -(c s).1.1.2) (Icc x y) s = -derivWithin (fun s ↦ (c s).1.1.2) (Icc x y) s := derivWithin.fun_neg
    rw [h5]
    exact neg_pos.2 (h4 s hs).1
  obtain ⟨κ, h1, h2⟩ := exists_rate_of_deriv_pos (h := fun s ↦ -(c s).1.1.2) zero_lt_one
    (fun t ht ↦ (hc.left t (Ioc_subset_Icc_self ht) 0 (by simp) ht.1).imp fun x hx ↦ ⟨hx.1, key hx.1.2 hx.2⟩)
    fun t ht ↦ (hc.right t (Ico_subset_Icc_self ht) 1 (by simp) ht.2).imp fun x hx ↦ ⟨hx.1, key hx.1.1 hx.2⟩
  exact ⟨κ, h1, fun s hs t ht hst ↦ by linarith [h2 s hs t ht hst]⟩

/-- Two future-directed timelike curves with the same ends and the same `r(s)` are timelike homotopic, by convex combinations of `t` and `φ`. -/
theorem timelikeHomotopic_of_radius_eq (hk : k ≠ 0) {c₀ c₁ : ℝ → intPlane d m × ℝ} (h0 : (intLineTime d m).IsFutureDirectedCurve k (Icc 0 1) c₀)
    (h1 : (intLineTime d m).IsFutureDirectedCurve k (Icc 0 1) c₁) (ha : c₀ 0 = c₁ 0) (hb : c₀ 1 = c₁ 1) (hr : ∀ s ∈ Icc (0 : ℝ) 1, (c₀ s).1.1.2 = (c₁ s).1.1.2) :
    (intLineTime d m).TimelikeHomotopic k c₀ c₁ := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  have h0' := (TimeOrientation.isFutureDirectedCurve_iff hk').1 h0
  have h1' := ((TimeOrientation.isFutureDirectedCurve_iff hk').1 h1).2
  let G : ℝ → ℝ → intPlane d m × ℝ := fun u s ↦
    (⟨((1 - u) * (c₀ s).1.1.1 + u * (c₁ s).1.1.1, (c₀ s).1.1.2), intPlane_inv (c₀ s).1.2 _⟩, (1 - u) * (c₀ s).2 + u * (c₁ s).2)
  have hseg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ {x y : ℝ}, x < y → Icc x y ⊆ Icc 0 1 → (intLineTime d m).IsTimelikeSegment k c₀ x y → (intLineTime d m).IsTimelikeSegment k c₁ x y →
      (intLineTime d m).IsTimelikeSegment k (G u) x y := fun u hu x y hxy hsub k0 k1 ↦ by
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := (isTimelikeSegment_intLine_iff hk hxy).1 k0
    obtain ⟨⟨b1, b2, b3⟩, b4⟩ := (isTimelikeSegment_intLine_iff hk hxy).1 k1
    have hc : ∀ {A B : ℝ → ℝ}, ContDiffOn ℝ k A (Icc x y) → ContDiffOn ℝ k B (Icc x y) → ContDiffOn ℝ k (fun s ↦ (1 - u) * A s + u * B s) (Icc x y) ∧
        ∀ s ∈ Icc x y, derivWithin (fun s ↦ (1 - u) * A s + u * B s) (Icc x y) s = (1 - u) * derivWithin A (Icc x y) s + u * derivWithin B (Icc x y) s := fun hA hB ↦
      ⟨(contDiffOn_const.mul hA).add (contDiffOn_const.mul hB), fun s hs ↦ (((hA.differentiableOn hk' s hs).hasDerivWithinAt.const_mul (1 - u)).add
        ((hB.differentiableOn hk' s hs).hasDerivWithinAt.const_mul u)).derivWithin (uniqueDiffOn_Icc hxy s hs)⟩
    refine (isTimelikeSegment_intLine_iff hk hxy).2 ⟨⟨(hc a1 b1).1, a2, (hc a3 b3).1⟩, fun s hs ↦ ⟨(a4 s hs).1, ?_⟩⟩
    have e2 : derivWithin (fun s ↦ (c₁ s).1.1.2) (Icc x y) s = derivWithin (fun s ↦ (c₀ s).1.1.2) (Icc x y) s :=
      derivWithin_congr (fun z hz ↦ (hr z (hsub hz)).symm) (hr s (hsub hs)).symm
    have c1 := (a4 s hs).2
    have c2 := (b4 s hs).2
    rw [e2, ← hr s (hsub hs)] at c2
    change -D d m (c₀ s).1.1.2 * derivWithin (fun s ↦ (1 - u) * (c₀ s).1.1.1 + u * (c₁ s).1.1.1) (Icc x y) s ^ 2 +
      (c₀ s).1.1.2 ^ 2 * derivWithin (fun s ↦ (1 - u) * (c₀ s).2 + u * (c₁ s).2) (Icc x y) s ^ 2 < -(D d m (c₀ s).1.1.2)⁻¹ * derivWithin (fun s ↦ (c₀ s).1.1.2) (Icc x y) s ^ 2
    rw [(hc a1 b1).2 s hs, (hc a3 b3).2 s hs]
    have hD := neg_pos.2 (D_neg (c₀ s).1.2.1 (c₀ s).1.2.2)
    have hv := sub_nonneg.2 hu.2
    have sqc : ∀ p q : ℝ, ((1 - u) * p + u * q) ^ 2 ≤ (1 - u) * p ^ 2 + u * q ^ 2 := fun p q ↦ by nlinarith [mul_nonneg (mul_nonneg hv hu.1) (sq_nonneg (p - q))]
    have g1 := mul_le_mul_of_nonneg_left (sqc (derivWithin (fun s ↦ (c₀ s).1.1.1) (Icc x y) s) (derivWithin (fun s ↦ (c₁ s).1.1.1) (Icc x y) s)) hD.le
    have g2 := mul_le_mul_of_nonneg_left (sqc (derivWithin (fun s ↦ (c₀ s).2) (Icc x y) s) (derivWithin (fun s ↦ (c₁ s).2) (Icc x y) s)) (sq_nonneg (c₀ s).1.1.2)
    rcases hu.1.eq_or_lt with rfl | hu0
    · simpa using c1
    · nlinarith [mul_lt_mul_of_pos_left c2 hu0, mul_le_mul_of_nonneg_left c1.le hv]
  have hcurve : ∀ u ∈ Icc (0 : ℝ) 1, (intLineTime d m).IsFutureDirectedCurve k (Icc 0 1) (G u) := fun u hu ↦ by
    refine (TimeOrientation.isFutureDirectedCurve_iff hk').2 ⟨h0'.1, ordConnected_Icc, fun t ht r hr hrt ↦ ?_, fun t ht r hr hrt ↦ ?_⟩
    · obtain ⟨x, hx, k0⟩ := h0'.2.left t ht r hr hrt
      obtain ⟨y, hy, k1⟩ := h1'.left t ht r hr hrt
      have h3 : max x y < t := max_lt hx.2 hy.2
      exact ⟨max x y, ⟨hx.1.trans (le_max_left _ _), h3⟩, hseg u hu h3 (Icc_subset_Icc (hr.1.trans (hx.1.trans (le_max_left _ _))) ht.2)
        (k0.mono hk' (le_max_left _ _) h3 le_rfl) (k1.mono hk' (le_max_right _ _) h3 le_rfl)⟩
    · obtain ⟨x, hx, k0⟩ := h0'.2.right t ht r hr hrt
      obtain ⟨y, hy, k1⟩ := h1'.right t ht r hr hrt
      have h3 : t < min x y := lt_min hx.1 hy.1
      exact ⟨min x y, ⟨h3, (min_le_left _ _).trans hx.2⟩, hseg u hu h3 (Icc_subset_Icc ht.1 ((min_le_left _ _).trans (hx.2.trans hr.2)))
        (k0.mono hk' le_rfl h3 (min_le_left _ _)) (k1.mono hk' le_rfl h3 (min_le_right _ _))⟩
  have hend : ∀ (u s : ℝ), c₀ s = c₁ s → G u s = c₀ s := fun u s h ↦
    Prod.ext (Subtype.ext (Prod.ext (by change (1 - u) * _ + u * _ = _; rw [← h]; ring) rfl)) (by change (1 - u) * _ + u * _ = _; rw [← h]; ring)
  refine ⟨h0, h1, ha, hb, G, ?_, hcurve, fun u _ ↦ hend u 0 ha, fun u _ ↦ hend u 1 hb, fun s _ ↦ ?_, fun s hs ↦ ?_⟩
  · have hc0 : ContinuousOn (fun z : ℝ × ℝ ↦ c₀ z.2) (Icc 0 1 ×ˢ Icc 0 1) := (h0'.2.continuousOn hk').comp continuousOn_snd fun z hz ↦ hz.2
    have hc1 : ContinuousOn (fun z : ℝ × ℝ ↦ c₁ z.2) (Icc 0 1 ×ˢ Icc 0 1) := (h1'.continuousOn hk').comp continuousOn_snd fun z hz ↦ hz.2
    have ct : Continuous fun x : intPlane d m × ℝ ↦ x.1.1.1 := continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have cr : Continuous fun x : intPlane d m × ℝ ↦ x.1.1.2 := continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
    have hu : ContinuousOn (fun z : ℝ × ℝ ↦ z.1) (Icc 0 1 ×ˢ Icc 0 1) := continuousOn_fst
    refine ContinuousOn.prodMk ((IsEmbedding.subtypeVal.continuousOn_iff).2 (ContinuousOn.prodMk ?_ (cr.comp_continuousOn hc0))) ?_
    · exact ((continuousOn_const.sub hu).mul (ct.comp_continuousOn hc0)).add (hu.mul (ct.comp_continuousOn hc1))
    · exact ((continuousOn_const.sub hu).mul (continuous_snd.comp_continuousOn hc0)).add (hu.mul (continuous_snd.comp_continuousOn hc1))
  · exact Prod.ext (Subtype.ext (Prod.ext (by change (1 - 0) * _ + 0 * _ = _; ring) rfl)) (by change (1 - 0) * _ + 0 * _ = _; ring)
  · exact Prod.ext (Subtype.ext (Prod.ext (by change (1 - 1) * _ + 1 * _ = _; ring) (hr s hs))) (by change (1 - 1) * _ + 1 * _ = _; ring)

/-- `((ℝ × ]0, r₊[) × ℝ, -D dt² + D⁻¹ dr² + r² dφ²)` is future one-connected. -/
theorem intLine_isFutureOneConnected (hk : k ≠ 0) : (intLineTime d m).IsFutureOneConnected k := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  rintro p q c₀ c₁ h0 h0p h0q h1 h1p h1q
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  -- each curve can be given `r(s) = r(p) - (r(p) - r(q)) s`
  have key : ∀ c : ℝ → intPlane d m × ℝ, (intLineTime d m).IsFutureDirectedCurve k (Icc 0 1) c → c 0 = p → c 1 = q →
      ∃ c', (intLineTime d m).TimelikeHomotopic k c c' ∧ ∀ s ∈ Icc (0 : ℝ) 1, (c' s).1.1.2 = p.1.1.2 - (p.1.1.2 - q.1.1.2) * s := by
    rintro c hc rfl rfl
    obtain ⟨κ, hκ0, hκ⟩ := exists_rate_intLine hk ((TimeOrientation.isFutureDirectedCurve_iff hk').1 hc).2
    have hL : 0 < (c 0).1.1.2 - (c 1).1.1.2 := by have := hκ 0 i0 1 i1 zero_le_one; linarith
    set L := (c 0).1.1.2 - (c 1).1.1.2 with hLd
    have hsm : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ) k fun x : intPlane d m × ℝ ↦ ((c 0).1.1.2 - x.1.1.2) / L :=
      (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ k fun z : ℝ × ℝ ↦ ((c 0).1.1.2 - z.2) / L)).comp (contMDiff_subtype_val.comp WarpedProduct.contMDiff_fst)
    have hpw : IsPiecewiseContMDiff ℝ k (Icc 0 1) fun s ↦ ((c 0).1.1.2 - (c s).1.1.2) / L :=
      ((TimeOrientation.isFutureDirectedCurve_iff hk').1 hc).2.isPiecewiseContMDiff.map_contMDiffOn (U := univ) hsm.contMDiffOn (mapsTo_univ _ _)
    obtain ⟨σ, s1, s2, s3, s4, κ', hκ', s5⟩ := exists_inverse_time hk hpw (div_pos hκ0 hL) (fun s hs t ht hst ↦ by
      have := hκ s hs t ht hst
      rw [← sub_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hL]; linarith) (by simp) (div_self hL.ne')
    refine ⟨fun s ↦ c (σ s), TimeOrientation.timelikeHomotopic_comp_time hk' hc s1 hκ' s5 s2 s3, fun s hs ↦ ?_⟩
    have := (div_eq_iff hL.ne').1 (s4 s hs).2
    linarith
  obtain ⟨c₀', k0, l0⟩ := key c₀ h0 h0p h0q
  obtain ⟨c₁', k1, l1⟩ := key c₁ h1 h1p h1q
  have h2 := timelikeHomotopic_of_radius_eq hk k0.2.1 k1.2.1 (k0.2.2.1.symm.trans ((h0p.trans h1p.symm).trans k1.2.2.1))
    (k0.2.2.2.1.symm.trans ((h0q.trans h1q.symm).trans k1.2.2.2.1)) fun s hs ↦ by rw [l0 s hs, l1 s hs]
  exact (k0.trans h2).trans k1.symm

/-! ### The interior -/

/-- **Sbierski 1507.00601, Proposition 6.5** (printed `(M_ext, g_ext)` for `(M_int, g_int)`): the interior of the Schwarzschild spacetime is future one-connected, for every `d ≥ 3` and `m > 0`: two
future-directed timelike curves with the same ends are timelike homotopic with fixed ends (Definition 2.13). The curves are piecewise of class C^k, `k ≠ 0`; `k = ∞` in the paper. -/
theorem interior_isFutureOneConnected (hk : k ≠ 0) : (intTime d m).IsFutureOneConnected k :=
  WarpedProduct.isFutureOneConnected_of_line (by have := hd.out; omega) (by exact_mod_cast hk) (intLine_isFutureOneConnected hk)

variable (d m) in
/-- `M_int ∩ {r < r̃}`. -/
def interiorBelow (r' : ℝ) : Opens (Interior d m) :=
  ⟨{x | x.1.1.2 < r'}, isOpen_lt (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)) continuous_const⟩

/-- **The spacetime `M_int ∩ {r < r̃}` is future one-connected** (`:1517`), for every `r̃`: a homotopy of `M_int` stays in `{r ≤ r(p)}`, `p` the first point of the curves. -/
theorem interior_below_isFutureOneConnected (hk : k ≠ 0) (r' : ℝ) : ((intTime d m).restrict (interiorBelow d m r')).IsFutureOneConnected k := by
  classical
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  rintro p q c₀ c₁ h0 h0p h0q h1 h1p h1q
  obtain ⟨-, -, -, -, Γ, hΓ⟩ := interior_isFutureOneConnected hk p.1 q.1 _ _ ((TimeOrientation.restrict_isFutureDirectedCurve_iff hk').1 h0) (congrArg _ h0p) (congrArg _ h0q)
    ((TimeOrientation.restrict_isFutureDirectedCurve_iff hk').1 h1) (congrArg _ h1p) (congrArg _ h1q)
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, Γ u s ∈ interiorBelow d m r' := fun u hu s hs ↦ by
    have h2 := (int_strictMonoOn (c := 0) hk' le_rfl (hΓ.futureDirected u hu)).1.antitoneOn i0 hs hs.1
    have h3 : (c₀ 0).1.1.1.2 < r' := (c₀ 0).2
    have h4 := hΓ.source u hu
    simp only [h4] at h2
    exact lt_of_le_of_lt h2 h3
  let G : ℝ → ℝ → interiorBelow d m r' := fun u s ↦ if h : Γ u s ∈ interiorBelow d m r' then ⟨Γ u s, h⟩ else p
  have hG : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, (G u s).1 = Γ u s := fun u hu s hs ↦ by simp only [G, dif_pos (hU u hu s hs)]
  refine ⟨h0, h1, h0p.trans h1p.symm, h0q.trans h1q.symm, G, ?_, fun u hu ↦ ?_, fun u hu ↦ Subtype.ext ((hG u hu 0 i0).trans (hΓ.source u hu)),
    fun u hu ↦ Subtype.ext ((hG u hu 1 i1).trans (hΓ.target u hu)), fun s hs ↦ Subtype.ext ((hG 0 i0 s hs).trans (hΓ.eqOn_zero hs)),
    fun s hs ↦ Subtype.ext ((hG 1 i1 s hs).trans (hΓ.eqOn_one hs))⟩
  · exact IsEmbedding.subtypeVal.continuousOn_iff.2 (hΓ.continuousOn.congr fun z hz ↦ hG z.1 hz.1 z.2 hz.2)
  · have h2 := (TimeOrientation.isFutureDirectedCurve_iff hk').1 (hΓ.futureDirected u hu)
    exact (TimeOrientation.restrict_isFutureDirectedCurve_iff hk').2 ((TimeOrientation.isFutureDirectedCurve_iff hk').2 ⟨h2.1, h2.2.congr fun s hs ↦ hG u hu s hs⟩)

/-! ### An instance -/

/-- **`d = 3`, `m = 1`, where `r₊ = 2`**: the radial fall `s ↦ (t, r) = (0, (3 - s)/2)` from `r = 3/2` to `r = 1` and the curve `s ↦ (s(1 - s)/4, (3 - s)/2)`, at one angle, are different future-directed
timelike curves of `M_int` with the same ends, and are timelike homotopic. -/
theorem interior_two_curves_homotopic [Fact (3 ≤ 3)] [Fact ((0 : ℝ) < 1)] (hk : k ≠ 0) (θ : Sph 3) : ∃ c₀ c₁ : ℝ → Interior 3 1,
    (∀ s ∈ Icc (0 : ℝ) 1, (c₀ s).1.1 = (0, (3 - s) / 2) ∧ (c₁ s).1.1 = (s * (1 - s) / 4, (3 - s) / 2) ∧ (c₀ s).2 = θ ∧ (c₁ s).2 = θ) ∧ c₀ (1 / 2) ≠ c₁ (1 / 2) ∧
      (intTime 3 1).TimelikeHomotopic k c₀ c₁ := by
  classical
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  have hmem : ∀ (t : ℝ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (t, (3 - s) / 2) ∈ intPlane 3 1 := fun t s hs ↦ by
    rw [mem_intPlane, rPlus_three]; constructor <;> dsimp only <;> linarith [hs.1, hs.2]
  let γ : ℝ → ℝ → Interior 3 1 := fun w s ↦ (if h : (w * (s * (1 - s)), (3 - s) / 2) ∈ intPlane 3 1 then ⟨_, h⟩ else ⟨_, hmem 0 (left_mem_Icc.2 zero_le_one)⟩, θ)
  have hγ : ∀ w, ∀ s ∈ Icc (0 : ℝ) 1, (γ w s).1.1 = (w * (s * (1 - s)), (3 - s) / 2) := fun w s hs ↦ by simp only [γ, dif_pos (hmem _ hs)]
  have hcurve : ∀ w, 0 ≤ w → w ≤ 1 / 4 → (intTime 3 1).IsFutureDirectedCurve k (Icc 0 1) (γ w) := fun w hw0 hw ↦ by
    have e1 : EqOn (fun s ↦ (γ w s).1.1.1) (fun s ↦ w * (s * (1 - s))) (Icc 0 1) := fun s hs ↦ congrArg Prod.fst (hγ w s hs)
    have e2 : EqOn (fun s ↦ (γ w s).1.1.2) (fun s ↦ (3 - s) / 2) (Icc 0 1) := fun s hs ↦ congrArg Prod.snd (hγ w s hs)
    refine (TimeOrientation.isFutureDirectedCurve_iff hk').2 ⟨⟨0, by simp, 1, by simp, zero_ne_one⟩, TimeOrientation.IsTimelikeSegment.isPiecewiseTimelike hk'
      ((int_isTimelikeSegment_iff hk' zero_lt_one).2 ⟨⟨?_, ?_, contMDiffOn_const⟩, fun s hs ↦ ?_⟩)⟩
    · exact ContDiffOn.congr (by fun_prop) e1
    · exact ContDiffOn.congr (by fun_prop) e2
    · have hu := uniqueDiffOn_Icc_zero_one s hs
      have d1 : HasDerivAt (fun s : ℝ ↦ w * (s * (1 - s))) (w * (1 - 2 * s)) s :=
        (((hasDerivAt_id s).mul ((hasDerivAt_id s).const_sub 1)).const_mul w).congr_deriv (by simp only [id]; ring)
      have d2 : HasDerivAt (fun s : ℝ ↦ (3 - s) / 2) (-1 / 2) s := ((hasDerivAt_id s).const_sub 3).div_const 2
      rw [derivWithin_congr e1 (e1 hs), derivWithin_congr e2 (e2 hs), d1.hasDerivWithinAt.derivWithin hu, d2.hasDerivWithinAt.derivWithin hu]
      have d3 : (Metric.velocityOn (E := EuclideanSpace ℝ (Fin (3 - 1))) (fun s ↦ (γ w s).2) (Icc 0 1) s : EuclideanSpace ℝ (Fin (3 - 1))) = 0 :=
        congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (3 - 1)) ↦ L 1) ((hasMFDerivWithinAt_const θ (Icc (0 : ℝ) 1) s).mfderivWithin hu.uniqueMDiffWithinAt)
      have d4 : sphForm 3 (γ w s).2 (Metric.velocityOn (E := EuclideanSpace ℝ (Fin (3 - 1))) (fun s ↦ (γ w s).2) (Icc 0 1) s)
          (Metric.velocityOn (E := EuclideanSpace ℝ (Fin (3 - 1))) (fun s ↦ (γ w s).2) (Icc 0 1) s) = 0 := by
        rw [d3]; exact map_zero _
      rw [d4]
      have hr : (γ w s).1.1.2 = (3 - s) / 2 := e2 hs
      rw [hr, D_three]
      have h1 : 0 < 3 - s := by linarith [hs.2]
      set Δ := 1 - 2 * 1 / ((3 - s) / 2) with hΔ
      have h2 : Δ = -((1 + s) / (3 - s)) := by rw [hΔ]; field_simp; ring
      have h3 : 0 < (1 + s) / (3 - s) := div_pos (by linarith [hs.1]) h1
      have h4 : (1 + s) / (3 - s) ≤ 1 := (div_le_one h1).2 (by linarith [hs.2])
      rw [h2]
      set δ := (1 + s) / (3 - s)
      have h5 : 1 ≤ δ⁻¹ := (one_le_inv₀ h3).2 h4
      have h6 : (w * (1 - 2 * s)) ^ 2 ≤ 1 / 16 := by
        have : |w * (1 - 2 * s)| ≤ 1 / 4 := by
          rw [abs_mul, abs_of_nonneg hw0]
          have : |1 - 2 * s| ≤ 1 := abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
          nlinarith [abs_nonneg (1 - 2 * s)]
        rw [← sq_abs]; nlinarith [abs_nonneg (w * (1 - 2 * s))]
      refine ⟨by norm_num, ?_⟩
      rw [inv_neg, neg_neg, neg_neg, mul_zero, add_zero]
      nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (w * (1 - 2 * s)))]
  have hends : ∀ s ∈ Icc (0 : ℝ) 1, s * (1 - s) = 0 → γ 0 s = γ (1 / 4) s := fun s hs h ↦
    Prod.ext (Subtype.ext (by rw [hγ _ s hs, hγ _ s hs, h, mul_zero, mul_zero])) rfl
  have a0 := hends 0 (by simp) (by norm_num)
  have a1 := hends 1 (by simp) (by norm_num)
  refine ⟨γ 0, γ (1 / 4), fun s hs ↦ ⟨by rw [hγ _ s hs, zero_mul], by rw [hγ _ s hs]; congr 1; ring, rfl, rfl⟩, fun h ↦ ?_,
    interior_isFutureOneConnected hk _ _ _ _ (hcurve 0 le_rfl (by norm_num)) rfl rfl (hcurve (1 / 4) (by norm_num) le_rfl) a0.symm a1.symm⟩
  have h1 := congrArg (fun x : Interior 3 1 ↦ x.1.1.1) h
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h2 := congrArg Prod.fst (hγ 0 _ hh)
  have h3 := congrArg Prod.fst (hγ (1 / 4) _ hh)
  dsimp only at h1 h2 h3
  rw [h2, h3] at h1
  norm_num at h1

end Schwarzschild

end Lorentz
