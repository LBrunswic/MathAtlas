import Lorentz.CommonClock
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
* `interior_two_curves_homotopic`: an instance.

## The proof, and the printed one

The paper parametrises the curves by `r`, straightens their angular part under the assumption (Asump), `:1513–1515`, that they avoid the antipode of an end, and takes convex combinations of `t` and `φ`
(`:1541–1554`). Here the angular part is `WarpedProduct.isFutureOneConnected_of_line`, which has no such assumption; so Lemma 6.2 is not used. The parametrisation by `r` is a change of time,
up to an affine map: `-r` is a clock (`TimeOrientation.isFutureOneConnected_of_clock`). The convex combinations are the printed ones: at the same `r` and `r′`, the condition
`|D| t′² + r² φ′² < |D|⁻¹ r′²` is convex in `(t′, φ′)`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried, `[Fact (3 ≤ d)]`, `[Fact (0 < m)]` |
| (Asump), in the detailed proof | ✓ not used |
| piecewise smooth curves (Definition 2.1), and homotopies through such curves | ✓ `k = ∞`; besides, for each natural number `k ≠ 0`, curves and homotopies of class C^k |

## SCOPE (disclosed)

* The homotopies are Sbierski's. ETT's future one-connectedness, with chronal curves, is `intTime_futureOneConnected` (`Lorentz.ChronalPolygons`).
* The analytic class `k = ω` is not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Module Function
open scoped Manifold ContDiff Lorentz.WarpedProduct Lorentz.Schwarzschild

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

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

/-- `-r` increases along the future timelike vectors of `-D dt² + D⁻¹ dr² + r² dφ²`. -/
theorem intLine_clock : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ) k (fun x : intPlane d m × ℝ ↦ -x.1.1.2) ∧
    ∀ (x : intPlane d m × ℝ) (v : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) x), (intLineTime d m).IsFutureTimelike v →
      (0 : ℝ) < mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ) (fun x : intPlane d m × ℝ ↦ -x.1.1.2) x v := by
  refine ⟨(contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ k fun z : ℝ × ℝ ↦ -z.2)).comp (contMDiff_subtype_val.comp WarpedProduct.contMDiff_fst), fun x v hv ↦ ?_⟩
  have h1 := ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) (U := intPlane d m)).mdifferentiable one_ne_zero x.1).hasMFDerivAt.comp x
    (WarpedProduct.hasMFDerivAt_fst (E := ℝ × ℝ) (E' := ℝ) x)
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := x.1.1)).neg.hasMFDerivAt.comp x h1
  have h3 : (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ) (fun x : intPlane d m × ℝ ↦ -x.1.1.2) x v : ℝ) = -(v : (ℝ × ℝ) × ℝ).1.2 :=
    (congrArg (fun L : (ℝ × ℝ) × ℝ →L[ℝ] ℝ ↦ L v) h2.mfderiv).trans
      (congrArg (fun z : ℝ × ℝ ↦ -z.2) (mfderiv_opens_val (intPlane d m) x.1 (v : (ℝ × ℝ) × ℝ).1))
  rw [h3]
  exact neg_pos.2 (intPlaneTime_isFutureTimelike_iff.1 (WarpedProduct.isFutureTimelike_iff.1 hv).1).1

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
  have hend : ∀ (u s : ℝ), c₀ s = c₁ s → G u s = c₀ s := fun u s h ↦
    Prod.ext (Subtype.ext (Prod.ext (by change (1 - u) * _ + u * _ = _; rw [← h]; ring) rfl)) (by change (1 - u) * _ + u * _ = _; rw [← h]; ring)
  refine TimeOrientation.timelikeHomotopic_of_segments hk' h0 h1 (G := G) ?_ hseg (fun u _ ↦ hend u 0 ha) (fun u _ ↦ hend u 1 hb) (fun s _ ↦ ?_) fun s hs ↦ ?_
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
theorem intLine_isFutureOneConnected (hk : k ≠ 0) : (intLineTime d m).IsFutureOneConnected k :=
  TimeOrientation.isFutureOneConnected_of_clock hk intLine_clock.1 (intLine_clock (k := k)).2 fun _ _ h0 h1 ha hb hr ↦
    timelikeHomotopic_of_radius_eq hk h0 h1 ha hb fun s hs ↦ neg_injective (hr s hs)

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
