import Lorentz.ExteriorOneConnected.Time
import Lorentz.ExteriorOneConnected.Radius

/-!
# The Schwarzschild exterior is future one-connected

Programme target T-loc-schw-exterior-one-connected (`programme/roadmap.toml`; layer 3, model `schwarzschild`), part 3. Certified:

* **`schwprop:ExtFutCon`** — Sbierski, arXiv 1507.00601, Proposition 4.12, `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex:830–833`, proof `:838–997`:
  `Lorentz.Schwarzschild.exterior_isFutureOneConnected`.

> The exterior of the Schwarzschild spacetime `(\Mext, \gext)` is future one-connected.

* **`exterior_isFutureOneConnected`**: for every `d ≥ 3` and `m > 0`, any two future-directed timelike curves of `(M_ext, g_ext)` with the same ends are timelike homotopic with fixed ends (Definition 2.13). The
  curves and those of the homotopy are piecewise of class C^k, `k ≠ 0` a natural number or `∞`; the paper's is `k = ∞`.
* `optMetric_isFutureOneConnected`: the same for the conformal metric `h_ext = D⁻¹ g_ext`, the form in which the paper proves it.
* `timelikeHomotopic_planeLine`: the step in dimension `2 + 1`, for the curves of `(ℝ × ]r₊, ∞[) × ℝ` with `-D dt² + D⁻¹ dr² + r² dφ²`.

## The proof, and the printed one

The angular part follows Steps 2.1–2.4
(`Lorentz.SphereHomotopy`), with another parameter along the arcs, a fixed base point, no pause at the
start, and a cut in place of the limit for antipodal ends. Step 2.5 (`:972–996`) deforms a curve of the surface `F̃` of negative curvature to the shortest one by the
theorem of Cartan and Hadamard. Here there are no geodesics. In `(t, ρ, φ)`, `ρ = r^*(r)`, a curve is future timelike iff `t′ > 0` and `ρ′² + f(ρ)² φ′² < t′²`, `f = r D^{-1/2}`. If the angle `φ₁` of the ends is
positive, both curves are parametrised by `φ`; if it is `0`, `φ = 0` along both. In both cases they have the same component `φ(s)`, and `((1 - u) t₀ + u t₁, (1 - u) ρ₀ + u ρ₁, φ)` is timelike since `f` is
convex, which is the sign of the curvature of the paper. Neither completeness nor the shortest curve is used.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried, `[Fact (3 ≤ d)]`, `[Fact (0 < m)]` |
| smooth curves | ⚠ weakened: class C^k, `k : ℕ∞`, `k ≠ 0` |

## SCOPE (disclosed)

* The homotopies are Sbierski's. ETT's future one-connectedness, with chronal curves, is not here (T-lor-chronal-polygons).
* The analytic class `k = ω` is not here. (`r^*` is analytic, `:732`; in the package it is shown to be of class C^∞.)

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Module Function
open scoped Manifold ContDiff Lorentz.WarpedProduct Lorentz.Schwarzschild

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable (d : ℕ) (m : ℝ) [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)]

/-- The time orientation by `∂_t` of the metric `-D dt² + D⁻¹ dr² + r² dφ²` on `(ℝ × ]r₊, ∞[) × ℝ`. -/
abbrev planeLineTime : TimeOrientation
    (WarpedProduct.warpedMetric (extPlaneMetric d m) WarpedProduct.flatLine (fun p ↦ p.1.2) (continuous_snd.comp continuous_subtype_val) ext_radius_pos) :=
  WarpedProduct.warpedTime WarpedProduct.flatLine (continuous_snd.comp continuous_subtype_val) ext_radius_pos (extPlaneTime d m)

/-- The point of `(ℝ × ]r₊, ∞[) × ℝ` of coordinates `t`, `ρ = r^*(r)`, `φ`. -/
def ofTort (t ρ φ : ℝ) : extPlane d m × ℝ := (⟨(t, radius d m ρ), lt_radius ρ⟩, φ)

variable {d m} {k : ℕ∞} {a b : ℝ}

theorem ofTort_tort (x : extPlane d m × ℝ) : ofTort d m x.1.1.1 (tort d m x.1.1.2) x.2 = x :=
  Prod.ext (Subtype.ext (Prod.ext rfl (radius_tort x.1.2))) rfl

theorem continuous_ofTort : Continuous fun z : ℝ × ℝ × ℝ ↦ ofTort d m z.1 z.2.1 z.2.2 := by
  refine Continuous.prodMk (Continuous.subtype_mk (continuous_fst.prodMk (continuous_radius.comp (continuous_fst.comp continuous_snd))) _) (continuous_snd.comp continuous_snd)

/-- The curves of the plane `(t, r)`, in the coordinates `t`, `ρ`. -/
theorem contMDiffOn_plane_iff {T P : ℝ → ℝ} {J : Set ℝ} : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) k (fun s ↦ (⟨(T s, radius d m (P s)), lt_radius (P s)⟩ : extPlane d m)) J ↔
    ContDiffOn ℝ k T J ∧ ContDiffOn ℝ k P J := by
  have hk : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  rw [← contMDiffOn_curve_opens_iff, contMDiffOn_iff_contDiffOn]
  constructor
  · intro h
    refine ⟨contDiff_fst.comp_contDiffOn h, ?_⟩
    exact ((contDiffOn_tort.of_le hk).comp (contDiff_snd.comp_contDiffOn h) fun s _ ↦ lt_radius (P s)).congr fun s _ ↦ (tort_radius (P s)).symm
  · rintro ⟨h1, h2⟩
    exact h1.prodMk ((contDiff_radius.of_le hk).comp_contDiffOn h2)

/-- **The future timelike segments in the coordinates `t`, `ρ = r^*(r)`, `φ`**: `t′ > 0` and `ρ′² + f(ρ)² φ′² < t′²`, `f = r D^{-1/2}`. -/
theorem isTimelikeSegment_ofTort_iff (hk : k ≠ 0) (hab : a < b) {T P Φ : ℝ → ℝ} : (planeLineTime d m).IsTimelikeSegment k (fun s ↦ ofTort d m (T s) (P s) (Φ s)) a b ↔
    (ContDiffOn ℝ k T (Icc a b) ∧ ContDiffOn ℝ k P (Icc a b) ∧ ContDiffOn ℝ k Φ (Icc a b)) ∧ ∀ s ∈ Icc a b, 0 < derivWithin T (Icc a b) s ∧
      derivWithin P (Icc a b) s ^ 2 + (optRadius d m (P s) * derivWithin Φ (Icc a b) s) ^ 2 < derivWithin T (Icc a b) s ^ 2 := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  refine (WarpedProduct.isTimelikeSegment_line_iff (β := fun s ↦ (⟨(T s, radius d m (P s)), lt_radius (P s)⟩ : extPlane d m)) (θ := Φ) hk' hab).trans ?_
  rw [TimeOrientation.IsTimelikeSegment, contMDiffOn_plane_iff]
  -- the velocity in the plane
  have key : ContDiffOn ℝ k T (Icc a b) → ContDiffOn ℝ k P (Icc a b) → ∀ s ∈ Icc a b,
      (Metric.velocityOn (E := ℝ × ℝ) (fun s ↦ (⟨(T s, radius d m (P s)), lt_radius (P s)⟩ : extPlane d m)) (Icc a b) s : ℝ × ℝ) =
        (derivWithin T (Icc a b) s, D d m (radius d m (P s)) * derivWithin P (Icc a b) s) := fun h1 h2 s hs ↦ by
    refine (Metric.velocityOn_opens (E := ℝ × ℝ) (c := fun s ↦ (⟨(T s, radius d m (P s)), lt_radius (P s)⟩ : extPlane d m)) (J := Icc a b) (t := s)).symm.trans ?_
    refine (velocityOn_eq_derivWithin _ _ _).trans ?_
    exact ((h1.differentiableOn hk' s hs).hasDerivWithinAt.prodMk
      ((hasDerivAt_radius (P s)).comp_hasDerivWithinAt s (h2.differentiableOn hk' s hs).hasDerivWithinAt)).derivWithin (uniqueDiffOn_Icc hab s hs)
  -- the inequality
  have alg : ∀ (s T' P' Φ' : ℝ), (0 < T' ∧ (D d m (radius d m (P s)))⁻¹ * (D d m (radius d m (P s)) * P') ^ 2 < D d m (radius d m (P s)) * T' ^ 2) ∧
      radius d m (P s) ^ 2 * Φ' ^ 2 < -planeForm d m (T s, radius d m (P s)) (T', D d m (radius d m (P s)) * P') (T', D d m (radius d m (P s)) * P') ↔
        0 < T' ∧ P' ^ 2 + (optRadius d m (P s) * Φ') ^ 2 < T' ^ 2 := fun s T' P' Φ' ↦ by
    have hD := D_radius_pos (d := d) (m := m) (P s)
    rw [planeForm_apply, ← optRadius_sq]
    generalize optRadius d m (P s) = f
    dsimp only
    generalize D d m (radius d m (P s)) = Δ at hD
    have e1 : Δ⁻¹ * (Δ * P') ^ 2 = Δ * P' ^ 2 := by field_simp
    have e2 : -(-(Δ * (T' * T')) + Δ⁻¹ * (Δ * P' * (Δ * P'))) = Δ * (T' ^ 2 - P' ^ 2) := by field_simp; ring
    rw [e1, e2, mul_assoc, mul_lt_mul_iff_right₀ hD, mul_lt_mul_iff_right₀ hD, mul_pow]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by nlinarith [mul_nonneg (sq_nonneg f) (sq_nonneg Φ')]⟩, by linarith⟩
  have eq : ContDiffOn ℝ k T (Icc a b) → ContDiffOn ℝ k P (Icc a b) → ∀ s ∈ Icc a b,
      ((extPlaneTime d m).IsFutureTimelike (Metric.velocityOn (E := ℝ × ℝ) (fun s ↦ (⟨(T s, radius d m (P s)), lt_radius (P s)⟩ : extPlane d m)) (Icc a b) s) ∧
        radius d m (P s) ^ 2 * derivWithin Φ (Icc a b) s ^ 2 < -(extPlaneMetric d m).form ⟨(T s, radius d m (P s)), lt_radius (P s)⟩
          (Metric.velocityOn (E := ℝ × ℝ) (fun s ↦ (⟨(T s, radius d m (P s)), lt_radius (P s)⟩ : extPlane d m)) (Icc a b) s)
          (Metric.velocityOn (E := ℝ × ℝ) (fun s ↦ (⟨(T s, radius d m (P s)), lt_radius (P s)⟩ : extPlane d m)) (Icc a b) s) ↔
        0 < derivWithin T (Icc a b) s ∧
          derivWithin P (Icc a b) s ^ 2 + (optRadius d m (P s) * derivWithin Φ (Icc a b) s) ^ 2 < derivWithin T (Icc a b) s ^ 2) := fun h1 h2 s hs ↦ by
    refine Iff.trans (iff_of_eq (congrArg (fun v : ℝ × ℝ ↦ (extPlaneTime d m).IsFutureTimelike (x := ⟨(T s, radius d m (P s)), lt_radius (P s)⟩) v ∧
      radius d m (P s) ^ 2 * derivWithin Φ (Icc a b) s ^ 2 < -(extPlaneMetric d m).form ⟨(T s, radius d m (P s)), lt_radius (P s)⟩ v v) (key h1 h2 s hs))) ?_
    rw [extPlaneTime_isFutureTimelike_iff]
    exact alg s _ _ _
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
    exact ⟨⟨h1, h2, h4⟩, fun s hs ↦ (eq h1 h2 s hs).1 ⟨h3 s hs, h5 s hs⟩⟩
  · rintro ⟨⟨h1, h2, h4⟩, h5⟩
    exact ⟨⟨⟨h1, h2⟩, fun s hs ↦ ((eq h1 h2 s hs).2 (h5 s hs)).1⟩, h4, fun s hs ↦ ((eq h1 h2 s hs).2 (h5 s hs)).2⟩

/-- Convex combinations of `t` and `ρ` along two segments with the same `φ`. -/
theorem isTimelikeSegment_ofTort_combo (hk : k ≠ 0) (hab : a < b) {T₀ P₀ T₁ P₁ Φ : ℝ → ℝ} (h0 : (planeLineTime d m).IsTimelikeSegment k (fun s ↦ ofTort d m (T₀ s) (P₀ s) (Φ s)) a b)
    (h1 : (planeLineTime d m).IsTimelikeSegment k (fun s ↦ ofTort d m (T₁ s) (P₁ s) (Φ s)) a b) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (planeLineTime d m).IsTimelikeSegment k (fun s ↦ ofTort d m ((1 - u) * T₀ s + u * T₁ s) ((1 - u) * P₀ s + u * P₁ s) (Φ s)) a b := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := (isTimelikeSegment_ofTort_iff hk hab).1 h0
  obtain ⟨⟨b1, b2, -⟩, b4⟩ := (isTimelikeSegment_ofTort_iff hk hab).1 h1
  have hc : ∀ {A B : ℝ → ℝ}, ContDiffOn ℝ k A (Icc a b) → ContDiffOn ℝ k B (Icc a b) → ContDiffOn ℝ k (fun s ↦ (1 - u) * A s + u * B s) (Icc a b) ∧
      ∀ s ∈ Icc a b, derivWithin (fun s ↦ (1 - u) * A s + u * B s) (Icc a b) s = (1 - u) * derivWithin A (Icc a b) s + u * derivWithin B (Icc a b) s := fun hA hB ↦
    ⟨(contDiffOn_const.mul hA).add (contDiffOn_const.mul hB), fun s hs ↦ (((hA.differentiableOn hk' s hs).hasDerivWithinAt.const_mul (1 - u)).add
      ((hB.differentiableOn hk' s hs).hasDerivWithinAt.const_mul u)).derivWithin (uniqueDiffOn_Icc hab s hs)⟩
  refine (isTimelikeSegment_ofTort_iff hk hab).2 ⟨⟨(hc a1 b1).1, (hc a2 b2).1, a3⟩, fun s hs ↦ ?_⟩
  rw [(hc a1 b1).2 s hs, (hc a2 b2).2 s hs]
  obtain ⟨c1, c2⟩ := a4 s hs
  obtain ⟨c3, c4⟩ := b4 s hs
  have e : ∀ x y : ℝ, (x * y) ^ 2 = (x * |y|) ^ 2 := fun x y ↦ by rw [mul_pow, mul_pow, sq_abs]
  rw [e] at c2 c4 ⊢
  have hf := convexOn_optRadius (d := d) (m := m) |>.2 (mem_univ (P₀ s)) (mem_univ (P₁ s)) (sub_nonneg.2 hu.2) hu.1 (by ring)
  simp only [smul_eq_mul] at hf
  refine cone_convex (sub_nonneg.2 hu.2) hu.1 (by ring) c1 c3 c2 c4 (mul_nonneg (optRadius_pos _).le (abs_nonneg _)) ?_
  have := mul_le_mul_of_nonneg_right hf (abs_nonneg (derivWithin Φ (Icc a b) s))
  linarith

/-- **Two future-directed timelike curves of `(ℝ × ]r₊, ∞[) × ℝ` with the same ends and the same component `φ` are timelike homotopic.** -/
theorem timelikeHomotopic_of_snd_eq (hk : k ≠ 0) {c₀ c₁ : ℝ → extPlane d m × ℝ} (h0 : (planeLineTime d m).IsFutureDirectedCurve k (Icc 0 1) c₀)
    (h1 : (planeLineTime d m).IsFutureDirectedCurve k (Icc 0 1) c₁) (ha : c₀ 0 = c₁ 0) (hb : c₀ 1 = c₁ 1) (hφ : ∀ s ∈ Icc (0 : ℝ) 1, (c₀ s).2 = (c₁ s).2) :
    (planeLineTime d m).TimelikeHomotopic k c₀ c₁ := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  have h0' := (TimeOrientation.isFutureDirectedCurve_iff hk').1 h0
  have h1' := ((TimeOrientation.isFutureDirectedCurve_iff hk').1 h1).2
  set G : ℝ → ℝ → extPlane d m × ℝ := fun u s ↦ ofTort d m ((1 - u) * (c₀ s).1.1.1 + u * (c₁ s).1.1.1) ((1 - u) * tort d m (c₀ s).1.1.2 + u * tort d m (c₁ s).1.1.2) (c₀ s).2 with hG
  have e0 : ∀ s, ofTort d m (c₀ s).1.1.1 (tort d m (c₀ s).1.1.2) (c₀ s).2 = c₀ s := fun s ↦ ofTort_tort _
  have e1 : ∀ s ∈ Icc (0 : ℝ) 1, ofTort d m (c₁ s).1.1.1 (tort d m (c₁ s).1.1.2) (c₀ s).2 = c₁ s := fun s hs ↦ by rw [hφ s hs]; exact ofTort_tort _
  have hseg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ {x y : ℝ}, x < y → Icc x y ⊆ Icc 0 1 → (planeLineTime d m).IsTimelikeSegment k c₀ x y → (planeLineTime d m).IsTimelikeSegment k c₁ x y →
      (planeLineTime d m).IsTimelikeSegment k (G u) x y := fun u hu x y hxy hsub k0 k1 ↦
    isTimelikeSegment_ofTort_combo hk hxy (k0.congr fun s _ ↦ e0 s) (k1.congr fun s hs ↦ e1 s (hsub hs)) hu
  have hcurve : ∀ u ∈ Icc (0 : ℝ) 1, (planeLineTime d m).IsFutureDirectedCurve k (Icc 0 1) (G u) := fun u hu ↦ by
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
  have hend : ∀ (u : ℝ) (s : ℝ), c₀ s = c₁ s → G u s = c₀ s := fun u s h ↦ by
    simp only [G, ← h]
    rw [← add_mul, ← add_mul, sub_add_cancel, one_mul, one_mul, e0]
  refine ⟨h0, h1, ha, hb, G, ?_, hcurve, fun u _ ↦ hend u 0 ha, fun u _ ↦ hend u 1 hb, fun s _ ↦ ?_, fun s hs ↦ ?_⟩
  · have hc0 : ContinuousOn (fun z : ℝ × ℝ ↦ c₀ z.2) (Icc 0 1 ×ˢ Icc 0 1) := (h0'.2.continuousOn hk').comp continuousOn_snd fun z hz ↦ hz.2
    have hc1 : ContinuousOn (fun z : ℝ × ℝ ↦ c₁ z.2) (Icc 0 1 ×ˢ Icc 0 1) := (h1'.continuousOn hk').comp continuousOn_snd fun z hz ↦ hz.2
    have ct : Continuous fun x : extPlane d m × ℝ ↦ x.1.1.1 := continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have cr : Continuous fun x : extPlane d m × ℝ ↦ tort d m x.1.1.2 := by
      have h2 : Continuous fun x : extPlane d m × ℝ ↦ x.1.1.2 := continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
      exact contDiffOn_tort.continuousOn.comp_continuous h2 fun x ↦ x.1.2
    have hu : ContinuousOn (fun z : ℝ × ℝ ↦ z.1) (Icc 0 1 ×ˢ Icc 0 1) := continuousOn_fst
    refine continuous_ofTort.comp_continuousOn (f := fun z : ℝ × ℝ ↦ ((1 - z.1) * (c₀ z.2).1.1.1 + z.1 * (c₁ z.2).1.1.1,
      (1 - z.1) * tort d m (c₀ z.2).1.1.2 + z.1 * tort d m (c₁ z.2).1.1.2, (c₀ z.2).2)) ?_
    exact (((continuousOn_const.sub hu).mul (ct.comp_continuousOn hc0)).add (hu.mul (ct.comp_continuousOn hc1))).prodMk
      ((((continuousOn_const.sub hu).mul (cr.comp_continuousOn hc0)).add (hu.mul (cr.comp_continuousOn hc1))).prodMk (continuous_snd.comp_continuousOn hc0))
  · simp only [G, sub_zero, one_mul, zero_mul, add_zero, e0]
  · simp only [G, sub_self, zero_mul, one_mul, zero_add, e1 s hs]

/-- **A curve whose angle increases from `0` to `φ ≥ 0`, at the rate `κ φ` at least, is timelike homotopic to one whose angle is `φ s`.** -/
theorem exists_timelikeHomotopic_param (hk : k ≠ 0) {c : ℝ → extPlane d m × ℝ} (hc : (planeLineTime d m).IsFutureDirectedCurve k (Icc 0 1) c) {φ : ℝ} (hφ : 0 ≤ φ)
    (h0 : (c 0).2 = 0) (h1 : (c 1).2 = φ) (hκ : ∃ κ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → φ * (κ * (t - s)) ≤ (c t).2 - (c s).2) :
    ∃ c' : ℝ → extPlane d m × ℝ, (planeLineTime d m).TimelikeHomotopic k c c' ∧ ∀ s ∈ Icc (0 : ℝ) 1, (c' s).2 = φ * s := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨κ, hκ0, hκ⟩ := hκ
  rcases hφ.eq_or_lt with h | h
  · subst h
    refine ⟨c, ⟨hc, hc, rfl, rfl, fun _ ↦ c, ?_, fun _ _ ↦ hc, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, fun s hs ↦ ?_⟩
    · exact (((TimeOrientation.isFutureDirectedCurve_iff hk').1 hc).2.continuousOn hk').comp continuousOn_snd fun z hz ↦ hz.2
    · have k1 := hκ 0 i0 s hs hs.1
      have k2 := hκ s hs 1 i1 hs.2
      rw [h0] at k1; rw [h1] at k2
      linarith
  · have hpw : IsPiecewiseContMDiff ℝ k (Icc 0 1) fun s ↦ (c s).2 / φ :=
      ((TimeOrientation.isFutureDirectedCurve_iff hk').1 hc).2.isPiecewiseContMDiff.map_contMDiffOn (U := univ) (ψ := fun x : extPlane d m × ℝ ↦ x.2 / φ)
        ((contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ k fun x : ℝ ↦ x / φ)).comp WarpedProduct.contMDiff_snd).contMDiffOn (mapsTo_univ _ _)
    obtain ⟨σ, s1, s2, s3, s4, κ', hκ', s5⟩ := exists_inverse_time hk hpw hκ0 (fun s hs t ht hst ↦ by
      rw [← sub_div, le_div_iff₀ h, mul_comm]; exact hκ s hs t ht hst) (by rw [h0, zero_div]) (by rw [h1, div_self h.ne'])
    exact ⟨fun s ↦ c (σ s), TimeOrientation.timelikeHomotopic_comp_time hk' hc s1 hκ' s5 s2 s3, fun s hs ↦ ((div_eq_iff h.ne').1 (s4 s hs).2).trans (mul_comm _ _)⟩

/-- **The step in dimension `2 + 1`** (Step 2.5): two future-directed timelike curves of `((ℝ × ]r₊, ∞[) × ℝ, -D dt² + D⁻¹ dr² + r² dφ²)` with the same ends, whose angles increase from `0` to `φ ≥ 0`
at a rate `κ φ`, `κ > 0`, at least, are timelike homotopic. -/
theorem timelikeHomotopic_planeLine (hk : k ≠ 0) {c₀ c₁ : ℝ → extPlane d m × ℝ} (hc0 : (planeLineTime d m).IsFutureDirectedCurve k (Icc 0 1) c₀)
    (hc1 : (planeLineTime d m).IsFutureDirectedCurve k (Icc 0 1) c₁) (ha : c₀ 0 = c₁ 0) (hb : c₀ 1 = c₁ 1) {φ : ℝ} (hφ : 0 ≤ φ) (h0 : (c₀ 0).2 = 0) (h1 : (c₀ 1).2 = φ)
    (hκ0 : ∃ κ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → φ * (κ * (t - s)) ≤ (c₀ t).2 - (c₀ s).2)
    (hκ1 : ∃ κ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → φ * (κ * (t - s)) ≤ (c₁ t).2 - (c₁ s).2) : (planeLineTime d m).TimelikeHomotopic k c₀ c₁ := by
  obtain ⟨c₀', k0, l0⟩ := exists_timelikeHomotopic_param hk hc0 hφ h0 h1 hκ0
  obtain ⟨c₁', k1, l1⟩ := exists_timelikeHomotopic_param hk hc1 hφ (by rw [← ha]; exact h0) (by rw [← hb]; exact h1) hκ1
  have h2 := timelikeHomotopic_of_snd_eq hk k0.2.1 k1.2.1 (k0.2.2.1.symm.trans (ha.trans k1.2.2.1)) (k0.2.2.2.1.symm.trans (hb.trans k1.2.2.2.1)) fun s hs ↦ by rw [l0 s hs, l1 s hs]
  exact (k0.trans h2).trans k1.symm

/-- **Sbierski 1507.00601, Proposition 4.12**: the exterior of the Schwarzschild spacetime `(M_ext, g_ext)` is future one-connected, for every `d ≥ 3` and `m > 0`: two future-directed timelike curves with the same
ends are timelike homotopic with fixed ends (Definition 2.13). The curves are piecewise of class C^k, `k ≠ 0`; `k = ∞` in the paper. -/
theorem exterior_isFutureOneConnected (hk : k ≠ 0) : (extTime d m).IsFutureOneConnected k := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  rintro p q c₀ c₁ h0 h0p h0q h1 h1p h1q
  refine WarpedProduct.timelikeHomotopic_of_line (by have := hd.out; omega) hk' h0 h1 (h0p.trans h1p.symm) (h0q.trans h1q.symm) fun γ₀ γ₁ k0 k1 a0 a1 b0 b1 r0 r1 ↦ ?_
  exact timelikeHomotopic_planeLine hk k0 k1 (a0.trans a1.symm) (b0.trans b1.symm) (InnerProductGeometry.angle_nonneg _ _) (by rw [a0]) (by rw [b0]) r0 r1

/-- The same for the conformal metric `h_ext = D⁻¹ g_ext = -dt² + D⁻² dr² + (r²/D) γ̊`, for which the paper proves it (`:845–850`). -/
theorem optMetric_isFutureOneConnected (hk : k ≠ 0) : (optTime d m).IsFutureOneConnected k := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  intro p q c₀ c₁ h0 h0p h0q h1 h1p h1q
  rw [optTime_isFutureDirectedCurve_iff hk'] at h0 h1
  obtain ⟨-, -, ha, hb, Γ, hΓ⟩ := exterior_isFutureOneConnected hk p q c₀ c₁ h0 h0p h0q h1 h1p h1q
  exact ⟨(optTime_isFutureDirectedCurve_iff hk').2 h0, (optTime_isFutureDirectedCurve_iff hk').2 h1, ha, hb, Γ, hΓ.continuousOn,
    fun u hu ↦ (optTime_isFutureDirectedCurve_iff hk').2 (hΓ.futureDirected u hu), hΓ.source, hΓ.target, hΓ.eqOn_zero, hΓ.eqOn_one⟩

end Schwarzschild

end Lorentz
