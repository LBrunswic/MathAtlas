import Lorentz.ChartDiameter
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Lengths, distances and diameters for a degenerate metric

Target T-loc-spacelike-diameter-finite (`programme/roadmap.toml`; layer 3, model C0). No label is marked. The metric that a continuous Lorentzian
metric induces on a Cauchy hypersurface is only continuous and may be degenerate, so mathlib's Riemannian distance does not apply. The definitions
here take any function `ℓ` on the tangent vectors, « the speed »:

* `arcLength ℓ c a b = ∫_a^b ℓ(c') ∈ [0, ∞]`; additive, unchanged by an affine change of time.
* `pathEDist ℓ S p q`: the infimum of the lengths of the **piecewise smooth curves of `S`** over `[0, 1]` from `p` to `q`; `∞` if there is none.
  Triangle inequality: `pathEDist_triangle`.
* `pathDiam ℓ S = sup_{p, q ∈ S} pathEDist ℓ S p q`.
* `pathDiam_univ_le_sum`: Step 1 of the proof of Theorem 5.3 of Sbierski, arXiv 1507.00601 (`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, `:1149–1166`).
* `pathDiam_image_le`: the diameter of an image, by a bound of the differential.
* For a normed space, `ℓ = ‖·‖` (`normSpeed`): `‖p - q‖` is at most the distance in `S`, with equality of the diameters for a convex `S`
  (`pathDiam_eq_ediam_of_convex`).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| Step 1: `Σ` connected | ✓ carried |
| Step 1: the sets of the cover open, in finite number | ✓ carried; they may be empty |
| `ℓ` absolutely homogeneous | ✓ asked for the triangle inequality |

## SCOPE (disclosed)

* At the corners of a curve the derivative in the integrand is 0; there are finitely many corners.
* `ℓ` is any function: for a wild `ℓ` the integral is a lower integral and has no meaning. For the induced metrics the integral is the one printed
  (`Metric.arcLength_inducedSpeed_eq`).
* The symmetry of the distance is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Lorentz

universe u v u' v'

/-! ## 1. Piecewise smooth curves -/

section Piecewise

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M' : Type v'} [TopologicalSpace M'] [ChartedSpace E' M']
  {n : ℕ∞ω} {c c' : ℝ → M} {I J : Set ℝ} {a b m : ℝ}

theorem IsPiecewiseContMDiff.congr (h : IsPiecewiseContMDiff E n I c) (hI : I.OrdConnected) (heq : EqOn c' c I) :
    IsPiecewiseContMDiff E n I c' :=
  ⟨fun t ht r hr hrt ↦ (h.left t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, ha.2.congr fun _ hx ↦
      heq (hI.out hr ht ⟨ha.1.1.trans hx.1, hx.2⟩)⟩,
    fun t ht r hr hrt ↦ (h.right t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, ha.2.congr fun _ hx ↦
      heq (hI.out ht hr ⟨hx.1, hx.2.trans ha.1.2⟩)⟩⟩

/-- A curve of class C^n is piecewise of class C^n. -/
theorem isPiecewiseContMDiff_of_contMDiffOn (hI : I.OrdConnected) (h : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c I) :
    IsPiecewiseContMDiff E n I c :=
  ⟨fun _ ht r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, h.mono (hI.out hr ht)⟩, fun _ ht r hr hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, h.mono (hI.out ht hr)⟩⟩

/-- The image by a map of class C^n. -/
theorem IsPiecewiseContMDiff.comp_contMDiffOn (h : IsPiecewiseContMDiff E n I c) (hI : I.OrdConnected) {f : M → M'} {O : Set M}
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') n f O) (hc : MapsTo c I O) : IsPiecewiseContMDiff E' n I fun t ↦ f (c t) :=
  ⟨fun t ht r hr hrt ↦ (h.left t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, hf.comp ha.2 fun _ hx ↦
      hc (hI.out hr ht ⟨ha.1.1.trans hx.1, hx.2⟩)⟩,
    fun t ht r hr hrt ↦ (h.right t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, hf.comp ha.2 fun _ hx ↦
      hc (hI.out ht hr ⟨hx.1, hx.2.trans ha.1.2⟩)⟩⟩

/-- An affine change of time of positive speed. -/
theorem IsPiecewiseContMDiff.comp_affine (h : IsPiecewiseContMDiff E n I c) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    IsPiecewiseContMDiff E n ((fun s ↦ k * s + d) ⁻¹' I) fun s ↦ c (k * s + d) := by
  have key : ∀ a b, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Icc a b) →
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n (fun s ↦ c (k * s + d)) (Icc ((a - d) / k) ((b - d) / k)) := by
    intro a b hc
    refine hc.comp (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) fun s hs ↦ ?_
    rw [mem_Icc, div_le_iff₀ hk, le_div_iff₀ hk] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hinv : ∀ t : ℝ, (k * t + d - d) / k = t := fun t ↦ by field_simp; ring
  constructor
  · intro t ht r hr hrt
    obtain ⟨a, ha, h1⟩ := h.left _ ht _ hr (show k * r + d < k * t + d by gcongr)
    refine ⟨(a - d) / k, ⟨by rw [le_div_iff₀ hk]; linarith [ha.1], by rw [div_lt_iff₀ hk]; linarith [ha.2]⟩, ?_⟩
    simpa only [hinv] using key _ _ h1
  · intro t ht r hr hrt
    obtain ⟨a, ha, h1⟩ := h.right _ ht _ hr (show k * t + d < k * r + d by gcongr)
    refine ⟨(a - d) / k, ⟨by rw [lt_div_iff₀ hk]; linarith [ha.1], by rw [div_le_iff₀ hk]; linarith [ha.2]⟩, ?_⟩
    simpa only [hinv] using key _ _ h1

/-- Two pieces, `[a, m]` and `[m, b]`. -/
theorem IsPiecewiseContMDiff.union_Icc (h : IsPiecewiseContMDiff E n (Icc a m) c)
    (h' : IsPiecewiseContMDiff E n (Icc m b) c) : IsPiecewiseContMDiff E n (Icc a b) c := by
  constructor
  · intro t ht r hr hrt
    rcases le_or_gt t m with h1 | h1
    · exact h.left t ⟨ht.1, h1⟩ r ⟨hr.1, hrt.le.trans h1⟩ hrt
    · obtain ⟨x, hx, h2⟩ := h'.left t ⟨h1.le, ht.2⟩ (max r m) ⟨le_max_right _ _, (max_lt hrt h1).le.trans ht.2⟩ (max_lt hrt h1)
      exact ⟨x, ⟨(le_max_left _ _).trans hx.1, hx.2⟩, h2⟩
  · intro t ht r hr hrt
    rcases lt_or_ge t m with h1 | h1
    · obtain ⟨x, hx, h2⟩ := h.right t ⟨ht.1, h1.le⟩ (min r m) ⟨ht.1.trans (lt_min hrt h1).le, min_le_right _ _⟩ (lt_min hrt h1)
      exact ⟨x, ⟨hx.1, hx.2.trans (min_le_left _ _)⟩, h2⟩
    · exact h'.right t ⟨h1, ht.2⟩ r ⟨h1.trans hrt.le, hr.2⟩ hrt

theorem IsPiecewiseContMDiff.continuousOn_Icc (hab : a < b) (h : IsPiecewiseContMDiff E n (Icc a b) c) : ContinuousOn c (Icc a b) := by
  intro t ht
  have hL : ContinuousWithinAt c (Icc a b ∩ Iic t) t := by
    rcases ht.1.eq_or_lt with h0 | h0
    · refine continuousWithinAt_singleton.mono fun x hx ↦ ?_
      exact le_antisymm hx.2 (h0 ▸ hx.1.1)
    · obtain ⟨r, hr, h1⟩ := h.left t ht a (left_mem_Icc.2 hab.le) h0
      refine (h1.continuousOn t ⟨hr.2.le, le_rfl⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr.2)] with x hx hx'
      exact ⟨le_of_lt hx', hx.2⟩
  have hR : ContinuousWithinAt c (Icc a b ∩ Ici t) t := by
    rcases ht.2.eq_or_lt with h0 | h0
    · refine continuousWithinAt_singleton.mono fun x hx ↦ ?_
      exact le_antisymm (h0 ▸ hx.1.2) hx.2
    · obtain ⟨r, hr, h1⟩ := h.right t ht b (right_mem_Icc.2 hab.le) h0
      refine (h1.continuousOn t ⟨le_rfl, hr.1.le⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.1)] with x hx hx'
      exact ⟨hx.2, le_of_lt hx'⟩
  refine (hL.union hR).mono fun x hx ↦ ?_
  rcases le_total x t with h1 | h1
  exacts [.inl ⟨hx, h1⟩, .inr ⟨hx, h1⟩]

theorem hasDerivAt_mul_add (k d s : ℝ) : HasDerivAt (fun s ↦ k * s + d) k s :=
  (((hasDerivAt_id s).const_mul k).add_const d).congr_deriv (mul_one k)

/-- The velocity after an affine change of time, differentiable or not. -/
theorem velocityOn_univ_comp_affine {k : ℝ} (hk : k ≠ 0) (c : ℝ → M) (d s : ℝ) :
    (Metric.velocityOn (E := E) (fun s ↦ c (k * s + d)) univ s : E) = k • (Metric.velocityOn (E := E) c univ (k * s + d) : E) := by
  by_cases h : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (k * s + d)
  · exact TimeOrientation.velocityOn_comp_of_hasDerivWithinAt (E := E) (φ := fun s ↦ k * s + d) h.mdifferentiableWithinAt
      (hasDerivAt_mul_add k d s).hasDerivWithinAt (mapsTo_univ _ _) uniqueDiffWithinAt_univ
  · have h' : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s ↦ c (k * s + d)) s := fun h1 ↦ h (by
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ ↦ (r - d) / k) (k * s + d) :=
        (by fun_prop : DifferentiableAt ℝ (fun r : ℝ ↦ (r - d) / k) (k * s + d)).mdifferentiableAt
      have e1 : (k * s + d - d) / k = s := by field_simp; ring
      have h3 := MDifferentiableAt.comp (k * s + d) (g := fun s ↦ c (k * s + d)) (by simpa only [e1] using h1) h2
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
      change c r = c (k * ((r - d) / k) + d)
      congr 1; field_simp; ring)
    unfold Metric.velocityOn
    rw [mfderivWithin_univ, mfderivWithin_univ, mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt h']
    exact (smul_zero k).symm

end Piecewise

/-! ## 2. Lengths and distances for a speed -/

section Length

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M' : Type v'} [TopologicalSpace M'] [ChartedSpace E' M']

/-- **The length** `∫_a^b ℓ(c'(t)) dt ∈ [0, ∞]` of a curve `c` for a function `ℓ` on the tangent vectors, « the speed ». For the
metric `ḡ`, possibly degenerate, `ℓ(v) = √ḡ(v, v)`. At the finitely many corners of a piecewise smooth curve the integrand has no meaning. -/
def arcLength (ℓ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x → ℝ) (c : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo a b, ENNReal.ofReal (ℓ (c t) (Metric.velocityOn (E := E) c univ t))

variable (E) in
/-- `c`, over `[0, 1]`, is a **piecewise smooth curve of `S` from `p` to `q`**. -/
structure IsPathIn (S : Set M) (p q : M) (c : ℝ → M) : Prop where
  piecewise : IsPiecewiseContMDiff E ∞ (Icc 0 1) c
  mapsTo : MapsTo c (Icc 0 1) S
  source : c 0 = p
  target : c 1 = q

/-- **The distance in `S`**: the infimum of the lengths of the piecewise smooth curves of `S` from `p` to `q`; `∞` if there is none. -/
def pathEDist (ℓ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x → ℝ) (S : Set M) (p q : M) : ℝ≥0∞ :=
  ⨅ (c : ℝ → M) (_ : IsPathIn E S p q c), arcLength ℓ c 0 1

/-- **The diameter of `S`** for this distance: `sup_{p, q ∈ S} inf_γ L(γ)`. -/
def pathDiam (ℓ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x → ℝ) (S : Set M) : ℝ≥0∞ :=
  ⨆ (p ∈ S) (q ∈ S), pathEDist ℓ S p q

variable {ℓ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x → ℝ} {S S' : Set M} {p q r : M} {c c' : ℝ → M} {a b m : ℝ}

theorem pathEDist_le (hc : IsPathIn E S p q c) : pathEDist ℓ S p q ≤ arcLength ℓ c 0 1 := iInf₂_le c hc

theorem le_pathEDist {K : ℝ≥0∞} (h : ∀ c, IsPathIn E S p q c → K ≤ arcLength ℓ c 0 1) : K ≤ pathEDist ℓ S p q := le_iInf₂ h

theorem exists_path_of_pathEDist_lt {K : ℝ≥0∞} (h : pathEDist ℓ S p q < K) : ∃ c, IsPathIn E S p q c ∧ arcLength ℓ c 0 1 < K := by
  simpa [pathEDist, iInf_lt_iff] using h

theorem pathEDist_le_pathDiam (hp : p ∈ S) (hq : q ∈ S) : pathEDist ℓ S p q ≤ pathDiam ℓ S :=
  le_iSup₂_of_le p hp (le_iSup₂_of_le q hq le_rfl)

theorem pathDiam_le {K : ℝ≥0∞} (h : ∀ p ∈ S, ∀ q ∈ S, pathEDist ℓ S p q ≤ K) : pathDiam ℓ S ≤ K :=
  iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ h p hp q hq

theorem IsPathIn.mono (h : IsPathIn E S p q c) (hS : S ⊆ S') : IsPathIn E S' p q c := ⟨h.1, h.2.mono_right hS, h.3, h.4⟩

/-- In a larger set the distance is smaller. (The diameter of a larger set can be smaller or larger.) -/
theorem pathEDist_anti (hS : S ⊆ S') : pathEDist ℓ S' p q ≤ pathEDist ℓ S p q :=
  le_pathEDist fun _ hc ↦ pathEDist_le (hc.mono hS)

/-- A set of finite diameter is connected by piecewise smooth curves. -/
theorem exists_isPathIn_of_pathDiam_lt_top (h : pathDiam ℓ S < ⊤) (hp : p ∈ S) (hq : q ∈ S) : ∃ c, IsPathIn E S p q c :=
  (exists_path_of_pathEDist_lt ((pathEDist_le_pathDiam (ℓ := ℓ) hp hq).trans_lt h)).imp fun _ h ↦ h.1

theorem isPreconnected_of_pathDiam_lt_top (h : pathDiam ℓ S < ⊤) : IsPreconnected S := by
  refine isPreconnected_of_forall_pair fun p hp q hq ↦ ?_
  obtain ⟨c, hc⟩ := exists_isPathIn_of_pathDiam_lt_top h hp hq
  exact ⟨c '' Icc 0 1, hc.mapsTo.image_subset, ⟨0, by simp, hc.source⟩, ⟨1, by simp, hc.target⟩,
    isPreconnected_Icc.image c (hc.piecewise.continuousOn_Icc zero_lt_one)⟩

theorem arcLength_congr (h : EqOn c' c (Ioo a b)) : arcLength ℓ c' a b = arcLength ℓ c a b := by
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h1 : c' =ᶠ[𝓝 t] c := by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using h hs
  have h2 : (Metric.velocityOn (E := E) c' univ t : E) = Metric.velocityOn (E := E) c univ t := by
    unfold Metric.velocityOn
    rw [mfderivWithin_univ, mfderivWithin_univ]
    exact congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) h1.mfderiv_eq
  have key : ∀ (x y : M) (v w : E), x = y → v = w → ENNReal.ofReal (ℓ x v) = ENNReal.ofReal (ℓ y w) := by
    rintro x _ v _ rfl rfl; rfl
  exact key _ _ _ _ (h ht) h2

/-- **The length is additive.** -/
theorem arcLength_add (ham : a ≤ m) (hmb : m ≤ b) : arcLength ℓ c a m + arcLength ℓ c m b = arcLength ℓ c a b := by
  unfold arcLength
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, setLIntegral_congr (Ioo_ae_eq_Ioc (a := m)), setLIntegral_congr (Ioo_ae_eq_Ioc (b := b) (a := a)),
    ← Ioc_union_Ioc_eq_Ioc ham hmb, lintegral_union measurableSet_Ioc]
  exact Set.disjoint_left.2 fun x hx hx' ↦ not_lt.2 hx.2 hx'.1

/-- `ℓ` is **absolutely homogeneous**, as a norm or `√ḡ(v, v)`. -/
def IsAbsHomogeneous (ℓ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x → ℝ) : Prop := ∀ (x : M) (k : ℝ) (v : E), ℓ x (k • v : E) = |k| * ℓ x v

/-- **The length does not depend on the parametrisation**, for an affine change of time. -/
theorem arcLength_comp_affine (hℓ : IsAbsHomogeneous ℓ) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    arcLength ℓ (fun s ↦ c (k * s + d)) a b = arcLength ℓ c (k * a + d) (k * b + d) := by
  have h1 : (fun s ↦ k * s + d) '' Ioo a b = Ioo (k * a + d) (k * b + d) := by
    ext x
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      exact ⟨by gcongr, by gcongr⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(x - d) / k, ⟨by rw [lt_div_iff₀ hk]; linarith, by rw [div_lt_iff₀ hk]; linarith⟩, by field_simp; ring⟩
  unfold arcLength
  rw [← h1, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo (f' := fun _ ↦ k)
    (fun x _ ↦ (hasDerivAt_mul_add k d x).hasDerivWithinAt)
    (fun x _ y _ hxy ↦ by simpa [hk.ne'] using hxy)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg k), ← hℓ]
  exact congrArg (fun v : E ↦ ENNReal.ofReal (ℓ (c (k * s + d)) v)) (velocityOn_univ_comp_affine hk.ne' c d s)

/-- **Concatenation of paths.** -/
theorem IsPathIn.exists_trans (hℓ : IsAbsHomogeneous ℓ) (hc : IsPathIn E S p r c) (hc' : IsPathIn E S r q c') :
    ∃ d, IsPathIn E S p q d ∧ arcLength ℓ d 0 1 = arcLength ℓ c 0 1 + arcLength ℓ c' 0 1 := by
  let d : ℝ → M := fun s ↦ if s ≤ 1 / 2 then c (2 * s + 0) else c' (2 * s + -1)
  have h1 : EqOn d (fun s ↦ c (2 * s + 0)) (Icc 0 (1 / 2)) := fun s hs ↦ if_pos hs.2
  have h2 : EqOn d (fun s ↦ c' (2 * s + -1)) (Icc (1 / 2) 1) := fun s hs ↦ by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]
      simp only [d, le_refl, if_true]
      rw [show (2 : ℝ) * (1 / 2) + 0 = 1 by norm_num, show (2 : ℝ) * (1 / 2) + -1 = 0 by norm_num, hc.target, hc'.source]
    · exact if_neg (not_le.2 h)
  have e1 : (fun s : ℝ ↦ 2 * s + 0) ⁻¹' Icc 0 1 = Icc 0 (1 / 2) := by
    ext s; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have e2 : (fun s : ℝ ↦ 2 * s + -1) ⁻¹' Icc 0 1 = Icc (1 / 2) 1 := by
    ext s; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have h3 := hc.piecewise.comp_affine two_pos 0
  have h4 := hc'.piecewise.comp_affine two_pos (-1)
  rw [e1] at h3
  rw [e2] at h4
  refine ⟨d, ⟨(h3.congr ordConnected_Icc h1).union_Icc (h4.congr ordConnected_Icc h2), ?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    rcases le_total s (1 / 2) with h | h
    · rw [h1 ⟨hs.1, h⟩]; exact hc.mapsTo ⟨by linarith [hs.1], by linarith⟩
    · rw [h2 ⟨h, hs.2⟩]; exact hc'.mapsTo ⟨by linarith, by linarith [hs.2]⟩
  · rw [h1 ⟨le_rfl, by norm_num⟩]; simpa using hc.source
  · rw [h2 ⟨by norm_num, le_rfl⟩, ← hc'.target]; norm_num
  · rw [← arcLength_add (m := 1 / 2) (by norm_num) (by norm_num), arcLength_congr (h1.mono Ioo_subset_Icc_self),
      arcLength_congr (h2.mono Ioo_subset_Icc_self), arcLength_comp_affine hℓ two_pos, arcLength_comp_affine hℓ two_pos]
    norm_num

/-- **The triangle inequality.** -/
theorem pathEDist_triangle (hℓ : IsAbsHomogeneous ℓ) : pathEDist ℓ S p q ≤ pathEDist ℓ S p r + pathEDist ℓ S r q := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
  obtain ⟨h1, h2⟩ := ENNReal.add_lt_top.1 hfin
  have hε' : ((ε / 2 : NNReal) : ℝ≥0∞) ≠ 0 := by simpa using hε.ne'
  obtain ⟨c, hc, hc1⟩ := exists_path_of_pathEDist_lt (ENNReal.lt_add_right h1.ne hε')
  obtain ⟨c', hc', hc1'⟩ := exists_path_of_pathEDist_lt (ENNReal.lt_add_right h2.ne hε')
  obtain ⟨d, hd, hd1⟩ := hc.exists_trans hℓ hc'
  calc pathEDist ℓ S p q ≤ arcLength ℓ d 0 1 := pathEDist_le hd
    _ = arcLength ℓ c 0 1 + arcLength ℓ c' 0 1 := hd1
    _ ≤ (pathEDist ℓ S p r + (ε / 2 : NNReal)) + (pathEDist ℓ S r q + (ε / 2 : NNReal)) := add_le_add hc1.le hc1'.le
    _ = pathEDist ℓ S p r + pathEDist ℓ S r q + ε := by
      rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]

/-- **Step 1 of the proof of Theorem 5.3** (Sbierski 1507.00601, `:1149–1166`): the diameter of a connected space is at most the sum of the
diameters of the sets of a finite open cover. An empty set of the cover does no harm. -/
theorem pathDiam_univ_le_sum [PreconnectedSpace M] (hℓ : IsAbsHomogeneous ℓ) {K : Type*} [Fintype K] {V : K → Set M}
    (hV : ∀ k, IsOpen (V k)) (hcov : ⋃ k, V k = univ) : pathDiam ℓ univ ≤ ∑ k, pathDiam ℓ (V k) := by
  classical
  -- the finite sets of indices for which the claim holds
  let P : Finset K → Prop := fun s ↦ ∀ p ∈ ⋃ k ∈ s, V k, ∀ q ∈ ⋃ k ∈ s, V k, pathEDist ℓ univ p q ≤ ∑ k ∈ s, pathDiam ℓ (V k)
  have hone : ∀ k, ∀ p ∈ V k, ∀ q ∈ V k, pathEDist ℓ univ p q ≤ pathDiam ℓ (V k) := fun k p hp q hq ↦
    (pathEDist_anti (subset_univ _)).trans (pathEDist_le_pathDiam hp hq)
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact pathDiam_le fun p ↦ (hM.false p).elim
  obtain ⟨k₀, hk₀⟩ : ∃ k, x₀ ∈ V k := mem_iUnion.1 (hcov ▸ mem_univ x₀)
  let Fam : Finset (Finset K) := Finset.univ.filter fun s ↦ k₀ ∈ s ∧ P s
  have hne : Fam.Nonempty := ⟨{k₀}, by
    simp only [Fam, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, P, Finset.sum_singleton,
      iUnion_iUnion_eq_left]
    exact hone k₀⟩
  obtain ⟨s, hs, hmax⟩ := Fam.exists_max_image Finset.card hne
  obtain ⟨-, hk₀s, hPs⟩ := Finset.mem_filter.1 hs
  have hU : (⋃ k ∈ s, V k) = univ := by
    by_contra hUne
    set U := ⋃ k ∈ s, V k with hUdef
    set W := ⋃ k ∈ sᶜ, V k with hWdef
    have hUo : IsOpen U := isOpen_biUnion fun k _ ↦ hV k
    have hWo : IsOpen W := isOpen_biUnion fun k _ ↦ hV k
    have hUW : U ∪ W = univ := by
      refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov ▸ mem_univ x)
      by_cases h : k ∈ s
      exacts [.inl (mem_biUnion h hk), .inr (mem_biUnion (Finset.mem_compl.2 h) hk)]
    obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem U).1 hUne
    obtain ⟨z, -, hzU, hzW⟩ := isPreconnected_univ U W hUo hWo hUW.ge ⟨x₀, mem_univ _, mem_biUnion hk₀s hk₀⟩
      ⟨y, mem_univ _, ((hUW ▸ mem_univ y : y ∈ U ∪ W)).resolve_left hy⟩
    obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hzW
    have hks := Finset.mem_compl.1 hk
    have hins : insert k s ∈ Fam := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_of_mem hk₀s, fun p hp q hq ↦ ?_⟩
      rw [Finset.set_biUnion_insert] at hp hq
      rw [Finset.sum_insert hks]
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exact (hone k p hp q hq).trans le_self_add
      · exact (pathEDist_triangle hℓ (r := z)).trans (add_le_add (hone k p hp z hzk) (hPs z hzU q hq))
      · rw [add_comm]
        exact (pathEDist_triangle hℓ (r := z)).trans (add_le_add (hPs p hp z hzU) (hone k z hzk q hq))
      · exact (hPs p hp q hq).trans le_add_self
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hks] at this
    omega
  refine pathDiam_le fun p _ q _ ↦ (hPs p (hU ▸ mem_univ p) q (hU ▸ mem_univ q)).trans ?_
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le

/-! ## 3. Lengths under a map -/

variable {ℓ' : ∀ x : M', TangentSpace 𝓘(ℝ, E') x → ℝ} {f : M → M'} {O : Set M} {K : NNReal}

/-- A map that multiplies the speed of the vectors by at most `K` multiplies the lengths by at most `K`. -/
theorem arcLength_comp_le (hO : IsOpen O) (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f O)
    (hK : ∀ x ∈ O, ∀ v : E, ℓ' (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) ≤ K * ℓ x v) (hab : a < b)
    (hc : IsPiecewiseContMDiff E ∞ (Icc a b) c) (hcO : MapsTo c (Icc a b) O) :
    arcLength ℓ' (fun t ↦ f (c t)) a b ≤ K * arcLength ℓ c a b := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨D, hD, h1⟩ := hc.exists_finite hn hab
  unfold arcLength
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae ?_
  have h2 : ∀ᵐ t : ℝ, t ∉ D := hD.countable.ae_notMem volume
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae h2] with t ht htD
  have hct := hcO (Ioo_subset_Icc_self ht)
  have h3 := velocityOn_map ((hf.contMDiffAt (hO.mem_nhds hct)).mdifferentiableAt hn) (h1 t ht htD).mdifferentiableWithinAt
    (uniqueDiffWithinAt_univ (𝕜 := ℝ) (x := t))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (p := (K : ℝ)) K.2]
  refine ENNReal.ofReal_le_ofReal ?_
  exact (congrArg (fun v : E' ↦ ℓ' (f (c t)) v) h3).trans_le (hK _ hct _)

theorem IsPathIn.map (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f S) (hc : IsPathIn E S p q c) : IsPathIn E' (f '' S) (f p) (f q) fun t ↦ f (c t) :=
  ⟨hc.piecewise.comp_contMDiffOn ordConnected_Icc hf hc.mapsTo, fun _ ht ↦ mem_image_of_mem f (hc.mapsTo ht), congrArg f hc.source,
    congrArg f hc.target⟩

/-- **The diameter of the image of an open set** by a smooth map that multiplies the speeds by at most `K > 0`. (For `K = 0` and `S` not
connected by curves the bound would be `0 · ∞ = 0`.) -/
theorem pathDiam_image_le (hK0 : K ≠ 0) (hS : IsOpen S) (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f S)
    (hK : ∀ x ∈ S, ∀ v : E, ℓ' (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) ≤ K * ℓ x v) :
    pathDiam ℓ' (f '' S) ≤ K * pathDiam ℓ S := by
  refine pathDiam_le ?_
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  refine le_trans ?_ (mul_le_mul_right (pathEDist_le_pathDiam hp hq) (K : ℝ≥0∞))
  unfold pathEDist
  have h0 : (K : ℝ≥0∞) ≠ 0 := by simpa using hK0
  rw [ENNReal.mul_iInf_of_ne h0 ENNReal.coe_ne_top]
  refine le_iInf fun c ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h0 ENNReal.coe_ne_top]
  exact le_iInf fun hc ↦ (iInf₂_le _ (hc.map hf)).trans (arcLength_comp_le hS hf hK zero_lt_one hc.piecewise hc.mapsTo)

end Length

/-! ## 4. The Euclidean distance -/

section Norm

variable {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]

variable (G) in
/-- The speed of a normed space: `‖v‖`. For `ℝ^d` it gives « the Euclidean metric `e` ». -/
def normSpeed : ∀ x : G, TangentSpace 𝓘(ℝ, G) x → ℝ := fun _ v ↦ @norm G _ v

theorem isAbsHomogeneous_normSpeed : IsAbsHomogeneous (E := G) (normSpeed G) := fun _ k v ↦ (norm_smul k v : ‖k • v‖ = ‖k‖ * ‖v‖)

/-- **The straight line is the shortest curve.** -/
theorem enorm_sub_le_arcLength [FiniteDimensional ℝ G] {c : ℝ → G} {a b : ℝ} (hab : a < b) (hc : IsPiecewiseContMDiff G ∞ (Icc a b) c) :
    ‖c b - c a‖ₑ ≤ arcLength (normSpeed G) c a b := by
  obtain ⟨D, hD, h1⟩ := hc.exists_finite (by simp) hab
  have hvel : ∀ t, (Metric.velocityOn (E := G) c univ t : G) = deriv c t := fun t ↦ by
    rw [velocityOn_eq_derivWithin, derivWithin_univ]
  have hL : arcLength (normSpeed G) c a b = ∫⁻ t in Ioo a b, ‖deriv c t‖ₑ := by
    refine lintegral_congr fun t ↦ ?_
    rw [← ofReal_norm]
    exact congrArg (fun v : G ↦ ENNReal.ofReal ‖v‖) (hvel t)
  haveI : CompleteSpace G := FiniteDimensional.complete ℝ G
  haveI : ProperSpace G := FiniteDimensional.proper ℝ G
  rw [hL]
  by_cases hfin : ∫⁻ t in Ioo a b, ‖deriv c t‖ₑ = ⊤
  · rw [hfin]; exact le_top
  have hcont := hc.continuousOn_Icc hab
  have hd : ∀ t ∈ Ioo a b \ D, HasDerivAt c (deriv c t) t := fun t ht ↦
    (h1 t ht.1 ht.2).differentiableAt.hasDerivAt
  have hmeas : AEStronglyMeasurable (deriv c) (volume.restrict (Ioo a b)) := aestronglyMeasurable_deriv c _
  have hint : IntervalIntegrable (deriv c) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    exact ⟨hmeas, lt_top_iff_ne_top.2 hfin⟩
  have h2 := integral_eq_of_hasDerivAt_off_countable_of_le c (deriv c) hab.le hD.countable hcont hd hint
  rw [← h2, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  exact enorm_integral_le_lintegral_enorm _

theorem edist_le_pathEDist [FiniteDimensional ℝ G] {S : Set G} {p q : G} : edist p q ≤ pathEDist (normSpeed G) S p q :=
  le_pathEDist fun c hc ↦ by
    have := enorm_sub_le_arcLength zero_lt_one hc.piecewise
    rwa [hc.source, hc.target, ← edist_eq_enorm_sub, edist_comm] at this

theorem ediam_le_pathDiam [FiniteDimensional ℝ G] {S : Set G} : _root_.Metric.ediam S ≤ pathDiam (normSpeed G) S :=
  _root_.Metric.ediam_le_iff.2 fun _ hp _ hq ↦ edist_le_pathEDist.trans (pathEDist_le_pathDiam hp hq)

/-- **In a convex set the two diameters are equal**: the one of curves in `S`, and `sup ‖p - q‖`. -/
theorem pathDiam_eq_ediam_of_convex [FiniteDimensional ℝ G] {S : Set G} (hS : Convex ℝ S) : pathDiam (normSpeed G) S = _root_.Metric.ediam S := by
  refine le_antisymm (pathDiam_le fun p hp q hq ↦ le_trans ?_ (_root_.Metric.edist_le_ediam_of_mem hp hq)) ediam_le_pathDiam
  let c : ℝ → G := fun t ↦ p + t • (q - p)
  have hc : IsPathIn G S p q c := by
    refine ⟨isPiecewiseContMDiff_of_contMDiffOn ordConnected_Icc (contMDiffOn_iff_contDiffOn.2 (by fun_prop)), fun t ht ↦ ?_,
      by simp [c], by simp [c]⟩
    have := hS hp hq (sub_nonneg.2 ht.2) ht.1 (by ring)
    convert this using 1
    simp only [c, smul_sub, sub_smul, one_smul]; abel
  refine (pathEDist_le hc).trans (le_of_eq ?_)
  have h1 : ∀ t, ENNReal.ofReal (normSpeed G (c t) (Metric.velocityOn (E := G) c univ t)) = edist p q := fun t ↦ by
    have h2 : (Metric.velocityOn (E := G) c univ t : G) = q - p := by
      rw [velocityOn_eq_derivWithin, derivWithin_univ]
      exact ((((hasDerivAt_id t).smul_const (q - p)).const_add p).congr_deriv (one_smul ℝ _)).deriv
    rw [edist_comm, edist_eq_enorm_sub, ← ofReal_norm]
    exact congrArg (fun v : G ↦ ENNReal.ofReal ‖v‖) h2
  unfold arcLength
  simp only [h1]
  simp

end Norm

end Lorentz
