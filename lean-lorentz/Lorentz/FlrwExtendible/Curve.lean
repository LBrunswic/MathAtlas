import Lorentz.FlrwHyperbolicInextendible

/-!
# How to prove that a spacetime is past extendible; smooth functions near a continuous one

Programme target T-loc-flrw-milne-extendible (`programme/roadmap.toml`; layer 3, model `flrw`), part 1. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the lines of
`references/sbierski/text/sbierski2023c.txt`, a text extraction.

* `Metric.isPiecewiseTimelikeCurve_of_contMDiffOn`: a curve of class C^n over a segment with timelike velocities is a timelike curve, with no time orientation.
* **`not_isPastCkInextendible_of_curve`**: a smooth injective isometric map `ι : N → M` between manifolds of the setting and one smooth timelike curve of `M` that leaves `ι(N)` at its end, run towards the past, are enough for
  `N` not to be past `C^k`-inextendible. The embedding, the frontier and the lift of the curve are proved.
* `WarpedProduct.exists_smooth_near`: a continuous function on `]0, ∞[` is as near as one wants to a smooth one (mathlib's partitions of unity).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the metric of `M` | of class C^k, `k` any; the metric of `N` of class C^l |
| `ι` smooth | ✓ carried: Definition 1.2 asks it (`:126–132`) |

## SCOPE (disclosed)

* The curve is asked smooth up to its end, and over `[-1, 0]`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module Function Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

section General

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {l k : ℕ∞} {τ : TimeOrientation gN} {c : ℝ → M}

/-- **A curve of class C^n over `[a, b]` with timelike velocities is a timelike curve**, no time orientation being given. -/
theorem Metric.isPiecewiseTimelikeCurve_of_contMDiffOn {n : ℕ∞ω} (hn : n ≠ 0) {a b : ℝ} (hab : a < b) (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E') n c (Icc a b))
    (hv : ∀ s ∈ Icc a b, gM.IsTimelike (Metric.velocityOn (E := E') c (Icc a b) s)) : gM.IsPiecewiseTimelikeCurve n (Icc a b) c where
  ordConnected := ordConnected_Icc
  nontrivial := ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩
  piecewise := ⟨fun t ht r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, hc.mono (Icc_subset_Icc hr.1 ht.2)⟩, fun t ht r hr htr ↦ ⟨r, ⟨htr, le_rfl⟩, hc.mono (Icc_subset_Icc ht.1 hr.2)⟩⟩
  timelike s hs _ := hv s hs
  corner s hs hl hr hne := by
    refine absurd ?_ hne
    obtain ⟨x, hx, hxs⟩ := hl
    obtain ⟨y, hy, hys⟩ := hr
    have h1 := (hc s hs).mdifferentiableWithinAt hn
    have e1 : Icc a b ∩ Iic s = Icc a s := by ext z; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
    have e2 : Icc a b ∩ Ici s = Icc s b := by ext z; exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hs.1.trans h.1, h.2⟩, h.1⟩⟩
    have u1 : UniqueDiffWithinAt ℝ (Icc a b ∩ Iic s) s := by rw [e1]; exact uniqueDiffOn_Icc (hx.1.trans_lt hxs) s ⟨(hx.1.trans_lt hxs).le, le_rfl⟩
    have u2 : UniqueDiffWithinAt ℝ (Icc a b ∩ Ici s) s := by
      have h2 : s < b := lt_of_lt_of_le hys hy.2
      rw [e2]; exact uniqueDiffOn_Icc h2 s ⟨le_rfl, h2.le⟩
    exact (Metric.velocityOn_subset (E := E') inter_subset_left h1 u1).trans (Metric.velocityOn_subset (E := E') inter_subset_left h1 u2).symm

/-- **How to prove that a spacetime is past extendible.** `ι : N → M` is a smooth injective isometric map of manifolds of the setting, of one dimension; `c` over `[-1, 0]` is a smooth timelike curve of `M`, in `ι(N)` but for its end
`c(0)`, and run towards the past at two of its times. Then `ι` is an extension and `c(0)` a past boundary point. -/
theorem not_isPastCkInextendible_of_curve (hS : IsSettingManifold E N) (hl : gN.IsCkMetric l) (hS' : IsSettingManifold E' M) (hk : gM.IsCkMetric k) (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ ι) (hinj : Injective ι)
    (hiso : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E) x), gM.val (ι x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x w) = gN.val x v w) (hdim : finrank ℝ E = finrank ℝ E')
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E') ∞ c (Icc (-1) 0)) (hv : ∀ s ∈ Icc (-1 : ℝ) 0, gM.IsTimelike (Metric.velocityOn (E := E') c (Icc (-1) 0) s)) (h0 : c 0 ∉ range ι) (hr : ∀ s ∈ Ico (-1 : ℝ) 0, c s ∈ range ι)
    (hpast : ∀ x y, ι x = c (-1) → ι y = c (-1 / 2) → ¬ τ.causality.lt ⊤ x y) : ¬ TimeOrientation.IsPastCkInextendible.{_, u', _, v'} τ l k := fun H ↦ by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  haveI := hS.finiteDimensional
  haveI := hS'.finiteDimensional
  haveI := hS.smooth
  haveI := hS'.smooth
  have hI : gN.IsIsometricMap gM ι := ⟨hι.of_le (by simp), hiso⟩
  have hemb : IsOpenEmbedding ι := hI.isOpenEmbedding hdim hinj
  have hfr : c 0 ∈ frontier (range ι) := by
    rw [hemb.isOpen_range.frontier_eq]
    refine ⟨?_, h0⟩
    have h1 : ContinuousWithinAt c (Ico (-1) 0) 0 := (hc.continuousOn 0 (by norm_num)).mono Ico_subset_Icc_self
    exact closure_mono (show c '' Ico (-1) 0 ⊆ range ι from image_subset_iff.2 hr) (h1.mem_closure_image (by rw [closure_Ico (by norm_num)]; norm_num))
  have X : τ.IsExtensionOfClass gM l k ι := ⟨hS, hl, hS', hι, hemb.isEmbedding, hiso, ⟨_, hfr⟩, hdim, hk⟩
  have hT := Metric.isPiecewiseTimelikeCurve_of_contMDiffOn hn (by norm_num : (-1 : ℝ) < 0) hc hv
  have hne : (Ico (-1 : ℝ) 0).Nontrivial := ⟨-1, by norm_num, -1 / 2, by norm_num, by norm_num⟩
  obtain ⟨γ, hγ, he⟩ := hI.exists_lift hdim hinj hn hι (hT.mono hn Ico_subset_Icc_self ordConnected_Ico hne) hr
  have h1 : (-1 : ℝ) ∈ Ico (-1 : ℝ) 0 := by norm_num
  have h2 : (-1 / 2 : ℝ) ∈ Ico (-1 : ℝ) 0 := by norm_num
  have hp : c 0 ∈ τ.pastBoundary gM ι := TimeOrientation.mem_futureBoundary_of_isPiecewiseTimelikeCurve hfr hT rfl
    ((TimeOrientation.isFutureDirectedCurve_iff hn).2 ⟨hne, ((Metric.isPiecewiseTimelikeCurve_iff _ hn).1 hγ).2.resolve_left fun h3 ↦
      hpast _ _ (he h1).symm (he h2).symm (h3.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) h1 h2 (by norm_num))⟩) he
  rw [H _ _ _ _ X] at hp
  exact hp

end General

namespace WarpedProduct

/-- **A continuous function on `]0, ∞[` is as near as one wants to a smooth one**: `|b - a| < ε`, `ε > 0` continuous. -/
theorem exists_smooth_near {a ε : ℝ → ℝ} (ha : ContinuousOn a posLine) (hε : ContinuousOn ε posLine) (hε0 : ∀ t ∈ posLine, 0 < ε t) :
    ∃ b : ℝ → ℝ, ContDiffOn ℝ ∞ b posLine ∧ ∀ t ∈ posLine, |b t - a t| < ε t := by
  have ha' : Continuous fun t : posLine ↦ a t := continuousOn_iff_continuous_restrict.1 ha
  have hε' : Continuous fun t : posLine ↦ ε t := continuousOn_iff_continuous_restrict.1 hε
  classical
  haveI : LocallyCompactSpace posLine := posLine.isOpen.locallyCompactSpace
  haveI : SigmaCompactSpace posLine := inferInstance
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞)) (I := 𝓘(ℝ, ℝ)) (M := posLine) (t := fun t : posLine ↦ Metric.ball (a t) (ε t)) (fun t ↦ convex_ball _ _) fun t ↦
    ⟨a t, by
      have h1 : Continuous fun s : posLine ↦ dist (a t) (a s) := continuous_const.dist ha'
      exact h1.continuousAt.eventually_lt hε'.continuousAt (by simpa using hε0 t t.2)⟩
  let G : ℝ → ℝ := fun t ↦ if h : t ∈ posLine then g ⟨t, h⟩ else 0
  have hG : ∀ t : posLine, G t = g t := fun t ↦ dif_pos t.2
  refine ⟨G, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : posLine ↦ G s) ⟨t, ht⟩ := (g.contMDiff ⟨t, ht⟩).congr_of_eventuallyEq (.of_forall hG)
    exact (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_subtype_iff (U := posLine) (x := ⟨t, ht⟩)).1 h1)).contDiffWithinAt
  · have h1 := hg ⟨t, ht⟩
    rw [← hG ⟨t, ht⟩, Metric.mem_ball, Real.dist_eq] at h1
    exact h1

end WarpedProduct

end Lorentz
