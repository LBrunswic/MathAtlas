import Lorentz.FlrwHyperbolicModel
import Lorentz.PastBoundaryChart
import Lorentz.FlrwCausal

/-!
# The Milne spacetime `a(t) = t`, `K = -1`, is past extendible by Minkowski space

Programme target T-loc-flrw-hyperbolic-inextendible (`programme/roadmap.toml`; layer 3, model `flrw`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, footnote 12 (`:875–876`), which has the
isometric embedding in Minkowski space.

* `milne_isExtensionOfClass`: `(t, x) ↦ t (√(1 + |x|²), x)` is an extension of `]0, ∞[ × ℍ`, `-dt² + t² g_ℍ`, by Minkowski space, in the sense of Definition 1.2, smooth.
* **`milne_not_isPastCkInextendible`**: the origin is a past boundary point, reached by the observer at rest; so this spacetime is not past `C⁰`-inextendible.
* `milne_growth`: `a(t) exp ∫_t^1 dt'/a = 1` for `a(t) = t`: the last hypothesis of Theorem 1.6 is the only one that fails.

The extendibility for `a(t) exp ∫_t^1 dt'/a → c ∈ ]0, ∞[` in general (Galloway and Ling) is in `Lorentz.FlrwExtendible`; there the metric of the extension is only continuous, here it is smooth.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe w

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (V) in
/-- The Milne spacetime: `]0, ∞[ × ℍ` with `-dt² + t² g_ℍ`, time-oriented by `∂_t`. -/
abbrev milneTime : TimeOrientation (flrwMetric posLine (hypMetric V) (a := id) continuousOn_id fun _ ht ↦ ht) := flrwHyp V (a := id) continuousOn_id fun _ ht ↦ ht

/-- `a(t) exp ∫_t^1 dt'/a = 1` for `a(t) = t`, so it does not tend to `∞`. -/
theorem milne_growth : (∀ t > 0, id t * Real.exp (flrwConformalTime id t 1) = 1) ∧ ¬ Tendsto (fun t ↦ id t * Real.exp (flrwConformalTime id t 1)) (𝓝[>] (0 : ℝ)) atTop := by
  have h : ∀ t > 0, id t * Real.exp (flrwConformalTime id t 1) = 1 := fun t ht ↦ by
    have h1 : flrwConformalTime id t 1 = -Real.log t := by
      simp only [flrwConformalTime, id]
      rw [integral_inv_of_pos ht one_pos, one_div, Real.log_inv]
    rw [h1, Real.exp_neg, Real.exp_log ht]
    exact mul_inv_cancel₀ (ne_of_gt ht)
  refine ⟨h, fun h1 ↦ ?_⟩
  obtain ⟨t, h2, h3⟩ := ((h1.eventually_gt_atTop 1).and self_mem_nhdsWithin).exists
  rw [h t h3] at h2; exact lt_irrefl _ h2

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem zero_mem_frontier_milne : (0 : ℝ × V) ∈ frontier (range (coneMap (V := V) (J := posLine) id 1)) := by
  have hr := (milne_isIsometricMap (V := V)).2.2.1
  have ho : IsOpen (range (coneMap (V := V) (J := posLine) id 1)) := by rw [hr]; exact isOpen_lt (by fun_prop) (by fun_prop)
  rw [ho.frontier_eq, hr]
  refine ⟨?_, fun h ↦ by simp at h⟩
  have h2 : Tendsto (fun s : ℝ ↦ ((s, 0) : ℝ × V)) (𝓝[>] 0) (𝓝 (0, 0)) := ((by fun_prop : Continuous fun s : ℝ ↦ ((s, 0) : ℝ × V)).tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto h2 (by filter_upwards [self_mem_nhdsWithin] with s hs; simpa using hs)

/-- **Minkowski space extends the Milne spacetime**, `d ≥ 1`, with metrics of every class. -/
theorem milne_isExtensionOfClass (hd : 1 ≤ finrank ℝ V) (l k : ℕ∞) : (milneTime V).IsExtensionOfClass (minkowski V) l k (coneMap id 1) := by
  have h0 : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (id : ℝ → ℝ) posLine := contDiffOn_id
  have hp : ∀ t ∈ posLine, 0 < (id : ℝ → ℝ) t := fun _ ht ↦ ht
  let e := coneDiffeo V ordConnected_posLine continuousOn_id hp one_mem_posLine h0
  have hf : 2 ≤ finrank ℝ (ℝ × V) := by rw [finrank_prod, finrank_self]; omega
  have hiso := (milne_isIsometricMap (V := V)).1
  have hsm : ContMDiff 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) ∞ (coneMap (V := V) (J := posLine) id 1) := fun z ↦ (contMDiffAt_opens_val_comp_iff.2 (e.contMDiff z)).of_le le_self_add
  have hemb : IsEmbedding (coneMap (V := V) (J := posLine) id 1) := IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding
  exact ⟨⟨inferInstance, inferInstance, inferInstance, hf⟩, flrwMetric_isCkMetric _ _ (isCkForm_hypMetric _) contDiffOn_id, ⟨inferInstance, inferInstance, inferInstance, hf⟩,
    hsm, hemb, hiso.val_mfderiv, ⟨_, zero_mem_frontier_milne⟩, rfl, minkowski_isCkMetric V _⟩

/-- **The origin of Minkowski space is a past boundary point of the Milne spacetime**: the observer at rest at `0`, run backwards, ends there. -/
theorem zero_mem_pastBoundary_milne (hd : 1 ≤ finrank ℝ V) : (0 : ℝ × V) ∈ (milneTime V).pastBoundary (minkowski V) (coneMap id 1) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have X := milne_isExtensionOfClass hd 0 0
  have hr := (milne_isIsometricMap (V := V)).2.2.1
  let σ := (minkowskiTime V).reverse
  have hseg : ∀ x y : ℝ, x < y → σ.IsTimelikeSegment ∞ (fun s : ℝ ↦ ((-s, 0) : ℝ × V)) x y := fun x y hxy ↦ by
    refine ⟨contMDiffOn_iff_contDiffOn.2 (by fun_prop), fun t ht ↦ ?_⟩
    have h1 : (Metric.velocityOn (E := ℝ × V) (fun s : ℝ ↦ ((-s, 0) : ℝ × V)) (Icc x y) t : ℝ × V) = (-1, 0) :=
      (velocityOn_eq_derivWithin _ _ _).trans ((((hasDerivAt_id t).neg).prodMk (hasDerivAt_const t (0 : V))).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hxy t ht))
    refine TimeOrientation.reverse_isFutureTimelike_iff.2 ((iff_of_eq (congrArg (fun v : ℝ × V ↦ (minkowskiTime V).IsFutureTimelike (x := (-t, 0)) (-v)) h1)).2 ?_)
    exact (minkowskiTime_isFutureTimelike_iff (x := (-t, 0)) (v := -((-1, 0) : ℝ × V))).2 (by simp)
  have h1 : σ.IsPiecewiseTimelike ∞ (Icc (-1) 0) (fun s : ℝ ↦ ((-s, 0) : ℝ × V)) :=
    ⟨ordConnected_Icc, fun t _ r _ hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, hseg r t hrt⟩, fun t _ r _ hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, hseg t r hrt⟩⟩
  have hT : ∀ {I : Set ℝ}, I ⊆ Icc (-1) 0 → I.OrdConnected → I.Nontrivial → (minkowski V).IsPiecewiseTimelikeCurve ∞ I (fun s : ℝ ↦ ((-s, 0) : ℝ × V)) := fun hI ho hne ↦
    (Metric.isPiecewiseTimelikeCurve_iff σ hn).2 ⟨hne, .inl (h1.mono hI ho)⟩
  have hne : (Ico (-1 : ℝ) 0).Nontrivial := ⟨-1, by norm_num, -1 / 2, by norm_num, by norm_num⟩
  obtain ⟨γ, hγ, he⟩ := X.isIsometricMap.exists_lift rfl X.isEmbedding.injective hn X.contMDiff (hT Ico_subset_Icc_self ordConnected_Ico hne) fun s hs ↦ by
    rw [hr]; simpa using hs.2
  have hγt : ∀ s ∈ Ico (-1 : ℝ) 0, (γ s).1.1 = -s := fun s hs ↦ by
    have h2 := congrArg coneNorm (he hs)
    rw [coneNorm_coneMap, flrwRadius_id (γ s).1.2] at h2
    rw [← h2]
    simp [coneNorm, Real.sqrt_sq_eq_abs, abs_of_neg hs.2]
  refine TimeOrientation.mem_futureBoundary_of_isPiecewiseTimelikeCurve zero_mem_frontier_milne (hT subset_rfl ordConnected_Icc ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩) (by simp)
    ((TimeOrientation.isFutureDirectedCurve_iff hn).2 ⟨hne, ((Metric.isPiecewiseTimelikeCurve_iff _ hn).1 hγ).2.resolve_left fun h2 ↦ ?_⟩) he
  have h4 := flrwTime_lt_of_lt (h2.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) (show (-1 : ℝ) ∈ Ico (-1 : ℝ) 0 by norm_num) (show (-1 / 2 : ℝ) ∈ Ico (-1 : ℝ) 0 by norm_num) (by norm_num))
  rw [hγt _ (by norm_num), hγt _ (by norm_num)] at h4
  norm_num at h4

/-- **The Milne spacetime is not past `C^k`-inextendible**, for any `k`. -/
theorem milne_not_isPastCkInextendible (hd : 1 ≤ finrank ℝ V) (l k : ℕ∞) : ¬ TimeOrientation.IsPastCkInextendible.{_, w, _, w} (milneTime V) l k := fun H ↦ by
  have h := H _ _ _ _ (milne_isExtensionOfClass hd l k)
  have h1 := zero_mem_pastBoundary_milne hd
  rw [h] at h1; exact h1

end WarpedProduct

end Lorentz
