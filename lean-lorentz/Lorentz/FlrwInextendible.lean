import Lorentz.PastBoundaryChart
import Lorentz.FlrwCausal
import Lorentz.FlrwOneConnected
import Lorentz.ChronalPolygons

/-!
# Closed FLRW spacetimes without particle horizons are past C⁰-inextendible (Sbierski 2312.07443, Theorem 1.5)

Programme target T-loc-flrw-c0-inextendible (`programme/roadmap.toml`; layer 3, model `flrw`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the lines of
`references/sbierski/text/sbierski2023c.txt`, read against the PDF (pages 2 and 3).

> **Theorem 1.5.** Let d ≥ 2. Consider the class of (d + 1)-dimensional FLRW spacetimes without particle horizons and with K = +1 as defined above. Each such spacetime (M, g) is past C⁰-inextendible. (`:151–152`)

* **`WarpedProduct.sbierski_theorem_1_5`**: the theorem as printed, on `]0, ∞[ × S^d`, `S^d` the unit sphere of `ℝ^{d+1}`. In one conjunction: the spacetime is a manifold of the setting, of dimension `d + 1`; its metric is of
  class C²; for the time orientation by `∂_t` it is past C⁰-inextendible. The first and the third clause are there because `IsPastCkInextendible` would hold for no reason
  without them; the second gives the dimension.
* `WarpedProduct.flrwSphere_isPastCkInextendible`: no extension of any class `C^k` has a past boundary point, for the unit sphere of any Euclidean space of dimension `n + 1`.
* `WarpedProduct.sbierski_theorem_1_5_instance`: `a(t) = t` has all the printed hypotheses.
* `WarpedProduct.dustScale_particleHorizons`: `a(t) = t^{2/3}` has particle horizons, so the theorem says nothing about it.
* `WarpedProduct.not_isPastCkInextendible_constScale`: for `a = 1`, which has particle horizons and does not tend to `0`, `]0, ∞[ × S^d` has a past boundary point in the static cylinder. So the conclusion is not empty.

## Hypothesis checklist

| paper | here |
|---|---|
| `d ≥ 2` (`:151`) | carried; used for the future one-connectedness. For `d = 1` the theorem is false (`:171–202`): `sbierski_theorem_1_5_dim`, in `Lorentz.FlrwLineExtendible` |
| `K = +1`: the simply connected complete geometry of curvature `1`, `M_K = S^d`, and no other topology (`:83–84`, footnote 1 at `:134–138`) | carried: the round unit sphere. No quotient of `S^d` is in the print, and none is here |
| `M = ]0, ∞[ × S^d`, `g = -dt² + a(t)² g_K` (`:113–114`) | carried: `flrwMetric posLine (roundMetric …)`. No other time interval is in the print |
| `a : ]0, ∞[ → ]0, ∞[` (`:115`) | carried |
| `a` at least C² (`:116`) | carried. It is used for `g ∈ C²`, and through it for the Cauchy slices and the passage from timelike to chronal curves |
| `a(t) → 0` for `t → 0` (`:115–116`) | ⚠ **not used, not asked** |
| `∂_t` future-directed (`:117`) | carried: `flrwTime` |
| no particle horizons, `∫₀¹ dt/a = ∞` (`:119–123`) | carried: `NoParticleHorizons` |
| `C⁰`-extension (Definition 1.2, `:126–132`), past boundary (1.3, `:142–146`), past `C⁰`-inextendible (1.4, `:147–150`) | carried: `IsExtensionOfClass` with `k = 0`, `pastBoundary`, `IsPastCkInextendible 2 0`. The extension is smooth, Hausdorff and second countable, its metric continuous; it has no time orientation and need not be connected |

## SCOPE (disclosed)

* Nothing is said about the future: `IsPastCkInextendible` is about `∂⁻ι(M)` only, for the time orientation by `∂_t`. The paper claims no more, and neither « `C⁰`-inextendible » (Definition 1.2) nor « future
  `C⁰`-inextendible » is stated here. If `∫^∞ a/√(1 + a²) dt = ∞` they have no `C⁰`-extension at all: `flrw_sphere_inextendible`, in `Lorentz.FlrwInextendibleBoth`.
* Without this condition, whether they have a `C⁰`-extension is not decided. By Lemma 1.8 of the paper (`TimeOrientation.IsExtensionOfClass.boundary_nonempty`, not used here) one would have a future boundary point.
* Not here: `K = -1` (Theorem 1.6, `Lorentz.FlrwHyperbolicInextendible`), and the extensions for `d = 1` (`:171–202`, `Lorentz.FlrwLineExtendible`). Other compact space forms are outside the theorem as printed; its proof needs a future one-connected spacetime.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module MeasureTheory Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v' w

namespace WarpedProduct

section General

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ} [Fact (finrank ℝ V = n + 1)] {a : ℝ → ℝ} {ha : ContinuousOn a posLine} {ha0 : ∀ t ∈ posLine, 0 < a t}

/-- `]0, ∞[ × S^n`, `n ≥ 1`, is a manifold of the setting: smooth, Hausdorff, second countable, of dimension at least two. -/
theorem isSettingManifold_flrwSphere (hn : 1 ≤ n) : IsSettingManifold (ℝ × EuclideanSpace ℝ (Fin n)) (posLine × Metric.sphere (0 : V) 1) := by
  haveI := finiteDimensional_of_fact V n
  exact ⟨inferInstance, inferInstance, inferInstance, by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin]; omega⟩

/-- **No extension of a closed FLRW spacetime without particle horizons has a past boundary point**, `n ≥ 2`, whatever the class `C^k` of its metric. The class `C^l` that `IsExtensionOfClass` asks of the metric of the
spacetime is any; for `l ≤ 2` the spacetime has it (`flrwMetric_isCkMetric`). -/
theorem flrwSphere_isPastCkInextendible (hn : 2 ≤ n) (haC : ContDiffOn ℝ 2 a posLine) (hH : NoParticleHorizons a) (l k : ℕ∞) :
    TimeOrientation.IsPastCkInextendible.{_, u', _, v'} (flrwSphere V n ha ha0) l k := by
  intro E' _ _ M _ _ _ gM ι X
  have h1 : 1 ≤ n := by omega
  have hS := flrwSphere_isCauchyHypersurface (V := V) (n := n) (ha := ha) (ha0 := ha0) haC h1 ⟨1, show (0 : ℝ) < 1 from one_pos⟩
  haveI := finiteDimensional_of_fact V n
  exact pastBoundary_eq_empty X (hS.isEmbeddedHypersurface.preperfect X.setting_source.two_le_finrank) hS.isMetOnce
    (flrwTime_futureOneConnected haC (isCkForm_roundMetric 2) (flrw_sphere_isFutureOneConnected ha ha0 one_ne_zero hn V)) (flrwSphere_globallyHyperbolic haC).1
    (flrwSphere_condA h1 hH haC) (flrwSphere_condB h1 hH haC)

end General

private theorem fact_dim (d : ℕ) : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) := ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_dim

/-- **Sbierski 2312.07443, Theorem 1.5.** Let `d ≥ 2` and let `a : ]0, ∞[ → ]0, ∞[` be of class C² with `∫₀¹ dt/a(t) = ∞`. The FLRW spacetime `(]0, ∞[ × S^d, -dt² + a(t)² g_{S^d})`, time-oriented by `∂_t`
(`flrwTime`), is past C⁰-inextendible: no extension of it with a continuous metric has a past boundary point. The conjunction says also that it is a smooth Hausdorff second countable manifold, of dimension `d + 1`, with a
metric of class C²; without this the inextendibility could hold for no reason. The printed `a(t) → 0` for `t → 0` is not needed. -/
theorem sbierski_theorem_1_5 {d : ℕ} (hd : 2 ≤ d) {a : ℝ → ℝ} (haC : ContDiffOn ℝ 2 a (Ioi 0)) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < a t) (hH : ∫⁻ t in Ioc 0 1, ENNReal.ofReal (a t)⁻¹ = ⊤) :
    IsSettingManifold (ℝ × EuclideanSpace ℝ (Fin d)) (posLine × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧ finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) = d + 1 ∧
      (flrwMetric posLine (roundMetric (EuclideanSpace ℝ (Fin (d + 1))) d) haC.continuousOn ha0).IsCkMetric 2 ∧
      TimeOrientation.IsPastCkInextendible.{0, u', 0, v'} (flrwTime posLine (roundMetric (EuclideanSpace ℝ (Fin (d + 1))) d) haC.continuousOn ha0) 2 0 :=
  ⟨isSettingManifold_flrwSphere (by omega), by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, add_comm], flrwMetric_isCkMetric _ _ (isCkForm_roundMetric 2) haC,
    flrwSphere_isPastCkInextendible hd haC hH 2 0⟩

/-- **An instance**: `a(t) = t` is smooth and positive on `]0, ∞[`, tends to `0` for `t → 0`, and `∫₀¹ dt/t = ∞`; so `(]0, ∞[ × S³, -dt² + t² g_{S³})` is past C⁰-inextendible. -/
theorem sbierski_theorem_1_5_instance : ContDiffOn ℝ 2 (id : ℝ → ℝ) (Ioi 0) ∧ (∀ t ∈ Ioi (0 : ℝ), 0 < (id : ℝ → ℝ) t) ∧ Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) ∧ NoParticleHorizons id ∧
    ∀ (ha : ContinuousOn (id : ℝ → ℝ) (Ioi (0 : ℝ))) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < (id : ℝ → ℝ) t),
      TimeOrientation.IsPastCkInextendible.{0, u', 0, v'} (flrwTime posLine (roundMetric (EuclideanSpace ℝ (Fin (3 + 1))) 3) ha ha0) 2 0 :=
  ⟨contDiffOn_id, fun _ ht ↦ ht, tendsto_id.mono_left nhdsWithin_le_nhds, noParticleHorizons_id, fun _ ha0 ↦ (sbierski_theorem_1_5 (d := 3) (by norm_num) contDiffOn_id ha0 noParticleHorizons_id).2.2.2⟩

/-- **The scale factor `t^{2/3}` has particle horizons**: `∫₀¹ t^{-2/3} dt < ∞`. Theorem 1.5 does not cover it. -/
theorem dustScale_particleHorizons : ¬ NoParticleHorizons fun t : ℝ ↦ t ^ (2 / 3 : ℝ) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (-(2 / 3) : ℝ)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have h2 : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (2 / 3 : ℝ))⁻¹ = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(2 / 3) : ℝ)) :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [Real.rpow_neg ht.1.le]
  rw [NoParticleHorizons, h2]
  exact ((hasFiniteIntegral_iff_ofReal (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using Real.rpow_nonneg ht.1.le _)).1 h1.2).ne

/-- The scale factor `1` has particle horizons. -/
theorem constScale_particleHorizons : ¬ NoParticleHorizons fun _ : ℝ ↦ 1 := by simp [NoParticleHorizons]

/-- **Not every closed spacetime of this form is past C⁰-inextendible**: for `a = 1`, which has particle horizons, the static cylinder `ℝ × S^d` extends `]0, ∞[ × S^d`, and `(0, q)` is a past boundary point, reached by the
observer at rest at `q`. So `IsPastCkInextendible` can fail for a metric of the setting, and Theorem 1.5 as it is stated here, without `a → 0`, is false without `NoParticleHorizons`. The scale factor `1` does not tend to `0`: this
is not an FLRW spacetime of the paper. -/
theorem not_isPastCkInextendible_constScale {d : ℕ} (hd : 1 ≤ d) (l : ℕ∞) :
    ¬ TimeOrientation.IsPastCkInextendible.{0, 0, 0, 0} (flrwTime posLine (roundMetric (EuclideanSpace ℝ (Fin (d + 1))) d) (a := fun _ ↦ 1) continuousOn_const fun _ _ ↦ one_pos) l 0 := by
  intro H
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨q₀⟩ : Nonempty (unitSph d) := (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin (d + 1))) (x := 0) (r := 1)).2 zero_le_one |>.to_subtype
  let ι : posLine × unitSph d → ℝ × unitSph d := Prod.map Subtype.val id
  have hr : range ι = {x | 0 < x.1} := by
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact y.1.2, fun hx ↦ ⟨(⟨x.1, hx⟩, x.2), rfl⟩⟩
  have hfr : ((0 : ℝ), q₀) ∈ frontier (range ι) := by
    have ho : IsOpen (range ι) := by rw [hr]; exact isOpen_lt continuous_const continuous_fst
    rw [ho.frontier_eq, hr]
    refine ⟨?_, fun h ↦ lt_irrefl (0 : ℝ) h⟩
    have h2 : Tendsto (fun s : ℝ ↦ (s, q₀)) (𝓝[>] 0) (𝓝 (0, q₀)) := ((by fun_prop : Continuous fun s : ℝ ↦ (s, q₀)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto h2 (by filter_upwards [self_mem_nhdsWithin] with s hs using hs)
  have hiso : (flrwMetric posLine (roundSph d) (a := fun _ ↦ 1) continuousOn_const fun _ _ ↦ one_pos).IsIsometricMap (wholeMetric d) ι :=
    isIsometricMap_prodMap_of_base (lineMetric.restrict_isIsometricMap posLine) (fun _ ↦ rfl) contMDiff_id fun q v w ↦ by rw [mfderiv_id]; rfl
  have hf : 2 ≤ finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) := by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin]; omega
  have X : (flrwTime posLine (roundSph d) (a := fun _ ↦ 1) continuousOn_const fun _ _ ↦ one_pos).IsExtensionOfClass (wholeMetric d) l 0 ι :=
    ⟨⟨inferInstance, inferInstance, inferInstance, hf⟩, flrwMetric_isCkMetric _ _ (isCkForm_roundMetric _) contDiffOn_const, ⟨inferInstance, inferInstance, inferInstance, hf⟩,
      contMDiff_prodMk (contMDiff_subtype_val.comp contMDiff_fst) contMDiff_snd, IsEmbedding.subtypeVal.prodMap .id, hiso.val_mfderiv, ⟨_, hfr⟩, rfl, staticMetric_isCkMetric (isCkForm_roundMetric _)⟩
  -- the observer at rest at `q₀`, run backwards
  have hid : lineTime.reverse.IsPiecewiseTimelike ∞ (Icc (-1) 0) (fun s : ℝ ↦ -s) := by
    have hseg : ∀ x y : ℝ, x < y → lineTime.reverse.IsTimelikeSegment ∞ (fun s : ℝ ↦ -s) x y := fun x y hxy ↦ by
      refine ⟨contMDiffOn_iff_contDiffOn.2 contDiff_neg.contDiffOn, fun t ht ↦ ?_⟩
      have h1 : (Metric.velocityOn (E := ℝ) (fun s : ℝ ↦ -s) (Icc x y) t : ℝ) = derivWithin (fun s : ℝ ↦ -s) (Icc x y) t := velocityOn_eq_derivWithin _ _ _
      rw [h1, show derivWithin (fun s : ℝ ↦ -s) (Icc x y) t = -1 from (hasDerivWithinAt_id t _).neg.derivWithin (uniqueDiffOn_Icc hxy t ht)]
      change -((-1 : ℝ) * -1) < 0 ∧ -(-(1 : ℝ) * -1) < 0
      norm_num
    exact ⟨ordConnected_Icc, fun t _ r _ hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, hseg r t hrt⟩, fun t _ r _ hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, hseg t r hrt⟩⟩
  let σ : TimeOrientation (wholeMetric d) := warpedTime (roundSph d) _ _ lineTime.reverse
  have h1 : σ.IsPiecewiseTimelike ∞ (Icc (-1) 0) (fun s : ℝ ↦ (-s, q₀)) := (isPiecewiseTimelike_slice_iff (h := roundSph d) (τ := lineTime.reverse) q₀ hn).2 hid
  have hT : ∀ {I : Set ℝ}, I ⊆ Icc (-1) 0 → I.OrdConnected → I.Nontrivial → (wholeMetric d).IsPiecewiseTimelikeCurve ∞ I (fun s : ℝ ↦ (-s, q₀)) := fun hI ho hne ↦
    (Metric.isPiecewiseTimelikeCurve_iff σ hn).2 ⟨hne, .inl (h1.mono hI ho)⟩
  have hne : (Ico (-1 : ℝ) 0).Nontrivial := ⟨-1, by norm_num, -1 / 2, by norm_num, by norm_num⟩
  obtain ⟨γ, hγ, he⟩ := X.isIsometricMap.exists_lift rfl X.isEmbedding.injective hn X.contMDiff (hT Ico_subset_Icc_self ordConnected_Ico hne) fun s hs ↦ by
    rw [hr]; exact neg_pos.2 hs.2
  have hγt : ∀ s ∈ Ico (-1 : ℝ) 0, (γ s).1.1 = -s := fun s hs ↦ (congrArg Prod.fst (he hs)).symm
  have hp : ((0 : ℝ), q₀) ∈ (flrwTime posLine (roundSph d) (a := fun _ ↦ 1) continuousOn_const fun _ _ ↦ one_pos).pastBoundary (wholeMetric d) ι := by
    refine TimeOrientation.mem_futureBoundary_of_isPiecewiseTimelikeCurve hfr (hT subset_rfl ordConnected_Icc ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩) (by simp)
      ((TimeOrientation.isFutureDirectedCurve_iff hn).2 ⟨hne, ((Metric.isPiecewiseTimelikeCurve_iff _ hn).1 hγ).2.resolve_left fun h2 ↦ ?_⟩) he
    have h4 := flrwTime_lt_of_lt (h2.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) (show (-1 : ℝ) ∈ Ico (-1 : ℝ) 0 by norm_num) (show (-1 / 2 : ℝ) ∈ Ico (-1 : ℝ) 0 by norm_num) (by norm_num))
    rw [hγt _ (by norm_num), hγt _ (by norm_num)] at h4
    norm_num at h4
  rw [H _ _ _ _ X] at hp
  exact hp

end WarpedProduct

end Lorentz
