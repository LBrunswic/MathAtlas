import Lorentz.FlrwHyperbolicInextendible.Assembly
import Lorentz.FlrwHyperbolicInextendible.Milne

/-!
# FLRW spacetimes with `K = -1`, without particle horizons, are past C⁰-inextendible if `a(t) e^{∫_t^1 dt'/a} → ∞` (Sbierski 2312.07443, Theorem 1.6)

Programme target T-loc-flrw-hyperbolic-inextendible (`programme/roadmap.toml`; layer 3, model `flrw`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the lines of
`references/sbierski/text/sbierski2023c.txt`, read against the PDF (pages 2 and 3).

> **Theorem 1.6.** Let d ≥ 2. Consider the class of (d + 1)-dimensional FLRW spacetimes without particle horizons and with K = −1 as defined above. Assume in addition that the scale factor satisfies
> a(t) · e^{∫_t^1 dt′/a(t′)} → ∞ for t → 0. Then each such spacetime (M, g) is past C⁰-inextendible. (`:153–159`)

* **`WarpedProduct.sbierski_theorem_1_6`**: the theorem as printed, on `]0, ∞[ × ℍ^d`, `ℍ^d` being `ℝ^d` with the metric of the hyperboloid. In one conjunction: the spacetime is a manifold of the setting, of dimension `d + 1`; its
  metric is of class C²; for the time orientation by `∂_t` it is past C⁰-inextendible. The first and the third clause are there because `IsPastCkInextendible` would hold for no reason without them; the second gives the dimension.
* `WarpedProduct.sbierski_theorem_1_6_of_tendsto_zero`: the same without « without particle horizons », which follows from `a → 0` and the last hypothesis.
* `WarpedProduct.flrwHyp_isPastCkInextendible` (`FlrwHyperbolicInextendible.Assembly`): `a` continuous, without `a → 0`, extensions of any class `C^k`. `pastBoundary_eq_empty_of_long_slices`: the proof without FLRW.
* `WarpedProduct.sbierski_theorem_1_6_instance`: `a(t) = t²` has all the printed hypotheses.
* `WarpedProduct.sbierski_theorem_1_6_sharp`: `a(t) = t` has all of them but the last, with `a(t) e^{∫_t^1 dt'/a} = 1`, and `]0, ∞[ × ℍ^d` is then not past C⁰-inextendible: it is `I⁺(0)` in Minkowski space, with `0` as a past
  boundary point (`FlrwHyperbolicInextendible.Milne`).

## Hypothesis checklist

| paper | here |
|---|---|
| `d ≥ 2` (`:153`) | carried; used for Proposition 2.5. For `d = 1` the theorem is false (`:171–202`): `sbierski_theorem_1_6_dim`, in `Lorentz.FlrwLineExtendible` |
| `K = -1`: `M_{-1} = ℝ^d` with `dr² + sinh²(r) g_{S^{d-1}}` around any point, and no other topology (`:83–112`, footnote 1 at `:134–138`) | carried: `hypMetric`, with (1.1) in `hypForm_hypPolarMap_at` |
| `M = ]0, ∞[ × ℝ^d`, `g = -dt² + a(t)² g_K` (`:113–114`) | carried: `flrwMetric posLine (hypMetric …)` |
| `a : ]0, ∞[ → ]0, ∞[` (`:115`) | carried |
| `a` at least C² (`:116`) | carried; it gives `g ∈ C²`, and the inextendibility uses only that `a` is continuous |
| `a(t) → 0` for `t → 0` (`:115–116`) | carried in the statement as printed, ⚠ not used by its proof; used in `sbierski_theorem_1_6_of_tendsto_zero` |
| `∂_t` future-directed (`:117`) | carried: `flrwHyp` |
| no particle horizons, `∫₀¹ dt/a = ∞` (`:119–123`) | carried; ⚠ redundant, it follows from `a → 0` and the next one (`noParticleHorizons_of_growth`) |
| `a(t) e^{∫_t^1 dt'/a} → ∞` (`:154–159`) | carried |
| `C⁰`-extension (Definition 1.2, `:126–132`), past boundary (1.3, `:142–146`), past `C⁰`-inextendible (1.4, `:147–150`) | carried: `IsExtensionOfClass` with `k = 0`, `pastBoundary`, `IsPastCkInextendible 2 0`. The extension is smooth, Hausdorff and second countable, its metric continuous; it has no time orientation and need not be connected |

## SCOPE (disclosed)

* Nothing is said about the future: `IsPastCkInextendible` is about `∂⁻ι(M)` only, for the time orientation by `∂_t`. Neither « `C⁰`-inextendible » (Definition 1.2) nor « future `C⁰`-inextendible » is stated here, and the paper does not
  claim them in this theorem. If `∫^∞ a/√(1 + a²) dt = ∞` there is no `C⁰`-extension at all: `flrw_hyp_inextendible`, in `Lorentz.FlrwInextendibleBoth`.
* Without this condition, whether the spacetimes of the theorem have a `C⁰`-extension is not decided.
* The last hypothesis cannot be dropped. For a limit in `]0, ∞[` (Galloway and Ling, `:203–222`) the spacetime is past `C⁰`-extendible: this is `Lorentz.FlrwExtendible`, so among the scale factors for which `a(t) e^{∫_t^1 dt'/a}` has a limit
  in `]0, ∞]` the last hypothesis is also necessary (`flrwHyp_isPastCkInextendible_iff`). When the limit is `0`, or there is none, nothing is decided; the paper names the bounded case without a limit as open (`:223–226`).
* Not here: `K = 0`, compact quotients of `ℍ^d`; for `d = 1` see `Lorentz.FlrwLineExtendible`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module MeasureTheory Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u' v'

namespace WarpedProduct

/-- `]0, ∞[ × ℍ^d`, `d ≥ 1`, is a manifold of the setting: smooth, Hausdorff, second countable, of dimension at least two. -/
theorem isSettingManifold_flrwHyp {d : ℕ} (hd : 1 ≤ d) : IsSettingManifold (ℝ × EuclideanSpace ℝ (Fin d)) (posLine × EuclideanSpace ℝ (Fin d)) :=
  ⟨inferInstance, inferInstance, inferInstance, by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin]; omega⟩

/-- **Sbierski 2312.07443, Theorem 1.6.** Let `d ≥ 2` and let `a : ]0, ∞[ → ]0, ∞[` be of class C² with `a(t) → 0` for `t → 0`, `∫₀¹ dt/a(t) = ∞` and `a(t) exp ∫_t^1 dt'/a(t') → ∞` for `t → 0`. The FLRW spacetime
`(]0, ∞[ × ℍ^d, -dt² + a(t)² g_{-1})`, time-oriented by `∂_t` (`flrwHyp`), is past C⁰-inextendible: no extension of it with a continuous metric has a past boundary point. The conjunction says also that it is a smooth Hausdorff second
countable manifold, of dimension `d + 1`, with a metric of class C²; without this the inextendibility could hold for no reason. The proof does not use `a → 0`. -/
theorem sbierski_theorem_1_6 {d : ℕ} (hd : 2 ≤ d) {a : ℝ → ℝ} (haC : ContDiffOn ℝ 2 a (Ioi 0)) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < a t) (_hz : Tendsto a (𝓝[>] 0) (𝓝 0))
    (hH : ∫⁻ t in Ioc 0 1, ENNReal.ofReal (a t)⁻¹ = ⊤) (hgrow : Tendsto (fun t ↦ a t * Real.exp (∫ s in t..1, (a s)⁻¹)) (𝓝[>] 0) atTop) :
    IsSettingManifold (ℝ × EuclideanSpace ℝ (Fin d)) (posLine × EuclideanSpace ℝ (Fin d)) ∧ finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) = d + 1 ∧
      (flrwMetric posLine (hypMetric (EuclideanSpace ℝ (Fin d))) (a := a) haC.continuousOn ha0).IsCkMetric 2 ∧
      TimeOrientation.IsPastCkInextendible.{0, u', 0, v'} (flrwHyp (EuclideanSpace ℝ (Fin d)) (a := a) haC.continuousOn ha0) 2 0 :=
  ⟨isSettingManifold_flrwHyp (by omega), by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, add_comm], flrwMetric_isCkMetric _ _ (isCkForm_hypMetric 2) haC,
    flrwHyp_isPastCkInextendible (by rwa [finrank_euclideanSpace_fin]) haC.continuousOn ha0 hH hgrow 2 0⟩

/-- **Theorem 1.6 without « without particle horizons »**: for `a → 0` it follows from `a(t) exp ∫_t^1 dt'/a → ∞`. -/
theorem sbierski_theorem_1_6_of_tendsto_zero {d : ℕ} (hd : 2 ≤ d) {a : ℝ → ℝ} (haC : ContDiffOn ℝ 2 a (Ioi 0)) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < a t) (hz : Tendsto a (𝓝[>] 0) (𝓝 0))
    (hgrow : Tendsto (fun t ↦ a t * Real.exp (∫ s in t..1, (a s)⁻¹)) (𝓝[>] 0) atTop) :
    IsSettingManifold (ℝ × EuclideanSpace ℝ (Fin d)) (posLine × EuclideanSpace ℝ (Fin d)) ∧ finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) = d + 1 ∧
      (flrwMetric posLine (hypMetric (EuclideanSpace ℝ (Fin d))) (a := a) haC.continuousOn ha0).IsCkMetric 2 ∧
      TimeOrientation.IsPastCkInextendible.{0, u', 0, v'} (flrwHyp (EuclideanSpace ℝ (Fin d)) (a := a) haC.continuousOn ha0) 2 0 :=
  sbierski_theorem_1_6 hd haC ha0 hz (noParticleHorizons_of_growth haC.continuousOn ha0 hz hgrow) hgrow

/-- **An instance**, `d = 3`: `a(t) = t²` has every printed hypothesis, so `(]0, ∞[ × ℍ³, -dt² + t⁴ g_{-1})` is past C⁰-inextendible. -/
theorem sbierski_theorem_1_6_instance : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2) (Ioi 0) ∧ (∀ t ∈ Ioi (0 : ℝ), 0 < t ^ 2) ∧ Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) ∧
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ 2)⁻¹ = ⊤ ∧ Tendsto (fun t : ℝ ↦ t ^ 2 * Real.exp (∫ s in t..1, (s ^ 2)⁻¹)) (𝓝[>] 0) atTop ∧
    ∀ (ha : ContinuousOn (fun t : ℝ ↦ t ^ 2) (Ioi (0 : ℝ))) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < t ^ 2),
      TimeOrientation.IsPastCkInextendible.{0, u', 0, v'} (flrwHyp (EuclideanSpace ℝ (Fin 3)) (a := fun t ↦ t ^ 2) ha ha0) 2 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sq_hypotheses
  exact ⟨h1, h2, h3, h4, h5, fun _ ha0 ↦ (sbierski_theorem_1_6 (d := 3) (a := fun t ↦ t ^ 2) (by norm_num) h1 ha0 h3 h4 h5).2.2.2⟩

/-- **The last hypothesis of Theorem 1.6 cannot be dropped**: `a(t) = t` has all the others, `a(t) exp ∫_t^1 dt'/a = 1` for it, and for every `d ≥ 1` the spacetime `(]0, ∞[ × ℍ^d, -dt² + t² g_{-1})` is not past C⁰-inextendible: Minkowski space extends
it, and the origin is a past boundary point. -/
theorem sbierski_theorem_1_6_sharp {d : ℕ} (hd : 1 ≤ d) : ContDiffOn ℝ 2 (id : ℝ → ℝ) (Ioi 0) ∧ (∀ t ∈ Ioi (0 : ℝ), 0 < (id : ℝ → ℝ) t) ∧ Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) ∧
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (id t)⁻¹ = ⊤ ∧ (∀ t > 0, id t * Real.exp (∫ s in t..1, (id s)⁻¹) = 1) ∧
    ∀ (ha : ContinuousOn (id : ℝ → ℝ) (Ioi (0 : ℝ))) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < (id : ℝ → ℝ) t),
      ¬ TimeOrientation.IsPastCkInextendible.{0, 0, 0, 0} (flrwHyp (EuclideanSpace ℝ (Fin d)) (a := id) ha ha0) 2 0 :=
  ⟨contDiffOn_id, fun _ ht ↦ ht, tendsto_id.mono_left nhdsWithin_le_nhds, noParticleHorizons_id, milne_growth.1, fun _ _ ↦ milne_not_isPastCkInextendible (by rwa [finrank_euclideanSpace_fin]) 2 0⟩

end WarpedProduct

end Lorentz
