import Lorentz.FlrwInextendibleBoth.Lemma
import Lorentz.FlrwFutureDivergence
import Lorentz.FlrwInextendible
import Lorentz.FlrwHyperbolicInextendible

/-!
# FLRW spacetimes with no `C⁰`-extension at all

Programme target T-loc-flrw-c0-inextendible-both (`programme/roadmap.toml`; layer 3, model `flrw`), part 2. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443,
`references/sbierski/text/sbierski2023c.txt`, a text extraction; line numbers refer to it, and the formulas were read on the PDF, page 4.

> (`:228–236`) It is shown in Theorem 3.5 of [14] that for scale factors satisfying ∫_1^∞ a(t)/√(a(t)² + 1) dt = ∞ the FLRW spacetime is future timelike geodesically complete, which implies the future C⁰-inextendibility
> by [5]. Note that if a Lorentzian manifold is future and past C⁰-inextendible, then it is (globally) C⁰-inextendible.

The paper does not state a corollary on FLRW spacetimes. The theorems here are the conjunction of these two sentences with Theorems 1.5 and 1.6.

* **`flrwSphere_isFutureCkInextendible`**, **`flrwFlat_isFutureCkInextendible`**, **`flrwHyp_isFutureCkInextendible`**: `K = 1, 0, -1`, the future `C⁰`-inextendibility of the first sentence. No hypothesis for `t → 0`.
* **`flrw_sphere_inextendible`**, **`flrw_hyp_inextendible`**: `K = 1, -1`, no `C⁰`-extension (Definition 1.2), `a` of class C².
* **`flrw_sphere_isCkInextendible`**, **`flrw_hyp_isCkInextendible`**: the same in the notion of 1507.00601, Definition 2.15, that of the theorems on Minkowski space and the Schwarzschild spacetimes; it asks a smooth metric, so `a` is smooth.
* **`flrw_sphere_inextendible_instance`**: `a(t) = t` over `S³`. **`flrw_hyp_inextendible_instance`**: `a(t) = t²` over `ℍ³`; `∫_1^∞ t²/√(t⁴ + 1) dt = ∞` (`futureComplete_sq`). Every hypothesis is a conjunct.
* `milne_future_only`: `a(t) = t` over `ℍ³` is future `C⁰`-inextendible and has a `C⁰`-extension. It has `a → 0` and no particle horizons; so for `K = -1` the growth
  `a(t) exp ∫_t^1 dt'/a → ∞` cannot be dropped from `flrw_hyp_inextendible`.

## Hypothesis checklist

| paper | here |
|---|---|
| `a : ]0, ∞[ → ]0, ∞[` of class C² | ✓ for both directions; continuous for the future alone; smooth for the notion of 1507.00601 |
| `∫_1^∞ a/√(a² + 1) dt = ∞` | ✓ as printed |
| `d ≥ 2`; `K = 1`: no particle horizons (Theorem 1.5) | ✓ |
| `d ≥ 2`; `K = -1`: no particle horizons, `a(t) exp ∫_t^1 dt'/a → ∞` (Theorem 1.6) | ✓ |
| `a → 0` (`:115–116`, in the class of both theorems) | ⚠ weakened: not used, so not asked |
| the future alone, no restriction on `d` | ⚠ narrower than the paper's sentence: `d ≥ 2` for `K = 1`; every `d ≥ 1` for `K = 0, -1` |

## SCOPE (disclosed)

* The proof for the future is not the paper's, which goes through timelike geodesic completeness (Theorem 3.5 of [14], then [5]) and needs no future one-connectedness. The one here uses the divergence of the Lorentzian
  distance (`Lorentz.WarpedProduct.flrw_futureBoundary_eq_empty`) and future one-connectedness. So the circle (`K = 1`, `d = 1`), which the paper's sentence includes, is not covered. Completeness is not proved.
* `K = 0` is not covered in both directions: the paper has no theorem on its past.
* The statements on the future alone do not give the setting: if `a` is not of class C^l, `IsFutureCkInextendible l k` holds for no reason, and so it does for a fibre that
  is a point or, for `K = 0`, of infinite dimension. The theorems in both directions give the setting as conjuncts.
* The exact condition in dimension 1 + 1 for a bounded `a` is not formalized.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function Filter MeasureTheory
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u' v' w

namespace WarpedProduct

attribute [local instance] fact_finrank_succ

/-! ### The future -/

section Future

variable {a : ℝ → ℝ} {ha : ContinuousOn a posLine} {ha0 : ∀ t ∈ posLine, 0 < a t} (hD : FutureComplete a) (l k : ℕ∞)
include hD

/-- **`K = 1`, `d ≥ 2`: future `C⁰`-inextendible**, `a > 0` continuous with `∫^∞ a/√(a² + 1) dt = ∞`, and no hypothesis for `t → 0`. -/
theorem flrwSphere_isFutureCkInextendible {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ} [Fact (finrank ℝ V = n + 1)] (hn : 2 ≤ n) :
    TimeOrientation.IsFutureCkInextendible.{_, u', _, v'} (flrwSphere V n ha ha0) l k := fun _ _ _ _ _ _ _ _ _ X ↦ by
  haveI := finiteDimensional_of_fact V n
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  exact flrw_futureBoundary_eq_empty isBoundedEmbedding_sphere hD (flrw_sphere_isFutureOneConnected ha ha0 (k := ⊤) (by simp) hn V) X

/-- **`K = 0`**, every dimension. -/
theorem flrwFlat_isFutureCkInextendible (V : Type w) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] :
    TimeOrientation.IsFutureCkInextendible.{_, u', _, v'} (flrwTime posLine (riemannianMetricVectorSpace V) ha ha0) l k := fun _ _ _ _ _ _ _ _ _ X ↦
  flrw_futureBoundary_eq_empty (isBoundedEmbedding_flat V) hD (flrw_flat_isFutureOneConnected ha ha0 (k := ⊤) (by simp) V) X

/-- **`K = -1`**, every dimension. -/
theorem flrwHyp_isFutureCkInextendible (V : Type w) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    TimeOrientation.IsFutureCkInextendible.{_, u', _, v'} (flrwHyp V ha ha0) l k := fun _ _ _ _ _ _ _ _ _ X ↦ by
  haveI : CompleteSpace (WithLp 2 (ℝ × V)) := FiniteDimensional.complete ℝ _
  exact flrw_futureBoundary_eq_empty isBoundedEmbedding_hyp hD (flrw_hyp_isFutureOneConnected ha ha0 (k := ⊤) (by simp) V) X

end Future

/-! ### Both directions -/

/-- **`K = 1`: no `C⁰`-extension at all.** `d ≥ 2`; `a : ]0, ∞[ → ]0, ∞[` of class C², `∫₀¹ dt/a = ∞` (Theorem 1.5; the `a → 0` of its class is not used) and `∫_1^∞ a/√(a² + 1) dt = ∞`. The spacetime `(]0, ∞[ × S^d, -dt² + a(t)² g_{S^d})` is a manifold of the setting, of
dimension `d + 1`, with a metric of class C², and it is `C⁰`-inextendible (Definition 1.2). -/
theorem flrw_sphere_inextendible {d : ℕ} (hd : 2 ≤ d) {a : ℝ → ℝ} (haC : ContDiffOn ℝ 2 a (Ioi 0)) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < a t) (hH : ∫⁻ t in Ioc 0 1, ENNReal.ofReal (a t)⁻¹ = ⊤)
    (hD : Tendsto (fun T ↦ ∫ t in (1 : ℝ)..T, a t / √(1 + a t ^ 2)) atTop atTop) :
    IsSettingManifold (ℝ × EuclideanSpace ℝ (Fin d)) (posLine × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧ finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) = d + 1 ∧
      (flrwMetric posLine (roundMetric (EuclideanSpace ℝ (Fin (d + 1))) d) haC.continuousOn ha0).IsCkMetric 2 ∧
      TimeOrientation.IsInextendibleOfClass.{0, u', 0, v'} (flrwTime posLine (roundMetric (EuclideanSpace ℝ (Fin (d + 1))) d) haC.continuousOn ha0) 2 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := sbierski_theorem_1_5.{u', v'} hd haC ha0 hH
  exact ⟨h1, h2, h3, (flrwSphere_isFutureCkInextendible hD 2 0 hd).isInextendibleOfClass h4⟩

/-- **`K = -1`: no `C⁰`-extension at all.** `d ≥ 2`; `a` of class C², `∫₀¹ dt/a = ∞`, `a(t) exp ∫_t^1 dt'/a → ∞` for `t → 0` (Theorem 1.6; its hypothesis `a → 0` is not used) and `∫_1^∞ a/√(a² + 1) dt = ∞`. -/
theorem flrw_hyp_inextendible {d : ℕ} (hd : 2 ≤ d) {a : ℝ → ℝ} (haC : ContDiffOn ℝ 2 a (Ioi 0)) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < a t) (hH : ∫⁻ t in Ioc 0 1, ENNReal.ofReal (a t)⁻¹ = ⊤)
    (hgrow : Tendsto (fun t ↦ a t * Real.exp (∫ s in t..1, (a s)⁻¹)) (𝓝[>] 0) atTop) (hD : Tendsto (fun T ↦ ∫ t in (1 : ℝ)..T, a t / √(1 + a t ^ 2)) atTop atTop) :
    IsSettingManifold (ℝ × EuclideanSpace ℝ (Fin d)) (posLine × EuclideanSpace ℝ (Fin d)) ∧ finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) = d + 1 ∧
      (flrwMetric posLine (hypMetric (EuclideanSpace ℝ (Fin d))) (a := a) haC.continuousOn ha0).IsCkMetric 2 ∧
      TimeOrientation.IsInextendibleOfClass.{0, u', 0, v'} (flrwHyp (EuclideanSpace ℝ (Fin d)) (a := a) haC.continuousOn ha0) 2 0 :=
  ⟨isSettingManifold_flrwHyp (by omega), by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, add_comm], flrwMetric_isCkMetric _ _ (isCkForm_hypMetric 2) haC,
    (flrwHyp_isFutureCkInextendible hD 2 0 _).isInextendibleOfClass (flrwHyp_isPastCkInextendible (by rwa [finrank_euclideanSpace_fin]) haC.continuousOn ha0 hH hgrow 2 0)⟩

/-! ### The notion of 1507.00601, for a smooth scale factor -/

instance connectedSpace_posLine : ConnectedSpace posLine := isConnected_iff_connectedSpace.1 isConnected_Ioi

theorem connectedSpace_unitSphere {d : ℕ} (hd : 1 ≤ d) : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < d + 1)) 0 zero_le_one)

/-- **`K = 1`, in the notion of the theorems on Minkowski space and Schwarzschild** (Definition 2.15 of 1507.00601, which asks a smooth metric and connected manifolds): `a` smooth. -/
theorem flrw_sphere_isCkInextendible {d : ℕ} (hd : 2 ≤ d) {a : ℝ → ℝ} (haC : ContDiffOn ℝ ∞ a (Ioi 0)) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < a t) (hH : ∫⁻ t in Ioc 0 1, ENNReal.ofReal (a t)⁻¹ = ⊤)
    (hD : Tendsto (fun T ↦ ∫ t in (1 : ℝ)..T, a t / √(1 + a t ^ 2)) atTop atTop) :
    IsSettingManifold (ℝ × EuclideanSpace ℝ (Fin d)) (posLine × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧ ConnectedSpace (posLine × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
      (flrwMetric posLine (roundMetric (EuclideanSpace ℝ (Fin (d + 1))) d) haC.continuousOn ha0).IsCkMetric ∞ ∧
      (flrwTime posLine (roundMetric (EuclideanSpace ℝ (Fin (d + 1))) d) haC.continuousOn ha0).IsCkInextendible 0 := by
  haveI := connectedSpace_unitSphere (d := d) (by omega)
  have h2 : ContDiffOn ℝ 2 a (Ioi 0) := haC.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  exact ⟨isSettingManifold_flrwSphere (by omega), inferInstance, flrwMetric_isCkMetric _ _ (isCkForm_roundMetric _) haC,
    ((flrwSphere_isFutureCkInextendible hD ⊤ 0 hd).isInextendibleOfClass (flrwSphere_isPastCkInextendible hd h2 hH ⊤ 0)).isCkInextendible⟩

/-- **`K = -1`, in the same notion.** -/
theorem flrw_hyp_isCkInextendible {d : ℕ} (hd : 2 ≤ d) {a : ℝ → ℝ} (haC : ContDiffOn ℝ ∞ a (Ioi 0)) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < a t) (hH : ∫⁻ t in Ioc 0 1, ENNReal.ofReal (a t)⁻¹ = ⊤)
    (hgrow : Tendsto (fun t ↦ a t * Real.exp (∫ s in t..1, (a s)⁻¹)) (𝓝[>] 0) atTop) (hD : Tendsto (fun T ↦ ∫ t in (1 : ℝ)..T, a t / √(1 + a t ^ 2)) atTop atTop) :
    IsSettingManifold (ℝ × EuclideanSpace ℝ (Fin d)) (posLine × EuclideanSpace ℝ (Fin d)) ∧ ConnectedSpace (posLine × EuclideanSpace ℝ (Fin d)) ∧
      (flrwMetric posLine (hypMetric (EuclideanSpace ℝ (Fin d))) (a := a) haC.continuousOn ha0).IsCkMetric ∞ ∧ (flrwHyp (EuclideanSpace ℝ (Fin d)) (a := a) haC.continuousOn ha0).IsCkInextendible 0 :=
  ⟨isSettingManifold_flrwHyp (by omega), inferInstance, flrwMetric_isCkMetric _ _ (isCkForm_hypMetric _) haC,
    ((flrwHyp_isFutureCkInextendible hD ⊤ 0 _).isInextendibleOfClass (flrwHyp_isPastCkInextendible (by rwa [finrank_euclideanSpace_fin]) haC.continuousOn ha0 hH hgrow ⊤ 0)).isCkInextendible⟩

/-! ### Instances -/

theorem futureComplete_id : FutureComplete id := futureComplete_of_le continuousOn_id one_pos (T₀ := 1) fun _ ht ↦ ht

/-- `∫^∞ t²/√(t⁴ + 1) dt = ∞`: the integrand is at least `1/√2` for `t ≥ 1`. -/
theorem futureComplete_sq : FutureComplete fun t ↦ t ^ 2 := futureComplete_of_le (continuous_pow 2).continuousOn one_pos (T₀ := 1) fun _ ht ↦ one_le_pow₀ ht

/-- **An instance for `K = 1`**: `a(t) = t`, `d = 3`: every hypothesis, and `(]0, ∞[ × S³, -dt² + t² g_{S³})` has no `C⁰`-extension, in both notions. -/
theorem flrw_sphere_inextendible_instance : ContDiffOn ℝ ∞ (id : ℝ → ℝ) (Ioi 0) ∧ (∀ t ∈ Ioi (0 : ℝ), 0 < (id : ℝ → ℝ) t) ∧ Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) ∧ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (id t)⁻¹ = ⊤ ∧
    Tendsto (fun T ↦ ∫ t in (1 : ℝ)..T, id t / √(1 + id t ^ 2)) atTop atTop ∧
    ∀ (ha : ContinuousOn (id : ℝ → ℝ) (Ioi (0 : ℝ))) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < (id : ℝ → ℝ) t),
      TimeOrientation.IsInextendibleOfClass.{0, u', 0, v'} (flrwTime posLine (roundMetric (EuclideanSpace ℝ (Fin (3 + 1))) 3) ha ha0) 2 0 ∧
        (flrwTime posLine (roundMetric (EuclideanSpace ℝ (Fin (3 + 1))) 3) ha ha0).IsCkInextendible 0 :=
  ⟨contDiffOn_id, fun _ ht ↦ ht, tendsto_id.mono_left nhdsWithin_le_nhds, noParticleHorizons_id, futureComplete_id, fun _ ha0 ↦
    ⟨(flrw_sphere_inextendible (d := 3) (by norm_num) contDiffOn_id ha0 noParticleHorizons_id futureComplete_id).2.2.2, (flrw_sphere_isCkInextendible (d := 3) (by norm_num) contDiffOn_id ha0 noParticleHorizons_id futureComplete_id).2.2.2⟩⟩

/-- **An instance for `K = -1`**: `a(t) = t²`, `d = 3`: every hypothesis, and `(]0, ∞[ × ℍ³, -dt² + t⁴ g_{-1})` has no `C⁰`-extension, in both notions. -/
theorem flrw_hyp_inextendible_instance : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t ^ 2) (Ioi 0) ∧ (∀ t ∈ Ioi (0 : ℝ), 0 < t ^ 2) ∧ Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) ∧ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ 2)⁻¹ = ⊤ ∧
    Tendsto (fun t : ℝ ↦ t ^ 2 * Real.exp (∫ s in t..1, (s ^ 2)⁻¹)) (𝓝[>] 0) atTop ∧ Tendsto (fun T ↦ ∫ t in (1 : ℝ)..T, t ^ 2 / √(1 + (t ^ 2) ^ 2)) atTop atTop ∧
    ∀ (ha : ContinuousOn (fun t : ℝ ↦ t ^ 2) (Ioi (0 : ℝ))) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < t ^ 2),
      TimeOrientation.IsInextendibleOfClass.{0, u', 0, v'} (flrwHyp (EuclideanSpace ℝ (Fin 3)) (a := fun t ↦ t ^ 2) ha ha0) 2 0 ∧ (flrwHyp (EuclideanSpace ℝ (Fin 3)) (a := fun t ↦ t ^ 2) ha ha0).IsCkInextendible 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sq_hypotheses
  have hs : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t ^ 2) (Ioi 0) := by fun_prop
  exact ⟨hs, h2, h3, h4, h5, futureComplete_sq, fun _ ha0 ↦ ⟨(flrw_hyp_inextendible (d := 3) (a := fun t ↦ t ^ 2) (by norm_num) h1 ha0 h4 h5 futureComplete_sq).2.2.2,
    (flrw_hyp_isCkInextendible (d := 3) (a := fun t ↦ t ^ 2) (by norm_num) hs ha0 h4 h5 futureComplete_sq).2.2.2⟩⟩

/-- **One direction does not give the other**: `a(t) = t` over `ℍ³` is future `C⁰`-inextendible and has a `C⁰`-extension, to the past. -/
theorem milne_future_only : TimeOrientation.IsFutureCkInextendible.{0, 0, 0, 0} (milneTime (EuclideanSpace ℝ (Fin 3))) 2 0 ∧ ¬ TimeOrientation.IsInextendibleOfClass.{0, 0, 0, 0} (milneTime (EuclideanSpace ℝ (Fin 3))) 2 0 :=
  ⟨flrwHyp_isFutureCkInextendible futureComplete_id 2 0 _, fun h ↦ milne_not_isPastCkInextendible (by rw [finrank_euclideanSpace_fin]; norm_num) 2 0 (TimeOrientation.isInextendibleOfClass_iff.1 h).2⟩

end WarpedProduct

end Lorentz
