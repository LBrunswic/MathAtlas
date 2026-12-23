import Lorentz.MinkowskiInextendible.General
import Lorentz.C0Extension
import Lorentz.WarpedProduct.Projection
import Lorentz.Hypersurface.Examples

/-!
# Theorem 3.1: Minkowski space is C⁰-inextendible

Target T-loc-minkowski-c0-inextendible (`programme/roadmap.toml`; layer 3, model C0), part 3. No label is marked in this file: `schwthm:MinkInex` is
marked on the form in coordinates, `MinkowskiInextendible/Coordinates.lean`. Here is the proof, on `ℝ × F`. Theorem 3.1 of
Sbierski, arXiv 1507.00601 (`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex:475–478`, proof `:480–624`):

> For every $d \geq 1$, the $(d+1)$-dimensional Minkowski spacetime $(M_{\mathrm{Mink}}, m)$ is $C^0$-inextendible.

* `minkowski_isCkInextendible_zero`: the theorem on `ℝ × F`, `F` a real inner product space, with the metric `-dt² + |dx|²`, in the sense of
  Definition 2.15 (`IsCkInextendible`, `k = 0`): no time orientation is asked of the extension.
* `sbierski_theorem_3_1`: `F = ℝ^d`, `d ≥ 1`: Minkowski space satisfies what Definition 2.15 asks of `(M, g)` (smooth, Hausdorff, second countable, connected, of
  dimension at least 2, with a smooth metric), and is C⁰-inextendible. The same on `ℝ^{d+1}` with the matrix `diag(-1, 1, …, 1)` is in
  `MinkowskiInextendible/Coordinates.lean`.
* `minkowski_not_isCkExtension`: no `(M̃, g̃, ι)` in any universe, over any model space, is a C^k-extension of Minkowski space, `k = 0, 1, …, ∞`.
* `minkowski_isCkInextendible`: C^k-inextendible for `k = 0, 1, …, ∞`.
* `isCkInextendible_zero_of_tendsto_lorentzDist`: the proof, for any `(N, gN)` in the place of Minkowski space: future one-connected (Step 2.1), with
  `d(γ(r), γ(s)) → ∞` along every future-directed and future inextendible timelike curve (Step 2.2), and with an isometric involution that reverses the
  time (« otherwise reverse the time orientation », `:485`).

The proof: Lemma 2.17 and `:485` (`IsCkExtension.exists_leaving_lift`); if `γ` is past-directed, `(ι, γ)` is replaced by `(ι ∘ R, R ∘ γ)`, `R(t, x) = (-t, x)`; then
Steps 1 and 3 (`not_extends_of_tendsto_lorentzDist`), with Step 2.1 (`minkowski_isFutureOneConnected`) and Step 2.2
(`minkowski_tendsto_lorentzDist_of_futureInextendible`).

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 1` | ✓ carried in `sbierski_theorem_3_1`; for `ℝ × F` no hypothesis: if `dim F` is `0` or infinite the statement is empty, Definition 2.15 asks for a manifold of finite dimension at least 2 |
| `M̃` smooth, Hausdorff, second countable, connected (`:228`, `:401`), of the same dimension; `g̃` continuous; `ι` a smooth isometric embedding onto a proper subset | ✓ carried by `IsCkExtension` |
| `M̃` not asked to be time-orientable (`:417`) | ✓ carried |

## SCOPE (disclosed)

* The homotopies of Step 2.1 are convex combinations, not the printed ones, whose first and last curves are not timelike.
* « Reverse the time orientation » is done with the isometry `(t, x) ↦ (-t, x)`, which the paper does not name.
* `IsCkInextendible` excludes the extensions in the universe of `M`; those in the other universes are excluded by `minkowski_not_isCkExtension`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Lorentz

universe u u' v v'

/-! ## 1. The proof for a spacetime with a time reversal -/

/-- **The proof of Theorem 3.1**, for `(N, gN)` in the place of Minkowski space: future one-connected (Definition 2.13); the distance diverges along the
future-directed timelike curves that are future inextendible (Definition 2.10), from each of their points; `R : N → N` is a smooth isometric involution that
reverses the time orientation. Then `(N, gN)` is C⁰-inextendible. -/
theorem isCkInextendible_zero_of_tendsto_lorentzDist {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N] {gN : Metric E N} {τ : TimeOrientation gN} (hN : τ.IsFutureOneConnected ∞)
    (hdist : ∀ γ : ℝ → N, τ.IsFutureDirectedCurve ∞ (Ico (-1) 0) γ → FutureInextendible 0 (Ico (-1) 0) γ → ∀ r ∈ Ico (-1 : ℝ) 0,
      Tendsto (fun s ↦ τ.lorentzDist ∞ (γ r) (γ s)) (𝓝[<] 0) (𝓝 ⊤))
    {R : N → N} (hR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ R) (hRi : gN.IsIsometricMap gN R) (hRR : Involutive R)
    (hRτ : τ.reverse.PreservesTimeOrientation τ R) : τ.IsCkInextendible 0 := by
  rintro ⟨X⟩
  have h := X.isCkExtension
  haveI := h.setting.finiteDimensional
  haveI := h.setting.smooth
  haveI := h.setting.t2
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨γ', γ, h1, h2, h3, h4, h5⟩ := h.exists_leaving_lift
  rcases TimeOrientation.isFutureDirectedCurve_or_isPastDirectedCurve τ hinf h2 with h6 | h6
  · exact h.not_extends_of_tendsto_lorentzDist hN h6 (hdist γ h6 h5) ⟨γ', h1, h3⟩
  · -- replace `(ι, γ)` by `(ι ∘ R, R ∘ γ)`
    have h7 : τ.IsFutureDirectedCurve ∞ (Ico (-1) 0) fun t ↦ R (γ t) :=
      TimeOrientation.IsFutureDirectedCurve.map_of_cones hinf hR (fun x v hv ↦ (hRi.isFutureTimelike_iff hRτ).2 hv)
        (TimeOrientation.isPastDirectedCurve_iff_reverse.1 h6)
    have h8 : EqOn γ' (fun t ↦ (X.emb ∘ R) (R (γ t))) (Ico (-1) 0) := fun t ht ↦ by
      rw [h3 ht]; simp only [comp_apply, hRR (γ t)]
    have h9 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, X.model) ∞ (X.emb ∘ R) := h.contMDiff.comp hR
    have h10 : gN.IsIsometricMap X.metric (X.emb ∘ R) := h.isIsometricMap.comp hRi
    have h11 : FutureInextendible 0 (Ico (-1) 0) fun t ↦ R (γ t) := by
      rintro ⟨δ, h12, h13⟩
      exact h5 ⟨fun t ↦ R (δ t), hR.continuous.comp_continuousOn h12, fun t ht ↦ (congrArg R (h13 ht)).trans (hRR _)⟩
    exact Lorentz.not_extends_of_tendsto_lorentzDist (k := ⊤) (by simp) h10 h9 hN h7 (hdist _ h7 h11) ⟨γ', h1, h8⟩

/-! ## 2. Minkowski space -/

section Minkowski

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The time reflection `(t, x) ↦ (-t, x)` exchanges the two time orientations of Minkowski space. -/
theorem timeReflection_reverses : (minkowskiTime F).reverse.PreservesTimeOrientation (minkowskiTime F) (timeReflection F) := by
  intro z
  have h : (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (timeReflection F) z ((-1, 0) : ℝ × F) : ℝ × F) = (1, 0) := by
    rw [mfderiv_eq_fderiv, (timeReflection F).fderiv]
    exact Prod.ext (neg_neg (1 : ℝ)) rfl
  have h1 : ((minkowskiTime F).reverse.field z : ℝ × F) = (-1, 0) := by
    change -((1, 0) : ℝ × F) = (-1, 0)
    simp
  have key : ∀ v w : ℝ × F, v = (-1, 0) → w = mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (timeReflection F) z v → minkowskiForm F (1, 0) w < 0 := by
    rintro _ w rfl rfl
    rw [h]; simp
  exact key _ _ h1 rfl

/-- **Sbierski 1507.00601, Theorem 3.1, on `ℝ × F`**: Minkowski space `(ℝ × F, -dt² + |dx|²)` is C⁰-inextendible, in the sense of Definition 2.15. No time
orientation is asked of the extensions. (Definition 2.15 asks for a finite dimension at least 2: the statement is empty for the other `F`.) -/
theorem minkowski_isCkInextendible_zero : (minkowskiTime F).IsCkInextendible 0 := by
  rintro ⟨X⟩
  haveI := X.isCkExtension.setting_source.finiteDimensional
  haveI : FiniteDimensional ℝ F := Module.Finite.of_surjective (LinearMap.snd ℝ ℝ F) LinearMap.snd_surjective
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
  exact isCkInextendible_zero_of_tendsto_lorentzDist (minkowski_isFutureOneConnected hinf)
    (fun γ h1 h2 r hr ↦ minkowski_tendsto_lorentzDist_of_futureInextendible hinf h1 h2 hr) (timeReflection F).contDiff.contMDiff
    timeReflection_isometry_eqOn_ne.1 (fun z ↦ by simp [timeReflection]) (timeReflection_reverses F) ⟨X⟩

/-- **Minkowski space is C^k-inextendible for `k = 0, 1, …, ∞`.** The case `k = 0` is the strongest. -/
theorem minkowski_isCkInextendible (k : ℕ∞) : (minkowskiTime F).IsCkInextendible k :=
  (minkowski_isCkInextendible_zero F).of_le zero_le

variable {F} in
/-- **Minkowski space has no C^k-extension**, `k = 0, 1, …, ∞`: no `ι : ℝ × F → M̃`, for `M̃` in any universe and with any model space. -/
theorem minkowski_not_isCkExtension {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M]
    [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M] {gM : Metric E' M} {ι : ℝ × F → M} {k : ℕ∞} :
    ¬ (minkowskiTime F).IsCkExtension gM k ι :=
  (minkowski_isCkInextendible F k).not_isCkExtension

end Minkowski

/-- **Sbierski 1507.00601, Theorem 3.1**: for every `d ≥ 1`, the `(d+1)`-dimensional Minkowski spacetime `(ℝ × ℝ^d, -dt² + |dx|²)`, a connected manifold as in
Definition 2.15 with a smooth metric, is C⁰-inextendible. -/
theorem sbierski_theorem_3_1 (d : ℕ) (hd : 1 ≤ d) :
    IsSettingManifold (ℝ × EuclideanSpace ℝ (Fin d)) (ℝ × EuclideanSpace ℝ (Fin d)) ∧ ConnectedSpace (ℝ × EuclideanSpace ℝ (Fin d)) ∧
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) = d + 1 ∧ (minkowski (EuclideanSpace ℝ (Fin d))).IsCkMetric ∞ ∧
      (minkowskiTime (EuclideanSpace ℝ (Fin d))).IsCkInextendible 0 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact ⟨isSettingManifold_minkowski _, inferInstance, by simp [Module.finrank_prod, add_comm], minkowski_isCkMetric _ _,
    minkowski_isCkInextendible_zero _⟩

end Lorentz
