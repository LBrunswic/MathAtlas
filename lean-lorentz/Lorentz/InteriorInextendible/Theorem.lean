import Lorentz.InteriorInextendible.Region
import Lorentz.InteriorChart.Theorem
import Lorentz.Kruskal

/-!
# Theorem 4.11: no C⁰-extension of the Schwarzschild interior through `r = 0`

Programme target T-loc-schw-interior-spacelike-diameter (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`; line numbers refer to it. Certified:

* **`schwthm:Inex`** — Theorem 4.11, `:790–792`, proof `:1559–1993`: `Lorentz.Schwarzschild.sbierski_theorem_4_11`.

The statement:

> There does not exist a $C^0$-extension $\iota : \Mint \hookrightarrow \tilde{M}$  and a timelike curve $\gamma : [-1, 0) \to \Mint$ with $(r \circ \gamma)(s) \to 0$ for $s \nearrow 0$ such that
> $\iota \circ \gamma : [-1,0) \to \tilde{M}$ can be extended as a timelike curve to $[-1,0]$.

* **`StepOneChart.exists_regular_cover`**: Step 3, `:1922–1991`: the chart of Step 1 gives a finite cover of `N` by regular flow charts, so `diam_s(N) < ∞` by Theorem 5.3.
* `InteriorExit.not_stepOneChart`: this and Step 2, `diam_s(N) = ∞`, exclude the chart; Step 1 gives it (`InteriorExit.exists_stepOneChart`). `interior_not_extends`: the theorem for one extension.
* The statement is by definition the hypothesis `InteriorNotExtends` of `Lorentz.MaximalInextendible.Theorem`; that file imports this one, not the reverse.
* `exists_interior_extends`: without `r(γ(s)) → 0` the conclusion fails, in the extension `M_int → M_max`.

## The order of the constants

`γ̃` is given; then, in this order: `S_aux`, `ε` and the chart of Step 1.1; `-μ < 0`, small (Step 1.5); `ρ`, `δ` and the chart `ψ̃` (`:1841–1850`); `(t₀, r₀, ω₀) = γ(-μ/2)`; `λ` and `κ`, by the openness of `I⁺(γ(-μ))`
(`:1867`); `r₁`, by `λ` (`:1872`); `N`; then the finite covers. The `r₀` of Step 2 is not that of `S_aux` (`:1577`), and Step 1 as used here does not mention the latter.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried |
| `ι` a C⁰-extension (Definition 2.15) | ✓ `IsCkExtension g 0 ι`; `M̃` in any universe, over any model space, with no time orientation |
| `γ : [-1, 0) → M_int` timelike, `r(γ(s)) → 0` | ✓ `IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0)`, Definition 2.1; no direction of time is asked |
| `ι ∘ γ` extends to `[-1, 0]` as a timelike curve | ✓ a curve `γ'` of `(M̃, g̃)`, timelike over `[-1, 0]`, equal to `ι ∘ γ` over `[-1, 0)` |

## SCOPE (disclosed)

* The curves are piecewise smooth, the paper's class. `ι ∘ γ` is only shown not to extend as a timelike curve; the paper claims no more.
* Every statement here that assumes an `InteriorExit` or a `StepOneChart` with one is a step of the proof by contradiction, and holds of nothing in the end. `sbierski_theorem_4_11`, `interior_not_extends` and
  `exists_interior_extends` assume neither.
* Definition 2.12 is used in the proof only, and not in the statement: the theorem does not depend on OQ-114.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function Module InnerProductGeometry
open scoped Manifold ContDiff Lorentz.WarpedProduct Lorentz.Schwarzschild

noncomputable section

namespace Lorentz

namespace Schwarzschild

universe u v

variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)]
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gM : Metric E' M} {ι : Interior d m → M} {γ : ℝ → Interior d m} {γ' : ℝ → M} {μ ε ρ δ : ℝ} {ψ : OpenPartialHomeomorph M (CoordSpace d)}

/-- The chart of Step 1 has the data that Step 3 asks, with `b = -19ε/20` and the ball of radius `ρ + δ`. -/
theorem StepOneChart.isBoundaryChart (h : StepOneChart gM ι γ γ' μ ε ρ δ ψ) : IsBoundaryChart gM ι ψ ε (-(19 / 20 * ε)) (_root_.Metric.ball 0 (ρ + δ)) where
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  mem_target := h.mem_target
  isOpen := _root_.Metric.isOpen_ball
  bounds := h.bounds
  mem_slab := by have := h.eps_pos; constructor <;> linarith
  slab x hx h0 := by obtain ⟨p, -, hp⟩ := h.slab x hx h0; exact ⟨p, hp⟩

/-- **Step 3 of the proof of Theorem 4.11** (`:1922–1991`). Let `ψ̃` be the chart of Step 1 for the point `γ(-μ)`, and `N` the set of Step 2 for parameters such that the part of `N` over the ball
`B_κ(ω₀)` of the sphere is in `I⁺(γ(-μ))`. Then finitely many regular flow charts cover `N`, and `diam_s(N) < ∞`. -/
theorem StepOneChart.exists_regular_cover (hι : (intTime d m).IsCkExtension gM 0 ι) (h : StepOneChart gM ι γ γ' μ ε ρ δ ψ) (R : StepData d m) {ω₀ : Sph d} {κ : ℝ} (hκ : 0 < κ)
    (hw : ∀ z ∈ R.region, angle (ω₀ : EuclideanSpace ℝ (Fin d)) z.2 < κ → (intTime d m).causality.lt ⊤ (γ (-μ)) z) :
    (∃ (J : Type) (_ : Finite J) (χ : J → OpenPartialHomeomorph R.region (CoordSpace d)), (∀ j, ((intMetric d m).restrict R.region).IsRegularFlowChart (χ j)) ∧
      ⋃ j, (χ j).source = univ) ∧ ((intTime d m).restrict R.region).spacelikeDiam < ⊤ := by
  haveI := hι.setting.t2
  haveI := hι.setting.finiteDimensional
  haveI : LocallyCompactSpace (Interior d m) := ChartedSpace.locallyCompactSpace (Model d) (Interior d m)
  have hd3 := hd.out
  obtain ⟨t, -, ht⟩ := R.exists_finite_rotations hκ hw
  exact spacelikeDiam_lt_top_of_boundaryChart (τ := intTime d m) (P₀ := _root_.Metric.closedBall 0 ρ) (w := γ (-μ)) (N := R.region) (σ := radLevel R.r₁_mem)
    (σN := R.isProfile_const.surface) (K := t) (A := fun A ↦ R.rot A.1) (finrank_model d) (hι.finrank_eq ▸ finrank_model d) (by omega)
    (TimeOrientation.not_lt_self_of_isCausal intTime_globallyHyperbolic.1) hι.contMDiff hι.isIsometricMap hι.isEmbedding.injective h.isBoundaryChart
    (convex_ball _ _).isPreconnected (isCompact_closedBall _ _) (_root_.Metric.closedBall_subset_ball (by linarith [h.delta_pos])) h.slab h.leaves
    (fun p hp ↦ ⟨(h.future p hp).1, _root_.Metric.ball_subset_closedBall (h.future p hp).2, h.below p hp⟩)
    R.causallyConvexIn_region (fun _ hp ↦ R.not_lt_of_mem_region hκ hw hp) (int_isCauchyHypersurface R.r₁_mem) (R.exists_lt_radLevel hκ hw) R.exists_convex_trace
    R.isProfile_const.isCauchyHypersurface_surface R.surface_mem_range (fun A ↦ R.contMDiff_rot A.1) (fun A ↦ R.isIsometricMap_rot A.1) (fun A ↦ R.bijective_rot A.1) ht

/-- **Steps 2 and 3 against Step 1**: under the set-up of the proof there is no chart as in Step 1. Here the constants of Step 2 are chosen, after `μ`: `(t₀, r₀, ω₀) = γ(-μ/2)`, then `λ` and `κ`, then
`r₁`. -/
theorem InteriorExit.not_stepOneChart (X : InteriorExit gM ι γ γ') : ¬ StepOneChart gM ι γ γ' μ ε ρ δ ψ := fun h ↦ by
  have hμ := h.mu_mem
  obtain ⟨R, -, -, -, -, -, hinf, κ, hκ, hw⟩ := sbierski_theorem_4_11_step_2
    (X.lt (s := -μ) (s' := -(μ / 2)) ⟨hμ.1.le, hμ.2⟩ ⟨by linarith [hμ.1, hμ.2], by linarith [hμ.2]⟩ (by linarith [hμ.2]))
  exact (h.exists_regular_cover X.isCkExtension R hκ hw).2.ne hinf

/-- The set-up of the proof of Theorem 4.11 is impossible. -/
theorem not_interiorExit : ¬ InteriorExit gM ι γ γ' := fun X ↦ by
  obtain ⟨μ, ε, ρ, δ, ψ, h, -⟩ := X.exists_stepOneChart univ_mem
  exact X.not_stepOneChart h

/-- **Theorem 4.11 for a given C^k-extension** `ι : M_int → M̃` (Definition 2.15), `k ≥ 0`: if `γ : [-1, 0) → M_int` is a timelike curve with `r(γ(s)) → 0` as `s → 0`, then `ι ∘ γ` does not
extend to `[-1, 0]` as a timelike curve. -/
theorem interior_not_extends {k : ℕ∞} (h : (intTime d m).IsCkExtension gM k ι) (hγ : (intMetric d m).IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) γ)
    (hr : Tendsto (fun s ↦ (γ s).1.1.2) (𝓝[<] 0) (𝓝 0)) :
    ¬ ∃ γ' : ℝ → M, gM.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0) :=
  fun ⟨_, h1, h2⟩ ↦ not_interiorExit ⟨h.of_le zero_le, hγ, h1, h2, hr⟩

variable (d m) in
/-- **Sbierski 1507.00601, Theorem 4.11** (`:790–792`). There are no C⁰-extension `ι : M_int → M̃` and timelike curve `γ : [-1, 0) → M_int` with `r(γ(s)) → 0` as `s → 0` such that `ι ∘ γ` extends to
`[-1, 0]` as a timelike curve. `(M̃, g̃)` is any Lorentzian manifold with a continuous metric, in any universe, with no time orientation. -/
theorem sbierski_theorem_4_11 (g : Metric E' M) : ¬ ∃ (ι : Interior d m → M) (γ : ℝ → Interior d m), (intTime d m).IsCkExtension g 0 ι ∧
    (intMetric d m).IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) γ ∧ Tendsto (fun s ↦ (γ s).1.1.2) (𝓝[<] 0) (𝓝 0) ∧
      ∃ γ' : ℝ → M, g.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0) :=
  fun ⟨_, _, h, hγ, hr, h'⟩ ↦ interior_not_extends h hγ hr h'

/-- **The hypothesis `r(γ(s)) → 0` is needed**: `M_int` has a smooth extension, `M_max`, and there is a timelike curve of `M_int` over `[-1, 0)` whose image extends to `[-1, 0]` as a timelike curve
of `M_max`, with its end outside `M_int`. By the theorem `r` does not tend to `0` on it. -/
theorem exists_interior_extends {c : ℝ} (hc : 0 ≤ c) : ∃ (ι : Interior d m → Maximal d m c) (γ : ℝ → Interior d m) (γ' : ℝ → Maximal d m c), (intTime d m).IsCkExtension (maxMetric hc) 0 ι ∧
    (intMetric d m).IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) γ ∧ (maxMetric hc).IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0) ∧ γ' 0 ∉ range ι ∧
      ¬ Tendsto (fun s ↦ (γ s).1.1.2) (𝓝[<] 0) (𝓝 0) := by
  have h := (maxInt_isCkExtension (d := d) (m := m) hc).of_le (l := 0) zero_le
  obtain ⟨γ', γ, h1, h2, h3, h4, -⟩ := h.exists_leaving_lift
  exact ⟨_, γ, γ', h, h2, h1, h3, h4, fun hr ↦ interior_not_extends h h2 hr ⟨γ', h1, h3⟩⟩

end Schwarzschild

end Lorentz
