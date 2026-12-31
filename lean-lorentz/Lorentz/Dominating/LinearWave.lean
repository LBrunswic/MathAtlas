import Lorentz.Dominating.Wave
import Lorentz.SmoothCauchyTime.Theorem
import Lorentz.MetricCone.Lipschitz
import Lorentz.WaveUniqueness.Linear
import Lorentz.QuasilinearEquation.Examples

/-!
# Linear waves on a Lorentzian manifold

Target `T-loc-dominating-energy` (`programme/roadmap.toml`, DEC-386). **No label is marked**: no label of `ETT.tex`. Lecture notes:
`lectures/ett/16-dominating.tex`; their labels are given between brackets. The theorem is `thm:linear-waves` of `lectures/ett/15-determination.tex`, proved there in Chapter 16.

> Let $M$ be a manifold of class $C^\infty$, $g$ a Lorentzian metric of class $C^1$ on $M$ with a time orientation, $X$ a continuous vector field, $a$ a continuous function and $h$
> any function on $M$. Let $\mathrm{Sol}(U)$ be the set of the functions $u:U\to\R$ of class $C^2$ such that $\Box_gu+X(u)+au=h$ […]. All the solutions are determined by the past
> and by the future, for the causality of $g$. (`thm:linear-waves`)

* `Metric.hessianIn`, `Metric.dAlembert`: `□_g f = g^{ij} (∂_i ∂_j f - Γ^k_{ij} ∂_k f)`; `Metric.hessianIn_change`, `Metric.dAlembert_eq`: the Hessian is a tensor, and `□_g f` is the same in every
  chart; `dAlembert_minkowski`: `□ = -∂ₜ² + Δ` on Minkowski space.
* `linearWaveEquation g X a h k`: the equation, for the functions of class `C^k`.
* `linearWave_eventuallyEq`, `linearWaveEquation_uniqueAcross`: the solutions are unique across the hypersurfaces of the cones of `g`.
* **`coneCausality_dominates_linearWaveEquation`** [`thm:linear-waves`]: `g` is of class `C¹`; its causality, that of its cones, `≤` by locally Lipschitz curves (`def:metric` of the
  text), dominates the equation.
* `causality_dominates_linearWaveEquation`: the variant for the causality with `≤` by piecewise `C¹` curves; there `g` is of class `C²`, for which the two causalities are equal.
* `linearWaveAt_minkowski_iff`, `linearWaveEquation_minkowski_sol`: on Minkowski space, for `X = 0`, `a = 0`, `h = 0`, the equation is `Causal.waveEquation`.
* `linearWave_const`: an instance on every time-oriented manifold.

The proof is not that of the text, which takes an orthonormal frame `e_0, …, e_n` near `p` and the system for `(e_0 u, e_i u, u)`. Here the difference of two solutions is read in the
chart at `p`, where it satisfies `|g^{ij} ∂_i ∂_j w| ≤ C (|dw| + |w|)`, and the energy estimate for the scalar equation, `eventuallyEq_zero_of_abs_formTrace_le`
(`Lorentz.WaveUniqueness.Linear`), applies: a covector positive on the future causal vectors has a timelike gradient (`TimeOrientation.exists_past_gradient`).

## Hypothesis checklist

| the text | here |
|---|---|
| `M` of class `C^∞`, Hausdorff, with a countable basis | ✓ carried (σ-compact, of finite dimension) |
| `g` of class `C¹`, time-oriented | ✓ carried; `C²` in the variant for piecewise `C¹` curves |
| `X`, `a` continuous, `h` any function | ✓ carried |
| `u` of class `C²` | ✓ `C^k`, `k ≥ 2` |
| the causality of `g`: its cones, locally Lipschitz causal curves | ✓ `TimeOrientation.coneCausality`; the variant is for `TimeOrientation.causality` |

## SCOPE (disclosed)

* The equation is linear. For `g(u, du)` see `Lorentz.QuasilinearLocal`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-! ### The operator -/

namespace Metric

variable (g : Metric E M)

/-- **The Hessian** `∇ df` of `f`, read in the chart `e`: `(∇ df)(v, w) = D² f(v, w) - Df(Γ(v, w))`. -/
def hessianIn (e : OpenPartialHomeomorph M E) (f : M → ℝ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (f ∘ e.symm)) y - (compL ℝ E E ℝ (fderiv ℝ (f ∘ e.symm) y)) ∘L g.christoffelIn e y

theorem hessianIn_apply (e : OpenPartialHomeomorph M E) (f : M → ℝ) (y v w : E) : g.hessianIn e f y v w =
    fderiv ℝ (fderiv ℝ (f ∘ e.symm)) y v w - fderiv ℝ (f ∘ e.symm) y (g.christoffelIn e y v w) := rfl

/-- `□_g f`, read in the chart `e`: `g^{ij} (∂_i ∂_j f - Γ^k_{ij} ∂_k f)`. -/
def dAlembertIn (e : OpenPartialHomeomorph M E) (f : M → ℝ) (y : E) : ℝ := formTrace (g.coordIn e y) (g.hessianIn e f y)

/-- **The operator** `□_g f = g^{ij} ∇_i ∇_j f` at `x`. It is read in the chart at `x`; it is the same in every chart (`dAlembert_eq`). The signature is
`(-, +, …, +)`: on Minkowski space `□ = -∂ₜ² + Δ` (`dAlembert_minkowski`). -/
def dAlembert (f : M → ℝ) (x : M) : ℝ := g.dAlembertIn (chartAt E x) f (chartAt E x x)

variable {g} {e e' : OpenPartialHomeomorph M E} {f : M → ℝ}

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem contDiffAt_comp_symm {n : ℕ∞ω} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) {y : E} (hy : y ∈ e.target)
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n f (e.symm y)) : ContDiffAt ℝ n (f ∘ e.symm) y :=
  contMDiffAt_iff_contDiffAt.1 (hf.comp y (contMDiffAt_symm_of_mem_maximalAtlas he hy))

/-- **The Hessian is a tensor**: its components in two charts correspond. -/
theorem hessianIn_change [g.IsStrong] [IsManifold 𝓘(ℝ, E) 2 M] (hg : g.IsCkMetric 1) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) {y : E} (hy : y ∈ e.target) (hy' : e.symm y ∈ e'.source)
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 f (e.symm y)) (v w : E) :
    g.hessianIn e f y v w = g.hessianIn e' f (e' (e.symm y)) (fderiv ℝ (fun z ↦ e' (e.symm z)) y v) (fderiv ℝ (fun z ↦ e' (e.symm z)) y w) := by
  set φ : E → E := fun z ↦ e' (e.symm z) with hφ
  have hφ2 : ContDiffAt ℝ 2 φ y := contDiffAt_change he he' hy hy'
  have hF : ContDiffAt ℝ 2 (f ∘ e'.symm) (φ y) :=
    contDiffAt_comp_symm he' (e'.map_source hy') (by rwa [e'.left_inv hy'])
  have h0 : f ∘ e.symm =ᶠ[𝓝 y] (f ∘ e'.symm) ∘ φ := by
    filter_upwards [(e.continuousAt_symm hy).preimage_mem_nhds (e'.open_source.mem_nhds hy')] with z hz
    simp only [Function.comp_apply, hφ, e'.left_inv hz]
  have h1 : fderiv ℝ (f ∘ e.symm) =ᶠ[𝓝 y] fun z ↦ (fderiv ℝ (f ∘ e'.symm) (φ z)).comp (fderiv ℝ φ z) := by
    filter_upwards [h0.eventuallyEq_nhds, hφ2.eventually (by simp), hφ2.continuousAt.eventually (hF.eventually (by simp))] with z h2 h3 h4
    rw [h2.fderiv_eq]
    exact fderiv_comp z (h4.differentiableAt two_ne_zero) (h3.differentiableAt two_ne_zero)
  have d1 : HasFDerivAt (fun z ↦ fderiv ℝ (f ∘ e'.symm) (φ z)) (fderiv ℝ (fderiv ℝ (f ∘ e'.symm)) (φ y) ∘L fderiv ℝ φ y) y :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp y (hφ2.differentiableAt two_ne_zero).hasFDerivAt
  have d2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    ((hφ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [hessianIn_apply, hessianIn_apply, h1.fderiv_eq, h1.self_of_nhds, (d1.clm_comp d2).fderiv]
  have h5 := g.christoffelIn_change hg he he' hy hy' v w
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  rw [h5, map_add]
  ring

variable [FiniteDimensional ℝ E]

/-- **`□_g` does not depend on the chart.** -/
theorem dAlembertIn_change [IsManifold 𝓘(ℝ, E) 2 M] (hg : g.IsCkMetric 1) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) {y : E} (hy : y ∈ e.target) (hy' : e.symm y ∈ e'.source)
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 f (e.symm y)) : g.dAlembertIn e f y = g.dAlembertIn e' f (e' (e.symm y)) := by
  have h1 := mem_atlas_one_of_two he
  have h1' := mem_atlas_one_of_two he'
  refine formTrace_pullback (isInvertible_fderiv_change h1 h1' hy hy').bijective (g.isInvertible_coordIn h1 hy)
    (g.isInvertible_coordIn h1' (e'.map_source hy')) (fun v w ↦ ?_) (fun v w ↦ hessianIn_change hg he he' hy hy' hf v w)
  rw [g.coordIn_eq_pullback h1 h1' hy hy']; rfl

/-- **`□_g f` in any chart of class `C²`.** -/
theorem dAlembert_eq [IsManifold 𝓘(ℝ, E) 2 M] (hg : g.IsCkMetric 1) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) {y : E} (hy : y ∈ e.target)
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 f (e.symm y)) : g.dAlembert f (e.symm y) = g.dAlembertIn e f y :=
  (dAlembertIn_change hg he (IsManifold.chart_mem_maximalAtlas _) hy (mem_chart_source E _) hf).symm

omit [FiniteDimensional ℝ E] in
theorem dAlembert_congr {f₁ f₂ : M → ℝ} {x : M} (h : f₁ =ᶠ[𝓝 x] f₂) : g.dAlembert f₁ x = g.dAlembert f₂ x := by
  have h1 : f₁ ∘ (chartAt E x).symm =ᶠ[𝓝 (chartAt E x x)] f₂ ∘ (chartAt E x).symm :=
    (SymmetricHyperbolic.FormSystem.tendsto_chart_symm x).eventually h
  rw [dAlembert, dAlembert, dAlembertIn, dAlembertIn, hessianIn, hessianIn, h1.fderiv.fderiv_eq, h1.fderiv_eq]

end Metric

/-! ### The equation -/

open Causal (Equation localEquation mem_localEquation_iff localEquation_isSolution_iff zeroExt zeroExt_of_mem UniqueAcross IncAt dAt)
open SymmetricHyperbolic (eventually_frequently_lt_of_dAt_pos dMap)

section Equation

variable (g : Metric E M) (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (a h : M → ℝ) (k : ℕ∞ω)

/-- `f` is of class `C^k` at `x`, and `□_g f + X(f) + a f = h` at `x`. -/
def LinearWaveAt (f : M → ℝ) (x : M) : Prop :=
  ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k f x ∧ g.dAlembert f x + dAt f (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M) + a x * f x = h x

theorem LinearWaveAt.congr (f₁ f₂ : M → ℝ) (x : M) (h' : f₁ =ᶠ[𝓝 x] f₂) (hf : LinearWaveAt g X a h k f₁ x) : LinearWaveAt g X a h k f₂ x := by
  refine ⟨hf.1.congr_of_eventuallyEq h'.symm, ?_⟩
  rw [← Metric.dAlembert_congr h', ← h'.self_of_nhds, ← Causal.dAt_congr h']
  exact hf.2

/-- **The equation of linear waves** `□_g u + X(u) + a u = h` (`thm:linear-waves`): on an open set `U`, the solutions are the functions `u : U → ℝ` of class `C^k` which
satisfy it at each point; `k = 2` in the text. -/
def linearWaveEquation : Equation M ℝ := localEquation (LinearWaveAt g X a h k) (LinearWaveAt.congr g X a h k)

variable {g X a h k}

theorem linearWaveEquation_isSolution_iff {f : M → ℝ} : (linearWaveEquation g X a h k).IsSolution f ↔ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k f ∧
    ∀ x, g.dAlembert f x + dAt f (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M) + a x * f x = h x :=
  localEquation_isSolution_iff.trans ⟨fun h ↦ ⟨fun x ↦ (h x).1, fun x ↦ (h x).2⟩, fun h x ↦ ⟨h.1 x, h.2 x⟩⟩

end Equation

/-! ### Uniqueness across the hypersurfaces -/

section Unique

variable [FiniteDimensional ℝ E] {g : Metric E M} {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {a h : M → ℝ} {k : ℕ∞ω} {u v : M → ℝ} {p : M} {φ : M → ℝ}

/-- The equation at a point, read in the chart at `p`. -/
theorem LinearWaveAt.chart_eq [IsManifold 𝓘(ℝ, E) 2 M] (hg : g.IsCkMetric 1) (hk : 2 ≤ k) (p : M) {q : E} (hq : q ∈ (chartAt E p).target)
    (hu : LinearWaveAt g X a h k u ((chartAt E p).symm q)) : ContDiffAt ℝ 2 (u ∘ (chartAt E p).symm) q ∧
      g.dAlembertIn (chartAt E p) u q + fderiv ℝ (u ∘ (chartAt E p).symm) q (Causal.chartCoord p ⟨(chartAt E p).symm q, X ((chartAt E p).symm q)⟩) +
        a ((chartAt E p).symm q) * u ((chartAt E p).symm q) = h ((chartAt E p).symm q) := by
  have h2 := hu.1.of_le hk
  have hc : chartAt E p ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M := IsManifold.chart_mem_maximalAtlas p
  refine ⟨Metric.contDiffAt_comp_symm hc hq h2, ?_⟩
  rw [← hu.2, Metric.dAlembert_eq hg hc hq h2, SymmetricHyperbolic.FormSystem.fderiv_comp_chart_symm p hq (h2.of_le (by norm_num))]
  have e := congrArg (fun L : E →L[ℝ] E ↦ L (X ((chartAt E p).symm q))) (SymmetricHyperbolic.FormSystem.symmD_comp_chartD p hq)
  have e' := congrArg (fun z : E ↦ dMap u ((chartAt E p).symm q) z) e
  exact congrArg (fun s : ℝ ↦ g.dAlembertIn (chartAt E p) u q + s + a ((chartAt E p).symm q) * u ((chartAt E p).symm q)) e'

/-- **The local step**: two solutions near `p`, equal with their differentials on the points of `{φ = φ(p)}` near `p`, are equal near `p`, if `dφ_p` is positive on
the future causal vectors. -/
theorem linearWave_eventuallyEq [IsManifold 𝓘(ℝ, E) 2 M] (hg : g.IsCkMetric 1) (τ : TimeOrientation g) (hk : 2 ≤ k)
    (hX : Continuous fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)) (ha : Continuous a) (hu : ∀ᶠ x in 𝓝 p, LinearWaveAt g X a h k u x)
    (hv : ∀ᶠ x in 𝓝 p, LinearWaveAt g X a h k v x) (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ p)
    (hpos : ∀ z : TangentSpace 𝓘(ℝ, E) p, τ.IsFutureCausal z → 0 < dAt φ (⟨p, z⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hdata : ∀ᶠ x in 𝓝 p, (∃ᶠ y in 𝓝 x, v =ᶠ[𝓝 y] u) ∨ φ x ≠ φ p) : v =ᶠ[𝓝 p] u := by
  set e := chartAt E p with he
  have hc2 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M := IsManifold.chart_mem_maximalAtlas p
  have hc1 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas p
  have hp : e p ∈ e.target := mem_chart_target E p
  have hps : p ∈ e.source := mem_chart_source E p
  have hp' : e.symm (e p) = p := e.left_inv hps
  have ht : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := SymmetricHyperbolic.FormSystem.tendsto_chart_symm p
  have cu := (hu.self_of_nhds.1.of_le hk)
  have cv := (hv.self_of_nhds.1.of_le hk)
  have du : ContDiffAt ℝ 2 (u ∘ e.symm) (e p) := Metric.contDiffAt_comp_symm hc2 hp (by rwa [hp'])
  have dv : ContDiffAt ℝ 2 (v ∘ e.symm) (e p) := Metric.contDiffAt_comp_symm hc2 hp (by rwa [hp'])
  set w : E → ℝ := v ∘ e.symm - u ∘ e.symm with hw
  have dw : ContDiffAt ℝ 2 w (e p) := dv.sub du
  -- the gradient of `φ`
  obtain ⟨n, hn1, hn2⟩ := τ.exists_past_gradient (l := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ p) hpos
  have hnt : g.val p n n < 0 := by simpa [Metric.IsTimelike] using hn1.1
  set n' : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p n with hn'
  have hb1 : ContDiffAt ℝ 1 (g.coordIn e) (e p) := hg.contDiffAt_coordIn (by norm_num) hc2 hp
  have hL : IsLorentzForm (g.coordIn e (e p)) := by
    refine ⟨g.coordIn_symm e _, ?_⟩
    obtain ⟨t, h1, h2⟩ := g.signature p
    have hs := (Metric.isInvertible_dchart hc1 hps).bijective.2
    refine ⟨mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p t, ?_, fun z hz hz0 ↦ ?_⟩
    · rwa [← g.val_eq_coordIn hc1 hps]
    · obtain ⟨z', rfl⟩ := hs z
      have h3 := g.val_eq_coordIn hc1 hps
      have h4 : g.val p t z' = 0 := (h3 t z').trans hz
      have h5 : z' ≠ 0 := by rintro rfl; exact hz0 (map_zero _)
      exact (h2 z' h4 h5).trans_eq (h3 z' z')
  -- the equation of the difference
  set Y : E → E := fun q ↦ Causal.chartCoord p ⟨e.symm q, X (e.symm q)⟩ with hY
  have hYc : ContinuousAt Y (e p) := by
    have h1 : ContinuousAt (Causal.chartCoord p) (⟨p, X p⟩ : TangentBundle 𝓘(ℝ, E) M) :=
      (Causal.continuousOn_chartCoord p).continuousAt ((e.open_source.preimage (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E)))).mem_nhds hps)
    have h2 : Tendsto (fun q ↦ (⟨e.symm q, X (e.symm q)⟩ : TangentBundle 𝓘(ℝ, E) M)) (𝓝 (e p)) (𝓝 ⟨p, X p⟩) := (hX.tendsto p).comp ht
    have h3 := h1.tendsto.comp h2
    have h4 : Y (e p) = Causal.chartCoord p (⟨p, X p⟩ : TangentBundle 𝓘(ℝ, E) M) :=
      congrArg (fun x ↦ Causal.chartCoord p (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)) hp'
    rw [ContinuousAt, h4]
    exact h3
  have hac : ContinuousAt (a ∘ e.symm) (e p) := by
    have := (ha.tendsto p).comp ht
    rwa [ContinuousAt, Function.comp_apply, hp']
  have hΓ : ContinuousAt (g.christoffelIn e) (e p) :=
    (Metric.contDiffOn_christoffelIn (m := 0) (n := 1) (k := 2) (by norm_num) (by norm_num) hg hc2).continuousOn.continuousAt (e.open_target.mem_nhds hp)
  have hinv : ContinuousAt (fun q ↦ (g.coordIn e q).inverse) (e p) := by
    obtain ⟨b, hb⟩ := g.isInvertible_coordIn hc1 hp
    have h1 := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) b).continuousAt
    rw [hb] at h1
    exact ContinuousAt.comp (f := g.coordIn e) h1 hb1.continuousAt
  have heq : ∀ᶠ q in 𝓝 (e p), formTrace (g.coordIn e q) (fderiv ℝ (fderiv ℝ w) q) =
      formTrace (g.coordIn e q) ((compL ℝ E E ℝ (fderiv ℝ w q)) ∘L g.christoffelIn e q) - fderiv ℝ w q (Y q) - (a ∘ e.symm) q * w q := by
    filter_upwards [e.open_target.mem_nhds hp, ht.eventually hu, ht.eventually hv, (dv.eventually (by simp)).eventually_nhds,
      (du.eventually (by simp)).eventually_nhds] with q hq su sv cv' cu'
    obtain ⟨-, e1⟩ := su.chart_eq hg hk p hq
    obtain ⟨-, e2⟩ := sv.chart_eq hg hk p hq
    have d1 : fderiv ℝ w =ᶠ[𝓝 q] fderiv ℝ (v ∘ e.symm) - fderiv ℝ (u ∘ e.symm) := by
      filter_upwards [cv', cu'] with y y1 y2
      exact fderiv_sub (y1.differentiableAt two_ne_zero) (y2.differentiableAt two_ne_zero)
    have d2 : fderiv ℝ (fderiv ℝ w) q = fderiv ℝ (fderiv ℝ (v ∘ e.symm)) q - fderiv ℝ (fderiv ℝ (u ∘ e.symm)) q := by
      rw [d1.fderiv_eq]
      exact fderiv_sub ((cv'.self_of_nhds.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        ((cu'.self_of_nhds.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have d3 : g.hessianIn e v q - g.hessianIn e u q = fderiv ℝ (fderiv ℝ w) q - (compL ℝ E E ℝ (fderiv ℝ w q)) ∘L g.christoffelIn e q := by
      rw [d2, d1.self_of_nhds]
      ext z z'
      simp [Metric.hessianIn_apply]
      ring
    have d4 : ∀ T T' : E →L[ℝ] E →L[ℝ] ℝ, formTrace (g.coordIn e q) (T - T') = formTrace (g.coordIn e q) T - formTrace (g.coordIn e q) T' := fun T T' ↦ by
      rw [formTrace_eq_traceL, formTrace_eq_traceL, formTrace_eq_traceL, ContinuousLinearMap.comp_sub, map_sub]
    have d5 : g.dAlembertIn e v q - g.dAlembertIn e u q = formTrace (g.coordIn e q) (fderiv ℝ (fderiv ℝ w) q) -
        formTrace (g.coordIn e q) ((compL ℝ E E ℝ (fderiv ℝ w q)) ∘L g.christoffelIn e q) := by
      rw [Metric.dAlembertIn, Metric.dAlembertIn, ← d4, d3, d4]
    have d6 : fderiv ℝ w q (Y q) = fderiv ℝ (v ∘ e.symm) q (Y q) - fderiv ℝ (u ∘ e.symm) q (Y q) := by
      rw [d1.self_of_nhds]; rfl
    have d7 : (a ∘ e.symm) q * w q = a (e.symm q) * v (e.symm q) - a (e.symm q) * u (e.symm q) := mul_sub _ _ _
    rw [d6, d7]
    simp only [← he] at e1 e2
    change _ + fderiv ℝ (u ∘ e.symm) q (Y q) + _ = _ at e1
    change _ + fderiv ℝ (v ∘ e.symm) q (Y q) + _ = _ at e2
    linarith
  -- the bound
  set K₁ := ‖(g.coordIn e (e p)).inverse‖ + 1
  set K₂ := ‖g.christoffelIn e (e p)‖ + 1
  set K₃ := ‖Y (e p)‖ + 1
  set K₄ := |(a ∘ e.symm) (e p)| + 1
  have hbound : ∀ᶠ q in 𝓝 (e p), |formTrace (g.coordIn e q) (fderiv ℝ (fderiv ℝ w) q)| ≤
      (‖WaveUniqueness.traceL E‖ * (K₁ * K₂) + K₃ + K₄) * (‖fderiv ℝ w q‖ + |w q|) := by
    filter_upwards [heq, hinv.norm.eventually_lt_const (lt_add_one _), hΓ.norm.eventually_lt_const (lt_add_one _),
      hYc.norm.eventually_lt_const (lt_add_one _), hac.abs.eventually_lt_const (lt_add_one _)] with q h1 h2 h3 h4 h5
    have hK₁ : 0 ≤ K₁ := by positivity
    have hK₂ : 0 ≤ K₂ := by positivity
    have hK₃ : 0 ≤ K₃ := by positivity
    have hK₄ : 0 ≤ K₄ := by positivity
    rw [h1, formTrace_eq_traceL]
    have b1 : |WaveUniqueness.traceL E ((g.coordIn e q).inverse ∘L ((compL ℝ E E ℝ (fderiv ℝ w q)) ∘L g.christoffelIn e q))| ≤
        ‖WaveUniqueness.traceL E‖ * (K₁ * K₂) * ‖fderiv ℝ w q‖ := by
      refine ((WaveUniqueness.traceL E).le_opNorm _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have b2 : ‖(compL ℝ E E ℝ (fderiv ℝ w q)) ∘L g.christoffelIn e q‖ ≤ ‖fderiv ℝ w q‖ * K₂ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_ h3.le (norm_nonneg _) (norm_nonneg _))
        refine ((compL ℝ E E ℝ).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_compL_le ℝ E E ℝ))
      refine (mul_le_mul h2.le b2 (norm_nonneg _) hK₁).trans_eq ?_
      ring
    have b3 : |fderiv ℝ w q (Y q)| ≤ ‖fderiv ℝ w q‖ * K₃ := ((fderiv ℝ w q).le_opNorm _).trans (mul_le_mul_of_nonneg_left h4.le (norm_nonneg _))
    have b4 : |(a ∘ e.symm) q * w q| ≤ K₄ * |w q| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h5.le (abs_nonneg _)
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add b1 b3)) b4).trans ?_)
    have b5 : 0 ≤ ‖WaveUniqueness.traceL E‖ * (K₁ * K₂) := by positivity
    have b6 := norm_nonneg (fderiv ℝ w q)
    have b7 := abs_nonneg (w q)
    nlinarith [mul_nonneg b5 b7, mul_nonneg hK₃ b7, mul_nonneg hK₄ b6]
  -- the data on the hypersurface
  have hψ : ContDiffAt ℝ 1 (fun q ↦ (φ ∘ e.symm) q - φ p) (e p) :=
    (Metric.contDiffAt_comp_symm hc1 hp (by rwa [hp'])).sub contDiffAt_const
  have hdata' : ∀ᶠ q in 𝓝 (e p), (φ ∘ e.symm) q - φ p = 0 → w q = 0 ∧ fderiv ℝ w q = 0 := by
    filter_upwards [ht.eventually hdata, e.open_target.mem_nhds hp, dw.eventually (by simp)] with q h1 h2 h3 h4
    have h5 : ∃ᶠ y in 𝓝 (e.symm q), v =ᶠ[𝓝 y] u := h1.resolve_right fun h ↦ h (sub_eq_zero.1 h4)
    have h6 : ∃ᶠ z in 𝓝 q, w z = 0 ∧ fderiv ℝ w z = 0 := by
      have h7 : Tendsto e (𝓝 (e.symm q)) (𝓝 q) := by
        have := e.continuousAt (e.map_target h2)
        rwa [ContinuousAt, e.right_inv h2] at this
      refine h7.frequently ((h5.and_eventually (e.open_source.mem_nhds (e.map_target h2))).mono fun y hy ↦ ?_)
      have h8 : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
        have := e.continuousAt_symm (e.map_source hy.2)
        rwa [ContinuousAt, e.left_inv hy.2] at this
      have h9 : w =ᶠ[𝓝 (e y)] fun _ ↦ 0 := (h8.eventually hy.1).mono fun z hz ↦ sub_eq_zero.2 hz
      exact ⟨h9.self_of_nhds, by rw [h9.fderiv_eq, fderiv_fun_const]; rfl⟩
    have h10 : ContinuousAt (fun z ↦ (w z, fderiv ℝ w z)) q := h3.continuousAt.prodMk (h3.fderiv_right (m := 1) (by norm_num)).continuousAt
    have h11 : (w q, fderiv ℝ w q) = 0 := by
      by_contra hne
      obtain ⟨z, h12, h13⟩ := (h6.and_eventually (h10.eventually_ne hne)).exists
      exact h13 (Prod.ext h12.1 h12.2)
    exact ⟨congrArg Prod.fst h11, congrArg Prod.snd h11⟩
  have hfin := eventuallyEq_zero_of_abs_formTrace_le (n := n') hb1 hL (Eventually.of_forall fun q ↦ g.coordIn_symm e q) dw hψ (by simp [hp']) ?_ ?_ hbound hdata'
  · filter_upwards [(e.continuousAt hps).eventually hfin, e.open_source.mem_nhds hps] with x hx hxs
    have h1 : v (e.symm (e x)) - u (e.symm (e x)) = 0 := hx
    rw [e.left_inv hxs] at h1
    exact sub_eq_zero.1 h1
  · have h1 : fderiv ℝ (fun q ↦ (φ ∘ e.symm) q - φ p) (e p) = fderiv ℝ (φ ∘ e.symm) (e p) := fderiv_sub_const _
    rw [h1, SymmetricHyperbolic.FormSystem.fderiv_comp_chart_symm p hp (by rwa [← he, hp'])]
    ext z
    obtain ⟨z', rfl⟩ := (Metric.isInvertible_dchart hc1 hps).bijective.2 z
    have h2 := (g.val_eq_coordIn hc1 hps n z').symm.trans (hn2 z')
    refine h2.trans ?_
    have h3 := congrArg (fun L : E →L[ℝ] E ↦ L z') (Metric.dsymm_comp_dchart hc1 hps)
    have h4 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ p : E →L[ℝ] ℝ) = dMap (E := E) φ (e.symm (e p)) := by rw [hp']; rfl
    exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L z') h4).trans (congrArg (dMap (E := E) φ (e.symm (e p))) h3.symm)
  · rwa [← g.val_eq_coordIn hc1 hps]

/-- **The solutions of `□_g u + X(u) + a u = h` are unique across the hypersurfaces of the cones of `g`.** The metric is of class `C¹`. -/
theorem linearWaveEquation_uniqueAcross [IsManifold 𝓘(ℝ, E) 2 M] (hg : g.IsCkMetric 1) (τ : TimeOrientation g) (hk : 2 ≤ k)
    (hX : Continuous fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)) (ha : Continuous a) (hu : (linearWaveEquation g X a h k).IsSolution u) :
    UniqueAcross τ.conePair.causal (linearWaveEquation g X a h k) u := by
  have hu' : ∀ p, ∀ᶠ x in 𝓝 p, LinearWaveAt g X a h k u x := fun p ↦ Eventually.of_forall (localEquation_isSolution_iff.1 hu)
  have hv' : ∀ {V : Opens M} {v : V → ℝ} {p : M}, v ∈ (linearWaveEquation g X a h k).Sol V → p ∈ V →
      ∀ᶠ x in 𝓝 p, LinearWaveAt g X a h k (zeroExt V v) x := fun {V v p} hv hp ↦ by
    filter_upwards [V.isOpen.mem_nhds hp] with x hx using hv x hx
  have key : ∀ {V : Opens M} {v : V → ℝ} {p : M} {φ : M → ℝ}, v ∈ (linearWaveEquation g X a h k).Sol V → p ∈ V →
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ V → IncAt τ.conePair.causal φ p → ∀ {O : Set M}, IsOpen O → O ⊆ V → (∀ z : V, (z : M) ∈ O → v z = u z) →
      (∀ᶠ x in 𝓝 p, φ x = φ p → ∃ᶠ y in 𝓝 x, y ∈ O) → ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z := fun {V v p φ} hv hp hφ hinc O hO hOV hvu hd ↦ by
    have hφ' := (hφ.contMDiffAt (V.isOpen.mem_nhds hp)).of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞)
    have h1 := linearWave_eventuallyEq hg τ hk hX ha (hu' p) (hv' hv hp) hφ' (fun z hz ↦ hinc z hz) (by
      filter_upwards [hd] with x hx
      by_cases hxp : φ x = φ p
      · refine Or.inl ((hx hxp).mono fun y hy ↦ ?_)
        filter_upwards [hO.mem_nhds hy] with z hz
        rw [zeroExt_of_mem (hOV hz)]
        exact hvu ⟨z, hOV hz⟩ hz
      · exact Or.inr hxp)
    filter_upwards [h1] with z hz hzV
    rw [← hz, zeroExt_of_mem hzV]
  have hT : ∀ p, τ.IsFutureCausal (τ.field p) := fun p ↦ (τ.isFutureTimelike_field p).isFutureCausal
  constructor
  · intro V p hp v hv φ hφ hinc hvu
    have hφ' := (hφ.contMDiffAt (V.isOpen.mem_nhds hp)).of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞)
    refine key hv hp hφ hinc (hφ.continuousOn.isOpen_inter_preimage V.isOpen isOpen_Iio) inter_subset_left (fun z hz ↦ hvu z hz.2) ?_
    filter_upwards [eventually_frequently_lt_of_dAt_pos hφ' (hinc _ (hT p)), V.isOpen.mem_nhds hp] with x hx hxV hxp
    exact (hx.and_eventually (V.isOpen.mem_nhds hxV)).mono fun y hy ↦ ⟨hy.2, hxp ▸ hy.1⟩
  · intro V p hp v hv φ hφ hinc hvu
    have hφ' := (hφ.contMDiffAt (V.isOpen.mem_nhds hp)).of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞)
    refine key hv hp hφ hinc (hφ.continuousOn.isOpen_inter_preimage V.isOpen isOpen_Ioi) inter_subset_left (fun z hz ↦ hvu z hz.2) ?_
    have h1 : 0 < dAt (fun x ↦ -φ x) (⟨p, -τ.field p⟩ : TangentBundle 𝓘(ℝ, E) M) := by
      rw [Causal.dAt_neg_vec, Causal.dAt_neg (hφ'.mdifferentiableAt one_ne_zero), neg_neg]
      exact hinc _ (hT p)
    filter_upwards [eventually_frequently_lt_of_dAt_pos hφ'.neg h1, V.isOpen.mem_nhds hp] with x hx hxV hxp
    exact (hx.and_eventually (V.isOpen.mem_nhds hxV)).mono fun y hy ↦ ⟨hy.2, hxp ▸ neg_lt_neg_iff.1 hy.1⟩

/-- **Linear waves** (`thm:linear-waves`), for a metric of class `C¹` and its causality, that of its cones, with `≤` by locally Lipschitz curves. `X` and `a` are continuous,
nothing is asked of `h`. Every solution of class `C^k`, `k ≥ 2`, of `□_g u + X(u) + a u = h` is determined by the past and by the future. -/
theorem coneCausality_dominates_linearWaveEquation [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] (hg : g.IsCkMetric 1)
    (τ : TimeOrientation g) (hk : 2 ≤ k) (hX : Continuous fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)) (ha : Continuous a) :
    τ.coneCausality.DominatesEquation (linearWaveEquation g X a h k) := fun _ hu ↦
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := ∞) (by norm_cast)
  (linearWaveEquation_uniqueAcross hg τ hk hX ha hu).dominates τ.conePair_isRegularCone

/-- **Linear waves**, the variant for the causality with `≤` by piecewise `C¹` curves. The metric is of class `C²`; then this causality is that of the cones. -/
theorem causality_dominates_linearWaveEquation [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] (hg : g.IsCkMetric 2)
    (τ : TimeOrientation g) (hk : 2 ≤ k) (hX : Continuous fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)) (ha : Continuous a) :
    τ.causality.DominatesEquation (linearWaveEquation g X a h k) :=
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (n := ∞) (by norm_cast)
  τ.causality_eq_coneCausality hg ▸ coneCausality_dominates_linearWaveEquation (hg.of_le (by norm_num)) τ hk hX ha

end Unique

/-! ### Tests -/

section Tests

theorem dAlembert_const [FiniteDimensional ℝ E] (g : Metric E M) (c : ℝ) (x : M) : g.dAlembert (fun _ ↦ c) x = 0 := by
  have h1 : (fun _ : M ↦ c) ∘ (chartAt E x).symm = fun _ ↦ c := rfl
  have h2 : g.hessianIn (chartAt E x) (fun _ ↦ c) (chartAt E x x) = 0 := by
    ext v w
    rw [Metric.hessianIn_apply, h1]
    simp
  rw [Metric.dAlembert, Metric.dAlembertIn, h2, formTrace_eq_traceL, ContinuousLinearMap.comp_zero, map_zero]

/-- **An instance**, on every time-oriented manifold: the constants are solutions of `□_g u = 0`, and the causality of `g` dominates the equation there. -/
theorem linearWave_const [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] {g : Metric E M} (hg : g.IsCkMetric 2)
    (τ : TimeOrientation g) (c : ℝ) : (linearWaveEquation g (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 2).IsSolution (fun _ ↦ c) ∧
      τ.causality.Dominates (linearWaveEquation g (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 2) fun _ ↦ c := by
  have h : (linearWaveEquation g (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 2).IsSolution fun _ ↦ c :=
    linearWaveEquation_isSolution_iff.2 ⟨contMDiff_const, fun x ↦ by rw [dAlembert_const, Causal.dAt_const]; simp⟩
  refine ⟨h, causality_dominates_linearWaveEquation hg τ le_rfl ?_ continuous_const _ h⟩
  exact (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E) : M → Type _) (n := 0) (IB := 𝓘(ℝ, E)) (F := E)).continuous

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **On Minkowski space `□ = -∂ₜ² + Δ`.** -/
theorem dAlembert_minkowski {f : ℝ × F → ℝ} {p : ℝ × F} (hf : ContDiffAt ℝ 2 f p) : (minkowski F).dAlembert f p =
    -iteratedDeriv 2 (fun s ↦ f (s, p.2)) p.1 + Laplacian.laplacian (fun x ↦ f (p.1, x)) p.2 := by
  have h0 : chartAt (ℝ × F) p = OpenPartialHomeomorph.refl (ℝ × F) := chartAt_self_eq
  have h1 : (minkowski F).coordIn (OpenPartialHomeomorph.refl (ℝ × F)) = fun _ ↦ minkowskiForm F := funext (minkowski_coordIn_refl F)
  have h2 : (minkowski F).hessianIn (OpenPartialHomeomorph.refl (ℝ × F)) f p = fderiv ℝ (fderiv ℝ f) p := by
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    rw [Metric.hessianIn_apply, Metric.christoffelIn, christoffel_of_eventuallyEq_const (Eventually.of_forall fun y ↦ congrFun h1 y)]
    simp
  rw [Metric.dAlembert, h0, Metric.dAlembertIn]
  change formTrace ((minkowski F).coordIn (OpenPartialHomeomorph.refl (ℝ × F)) p) ((minkowski F).hessianIn (OpenPartialHomeomorph.refl (ℝ × F)) f p) = _
  rw [h1, h2, Quasilinear.formTrace_minkowskiForm F (stdOrthonormalBasis ℝ F), SymmetricHyperbolic.iteratedDeriv_two_slice hf,
    SymmetricHyperbolic.laplacian_slice hf (stdOrthonormalBasis ℝ F)]

/-- On Minkowski space, with no term of lower order, the equation at a point is that of `Causal.waveEquation`. -/
theorem linearWaveAt_minkowski_iff {k : ℕ∞ω} (hk : 2 ≤ k) {f : ℝ × F → ℝ} {p : ℝ × F} :
    LinearWaveAt (minkowski F) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) k f p ↔ Causal.WaveAt k f p := by
  rw [LinearWaveAt, Causal.WaveAt, contMDiffAt_iff_contDiffAt]
  refine and_congr_right fun hf ↦ ?_
  have h0 : dAt f (⟨p, (0 : ℝ × F)⟩ : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F)) = 0 := (Causal.dAt_eq_fderiv f p 0).trans (map_zero _)
  have h1 := dAlembert_minkowski (hf.of_le hk)
  constructor
  · intro h
    have h2 := (congrArg (fun s : ℝ ↦ (minkowski F).dAlembert f p + s + 0 * f p) h0).symm.trans h
    linarith
  · intro h
    refine (congrArg (fun s : ℝ ↦ (minkowski F).dAlembert f p + s + 0 * f p) h0).trans ?_
    linarith

/-- **On Minkowski space, `□ u = 0` is `Causal.waveEquation`**: the solutions are the same on every open set. -/
theorem linearWaveEquation_minkowski_sol {k : ℕ∞ω} (hk : 2 ≤ k) (U : Opens (ℝ × F)) :
    (linearWaveEquation (minkowski F) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) k).Sol U = (Causal.waveEquation F k).Sol U :=
  Set.ext fun _ ↦ forall₂_congr fun _ _ ↦ linearWaveAt_minkowski_iff hk

end Tests

end Lorentz
