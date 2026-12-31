import Lorentz.HyperbolicSystem.Local
import Lorentz.HyperbolicSystem.System
import Causal.Cone.DominatingBridge

/-!
# The energy current is causal: systems given by their energy form, on a manifold

Target `T-loc-dominating-energy` (`programme/roadmap.toml`, DEC-386). **No label is marked**: no label of `ETT.tex`. Lecture notes:
`lectures/ett/16-dominating.tex`; their labels are given between brackets.

> By Theorem \ref{thm:bridge}, we have to show that $u$ is unique across the hypersurfaces of $C$. […] We subtract the two equations […]. Near $p$, the right-hand side is
> bounded by $K\norm w$ […]. So Lemma \ref{lem:energy} applies, and $w=0$ near $p$. (proof of `thm:energy`)

This file has the analysis, for a system `⟨S_{x,u}(du), w'⟩ = ⟨f(x, u), w'⟩` written with its energy form `A`: `σ(A_{x,z}(w, w')) = ⟨S_{x,z}(σ) w, w'⟩`. No scalar product
enters, so it may depend on `(x, z)`: this is the form for a system with a symmetrizer. The systems of the text, with `S` and `f`, are in `Dominating.System`.

* `FormSystem E M W`: the energy form `A`, symmetric and of class `C¹` in `(x, z)` in the charts, and the right side; `FormSystem.SolvesAt`, `FormSystem.equation`.
* `contDiffOn_readFormIn`: the regularity of `A` does not depend on the chart.
* `eventuallyEq_zero_of_lt`, `eventuallyEq_zero_of_gt` [`lem:energy`]: the energy lemma with `w = 0` on one side of the hypersurface.
* `FormSystem.eventuallyEq_of_lt`, `eventuallyEq_of_gt`: two solutions near `p`, equal where `φ < φ(p)`, are equal near `p`, if `dφ_p > 0` on the energy currents of `u`.
* **`FormSystem.uniqueAcross`**, **`FormSystem.dominates`** [`thm:energy`]: the closed cone field contains the energy currents of `u`; then `u` is unique across its
  hypersurfaces, and its causality dominates the system at `u`.

The coefficients may depend on the solution (quasilinear systems): only the energy currents of `u` are used, not those of `v`.

## Hypothesis checklist

| the text | here |
|---|---|
| `M` of class `C^∞`, Hausdorff, with a countable basis | ✓ carried (σ-compact, of finite dimension); for `uniqueAcross`, class `C¹` is enough |
| `W ≠ 0`, with a scalar product | ⚠ weakened: a normed space of finite dimension, perhaps `0` |
| `S` of class `C¹` in `(x, z)`, symmetric | ✓ carried, on `A`, read in the charts `chartAt` |
| `f` of class `C¹` | ⚠ weakened: Lipschitz in `z`, locally uniformly in `x` |
| `C` a closed cone field | ✓ carried; `hreg`: no full fibre, as in the text's definition of a cone field (the library's fields may have one) |
| `Ω ⊆ C` open, perhaps empty | ✓ any `P : ConePair E M` with `C = P.causal` |
| `v ∈ Sol(V)`: nothing is asked of its energy currents | ✓ |

## SCOPE (disclosed)

* `readForm` uses the preferred charts of `M`, one at each point. On a manifold of class `C²` the condition is the same in every chart of the maximal atlas:
  `contDiffOn_readFormIn`, and `contDiffOn_readSymbolIn` in `Dominating.System`.
* The trace of `v ↦ A(du(v), w')` is `⟨S(du), w'⟩`: `traceL_eq_principal` in `Dominating.System`.
* Instances: `Dominating.Transport`, `Dominating.Examples`, `Dominating.Slab`, `Dominating.Wave`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace WaveUniqueness
open scoped Manifold ContDiff
open Causal (Equation localEquation mem_localEquation_iff localEquation_isSolution_iff zeroExt zeroExt_of_mem ClosedConeField ConePair
  IsRegularCone coneAt IncAt dAt chartVec UniqueAcross UniqueAcrossUp UniqueAcrossDown)

set_option maxSynthPendingDepth 3

noncomputable section

namespace SymmetricHyperbolic

universe u v w

/-! ### One side of the hypersurface -/

section Sides

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {A : V → W →L[ℝ] W →L[ℝ] V} {φ : V → ℝ} {x₀ : V} {U : V → W}

/-- Near a point where `dφ ≠ 0`, each point is a limit of points where `φ` is smaller. -/
theorem eventually_frequently_lt (hφ : ContDiffAt ℝ 1 φ x₀) (hd : fderiv ℝ φ x₀ ≠ 0) : ∀ᶠ x in 𝓝 x₀, ∃ᶠ y in 𝓝 x, φ y < φ x := by
  obtain ⟨d, hd⟩ : ∃ d, fderiv ℝ φ x₀ d < 0 := by
    obtain ⟨d, hd⟩ : ∃ d, fderiv ℝ φ x₀ d ≠ 0 := by
      by_contra! h
      exact hd (ContinuousLinearMap.ext h)
    rcases hd.lt_or_gt with h | h
    · exact ⟨d, h⟩
    · exact ⟨-d, by rw [map_neg]; linarith⟩
  have hc : ContinuousAt (fun x ↦ fderiv ℝ φ x d) x₀ :=
    ((hφ.fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply continuousAt_const
  filter_upwards [hc.eventually_lt_const hd, hφ.eventually (by simp)] with x hx hx'
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have h1 : HasDerivAt (fun s : ℝ ↦ φ (x + s • d)) (fderiv ℝ φ x d) 0 := by
    have h2 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • d) := by simpa using (hx'.differentiableAt one_ne_zero).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) hline
  have h2 := ((hasDerivAt_iff_tendsto_slope.1 h1).mono_left (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ h ↦ ne_of_gt h)).eventually_lt_const hx
  have h3 : Tendsto (fun s : ℝ ↦ x + s • d) (𝓝[>] 0) (𝓝 x) := by
    have := hline.continuousAt.tendsto
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h3.frequently (Eventually.frequently ?_)
  filter_upwards [h2, self_mem_nhdsWithin] with s hs hs0
  rw [slope_def_field, sub_zero, zero_smul, add_zero] at hs
  have := (div_lt_iff₀ (show (0 : ℝ) < s from hs0)).1 hs
  linarith

variable [FiniteDimensional ℝ V]

/-- **Uniqueness across a hypersurface, from one side**: `U = 0` near `x₀` if `U = 0` where `φ < φ(x₀)`, near `x₀`. -/
theorem eventuallyEq_zero_of_lt {C : ℝ} (hA : SymmHypAt A (fderiv ℝ φ x₀) x₀) (hφ : ContDiffAt ℝ 1 φ x₀) (hU : ContDiffAt ℝ 1 U x₀)
    (heq : ∀ᶠ x in 𝓝 x₀, ∀ w, |traceL V ((A x).flip w ∘L fderiv ℝ U x)| ≤ C * ‖U x‖ * ‖w‖)
    (hdata : ∀ᶠ x in 𝓝 x₀, φ x < φ x₀ → U x = 0) : U =ᶠ[𝓝 x₀] 0 := by
  by_cases hd : fderiv ℝ φ x₀ = 0
  · -- then `W` is trivial
    obtain ⟨c, hc, h⟩ := hA.coercive
    refine Eventually.of_forall fun x ↦ ?_
    have h1 := h (U x)
    rw [hd, zero_apply] at h1
    have h2 : ‖U x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hc
    simpa using le_antisymm h2 (by positivity)
  have e : fderiv ℝ (fun x ↦ φ x - φ x₀) x₀ = fderiv ℝ φ x₀ := fderiv_sub_const _
  refine eventuallyEq_zero (φ := fun x ↦ φ x - φ x₀) (e ▸ hA) (hφ.sub contDiffAt_const) (sub_self _) hU heq ?_
  filter_upwards [eventually_frequently_lt hφ hd, hdata.eventually_nhds, hU.eventually (by simp)] with x h1 h2 h3 hx
  by_contra hne
  obtain ⟨y, h4, h5, h6⟩ := (h1.and_eventually (h2.and (h3.continuousAt.eventually_ne hne))).exists
  exact h6 (h5 (by rw [sub_eq_zero] at hx; rwa [hx] at h4))

/-- The same, from the other side. -/
theorem eventuallyEq_zero_of_gt {C : ℝ} (hA : SymmHypAt A (fderiv ℝ φ x₀) x₀) (hφ : ContDiffAt ℝ 1 φ x₀) (hU : ContDiffAt ℝ 1 U x₀)
    (heq : ∀ᶠ x in 𝓝 x₀, ∀ w, |traceL V ((A x).flip w ∘L fderiv ℝ U x)| ≤ C * ‖U x‖ * ‖w‖)
    (hdata : ∀ᶠ x in 𝓝 x₀, φ x₀ < φ x → U x = 0) : U =ᶠ[𝓝 x₀] 0 := by
  have e : fderiv ℝ (fun x ↦ -φ x) x₀ = -fderiv ℝ φ x₀ := fderiv_fun_neg
  refine eventuallyEq_zero_of_lt (A := fun x ↦ -A x) (φ := fun x ↦ -φ x) (C := C) (e ▸ hA.neg) hφ.neg hU ?_
    (hdata.mono fun x hx h ↦ hx (neg_lt_neg_iff.1 h))
  filter_upwards [heq] with x hx w
  have : (-A x).flip w ∘L fderiv ℝ U x = -((A x).flip w ∘L fderiv ℝ U x) := by ext; simp
  rw [this, map_neg, abs_neg]
  exact hx w

/-- The trace does not depend on the coordinates. -/
theorem traceL_conj {T D D' : V →L[ℝ] V} (h : D' ∘L D = .id ℝ V) : traceL V (D ∘L T ∘L D') = traceL V T := by
  rw [traceL_apply, traceL_apply]
  have h1 : ((D ∘L T ∘L D' : V →L[ℝ] V) : V →ₗ[ℝ] V) = (D : V →ₗ[ℝ] V) ∘ₗ ((T : V →ₗ[ℝ] V) ∘ₗ (D' : V →ₗ[ℝ] V)) := rfl
  have h2 : (D' : V →ₗ[ℝ] V) ∘ₗ (D : V →ₗ[ℝ] V) = LinearMap.id := congrArg (fun L : V →L[ℝ] V ↦ (L : V →ₗ[ℝ] V)) h
  rw [h1, LinearMap.trace_comp_comm', LinearMap.comp_assoc, h2, LinearMap.comp_id]

end Sides

/-! ### Systems given by their energy form -/

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative of the chart at `x₀`, at the point of coordinates `q`. It repeats `Lorentz.Metric.dchart` (`Lorentz.Geodesic.Spray`), for the chart at `x₀`, as a
function of the coordinates: this file does not import Lorentzian metrics. -/
def chartD (x₀ : M) (q : E) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) ((chartAt E x₀).symm q)

/-- The derivative of the inverse of the chart at `x₀`, at the point of coordinates `q`. It is `Lorentz.Metric.dsymm` (`Lorentz.MetricRegularity`) for the chart at
`x₀`. -/
def symmD (x₀ : M) (q : E) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm q

/-- **A form with values in the tangent spaces, read in the chart at `x₀`**: `(q, z) ↦ de(A_{x,z}(·, ·))`, where `e` is the chart and `e(x) = q`. -/
def readForm (A : ∀ x : M, W → W →L[ℝ] W →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (x₀ : M) (p : E × W) : W →L[ℝ] W →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ W E E (chartD x₀ p.1)) ∘L (A ((chartAt E x₀).symm p.1) p.2 : W →L[ℝ] W →L[ℝ] E)

/-- The derivative of a map of `M` with values in `W`, at `x`. -/
def dMap (u : M → W) (x : M) : E →L[ℝ] W := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) u x

/-! ### The regularity does not depend on the chart -/

section Independence

variable [IsManifold 𝓘(ℝ, E) 2 M] {e : OpenPartialHomeomorph M E}

/-- **The derivative of a chart `e` of class `C²`, compared with that of the chart at a point `x₀` of its domain**: near `e(x₀)`, `de = dθ ∘ dc`, where `c` is the chart
at `x₀` and `θ = e ∘ c⁻¹`; and `c ∘ e⁻¹` is of class `C²`. -/
theorem exists_chart_change (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) {q : E} (hq : q ∈ e.target) :
    let c := chartAt E (e.symm q)
    ContDiffAt ℝ 2 (fun q ↦ c (e.symm q)) q ∧ ContDiffAt ℝ 2 (fun q ↦ e (c.symm q)) (c (e.symm q)) ∧
      ∀ᶠ q' in 𝓝 q, c.symm (c (e.symm q')) = e.symm q' ∧ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm q') : E →L[ℝ] E) =
        fderiv ℝ (fun q ↦ e (c.symm q)) (c (e.symm q')) ∘L chartD (e.symm q) (c (e.symm q')) := by
  intro c
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M := IsManifold.chart_mem_maximalAtlas (e.symm q)
  have hxc : e.symm q ∈ c.source := mem_chart_source E (e.symm q)
  have hc1 : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.maximalAtlas_subset_of_le (by norm_num) hc
  have he1 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.maximalAtlas_subset_of_le (by norm_num) he
  refine ⟨contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas hc hxc).comp q (contMDiffAt_symm_of_mem_maximalAtlas he hq)), ?_, ?_⟩
  · refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (c (e.symm q)) ?_ (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hxc)))
    rw [c.left_inv hxc]; exact contMDiffAt_of_mem_maximalAtlas he (e.map_target hq)
  filter_upwards [e.open_target.mem_nhds hq, (e.continuousAt_symm hq).preimage_mem_nhds (c.open_source.mem_nhds hxc)] with q' hq' hqc
  have hx1 : c.symm (c (e.symm q')) = e.symm q' := c.left_inv hqc
  refine ⟨hx1, ?_⟩
  have hg : (e : M → E) =ᶠ[𝓝 (e.symm q')] (fun q ↦ e (c.symm q)) ∘ c := by
    filter_upwards [c.open_source.mem_nhds hqc] with y hy
    simp [c.left_inv hy]
  have d1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (e.symm q') := (contMDiffAt_of_mem_maximalAtlas hc1 hqc).mdifferentiableAt one_ne_zero
  have d2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q ↦ e (c.symm q)) (c (e.symm q')) := by
    refine MDifferentiableAt.comp (g := e) (f := c.symm) _ ?_
      ((contMDiffAt_symm_of_mem_maximalAtlas hc1 (c.map_source hqc)).mdifferentiableAt one_ne_zero)
    rw [hx1]; exact (contMDiffAt_of_mem_maximalAtlas he1 (e.map_target hq')).mdifferentiableAt one_ne_zero
  have h1 := mfderiv_comp (e.symm q') d2 d1
  rw [mfderiv_eq_fderiv] at h1
  have h2 : chartD (e.symm q) (c (e.symm q')) = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (e.symm q') : E →L[ℝ] E) := by
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm (c (e.symm q'))) : E →L[ℝ] E) = _
    rw [hx1]
  rw [h2]
  exact hg.mfderiv_eq.trans h1

/-- **A form with values in the tangent spaces, read in any chart `e`.** For the chart at `x₀` it is `readForm`. -/
def readFormIn (A : ∀ x : M, W → W →L[ℝ] W →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (e : OpenPartialHomeomorph M E) (p : E × W) : W →L[ℝ] W →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ W E E (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm p.1))) ∘L (A (e.symm p.1) p.2 : W →L[ℝ] W →L[ℝ] E)

/-- **The regularity of the form does not depend on the chart**: on a manifold of class `C²`, if the form is of class `C¹` in the preferred charts, it is so in every
chart of the maximal atlas. The converse is clear, since the preferred charts are such charts. -/
theorem contDiffOn_readFormIn {A : ∀ x : M, W → W →L[ℝ] W →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (h : ∀ x₀ : M, ContDiffOn ℝ 1 (readForm A x₀) ((chartAt E x₀).target ×ˢ univ)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) :
    ContDiffOn ℝ 1 (readFormIn A e) (e.target ×ˢ univ) := by
  rintro ⟨q, z⟩ ⟨hq, -⟩
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨hψ, hθ, hev⟩ := exists_chart_change he hq
  set x₀ := e.symm q
  set c := chartAt E x₀
  have h0 : ContDiffAt ℝ 1 (fun p : E × W ↦ c (e.symm p.1)) (q, z) :=
    ContDiffAt.comp (g := fun q ↦ c (e.symm q)) (f := (Prod.fst : E × W → E)) (q, z) (hψ.of_le one_le_two) contDiffAt_fst
  have h1 : ContDiffAt ℝ 1 (fun p : E × W ↦ readForm A x₀ (c (e.symm p.1), p.2)) (q, z) := by
    refine ContDiffAt.comp (g := readForm A x₀) (q, z)
      ((h x₀).contDiffAt ((c.open_target.prod isOpen_univ).mem_nhds ⟨mem_chart_target E x₀, trivial⟩)) ?_
    exact h0.prodMk contDiffAt_snd
  have h2 : ContDiffAt ℝ 1 (fun p : E × W ↦ ContinuousLinearMap.compL ℝ W E E (fderiv ℝ (fun q ↦ e (c.symm q)) (c (e.symm p.1)))) (q, z) :=
    (ContinuousLinearMap.compL ℝ W E E).contDiff.contDiffAt.comp (q, z) (ContDiffAt.comp (q, z) (hθ.fderiv_right (m := 1) (by norm_num)) h0)
  refine (h2.clm_comp h1).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.continuousAt : ContinuousAt (Prod.fst : E × W → E) (q, z)).eventually hev] with p ⟨hx, hD⟩
  ext w w'
  simp only [readFormIn, readForm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
  rw [hD]
  have e2 : (A (c.symm (c (e.symm p.1))) p.2 : W →L[ℝ] W →L[ℝ] E) = (A (e.symm p.1) p.2 : W →L[ℝ] W →L[ℝ] E) := by rw [hx]
  exact congrArg (fun B : W →L[ℝ] W →L[ℝ] E ↦ fderiv ℝ (fun q ↦ e (c.symm q)) (c (e.symm p.1)) (chartD x₀ (c (e.symm p.1)) (B w w'))) e2.symm

end Independence

variable (E M W) in
/-- **A symmetric first order system, given by its energy form.** The form `A_{x,z}(w, w')`, a tangent vector at `x`, is such that
`σ(A_{x,z}(w, w')) = ⟨S_{x,z}(σ) w, w'⟩` for a covector `σ`; it is symmetric, and of class `C¹` in `(x, z)`, in the charts. The right side is given by
`w' ↦ ⟨f(x, z), w'⟩`; it is Lipschitz in `z`, locally uniformly in `x`. -/
structure FormSystem where
  /-- The energy form. -/
  form : ∀ x : M, W → W →L[ℝ] W →L[ℝ] TangentSpace 𝓘(ℝ, E) x
  /-- The right side. -/
  source : M → W → W →L[ℝ] ℝ
  symm : ∀ x z w w', form x z w w' = form x z w' w
  contDiffOn_form : ∀ x₀ : M, ContDiffOn ℝ 1 (readForm form x₀) ((chartAt E x₀).target ×ˢ univ)
  lipschitz_source : ∀ (x₀ : M) (z₀ : W), ∃ K, ∃ Z ∈ 𝓝 z₀, ∀ᶠ x in 𝓝 x₀, LipschitzOnWith K (source x) Z

namespace FormSystem

variable [FiniteDimensional ℝ E] (S : FormSystem E M W)

/-- The energy form at a point, with values in the model space. -/
def formE (x : M) (z : W) : W →L[ℝ] W →L[ℝ] E := S.form x z

/-- **`u` satisfies the system at `x`**: it is of class `C¹` at `x`, and `⟨S_{x,u(x)}(du), w'⟩ = ⟨f(x, u(x)), w'⟩` for every `w'`. The left side is the trace of
`v ↦ A_{x,u(x)}(du(v), w')`, an endomorphism of the tangent space. -/
def SolvesAt (u : M → W) (x : M) : Prop :=
  ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, W) 1 u x ∧ ∀ w', traceL E ((S.formE x (u x)).flip w' ∘L dMap u x) = S.source x (u x) w'

theorem SolvesAt.congr (f g : M → W) (x : M) (h : f =ᶠ[𝓝 x] g) (hf : S.SolvesAt f x) : S.SolvesAt g x := by
  refine ⟨hf.1.congr_of_eventuallyEq h.symm, fun w' ↦ ?_⟩
  have h1 : (dMap f x : E →L[ℝ] W) = dMap g x := h.mfderiv_eq
  rw [← h1, ← h.self_of_nhds]
  exact hf.2 w'

/-- **The equation of the system.** -/
def equation : Equation M W := localEquation S.SolvesAt (SolvesAt.congr S)

theorem isSolution_iff {u : M → W} : S.equation.IsSolution u ↔ ∀ x, S.SolvesAt u x := localEquation_isSolution_iff

variable [IsManifold 𝓘(ℝ, E) 1 M] {S}

omit [FiniteDimensional ℝ E] in
theorem symmD_comp_chartD (x₀ : M) {q : E} (hq : q ∈ (chartAt E x₀).target) :
    symmD x₀ q ∘L chartD x₀ q = .id ℝ E := by
  have h := (mdifferentiable_chart (I := 𝓘(ℝ, E)) x₀).symm_comp_deriv ((chartAt E x₀).map_target hq)
  rw [(chartAt E x₀).right_inv hq] at h
  exact h

omit [FiniteDimensional ℝ E] in
theorem fderiv_comp_chart_symm {u : M → W} (x₀ : M) {q : E} (hq : q ∈ (chartAt E x₀).target)
    (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, W) 1 u ((chartAt E x₀).symm q)) :
    fderiv ℝ (u ∘ (chartAt E x₀).symm) q =
      dMap u ((chartAt E x₀).symm q) ∘L symmD x₀ q := by
  have h := mfderiv_comp q (hu.mdifferentiableAt one_ne_zero)
    ((Causal.contMDiffAt_chart_symm (M := M) hq).mdifferentiableAt one_ne_zero)
  rw [mfderiv_eq_fderiv] at h
  exact h

/-- **The principal part, read in a chart.** -/
theorem traceL_readForm {v : M → W} (x₀ : M) {q : E} (hq : q ∈ (chartAt E x₀).target)
    (hv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, W) 1 v ((chartAt E x₀).symm q)) (z w' : W) :
    traceL E ((readForm S.form x₀ (q, z)).flip w' ∘L fderiv ℝ (v ∘ (chartAt E x₀).symm) q) =
      traceL E ((S.formE ((chartAt E x₀).symm q) z).flip w' ∘L dMap v ((chartAt E x₀).symm q)) := by
  rw [fderiv_comp_chart_symm x₀ hq hv]
  exact traceL_conj (D := chartD x₀ q) (T := (S.formE ((chartAt E x₀).symm q) z).flip w' ∘L dMap v ((chartAt E x₀).symm q))
    (symmD_comp_chartD x₀ hq)

variable [FiniteDimensional ℝ W] {u v : M → W} {p : M} {φ : M → ℝ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [NormedSpace ℝ E] [IsManifold 𝓘(ℝ, E) 1 M] in
theorem tendsto_chart_symm (p : M) : Tendsto (chartAt E p).symm (𝓝 (chartAt E p p)) (𝓝 p) := by
  have h := (chartAt E p).continuousAt_symm (mem_chart_target E p)
  rwa [ContinuousAt, (chartAt E p).left_inv (mem_chart_source E p)] at h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem contDiffAt_comp_chart_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F} (x₀ : M) {q : E}
    (hq : q ∈ (chartAt E x₀).target) (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f ((chartAt E x₀).symm q)) :
    ContDiffAt ℝ 1 (f ∘ (chartAt E x₀).symm) q :=
  contMDiffAt_iff_contDiffAt.1 (hf.comp q (Causal.contMDiffAt_chart_symm hq))

omit [FiniteDimensional ℝ E] in
/-- **The energy form is symmetric hyperbolic, in the chart at `p`**, if `dφ` is positive on the energy currents. -/
theorem symmHypAt_readForm (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, W) 1 u p)
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ p) (hpos : ∀ w ≠ 0, 0 < dAt φ (⟨p, S.form p (u p) w w⟩ : TangentBundle 𝓘(ℝ, E) M)) :
    SymmHypAt (fun q ↦ readForm S.form p (q, u ((chartAt E p).symm q))) (fderiv ℝ (φ ∘ (chartAt E p).symm) (chartAt E p p))
      (chartAt E p p) := by
  have hp := mem_chart_target E p
  have hp' : (chartAt E p).symm (chartAt E p p) = p := (chartAt E p).left_inv (mem_chart_source E p)
  refine ⟨?_, Eventually.of_forall fun q w w' ↦ ?_, ?_⟩
  · have h1 : ContDiffAt ℝ 1 (readForm S.form p) (chartAt E p p, u ((chartAt E p).symm (chartAt E p p))) :=
      (S.contDiffOn_form p).contDiffAt (((chartAt E p).open_target.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)
    exact h1.comp (chartAt E p p) (contDiffAt_id.prodMk (contDiffAt_comp_chart_symm p hp (by rwa [hp'])))
  · exact congrArg (chartD p q) (S.symm ((chartAt E p).symm q) (u ((chartAt E p).symm q)) w w')
  · set σ := fderiv ℝ (φ ∘ (chartAt E p).symm) (chartAt E p p) with hσ
    refine exists_coercive ((ContinuousLinearMap.compL ℝ W E ℝ σ) ∘L
      readForm S.form p (chartAt E p p, u ((chartAt E p).symm (chartAt E p p)))) fun w hw ↦ ?_
    have h1 := fderiv_comp_chart_symm p hp (by rwa [hp'] : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ ((chartAt E p).symm (chartAt E p p)))
    have h2 := symmD_comp_chartD p hp
    change 0 < σ (chartD p (chartAt E p p) (S.formE ((chartAt E p).symm (chartAt E p p)) (u ((chartAt E p).symm (chartAt E p p))) w w))
    rw [hσ, h1]
    change 0 < dMap φ ((chartAt E p).symm (chartAt E p p)) ((symmD p (chartAt E p p) ∘L chartD p (chartAt E p p))
      (S.formE ((chartAt E p).symm (chartAt E p p)) (u ((chartAt E p).symm (chartAt E p p))) w w))
    rw [h2, hp']
    exact hpos w hw

omit [FiniteDimensional ℝ W] in
/-- **The difference of two solutions satisfies the inequality of the energy lemma**, in the chart at `p`. The coefficients are those of `u`. -/
theorem exists_le_of_solvesAt (hu : ∀ᶠ x in 𝓝 p, S.SolvesAt u x) (hv : ∀ᶠ x in 𝓝 p, S.SolvesAt v x) (hvu : v p = u p) :
    ∃ C : ℝ, ∀ᶠ q in 𝓝 (chartAt E p p), ∀ w', |traceL E ((readForm S.form p (q, u ((chartAt E p).symm q))).flip w' ∘L
      fderiv ℝ (v ∘ (chartAt E p).symm - u ∘ (chartAt E p).symm) q)| ≤
        C * ‖(v ∘ (chartAt E p).symm - u ∘ (chartAt E p).symm) q‖ * ‖w'‖ := by
  set e := chartAt E p with he
  have hp : e p ∈ e.target := mem_chart_target E p
  have hp' : e.symm (e p) = p := e.left_inv (mem_chart_source E p)
  have ht : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := tendsto_chart_symm p
  have cu : ContDiffAt ℝ 1 (u ∘ e.symm) (e p) := contDiffAt_comp_chart_symm p hp (by rw [← he, hp']; exact hu.self_of_nhds.1)
  have cv : ContDiffAt ℝ 1 (v ∘ e.symm) (e p) := contDiffAt_comp_chart_symm p hp (by rw [← he, hp']; exact hv.self_of_nhds.1)
  -- the coefficients are Lipschitz
  have h1 : ContDiffAt ℝ 1 (readForm S.form p) (e p, u p) :=
    (S.contDiffOn_form p).contDiffAt ((e.open_target.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)
  obtain ⟨K, N, hN, hK⟩ := h1.exists_lipschitzOnWith
  obtain ⟨K', Z, hZ, hK'⟩ := S.lipschitz_source p (u p)
  have tu : Tendsto (fun q ↦ (q, u (e.symm q))) (𝓝 (e p)) (𝓝 (e p, u p)) := by
    have := (continuousAt_id (x := e p)).prodMk cu.continuousAt
    simpa [ContinuousAt, hp'] using this
  have tv : Tendsto (fun q ↦ (q, v (e.symm q))) (𝓝 (e p)) (𝓝 (e p, u p)) := by
    have := (continuousAt_id (x := e p)).prodMk cv.continuousAt
    simpa [ContinuousAt, hp', hvu] using this
  have hB : ∀ᶠ q in 𝓝 (e p), ‖fderiv ℝ (v ∘ e.symm) q‖ < ‖fderiv ℝ (v ∘ e.symm) (e p)‖ + 1 :=
    ((cv.fderiv_right (m := 0) (by norm_num)).continuousAt).norm.eventually_lt_const (lt_add_one _)
  set B := ‖fderiv ℝ (v ∘ e.symm) (e p)‖ + 1
  have hB0 : 0 ≤ B := by positivity
  refine ⟨‖traceL E‖ * K * B + K', ?_⟩
  filter_upwards [e.open_target.mem_nhds hp, ht.eventually hu, ht.eventually hv, tu hN, tv hN, ht.eventually hK',
    (tu.snd_nhds) hZ, (tv.snd_nhds) hZ, hB] with q hq su sv nu nv hKq zu zv hBq w'
  have eu := traceL_readForm (S := S) p hq su.1 (u (e.symm q)) w'
  have ev := traceL_readForm (S := S) p hq sv.1 (v (e.symm q)) w'
  rw [← he, su.2 w'] at eu
  rw [← he, sv.2 w'] at ev
  have dv := (contDiffAt_comp_chart_symm p hq sv.1).differentiableAt one_ne_zero
  have du := (contDiffAt_comp_chart_symm p hq su.1).differentiableAt one_ne_zero
  rw [← he] at dv du
  set Au := readForm S.form p (q, u (e.symm q))
  set Av := readForm S.form p (q, v (e.symm q))
  have e1 : traceL E (Au.flip w' ∘L fderiv ℝ (v ∘ e.symm - u ∘ e.symm) q) =
      traceL E ((Au - Av).flip w' ∘L fderiv ℝ (v ∘ e.symm) q) +
        (S.source (e.symm q) (v (e.symm q)) - S.source (e.symm q) (u (e.symm q))) w' := by
    have h2 : Au.flip w' ∘L fderiv ℝ (v ∘ e.symm - u ∘ e.symm) q = (Au - Av).flip w' ∘L fderiv ℝ (v ∘ e.symm) q +
        Av.flip w' ∘L fderiv ℝ (v ∘ e.symm) q - Au.flip w' ∘L fderiv ℝ (u ∘ e.symm) q := by
      rw [fderiv_sub dv du]; ext z; simp
    rw [h2, map_sub, map_add, eu, ev, sub_apply]
    ring
  rw [e1]
  set δ := ‖(v ∘ e.symm - u ∘ e.symm) q‖ with hδ
  have hδ' : δ = ‖v (e.symm q) - u (e.symm q)‖ := rfl
  have b1 : ‖Au - Av‖ ≤ K * δ := by
    refine (hK.norm_sub_le nu nv).trans_eq ?_
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), hδ', norm_sub_rev]
  have b2 : ‖S.source (e.symm q) (v (e.symm q)) - S.source (e.symm q) (u (e.symm q))‖ ≤ K' * δ := hKq.norm_sub_le zv zu
  have b3 : |traceL E ((Au - Av).flip w' ∘L fderiv ℝ (v ∘ e.symm) q)| ≤ ‖traceL E‖ * (K * δ * ‖w'‖ * B) := by
    refine ((traceL E).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_ hBq.le (norm_nonneg _) (by positivity))
    refine ((Au - Av).flip.le_opNorm w').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rwa [ContinuousLinearMap.opNorm_flip]
  have b4 := (ContinuousLinearMap.le_opNorm (S.source (e.symm q) (v (e.symm q)) - S.source (e.symm q) (u (e.symm q))) w').trans
    (mul_le_mul_of_nonneg_right b2 (norm_nonneg _))
  rw [Real.norm_eq_abs] at b4
  refine (abs_add_le _ _).trans ((add_le_add b3 b4).trans_eq ?_)
  ring

omit [FiniteDimensional ℝ E] in
/-- Near a point where `dφ ≠ 0`, each point is a limit of points where `φ` is smaller, on a manifold. -/
theorem _root_.SymmetricHyperbolic.eventually_frequently_lt_of_dAt_pos (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ p) {z : TangentSpace 𝓘(ℝ, E) p}
    (hz : 0 < dAt φ (⟨p, z⟩ : TangentBundle 𝓘(ℝ, E) M)) : ∀ᶠ x in 𝓝 p, ∃ᶠ y in 𝓝 x, φ y < φ x := by
  have hp := mem_chart_target E p
  have hps := mem_chart_source E p
  have hp' : (chartAt E p).symm (chartAt E p p) = p := (chartAt E p).left_inv hps
  have h1 := fderiv_comp_chart_symm p hp (by rwa [hp'] : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ ((chartAt E p).symm (chartAt E p p)))
  have hd : fderiv ℝ (φ ∘ (chartAt E p).symm) (chartAt E p p) ≠ 0 := fun h0 ↦ by
    have h2 : (0 : E →L[ℝ] ℝ) (chartD p (chartAt E p p) z) = dMap φ ((chartAt E p).symm (chartAt E p p))
        ((symmD p (chartAt E p p) ∘L chartD p (chartAt E p p)) z) := by rw [← h0, h1]; rfl
    rw [symmD_comp_chartD p hp, hp'] at h2
    exact hz.ne h2
  filter_upwards [((chartAt E p).continuousAt hps).eventually
    (eventually_frequently_lt (contDiffAt_comp_chart_symm p hp (by rwa [hp'])) hd), (chartAt E p).open_source.mem_nhds hps] with x hx hxs
  have h2 : Tendsto (chartAt E p).symm (𝓝 (chartAt E p x)) (𝓝 x) := by
    have := (chartAt E p).continuousAt_symm ((chartAt E p).map_source hxs)
    rwa [ContinuousAt, (chartAt E p).left_inv hxs] at this
  refine h2.frequently (hx.mono fun q hq ↦ ?_)
  rwa [Function.comp_apply, Function.comp_apply, (chartAt E p).left_inv hxs] at hq

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [NormedSpace ℝ W] in
/-- Two continuous maps equal where `φ < φ(p)` are equal at `p`, if `dφ ≠ 0` at `p`. -/
theorem eq_of_forall_lt {f g : M → W} (hf : ContinuousAt f p) (hg : ContinuousAt g p) (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ p)
    {z : TangentSpace 𝓘(ℝ, E) p} (hz : 0 < dAt φ (⟨p, z⟩ : TangentBundle 𝓘(ℝ, E) M)) (h : ∀ᶠ x in 𝓝 p, φ x < φ p → f x = g x) :
    f p = g p := by
  by_contra hne
  have h4 : ∀ᶠ x in 𝓝 p, f x ≠ g x := (hf.sub hg).eventually_ne (sub_ne_zero.2 hne) |>.mono fun x hx ↦ sub_ne_zero.1 hx
  obtain ⟨q, h5, h6, h7⟩ := ((eventually_frequently_lt_of_dAt_pos hφ hz).self_of_nhds.and_eventually (h.and h4)).exists
  exact h7 (h6 h5)

/-- **The energy lemma for two solutions of the system, on the manifold**: `u` and `v` satisfy the system near `p`, `dφ_p` is positive on the
energy currents of `u` at `p`, and `v = u` where `φ < φ(p)`, near `p`. Then `v = u` near `p`. -/
theorem eventuallyEq_of_lt (hu : ∀ᶠ x in 𝓝 p, S.SolvesAt u x) (hv : ∀ᶠ x in 𝓝 p, S.SolvesAt v x)
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ p) (hpos : ∀ w ≠ 0, 0 < dAt φ (⟨p, S.form p (u p) w w⟩ : TangentBundle 𝓘(ℝ, E) M))
    (h : ∀ᶠ x in 𝓝 p, φ x < φ p → v x = u x) : v =ᶠ[𝓝 p] u := by
  rcases subsingleton_or_nontrivial W with hW | hW
  · exact Eventually.of_forall fun x ↦ Subsingleton.elim _ _
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hp := mem_chart_target E p
  have hp' : (chartAt E p).symm (chartAt E p p) = p := (chartAt E p).left_inv (mem_chart_source E p)
  have hvu := eq_of_forall_lt hv.self_of_nhds.1.continuousAt hu.self_of_nhds.1.continuousAt hφ (hpos w hw) h
  obtain ⟨C, hC⟩ := exists_le_of_solvesAt hu hv hvu
  have key := eventuallyEq_zero_of_lt (symmHypAt_readForm hu.self_of_nhds.1 hφ hpos)
    (contDiffAt_comp_chart_symm p hp (by rwa [hp']))
    ((contDiffAt_comp_chart_symm p hp (by rw [hp']; exact hv.self_of_nhds.1)).sub
      (contDiffAt_comp_chart_symm p hp (by rw [hp']; exact hu.self_of_nhds.1))) hC
    (((tendsto_chart_symm p).eventually h).mono fun q hq hlt ↦ sub_eq_zero.2 (hq (by simpa [hp'] using hlt)))
  filter_upwards [((chartAt E p).continuousAt (mem_chart_source E p)).eventually key,
    (chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with x hx hxs
  have h1 : v ((chartAt E p).symm (chartAt E p x)) - u ((chartAt E p).symm (chartAt E p x)) = 0 := hx
  rw [(chartAt E p).left_inv hxs] at h1
  exact sub_eq_zero.1 h1

/-- The opposite of the energy form, with the opposite right side: the same solutions. -/
def neg (S : FormSystem E M W) : FormSystem E M W where
  form x z := -S.form x z
  source x z := -S.source x z
  symm x z w w' := congrArg Neg.neg (S.symm x z w w')
  contDiffOn_form x₀ := by
    refine (S.contDiffOn_form x₀).neg.congr fun p _ ↦ ?_
    ext w w'
    exact map_neg (chartD x₀ p.1) (S.formE ((chartAt E x₀).symm p.1) p.2 w w')
  lipschitz_source x₀ z₀ := by
    obtain ⟨K, Z, hZ, h⟩ := S.lipschitz_source x₀ z₀
    refine ⟨K, Z, hZ, h.mono fun x hx ↦ LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    rw [dist_neg_neg]
    exact hx.dist_le_mul a ha b hb

omit [IsManifold 𝓘(ℝ, E) 1 M] [FiniteDimensional ℝ W] in
theorem SolvesAt.neg {x : M} (h : S.SolvesAt u x) : S.neg.SolvesAt u x := by
  refine ⟨h.1, fun w' ↦ ?_⟩
  have h1 : (S.neg.formE x (u x)).flip w' ∘L dMap (E := E) u x = -((S.formE x (u x)).flip w' ∘L dMap (E := E) u x) := by ext; rfl
  rw [h1, map_neg, h.2 w']
  rfl

/-- **The same from the other side**: `v = u` where `φ > φ(p)`. -/
theorem eventuallyEq_of_gt (hu : ∀ᶠ x in 𝓝 p, S.SolvesAt u x) (hv : ∀ᶠ x in 𝓝 p, S.SolvesAt v x)
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ p) (hpos : ∀ w ≠ 0, 0 < dAt φ (⟨p, S.form p (u p) w w⟩ : TangentBundle 𝓘(ℝ, E) M))
    (h : ∀ᶠ x in 𝓝 p, φ p < φ x → v x = u x) : v =ᶠ[𝓝 p] u := by
  refine eventuallyEq_of_lt (S := S.neg) (φ := fun x ↦ -φ x) (hu.mono fun x hx ↦ SolvesAt.neg hx) (hv.mono fun x hx ↦ SolvesAt.neg hx) hφ.neg
    (fun w hw ↦ ?_) (h.mono fun x hx hlt ↦ hx (neg_lt_neg_iff.1 hlt))
  have h1 := Causal.dAt_neg (v := S.form p (u p) w w) (hφ.mdifferentiableAt one_ne_zero)
  have h2 := Causal.dAt_neg_vec (f := fun x ↦ -φ x) (v := S.form p (u p) w w)
  rw [h1, neg_neg] at h2
  exact h2.symm ▸ hpos w hw

/-! ### The theorem -/

variable {C : ClosedConeField E M}

omit [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, E) 1 M] in
/-- A solution on an open set satisfies the system near each of its points. -/
theorem eventually_solvesAt {V : Opens M} {v : V → W} (hv : v ∈ S.equation.Sol V) (hp : p ∈ V) :
    ∀ᶠ x in 𝓝 p, S.SolvesAt (zeroExt V v) x := by
  filter_upwards [V.isOpen.mem_nhds hp] with x hx using hv x hx

/-- **The energy current is causal, at the hypersurfaces** (`thm:energy`): let `u` be a solution of the system, and `C` a closed cone field which contains the
energy currents `A_{x,u(x)}(w, w)` of `u`, `w ≠ 0`. Then `u` is unique across the hypersurfaces of `C`. -/
theorem uniqueAcross (hu : S.equation.IsSolution u)
    (hC : ∀ (x : M) (w : W), w ≠ 0 → (⟨x, S.form x (u x) w w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ C.carrier) :
    UniqueAcross C S.equation u := by
  have hu' : ∀ p, ∀ᶠ x in 𝓝 p, S.SolvesAt u x := fun p ↦ Eventually.of_forall (S.isSolution_iff.1 hu)
  constructor
  · intro V p hp v hv φ hφ hinc h
    have hφ' := (hφ.contMDiffAt (V.isOpen.mem_nhds hp)).of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞)
    have h1 := eventuallyEq_of_lt (hu' p) (eventually_solvesAt hv hp) hφ' (fun w hw ↦ hinc _ (hC p w hw)) (by
      filter_upwards [V.isOpen.mem_nhds hp] with x hx hlt
      rw [zeroExt_of_mem hx]
      exact h ⟨x, hx⟩ hlt)
    filter_upwards [h1] with x hx hxV
    rw [← hx, zeroExt_of_mem hxV]
  · intro V p hp v hv φ hφ hinc h
    have hφ' := (hφ.contMDiffAt (V.isOpen.mem_nhds hp)).of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞)
    have h1 := eventuallyEq_of_gt (hu' p) (eventually_solvesAt hv hp) hφ' (fun w hw ↦ hinc _ (hC p w hw)) (by
      filter_upwards [V.isOpen.mem_nhds hp] with x hx hlt
      rw [zeroExt_of_mem hx]
      exact h ⟨x, hx⟩ hlt)
    filter_upwards [h1] with x hx hxV
    rw [← hx, zeroExt_of_mem hxV]

/-- **The energy current is causal** (`thm:energy`), for a system given by its energy form. The open cone field of `P` may be empty. -/
theorem dominates [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] {P : ConePair E M}
    (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) (hu : S.equation.IsSolution u)
    (hC : ∀ (x : M) (w : W), w ≠ 0 → (⟨x, S.form x (u x) w w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ P.causal.carrier) :
    P.causality.Dominates S.equation u :=
  (uniqueAcross hu hC).dominates hreg

end FormSystem

end SymmetricHyperbolic
