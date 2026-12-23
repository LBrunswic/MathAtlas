import Lorentz.C0ConeSandwich.Extension
import Lorentz.C0Curves.Definitions
import Lorentz.LipschitzPushUp.Model
import Lorentz.IsometricEmbedding

/-!
# Near-Minkowskian charts of a continuous metric: Sbierski 1507.00601, Lemma 2.4

Target T-loc-c0-cone-sandwich (`programme/roadmap.toml`; layer 3, model C0). Certified:

* **`schwlem:NormalForm`** — Lemma 2.4, `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex:258–278`:
  `Lorentz.Metric.sbierski_lemma_2_4`.

The statement, with the macro `\ed` written out:

> Let $(M,g)$ be a Lorentzian manifold with a continuous metric $g$, and let $\gamma : [-1,0] \to M$ be a timelike
> curve. After a possible reparametrisation of $\gamma$, we can find for every $\delta >0$ an open neighbourhood $U$ of
> $\gamma(0)$, an $\varepsilon >0$, and a coordinate chart $\varphi : U \to (-\varepsilon, \varepsilon)^{d+1}$ such that
> 1. $\varphi\big(\gamma(0)\big) = (0,\ldots, 0)$
> 2. $(\varphi \circ \gamma) (s) = (s,0, \ldots, 0) $ holds for $s \in (-\varepsilon, 0]$
> 3. $g_{\mu \nu}(0) = m_{\mu \nu}$
> 4. $\big| \,g_{\mu \nu}(x) - m_{\mu \nu} \,\big| < \delta $ holds for all $x \in (-\varepsilon , \varepsilon)^{d+1}$
>
> are satisfied, where $m_{\mu \nu} = \mathrm{diag}(-1, 1, \ldots, 1)$ is the Minkowski metric on $\R^{d+1}$.

* `Metric.sbierski_lemma_2_4`: the lemma, for a curve piecewise of class C^n, `n ≤ ∞` (`n = ∞` is the paper's).
* `Metric.exists_nearMinkowskiChart`: the same at a point, `∂/∂x₀` a multiple of a given timelike vector.
* `Metric.exists_nearMinkowskiChart_of_curve`: the construction, `φ⁻¹(x) = ψ⁻¹(c(x₀) - x₀ c'(0) + L x)`, with `ψ` a chart,
  `c` the curve in `ψ` and `L` an orthonormal basis (`IsLorentzForm.exists_frame`), and the inverse function theorem.
* `Metric.components`, `Metric.IsNearMinkowskiChart`, `coordBox`, `minkowskiMatrix`: the words of the statement.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `g` continuous | ✓ carried |
| `γ : [-1, 0] → M` a timelike curve (Def 2.1) | ✓ carried: `Metric.IsPiecewiseTimelikeCurve`, with corners; class C^n, `n ≠ 0`, `n ≤ ∞` |
| `M` smooth of dimension `d + 1 ≥ 2` | ⚠ weakened: class C^n, dimension `d + 1 ≥ 1`, modelled on any `E` of this dimension |
| `M` Hausdorff, second countable (`:228`) | ⚠ weakened: not used |

## SCOPE (disclosed)

* « After a possible reparametrisation »: `s ↦ γ(k s)`, `k > 0`, as in the paper's proof (« a linear change of
  parameter »). `k` does not depend on `δ`. The new curve is over `[-1/k, 0]`; that `k s ∈ [-1, 0]` for `s ∈ (-ε, 0]` is in
  the conclusion.
* `φ : U → (-ε, ε)^{d+1}` is printed; here it is onto the box (`φ.target = coordBox d ε`), since point 4 is about every point
  of the box.
* A chart is a homeomorphism of an open set, of class C^n with its inverse. For `M` modelled on `ℝ^{d+1}` it is in the
  maximal atlas (`Metric.IsNearMinkowskiChart.mem_maximalAtlas`).
* « Smooth » on the last piece of `γ` includes its end `0` (`Lorentz.C0Curves.Definitions`, SCOPE). The footnote's map `F`
  needs the curve for `s > 0`: it is extended by `exists_contDiffOn_extension`. With a linear change of
  parameter this is necessary: point 2 with a smooth `φ` makes the last piece extend smoothly past `0`
  (`Metric.IsNearMinkowskiChart.exists_extension`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

/-! ## 1. The space `ℝ^{d+1}`, the box, the matrix `m` -/

/-- `ℝ^{d+1}` with its Euclidean norm. The coordinates are `x 0, …, x d`. -/
abbrev CoordSpace (d : ℕ) : Type := EuclideanSpace ℝ (Fin (d + 1))

/-- The coordinate vector `∂/∂x_μ`. -/
abbrev stdVec {d : ℕ} (μ : Fin (d + 1)) : CoordSpace d := EuclideanSpace.single μ (1 : ℝ)

/-- The box `(-ε, ε)^{d+1}`. -/
def coordBox (d : ℕ) (ε : ℝ) : Opens (CoordSpace d) where
  carrier := {x | ∀ μ, x μ ∈ Ioo (-ε) ε}
  is_open' := by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun μ ↦ isOpen_Ioo.preimage (by fun_prop : Continuous fun x : CoordSpace d ↦ x μ)

@[simp] theorem mem_coordBox {d : ℕ} {ε : ℝ} {x : CoordSpace d} :
    x ∈ coordBox d ε ↔ ∀ μ, x μ ∈ Ioo (-ε) ε := Iff.rfl

theorem zero_mem_coordBox {d : ℕ} {ε : ℝ} (hε : 0 < ε) : (0 : CoordSpace d) ∈ coordBox d ε :=
  fun μ ↦ by simpa using hε

theorem coordBox_mono {d : ℕ} {ε ε' : ℝ} (h : ε ≤ ε') : coordBox d ε ≤ coordBox d ε' := fun _ hx μ ↦
  ⟨by linarith [(hx μ).1], (hx μ).2.trans_le h⟩

theorem convex_coordBox (d : ℕ) (ε : ℝ) : Convex ℝ (coordBox d ε : Set (CoordSpace d)) := by
  have h : (coordBox d ε : Set (CoordSpace d)) = ⋂ μ, (EuclideanSpace.proj μ : CoordSpace d →L[ℝ] ℝ) ⁻¹' Ioo (-ε) ε := by
    ext x; simp [coordBox]
  rw [h]
  exact convex_iInter fun μ ↦ (convex_Ioo _ _).linear_preimage (EuclideanSpace.proj μ : CoordSpace d →L[ℝ] ℝ).toLinearMap

/-- The boxes are a basis of neighbourhoods of `0`. -/
theorem exists_coordBox_subset {d : ℕ} {S : Set (CoordSpace d)} (hS : S ∈ 𝓝 (0 : CoordSpace d)) :
    ∃ ε > 0, (coordBox d ε : Set (CoordSpace d)) ⊆ S := by
  have h1 : Tendsto (fun f : Fin (d + 1) → ℝ ↦ (WithLp.toLp 2 f : CoordSpace d)) (𝓝 0) (𝓝 0) :=
    (PiLp.continuous_toLp 2 _).tendsto 0
  obtain ⟨ε, hε, h2⟩ := _root_.Metric.mem_nhds_iff.1 (h1 hS)
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  have h3 : x.ofLp ∈ _root_.Metric.ball (0 : Fin (d + 1) → ℝ) ε := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hε]
    exact fun μ ↦ abs_lt.2 (hx μ)
  exact h2 h3

/-- The matrix `m = diag(-1, 1, …, 1)` of the Minkowski metric. -/
def minkowskiMatrix (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.diagonal (Fin.cons (-1) fun _ ↦ 1)

/-! ## 2. The components of the metric in a chart, and the charts of the lemma -/

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-- The coordinate vector `∂/∂x_μ` of the chart `φ` at `φ⁻¹(x)`; for any `X` in place of `e_μ`, the vector of
components `X`. -/
def chartVector {d : ℕ} (φ : OpenPartialHomeomorph M (CoordSpace d)) (x X : CoordSpace d) :
    TangentSpace 𝓘(ℝ, E) (φ.symm x) :=
  mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) φ.symm x X

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- The component `g_{μν}(x) = g(∂/∂x_μ, ∂/∂x_ν)` in the chart `φ`, `x` in its image. -/
def Metric.components (g : Metric E M) {d : ℕ} (φ : OpenPartialHomeomorph M (CoordSpace d)) (x : CoordSpace d) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun μ ν ↦ g.val (φ.symm x) (chartVector φ x (stdVec μ)) (chartVector φ x (stdVec ν))

/-- **A chart of class C^n onto the box `(-ε, ε)^{d+1}` with `|g_{μν} - m_{μν}| < δ` there** (Lemma 2.4, point 4).
The domain of the chart is `φ.source`. -/
structure Metric.IsNearMinkowskiChart (g : Metric E M) (n : ℕ∞ω) {d : ℕ} (δ ε : ℝ)
    (φ : OpenPartialHomeomorph M (CoordSpace d)) : Prop where
  pos : 0 < ε
  target_eq : φ.target = coordBox d ε
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) n φ φ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) n φ.symm φ.target
  near : ∀ x ∈ coordBox d ε, ∀ μ ν, |g.components φ x μ ν - minkowskiMatrix d μ ν| < δ

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- A homeomorphism from an open set of `M` onto an open set of `E`, of class C^n with its inverse, is a chart of the C^n
structure: it belongs to mathlib's maximal atlas. -/
theorem mem_maximalAtlas_of_contMDiffOn {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M] {e : OpenPartialHomeomorph M E}
    (h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n e e.source) (h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n e.symm e.target) :
    e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M := by
  have key : ∀ f : OpenPartialHomeomorph E E, ContDiffOn ℝ n f f.source → ContDiffOn ℝ n f.symm f.target →
      f ∈ contDiffGroupoid n 𝓘(ℝ, E) := by
    intro f hf hf'
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simpa [contDiffPregroupoid] using ⟨hf, hf'⟩
  rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]
  intro e' he'
  have he'' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M := IsManifold.subset_maximalAtlas he'
  have h3 : ContDiffOn ℝ n (e.symm.trans e') (e.symm.trans e').source := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_of_mem_maximalAtlas he'').comp (h2.mono fun x hx ↦ hx.1) fun x hx ↦ hx.2)
  have h4 : ContDiffOn ℝ n (e'.symm.trans e) (e'.symm.trans e).source := contMDiffOn_iff_contDiffOn.1
    (h1.comp ((contMDiffOn_symm_of_mem_maximalAtlas he'').mono fun x hx ↦ hx.1) fun x hx ↦ hx.2)
  exact ⟨key _ h3 (by simpa using h4), key _ h4 (by simpa using h3)⟩

/-- On a manifold modelled on `ℝ^{d+1}` the charts of the lemma are in the maximal atlas. -/
theorem Metric.IsNearMinkowskiChart.mem_maximalAtlas {d : ℕ} {N : Type v} [TopologicalSpace N]
    [ChartedSpace (CoordSpace d) N] [IsManifold 𝓘(ℝ, CoordSpace d) 1 N] {n : ℕ∞ω} [IsManifold 𝓘(ℝ, CoordSpace d) n N]
    {g : Metric (CoordSpace d) N} {δ ε : ℝ} {φ : OpenPartialHomeomorph N (CoordSpace d)}
    (h : g.IsNearMinkowskiChart n δ ε φ) : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordSpace d) n N :=
  mem_maximalAtlas_of_contMDiffOn h.contMDiffOn h.contMDiffOn_symm

/-! ## 3. The orthonormalisation -/

/-- **An orthonormal basis of a Lorentzian form that starts with a given `u`, `B(u, u) = -1`** (« the Gram–Schmidt
orthonormalisation procedure, where we keep `∂/∂x₀` fixed »). -/
theorem IsLorentzForm.exists_frame [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d + 1)
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsLorentzForm B) {u : E} (hu : B u u = -1) :
    ∃ L : CoordSpace d ≃L[ℝ] E, L (stdVec 0) = u ∧
      ∀ μ ν, B (L (stdVec μ)) (L (stdVec ν)) = minkowskiMatrix d μ ν := by
  obtain ⟨t, -, ht⟩ := hB.signature
  have hpos : ∀ v, B u v = 0 → v ≠ 0 → 0 < B v v := fun v h1 h2 ↦
    Metric.pos_of_orthogonal_of_neg (LinearMap.mk₂ ℝ (fun a b ↦ B a b) (by simp) (by simp) (by simp) (by simp))
      hB.symm ht (show B u u < 0 by rw [hu]; norm_num) h1 h2
  set W : Submodule ℝ E := LinearMap.ker (B u).toLinearMap with hW
  have hne : (B u).toLinearMap ≠ 0 := fun h0 ↦ by
    have : B u u = 0 := congrArg (fun L : E →ₗ[ℝ] ℝ ↦ L u) h0
    rw [this] at hu; norm_num at hu
  have hfin : Module.finrank ℝ W = d := by
    have h1 : Module.finrank ℝ W + 1 = Module.finrank ℝ E := Module.Dual.finrank_ker_add_one_of_ne_zero hne
    omega
  obtain ⟨L, hL⟩ := exists_linearEquiv_euclidean
    (LinearMap.mk₂ ℝ (fun a b : W ↦ B (a : E) b) (by simp) (by simp) (by simp) (by simp))
    (fun a b ↦ hB.symm _ _) (fun a ha ↦ hpos a (LinearMap.mem_ker.1 a.2) (by simpa using ha)) hfin
  let S : CoordSpace d →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ x i.succ
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
  let A : CoordSpace d →ₗ[ℝ] E :=
    ((EuclideanSpace.proj 0 : CoordSpace d →L[ℝ] ℝ).toLinearMap).smulRight u + (W.subtype ∘ₗ L.symm.toLinearMap) ∘ₗ S
  have hA : ∀ x, A x = x 0 • u + (L.symm (S x) : E) := fun x ↦ rfl
  have hAA : ∀ x y : CoordSpace d, B (A x) (A y) = -(x 0 * y 0) + ∑ i : Fin d, x i.succ * y i.succ := by
    intro x y
    have h1 : ∀ w : W, B u w = 0 := fun w ↦ LinearMap.mem_ker.1 w.2
    have h2 : ∀ w : W, B w u = 0 := fun w ↦ (hB.symm _ _).trans (h1 w)
    have h3 : B (L.symm (S x) : E) (L.symm (S y) : E) = ∑ i : Fin d, x i.succ * y i.succ := by
      have h4 := hL (L.symm (S x)) (L.symm (S y))
      simp only [LinearEquiv.apply_symm_apply, LinearMap.mk₂_apply] at h4
      rw [← h4]
      simp [S, PiLp.inner_apply, mul_comm]
    rw [hA, hA]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h1, h2, h3, hu]
    ring
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : ∀ y : CoordSpace d, -(x 0 * y 0) + ∑ i : Fin d, x i.succ * y i.succ = 0 := fun y ↦ by rw [← hAA, hx]; simp
    ext μ
    have h2 := h1 (stdVec μ)
    induction μ using Fin.cases with
    | zero => simpa [Fin.succ_ne_zero] using h2
    | succ i => simpa [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm] using h2
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq A hinj (by simp [hd])).toContinuousLinearEquiv, ?_, fun μ ν ↦ ?_⟩
  · change A _ = u
    rw [hA]
    have : S (stdVec 0) = 0 := by ext i; simp [S]
    simp [this]
  · change B (A _) (A _) = _
    rw [hAA]
    refine Fin.cases ?_ (fun i ↦ ?_) μ <;> refine Fin.cases ?_ (fun j ↦ ?_) ν <;>
      simp [minkowskiMatrix, Matrix.diagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, eq_comm]

/-! ## 4. The chart along a curve -/

/-- **The chart straightens a curve.** Let `c` be a curve of class C^n in the preferred chart at `p`, over
`(-r, r)`, with `c(0) = p` and `g(c'(0), c'(0)) = -1`. For every `δ > 0` and every neighbourhood `N` of `p` there is a
chart of class C^n, with domain in `N`, onto a box `(-ε, ε)^{d+1}`, `ε ≤ r`, in which `c(s)` is `(s, 0, …, 0)`, with
`|g_{μν} - m_{μν}| < δ` on the box and `g_{μν} = m_{μν}` at its centre `p`. -/
theorem Metric.exists_nearMinkowskiChart_of_curve [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d + 1)
    (g : Metric E M) {n : ℕ∞ω} (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] (p : M) {c : ℝ → E} {r : ℝ} (hr : 0 < r)
    (hc : ContDiffOn ℝ n c (Ioo (-r) r)) (hc0 : c 0 = chartAt E p p)
    (hc1 : g.coordIn (chartAt E p) (c 0) (deriv c 0) (deriv c 0) = -1) {δ : ℝ} (hδ : 0 < δ) {N : Set M}
    (hN : N ∈ 𝓝 p) :
    ∃ (ε : ℝ) (φ : OpenPartialHomeomorph M (CoordSpace d)), g.IsNearMinkowskiChart n δ ε φ ∧ ε ≤ r ∧ φ.source ⊆ N ∧
      p ∈ φ.source ∧ φ p = 0 ∧
      (∀ s ∈ Ioo (-ε) ε, c s ∈ (chartAt E p).target ∧ (chartAt E p).symm (c s) ∈ φ.source ∧
        φ ((chartAt E p).symm (c s)) = s • stdVec 0) ∧
      (∀ μ ν, g.components φ 0 μ ν = minkowskiMatrix d μ ν) ∧
      (chartVector (E := E) φ 0 (stdVec 0) : E) = Metric.dsymm (chartAt E p) (c 0) (deriv c 0) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set ψ := chartAt E p with hψ
  have hψn : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M := IsManifold.chart_mem_maximalAtlas p
  have hψ1 : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas p
  have hpψ : p ∈ ψ.source := mem_chart_source E p
  have h1n : 1 ≤ n := ENat.one_le_iff_ne_zero_withTop.2 hn
  set u := deriv c 0 with hu
  have hB : IsLorentzForm (g.coordIn ψ (c 0)) := by
    have h1 := (Metric.mdifferentiable_of_mem_maximalAtlas hψ1)
    have hct : c 0 ∈ ψ.target := hc0 ▸ ψ.map_source hpψ
    refine (g.isLorentzForm_form (ψ.symm (c 0))).bilinearComp (Q := fun v ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (ψ.symm (c 0)) v)
      (fun v ↦ ?_) fun v hv ↦ ?_
    · have h2 := h1.symm_comp_deriv (ψ.map_target hct)
      rw [ψ.right_inv hct] at h2
      exact congrArg (fun L ↦ L v) h2
    · have h2 := congrArg (fun L ↦ L v) (h1.comp_symm_deriv hct)
      have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (ψ.symm (c 0)) (Metric.dsymm ψ (c 0) v) = v := h2
      rw [← h3, hv]; exact map_zero _
  obtain ⟨L, hL0, hL⟩ := hB.exists_frame hd hc1
  -- the inverse of the chart, read in `ψ`
  let pr : CoordSpace d →L[ℝ] ℝ := EuclideanSpace.proj 0
  let G : CoordSpace d → E := fun x ↦ c (pr x) - pr x • u + L x
  let DG : CoordSpace d → CoordSpace d →L[ℝ] E := fun x ↦ pr.smulRight (deriv c (pr x) - u) + L
  have hGn : ∀ x, pr x ∈ Ioo (-r) r → ContDiffAt ℝ n G x := fun x hx ↦
    (((hc.contDiffAt (Ioo_mem_nhds hx.1 hx.2)).comp x pr.contDiff.contDiffAt).sub
      (pr.contDiff.contDiffAt.smul contDiffAt_const)).add L.contDiff.contDiffAt
  have hGd : ∀ x, pr x ∈ Ioo (-r) r → HasFDerivAt G (DG x) x := fun x hx ↦ by
    have h1 : HasDerivAt c (deriv c (pr x)) (pr x) :=
      ((hc.contDiffAt (Ioo_mem_nhds hx.1 hx.2)).differentiableAt hn).hasDerivAt
    have h2 : HasFDerivAt (fun x ↦ c (pr x)) (pr.smulRight (deriv c (pr x))) x :=
      (h1.hasFDerivAt.comp x pr.hasFDerivAt).congr_fderiv (by ext v; simp)
    have h3 : HasFDerivAt (fun x ↦ pr x • u) (pr.smulRight u) x := pr.hasFDerivAt.smul_const u
    have h4 : HasFDerivAt (fun x ↦ L x) (L : CoordSpace d →L[ℝ] E) x := L.hasFDerivAt
    refine ((h2.sub h3).add h4).congr_fderiv ?_
    ext v
    simp [DG, smul_sub]
  have hπ0 : pr 0 = 0 := map_zero _
  have h0r : pr 0 ∈ Ioo (-r) r := by rw [hπ0]; exact ⟨by linarith, hr⟩
  have hG0 : G 0 = c 0 := by simp [G]
  have hDG0 : DG 0 = L := by simp [DG, hπ0, ← hu]
  have hDGc : ContinuousAt DG 0 := by
    have h1 : ContinuousAt (deriv c) (pr 0) :=
      ((hc.of_le h1n).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt (Ioo_mem_nhds h0r.1 h0r.2)
    have h2 : ContinuousAt (fun x ↦ deriv c (pr x) - u) 0 := (h1.comp pr.continuous.continuousAt).sub continuousAt_const
    have h3 : ContinuousAt (fun x ↦ ContinuousLinearMap.smulRightL ℝ (CoordSpace d) E pr (deriv c (pr x) - u)) 0 :=
      (ContinuousLinearMap.continuous _).continuousAt.comp h2
    exact h3.add continuousAt_const
  have hDL : HasFDerivAt G (L : CoordSpace d →L[ℝ] E) 0 := hDG0 ▸ hGd 0 h0r
  set Ψ := (hGn 0 h0r).toOpenPartialHomeomorph G hDL hn with hΨ
  have hΨG : ∀ x, Ψ x = G x := fun x ↦ rfl
  have hΨ0 : (0 : CoordSpace d) ∈ Ψ.source := (hGn 0 h0r).mem_toOpenPartialHomeomorph_source hDL hn
  have hGc : ContinuousAt G 0 := (hGn 0 h0r).continuousAt
  have hG0ψ : G 0 = ψ p := hG0.trans hc0
  -- the derivative of `ψ⁻¹ ∘ G`
  have hψG : ∀ x, pr x ∈ Ioo (-r) r → G x ∈ ψ.target → ∀ v,
      (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (fun x ↦ ψ.symm (G x)) x v : E) = Metric.dsymm ψ (G x) (DG x v) := by
    intro x hx hxt v
    have h1 := (contMDiffAt_symm_of_mem_maximalAtlas hψ1 hxt).mdifferentiableAt one_ne_zero
    have h2 := (hGd x hx).hasMFDerivAt
    have h3 := HasMFDerivAt.comp x h1.hasMFDerivAt h2
    exact congrArg (fun L ↦ L v) h3.mfderiv
  let K : CoordSpace d → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun x μ ν ↦
    g.coordIn ψ (G x) (DG x (stdVec μ)) (DG x (stdVec ν))
  have hK0 : ∀ μ ν, K 0 μ ν = minkowskiMatrix d μ ν := fun μ ν ↦ by
    simp only [K, hG0, hDG0]; exact hL μ ν
  have hKc : ∀ μ ν, ContinuousAt (fun x ↦ K x μ ν) 0 := fun μ ν ↦ by
    have h1 : ContinuousAt (fun x ↦ g.coordIn ψ (G x)) 0 :=
      ContinuousAt.comp_of_eq (g := g.coordIn ψ) (g.continuousAt_coordIn_chartAt p) hGc hG0ψ
    exact (h1.clm_apply (hDGc.clm_apply continuousAt_const)).clm_apply (hDGc.clm_apply continuousAt_const)
  -- the box
  have hS : ∀ᶠ x in 𝓝 (0 : CoordSpace d), x ∈ Ψ.source ∧ G x ∈ ψ.target ∧ ψ.symm (G x) ∈ N ∧
      DG x ∈ range ((↑) : (CoordSpace d ≃L[ℝ] E) → CoordSpace d →L[ℝ] E) ∧
      ∀ μ ν, |K x μ ν - minkowskiMatrix d μ ν| < δ := by
    have h1 := Ψ.open_source.mem_nhds hΨ0
    have h2 := hGc.preimage_mem_nhds (ψ.open_target.mem_nhds (hG0ψ ▸ ψ.map_source hpψ))
    have h3 : ContinuousAt (fun x ↦ ψ.symm (G x)) 0 :=
      ContinuousAt.comp_of_eq (g := ψ.symm) (ψ.continuousAt_symm (ψ.map_source hpψ)) hGc hG0ψ
    have h4 := h3.preimage_mem_nhds (by rwa [hG0ψ, ψ.left_inv hpψ])
    have h5 := hDGc.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds (hDG0 ▸ mem_range_self L))
    have h6 : ∀ᶠ x in 𝓝 (0 : CoordSpace d), ∀ μ ν, |K x μ ν - minkowskiMatrix d μ ν| < δ := by
      refine eventually_all.2 fun μ ↦ eventually_all.2 fun ν ↦ ?_
      refine ((hKc μ ν).sub continuousAt_const).abs.eventually_lt continuousAt_const ?_
      simpa [hK0] using hδ
    filter_upwards [h1, h2, h4, h5, h6] with x a b c e f using ⟨a, b, c, e, f⟩
  obtain ⟨ε₁, hε₁, hbox⟩ := exists_coordBox_subset hS
  set ε := min ε₁ r with hε
  have hε0 : 0 < ε := lt_min hε₁ hr
  have hbox : ∀ x ∈ coordBox d ε, _ := fun x hx ↦ hbox (coordBox_mono (min_le_left _ _) hx)
  have hboxr : ∀ x ∈ coordBox d ε, pr x ∈ Ioo (-r) r := fun x hx ↦ by
    have h1 : -ε < pr x := (hx 0).1
    exact ⟨by linarith [min_le_right ε₁ r], (hx 0).2.trans_le (min_le_right _ _)⟩
  set Φ := (Ψ.restrOpen (coordBox d ε) (coordBox d ε).isOpen).trans ψ.symm with hΦ
  have hΦs : Φ.source = coordBox d ε := by
    ext x
    simp only [hΦ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.symm_source]
    exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨(hbox x h).1, h⟩, (hbox x h).2.1⟩⟩
  have hΦv : ∀ x, Φ x = ψ.symm (G x) := fun x ↦ rfl
  have hΦe : (Φ : CoordSpace d → M) = fun x ↦ ψ.symm (G x) := rfl
  have h0b : (0 : CoordSpace d) ∈ coordBox d ε := zero_mem_coordBox hε0
  have hΦ0 : Φ 0 = p := by rw [hΦv, hG0ψ, ψ.left_inv hpψ]
  have hcomp : ∀ x ∈ coordBox d ε, ∀ μ ν, g.components Φ.symm x μ ν = K x μ ν := by
    intro x hx μ ν
    have h1 : ∀ v, (chartVector Φ.symm x v : E) = Metric.dsymm ψ (G x) (DG x v) := fun v ↦
      hψG x (hboxr x hx) (hbox x hx).2.1 v
    change g.form (ψ.symm (G x)) (chartVector Φ.symm x (stdVec μ) : E) (chartVector Φ.symm x (stdVec ν) : E) = _
    rw [h1, h1]
    rfl
  have hsrc : ∀ {x}, x ∈ coordBox d ε → Φ x ∈ Φ.target := fun hx ↦ Φ.map_source (hΦs ▸ hx)
  refine ⟨ε, Φ.symm, ⟨hε0, hΦs, ?_, ?_, fun x hx μ ν ↦ ?_⟩, min_le_right _ _, ?_, ?_, ?_, ?_, fun μ ν ↦ ?_, ?_⟩
  · -- the chart is C^n
    intro q hq
    have hq' : q ∈ Φ.target := hq
    have hx : Φ.symm q ∈ coordBox d ε := by rw [← SetLike.mem_coe, ← hΦs]; exact Φ.map_target hq'
    have hqψ : q ∈ ψ.source := by
      rw [← Φ.right_inv hq', hΦv]; exact ψ.map_target (hbox _ hx).2.1
    have hψq : ψ q = G (Φ.symm q) := by
      conv_lhs => rw [← Φ.right_inv hq', hΦv]
      exact ψ.right_inv (hbox _ hx).2.1
    obtain ⟨D, hD⟩ := (hbox _ hx).2.2.2.1
    have hsy : Ψ.symm (ψ q) = Φ.symm q := by rw [hψq]; exact Ψ.left_inv (hbox _ hx).1
    have h1 : ContDiffAt ℝ n Ψ.symm (ψ q) := by
      refine Ψ.contDiffAt_symm (f₀' := D) ?_ ?_ ?_
      · rw [hψq]; exact Ψ.map_source (hbox _ hx).1
      · rw [hsy, hD]; exact hGd _ (hboxr _ hx)
      · rw [hsy]; exact hGn _ (hboxr _ hx)
    exact (ContMDiffAt.comp q h1.contMDiffAt (contMDiffAt_of_mem_maximalAtlas hψn hqψ)).contMDiffWithinAt
  · intro x hx
    have hx : x ∈ coordBox d ε := by rw [← SetLike.mem_coe, ← hΦs]; exact hx
    exact (ContMDiffAt.comp x (contMDiffAt_symm_of_mem_maximalAtlas hψn (hbox x hx).2.1)
      (hGn x (hboxr x hx)).contMDiffAt).contMDiffWithinAt
  · rw [hcomp x hx]; exact (hbox x hx).2.2.2.2 μ ν
  · intro q hq
    have hx : Φ.symm q ∈ coordBox d ε := by rw [← SetLike.mem_coe, ← hΦs]; exact Φ.map_target hq
    have h1 := (hbox _ hx).2.2.1
    rwa [← hΦv, Φ.right_inv hq] at h1
  · have := hsrc h0b
    rwa [hΦ0] at this
  · have := Φ.left_inv (hΦs ▸ h0b : (0 : CoordSpace d) ∈ Φ.source)
    rwa [hΦ0] at this
  · intro s hs
    have hsb : s • stdVec 0 ∈ coordBox d ε := fun μ ↦ by
      by_cases h : μ = 0
      · subst h; simpa using hs
      · simpa [h] using hε0
    have hG : G (s • stdVec 0) = c s := by
      have h1 : pr (s • stdVec 0) = s := by simp [pr]
      simp only [G, h1, map_smul, hL0]
      abel
    have h1 : Φ (s • stdVec 0) = ψ.symm (c s) := by rw [hΦv, hG]
    refine ⟨hG ▸ (hbox _ hsb).2.1, h1 ▸ hsrc hsb, ?_⟩
    rw [← h1]
    exact Φ.left_inv (hΦs ▸ hsb : _ ∈ Φ.source)
  · rw [hcomp 0 h0b, hK0]
  · refine (hψG 0 h0r (hbox 0 h0b).2.1 (stdVec 0)).trans ?_
    rw [hG0, hDG0]
    exact congrArg _ hL0

/-- A timelike vector, normalised, read in the preferred chart. -/
private theorem coordIn_normalise (g : Metric E M) (p : M) {v : TangentSpace 𝓘(ℝ, E) p} (hv : g.IsTimelike v) :
    0 < (√(-g.val p v v))⁻¹ ∧ ∀ w : E, w = (√(-g.val p v v))⁻¹ • (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) p v : E) →
      g.coordIn (chartAt E p) (chartAt E p p) w w = -1 ∧
        Metric.dsymm (chartAt E p) (chartAt E p p) w = (√(-g.val p v v))⁻¹ • (v : E) := by
  have h0 : 0 < -g.val p v v := neg_pos.2 hv
  have hp : p ∈ (chartAt E p).source := mem_chart_source E p
  have hψ : chartAt E p ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas p
  refine ⟨inv_pos.2 (Real.sqrt_pos.2 h0), ?_⟩
  rintro w rfl
  constructor
  · have h1 := g.val_eq_coordIn hψ hp v v
    have h4 : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (k : ℝ) (e : E), B (k • e) (k • e) = k * (k * B e e) := fun B k e ↦ by
      simp only [map_smul, smul_apply, smul_eq_mul]
    refine (h4 _ _ _).trans ?_
    rw [← h1]
    have h2 : √(-g.val p v v) * √(-g.val p v v) = -g.val p v v := Real.mul_self_sqrt h0.le
    have h3 : √(-g.val p v v) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    field_simp
    nlinarith
  · refine (map_smul (Metric.dsymm (chartAt E p) (chartAt E p p)) _ _).trans ?_
    exact congrArg (fun L ↦ (√(-g.val p v v))⁻¹ • (L v : E)) ((Metric.mdifferentiable_of_mem_maximalAtlas hψ).symm_comp_deriv hp)

/-- **At every point, with a given timelike direction**: for `v` timelike at `p` there is `k > 0` such that for every
`δ > 0` and every neighbourhood `N` of `p` some chart of class C^n, with domain in `N`, centred at `p`, maps onto a box,
with `|g_{μν} - m_{μν}| < δ` there, `g_{μν} = m_{μν}` at `p`, and `∂/∂x₀ = k v` at `p`. -/
theorem Metric.exists_nearMinkowskiChart [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d + 1)
    (g : Metric E M) {n : ℕ∞ω} (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] (p : M) {v : TangentSpace 𝓘(ℝ, E) p}
    (hv : g.IsTimelike v) : ∃ k > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ N ∈ 𝓝 p, ∃ (ε : ℝ) (φ : OpenPartialHomeomorph M (CoordSpace d)),
      g.IsNearMinkowskiChart n δ ε φ ∧ φ.source ⊆ N ∧ p ∈ φ.source ∧ φ p = 0 ∧
      (∀ μ ν, g.components φ 0 μ ν = minkowskiMatrix d μ ν) ∧ (chartVector (E := E) φ 0 (stdVec 0) : E) = k • (v : E) := by
  obtain ⟨hk, h1⟩ := coordIn_normalise g p hv
  set k := (√(-g.val p v v))⁻¹
  refine ⟨k, hk, fun δ hδ N hN ↦ ?_⟩
  set w : E := k • (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) p v : E) with hw
  obtain ⟨h2, h3⟩ := h1 w hw
  have hder : deriv (fun s : ℝ ↦ chartAt E p p + s • w) 0 = w := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (chartAt E p p)
    simpa using this.deriv
  obtain ⟨ε, φ, h4, -, h5, h6, h7, -, h8, h9⟩ := g.exists_nearMinkowskiChart_of_curve hd hn p
    (c := fun s ↦ chartAt E p p + s • w) one_pos (by fun_prop) (by simp) (by rw [hder]; simpa using h2) hδ hN
  exact ⟨ε, φ, h4, h5, h6, h7, h8, h9.trans (by rw [hder]; simp only [zero_smul, add_zero]; exact h3)⟩

/-! ## 5. Lemma 2.4 -/

/-- **Sbierski 1507.00601, Lemma 2.4**, for a timelike curve `γ : [-1, 0] → M` piecewise of class C^n (`n = ∞`: piecewise
smooth), a continuous metric and no time orientation. After the linear reparametrisation `s ↦ γ(k s)`, with `k > 0` that
does not depend on `δ`, for every `δ > 0` there are `ε > 0` and a chart `φ` of class C^n onto `(-ε, ε)^{d+1}`, whose domain
`U = φ.source` contains `γ(0)`, with: (1) `φ(γ(0)) = 0`; (2) `φ(γ(k s)) = (s, 0, …, 0)` for `s ∈ (-ε, 0]`; (3) `g_{μν}(0) =
m_{μν}`; (4) `|g_{μν}(x) - m_{μν}| < δ` for `x ∈ (-ε, ε)^{d+1}` (in `IsNearMinkowskiChart`).

More than printed: `U` lies in a given neighbourhood `N` of `γ(0)`, and `∂/∂x₀` at the origin is the tangent of the
reparametrised curve. -/
theorem Metric.sbierski_lemma_2_4 [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d + 1)
    (g : Metric E M) {n : ℕ∞} (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] {γ : ℝ → M}
    (hγ : g.IsPiecewiseTimelikeCurve n (Icc (-1) 0) γ) :
    ∃ k > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ N ∈ 𝓝 (γ 0), ∃ (ε : ℝ) (φ : OpenPartialHomeomorph M (CoordSpace d)),
      g.IsNearMinkowskiChart n δ ε φ ∧ φ.source ⊆ N ∧ γ 0 ∈ φ.source ∧
      φ (γ 0) = 0 ∧
      (∀ s ∈ Ioc (-ε) 0, k * s ∈ Icc (-1) 0 ∧ γ (k * s) ∈ φ.source ∧ φ (γ (k * s)) = s • stdVec 0) ∧
      (∀ μ ν, g.components φ 0 μ ν = minkowskiMatrix d μ ν) ∧
      (chartVector (E := E) φ 0 (stdVec 0) : E) = k • (Metric.velocityOn (E := E) γ (Icc (-1) 0) 0 : E) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := by simp
  obtain ⟨a, ha, hca⟩ := hγ.piecewise.left 0 h0 (-1) (by simp) (by norm_num)
  have ha0 : a < 0 := ha.2
  have h0a : (0 : ℝ) ∈ Icc a 0 := right_mem_Icc.2 ha0.le
  set p := γ 0 with hp
  set ψ := chartAt E p with hψ
  have hψn : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M := IsManifold.chart_mem_maximalAtlas p
  have hψ1 : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas p
  have hpψ : p ∈ ψ.source := mem_chart_source E p
  have hda : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a 0) 0 := (hca 0 h0a).mdifferentiableWithinAt hn'
  have hd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc (-1) 0) 0 := hda.mono_of_mem_nhdsWithin (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha0)] with x hx hx'
    exact ⟨le_of_lt hx', hx.2⟩)
  have hv := hγ.timelike 0 h0 hd1
  set v : TangentSpace 𝓘(ℝ, E) p := Metric.velocityOn (E := E) γ (Icc (-1) 0) 0 with hvdef
  obtain ⟨hk, h1⟩ := coordIn_normalise g p hv
  set k := (√(-g.val p v v))⁻¹
  set w : E := k • (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ p v : E) with hw
  obtain ⟨h2, h3⟩ := h1 w hw
  -- the last piece of the curve in the chart
  have hf0 : HasDerivWithinAt (fun s ↦ ψ (γ s)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ p v : E) (Icc (-1) 0) 0 := by
    have h4 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (γ 0) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ p) :=
      ((contMDiffAt_of_mem_maximalAtlas hψ1 hpψ).mdifferentiableAt one_ne_zero).hasMFDerivAt
    let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ p
    let V : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc (-1) 0) 0
    have h5 : HasFDerivWithinAt (fun s ↦ ψ (γ s)) (A ∘L V) (Icc (-1) 0) 0 :=
      (h4.comp_hasMFDerivWithinAt (0 : ℝ) hd1.hasMFDerivWithinAt).hasFDerivWithinAt
    exact h5.hasDerivWithinAt
  have hcont : ContinuousWithinAt γ (Icc a 0) 0 := hca.continuousOn 0 h0a
  obtain ⟨δ', hδ', hsrc⟩ := _root_.Metric.mem_nhdsWithin_iff.1 (hcont (ψ.open_source.mem_nhds hpψ))
  rw [Real.ball_eq_Ioo] at hsrc
  set b₀ := max a (-(δ' / 2)) with hb₀
  have hb₀0 : b₀ < 0 := max_lt ha0 (by linarith)
  have hb : ∀ s ∈ Icc b₀ 0, s ∈ Icc a 0 ∧ γ s ∈ ψ.source := fun s hs ↦ by
    have h4 : s ∈ Icc a 0 := ⟨(le_max_left _ _).trans hs.1, hs.2⟩
    exact ⟨h4, hsrc ⟨⟨by linarith [(le_max_right a (-(δ' / 2))).trans hs.1], by linarith [hs.2]⟩, h4⟩⟩
  set b := b₀ / k with hbdef
  have hb0 : b < 0 := div_neg_of_neg_of_pos hb₀0 hk
  have hbk : ∀ s ∈ Ioc b 0, k * s ∈ Icc b₀ 0 := fun s hs ↦
    ⟨by have := (div_lt_iff₀ hk).1 hs.1; linarith [mul_comm s k], mul_nonpos_of_nonneg_of_nonpos hk.le hs.2⟩
  have hf : ContDiffOn ℝ n (fun s ↦ ψ (γ (k * s))) (Ioc b 0) := by
    have h4 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n (fun s ↦ ψ (γ s)) (Icc b₀ 0) :=
      (contMDiffOn_of_mem_maximalAtlas hψn).comp (hca.mono fun s hs ↦ (hb s hs).1) fun s hs ↦ (hb s hs).2
    exact (contMDiffOn_iff_contDiffOn.1 h4).comp (by fun_prop : ContDiffOn ℝ n (fun s : ℝ ↦ k * s) _) hbk
  obtain ⟨c, hc, hcf⟩ := exists_contDiffOn_extension hb0 hf
  have hc0 : c 0 = ψ p := by rw [hcf (mem_Iic.2 le_rfl)]; simp [hp]
  have hder : deriv c 0 = w := by
    have h4 : HasDerivWithinAt (fun s ↦ ψ (γ (k * s))) w (Ioc b 0) 0 := by
      have h5 : HasDerivWithinAt (fun s : ℝ ↦ k * s) k (Ioc b 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).hasDerivWithinAt
      have h6 : HasDerivWithinAt (fun s ↦ ψ (γ s)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ p v : E) (Icc (-1) 0) (k * 0) := by
        rw [mul_zero]; exact hf0
      exact h6.scomp 0 h5 fun s hs ↦ ⟨ha.1.trans (hb _ (hbk s hs)).1.1, (hbk s hs).2⟩
    have h5 : HasDerivWithinAt c (deriv c 0) (Ioc b 0) 0 :=
      ((hc.contDiffAt (Ioi_mem_nhds hb0)).differentiableAt hn').hasDerivAt.hasDerivWithinAt
    have h6 : HasDerivWithinAt c w (Ioc b 0) 0 :=
      h4.congr (fun s hs ↦ hcf hs.2) (hcf (mem_Iic.2 le_rfl))
    exact (uniqueDiffOn_Ioc b 0 0 ⟨hb0, le_rfl⟩).eq_deriv _ h5 h6
  refine ⟨k, hk, fun δ hδ N hN ↦ ?_⟩
  obtain ⟨ε, φ, h4, h4', h5, h6, h7, h7', h8, h9⟩ := g.exists_nearMinkowskiChart_of_curve hd hn' p
    (c := c) (r := -b) (by linarith) (hc.mono fun s hs ↦ by simpa using hs.1) hc0
    (by rw [hder, hc0]; exact h2) hδ hN
  refine ⟨ε, φ, h4, h5, h6, h7, fun s hs ↦ ?_, h8, h9.trans (by rw [hder, hc0]; exact h3)⟩
  have hsb : s ∈ Ioc b 0 := ⟨by linarith [hs.1], hs.2⟩
  have h10 := hb _ (hbk s hsb)
  have h11 : ψ.symm (c s) = γ (k * s) := by
    rw [hcf hs.2]; exact ψ.left_inv h10.2
  obtain ⟨-, h12, h13⟩ := h7' s ⟨hs.1, hs.2.trans_lt h4.pos⟩
  rw [h11] at h12 h13
  exact ⟨⟨ha.1.trans h10.1.1, h10.1.2⟩, h12, h13⟩

/-- Point 2 of the lemma, with a chart of class C^n, needs the last piece of the curve to be the restriction of a curve of class
C^n beyond `0`. So this piece, with the parameter of point 2, is of class C^n up to its end. -/
theorem Metric.IsNearMinkowskiChart.exists_extension {d : ℕ} {g : Metric E M} {n : ℕ∞ω} {γ : ℝ → M} {δ ε : ℝ}
    {φ : OpenPartialHomeomorph M (CoordSpace d)} (h : g.IsNearMinkowskiChart n δ ε φ)
    (h2 : ∀ s ∈ Ioc (-ε) 0, γ s ∈ φ.source ∧ φ (γ s) = s • stdVec 0) :
    ∃ c : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Ioo (-ε) ε) ∧ EqOn c γ (Ioc (-ε) 0) := by
  refine ⟨fun s ↦ φ.symm (s • stdVec 0), h.contMDiffOn_symm.comp
    (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [mem_preimage, h.target_eq]
    intro μ
    by_cases hμ : μ = 0
    · subst hμ; simpa using hs
    · simpa [hμ] using h.pos
  · change φ.symm (s • stdVec 0) = γ s
    rw [← (h2 s hs).2, φ.left_inv (h2 s hs).1]

end Lorentz
