import Lorentz.SpacelikeDiameter.Hypersurface
import Lorentz.SpacelikeDiameter.Length

/-!
# The spacelike diameter and regular flow charts

Target T-loc-spacelike-diameter-finite (`programme/roadmap.toml`; layer 3, model C0). Source: Sbierski, arXiv 1507.00601, § 5,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`. Certified:

* **`schwdef:DefRegFlowChart`** — Definition 5.2, `:1124–1132`: `Lorentz.Metric.IsRegularFlowChart`.

Not marked: `schwdef:spacelike_diameter`, which waits on OQ-114.

Definition 5.1, `:1114–1120`:

> Let $(N,g)$ be a connected and globally hyperbolic Lorentzian manifold with a $C^0$-regular metric $g$. The \emph{spacelike diameter}
> $\diam_s(N)$ of $N$ is defined by $\diam_s(N) := \sup_\Sigma \diam\, \Sigma = \sup_\Sigma \sup_{p,q \in \Sigma} \inf_\gamma L(\gamma)$, [$\Sigma$ the
> Cauchy hypersurfaces of $N$, $\gamma : [0,1] \to \Sigma$ the piecewise smooth curves with $\gamma(0) = p$ and $\gamma(1) = q$]. Here, $L(\gamma) = \int_0^1
> \sqrt{g(\dot\gamma(s), \dot\gamma(s))} \, ds$ is the length of the curve $\gamma$. Note that this is well-defined since the tangent space of a Cauchy
> hypersurface $\Sigma$ does not contain timelike vectors.

Definition 5.2, `:1124–1132`:

> [...] A chart $\psi : U \to D$ for $N$, where $U \subseteq N$ and $D \subseteq \R^{d+1}$, is called a \emph{regular flow chart for $N$} if, and only if
> (1) There exist constants $C, c$ such that the metric components in this chart satisfy the uniform bounds $|g_{\mu \nu} | \leq C < \infty$ and
> $g_{00} \leq c < 0$. (2) The domain $D$ is of the form $D = \bigcup_{\ux \in B} I_{\ux} \times \{\ux\} \subseteq \R \times B$, where $B \subseteq \R^d$ and
> $I_{\ux} \subseteq \R$ is an open and connected interval. Moreover, the \emph{coordinate diameter} $\diam_e(B)$ of $B$ is finite, where $\diam_e(B)$ is the
> diameter of $B \subseteq \R^d$ with respect to the standard Euclidean metric $e$. (3) The timelike curves $I_{\ux} \ni s \mapsto \psi^{-1}(s, \ux)$ are
> inextendible in $N$.

The declarations:

* `Metric.hypersurfaceDiam`, `TimeOrientation.spacelikeDiam`: **Definition 5.1**. The length is the integral printed
  (`Metric.arcLength_inducedSpeed_eq`); the square root is of a number `≥ 0` (`IsCauchyHypersurface.val_mfderiv_nonneg`).
* `Metric.IsRegularFlowChart`: **Definition 5.2**, `diam_e(B)` being the diameter of `B` for the metric `e` on `B`, by the lengths of the curves in `B`, as
  `diam Σ` in Definition 5.1. The paper uses it so: `:1211`, « the Euclidean metric on `B_k` »; `:1221–1223`, a curve in `B_k` of coordinate length at most
  `diam_e(B_k) + 1`; `:1974`. `Metric.IsRegularFlowChartSubset`, for comparison: the same with `sup ‖x - y‖`. The first implies the second
  (`IsRegularFlowChart.subset_reading`); they agree for a convex `B`.

## Hypothesis checklist

| paper | here |
|---|---|
| continuous metric | ✓ carried |
| Def 5.1: `N` connected and globally hyperbolic | ⚠ weakened: not asked by the definition; without a Cauchy hypersurface the supremum is `0` |
| Def 5.1: `Σ` a Cauchy hypersurface of Definition 2.12, null tangent vectors allowed | ✓ carried |
| Def 5.2: `N` globally hyperbolic | ⚠ weakened: not asked by the definition |
| Def 5.2: `I_x` an open and connected interval | ✓ carried, and non-empty: `B` is then the projection of `D` |
| Def 5.2 (3): inextendible, Definition 2.10 | ✓ carried, also for unbounded `I_x`, to which Definition 2.10 does not apply; `inextendible_of_bounded` |

## SCOPE (disclosed)

* The value of `diam_s` depends on which hypersurfaces are counted, so on OQ-114. For a continuous metric ETT's Cauchy surfaces, among the smooth
  embedded hypersurfaces, are Cauchy hypersurfaces of Definition 2.12 (`isCauchyHypersurface_of_isCauchySurface`): a supremum over them would be at most
  this one.
* In `spacelikeDiam` the abstract manifolds `Σ` are in the universe of `N`, their model spaces in that of the model of `N`, as in
  `HasCauchyHypersurface`. The bound of Theorem 5.3 holds in every universe (`exists_hypersurfaceDiam_le`).
* The chart is a smooth homeomorphism between open sets with a smooth inverse; that it belongs to the maximal atlas, when the model of `N` is
  `ℝ^{d+1}`, is `mem_maximalAtlas_of_contMDiffOn`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v w w' z z'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-! ## 1. Definition 5.1 -/

section Diameter

variable (g : Metric E M) {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace F Sig]
  (ι : Sig → M)

/-- **The speed `√ḡ(v, v)` of the induced metric** `ḡ = ι^* g`, `v` tangent to `Sig`. For a Cauchy hypersurface `ḡ(v, v) ≥ 0`
(`TimeOrientation.IsCauchyHypersurface.val_mfderiv_nonneg`), and it may be `0` for `v ≠ 0`. -/
def Metric.inducedSpeed (x : Sig) (v : TangentSpace 𝓘(ℝ, F) x) : ℝ :=
  √(g.val (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v))

/-- **`diam Σ`**, `Σ = ι(Sig)`: the supremum over `p, q ∈ Σ` of the infimum of the lengths `∫ √g(γ', γ')` of the piecewise smooth curves
of `Σ` from `p` to `q` (Sbierski 1507.00601, Definition 5.1). It depends on the set `ι(Sig)` only
(`Metric.hypersurfaceDiam_eq_of_range_eq`). -/
def Metric.hypersurfaceDiam (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace F Sig]
    (ι : Sig → M) : ENNReal := pathDiam (g.inducedSpeed (F := F) ι) univ

variable {g}

/-- **Sbierski 1507.00601, Definition 5.1**: the **spacelike diameter** `diam_s(N)`, the supremum of `diam Σ` over the Cauchy hypersurfaces
`Σ` of `(N, g)` in the sense of Definition 2.12. -/
def TimeOrientation.spacelikeDiam (τ : TimeOrientation g) : ENNReal :=
  ⨆ (F : Type u) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (Sig : Type v) (_ : TopologicalSpace Sig) (_ : ChartedSpace F Sig)
    (ι : Sig → M) (_ : τ.IsCauchyHypersurface F ι), g.hypersurfaceDiam F ι

theorem TimeOrientation.IsCauchyHypersurface.hypersurfaceDiam_le_spacelikeDiam {τ : TimeOrientation g} {F : Type u} [i₁ : NormedAddCommGroup F]
    [i₂ : NormedSpace ℝ F] {Sig : Type v} [i₃ : TopologicalSpace Sig] [i₄ : ChartedSpace F Sig] {ι : Sig → M}
    (h : τ.IsCauchyHypersurface F ι) : g.hypersurfaceDiam F ι ≤ τ.spacelikeDiam := by
  unfold TimeOrientation.spacelikeDiam
  exact le_iSup_of_le F <| le_iSup_of_le i₁ <| le_iSup_of_le i₂ <| le_iSup_of_le Sig <| le_iSup_of_le i₃ <| le_iSup_of_le i₄ <|
    le_iSup_of_le ι <| le_iSup_of_le h le_rfl

theorem TimeOrientation.spacelikeDiam_le {τ : TimeOrientation g} {K : ENNReal} (h : ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Sig : Type v) [TopologicalSpace Sig] [ChartedSpace F Sig] (ι : Sig → M), τ.IsCauchyHypersurface F ι → g.hypersurfaceDiam F ι ≤ K) :
    τ.spacelikeDiam ≤ K := by
  unfold TimeOrientation.spacelikeDiam
  exact iSup_le fun F ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun Sig ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun ι ↦ iSup_le fun hι ↦
    h F Sig ι hι

variable {ι}

theorem isAbsHomogeneous_inducedSpeed : IsAbsHomogeneous (g.inducedSpeed (F := F) ι) := by
  intro x k v
  let A : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x
  have h : ∀ B : E →L[ℝ] E →L[ℝ] ℝ, √(B (A (k • v)) (A (k • v))) = |k| * √(B (A v) (A v)) := fun B ↦ by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg k)]
    congr 1
    simp; ring
  exact h (g.val (ι x))

/-- On a piece the integrand of the length is continuous. -/
theorem Metric.continuousOn_sqrt_val {n : ℕ∞ω} {c : ℝ → M} {a b : ℝ} (hn : n ≠ 0) (hab : a < b)
    (h : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Icc a b)) :
    ContinuousOn (fun t ↦ √(g.val (c t) (velocityOn (E := E) c (Icc a b) t) (velocityOn (E := E) c (Icc a b) t))) (Icc a b) :=
  Real.continuous_sqrt.comp_continuousOn (g.continuous_val_self.comp_continuousOn
    (continuousOn_velocityOn_of_contMDiffOn (uniqueDiffOn_Icc hab) (h.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn))))

/-- The integrand of the length with one-sided and with two-sided derivatives. -/
theorem Metric.sqrt_val_velocityOn_eq {c : ℝ → M} {J : Set ℝ} {t : ℝ} (h : J ∈ 𝓝 t) :
    √(g.val (c t) (velocityOn (E := E) c J t) (velocityOn (E := E) c J t)) =
      √(g.val (c t) (velocityOn (E := E) c univ t) (velocityOn (E := E) c univ t)) := by
  have h1 : (velocityOn (E := E) c J t : E) = velocityOn (E := E) c univ t := by
    have := velocityOn_inter (E := E) (γ := c) (J := univ) h
    rwa [univ_inter] at this
  exact congrArg (fun v : E ↦ √((g.val (c t) : E →L[ℝ] E →L[ℝ] ℝ) v v)) h1

/-- **The integral of the length exists**, for a piecewise smooth curve. -/
theorem Metric.intervalIntegrable_sqrt_val {n : ℕ∞ω} {c : ℝ → M} {a b : ℝ} (hn : n ≠ 0) (hab : a < b)
    (h : IsPiecewiseContMDiff E n (Icc a b) c) :
    IntervalIntegrable (fun t ↦ √(g.val (c t) (velocityOn (E := E) c univ t) (velocityOn (E := E) c univ t))) volume a b := by
  obtain ⟨N, u, h0, h1, h2⟩ := (isPiecewiseContMDiff_Icc_iff hab).1 h
  rw [← h0, ← h1]
  refine IntervalIntegrable.trans_iterate fun k hk ↦ ?_
  obtain ⟨h3, h4⟩ := h2 k hk
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h3.le]
  exact ((continuousOn_sqrt_val hn h3 h4).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun t ht ↦ sqrt_val_velocityOn_eq (Icc_mem_nhds ht.1 ht.2)) measurableSet_Ioo

/-- **The length is the one printed**, `L(γ) = ∫_0^1 √g(γ'(s), γ'(s)) ds`, for a piecewise smooth curve `γ` of `Σ`, the derivative being the
one of the curve `ι ∘ γ` of `N`, one-sided at `0` and `1`. -/
theorem Metric.arcLength_inducedSpeed_eq (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) {c : ℝ → Sig} (hc : IsPiecewiseContMDiff F ∞ (Icc 0 1) c) :
    arcLength (g.inducedSpeed (F := F) ι) c 0 1 = ENNReal.ofReal (∫ s in (0 : ℝ)..1,
      √(g.val (ι (c s)) (velocityOn (E := E) (fun s ↦ ι (c s)) (Icc 0 1) s) (velocityOn (E := E) (fun s ↦ ι (c s)) (Icc 0 1) s))) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hc' : IsPiecewiseContMDiff E ∞ (Icc 0 1) fun s ↦ ι (c s) :=
    hc.comp_contMDiffOn ordConnected_Icc (O := univ) hι.contMDiffOn (mapsTo_univ _ _)
  obtain ⟨D, hD, h1⟩ := hc.exists_finite hn zero_lt_one
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      sqrt_val_velocityOn_eq (g := g) (c := fun s ↦ ι (c s)) (J := Icc 0 1) (Icc_mem_nhds ht.1 ht.2),
    ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (intervalIntegrable_sqrt_val (g := g) hn zero_lt_one hc'))
      (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)]
  refine lintegral_congr_ae ?_
  have h2 : ∀ᵐ t : ℝ, t ∉ D := hD.countable.ae_notMem volume
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae h2] with t ht htD
  have h3 := velocityOn_map ((hι (c t)).mdifferentiableAt hn) (h1 t ht htD).mdifferentiableWithinAt
    (uniqueDiffWithinAt_univ (𝕜 := ℝ) (x := t))
  exact congrArg (fun v : E ↦ ENNReal.ofReal √((g.val (ι (c t)) : E →L[ℝ] E →L[ℝ] ℝ) v v)) h3.symm

end Diameter

/-! ## 2. Definition 5.2 -/

section RegularFlowChart

variable {d : ℕ}

/-- **The conditions 1 and 3 of Definition 5.2, and the shape of the domain in 2**, for a smooth chart `ψ` from `U = ψ.source` onto
`D = ψ.target ⊆ ℝ^{d+1}`, a set `B ⊆ ℝ^d` and intervals `I y`, `y ∈ B`. -/
structure Metric.IsFlowLineChart (g : Metric E M) (ψ : OpenPartialHomeomorph M (CoordSpace d)) (B : Set (EuclideanSpace ℝ (Fin d)))
    (I : EuclideanSpace ℝ (Fin d) → Set ℝ) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) ∞ ψ ψ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ∞ ψ.symm ψ.target
  /-- 1. `|g_{μν}| ≤ C < ∞` and `g_{00} ≤ c < 0`. -/
  bounds : ∃ C c : ℝ, c < 0 ∧ ∀ x ∈ ψ.target, (∀ μ ν, |g.components ψ x μ ν| ≤ C) ∧ g.components ψ x 0 0 ≤ c
  /-- 2. `D = ⋃_{y ∈ B} I_y × {y}`. -/
  target_eq : ψ.target = ⋃ y ∈ B, (fun s : ℝ ↦ flowPoint s y) '' I y
  isOpen : ∀ y ∈ B, IsOpen (I y)
  ordConnected : ∀ y ∈ B, (I y).OrdConnected
  nonempty : ∀ y ∈ B, (I y).Nonempty
  /-- 3. The curves `I_y ∋ s ↦ ψ⁻¹(s, y)` are inextendible in `N`: they have no limit in `N` at the ends of `I_y`. -/
  inextendible : ∀ y ∈ B, ∀ p : M, ¬ IsFutureEnd (I y) (fun s ↦ ψ.symm (flowPoint s y)) p ∧ ¬ IsPastEnd (I y) (fun s ↦ ψ.symm (flowPoint s y)) p

/-- **Sbierski 1507.00601, Definition 5.2**: `ψ` is a **regular flow chart**. The coordinate diameter `diam_e(B)` is the one of the distance in
`B`, by the curves of `B`, as in the diameters of Definition 5.1 and as the proof of Theorem 5.3 uses it (`:1221–1224`). -/
def Metric.IsRegularFlowChart (g : Metric E M) (ψ : OpenPartialHomeomorph M (CoordSpace d)) : Prop :=
  ∃ B I, g.IsFlowLineChart ψ B I ∧ pathDiam (normSpeed (EuclideanSpace ℝ (Fin d))) B < ⊤

/-- For comparison: Definition 5.2 with `sup_{x, y ∈ B} ‖x - y‖`, the diameter of `B` as a subset of `ℝ^d`, in place of `diam_e(B)`. It is not what the paper
uses; the bound of Theorem 5.3 would not hold with it (`exists_subsetDiam_lt_top_spacelikeDiam_eq_top`). -/
def Metric.IsRegularFlowChartSubset (g : Metric E M) (ψ : OpenPartialHomeomorph M (CoordSpace d)) : Prop :=
  ∃ B I, g.IsFlowLineChart ψ B I ∧ _root_.Metric.ediam B < ⊤

/-- A regular flow chart has a base `B` that is bounded in `ℝ^d`. -/
theorem Metric.IsRegularFlowChart.subset_reading {g : Metric E M} {ψ : OpenPartialHomeomorph M (CoordSpace d)} (h : g.IsRegularFlowChart ψ) :
    g.IsRegularFlowChartSubset ψ := by
  obtain ⟨B, I, h1, h2⟩ := h
  exact ⟨B, I, h1, ediam_le_pathDiam.trans_lt h2⟩

/-- For a convex `B`, a ball for example, it is enough that `B` is bounded in `ℝ^d`. -/
theorem Metric.IsFlowLineChart.isRegularFlowChart_of_convex {g : Metric E M} {ψ : OpenPartialHomeomorph M (CoordSpace d)}
    {B : Set (EuclideanSpace ℝ (Fin d))} {I : EuclideanSpace ℝ (Fin d) → Set ℝ} (h : g.IsFlowLineChart ψ B I) (hB : Convex ℝ B)
    (hB' : _root_.Metric.ediam B < ⊤) : g.IsRegularFlowChart ψ :=
  ⟨B, I, h, by rwa [pathDiam_eq_ediam_of_convex hB]⟩

namespace Metric.IsFlowLineChart

variable {g : Metric E M} {ψ : OpenPartialHomeomorph M (CoordSpace d)} {B : Set (EuclideanSpace ℝ (Fin d))}
  {I : EuclideanSpace ℝ (Fin d) → Set ℝ}

theorem flowPoint_mem (h : g.IsFlowLineChart ψ B I) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ B) {s : ℝ} (hs : s ∈ I y) :
    flowPoint s y ∈ ψ.target := by
  rw [h.target_eq]; exact mem_biUnion hy ⟨s, hs, rfl⟩

theorem mem_of_mem_target (h : g.IsFlowLineChart ψ B I) {x : CoordSpace d} (hx : x ∈ ψ.target) :
    spacePart d x ∈ B ∧ x 0 ∈ I (spacePart d x) := by
  rw [h.target_eq] at hx
  obtain ⟨y, hy, s, hs, rfl⟩ := mem_iUnion₂.1 hx
  simpa using ⟨hy, hs⟩

/-- **Condition 3 is Definition 2.10** where that definition applies: when the interval `I_y` is bounded. (Definition 2.10 is stated for
intervals with real ends `a < b`; Definition 5.2 allows `I_y = ℝ`.) -/
theorem inextendible_of_bounded (h : g.IsFlowLineChart ψ B I) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ B) {a b : ℝ} (hab : a < b)
    (hI : I y = Ioo a b) : Inextendible a b (I y) (fun s ↦ ψ.symm (flowPoint s y)) := by
  have hc : ContinuousOn (fun s ↦ ψ.symm (flowPoint s y)) (I y) := by
    refine ψ.symm.continuousOn.comp ?_ fun s hs ↦ h.flowPoint_mem hy hs
    have : (fun s : ℝ ↦ flowPoint s y) = fun s ↦ flowPoint 0 y + s • stdVec 0 := by
      ext1 s; rw [← flowPoint_add, zero_add]
    rw [this]; fun_prop
  have hE : IsEndInterval a b (I y) := ⟨hab, .inl hI⟩
  rw [Inextendible, FutureInextendible, PastInextendible, futureExtendible_iff hE hc, pastExtendible_iff hE hc, not_exists, not_exists]
  exact ⟨fun p ↦ (h.inextendible y hy p).1, fun p ↦ (h.inextendible y hy p).2⟩

end Metric.IsFlowLineChart

end RegularFlowChart

end Lorentz
