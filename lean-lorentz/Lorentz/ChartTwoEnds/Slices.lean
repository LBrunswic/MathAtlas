import Lorentz.ChartTwoEnds.Reentry
import Lorentz.BornInfeldCausal.StablyCausal
import Lorentz.IsometryRigid.Morphism

/-!
# The Cauchy slices of a time function are graphs over a past boundary chart (Sbierski 2312.07443, § 4.2, Step 3)

Programme target T-loc-c0-chart-two-ends (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, `:1305–1347`, `:1372–1381` of
`references/sbierski/text/sbierski2023c.txt`, read against the PDF (pages 17–18).

* `TimeOrientation.IsCauchyTime`: a smooth function `T > 0` with `dT > 0` on the future causal vectors, whose levels `{T = t}`, `t > 0`, are met once by every inextendible time-like curve. For an FLRW spacetime, `T = t`.
* **`IsPastBoundaryChart.exists_slices`**: for `0 < t < t₁` the level `{T = t}` is, over the graph of `f` in the chart, the graph of a smooth `u t`, with `|D(u t)(y) v| < √2 |v|` ((4.14)), strictly increasing in `t`, and
  `u t → f` for `t → 0`, uniformly on the compact sets.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

private theorem inf_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

section Time

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N] {gN : Metric E N}

/-- **A time function onto `]0, ∞[` whose levels are Cauchy**: smooth, positive, with `dT(v) > 0` for every future causal `v`, and each level `{T = t}`, `t > 0`, is met exactly once by every inextendible time-like curve and
has no isolated point (a hypersurface in dimension at least two has none). It is what the proof uses of the slices `{t = t₀}` of an FLRW spacetime. -/
structure TimeOrientation.IsCauchyTime (τ : TimeOrientation gN) (T : N → ℝ) : Prop where
  isTemporal : τ.IsTemporal T
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ T
  pos : ∀ x, 0 < T x
  preperfect : ∀ t > 0, Preperfect (T ⁻¹' {t})
  isMetOnce : ∀ t > 0, τ.IsMetOnce ∞ (T ⁻¹' {t})

variable {τ : TimeOrientation gN} {T : N → ℝ}

theorem TimeOrientation.IsTemporal.lt_of_lt (hT : τ.IsTemporal T) {U : Opens N} {x y : N} (hxy : τ.causality.lt U x y) : T x < T y :=
  TimeOrientation.lt_of_lt_of_mfderiv_pos hT.contMDiff (fun x v hv ↦ hT.pos x v hv.isFutureCausal) hxy

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- `x ∈ I⁺({T = t})` for `0 < t < T(x)`. -/
theorem TimeOrientation.IsCauchyTime.exists_lt (hT : τ.IsCauchyTime T) {x : N} {t : ℝ} (ht : 0 < t) (htx : t < T x) : ∃ z ∈ T ⁻¹' {t}, τ.causality.lt ⊤ z x := by
  obtain ⟨I, c, hc, h0, hx⟩ := TimeOrientation.exists_isInextendibleTimelike_through_of_continuous τ x
  obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := ((TimeOrientation.isMetOnce_iff_isTimelikeCauchyOn (n := ⊤) (by simp) (hT.preperfect t ht)).1 (hT.isMetOnce t ht)) I c hc
  have hsS : T (c s) = t := hsS
  refine ⟨c s, hsS, ?_⟩
  rcases lt_trichotomy s 0 with h1 | h1 | h1
  · rw [← hx]; exact hc.lt_of_lt inf_ne_zero hc.mapsTo hs h0 h1
  · rw [h1, hx] at hsS; exact absurd hsS htx.ne'
  · have := hT.isTemporal.lt_of_lt (hc.lt_of_lt inf_ne_zero hc.mapsTo h0 hs h1)
    rw [hx, hsS] at this; exact absurd this htx.not_gt

/-- **A time-like curve without past end point takes every value of `T` below the ones it has** (« It thus has to intersect the Cauchy hypersurface », `:1338`). -/
theorem TimeOrientation.IsCauchyTime.exists_eq (hT : τ.IsCauchyTime T) {I : Set ℝ} {c : ℝ → N} (hc : τ.IsPiecewiseTimelike ∞ I c) (hend : ∀ x, ¬ IsPastEnd I c x) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {t : ℝ} (ht : 0 < t)
    (htx : t < T (c t₀)) : ∃ s ∈ I, T (c s) = t := by
  obtain ⟨z, hz, hzc⟩ := hT.exists_lt ht htx
  obtain ⟨s, hs, hsS⟩ := (hT.isMetOnce t ht).reverse.exists_mem_of_lt (hT.preperfect t ht) (hc.reverse inf_ne_zero) (fun p hp ↦ hend p (isFutureEnd_neg.1 hp)) (t₀ := -t₀) (by simpa using ht₀) hz
    (by rw [reverse_lt_iff, neg_neg]; exact hzc)
  exact ⟨-s, hs, hsS⟩

end Time

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {l k : ℕ∞} {τ : TimeOrientation gN} {d : ℕ} {S : Set N} {δ ε₀ ε₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {ψ : OpenPartialHomeomorph M (CoordSpace d)} {p : M} {σ : TimeOrientation (gM.restrict (chartDomain ψ))} {T : N → ℝ}

variable (d) in
/-- `(a, v) ↦ flowPoint a v`, linear. -/
def flowCLM : ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] CoordSpace d := LinearMap.toContinuousLinearMap
  { toFun := fun v ↦ flowPoint v.1 v.2
    map_add' := fun v w ↦ by ext j; refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp
    map_smul' := fun c v ↦ by ext j; refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp }

theorem flowCLM_apply (a : ℝ) (v : EuclideanSpace ℝ (Fin d)) : flowCLM d (a, v) = flowPoint a v := rfl

namespace IsPastBoundaryChart

section Inverse

variable (h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p)
include h

/-- The part of the image of the chart over the graph is open. -/
theorem isOpen_over : IsOpen {x | x ∈ ψ.target ∧ f (spacePart d x) < x 0} := by
  obtain ⟨K, hK⟩ := h.lipschitz
  have h1 : ContinuousOn (fun x : CoordSpace d ↦ x 0 - f (spacePart d x)) ψ.target :=
    (by fun_prop : Continuous fun x : CoordSpace d ↦ x 0).continuousOn.sub (hK.continuousOn.comp (spacePart d).continuous.continuousOn fun x hx ↦ ((h.mem_target x).1 hx).2)
  convert h1.isOpen_inter_preimage ψ.open_target isOpen_Ioi (t := Ioi 0) using 1
  ext x; exact and_congr_right fun _ ↦ sub_pos.symm

/-- **The chart read in `N`**: `J = ι⁻¹ ∘ ψ⁻¹` over the graph, smooth, with the metric and the time orientation of the chart. -/
theorem exists_inverse (X : τ.IsExtensionOfClass gM l k ι) (hδ : δ ≤ coneDelta d) : ∃ J : CoordSpace d → N, ∀ x ∈ ψ.target, f (spacePart d x) < x 0 →
    ι (J x) = ψ.symm x ∧ ContMDiffAt 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ∞ J x ∧
      (∀ V : CoordSpace d, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (J x) (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) J x V) : E') = chartVector (E := E') ψ x V) ∧
      τ.IsFutureTimelike (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) J x (stdVec 0)) := by
  haveI := X.setting.smooth
  haveI := X.setting_source.smooth
  haveI := X.setting_source.finiteDimensional
  haveI := X.setting.finiteDimensional
  haveI : Nonempty N := by
    have h0 : ψ.symm (flowPoint (ε₀ / 2) (0 : EuclideanSpace ℝ (Fin d))) ∈ h.aboveGraph := by
      have h1 : (flowPoint (ε₀ / 2) (0 : EuclideanSpace ℝ (Fin d)) : CoordSpace d) ∈ ψ.target := h.flowPoint_mem ⟨by linarith [h.pos₀], by linarith [h.pos₀]⟩ fun i ↦ by simpa using h.pos₁
      exact ⟨ψ.map_target h1, by rw [ψ.right_inv h1, spacePart_flowPoint, h.zero]; exact half_pos h.pos₀⟩
    exact (h.aboveGraph_subset_range h0).nonempty
  refine ⟨fun x ↦ invFun ι (ψ.symm x), fun x hx hxf ↦ ?_⟩
  have key : ∀ {x}, x ∈ ψ.target → f (spacePart d x) < x 0 → ι (invFun ι (ψ.symm x)) = ψ.symm x := fun {x} hx hxf ↦
    invFun_eq (h.aboveGraph_subset_range (⟨ψ.map_target hx, by rwa [ψ.right_inv hx]⟩ : ψ.symm x ∈ h.aboveGraph))
  have h1 := key hx hxf
  have h2 : ContMDiffAt 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E') ∞ ψ.symm x := h.contMDiffOn_symm.contMDiffAt (ψ.open_target.mem_nhds hx)
  have h3 : ContMDiffAt 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ∞ (fun x ↦ invFun ι (ψ.symm x)) x := by
    have h4 := X.isIsometricMap.contMDiffAt_invFun X.finrank_eq X.isEmbedding.injective inf_ne_zero X.contMDiff (invFun ι (ψ.symm x))
    rw [h1] at h4
    exact h4.comp x h2
  have h5 : ∀ V : CoordSpace d, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (invFun ι (ψ.symm x)) (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (fun x ↦ invFun ι (ψ.symm x)) x V) : E') = chartVector (E := E') ψ x V := fun V ↦ by
    have h6 := ((X.contMDiff (invFun ι (ψ.symm x))).mdifferentiableAt inf_ne_zero).hasMFDerivAt.comp x (h3.mdifferentiableAt inf_ne_zero).hasMFDerivAt
    have h7 : (ι ∘ fun x ↦ invFun ι (ψ.symm x)) =ᶠ[𝓝 x] ψ.symm := by
      filter_upwards [h.isOpen_over.mem_nhds ⟨hx, hxf⟩] with z hz using key hz.1 hz.2
    exact (congrArg (fun L : CoordSpace d →L[ℝ] E' ↦ L V) (h6.congr_of_eventuallyEq h7.symm).mfderiv).symm
  refine ⟨h1, h3, h5, ?_⟩
  -- the orientation
  have e1 : ψ (ι (invFun ι (ψ.symm x))) = x := by rw [h1, ψ.right_inv hx]
  have h8 := h.orientation (invFun ι (ψ.symm x)) (by rw [h1]; exact ψ.map_target hx) (by rw [e1]; exact hxf)
  rw [e1] at h8
  have h9 := (h.isNearChart hδ).isTimelike_stdVec hx
  have key2 : ∀ (a : N) (v : TangentSpace 𝓘(ℝ, E) a) (w : E'), ι a = ψ.symm x → (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι a v : E') = w → gM.form (ψ.symm x) w w < 0 →
      gM.form (ι a) w (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι a (τ.field a) : E') < 0 → τ.IsFutureTimelike v := fun a v w ha hv h10 h11 ↦ by
    refine ⟨?_, ?_⟩
    · rw [Metric.IsTimelike, ← X.isIsometricMap.val_mfderiv]
      change gM.form (ι a) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι a v : E') (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι a v : E') < 0
      rwa [hv, ha]
    · rw [gN.symm, ← X.isIsometricMap.val_mfderiv]
      change gM.form (ι a) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι a v : E') (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι a (τ.field a) : E') < 0
      rwa [hv]
  exact key2 _ _ _ h1 (h5 _) h9 h8

end Inverse

/-- **The time function in the coordinates of the chart**, `F = T ∘ ι⁻¹ ∘ ψ⁻¹` over the graph: smooth, positive, with `∂₀F > 0`; the vectors in the kernel of `dF` have the slope of (4.14); it increases on the vertical lines, and
takes on each of them all the values between `0` and one `t₁` that does not depend on the line (`:1311–1342`). -/
theorem exists_time (h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p) (hδ : δ ≤ coneDelta d) (hσ : TimeOrientation.IsChartOrientation ψ σ) (X : τ.IsExtensionOfClass gM l k ι)
    (hr : ∀ y ∈ spaceCube d ε₁, ‖y‖ ≤ 297 / 1000 * ε₀) (hT : τ.IsCauchyTime T) : ∃ F : CoordSpace d → ℝ,
    (∀ x ∈ ψ.target, f (spacePart d x) < x 0 → (∀ n, ι n = ψ.symm x → T n = F x) ∧ 0 < F x ∧ ContDiffAt ℝ ∞ F x ∧ 0 < fderiv ℝ F x (stdVec 0) ∧
      ∀ V : CoordSpace d, V ≠ 0 → fderiv ℝ F x V = 0 → |V 0| < √2 * ‖spacePart d V‖) ∧
    (∀ y ∈ spaceCube d ε₁, ∀ s s', f y < s → s < s' → s' < ε₀ → F (flowPoint s y) < F (flowPoint s' y)) ∧
    ∃ t₁ > 0, ∀ y ∈ spaceCube d ε₁, ∀ t ∈ Ioo 0 t₁, ∃ s ∈ Ioo (f y) ε₀, F (flowPoint s y) = t := by
  haveI := X.setting.smooth
  haveI := X.setting.t2
  haveI := X.setting_source.smooth
  haveI := X.setting_source.t2
  haveI := X.setting_source.finiteDimensional
  haveI := X.setting_source.secondCountable
  haveI : LocallyCompactSpace N := by
    haveI : ProperSpace E := FiniteDimensional.proper ℝ E
    exact ChartedSpace.locallyCompactSpace E N
  obtain ⟨J, hJ⟩ := h.exists_inverse X hδ
  have hε₀ := h.pos₀
  have hval : ∀ x ∈ ψ.target, f (spacePart d x) < x 0 → ∀ n, ι n = ψ.symm x → T n = T (J x) := fun x hx hxf n hn ↦ by
    rw [X.isEmbedding.injective (hn.trans (hJ x hx hxf).1.symm)]
  -- `≪` of the chart, from a point over the graph, increases `T`
  have hup : ∀ {a b : N}, ι a ∈ h.aboveGraph → σ.ambientCausality.lt (chartDomain ψ) (ι a) (ι b) → τ.causality.lt ⊤ a b := fun ha hab ↦
    τ.causality.lt_mono le_top ((h.lt_iff hσ X le_rfl _ _).2 (h.lt_aboveGraph hδ hσ ha hab))
  have hmem : ∀ y ∈ spaceCube d ε₁, ∀ s, f y < s → s < ε₀ → (flowPoint s y : CoordSpace d) ∈ ψ.target ∧ f (spacePart d (flowPoint s y)) < (flowPoint s y : CoordSpace d) 0 := fun y hy s h1 h2 ↦
    ⟨h.flowPoint_mem ⟨(h.mem_Ioo y hy).1.trans h1, h2⟩ hy, by rwa [spacePart_flowPoint]⟩
  have hab : ∀ {x : CoordSpace d}, x ∈ ψ.target → f (spacePart d x) < x 0 → ψ.symm x ∈ h.aboveGraph := fun {x} hx hxf ↦ ⟨ψ.map_target hx, by rwa [ψ.right_inv hx]⟩
  refine ⟨fun x ↦ T (J x), fun x hx hxf ↦ ⟨hval x hx hxf, hT.pos _, ?_, ?_⟩, fun y hy s s' h1 h2 h3 ↦ ?_, ?_⟩
  · exact (hT.contMDiff.contMDiffAt.comp x (hJ x hx hxf).2.1).contDiffAt
  · obtain ⟨h1, h2, h3, h4⟩ := hJ x hx hxf
    have h5 : ∀ V : CoordSpace d, fderiv ℝ (fun x ↦ T (J x)) x V = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T (J x) (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) J x V) := fun V ↦ by
      have h6 := (hT.contMDiff.mdifferentiable inf_ne_zero (J x)).hasMFDerivAt.comp x (h2.mdifferentiableAt inf_ne_zero).hasMFDerivAt
      rw [← mfderiv_eq_fderiv]
      exact congrArg (fun L : CoordSpace d →L[ℝ] ℝ ↦ L V) h6.mfderiv
    refine ⟨by rw [h5]; exact hT.isTemporal.pos _ _ h4.isFutureCausal, fun V hV hV0 ↦ (h.isNearChart hδ).abs_lt_of_not_isTimelike hx hV fun h6 ↦ ?_⟩
    rw [h5] at hV0
    refine hT.isTemporal.ne_zero (Metric.IsTimelike.isCausalVector ?_) hV0
    rw [Metric.IsTimelike, ← X.isIsometricMap.val_mfderiv]
    have key : ∀ (a : M) (w : E'), a = ψ.symm x → w = chartVector (E := E') ψ x V → gM.form a w w < 0 := by rintro _ _ rfl rfl; exact h6
    exact key _ _ h1 (h3 V)
  · obtain ⟨a1, a2⟩ := hmem y hy s h1 (h2.trans h3)
    obtain ⟨b1, b2⟩ := hmem y hy s' (h1.trans h2) h3
    refine hT.isTemporal.lt_of_lt (hup (by rw [(hJ _ a1 a2).1]; exact hab a1 a2) ?_)
    rw [(hJ _ a1 a2).1, (hJ _ b1 b2).1]
    exact h.ambient_lt_of_cone hδ hσ a1 b1 (by simpa using h2) (by rw [spacePart_flowPoint, spacePart_flowPoint, sub_self, norm_zero]; simp only [flowPoint_zero]; linarith)
  · -- `p̃' = (ε₀/20, 0)`, (4.12)
    have h0c : (0 : EuclideanSpace ℝ (Fin d)) ∈ spaceCube d ε₁ := fun i ↦ by simpa using h.pos₁
    obtain ⟨a1, a2⟩ := hmem 0 h0c (ε₀ / 20) (by rw [h.zero]; positivity) (by linarith)
    refine ⟨T (J (flowPoint (ε₀ / 20) (0 : EuclideanSpace ℝ (Fin d)))), hT.pos _, fun y hy t ht ↦ ?_⟩
    have hf := h.mem_Ioo y hy
    obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt hf.2 (by linarith : 19 / 20 * ε₀ < ε₀))
    have hb3 := (le_max_left _ _).trans_lt hb1
    have hb4 := (le_max_right _ _).trans_lt hb1
    obtain ⟨c, hc, hce⟩ := h.exists_vertical hδ hσ hf ⟨hf.1.trans hb3, hb2⟩ hb3 hy
    have hs : ∀ v ∈ Ioc (0 : ℝ) 1, f y + v * (b - f y) ∈ Ioo (f y) ε₀ := fun v hv ↦ ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
    obtain ⟨γ, hγ, hγe, hγn⟩ := h.exists_lift_above hδ hσ X hc fun v hv ↦ by
      obtain ⟨b1, b2⟩ := hmem y hy _ (hs v hv).1 (hs v hv).2
      rw [(hce v (Ioc_subset_Icc_self hv)).1]; exact hab b1 b2
    have hγn := hγn (h.graph_notMem_range X (c 0).2 (by rw [(hce 0 (by simp)).2, spacePart_flowPoint]; simp))
    have i1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by simp
    have hJγ : ∀ v ∈ Ioc (0 : ℝ) 1, T (γ v) = T (J (flowPoint (f y + v * (b - f y)) y)) := fun v hv ↦ by
      obtain ⟨b1, b2⟩ := hmem y hy _ (hs v hv).1 (hs v hv).2
      exact hval _ b1 b2 _ ((hγe v hv).trans (hce v (Ioc_subset_Icc_self hv)).1)
    have h1 : τ.causality.lt ⊤ (J (flowPoint (ε₀ / 20) (0 : EuclideanSpace ℝ (Fin d)))) (γ 1) := by
      obtain ⟨b1, b2⟩ := hmem y hy _ (hs 1 i1).1 (hs 1 i1).2
      refine hup (by rw [(hJ _ a1 a2).1]; exact hab a1 a2) ?_
      rw [(hJ _ a1 a2).1, hγe 1 i1, (hce 1 (by simp)).1]
      have e : f y + 1 * (b - f y) = b := by ring
      rw [e] at b1 ⊢
      refine h.ambient_lt_of_cone hδ hσ a1 b1 (by simp only [flowPoint_zero]; linarith) ?_
      rw [spacePart_flowPoint, spacePart_flowPoint, sub_zero]; simp only [flowPoint_zero]; linarith [hr y hy]
    obtain ⟨v, hv, hvt⟩ := hT.exists_eq hγ hγn i1 ht.1 (ht.2.trans (hT.isTemporal.lt_of_lt h1))
    exact ⟨_, hs v hv, (hJγ v hv).symm.trans hvt⟩

/-- **Step 3, the slices** (`:1311–1347`, `:1372–1381`). For `0 < t < t₁` the part of `{T = t}` over the graph of `f` in the chart is the graph of a function `u t`:

1. `f < u t < ε₀`, and a point of `N` over `y` in the chart, at a height `s ∈ ]f y, ε₀[`, has `T = t` if and only if `s = u t y`;
2. `u t` is smooth;
3. `|D(u t)(y) v| < √2 |v|` for `v ≠ 0`; with `v = e_i` this is (4.14);
4. `t ↦ u t y` is strictly increasing;
5. `u t → f` for `t → 0`, uniformly on every compact subset of the base. The print has « By Dini's Theorem, the convergence is indeed uniform », on the open cube. That is true too, by
   (4.14): the `u t` and `f` have a common Lipschitz constant and the cube is totally bounded; Dini's theorem alone gives the compact subsets, and a segment is what is used. -/
theorem exists_slices (h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p) (hδ : δ ≤ coneDelta d) (hσ : TimeOrientation.IsChartOrientation ψ σ) (X : τ.IsExtensionOfClass gM l k ι)
    (hr : ∀ y ∈ spaceCube d ε₁, ‖y‖ ≤ 297 / 1000 * ε₀) (hT : τ.IsCauchyTime T) : ∃ t₁ > 0, ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ t ∈ Ioo 0 t₁, ∀ y ∈ spaceCube d ε₁, u t y ∈ Ioo (f y) ε₀ ∧ ∀ s ∈ Ioo (f y) ε₀, ∀ n, ι n = ψ.symm (flowPoint s y) → (T n = t ↔ s = u t y)) ∧
    (∀ t ∈ Ioo 0 t₁, ContDiffOn ℝ ∞ (u t) (spaceCube d ε₁)) ∧
    (∀ t ∈ Ioo 0 t₁, ∀ y ∈ spaceCube d ε₁, ∀ v ≠ 0, |fderiv ℝ (u t) y v| < √2 * ‖v‖) ∧
    (∀ t ∈ Ioo 0 t₁, ∀ t' ∈ Ioo 0 t₁, t < t' → ∀ y ∈ spaceCube d ε₁, u t y < u t' y) ∧
    ∀ K ⊆ spaceCube d ε₁, IsCompact K → TendstoUniformlyOn u f (𝓝[>] 0) K := by
  obtain ⟨F, hF, hmono, t₁, ht₁, hex⟩ := h.exists_time hδ hσ X hr hT
  have hmem : ∀ y ∈ spaceCube d ε₁, ∀ s ∈ Ioo (f y) ε₀, (flowPoint s y : CoordSpace d) ∈ ψ.target ∧ f (spacePart d (flowPoint s y)) < (flowPoint s y : CoordSpace d) 0 := fun y hy s hs ↦
    ⟨h.flowPoint_mem ⟨(h.mem_Ioo y hy).1.trans hs.1, hs.2⟩ hy, by rw [spacePart_flowPoint]; exact hs.1⟩
  have hinj : ∀ y ∈ spaceCube d ε₁, StrictMonoOn (fun s ↦ F (flowPoint s y)) (Ioo (f y) ε₀) := fun y hy s hs s' hs' h1 ↦ hmono y hy s s' hs.1 h1 hs'.2
  classical
  let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t y ↦ if H : ∃ s ∈ Ioo (f y) ε₀, F (flowPoint s y) = t then H.choose else 0
  have hu : ∀ t ∈ Ioo 0 t₁, ∀ y ∈ spaceCube d ε₁, u t y ∈ Ioo (f y) ε₀ ∧ F (flowPoint (u t y) y) = t := fun t ht y hy ↦ by
    have H := hex y hy t ht
    have e : u t y = H.choose := dif_pos H
    rw [e]; exact H.choose_spec
  have hlt : ∀ y ∈ spaceCube d ε₁, ∀ t ∈ Ioo 0 t₁, ∀ s ∈ Ioo (f y) ε₀, t < F (flowPoint s y) → u t y < s := fun y hy t ht s hs h1 ↦
    ((hinj y hy).lt_iff_lt (hu t ht y hy).1 hs).1 (by change F _ < F _; rwa [(hu t ht y hy).2])
  -- smoothness
  have hsm : ∀ t ∈ Ioo 0 t₁, ∀ y ∈ spaceCube d ε₁, ContDiffAt ℝ ∞ (u t) y := fun t ht y hy ↦ by
    -- `Φ(x) = (F(x), x')` has the left inverse `z ↦ (u z₀ z', z')`
    obtain ⟨a1, a2⟩ := hmem y hy _ (hu t ht y hy).1
    set x₀ : CoordSpace d := flowPoint (u t y) y with hx₀
    obtain ⟨-, -, hFd, hF0, -⟩ := hF _ a1 a2
    let Φ : CoordSpace d → CoordSpace d := fun x ↦ flowCLM d (F x, spacePart d x)
    let s : CoordSpace d → CoordSpace d := fun z ↦ flowPoint (u (z 0) (spacePart d z)) (spacePart d z)
    have hΦ : ContDiffAt ℝ ∞ Φ x₀ := (flowCLM d).contDiff.contDiffAt.comp x₀ (hFd.prodMk (spacePart d).contDiff.contDiffAt)
    have hΦ' : HasFDerivAt Φ ((flowCLM d).comp ((fderiv ℝ F x₀).prod (spacePart d))) x₀ :=
      (flowCLM d).hasFDerivAt.comp x₀ ((hFd.differentiableAt (by simp)).hasFDerivAt.prodMk (spacePart d).hasFDerivAt)
    let A : CoordSpace d →L[ℝ] CoordSpace d := (flowCLM d).comp ((fderiv ℝ F x₀).prod (spacePart d))
    have hA : Injective (A : CoordSpace d →ₗ[ℝ] CoordSpace d) := (injective_iff_map_eq_zero _).2 fun v hv ↦ by
      have hv : flowPoint (fderiv ℝ F x₀ v) (spacePart d v) = (0 : CoordSpace d) := hv
      have h1 : spacePart d v = 0 := by rw [← spacePart_flowPoint (fderiv ℝ F x₀ v) (spacePart d v), hv, map_zero]
      have h2 : fderiv ℝ F x₀ v = 0 := congrArg (fun x : CoordSpace d ↦ x 0) hv
      have h3 : v = v 0 • stdVec 0 := by
        ext j; refine Fin.cases (by simp) (fun j ↦ ?_) j
        have := congrArg (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) h1
        simpa using this
      rw [h3, map_smul, smul_eq_mul] at h2
      rw [h3, (mul_eq_zero.1 h2).resolve_right hF0.ne', zero_smul]
    let L : CoordSpace d ≃L[ℝ] CoordSpace d := (LinearEquiv.ofInjectiveEndo (A : CoordSpace d →ₗ[ℝ] CoordSpace d) hA).toContinuousLinearEquiv
    have hopen : {x | (x ∈ ψ.target ∧ f (spacePart d x) < x 0) ∧ F x < t₁} ∈ 𝓝 x₀ := by
      refine inter_mem (h.isOpen_over.mem_nhds ⟨a1, a2⟩) (hFd.continuousAt.preimage_mem_nhds (Iio_mem_nhds ?_))
      rw [(hu t ht y hy).2]; exact ht.2
    obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 hopen
    have hs : LeftInvOn s Φ W := fun x hx ↦ by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hW hx
      have h4 := (h.mem_target x).1 h1
      have e1 : spacePart d (Φ x) = spacePart d x := spacePart_flowPoint _ _
      have e2 : Φ x 0 = F x := rfl
      have ht' : F x ∈ Ioo 0 t₁ := ⟨(hF x h1 h2).2.1, h3⟩
      change flowPoint (u (Φ x 0) (spacePart d (Φ x))) (spacePart d (Φ x)) = x
      rw [e1, e2]
      have h5 : u (F x) (spacePart d x) = x 0 := (hinj _ h4.2).injOn (hu _ ht' _ h4.2).1 ⟨h2, h4.1.2⟩ (by
        rw [(hu _ ht' _ h4.2).2, flowPoint_spacePart])
      rw [h5, flowPoint_spacePart]
    have h6 : ContDiffAt ℝ ∞ s (Φ x₀) := (contMDiffAt_of_leftInvOn (W := ⟨W, hWo⟩) (by simp : (∞ : ℕ∞ω) ≠ 0) (show x₀ ∈ (⟨W, hWo⟩ : Opens (CoordSpace d)) from hxW) hΦ.contMDiffAt L
      (by rw [mfderiv_eq_fderiv, hΦ'.fderiv]; rfl) hs).contDiffAt
    have h7 : Φ x₀ = flowCLM d (t, y) := by
      change flowPoint (F x₀) (spacePart d x₀) = flowPoint t y
      rw [hx₀, spacePart_flowPoint, (hu t ht y hy).2]
    rw [h7] at h6
    have h8 : ContDiffAt ℝ ∞ (fun z ↦ s (flowCLM d (t, z)) 0) y :=
      have h9 : ContDiffAt ℝ ∞ (fun z ↦ flowCLM d (t, z)) y := ((flowCLM d).contDiff.comp (contDiff_prodMk_right t)).contDiffAt
      have h10 : ContDiffAt ℝ ∞ (fun z ↦ s (flowCLM d (t, z))) y := ContDiffAt.comp (g := s) y h6 h9
      ContDiffAt.comp (g := fun x : CoordSpace d ↦ x 0) y (by fun_prop) h10
    exact h8.congr_of_eventuallyEq (.of_forall fun z ↦ by
      change u t z = u t (spacePart d (flowPoint t z)); rw [spacePart_flowPoint])
  refine ⟨t₁, ht₁, u, fun t ht y hy ↦ ⟨(hu t ht y hy).1, fun s hs n hn ↦ ?_⟩, fun t ht y hy ↦ (hsm t ht y hy).contDiffWithinAt, fun t ht y hy v hv ↦ ?_, fun t ht t' ht' htt y hy ↦ ?_, fun K hK hKc ↦ ?_⟩
  · rw [(hF _ (hmem y hy s hs).1 (hmem y hy s hs).2).1 n hn]
    constructor
    · intro h1; exact (hinj y hy).injOn hs (hu t ht y hy).1 (h1.trans (hu t ht y hy).2.symm)
    · rintro rfl; exact (hu t ht y hy).2
  · -- (4.14)
    obtain ⟨a1, a2⟩ := hmem y hy _ (hu t ht y hy).1
    obtain ⟨-, -, hFd, -, hker⟩ := hF _ a1 a2
    let L := flowCLM d
    have hL : ∀ a : ℝ, ∀ v : EuclideanSpace ℝ (Fin d), L (a, v) = flowPoint a v := flowCLM_apply
    have h1 : HasFDerivAt (fun y ↦ (flowPoint (u t y) y : CoordSpace d)) (L.comp ((fderiv ℝ (u t) y).prod (.id ℝ _))) y := by
      have h2 := L.hasFDerivAt.comp y (((hsm t ht y hy).differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_id y))
      exact h2.congr_of_eventuallyEq (.of_forall fun z ↦ (hL _ _).symm)
    have h3 := (hFd.differentiableAt (by simp)).hasFDerivAt.comp y h1
    have h4 : (F ∘ fun y ↦ (flowPoint (u t y) y : CoordSpace d)) =ᶠ[𝓝 y] fun _ ↦ t := by
      filter_upwards [(isOpen_spaceCube d ε₁).mem_nhds hy] with z hz using (hu t ht z hz).2
    have h5 := (h3.congr_of_eventuallyEq h4.symm).unique (hasFDerivAt_const t y)
    have h6 : fderiv ℝ F (flowPoint (u t y) y) (flowPoint (fderiv ℝ (u t) y v) v) = 0 := by
      have := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v) h5
      rw [← hL]; exact this
    have h7 := hker (flowPoint (fderiv ℝ (u t) y v) v) (fun h8 ↦ hv (by rw [← spacePart_flowPoint (fderiv ℝ (u t) y v) v, h8, map_zero])) h6
    rwa [spacePart_flowPoint, flowPoint_zero] at h7
  · exact hlt y hy t ht _ (hu t' ht' y hy).1 (by rw [(hu t' ht' y hy).2]; exact htt)
  · -- the limit
    obtain ⟨Kf, hKf⟩ := h.lipschitz
    have hunif : ∀ e > 0, ∃ t₂ ∈ Ioc 0 t₁, ∀ t ∈ Ioo 0 t₂, ∀ y ∈ K, u t y < f y + e := fun e he ↦ by
      refine hKc.induction_on (p := fun s ↦ ∃ t₂ ∈ Ioc 0 t₁, ∀ t ∈ Ioo 0 t₂, ∀ y ∈ s, u t y < f y + e) ⟨t₁, ⟨ht₁, le_rfl⟩, fun _ _ _ hy ↦ hy.elim⟩ (fun s s' hs ⟨t₂, h1, h2⟩ ↦ ⟨t₂, h1, fun t ht y hy ↦ h2 t ht y (hs hy)⟩) ?_ ?_
      · rintro s s' ⟨t₂, h1, h2⟩ ⟨t₃, h3, h4⟩
        refine ⟨min t₂ t₃, ⟨lt_min h1.1 h3.1, (min_le_left _ _).trans h1.2⟩, fun t ht y hy ↦ hy.elim (h2 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ y) (h4 t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ y)⟩
      · intro y hy
        have hyc := hK hy
        have hfy := h.mem_Ioo y hyc
        obtain ⟨s, hs1, hs2⟩ := exists_between (lt_min (lt_add_of_pos_right (f y) he) hfy.2)
        have hsI : s ∈ Ioo (f y) ε₀ := ⟨hs1, hs2.trans_le (min_le_right _ _)⟩
        have hFs := (hF _ (hmem y hyc s hsI).1 (hmem y hyc s hsI).2).2.1
        obtain ⟨t₂, h1, h2⟩ := exists_between (lt_min hFs ht₁)
        have ht₂ : t₂ ∈ Ioo 0 t₁ := ⟨h1, h2.trans_le (min_le_right _ _)⟩
        have h3 : u t₂ y < f y + e := (hlt y hyc t₂ ht₂ s hsI (h2.trans_le (min_le_left _ _))).trans (hs2.trans_le (min_le_left _ _))
        have h4 : ∀ᶠ z in 𝓝[K] y, u t₂ z < f z + e :=
          ((hsm t₂ ht₂ y hyc).continuousAt.continuousWithinAt).eventually_lt (((hKf.continuousOn y hyc).mono hK).add continuousWithinAt_const) h3
        refine ⟨_, inter_mem h4 self_mem_nhdsWithin, t₂, ⟨h1, ht₂.2.le⟩, fun t ht z hz ↦ ?_⟩
        exact (hlt z (hK hz.2) t ⟨ht.1, ht.2.trans ht₂.2⟩ _ (hu t₂ ht₂ z (hK hz.2)).1 (by rw [(hu t₂ ht₂ z (hK hz.2)).2]; exact ht.2)).trans hz.1
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    obtain ⟨t₂, h1, h2⟩ := hunif e he
    filter_upwards [Ioo_mem_nhdsGT h1.1] with t ht y hy
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 (hu t ⟨ht.1, ht.2.trans_le h1.2⟩ y (hK hy)).1.1)]
    linarith [h2 t ht y hy]

end IsPastBoundaryChart

end Lorentz
