import Lorentz.SpacelikeDiameter.Definition

/-!
# Theorem 5.3: finitely many regular flow charts bound the spacelike diameter

Target T-loc-spacelike-diameter-finite (`programme/roadmap.toml`; layer 3, model C0). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`. Certified:

* **`schwthm:DiamFinite`** — Theorem 5.3, `:1136–1141`: `Lorentz.sbierski_theorem_5_3`.
* **`schwthm:connected_globally_hyperbolic_lorentzian`** — the same theorem in the introduction, `:167–171`: `Lorentz.sbierski_theorem_5_3`.

Theorem 5.3:

> Let $(N,g)$ be a connected and globally hyperbolic Lorentzian manifold with a $C^0$-regular metric $g$ and let $\psi_k : U_k \to D_k$,
> $k = 1, \ldots, K$, be a finite collection of regular flow charts for $N$ with $\bigcup_{1 \leq k \leq K} U_k = N$. Then one has $\diam_s(N) < \infty$.

* `sbierski_theorem_5_3`: the statement, with `Metric.IsRegularFlowChart` for « regular flow chart ».
* `exists_hypersurfaceDiam_le_of_isCauchySurface`: the bound for the smooth embedded hypersurfaces that are Cauchy surfaces of ETT.
* `exists_hypersurfaceDiam_le`: one bound for all the Cauchy hypersurfaces, in every universe.
* Step 1 is `pathDiam_univ_le_sum`, with the connectedness of `Σ`, `IsCauchyHypersurface.preconnectedSpace`. Step 2.1 is
  `Metric.IsFlowLineChart.exists_graph`. Steps 2.2 and 2.3 are replaced by one inequality, `Metric.val_chartVector_le`, that needs no bound of the slope.
  Step 2 is `Metric.IsFlowLineChart.pathDiam_preimage_le`, with an explicit constant.
* `Metric.hypersurfaceDiam_eq_of_range_eq`: `diam Σ` depends on the subset `Σ` of `N` only.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| continuous metric | ✓ carried |
| `N` connected | ✓ carried |
| `N` globally hyperbolic (Definition 2.12) | ✓ carried in `sbierski_theorem_5_3`, not used; absent from `exists_hypersurfaceDiam_le` |
| `N` time-oriented (Definition 2.12) | ✓ carried |
| smooth, Hausdorff, second countable, of dimension `d + 1 ≥ 2` (`:228`) | ✓ carried |
| finitely many regular flow charts that cover `N` | ✓ carried |

## SCOPE (disclosed)

* The theorem holds whatever the answer to OQ-114: it bounds the diameters of the hypersurfaces of Definition 2.12, and with them those of ETT's Cauchy
  surfaces that are smooth embedded hypersurfaces (`exists_hypersurfaceDiam_le_of_isCauchySurface`). « Globally hyperbolic » is not used.
* `diam_e(B)` is by the curves in `B`, as in the proof (`:1221–1223`); so each `B_k` is connected.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v w w' z z'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M} {τ : TimeOrientation g}

/-! ## 1. A timelike curve without end points, without a time direction -/

/-- A smooth curve over an open interval, with timelike velocity and without end points, meets a Cauchy surface of the timelike curves at
exactly one time. Its time direction is not prescribed. -/
theorem TimeOrientation.IsTimelikeCauchyOn.existsUnique_of_smooth [IsManifold 𝓘(ℝ, E) ∞ M] {S : Set M} (hS : Preperfect S)
    (hC : τ.IsTimelikeCauchyOn ∞ ⊤ S) {J : Set ℝ} {c : ℝ → M} (hJ : IsOpen J) (hJo : J.OrdConnected) (hne : J.Nonempty)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c J) (ht : ∀ s ∈ J, g.IsTimelike (Metric.velocityOn (E := E) c J s))
    (hend : ∀ p, ¬ IsFutureEnd J c p ∧ ¬ IsPastEnd J c p) : ∃! s, s ∈ J ∧ c s ∈ S := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have key : ∀ σ : TimeOrientation g, σ.IsTimelikeCauchyOn ∞ ⊤ S →
      (∀ s ∈ J, σ.IsFutureTimelike (Metric.velocityOn (E := E) c J s)) → ∃! s, s ∈ J ∧ c s ∈ S := by
    intro σ hσ hF
    have hseg : ∀ a ∈ J, ∀ b ∈ J, a < b → σ.IsTimelikeSegment ∞ c a b := fun a ha b hb hab ↦ by
      have hsub := hJo.out ha hb
      refine ⟨hc.mono hsub, fun t ht ↦ ?_⟩
      have h1 := Metric.velocityOn_subset (E := E) hsub ((hc t (hsub ht)).mdifferentiableWithinAt hn) (uniqueDiffOn_Icc hab t ht)
      exact (iff_of_eq (congrArg (fun q : E ↦ σ.IsFutureTimelike (x := c t) q) h1)).2 (hF t (hsub ht))
    have hin : σ.IsInextendibleTimelike ∞ ⊤ J c :=
      { ordConnected := hJo
        left := fun t ht r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, hseg r hr t ht hrt⟩
        right := fun t ht r hr hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, hseg t ht r hr hrt⟩
        nonempty := hne
        mapsTo := fun _ _ ↦ trivial
        not_isFutureEnd := fun y _ ↦ (hend y).1
        not_isPastEnd := fun y _ ↦ (hend y).2 }
    exact hσ.existsUnique_time hn hS hin
  -- the sign of `g(X, c')`, `X` the orienting field, is constant
  have hcont : ContinuousOn (fun s ↦ g.val (c s) (τ.field (c s)) (Metric.velocityOn (E := E) c J s)) J :=
    τ.continuous_val_field.comp_continuousOn (Metric.continuousOn_velocityOn_of_contMDiffOn hJ.uniqueDiffOn (hc.of_le (by simp)))
  have hne0 : ∀ s ∈ J, g.val (c s) (τ.field (c s)) (Metric.velocityOn (E := E) c J s) ≠ 0 := fun s hs ↦
    τ.val_field_ne_zero (ht s hs).isCausalVector
  obtain ⟨s₀, hs₀⟩ := hne
  rcases (hne0 s₀ hs₀).lt_or_gt with h0 | h0
  · refine key τ hC fun s hs ↦ ⟨ht s hs, ?_⟩
    by_contra h1
    obtain ⟨r, hr, hr0⟩ := hJo.isPreconnected.intermediate_value hs₀ hs hcont ⟨h0.le, not_lt.1 h1⟩
    exact hne0 r hr hr0
  · refine key τ.reverse (hC.reverse hn) fun s hs ↦ TimeOrientation.reverse_isFutureTimelike_iff_isPastTimelike.2 ⟨ht s hs, ?_⟩
    by_contra h1
    obtain ⟨r, hr, hr0⟩ := hJo.isPreconnected.intermediate_value hs hs₀ hcont ⟨not_lt.1 h1, h0.le⟩
    exact hne0 r hr hr0

/-! ## 2. The quadratic form in a chart with bounded components -/

/-- **The metric is bounded by the Euclidean norm of the space part**, where `|g_{μν}| ≤ C` and `g_{00} ≤ c < 0`:
`g(X, X) ≤ (C + C²/|c|) (d |X̲|)²`. The time component `X₀` does not enter: `g_{00} X₀² + 2 X₀ g_{0i} X_i` has the maximum
`(g_{0i} X_i)²/|g_{00}|` in `X₀`. This replaces Steps 2.2 and 2.3 of the proof of Theorem 5.3 (`:1182–1219`), which bound the slope of the graph
first. -/
theorem Metric.val_chartVector_le {d : ℕ} {ψ : OpenPartialHomeomorph M (CoordSpace d)} {x : CoordSpace d} {C c : ℝ} (hc : c < 0)
    (hC : ∀ μ ν, |g.components ψ x μ ν| ≤ C) (h00 : g.components ψ x 0 0 ≤ c) (X : CoordSpace d) :
    g.val (ψ.symm x) (chartVector ψ x X) (chartVector ψ x X) ≤ (C + C ^ 2 / -c) * (d * ‖spacePart d X‖) ^ 2 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  set m : ℝ := d * ‖spacePart d X‖ with hm
  have hm0 : 0 ≤ m := by positivity
  have hsum : ∑ i : Fin d, |X i.succ| ≤ m := by
    calc ∑ i : Fin d, |X i.succ| ≤ ∑ _i : Fin d, ‖spacePart d X‖ :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [← spacePart_apply, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (spacePart d X) i
      _ = m := by simp [hm]
  set G := g.components ψ x with hG
  set a := X 0 with ha
  have h1 : ∀ H : Fin d → ℝ, (∀ i, |H i| ≤ C) → |∑ i : Fin d, X i.succ * H i| ≤ C * m := by
    intro H hH
    calc |∑ i : Fin d, X i.succ * H i| ≤ ∑ i : Fin d, |X i.succ * H i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, C * |X i.succ| := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, mul_comm]; gcongr; exact hH i
      _ = C * ∑ i : Fin d, |X i.succ| := by rw [Finset.mul_sum]
      _ ≤ C * m := by gcongr
  have h2 : ∑ μ, ∑ ν, X μ * X ν * G μ ν = a ^ 2 * G 0 0 + a * ∑ i : Fin d, X i.succ * G 0 i.succ +
      a * ∑ i : Fin d, X i.succ * G i.succ 0 + ∑ i : Fin d, X i.succ * ∑ j : Fin d, X j.succ * G i.succ j.succ := by
    simp only [Fin.sum_univ_succ, Finset.mul_sum, Finset.sum_add_distrib]
    rw [show X 0 * X 0 * G 0 0 = a ^ 2 * G 0 0 by rw [ha]; ring]
    have e1 : ∀ i : Fin d, X 0 * X i.succ * G 0 i.succ = a * (X i.succ * G 0 i.succ) := fun i ↦ by ring
    have e2 : ∀ i : Fin d, X i.succ * X 0 * G i.succ 0 = a * (X i.succ * G i.succ 0) := fun i ↦ by ring
    have e3 : ∀ i j : Fin d, X i.succ * X j.succ * G i.succ j.succ = X i.succ * (X j.succ * G i.succ j.succ) := fun i j ↦ by ring
    simp only [e1, e2, e3]; ring
  rw [g.val_chartVector_self, h2]
  have h3 := h1 (fun i ↦ G 0 i.succ) fun i ↦ hC _ _
  have h4 := h1 (fun i ↦ G i.succ 0) fun i ↦ hC _ _
  have h5 : ∑ i : Fin d, X i.succ * ∑ j : Fin d, X j.succ * G i.succ j.succ ≤ C * m * m := by
    calc _ ≤ |∑ i : Fin d, X i.succ * ∑ j : Fin d, X j.succ * G i.succ j.succ| := le_abs_self _
      _ ≤ ∑ i : Fin d, |X i.succ| * (C * m) := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; gcongr; exact h1 _ fun j ↦ hC _ _)
      _ = (C * m) * ∑ i : Fin d, |X i.succ| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ C * m * m := by gcongr
  have h6 : ∀ t : ℝ, |t| ≤ C * m → a * t ≤ |a| * (C * m) := fun t ht ↦
    (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have h7 : a ^ 2 * c + 2 * (|a| * (C * m)) ≤ C ^ 2 / -c * m ^ 2 := by
    have hc' : 0 < -c := by linarith
    have h8 : C ^ 2 / -c * m ^ 2 - (a ^ 2 * c + 2 * (|a| * (C * m))) = (C * m - -c * |a|) ^ 2 / -c := by
      have := hc'.ne'
      have hc0 : c ≠ 0 := hc.ne
      rw [← sq_abs a]; field_simp; ring
    have h9 : 0 ≤ (C * m - -c * |a|) ^ 2 / -c := by positivity
    linarith
  have h8 : a ^ 2 * G 0 0 ≤ a ^ 2 * c := by gcongr
  nlinarith [h6 _ h3, h6 _ h4]

/-! ## 3. Step 2: the diameter of `Σ ∩ U` -/

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace F Sig] {ι : Sig → M} {d : ℕ}

/-- **Step 2.1 of the proof of Theorem 5.3** (Sbierski 1507.00601, `:1172–1180`): `Σ ∩ U` is the graph over `B` of a smooth function. `gr` is
its parametrisation `y ↦ (f(y), y)`, a map to `Σ` (the `ω` of the paper); `B` is open. -/
theorem Metric.IsFlowLineChart.exists_graph [Nonempty Sig] {ψ : OpenPartialHomeomorph M (CoordSpace d)} {B : Set (EuclideanSpace ℝ (Fin d))}
    {I : EuclideanSpace ℝ (Fin d) → Set ℝ} (hψ : g.IsFlowLineChart ψ B I) (hd : finrank ℝ E = d + 1) (hd1 : 1 ≤ d)
    (h : τ.IsCauchyHypersurface F ι) :
    IsOpen B ∧ ∃ gr : EuclideanSpace ℝ (Fin d) → Sig, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, F) ∞ gr B ∧
      gr '' B = ι ⁻¹' ψ.source ∧ ∀ y ∈ B, spacePart d (ψ (ι (gr y))) = y := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hE : 2 ≤ finrank ℝ E := by omega
  have hS := h.isEmbeddedHypersurface.preperfect hE
  have hC := (TimeOrientation.isMetOnce_iff_isTimelikeCauchyOn (n := ⊤) (by simp) hS).1 h.isMetOnce
  obtain ⟨C, c, hc, hb⟩ := hψ.bounds
  have htl : ∀ x ∈ ψ.target, g.IsTimelike (chartVector (E := E) ψ x (stdVec 0)) := fun x hx ↦ ((hb x hx).2).trans_lt hc
  -- each line meets `Σ` once
  have hmeet : ∀ y ∈ B, ∃! s, s ∈ I y ∧ ψ.symm (flowPoint s y) ∈ range ι := by
    intro y hy
    have hline : ∀ s, HasDerivAt (fun s : ℝ ↦ flowPoint s y) (stdVec 0) s := fun s ↦ by
      have h3 : (fun s : ℝ ↦ flowPoint s y) = fun s ↦ flowPoint 0 y + s • stdVec 0 := by
        ext1 s; rw [← flowPoint_add, zero_add]
      rw [h3]
      exact ((((hasDerivAt_id s).smul_const (stdVec 0 : CoordSpace d)).const_add (flowPoint 0 y))).congr_deriv (one_smul ℝ _)
    have hsm : ContDiff ℝ ∞ fun s : ℝ ↦ flowPoint s y := by
      have h3 : (fun s : ℝ ↦ flowPoint s y) = fun s ↦ flowPoint 0 y + s • stdVec 0 := by
        ext1 s; rw [← flowPoint_add, zero_add]
      rw [h3]; fun_prop
    refine hC.existsUnique_of_smooth hS (hψ.isOpen y hy) (hψ.ordConnected y hy) (hψ.nonempty y hy)
      (hψ.contMDiffOn_symm.comp (contMDiffOn_iff_contDiffOn.2 hsm.contDiffOn) fun s hs ↦ hψ.flowPoint_mem hy hs)
      (fun s hs ↦ ?_) (hψ.inextendible y hy)
    have hx := hψ.flowPoint_mem hy hs
    have h1 := ((hψ.contMDiffOn_symm.contMDiffAt (ψ.open_target.mem_nhds hx)).mdifferentiableAt hn).hasMFDerivAt
    have h2 := (HasMFDerivAt.comp s h1 (hline s).hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt (s := I y)
    have h3 := Metric.velocityOn_of_hasMFDerivWithinAt (E := E) (w := (chartVector (E := E) ψ (flowPoint s y) (stdVec 0) : E))
      ((hψ.isOpen y hy).uniqueDiffOn s hs) (h2.congr_mfderiv (by
        refine ContinuousLinearMap.ext_ring ?_
        change mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ψ.symm (flowPoint s y) (ContinuousLinearMap.toSpanSingleton ℝ (stdVec 0) (1 : ℝ)) =
          ContinuousLinearMap.toSpanSingleton ℝ (chartVector (E := E) ψ (flowPoint s y) (stdVec 0) : E) (1 : ℝ)
        rw [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul, one_smul]
        rfl))
    exact (iff_of_eq (congrArg (fun q : E ↦ g.IsTimelike (x := ψ.symm (flowPoint s y)) q) h3)).2 (htl _ hx)
  -- the point of `Σ ∩ U` over `y`
  have hex : ∀ y ∈ B, ∃ x : Sig, ι x ∈ ψ.source ∧ spacePart d (ψ (ι x)) = y := by
    intro y hy
    obtain ⟨s, ⟨hs, x, hx⟩, -⟩ := hmeet y hy
    have h1 := hψ.flowPoint_mem hy hs
    exact ⟨x, hx ▸ ψ.map_target h1, by rw [hx, ψ.right_inv h1, spacePart_flowPoint]⟩
  have huniq : ∀ x x' : Sig, ι x ∈ ψ.source → ι x' ∈ ψ.source → spacePart d (ψ (ι x)) = spacePart d (ψ (ι x')) → x = x' := by
    intro x x' hx hx' he
    obtain ⟨h1, h2⟩ := hψ.mem_of_mem_target (ψ.map_source hx)
    obtain ⟨-, h3⟩ := hψ.mem_of_mem_target (ψ.map_source hx')
    rw [← he] at h3
    have e1 : ψ.symm (flowPoint (ψ (ι x) 0) (spacePart d (ψ (ι x)))) = ι x := by rw [flowPoint_spacePart, ψ.left_inv hx]
    have e2 : ψ.symm (flowPoint (ψ (ι x') 0) (spacePart d (ψ (ι x)))) = ι x' := by rw [he, flowPoint_spacePart, ψ.left_inv hx']
    have h4 := (hmeet _ h1).unique ⟨h2, x, e1.symm⟩ ⟨h3, x', e2.symm⟩
    refine h.isEmbeddedHypersurface.isEmbedding.injective ?_
    rw [← e1, ← e2, h4]
  have hsec : ∀ x : Sig, ι x ∈ ψ.source → ∃ s : EuclideanSpace ℝ (Fin d) → Sig,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, F) ∞ s (spacePart d (ψ (ι x))) ∧
      ∀ᶠ y in 𝓝 (spacePart d (ψ (ι x))), spacePart d (ψ (ι (s y))) = y ∧ ι (s y) ∈ ψ.source := by
    intro x hx
    obtain ⟨s, h1, h2, h3, -⟩ := h.exists_section hE hd hψ.contMDiffOn hψ.contMDiffOn_symm hx (htl _ (ψ.map_source hx))
    refine ⟨s, h1, h3.and ?_⟩
    refine h1.continuousAt.eventually (p := fun z ↦ ι z ∈ ψ.source) ?_
    rw [h2]
    exact h.isEmbeddedHypersurface.contMDiff.continuous.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hx)
  have hBo : IsOpen B := by
    refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
    obtain ⟨x, hx, hxy⟩ := hex y hy
    obtain ⟨s, -, h2⟩ := hsec x hx
    rw [hxy] at h2
    filter_upwards [h2] with z hz
    have := (hψ.mem_of_mem_target (ψ.map_source hz.2)).1
    rwa [hz.1] at this
  classical
  rcases B.eq_empty_or_nonempty with hB | ⟨y₀, hy₀⟩
  · -- `U` is empty
    have hU : ι ⁻¹' ψ.source = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
      have := (hψ.mem_of_mem_target (ψ.map_source hx)).1
      rw [hB] at this; exact this
    exact ⟨hBo, fun _ ↦ Classical.arbitrary Sig, contMDiffOn_const, by rw [hB, image_empty, hU], fun y hy ↦ by rw [hB] at hy; exact hy.elim⟩
  · obtain ⟨x₀, -, -⟩ := hex y₀ hy₀
    let gr : EuclideanSpace ℝ (Fin d) → Sig := fun y ↦ if hy : y ∈ B then (hex y hy).choose else x₀
    have hgr : ∀ y ∈ B, ι (gr y) ∈ ψ.source ∧ spacePart d (ψ (ι (gr y))) = y := fun y hy ↦ by
      simp only [gr, dif_pos hy]; exact (hex y hy).choose_spec
    refine ⟨hBo, gr, fun y hy ↦ ?_, ?_, fun y hy ↦ (hgr y hy).2⟩
    · obtain ⟨s, h1, h2⟩ := hsec (gr y) (hgr y hy).1
      rw [(hgr y hy).2] at h1 h2
      refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [h2, hBo.mem_nhds hy] with z hz hzB
      exact huniq _ _ (hgr z hzB).1 hz.2 ((hgr z hzB).2.trans hz.1.symm)
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact (hgr y hy).1
      · intro hx
        have hy := (hψ.mem_of_mem_target (ψ.map_source hx)).1
        exact ⟨_, hy, huniq _ _ (hgr _ hy).1 hx (hgr _ hy).2⟩

/-- **Step 2 of the proof of Theorem 5.3** (Sbierski 1507.00601, `:1168–1234`), with the constant: `diam(Σ ∩ U) ≤ K diam_e(B)`, where `K` depends on the
bounds `C`, `c` of the components and on `d`, not on `Σ`. -/
theorem Metric.IsFlowLineChart.pathDiam_preimage_le {ψ : OpenPartialHomeomorph M (CoordSpace d)} {B : Set (EuclideanSpace ℝ (Fin d))}
    {I : EuclideanSpace ℝ (Fin d) → Set ℝ} (hψ : g.IsFlowLineChart ψ B I) (hd : finrank ℝ E = d + 1) (hd1 : 1 ≤ d) {C c : ℝ} (hc : c < 0)
    (hb : ∀ x ∈ ψ.target, (∀ μ ν, |g.components ψ x μ ν| ≤ C) ∧ g.components ψ x 0 0 ≤ c) (h : τ.IsCauchyHypersurface F ι) :
    pathDiam (g.inducedSpeed (F := F) ι) (ι ⁻¹' ψ.source) ≤
      ((Real.toNNReal (√(C + C ^ 2 / -c) * d) + 1 : NNReal) : ENNReal) * pathDiam (normSpeed (EuclideanSpace ℝ (Fin d))) B := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  rcases isEmpty_or_nonempty Sig with hSig | hSig
  · exact pathDiam_le fun x ↦ (hSig.false x).elim
  obtain ⟨hBo, gr, hgr, himg, hsp⟩ := hψ.exists_graph hd hd1 h
  rw [← himg]
  refine pathDiam_image_le (by positivity) hBo hgr fun y hy w ↦ ?_
  have hx : ι (gr y) ∈ ψ.source := by
    have : gr y ∈ gr '' B := mem_image_of_mem gr hy
    rw [himg] at this; exact this
  have hxt := ψ.map_source hx
  let W : EuclideanSpace ℝ (Fin d) →L[ℝ] F := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, F) gr y
  let A : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι (gr y)
  let D : E →L[ℝ] CoordSpace d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) ψ (ι (gr y))
  -- the space part of the image of `w` is `w`
  have h1 : spacePart d (D (A (W w))) = w := by
    have h2 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (fun y ↦ spacePart d (ψ (ι (gr y)))) y
        (spacePart d ∘L (D ∘L (A ∘L W))) :=
      HasMFDerivAt.comp y (I' := 𝓘(ℝ, CoordSpace d)) (spacePart d).hasFDerivAt.hasMFDerivAt
        (((hψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hx)).mdifferentiableAt hn).hasMFDerivAt.comp y
          (((h.isEmbeddedHypersurface.contMDiff (gr y)).mdifferentiableAt hn).hasMFDerivAt.comp y
            ((hgr.contMDiffAt (hBo.mem_nhds hy)).mdifferentiableAt hn).hasMFDerivAt))
    have h3 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (fun y ↦ spacePart d (ψ (ι (gr y)))) y
        (ContinuousLinearMap.id ℝ _) :=
      (hasMFDerivAt_id (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) y).congr_of_eventuallyEq
        (by filter_upwards [hBo.mem_nhds hy] with z hz using hsp z hz)
    exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ L w) (hasMFDerivAt_unique h2 h3)
  have h4 : (g.val (ι (gr y)) : E →L[ℝ] E →L[ℝ] ℝ) (A (W w)) (A (W w)) ≤ (C + C ^ 2 / -c) * (d * ‖w‖) ^ 2 := by
    have h5 := Metric.val_chartVector_le hc (hb _ hxt).1 (hb _ hxt).2 (D (A (W w)))
    rw [h1] at h5
    have h6 : (chartVector (E := E) ψ (ψ (ι (gr y))) (D (A (W w))) : E) = A (W w) :=
      chartVector_mfderiv hψ.contMDiffOn hψ.contMDiffOn_symm hx _
    have h7 : ∀ (p : M) (a b : E) (R : ℝ), p = ι (gr y) → a = b → (g.val p : E →L[ℝ] E →L[ℝ] ℝ) a a ≤ R →
        (g.val (ι (gr y)) : E →L[ℝ] E →L[ℝ] ℝ) b b ≤ R := by rintro _ a _ R rfl rfl h; exact h
    exact h7 _ _ _ _ (ψ.left_inv hx) h6 h5
  calc g.inducedSpeed (F := F) ι (gr y) (W w) = √((g.val (ι (gr y)) : E →L[ℝ] E →L[ℝ] ℝ) (A (W w)) (A (W w))) := rfl
    _ ≤ √((C + C ^ 2 / -c) * (d * ‖w‖) ^ 2) := Real.sqrt_le_sqrt h4
    _ = √(C + C ^ 2 / -c) * d * ‖w‖ := by
      rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity), mul_assoc]
    _ ≤ (Real.toNNReal (√(C + C ^ 2 / -c) * d) + 1 : NNReal) * ‖w‖ := by
      gcongr
      rw [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
      linarith

/-- For each flow chart one constant serves for every Cauchy hypersurface: `diam(Σ ∩ U) ≤ C_k < ∞`. -/
theorem Metric.IsRegularFlowChart.exists_pathDiam_le {ψ : OpenPartialHomeomorph M (CoordSpace d)} (hψ : g.IsRegularFlowChart ψ)
    (hd : finrank ℝ E = d + 1) (hd1 : 1 ≤ d) : ∃ C : ENNReal, C < ⊤ ∧ ∀ (τ : TimeOrientation g) (F : Type w) [NormedAddCommGroup F]
      [NormedSpace ℝ F] (Sig : Type w') [TopologicalSpace Sig] [ChartedSpace F Sig] (ι : Sig → M), τ.IsCauchyHypersurface F ι →
        pathDiam (g.inducedSpeed (F := F) ι) (ι ⁻¹' ψ.source) ≤ C := by
  obtain ⟨B, I, h1, h2⟩ := hψ
  obtain ⟨C, c, hc, hb⟩ := h1.bounds
  exact ⟨_, ENNReal.mul_lt_top ENNReal.coe_lt_top h2, fun τ F _ _ Sig _ _ ι h ↦ h1.pathDiam_preimage_le hd hd1 hc hb h⟩

/-! ## 4. Theorem 5.3 -/

/-- **Theorem 5.3 with a bound on every Cauchy hypersurface**, in any universe: if finitely many regular flow charts cover the connected `N`, one
constant bounds the diameters of all the Cauchy hypersurfaces. That `N` has a Cauchy hypersurface is not used. -/
theorem exists_hypersurfaceDiam_le [PreconnectedSpace M] (hd : finrank ℝ E = d + 1) (hd1 : 1 ≤ d) {K : Type*} [Finite K]
    {ψ : K → OpenPartialHomeomorph M (CoordSpace d)} (hψ : ∀ k, g.IsRegularFlowChart (ψ k)) (hcov : ⋃ k, (ψ k).source = univ) :
    ∃ C : ENNReal, C < ⊤ ∧ ∀ (τ : TimeOrientation g) (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F] (Sig : Type w') [TopologicalSpace Sig]
      [ChartedSpace F Sig] (ι : Sig → M), τ.IsCauchyHypersurface F ι → g.hypersurfaceDiam F ι ≤ C := by
  haveI := Fintype.ofFinite K
  choose C hC h1 using fun k ↦ (hψ k).exists_pathDiam_le.{u, v, w, w'} hd hd1
  refine ⟨∑ k, C k, ENNReal.sum_lt_top.2 fun k _ ↦ hC k, fun τ F _ _ Sig _ _ ι h ↦ ?_⟩
  haveI := h.preconnectedSpace (by omega)
  refine (pathDiam_univ_le_sum isAbsHomogeneous_inducedSpeed (V := fun k ↦ ι ⁻¹' (ψ k).source)
    (fun k ↦ (ψ k).open_source.preimage h.isEmbeddedHypersurface.contMDiff.continuous) ?_).trans
    (Finset.sum_le_sum fun k _ ↦ h1 k τ F Sig ι h)
  rw [← preimage_iUnion, hcov, preimage_univ]

/-- **The bound for ETT's Cauchy surfaces**: the same constant serves for the smooth embedded hypersurfaces that are Cauchy surfaces of ETT, which are among
those of Definition 2.12. So Theorem 5.3 also holds if `diam_s` is taken over ETT's (OQ-114). -/
theorem exists_hypersurfaceDiam_le_of_isCauchySurface [PreconnectedSpace M] (hd : finrank ℝ E = d + 1) (hd1 : 1 ≤ d) {K : Type*} [Finite K]
    {ψ : K → OpenPartialHomeomorph M (CoordSpace d)} (hψ : ∀ k, g.IsRegularFlowChart (ψ k)) (hcov : ⋃ k, (ψ k).source = univ) :
    ∃ C : ENNReal, C < ⊤ ∧ ∀ (τ : TimeOrientation g) (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F] (Sig : Type w') [TopologicalSpace Sig]
      [ChartedSpace F Sig] (ι : Sig → M), IsEmbeddedHypersurface E F ι → τ.causality.IsCauchySurface (range ι) → g.hypersurfaceDiam F ι ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_hypersurfaceDiam_le.{u, v, w, w'} hd hd1 hψ hcov
  exact ⟨C, hC, fun τ F _ _ Sig _ _ ι h1 h2 ↦ h τ F Sig ι (TimeOrientation.isCauchyHypersurface_of_isCauchySurface (by omega) h1 h2)⟩

omit [SigmaCompactSpace M] in
/-- **Sbierski 1507.00601, Theorem 5.3, as printed**: `(N, g)` is a connected and globally hyperbolic Lorentzian manifold with a continuous metric,
of dimension `d + 1 ≥ 2`, Hausdorff and
second countable, covered by the domains of finitely many regular flow charts `ψ₁, …, ψ_K`. Then `diam_s(N) < ∞`. « Globally hyperbolic »
is the paper's, `HasCauchyHypersurface`; it is not used. -/
theorem sbierski_theorem_5_3 [SecondCountableTopology M] [ConnectedSpace M] (hd : finrank ℝ E = d + 1) (hd1 : 1 ≤ d) (_hG : τ.HasCauchyHypersurface) {K : ℕ}
    {ψ : Fin K → OpenPartialHomeomorph M (CoordSpace d)} (hψ : ∀ k, g.IsRegularFlowChart (ψ k)) (hcov : ⋃ k, (ψ k).source = univ) :
    τ.spacelikeDiam < ⊤ := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨C, hC, h⟩ := exists_hypersurfaceDiam_le.{u, v, u, v} hd hd1 hψ hcov
  exact (TimeOrientation.spacelikeDiam_le fun F _ _ Sig _ _ ι hι ↦ h τ F Sig ι hι).trans_lt hC

/-! ## 5. The diameter depends on the set only -/

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- Two parametrisations of the same embedded hypersurface differ by a smooth map. -/
theorem IsEmbeddedHypersurface.exists_reparam {F' : Type z} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {Sig' : Type z'} [TopologicalSpace Sig']
    [ChartedSpace F' Sig'] {ι' : Sig' → M} [IsManifold 𝓘(ℝ, E) ∞ M] (h : IsEmbeddedHypersurface E F ι) (h' : IsEmbeddedHypersurface E F' ι')
    (he : range ι = range ι') : ∃ θ : Sig → Sig', ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ θ ∧ Surjective θ ∧ ∀ x, ι' (θ x) = ι x := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  haveI := h'.smooth
  choose θ hθ using fun x ↦ (he ▸ mem_range_self x : ι x ∈ range ι')
  have hθc : Continuous θ := by
    rw [h'.isEmbedding.continuous_iff]
    exact h.isEmbedding.continuous.congr fun x ↦ (hθ x).symm
  refine ⟨θ, fun x ↦ ?_, fun y ↦ ?_, hθ⟩
  · set y := θ x with hy
    set e := chartAt E (ι' y) with heq
    have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas _
    have hes : ι' y ∈ e.source := mem_chart_source E _
    have hesm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source := contMDiffOn_chart
    let A : F' →L[ℝ] E := mfderiv 𝓘(ℝ, F') 𝓘(ℝ, E) ι' y
    have hA : Injective A := h'.mfderiv_injective y
    haveI : FiniteDimensional ℝ F' := .of_injective (A : F' →ₗ[ℝ] E) hA
    let D : E →L[ℝ] E := Metric.dchart e (ι' y)
    have hD : Injective D := fun v w hvw ↦ by
      have h2 : ∀ v, Metric.dsymm e (e (ι' y)) (D v) = v := fun v ↦
        congrArg (fun L : E →L[ℝ] E ↦ L v) (Metric.dsymm_comp_dchart hem hes)
      exact (h2 v).symm.trans ((congrArg (Metric.dsymm e (e (ι' y))) hvw).trans (h2 w))
    obtain ⟨L, hL⟩ := ((D ∘L A : F' →L[ℝ] E) : F' →ₗ[ℝ] E).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (hD.comp hA))
    let L' : E →L[ℝ] F' := LinearMap.toContinuousLinearMap L
    have hsm : ContMDiffAt 𝓘(ℝ, F') 𝓘(ℝ, F') ∞ (fun z ↦ L' (e (ι' z))) y :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E)) y (contMDiffAt_iff_contDiffAt.2 L'.contDiff.contDiffAt)
        (ContMDiffAt.comp y (hesm.contMDiffAt (e.open_source.mem_nhds hes)) (h'.contMDiff y))
    have hder : HasMFDerivAt 𝓘(ℝ, F') 𝓘(ℝ, F') (fun z ↦ L' (e (ι' z))) y (L' ∘L (D ∘L A)) :=
      HasMFDerivAt.comp y (I' := 𝓘(ℝ, E)) L'.hasFDerivAt.hasMFDerivAt
        (((hesm.contMDiffAt (e.open_source.mem_nhds hes)).mdifferentiableAt hn).hasMFDerivAt.comp y
          ((h'.contMDiff y).mdifferentiableAt hn).hasMFDerivAt)
    obtain ⟨s, hs, -, -, hs2⟩ := exists_local_section hsm (by
      rw [hder.mfderiv]
      intro v w hvw
      have h3 : ∀ v : F', L' (D (A v)) = v := fun v ↦ congrArg (fun T : F' →ₗ[ℝ] F' ↦ T v) hL
      exact (h3 v).symm.trans (Eq.trans hvw (h3 w))) rfl
    -- near `x`, `θ = s ∘ L' ∘ e ∘ ι`
    have hxe : ι x ∈ e.source := by rw [← hθ x]; exact hes
    have h4 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ (fun z ↦ L' (e (ι z))) x :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E)) x (contMDiffAt_iff_contDiffAt.2 L'.contDiff.contDiffAt)
        (ContMDiffAt.comp x (hesm.contMDiffAt (e.open_source.mem_nhds hxe)) (h.contMDiff x))
    have h5 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ (fun z ↦ s (L' (e (ι z)))) x := by
      refine ContMDiffAt.comp (I' := 𝓘(ℝ, F')) x ?_ h4
      rwa [← hθ x]
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [hθc.continuousAt.eventually hs2] with z hz
    rw [← hθ z]; exact hz.symm
  · obtain ⟨x, hx⟩ : ι' y ∈ range ι := he ▸ mem_range_self y
    exact ⟨x, h'.isEmbedding.injective ((hθ x).trans hx)⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem Metric.hypersurfaceDiam_le_of_range_eq {F' : Type z} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {Sig' : Type z'} [TopologicalSpace Sig']
    [ChartedSpace F' Sig'] {ι' : Sig' → M} (h : IsEmbeddedHypersurface E F ι) (h' : IsEmbeddedHypersurface E F' ι') (he : range ι = range ι') :
    g.hypersurfaceDiam F' ι' ≤ g.hypersurfaceDiam F ι := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨θ, hθ, hsur, hc⟩ := h.exists_reparam h' he
  have h1 := pathDiam_image_le (K := 1) (ℓ := g.inducedSpeed (F := F) ι) (ℓ' := g.inducedSpeed (F := F') ι') one_ne_zero isOpen_univ
    hθ.contMDiffOn fun x _ v ↦ by
      let W : F →L[ℝ] F' := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') θ x
      let A' : F' →L[ℝ] E := mfderiv 𝓘(ℝ, F') 𝓘(ℝ, E) ι' (θ x)
      let A : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x
      have h2 : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, E) (fun x ↦ ι' (θ x)) x (A' ∘L W) :=
        HasMFDerivAt.comp x ((h'.contMDiff (θ x)).mdifferentiableAt hn).hasMFDerivAt ((hθ x).mdifferentiableAt hn).hasMFDerivAt
      have h3 : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, E) (fun x ↦ ι' (θ x)) x A :=
        ((h.contMDiff x).mdifferentiableAt hn).hasMFDerivAt.congr_of_eventuallyEq (Eventually.of_forall hc)
      have h4 : A' (W v) = A v := congrArg (fun L : F →L[ℝ] E ↦ L v) (hasMFDerivAt_unique h2 h3)
      have h5 : ∀ (p : M) (a b : E), p = ι x → a = b → √((g.val p : E →L[ℝ] E →L[ℝ] ℝ) a a) ≤ √((g.val (ι x) : E →L[ℝ] E →L[ℝ] ℝ) b b) := by
        rintro _ a _ rfl rfl; exact le_rfl
      rw [NNReal.coe_one, one_mul]
      exact h5 _ _ _ (hc x) h4
  rwa [image_univ, hsur.range_eq, ENNReal.coe_one, one_mul] at h1

omit [T2Space M] [SigmaCompactSpace M] in
/-- **`diam Σ` depends on the subset `Σ` of `N` only**, not on the manifold `Sig` that parametrises it. -/
theorem Metric.hypersurfaceDiam_eq_of_range_eq {F' : Type z} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {Sig' : Type z'} [TopologicalSpace Sig']
    [ChartedSpace F' Sig'] {ι' : Sig' → M} (h : IsEmbeddedHypersurface E F ι) (h' : IsEmbeddedHypersurface E F' ι') (he : range ι = range ι') :
    g.hypersurfaceDiam F ι = g.hypersurfaceDiam F' ι' := by
  refine le_antisymm ?_ ?_
  · exact hypersurfaceDiam_le_of_range_eq h' h he.symm
  · exact hypersurfaceDiam_le_of_range_eq h h' he

end Lorentz
