import Lorentz.C0ConeSandwich

/-!
# The cones of a near-Minkowskian chart whose image is not a cube

Programme target T-loc-c0-past-boundary-chart (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the lines of
`references/sbierski/text/sbierski2023c.txt`.

`Lorentz.C0ConeSandwich` has its cones for charts onto a cube centred at `0`. The past boundary chart is onto a box `]-ε₀, ε₀[ × ]-ε₁, ε₁[^d` with `ε₁` small, for (4.1). Here they are for any image, through translates of the
chart on small cubes.

* `IsNearChart g ψ`: `ψ` smooth with `|g_{μν} - m_{μν}| < 7/(32(d+1))` on its image; the smooth charts of `C0ConeSandwich` with `δ = coneDelta d` are of this kind (`Metric.IsNearMinkowskiChart.isNearChart`). `IsNearChart.exists_translate`: about each point a translate is an `IsNearMinkowskiChart`.
* `exists_isChartOrientation`: the time orientation of the domain by `∂/∂x₀`.
* **`sub_mem_conePlus_of_lt`**: `p ≪ q` in the domain gives `ψ(q) - ψ(p) ∈ C⁺_{5/8}`; `coord_lt`. The image need not be convex.
* **`exists_segment`**: a segment of the image with direction in `C⁺_{5/6}` is a smooth future timelike curve.

## SCOPE (disclosed)

* Charts of class C^∞ only; `C0ConeSandwich` has its cones for charts of class C^n, `n ≠ 0`, onto a cube. The proof of `exists_isChartOrientation` is the one of that file, which does not use the cube.
* The outer cone is for `≪`; for `≤` it is `IsNearChart.eq_or_sub_mem_conePlus_of_le` (`Lorentz/ChartTwoEnds/Cones.lean`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M} {d : ℕ} {ψ : OpenPartialHomeomorph M (CoordSpace d)}

private theorem inf_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

variable (g ψ) in
/-- **A smooth chart with `|g_{μν} - m_{μν}| < 7/(32(d+1))` on its image**, which is any open set; `Metric.IsNearMinkowskiChart` asks a cube centred at `0`. -/
structure IsNearChart : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) ∞ ψ ψ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ∞ ψ.symm ψ.target
  near : ∀ x ∈ ψ.target, ∀ μ ν, |g.components ψ x μ ν - minkowskiMatrix d μ ν| < coneDelta d

/-- The charts of `Lorentz.C0ConeSandwich`, onto a cube, when they are smooth and `δ = coneDelta d`; for a smaller `δ` use `Metric.IsNearMinkowskiChart.of_le` first. -/
theorem Metric.IsNearMinkowskiChart.isNearChart {ε : ℝ} (h : g.IsNearMinkowskiChart ∞ (coneDelta d) ε ψ) : IsNearChart g ψ :=
  ⟨h.contMDiffOn, h.contMDiffOn_symm, fun x hx ↦ h.near x (h.mem_target.1 hx)⟩

namespace IsNearChart

section Translate

variable (h : IsNearChart g ψ)
include h

/-- **At each point of the image, a translate of the chart is near-Minkowskian on a small cube** centred at that point. -/
theorem exists_translate {x₀ : CoordSpace d} (hx₀ : x₀ ∈ ψ.target) : ∃ (ρ : ℝ) (χ : OpenPartialHomeomorph M (CoordSpace d)), g.IsNearMinkowskiChart ∞ (coneDelta d) ρ χ ∧
    (∀ y ∈ coordBox d ρ, x₀ + y ∈ ψ.target ∧ χ.symm y = ψ.symm (x₀ + y) ∧ ∀ X, (chartVector (E := E) χ y X : E) = chartVector (E := E) ψ (x₀ + y) X) := by
  -- a cube about `x₀` in the image
  obtain ⟨ρ', hρ', hcube⟩ : ∃ ρ' > 0, ∀ y ∈ coordBox d ρ', x₀ + y ∈ ψ.target := by
    have h1 : Tendsto (fun y : CoordSpace d ↦ x₀ + y) (𝓝 0) (𝓝 x₀) := by simpa using (by fun_prop : Continuous fun y : CoordSpace d ↦ x₀ + y).tendsto 0
    have h2 : (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm ⁻¹' ((fun y : CoordSpace d ↦ x₀ + y) ⁻¹' ψ.target) ∈ 𝓝 (0 : Fin (d + 1) → ℝ) := by
      refine (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.continuousAt.preimage_mem_nhds ?_
      rw [map_zero]; exact h1 (ψ.open_target.mem_nhds hx₀)
    obtain ⟨r, hr, h3⟩ := Metric.mem_nhds_iff.1 h2
    refine ⟨r, hr, fun y hy ↦ ?_⟩
    have h4 : (EuclideanSpace.equiv (Fin (d + 1)) ℝ) y ∈ Metric.ball (0 : Fin (d + 1) → ℝ) r := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
      exact fun i ↦ by rw [Real.norm_eq_abs]; exact abs_lt.2 (hy i)
    simpa using h3 h4
  let ψ' := ψ.transHomeomorph (Homeomorph.subRight x₀)
  let χ : OpenPartialHomeomorph M (CoordSpace d) := (ψ'.symm.restrOpen (coordBox d ρ') (coordBox d ρ').isOpen).symm
  have hsymm : ∀ y, χ.symm y = ψ.symm (x₀ + y) := fun y ↦ congrArg ψ.symm (add_comm y x₀)
  have htar : χ.target = coordBox d ρ' := by
    change ψ'.target ∩ (coordBox d ρ' : Set _) = _
    refine inter_eq_right.2 fun y hy ↦ ?_
    have h1 := hcube y hy
    rw [add_comm x₀ y] at h1; exact h1
  have hsub : χ.source ⊆ ψ.source := fun q hq ↦ by
    have h1 : ψ.symm (x₀ + χ q) = q := (hsymm _).symm.trans (χ.left_inv hq)
    rw [← h1]; exact ψ.map_target (hcube _ (by have h2 := χ.map_source hq; rw [htar] at h2; exact h2))
  have hvec : ∀ y ∈ coordBox d ρ', ∀ X, (chartVector (E := E) χ y X : E) = chartVector (E := E) ψ (x₀ + y) X := fun y hy X ↦ by
    have h1 := ((h.contMDiffOn_symm.contMDiffAt (ψ.open_target.mem_nhds (hcube y hy))).mdifferentiableAt inf_ne_zero).hasMFDerivAt
    have h2 : HasFDerivAt (fun y : CoordSpace d ↦ x₀ + y) (ContinuousLinearMap.id ℝ _) y := (hasFDerivAt_id y).const_add x₀
    have h3 := h1.comp y h2.hasMFDerivAt
    have h4 : (ψ.symm ∘ fun y : CoordSpace d ↦ x₀ + y) = χ.symm := funext fun y ↦ (hsymm y).symm
    rw [h4] at h3
    exact congrArg (fun L : CoordSpace d →L[ℝ] E ↦ L X) h3.mfderiv
  refine ⟨ρ', χ, ⟨hρ', htar, ?_, ?_, fun y hy μ ν ↦ ?_⟩, fun y hy ↦ ⟨hcube y hy, hsymm y, hvec y hy⟩⟩
  · exact (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ ∞ fun z : CoordSpace d ↦ z - x₀)).comp_contMDiffOn (h.contMDiffOn.mono hsub)
  · rw [htar]
    refine (h.contMDiffOn_symm.comp (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ ∞ fun y : CoordSpace d ↦ x₀ + y)).contMDiffOn hcube).congr fun y _ ↦ hsymm y
  · have h1 : g.components χ y μ ν = g.components ψ (x₀ + y) μ ν := by
      have key : ∀ (p q : M) (a b a' b' : E), p = q → a = a' → b = b' → g.form p a b = g.form q a' b' := by rintro p _ a b _ _ rfl rfl rfl; rfl
      exact key _ _ _ _ _ _ (hsymm y) (hvec y hy _) (hvec y hy _)
    rw [h1]; exact h.near _ (hcube y hy) μ ν

end Translate

section Vectors

variable {τ : TimeOrientation g} (h : IsNearChart g ψ) {x X : CoordSpace d} (hx : x ∈ ψ.target)
include h hx

theorem isTimelike_stdVec : g.IsTimelike (chartVector (E := E) ψ x (stdVec 0)) := by
  obtain ⟨ρ, χ, h1, h2⟩ := h.exists_translate hx
  have h0 := zero_mem_coordBox (d := d) h1.pos
  obtain ⟨-, h3, h4⟩ := h2 0 h0
  have h5 : g.IsTimelike (chartVector (E := E) χ 0 (stdVec 0)) := h1.isTimelike_of_lt h0 (by simp; norm_num)
  have h6 := tangentBundle_mk_eq (E := E) (M := M) h3 (h4 (stdVec 0))
  rw [add_zero] at h6
  exact (congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ g.IsTimelike p.2) h6).mp h5

private theorem transfer (hτ : τ.IsFutureTimelike (chartVector (E := E) ψ x (stdVec 0))) :
    (X ∈ conePlus d (5 / 6) → τ.IsFutureTimelike (chartVector (E := E) ψ x X)) ∧ (τ.IsFutureCausal (chartVector (E := E) ψ x X) → X ∈ conePlus d (5 / 8)) := by
  obtain ⟨ρ, χ, h1, h2⟩ := h.exists_translate hx
  have h0 := zero_mem_coordBox (d := d) h1.pos
  obtain ⟨-, h3, h4⟩ := h2 0 h0
  have h6 : ∀ Y, (⟨χ.symm 0, chartVector (E := E) χ 0 Y⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨ψ.symm x, chartVector (E := E) ψ x Y⟩ := fun Y ↦ by
    have := tangentBundle_mk_eq (E := E) (M := M) h3 (h4 Y)
    rwa [add_zero] at this
  have hτ' : τ.IsFutureChart χ := TimeOrientation.isFutureChart_of_mem inf_ne_zero h1 h0 ((congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ τ.IsFutureTimelike p.2) (h6 _)).mpr hτ)
  exact ⟨fun hX ↦ (congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ τ.IsFutureTimelike p.2) (h6 X)).mp (TimeOrientation.isFutureTimelike_of_mem_conePlus h1 hτ' h0 hX),
    fun hX ↦ TimeOrientation.mem_conePlus_of_isFutureCausal h1 hτ' h0 ((congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ τ.IsFutureCausal p.2) (h6 X)).mpr hX)⟩

/-- The vectors of `C⁺_{5/6}` are future timelike. -/
theorem isFutureTimelike_of_mem_conePlus (hτ : τ.IsFutureTimelike (chartVector (E := E) ψ x (stdVec 0))) (hX : X ∈ conePlus d (5 / 6)) : τ.IsFutureTimelike (chartVector (E := E) ψ x X) :=
  (h.transfer hx hτ).1 hX

/-- The future causal vectors are in `C⁺_{5/8}`. -/
theorem mem_conePlus_of_isFutureCausal (hτ : τ.IsFutureTimelike (chartVector (E := E) ψ x (stdVec 0))) (hX : τ.IsFutureCausal (chartVector (E := E) ψ x X)) : X ∈ conePlus d (5 / 8) :=
  (h.transfer hx hτ).2 hX

end Vectors

/-! ### The domain of the chart as a spacetime -/

section Domain

variable (h : IsNearChart g ψ)
include h

/-- The chart on its domain, a manifold of its own. -/
theorem chartOn (p : chartDomain ψ) : IsNearChart (g.restrict (chartDomain ψ)) (Lorentz.chartOn ψ p) := by
  have hs : ∀ p : chartDomain ψ, ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ∞ (Lorentz.chartOn ψ p).symm ψ.target := fun p x hx ↦
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).1 ((h.contMDiffOn_symm x hx).congr (fun y hy ↦ chartOn_symm p hy) (chartOn_symm p hx))
  refine ⟨fun q _ ↦ ((h.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds q.2)).comp q (contMDiff_subtype_val q)).contMDiffWithinAt, by rw [chartOn_target]; exact hs p, fun x hx μ ν ↦ ?_⟩
  rw [chartOn_target] at hx
  have h1 : (g.restrict (chartDomain ψ)).components (Lorentz.chartOn ψ p) x μ ν = g.components ψ x μ ν := by
    change g.form ((Lorentz.chartOn ψ p).symm x).1 (chartVector (E := E) (Lorentz.chartOn ψ p) x (stdVec μ) : E) (chartVector (E := E) (Lorentz.chartOn ψ p) x (stdVec ν) : E) = _
    rw [chartVector_chartOn inf_ne_zero h.contMDiffOn_symm hs p hx, chartVector_chartOn inf_ne_zero h.contMDiffOn_symm hs p hx, chartOn_symm p hx]
    rfl
  rw [h1]; exact h.near x hx μ ν

/-- **The time orientation of the domain by `∂/∂x₀`.** -/
theorem exists_isChartOrientation : ∃ σ : TimeOrientation (g.restrict (chartDomain ψ)), TimeOrientation.IsChartOrientation ψ σ := by
  let Z : M → E := fun q ↦ chartVector (E := E) ψ (ψ q) (stdVec 0)
  have ht : ∀ q ∈ ψ.source, g.IsTimelike (x := q) (Z q) := fun q hq ↦
    (congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ g.IsTimelike p.2) (tangentBundle_mk_eq (E := E) (M := M) (ψ.left_inv hq) (rfl : Z q = Z q))).mp (h.isTimelike_stdVec (ψ.map_source hq))
  have hc : ContinuousOn (fun q ↦ (⟨q, Z q⟩ : TangentBundle 𝓘(ℝ, E) M)) ψ.source :=
    ((continuousOn_chartVector inf_ne_zero h.contMDiffOn_symm (stdVec 0)).comp ψ.continuousOn ψ.mapsTo).congr fun q hq ↦
      tangentBundle_mk_eq (E := E) (M := M) (ψ.left_inv hq).symm rfl
  let σ : TimeOrientation (g.restrict (chartDomain ψ)) :=
    { field := fun q ↦ Z q
      continuous_field := (contMDiff_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E).tangent)).1 fun q ↦
        (contMDiffAt_field_opens (W := chartDomain ψ) Z 0 q).2 <| by
          have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 0 (fun q ↦ (⟨q, Z q⟩ : TangentBundle 𝓘(ℝ, E) M)) ψ.source := contMDiffOn_zero_iff.2 hc
          exact h1.contMDiffAt (ψ.open_source.mem_nhds q.2)
      timelike := fun q ↦ ht q q.2 }
  exact ⟨σ, fun q ↦ σ.isFutureTimelike_field q⟩

variable {σ : TimeOrientation (g.restrict (chartDomain ψ))} (hσ : TimeOrientation.IsChartOrientation ψ σ)
include hσ

theorem isFutureChart_chartOn (p : chartDomain ψ) {x : CoordSpace d} (hx : x ∈ ψ.target) : σ.IsFutureTimelike (chartVector (E := E) (Lorentz.chartOn ψ p) x (stdVec 0)) := by
  have hs : ∀ p : chartDomain ψ, ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ∞ (Lorentz.chartOn ψ p).symm ψ.target := fun p ↦ by have := (h.chartOn p).contMDiffOn_symm; rwa [chartOn_target] at this
  have h1 := hσ ((Lorentz.chartOn ψ p).symm x)
  have h2 : ψ ((Lorentz.chartOn ψ p).symm x).1 = x := by rw [chartOn_symm p hx, ψ.right_inv hx]
  rw [h2, ← chartVector_chartOn inf_ne_zero h.contMDiffOn_symm hs p hx] at h1
  exact h1

/-- **The outer cone**: `p ≪ q` in the domain gives `ψ(q) - ψ(p) ∈ C⁺_{5/8}`. The image of the chart need not be convex. -/
theorem sub_mem_conePlus_of_lt {V : Opens (chartDomain ψ)} {p q : chartDomain ψ} (hpq : σ.causality.lt V p q) : ψ q - ψ p ∈ conePlus d (5 / 8) := by
  have key : ∀ {a b : chartDomain ψ}, σ.TimelikeStep V a b → ψ b - ψ a ∈ conePlus d (5 / 8) := by
    rintro a b ⟨γ, hγ⟩
    have h' := h.chartOn a
    obtain ⟨Y, hY⟩ := TimeOrientation.IsArc.exists_chart (P := fun v ↦ σ.IsFutureTimelike v) inf_ne_zero h'.contMDiffOn h'.contMDiffOn_symm
      (fun q _ ↦ by rw [mem_chartDomain, chartOn_source]; trivial) hγ
    have h1 := sub_mem_conePlus_of_hasDerivWithinAt (by norm_num) (fun t ht ↦ (hY t ht).1) fun t ht ↦
      h'.mem_conePlus_of_isFutureCausal (by rw [chartOn_target]; exact ψ.map_source (γ t).2) (h.isFutureChart_chartOn hσ a (ψ.map_source (γ t).2)) (hY t ht).2.isFutureCausal
    rw [hγ.source, hγ.target] at h1
    exact h1
  have hpq' : Relation.TransGen (σ.TimelikeStep V) p q := hpq
  clear hpq
  induction hpq' with
  | single h1 => exact key h1
  | tail _ h1 ih =>
    have := conePlus_add (by norm_num) (key h1) ih
    rwa [sub_add_sub_cancel] at this

theorem coord_lt {V : Opens (chartDomain ψ)} {p q : chartDomain ψ} (hpq : σ.causality.lt V p q) : ψ p 0 < ψ q 0 := by
  have h1 := (mem_conePlus (by norm_num)).1 (h.sub_mem_conePlus_of_lt hσ hpq)
  rw [PiLp.sub_apply] at h1
  have := (by positivity : (0 : ℝ) ≤ 5 / 8 * ‖ψ q - ψ p‖).trans_lt h1
  linarith

/-- **The inner cone**: a segment of the image with direction in `C⁺_{5/6}` is a smooth future timelike curve of the domain. -/
theorem exists_segment {x y : CoordSpace d} (hxy : y - x ∈ conePlus d (5 / 6)) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ ψ.target) :
    ∃ δ : ℝ → chartDomain ψ, σ.IsPiecewiseTimelike ∞ (Icc 0 1) δ ∧ ∀ t ∈ Icc (0 : ℝ) 1, (δ t).1 = ψ.symm (x + t • (y - x)) ∧ ψ (δ t) = x + t • (y - x) := by
  have hxt : x ∈ ψ.target := by simpa using hseg 0 (by simp)
  let p₀ : chartDomain ψ := ⟨ψ.symm x, ψ.map_target hxt⟩
  have h' := h.chartOn p₀
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ (Lorentz.chartOn ψ p₀).target := fun t ht ↦ by rw [chartOn_target]; exact hseg t ht
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ ↦ (Lorentz.chartOn ψ p₀).symm (x + t • (y - x))) (Icc 0 1) :=
    h'.contMDiffOn_symm.comp (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) hseg'
  have harc : TimeOrientation.IsArc (fun v ↦ σ.IsFutureTimelike v) ⊤ (fun t : ℝ ↦ (Lorentz.chartOn ψ p₀).symm (x + t • (y - x)))
      ((Lorentz.chartOn ψ p₀).symm (x + (0 : ℝ) • (y - x))) ((Lorentz.chartOn ψ p₀).symm (x + (1 : ℝ) • (y - x))) := by
    refine ⟨hsm.of_le (by simp), fun _ _ ↦ trivial, fun t ht ↦ ?_, rfl, rfl⟩
    have h1 := ((h'.contMDiffOn_symm.contMDiffAt ((Lorentz.chartOn ψ p₀).open_target.mem_nhds (hseg' t ht))).mdifferentiableAt inf_ne_zero)
    have h2 : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) t := by simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have h3 := velocity_comp (E := CoordSpace d) (E' := E) (γ := fun t : ℝ ↦ x + t • (y - x)) ht h1 h2.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    have h4 : (velocity (E := CoordSpace d) (fun t : ℝ ↦ x + t • (y - x)) t : CoordSpace d) = y - x := velocity_eq_of_hasDerivWithinAt ht h2.hasDerivWithinAt
    rw [h4] at h3
    exact (iff_of_eq (congrArg (fun v : E ↦ σ.IsFutureTimelike (x := (Lorentz.chartOn ψ p₀).symm (x + t • (y - x))) v) h3)).2
      (h'.isFutureTimelike_of_mem_conePlus (hseg' t ht) (h.isFutureChart_chartOn hσ p₀ (hseg t ht)) hxy)
  refine ⟨_, harc.isPiecewiseTimelike inf_ne_zero hsm, fun t ht ↦ ⟨chartOn_symm p₀ (hseg t ht), ?_⟩⟩
  rw [chartOn_symm p₀ (hseg t ht), ψ.right_inv (hseg t ht)]

end Domain

end IsNearChart

end Lorentz
