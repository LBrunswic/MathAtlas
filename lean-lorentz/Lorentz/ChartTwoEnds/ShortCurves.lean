import Lorentz.ChartTwoEnds.Slices
import Lorentz.ChartDiameter.Isometry

/-!
# Short curves in the Cauchy slices near a past boundary point (Sbierski 2312.07443, § 4.2, (4.13))

Programme target T-loc-c0-chart-two-ends (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, `:1318–1384` of
`references/sbierski/text/sbierski2023c.txt`, read against the PDF (pages 17–18).

* **`IsPastBoundaryChart.TwoEnds.exists_short_curves`**: for `t` small the two curves of the set-up are joined in `{T = t}` by a smooth curve, space-like, of length at most `ε₁ (1 + √2) √(1 + δ)`, in the strip of (4.9).
* **`IsPastBoundaryChart.TwoEnds.exists_short_curves_off`**: (4.13), that is with « off `J⁻(r, N)` », if (4.10) holds.
* **`exists_chartTwoEnds`**: all of it, from an extension with a past boundary point.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

private theorem inf_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {l k : ℕ∞} {τ : TimeOrientation gN} {d : ℕ} {S : Set N} {δ ε₀ ε₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {ψ : OpenPartialHomeomorph M (CoordSpace d)} {p : M} {σ : TimeOrientation (gM.restrict (chartDomain ψ))} {T : N → ℝ}

/-- The bound `C` of (4.13), « depending only on δ, ε₁ »: `ε₁ (1 + √2) √(1 + δ)`. It is the printed one, `lengthBound_eq`. -/
def lengthBound (δ ε₁ : ℝ) : ℝ := ε₁ * (1 + √2) * √(1 + δ)

/-- `C = √(2ε₁²(1+δ) + 2√2 ε₁²(1+δ) + ε₁²(1+δ))` (`:1370`). -/
theorem lengthBound_eq (hε₁ : 0 ≤ ε₁) : lengthBound δ ε₁ = √(2 * ε₁ ^ 2 * (1 + δ) + 2 * √2 * ε₁ ^ 2 * (1 + δ) + ε₁ ^ 2 * (1 + δ)) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [show 2 * ε₁ ^ 2 * (1 + δ) + 2 * √2 * ε₁ ^ 2 * (1 + δ) + ε₁ ^ 2 * (1 + δ) = (ε₁ * (1 + √2)) ^ 2 * (1 + δ) by ring_nf; rw [h2]; ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rfl

/-- The differential of the inverse of a chart is injective. -/
theorem IsNearChart.eq_zero_of_chartVector_eq_zero (h : IsNearChart gM ψ) {x V : CoordSpace d} (hx : x ∈ ψ.target) (hV : (chartVector (E := E') ψ x V : E') = 0) : V = 0 := by
  have h1 := ((h.contMDiffOn_symm.contMDiffAt (ψ.open_target.mem_nhds hx)).mdifferentiableAt inf_ne_zero).hasMFDerivAt
  have h2 := ((h.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds (ψ.map_target hx))).mdifferentiableAt inf_ne_zero).hasMFDerivAt.comp x h1
  have h3 : (ψ ∘ ψ.symm) =ᶠ[𝓝 x] id := by filter_upwards [ψ.open_target.mem_nhds hx] with z hz using ψ.right_inv hz
  have h4 := (h2.congr_of_eventuallyEq h3.symm).mfderiv
  rw [mfderiv_id] at h4
  have h5 : V = mfderiv 𝓘(ℝ, E') 𝓘(ℝ, CoordSpace d) ψ (ψ.symm x) (chartVector (E := E') ψ x V) := congrArg (fun L : CoordSpace d →L[ℝ] CoordSpace d ↦ L V) h4
  have key : ∀ (L : E' →L[ℝ] CoordSpace d) (w : E'), w = 0 → L w = 0 := fun L w hw ↦ by rw [hw, map_zero]
  exact h5.trans (key _ _ hV)

namespace IsPastBoundaryChart

/-- **`|g̃_{μν}| ≤ 1 + δ`** (`:1355`), and what it gives for `g̃(V, V)`. -/
theorem abs_val_le (h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p) {x : CoordSpace d} (hx : x ∈ ψ.target) (V : CoordSpace d) :
    |gM.val (ψ.symm x) (chartVector ψ x V) (chartVector ψ x V)| ≤ (1 + δ) * (∑ μ, |V μ|) ^ 2 := by
  have h1 : ∀ μ ν, |gM.components ψ x μ ν| ≤ 1 + δ := fun μ ν ↦ by
    have h2 := h.near x hx μ ν
    have h3 : |minkowskiMatrix d μ ν| ≤ 1 := by
      by_cases e : μ = ν
      · subst e; refine Fin.cases ?_ (fun j ↦ ?_) μ <;> simp [minkowskiMatrix]
      · simp [minkowskiMatrix, Matrix.diagonal_apply_ne _ e]
    have h4 := abs_add_le (gM.components ψ x μ ν - minkowskiMatrix d μ ν) (minkowskiMatrix d μ ν)
    rw [sub_add_cancel] at h4; linarith
  rw [Metric.val_chartVector_self]
  calc _ ≤ ∑ μ, ∑ ν, |V μ * V ν * gM.components ψ x μ ν| := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ μ, ∑ ν, |V μ| * |V ν| * (1 + δ) := Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦ by
        rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (h1 μ ν) (by positivity)
    _ = _ := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ by ring

namespace TwoEnds

variable {h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p} {X : τ.IsExtensionOfClass gM l k ι} {i : Fin d} (e : h.TwoEnds σ X i)

/-- **(4.13), up to « off `J⁻(r, M)` »** (`:1318–1381`). For `t` small there is a smooth curve `c : [0, 1] → {T = t}` from a point of the first curve to a point of the second, both before `s`; it is in the strip of (4.9); its
velocity is space-like, and its length `∫₀¹ √g(ċ, ċ)` is at most `C = ε₁ (1 + √2) √(1 + δ)`, which does not depend on `t`. -/
theorem exists_short_curves (hδ : δ ≤ coneDelta d) (hσ : TimeOrientation.IsChartOrientation ψ σ) (hr : ∀ y ∈ spaceCube d ε₁, ‖y‖ ≤ 297 / 1000 * ε₀) (hT : τ.IsCauchyTime T) :
    ∃ t₁ > 0, ∀ t ∈ Ioo 0 t₁, ∃ c : ℝ → N, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c (Icc 0 1) ∧ (∀ v ∈ Icc (0 : ℝ) 1, T (c v) = t) ∧
      (∃ a ∈ Ioo (0 : ℝ) (1 / 2), c 0 = e.γ₁ a) ∧ (∃ a ∈ Ioo (0 : ℝ) (1 / 2), c 1 = e.γ₂ a) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∃ b ∈ Icc 0 e.β, ∃ u ∈ Ioo 0 (e.β / 10), ι (c v) = ψ.symm (over f i b u)) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, 0 < gN.val (c v) (Metric.velocityOn (E := E) c (Icc 0 1) v) (Metric.velocityOn (E := E) c (Icc 0 1) v) ∧
        √(gN.val (c v) (Metric.velocityOn (E := E) c (Icc 0 1) v) (Metric.velocityOn (E := E) c (Icc 0 1) v)) ≤ lengthBound δ ε₁) ∧
      ∫ v in (0 : ℝ)..1, √(gN.val (c v) (Metric.velocityOn (E := E) c (Icc 0 1) v) (Metric.velocityOn (E := E) c (Icc 0 1) v)) ≤ lengthBound δ ε₁ := by
  haveI := X.setting_source.smooth
  haveI := X.setting_source.t2
  haveI := X.setting_source.finiteDimensional
  haveI := X.setting_source.secondCountable
  haveI := X.setting.smooth
  haveI : LocallyCompactSpace N := by
    haveI : ProperSpace E := FiniteDimensional.proper ℝ E
    exact ChartedSpace.locallyCompactSpace E N
  obtain ⟨J, hJ⟩ := h.exists_inverse X hδ
  obtain ⟨t₁, ht₁, u, hu1, hu2, hu3, -, hu5⟩ := h.exists_slices hδ hσ X hr hT
  have hα := e.α_pos
  have hβ := e.β_pos
  have hα0 := e.α_lt₀
  have hα1 := e.α_lt₁
  have hβα := e.β_le
  have hε₀ := h.pos₀
  have hε₁ := h.pos₁
  -- the segment `[0, β] e_i` of the base
  let y : ℝ → EuclideanSpace ℝ (Fin d) := fun b ↦ EuclideanSpace.single i b
  have hy : ∀ b ∈ Icc 0 e.β, y b ∈ spaceCube d ε₁ := fun b hb j ↦ by
    by_cases hj : j = i
    · subst hj; simp only [y, PiLp.single_apply, if_true]; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · simp only [y, PiLp.single_apply, if_neg hj]; exact ⟨by linarith, hε₁⟩
  have hylin : ∀ b, y b = b • y 1 := fun b ↦ by ext j; by_cases hj : j = i <;> simp [y, hj]
  have hyc : ContDiff ℝ ∞ y := by rw [show y = fun b ↦ b • y 1 from funext hylin]; fun_prop
  have hyn : ∀ b, ‖y b‖ = |b| := fun b ↦ by simp [y]
  -- uniform convergence on the segment
  obtain ⟨t₂, ht₂, ht₂u⟩ : ∃ t₂ > 0, ∀ t ∈ Ioo 0 t₂, ∀ b ∈ Icc 0 e.β, |f (y b) - u t (y b)| < e.β / 10 := by
    have h1 := Metric.tendstoUniformlyOn_iff.1 (hu5 (y '' Icc 0 e.β) (by rintro _ ⟨b, hb, rfl⟩; exact hy b hb) (isCompact_Icc.image hyc.continuous)) (e.β / 10) (by positivity)
    obtain ⟨t₂, h2, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    exact ⟨t₂, h2, fun t ht b hb ↦ by have := h3 ht _ (mem_image_of_mem y hb); rwa [Real.dist_eq] at this⟩
  refine ⟨min (min t₁ t₂) (T e.s), lt_min (lt_min ht₁ ht₂) (hT.pos _), fun t ht ↦ ?_⟩
  have htT : t < T e.s := ht.2.trans_le (min_le_right _ _)
  have ht1 : t ∈ Ioo 0 t₁ := ⟨ht.1, ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have ht2 : t ∈ Ioo 0 t₂ := ⟨ht.1, ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have i2 : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
  -- a curve that ends at `s` meets the slice before `s`
  have hcross : ∀ γ : ℝ → N, τ.IsPiecewiseTimelike ∞ (Ioc 0 1) γ → (∀ x, ¬ IsPastEnd (Ioc 0 1) γ x) → γ (1 / 2) = e.s → ∃ a ∈ Ioo (0 : ℝ) (1 / 2), T (γ a) = t := fun γ hγ hγn hs ↦ by
    obtain ⟨a, ha, hat⟩ := hT.exists_eq hγ hγn i2 ht.1 (by rwa [hs])
    refine ⟨a, ⟨ha.1, not_le.1 fun h1 ↦ ?_⟩, hat⟩
    rcases h1.eq_or_lt with h1 | h1
    · rw [← h1, hs] at hat; exact htT.ne' hat
    · have := hT.isTemporal.lt_of_lt (hγ.lt_of_lt inf_ne_zero (W := ⊤) (fun _ _ ↦ trivial) i2 ha h1)
      rw [hs, hat] at this; exact htT.not_gt this
  obtain ⟨a₁, ha₁, hat₁⟩ := hcross _ e.timelike₁ e.noEnd₁ e.γ₁_half
  obtain ⟨a₂, ha₂, hat₂⟩ := hcross _ e.timelike₂ e.noEnd₂ e.γ₂_half
  have ha₁' : a₁ ∈ Ioc (0 : ℝ) 1 := ⟨ha₁.1, by linarith [ha₁.2]⟩
  have ha₂' : a₂ ∈ Ioc (0 : ℝ) 1 := ⟨ha₂.1, by linarith [ha₂.2]⟩
  -- `x₂`
  set b₂ := (1 - 2 * a₂) * e.β with hb₂
  have hb₂0 : 0 < b₂ := mul_pos (by linarith [ha₂.2]) hβ
  have hb₂β : b₂ ≤ e.β := by nlinarith [ha₂.1]
  have hvb : ∀ v ∈ Icc (0 : ℝ) 1, v * b₂ ∈ Icc 0 e.β := fun v hv ↦ ⟨mul_nonneg hv.1 hb₂0.le, by nlinarith [hv.1, hv.2]⟩
  let G : ℝ → CoordSpace d := fun b ↦ flowCLM d (u t (y b), y b)
  have hGm : ∀ b ∈ Icc 0 e.β, G b ∈ ψ.target ∧ f (spacePart d (G b)) < G b 0 := fun b hb ↦ by
    have h1 := (hu1 t ht1 _ (hy b hb)).1
    exact ⟨h.flowPoint_mem ⟨(h.mem_Ioo _ (hy b hb)).1.trans h1.1, h1.2⟩ (hy b hb), by change f (spacePart d (flowPoint (u t (y b)) (y b))) < _; rw [spacePart_flowPoint]; exact h1.1⟩
  have hGd : ∀ b ∈ Icc 0 e.β, ContDiffAt ℝ ∞ G b := fun b hb ↦
    (flowCLM d).contDiff.contDiffAt.comp b ((((hu2 t ht1).contDiffAt ((isOpen_spaceCube d ε₁).mem_nhds (hy b hb))).comp b hyc.contDiffAt).prodMk hyc.contDiffAt)
  have hTJ : ∀ b ∈ Icc 0 e.β, T (J (G b)) = t := fun b hb ↦
    ((hu1 t ht1 _ (hy b hb)).2 _ (hu1 t ht1 _ (hy b hb)).1 _ (hJ _ (hGm b hb).1 (hGm b hb).2).1).2 rfl
  have hcsm : ∀ v ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun v ↦ J (G (v * b₂))) v := fun v hv ↦
    (hJ _ (hGm _ (hvb v hv)).1 (hGm _ (hvb v hv)).2).2.1.comp v ((hGd _ (hvb v hv)).comp v (by fun_prop : ContDiff ℝ ∞ fun v : ℝ ↦ v * b₂).contDiffAt).contMDiffAt
  -- the velocity
  have hvel : ∀ v ∈ Icc (0 : ℝ) 1, 0 < gN.val (J (G (v * b₂))) (Metric.velocityOn (E := E) (fun v ↦ J (G (v * b₂))) (Icc 0 1) v) (Metric.velocityOn (E := E) (fun v ↦ J (G (v * b₂))) (Icc 0 1) v) ∧
      gN.val (J (G (v * b₂))) (Metric.velocityOn (E := E) (fun v ↦ J (G (v * b₂))) (Icc 0 1) v) (Metric.velocityOn (E := E) (fun v ↦ J (G (v * b₂))) (Icc 0 1) v) ≤ lengthBound δ ε₁ ^ 2 := fun v hv ↦ by
    have hb := hvb v hv
    obtain ⟨g1, g2⟩ := hGm _ hb
    obtain ⟨j1, j2, j3, -⟩ := hJ _ g1 g2
    have huI : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) v := uniqueDiffOn_Icc zero_lt_one v hv
    -- the velocity in the coordinates
    set w : ℝ := fderiv ℝ (u t) (y (v * b₂)) (y 1) with hw
    let V : CoordSpace d := b₂ • flowCLM d (w, y 1)
    have h1 : HasDerivAt y (y 1) (v * b₂) := by
      have := (hasDerivAt_id (v * b₂)).smul_const (y 1)
      rw [one_smul] at this
      exact this.congr_of_eventuallyEq (.of_forall hylin)
    have h2 : HasDerivAt G (flowCLM d (w, y 1)) (v * b₂) := by
      have h3 := (((hu2 t ht1).contDiffAt ((isOpen_spaceCube d ε₁).mem_nhds (hy _ hb))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (v * b₂) h1
      exact (flowCLM d).hasFDerivAt.comp_hasDerivAt (v * b₂) (h3.prodMk h1)
    have h4 : HasDerivAt (fun v ↦ G (v * b₂)) V v := by
      have h5 : HasDerivAt (fun v : ℝ ↦ v * b₂) b₂ v := by simpa using (hasDerivAt_id v).mul_const b₂
      exact h2.scomp v h5
    have h6 : (Metric.velocityOn (E := CoordSpace d) (fun v ↦ G (v * b₂)) (Icc 0 1) v : CoordSpace d) = V := (velocityOn_eq_derivWithin _ _ _).trans (h4.hasDerivWithinAt.derivWithin huI)
    have h7 : (Metric.velocityOn (E := E) (fun v ↦ J (G (v * b₂))) (Icc 0 1) v : E) = mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) J (G (v * b₂)) V := by
      have := velocityOn_map (c := fun v ↦ G (v * b₂)) (J := Icc 0 1) (t := v) (ι := J) (j2.mdifferentiableAt inf_ne_zero) h4.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt huI
      rw [h6] at this; exact this
    have h8 : gN.val (J (G (v * b₂))) (Metric.velocityOn (E := E) (fun v ↦ J (G (v * b₂))) (Icc 0 1) v) (Metric.velocityOn (E := E) (fun v ↦ J (G (v * b₂))) (Icc 0 1) v) =
        gM.val (ψ.symm (G (v * b₂))) (chartVector ψ (G (v * b₂)) V) (chartVector ψ (G (v * b₂)) V) := by
      have key : ∀ (a : M) (z z' : E'), a = ψ.symm (G (v * b₂)) → z = z' → gM.form a z z = gM.form (ψ.symm (G (v * b₂))) z' z' := by rintro _ _ _ rfl rfl; rfl
      rw [← X.isIsometricMap.val_mfderiv]
      refine key _ _ _ j1 ?_
      rw [← j3 V]
      exact congrArg (fun q : E ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (J (G (v * b₂))) q : E')) h7
    have hy1 : ‖y 1‖ = 1 := by rw [hyn, abs_one]
    have hy10 : y 1 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy1; exact zero_ne_one hy1
    constructor
    · -- `T` is constant along the curve
      by_contra hle
      refine hT.isTemporal.ne_zero (x := J (G (v * b₂))) (v := Metric.velocityOn (E := E) (fun v ↦ J (G (v * b₂))) (Icc 0 1) v) ⟨fun h0 ↦ ?_, not_lt.1 hle⟩ ?_
      · have h9 : (chartVector (E := E') ψ (G (v * b₂)) V : E') = 0 := by
          rw [← j3 V]
          have key : ∀ (L : E →L[ℝ] E') (q : E), q = 0 → L q = 0 := fun L q hq ↦ by rw [hq, map_zero]
          exact key _ _ (h7.symm.trans h0)
        have h10 := (h.isNearChart hδ).eq_zero_of_chartVector_eq_zero g1 h9
        have h11 := congrArg (spacePart d) ((smul_eq_zero.1 h10).resolve_left hb₂0.ne')
        rw [flowCLM_apply, spacePart_flowPoint, map_zero] at h11
        exact hy10 h11
      · have h9 := velocityOn_map (c := fun v ↦ J (G (v * b₂))) (J := Icc 0 1) (t := v) (ι := T) (hT.contMDiff.mdifferentiable inf_ne_zero _) ((hcsm v hv).mdifferentiableAt inf_ne_zero).mdifferentiableWithinAt huI
        refine h9.symm.trans ((Metric.velocityOn_congr (c := fun _ ↦ t) (fun v hv ↦ hTJ _ (hvb v hv)) hv).trans ?_)
        exact Metric.velocityOn_const _ _ _
    · rw [h8]
      refine (le_abs_self _).trans ((h.abs_val_le g1 V).trans ?_)
      have h9 : |w| < √2 := by simpa [hy1] using hu3 t ht1 _ (hy _ hb) _ hy10
      have h10 : ∑ μ, |V μ| = b₂ * (|w| + 1) := by
        have h12 : ∀ j : Fin d, |V j.succ| = b₂ * |y 1 j| := fun j ↦ by
          change |b₂ * y 1 j| = _; rw [abs_mul, abs_of_pos hb₂0]
        have h13 : |V 0| = b₂ * |w| := by change |b₂ * w| = _; rw [abs_mul, abs_of_pos hb₂0]
        rw [Fin.sum_univ_succ, h13, Finset.sum_congr rfl fun j _ ↦ h12 j, ← Finset.mul_sum, mul_add]
        congr 2
        rw [Finset.sum_eq_single i] <;> simp +contextual [y]
      have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (h.near _ g1 0 0).le
      have h11 : lengthBound δ ε₁ ^ 2 = (1 + δ) * (ε₁ * (√2 + 1)) ^ 2 := by
        unfold lengthBound; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [h10, h11]
      have : b₂ ≤ ε₁ := by linarith
      gcongr
  refine ⟨fun v ↦ J (G (v * b₂)), fun v hv ↦ (hcsm v hv).contMDiffWithinAt, fun v hv ↦ hTJ _ (hvb v hv), ⟨a₁, ha₁, X.isEmbedding.injective ?_⟩, ⟨a₂, ha₂, X.isEmbedding.injective ?_⟩, fun v hv ↦ ?_, fun v hv ↦ ⟨(hvel v hv).1, (Real.sqrt_le_left (by unfold lengthBound; positivity)).2 (hvel v hv).2⟩, ?_⟩
  · -- the first curve
    have i0 : (0 : ℝ) ∈ Icc 0 e.β := ⟨le_rfl, hβ.le⟩
    have hy0 : y 0 = 0 := by rw [hylin, zero_smul]
    have h1 := e.lift₁ a₁ ha₁'
    rw [e.curve₁, ← hy0] at h1
    have h2 := ((hu1 t ht1 _ (hy 0 i0)).2 (2 * e.α * a₁) ⟨by rw [hy0, h.zero]; have := ha₁.1; positivity, by nlinarith [ha₁.2]⟩ _ h1).1 hat₁
    rw [h1, h2]; beta_reduce; rw [zero_mul, (hJ _ (hGm 0 i0).1 (hGm 0 i0).2).1]; rfl
  · -- the second curve
    have h0 : b₂ ∈ Icc 0 e.β := ⟨hb₂0.le, hb₂β⟩
    have h1 := e.lift₂ a₂ ha₂'
    have hV : e.D₂.curve a₂ ∈ h.aboveGraph := e.inside₂ ▸ e.D₂.curve_mem a₂ ha₂'
    have hfβ : |f (y e.β)| < e.β / 10 := by simpa [abs_of_pos hβ] using e.abs_lt e.β hβ.ne' (abs_of_pos hβ).le
    obtain ⟨h5, h6⟩ := _root_.abs_lt.1 hfβ
    rw [e.curve₂] at h1 hV
    set x := f (EuclideanSpace.single i e.β) + a₂ * (2 * (e.α - f (EuclideanSpace.single i e.β))) with hx
    have hx1 : -ε₀ < x := by rw [hx]; change -ε₀ < f (y e.β) + a₂ * (2 * (e.α - f (y e.β))); nlinarith [ha₂.1, ha₂.2]
    have hx2 : x < ε₀ := by rw [hx]; change f (y e.β) + a₂ * (2 * (e.α - f (y e.β))) < ε₀; nlinarith [ha₂.1, ha₂.2]
    have h7 := hV.2
    rw [ψ.right_inv (h.flowPoint_mem ⟨hx1, hx2⟩ (hy _ h0)), spacePart_flowPoint, flowPoint_zero] at h7
    have h2 := ((hu1 t ht1 _ (hy _ h0)).2 x ⟨h7, hx2⟩ _ h1).1 hat₂
    rw [h1, h2]; beta_reduce; rw [one_mul, (hJ _ (hGm _ h0).1 (hGm _ h0).2).1]; rfl
  · have h1 := hvb v hv
    have h2 := (hu1 t ht1 _ (hy _ h1)).1
    refine ⟨_, h1, u t (y (v * b₂)) - f (y (v * b₂)), ⟨sub_pos.2 h2.1, by have := (_root_.abs_lt.1 (ht₂u t ht2 _ h1)).1; linarith⟩, ?_⟩
    rw [(hJ _ (hGm _ h1).1 (hGm _ h1).2).1, over, add_sub_cancel]; rfl
  · have hC : 0 ≤ lengthBound δ ε₁ := by unfold lengthBound; positivity
    refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const (C := lengthBound δ ε₁) fun v hv ↦ ?_).trans (by rw [sub_zero, abs_one, mul_one]))
    rw [uIoc_of_le zero_le_one] at hv
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left hC]
    exact (hvel v (Ioc_subset_Icc_self hv)).2

/-- **(4.13)** (`:1318–1322`), if (4.10) holds, in the form of `Causal.image_Jminus_inter_subset_of_pastBoundaryChartData` (see `TwoEnds.image_Jminus_inter_subset`): the curves of `exists_short_curves` are off `J⁻(r, N)`. With
the first part of (4.9), `TwoEnds.notMem_Jminus`, it contradicts (4.11). -/
theorem exists_short_curves_off (hδ : δ ≤ coneDelta d) (hσ : TimeOrientation.IsChartOrientation ψ σ) (hr : ∀ y ∈ spaceCube d ε₁, ‖y‖ ≤ 297 / 1000 * ε₀) (hT : τ.IsCauchyTime T)
    (hre : ι '' τ.causality.Jminus ⊤ {e.r} ∩ ι '' τ.causality.Jminus (Causal.preimageOpens X.isOpenEmbedding.continuous h.aboveGraph) {e.s} ∩
      σ.ambientCausality.Jplus (chartDomain ψ) {ψ.symm (flowPoint (-e.α) (0 : EuclideanSpace ℝ (Fin d)))} ⊆
        ι '' τ.causality.Jminus (Causal.preimageOpens X.isOpenEmbedding.continuous h.aboveGraph) {e.r}) :
    ∃ t₁ > 0, ∀ t ∈ Ioo 0 t₁, ∃ c : ℝ → N, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c (Icc 0 1) ∧ (∀ v ∈ Icc (0 : ℝ) 1, T (c v) = t ∧ c v ∉ τ.causality.Jminus ⊤ {e.r}) ∧
      (∃ a ∈ Ioo (0 : ℝ) (1 / 2), c 0 = e.γ₁ a) ∧ (∃ a ∈ Ioo (0 : ℝ) (1 / 2), c 1 = e.γ₂ a) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, 0 < gN.val (c v) (Metric.velocityOn (E := E) c (Icc 0 1) v) (Metric.velocityOn (E := E) c (Icc 0 1) v) ∧
        √(gN.val (c v) (Metric.velocityOn (E := E) c (Icc 0 1) v) (Metric.velocityOn (E := E) c (Icc 0 1) v)) ≤ lengthBound δ ε₁) ∧
      ∫ v in (0 : ℝ)..1, √(gN.val (c v) (Metric.velocityOn (E := E) c (Icc 0 1) v) (Metric.velocityOn (E := E) c (Icc 0 1) v)) ≤ lengthBound δ ε₁ := by
  haveI := X.setting.smooth
  obtain ⟨t₁, ht₁, H⟩ := e.exists_short_curves hδ hσ hr hT
  refine ⟨t₁, ht₁, fun t ht ↦ ?_⟩
  obtain ⟨c, h1, h2, h3, h4, h5, h6, h7⟩ := H t ht
  refine ⟨c, h1, fun v hv ↦ ⟨h2 v hv, ?_⟩, h3, h4, h6, h7⟩
  obtain ⟨b, hb, u, hu, he⟩ := h5 v hv
  exact (e.notMem_Jminus hδ hσ hre).2 b hb u hu _ he

end TwoEnds

end IsPastBoundaryChart

/-- **Steps 1 and 3 of the proof of Theorem 1.6, for any spacetime with a Cauchy time function and any extension with a past boundary point**, `d ≥ 2`: in every neighbourhood `O` of the point there is the chart of Proposition 2.5,
with a base as small as (4.4) asks, and in it the set-up `TwoEnds`. The slices and the short curves are then given by `IsPastBoundaryChart.exists_slices` and `IsPastBoundaryChart.TwoEnds.exists_short_curves`, for
every Cauchy time function `T`; `S` is any set met once, for instance a level of `T`. -/
theorem exists_chartTwoEnds (X : τ.IsExtensionOfClass gM l k ι) (hd : finrank ℝ E' = d + 1) (hd2 : 2 ≤ d) (hS : Preperfect S) (hSm : τ.IsMetOnce ∞ S) {q : M} (hq : q ∈ τ.pastBoundary gM ι)
    (hδ : 0 < δ) (hδ' : δ ≤ coneDelta d) {O : Set M} (hO : O ∈ 𝓝 q) (i : Fin d) :
    ∃ (p : M) (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε₀ ε₁ : ℝ) (ψ : OpenPartialHomeomorph M (CoordSpace d)) (h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p) (σ : TimeOrientation (gM.restrict (chartDomain ψ))),
      ψ.source ⊆ O ∧ TimeOrientation.IsChartOrientation ψ σ ∧ (∀ y ∈ spaceCube d ε₁, ‖y‖ ≤ 297 / 1000 * ε₀) ∧ Nonempty (h.TwoEnds σ X i) := by
  haveI := X.setting.smooth
  haveI := X.setting.t2
  obtain ⟨p, -, f, hf, hi, ε₀, hε₀, r, hr, H⟩ := exists_isPastBoundaryChart_differentiableAt X hd hd2 hS hSm hq hδ hO i
  obtain ⟨r', hr', -, hcube⟩ := exists_spaceCube_norm_lt d (by positivity : 0 < 297 / 1000 * ε₀)
  obtain ⟨ψ, h, hψO⟩ := H (min r r') ⟨lt_min hr hr', min_le_left _ _⟩
  have hrn : ∀ y ∈ spaceCube d (min r r'), ‖y‖ ≤ 297 / 1000 * ε₀ := fun y hy ↦
    (hcube y fun i ↦ ⟨by linarith [(hy i).1, min_le_right r r'], by linarith [(hy i).2, min_le_right r r']⟩).le
  obtain ⟨σ, hσ⟩ := (h.isNearChart hδ').exists_isChartOrientation
  exact ⟨p, f, ε₀, _, ψ, h, σ, hψO, hσ, hrn, h.exists_twoEnds hδ' hσ X hrn hf hi⟩

end Lorentz
