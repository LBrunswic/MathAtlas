import Lorentz.SphereHomotopy.Curves
import Lorentz.WarpedProduct
import Lorentz.ChartDiameter
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# The timelike curves of `g_B + r² γ`, by a clock

Programme target T-lor-warped-sphere-homotopy (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`), part 3. **No label is marked.**

* `isTimelikeSegment_warped_iff`, for every fibre `(F, h)`: `(β, σ)` is a future timelike segment of `g_B + r² h` iff `β'` is future timelike and `r² h(σ', σ') < -g_B(β', β')`.
* On the sphere, `σ` is read in the Euclidean space `V`: `isTimelikeSegment_sphere_iff`, with `|σ'|`, and `contMDiffOn_sphere_iff`.
* `norm_le_of_clocked`: the derivative of a curve clocked by `S` has norm `≤ |S'|`.
* **`exists_clock`**: for two future timelike curves `(β, σ₀)`, `(β, σ₁)` over `[a, b]` with the same projection `β` to `B`, a clock `S`, piecewise of class C^m (in the proof, a polynomial on each piece), such that `σ₀`
  and `σ₁` are clocked by `S` with room, and every curve `σ` of the sphere clocked by `S` gives a future timelike curve `(β, σ)`. On a piece `S'` is between `|σ_i'|` and `√(-g_B(β', β')) / r`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff Lorentz.WarpedProduct Polynomial

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace WarpedProduct

universe u u' v v' w

/-! ### Any fibre -/

section Fibre

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Type v} [TopologicalSpace B] [ChartedSpace E B]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : Type v'} [TopologicalSpace F] [ChartedSpace E' F]
  {m k : ℕ∞ω} {β : ℝ → B} {σ : ℝ → F} {a b t : ℝ}

theorem contMDiffOn_prod_iff {I : Set ℝ} : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E') m (fun t ↦ (β t, σ t)) I ↔
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) m β I ∧ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E') m σ I :=
  ⟨fun h ↦ ⟨contMDiff_fst.comp_contMDiffOn h, contMDiff_snd.comp_contMDiffOn h⟩, fun h ↦ contMDiffOn_prodMk h.1 h.2⟩

/-- The velocity of `(β, σ)`. -/
theorem velocityOn_prodMk (hm : m ≠ 0) (hab : a < b) (h : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E') m (fun t ↦ (β t, σ t)) (Icc a b)) (ht : t ∈ Icc a b) :
    (Metric.velocityOn (E := E × E') (fun t ↦ (β t, σ t)) (Icc a b) t : E × E') =
      ((Metric.velocityOn (E := E) β (Icc a b) t : E), (Metric.velocityOn (E := E') σ (Icc a b) t : E')) := by
  have h0 := (h t ht).mdifferentiableWithinAt hm
  have hu := uniqueDiffOn_Icc hab t ht
  have a1 := velocityOn_map (E := E × E') (E' := E) (ι := (Prod.fst : B × F → B)) (c := fun t ↦ (β t, σ t)) (hasMFDerivAt_fst _).mdifferentiableAt h0 hu
  have a2 := velocityOn_map (E := E × E') (E' := E') (ι := (Prod.snd : B × F → F)) (c := fun t ↦ (β t, σ t)) (hasMFDerivAt_snd _).mdifferentiableAt h0 hu
  exact Prod.ext (a1.trans (mfderiv_fst _ _)).symm (a2.trans (mfderiv_snd _ _)).symm

variable [IsManifold 𝓘(ℝ, E) 1 B] [IsManifold 𝓘(ℝ, E') 1 F] {g : Metric E B} {h : ContMDiffRiemannianMetric 𝓘(ℝ, E') k E' (fun x : F ↦ TangentSpace 𝓘(ℝ, E') x)}
  {r : B → ℝ} {hr : Continuous r} {hr0 : ∀ b, 0 < r b} {τ : TimeOrientation g}

/-- **The future timelike segments of `g_B + r² h`**, for every fibre `(F, h)`: `β'` is future timelike and `r² h(σ', σ') < -g_B(β', β')`. So `β` can be kept and `σ` replaced by any curve
of `F` with the same bound on its speed. -/
theorem isTimelikeSegment_warped_iff (hm : m ≠ 0) (hab : a < b) : (warpedTime h hr hr0 τ).IsTimelikeSegment m (fun t ↦ (β t, σ t)) a b ↔
    τ.IsTimelikeSegment m β a b ∧ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E') m σ (Icc a b) ∧ ∀ t ∈ Icc a b,
      r (β t) ^ 2 * formAt h.inner (σ t) (Metric.velocityOn (E := E') σ (Icc a b) t) (Metric.velocityOn (E := E') σ (Icc a b) t) <
        -g.form (β t) (Metric.velocityOn (E := E) β (Icc a b) t) (Metric.velocityOn (E := E) β (Icc a b) t) := by
  have key : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E') m (fun t ↦ (β t, σ t)) (Icc a b) → ∀ t ∈ Icc a b,
      ((warpedTime h hr hr0 τ).IsFutureTimelike (Metric.velocityOn (E := E × E') (fun t ↦ (β t, σ t)) (Icc a b) t) ↔
        τ.IsFutureTimelike (Metric.velocityOn (E := E) β (Icc a b) t) ∧
          r (β t) ^ 2 * formAt h.inner (σ t) (Metric.velocityOn (E := E') σ (Icc a b) t) (Metric.velocityOn (E := E') σ (Icc a b) t) <
            -g.form (β t) (Metric.velocityOn (E := E) β (Icc a b) t) (Metric.velocityOn (E := E) β (Icc a b) t)) := fun hc t ht ↦
    (iff_of_eq (congrArg (fun q : E × E' ↦ (warpedTime h hr hr0 τ).IsFutureTimelike (x := (β t, σ t)) q) (velocityOn_prodMk hm hab hc ht))).trans isFutureTimelike_iff
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := contMDiffOn_prod_iff.1 h1
    exact ⟨⟨h3.1, fun t ht ↦ ((key h1 t ht).1 (h2 t ht)).1⟩, h3.2, fun t ht ↦ ((key h1 t ht).1 (h2 t ht)).2⟩
  · rintro ⟨h1, h2, h3⟩
    have h4 := contMDiffOn_prod_iff.2 ⟨h1.1, h2⟩
    exact ⟨h4, fun t ht ↦ (key h4 t ht).2 ⟨h1.2 t ht, h3 t ht⟩⟩

end Fibre

/-! ### Curves of the sphere, read in the Euclidean space -/

section Sphere

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ} [Fact (finrank ℝ V = n + 1)] {m : ℕ∞ω}

/-- A map from the line to the sphere is of class C^m on `s` if and only if it is as a map to `V`. (`ContMDiff.codRestrict_sphere` of mathlib is the case of a whole manifold.) -/
theorem contMDiffOn_sphere_iff {σ : ℝ → Metric.sphere (0 : V) 1} {s : Set ℝ} :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) m σ s ↔ ContDiffOn ℝ m (fun t ↦ (σ t : V)) s := by
  refine ⟨fun h ↦ contMDiffOn_iff_contDiffOn.1 (contMDiff_coe_sphere.comp_contMDiffOn h), fun h ↦ ?_⟩
  rw [contMDiffOn_iff_target]
  refine ⟨continuousOn_iff_continuous_restrict.2 (continuous_induced_rng.2 (continuousOn_iff_continuous_restrict.1 h.continuousOn)), fun v ↦ ?_⟩
  let U : _ ≃ₗᵢ[ℝ] _ := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n (ne_zero_of_mem_unit_sphere (-v))).repr
  have h0 : ContDiffOn ℝ ω _ Set.univ := U.contDiff.contDiffOn
  have H₁ := (h0.comp_inter contDiffOn_stereoToFun).contMDiffOn
  have H₂ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V) m (fun t ↦ (σ t : V)) s := h.contMDiffOn
  convert! (H₁.of_le le_top).comp' H₂ using 1
  ext x
  have hfxv : (σ x : V) = -↑v ↔ inner ℝ (σ x : V) (-↑v) = (1 : ℝ) := by
    have hfx : ‖(σ x : V)‖ = 1 := by simp
    rw [inner_eq_one_iff_of_norm_eq_one hfx]
    exact norm_eq_of_mem_sphere (-v)
  simp [chartAt, ChartedSpace.chartAt, Subtype.ext_iff, hfxv, real_inner_comm]

/-- The round metric on the velocity of a curve is the square of the speed in `V`. -/
theorem roundMetric_velocityOn {σ : ℝ → Metric.sphere (0 : V) 1} {a b t : ℝ} (hm : m ≠ 0) (hab : a < b) (h : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) m σ (Icc a b)) (ht : t ∈ Icc a b) :
    formAt (roundMetric V n).inner (σ t) (Metric.velocityOn (E := EuclideanSpace ℝ (Fin n)) σ (Icc a b) t)
      (Metric.velocityOn (E := EuclideanSpace ℝ (Fin n)) σ (Icc a b) t) = ‖derivWithin (fun t ↦ (σ t : V)) (Icc a b) t‖ ^ 2 := by
  have h1 := velocityOn_map (E := EuclideanSpace ℝ (Fin n)) (E' := V) (ι := (Subtype.val : Metric.sphere (0 : V) 1 → V)) (c := σ)
    ((contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero _) ((h t ht).mdifferentiableWithinAt hm) (uniqueDiffOn_Icc hab t ht)
  rw [velocityOn_eq_derivWithin] at h1
  refine (roundMetric_inner (V := V) (n := n) (σ t) _ _).trans ?_
  rw [← real_inner_self_eq_norm_sq]
  exact congrArg (fun x : V ↦ inner ℝ x x) h1.symm

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Type v} [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) 1 B]
  {g : Metric E B} {r : B → ℝ} {hr : Continuous r} {hr0 : ∀ b, 0 < r b} {τ : TimeOrientation g} {β : ℝ → B} {σ σ₀ σ₁ : ℝ → Metric.sphere (0 : V) 1} {a b : ℝ}

/-- **The future timelike segments of `g_B + r² γ`**, `γ` the round metric, with the derivative in `V`. -/
theorem isTimelikeSegment_sphere_iff (hm : m ≠ 0) (hab : a < b) : (warpedTime (roundMetric V n) hr hr0 τ).IsTimelikeSegment m (fun t ↦ (β t, σ t)) a b ↔
    τ.IsTimelikeSegment m β a b ∧ ContDiffOn ℝ m (fun t ↦ (σ t : V)) (Icc a b) ∧ ∀ t ∈ Icc a b,
      r (β t) ^ 2 * ‖derivWithin (fun t ↦ (σ t : V)) (Icc a b) t‖ ^ 2 <
        -g.form (β t) (Metric.velocityOn (E := E) β (Icc a b) t) (Metric.velocityOn (E := E) β (Icc a b) t) := by
  rw [isTimelikeSegment_warped_iff hm hab, contMDiffOn_sphere_iff (n := n)]
  refine and_congr_right fun _ ↦ and_congr_right fun h2 ↦ forall₂_congr fun t ht ↦ ?_
  rw [roundMetric_velocityOn hm hab (contMDiffOn_sphere_iff.2 h2) ht]

/-! ### The clock -/

/-- A curve clocked by `S` near `t` has a derivative of norm at most `|S'(t)|`. -/
theorem norm_le_of_clocked {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → G} {S : ℝ → ℝ} {I : Set ℝ} {t s' : ℝ} {f' : G}
    (hf : HasDerivWithinAt f f' I t) (hS : HasDerivWithinAt S s' I t) (hI : UniqueDiffWithinAt ℝ I t) (h : ∀ u ∈ I, ‖f u - f t‖ ≤ |S u - S t|) : ‖f'‖ ≤ |s'| := by
  haveI : (𝓝[I \ {t}] t).NeBot := accPt_principal_iff_nhdsWithin.1 (uniqueDiffWithinAt_iff_accPt.1 hI)
  refine le_of_tendsto_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 hf).norm (hasDerivWithinAt_iff_tendsto_slope.1 hS).abs ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [slope_def_module, slope_def_module, norm_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h u hu.1) (abs_nonneg _)

theorem exists_antiderivative (p : ℝ[X]) : ∃ q : ℝ[X], q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', Polynomial.derivative_add⟩
  | monomial n c =>
    refine ⟨Polynomial.monomial (n + 1) (c / (n + 1)), ?_⟩
    rw [Polynomial.derivative_monomial]
    congr 1
    push_cast
    field_simp

variable (m V n hr hr0 τ β σ₀ σ₁) in
/-- What a clock `S` over `[x, y]` gives for the curves `(β, σ₀)` and `(β, σ₁)`. -/
structure IsClockFor (S : ℝ → ℝ) (C ε x y : ℝ) : Prop where
  pos : 0 < ε
  isClock : IsClock m x y C S
  room_zero : ∀ s ∈ Icc x y, ∀ t ∈ Icc x y, s ≤ t → ‖(σ₀ t : V) - σ₀ s‖ ≤ S t - S s - ε * (t - s)
  room_one : ∀ s ∈ Icc x y, ∀ t ∈ Icc x y, s ≤ t → ‖(σ₁ t : V) - σ₁ s‖ ≤ S t - S s - ε * (t - s)
  timelike : ∀ σ : ℝ → Metric.sphere (0 : V) 1, IsSphereCurve m S x y (fun t ↦ (σ t : V)) →
    (warpedTime (roundMetric V n) hr hr0 τ).IsPiecewiseTimelike m (Icc x y) fun t ↦ (β t, σ t)

/-- The clock of one piece. -/
theorem exists_clock_segment (hm : m ≠ 0) (hab : a < b) (h0 : (warpedTime (roundMetric V n) hr hr0 τ).IsTimelikeSegment m (fun t ↦ (β t, σ₀ t)) a b)
    (h1 : (warpedTime (roundMetric V n) hr hr0 τ).IsTimelikeSegment m (fun t ↦ (β t, σ₁ t)) a b) :
    ∃ S C ε, IsClockFor V n m hr hr0 τ β σ₀ σ₁ S C ε a b := by
  obtain ⟨hβ, hW0, hv0⟩ := (isTimelikeSegment_sphere_iff hm hab).1 h0
  obtain ⟨-, hW1, hv1⟩ := (isTimelikeSegment_sphere_iff hm hab).1 h1
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.2 hab.le⟩
  have hud := uniqueDiffOn_Icc hab
  -- the greatest speed `q` allowed to the spherical part
  set q : ℝ → ℝ := fun t ↦ g.speedOn β (Icc a b) t / r (β t) with hq
  have hqc : ContinuousOn q (Icc a b) :=
    (Metric.continuousOn_speedOn hm hab hβ.1).div (hr.comp_continuousOn hβ.1.continuousOn) fun t _ ↦ (hr0 _).ne'
  have hqlt : ∀ (x : ℝ) t, t ∈ Icc a b → 0 ≤ x → (x < q t ↔ r (β t) ^ 2 * x ^ 2 <
      -g.form (β t) (Metric.velocityOn (E := E) β (Icc a b) t) (Metric.velocityOn (E := E) β (Icc a b) t)) := fun x t _ hx ↦ by
    have h2 : g.speedOn β (Icc a b) t = √(-g.form (β t) (Metric.velocityOn (E := E) β (Icc a b) t) (Metric.velocityOn (E := E) β (Icc a b) t)) := rfl
    simp only [q]
    rw [lt_div_iff₀ (hr0 _), h2, Real.lt_sqrt (mul_nonneg hx (hr0 _).le), mul_pow, mul_comm (x ^ 2)]
  have hd : ∀ σ : ℝ → Metric.sphere (0 : V) 1, ContDiffOn ℝ m (fun t ↦ (σ t : V)) (Icc a b) → ContinuousOn (fun t ↦ ‖derivWithin (fun t ↦ (σ t : V)) (Icc a b) t‖) (Icc a b) :=
    fun σ hσ ↦ (hσ.continuousOn_derivWithin hud (ENat.one_le_iff_ne_zero_withTop.2 hm)).norm
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne (hqc.sub ((hd σ₀ hW0).sup (hd σ₁ hW1)))
  obtain ⟨t₁, -, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hqc
  set ε : ℝ := (q t₀ - max ‖derivWithin (fun t ↦ (σ₀ t : V)) (Icc a b) t₀‖ ‖derivWithin (fun t ↦ (σ₁ t : V)) (Icc a b) t₀‖) / 4 with hε
  have hε0 : 0 < ε := by
    have := max_lt ((hqlt _ t₀ ht₀ (norm_nonneg _)).2 (hv0 t₀ ht₀)) ((hqlt _ t₀ ht₀ (norm_nonneg _)).2 (hv1 t₀ ht₀))
    simp only [ε]; linarith
  have hgap : ∀ t ∈ Icc a b, max ‖derivWithin (fun t ↦ (σ₀ t : V)) (Icc a b) t‖ ‖derivWithin (fun t ↦ (σ₁ t : V)) (Icc a b) t‖ + 4 * ε ≤ q t := fun t ht ↦ by
    have := hmin ht
    simp only [mem_setOf_eq] at this
    simp only [ε]
    change q t₀ - max _ _ ≤ q t - max _ _ at this
    linarith
  -- the clock is a polynomial
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b (fun t ↦ q t - 2 * ε) (hqc.sub continuousOn_const) ε hε0
  obtain ⟨P, hP⟩ := exists_antiderivative p
  have hp1 : ∀ t ∈ Icc a b, q t - 3 * ε < p.eval t ∧ p.eval t < q t - ε := fun t ht ↦ by
    have := abs_lt.1 (hp t ht)
    constructor <;> linarith [this.1, this.2]
  have hPd : ∀ t, HasDerivAt (fun t ↦ P.eval t) (p.eval t) t := fun t ↦ hP ▸ P.hasDerivAt t
  have hle : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → P.eval t - P.eval s ≤ q t₁ * (t - s) := by
    refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc a b) P.continuous.continuousOn (fun t _ ↦ (hPd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hPd t).deriv]
    have h2 : q t ≤ q t₁ := hmax (interior_subset ht)
    linarith [(hp1 t (interior_subset ht)).2]
  have hroom : ∀ σ : ℝ → Metric.sphere (0 : V) 1, ContDiffOn ℝ m (fun t ↦ (σ t : V)) (Icc a b) →
      (∀ t ∈ Icc a b, ‖derivWithin (fun t ↦ (σ t : V)) (Icc a b) t‖ + 4 * ε ≤ q t) →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖(σ t : V) - σ s‖ ≤ P.eval t - P.eval s - ε * (t - s) := by
    intro σ hσ hgapσ s hs t ht hst
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun t ↦ (σ t : V) - σ s) (f' := fun t ↦ derivWithin (fun t ↦ (σ t : V)) (Icc a b) t)
      (B := fun t ↦ P.eval t - P.eval s - ε * (t - s)) (B' := fun t ↦ p.eval t - ε) ((hσ.continuousOn.mono hsub).sub continuousOn_const) (fun x hx ↦ ?_) (by simp)
      (Continuous.continuousOn (by fun_prop)) (fun x _ ↦ ?_) (fun x hx ↦ ?_) (right_mem_Icc.2 hst)
    · have hx' := hsub (Ico_subset_Icc_self hx)
      refine (((hσ.differentiableOn hm x hx').hasDerivWithinAt.sub_const _).mono_of_mem_nhdsWithin ?_)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hx.2.trans_le ht.2))] with y hy hy'
      exact ⟨hx'.1.trans hy, le_of_lt hy'⟩
    · have h2 := ((hPd x).sub_const (P.eval s)).sub (((hasDerivAt_id x).sub_const s).const_mul ε)
      rw [mul_one] at h2
      exact h2.hasDerivWithinAt
    · have hx' := hsub (Ico_subset_Icc_self hx)
      linarith [hgapσ x hx', (hp1 x hx').1]
  have hr0' := hroom σ₀ hW0 fun t ht ↦ (add_le_add_left (le_max_left _ _) _).trans (hgap t ht)
  refine ⟨fun t ↦ P.eval t, q t₁, ε, hε0, ⟨isPiecewiseContMDiff_Icc_of_contMDiffOn (contMDiffOn_iff_contDiffOn.2 ((by simpa only [Polynomial.coe_aeval_eq_eval] using P.contDiff_aeval (𝕜 := ℝ) m : ContDiff ℝ m fun t ↦ P.eval t).contDiffOn)), fun s hs t ht hst ↦ ?_, hle⟩, hr0',
    hroom σ₁ hW1 fun t ht ↦ (add_le_add_left (le_max_right _ _) _).trans (hgap t ht), fun σ hσ ↦ ?_⟩
  · have h2 := (norm_nonneg _).trans (hr0' s hs t ht hst.le)
    nlinarith
  · -- a curve clocked by `P` is slower than `q`
    have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V) m (fun t ↦ (σ t : V)) (Icc x y) →
        (warpedTime (roundMetric V n) hr hr0 τ).IsTimelikeSegment m (fun t ↦ (β t, σ t)) x y := by
      intro x hx y hy hxy hc
      have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
      have hc' := contMDiffOn_iff_contDiffOn.1 hc
      refine (isTimelikeSegment_sphere_iff hm hxy).2 ⟨hβ.mono hm hx.1 hxy hy.2, hc', fun t ht ↦ ?_⟩
      have h2 : (Metric.velocityOn (E := E) β (Icc x y) t : E) = Metric.velocityOn (E := E) β (Icc a b) t :=
        Metric.velocityOn_subset hsub ((hβ.1 t (hsub ht)).mdifferentiableWithinAt hm) (uniqueDiffOn_Icc hxy t ht)
      rw [h2]
      refine (hqlt _ t (hsub ht) (norm_nonneg _)).1 ?_
      have h3 := norm_le_of_clocked (hc'.differentiableOn hm t ht).hasDerivWithinAt (hPd t).hasDerivWithinAt (uniqueDiffOn_Icc hxy t ht) fun u hu ↦ by
        rcases le_total t u with h4 | h4
        · exact (hσ.le t (hsub ht) u (hsub hu) h4).trans (le_abs_self _)
        · rw [norm_sub_rev, abs_sub_comm]; exact (hσ.le u (hsub hu) t (hsub ht) h4).trans (le_abs_self _)
      have h4 := hp1 t (hsub ht)
      have h5 := hgap t (hsub ht)
      have h6 := (norm_nonneg _).trans (le_max_left ‖derivWithin (fun t ↦ (σ₀ t : V)) (Icc a b) t‖ ‖derivWithin (fun t ↦ (σ₁ t : V)) (Icc a b) t‖)
      rw [abs_of_pos (by linarith)] at h3
      linarith
    exact ⟨ordConnected_Icc, fun t ht s hs hst ↦ (hσ.piecewise.left t ht s hs hst).imp fun z h2 ↦ ⟨h2.1, key z ⟨hs.1.trans h2.1.1, h2.1.2.le.trans ht.2⟩ t ht h2.1.2 h2.2⟩,
      fun t ht s hs hst ↦ (hσ.piecewise.right t ht s hs hst).imp fun z h2 ↦ ⟨h2.1, key t ht z ⟨ht.1.trans h2.1.1.le, h2.1.2.trans hs.2⟩ h2.1.1 h2.2⟩⟩

/-- **A clock for two future timelike curves with the same projection to `B`.** -/
theorem exists_clock (hm : m ≠ 0) (hab : a < b) (h0 : (warpedTime (roundMetric V n) hr hr0 τ).IsPiecewiseTimelike m (Icc a b) fun t ↦ (β t, σ₀ t))
    (h1 : (warpedTime (roundMetric V n) hr hr0 τ).IsPiecewiseTimelike m (Icc a b) fun t ↦ (β t, σ₁ t)) :
    ∃ S C ε, IsClockFor V n m hr hr0 τ β σ₀ σ₁ S C ε a b := by
  refine interval_induction (Q := fun x y ↦ ∃ S C ε, IsClockFor V n m hr hr0 τ β σ₀ σ₁ S C ε x y) hab ?_ (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rintro x y z - hxy hyz - ⟨S, C, ε, hS⟩ ⟨T, D, δ, hT⟩
    set U : ℝ → ℝ := fun t ↦ if t ≤ y then S t else T t + (S y - T y) with hU
    have e1 : EqOn U S (Icc x y) := fun t ht ↦ if_pos ht.2
    have e2 : EqOn U (fun t ↦ T t + (S y - T y)) (Icc y z) := fun t ht ↦ by
      rcases ht.1.eq_or_lt with h | h
      · subst h; simp [U]
      · exact if_neg (not_le.2 h)
    have hy1 : y ∈ Icc x y := right_mem_Icc.2 hxy.le
    have hy2 : y ∈ Icc y z := left_mem_Icc.2 hyz.le
    -- to add the estimates over `[x, y]` and `[y, z]`
    have hsplit : ∀ R : ℝ → ℝ → Prop, (∀ s ∈ Icc x y, ∀ t ∈ Icc x y, s ≤ t → R s t) → (∀ s ∈ Icc y z, ∀ t ∈ Icc y z, s ≤ t → R s t) →
        (∀ s t, R s y → R y t → R s t) → ∀ s ∈ Icc x z, ∀ t ∈ Icc x z, s ≤ t → R s t := fun R k1 k2 k3 s hs t ht hst ↦ by
      rcases le_total t y with h | h
      · exact k1 s ⟨hs.1, hst.trans h⟩ t ⟨ht.1, h⟩ hst
      · rcases le_total y s with h' | h'
        · exact k2 s ⟨h', hs.2⟩ t ⟨h, ht.2⟩ hst
        · exact k3 s t (k1 s ⟨hs.1, h'⟩ y hy1 h') (k2 y hy2 t ⟨h, ht.2⟩ h)
    have hroom : ∀ σ : ℝ → Metric.sphere (0 : V) 1, (∀ s ∈ Icc x y, ∀ t ∈ Icc x y, s ≤ t → ‖(σ t : V) - σ s‖ ≤ S t - S s - ε * (t - s)) →
        (∀ s ∈ Icc y z, ∀ t ∈ Icc y z, s ≤ t → ‖(σ t : V) - σ s‖ ≤ T t - T s - δ * (t - s)) →
        ∀ s ∈ Icc x z, ∀ t ∈ Icc x z, s ≤ t → ‖(σ t : V) - σ s‖ ≤ U t - U s - min ε δ * (t - s) := fun σ k1 k2 ↦ by
      refine hsplit _ (fun s hs t ht hst ↦ ?_) (fun s hs t ht hst ↦ ?_) fun s t k3 k4 ↦ ?_
      · rw [e1 hs, e1 ht]
        have := mul_le_mul_of_nonneg_right (min_le_left ε δ) (sub_nonneg.2 hst)
        linarith [k1 s hs t ht hst]
      · rw [e2 hs, e2 ht]
        have := mul_le_mul_of_nonneg_right (min_le_right ε δ) (sub_nonneg.2 hst)
        dsimp only
        linarith [k2 s hs t ht hst]
      · have h5 := norm_add_le ((σ t : V) - σ y) (σ y - σ s)
        rw [sub_add_sub_cancel] at h5
        linarith
    have hroom0 := hroom σ₀ hS.room_zero hT.room_zero
    have hpos := lt_min hS.pos hT.pos
    refine ⟨U, max C D, min ε δ, hpos, ⟨?_, fun s hs t ht hst ↦ ?_, ?_⟩, hroom0, hroom σ₁ hS.room_one hT.room_one, fun σ hσ ↦ ?_⟩
    · refine (hS.isClock.piecewise.congr_of_ordConnected ordConnected_Icc e1).union ((?_ : IsPiecewiseContMDiff ℝ m (Icc y z) fun t ↦ T t + (S y - T y)).congr_of_ordConnected ordConnected_Icc e2) hxy.le hyz.le
      exact hT.isClock.piecewise.map_contMDiffOn (U := univ) (ψ := fun x : ℝ ↦ x + (S y - T y)) (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) (mapsTo_univ _ _)
    · have h2 := (norm_nonneg _).trans (hroom0 s hs t ht hst.le)
      nlinarith
    · refine hsplit _ (fun s hs t ht hst ↦ ?_) (fun s hs t ht hst ↦ ?_) fun s t k3 k4 ↦ by linarith
      · rw [e1 hs, e1 ht]
        have := mul_le_mul_of_nonneg_right (le_max_left C D) (sub_nonneg.2 hst)
        linarith [hS.isClock.le s hs t ht hst]
      · rw [e2 hs, e2 ht]
        have := mul_le_mul_of_nonneg_right (le_max_right C D) (sub_nonneg.2 hst)
        dsimp only
        linarith [hT.isClock.le s hs t ht hst]
    · have k1 := hS.timelike σ (by
        have k := hσ.mono (Icc_subset_Icc le_rfl hyz.le)
        exact ⟨⟨k.piecewise, fun s hs t ht hst ↦ by have := k.le s hs t ht hst; rwa [e1 hs, e1 ht] at this⟩, k.norm_eq⟩)
      have k2 := hT.timelike σ (by
        have k := hσ.mono (Icc_subset_Icc hxy.le le_rfl)
        exact ⟨⟨k.piecewise, fun s hs t ht hst ↦ by have := k.le s hs t ht hst; rw [e2 hs, e2 ht] at this; dsimp only at this; linarith⟩, k.norm_eq⟩)
      have := k1.union k2 (isGreatest_Icc hxy.le) (isLeast_Icc hyz.le)
      rwa [Icc_union_Icc_eq_Icc hxy.le hyz.le] at this
  · obtain ⟨x, hx, k0⟩ := h0.left t (Ioc_subset_Icc_self ht) a (left_mem_Icc.2 hab.le) ht.1
    obtain ⟨y, hy, k1⟩ := h1.left t (Ioc_subset_Icc_self ht) a (left_mem_Icc.2 hab.le) ht.1
    exact ⟨max x y, ⟨hx.1.trans (le_max_left _ _), max_lt hx.2 hy.2⟩, fun z hz ↦ exists_clock_segment hm hz.2 (k0.mono hm ((le_max_left _ _).trans hz.1) hz.2 le_rfl)
      (k1.mono hm ((le_max_right _ _).trans hz.1) hz.2 le_rfl)⟩
  · obtain ⟨x, hx, k0⟩ := h0.right t (Ico_subset_Icc_self ht) b (right_mem_Icc.2 hab.le) ht.2
    obtain ⟨y, hy, k1⟩ := h1.right t (Ico_subset_Icc_self ht) b (right_mem_Icc.2 hab.le) ht.2
    exact ⟨min x y, ⟨lt_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩, fun z hz ↦ exists_clock_segment hm hz.1 (k0.mono hm le_rfl hz.1 (hz.2.trans (min_le_left _ _)))
      (k1.mono hm le_rfl hz.1 (hz.2.trans (min_le_right _ _)))⟩

end Sphere

end WarpedProduct

end Lorentz
