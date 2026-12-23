import Lorentz.Schwarzschild.Coordinates
import Lorentz.ChartDiameter

/-!
# Timelike curves of the Schwarzschild regions in the coordinates `(t, r, θ)`, and those of fixed angle

Programme target T-loc-schw-regions (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601, § 4.1 (`InexSchwarzschild2.tex`). **No label is marked**: § 4.1 has no
ledger row.

* **`ext_isTimelikeSegment_iff`, `int_isTimelikeSegment_iff`**: a curve `(t(s), r(s), θ(s))` of class C^n over `[a, b]` is a future timelike segment if and only if its
  derivatives satisfy the printed inequality. With
  `TimeOrientation.isPiecewiseTimelike_of_segments` it makes the curves of the paper out of their coordinates.
* **Curves of fixed angle `θ`**: those of the plane `(t, r)` (`ext_isFutureDirectedCurve_slice_iff`, `int_isFutureDirectedCurve_slice_iff`).
* **`ext_lt_slice_iff`**: `(t₀, r₀, θ) ≪ (t₁, r₁, θ)` in `M_ext` iff `|r^*(r₁) - r^*(r₀)| < t₁ - t₀`, that is, iff `v^*` increases and `u^*` decreases (`ext_lt_slice_iff_null`).
* **`int_lt_slice_iff`**: in `M_int`, iff `|t₁ - t₀| < r^*_int(r₁) - r^*_int(r₀)`, that is, iff `v^*_int` and `u^*_int` increase. `int_lt_radial_iff`: the lines of `-∂_r`.

## SCOPE (disclosed)

* The equivalences are for `≪` in the whole region. For `≤` only one direction is in `ext_abs_le_of_le`, `int_abs_le_of_le` (`Coordinates`); the null curves of a slice are not here.
* No sufficient condition for `≪` between points of different angles; at one radius of `M_ext` there is one, `ext_exists_lt_sphere` (`Joining`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Relation
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

/-- A curve that is a timelike segment on every `[r, t] ⊆ I` is a piecewise timelike curve over the interval `I`. -/
theorem TimeOrientation.isPiecewiseTimelike_of_segments {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M} {τ : TimeOrientation g} {n : ℕ∞ω} {I : Set ℝ} {c : ℝ → M} (hI : I.OrdConnected)
    (h : ∀ r ∈ I, ∀ t ∈ I, r < t → τ.IsTimelikeSegment n c r t) : τ.IsPiecewiseTimelike n I c :=
  ⟨hI, fun t ht r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, h r hr t ht hrt⟩, fun t ht r hr hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, h t ht r hr hrt⟩⟩

namespace Schwarzschild

variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] {n : ℕ∞ω} {a b : ℝ}

section Components

variable {W : Opens (ℝ × ℝ)} {c : ℝ → W × Sph d}

omit hm in
/-- A curve of `W × S^{d-1}` is of class C^n if and only if its coordinates `t`, `r` and its component on the sphere are. -/
theorem contMDiffOn_curve_iff {J : Set ℝ} : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Model d) n c J ↔
    ContDiffOn ℝ n (fun s ↦ (c s).1.1.1) J ∧ ContDiffOn ℝ n (fun s ↦ (c s).1.1.2) J ∧ ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (d - 1)) n (fun s ↦ (c s).2) J := by
  constructor
  · intro h
    have h1 := contMDiffOn_iff_contDiffOn.1 (contMDiffOn_curve_opens_iff.2 (WarpedProduct.contMDiff_fst.comp_contMDiffOn h))
    exact ⟨contDiff_fst.comp_contDiffOn h1, contDiff_snd.comp_contDiffOn h1, WarpedProduct.contMDiff_snd.comp_contMDiffOn h⟩
  · rintro ⟨h1, h2, h3⟩
    exact WarpedProduct.contMDiffOn_prodMk (f := fun s ↦ (c s).1) (contMDiffOn_curve_opens_iff.1 (contMDiffOn_iff_contDiffOn.2 (h1.prodMk h2))) h3

omit hm in
/-- The velocity of a curve, by its components. -/
theorem velocityOn_curve {J : Set ℝ} {s : ℝ} (h : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model d) c J s) (hJ : UniqueDiffWithinAt ℝ J s) :
    (Metric.velocityOn (E := Model d) c J s : Model d) = ((derivWithin (fun s ↦ (c s).1.1.1) J s, derivWithin (fun s ↦ (c s).1.1.2) J s),
      (Metric.velocityOn (E := EuclideanSpace ℝ (Fin (d - 1))) (fun s ↦ (c s).2) J s : EuclideanSpace ℝ (Fin (d - 1)))) := by
  have f1 := (WarpedProduct.hasMFDerivAt_fst (E := ℝ × ℝ) (E' := EuclideanSpace ℝ (Fin (d - 1))) (c s)).mdifferentiableAt
  have f2 := (WarpedProduct.hasMFDerivAt_snd (E := ℝ × ℝ) (E' := EuclideanSpace ℝ (Fin (d - 1))) (c s)).mdifferentiableAt
  have a1 := (velocityOn_map (E := Model d) (E' := ℝ × ℝ) (ι := (Prod.fst : W × Sph d → W)) f1 h hJ).trans (WarpedProduct.mfderiv_fst _ _)
  have a2 := (velocityOn_map (E := Model d) (E' := EuclideanSpace ℝ (Fin (d - 1))) (ι := (Prod.snd : W × Sph d → Sph d)) f2 h hJ).trans (WarpedProduct.mfderiv_snd _ _)
  have h1 : DifferentiableWithinAt ℝ (fun s ↦ (c s).1.1) J s :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.1 (mdifferentiableWithinAt_curve_opens_iff.2 (f1.comp_mdifferentiableWithinAt s h))
  have a3 := (Metric.velocityOn_opens (E := ℝ × ℝ) (c := fun s ↦ (c s).1) (J := J) (t := s)).symm.trans (velocityOn_eq_derivWithin (fun s ↦ (c s).1.1) J s)
  have h2 := h1.hasDerivWithinAt
  have a4 : derivWithin (fun s ↦ (c s).1.1) J s = (derivWithin (fun s ↦ (c s).1.1.1) J s, derivWithin (fun s ↦ (c s).1.1.2) J s) :=
    Prod.ext ((hasFDerivAt_fst.comp_hasDerivWithinAt s h2).derivWithin hJ).symm ((hasFDerivAt_snd.comp_hasDerivWithinAt s h2).derivWithin hJ).symm
  exact Prod.ext (a1.symm.trans (a3.trans a4)) a2.symm

end Components

/-- **The future timelike segments of `M_ext`, by their coordinates**: `t′ > 0` and `D⁻¹ r′² + r² |θ′|² < D t′²`. -/
theorem ext_isTimelikeSegment_iff (hn : n ≠ 0) (hab : a < b) {c : ℝ → Exterior d m} : (extTime d m).IsTimelikeSegment n c a b ↔
    (ContDiffOn ℝ n (fun s ↦ (c s).1.1.1) (Icc a b) ∧ ContDiffOn ℝ n (fun s ↦ (c s).1.1.2) (Icc a b) ∧ ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (d - 1)) n (fun s ↦ (c s).2) (Icc a b)) ∧
      ∀ s ∈ Icc a b, 0 < derivWithin (fun s ↦ (c s).1.1.1) (Icc a b) s ∧
        (D d m (c s).1.1.2)⁻¹ * derivWithin (fun s ↦ (c s).1.1.2) (Icc a b) s ^ 2 +
          (c s).1.1.2 ^ 2 * sphForm d (c s).2 (Metric.velocityOn (E := EuclideanSpace ℝ (Fin (d - 1))) (fun s ↦ (c s).2) (Icc a b) s)
            (Metric.velocityOn (E := EuclideanSpace ℝ (Fin (d - 1))) (fun s ↦ (c s).2) (Icc a b) s) <
          D d m (c s).1.1.2 * derivWithin (fun s ↦ (c s).1.1.1) (Icc a b) s ^ 2 := by
  rw [TimeOrientation.IsTimelikeSegment, ← contMDiffOn_curve_iff]
  refine and_congr_right fun h ↦ forall₂_congr fun s hs ↦ ?_
  have h1 := velocityOn_curve ((h s hs).mdifferentiableWithinAt hn) (uniqueDiffOn_Icc hab s hs)
  exact (iff_of_eq (congrArg (fun v : Model d ↦ (extTime d m).IsFutureTimelike (x := c s) v) h1)).trans extTime_isFutureTimelike_iff

/-- **The future timelike segments of `M_int`, by their coordinates**: `r′ < 0` and `|D| t′² + r² |θ′|² < |D|⁻¹ r′²`. -/
theorem int_isTimelikeSegment_iff (hn : n ≠ 0) (hab : a < b) {c : ℝ → Interior d m} : (intTime d m).IsTimelikeSegment n c a b ↔
    (ContDiffOn ℝ n (fun s ↦ (c s).1.1.1) (Icc a b) ∧ ContDiffOn ℝ n (fun s ↦ (c s).1.1.2) (Icc a b) ∧ ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (d - 1)) n (fun s ↦ (c s).2) (Icc a b)) ∧
      ∀ s ∈ Icc a b, derivWithin (fun s ↦ (c s).1.1.2) (Icc a b) s < 0 ∧
        -D d m (c s).1.1.2 * derivWithin (fun s ↦ (c s).1.1.1) (Icc a b) s ^ 2 +
          (c s).1.1.2 ^ 2 * sphForm d (c s).2 (Metric.velocityOn (E := EuclideanSpace ℝ (Fin (d - 1))) (fun s ↦ (c s).2) (Icc a b) s)
            (Metric.velocityOn (E := EuclideanSpace ℝ (Fin (d - 1))) (fun s ↦ (c s).2) (Icc a b) s) <
          -(D d m (c s).1.1.2)⁻¹ * derivWithin (fun s ↦ (c s).1.1.2) (Icc a b) s ^ 2 := by
  rw [TimeOrientation.IsTimelikeSegment, ← contMDiffOn_curve_iff]
  refine and_congr_right fun h ↦ forall₂_congr fun s hs ↦ ?_
  have h1 := velocityOn_curve ((h s hs).mdifferentiableWithinAt hn) (uniqueDiffOn_Icc hab s hs)
  exact (iff_of_eq (congrArg (fun v : Model d ↦ (intTime d m).IsFutureTimelike (x := c s) v) h1)).trans intTime_isFutureTimelike_iff

/-! ### Curves of fixed angle -/

variable {I : Set ℝ} (θ : Sph d)

/-- **The timelike curves of `M_ext` in the slice of angle `θ` are those of the plane `(t, r)`**. -/
theorem ext_isFutureDirectedCurve_slice_iff (hn : n ≠ 0) {γ : ℝ → extPlane d m} :
    (extTime d m).IsFutureDirectedCurve n I (fun s ↦ (γ s, θ)) ↔ (extPlaneTime d m).IsFutureDirectedCurve n I γ :=
  WarpedProduct.isFutureDirectedCurve_slice_iff θ hn

theorem int_isFutureDirectedCurve_slice_iff (hn : n ≠ 0) {γ : ℝ → intPlane d m} :
    (intTime d m).IsFutureDirectedCurve n I (fun s ↦ (γ s, θ)) ↔ (intPlaneTime d m).IsFutureDirectedCurve n I γ :=
  WarpedProduct.isFutureDirectedCurve_slice_iff θ hn

/-- A C¹ curve of the plane on `[0, 1]` with future timelike velocities gives `≪`. -/
private theorem plane_lt {W : Opens (ℝ × ℝ)} {g : Metric (ℝ × ℝ) W} {τ : TimeOrientation g} {α ρ α' ρ' : ℝ → ℝ} (h1 : ContDiffOn ℝ 1 (fun s ↦ (α s, ρ s)) (Icc 0 1))
    (hα : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt α (α' s) s) (hρ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ρ (ρ' s) s) (hW : ∀ s ∈ Icc (0 : ℝ) 1, (α s, ρ s) ∈ W)
    (h : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), τ.IsFutureTimelike (x := ⟨(α s, ρ s), hW s hs⟩) ((α' s, ρ' s) : ℝ × ℝ)) {x y : W} (hx : (α 0, ρ 0) = x.1) (hy : (α 1, ρ 1) = y.1) :
    τ.causality.lt ⊤ x y := by
  classical
  let γ : ℝ → W := fun s ↦ if hs : (α s, ρ s) ∈ W then ⟨(α s, ρ s), hs⟩ else x
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).1 = (α s, ρ s) := fun s hs ↦ by simp [γ, hW s hs]
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 γ (Icc 0 1) := contMDiffOn_opens_iff.2 ((contMDiffOn_iff_contDiffOn.2 h1).congr hγ)
  refine TransGen.single ⟨γ, hc, fun _ _ ↦ trivial, fun s hs ↦ ?_, Subtype.ext ((hγ 0 (by simp)).trans hx), Subtype.ext ((hγ 1 (by simp)).trans hy)⟩
  have h2 : (velocity (E := ℝ × ℝ) γ s : ℝ × ℝ) = (α' s, ρ' s) := by
    rw [← velocity_opens hc hs]
    unfold velocity
    rw [mfderivWithin_eq_fderivWithin]
    exact (((hα s hs).prodMk (hρ s hs)).hasDerivWithinAt.congr hγ (hγ s hs)).derivWithin (uniqueDiffOn_Icc_zero_one s hs)
  have h3 : γ s = ⟨(α s, ρ s), hW s hs⟩ := Subtype.ext (hγ s hs)
  have h4 := h s hs
  rw [← h2] at h4
  exact (congrArg (fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) W ↦ τ.IsFutureTimelike p.2) (tangentBundle_mk_eq (E := ℝ × ℝ) h3 rfl)).mpr h4

/-- **`≪` between two points of `M_ext` of the same angle**: `(t₀, r₀, θ) ≪ (t₁, r₁, θ)` if and only if `|r^*(r₁) - r^*(r₀)| < t₁ - t₀`. The curve is in the slice of angle `θ`. -/
theorem ext_lt_slice_iff {c : ℝ} (hc : 0 ≤ c) {p q : extPlane d m} :
    (extTime d m).causality.lt ⊤ (p, θ) (q, θ) ↔ |rStar d m c q.1.2 - rStar d m c p.1.2| < q.1.1 - p.1.1 := by
  refine ⟨fun h ↦ ext_abs_lt_of_lt hc h, fun h ↦ WarpedProduct.lt_slice (V := ⊤) (U := ⊤) θ (fun _ _ ↦ trivial) ?_⟩
  obtain ⟨σ, hσ1, hσ2⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ 0 ≤ σ * (q.1.2 - p.1.2) := by
    rcases le_total p.1.2 q.1.2 with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  set ε := (q.1.1 - p.1.1) - σ * (rStar d m c q.1.2 - rStar d m c p.1.2) with hε
  have hε0 : 0 < ε := by
    have h1 : σ = 1 ∨ σ = -1 := mul_self_eq_one_iff.1 hσ1
    rw [abs_lt] at h
    rcases h1 with rfl | rfl <;> rw [hε] <;> linarith [h.1, h.2]
  have hρ0 : ∀ s ∈ Icc (0 : ℝ) 1, rPlus d m < p.1.2 + s * (q.1.2 - p.1.2) := fun s hs ↦ by
    have h1 : rPlus d m < p.1.2 := p.2
    have h2 : rPlus d m < q.1.2 := q.2
    rcases hs.2.eq_or_lt with h3 | h3
    · rw [h3]; linarith
    · nlinarith [hs.1, mul_nonneg hs.1 (sub_pos.2 h2).le, mul_pos (sub_pos.2 h3) (sub_pos.2 h1)]
  have hρ : ∀ s : ℝ, HasDerivAt (fun s ↦ p.1.2 + s * (q.1.2 - p.1.2)) (q.1.2 - p.1.2) s := fun s ↦ by
    simpa using ((hasDerivAt_id s).mul_const (q.1.2 - p.1.2)).const_add p.1.2
  have hr : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ rStar d m c (p.1.2 + s * (q.1.2 - p.1.2))) ((D d m (p.1.2 + s * (q.1.2 - p.1.2)))⁻¹ * (q.1.2 - p.1.2)) s := fun s hs ↦
    HasDerivAt.comp (h₂ := rStar d m c) s (hasDerivAt_rStar hc (rPlus_pos.trans (hρ0 s hs)) (ne_of_gt (hρ0 s hs))) (hρ s)
  have hα : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ p.1.1 + σ * (rStar d m c (p.1.2 + s * (q.1.2 - p.1.2)) - rStar d m c p.1.2) + s * ε)
      (σ * ((D d m (p.1.2 + s * (q.1.2 - p.1.2)))⁻¹ * (q.1.2 - p.1.2)) + ε) s := fun s hs ↦ by
    simpa using ((((hr s hs).sub_const (rStar d m c p.1.2)).const_mul σ).const_add p.1.1).fun_add ((hasDerivAt_id s).mul_const ε)
  refine plane_lt (g := extPlaneMetric d m) (W := extPlane d m) (α := fun s ↦ p.1.1 + σ * (rStar d m c (p.1.2 + s * (q.1.2 - p.1.2)) - rStar d m c p.1.2) + s * ε)
    (ρ := fun s ↦ p.1.2 + s * (q.1.2 - p.1.2)) (ρ' := fun _ ↦ q.1.2 - p.1.2) ?_ hα (fun s _ ↦ hρ s) hρ0 (fun s hs ↦ ?_) ?_ ?_
  · have h1 : ContDiffOn ℝ 1 (fun s : ℝ ↦ p.1.2 + s * (q.1.2 - p.1.2)) (Icc 0 1) := by fun_prop
    have h2 : ContDiffOn ℝ 1 (fun s : ℝ ↦ rStar d m c (p.1.2 + s * (q.1.2 - p.1.2))) (Icc 0 1) :=
      ((contDiffOn_rStar hc).of_le (by simp)).comp h1 fun s hs ↦ ⟨rPlus_pos.trans (hρ0 s hs), ne_of_gt (hρ0 s hs)⟩
    exact ((contDiffOn_const.add (contDiffOn_const.mul (h2.sub contDiffOn_const))).add (contDiffOn_id.mul contDiffOn_const)).prodMk h1
  · refine extPlaneTime_isFutureTimelike_iff.2 ?_
    change 0 < σ * ((D d m (p.1.2 + s * (q.1.2 - p.1.2)))⁻¹ * (q.1.2 - p.1.2)) + ε ∧ (D d m (p.1.2 + s * (q.1.2 - p.1.2)))⁻¹ * (q.1.2 - p.1.2) ^ 2 <
      D d m (p.1.2 + s * (q.1.2 - p.1.2)) * (σ * ((D d m (p.1.2 + s * (q.1.2 - p.1.2)))⁻¹ * (q.1.2 - p.1.2)) + ε) ^ 2
    have h3 := D_pos (hρ0 s hs)
    generalize D d m (p.1.2 + s * (q.1.2 - p.1.2)) = D' at h3
    generalize q.1.2 - p.1.2 = w at hσ2
    have h4 := inv_pos.2 h3
    have h5 : 0 ≤ σ * (D'⁻¹ * w) := by
      have := mul_nonneg h4.le hσ2
      linarith [this, show D'⁻¹ * (σ * w) = σ * (D'⁻¹ * w) by ring]
    refine ⟨by linarith, ?_⟩
    have h6 : D' * (σ * (D'⁻¹ * w) + ε) ^ 2 = D'⁻¹ * w ^ 2 + 2 * ε * (σ * w) + D' * ε ^ 2 := by
      have h7 : D' * (σ * (D'⁻¹ * w) + ε) ^ 2 = (σ * σ) * (D' * D'⁻¹) * D'⁻¹ * w ^ 2 + 2 * ε * (σ * w) * (D' * D'⁻¹) + D' * ε ^ 2 := by ring
      rw [h7, hσ1, mul_inv_cancel₀ h3.ne']; ring
    rw [h6]
    have h7 := mul_pos h3 (pow_pos hε0 2)
    have h8 := mul_nonneg hε0.le hσ2
    linarith
  · simp
  · refine Prod.ext ?_ (by simp)
    simp only [one_mul, add_sub_cancel]
    rw [hε]; ring

/-- The same in the null coordinates: `v^*` increases and `u^*` decreases. -/
theorem ext_lt_slice_iff_null {c : ℝ} (hc : 0 ≤ c) {p q : extPlane d m} :
    (extTime d m).causality.lt ⊤ (p, θ) (q, θ) ↔ vStar d m c p.1 < vStar d m c q.1 ∧ uStar d m c q.1 < uStar d m c p.1 := by
  rw [ext_lt_slice_iff θ hc, abs_lt]
  unfold vStar uStar
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The observer at rest in the exterior: `(t₀, r, θ) ≪ (t₁, r, θ)` if and only if `t₀ < t₁`. -/
theorem ext_lt_rest_iff {t₀ t₁ r : ℝ} (hr : rPlus d m < r) : (extTime d m).causality.lt ⊤ (⟨(t₀, r), hr⟩, θ) (⟨(t₁, r), hr⟩, θ) ↔ t₀ < t₁ := by
  rw [ext_lt_slice_iff θ (c := 0) le_rfl]; simp

/-- **`≪` between two points of `M_int` of the same angle**: `(t₀, r₀, θ) ≪ (t₁, r₁, θ)` if and only if `|t₁ - t₀| < r^*_int(r₁) - r^*_int(r₀)`. In particular `r₁ < r₀`. -/
theorem int_lt_slice_iff {p q : intPlane d m} :
    (intTime d m).causality.lt ⊤ (p, θ) (q, θ) ↔ |q.1.1 - p.1.1| < rStarInt d m q.1.2 - rStarInt d m p.1.2 := by
  refine ⟨fun h ↦ int_abs_lt_of_lt h, fun h ↦ WarpedProduct.lt_slice (V := ⊤) (U := ⊤) θ (fun _ _ ↦ trivial) ?_⟩
  set R := rStarInt d m q.1.2 - rStarInt d m p.1.2 with hR
  have hR0 : 0 < R := (abs_nonneg _).trans_lt h
  have hrr : q.1.2 < p.1.2 := (strictAntiOn_rStarInt.lt_iff_gt ⟨p.2.1.le, p.2.2⟩ ⟨q.2.1.le, q.2.2⟩).1 (sub_pos.1 hR0)
  set μ := (q.1.1 - p.1.1) / R with hμ
  have hμ1 : μ ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, hμ, abs_div, abs_of_pos hR0, div_lt_one hR0]; exact h
  have hρ0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < p.1.2 + s * (q.1.2 - p.1.2) ∧ p.1.2 + s * (q.1.2 - p.1.2) < rPlus d m := fun s hs ↦ by
    have h1 : p.1.2 < rPlus d m := p.2.2
    have h2 : 0 < q.1.2 := q.2.1
    constructor <;> nlinarith [hs.1, hs.2, mul_nonneg hs.1 (sub_pos.2 hrr).le, mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 hrr).le]
  have hρ : ∀ s : ℝ, HasDerivAt (fun s ↦ p.1.2 + s * (q.1.2 - p.1.2)) (q.1.2 - p.1.2) s := fun s ↦ by
    simpa using ((hasDerivAt_id s).mul_const (q.1.2 - p.1.2)).const_add p.1.2
  have hr : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ rStarInt d m (p.1.2 + s * (q.1.2 - p.1.2))) ((D d m (p.1.2 + s * (q.1.2 - p.1.2)))⁻¹ * (q.1.2 - p.1.2)) s := fun s hs ↦
    HasDerivAt.comp (h₂ := rStarInt d m) s (hasDerivAt_rStarInt (hρ0 s hs).1 (hρ0 s hs).2) (hρ s)
  have hα : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ p.1.1 + μ * (rStarInt d m (p.1.2 + s * (q.1.2 - p.1.2)) - rStarInt d m p.1.2))
      (μ * ((D d m (p.1.2 + s * (q.1.2 - p.1.2)))⁻¹ * (q.1.2 - p.1.2))) s := fun s hs ↦
    (((hr s hs).sub_const (rStarInt d m p.1.2)).const_mul μ).const_add p.1.1
  refine plane_lt (g := intPlaneMetric d m) (W := intPlane d m) (α := fun s ↦ p.1.1 + μ * (rStarInt d m (p.1.2 + s * (q.1.2 - p.1.2)) - rStarInt d m p.1.2))
    (ρ := fun s ↦ p.1.2 + s * (q.1.2 - p.1.2)) (ρ' := fun _ ↦ q.1.2 - p.1.2) ?_ hα (fun s _ ↦ hρ s) hρ0 (fun s hs ↦ ?_) ?_ ?_
  · have h1 : ContDiffOn ℝ 1 (fun s : ℝ ↦ p.1.2 + s * (q.1.2 - p.1.2)) (Icc 0 1) := by fun_prop
    have h2 : ContDiffOn ℝ 1 (fun s : ℝ ↦ rStar d m 0 (p.1.2 + s * (q.1.2 - p.1.2))) (Icc 0 1) :=
      ((contDiffOn_rStar le_rfl).of_le (by simp)).comp h1 fun s hs ↦ ⟨(hρ0 s hs).1, (hρ0 s hs).2.ne⟩
    have h3 : ContDiffOn ℝ 1 (fun s : ℝ ↦ rStarInt d m (p.1.2 + s * (q.1.2 - p.1.2))) (Icc 0 1) :=
      (h2.sub (contDiffOn_const (c := rStar d m 0 0))).congr fun s hs ↦ by rw [rStar_eq_rStarInt_add le_rfl (hρ0 s hs).1.le (hρ0 s hs).2, add_sub_cancel_right]
    exact (contDiffOn_const.add (contDiffOn_const.mul (h3.sub contDiffOn_const))).prodMk h1
  · refine intPlaneTime_isFutureTimelike_iff.2 ⟨sub_neg.2 hrr, ?_⟩
    change -D d m (p.1.2 + s * (q.1.2 - p.1.2)) * (μ * ((D d m (p.1.2 + s * (q.1.2 - p.1.2)))⁻¹ * (q.1.2 - p.1.2))) ^ 2 < -(D d m (p.1.2 + s * (q.1.2 - p.1.2)))⁻¹ * (q.1.2 - p.1.2) ^ 2
    have h3 := D_neg (hρ0 s hs).1 (hρ0 s hs).2
    have h0 : 0 < (q.1.2 - p.1.2) ^ 2 := sq_pos_of_neg (sub_neg.2 hrr)
    generalize D d m (p.1.2 + s * (q.1.2 - p.1.2)) = D' at h3
    generalize q.1.2 - p.1.2 = w at h0
    have h4 := neg_pos.2 (inv_lt_zero.2 h3)
    have h6 : -D' * (μ * (D'⁻¹ * w)) ^ 2 = μ ^ 2 * (-D'⁻¹ * w ^ 2) := by
      have h7 : -D' * (μ * (D'⁻¹ * w)) ^ 2 = μ ^ 2 * (-D'⁻¹ * w ^ 2) * (D' * D'⁻¹) := by ring
      rw [h7, mul_inv_cancel₀ h3.ne, mul_one]
    rw [h6]
    exact mul_lt_of_lt_one_left (mul_pos h4 h0) hμ1
  · simp
  · refine Prod.ext ?_ (by simp)
    simp only [one_mul, add_sub_cancel]
    rw [← hR, hμ, div_mul_cancel₀ _ hR0.ne']; ring

/-- The same in the null coordinates: `v^*_int` and `u^*_int` increase. -/
theorem int_lt_slice_iff_null {p q : intPlane d m} :
    (intTime d m).causality.lt ⊤ (p, θ) (q, θ) ↔ vStarInt d m p.1 < vStarInt d m q.1 ∧ uStarInt d m p.1 < uStarInt d m q.1 := by
  rw [int_lt_slice_iff, abs_lt]
  unfold vStarInt uStarInt
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The lines of `-∂_r`**: `(t, r₀, θ) ≪ (t, r₁, θ)` in `M_int` if and only if `r₁ < r₀`; used for (BlockContained), `:1868–1870`. -/
theorem int_lt_radial_iff {t r₀ r₁ : ℝ} (h₀ : 0 < r₀ ∧ r₀ < rPlus d m) (h₁ : 0 < r₁ ∧ r₁ < rPlus d m) :
    (intTime d m).causality.lt ⊤ (⟨(t, r₀), h₀⟩, θ) (⟨(t, r₁), h₁⟩, θ) ↔ r₁ < r₀ := by
  rw [int_lt_slice_iff]
  simpa using strictAntiOn_rStarInt.lt_iff_gt (a := r₀) (b := r₁) ⟨h₀.1.le, h₀.2⟩ ⟨h₁.1.le, h₁.2⟩

end Schwarzschild
end Lorentz
