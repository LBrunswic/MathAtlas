import Causal.Remarks.MisnerCone.Variants
import Causal.SingularClosure
import Mathlib.Analysis.Complex.Angle

/-!
# The Misner cone has the closure criterion; the other extension of its causality has not

Target `T-abs-singular-causal-criterion`, part (4). No label of ETT is certified; cited: `cexemple:misner_tarentin` — `ETT.tex:1368`.

* `misner_isClosed_le`: `≤` is closed on the Misner cone. Between regular points the angle between them can be taken at most `π`.
* **`isClosureAlong_axis`**: the causality of the text has the closure criterion along the line. A point of the line has no past but itself, so a causal curve from it is in the regular part as soon as it moves.
* **`not_isClosureAlong_slide`**: `Misner.slideCausality`, the same causality on the regular part with the line made causal, fails it. It is tarentin (`Misner.slideCausality_tarentin`).
* **`criterion_separates`**: the Misner cone has the criterion and is not tarentin; `slideCausality` is tarentin and has not the criterion; an `E_{≥0}`-manifold has both
  (`SingularClosure.isClosureAlong_and_tarentin`). No coordinates enter these statements.

## SCOPE (disclosed)

* The statements are on the Misner cone, not on the gluing of the thesis. Both properties are local and topological, so the first passes to a space with isomorphic charts at its Misner points (by hand).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter TopologicalSpace Complex
open scoped Real

noncomputable section

namespace Causal

namespace SingularClosure

open Causality Misner
open E0 (rad rad_nonneg rad_eq_zero rad_pos continuous_rad axis Polar polar_arg)

variable {β : ℝ}

/-- The angle between two regular points, at most `π`, is enough to read `≤`. -/
theorem misner_le_iff_angle {x y : ℝ × ℂ} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    Le β x y ↔ rad x ≤ rad y ∧ (y.1 - x.1) ^ 2 + 2 * (rad x * rad y) * (Real.cosh (rate β * InnerProductGeometry.angle x.2 y.2) - 1) ≤
      (rad y - rad x) ^ 2 := by
  have hang : Real.cosh (rate β * InnerProductGeometry.angle x.2 y.2) = Real.cosh (rate β * arg (y.2 / x.2)) := by
    rw [InnerProductGeometry.angle_comm, Complex.angle_eq_abs_arg hy hx]
    rcases abs_choice (arg (y.2 / x.2)) with h | h <;> rw [h]
    rw [mul_neg, Real.cosh_neg]
  have hp : Polar y (arg x.2 + arg (y.2 / x.2)) := E0.polar_add_arg_div x y hx
  rw [hang]
  constructor
  · intro h
    have h1 := h.of_polar (polar_arg x) hp (by rw [add_sub_cancel_left]; exact abs_arg_le_pi _)
    rw [nullCone_lift_iff, add_sub_cancel_left] at h1
    exact h1
  · intro h
    exact le_iff_closed.2 ⟨_, _, polar_arg x, hp, by rw [add_sub_cancel_left]; exact h⟩

variable (β) in
/-- **`≤` is closed on the Misner cone.** -/
theorem misner_isClosed_le : IsClosed {z : (ℝ × ℂ) × (ℝ × ℂ) | Le β z.1 z.2} := by
  refine isClosed_of_closure_subset ?_
  rintro ⟨x, y⟩ hxy
  -- `rad x ≤ rad y`, `|Δ| ≤ rad y - rad x`
  have h1 : (x, y) ∈ {z : (ℝ × ℂ) × (ℝ × ℂ) | rad z.1 ≤ rad z.2 ∧ |z.2.1 - z.1.1| ≤ rad z.2 - rad z.1} := by
    refine closure_minimal (fun z hz ↦ (show Le β z.1 z.2 from hz).closed) (IsClosed.inter ?_ ?_) hxy
    · exact isClosed_le (continuous_rad.comp continuous_fst) (continuous_rad.comp continuous_snd)
    · exact isClosed_le (by fun_prop) ((continuous_rad.comp continuous_snd).sub (continuous_rad.comp continuous_fst))
  obtain ⟨h1, h2⟩ : rad x ≤ rad y ∧ |y.1 - x.1| ≤ rad y - rad x := h1
  by_cases hx : x.2 = 0
  · have hx0 : rad x = 0 := rad_eq_zero.2 hx
    exact (le_axis_iff (β := β) hx).2 (by rwa [hx0, sub_zero] at h2)
  have hy : y.2 ≠ 0 := fun hy ↦ by
    have hy0 : rad y = 0 := rad_eq_zero.2 hy
    rw [hy0] at h1
    exact hx (rad_eq_zero.1 (le_antisymm h1 (rad_nonneg x)))
  refine (misner_le_iff_angle hx hy).2 ⟨h1, ?_⟩
  have hfr := mem_closure_iff_frequently.1 hxy
  have hev : ∀ᶠ z : (ℝ × ℂ) × (ℝ × ℂ) in 𝓝 (x, y), z.1.2 ≠ 0 ∧ z.2.2 ≠ 0 :=
    ((continuous_snd.comp continuous_fst).continuousAt.eventually_ne (show (Prod.snd ∘ Prod.fst) (x, y) ≠ 0 from hx)).and
      ((continuous_snd.comp continuous_snd).continuousAt.eventually_ne (show (Prod.snd ∘ Prod.snd) (x, y) ≠ 0 from hy))
  have hang : ContinuousAt (fun z : (ℝ × ℂ) × (ℝ × ℂ) ↦ InnerProductGeometry.angle z.1.2 z.2.2) (x, y) :=
    ContinuousAt.comp (f := fun z : (ℝ × ℂ) × (ℝ × ℂ) ↦ (z.1.2, z.2.2)) (g := fun w : ℂ × ℂ ↦ InnerProductGeometry.angle w.1 w.2)
      (InnerProductGeometry.continuousAt_angle hx hy) (by fun_prop)
  have hr1 : ContinuousAt (fun z : (ℝ × ℂ) × (ℝ × ℂ) ↦ rad z.1) (x, y) := (continuous_rad.comp continuous_fst).continuousAt
  have hr2 : ContinuousAt (fun z : (ℝ × ℂ) × (ℝ × ℂ) ↦ rad z.2) (x, y) := (continuous_rad.comp continuous_snd).continuousAt
  have hl : ContinuousAt (fun z : (ℝ × ℂ) × (ℝ × ℂ) ↦ (z.2.1 - z.1.1) ^ 2 +
      2 * (rad z.1 * rad z.2) * (Real.cosh (rate β * InnerProductGeometry.angle z.1.2 z.2.2) - 1)) (x, y) :=
    ContinuousAt.add (by fun_prop) ((continuousAt_const.mul (hr1.mul hr2)).mul
      ((Real.continuous_cosh.continuousAt.comp (continuousAt_const.mul hang)).sub continuousAt_const))
  exact le_of_tendsto_of_tendsto_of_frequently hl ((hr2.sub hr1).pow 2)
    ((hfr.and_eventually hev).mono fun z hz ↦ ((misner_le_iff_angle hz.2.1 hz.2.2).1 hz.1).2)

variable [Fact (0 < β)]

/-- **The Misner cone has the closure criterion along its line.** -/
theorem isClosureAlong_axis : (causality β).IsClosureAlong E0.isClosed_axis := by
  have hd : Dense (axis)ᶜ := by
    intro x
    by_cases hx : x ∈ axis
    · have hx0 : x.2 = 0 := hx
      have hc : Continuous fun s : ℝ ↦ ((x.1, (s : ℂ)) : ℝ × ℂ) := by fun_prop
      have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [show ((x.1, ((0 : ℝ) : ℂ)) : ℝ × ℂ) = x from Prod.ext rfl (by rw [hx0]; simp)] at ht
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with s hs h
      have h' : (s : ℂ) = 0 := h
      exact (ne_of_gt hs) (by exact_mod_cast h')
    · exact subset_closure hx
  refine isClosureAlong_of (fun U a b ↦ isRegularLimit_of_no_past hd (causallyArcConnected β) fun x y h hy ↦ eq_of_le_axis hy h) fun x hx N hN ↦ ?_
  -- a past set around `x`
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
  have hx0 : x.2 = 0 := hx
  let U : Opens (ℝ × ℂ) := ⟨{w | |w.1 - x.1| + rad w < δ}, isOpen_lt (by have := continuous_rad; fun_prop) continuous_const⟩
  have hpast : ∀ w w', Le β w w' → w' ∈ U → w ∈ U := by
    intro w w' h hw'
    obtain ⟨h1, h2⟩ := h.closed
    have h3 : |w'.1 - x.1| + rad w' < δ := hw'
    change |w.1 - x.1| + rad w < δ
    have h4 : |w.1 - x.1| ≤ |w'.1 - x.1| + |w'.1 - w.1| := by
      rw [show w.1 - x.1 = (w'.1 - x.1) - (w'.1 - w.1) by ring]; exact abs_sub _ _
    linarith
  refine ⟨U, ?_, fun w hw ↦ hball ?_, ?_⟩
  · change |x.1 - x.1| + rad x < δ
    rw [rad_eq_zero.2 hx, sub_self, abs_zero, add_zero]; exact hδ
  · have hw' : |w.1 - x.1| + rad w < δ := hw
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, hx0, dist_zero_right]
    exact ⟨by linarith [rad_nonneg w], by have h : rad w = ‖w.2‖ := rfl
                                          linarith [abs_nonneg (w.1 - x.1)]⟩
  · rintro ⟨a, b⟩ ⟨hab, -, hb⟩
    have h1 : Le β a b := closure_minimal (fun z hz ↦ le_top_iff.1 ((causality β).le_mono le_top hz)) (misner_isClosed_le β) hab
    obtain ⟨c, hc, rfl, rfl⟩ := ((causallyArcConnected β ⊤ le_rfl a b).1).1 (le_top_iff.2 h1)
    have hc' : (causality β).CausalCurveOn U c 0 1 := CurveOn.restrict hc le_rfl le_rfl le_top fun t ht ↦
      hpast _ _ (le_top_iff.1 (hc.le_of_le ht.1 ht.2 le_rfl)) hb
    exact hc'.le_of_le le_rfl zero_le_one le_rfl

/-- **`slideCausality`, the causality of the regular part with the line made causal, fails the criterion.** -/
theorem not_isClosureAlong_slide : ¬ (slideCausality β).IsClosureAlong E0.isClosed_axis := by
  intro h
  obtain ⟨h1, h2, -⟩ := slideCausality_tarentin β
  have h0 : ((0, 0) : ℝ × ℂ) ∈ axis := rfl
  refine h2 _ h0 ?_
  have hle : ∀ a b, (slideCausality β).le ⊤ a b ↔ (causality β).le ⊤ a b := fun a b ↦ le_iff_of_isClosureAlong (C₁ := slideCausality β) (C₂ := causality β) (hS := E0.isClosed_axis)
    (fun U hU x y ↦ (h1 U (fun z hz ↦ (hU hz).2) x y).1) h isClosureAlong_axis (U := ⊤)
  have hJ := Jminus_axis (β := β) (U := ⊤) h0 trivial
  ext w
  rw [Precausality.mem_Jminus_singleton, hle, ← Precausality.mem_Jminus_singleton, hJ]

/-- **The criterion and « tarentin » separate**: the Misner cone has the first and not the second; `slideCausality`, with the same relations on the regular part, has the second and not the first. -/
theorem criterion_separates : ((causality β).IsClosureAlong E0.isClosed_axis ∧ ¬ (causality β).Tarentin) ∧
    ((slideCausality β).Tarentin ∧ ¬ (slideCausality β).IsClosureAlong E0.isClosed_axis) :=
  ⟨⟨isClosureAlong_axis, not_tarentin⟩, (slideCausality_tarentin β).2.2, not_isClosureAlong_slide⟩

end SingularClosure

end Causal
