import Lorentz.TimelikeDiameter

/-!
# Timelike curves and their lengths under an isometric map

Target T-loc-c0-chart-diameter (`programme/roadmap.toml`; layer 3, model C0). No label is marked. What Step 3 of the proof of
`schwthm:MinkInex` uses of `ι` (`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex:619`):

> Then, $\iota \circ \Gamma : [0,1] \times [0,1] \to \tilde{M}$ is a timelike homotopy with fixed endpoints between
> $\tilde{\gamma}|_{[-s_0,-s_1]}$ and a timelike curve from $\tilde{\gamma}(-s_0)$ to $\tilde{\gamma}(-s_1)$ of Lorentzian length
> greater than $C_{td}$.

* `Metric.IsIsometricMap.lorentzLength_comp`: `ι ∘ c` has the length of `c`.
* `Metric.IsIsometricMap.isPiecewiseTimelikeCurve_comp`: `ι ∘ c` is a timelike curve (Definition 2.1) if `c` is.
* `Metric.IsPiecewiseTimelikeCurve.lift_opens`: a timelike curve of `M` over `I` with values in the open `U` is one of `(U, g|_U)`; the
  converse of `Metric.IsPiecewiseTimelikeCurve.opens_val`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `ι` a smooth isometric embedding | ⚠ weakened: `Metric.IsIsometricMap`, of class C^m for the timelike curves of class C^m |
| `M̃` not time-oriented | ✓ no time orientation of the target; the source has one |

## SCOPE (disclosed)

* One curve at a time; the homotopy `ι ∘ Γ` itself, and that it stays in the chart, are not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' v v'

section Lift

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M} {m : ℕ∞ω} {I : Set ℝ} {c : ℝ → M} {U : Opens M}

/-- **A timelike curve of `(M, g)` over `I` with values in the open `U` is one of `(U, g|_U)`** (Definition 2.1). No time
orientation. -/
theorem Metric.IsPiecewiseTimelikeCurve.lift_opens (h : g.IsPiecewiseTimelikeCurve m I c) {c' : ℝ → U}
    (hc : EqOn (fun t ↦ (c' t).1) c I) : (g.restrict U).IsPiecewiseTimelikeCurve m I c' := by
  have hvel : ∀ {J : Set ℝ} {t : ℝ}, J ⊆ I → t ∈ J →
      (Metric.velocityOn (E := E) c' J t : E) = Metric.velocityOn (E := E) c J t := fun hJ ht ↦
    (Metric.velocityOn_opens (E := E)).symm.trans (Metric.velocityOn_congr (E := E) (hc.mono hJ) ht)
  have htl : ∀ {t : ℝ} {v w : E}, t ∈ I → v = w → g.IsTimelike (x := c t) w → g.IsTimelike (x := (c' t).1) v := by
    intro t v w ht hvw hw
    have h1 := tangentBundle_mk_eq (E := E) (M := M) (hc ht) hvw
    exact (congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ g.IsTimelike p.2) h1).mpr hw
  refine ⟨h.ordConnected, h.nontrivial, ⟨fun t ht r hr hrt ↦ ?_, fun t ht r hr hrt ↦ ?_⟩, fun s hs hd ↦ ?_,
    fun s hs h1 h2 h3 ↦ ?_⟩
  · exact (h.piecewise.left t ht r hr hrt).imp fun a ha ↦ ⟨ha.1, contMDiffOn_curve_opens_iff.1
      (ha.2.congr fun x hx ↦ hc (h.ordConnected.out hr ht ⟨ha.1.1.trans hx.1, hx.2⟩))⟩
  · exact (h.piecewise.right t ht r hr hrt).imp fun a ha ↦ ⟨ha.1, contMDiffOn_curve_opens_iff.1
      (ha.2.congr fun x hx ↦ hc (h.ordConnected.out ht hr ⟨hx.1, hx.2.trans ha.1.2⟩))⟩
  · exact htl hs (hvel subset_rfl hs)
      (h.timelike s hs ((mdifferentiableWithinAt_curve_opens_iff.2 hd).congr (fun x hx ↦ (hc hx).symm) (hc hs).symm))
  · have eL : (leftVelocity (E := E) c' I s : E) = leftVelocity (E := E) c I s := hvel inter_subset_left ⟨hs, self_mem_Iic⟩
    have eR : (rightVelocity (E := E) c' I s : E) = rightVelocity (E := E) c I s := hvel inter_subset_left ⟨hs, self_mem_Ici⟩
    have key : ∀ (x y : M) (v w v' w' : E), x = y → v = v' → w = w' →
        (g.IsTimelike (x := y) v' ∧ g.IsTimelike (x := y) w' ∧
          w' ∈ connectedComponentIn {v : E | g.IsTimelike (x := y) v} v') →
        g.IsTimelike (x := x) v ∧ g.IsTimelike (x := x) w ∧
          w ∈ connectedComponentIn {v : E | g.IsTimelike (x := x) v} v := by
      rintro x _ v w _ _ rfl rfl rfl h; exact h
    exact key _ _ _ _ _ _ (hc hs) eL eR (h.corner s hs h1 h2 fun h4 ↦ h3 (eL.trans (Eq.trans h4 eR.symm)))

end Lift

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {m : ℕ∞ω} {c : ℝ → N} {I J : Set ℝ} {a b t : ℝ}

omit [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E') 1 M] in
/-- The velocity of `ι ∘ c` is `dι` of the velocity of `c`. -/
theorem velocityOn_map (hι : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') ι (c t))
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c J t) (hJ : UniqueDiffWithinAt ℝ J t) :
    (Metric.velocityOn (E := E') (fun t ↦ ι (c t)) J t : E') =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (c t) (Metric.velocityOn (E := E) c J t) :=
  congrArg (fun L : ℝ →L[ℝ] E' ↦ L 1) (mfderiv_comp_mfderivWithin t hι hc hJ.uniqueMDiffWithinAt)

namespace Metric.IsIsometricMap

variable (h : gN.IsIsometricMap gM ι)
include h

/-- **An isometric map preserves the length of curves.** -/
theorem lorentzLength_comp (hm : m ≠ 0) (hab : a < b) (hc : IsPiecewiseContMDiff E m (Icc a b) c) :
    gM.lorentzLength (fun t ↦ ι (c t)) a b = gN.lorentzLength c a b := by
  obtain ⟨D, hD, h1⟩ := hc.exists_finite hm hab
  rw [Metric.lorentzLength_eq hab.le, Metric.lorentzLength_eq hab.le]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  have h2 : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ D := (hD.countable.ae_notMem _)
  filter_upwards [h2] with t htD ht
  have h3 := velocityOn_map (E := E) (h.contMDiff.mdifferentiable one_ne_zero (c t))
    (h1 t ht htD).mdifferentiableWithinAt uniqueDiffWithinAt_univ
  rw [Metric.speedOn_of_velocityOn h3, Metric.speedOn]
  exact congrArg (fun r : ℝ ↦ √(-r)) (h.val_mfderiv (c t) _ _)

/-- **An isometric map sends timelike curves to timelike curves** (Definition 2.1), with no time orientation of the target. -/
theorem isPiecewiseTimelikeCurve_comp (τ : TimeOrientation gN) (hm : m ≠ 0) (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') m ι)
    (hc : gN.IsPiecewiseTimelikeCurve m I c) : gM.IsPiecewiseTimelikeCurve m I fun t ↦ ι (c t) := by
  have hιd : ∀ x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') ι x := h.contMDiff.mdifferentiable one_ne_zero
  -- the one-sided pieces
  have hL : ∀ s ∈ I, (I ∩ Iio s).Nonempty → ∃ a < s, Icc a s ⊆ I ∧ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) m c (Icc a s) := by
    rintro s hs ⟨r, hr, hrs⟩
    obtain ⟨a, ha, h1⟩ := hc.piecewise.left s hs r hr hrs
    exact ⟨a, ha.2, fun x hx ↦ hc.ordConnected.out hr hs ⟨ha.1.trans hx.1, hx.2⟩, h1⟩
  have hR : ∀ s ∈ I, (I ∩ Ioi s).Nonempty → ∃ a > s, Icc s a ⊆ I ∧ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) m c (Icc s a) := by
    rintro s hs ⟨r, hr, hrs⟩
    obtain ⟨a, ha, h1⟩ := hc.piecewise.right s hs r hr hrs
    exact ⟨a, ha.1, fun x hx ↦ hc.ordConnected.out hs hr ⟨hx.1, hx.2.trans ha.2⟩, h1⟩
  have hvec : ∀ {s : ℝ} {v : E} {w : E'}, w = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (c s) v →
      gN.IsTimelike (x := c s) v → gM.IsTimelike (x := ι (c s)) w := by
    rintro s v _ rfl hv
    exact h.isTimelike_iff.2 hv
  have hpL : ∀ s ∈ I, (I ∩ Iio s).Nonempty → ∃ a < s, Icc a s ⊆ I ∧
      (leftVelocity (E := E') (fun t ↦ ι (c t)) I s : E') = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (c s) (leftVelocity (E := E) c I s) ∧
      (Metric.velocityOn (E := E') (fun t ↦ ι (c t)) (Icc a s) s : E') = leftVelocity (E := E') (fun t ↦ ι (c t)) I s := by
    intro s hs h1
    obtain ⟨a, ha, haI, h2⟩ := hL s hs h1
    have h3 := (leftVelocity_eq hm haI h2 (right_mem_Ioc.2 ha)).2
    have h4 := (leftVelocity_eq hm haI (hι.comp_contMDiffOn h2) (right_mem_Ioc.2 ha)).2
    have hs' := right_mem_Icc.2 ha.le
    have h5 := velocityOn_map (E := E) (hιd (c s)) ((h2 s hs').mdifferentiableWithinAt hm) (uniqueDiffOn_Icc ha s hs')
    refine ⟨a, ha, haI, h4.trans (h5.trans ?_), h4.symm⟩
    exact congrArg (fun v : E ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (c s) v : E')) h3.symm
  have hpR : ∀ s ∈ I, (I ∩ Ioi s).Nonempty → ∃ a > s, Icc s a ⊆ I ∧
      (rightVelocity (E := E') (fun t ↦ ι (c t)) I s : E') = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (c s) (rightVelocity (E := E) c I s) ∧
      (Metric.velocityOn (E := E') (fun t ↦ ι (c t)) (Icc s a) s : E') = rightVelocity (E := E') (fun t ↦ ι (c t)) I s := by
    intro s hs h1
    obtain ⟨a, ha, haI, h2⟩ := hR s hs h1
    have h3 := (rightVelocity_eq hm haI h2 (left_mem_Ico.2 ha)).2
    have h4 := (rightVelocity_eq hm haI (hι.comp_contMDiffOn h2) (left_mem_Ico.2 ha)).2
    have hs' := left_mem_Icc.2 (le_of_lt ha)
    have h5 := velocityOn_map (E := E) (hιd (c s)) ((h2 s hs').mdifferentiableWithinAt hm) (uniqueDiffOn_Icc ha s hs')
    refine ⟨a, ha, haI, h4.trans (h5.trans ?_), h4.symm⟩
    exact congrArg (fun v : E ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (c s) v : E')) h3.symm
  refine ⟨hc.ordConnected, hc.nontrivial, ⟨fun t ht r hr hrt ↦ ?_, fun t ht r hr hrt ↦ ?_⟩, fun s hs hd ↦ ?_,
    fun s hs h1 h2 _ ↦ ?_⟩
  · exact (hc.piecewise.left t ht r hr hrt).imp fun a ha ↦ ⟨ha.1, hι.comp_contMDiffOn ha.2⟩
  · exact (hc.piecewise.right t ht r hr hrt).imp fun a ha ↦ ⟨ha.1, hι.comp_contMDiffOn ha.2⟩
  · obtain ⟨h1, h2, -⟩ := hc.oneSided τ hm hs
    rcases exists_side hc.nontrivial s with h3 | h3
    · obtain ⟨a, ha, haI, h4, h5⟩ := hpL s hs h3
      have h6 := Metric.velocityOn_subset (E := E') haI hd (uniqueDiffOn_Icc ha s (right_mem_Icc.2 ha.le))
      exact hvec (h6.symm.trans (h5.trans h4)) (h1 h3)
    · obtain ⟨a, ha, haI, h4, h5⟩ := hpR s hs h3
      have h6 := Metric.velocityOn_subset (E := E') haI hd (uniqueDiffOn_Icc ha s (left_mem_Icc.2 (le_of_lt ha)))
      exact hvec (h6.symm.trans (h5.trans h4)) (h2 h3)
  · obtain ⟨h3, h4, h5⟩ := hc.oneSided τ hm hs
    obtain ⟨-, -, -, h6, -⟩ := hpL s hs h1
    obtain ⟨-, -, -, h7, -⟩ := hpR s hs h2
    have h8 := h3 h1
    have h9 := h4 h2
    refine ⟨hvec h6 h8, hvec h7 h9, ?_⟩
    have h10 := (mem_connectedComponentIn_isTimelike_iff τ h8).2 ⟨h9, by
      have := h5 h1 h2
      exact ⟨fun h ↦ (this.1 ⟨h8, h⟩).2, fun h ↦ (this.2 ⟨h9, h⟩).2⟩⟩
    let A : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (c s)
    let S : Set E := connectedComponentIn {v : E | gN.IsTimelike (x := c s) v} (leftVelocity (E := E) c I s)
    have h11 : A '' S ⊆ connectedComponentIn {v : E' | gM.IsTimelike (x := ι (c s)) v}
        (A (leftVelocity (E := E) c I s)) := by
      refine (isPreconnected_connectedComponentIn.image A A.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem A (mem_connectedComponentIn (F := {v : E | gN.IsTimelike (x := c s) v}) h8)) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hvec (s := s) (v := v) rfl
        (connectedComponentIn_subset {v : E | gN.IsTimelike (x := c s) v} (leftVelocity (E := E) c I s) hv)
    have h12 := h11 (mem_image_of_mem A h10)
    have key : ∀ v w v' w' : E', v = v' → w = w' →
        w' ∈ connectedComponentIn {v : E' | gM.IsTimelike (x := ι (c s)) v} v' →
        w ∈ connectedComponentIn {v : E' | gM.IsTimelike (x := ι (c s)) v} v := by
      rintro v w _ _ rfl rfl h; exact h
    exact key _ _ _ _ h6 h7 h12

end Metric.IsIsometricMap

end Lorentz
