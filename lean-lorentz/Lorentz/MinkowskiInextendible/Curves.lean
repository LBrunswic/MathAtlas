import Lorentz.ChartDiameter

/-!
# Timelike curves without a time orientation: smaller intervals, affine changes of time, and the inverse of an isometric embedding

Target T-loc-minkowski-c0-inextendible (`programme/roadmap.toml`; layer 3, model C0), part 1. No label is marked: these are the steps of the
first paragraph of the proof of `schwthm:MinkInex` that carry a timelike curve of `M̃` back to `M`
(Sbierski, arXiv 1507.00601, `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex:485`; the same argument at `:798` for Theorem 4.9):

> By Lemma 2.17, we can then find a timelike curve $\tilde{\gamma} : [-1,0] \to \tilde{M}$ such that
> $\gamma := \iota^{-1} \circ \tilde{\gamma}|_{[-1,0)} : [-1,0) \to M_{\mathrm{Mink}}$ is a timelike curve in $M_{\mathrm{Mink}}$ and
> $\tilde{\gamma}(0) \in \tilde{M} \setminus \iota(M_{\mathrm{Mink}})$. Without loss of generality we can assume that $\gamma$ is future directed (otherwise reverse the time
> orientation), and hence it is future inextendible in $M_{\mathrm{Mink}}$.

Definition 2.1 (`Metric.IsPiecewiseTimelikeCurve`) names no time orientation, and `M̃` has none. The lemmas:

* `Metric.isPiecewiseTimelikeCurve_iff_oneSided`: Definition 2.1 by the one-sided derivatives alone: at each time they are timelike, and in
  the same component of the timelike double cone.
* `Metric.IsPiecewiseTimelikeCurve.mono`, `congr`, `comp_affine`: a smaller interval; equal curves; `s ↦ c(k s + b)`, `k > 0`.
* `Metric.IsIsometricMap.contMDiffAt_invFun`, `isPiecewiseTimelikeCurve_of_comp`, `exists_lift`: for an injective isometric `ι : N → M`
  between manifolds of the same finite dimension, `ι⁻¹` is as smooth as `ι` on `ι(N)`, and `ι⁻¹ ∘ γ̃` is a timelike curve of `N` for a
  timelike curve `γ̃` of `M` in `ι(N)`.
* `Metric.IsIsometricMap.comp`: isometric maps compose.
* `futureInextendible_of_leaving`: if `ι ∘ γ` has a continuous extension whose end point is not in `ι(N)`, then `γ` is future inextendible
  (Definition 2.10).
* `TimeOrientation.IsCkExtension.exists_leaving_lift`: the sentence above, up to « Without loss of generality », and « future
  inextendible », for every C^k-extension.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `M̃` without a time orientation | ✓ none is asked |
| smooth curves and maps | ⚠ weakened: class C^m, `m ≠ 0`, in the lemmas; `m = ∞` in `exists_leaving_lift` |
| `M̃` Hausdorff | ✓ carried, for the inextendibility only |

## SCOPE (disclosed)

* « Without loss of generality … future directed » is not here: it needs a map of `M` that reverses the time
  (`MinkowskiInextendible/Theorem.lean`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' v v'

/-! ## 1. Definition 2.1 by the one-sided derivatives -/

section OneSided

/-- A continuous linear map that sends `S` into `T` sends the component of `l` in `S` into the component of its image in `T`. -/
theorem map_mem_connectedComponentIn {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {E' : Type u'} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (A : E →L[ℝ] E') {S : Set E} {T : Set E'} (hA : MapsTo A S T) {l r : E} (hl : l ∈ S)
    (hr : r ∈ connectedComponentIn S l) : A r ∈ connectedComponentIn T (A l) :=
  (isPreconnected_connectedComponentIn.image A A.continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem A (mem_connectedComponentIn hl)) (hA.mono_left (connectedComponentIn_subset S l)).image_subset
    (mem_image_of_mem A hr)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  {n : ℕ∞ω} {I J : Set ℝ} {c : ℝ → M} {s : ℝ}

/-- A piece of class C^n at the left of `s`. -/
theorem IsPiecewiseContMDiff.exists_left (h : IsPiecewiseContMDiff E n I c) (hI : I.OrdConnected) (hs : s ∈ I)
    (hne : (I ∩ Iio s).Nonempty) : ∃ a < s, Icc a s ⊆ I ∧ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Icc a s) := by
  obtain ⟨r, hr, hrs⟩ := hne
  obtain ⟨a, ha, h1⟩ := h.left s hs r hr hrs
  exact ⟨a, ha.2, fun x hx ↦ hI.out hr hs ⟨ha.1.trans hx.1, hx.2⟩, h1⟩

/-- A piece of class C^n at the right of `s`. -/
theorem IsPiecewiseContMDiff.exists_right (h : IsPiecewiseContMDiff E n I c) (hI : I.OrdConnected) (hs : s ∈ I)
    (hne : (I ∩ Ioi s).Nonempty) : ∃ a > s, Icc s a ⊆ I ∧ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Icc s a) := by
  obtain ⟨r, hr, hrs⟩ := hne
  obtain ⟨a, ha, h1⟩ := h.right s hs r hr hrs
  exact ⟨a, ha.1, fun x hx ↦ hI.out hs hr ⟨hx.1, hx.2.trans ha.2⟩, h1⟩

/-- A curve piecewise of class C^n over an interval is continuous on it. -/
theorem IsPiecewiseContMDiff.continuousOn (hn : n ≠ 0) (h : IsPiecewiseContMDiff E n I c) (hI : I.OrdConnected) : ContinuousOn c I := by
  intro s hs
  have hL : ContinuousWithinAt c (I ∩ Iic s) s := by
    by_cases h1 : (I ∩ Iio s).Nonempty
    · obtain ⟨a, ha, haI, h2⟩ := h.exists_left hI hs h1
      exact (leftVelocity_eq hn haI h2 (right_mem_Ioc.2 ha)).1.continuousWithinAt
    · exact continuousWithinAt_singleton.mono fun x hx ↦ le_antisymm hx.2 (not_lt.1 fun h ↦ h1 ⟨x, hx.1, h⟩)
  have hR : ContinuousWithinAt c (I ∩ Ici s) s := by
    by_cases h1 : (I ∩ Ioi s).Nonempty
    · obtain ⟨a, ha, haI, h2⟩ := h.exists_right hI hs h1
      exact (rightVelocity_eq hn haI h2 (left_mem_Ico.2 ha)).1.continuousWithinAt
    · exact continuousWithinAt_singleton.mono fun x hx ↦ le_antisymm (not_lt.1 fun h ↦ h1 ⟨x, hx.1, h⟩) hx.2
  have h3 := hL.union hR
  rwa [← inter_union_distrib_left, Iic_union_Ici, inter_univ] at h3

variable [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M}

/-- The one-sided derivatives of a curve at `s` are timelike, and in one component of the timelike double cone. -/
def Metric.OneSidedTimelikeAt (g : Metric E M) (I : Set ℝ) (c : ℝ → M) (s : ℝ) : Prop :=
  ((I ∩ Iio s).Nonempty → g.IsTimelike (leftVelocity (E := E) c I s)) ∧
    ((I ∩ Ioi s).Nonempty → g.IsTimelike (rightVelocity (E := E) c I s)) ∧
    ((I ∩ Iio s).Nonempty → (I ∩ Ioi s).Nonempty → rightVelocity (E := E) c I s ∈
      connectedComponentIn {v : TangentSpace 𝓘(ℝ, E) (c s) | g.IsTimelike v} (leftVelocity (E := E) c I s))

/-- The one-sided conditions are read off the pieces: if the one-sided derivatives of `c'` at `s'`, over `I'`, are the images of those of
`c` at `s`, over `I`, by a linear map that sends timelike vectors to timelike vectors, the conditions pass from `c` to `c'`. -/
theorem Metric.OneSidedTimelikeAt.map {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M' : Type v'} [TopologicalSpace M']
    [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') 1 M'] {g' : Metric E' M'} {I' : Set ℝ} {c' : ℝ → M'} {s' : ℝ}
    (h : g.OneSidedTimelikeAt I c s) (A : E →L[ℝ] E')
    (hA : ∀ v : E, g.IsTimelike (x := c s) v → g'.IsTimelike (x := c' s') (A v))
    (hL : (I' ∩ Iio s').Nonempty → (I ∩ Iio s).Nonempty ∧ (leftVelocity (E := E') c' I' s' : E') = A (leftVelocity (E := E) c I s))
    (hR : (I' ∩ Ioi s').Nonempty → (I ∩ Ioi s).Nonempty ∧ (rightVelocity (E := E') c' I' s' : E') = A (rightVelocity (E := E) c I s)) :
    g'.OneSidedTimelikeAt I' c' s' := by
  have key : ∀ {v w : E'}, v = w → g'.IsTimelike (x := c' s') w → g'.IsTimelike (x := c' s') v := by rintro v _ rfl h; exact h
  refine ⟨fun h1 ↦ key (hL h1).2 (hA _ (h.1 (hL h1).1)), fun h1 ↦ key (hR h1).2 (hA _ (h.2.1 (hR h1).1)), fun h1 h2 ↦ ?_⟩
  have h3 := map_mem_connectedComponentIn A (S := {v : E | g.IsTimelike (x := c s) v}) (T := {v : E' | g'.IsTimelike (x := c' s') v})
    hA (h.1 (hL h1).1) (h.2.2 (hL h1).1 (hR h2).1)
  have key' : ∀ v w v' w' : E', v = v' → w = w' → w' ∈ connectedComponentIn {v : E' | g'.IsTimelike (x := c' s') v} v' →
      w ∈ connectedComponentIn {v : E' | g'.IsTimelike (x := c' s') v} v := by rintro v w _ _ rfl rfl h; exact h
  exact key' _ _ _ _ (hL h1).2 (hR h2).2 h3

/-- **Definition 2.1 by the one-sided derivatives**, with no time orientation: a curve piecewise of class C^n over an interval `I` with more
than one point is a timelike curve if and only if at each `s ∈ I` its one-sided derivatives are timelike, and in the same component of the
timelike double cone when there are two. -/
theorem Metric.isPiecewiseTimelikeCurve_iff_oneSided (hn : n ≠ 0) : g.IsPiecewiseTimelikeCurve n I c ↔
    I.OrdConnected ∧ I.Nontrivial ∧ IsPiecewiseContMDiff E n I c ∧ ∀ s ∈ I, g.OneSidedTimelikeAt I c s := by
  have hvec : ∀ {s : ℝ} {v w : E}, v = w → g.IsTimelike (x := c s) w → g.IsTimelike (x := c s) v := by rintro s v _ rfl h; exact h
  constructor
  · intro h
    refine ⟨h.ordConnected, h.nontrivial, h.piecewise, fun s hs ↦ ?_⟩
    have hL : (I ∩ Iio s).Nonempty → MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (I ∩ Iic s) s ∧ UniqueDiffWithinAt ℝ (I ∩ Iic s) s :=
      fun h1 ↦ by
        obtain ⟨a, ha, haI, h2⟩ := h.piecewise.exists_left h.ordConnected hs h1
        exact ⟨(leftVelocity_eq hn haI h2 (right_mem_Ioc.2 ha)).1,
          (uniqueDiffOn_Icc ha s (right_mem_Icc.2 ha.le)).mono fun x hx ↦ ⟨haI hx, hx.2⟩⟩
    have hR : (I ∩ Ioi s).Nonempty → MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (I ∩ Ici s) s ∧ UniqueDiffWithinAt ℝ (I ∩ Ici s) s :=
      fun h1 ↦ by
        obtain ⟨a, ha, haI, h2⟩ := h.piecewise.exists_right h.ordConnected hs h1
        exact ⟨(rightVelocity_eq hn haI h2 (left_mem_Ico.2 ha)).1,
          (uniqueDiffOn_Icc ha s (left_mem_Icc.2 (le_of_lt ha))).mono fun x hx ↦ ⟨haI hx, hx.1⟩⟩
    -- if `c` is differentiable at `s`, the one-sided derivatives are the derivative
    have hdL : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c I s → (I ∩ Iio s).Nonempty → g.IsTimelike (leftVelocity (E := E) c I s) :=
      fun hd h1 ↦ hvec (Metric.velocityOn_subset (E := E) inter_subset_left hd (hL h1).2) (h.timelike s hs hd)
    have hdR : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c I s → (I ∩ Ioi s).Nonempty → g.IsTimelike (rightVelocity (E := E) c I s) :=
      fun hd h1 ↦ hvec (Metric.velocityOn_subset (E := E) inter_subset_left hd (hR h1).2) (h.timelike s hs hd)
    by_cases h1 : (I ∩ Iio s).Nonempty
    · by_cases h2 : (I ∩ Ioi s).Nonempty
      · by_cases h3 : leftVelocity (E := E) c I s = rightVelocity (E := E) c I s
        · have h4 := (hL h1).1.hasMFDerivWithinAt
          have h5 := (hR h2).1.hasMFDerivWithinAt
          have h6 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (I ∩ Iic s) s = mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (I ∩ Ici s) s := by
            have h7 : ∀ A B : ℝ →L[ℝ] E, A 1 = B 1 → A = B := fun A B h ↦ by ext; exact h
            exact h7 _ _ h3
          rw [← h6] at h5
          have h7 := h4.union h5
          rw [← inter_union_distrib_left, Iic_union_Ici, inter_univ] at h7
          have h8 := hdL h7.mdifferentiableWithinAt h1
          exact ⟨fun _ ↦ h8, fun _ ↦ h3 ▸ h8, fun _ _ ↦ by
            rw [← h3]; exact mem_connectedComponentIn (F := {v : TangentSpace 𝓘(ℝ, E) (c s) | g.IsTimelike v}) h8⟩
        · obtain ⟨h4, h5, h6⟩ := h.corner s hs h1 h2 h3
          exact ⟨fun _ ↦ h4, fun _ ↦ h5, fun _ _ ↦ h6⟩
      · have h3 : I ∩ Iic s = I := inter_eq_left.2 fun x hx ↦ mem_Iic.2 (not_lt.1 fun h ↦ h2 ⟨x, hx, h⟩)
        exact ⟨hdL (by simpa only [h3] using (hL h1).1), fun h ↦ absurd h h2, fun _ h ↦ absurd h h2⟩
    · refine ⟨fun h ↦ absurd h h1, fun h2 ↦ ?_, fun h ↦ absurd h h1⟩
      have h3 : I ∩ Ici s = I := inter_eq_left.2 fun x hx ↦ mem_Ici.2 (not_lt.1 fun h ↦ h1 ⟨x, hx, h⟩)
      exact hdR (by simpa only [h3] using (hR h2).1) h2
  · rintro ⟨hI, hI', hp, h⟩
    refine ⟨hI, hI', hp, fun s hs hd ↦ ?_, fun s hs h1 h2 _ ↦ ⟨(h s hs).1 h1, (h s hs).2.1 h2, (h s hs).2.2 h1 h2⟩⟩
    rcases exists_side hI' s with h1 | h1
    · obtain ⟨a, ha, haI, -⟩ := hp.exists_left hI hs h1
      exact hvec (Metric.velocityOn_subset (E := E) inter_subset_left hd
        ((uniqueDiffOn_Icc ha s (right_mem_Icc.2 ha.le)).mono fun x hx ↦ ⟨haI hx, hx.2⟩)).symm ((h s hs).1 h1)
    · obtain ⟨a, ha, haI, -⟩ := hp.exists_right hI hs h1
      exact hvec (Metric.velocityOn_subset (E := E) inter_subset_left hd
        ((uniqueDiffOn_Icc ha s (left_mem_Icc.2 (le_of_lt ha))).mono fun x hx ↦ ⟨haI hx, hx.1⟩)).symm ((h s hs).2.1 h1)

/-! ## 2. Smaller intervals and affine changes of time -/

namespace Metric.IsPiecewiseTimelikeCurve

/-- **A timelike curve over a smaller interval**, with no time orientation. -/
theorem mono (hn : n ≠ 0) (h : g.IsPiecewiseTimelikeCurve n I c) (hJ : J ⊆ I) (hJ' : J.OrdConnected) (hJn : J.Nontrivial) :
    g.IsPiecewiseTimelikeCurve n J c := by
  obtain ⟨-, -, hp, h1⟩ := (Metric.isPiecewiseTimelikeCurve_iff_oneSided hn).1 h
  have hpJ := hp.mono hJ
  refine (Metric.isPiecewiseTimelikeCurve_iff_oneSided hn).2 ⟨hJ', hJn, hpJ, fun s hs ↦
    (h1 s (hJ hs)).map (.id ℝ E) (fun _ h ↦ h) (fun h2 ↦ ?_) fun h2 ↦ ?_⟩
  · obtain ⟨a, ha, haJ, h3⟩ := hpJ.exists_left hJ' hs h2
    exact ⟨h2.mono (inter_subset_inter_left _ hJ), (leftVelocity_eq hn haJ h3 (right_mem_Ioc.2 ha)).2.trans
      (leftVelocity_eq hn (haJ.trans hJ) h3 (right_mem_Ioc.2 ha)).2.symm⟩
  · obtain ⟨a, ha, haJ, h3⟩ := hpJ.exists_right hJ' hs h2
    exact ⟨h2.mono (inter_subset_inter_left _ hJ), (rightVelocity_eq hn haJ h3 (left_mem_Ico.2 ha)).2.trans
      (rightVelocity_eq hn (haJ.trans hJ) h3 (left_mem_Ico.2 ha)).2.symm⟩

/-- Being a timelike curve over `I` depends only on the values of the curve on `I`. -/
theorem congr (h : g.IsPiecewiseTimelikeCurve n I c) {c' : ℝ → M} (heq : EqOn c' c I) : g.IsPiecewiseTimelikeCurve n I c' :=
  (h.lift_opens (U := ⊤) (c' := fun t ↦ ⟨c' t, trivial⟩) heq).opens_val

/-- **An affine change of time `s ↦ k s + b`, `k > 0`**, with no time orientation. -/
theorem comp_affine (hn : n ≠ 0) (h : g.IsPiecewiseTimelikeCurve n I c) {k : ℝ} (hk : 0 < k) (b : ℝ) :
    g.IsPiecewiseTimelikeCurve n ((fun s ↦ k * s + b) ⁻¹' I) fun s ↦ c (k * s + b) := by
  obtain ⟨hI, hIn, hp, h1⟩ := (Metric.isPiecewiseTimelikeCurve_iff_oneSided hn).1 h
  set φ : ℝ → ℝ := fun s ↦ k * s + b with hφ
  have hmono : StrictMono φ := fun x y hxy ↦ by simp only [φ]; nlinarith
  have hinv : ∀ y, φ ((y - b) / k) = y := fun y ↦ by simp only [φ]; field_simp; ring
  have hI' : (φ ⁻¹' I).OrdConnected := hI.preimage_mono hmono.monotone
  have hd : ∀ (J : Set ℝ) s, HasDerivWithinAt φ k J s := fun J s ↦
    ((((hasDerivAt_id s).const_mul k).add_const b).congr_deriv (mul_one k) : HasDerivAt φ k s).hasDerivWithinAt
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n φ := (by fun_prop : ContDiff ℝ n φ).contMDiff
  have hmaps : ∀ x y, MapsTo φ (Icc x y) (Icc (φ x) (φ y)) := fun x y z hz ↦ ⟨hmono.monotone hz.1, hmono.monotone hz.2⟩
  have hp' : IsPiecewiseContMDiff E n (φ ⁻¹' I) fun s ↦ c (φ s) := by
    refine ⟨fun t ht r hr hrt ↦ ?_, fun t ht r hr hrt ↦ ?_⟩
    · obtain ⟨a, ha, h2⟩ := hp.left _ ht _ hr (hmono hrt)
      rw [← hinv a] at ha h2
      exact ⟨_, ⟨hmono.le_iff_le.1 ha.1, hmono.lt_iff_lt.1 ha.2⟩, h2.comp hsm.contMDiffOn (hmaps _ _)⟩
    · obtain ⟨a, ha, h2⟩ := hp.right _ ht _ hr (hmono hrt)
      rw [← hinv a] at ha h2
      exact ⟨_, ⟨hmono.lt_iff_lt.1 ha.1, hmono.le_iff_le.1 ha.2⟩, h2.comp hsm.contMDiffOn (hmaps _ _)⟩
  have hside : ∀ {S T : Set ℝ}, φ '' S ⊆ T → (φ ⁻¹' I ∩ S).Nonempty → (I ∩ T).Nonempty := fun hST ⟨x, hx, hxS⟩ ↦
    ⟨φ x, hx, hST (mem_image_of_mem φ hxS)⟩
  refine (Metric.isPiecewiseTimelikeCurve_iff_oneSided hn).2 ⟨hI', ?_, hp', fun s hs ↦
    (h1 (φ s) hs).map (k • .id ℝ E) (fun v hv ↦ ?_) (fun h2 ↦ ?_) fun h2 ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hIn
    exact ⟨(x - b) / k, by rwa [mem_preimage, hinv], (y - b) / k, by rwa [mem_preimage, hinv], fun h3 ↦ hxy (by
      rw [← hinv x, ← hinv y, h3])⟩
  · change g.form (c (φ s)) (k • v) (k • v) < 0
    have hv' : g.form (c (φ s)) v v < 0 := hv
    simp only [map_smul, smul_apply, smul_eq_mul]
    nlinarith [mul_pos hk hk]
  · have h3 : (I ∩ Iio (φ s)).Nonempty := hside (image_subset_iff.2 fun x hx ↦ hmono hx) h2
    obtain ⟨a, ha, haI, h4⟩ := hp.exists_left hI hs h3
    rw [← hinv a] at ha haI h4
    have ha' := hmono.lt_iff_lt.1 ha
    have h5 := (leftVelocity_eq (I := φ ⁻¹' I) hn (fun x hx ↦ haI (hmaps _ _ hx)) (h4.comp hsm.contMDiffOn (hmaps _ _)) (right_mem_Ioc.2 ha')).2
    refine ⟨h3, h5.trans (Eq.trans ?_ (congrArg (fun v : E ↦ k • v) (leftVelocity_eq hn haI h4 (right_mem_Ioc.2 ha)).2.symm))⟩
    exact TimeOrientation.velocityOn_comp_of_hasDerivWithinAt ((h4 _ (right_mem_Icc.2 ha.le)).mdifferentiableWithinAt hn) (hd _ _)
      (hmaps _ _) (uniqueDiffOn_Icc ha' s (right_mem_Icc.2 ha'.le))
  · have h3 : (I ∩ Ioi (φ s)).Nonempty := hside (image_subset_iff.2 fun x hx ↦ hmono hx) h2
    obtain ⟨a, ha, haI, h4⟩ := hp.exists_right hI hs h3
    rw [← hinv a] at ha haI h4
    have ha' := hmono.lt_iff_lt.1 ha
    have h5 := (rightVelocity_eq (I := φ ⁻¹' I) hn (fun x hx ↦ haI (hmaps _ _ hx)) (h4.comp hsm.contMDiffOn (hmaps _ _)) (left_mem_Ico.2 ha')).2
    refine ⟨h3, h5.trans (Eq.trans ?_ (congrArg (fun v : E ↦ k • v) (rightVelocity_eq hn haI h4 (left_mem_Ico.2 ha)).2.symm))⟩
    exact TimeOrientation.velocityOn_comp_of_hasDerivWithinAt ((h4 _ (left_mem_Icc.2 (le_of_lt ha))).mdifferentiableWithinAt hn) (hd _ _)
      (hmaps _ _) (uniqueDiffOn_Icc ha' s (left_mem_Icc.2 (le_of_lt ha')))

end Metric.IsPiecewiseTimelikeCurve

end OneSided

/-! ## 3. The inverse of an isometric embedding -/

section Inverse

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {m : ℕ∞ω} {I : Set ℝ}

namespace Metric.IsIsometricMap

omit [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E') 1 M] in
/-- The composite of two isometric maps is isometric. -/
theorem comp {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace E₀ N₀]
    [IsManifold 𝓘(ℝ, E₀) 1 N₀] [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E') 1 M] {g₀ : Metric E₀ N₀} {gN : Metric E N} {gM : Metric E' M}
    {f : N₀ → N} (h : gN.IsIsometricMap gM ι) (hf : g₀.IsIsometricMap gN f) : g₀.IsIsometricMap gM (ι ∘ f) := by
  refine ⟨h.contMDiff.comp hf.contMDiff, fun x v w ↦ ?_⟩
  have h1 : mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E') (ι ∘ f) x = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (f x)).comp (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) f x) :=
    mfderiv_comp x (h.contMDiff.mdifferentiable one_ne_zero _) (hf.contMDiff.mdifferentiable one_ne_zero _)
  rw [h1]
  exact (h.val_mfderiv (f x) _ _).trans (hf.val_mfderiv x v w)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- **The inverse of `ι` on its range is of class C^m**, if the isometric `ι` is and is injective, in equal finite dimension. -/
theorem contMDiffAt_invFun [Nonempty N] (h : gN.IsIsometricMap gM ι) (hd : Module.finrank ℝ E = Module.finrank ℝ E') (hinj : Injective ι)
    (hm : m ≠ 0) [IsManifold 𝓘(ℝ, E) m N] [IsManifold 𝓘(ℝ, E') m M] (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') m ι) (x : N) :
    ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E) m (invFun ι) (ι x) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x
  have hA : Injective (A : E →ₗ[ℝ] E') := h.mfderiv_injective x
  let L : E ≃L[ℝ] E' := (LinearEquiv.ofInjectiveOfFinrankEq (A : E →ₗ[ℝ] E') hA hd).toContinuousLinearEquiv
  exact contMDiffAt_of_leftInvOn (W := ⊤) hm trivial (hι x) L (by ext v; rfl) fun z _ ↦ leftInverse_invFun hinj z

/-- **A curve of `N` whose image by `ι` is a timelike curve is one**, for `ι` isometric in equal finite dimension; no time orientation. -/
theorem isPiecewiseTimelikeCurve_of_comp (h : gN.IsIsometricMap gM ι) (hd : Module.finrank ℝ E = Module.finrank ℝ E') (hm : m ≠ 0)
    {c : ℝ → N} (hp : IsPiecewiseContMDiff E m I c) (hc : gM.IsPiecewiseTimelikeCurve m I fun t ↦ ι (c t)) :
    gN.IsPiecewiseTimelikeCurve m I c := by
  obtain ⟨hI, hIn, hq, h1⟩ := (Metric.isPiecewiseTimelikeCurve_iff_oneSided hm).1 hc
  refine (Metric.isPiecewiseTimelikeCurve_iff_oneSided hm).2 ⟨hI, hIn, hp, fun s hs ↦ ?_⟩
  let A : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (c s)
  have hA : Injective (A : E →ₗ[ℝ] E') := h.mfderiv_injective (c s)
  let L : E ≃L[ℝ] E' := (LinearEquiv.ofInjectiveOfFinrankEq (A : E →ₗ[ℝ] E') hA hd).toContinuousLinearEquiv
  have hL : ∀ v : E, L v = A v := fun _ ↦ rfl
  have hιd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') ι (c s) := h.contMDiff.mdifferentiable one_ne_zero _
  refine (h1 s hs).map (L.symm : E' →L[ℝ] E) (fun v hv ↦ ?_) (fun h2 ↦ ⟨h2, ?_⟩) fun h2 ↦ ⟨h2, ?_⟩
  · refine h.isTimelike_iff.1 ?_
    have : A (L.symm v) = v := (hL _).symm.trans (L.apply_symm_apply v)
    exact (congrArg (fun w : E' ↦ gM.IsTimelike (x := ι (c s)) w) this).mpr hv
  · obtain ⟨a, ha, haI, h3⟩ := hp.exists_left hI hs h2
    have h4 := (leftVelocity_eq hm haI h3 (right_mem_Ioc.2 ha)).1
    have hu : UniqueDiffWithinAt ℝ (I ∩ Iic s) s :=
      (uniqueDiffOn_Icc ha s (right_mem_Icc.2 ha.le)).mono fun x hx ↦ ⟨haI hx, hx.2⟩
    exact ((L.symm_apply_eq).2 (velocityOn_map (E := E) hιd h4 hu)).symm
  · obtain ⟨a, ha, haI, h3⟩ := hp.exists_right hI hs h2
    have h4 := (rightVelocity_eq hm haI h3 (left_mem_Ico.2 ha)).1
    have hu : UniqueDiffWithinAt ℝ (I ∩ Ici s) s :=
      (uniqueDiffOn_Icc ha s (left_mem_Icc.2 (le_of_lt ha))).mono fun x hx ↦ ⟨haI hx, hx.1⟩
    exact ((L.symm_apply_eq).2 (velocityOn_map (E := E) hιd h4 hu)).symm

/-- **`ι⁻¹ ∘ γ̃` is a timelike curve of `N`** (`:485`), for a timelike curve `γ̃` of `M` over `I` with values in `ι(N)`; `ι` is an injective
isometric map of class C^m in equal finite dimension, and `M` has no time orientation. -/
theorem exists_lift (h : gN.IsIsometricMap gM ι) (hd : Module.finrank ℝ E = Module.finrank ℝ E') (hinj : Injective ι) (hm : m ≠ 0)
    [IsManifold 𝓘(ℝ, E) m N] [IsManifold 𝓘(ℝ, E') m M] (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') m ι) {γ' : ℝ → M}
    (hγ' : gM.IsPiecewiseTimelikeCurve m I γ') (hr : MapsTo γ' I (range ι)) :
    ∃ γ : ℝ → N, gN.IsPiecewiseTimelikeCurve m I γ ∧ EqOn γ' (fun t ↦ ι (γ t)) I := by
  obtain ⟨t₀, ht₀⟩ := hγ'.nontrivial.nonempty
  haveI : Nonempty N := (hr ht₀).nonempty
  have heq : EqOn (fun t ↦ ι (invFun ι (γ' t))) γ' I := fun t ht ↦ invFun_eq (hr ht)
  have hs : ∀ t ∈ I, ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E) m (invFun ι) (γ' t) := fun t ht ↦ by
    obtain ⟨x, hx⟩ := hr ht
    exact hx ▸ h.contMDiffAt_invFun hd hinj hm hι x
  refine ⟨fun t ↦ invFun ι (γ' t), h.isPiecewiseTimelikeCurve_of_comp hd hm ⟨fun t ht r hr' hrt ↦ ?_, fun t ht r hr' hrt ↦ ?_⟩
    (hγ'.congr heq), heq.symm⟩
  · obtain ⟨a, ha, h1⟩ := hγ'.piecewise.left t ht r hr' hrt
    exact ⟨a, ha, fun x hx ↦ (hs x (hγ'.ordConnected.out hr' ht ⟨ha.1.trans hx.1, hx.2⟩)).comp_contMDiffWithinAt x (h1 x hx)⟩
  · obtain ⟨a, ha, h1⟩ := hγ'.piecewise.right t ht r hr' hrt
    exact ⟨a, ha, fun x hx ↦ (hs x (hγ'.ordConnected.out ht hr' ⟨hx.1, hx.2.trans ha.2⟩)).comp_contMDiffWithinAt x (h1 x hx)⟩

end Metric.IsIsometricMap

/-! ## 4. The curve that leaves `ι(N)`, read in `N` -/

/-- **« And hence it is future inextendible in `M` »** (`:485`), in the sense of Definition 2.10: `ι : N → M` is continuous, `M` is Hausdorff, and
`ι ∘ γ` is the restriction to `[a, b)` of a curve `γ̃` continuous on `[a, b]` with `γ̃(b) ∉ ι(N)`. -/
theorem futureInextendible_of_leaving {N : Type v} [TopologicalSpace N] {M : Type v'} [TopologicalSpace M] [T2Space M] {ι : N → M}
    (hι : Continuous ι) {a b : ℝ} (hab : a < b) {γ : ℝ → N} {γ' : ℝ → M} (hγ' : ContinuousOn γ' (Icc a b))
    (heq : EqOn γ' (fun t ↦ ι (γ t)) (Ico a b)) (hb : γ' b ∉ range ι) : FutureInextendible b (Ico a b) γ := by
  rintro ⟨δ, h1, h2⟩
  have h3 : Tendsto γ' (𝓝[<] b) (𝓝 (γ' b)) := by
    have := (hγ' b (right_mem_Icc.2 hab.le)).mono Ico_subset_Icc_self
    rwa [ContinuousWithinAt, nhdsWithin_Ico_eq_nhdsLT hab] at this
  rw [Ico_union_right hab.le] at h1
  exact Causal.Causality.not_continuousExtension_preimage hι hab (fun t ht ↦ (heq ht).symm) h3 hb ⟨δ, h1, h2⟩

/-- **The first sentences of the proof of Theorem 3.1** (`:485`), for every C^k-extension `ι : N → M` (Definition 2.15; no time orientation of
`M`): a timelike curve `γ̃ : [-1, 0] → M` and a timelike curve `γ : [-1, 0) → N` with `γ̃ = ι ∘ γ` on `[-1, 0)`, `γ̃(0) ∉ ι(N)`, and `γ` future
inextendible (Definition 2.10). (That `γ` is future-directed or past-directed for `τ` is `TimeOrientation.isFutureDirectedCurve_or_isPastDirectedCurve`.) -/
theorem TimeOrientation.IsCkExtension.exists_leaving_lift {τ : TimeOrientation gN} {k : ℕ∞} (h : τ.IsCkExtension gM k ι) :
    ∃ (γ' : ℝ → M) (γ : ℝ → N), gM.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ gN.IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) γ ∧
      EqOn γ' (fun t ↦ ι (γ t)) (Ico (-1) 0) ∧ γ' 0 ∉ range ι ∧ FutureInextendible 0 (Ico (-1) 0) γ := by
  haveI := h.setting_source.finiteDimensional
  haveI := h.setting.finiteDimensional
  haveI := h.setting_source.smooth
  haveI := h.setting.smooth
  haveI := h.setting.t2
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨σ, h1, h2, h3⟩ := h.exists_timelikeCurve_leaving
  have h4 := h1.comp_affine hinf one_pos 1
  have e1 : (fun s : ℝ ↦ 1 * s + 1) ⁻¹' Icc 0 1 = Icc (-1) 0 := by
    ext s; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨h5, h6⟩ <;> constructor <;> linarith
  rw [e1] at h4
  have h5 : MapsTo (fun s ↦ σ (1 * s + 1)) (Ico (-1) 0) (range ι) := fun s hs ↦
    h2 (mem_image_of_mem σ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  obtain ⟨γ, h6, h7⟩ := h.isIsometricMap.exists_lift h.finrank_eq h.isEmbedding.injective hinf h.contMDiff
    (h4.mono hinf Ico_subset_Icc_self ordConnected_Ico ⟨-1, by simp, -1 / 2, by norm_num, by norm_num⟩) h5
  have h8 : σ (1 * 0 + 1) ∉ range ι := by simpa using h3
  have hc : ContinuousOn (fun s ↦ σ (1 * s + 1)) (Icc (-1) 0) := h4.piecewise.continuousOn hinf ordConnected_Icc
  exact ⟨_, γ, h4, h6, h7, h8, futureInextendible_of_leaving h.contMDiff.continuous (by norm_num) hc h7 h8⟩

end Inverse

end Lorentz
