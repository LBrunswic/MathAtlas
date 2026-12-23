import Lorentz.ExteriorOneConnected.Time

/-!
# Two timelike curves with a common clock, and their homotopies

Programme target T-loc-flrw-one-connected (`programme/roadmap.toml`; layer 3, model `flrw`), part 1: any time-oriented Lorentzian manifold with a continuous metric. **No label is marked.**

The common part of the proofs that a spacetime is future one-connected in `Lorentz.InteriorOneConnected` and `Lorentz.FlrwOneConnected`; `Lorentz.ExteriorOneConnected` uses the last statement only.

* `exists_rate_of_deriv_pos`: a function whose one-sided derivatives are positive, on closed pieces, increases at a rate bounded below.
* **`TimeOrientation.exists_timelikeHomotopic_clock`**: let `f : M → ℝ` be of class C^k, with a positive differential on the future timelike vectors. Every future-directed timelike curve `c` over `[0, 1]` is
  timelike homotopic, by a change of time, to one along which `f` is affine in `s`.
* **`TimeOrientation.isFutureOneConnected_of_clock`**: so it is enough to join two curves with the same ends along which `f` is the same function of `s`.
* **`TimeOrientation.timelikeHomotopic_of_segments`**: to join them, it is enough to have a continuous family of curves between them that are timelike segments wherever
  the two given ones are. The corners need no other care.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the metric continuous, the spacetime time-oriented | ✓ carried; no separation axiom, no dimension |
| curves piecewise of class C^k, `k ≠ 0` a natural number or `∞` | ✓ carried; for `timelikeHomotopic_of_segments` the analytic class too |
| `f` of class C^k on the whole manifold, `df(v) > 0` for every future timelike `v` | ✓ carried, by the two statements with a clock; `t` in `Lorentz.FlrwOneConnected`, `-r` in the Schwarzschild interior |

## SCOPE (disclosed)

* The angle, used as a clock in the Schwarzschild exterior, does not increase along all timelike curves: `exists_timelikeHomotopic_clock` does not apply there.
* That curves with a common clock can be joined is a hypothesis of `isFutureOneConnected_of_clock`: it depends on the spacetime.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

/-- **Positive one-sided derivatives give a rate**: if on each side of each time of `[a, b]` there is a closed piece on which `h` is of class C¹ with a positive derivative, then
`h(t) - h(s) ≥ κ (t - s)` for `s ≤ t` in `[a, b]`, for some `κ > 0`. -/
theorem exists_rate_of_deriv_pos {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hl : ∀ t ∈ Ioc a b, ∃ x ∈ Ico a t, ContDiffOn ℝ 1 h (Icc x t) ∧ ∀ s ∈ Icc x t, 0 < derivWithin h (Icc x t) s)
    (hr : ∀ t ∈ Ico a b, ∃ x ∈ Ioc t b, ContDiffOn ℝ 1 h (Icc t x) ∧ ∀ s ∈ Icc t x, 0 < derivWithin h (Icc t x) s) :
    ∃ κ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → κ * (t - s) ≤ h t - h s := by
  let Q : ℝ → ℝ → Prop := fun x y ↦ ∃ κ > 0, ∀ s ∈ Icc x y, ∀ t ∈ Icc x y, s ≤ t → κ * (t - s) ≤ h t - h s
  have hsub : ∀ {x y x' y' : ℝ}, Icc x' y' ⊆ Icc x y → Q x y → Q x' y' := fun hs ⟨κ, h1, h2⟩ ↦ ⟨κ, h1, fun s hs' t ht ↦ h2 s (hs hs') t (hs ht)⟩
  -- on a piece, the least value of the derivative
  have key : ∀ x y, x < y → ContDiffOn ℝ 1 h (Icc x y) → (∀ s ∈ Icc x y, 0 < derivWithin h (Icc x y) s) → Q x y := fun x y hxy h1 h2 ↦ by
    obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hxy.le) (h1.continuousOn_derivWithin (uniqueDiffOn_Icc hxy) le_rfl)
    refine ⟨derivWithin h (Icc x y) z, h2 z hz, (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv h1.continuousOn ((h1.differentiableOn one_ne_zero).mono interior_subset) fun w hw ↦ ?_⟩
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hw)]
    exact hmin (interior_subset hw)
  refine interval_induction (Q := Q) hab ?_ (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rintro x y z - hxy hyz - ⟨κ, h1, h2⟩ ⟨κ', h1', h2'⟩
    refine ⟨min κ κ', lt_min h1 h1', fun s hs t ht hst ↦ ?_⟩
    have e1 := fun {w : ℝ} (hw : 0 ≤ w) ↦ mul_le_mul_of_nonneg_right (min_le_left κ κ') hw
    have e2 := fun {w : ℝ} (hw : 0 ≤ w) ↦ mul_le_mul_of_nonneg_right (min_le_right κ κ') hw
    rcases le_total t y with h | h
    · exact (e1 (sub_nonneg.2 hst)).trans (h2 s ⟨hs.1, hst.trans h⟩ t ⟨ht.1, h⟩ hst)
    · rcases le_total y s with h' | h'
      · exact (e2 (sub_nonneg.2 hst)).trans (h2' s ⟨h', hs.2⟩ t ⟨h, ht.2⟩ hst)
      · linarith [h2 s ⟨hs.1, h'⟩ y ⟨hxy.le, le_rfl⟩ h', h2' y ⟨le_rfl, hyz.le⟩ t ⟨h, ht.2⟩ h, e1 (sub_nonneg.2 h'), e2 (sub_nonneg.2 h)]
  · obtain ⟨x, hx, h1, h2⟩ := hl t ht
    exact ⟨x, hx, fun y hy ↦ hsub (Icc_subset_Icc hy.1 le_rfl) (key x t hx.2 h1 h2)⟩
  · obtain ⟨x, hx, h1, h2⟩ := hr t ht
    exact ⟨x, hx, fun y hy ↦ hsub (Icc_subset_Icc le_rfl hy.2) (key t x hx.1 h1 h2)⟩

namespace TimeOrientation

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M}
  {τ : TimeOrientation g} {k : ℕ∞} {f : M → ℝ}

/-- Along a future-directed timelike curve over `[0, 1]`, a function with a positive differential on the future timelike vectors increases at a rate bounded below. -/
theorem IsPiecewiseTimelike.exists_rate (hk : k ≠ 0) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k f)
    (hpos : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), τ.IsFutureTimelike v → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v) {c : ℝ → M} (hc : τ.IsPiecewiseTimelike k (Icc 0 1) c) :
    ∃ κ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → κ * (t - s) ≤ f (c t) - f (c s) := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  have key : ∀ {x y : ℝ}, x < y → τ.IsTimelikeSegment k c x y → ContDiffOn ℝ 1 (fun s ↦ f (c s)) (Icc x y) ∧ ∀ s ∈ Icc x y, 0 < derivWithin (fun s ↦ f (c s)) (Icc x y) s :=
    fun {x y} hxy h ↦ by
      refine ⟨(contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn h.1)).of_le (ENat.one_le_iff_ne_zero_withTop.2 hk'), fun s hs ↦ ?_⟩
      have h1 := velocityOn_map (E := E) (E' := ℝ) (hf.mdifferentiable hk' (c s)) ((h.1 s hs).mdifferentiableWithinAt hk') (uniqueDiffOn_Icc hxy s hs)
      rw [velocityOn_eq_derivWithin] at h1
      exact h1 ▸ hpos _ _ (h.2 s hs)
  exact exists_rate_of_deriv_pos zero_lt_one (fun t ht ↦ (hc.left t (Ioc_subset_Icc_self ht) 0 (by simp) ht.1).imp fun x hx ↦ ⟨hx.1, key hx.1.2 hx.2⟩)
    fun t ht ↦ (hc.right t (Ico_subset_Icc_self ht) 1 (by simp) ht.2).imp fun x hx ↦ ⟨hx.1, key hx.1.1 hx.2⟩

/-- **A curve can be given a clock as its time**: `f` is of class C^k with a positive differential on the future timelike vectors. A future-directed timelike curve `c` over `[0, 1]` is timelike homotopic with
fixed ends to one, `c'`, with `f(c'(s)) = f(c(0)) + (f(c(1)) - f(c(0))) s`. -/
theorem exists_timelikeHomotopic_clock (hk : k ≠ 0) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k f)
    (hpos : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), τ.IsFutureTimelike v → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v) {c : ℝ → M} (hc : τ.IsFutureDirectedCurve k (Icc 0 1) c) :
    ∃ c' : ℝ → M, τ.TimelikeHomotopic k c c' ∧ ∀ s ∈ Icc (0 : ℝ) 1, f (c' s) = f (c 0) + (f (c 1) - f (c 0)) * s := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  have hc' := ((isFutureDirectedCurve_iff hk').1 hc).2
  obtain ⟨κ, hκ0, hκ⟩ := hc'.exists_rate hk hf hpos
  have hL : 0 < f (c 1) - f (c 0) := by have := hκ 0 (by simp) 1 (by simp) zero_le_one; linarith
  set L := f (c 1) - f (c 0)
  have hpw : IsPiecewiseContMDiff ℝ k (Icc 0 1) fun s ↦ (f (c s) - f (c 0)) / L :=
    hc'.isPiecewiseContMDiff.map_contMDiffOn (U := univ) (ψ := fun x ↦ (f x - f (c 0)) / L)
      ((contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ k fun z : ℝ ↦ (z - f (c 0)) / L)).comp hf).contMDiffOn (mapsTo_univ _ _)
  obtain ⟨σ, s1, s2, s3, s4, κ', hκ', s5⟩ := exists_inverse_time hk hpw (div_pos hκ0 hL) (fun s hs t ht hst ↦ by
    have := hκ s hs t ht hst
    rw [← sub_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hL]; linarith) (by simp) (div_self hL.ne')
  refine ⟨fun s ↦ c (σ s), timelikeHomotopic_comp_time hk' hc s1 hκ' s5 s2 s3, fun s hs ↦ ?_⟩
  have := (div_eq_iff hL.ne').1 (s4 s hs).2
  linarith

/-- **Future one-connected, by curves with a common clock**: it is enough that two future-directed timelike curves over `[0, 1]` with the same ends, along which `f` is the same function of `s`, are timelike
homotopic. -/
theorem isFutureOneConnected_of_clock (hk : k ≠ 0) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k f)
    (hpos : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), τ.IsFutureTimelike v → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v)
    (H : ∀ c₀ c₁ : ℝ → M, τ.IsFutureDirectedCurve k (Icc 0 1) c₀ → τ.IsFutureDirectedCurve k (Icc 0 1) c₁ → c₀ 0 = c₁ 0 → c₀ 1 = c₁ 1 →
      (∀ s ∈ Icc (0 : ℝ) 1, f (c₀ s) = f (c₁ s)) → τ.TimelikeHomotopic k c₀ c₁) : τ.IsFutureOneConnected k := by
  rintro p q c₀ c₁ h0 h0p h0q h1 h1p h1q
  obtain ⟨c₀', k0, l0⟩ := exists_timelikeHomotopic_clock hk hf hpos h0
  obtain ⟨c₁', k1, l1⟩ := exists_timelikeHomotopic_clock hk hf hpos h1
  have ha := h0p.trans h1p.symm
  have hb := h0q.trans h1q.symm
  exact (k0.trans (H c₀' c₁' k0.2.1 k1.2.1 (k0.2.2.1.symm.trans (ha.trans k1.2.2.1)) (k0.2.2.2.1.symm.trans (hb.trans k1.2.2.2.1)) fun s hs ↦ by
    rw [l0 s hs, l1 s hs, ha, hb])).trans k1.symm

/-- **A family of curves that keeps the common timelike segments is a timelike homotopy**: `G` is continuous on `[0, 1]²`, has fixed ends, joins `c₀` to `c₁`, and `G u` is a timelike segment over `[x, y]`
whenever `c₀` and `c₁` are. -/
theorem timelikeHomotopic_of_segments {n : ℕ∞ω} (hn : n ≠ 0) {c₀ c₁ : ℝ → M} (h0 : τ.IsFutureDirectedCurve n (Icc 0 1) c₀) (h1 : τ.IsFutureDirectedCurve n (Icc 0 1) c₁) {G : ℝ → ℝ → M}
    (hG : ContinuousOn (uncurry G) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hseg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ {x y : ℝ}, x < y → Icc x y ⊆ Icc 0 1 → τ.IsTimelikeSegment n c₀ x y → τ.IsTimelikeSegment n c₁ x y → τ.IsTimelikeSegment n (G u) x y)
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, G u 0 = c₀ 0) (hb : ∀ u ∈ Icc (0 : ℝ) 1, G u 1 = c₀ 1) (e0 : EqOn (G 0) c₀ (Icc 0 1)) (e1 : EqOn (G 1) c₁ (Icc 0 1)) : τ.TimelikeHomotopic n c₀ c₁ := by
  have h0' := (isFutureDirectedCurve_iff hn).1 h0
  have h1' := ((isFutureDirectedCurve_iff hn).1 h1).2
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨h0, h1, (ha 1 i1).symm.trans (e1 (by simp)), (hb 1 i1).symm.trans (e1 i1), G, hG, fun u hu ↦ ?_, ha, hb, e0, e1⟩
  refine (isFutureDirectedCurve_iff hn).2 ⟨h0'.1, ordConnected_Icc, fun t ht r hr hrt ↦ ?_, fun t ht r hr hrt ↦ ?_⟩
  · obtain ⟨x, hx, k0⟩ := h0'.2.left t ht r hr hrt
    obtain ⟨y, hy, k1⟩ := h1'.left t ht r hr hrt
    have h3 : max x y < t := max_lt hx.2 hy.2
    exact ⟨max x y, ⟨hx.1.trans (le_max_left _ _), h3⟩, hseg u hu h3 (Icc_subset_Icc (hr.1.trans (hx.1.trans (le_max_left _ _))) ht.2)
      (k0.mono hn (le_max_left _ _) h3 le_rfl) (k1.mono hn (le_max_right _ _) h3 le_rfl)⟩
  · obtain ⟨x, hx, k0⟩ := h0'.2.right t ht r hr hrt
    obtain ⟨y, hy, k1⟩ := h1'.right t ht r hr hrt
    have h3 : t < min x y := lt_min hx.1 hy.1
    exact ⟨min x y, ⟨h3, (min_le_left _ _).trans hx.2⟩, hseg u hu h3 (Icc_subset_Icc ht.1 ((min_le_left _ _).trans (hx.2.trans hr.2)))
      (k0.mono hn le_rfl h3 (min_le_left _ _)) (k1.mono hn le_rfl h3 (min_le_right _ _))⟩

end TimeOrientation

end Lorentz
