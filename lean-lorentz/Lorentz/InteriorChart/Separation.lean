import Lorentz.InteriorCompact

/-!
# Step 1.5 of Theorem 4.11: `I⁺(γ(-μ))` is timelike separated from `γ(x₀⁻)` by a neighbourhood of `K̄`

Programme target T-loc-schw-interior-chart (`programme/roadmap.toml`; layer 3, model `schwarzschild`). **No label is marked.** Source: Sbierski, arXiv 1507.00601, proof of
`schwthm:Inex` (Theorem 4.11), `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`.

Step 1.5, `:1772–1825`. No chart and no extension here: everything is in `M_int`.

* `TimeOrientation.IsPiecewiseTimelike.exists_concat`: two timelike curves over `[0, 1]`, one after the other, over `[0, 1]`.
* `exists_intIso_dist_lt`: two points of the same radius, near each other, are exchanged by an isometry that moves every point little.
* **`exists_forall_meets`**: Step 1.5, for every open neighbourhood `W` of `K̄` and every `w₀ ≪ γ(a)`. `exists_forall_meets_instance`: a radial line.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `γ` a timelike curve of `M_int` over `[-1, 0[` with `r → 0` | ✓ carried, future-directed; ⚠ weakened: class C^n, `n ≠ 0`, the class of the curves that meet `W` |
| `U`, the open neighbourhood of `K̄` of Step 1.4 | ⚠ weakened: any open `W ⊇ K̄` |
| `γ(x₀⁻)`, `x₀⁻ < y₀⁻ < y₀⁺ < 0` | ⚠ weakened: any `w₀ ≪ γ(a)`; `-1 ≤ a < b < 0` |
| the extension `ι` | ⚠ weakened: not used |

## SCOPE (disclosed)

* The distance of `M_int ⊆ ℝ × ℝ × S^{d-1}` is the maximum of the distances of `t`, `r` and `θ`, with the chord of the sphere; that of the print, `:1777`, is the sum, with the angle.
  Here the bounds on `|Δt|` and on the angle are all `δ/2`, so `< δ` for the isometry. With the sum the isometry must move `t` and `θ` by less than `δ/2` each.
* The curves are future-directed, from `w₀` to `z`, where the print runs them to the past.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function InnerProductGeometry
open scoped Manifold ContDiff Lorentz.WarpedProduct

noncomputable section

namespace Lorentz

universe u v

/-- **Two timelike curves over `[0, 1]`, one after the other**, as a curve over `[0, 1]`, with the union of their images. -/
theorem TimeOrientation.IsPiecewiseTimelike.exists_concat {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M} {τ : TimeOrientation g} {n : ℕ∞ω} (hn : n ≠ 0) {c₁ c₂ : ℝ → M} (h₁ : τ.IsPiecewiseTimelike n (Icc 0 1) c₁)
    (h₂ : τ.IsPiecewiseTimelike n (Icc 0 1) c₂) (h : c₁ 1 = c₂ 0) :
    ∃ c : ℝ → M, τ.IsPiecewiseTimelike n (Icc 0 1) c ∧ c 0 = c₁ 0 ∧ c 1 = c₂ 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, (∃ t ∈ Icc (0 : ℝ) 1, c s = c₁ t) ∨ ∃ t ∈ Icc (0 : ℝ) 1, c s = c₂ t := by
  have a1 : (fun s : ℝ ↦ 2 * s + 0) ⁻¹' Icc 0 1 = Icc 0 (1 / 2) := by
    ext s; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have a2 : (fun s : ℝ ↦ 2 * s + (-1)) ⁻¹' Icc 0 1 = Icc (1 / 2) 1 := by
    ext s; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h3 := h₁.comp_affine hn two_pos 0
  have h4 := h₂.comp_affine hn two_pos (-1)
  rw [a1] at h3; rw [a2] at h4
  let c : ℝ → M := fun s ↦ if s ≤ 1 / 2 then c₁ (2 * s + 0) else c₂ (2 * s + (-1))
  have e1 : EqOn c (fun s ↦ c₁ (2 * s + 0)) (Icc 0 (1 / 2)) := fun s hs ↦ if_pos hs.2
  have e2 : EqOn c (fun s ↦ c₂ (2 * s + (-1))) (Icc (1 / 2) 1) := fun s hs ↦ by
    rcases hs.1.eq_or_lt with h5 | h5
    · subst h5
      refine (if_pos le_rfl).trans ?_
      norm_num
      exact h
    · exact if_neg (not_le.2 h5)
  have h5 := (h3.congr e1).union (h4.congr e2) (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h5
  refine ⟨c, h5, (e1 (by constructor <;> norm_num)).trans (by norm_num), (e2 (by constructor <;> norm_num)).trans (by norm_num), fun s hs ↦ ?_⟩
  rcases le_total s (1 / 2) with h6 | h6
  · exact .inl ⟨2 * s + 0, ⟨by linarith [hs.1], by linarith⟩, e1 ⟨hs.1, h6⟩⟩
  · exact .inr ⟨2 * s + (-1), ⟨by linarith, by linarith [hs.2]⟩, e2 ⟨h6, hs.2⟩⟩

namespace Schwarzschild

variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] {n : ℕ∞ω} {γ : ℝ → Interior d m} {a b : ℝ}

omit hm in
/-- **A translation of `t` with a rotation that moves the points little** (`:1820–1824`): if `r(z) = r(z')`, `θ(z)` and `θ(z')` are at an angle less than `η` and `|t(z') - t(z)| < η`, there is
an isometry of `M_int` that sends `z` to `z'` and moves every point by less than `η`, for the distance of `M_int ⊆ ℝ × ℝ × S^{d-1}`, the maximum of the three distances. -/
theorem exists_intIso_dist_lt {η : ℝ} {z z' : Interior d m} (hr : z.1.1.2 = z'.1.1.2) (hθ : angle (z.2 : EuclideanSpace ℝ (Fin d)) z'.2 < η) (ht : |z'.1.1.1 - z.1.1.1| < η) :
    ∃ (s : ℝ) (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)), intIso m 1 s A z = z' ∧ ∀ x, dist (intIso m 1 s A x) x < η := by
  obtain ⟨A, -, h1, h2⟩ := exists_rotation_sph z.2 z'.2
  have hη : 0 < η := (abs_nonneg _).trans_lt ht
  refine ⟨z'.1.1.1 - z.1.1.1, A, Prod.ext (Subtype.ext ?_) h1, fun x ↦ ?_⟩
  · rw [(intIso_apply 1 _ A z).1, hr]
    exact Prod.ext (by simp) rfl
  · rw [Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Subtype.dist_eq, (intIso_apply 1 _ A x).1, (intIso_apply 1 _ A x).2, Prod.dist_eq, max_lt_iff]
    refine ⟨⟨?_, by simpa using hη⟩, ?_⟩
    · rw [Real.dist_eq]; simpa using ht
    · rw [dist_eq_norm]
      exact (norm_sub_le_angle (norm_eq_of_mem_sphere (sphEquiv A x.2)) (norm_eq_of_mem_sphere x.2)).trans_lt ((h2 x.2).trans_lt hθ)

/-- **Step 1.5** (`:1772–1825`): let `W` be an open neighbourhood of the closure of `K = sepSet γ a b` and `w₀ ≪ γ(a)`. There is `-μ ∈ ]b, 0[` such that every future-directed timelike curve from `w₀`
to a point of `I⁺(γ(-μ))` meets `W`: an isometry that moves the points by less than `δ` sends its end on `γ(]b, 0[)`, and keeps its start in `I⁻(γ(a))`, so the image meets `K`. -/
theorem exists_forall_meets (hn : n ≠ 0) (hγ : (intTime d m).IsPiecewiseTimelike n (Ico (-1) 0) γ) (hr : Tendsto (fun s ↦ (γ s).1.1.2) (𝓝[<] 0) (𝓝 0)) (ha : -1 ≤ a) (hab : a < b)
    (hb : b < 0) {W : Set (Interior d m)} (hW : IsOpen W) (hK : closure (sepSet γ a b) ⊆ W) {w₀ : Interior d m} (hw₀ : (intTime d m).causality.lt ⊤ w₀ (γ a)) :
    ∃ μ, -μ ∈ Ioo b 0 ∧ ∀ z, (intTime d m).causality.lt ⊤ (γ (-μ)) z → ∀ c : ℝ → Interior d m, (intTime d m).IsPiecewiseTimelike n (Icc 0 1) c → c 0 = w₀ → c 1 = z →
      ∃ s ∈ Icc (0 : ℝ) 1, c s ∈ W := by
  have hbI : b ∈ Ico (-1 : ℝ) 0 := ⟨ha.trans hab.le, hb⟩
  -- `δ`
  obtain ⟨δ₁, hδ₁, h1⟩ := (isCompact_closure_sepSet (a := a) hn hγ hbI).exists_thickening_subset_open hW hK
  obtain ⟨δ₂, hδ₂, h2⟩ := _root_.Metric.isOpen_iff.1 ((intTime d m).causality.isOpen_lt_left ⊤ (γ a)) w₀ hw₀
  set δ := min δ₁ δ₂ with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
  have hrp := rPlus_pos (d := d) (m := m)
  obtain ⟨r', hr', h3⟩ := int_exists_reach_lt (d := d) (m := m) (half_pos hδ0) (half_pos hrp) (half_lt_self hrp)
  obtain ⟨s₁, hs₁, hs₁r⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsLT hb)).and (hr.eventually (gt_mem_nhds hr'.1))).exists
  refine ⟨-s₁, by rwa [neg_neg], fun z hz c hc hc0 hc1 ↦ ?_⟩
  rw [neg_neg] at hz
  have hs₁I : s₁ ∈ Ico (-1 : ℝ) 0 := ⟨hbI.1.trans hs₁.1.le, hs₁.2⟩
  -- the time `s₀` at which `γ` has the radius of `z`
  have hzr := (int_lt_of_lt hz).1
  obtain ⟨s₂, hs₂, hs₂r⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsLT hs₁.2)).and (hr.eventually (gt_mem_nhds z.1.2.1))).exists
  have hcont : ContinuousOn (fun s ↦ (γ s).1.1.2) (Ico (-1) 0) :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).comp_continuousOn (hγ.continuousOn hn)
  obtain ⟨s₀, hs₀, hs₀r⟩ : z.1.1.2 ∈ (fun s ↦ (γ s).1.1.2) '' Icc s₁ s₂ :=
    intermediate_value_Icc' hs₂.1.le (hcont.mono fun x hx ↦ ⟨hs₁I.1.trans hx.1, hx.2.trans_lt hs₂.2⟩) ⟨hs₂r.le, hzr.le⟩
  have hs₀r : (γ s₀).1.1.2 = z.1.1.2 := hs₀r
  have hs₀1 : s₁ < s₀ := lt_of_le_of_ne hs₀.1 fun h ↦ hzr.ne (by rw [← hs₀r, ← h])
  have hs₀I : s₀ ∈ Ico (-1 : ℝ) 0 := ⟨hs₁I.1.trans hs₀.1, hs₀.2.trans_lt hs₂.2⟩
  -- the isometry
  have k1 := h3 ((intTime d m).causality.le_of_lt hz) hs₁r.le
  have k2 := h3 ((intTime d m).causality.le_of_lt (hγ.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hs₁I hs₀I hs₀1)) hs₁r.le
  obtain ⟨s, A, hG, hGd⟩ := exists_intIso_dist_lt (η := δ) (z := z) (z' := γ s₀) hs₀r.symm
    (by
      have := angle_le_angle_add_angle (z.2 : EuclideanSpace ℝ (Fin d)) (γ s₁).2 (γ s₀).2
      rw [angle_comm (z.2 : EuclideanSpace ℝ (Fin d)) (γ s₁).2] at this
      linarith [k1.1, k2.1])
    (by
      have e := abs_sub_le (γ s₀).1.1.1 (γ s₁).1.1.1 z.1.1.1
      rw [abs_sub_comm (γ s₁).1.1.1] at e
      linarith [k1.2, k2.2])
  -- the deformed curve, run backwards
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hc' : (intTime d m).IsPiecewiseTimelike n (Icc 0 1) fun u ↦ intIso m 1 s A (c u) :=
    ((TimeOrientation.isFutureDirectedCurve_iff hn).1 (intIso_isFutureDirectedCurve 1 s A hn ((TimeOrientation.isFutureDirectedCurve_iff hn).2 ⟨⟨0, i0, 1, i1, zero_ne_one⟩, hc⟩))).2
  have hback := (hc'.reverse hn).comp_add hn (-1)
  have hI : (fun u : ℝ ↦ u + (-1)) ⁻¹' (-Icc 0 1) = Icc 0 1 := by
    ext u; simp only [mem_preimage, Set.mem_neg, mem_Icc]; constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> linarith
  rw [hI] at hback
  obtain ⟨u, hu, hu'⟩ := sepSet_timelikeSeparated hn hγ ha hab hb _
    ((Metric.isPiecewiseTimelikeCurve_iff (intTime d m) hn).2 ⟨⟨0, i0, 1, i1, zero_ne_one⟩, .inr hback⟩)
    ⟨s₀, ⟨hs₁.1.trans hs₀1, hs₀I.2⟩, by simp [hc1, hG]⟩
    (by
      change (intTime d m).causality.lt ⊤ (intIso m 1 s A (c (-(1 + (-1))))) (γ a)
      rw [show -(1 + (-1) : ℝ) = 0 by norm_num, hc0]
      exact h2 ((hGd w₀).trans_le (min_le_right _ _)))
  refine ⟨-(u + (-1)), ⟨by linarith [hu.2], by linarith [hu.1]⟩, h1 (_root_.Metric.mem_thickening_iff.2 ⟨_, subset_closure hu', ?_⟩)⟩
  rw [dist_comm]; exact (hGd _).trans_le (min_le_left _ _)

/-- **An instance of Step 1.5**: `γ(s) = (0, -s r₊/2, θ)`, `a = -1/2`, `b = -1/4`, `w₀ = γ(-3/4)`. `K` is not empty, for every open `W` that contains its closure there is `μ` as in the theorem, and there are
timelike curves from `w₀` to points of `I⁺(γ(-μ))`. -/
theorem exists_forall_meets_instance (θ : Sph d) : ∃ γ : ℝ → Interior d m, (sepSet γ (-1 / 2) (-1 / 4)).Nonempty ∧ ∀ W : Set (Interior d m), IsOpen W → closure (sepSet γ (-1 / 2) (-1 / 4)) ⊆ W →
    ∃ μ, -μ ∈ Ioo (-1 / 4) 0 ∧ (∃ z, (intTime d m).causality.lt ⊤ (γ (-μ)) z ∧ ∃ c : ℝ → Interior d m, (intTime d m).IsPiecewiseTimelike 1 (Icc 0 1) c ∧ c 0 = γ (-3 / 4) ∧ c 1 = z) ∧
      ∀ z, (intTime d m).causality.lt ⊤ (γ (-μ)) z → ∀ c : ℝ → Interior d m, (intTime d m).IsPiecewiseTimelike 1 (Icc 0 1) c → c 0 = γ (-3 / 4) → c 1 = z → ∃ s ∈ Icc (0 : ℝ) 1, c s ∈ W := by
  obtain ⟨γ, hγ, hr, h⟩ := sepSet_instance (m := m) θ
  have hγ := hγ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hlt : ∀ {s s' : ℝ}, s ∈ Ico (-1 : ℝ) 0 → s' ∈ Ico (-1 : ℝ) 0 → s < s' → (intTime d m).causality.lt ⊤ (γ s) (γ s') := fun hs hs' h ↦
    hγ.lt_of_lt one_ne_zero (W := ⊤) (fun _ _ ↦ trivial) hs hs' h
  refine ⟨γ, ⟨_, (h (-1 / 2) (-1 / 4) (by norm_num) (by norm_num) (by norm_num)).1⟩, fun W hW hK ↦ ?_⟩
  obtain ⟨μ, hμ, h1⟩ := exists_forall_meets one_ne_zero hγ hr (by norm_num) (by norm_num) (by norm_num) hW hK (hlt (s := -3 / 4) (by norm_num) (by norm_num) (by norm_num))
  have hμI : -μ ∈ Ico (-1 : ℝ) 0 := ⟨by linarith [hμ.1], hμ.2⟩
  have hμI' : -μ / 2 ∈ Ico (-1 : ℝ) 0 := ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
  obtain ⟨c, hc, -, hc0, hc1⟩ := (TimeOrientation.causality_lt_iff_exists_curveOn_Icc (n := 1) one_ne_zero zero_lt_one).1
    (hlt (s := -3 / 4) (by norm_num) hμI' (by linarith [hμ.1]))
  exact ⟨μ, hμ, ⟨γ (-μ / 2), hlt hμI hμI' (by linarith [hμ.2]), c, hc, hc0, hc1⟩, h1⟩

end Schwarzschild
end Lorentz
