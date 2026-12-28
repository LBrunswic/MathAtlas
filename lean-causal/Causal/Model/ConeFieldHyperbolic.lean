import Causal.Cone.Hyperbolic
import Causal.Cone.Pullback
import Causal.Model.ConeFieldConstant

/-!
# A globally hyperbolic cone field which is not hyperbolic

Target `T-cone-hyperbolic`. No label of ETT is certified. Bernard–Suhr, arXiv 1512.08410, after Theorem 3:

> The conclusion of Theorem 3 is false if (GH2) is replaced by (GH3) without assuming that C has non empty interior. Any
> vector field admitting non trivial recurrence provides a counter-example.

A simpler one, without recurrence: the half lines of the horizontal field `∂_x` on the plane less the origin.

* `horizontalPair`: the closed cones `{v₁ > 0, v₂ = 0}` on `ℝ × ℝ`, no timelike vector; `horizontal_le_iff`: in any open set, `x ≤ y` iff the
  horizontal segment from `x` to `y` lies in it.
* **`originless_globallyHyperbolic_not_isHyperbolic`**: on the plane less the origin, this field has no full cone and no empty one,
  its causality is globally hyperbolic (causal, `J(p, q)` compact), and it is not hyperbolic: with `K`, `K'` the vertical segments
  `{±1} × [-1, 1]`, `J(K, K')` is the square less the horizontal axis. So tarentin cannot be dropped in
  `isHyperbolic_iff_globallyHyperbolic`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

/-- The horizontal half line. -/
def horizontalRay : Set (ℝ × ℝ) := {v | 0 < v.1 ∧ v.2 = 0}

theorem horizontalRay_isCone : IsCone horizontalRay :=
  ⟨fun _ _ hk hv ↦ ⟨mul_pos hk hv.1, by simp [hv.2]⟩, fun _ _ hv hw ↦ ⟨add_pos hv.1 hw.1, by simp [hv.2, hw.2]⟩⟩

theorem horizontalRay_isRegular : IsRegularCone horizontalRay := ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, fun _ h ↦ h.1⟩

theorem horizontalRay_union_zero : horizontalRay ∪ {0} = {v | 0 ≤ v.1 ∧ v.2 = 0} := by
  ext v
  constructor
  · rintro (h | rfl)
    exacts [⟨h.1.le, h.2⟩, ⟨le_rfl, rfl⟩]
  · rintro ⟨h1, h2⟩
    rcases h1.eq_or_lt with h | h
    exacts [Or.inr (Prod.ext h.symm h2), Or.inl ⟨h, h2⟩]

theorem isClosed_horizontalRay : IsClosed (horizontalRay ∪ {0}) := by
  rw [horizontalRay_union_zero]
  exact (isClosed_le continuous_const continuous_fst).inter (isClosed_eq continuous_snd continuous_const)

/-- The horizontal half lines on the plane, without timelike vector. -/
def horizontalPair : ConePair (ℝ × ℝ) (ℝ × ℝ) :=
  .ofClosed (constClosed horizontalRay horizontalRay_isCone (Or.inr horizontalRay_isRegular) isClosed_horizontalRay)

/-- In a set `W`, `x ≤ y` iff the horizontal segment from `x` to `y` is in `W`. -/
theorem horizontal_le_iff {W : Set (ℝ × ℝ)} {x y : ℝ × ℝ} : ConeLe horizontalPair.causal.withZero W x y ↔
    x.1 ≤ y.1 ∧ x.2 = y.2 ∧ ∀ s ∈ Icc x.1 y.1, (s, x.2) ∈ W := by
  constructor
  · rintro ⟨γ, a, b, hγ, rfl, rfl⟩
    have hinc : ∀ t ∈ Icc a b, (γ a).1 ≤ (γ t).1 ∧ (γ t).2 = (γ a).2 := fun t ht ↦ by
      have h1 := sub_mem_of_isLipCurve horizontalRay_isCone (Or.inr horizontalRay_isRegular) isClosed_horizontalRay
        (fun p hp ↦ hp) (hγ.subarc le_rfl ht.1 ht.2 (U' := W) fun s hs ↦ hγ.mem s ⟨hs.1, hs.2.trans ht.2⟩)
      rw [horizontalRay_union_zero] at h1
      exact ⟨sub_nonneg.1 h1.1, sub_eq_zero.1 h1.2⟩
    have hb := hinc b ⟨hγ.le, le_rfl⟩
    refine ⟨hb.1, hb.2.symm, fun s hs ↦ ?_⟩
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc hγ.le (continuous_fst.comp_continuousOn hγ.continuousOn) hs
    have h2 : γ t = (s, (γ a).2) := Prod.ext hts (hinc t ht).2
    exact h2 ▸ hγ.mem t ht
  · rintro ⟨h1, h2, h3⟩
    set S : Set (ℝ × ℝ) := {z | z.1 ∈ Icc x.1 y.1 ∧ z.2 = x.2} with hS
    have hSc : Convex ℝ S := by
      have : S = Icc x.1 y.1 ×ˢ {x.2} := by ext z; simp [hS]
      rw [this]; exact (convex_Icc _ _).prod (convex_singleton _)
    have hv : y - x ∈ horizontalRay ∪ {0} := by
      rw [horizontalRay_union_zero]; exact ⟨sub_nonneg.2 h1, sub_eq_zero.2 h2.symm⟩
    refine ⟨_, 0, 1, ((isTimeArc_segment (S := horizontalPair.causal.withZero) (fun _ ↦ hv) hSc (x := x) (y := y)
      ⟨⟨le_rfl, h1⟩, rfl⟩ ⟨⟨h1, le_rfl⟩, h2.symm⟩).isLipCurve).mono Subset.rfl fun z hz ↦ ?_, by simp, by simp⟩
    have : z = (z.1, x.2) := Prod.ext rfl hz.2
    rw [this]; exact h3 z.1 hz.1

/-- The plane less the origin. -/
def originlessPlane : Opens (ℝ × ℝ) := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The horizontal half lines on the plane less the origin. -/
def originlessPair : ConePair (ℝ × ℝ) originlessPlane := horizontalPair.onOpen originlessPlane

theorem originless_le_iff {x y : originlessPlane} : originlessPair.causality.le ⊤ x y ↔
    (x : ℝ × ℝ).1 ≤ (y : ℝ × ℝ).1 ∧ (x : ℝ × ℝ).2 = (y : ℝ × ℝ).2 ∧
      ∀ s ∈ Icc (x : ℝ × ℝ).1 (y : ℝ × ℝ).1, ((s, (x : ℝ × ℝ).2) : ℝ × ℝ) ≠ 0 := by
  have h := horizontalPair.onOpen_le_iff originlessPlane (U := ⊤) (x := x) (y := y)
  refine h.trans (horizontal_le_iff.trans ?_)
  have h1 : ∀ z : ℝ × ℝ, z ∈ Subtype.val '' ((⊤ : Opens originlessPlane) : Set originlessPlane) ↔ z ≠ 0 := fun z ↦
    ⟨fun ⟨w, _, hw⟩ ↦ hw ▸ w.2, fun hz ↦ ⟨⟨z, hz⟩, trivial, rfl⟩⟩
  simp only [h1]

/-- The cones are regular, and none is empty. -/
theorem originless_isRegular (x : originlessPlane) : IsRegularCone (coneAt originlessPair.causal.carrier x) := by
  obtain ⟨p, hp⟩ := horizontalRay_isRegular
  exact ⟨p.comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : originlessPlane → ℝ × ℝ) x), fun v hv ↦ hp _ hv⟩

theorem originless_globallyHyperbolic : originlessPair.causality.GloballyHyperbolic := by
  constructor
  · intro x y hxy hyx
    rw [originless_le_iff] at hxy hyx
    exact Subtype.ext (Prod.ext (hxy.1.antisymm hyx.1) hxy.2.1)
  · intro p q
    by_cases hpq : originlessPair.causality.le ⊤ p q
    · rw [Subtype.isCompact_iff]
      have h1 := originless_le_iff.1 hpq
      have : Subtype.val '' originlessPair.causality.diamond ⊤ p q =
          (fun s : ℝ ↦ ((s, (p : ℝ × ℝ).2) : ℝ × ℝ)) '' Icc (p : ℝ × ℝ).1 (q : ℝ × ℝ).1 := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hw' := Causality.mem_diamond.1 hw
          have h2 := originless_le_iff.1 hw'.1
          have h3 := originless_le_iff.1 hw'.2
          exact ⟨_, ⟨h2.1, h3.1⟩, Prod.ext rfl h2.2.1⟩
        · rintro ⟨s, hs, rfl⟩
          refine ⟨⟨(s, (p : ℝ × ℝ).2), h1.2.2 s hs⟩, Causality.mem_diamond.2 ⟨originless_le_iff.2 ⟨hs.1, rfl, fun r hr ↦
            h1.2.2 r ⟨hr.1, hr.2.trans hs.2⟩⟩, originless_le_iff.2 ⟨hs.2, h1.2.1, fun r hr ↦
              h1.2.2 r ⟨hs.1.trans hr.1, hr.2⟩⟩⟩, rfl⟩
      rw [this]
      exact isCompact_Icc.image (by fun_prop)
    · have : originlessPair.causality.diamond ⊤ p q = ∅ := eq_empty_of_forall_notMem fun z hz ↦ by
        have := Causality.mem_diamond.1 hz
        exact hpq (originlessPair.causality.le_trans this.1 this.2)
      rw [this]; exact isCompact_empty

/-- **Globally hyperbolic is not hyperbolic, without tarentin.** -/
theorem originless_globallyHyperbolic_not_isHyperbolic :
    originlessPair.causality.GloballyHyperbolic ∧ (∀ x, IsRegularCone (coneAt originlessPair.causal.carrier x)) ∧
      ¬ originlessPair.causal.IsHyperbolic := by
  refine ⟨originless_globallyHyperbolic, originless_isRegular, fun h ↦ ?_⟩
  -- the vertical segments
  have hK : ∀ c : ℝ, c ≠ 0 → IsCompact {z : originlessPlane | (z : ℝ × ℝ).1 = c ∧ (z : ℝ × ℝ).2 ∈ Icc (-1 : ℝ) 1} := by
    intro c hc
    rw [Subtype.isCompact_iff]
    have : Subtype.val '' {z : originlessPlane | (z : ℝ × ℝ).1 = c ∧ (z : ℝ × ℝ).2 ∈ Icc (-1 : ℝ) 1} = {c} ×ˢ Icc (-1 : ℝ) 1 := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hz
        exact ⟨⟨z, fun h0 ↦ hc (by rw [← show z.1 = c from hz.1, show z = 0 from h0]; rfl)⟩, hz, rfl⟩
    rw [this]
    exact isCompact_singleton.prod isCompact_Icc
  have hcomp := h.compactJ _ _ (hK (-1) (by norm_num)) (hK 1 one_ne_zero)
  have hcl := (Subtype.isCompact_iff.1 hcomp).isClosed
  -- the points `(0, h)`, `0 < h ≤ 1`, are in it
  have hmem : ∀ s ∈ Ioo (0 : ℝ) 1, ((0, s) : ℝ × ℝ) ∈ Subtype.val '' (originlessPair.causal.causality.Jplus ⊤
      {z : originlessPlane | (z : ℝ × ℝ).1 = -1 ∧ (z : ℝ × ℝ).2 ∈ Icc (-1 : ℝ) 1} ∩ originlessPair.causal.causality.Jminus ⊤
      {z : originlessPlane | (z : ℝ × ℝ).1 = 1 ∧ (z : ℝ × ℝ).2 ∈ Icc (-1 : ℝ) 1}) := by
    intro s hs
    have hne : ∀ r : ℝ, ((r, s) : ℝ × ℝ) ≠ 0 := fun r h0 ↦ hs.1.ne' (congrArg Prod.snd h0)
    have hsI : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.le⟩
    refine ⟨⟨(0, s), hne 0⟩, ⟨⟨⟨(-1, s), hne _⟩, ⟨rfl, hsI⟩, ?_⟩, ⟨⟨(1, s), hne _⟩, ⟨rfl, hsI⟩, ?_⟩⟩, rfl⟩
    · exact originless_le_iff.2 ⟨by norm_num, rfl, fun r _ ↦ hne r⟩
    · exact originless_le_iff.2 ⟨by norm_num, rfl, fun r _ ↦ hne r⟩
  have hlim : Tendsto (fun s : ℝ ↦ ((0, s) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (0, 0)) :=
    ((Continuous.prodMk_right (0 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨w, -, hw⟩ := hcl.mem_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs using hmem s hs)
  exact w.2 hw

end Causal
