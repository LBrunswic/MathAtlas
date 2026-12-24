import Causal.Cone.Local
import Causal.Model.ConeFieldConstant
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Local closedness: a discontinuous cone field, and a singular one where it fails

Target `T-cone-local-closedness`. No label of ETT is certified.

* `ClosedConeField.enlargeOn`: `C` everywhere and the wider `D` on a closed set `F` is a closed cone field.
* **`jumpPair F`** on `ℝ × F`: `‖dx‖ ≤ dt` for `t < 0` and `‖dx‖ ≤ 2 dt` for `t ≥ 0`, with timelike cone `‖dx‖ < dt`. The cones
  jump at `t = 0` (`jumpPair_not_continuous`: the vector `(1, 3/2 u)`, interior to the cones at `t ≥ 0`, is in no cone at
  `t < 0`), and local limits are related (`jumpPair_localLimits`).
* `edgePair F`: the cones `‖dx‖ ≤ dt` for `t ≥ 0` and empty for `t < 0`: degenerate points are allowed
  (`edgePair_localLimits`).
* **`not_localLimits_fullOn_wiggle`**: on the plane, the full cone at the points of the closed set
  `{(x, x cos (π / x)) : x ≥ 0}`, a curve, and the empty cone elsewhere is a closed cone field whose causality has unrelated local
  limits at the origin: the curve has infinite length there. So the hypothesis « no singular point » cannot be dropped.

## SCOPE (disclosed)

* The failure is shown at one singular point of one field. Closedness may hold at other singular points.
* That field has no timelike vector. Open cones nowhere empty do not help, by hand: on `ℝ × ℝ²` take Minkowski's cones, with the full
  closed cone at the points `(0, z)`, `z` in the same set. The time is non-decreasing along causal curves, so one that starts and ends at
  time `0` stays in the set.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Causal

universe u v

section Enlarge

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- The cones of `C`, enlarged to those of `D` at the points of a closed set `F`. -/
def ClosedConeField.enlargeOn (C D : ClosedConeField E M) (h : C.carrier ⊆ D.carrier) {F : Set M} (hF : IsClosed F) :
    ClosedConeField E M where
  carrier := C.carrier ∪ {p | p.1 ∈ F ∧ p ∈ D.carrier}
  isCone x := by
    by_cases hx : x ∈ F
    · have : coneAt (C.carrier ∪ {p | p.1 ∈ F ∧ p ∈ D.carrier}) x = coneAt D.carrier x :=
        Subset.antisymm (fun v hv ↦ hv.elim (fun hv ↦ h hv) fun hv ↦ hv.2) fun v hv ↦ Or.inr ⟨hx, hv⟩
      rw [this]; exact D.isCone x
    · have : coneAt (C.carrier ∪ {p | p.1 ∈ F ∧ p ∈ D.carrier}) x = coneAt C.carrier x :=
        Subset.antisymm (fun v hv ↦ hv.elim id fun hv ↦ absurd hv.1 hx) fun v hv ↦ Or.inl hv
      rw [this]; exact C.isCone x
  full_or_regular x := by
    by_cases hx : x ∈ F
    · have : coneAt (C.carrier ∪ {p | p.1 ∈ F ∧ p ∈ D.carrier}) x = coneAt D.carrier x :=
        Subset.antisymm (fun v hv ↦ hv.elim (fun hv ↦ h hv) fun hv ↦ hv.2) fun v hv ↦ Or.inr ⟨hx, hv⟩
      rw [this]; exact D.full_or_regular x
    · have : coneAt (C.carrier ∪ {p | p.1 ∈ F ∧ p ∈ D.carrier}) x = coneAt C.carrier x :=
        Subset.antisymm (fun v hv ↦ hv.elim id fun hv ↦ absurd hv.1 hx) fun v hv ↦ Or.inl hv
      rw [this]; exact C.full_or_regular x
  isClosed := by
    have : C.carrier ∪ {p | p.1 ∈ F ∧ p ∈ D.carrier} ∪ zeroVec E M =
        (C.carrier ∪ zeroVec E M) ∪ (TotalSpace.proj ⁻¹' F ∩ (D.carrier ∪ zeroVec E M)) := by
      ext p
      constructor
      · rintro ((hp | hp) | hp)
        exacts [Or.inl (Or.inl hp), Or.inr ⟨hp.1, Or.inl hp.2⟩, Or.inl (Or.inr hp)]
      · rintro ((hp | hp) | ⟨h1, hp | hp⟩)
        exacts [Or.inl (Or.inl hp), Or.inr hp, Or.inl (Or.inr ⟨h1, hp⟩), Or.inr hp]
    rw [this]
    exact C.isClosed.union ((hF.preimage (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E)))).inter D.isClosed)

/-- The enlarged field is regular where `D` is. -/
theorem ClosedConeField.enlargeOn_isRegular {C D : ClosedConeField E M} (h : C.carrier ⊆ D.carrier) {F : Set M}
    (hF : IsClosed F) {x : M} (hD : IsRegularCone (coneAt D.carrier x)) :
    IsRegularCone (coneAt (C.enlargeOn D h hF).carrier x) :=
  hD.mono fun _ hv ↦ hv.elim (fun hv ↦ h hv) fun hv ↦ hv.2

end Enlarge

/-! ### Cones that jump -/

section Jump

variable (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- The half space `t ≥ 0`. -/
theorem isClosed_halfSpace : IsClosed {x : ℝ × F | 0 ≤ x.1} := isClosed_le continuous_const continuous_fst

/-- **Cones that jump at `t = 0`**: `‖dx‖ ≤ dt` for `t < 0`, `‖dx‖ ≤ 2 dt` for `t ≥ 0`; timelike `‖dx‖ < dt`. -/
def jumpPair : ConePair (ℝ × F) (ℝ × F) where
  timelike := (slopePair F 1 1 one_pos le_rfl).timelike
  causal := (slopePair F 1 1 one_pos le_rfl).causal.enlargeOn (slopePair F 1 2 one_pos one_le_two).causal
    (slopePair_le one_pos le_rfl one_pos one_le_two le_rfl one_le_two).2 (isClosed_halfSpace F)
  subset := (slopePair F 1 1 one_pos le_rfl).subset.trans subset_union_left

theorem jumpPair_isRegular (x : ℝ × F) : IsRegularCone (coneAt (jumpPair F).causal.carrier x) :=
  ClosedConeField.enlargeOn_isRegular (slopePair_le one_pos le_rfl one_pos one_le_two le_rfl one_le_two).2
    (isClosed_halfSpace F) (slopeClosed_isRegular two_pos)

/-- **The cones of `jumpPair` are not continuous at `t = 0`**: for a unit vector `u` of `F`, the vector `(1, 3/2 u)` is in the
cone at every point with `t ≥ 0`, together with a neighbourhood in the fibre, and in no cone with `t < 0`. -/
theorem jumpPair_not_continuous {u : F} (hu : ‖u‖ = 1) (x : ℝ × F) :
    (0 ≤ x.1 → coneAt (jumpPair F).causal.carrier x ∈ 𝓝 (((1 : ℝ), (3 / 2 : ℝ) • u) : ℝ × F)) ∧
      (x.1 < 0 → (((1 : ℝ), (3 / 2 : ℝ) • u) : ℝ × F) ∉ coneAt (jumpPair F).causal.carrier x) := by
  have hn : ‖(3 / 2 : ℝ) • u‖ = 3 / 2 := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by norm_num)]
  constructor
  · intro hx
    refine mem_of_superset ((isOpen_slopeOpen (F := F) 2).mem_nhds ?_) fun v hv ↦
      Or.inr ⟨hx, slopeOpen_subset two_pos le_rfl hv⟩
    change ‖(3 / 2 : ℝ) • u‖ < 2 * 1
    rw [hn]; norm_num
  · rintro hx (h | h)
    · have h1 : ‖(3 / 2 : ℝ) • u‖ ≤ 1 * 1 := h.2
      rw [hn] at h1; norm_num at h1
    · exact absurd h.1 (not_le.2 hx)

/-- **Local limits are related for the cones that jump.** -/
theorem jumpPair_localLimits [FiniteDimensional ℝ F] (x₀ : ℝ × F) :
    ∃ U : Opens (ℝ × F), x₀ ∈ U ∧
      closure {z : (ℝ × F) × (ℝ × F) | (jumpPair F).causality.le U z.1 z.2} ∩ ((U : Set (ℝ × F)) ×ˢ (U : Set (ℝ × F))) ⊆
        {z | (jumpPair F).causality.le ⊤ z.1 z.2} :=
  (jumpPair F).localLimits_le (jumpPair_isRegular F) x₀

/-- The empty cones of a normed space. -/
def emptyClosed : ClosedConeField (ℝ × F) (ℝ × F) :=
  constClosed ∅ ⟨fun _ _ _ h ↦ h.elim, fun _ _ h _ ↦ h.elim⟩ (Or.inr isRegularCone_empty)
    (by rw [empty_union]; exact isClosed_singleton)

/-- **Cones with an edge**: `‖dx‖ ≤ dt` for `t ≥ 0`, empty for `t < 0`; no timelike vector. -/
def edgePair : ConePair (ℝ × F) (ℝ × F) :=
  .ofClosed ((emptyClosed F).enlargeOn (slopePair F 1 1 one_pos le_rfl).causal (fun _ h ↦ h.elim)
    (isClosed_halfSpace F))

theorem edgePair_isRegular (x : ℝ × F) : IsRegularCone (coneAt (edgePair F).causal.carrier x) :=
  ClosedConeField.enlargeOn_isRegular (C := emptyClosed F) (fun _ h ↦ h.elim) (isClosed_halfSpace F)
    (slopeClosed_isRegular one_pos)

/-- The points `t < 0` are degenerate. -/
theorem edgePair_coneAt_eq_empty {x : ℝ × F} (hx : x.1 < 0) : coneAt (edgePair F).causal.carrier x = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ hv.elim (fun h ↦ h) fun h ↦ absurd h.1 (not_le.2 hx)

/-- Local limits are related at the degenerate points and at the edge too. -/
theorem edgePair_localLimits [FiniteDimensional ℝ F] (x₀ : ℝ × F) :
    ∃ U : Opens (ℝ × F), x₀ ∈ U ∧
      closure {z : (ℝ × F) × (ℝ × F) | (edgePair F).causality.le U z.1 z.2} ∩ ((U : Set (ℝ × F)) ×ˢ (U : Set (ℝ × F))) ⊆
        {z | (edgePair F).causality.le ⊤ z.1 z.2} :=
  (edgePair F).localLimits_le (edgePair_isRegular F) x₀

end Jump

/-! ### A singular field without local closedness -/

section Singular

/-- The full cones on a closed set `F` of the plane, the empty cones elsewhere. -/
def fullOn (F : Set (ℝ × ℝ)) (hF : IsClosed F) : ClosedConeField (ℝ × ℝ) (ℝ × ℝ) :=
  (emptyClosed ℝ).enlargeOn (.top _ _) (subset_univ _) hF

theorem mem_fullOn {F : Set (ℝ × ℝ)} (hF : IsClosed F) {p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)} :
    p ∈ (fullOn F hF).carrier ↔ p.1 ∈ F :=
  ⟨fun h ↦ h.elim (fun h ↦ h.elim) fun h ↦ h.1, fun h ↦ Or.inr ⟨h, trivial⟩⟩

/-- A causal curve of `fullOn F` that starts in `F` stays in `F`. -/
theorem mem_of_isLipCurve_fullOn {F : Set (ℝ × ℝ)} (hF : IsClosed F) {U : Set (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (h : IsLipCurve (fullOn F hF).withZero U γ a b) (ha : γ a ∈ F) {t : ℝ} (ht : t ∈ Icc a b) : γ t ∈ F := by
  by_contra hcon
  have hcl : IsClosed (Icc a t ∩ γ ⁻¹' F) :=
    (h.continuousOn.mono (Icc_subset_Icc le_rfl ht.2)).preimage_isClosed_of_isClosed isClosed_Icc hF
  obtain ⟨s, ⟨hs, hsF⟩, hsmax⟩ := (isCompact_Icc.of_isClosed_subset hcl inter_subset_left).exists_isGreatest
    ⟨a, ⟨le_rfl, ht.1⟩, ha⟩
  have hz : IsLipCurve (zeroVec (ℝ × ℝ) (ℝ × ℝ)) U γ s t := by
    have h1 := h.subarc hs.1 hs.2 ht.2 (U' := U) fun r hr ↦ h.mem r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
    refine ⟨h1.le, h1.mem, h1.lip, h1.vel_mem.mono fun r h2 hr ↦ ⟨(h2 hr).1, (h2 hr).2.resolve_left fun h3 ↦ ?_⟩⟩
    have h4 : γ r ∈ F := (mem_fullOn hF).1 h3
    exact absurd (hsmax ⟨⟨hs.1.trans hr.1.le, hr.2.le⟩, h4⟩) (not_le.2 hr.1)
  have h5 := sub_mem_of_isLipCurve (K := (∅ : Set (ℝ × ℝ))) ⟨fun _ _ _ h ↦ h.elim, fun _ _ h _ ↦ h.elim⟩
    (Or.inr isRegularCone_empty) (by rw [empty_union]; exact isClosed_singleton) (fun p hp ↦ Or.inr hp) hz
  have h6 : γ t = γ s := sub_eq_zero.1 (h5.resolve_left fun h ↦ h)
  exact hcon (h6 ▸ hsF)

/-- The function `x cos (π / x)`, `0` at `0`. -/
def wiggle (x : ℝ) : ℝ := x * Real.cos (Real.pi / x)

theorem wiggle_inv (n : ℕ) : wiggle (1 / (n + 1)) = (-1) ^ (n + 1) / (n + 1) := by
  have h : Real.pi / (1 / ((n : ℝ) + 1)) = ((n + 1 : ℕ) : ℝ) * Real.pi := by push_cast; field_simp
  rw [wiggle, h, Real.cos_nat_mul_pi]; ring

theorem abs_wiggle_le (x : ℝ) : |wiggle x| ≤ |x| := by
  rw [wiggle, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem contDiffAt_wiggle {x : ℝ} (hx : x ≠ 0) : ContDiffAt ℝ 1 wiggle x :=
  contDiffAt_id.mul (Real.contDiff_cos.contDiffAt.comp x (contDiffAt_const.div contDiffAt_id hx))

theorem continuous_wiggle : Continuous wiggle := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : wiggle 0 = 0 := by simp [wiggle]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (a := fun x ↦ |x|) (fun x ↦ abs_wiggle_le x) ?_
    simpa using (continuous_abs.tendsto (0 : ℝ))
  · exact (contDiffAt_wiggle hx).continuousAt

/-- The curve `{(x, x cos (π / x)) : x ≥ 0}`. -/
def wiggleSet : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.2 = wiggle z.1}

theorem isClosed_wiggleSet : IsClosed wiggleSet :=
  (isClosed_le continuous_const continuous_fst).inter (isClosed_eq continuous_snd (continuous_wiggle.comp continuous_fst))

/-- A Lipschitz curve of `wiggleSet` from the origin spends at least a harmonic sum before it reaches `x = 1/(m+1)`. -/
theorem wiggle_length {γ : ℝ → ℝ × ℝ} {a b : ℝ} {K : ℝ≥0} (hK : LipschitzOnWith K γ (Icc a b))
    (hγ : ∀ t ∈ Icc a b, γ t ∈ wiggleSet) (ha : (γ a).1 = 0) (n : ℕ) :
    ∀ (m : ℕ), ∀ t ∈ Icc a b, (γ t).1 = 1 / (m + 1) →
      ∑ i ∈ Finset.range n, 1 / ((m : ℝ) + 1 + i) ≤ K * (t - a) := by
  induction n with
  | zero =>
    intro m t ht _
    simpa using mul_nonneg K.2 (sub_nonneg.2 ht.1)
  | succ n ih =>
    intro m t ht htm
    have hc : ContinuousOn (fun s ↦ (γ s).1) (Icc a t) :=
      continuous_fst.comp_continuousOn (hK.continuousOn.mono (Icc_subset_Icc le_rfl ht.2))
    have hm : (0 : ℝ) < m + 1 := by positivity
    obtain ⟨s, hs, hsm⟩ := intermediate_value_Icc ht.1 hc
      (show 1 / (((m + 1 : ℕ) : ℝ) + 1) ∈ Icc (γ a).1 (γ t).1 by
        rw [ha, htm]
        refine ⟨by positivity, one_div_le_one_div_of_le hm (by push_cast; linarith)⟩)
    have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
    have h1 := ih (m + 1) s hs' hsm
    have h2 : 1 / ((m : ℝ) + 1) ≤ K * (t - s) := by
      have h3 := hK.dist_le_mul t ht s hs'
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.2)] at h3
      refine le_trans ?_ h3
      rw [Prod.dist_eq]
      refine le_trans ?_ (le_max_right _ _)
      have e1 : (γ s).1 = 1 / (((m + 1 : ℕ) : ℝ) + 1) := hsm
      rw [(hγ t ht).2, (hγ s hs').2, htm, e1, wiggle_inv, wiggle_inv, Real.dist_eq]
      have hm2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      have h4 : (-1 : ℝ) ^ (m + 1) / (m + 1) - (-1) ^ (m + 1 + 1) / (((m + 1 : ℕ) : ℝ) + 1) =
          (-1) ^ (m + 1) * (1 / (m + 1) + 1 / (((m + 1 : ℕ) : ℝ) + 1)) := by rw [pow_succ (-1 : ℝ) (m + 1)]; ring
      rw [h4, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)]
      exact le_add_of_nonneg_right (by positivity)
    rw [Finset.sum_range_succ']
    have h5 : ∑ i ∈ Finset.range n, 1 / ((m : ℝ) + 1 + ((i + 1 : ℕ) : ℝ)) =
        ∑ i ∈ Finset.range n, 1 / (((m + 1 : ℕ) : ℝ) + 1 + i) :=
      Finset.sum_congr rfl fun i _ ↦ by push_cast; ring_nf
    rw [h5]
    simp only [Nat.cast_zero, add_zero]
    have : (K : ℝ) * (t - a) = K * (s - a) + K * (t - s) := by ring
    rw [this]
    exact add_le_add h1 h2

/-- The harmonic sum from `m + 1` is not bounded. -/
theorem exists_harmonic_gt (m : ℕ) (A : ℝ) : ∃ n : ℕ, A < ∑ i ∈ Finset.range n, 1 / ((m : ℝ) + 1 + i) := by
  have h : ¬ Summable fun i : ℕ ↦ 1 / ((m : ℝ) + 1 + i) := by
    intro hs
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff (m + 1)).1 (hs.congr fun i ↦ ?_))
    push_cast; ring_nf
  have h2 := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i ↦ by positivity)).1 h
  exact (h2.eventually_gt_atTop A).exists

/-- No causal curve goes from the origin to another point of the curve: it has infinite length. -/
theorem not_le_wiggle (m : ℕ) : ¬ (ConePair.ofClosed (fullOn wiggleSet isClosed_wiggleSet)).causality.le ⊤ (0, 0)
    (1 / (m + 1), wiggle (1 / (m + 1))) := by
  rintro ⟨γ, a, b, hγ, h0, h1⟩
  have hF : ∀ t ∈ Icc a b, γ t ∈ wiggleSet := fun t ht ↦
    mem_of_isLipCurve_fullOn isClosed_wiggleSet hγ (by rw [h0]; exact ⟨le_rfl, by simp [wiggle]⟩) ht
  obtain ⟨K, hK⟩ := (show LocallyLipschitzOn (Icc a b) γ from fun t ht ↦
    (hγ.lip t ht).comp_vec (f := fun x ↦ x) contMDiffAt_id).exists_lipschitzOnWith_of_compact isCompact_Icc
  obtain ⟨n, hn⟩ := exists_harmonic_gt m (K * (b - a))
  exact absurd (wiggle_length hK hF (by rw [h0]) n m b ⟨hγ.le, le_rfl⟩ (by rw [h1])) (not_le.2 hn)

/-- **At a singular point local limits need not be related**: every open `U` around the origin contains a point `y` with
`(0, y)` a limit of pairs related in `U`, and `0 ≰ y` in the whole plane. -/
theorem not_localLimits_fullOn_wiggle (U : Opens (ℝ × ℝ)) (hU : ((0, 0) : ℝ × ℝ) ∈ U) :
    ¬ closure {z : (ℝ × ℝ) × (ℝ × ℝ) |
        (ConePair.ofClosed (fullOn wiggleSet isClosed_wiggleSet)).causality.le U z.1 z.2} ∩
          ((U : Set (ℝ × ℝ)) ×ˢ (U : Set (ℝ × ℝ))) ⊆
      {z | (ConePair.ofClosed (fullOn wiggleSet isClosed_wiggleSet)).causality.le ⊤ z.1 z.2} := by
  intro h
  set g : ℝ → ℝ × ℝ := fun x ↦ (x, wiggle x) with hg
  have hgc : Continuous g := continuous_id.prodMk continuous_wiggle
  have hg0 : g 0 = (0, 0) := by simp [hg, wiggle]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hgc.continuousAt (x := 0) (by rw [hg0]; exact U.isOpen.mem_nhds hU))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  set y : ℝ := 1 / ((m : ℝ) + 1) with hy
  have hy0 : 0 < y := by positivity
  have hgU : ∀ x ∈ Icc 0 y, g x ∈ U := fun x hx ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hx.2.trans_lt hm)
  have hrel : ∀ s ∈ Ioo 0 y, (ConePair.ofClosed (fullOn wiggleSet isClosed_wiggleSet)).causality.le U (g s) (g y) := by
    intro s hs
    refine ⟨g, s, y, IsTimeArc.isLipCurve ⟨hs.2, fun x hx ↦ hgU x ⟨hs.1.le.trans hx.1, hx.2⟩, fun x hx ↦ ?_,
      fun x hx ↦ Or.inl ((mem_fullOn isClosed_wiggleSet).2 ⟨hs.1.le.trans hx.1, rfl⟩)⟩, rfl, rfl⟩
    exact contMDiffAt_iff_contDiffAt.2 (contDiffAt_id.prodMk (contDiffAt_wiggle (hs.1.trans_le hx.1).ne'))
  have hcl : (g 0, g y) ∈ closure {z : (ℝ × ℝ) × (ℝ × ℝ) |
      (ConePair.ofClosed (fullOn wiggleSet isClosed_wiggleSet)).causality.le U z.1 z.2} := by
    have ht : Tendsto (fun s ↦ (g s, g y)) (𝓝[>] 0) (𝓝 (g 0, g y)) :=
      ((hgc.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hy0] with s hs using hrel s hs
  have := h ⟨hcl, hgU 0 ⟨le_rfl, hy0.le⟩, hgU y ⟨hy0.le, le_rfl⟩⟩
  rw [hg0] at this
  exact not_le_wiggle m this

end Singular

end Causal
