import Lorentz.MetricCone.Lipschitz
import Lorentz.Geodesic.Spray
import Lorentz.Osgood.Modulus
import Lorentz.Osgood.Chord

/-!
# Osgood's condition in one timelike direction gives push-up and causal plainness

Programme target `T-lor-osgood-bubble`, step 2 (`programme/pde/atlas.toml`, result R5, first half). No label is marked. `g` is a **continuous**
Lorentzian metric with a time orientation `τ`, on a C¹ manifold of finite dimension.

* `Metric.HasTimeModulusAt g ω x`: near `x` there are a chart `e` of the C¹ maximal atlas, a constant vector `T`, timelike at `x`, and `C`,
  such that `|g_{y+rT}(v,w) - g_y(v,w)| ≤ C ω(|r|) |v| |w|` for the coefficients of `g` in `e`. **Nothing is asked across `T`.**
* `Metric.HasLocalModulus g ω`: the coefficients in the preferred charts have the modulus `C ω`, in all directions.
  `HasLocalModulus.hasTimeModulusAt`. `Metric.isLocallyLipschitz_iff_hasLocalModulus`: for `ω(s) = s` this is `Metric.IsLocallyLipschitz`.
* **`TimeOrientation.coneCausality_pushUp_of_osgood`, `TimeOrientation.coneCausality_causallyPlain_of_osgood`**: if near each point `g` has in
  this sense a modulus which satisfies Osgood's condition (it may depend on the point), the causality of the locally Lipschitz causal curves has push-up and
  is causally plain. `mem_closure_Iplus_of_osgood`: `J⁺_U(x) ⊆ closure I⁺_U(x)`. `causality_pushUp_of_osgood`, `causality_causallyPlain_of_osgood`: the same for the piecewise C¹ causal curves.

**Proof.** In the chart, a causal curve `σ` is pushed to `σ + f T`, `f' = K ω(|f|) + ε`. The change of the metric costs `C ω(|f|) |σ'|²`, and it is paid by
`2 f' g(σ', T) ≤ - c f' |σ'|`. There remains `g ≤ - c₂ ε²`, a margin, so the pushed curve is followed by a timelike polygon
(`transGen_timeSegment`). By Osgood's lemma `f` is as small as we want. The other half of push-up is the same with `-f(a + b - s)`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Bundle Relation MeasureTheory
open scoped Manifold NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

/-! ### Pushing a curve of a normed space -/

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → E →L[ℝ] E →L[ℝ] ℝ} {O : Set E} {T : E} {ω : ℝ → ℝ}

/-- What the push needs of the coefficients `G` of the metric on the open set `O`. -/
structure PushData (G : E → E →L[ℝ] E →L[ℝ] ℝ) (O : Set E) (T : E) (ω : ℝ → ℝ) (C c₁ c₂ : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  c₁_pos : 0 < c₁
  c₂_pos : 0 < c₂
  isOpen : IsOpen O
  continuousOn : ContinuousOn G O
  lorentz : ∀ y ∈ O, IsLorentzForm (G y)
  timelike : ∀ y ∈ O, G y T T ≤ -c₂
  pairing : ∀ y ∈ O, ∀ v, InCone (G y) T v → G y v T ≤ -c₁ * ‖v‖
  modulus : ∀ y ∈ O, ∀ r : ℝ, y + r • T ∈ O → ∀ v w, |G (y + r • T) v w - G y v w| ≤ C * ω |r| * ‖v‖ * ‖w‖

namespace PushData

variable {C c₁ c₂ : ℝ}

theorem mono (D : PushData G O T ω C c₁ c₂) {O' : Set E} (h : O' ⊆ O) (hO' : IsOpen O') : PushData G O' T ω C c₁ c₂ :=
  ⟨D.C_nonneg, D.c₁_pos, D.c₂_pos, hO', D.continuousOn.mono h, fun y hy ↦ D.lorentz y (h hy), fun y hy ↦ D.timelike y (h hy),
    fun y hy ↦ D.pairing y (h hy), fun y hy r hr ↦ D.modulus y (h hy) r (h hr)⟩

variable {σ : ℝ → E} {K : ℝ≥0} {a b : ℝ}

/-- **The pushed curve is timelike with a margin**, so it is followed by a timelike polygon. -/
theorem push (D : PushData G O T ω C c₁ c₂) (hω : IsModulus ω) (hab : a < b) (hK : LipschitzOnWith K σ (Icc a b))
    (hd : ∀ᵐ s : ℝ, s ∈ Ioo a b → ∃ v, HasDerivAt σ v s ∧ InCone (G (σ s)) T v) (hσ : ∀ s ∈ Icc a b, σ s ∈ O)
    {f : ℝ → ℝ} {k ε r₀ : ℝ} (hε : 0 < ε) (hk : C * K ≤ c₁ * k) (hk0 : 0 ≤ k) (hr₀ : C * ω r₀ * ‖T‖ ≤ c₁ / 2)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (k * ω |f t| + ε) t) (hfr : ∀ t ∈ Icc a b, |f t| ≤ r₀)
    (hO : ∀ t ∈ Icc a b, σ t + f t • T ∈ O) :
    TransGen (TimeSegment G O T) (σ a + f a • T) (σ b + f b • T) := by
  have hC := D.C_nonneg
  have hc₁ := D.c₁_pos
  have hc₂ := D.c₂_pos
  have hr0 : 0 ≤ r₀ := (abs_nonneg _).trans (hfr a ⟨le_rfl, hab.le⟩)
  have hωf : ∀ t ∈ Icc a b, 0 ≤ ω |f t| ∧ ω |f t| ≤ ω r₀ := fun t ht ↦
    ⟨hω.nonneg (abs_nonneg _), hω.monotoneOn (mem_Ici.2 (abs_nonneg _)) hr0 (hfr t ht)⟩
  -- the pushed curve is Lipschitz
  have hflip : LipschitzOnWith (Real.toNNReal (k * ω r₀ + ε)) f (Icc a b) := by
    refine (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (fun t ht ↦ (hf t ht).hasDerivWithinAt) fun t ht ↦ ?_
    have h1 := mul_nonneg hk0 (hωf t ht).1
    have h2 := mul_le_mul_of_nonneg_left (hωf t ht).2 hk0
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (by linarith)]
    exact (by linarith : _ ≤ k * ω r₀ + ε).trans (Real.le_coe_toNNReal _)
  have hTlip : LipschitzWith ‖T‖₊ fun r : ℝ ↦ r • T := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, ← sub_smul, norm_smul, coe_nnnorm, mul_comm, Real.dist_eq, Real.norm_eq_abs]
  have hlip := hK.add (hTlip.comp_lipschitzOnWith hflip)
  refine transGen_timeSegment (σ := fun t ↦ σ t + f t • T) (δ := min (c₂ * ε ^ 2) (c₂ * ε)) D.isOpen D.continuousOn D.lorentz
    (fun y hy ↦ (D.timelike y hy).trans_lt (neg_neg_of_pos hc₂)) hab hlip hO (lt_min (by positivity) (by positivity)) ?_
  filter_upwards [hd] with t ht htI
  obtain ⟨v, hv, hcone⟩ := ht htI
  have ht' := Ioo_subset_Icc_self htI
  have hvK : ‖v‖ ≤ K := hv.le_of_lipschitzOn (Icc_mem_nhds htI.1 htI.2) hK
  obtain ⟨hW0, hW1⟩ := hωf t ht'
  refine ⟨_, hv.add ((hf t ht').smul_const T), ?_⟩
  have hy' := hO t ht'
  have m1 := (abs_le.1 (D.modulus _ (hσ t ht') _ hy' v v)).2
  have m2 := (abs_le.1 (D.modulus _ (hσ t ht') _ hy' v T)).2
  have m3 := D.timelike _ hy'
  have m4 := D.pairing _ (hσ t ht') v hcone
  have hsy := (D.lorentz _ hy').symm T v
  have m0 := hcone.1
  generalize G (σ t + f t • T) = B at *
  generalize G (σ t) = B₀ at *
  generalize ω |f t| = W at *
  have hv0 := norm_nonneg v
  -- `B(v, T) ≤ - c₁ |v| / 2`
  have n1 : B v T ≤ -(c₁ / 2 * ‖v‖) := by
    have h1 : C * W * ‖v‖ * ‖T‖ ≤ c₁ / 2 * ‖v‖ := by
      have h2 : C * W * ‖T‖ ≤ c₁ / 2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW1 hC) (norm_nonneg _)).trans hr₀
      have := mul_le_mul_of_nonneg_right h2 hv0
      linarith
    linarith
  -- `B(v, v) ≤ c₁ k W |v|`
  have n2 : B v v ≤ c₁ * k * W * ‖v‖ := by
    have h1 : C * W * ‖v‖ * ‖v‖ ≤ C * W * ‖v‖ * K := mul_le_mul_of_nonneg_left hvK (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hk (mul_nonneg hW0 hv0)
    linarith
  set f' := k * W + ε with hf'
  have hkW := mul_nonneg hk0 hW0
  have hf0 : 0 < f' := by linarith
  have n3 : 2 * f' * B v T ≤ -(c₁ * f' * ‖v‖) := by
    have := mul_le_mul_of_nonneg_left n1 hf0.le; linarith
  have n4 : c₁ * k * W * ‖v‖ ≤ c₁ * f' * ‖v‖ := by
    refine mul_le_mul_of_nonneg_right ?_ hv0
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hc₁.le
  constructor
  · have h1 : B (v + f' • T) (v + f' • T) = B v v + 2 * f' * B v T + f' ^ 2 * B T T := by
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hsy]; ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left m3 (sq_nonneg f')
    have h3 : ε ^ 2 ≤ f' ^ 2 := pow_le_pow_left₀ hε.le (by linarith) 2
    have h4 := mul_le_mul_of_nonneg_left h3 hc₂.le
    have h5 := min_le_left (c₂ * ε ^ 2) (c₂ * ε)
    linarith
  · have h1 : B (v + f' • T) T = B v T + f' * B T T := by
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left m3 hf0.le
    have h3 := mul_le_mul_of_nonneg_left (by linarith : ε ≤ f') hc₂.le
    have h5 := min_le_right (c₂ * ε ^ 2) (c₂ * ε)
    have h6 : 0 ≤ c₁ / 2 * ‖v‖ := by positivity
    linarith

/-- **Osgood's condition: the end, or the beginning, of a causal curve moves by as little as we want along `T`**, and the
points are then joined by a timelike polygon. -/
theorem exists_push (D : PushData G O T ω C c₁ c₂) (hω : IsModulus ω) (hO : Osgood ω) (hab : a < b) (hK : LipschitzOnWith K σ (Icc a b))
    (hd : ∀ᵐ s : ℝ, s ∈ Ioo a b → ∃ v, HasDerivAt σ v s ∧ InCone (G (σ s)) T v) (hσ : ∀ s ∈ Icc a b, σ s ∈ O) {ρ : ℝ} (hρ : 0 < ρ) :
    (∃ r, |r| ≤ ρ ∧ TransGen (TimeSegment G O T) (σ a) (σ b + r • T)) ∧
      ∃ r, |r| ≤ ρ ∧ TransGen (TimeSegment G O T) (σ a + r • T) (σ b) := by
  have hC := D.C_nonneg
  have hc₁ := D.c₁_pos
  -- the room around the curve
  obtain ⟨r₁, hr₁, hroom⟩ : ∃ r₁ > 0, ∀ t ∈ Icc a b, ∀ r : ℝ, |r| ≤ r₁ → σ t + r • T ∈ O := by
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.image_of_continuousOn hK.continuousOn).exists_thickening_subset_open D.isOpen
      (by rintro _ ⟨s, hs, rfl⟩; exact hσ s hs)
    refine ⟨δ / (‖T‖ + 1), by positivity, fun t ht r hr ↦ hsub (Metric.mem_thickening_iff.2 ⟨_, ⟨t, ht, rfl⟩, ?_⟩)⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [le_div_iff₀ (by positivity)] at hr
    rcases (abs_nonneg r).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact hδ
    · nlinarith
  -- `ω` is small near `0`
  obtain ⟨r₂, hr₂, hsmall⟩ : ∃ r₂ > 0, C * ω r₂ * ‖T‖ ≤ c₁ / 2 := by
    have h1 : Tendsto (fun r ↦ C * ω r * ‖T‖) (𝓝[>] 0) (𝓝 (C * ω 0 * ‖T‖)) :=
      (((hω.continuousOn 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).const_mul C).mul_const _
    rw [hω.zero, mul_zero, zero_mul] at h1
    obtain ⟨r, h2, h3⟩ := ((h1.eventually (gt_mem_nhds (half_pos hc₁))).and self_mem_nhdsWithin).exists
    exact ⟨r, h3, h2.le⟩
  set r₀ := min ρ (min r₁ r₂) with hr₀
  have hr₀0 : 0 < r₀ := lt_min hρ (lt_min hr₁ hr₂)
  have hr₀1 : r₀ ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀2 : r₀ ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall' : C * ω r₀ * ‖T‖ ≤ c₁ / 2 := by
    refine le_trans ?_ hsmall
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hω.monotoneOn hr₀0.le hr₂.le hr₀2) hC) (norm_nonneg _)
  set k : ℝ := C * K / c₁ + 1 with hk
  have hk0 : 0 < k := by positivity
  have hkC : C * K ≤ c₁ * k := by
    have : c₁ * k = C * K + c₁ := by rw [hk]; field_simp
    linarith
  obtain ⟨ε, hε, h1⟩ := hO.solutions_tendsto hω hk0 (b - a) hr₀0
  obtain ⟨⟨f, hf0, hf⟩, -⟩ := h1 ε ⟨hε, le_rfl⟩
  have hfb := (hf (b - a) ⟨by linarith, le_rfl⟩).1
  constructor
  · have hm : ∀ t ∈ Icc a b, t - a ∈ Icc 0 (b - a) := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have habs : ∀ t ∈ Icc a b, |f (t - a)| = f (t - a) := fun t ht ↦ abs_of_nonneg (hf _ (hm t ht)).1.1
    have hle : ∀ t ∈ Icc a b, |f (t - a)| ≤ r₀ := fun t ht ↦ by rw [habs t ht]; exact (hf _ (hm t ht)).1.2
    have := D.push hω hab hK hd hσ (f := fun t ↦ f (t - a)) hε hkC hk0.le hsmall' (fun t ht ↦ by
      rw [habs t ht]; simpa using (hf _ (hm t ht)).2.comp_sub_const t a) hle fun t ht ↦ hroom t ht _ ((hle t ht).trans hr₀1)
    simp only [sub_self, hf0, zero_smul, add_zero] at this
    exact ⟨_, by rw [abs_of_nonneg hfb.1]; exact hfb.2.trans (min_le_left _ _), this⟩
  · have hm : ∀ t ∈ Icc a b, b - t ∈ Icc 0 (b - a) := fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have habs : ∀ t ∈ Icc a b, |-f (b - t)| = f (b - t) := fun t ht ↦ by rw [abs_neg]; exact abs_of_nonneg (hf _ (hm t ht)).1.1
    have hle : ∀ t ∈ Icc a b, |-f (b - t)| ≤ r₀ := fun t ht ↦ by rw [habs t ht]; exact (hf _ (hm t ht)).1.2
    have := D.push hω hab hK hd hσ (f := fun t ↦ -f (b - t)) hε hkC hk0.le hsmall' (fun t ht ↦ by
      rw [habs t ht]; exact ((hf _ (hm t ht)).2.comp_const_sub b t).neg.congr_deriv (neg_neg _)) hle fun t ht ↦ hroom t ht _ ((hle t ht).trans hr₀1)
    simp only [sub_self, hf0, neg_zero, zero_smul, add_zero] at this
    exact ⟨_, by rw [abs_neg, abs_of_nonneg hfb.1]; exact hfb.2.trans (min_le_left _ _), this⟩

end PushData

/-- **Near a point, the causal vectors are uniformly not orthogonal to `T`.** -/
theorem exists_pairing_le [FiniteDimensional ℝ E] {y₀ : E} (hG : ContinuousAt G y₀) (hL : IsLorentzForm (G y₀)) (hT : G y₀ T T < 0) :
    ∃ c > 0, ∀ᶠ y in 𝓝 y₀, ∀ v, InCone (G y) T v → G y v T ≤ -c * ‖v‖ := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  have hS : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  set A : Set E := Metric.sphere 0 1 ∩ {v | InCone (G y₀) T v} with hA
  have hc2 : Continuous fun v ↦ G y₀ v T := (G y₀).continuous.clm_apply continuous_const
  have hAc : IsCompact A := hS.inter_right
    ((isClosed_le ((G y₀).continuous.clm_apply continuous_id) continuous_const).inter (isClosed_le hc2 continuous_const))
  have hneg : ∀ v ∈ A, G y₀ v T < 0 := fun v hv ↦ by
    refine lt_of_le_of_ne hv.2.2 fun h0 ↦ ?_
    have hne : v ≠ 0 := by rintro rfl; simpa using hv.1
    exact absurd (hL.pos_of_orthogonal hT ((hL.symm _ _).trans h0) hne) (not_lt.2 hv.2.1)
  obtain ⟨c, hc, hcA⟩ : ∃ c > 0, ∀ v ∈ A, G y₀ v T < -c := by
    rcases A.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨v₀, hv₀, hmax⟩ := hAc.exists_isMaxOn h hc2.continuousOn
      refine ⟨-(G y₀ v₀ T) / 2, by linarith [hneg v₀ hv₀], fun v hv ↦ ?_⟩
      have : G y₀ v T ≤ G y₀ v₀ T := hmax hv
      linarith [hneg v₀ hv₀]
  refine ⟨c, hc, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 y₀, ∀ v ∈ Metric.sphere (0 : E) 1, InCone (G y) T v → G y v T < -c := by
    refine hS.eventually_forall_of_forall_eventually fun v hv ↦ ?_
    have hG' : ContinuousAt (fun p : E × E ↦ G p.1) (y₀, v) := ContinuousAt.comp_of_eq hG continuousAt_fst rfl
    have e1 : ContinuousAt (fun p : E × E ↦ G p.1 p.2 p.2) (y₀, v) := (hG'.clm_apply continuousAt_snd).clm_apply continuousAt_snd
    have e2 : ContinuousAt (fun p : E × E ↦ G p.1 p.2 T) (y₀, v) := (hG'.clm_apply continuousAt_snd).clm_apply continuousAt_const
    by_cases hvA : InCone (G y₀) T v
    · exact (e2.eventually (gt_mem_nhds (hcA v ⟨hv, hvA⟩))).mono fun p hp _ ↦ hp
    · rcases not_and_or.1 hvA with h | h
      · exact (e1.eventually (lt_mem_nhds (not_le.1 h))).mono fun p hp hp' ↦ absurd hp'.1 (not_le.2 hp)
      · exact (e2.eventually (lt_mem_nhds (not_le.1 h))).mono fun p hp hp' ↦ absurd hp'.2 (not_le.2 hp)
  filter_upwards [h1] with y hy v hv
  rcases eq_or_ne v 0 with rfl | h0
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
  have h2 := hy (‖v‖⁻¹ • v) (by simp [norm_smul, hn.ne']) (by
    constructor
    · simp only [map_smul, _root_.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos (by positivity) hv.1)
    · simp only [map_smul, _root_.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hv.2)
  simp only [map_smul, _root_.smul_apply, smul_eq_mul] at h2
  rw [inv_mul_lt_iff₀ hn] at h2
  linarith

end Push

/-! ### The coefficients of a metric in a chart -/

theorem continuousAt_bilinearComp {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] {A : X → F →L[ℝ] F →L[ℝ] ℝ}
    {D : X → F →L[ℝ] F} {x : X} (hA : ContinuousAt A x) (hD : ContinuousAt D x) :
    ContinuousAt (fun z ↦ (A z).bilinearComp (D z) (D z)) x := by
  have h3 := (contDiff_bilinearComp_self (E := F) (n := 0)).continuous
  have h4 := (h3.tendsto (A x, D x)).comp (hA.tendsto.prodMk_nhds hD.tendsto)
  exact h4

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace Metric

variable (g : Metric E M) {e : OpenPartialHomeomorph M E}

theorem isLorentzForm_coordIn (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {y : E} (hy : y ∈ e.target) :
    IsLorentzForm (g.coordIn e y) := by
  have h1 := dsymm_comp_dchart he (e.map_target hy)
  rw [e.right_inv hy] at h1
  have h2 := dchart_comp_dsymm he hy
  exact (g.isLorentzForm_form (e.symm y)).bilinearComp (Q := dchart e (e.symm y)) (fun v ↦ congrArg (fun L ↦ L v) h1) fun v hv ↦
    (congrArg (fun L ↦ L v) h2).symm.trans ((congrArg (dchart e (e.symm y)) hv).trans (map_zero _))

/-- The coefficients of a continuous metric are continuous in every chart of the C¹ maximal atlas. -/
theorem continuousOn_coordIn (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) : ContinuousOn (g.coordIn e) e.target := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  set e' := chartAt E (e.symm y) with he'
  have hs : e.symm y ∈ e'.source := mem_chart_source E _
  have he'' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas _
  have hφ : ContDiffAt ℝ 1 (fun z ↦ e' (e.symm z)) y := contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_of_mem_maximalAtlas he'' hs).comp y (contMDiffAt_symm_of_mem_maximalAtlas he hy))
  have h1 : ContinuousAt (fun z ↦ g.coordIn e' (e' (e.symm z))) y :=
    ContinuousAt.comp_of_eq (f := fun z ↦ e' (e.symm z)) (g.continuousAt_coordIn_chartAt (e.symm y)) hφ.continuousAt rfl
  have h2 := continuousAt_bilinearComp h1 (hφ.continuousAt_fderiv one_ne_zero)
  refine h2.congr ?_
  filter_upwards [e.open_target.mem_nhds hy, (e.symm.continuousAt hy).preimage_mem_nhds (e'.open_source.mem_nhds hs)] with z hz hz'
  exact (g.coordIn_eq_pullback he he'' hz hz').symm

/-- **The metric has the modulus `ω` along a timelike direction near `x`**: in a chart `e` of the C¹ structure around `x`, there are a constant vector
`T`, timelike at `x`, and a constant `C`, such that `|g_{y + r T}(v, w) - g_y(v, w)| ≤ C ω(|r|) |v| |w|` for `y` and `y + r T` near `e x`.
Nothing is asked of `g_y - g_z` when `y - z` is not on the line of `T`. -/
def HasTimeModulusAt (ω : ℝ → ℝ) (x : M) : Prop :=
  ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M, x ∈ e.source ∧ ∃ T : E, g.coordIn e (e x) T T < 0 ∧ ∃ C : ℝ, ∃ s ∈ 𝓝 (e x),
    ∀ y ∈ s, ∀ r : ℝ, y + r • T ∈ s → ∀ v w : E, |g.coordIn e (y + r • T) v w - g.coordIn e y v w| ≤ C * ω |r| * ‖v‖ * ‖w‖

/-- **The metric is locally of modulus `C ω`**: so are its coefficients near the centre of each preferred chart, in all directions. `C` depends on
the point. -/
def HasLocalModulus (ω : ℝ → ℝ) : Prop :=
  ∀ x₀ : M, ∃ C : ℝ, ∃ s ∈ 𝓝 (chartAt E x₀ x₀), ∀ y ∈ s, ∀ z ∈ s, ‖g.coord x₀ y - g.coord x₀ z‖ ≤ C * ω ‖y - z‖

/-- For `ω(s) = s`, this is the locally Lipschitz metrics. -/
theorem isLocallyLipschitz_iff_hasLocalModulus [IsManifold 𝓘(ℝ, E) 2 M] : g.IsLocallyLipschitz ↔ g.HasLocalModulus fun s ↦ s := by
  refine forall_congr' fun x₀ ↦ ⟨?_, ?_⟩
  · rintro ⟨K, s, hs, hK⟩
    exact ⟨K, s, hs, fun y hy z hz ↦ by simpa [dist_eq_norm] using hK.dist_le_mul y hy z hz⟩
  · rintro ⟨C, s, hs, hC⟩
    refine ⟨Real.toNNReal C, s, hs, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact (hC y hy z hz).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))

variable {g} in
/-- A modulus in all directions is one along a timelike direction, at every point. -/
theorem HasLocalModulus.hasTimeModulusAt {ω : ℝ → ℝ} (h : g.HasLocalModulus ω) (x : M) : g.HasTimeModulusAt ω x := by
  obtain ⟨C, s, hs, hC⟩ := h x
  have hea : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas x
  have ht := mem_chart_target E x
  obtain ⟨t, h1, -⟩ := (g.isLorentzForm_coordIn hea ht).signature
  have hn : 0 < ‖t‖ := norm_pos_iff.2 (by rintro rfl; simp at h1)
  refine ⟨chartAt E x, hea, mem_chart_source E x, ‖t‖⁻¹ • t, ?_, C, s ∩ (chartAt E x).target,
    inter_mem hs ((chartAt E x).open_target.mem_nhds ht), fun y hy r hr v w ↦ ?_⟩
  · simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) h1)
  · rw [g.coordIn_chartAt x hr.2, g.coordIn_chartAt x hy.2]
    have h2 := hC _ hr.1 _ hy.1
    rw [add_sub_cancel_left, norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne', mul_one, Real.norm_eq_abs] at h2
    have h3 := (g.coord x (y + r • ‖t‖⁻¹ • t) - g.coord x y).le_opNorm₂ v w
    rw [Real.norm_eq_abs] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (norm_nonneg _))

end Metric

/-! ### The push on the manifold -/

namespace TimeOrientation

variable {g : Metric E M} {τ : TimeOrientation g} {e : OpenPartialHomeomorph M E} {T : E}

/-- `T` is in the future cone at `x`, read in the chart `e`. -/
def IsFutureIn (τ : TimeOrientation g) (e : OpenPartialHomeomorph M E) (T : E) (x : M) : Prop :=
  τ.IsFutureTimelike (x := x) (Metric.dsymm e (e x) T : E)

theorem eventually_isFutureIn (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M} (hx : x ∈ e.source) (h : τ.IsFutureIn e T x) :
    ∀ᶠ z in 𝓝 x, τ.IsFutureIn e T z := by
  have h1 := (contMDiffOn_symm_of_mem_maximalAtlas he).continuousOn_tangentMapWithin le_rfl e.open_target.uniqueMDiffOn
  have h2 : Continuous fun q : E ↦ (⟨q, T⟩ : TangentBundle 𝓘(ℝ, E) E) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp
      (f := fun q : E ↦ ((q, T) : ModelProd E E)) (continuous_id.prodMk continuous_const)
  have h3 : ContinuousOn (fun q : E ↦ (⟨e.symm q, Metric.dsymm e q T⟩ : TangentBundle 𝓘(ℝ, E) M)) e.target := by
    refine (h1.comp h2.continuousOn fun q hq ↦ hq).congr fun q hq ↦ ?_
    exact (tangentMapWithin_eq_tangentMap (p := (⟨q, T⟩ : TangentBundle 𝓘(ℝ, E) E)) (e.open_target.uniqueMDiffOn q hq)
      ((contMDiffAt_symm_of_mem_maximalAtlas he hq).mdifferentiableAt one_ne_zero)).symm
  have h4 : ContinuousAt (fun z ↦ (⟨e.symm (e z), Metric.dsymm e (e z) T⟩ : TangentBundle 𝓘(ℝ, E) M)) x :=
    ContinuousAt.comp_of_eq (h3.continuousAt (e.open_target.mem_nhds (e.map_source hx))) (e.continuousAt hx) rfl
  have key : ∀ z ∈ e.source, (τ.IsFutureTimelike (x := e.symm (e z)) (Metric.dsymm e (e z) T : E) ↔ τ.IsFutureIn e T z) := fun z hz ↦ by
    unfold IsFutureIn; rw [e.left_inv hz]
  have h5 := h4.preimage_mem_nhds (τ.isOpen_isFutureTimelike.mem_nhds ((key x hx).2 h))
  filter_upwards [h5, e.open_source.mem_nhds hx] with z hz hz'
  exact (key z hz').1 hz

/-- A future causal vector, read in the chart, is in the cone of `T`. -/
theorem inCone_of_isFutureCausal (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M} (hx : x ∈ e.source) (h : τ.IsFutureIn e T x)
    {v : TangentSpace 𝓘(ℝ, E) x} (hv : τ.IsFutureCausal v) :
    InCone (g.coordIn e (e x)) T (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) := by
  have hval : ∀ a b : E, g.coordIn e (e x) a b = g.form x (Metric.dsymm e (e x) a) (Metric.dsymm e (e x) b) := fun a b ↦ by
    change g.form (e.symm (e x)) _ _ = _
    rw [e.left_inv hx]
    rfl
  have hv' : Metric.dsymm e (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) = (v : E) := congrArg (fun L ↦ L v) (Metric.dsymm_comp_dchart he hx)
  have hL := g.isLorentzForm_form x
  constructor
  · rw [hval, hv']; exact hv.1.2
  · rw [hval, hv']
    exact IsLorentzForm.pairing_nonpos (E := E) (v := v) hL (T := τ.field x) (τ.timelike x) ⟨hv.1.2, (hL.symm _ _).trans_le hv.2.le⟩ ⟨h.1.le, (hL.symm _ _).trans_le h.2.le⟩

/-- A vector of the chart which is timelike on the side of `T` is future timelike. -/
theorem isFutureTimelike_dsymm {y : E} (hy : y ∈ e.target) (h : τ.IsFutureIn e T (e.symm y)) {w : E} (h1 : g.coordIn e y w w < 0)
    (h2 : g.coordIn e y w T < 0) : τ.IsFutureTimelike (x := e.symm y) (Metric.dsymm e y w : E) := by
  unfold IsFutureIn at h
  rw [e.right_inv hy] at h
  have hL := g.isLorentzForm_form (e.symm y)
  have h3 : g.form (e.symm y) (Metric.dsymm e y w) (τ.field (e.symm y)) ≤ 0 :=
    hL.pairing_nonpos (T := Metric.dsymm e y T) h.1 ⟨le_of_lt h1, le_of_lt h2⟩ ⟨(τ.timelike _).le, h.2.le⟩
  have h4 : g.IsTimelike (x := e.symm y) (Metric.dsymm e y w : E) := h1
  exact ⟨h4, lt_of_le_of_ne ((hL.symm _ _).trans_le h3) (τ.val_field_ne_zero h4.isCausalVector)⟩

/-- A timelike segment of the chart is a timelike arc. -/
theorem lt_of_timeSegment (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {V : Opens M} (hV : (V : Set M) ⊆ e.source)
    (hT : ∀ x ∈ V, τ.IsFutureIn e T x) {p q : E} (h : TimeSegment (g.coordIn e) (e '' V) T p q) :
    τ.coneCausality.lt V (e.symm p) (e.symm q) := by
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, p + t • (q - p) ∈ e.target ∧ e.symm (p + t • (q - p)) ∈ V := fun t ht ↦ by
    obtain ⟨x, hx, hxe⟩ := (h t ht).1
    rw [← hxe, e.left_inv (hV hx)]
    exact ⟨e.map_source (hV hx), hx⟩
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ p + t • (q - p)) (q - p) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
  refine .single ⟨e.symm ∘ fun t ↦ p + t • (q - p), 0, 1, ⟨zero_lt_one, fun t ht ↦ (hin t ht).2, fun t ht ↦ ?_, fun t ht ↦ ?_⟩,
    by simp, by simp⟩
  · exact (contMDiffAt_symm_of_mem_maximalAtlas he (hin t ht).1).comp t (contMDiffAt_iff_contDiffAt.2 (by fun_prop) :
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t : ℝ ↦ p + t • (q - p)) t)
  · rw [Causal.vel_comp ((contMDiffAt_symm_of_mem_maximalAtlas he (hin t ht).1).mdifferentiableAt one_ne_zero)
      (hder t).differentiableAt.mdifferentiableAt, Causal.vel_eq_of_hasDerivAt (hder t)]
    exact isFutureTimelike_dsymm (hin t ht).1 (hT _ (hin t ht).2) (h t ht).2.1 (h t ht).2.2

/-- A locally Lipschitz causal curve, read in the chart. -/
theorem exists_chart_reading (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {V : Opens M} (hV : (V : Set M) ⊆ e.source)
    (hT : ∀ x ∈ V, τ.IsFutureIn e T x) {γ : ℝ → M} {a b : ℝ} (hγ : Causal.IsLipCurve τ.conePair.causal.withZero (V : Set M) γ a b) :
    (∃ K, LipschitzOnWith K (fun t ↦ e (γ t)) (Icc a b)) ∧
      ∀ᵐ s : ℝ, s ∈ Ioo a b → ∃ v, HasDerivAt (fun t ↦ e (γ t)) v s ∧ InCone (g.coordIn e (e (γ s))) T v := by
  have hsrc : ∀ t ∈ Icc a b, γ t ∈ e.source := fun t ht ↦ hV (hγ.mem t ht)
  constructor
  · have hloc : LocallyLipschitzOn (Icc a b) fun t ↦ e (γ t) := fun t ht ↦
      (hγ.lip t ht).comp_vec (contMDiffAt_of_mem_maximalAtlas he (hsrc t ht))
    exact hloc.exists_lipschitzOnWith_of_compact isCompact_Icc
  · filter_upwards [hγ.vel_mem] with t ht hts
    obtain ⟨h1, h2⟩ := ht hts
    have hts' := Ioo_subset_Icc_self hts
    have h3 := ((contMDiffAt_of_mem_maximalAtlas he (hsrc t hts')).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp t h1.hasMFDerivAt
    obtain ⟨D₁, hD₁⟩ : ∃ D : E →L[ℝ] E, D = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (γ t) := ⟨_, rfl⟩
    obtain ⟨D₂, hD₂⟩ : ∃ D : ℝ →L[ℝ] E, D = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t := ⟨_, rfl⟩
    have h3' : HasFDerivAt (fun t ↦ e (γ t)) (D₁.comp D₂) t := by
      rw [hD₁, hD₂]; exact hasMFDerivAt_iff_hasFDerivAt.1 h3
    have h4 : HasDerivAt (fun t ↦ e (γ t)) (D₁ (D₂ 1)) t := h3'.hasDerivAt
    refine ⟨_, h4, ?_⟩
    rcases h2 with h2 | h2
    · rw [hD₁, hD₂]
      exact inCone_of_isFutureCausal he (hsrc t hts') (hT _ (hγ.mem t hts')) h2
    · have h5 : D₂ 1 = 0 := by rw [hD₂]; exact h2
      rw [h5, map_zero]; simp [InCone]

/-- **Local push-up.** -/
theorem exists_pushUpOn [FiniteDimensional ℝ E] (τ : TimeOrientation g) {ω : ℝ → ℝ} (hω : IsModulus ω) (hO : Osgood ω) {x₀ : M}
    (h : g.HasTimeModulusAt ω x₀) : ∃ W : Opens M, x₀ ∈ W ∧ τ.coneCausality.PushUpOn W := by
  obtain ⟨e, he, hx₀, T, hT, C, s, hs, hC⟩ := h
  -- `T` can be taken in the future
  obtain ⟨T, hTf, hT, hC⟩ : ∃ T : E, τ.IsFutureIn e T x₀ ∧ g.coordIn e (e x₀) T T < 0 ∧ ∀ y ∈ s, ∀ r : ℝ, y + r • T ∈ s → ∀ v w : E,
      |g.coordIn e (y + r • T) v w - g.coordIn e y v w| ≤ |C| * ω |r| * ‖v‖ * ‖w‖ := by
    have hC' : ∀ y ∈ s, ∀ r : ℝ, y + r • T ∈ s → ∀ v w : E,
        |g.coordIn e (y + r • T) v w - g.coordIn e y v w| ≤ |C| * ω |r| * ‖v‖ * ‖w‖ := fun y hy r hr v w ↦
      (hC y hy r hr v w).trans (by
        have := hω.nonneg (abs_nonneg r)
        gcongr
        exact le_abs_self C)
    have htl : g.IsTimelike (x := x₀) (Metric.dsymm e (e x₀) T : E) := by
      have h1 : g.coordIn e (e x₀) T T = g.form x₀ (Metric.dsymm e (e x₀) T) (Metric.dsymm e (e x₀) T) := by
        change g.form (e.symm (e x₀)) _ _ = _
        rw [e.left_inv hx₀]
        rfl
      rw [h1] at hT; exact hT
    rcases lt_or_gt_of_ne (τ.val_field_ne_zero htl.isCausalVector) with h1 | h1
    · exact ⟨T, ⟨htl, h1⟩, hT, hC'⟩
    · refine ⟨-T, ?_, by simpa using hT, fun y hy r hr v w ↦ ?_⟩
      · have h2 : (Metric.dsymm e (e x₀) (-T) : E) = -Metric.dsymm e (e x₀) T := map_neg _ _
        unfold IsFutureIn
        rw [h2]
        refine ⟨?_, ?_⟩
        · have : g.form x₀ (-Metric.dsymm e (e x₀) T) (-Metric.dsymm e (e x₀) T) = g.form x₀ (Metric.dsymm e (e x₀) T) (Metric.dsymm e (e x₀) T) := by simp
          exact this.trans_lt htl
        · have : g.form x₀ (τ.field x₀) (-Metric.dsymm e (e x₀) T) = -g.form x₀ (τ.field x₀) (Metric.dsymm e (e x₀) T) := by simp
          exact this.trans_lt (neg_neg_of_pos h1)
      · have h2 : r • -T = (-r) • T := by simp
        rw [h2] at hr ⊢
        have := hC' y hy (-r) hr v w
        rwa [abs_neg] at this
  -- the neighbourhood
  have hy₀ := e.map_source hx₀
  have hG := (g.continuousOn_coordIn he).continuousAt (e.open_target.mem_nhds hy₀)
  obtain ⟨c₁, hc₁, h1⟩ := exists_pairing_le hG (g.isLorentzForm_coordIn he hy₀) hT
  have h2 : ∀ᶠ y in 𝓝 (e x₀), g.coordIn e y T T < g.coordIn e (e x₀) T T / 2 :=
    ((hG.clm_apply continuousAt_const).clm_apply continuousAt_const).eventually (gt_mem_nhds (by linarith))
  have h3 := (e.continuousAt hx₀).eventually ((h1.and h2).and hs)
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 ((h3.and (eventually_isFutureIn he hx₀ hTf)).and (e.open_source.mem_nhds hx₀))
  refine ⟨⟨W, hWo⟩, hxW, fun V hV ↦ ?_⟩
  have hVW : (V : Set M) ⊆ W := hV
  have hVs : (V : Set M) ⊆ e.source := fun x hx ↦ (hW (hVW hx)).2
  have hVT : ∀ x ∈ V, τ.IsFutureIn e T x := fun x hx ↦ (hW (hVW hx)).1.2
  have D : PushData (g.coordIn e) (e '' V) T ω |C| c₁ (-(g.coordIn e (e x₀) T T / 2)) := by
    refine ⟨abs_nonneg C, hc₁, by linarith, e.isOpen_image_of_subset_source V.isOpen hVs,
      (g.continuousOn_coordIn he).mono ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hVs hx)
    · rintro _ ⟨x, hx, rfl⟩; exact g.isLorentzForm_coordIn he (e.map_source (hVs hx))
    · rintro _ ⟨x, hx, rfl⟩; rw [neg_neg]; exact (hW (hVW hx)).1.1.1.2.le
    · rintro _ ⟨x, hx, rfl⟩; exact (hW (hVW hx)).1.1.1.1
    · rintro _ ⟨x, hx, rfl⟩ r ⟨z, hz, hzr⟩
      exact hC _ (hW (hVW hx)).1.1.2 r (by rw [← hzr]; exact (hW (hVW hz)).1.1.2)
  have hlift : ∀ {p q}, TransGen (TimeSegment (g.coordIn e) (e '' V) T) p q → τ.coneCausality.lt V (e.symm p) (e.symm q) := fun h ↦ by
    induction h with
    | single h => exact lt_of_timeSegment he hVs hVT h
    | tail _ h ih => exact τ.coneCausality.lt_trans ih (lt_of_timeSegment he hVs hVT h)
  -- a point moved a little along `T` stays in an open set
  have hmove : ∀ {x : M}, x ∈ V → ∀ {N : Set M}, IsOpen N → x ∈ N → ∃ ρ > 0, ∀ r : ℝ, |r| ≤ ρ → e.symm (e x + r • T) ∈ N := by
    intro x hx N hN hxN
    have h4 : ContinuousAt (fun r : ℝ ↦ e.symm (e x + r • T)) 0 := by
      refine ContinuousAt.comp_of_eq (e.symm.continuousAt (e.map_source (hVs hx))) (by fun_prop) (by simp)
    have h5 := h4.preimage_mem_nhds (hN.mem_nhds (by simpa [e.left_inv (hVs hx)] using hxN))
    obtain ⟨ρ, hρ, hsub⟩ := _root_.Metric.mem_nhds_iff.1 h5
    exact ⟨ρ / 2, half_pos hρ, fun r hr ↦ hsub (by rw [_root_.Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)⟩
  intro x y z
  constructor
  · intro hxy hyz
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := hyz
    rcases hγ.le.eq_or_lt with rfl | hab
    · exact hxy
    obtain ⟨⟨K, hK⟩, hd⟩ := exists_chart_reading he hVs hVT hγ
    obtain ⟨ρ, hρ, h4⟩ := hmove (hγ.mem a ⟨le_rfl, hab.le⟩) (τ.coneCausality.isOpen_lt_right V x) hxy
    obtain ⟨-, r, hr, h5⟩ := D.exists_push hω hO hab hK hd (fun t ht ↦ ⟨_, hγ.mem t ht, rfl⟩) hρ
    have h6 := hlift h5
    rw [e.left_inv (hVs (hγ.mem b ⟨hab.le, le_rfl⟩))] at h6
    exact τ.coneCausality.lt_trans (h4 r hr) h6
  · intro hxy hyz
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := hxy
    rcases hγ.le.eq_or_lt with rfl | hab
    · exact hyz
    obtain ⟨⟨K, hK⟩, hd⟩ := exists_chart_reading he hVs hVT hγ
    obtain ⟨ρ, hρ, h4⟩ := hmove (hγ.mem b ⟨hab.le, le_rfl⟩) (τ.coneCausality.isOpen_lt_left V z) hyz
    obtain ⟨⟨r, hr, h5⟩, -⟩ := D.exists_push hω hO hab hK hd (fun t ht ↦ ⟨_, hγ.mem t ht, rfl⟩) hρ
    have h6 := hlift h5
    rw [e.left_inv (hVs (hγ.mem a ⟨le_rfl, hab.le⟩))] at h6
    exact τ.coneCausality.lt_trans h6 (h4 r hr)

/-! ### Push-up and causal plainness -/

section Main

variable [FiniteDimensional ℝ E] (τ : TimeOrientation g)

/-- **Push-up under Osgood's condition**, for the locally Lipschitz causal curves: near each point the continuous metric `g` has, along one timelike
direction, a modulus which satisfies Osgood's condition. -/
theorem coneCausality_pushUp_of_osgood (h : ∀ x : M, ∃ ω, IsModulus ω ∧ Osgood ω ∧ g.HasTimeModulusAt ω x) : τ.coneCausality.PushUp :=
  τ.conePair.causality_causallyArcConnected.pushUp_of_locallyPushUp fun x ↦ by
    obtain ⟨ω, hω, hO, hx⟩ := h x
    exact τ.exists_pushUpOn hω hO hx

/-- **Osgood's condition ⇒ no bubble**: the causality of the locally Lipschitz causal curves is causally plain. -/
theorem coneCausality_causallyPlain_of_osgood (h : ∀ x : M, ∃ ω, IsModulus ω ∧ Osgood ω ∧ g.HasTimeModulusAt ω x) :
    τ.coneCausality.CausallyPlain :=
  (τ.coneCausality_pushUp_of_osgood h).causallyPlain_of_chronalNeighbours τ.coneCausality_chronalNeighbours

/-- **`J⁺_U(x)` is in the closure of `I⁺_U(x)`**, for every open `U`: the conclusion of R5 as written in `programme/pde/QUESTIONS.md`. -/
theorem mem_closure_Iplus_of_osgood (h : ∀ x : M, ∃ ω, IsModulus ω ∧ Osgood ω ∧ g.HasTimeModulusAt ω x) {U : Opens M} {x y : M}
    (hxy : τ.coneCausality.le U x y) : y ∈ closure (τ.coneCausality.Iplus U {x}) := by
  refine mem_closure_iff_nhds.2 fun N hN ↦ ?_
  obtain ⟨O, hON, hO, hyO⟩ := mem_nhds_iff.1 hN
  obtain ⟨z, hz, hyz⟩ := (coneCausality_chronalNeighbours τ).2 (U ⊓ ⟨O, hO⟩) y ⟨τ.coneCausality.le_mem_right hxy, hyO⟩
  refine ⟨z, hON hz.2, ?_⟩
  simpa using ((Causal.Causality.pushUp_iff.1 (τ.coneCausality_pushUp_of_osgood h)) U).2 hxy (τ.coneCausality.lt_mono inf_le_left hyz)

/-- The same push-up for the piecewise C¹ causal curves. -/
theorem causality_pushUp_of_osgood (h : ∀ x : M, ∃ ω, IsModulus ω ∧ Osgood ω ∧ g.HasTimeModulusAt ω x) : τ.causality.PushUp := by
  have h1 := Causal.Causality.pushUp_iff.1 (τ.coneCausality_pushUp_of_osgood h)
  exact Causal.Causality.pushUp_iff.2 fun U x y z ↦
    ⟨fun h2 h3 ↦ coneCausality_lt_iff.1 ((h1 U).1 (coneCausality_lt_iff.2 h2) (le_coneCausality h3)),
      fun h2 h3 ↦ coneCausality_lt_iff.1 ((h1 U).2 (le_coneCausality h2) (coneCausality_lt_iff.2 h3))⟩

theorem causality_causallyPlain_of_osgood (h : ∀ x : M, ∃ ω, IsModulus ω ∧ Osgood ω ∧ g.HasTimeModulusAt ω x) : τ.causality.CausallyPlain :=
  (τ.causality_pushUp_of_osgood h).causallyPlain_of_chronalNeighbours τ.causality_chronalNeighbours

/-- **Every continuous metric which is locally of modulus `C ω`, `ω` satisfying Osgood's condition, has push-up and is causally plain.** -/
theorem coneCausality_of_hasLocalModulus {ω : ℝ → ℝ} (hω : IsModulus ω) (hO : Osgood ω) (h : g.HasLocalModulus ω) :
    τ.coneCausality.PushUp ∧ τ.coneCausality.CausallyPlain :=
  have h1 : ∀ x : M, ∃ ω, IsModulus ω ∧ Osgood ω ∧ g.HasTimeModulusAt ω x := fun x ↦ ⟨ω, hω, hO, h.hasTimeModulusAt x⟩
  ⟨τ.coneCausality_pushUp_of_osgood h1, τ.coneCausality_causallyPlain_of_osgood h1⟩

/-- **The locally Lipschitz case is the instance `ω(s) = s`**: another proof of `coneCausality_pushUp` and `coneCausality_causallyPlain`. -/
theorem coneCausality_of_isLocallyLipschitz [IsManifold 𝓘(ℝ, E) 2 M] (hg : g.IsLocallyLipschitz) :
    τ.coneCausality.PushUp ∧ τ.coneCausality.CausallyPlain :=
  τ.coneCausality_of_hasLocalModulus isConcaveModulus_id.isModulus osgood_id (g.isLocallyLipschitz_iff_hasLocalModulus.1 hg)

/-- **Log-Lipschitz metrics**: `ω(s) = s log (1/s)` near `0`. -/
theorem coneCausality_of_logLipschitz (h : g.HasLocalModulus logModulus) : τ.coneCausality.PushUp ∧ τ.coneCausality.CausallyPlain :=
  τ.coneCausality_of_hasLocalModulus isConcaveModulus_logModulus.isModulus osgood_logModulus h

end Main

end TimeOrientation

end Lorentz
