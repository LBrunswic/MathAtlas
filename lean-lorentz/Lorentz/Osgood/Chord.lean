import Causal.Cone.Limit
import Lorentz.Hypersurface.Linear

/-!
# A Lipschitz curve which is timelike with a margin is a timelike polygon, for a continuous field of forms

Programme target `T-lor-osgood-bubble`, step 2. No manifold, no label. `E` is a normed space, `G` a continuous field of Lorentzian
forms on an open set `O` of `E`, and `T` a constant vector, timelike on `O`.

* `InCone B T v`: `B(v, v) ≤ 0` and `B(v, T) ≤ 0`, that is, `v` is `0` or causal on the side of `T`.
  `IsLorentzForm.pairing_nonpos`, `IsLorentzForm.inCone_of_forall`: this cone is its own dual. `InCone.add_smul`.
* `TimeSegment G O T p q`: along the segment from `p` to `q`, in `O`, the vector `q - p` is timelike on the side of `T`.
* **`transGen_timeSegment`**: a Lipschitz curve of `O` with `G(σ', σ') ≤ -δ` and `G(σ', T) ≤ -δ` almost everywhere, `δ > 0`,
  is followed by a chain of such segments.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory Relation
open scoped NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### One form -/

/-- `v` is `0` or causal, on the side of the timelike vector `T`. -/
def InCone (B : E →L[ℝ] E →L[ℝ] ℝ) (T v : E) : Prop := B v v ≤ 0 ∧ B v T ≤ 0

variable {B : E →L[ℝ] E →L[ℝ] ℝ} {T v w : E}

theorem IsLorentzForm.nonneg_of_orthogonal (hB : IsLorentzForm B) (hT : B T T < 0) (h : B T v = 0) : 0 ≤ B v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (hB.pos_of_orthogonal hT h hv).le

/-- Two vectors of the cone have a nonpositive product. -/
theorem IsLorentzForm.pairing_nonpos (hB : IsLorentzForm B) (hT : B T T < 0) (hv : InCone B T v) (hw : InCone B T w) : B v w ≤ 0 := by
  have key : ∀ {u}, InCone B T u → B u T = 0 → u = 0 := fun {u} hu h0 ↦ by
    by_contra hne
    exact absurd (hB.pos_of_orthogonal hT ((hB.symm _ _).trans h0) hne) (not_lt.2 hu.1)
  rcases hv.2.lt_or_eq with h1 | h1
  · rcases hw.2.lt_or_eq with h2 | h2
    · have h3 := hB.nonneg_of_orthogonal hT (v := B w T • v - B v T • w) (by
        simp only [map_sub, map_smul, smul_eq_mul, hB.symm T v, hB.symm T w]; ring)
      have h4 : B (B w T • v - B v T • w) (B w T • v - B v T • w) =
          B w T ^ 2 * B v v - 2 * (B w T * B v T) * B v w + B v T ^ 2 * B w w := by
        simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, hB.symm w v]; ring
      rw [h4] at h3
      have h5 := mul_pos_of_neg_of_neg h2 h1
      have h6 := mul_nonneg (sq_nonneg (B w T)) (neg_nonneg.2 hv.1)
      have h7 := mul_nonneg (sq_nonneg (B v T)) (neg_nonneg.2 hw.1)
      by_contra hc
      have := mul_pos h5 (not_le.1 hc)
      nlinarith
    · rw [key hw h2]; simp
  · rw [key hv h1]; simp

/-- **The cone is its own dual.** -/
theorem IsLorentzForm.inCone_of_forall (hB : IsLorentzForm B) (hT : B T T < 0) (h : ∀ u, InCone B T u → B v u ≤ 0) : InCone B T v := by
  have h1 : B v T ≤ 0 := h T ⟨hT.le, hT.le⟩
  refine ⟨?_, h1⟩
  set a := -B T T with ha
  have ha0 : 0 < a := neg_pos.2 hT
  set w := v + (B v T / a) • T with hw
  have hwT : B w T = 0 := by
    simp only [hw, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [show B T T = -a by rw [ha, neg_neg]]; field_simp; ring
  have hww : B w w = B v v + B v T ^ 2 / a := by
    simp only [hw, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hB.symm T v]
    rw [show B T T = -a by rw [ha, neg_neg]]; field_simp; ring
  have hvw : B v w = B w w := by
    rw [hww]
    simp only [hw, map_add, map_smul, smul_eq_mul]; ring
  have hr : 0 ≤ B w w := hB.nonneg_of_orthogonal hT ((hB.symm _ _).trans hwT)
  set l := √(B w w / a) with hl
  have hl2 : l ^ 2 * a = B w w := by rw [hl, Real.sq_sqrt (by positivity)]; field_simp
  have hl0 : 0 ≤ l := Real.sqrt_nonneg _
  have h2 := h (w + l • T) (by
    constructor
    · simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hwT, hB.symm T w]
      rw [show B T T = -a by rw [ha, neg_neg]]; nlinarith
    · simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hwT]
      nlinarith)
  simp only [map_add, map_smul, smul_eq_mul, hvw] at h2
  -- `r ≤ l |B(v, T)|`, with `l² a = r`
  have h3 : B w w * a ≤ B v T ^ 2 := by
    by_contra hc
    have hc := not_le.1 hc
    have hr0 : 0 < B w w := by
      by_contra h0
      have : B w w = 0 := le_antisymm (not_lt.1 h0) hr
      rw [this, zero_mul] at hc; exact absurd hc (not_lt.2 (sq_nonneg _))
    have h4 : B w w ^ 2 ≤ (l * -B v T) ^ 2 := pow_le_pow_left₀ hr (by linarith) 2
    have h5 : (l * -B v T) ^ 2 * a = B w w * B v T ^ 2 := by rw [← hl2]; ring
    have h6 := mul_le_mul_of_nonneg_right h4 ha0.le
    rw [h5] at h6
    have h7 := mul_lt_mul_of_pos_left hc hr0
    nlinarith
  rw [hww, add_mul, div_mul_cancel₀ _ ha0.ne'] at h3
  by_contra hc
  have := mul_pos (not_le.1 hc) ha0
  linarith

theorem InCone.add_smul (hB : IsLorentzForm B) (hT : B T T < 0) (hv : InCone B T v) {k : ℝ} (hk : 0 < k) :
    B (v + k • T) (v + k • T) < 0 ∧ B (v + k • T) T < 0 := by
  constructor
  · simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hB.symm T v]
    nlinarith [mul_pos hk hk, mul_nonneg hk.le (neg_nonneg.2 hv.2), hv.1, mul_pos (mul_pos hk hk) (neg_pos.2 hT)]
  · simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    nlinarith [hv.2, mul_pos hk (neg_pos.2 hT)]

/-- The increment of a curve whose velocities are in the cone, `k T` being removed, is timelike. -/
theorem IsLorentzForm.increment (hB : IsLorentzForm B) (hT : B T T < 0) {σ : ℝ → E} {K : ℝ≥0} {c d : ℝ} (hcd : c < d)
    (hK : LipschitzOnWith K σ (Icc c d)) {k : ℝ} (hk : 0 < k)
    (hd : ∀ᵐ s : ℝ, s ∈ Ioo c d → ∃ v, HasDerivAt σ v s ∧ InCone B T (v - k • T)) :
    B (σ d - σ c) (σ d - σ c) < 0 ∧ B (σ d - σ c) T < 0 := by
  have h1 : InCone B T (σ d - σ c - (k * (d - c)) • T) := by
    refine hB.inCone_of_forall hT fun u hu ↦ ?_
    let ℓ : E →L[ℝ] ℝ := -(B.flip u)
    have hℓ : ∀ z, ℓ z = -(B z u) := fun z ↦ rfl
    have hm : MonotoneOn (fun s ↦ ℓ (σ s - (k * s) • T)) (Icc c d) := by
      refine Causal.monotoneOn_of_ae_deriv_nonneg (fun t _ ↦ ?_) ?_
      · have h2 : LipschitzWith ‖k • T‖₊ fun s : ℝ ↦ (k * s) • T := LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [dist_eq_norm, ← sub_smul, ← mul_sub, mul_comm, mul_smul, norm_smul, coe_nnnorm, mul_comm, Real.dist_eq, Real.norm_eq_abs]
        exact ⟨_, _, self_mem_nhdsWithin, ℓ.lipschitz.comp_lipschitzOnWith (hK.sub h2.lipschitzOnWith)⟩
      · filter_upwards [hd] with s hs hsI
        obtain ⟨v, hv, hc⟩ := hs hsI
        have h2 : HasDerivAt (fun s : ℝ ↦ (k * s) • T) (k • T) s := by
          simpa using (((hasDerivAt_id s).const_mul k).smul_const T)
        have h4 : HasDerivAt (fun s ↦ ℓ (σ s - (k * s) • T)) (ℓ (v - k • T)) s := ℓ.hasFDerivAt.comp_hasDerivAt s (hv.sub h2)
        rw [h4.deriv, hℓ]
        exact neg_nonneg.2 (hB.pairing_nonpos hT hc hu)
    have h2 := hm (left_mem_Icc.2 hcd.le) (right_mem_Icc.2 hcd.le) hcd.le
    simp only [hℓ] at h2
    have h3 : B (σ d - σ c - (k * (d - c)) • T) u = B (σ d - (k * d) • T) u - B (σ c - (k * c) • T) u := by
      simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]; ring
    rw [h3]; linarith
  have h2 := h1.add_smul hB hT (mul_pos hk (sub_pos.2 hcd))
  rwa [sub_add_cancel] at h2

/-! ### A continuous field of forms -/

variable {G : E → E →L[ℝ] E →L[ℝ] ℝ} {O : Set E}

/-- **The segment from `p` to `q` is timelike**, in `O` and on the side of `T`. -/
def TimeSegment (G : E → E →L[ℝ] E →L[ℝ] ℝ) (O : Set E) (T p q : E) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, p + t • (q - p) ∈ O ∧ G (p + t • (q - p)) (q - p) (q - p) < 0 ∧ G (p + t • (q - p)) (q - p) T < 0

/-- **A Lipschitz curve which is timelike with a margin is followed by a timelike polygon.** -/
theorem transGen_timeSegment (hO : IsOpen O) (hG : ContinuousOn G O) (hL : ∀ y ∈ O, IsLorentzForm (G y)) (hT : ∀ y ∈ O, G y T T < 0)
    {σ : ℝ → E} {K : ℝ≥0} {a b : ℝ} (hab : a < b) (hK : LipschitzOnWith K σ (Icc a b)) (hσ : ∀ s ∈ Icc a b, σ s ∈ O) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ᵐ s : ℝ, s ∈ Ioo a b → ∃ v, HasDerivAt σ v s ∧ G (σ s) v v ≤ -δ ∧ G (σ s) v T ≤ -δ) :
    TransGen (TimeSegment G O T) (σ a) (σ b) := by
  have hσc := hK.continuousOn
  have hKc : IsCompact (σ '' Icc a b) := isCompact_Icc.image_of_continuousOn hσc
  have hKO : σ '' Icc a b ⊆ O := by rintro _ ⟨s, hs, rfl⟩; exact hσ s hs
  obtain ⟨N, hN⟩ : ∃ N, ∀ y ∈ σ '' Icc a b, ‖G y‖ ≤ N := by
    obtain ⟨N, hN⟩ := hKc.exists_bound_of_continuousOn (hG.mono hKO).norm
    exact ⟨N, fun y hy ↦ by simpa using hN y hy⟩
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN _ ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩)
  -- the constants
  set A : ℝ := K * K + K * ‖T‖ with hA
  have hA0 : 0 ≤ A := by positivity
  set A' : ℝ := 2 * ((N + 1) * K * ‖T‖) + (N + 1) * ‖T‖ * ‖T‖ with hA'
  have hA'0 : 0 ≤ A' := by positivity
  set η : ℝ := min 1 (δ / (2 * (A + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηA : η * A ≤ δ / 2 := by
    have h1 : η ≤ δ / (2 * (A + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  set k : ℝ := δ / (2 * (A' + 1)) with hk
  have hk0 : 0 < k := by positivity
  have hkA : k * A' ≤ δ / 2 := by
    have h1 : k * (2 * (A' + 1)) = δ := by rw [hk]; field_simp
    nlinarith
  -- uniform continuity of `G` near the curve
  obtain ⟨ρ, hρ, hunif⟩ : ∃ ρ > 0, ∀ s ∈ Icc a b, ∀ q, dist q (σ s) < ρ → q ∈ O ∧ ‖G q - G (σ s)‖ < η := by
    have h1 : IsOpen ((O ×ˢ O) ∩ (fun p : E × E ↦ ‖G p.1 - G p.2‖) ⁻¹' Iio η) := by
      refine ContinuousOn.isOpen_inter_preimage ?_ (hO.prod hO) isOpen_Iio
      exact ((hG.comp continuousOn_fst fun p hp ↦ hp.1).sub (hG.comp continuousOn_snd fun p hp ↦ hp.2)).norm
    have h2 : IsCompact ((fun y : E ↦ (y, y)) '' (σ '' Icc a b)) := hKc.image (by fun_prop)
    obtain ⟨ρ, hρ, hsub⟩ := h2.exists_thickening_subset_open h1 (by
      rintro _ ⟨y, hy, rfl⟩; exact ⟨⟨hKO hy, hKO hy⟩, by simpa using hη0⟩)
    refine ⟨ρ, hρ, fun s hs q hq ↦ ?_⟩
    have h3 : (q, σ s) ∈ Metric.thickening ρ ((fun y : E ↦ (y, y)) '' (σ '' Icc a b)) :=
      Metric.mem_thickening_iff.2 ⟨(σ s, σ s), ⟨_, ⟨s, hs, rfl⟩, rfl⟩, by rw [Prod.dist_eq, dist_self]; exact max_lt hq hρ⟩
    exact ⟨(hsub h3).1.1, (hsub h3).2⟩
  -- the velocities are in the cones at the near points
  have hcone : ∀ᵐ s : ℝ, s ∈ Ioo a b → ∃ v, HasDerivAt σ v s ∧ ∀ q, dist q (σ s) < ρ → InCone (G q) T (v - k • T) := by
    filter_upwards [hd] with s hs hsI
    obtain ⟨v, hv, h1, h2⟩ := hs hsI
    have hsI' := Ioo_subset_Icc_self hsI
    have hvK : ‖v‖ ≤ K := hv.le_of_lipschitzOn (Icc_mem_nhds hsI.1 hsI.2) hK
    refine ⟨v, hv, fun q hq ↦ ?_⟩
    obtain ⟨hqO, hqη⟩ := hunif s hsI' q hq
    have hbd : ∀ x y : E, |G q x y - G (σ s) x y| ≤ η * ‖x‖ * ‖y‖ := fun x y ↦ by
      have h3 := (G q - G (σ s)).le_opNorm₂ x y
      rw [Real.norm_eq_abs] at h3
      exact h3.trans (by gcongr)
    have hqN : ‖G q‖ ≤ N + 1 := by
      have h3 := norm_add_le (G q - G (σ s)) (G (σ s))
      rw [sub_add_cancel] at h3
      linarith [hN _ ⟨s, hsI', rfl⟩]
    have hTT := hT q hqO
    have hsy := (hL q hqO).symm T v
    have e1 := (abs_le.1 (hbd v v)).2
    have e2 := (abs_le.1 (hbd v T)).2
    have hK0 : (0 : ℝ) ≤ K := K.2
    have e3 : η * ‖v‖ * ‖v‖ ≤ η * (K * K) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul hvK hvK (norm_nonneg _) hK0) hη0.le
    have e4 : η * ‖v‖ * ‖T‖ ≤ η * (K * ‖T‖) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvK (norm_nonneg _)) hη0.le
    have e5 : |G q v T| ≤ (N + 1) * K * ‖T‖ := by
      have h3 := (G q).le_opNorm₂ v T
      rw [Real.norm_eq_abs] at h3
      exact h3.trans (by gcongr)
    have e6 : |G q T T| ≤ (N + 1) * ‖T‖ * ‖T‖ := by
      have h3 := (G q).le_opNorm₂ T T
      rw [Real.norm_eq_abs] at h3
      exact h3.trans (by gcongr)
    have e5' := (abs_le.1 e5).1
    have e6' := (abs_le.1 e6).1
    have p1 : 0 ≤ η * (K * K) := by positivity
    have p2 : 0 ≤ η * (K * ‖T‖) := by positivity
    have p3 : 0 ≤ k * ((N + 1) * K * ‖T‖) := by positivity
    have p4 : 0 ≤ k * ((N + 1) * ‖T‖ * ‖T‖) := by positivity
    rw [hA, mul_add] at hηA
    have hkA' : 2 * (k * ((N + 1) * K * ‖T‖)) + k * ((N + 1) * ‖T‖ * ‖T‖) ≤ δ / 2 := by
      refine le_trans (le_of_eq ?_) hkA
      rw [hA']; ring
    clear_value A A' η k
    constructor
    · simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, hsy]
      have e7 := mul_le_mul_of_nonneg_left e5' hk0.le
      have e8 := mul_nonneg (mul_nonneg hk0.le hk0.le) (neg_nonneg.2 hTT.le)
      have e9 : G q v v - k * G q v T - k * (G q v T - k * G q T T) = G q v v - 2 * (k * G q v T) - k * k * -G q T T := by ring
      rw [mul_neg] at e7
      linarith
    · simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
      have e7 := mul_le_mul_of_nonneg_left e6' hk0.le
      rw [mul_neg] at e7
      linarith
  -- short pieces
  set h : ℝ := ρ / (K + 1) with hh
  have hh0 : 0 < h := by have : (0 : ℝ) ≤ K := K.2; positivity
  have hshort : ∀ c d, a ≤ c → c < d → d ≤ b → d - c < h → TimeSegment G O T (σ c) (σ d) := by
    intro c d hc hcd hdb hlen t ht
    have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hc hdb
    have hdist : ∀ s ∈ Icc c d, dist (σ c + t • (σ d - σ c)) (σ s) < ρ := fun s hs ↦ by
      have h1 : ∀ s' ∈ Icc c d, σ s' ∈ Metric.ball (σ s) ρ := fun s' hs' ↦ by
        refine (hK.dist_le_mul _ (hsub hs') _ (hsub hs)).trans_lt ?_
        have h2 : dist s' s ≤ d - c := by rw [Real.dist_eq, abs_le]; constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
        have hK0 : (0 : ℝ) ≤ K := K.2
        rw [hh, lt_div_iff₀ (by positivity)] at hlen
        nlinarith [mul_le_mul_of_nonneg_left h2 hK0]
      exact (convex_ball (σ s) ρ).add_smul_sub_mem (h1 c ⟨le_rfl, hcd.le⟩) (h1 d ⟨hcd.le, le_rfl⟩) ht
    have hqO := (hunif c (hsub ⟨le_rfl, hcd.le⟩) _ (hdist c ⟨le_rfl, hcd.le⟩)).1
    refine ⟨hqO, (hL _ hqO).increment (hT _ hqO) hcd (hK.mono hsub) hk0 ?_⟩
    filter_upwards [hcone] with s hs hsI
    obtain ⟨v, hv, h1⟩ := hs ⟨hc.trans_lt hsI.1, hsI.2.trans_le hdb⟩
    exact ⟨v, hv, h1 _ (hdist s (Ioo_subset_Icc_self hsI))⟩
  -- all pieces
  have key : ∀ n : ℕ, ∀ c d, a ≤ c → c < d → d ≤ b → d - c < n * (h / 2) → TransGen (TimeSegment G O T) (σ c) (σ d) := by
    intro n
    induction n with
    | zero => intro c d _ h1 _ h2; simp at h2; linarith
    | succ n ih =>
      intro c d hc hcd hdb hlen
      rcases lt_or_ge (d - c) h with h1 | h1
      · exact .single (hshort c d hc hcd hdb h1)
      · refine .head (hshort c (c + h / 2) hc (by linarith) (by linarith) (by linarith)) (ih _ _ (by linarith) (by linarith) hdb ?_)
        push_cast at hlen; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (h / 2))
  exact key n a b le_rfl hab le_rfl (by rwa [div_lt_iff₀ (by positivity)] at hn)

end Lorentz
