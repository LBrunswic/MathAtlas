import Causal.Remarks.MisnerCone.Model
import Causal.Remarks.Tarentin

/-!
# The causality of the Misner cone

**No label is certified here**; assembled and scoped in
`Causal.Remarks.MisnerCone`.
Cited, unmarked: `cexemple:misner_tarentin` — `ETT.tex:1368`.

`Misner.causality β`: `x ≤_U y` (`x ≪_U y`) iff a future causal (chronological) curve of `U` joins
them, a continuous curve along which developments are locally causally (chronologically) related.
It glues (`precausality_glues`), `≪_U` is open (`isOpen_CLt_right`, `isOpen_CLt_left`, points of
the line included), it is causally arc-connected (`causallyArcConnected`). At a point `p` of the
line:

* `J⁻_U(p) = {p}` in every open `U` (`Jminus_axis`), `I⁻_U(p) = ∅` (`Iminus_axis`);
* `J⁺(p) = {T ≥ |y - y_p|}`, `I⁺(p) = {T > |y - y_p|}` (`Jplus_axis`, `Iplus_axis`), and `J⁺(p)` is
  not a neighbourhood of `p` (`Jplus_axis_notMem_nhds`, the fact ruled by DEC-170);
* a future causal curve through `p` is constant before `p` (`curve_const_before`), a past causal
  curve issued from `p` is constant (`past_curve_const`).

So the cone is not tarentin (`not_tarentin`). The proofs follow `Causal.Port.E0Causality`.

Target `T-loc-misner-cone`. Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via
`lakefile.toml`.
-/

namespace Causal

open Set Filter Topology Function Complex TopologicalSpace
open scoped Real

namespace Misner

open E0 (rad rad_nonneg rad_eq_zero rad_pos continuous_rad axis Polar polar_arg NullCone NullConeLt
  seg seg_zero seg_one seg_mem_of_convex polar_add_arg_div isOpen_nullConeLt
  abs_arg_sub_arg_le relOn isRelFamily_relOn curveOn_of_continuousOn curveOn_const curve_append)

variable {β : ℝ} {x y z p : ℝ × ℂ} {θ₁ θ₂ : ℝ} {U V : Opens (ℝ × ℂ)}

/-! ### Curves -/

variable (β) in
/-- `x ≤_U y`: a future causal curve of `U` from `x` to `y`, a continuous curve along which the
developments are locally causally related. -/
def CLe (U : Opens (ℝ × ℂ)) (x y : ℝ × ℂ) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ ∃ c : ℝ → ℝ × ℂ, CurveOn (relOn (Le β)) U c a b ∧ c a = x ∧ c b = y

variable (β) in
/-- `x ≪_U y`: a future chronological curve of `U` over a non-trivial segment. -/
def CLt (U : Opens (ℝ × ℂ)) (x y : ℝ × ℂ) : Prop :=
  ∃ a b : ℝ, a < b ∧ ∃ c : ℝ → ℝ × ℂ, CurveOn (relOn (Lt β)) U c a b ∧ c a = x ∧ c b = y

variable (β) in
theorem isRelFamily_le : IsRelFamily (relOn (Le β)) := isRelFamily_relOn Le.trans

variable (β) in
theorem isRelFamily_lt : IsRelFamily (relOn (Lt β)) := isRelFamily_relOn Lt.trans

theorem CLe.le (h : CLe β U x y) : Le β x y := by
  obtain ⟨a, b, hab, c, hc, rfl, rfl⟩ := h
  rcases hab.lt_or_eq with hab | hab
  · exact (hc.rel_of_lt (isRelFamily_le β) le_rfl hab le_rfl).2.2
  · rw [hab]; exact le_refl' β _

theorem CLt.lt (h : CLt β U x y) : Lt β x y := by
  obtain ⟨a, b, hab, c, hc, rfl, rfl⟩ := h
  exact (hc.rel_of_lt (isRelFamily_lt β) le_rfl hab le_rfl).2.2

theorem CLe.mem_left (h : CLe β U x y) : x ∈ U := by
  obtain ⟨a, b, hab, c, hc, rfl, -⟩ := h; exact hc.mem a ⟨le_rfl, hab⟩

theorem CLe.mem_right (h : CLe β U x y) : y ∈ U := by
  obtain ⟨a, b, hab, c, hc, -, rfl⟩ := h; exact hc.mem b ⟨hab, le_rfl⟩

theorem CLt.cle (h : CLt β U x y) : CLe β U x y := by
  obtain ⟨a, b, hab, c, hc, h1, h2⟩ := h
  exact ⟨a, b, hab.le, c, hc.imp fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.le⟩, h1, h2⟩

theorem CLe.refl (hx : x ∈ U) : CLe β U x x := ⟨0, 0, le_rfl, _, curveOn_const hx, rfl, rfl⟩

theorem CLe.trans (h₁ : CLe β U x y) (h₂ : CLe β U y z) : CLe β U x z := by
  obtain ⟨a, b, hab, c, hc, rfl, rfl⟩ := h₁
  obtain ⟨a', b', hab', c', hc', h1, rfl⟩ := h₂
  obtain ⟨d, hd, hda, hdb⟩ := curve_append (isRelFamily_le β) hc hc' hab hab' h1.symm
  exact ⟨a, _, by linarith, d, hd, hda, hdb⟩

theorem CLt.trans (h₁ : CLt β U x y) (h₂ : CLt β U y z) : CLt β U x z := by
  obtain ⟨a, b, hab, c, hc, rfl, rfl⟩ := h₁
  obtain ⟨a', b', hab', c', hc', h1, rfl⟩ := h₂
  obtain ⟨d, hd, hda, hdb⟩ := curve_append (isRelFamily_lt β) hc hc' hab.le hab'.le h1.symm
  exact ⟨a, _, by linarith, d, hd, hda, hdb⟩

theorem CLe.mono (hVU : V ≤ U) (h : CLe β V x y) : CLe β U x y := by
  obtain ⟨a, b, hab, c, hc, h1, h2⟩ := h
  exact ⟨a, b, hab, c, hc.mono_opens (isRelFamily_le β) hVU, h1, h2⟩

theorem CLt.mono (hVU : V ≤ U) (h : CLt β V x y) : CLt β U x y := by
  obtain ⟨a, b, hab, c, hc, h1, h2⟩ := h
  exact ⟨a, b, hab, c, hc.mono_opens (isRelFamily_lt β) hVU, h1, h2⟩

section Segments

variable [Fact (0 < β)]

theorem cle_of_seg (hx : Polar x θ₁) (hy : Polar y θ₂) (h : NullCone (lift β y θ₂ - lift β x θ₁))
    (hU : ∀ s ∈ Icc (0 : ℝ) 1, unlift β (seg (lift β x θ₁) (lift β y θ₂) s) ∈ U) : CLe β U x y :=
  ⟨0, 1, zero_le_one, _, curveOn_unlift_seg (adm_lift x θ₁) (adm_lift y θ₂) h hU,
    by simp only [seg_zero, unlift_lift hx], by simp only [seg_one, unlift_lift hy]⟩

theorem clt_of_seg (hx : Polar x θ₁) (hy : Polar y θ₂)
    (h : NullConeLt (lift β y θ₂ - lift β x θ₁))
    (hU : ∀ s ∈ Icc (0 : ℝ) 1, unlift β (seg (lift β x θ₁) (lift β y θ₂) s) ∈ U) : CLt β U x y :=
  ⟨0, 1, zero_lt_one, _, curveOn_unlift_seg_lt (adm_lift x θ₁) (adm_lift y θ₂) h hU,
    by simp only [seg_zero, unlift_lift hx], by simp only [seg_one, unlift_lift hy]⟩

/-- Globally, a causal relation of developments is realised by a straight segment. -/
theorem cle_top_iff : CLe β ⊤ x y ↔ Le β x y :=
  ⟨CLe.le, fun ⟨_, _, hx, hy, h⟩ => cle_of_seg hx hy h fun _ _ => trivial⟩

theorem clt_top_iff : CLt β ⊤ x y ↔ Lt β x y :=
  ⟨CLt.lt, fun ⟨_, _, hx, hy, h⟩ => clt_of_seg hx hy h fun _ _ => trivial⟩

end Segments

/-! ### Openness of the chronological relation -/

section Open

/-- Small balls centred on the line: `w₁ ≼ w ≼ w₂` with `w₁, w₂` in the ball of radius `δ` puts `w`
in the ball of radius `2δ`. -/
theorem mem_ball_of_le_of_le {δ : ℝ} {w₁ w w₂ : ℝ × ℂ} (hx : x ∈ axis) (h₁ : Le β w₁ w)
    (h₂ : Le β w w₂) (hw₁ : w₁ ∈ Metric.ball x δ) (hw₂ : w₂ ∈ Metric.ball x δ) :
    w ∈ Metric.ball x (2 * δ) := by
  have hx0 : x.2 = 0 := hx
  have c₁ := h₁.closed
  have c₂ := h₂.closed
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hw₁ hw₂ ⊢
  rw [Real.dist_eq, abs_lt] at hw₁ hw₂ ⊢
  simp only [hx0, dist_zero_right] at hw₁ hw₂ ⊢
  have h2 : ‖w.2‖ ≤ ‖w₂.2‖ := c₂.1
  have h3 := abs_le.1 c₁.2
  have h4 : rad w = ‖w.2‖ := rfl
  have h5 := rad_nonneg w₁
  have h6 := norm_nonneg w.2
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

variable [Fact (0 < β)]

/-- **`I⁺_U(x)` is open.** -/
theorem isOpen_CLt_right (U : Opens (ℝ × ℂ)) (x : ℝ × ℂ) : IsOpen {y | CLt β U x y} := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨a, b, hab, c, hc, rfl, rfl⟩
  have hLt : Lt β (c a) (c b) := (hc.rel_of_lt (isRelFamily_lt β) le_rfl hab le_rfl).2.2
  have hry : 0 < rad (c b) := (rad_nonneg _).trans_lt hLt.closed.1
  have hy0 : (c b).2 ≠ 0 := norm_pos_iff.1 hry
  set Q := lift β (c b) (arg (c b).2) with hQdef
  have hQy : unlift β Q = c b := unlift_lift (polar_arg _)
  have hQb : 0 < Q.1 ∧ 0 < Q.2.1 := ⟨mul_pos hry (Real.exp_pos _), mul_pos hry (Real.exp_pos _)⟩
  -- a ball around `Q` read inside `U`, off the axis
  have hUQ : unlift β ⁻¹' U ∩ {R : ℝ × ℝ × ℝ | 0 < R.1 ∧ 0 < R.2.1} ∈ 𝓝 Q := by
    refine Filter.inter_mem ((continuousAt_unlift hQb.1.ne' hQb.2.ne').preimage_mem_nhds ?_)
      (((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_const continuous_snd.fst)).mem_nhds hQb)
    rw [hQy]; exact U.isOpen.mem_nhds (hc.mem b ⟨hab.le, le_rfl⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hUQ
  -- a point `z = c s₀` of the curve just before `b`, with `locLift z` near `Q`
  have hφ := continuousAt_locLift (β := β) hy0
  rw [ContinuousAt, locLift_self hy0] at hφ
  have hpre : c ⁻¹' (locLift β (c b) ⁻¹' Metric.ball Q (ε / 2)) ∈ 𝓝[Icc a b] b :=
    (hc.continuousOn (isRelFamily_lt β)) b ⟨hab.le, le_rfl⟩ (hφ (Metric.ball_mem_nhds Q (by
        linarith)))
  obtain ⟨δ₁, hδ₁, hδball⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel b ⟨hab.le, le_rfl⟩ U le_rfl (hc.mem b ⟨hab.le, le_rfl⟩)
  set s₀ := (max (max a l) (b - δ₁) + b) / 2 with hs₀
  have hs₀b : s₀ < b := by
    have : max (max a l) (b - δ₁) < b := max_lt (max_lt hab hl) (by linarith)
    rw [hs₀]; linarith
  have hs₀a : a ≤ s₀ := by
    have : a ≤ max (max a l) (b - δ₁) := (le_max_left _ _).trans (le_max_left _ _)
    rw [hs₀]; linarith
  have hs₀l : l < s₀ := by
    have : l ≤ max (max a l) (b - δ₁) := (le_max_right _ _).trans (le_max_left _ _)
    rw [hs₀]; linarith
  have hs₀δ : b - δ₁ < s₀ := by
    have : b - δ₁ ≤ max (max a l) (b - δ₁) := le_max_right _ _
    rw [hs₀]; linarith
  have hs₀mem : s₀ ∈ Icc a b := ⟨hs₀a, hs₀b.le⟩
  have hzy : Lt β (c s₀) (c b) := (hrel s₀ hs₀mem b ⟨hab.le, le_rfl⟩ hs₀l hs₀b hu).2.2
  set P := locLift β (c b) (c s₀) with hPdef
  have hPball : P ∈ Metric.ball Q (ε / 2) := by
    refine hδball ⟨?_, hs₀mem⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hPz : unlift β P = c s₀ := unlift_lift (polar_add_arg_div _ _ hy0)
  have hcone : NullConeLt (Q - P) := by
    refine hzy.of_polar (polar_add_arg_div _ _ hy0) (polar_arg _) ?_
    rw [show arg (c b).2 - (arg (c b).2 + arg ((c s₀).2 / (c b).2)) =
      -arg ((c s₀).2 / (c b).2) by ring, abs_neg]
    exact Complex.abs_arg_le_pi _
  -- the neighbourhood
  have hS : IsOpen (Metric.ball Q (ε / 2) ∩ {Q' | NullConeLt (Q' - P)}) :=
    Metric.isOpen_ball.inter (isOpen_nullConeLt.preimage (continuous_id.sub continuous_const))
  have hφ' := continuousAt_locLift (β := β) hy0
  refine Filter.mem_of_superset (hφ'.preimage_mem_nhds (hS.mem_nhds ?_)) ?_
  · rw [locLift_self hy0]; exact ⟨Metric.mem_ball_self (by linarith), hcone⟩
  · rintro y' ⟨hy'b, hy'c⟩
    set Q' := locLift β (c b) y'
    have hQ'y : unlift β Q' = y' := unlift_lift (polar_add_arg_div _ _ hy0)
    have hsegU : ∀ s ∈ Icc (0 : ℝ) 1, unlift β (seg P Q' s) ∈ U := fun s hs => by
      have := seg_mem_of_convex (convex_ball Q (ε / 2)) hPball hy'b hs
      exact (hball (Metric.ball_subset_ball (by linarith) this)).1
    have hPadm : Adm P := Or.inl (hball (Metric.ball_subset_ball (by linarith) hPball)).2
    have hseg := curveOn_unlift_seg_lt hPadm (adm_lift _ _) hy'c hsegU
    have hres : CurveOn (relOn (Lt β)) U c a s₀ :=
      hc.restrict le_rfl hs₀b.le le_rfl fun t ht => hc.mem t ⟨ht.1, ht.2.trans hs₀b.le⟩
    obtain ⟨d, hd, hda, hdb⟩ := curve_append (isRelFamily_lt β) hres hseg hs₀a zero_le_one
      (by simp only [seg_zero, hPz])
    refine ⟨a, _, by linarith, d, hd, hda, ?_⟩
    rw [hdb, seg_one]; exact hQ'y


/-- **`I⁻_U(y)` is open**, points of the line included. -/
theorem isOpen_CLt_left (U : Opens (ℝ × ℂ)) (y : ℝ × ℂ) : IsOpen {x | CLt β U x y} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨a, b, hab, c, hc, rfl, hcb⟩
  have haU : c a ∈ U := hc.mem a ⟨le_rfl, hab.le⟩
  obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel a ⟨le_rfl, hab.le⟩ U le_rfl haU
  -- the tail of the curve from `c s₀` to `y`
  have htail : ∀ s₀ ∈ Ioo a b, ∀ x' : ℝ × ℂ, ∀ d : ℝ → ℝ × ℂ, CurveOn (relOn (Lt β)) U d 0 1 →
      d 0 = x' → d 1 = c s₀ → CLt β U x' y := by
    intro s₀ hs₀ x' d hd hd0 hd1
    have hres : CurveOn (relOn (Lt β)) U c s₀ b :=
      hc.restrict hs₀.1.le le_rfl le_rfl fun t ht => hc.mem t ⟨hs₀.1.le.trans ht.1, ht.2⟩
    obtain ⟨e, he, hea, heb⟩ := curve_append (isRelFamily_lt β) hd hres zero_le_one hs₀.2.le hd1
    exact ⟨0, _, by linarith [hs₀.2], e, he, hea.trans hd0, heb.trans hcb⟩
  rcases (rad_nonneg (c a)).lt_or_eq with hrx | hrx
  · -- off the axis: the local lift at `x`
    have hx0 : (c a).2 ≠ 0 := norm_pos_iff.1 hrx
    set P := lift β (c a) (arg (c a).2) with hPdef
    have hPx : unlift β P = c a := unlift_lift (polar_arg _)
    have hPb : 0 < P.1 ∧ 0 < P.2.1 := ⟨mul_pos hrx (Real.exp_pos _), mul_pos hrx (Real.exp_pos _)⟩
    have hUP : unlift β ⁻¹' U ∩ {R : ℝ × ℝ × ℝ | 0 < R.1 ∧ 0 < R.2.1} ∈ 𝓝 P := by
      refine Filter.inter_mem ((continuousAt_unlift hPb.1.ne' hPb.2.ne').preimage_mem_nhds ?_)
        (((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_const continuous_snd.fst)).mem_nhds hPb)
      rw [hPx]; exact U.isOpen.mem_nhds haU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hUP
    have hφ := continuousAt_locLift (β := β) hx0
    rw [ContinuousAt, locLift_self hx0] at hφ
    have hpre : c ⁻¹' (locLift β (c a) ⁻¹' Metric.ball P (ε / 2)) ∈ 𝓝[Icc a b] a :=
      (hc.continuousOn (isRelFamily_lt β)) a ⟨le_rfl, hab.le⟩
        (hφ (Metric.ball_mem_nhds P (by linarith)))
    obtain ⟨δ₁, hδ₁, hδball⟩ := Metric.mem_nhdsWithin_iff.1 hpre
    set s₀ := (a + min (min b u) (a + δ₁)) / 2 with hs₀
    have hm : a < min (min b u) (a + δ₁) := lt_min (lt_min hab hu) (by linarith)
    have hs₀a : a < s₀ := by rw [hs₀]; linarith
    have hs₀b : s₀ < b := by
      have : min (min b u) (a + δ₁) ≤ b := (min_le_left _ _).trans (min_le_left _ _)
      rw [hs₀]; linarith
    have hs₀u : s₀ < u := by
      have : min (min b u) (a + δ₁) ≤ u := (min_le_left _ _).trans (min_le_right _ _)
      rw [hs₀]; linarith
    have hs₀δ : s₀ < a + δ₁ := by
      have : min (min b u) (a + δ₁) ≤ a + δ₁ := min_le_right _ _
      rw [hs₀]; linarith
    have hs₀mem : s₀ ∈ Icc a b := ⟨hs₀a.le, hs₀b.le⟩
    have hxz : Lt β (c a) (c s₀) := (hrel a ⟨le_rfl, hab.le⟩ s₀ hs₀mem hl hs₀a hs₀u).2.2
    set Q := locLift β (c a) (c s₀) with hQdef
    have hQball : Q ∈ Metric.ball P (ε / 2) := by
      refine hδball ⟨?_, hs₀mem⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    have hQz : unlift β Q = c s₀ := unlift_lift (polar_add_arg_div _ _ hx0)
    have hcone : NullConeLt (Q - P) := by
      refine hxz.of_polar (polar_arg _) (polar_add_arg_div _ _ hx0) ?_
      rw [show arg (c a).2 + arg ((c s₀).2 / (c a).2) - arg (c a).2 =
        arg ((c s₀).2 / (c a).2) by ring]
      exact Complex.abs_arg_le_pi _
    have hS : IsOpen (Metric.ball P (ε / 2) ∩ {P' | NullConeLt (Q - P')}) :=
      Metric.isOpen_ball.inter (isOpen_nullConeLt.preimage (continuous_const.sub continuous_id))
    have hφ' := continuousAt_locLift (β := β) hx0
    refine Filter.mem_of_superset (hφ'.preimage_mem_nhds (hS.mem_nhds ?_)) ?_
    · rw [locLift_self hx0]; exact ⟨Metric.mem_ball_self (by linarith), hcone⟩
    · rintro x' ⟨hx'b, hx'c⟩
      set P' := locLift β (c a) x'
      have hP'x : unlift β P' = x' := unlift_lift (polar_add_arg_div _ _ hx0)
      have hsegU : ∀ s ∈ Icc (0 : ℝ) 1, unlift β (seg P' Q s) ∈ U := fun s hs => by
        have := seg_mem_of_convex (convex_ball P (ε / 2)) hx'b hQball hs
        exact (hball (Metric.ball_subset_ball (by linarith) this)).1
      have hP'adm : Adm P' := Or.inl (hball (Metric.ball_subset_ball (by linarith) hx'b)).2
      exact htail s₀ ⟨hs₀a, hs₀b⟩ x' _ (curveOn_unlift_seg_lt hP'adm (adm_lift _ _) hx'c hsegU)
        (by simp only [seg_zero, hP'x]) (by simp only [seg_one]; exact hQz)
  · -- on the axis: a ball, order-convex, and the cone condition uniform in the angles
    have hxax : c a ∈ axis := rad_eq_zero.1 hrx.symm
    obtain ⟨δ₀, hδ₀, hδU⟩ := Metric.isOpen_iff.1 U.isOpen (c a) haU
    obtain ⟨δ, hδ, hδδ⟩ : ∃ δ > 0, 2 * δ = δ₀ := ⟨δ₀ / 2, by linarith, by ring⟩
    rw [← hδδ] at hδU
    have hpre : c ⁻¹' Metric.ball (c a) δ ∈ 𝓝[Icc a b] a :=
      (hc.continuousOn (isRelFamily_lt β)) a ⟨le_rfl, hab.le⟩ (Metric.ball_mem_nhds _ hδ)
    obtain ⟨δ₁, hδ₁, hδball⟩ := Metric.mem_nhdsWithin_iff.1 hpre
    set s₀ := (a + min (min b u) (a + δ₁)) / 2 with hs₀
    have hm : a < min (min b u) (a + δ₁) := lt_min (lt_min hab hu) (by linarith)
    have hs₀a : a < s₀ := by rw [hs₀]; linarith
    have hs₀b : s₀ < b := by
      have : min (min b u) (a + δ₁) ≤ b := (min_le_left _ _).trans (min_le_left _ _)
      rw [hs₀]; linarith
    have hs₀u : s₀ < u := by
      have : min (min b u) (a + δ₁) ≤ u := (min_le_left _ _).trans (min_le_right _ _)
      rw [hs₀]; linarith
    have hs₀δ : s₀ < a + δ₁ := by
      have : min (min b u) (a + δ₁) ≤ a + δ₁ := min_le_right _ _
      rw [hs₀]; linarith
    have hs₀mem : s₀ ∈ Icc a b := ⟨hs₀a.le, hs₀b.le⟩
    have hxz : Lt β (c a) (c s₀) := (hrel a ⟨le_rfl, hab.le⟩ s₀ hs₀mem hl hs₀a hs₀u).2.2
    have hzball : c s₀ ∈ Metric.ball (c a) δ := by
      refine hδball ⟨?_, hs₀mem⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    set z := c s₀
    have hzc := hxz.closed
    rw [← hrx, sub_zero] at hzc
    set G : ℝ × ℂ → ℝ := fun x' => (rad z - rad x') ^ 2 - (z.1 - x'.1) ^ 2 -
      2 * (rad x' * rad z) * (Real.cosh β - 1) with hG
    have hGc : Continuous G := by
      have := continuous_rad
      rw [hG]; fun_prop
    have hV : IsOpen (Metric.ball (c a) δ ∩ {x' | rad x' < rad z} ∩ {x' | 0 < G x'}) :=
      (Metric.isOpen_ball.inter (isOpen_lt continuous_rad continuous_const)).inter
        (isOpen_lt continuous_const hGc)
    refine Filter.mem_of_superset (hV.mem_nhds ⟨⟨Metric.mem_ball_self hδ, ?_⟩, ?_⟩) ?_
    · show rad (c a) < rad z
      rw [← hrx]; exact hzc.1
    · show 0 < G (c a)
      simp only [hG, ← hrx, zero_mul, mul_zero, sub_zero]
      have := sq_lt_sq' (abs_lt.1 hzc.2).1 (abs_lt.1 hzc.2).2
      linarith
    · rintro x' ⟨⟨hx'b, hx'r⟩, hx'G⟩
      have hcone : NullConeLt (lift β z (arg z.2) - lift β x' (arg x'.2)) := by
        rw [nullConeLt_lift_iff]
        refine ⟨hx'r, ?_⟩
        have hch : Real.cosh (rate β * (arg z.2 - arg x'.2)) ≤ Real.cosh β := by
          rw [Real.cosh_le_cosh, abs_mul]
          calc |rate β| * |arg z.2 - arg x'.2| ≤ |rate β| * (2 * π) :=
                mul_le_mul_of_nonneg_left (abs_arg_sub_arg_le _ _) (abs_nonneg _)
            _ = |β| := by
                nth_rewrite 2 [← rate_mul_two_pi β]
                rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        have hrr : 0 ≤ 2 * (rad x' * rad z) :=
          mul_nonneg zero_le_two (mul_nonneg (rad_nonneg _) (rad_nonneg _))
        have := mul_le_mul_of_nonneg_left (sub_le_sub_right hch 1) hrr
        have hx'G' : 0 < G x' := hx'G
        simp only [hG] at hx'G'
        linarith
      have hsegU : ∀ s ∈ Icc (0 : ℝ) 1,
          unlift β (seg (lift β x' (arg x'.2)) (lift β z (arg z.2)) s) ∈ U := fun s hs => by
        have hends := le_seg_ends (β := β) (adm_lift x' _) (adm_lift z _) hcone.nullCone hs
        rw [unlift_lift (polar_arg _), unlift_lift (polar_arg _)] at hends
        exact hδU (mem_ball_of_le_of_le hxax hends.1 hends.2 hx'b hzball)
      exact htail s₀ ⟨hs₀a, hs₀b⟩ x' _ (curveOn_unlift_seg_lt (adm_lift x' _) (adm_lift z _) hcone
          hsegU)
        (by simp only [seg_zero, unlift_lift (polar_arg _)])
        (by simp only [seg_one, unlift_lift (polar_arg _)]; rfl)

end Open

/-! ### The causality -/

variable (β) in
/-- The precausality of the Misner cone: `x ≤_U y` (resp. `x ≪_U y`) iff a future causal (resp.
chronological) curve joins them in `U`. -/
def precausality : Precausality (MisnerCone β) where
  le := CLe β
  lt := CLt β
  le_mem_left h := h.mem_left
  le_mem_right h := h.mem_right
  lt_mem_left h := h.cle.mem_left
  lt_mem_right h := h.cle.mem_right
  le_refl hx := CLe.refl hx
  le_trans := CLe.trans
  lt_trans := CLt.trans
  le_mono hVU _ _ h := h.mono hVU
  lt_mono hVU _ _ h := h.mono hVU

section Curves

variable {W : Opens (ℝ × ℂ)} {c : ℝ → ℝ × ℂ} {a b : ℝ}

theorem exists_interval_mem {r : Opens (ℝ × ℂ) → ℝ × ℂ → ℝ × ℂ → Prop} (hr : IsRelFamily r)
    (hc : CurveOn r W c a b) {t : ℝ} (ht : t ∈ Icc a b) {N : Opens (ℝ × ℂ)} (htN : c t ∈ N) :
    ∃ ε > 0, ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, t - ε < s → s' < t + ε → ∀ τ ∈ Icc s s', c τ ∈ N := by
  have hpre : c ⁻¹' N ∈ 𝓝[Icc a b] t := (hc.continuousOn hr) t ht (N.isOpen.mem_nhds htN)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  refine ⟨ε, hε, fun s hs s' hs' h1 h3 τ hτ => hball
    ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2],
      ⟨hs.1.trans hτ.1, hτ.2.trans hs'.2⟩⟩⟩

/-- A curve for the local relation `Le` is a curve for `≤`. -/
theorem curveOn_cle (hc : CurveOn (relOn (Le β)) W c a b) :
    CurveOn (precausality β).le W c a b where
  mem := hc.mem
  rel t ht N hN htN := by
    obtain ⟨ε, hε, h⟩ := exists_interval_mem (isRelFamily_le β) hc ht htN
    exact ⟨t - ε, t + ε, by linarith, by linarith, fun s hs s' hs' h1 h2 h3 =>
      ⟨s, s', h2.le, c, hc.restrict hs.1 hs'.2 hN (h s hs s' hs' h1 h3), rfl, rfl⟩⟩

/-- A curve for the local relation `Lt` is a curve for `≪`. -/
theorem curveOn_clt (hc : CurveOn (relOn (Lt β)) W c a b) :
    CurveOn (precausality β).lt W c a b where
  mem := hc.mem
  rel t ht N hN htN := by
    obtain ⟨ε, hε, h⟩ := exists_interval_mem (isRelFamily_lt β) hc ht htN
    exact ⟨t - ε, t + ε, by linarith, by linarith, fun s hs s' hs' h1 h2 h3 =>
      ⟨s, s', h2, c, hc.restrict hs.1 hs'.2 hN (h s hs s' hs' h1 h3), rfl, rfl⟩⟩

theorem exists_curveOn_cle (h : CLe β W x y) :
    ∃ c : ℝ → ℝ × ℂ, CurveOn (precausality β).le W c 0 1 ∧ c 0 = x ∧ c 1 = y := by
  obtain ⟨a, b, hab, c, hc, rfl, rfl⟩ := h
  rcases hab.lt_or_eq with hab | rfl
  · exact (curveOn_cle hc).exists_unit hab
  · exact CurveOn.exists_const (fun _ => (precausality β).le_refl) (hc.mem a ⟨le_rfl, le_rfl⟩)

theorem exists_curveOn_clt (h : CLt β W x y) :
    ∃ c : ℝ → ℝ × ℂ, CurveOn (precausality β).lt W c 0 1 ∧ c 0 = x ∧ c 1 = y := by
  obtain ⟨a, b, hab, c, hc, rfl, rfl⟩ := h
  exact (curveOn_clt hc).exists_unit hab

variable (β) in
/-- The Misner cone glues. -/
theorem precausality_glues : (precausality β).Glues :=
  (precausality β).glues_of_curves (fun _ _ _ h => exists_curveOn_cle h)
    fun _ _ _ h => exists_curveOn_clt h

end Curves

variable (β) in
/-- **The causality of the Misner cone**: `x ≤_U y` (resp. `x ≪_U y`) iff a future causal (resp.
chronological) curve joins them in `U`. -/
def causality [Fact (0 < β)] : Causality (MisnerCone β) where
  toPrecausality := precausality β
  le_of_lt h := CLt.cle h
  isOpen_lt_right := isOpen_CLt_right
  isOpen_lt_left := isOpen_CLt_left
  glues := precausality_glues β

variable [Fact (0 < β)]

theorem le_top_iff : (causality β).le ⊤ x y ↔ Le β x y := cle_top_iff

theorem lt_top_iff : (causality β).lt ⊤ x y ↔ Lt β x y := clt_top_iff

variable (β) in
/-- The Misner cone is causally arc-connected. -/
theorem causallyArcConnected : (causality β).CausallyArcConnected := by
  rw [Causality.CausallyArcConnected, Causality.causallyArcConnectedOn_iff]
  exact fun U _ p q => ⟨fun h => exists_curveOn_cle h, fun h => exists_curveOn_clt h⟩

/-! ### The causality at the points of the line -/

/-- **A point of the line has no past, in any open set**: `x ≤_U p ⇒ x = p`. -/
theorem eq_of_le_axis (hp : p ∈ axis) (h : (causality β).le U x p) : x = p :=
  (CLe.le h).eq_of_axis hp

/-- `J⁻_U(p) = {p}` for `p` on the line. -/
theorem Jminus_axis (hp : p ∈ axis) (hU : p ∈ U) : (causality β).Jminus U {p} = {p} := by
  ext x
  rw [Precausality.mem_Jminus_singleton, mem_singleton_iff]
  exact ⟨fun h => eq_of_le_axis hp h, fun h => by rw [h]; exact (causality β).le_refl hU⟩

theorem Iminus_axis (hp : p ∈ axis) : (causality β).Iminus U {p} = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  exact not_lt_axis hp (CLt.lt (Precausality.mem_Iminus_singleton.1 hx))

/-- **`J⁺(p) = {T ≥ |y − y_p|}`** for `p` on the line. -/
theorem Jplus_axis (hp : p ∈ axis) :
    (causality β).Jplus ⊤ {p} = {q | |q.1 - p.1| ≤ rad q} := by
  ext q; rw [Precausality.mem_Jplus_singleton, le_top_iff, le_axis_iff hp]; rfl

/-- **`I⁺(p) = {T > |y − y_p|}`** for `p` on the line. -/
theorem Iplus_axis (hp : p ∈ axis) :
    (causality β).Iplus ⊤ {p} = {q | |q.1 - p.1| < rad q} := by
  ext q; rw [Precausality.mem_Iplus_singleton, lt_top_iff, lt_axis_iff hp]; rfl

/-- Every neighbourhood of a point of the line contains another point of the line. -/
theorem exists_axis_ne (hp : p ∈ axis) {N : Set (ℝ × ℂ)} (hN : N ∈ 𝓝 p) :
    ∃ q ∈ N, q ∈ axis ∧ q ≠ p := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
  have hp0 : p.2 = 0 := hp
  refine ⟨(p.1 + δ / 2, 0), hball ?_, rfl, fun h => ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, hp0, dist_self,
      show p.1 + δ / 2 - p.1 = δ / 2 by ring, abs_of_pos (by linarith)]
    exact ⟨by linarith, hδ⟩
  · have := congrArg Prod.fst h
    simp only at this
    linarith

/-- **`J⁺(p)` is not a neighbourhood of `p`** for `p` on the line (the fact DEC-170 records): it
contains no other point of the line. -/
theorem Jplus_axis_notMem_nhds (hp : p ∈ axis) : (causality β).Jplus ⊤ {p} ∉ 𝓝 p := by
  intro h
  obtain ⟨q, hq, hqa, hne⟩ := exists_axis_ne hp h
  exact hne (eq_of_le_axis hqa (Precausality.mem_Jplus_singleton.1 hq)).symm

/-- **The Misner cone is not tarentin**, at any point of the line. -/
theorem not_tarentin : ¬ (causality β).Tarentin :=
  Causality.not_tarentin_of_Jminus_eq (x := ((0 : ℝ), (0 : ℂ))) (Jminus_axis rfl trivial)
    (Jplus_axis_notMem_nhds rfl)

/-- **Every causal curve through a point of the line starts there**: before the parameter at which
it is on the line, a future causal curve is constant. -/
theorem curve_const_before {W : Opens (ℝ × ℂ)} {c : ℝ → ℝ × ℂ} {a b t : ℝ}
    (hc : (causality β).CausalCurveOn W c a b) (ht : t ∈ Icc a b) (hta : c t ∈ axis) :
    ∀ s ∈ Icc a t, c s = c t := fun _ hs =>
  eq_of_le_axis hta (hc.le_of_le hs.1 hs.2 ht.2)

/-- A **past** causal curve issued from a point of the line is constant: every causal curve issued
from a singular point, unless constant, is future directed. -/
theorem past_curve_const {W : Opens (ℝ × ℂ)} {c : ℝ → ℝ × ℂ} {a b : ℝ}
    (hc : (causality β).dual.CausalCurveOn W c a b) (hta : c a ∈ axis) :
    ∀ s ∈ Icc a b, c s = c a := fun _ hs =>
  eq_of_le_axis (β := β) hta (hc.le_of_le le_rfl hs.1 hs.2)

end Misner

end Causal
