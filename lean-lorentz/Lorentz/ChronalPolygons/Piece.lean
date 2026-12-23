import Lorentz.ConvexCausality
import Lorentz.C0Curves
import Lorentz.SmoothCausal

/-!
# A piece of a chronal curve deformed to a geodesic

Programme target T-lor-chronal-polygons (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). **No label is marked.**

`V` is convex for the geodesics (`Metric.IsConvexNormal`), `c` a chronal curve with `c([a, b]) ⊆ V`. The model is the homotopy of Step 2.1 of Theorem 3.1 of Sbierski 1507.00601
(`InexSchwarzschild2.tex:567–584`), with the split at the time of the slice, as in `Causal.minkowski_chronalHomotopyOn_sbierskiSplit`
(the straight segments of Minkowski space); the printed one splits at the middle of the slice, and its first and last slices stop for half of the time.

* `splitGeodesic g w c a b t s`: at the slice `t ∈ [0, 1]`, with `σ = a + t (b - a)`, the geodesic from `c(a)` to `c(σ)` over `[a, σ]`, then `c` over `[σ, b]`; one formula for both.
* **`Metric.IsConvexNormal.continuousOn_splitGeodesic`**: it is continuous in `(t, s)`, up to the corner `(0, a)`, where the fraction of the geodesic has no limit.
* `chronalCurveOn_splitGeodesic`: every slice is a chronal curve of `V`.
* **`Metric.IsConvexNormal.chronalHomotopyOn_splitCurve`**: on a chronal curve of `W ⊇ V` over `[0, 1]`, the piece `[a, b]` is replaced by a geodesic up to a chronal homotopy of `W` with fixed ends.

## SCOPE (disclosed)

* The metric is C² on a C³ Hausdorff manifold, and `Metric.IsStrong`, as it is in finite dimension. The curve is only continuous and locally increasing for `≪`: it may have corners anywhere, and no velocity is used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter TopologicalSpace Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M} {τ : TimeOrientation g} {m : ℕ∞ω} {V W : Opens M} {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x} {c : ℝ → M} {a b : ℝ}

/-- The time at which the slice `t` of the homotopy leaves the geodesic, `a + t (b - a)`. -/
def splitTime (a b t : ℝ) : ℝ := a + t * (b - a)

/-- The fraction of the geodesic at the time `s` of the slice `t`: `(s - a)/(σ - a)` before the split time `σ`, `1` after. -/
def splitFraction (a b t s : ℝ) : ℝ := (s - a) / (max s (splitTime a b t) - a)

variable (g w c a b) in
/-- **The homotopy on one piece** `[a, b]`: at the slice `t`, the geodesic of `V` from `c(a)` to `c(σ)`, `σ = a + t (b - a)`, then `c` on `[σ, b]`. In one formula: the point at the fraction
`(s - a)/(max(s, σ) - a)` of the geodesic from `c(a)` to `c(max(s, σ))`. -/
def splitGeodesic (t s : ℝ) : M := g.exp ⟨c a, splitFraction a b t s • w (c a) (c (max s (splitTime a b t)))⟩

variable (g w c a b) in
/-- The same on a curve: `c` outside `[a, b]`. -/
def splitCurve (t s : ℝ) : M := if s ∈ Icc a b then splitGeodesic g w c a b t s else c s

section Elementary

variable (hab : a < b) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
include hab ht

theorem splitTime_mem : splitTime a b t ∈ Icc a b := by
  have := sub_pos.2 hab
  constructor <;> unfold splitTime <;> nlinarith [ht.1, ht.2]

theorem max_splitTime_mem (hs : s ∈ Icc a b) : max s (splitTime a b t) ∈ Icc a b :=
  ⟨hs.1.trans (le_max_left _ _), max_le hs.2 (splitTime_mem hab ht).2⟩

omit hab ht in
theorem splitFraction_mem (hs : s ∈ Icc a b) : splitFraction a b t s ∈ Icc (0 : ℝ) 1 := by
  have h1 := le_max_left s (splitTime a b t)
  exact ⟨div_nonneg (sub_nonneg.2 hs.1) (by linarith [hs.1]), div_le_one_of_le₀ (by linarith) (by linarith [hs.1])⟩

end Elementary

namespace Metric.IsConvexNormal

variable [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) (hab : a < b)
  (hc : ∀ s ∈ Icc a b, c s ∈ V)

section Value

include h hg hab hc

/-- After the split time the slice is `c`. -/
theorem splitGeodesic_of_ge {t s : ℝ} (hs : s ∈ Icc a b) (hts : splitTime a b t ≤ s) : splitGeodesic g w c a b t s = c s := by
  obtain ⟨-, h2, h3⟩ := h.isGeodesicOn hg (hc a (left_mem_Icc.2 hab.le)) (hc s hs)
  rw [splitGeodesic, splitFraction, max_eq_left hts]
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0, sub_self, zero_div]; rw [← h0] at h2; exact h2
  · rw [div_self (sub_pos.2 h0).ne']; exact h3

theorem splitGeodesic_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : splitGeodesic g w c a b t a = c a := by
  obtain ⟨-, h2, -⟩ := h.isGeodesicOn hg (hc a (left_mem_Icc.2 hab.le)) (hc _ (max_splitTime_mem hab ht (left_mem_Icc.2 hab.le)))
  rw [splitGeodesic, splitFraction, sub_self, zero_div]; exact h2

theorem splitGeodesic_right {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : splitGeodesic g w c a b t b = c b :=
  h.splitGeodesic_of_ge hg hab hc (right_mem_Icc.2 hab.le) (splitTime_mem hab ht).2

omit [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] hg in
theorem splitGeodesic_mem {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc a b) : splitGeodesic g w c a b t s ∈ V :=
  h.exp_smul_mem _ (hc a (left_mem_Icc.2 hab.le)) _ (hc _ (max_splitTime_mem hab ht hs)) _ (splitFraction_mem hs)

/-- Outside `]a, b[` nothing is changed. -/
theorem splitCurve_of_le {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ≤ a) : splitCurve g w c a b t s = c s := by
  unfold splitCurve
  split_ifs with h1
  · rw [le_antisymm hs h1.1]; exact h.splitGeodesic_left hg hab hc ht
  · rfl

theorem splitCurve_of_ge {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : b ≤ s) : splitCurve g w c a b t s = c s := by
  unfold splitCurve
  split_ifs with h1
  · rw [le_antisymm h1.2 hs]; exact h.splitGeodesic_right hg hab hc ht
  · rfl

omit [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] h hg hab hc in
/-- The last slice is the geodesic from `c(a)` to `c(b)` on `[a, b]`. -/
theorem splitCurve_one {s : ℝ} (hs : s ∈ Icc a b) : splitCurve g w c a b 1 s = g.exp ⟨c a, ((s - a) / (b - a)) • w (c a) (c b)⟩ := by
  have e : splitTime a b 1 = b := by unfold splitTime; ring
  rw [splitCurve, if_pos hs, splitGeodesic, splitFraction, e, max_eq_right hs.2]

/-- **The homotopy is continuous**, up to the corner `(t, s) = (0, a)`: there the fraction has no limit, but the geodesic shrinks to its start, uniformly in the fraction. -/
theorem continuousOn_splitGeodesic (hcc : ContinuousOn c (Icc a b)) : ContinuousOn (uncurry (splitGeodesic g w c a b)) (Icc (0 : ℝ) 1 ×ˢ Icc a b) := by
  have hca : c a ∈ V := hc a (left_mem_Icc.2 hab.le)
  have hG := h.continuousOn_exp_smul hg
  have hmax : Continuous fun q : ℝ × ℝ ↦ max q.2 (splitTime a b q.1) := by unfold splitTime; fun_prop
  have hmaps : MapsTo (fun q : ℝ × ℝ ↦ max q.2 (splitTime a b q.1)) (Icc (0 : ℝ) 1 ×ˢ Icc a b) (Icc a b) := fun q hq ↦ max_splitTime_mem hab hq.1 hq.2
  have hcm : ContinuousOn (fun q : ℝ × ℝ ↦ c (max q.2 (splitTime a b q.1))) (Icc (0 : ℝ) 1 ×ˢ Icc a b) := hcc.comp hmax.continuousOn hmaps
  intro q hq
  rcases (hmaps hq).1.eq_or_lt with h0 | h0
  · -- the corner
    have hq2 : splitGeodesic g w c a b q.1 q.2 = c a := by
      have hqa : q.2 = a := le_antisymm (h0 ▸ le_max_left _ _) hq.2.1
      rw [hqa]; exact h.splitGeodesic_left hg hab hc hq.1
    rw [ContinuousWithinAt, uncurry_apply_pair, hq2]
    intro O hO
    have h1 : ∀ᶠ y in 𝓝 (c a), ∀ l ∈ Icc (0 : ℝ) 1, l ∈ Icc (0 : ℝ) 1 → y ∈ V → g.exp ⟨c a, l • w (c a) y⟩ ∈ O := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually (fun l hl ↦ ?_)
      have h2 := (hG ((c a, c a), l) ⟨⟨hca, hca⟩, hl⟩).tendsto
      have h4 : g.exp ⟨c a, l • w (c a) (c a)⟩ = c a := by rw [h.self hca, smul_zero]; exact (Metric.exp_zero hg (c a)).2
      rw [show g.exp ⟨((c a, c a), l).1.1, ((c a, c a), l).2 • w ((c a, c a), l).1.1 ((c a, c a), l).1.2⟩ = c a from h4] at h2
      have h5 : Tendsto (fun z : M × ℝ ↦ ((c a, z.1), z.2)) (𝓝[(V : Set M) ×ˢ Icc 0 1] (c a, l)) (𝓝[((V : Set M) ×ˢ (V : Set M)) ×ˢ Icc 0 1] ((c a, c a), l)) :=
        tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun z : M × ℝ ↦ ((c a, z.1), z.2)).tendsto (c a, l)).mono_left nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with z hz using ⟨⟨hca, hz.1⟩, hz.2⟩⟩
      have h6 := eventually_nhdsWithin_iff.1 ((h2.comp h5).eventually hO)
      filter_upwards [h6] with z hz hz1 hz2 using hz ⟨hz2, hz1⟩
    have h3 := (hcm q hq).tendsto
    rw [show max q.2 (splitTime a b q.1) = a from h0.symm] at h3
    change ∀ᶠ z in 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc a b] q, uncurry (splitGeodesic g w c a b) z ∈ O
    filter_upwards [h3.eventually h1, self_mem_nhdsWithin] with z hz hz'
    exact hz _ (splitFraction_mem hz'.2) (splitFraction_mem hz'.2) (hc _ (hmaps hz'))
  · have h1 : ContinuousWithinAt (fun q : ℝ × ℝ ↦ splitFraction a b q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc a b) q := by
      unfold splitFraction
      exact ((continuous_snd.sub continuous_const).continuousAt.div (hmax.sub continuous_const).continuousAt (sub_pos.2 h0).ne').continuousWithinAt
    exact (hG ((c a, c (max q.2 (splitTime a b q.1))), splitFraction a b q.1 q.2) ⟨⟨hca, hc _ (hmaps hq)⟩, splitFraction_mem hq.2⟩).comp
      (f := fun q : ℝ × ℝ ↦ ((c a, c (max q.2 (splitTime a b q.1))), splitFraction a b q.1 q.2)) ((continuousWithinAt_const.prodMk (hcm q hq)).prodMk h1)
      fun z hz ↦ ⟨⟨hca, hc _ (hmaps hz)⟩, splitFraction_mem hz.2⟩

end Value

section Chronal

include hm h hg hab

/-- **Every slice is a chronal curve of `V`** over `[a, b]`, when `c` is one. -/
theorem chronalCurveOn_splitGeodesic (hc : τ.causality.ChronalCurveOn V c a b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    τ.causality.ChronalCurveOn V (splitGeodesic g w c a b t) a b := by
  have hcV : ∀ s ∈ Icc a b, c s ∈ V := hc.mem
  have hm' := splitTime_mem hab ht
  rcases hm'.1.eq_or_lt with h0 | h0
  · exact Causal.CurveOn.congr hc fun s hs ↦ (h.splitGeodesic_of_ge hg hab hcV hs (h0 ▸ hs.1)).symm
  -- the geodesic, then `c`
  have h1 := h.chronalCurveOn_of_lt hm hg (hc.lt_of_lt le_rfl h0 hm'.2)
  have hk : 0 < (splitTime a b t - a)⁻¹ := inv_pos.2 (sub_pos.2 h0)
  have h2 : τ.causality.ChronalCurveOn V (fun s ↦ g.exp ⟨c a, ((splitTime a b t - a)⁻¹ * s + -((splitTime a b t - a)⁻¹ * a)) • w (c a) (c (splitTime a b t))⟩) a (splitTime a b t) := by
    refine Causal.CurveOn.comp_affine (r := τ.causality.lt) (c := fun l : ℝ ↦ g.exp ⟨c a, l • w (c a) (c (splitTime a b t))⟩) hk ?_
    rw [show (splitTime a b t - a)⁻¹ * a + -((splitTime a b t - a)⁻¹ * a) = 0 by ring,
      show (splitTime a b t - a)⁻¹ * splitTime a b t + -((splitTime a b t - a)⁻¹ * a) = 1 by rw [← sub_eq_add_neg, ← mul_sub, inv_mul_cancel₀ (sub_pos.2 h0).ne']]
    exact h1
  have e1 : EqOn (fun s ↦ g.exp ⟨c a, ((splitTime a b t - a)⁻¹ * s + -((splitTime a b t - a)⁻¹ * a)) • w (c a) (c (splitTime a b t))⟩) (splitGeodesic g w c a b t)
      (Icc a (splitTime a b t)) := fun s hs ↦ by
    simp only [splitGeodesic, splitFraction, max_eq_right hs.2]
    rw [show (s - a) / (splitTime a b t - a) = (splitTime a b t - a)⁻¹ * s + -((splitTime a b t - a)⁻¹ * a) by rw [div_eq_inv_mul]; ring]
  have e2 : EqOn c (splitGeodesic g w c a b t) (Icc (splitTime a b t) b) := fun s hs ↦ (h.splitGeodesic_of_ge hg hab hcV ⟨hm'.1.trans hs.1, hs.2⟩ hs.1).symm
  have h3 := Causal.CurveOn.concat τ.causality.isRelFamily_lt (h2.congr e1) ((hc.restrict hm'.1 le_rfl le_rfl fun s hs ↦ hcV s ⟨hm'.1.trans hs.1, hs.2⟩).congr e2) hm'.1 hm'.2 rfl
  refine h3.congr fun s _ ↦ ?_
  simp

variable (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hVW : V ≤ W)
include ha0 hb1 hVW

/-- **One piece of a chronal curve of `W` is replaced by a geodesic, up to a chronal homotopy with fixed ends**: `c` over `[0, 1]`, a piece `[a, b]` of which is in the convex set `V ⊆ W`. -/
theorem chronalHomotopyOn_splitCurve (hc : τ.causality.ChronalCurveOn W c 0 1) (hcV : ∀ s ∈ Icc a b, c s ∈ V) :
    τ.causality.ChronalHomotopyOn W (splitCurve g w c a b) c (splitCurve g w c a b 1) := by
  have hcc := Causal.CurveOn.continuousOn τ.causality.isRelFamily_lt hc
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha0 hb1
  have hp : τ.causality.ChronalCurveOn V c a b := hc.restrict ha0 hb1 hVW hcV
  -- the values
  have v1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 a, splitCurve g w c a b t s = c s := fun t ht s hs ↦ h.splitCurve_of_le hg hab hcV ht hs.2
  have v2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc b 1, splitCurve g w c a b t s = c s := fun t ht s hs ↦ h.splitCurve_of_ge hg hab hcV ht hs.1
  have v3 : ∀ t, ∀ s ∈ Icc a b, splitCurve g w c a b t s = splitGeodesic g w c a b t s := fun t s hs ↦ if_pos hs
  have hab' := hab.le
  refine ⟨?_, fun t ht ↦ ?_, fun t ht ↦ v1 t ht 0 ⟨le_rfl, ha0⟩, fun t ht ↦ v2 t ht 1 ⟨hb1, le_rfl⟩, fun s hs ↦ ?_, fun _ _ ↦ rfl⟩
  · -- continuity, on three closed pieces
    have c1 : ContinuousOn (uncurry (splitCurve g w c a b)) (Icc (0 : ℝ) 1 ×ˢ Icc 0 a) :=
      ((hcc.mono (Icc_subset_Icc_right (hab'.trans hb1))).comp continuousOn_snd fun q hq ↦ hq.2).congr fun q hq ↦ v1 q.1 hq.1 q.2 hq.2
    have c2 : ContinuousOn (uncurry (splitCurve g w c a b)) (Icc (0 : ℝ) 1 ×ˢ Icc b 1) :=
      ((hcc.mono (Icc_subset_Icc_left (ha0.trans hab'))).comp continuousOn_snd fun q hq ↦ hq.2).congr fun q hq ↦ v2 q.1 hq.1 q.2 hq.2
    have c3 : ContinuousOn (uncurry (splitCurve g w c a b)) (Icc (0 : ℝ) 1 ×ˢ Icc a b) := (h.continuousOn_splitGeodesic hg hab hcV (hcc.mono hsub)).congr fun q hq ↦ v3 q.1 q.2 hq.2
    have h1 := (c1.union_of_isClosed c3 (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)).union_of_isClosed c2
      ((isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc)) (isClosed_Icc.prod isClosed_Icc)
    rwa [← prod_union, Icc_union_Icc_eq_Icc ha0 hab', ← prod_union, Icc_union_Icc_eq_Icc (ha0.trans hab') hb1] at h1
  · -- each slice, on three intervals
    have d1 : τ.causality.ChronalCurveOn W (splitCurve g w c a b t) 0 a :=
      (hc.restrict le_rfl (hab'.trans hb1) le_rfl fun s hs ↦ hc.mem s ⟨hs.1, hs.2.trans (hab'.trans hb1)⟩).congr fun s hs ↦ (v1 t ht s hs).symm
    have d2 : τ.causality.ChronalCurveOn W (splitCurve g w c a b t) b 1 :=
      (hc.restrict (ha0.trans hab') le_rfl le_rfl fun s hs ↦ hc.mem s ⟨(ha0.trans hab').trans hs.1, hs.2⟩).congr fun s hs ↦ (v2 t ht s hs).symm
    have d3 : τ.causality.ChronalCurveOn W (splitCurve g w c a b t) a b :=
      (Causal.CurveOn.mono_opens τ.causality.isRelFamily_lt (h.chronalCurveOn_splitGeodesic hm hg hab hp ht) hVW).congr fun s hs ↦ (v3 t s hs).symm
    have e1 : τ.causality.ChronalCurveOn W (splitCurve g w c a b t) 0 b :=
      (Causal.CurveOn.concat τ.causality.isRelFamily_lt d1 d3 ha0 hab' rfl).congr fun s _ ↦ by simp
    exact (Causal.CurveOn.concat τ.causality.isRelFamily_lt e1 d2 (ha0.trans hab') hb1 rfl).congr fun s _ ↦ by simp
  · by_cases h1 : s ∈ Icc a b
    · rw [v3 0 s h1]; exact h.splitGeodesic_of_ge hg hab hcV h1 (by simpa [splitTime] using h1.1)
    · exact if_neg h1

end Chronal

end Metric.IsConvexNormal

end Lorentz
