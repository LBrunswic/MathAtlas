import Causal.Cone.Ladder
import Causal.Cone.Nested
import Causal.Model.ConeFieldHyperbolic
import Causal.Model.ConeFieldInterior
import Causal.Model.NoNullCut

/-!
# The witnesses of the table: bubbles, turning cones, a point removed, no open cone, full cones

Target `T-cone-ladder-table`; a model file. No label of ETT is certified. Each witness is a cone pair.

* **`bubblePair`**, on the plane of the `(x, u)`: `2√|u| dx ≤ du ≤ (2√|u| + 1) dx`, `dx > 0` (the root cut at `|u| = 1`), strict for the
  open cones. Matching cones, continuous, not Lipschitz at `u = 0`: `u = 0` and `u = x²` are null curves from the origin.
  `bubblePair_separates`: globally hyperbolic, and without push-up, not causally open in the future (`(1, 0) ∈ J⁺(0)`, and no
  `(1, -δ)` is in the future of the points near `0`), not causally plain, with a null cut. It has the mechanism of the causal bubbles of
  Chruściel and Grant, with no metric. For their metrics, Hölder of exponent `a`, `lean-lorentz` proves that push-up holds iff
  `1 ≤ a` (module `Lorentz.CausalBubble`). `Causal.wideMinkowski` has no push-up for another reason: its closed cones are wider than its
  open ones, which do not match them, and it is causally open.
* **`turningPair`**, on the plane less the origin: the vectors within `45°` of the direction of rotation. `turningPair_separates`: matching
  cones, circles and spirals are timelike, so it is not causal, and not causally compact.
* `offOriginPair`: Minkowski's cones on `ℝ^{1,1}` less a point, whose causality is `Causal.offOriginCausality`: not future one-connected.
* `horizontalPair` (no open cone): not tarentin, no chronal neighbour. `fullPair` (full cones): not locally strongly causal.

Tools: `IsLipCurve.monotoneOn_comp`, `IsTimeArc.strictMonoOn_comp` (a function monotone along the curves of a cone field),
`isTimeArc_of_hasDerivAt`, `slopePair_isMatched`, `slopePair_globallyHyperbolic` (any finite dimension, any slope).

## SCOPE (disclosed)

* That the bubble cones come from a continuous Lorentzian metric of the plane (they do, by hand: two transverse null directions
  that depend continuously on the point) is not stated.
* Whether `turningPair` is future one-connected, has push-up or a null cut, and whether `bubblePair` is future one-connected, is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Relation
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u

/-! ## 1. Functions along the curves of a cone field on a normed space -/

section Along

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set (TangentBundle 𝓘(ℝ, V) V)} {U : Set V}
  {γ : ℝ → V} {a b : ℝ}

/-- A `C¹` function with non-negative derivative on the vectors of `S` does not decrease along a Lipschitz curve. -/
theorem IsLipCurve.monotoneOn_comp (h : IsLipCurve S U γ a b) {φ : V → ℝ}
    (hφ : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 φ (γ t))
    (hpos : ∀ t ∈ Ioo a b, ∀ v : V, (⟨γ t, v⟩ : TangentBundle 𝓘(ℝ, V) V) ∈ S → 0 ≤ fderiv ℝ φ (γ t) v) :
    MonotoneOn (fun t ↦ φ (γ t)) (Icc a b) := by
  refine monotoneOn_of_ae_deriv_nonneg (fun t ht ↦ ?_) (h.vel_mem.mono fun t h' ht ↦ ?_)
  · exact (h.lip t ht).comp_vec (contMDiffAt_iff_contDiffAt.2 (hφ t ht))
  · obtain ⟨h1, h2⟩ := h' ht
    have h3 := (mdifferentiableAt_iff_differentiableAt.1 h1).hasDerivAt
    have h4 : HasDerivAt (fun t ↦ φ (γ t)) (fderiv ℝ φ (γ t) (deriv γ t)) t :=
      ((hφ t (Ioo_subset_Icc_self ht)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t h3
    rw [h4.deriv]
    rw [vel_eq_of_hasDerivAt h3] at h2
    exact hpos t ht _ h2

/-- A continuous function with positive derivative on the vectors of `S` increases strictly along a `C¹` arc. The
derivative is asked inside the arc only. -/
theorem IsTimeArc.strictMonoOn_comp (h : IsTimeArc S U γ a b) {φ : V → ℝ} (hc : Continuous φ)
    (hpos : ∀ t ∈ Ioo a b, ∃ L : V →L[ℝ] ℝ, HasFDerivAt φ L (γ t) ∧
      ∀ v : V, (⟨γ t, v⟩ : TangentBundle 𝓘(ℝ, V) V) ∈ S → 0 < L v) :
    StrictMonoOn (fun t ↦ φ (γ t)) (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) (hc.comp_continuousOn h.continuousOn) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  obtain ⟨L, hL, hv⟩ := hpos t ht
  have h1 := (mdifferentiableAt_iff_differentiableAt.1
    ((h.contMDiffAt t (Ioo_subset_Icc_self ht)).mdifferentiableAt one_ne_zero)).hasDerivAt
  have h2 := h.vel_mem t (Ioo_subset_Icc_self ht)
  rw [vel_eq_of_hasDerivAt h1] at h2
  have h3 : HasDerivAt (fun t ↦ φ (γ t)) (L (deriv γ t)) t := hL.comp_hasDerivAt t h1
  rw [h3.deriv]
  exact hv _ h2

/-- A `C¹` curve given with its derivative is an arc. -/
theorem isTimeArc_of_hasDerivAt {γ' : ℝ → V} (hab : a < b) (hd : ∀ t, HasDerivAt γ (γ' t) t) (hc : Continuous γ')
    (hU : ∀ t ∈ Icc a b, γ t ∈ U) (hS : ∀ t ∈ Icc a b, (⟨γ t, γ' t⟩ : TangentBundle 𝓘(ℝ, V) V) ∈ S) :
    IsTimeArc S U γ a b where
  lt := hab
  mem := hU
  contMDiffAt t _ := contMDiffAt_iff_contDiffAt.2 (contDiff_one_iff_deriv.2 ⟨fun t ↦ (hd t).differentiableAt, by
    rwa [show deriv γ = γ' from funext fun t ↦ (hd t).deriv]⟩).contDiffAt
  vel_mem t ht := by rw [vel_eq_of_hasDerivAt (hd t)]; exact hS t ht

/-- The base point of a tangent vector of `V`, continuous. -/
theorem continuous_fst_tangent : Continuous fun p : TangentBundle 𝓘(ℝ, V) V ↦ (p.1 : V) :=
  continuous_fst.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous

end Along

/-! ## 2. Cones of constant slope: globally hyperbolic, and matching -/

section Slope

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The cones `‖dx‖ < a dt`, `‖dx‖ ≤ a dt` match. -/
theorem slopePair_isMatched {a : ℝ} (ha : 0 < a) : (slopePair F a a ha le_rfl).IsMatched := fun x ↦ by
  refine ⟨⟨((1 : ℝ), (0 : F)), show ‖(0 : F)‖ < a * 1 by simpa using ha⟩, fun v hv w hw ↦ ?_⟩
  have h1 : ‖(v : ℝ × F).2‖ ≤ a * (v : ℝ × F).1 := hv.2
  have h2 : ‖(w : ℝ × F).2‖ < a * (w : ℝ × F).1 := hw
  change ‖(v : ℝ × F).2 + (w : ℝ × F).2‖ < a * ((v : ℝ × F).1 + (w : ℝ × F).1)
  linarith [norm_add_le (v : ℝ × F).2 (w : ℝ × F).2]

/-- The causality of cones of constant slope is globally hyperbolic, in finite dimension. -/
theorem slopePair_globallyHyperbolic [FiniteDimensional ℝ F] {a : ℝ} (ha : 0 < a) :
    (slopePair F a a ha le_rfl).causality.GloballyHyperbolic := by
  haveI : ProperSpace F := FiniteDimensional.proper_real F
  have hle : ∀ x y : ℝ × F, (slopePair F a a ha le_rfl).causality.le ⊤ x y ↔ ‖y.2 - x.2‖ ≤ a * (y.1 - x.1) :=
    fun x y ↦ (constPair_le_iff_of_convex (U := ⊤) convex_univ).trans (by rw [slopeClosed_union_zero]; simp)
  have hfst : ∀ {x y : ℝ × F}, ‖y.2 - x.2‖ ≤ a * (y.1 - x.1) → x.1 ≤ y.1 := fun h ↦
    sub_nonneg.1 (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) ha)
  constructor
  · intro x y hxy hyx
    rw [hle] at hxy hyx
    have h1 : x.1 = y.1 := (hfst hxy).antisymm (hfst hyx)
    rw [h1, sub_self, mul_zero] at hxy
    exact Prod.ext h1 (sub_eq_zero.1 (norm_le_zero_iff.1 hxy)).symm
  · intro p q
    have hset : (slopePair F a a ha le_rfl).causality.diamond ⊤ p q =
        {z | ‖z.2 - p.2‖ ≤ a * (z.1 - p.1)} ∩ {z | ‖q.2 - z.2‖ ≤ a * (q.1 - z.1)} := by
      ext z; rw [Causality.mem_diamond, hle, hle]; rfl
    rw [hset]
    refine ((isCompact_Icc (a := p.1) (b := q.1)).prod (isCompact_closedBall p.2 (a * (q.1 - p.1)))).of_isClosed_subset
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))) ?_
    rintro z ⟨h1, h2⟩
    refine ⟨⟨hfst h1, hfst h2⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (show _ ≤ _ from h1).trans (mul_le_mul_of_nonneg_left (by linarith [hfst h2]) ha.le)

end Slope

/-! ## 3. Causal bubbles: matching cones without push-up -/

section Bubble

/-- The lower slope `2 √|u|`, cut at `|u| = 1`. -/
def bubbleSlope (u : ℝ) : ℝ := 2 * √(min |u| 1)

theorem continuous_bubbleSlope : Continuous bubbleSlope := by unfold bubbleSlope; fun_prop

theorem bubbleSlope_nonneg (u : ℝ) : 0 ≤ bubbleSlope u := by unfold bubbleSlope; positivity

theorem bubbleSlope_le_two (u : ℝ) : bubbleSlope u ≤ 2 := by
  have : √(min |u| 1) ≤ 1 := Real.sqrt_le_one.2 (min_le_right _ _)
  unfold bubbleSlope; linarith

theorem bubbleSlope_of_le {u : ℝ} (h : |u| ≤ 1) : bubbleSlope u = 2 * √|u| := by
  unfold bubbleSlope; rw [min_eq_left h]

theorem bubbleSlope_zero : bubbleSlope 0 = 0 := by rw [bubbleSlope_of_le (by simp)]; simp

/-- **The bubble pair** on the plane of the `(x, u)`: the cones `2√|u| dx ≤ du ≤ (2√|u| + 1) dx`, `dx > 0`, with strict
inequalities for the open ones (`√|u|` cut at `1`). The cones are continuous, and the lower edge is not Lipschitz at
`u = 0`: `u = 0` and `u = x²` are two null curves from the origin. -/
def bubblePair : ConePair (ℝ × ℝ) (ℝ × ℝ) where
  timelike :=
    { carrier := {p | 0 < (p.2 : ℝ × ℝ).1 ∧ bubbleSlope (p.1 : ℝ × ℝ).2 * (p.2 : ℝ × ℝ).1 < (p.2 : ℝ × ℝ).2 ∧
        (p.2 : ℝ × ℝ).2 < (bubbleSlope (p.1 : ℝ × ℝ).2 + 1) * (p.2 : ℝ × ℝ).1}
      isCone := fun x ↦
        ⟨fun k v hk hv ↦ by
          obtain ⟨h1, h2, h3⟩ := hv
          have h2' := mul_lt_mul_of_pos_left h2 hk
          have h3' := mul_lt_mul_of_pos_left h3 hk
          refine ⟨mul_pos hk h1, ?_, ?_⟩
          · change _ * (k * (v : ℝ × ℝ).1) < k * (v : ℝ × ℝ).2; linarith
          · change k * (v : ℝ × ℝ).2 < _ * (k * (v : ℝ × ℝ).1); linarith,
        fun v w hv hw ↦ by
          obtain ⟨h1, h2, h3⟩ := hv
          obtain ⟨k1, k2, k3⟩ := hw
          refine ⟨add_pos (α := ℝ) h1 k1, ?_, ?_⟩
          · change _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1) < (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2; linarith
          · change (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2 < _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1); linarith⟩
      isOpen := by
        have c1 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.2 : ℝ × ℝ) := continuous_snd_tangent
        have c2 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ bubbleSlope (p.1 : ℝ × ℝ).2 :=
          continuous_bubbleSlope.comp (continuous_snd.comp continuous_fst_tangent)
        exact (isOpen_lt continuous_const c1.fst).inter ((isOpen_lt (c2.mul c1.fst) c1.snd).inter
          (isOpen_lt c1.snd ((c2.add continuous_const).mul c1.fst))) }
  causal :=
    { carrier := {p | 0 < (p.2 : ℝ × ℝ).1 ∧ bubbleSlope (p.1 : ℝ × ℝ).2 * (p.2 : ℝ × ℝ).1 ≤ (p.2 : ℝ × ℝ).2 ∧
        (p.2 : ℝ × ℝ).2 ≤ (bubbleSlope (p.1 : ℝ × ℝ).2 + 1) * (p.2 : ℝ × ℝ).1}
      isCone := fun x ↦
        ⟨fun k v hk hv ↦ by
          obtain ⟨h1, h2, h3⟩ := hv
          have h2' := mul_le_mul_of_nonneg_left h2 hk.le
          have h3' := mul_le_mul_of_nonneg_left h3 hk.le
          refine ⟨mul_pos hk h1, ?_, ?_⟩
          · change _ * (k * (v : ℝ × ℝ).1) ≤ k * (v : ℝ × ℝ).2; linarith
          · change k * (v : ℝ × ℝ).2 ≤ _ * (k * (v : ℝ × ℝ).1); linarith,
        fun v w hv hw ↦ by
          obtain ⟨h1, h2, h3⟩ := hv
          obtain ⟨k1, k2, k3⟩ := hw
          refine ⟨add_pos (α := ℝ) h1 k1, ?_, ?_⟩
          · change _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1) ≤ (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2; linarith
          · change (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2 ≤ _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1); linarith⟩
      full_or_regular := fun x ↦ Or.inr ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, fun _ hv ↦ hv.1⟩
      isClosed := by
        have c1 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.2 : ℝ × ℝ) := continuous_snd_tangent
        have c2 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ bubbleSlope (p.1 : ℝ × ℝ).2 :=
          continuous_bubbleSlope.comp (continuous_snd.comp continuous_fst_tangent)
        have hcl : IsClosed {p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) | 0 ≤ (p.2 : ℝ × ℝ).1 ∧
            bubbleSlope (p.1 : ℝ × ℝ).2 * (p.2 : ℝ × ℝ).1 ≤ (p.2 : ℝ × ℝ).2 ∧
              (p.2 : ℝ × ℝ).2 ≤ (bubbleSlope (p.1 : ℝ × ℝ).2 + 1) * (p.2 : ℝ × ℝ).1} :=
          (isClosed_le continuous_const c1.fst).inter ((isClosed_le (c2.mul c1.fst) c1.snd).inter
            (isClosed_le c1.snd ((c2.add continuous_const).mul c1.fst)))
        convert hcl using 1
        ext ⟨x, v⟩
        constructor
        · rintro (⟨h1, h2, h3⟩ | h)
          · exact ⟨h1.le, h2, h3⟩
          · obtain rfl : v = 0 := h
            exact ⟨le_rfl, (mul_zero _).le, (mul_zero _).ge⟩
        · rintro ⟨h1, h2, h3⟩
          rcases h1.eq_or_lt with h | h
          · refine Or.inr (Prod.ext h.symm ?_)
            have h2' : bubbleSlope (x : ℝ × ℝ).2 * (v : ℝ × ℝ).1 ≤ (v : ℝ × ℝ).2 := h2
            have h3' : (v : ℝ × ℝ).2 ≤ (bubbleSlope (x : ℝ × ℝ).2 + 1) * (v : ℝ × ℝ).1 := h3
            have h' : (v : ℝ × ℝ).1 = 0 := h.symm
            rw [h', mul_zero] at h2' h3'
            exact le_antisymm h3' h2'
          · exact Or.inl ⟨h, h2, h3⟩ }
  subset := fun _ h ↦ ⟨h.1, h.2.1.le, h.2.2.le⟩

theorem bubblePair_isMatched : bubblePair.IsMatched := fun x ↦ by
  refine ⟨⟨((1 : ℝ), bubbleSlope (x : ℝ × ℝ).2 + 1 / 2), one_pos, ?_, ?_⟩, fun v hv w hw ↦ ?_⟩
  · change bubbleSlope (x : ℝ × ℝ).2 * 1 < bubbleSlope (x : ℝ × ℝ).2 + 1 / 2; linarith
  · change bubbleSlope (x : ℝ × ℝ).2 + 1 / 2 < (bubbleSlope (x : ℝ × ℝ).2 + 1) * 1; linarith
  · obtain ⟨h1, h2, h3⟩ := hv
    obtain ⟨k1, k2, k3⟩ := hw
    refine ⟨add_pos (α := ℝ) h1 k1, ?_, ?_⟩
    · change _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1) < (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2; linarith
    · change (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2 < _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1); linarith

theorem bubblePair_isRegular (x : ℝ × ℝ) : IsRegularCone (coneAt bubblePair.causal.carrier x) :=
  ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, fun _ hv ↦ hv.1⟩

/-- The bubble cones lie in cones of slope 3, so their causality is globally hyperbolic. -/
theorem bubblePair_globallyHyperbolic : bubblePair.causality.GloballyHyperbolic := by
  refine ConePair.globallyHyperbolic_of_subset (Q := slopePair ℝ 3 3 three_pos le_rfl) ?_ bubblePair_isRegular
    (slopePair_isMatched three_pos).nonempty (slopePair_globallyHyperbolic three_pos)
  rintro ⟨x, v⟩ ⟨h1, h2, h3⟩
  have h1' : 0 < (v : ℝ × ℝ).1 := h1
  have h2' : bubbleSlope (x : ℝ × ℝ).2 * (v : ℝ × ℝ).1 ≤ (v : ℝ × ℝ).2 := h2
  have h3' : (v : ℝ × ℝ).2 ≤ (bubbleSlope (x : ℝ × ℝ).2 + 1) * (v : ℝ × ℝ).1 := h3
  refine ⟨fun h ↦ h1'.ne' (congrArg Prod.fst h), ?_⟩
  have h4 : 0 ≤ (v : ℝ × ℝ).2 := (mul_nonneg (bubbleSlope_nonneg _) h1'.le).trans h2'
  change ‖(v : ℝ × ℝ).2‖ ≤ 3 * (v : ℝ × ℝ).1
  rw [Real.norm_of_nonneg h4]
  nlinarith [bubbleSlope_le_two (x : ℝ × ℝ).2]

/-- The null curve `u = 0`. -/
theorem bubblePair_axis {W : Set (ℝ × ℝ)} {a b : ℝ} (hab : a < b) (hW : ∀ t ∈ Icc a b, ((t, 0) : ℝ × ℝ) ∈ W) :
    ConeLe bubblePair.causal.withZero W (a, 0) (b, 0) := by
  refine ⟨fun t ↦ (t, 0), a, b, (isTimeArc_of_hasDerivAt (γ' := fun _ ↦ (1, 0)) hab
    (fun t ↦ (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))) continuous_const hW fun t _ ↦
      Or.inl ⟨one_pos, ?_, ?_⟩).isLipCurve, rfl, rfl⟩
  · change bubbleSlope 0 * 1 ≤ 0; rw [bubbleSlope_zero, zero_mul]
  · change (0 : ℝ) ≤ (bubbleSlope 0 + 1) * 1; rw [bubbleSlope_zero]; norm_num

/-- **The bubble pair is not causally open in the future**: `(1, 0)` is in the future of the origin along `u = 0`, and
no point `(1, -δ)` is in the future of the points near the origin: `√(-u) + x` does not increase along a causal curve in
`{u < 0}`. -/
theorem bubblePair_not_causallyOpenFuture : ¬ bubblePair.causality.CausallyOpenFuture := by
  intro h
  let V : Opens (ℝ × ℝ) := ⟨{z | |z.1| < 1 / 4 ∧ |z.2| < 1 / 4},
    (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)⟩
  have hO := h ⊤ V le_top
  have hmem : ((1, 0) : ℝ × ℝ) ∈ bubblePair.causality.Jplus ⊤ V :=
    ⟨(0, 0), ⟨by norm_num, by norm_num⟩, bubblePair_axis one_pos fun _ _ ↦ trivial⟩
  have hc : Tendsto (fun s : ℝ ↦ ((1, -s) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (1, 0)) := by
    have := ((by fun_prop : Continuous fun s : ℝ ↦ ((1, -s) : ℝ × ℝ)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  obtain ⟨s, ⟨v, hv, γ, a, b, hγ, rfl, hb⟩, hs⟩ := ((hc.eventually (hO.mem_nhds hmem)).and self_mem_nhdsWithin).exists
  have hs0 : 0 < s := hs
  obtain ⟨hv1, hv2⟩ : |(γ a).1| < 1 / 4 ∧ |(γ a).2| < 1 / 4 := hv
  have ha' : a ∈ Icc a b := ⟨le_rfl, hγ.le⟩
  have hb' : b ∈ Icc a b := ⟨hγ.le, le_rfl⟩
  -- `u` does not decrease
  have hu : MonotoneOn (fun t ↦ (γ t).2) (Icc a b) := by
    refine hγ.monotoneOn_comp (φ := Prod.snd) (fun t _ ↦ contDiffAt_snd) fun t _ v hv ↦ ?_
    rw [fderiv_snd]
    change 0 ≤ v.2
    rcases hv with ⟨h1, h2, -⟩ | h0
    · exact (mul_nonneg (bubbleSlope_nonneg _) (le_of_lt h1)).trans h2
    · have : v = 0 := h0
      rw [this]; exact le_rfl
  have hub : (γ b).2 = -s := by rw [hb]
  have hneg : ∀ t ∈ Icc a b, (γ t).2 < 0 := fun t ht ↦ by
    have := hu ht hb' ht.2
    simp only [hub] at this; linarith
  have habs : ∀ t ∈ Icc a b, |(γ t).2| ≤ 1 := fun t ht ↦ by
    rw [abs_of_neg (hneg t ht)]
    have h1 := hu ha' ht ht.1
    simp only at h1
    rw [abs_of_neg (hneg a ha')] at hv2
    linarith
  -- `-√(-u) - x` does not decrease
  have hd : ∀ z : ℝ × ℝ, z.2 < 0 → HasFDerivAt (fun z : ℝ × ℝ ↦ -√(-z.2) - z.1)
      (-((1 / (2 * √(-z.2))) • -ContinuousLinearMap.snd ℝ ℝ ℝ) - ContinuousLinearMap.fst ℝ ℝ ℝ) z := fun z hz ↦
    (((Real.hasDerivAt_sqrt (x := -z.2) (by linarith)).comp_hasFDerivAt z
      ((hasFDerivAt_snd (p := z)).neg)).neg).sub hasFDerivAt_fst
  have hm : MonotoneOn (fun t ↦ -√(-(γ t).2) - (γ t).1) (Icc a b) := by
    refine hγ.monotoneOn_comp (φ := fun z ↦ -√(-z.2) - z.1) (fun t ht ↦ ?_) fun t ht v hv ↦ ?_
    · have h1 : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ √(-z.2)) (γ t) :=
        (contDiffAt_snd.neg).sqrt (by have := hneg t ht; intro h0; linarith)
      exact h1.neg.sub contDiffAt_fst
    · have ht' := Ioo_subset_Icc_self ht
      have hn := hneg t ht'
      rw [(hd _ hn).fderiv]
      change 0 ≤ -(1 / (2 * √(-(γ t).2)) * -v.2) - v.1
      have hr : 0 < √(-(γ t).2) := Real.sqrt_pos.2 (by linarith)
      rcases hv with ⟨h1, h2, -⟩ | h0
      · have h2' : bubbleSlope (γ t).2 * v.1 ≤ v.2 := h2
        rw [bubbleSlope_of_le (habs t ht'), abs_of_neg hn] at h2'
        have : v.1 ≤ 1 / (2 * √(-(γ t).2)) * v.2 := by
          rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
        linarith
      · have : v = 0 := h0
        rw [this]; simp
  have h1 := hm ha' hb' hγ.le
  simp only [hb] at h1
  have h2 : 0 < √(-(-s)) := Real.sqrt_pos.2 (by linarith)
  have h3 : √(-(γ a).2) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have := (abs_lt.1 hv2).1; linarith
  have h4 := (abs_lt.1 hv1).2
  linarith

/-- A timelike arc that starts with `u ≥ x²`, `x ≥ 0`, has `u > x²` later, while `x ≤ 1/4`. -/
theorem bubblePair_arc {W : Set (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ} {a b : ℝ} (h : IsTimeArc bubblePair.timelike.carrier W γ a b)
    (h0 : 0 ≤ (γ a).1) (h1 : (γ a).1 ^ 2 ≤ (γ a).2) :
    StrictMonoOn (fun t ↦ (γ t).1) (Icc a b) ∧
      ∀ t ∈ Ioc a b, (γ t).1 ≤ 1 / 4 → (γ t).1 ^ 2 < (γ t).2 := by
  have hx : StrictMonoOn (fun t ↦ (γ t).1) (Icc a b) := h.strictMonoOn_comp continuous_fst fun t _ ↦
    ⟨_, hasFDerivAt_fst, fun v hv ↦ hv.1⟩
  have hy : StrictMonoOn (fun t ↦ (γ t).2) (Icc a b) := h.strictMonoOn_comp continuous_snd fun t _ ↦
    ⟨_, hasFDerivAt_snd, fun v hv ↦ (mul_nonneg (bubbleSlope_nonneg _) (le_of_lt hv.1)).trans_lt hv.2.1⟩
  have ha' : a ∈ Icc a b := ⟨le_rfl, h.lt.le⟩
  have hya : 0 ≤ (γ a).2 := (sq_nonneg _).trans h1
  refine ⟨hx, fun t ht hxt ↦ ?_⟩
  have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
  have hxt0 : 0 ≤ (γ t).1 := h0.trans (hx ha' ht' ht.1).le
  by_cases hyt : (γ t).2 ≤ 1
  swap
  · push Not at hyt; nlinarith
  have hsub : IsTimeArc bubblePair.timelike.carrier W γ a t := h.subarc le_rfl ht.1 ht.2 fun s hs ↦
    h.mem s ⟨hs.1, hs.2.trans ht.2⟩
  have hφ : StrictMonoOn (fun s ↦ √(γ s).2 - (γ s).1) (Icc a t) := by
    refine hsub.strictMonoOn_comp (φ := fun z ↦ √z.2 - z.1) (by fun_prop) fun s hs ↦ ?_
    have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hp : 0 < (γ s).2 := hya.trans_lt (hy ha' hs' hs.1)
    have hl : (γ s).2 ≤ 1 := (hy hs' ht' hs.2).le.trans hyt
    refine ⟨_, ((Real.hasDerivAt_sqrt hp.ne').comp_hasFDerivAt (γ s) hasFDerivAt_snd).sub hasFDerivAt_fst,
      fun v hv ↦ ?_⟩
    change 0 < 1 / (2 * √(γ s).2) * v.2 - v.1
    have h2 : bubbleSlope (γ s).2 * v.1 < v.2 := hv.2.1
    rw [bubbleSlope_of_le (by rwa [abs_of_pos hp]), abs_of_pos hp] at h2
    have hr : 0 < √(γ s).2 := Real.sqrt_pos.2 hp
    have : v.1 < 1 / (2 * √(γ s).2) * v.2 := by
      rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ (by positivity)]; linarith
    linarith
  have h2 := hφ ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
  simp only at h2
  have h3 : (γ a).1 ≤ √(γ a).2 := Real.le_sqrt_of_sq_le h1
  have h4 : (γ t).1 < √(γ t).2 := by linarith
  exact (Real.lt_sqrt hxt0).1 h4

/-- **The bubble pair has a null cut.** In the complement `W` of the wall `{x = 1/4, u ≥ 1/16}`, a causal curve goes
from the origin to `(3/4, 3/4)` under the wall, along `u = 0`; in the plane, `u = x² + x/4` is a timelike arc between
them; and a timelike curve from the origin has `u > x²`, so it meets the wall. -/
theorem bubblePair_not_noNullCut : ¬ bubblePair.causality.NoNullCut := by
  intro h
  let W : Opens (ℝ × ℝ) := ⟨{z | z.1 = 1 / 4 ∧ 1 / 16 ≤ z.2}ᶜ,
    ((isClosed_eq continuous_fst continuous_const).inter (isClosed_le continuous_const continuous_snd)).isOpen_compl⟩
  have h1 : bubblePair.causality.le W (0, 0) (3 / 4, 3 / 4) := by
    have k1 : ConeLe bubblePair.causal.withZero (W : Set (ℝ × ℝ)) (0, 0) (1 / 4, 0) :=
      bubblePair_axis (by norm_num) fun t _ ht ↦ by
        have : (1 : ℝ) / 16 ≤ 0 := ht.2
        norm_num at this
    refine k1.trans ⟨fun t ↦ (1 / 4 + t, t + t ^ 2), 0, 1 / 2, (isTimeArc_of_hasDerivAt
      (γ' := fun t ↦ (1, 1 + 2 * t)) (by norm_num) (fun t ↦ ?_) (by fun_prop) (fun t ht ↦ ?_) fun t ht ↦
        Or.inl ⟨one_pos, ?_, ?_⟩).isLipCurve, by simp, by norm_num⟩
    · have e1 : HasDerivAt (fun t : ℝ ↦ 1 / 4 + t) 1 t := (hasDerivAt_id t).const_add (1 / 4)
      have e2 : HasDerivAt (fun t : ℝ ↦ t + t ^ 2) (1 + 2 * t) t :=
        ((hasDerivAt_id t).add (hasDerivAt_pow 2 t)).congr_deriv (by norm_num)
      exact e1.prodMk e2
    · intro hw
      have e1 : 1 / 4 + t = 1 / 4 := hw.1
      have e2 : 1 / 16 ≤ t + t ^ 2 := hw.2
      have : t = 0 := by linarith
      rw [this] at e2; norm_num at e2
    all_goals
      have hp : 0 ≤ t + t ^ 2 := by nlinarith [ht.1]
      have hl : t + t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    · change bubbleSlope (t + t ^ 2) * 1 ≤ 1 + 2 * t
      rw [bubbleSlope_of_le (by rwa [abs_of_nonneg hp]), abs_of_nonneg hp]
      have : √(t + t ^ 2) ≤ t + 1 / 2 := Real.sqrt_le_iff.2 ⟨by linarith [ht.1], by nlinarith⟩
      linarith
    · change 1 + 2 * t ≤ (bubbleSlope (t + t ^ 2) + 1) * 1
      rw [bubbleSlope_of_le (by rwa [abs_of_nonneg hp]), abs_of_nonneg hp]
      have : t ≤ √(t + t ^ 2) := Real.le_sqrt_of_sq_le (by linarith [ht.1])
      linarith
  have h2 : bubblePair.causality.lt ⊤ (0, 0) (3 / 4, 3 / 4) := by
    refine .single ⟨fun t ↦ (t, t ^ 2 + t / 4), 0, 3 / 4, isTimeArc_of_hasDerivAt
      (γ' := fun t ↦ (1, 2 * t + 1 / 4)) (by norm_num) (fun t ↦ ?_) (by fun_prop) (fun _ _ ↦ trivial)
      fun t ht ↦ ⟨one_pos, ?_, ?_⟩, by simp, by norm_num⟩
    · have e2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + t / 4) (2 * t + 1 / 4) t :=
        ((hasDerivAt_pow 2 t).add ((hasDerivAt_id t).div_const 4)).congr_deriv (by norm_num)
      exact (hasDerivAt_id t).prodMk e2
    all_goals
      have hp : 0 ≤ t ^ 2 + t / 4 := by nlinarith [ht.1]
      have hl : t ^ 2 + t / 4 ≤ 1 := by nlinarith [ht.1, ht.2]
    · change bubbleSlope (t ^ 2 + t / 4) * 1 < 2 * t + 1 / 4
      rw [bubbleSlope_of_le (by rwa [abs_of_nonneg hp]), abs_of_nonneg hp]
      have : √(t ^ 2 + t / 4) < t + 1 / 8 := (Real.sqrt_lt' (by linarith [ht.1])).2 (by nlinarith)
      linarith
    · change 2 * t + 1 / 4 < (bubbleSlope (t ^ 2 + t / 4) + 1) * 1
      rw [bubbleSlope_of_le (by rwa [abs_of_nonneg hp]), abs_of_nonneg hp]
      have : t ≤ √(t ^ 2 + t / 4) := Real.le_sqrt_of_sq_le (by linarith [ht.1])
      linarith
  -- a timelike curve of `W` from the origin does not pass `x = 1/4`
  have step : ∀ x y, TimeStep bubblePair.timelike.carrier (W : Set (ℝ × ℝ)) x y →
      (0 ≤ x.1 ∧ x.1 < 1 / 4 ∧ x.1 ^ 2 ≤ x.2) → 0 ≤ y.1 ∧ y.1 < 1 / 4 ∧ y.1 ^ 2 ≤ y.2 := by
    rintro _ _ ⟨γ, a, b, hγ, rfl, rfl⟩ ⟨k0, k1, k2⟩
    obtain ⟨hx, hu⟩ := bubblePair_arc hγ k0 k2
    have ha' : a ∈ Icc a b := ⟨le_rfl, hγ.lt.le⟩
    have hb' : b ∈ Icc a b := ⟨hγ.lt.le, le_rfl⟩
    have hlt : (γ b).1 < 1 / 4 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨t, ht, hxt⟩ := intermediate_value_Icc hγ.lt.le (continuous_fst.comp_continuousOn hγ.continuousOn)
        (show (1 / 4 : ℝ) ∈ Icc (γ a).1 (γ b).1 from ⟨k1.le, hcon⟩)
      have hxt' : (γ t).1 = 1 / 4 := hxt
      have hta : a < t := ht.1.lt_of_ne fun h ↦ by rw [← h] at hxt'; linarith
      have := hu t ⟨hta, ht.2⟩ hxt'.le
      rw [hxt'] at this
      exact hγ.mem t ht ⟨hxt', by norm_num at this ⊢; linarith⟩
    exact ⟨k0.trans (hx ha' hb' hγ.lt).le, hlt, (hu b ⟨hγ.lt, le_rfl⟩ hlt.le).le⟩
  have h3 : TransGen (TimeStep bubblePair.timelike.carrier (W : Set (ℝ × ℝ))) (0, 0) (3 / 4, 3 / 4) := h W h1 h2
  have h4 : ∀ z, TransGen (TimeStep bubblePair.timelike.carrier (W : Set (ℝ × ℝ))) (0, 0) z →
      0 ≤ z.1 ∧ z.1 < 1 / 4 ∧ z.1 ^ 2 ≤ z.2 := by
    intro z hz
    induction hz with
    | single h => exact step _ _ h ⟨le_rfl, by norm_num, by norm_num⟩
    | tail _ h ih => exact step _ _ h ih
  have := (h4 _ h3).2.1
  norm_num at this

/-- **Matching cones without push-up.** The bubble pair: matching cones (so the closed cones are the hull of the open
ones, and the open field is the interior of the closed one), no full cone. Its causality is globally hyperbolic, with a
time function, strongly causal in both forms, with chronal neighbours. It has not push-up, also locally; it is not causally
open, in any of the four forms, not causally plain, and has a null cut. -/
theorem bubblePair_separates :
    bubblePair.IsMatched ∧ (∀ x, IsRegularCone (coneAt bubblePair.causal.carrier x)) ∧
      bubblePair.causality.GloballyHyperbolic ∧ bubblePair.causality.IsCausal ∧
      bubblePair.causality.CausallyCompact ∧ bubblePair.causality.StronglyCausal ∧
      bubblePair.causality.StronglyCausalOpen ∧ bubblePair.causality.LocallyStronglyCausal ∧
      bubblePair.causality.HasTimeFunction ∧ bubblePair.causality.CurvesExtend ∧
      bubblePair.causality.AbsolutelyMinimal ∧ bubblePair.causality.CausallyArcConnected ∧
      bubblePair.causality.ChronalNeighbours ∧ bubblePair.causality.HasChronalNeighbourEverywhere ∧
      bubblePair.causality.Tarentin ∧ bubblePair.causality.StronglyTarentinFuture ∧
      ¬ bubblePair.causality.PushUp ∧ ¬ bubblePair.causality.LocallyPushUp ∧
      ¬ bubblePair.causality.CausallyPlain ∧ ¬ bubblePair.causality.CausallyOpen ∧
      ¬ bubblePair.causality.CausallyOpenFuture ∧ ¬ bubblePair.causality.LocallyCausallyOpen ∧
      ¬ bubblePair.causality.LocallyCausallyOpenFuture ∧ ¬ bubblePair.causality.NoNullCut := by
  have hG := bubblePair_globallyHyperbolic
  obtain ⟨hN, hHN, hT, hZ⟩ := ConePair.ladder_of_nonempty bubblePair_isMatched.nonempty
  have hAC := bubblePair.causality_causallyArcConnected
  have hNO := bubblePair_not_causallyOpenFuture
  exact ⟨bubblePair_isMatched, bubblePair_isRegular, hG, by causal_ladder, by causal_ladder, by causal_ladder,
    hG.stronglyCausalOpen_of_tarentin hT, ConePair.locallyStronglyCausal bubblePair_isRegular, by causal_ladder,
    by causal_ladder, by causal_ladder, hAC, hN, hHN, hT, hZ, fun h ↦ hNO (by causal_ladder),
    fun h ↦ hNO (by causal_ladder), fun h ↦ hNO (by causal_ladder), fun h ↦ hNO (by causal_ladder), hNO,
    fun h ↦ hNO (by causal_ladder), fun h ↦ hNO (by causal_ladder), bubblePair_not_noNullCut⟩

end Bubble

/-! ## 4. Turning cones: matching cones, not causal -/

section Turning

/-- **The turning cones** on the plane: at `z = (x, y)`, the vectors `v` with `|⟨v, z⟩| ≤ ⟨v, Jz⟩`, `Jz = (-y, x)`, that is
within `45°` of the direction of rotation; strict for the open cones; full closed cone at the origin. -/
def turningPlane : ConePair (ℝ × ℝ) (ℝ × ℝ) where
  timelike :=
    { carrier := {p | |(p.2 : ℝ × ℝ).1 * (p.1 : ℝ × ℝ).1 + (p.2 : ℝ × ℝ).2 * (p.1 : ℝ × ℝ).2| <
        (p.2 : ℝ × ℝ).2 * (p.1 : ℝ × ℝ).1 - (p.2 : ℝ × ℝ).1 * (p.1 : ℝ × ℝ).2}
      isCone := fun x ↦
        ⟨fun k v hk hv ↦ by
          have hv' : |(v : ℝ × ℝ).1 * x.1 + (v : ℝ × ℝ).2 * x.2| < (v : ℝ × ℝ).2 * x.1 - (v : ℝ × ℝ).1 * x.2 := hv
          change |k * (v : ℝ × ℝ).1 * x.1 + k * (v : ℝ × ℝ).2 * x.2| <
            k * (v : ℝ × ℝ).2 * x.1 - k * (v : ℝ × ℝ).1 * x.2
          rw [show k * (v : ℝ × ℝ).1 * x.1 + k * (v : ℝ × ℝ).2 * x.2 =
            k * ((v : ℝ × ℝ).1 * x.1 + (v : ℝ × ℝ).2 * x.2) by ring, abs_mul, abs_of_pos hk]
          linarith [mul_lt_mul_of_pos_left hv' hk],
        fun v w hv hw ↦ by
          have hv' : |(v : ℝ × ℝ).1 * x.1 + (v : ℝ × ℝ).2 * x.2| < (v : ℝ × ℝ).2 * x.1 - (v : ℝ × ℝ).1 * x.2 := hv
          have hw' : |(w : ℝ × ℝ).1 * x.1 + (w : ℝ × ℝ).2 * x.2| < (w : ℝ × ℝ).2 * x.1 - (w : ℝ × ℝ).1 * x.2 := hw
          change |((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1) * x.1 + ((v : ℝ × ℝ).2 + (w : ℝ × ℝ).2) * x.2| <
            ((v : ℝ × ℝ).2 + (w : ℝ × ℝ).2) * x.1 - ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1) * x.2
          rw [abs_lt] at hv' hw' ⊢
          constructor <;> linarith [hv'.1, hv'.2, hw'.1, hw'.2]⟩
      isOpen := by
        have c1 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.2 : ℝ × ℝ) := continuous_snd_tangent
        have c2 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.1 : ℝ × ℝ) := continuous_fst_tangent
        exact isOpen_lt ((c1.fst.mul c2.fst).add (c1.snd.mul c2.snd)).abs
          ((c1.snd.mul c2.fst).sub (c1.fst.mul c2.snd)) }
  causal :=
    { carrier := {p | (p.1 : ℝ × ℝ) = 0 ∨ (0 < (p.2 : ℝ × ℝ).2 * (p.1 : ℝ × ℝ).1 - (p.2 : ℝ × ℝ).1 * (p.1 : ℝ × ℝ).2 ∧
        |(p.2 : ℝ × ℝ).1 * (p.1 : ℝ × ℝ).1 + (p.2 : ℝ × ℝ).2 * (p.1 : ℝ × ℝ).2| ≤
          (p.2 : ℝ × ℝ).2 * (p.1 : ℝ × ℝ).1 - (p.2 : ℝ × ℝ).1 * (p.1 : ℝ × ℝ).2)}
      isCone := fun x ↦
        ⟨fun k v hk hv ↦ hv.imp_right fun ⟨h1, h2⟩ ↦ by
          have h1' : 0 < (v : ℝ × ℝ).2 * x.1 - (v : ℝ × ℝ).1 * x.2 := h1
          have h2' : |(v : ℝ × ℝ).1 * x.1 + (v : ℝ × ℝ).2 * x.2| ≤ (v : ℝ × ℝ).2 * x.1 - (v : ℝ × ℝ).1 * x.2 := h2
          change 0 < k * (v : ℝ × ℝ).2 * x.1 - k * (v : ℝ × ℝ).1 * x.2 ∧
            |k * (v : ℝ × ℝ).1 * x.1 + k * (v : ℝ × ℝ).2 * x.2| ≤
              k * (v : ℝ × ℝ).2 * x.1 - k * (v : ℝ × ℝ).1 * x.2
          rw [show k * (v : ℝ × ℝ).1 * x.1 + k * (v : ℝ × ℝ).2 * x.2 =
            k * ((v : ℝ × ℝ).1 * x.1 + (v : ℝ × ℝ).2 * x.2) by ring, abs_mul, abs_of_pos hk]
          exact ⟨by linarith [mul_pos hk h1'], by linarith [mul_le_mul_of_nonneg_left h2' hk.le]⟩,
        fun v w hv hw ↦ by
          rcases hv with hv | ⟨h1, h2⟩
          · exact Or.inl hv
          rcases hw with hw | ⟨k1, k2⟩
          · exact Or.inl hw
          refine Or.inr ?_
          have h1' : 0 < (v : ℝ × ℝ).2 * x.1 - (v : ℝ × ℝ).1 * x.2 := h1
          have h2' : |(v : ℝ × ℝ).1 * x.1 + (v : ℝ × ℝ).2 * x.2| ≤ (v : ℝ × ℝ).2 * x.1 - (v : ℝ × ℝ).1 * x.2 := h2
          have k1' : 0 < (w : ℝ × ℝ).2 * x.1 - (w : ℝ × ℝ).1 * x.2 := k1
          have k2' : |(w : ℝ × ℝ).1 * x.1 + (w : ℝ × ℝ).2 * x.2| ≤ (w : ℝ × ℝ).2 * x.1 - (w : ℝ × ℝ).1 * x.2 := k2
          change 0 < ((v : ℝ × ℝ).2 + (w : ℝ × ℝ).2) * x.1 - ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1) * x.2 ∧
            |((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1) * x.1 + ((v : ℝ × ℝ).2 + (w : ℝ × ℝ).2) * x.2| ≤
              ((v : ℝ × ℝ).2 + (w : ℝ × ℝ).2) * x.1 - ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1) * x.2
          rw [abs_le] at h2' k2' ⊢
          exact ⟨by linarith, by linarith [h2'.1, k2'.1], by linarith [h2'.2, k2'.2]⟩⟩
      full_or_regular := fun x ↦ by
        by_cases hx : x = 0
        · exact Or.inl (eq_univ_of_forall fun v ↦ Or.inl hx)
        · exact Or.inr ⟨x.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - x.2 • ContinuousLinearMap.fst ℝ ℝ ℝ, fun v hv ↦ by
            have h1 : 0 < (v : ℝ × ℝ).2 * x.1 - (v : ℝ × ℝ).1 * x.2 := (hv.resolve_left hx).1
            change 0 < x.1 * (v : ℝ × ℝ).2 - x.2 * (v : ℝ × ℝ).1
            linarith⟩
      isClosed := by
        have c1 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.2 : ℝ × ℝ) := continuous_snd_tangent
        have c2 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.1 : ℝ × ℝ) := continuous_fst_tangent
        have hcl : IsClosed {p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) |
            |(p.2 : ℝ × ℝ).1 * (p.1 : ℝ × ℝ).1 + (p.2 : ℝ × ℝ).2 * (p.1 : ℝ × ℝ).2| ≤
              (p.2 : ℝ × ℝ).2 * (p.1 : ℝ × ℝ).1 - (p.2 : ℝ × ℝ).1 * (p.1 : ℝ × ℝ).2} :=
          isClosed_le ((c1.fst.mul c2.fst).add (c1.snd.mul c2.snd)).abs
            ((c1.snd.mul c2.fst).sub (c1.fst.mul c2.snd))
        convert hcl using 1
        ext ⟨x, v⟩
        change ((x = 0 ∨ (0 < (v : ℝ × ℝ).2 * x.1 - (v : ℝ × ℝ).1 * x.2 ∧
          |(v : ℝ × ℝ).1 * x.1 + (v : ℝ × ℝ).2 * x.2| ≤ (v : ℝ × ℝ).2 * x.1 - (v : ℝ × ℝ).1 * x.2)) ∨ (v : ℝ × ℝ) = 0) ↔
          |(v : ℝ × ℝ).1 * x.1 + (v : ℝ × ℝ).2 * x.2| ≤ (v : ℝ × ℝ).2 * x.1 - (v : ℝ × ℝ).1 * x.2
        constructor
        · rintro ((rfl | ⟨-, h⟩) | h)
          · simp
          · exact h
          · have k1 : (v : ℝ × ℝ).1 = 0 := congrArg Prod.fst h
            have k2 : (v : ℝ × ℝ).2 = 0 := congrArg Prod.snd h
            rw [k1, k2]; simp
        · intro h
          rcases ((abs_nonneg _).trans h).eq_or_lt with h0 | h0
          · -- both products vanish: `x = 0` or `v = 0`
            have h1 : (v : ℝ × ℝ).1 * x.1 + (v : ℝ × ℝ).2 * x.2 = 0 := abs_nonpos_iff.1 (h.trans h0.symm.le)
            have h2 : ((v : ℝ × ℝ).1 ^ 2 + (v : ℝ × ℝ).2 ^ 2) * (x.1 ^ 2 + x.2 ^ 2) = 0 := by
              have : ((v : ℝ × ℝ).1 ^ 2 + (v : ℝ × ℝ).2 ^ 2) * (x.1 ^ 2 + x.2 ^ 2) =
                ((v : ℝ × ℝ).1 * x.1 + (v : ℝ × ℝ).2 * x.2) ^ 2 + ((v : ℝ × ℝ).2 * x.1 - (v : ℝ × ℝ).1 * x.2) ^ 2 := by ring
              rw [this, h1, ← h0]; ring
            have key : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = 0 → z = 0 := fun z hz ↦
              Prod.ext (by nlinarith [sq_nonneg z.1, sq_nonneg z.2, sq_abs z.1] : z.1 = 0)
                (by nlinarith [sq_nonneg z.1, sq_nonneg z.2] : z.2 = 0)
            rcases mul_eq_zero.1 h2 with h3 | h3
            · exact Or.inr (key _ h3)
            · exact Or.inl (Or.inl (key _ h3))
          · exact Or.inl (Or.inr ⟨h0, h⟩) }
  subset := fun _ h ↦ Or.inr ⟨(abs_nonneg _).trans_lt h, h.le⟩

/-- **The turning cones on the plane less the origin.** -/
def turningPair : ConePair (ℝ × ℝ) originlessPlane := turningPlane.onOpen originlessPlane

theorem turningPair_isMatched : turningPair.IsMatched := fun x ↦ ConePair.MatchAt.onOpen (by
  obtain ⟨z, hz⟩ := x
  have hz0 : z ≠ 0 := hz
  have hpos : 0 < z.1 * z.1 + z.2 * z.2 := by
    rcases (add_nonneg (mul_self_nonneg z.1) (mul_self_nonneg z.2)).eq_or_lt with h | h
    · exact absurd (Prod.ext (by nlinarith [mul_self_nonneg z.1, mul_self_nonneg z.2] : z.1 = 0)
        (by nlinarith [mul_self_nonneg z.1, mul_self_nonneg z.2] : z.2 = 0)) hz0
    · exact h
  refine ⟨⟨(-z.2, z.1), ?_⟩, fun v hv w hw ↦ ?_⟩
  · change |-z.2 * z.1 + z.1 * z.2| < z.1 * z.1 - -z.2 * z.2
    rw [show -z.2 * z.1 + z.1 * z.2 = 0 by ring, abs_zero]; linarith
  · have h2 : |(v : ℝ × ℝ).1 * z.1 + (v : ℝ × ℝ).2 * z.2| ≤ (v : ℝ × ℝ).2 * z.1 - (v : ℝ × ℝ).1 * z.2 :=
      (hv.resolve_left hz0).2
    have k2 : |(w : ℝ × ℝ).1 * z.1 + (w : ℝ × ℝ).2 * z.2| < (w : ℝ × ℝ).2 * z.1 - (w : ℝ × ℝ).1 * z.2 := hw
    change |((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1) * z.1 + ((v : ℝ × ℝ).2 + (w : ℝ × ℝ).2) * z.2| <
      ((v : ℝ × ℝ).2 + (w : ℝ × ℝ).2) * z.1 - ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1) * z.2
    rw [abs_le] at h2; rw [abs_lt] at k2 ⊢
    constructor <;> linarith [h2.1, h2.2, k2.1, k2.2])

theorem turningPair_isRegular (x : originlessPlane) : IsRegularCone (coneAt turningPair.causal.carrier x) :=
  ConePair.onOpen_isRegularCone ((turningPlane.causal.full_or_regular (x : ℝ × ℝ)).resolve_left fun h ↦ by
    have h0 : (0 : ℝ × ℝ) ∈ coneAt turningPlane.causal.carrier (x : ℝ × ℝ) := h ▸ mem_univ _
    rcases h0 with h0 | ⟨h0, -⟩
    · exact x.2 h0
    · have : (0 : ℝ) < 0 * _ - 0 * _ := h0
      simp at this)

/-- The spiral `e^{kθ} (cos θ, sin θ)`. -/
def spiralCurve (k θ : ℝ) : ℝ × ℝ := (Real.exp (k * θ) * Real.cos θ, Real.exp (k * θ) * Real.sin θ)

/-- **A spiral of slope `|k| < 1` is timelike for the turning cones**, and avoids the origin. -/
theorem spiral_isTimeArc {k a b : ℝ} (hk : |k| < 1) (hab : a < b) :
    IsTimeArc turningPlane.timelike.carrier {z | z ≠ 0} (spiralCurve k) a b := by
  have hsc : ∀ θ : ℝ, Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := fun θ ↦ by
    have := Real.sin_sq_add_cos_sq θ; nlinarith
  refine isTimeArc_of_hasDerivAt (γ' := fun θ ↦ (Real.exp (k * θ) * k * Real.cos θ + Real.exp (k * θ) * -Real.sin θ,
    Real.exp (k * θ) * k * Real.sin θ + Real.exp (k * θ) * Real.cos θ)) hab (fun θ ↦ ?_) (by fun_prop)
    (fun θ _ h0 ↦ ?_) fun θ _ ↦ ?_
  · have he : HasDerivAt (fun θ : ℝ ↦ Real.exp (k * θ)) (Real.exp (k * θ) * k) θ := by
      simpa using ((hasDerivAt_id θ).const_mul k).exp
    exact (he.mul (Real.hasDerivAt_cos θ)).prodMk (he.mul (Real.hasDerivAt_sin θ))
  · have hp := Real.exp_pos (k * θ)
    have h1 : Real.cos θ = 0 := (mul_eq_zero.1 (congrArg Prod.fst h0)).resolve_left hp.ne'
    have h2 : Real.sin θ = 0 := (mul_eq_zero.1 (congrArg Prod.snd h0)).resolve_left hp.ne'
    have := hsc θ
    rw [h1, h2] at this; norm_num at this
  · set e := Real.exp (k * θ)
    have hp : 0 < e := Real.exp_pos (k * θ)
    change |(e * k * Real.cos θ + e * -Real.sin θ) * (e * Real.cos θ) +
        (e * k * Real.sin θ + e * Real.cos θ) * (e * Real.sin θ)| <
      (e * k * Real.sin θ + e * Real.cos θ) * (e * Real.cos θ) -
        (e * k * Real.cos θ + e * -Real.sin θ) * (e * Real.sin θ)
    have e1 : (e * k * Real.cos θ + e * -Real.sin θ) * (e * Real.cos θ) +
        (e * k * Real.sin θ + e * Real.cos θ) * (e * Real.sin θ) = k * (e * e) := by
      linear_combination (e * e * k) * hsc θ
    have e2 : (e * k * Real.sin θ + e * Real.cos θ) * (e * Real.cos θ) -
        (e * k * Real.cos θ + e * -Real.sin θ) * (e * Real.sin θ) = e * e := by
      linear_combination (e * e) * hsc θ
    rw [e1, e2, abs_mul, abs_of_pos (mul_pos hp hp)]
    nlinarith [mul_pos hp hp]

/-- The ends of a spiral are related. -/
theorem turningPair_le_spiral {k a b : ℝ} (hk : |k| < 1) (hab : a < b) {x y : originlessPlane}
    (hx : spiralCurve k a = x) (hy : spiralCurve k b = y) : turningPair.causality.le ⊤ x y := by
  refine (turningPlane.onOpen_le_iff originlessPlane).2 ⟨spiralCurve k, a, b,
    ((spiral_isTimeArc hk hab).mono (turningPlane.timelike_subset_withZero) fun z hz ↦ ?_).isLipCurve, hx, hy⟩
  exact ⟨⟨z, hz⟩, trivial, rfl⟩

theorem spiralCurve_two_pi (k : ℝ) (n : ℤ) : spiralCurve k (n * (2 * Real.pi)) =
    (Real.exp (k * (n * (2 * Real.pi))), 0) := by
  simp [spiralCurve, Real.cos_int_mul_two_pi, show Real.sin (n * (2 * Real.pi)) = 0 by
    rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring]; exact Real.sin_int_mul_pi _]

/-- **Matching cones, not causal.** The turning cones on the plane less the origin: matching cones, no full cone. Their
causality has chronal neighbours and is locally strongly causal. It is not causal, not strongly causal in either form,
not globally hyperbolic, not causally compact, and has no time function. -/
theorem turningPair_separates :
    turningPair.IsMatched ∧ (∀ x, IsRegularCone (coneAt turningPair.causal.carrier x)) ∧
      turningPair.causality.AbsolutelyMinimal ∧ turningPair.causality.CausallyArcConnected ∧
      turningPair.causality.CurvesExtend ∧ turningPair.causality.ChronalNeighbours ∧
      turningPair.causality.HasChronalNeighbourEverywhere ∧ turningPair.causality.Tarentin ∧
      turningPair.causality.StronglyTarentinFuture ∧ turningPair.causality.LocallyStronglyCausal ∧
      ¬ turningPair.causality.IsCausal ∧ ¬ turningPair.causality.StronglyCausal ∧
      ¬ turningPair.causality.StronglyCausalOpen ∧ ¬ turningPair.causality.GloballyHyperbolic ∧
      ¬ turningPair.causality.CausallyCompact ∧ ¬ turningPair.causality.HasTimeFunction := by
  obtain ⟨hN, hHN, hT, hZ⟩ := ConePair.ladder_of_nonempty turningPair_isMatched.nonempty
  have hAC := turningPair.causality_causallyArcConnected
  have hne : ∀ r : ℝ, r ≠ 0 → ((r, 0) : ℝ × ℝ) ∈ originlessPlane := fun r hr h ↦ hr (congrArg Prod.fst h)
  have h0 : ∀ θ, spiralCurve 0 θ = (Real.cos θ, Real.sin θ) := fun θ ↦ by simp [spiralCurve]
  have hNC : ¬ turningPair.causality.IsCausal := by
    intro h
    have h1 : turningPair.causality.le ⊤ ⟨(1, 0), hne 1 one_ne_zero⟩ ⟨(-1, 0), hne (-1) (by norm_num)⟩ :=
      turningPair_le_spiral (k := 0) (by norm_num) Real.pi_pos (by rw [h0]; simp) (by rw [h0]; simp)
    have h2 : turningPair.causality.le ⊤ ⟨(-1, 0), hne (-1) (by norm_num)⟩ ⟨(1, 0), hne 1 one_ne_zero⟩ :=
      turningPair_le_spiral (k := 0) (a := Real.pi) (b := 2 * Real.pi) (by norm_num) (by linarith [Real.pi_pos])
        (by rw [h0]; simp) (by rw [h0]; simp)
    have h3 : (1 : ℝ) = -1 := congrArg (fun z : originlessPlane ↦ (z : ℝ × ℝ).1) (h h1 h2)
    norm_num at h3
  have hNCC : ¬ turningPair.causality.CausallyCompact := by
    intro h
    have hc := (h ⟨(1, 0), hne 1 one_ne_zero⟩ ⟨(1, 0), hne 1 one_ne_zero⟩).image
      (continuous_fst.comp continuous_subtype_val)
    obtain ⟨B, hB⟩ := hc.bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt (max B 0)
    have hn0 : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
    have hπ := Real.pi_pos
    set R := Real.exp (n * Real.pi) with hR
    have hR0 : R ≠ 0 := (Real.exp_pos _).ne'
    have k1 : turningPair.causality.le ⊤ ⟨(1, 0), hne 1 one_ne_zero⟩ ⟨(R, 0), hne R hR0⟩ :=
      turningPair_le_spiral (k := 1 / 2) (a := ((0 : ℤ) : ℝ) * (2 * Real.pi)) (b := ((n : ℤ) : ℝ) * (2 * Real.pi))
        (by rw [abs_of_pos] <;> norm_num) (by push_cast; nlinarith) (by rw [spiralCurve_two_pi]; simp)
        ((spiralCurve_two_pi _ _).trans (Prod.ext (congrArg Real.exp (by push_cast; ring)) rfl))
    have k2 : turningPair.causality.le ⊤ ⟨(R, 0), hne R hR0⟩ ⟨(1, 0), hne 1 one_ne_zero⟩ :=
      turningPair_le_spiral (k := -(1 / 2)) (a := ((-n : ℤ) : ℝ) * (2 * Real.pi)) (b := ((0 : ℤ) : ℝ) * (2 * Real.pi))
        (by rw [abs_neg, abs_of_pos] <;> norm_num) (by push_cast; nlinarith)
        ((spiralCurve_two_pi _ _).trans (Prod.ext (congrArg Real.exp (by push_cast; ring)) rfl)) (by rw [spiralCurve_two_pi]; simp)
    have h1 : R ≤ B := hB ⟨_, Causality.mem_diamond.2 ⟨k1, k2⟩, rfl⟩
    have h2 := Real.add_one_le_exp (n * Real.pi)
    have h3 : (n : ℝ) ≤ n * Real.pi := by nlinarith [Real.two_le_pi]
    linarith [le_max_left B 0]
  exact ⟨turningPair_isMatched, turningPair_isRegular, by causal_ladder, hAC, by causal_ladder, hN, hHN, hT, hZ,
    ConePair.locallyStronglyCausal turningPair_isRegular, hNC, fun h ↦ hNC (by causal_ladder),
    fun h ↦ hNC (by causal_ladder), fun h ↦ hNC (by causal_ladder), hNCC, fun h ↦ hNC (by causal_ladder)⟩

end Turning

/-! ## 5. Minkowski's cones less a point; the horizontal half lines; the full cones -/

/-- Minkowski's cones on `ℝ^{1,1}` less a point. -/
def offOriginPair : ConePair (Minkowski 1) offOrigin :=
  (slopePair (EuclideanSpace ℝ (Fin 1)) 1 1 one_pos le_rfl).onOpen offOrigin

theorem offOriginPair_causality : offOriginPair.causality = offOriginCausality := by
  unfold offOriginPair offOriginCausality
  rw [ConePair.onOpen_causality, slopePair_one_one_causality]

/-- **Matching cones, not future one-connected**: Minkowski's cones less a point. -/
theorem offOriginPair_not_futureOneConnected : offOriginPair.IsMatched ∧
    (∀ x, IsRegularCone (coneAt offOriginPair.causal.carrier x)) ∧ ¬ offOriginPair.causality.FutureOneConnected :=
  ⟨fun _ ↦ ConePair.MatchAt.onOpen (slopePair_isMatched one_pos _),
    fun _ ↦ ConePair.onOpen_isRegularCone (slopeClosed_isRegular one_pos), by
      rw [offOriginPair_causality]; exact offOrigin_separates_noNullCut.2.1⟩

/-- **Without open cones**: the horizontal half lines on the plane, no full cone. Not tarentin, without chronal
neighbours, no point has a chronal neighbour, not strongly tarentin in the future. -/
theorem horizontalPair_separates : (∀ x, IsRegularCone (coneAt horizontalPair.causal.carrier x)) ∧
    (∀ x, (coneAt horizontalPair.causal.carrier x).Nonempty) ∧ horizontalPair.causality.LocallyStronglyCausal ∧
    ¬ horizontalPair.causality.Tarentin ∧ ¬ horizontalPair.causality.ChronalNeighbours ∧
    ¬ horizontalPair.causality.HasChronalNeighbourEverywhere ∧ ¬ horizontalPair.causality.StronglyTarentinFuture := by
  have hreg : ∀ x, IsRegularCone (coneAt horizontalPair.causal.carrier x) := fun _ ↦ horizontalRay_isRegular
  have hlt : ∀ x y, ¬ horizontalPair.causality.lt ⊤ x y := fun _ _ ↦ ConePair.not_lt_of_coneAt_eq_empty_left rfl
  have hNH := Causality.not_hasChronalNeighbourEverywhere_of_forall_not_lt hlt
  refine ⟨hreg, fun _ ↦ ⟨((1 : ℝ), (0 : ℝ)), one_pos, rfl⟩, ConePair.locallyStronglyCausal hreg, fun hT ↦ ?_,
    fun h ↦ hNH (by causal_ladder), hNH, fun h ↦ hNH (by causal_ladder)⟩
  obtain ⟨p, -, q, -, hx⟩ := hT (0, 0) univ univ_mem
  -- a diamond lies on a horizontal line
  have hsub : horizontalPair.causality.diamond ⊤ p q ⊆ {z | z.2 = p.2} := fun z hz ↦
    ((horizontal_le_iff (W := ((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)))).1 (Causality.mem_diamond.1 hz).1).2.1.symm
  have h1 := interior_mono hsub hx
  have hc : Tendsto (fun s : ℝ ↦ ((0, s) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (0, 0)) :=
    ((Continuous.prodMk_right (0 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := ((hc.eventually (isOpen_interior.mem_nhds h1)).and self_mem_nhdsWithin).exists
  have h2 : s = p.2 := interior_subset (s := {z : ℝ × ℝ | z.2 = p.2}) hs
  have h3 : (0 : ℝ) = p.2 := interior_subset (s := {z : ℝ × ℝ | z.2 = p.2}) h1
  exact (ne_of_gt hs0) (h2.trans h3.symm)

/-- The full cones on the plane, open and closed. -/
def fullPair : ConePair (ℝ × ℝ) (ℝ × ℝ) :=
  constPair univ univ isCone_univ isOpen_univ isCone_univ (Or.inl rfl) (by rw [univ_union]; exact isClosed_univ)
    Subset.rfl

/-- **With a full cone at every point**: matching cones, not locally strongly causal. -/
theorem fullPair_not_locallyStronglyCausal :
    fullPair.IsMatched ∧ ¬ fullPair.causality.LocallyStronglyCausal := by
  refine ⟨fun _ ↦ ⟨⟨(0 : ℝ × ℝ), trivial⟩, fun _ _ _ _ ↦ trivial⟩, fun h ↦ ?_⟩
  obtain ⟨W, h0, hW⟩ := h (0, 0)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 W.isOpen _ h0
  obtain ⟨V, hV, hVr, hVc⟩ := hW _ h0 _ (Metric.ball_mem_nhds _ (half_pos hr))
  let B : Opens (ℝ × ℝ) := ⟨Metric.ball (0, 0) r, Metric.isOpen_ball⟩
  have hz : ((r / 2, 0) : ℝ × ℝ) ∈ B := by
    change dist ((r / 2, 0) : ℝ × ℝ) (0, 0) < r
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr), max_eq_left (half_pos hr).le]
    linarith
  have h1 : ∀ x ∈ B, ∀ y ∈ B, fullPair.causality.le W x y := fun x hx y hy ↦
    fullPair.causality.le_mono (fun z hz ↦ hball hz)
      ((constPair_le_iff_of_convex (U := B) (convex_ball _ _)).2 ⟨hx, hy, Or.inl trivial⟩)
  have h0B : ((0, 0) : ℝ × ℝ) ∈ B := Metric.mem_ball_self hr
  have h0V := mem_of_mem_nhds hV
  have h2 := hVr (hVc.2 _ h0V _ h0V (Causality.mem_diamond.2 ⟨h1 _ h0B _ hz, h1 _ hz _ h0B⟩))
  rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr),
    max_eq_left (half_pos hr).le] at h2
  exact lt_irrefl _ h2

end Causal
