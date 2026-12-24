import Causal.NoNullCut
import Causal.Model.ChartReentryCylinder
import Causal.Model.StaticCauchy
import Causal.Model.MinkowskiFutureOneConnected
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# No null cut: Minkowski space, the closed cylinder, `ℝ^{1,1}` less a point, the wide cones

The models of `Causal.NoNullCut` (a model file; `T-abs-no-null-cut`). No label is marked.

> x ≤_W y and x ≪ y give x ≪_W y, for every open W (`programme/roadmap.toml`, `T-abs-no-null-cut`, title)

* `static_noNullCut`, `minkowski_noNullCut`: `ℝ × E` has no null cut, `E` a strictly convex normed space.
* `cylinder_separates_noNullCut`: the static closed cylinder has a null cut, and is not future one-connected;
  it has every other node.
* `offOrigin_separates_noNullCut`: `ℝ^{1,1}` less a point has no null cut and is not future one-connected.
* `wideMinkowski_separates_noNullCut` (`n ≥ 1`): the causal cones `‖dx‖ ≤ 2 dt` with the chronological cones
  `‖dx‖ < dt`. Future one-connected, globally hyperbolic, tarentin, causally arc-connected, with chronal
  neighbours; it has a null cut. It lacks push-up.

## Hypothesis checklist

| | here |
|---|---|
| `E` strictly convex | asked by `static_noNullCut`; whether it is needed is not treated |

## SCOPE (disclosed)

* `wideMinkowski` is no Lorentzian spacetime: its two relations have different cones.
* `offOriginCausality` is the spacetime `↥(ℝ^{1,1} ∖ {0})`; that it is not causally compact is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Function TopologicalSpace Topology Filter

/-! ## 1. Static spacetimes over a strictly convex space have no null cut -/

section StrictlyConvex

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]

/-- **A causal curve of an open `U ⊆ ℝ × E` whose ends are chronologically related in `ℝ × E` gives
`≪_U`**, `E` strictly convex. Otherwise, by push-up, the curve is null between any two near points; the
points are then on one line, step by step, and the curve is null between its ends. -/
theorem staticLt_of_staticLe_of_dist_lt {U : Set (ℝ × E)} (hU : IsOpen U) {p q : ℝ × E}
    (h : staticLe U p q) (hd : dist p.2 q.2 < q.1 - p.1) : staticLt U p q := by
  by_contra hn
  obtain ⟨hpq, γ, h0, h1, hγ⟩ := h
  obtain ⟨ρ, hρ, hρU⟩ := hγ.isCompact_graph.exists_thickening_subset_open hU (by
    rintro _ ⟨τ, hτ, rfl⟩; exact hγ.mem τ hτ)
  -- near points of the curve are null related
  have hloc : ∀ s ∈ Icc p.1 q.1, ∀ t ∈ Icc p.1 q.1, s ≤ t → t - s < ρ →
      dist (γ s) (γ t) = t - s := by
    intro s hs t ht hst hlt
    have hle := hγ.lip s hs t ht
    rw [one_mul, abs_sub_comm, abs_of_nonneg (by linarith)] at hle
    by_contra hne
    have hst' : staticLt U (s, γ s) (t, γ t) := staticLt_of_ball (ρ := ρ)
      (fun z hz => hρU (Metric.mem_thickening_iff.2 ⟨(s, γ s), ⟨s, hs, rfl⟩, hz⟩))
      (lt_of_le_of_ne hle hne) hlt
    have e1 : staticLe U p (s, γ s) := ⟨hs.1, γ, h0, rfl, hγ.restrict le_rfl hs.2⟩
    have e2 : staticLe U (t, γ t) q := ⟨ht.2, γ, rfl, h1, hγ.restrict ht.1 le_rfl⟩
    exact hn (staticLt_of_staticLt_of_staticLe hU (staticLt_of_staticLe_of_staticLt hU e1 hst') e2)
  -- hence all of them
  have hall : ∀ n : ℕ, ∀ s ∈ Icc p.1 q.1, ∀ t ∈ Icc p.1 q.1, s ≤ t → t - s ≤ n * (ρ / 2) →
      dist (γ s) (γ t) = t - s := by
    intro n
    induction n with
    | zero =>
      intro s hs t ht hst hle
      exact hloc s hs t ht hst (by simp at hle; linarith)
    | succ n ih =>
      intro s hs t ht hst hle
      push_cast at hle
      by_cases hsmall : t - s < ρ
      · exact hloc s hs t ht hst hsmall
      push Not at hsmall
      have hm : t - ρ / 2 ∈ Icc p.1 q.1 := ⟨by linarith [hs.1], by linarith [ht.2]⟩
      have hm' : t - ρ / 2 - ρ / 4 ∈ Icc p.1 q.1 := ⟨by linarith [hs.1], by linarith [ht.2]⟩
      have d1 := ih s hs _ hm (by linarith) (by linarith)
      have d2 := ih s hs _ hm' (by linarith) (by linarith)
      have d3 := hloc _ hm' _ hm (by linarith) (by linarith)
      have d4 := hloc _ hm _ ht (by linarith) (by linarith)
      have d5 := hloc _ hm' _ ht (by linarith) (by linarith)
      have w1 : Wbtw ℝ (γ s) (γ (t - ρ / 2 - ρ / 4)) (γ (t - ρ / 2)) :=
        dist_add_dist_eq_iff.1 (by rw [d1, d2, d3]; ring)
      have w2 : Wbtw ℝ (γ (t - ρ / 2 - ρ / 4)) (γ (t - ρ / 2)) (γ t) :=
        dist_add_dist_eq_iff.1 (by rw [d3, d4, d5]; ring)
      have hne : γ (t - ρ / 2 - ρ / 4) ≠ γ (t - ρ / 2) := fun h => by
        rw [h, dist_self] at d3; linarith
      have := dist_add_dist_eq_iff.2 (w1.trans_expand_right w2 hne)
      rw [← this, d1, d4]; ring
  obtain ⟨n, hnn⟩ := exists_nat_ge ((q.1 - p.1) / (ρ / 2))
  have := hall n p.1 ⟨le_rfl, hpq⟩ q.1 ⟨hpq, le_rfl⟩ hpq (by rwa [div_le_iff₀ (by linarith)] at hnn)
  rw [h0, h1] at this
  linarith

/-- **`ℝ × E` has no null cut**, `E` a strictly convex normed space. -/
theorem static_noNullCut : (staticCausality E).NoNullCut := fun W _ _ h₁ h₂ =>
  staticLt_of_staticLe_of_dist_lt W.isOpen h₁ (staticCausality.lt_top_iff.1 h₂)

end StrictlyConvex

/-- **Minkowski space has no null cut.** -/
theorem minkowski_noNullCut (n : ℕ) : (minkowski n).NoNullCut := static_noNullCut

/-! ## 2. The closed cylinder: a null cut -/

section Cylinder

open ChartReentryCylinder

private instance : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩

/-- **The static closed cylinder has a null cut, and is not future one-connected.** The null line of the
strip from `(0, 0)` to `(5/2, 5/2)` is longer than the other way round the circle. The cylinder has every other
node of the causality sort. Future one-connectedness fails because it would exclude this null cut
(`Causality.GloballyHyperbolic.lt_of_le_of_futureOneConnected`). -/
theorem cylinder_separates_noNullCut :
    ¬ cyl.NoNullCut ∧ ¬ cyl.FutureOneConnected ∧
      T2Space (ℝ × Circ) ∧ SecondCountableTopology (ℝ × Circ) ∧
      (∀ W, cyl.AbsolutelyMinimalOn W) ∧ cyl.AbsolutelyMinimal ∧ cyl.CausallyArcConnected ∧
      cyl.IsCausal ∧ cyl.CausallyCompact ∧ cyl.GloballyHyperbolic ∧ cyl.StronglyCausal ∧
      cyl.StronglyCausalOpen ∧ cyl.LocallyStronglyCausal ∧ cyl.HasTimeFunction ∧ cyl.CurvesExtend ∧
      cyl.PushUp ∧ cyl.LocallyPushUp ∧ cyl.CausallyOpen ∧ cyl.CausallyOpenFuture ∧
      cyl.LocallyCausallyOpen ∧ cyl.LocallyCausallyOpenFuture ∧ cyl.CausallyPlain ∧ cyl.Tarentin ∧
      cyl.ChronalNeighbours ∧ cyl.HasChronalNeighbourEverywhere ∧ cyl.StronglyTarentinFuture := by
  haveI : SecondCountableTopology Circ := inferInstanceAs (SecondCountableTopology (AddCircle (4 : ℝ)))
  have hC : cyl.CausallyArcConnected := staticCausality.causallyArcConnected
  have hG : cyl.GloballyHyperbolic := staticCausality.globallyHyperbolic
  have hT : cyl.Tarentin := staticCausality.tarentin
  have hP : cyl.PushUp := staticCausality.pushUp
  have hN : cyl.ChronalNeighbours := staticCausality.chronalNeighbours
  have hO : cyl.CausallyOpen := staticCausality.causallyOpen
  have hTF : cyl.HasTimeFunction := staticCausality.hasTimeFunction
  have hSO : cyl.StronglyCausalOpen := staticCausality.stronglyCausalOpen
  have h0 : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have h5 : (5 / 2 : ℝ) ∈ Ioo (-1 / 2 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  let x : ℝ × Circ := (0, ((0 : ℝ) : Circ))
  let y : ℝ × Circ := (5 / 2, ((5 / 2 : ℝ) : Circ))
  -- the null line of the strip
  have hle : cyl.le strip x y := by
    refine ⟨by norm_num [x, y], fun t => ((t : ℝ) : Circ), rfl, rfl, fun t _ t' _ => ?_, fun t ht => ?_⟩
    · rw [dist_eq_norm, ← AddCircle.coe_sub, one_mul, ← Real.norm_eq_abs]
      exact QuotientAddGroup.norm_mk_le_norm
    · exact ⟨t, ⟨by linarith [show (0 : ℝ) ≤ t from ht.1], by linarith [show t ≤ 5 / 2 from ht.2]⟩, rfl⟩
  -- the other way round
  have hlt : cyl.lt ⊤ x y := by
    rw [staticCausality.lt_top_iff]
    have h4 : ((5 / 2 : ℝ) : Circ) = ((-(3 / 2) : ℝ) : Circ) := by
      rw [show (5 / 2 : ℝ) = -(3 / 2) + 4 by norm_num, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    change dist ((0 : ℝ) : Circ) ((5 / 2 : ℝ) : Circ) < 5 / 2 - 0
    rw [h4, dist_eq_norm, ← AddCircle.coe_sub]
    refine (QuotientAddGroup.norm_mk_le_norm).trans_lt ?_
    rw [Real.norm_eq_abs, abs_of_pos] <;> norm_num
  -- not in the strip: `≪` is open, and an earlier end is not even causally related
  have hnlt : ¬ cyl.lt strip x y := by
    intro h
    have hcont : Continuous fun t : ℝ => ((t, ((5 / 2 : ℝ) : Circ)) : ℝ × Circ) := by fun_prop
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (((cyl.isOpen_lt_right strip x).preimage hcont).mem_nhds (show (5 / 2 : ℝ) ∈ _ from h))
    obtain ⟨t, h1, h2⟩ := exists_between hl
    have := abs_sub_le_of_le (cyl.le_of_lt (hsub ⟨h1, h2.trans hu⟩ : cyl.lt strip x
      (t, ((5 / 2 : ℝ) : Circ)))) h0 h5 rfl rfl
    have h3 := (abs_le.1 this).1
    simp only [x] at h3
    linarith
  have hcl : closure (cyl.diamond strip x y) ⊆ strip := by
    have hK : IsClosed ((univ : Set ℝ) ×ˢ (((↑) : ℝ → Circ) '' Icc (0 : ℝ) (5 / 2))) :=
      isClosed_univ.prod (isCompact_Icc.image (AddCircle.continuous_mk' (4 : ℝ))).isClosed
    refine (closure_minimal (fun p hp => ?_) hK).trans ?_
    · obtain ⟨h1, h2⟩ := Causality.mem_diamond.1 hp
      obtain ⟨w, hw, hwp⟩ := mem_strip.1 (cyl.le_mem_right h1)
      have e1 := abs_le.1 (abs_sub_le_of_le h1 h0 hw rfl hwp)
      have e2 := abs_le.1 (abs_sub_le_of_le h2 hw h5 hwp rfl)
      simp only [x, y] at e1 e2
      exact ⟨mem_univ _, w, ⟨by linarith [e1.1, e1.2, e2.1, e2.2], by linarith [e1.1, e1.2, e2.1, e2.2]⟩, hwp⟩
    · rintro p ⟨-, w, hw, hwp⟩
      exact ⟨w, ⟨by linarith [hw.1], by linarith [hw.2]⟩, hwp⟩
  exact ⟨fun h => hnlt (h strip hle hlt), fun hF => hnlt
      (hG.lt_of_le_of_futureOneConnected hT hC hP hN.2 hF hle hlt hcl), inferInstance, inferInstance,
    cyl.absolutelyMinimalOn, by causal_ladder, hC, by causal_ladder, by causal_ladder, hG,
    by causal_ladder, hSO, by causal_ladder, hTF, by causal_ladder, hP, by causal_ladder, hO,
    by causal_ladder, by causal_ladder, by causal_ladder, by causal_ladder, hT, hN, by causal_ladder,
    by causal_ladder⟩

end Cylinder

/-! ## 3. The plane `ℝ^{1,1}` less a point -/

section Punctured

/-- `ℝ^{1,1}` less the origin, an open set of `ℝ^{1,1}`. -/
def offOrigin : Opens (Minkowski 1) := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- **The spacetime `ℝ^{1,1} ∖ {0}`**. -/
noncomputable def offOriginCausality : Causality offOrigin :=
  ((minkowski 1).restrict offOrigin).toSubtype

/-- The chronal curve from `(-1, 0)` to `(1, 0)` that passes the origin on the side `a`. -/
noncomputable def sideCurve (a : ℝ) (s : ℝ) : Minkowski 1 :=
  (2 * s - 1, (a * (1 - |2 * s - 1|)) • unitVec 1 one_pos)

theorem sideCurve_mem {a : ℝ} (ha : a ≠ 0) (s : ℝ) : sideCurve a s ∈ offOrigin := by
  intro h
  have h1 : 2 * s - 1 = 0 := congrArg Prod.fst h
  have h2 : (a * (1 - |2 * s - 1|)) • unitVec 1 one_pos = 0 := congrArg Prod.snd h
  rw [h1, abs_zero, sub_zero, mul_one] at h2
  have h3 := norm_unitVec one_pos
  rw [(smul_eq_zero.1 h2).resolve_left ha, norm_zero] at h3
  exact zero_ne_one h3

theorem sideCurve_chronalCurveOn {a : ℝ} (ha : a ≠ 0) (ha' : |a| ≤ 1 / 2) :
    offOriginCausality.ChronalCurveOn ⊤ (fun s => ⟨sideCurve a s, sideCurve_mem ha s⟩) 0 1 := by
  have h : (minkowski 1).ChronalCurveOn offOrigin (sideCurve a) 0 1 := by
    refine minkowski_chronalCurveOn_iff.2 ⟨?_, fun s _ => sideCurve_mem ha s, fun s _ s' _ hss' => ?_⟩
    · unfold sideCurve; fun_prop
    · rw [minkowski_lt_top_iff]
      simp only [sideCurve]
      rw [← sub_smul, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs,
        show a * (1 - |2 * s' - 1|) - a * (1 - |2 * s - 1|) = a * (|2 * s - 1| - |2 * s' - 1|) by ring,
        abs_mul]
      have h1 := abs_abs_sub_abs_le_abs_sub (2 * s - 1) (2 * s' - 1)
      rw [show 2 * s - 1 - (2 * s' - 1) = -(2 * (s' - s)) by ring, abs_neg,
        abs_of_pos (by linarith : (0 : ℝ) < 2 * (s' - s))] at h1
      have h2 := mul_le_mul ha' h1 (abs_nonneg _) (by norm_num)
      linarith
  refine ⟨fun _ _ => trivial, fun t ht N _ htN => ?_⟩
  obtain ⟨l, u, hl, hu, hrel⟩ := h.rel t ht (imageOpens N) (imageOpens_le N) (val_mem_imageOpens.2 htN)
  exact ⟨l, u, hl, hu, hrel⟩

/-- **The two sides are not chronally homotopic**: the curves of a homotopy cross `{t = 0}` once each, off
the origin; those that cross it at `x ≤ 0` and those that cross it at `x ≥ 0` are two closed sets of
parameters, without common point, that cover `[0, 1]`. -/
theorem offOrigin_not_futureOneConnected : ¬ offOriginCausality.FutureOneConnected := by
  intro hF
  have ha : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hb : (-(1 / 2) : ℝ) ≠ 0 := by norm_num
  have hends : ∀ a b : ℝ, sideCurve a 0 = sideCurve b 0 ∧ sideCurve a 1 = sideCurve b 1 := fun a b => by
    constructor <;> simp only [sideCurve] <;> norm_num
  obtain ⟨Γ, hΓ⟩ := hF _ _ _ _ (sideCurve_chronalCurveOn ha (abs_of_pos (by norm_num)).le) rfl rfl
    (sideCurve_chronalCurveOn hb ((abs_neg _).trans (abs_of_pos (by norm_num))).le)
    (Subtype.ext (hends _ _).1) (Subtype.ext (hends _ _).2)
  have hsq : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  let g : ℝ × ℝ → Minkowski 1 := fun p => (Γ p.1 p.2 : Minkowski 1)
  have hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    continuous_subtype_val.comp_continuousOn hΓ.continuousOn
  have hg0 : ∀ p, g p ≠ 0 := fun p => (Γ p.1 p.2).2
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have mh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the time is strictly increasing along each curve
  have hmono : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, s < s' →
      (g (t, s)).1 < (g (t, s')).1 := fun t ht s hs s' hs' hss' => by
    have h1 : offOriginCausality.lt ⊤ (Γ t s) (Γ t s') :=
      (hΓ.chronalCurveOn t ht).lt_of_lt hs.1 hss' hs'.2
    have h2 : (minkowski 1).lt ⊤ (g (t, s)) (g (t, s')) := (minkowski 1).lt_mono le_top h1
    rw [minkowski_lt_top_iff] at h2
    linarith [norm_nonneg ((g (t, s')).2 - (g (t, s)).2)]
  let A : Set (Minkowski 1) := {z | z.1 = 0 ∧ z.2 0 ≤ 0}
  let B : Set (Minkowski 1) := {z | z.1 = 0 ∧ 0 ≤ z.2 0}
  have hx : Continuous fun z : Minkowski 1 => z.2 0 := by fun_prop
  have hA : IsClosed A := (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_le hx continuous_const)
  have hB : IsClosed B := (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_le continuous_const hx)
  have hproj : ∀ T : Set (Minkowski 1), IsClosed T →
      IsClosed (Prod.fst '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩ g ⁻¹' T)) := fun T hT =>
    ((hsq.of_isClosed_subset (hg.preimage_isClosed_of_isClosed hsq.isClosed hT)
      inter_subset_left).image continuous_fst).isClosed
  have hstart : ∀ t ∈ Icc (0 : ℝ) 1, (g (t, 0)).1 = -1 ∧ (g (t, 1)).1 = 1 := fun t ht => by
    have e0 : g (t, 0) = sideCurve (1 / 2) 0 := congrArg Subtype.val (hΓ.fix_zero t ht)
    have e1 : g (t, 1) = sideCurve (1 / 2) 1 := congrArg Subtype.val (hΓ.fix_one t ht)
    rw [e0, e1]; simp only [sideCurve]; norm_num
  have hcov : Icc (0 : ℝ) 1 ⊆ Prod.fst '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩ g ⁻¹' A) ∪
      Prod.fst '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩ g ⁻¹' B) := by
    intro t ht
    have hc : ContinuousOn (fun s => (g (t, s)).1) (Icc 0 1) := continuous_fst.comp_continuousOn
      (hg.comp (f := fun s : ℝ => (t, s)) (by fun_prop) fun s hs => ⟨ht, hs⟩)
    obtain ⟨s, hs, h0⟩ := intermediate_value_Icc zero_le_one hc
      (show (0 : ℝ) ∈ _ by rw [(hstart t ht).1, (hstart t ht).2]; constructor <;> norm_num)
    rcases le_total ((g (t, s)).2 0) 0 with h | h
    · exact Or.inl ⟨(t, s), ⟨⟨ht, hs⟩, h0, h⟩, rfl⟩
    · exact Or.inr ⟨(t, s), ⟨⟨ht, hs⟩, h0, h⟩, rfl⟩
  have hhalf : ∀ a : ℝ, (sideCurve a (1 / 2)).1 = 0 ∧ (sideCurve a (1 / 2)).2 0 = a := fun a => by
    constructor
    · simp [sideCurve]
    · simp [sideCurve, unitVec]
  have e0 : g (0, 1 / 2) = sideCurve (1 / 2) (1 / 2) := congrArg Subtype.val (hΓ.eqOn_zero mh)
  have e1 : g (1, 1 / 2) = sideCurve (-(1 / 2)) (1 / 2) := congrArg Subtype.val (hΓ.eqOn_one mh)
  obtain ⟨t, -, ⟨⟨t₁, s₁⟩, ⟨⟨ht₁, hs₁⟩, hA₁⟩, rfl⟩, ⟨⟨t₂, s₂⟩, ⟨⟨-, hs₂⟩, hB₂⟩, h12⟩⟩ :=
    isPreconnected_closed_iff.1 (isPreconnected_Icc : IsPreconnected (Icc (0 : ℝ) 1)) _ _
      (hproj A hA) (hproj B hB) hcov
      ⟨1, m1, (1, 1 / 2), ⟨⟨m1, mh⟩, by
        show g (1, 1 / 2) ∈ A
        rw [e1]; exact ⟨(hhalf _).1, by rw [(hhalf _).2]; norm_num⟩⟩, rfl⟩
      ⟨0, m0, (0, 1 / 2), ⟨⟨m0, mh⟩, by
        show g (0, 1 / 2) ∈ B
        rw [e0]; exact ⟨(hhalf _).1, by rw [(hhalf _).2]; norm_num⟩⟩, rfl⟩
  obtain rfl : t₂ = t₁ := h12
  obtain ⟨a1, a2⟩ := hA₁
  obtain ⟨b1, b2⟩ := hB₂
  obtain rfl : s₁ = s₂ := by
    rcases lt_trichotomy s₁ s₂ with h | h | h
    · have := hmono t₂ ht₁ s₁ hs₁ s₂ hs₂ h
      rw [a1, b1] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := hmono t₂ ht₁ s₂ hs₂ s₁ hs₁ h
      rw [a1, b1] at this; exact absurd this (lt_irrefl _)
  refine hg0 (t₂, s₁) (Prod.ext a1 ?_)
  ext i
  rw [Subsingleton.elim i 0]
  exact le_antisymm a2 b2

/-- **`ℝ^{1,1}` less a point has no null cut and is not future one-connected.** It is causal, strongly
causal in both forms, causally arc-connected, tarentin, causally open in every form, causally plain, with
push-up, a time function and chronal neighbours. -/
theorem offOrigin_separates_noNullCut :
    offOriginCausality.NoNullCut ∧ ¬ offOriginCausality.FutureOneConnected ∧
      T2Space offOrigin ∧ SecondCountableTopology offOrigin ∧
      (∀ W, offOriginCausality.AbsolutelyMinimalOn W) ∧ offOriginCausality.AbsolutelyMinimal ∧
      offOriginCausality.CausallyArcConnected ∧ offOriginCausality.IsCausal ∧
      offOriginCausality.StronglyCausal ∧ offOriginCausality.StronglyCausalOpen ∧
      offOriginCausality.LocallyStronglyCausal ∧ offOriginCausality.HasTimeFunction ∧
      offOriginCausality.CurvesExtend ∧ offOriginCausality.PushUp ∧ offOriginCausality.LocallyPushUp ∧
      offOriginCausality.CausallyOpen ∧ offOriginCausality.CausallyOpenFuture ∧
      offOriginCausality.LocallyCausallyOpen ∧ offOriginCausality.LocallyCausallyOpenFuture ∧
      offOriginCausality.CausallyPlain ∧ offOriginCausality.Tarentin ∧
      offOriginCausality.ChronalNeighbours ∧ offOriginCausality.HasChronalNeighbourEverywhere ∧
      offOriginCausality.StronglyTarentinFuture := by
  have hle : ∀ x y : offOrigin, offOriginCausality.le ⊤ x y → (minkowski 1).le ⊤ (x : Minkowski 1) y :=
    fun x y h => (minkowski 1).le_mono le_top h
  have hC : offOriginCausality.CausallyArcConnected :=
    Causality.CausallyArcConnectedOn.toSubtype (minkowski_causallyArcConnected.mono le_top)
  have hP : offOriginCausality.PushUp :=
    Causality.PushUpOn.toSubtype (Causality.pushUpOn_top.2 minkowski_pushUp |>.mono le_top)
  have hN : offOriginCausality.ChronalNeighbours :=
    Causality.ChronalNeighboursOn.toSubtype (staticCausality.chronalNeighbours.chronalNeighboursOn _)
  have hTF : offOriginCausality.HasTimeFunction := by
    obtain ⟨T, hT, h⟩ := staticCausality.hasTimeFunction (X := EuclideanSpace ℝ (Fin 1))
    exact ⟨fun x => T x, hT.comp continuous_subtype_val, fun x y hxy hne =>
      h _ _ (hle x y hxy) fun e => hne (Subtype.ext e)⟩
  have hSO : offOriginCausality.StronglyCausalOpen := by
    intro p N hN'
    obtain ⟨N', hN'', hsub⟩ := mem_nhds_subtype _ _ _ |>.1 hN'
    obtain ⟨V, hpV, hVN, hV⟩ := staticCausality.stronglyCausalOpen (p : Minkowski 1) N' hN''
    refine ⟨⟨Subtype.val ⁻¹' (V : Set (Minkowski 1)), V.isOpen.preimage continuous_subtype_val⟩, hpV,
      fun x hx => hsub (hVN hx), fun _ _ => trivial, fun a ha b hb z hz => ?_⟩
    obtain ⟨h1, h2⟩ := Causality.mem_diamond.1 hz
    exact hV.2 _ ha _ hb (Causality.mem_diamond.2 ⟨hle _ _ h1, hle _ _ h2⟩)
  have hO : offOriginCausality.CausallyOpen := by causal_ladder
  exact ⟨(minkowski_noNullCut 1).toSubtype offOrigin, offOrigin_not_futureOneConnected, inferInstance,
    inferInstance, offOriginCausality.absolutelyMinimalOn, by causal_ladder, hC, by causal_ladder,
    by causal_ladder, hSO, by causal_ladder, hTF, by causal_ladder, hP, by causal_ladder, hO,
    by causal_ladder, by causal_ladder, by causal_ladder, by causal_ladder, by causal_ladder, hN,
    by causal_ladder, by causal_ladder⟩

end Punctured

/-! ## 4. Wide causal cones with the chronology of Minkowski space: future one-connected, with a null cut -/

section Wide

variable {n : ℕ}

/-- The dilation `(t, x) ↦ (t, 2x)`. -/
noncomputable def dilation (n : ℕ) : Minkowski n ≃ₜ Minkowski n :=
  (Homeomorph.refl ℝ).prodCongr (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero)

theorem dilation_symm (p : Minkowski n) : (dilation n).symm p = (p.1, (2 : ℝ)⁻¹ • p.2) := rfl

/-- The causality of the cones `‖dx‖ ≤ 2 dt`. -/
noncomputable def wideCones (n : ℕ) : Causality (Minkowski n) := (minkowski n).transport (dilation n)

theorem isCausalIso_wideCones (n : ℕ) : IsCausalIso (minkowski n) (wideCones n) (dilation n) :=
  isCausalIso_transport _ _

/-- A causal curve of the wide cones, from the graph of a map `γ` such that `γ / 2` is 1-Lipschitz. -/
theorem wideCones_le {U : Opens (Minkowski n)} {p q : Minkowski n} (hpq : p.1 ≤ q.1)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h0 : γ p.1 = p.2) (h1 : γ q.1 = q.2)
    (hγ : LipOn 1 (fun τ => (2 : ℝ)⁻¹ • γ τ) p.1 q.1) (hU : ∀ τ ∈ Icc p.1 q.1, (τ, γ τ) ∈ U) :
    (wideCones n).le U p q :=
  ⟨hpq, fun τ => (2 : ℝ)⁻¹ • γ τ, congrArg ((2 : ℝ)⁻¹ • ·) h0, congrArg ((2 : ℝ)⁻¹ • ·) h1, hγ,
    fun τ hτ => (mem_opensCongr (dilation n).symm).2 (hU τ hτ)⟩

theorem minkowski_lt_wideCones_le (U : Opens (Minkowski n)) (x y : Minkowski n)
    (h : (minkowski n).lt U x y) : (wideCones n).le U x y := by
  obtain ⟨hpq, L, hL, γ, h0, h1, hγ⟩ := h
  refine wideCones_le hpq.le h0 h1 (fun τ hτ τ' hτ' => ?_) hγ.mem
  have h := hγ.lip τ hτ τ' hτ'
  rw [dist_smul₀, Real.norm_of_nonneg (by norm_num)]
  nlinarith [abs_nonneg (τ - τ')]

/-- **The causal cones `‖dx‖ ≤ 2 dt` with the chronological cones `‖dx‖ < dt`** on `ℝ × ℝⁿ`. -/
noncomputable def wideMinkowski (n : ℕ) : Causality (Minkowski n) :=
  (wideCones n).withChronology (minkowski n) minkowski_lt_wideCones_le

/-- **Future one-connectedness does not exclude null cuts**: `ℝ × ℝⁿ`, `n ≥ 1`, with the causal cones
`‖dx‖ ≤ 2 dt` and the chronological cones of Minkowski space. The chronology is that of Minkowski space,
so it is future one-connected; in the complement `W` of the wall `{t = 1, ‖x‖ ≤ 1}`, `(0, 0) ≤_W (2, 0)`
round the wall, `(0, 0) ≪ (2, 0)`, and not `≪_W`. It has every other node of the causality sort but
push-up, also locally, and causal plainness. -/
theorem wideMinkowski_separates_noNullCut (hn : 0 < n) :
    (wideMinkowski n).FutureOneConnected ∧ ¬ (wideMinkowski n).NoNullCut ∧
      T2Space (Minkowski n) ∧ SecondCountableTopology (Minkowski n) ∧
      (∀ W, (wideMinkowski n).AbsolutelyMinimalOn W) ∧ (wideMinkowski n).AbsolutelyMinimal ∧
      (wideMinkowski n).CausallyArcConnected ∧ (wideMinkowski n).IsCausal ∧
      (wideMinkowski n).CausallyCompact ∧ (wideMinkowski n).GloballyHyperbolic ∧
      (wideMinkowski n).StronglyCausal ∧ (wideMinkowski n).StronglyCausalOpen ∧
      (wideMinkowski n).LocallyStronglyCausal ∧ (wideMinkowski n).HasTimeFunction ∧
      (wideMinkowski n).CurvesExtend ∧ (wideMinkowski n).CausallyOpen ∧
      (wideMinkowski n).CausallyOpenFuture ∧ (wideMinkowski n).LocallyCausallyOpen ∧
      (wideMinkowski n).LocallyCausallyOpenFuture ∧ (wideMinkowski n).Tarentin ∧
      (wideMinkowski n).ChronalNeighbours ∧ (wideMinkowski n).HasChronalNeighbourEverywhere ∧
      (wideMinkowski n).StronglyTarentinFuture ∧
      ¬ (wideMinkowski n).PushUp ∧ ¬ (wideMinkowski n).LocallyPushUp ∧
      ¬ (wideMinkowski n).CausallyPlain := by
  have hiso := isCausalIso_wideCones n
  -- on `≤`: the wide cones
  have hG : (wideMinkowski n).GloballyHyperbolic :=
    (hiso.globallyHyperbolic_iff.1 minkowski_globallyHyperbolic : (wideCones n).GloballyHyperbolic)
  have hT : (wideMinkowski n).Tarentin :=
    (hiso.tarentin_iff.1 minkowski_tarentin : (wideCones n).Tarentin)
  have hO : (wideMinkowski n).CausallyOpen :=
    (hiso.causallyOpen_iff.1 staticCausality.causallyOpen : (wideCones n).CausallyOpen)
  have hSO : (wideMinkowski n).StronglyCausalOpen :=
    (hiso.stronglyCausalOpen_iff.1 staticCausality.stronglyCausalOpen : (wideCones n).StronglyCausalOpen)
  -- on `≪`: Minkowski space
  have hN : (wideMinkowski n).ChronalNeighbours :=
    (staticCausality.chronalNeighbours : (minkowski n).ChronalNeighbours)
  have hF : (wideMinkowski n).FutureOneConnected :=
    (Causality.futureOneConnectedOn_congr_lt (C := minkowski n) (D := wideMinkowski n) (W := ⊤)
      fun _ _ _ => Iff.rfl).1 minkowski_futureOneConnected
  have hC : (wideMinkowski n).CausallyArcConnected := Causality.withChronology_causallyArcConnected
    (hiso.causallyArcConnected_iff.1 minkowski_causallyArcConnected) minkowski_causallyArcConnected
  set v := unitVec n hn with hv
  have hv1 : ‖v‖ = 1 := norm_unitVec hn
  have hNP : ¬ (wideMinkowski n).PushUp := by
    intro h
    have h1 : (wideMinkowski n).le ⊤ (0, 0) (1, (2 : ℝ) • v) := by
      refine wideCones_le (γ := fun τ => (2 * τ) • v) zero_le_one (by simp) (by simp)
        (fun τ _ τ' _ => ?_) fun _ _ => trivial
      simp only []
      rw [dist_eq_norm, smul_smul, smul_smul, ← sub_smul, norm_smul, hv1, Real.norm_eq_abs, mul_one,
        one_mul, show (2 : ℝ)⁻¹ * (2 * τ) - 2⁻¹ * (2 * τ') = τ - τ' by ring]
    have h2 : (wideMinkowski n).lt ⊤ (1, (2 : ℝ) • v) (2, (2 : ℝ) • v) :=
      minkowski_lt_top_iff.2 (by simp only [sub_self, norm_zero]; norm_num)
    have h3 := minkowski_lt_top_iff.1 (((Causality.pushUp_iff.1 h) ⊤).2 h1 h2)
    simp only [sub_zero, norm_smul, hv1] at h3
    norm_num at h3
  have hNN : ¬ (wideMinkowski n).NoNullCut := by
    intro h
    let W : Opens (Minkowski n) := ⟨{p | p.1 = 1 ∧ ‖p.2‖ ≤ 1}ᶜ,
      ((isClosed_eq continuous_fst continuous_const).inter
        (isClosed_le continuous_snd.norm continuous_const)).isOpen_compl⟩
    have h1 : (wideMinkowski n).le W (0, 0) (2, 0) := by
      refine wideCones_le (γ := fun τ => (3 / 2 * (1 - |τ - 1|)) • v) zero_le_two (by simp)
        (by norm_num) (fun τ _ τ' _ => ?_) fun τ _ hτ => ?_
      · simp only []
        rw [dist_eq_norm, smul_smul, smul_smul, ← sub_smul, norm_smul, hv1, Real.norm_eq_abs, mul_one,
          one_mul, show (2 : ℝ)⁻¹ * (3 / 2 * (1 - |τ - 1|)) - 2⁻¹ * (3 / 2 * (1 - |τ' - 1|)) =
            3 / 4 * (|τ' - 1| - |τ - 1|) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
        have := abs_abs_sub_abs_le_abs_sub (τ' - 1) (τ - 1)
        rw [show τ' - 1 - (τ - 1) = -(τ - τ') by ring, abs_neg] at this
        linarith [abs_nonneg (τ - τ')]
      · obtain ⟨e, hle⟩ := hτ
        have e' : τ = 1 := e
        have hle' : ‖(3 / 2 * (1 - |τ - 1|)) • v‖ ≤ 1 := hle
        rw [e', sub_self, abs_zero, norm_smul, hv1] at hle'
        norm_num at hle'
    have h2 : (wideMinkowski n).lt ⊤ (0, 0) (2, 0) :=
      minkowski_lt_top_iff.2 (by simp)
    obtain ⟨-, L, hL, γ, h0, -, hγ⟩ := (h W h1 h2 : (minkowski n).lt W (0, 0) (2, 0))
    refine hγ.mem 1 ⟨zero_le_one, one_le_two⟩ ⟨rfl, ?_⟩
    have := hγ.lip 1 ⟨zero_le_one, one_le_two⟩ 0 ⟨le_rfl, zero_le_two⟩
    have h0' : γ 0 = 0 := h0
    rw [h0', dist_zero_right] at this
    norm_num at this
    exact this.trans hL.le
  have hTF : (wideMinkowski n).HasTimeFunction := by causal_ladder
  exact ⟨hF, hNN, inferInstance, inferInstance, (wideMinkowski n).absolutelyMinimalOn, by causal_ladder,
    hC, by causal_ladder, by causal_ladder, hG, by causal_ladder, hSO, by causal_ladder, hTF,
    by causal_ladder, hO, by causal_ladder, by causal_ladder, by causal_ladder, hT, hN,
    by causal_ladder, by causal_ladder, hNP, fun h => hNP (by causal_ladder),
    fun h => hNP (by causal_ladder)⟩

end Wide

end Causal
