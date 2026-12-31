import Causal.Determination
import Causal.Flat.CBG
import Causal.GalileoCurveForm
import Causal.GerochComplete.Attach
import Causal.InextensiblePiece
import Causal.Model.Complete
import Causal.Model.QuasilinearOneSided
import Causal.Model.StaticCauchy

/-!
# What an initial condition determines: examples

Target `T-abs-determination` (`programme/roadmap.toml`, DEC-385); layer 3: models are imported. **No label is marked**: no
label of `ETT.tex`. The examples are those of the lecture notes, `lectures/ett/15-determination.tex` and
`lectures/ett/18-two-causalities.tex`.

| the text | theorem |
|---|---|
| `ex:triangle`: `D⁺({0} × B(x₀, r)) = {t ≥ 0, d(x, x₀) + t ≤ r}` | `Causality.static_futureDomain_ball` |
| — at the speed `L`: `d(x, x₀) + L t ≤ r` | `Causality.speed_futureDomain_ball`, `speed_futureDomain_ball_normed`; `D⁻`: `speed_pastDomain_ball` |
| `ex:heat`: `D⁺({t = 0}) = {t = 0}` in Galileo's spacetime, `n ≥ 1` | `galileoCurve_futureDomain_slice` |
| `ex:slow`: a slow diamond | `slow_diamond_example` |
| `thm:determination`: its hypotheses hold together, and `v ≠ u` | `determination_example` |
| `thm:two` (2): its hypotheses hold together | `speedCausality_two_causalities` |

`speedCausality X L` is the static causality with `L`-Lipschitz graphs (`speedCausality_le_iff`), over any geodesic space. On a
normed space it is the library's `slopeCone` (`speedCausality_eq_slopeCone`).

## Hypothesis checklist

| the text | here |
|---|---|
| `ex:triangle`: `X` separable (Definition of a static spacetime) | ⚠ weakened: not used |
| — `X` complete, geodesic | ✓ carried; `⊇` alone needs nothing more (`static_subset_futureDomain_ball`) |
| — for all `x` and `ℓ ≥ 0` there is `y` with `d(x, y) = ℓ` and `d(x₀, y) = d(x₀, x) + ℓ` | ⚠ weakened: `d(x, y)` as large as one wants, and `d(x₀, y) = d(x₀, x) + d(x, y)`. True in a normed space which is not `0` (`exists_dist_eq_add`) |
| `ex:heat`: `n ≥ 1` | ✓ carried |
| `ex:slow`: `𝐌¹`, `0 < c < 1` | ⚠ weakened: `𝐌ᵈ`, `d ≥ 1`; `r > 0` is written |
| — « the solution is determined on `D` » | ⚠ the domains only: `D ⊆ D⁺(S) ∪ D⁻(S)` in Minkowski space, each event of `D` being in `D^±` of a closed ball of `S`; that the wave equation is determined by the past is quoted in the text |

## SCOPE (disclosed)

* The equation of `ex:slow`, `∂ₜ²u = c² ∂ₓ²u`, is not in Lean: only the domains are. The solution of Tychonoff quoted in `ex:heat` is
  `Causal.exists_tychonoff` (`Causal.Model.Dominating`).
* `determination_example` is about the equation « `u` does not depend on `t` » (`verticalEquation`), whose solutions are determined
  by the past for the static causality of any geodesic space (`verticalEquation_determinedByPast`).
* `Causal.Flat.CBG` is imported for the diamonds of Minkowski space (`mdiamond`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Metric Causality

universe u v

/-! ### The static causality of speed `L` -/

section Speed

variable (X : Type u) [MetricSpace X]

/-- The change of the unit of time `(t, x) ↦ (t / L, x)`. -/
noncomputable def speedScale (L : ℝ) (hL : 0 < L) : (ℝ × X) ≃ₜ (ℝ × X) :=
  (Homeomorph.mulLeft₀ L⁻¹ (inv_ne_zero hL.ne')).prodCongr (Homeomorph.refl X)

variable [GeodesicSpace X]

/-- **The static causality of speed `L`** on `ℝ × X`: `x ≤_U y` iff the graph of an `L`-Lipschitz map goes from `x` to `y`
in `U` (`speedCausality_le_iff`). It is the static causality after a change of the unit of time. -/
noncomputable def speedCausality (L : ℝ) (hL : 0 < L) : Causality (ℝ × X) :=
  (staticCausality X).transport (speedScale X L hL)

variable {X} {L : ℝ} {hL : 0 < L} {U : Opens (ℝ × X)} {p q : ℝ × X}

omit [GeodesicSpace X] in
theorem speedScale_apply : speedScale X L hL p = (L⁻¹ * p.1, p.2) := rfl

omit [GeodesicSpace X] in
theorem speedScale_symm_apply : (speedScale X L hL).symm p = (L * p.1, p.2) :=
  (speedScale X L hL).symm_apply_eq.2 (by rw [speedScale_apply, inv_mul_cancel_left₀ hL.ne'])

omit [GeodesicSpace X] in
/-- Graphs, before and after the change of the unit of time. -/
theorem speed_exists_iff {k : ℝ} : (∃ γ : ℝ → X, γ (L * p.1) = p.2 ∧ γ (L * q.1) = q.2 ∧
      StaticCurve k ((speedScale X L hL).symm.opensCongr U : Opens (ℝ × X)) γ (L * p.1) (L * q.1)) ↔
    ∃ γ : ℝ → X, γ p.1 = p.2 ∧ γ q.1 = q.2 ∧ StaticCurve (k * L) U γ p.1 q.1 := by
  have hmem : ∀ (t : ℝ) (x : X), (L * t, x) ∈ ((speedScale X L hL).symm.opensCongr U : Opens (ℝ × X)) ↔
      (t, x) ∈ U := fun t x => by
    rw [← mem_opensCongr (speedScale X L hL).symm (U := U), speedScale_symm_apply]
  constructor
  · rintro ⟨γ, h1, h2, h3⟩
    refine ⟨fun t => γ (L * t), h1, h2, ?_, fun t ht => (hmem _ _).1 (h3.mem (L * t)
      ⟨mul_le_mul_of_nonneg_left ht.1 hL.le, mul_le_mul_of_nonneg_left ht.2 hL.le⟩)⟩
    have h4 := LipOn.comp_affine (L := k) (γ := γ) (a := p.1) (b := q.1) (m := 0) hL (by simpa using h3.lip)
    simpa using h4
  · rintro ⟨γ, h1, h2, h3⟩
    have hd : ∀ t ∈ Icc (L * p.1) (L * q.1), L⁻¹ * t ∈ Icc p.1 q.1 := fun t ht =>
      ⟨(le_inv_mul_iff₀ hL).2 ht.1, (inv_mul_le_iff₀ hL).2 ht.2⟩
    refine ⟨fun t => γ (L⁻¹ * t), by simp [hL.ne', h1], by simp [hL.ne', h2], fun s hs t ht => ?_, fun t ht => ?_⟩
    · refine (h3.lip _ (hd s hs) _ (hd t ht)).trans_eq ?_
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hL)]
      field_simp
    · have := (hmem _ _).2 (h3.mem _ (hd t ht))
      rwa [mul_inv_cancel_left₀ hL.ne'] at this

/-- **The causal relation of speed `L`**: the graph of an `L`-Lipschitz map in `U`. -/
theorem speedCausality_le_iff : (speedCausality X L hL).le U p q ↔
    p.1 ≤ q.1 ∧ ∃ γ : ℝ → X, γ p.1 = p.2 ∧ γ q.1 = q.2 ∧ StaticCurve L U γ p.1 q.1 := by
  change staticLe ((speedScale X L hL).symm.opensCongr U : Opens (ℝ × X)) ((speedScale X L hL).symm p)
    ((speedScale X L hL).symm q) ↔ _
  rw [speedScale_symm_apply, speedScale_symm_apply]
  refine and_congr (mul_le_mul_iff_of_pos_left hL) ?_
  rw [speed_exists_iff, one_mul]

/-- **The chronological relation of speed `L`**: the graph of a `k`-Lipschitz map in `U`, for some `k < L`. -/
theorem speedCausality_lt_iff : (speedCausality X L hL).lt U p q ↔
    p.1 < q.1 ∧ ∃ k < L, ∃ γ : ℝ → X, γ p.1 = p.2 ∧ γ q.1 = q.2 ∧ StaticCurve k U γ p.1 q.1 := by
  change staticLt ((speedScale X L hL).symm.opensCongr U : Opens (ℝ × X)) ((speedScale X L hL).symm p)
    ((speedScale X L hL).symm q) ↔ _
  rw [speedScale_symm_apply, speedScale_symm_apply]
  refine and_congr (mul_lt_mul_iff_of_pos_left hL) ⟨?_, ?_⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k * L, by nlinarith, speed_exists_iff.1 h⟩
  · rintro ⟨k, hk, h⟩
    refine ⟨k / L, (div_lt_one hL).2 hk, speed_exists_iff.2 ?_⟩
    rwa [div_mul_cancel₀ _ hL.ne']

/-- **On the whole space**, `p ≤ q` iff `d(p.2, q.2) ≤ L (q.1 − p.1)`. -/
theorem speedCausality_le_top_iff : (speedCausality X L hL).le ⊤ p q ↔ dist p.2 q.2 ≤ L * (q.1 - p.1) := by
  change (staticCausality X).le ((speedScale X L hL).symm.opensCongr ⊤) ((speedScale X L hL).symm p)
    ((speedScale X L hL).symm q) ↔ _
  rw [opensCongr_top, staticCausality.le_top_iff, speedScale_symm_apply, speedScale_symm_apply, mul_sub]

variable (X) in
/-- The speed `1` is the static causality. -/
theorem speedCausality_one : speedCausality X 1 one_pos = staticCausality X :=
  Causality.ext (by funext U p q; exact propext speedCausality_le_iff)
    (by funext U p q; exact propext speedCausality_lt_iff)

/-- A smaller speed gives a slower causality. -/
theorem speedCausality_leNested {L' : ℝ} {hL' : 0 < L'} (h : L ≤ L') :
    (speedCausality X L hL).LeNested (speedCausality X L' hL') := fun U p q hpq => by
  obtain ⟨h1, γ, h2, h3, h4⟩ := speedCausality_le_iff.1 hpq
  exact speedCausality_le_iff.2 ⟨h1, γ, h2, h3, h4.mono h⟩

/-- **On a normed space it is the library's `slopeCone`**, which changes the unit of length in place of the unit of time. -/
theorem speedCausality_eq_slopeCone {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℝ} (hL : 0 < L) :
    speedCausality E L hL = slopeCone E L hL := by
  have key : ∀ (U : Opens (ℝ × E)) (p q : ℝ × E) (k : ℝ), (∃ γ : ℝ → E, γ p.1 = L⁻¹ • p.2 ∧ γ q.1 = L⁻¹ • q.2 ∧
        StaticCurve k ((slopeScale E L hL).symm.opensCongr U : Opens (ℝ × E)) γ p.1 q.1) ↔
      ∃ γ : ℝ → E, γ p.1 = p.2 ∧ γ q.1 = q.2 ∧ StaticCurve (k * L) U γ p.1 q.1 := by
    intro U p q k
    have hmem : ∀ (t : ℝ) (x : E), (t, L⁻¹ • x) ∈ ((slopeScale E L hL).symm.opensCongr U : Opens (ℝ × E)) ↔
        (t, x) ∈ U := fun t x => by
      rw [← mem_opensCongr (slopeScale E L hL).symm (U := U), slopeScale_symm_apply]
    constructor
    · rintro ⟨γ, h1, h2, h3⟩
      refine ⟨fun t => L • γ t, by simp [h1, hL.ne'], by simp [h2, hL.ne'], fun s hs t ht => ?_, fun t ht => ?_⟩
      · rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hL]
        nlinarith [h3.lip s hs t ht]
      · refine (hmem _ _).1 ?_
        rw [inv_smul_smul₀ hL.ne']
        exact h3.mem t ht
    · rintro ⟨γ, h1, h2, h3⟩
      refine ⟨fun t => L⁻¹ • γ t, by simp [h1], by simp [h2], fun s hs t ht => ?_, fun t ht =>
        (hmem _ _).2 (h3.mem t ht)⟩
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL), inv_mul_le_iff₀ hL]
      linarith [h3.lip s hs t ht]
  refine Causality.ext ?_ ?_
  · funext U p q
    refine propext (speedCausality_le_iff.trans (and_congr Iff.rfl ?_))
    have h := key U p q 1
    rw [one_mul] at h
    exact h.symm
  · funext U p q
    refine propext (speedCausality_lt_iff.trans (and_congr Iff.rfl ⟨?_, ?_⟩))
    · rintro ⟨k, hk, h⟩
      refine ⟨k / L, (div_lt_one hL).2 hk, (key U p q (k / L)).2 ?_⟩
      rwa [div_mul_cancel₀ _ hL.ne']
    · rintro ⟨k, hk, h⟩
      exact ⟨k * L, by nlinarith, (key U p q k).1 h⟩

variable (X hL) in
theorem isCausalIso_speedScale : IsCausalIso (staticCausality X) (speedCausality X L hL) (speedScale X L hL) :=
  isCausalIso_transport _ _

/-- Time reversal, as a homeomorphism. -/
def flipHomeo (X : Type u) [TopologicalSpace X] : (ℝ × X) ≃ₜ (ℝ × X) := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl X)

variable (X) in
/-- A static causality and the opposite one are isomorphic, by `t ↦ -t`. -/
theorem isCausalIso_flip : IsCausalIso (staticCausality X) (staticCausality X).dual (flipHomeo X) := by
  refine isCausalIso_iff.2 fun U x y => ?_
  have hU : flipT ⁻¹' (U : Set (ℝ × X)) = ((flipHomeo X).opensCongr U : Opens (ℝ × X)) := by
    rw [coe_opensCongr]
    ext z
    exact ⟨fun hz => ⟨flipT z, hz, Prod.ext (neg_neg _) rfl⟩, by rintro ⟨w, hw, rfl⟩; simpa [flipHomeo, flipT] using hw⟩
  constructor
  · have h := staticLe_flip_iff (U := (U : Set (ℝ × X))) (p := x) (q := y)
    rw [hU] at h; exact h.symm
  · have h := staticLt_flip_iff (U := (U : Set (ℝ × X))) (p := x) (q := y)
    rw [hU] at h; exact h.symm

end Speed

/-! ### `ex:triangle`: the domain of dependence of a ball -/

namespace Causality

section Triangle

variable {X : Type u} [MetricSpace X] [GeodesicSpace X]

/-- The points of `D⁺(S)` of the static causality are reached from `S` at the speed `1`; more precisely, over a complete
space, a curve which ends at a time `t ≥ 0` and is inextensible before its beginning has a point at the time `0`. -/
theorem static_exists_fst_eq_zero [CompleteSpace X] {I : Set ℝ} {c : ℝ → ℝ × X} {b : ℝ}
    (hc : (staticCausality X).PastInextensible ⊤ I c) (hb : IsGreatest I b) (ht : 0 ≤ (c b).1) :
    ∃ s ∈ I, (c s).1 = 0 := by
  by_contra hne
  push Not at hne
  have hle : ∀ s ∈ I, dist (c s).2 (c b).2 ≤ (c b).1 - (c s).1 := fun s hs =>
    staticCausality.le_top_iff.1 (hc.1.le_of_le hs hb.1 (hb.2 hs))
  have hpos : ∀ s ∈ I, 0 < (c s).1 := fun s hs => by
    by_contra h
    have hcont : ContinuousOn (fun t => (c t).1) (Icc s b) := continuous_fst.comp_continuousOn
      (CurveOn.continuousOn (staticCausality X).isRelFamily_le (hc.1.curve s hs b hb.1))
    obtain ⟨t, ht', ht0⟩ := intermediate_value_Icc (hb.2 hs) hcont ⟨not_lt.1 h, ht⟩
    exact hne t (hc.1.ordConnected.out hs hb.1 ht') ht0
  refine hc.2 (staticCausality.complete.1.pastExtensible_of_forall_le staticCausality.causallyArcConnected
    (fun p => (staticCausality.stronglyCausal.limitsAttach staticCausality.causallyArcConnected
      staticCausality.isClosed_setOf_le p).1) staticCausality.Jminus_ne_singleton hc.1
    (q := (-(c b).1, (c b).2)) fun s hs => staticCausality.le_top_iff.2 ?_)
  have h1 := hle s hs
  have h2 := hpos s hs
  rw [dist_comm]
  linarith

/-- The graph of a `1`-Lipschitz map over `]-∞, t]` is inextensible before its beginning. -/
theorem static_pastInextensible_graph {γ : ℝ → X} {t : ℝ} (hγ : ∀ a b, LipOn 1 γ a (min b t)) :
    (staticCausality X).PastInextensible ⊤ (Iic t) fun τ => (τ, γ τ) := by
  refine ⟨⟨⟨t, mem_Iic.2 le_rfl⟩, ordConnected_Iic, fun a _ b hb => staticCausality.causalCurveOn_graph
    ⟨by have := hγ a b; rwa [min_eq_left (mem_Iic.1 hb)] at this, fun _ _ => trivial⟩⟩, fun h => ?_⟩
  obtain ⟨x, -, hx⟩ := h.exists_first ⟨t, mem_Iic.2 le_rfl⟩
  obtain ⟨s, hs, hsle⟩ := hx ⊤ le_rfl trivial
  have h1 := staticCausality.le_top_iff.1 (hsle (min s (x.1 - 1)) (mem_Iic.2 ((min_le_left _ _).trans hs)) (min_le_left _ _))
  have h2 := min_le_right s (x.1 - 1)
  have h3 := dist_nonneg.trans h1
  simp only at h3
  linarith

/-- Over a complete space, `D⁺({0} × B)` contains the triangle above the closed ball `B`. -/
theorem static_subset_futureDomain_ball [CompleteSpace X] (x₀ : X) (r : ℝ) :
    {p : ℝ × X | 0 ≤ p.1 ∧ dist p.2 x₀ + p.1 ≤ r} ⊆
      (staticCausality X).futureDomain ⊤ ({0} ×ˢ closedBall x₀ r) := by
  rintro p ⟨ht, hr⟩
  refine ⟨trivial, fun I c b hc hb hcb => ?_⟩
  obtain ⟨s, hs, hs0⟩ := static_exists_fst_eq_zero hc hb (by rwa [hcb])
  have h1 := staticCausality.le_top_iff.1 (hc.1.le_of_le hs hb.1 (hb.2 hs))
  rw [hcb, hs0] at h1
  refine ⟨c s, ⟨s, hs, rfl⟩, hs0, mem_closedBall.2 ?_⟩
  linarith [dist_triangle (c s).2 p.2 x₀]

/-- **`ex:triangle`, at the speed `1`.** Let `X` be a complete geodesic space, and `x₀ ∈ X` such that each `x` is on
shortest paths from `x₀` as long as one wants: for every `R` there is `y` with `d(x, y) ≥ R` and
`d(x₀, y) = d(x₀, x) + d(x, y)`. Then the domain of dependence of the closed ball of centre `x₀` and radius `r`, at the time
`0`, is `{t ≥ 0, d(x, x₀) + t ≤ r}`. -/
theorem static_futureDomain_ball [CompleteSpace X] (x₀ : X) (r : ℝ)
    (hray : ∀ (x : X) (R : ℝ), ∃ y, R ≤ dist x y ∧ dist x₀ y = dist x₀ x + dist x y) :
    (staticCausality X).futureDomain ⊤ ({0} ×ˢ closedBall x₀ r) = {p | 0 ≤ p.1 ∧ dist p.2 x₀ + p.1 ≤ r} := by
  refine Subset.antisymm ?_ (static_subset_futureDomain_ball x₀ r)
  rintro ⟨t, x⟩ ⟨-, hp⟩
  -- a curve which ends at `(t, x)` and is at `γ 0` at the time `0`
  have key : ∀ γ : ℝ → X, (∀ a b, LipOn 1 γ a (min b t)) → γ t = x → 0 ≤ t ∧ dist (γ 0) x₀ ≤ r := fun γ hγ hγt => by
    obtain ⟨_, ⟨s, hs, rfl⟩, hs0, hsr⟩ := hp (Iic t) _ t (static_pastInextensible_graph hγ) isGreatest_Iic
      (Prod.ext rfl hγt)
    have hs0 : s = 0 := hs0
    subst hs0
    exact ⟨hs, hsr⟩
  have ht : 0 ≤ t := (key (fun _ => x) (fun a b s _ s' _ => by simp) rfl).1
  refine ⟨ht, ?_⟩
  obtain ⟨y, hy, hxy⟩ := hray x t
  obtain ⟨g, hg0, hg1, hg⟩ := GeodesicSpace.exists_geodesic x y
  set D := dist x y with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have hdiv : ∀ m : ℝ, 0 ≤ m → m ≤ t → m / D ∈ Icc (0 : ℝ) 1 := fun m h0 h1 =>
    ⟨div_nonneg h0 hD0, div_le_one_of_le₀ (h1.trans hy) hD0⟩
  have hlip : ∀ a b, LipOn 1 (fun τ => g (min (t - τ) t / D)) a (min b t) := fun a b s hs s' hs' => by
    have h1 : 0 ≤ min (t - s) t := le_min (by linarith [hs.2.trans (min_le_right b t)]) ht
    have h2 : 0 ≤ min (t - s') t := le_min (by linarith [hs'.2.trans (min_le_right b t)]) ht
    rw [hg _ (hdiv _ h1 (min_le_right _ _)) _ (hdiv _ h2 (min_le_right _ _)), ← sub_div, abs_div, abs_of_nonneg hD0, one_mul]
    have h3 : |min (t - s) t - min (t - s') t| ≤ |s - s'| := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (le_of_eq ?_) (by simp))
      rw [show t - s - (t - s') = -(s - s') by ring, abs_neg]
    rcases hD0.eq_or_lt with h | h
    · rw [← h]; simp
    · rwa [div_mul_cancel₀ _ h.ne']
  have h4 := (key _ hlip (by simp [ht, hg0])).2
  simp only [sub_zero, min_self] at h4
  have h5 : dist (g (t / D)) y ≤ D - t := by
    rw [← hg1, hg _ (hdiv t ht le_rfl) 1 ⟨zero_le_one, le_rfl⟩, ← abs_of_nonneg hD0, ← abs_mul, abs_of_nonneg hD0]
    rcases hD0.eq_or_lt with h | h
    · rw [← h]; simp; linarith
    · rw [sub_mul, div_mul_cancel₀ _ h.ne', one_mul, abs_sub_comm, abs_of_nonneg (by linarith)]
  have h6 := dist_triangle x₀ (g (t / D)) y
  rw [hxy, dist_comm x₀ (g _), dist_comm x₀ x] at h6
  show dist x x₀ + t ≤ r
  linarith

omit [GeodesicSpace X] in
/-- The image of the initial ball by the change of the unit of time. -/
theorem speedScale_image_ball {L : ℝ} {hL : 0 < L} (x₀ : X) (r : ℝ) :
    speedScale X L hL '' ({0} ×ˢ closedBall x₀ r) = {0} ×ˢ closedBall x₀ r := by
  ext p
  constructor
  · rintro ⟨q, ⟨h0, h1⟩, rfl⟩
    have h0 : q.1 = 0 := h0
    exact ⟨by simp [speedScale_apply, h0], h1⟩
  · rintro ⟨h0, h1⟩
    have h0 : p.1 = 0 := h0
    exact ⟨p, ⟨h0, h1⟩, Prod.ext (by simp [speedScale_apply, h0]) rfl⟩

omit [GeodesicSpace X] in
theorem speedScale_image_triangle {L : ℝ} {hL : 0 < L} (x₀ : X) (r : ℝ) :
    speedScale X L hL '' {p | 0 ≤ p.1 ∧ dist p.2 x₀ + p.1 ≤ r} = {p | 0 ≤ p.1 ∧ dist p.2 x₀ + L * p.1 ≤ r} := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext p
  simp only [mem_preimage, speedScale_symm_apply, mem_setOf_eq, mul_nonneg_iff_of_pos_left hL]

/-- **`ex:triangle`, at the speed `L`**: `D⁺(S) = {t ≥ 0, d(x, x₀) + L t ≤ r}`. -/
theorem speed_futureDomain_ball [CompleteSpace X] {L : ℝ} (hL : 0 < L) (x₀ : X) (r : ℝ)
    (hray : ∀ (x : X) (R : ℝ), ∃ y, R ≤ dist x y ∧ dist x₀ y = dist x₀ x + dist x y) :
    (speedCausality X L hL).futureDomain ⊤ ({0} ×ˢ closedBall x₀ r) =
      {p | 0 ≤ p.1 ∧ dist p.2 x₀ + L * p.1 ≤ r} := by
  rw [← speedScale_image_ball (hL := hL), (isCausalIso_speedScale X hL).futureDomain_top_image,
    static_futureDomain_ball x₀ r hray, speedScale_image_triangle]

theorem speed_subset_futureDomain_ball [CompleteSpace X] {L : ℝ} (hL : 0 < L) (x₀ : X) (r : ℝ) :
    {p : ℝ × X | 0 ≤ p.1 ∧ dist p.2 x₀ + L * p.1 ≤ r} ⊆
      (speedCausality X L hL).futureDomain ⊤ ({0} ×ˢ closedBall x₀ r) := by
  rw [← speedScale_image_ball (hL := hL), (isCausalIso_speedScale X hL).futureDomain_top_image,
    ← speedScale_image_triangle (hL := hL)]
  exact image_mono (static_subset_futureDomain_ball x₀ r)

/-- The past domain, from the future one, by `t ↦ -t`. -/
theorem speed_pastDomain_ball_eq {L : ℝ} (hL : 0 < L) (x₀ : X) (r : ℝ) :
    (speedCausality X L hL).pastDomain ⊤ ({0} ×ˢ closedBall x₀ r) =
      flipHomeo X ⁻¹' (speedCausality X L hL).futureDomain ⊤ ({0} ×ˢ closedBall x₀ r) := by
  have h : IsCausalIso (speedCausality X L hL) (speedCausality X L hL).dual (flipHomeo X) := by
    have h1 := ((isCausalIso_speedScale X hL).symm.trans (isCausalIso_flip X)).trans (isCausalIso_speedScale X hL).dual
    have h2 : ((speedScale X L hL).symm.trans (flipHomeo X)).trans (speedScale X L hL) = flipHomeo X := by
      ext p
      · show L⁻¹ * -((speedScale X L hL).symm p).1 = -p.1
        rw [speedScale_symm_apply, ← mul_neg, inv_mul_cancel_left₀ hL.ne']
      · show ((speedScale X L hL).symm p).2 = p.2
        rw [speedScale_symm_apply]
    rwa [h2] at h1
  have hS : flipHomeo X '' ({0} ×ˢ closedBall x₀ r) = {0} ×ˢ closedBall x₀ r := by
    ext p
    constructor
    · rintro ⟨q, ⟨h0, h1⟩, rfl⟩
      have h0 : q.1 = 0 := h0
      exact ⟨show -q.1 = 0 by rw [h0, neg_zero], h1⟩
    · rintro ⟨h0, h1⟩
      have h0 : p.1 = 0 := h0
      exact ⟨p, ⟨h0, h1⟩, Prod.ext (show -p.1 = p.1 by rw [h0, neg_zero]) rfl⟩
  have h3 := h.futureDomain_top_image (S := {0} ×ˢ closedBall x₀ r)
  rw [hS] at h3
  show (speedCausality X L hL).dual.futureDomain ⊤ _ = _
  rw [h3]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_preimage, show flipHomeo X (flipHomeo X q) = q from Prod.ext (neg_neg q.1) rfl]
    exact hq
  · intro hp
    exact ⟨flipHomeo X p, hp, Prod.ext (neg_neg p.1) rfl⟩

/-- **`ex:triangle`, towards the past**: `D⁻(S) = {t ≤ 0, d(x, x₀) - L t ≤ r}`. -/
theorem speed_pastDomain_ball [CompleteSpace X] {L : ℝ} (hL : 0 < L) (x₀ : X) (r : ℝ)
    (hray : ∀ (x : X) (R : ℝ), ∃ y, R ≤ dist x y ∧ dist x₀ y = dist x₀ x + dist x y) :
    (speedCausality X L hL).pastDomain ⊤ ({0} ×ˢ closedBall x₀ r) =
      {p | p.1 ≤ 0 ∧ dist p.2 x₀ - L * p.1 ≤ r} := by
  rw [speed_pastDomain_ball_eq, speed_futureDomain_ball hL x₀ r hray]
  ext p
  show 0 ≤ -p.1 ∧ dist p.2 x₀ + L * -p.1 ≤ r ↔ _
  rw [mul_neg, ← sub_eq_add_neg, neg_nonneg]; rfl

/-- **In a normed space which is not `0`, each point is on shortest paths from `x₀` as long as one wants.** -/
theorem exists_dist_eq_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] (x₀ x : E) (R : ℝ) :
    ∃ y, R ≤ dist x y ∧ dist x₀ y = dist x₀ x + dist x y := by
  rcases eq_or_ne x x₀ with rfl | hne
  · obtain ⟨v, hv⟩ := exists_norm_eq E (abs_nonneg R)
    exact ⟨x + v, by rw [dist_self_add_right, hv]; exact le_abs_self R, by rw [dist_self, zero_add]⟩
  · have hn : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    set k := |R| / ‖x - x₀‖ with hk
    have hk0 : 0 ≤ k := by positivity
    have h1 : dist x (x + k • (x - x₀)) = |R| := by
      rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk0, hk, div_mul_cancel₀ _ hn.ne']
    refine ⟨x + k • (x - x₀), h1 ▸ le_abs_self R, ?_⟩
    rw [dist_self_add_right, dist_comm x₀ x, dist_eq_norm x x₀, dist_comm x₀, dist_eq_norm,
      show x + k • (x - x₀) - x₀ = (1 + k) • (x - x₀) by rw [add_smul, one_smul]; abel, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hk0, abs_of_nonneg (by linarith)]
    ring

/-- **`ex:triangle` in a normed space**, `ℝⁿ` with `n ≥ 1` or a Hilbert space which is not `0`. -/
theorem speed_futureDomain_ball_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [CompleteSpace E] {L : ℝ} (hL : 0 < L) (x₀ : E) (r : ℝ) :
    (speedCausality E L hL).futureDomain ⊤ ({0} ×ˢ closedBall x₀ r) =
      {p | 0 ≤ p.1 ∧ dist p.2 x₀ + L * p.1 ≤ r} :=
  speed_futureDomain_ball hL x₀ r (exists_dist_eq_add x₀)

end Triangle

end Causality

/-! ### `ex:heat`: Galileo's spacetime -/

/-- **`ex:heat`: in Galileo's spacetime `ℝ × ℝⁿ`, `n ≥ 1`, `D⁺({t = 0}) = {t = 0}`.** A curve from `p`, towards the past, goes
to infinity in space before it reaches the time `0`. -/
theorem galileoCurve_futureDomain_slice {n : ℕ} (hn : 1 ≤ n) :
    (galileoCurve n).futureDomain ⊤ {p | p.1 = 0} = {p | p.1 = 0} := by
  refine Subset.antisymm ?_ (subset_futureDomain fun _ _ => trivial)
  rintro ⟨t, x⟩ ⟨-, hp⟩
  show t = 0
  by_contra ht0
  rcases lt_or_gt_of_ne ht0 with ht | ht
  · -- a vertical line below the time `0`
    have hc : (galileoCurve n).PastInextensible ⊤ (Iic t) fun τ => (τ, x) := by
      refine ⟨⟨⟨t, mem_Iic.2 le_rfl⟩, ordConnected_Iic, fun a _ b _ => ChronalCurveOn.causalCurveOn
        (galileoCurve_chronalCurveOn_iff.2 ⟨by fun_prop, fun _ _ => trivial, fun s _ s' _ h => h⟩)⟩, fun h => ?_⟩
      obtain ⟨y, -, hy⟩ := h.exists_first ⟨t, mem_Iic.2 le_rfl⟩
      obtain ⟨s, hs, hsle⟩ := hy ⊤ le_rfl trivial
      have h1 := galileoCurve_le_fst (hsle (min s (y.1 - 1)) (mem_Iic.2 ((min_le_left _ _).trans hs)) (min_le_left _ _))
      have h2 := min_le_right s (y.1 - 1)
      simp only at h1
      linarith
    obtain ⟨_, ⟨s, hs, rfl⟩, hs0⟩ := hp _ _ t hc isGreatest_Iic rfl
    have hs0 : s = 0 := hs0
    have hs : s ≤ t := hs
    linarith
  · -- a curve which goes to infinity at the time `t / 2`
    set f : ℝ → ℝ := fun τ => 1 / (τ - t / 2) - 2 / t with hf
    let i : Fin n := ⟨0, hn⟩
    set c : ℝ → ℝ × (Fin n → ℝ) := fun τ => (τ, x + fun _ => f τ) with hcdef
    have hI : t ∈ Ioc (t / 2) t := ⟨by linarith, le_rfl⟩
    have hct : c t = (t, x) := by
      refine Prod.ext rfl (funext fun j => ?_)
      show x j + (1 / (t - t / 2) - 2 / t) = x j
      rw [show t - t / 2 = t / 2 by ring, one_div_div, sub_self, add_zero]
    have hc : (galileoCurve n).PastInextensible ⊤ (Ioc (t / 2) t) c := by
      refine ⟨⟨⟨t, hI⟩, ordConnected_Ioc, fun a ha b _ => ChronalCurveOn.causalCurveOn
        (galileoCurve_chronalCurveOn_iff.2 ⟨?_, fun _ _ => trivial, fun s _ s' _ h => h⟩)⟩, fun h => ?_⟩
      · have h1 : ContinuousOn f (Icc a b) := (ContinuousOn.div continuousOn_const (by fun_prop) fun s hs => by
          have := ha.1.trans_le hs.1; exact (sub_pos.2 this).ne').sub continuousOn_const
        exact continuousOn_id.prodMk (continuousOn_const.add (continuousOn_pi.2 fun _ => h1))
      · obtain ⟨y, -, hy⟩ := h.exists_first ⟨t, hI⟩
        obtain ⟨s, hs, hsle⟩ := hy ⟨{q | q.2 i < y.2 i + 1}, isOpen_lt (by fun_prop) continuous_const⟩ le_top
          (show y.2 i < y.2 i + 1 by linarith)
        set K := |y.2 i + 1 - x i + 2 / t| + 1 with hK
        have hK0 : 0 < K := by positivity
        have h1 : t / 2 < min s (t / 2 + 1 / K) := lt_min hs.1 (by have := one_div_pos.2 hK0; linarith)
        have h2 : x i + (1 / (min s (t / 2 + 1 / K) - t / 2) - 2 / t) < y.2 i + 1 :=
          (galileoCurve n).le_mem_right (hsle _ ⟨h1, (min_le_left _ _).trans hs.2⟩ (min_le_left _ _))
        have h3 : K ≤ 1 / (min s (t / 2 + 1 / K) - t / 2) := by
          rw [le_one_div hK0 (sub_pos.2 h1)]
          linarith [min_le_right s (t / 2 + 1 / K)]
        have h4 := le_abs_self (y.2 i + 1 - x i + 2 / t)
        linarith
    obtain ⟨_, ⟨s, hs, rfl⟩, hs0⟩ := hp _ _ t hc ⟨hI, fun s hs => hs.2⟩ hct
    have hs0 : s = 0 := hs0
    have := hs.1
    linarith

/-! ### `ex:slow`: a slow diamond -/

section Slow

variable {d : ℕ}

/-- The diamond `{‖x‖ + c |t| < r}`. -/
def slowDiamond (d : ℕ) (c r : ℝ) : Opens (Minkowski d) :=
  ⟨{p | ‖p.2‖ + c * |p.1| < r}, isOpen_lt (by fun_prop) continuous_const⟩

theorem mem_slowDiamond {c r : ℝ} {p : Minkowski d} : p ∈ slowDiamond d c r ↔ ‖p.2‖ + c * |p.1| < r := Iff.rfl

/-- **`ex:slow`.** Let `0 < c < 1`, `r > 0` and `d ≥ 1`; let `D = {‖x‖ + c|t| < r}` in Minkowski space of dimension `1 + d`, and
`S = {0} × {‖x‖ < r}`. For the causality of speed `c`, `D` is globally hyperbolic with the Cauchy surface `S`, and it is
contained in `D⁺(S) ∪ D⁻(S)`. For the light, `D` is not globally hyperbolic, and `S` is not a Cauchy surface of `D`. -/
theorem slow_diamond_example (hd : 1 ≤ d) {c r : ℝ} (hc : 0 < c) (hc1 : c < 1) (hr : 0 < r) :
    ((speedCausality (EuclideanSpace ℝ (Fin d)) c hc).GloballyHyperbolicOn (slowDiamond d c r) ∧
      (speedCausality (EuclideanSpace ℝ (Fin d)) c hc).IsCauchySurfaceOn (slowDiamond d c r) ({0} ×ˢ ball 0 r) ∧
      (slowDiamond d c r : Set (Minkowski d)) ⊆
        (speedCausality (EuclideanSpace ℝ (Fin d)) c hc).futureDomain ⊤ ({0} ×ˢ ball 0 r) ∪
          (speedCausality (EuclideanSpace ℝ (Fin d)) c hc).pastDomain ⊤ ({0} ×ˢ ball 0 r)) ∧
    ¬ (minkowski d).GloballyHyperbolicOn (slowDiamond d c r) ∧
    ¬ (minkowski d).IsCauchySurfaceOn (slowDiamond d c r) ({0} ×ˢ ball 0 r) := by
  have hiso := isCausalIso_speedScale (EuclideanSpace ℝ (Fin d)) hc
  have hD : (speedScale (EuclideanSpace ℝ (Fin d)) c hc).opensCongr (CBG.mdiamond (0, 0) r) = slowDiamond d c r := by
    refine SetLike.coe_injective ?_
    rw [coe_opensCongr, Homeomorph.image_eq_preimage_symm]
    ext p
    rw [mem_preimage, speedScale_symm_apply, SetLike.mem_coe, SetLike.mem_coe, CBG.mem_mdiamond, mem_slowDiamond]
    simp only [sub_zero, zero_sub, sub_neg_eq_add, zero_add]
    have : c * |p.1| = |c * p.1| := by rw [abs_mul, abs_of_pos hc]
    rw [this]
    constructor
    · rintro ⟨h1, h2⟩
      rcases abs_cases (c * p.1) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
    · intro h
      have h1 := le_abs_self (c * p.1)
      have h2 := neg_abs_le (c * p.1)
      constructor <;> linarith
  -- a time `b` at which `D` is still on the axis, and the light has gone farther than `r`
  obtain ⟨b, hrb, hbc⟩ := exists_between (show r < r / c from (lt_div_iff₀ hc).2 (by nlinarith))
  have hb0 : 0 < b := hr.trans hrb
  have hcb : c * b < r := by rw [mul_comm]; exact (lt_div_iff₀ hc).1 hbc
  have hmix : ∀ k s : ℝ, 0 ≤ k → k ≤ 1 → s < r → k * s + (1 - k) * (c * b) < r := fun k s h0 h1 hs => by
    have h2 := mul_le_mul_of_nonneg_left (le_max_left s (c * b)) h0
    have h3 := mul_le_mul_of_nonneg_left (le_max_right s (c * b)) (sub_nonneg.2 h1)
    have h4 := max_lt hs hcb
    linarith
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 := exists_norm_eq _ zero_le_one
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [← hD]
    exact hiso.globallyHyperbolicOn_iff.1 CBG.mdiamond_globallyHyperbolicOn
  · have h1 := hiso.isCauchySurfaceOn_image (CBG.isCauchySurfaceOn_mdiamond 0 0 r)
    rw [hD] at h1
    refine h1.of_inter_eq (Set.ext fun p => and_congr_left fun hp => ?_)
    have hp := mem_slowDiamond.1 hp
    constructor
    · rintro ⟨h0, -⟩
      have h0 : p.1 = 0 := h0
      exact ⟨p, h0, Prod.ext (by simp [speedScale_apply, h0]) rfl⟩
    · rintro ⟨q, h0, rfl⟩
      have h0 : q.1 = 0 := h0
      have h2 : (speedScale (EuclideanSpace ℝ (Fin d)) c hc q).1 = 0 := by simp [speedScale_apply, h0]
      refine ⟨h2, ?_⟩
      rw [h2] at hp
      simpa using hp
  · intro p hp
    have hp := mem_slowDiamond.1 hp
    have hsub : ({0} ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖p.2‖ + c * |p.1|) : Set (Minkowski d)) ⊆ {0} ×ˢ ball 0 r :=
      prod_mono Subset.rfl (closedBall_subset_ball hp)
    rcases le_total 0 p.1 with h | h
    · refine Or.inl (futureDomain_mono hsub (speed_subset_futureDomain_ball hc _ _ ⟨h, ?_⟩))
      rw [dist_zero_right, abs_of_nonneg h]
    · refine Or.inr (futureDomain_mono (C := (speedCausality _ c hc).dual) hsub ?_)
      have h1 := speed_pastDomain_ball_eq hc (0 : EuclideanSpace ℝ (Fin d)) (‖p.2‖ + c * |p.1|)
      refine h1.symm.subset (speed_subset_futureDomain_ball hc _ _ ⟨neg_nonneg.2 h, ?_⟩)
      show dist p.2 0 + c * -p.1 ≤ _
      rw [dist_zero_right, abs_of_nonpos h]
  · -- the diamond between `(-b, 0)` and `(b, 0)`, `r < b`, has points as close as one wants to `(0, r v)`, outside `D`
    intro hG
    have hK := (hG.2 (-b, 0) (b, 0)).isClosed
    have hlim : Tendsto (fun s : ℝ => ((0, s • v) : Minkowski d)) (𝓝[<] r) (𝓝 (0, r • v)) :=
      ((by fun_prop : Continuous fun s : ℝ => ((0, s • v) : Minkowski d)).tendsto r).mono_left nhdsWithin_le_nhds
    have hmem : (0, r • v) ∈ (minkowski d).diamond (slowDiamond d c r) (-b, 0) (b, 0) := by
      refine hK.mem_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hr] with s hs
      refine mem_diamond.2 ⟨⟨by simp only; linarith, fun τ => ((τ + b) / b * s) • v, by simp, by simp [hb0.ne'], ?_, ?_⟩,
        ⟨by simp only; linarith, fun τ => ((b - τ) / b * s) • v, by simp [hb0.ne'], by simp, ?_, ?_⟩⟩
      · intro τ _ τ' _
        rw [dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs, one_mul,
          show (τ + b) / b * s - (τ' + b) / b * s = (s / b) * (τ - τ') by field_simp; ring, abs_mul,
          abs_of_pos (div_pos hs.1 hb0)]
        exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hb0).2 (by linarith [hs.2]))
      · intro τ hτ
        obtain ⟨h1, h2⟩ : -b ≤ τ ∧ τ ≤ 0 := hτ
        rw [SetLike.mem_coe, mem_slowDiamond]
        have h3 : 0 ≤ (τ + b) / b := div_nonneg (by linarith) hb0.le
        rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h3 hs.1.le), abs_of_nonpos h2]
        have h4 : (τ + b) / b * s + c * -τ = (τ + b) / b * s + (1 - (τ + b) / b) * (c * b) := by field_simp; ring
        have h5 : (τ + b) / b ≤ 1 := (div_le_one hb0).2 (by linarith)
        rw [h4]
        exact hmix _ s h3 h5 hs.2
      · intro τ _ τ' _
        rw [dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs, one_mul,
          show (b - τ) / b * s - (b - τ') / b * s = (s / b) * (τ' - τ) by field_simp; ring, abs_mul,
          abs_of_pos (div_pos hs.1 hb0), abs_sub_comm]
        exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hb0).2 (by linarith [hs.2]))
      · intro τ hτ
        obtain ⟨h1, h2⟩ : 0 ≤ τ ∧ τ ≤ b := hτ
        rw [SetLike.mem_coe, mem_slowDiamond]
        have h3 : 0 ≤ (b - τ) / b := div_nonneg (by linarith) hb0.le
        rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h3 hs.1.le), abs_of_nonneg h1]
        have h4 : (b - τ) / b * s + c * τ = (b - τ) / b * s + (1 - (b - τ) / b) * (c * b) := by field_simp; ring
        have h5 : (b - τ) / b ≤ 1 := (div_le_one hb0).2 (by linarith)
        rw [h4]
        exact hmix _ s h3 h5 hs.2
    have h1 := mem_slowDiamond.1 ((minkowski d).le_mem_left (mem_diamond.1 hmem).2)
    simp only [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hr, abs_zero, mul_zero, add_zero] at h1
    exact lt_irrefl r h1
  · -- the light ray which arrives at `(b, 0)` is outside `D` at the time `0`
    intro hS
    obtain ⟨s, hs, hs0, -⟩ := hS.exists_mem_connectedComponentIn (ℓ := fun τ : ℝ => ((τ, (b - τ) • v) : Minkowski d))
      (by fun_prop) (T := Prod.fst) continuous_fst (fun _ => rfl) (fun a a' _ h => staticCausality.causalCurveOn_graph
        ⟨fun τ _ τ' _ => by
          rw [dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs, one_mul,
            show b - τ - (b - τ') = τ' - τ by ring, abs_sub_comm], h⟩) (t := b)
      (by rw [mem_slowDiamond]; simp only [sub_self, zero_smul, norm_zero, abs_of_pos hb0, zero_add]; exact hcb)
    have hs0 : s = 0 := hs0
    have h1 : ((s, (b - s) • v) : Minkowski d) ∈ slowDiamond d c r := 
      connectedComponentIn_subset ((fun τ : ℝ => ((τ, (b - τ) • v) : Minkowski d)) ⁻¹' slowDiamond d c r) b hs
    rw [hs0, mem_slowDiamond] at h1
    simp only [sub_zero, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hb0, abs_zero, mul_zero, add_zero] at h1
    linarith

end Slow

/-! ### `thm:two`: the hypotheses hold together -/

/-- **An instance of the theorem on two causalities**: the static causality of speed `c ≤ 1` over a proper geodesic space,
slower than the static one. All the hypotheses are checked; the conclusion is that it is globally hyperbolic, with the
Cauchy surface `{t = 0}`. -/
theorem speedCausality_two_causalities {X : Type u} [MetricSpace X] [GeodesicSpace X] [ProperSpace X] {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) :
    ((speedCausality X c hc).LeNested (staticCausality X) ∧ (speedCausality X c hc).CausallyArcConnected ∧
      (speedCausality X c hc).NoCausalEndpoint ∧ (speedCausality X c hc).SmallClosedLe ∧
      (staticCausality X).IsCausal ∧ (speedCausality X c hc).Tarentin ∧
      (staticCausality X).IsCauchySurface {p | p.1 = 0}) ∧
    (speedCausality X c hc).IsCauchySurface {p | p.1 = 0} ∧ (speedCausality X c hc).GloballyHyperbolic := by
  have hiso := isCausalIso_speedScale X hc
  have h1 : (speedCausality X c hc).LeNested (staticCausality X) := by
    rw [← speedCausality_one X]; exact speedCausality_leNested hc1
  have h2 := hiso.causallyArcConnected_iff.1 staticCausality.causallyArcConnected
  have h3 := hiso.noCausalEndpoint_iff.1 staticCausality.noCausalEndpoint
  have h4 : (speedCausality X c hc).SmallClosedLe := by
    refine smallClosedLe_of_isClosed_le h2 ?_ (hiso.stronglyCausalOpen_iff.1 staticCausality.stronglyCausalOpen)
    simp only [speedCausality_le_top_iff]
    exact isClosed_le (by fun_prop) (by fun_prop)
  have h5 : (staticCausality X).IsCauchySurface {p | p.1 = 0} := staticCausality.isCauchySurface_slice 0
  have h6 := hiso.tarentin_iff.1 staticCausality.tarentin
  haveI : SecondCountableTopology X := inferInstance
  exact ⟨⟨h1, h2, h3, h4, staticCausality.isCausal, h6, h5⟩,
    isCauchySurface_of_leNested h1 h2 h3 h4 staticCausality.isCausal h5,
    globallyHyperbolic_of_leNested h1 h2 h3 h4 staticCausality.isCausal h6 h5⟩

/-! ### `thm:determination` on an example: the functions which do not depend on the time -/

section Vertical

variable (X : Type u) (B : Type v) [MetricSpace X]

/-- **The equation « `u` does not depend on `t` »** on `ℝ × X`: a solution on `U` is a map which is, along each vertical line,
constant near each point of `U`. -/
def verticalEquation : Equation (ℝ × X) B where
  Sol U := {u | ∀ p : U, ∀ᶠ s in 𝓝 p.1.1, ∀ h : (s, p.1.2) ∈ U, u ⟨(s, p.1.2), h⟩ = u p}
  restrict {U V} hVU u hu p := by
    filter_upwards [hu ⟨p, hVU p.2⟩] with s hs h using hs (hVU h)
  glue {U} 𝒪 h𝒪 hcov u hu p := by
    obtain ⟨O, hO, hpO⟩ := hcov p p.2
    have h1 : ∀ᶠ s in 𝓝 p.1.1, (s, p.1.2) ∈ O :=
      (by fun_prop : Continuous fun s : ℝ => (s, p.1.2)).continuousAt.eventually_mem (O.isOpen.mem_nhds hpO)
    filter_upwards [hu O hO ⟨p, hpO⟩, h1] with s hs hsO _ using hs hsO

variable {X B}

/-- A solution is constant on a vertical segment of `U`. -/
theorem verticalEquation_eq {U : Opens (ℝ × X)} {u : U → B} (hu : u ∈ (verticalEquation X B).Sol U) {x : X} {a b : ℝ}
    (h : ∀ t ∈ uIcc a b, (t, x) ∈ U) :
    u ⟨(a, x), h a left_mem_uIcc⟩ = u ⟨(b, x), h b right_mem_uIcc⟩ := by
  haveI : PreconnectedSpace (uIcc a b) := Subtype.preconnectedSpace isPreconnected_uIcc
  have hloc : IsLocallyConstant fun t : uIcc a b => u ⟨(t.1, x), h t t.2⟩ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    filter_upwards [(continuous_subtype_val.tendsto t).eventually (hu ⟨(t.1, x), h t t.2⟩)] with s hs
    exact hs (h s s.2)
  exact hloc.apply_eq_of_preconnectedSpace ⟨a, left_mem_uIcc⟩ ⟨b, right_mem_uIcc⟩

/-- **Every solution is determined by the past**, for the static causality. -/
theorem verticalEquation_determinedByPast [GeodesicSpace X] {u : ℝ × X → B}
    (hu : (verticalEquation X B).IsSolution u) : (staticCausality X).DeterminedByPast (verticalEquation X B) u := by
  intro p N hN
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hN
  have hmem : ∀ (s : ℝ) (x : X), |s - p.1| < ρ → dist x p.2 < ρ → (s, x) ∈ (⟨ball p ρ, isOpen_ball⟩ : Opens (ℝ × X)) :=
    fun s x h1 h2 => mem_ball.2 (by rw [Prod.dist_eq]; exact max_lt h1 h2)
  refine ⟨⟨ball p ρ, isOpen_ball⟩, mem_ball_self hρ, hball, fun v hv hpast => ?_⟩
  -- a point just before `p`
  have hle : (staticCausality X).le ⟨ball p ρ, isOpen_ball⟩ (p.1 - ρ / 4, p.2) p := by
    refine staticLe_of_ball (ρ := ρ / 2) (fun z hz => mem_ball.2 ?_) (by simp only; linarith)
      (by simp only [dist_self]; linarith) (by simp only; linarith)
    have h1 : dist ((p.1 - ρ / 4, p.2) : ℝ × X) p = ρ / 4 := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, show p.1 - ρ / 4 - p.1 = -(ρ / 4) by ring, abs_neg,
        abs_of_pos (by linarith), max_eq_left (by linarith)]
    linarith [dist_triangle z ((p.1 - ρ / 4, p.2) : ℝ × X) p]
  have hne : ((p.1 - ρ / 4, p.2) : ℝ × X) ≠ p := fun h => by
    have := congrArg Prod.fst h; simp only at this; linarith
  have hy := hpast _ hle hne
  have hcont : Tendsto (fun z : ℝ × X => ((p.1 - ρ / 4, z.2) : ℝ × X)) (𝓝 p) (𝓝 (p.1 - ρ / 4, p.2)) :=
    (by fun_prop : Continuous fun z : ℝ × X => ((p.1 - ρ / 4, z.2) : ℝ × X)).tendsto p
  filter_upwards [hcont.eventually hy, ball_mem_nhds p hρ] with z hz hzb hzU
  have hzb' : |z.1 - p.1| < ρ ∧ dist z.2 p.2 < ρ := by
    rwa [mem_ball, Prod.dist_eq, max_lt_iff] at hzb
  have hseg : ∀ t ∈ uIcc (p.1 - ρ / 4) z.1, (t, z.2) ∈ (⟨ball p ρ, isOpen_ball⟩ : Opens (ℝ × X)) := fun t ht => by
    refine hmem t z.2 ?_ hzb'.2
    have h1 := abs_lt.1 hzb'.1
    rcases mem_uIcc.1 ht with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [abs_lt] <;> constructor <;> linarith
  have h1 := verticalEquation_eq hv hseg
  have h2 := verticalEquation_eq (hu.restrict ⟨ball p ρ, isOpen_ball⟩) hseg
  exact h1.symm.trans ((hz (hseg _ left_mem_uIcc)).trans h2)

/-- **An instance of the theorem of determination**: on `ℝ × ℝ`, `u = 0` and `v(t, x) = max(0, |x| - 2)` are two solutions
of `∂ₜu = 0`, equal near `S = {0} × [-1, 1]`, and different. All the hypotheses are checked, and the conclusion is that they
are equal near each point of `D⁺(S) = {t ≥ 0, |x| + t ≤ 1}`. -/
theorem determination_example :
    let u : ℝ × ℝ → ℝ := fun _ => 0
    let v : ℝ × ℝ → ℝ := fun p => max 0 (|p.2| - 2)
    let S : Set (ℝ × ℝ) := {0} ×ˢ closedBall 0 1
    ((staticCausality ℝ).CausallyArcConnected ∧ (staticCausality ℝ).DeterminedByPast (verticalEquation ℝ ℝ) u ∧
      IsClosed S ∧ (verticalEquation ℝ ℝ).IsSolution v ∧ (∀ x ∈ S, v =ᶠ[𝓝 x] u) ∧ v ≠ u) ∧
    (staticCausality ℝ).futureDomain ⊤ S = {p | 0 ≤ p.1 ∧ |p.2| + p.1 ≤ 1} ∧
    ∀ p : ℝ × ℝ, 0 ≤ p.1 → |p.2| + p.1 ≤ 1 → v =ᶠ[𝓝 p] u := by
  intro u v S
  have hsol : ∀ f : ℝ → ℝ, (verticalEquation ℝ ℝ).IsSolution fun p => f p.2 := fun f p =>
    Eventually.of_forall fun s _ => rfl
  have hu : (staticCausality ℝ).DeterminedByPast (verticalEquation ℝ ℝ) u :=
    verticalEquation_determinedByPast (hsol fun _ => 0)
  have hS : IsClosed S := isClosed_singleton.prod isClosed_closedBall
  have hv : (verticalEquation ℝ ℝ).IsSolution v := hsol fun x => max 0 (|x| - 2)
  have huv : ∀ x ∈ S, v =ᶠ[𝓝 x] u := fun x hx => by
    have h1 : |x.2| < 2 := by
      have := mem_closedBall.1 hx.2
      rw [Real.dist_eq, sub_zero] at this; linarith
    have h2 : ∀ᶠ z : ℝ × ℝ in 𝓝 x, |z.2| < 2 :=
      (isOpen_lt (by fun_prop) continuous_const : IsOpen {z : ℝ × ℝ | |z.2| < 2}).mem_nhds h1
    filter_upwards [h2] with z hz
    exact max_eq_left (by linarith)
  have hD : (staticCausality ℝ).futureDomain ⊤ S = {p | 0 ≤ p.1 ∧ |p.2| + p.1 ≤ 1} := by
    rw [static_futureDomain_ball 0 1 (exists_dist_eq_add 0)]
    ext p; simp
  refine ⟨⟨staticCausality.causallyArcConnected, hu, hS, hv, huv, fun h => ?_⟩, hD, fun p h0 h1 =>
    hu.eventuallyEq_of_mem_futureDomain staticCausality.causallyArcConnected hS hv huv (hD.symm.subset ⟨h0, h1⟩)⟩
  have h1 := congrFun h (0, 3)
  norm_num [u, v] at h1

end Vertical

end Causal
