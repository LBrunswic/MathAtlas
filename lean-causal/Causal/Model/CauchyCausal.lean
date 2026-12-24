import Causal.CauchyCausal
import Causal.Model.FlatTimeCylinder
import Causal.Model.StaticCauchy

/-!
# `T-abs-cauchy-causal`: Minkowski space, the flat time cylinder, flat spacetimes

The instances of `Causal.CauchyCausal` that need a model (layer 3). **No label is marked**; it
serves `theo:geroch_mr` — `ETT.tex:1002`.

> Let $M$ be a Lorentzian manifold. The following are equivalent: (i) $M$ is globally hyperbolic;
> (ii) $M$ admits a Cauchy hypersurface. (`ETT.tex:1002–1006`)

* `static_hasChronalDetourAt`: `ℝ × E`, `E` a normed space with two points, has a chronal detour at
  every point of every open set.
* `minkowski_chronalForm_hypotheses` (`n ≥ 1`): every hypothesis of
  `IsCauchySurface.isCausal_of_chronalDetour`, the Cauchy surface `{t = 0}` included.
* `ChartIso.hasChronalDetourAt`: the detour passes through charts; so every flat spacetime of
  dimension at least 2 has it (`flatCausality_hasChronalDetourAt`).
* `timeCylinder_avoids` (`d ≥ 1`): the flat time cylinder has every hypothesis but the Cauchy surface,
  and avoidance, although `x ≤ y` for all `x, y`; hence it has no Cauchy surface.
* `flatCausality_isCausal_of_isCauchySurface`: a connected Hausdorff flat spacetime of dimension at least
  2 with a Cauchy surface is causal.

## Hypothesis checklist

| | here |
|---|---|
| dimension at least 2 (`0 < d` space dimensions) | needed: `timelikeCircle_cauchy_not_isCausal`, on the causality of the arcs of `ℝ/ℤ`, not identified in Lean with `flatCausality 0` |
| connected, Hausdorff | those of `CBG.flat_singularFlatAxioms`; second countability follows (DEC-49) |

## SCOPE (disclosed)

* `flatCausality_isCausal_of_isCauchySurface` is for `M : Type`, as `CBG.flat_singularFlatAxioms` is.
* Curved metrics are `T-loc-smooth-cauchy-causal`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Flat

universe u

/-! ## 1. The detour in `ℝ × E` -/

section Normed

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A straight causal segment of a convex set `B ⊆ U`, all of whose points but `s` are in `V`: if it
meets the time of `s` only off `s`, it is a causal curve of `V`. -/
theorem staticLe_of_convex {B V : Set (ℝ × E)} (hB : Convex ℝ B) {p q s : ℝ × E} (hp : p ∈ B)
    (hq : q ∈ B) (hBV : ∀ z ∈ B, z ≠ s → z ∈ V) (hpq : p.1 < q.1)
    (hd : dist p.2 q.2 ≤ q.1 - p.1) (hps : p ≠ s) (hqs : q ≠ s) (ht : q.1 ≤ s.1 ∨ s.1 ≤ p.1) :
    staticLe V p q := by
  have hba : 0 < q.1 - p.1 := sub_pos.2 hpq
  let θ : ℝ → ℝ := fun τ => (τ - p.1) / (q.1 - p.1)
  have hθ : ∀ τ ∈ Icc p.1 q.1, θ τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨div_nonneg (by linarith [hτ.1]) hba.le, (div_le_one hba).2 (by linarith [hτ.2])⟩
  have hpt : ∀ τ, ((τ, AffineMap.lineMap p.2 q.2 (θ τ)) : ℝ × E) = AffineMap.lineMap p q (θ τ) := by
    intro τ
    refine Prod.ext ?_ ?_
    · show τ = (AffineMap.lineMap p q (θ τ)).1
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.smul_fst,
        Prod.fst_sub, smul_eq_mul, θ]
      field_simp; ring
    · simp [AffineMap.lineMap_apply]
  refine ⟨hpq.le, fun τ => AffineMap.lineMap p.2 q.2 (θ τ), by simp [θ], by simp [θ, hba.ne'],
    fun τ _ τ' _ => ?_, fun τ hτ => ?_⟩
  · rw [dist_lineMap_lineMap, Real.dist_eq]
    have : θ τ - θ τ' = (τ - τ') / (q.1 - p.1) := by simp only [θ]; ring
    rw [this, abs_div, abs_of_pos hba, div_mul_eq_mul_div, div_le_iff₀ hba, one_mul]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  · refine hBV _ ?_ fun h => ?_
    · rw [hpt]
      exact hB.lineMap_mem hp hq (hθ τ hτ)
    · have h1 : τ = s.1 := congrArg Prod.fst h
      rcases ht with ht | ht
      · have : τ = q.1 := le_antisymm hτ.2 (h1 ▸ ht)
        refine hqs ?_
        rw [← h, hpt, this]; simp [θ, hba.ne']
      · have : τ = p.1 := le_antisymm (h1 ▸ ht) hτ.1
        refine hps ?_
        rw [← h, hpt, this]; simp [θ]

/-- **The chronal detour of `ℝ × E`**, `E` a normed space with two points: at every point `s` of
every open `W`. In a ball `N` about `s`, from `a ≪ s ≪ b` go straight from `a` to a point `m ≠ s`
near `s` at the time of `s`, then straight to `b`. -/
theorem static_hasChronalDetourAt [Nontrivial E] {W : Opens (ℝ × E)} {s : ℝ × E} (hs : s ∈ W) :
    (staticCausality E).HasChronalDetourAt W s := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 W.isOpen s hs
  let N : Opens (ℝ × E) := ⟨Metric.ball s ρ, Metric.isOpen_ball⟩
  refine ⟨N, Metric.mem_ball_self hρ, hball, fun a b ha hb has hsb => ?_⟩
  have haN : a ∈ Metric.ball s ρ := (staticCausality E).lt_mem_left has
  have hbN : b ∈ Metric.ball s ρ := (staticCausality E).lt_mem_right hsb
  have hda : dist a.2 s.2 < s.1 - a.1 := (staticCausality.lt_iff.1 has).dist_lt
  have hdb : dist s.2 b.2 < b.1 - s.1 := (staticCausality.lt_iff.1 hsb).dist_lt
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  -- the displaced point
  let m : ℝ → ℝ × E := fun ε => (s.1, s.2 + ε • v)
  have hmc : Continuous m := by fun_prop
  have hm0 : m 0 = s := by simp [m]
  have hO : IsOpen {z : ℝ × E | z ∈ Metric.ball s ρ ∧ dist a.2 z.2 < s.1 - a.1 ∧
      dist z.2 b.2 < b.1 - s.1} :=
    Metric.isOpen_ball.inter ((isOpen_lt (continuous_const.dist continuous_snd)
      continuous_const).inter (isOpen_lt (continuous_snd.dist continuous_const) continuous_const))
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), m ε ∈ {z : ℝ × E | z ∈ Metric.ball s ρ ∧
      dist a.2 z.2 < s.1 - a.1 ∧ dist z.2 b.2 < b.1 - s.1} :=
    hmc.continuousAt.eventually_mem (hO.mem_nhds (by
      rw [hm0]; exact ⟨Metric.mem_ball_self hρ, hda, hdb⟩))
  obtain ⟨ε, ⟨h1, h2, h3⟩, hε⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ) (a := (0 : ℝ)))).exists
  have hms : m ε ≠ s := fun h => by
    have : s.2 + ε • v = s.2 := congrArg Prod.snd h
    rw [add_eq_left, smul_eq_zero] at this
    exact this.elim hε hv
  let V : Opens (ℝ × E) := W ⊓ ⟨{s}ᶜ, isOpen_compl_singleton⟩
  have hBV : ∀ z ∈ Metric.ball s ρ, z ≠ s → z ∈ (V : Set (ℝ × E)) := fun z hz hne => ⟨hball hz, hne⟩
  have p1 : staticLe (V : Set (ℝ × E)) a (m ε) := staticLe_of_convex (convex_ball s ρ) haN h1 hBV
    (show a.1 < s.1 by linarith [dist_nonneg (x := a.2) (y := s.2)]) h2.le ha hms (Or.inl le_rfl)
  have p2 : staticLe (V : Set (ℝ × E)) (m ε) b := staticLe_of_convex (convex_ball s ρ) h1 hbN hBV
    (show s.1 < b.1 by linarith [dist_nonneg (x := s.2) (y := b.2)]) h3.le hms hb (Or.inr le_rfl)
  exact ⟨V, inf_le_left, fun h => h.2 rfl, staticCausality.le_iff.2 (p1.trans p2)⟩

end Normed

/-- **Minkowski space `ℝ^{1,n}`, `n ≥ 1`, has every hypothesis of the chronal form**, the Cauchy
surface `{t = 0}` and the detour at every point included. -/
theorem minkowski_chronalForm_hypotheses {n : ℕ} (hn : 0 < n) :
    (minkowski n).IsCauchySurface {p | p.1 = 0} ∧ (minkowski n).CausallyArcConnected ∧
      (minkowski n).PushUp ∧ (minkowski n).NonemptyChronalCones ∧
      ∀ s, (minkowski n).HasChronalDetourAt ⊤ s := by
  haveI := nontrivial_euclidean hn
  refine ⟨staticCausality.isCauchySurface_slice 0, minkowski_causallyArcConnected, minkowski_pushUp,
    fun x => ⟨⟨(x.1 + 1, x.2), x, rfl, ?_⟩, ⟨(x.1 - 1, x.2), x, rfl, ?_⟩⟩,
    fun s => static_hasChronalDetourAt trivial⟩
  · rw [minkowski_lt_top_iff]; simp
  · rw [minkowski_lt_top_iff]; simp

/-! ## 2. Flat spacetimes -/

section Chart

variable {M : Type u} [TopologicalSpace M] {X : Type*} [TopologicalSpace X] {C : Causality M}
  {D : Causality X} {e : OpenPartialHomeomorph M X}

/-- **The chronal detour is local and passes through charts**: if the chart `e` is an isomorphism
onto the model `D`, which has a detour at `e s` in the target of `e`, then `C` has one at `s`. -/
theorem ChartIso.hasChronalDetourAt (h : ChartIso C D e) {W : Opens M} {s : M} (hs : s ∈ e.source)
    (hW : chartSource e ≤ W)
    (hD : D.HasChronalDetourAt ⟨e.target, e.open_target⟩ (e s)) : C.HasChronalDetourAt W s := by
  obtain ⟨N', hsN', hN't, hN'⟩ := hD
  -- the part of the source over an open set of the target
  let P : Opens X → Opens M := fun O => ⟨e.source ∩ e ⁻¹' O, e.isOpen_inter_preimage O.isOpen⟩
  have hPs : ∀ O, P O ≤ chartSource e := fun O x hx => hx.1
  have himg : ∀ O : Opens X, O ≤ ⟨e.target, e.open_target⟩ → chartImage e (P O) = O := by
    intro O hO
    ext y
    constructor
    · rintro ⟨x, ⟨-, -, hx⟩, rfl⟩; exact hx
    · intro hy
      have hyt : y ∈ e.target := hO hy
      refine ⟨e.symm y, ⟨e.map_target hyt, e.map_target hyt, ?_⟩, e.right_inv hyt⟩
      show e (e.symm y) ∈ O
      rw [e.right_inv hyt]; exact hy
  refine ⟨P N', ⟨hs, hsN'⟩, (hPs _).trans hW, fun a b ha hb has hsb => ?_⟩
  have haN := C.lt_mem_left has
  have hbN := C.lt_mem_right hsb
  have has' := (h _ (hPs N') a haN s ⟨hs, hsN'⟩).2.1 has
  have hsb' := (h _ (hPs N') s ⟨hs, hsN'⟩ b hbN).2.1 hsb
  rw [himg _ hN't] at has' hsb'
  obtain ⟨V', hV't, hsV', hab⟩ := hN' (e a) (e b) (fun h => ha (e.injOn haN.1 hs h))
    (fun h => hb (e.injOn hbN.1 hs h)) has' hsb'
  refine ⟨P V', (hPs _).trans hW, fun h => hsV' h.2, ?_⟩
  refine (h _ (hPs V') a ⟨haN.1, D.le_mem_left hab⟩ b ⟨hbN.1, D.le_mem_right hab⟩).1.2 ?_
  rwa [himg _ hV't]

end Chart

section FlatSpacetime

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Minkowski d) M]
  [HasGroupoid M (gxGroupoid (isom d) (Minkowski d))]

/-- **Every flat spacetime of dimension at least 2 has a chronal detour at every point.** -/
theorem flatCausality_hasChronalDetourAt (hd : 0 < d) (s : M) :
    (flatCausality d M).HasChronalDetourAt ⊤ s := by
  haveI := nontrivial_euclidean hd
  exact (flatCausality_chartIso_chartAt s).hasChronalDetourAt (mem_chart_source _ s) le_top
    (static_hasChronalDetourAt (mem_chart_target (Minkowski d) s))

end FlatSpacetime

section FlatSpacetimeZero

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Minkowski d) M]
  [HasGroupoid M (gxGroupoid (isom d) (Minkowski d))]

/-- **A connected Hausdorff flat spacetime of dimension at least 2 with a Cauchy surface is
causal** (the image of every inextensible causal curve meets `S` at one point; no causality assumed).
For dimension 1 see `timelikeCircle_cauchy_not_isCausal`, the circle with the causality of its arcs. -/
theorem flatCausality_isCausal_of_isCauchySurface [T2Space M] [ConnectedSpace M] (hd : 0 < d)
    {S : Set M} (hS : (flatCausality d M).IsCauchySurface S) : (flatCausality d M).IsCausal := by
  haveI : SecondCountableTopology M := flat_secondCountableTopology (d := d) M
  have hA := CBG.flat_singularFlatAxioms (d := d) (M := M)
  refine hS.isCausal_of_chronalDetour hA.causallyArcConnected hA.pushUp (fun x => ⟨?_, ?_⟩)
    fun s _ => flatCausality_hasChronalDetourAt hd s
  · exact Causality.Iplus_nonempty_of_mem_Zplus (hA.mem_Zplus x)
  · exact Causality.Iminus_nonempty_of_mem_Zminus ((hA.mem_Zminus_iff x).2 (by simp))

end FlatSpacetimeZero

/-- **The flat time cylinder, `d ≥ 1`: avoidance with loops through every point.** It has every
hypothesis of the chronal form but the Cauchy surface, and avoidance, although `x ≤ y` for all
`x, y`; so it is not causal, and it has no Cauchy surface. -/
theorem timeCylinder_avoids {d : ℕ} (hd : 0 < d) :
    (timeCylinder d).CausallyArcConnected ∧ (timeCylinder d).PushUp ∧
      (timeCylinder d).NonemptyChronalCones ∧ (∀ s, (timeCylinder d).HasChronalDetourAt ⊤ s) ∧
      (timeCylinder d).AvoidsLoopPoints ∧ (∀ x y, (timeCylinder d).le ⊤ x y) ∧
      ¬ (timeCylinder d).IsCausal ∧ ¬ ∃ S, (timeCylinder d).IsCauchySurface S := by
  haveI := timeCylinder_t2Space (d := d)
  have hI : (timeCylinder d).NonemptyChronalCones := fun x =>
    ⟨⟨x, x, rfl, timeCylinder_lt_top x x⟩, ⟨x, x, rfl, timeCylinder_lt_top x x⟩⟩
  have hA : (timeCylinder d).AvoidsLoopPoints := Causality.avoidsLoopPointsOn_of_chronalDetour
    timeCylinder_causallyArcConnected (Causality.pushUpOn_top.2 timeCylinder_pushUp)
    (fun x _ => hI x) fun s _ => flatCausality_hasChronalDetourAt hd s
  exact ⟨timeCylinder_causallyArcConnected, timeCylinder_pushUp, hI,
    flatCausality_hasChronalDetourAt hd, hA, timeCylinder_le_top, timeCylinder_not_isCausal,
    fun ⟨S, hS⟩ => timeCylinder_not_isCausal
      (hS.isCausal_of_avoidsLoopPoints timeCylinder_causallyArcConnected hA)⟩

end Causal
