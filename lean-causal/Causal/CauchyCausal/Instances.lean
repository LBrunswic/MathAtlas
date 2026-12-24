import Causal.CauchyCausal
import Causal.GluingCurves
import Causal.ExtensibleAlongCurve
import Causal.MeetsCauchyAntisymmetrySharp
import Causal.NoGluing.ChainsPathRelated
import Mathlib.Analysis.Normed.Module.Connected

/-!
# `T-abs-cauchy-causal`: the timelike circle, the ray glued to a circle, the plane with all paths

The instances of `Causal.CauchyCausal` that need no model. **No label is marked**; it serves
`theo:geroch_mr` — `ETT.tex:1002`.

> Let $M$ be a Lorentzian manifold. The following are equivalent: (i) $M$ is globally hyperbolic;
> (ii) $M$ admits a Cauchy hypersurface. (`ETT.tex:1002–1006`)

* `timelikeCircle`, the causality of `(ℝ/ℤ, -dt²)`: `x ≤_U y` (`x ≪_U y`) iff an arc of `U` run
  counterclockwise (not reduced to a point) goes from `x` to `y`. `timelikeCircle_cauchy_not_isCausal`:
  causally arc-connected, push-up, non-empty cones, **`{0}` is a Cauchy surface**, not causal; so
  avoidance fails, and there is no chronal detour at `0`.
* `rayCircle_cauchy_not_isCausal`: the ray glued to a circle (`Causal.rayCircle`) has a Cauchy surface,
  is not causal, and has every hypothesis of the chronal form but the non-empty cones (`≪` is empty).
* `pathRelated_plane_avoids`: `ℝ²` with `≤_U` = `≪_U` = joined by a path of `U`: every hypothesis but
  the Cauchy surface, avoidance, and `x ≤ y` for all `x, y`.

## Hypothesis checklist

| hypothesis of `CauchyCausal` | here |
|---|---|
| avoidance | ✓ needed (circle, ray and circle); ✓ satisfied with loops (plane) |
| chronal detour at `s ≪ s` | ✓ needed (circle); ✓ satisfied with loops (plane) |
| non-empty cones | ✓ needed (ray and circle) |

## SCOPE (disclosed)

* `timelikeCircle` is defined by arcs. That it is the causality of the smooth Lorentzian manifold
  `(ℝ/ℤ, -dt²)` is proved in `lean-lorentz` (`Lorentz.circleTime_causality`,
  `Lorentz.SmoothCauchyCausal.Circle`). That it is the flat time cylinder `Causal.Flat.timeCylinder 0`
  (a model) is not proved here.
* `{0}` is a Cauchy surface of the circle because « exactly once » is counted on the image
  (`IsCauchySurface`): the curve `t ↦ t mod 1` passes through `0` at every integer.
* The plane with all paths is a causality with constant chronal curves; the flat time cylinder
  (`Causal.Model.CauchyCausal`) is the Lorentzian instance.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

/-! ## 1. The timelike circle -/

theorem coe_unitAddCircle_eq_iff {a b : ℝ} :
    (a : UnitAddCircle) = b ↔ ∃ n : ℤ, b = a + n := by
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by simp at hn; linarith⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by simp [hn]⟩

theorem coe_unitAddCircle_add_int (a : ℝ) (n : ℤ) : ((a + n : ℝ) : UnitAddCircle) = a :=
  (coe_unitAddCircle_eq_iff.2 ⟨n, rfl⟩).symm

/-- An arc of the circle in `U`, from `x` to `y`: a segment `[a, b]` of `ℝ` whose image lies in `U`,
`a` over `x`, `b` over `y`. -/
def IsCircleArc (U : Set UnitAddCircle) (x y : UnitAddCircle) (a b : ℝ) : Prop :=
  (a : UnitAddCircle) = x ∧ (b : UnitAddCircle) = y ∧ ∀ t ∈ Icc a b, (t : UnitAddCircle) ∈ U

theorem IsCircleArc.trans {U : Set UnitAddCircle} {x y z : UnitAddCircle} {a b a' b' : ℝ}
    (h : IsCircleArc U x y a b) (h' : IsCircleArc U y z a' b') :
    ∃ e, e - a = (b - a) + (b' - a') ∧ IsCircleArc U x z a e := by
  obtain ⟨n, hn⟩ := coe_unitAddCircle_eq_iff.1 (h.2.1.trans h'.1.symm)
  refine ⟨b' - n, by rw [hn]; ring, h.1, ?_, fun t ht => ?_⟩
  · rw [← h'.2.1, ← coe_unitAddCircle_add_int (b' - n) n, sub_add_cancel]
  · rcases le_total t b with htb | htb
    · exact h.2.2 t ⟨ht.1, htb⟩
    · rw [← coe_unitAddCircle_add_int t n]
      exact h'.2.2 _ ⟨by linarith, by linarith [ht.2]⟩

/-- The precausality of the timelike circle: `x ≤_U y` (resp. `x ≪_U y`) iff an arc of `U`, run
counterclockwise, possibly reduced to a point (resp. not reduced to a point), goes from `x` to `y`. -/
def timelikeCirclePre : Precausality UnitAddCircle where
  le U x y := ∃ a b : ℝ, a ≤ b ∧ IsCircleArc U x y a b
  lt U x y := ∃ a b : ℝ, a < b ∧ IsCircleArc U x y a b
  le_mem_left := by
    rintro U x y ⟨a, b, hab, rfl, -, h⟩; exact h a ⟨le_rfl, hab⟩
  le_mem_right := by
    rintro U x y ⟨a, b, hab, -, rfl, h⟩; exact h b ⟨hab, le_rfl⟩
  lt_mem_left := by
    rintro U x y ⟨a, b, hab, rfl, -, h⟩; exact h a ⟨le_rfl, hab.le⟩
  lt_mem_right := by
    rintro U x y ⟨a, b, hab, -, rfl, h⟩; exact h b ⟨hab.le, le_rfl⟩
  le_refl := by
    intro U x hx
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨a, a, le_rfl, rfl, rfl, fun t ht => ?_⟩
    rw [Icc_self, mem_singleton_iff] at ht
    rw [ht]; exact hx
  le_trans := by
    rintro U x y z ⟨a, b, hab, h⟩ ⟨a', b', hab', h'⟩
    obtain ⟨e, he, h''⟩ := h.trans h'
    exact ⟨a, e, by linarith, h''⟩
  lt_trans := by
    rintro U x y z ⟨a, b, hab, h⟩ ⟨a', b', hab', h'⟩
    obtain ⟨e, he, h''⟩ := h.trans h'
    exact ⟨a, e, by linarith, h''⟩
  le_mono := by
    rintro U V hVU x y ⟨a, b, hab, h1, h2, h⟩
    exact ⟨a, b, hab, h1, h2, fun t ht => hVU (h t ht)⟩
  lt_mono := by
    rintro U V hVU x y ⟨a, b, hab, h1, h2, h⟩
    exact ⟨a, b, hab, h1, h2, fun t ht => hVU (h t ht)⟩

theorem continuous_coe_unitAddCircle : Continuous fun t : ℝ => (t : UnitAddCircle) :=
  AddCircle.continuous_mk' 1

/-- The projection `ℝ → ℝ/ℤ` is a chronal curve of `U` over each segment it sends into `U`. -/
theorem timelikeCirclePre_curveOn_lt {U : Opens UnitAddCircle} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, (t : UnitAddCircle) ∈ U) :
    CurveOn timelikeCirclePre.lt U (fun t : ℝ => (t : UnitAddCircle)) a b where
  mem := h
  rel t _ N _ htN := by
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
      ((N.isOpen.preimage continuous_coe_unitAddCircle).mem_nhds htN)
    exact ⟨l, u, hl, hu, fun s _ s' _ h1 h2 h3 => ⟨s, s', h2, rfl, rfl, fun r hr =>
      hsub ⟨h1.trans_le hr.1, hr.2.trans_lt h3⟩⟩⟩

theorem timelikeCirclePre_exists_curve_lt {U : Opens UnitAddCircle} {x y : UnitAddCircle}
    (h : timelikeCirclePre.lt U x y) :
    ∃ c : ℝ → UnitAddCircle, CurveOn timelikeCirclePre.lt U c 0 1 ∧ c 0 = x ∧ c 1 = y := by
  obtain ⟨a, b, hab, rfl, rfl, h⟩ := h
  refine ⟨_, CurveOn.comp_affine (k := b - a) (m := a) (sub_pos.2 hab)
    (by simpa using timelikeCirclePre_curveOn_lt h), by simp, by simp⟩

theorem timelikeCirclePre_exists_curve_le {U : Opens UnitAddCircle} {x y : UnitAddCircle}
    (h : timelikeCirclePre.le U x y) :
    ∃ c : ℝ → UnitAddCircle, CurveOn timelikeCirclePre.le U c 0 1 ∧ c 0 = x ∧ c 1 = y := by
  obtain ⟨a, b, hab, h⟩ := h
  rcases hab.eq_or_lt with rfl | hab
  · have hx : x ∈ U := h.1 ▸ h.2.2 a ⟨le_rfl, le_rfl⟩
    exact ⟨fun _ => x, ⟨fun _ _ => hx, fun t _ N _ htN => ⟨t - 1, t + 1, by linarith, by linarith,
      fun _ _ _ _ _ _ _ => timelikeCirclePre.le_refl htN⟩⟩, rfl, h.1.symm.trans h.2.1⟩
  · obtain ⟨c, hc, h0, h1⟩ := timelikeCirclePre_exists_curve_lt ⟨a, b, hab, h⟩
    refine ⟨c, ⟨hc.mem, fun t ht N hN htN => ?_⟩, h0, h1⟩
    obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht N hN htN
    refine ⟨l, u, hl, hu, fun s hs s' hs' e1 e2 e3 => ?_⟩
    obtain ⟨a', b', hab', h'⟩ := hrel s hs s' hs' e1 e2 e3
    exact ⟨a', b', hab'.le, h'⟩

/-- **The timelike circle** `(ℝ/ℤ, -dt²)`: `≤_U` and `≪_U` by the arcs of `U` run
counterclockwise. -/
def timelikeCircle : Causality UnitAddCircle where
  toPrecausality := timelikeCirclePre
  le_of_lt := by rintro U x y ⟨a, b, hab, h⟩; exact ⟨a, b, hab.le, h⟩
  isOpen_lt_right U x := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨a, b, hab, rfl, rfl, h⟩
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
      ((U.isOpen.preimage continuous_coe_unitAddCircle).mem_nhds (h b ⟨hab.le, le_rfl⟩))
    refine mem_of_superset ((QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).mem_nhds
      (mem_image_of_mem _ (⟨max_lt hab hl, hu⟩ : b ∈ Ioo (max a l) u))) ?_
    rintro _ ⟨b', ⟨h1, h2⟩, rfl⟩
    refine ⟨a, b', (le_max_left _ _).trans_lt h1, rfl, rfl, fun t ht => ?_⟩
    rcases le_total t b with htb | htb
    · exact h t ⟨ht.1, htb⟩
    · exact hsub ⟨hl.trans_le htb, ht.2.trans_lt h2⟩
  isOpen_lt_left U x := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨a, b, hab, rfl, rfl, h⟩
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
      ((U.isOpen.preimage continuous_coe_unitAddCircle).mem_nhds (h a ⟨le_rfl, hab.le⟩))
    refine mem_of_superset ((QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).mem_nhds
      (mem_image_of_mem _ (⟨hl, lt_min hab hu⟩ : a ∈ Ioo l (min b u)))) ?_
    rintro _ ⟨a', ⟨h1, h2⟩, rfl⟩
    refine ⟨a', b, h2.trans_le (min_le_left _ _), rfl, rfl, fun t ht => ?_⟩
    rcases le_total a t with hta | hta
    · exact h t ⟨hta, ht.2⟩
    · exact hsub ⟨h1.trans_le ht.1, hta.trans_lt hu⟩
  glues := timelikeCirclePre.glues_of_curves (fun _ _ _ h => timelikeCirclePre_exists_curve_le h)
    fun _ _ _ h => timelikeCirclePre_exists_curve_lt h

theorem timelikeCircle_causallyArcConnected : timelikeCircle.CausallyArcConnected :=
  Causality.causallyArcConnectedOn_iff.2 fun _ _ _ _ =>
    ⟨fun h => timelikeCirclePre_exists_curve_le h, fun h => timelikeCirclePre_exists_curve_lt h⟩

theorem timelikeCircle_pushUp : timelikeCircle.PushUp := by
  rw [Causality.pushUp_iff]
  intro U x y z
  constructor
  · rintro ⟨a, b, hab, h⟩ ⟨a', b', hab', h'⟩
    obtain ⟨e, he, h''⟩ := h.trans h'
    exact ⟨a, e, by linarith, h''⟩
  · rintro ⟨a, b, hab, h⟩ ⟨a', b', hab', h'⟩
    obtain ⟨e, he, h''⟩ := h.trans h'
    exact ⟨a, e, by linarith, h''⟩

/-- On the timelike circle every point is in the chronological future of every point. -/
theorem timelikeCircle_lt_top (x y : UnitAddCircle) : timelikeCircle.lt ⊤ x y := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨n, hn⟩ := exists_int_gt (a - b)
  exact ⟨a, b + n, by linarith, rfl, coe_unitAddCircle_add_int b n, fun _ _ => trivial⟩

theorem timelikeCircle_nonemptyChronalCones : timelikeCircle.NonemptyChronalCones := fun x =>
  ⟨⟨x, x, rfl, timelikeCircle_lt_top x x⟩, ⟨x, x, rfl, timelikeCircle_lt_top x x⟩⟩

theorem timelikeCircle_not_isCausal : ¬ timelikeCircle.IsCausal := fun h => by
  have := h (timelikeCircle.le_of_lt (timelikeCircle_lt_top ((1 / 2 : ℝ) : UnitAddCircle) 0))
    (timelikeCircle.le_of_lt (timelikeCircle_lt_top _ _))
  exact LineDevelopment.circle_half_ne_zero 1 this

/-- **A point is a Cauchy surface of the timelike circle**: a causal curve that misses it has a
non-decreasing continuous angle in `]0, 1[`, so it is extended by the arc that reaches the point. The
count is on the image: a curve that winds passes through the point at many parameters. -/
theorem timelikeCircle_isCauchySurface : timelikeCircle.IsCauchySurface {0} := by
  intro I c hc
  suffices h : ∃ t ∈ I, c t = 0 by
    obtain ⟨t, ht, h0⟩ := h
    exact ⟨0, ⟨⟨t, ht, h0⟩, rfl⟩, fun y hy => hy.2⟩
  by_contra hno
  push Not at hno
  refine hc.2 ?_
  -- the angle in `[0, 1[`
  let f : UnitAddCircle → ℝ := fun x => (AddCircle.equivIco 1 0 x : ℝ)
  have hf : ∀ a : ℝ, f a = Int.fract a := fun a => by
    simp [f, AddCircle.coe_equivIco_mk_apply]
  have hfcoe : ∀ x, ((f x : ℝ) : UnitAddCircle) = x := fun x => AddCircle.coe_equivIco (p := 1)
  have hf1 : ∀ x, f x ≤ 1 := fun x => by
    have := (AddCircle.equivIco 1 0 x).2.2
    simp only [zero_add] at this; exact this.le
  let O : Opens UnitAddCircle := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hcO : ∀ a ∈ I, ∀ b ∈ I, timelikeCircle.CausalCurveOn O c a b := fun a ha b hb =>
    CurveOn.restrict (hc.1.curve a ha b hb) le_rfl le_rfl le_top fun t ht =>
      hno t (hc.1.ordConnected.out ha hb ht)
  have hmono : MonotoneOn (f ∘ c) I := by
    intro s hs s' hs' hss'
    obtain ⟨a, b, hab, ha, hb, h⟩ := (hcO s hs s' hs').le_of_le le_rfl hss' le_rfl
    show f (c s) ≤ f (c s')
    rw [← ha, ← hb, hf, hf]
    -- no integer in `[a, b]`
    have hfl : ⌊b⌋ = ⌊a⌋ := by
      refine le_antisymm ?_ (Int.floor_mono hab)
      by_contra hlt
      push Not at hlt
      refine h ⌊b⌋ ⟨(Int.floor_lt.1 hlt).le, Int.floor_le b⟩ ?_
      simp
    rw [Int.fract, Int.fract, hfl]; linarith
  have hcont : ContinuousOn (f ∘ c) I := fun t ht =>
    (continuous_subtype_val.continuousAt.comp
      (AddCircle.continuousAt_equivIco 1 0 (by simpa using hno t ht))).comp_continuousWithinAt
      (hc.1.continuousOn_interval t ht)
  have hγ : timelikeCircle.CausalCurveIn ⊤ univ fun t : ℝ => (t : UnitAddCircle) :=
    ⟨univ_nonempty, ordConnected_univ, fun a _ b _ =>
      Causality.ChronalCurveOn.causalCurveOn (C := timelikeCircle)
        (timelikeCirclePre_curveOn_lt fun _ _ => trivial)⟩
  refine Causality.extensible_of_eq_comp_monotoneOn hγ hc.1 hmono hcont (fun _ _ => trivial)
    (fun t _ => hfcoe (c t)) (t' := 1) trivial (fun t _ => hf1 _) fun t ht h => hno t ht ?_
  rw [← h]
  simp

/-- **The counterexample of the target**: the timelike circle, with a point as Cauchy surface. It is
causally arc-connected with push-up and non-empty chronological cones, has the Cauchy surface `{0}`,
and is not causal; so avoidance fails (every inextensible causal curve passes through `0`) and there
is no chronal detour at `0`. Neither hypothesis can be dropped. -/
theorem timelikeCircle_cauchy_not_isCausal :
    timelikeCircle.CausallyArcConnected ∧ timelikeCircle.PushUp ∧
      timelikeCircle.NonemptyChronalCones ∧ timelikeCircle.IsCauchySurface {0} ∧
      ¬ timelikeCircle.IsCausal ∧ ¬ timelikeCircle.AvoidsLoopPoints ∧
      ¬ timelikeCircle.HasChronalDetourAt ⊤ 0 := by
  refine ⟨timelikeCircle_causallyArcConnected, timelikeCircle_pushUp,
    timelikeCircle_nonemptyChronalCones, timelikeCircle_isCauchySurface,
    timelikeCircle_not_isCausal, fun h => timelikeCircle_not_isCausal
      (timelikeCircle_isCauchySurface.isCausal_of_avoidsLoopPoints
        timelikeCircle_causallyArcConnected h), ?_⟩
  obtain ⟨s, rfl, -, h⟩ := timelikeCircle_isCauchySurface.exists_lt_self_of_not_isCausal
    timelikeCircle_causallyArcConnected timelikeCircle_pushUp timelikeCircle_nonemptyChronalCones
    timelikeCircle_not_isCausal
  exact h

/-! ## 2. The ray glued to a circle: the cones are needed -/

theorem rayCircle_not_lt {U : Opens rayCircleSet} {x y : rayCircleSet} : ¬ rayCircle.lt U x y := id

/-- **The non-empty cones cannot be dropped from the chronal form**: the ray glued to a circle has
`≪` empty, so it has push-up and there is no `s ≪ s` to ask a detour at; it is causally
arc-connected with the Cauchy surface `{y}`, and is not causal. Avoidance fails there too. -/
theorem rayCircle_cauchy_not_isCausal :
    rayCircle.CausallyArcConnected ∧ rayCircle.PushUp ∧ (∀ s, ¬ rayCircle.lt ⊤ s s) ∧
      rayCircle.IsCauchySurface {rayCircleY} ∧ ¬ rayCircle.IsCausal ∧
      ¬ rayCircle.NonemptyChronalCones ∧ ¬ rayCircle.AvoidsLoopPoints := by
  refine ⟨rayCircle_causallyArcConnected, ?_, fun _ => rayCircle_not_lt, rayCircle_isCauchySurface_Y,
    rayCircle_not_isCausal, fun h => ?_, fun h => rayCircle_not_isCausal
      (rayCircle_isCauchySurface_Y.isCausal_of_avoidsLoopPoints rayCircle_causallyArcConnected h)⟩
  · rw [Causality.pushUp_iff]
    exact fun U x y z => ⟨fun h => (rayCircle_not_lt h).elim, fun _ h => (rayCircle_not_lt h).elim⟩
  · obtain ⟨_, _, _, h'⟩ := (h rayCircleQ).1
    exact h'

/-! ## 3. The plane with all paths: every hypothesis but the Cauchy surface, and loops -/

/-- **The hypotheses do not contain the conclusion**: on `ℝ²`, with `x ≤_U y` and `x ≪_U y` iff a
path of `U` joins them (`LineDevelopment.pathRelated`), the spacetime is causally arc-connected with
push-up, non-empty cones, a chronal detour at every point, and avoidance, although every two points
are in one class; so it is not causal, and it has no Cauchy surface. -/
theorem pathRelated_plane_avoids :
    let C := LineDevelopment.pathRelated (ℝ × ℝ)
    C.CausallyArcConnected ∧ C.PushUp ∧ C.NonemptyChronalCones ∧
      (∀ s, C.HasChronalDetourAt ⊤ s) ∧ C.AvoidsLoopPoints ∧
      (∀ x y, C.le ⊤ x y) ∧ ¬ C.IsCausal ∧ ¬ ∃ S, C.IsCauchySurface S := by
  intro C
  have hall : ∀ x y, C.le ⊤ x y := fun x y =>
    (isPathConnected_univ (X := ℝ × ℝ)).joinedIn x trivial y trivial
  have hC : C.CausallyArcConnected := LineDevelopment.pathRelatedPre_causallyArcConnected _
  have hP : C.PushUp := by
    rw [Causality.pushUp_iff]
    exact fun U x y z => ⟨fun h h' => JoinedIn.trans h h', fun h h' => JoinedIn.trans h h'⟩
  have hI : C.NonemptyChronalCones := fun x => ⟨⟨x, x, rfl, hall x x⟩, ⟨x, x, rfl, hall x x⟩⟩
  have hD : ∀ s, C.HasChronalDetourAt ⊤ s := fun s =>
    ⟨⊤, trivial, le_rfl, fun a b ha hb _ _ => ⟨⟨{s}ᶜ, isOpen_compl_singleton⟩, le_top,
      fun h => h rfl, (isPathConnected_compl_singleton_of_one_lt_rank
        (by simp [one_add_one_eq_two]) s).joinedIn
        a ha b hb⟩⟩
  have hA : C.AvoidsLoopPoints := Causality.avoidsLoopPointsOn_of_chronalDetour hC
    (Causality.pushUpOn_top.2 hP) (fun x _ => hI x) fun s _ => hD s
  have hnc : ¬ C.IsCausal := fun h => by
    have := h (hall (0, 0) (1, 0)) (hall _ _)
    simp at this
  exact ⟨hC, hP, hI, hD, hA, hall, hnc, fun ⟨S, hS⟩ =>
    hnc (hS.isCausal_of_avoidsLoopPoints hC hA)⟩

end Causal
