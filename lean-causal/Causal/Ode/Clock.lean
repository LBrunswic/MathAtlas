import Causal.Ode.Domain
import Causal.CausalFlow
import Causal.GerochComplete
import Causal.GluingCausality
import Causal.OpenSetDictionary
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The domain of an initial surface is a product

`thm:ode-domain` (3) of `lectures/ett/14-ode.tex` (target `T-loc-ode-events`). No label of `ETT.tex` is marked.

> $D_a$ has a strict Cauchy time function which is $0$ on $S_a$, and a causal flow (Definition `def:flow`). So $D_a$ is homeomorphic to $S_a\times\R$.

`D_a` is a spacetime of its own: the type `F.domainOpens a`, with the restricted causality `GluedCausality.onOpen (causality F) _`.

* `Field.clock p s = ∫_t^s w (p, r) dr`, `t` the time of `p`, with `w = max 1 (1 / δ)`, `δ` the distance to the complement of `lifeSet` in
  `F.dom × ℝ`: continuous, strictly increasing in `s`, and onto `ℝ` for each `p`.
* `domainHomeomorph`: `D_a ≃ₜ S_a × ℝ`, by the foot and the clock measured from the foot.
* `exists_clock`: a strict Cauchy time function on `D_a`, which is `0` exactly on `S_a`.
* `exists_causalFlow`: a causal flow of `D_a`, in the sense of the library, along which the clock is translated.
* `nonempty_homeomorph_prod`.

## Hypothesis checklist

| the notes | here |
|---|---|
| `E` a separable Banach space, `S_a` not empty | ⚠ weakened: not used |
| a strict Cauchy time function | ✓ `IsCauchyTimeFunction`, and `T p < T q` for `p ≤ q`, `p ≠ q` |
| a causal flow | ✓ `IsCausalFlow`, whose orbits are moreover inextensible |

## SCOPE (disclosed)

The notes take `δ` on the pairs `(s, y)` with `(a, y) ∈ S_a`; here it is taken on all the pairs of an event and a time of its life, and used on
`S_a` only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.Ode

open Set TopologicalSpace Topology Metric Filter MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : Field E} {p q : F.dom} {a : ℝ}

/-! ### An integral which diverges -/

theorem exists_le_integral {g : ℝ → ℝ} {t β : ℝ} (hβ : t < β) (hg : ContinuousOn g (Ico t β)) (h1 : ∀ r ∈ Ico t β, (β - r)⁻¹ ≤ g r)
    (B : ℝ) : ∃ s ∈ Ico t β, B ≤ ∫ r in t..s, g r := by
  set b := max B 0 with hb
  have hβt : 0 < β - t := sub_pos.2 hβ
  have he : 0 < Real.exp (-b) := Real.exp_pos _
  have he1 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.2 (by simp [hb])
  set s := β - (β - t) * Real.exp (-b) with hs
  have hts : t ≤ s := by nlinarith
  have hsβ : s < β := by have := mul_pos hβt he; linarith
  have hsub : Icc t s ⊆ Ico t β := fun r hr => ⟨hr.1, hr.2.trans_lt hsβ⟩
  refine ⟨s, ⟨hts, hsβ⟩, ?_⟩
  have hint : ∫ r in t..s, (β - r)⁻¹ = b := by
    have hd : ∀ r ∈ uIcc t s, HasDerivAt (fun r => -Real.log (β - r)) ((β - r)⁻¹) r := by
      intro r hr
      rw [uIcc_of_le hts] at hr
      have : 0 < β - r := sub_pos.2 (hsub hr).2
      convert! (((hasDerivAt_id r).const_sub β).log this.ne').neg using 1
      simp [neg_div, one_div]
    have hc : ContinuousOn (fun r => (β - r)⁻¹) (uIcc t s) := by
      rw [uIcc_of_le hts]
      exact (continuousOn_const.sub continuousOn_id).inv₀ fun r hr => (sub_pos.2 (hsub hr).2).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
      show β - s = (β - t) * Real.exp (-b) by rw [hs]; ring, Real.log_mul hβt.ne' he.ne', Real.log_exp]
    ring
  calc B ≤ b := le_max_left _ _
    _ = ∫ r in t..s, (β - r)⁻¹ := hint.symm
    _ ≤ ∫ r in t..s, g r := by
      refine intervalIntegral.integral_mono_on hts ?_ ?_ fun r hr => h1 r (hsub hr)
      · refine ContinuousOn.intervalIntegrable_of_Icc hts ?_
        exact (continuousOn_const.sub continuousOn_id).inv₀ fun r hr => (sub_pos.2 (hsub hr).2).ne'
      · exact (hg.mono hsub).intervalIntegrable_of_Icc hts

/-! ### The clock -/

/-- `w = max 1 (1 / δ)`; if every solution lives for ever, mathlib's conventions give `w = 1`. -/
noncomputable def Field.weight (F : Field E) (z : F.dom × ℝ) : ℝ := max 1 (infDist z F.lifeSetᶜ)⁻¹

omit [CompleteSpace E] in
theorem one_le_weight (z : F.dom × ℝ) : 1 ≤ F.weight z := le_max_left _ _

theorem continuousOn_weight (F : Field E) : ContinuousOn F.weight F.lifeSet := by
  refine continuousOn_const.sup ?_
  rcases F.lifeSetᶜ.eq_empty_or_nonempty with h | h
  · simp only [h, infDist_empty]; exact continuousOn_const
  · refine (continuous_infDist_pt _).continuousOn.inv₀ fun z hz => ?_
    exact ((isOpen_lifeSet F).isClosed_compl.notMem_iff_infDist_pos h |>.1 (not_not.2 hz)).ne'

theorem le_weight {s β : ℝ} (hs : s ∈ F.life p) (hβ : β ∉ F.life p) : |s - β|⁻¹ ≤ F.weight (p, s) := by
  have hmem : (p, β) ∈ F.lifeSetᶜ := hβ
  have h1 : infDist (p, s) F.lifeSetᶜ ≤ |s - β| := by
    refine (infDist_le_dist_of_mem hmem).trans ?_
    rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
  have h0 : 0 < infDist (p, s) F.lifeSetᶜ :=
    (isOpen_lifeSet F).isClosed_compl.notMem_iff_infDist_pos ⟨_, hmem⟩ |>.1 (not_not.2 hs)
  exact (inv_anti₀ h0 h1).trans (le_max_right _ _)

theorem continuousOn_weight_life (p : F.dom) : ContinuousOn (fun r => F.weight (p, r)) (F.life p) :=
  (continuousOn_weight F).comp (by fun_prop) fun _ h => h

/-- The clock, measured from the event `p` along its solution. -/
noncomputable def Field.clock (F : Field E) (p : F.dom) (s : ℝ) : ℝ := ∫ r in p.1.1..s, F.weight (p, r)

theorem intervalIntegrable_weight {s s' : ℝ} (hs : s ∈ F.life p) (hs' : s' ∈ F.life p) :
    IntervalIntegrable (fun r => F.weight (p, r)) volume s s' :=
  ((continuousOn_weight_life p).mono ((ordConnected_life p).uIcc_subset hs hs')).intervalIntegrable

theorem sub_le_clock_sub {s s' : ℝ} (hs : s ∈ F.life p) (hs' : s' ∈ F.life p) (h : s ≤ s') : s' - s ≤ F.clock p s' - F.clock p s := by
  rw [Field.clock, Field.clock, intervalIntegral.integral_interval_sub_left (intervalIntegrable_weight (mem_life p) hs')
    (intervalIntegrable_weight (mem_life p) hs)]
  have := intervalIntegral.integral_mono_on (f := fun _ => (1 : ℝ)) h (by simp) (intervalIntegrable_weight hs hs')
    fun r _ => one_le_weight (p, r)
  simpa using this

theorem strictMonoOn_clock (p : F.dom) : StrictMonoOn (F.clock p) (F.life p) := fun s hs s' hs' h => by
  have := sub_le_clock_sub hs hs' h.le
  linarith

omit [CompleteSpace E] in
theorem clock_time (p : F.dom) : F.clock p p.1.1 = 0 := intervalIntegral.integral_same

theorem continuousOn_clock (F : Field E) : ContinuousOn (fun z : F.dom × ℝ => F.clock z.1 z.2) F.lifeSet := by
  rw [continuousOn_iff_continuous_restrict]
  -- the point `t + u (s - t)`, `u` brought back to `[0, 1]`
  let k : F.lifeSet × ℝ → F.dom × ℝ := fun z =>
    (z.1.1.1, z.1.1.1.1.1 + (projIcc (0 : ℝ) 1 zero_le_one z.2 : ℝ) * (z.1.1.2 - z.1.1.1.1.1))
  have hk : ∀ z, k z ∈ F.lifeSet := by
    rintro ⟨⟨⟨p, s⟩, hs⟩, u⟩
    have hs : s ∈ F.life p := hs
    have := (projIcc (0 : ℝ) 1 zero_le_one u).2
    set v := (projIcc (0 : ℝ) 1 zero_le_one u : ℝ)
    refine (ordConnected_life p).uIcc_subset (mem_life p) hs ?_
    show p.1.1 + v * (s - p.1.1) ∈ uIcc p.1.1 s
    rw [mem_uIcc]
    rcases le_total p.1.1 s with h | h
    · left; constructor <;> nlinarith [this.1, this.2]
    · right; constructor <;> nlinarith [this.1, this.2]
  have hkc : Continuous k := by
    have : Continuous fun z : F.lifeSet × ℝ => (projIcc (0 : ℝ) 1 zero_le_one z.2 : ℝ) :=
      continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)
    fun_prop
  have hw : Continuous fun z => F.weight (k z) := (continuousOn_weight F).comp_continuous hkc hk
  have h1 := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun (z : F.lifeSet) (u : ℝ) => F.weight (k (z, u))) hw 0 1)
  have h2 : Continuous fun z : F.lifeSet => z.1.2 - z.1.1.1.1 := by fun_prop
  refine (h2.mul h1).congr ?_
  rintro ⟨⟨p, s⟩, hs⟩
  show (s - p.1.1) * _ = ∫ r in p.1.1..s, F.weight (p, r)
  have e : ∫ u in (0 : ℝ)..1, F.weight (k (⟨(p, s), hs⟩, u)) = ∫ u in (0 : ℝ)..1, F.weight (p, p.1.1 + (s - p.1.1) * u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp only [k, projIcc_of_mem _ hu, mul_comm u]
  refine (congrArg _ e).trans ?_
  have := intervalIntegral.mul_integral_comp_add_mul (a := 0) (b := 1) (f := fun r => F.weight (p, r)) (s - p.1.1) p.1.1
  simpa using this

/-- The clock is onto, towards the future. -/
theorem exists_le_clock (p : F.dom) (B : ℝ) : ∃ s ∈ F.life p, B ≤ F.clock p s := by
  by_cases hb : BddAbove (F.life p)
  · set β := sSup (F.life p)
    have hβ : β ∉ F.life p := fun h => by
      obtain ⟨c, hc, hsub⟩ := exists_Ico_subset_of_mem_nhds ((isOpen_life p).mem_nhds h) ⟨β + 1, by linarith⟩
      have := le_csSup hb (hsub ⟨(show β ≤ (β + c) / 2 by linarith), by linarith⟩)
      change _ ≤ β at this
      linarith
    have hpβ : p.1.1 < β := lt_of_le_of_ne (le_csSup hb (mem_life p)) fun h => hβ (h ▸ mem_life p)
    have hsub : Ico p.1.1 β ⊆ F.life p := fun r hr => by
      obtain ⟨u, hu, hru⟩ := exists_lt_of_lt_csSup ⟨_, mem_life p⟩ hr.2
      exact (ordConnected_life p).out (mem_life p) hu ⟨hr.1, hru.le⟩
    obtain ⟨s, hs, h⟩ := exists_le_integral hpβ ((continuousOn_weight_life p).mono hsub) (fun r hr => by
      have := le_weight (hsub hr) hβ
      rwa [abs_sub_comm, abs_of_pos (sub_pos.2 hr.2)] at this) B
    exact ⟨s, hsub hs, h⟩
  · obtain ⟨s, hs, h⟩ := not_bddAbove_iff.1 hb (max p.1.1 (p.1.1 + B))
    have := sub_le_clock_sub (mem_life p) hs ((le_max_left _ _).trans h.le)
    rw [clock_time] at this
    exact ⟨s, hs, by linarith [le_max_right p.1.1 (p.1.1 + B)]⟩

/-- The clock is onto, towards the past. -/
theorem exists_clock_le (p : F.dom) (B : ℝ) : ∃ s ∈ F.life p, F.clock p s ≤ B := by
  by_cases hb : BddBelow (F.life p)
  · set α := sInf (F.life p)
    have hα : α ∉ F.life p := fun h => by
      obtain ⟨c, hc, hsub⟩ := exists_Ioc_subset_of_mem_nhds ((isOpen_life p).mem_nhds h) ⟨α - 1, by linarith⟩
      have := csInf_le hb (hsub ⟨by linarith, (show (α + c) / 2 ≤ α by linarith)⟩)
      change α ≤ _ at this
      linarith
    have hpα : α < p.1.1 := lt_of_le_of_ne (csInf_le hb (mem_life p)) fun h => hα (h ▸ mem_life p)
    have hsub : Ioc α p.1.1 ⊆ F.life p := fun r hr => by
      obtain ⟨u, hu, hru⟩ := exists_lt_of_csInf_lt ⟨_, mem_life p⟩ hr.1
      exact (ordConnected_life p).out hu (mem_life p) ⟨hru.le, hr.2⟩
    have hneg : MapsTo (fun r : ℝ => -r) (Ico (-p.1.1) (-α)) (F.life p) :=
      fun r hr => hsub ⟨by linarith [hr.2], by linarith [hr.1]⟩
    obtain ⟨s, hs, h⟩ := exists_le_integral (neg_lt_neg hpα) ((continuousOn_weight_life p).comp continuousOn_neg hneg) (fun r hr => by
      have := le_weight (hneg hr) hα
      rwa [abs_of_pos (by linarith [hr.2]), show -r - α = -α - r by ring] at this) (-B)
    refine ⟨-s, hneg hs, ?_⟩
    have e : ∫ r in -p.1.1..s, F.weight (p, -r) = ∫ r in -s..p.1.1, F.weight (p, r) := by
      rw [intervalIntegral.integral_comp_neg (fun r => F.weight (p, r)), neg_neg]
    simp only [Function.comp_def] at h
    rw [e, intervalIntegral.integral_symm] at h
    exact neg_le_neg_iff.1 h
  · obtain ⟨s, hs, h⟩ := not_bddBelow_iff.1 hb (min p.1.1 (p.1.1 + B))
    have := sub_le_clock_sub hs (mem_life p) (h.le.trans (min_le_left _ _))
    rw [clock_time] at this
    exact ⟨s, hs, by linarith [min_le_right p.1.1 (p.1.1 + B)]⟩

/-- The clock takes each value. -/
theorem exists_clock_eq (p : F.dom) (B : ℝ) : ∃ s ∈ F.life p, F.clock p s = B := by
  obtain ⟨s, hs, h⟩ := exists_clock_le p B
  obtain ⟨s', hs', h'⟩ := exists_le_clock p B
  have hc : ContinuousOn (F.clock p) (F.life p) := (continuousOn_clock F).comp (f := fun r => (p, r)) (by fun_prop) fun _ h => h
  exact (ordConnected_life p).isPreconnected.intermediate_value hs hs' hc ⟨h, h'⟩

/-- The time at which the clock measured from `p` is `B`. -/
noncomputable def Field.timeOf (F : Field E) (p : F.dom) (B : ℝ) : ℝ := (exists_clock_eq p B).choose

theorem timeOf_mem (p : F.dom) (B : ℝ) : F.timeOf p B ∈ F.life p := (exists_clock_eq p B).choose_spec.1

theorem clock_timeOf (p : F.dom) (B : ℝ) : F.clock p (F.timeOf p B) = B := (exists_clock_eq p B).choose_spec.2

theorem timeOf_clock {s : ℝ} (hs : s ∈ F.life p) : F.timeOf p (F.clock p s) = s :=
  (strictMonoOn_clock p).injOn (timeOf_mem _ _) hs (clock_timeOf _ _)

theorem continuous_timeOf (F : Field E) : Continuous fun z : F.dom × ℝ => F.timeOf z.1 z.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨p, B⟩ => ?_
  have key : ∀ s ∈ F.life p, ∀ᶠ z : F.dom × ℝ in 𝓝 (p, B), s ∈ F.life z.1 := fun s hs =>
    ((isOpen_lifeSet F).preimage (f := fun z : F.dom × ℝ => (z.1, s)) (by fun_prop)).mem_nhds hs
  have hc : ∀ s ∈ F.life p, ContinuousAt (fun z : F.dom × ℝ => F.clock z.1 s) (p, B) := fun s hs =>
    ((continuousOn_clock F).continuousAt ((isOpen_lifeSet F).mem_nhds hs)).comp (f := fun z : F.dom × ℝ => (z.1, s)) (x := (p, B))
      (by fun_prop)
  have h0 := timeOf_mem p B
  have hO := (isOpen_life p).mem_nhds h0
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨c, hc1, hc2⟩ := exists_Ioc_subset_of_mem_nhds hO ⟨l, hl⟩
    obtain ⟨s, h1, h2⟩ := exists_between (show max l c < F.timeOf p B from max_lt hl hc1)
    have hs : s ∈ F.life p := hc2 ⟨(le_max_right l c).trans_lt h1, h2.le⟩
    have hlt : F.clock p s < B := by
      conv_rhs => rw [← clock_timeOf p B]
      exact strictMonoOn_clock p hs h0 h2
    filter_upwards [key s hs, (hc s hs).eventually_lt continuousAt_snd hlt] with z hz hz'
    refine ((le_max_left l c).trans_lt h1).trans ?_
    rw [← clock_timeOf z.1 z.2] at hz'
    exact (strictMonoOn_clock z.1).lt_iff_lt hz (timeOf_mem _ _) |>.1 hz'
  · obtain ⟨c, hc1, hc2⟩ := exists_Ico_subset_of_mem_nhds hO ⟨u, hu⟩
    obtain ⟨s, h1, h2⟩ := exists_between (show F.timeOf p B < min u c from lt_min hu hc1)
    have hs : s ∈ F.life p := hc2 ⟨h1.le, h2.trans_le (min_le_right u c)⟩
    have hlt : B < F.clock p s := by
      conv_lhs => rw [← clock_timeOf p B]
      exact strictMonoOn_clock p h0 hs h1
    filter_upwards [key s hs, continuousAt_snd.eventually_lt (hc s hs) hlt] with z hz hz'
    refine lt_trans ?_ (h2.trans_le (min_le_left u c))
    rw [← clock_timeOf z.1 z.2] at hz'
    exact (strictMonoOn_clock z.1).lt_iff_lt (timeOf_mem _ _) hz |>.1 hz'

/-! ### The product -/

theorem time_mem_life_foot (p : F.domain a) : p.1.1.1 ∈ F.life (F.foot a p).1 := (mem_orbit_symm (foot_mem_orbit p)).1

/-- The clock of `D_a`: measured from the foot. -/
noncomputable def Field.domainClock (F : Field E) (a : ℝ) (p : F.domain a) : ℝ := F.clock (F.foot a p).1 p.1.1.1

theorem continuous_domainClock (F : Field E) (a : ℝ) : Continuous (F.domainClock a) := by
  have hf := continuous_foot F a
  exact (continuousOn_clock F).comp_continuous (f := fun p : F.domain a => ((F.foot a p).1, p.1.1.1))
    ((continuous_subtype_val.comp hf).prodMk (by fun_prop)) time_mem_life_foot

/-- **`D_a` is homeomorphic to `S_a × ℝ`**, by the foot and the clock. -/
noncomputable def Field.domainHomeomorph (F : Field E) (a : ℝ) : F.domain a ≃ₜ F.slice a × ℝ where
  toFun p := (F.foot a p, F.domainClock a p)
  invFun z := ⟨F.at z.1.1 (timeOf_mem z.1.1 z.2), mem_domain_of_mem_orbit (at_mem_orbit _) (slice_subset_domain z.1.2)⟩
  left_inv p := by
    refine Subtype.ext (eq_of_mem_orbit (p := (F.foot a p).1) (at_mem_orbit (timeOf_mem _ _)) (mem_orbit_symm (foot_mem_orbit p)) ?_)
    exact timeOf_clock (time_mem_life_foot p)
  right_inv := by
    rintro ⟨x, B⟩
    have hx : F.foot a ⟨F.at x.1 (timeOf_mem x.1 B), mem_domain_of_mem_orbit (at_mem_orbit _) (slice_subset_domain x.2)⟩ = x := by
      refine Subtype.ext (eq_of_mem_orbit (p := x.1) ?_ (mem_orbit_self _) x.2.symm)
      have := foot_mem_orbit ⟨F.at x.1 (timeOf_mem x.1 B), mem_domain_of_mem_orbit (at_mem_orbit _) (slice_subset_domain x.2)⟩
      rwa [orbit_eq (at_mem_orbit _)] at this
    refine Prod.ext hx ?_
    show F.clock (F.foot a _).1 _ = B
    rw [hx]
    exact clock_timeOf _ _
  continuous_toFun := (continuous_foot F a).prodMk (continuous_domainClock F a)
  continuous_invFun := by
    have h1 : Continuous fun z : F.slice a × ℝ => F.timeOf z.1.1 z.2 :=
      (continuous_timeOf F).comp (f := fun z : F.slice a × ℝ => (z.1.1, z.2)) (by fun_prop)
    refine Continuous.subtype_mk (Continuous.subtype_mk (h1.prodMk ?_) _) _
    refine continuous_iff_continuousAt.2 fun z => ?_
    exact (continuousAt_sol (z := (z.1.1, F.timeOf z.1.1 z.2)) (timeOf_mem _ _)).comp
      (f := fun z : F.slice a × ℝ => (z.1.1, F.timeOf z.1.1 z.2)) (by fun_prop)

/-- `thm:ode-domain` (3): **`D_a` is homeomorphic to `S_a × ℝ`.** -/
theorem nonempty_homeomorph_prod (F : Field E) (a : ℝ) : Nonempty (F.domain a ≃ₜ F.slice a × ℝ) := ⟨F.domainHomeomorph a⟩

theorem domainHomeomorph_apply (p : F.domain a) : F.domainHomeomorph a p = (F.foot a p, F.domainClock a p) := rfl

theorem foot_symm (x : F.slice a) (B : ℝ) : F.foot a ((F.domainHomeomorph a).symm (x, B)) = x :=
  congrArg Prod.fst ((F.domainHomeomorph a).apply_symm_apply (x, B))

theorem domainClock_symm (x : F.slice a) (B : ℝ) : F.domainClock a ((F.domainHomeomorph a).symm (x, B)) = B :=
  congrArg Prod.snd ((F.domainHomeomorph a).apply_symm_apply (x, B))

theorem symm_eq (p : F.domain a) : (F.domainHomeomorph a).symm (F.foot a p, F.domainClock a p) = p :=
  (F.domainHomeomorph a).symm_apply_apply p

/-- On one solution, the clock and the time have the same order. -/
theorem domainClock_le_iff {p q : F.domain a} (h : F.foot a p = F.foot a q) : F.domainClock a p ≤ F.domainClock a q ↔ p.1.1.1 ≤ q.1.1.1 := by
  have hq := time_mem_life_foot q
  rw [Field.domainClock, Field.domainClock, ← h]
  rw [← h] at hq
  exact (strictMonoOn_clock _).le_iff_le (time_mem_life_foot p) hq

/-- The clock is `0` exactly on `S_a`. -/
theorem domainClock_eq_zero_iff {p : F.domain a} : F.domainClock a p = 0 ↔ p.1 ∈ F.slice a := by
  rw [Field.domainClock, ← clock_time (F.foot a p).1]
  exact (strictMonoOn_clock _).injOn.eq_iff (time_mem_life_foot p) (mem_life _)

/-! ### `D_a` as a spacetime: the clock and the flow -/

/-- The causality of `D_a`, as a spacetime of its own. -/
def domainCausality (F : Field E) (a : ℝ) : Causality (F.domainOpens a) := GluedCausality.onOpen (causality F) (F.domainOpens a)

theorem domainCausality_le {V : Opens (F.domainOpens a)} {p q : F.domainOpens a} :
    (domainCausality F a).le V p q ↔ (causality F).le (imageOpens V) p.1 q.1 := Iff.rfl

/-- The order of `D_a`: one solution, and the clock. -/
theorem domainCausality_le_top {p q : F.domainOpens a} :
    (domainCausality F a).le ⊤ p q ↔ F.foot a p = F.foot a q ∧ F.domainClock a p ≤ F.domainClock a q := by
  rw [domainCausality_le, imageOpens_top, le_domain_iff (p := p) (q := q)]
  exact and_congr_right fun h => (domainClock_le_iff h).symm

theorem domainClock_strict {p q : F.domainOpens a} (h : (domainCausality F a).le ⊤ p q) (hne : p ≠ q) :
    F.domainClock a p < F.domainClock a q := by
  have h := domainCausality_le_top.1 h
  refine lt_of_le_of_ne h.2 fun e => hne ?_
  rw [← symm_eq p, ← symm_eq q, h.1, e]

theorem domainCausality_causallyArcConnected (F : Field E) (a : ℝ) : (domainCausality F a).CausallyArcConnected :=
  Causality.causallyArcConnectedOn_iff_toSubtype.1 fun U _ => causallyArcConnected F U le_top

/-- The point of the solution of `p` whose clock is `B`. -/
noncomputable def Field.move (F : Field E) (a : ℝ) (p : F.domainOpens a) (B : ℝ) : F.domainOpens a :=
  (F.domainHomeomorph a).symm (F.foot a p, B)

theorem foot_move (p : F.domainOpens a) (B : ℝ) : F.foot a (F.move a p B) = F.foot a p := foot_symm _ _

theorem domainClock_move (p : F.domainOpens a) (B : ℝ) : F.domainClock a (F.move a p B) = B := domainClock_symm _ _

theorem move_move (p : F.domainOpens a) (B B' : ℝ) : F.move a (F.move a p B) B' = F.move a p B' := by
  rw [Field.move, foot_move]; rfl

theorem move_eq {p q : F.domainOpens a} (h : F.foot a p = F.foot a q) : F.move a p (F.domainClock a q) = q := by
  rw [Field.move, h]; exact symm_eq q

theorem domainCausality_noCausalEndpoint (F : Field E) (a : ℝ) : (domainCausality F a).NoCausalEndpoint := by
  constructor <;> intro p hp
  · have h1 : F.move a p (F.domainClock a p - 1) ∈ (domainCausality F a).Jminus ⊤ {p} := by
      rw [Precausality.mem_Jminus_singleton, domainCausality_le_top, foot_move, domainClock_move]
      exact ⟨rfl, by linarith⟩
    have h2 : F.move a p (F.domainClock a p - 1) = p := hp.subset h1
    have := domainClock_move p (F.domainClock a p - 1)
    rw [h2] at this; linarith
  · have h1 : F.move a p (F.domainClock a p + 1) ∈ (domainCausality F a).Jplus ⊤ {p} := by
      rw [Precausality.mem_Jplus_singleton, domainCausality_le_top, foot_move, domainClock_move]
      exact ⟨rfl, by linarith⟩
    have h2 : F.move a p (F.domainClock a p + 1) = p := hp.subset h1
    have := domainClock_move p (F.domainClock a p + 1)
    rw [h2] at this; linarith

/-- An inextensible curve of the spacetime `D_a` goes through its whole solution. -/
theorem exists_eq_of_inextensible {I : Set ℝ} {c : ℝ → F.domainOpens a} (hc : (domainCausality F a).Inextensible ⊤ I c) {t : ℝ} (ht : t ∈ I)
    {q : F.domainOpens a} (h : F.foot a q = F.foot a (c t)) : ∃ s ∈ I, c s = q := by
  haveI : Nonempty (F.domainOpens a) := ⟨c 0⟩
  have h1 := (isEMorphism_val_restrict (causality F) (F.domainOpens a)).inextensible_iff_comp
    (g := Function.invFun Subtype.val) Subtype.val_injective.injOn (fun x _ => Function.leftInverse_invFun Subtype.val_injective x)
    (V := ⊤) le_rfl (U := F.domainOpens a) (by rw [Opens.coe_top, image_univ, Subtype.range_coe]) (I := I) (d := c) (fun _ _ => trivial)
  have h2 := inextensible_top_of_domain (h1.1 hc)
  have h3 := image_eq_orbit h2 ht
  have h4 : q.1 ∈ F.orbit ((Subtype.val ∘ c) t) := (foot_eq_iff (p := c t) (q := q)).1 h.symm
  rw [← h3] at h4
  obtain ⟨s, hs, e⟩ := h4
  exact ⟨s, hs, Subtype.ext e⟩

/-- `thm:ode-domain` (3): **the clock is a strict Cauchy time function of `D_a`.** -/
theorem isCauchyTimeFunction_domainClock (F : Field E) (a : ℝ) : (domainCausality F a).IsCauchyTimeFunction (F.domainClock a) := by
  have hE := domainCausality_noCausalEndpoint F a
  refine ⟨Causality.isTimeFunction_of_strict (domainCausality_causallyArcConnected F a) hE.1 hE.2 (continuous_domainClock F a)
    fun _ _ => domainClock_strict, fun c hc => ?_⟩
  have hmono : Monotone (F.domainClock a ∘ c) := fun s s' h =>
    (domainCausality_le_top.1 (hc.1.le_of_le trivial trivial h)).2
  have hsurj : ∀ B, ∃ s, F.domainClock a (c s) = B := fun B => by
    obtain ⟨s, -, hs⟩ := exists_eq_of_inextensible hc (mem_univ 0) (foot_move (c 0) B)
    exact ⟨s, by rw [hs, domainClock_move]⟩
  exact ⟨tendsto_atBot_atBot_of_monotone hmono fun B => (hsurj B).imp fun _ h => h.le,
    tendsto_atTop_atTop_of_monotone hmono fun B => (hsurj B).imp fun _ h => h.ge⟩

/-- `thm:ode-domain` (3): **`D_a` has a strict Cauchy time function which is `0` on `S_a`**, and only there. -/
theorem exists_clock (F : Field E) (a : ℝ) : ∃ T : F.domainOpens a → ℝ, (domainCausality F a).IsCauchyTimeFunction T ∧
    (∀ p q, (domainCausality F a).le ⊤ p q → p ≠ q → T p < T q) ∧ ∀ p, T p = 0 ↔ p.1 ∈ F.slice a :=
  ⟨_, isCauchyTimeFunction_domainClock F a, fun _ _ => domainClock_strict, fun _ => domainClock_eq_zero_iff⟩

/-- The translations of the clock. -/
noncomputable def Field.flow (F : Field E) (a : ℝ) : Flow ℝ (F.domainOpens a) where
  toFun τ p := F.move a p (F.domainClock a p + τ)
  cont' := by
    have h1 := (continuous_foot F a).comp (continuous_snd (X := ℝ) (Y := F.domain a))
    have h2 := (continuous_domainClock F a).comp (continuous_snd (X := ℝ) (Y := F.domain a))
    exact (F.domainHomeomorph a).symm.continuous.comp (h1.prodMk (h2.add continuous_fst))
  map_add' s t p := by
    rw [domainClock_move, move_move]
    congr 1
    ring
  map_zero' p := by
    rw [add_zero]
    exact move_eq rfl

theorem flow_apply (τ : ℝ) (p : F.domainOpens a) : F.flow a τ p = F.move a p (F.domainClock a p + τ) := rfl

theorem foot_flow (τ : ℝ) (p : F.domainOpens a) : F.foot a (F.flow a τ p) = F.foot a p := foot_move _ _

theorem domainClock_flow (τ : ℝ) (p : F.domainOpens a) : F.domainClock a (F.flow a τ p) = F.domainClock a p + τ := domainClock_move _ _

/-- `thm:ode-domain` (3): **the translations of the clock are a causal flow of `D_a`** (`def:flow`). -/
theorem isCausalFlow_flow (F : Field E) (a : ℝ) : (domainCausality F a).IsCausalFlow (F.flow a) := by
  have hns : ∀ x, ∃ t, F.flow a t x ≠ x := fun x => ⟨1, fun h => by
    have := domainClock_flow 1 x
    rw [h] at this; linarith⟩
  refine ⟨Causality.inextensible_of_flow (fun x => ?_) hns, hns⟩
  have hcont : Continuous fun t => F.flow a t x := (F.flow a).continuous continuous_id continuous_const
  refine Causality.causalCurveIn_top_of_pieces hcont ⟨0, trivial⟩ ordConnected_univ fun s _ s' _ hss N hN => ?_
  have hfoot : F.foot a (F.flow a s x) = F.foot a (F.flow a s' x) := by rw [foot_flow, foot_flow]
  have hle : (F.flow a s x).1.1.1 ≤ (F.flow a s' x).1.1.1 := by
    rw [← domainClock_le_iff hfoot, domainClock_flow, domainClock_flow]; linarith
  refine domainCausality_le.2 (le_iff_orbit.2 ⟨hle, foot_eq_iff.1 hfoot, fun r hr => ?_⟩)
  have hr' := (ordConnected_life (F.flow a s x).1).out (mem_life _) (foot_eq_iff.1 hfoot).1 hr
  have hm := at_mem_orbit hr'
  set m : F.domainOpens a := ⟨F.at _ hr', mem_domain_of_mem_orbit hm (F.flow a s x).2⟩ with hmdef
  have hmf : F.foot a (F.flow a s x) = F.foot a m := foot_eq_iff.2 hm
  have h1 : F.domainClock a (F.flow a s x) ≤ F.domainClock a m := (domainClock_le_iff hmf).2 hr.1
  have h2 : F.domainClock a m ≤ F.domainClock a (F.flow a s' x) := (domainClock_le_iff (hmf.symm.trans hfoot)).2 hr.2
  rw [domainClock_flow] at h1 h2
  refine ⟨m.1, ⟨m, hN ⟨F.domainClock a m - F.domainClock a x, ⟨by linarith, by linarith⟩, ?_⟩, rfl⟩, rfl⟩
  show F.move a x (F.domainClock a x + _) = m
  rw [add_sub_cancel]
  exact move_eq (by rw [← hmf, foot_flow])

/-- `thm:ode-domain` (3): **`D_a` has a causal flow**, and a strict Cauchy time function which it translates. -/
theorem exists_causalFlow (F : Field E) (a : ℝ) : ∃ (T : F.domainOpens a → ℝ) (φ : Flow ℝ (F.domainOpens a)),
    (domainCausality F a).IsCauchyTimeFunction T ∧ (domainCausality F a).IsCausalFlow φ ∧ ∀ t p, T (φ t p) = T p + t :=
  ⟨_, _, isCauchyTimeFunction_domainClock F a, isCausalFlow_flow F a, domainClock_flow⟩

end Causal.Ode
