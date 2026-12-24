import GX.Lorentz.TemporalMetric
import GX.Lorentz.TimelikeCorners
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# BBS § 6.3: a stably causal metric has a time function (Hawking's average); the pasts for `g ≺ g′` compared near a point

Target `T-bbs-s6-hawking-time` (`roadmap/roadmap.toml`, paper `bbs`; route `papers/bbs/NOTES-3+1.md` N71 § 2). It is the
« if » of the first sentence of `bbsthm:stabletime` (`colI_v1.tex` l.2394–2398) in the printed notions, for the metrics of
`GX/Lorentz/MetricDomination.lean` and the time functions of `GX/Lorentz/TemporalMetric.lean` (DEC-340 (a), (b)). No label
is marked: the « only if » and the smooth time function are not here. `l.` is a line of
`papers/bbs/legacy/labeled/colI_v1.tex`. No `sorry`, standard axioms only.

> A Lorentzian metric $g$ is stably causal if there is a metric $g'$ such that $g \prec g'$, and such that $(X, g')$ is
> chronological, i.e. admits no periodic time-like curve. (l.2389–2391)
>
> A Lorentzian manifold $(M, g)$ admits a time function if and only if it is \textit{stably causal.} Moreover, when a time
> function exists, then there is a smooth time function. (l.2395–2398)

## Main declarations

All is in `GX.MetricDomination.LorentzMetric`; `V` is a time orientation, `X` a manifold without boundary, of finite
dimension, Hausdorff; `y ≪ z` for `g` is `g.Chron V univ y z`.
* The pasts: `exists_nhds_past_subset`. If `g ≺ g′` and `U` is a neighbourhood of `p`, then
  `I⁻_g(q) ⊆ I⁻_{g′}(q′) ∪ U` for all `q`, `q′` in a neighbourhood of `p`.
* The average: `hawkingTime h V μ p = ∫₀¹ μ(I⁻_a(p)) da`, `h : g ≺ g′`, `I⁻_a` the past for `g_a = (1 − a) g + a g′`
  (`mixPast`). For `μ` finite and without atoms it is continuous, without a causality condition (`continuous_hawkingTime`).
  If moreover `μ` is positive on the open sets and `g′` is chronological, it is a time function of `(g, V)`
  (`isTimeFunction_hawkingTime`). `exists_finite_noAtoms_measure`: there is such a `μ`.
* The theorem: `IsStablyCausal.exists_isTimeFunction`, `X` second countable. With room:
  `IsStablyCausal.exists_dominates_isTimeFunction`, a time function of a stably causal `m` with `g ≺ m`. For the
  relations of the Causality of `(g, V)`: `IsStablyCausal.exists_isStrictTime`.
* Instance, all the hypotheses at once: the plane, `plane_hawkingTime`, `plane_exists_isTimeFunction`, `plane_pasts`.

## The proof

For a fixed `p`, `a ↦ μ(I⁻_a(p))` does not decrease; so it is measurable, and continuous at all `a` but countably many.
* *Continuity.* Let `a ∈ (0, 1)` be such a point, `b′ < a < b`, and `U` a neighbourhood of `p` of small measure. By the
  comparison of the pasts, for `q` near `p`, `I⁻_a(q) ⊆ I⁻_b(p) ∪ U` and `I⁻_{b′}(p) ⊆ I⁻_a(q) ∪ U`. So
  `q ↦ μ(I⁻_a(q))` is continuous at `p`, for almost every `a`; dominated convergence gives the average.
* *Strictness, along the light-like curves too.* If a causal curve of `g` goes from `p` to `q` and is not constant between
  them, `p ≪ q` for every `g_a`, `a > 0`, by the definition of the curves. The set of the `x` with `p ≪ x ≪ q` for `g_a`
  is open, not empty, in `I⁻_a(q)`; it does not meet `I⁻_a(p)` when `a < 1`, since `g_a ≺ g′` has no closed chain
  (`GX.TimelikeCorners.isChronological_iff_chain`). So `μ(I⁻_a(p)) < μ(I⁻_a(q))` for all `a ∈ (0, 1)`.

No geodesic and no limit curve.

## Hypothesis checklist

| the paper | here |
|---|---|
| « Lorentzian manifold » | ✓ `LorentzMetric I X`, `C^∞`, DEC-336 (b); Hausdorff, finite dimension, no boundary, see (a) |
| second countable, not printed | ⚠ asked for the theorem, not for the pasts nor for the average with a given `μ`, see (a) |
| « stably causal » | ✓ `IsStablyCausal`, periodic `C¹` time-like curves |
| « time function » | ✓ `IsTimeFunction`, DEC-340 (a): continuous, strict along the curves of DEC-340 (b) |
| time orientation, understood by « future oriented » | ✓ `V`, a continuous time-like field |
| dimension `≥ 2`, no closed light-like curve | not assumed |

## SCOPE (disclosed)

* (a) Second countability is used for the measure `μ` only. DEC-338 (a) has it for another class, the particle structures
  of § 6.4: the row will need it in its own ruling. First countability, asked for the average, holds on every manifold
  modelled on a normed space, and is no restriction. By hand second countability can be left out:
  `g + k V♭²`, with a continuous `k`, is a continuous Riemannian metric, so each component of `X` is metrizable, connected
  and locally compact, so second countable, and a time function is made component by component. Not proved here.
* (b) Not here: « time function ⇒ stably causal » and « there is a smooth time function » (l.2395–2398), so
  `StableTimeTheorem` is not proved here; it is in `GX/Lorentz/MetricTimeSmooth.lean`. For a smooth function with `dT ≠ 0` on the causal vectors see
  `isStablyCausal_of_temporal`.
* (c) « Stably causal » cannot be left out: on `ℝ × 𝕊¹`, `−du dv` has no time function
  (`GX.MetricDomination.nullCylinder_no_isTimeFunction`).
* (d) The average is not claimed to be differentiable.
* (e) « Without atoms » cannot be left out, by hand: on the line, `−dt²`, all the pasts of `p` are `(−∞, p)`, and the
  average jumps at an atom of `μ`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin.
-/

open Bundle Set TopologicalSpace Relation Filter Topology MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace GX.MetricDomination.LorentzMetric

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type v} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type w} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g g' : LorentzMetric I X} {V : ∀ x : X, TangentSpace I x}

open scoped LorentzMetric

/-! ### § 1. The relation `≪` near two points; the last entry of an arc -/

/-- Between two points `y ≪ z` there is a third one. -/
theorem Chron.exists_between {U : Set X} {y z : X} (h : g.Chron V U y z) :
    ∃ w, g.Chron V U y w ∧ g.Chron V U w z := by
  obtain ⟨b, hb, c, hc⟩ := TransGen.tail'_iff.1 h
  have h1 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have e1 := hc.piece (U' := U) (r := 0) (r' := 1 / 2) (by simp) h1 (by norm_num)
    (hc.1.mapsTo.mono_left (Icc_subset_Icc_right h1.2))
  have e2 := hc.piece (U' := U) (r := 1 / 2) (r' := 1) h1 (by simp) (by norm_num)
    (hc.1.mapsTo.mono_left (Icc_subset_Icc_left h1.1))
  rw [hc.1.left] at e1
  rw [hc.1.right] at e2
  exact ⟨_, TransGen.tail' hb ⟨_, e1⟩, .single ⟨_, e2⟩⟩

/-- The relation `≪` is open in the two points together. -/
theorem Chron.eventually_prod [BoundarylessManifold I X] (hV : g.IsTimeOrientation V) {U : Set X} (hU : IsOpen U)
    {y z : X} (h : g.Chron V U y z) : ∀ᶠ q : X × X in 𝓝 (y, z), g.Chron V U q.1 q.2 := by
  obtain ⟨w, h1, h2⟩ := h.exists_between
  exact Filter.mem_of_superset (prod_mem_nhds ((isOpen_chron_left hV hU w).mem_nhds h1)
    ((isOpen_chron_right hV hU w).mem_nhds h2)) fun q hq => TransGen.trans hq.1 hq.2

/-- The last entry of an arc in the open set `B`. -/
theorem IsTimelikeArc.last_entry {B C W : Set X} (hB : IsOpen B) (hC : IsClosed C) (hBC : B ⊆ C) (hCW : C ⊆ W)
    {c : ℝ → X} {x b : X} (hc : g.IsTimelikeArc V univ c x b) (hb : b ∈ B) :
    (x ∈ B ∧ g.Chron V W x b) ∨ ∃ y ∈ C \ B, (x = y ∨ g.Chron V univ x y) ∧ g.Chron V W y b := by
  have hcc := hc.1.contMDiffOn.continuousOn
  by_cases hall : MapsTo c (Icc 0 1) B
  · refine .inl ⟨hc.1.left ▸ hall (by simp), ?_⟩
    have := hc.piece (U' := W) (r := 0) (r' := 1) (by simp) (by simp) one_pos (hall.mono_right (hBC.trans hCW))
    rw [hc.1.left, hc.1.right] at this
    exact .single ⟨_, this⟩
  · have hcl : IsClosed (Icc (0 : ℝ) 1 ∩ c ⁻¹' Bᶜ) := hcc.preimage_isClosed_of_isClosed isClosed_Icc hB.isClosed_compl
    have hne : (Icc (0 : ℝ) 1 ∩ c ⁻¹' Bᶜ).Nonempty := by
      simp only [MapsTo, not_forall] at hall
      obtain ⟨s, hs, h⟩ := hall
      exact ⟨s, hs, h⟩
    obtain ⟨s₀, ⟨hs₀, hsB⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset hcl inter_subset_left).exists_isGreatest hne
    have hs1 : s₀ < 1 := lt_of_le_of_ne hs₀.2 fun h => hsB (by rw [h, hc.1.right]; exact hb)
    have hin : ∀ s ∈ Ioc s₀ 1, c s ∈ B := fun s hs => by
      by_contra hn
      exact absurd (hmax ⟨⟨hs₀.1.trans hs.1.le, hs.2⟩, hn⟩) (not_le.2 hs.1)
    have hyC : c s₀ ∈ C := by
      have h1 : Tendsto c (𝓝[Ioc s₀ 1] s₀) (𝓝 (c s₀)) :=
        (hcc s₀ hs₀).mono_left (nhdsWithin_mono _ fun s hs => ⟨hs₀.1.trans hs.1.le, hs.2⟩)
      haveI : (𝓝[Ioc s₀ 1] s₀).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT hs1]; infer_instance
      exact hC.mem_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun s hs => hBC (hin s hs))
    refine .inr ⟨c s₀, ⟨hyC, hsB⟩, ?_, ?_⟩
    · rcases hs₀.1.eq_or_lt with h | h
      · rw [← h, hc.1.left]; exact .inl rfl
      · have := hc.piece (U' := univ) (r := 0) (r' := s₀) (by simp) hs₀ h (mapsTo_univ _ _)
        rw [hc.1.left] at this
        exact .inr (.single ⟨_, this⟩)
    · have := hc.piece (U' := W) (r := s₀) (r' := 1) hs₀ (by simp) hs1 fun s hs => by
        rcases hs.1.eq_or_lt with h | h
        · rw [← h]; exact hCW hyC
        · exact hCW (hBC (hin s ⟨h, hs.2⟩))
      rw [hc.1.right] at this
      exact .single ⟨_, this⟩

/-! ### § 2. The comparison of the pasts -/

/-- **The pasts for `g` are, off a neighbourhood `U` of `p`, in the pasts for a wider metric `g′`**, uniformly near `p`:
`I⁻_g(q) ⊆ I⁻_{g′}(q′) ∪ U` for all `q`, `q′` near `p`. No countability, no causality condition. -/
theorem exists_nhds_past_subset [FiniteDimensional ℝ E] [BoundarylessManifold I X] [T2Space X]
    (hV : g.IsTimeOrientation V) (h : g ≺ g') (p : X) {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ N ∈ 𝓝 p, ∀ q ∈ N, ∀ q' ∈ N, {x | g.Chron V univ x q} ⊆ {x | g'.Chron V univ x q'} ∪ U := by
  haveI : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨W, K, hW, hpW, hWU, hWs, hK, -, hchord, hback⟩ := exists_local_cone hV h p hU
  obtain ⟨C, hC, hpC, hCW⟩ := exists_compact_subset hW hpW
  have hV' := h.isTimeOrientation hV
  have hcont : ∀ x ∈ W, ContinuousAt (extChartAt I p) x := fun x hx => continuousAt_extChartAt' (hWs hx)
  have key : ∀ᶠ q : X × X in 𝓝 (p, p), ∀ y ∈ C \ interior C, extChartAt I p q.1 - extChartAt I p y ∈ K →
      g'.Chron V univ y q.2 := by
    refine (hC.diff isOpen_interior).eventually_forall_of_forall_eventually fun y hy => ?_
    by_cases hyK : extChartAt I p p - extChartAt I p y ∈ K
    · have h1 : g'.Chron V univ y p := (hback y (hCW hy.1) p hpW hyK fun h => hy.2 (h ▸ hpC)).mono (subset_univ _)
      have t : Tendsto (fun z : (X × X) × X => (z.2, z.1.2)) (𝓝 ((p, p), y)) (𝓝 (y, p)) :=
        Continuous.tendsto (by fun_prop) _
      exact (t.eventually (h1.eventually_prod hV' isOpen_univ)).mono fun _ hz _ => hz
    · have t : Tendsto (fun z : (X × X) × X => extChartAt I p z.1.1 - extChartAt I p z.2) (𝓝 ((p, p), y))
          (𝓝 (extChartAt I p p - extChartAt I p y)) :=
        ((hcont p hpW).tendsto.comp (Continuous.tendsto (f := fun z : (X × X) × X => z.1.1) (by fun_prop) _)).sub
          ((hcont y (hCW hy.1)).tendsto.comp (Continuous.tendsto (f := fun z : (X × X) × X => z.2) (by fun_prop) _))
      exact (t.eventually (hK.isOpen_compl.mem_nhds hyK)).mono fun _ hz hz' => absurd hz' hz
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 (by simpa only [nhds_prod_eq] using key)
  refine ⟨{q | P q ∧ Q q} ∩ interior C, inter_mem (hP.and hQ) (isOpen_interior.mem_nhds hpC), fun q hq q' hq' x hx => ?_⟩
  have hexit : (x ∈ interior C ∧ g.Chron V W x q) ∨
      ∃ y ∈ C \ interior C, (x = y ∨ g.Chron V univ x y) ∧ g.Chron V W y q := by
    induction hx using TransGen.head_induction_on with
    | single h => obtain ⟨c, hc⟩ := h; exact hc.last_entry isOpen_interior hC.isClosed interior_subset hCW hq.2
    | head h' _ ih =>
      obtain ⟨c, hc⟩ := h'
      rcases ih with ⟨hb, hbq⟩ | ⟨y, hy, hby, hyq⟩
      · rcases hc.last_entry isOpen_interior hC.isClosed interior_subset hCW hb with ⟨h1, h2⟩ | ⟨y, hy, h1, h2⟩
        · exact .inl ⟨h1, h2.trans hbq⟩
        · exact .inr ⟨y, hy, h1, h2.trans hbq⟩
      · refine .inr ⟨y, hy, .inr ?_, hyq⟩
        rcases hby with rfl | hby
        · exact .single ⟨c, hc⟩
        · exact TransGen.head ⟨c, hc⟩ hby
  rcases hexit with ⟨h1, -⟩ | ⟨y, hy, hxy, hyq⟩
  · exact .inr (hWU (hCW (interior_subset h1)))
  · have h2 := hPQ hq.1.1 hq'.1.2 y hy (hchord _ _ hyq)
    refine .inl ?_
    rcases hxy with rfl | hxy
    · exact h2
    · exact (TransGen.mono (fun _ _ ⟨c, hc⟩ => ⟨c, h.isTimelikeArc hV hc.1⟩) hxy).trans h2

/-! ### § 3. The family `g_a = (1 − a) g + a g′` -/

/-- `g ≺ (1 − a) g + a g′` for `0 < a`. -/
theorem dominates_mix (h : g ≺ g') {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (h0 : 0 < a) : g ≺ mix h a ha := fun x v hv =>
  mix_dominates h (a := 0) (by simp) ha h0 x v ⟨hv.1, by rw [mix_val]; simpa using hv.2⟩

/-- `(1 − a) g + a g′ ≺ g′` for `a < 1`. -/
theorem mix_dominates_right (h : g ≺ g') {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (h1 : a < 1) : mix h a ha ≺ g' :=
  fun x v hv => by
  have := mix_dominates h ha (b := 1) (by simp) h1 x v hv
  unfold IsTimelike at this ⊢
  rw [mix_val] at this
  simpa using this

/-- `(g_a, V)` is time-oriented. -/
theorem mix_isTimeOrientation (h : g ≺ g') (hV : g.IsTimeOrientation V) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (mix h a ha).IsTimeOrientation V := by
  refine ⟨hV.continuous, fun x => ?_⟩
  have h1 : g.val x (V x) (V x) < 0 := hV.timelike x
  have h2 : g'.val x (V x) (V x) < 0 := h x _ (hV.timelike x).isCausal
  show (mix h a ha).val x (V x) (V x) < 0
  rw [mix_val]
  rcases ha.1.eq_or_lt with h0 | h0
  · rw [← h0]; linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (neg_nonneg.2 h1.le), mul_pos h0 (neg_pos.2 h2)]

/-- `≪` passes to a wider metric. -/
theorem Dominates.chron (h : g ≺ g') (hV : g.IsTimeOrientation V) {U : Set X} {y z : X} (hyz : g.Chron V U y z) :
    g'.Chron V U y z :=
  TransGen.mono (fun _ _ ⟨c, hc⟩ => ⟨c, h.isTimelikeArc hV hc.1⟩) hyz

/-- **The past of `p` for `g_a`**, `a` brought into `[0, 1]`: the points `x` with `x ≪ p` for `(1 − a) g + a g′`. -/
def mixPast (h : g ≺ g') (V : ∀ x : X, TangentSpace I x) (a : ℝ) (p : X) : Set X :=
  {x | (mix h (projIcc 0 1 zero_le_one a) (projIcc (0 : ℝ) 1 zero_le_one a).2).Chron V univ x p}

theorem mixPast_of_mem (h : g ≺ g') {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (p : X) :
    mixPast h V a p = {x | (mix h a ha).Chron V univ x p} := by
  have key : ∀ (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1), b = a → mix h b hb = mix h a ha := by rintro _ _ rfl; rfl
  rw [mixPast, key _ _ (congrArg Subtype.val (projIcc_of_mem zero_le_one ha))]

theorem isOpen_mixPast [BoundarylessManifold I X] (h : g ≺ g') (hV : g.IsTimeOrientation V) (a : ℝ) (p : X) :
    IsOpen (mixPast h V a p) :=
  isOpen_chron_left (mix_isTimeOrientation h hV _) isOpen_univ p

/-- The pasts increase with `a`. -/
theorem mixPast_mono (h : g ≺ g') (hV : g.IsTimeOrientation V) (p : X) : Monotone fun a => mixPast h V a p := by
  intro a b hab x hx
  rcases (monotone_projIcc (zero_le_one' ℝ) hab).eq_or_lt with h1 | h1
  · simpa only [mixPast, h1] using hx
  · exact (mix_dominates h _ _ h1).chron (mix_isTimeOrientation h hV _) hx

/-! ### § 4. A finite measure without atoms, positive on the open sets -/

omit [IsManifold I ∞ X] in
/-- **On a second countable manifold of dimension `≥ 1`, without boundary, there is a finite Borel measure without atoms and
positive on the non-empty open sets**: the images of the Lebesgue measure by the charts at a dense sequence, added, and
made finite. -/
theorem exists_finite_noAtoms_measure [FiniteDimensional ℝ E] [Nontrivial E] [BoundarylessManifold I X] [T1Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ NoAtoms μ ∧ μ.IsOpenPosMeasure := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, inferInstance, ⟨fun _ => rfl⟩, ⟨fun U _ hU => (hX.false hU.some).elim⟩⟩
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  let e : ℕ → PartialEquiv X E := fun n => extChartAt I (denseSeq X n)
  let W : ℕ → Set E := fun n => interior (e n).target
  let ν : ℕ → Measure X := fun n => (Measure.addHaar.restrict (W n)).map (e n).symm
  have ht : ∀ n, IsOpen (W n) := fun n => isOpen_interior
  have hcs : ∀ n, ContinuousOn (e n).symm (W n) := fun n => (continuousOn_extChartAt_symm _).mono interior_subset
  have hm : ∀ n, AEMeasurable (e n).symm (Measure.addHaar.restrict (W n)) := fun n =>
    (hcs n).aemeasurable (ht n).measurableSet
  have hsf : SFinite (Measure.sum ν) := inferInstance
  refine ⟨(Measure.sum ν).toFinite, inferInstance, ⟨fun p => ?_⟩, ⟨fun U hU hne => ?_⟩⟩
  · refine toFinite_absolutelyContinuous _ ?_
    rw [Measure.sum_apply _ (measurableSet_singleton p), ENNReal.tsum_eq_zero]
    intro n
    rw [Measure.map_apply_of_aemeasurable (hm n) (measurableSet_singleton p), Measure.restrict_apply' (ht n).measurableSet]
    refine measure_mono_null (t := {e n p}) (fun y hy => ?_) (measure_singleton _)
    have h1 : (e n).symm y = p := hy.1
    rw [mem_singleton_iff, ← h1, (e n).right_inv (interior_subset hy.2)]
  · intro h0
    have h1 := absolutelyContinuous_toFinite (Measure.sum ν) h0
    obtain ⟨n, hn⟩ := (denseRange_denseSeq X).exists_mem_open hU hne
    rw [Measure.sum_apply _ hU.measurableSet, ENNReal.tsum_eq_zero] at h1
    have h2 := h1 n
    rw [Measure.map_apply_of_aemeasurable (hm n) hU.measurableSet, Measure.restrict_apply' (ht n).measurableSet,
      inter_comm] at h2
    refine (((hcs n).isOpen_inter_preimage (ht n) hU).measure_pos
      Measure.addHaar ⟨e n (denseSeq X n), (I.isInteriorPoint_iff (x := denseSeq X n)).1
        BoundarylessManifold.isInteriorPoint, ?_⟩).ne' h2
    show (e n).symm (e n _) ∈ U
    rwa [(e n).left_inv (mem_extChartAt_source _)]

/-! ### § 5. Hawking's average -/

section Average

variable [MeasurableSpace X]

/-- **Hawking's average**: `T(p) = ∫₀¹ μ(I⁻_a(p)) da`, `I⁻_a(p)` the past of `p` for `(1 − a) g + a g′`. -/
def hawkingTime (h : g ≺ g') (V : ∀ x : X, TangentSpace I x) (μ : Measure X) (p : X) : ℝ :=
  ∫ a in (0 : ℝ)..1, μ.real (mixPast h V a p)

variable {μ : Measure X} [IsFiniteMeasure μ]

theorem monotone_measure_mixPast (h : g ≺ g') (hV : g.IsTimeOrientation V) (p : X) :
    Monotone fun a => μ.real (mixPast h V a p) :=
  fun _ _ hab => measureReal_mono (mixPast_mono h hV p hab)

/-- For `a ∈ (0, 1)` where `a ↦ μ(I⁻_a(p))` has no jump, `q ↦ μ(I⁻_a(q))` is continuous at `p`. -/
theorem continuousAt_measure_mixPast [FiniteDimensional ℝ E] [BoundarylessManifold I X] [T2Space X]
    [FirstCountableTopology X] [OpensMeasurableSpace X] [NoAtoms μ] (h : g ≺ g') (hV : g.IsTimeOrientation V) {p : X}
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hc : ContinuousAt (fun a => μ.real (mixPast h V a p)) a) :
    ContinuousAt (fun q => μ.real (mixPast h V a q)) p := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  -- a neighbourhood of `p` of small measure
  obtain ⟨U, hU, hμU⟩ : ∃ U ∈ 𝓝 p, μ.real U < ε / 2 := by
    obtain ⟨B, hB, hBo⟩ := (nhds_basis_opens p).exists_antitone_subbasis
    have h1 : ⋂ n, B n = {p} := by
      refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 (mem_iInter.2 fun n => (hB n).1))
      by_contra hne
      obtain ⟨n, -, hn⟩ := hBo.1.mem_iff.1 (isOpen_compl_singleton.mem_nhds (show p ∈ ({x} : Set X)ᶜ from fun h => hne h.symm))
      exact hn (mem_iInter.1 hx n) rfl
    have h2 := tendsto_measure_iInter_atTop (μ := μ) (s := B) (fun n => (hB n).2.measurableSet.nullMeasurableSet) hBo.2
      ⟨0, measure_ne_top _ _⟩
    rw [h1, measure_singleton] at h2
    obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε)))).exists
    exact ⟨B n, (hB n).2.mem_nhds (hB n).1, (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hn⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (half_pos hε)
  obtain ⟨b, hab, hb⟩ := exists_between (lt_min (lt_add_of_pos_right a hδ) ha.2)
  obtain ⟨b', hb', hba⟩ := exists_between (max_lt (sub_lt_self a hδ) ha.1)
  rw [lt_min_iff] at hb
  rw [max_lt_iff] at hb'
  have e1 := abs_lt.1 (hδ' (x := b) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
  have e2 := abs_lt.1 (hδ' (x := b') (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
  have ia : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1.le, ha.2.le⟩
  have ib : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hb.2.le⟩
  have ib' : b' ∈ Icc (0 : ℝ) 1 := ⟨hb'.2.le, by linarith⟩
  obtain ⟨N, hN, hN'⟩ := exists_nhds_past_subset (mix_isTimeOrientation h hV ia) (mix_dominates h ia ib hab) p hU
  obtain ⟨M, hM, hM'⟩ := exists_nhds_past_subset (mix_isTimeOrientation h hV ib') (mix_dominates h ib' ia hba) p hU
  filter_upwards [hN, hM] with q hq hq'
  have l1 : μ.real (mixPast h V a q) ≤ μ.real (mixPast h V b p) + μ.real U := by
    rw [mixPast_of_mem h ia, mixPast_of_mem h ib]
    exact (measureReal_mono (hN' q hq p (mem_of_mem_nhds hN))).trans (measureReal_union_le _ _)
  have l2 : μ.real (mixPast h V b' p) ≤ μ.real (mixPast h V a q) + μ.real U := by
    rw [mixPast_of_mem h ia, mixPast_of_mem h ib']
    exact (measureReal_mono (hM' p (mem_of_mem_nhds hM) q hq')).trans (measureReal_union_le _ _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-- **Hawking's average is continuous**, for every `g ≺ g′`: no causality condition is used. -/
theorem continuous_hawkingTime [FiniteDimensional ℝ E] [BoundarylessManifold I X] [T2Space X]
    [FirstCountableTopology X] [OpensMeasurableSpace X] [NoAtoms μ] (h : g ≺ g') (hV : g.IsTimeOrientation V) :
    Continuous (hawkingTime h V μ) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => μ.real univ) (.of_forall fun q =>
    (monotone_measure_mixPast h hV q).measurable.aestronglyMeasurable) (.of_forall fun q => .of_forall fun a _ => ?_)
    intervalIntegrable_const ?_
  · rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_mono (subset_univ _)
  · have h1 := (monotone_measure_mixPast (μ := μ) h hV p).countable_not_continuousAt.ae_notMem volume
    have h2 : ∀ᵐ a : ℝ, a ≠ 1 := by simp [ae_iff]
    filter_upwards [h1, h2] with a h1 h2 ha
    rw [uIoc_of_le zero_le_one] at ha
    exact continuousAt_measure_mixPast h hV ⟨ha.1, lt_of_le_of_ne ha.2 h2⟩ (not_not.1 h1)

/-- For `a ∈ (0, 1)`, `g′` chronological: `μ(I⁻_a(p)) < μ(I⁻_a(q))` when `p ≪ q` for `g_a`. The open set between `p` and `q`
is not empty and does not meet the past of `p`. -/
theorem measure_mixPast_lt [BoundarylessManifold I X] [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] (h : g ≺ g')
    (hV : g.IsTimeOrientation V) (hchr : g'.IsChronological) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {p q : X}
    (hpq : (mix h a ⟨ha.1.le, ha.2.le⟩).Chron V univ p q) : μ.real (mixPast h V a p) < μ.real (mixPast h V a q) := by
  have ia : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1.le, ha.2.le⟩
  have hVa := mix_isTimeOrientation h hV ia
  have hno := (GX.TimelikeCorners.isChronological_iff_chain hVa).1 ((mix_dominates_right h ia ha.2).isChronological hchr)
  set O : Set X := {x | (mix h a ia).Chron V univ p x} ∩ mixPast h V a q
  have hO : IsOpen O := (isOpen_chron_right hVa isOpen_univ p).inter (isOpen_mixPast h hV a q)
  have hne : O.Nonempty := by
    obtain ⟨w, h1, h2⟩ := hpq.exists_between
    exact ⟨w, h1, by rw [mixPast_of_mem h ia]; exact h2⟩
  have hdis : Disjoint (mixPast h V a p) O := by
    refine disjoint_left.2 fun x hx hx' => ?_
    rw [mixPast_of_mem h ia] at hx
    exact hno x (TransGen.trans hx hx'.1)
  have hsub : mixPast h V a p ∪ O ⊆ mixPast h V a q := by
    refine union_subset (fun x hx => ?_) inter_subset_right
    rw [mixPast_of_mem h ia] at hx ⊢
    exact TransGen.trans hx hpq
  have h1 := measureReal_mono (μ := μ) hsub
  rw [measureReal_union hdis hO.measurableSet] at h1
  have h2 : 0 < μ.real O := ENNReal.toReal_pos (hO.measure_pos μ hne).ne' (measure_ne_top _ _)
  linarith

/-- If `p ≪ q` for every metric wider than `g`, as at two points of a causal curve of `g`, light-like or not, then
`T(p) < T(q)`. -/
theorem hawkingTime_lt [BoundarylessManifold I X] [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] (h : g ≺ g')
    (hV : g.IsTimeOrientation V) (hchr : g'.IsChronological) {p q : X}
    (hpq : ∀ m : LorentzMetric I X, g ≺ m → m.Chron V univ p q) : hawkingTime h V μ p < hawkingTime h V μ q := by
  have hi : ∀ x, IntervalIntegrable (fun a => μ.real (mixPast h V a x)) volume 0 1 := fun x =>
    (monotone_measure_mixPast h hV x).intervalIntegrable
  rw [← sub_pos, hawkingTime, hawkingTime, ← intervalIntegral.integral_sub (hi q) (hi p)]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on ((hi q).sub (hi p))
    (fun a ha => sub_pos.2 (measure_mixPast_lt h hV hchr ha (hpq _ (dominates_mix h _ ha.1)))) zero_lt_one

/-- **Hawking's average is a time function** of `(g, V)`, for `g ≺ g′` and `g′` chronological. -/
theorem isTimeFunction_hawkingTime [FiniteDimensional ℝ E] [BoundarylessManifold I X] [T2Space X]
    [FirstCountableTopology X] [OpensMeasurableSpace X] [NoAtoms μ] [μ.IsOpenPosMeasure] (h : g ≺ g')
    (hV : g.IsTimeOrientation V) (hchr : g'.IsChronological) : g.IsTimeFunction V (hawkingTime h V μ) :=
  ⟨continuous_hawkingTime h hV, fun _ _ hc _ hr _ hr' hne => hawkingTime_lt h hV hchr fun _ hm => hc.chron hm hr hr' hne⟩

end Average

/-! ### § 6. Stably causal ⇒ time function -/

/-- **A stably causal, time-oriented metric has a time function** (l.2394–2396, the « if »): `X` a Hausdorff, second countable
smooth manifold without boundary, of finite dimension; « time function » as in DEC-340 (a), continuous and strictly
increasing along the causal curves. -/
theorem IsStablyCausal.exists_isTimeFunction [FiniteDimensional ℝ E] [BoundarylessManifold I X] [T2Space X]
    [SecondCountableTopology X] (hg : g.IsStablyCausal) (hV : g.IsTimeOrientation V) :
    ∃ T : X → ℝ, g.IsTimeFunction V T := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · exact ⟨fun _ => 0, continuous_const, fun _ c _ r _ _ _ _ => (hX.false (c r)).elim⟩
  obtain ⟨g', h, hchr⟩ := hg
  haveI : Nontrivial E := g.nontrivial x
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ, h1, h2, h3⟩ := exists_finite_noAtoms_measure (I := I) (X := X)
  exact ⟨hawkingTime h V μ, isTimeFunction_hawkingTime h hV hchr⟩

/-- The same with room: the time function is one of a stably causal metric `m` wider than `g`, so of all the metrics
between. For « stably causal ⇒ smooth time function » the smoothing can start from it; for « time function ⇒ stably causal »
it cannot, a time function of `g` alone being given there. -/
theorem IsStablyCausal.exists_dominates_isTimeFunction [FiniteDimensional ℝ E] [BoundarylessManifold I X] [T2Space X]
    [SecondCountableTopology X] (hg : g.IsStablyCausal) (hV : g.IsTimeOrientation V) :
    ∃ m : LorentzMetric I X, g ≺ m ∧ m.IsStablyCausal ∧ ∃ T : X → ℝ, m.IsTimeFunction V T := by
  obtain ⟨g', h, hchr⟩ := hg
  obtain ⟨m, h1, h2⟩ := h.exists_between
  have hm : m.IsStablyCausal := ⟨g', h2, hchr⟩
  exact ⟨m, h1, hm, hm.exists_isTimeFunction (h1.isTimeOrientation hV)⟩

/-- In relations: `T x < T y` for `x ≤ y`, `x ≠ y`, for the Causality `γ` of `(g, V)`. -/
theorem IsStablyCausal.exists_isStrictTime [FiniteDimensional ℝ E] [BoundarylessManifold I X] [T2Space X]
    [SecondCountableTopology X] (hg : g.IsStablyCausal) (hV : g.IsTimeOrientation V) {γ : Causal.Causality X}
    (hγ : g.IsCausalityOf V γ) : ∃ T : X → ℝ, IsStrictTime γ T :=
  (hg.exists_isTimeFunction hV).imp fun _ hT => hT.isStrictTime hV hγ

end LorentzMetric

/-! ### § 7. An instance: the plane -/

open LorentzMetric in
/-- All the hypotheses at once: the plane `x² − t²`, `V = ∂_t`, with the wider metric `x² − 2t²`; for some finite measure
Hawking's average itself is a time function. The `μ` of the proof is that of `exists_finite_noAtoms_measure`, without atoms and
positive on the open sets; the statement does not repeat it. -/
theorem plane_hawkingTime : ∃ (h : (plane 1 one_pos).Dominates (plane 2 two_pos)) (μ : Measure (ℝ × ℝ)),
    IsFiniteMeasure μ ∧ (plane 2 two_pos).IsChronological ∧
      (plane 1 one_pos).IsTimeFunction (fun _ ↦ ((1 : ℝ), (0 : ℝ))) (hawkingTime h (fun _ ↦ ((1 : ℝ), (0 : ℝ))) μ) := by
  have h := (plane_dominates_iff one_pos two_pos).2 one_lt_two
  obtain ⟨μ, h1, h2, h3⟩ := exists_finite_noAtoms_measure (I := 𝓘(ℝ, ℝ × ℝ)) (X := ℝ × ℝ)
  exact ⟨h, μ, h1, plane_isChronological 2 two_pos,
    isTimeFunction_hawkingTime h (plane_isTimeOrientation 1 one_pos) (plane_isChronological 2 two_pos)⟩

/-- The general theorem at the plane `x² − a t²`. -/
theorem plane_exists_isTimeFunction (a : ℝ) (ha : 0 < a) :
    ∃ T : ℝ × ℝ → ℝ, (plane a ha).IsTimeFunction (fun _ ↦ ((1 : ℝ), (0 : ℝ))) T :=
  (plane_isStablyCausal a ha).exists_isTimeFunction (plane_isTimeOrientation a ha)

/-- The comparison of the pasts, at the plane: `x² − t²` and `x² − 2t²`, near the origin. -/
theorem plane_pasts {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 (0 : ℝ × ℝ)) : ∃ N ∈ 𝓝 (0 : ℝ × ℝ), ∀ q ∈ N, ∀ q' ∈ N,
    {x | (plane 1 one_pos).Chron (fun _ ↦ ((1 : ℝ), (0 : ℝ))) univ x q} ⊆
      {x | (plane 2 two_pos).Chron (fun _ ↦ ((1 : ℝ), (0 : ℝ))) univ x q'} ∪ U :=
  LorentzMetric.exists_nhds_past_subset (plane_isTimeOrientation 1 one_pos)
    ((plane_dominates_iff one_pos two_pos).2 one_lt_two) 0 hU

end GX.MetricDomination
