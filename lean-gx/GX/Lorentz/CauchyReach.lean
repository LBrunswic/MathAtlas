import GX.Lorentz.CauchySmoothing
import GX.Lorentz.CauchyClass
import GX.Lorentz.ParticleCausalLocal

/-!
# BBS § 6: under and above every point of a globally hyperbolic particle spacetime there is a Cauchy surface

Target `T-bbs-s6-cauchy-reach` (`roadmap/roadmap.toml`, paper `bbs`; route `papers/bbs/NOTES-3+1.md` N70 § 1),
points (1) to (3). No label of the ledger is certified here; `bbsprop:extension2` is the subject of
`GX.Lorentz.CauchyGloballyHyperbolic`, which rests on this file. **0 `sorry`**, standard axioms only.

`C` is a Causality on a Hausdorff, second countable `M`, causally arc-connected, with a static chart at every
point (`LocalInputs`). « Cauchy » is « achronal, met exactly once by every inextensible causal curve », smooth or
not (`IsRoughCauchy`).

## Main declarations

* **`exists_local_min`** (`exists_local_max` in the reversed time), point (1), the descent. `B` closed in
  `I⁺(S)`, `z ∈ B`: there are `q ∈ B`, `q ≤ z`, and an open `N ∋ q` with no other point of `B` before `q` in `N`.
  Otherwise go down from `z` inside `B`, using for ever each of countably many boxes that cover `M`, each time to
  a lowest point in the box. The curve so made has no limit, so it reaches `S`, and it stays in `B`: absurd. Only
  the relation `≤_N` is used, hence no strong causality.
* `cauchy_of_past`: the frontier of an open `P` is Cauchy if `x ≤ y`, `y ∈ closure P` give `x = y` or `x ∈ P`, and
  every inextensible causal curve has a point in `P` and a point off `P`.
* **`sup_cauchy`**, **`raise`**, point (2): the frontier of `I⁻(S) ∪ I⁻(S')`, and that of `I⁻(S)` with a cone of slope
  `k < 1` of a static chart added, whose bottom disc is in `I⁻(S)`.
* **`exists_isRoughCauchy_above`**, **`exists_isRoughCauchy_below`**, point (3): the points under some Cauchy
  surface form an open set, which has no lowest missing point by (2), hence misses no point by (1).

## Hypothesis checklist

| the target | here |
|---|---|
| `M` Hausdorff, second countable | ✓ |
| `C` causally arc-connected, locally static | ✓ `LocalInputs` |
| `C` with push-up, pushable | ⚠ weakened: not asked, they follow (`LocalInputs.pushUp`, `LocalInputs.isPushable`) |
| `S` achronal, met exactly once by every inextensible causal curve | ✓ `IsRoughCauchy` |

## SCOPE (disclosed)

* The surfaces found are rough, and nothing is said of their regularity: they are frontiers.
  `GX.CauchySmoothing.exists_isSmoothCauchySurfaceFor` makes them smooth off the lines.
* Nothing is imported from the scaffold of lean-causal. One lemma has there a mirror image, with another proof:
  `exists_curve_of_chain`, which joins given curves end to end, is `exists_causalCurveIn_univ_of_chain`
  (`CausalScaffold/GerochEquiv.lean`) in the reversed time. One of the two goes when the packages merge.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin,
through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open GX.SlicePush GX.SlicePushOff GX.CauchyTrap GX.SingularChartStructure

namespace GX.CauchyReach

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M}

/-! ## 0. What is asked of the Causality, and rough Cauchy surfaces -/

/-- **What is asked of the Causality**: causal arc-connectedness, and a static chart at every point. Push-up and
« pushable » follow (`LocalInputs.pushUp`, `LocalInputs.isPushable`). Symmetric in time. -/
structure LocalInputs (C : Causal.Causality M) : Prop where
  /-- Two points related in an open set are joined there by a causal curve. -/
  arc : C.CausallyArcConnected
  /-- Every point has a chart onto an open set of a static spacetime `ℝ × X`. -/
  static : IsLocStatic C

namespace LocalInputs

theorem dual (G : LocalInputs C) : LocalInputs C.dual :=
  ⟨Causal.Causality.dual_causallyArcConnectedOn.2 G.arc, G.static.dual⟩

theorem pushUp (G : LocalInputs C) : C.PushUp :=
  G.arc.pushUp_of_locallyPushUp fun x => by
    obtain ⟨X, _, _, _, e, hx, he⟩ := G.static x
    exact ⟨Causal.chartSource e, hx, E0LM.pushUpOn_of_chartIso he Causal.staticCausality.pushUp⟩

theorem isPushable [T2Space M] (G : LocalInputs C) : GX.CylindricalRetract.IsPushable C :=
  GX.CylindricalRetract.LocStatic.isPushable G.static

end LocalInputs

/-- **A Cauchy surface, smooth or not**: achronal, and met exactly once by every inextensible causal curve. For a
Hausdorff, second countable particle structure these are the sets of `GX.CauchySmoothing.IsTopCauchySurfaceFor`
(`GX.CauchySmoothing.isTopCauchySurfaceFor_iff`). -/
def IsRoughCauchy (C : Causal.Causality M) (S : Set M) : Prop := C.IsAchronal S ∧ C.IsCauchySurface S

theorem IsRoughCauchy.dual {S : Set M} (h : IsRoughCauchy C S) : IsRoughCauchy C.dual S :=
  ⟨fun x hx y hy hxy => h.1 y hy x hx hxy, Causal.Causality.dual_isCauchySurfaceOn.2 h.2⟩

theorem isRoughCauchy_dual_iff {S : Set M} : IsRoughCauchy C.dual S ↔ IsRoughCauchy C S :=
  ⟨fun h => ⟨fun x hx y hy hxy => h.1 y hy x hx hxy, Causal.Causality.dual_isCauchySurfaceOn.1 h.2⟩,
    IsRoughCauchy.dual⟩

/-! ## 1. Sides, and a criterion for a frontier to be Cauchy -/

/-- **The sides of a rough Cauchy surface**: `M = I⁻(S) ∪ S ∪ I⁺(S)`, disjoint, `I^±(S)` open. -/
theorem sides [T2Space M] [SecondCountableTopology M] (G : LocalInputs C) {S : Set M} (h : IsRoughCauchy C S) :
    C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S = univ ∧ IsSided C S (C.Iminus ⊤ S) (C.Iplus ⊤ S) :=
  ⟨union_eq_univ G.arc G.pushUp G.static h.2, isSided G.arc G.pushUp G.static h.2 h.1⟩


/-- A strict past set, entered and left by every inextensible curve, has a Cauchy frontier. -/
theorem cauchy_of_past {P : Set M} (hP : IsOpen P)
    (hst : ∀ x y, C.le ⊤ x y → y ∈ closure P → x = y ∨ x ∈ P)
    (hin : ∀ I c, C.Inextensible ⊤ I c → (∃ s ∈ I, c s ∈ P) ∧ ∃ s ∈ I, c s ∉ P) :
    IsRoughCauchy C (frontier P) := by
  have hac : C.IsAcausal (frontier P) := fun x hx y hy h => by
    rcases hst x y h hy.1 with h | h
    · exact h
    · exact absurd h (by rw [hP.frontier_eq] at hx; exact hx.2)
  refine ⟨fun x hx y hy h => ?_, fun I c hc => ?_⟩
  · obtain rfl := hac x hx y hy (C.le_of_lt h)
    obtain ⟨z, hz, hzP⟩ := mem_closure_iff.1 hx.1 _ (C.isOpen_lt_right ⊤ x) h
    have hxP : x ∈ P := by
      rcases hst x z (C.le_of_lt hz) (subset_closure hzP) with e | e
      · exact e ▸ hzP
      · exact e
    rw [hP.frontier_eq] at hx; exact hx.2 hxP
  · obtain ⟨⟨s, hs, hsP⟩, t, ht, htP⟩ := hin I c hc
    have hpre : IsPreconnected (c '' I) := by
      refine isPreconnected_of_forall_pair ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rcases le_total a b with h | h
      · exact ⟨c '' Icc a b, image_mono (hc.1.ordConnected.out ha hb), ⟨a, ⟨le_rfl, h⟩, rfl⟩,
          ⟨b, ⟨h, le_rfl⟩, rfl⟩, isPreconnected_Icc.image c (Causal.CurveOn.continuousOn C.isRelFamily_le (hc.1.curve a ha b hb))⟩
      · exact ⟨c '' Icc b a, image_mono (hc.1.ordConnected.out hb ha), ⟨a, ⟨h, le_rfl⟩, rfl⟩,
          ⟨b, ⟨le_rfl, h⟩, rfl⟩, isPreconnected_Icc.image c (Causal.CurveOn.continuousOn C.isRelFamily_le (hc.1.curve b hb a ha))⟩
    obtain ⟨z, hz, hzf⟩ : ((c '' I) ∩ frontier P).Nonempty := by
      by_contra hno
      have hsub : c '' I ⊆ P ∪ (closure P)ᶜ := fun z hz => by
        by_contra h
        simp only [mem_union, mem_compl_iff, not_or, not_not] at h
        exact hno ⟨z, hz, by rw [hP.frontier_eq]; exact ⟨h.2, h.1⟩⟩
      obtain ⟨z, -, h1, h2⟩ := hpre _ _ hP isClosed_closure.isOpen_compl hsub
        ⟨_, ⟨s, hs, rfl⟩, hsP⟩ ⟨_, ⟨t, ht, rfl⟩, (hsub ⟨t, ht, rfl⟩).resolve_left htP⟩
      exact h2 (subset_closure h1)
    refine ⟨z, ⟨hz, hzf⟩, ?_⟩
    rintro _ ⟨⟨a, ha, rfl⟩, haf⟩
    obtain ⟨b, hb, rfl⟩ := hz
    rcases le_total a b with h | h
    · exact hac _ haf _ hzf (hc.1.le_of_le ha hb h)
    · exact (hac _ hzf _ haf (hc.1.le_of_le hb ha h)).symm

/-- The closure of the past of a Cauchy surface adds at most the surface. -/
theorem closure_past [T2Space M] [SecondCountableTopology M] (G : LocalInputs C) {S : Set M} (h : IsRoughCauchy C S) :
    closure (C.Iminus ⊤ S) ⊆ C.Iminus ⊤ S ∪ S := by
  obtain ⟨hu, hs⟩ := sides G h
  refine closure_minimal subset_union_left ?_
  have : C.Iminus ⊤ S ∪ S = (C.Iplus ⊤ S)ᶜ := by
    ext z
    have hz : (z ∈ C.Iminus ⊤ S ∨ z ∈ S) ∨ z ∈ C.Iplus ⊤ S := by
      have := mem_univ z; rwa [← hu] at this
    refine ⟨fun h hF => h.elim (fun h => disjoint_left.1 hs.disjoint h hF)
      fun h => disjoint_left.1 hs.disjoint_future h hF, fun h => hz.resolve_right h⟩
  rw [this]; exact hs.isOpen_future.isClosed_compl

/-- An open past set with a Cauchy frontier is in the chronological past of its frontier. -/
theorem past_sub [T2Space M] [SecondCountableTopology M] (G : LocalInputs C) {P : Set M} (hP : IsOpen P)
    (hst : ∀ x y, C.le ⊤ x y → y ∈ closure P → x = y ∨ x ∈ P)
    (h : IsRoughCauchy C (frontier P)) : P ⊆ C.Iminus ⊤ (frontier P) := fun z hz => by
  obtain ⟨hu, -⟩ := sides G h
  have hzf : z ∉ frontier P := fun hf => by rw [hP.frontier_eq] at hf; exact hf.2 hz
  have := mem_univ z
  rw [← hu] at this
  rcases this with (h' | h') | ⟨s, hs, hsz⟩
  · exact h'
  · exact absurd h' hzf
  · rcases hst s z (C.le_of_lt hsz) (subset_closure hz) with e | e
    · exact absurd (e ▸ hs) hzf
    · rw [hP.frontier_eq] at hs; exact absurd e hs.2

/-! ## 2. The upper envelope, and the raising by a cone -/

/-- **The upper envelope of two Cauchy surfaces is one**: the frontier of `I⁻(S) ∪ I⁻(S')`, and this open
set is in its past. -/
theorem sup_cauchy [T2Space M] [SecondCountableTopology M] (G : LocalInputs C) {S S' : Set M} (h : IsRoughCauchy C S)
    (h' : IsRoughCauchy C S') :
    IsRoughCauchy C (frontier (C.Iminus ⊤ S ∪ C.Iminus ⊤ S')) ∧
      C.Iminus ⊤ S ∪ C.Iminus ⊤ S' ⊆ C.Iminus ⊤ (frontier (C.Iminus ⊤ S ∪ C.Iminus ⊤ S')) := by
  obtain ⟨hu, hs⟩ := sides G h
  obtain ⟨hu', hs'⟩ := sides G h'
  have harc := G.arc
  have ev : ∀ {S}, IsRoughCauchy C S → ∀ I c, C.Inextensible ⊤ I c →
      (∃ s ∈ I, c s ∈ C.Iminus ⊤ S) := fun {S} h I c hc => by
    obtain ⟨hu, hs⟩ := sides G h
    obtain ⟨_, ⟨⟨s, hs', rfl⟩, hsS⟩, huq⟩ := h.2 I c hc
    by_contra hno
    push Not at hno
    have hS' : ∀ s' ∈ I, s' ≤ s → c s' = c s := fun s' h1 h2 => by
      rcases hs.past _ _ (hc.1.le_of_le h1 hs' h2) (Or.inl hsS) with e | e
      · exact e
      · exact absurd e (hno s' h1)
    obtain ⟨q, hq⟩ := G.static.dual.exists_lt (c s)
    refine hc.2 (extensible_of_le_past harc (isCausal_of_isSided harc h.2 hs) hc.1
      (p := c s) (q := q) (C.le_of_lt hq) ?_ fun N hN => ⟨s, hs', fun s' h1 h2 => ?_⟩)
    · rintro rfl
      exact hs.isAchronal _ hsS _ hsS hq
    · rw [hS' s' h1 h2]; exact C.le_refl hN
  have hst : ∀ x y, C.le ⊤ x y → y ∈ closure (C.Iminus ⊤ S ∪ C.Iminus ⊤ S') →
      x = y ∨ x ∈ C.Iminus ⊤ S ∪ C.Iminus ⊤ S' := fun x y hxy hy => by
    rw [closure_union] at hy
    rcases hy with hy | hy
    · exact (hs.past x y hxy ((closure_past G h hy).symm)).imp_right Or.inl
    · exact (hs'.past x y hxy ((closure_past G h' hy).symm)).imp_right Or.inr
  have main := cauchy_of_past
    (C.isOpen_Iminus.union C.isOpen_Iminus) hst fun I c hc => ⟨?_, ?_⟩
  · exact ⟨main, past_sub G (C.isOpen_Iminus.union C.isOpen_Iminus) hst main⟩
  · obtain ⟨s, hs, h1⟩ := ev h I c hc; exact ⟨s, hs, Or.inl h1⟩
  · obtain ⟨_, ⟨⟨a, ha, rfl⟩, haS⟩, -⟩ := h.2 I c hc
    obtain ⟨_, ⟨⟨b, hb, rfl⟩, hbS⟩, -⟩ := h'.2 I c hc
    rcases le_total a b with hab | hab
    · refine ⟨b, hb, fun hP => hP.elim (fun hP => ?_) fun hP => disjoint_left.1 hs'.disjoint_past hP hbS⟩
      rcases hs.le_mem (hc.1.le_of_le ha hb hab) (Or.inl haS) with e | e
      · exact disjoint_left.1 hs.disjoint_past hP e
      · exact disjoint_left.1 hs.disjoint hP e
    · refine ⟨a, ha, fun hP => hP.elim (fun hP => disjoint_left.1 hs.disjoint_past hP haS) fun hP => ?_⟩
      rcases hs'.le_mem (hc.1.le_of_le hb ha hab) (Or.inl hbS) with e | e
      · exact disjoint_left.1 hs'.disjoint_past hP e
      · exact disjoint_left.1 hs'.disjoint hP e

/-- An inextensible causal curve has a point in the past of a Cauchy surface. -/
theorem enters [T2Space M] [SecondCountableTopology M] (G : LocalInputs C) {S : Set M} (h : IsRoughCauchy C S) {I : Set ℝ}
    {c : ℝ → M} (hc : C.Inextensible ⊤ I c) : ∃ s ∈ I, c s ∈ C.Iminus ⊤ S := by
  have harc := G.arc
  obtain ⟨hu, hs⟩ := sides G h
  obtain ⟨_, ⟨⟨s, hs', rfl⟩, hsS⟩, huq⟩ := h.2 I c hc
  by_contra hno
  push Not at hno
  have hS' : ∀ s' ∈ I, s' ≤ s → c s' = c s := fun s' h1 h2 => by
    rcases hs.past _ _ (hc.1.le_of_le h1 hs' h2) (Or.inl hsS) with e | e
    · exact e
    · exact absurd e (hno s' h1)
  obtain ⟨q, hq⟩ := G.static.dual.exists_lt (c s)
  refine hc.2 (extensible_of_le_past harc (isCausal_of_isSided harc h.2 hs) hc.1
    (p := c s) (q := q) (C.le_of_lt hq) ?_ fun N hN => ⟨s, hs', fun s' h1 h2 => ?_⟩)
  · rintro rfl
    exact hs.isAchronal _ hsS _ hsS hq
  · rw [hS' s' h1 h2]; exact C.le_refl hN

/-- **Raising a Cauchy surface by a cone in a static chart.** `e` a static chart onto a part of `ℝ × X`, `0 < k < 1`;
the cone `{β < t, t + k d(y, a) < τ}`, small in the chart, has its bottom disc `{t = β, k d(y, a) ≤ τ − β}` in
`I⁻(S)`. Then the frontier of `I⁻(S) ∪ cone` is a Cauchy surface, and `I⁻(S) ∪ cone` is in its past. -/
theorem raise [T2Space M] [SecondCountableTopology M] (G : LocalInputs C) {S : Set M} (h : IsRoughCauchy C S)
    {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] [LocallyCompactSpace X]
    {e : OpenPartialHomeomorph M (ℝ × X)} (he : Causal.ChartIso C (Causal.staticCausality X) e)
    {a : X} {β τ k r : ℝ} (hk0 : 0 < k) (hk : k < 1) (hβ : β < τ)
    (hr : IsCompact (closedBall (β, a) r)) (hrt : closedBall (β, a) (4 * r) ⊆ e.target)
    (h1 : τ - β ≤ r) (h2 : τ - β ≤ k * r)
    (hB : ∀ y, k * dist y a ≤ τ - β → e.symm (β, y) ∈ C.Iminus ⊤ S) :
    IsRoughCauchy C
      (frontier (C.Iminus ⊤ S ∪ e.symm '' {p | β < p.1 ∧ p.1 + k * dist p.2 a < τ})) ∧
    C.Iminus ⊤ S ∪ e.symm '' {p | β < p.1 ∧ p.1 + k * dist p.2 a < τ} ⊆ C.Iminus ⊤
      (frontier (C.Iminus ⊤ S ∪ e.symm '' {p | β < p.1 ∧ p.1 + k * dist p.2 a < τ})) := by
  have harc := G.arc
  obtain ⟨hu, hs⟩ := sides G h
  have hcaus := isCausal_of_isSided harc h.2 hs
  have hr0 : 0 < r := by linarith
  set W : Set (ℝ × X) := {p | β < p.1 ∧ p.1 + k * dist p.2 a < τ} with hW
  set K : Set (ℝ × X) := {p | β ≤ p.1 ∧ p.1 + k * dist p.2 a ≤ τ} with hK
  have hKb : K ⊆ closedBall (β, a) r := fun p hp => by
    have hd := dist_nonneg (x := p.2) (y := a)
    have h3 := mul_nonneg hk0.le hd
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [hp.1])]
    refine max_le (by linarith [hp.2]) ?_
    have : k * dist p.2 a ≤ k * r := by linarith [hp.1, hp.2]
    exact le_of_mul_le_mul_left this hk0
  have hKt : K ⊆ e.target := fun p hp => hrt (closedBall_subset_closedBall (by linarith) (hKb hp))
  have hf : Continuous fun p : ℝ × X => p.1 + k * dist p.2 a := by fun_prop
  have hKc : IsCompact K := hr.of_isClosed_subset
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le hf continuous_const)) hKb
  have hWK : W ⊆ K := fun p hp => ⟨hp.1.le, hp.2.le⟩
  have hWo : IsOpen W := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt hf continuous_const)
  have hKi : IsCompact (e.symm '' K) := hKc.image_of_continuousOn (e.continuousOn_symm.mono hKt)
  -- `K` at its bottom is in the past
  have hbot : ∀ p ∈ K, p.1 = β → e.symm p ∈ C.Iminus ⊤ S := fun p hp h0 => by
    have := hB p.2 (by linarith [hp.2])
    rwa [← h0] at this
  have hst : ∀ N : Opens M, N ≤ Causal.chartSource e → ∀ q q', C.le N q q' →
      dist (e q).2 (e q').2 ≤ (e q').1 - (e q).1 := by
    intro N hN q q' h
    have := (he N hN q (C.le_mem_left h) q' (C.le_mem_right h)).1.1 h
    rw [Causal.staticCausality.le_iff] at this
    exact this.dist_le
  -- a causal curve that ends in `K` and avoids the past stays in `K`
  have hdown : ∀ x y, C.le ⊤ x y → y ∈ e.symm '' K → x ∉ C.Iminus ⊤ S →
      x ∈ e.symm '' K ∧ dist (e x).2 (e y).2 ≤ (e y).1 - (e x).1 := by
    intro x y hxy hy hx
    obtain ⟨γ, hγ, g0, g1⟩ := (harc ⊤ le_rfl x y).1.1 hxy
    have hγP : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ C.Iminus ⊤ S := fun s hs' hP => hx (by
      have := hγ.le_of_le le_rfl hs'.1 hs'.2
      rw [g0] at this
      rcases hs.past _ _ this (Or.inr hP) with e | e
      · rw [e]; exact hP
      · exact e)
    have hcont : ContinuousOn γ (Icc 0 1) := Causal.CurveOn.continuousOn C.isRelFamily_le hγ
    have hin : Icc (0 : ℝ) 1 ⊆ {u | γ (1 - u) ∈ e.symm '' K} := by
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (by simpa [g1] using hy) ?_
      · have hc' : ContinuousOn (fun u : ℝ => γ (1 - u)) (Icc 0 1) :=
          hcont.comp (continuous_const.sub continuous_id).continuousOn fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
        rw [inter_comm]
        exact hc'.preimage_isClosed_of_isClosed isClosed_Icc hKi.isClosed
      · rintro u ⟨hu, hu1⟩
        obtain ⟨p, hp, hpu⟩ := hu
        have hpt := hKt hp
        have hu01 : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu1.2], by linarith [hu1.1]⟩
        have hpβ : β < p.1 := lt_of_le_of_ne hp.1 fun h0 =>
          hγP _ hu01 (hpu ▸ hbot p hp h0.symm)
        let N : Opens M := ⟨e.source ∩ e ⁻¹' {q | β < q.1}, e.isOpen_inter_preimage
          (isOpen_lt continuous_const continuous_fst)⟩
        have hpN : γ (1 - u) ∈ N := by
          rw [← hpu]; exact ⟨e.map_target hpt, by show β < (e (e.symm p)).1; rwa [e.right_inv hpt]⟩
        obtain ⟨l, v, hl, hv, hrel⟩ := hγ.rel (1 - u) hu01 N le_top hpN
        have : Ioo u (min 1 (1 - l)) ∈ 𝓝[>] u := Ioo_mem_nhdsGT (lt_min hu1.2 (by linarith))
        filter_upwards [this] with w hw
        have hw1 := hw.2.trans_le (min_le_left _ _)
        have hw2 := hw.2.trans_le (min_le_right _ _)
        have hle := hrel (1 - w) ⟨by linarith, by linarith [hw.1, hu1.1]⟩ (1 - u) hu01 (by linarith)
          (by linarith [hw.1]) hv
        have hd := hst N (fun q hq => hq.1) _ _ hle
        have hm := C.le_mem_left hle
        refine ⟨e (γ (1 - w)), ⟨le_of_lt hm.2, ?_⟩, e.left_inv hm.1⟩
        rw [← hpu, e.right_inv hpt] at hd
        have h3 := dist_triangle (e (γ (1 - w))).2 p.2 a
        have h4 := mul_le_mul_of_nonneg_left h3 hk0.le
        have h5 := mul_le_of_le_one_left (dist_nonneg (x := (e (γ (1 - w))).2) (y := p.2)) hk.le
        rw [mul_add] at h4
        linarith [hp.2]
    have hin' : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ e.symm '' K := fun s hs' => by
      have := hin (show 1 - s ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hs'.2], by linarith [hs'.1]⟩)
      simpa using this
    refine ⟨g0 ▸ hin' 0 ⟨le_rfl, zero_le_one⟩, ?_⟩
    have h3 : C.CausalCurveOn (Causal.chartSource e) γ 0 1 := hγ.restrict le_rfl le_rfl le_top
      fun s hs' => by
        obtain ⟨p, hp, hpe⟩ := hin' s hs'
        rw [← hpe]; exact e.map_target (hKt hp)
    have := h3.le_of_le le_rfl zero_le_one le_rfl
    rw [g0, g1] at this
    exact hst _ le_rfl _ _ this
  have hPo : IsOpen (C.Iminus ⊤ S ∪ e.symm '' W) :=
    C.isOpen_Iminus.union (e.symm.isOpen_image_of_subset_source hWo (hWK.trans hKt))
  have hst2 : ∀ x y, C.le ⊤ x y → y ∈ closure (C.Iminus ⊤ S ∪ e.symm '' W) →
      x = y ∨ x ∈ C.Iminus ⊤ S ∪ e.symm '' W := by
    intro x y hxy hy
    by_cases hx : x ∈ C.Iminus ⊤ S
    · exact Or.inr (Or.inl hx)
    rw [closure_union] at hy
    rcases hy with hy | hy
    · exact (hs.past x y hxy ((closure_past G h hy).symm)).imp_right Or.inl
    have hy' : y ∈ e.symm '' K := closure_minimal (image_mono hWK) hKi.isClosed hy
    obtain ⟨⟨p, hp, rfl⟩, hd⟩ := hdown x y hxy hy' hx
    obtain ⟨q, hq, rfl⟩ := hy'
    rw [e.right_inv (hKt hp), e.right_inv (hKt hq)] at hd
    by_cases hpq : p = q
    · exact Or.inl (by rw [hpq])
    refine Or.inr (Or.inr ⟨p, ⟨lt_of_le_of_ne hp.1 fun h0 => hx (hbot p hp h0.symm), ?_⟩, rfl⟩)
    have h3 := mul_le_mul_of_nonneg_left (dist_triangle p.2 q.2 a) hk0.le
    rw [mul_add] at h3
    rcases (dist_nonneg (x := p.2) (y := q.2)).eq_or_lt with h0 | h0
    · have h5 : p.1 < q.1 := lt_of_le_of_ne (by linarith) fun h6 =>
        hpq (Prod.ext h6 (dist_eq_zero.1 h0.symm))
      rw [← h0] at h3
      linarith [hq.2]
    · have h5 := mul_lt_of_lt_one_left h0 hk
      linarith [hq.2]
  have main := cauchy_of_past hPo hst2 fun I c hc => ⟨?_, ?_⟩
  · exact ⟨main, past_sub G hPo hst2 main⟩
  · obtain ⟨s, hs, h1⟩ := enters G h hc; exact ⟨s, hs, Or.inl h1⟩
  · by_contra hno
    push Not at hno
    obtain ⟨_, ⟨⟨s₀, hs₀, rfl⟩, h0⟩, -⟩ := h.2 I c hc
    have hKe : ∀ s ∈ I, s₀ ≤ s → c s ∈ e.symm '' K := fun s hsI hss => by
      rcases hno s hsI with hP | hP
      · rcases hs.le_mem (hc.1.le_of_le hs₀ hsI hss) (Or.inl h0) with e | e
        · exact absurd e (disjoint_left.1 hs.disjoint_past hP)
        · exact absurd e (disjoint_left.1 hs.disjoint hP)
      · exact image_mono hWK hP
    refine hc.2 (extensible_of_mem_closedBall harc hcaus he (c₀ := (β, a)) (R := r) (R' := 4 * r)
      (by linarith) hr (ball_subset_closedBall.trans hrt) hc.1 hs₀ fun s hsI hss => ?_)
    obtain ⟨p, hp, hpe⟩ := hKe s hsI hss
    rw [← hpe, e.right_inv (hKt hp)]
    exact ⟨e.map_target (hKt hp), hKb hp⟩

/-! ## 3. The descent -/

section Descent
open GX.CylindricalCaps GX.CylindricalRetract
variable {S P F : Set M}

/-- The curves `γ n : [0, 1] → M`, end to end, the `n`-th on `[n, n + 1]`; `z 0` before. -/
def pieces (z : ℕ → M) (γ : ℕ → ℝ → M) : ℕ → ℝ → M
  | 0, _ => z 0
  | n + 1, t => if t ≤ n then pieces z γ n t else γ n (t - n)

/-- A chain `z 0 ≤ z 1 ≤ …` is on one causal curve `[0, ∞[ → M`. -/
theorem exists_curve_of_chain (hC : C.CausallyArcConnected) (z : ℕ → M)
    (h : ∀ n, C.le ⊤ (z n) (z (n + 1))) :
    ∃ c : ℝ → M, (∀ n : ℕ, C.CausalCurveOn ⊤ c 0 n) ∧ (∀ n : ℕ, c n = z n) ∧ ∀ s ≤ 0, c s = z 0 := by
  choose γ hγ h0 h1 using fun n => (hC ⊤ le_rfl (z n) (z (n + 1))).1.1 (h n)
  have e : ∀ n m : ℕ, n ≤ m → ∀ t : ℝ, t ≤ n → pieces z γ m t = pieces z γ n t := by
    intro n m hnm t ht
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have : (n : ℝ) ≤ m := by exact_mod_cast hm
      rw [pieces, if_pos (ht.trans this), ih]
  have v : ∀ n : ℕ, pieces z γ n n = z n := by
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      rw [pieces, if_neg (by push_cast; linarith)]
      push_cast
      rw [add_sub_cancel_left, h1]
  have hcv : ∀ n : ℕ, C.CausalCurveOn ⊤ (pieces z γ n) 0 n := by
    intro n
    induction n with
    | zero => exact Causal.Causality.causalCurveOn_const trivial
    | succ n ih =>
      have h2 : C.CausalCurveOn ⊤ (fun t => γ n (t - n)) n (n + 1) := by
        have h3 : C.CausalCurveOn ⊤ (γ n) ((n : ℝ) - n) (n + 1 - n) := by
          rw [sub_self, add_sub_cancel_left]; exact hγ n
        exact h3.comp_strictMonoOn (ψ := fun t : ℝ => t - n) (fun a _ b _ hab => by simpa using hab)
          (by fun_prop)
      have := ih.concat C.isRelFamily_le h2 (by positivity) (by linarith) (by
        simp only [sub_self]; rw [v, h0])
      exact_mod_cast this
  have q : ∀ (n : ℕ) (t : ℝ), t ≤ n → pieces z γ ⌈t⌉₊ t = pieces z γ n t := fun n t ht =>
    (e _ _ (Nat.ceil_le.2 ht) t (Nat.le_ceil t)).symm
  refine ⟨fun t => pieces z γ ⌈t⌉₊ t, fun n => (hcv n).congr fun t ht => (q n t ht.2).symm, fun n => ?_,
    fun s hs => ?_⟩
  · show pieces z γ ⌈(n : ℝ)⌉₊ n = z n
    rw [q n n le_rfl, v]
  · show pieces z γ ⌈s⌉₊ s = z 0
    rw [q 0 s (by simpa using hs)]; rfl

/-- **The descent, in the reversed time.** `A` closed on the past side of a Cauchy surface, `z₀ ∈ A`: there are
`q ∈ A`, `z₀ ≤ q`, and an open `N ∋ q` in which no other point of `A` is after `q`. Only the local relation `≤_N`
is used. `exists_local_min` is the same towards the past. -/
theorem exists_local_max [T2Space M] [SecondCountableTopology M] (hC : C.CausallyArcConnected)
    (hl : IsLocStatic C) (hs : IsSided C S P F) (hS : C.IsCauchySurface S) (hpush : GX.CylindricalRetract.IsPushable C)
    {A : Set M} (hA : IsClosed A) (hAP : A ⊆ P) {z₀ : M} (hz₀ : z₀ ∈ A) :
    ∃ q ∈ A, C.le ⊤ z₀ q ∧ ∃ N : Opens M, q ∈ N ∧ ∀ y ∈ A, C.le N q y → y = q := by
  by_contra hno
  push Not at hno
  -- the boxes
  have hbox : ∀ x : M, ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X) (e : OpenPartialHomeomorph M (ℝ × X)) (r : ℝ),
      x ∈ e.source ∧ 0 < r ∧ IsCompact (closedBall (e x) r) ∧
      Causal.ChartIso C (Causal.staticCausality X) e ∧ closedBall (e x) r ⊆ e.target ∧
      ∀ p q : ℝ × X, p ∈ closedBall (e x) r → q ∈ closedBall (e x) r → dist p.2 q.2 ≤ q.1 - p.1 →
        C.le ⊤ (e.symm p) (e.symm q) := by
    intro x
    obtain ⟨X, _, _, _, e, hx, he⟩ := hl x
    obtain ⟨r₁, h₁, hsub⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hx)
    obtain ⟨r₂, h₂, hcpt⟩ := Metric.exists_isCompact_closedBall (e x)
    have hr : 0 < min (r₁ / 8) r₂ := lt_min (by linarith) h₂
    refine ⟨X, _, ‹_›, e, min (r₁ / 8) r₂, hx, hr, hcpt.of_isClosed_subset isClosed_closedBall
      (closedBall_subset_closedBall (min_le_right _ _)), he, fun q hq => hsub (mem_ball.2 ?_),
      fun p q hp hq hpq => ?_⟩
    · linarith [mem_closedBall.1 hq, min_le_left (r₁ / 8) r₂]
    · have hp' := mem_closedBall.1 hp
      have hq' := mem_closedBall.1 hq
      have hm := min_le_left (r₁ / 8) r₂
      have h3 : q.1 - p.1 < r₁ / 2 := by
        have a1 : |q.1 - p.1| ≤ dist q p := by rw [← Real.dist_eq]; exact le_max_left _ _
        have := dist_triangle_right q p (e x)
        linarith [le_abs_self (q.1 - p.1)]
      refine (rel_of_ball he (N := ⊤) (p := p) (q := q) (δ := r₁ / 2) (fun w hw => hsub (mem_ball.2 ?_))
        (fun _ _ => trivial) h3).1 hpq
      linarith [mem_ball.1 hw, dist_triangle w p (e x)]
  choose X iX iG e r hxe hr hcpt he hsub hrel using hbox
  let V : M → Set M := fun x => (e x).source ∩ (e x) ⁻¹' ball (e x x) (r x)
  have hVo : ∀ x, IsOpen (V x) := fun x => (e x).isOpen_inter_preimage isOpen_ball
  have hxV : ∀ x, x ∈ V x := fun x => ⟨hxe x, mem_ball_self (hr x)⟩
  -- one step
  have hstep : ∀ x q, q ∈ A → ∃ q' ∈ A, C.le ⊤ q q' ∧ (q ∈ V x → ∀ y ∈ A, y ∈ V x →
      dist (e x q).2 (e x y).2 ≤ (e x y).1 - (e x q).1 → (e x y).1 ≤ (e x q').1) := by
    intro x q hq
    by_cases hqV : q ∈ V x
    swap
    · exact ⟨q, hq, C.le_refl trivial, fun h => absurd h hqV⟩
    set K : Set (ℝ × X x) := closedBall (e x x) (r x) ∩ (e x).symm ⁻¹' A ∩
      {p | dist (e x q).2 p.2 ≤ p.1 - (e x q).1} with hK
    have hKc : IsCompact K := by
      refine ((hcpt x).of_isClosed_subset ?_ inter_subset_left).inter_right ?_
      · exact ((e x).continuousOn_symm.mono (hsub x)).preimage_isClosed_of_isClosed
          isClosed_closedBall hA
      · exact isClosed_le (by fun_prop) (by fun_prop)
    have hqK : e x q ∈ K := ⟨⟨ball_subset_closedBall hqV.2, by
      show (e x).symm (e x q) ∈ A; rwa [(e x).left_inv hqV.1]⟩, by simp⟩
    obtain ⟨p, ⟨⟨hp1, hp2⟩, hp3⟩, hpm⟩ := hKc.exists_isMaxOn ⟨_, hqK⟩ (f := Prod.fst)
      continuous_fst.continuousOn
    refine ⟨(e x).symm p, hp2, ?_, fun _ y hy hyV hd => ?_⟩
    · have := hrel x _ p (ball_subset_closedBall hqV.2) hp1 hp3
      rwa [(e x).left_inv hqV.1] at this
    · rw [(e x).right_inv (hsub x hp1)]
      exact hpm (show e x y ∈ K from ⟨⟨ball_subset_closedBall hyV.2, by
        show (e x).symm (e x y) ∈ A; rwa [(e x).left_inv hyV.1]⟩, hd⟩)
  -- the chain, each box returning for ever
  obtain ⟨T, hT, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hu : ⋃ i ∈ T, V i = univ := hTu.trans (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hxV x⟩)
  have hTne : T.Nonempty := by
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 (hu.symm ▸ mem_univ z₀); exact ⟨i, hi⟩
  obtain ⟨b, hb⟩ := hT.exists_eq_range hTne
  choose! g hgA hgle hgm using hstep
  let z : ℕ → M := fun n => Nat.rec z₀ (fun n q => g (b (Nat.unpair n).1) q) n
  have hz : ∀ n, z (n + 1) = g (b (Nat.unpair n).1) (z n) := fun n => rfl
  have hzA : ∀ n, z n ∈ A := fun n => by
    induction n with
    | zero => exact hz₀
    | succ n ih => rw [hz]; exact hgA _ _ ih
  have hz0 : ∀ n, C.le ⊤ z₀ (z n) := fun n => by
    induction n with
    | zero => exact C.le_refl trivial
    | succ n ih => rw [hz]; exact C.le_trans ih (hgle _ _ (hzA n))
  obtain ⟨c, hc, hcz, hc0⟩ := exists_curve_of_chain hC z fun n => by rw [hz]; exact hgle _ _ (hzA n)
  -- no limit
  have hlim : ∀ w, ¬ Tendsto c atTop (𝓝 w) := by
    intro w hw
    have hwA : w ∈ A := hA.mem_of_tendsto (hw.comp tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun n => by show c n ∈ A; rw [hcz]; exact hzA n)
    obtain ⟨i, hi, hwV⟩ := mem_iUnion₂.1 (hu.symm ▸ mem_univ w)
    rw [hb] at hi
    obtain ⟨j, rfl⟩ := hi
    set x := b j
    let N : Opens M := ⟨V x, hVo x⟩
    have hNs : N ≤ Causal.chartSource (e x) := fun q hq => hq.1
    have hst : ∀ q q', C.le N q q' → dist (e x q).2 (e x q').2 ≤ (e x q').1 - (e x q).1 := by
      intro q q' h
      have := (he x N hNs q (C.le_mem_left h) q' (C.le_mem_right h)).1.1 h
      rw [Causal.staticCausality.le_iff] at this
      exact this.dist_le
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hw.eventually (N.isOpen.mem_nhds hwV))
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge s₀
    have hup : ∀ n : ℕ, n₀ ≤ n → dist (e x (z n)).2 (e x w).2 ≤ (e x w).1 - (e x (z n)).1 := by
      intro n hn
      have hw' : Tendsto (fun m : ℕ => e x (z m)) atTop (𝓝 (e x w)) :=
        ((e x).continuousAt hwV.1).tendsto.comp ((hw.comp tendsto_natCast_atTop_atTop).congr fun m => hcz m)
      refine le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (continuous_snd.tendsto _ |>.comp hw'))
        ((continuous_fst.tendsto _ |>.comp hw').sub_const _) ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      have hnm : (n : ℝ) ≤ m := by exact_mod_cast hm
      have hn' : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
      have h3 : C.CausalCurveOn N c n m := (hc m).restrict (by positivity) le_rfl le_top fun t ht =>
        hs₀ t (hn₀.trans (hn'.trans ht.1))
      have := h3.le_of_le le_rfl hnm le_rfl
      rw [hcz, hcz] at this
      exact hst _ _ this
    have hzw : C.le ⊤ z₀ w := by
      have hzV : z n₀ ∈ V x := by have := hs₀ n₀ hn₀; rwa [hcz] at this
      have := hrel x _ _ (ball_subset_closedBall hzV.2) (ball_subset_closedBall hwV.2) (hup n₀ le_rfl)
      rw [(e x).left_inv hzV.1, (e x).left_inv hwV.1] at this
      exact C.le_trans (hz0 _) this
    obtain ⟨y, hyA, hyw, hyne⟩ := hno w hwA hzw N hwV
    have hy := hst _ _ hyw
    set n := Nat.pair j n₀
    have hn : n₀ ≤ n := Nat.right_le_pair j n₀
    have hzV : z n ∈ V x := by
      have := hs₀ n (hn₀.trans (by exact_mod_cast hn)); rwa [hcz] at this
    have h5 := hgm x (z n) (hzA n) hzV y hyA (C.le_mem_right hyw) (by
      linarith [dist_triangle (e x (z n)).2 (e x w).2 (e x y).2, hup n hn])
    have h6 : z (n + 1) = g x (z n) := by rw [hz]; simp [n, x]
    rw [← h6] at h5
    have h7 := hup (n + 1) (by omega)
    have h8 : (e x y).1 - (e x w).1 ≤ 0 := by linarith [dist_nonneg (x := (e x (z (n + 1))).2) (y := (e x w).2)]
    refine hyne ?_
    have h9 : dist (e x w).2 (e x y).2 = 0 := le_antisymm (by linarith) dist_nonneg
    have h10 : (e x y).1 = (e x w).1 := by linarith
    exact (e x).injOn (C.le_mem_right hyw).1 hwV.1 (Prod.ext h10 (dist_eq_zero.1 h9).symm)
  -- the curve meets `S`
  obtain ⟨Ψ, -, a2, a3, a4⟩ := exists_flow fun x => (hpush x).1
  obtain ⟨Φ, -, b2, b3, b4⟩ := exists_flow fun x => (hpush x).2
  classical
  have hc00 : c 0 = z₀ := hc0 0 le_rfl
  obtain ⟨s, hs0, hsF⟩ := reach hs hS (Ψ := fun s q => if q = z₀ then c s else Ψ s q) (Φ := Φ)
    (fun s hs q => by
      by_cases h : q = z₀
      · simp only [if_pos h]; rw [hc0 s hs, h]; rfl
      · simp only [if_neg h]; exact a2 s hs q)
    (fun q n => by
      by_cases h : q = z₀
      · simp only [if_pos h]; exact hc n
      · simp only [if_neg h]; exact a3 q n)
    (fun q w => by
      by_cases h : q = z₀
      · simp only [if_pos h]; exact hlim w
      · simp only [if_neg h]; exact a4 q w) b2 b3 b4 z₀
  simp only [if_true] at hsF
  obtain ⟨n, hn⟩ := exists_nat_ge s
  have h1 := hs.le_mem ((hc n).le_of_le hs0 hn le_rfl) (Or.inr hsF)
  rw [hcz] at h1
  have h2 := hAP (hzA n)
  rcases h1 with h1 | h1
  · exact disjoint_left.1 hs.disjoint_past h2 h1
  · exact disjoint_left.1 hs.disjoint h2 h1
end Descent

/-! ## 4. Every point is under a Cauchy surface, and above one -/

/-- The points under some Cauchy surface. -/
def UnderCauchy (C : Causal.Causality M) : Set M := {z | ∃ S', IsRoughCauchy C S' ∧ z ∈ C.Iminus ⊤ S'}

theorem isOpen_underCauchy : IsOpen (UnderCauchy C) := by
  have : UnderCauchy C = ⋃ S' ∈ {S' | IsRoughCauchy C S'}, C.Iminus ⊤ S' := by ext z; simp [UnderCauchy]
  rw [this]; exact isOpen_biUnion fun _ _ => C.isOpen_Iminus

/-- If the local causal past of `q`, without `q`, is under Cauchy surfaces, so is `q`. -/
theorem underCauchy_of_past [T2Space M] [SecondCountableTopology M] (G : LocalInputs C) {S : Set M} (h : IsRoughCauchy C S)
    {q : M} {N : Opens M} (hqN : q ∈ N) (hmin : ∀ y, C.le N y q → y ≠ q → y ∈ UnderCauchy C) : q ∈ UnderCauchy C := by
  have harc := G.arc
  have hl := G.static
  have hRo := isOpen_underCauchy (C := C)
  by_contra hq
  -- finite unions
  have hfin : ∀ K : Set M, IsCompact K → K ⊆ UnderCauchy C → ∃ S', IsRoughCauchy C S' ∧ K ⊆ C.Iminus ⊤ S' := by
    intro K hK hKR
    refine hK.induction_on (p := fun K => ∃ S', IsRoughCauchy C S' ∧ K ⊆ C.Iminus ⊤ S')
      ⟨S, h, empty_subset _⟩ (fun s t hst ⟨S', h1, h2⟩ => ⟨S', h1, hst.trans h2⟩) ?_ ?_
    · rintro s t ⟨S₁, h1, h2⟩ ⟨S₂, h3, h4⟩
      refine ⟨_, (sup_cauchy G h1 h3).1, ?_⟩
      have key := (sup_cauchy G h1 h3).2
      exact union_subset (h2.trans (subset_union_left.trans key)) (h4.trans (subset_union_right.trans key))
    · intro x hx
      obtain ⟨S', h1, h2⟩ := hKR hx
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (C.isOpen_Iminus.mem_nhds h2), S', h1, Subset.rfl⟩
  obtain ⟨X, _, _, _, e, hqe, he⟩ := hl q
  set c := e q with hc
  obtain ⟨r₁, hr₁, hr₁N⟩ : ∃ r₁ > 0, ball c r₁ ⊆ e.target ∩ e.symm ⁻¹' N :=
    Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm N.isOpen) c
      ⟨e.map_source hqe, by show e.symm (e q) ∈ N; rwa [e.left_inv hqe]⟩
  obtain ⟨r₂, hr₂, hcpt⟩ := Metric.exists_isCompact_closedBall c
  set r := min (r₁ / 16) (r₂ / 2) with hrd
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hrr₁ : r ≤ r₁ / 16 := min_le_left _ _
  have hrr₂ : r ≤ r₂ / 2 := min_le_right _ _
  set ε := r / 4 with hε
  have hdist : ∀ t y ρ, |t - c.1| ≤ ρ → dist y c.2 ≤ ρ → dist (t, y) c ≤ ρ := fun t y ρ h1 h2 => by
    rw [Prod.dist_eq, Real.dist_eq]; exact max_le h1 h2
  have habs : |c.1 - ε - c.1| ≤ ε := by rw [show c.1 - ε - c.1 = -ε by ring, abs_neg, abs_of_pos (by linarith)]
  -- the points just below `q` are in `R`
  have hlow : ∀ y, dist y c.2 ≤ ε → e.symm (c.1 - ε, y) ∈ UnderCauchy C := by
    intro y hy
    by_contra hno
    have h1 := (rel_of_ball he (N := N) (p := (c.1 - ε, y)) (q := c) (δ := r₁ / 2)
      (fun w hw => (hr₁N (mem_ball.2 (by
        linarith [mem_ball.1 hw, dist_triangle w (c.1 - ε, y) c, hdist _ y ε habs hy]))).1)
      (fun w hw => (hr₁N (mem_ball.2 (by
        linarith [mem_ball.1 hw, dist_triangle w (c.1 - ε, y) c, hdist _ y ε habs hy]))).2)
      (by show c.1 - (c.1 - ε) < _; linarith)).1 (by show dist y c.2 ≤ c.1 - (c.1 - ε); linarith)
    rw [show e.symm c = q from e.left_inv hqe] at h1
    have h2 : e.symm (c.1 - ε, y) = q := by
      by_contra hne; exact hno (hmin _ h1 hne)
    have ht : (c.1 - ε, y) ∈ e.target := (hr₁N (mem_ball.2 (by linarith [hdist _ y ε habs hy]))).1
    have h3 := congrArg Prod.fst ((e.right_inv ht).symm.trans (congrArg e h2))
    simp only at h3
    linarith
  -- a little more
  let g : X → ℝ × X := fun y => (c.1 - ε, y)
  have hg : Continuous g := by fun_prop
  have hDc : IsCompact (closedBall c.2 r) := by
    have := (hcpt.of_isClosed_subset isClosed_closedBall
      (closedBall_subset_closedBall (by linarith : r ≤ r₂))).image continuous_snd
    refine this.of_isClosed_subset isClosed_closedBall fun y hy => ⟨(c.1, y), ?_, rfl⟩
    exact mem_closedBall.2 (hdist _ _ _ (by simpa using hr.le) (mem_closedBall.1 hy))
  have hgt : ∀ y ∈ closedBall c.2 r, g y ∈ e.target := fun y hy => (hr₁N (mem_ball.2 (by
    linarith [hdist (c.1 - ε) y r (habs.trans (by linarith)) (mem_closedBall.1 hy)]))).1
  have hgc : ContinuousOn (fun y => e.symm (g y)) (closedBall c.2 r) :=
    e.continuousOn_symm.comp hg.continuousOn hgt
  obtain ⟨δ, hδ, hδr, hup⟩ : ∃ δ > 0, δ ≤ ε ∧ ∀ y, dist y c.2 ≤ ε + δ → e.symm (g y) ∈ UnderCauchy C := by
    have hB : IsCompact (closedBall c.2 r ∩ (fun y => e.symm (g y)) ⁻¹' (UnderCauchy C)ᶜ) :=
      hDc.of_isClosed_subset (hgc.preimage_isClosed_of_isClosed isClosed_closedBall
        hRo.isClosed_compl) inter_subset_left
    rcases (closedBall c.2 r ∩ (fun y => e.symm (g y)) ⁻¹' (UnderCauchy C)ᶜ).eq_empty_or_nonempty with h0 | h0
    · refine ⟨ε, by linarith, le_rfl, fun y hy => ?_⟩
      by_contra hn
      exact (h0 ▸ (⟨mem_closedBall.2 (by linarith), hn⟩ : y ∈ closedBall c.2 r ∩ _) : y ∈ (∅ : Set X))
    · obtain ⟨y₀, hy₀, hmn⟩ := hB.exists_isMinOn h0 (f := fun y => dist y c.2) (by fun_prop)
      have h1 : ε < dist y₀ c.2 := by
        by_contra hn
        exact hy₀.2 (hlow y₀ (not_lt.1 hn))
      refine ⟨min ε ((dist y₀ c.2 - ε) / 2), lt_min (by linarith) (by linarith), min_le_left _ _,
        fun y hy => ?_⟩
      by_contra hn
      have h2 := hmn (show y ∈ closedBall c.2 r ∩ _ from ⟨mem_closedBall.2 (by
        linarith [min_le_left ε ((dist y₀ c.2 - ε) / 2)]), hn⟩)
      simp only [mem_setOf_eq] at h2
      linarith [min_le_right ε ((dist y₀ c.2 - ε) / 2)]
  obtain ⟨S', h1, h2⟩ := hfin ((fun y => e.symm (g y)) '' closedBall c.2 (ε + δ))
    ((hDc.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (by linarith))).image_of_continuousOn
      (hgc.mono (closedBall_subset_closedBall (by linarith))))
    (by rintro _ ⟨y, hy, rfl⟩; exact hup y (mem_closedBall.1 hy))
  have hε0 : 0 < ε := by linarith
  have hk0 : 0 < (ε + δ / 2) / (ε + δ) := by positivity
  have hball : closedBall (c.1 - ε, c.2) r ⊆ closedBall c (2 * r) := fun w hw => mem_closedBall.2 (by
    linarith [mem_closedBall.1 hw, dist_triangle w (c.1 - ε, c.2) c, hdist _ c.2 ε habs (by simp [hε0.le])])
  have hk1 : 3 / 4 ≤ (ε + δ / 2) / (ε + δ) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hB' : ∀ y, (ε + δ / 2) / (ε + δ) * dist y c.2 ≤ c.1 + δ / 2 - (c.1 - ε) →
      e.symm (c.1 - ε, y) ∈ C.Iminus ⊤ S' := fun y hy => h2 ⟨y, mem_closedBall.2 (by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at hy
    have : (ε + δ / 2) * dist y c.2 ≤ (ε + δ / 2) * (ε + δ) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)), rfl⟩
  obtain ⟨h3, h4⟩ := raise G h1 he (a := c.2) (β := c.1 - ε) (τ := c.1 + δ / 2) (r := r)
    hk0 ((div_lt_one (by linarith)).2 (by linarith)) (by linarith)
    (hcpt.of_isClosed_subset isClosed_closedBall (hball.trans (closedBall_subset_closedBall (by linarith))))
    (fun w hw => (hr₁N (mem_ball.2 (by
      linarith [mem_closedBall.1 hw, dist_triangle w (c.1 - ε, c.2) c, hdist _ c.2 ε habs (by simp [hε0.le])]))).1)
    (by linarith) (by nlinarith) hB'
  · refine hq ⟨_, h3, h4 (Or.inr ⟨c, ⟨by linarith, ?_⟩, e.left_inv hqe⟩)⟩
    rw [dist_self]; linarith


/-- **Every point is under a rough Cauchy surface.** -/
theorem exists_isRoughCauchy_above [T2Space M] [SecondCountableTopology M] (G : LocalInputs C) {S : Set M} (h : IsRoughCauchy C S)
    (z : M) : ∃ S', IsRoughCauchy C S' ∧ z ∈ C.Iminus ⊤ S' := by
  obtain ⟨hu, hs⟩ := sides G h
  by_contra hz
  have hSR : S ⊆ UnderCauchy C := fun x hx => underCauchy_of_past G h (N := ⊤) trivial fun y hy hne =>
    ⟨S, h, (hs.past y x hy (Or.inl hx)).resolve_left hne⟩
  have hAF : (UnderCauchy C)ᶜ ⊆ C.Iplus ⊤ S := fun x hx => by
    have := mem_univ x
    rw [← hu] at this
    rcases this with (h' | h') | h'
    · exact absurd ⟨S, h, h'⟩ hx
    · exact absurd (hSR h') hx
    · exact h'
  obtain ⟨q, hq, -, N, hqN, hmin⟩ := exists_local_max (C := C.dual) G.dual.arc G.dual.static hs.dual
    (Causal.Causality.dual_isCauchySurfaceOn.2 h.2) G.dual.isPushable isOpen_underCauchy.isClosed_compl hAF (z₀ := z) hz
  exact hq (underCauchy_of_past G h hqN fun y hy hne => by
    by_contra hy'; exact hne (hmin y hy' hy))

/-- **Every point is above a rough Cauchy surface.** -/
theorem exists_isRoughCauchy_below [T2Space M] [SecondCountableTopology M] (G : LocalInputs C) {S : Set M}
    (h : IsRoughCauchy C S) (z : M) : ∃ S', IsRoughCauchy C S' ∧ z ∈ C.Iplus ⊤ S' := by
  obtain ⟨S', h1, h2⟩ := exists_isRoughCauchy_above G.dual h.dual z
  exact ⟨S', isRoughCauchy_dual_iff.1 h1, h2⟩

/-- **The descent**: `B` closed, `B ⊆ I⁺(S)`, `S` a rough Cauchy surface, `z ∈ B`. There are `q ∈ B`, `q ≤ z`, and
an open `N ∋ q` in which no other point of `B` is before `q`. -/
theorem exists_local_min [T2Space M] [SecondCountableTopology M] (G : LocalInputs C) {S : Set M}
    (h : IsRoughCauchy C S) {B : Set M} (hB : IsClosed B) (hBS : B ⊆ C.Iplus ⊤ S) {z : M} (hz : z ∈ B) :
    ∃ q ∈ B, C.le ⊤ q z ∧ ∃ N : Opens M, q ∈ N ∧ ∀ y ∈ B, C.le N y q → y = q :=
  exists_local_max (C := C.dual) G.dual.arc G.dual.static (sides G h).2.dual h.dual.2 G.dual.isPushable hB hBS hz

end GX.CauchyReach
