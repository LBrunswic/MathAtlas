import Causal.CBG.SingularPast
import Causal.Complete.Compact
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Completeness closes the causal relation

Target `T-abs-complete` (DEC-376), part (C); layer 1: no model. **No label is marked.**

> every monotone sequence for ≤ that is bounded converges (DEC-376)

## What is proved

* **(C)** `Causality.PastComplete.isClosed_le`: let `M` be locally compact, second countable and Hausdorff,
  causally arc-connected, with push-up, such that local limits are related, each point is a limit of its
  chronological future and is in the interior of some `J⁺(q)`. If `C` is complete towards the past, `≤` is
  closed.
* `Causality.PastComplete.isClosed_le_of_Kplus`: the form without chronology. In place of push-up and of
  the chronological future: `x` is a limit of `K⁺(x)`, and `x ≤ y` implies `K⁺(y) ⊆ K⁺(x)`.
  `FutureComplete.isClosed_le_of_Kminus`: the other side of time, which `K⁻` covers at a point with no
  chronological past.
* **`Causality.complete_tfae`**: with tarentin, and `≤_U` closed in `U × U` for a neighbourhood `U` of
  each point: complete ⇔ complete towards the past ⇔ globally hyperbolic. All the hypotheses on `C`
  are local (for the arcs, `LocallyCausallyArcConnected.causallyArcConnected`). An instance:
  `staticCausality.complete_tfae_hypotheses` (`Causal.Model.Complete`).
* **`Causality.complete_tfae_sides`**: complete towards the future is in the list too, if the points with no
  chronological past (`S`) have `K⁻(x) = J⁻(x) ∖ {x}`, as on a BTZ line; `S = ∅` for a metric.
  `SingularFlatAxioms.complete_tfae`: the form for the axioms of the flat spacetimes with particles.
* `Causality.exists_tendsto_lowerBound`: with local limits related, a decreasing sequence which is bounded
  converges **to a lower bound**, in a complete spacetime. `≤` closed is not asked.
* `Causality.le_opens_or_exists_frontier`: the last exit of a causal curve from a closed set.
* `localLimits_of_isClosed`: the hypothesis on local limits, from `≤_U` closed in `U × U`.

## The proof

Let `(x, w)` be a limit of related pairs with `x ≰ w`: `w` is bad. Let `x ∈ Int J⁺(q)`. If `u ∈ K⁺(w)`, then
`q ≤ u`. This does not say `q ≤ w`; but a decreasing sequence of such points converges, because it can be
followed by a decreasing sequence `u n ∈ K⁺(w n)`, closer and closer to it, which is bounded by `q`
(`PastComplete.exists_tendsto_of_Kplus`; with push-up `K⁺ = I⁺`, as in § 6 of the notes of the campaign).
Its limit is a lower bound: otherwise the curves between the `w n` leave a compact neighbourhood of the
limit again and again, at points which fit in the sequence, which would have two limits.
So the limit is bad, and there is a minimal bad point (`exists_minimal_of_seq`). The last exits from a
small neighbourhood of it give another one before it.

## Hypothesis checklist

| the target | here |
|---|---|
| `≤_V` closed on small open sets | ⚠ weakened: one `U` for each point, and a limit of pairs related in `U` is related in `M` |
| push-up, chronal future neighbours | ✓ `C.PushUp`, `C.Zplus = M`; ⚠ weakened in `…_of_Kplus`: density and monotony of `K⁺` |
| tarentin | ⚠ weakened in (C): each point is in the interior of some `J⁺(q)`; ✓ in `complete_tfae` |
| `Complete` | ⚠ weakened: `PastComplete` |
| Hausdorff, countable basis, locally compact, causally arc-connected | ✓ carried |

## SCOPE (disclosed)

* `complete_tfae` is not symmetric in time: its hypotheses say that each point is a limit of `I⁺(x)`, not of
  `I⁻(x)`, which may be empty on a BTZ line. So `FutureComplete` is not in its list. It is in that of
  `complete_tfae_sides`, whose further hypotheses hold on a BTZ line (`Causal.Remarks.Complete`). Whether
  complete towards the future is enough under the hypotheses of `complete_tfae` alone is not known here.
* The chronology is not needed in (C): `isClosed_le_of_Kplus` reads `≤` only. That a condition of this kind is needed
  is not known here. The fork (`forkCausality`, `≪` empty) is complete with `≤` not closed, but it is not locally
  compact (near `w`; said here, not formalized).
* **Relation to the files which wait on OQ-202.** Nothing is imported from them. The hypothesis on local limits
  is `LocalLimitsLe` of `CausalScaffold.CauchyClosedOrder`, written out as in `Causal.Cone.Local`.
  `le_opens_or_exists_frontier` is **the same statement** as `CauchyClosedOrder.exists_exit` of the file which waits,
  with nearly the same proof: it is a fact on one curve, as the strict `exists_frontier_of_le`, and no part of what
  OQ-202 asks; one of the two goes when that file graduates. The end of the proof of (C) is the step
  `exists_frontier_of_mem_closure` of that file, with sequences in place of ultrafilters. The argument on
  sequences (`Causal.Complete.Compact`) is another one, and there is no Cauchy surface here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Filter

universe u

namespace Causal

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable {C : Causality M}

/-! ## 1. The last exit from a compact set -/

/-- A causal curve which ends in the interior of a closed set `K ⊆ U` starts in `K` and stays in `U`, or
has a last point on the boundary of `K`, after which it stays in `U`. -/
theorem le_opens_or_exists_frontier (hC : C.CausallyArcConnected) {K : Set M} {U : Opens M}
    (hK : IsClosed K) (hKU : K ⊆ U) {a b : M} (hb : b ∈ interior K) (hab : C.le ⊤ a b) :
    (a ∈ K ∧ C.le U a b) ∨ ∃ z ∈ frontier K, C.le ⊤ a z ∧ C.le U z b := by
  obtain ⟨c, hc, rfl, rfl⟩ := (hC ⊤ le_rfl a b).1.1 hab
  have hcont : ContinuousOn c (Icc 0 1) := hc.continuousOn C.isRelFamily_le
  -- on a final piece which stays in `K`, the relation holds in `U`
  have hU : ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc t 1, c s ∈ K) → C.le U (c t) (c 1) := fun t ht hs => by
    have h1 : C.CausalCurveOn U c t 1 :=
      CurveOn.restrict hc ht.1 le_rfl le_top fun s hs' => hKU (hs s hs')
    exact h1.le_of_le le_rfl ht.2 le_rfl
  let A : Set ℝ := Icc 0 1 ∩ c ⁻¹' (interior K)ᶜ
  have hA : IsClosed A := hcont.preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · have hin : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ K := fun s hs => by
      by_contra h
      exact (hAe ▸ (⟨hs, fun h' => h (interior_subset h')⟩ : s ∈ A) : s ∈ (∅ : Set ℝ))
    exact Or.inl ⟨hin 0 (by simp), hU 0 (by simp) hin⟩
  have hbd : BddAbove A := ⟨1, fun t ht => ht.1.2⟩
  have hτ : sSup A ∈ A := hA.csSup_mem hAne hbd
  set τ := sSup A
  have hafter : ∀ s ∈ Ioc τ 1, c s ∈ interior K := fun s hs => by
    by_contra h
    exact absurd (le_csSup hbd (⟨⟨hτ.1.1.trans hs.1.le, hs.2⟩, h⟩ : s ∈ A)) (not_le.2 hs.1)
  have hτ1 : τ < 1 := lt_of_le_of_ne hτ.1.2 fun h => hτ.2 (show c τ ∈ interior K by rw [h]; exact hb)
  have hτK : c τ ∈ K := by
    have h1 : Tendsto c (𝓝[Ioc τ 1] τ) (𝓝 (c τ)) :=
      (hcont τ hτ.1).mono_left (nhdsWithin_mono _ fun s hs => ⟨hτ.1.1.trans hs.1.le, hs.2⟩)
    haveI : (𝓝[Ioc τ 1] τ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hτ1.ne]
      exact ⟨le_rfl, hτ1.le⟩
    exact hK.mem_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun s hs =>
      interior_subset (hafter s hs))
  refine Or.inr ⟨c τ, ⟨subset_closure hτK, hτ.2⟩, hc.le_of_le le_rfl hτ.1.1 hτ.1.2, hU τ hτ.1 ?_⟩
  intro s hs
  rcases hs.1.eq_or_lt with h | h
  · exact h ▸ hτK
  · exact interior_subset (hafter s ⟨h, hs.2⟩)

/-! ## 2. Decreasing sequences converge to a lower bound -/

/-- **The limit is a lower bound.** Let `C` be causally arc-connected, and such that local limits are
related. Let `E` be a set with everything after its points, whose decreasing sequences converge. Then they
converge to a lower bound. -/
theorem exists_tendsto_lowerBound [T2Space M] [LocallyCompactSpace M] [FirstCountableTopology M]
    (hC : C.CausallyArcConnected)
    (hL : ∀ p : M, ∃ U : Opens M, p ∈ U ∧ closure {z : M × M | C.le U z.1 z.2} ∩
      ((U : Set M) ×ˢ (U : Set M)) ⊆ {z : M × M | C.le ⊤ z.1 z.2})
    {E : Set M} (hE : ∀ a ∈ E, ∀ b, C.le ⊤ a b → b ∈ E)
    (hconv : ∀ y : ℕ → M, (∀ n, y n ∈ E) → (∀ n, C.le ⊤ (y (n + 1)) (y n)) →
      ∃ l, Tendsto y atTop (𝓝 l))
    {x : ℕ → M} (hxE : ∀ n, x n ∈ E) (hx : ∀ n, C.le ⊤ (x (n + 1)) (x n)) :
    ∃ l, Tendsto x atTop (𝓝 l) ∧ ∀ n, C.le ⊤ l (x n) := by
  obtain ⟨l, hl⟩ := hconv x hxE hx
  refine ⟨l, hl, ?_⟩
  obtain ⟨U, hlU, hU⟩ := hL l
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds (U.isOpen.mem_nhds hlU)
  -- from some term on, `x m ≤ x k` holds in `U`
  have key : ∃ N, ∀ k ≥ N, ∀ m ≥ k, C.le U (x m) (x k) := by
    by_contra hcon
    push Not at hcon
    have hev : ∀ᶠ n in atTop, x n ∈ interior K := hl.eventually (interior_mem_nhds.2 hK)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
    -- between `x m` and `x k` there is a point of the boundary of `K`
    have hbad : ∀ N, ∃ k ≥ N, ∃ m ≥ k, ∃ e ∈ frontier K, C.le ⊤ (x m) e ∧ C.le ⊤ e (x k) := by
      intro N
      obtain ⟨k, hk, m, hm, hmk⟩ := hcon (max N N₀)
      refine ⟨k, (le_max_left _ _).trans hk, m, hm, ?_⟩
      rcases le_opens_or_exists_frontier hC hKc.isClosed hKU (hN₀ k ((le_max_right _ _).trans hk))
        (le_of_antitone hx hm) with h | ⟨z, hz, h1, h2⟩
      · exact absurd h.2 hmk
      · exact ⟨z, hz, h1, C.le_mono le_top h2⟩
    choose k hk m hm e he hme hek using hbad
    -- these points are in a decreasing sequence
    let N : ℕ → ℕ := fun j => Nat.rec 0 (fun _ n => m n + 1) j
    have hN : ∀ j, N (j + 1) = m (N j) + 1 := fun _ => rfl
    have hNge : ∀ j, j ≤ N j := fun j => by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih => rw [hN]; have := hk (N j); have := hm (N j); omega
    let y : ℕ → M := fun j => e (N j)
    have hyE : ∀ j, y j ∈ E := fun j => hE _ (hxE _) _ (hme (N j))
    have hyd : ∀ j, C.le ⊤ (y (j + 1)) (y j) := fun j =>
      C.le_trans (hek (N (j + 1))) (C.le_trans (le_of_antitone hx (by
        have := hk (N (j + 1)); rw [hN] at this ⊢; omega)) (hme (N j)))
    -- and this sequence, with the `x`, has the limit `l`
    let y' : ℕ → M := fun j => if Even j then x (k (N (j / 2))) else e (N (j / 2))
    have ev : ∀ j, y' (2 * j) = x (k (N j)) := fun j => by
      simp only [y', if_pos (show Even (2 * j) from ⟨j, by omega⟩)]
      rw [show 2 * j / 2 = j by omega]
    have od : ∀ j, y' (2 * j + 1) = e (N j) := fun j => by
      simp only [y', if_neg (show ¬ Even (2 * j + 1) from fun ⟨i, hi⟩ => by omega)]
      rw [show (2 * j + 1) / 2 = j by omega]
    obtain ⟨l', hl'⟩ := hconv y' (fun j => by
      rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
      · rw [ev]; exact hxE _
      · rw [od]; exact hyE i) fun j => by
      rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
      · rw [ev, od]; exact hek _
      · rw [od, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, ev]
        exact C.le_trans (le_of_antitone hx (by
          have := hk (N (i + 1)); rw [hN] at this ⊢; omega)) (hme (N i))
    have h1 : Tendsto (fun j => y' (2 * j)) atTop (𝓝 l') :=
      hl'.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n)) tendsto_id)
    have h2 : Tendsto (fun j => y' (2 * j + 1)) atTop (𝓝 l') :=
      hl'.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n + 1)) tendsto_id)
    have h3 : Tendsto (fun j => y' (2 * j)) atTop (𝓝 l) := by
      simp only [ev]
      exact hl.comp (tendsto_atTop_mono (fun j => (hNge j).trans (hk _)) tendsto_id)
    obtain rfl := tendsto_nhds_unique h1 h3
    have h4 : l' ∈ frontier K := isClosed_frontier.mem_of_tendsto h2
      (Eventually.of_forall fun j => by simp only [od]; exact he _)
    exact h4.2 (mem_interior_iff_mem_nhds.2 hK)
  obtain ⟨N, hN⟩ := key
  have hle : ∀ k ≥ N, C.le ⊤ l (x k) := fun k hk => by
    refine hU (a := (l, x k)) ⟨?_, hlU, C.le_mem_right (hN k hk k le_rfl)⟩
    exact mem_closure_of_tendsto (hl.prodMk_nhds tendsto_const_nhds)
      ((eventually_ge_atTop k).mono fun m hm => hN k hk m hm)
  intro n
  exact C.le_trans (hle (max n N) (le_max_right _ _)) (le_of_antitone hx (le_max_left _ _))

/-- **Sequences which are above `q` only at the limit.** Let each `x` be a limit of points of `K⁺(x)`, and let
`K⁺` decrease along `≤`. If `C` is complete towards the past, a decreasing sequence `x` converges as soon as
`q ≤ u` for all the `u` in some `K⁺(x n)`. With push-up and chronal futures, `K⁺ = I⁺`. -/
theorem PastComplete.exists_tendsto_of_Kplus [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] (h : C.PastComplete) (hD : ∀ x, x ∈ closure (C.Kplus ⊤ {x}))
    (hM : ∀ x y, C.le ⊤ x y → C.Kplus ⊤ {y} ⊆ C.Kplus ⊤ {x}) {q : M}
    {x : ℕ → M} (hq : ∀ n, ∀ u ∈ C.Kplus ⊤ {x n}, C.le ⊤ q u) (hx : ∀ n, C.le ⊤ (x (n + 1)) (x n)) :
    ∃ l, Tendsto x atTop (𝓝 l) := by
  letI : MetricSpace M := metrizableSpaceMetric M
  -- a decreasing sequence `u n ∈ K⁺(x n)` which is closer and closer to `x`
  have h0 : ∃ u ∈ C.Kplus ⊤ {x 0}, dist u (x 0) < 1 := by
    obtain ⟨u, hd, hu⟩ := mem_closure_iff_nhds.1 (hD (x 0)) _ (Metric.ball_mem_nhds _ one_pos)
    exact ⟨u, hu, hd⟩
  have step : ∀ (n : ℕ) (u : M), ∃ u', u ∈ C.Kplus ⊤ {x n} →
      u' ∈ C.Kplus ⊤ {x (n + 1)} ∧ C.le ⊤ u' u ∧ dist u' (x (n + 1)) < 1 / ((n : ℝ) + 1 + 1) := by
    intro n u
    by_cases hu : u ∈ C.Kplus ⊤ {x n}
    · have h1 : C.Jminus ⊤ {u} ∈ 𝓝 (x (n + 1)) :=
        Jplus_mem_nhds_of_mem_Kminus (C := C.dual) (hM _ _ (hx n) hu)
      obtain ⟨u', ⟨h2, h3⟩, h4⟩ := mem_closure_iff_nhds.1 (hD (x (n + 1))) _ (inter_mem h1
        (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1 + 1))))
      exact ⟨u', fun _ => ⟨h4, Precausality.mem_Jminus_singleton.1 h2, h3⟩⟩
    · exact ⟨u, fun h' => absurd h' hu⟩
  choose f hf using step
  obtain ⟨u₀, hu₀, hd₀⟩ := h0
  let u : ℕ → M := fun n => Nat.rec u₀ (fun n v => f n v) n
  have hu : ∀ n, u (n + 1) = f n (u n) := fun _ => rfl
  have hxu : ∀ n, u n ∈ C.Kplus ⊤ {x n} := fun n => by
    induction n with
    | zero => exact hu₀
    | succ n ih => rw [hu]; exact (hf n _ ih).1
  have hdist : ∀ n, dist (u n) (x n) ≤ 1 / ((n : ℝ) + 1) := fun n => by
    cases n with
    | zero =>
      have h1 : dist u₀ (x 0) ≤ 1 / (((0 : ℕ) : ℝ) + 1) := by simpa using hd₀.le
      exact h1
    | succ n => rw [hu]; push_cast; exact (hf n _ (hxu n)).2.2.le
  obtain ⟨l, hl⟩ := h u q (fun n => by rw [hu]; exact (hf n _ (hxu n)).2.1)
    fun n => hq n _ (hxu n)
  exact ⟨l, (tendsto_iff_of_dist (squeeze_zero (fun _ => dist_nonneg) hdist
    tendsto_one_div_add_atTop_nhds_zero_nat)).1 hl⟩

/-! ## 3. Completeness closes the relation -/

/-- **(C), read on `≤` alone.** On a locally compact, second countable Hausdorff space, let `C` be causally
arc-connected, such that local limits are related, that each `x` is a limit of points of `K⁺(x)` and is in the
interior of some `J⁺(q)`, and that `K⁺` decreases along `≤`. If `C` is complete towards the past, `≤` is closed. -/
theorem PastComplete.isClosed_le_of_Kplus [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (h : C.PastComplete) (hC : C.CausallyArcConnected) (hD : ∀ x, x ∈ closure (C.Kplus ⊤ {x}))
    (hM : ∀ x y, C.le ⊤ x y → C.Kplus ⊤ {y} ⊆ C.Kplus ⊤ {x})
    (hT : ∀ x, ∃ q, C.Jplus ⊤ {q} ∈ 𝓝 x)
    (hL : ∀ p : M, ∃ U : Opens M, p ∈ U ∧ closure {z : M × M | C.le U z.1 z.2} ∩
      ((U : Set M) ×ˢ (U : Set M)) ⊆ {z : M × M | C.le ⊤ z.1 z.2}) :
    IsClosed {z : M × M | C.le ⊤ z.1 z.2} := by
  refine isClosed_of_closure_subset ?_
  rintro ⟨x, w₀⟩ hw₀
  by_contra hxw₀
  obtain ⟨q, hq⟩ := hT x
  -- what is after a limit is after `q`, up to `K⁺`
  let E : Set M := {z | ∀ u ∈ C.Kplus ⊤ {z}, C.le ⊤ q u}
  have hE : ∀ a ∈ E, ∀ b, C.le ⊤ a b → b ∈ E := fun a ha b hab u hu => ha u (hM _ _ hab hu)
  have hQE : ∀ w, (x, w) ∈ closure {z : M × M | C.le ⊤ z.1 z.2} → w ∈ E := by
    intro w hw u hu
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := mem_closure_iff_nhds.1 hw _
      (prod_mem_nhds hq (Jplus_mem_nhds_of_mem_Kminus (C := C.dual) hu))
    exact C.le_trans (Precausality.mem_Jplus_singleton.1 ha)
      (C.le_trans hab (Precausality.mem_Jminus_singleton.1 hb))
  have hconv : ∀ y : ℕ → M, (∀ n, y n ∈ E) → (∀ n, C.le ⊤ (y (n + 1)) (y n)) →
      ∃ l, Tendsto y atTop (𝓝 l) := fun y hyE hy => h.exists_tendsto_of_Kplus hD hM hyE hy
  -- a minimal bad point
  obtain ⟨w, ⟨hw, hxw⟩, -, hmin⟩ := exists_minimal_of_seq (r := C.le ⊤)
    (P := {w | (x, w) ∈ closure {z : M × M | C.le ⊤ z.1 z.2} ∧ ¬ C.le ⊤ x w})
    (fun _ => C.le_refl trivial) C.le_trans (fun y hyP hy => by
      obtain ⟨l, hl, hly⟩ := exists_tendsto_lowerBound hC hL hE hconv (fun n => hQE _ (hyP n).1) hy
      refine ⟨l, ⟨?_, fun hxl => (hyP 0).2 (C.le_trans hxl (hly 0))⟩, hl, hly⟩
      exact isClosed_closure.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hl)
        (Eventually.of_forall fun n => (hyP n).1)) (w₀ := w₀) ⟨hw₀, hxw₀⟩
  -- the last exits from a small neighbourhood of `w` give another one before it
  obtain ⟨U, hwU, hU⟩ := hL w
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds (U.isOpen.mem_nhds hwU)
  obtain ⟨s, hs, hsl⟩ := mem_closure_iff_seq_limit.1 hw
  have hsa : Tendsto (fun n => (s n).1) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hsl
  have hsb : Tendsto (fun n => (s n).2) atTop (𝓝 w) := (continuous_snd.tendsto _).comp hsl
  by_cases hf : ∃ᶠ n in atTop, (s n).1 ∈ K ∧ C.le U (s n).1 (s n).2
  · refine hxw (hU (a := (x, w)) ⟨mem_closure_of_frequently_of_tendsto (hf.mono fun n hn => hn.2) hsl,
      hKU (hKc.isClosed.mem_of_frequently_of_tendsto (hf.mono fun n hn => hn.1) hsa), hwU⟩)
  · rw [not_frequently] at hf
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.and (hsb.eventually (interior_mem_nhds.2 hK)))
    have hex : ∀ n, ∃ z ∈ frontier K, C.le ⊤ (s (n + N)).1 z ∧ C.le U z (s (n + N)).2 := fun n =>
      (le_opens_or_exists_frontier hC hKc.isClosed hKU (hN _ (Nat.le_add_left _ _)).2 (hs _)).resolve_left
        (hN _ (Nat.le_add_left _ _)).1
    choose z hzf hz1 hz2 using hex
    have hfK : IsCompact (frontier K) := hKc.of_isClosed_subset isClosed_frontier
      hKc.isClosed.frontier_subset
    obtain ⟨z₀, hz₀, φ, hφ, hφl⟩ := hfK.tendsto_subseq hzf
    have hφN : Tendsto (fun n => φ n + N) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hφ.tendsto_atTop
    have hzw : C.le ⊤ z₀ w := hU (a := (z₀, w)) ⟨mem_closure_of_tendsto
      (hφl.prodMk_nhds (hsb.comp hφN)) (Eventually.of_forall fun n => hz2 (φ n)),
      hKU (hKc.isClosed.frontier_subset hz₀), hwU⟩
    have hxz : (x, z₀) ∈ closure {z : M × M | C.le ⊤ z.1 z.2} := mem_closure_of_tendsto
      ((hsa.comp hφN).prodMk_nhds hφl) (Eventually.of_forall fun n => hz1 (φ n))
    obtain rfl := hmin z₀ ⟨hxz, fun h' => hxw (C.le_trans h' hzw)⟩ hzw
    exact hz₀.2 (mem_interior_iff_mem_nhds.2 hK)

/-- **(C)** On a locally compact, second countable Hausdorff space, let `C` be causally arc-connected, with
push-up, such that local limits are related, that each point is a limit of its chronological future, and
that it is in the interior of some `J⁺(q)`. If `C` is complete towards the past, `≤` is closed. -/
theorem PastComplete.isClosed_le [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (h : C.PastComplete) (hC : C.CausallyArcConnected) (hP : C.PushUp) (hZ : C.StronglyTarentinFuture)
    (hT : ∀ x, ∃ q, C.Jplus ⊤ {q} ∈ 𝓝 x)
    (hL : ∀ p : M, ∃ U : Opens M, p ∈ U ∧ closure {z : M × M | C.le U z.1 z.2} ∩
      ((U : Set M) ×ˢ (U : Set M)) ⊆ {z : M × M | C.le ⊤ z.1 z.2}) :
    IsClosed {z : M × M | C.le ⊤ z.1 z.2} :=
  h.isClosed_le_of_Kplus hC (fun x => hZ.Jplus_subset_closure_Kplus hP x
    (Precausality.mem_Jplus_singleton.2 (C.le_refl trivial))) (fun _ _ hxy => hZ.Kplus_subset_of_le hP hxy) hT hL

/-- **The other side of time**: complete towards the future, with `K⁻` in place of `K⁺`. -/
theorem FutureComplete.isClosed_le_of_Kminus [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (h : C.FutureComplete) (hC : C.CausallyArcConnected) (hD : ∀ x, x ∈ closure (C.Kminus ⊤ {x}))
    (hM : ∀ x y, C.le ⊤ x y → C.Kminus ⊤ {x} ⊆ C.Kminus ⊤ {y})
    (hT : ∀ x, ∃ q, C.Jminus ⊤ {q} ∈ 𝓝 x)
    (hL : ∀ p : M, ∃ U : Opens M, p ∈ U ∧ closure {z : M × M | C.le U z.1 z.2} ∩
      ((U : Set M) ×ˢ (U : Set M)) ⊆ {z : M × M | C.le ⊤ z.1 z.2}) :
    IsClosed {z : M × M | C.le ⊤ z.1 z.2} := by
  have h1 := PastComplete.isClosed_le_of_Kplus (C := C.dual) h (dual_causallyArcConnectedOn.2 hC) hD
    (fun x y hxy => hM y x hxy) hT fun p => by
      obtain ⟨U, hp, hU⟩ := hL p
      refine ⟨U, hp, ?_⟩
      rintro ⟨a, b⟩ ⟨hab, ha, hb⟩
      exact hU (a := (b, a)) ⟨by
        have h2 := map_mem_closure continuous_swap hab (t := {z : M × M | C.le U z.1 z.2}) fun z hz => hz
        exact h2, hb, ha⟩
  exact h1.preimage continuous_swap

/-- The hypothesis on local limits, from `≤_U` closed in `U × U`. -/
theorem localLimits_of_isClosed (hL : ∀ p : M, ∃ U : Opens M, p ∈ U ∧
      IsClosed {z : U × U | C.le U z.1 z.2}) (p : M) :
    ∃ U : Opens M, p ∈ U ∧ closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
      {z : M × M | C.le ⊤ z.1 z.2} := by
  obtain ⟨U, hp, hU⟩ := hL p
  refine ⟨U, hp, ?_⟩
  rintro ⟨a, b⟩ ⟨hab, ha, hb⟩
  have h1 : ((⟨a, ha⟩, ⟨b, hb⟩) : U × U) ∈ closure {z : U × U | C.le U z.1 z.2} := by
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hN
    obtain ⟨A', hA', hAA⟩ := mem_nhds_subtype _ _ _ |>.1 hA
    obtain ⟨B', hB', hBB⟩ := mem_nhds_subtype _ _ _ |>.1 hB
    obtain ⟨⟨a', b'⟩, ⟨ha', hb'⟩, h'⟩ := mem_closure_iff_nhds.1 hab _ (prod_mem_nhds hA' hB')
    exact ⟨(⟨a', C.le_mem_left h'⟩, ⟨b', C.le_mem_right h'⟩), hAB ⟨hAA ha', hBB hb'⟩, h'⟩
  rw [hU.closure_eq] at h1
  exact C.le_mono le_top h1

/-- **Complete is globally hyperbolic, under local hypotheses.** On a locally compact, second countable
Hausdorff space, let `C` be causally arc-connected and tarentin, with push-up, each point a limit of its
chronological future, and `≤_U` closed in `U × U` for a neighbourhood `U` of each point. Then `C` is
complete, or only complete towards the past, if and only if it is globally hyperbolic. -/
theorem complete_tfae [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (hC : C.CausallyArcConnected) (hT : C.Tarentin) (hP : C.PushUp) (hZ : ∀ x, x ∈ C.Zplus)
    (hL : ∀ p : M, ∃ U : Opens M, p ∈ U ∧ IsClosed {z : U × U | C.le U z.1 z.2}) :
    List.TFAE [C.Complete, C.PastComplete, C.GloballyHyperbolic] := by
  tfae_have 1 → 2 := fun h => h.1
  tfae_have 2 → 3 := fun h => ⟨h.isCausal, h.causallyCompact hC (h.isClosed_le hC hP hZ (fun x => by
    obtain ⟨a, -, b, -, hab⟩ := hT x univ univ_mem
    exact ⟨a, mem_of_superset (isOpen_openDiamond.mem_nhds hab)
      ((openDiamond_subset_diamond).trans diamond_subset_Jplus)⟩) (localLimits_of_isClosed hL))⟩
  tfae_have 3 → 1 := fun h => h.complete
  tfae_finish

/-- **The four forms, with points which may have no chronological past.** As `complete_tfae`, with the weaker
hypothesis on local limits of (C) (`localLimits_of_isClosed`); moreover each
point off `S` is a limit of its chronological past, and those of `S` have no chronological past, and
`K⁻(x) = J⁻(x) ∖ {x}` if there is no time loop. Then complete towards the future is enough too. On a BTZ line `S` is
the line; for a metric `S = ∅`. -/
theorem complete_tfae_sides [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] {S : Set M}
    (hC : C.CausallyArcConnected) (hT : C.Tarentin) (hP : C.PushUp) (hZ : C.StronglyTarentinFuture)
    (hZ' : C.StronglyTarentinPastOff S) (hI : C.ChronalPastEmptyOn S) (hK : C.IsCausal → C.KPastOn S)
    (hL : ∀ p : M, ∃ U : Opens M, p ∈ U ∧ closure {z : M × M | C.le U z.1 z.2} ∩
      ((U : Set M) ×ˢ (U : Set M)) ⊆ {z : M × M | C.le ⊤ z.1 z.2}) :
    List.TFAE [C.Complete, C.PastComplete, C.FutureComplete, C.GloballyHyperbolic] := by
  have hT' : ∀ x, ∃ a b, C.Jplus ⊤ {a} ∈ 𝓝 x ∧ C.Jminus ⊤ {b} ∈ 𝓝 x := fun x => by
    obtain ⟨a, -, b, -, hab⟩ := hT x univ univ_mem
    have h1 := mem_interior_iff_mem_nhds.1 hab
    exact ⟨a, b, mem_of_superset h1 fun z hz => Precausality.mem_Jplus_singleton.2 (mem_diamond.1 hz).1,
      mem_of_superset h1 fun z hz => Precausality.mem_Jminus_singleton.2 (mem_diamond.1 hz).2⟩
  tfae_have 1 → 2 := fun h => h.1
  tfae_have 1 → 3 := fun h => h.2
  tfae_have 2 → 4 := fun h => ⟨h.isCausal, h.causallyCompact hC (h.isClosed_le hC hP hZ
    (fun x => let ⟨a, _, h1, _⟩ := hT' x; ⟨a, h1⟩) hL)⟩
  tfae_have 3 → 4 := fun h => by
    have hc := h.isCausal
    have hD := KPastDenseOn.of_tarentin hT hc hP hC hZ' hI (hK hc)
    exact ⟨hc, h.causallyCompact hC (h.isClosed_le_of_Kminus hC
      (fun x => hD.Jminus_subset_closure_Kminus hP hZ' (hK hc) x
        (Precausality.mem_Jminus_singleton.2 (C.le_refl trivial)))
      (fun _ _ hxy => hD.Kminus_subset_of_le hc hP hZ' hI (hK hc) hxy)
      (fun x => let ⟨_, b, _, h1⟩ := hT' x; ⟨b, h1⟩) hL)⟩
  tfae_have 4 → 1 := fun h => h.complete
  tfae_finish

end Causality

end Causal
