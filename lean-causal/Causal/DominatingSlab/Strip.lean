import Causal.Determination
import Causal.GerochComplete.Attach
import Causal.Model.Complete
import Causal.Model.Determination
import Causal.Model.StaticCauchy

/-!
# A strip `J × X` of a static spacetime, transported to a space `M`

Target `T-loc-dominating-slab` (`programme/roadmap.toml`, DEC-386), part A; layer 3: the static spacetimes are imported. **No label is marked**: no label of
`ETT.tex`. Lecture notes: `lectures/ett/16-dominating.tex`, `thm:slab`.

> The slice is a Cauchy surface for $\mathscr C'$: along an inextensible causal curve, the position is a Lipschitz function of the time. If the time had a
> limit in $I'$ at one end of the curve, the position would converge too, since $d'$ is complete, and the curve could be continued by a vertical one. (proof of
> `thm:slab`, (2))

`X` is a geodesic metric space, `f : M → ℝ × X` an open embedding whose image is `J × X`.

* `stripCausality f`: the static causality over `X` (`staticCausality`), restricted to the open set `f(M)`, transported to `M` by `f`. It is the pullback
  `Causality.pullback`; `le_iff`: `p ≤_U q` iff a `1`-Lipschitz graph goes from `f p` to `f q` in `f(U)`.
* **`stripCausality.leNested_iff`**: a causality `C` of `M` is slower iff each relation `p ≤_U q` of `C` is given by such a graph in `f(U)`.
* `isCausal`, `stronglyCausal`, `causallyArcConnected`, `isClosed_setOf_le`, `limitsAttach`, `noCausalEndpoint`; `pastComplete` for a complete `X`; `dual_eq`.
* `exists_time_eq_of_pastInextensible`, `…_of_futureInextensible`: over a complete `X`, a curve which is inextensible at one end takes all the times of `J` on this
  side.
* **`stripCausality.isCauchySurface_slice`**, and `isCauchySurface_slice_of_leNested` for the slower causalities, by `Causality.isCauchySurface_of_leNested`.

## Hypothesis checklist

| the text | here |
|---|---|
| `J` an open interval | ✓ `J.OrdConnected`; it is open because `f` is an open embedding |
| `f` a homeomorphism `(t, x) ↦ (τ(t), x)` | ⚠ weakened: any open embedding with this image |
| `X` complete, geodesic | ✓ `X` complete only for the curves and the slices |
| `C` causally arc-connected, without end point, `≤` locally closed | ✓ those of `isCauchySurface_of_leNested` |

## SCOPE (disclosed)

* The slices, and the domains used in `Causal.DominatingSlab.Slab`, are those of the whole strip; no form for an open set of the strip is given.
* `stripCausality.le_top_iff`, `isClosed_setOf_le` and `limitsAttach` ask that the image is a strip `J × X`; the causality is defined for any open embedding.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Metric Causality

universe u v

variable {M : Type u} [TopologicalSpace M] {X : Type v} [MetricSpace X] [GeodesicSpace X] {f : M → ℝ × X}

/-- **The static causality over `X`, restricted to the open set `f(M)` of `ℝ × X`, and transported to `M` by `f`**, for an open
embedding `f : M → ℝ × X`: `p ≤_U q` iff `f p ≤_{f(U)} f q` (`stripCausality.le_iff`). -/
noncomputable def stripCausality (f : M → ℝ × X) (hf : IsOpenEmbedding f) : Causality M :=
  (staticCausality X).pullback hf.continuous hf.isOpenMap

namespace stripCausality

variable {hf : IsOpenEmbedding f} {U : Opens M} {p q : M} {J : Set ℝ}

theorem le_iff : (stripCausality f hf).le U p q ↔ staticLe (f '' U) (f p) (f q) :=
  ((staticCausality X).pullback_le_lt_iff_of_injective hf.injective (V := U)
    (U := ⟨f '' U, hf.isOpenMap _ U.isOpen⟩) rfl p q).1

theorem lt_iff : (stripCausality f hf).lt U p q ↔ staticLt (f '' U) (f p) (f q) :=
  ((staticCausality X).pullback_le_lt_iff_of_injective hf.injective (V := U)
    (U := ⟨f '' U, hf.isOpenMap _ U.isOpen⟩) rfl p q).2

/-- **A causality of `M` is slower than the strip** iff each of its relations `p ≤_U q` is given by a curve of `f(U)` whose position is
`1`-Lipschitz in the time. -/
theorem leNested_iff {C : Causality M} : C.LeNested (stripCausality f hf) ↔
    ∀ (U : Opens M) (p q : M), C.le U p q → (f p).1 ≤ (f q).1 ∧
      ∃ γ : ℝ → X, γ (f p).1 = (f p).2 ∧ γ (f q).1 = (f q).2 ∧ StaticCurve 1 (f '' U) γ (f p).1 (f q).1 :=
  ⟨fun h _ _ _ hpq => le_iff.1 (h hpq), fun h _ _ _ hpq => le_iff.2 (h _ _ _ hpq)⟩

theorem le_top_static (h : (stripCausality f hf).le ⊤ p q) : (staticCausality X).le ⊤ (f p) (f q) :=
  (le_iff.1 h).mono (subset_univ _)

theorem dist_le (h : (stripCausality f hf).le U p q) : dist (f p).2 (f q).2 ≤ (f q).1 - (f p).1 := (le_iff.1 h).dist_le

theorem time_le (h : (stripCausality f hf).le U p q) : (f p).1 ≤ (f q).1 := (le_iff.1 h).1

theorem time_lt (h : (stripCausality f hf).le U p q) (hne : p ≠ q) : (f p).1 < (f q).1 :=
  (time_le h).lt_of_ne fun h1 => hne (hf.injective ((le_iff.1 h).eq_of_fst_eq h1))

theorem isCausal : (stripCausality f hf).IsCausal := fun _ _ h h' =>
  hf.injective (staticCausality.isCausal (le_top_static h) (le_top_static h'))

/-- **On the whole strip**, `p ≤ q` iff the distance of the positions is at most the difference of the times. -/
theorem le_top_iff (hr : range f = J ×ˢ univ) (hJ : J.OrdConnected) :
    (stripCausality f hf).le ⊤ p q ↔ dist (f p).2 (f q).2 ≤ (f q).1 - (f p).1 := by
  refine ⟨dist_le, fun h => le_iff.2 ?_⟩
  obtain ⟨h1, γ, h2, h3, h4⟩ := staticLe_univ_iff.2 h
  refine ⟨h1, γ, h2, h3, h4.lip, fun τ hτ => ?_⟩
  have hp : f p ∈ J ×ˢ univ := hr ▸ mem_range_self p
  have hq : f q ∈ J ×ˢ univ := hr ▸ mem_range_self q
  rw [Opens.coe_top, image_univ, hr]
  exact ⟨hJ.out hp.1 hq.1 hτ, trivial⟩

omit [GeodesicSpace X] in
/-- A curve of the static spacetime in `f(U)` is one of the strip in `U`. -/
theorem exists_curve [Nonempty M] {r : Opens (ℝ × X) → ℝ × X → ℝ × X → Prop} {r' : Opens M → M → M → Prop}
    (hrr : ∀ (V : Opens M) x y, r ⟨f '' V, hf.isOpenMap _ V.isOpen⟩ (f x) (f y) → r' V x y) {c : ℝ → ℝ × X}
    (hc : CurveOn r ⟨f '' U, hf.isOpenMap _ U.isOpen⟩ c 0 1) (h0 : c 0 = f p) (h1 : c 1 = f q) :
    ∃ d : ℝ → M, CurveOn r' U d 0 1 ∧ d 0 = p ∧ d 1 = q := by
  have hinv : ∀ x, Function.invFun f (f x) = x := Function.leftInverse_invFun hf.injective
  have hfd : ∀ t ∈ Icc (0 : ℝ) 1, f (Function.invFun f (c t)) = c t := fun t ht => by
    obtain ⟨x, -, hx⟩ := hc.mem t ht
    rw [← hx, hinv]
  refine ⟨fun t => Function.invFun f (c t), ⟨fun t ht => ?_, fun t ht N hN htN => ?_⟩, by simp only [h0, hinv],
    by simp only [h1, hinv]⟩
  · obtain ⟨x, hx, hx'⟩ := hc.mem t ht
    rw [← hx', hinv]; exact hx
  · obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht ⟨f '' N, hf.isOpenMap _ N.isOpen⟩ (image_mono hN) ⟨_, htN, hfd t ht⟩
    refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => hrr N _ _ ?_⟩
    rw [hfd s hs, hfd s' hs']
    exact hrel s hs s' hs' h1 h2 h3

theorem causallyArcConnected : (stripCausality f hf).CausallyArcConnected := by
  refine causallyArcConnectedOn_iff.2 fun U _ p q => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨c, hc, h0, h1⟩ := ((staticCausality.causallyArcConnected (X := X)) ⟨f '' U, hf.isOpenMap _ U.isOpen⟩ le_top
      (f p) (f q)).1.1 (le_iff.1 h)
    haveI : Nonempty M := ⟨p⟩
    exact exists_curve (hf := hf) (r' := (stripCausality f hf).le) (fun _ _ _ h => le_iff.2 h) hc h0 h1
  · obtain ⟨c, hc, h0, h1⟩ := ((staticCausality.causallyArcConnected (X := X)) ⟨f '' U, hf.isOpenMap _ U.isOpen⟩ le_top
      (f p) (f q)).2.1 (lt_iff.1 h)
    haveI : Nonempty M := ⟨p⟩
    exact exists_curve (hf := hf) (r' := (stripCausality f hf).lt) (fun _ _ _ h => lt_iff.2 h) hc h0 h1

theorem stronglyCausal : (stripCausality f hf).StronglyCausal := fun p U hU => by
  obtain ⟨V, hV, hVU, hconv⟩ := staticCausality.stronglyCausal (f p) (f '' U) (hf.isOpenMap.image_mem_nhds hU)
  refine ⟨f ⁻¹' V, hf.continuous.continuousAt hV, fun x hx => ?_, fun _ _ => trivial, fun x hx y hy z hz => ?_⟩
  · obtain ⟨x', hx', he⟩ := hVU hx
    exact hf.injective he ▸ hx'
  · rw [mem_diamond] at hz
    exact hconv.2 _ hx _ hy (mem_diamond.2 ⟨le_top_static hz.1, le_top_static hz.2⟩)

theorem isClosed_setOf_le (hr : range f = J ×ˢ univ) (hJ : J.OrdConnected) :
    IsClosed {z : M × M | (stripCausality f hf).le ⊤ z.1 z.2} := by
  have : {z : M × M | (stripCausality f hf).le ⊤ z.1 z.2} = {z | dist (f z.1).2 (f z.2).2 ≤ (f z.2).1 - (f z.1).1} := by
    ext z; exact le_top_iff (hf := hf) hr hJ
  rw [this]
  have := hf.continuous
  exact isClosed_le (by fun_prop) (by fun_prop)

theorem limitsAttach (hr : range f = J ×ˢ univ) (hJ : J.OrdConnected) : (stripCausality f hf).LimitsAttach :=
  stronglyCausal.limitsAttach causallyArcConnected (isClosed_setOf_le hr hJ)

theorem noCausalEndpoint : (stripCausality f hf).NoCausalEndpoint := by
  -- vertical segments through `f p`, inside the open set `f(M)`
  have key : ∀ p : M, ∃ ε > 0, ∀ s, |s| ≤ ε → ((f p).1 + s, (f p).2) ∈ range f := fun p => by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hf.isOpen_range (f p) (mem_range_self p)
    refine ⟨ε / 2, by positivity, fun s hs => hb ?_⟩
    rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left, max_eq_left (abs_nonneg _)]
    linarith
  have hc : ∀ (x : X) (a b : ℝ), LipOn 1 (fun _ => x) a b := fun x a b s _ s' _ => by simp
  refine ⟨noPastEndpoint_def.2 fun p h => ?_, fun p h => ?_⟩
  · obtain ⟨ε, hε, hb⟩ := key p
    obtain ⟨q, hq⟩ := hb (-ε) (by rw [abs_neg, abs_of_pos hε])
    have h1 : (stripCausality f hf).le ⊤ q p := le_iff.2 ⟨by rw [hq]; simp [hε.le], fun _ => (f p).2, by rw [hq], rfl, hc _ _ _,
      fun τ hτ => by
        rw [Opens.coe_top, image_univ]
        rw [hq] at hτ
        have := hb (τ - (f p).1) (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
        rwa [add_sub_cancel] at this⟩
    have h2 : q ∈ (stripCausality f hf).Jminus ⊤ {p} := by simpa using h1
    rw [h] at h2
    rw [mem_singleton_iff.1 h2] at hq
    have := congrArg Prod.fst hq
    simp only at this
    linarith
  · obtain ⟨ε, hε, hb⟩ := key p
    obtain ⟨q, hq⟩ := hb ε (by rw [abs_of_pos hε])
    have h1 : (stripCausality f hf).le ⊤ p q := le_iff.2 ⟨by rw [hq]; simp [hε.le], fun _ => (f p).2, rfl, by rw [hq], hc _ _ _,
      fun τ hτ => by
        rw [Opens.coe_top, image_univ]
        rw [hq] at hτ
        have := hb (τ - (f p).1) (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
        rwa [add_sub_cancel] at this⟩
    have h2 : q ∈ (stripCausality f hf).Jplus ⊤ {p} := by simpa using h1
    rw [h] at h2
    rw [mem_singleton_iff.1 h2] at hq
    have := congrArg Prod.fst hq
    simp only at this
    linarith

/-! ### Complete positions: the times and the positions along a curve -/

variable [CompleteSpace X]

omit [GeodesicSpace X] in
/-- A sequence of the strip whose times converge in `J`, the positions being `1`-Lipschitz in the time, converges. -/
theorem exists_tendsto (hf : IsOpenEmbedding f) (hr : range f = J ×ˢ univ) {x : ℕ → M} (hx : ∀ m n, dist (f (x m)).2 (f (x n)).2 ≤ |(f (x m)).1 - (f (x n)).1|)
    {T : ℝ} (hT : T ∈ J) (hlim : Tendsto (fun n => (f (x n)).1) atTop (𝓝 T)) :
    ∃ p, (f p).1 = T ∧ Tendsto x atTop (𝓝 p) := by
  have hc : CauchySeq fun n => (f (x n)).2 := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε
    exact ⟨N, fun m hm n hn => (hx m n).trans_lt (by simpa [Real.dist_eq] using hN m hm n hn)⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨p, hp⟩ : (T, z) ∈ range f := hr ▸ ⟨hT, trivial⟩
  refine ⟨p, by rw [hp], hf.isInducing.tendsto_nhds_iff.2 ?_⟩
  rw [hp]
  exact hlim.prodMk_nhds hz

omit [CompleteSpace X] in
theorem dist_le_abs (h : (stripCausality f hf).le ⊤ p q) : dist (f p).2 (f q).2 ≤ |(f p).1 - (f q).1| := by
  rw [abs_sub_comm]; exact (dist_le h).trans (le_abs_self _)

theorem pastComplete (hr : range f = J ×ˢ univ) (hJ : J.OrdConnected) : (stripCausality f hf).PastComplete := by
  intro x q hx hq
  have hbdd : BddBelow (range fun n => (f (x n)).1) := ⟨(f q).1, by rintro _ ⟨n, rfl⟩; exact time_le (hq n)⟩
  have hlim := tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => time_le (hx n)) hbdd
  have hmem : ∀ p : M, (f p).1 ∈ J := fun p => (hr ▸ mem_range_self p : f p ∈ J ×ˢ univ).1
  have hcmp : ∀ m n, dist (f (x m)).2 (f (x n)).2 ≤ |(f (x m)).1 - (f (x n)).1| := fun m n => by
    rcases le_total m n with h | h
    · rw [dist_comm, abs_sub_comm]; exact dist_le_abs (hf := hf) (Causality.le_of_antitone hx h)
    · exact dist_le_abs (hf := hf) (Causality.le_of_antitone hx h)
  obtain ⟨p, -, hp⟩ := exists_tendsto hf hr hcmp (hJ.out (hmem q) (hmem (x 0))
    ⟨le_ciInf fun n => time_le (hq n), ciInf_le hbdd 0⟩) hlim
  exact ⟨p, hp⟩

/-- **A curve which ends at a time `≥ a`, and is inextensible before its beginning, has an event at the time `a`**, for each time `a`
of the strip. -/
theorem exists_time_eq_of_pastInextensible [T2Space M] (hr : range f = J ×ˢ univ) (hJ : J.OrdConnected) {a : ℝ} (ha : a ∈ J)
    {I : Set ℝ} {c : ℝ → M} (hc : (stripCausality f hf).PastInextensible ⊤ I c) {b : ℝ} (hb : b ∈ I) (hab : a ≤ (f (c b)).1) :
    ∃ s ∈ I, s ≤ b ∧ (f (c s)).1 = a := by
  by_contra hne
  push Not at hne
  have hcont : ∀ s ∈ I, ContinuousOn (fun t => (f (c t)).1) (Icc s b) := fun s hs =>
    (continuous_fst.comp hf.continuous).comp_continuousOn
      (CurveOn.continuousOn (stripCausality f hf).isRelFamily_le (hc.1.curve s hs b hb))
  have hpos : ∀ s ∈ I, a < (f (c s)).1 := fun s hs => by
    rcases le_total s b with hsb | hsb
    · by_contra h
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hsb (hcont s hs) ⟨not_lt.1 h, hab⟩
      exact hne t (hc.1.ordConnected.out hs hb ht) ht.2 ht0
    · exact (hab.lt_of_ne fun h => hne b hb le_rfl h.symm).trans_le (time_le (hc.1.le_of_le hb hs hsb))
  have hcmp : ∀ s ∈ I, ∀ s' ∈ I, dist (f (c s)).2 (f (c s')).2 ≤ |(f (c s)).1 - (f (c s')).1| := fun s hs s' hs' => by
    rcases le_total s s' with h | h
    · exact dist_le_abs (hf := hf) (hc.1.le_of_le hs hs' h)
    · rw [dist_comm, abs_sub_comm]; exact dist_le_abs (hf := hf) (hc.1.le_of_le hs' hs h)
  -- the infimum `T` of the times, and the limit of the positions
  set A : Set ℝ := (fun s => (f (c s)).1) '' I with hA
  have hAne : A.Nonempty := ⟨_, b, hb, rfl⟩
  have hAb : BddBelow A := ⟨a, by rintro _ ⟨s, hs, rfl⟩; exact (hpos s hs).le⟩
  obtain ⟨u, -, hu, huA⟩ := exists_seq_tendsto_sInf hAne hAb
  choose s hs hsu using huA
  have hmem : ∀ p : M, (f p).1 ∈ J := fun p => (hr ▸ mem_range_self p : f p ∈ J ×ˢ univ).1
  have hT : sInf A ∈ J := hJ.out ha (hmem (c b))
    ⟨le_csInf hAne (by rintro _ ⟨s, hs, rfl⟩; exact (hpos s hs).le), csInf_le hAb ⟨b, hb, rfl⟩⟩
  obtain ⟨q, hq1, hq2⟩ := exists_tendsto hf hr (x := fun n => c (s n)) (fun m n => hcmp _ (hs m) _ (hs n)) hT
    (by simpa only [hsu] using hu)
  refine hc.2 ((pastComplete hr hJ).pastExtensible_of_forall_le causallyArcConnected (fun p => (limitsAttach hr hJ p).1)
    (noPastEndpoint_def.1 noCausalEndpoint.1) hc.1 (q := q) fun t ht => (le_top_iff hr hJ).2 ?_)
  have h1 : Tendsto (fun n => f (c (s n))) atTop (𝓝 (f q)) := (hf.continuous.tendsto q).comp hq2
  have h2 : dist (f (c t)).2 (f q).2 ≤ |(f (c t)).1 - (f q).1| :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist ((continuous_snd.tendsto _).comp h1))
      ((tendsto_const_nhds.sub ((continuous_fst.tendsto _).comp h1)).abs) fun n => hcmp t ht _ (hs n)
  rw [dist_comm]
  rwa [abs_of_nonneg (by rw [hq1]; exact sub_nonneg.2 (csInf_le hAb ⟨t, ht, rfl⟩))] at h2

/-! ### Time reversal -/

omit [GeodesicSpace X] [CompleteSpace X] in
theorem isOpenEmbedding_flip (hf : IsOpenEmbedding f) : IsOpenEmbedding (flipT ∘ f) :=
  (flipHomeo X).isOpenEmbedding.comp hf

omit [CompleteSpace X] in
/-- The opposite of the strip is the strip of `(t, x) ↦ (-t, x)`. -/
theorem dual_eq : (stripCausality f hf).dual = stripCausality (flipT ∘ f) (isOpenEmbedding_flip hf) := by
  have himg : ∀ U : Opens M, flipT ∘ f '' U = flipT ⁻¹' (f '' U) := fun U => by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp⟩
    · rintro ⟨x, hx, h⟩; exact ⟨x, hx, by simp [h]⟩
  refine Causality.ext ?_ ?_
  · funext U p q
    refine propext ?_
    show (stripCausality f hf).le U q p ↔ _
    rw [le_iff, le_iff, himg]
    exact staticLe_flip_iff.symm
  · funext U p q
    refine propext ?_
    show (stripCausality f hf).lt U q p ↔ _
    rw [lt_iff, lt_iff, himg]
    exact staticLt_flip_iff.symm

theorem exists_time_eq_of_futureInextensible [T2Space M] (hr : range f = J ×ˢ univ) (hJ : J.OrdConnected) {a : ℝ} (ha : a ∈ J)
    {I : Set ℝ} {c : ℝ → M} (hc : (stripCausality f hf).FutureInextensible ⊤ I c) {b : ℝ} (hb : b ∈ I) (hab : (f (c b)).1 ≤ a) :
    ∃ s ∈ I, b ≤ s ∧ (f (c s)).1 = a := by
  have hc' := dual_pastInextensible_iff.2 hc
  rw [dual_eq] at hc'
  have hr' : range (flipT ∘ f) = (-J) ×ˢ (univ : Set X) := by
    rw [range_comp, hr]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨by simpa using hw.1, trivial⟩
    · rintro ⟨hz, -⟩; exact ⟨flipT z, ⟨hz, trivial⟩, flipT_flipT⟩
  obtain ⟨s, hs, h1, h2⟩ := exists_time_eq_of_pastInextensible hr' (J := -J) ⟨fun x hx y hy z hz => hJ.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩ (a := -a) (by simpa using ha) hc'
    (b := -b) (by simpa using hb) (by simpa using hab)
  exact ⟨-s, hs, by linarith, by simpa using h2⟩

/-- **Each slice of a strip is a Cauchy surface**, if `X` is complete. -/
theorem isCauchySurface_slice [T2Space M] (hr : range f = J ×ˢ univ) (hJ : J.OrdConnected) {a : ℝ} (ha : a ∈ J) :
    (stripCausality f hf).IsCauchySurface {p | (f p).1 = a} := by
  intro I c hc
  obtain ⟨hc1, hc2⟩ := inextensible_iff.1 hc
  obtain ⟨b, hb⟩ := hc.1.nonempty
  have hex : ∃ s ∈ I, (f (c s)).1 = a := by
    rcases le_total a (f (c b)).1 with h | h
    · obtain ⟨s, hs, -, h1⟩ := exists_time_eq_of_pastInextensible hr hJ ha hc1 hb h
      exact ⟨s, hs, h1⟩
    · obtain ⟨s, hs, -, h1⟩ := exists_time_eq_of_futureInextensible hr hJ ha hc2 hb h
      exact ⟨s, hs, h1⟩
  obtain ⟨s, hs, hsa⟩ := hex
  refine ⟨c s, ⟨⟨s, hs, rfl⟩, hsa⟩, ?_⟩
  rintro _ ⟨⟨t, ht, rfl⟩, hta⟩
  have hta : (f (c t)).1 = a := hta
  by_contra hne
  rcases le_total s t with h | h
  · have := time_lt (hc.1.le_of_le hs ht h) (Ne.symm hne)
    linarith
  · have := time_lt (hc.1.le_of_le ht hs h) hne
    linarith

/-- **Each slice of a strip is a Cauchy surface for the slower causalities**, by `isCauchySurface_of_leNested`. -/
theorem isCauchySurface_slice_of_leNested [T2Space M] (hr : range f = J ×ˢ univ) (hJ : J.OrdConnected) {C : Causality M}
    (h : C.LeNested (stripCausality f hf)) (hC : C.CausallyArcConnected) (hE : C.NoCausalEndpoint) (hL : C.SmallClosedLe)
    {a : ℝ} (ha : a ∈ J) : C.IsCauchySurface {p | (f p).1 = a} :=
  isCauchySurface_of_leNested h hC hE hL isCausal (isCauchySurface_slice hr hJ ha)

end stripCausality

end Causal
