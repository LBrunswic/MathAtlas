import GX.Lorentz.Bridge
import GX.BTZ.CausalityGlues

/-!
# BBS § 6.3, stable causality for lean-causal Causalities: domination `g ≺ g′` read through the relations, chronology, stable causality, and the cited theorem of [BEE96] as the named input `BEE96StableTime`

Target `T-bbs-s6-stable-defs` (`roadmap/roadmap.toml`; DEC-213 (widened: definitional choices),
DEC-214, DEC-259 (c)). Source `papers/bbs/legacy/labeled/colI_v1.tex`, sub.singtime. Imports the
strict `GX.Lorentz.Bridge` only (through it the strict lean-causal `Causal.Lines` and
`Causal.Morphism`, DEC-33); no GX geometry. **0 `sorry`**, standard axioms only.

`bbsdef:two_lorentzian_metrics_same` — `colI_v1.tex:2379`, and
`bbsdef:lorentzian_metric_stably_causal` — `colI_v1.tex:2387`, in the relational reading DEC-259 (c),
which is not the printed one; not marked here. The printed definitions, on tangent vectors, are in
`GX/Lorentz/MetricDomination.lean` (DEC-336); the relational ones serve the singular `g₀`.
`bbsthm:stabletime` — `colI_v1.tex:2394`, cited ([BEE96]), carried here as the named
hypothesis `GX.BEE96StableTime` (a `def`, never an axiom); not marked. In the printed notions it is
proved: `GX/Lorentz/MetricTimeSmooth.lean` (DEC-342).

> Let $g$, $g'$ be two Lorentzian metrics on the same manifold $X$. Then, $g'$ dominates $g$ if
> every causal tangent vector for $g$ is time-like for $g'$. We denote this relation by
> $g \prec g'$. (l.2380–2383)
>
> A Lorentzian metric $g$ is stably causal if there is a metric $g'$ such that $g \prec g'$, and
> such that $(X, g')$ is chronological, i.e. admits no periodic time-like curve. (l.2389–2391)
>
> A Lorentzian manifold $(M, g)$ admits a time function if and only if it is \textit{stably
> causal.} Moreover, when a time function exists, then there is a smooth time function.
> (l.2395–2398)

## Main declarations

* **Domination** (§ 1): `GX.Dominates g g′` — every point has a basis of open neighbourhoods `U`
  on which `y ≤_{g,U} z`, `y ≠ z` imply `y ≪_{g′,U} z`; `GX.Dominates.of_forall` (a global
  inclusion suffices), `GX.Dominates.mono` (a smaller `≤`, a larger `≪`).
* **Chronology and stable causality** (§ 2): `GX.IsChronological g` (no `x ≪_M x`),
  `GX.IsChronological.not_lt` (no `x ≪_U x` on any open `U`), `GX.IsChronological.mono`;
  `GX.IsStablyCausal g`; `GX.IsStablyCausal.locally_antisymm` (a stably causal Causality has, at
  every point, a basis of neighbourhoods on which `≤_U` is antisymmetric);
  `GX.isChronological_of_isTimeFunction` (a Causality with a time function is chronological).
* **The cited input** (§ 3): `GX.BEE96StableTime g`, the equivalence « stably causal ⇔ some time
  function ».
* **Instances** (§ 4): `GX.dominates_lightlikeLine_timelikeLine`,
  `GX.dominates_timelikeLine_timelikeLine`, `GX.isChronological_timelikeLine`,
  `GX.isStablyCausal_timelikeLine`, `GX.isStablyCausal_lightlikeLine`; domination is not
  trivial, `GX.not_dominates_timelikeLine_lightlikeLine`; both sides of the cited input hold on
  the two lines, `GX.bee96StableTime_timelikeLine`, `GX.bee96StableTime_lightlikeLine`
  (`GX.lightlikeLine_isTimeFunction_id`).
* **The cited input is not a theorem of Causalities** (§ 5): both implications fail for general
  lean-causal Causalities, so `BEE96StableTime` cannot be dropped, and its truth for smooth
  metrics is not established in this reading (SCOPE (d)): `GX.StableTime.pointCausality` on `PUnit` is stably causal with no time
  function (`GX.StableTime.not_bee96StableTime_point`; a time function is an open map to `ℝ`);
  `GX.StableTime.fibreCausality` on `ℝ × ℝ` (`≤_U` joins two points by a vertical segment in `U`,
  `≪ = ∅`) has the time function `Prod.fst` and is not stably causal
  (`GX.StableTime.not_bee96StableTime_fibre`). Neither refutes the paper, whose theorem is about
  smooth Lorentzian metrics.

## Hypothesis checklist

| BBS / target | here |
|---|---|
| « two Lorentzian metrics on the same manifold $X$ » (l.2380) | ⚠ read (DEC-259 (c)): two lean-causal `Causal.Causality` on one topological space `M`, no manifold structure |
| « every causal tangent vector for $g$ is time-like for $g'$ » (l.2381–2382) | ⚠ read (DEC-259 (c)): locally, `y ≤_{g,U} z`, `y ≠ z` ⇒ `y ≪_{g′,U} z`, on a basis of neighbourhoods of every point |
| « chronological, i.e. admits no periodic time-like curve » (l.2390–2391) | ⚠ read (DEC-259 (c)): no `x ≪_M x` (`IsChronological`) |
| « admits a time function » (l.2395) | ⚠ read (DEC-259 (c)): `Causal.Causality.IsTimeFunction`, a strong morphism to the time-like line (ETT's `defi:fonction_temps`, DEC-10) |
| [BEE96] (l.2394) | the named input `BEE96StableTime`, stated, not proved; its « smooth time function » clause recorded here, not stated (no smooth structure in the vocabulary) |

## SCOPE (disclosed)

* **(a) The tangent and the relational dominations.** The printed domination is tangent-level.
  For smooth Lorentzian metrics it implies the relational one on every open `U`, with no
  compactness argument: a `g`-causal curve inside `U` has `g`-causal, hence `g′`-time-like,
  tangents, so it is a `g′`-time-like curve inside `U`. The relational form is **strictly weaker**:
  the converse is false: let the cone of `g′` touch that of `g` along one null direction at a single
  point `x` only; tangent domination fails at `x` (a `g`-null vector is `g′`-null there), while a
  `g`-causal curve between distinct points is `g′`-time-like off `x`, so relational domination
  holds. So `IsStablyCausal` is a priori **weaker**
  than the printed notion even for smooth metrics: its witness `g′` is any Causality, dominating
  `g` relationally only, not the Causality of a smooth metric dominating `g` tangentially. No
  Lorentzian metric object is built here (DEC-259 (c), DEC-262 (b)); it is in
  `GX/Lorentz/MetricDomination.lean`, where the implication is proved for a time-oriented `g`, the
  Causalities of the two metrics being given (`GX.MetricDomination.LorentzMetric.Dominates.relational`).
  The counterexample is not formalized. The relational form is not monotone in `U` (the `≪_{g′,U}`
  of a smaller `U` is smaller), which is why it is asked on a basis of neighbourhoods;
  transitivity of `≺` is not claimed.
* **(b) Chronology.** For the Causality of a time-oriented smooth metric on a manifold without boundary,
  « no periodic time-like curve » is « no `x ≪_M x` »
  (`GX.TimelikeCorners.isChronological_iff_relational`); for a general Causality the relational form is the
  definition of record.
* **(c) Time functions.** The time function of this file is ETT's (DEC-10), strict along time-like curves
  only. For § 6.3 the one of record is « strictly increasing along any future oriented causal curve »
  (l.2375–2376): DEC-340, `GX/Lorentz/TemporalMetric.lean` (`Causal.Causality.IsTimeFunction.strictMonoOn` gives one direction in lean-causal).
* **(d) The cited theorem.** `BEE96StableTime g` is a named input whose truth for smooth
  Lorentzian metrics is **not established in this reading**. Its direction « stably causal ⇒ time
  function » asks more than [BEE96], whose hypothesis is stable causality in the printed sense
  (SCOPE (a)): here the witness is an arbitrary Causality dominating `g` relationally only, so
  `BEE96StableTime g` may be false for a smooth causal metric `g` that is not stably causal in the
  printed sense. The other one is false for `−du dv` on `ℝ × 𝕊¹`
  (`GX/Lorentz/TemporalMetric.lean`). It fails for general Causalities in both directions (§ 5). **Before any theorem
  assumes it**, the witness must be restricted (for example to the Causalities of smooth metrics
  dominating `g` tangentially), or an OQ ruled. The singular spacetimes of § 6 (whose Causality
  of record is `GX.SingularChartStructure.adsParticleCausality`) are not smooth:
  `bbslem:singstable` and `bbsrem:stablecausal` are not here: `GX.RegularMetric`, `GX.SingularDomination`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `337f2ca`
through `GX.Lorentz.Bridge`.
-/

noncomputable section

open Set TopologicalSpace Topology

namespace GX

universe u

variable {M : Type u} [TopologicalSpace M]

/-! ### § 1. Domination -/

/-- `bbsdef:two_lorentzian_metrics_same` (l.2380–2383), in the relational reading DEC-259 (c); the
printed one is `GX.MetricDomination.LorentzMetric.Dominates` (DEC-336):
`g′` **dominates** `g`, `g ≺ g′`, when every point has a basis of open neighbourhoods `U` on
which a `g`-causal relation `y ≤_{g,U} z` between distinct points is `g′`-chronological,
`y ≪_{g′,U} z`. The printed tangent-level form (every `g`-causal vector is `g′`-time-like)
implies it, on every open `U`, for smooth metrics; the converse fails (SCOPE (a)). -/
def Dominates (g g' : Causal.Causality M) : Prop :=
  ∀ x : M, ∀ W ∈ 𝓝 x, ∃ U : Opens M, x ∈ U ∧ (U : Set M) ⊆ W ∧
    ∀ y z : M, g.le U y z → y ≠ z → g'.lt U y z

/-- A global inclusion of the distinct-point causal relation in the chronological one gives
domination. -/
theorem Dominates.of_forall {g g' : Causal.Causality M}
    (h : ∀ (U : Opens M) (y z : M), g.le U y z → y ≠ z → g'.lt U y z) : Dominates g g' := by
  exact fun x W hW => ⟨⟨interior W, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hW,
    interior_subset, h _⟩

/-- Domination is antitone in the dominated causal relation and monotone in the dominating
chronological one. -/
theorem Dominates.mono {g₁ g₂ g₁' g₂' : Causal.Causality M} (h : Dominates g₂ g₂')
    (hle : ∀ (U : Opens M) (y z : M), g₁.le U y z → g₂.le U y z)
    (hlt : ∀ (U : Opens M) (y z : M), g₂'.lt U y z → g₁'.lt U y z) : Dominates g₁ g₁' := by
  intro x W hW
  obtain ⟨U, hxU, hUW, hU⟩ := h x W hW
  exact ⟨U, hxU, hUW, fun y z hyz hne => hlt U y z (hU y z (hle U y z hyz) hne)⟩

/-! ### § 2. Chronology and stable causality -/

/-- « chronological, i.e. admits no periodic time-like curve » (l.2390–2391), in the relational
reading DEC-259 (c): no point is in its own chronological future in `M`. -/
def IsChronological (g : Causal.Causality M) : Prop := ∀ x : M, ¬ g.lt ⊤ x x

/-- A chronological Causality has no `x ≪_U x` on any open `U`. -/
theorem IsChronological.not_lt {g : Causal.Causality M} (h : IsChronological g) (U : Opens M)
    (x : M) : ¬ g.lt U x x := by
  exact fun hx => h x (g.lt_mono le_top hx)

/-- Chronology passes to a smaller chronological relation. -/
theorem IsChronological.mono {g g' : Causal.Causality M} (h : IsChronological g)
    (hlt : ∀ (U : Opens M) (y z : M), g'.lt U y z → g.lt U y z) : IsChronological g' := by
  exact fun x hx => h x (hlt ⊤ x x hx)

/-- `bbsdef:lorentzian_metric_stably_causal` (l.2389–2391), in the relational reading DEC-259 (c); the
printed one is `GX.MetricDomination.LorentzMetric.IsStablyCausal` (DEC-336):
`g` is **stably causal** when some chronological Causality `g′` dominates it. -/
def IsStablyCausal (g : Causal.Causality M) : Prop :=
  ∃ g' : Causal.Causality M, Dominates g g' ∧ IsChronological g'

/-- A stably causal Causality is locally causal: every point has a basis of open neighbourhoods
`U` on which `≤_U` is antisymmetric. -/
theorem IsStablyCausal.locally_antisymm {g : Causal.Causality M} (h : IsStablyCausal g) (x : M)
    (W : Set M) (hW : W ∈ 𝓝 x) : ∃ U : Opens M, x ∈ U ∧ (U : Set M) ⊆ W ∧
      ∀ y z : M, g.le U y z → g.le U z y → y = z := by
  obtain ⟨g', hdom, hchr⟩ := h
  obtain ⟨U, hxU, hUW, hU⟩ := hdom x W hW
  refine ⟨U, hxU, hUW, fun y z hyz hzy => ?_⟩
  by_contra hne
  exact hchr.not_lt U y (g'.lt_trans (hU y z hyz hne) (hU z y hzy (Ne.symm hne)))

/-- Stable causality passes to a smaller causal relation. -/
theorem IsStablyCausal.mono {g₁ g₂ : Causal.Causality M} (h : IsStablyCausal g₂)
    (hle : ∀ (U : Opens M) (y z : M), g₁.le U y z → g₂.le U y z) : IsStablyCausal g₁ := by
  obtain ⟨g', hdom, hchr⟩ := h
  exact ⟨g', hdom.mono hle (fun _ _ _ h => h), hchr⟩

/-- A Causality with a time function is chronological. -/
theorem isChronological_of_isTimeFunction {g : Causal.Causality M} {T : M → ℝ}
    (hT : g.IsTimeFunction T) : IsChronological g := by
  exact fun x hx => lt_irrefl _ (hT.lt hx)

/-! ### § 3. The cited input -/

/-- `bbsthm:stabletime` (l.2394–2398, « [See \cite{beem}] »): the theorem of Beem–Ehrlich–Easley
([BEE96], Global Lorentzian Geometry), as a **named hypothesis** on a Causality `g`: `g` is stably
causal iff it admits a time function. It is a `def`, never an axiom (DEC-259 (c)), and its truth for
smooth Lorentzian metrics is **not established in this reading**: the witness of `IsStablyCausal`
is an arbitrary Causality dominating `g` relationally only (strictly weaker than the printed
tangent domination, SCOPE (a)), so « stably causal ⇒ time function » asks more than [BEE96] and
may fail for a smooth causal metric that is not stably causal in the printed sense. Before any
theorem assumes it, the witness must be restricted (for example to the Causalities of smooth
metrics dominating `g` tangentially), or an OQ ruled (SCOPE (d)). It fails for general
Causalities in both directions (`GX.StableTime.not_bee96StableTime_point`,
`GX.StableTime.not_bee96StableTime_fibre`). The printed « Moreover, when a time function exists,
then there is a smooth time function » is part of the cited input and is not stated: the
vocabulary carries no smooth structure (a smooth atlas on a spacetime with particles, in the place of the coordinates of
sub.localcoord, is `GX.ParticleAtlas.smoothAtlas`, `GX/Lorentz/ParticleAtlas.lean`). -/
def BEE96StableTime (g : Causal.Causality M) : Prop :=
  IsStablyCausal g ↔ ∃ T : M → ℝ, g.IsTimeFunction T

/-! ### § 4. Instances on the time-like and light-like lines -/

/-- The time-like line dominates the light-like line. -/
theorem dominates_lightlikeLine_timelikeLine :
    Dominates Causal.lightlikeLine Causal.timelikeLine := by
  exact Dominates.of_forall fun _ _ _ h hne => ⟨lt_of_le_of_ne h.1 hne, h.2⟩

/-- The time-like line dominates itself (it has no light-like direction). -/
theorem dominates_timelikeLine_timelikeLine :
    Dominates Causal.timelikeLine Causal.timelikeLine := by
  exact Dominates.of_forall fun _ _ _ h hne => ⟨lt_of_le_of_ne h.1 hne, h.2⟩

/-- Domination is not trivial: the light-like line, whose `≪` is empty, dominates nothing with a
non-trivial causal relation, the time-like line in particular. -/
theorem not_dominates_timelikeLine_lightlikeLine :
    ¬ Dominates Causal.timelikeLine Causal.lightlikeLine := by
  intro h
  obtain ⟨U, hxU, -, hU⟩ := h 0 univ Filter.univ_mem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 U.isOpen 0 hxU
  have hsub : Icc (0 : ℝ) (ε / 2) ⊆ (U : Set ℝ) := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  exact hU 0 (ε / 2) ⟨by positivity, hsub⟩ (by positivity : (0 : ℝ) < ε / 2).ne

/-- The time-like line is chronological. -/
theorem isChronological_timelikeLine : IsChronological Causal.timelikeLine := by
  exact fun _ hx => lt_irrefl _ hx.1

/-- The time-like line is stably causal. -/
theorem isStablyCausal_timelikeLine : IsStablyCausal Causal.timelikeLine := by
  exact ⟨_, dominates_timelikeLine_timelikeLine, isChronological_timelikeLine⟩

/-- The light-like line is stably causal, dominated by the time-like line. -/
theorem isStablyCausal_lightlikeLine : IsStablyCausal Causal.lightlikeLine := by
  exact ⟨_, dominates_lightlikeLine_timelikeLine, isChronological_timelikeLine⟩

/-- The identity is a time function of the light-like line. -/
theorem lightlikeLine_isTimeFunction_id : Causal.lightlikeLine.IsTimeFunction id := by
  exact
  { continuous := continuous_id
    isOpenMap := IsOpenMap.id
    map_le := fun U V hV _ _ hxy => by
      have : V = U := SetLike.coe_injective hV
      subst this; exact hxy
    map_lt := fun _ _ _ _ _ hxy => hxy.elim }

/-- Both sides of the cited input hold on the time-like line. -/
theorem bee96StableTime_timelikeLine : BEE96StableTime Causal.timelikeLine := by
  exact iff_of_true isStablyCausal_timelikeLine ⟨id, Causal.timelikeLine_isTimeFunction_id⟩

/-- Both sides of the cited input hold on the light-like line. -/
theorem bee96StableTime_lightlikeLine : BEE96StableTime Causal.lightlikeLine := by
  exact iff_of_true isStablyCausal_lightlikeLine ⟨id, lightlikeLine_isTimeFunction_id⟩

/-! ### § 5. The cited input is not a theorem of Causalities -/

namespace StableTime

/-- The causality of a point: `≤_U` is the diagonal of `U`, `≪ = ∅`. -/
def pointCausality : Causal.Causality PUnit.{u + 1} where
  le U x y := x = y ∧ x ∈ U
  lt _ _ _ := False
  le_mem_left h := h.2
  le_mem_right h := h.1 ▸ h.2
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl hx := ⟨rfl, hx⟩
  le_trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2⟩
  lt_trans h _ := h
  le_mono h _ _ h' := ⟨h'.1, h h'.2⟩
  lt_mono _ _ _ h' := h'
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := by simp
  isOpen_lt_left _ _ := by simp
  glues := glues_of_eq (fun _ _ _ h => h.1) fun _ _ _ h => h

/-- The point is stably causal and has no time function: « stably causal ⇒ time function » fails
for general Causalities (a time function is an open map to `ℝ`). -/
theorem not_bee96StableTime_point : ¬ BEE96StableTime pointCausality.{u} := by
  intro h
  obtain ⟨T, hT⟩ := h.1 ⟨pointCausality, Dominates.of_forall fun _ y z hyz hne => hne hyz.1,
    fun _ hx => hx⟩
  have hopen : IsOpen (range T) := hT.isOpenMap.isOpen_range
  have hrange : range T = {T PUnit.unit} := by
    ext t; simp only [mem_range, mem_singleton_iff]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ rfl, fun ht => ⟨PUnit.unit, ht.symm⟩⟩
  rw [hrange] at hopen
  exact not_isOpen_singleton (T PUnit.unit) hopen

/-- The fibre causality on `ℝ × ℝ`: `p ≤_U q` when the segment from `p` to `q` is vertical and lies in `U`,
`≪ = ∅`. (That `p, q ∈ U` lie on one vertical line does not glue: `U` may cut the line in two pieces.) -/
def fibreCausality : Causal.Causality (ℝ × ℝ) where
  le U p q := p.1 = q.1 ∧ ∀ t ∈ uIcc p.2 q.2, (p.1, t) ∈ U
  lt _ _ _ := False
  le_mem_left h := h.2 _ left_mem_uIcc
  le_mem_right {_ p q} h := by have := h.2 _ right_mem_uIcc; rwa [h.1] at this
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl {_ x} hx := ⟨rfl, fun t ht => by rw [uIcc_self, mem_singleton_iff] at ht; rwa [ht]⟩
  le_trans h₁ h₂ := ⟨h₁.1.trans h₂.1, fun t ht =>
    (uIcc_subset_uIcc_union_uIcc ht).elim (h₁.2 t) fun h => h₁.1 ▸ h₂.2 t h⟩
  lt_trans h _ := h
  le_mono h _ _ h' := ⟨h'.1, fun t ht => h (h'.2 t ht)⟩
  lt_mono _ _ _ h' := h'
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := by simp
  isOpen_lt_left _ _ := by simp
  glues W S hS V hV p q := ⟨fun ⟨h, hU⟩ => by
    obtain ⟨x, s⟩ := p
    obtain ⟨y, t⟩ := q
    obtain rfl : x = y := h
    exact transGen_cover_segment (f := fun τ : ℝ => (x, τ)) (by fun_prop)
      (R := fun U p q => p.1 = q.1 ∧ ∀ t ∈ uIcc p.2 q.2, (p.1, t) ∈ U)
      (fun _ _ _ h => ⟨rfl, h⟩) (fun z hz => hS z (hV hz)) hU, fun h => h.elim⟩

/-- `Prod.fst` is a time function of the fibre causality, which is not stably causal: « time
function ⇒ stably causal » fails for general Causalities. -/
theorem not_bee96StableTime_fibre : ¬ BEE96StableTime fibreCausality := by
  intro h
  have hT : fibreCausality.IsTimeFunction Prod.fst :=
    { continuous := continuous_fst
      isOpenMap := isOpenMap_fst
      map_le := fun U V hV p q hpq => by
        refine ⟨hpq.1.le, ?_⟩
        rw [hpq.1, Icc_self, singleton_subset_iff]
        have hq : q ∈ (V : Set (ℝ × ℝ)) := fibreCausality.le_mem_right hpq
        rw [hV] at hq
        exact hq
      map_lt := fun _ _ _ _ _ hpq => hpq.elim }
  obtain ⟨g', hdom, hchr⟩ := h.2 ⟨Prod.fst, hT⟩
  obtain ⟨U, hxU, -, hU⟩ := hdom (0, 0) univ Filter.univ_mem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 U.isOpen (0, 0) hxU
  have hmem : ∀ t ∈ Icc (0 : ℝ) (ε / 2), ((0 : ℝ), t) ∈ (U : Set (ℝ × ℝ)) := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_self, abs_zero, sub_zero]
    rw [abs_of_nonneg ht.1]
    exact max_lt hε (by linarith [ht.2])
  have hne : ((0 : ℝ), (0 : ℝ)) ≠ (0, ε / 2) := by
    intro he
    have := congrArg Prod.snd he
    simp only at this
    linarith
  exact hchr.not_lt U ((0 : ℝ), (0 : ℝ))
    (g'.lt_trans (hU (0, 0) (0, ε / 2) ⟨rfl, fun t ht => hmem t (by rwa [uIcc_of_le (by positivity)] at ht)⟩ hne)
      (hU (0, ε / 2) (0, 0) ⟨rfl, fun t ht => hmem t (by rwa [uIcc_of_ge (by positivity)] at ht)⟩ (Ne.symm hne)))

end StableTime

end GX
