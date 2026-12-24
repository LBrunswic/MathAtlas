import GX.BBS.StableCausality

/-!
# BBS § 6.3, the stable class of DEC-270 (amended by DEC-272 (a)): stable causality relative to a class, the transfer of a time function through its domination, `bbsrem:stablecausal` for every class satisfying the cited input, and the « obvious » half of `bbslem:singstable`

Target `T-bbs-s6-stablecausal` (`roadmap/roadmap.toml`; DEC-213 (widened: definitional choices),
DEC-259 (c), DEC-270, DEC-272 (a); route `papers/bbs/NOTES-3+1.md` N15 § 2). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, sub.singtime. Imports the strict `GX.BBS.StableCausality`
only (through it lean-causal's `Causal.Morphism` and `Causal.Local`, DEC-33).

`bbsrem:stablecausal` — `colI_v1.tex:2402`, its argued direction (l.2413–2418) proved in full in the
class reading of record DEC-270 / DEC-272 (a) (`GX.bbsrem_stablecausal`); the converse half of
« still valid » is not argued by the paper and not claimed (SCOPE (b)); not marked here, but, on
tangent vectors, in `GX/Lorentz/SingularDomination.lean` (DEC-345).
`bbslem:singstable` — `colI_v1.tex:2422`, its « only if » half (l.2430–2431, « obvious ») proved,
relationally (`GX.IsStablyCausal.restrict`) and in the class reading
(`GX.IsStablyCausalIn.restrict`, `GX.IsStablyCausalIn.restrict_of_compat`); the « if » half and the
« Therefore » are not here; not marked here, but, on tangent vectors, in `GX/Lorentz/RegularMetric.lean` (DEC-346).

> Theorem~\ref{thm.stabletime} is still valid in this more general context. Indeed, there is a
> smooth Lorentzian metric $g$ such that $g_0 \prec g \prec g'$, which is stably causal since $g$ is
> dominated by the achronal metric $g'$. Hence there is a time function $T$ for the metric $g$,
> which is still a time function for $g_0$ since $g_0 \prec g$: causal curves for $g_0$ are causal
> curves for $g$. (l.2413–2418)
>
> The singular metric $g_0$ is stably causal if and only if its restriction to the regular part
> $M^\ast$ is stably causal. (l.2424–2425)
>
> The fact that $(M^\ast, g_0)$ is stably causal as soon as $(M, g_0)$ is stably causal is
> obvious. (l.2430–2431)

## Main declarations

* **The stable class** (§ 1): `GX.StableClass M` — a membership `mem`, a domination `dom` with
  `dom_le` (`dom ⇒ Dominates`), `dom_sub` (DEC-272 (a): `dom g g′` includes the relations of `g` in
  those of `g′` on every open set) and `interpose` (`dom g₀ g′`, `g′ ∈ 𝒦` ⇒ some `g ∈ 𝒦` with
  `dom g₀ g`, `dom g g′`); `GX.IsStablyCausalIn 𝒦 g`, `GX.BEE96StableTimeIn 𝒦`;
  `GX.IsStablyCausalIn.isStablyCausal`, `GX.IsStablyCausalIn.isChronological`.
* **The transfer** (§ 2): `GX.isTimeFunction_of_rel_sub`, `GX.StableClass.isTimeFunction_of_dom`.
* `bbsrem:stablecausal` (§ 3; not marked): `GX.bbsrem_stablecausal`.
* **Restriction to an open set** (§ 4): `GX.Dominates.restrict`, `GX.IsChronological.restrict`,
  `GX.IsStablyCausal.restrict`; `GX.StableClass.restrict` (the class of restrictions),
  `GX.StableClass.restrict_compat`, `GX.IsStablyCausalIn.restrict_of_compat`,
  `GX.IsStablyCausalIn.restrict`; `GX.isTimeFunction_restrict`.
* **Instances** (§ 5): `GX.lineStableClass` (the class `{timelikeLine}` on `ℝ`),
  `GX.bee96StableTimeIn_lineStableClass`, `GX.isStablyCausalIn_lightlikeLine`,
  `GX.exists_isTimeFunction_lightlikeLine_of_stableClass`,
  `GX.isStablyCausalIn_lightlikeLine_restrict`; the converse is not a consequence of the class
  axioms and the input, `GX.timelikeLine_dual_isTimeFunction_not_isStablyCausalIn`.

## Hypothesis checklist

| BBS / target | here |
|---|---|
| « $g_0$ is stably causal if there is a smooth Lorentzian metric $g'$ which is chronological and such that $g_0 \prec g'$ » (l.2410–2412) | ✓ carried, in the reading of record DEC-270: `IsStablyCausalIn 𝒦 g₀`, the witness `g′` in the class `𝒦`, `𝒦.dom g₀ g′`, `IsChronological g′`; `g₀` any Causality, not asked to lie in `𝒦` |
| « there is a smooth Lorentzian metric $g$ such that $g_0 \prec g \prec g'$ » (l.2414–2415) | ✓ carried as the class's field `interpose` (DEC-270), asked only for `g′ ∈ 𝒦` |
| « causal curves for $g_0$ are causal curves for $g$ » (l.2418) | ✓ carried as the class's field `dom_sub` (DEC-272 (a)), on the relations of every open set |
| Theorem `thm.stabletime` ([BEE96]) for the smooth metric $g$ (l.2416) | ⚠ strengthened: the named input `BEE96StableTimeIn 𝒦` (DEC-270), asked of the members of `𝒦` only; it assumes the full equivalence, of which only « stably causal ⇒ time function » is used (SCOPE (b)) |
| « its restriction to the regular part $M^\ast$ » (l.2425) | ⚠ weakened (every open `W`): the restriction `(g.restrict W).toSubtype` (lean-causal); `W = A.regOpens` is the paper's `M^\ast` |

## SCOPE (disclosed)

* **(a) The class of record.** `StableClass` is DEC-270's abstraction, amended by DEC-272 (a).
  No smooth structure is in the vocabulary of this file. The class of the smooth Lorentzian metrics
  with tangent domination, `g₀` being smooth too, is built in `GX/Lorentz/TemporalMetric.lean`
  (`GX.MetricDomination.LorentzMetric.printedClass`), its axioms being theorems; for a singular `g₀` the
  printed class (DEC-270) is not built, nor needed. The class satisfies `dom_sub`
  (`GX/BBS/StableCausality.lean`, SCOPE (a): a `g`-causal curve inside `U` is `g′`-time-like
  inside `U`), `dom_le`, and `interpose` (the paper's own l.2414–2415, a convex combination of
  cones). All this is formalized for smooth, time-oriented metrics on a manifold without boundary. No instance on a singular AdS spacetime is given.
* **(b) The converse.** « Theorem~\ref{thm.stabletime} is still valid » reads as an equivalence
  for `g₀`; l.2413–2418 argue only « stably causal ⇒ time function », which is what is proved.
  The converse is not a consequence of the class axioms and the input:
  `GX.timelikeLine_dual_isTimeFunction_not_isStablyCausalIn` (the class `{timelikeLine}`
  satisfies `BEE96StableTimeIn`, and the reversed time-like line has the time function `-id`
  without being stably causal in it). It is no refutation of the paper (the printed class is
  smooth metrics), where the converse is now proved. The input `BEE96StableTimeIn 𝒦` assumes the full
  equivalence « stably causal ⇔ time function » for the members of `𝒦`, while
  `bbsrem_stablecausal` uses only its forward half (`.1`). The input is false on
  `ℝ × 𝕊¹` for every class that contains the Causality of `−du dv`, and so for the class of the smooth metrics
  (`GX.MetricDomination.nullCylinder_bee96StableTimeIn_false`, `bee96StableTimeIn_printedClass_false`): for `−du dv`, `v` periodic, `u` is an `IsTimeFunction`, and the circles `u = cte` are closed light-like
  curves. The printed notion, strict along every causal curve, excludes this `u`. The input of record
  is `GX.MetricDomination.StableTimeStrictIn 𝒦` (DEC-340), with strict time functions; the argument of § 3 with it is
  `GX.MetricDomination.exists_isStrictTime_of_isStablyCausalIn`.
* **(c) Restriction.** The restriction is lean-causal's `(g.restrict W).toSubtype`, a Causality
  on the subspace `↥W` (kb/0325, the paper's « $(M^\ast, g_0)$ » as a spacetime of its own). The
  class form takes either the class of restrictions `𝒦.restrict W` or any class on `↥W` into
  which restriction maps the members and the dominations (`restrict_of_compat`); the paper's
  class on `M^\ast` (all smooth metrics of `M^\ast`) is of the second kind, not built.
* **(d) Not here.** The « if » half of `bbslem:singstable` (l.2431–2444: the metric `g″` near the
  singular lines, the partition of unity, the push-off); the lemma is proved another way in `GX/Lorentz/RegularMetric.lean`. Its « Therefore » sentence, « smooth » off the
  lines, is proved without a stable class in `GX/Lorentz/TimeAcrossLines.lean`. The other « smooth time function » clauses.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.StableCausality`.
-/

noncomputable section

open Set TopologicalSpace Topology

namespace GX

universe u

variable {M : Type u} [TopologicalSpace M]

/-! ### § 1. The stable class -/

/-- DEC-270, amended by DEC-272 (a): a **stable class** of Causalities on `M`, the abstraction of
« smooth Lorentzian metrics with tangent domination » (l.2408–2412). `mem` is membership,
`dom g g′` the class's domination (`g ≺ g′`, `g` any Causality); it implies the relational
`Dominates` (`dom_le`) and includes the relations of `g` in those of `g′` on every open set
(`dom_sub`, « causal curves for $g_0$ are causal curves for $g$ », l.2418); and a member dominating
`g₀` has a member between them (`interpose`, l.2414–2415). -/
structure StableClass (M : Type u) [TopologicalSpace M] where
  /-- Membership in the class (« a smooth Lorentzian metric »). -/
  mem : Causal.Causality M → Prop
  /-- The class's domination `g ≺ g′`. -/
  dom : Causal.Causality M → Causal.Causality M → Prop
  /-- The class's domination implies the relational one of DEC-259 (c). -/
  dom_le : ∀ {g g' : Causal.Causality M}, dom g g' → Dominates g g'
  /-- DEC-272 (a): the class's domination includes the relations on every open set. -/
  dom_sub : ∀ {g g' : Causal.Causality M}, dom g g' → ∀ (U : Opens M) (x y : M),
    (g.le U x y → g'.le U x y) ∧ (g.lt U x y → g'.lt U x y)
  /-- Interposition (l.2414–2415): between `g₀` and a member `g′` dominating it, a member. -/
  interpose : ∀ {g₀ g' : Causal.Causality M}, mem g' → dom g₀ g' →
    ∃ g : Causal.Causality M, mem g ∧ dom g₀ g ∧ dom g g'

/-- DEC-270 (l.2410–2412): `g` is **stably causal relative to the class** `𝒦` when some
chronological member of `𝒦` dominates it in `𝒦`'s sense. `g` need not lie in `𝒦`. -/
def IsStablyCausalIn (𝒦 : StableClass M) (g : Causal.Causality M) : Prop :=
  ∃ g' : Causal.Causality M, 𝒦.mem g' ∧ 𝒦.dom g g' ∧ IsChronological g'

/-- DEC-270: the cited theorem [BEE96] (`bbsthm:stabletime`), asked of the members of `𝒦` only, as a
**named hypothesis** (a `def`, never an axiom). **Do not assume it for smooth metrics: it is false on `ℝ × 𝕊¹`**, since
`IsTimeFunction` may be constant along light-like curves (SCOPE (b)). The input of record is
`GX.MetricDomination.StableTimeStrictIn 𝒦` (`GX/Lorentz/TemporalMetric.lean`, DEC-340). For the smooth metrics of a manifold,
not for a class, the theorem is proved: `GX/Lorentz/MetricTimeSmooth.lean` (DEC-342). -/
def BEE96StableTimeIn (𝒦 : StableClass M) : Prop :=
  ∀ g : Causal.Causality M, 𝒦.mem g → (IsStablyCausalIn 𝒦 g ↔ ∃ T : M → ℝ, g.IsTimeFunction T)

/-- Stable causality relative to a class implies the relational one of DEC-259 (c). -/
theorem IsStablyCausalIn.isStablyCausal {𝒦 : StableClass M} {g : Causal.Causality M}
    (h : IsStablyCausalIn 𝒦 g) : IsStablyCausal g := by
  obtain ⟨g', -, hd, hchr⟩ := h
  exact ⟨g', 𝒦.dom_le hd, hchr⟩

/-- A Causality stably causal relative to a class is chronological. -/
theorem IsStablyCausalIn.isChronological {𝒦 : StableClass M} {g : Causal.Causality M}
    (h : IsStablyCausalIn 𝒦 g) : IsChronological g := by
  obtain ⟨g', -, hd, hchr⟩ := h
  exact hchr.mono fun U x y hxy => (𝒦.dom_sub hd U x y).2 hxy

/-! ### § 2. The transfer of a time function -/

/-- A time function of `g` is one of every `g₀` whose relations are included in those of `g` on
every open set. -/
theorem isTimeFunction_of_rel_sub {g₀ g : Causal.Causality M} {T : M → ℝ}
    (hT : g.IsTimeFunction T)
    (hsub : ∀ (U : Opens M) (x y : M), (g₀.le U x y → g.le U x y) ∧ (g₀.lt U x y → g.lt U x y)) :
    g₀.IsTimeFunction T := by
  exact
  { continuous := hT.continuous
    isOpenMap := hT.isOpenMap
    map_le := fun U V hV x y hxy => Causal.StrongMorphism.map_le hT U V hV ((hsub V x y).1 hxy)
    map_lt := fun U V hV x y hxy => Causal.StrongMorphism.map_lt hT U V hV ((hsub V x y).2 hxy) }

/-- l.2416–2418: a time function of `g` is still one of `g₀` when `g₀ ≺ g` in the class. -/
theorem StableClass.isTimeFunction_of_dom (𝒦 : StableClass M) {g₀ g : Causal.Causality M}
    {T : M → ℝ} (hT : g.IsTimeFunction T) (hd : 𝒦.dom g₀ g) : g₀.IsTimeFunction T := by
  exact isTimeFunction_of_rel_sub hT (𝒦.dom_sub hd)

/-! ### § 3. `bbsrem:stablecausal` -/

/-- `bbsrem:stablecausal` (l.2413–2418; on tangent vectors: `GX/Lorentz/SingularDomination.lean`), the direction the paper argues, in the class reading of
record (DEC-270, DEC-272 (a)): for every stable class `𝒦` satisfying the cited input
`BEE96StableTimeIn 𝒦`, every Causality `g₀` (not assumed in `𝒦`) stably causal relative to `𝒦`
has a time function. Interpose `g` between `g₀` and the witness `g′`; `g` is stably causal through
`g′`; the input gives a time function of `g`; the transfer makes it one of `g₀`. **Warning**: the hypothesis `hB` is
false for some classes of smooth metrics, and the function found may be constant along light-like curves (SCOPE (b)). The
form of record is `GX.MetricDomination.exists_isStrictTime_of_isStablyCausalIn` (DEC-340). -/
theorem bbsrem_stablecausal {𝒦 : StableClass M} (hB : BEE96StableTimeIn 𝒦)
    {g₀ : Causal.Causality M} (h : IsStablyCausalIn 𝒦 g₀) :
    ∃ T : M → ℝ, g₀.IsTimeFunction T := by
  obtain ⟨g', hm', hd, hchr⟩ := h
  obtain ⟨g, hm, hd₀, hd₁⟩ := 𝒦.interpose hm' hd
  obtain ⟨T, hT⟩ := (hB g hm).1 ⟨g', hm', hd₁, hchr⟩
  exact ⟨T, 𝒦.isTimeFunction_of_dom hT hd₀⟩

/-! ### § 4. Restriction to an open set: the « obvious » half of `bbslem:singstable` -/

/-- Relational domination passes to the restrictions to an open set `W`. -/
theorem Dominates.restrict {g g' : Causal.Causality M} (h : Dominates g g') (W : Opens M) :
    Dominates (g.restrict W).toSubtype (g'.restrict W).toSubtype := by
  intro x N hN
  obtain ⟨t, ht, htN⟩ := (mem_nhds_subtype (W : Set M) x N).1 hN
  obtain ⟨U, hxU, hUt, hU⟩ := h x (t ∩ W) (Filter.inter_mem ht (W.isOpen.mem_nhds x.2))
  let V : Opens W := ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtype_val⟩
  have hVU : Causal.imageOpens V = U := by
    rw [Causal.imageOpens_eq_inf (U := U) rfl]
    exact inf_eq_left.2 fun p hp => (hUt hp).2
  refine ⟨V, hxU, fun p hp => htN (hUt hp).1, fun y z hyz hne => ?_⟩
  have hyz' : g.le (Causal.imageOpens V) y z := hyz
  rw [hVU] at hyz'
  show g'.lt (Causal.imageOpens V) y z
  rw [hVU]
  exact hU y z hyz' fun he => hne (Subtype.ext he)

/-- Chronology passes to the restriction to an open set. -/
theorem IsChronological.restrict {g : Causal.Causality M} (h : IsChronological g) (W : Opens M) :
    IsChronological (g.restrict W).toSubtype := by
  exact fun x hx => h.not_lt _ x hx

/-- `bbslem:singstable`, « only if » (l.2430–2431), relationally (DEC-259 (c)), for every open
`W` (the paper's `M^\ast` is `W = A.regOpens`): the restriction of a stably causal Causality is
stably causal. -/
theorem IsStablyCausal.restrict {g : Causal.Causality M} (h : IsStablyCausal g) (W : Opens M) :
    IsStablyCausal (g.restrict W).toSubtype := by
  obtain ⟨g', hd, hchr⟩ := h
  exact ⟨_, hd.restrict W, hchr.restrict W⟩

/-- The relations of the restrictions are included when those of `M` are. -/
theorem rel_sub_restrict {g g' : Causal.Causality M} (W : Opens M)
    (hsub : ∀ (U : Opens M) (x y : M), (g.le U x y → g'.le U x y) ∧ (g.lt U x y → g'.lt U x y))
    (V : Opens W) (x y : W) :
    ((g.restrict W).toSubtype.le V x y → (g'.restrict W).toSubtype.le V x y) ∧
      ((g.restrict W).toSubtype.lt V x y → (g'.restrict W).toSubtype.lt V x y) := by
  exact ⟨fun h => (hsub _ x y).1 h, fun h => (hsub _ x y).2 h⟩

/-- The **class of restrictions** of a stable class to an open set `W`: the restrictions of the
members, and the restrictions of the dominations whose upper side is a member. -/
def StableClass.restrict (𝒦 : StableClass M) (W : Opens M) : StableClass W where
  mem h := ∃ g : Causal.Causality M, 𝒦.mem g ∧ h = (g.restrict W).toSubtype
  dom h h' := ∃ g g' : Causal.Causality M, 𝒦.mem g' ∧ 𝒦.dom g g' ∧
    h = (g.restrict W).toSubtype ∧ h' = (g'.restrict W).toSubtype
  dom_le := by
    rintro _ _ ⟨g, g', -, hd, rfl, rfl⟩
    exact (𝒦.dom_le hd).restrict W
  dom_sub := by
    rintro _ _ ⟨g, g', -, hd, rfl, rfl⟩
    exact rel_sub_restrict W (𝒦.dom_sub hd)
  interpose := by
    rintro _ _ - ⟨g₀, g', hm', hd, rfl, rfl⟩
    obtain ⟨g, hm, hd₀, hd₁⟩ := 𝒦.interpose hm' hd
    exact ⟨_, ⟨g, hm, rfl⟩, ⟨g₀, g, hm, hd₀, rfl, rfl⟩, ⟨g, g', hm', hd₁, rfl, rfl⟩⟩

/-- The class of restrictions meets the restriction compatibility of
`IsStablyCausalIn.restrict_of_compat`. -/
theorem StableClass.restrict_compat (𝒦 : StableClass M) (W : Opens M) :
    (∀ g' : Causal.Causality M, 𝒦.mem g' → (𝒦.restrict W).mem (g'.restrict W).toSubtype) ∧
      (∀ g g' : Causal.Causality M, 𝒦.mem g' → 𝒦.dom g g' →
        (𝒦.restrict W).dom (g.restrict W).toSubtype (g'.restrict W).toSubtype) := by
  exact ⟨fun g' hm => ⟨g', hm, rfl⟩, fun g g' hm hd => ⟨g, g', hm, hd, rfl, rfl⟩⟩

/-- `bbslem:singstable`, « only if » (l.2430–2431), in the class reading: for every class `𝒦′` on
an open `W` into which restriction maps the members of `𝒦` and their dominations, a Causality
stably causal relative to `𝒦` restricts to one stably causal relative to `𝒦′`. -/
theorem IsStablyCausalIn.restrict_of_compat {𝒦 : StableClass M} {W : Opens M}
    {𝒦' : StableClass W}
    (hmem : ∀ g' : Causal.Causality M, 𝒦.mem g' → 𝒦'.mem (g'.restrict W).toSubtype)
    (hdom : ∀ g g' : Causal.Causality M, 𝒦.mem g' → 𝒦.dom g g' →
      𝒦'.dom (g.restrict W).toSubtype (g'.restrict W).toSubtype)
    {g₀ : Causal.Causality M} (h : IsStablyCausalIn 𝒦 g₀) :
    IsStablyCausalIn 𝒦' (g₀.restrict W).toSubtype := by
  obtain ⟨g', hm', hd, hchr⟩ := h
  exact ⟨_, hmem g' hm', hdom g₀ g' hm' hd, hchr.restrict W⟩

/-- `bbslem:singstable`, « only if », for the class of restrictions, with no further hypothesis. -/
theorem IsStablyCausalIn.restrict {𝒦 : StableClass M} {g₀ : Causal.Causality M}
    (h : IsStablyCausalIn 𝒦 g₀) (W : Opens M) :
    IsStablyCausalIn (𝒦.restrict W) (g₀.restrict W).toSubtype := by
  exact h.restrict_of_compat (𝒦.restrict_compat W).1 (𝒦.restrict_compat W).2

/-- A time function restricts to a time function of the restriction to an open set. -/
theorem isTimeFunction_restrict {g : Causal.Causality M} {T : M → ℝ} (hT : g.IsTimeFunction T)
    (W : Opens M) : (g.restrict W).toSubtype.IsTimeFunction (fun x => T x) := by
  exact Causal.StrongMorphism.comp hT
    ((Causal.LocalCausality.inclusionStrong_iff _ _).1 (g.restrict_inclusionStrong W))

/-! ### § 5. Instances on the line -/

/-- The class `{timelikeLine}` on `ℝ`: its domination `g ≺ g′` is `g′ = timelikeLine`, the
inclusion of the relations and `Dominates g g′`. -/
def lineStableClass : StableClass ℝ where
  mem g := g = Causal.timelikeLine
  dom g g' := g' = Causal.timelikeLine ∧
    (∀ (U : Opens ℝ) (x y : ℝ), (g.le U x y → g'.le U x y) ∧ (g.lt U x y → g'.lt U x y)) ∧
    Dominates g g'
  dom_le h := h.2.2
  dom_sub h := h.2.1
  interpose := by
    rintro g₀ g' - ⟨rfl, hs, hd⟩
    exact ⟨_, rfl, ⟨rfl, hs, hd⟩,
      ⟨rfl, fun _ _ _ => ⟨id, id⟩, dominates_timelikeLine_timelikeLine⟩⟩

/-- The cited input holds for the class `{timelikeLine}`. -/
theorem bee96StableTimeIn_lineStableClass : BEE96StableTimeIn lineStableClass := by
  rintro g rfl
  exact iff_of_true
    ⟨_, rfl, ⟨rfl, fun _ _ _ => ⟨id, id⟩, dominates_timelikeLine_timelikeLine⟩,
      isChronological_timelikeLine⟩
    ⟨id, Causal.timelikeLine_isTimeFunction_id⟩

/-- The light-like line, not a member, is stably causal relative to `{timelikeLine}`. -/
theorem isStablyCausalIn_lightlikeLine : IsStablyCausalIn lineStableClass Causal.lightlikeLine := by
  exact ⟨_, rfl, ⟨rfl, fun _ _ _ => ⟨id, False.elim⟩, dominates_lightlikeLine_timelikeLine⟩,
    isChronological_timelikeLine⟩

/-- `bbsrem_stablecausal` on the instance: a time function of the light-like line. -/
theorem exists_isTimeFunction_lightlikeLine_of_stableClass :
    ∃ T : ℝ → ℝ, Causal.lightlikeLine.IsTimeFunction T := by
  exact bbsrem_stablecausal bee96StableTimeIn_lineStableClass isStablyCausalIn_lightlikeLine

/-- The « only if » half on the instance: the light-like line restricted to `(0, ∞)` is stably
causal relative to the class of restrictions. -/
theorem isStablyCausalIn_lightlikeLine_restrict :
    IsStablyCausalIn (lineStableClass.restrict ⟨Ioi 0, isOpen_Ioi⟩)
      (Causal.lightlikeLine.restrict ⟨Ioi 0, isOpen_Ioi⟩).toSubtype := by
  exact isStablyCausalIn_lightlikeLine.restrict _

/-- The converse of `bbsrem_stablecausal` is not a consequence of the class axioms and the cited
input (SCOPE (b)): the reversed time-like line has the time function `-id` and is not stably
causal relative to `{timelikeLine}`, a class satisfying `BEE96StableTimeIn`. -/
theorem timelikeLine_dual_isTimeFunction_not_isStablyCausalIn :
    BEE96StableTimeIn lineStableClass ∧
      Causal.timelikeLine.dual.IsTimeFunction (fun x => -x) ∧
      ¬ IsStablyCausalIn lineStableClass Causal.timelikeLine.dual := by
  refine ⟨bee96StableTimeIn_lineStableClass, Causal.timelikeLine_isTimeFunction_id.dual, ?_⟩
  rintro ⟨g', rfl, ⟨-, hs, -⟩, -⟩
  have h10 : Causal.timelikeLine.dual.le ⊤ 1 0 := ⟨zero_le_one, fun _ _ => trivial⟩
  exact absurd ((hs ⊤ 1 0).1 h10).1 (by norm_num)

end GX
