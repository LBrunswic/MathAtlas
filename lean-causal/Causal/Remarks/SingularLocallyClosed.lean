import Causal.Port.SFAManifolds
import Causal.Port.ModelRowsE0
import Causal.Port.CupCapBTZCounterexample

/-!
# Every `E_{≥0}`-manifold is locally causally closed

Programme target T-loc-singular-locally-closed (layer 3, the singular flat models). **No label is
marked.** Cited: `theo:geroch_sing` — `ETT.tex:1771`, whose step (iii)⇒(i) uses the property under
DEC-149; `lem:densite_modele` — `ETT.tex:1464`, the closedness of the models' cones.

> Let $M$ be a singular flat spacetime. The following are equivalent: (i) $M$ is globally
> hyperbolic; (ii) $M$ admits a Cauchy time function; (iii) $M$ admits a Cauchy hypersurface.
> (`ETT.tex:1772–1778`)

**The property.** `≤_U` is closed in `U × U`:
`closure {z | C.le U z.1 z.2} ∩ U ×ˢ U ⊆ {z | C.le U z.1 z.2}`. It is written out, because the strict
library has no name for it: it is, unfolded, `Causality.IsCausallyClosedOn U` of the Geroch engine
(`CausalScaffold.GerochEquiv`; `CausalScaffold.SingularLocallyClosed.Engine` checks it by
unfolding). The engine asks for one such open `U ∋ p` at each `p`
(`Causality.LocallyCausallyClosed`); here such `U` form a basis of neighbourhoods of each `p`.

## The argument

1. *The models.* On `E^{1,2}` and `E_κ`, `κ > 0`, `x ≤ y` says that the distance of the space
   coordinates is at most the difference of times: a closed condition, on the massive line too.
   On `E₀`, `≤` is closed because `E₀` is tarentin with compact diamonds
   (`GloballyHyperbolic.isClosed_le`): this is the proof below. By hand, at a BTZ point `y`, where
   `J⁻(y)` is the half-line below `y`: if `x_n ≤ y_n`, `x_n → x` and `y_n → y`, then `r` and `τ` do
   not decrease to the future (`E0.nullCone_lift_iff`), so `r(x) ≤ r(y) = 0`, `x` is on the axis, and
   `τ(x) ≤ τ(y)`, which is `x ≤ y` there (`E0.le_axis_iff'`).
2. *Small open sets.* The models are strongly causal, with open causally convex neighbourhoods `V`,
   and causally arc-connected; so on `V` the relation `≤_V` is the model's `≤`, closed.
3. *Charts.* If `e` is an isomorphic chart at `p` and `V ⊆ target`, then `U = e⁻¹(V)` carries `≤_V`
   back to `≤_U`, and `e × e` is continuous on `U × U`.

## What is proved (no `sorry` in this file)

* Model-free: `closure_le_inter_subset_of_causallyConvexIn` (step 2 for one `V`),
  `exists_opens_closure_le_of_stronglyCausalOpen` (step 2, basis form),
  `closure_le_inter_subset_iff` (a chart isomorphism carries the property of an open set of its
  source to that of the image, both ways), `exists_opens_closure_le_of_chartIso` (step 3),
  `exists_opens_closure_le_of_isoChartsCover` (over any family of models).
* The models: `static_isClosed_le` (`ℝ × X`, `X` geodesic), `e0_isClosed_le`,
  `minkowski_exists_opens_closure_le`, `massAModel_exists_opens_closure_le`.
* **`exists_opens_closure_le`**: at every `E_{≥0}`-manifold, for every causality with an isomorphic
  chart at each point, every neighbourhood of every point `p` (regular, on a massive line, on a BTZ
  line) contains an open `U ∋ p` with `≤_U` closed in `U × U`. `exists_opens_le_of_mem_closure` is
  the pointwise form, `exists_opens_closure_le_of_isAtlasCausalityDEC25` the form at the natural
  causality.
* Instances: `nonvacuous_e0` (a BTZ point of `E₀`), `nonvacuous_epi` (a point of the massive line of
  `E_π`), and `puncture_locally_not_globally_closed`: `E₀` minus a point of its axis, an
  `E_{≥0}`-manifold with a non-empty BTZ line whose global `≤` is **not** closed. So `U = M` does not
  do in general. Its natural causality exists and is unique
  (`CupCapBTZCounterexample.isE0Natural_natCausality`, `SFALocalE0.existsUnique_isE0Natural`).

## Hypothesis checklist

| paper | here |
|---|---|
| a singular flat spacetime (`def:singular_spacetime`, l.1500–1505) | ✓ as ruled (DEC-25, DEC-150, DEC-151, DEC-152, DEC-167): `[SingularGXStructure (Flat.isom 2) (Minkowski 2) M]`, `C` with `IsoChartsCoverDEC25 … massAModelCausality` |
| connected, Hausdorff, second countable | ⚠ weakened: not used |
| strongly causal (DEC-18) | ⚠ weakened: not used |
| absolute minimality of `C` | ⚠ weakened: not asked (it holds for every `Causality`, DEC-167) |

## SCOPE (disclosed)

* The property is proved for a basis of neighbourhoods, not for every small open set.
* The `U` of the proof is an open set of a chart whose image is causally convex **in the model** (the
  statements do not say so); it is not claimed to be causally convex in `M` (kb/0165). Under strong causality of `M` the engine derives closedness of
  `≤_M` near each point (`LocallyCausallyClosed.exists_isOpen`).
* `theo:geroch_sing` is not stated here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u v z y

namespace SingularLocallyClosed

open SFATransfer MassAModelsInstance

/-! ### Model-free: causally convex open sets, charts -/

section ModelFree

variable {M : Type u} [TopologicalSpace M] {X : Type v} [TopologicalSpace X]
  {C : Causality M} {D : Causality X} {e : OpenPartialHomeomorph M X}

/-- **On a causally convex open `V` a closed `≤` stays closed**: with causal arc-connectedness, `≤_V`
is the restriction of `≤`, hence closed in `V × V`. -/
theorem closure_le_inter_subset_of_causallyConvexIn (hcac : D.CausallyArcConnected)
    (hcl : IsClosed {z : X × X | D.le ⊤ z.1 z.2}) {V : Opens X}
    (hV : D.CausallyConvexIn (V : Set X) ⊤) :
    closure {z : X × X | D.le V z.1 z.2} ∩ ((V : Set X) ×ˢ (V : Set X)) ⊆
      {z : X × X | D.le V z.1 z.2} := by
  rintro ⟨a, b⟩ ⟨hab, ha, hb⟩
  exact Causality.le_of_causallyConvexIn hcac hV subset_rfl ha hb
    (closure_minimal (fun z hz => D.le_mono le_top hz) hcl hab)

/-- **The basis form in a model**: a causally arc-connected, strongly causal (open form) spacetime
with `≤` closed has, inside every neighbourhood of every point, an open `V` with `≤_V` closed in
`V × V`. -/
theorem exists_opens_closure_le_of_stronglyCausalOpen (hcac : D.CausallyArcConnected)
    (hSC : D.StronglyCausalOpen) (hcl : IsClosed {z : X × X | D.le ⊤ z.1 z.2}) (x : X) {N : Set X}
    (hN : N ∈ 𝓝 x) :
    ∃ V : Opens X, x ∈ V ∧ (V : Set X) ⊆ N ∧
      closure {z : X × X | D.le V z.1 z.2} ∩ ((V : Set X) ×ˢ (V : Set X)) ⊆
        {z : X × X | D.le V z.1 z.2} := by
  obtain ⟨V, hxV, hVN, hV⟩ := hSC x N hN
  exact ⟨V, hxV, hVN, closure_le_inter_subset_of_causallyConvexIn hcac hcl hV⟩

/-- **The property through a chart isomorphism**: for `U` open in the source of `e`, `≤_U` is closed
in `U × U` iff the relation of `e(U)` is closed in `e(U) × e(U)`. -/
theorem closure_le_inter_subset_iff (h : ChartIso C D e) {U : Opens M} (hU : U ≤ chartSource e) :
    closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
        {z : M × M | C.le U z.1 z.2} ↔
      closure {z : X × X | D.le (chartImage e U) z.1 z.2} ∩
          ((chartImage e U : Set X) ×ˢ (chartImage e U : Set X)) ⊆
        {z : X × X | D.le (chartImage e U) z.1 z.2} := by
  obtain ⟨hcs, hce, hmU, hmU', hli, hri⟩ := MeasuresManifolds.chartImage_facts (e := e) hU
  constructor
  · rintro H ⟨a, b⟩ ⟨hab, ha, hb⟩
    have hc : ContinuousAt (Prod.map e.symm e.symm) (a, b) :=
      (hcs.continuousAt ((chartImage e U).isOpen.mem_nhds ha)).prodMap
        (hcs.continuousAt ((chartImage e U).isOpen.mem_nhds hb))
    have hle : C.le U (e.symm a) (e.symm b) := H ⟨hc.continuousWithinAt.mem_closure hab
      (fun z hz => (MeasuresManifolds.ChartIso.symm_le_iff h hU (D.le_mem_left hz) (D.le_mem_right hz)).1 hz),
      hmU' ha, hmU' hb⟩
    exact (MeasuresManifolds.ChartIso.symm_le_iff h hU ha hb).2 hle
  · rintro H ⟨a, b⟩ ⟨hab, ha, hb⟩
    have hc : ContinuousAt (Prod.map e e) (a, b) :=
      (hce.continuousAt (U.isOpen.mem_nhds ha)).prodMap (hce.continuousAt (U.isOpen.mem_nhds hb))
    have hle : D.le (chartImage e U) (e a) (e b) := H ⟨hc.continuousWithinAt.mem_closure hab
      (fun z hz => (h U hU z.1 (C.le_mem_left hz) z.2 (C.le_mem_right hz)).1.1 hz),
      hmU ha, hmU hb⟩
    exact (h U hU a ha b hb).1.2 hle

/-- **The basis form through a chart**: if the image `e p` has a basis of open `V` with `≤_V` closed in
`V × V`, so has `p`. -/
theorem exists_opens_closure_le_of_chartIso (h : ChartIso C D e) {p : M} (hp : p ∈ e.source)
    (hD : ∀ N ∈ 𝓝 (e p), ∃ V : Opens X, e p ∈ V ∧ (V : Set X) ⊆ N ∧
      closure {z : X × X | D.le V z.1 z.2} ∩ ((V : Set X) ×ˢ (V : Set X)) ⊆
        {z : X × X | D.le V z.1 z.2})
    {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
        {z : M × M | C.le U z.1 z.2} := by
  have hpt : e p ∈ e.target := e.map_source hp
  have hN' : e.symm ⁻¹' N ∈ 𝓝 (e p) :=
    (e.continuousAt_symm hpt).preimage_mem_nhds (by rwa [e.left_inv hp])
  obtain ⟨V, hpV, hVN, hV⟩ := hD _ (inter_mem hN' (e.open_target.mem_nhds hpt))
  let U : Opens M := ⟨e.source ∩ e ⁻¹' V, e.isOpen_inter_preimage V.isOpen⟩
  have hU : U ≤ chartSource e := fun x hx => hx.1
  have himg : chartImage e U = V := by
    ext y
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact hx.2
    · intro hy
      have hyt : y ∈ e.target := (hVN hy).2
      refine ⟨e.symm y, ⟨e.map_target hyt, e.map_target hyt, ?_⟩, e.right_inv hyt⟩
      show e (e.symm y) ∈ V
      rw [e.right_inv hyt]
      exact hy
  refine ⟨U, ⟨hp, hpV⟩, fun x hx => ?_, (closure_le_inter_subset_iff h hU).2 (by rwa [himg])⟩
  have := (hVN hx.2).1
  rwa [mem_preimage, e.left_inv hx.1] at this

/-- **The basis form over a cover by isomorphic charts**, any family of models. -/
theorem exists_opens_closure_le_of_isoChartsCover {A : Type z} {Xα : A → Type y}
    [∀ a, TopologicalSpace (Xα a)] {DY : ∀ a, Causality (Xα a)} (hC : IsoChartsCover C D DY)
    (hX : ∀ x : X, ∀ N ∈ 𝓝 x, ∃ V : Opens X, x ∈ V ∧ (V : Set X) ⊆ N ∧
      closure {z : X × X | D.le V z.1 z.2} ∩ ((V : Set X) ×ˢ (V : Set X)) ⊆
        {z : X × X | D.le V z.1 z.2})
    (hY : ∀ a, ∀ x : Xα a, ∀ N ∈ 𝓝 x, ∃ V : Opens (Xα a), x ∈ V ∧ (V : Set (Xα a)) ⊆ N ∧
      closure {z : Xα a × Xα a | (DY a).le V z.1 z.2} ∩ ((V : Set (Xα a)) ×ˢ (V : Set (Xα a))) ⊆
        {z : Xα a × Xα a | (DY a).le V z.1 z.2})
    (p : M) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
        {z : M × M | C.le U z.1 z.2} := by
  rcases hC p with ⟨e, hp, he⟩ | ⟨a, e, hp, he⟩
  · exact exists_opens_closure_le_of_chartIso he hp (hX _) hN
  · exact exists_opens_closure_le_of_chartIso he hp (hY a _) hN

end ModelFree

/-! ### The models -/

section Models

/-- The causal relation of a static spacetime `ℝ × X` over a geodesic metric space is closed. -/
theorem static_isClosed_le {X : Type u} [MetricSpace X] [GeodesicSpace X] :
    IsClosed {z : (ℝ × X) × (ℝ × X) | (staticCausality X).le ⊤ z.1 z.2} := by
  simp only [staticCausality.le_top_iff]
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- **The causal relation of `E₀` is closed**, BTZ points included. -/
theorem e0_isClosed_le : IsClosed {z : E0 × E0 | E0.causality.le ⊤ z.1 z.2} :=
  E0.globallyHyperbolic.isClosed_le E0.tarentin

/-- Minkowski space `ℝ^{1,n}`, basis form. -/
theorem minkowski_exists_opens_closure_le (n : ℕ) (x : Minkowski n) {N : Set (Minkowski n)}
    (hN : N ∈ 𝓝 x) :
    ∃ V : Opens (Minkowski n), x ∈ V ∧ (V : Set (Minkowski n)) ⊆ N ∧
      closure {z : Minkowski n × Minkowski n | (minkowski n).le V z.1 z.2} ∩
          ((V : Set (Minkowski n)) ×ˢ (V : Set (Minkowski n))) ⊆
        {z : Minkowski n × Minkowski n | (minkowski n).le V z.1 z.2} :=
  exists_opens_closure_le_of_stronglyCausalOpen staticCausality.causallyArcConnected
    staticCausality.stronglyCausalOpen static_isClosed_le x hN

/-- **Every model of `E_{≥0}`**, basis form, at every point: the BTZ line of `E₀` and the massive
line of `E_κ` included. -/
theorem massAModel_exists_opens_closure_le : ∀ (o : Option {κ : ℝ // 0 < κ}) (x : MassAModel o),
    ∀ N ∈ 𝓝 x, ∃ V : Opens (MassAModel o), x ∈ V ∧ (V : Set (MassAModel o)) ⊆ N ∧
      closure {z : MassAModel o × MassAModel o | (massAModelCausality o).le V z.1 z.2} ∩
          ((V : Set (MassAModel o)) ×ˢ (V : Set (MassAModel o))) ⊆
        {z : MassAModel o × MassAModel o | (massAModelCausality o).le V z.1 z.2}
  | none, x, _, hN => exists_opens_closure_le_of_stronglyCausalOpen (D := E0.causality)
      E0.causallyArcConnected ModelRowsE0.e0_stronglyCausalOpen e0_isClosed_le x hN
  | some κ, x, _, hN =>
      haveI : Fact (0 < κ.1) := ⟨κ.2⟩
      exists_opens_closure_le_of_stronglyCausalOpen (D := massive κ.1)
        massive_causallyArcConnected massive_stronglyCausalOpen static_isClosed_le x hN

end Models

/-! ### Every `E_{≥0}`-manifold -/

section Manifold

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {C : Causality M}

/-- **Every `E_{≥0}`-manifold is locally causally closed**, basis form: every neighbourhood of every
point `p`, regular, massive or BTZ, contains an open `U ∋ p` whose causal relation is closed in
`U × U`. For every causality with an isomorphic chart at each point; no separation, countability,
connectedness or strong causality. -/
theorem exists_opens_closure_le
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (p : M)
    {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
        {z : M × M | C.le U z.1 z.2} :=
  exists_opens_closure_le_of_isoChartsCover (SFALocalE0.isoChartsCover_of_dec25 hC)
    (fun x _ hN => minkowski_exists_opens_closure_le 2 x hN) massAModel_exists_opens_closure_le p hN

/-- `exists_opens_closure_le`, **pointwise**: `x ∈ U`, `y ∈ U` and `(x, y)` a limit of pairs related
in `U` give `x ≤_U y`. -/
theorem exists_opens_le_of_mem_closure
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (p : M)
    {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧
      ∀ x ∈ U, ∀ y ∈ U, (x, y) ∈ closure {z : M × M | C.le U z.1 z.2} → C.le U x y := by
  obtain ⟨U, hp, hUN, hU⟩ := exists_opens_closure_le hC p hN
  exact ⟨U, hp, hUN, fun x hx y hy hxy => hU ⟨hxy, hx, hy⟩⟩

/-- `exists_opens_closure_le` **at the natural causality** of an `E_{≥0}`-manifold. -/
theorem exists_opens_closure_le_of_isAtlasCausalityDEC25 (hcov : SFALocal.MassACovered M)
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (p : M)
    {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
        {z : M × M | C.le U z.1 z.2} :=
  exists_opens_closure_le (SFALocal.of_isAtlasCausalityDEC25 hcov hC).2 p hN

end Manifold

/-! ### Instances: a BTZ point, a massive point, and a manifold whose `≤` is not closed -/

section WitnessE0

attribute [local instance] E0GX.singularGX

/-- **At a BTZ point of `E₀`**, out of `exists_opens_closure_le`. -/
theorem nonvacuous_e0 :
    ∃ p ∈ SFALocal.sing E0 0, ∀ N ∈ 𝓝 p, ∃ U : Opens E0, p ∈ U ∧ (U : Set E0) ⊆ N ∧
      closure {z : E0 × E0 | E0.causality.le U z.1 z.2} ∩ ((U : Set E0) ×ˢ (U : Set E0)) ⊆
        {z : E0 × E0 | E0.causality.le U z.1 z.2} := by
  obtain ⟨-, hC, -, p, hp⟩ := SFALocal.nonvacuous_e0
  exact ⟨p, hp, fun _ hN => exists_opens_closure_le hC p hN⟩

/-- **The global relation need not be closed**: `E₀` minus the point `w` of its axis, with its natural
causality, is an `E_{≥0}`-manifold with a non-empty BTZ line; `≤` is not closed, and
`exists_opens_closure_le` gives the local closedness at every point. -/
theorem puncture_locally_not_globally_closed {C : Causality CupCapBTZCounterexample.puncture}
    (hC : SFALocalE0.IsE0Natural C) :
    (SFALocal.sing CupCapBTZCounterexample.puncture 0).Nonempty ∧
      ¬ IsClosed {z : CupCapBTZCounterexample.puncture × CupCapBTZCounterexample.puncture |
        C.le ⊤ z.1 z.2} ∧
      ∀ p, ∀ N ∈ 𝓝 p, ∃ U : Opens CupCapBTZCounterexample.puncture, p ∈ U ∧
        (U : Set CupCapBTZCounterexample.puncture) ⊆ N ∧
        closure {z : CupCapBTZCounterexample.puncture × CupCapBTZCounterexample.puncture |
            C.le U z.1 z.2} ∩ ((U : Set CupCapBTZCounterexample.puncture) ×ˢ
              (U : Set CupCapBTZCounterexample.puncture)) ⊆
          {z : CupCapBTZCounterexample.puncture × CupCapBTZCounterexample.puncture |
            C.le U z.1 z.2} := by
  refine ⟨?_, fun hcl => CupCapBTZCounterexample.not_isClosed_Jplus_z hC ?_, fun p _ hN =>
    exists_opens_closure_le (CupCapBTZCounterexample.isoChartsCoverDEC25 hC) p hN⟩
  · rw [CupCapBTZCounterexample.sing_family_eq]
    exact ⟨_, (CupCapBTZCounterexample.failure hC).1⟩
  · have h : C.Jplus ⊤ {CupCapBTZCounterexample.z} = (fun w => (CupCapBTZCounterexample.z, w)) ⁻¹'
        {z | C.le ⊤ z.1 z.2} := by
      ext w
      exact Precausality.mem_Jplus_singleton
    rw [h]
    exact hcl.preimage (by fun_prop)

end WitnessE0

section WitnessEPi

attribute [local instance] EAlphaGX.singularGX EAlphaGX.fact_pi_pos

/-- **At a point of the massive line of `E_π`**, out of `exists_opens_closure_le`. -/
theorem nonvacuous_epi :
    ∃ p ∈ SFALocal.sing (Massive Real.pi) Real.pi, ∀ N ∈ 𝓝 p,
      ∃ U : Opens (Massive Real.pi), p ∈ U ∧ (U : Set (Massive Real.pi)) ⊆ N ∧
        closure {z : Massive Real.pi × Massive Real.pi | (massive Real.pi).le U z.1 z.2} ∩
            ((U : Set (Massive Real.pi)) ×ˢ (U : Set (Massive Real.pi))) ⊆
          {z : Massive Real.pi × Massive Real.pi | (massive Real.pi).le U z.1 z.2} := by
  obtain ⟨-, hC, -, ⟨p, hp⟩, -⟩ := SFALocal.nonvacuous_epi
  exact ⟨p, hp, fun _ hN => exists_opens_closure_le hC p hN⟩

end WitnessEPi

end SingularLocallyClosed

end Causal
