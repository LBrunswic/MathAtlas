import Causal.SubExtension
import Causal.Geroch
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The abstract `prop:Cauchy_pgcd` with causal rigidity is false

**Moved** (T-abs-gluing-field; DEC-167, DEC-309). A causality glues, so the objects which do not
glue are precausalities, and what is proved of them is stated on precausalities. From this module,
under the same full names unless said: `DensWitness.densCausality`, `DensWitness.densCausality_le`,
`DensWitness.densCausality_lt`, `DensWitness.bigCausality`, `DensWitness.bigCausality_le`,
`DensWitness.bigCausality_lt`, `DensWitness.bigCausality_le_le`,
`DensWitness.bigCausality_le_iff_of_small`, `DensWitness.bigCausality_lt_iff_of_small`,
`DensWitness.densCausality_le_of_timelike`, `DensWitness.bigCausality_le_of_timelike`,
`DensWitness.densCausality_le_top`, `DensWitness.bigCausality_le_top`,
`DensWitness.densCausality_globallyHyperbolic`, `DensWitness.bigCausality_globallyHyperbolic`,
`DensWitness.densCausality_isCauchySurface_zero`, `DensWitness.bigCausality_isCauchySurface_zero`,
`DensWitness.isEMorphism_dens_big`, `DensWitness.isCauchyEmbedding_dens_big`,
`DensWitness.isCauchyEmbedding_big_big`, `DensWitness.key_ineq`, `DensWitness.local_midpoint`,
`DensWitness.bigCausality_isRigid`, `DensWitness.not_absolutelyMinimalOn_of_le_gapSet`,
`DensWitness.densCausality_le_gapSet`, `DensWitness.not_absolutelyMinimalOn_witness`,
`DensWitness.bigSub`, `DensWitness.bigSub_isMaximal`, `DensWitness.not_bigSub_equivalent_base`,
`DensWitness.base_equivalent_bigSub`, `DensWitness.wideCausality`, `DensWitness.far2Causality`,
`DensWitness.IsMid`, `DensWitness.IsMid.le_of_dens`, `DensWitness.IsMid.lt_of_dens`,
`DensWitness.IsMid.le_big`, `DensWitness.IsMid.lt_big`, `DensWitness.IsMid.le_small`,
`DensWitness.IsMid.lt_small`, `DensWitness.wideCausality_isMid`, `DensWitness.far2Causality_isMid`,
`DensWitness.IsMid.le_top_iff`, `DensWitness.IsMid.globallyHyperbolic`,
`DensWitness.IsMid.isCauchySurface_zero`, `DensWitness.IsMid.isEMorphism_dens`,
`DensWitness.IsMid.isEMorphism_big`, `DensWitness.IsMid.isCauchyEmbedding_dens`,
`DensWitness.IsMid.isCauchyEmbedding_big`, `DensWitness.midSub`, `DensWitness.midSub_isMaximal`,
`DensWitness.isEMorphism_id_of_isMorphism`, `DensWitness.not_isMorphism_wide_far2`,
`DensWitness.not_isMorphism_far2_wide`, `not_cauchyPgcdAbstract`,
`cauchyPgcdAbstract_counterexample_symm`, in `Causal.NoGluing.Dens`. Where the text below calls one
of them a causality, read a precausality with an open chronology.

Target `T-ett-subextension` (2026-11-20). Cited, unmarked: `prop:Cauchy_pgcd` — `ETT.tex:1945`,
`lem:C_ext_connexe` — `ETT.tex:1932`. This file states the **abstract** form of the scaffold
(`CausalScaffold.SubExtension.cauchy_pgcd`: topological spacetimes, abstract `𝕄≥0`-morphisms
`IsEMorphism`, rigidity carried as the causal `IsRigid`), restated verbatim as the `Prop`
`CauchyPgcdAbstract` (kb/0022), and keeps the lemmas on `ℝ` of its refutation for precausalities
(`Causal.NoGluing.Dens`). For causalities it is false without second countability
(`not_cauchyPgcdAbstract_univ`, `Causal.LongRayPgcd`) and a theorem with it (`cauchyPgcd_of_glues`,
`Causal.GluedPgcd`). The paper's statement over the CBG geometry (DEC-60) is proved in
`Causal.CBG.ETTSubExtension` (`ett_cauchy_pgcd`).

> There exists a common sub-extension $\pgcd$ of $M_1$ and $M_2$ which is maximal, and it is
> unique up to equivalence. (`ETT.tex:1947–1948`)

## What is proved of precausalities, in `Causal.NoGluing.Dens` (no `sorry`)

* `not_cauchyPgcdAbstract : ¬ Precausality.CauchyPgcdOpenChronology.{0}`. Witness on `ℝ`: `M₀ = M₁ = M₂ = ℝ`,
  `i₁ = i₂ = id`, `C₀ = densCausality` (`x ≤_U y` iff `x ≤ y`, `x, y ∈ U` and `U` fills at least
  half of `]x, y]` in Lebesgue measure; `≪` with strict inequalities), `C₁ = C₂ = bigCausality`
  (the same, or `x, y ∈ U` with `y - x ≥ 1`, resp. `> 1`). Both are precausalities with an
  open chronology, globally hyperbolic, with the causal curves of the timelike
  line (`causalCurveIn_iff_timelike`), hence `{0}` as a Cauchy surface; they agree on every open
  set of diameter `< 1`, so `id : C₀ → C₁` is a Cauchy embedding (`isCauchyEmbedding_dens_big`).
  **Rigidity holds** (`bigCausality_isRigid`): a morphism of `bigCausality` preserves midpoints
  near every point (`local_midpoint`, by the measure inequality `key_ineq`), and two locally
  midpoint-preserving functions agreeing on a non-empty open subset of a connected open set
  agree on it (`eqOn_of_local_midpoint`). The base common sub-extension `(ℝ, C₀, id, id, id)` and
  `bigSub = (ℝ, C₁, id, id, id)` are both maximal, and `bigSub` is not equivalent to the base
  (`not_bigSub_equivalent_base`): `id` does not map the relation `0 ≤ 3` of
  `]-¼, ¼[ ∪ ]11/4, 13/4[` in `C₁` to one of `C₀`. **The converse holds**
  (`base_equivalent_bigSub`: `id : (ℝ, C₀) → (ℝ, C₁)` is a bijective morphism whose inverse is not
  one), so this refutation rests on the library's `Equivalent` being directional (a bijective
  morphism `X → Y`), which the proposition quantifies over both orders.
* `cauchyPgcdAbstract_counterexample_symm`, **the stronger witness**, same setting and same
  hypotheses: with `C' = wideCausality` (`C₀`, or distance `≥ 1` with `U` filling a quarter of
  `]x, y]`) and `C'' = far2Causality` (`C₀`, or distance `≥ 2`), both between `C₀` and `C₁` and
  equal to `C₀` on small sets (`IsMid`), the maximal common sub-extensions `(ℝ, C', id, id, id)`
  and `(ℝ, C'', id, id, id)` admit **no morphism in either direction** (`not_isMorphism_wide_far2`,
  `not_isMorphism_far2_wide`). This refutes uniqueness under every reading of "equivalent" that
  asks for a morphism between the two: directional, one-step symmetric (`ETT.tex:1927–1928`),
  isomorphism. It does not refute the equivalence relation generated by bijective morphisms
  (SCOPE).
* `not_absolutelyMinimalOn_witness`: neither `densCausality` nor `bigCausality` is absolutely
  minimal (the witness is non-local).

## Hypothesis checklist

| `cauchy_pgcd` (scaffold) | witness |
|---|---|
| `M₀` connected | ✓ `ℝ` |
| `M₁`, `M₂` Hausdorff | ✓ `ℝ` (second countable too) |
| `i₁`, `i₂` Cauchy embeddings | ✓ `id : (ℝ, C₀) → (ℝ, C₁)` (`isCauchyEmbedding_dens_big`) |
| `IsRigid C₁ C₂` | ✓ `bigCausality_isRigid` |

## SCOPE (disclosed)

* **The witness does not glue** (kb/0014, kb/0019; `not_absolutelyMinimalOn_witness`): the
  precausalities relate points across gaps of `U`, and the maximal common sub-extensions differ only
  in the relations of large open sets, which no local datum sees. What it shows: the abstract
  statement as formalized fails for precausalities that do not glue, because a carrier's relations are not
  determined by local isomorphisms (the scaffold `sorry`'s obstructions (3)/(4)). It says nothing
  about causalities, which glue: there the abstract statement holds when `M₁` and `M₂` are second
  countable (`cauchyPgcd_of_glues`), and fails without it (`not_cauchyPgcdAbstract_univ`). Over the CBG geometry the statement holds (`ett_cauchy_pgcd`, DEC-60). Only
  uniqueness fails; every witness sub-extension is maximal.
* **Which readings of "equivalent" are refuted.** `not_cauchyPgcdAbstract` alone does not refute
  the one-step symmetric reading: its two sub-extensions are equivalent the other way
  (`base_equivalent_bigSub`). `cauchyPgcdAbstract_counterexample_symm` refutes every reading that
  asks for a morphism between the two (directional, one-step symmetric, isomorphism).
  **Not refuted: the equivalence relation generated by bijective morphisms** (`Relation.EqvGen`).
  Here `i₁ = id` is bijective, so the base maps bijectively onto every common sub-extension (by
  `Y.a`, as `Y.b ∘ Y.a = id`), and `(ℝ, C', …) ← base → (ℝ, C'', …)` makes the two equivalent in
  the generated sense (checked by the auditor's probe, AUDIT-2; not stated here). Abstractly the
  one-step symmetric relation is not transitive (this witness: base ~ `C'`, base ~ `C''`,
  `C' ≁ C''`), so "unique up to equivalence" needs its reading fixed in the abstract setting;
  the generated reading is refuted without second countability, with `i₁` not bijective
  (`cauchyPgcdAbstract_counterexample_of_glues`, `Causal.LongRayPgcd`). In the
  paper's setting over the geometry all readings coincide (`Geometry.isMor_inv`).
* `CauchyPgcdAbstract` is the type of `CausalScaffold.SubExtension.cauchy_pgcd` written out (checked
  once, out of tree, by `fun … => cauchy_pgcd h₁ h₂ hrig` and `Iff.rfl` with the instance-binder
  form); this module does not import the scaffold file, which rests on a `sorry`.
* `IsCauchyEmbedding.exists_mem_image_inf` (`lem:C_ext_connexe`'s abstract middle step) is
  **neither proved nor refuted**. The device used here does not apply: causal curves, hence
  inextensibility and Cauchy surfaces, are fixed by the relations of arbitrarily small open sets
  (as in `causalCurveIn_iff_timelike`), so non-local relations do not change them. A
  counterexample must have an inextensible curve of `A ∩ B` lying on no inextensible curve of `A`
  (or of `B`) through a reparametrisation: given both, the paper's end-point argument (the two
  extensions leave `A ∩ B` at the same limit point by `T2`, or meet `φ(Σ)` on both sides of the
  curve, against its acausality) concludes. The library has curve extension only in the image
  form (`CurvesExtendOn`, segments, no reparametrisation), which is why the step is open.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Function MeasureTheory

universe u

/-! ### The abstract statement, as a `Prop` -/

/-- **The abstract `prop:Cauchy_pgcd` of the scaffold** (`CausalScaffold.SubExtension.cauchy_pgcd`,
written out): for topological spacetimes and abstract morphisms, with `M₀` connected, `M₁`, `M₂`
Hausdorff, `i₁`, `i₂` Cauchy embeddings and the causal rigidity `IsRigid C₁ C₂`, a maximal
common sub-extension exists and any two maximal ones are equivalent. -/
def CauchyPgcdAbstract : Prop :=
  ∀ (M₀ M₁ M₂ : Type u) [TopologicalSpace M₀] [TopologicalSpace M₁] [TopologicalSpace M₂]
    (C₀ : Causality M₀) (C₁ : Causality M₁) (C₂ : Causality M₂) (i₁ : M₀ → M₁) (i₂ : M₀ → M₂),
    ConnectedSpace M₀ → T2Space M₁ → T2Space M₂ → IsCauchyEmbedding C₀ C₁ i₁ →
      IsCauchyEmbedding C₀ C₂ i₂ → IsRigid C₁ C₂ →
      (∃ X : CommonSubExtension C₀ C₁ C₂ i₁ i₂, X.IsMaximal) ∧
        ∀ X Y : CommonSubExtension C₀ C₁ C₂ i₁ i₂, X.IsMaximal → Y.IsMaximal → X.Equivalent Y

namespace DensWitness

/-! ### The density of an open set in an interval -/

/-- `dens U x y = |U ∩ ]x, y]|`, the Lebesgue measure of `U` in `]x, y]`. -/
noncomputable def dens (U : Set ℝ) (x y : ℝ) : ℝ := (volume (U ∩ Ioc x y)).toReal

theorem volume_inter_Ioc_ne_top (U : Set ℝ) (x y : ℝ) : volume (U ∩ Ioc x y) ≠ ⊤ :=
  ((measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top).ne

theorem dens_nonneg (U : Set ℝ) (x y : ℝ) : 0 ≤ dens U x y := ENNReal.toReal_nonneg

theorem dens_le (U : Set ℝ) {x y : ℝ} (h : x ≤ y) : dens U x y ≤ y - x := by
  unfold dens
  have := ENNReal.toReal_mono (Real.volume_Ioc (a := x) (b := y) ▸ ENNReal.ofReal_ne_top)
    (measure_mono (μ := volume) (inter_subset_right : U ∩ Ioc x y ⊆ Ioc x y))
  rwa [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 h)] at this

theorem dens_mono {U V : Set ℝ} (h : U ⊆ V) (x y : ℝ) : dens U x y ≤ dens V x y :=
  ENNReal.toReal_mono (volume_inter_Ioc_ne_top V x y)
    (measure_mono (inter_subset_inter_left _ h))

theorem dens_add (U : Set ℝ) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    dens U x z = dens U x y + dens U y z := by
  unfold dens
  rw [← ENNReal.toReal_add (volume_inter_Ioc_ne_top U x y) (volume_inter_Ioc_ne_top U y z),
    ← measure_inter_add_sdiff (U ∩ Ioc x z) (measurableSet_Ioc (a := x) (b := y))]
  have h1 : U ∩ Ioc x z ∩ Ioc x y = U ∩ Ioc x y := by
    ext t
    simp only [mem_inter_iff, mem_Ioc]
    constructor
    · rintro ⟨⟨hU, -⟩, h⟩; exact ⟨hU, h⟩
    · rintro ⟨hU, h1, h2⟩; exact ⟨⟨hU, h1, h2.trans hyz⟩, h1, h2⟩
  have h2 : (U ∩ Ioc x z) \ Ioc x y = U ∩ Ioc y z := by
    ext t
    simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioc, not_and, not_le]
    constructor
    · rintro ⟨⟨hU, h1, h2⟩, h⟩; exact ⟨hU, h h1, h2⟩
    · rintro ⟨hU, h1, h2⟩
      exact ⟨⟨hU, lt_of_le_of_lt hxy h1, h2⟩, fun _ => h1⟩
  rw [h1, h2]

theorem dens_of_subset {U : Set ℝ} {x y : ℝ} (h : x ≤ y) (hU : Ioc x y ⊆ U) :
    dens U x y = y - x := by
  unfold dens
  rw [inter_eq_right.2 hU, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 h)]

/-! ### The two causalities -/

/-- The relation `x < y` with `y - x < 2 |U ∩ ]x, y]|` is open in `y` and in `x`. -/
theorem isOpen_densLt_right (U : Opens ℝ) (x : ℝ) :
    IsOpen {y | x < y ∧ x ∈ U ∧ y ∈ U ∧ y - x < 2 * dens U x y} := by
  rw [isOpen_iff_mem_nhds]
  rintro y₀ ⟨hxy₀, hx, hy₀, hg⟩
  set g := 2 * dens U x y₀ - (y₀ - x) with hg_def
  have hgpos : 0 < g := by linarith
  set r := min (g / 2) (y₀ - x) with hr
  have hr1 : r ≤ g / 2 := min_le_left _ _
  have hr2 : r ≤ y₀ - x := min_le_right _ _
  have hrpos : 0 < r := lt_min (by linarith) (by linarith)
  filter_upwards [Ioo_mem_nhds (show y₀ - r < y₀ by linarith) (show y₀ < y₀ + r by linarith),
    U.isOpen.mem_nhds hy₀] with y hy hyU
  have hxy : x < y := by linarith [hy.1]
  refine ⟨hxy, hx, hyU, ?_⟩
  rcases le_total y₀ y with h | h
  · have := dens_add (U : Set ℝ) hxy₀.le h
    have := dens_nonneg (U : Set ℝ) y₀ y
    linarith [hy.2]
  · have := dens_add (U : Set ℝ) hxy.le h
    have := dens_le (U : Set ℝ) h
    linarith [hy.1]

theorem isOpen_densLt_left (U : Opens ℝ) (y : ℝ) :
    IsOpen {x | x < y ∧ x ∈ U ∧ y ∈ U ∧ y - x < 2 * dens U x y} := by
  rw [isOpen_iff_mem_nhds]
  rintro x₀ ⟨hx₀y, hx₀, hy, hg⟩
  set g := 2 * dens U x₀ y - (y - x₀) with hg_def
  have hgpos : 0 < g := by linarith
  set r := min (g / 2) (y - x₀) with hr
  have hr1 : r ≤ g / 2 := min_le_left _ _
  have hr2 : r ≤ y - x₀ := min_le_right _ _
  have hrpos : 0 < r := lt_min (by linarith) (by linarith)
  filter_upwards [Ioo_mem_nhds (show x₀ - r < x₀ by linarith) (show x₀ < x₀ + r by linarith),
    U.isOpen.mem_nhds hx₀] with x hx hxU
  have hxy : x < y := by linarith [hx.2]
  refine ⟨hxy, hxU, hy, ?_⟩
  rcases le_total x x₀ with h | h
  · have := dens_add (U : Set ℝ) h hx₀y.le
    have := dens_nonneg (U : Set ℝ) x x₀
    linarith [hx.1]
  · have := dens_add (U : Set ℝ) h hxy.le
    have := dens_le (U : Set ℝ) h
    linarith [hx.2]

/-! ### Global hyperbolicity, curves, Cauchy surfaces -/

section Curves

variable {D : Causality ℝ} (hup : ∀ {U : Opens ℝ} {x y : ℝ}, D.le U x y → x ≤ y)
  (hsub : ∀ {U : Opens ℝ} {x y : ℝ}, timelikeLine.le U x y → D.le U x y)
include hup hsub

/-- **A causality on `ℝ` going up and containing the timelike line's relations has the timelike
line's causal curves**: a relation of a small open interval around a point of the curve is one of
the timelike line. -/
theorem causalCurveOn_iff_timelike {W : Opens ℝ} {c : ℝ → ℝ} {a b : ℝ} :
    D.CausalCurveOn W c a b ↔ timelikeLine.CausalCurveOn W c a b := by
  constructor
  · intro h
    refine ⟨h.mem, fun t ht N hNW hct => ?_⟩
    obtain ⟨l, u, hlu, hsubN⟩ := mem_nhds_iff_exists_Ioo_subset.1 (N.isOpen.mem_nhds hct)
    let N' : Opens ℝ := ⟨Ioo l u, isOpen_Ioo⟩
    have hN'N : N' ≤ N := fun _ hz => hsubN hz
    obtain ⟨l', u', hl', hu', hrel⟩ := h.rel t ht N' (hN'N.trans hNW) hlu
    refine ⟨l', u', hl', hu', fun s hs s' hs' h1 h2 h3 => ?_⟩
    have hD := hrel s hs s' hs' h1 h2 h3
    have hs1 : c s ∈ Ioo l u := D.le_mem_left hD
    have hs2 : c s' ∈ Ioo l u := D.le_mem_right hD
    exact ⟨hup hD, fun z hz => hsubN ⟨hs1.1.trans_le hz.1, hz.2.trans_lt hs2.2⟩⟩
  · intro h
    refine ⟨h.mem, fun t ht N hNW hct => ?_⟩
    obtain ⟨l, u, hl, hu, hrel⟩ := h.rel t ht N hNW hct
    exact ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => hsub (hrel s hs s' hs' h1 h2 h3)⟩

theorem causalCurveIn_iff_timelike {W : Opens ℝ} {I : Set ℝ} {c : ℝ → ℝ} :
    D.CausalCurveIn W I c ↔ timelikeLine.CausalCurveIn W I c :=
  ⟨fun h => ⟨h.nonempty, h.ordConnected, fun a ha b hb =>
      (causalCurveOn_iff_timelike hup hsub).1 (h.curve a ha b hb)⟩,
    fun h => ⟨h.nonempty, h.ordConnected, fun a ha b hb =>
      (causalCurveOn_iff_timelike hup hsub).2 (h.curve a ha b hb)⟩⟩

theorem inextensible_iff_timelike {W : Opens ℝ} {I : Set ℝ} {c : ℝ → ℝ} :
    D.Inextensible W I c ↔ timelikeLine.Inextensible W I c := by
  have hext : D.Extensible W I c ↔ timelikeLine.Extensible W I c :=
    ⟨fun ⟨I', c', h⟩ => ⟨I', c', ⟨(causalCurveIn_iff_timelike hup hsub).1 h.curve, h.reparam,
        h.grows⟩⟩,
      fun ⟨I', c', h⟩ => ⟨I', c', ⟨(causalCurveIn_iff_timelike hup hsub).2 h.curve, h.reparam,
        h.grows⟩⟩⟩
  exact and_congr (causalCurveIn_iff_timelike hup hsub) (not_congr hext)

theorem isCauchySurfaceOn_iff_timelike {W : Opens ℝ} {S : Set ℝ} :
    D.IsCauchySurfaceOn W S ↔ timelikeLine.IsCauchySurfaceOn W S :=
  forall_congr' fun _ => forall_congr' fun _ =>
    imp_congr_left (inextensible_iff_timelike hup hsub)

end Curves

/-! ### Rigidity -/

/-- Lower bound of the density by an open interval. -/
theorem le_dens_of_subset {U : Set ℝ} {x y a b : ℝ} (hab : a ≤ b) (h : Ioo a b ⊆ U ∩ Ioc x y) :
    b - a ≤ dens U x y := by
  unfold dens
  have := ENNReal.toReal_mono (volume_inter_Ioc_ne_top U x y) (measure_mono (μ := volume) h)
  rwa [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hab)] at this

/-- Upper bound of the density by two closed intervals. -/
theorem dens_le_of_subset_union {U : Set ℝ} {x y a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : U ∩ Ioc x y ⊆ Icc a b ∪ Icc c d) : dens U x y ≤ (b - a) + (d - c) := by
  unfold dens
  have h1 : volume (U ∩ Ioc x y) ≤ ENNReal.ofReal (b - a) + ENNReal.ofReal (d - c) :=
    calc volume (U ∩ Ioc x y) ≤ volume (Icc a b ∪ Icc c d) := measure_mono h
      _ ≤ volume (Icc a b) + volume (Icc c d) := measure_union_le _ _
      _ = _ := by rw [Real.volume_Icc, Real.volume_Icc]
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) h1
  rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sub_nonneg.2 hab), ENNReal.toReal_ofReal (sub_nonneg.2 hcd)] at h2

/-- **Two locally midpoint-preserving functions agreeing on a non-empty open subset of a connected
open set of `ℝ` agree on it**: the set where they agree near the point is open, and closed in `V`
(from a point `z` where they agree on `]z - r, z + r[`, the identity `h w = 2 h u - h v`,
`u = z + (w - z)/3`, `v = z - (w - z)/3`, triples the radius). -/
theorem eqOn_of_local_midpoint {V : Opens ℝ} (hV : IsConnected (V : Set ℝ)) {f g : ℝ → ℝ}
    (hf : ∀ x ∈ V, ∃ ε > 0, Ioo (x - ε) (x + ε) ⊆ V ∧ ∀ y ∈ Ioo (x - ε) (x + ε),
      ∀ z ∈ Ioo (x - ε) (x + ε), f ((y + z) / 2) = (f y + f z) / 2)
    (hg : ∀ x ∈ V, ∃ ε > 0, Ioo (x - ε) (x + ε) ⊆ V ∧ ∀ y ∈ Ioo (x - ε) (x + ε),
      ∀ z ∈ Ioo (x - ε) (x + ε), g ((y + z) / 2) = (g y + g z) / 2)
    {O : Opens ℝ} (hOV : O ≤ V) (hO : (O : Set ℝ).Nonempty) (hfg : EqOn f g O) :
    EqOn f g V := by
  set Z : Set ℝ := {x | ∃ ρ > 0, ∀ t ∈ Ioo (x - ρ) (x + ρ), f t = g t} with hZ
  have hZopen : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨ρ, hρ, hx⟩
    filter_upwards [Ioo_mem_nhds (show x - ρ / 2 < x by linarith)
      (show x < x + ρ / 2 by linarith)] with x' hx'
    exact ⟨ρ / 2, by positivity, fun t ht =>
      hx t ⟨by linarith [ht.1, hx'.1], by linarith [ht.2, hx'.2]⟩⟩
  have hne : ((V : Set ℝ) ∩ Z).Nonempty := by
    obtain ⟨o, ho⟩ := hO
    obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 (O.isOpen.mem_nhds ho)
    refine ⟨o, hOV ho, min (o - l) (u - o), lt_min (by linarith) (by linarith), fun t ht =>
      hfg (hlu ⟨?_, ?_⟩)⟩
    · linarith [ht.1, min_le_left (o - l) (u - o)]
    · linarith [ht.2, min_le_right (o - l) (u - o)]
  have hcl : closure Z ∩ (V : Set ℝ) ⊆ Z := by
    rintro x ⟨hxcl, hxV⟩
    obtain ⟨ε₁, hε₁, -, hf1⟩ := hf x hxV
    obtain ⟨ε₂, hε₂, -, hg1⟩ := hg x hxV
    set ε := min ε₁ ε₂ with hε
    have hεpos : 0 < ε := lt_min hε₁ hε₂
    have hB : ∀ t ∈ Ioo (x - ε) (x + ε), t ∈ Ioo (x - ε₁) (x + ε₁) ∧ t ∈ Ioo (x - ε₂) (x + ε₂) :=
      fun t ht => ⟨⟨by linarith [ht.1, min_le_left ε₁ ε₂], by linarith [ht.2, min_le_left ε₁ ε₂]⟩,
        ⟨by linarith [ht.1, min_le_right ε₁ ε₂], by linarith [ht.2, min_le_right ε₁ ε₂]⟩⟩
    obtain ⟨z, ⟨ρ, hρ, hzρ⟩, hxz⟩ := Metric.mem_closure_iff.1 hxcl (ε / 2) (by positivity)
    rw [Real.dist_eq] at hxz
    -- tripling the radius
    have htriple : ∀ n : ℕ, ∀ w ∈ Ioo (x - ε) (x + ε), |w - z| < 3 ^ n * ρ → f w = g w := by
      intro n
      induction n with
      | zero =>
        intro w _ hw
        rw [pow_zero, one_mul, abs_lt] at hw
        exact hzρ w ⟨by linarith [hw.1], by linarith [hw.2]⟩
      | succ n ih =>
        intro w hw hwz
        set u := z + (w - z) / 3 with hu
        set v := z - (w - z) / 3 with hv
        have hwz' : |w - z| < ε + ε / 2 := by
          rw [abs_lt] at hxz ⊢; constructor <;> linarith [hw.1, hw.2]
        rw [abs_lt] at hxz hwz'
        have huB : u ∈ Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
        have hvB : v ∈ Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
        have h3 : |w - z| / 3 < 3 ^ n * ρ := by
          rw [pow_succ] at hwz; linarith
        have huz : |u - z| < 3 ^ n * ρ := by
          rw [show u - z = (w - z) / 3 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
          exact h3
        have hvz : |v - z| < 3 ^ n * ρ := by
          rw [show v - z = -((w - z) / 3) by ring, abs_neg, abs_div,
            abs_of_pos (by norm_num : (0:ℝ) < 3)]
          exact h3
        have hfu := ih u huB huz
        have hfv := ih v hvB hvz
        have hmidw : (w + v) / 2 = u := by rw [hu, hv]; ring
        have e1 := hf1 w (hB w hw).1 v (hB v hvB).1
        have e2 := hg1 w (hB w hw).2 v (hB v hvB).2
        rw [hmidw] at e1 e2
        linarith
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (3 * ε / ρ) (by norm_num : (1 : ℝ) < 3)
    refine ⟨ε, hεpos, fun w hw => htriple n w hw ?_⟩
    have : 3 * ε < 3 ^ n * ρ := by rwa [div_lt_iff₀ hρ] at hn
    rw [abs_lt] at hxz ⊢
    constructor <;> linarith [hw.1, hw.2]
  have hVZ := hV.isPreconnected.subset_of_closure_inter_subset hZopen hne hcl
  intro x hx
  obtain ⟨ρ, hρ, h⟩ := hVZ hx
  exact h x ⟨by linarith, by linarith⟩

/-! ### The open set across whose gap the witness relates points (kb/0014, kb/0019) -/

/-- The open set `]-¼, ¼[ ∪ ]½, 5/4[`, which fills `3/4` of `]0, 1]`. -/
def gapSet : Opens ℝ := ⟨Ioo (-1 / 4) (1 / 4) ∪ Ioo (1 / 2) (5 / 4), isOpen_Ioo.union isOpen_Ioo⟩

/-! ### A stronger witness: two maximal common sub-extensions with no morphism either way -/

/-- The factor-4 density relation is open in `y`. -/
theorem isOpen_dens4Lt_right (U : Opens ℝ) (x : ℝ) :
    IsOpen {y | x ∈ U ∧ y ∈ U ∧ 1 < y - x ∧ y - x < 4 * dens U x y} := by
  rw [isOpen_iff_mem_nhds]
  rintro y₀ ⟨hx, hy₀, h1, hg⟩
  set g := 4 * dens U x y₀ - (y₀ - x) with hg_def
  have hgpos : 0 < g := by linarith
  set r := min (g / 8) (y₀ - x - 1) with hr
  have hr1 : r ≤ g / 8 := min_le_left _ _
  have hr2 : r ≤ y₀ - x - 1 := min_le_right _ _
  have hrpos : 0 < r := lt_min (by linarith) (by linarith)
  filter_upwards [Ioo_mem_nhds (show y₀ - r < y₀ by linarith) (show y₀ < y₀ + r by linarith),
    U.isOpen.mem_nhds hy₀] with y hy hyU
  refine ⟨hx, hyU, by linarith [hy.1], ?_⟩
  rcases le_total y₀ y with h | h
  · have := dens_add (U : Set ℝ) (show x ≤ y₀ by linarith) h
    have := dens_nonneg (U : Set ℝ) y₀ y
    linarith [hy.2]
  · have := dens_add (U : Set ℝ) (show x ≤ y by linarith [hy.1]) h
    have := dens_le (U : Set ℝ) h
    linarith [hy.1]

/-- The factor-4 density relation is open in `x`. -/
theorem isOpen_dens4Lt_left (U : Opens ℝ) (y : ℝ) :
    IsOpen {x | x ∈ U ∧ y ∈ U ∧ 1 < y - x ∧ y - x < 4 * dens U x y} := by
  rw [isOpen_iff_mem_nhds]
  rintro x₀ ⟨hx₀, hy, h1, hg⟩
  set g := 4 * dens U x₀ y - (y - x₀) with hg_def
  have hgpos : 0 < g := by linarith
  set r := min (g / 8) (y - x₀ - 1) with hr
  have hr1 : r ≤ g / 8 := min_le_left _ _
  have hr2 : r ≤ y - x₀ - 1 := min_le_right _ _
  have hrpos : 0 < r := lt_min (by linarith) (by linarith)
  filter_upwards [Ioo_mem_nhds (show x₀ - r < x₀ by linarith) (show x₀ < x₀ + r by linarith),
    U.isOpen.mem_nhds hx₀] with x hx hxU
  refine ⟨hxU, hy, by linarith [hx.2], ?_⟩
  rcases le_total x x₀ with h | h
  · have := dens_add (U : Set ℝ) h (show x₀ ≤ y by linarith)
    have := dens_nonneg (U : Set ℝ) x x₀
    linarith [hx.1]
  · have := dens_add (U : Set ℝ) h (show x ≤ y by linarith [hx.2])
    have := dens_le (U : Set ℝ) h
    linarith [hx.2]

/-- On an interval of length `1`, every open subset is small. -/
theorem small_of_le_Ioo {x : ℝ} {V' : Opens ℝ}
    (hV' : V' ≤ (⟨Ioo (x - 1 / 2) (x + 1 / 2), isOpen_Ioo⟩ : Opens ℝ)) :
    ∀ a ∈ V', ∀ b ∈ V', b - a < 1 := fun a ha b hb => by
  have ha' := hV' ha; have hb' := hV' hb
  simp only [Opens.mem_mk, mem_Ioo] at ha' hb'
  linarith [ha'.1, hb'.2]

end DensWitness

end Causal
