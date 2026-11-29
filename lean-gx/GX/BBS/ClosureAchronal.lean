import GX.BBS.PushOff
import GX.BBS.Achronal
import GX.BBS.CauchySurface
import GX.BBS.AdSCoverCausality

/-!
# BBS § 6.2, the closure of an achronal subset of the regular part: at `κ = −1`, in a particle structure, every cone angle, the closure in `M` of a subset of `M*` achronal for the curves of `M*` is achronal for the § 6 Causality and for FutPast's curves

Target `T-bbs-s6-closure-achronal` (`roadmap/roadmap.toml`; DEC-213 (widened: definitional
choices, generalisation), DEC-214, DEC-257, DEC-267 (c), DEC-272 (b)), on `T-bbs-s6-pushoff`.
Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.2362–2365. Imports the strict
`GX.BBS.PushOff` (the global push-off), `GX.BBS.Achronal` (the achronal vocabulary),
`GX.BBS.CauchySurface` (`KLt κ` irreflexive on `X_κ`) and `GX.BBS.AdSCoverCausality` (the
instance). DEC-33: no `Causal.*` import. **0 `sorry`**, standard axioms only.

* `bbslem:closure_closed_edgeless_achronal` — `colI_v1.tex:2362` — **not marked**: the
  achronality half and the closedness are proved, in the readings of DEC-257 and DEC-267 (c)
  (`GX.SingularChartStructure.isAchronal_closure_of_isAchronalIn_regOpens`,
  `…isAchronal_closure_curves`, `…closure_isClosed_isAchronal`); the edgelessness of the closure
  stays in `T-bbs-s6-closure-lemma`.

> The closure of any closed edgeless achronal subset of $M^\ast$
> is a closed edgeless achronal subset of $M$. (l.2363–2364)

## Main declarations

* **Time-like curves from a regular point are non-trivial**
  `GX.SingularChartStructure.isNontrivialOn_of_isCurve_klt` (every κ): a future time-like curve
  of record whose origin is regular is not constant on `[0, 1]` (the regular clause in a chart and
  the irreflexivity of `KLt κ` on `X_κ`, `GX.not_klt_self_of_mem`).
* **The core, inside every open `U`** `…not_lt_of_mem_closure` (`κ = −1`, `hA` a particle
  structure, every cone angle): if `S ⊆ M*` is achronal inside `U ∩ M*` for FutPast's time-like
  curves (`A.IsAchronalIn (U ∩ A.regOpens) S`), no two points `x`, `y` of `closure S` (`x = y`
  allowed) satisfy `x ≪_U y` for the § 6 Causality `A.adsParticleCausality hA`. Route: the
  openness of `I^±_U` (fields of `Causal.Causality`) gives `x′, y′ ∈ S` with `x′ ≪_U y′`; the
  push-off (`…pushOff`) gives one regular time-like curve inside `U` from `x′` to `y′`, which is
  non-trivial, against the achronality of `S`.
* **The statement of record** `…isAchronal_closure_of_isAchronalIn_regOpens` (`U = ⊤`):
  `S ⊆ A.regOpens`, `A.IsAchronalIn A.regOpens S` ⇒ `(A.adsParticleCausality hA).IsAchronal
  (closure S)` (lean-causal's `Causality.IsAchronal`, as in `bbsrem_ghnongh`);
  **for FutPast's curves** `…isAchronal_closure_curves`: `A.IsAchronal (closure S)` (a curve is a
  chain of one curve); with closedness `…closure_isClosed_isAchronal`.
* **Instance** `GX.adsCoverStructure_closure_isAchronal_slice`: in `ũAdS₃`
  (`GX.adsCoverStructure`, `sing = ∅`, a particle structure vacuously,
  `GX.adsCoverStructure_isParticleStructure`) the slice `{θ = 0}` is regular and achronal in
  `M*` (`θ` increases along time-like curves, `angle_lt_of_isCausalCurve_klt`), and the conclusion
  holds for its closure.
  **Non-degenerate, exercising the closure**
  `GX.adsCoverStructure_closure_isAchronal_punctured_slice`: the slice minus the point `(0, 0)` is
  regular and achronal in `M*`, is **not closed** (`(0, 0)` lies in its closure), and its closure
  is closed and achronal in both senses.

## Hypothesis checklist

| BBS | here |
|---|---|
| `M` a singular AdS spacetime, only massive particles, no interaction (l.2276–2277) | ⚠ weakened: `A.IsParticleStructure` (DEC-267 (a)), every cone angle (no `θ < 2π`); « no interaction » is a theorem |
| « any closed edgeless … subset of `M*` » | ⚠ weakened: `S ⊆ A.regOpens`; closedness in `M*` and edgelessness are not used for the achronality half |
| « achronal subset of `M*` » | ✓ reading DEC-267 (c): `A.IsAchronalIn A.regOpens S` (`IsAchronalFor` with FutPast's time-like curves with values in `M*`, non-trivial = not constant on `[0, 1]`, DEC-257) |
| « achronal subset of `M` » | ✓ both readings: lean-causal's `(A.adsParticleCausality hA).IsAchronal` (no `x ≪ y`, `x = y` included) and FutPast's `A.IsAchronal` (DEC-257) |
| « closed » (conclusion) | ✓ `isClosed_closure` |
| « edgeless » (conclusion) | ✗ not here: T-bbs-s6-closure-lemma |
| generalisation | ✓ inside every open `U` (`…not_lt_of_mem_closure`) |

## SCOPE (disclosed)

* **(a) Partial for the row**: the edgelessness of the closure (l.2364, and the Lipschitz and
  Hölder discussion of l.2341–2361 that the paper calls its proof) is not proved here.
* **(b) Instances**: the instances are regular (`sing = ∅`), so the closure is taken in a structure
  without particles (the punctured slice does exercise the closure step); a regular achronal set accumulating at a particle (in `e(𝔢(L))`) is not
  built: the library has no time function on the model.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology Relation

namespace GX

/-! ## 1. Time-like curves from a regular point are non-trivial -/

section Nontrivial

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

namespace SingularChartStructure

/-- **A future time-like curve of record from a regular point is non-trivial** (every κ). -/
theorem isNontrivialOn_of_isCurve_klt {A : SingularKStructure κ M} {γ : ℝ → M}
    (hγ : A.IsCurve (KLt κ) γ) (h0 : γ 0 ∉ A.sing) : IsNontrivialOn γ := by
  by_contra hne
  have hconst : ∀ s ∈ Icc (0 : ℝ) 1, γ s = γ 0 := fun s hs => by
    by_contra h
    exact hne ⟨s, hs, h⟩
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨e, -, ε, hε, hw⟩ := hγ.2.1 0 hI0 h0
  set u := min (ε / 2) 1
  have hu0 : 0 < u := lt_min (by linarith) one_pos
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.le, min_le_right _ _⟩
  have hu : u ∈ parWin 0 ε := ⟨⟨by linarith, by linarith [min_le_left (ε / 2) 1]⟩, huI⟩
  have hk := (hw 0 ⟨⟨by linarith, by linarith⟩, hI0⟩).2 u hu hu0
  rw [hconst u huI] at hk
  exact not_klt_self_of_mem (e (γ 0)).2 hk

end SingularChartStructure

end Nontrivial

/-! ## 2. The closure of an achronal subset of `M*` -/

section Closure

variable {M : Type*} [TopologicalSpace M]

namespace SingularChartStructure

variable {A : SingularKStructure (-1) M}

/-- **The core, inside every open `U`** (l.2362–2365, the achronality half; `κ = −1`, a particle
structure, every cone angle): two points of the closure of a subset `S ⊆ M*` achronal inside
`U ∩ M*` are never related by `≪_U`. -/
theorem not_lt_of_mem_closure (hA : A.IsParticleStructure) {U : TopologicalSpace.Opens M}
    {S : Set M} (hSreg : S ⊆ A.regOpens) (hS : A.IsAchronalIn ((U : Set M) ∩ A.regOpens) S)
    {x y : M} (hx : x ∈ closure S) (hy : y ∈ closure S) :
    ¬ (A.adsParticleCausality hA).lt U x y := by
  intro hxy
  set C := A.adsParticleCausality hA
  obtain ⟨y', hy'x, hy'S⟩ := mem_closure_iff.1 hy _ (C.isOpen_lt_right U x) hxy
  obtain ⟨x', hx'y, hx'S⟩ := mem_closure_iff.1 hx _ (C.isOpen_lt_left U y') hy'x
  obtain ⟨γ, hγ, h0, h1, hp⟩ := A.pushOff hA (hSreg hx'S) (hSreg hy'S) hx'y
  have hnt : IsNontrivialOn γ := isNontrivialOn_of_isCurve_klt hγ (h0 ▸ hSreg hx'S)
  exact hS γ hγ (fun u hu => ⟨(hp u hu).2, (hp u hu).1⟩) (h0 ▸ hx'S) (h1 ▸ hy'S) hnt

/-- **The closure in `M` of an achronal subset of `M*` is achronal** for the § 6 Causality
(l.2362–2365, the achronality half; DEC-267 (c); `κ = −1`, a particle structure, every cone
angle). -/
theorem isAchronal_closure_of_isAchronalIn_regOpens (hA : A.IsParticleStructure) {S : Set M}
    (hSreg : S ⊆ A.regOpens) (hS : A.IsAchronalIn A.regOpens S) :
    (A.adsParticleCausality hA).IsAchronal (closure S) := by
  intro x hx y hy
  exact not_lt_of_mem_closure hA hSreg (by simpa using hS) hx hy

/-- **…and for FutPast's time-like curves** (DEC-257): no non-trivial time-like curve of record
joins two points of the closure. -/
theorem isAchronal_closure_curves (hA : A.IsParticleStructure) {S : Set M}
    (hSreg : S ⊆ A.regOpens) (hS : A.IsAchronalIn A.regOpens S) :
    A.IsAchronal (closure S) := by
  intro γ hγ _ h0 h1 _
  exact isAchronal_closure_of_isAchronalIn_regOpens hA hSreg hS _ h0 _ h1
    (TransGen.single ⟨γ, hγ, fun _ _ => trivial, rfl, rfl⟩)

/-- **Closed and achronal** (l.2364, without « edgeless »): the closure is closed, achronal for the
§ 6 Causality and for FutPast's curves. -/
theorem closure_isClosed_isAchronal (hA : A.IsParticleStructure) {S : Set M}
    (hSreg : S ⊆ A.regOpens) (hS : A.IsAchronalIn A.regOpens S) :
    IsClosed (closure S) ∧ (A.adsParticleCausality hA).IsAchronal (closure S) ∧
      A.IsAchronal (closure S) := by
  exact ⟨isClosed_closure, isAchronal_closure_of_isAchronalIn_regOpens hA hSreg hS,
    isAchronal_closure_curves hA hSreg hS⟩

end SingularChartStructure

end Closure

/-! ## 3. Instance: the slice `θ = 0` of `ũAdS₃` -/

section Instance

open AdSCover

/-- `ũAdS₃` is a particle structure (vacuously: `sing = ∅`). -/
theorem adsCoverStructure_isParticleStructure : adsCoverStructure.IsParticleStructure := by
  intro x hx
  exact hx.elim

/-- **Instance of the hypotheses and of the conclusion**: in `ũAdS₃` the slice `{θ = 0}` is
regular, achronal in `M*`, and its closure is closed and achronal in both senses. -/
theorem adsCoverStructure_closure_isAchronal_slice :
    {z : AdSCover 2 | z.angle = 0} ⊆ adsCoverStructure.regOpens ∧
      adsCoverStructure.IsAchronalIn adsCoverStructure.regOpens {z : AdSCover 2 | z.angle = 0} ∧
      IsClosed (closure {z : AdSCover 2 | z.angle = 0}) ∧
      (adsCoverStructure.adsParticleCausality adsCoverStructure_isParticleStructure).IsAchronal
        (closure {z : AdSCover 2 | z.angle = 0}) ∧
      adsCoverStructure.IsAchronal (closure {z : AdSCover 2 | z.angle = 0}) := by
  have hreg : {z : AdSCover 2 | z.angle = 0} ⊆ adsCoverStructure.regOpens :=
    fun _ _ => notMem_empty _
  have hach : adsCoverStructure.IsAchronalIn adsCoverStructure.regOpens
      {z : AdSCover 2 | z.angle = 0} := by
    intro γ hγ _ h0 h1 _
    have hlt := angle_lt_of_isCausalCurve_klt
      ((adsCoverStructure_isCurve_iff (isKInvariant_klt (-1))).1 hγ)
    rw [show (γ 0).angle = 0 from h0, show (γ 1).angle = 0 from h1] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hreg, hach, adsCoverStructure.closure_isClosed_isAchronal
    adsCoverStructure_isParticleStructure hreg hach⟩

/-- **A non-degenerate instance, exercising the closure**: in `ũAdS₃` the slice `{θ = 0}` minus
the point `(0, 0)` is regular, achronal in `M*` and **not closed** (the removed point is in its
closure), and its closure is closed and achronal in both senses. -/
theorem adsCoverStructure_closure_isAchronal_punctured_slice :
    {z : AdSCover 2 | z.angle = 0} \ {mk 0 0} ⊆ adsCoverStructure.regOpens ∧
      adsCoverStructure.IsAchronalIn adsCoverStructure.regOpens
        ({z : AdSCover 2 | z.angle = 0} \ {mk 0 0}) ∧
      mk 0 0 ∈ closure ({z : AdSCover 2 | z.angle = 0} \ {mk 0 0}) ∧
      mk 0 0 ∉ {z : AdSCover 2 | z.angle = 0} \ {mk 0 0} ∧
      ¬ IsClosed ({z : AdSCover 2 | z.angle = 0} \ {mk 0 0}) ∧
      IsClosed (closure ({z : AdSCover 2 | z.angle = 0} \ {mk 0 0})) ∧
      (adsCoverStructure.adsParticleCausality adsCoverStructure_isParticleStructure).IsAchronal
        (closure ({z : AdSCover 2 | z.angle = 0} \ {mk 0 0})) ∧
      adsCoverStructure.IsAchronal (closure ({z : AdSCover 2 | z.angle = 0} \ {mk 0 0})) := by
  set T : Set (AdSCover 2) := {z : AdSCover 2 | z.angle = 0} \ {mk 0 0} with hT
  obtain ⟨hreg₀, hach₀, -⟩ := adsCoverStructure_closure_isAchronal_slice
  have hreg : T ⊆ adsCoverStructure.regOpens := fun z hz => hreg₀ hz.1
  have hach : adsCoverStructure.IsAchronalIn adsCoverStructure.regOpens T :=
    IsAchronalFor.mono_set hach₀ sdiff_subset
  set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hv : v ≠ 0 := by
    intro h
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    simp [v] at this
  set f : ℝ → AdSCover 2 := fun t => mk 0 (t • v)
  have hf : Continuous f :=
    continuous_mk.comp (continuous_const.prodMk (continuous_id.smul continuous_const))
  have hf0 : f 0 = mk 0 0 := by simp [f]
  have hmem : mk 0 0 ∈ closure T := by
    rw [← hf0]
    refine mem_closure_of_tendsto (b := 𝓝[≠] (0 : ℝ))
      (hf.tendsto 0 |>.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ⟨rfl, fun h => ?_⟩
    have h' := congrArg AdSCover.space (show f t = mk 0 0 from h)
    simp only [f, space_mk] at h'
    exact hv ((smul_eq_zero.1 h').resolve_left ht)
  have hnot : mk 0 0 ∉ T := fun h => h.2 rfl
  exact ⟨hreg, hach, hmem, hnot, fun hc => hnot (hc.closure_subset hmem),
    adsCoverStructure.closure_isClosed_isAchronal adsCoverStructure_isParticleStructure hreg hach⟩

end Instance

end GX
