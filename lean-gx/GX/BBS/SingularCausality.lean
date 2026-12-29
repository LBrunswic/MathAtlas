import GX.BBS.Achronal
import GX.BBS.CausalFutPast
import GX.BTZ.CausalityGlues

/-!
# BBS § 6, the bridge to ETT: the causal curves of a singular κ-structure give a lean-causal `Causal.Precausality` (every κ); sub-arcs, concatenation, FutPast's curves as ETT curves; a `Causal.Causality` for every regular κ-structure, `κ ≤ 0`, with the flat instance `X_0`

Target `T-bbs-s6-precausality` (`roadmap/roadmap.toml`; research target on the prose of § 6;
DEC-213, DEC-214). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.2266–2268. Imports the
strict `GX.BBS.Achronal` and `GX.BBS.CausalFutPast` (lean-causal's `Causal.Causality`,
`Causal.Curves` through them). 0 `sorry`, standard axioms only. No label: l.2263–2266 is prose,
so nothing is marked. What is open is in `GXScaffold.BBS.SingularCausalityOpen` (2 tagged `sorry`; the transitivity for `κ < 0` is `GX.BBS.AdSLocTrans`, T-bbs-ads-loc-trans).

> We already observed in section~\ref{sub.futpast} that the usual notions of causality (causal
> curves, future, past, time functions...) in regular Lorentzian manifolds still hold.
> (l.2266–2268)

## Main declarations

* **One construction** (§ 1, DEC-214 factorised): for two classes of curves `Γle ⊇ Γlt` on `[0, 1]`,
  `GX.curvePrecausality` (`x ≤_U y` iff a finite chain of `Γle`-curves inside `U` joins `x` to `y`,
  `GX.CurveJoin`, Achronal's `futFor`; `≪_U` with `Γlt`) and `GX.curveCausality` (given open
  chronological futures and pasts).
* **Curves of a singular κ-structure** (§ 2, every `κ`): sub-arcs `IsCurve.comp_affine`, the
  constant curve `isCurve_const` (every point: regular, line point, interaction).
* **The precausality** (§ 3, every `κ`, every singular set): `SingularChartStructure.precausality`
  from FutPast's `IsCurve (KLe κ)`, `IsCurve (KLt κ)`; `precausality_le_of_lt` (axiom (c));
  FutPast's `J^±`, `I^±` and FutPastLine's `FutIn` lie in its futures (`causalFuture_subset_Jplus`,
  …); **FutPast's curves are ETT curves** (`IsCurve.curveOn`, `curveOn_le`, `curveOn_lt`: a
  `Causal.CurveOn` of the precausality's relations); **it glues** (`precausality_glues`), the sheaf
  clause of `Causal.Causality`.
* **Concatenation** (§ 4): `IsCurve.concat` at the parameter `1/2`, every `κ`, every
  `G_κ`-invariant `R` transitive near the diagonal (`GX.IsLocTrans`), the junction a regular point
  or an interaction (not a singular-line point; for every junction `GX.CauchyPrinted.isCurve_concat`,
  `GX.BBS.CauchyPrinted`); `transGen_curveJoin_iff`: with no singular-line point, chains are single
  curves (in every structure: `GX.CauchyPrinted.transGen_curveJoin_iff_all`).
* **Openness** (§ 5–7): `isOpen_klt` (`KLt κ` open, every `κ`); `GX.HasChords κ` (small time-like
  chords of `X_κ`), proved for `κ = 0` (`hasChords_zero`, the straight chords `flatChord`) and
  `κ < 0` (`hasChords_neg`, the normalised secants `kChord`, Gram identity); in **every** singular
  κ-structure with chords `I^±_U(x)` is a neighbourhood of each of its regular points
  (`lt_right_mem_nhds`, `lt_left_mem_nhds`: cut the last curve, continue by a chord in a chart);
  **`SingularChartStructure.regularCausality`**: a `Causal.Causality` for every regular κ-structure
  (`sing = ∅`) with chords, so every `κ ≤ 0` (`hasChords_of_nonpos`).
* **The flat instance** (§ 6, `κ = 0`): `GX.flatCausality` on Achronal's `GX.flatStructure`;
  `KLe 0`, `KLt 0` transitive (`kle_zero_trans`, `klt_zero_trans`), so its relations are the
  printed single-curve ones (`flatCausality_le_iff`, `flatCausality_lt_iff`); its causal curves
  are `CausalCurveOn` (`flat_causalCurveOn`, `flat_chronalCurveOn`); `(1, 0) ≪ (1, e_t)`
  (`flatCausality_lt_flatPt`).
* **A singular instance** (§ 8, `κ = −1`): `exists_timelike_line_lt` (two singular points of a
  time-like line of `e(𝔢(L))` chronologically related); `HasTimelikeLines` (every singular point on
  a time-like line), with `exists_hasTimelikeLines` (`e(𝔢(L))`, singular set non-empty) and the
  regular `flatStructure_hasTimelikeLines`.

## Hypothesis checklist

| BBS / roadmap | here |
|---|---|
| « causal curves » (l.2265), FutPast's `IsCurve` | ✓ carried, every `κ` |
| `x ≤_U y` iff « a future causal curve inside `U` joins `x` to `y` » (roadmap row) | ⚠ definitional choice (DEC-213): a finite chain of such curves; equal to the printed one when no point is a singular-line point and `R` is transitive near the diagonal (`transGen_curveJoin_iff`), so in the flat instance (`flatCausality_le_iff`); equal in every structure for such an `R` (`GX.CauchyPrinted.transGen_curveJoin_iff_all`, `GX.BBS.CauchyPrinted`), so for κ ≤ 0; for every κ the printed relation is contained in it (`futIn_subset_Jplus`) |
| a `Causality` « for the singular κ-structures whose singular points all lie on time-like lines » (roadmap row) | ⚠ proved for the regular ones, `κ ≤ 0` (`regularCausality`) and pointwise at regular points of any structure; the singular points: stated, `SingularCausalityOpen.timelikeCausality` |
| « affine reparametrisation » (roadmap row) | ✓ `IsCurve.comp_affine` (sub-arcs of `[0, 1]`) |
| « concatenation » (roadmap row) | ⚠ at a junction which is not a singular-line point, `R` transitive near the diagonal; proved transitive at `κ = 0` here, at `κ < 0` in `GX.BBS.AdSLocTrans` (`isLocTrans_kle_neg`, `isLocTrans_klt_neg`); at every junction in `GX.BBS.CauchyPrinted` (`GX.CauchyPrinted.isCurve_concat`) |
| « FutPast ⊆ ETT » (roadmap row) | ✓ `IsCurve.curveOn` |

## SCOPE (disclosed)

* **(a) Chains** (DEC-213, definitional): concatenating two curves at a point of a singular line
  needs one local model reading both halves, i.e. the germ independence of the local models
  (`GX.BBS.FutPastConverseAll`, which imports this file); the chain relation is transitive by
  construction and needs no such comparison. For `R` invariant and transitive near the diagonal the
  two relations are equal (`GX.CauchyPrinted.transGen_curveJoin_iff_all`, `GX.BBS.CauchyPrinted`).
* **(b) Openness at singular points** is not proved (the time-like lines; HSFutPast SCOPE (b) at the
  apices): `SingularCausalityOpen`.
* **(c) Not here**: transitivity of `KLe κ` near the diagonal for `κ < 0` (proved in
  `GX.BBS.AdSLocTrans`, which imports this file), the comparison of `flatCausality` with lean-causal's Minkowski causality on both sheets
  (`X_0` is two copies of `E^{1,2}`; one sheet is `GX.BBS.FlatSheet`, `sheetCausality_eq_minkowski`,
  DEC-267 (b)), `κ > 0` chords.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `337f2ca`
through `GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology Relation

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. One construction for every class of curves -/

section Generic

variable {M : Type*}

/-- **`x` is joined to `y` inside `U` by a curve of `Γ`** (on `[0, 1]`, `γ 0 = x`, `γ 1 = y`):
`y ∈ futFor Γ U x` (Achronal). -/
def CurveJoin (Γ : (ℝ → M) → Prop) (U : Set M) (x y : M) : Prop := y ∈ futFor Γ U x

theorem curveJoin_mem_left {Γ : (ℝ → M) → Prop} {U : Set M} {x y : M} (h : CurveJoin Γ U x y) :
    x ∈ U := by
  obtain ⟨γ, -, hU, h0, -⟩ := h
  exact h0 ▸ hU 0 ⟨le_rfl, zero_le_one⟩

theorem curveJoin_mem_right {Γ : (ℝ → M) → Prop} {U : Set M} {x y : M} (h : CurveJoin Γ U x y) :
    y ∈ U := by
  obtain ⟨γ, -, hU, -, h1⟩ := h
  exact h1 ▸ hU 1 ⟨zero_le_one, le_rfl⟩

theorem CurveJoin.mono_set {Γ : (ℝ → M) → Prop} {U V : Set M} (hUV : U ⊆ V) {x y : M}
    (h : CurveJoin Γ U x y) : CurveJoin Γ V x y := by
  obtain ⟨γ, hγ, hU, h0, h1⟩ := h
  exact ⟨γ, hγ, fun s hs => hUV (hU s hs), h0, h1⟩

theorem CurveJoin.mono_curves {Γ Γ' : (ℝ → M) → Prop} (hΓ : ∀ γ, Γ γ → Γ' γ) {U : Set M}
    {x y : M} (h : CurveJoin Γ U x y) : CurveJoin Γ' U x y := by
  obtain ⟨γ, hγ, hU, h0, h1⟩ := h
  exact ⟨γ, hΓ γ hγ, hU, h0, h1⟩

theorem transGen_curveJoin_mem_left {Γ : (ℝ → M) → Prop} {U : Set M} {x y : M}
    (h : TransGen (CurveJoin Γ U) x y) : x ∈ U := by
  obtain ⟨c, hc, -⟩ := TransGen.head'_iff.1 h
  exact curveJoin_mem_left hc

theorem transGen_curveJoin_mem_right {Γ : (ℝ → M) → Prop} {U : Set M} {x y : M}
    (h : TransGen (CurveJoin Γ U) x y) : y ∈ U := by
  obtain ⟨c, -, hc⟩ := TransGen.tail'_iff.1 h
  exact curveJoin_mem_right hc

variable [TopologicalSpace M]

/-- **The precausality of a class of curves** (DEC-214, one construction): `x ≤_U y` iff a finite
chain of curves of `Γle` inside `U` joins `x` to `y`, `x ≪_U y` the same for `Γlt`; reflexivity
needs the constant curves to be in `Γle`. -/
def curvePrecausality (Γle Γlt : (ℝ → M) → Prop) (hconst : ∀ x : M, Γle fun _ => x) :
    Causal.Precausality M where
  le U := TransGen (CurveJoin Γle U)
  lt U := TransGen (CurveJoin Γlt U)
  le_mem_left h := transGen_curveJoin_mem_left h
  le_mem_right h := transGen_curveJoin_mem_right h
  lt_mem_left h := transGen_curveJoin_mem_left h
  lt_mem_right h := transGen_curveJoin_mem_right h
  le_refl {_ x} hx := TransGen.single ⟨fun _ => x, hconst x, fun _ _ => hx, rfl, rfl⟩
  le_trans h₁ h₂ := h₁.trans h₂
  lt_trans h₁ h₂ := h₁.trans h₂
  le_mono hVU _ _ h := h.mono fun _ _ h' => h'.mono_set hVU
  lt_mono hVU _ _ h := h.mono fun _ _ h' => h'.mono_set hVU

theorem curvePrecausality_le {Γle Γlt : (ℝ → M) → Prop} {hconst : ∀ x : M, Γle fun _ => x}
    {U : TopologicalSpace.Opens M} {x y : M} :
    (curvePrecausality Γle Γlt hconst).le U x y ↔ TransGen (CurveJoin Γle U) x y := Iff.rfl

theorem curvePrecausality_lt {Γle Γlt : (ℝ → M) → Prop} {hconst : ∀ x : M, Γle fun _ => x}
    {U : TopologicalSpace.Opens M} {x y : M} :
    (curvePrecausality Γle Γlt hconst).lt U x y ↔ TransGen (CurveJoin Γlt U) x y := Iff.rfl

/-- **The causality of a class of curves**: the precausality of `Γle`, `Γlt`, when `Γlt ⊆ Γle`,
the chronological futures and pasts inside every open set are open, and the precausality glues (the
sheaf clause of `Causal.Causality`). The last holds when the curves of the two classes are continuous on
`[0, 1]` and have their sub-arcs in the class (`GX.curvePrecausality_absolutelyMinimalOn`, in
`GX/BBS/FlatSheet.lean`), and not for every class; for the curves of a structure it is
`SingularChartStructure.precausality_glues`. -/
def curveCausality (Γle Γlt : (ℝ → M) → Prop) (hconst : ∀ x : M, Γle fun _ => x)
    (hlt : ∀ γ, Γlt γ → Γle γ)
    (hopen : ∀ (U : TopologicalSpace.Opens M) (x : M), IsOpen {y | TransGen (CurveJoin Γlt U) x y})
    (hopen' : ∀ (U : TopologicalSpace.Opens M) (x : M),
      IsOpen {y | TransGen (CurveJoin Γlt U) y x})
    (hglues : (curvePrecausality Γle Γlt hconst).Glues) : Causal.Causality M where
  toPrecausality := curvePrecausality Γle Γlt hconst
  le_of_lt h := h.mono fun _ _ h' => h'.mono_curves hlt
  isOpen_lt_right := hopen
  isOpen_lt_left := hopen'
  glues := hglues

end Generic

/-! ## 2. Sub-arcs and constant curves of a singular κ-structure -/

section Structure

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

/-- The affine map `[0, 1] → [a, b]` carries windows into windows. -/
theorem mem_parWin_affine {a b s s₁ ε : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (h : s₁ ∈ parWin s (ε / (b - a))) : a + (b - a) * s₁ ∈ parWin (a + (b - a) * s) ε := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hba : 0 < b - a := by linarith
  have e1 : (b - a) * (s - ε / (b - a)) = (b - a) * s - ε := by field_simp
  have e2 : (b - a) * (s + ε / (b - a)) = (b - a) * s + ε := by field_simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- The affine map `s ↦ a + (b − a) s` maps `[0, 1]` into `[0, 1]` when `0 ≤ a < b ≤ 1`. -/
theorem affine_mem_Icc {a b s : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : a + (b - a) * s ∈ Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩

theorem affine_lt {a b s₁ s₂ : ℝ} (hab : a < b) (h : s₁ < s₂) :
    a + (b - a) * s₁ < a + (b - a) * s₂ := by nlinarith

namespace SingularChartStructure

variable {A : SingularKStructure κ M}

/-- **A sub-arc of a curve is a curve** (every `κ`, every relation): the affine
reparametrisation `s ↦ γ (a + (b − a) s)`, `0 ≤ a < b ≤ 1`, of an `R`-curve is an `R`-curve. -/
theorem IsCurve.comp_affine {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → M} (h : A.IsCurve R γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    A.IsCurve R fun s => γ (a + (b - a) * s) := by
  obtain ⟨hc, hreg, hline⟩ := h
  have hba : 0 < b - a := by linarith
  refine ⟨hc.comp (by fun_prop) fun s hs => affine_mem_Icc ha hab hb hs, fun s hs hsr => ?_,
    fun s hs hl => ?_⟩
  · obtain ⟨e, he, ε, hε, hw⟩ := hreg _ (affine_mem_Icc ha hab hb hs) hsr
    refine ⟨e, he, ε / (b - a), div_pos hε hba, fun s₁ h₁ => ⟨(hw _ (mem_parWin_affine ha hab hb h₁)).1,
      fun s₂ h₂ h12 => (hw _ (mem_parWin_affine ha hab hb h₁)).2 _
        (mem_parWin_affine ha hab hb h₂) (affine_lt hab h12)⟩⟩
  · obtain ⟨L, tL, C, Δ, φ, hφ, ε, hε, hsrc, hw⟩ := hline _ (affine_mem_Icc ha hab hb hs) hl
    exact ⟨L, tL, C, Δ, φ, hφ, ε / (b - a), div_pos hε hba,
      fun s₁ h₁ => hsrc _ (mem_parWin_affine ha hab hb h₁),
      fun s₁ h₁ s₂ h₂ h12 => hw _ (mem_parWin_affine ha hab hb h₁) _
        (mem_parWin_affine ha hab hb h₂) (affine_lt hab h12)⟩

/-- **The constant curve is causal** (every `κ`, every point: regular, on a singular line, or an
interaction): `KLe κ` is reflexive (`kle_refl`), and at a singular-line point the line clause
compares the developed value `lineVal` with itself. -/
theorem isCurve_const (A : SingularKStructure κ M) (x : M) : A.IsCurve (KLe κ) fun _ => x := by
  refine ⟨continuousOn_const, fun s _ hx => ?_, fun s _ hl => ?_⟩
  · obtain ⟨e, he, hxe⟩ := A.exists_chart hx
    exact ⟨e, he, 1, one_pos, fun _ _ => ⟨hxe, fun _ _ _ => kle_refl (e x).2⟩⟩
  · obtain ⟨hxs, L, tL, C, Δ, φ, hxφ, -, hφ⟩ := hl
    have hsing : φ x ∈ (Δ.liftedSusp.kSuspStructure κ).sing := (hφ.1 x hxφ).2 hxs
    refine ⟨L, tL, C, Δ, φ, hφ, 1, one_pos, fun _ _ => hxφ, fun _ _ _ _ _ _ q₁ q₂ hq₁ hq₂ => ?_⟩
    have e1 : q₁ = C.lineVal κ (φ x) := by
      rcases hq₁ with ⟨hn, -⟩ | ⟨-, h⟩
      · exact absurd hsing hn
      · exact h
    have e2 : q₂ = C.lineVal κ (φ x) := by
      rcases hq₂ with ⟨hn, -⟩ | ⟨-, h⟩
      · exact absurd hsing hn
      · exact h
    have hm := (GammaLinkCircle.DevData.IsDevVal.mem Δ hq₁).1
    rw [e2, ← e1]
    exact kle_refl hm

end SingularChartStructure

end Structure

/-! ## 3. The precausality of a singular κ-structure, and its curves as ETT curves -/

section Precausality

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

namespace SingularChartStructure

variable (A : SingularKStructure κ M)

/-- **The precausality of a singular κ-structure** (every `κ`, every singular set, DEC-214):
`x ≤_U y` iff a finite chain of future causal curves of `A` (FutPast's `IsCurve (KLe κ)`) inside
`U` joins `x` to `y`; `x ≪_U y` the same with time-like curves (`IsCurve (KLt κ)`). -/
def precausality : Causal.Precausality M :=
  curvePrecausality (A.IsCurve (KLe κ)) (A.IsCurve (KLt κ)) A.isCurve_const

theorem precausality_le_iff {U : TopologicalSpace.Opens M} {x y : M} :
    A.precausality.le U x y ↔ TransGen (CurveJoin (A.IsCurve (KLe κ)) U) x y := Iff.rfl

theorem precausality_lt_iff {U : TopologicalSpace.Opens M} {x y : M} :
    A.precausality.lt U x y ↔ TransGen (CurveJoin (A.IsCurve (KLt κ)) U) x y := Iff.rfl

/-- **Axiom (c)**: `≪_U ⊆ ≤_U` (a time-like curve is causal, `KLt κ ⊆ KLe κ`). -/
theorem precausality_le_of_lt {U : TopologicalSpace.Opens M} {x y : M}
    (h : A.precausality.lt U x y) : A.precausality.le U x y :=
  h.mono fun _ _ h' => h'.mono_curves fun _ hγ => hγ.mono fun _ _ => KLt.kle

/-- **A single curve relates its ends**: FutPast–FutPastLine's local futures `J⁺_U(x)`,
`I⁺_U(x)` lie in the futures of the precausality. -/
theorem futIn_subset_Jplus (U : TopologicalSpace.Opens M) (x : M) :
    A.FutIn (KLe κ) U x ⊆ A.precausality.Jplus U {x} := fun _ h =>
  ⟨x, rfl, TransGen.single h⟩

theorem futIn_subset_Iplus (U : TopologicalSpace.Opens M) (x : M) :
    A.FutIn (KLt κ) U x ⊆ A.precausality.Iplus U {x} := fun _ h =>
  ⟨x, rfl, TransGen.single h⟩

/-- FutPast's `J⁺(x)` and `I⁺(x)` lie in those of the precausality, `U = M`. -/
theorem causalFuture_subset_Jplus (x : M) : A.causalFuture x ⊆ A.precausality.Jplus ⊤ {x} :=
  fun _ ⟨γ, hγ, h0, h1⟩ => ⟨x, rfl, TransGen.single ⟨γ, hγ, fun _ _ => trivial, h0, h1⟩⟩

theorem chronFuture_subset_Iplus (x : M) : A.chronFuture x ⊆ A.precausality.Iplus ⊤ {x} :=
  fun _ ⟨γ, hγ, h0, h1⟩ => ⟨x, rfl, TransGen.single ⟨γ, hγ, fun _ _ => trivial, h0, h1⟩⟩

theorem causalPast_subset_Jminus (x : M) : A.causalPast x ⊆ A.precausality.Jminus ⊤ {x} :=
  fun _ ⟨γ, hγ, h0, h1⟩ => ⟨x, rfl, TransGen.single ⟨γ, hγ, fun _ _ => trivial, h0, h1⟩⟩

theorem chronPast_subset_Iminus (x : M) : A.chronPast x ⊆ A.precausality.Iminus ⊤ {x} :=
  fun _ ⟨γ, hγ, h0, h1⟩ => ⟨x, rfl, TransGen.single ⟨γ, hγ, fun _ _ => trivial, h0, h1⟩⟩

variable {A}

/-- **FutPast's curves are ETT curves** (every `κ`, every relation `R`): an `R`-curve of `A` with
values in the open set `W` is a lean-causal `Causal.CurveOn` of `W` over `[0, 1]` for the chain
relations of `R`-curves — near every parameter, two ordered parameters are joined by the sub-arc
between them, inside any given open neighbourhood. -/
theorem IsCurve.curveOn {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → M} (h : A.IsCurve R γ)
    {W : TopologicalSpace.Opens M} (hW : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ W) :
    Causal.CurveOn (fun U => TransGen (CurveJoin (A.IsCurve R) U)) W γ 0 1 where
  mem := hW
  rel t ht N _ htN := by
    have hN : γ ⁻¹' N ∈ 𝓝[Icc (0 : ℝ) 1] t :=
      h.1 t ht (N.isOpen.mem_nhds htN)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hN
    refine ⟨t - δ, t + δ, by linarith, by linarith, fun s hs s' hs' h1 h2 h3 => ?_⟩
    refine TransGen.single ⟨fun r => γ (s + (s' - s) * r), h.comp_affine hs.1 h2 hs'.2,
      fun r hr => ?_, by simp, by simp⟩
    have hr1 : s ≤ s + (s' - s) * r := by nlinarith [hr.1]
    have hr2 : s + (s' - s) * r ≤ s' := by nlinarith [hr.2]
    refine hsub ⟨?_, ⟨hs.1.trans hr1, hr2.trans hs'.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- **FutPast's causal curves are ETT causal curves** of the precausality's causal relation. -/
theorem IsCurve.curveOn_le {γ : ℝ → M} (h : A.IsCurve (KLe κ) γ) {W : TopologicalSpace.Opens M}
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ W) : Causal.CurveOn A.precausality.le W γ 0 1 :=
  h.curveOn hW

/-- **FutPast's time-like curves are ETT chronal curves.** -/
theorem IsCurve.curveOn_lt {γ : ℝ → M} (h : A.IsCurve (KLt κ) γ) {W : TopologicalSpace.Opens M}
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ W) : Causal.CurveOn A.precausality.lt W γ 0 1 :=
  h.curveOn hW

/-- **The precausality of a singular κ-structure glues** (every `κ`, every singular set): each curve is
cut along a cover into sub-arcs, which are curves of `A` (`IsCurve.curveOn`). The field `glues` of the
Causalities of record. (`precausality_absolutelyMinimalOn` of `GX/BBS/FlatSheet.lean`, which imports this file,
is the same clause.) -/
theorem precausality_glues (A : SingularKStructure κ M) : A.precausality.Glues :=
  A.precausality.glues_of_curves
    (fun _ _ _ h => Causal.CurveOn.exists_of_transGen A.precausality.isRelFamily_le
      (fun _ _ ⟨γ, hγ, hU, h0, h1⟩ => ⟨γ, hγ.curveOn_le hU, h0, h1⟩) h)
    fun _ _ _ h => Causal.CurveOn.exists_of_transGen A.precausality.isRelFamily_lt
      (fun _ _ ⟨γ, hγ, hU, h0, h1⟩ => ⟨γ, hγ.curveOn_lt hU, h0, h1⟩) h

end SingularChartStructure

end Precausality

/-! ## 4. Concatenation at a junction off the singular lines -/

section Concat

variable {κ : ℝ} {M : Type*}

/-- **`R` is transitive near the diagonal of `X_κ`**: every point of `X_κ` has a neighbourhood
`N` in `ℝ × ℝ^{1,2}` such that `R` is transitive on `N ∩ X_κ`. -/
def IsLocTrans (κ : ℝ) (R : KAmb 2 → KAmb 2 → Prop) : Prop :=
  ∀ p ∈ kModel κ 2, ∃ N ∈ 𝓝 p, ∀ a ∈ N ∩ kModel κ 2, ∀ b ∈ N ∩ kModel κ 2,
    ∀ c ∈ N ∩ kModel κ 2, R a b → R b c → R a c

/-- **The concatenation** of two paths on `[0, 1]`, at the junction parameter `1/2`. -/
def concatPath (γ₁ γ₂ : ℝ → M) (s : ℝ) : M := if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1)

theorem concatPath_zero (γ₁ γ₂ : ℝ → M) : concatPath γ₁ γ₂ 0 = γ₁ 0 := by
  simp [concatPath]

theorem concatPath_one (γ₁ γ₂ : ℝ → M) : concatPath γ₁ γ₂ 1 = γ₂ 1 := by
  simp only [concatPath]; norm_num

theorem concatPath_of_le {γ₁ γ₂ : ℝ → M} {s : ℝ} (hs : s ≤ 1 / 2) :
    concatPath γ₁ γ₂ s = γ₁ (2 * s) := if_pos hs

theorem concatPath_of_lt {γ₁ γ₂ : ℝ → M} {s : ℝ} (hs : 1 / 2 < s) :
    concatPath γ₁ γ₂ s = γ₂ (2 * s - 1) := if_neg (not_le.2 hs)

theorem concatPath_half {γ₁ γ₂ : ℝ → M} : concatPath γ₁ γ₂ (1 / 2) = γ₁ 1 := by
  rw [concatPath_of_le le_rfl]; norm_num

/-- Windows before the junction. -/
theorem concat_window_left {γ₁ γ₂ : ℝ → M} {s : ℝ} (hs2 : s < 1 / 2) :
    ∀ ε > 0, ∃ ε' > 0, ∀ u ∈ parWin s ε', 2 * u ∈ parWin (2 * s) ε ∧
      concatPath γ₁ γ₂ u = γ₁ (2 * u) := by
  intro ε hε
  refine ⟨min (ε / 2) (1 / 2 - s), lt_min (by linarith) (by linarith), fun u hu => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu
  have m1 := min_le_left (ε / 2) (1 / 2 - s)
  have m2 := min_le_right (ε / 2) (1 / 2 - s)
  refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, concatPath_of_le (by linarith)⟩

/-- Windows after the junction. -/
theorem concat_window_right {γ₁ γ₂ : ℝ → M} {s : ℝ} (hs2 : 1 / 2 < s) :
    ∀ ε > 0, ∃ ε' > 0, ∀ u ∈ parWin s ε', 2 * u - 1 ∈ parWin (2 * s - 1) ε ∧
      concatPath γ₁ γ₂ u = γ₂ (2 * u - 1) := by
  intro ε hε
  refine ⟨min (ε / 2) (s - 1 / 2), lt_min (by linarith) (by linarith), fun u hu => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu
  have m1 := min_le_left (ε / 2) (s - 1 / 2)
  have m2 := min_le_right (ε / 2) (s - 1 / 2)
  refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, concatPath_of_lt (by linarith)⟩

theorem concatPath_of_ge {γ₁ γ₂ : ℝ → M} (hj : γ₁ 1 = γ₂ 0) {s : ℝ} (hs : 1 / 2 ≤ s) :
    concatPath γ₁ γ₂ s = γ₂ (2 * s - 1) := by
  rcases hs.eq_or_lt with h | h
  · rw [← h, concatPath_half, hj]; norm_num
  · exact concatPath_of_lt h

variable [TopologicalSpace M]

theorem continuousOn_concatPath {γ₁ γ₂ : ℝ → M} (h₁ : ContinuousOn γ₁ (Icc 0 1))
    (h₂ : ContinuousOn γ₂ (Icc 0 1)) (hj : γ₁ 1 = γ₂ 0) :
    ContinuousOn (concatPath γ₁ γ₂) (Icc 0 1) := by
  have hU : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [hU]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine (ContinuousOn.comp (g := γ₁) (f := fun s : ℝ => 2 * s) h₁ (by fun_prop)
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr fun s hs => concatPath_of_le hs.2
  · refine (ContinuousOn.comp (g := γ₂) (f := fun s : ℝ => 2 * s - 1) h₂ (by fun_prop)
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr fun s hs => ?_
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, concatPath_half, hj]; norm_num
    · exact concatPath_of_lt h

namespace SingularChartStructure

variable {A : SingularKStructure κ M}

/-- The clause of `IsCurve` at a singular-line parameter, named. -/
def LineClauseS (A : SingularKStructure κ M) (R : KAmb 2 → KAmb 2 → Prop) (γ : ℝ → M) (s : ℝ) :
    Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
    (φ : OpenPartialHomeomorph M (Susp (BiSusp L))),
    A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ ∧ ∃ ε > 0, (∀ s₁ ∈ parWin s ε, γ s₁ ∈ φ.source) ∧
      ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε, s₁ < s₂ → (γ s₁ ∈ A.sing ∨ γ s₂ ∈ A.sing) →
        ∀ q₁ q₂, Δ.IsDevVal κ (φ (γ s₁)) q₁ → Δ.IsDevVal κ (φ (γ s₂)) q₂ → R q₁ q₂

theorem isCurve_iff {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → M} :
    A.IsCurve R γ ↔ ContinuousOn γ (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ A.sing → A.RegClause R γ s) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, A.IsSingLinePoint (γ s) → A.LineClauseS R γ s := Iff.rfl

/-- **Transfer of the regular clause** along a strictly increasing change of parameter which
carries small windows into windows. -/
theorem regClause_transfer {R : KAmb 2 → KAmb 2 → Prop} {γ c : ℝ → M} {f : ℝ → ℝ} {s t : ℝ}
    (hf : ∀ ε > 0, ∃ ε' > 0, ∀ u ∈ parWin s ε', f u ∈ parWin t ε ∧ c u = γ (f u))
    (hmono : ∀ u v, u < v → f u < f v) (h : A.RegClause R γ t) : A.RegClause R c s := by
  obtain ⟨e, he, ε, hε, hw⟩ := h
  obtain ⟨ε', hε', hW⟩ := hf ε hε
  refine ⟨e, he, ε', hε', fun s₁ h₁ => ?_⟩
  rw [(hW s₁ h₁).2]
  refine ⟨(hw _ (hW s₁ h₁).1).1, fun s₂ h₂ h12 => ?_⟩
  rw [(hW s₂ h₂).2]
  exact (hw _ (hW s₁ h₁).1).2 _ (hW s₂ h₂).1 (hmono _ _ h12)

/-- **Transfer of the line clause** along the same changes of parameter. -/
theorem lineClauseS_transfer {R : KAmb 2 → KAmb 2 → Prop} {γ c : ℝ → M} {f : ℝ → ℝ} {s t : ℝ}
    (hf : ∀ ε > 0, ∃ ε' > 0, ∀ u ∈ parWin s ε', f u ∈ parWin t ε ∧ c u = γ (f u))
    (hmono : ∀ u v, u < v → f u < f v) (h : A.LineClauseS R γ t) : A.LineClauseS R c s := by
  obtain ⟨L, tL, C, Δ, φ, hφ, ε, hε, hsrc, hw⟩ := h
  obtain ⟨ε', hε', hW⟩ := hf ε hε
  refine ⟨L, tL, C, Δ, φ, hφ, ε', hε', fun s₁ h₁ => (hW s₁ h₁).2 ▸ hsrc _ (hW s₁ h₁).1,
    fun s₁ h₁ s₂ h₂ h12 hor q₁ q₂ hq₁ hq₂ => ?_⟩
  rw [(hW s₁ h₁).2, (hW s₂ h₂).2] at hor
  rw [(hW s₁ h₁).2] at hq₁
  rw [(hW s₂ h₂).2] at hq₂
  exact hw _ (hW s₁ h₁).1 _ (hW s₂ h₂).1 (hmono _ _ h12) hor q₁ q₂ hq₁ hq₂

/-- **The regular clause at a regular junction**: in the chart of the first curve, the second
curve reads through the chart change (an element of `G_κ`, `R` invariant), and a pair across the
junction is related by transitivity near the diagonal. -/
theorem junction_regClause {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R)
    (hT : IsLocTrans κ R) {γ₁ γ₂ : ℝ → M}
    (hcont : ContinuousOn (concatPath γ₁ γ₂) (Icc 0 1))
    (hr₁ : ∀ s ∈ Icc (0 : ℝ) 1, γ₁ s ∉ A.sing → A.RegClause R γ₁ s)
    (hr₂ : ∀ s ∈ Icc (0 : ℝ) 1, γ₂ s ∉ A.sing → A.RegClause R γ₂ s) (hj : γ₁ 1 = γ₂ 0)
    (hy : γ₁ 1 ∉ A.sing) : A.RegClause R (concatPath γ₁ γ₂) (1 / 2) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨e₁, he₁, ε₁, hε₁, hw₁⟩ := hr₁ 1 h1 hy
  obtain ⟨e₂, he₂, ε₂, hε₂, hw₂⟩ := hr₂ 0 h0 (hj ▸ hy)
  have hy₁ : γ₁ 1 ∈ e₁.source := (hw₁ 1 ⟨⟨by linarith, by linarith⟩, h1⟩).1
  have hy₂ : γ₁ 1 ∈ e₂.source := hj ▸ (hw₂ 0 ⟨⟨by linarith, by linarith⟩, h0⟩).1
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e₁ he₁ e₂ he₂) hy₁ hy₂
  obtain ⟨N, hN, hNt⟩ := hT _ (e₁ (γ₁ 1)).2
  have hNe : (fun z => (e₁ z : KAmb 2)) ⁻¹' N ∈ 𝓝 (γ₁ 1) :=
    (continuous_subtype_val.continuousAt.comp (e₁.continuousAt hy₁)).preimage_mem_nhds hN
  have hW : {z | e₂ z = g • e₁ z} ∩ ((fun z => (e₁ z : KAmb 2)) ⁻¹' N ∩ e₁.source) ∈
      𝓝 (concatPath γ₁ γ₂ (1 / 2)) := by
    rw [concatPath_half]
    exact inter_mem hg (inter_mem hNe (e₁.open_source.mem_nhds hy₁))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hcont (1 / 2) hhalf).preimage_mem_nhdsWithin hW)
  set ε := min δ (min (ε₁ / 2) (ε₂ / 2)) with hεdef
  have hε : 0 < ε := lt_min hδ (lt_min (by linarith) (by linarith))
  have mδ : ε ≤ δ := min_le_left _ _
  have m1 : ε ≤ ε₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have m2 : ε ≤ ε₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set c := concatPath γ₁ γ₂
  have hin : ∀ u ∈ parWin (1 / 2) ε, e₂ (c u) = g • e₁ (c u) ∧ (e₁ (c u) : KAmb 2) ∈ N ∧
      c u ∈ e₁.source := fun u hu => by
    refine hball ⟨?_, hu.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩
  have hL : ∀ u ∈ parWin (1 / 2) ε, u ≤ 1 / 2 → 2 * u ∈ parWin 1 ε₁ := fun u hu hu2 =>
    ⟨⟨by linarith [hu.1.1], by linarith⟩, by linarith [hu.2.1], by linarith⟩
  have hRt : ∀ u ∈ parWin (1 / 2) ε, 1 / 2 ≤ u → 2 * u - 1 ∈ parWin 0 ε₂ := fun u hu hu2 =>
    ⟨⟨by linarith, by linarith [hu.1.2]⟩, by linarith, by linarith [hu.2.2]⟩
  have hR1 : ∀ u ∈ parWin (1 / 2) ε, ∀ v ∈ parWin (1 / 2) ε, v ≤ 1 / 2 → u < v →
      R (e₁ (c u) : KAmb 2) (e₁ (c v)) := fun u hu v hv hv2 huv => by
    have hu2 : u ≤ 1 / 2 := by linarith
    show R (e₁ (concatPath γ₁ γ₂ u) : KAmb 2) (e₁ (concatPath γ₁ γ₂ v))
    rw [concatPath_of_le hu2, concatPath_of_le hv2]
    exact (hw₁ _ (hL u hu hu2)).2 _ (hL v hv hv2) (by linarith)
  have hR2 : ∀ u ∈ parWin (1 / 2) ε, ∀ v ∈ parWin (1 / 2) ε, 1 / 2 ≤ u → u < v →
      R (e₁ (c u) : KAmb 2) (e₁ (c v)) := fun u hu v hv hu2 huv => by
    have hv2 : 1 / 2 ≤ v := by linarith
    have key : R (e₂ (c u) : KAmb 2) (e₂ (c v)) := by
      show R (e₂ (concatPath γ₁ γ₂ u) : KAmb 2) (e₂ (concatPath γ₁ γ₂ v))
      rw [concatPath_of_ge hj hu2, concatPath_of_ge hj hv2]
      exact (hw₂ _ (hRt u hu hu2)).2 _ (hRt v hv hv2) (by linarith)
    rw [(hin u hu).1, (hin v hv).1] at key
    exact (hR g _ _ (e₁ (c u)).2).1 key
  have hmid : (1 / 2 : ℝ) ∈ parWin (1 / 2) ε := ⟨⟨by linarith, by linarith⟩, hhalf⟩
  refine ⟨e₁, he₁, ε, hε, fun s₁ h₁ => ⟨(hin s₁ h₁).2.2, fun s₂ h₂ h12 => ?_⟩⟩
  by_cases hs₂ : s₂ ≤ 1 / 2
  · exact hR1 s₁ h₁ s₂ h₂ hs₂ h12
  by_cases hs₁ : 1 / 2 ≤ s₁
  · exact hR2 s₁ h₁ s₂ h₂ hs₁ h12
  rw [not_le] at hs₁ hs₂
  exact hNt _ ⟨(hin s₁ h₁).2.1, (e₁ _).2⟩ _ ⟨(hin _ hmid).2.1, (e₁ _).2⟩ _
    ⟨(hin s₂ h₂).2.1, (e₁ _).2⟩
    (hR1 s₁ h₁ _ hmid le_rfl hs₁) (hR2 _ hmid s₂ h₂ le_rfl hs₂)

/-- **Concatenation of curves** (every `κ`, every `G_κ`-invariant relation transitive near the
diagonal): two `R`-curves with `γ₁ 1 = γ₂ 0` concatenate into an `R`-curve when the junction is
not a singular-line point (a regular point, or an interaction, where only continuity is asked). -/
theorem IsCurve.concat {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) (hT : IsLocTrans κ R)
    {γ₁ γ₂ : ℝ → M} (h₁ : A.IsCurve R γ₁) (h₂ : A.IsCurve R γ₂) (hj : γ₁ 1 = γ₂ 0)
    (hjl : ¬ A.IsSingLinePoint (γ₁ 1)) : A.IsCurve R (concatPath γ₁ γ₂) := by
  obtain ⟨hc₁, hr₁, hl₁⟩ := h₁
  obtain ⟨hc₂, hr₂, hl₂⟩ := h₂
  have hcont := continuousOn_concatPath hc₁ hc₂ hj
  have hm1 : ∀ u v : ℝ, u < v → 2 * u < 2 * v := fun u v h => by linarith
  have hm2 : ∀ u v : ℝ, u < v → 2 * u - 1 < 2 * v - 1 := fun u v h => by linarith
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨hcont, fun s hs hsr => ?_, fun s hs hsl => ?_⟩
  · rcases lt_trichotomy s (1 / 2) with hlt | heq | hgt
    · have h2s : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
      rw [concatPath_of_le hlt.le] at hsr
      exact regClause_transfer (concat_window_left hlt) hm1 (hr₁ _ h2s hsr)
    · subst heq
      rw [concatPath_half] at hsr
      exact junction_regClause hR hT hcont hr₁ hr₂ hj hsr
    · have h2s : 2 * s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
      rw [concatPath_of_lt hgt] at hsr
      exact regClause_transfer (concat_window_right hgt) hm2 (hr₂ _ h2s hsr)
  · rcases lt_trichotomy s (1 / 2) with hlt | heq | hgt
    · have h2s : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
      rw [concatPath_of_le hlt.le] at hsl
      exact lineClauseS_transfer (concat_window_left hlt) hm1 (hl₁ _ h2s hsl)
    · subst heq
      rw [concatPath_half] at hsl
      exact absurd hsl hjl
    · have h2s : 2 * s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
      rw [concatPath_of_lt hgt] at hsl
      exact lineClauseS_transfer (concat_window_right hgt) hm2 (hl₂ _ h2s hsl)

/-- **Chains reduce to single curves** when no point is a singular-line point and `R` is
`G_κ`-invariant and transitive near the diagonal: the precausality's relation is then the printed
one, « a future curve inside `U` joins `x` to `y` ». -/
theorem transGen_curveJoin_iff {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R)
    (hT : IsLocTrans κ R) (hA : ∀ x, ¬ A.IsSingLinePoint x) {U : Set M} {x y : M} :
    TransGen (CurveJoin (A.IsCurve R) U) x y ↔ CurveJoin (A.IsCurve R) U x y := by
  refine ⟨fun h => ?_, TransGen.single⟩
  induction h with
  | single h => exact h
  | tail _ hbc ih =>
    obtain ⟨γ₁, h₁, hU₁, h₁0, h₁1⟩ := ih
    obtain ⟨γ₂, h₂, hU₂, h₂0, h₂1⟩ := hbc
    have hj : γ₁ 1 = γ₂ 0 := h₁1.trans h₂0.symm
    refine ⟨concatPath γ₁ γ₂, h₁.concat hR hT h₂ hj (hA _), fun s hs => ?_,
      by rw [concatPath_zero, h₁0], by rw [concatPath_one, h₂1]⟩
    by_cases hs2 : s ≤ 1 / 2
    · rw [concatPath_of_le hs2]; exact hU₁ _ ⟨by linarith [hs.1], by linarith⟩
    · rw [concatPath_of_lt (not_le.1 hs2)]; exact hU₂ _ ⟨by linarith, by linarith [hs.2]⟩

end SingularChartStructure

end Concat

/-! ## 5. `KLt κ` is open, every `κ` -/

section Open

/-- **The local chronological relation of `X_κ` is open** in the pair (every `κ`): three strict
inequalities between continuous functions. -/
theorem isOpen_klt (κ : ℝ) : IsOpen {p : KAmb 2 × KAmb 2 | KLt κ p.1 p.2} := by
  have hP : Continuous fun p : KAmb 2 × KAmb 2 => kPolar κ p.1 p.2 := by
    unfold kPolar Causal.Flat.minkB; fun_prop
  have hT : Continuous fun p : KAmb 2 × KAmb 2 => p.2 - kPolar κ p.1 p.2 • p.1 := by fun_prop
  have hM : Continuous fun p : KAmb 2 × KAmb 2 => kMetric κ (p.2 - kPolar κ p.1 p.2 • p.1) := by
    have : Continuous fun v : KAmb 2 => kMetric κ v := by
      unfold kMetric
      exact ((continuous_fst.pow 2).div_const κ).add
        (Causal.Flat.continuous_minkQ.comp continuous_snd)
    exact this.comp hT
  have hK : Continuous fun p : KAmb 2 × KAmb 2 => kTime κ p.1 (p.2 - kPolar κ p.1 p.2 • p.1) :=
    (continuous_kTime κ).comp (continuous_fst.prodMk hT)
  exact ((isOpen_lt continuous_const hP).inter (isOpen_lt hM continuous_const)).inter
    (isOpen_lt continuous_const hK) |>.preimage continuous_id |> fun h => by
      simpa [KLt, Set.setOf_and, Set.inter_assoc] using h

theorem isOpen_klt_right (κ : ℝ) (a : KAmb 2) : IsOpen {b : KAmb 2 | KLt κ a b} :=
  (isOpen_klt κ).preimage (continuous_const.prodMk continuous_id)

theorem isOpen_klt_left (κ : ℝ) (b : KAmb 2) : IsOpen {a : KAmb 2 | KLt κ a b} :=
  (isOpen_klt κ).preimage (continuous_id.prodMk continuous_const)

end Open

/-! ## 6. `KLe 0`, `KLt 0` on `X_0`, and the chords of `X_κ`, `κ ≤ 0` -/

section Flat

/-- **`KLt 0` on `X_0`**: same sheet, the spatial difference time-like, future for the sheet's
time `x₀ t`. -/
theorem klt_zero_iff {a b : KAmb 2} (ha : a ∈ kModel 0 2) (hb : b ∈ kModel 0 2) :
    KLt 0 a b ↔ b.1 = a.1 ∧ Causal.Flat.minkQ (b.2 - a.2) < 0 ∧ 0 < a.1 * (b.2.1 - a.2.1) := by
  have ha2 := fst_sq_of_mem_kModel_zero ha
  constructor
  · intro h
    obtain ⟨hb1, hP⟩ := fst_eq_of_kle_zero ha hb h.kle
    have hm := h.2.1
    have ht := h.2.2
    rw [kTime_zero_eq hb1 hP] at ht
    rw [hP, one_smul] at hm
    simp only [kMetric, Prod.fst_sub, Prod.snd_sub, div_zero, zero_add] at hm
    refine ⟨hb1, hm, ?_⟩
    rw [hb1] at ht
    linarith
  · rintro ⟨hb1, hm, ht⟩
    have hP : kPolar 0 a b = 1 := by
      simp only [kPolar, zero_mul, add_zero, hb1]; nlinarith
    unfold KLt
    rw [hP, one_smul]
    refine ⟨by norm_num, ?_, ?_⟩
    · simpa [kMetric] using hm
    · simp only [kTime, le_refl, if_true, Prod.fst_sub, Prod.snd_sub, hb1, sub_self, zero_mul,
        sub_zero]
      linarith


/-- **`KLe 0` on `X_0`**: same sheet, the spatial difference causal, future for `x₀ t`. -/
theorem kle_zero_iff {a b : KAmb 2} (ha : a ∈ kModel 0 2) (hb : b ∈ kModel 0 2) :
    KLe 0 a b ↔ b.1 = a.1 ∧ Causal.Flat.minkQ (b.2 - a.2) ≤ 0 ∧ 0 ≤ a.1 * (b.2.1 - a.2.1) := by
  have ha2 := fst_sq_of_mem_kModel_zero ha
  constructor
  · intro h
    obtain ⟨hb1, hP⟩ := fst_eq_of_kle_zero ha hb h
    have hm := h.2.1
    have ht := h.2.2
    rw [kTime_zero_eq hb1 hP] at ht
    rw [hP, one_smul] at hm
    simp only [kMetric, Prod.fst_sub, Prod.snd_sub, div_zero, zero_add] at hm
    refine ⟨hb1, hm, ?_⟩
    rw [hb1] at ht
    linarith
  · rintro ⟨hb1, hm, ht⟩
    have hP : kPolar 0 a b = 1 := by
      simp only [kPolar, zero_mul, add_zero, hb1]; nlinarith
    unfold KLe
    rw [hP, one_smul]
    refine ⟨by norm_num, ?_, ?_⟩
    · simpa [kMetric] using hm
    · simp only [kTime, le_refl, if_true, Prod.fst_sub, Prod.snd_sub, hb1, sub_self, zero_mul,
        sub_zero]
      linarith

/-- The spatial difference, turned to the future of the sheet of `a`. -/
theorem isFutureCausal_of_kle_zero {a b : KAmb 2} (ha : a ∈ kModel 0 2) (hb : b ∈ kModel 0 2)
    (h : KLe 0 a b) : Causal.Flat.IsFutureCausal (a.1 • (b.2 - a.2)) := by
  obtain ⟨-, hm, ht⟩ := (kle_zero_iff ha hb).1 h
  have ha2 := fst_sq_of_mem_kModel_zero ha
  refine ⟨by simpa [smul_eq_mul] using ht, ?_⟩
  rw [Causal.Flat.minkQ_smul, ha2, one_mul]; exact hm

theorem isFutureTimelike_of_klt_zero {a b : KAmb 2} (ha : a ∈ kModel 0 2) (hb : b ∈ kModel 0 2)
    (h : KLt 0 a b) : Causal.Flat.IsFutureTimelike (a.1 • (b.2 - a.2)) := by
  obtain ⟨-, hm, ht⟩ := (klt_zero_iff ha hb).1 h
  have ha2 := fst_sq_of_mem_kModel_zero ha
  refine ⟨by simpa [smul_eq_mul] using ht, ?_⟩
  rw [Causal.Flat.minkQ_smul, ha2, one_mul]; exact hm

/-- **`KLe 0` is transitive on `X_0`.** -/
theorem kle_zero_trans {a b c : KAmb 2} (ha : a ∈ kModel 0 2) (hb : b ∈ kModel 0 2)
    (hc : c ∈ kModel 0 2) (h₁ : KLe 0 a b) (h₂ : KLe 0 b c) : KLe 0 a c := by
  have hb1 := ((kle_zero_iff ha hb).1 h₁).1
  have hc1 := ((kle_zero_iff hb hc).1 h₂).1
  have hs := Causal.Flat.isFutureCausal_add (isFutureCausal_of_kle_zero ha hb h₁)
    (isFutureCausal_of_kle_zero hb hc h₂)
  rw [hb1, ← smul_add, show b.2 - a.2 + (c.2 - b.2) = c.2 - a.2 by abel] at hs
  have ha2 := fst_sq_of_mem_kModel_zero ha
  refine (kle_zero_iff ha hc).2 ⟨hc1.trans hb1, ?_, ?_⟩
  · have := hs.2; rwa [Causal.Flat.minkQ_smul, ha2, one_mul] at this
  · simpa [smul_eq_mul] using hs.1

/-- **`KLt 0` is transitive on `X_0`.** -/
theorem klt_zero_trans {a b c : KAmb 2} (ha : a ∈ kModel 0 2) (hb : b ∈ kModel 0 2)
    (hc : c ∈ kModel 0 2) (h₁ : KLt 0 a b) (h₂ : KLt 0 b c) : KLt 0 a c := by
  have hb1 := ((klt_zero_iff ha hb).1 h₁).1
  have hc1 := ((klt_zero_iff hb hc).1 h₂).1
  have hs := Causal.Flat.isFutureTimelike_add (isFutureTimelike_of_klt_zero ha hb h₁)
    (isFutureTimelike_of_klt_zero hb hc h₂).isFutureCausal
  rw [hb1, ← smul_add, show b.2 - a.2 + (c.2 - b.2) = c.2 - a.2 by abel] at hs
  have ha2 := fst_sq_of_mem_kModel_zero ha
  refine (klt_zero_iff ha hc).2 ⟨hc1.trans hb1, ?_, ?_⟩
  · have := hs.2; rwa [Causal.Flat.minkQ_smul, ha2, one_mul] at this
  · simpa [smul_eq_mul] using hs.1

/-- `KLe 0` is transitive near the diagonal (globally, on `X_0`). -/
theorem isLocTrans_kle_zero : IsLocTrans 0 (KLe 0) := fun _ _ =>
  ⟨univ, univ_mem, fun _ ha _ hb _ hc h₁ h₂ => kle_zero_trans ha.2 hb.2 hc.2 h₁ h₂⟩

/-- `KLt 0` is transitive near the diagonal (globally, on `X_0`). -/
theorem isLocTrans_klt_zero : IsLocTrans 0 (KLt 0) := fun _ _ =>
  ⟨univ, univ_mem, fun _ ha _ hb _ hc h₁ h₂ => klt_zero_trans ha.2 hb.2 hc.2 h₁ h₂⟩

/-- **The chord of `X_0`** from `a` to `b`: `s ↦ (a₀, a_w + s (b_w − a_w))`, on the sheet of `a`. -/
def flatChord (a b : kModel 0 2) (s : ℝ) : kModel 0 2 :=
  ⟨((a : KAmb 2).1, (a : KAmb 2).2 + s • ((b : KAmb 2).2 - (a : KAmb 2).2)), by
    have := fst_sq_of_mem_kModel_zero a.2
    simp only [kModel, kForm, mem_setOf_eq, zero_mul, add_zero]
    exact this⟩

theorem flatChord_zero (a b : kModel 0 2) : flatChord a b 0 = a := by
  apply Subtype.ext; simp [flatChord]

theorem flatChord_one {a b : kModel 0 2} (h : (b : KAmb 2).1 = (a : KAmb 2).1) :
    flatChord a b 1 = b := by
  apply Subtype.ext
  simp only [flatChord, one_smul, add_sub_cancel]
  exact Prod.ext h.symm rfl

theorem flatChord_val {a b : kModel 0 2} (h : (b : KAmb 2).1 = (a : KAmb 2).1) (s : ℝ) :
    (flatChord a b s : KAmb 2) = (1 - s) • (a : KAmb 2) + s • (b : KAmb 2) := by
  apply Prod.ext
  · simp only [flatChord, Prod.fst_add, Prod.smul_fst, smul_eq_mul, h]; ring
  · simp only [flatChord, Prod.snd_add, Prod.smul_snd]; module

theorem continuous_flatChord (a b : kModel 0 2) : Continuous (flatChord a b) :=
  (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))).subtype_mk _

/-- **A chord with time-like ends is a time-like curve** of the flat structure. -/
theorem klt_flatChord {a b : kModel 0 2} (h : KLt 0 (a : KAmb 2) b) {s₁ s₂ : ℝ} (h12 : s₁ < s₂) :
    KLt 0 (flatChord a b s₁ : KAmb 2) (flatChord a b s₂) := by
  obtain ⟨hb1, hm, ht⟩ := (klt_zero_iff a.2 b.2).1 h
  refine (klt_zero_iff (flatChord a b s₁).2 (flatChord a b s₂).2).2 ⟨rfl, ?_, ?_⟩
  · have e : (flatChord a b s₂ : KAmb 2).2 - (flatChord a b s₁ : KAmb 2).2 =
        (s₂ - s₁) • ((b : KAmb 2).2 - (a : KAmb 2).2) := by
      simp only [flatChord]; module
    rw [e, Causal.Flat.minkQ_smul]
    have hs : 0 < s₂ - s₁ := by linarith
    have : 0 < (s₂ - s₁) ^ 2 := by positivity
    nlinarith
  · simp only [flatChord, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    have : 0 < s₂ - s₁ := by linarith
    have e : (a : KAmb 2).1 * ((a : KAmb 2).2.1 + s₂ * ((b : KAmb 2).2.1 - (a : KAmb 2).2.1) -
        ((a : KAmb 2).2.1 + s₁ * ((b : KAmb 2).2.1 - (a : KAmb 2).2.1))) =
        (s₂ - s₁) * ((a : KAmb 2).1 * ((b : KAmb 2).2.1 - (a : KAmb 2).2.1)) := by ring
    rw [e]
    positivity

theorem isCurve_flatChord {a b : kModel 0 2} (h : KLt 0 (a : KAmb 2) b) :
    flatStructure.IsCurve (KLt 0) (flatChord a b) :=
  flat_isCurve (continuous_flatChord a b).continuousOn fun _ _ _ _ h12 => klt_flatChord h h12

/-- The chord stays within `max (dist a y) (dist b y)` of any point `y`. -/
theorem dist_flatChord_le {a b : kModel 0 2} (h : (b : KAmb 2).1 = (a : KAmb 2).1) (y : kModel 0 2)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : dist (flatChord a b s) y ≤ max (dist a y) (dist b y) := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    flatChord_val h]
  have e : (1 - s) • (a : KAmb 2) + s • (b : KAmb 2) - y =
      (1 - s) • ((a : KAmb 2) - y) + s • ((b : KAmb 2) - y) := by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg hs.1]
  nlinarith [le_max_left ‖(a : KAmb 2) - y‖ ‖(b : KAmb 2) - y‖,
    le_max_right ‖(a : KAmb 2) - y‖ ‖(b : KAmb 2) - y‖, hs.1, hs.2]


/-- **`X_κ` has small time-like chords**: two `KLt κ`-related points close enough to a point `p`
of `X_κ` are joined by a continuous path of `X_κ`, all of whose ordered pairs are `KLt κ`-related,
staying within any prescribed distance of `p`. -/
def HasChords (κ : ℝ) : Prop :=
  ∀ p : kModel κ 2, ∀ r > 0, ∃ ρ > 0, ∀ a b : kModel κ 2, dist a p < ρ → dist b p < ρ →
    KLt κ (a : KAmb 2) b → ∃ c : ℝ → kModel κ 2, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
      (∀ s ∈ Icc (0 : ℝ) 1, dist (c s) p < r) ∧
      ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, s₁ < s₂ → KLt κ (c s₁ : KAmb 2) (c s₂)

/-- **`X_0` has chords**: the straight chords `GX.flatChord`. -/
theorem hasChords_zero : HasChords 0 := by
  intro p r hr
  refine ⟨r, hr, fun a b ha hb hab => ⟨flatChord a b, continuous_flatChord a b, flatChord_zero a b,
    flatChord_one ((klt_zero_iff a.2 b.2).1 hab).1, fun s hs => ?_,
    fun s₁ _ s₂ _ h12 => klt_flatChord hab h12⟩⟩
  exact (dist_flatChord_le ((klt_zero_iff a.2 b.2).1 hab).1 p hs).trans_lt (max_lt ha hb)

/-! ### The chords of `X_κ`, `κ < 0` -/

theorem kForm_smul (κ c : ℝ) (p : KAmb 2) : kForm κ (c • p) = c ^ 2 * kForm κ p := by
  simp only [kForm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Causal.Flat.minkQ_smul]; ring

theorem kPolar_comb (κ α β α' β' : ℝ) (a b : KAmb 2) :
    kPolar κ (α • a + β • b) (α' • a + β' • b) =
      α * α' * kForm κ a + (α * β' + β * α') * kPolar κ a b + β * β' * kForm κ b := by
  simp only [kPolar, kForm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Causal.Flat.minkB_add_left, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_left,
    Causal.Flat.minkB_smul_right, Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_comm b.2 a.2]
  ring

theorem kPolar_smul_smul (κ c c' : ℝ) (p q : KAmb 2) :
    kPolar κ (c • p) (c' • q) = c * c' * kPolar κ p q := by
  simp only [kPolar, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Causal.Flat.minkB_smul_left,
    Causal.Flat.minkB_smul_right]
  ring

theorem kForm_tangent {κ : ℝ} {a b : KAmb 2} (ha : a ∈ kModel κ 2) (hb : b ∈ kModel κ 2) :
    kForm κ (b - kPolar κ a b • a) = 1 - kPolar κ a b ^ 2 := by
  have ha' : kForm κ a = 1 := ha
  have hb' : kForm κ b = 1 := hb
  rw [← kPolar_self, show b - kPolar κ a b • a = (-kPolar κ a b) • a + (1 : ℝ) • b by module,
    kPolar_comb, ha', hb']
  ring

/-- **`KLt κ` for `κ < 0`**: `⟨a, b⟩² < 1` and the area form `ω(a, b) = a₀ b_t − b₀ a_t` positive. -/
theorem klt_neg_iff {κ : ℝ} (hκ : κ < 0) {a b : KAmb 2} (ha : a ∈ kModel κ 2)
    (hb : b ∈ kModel κ 2) :
    KLt κ a b ↔ kPolar κ a b ^ 2 < 1 ∧ 0 < a.1 * b.2.1 - b.1 * a.2.1 := by
  have hM : kMetric κ (b - kPolar κ a b • a) = (1 - kPolar κ a b ^ 2) / κ := by
    rw [← kForm_tangent ha hb, ← kappa_mul_kMetric hκ.ne, mul_div_cancel_left₀ _ hκ.ne]
  have hT : kTime κ a (b - kPolar κ a b • a) = a.1 * b.2.1 - b.1 * a.2.1 := by
    simp only [kTime, hκ.le, if_true, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  unfold KLt
  rw [hM, hT, div_neg_iff]
  constructor
  · rintro ⟨-, h, ht⟩
    rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact ⟨by linarith, ht⟩
    · exact absurd h2 (not_lt.2 hκ.le)
  · rintro ⟨h, ht⟩
    refine ⟨by nlinarith, Or.inl ⟨by linarith, hκ⟩, ht⟩

/-- The secant `(1 − s) a + s b`. -/
def kSec (a b : KAmb 2) (s : ℝ) : KAmb 2 := (1 - s) • a + s • b

/-- **The chord of `X_κ`** from `a` to `b`: the secant, normalised to `F_κ = 1` (the geodesic of
the plane `span(a, b)`). -/
def kChord (κ : ℝ) (a b : KAmb 2) (s : ℝ) : KAmb 2 := (√(kForm κ (kSec a b s)))⁻¹ • kSec a b s

theorem kForm_kSec {κ : ℝ} {a b : KAmb 2} (ha : a ∈ kModel κ 2) (hb : b ∈ kModel κ 2) (s : ℝ) :
    kForm κ (kSec a b s) = 1 - 2 * s * (1 - s) * (1 - kPolar κ a b) := by
  have ha' : kForm κ a = 1 := ha
  have hb' : kForm κ b = 1 := hb
  rw [kSec, ← kPolar_self, kPolar_comb, ha', hb']
  ring

theorem kForm_kSec_pos {κ : ℝ} {a b : KAmb 2} (ha : a ∈ kModel κ 2) (hb : b ∈ kModel κ 2)
    (hP : kPolar κ a b ^ 2 < 1) (s : ℝ) : 0 < kForm κ (kSec a b s) := by
  rw [kForm_kSec ha hb]
  have h1 : kPolar κ a b < 1 := by nlinarith
  have h2 : -1 < kPolar κ a b := by nlinarith
  have hs : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  nlinarith

theorem kChord_mem {κ : ℝ} {a b : KAmb 2} (ha : a ∈ kModel κ 2) (hb : b ∈ kModel κ 2)
    (hP : kPolar κ a b ^ 2 < 1) (s : ℝ) : kChord κ a b s ∈ kModel κ 2 := by
  have hN := kForm_kSec_pos ha hb hP s
  show kForm κ (kChord κ a b s) = 1
  rw [kChord, kForm_smul, inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']

theorem kChord_zero {κ : ℝ} {a b : KAmb 2} (ha : a ∈ kModel κ 2) : kChord κ a b 0 = a := by
  have ha' : kForm κ a = 1 := ha
  simp [kChord, kSec, ha']

theorem kChord_one {κ : ℝ} {a b : KAmb 2} (hb : b ∈ kModel κ 2) : kChord κ a b 1 = b := by
  have hb' : kForm κ b = 1 := hb
  simp [kChord, kSec, hb']

/-- **The chords of `X_κ`, `κ < 0`, are time-like**: two ordered points of the chord between
`KLt κ`-related points are `KLt κ`-related (the Gram identity
`⟨v₁, v₂⟩² − F(v₁) F(v₂) = (⟨a, b⟩² − 1)(s₂ − s₁)²` on the secant, and `ω(v₁, v₂) = (s₂ − s₁) ω(a, b)`). -/
theorem klt_kChord {κ : ℝ} (hκ : κ < 0) {a b : KAmb 2} (ha : a ∈ kModel κ 2)
    (hb : b ∈ kModel κ 2) (hab : KLt κ a b) {s₁ s₂ : ℝ} (h12 : s₁ < s₂) :
    KLt κ (kChord κ a b s₁) (kChord κ a b s₂) := by
  obtain ⟨hP, hω⟩ := (klt_neg_iff hκ ha hb).1 hab
  have ha' : kForm κ a = 1 := ha
  have hb' : kForm κ b = 1 := hb
  have hN₁ := kForm_kSec_pos ha hb hP s₁
  have hN₂ := kForm_kSec_pos ha hb hP s₂
  refine (klt_neg_iff hκ (kChord_mem ha hb hP s₁) (kChord_mem ha hb hP s₂)).2 ⟨?_, ?_⟩
  · rw [kChord, kChord, kPolar_smul_smul, mul_pow, mul_pow, inv_pow, inv_pow,
      Real.sq_sqrt hN₁.le, Real.sq_sqrt hN₂.le]
    have hK : kPolar κ (kSec a b s₁) (kSec a b s₂) ^ 2 <
        kForm κ (kSec a b s₁) * kForm κ (kSec a b s₂) := by
      rw [kForm_kSec ha hb, kForm_kSec ha hb, kSec, kSec, kPolar_comb, ha', hb']
      have hd : 0 < (s₂ - s₁) ^ 2 := by have : 0 < s₂ - s₁ := by linarith
                                        positivity
      nlinarith
    rw [show (kForm κ (kSec a b s₁))⁻¹ * (kForm κ (kSec a b s₂))⁻¹ *
        kPolar κ (kSec a b s₁) (kSec a b s₂) ^ 2 = kPolar κ (kSec a b s₁) (kSec a b s₂) ^ 2 /
        (kForm κ (kSec a b s₁) * kForm κ (kSec a b s₂)) by field_simp]
    exact (div_lt_one (mul_pos hN₁ hN₂)).2 hK
  · have hl₁ : 0 < (√(kForm κ (kSec a b s₁)))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hN₁)
    have hl₂ : 0 < (√(kForm κ (kSec a b s₂)))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hN₂)
    have e : (kChord κ a b s₁).1 * (kChord κ a b s₂).2.1 - (kChord κ a b s₂).1 * (kChord κ a b s₁).2.1
        = (√(kForm κ (kSec a b s₁)))⁻¹ * (√(kForm κ (kSec a b s₂)))⁻¹ * ((s₂ - s₁) *
          (a.1 * b.2.1 - b.1 * a.2.1)) := by
      simp only [kChord, kSec, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul]
      ring
    rw [e]
    have : 0 < s₂ - s₁ := by linarith
    positivity

theorem kSec_self (p : KAmb 2) (s : ℝ) : kSec p p s = p := by
  simp only [kSec, ← add_smul, sub_add_cancel, one_smul]

theorem continuous_kForm (κ : ℝ) : Continuous fun v : KAmb 2 => kForm κ v := by
  unfold kForm
  exact (continuous_fst.pow 2).add (continuous_const.mul (Causal.Flat.continuous_minkQ.comp
    continuous_snd))

theorem continuousAt_kChord_diag {κ : ℝ} {p : KAmb 2} (hp : p ∈ kModel κ 2) (s : ℝ) :
    ContinuousAt (fun z : (KAmb 2 × KAmb 2) × ℝ => kChord κ z.1.1 z.1.2 z.2) ((p, p), s) := by
  have hv : Continuous fun z : (KAmb 2 × KAmb 2) × ℝ => kSec z.1.1 z.1.2 z.2 := by
    unfold kSec; fun_prop
  have hN : kForm κ (kSec p p s) = 1 := by rw [kSec_self]; exact hp
  refine ContinuousAt.smul ?_ hv.continuousAt
  refine ContinuousAt.inv₀ (Real.continuous_sqrt.continuousAt.comp
    ((continuous_kForm κ).comp hv).continuousAt) ?_
  simp [hN]

/-- **`X_κ` has chords for `κ < 0`** (AdS at `κ = −1`): the normalised secants `GX.kChord`,
small near the diagonal by compactness of `[0, 1]`. -/
theorem hasChords_neg {κ : ℝ} (hκ : κ < 0) : HasChords κ := by
  intro p r hr
  have hev : ∀ᶠ q : KAmb 2 × KAmb 2 in 𝓝 ((p : KAmb 2), (p : KAmb 2)),
      ∀ s ∈ Icc (0 : ℝ) 1, dist (kChord κ q.1 q.2 s) (p : KAmb 2) < r :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => by
      have h0 : kChord κ (p : KAmb 2) p s = p := by
        have hN : kForm κ (p : KAmb 2) = 1 := p.2
        simp [kChord, kSec_self, hN]
      have hb : Metric.ball (p : KAmb 2) r ∈ 𝓝 (kChord κ (((p : KAmb 2), (p : KAmb 2)), s).1.1
          (((p : KAmb 2), (p : KAmb 2)), s).1.2 (((p : KAmb 2), (p : KAmb 2)), s).2) := by
        rw [h0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
      exact (continuousAt_kChord_diag p.2 s).eventually hb
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ρ, hρ, fun a b ha hb hab => ?_⟩
  have hP := ((klt_neg_iff hκ a.2 b.2).1 hab).1
  have hcont : Continuous fun s => kChord κ (a : KAmb 2) b s := by
    have hv : Continuous fun s : ℝ => kSec (a : KAmb 2) b s := by unfold kSec; fun_prop
    exact (Continuous.inv₀ (Real.continuous_sqrt.comp ((continuous_kForm κ).comp hv)) fun s =>
      (Real.sqrt_pos.2 (kForm_kSec_pos a.2 b.2 hP s)).ne').smul hv
  refine ⟨fun s => ⟨kChord κ a b s, kChord_mem a.2 b.2 hP s⟩, hcont.subtype_mk _,
    Subtype.ext (kChord_zero a.2), Subtype.ext (kChord_one b.2), fun s hs => ?_,
    fun s₁ _ s₂ _ h12 => klt_kChord hκ a.2 b.2 hab h12⟩
  have hd : dist ((a : KAmb 2), (b : KAmb 2)) ((p : KAmb 2), (p : KAmb 2)) < ρ := by
    rw [Prod.dist_eq]; exact max_lt ha hb
  exact hball hd s hs

/-- **`X_κ` has chords for every `κ ≤ 0`.** -/
theorem hasChords_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) : HasChords κ := by
  rcases hκ.lt_or_eq with h | h
  · exact hasChords_neg h
  · exact h ▸ hasChords_zero

/-! ## 7. Openness at regular points; the causality of a regular κ-structure; the flat instance -/

namespace SingularChartStructure

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}

theorem notMem_sing_of_mem_source {e : OpenPartialHomeomorph M (kModel κ 2)} (he : e ∈ A.atlas)
    {x : M} (hx : x ∈ e.source) : x ∉ A.sing := by
  have : x ∈ A.singᶜ := A.support_eq ▸ mem_support.2 ⟨e, he, hx⟩
  exact this

/-- **A chord in a chart is a time-like curve**: a continuous path of `X_κ` whose ordered pairs
are `KLt κ`-related, joining `e a` to `e b` inside the image `e(e.source ∩ U)`, pulled back by the
chart `e`, is a future time-like curve of `A` inside `U`. -/
theorem curveJoin_chord {e : OpenPartialHomeomorph M (kModel κ 2)} (he : e ∈ A.atlas)
    {U : Set M} {a b : M} (ha : a ∈ e.source) (hb : b ∈ e.source) {c : ℝ → kModel κ 2}
    (hc : Continuous c) (hc0 : c 0 = e a) (hc1 : c 1 = e b)
    (hin : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ e '' (e.source ∩ U))
    (hrel : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, s₁ < s₂ → KLt κ (c s₁ : KAmb 2) (c s₂)) :
    CurveJoin (A.IsCurve (KLt κ)) U a b := by
  have htgt : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ e.target := fun s hs => by
    obtain ⟨u, hu, hue⟩ := hin s hs
    rw [← hue]; exact e.map_source hu.1
  set c' : ℝ → M := fun s => e.symm (c s)
  have hcsrc : ∀ s ∈ Icc (0 : ℝ) 1, c' s ∈ e.source := fun s hs => e.map_target (htgt s hs)
  have hce : ∀ s ∈ Icc (0 : ℝ) 1, e (c' s) = c s := fun s hs => e.right_inv (htgt s hs)
  refine ⟨c', ⟨e.continuousOn_symm.comp hc.continuousOn htgt,
    fun s _ _ => ⟨e, he, 1, one_pos, fun s₁ h₁ => ⟨hcsrc s₁ h₁.2, fun s₂ h₂ h12 => ?_⟩⟩,
    fun s hs hl => absurd hl.1 (notMem_sing_of_mem_source he (hcsrc s hs))⟩, fun s hs => ?_, ?_, ?_⟩
  · rw [hce s₁ h₁.2, hce s₂ h₂.2]; exact hrel s₁ h₁.2 s₂ h₂.2 h12
  · obtain ⟨u, hu, hue⟩ := hin s hs
    show e.symm (c s) ∈ U
    rw [← hue, e.left_inv hu.1]; exact hu.2
  · show e.symm (c 0) = a
    rw [hc0, e.left_inv ha]
  · show e.symm (c 1) = b
    rw [hc1, e.left_inv hb]

/-- **`I⁺_U(x)` is a neighbourhood of each of its regular points** (every `κ` with `HasChords κ`, every
singular structure): the last curve of the chain is cut before its end and continued by a chord in a chart. -/
theorem lt_right_mem_nhds (hκ : HasChords κ) {U : TopologicalSpace.Opens M} {x y : M}
    (hy : TransGen (CurveJoin (A.IsCurve (KLt κ)) U) x y) (hyr : y ∉ A.sing) :
    {y' | TransGen (CurveJoin (A.IsCurve (KLt κ)) U) x y'} ∈ 𝓝 y := by
  obtain ⟨w, hxw, hwy⟩ := TransGen.tail'_iff.1 hy
  obtain ⟨γ, hγ, hγU, hγ0, hγ1⟩ := hwy
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨e, he, ε, hε, hw⟩ := hγ.2.1 1 h1 (hγ1 ▸ hyr)
  have hysrc : y ∈ e.source := hγ1 ▸ (hw 1 ⟨⟨by linarith, by linarith⟩, h1⟩).1
  have hO := e.isOpen_image_source_inter U.isOpen
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hO (e y) ⟨y, ⟨hysrc, hγ1 ▸ hγU 1 h1⟩, rfl⟩
  obtain ⟨r, hr, hch⟩ := hκ (e y) r₀ hr₀
  have hcw : ContinuousWithinAt (fun s => e (γ s)) (Icc 0 1) 1 :=
    (e.continuousAt (hγ1 ▸ hysrc)).comp_continuousWithinAt (hγ.1 1 h1)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 hcw (r / 2) (by linarith)
  set t := max (1 - min ε δ / 2) (1 / 2) with ht
  have hm : 0 < min ε δ := lt_min hε hδ
  have ht1 : t < 1 := max_lt (by linarith) (by norm_num)
  have ht0 : 0 < t := lt_max_of_lt_right (by norm_num)
  have htε : 1 - t < min ε δ := by
    have := le_max_left (1 - min ε δ / 2) (1 / 2); linarith
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have htw : t ∈ parWin 1 ε := ⟨⟨by linarith [min_le_left ε δ], by linarith⟩, htI⟩
  have hzsrc : γ t ∈ e.source := (hw t htw).1
  have hzy : KLt κ (e (γ t) : KAmb 2) (e y) := by
    rw [← hγ1]
    exact (hw t htw).2 1 ⟨⟨by linarith, by linarith⟩, h1⟩ ht1
  have hdz : dist (e (γ t)) (e y) < r / 2 := by
    rw [← hγ1]
    refine hcont htI ?_
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_right ε δ]
  set z := γ t
  have hV : IsOpen (e.source ∩ e ⁻¹' ({q : kModel κ 2 | KLt κ (e z : KAmb 2) q} ∩
      Metric.ball (e y) (r / 2))) :=
    e.isOpen_inter_preimage (((isOpen_klt_right κ _).preimage continuous_subtype_val).inter
      Metric.isOpen_ball)
  refine Filter.mem_of_superset (hV.mem_nhds ⟨hysrc, hzy, Metric.mem_ball_self (by linarith)⟩) ?_
  rintro y' ⟨hy'src, hzy', hy'⟩
  have hwz : CurveJoin (A.IsCurve (KLt κ)) U w z := by
    refine ⟨fun s => γ (0 + (t - 0) * s), hγ.comp_affine le_rfl ht0 ht1.le, fun s hs => ?_,
      by simp [hγ0], by simp [z]⟩
    exact hγU _ (affine_mem_Icc le_rfl ht0 ht1.le hs)
  have hzy'' : CurveJoin (A.IsCurve (KLt κ)) U z y' := by
    rw [Metric.mem_ball] at hy'
    obtain ⟨c, hc, hc0, hc1, hcd, hcr⟩ := hch _ _ (by linarith) (by linarith) hzy'
    exact curveJoin_chord he hzsrc hy'src hc hc0 hc1 (fun s hs => hball (hcd s hs)) hcr
  exact TransGen.tail' (hxw.tail hwz) hzy''

/-- **`I⁻_U(x)` is a neighbourhood of each of its regular points** (every `κ` with `HasChords κ`). -/
theorem lt_left_mem_nhds (hκ : HasChords κ) {U : TopologicalSpace.Opens M} {x y : M}
    (hy : TransGen (CurveJoin (A.IsCurve (KLt κ)) U) y x) (hyr : y ∉ A.sing) :
    {y' | TransGen (CurveJoin (A.IsCurve (KLt κ)) U) y' x} ∈ 𝓝 y := by
  obtain ⟨w, hyw, hwx⟩ := TransGen.head'_iff.1 hy
  obtain ⟨γ, hγ, hγU, hγ0, hγ1⟩ := hyw
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨e, he, ε, hε, hw⟩ := hγ.2.1 0 h0 (hγ0 ▸ hyr)
  have hysrc : y ∈ e.source := hγ0 ▸ (hw 0 ⟨⟨by linarith, by linarith⟩, h0⟩).1
  have hO := e.isOpen_image_source_inter U.isOpen
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hO (e y) ⟨y, ⟨hysrc, hγ0 ▸ hγU 0 h0⟩, rfl⟩
  obtain ⟨r, hr, hch⟩ := hκ (e y) r₀ hr₀
  have hcw : ContinuousWithinAt (fun s => e (γ s)) (Icc 0 1) 0 :=
    (e.continuousAt (hγ0 ▸ hysrc)).comp_continuousWithinAt (hγ.1 0 h0)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 hcw (r / 2) (by linarith)
  set t := min (min ε δ / 2) (1 / 2) with ht
  have hm : 0 < min ε δ := lt_min hε hδ
  have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have htε : t < min ε δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have htw : t ∈ parWin 0 ε := ⟨⟨by linarith, by linarith [min_le_left ε δ]⟩, htI⟩
  have hzsrc : γ t ∈ e.source := (hw t htw).1
  have hyz : KLt κ (e y : KAmb 2) (e (γ t)) := by
    rw [← hγ0]
    exact (hw 0 ⟨⟨by linarith, by linarith⟩, h0⟩).2 t htw ht0
  have hdz : dist (e (γ t)) (e y) < r / 2 := by
    rw [← hγ0]
    refine hcont htI ?_
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_right ε δ]
  set z := γ t
  have hV : IsOpen (e.source ∩ e ⁻¹' ({q : kModel κ 2 | KLt κ (q : KAmb 2) (e z)} ∩
      Metric.ball (e y) (r / 2))) :=
    e.isOpen_inter_preimage (((isOpen_klt_left κ _).preimage continuous_subtype_val).inter
      Metric.isOpen_ball)
  refine Filter.mem_of_superset (hV.mem_nhds ⟨hysrc, hyz, Metric.mem_ball_self (by linarith)⟩) ?_
  rintro y' ⟨hy'src, hy'z, hy'⟩
  have hzw : CurveJoin (A.IsCurve (KLt κ)) U z w := by
    refine ⟨fun s => γ (t + (1 - t) * s), hγ.comp_affine ht0.le ht1 le_rfl, fun s hs => ?_,
      by simp [z], by simp [hγ1]⟩
    exact hγU _ (affine_mem_Icc ht0.le ht1 le_rfl hs)
  have hy'z' : CurveJoin (A.IsCurve (KLt κ)) U y' z := by
    rw [Metric.mem_ball] at hy'
    obtain ⟨c, hc, hc0, hc1, hcd, hcr⟩ := hch _ _ (by linarith) (by linarith) hy'z
    exact curveJoin_chord he hy'src hzsrc hc hc0 hc1 (fun s hs => hball (hcd s hs)) hcr
  exact TransGen.head' hy'z' (ReflTransGen.head hzw hwx)

variable (A)

/-- **The causality of a regular κ-spacetime** (empty singular set, `X_κ` with chords: every
`κ ≤ 0`): the precausality of `A` with open chronological futures and pasts, a lean-causal
`Causal.Causality`. -/
def regularCausality (hκ : HasChords κ) (hA : A.sing = ∅) : Causal.Causality M :=
  curveCausality (A.IsCurve (KLe κ)) (A.IsCurve (KLt κ)) A.isCurve_const
    (fun _ hγ => hγ.mono fun _ _ => KLt.kle)
    (fun _ _ => isOpen_iff_mem_nhds.2 fun _ hy => lt_right_mem_nhds hκ hy (hA ▸ notMem_empty _))
    (fun _ _ => isOpen_iff_mem_nhds.2 fun _ hy => lt_left_mem_nhds hκ hy (hA ▸ notMem_empty _))
    A.precausality_glues

theorem regularCausality_toPrecausality (hκ : HasChords κ) (hA : A.sing = ∅) :
    (A.regularCausality hκ hA).toPrecausality = A.precausality := rfl

end SingularChartStructure

/-- **The flat causality of `X_0`**: the precausality of `GX.flatStructure`, a lean-causal
`Causal.Causality`. -/
def flatCausality : Causal.Causality (kModel 0 2) :=
  flatStructure.regularCausality hasChords_zero rfl

theorem flatCausality_toPrecausality :
    flatCausality.toPrecausality = flatStructure.precausality := rfl

theorem flatStructure_not_isSingLinePoint (x : kModel 0 2) : ¬ flatStructure.IsSingLinePoint x :=
  fun h => notMem_empty x h.1

/-- **In the flat instance the chains are single curves**: `x ≤_U y` iff one future causal curve
of `X_0` inside `U` joins `x` to `y` (the printed relation), by concatenation. -/
theorem flatCausality_le_iff {U : TopologicalSpace.Opens (kModel 0 2)} {x y : kModel 0 2} :
    flatCausality.le U x y ↔ y ∈ flatStructure.FutIn (KLe 0) U x :=
  SingularChartStructure.transGen_curveJoin_iff (isKInvariant_kle 0) isLocTrans_kle_zero
    flatStructure_not_isSingLinePoint

/-- **`x ≪_U y` iff one future time-like curve inside `U` joins them**, in the flat instance. -/
theorem flatCausality_lt_iff {U : TopologicalSpace.Opens (kModel 0 2)} {x y : kModel 0 2} :
    flatCausality.lt U x y ↔ y ∈ flatStructure.FutIn (KLt 0) U x :=
  SingularChartStructure.transGen_curveJoin_iff (isKInvariant_klt 0) isLocTrans_klt_zero
    flatStructure_not_isSingLinePoint

/-- **FutPast's causal curves of `X_0` are ETT causal curves** of the flat causality. -/
theorem flat_causalCurveOn {γ : ℝ → kModel 0 2} (h : flatStructure.IsCurve (KLe 0) γ)
    {W : TopologicalSpace.Opens (kModel 0 2)} (hW : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ W) :
    flatCausality.CausalCurveOn W γ 0 1 :=
  h.curveOn_le hW

/-- **FutPast's time-like curves of `X_0` are ETT chronal curves** of the flat causality. -/
theorem flat_chronalCurveOn {γ : ℝ → kModel 0 2} (h : flatStructure.IsCurve (KLt 0) γ)
    {W : TopologicalSpace.Opens (kModel 0 2)} (hW : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ W) :
    flatCausality.ChronalCurveOn W γ 0 1 :=
  h.curveOn_lt hW

/-- **The instance is non-trivial**: `(1, 0) ≪ (1, e_t)` in the flat causality, along the
time-like segment `GX.flatSeg`. -/
theorem flatCausality_lt_flatPt :
    flatCausality.lt ⊤ (flatPt 0) (flatPt (1, 0)) := by
  refine TransGen.single ⟨flatSeg 0 (1, 0), isCurve_flatSeg ?_, fun _ _ => trivial, ?_, ?_⟩
  · refine ⟨by simp, ?_⟩
    simp [Causal.Flat.minkQ]
  · simp [flatSeg]
  · simp [flatSeg]

end Flat

/-! ## 8. A singular instance: a time-like singular line of `e(𝔢(L))`, `κ = −1` -/

section SingularInstance

/-- **The precausality of a local model with a time-like singular line relates two of its singular
points** (`κ = −1`): from Achronal's `exists_timelike_not_achronal`, a time-like curve of the
structure `e(𝔢(L))` with both ends on the singular line gives `x ≪ y`. -/
theorem exists_timelike_line_lt :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (a : ℝ),
      C.HasType (.timelike true a) ∧ ∃ x y : Susp (BiSusp L),
        x ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧ y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
        (Δ.liftedSusp.kSuspStructure (-1)).precausality.lt ⊤ x y := by
  obtain ⟨L, tL, C, Δ, a, ht, x, y, hx, hy, -, hA⟩ := exists_timelike_not_achronal
  refine ⟨L, tL, C, Δ, a, ht, ?_⟩
  by_contra hno
  refine hA fun γ hγ _ h0 h1 _ => hno ⟨γ 0, γ 1, ?_, ?_, TransGen.single ⟨γ, hγ, fun _ _ => trivial,
    rfl, rfl⟩⟩
  · rcases h0 with h | h <;> rw [h] <;> assumption
  · rcases h1 with h | h <;> rw [h] <;> assumption

/-- **Every singular point lies on a time-like singular line** (the open-subset reading of the
local models, `GX.SingularChartStructure.IsSingLinePointOpen`, with a time-like link: `Q(p) < 0`).
The hypothesis under which T-bbs-s6-precausality asks for a `Causal.Causality`. -/
def SingularChartStructure.HasTimelikeLines {κ : ℝ} {M : Type*} [TopologicalSpace M]
    (A : SingularKStructure κ M) : Prop :=
  ∀ x ∈ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
    (φ : OpenPartialHomeomorph M (Susp (BiSusp L))), x ∈ φ.source ∧
      A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0

/-- **Instance of `HasTimelikeLines` with singular points** (`κ = −1`): the local model `e(𝔢(L))`
of a time-like singular line, through the identity. -/
theorem exists_hasTimelikeLines :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines ∧
        (Δ.liftedSusp.kSuspStructure (-1)).sing.Nonempty := by
  obtain ⟨L, tL, C, Δ, -, -, hp, -⟩ := exists_timelike_line_futpast
  refine ⟨L, tL, C, Δ, fun x _ => ⟨L, tL, C, Δ, OpenPartialHomeomorph.refl _, trivial,
    SingularChartStructure.isIso_refl _, hp⟩, ?_⟩
  haveI := C.nonempty
  exact ⟨Susp.mk (BiSusp.north L, 0), Δ.mem_sing_of_mem_O rfl⟩

/-- A regular structure has time-like lines, vacuously (`GX.flatStructure`). -/
theorem flatStructure_hasTimelikeLines : flatStructure.HasTimelikeLines :=
  fun _ h => absurd h (notMem_empty _)

end SingularInstance

end GX
