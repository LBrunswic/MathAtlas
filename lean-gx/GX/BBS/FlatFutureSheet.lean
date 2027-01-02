import GX.BBS.SheetType
import GX.BBS.VertexOwnFutures

/-!
# The local future of a point of a sheet, in flat spacetimes of every dimension

Target `T-gx-flat-futures` (`roadmap/roadmap.toml`; research target, kind `research`, no ledger label), part (1): Theorem « The local future » of Chapter 4 of
`lectures/particles`, `κ = 0`, dimension `n + 1`, `n = 2 + m`. 0 `sorry`, standard axioms only. No row of a paper is claimed. For `κ = −1` and `n = 2` see
`GX.SingularChartStructure.futIn_ball_eq_all`, `chron_count_ball` and `IsSingLinePointVia.exists_closedCurve_of_misner`.

`M` is a space with a singular flat structure `S`, `x` a singular point on a sheet, `φ` a model at `x`, with values in `ℂ × P` (`GX.Leaf.SheetDev.model`), and `z₀ ∈ P` the
image of `x`.

## Main declarations (namespace `GX.Leaf`)

* `SheetDev.Val Δ q v`: `v` is a developed value of the point `q` of the model: `z` at `(0, z)`, `z + r u(θ)` at `(r e^{2iπθ}, z)`, `θ` any argument.
* **`IsFlatCurve S R γ`**: the curves of `S` for a relation `R` on differences of values. At a regular point, all the pairs near the parameter are read in a chart; at a
  point of a sheet, the pairs with one end on the sheet are read in some model. `FutIn S R U x`, `PastIn S R U x`: the end points, and the origins, of the
  curves of `U` from `x`, or to `x`. For `R = IsFutureTimelike` these are `I⁺_U(x)` and `I⁻_U(x)`; `IsFutureCone R` is what is used of `R`.
* `exists_isom_val`: two models at one point of a sheet read the same values up to one isometry, so « some model » is « every model ».
* **`futIn_eq`**, `pastIn_eq'`: in `U = φ⁻¹(W)`, `W` star-shaped at `(0, z₀)`, the `R`-curves from `x` end exactly at the points whose values `v` satisfy `R (v − z₀)`.
  For time-like and for causal curves.
* **`local_future`**: for `W = {|w| < ε} × V`, `V` open and convex: the two sets, and their numbers of components, `t.futureCount` and `t.pastCount`, `t` the type of the
  circle. `HasSheetType.exists_nhds_count`: the same for a point of type `c ∋ t`, in arbitrarily small neighbourhoods. `futureCount_table`: the numbers.
* **`HasSheetType.exists_closed_of_misner`**: at a point of a sheet of Misner type, each neighbourhood contains a closed future time-like curve, made of regular points.
* `components_equiv_of_open`: two spaces over the same set, with fibres in one component, have the same components. `components_futSet`: so the local future
  has the components of `ℍ^±(𝔢(L))`, which are known (`GammaLinkCircle.DevData.hypPart_count`). `isConnected_futSet`: time-like sheets.
* Instances in every dimension: `string_local_future`, `exists_misner_sheet`.

## Hypothesis checklist

| target | here |
|---|---|
| `x` a point of a particle | ✓ `x` singular, with a model which sends it to the sheet |
| future curves | ✓ the definition of the chapter, `[0, 1]`, continuous; each singular point of the curve must be on a sheet |
| `U` sent onto `{r < ε} × V`, `V` a ball | ⚠ weakened: for the sets, `V` such that the segments from `z₀` are in it; for the numbers, `V` open and convex |
| « `I⁺_U(x)` is the set of the points whose developed value is in the future of `z₀` » | ✓ for every value, or for one: `SheetDev.Val.rel_iff` |
| « the numbers of components are given by the type » | ✓ massive, `m` turns, beginnings, ends, Misner; trivial holonomy included |
| « every neighbourhood of `x` contains a closed future curve », Misner | ✓ |
| `n ≥ 2` | ✓ `n = 2 + m` |

## SCOPE (disclosed)

* **(a)** A curve which meets a singular point that is on no sheet, a collision for instance, is not an `IsFlatCurve`.
* **(b)** For `n = 2`, that these curves are those of record of `GX.BBS.FutPast` at `κ = 0` (`SingularChartStructure.IsCurve`) is not stated.
* **(c)** `κ ≠ 0` in dimension more than `2 + 1` is not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology

namespace GX.Leaf

/-- `ℝ^{1,d}`. -/
local notation "𝕄" => Causal.Minkowski

/-- `Isom₀(ℝ^{1,d})`. -/
local notation "𝐈" => Causal.Flat.isom

/-- The form of `ℝ^{1,d}`. -/
local notation "𝐐" => Causal.Flat.minkQ

/-- Its polar form. -/
local notation "𝐁" => Causal.Flat.minkB

open Causal.Flat (lorentz linearPart)
open Module

attribute [local instance] locallyConnected_mink locallyConnected_sheet locallyConnected_model

/-! ## 1. Future cones -/

section Cone

variable {d : ℕ}

/-- The relations between the developed values of two points of a curve, as conditions on their difference: « future and time-like », « zero or future », and
their opposites. What is used: they are kept by sums, by positive multiples, and by `SO₀(1, d)`. -/
structure IsFutureCone (R : 𝕄 d → Prop) : Prop where
  add : ∀ {v w}, R v → R w → R (v + w)
  smul : ∀ {c : ℝ} {v}, 0 < c → R v → R (c • v)
  map : ∀ (A : lorentz d) {v}, R v → R (A.1 v)

theorem isFutureCone_timelike : IsFutureCone (Causal.Flat.IsFutureTimelike (d := d)) where
  add h h' := Causal.Flat.isFutureTimelike_add h h'.isFutureCausal
  smul {c v} hc h := ⟨mul_pos hc h.1, by rw [Causal.Flat.minkQ_smul]; exact mul_neg_of_pos_of_neg (pow_pos hc 2) h.2⟩
  map A _ h := Causal.Flat.lorentz.isFutureTimelike_apply A.2 h

theorem isFutureCone_causal : IsFutureCone (Causal.Flat.IsFutureCausal (d := d)) where
  add h h' := Causal.Flat.isFutureCausal_add h h'
  smul hc h := Causal.Flat.isFutureCausal_smul hc.le h
  map A _ h := Causal.Flat.lorentz.isFutureCausal_apply A.2 h

variable {R : 𝕄 d → Prop}

theorem IsFutureCone.neg (hR : IsFutureCone R) : IsFutureCone fun v => R (-v) where
  add h h' := by rw [neg_add]; exact hR.add h h'
  smul hc h := by rw [← smul_neg]; exact hR.smul hc h
  map A _ h := by rw [← map_neg]; exact hR.map A h

theorem IsFutureCone.map_iff (hR : IsFutureCone R) (A : lorentz d) {v : 𝕄 d} : R (A.1 v) ↔ R v := by
  refine ⟨fun h => ?_, hR.map A⟩
  have := hR.map A⁻¹ h
  rwa [show (A⁻¹).1 (A.1 v) = v from A.1.symm_apply_apply v] at this

theorem isom_smul_sub (g : 𝐈 d) (v w : 𝕄 d) : g • v - g • w = (linearPart g).1 (v - w) := by
  have := isom_smul_eq g w (v - w)
  rw [add_sub_cancel] at this
  rw [this, add_sub_cancel_left]

theorem IsFutureCone.isom_iff (hR : IsFutureCone R) (g : 𝐈 d) {v w : 𝕄 d} : R (g • v - g • w) ↔ R (v - w) := by
  rw [isom_smul_sub]; exact hR.map_iff _

end Cone

/-! ## 2. The developed values of a point of a model -/

section Val

variable {d : ℕ} {P : Submodule ℝ (𝕄 d)} {L : Type*} [TopologicalSpace L] [ChartedSpace (Dir P) L] (Δ : SheetDev P L)

/-- **The developed values of a point of `ℂ × P`**: `z` at the point `(0, z)` of the sheet, `z + r u(θ)` at `(r e^{2iπθ}, z)`, `θ` any argument. -/
def SheetDev.Val (q : ℂ × P) (v : 𝕄 d) : Prop :=
  (q.1 = 0 ∧ v = q.2) ∨ ∃ y : Ioi (0 : ℝ) × ℝ × P, cylProj P y = q ∧ v = leafDev P Δ.u y

variable {Δ}

theorem SheetDev.val_iff_of_eq_zero {q : ℂ × P} (hq : q.1 = 0) {v : 𝕄 d} : Δ.Val q v ↔ v = q.2 :=
  ⟨fun h => h.elim (fun h => h.2) fun ⟨y, hy, _⟩ => absurd (by rw [hy]; exact hq) (cylProj_fst_ne_zero y), fun h => Or.inl ⟨hq, h⟩⟩

theorem SheetDev.val_cylProj (y : Ioi (0 : ℝ) × ℝ × P) : Δ.Val (cylProj P y) (leafDev P Δ.u y) := Or.inr ⟨y, rfl, rfl⟩

theorem SheetDev.exists_val (q : ℂ × P) : ∃ v, Δ.Val q v := by
  by_cases h : q.1 = 0
  · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
  · obtain ⟨y, rfl⟩ := exists_cylProj_eq h
    exact ⟨_, Δ.val_cylProj y⟩

theorem SheetDev.leafDev_shift (n : ℤ) (y : Ioi (0 : ℝ) × ℝ × P) :
    leafDev P Δ.u (cylShift P n y) = (Δ.A ^ n).1.1 (leafDev P Δ.u y) := by
  simp only [leafDev, cylShift]
  rw [Δ.u_add_int, map_add, map_smul, (Δ.A ^ n).2 _ y.2.2.2]

/-- Two values of a point differ by an element of `Γ_P`. -/
theorem SheetDev.Val.unique {q : ℂ × P} {v v' : 𝕄 d} (h : Δ.Val q v) (h' : Δ.Val q v') : ∃ A : fixer P, v' = A.1.1 v := by
  by_cases h0 : q.1 = 0
  · rw [SheetDev.val_iff_of_eq_zero h0] at h h'
    exact ⟨1, h'.trans h.symm⟩
  · obtain ⟨y, hy, rfl⟩ := h.resolve_left fun h => h0 h.1
    obtain ⟨y', hy', rfl⟩ := h'.resolve_left fun h => h0 h.1
    obtain ⟨n, rfl⟩ := cylProj_eq_iff.1 (hy.trans hy'.symm)
    exact ⟨_, Δ.leafDev_shift n y⟩

/-- **The position with respect to a point of the sheet does not depend on the value.** -/
theorem SheetDev.Val.rel_iff {R : 𝕄 d → Prop} (hR : IsFutureCone R) {q : ℂ × P} {v v' : 𝕄 d} (h : Δ.Val q v) (h' : Δ.Val q v') (z : P) :
    R (v' - z) ↔ R (v - z) := by
  obtain ⟨A, rfl⟩ := h.unique h'
  have e : A.1.1 v - (z : 𝕄 d) = A.1.1 (v - z) := by rw [map_sub, A.2 _ z.2]
  rw [e]; exact hR.map_iff A.1

end Val

/-! ## 3. Future curves of a singular flat manifold -/

section Curve

variable {m : ℕ} {M : Type*} [TopologicalSpace M] (S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) M)

/-- **The clause at a regular point**: near `s`, in a chart, the difference of the values at `s₁ < s₂` is in `R`. -/
def RegClause (R : 𝕄 (2 + m) → Prop) (γ : ℝ → M) (s : ℝ) : Prop :=
  ∃ ψ ∈ S.aeAtlas, ∃ δ > 0, ∀ s₁ ∈ parWin s δ, γ s₁ ∈ ψ.source ∧ ∀ s₂ ∈ parWin s δ, s₁ < s₂ → R (ψ (γ s₂) - ψ (γ s₁))

/-- **The clause at a point of a sheet**: near `s`, in some model, the difference of the developed values at `s₁ < s₂` is in `R` when one of the two points
is on the sheet. -/
def SheetClause (R : 𝕄 (2 + m) → Prop) (γ : ℝ → M) (s : ℝ) : Prop :=
  ∃ (P : Submodule ℝ (𝕄 (2 + m))) (_ : finrank ℝ P = m + 1) (L : Type) (_ : TopologicalSpace L) (_ : ChartedSpace (Dir P) L)
    (_ : HasGroupoid L (gxGroupoid (fixer P) (Dir P))) (_ : IsCircle L) (Δ : SheetDev P L) (φ : OpenPartialHomeomorph M (ℂ × P)),
    (φ (γ s)).1 = 0 ∧ S.toChartStructure.IsIso Δ.model.toChartStructure φ ∧ ∃ δ > 0, (∀ s₁ ∈ parWin s δ, γ s₁ ∈ φ.source) ∧
      ∀ s₁ ∈ parWin s δ, ∀ s₂ ∈ parWin s δ, s₁ < s₂ → (γ s₁ ∈ S.toChartStructure.sing ∨ γ s₂ ∈ S.toChartStructure.sing) →
        ∀ v₁ v₂, Δ.Val (φ (γ s₁)) v₁ → Δ.Val (φ (γ s₂)) v₂ → R (v₂ - v₁)

/-- **The `R`-curves of a flat spacetime with particles**, parametrised by `[0, 1]`: continuous, with the first clause at the regular points and the second one
at the singular ones, which are so on a sheet. For `R` « future and time-like » these are the future curves, for `R` « zero or future » the causal ones. -/
def IsFlatCurve (R : 𝕄 (2 + m) → Prop) (γ : ℝ → M) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
    (γ s ∉ S.toChartStructure.sing → RegClause S R γ s) ∧ (γ s ∈ S.toChartStructure.sing → SheetClause S R γ s)

/-- The end points of the `R`-curves of `U` which start at `x`. For `R` « future and time-like » this is `I⁺_U(x)`. -/
def FutIn (R : 𝕄 (2 + m) → Prop) (U : Set M) (x : M) : Set M :=
  {y | ∃ γ : ℝ → M, IsFlatCurve S R γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) ∧ γ 0 = x ∧ γ 1 = y}

/-- The origins of the `R`-curves of `U` which end at `x`. For `R` « future and time-like » this is `I⁻_U(x)`. -/
def PastIn (R : 𝕄 (2 + m) → Prop) (U : Set M) (x : M) : Set M :=
  {y | ∃ γ : ℝ → M, IsFlatCurve S R γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) ∧ γ 0 = y ∧ γ 1 = x}

variable {S}

theorem parWin_rev {s δ u : ℝ} (hu : u ∈ parWin s δ) : 1 - u ∈ parWin (1 - s) δ :=
  ⟨⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩, by linarith [hu.2.2], by linarith [hu.2.1]⟩

/-- The reversed curve. -/
theorem IsFlatCurve.rev {R : 𝕄 (2 + m) → Prop} {γ : ℝ → M} (h : IsFlatCurve S R γ) : IsFlatCurve S (fun v => R (-v)) fun s => γ (1 - s) := by
  have hI : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 1 - s ∈ Icc (0 : ℝ) 1 := fun hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hW : ∀ {s δ u : ℝ}, u ∈ parWin s δ → 1 - u ∈ parWin (1 - s) δ := fun hu => parWin_rev hu
  refine ⟨h.1.comp (by fun_prop) fun s hs => hI hs, fun s hs => ⟨fun hn => ?_, fun hn => ?_⟩⟩
  · obtain ⟨ψ, hψ, δ, hδ, hw⟩ := (h.2 _ (hI hs)).1 hn
    refine ⟨ψ, hψ, δ, hδ, fun u hu => ⟨(hw _ (hW hu)).1, fun v hv huv => ?_⟩⟩
    show R (-(_ - _))
    rw [neg_sub]
    exact (hw _ (hW hv)).2 _ (hW hu) (by linarith)
  · obtain ⟨P, hP, L, i₁, i₂, i₃, hL, Δ, φ, h0, hφ, δ, hδ, hsrc, hw⟩ := (h.2 _ (hI hs)).2 hn
    refine ⟨P, hP, L, i₁, i₂, i₃, hL, Δ, φ, h0, hφ, δ, hδ, fun u hu => hsrc _ (hW hu), fun u hu v hv huv hor v₁ v₂ h₁ h₂ => ?_⟩
    show R (-(_ - _))
    rw [neg_sub]
    exact hw _ (hW hv) _ (hW hu) (by linarith) hor.symm v₂ v₁ h₂ h₁

/-- **The past is the future for the opposite relation.** -/
theorem pastIn_eq (R : 𝕄 (2 + m) → Prop) (U : Set M) (x : M) : PastIn S R U x = FutIn S (fun v => R (-v)) U x := by
  have hI : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 1 - s ∈ Icc (0 : ℝ) 1 := fun hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  ext y
  constructor
  · rintro ⟨γ, h, hU, h0, h1⟩
    exact ⟨_, h.rev, fun s hs => hU _ (hI hs), by simpa using h1, by simpa using h0⟩
  · rintro ⟨γ, h, hU, h0, h1⟩
    exact ⟨_, by simpa using h.rev, fun s hs => hU _ (hI hs), by simpa using h1, by simpa using h0⟩

end Curve

/-! ## 4. The reading does not depend on the model -/

section Germ

variable {m : ℕ} {P P' : Submodule ℝ (𝕄 (2 + m))} {L L' : Type*} [TopologicalSpace L] [TopologicalSpace L'] [ChartedSpace (Dir P) L]
  [ChartedSpace (Dir P') L']

/-- **Two models at the same point of a sheet read the same values, up to one isometry.** -/
theorem exists_isom_val (hP' : finrank ℝ P' = m + 1) (Δ : SheetDev P L) (Δ' : SheetDev P' L') {ψ : OpenPartialHomeomorph (ℂ × P) (ℂ × P')}
    {x : ℂ × P} (hx : x ∈ ψ.source) (hx0 : x.1 = 0) (hax : ∀ q ∈ ψ.source, (ψ q).1 = 0 ↔ q.1 = 0)
    (hψ : Δ.model.toChartStructure.IsIso Δ'.model.toChartStructure ψ) :
    ∃ g : 𝐈 (2 + m), ∀ᶠ q in 𝓝 x, ∀ v, Δ.Val q v → Δ'.Val (ψ q) (g • v) := by
  obtain ⟨z₁, v₀⟩ := x
  have hz : z₁ = 0 := hx0
  subst hz
  obtain ⟨ε, ρ, hε, hρ, Θ, n, g, hbox, hΘc, hΘ, hn, -, hg, hcomm⟩ := exists_isom_of_germ Δ Δ' hx hax fun e he e' he' x hxs hxe hxe' =>
    hψ.2 x hxs (fun h => SingularChartStructure.notMem_sing_of_mem_atlas (A := Δ.model.toChartStructure)
      (Δ.cylCharts_subset he) hxe h) e (Δ.cylCharts_subset he) hxe e' (Δ'.cylCharts_subset he') hxe'
  have hgP : ∀ z ∈ Metric.ball v₀ ρ, g • (z : 𝕄 (2 + m)) ∈ P' := fun z hz =>
    isom_smul_mem_of_germ hP' Δ Δ' hax hε hbox hΘ hn hg hcomm hz
  refine ⟨g, ?_⟩
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hε) (Metric.ball_mem_nhds v₀ hρ)] with q hq v hv
  rcases hv with ⟨h0, rfl⟩ | ⟨y, rfl, rfl⟩
  · -- a point of the sheet: the limit along one page
    obtain ⟨c, z⟩ := q
    have hc0 : c = 0 := h0
    subst hc0
    have hz : z ∈ Metric.ball v₀ ρ := hq.2
    have hψ0 : (ψ ((0 : ℂ), z)).1 = 0 := (hax _ (hbox hq)).2 rfl
    refine (SheetDev.val_iff_of_eq_zero hψ0).2 ?_
    let y : Ioo (0 : ℝ) ε → Box ε v₀ ρ := fun r => (r, 0, ⟨z, hz⟩)
    have hyc : Continuous y := by fun_prop
    have hdir : ∀ r, Points (Δ'.δ (Θ (y r)).2.1) ((linearPart g).1 (Δ.u 0)) := fun r => by
      have h1 : leafDev P' Δ'.u (Θ (y r)) = g • (z : 𝕄 (2 + m)) + (r : ℝ) • (linearPart g).1 (Δ.u 0) := by
        rw [hg, ← map_smul, ← isom_smul_eq]; rfl
      have h3 := congrArg (fun v => (Submodule.Quotient.mk v : 𝕄 (2 + m) ⧸ P')) h1
      simp only [leafDev, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul] at h3
      rw [(Submodule.Quotient.mk_eq_zero P').2 (Θ (y r)).2.2.2, (Submodule.Quotient.mk_eq_zero P').2 (hgP z hz), zero_add, zero_add] at h3
      refine (Δ'.points _).of_eq (c := (r : ℝ)⁻¹ * ((Θ (y r)).1 : ℝ)) (mul_pos (inv_pos.2 r.2.1) (Θ (y r)).1.2) ?_
      rw [mul_smul, h3, inv_smul_smul₀ r.2.1.ne']
    haveI : PreconnectedSpace (Ioo (0 : ℝ) ε) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
    have hconst : ∀ r r', (Θ (y r)).2.1 = (Θ (y r')).2.1 := (T2Space.isSeparatedMap Δ'.δ).const_of_comp
      Δ'.isLocalHomeomorph_δ.isLocallyInjective (continuous_fst.comp (continuous_snd.comp (hΘc.comp hyc)))
      fun r r' => (hdir r).unique (hdir r')
    let r : ℕ → Ioo (0 : ℝ) ε := fun k => ⟨ε / (k + 2), by positivity, div_lt_self hε (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])⟩
    have hr : Tendsto (fun k => (r k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hycl : Tendsto (fun k => cylProj P (y (r k)).incl) atTop (𝓝 ((0 : ℂ), z)) := by
      refine Tendsto.prodMk_nhds (tendsto_zero_iff_norm_tendsto_zero.2 (hr.congr fun k => ?_)) tendsto_const_nhds
      exact (norm_cylProj_fst (y (r k)).incl).symm
    have hlim := (ψ.continuousAt (hbox hq)).tendsto.comp hycl
    have hr' : Tendsto (fun k => ((Θ (y (r k))).1 : ℝ)) atTop (𝓝 0) := by
      have h1 := (continuous_norm.comp continuous_fst).continuousAt.tendsto.comp hlim
      have h2 : ‖(ψ ((0 : ℂ), z)).1‖ = 0 := by rw [hψ0, norm_zero]
      simp only [Function.comp_def] at h1
      rw [h2] at h1
      refine h1.congr fun k => ?_
      rw [← hΘ, norm_cylProj_fst]
    have hv' : Tendsto (fun k => ((Θ (y (r k))).2.2 : 𝕄 (2 + m))) atTop (𝓝 ((ψ ((0 : ℂ), z)).2 : 𝕄 (2 + m))) := by
      refine ((continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hlim).congr fun k => ?_
      show ((ψ (cylProj P (y (r k)).incl)).2 : 𝕄 (2 + m)) = _
      rw [← hΘ]; rfl
    have hL : Tendsto (fun k => leafDev P' Δ'.u (Θ (y (r k)))) atTop (𝓝 ((ψ ((0 : ℂ), z)).2 : 𝕄 (2 + m))) := by
      have h1 := hv'.add (hr'.smul_const (Δ'.u (Θ (y (r 0))).2.1))
      rw [zero_smul, add_zero] at h1
      refine h1.congr fun k => ?_
      rw [hconst (r 0) (r k)]; rfl
    have hRl : Tendsto (fun k => leafDev P' Δ'.u (Θ (y (r k)))) atTop (𝓝 (g • (z : 𝕄 (2 + m)))) := by
      have h1 := (hr.smul_const (Δ.u 0)).const_add (z : 𝕄 (2 + m))
      rw [zero_smul, add_zero] at h1
      refine ((continuous_const_smul g).continuousAt.tendsto.comp h1).congr fun k => ?_
      rw [hg]; rfl
    exact tendsto_nhds_unique hRl hL
  · have h1 : (y.1 : ℝ) < ε := by have := hq.1; rwa [mem_ball_zero_iff, norm_cylProj_fst] at this
    let y' : Box ε v₀ ρ := (⟨y.1, y.1.2, h1⟩, y.2.1, ⟨y.2.2, hq.2⟩)
    refine Or.inr ⟨Θ y', hΘ y', ?_⟩
    rw [hg]; rfl

end Germ

/-! ## 5. The future and the past of a point of a sheet -/

section Local

variable {m : ℕ} {M : Type*} [TopologicalSpace M] {S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) M} {P : Submodule ℝ (𝕄 (2 + m))}
  {L : Type*} [TopologicalSpace L] [ChartedSpace (Dir P) L] {Δ : SheetDev P L} {φ : OpenPartialHomeomorph M (ℂ × P)}
  {R : 𝕄 (2 + m) → Prop}

/-- In a model which contains a singular point on its sheet, the singular points are those of the sheet. -/
theorem sing_iff_of_isIso (hφ : S.toChartStructure.IsIso Δ.model.toChartStructure φ) {x : M} (hx : x ∈ φ.source) (h0 : (φ x).1 = 0)
    (hs : x ∈ S.toChartStructure.sing) : ∀ y ∈ φ.source, (φ y).1 = 0 ↔ y ∈ S.toChartStructure.sing := fun y hy => by
  have h1 : Δ.model.toChartStructure.sing = {q | q.1 = 0} := Δ.sing_eq (v := (φ x).2) (by
    have h2 : φ x = (0, (φ x).2) := Prod.ext h0 rfl
    have h3 : φ x ∈ Δ.model.toChartStructure.sing := (hφ.1 x hx).2 hs
    rw [h2] at h3; exact h3)
  have h4 := hφ.1 y hy
  rw [h1] at h4
  exact h4

/-- **The reading at one parameter**: near `s`, developed values of the curve in the model such that the differences with the one at `s` are in `R` or
in its opposite, according to the order. -/
theorem exists_reading_at (hP : finrank ℝ P = m + 1) (hR : IsFutureCone R) (hφ : S.toChartStructure.IsIso Δ.model.toChartStructure φ)
    (hax : ∀ y ∈ φ.source, (φ y).1 = 0 ↔ y ∈ S.toChartStructure.sing) {γ : ℝ → M} (hγ : IsFlatCurve S R γ)
    (hU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ φ.source) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0, ∃ v : ℝ → 𝕄 (2 + m), (∀ u ∈ parWin s δ, Δ.Val (φ (γ u)) (v u)) ∧
      ∀ u ∈ parWin s δ, (s < u → R (v u - v s)) ∧ (u < s → R (v s - v u)) := by
  have hself : ∀ {δ : ℝ}, 0 < δ → s ∈ parWin s δ := fun hδ => ⟨⟨by linarith, by linarith⟩, hs⟩
  have hmono : ∀ {δ δ' : ℝ}, δ ≤ δ' → parWin s δ ⊆ parWin s δ' := fun h _ hu => ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, hu.2⟩
  by_cases hsing : γ s ∈ S.toChartStructure.sing
  · obtain ⟨P', hP', L', _, _, _, -, Δ', φ', h0', hφ', δ, hδ, hsrc, hw⟩ := (hγ.2 s hs).2 hsing
    have hsφ' := hsrc s (hself hδ)
    have hax' := sing_iff_of_isIso hφ' hsφ' h0' hsing
    have hx : φ' (γ s) ∈ (φ'.symm.trans φ).source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨φ'.map_source hsφ', by rw [mem_preimage, φ'.left_inv hsφ']; exact hU s hs⟩
    obtain ⟨g, hg⟩ := exists_isom_val hP Δ' Δ (ψ := φ'.symm.trans φ) hx h0' (fun q hq => by
      rw [OpenPartialHomeomorph.trans_source] at hq
      have h1 := φ'.map_target hq.1
      show (φ (φ'.symm q)).1 = 0 ↔ _
      rw [hax _ hq.2, ← hax' _ h1, φ'.right_inv hq.1]) (hφ'.symm.trans hφ)
    obtain ⟨δ₁, hδ₁, hw₁⟩ := LiftedSingularHSStructure.exists_parWin_of_eventually hγ.1 hs ((φ'.continuousAt hsφ').eventually hg)
    choose v hv using fun u => Δ'.exists_val (φ' (γ u))
    refine ⟨min δ δ₁, lt_min hδ hδ₁, fun u => g • v u, fun u hu => ?_, fun u hu => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
    · have h1 := hw₁ u (hmono (min_le_right _ _) hu) _ (hv u)
      have h2 : (φ'.symm.trans φ) (φ' (γ u)) = φ (γ u) := by
        show φ (φ'.symm (φ' (γ u))) = _
        rw [φ'.left_inv (hsrc u (hmono (min_le_left _ _) hu))]
      rwa [h2] at h1
    · exact (hR.isom_iff g).2 (hw s (hself hδ) u (hmono (min_le_left _ _) hu) hlt (Or.inl hsing) _ _ (hv s) (hv u))
    · exact (hR.isom_iff g).2 (hw u (hmono (min_le_left _ _) hu) s (hself hδ) hlt (Or.inr hsing) _ _ (hv u) (hv s))
  · obtain ⟨ψ, hψ, δ, hδ, hw⟩ := (hγ.2 s hs).1 hsing
    have hsφ := hU s hs
    have h0 : (φ (γ s)).1 ≠ 0 := fun h => hsing ((hax _ hsφ).1 h)
    obtain ⟨y, hy⟩ := exists_cylProj_eq h0
    obtain ⟨e, he, hye, hev⟩ := exists_mem_cylCharts_eventually Δ.isLocalHomeomorph_leafDev y
    have h1 : ∀ᶠ q in 𝓝 (φ (γ s)), Δ.Val q (e q) := by
      rw [← hy, ← isLocalHomeomorph_cylProj.map_nhds_eq, eventually_map]
      filter_upwards [hev] with z hz
      rw [hz]; exact Δ.val_cylProj z
    obtain ⟨g, hg⟩ := hφ.2 _ hsφ hsing ψ hψ (hw s (hself hδ)).1 e (Δ.cylCharts_subset he) (by rw [← hy]; exact hye)
    obtain ⟨δ₁, hδ₁, hw₁⟩ := LiftedSingularHSStructure.exists_parWin_of_eventually hγ.1 hs (((φ.continuousAt hsφ).eventually h1).and hg)
    have key : ∀ u ∈ parWin s (min δ δ₁), ∀ w ∈ parWin s (min δ δ₁), u < w → R (e (φ (γ w)) - e (φ (γ u))) := fun u hu w hw' huw => by
      rw [(hw₁ u (hmono (min_le_right _ _) hu)).2, (hw₁ w (hmono (min_le_right _ _) hw')).2]
      exact (hR.isom_iff g).2 ((hw u (hmono (min_le_left _ _) hu)).2 w (hmono (min_le_left _ _) hw') huw)
    exact ⟨min δ δ₁, lt_min hδ hδ₁, fun u => e (φ (γ u)), fun u hu => (hw₁ u (hmono (min_le_right _ _) hu)).1,
      fun u hu => ⟨key s (hself (lt_min hδ hδ₁)) u hu, key u hu s (hself (lt_min hδ hδ₁))⟩⟩

/-- **A curve which starts on the sheet stays in the future cone of its origin.** -/
theorem rel_of_curve (hP : finrank ℝ P = m + 1) (hR : IsFutureCone R) (hφ : S.toChartStructure.IsIso Δ.model.toChartStructure φ)
    (hax : ∀ y ∈ φ.source, (φ y).1 = 0 ↔ y ∈ S.toChartStructure.sing) {γ : ℝ → M} (hγ : IsFlatCurve S R γ)
    (hU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ φ.source) (h0 : (φ (γ 0)).1 = 0) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {v : 𝕄 (2 + m)}
    (hv : Δ.Val (φ (γ s)) v) : R (v - ((φ (γ 0)).2 : P)) := by
  set z₀ : P := (φ (γ 0)).2
  have key := Icc_subset_of_step {t | t = 0 ∨ ∀ v, Δ.Val (φ (γ t)) v → R (v - z₀)} (Or.inl rfl) (fun t ht hT => ?_) fun t ht hT => ?_
  · exact ((key ⟨hs.1.le, hs.2⟩).resolve_left hs.1.ne') v hv
  · obtain ⟨δ, hδ, w, hw, hw'⟩ := exists_reading_at hP hR hφ hax hγ hU ht
    refine ⟨δ, hδ, fun u hu htu hud => ?_⟩
    rcases htu.eq_or_lt with rfl | htu
    · exact hT
    have hu' : u ∈ parWin t δ := ⟨⟨by linarith, hud⟩, hu⟩
    have ht' : t ∈ parWin t δ := ⟨⟨by linarith, by linarith⟩, ht⟩
    have h1 := (hw' u hu').1 htu
    refine Or.inr fun v hv => ((hw u hu').rel_iff hR hv z₀).2 ?_
    rcases hT with rfl | hT
    · rwa [(SheetDev.val_iff_of_eq_zero h0).1 (hw 0 ht')] at h1
    · have h2 := hR.add h1 (hT _ (hw t ht'))
      rwa [sub_add_sub_cancel] at h2
  · obtain ⟨δ, hδ, w, hw, hw'⟩ := exists_reading_at hP hR hφ hax hγ hU ⟨ht.1.le, ht.2⟩
    obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt ht.1 (show t - δ < t by linarith))
    have hu0 := (le_max_left _ _).trans_lt hu1
    have huδ := (le_max_right _ _).trans_lt hu1
    have hu' : u ∈ parWin t δ := ⟨⟨huδ, by linarith⟩, hu0.le, by linarith [ht.2]⟩
    have ht' : t ∈ parWin t δ := ⟨⟨by linarith, by linarith⟩, ht.1.le, ht.2⟩
    have h1 := (hw' u hu').2 hu2
    have h2 := hR.add h1 (((hT u ⟨hu0.le, hu2⟩).resolve_left hu0.ne') _ (hw u hu'))
    rw [sub_add_sub_cancel] at h2
    exact Or.inr fun v hv => ((hw t ht').rel_iff hR hv z₀).2 h2

/-- **A curve of the cylinder gives the clause at the regular points.** -/
theorem regClause_of_cyl (hR : IsFutureCone R) (hφ : S.toChartStructure.IsIso Δ.model.toChartStructure φ)
    (hax : ∀ y ∈ φ.source, (φ y).1 = 0 ↔ y ∈ S.toChartStructure.sing) {γ : ℝ → M} (hγ : ContinuousOn γ (Icc 0 1)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hsφ : γ s ∈ φ.source) {y : ℝ → Ioi (0 : ℝ) × ℝ × P} (hy : ContinuousWithinAt y (Icc 0 1) s)
    {δ : ℝ} (hδ : 0 < δ) (h1 : ∀ u ∈ parWin s δ, φ (γ u) = cylProj P (y u))
    (h2 : ∀ u ∈ parWin s δ, ∀ w ∈ parWin s δ, u < w → R (leafDev P Δ.u (y w) - leafDev P Δ.u (y u))) : RegClause S R γ s := by
  have hs' : s ∈ parWin s δ := ⟨⟨by linarith, by linarith⟩, hs⟩
  have hsing : γ s ∉ S.toChartStructure.sing := fun h => cylProj_fst_ne_zero (y s) (by rw [← h1 s hs']; exact (hax _ hsφ).2 h)
  obtain ⟨ψ, hψ, hsψ⟩ := S.toChartStructure.exists_chart hsing
  obtain ⟨e, he, hye, hev⟩ := exists_mem_cylCharts_eventually Δ.isLocalHomeomorph_leafDev (y s)
  obtain ⟨g, hg⟩ := hφ.2 _ hsφ hsing ψ hψ hsψ e (Δ.cylCharts_subset he) (by rw [h1 s hs']; exact hye)
  obtain ⟨δ₁, hδ₁, hw₁⟩ := LiftedSingularHSStructure.exists_parWin_of_eventually hγ hs (hg.and (ψ.open_source.mem_nhds hsψ))
  obtain ⟨δ₂, hδ₂, hw₂⟩ := Metric.mem_nhdsWithin_iff.1 (hy.eventually hev)
  refine ⟨ψ, hψ, min δ (min δ₁ δ₂), lt_min hδ (lt_min hδ₁ hδ₂), ?_⟩
  have key : ∀ u ∈ parWin s (min δ (min δ₁ δ₂)), γ u ∈ ψ.source ∧ u ∈ parWin s δ ∧ leafDev P Δ.u (y u) = g • ψ (γ u) := fun u hu => by
    have k1 : u ∈ parWin s δ := ⟨⟨by linarith [hu.1.1, min_le_left δ (min δ₁ δ₂)], by linarith [hu.1.2, min_le_left δ (min δ₁ δ₂)]⟩, hu.2⟩
    have k2 := (min_le_right δ (min δ₁ δ₂)).trans (min_le_left δ₁ δ₂)
    have k3 := (min_le_right δ (min δ₁ δ₂)).trans (min_le_right δ₁ δ₂)
    obtain ⟨k4, k5⟩ := hw₁ u ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, hu.2⟩
    have k6 : e (cylProj P (y u)) = leafDev P Δ.u (y u) :=
      hw₂ ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, hu.2⟩
    exact ⟨k5, k1, by rw [← k6, ← h1 u k1]; exact k4⟩
  refine fun u hu => ⟨(key u hu).1, fun w hw huw => ?_⟩
  have := h2 u (key u hu).2.1 w (key w hw).2.1 huw
  rw [(key u hu).2.2, (key w hw).2.2] at this
  exact (hR.isom_iff g).1 this

/-- The segment from a point of the sheet to a point of the model, in its page. -/
def pageSeg (z₀ : P) (q : ℂ × P) (s : ℝ) : ℂ × P := ((s : ℂ) * q.1, z₀ + s • (q.2 - z₀))

theorem continuous_pageSeg (z₀ : P) (q : ℂ × P) : Continuous (pageSeg z₀ q) := by unfold pageSeg; fun_prop

theorem pageSeg_zero (z₀ : P) (q : ℂ × P) : pageSeg z₀ q 0 = (0, z₀) := by simp [pageSeg]

theorem pageSeg_one (z₀ : P) (q : ℂ × P) : pageSeg z₀ q 1 = q := by simp [pageSeg]

theorem pageSeg_cylProj (z₀ : P) (y : Ioi (0 : ℝ) × ℝ × P) {s : ℝ} (hs : 0 < s) :
    pageSeg z₀ (cylProj P y) s = cylProj P (⟨s * y.1, mul_pos hs y.1.2⟩, y.2.1, z₀ + s • (y.2.2 - z₀)) := by
  refine Prod.ext ?_ rfl
  simp only [pageSeg, cylProj]
  push_cast
  ring

theorem leafDev_pageSeg (z₀ : P) (y : Ioi (0 : ℝ) × ℝ × P) {s : ℝ} (hs : 0 < s * y.1) :
    leafDev P Δ.u (⟨s * y.1, hs⟩, y.2.1, z₀ + s • (y.2.2 - z₀)) = (z₀ : 𝕄 (2 + m)) + s • (leafDev P Δ.u y - z₀) := by
  simp only [leafDev, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub, smul_sub, smul_add, mul_smul]
  abel

end Local

section LocalSheet

variable {m : ℕ} {M : Type*} [TopologicalSpace M] {S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) M} {P : Submodule ℝ (𝕄 (2 + m))}
  {L : Type} [TopologicalSpace L] [ChartedSpace (Dir P) L] [HasGroupoid L (gxGroupoid (fixer P) (Dir P))] {Δ : SheetDev P L}
  {φ : OpenPartialHomeomorph M (ℂ × P)} {R : 𝕄 (2 + m) → Prop}

/-- **The segment to a point of the future cone is a curve.** -/
theorem isFlatCurve_pageSeg (hP : finrank ℝ P = m + 1) (hL : IsCircle L) (hR : IsFutureCone R)
    (hφ : S.toChartStructure.IsIso Δ.model.toChartStructure φ) (hax : ∀ y ∈ φ.source, (φ y).1 = 0 ↔ y ∈ S.toChartStructure.sing)
    {z₀ : P} {q : ℂ × P} (hseg : ∀ s ∈ Icc (0 : ℝ) 1, pageSeg z₀ q s ∈ φ.target) {v : 𝕄 (2 + m)} (hv : Δ.Val q v) (hvR : R (v - z₀)) :
    IsFlatCurve S R fun s => φ.symm (pageSeg z₀ q s) := by
  have hc : ContinuousOn (fun s => φ.symm (pageSeg z₀ q s)) (Icc 0 1) :=
    φ.continuousOn_symm.comp (continuous_pageSeg z₀ q).continuousOn hseg
  have hφs : ∀ s ∈ Icc (0 : ℝ) 1, φ (φ.symm (pageSeg z₀ q s)) = pageSeg z₀ q s := fun s hs => φ.right_inv (hseg s hs)
  have hsrc : ∀ s ∈ Icc (0 : ℝ) 1, φ.symm (pageSeg z₀ q s) ∈ φ.source := fun s hs => φ.map_target (hseg s hs)
  have hsg : ∀ s ∈ Icc (0 : ℝ) 1, φ.symm (pageSeg z₀ q s) ∈ S.toChartStructure.sing ↔ (pageSeg z₀ q s).1 = 0 := fun s hs => by
    rw [← hax _ (hsrc s hs), hφs s hs]
  refine ⟨hc, fun s hs => ?_⟩
  by_cases hq : q.1 = 0
  · -- a segment of the sheet
    have h0 : ∀ u, (pageSeg z₀ q u).1 = 0 := fun u => by simp [pageSeg, hq]
    refine ⟨fun hn => absurd ((hsg s hs).2 (h0 s)) hn, fun _ => ⟨P, hP, L, _, _, inferInstance, hL, Δ, φ, by rw [hφs s hs]; exact h0 s, hφ, 1,
      one_pos, fun u hu => hsrc u hu.2, fun u hu w hw huw _ v₁ v₂ h₁ h₂ => ?_⟩⟩
    rw [hφs u hu.2, SheetDev.val_iff_of_eq_zero (h0 u)] at h₁
    rw [hφs w hw.2, SheetDev.val_iff_of_eq_zero (h0 w)] at h₂
    rw [SheetDev.val_iff_of_eq_zero hq] at hv
    have e : v₂ - v₁ = (w - u) • (v - z₀) := by
      rw [h₁, h₂, hv]
      simp only [pageSeg, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub]
      module
    rw [e]; exact hR.smul (by linarith) hvR
  · obtain ⟨y, rfl⟩ := exists_cylProj_eq hq
    have hvR' : R (leafDev P Δ.u y - z₀) := ((Δ.val_cylProj y).rel_iff hR hv z₀).1 hvR
    have hne : ∀ u, 0 < u → (pageSeg z₀ (cylProj P y) u).1 ≠ 0 := fun u hu => by
      rw [pageSeg_cylProj z₀ y hu]; exact cylProj_fst_ne_zero _
    rcases hs.1.eq_or_lt with rfl | hs0
    · have h0 : (pageSeg z₀ (cylProj P y) 0).1 = 0 := by rw [pageSeg_zero]
      refine ⟨fun hn => absurd ((hsg 0 hs).2 h0) hn, fun _ => ⟨P, hP, L, _, _, inferInstance, hL, Δ, φ, by rw [hφs 0 hs]; exact h0, hφ, 1,
        one_pos, fun u hu => hsrc u hu.2, fun u hu w hw huw hor v₁ v₂ h₁ h₂ => ?_⟩⟩
      have hw0 : 0 < w := lt_of_le_of_lt hu.2.1 huw
      have hu0 : u = 0 := by
        rcases hor with h | h
        · by_contra hne'
          exact hne u (lt_of_le_of_ne hu.2.1 (Ne.symm hne')) ((hsg u hu.2).1 h)
        · exact absurd ((hsg w hw.2).1 h) (hne w hw0)
      subst hu0
      rw [hφs 0 hu.2, SheetDev.val_iff_of_eq_zero h0, pageSeg_zero] at h₁
      rw [hφs w hw.2, pageSeg_cylProj z₀ y hw0] at h₂
      rw [h₁]
      refine ((Δ.val_cylProj _).rel_iff hR h₂ z₀).2 ?_
      rw [leafDev_pageSeg z₀ y, add_sub_cancel_left]
      exact hR.smul hw0 hvR'
    · refine ⟨fun _ => ?_, fun h => absurd ((hsg s hs).1 h) (hne s hs0)⟩
      have hy0 : 0 < (y.1 : ℝ) := y.1.2
      let Y : ℝ → Ioi (0 : ℝ) × ℝ × P := fun u =>
        (⟨max (u * y.1) (s / 2 * y.1), lt_max_of_lt_right (mul_pos (half_pos hs0) hy0)⟩, y.2.1, z₀ + u • (y.2.2 - z₀))
      have hY : Continuous Y := by
        refine Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) (by fun_prop)
      have hYe : ∀ u ∈ parWin s (s / 2), ∃ h : 0 < u * (y.1 : ℝ), Y u = (⟨u * y.1, h⟩, y.2.1, z₀ + u • (y.2.2 - z₀)) := fun u hu => by
        have h1 : s / 2 < u := by linarith [hu.1.1]
        have h2 : 0 < u := by linarith
        refine ⟨mul_pos h2 hy0, ?_⟩
        simp only [Y, max_eq_left (mul_le_mul_of_nonneg_right h1.le hy0.le)]
      refine regClause_of_cyl hR hφ hax hc hs (hsrc s hs) (y := Y) hY.continuousWithinAt (half_pos hs0) (fun u hu => ?_) fun u hu w hw huw => ?_
      · obtain ⟨h, e⟩ := hYe u hu
        rw [hφs u hu.2, e, pageSeg_cylProj z₀ y (by linarith [hu.1.1])]
      · obtain ⟨h, e⟩ := hYe u hu
        obtain ⟨h', e'⟩ := hYe w hw
        rw [e, e', leafDev_pageSeg, leafDev_pageSeg]
        have : (z₀ : 𝕄 (2 + m)) + w • (leafDev P Δ.u y - z₀) - (z₀ + u • (leafDev P Δ.u y - z₀)) = (w - u) • (leafDev P Δ.u y - z₀) := by module
        rw [this]; exact hR.smul (by linarith) hvR'

/-- **The local future of a point of a sheet, in every dimension.** `x` is a singular point of a flat manifold, `φ` a model at `x` which sends it to `(0, z₀)`, and
`W` an open part of the model which contains the segments from `(0, z₀)` to its points, for instance `{|w| < ε} × V` with `V` convex. In
`U = φ⁻¹(W)`, the `R`-curves from `x` end at the points whose developed values `v` satisfy `R (v − z₀)`, and at no others. -/
theorem futIn_eq (hP : finrank ℝ P = m + 1) (hL : IsCircle L) (hR : IsFutureCone R)
    (hφ : S.toChartStructure.IsIso Δ.model.toChartStructure φ) {x : M} (hx : x ∈ φ.source) (h0 : (φ x).1 = 0)
    (hs : x ∈ S.toChartStructure.sing) {W : Set (ℂ × P)} (hW : W ⊆ φ.target)
    (hseg : ∀ q ∈ W, ∀ s ∈ Icc (0 : ℝ) 1, pageSeg (φ x).2 q s ∈ W) :
    FutIn S R (φ.source ∩ φ ⁻¹' W) x = {y | y ∈ φ.source ∧ φ y ∈ W ∧ ∀ v, Δ.Val (φ y) v → R (v - (φ x).2)} := by
  have hax := sing_iff_of_isIso hφ hx h0 hs
  ext y
  constructor
  · rintro ⟨γ, hγ, hU, rfl, rfl⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    exact ⟨(hU 1 h1).1, (hU 1 h1).2, fun v hv => rel_of_curve hP hR hφ hax hγ (fun s hs => (hU s hs).1) h0 ⟨one_pos, le_rfl⟩ hv⟩
  · rintro ⟨hy, hyW, hv⟩
    obtain ⟨v, hv'⟩ := Δ.exists_val (φ y)
    refine ⟨_, isFlatCurve_pageSeg hP hL hR hφ hax (fun s hs => hW (hseg _ hyW s hs)) hv' (hv v hv'), fun s hs => ?_, ?_, ?_⟩
    · have h1 := hseg _ hyW s hs
      exact ⟨φ.map_target (hW h1), by rw [mem_preimage, φ.right_inv (hW h1)]; exact h1⟩
    · show φ.symm (pageSeg (φ x).2 (φ y) 0) = x
      rw [pageSeg_zero, show ((0 : ℂ), (φ x).2) = φ x from Prod.ext h0.symm rfl, φ.left_inv hx]
    · show φ.symm (pageSeg (φ x).2 (φ y) 1) = y
      rw [pageSeg_one, φ.left_inv hy]

/-- **The local past**: the same with the opposite differences. -/
theorem pastIn_eq' (hP : finrank ℝ P = m + 1) (hL : IsCircle L) (hR : IsFutureCone R)
    (hφ : S.toChartStructure.IsIso Δ.model.toChartStructure φ) {x : M} (hx : x ∈ φ.source) (h0 : (φ x).1 = 0)
    (hs : x ∈ S.toChartStructure.sing) {W : Set (ℂ × P)} (hW : W ⊆ φ.target)
    (hseg : ∀ q ∈ W, ∀ s ∈ Icc (0 : ℝ) 1, pageSeg (φ x).2 q s ∈ W) :
    PastIn S R (φ.source ∩ φ ⁻¹' W) x = {y | y ∈ φ.source ∧ φ y ∈ W ∧ ∀ v, Δ.Val (φ y) v → R ((φ x).2 - v)} := by
  rw [pastIn_eq, futIn_eq hP hL hR.neg hφ hx h0 hs hW hseg]
  simp only [neg_sub]

end LocalSheet

/-! ## 6. Components -/

section Components

/-- A map of components over a common set: `X` is covered by `Z`, `X'` by `Z'`, and `q`, `q'` are maps to `Y`; two points of `X'` with the same image
in `Y` are in one component. -/
theorem exists_map_components {X X' Z Z' Y : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Z] [TopologicalSpace Z']
    [TopologicalSpace Y] {c : Z → X} {c' : Z' → X'} {q : Z → Y} {q' : Z' → Y} (hc : IsOpenQuotientMap c) (hc' : IsOpenQuotientMap c')
    (hq : Continuous q) (hqo' : IsOpenMap q') (hcq : ∀ a b, c a = c b → q a = q b)
    (hf' : ∀ a b, q' a = q' b → (c' a : ConnectedComponents X') = c' b) (hr : range q ⊆ range q') :
    ∃ F : ConnectedComponents X → ConnectedComponents X', ∀ a b, q a = q' b → F (c a) = c' b := by
  choose σ hσ using fun a => hr (mem_range_self a)
  have key : ∀ a b, q a = q' b → (c' (σ a) : ConnectedComponents X') = c' b := fun a b h => hf' _ _ ((hσ a).trans h)
  obtain ⟨τ, hτ⟩ := hc.surjective.hasRightInverse
  let G : X → ConnectedComponents X' := fun x => c' (σ (τ x))
  have hG : ∀ a b, q a = q' b → G (c a) = c' b := fun a b h => key _ _ ((hcq _ _ (hτ (c a))).trans h)
  have hGc : Continuous G := by
    refine continuous_def.2 fun V hV => ?_
    rw [← hc.isQuotientMap.isOpen_preimage]
    have h1 : IsOpen ((fun b => (c' b : ConnectedComponents X')) ⁻¹' V) :=
      hV.preimage (ConnectedComponents.continuous_coe.comp hc'.continuous)
    have h2 : c ⁻¹' (G ⁻¹' V) = q ⁻¹' (q' '' ((fun b => (c' b : ConnectedComponents X')) ⁻¹' V)) := by
      ext a
      constructor
      · intro ha
        refine ⟨σ a, ?_, hσ a⟩
        show (c' (σ a) : ConnectedComponents X') ∈ V
        rw [← hG a (σ a) (hσ a).symm]; exact ha
      · rintro ⟨b, hb, hab⟩
        show G (c a) ∈ V
        rw [hG a b hab.symm]; exact hb
    rw [h2]
    exact (hqo' _ h1).preimage hq
  exact ⟨hGc.connectedComponentsLift, fun a b h => (hGc.connectedComponentsLift_apply_coe _).trans (hG a b h)⟩

/-- **Two spaces over the same set, with connected fibres, have the same components.** `X` is covered by `Z`, `X'` by `Z'`; `q` and `q'` are open maps to `Y`
with the same image, which are defined on `X` and `X'`, and two points of `X`, or of `X'`, with the same image in `Y` are in one component. -/
theorem components_equiv_of_open {X X' Z Z' Y : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Z] [TopologicalSpace Z']
    [TopologicalSpace Y] {c : Z → X} {c' : Z' → X'} {q : Z → Y} {q' : Z' → Y} (hc : IsOpenQuotientMap c) (hc' : IsOpenQuotientMap c')
    (hq : Continuous q) (hq' : Continuous q') (hqo : IsOpenMap q) (hqo' : IsOpenMap q') (hcq : ∀ a b, c a = c b → q a = q b)
    (hcq' : ∀ a b, c' a = c' b → q' a = q' b) (hf : ∀ a b, q a = q b → (c a : ConnectedComponents X) = c b)
    (hf' : ∀ a b, q' a = q' b → (c' a : ConnectedComponents X') = c' b) (hr : range q = range q') :
    Nonempty (ConnectedComponents X ≃ ConnectedComponents X') := by
  obtain ⟨F, hF⟩ := exists_map_components hc hc' hq hqo' hcq hf' hr.subset
  obtain ⟨F', hF'⟩ := exists_map_components hc' hc hq' hqo hcq' hf hr.symm.subset
  refine ⟨⟨F, F', fun x => ?_, fun x => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    obtain ⟨a, rfl⟩ := hc.surjective x
    obtain ⟨b, hb⟩ := hr.subset (mem_range_self a)
    rw [hF a b hb.symm, hF' b a hb]
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    obtain ⟨b, rfl⟩ := hc'.surjective x
    obtain ⟨a, ha⟩ := hr.symm.subset (mem_range_self b)
    rw [hF' b a ha.symm, hF a b ha]

theorem coe_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsPreconnected K) {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    (x : ConnectedComponents X) = y :=
  ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq (hK.subset_connectedComponent hy hx)).symm

end Components

/-- The future (`b = true`) and the past (`b = false`) cone of `ℝ^{1,d}`. -/
def TimeCone {d : ℕ} (b : Bool) (v : 𝕄 d) : Prop := if b then Causal.Flat.IsFutureTimelike v else Causal.Flat.IsFutureTimelike (-v)

section TimeCone

variable {d : ℕ}

theorem isFutureCone_timeCone (b : Bool) : IsFutureCone (TimeCone (d := d) b) := by
  cases b
  · exact isFutureCone_timelike.neg
  · exact isFutureCone_timelike

theorem isOpen_timeCone (b : Bool) : IsOpen {v : 𝕄 d | TimeCone b v} := by
  have h : IsOpen {v : 𝕄 d | Causal.Flat.IsFutureTimelike v} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt Causal.Flat.continuous_minkQ continuous_const)
  cases b
  · exact h.preimage continuous_neg
  · exact h

theorem convex_timeCone (b : Bool) : Convex ℝ {v : 𝕄 d | TimeCone b v} := by
  have hR := isFutureCone_timeCone (d := d) b
  intro v hv w hw s t hs ht hst
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_add] at hst; subst hst; simpa using hw
  rcases ht.eq_or_lt with rfl | ht
  · rw [add_zero] at hst; subst hst; simpa using hv
  exact hR.add (hR.smul hs hv) (hR.smul ht hw)

theorem hypCone_iff_timeCone {b : Bool} {v : 𝕄 2} : HypCone b v ↔ TimeCone b v := by cases b <;> rfl

theorem not_timeCone_zero (b : Bool) : ¬ TimeCone b (0 : 𝕄 d) := by
  cases b <;> simp [TimeCone, Causal.Flat.IsFutureTimelike]

/-- A time-like vector of the cone in a frame: its part in `ℝ^{1,k}` is in the cone. -/
theorem timeCone_frame {k m : ℕ} (F : Frame k m) {b : Bool} {a : 𝕄 k} {w : EuclideanSpace ℝ (Fin m)} (h : TimeCone b (F (a, w))) : TimeCone b a := by
  have key : ∀ {a : 𝕄 k} {w : EuclideanSpace ℝ (Fin m)}, Causal.Flat.IsFutureTimelike (F (a, w)) → Causal.Flat.IsFutureTimelike a := fun {a w} h => by
    have h1 := h.2
    rw [F.minkQ_apply] at h1
    have h2 : 𝐐 a < 0 := by nlinarith [sq_nonneg ‖w‖]
    rcases Causal.Flat.isFutureTimelike_or_neg h2 with h3 | h3
    · exact h3
    · exfalso
      have h4 := (Causal.Flat.isFutureTimelike_add h (F.future' _ h3.isFutureCausal)).2
      have h5 : F (a, w) + F.toEquiv (-a, 0) = F (0, w) := by
        rw [← map_add]; congr 1; exact Prod.ext (add_neg_cancel a) (add_zero w)
      rw [h5, F.minkQ_apply] at h4
      have h6 : 𝐐 (0 : 𝕄 k) = 0 := by simp [Causal.Flat.minkQ]
      rw [h6, zero_add] at h4
      exact absurd h4 (not_lt.2 (sq_nonneg _))
  cases b
  · have h1 : -F (a, w) = F (-a, -w) := (map_neg F.toEquiv (a, w)).symm
    have h2 : Causal.Flat.IsFutureTimelike (F (-a, -w)) := h1 ▸ h
    exact key h2
  · exact key h

theorem timeCone_frame_zero {k m : ℕ} (F : Frame k m) {b : Bool} {a : 𝕄 k} : TimeCone b (F (a, 0)) ↔ TimeCone b a := by
  refine ⟨timeCone_frame F, fun h => ?_⟩
  have key : ∀ {a : 𝕄 k}, Causal.Flat.IsFutureTimelike a → Causal.Flat.IsFutureTimelike (F (a, 0)) := fun {a} h => by
    have h1 : 𝐐 (F (a, 0)) < 0 := by rw [F.minkQ_apply]; simpa using h.2
    rcases Causal.Flat.isFutureTimelike_or_neg h1 with h3 | h3
    · exact h3
    · exfalso
      have h4 := (Causal.Flat.isFutureTimelike_add h3 (F.future' _ h.isFutureCausal)).1
      rw [show -F (a, 0) + F.toEquiv (a, 0) = 0 from neg_add_cancel _] at h4
      exact lt_irrefl _ h4
  cases b
  · have h1 : -F (a, 0) = F (-a, 0) := by rw [← map_neg F.toEquiv (a, 0)]; congr 1; exact Prod.ext rfl neg_zero
    show Causal.Flat.IsFutureTimelike (-F (a, 0))
    rw [h1]; exact key h
  · exact key h

end TimeCone

/-! ## 7. The pages which meet the future -/

section Pages

variable {d : ℕ} {P : Submodule ℝ (𝕄 d)} {L : Type*} [TopologicalSpace L] [ChartedSpace (Dir P) L] (Δ : SheetDev P L) (b : Bool)

/-- The pages which contain a future time-like vector (`b = true`), or a past one. -/
def SheetDev.futPages : Set ℝ := {θ | ∃ r : ℝ, 0 < r ∧ ∃ z ∈ P, TimeCone b (z + r • Δ.u θ)}

/-- The pages of a line, read on the bisuspension: the page `s` of the sheet `F(ℝ p × ℝᵐ)` contains a time-like vector of the cone iff the segment from
`p` to `−p` in this direction meets the cone. -/
theorem futPages_line {m : ℕ} (F : Frame 2 m) {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ₀ : C.DevData) (b : Bool) (s : ℝ) :
    letI := sheetCharts F C
    s ∈ (lineSheetDev F C Δ₀).futPages b ↔ ∃ t : Icc (0 : ℝ) Real.pi, (s, t) ∈ Δ₀.hypLift b := by
  letI := sheetCharts F C
  have hu : (lineSheetDev F C Δ₀).u s = F (Δ₀.vlift s, 0) := rfl
  constructor
  · rintro ⟨r, hr, z, hz, h⟩
    obtain ⟨⟨a, w⟩, rfl⟩ := F.exists_apply_eq z
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (F.apply_mem_leaf.1 hz)
    have h1 : F (a, w) + r • (lineSheetDev F C Δ₀).u s = F (c • (C.pt : 𝕄 2) + r • Δ₀.vlift s, w) := by
      rw [hu, ← F.smul_fst, ← F.add_apply]; congr 1; exact Prod.ext (by rw [Prod.fst_add, ← hc]) (add_zero w)
    rw [h1] at h
    have h2 := timeCone_frame F h
    obtain ⟨t, ht, ρ, hρ, h3, h4⟩ := exists_cos_sin (c / r)
    refine ⟨⟨t, Ioo_subset_Icc_self ht⟩, (Δ₀.mem_hypLift_iff b _).2 (hypCone_iff_timeCone.2 ?_)⟩
    have h5 : arcComb (C.pt : 𝕄 2) (Δ₀.vlift s) t = (ρ / r) • (c • (C.pt : 𝕄 2) + r • Δ₀.vlift s) := by
      rw [arcComb, h3, h4, smul_add, smul_smul, smul_smul]
      congr 2
      · ring
      · field_simp
    show TimeCone b (arcComb (C.pt : 𝕄 2) (Δ₀.vlift s) t)
    rw [h5]; exact (isFutureCone_timeCone b).smul (div_pos hρ hr) h2
  · rintro ⟨t, ht⟩
    have h0 := (Δ₀.mem_hypLift_iff b (s, t)).1 ht
    have h1 : TimeCone b (arcComb (C.pt : 𝕄 2) (Δ₀.vlift s) (t : ℝ)) := hypCone_iff_timeCone.1 h0
    -- the cone is open: a little more of the direction keeps the vector in it
    have hc : Continuous fun ε : ℝ => Real.cos t • (C.pt : 𝕄 2) + (Real.sin t + ε) • Δ₀.vlift s := by fun_prop
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), TimeCone b (Real.cos t • (C.pt : 𝕄 2) + (Real.sin t + ε) • Δ₀.vlift s) :=
      hc.continuousAt.eventually ((isOpen_timeCone b).mem_nhds (by
        show TimeCone b (_ + (_ + 0) • _)
        rw [add_zero]; exact h1))
    obtain ⟨ε, h3, hε⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have hpos : 0 < Real.sin t + ε := add_pos_of_nonneg_of_pos (Real.sin_nonneg_of_nonneg_of_le_pi t.2.1 t.2.2) hε
    have hm : Real.cos t • (C.pt : 𝕄 2) ∈ ℝ ∙ (C.pt : 𝕄 2) := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    refine ⟨_, hpos, F (Real.cos t • (C.pt : 𝕄 2), 0), (F.apply_mem_leaf (x := (Real.cos t • (C.pt : 𝕄 2), 0))).2 hm, ?_⟩
    have h4 : F (Real.cos t • (C.pt : 𝕄 2), 0) + (Real.sin t + ε) • (lineSheetDev F C Δ₀).u s =
        F (Real.cos t • (C.pt : 𝕄 2) + (Real.sin t + ε) • Δ₀.vlift s, 0) := by
      rw [hu, ← F.smul_fst, ← F.add_apply]; congr 1; exact Prod.ext rfl (add_zero _)
    rw [h4]; exact (timeCone_frame_zero F).2 h3

/-- An isomorphism of the circles of two sheets exchanges these pages. -/
theorem SheetDev.Iso.futPages_iff {m : ℕ} {P P' : Submodule ℝ (𝕄 (2 + m))} {L L' : Type*} [TopologicalSpace L] [TopologicalSpace L']
    [ChartedSpace (Dir P) L] [ChartedSpace (Dir P') L'] {Δ : SheetDev P L} {Δ' : SheetDev P' L'} (I : Δ.Iso Δ') (b : Bool) (θ : ℝ) :
    I.h θ ∈ Δ'.futPages b ↔ θ ∈ Δ.futPages b := by
  have hR := isFutureCone_timeCone (d := 2 + m) b
  have hmem : ∀ z, z ∈ P' ↔ ∃ w ∈ P, I.G.1 w = z := fun z => (SetLike.ext_iff.1 I.map_eq z).symm
  -- `G u(θ) = c u'(h θ) + z'`
  obtain ⟨c₁, hc₁, h1⟩ := I.points θ
  obtain ⟨c₂, hc₂, h2⟩ := Δ'.points (I.h θ)
  have h3 : I.G.1 (Δ.u θ) - (c₁ * c₂⁻¹) • Δ'.u (I.h θ) ∈ P' := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, h1, h2, smul_smul, mul_assoc,
      inv_mul_cancel₀ hc₂.ne', mul_one, sub_self]
  set c := c₁ * c₂⁻¹ with hc
  have hc0 : 0 < c := mul_pos hc₁ (inv_pos.2 hc₂)
  constructor
  · rintro ⟨r, hr, z, hz, h⟩
    rw [hmem] at hz h3
    obtain ⟨z₁, hz₁, rfl⟩ := hz
    obtain ⟨z₂, hz₂, h4⟩ := h3
    refine ⟨r / c, div_pos hr hc0, z₁ - (r / c) • z₂, P.sub_mem hz₁ (P.smul_mem _ hz₂), (hR.map_iff I.G).1 ?_⟩
    have h5 : I.G.1 z₂ = I.G.1 (Δ.u θ) - c • Δ'.u (I.h θ) := h4
    have h6 : I.G.1 (z₁ - (r / c) • z₂ + (r / c) • Δ.u θ) = I.G.1 z₁ + r • Δ'.u (I.h θ) := by
      rw [map_add, map_sub, map_smul, map_smul, h5, smul_sub, smul_smul, div_mul_cancel₀ _ hc0.ne']; abel
    rw [h6]; exact h
  · rintro ⟨r, hr, z, hz, h⟩
    refine ⟨r * c, mul_pos hr hc0, I.G.1 z + r • (I.G.1 (Δ.u θ) - c • Δ'.u (I.h θ)),
      P'.add_mem ((hmem _).2 ⟨z, hz, rfl⟩) (P'.smul_mem _ h3), ?_⟩
    have h6 : I.G.1 z + r • (I.G.1 (Δ.u θ) - c • Δ'.u (I.h θ)) + (r * c) • Δ'.u (I.h θ) = I.G.1 (z + r • Δ.u θ) := by
      rw [map_add, map_smul, smul_sub, smul_smul]; abel
    rw [h6]; exact hR.map _ h

end Pages

/-! ## 8. The components of the local future -/

section Count

variable {d : ℕ} {P : Submodule ℝ (𝕄 d)} {L : Type*} [TopologicalSpace L] [ChartedSpace (Dir P) L]

/-- The points of `{|w| < ε} × V` whose position with respect to `z₀` is in the future cone, or in the past one. -/
def SheetDev.futSet (Δ : SheetDev P L) (b : Bool) (z₀ : P) (ε : ℝ) (V : Set P) : Set (ℂ × P) :=
  {q | q ∈ Metric.ball (0 : ℂ) ε ×ˢ V ∧ ∀ v, Δ.Val q v → TimeCone b (v - (z₀ : 𝕄 d))}

variable {Δ : SheetDev P L} {b : Bool} {z₀ : P} {ε : ℝ} {V : Set P}

theorem mem_futSet_cylProj {y : Ioi (0 : ℝ) × ℝ × P} :
    cylProj P y ∈ Δ.futSet b z₀ ε V ↔ (y.1 : ℝ) < ε ∧ y.2.2 ∈ V ∧ TimeCone b (leafDev P Δ.u y - (z₀ : 𝕄 d)) := by
  have h1 : (cylProj P y) ∈ Metric.ball (0 : ℂ) ε ×ˢ V ↔ (y.1 : ℝ) < ε ∧ y.2.2 ∈ V := by
    rw [mem_prod, mem_ball_zero_iff, norm_cylProj_fst]; rfl
  constructor
  · rintro ⟨h, hv⟩
    exact ⟨(h1.1 h).1, (h1.1 h).2, hv _ (Δ.val_cylProj y)⟩
  · rintro ⟨h2, h3, h4⟩
    exact ⟨h1.2 ⟨h2, h3⟩, fun v hv => (((Δ.val_cylProj y).rel_iff (isFutureCone_timeCone b) hv z₀)).2 h4⟩

theorem mem_futSet_zero {z : P} (hε : 0 < ε) : ((0 : ℂ), z) ∈ Δ.futSet b z₀ ε V ↔ z ∈ V ∧ TimeCone b ((z : 𝕄 d) - (z₀ : 𝕄 d)) := by
  constructor
  · rintro ⟨h, hv⟩
    exact ⟨h.2, hv _ ((SheetDev.val_iff_of_eq_zero rfl).2 rfl)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨Metric.mem_ball_self hε, h1⟩, fun v hv => by rw [(SheetDev.val_iff_of_eq_zero rfl).1 hv]; exact h2⟩

variable (b z₀) in
/-- The future cone on one page is convex in the coordinates `(r, z)`. -/
theorem convex_cone_page (θ : ℝ) : Convex ℝ {p : ℝ × P | TimeCone b (((p.2 : 𝕄 d) + p.1 • Δ.u θ) - (z₀ : 𝕄 d))} := by
  intro p hp q hq s t hs ht hst
  have := convex_timeCone b hp hq hs ht hst
  have e : s • (((p.2 : 𝕄 d) + p.1 • Δ.u θ) - (z₀ : 𝕄 d)) + t • (((q.2 : 𝕄 d) + q.1 • Δ.u θ) - (z₀ : 𝕄 d)) =
      (((s • p + t • q).2 : P) : 𝕄 d) + (s • p + t • q).1 • Δ.u θ - (z₀ : 𝕄 d) := by
    have hz : (z₀ : 𝕄 d) = (s + t) • (z₀ : 𝕄 d) := by rw [hst, one_smul]
    conv_rhs => rw [hz]
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
    module
  show TimeCone b _
  rw [← e]; exact this

theorem convex_page (hV : Convex ℝ V) (θ : ℝ) :
    Convex ℝ {p : ℝ × P | (0 < p.1 ∧ p.1 < ε) ∧ p.2 ∈ V ∧ TimeCone b (((p.2 : 𝕄 d) + p.1 • Δ.u θ) - (z₀ : 𝕄 d))} := by
  have h1 : Convex ℝ {p : ℝ × P | 0 < p.1 ∧ p.1 < ε} := (convex_Ioo 0 ε).linear_preimage (LinearMap.fst ℝ ℝ P)
  have h2 : Convex ℝ {p : ℝ × P | p.2 ∈ V} := hV.linear_preimage (LinearMap.snd ℝ ℝ P)
  exact h1.inter (h2.inter (convex_cone_page b z₀ θ))

/-- **On one page the future is convex**, so its points are in one component. -/
theorem page_component (hV : Convex ℝ V) {y y' : Ioi (0 : ℝ) × ℝ × P} (h : cylProj P y ∈ Δ.futSet b z₀ ε V)
    (h' : cylProj P y' ∈ Δ.futSet b z₀ ε V) (hθ : y.2.1 = y'.2.1) :
    ((⟨_, h⟩ : Δ.futSet b z₀ ε V) : ConnectedComponents (Δ.futSet b z₀ ε V)) = (⟨_, h'⟩ : Δ.futSet b z₀ ε V) := by
  set K := {p : ℝ × P | (0 < p.1 ∧ p.1 < ε) ∧ p.2 ∈ V ∧ TimeCone b (((p.2 : 𝕄 d) + p.1 • Δ.u y.2.1) - (z₀ : 𝕄 d))} with hK
  haveI : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.1 (convex_page hV y.2.1).isPreconnected
  let g : K → Δ.futSet b z₀ ε V := fun p => ⟨cylProj P (⟨p.1.1, p.2.1.1⟩, y.2.1, p.1.2), mem_futSet_cylProj.2 ⟨p.2.1.2, p.2.2.1, p.2.2.2⟩⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk (isLocalHomeomorph_cylProj.continuous.comp ?_) _
    exact (Continuous.subtype_mk (by fun_prop) _).prodMk (continuous_const.prodMk (by fun_prop))
  have h1 := mem_futSet_cylProj.1 h
  have h2 := mem_futSet_cylProj.1 h'
  refine coe_eq_of_isPreconnected (isPreconnected_range hg) ⟨⟨(y.1, y.2.2), ⟨y.1.2, h1.1⟩, h1.2⟩, rfl⟩ ?_
  refine ⟨⟨(y'.1, y'.2.2), ⟨y'.1.2, h2.1⟩, h2.2.1, ?_⟩, ?_⟩
  · rw [hθ]; exact h2.2.2
  · refine Subtype.ext ?_
    exact congrArg (fun θ => cylProj P (y'.1, θ, y'.2.2)) hθ

/-- The future is open, for `V` open, if `P` has no vector in the cone. -/
theorem isOpen_preimage_futSet (hV : IsOpen V) : IsOpen (cylProj P ⁻¹' Δ.futSet b z₀ ε V) := by
  have h1 : cylProj P ⁻¹' Δ.futSet b z₀ ε V =
      {y | (y.1 : ℝ) < ε} ∩ ({y | y.2.2 ∈ V} ∩ {y | TimeCone b (leafDev P Δ.u y - (z₀ : 𝕄 d))}) := by
    ext y; exact mem_futSet_cylProj
  rw [h1]
  have h2 : Continuous fun y : Ioi (0 : ℝ) × ℝ × P => leafDev P Δ.u y - (z₀ : 𝕄 d) := by
    have := Δ.continuous_u
    unfold leafDev; fun_prop
  exact (isOpen_lt (by fun_prop) continuous_const).inter ((hV.preimage (by fun_prop)).inter ((isOpen_timeCone b).preimage h2))

theorem notMem_axis (hP : ∀ z ∈ P, ¬ TimeCone b z) {q : ℂ × P} (hq : q ∈ Δ.futSet b z₀ ε V) : q.1 ≠ 0 := fun h => by
  have := hq.2 _ ((SheetDev.val_iff_of_eq_zero h).2 rfl)
  exact hP _ (P.sub_mem q.2.2 z₀.2) this

/-- **Each page which meets the cone meets it near `z₀`.** -/
theorem exists_mem_futSet (hε : 0 < ε) (hV : V ∈ 𝓝 z₀) {θ : ℝ} (hθ : θ ∈ Δ.futPages b) :
    ∃ y : Ioi (0 : ℝ) × ℝ × P, y.2.1 = θ ∧ cylProj P y ∈ Δ.futSet b z₀ ε V := by
  obtain ⟨r, hr, z, hz, h⟩ := hθ
  have hc : ContinuousAt (fun s : ℝ => z₀ + s • (⟨z, hz⟩ : P)) 0 := by fun_prop
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), z₀ + s • (⟨z, hz⟩ : P) ∈ V := hc.eventually (by
    show V ∈ 𝓝 (z₀ + (0 : ℝ) • (⟨z, hz⟩ : P))
    rw [zero_smul, add_zero]; exact hV)
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), s * r < ε := (continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const
    (by simpa using hε)
  obtain ⟨s, ⟨h3, h4⟩, hs⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨(⟨s * r, mul_pos hs hr⟩, θ, z₀ + s • ⟨z, hz⟩), rfl, mem_futSet_cylProj.2 ⟨h4, h3, ?_⟩⟩
  have e : leafDev P Δ.u (⟨s * r, mul_pos hs hr⟩, θ, z₀ + s • (⟨z, hz⟩ : P)) - (z₀ : 𝕄 d) = s • (z + r • Δ.u θ) := by
    simp only [leafDev, Submodule.coe_add, Submodule.coe_smul, smul_add, mul_smul]; abel
  rw [e]; exact (isFutureCone_timeCone b).smul hs h

theorem mem_futPages_of_mem {y : Ioi (0 : ℝ) × ℝ × P} (h : cylProj P y ∈ Δ.futSet b z₀ ε V) : y.2.1 ∈ Δ.futPages b := by
  refine ⟨y.1, y.1.2, (y.2.2 : 𝕄 d) - z₀, P.sub_mem y.2.2.2 z₀.2, ?_⟩
  have := (mem_futSet_cylProj.1 h).2.2
  rwa [leafDev, add_sub_right_comm] at this

end Count

section Count2

variable {m : ℕ} {P : Submodule ℝ (𝕄 (2 + m))} {L : Type*} [TopologicalSpace L] [ChartedSpace (Dir P) L]
  {Δ : SheetDev P L} {b : Bool} {z₀ : P} {ε : ℝ} {V : Set P}

/-- **The components of the local future, when the sheet is not time-like**, are those of the time-like part of the bisuspension of the circle: both are
over the pages which contain a future time-like vector, with convex fibres. -/
theorem components_futSet (hP : ∀ z ∈ P, ¬ TimeCone b z) (hε : 0 < ε) (hVo : IsOpen V) (hVc : Convex ℝ V) (hz₀ : z₀ ∈ V) (F : Frame 2 m)
    {L' : Type*} [TopologicalSpace L'] {C : GammaLinkCircle L'} (hC : 0 ≤ 𝐐 (C.pt : 𝕄 2)) (Δ₀ : C.DevData)
    (I : letI := sheetCharts F C; Δ.Iso (lineSheetDev F C Δ₀)) :
    Nonempty (ConnectedComponents (Δ.futSet b z₀ ε V) ≃ ConnectedComponents (Δ₀.hypPart b)) := by
  letI := sheetCharts F C
  have hE : IsOpenMap Δ₀.E := Δ₀.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap
  have hEc : Continuous Δ₀.E := Δ₀.periodic.isCoveringMap.continuous
  have hZo := isOpen_preimage_futSet (Δ := Δ) (b := b) (z₀ := z₀) (ε := ε) hVo
  -- the two coverings
  let c : (cylProj P ⁻¹' Δ.futSet b z₀ ε V) → Δ.futSet b z₀ ε V := (Δ.futSet b z₀ ε V).restrictPreimage (cylProj P)
  have hc : IsOpenQuotientMap c := ⟨fun q => by
      obtain ⟨y, hy⟩ := exists_cylProj_eq (notMem_axis hP q.2)
      exact ⟨⟨y, by show cylProj P y ∈ Δ.futSet b z₀ ε V; rw [hy]; exact q.2⟩, Subtype.ext hy⟩,
    isLocalHomeomorph_cylProj.continuous.restrictPreimage, isLocalHomeomorph_cylProj.isOpenMap.restrictPreimage _⟩
  let c' : Δ₀.hypLift b → Δ₀.hypPart b := fun a => ⟨Δ₀.cov a, a, a.2, rfl⟩
  have hc' : IsOpenQuotientMap c' := ⟨by rintro ⟨_, a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩,
    Continuous.subtype_mk (Δ₀.continuous_cov.comp continuous_subtype_val) _, fun O hO => by
      have h1 := (Δ₀.isOpen_hypLift b).isOpenMap_subtype_val O hO
      refine isOpen_induced_iff.2 ⟨_, Δ₀.isOpen_cov_image h1 (by rintro _ ⟨a, -, rfl⟩; exact Δ₀.hypLift_regular hC a.2), ?_⟩
      ext x
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
        exact ⟨a, ha, Subtype.ext h⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩⟩
  refine components_equiv_of_open (Y := L') (q := fun a => Δ₀.E (I.h a.1.2.1)) (q' := fun a => Δ₀.E a.1.1) hc hc' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hEc.comp (I.h.continuous.comp (by fun_prop))
  · exact hEc.comp (by fun_prop)
  · exact (hE.comp (I.h.isOpenMap.comp (isOpenMap_fst.comp isOpenMap_snd))).comp hZo.isOpenMap_subtype_val
  · exact (hE.comp isOpenMap_fst).comp (Δ₀.isOpen_hypLift b).isOpenMap_subtype_val
  · intro a a' h
    obtain ⟨n, hn⟩ := cylProj_eq_iff.1 (congrArg Subtype.val h)
    have h1 : a'.1.2.1 = a.1.2.1 + n := congrArg (fun y => y.2.1) hn
    show Δ₀.E (I.h a.1.2.1) = Δ₀.E (I.h a'.1.2.1)
    rw [h1, I.add_int, ← Int.cast_mul, Δ₀.periodic.add_int]
  · intro a a' h
    obtain ⟨h0, hπ⟩ := Δ₀.hypLift_regular hC a.2
    rcases BiSusp.mk_eq_mk.1 (congrArg Subtype.val h) with h1 | h1 | h1
    · exact h1.1
    · exact absurd h1.1 h0.ne'
    · exact absurd h1.1 hπ.ne
  · intro a a' h
    obtain ⟨n, hn⟩ := Δ₀.periodic.fiber _ _ h
    have h1 : a'.1.2.1 = a.1.2.1 + (n * I.n : ℤ) := by
      have h2 := congrArg I.h.symm hn
      rw [Homeomorph.symm_apply_apply, I.symm_add_int, Homeomorph.symm_apply_apply] at h2
      rw [h2]; push_cast; ring
    have h3 : cylProj P a.1 = cylProj P (cylShift P (n * I.n) a.1) := cylProj_eq_iff.2 ⟨_, rfl⟩
    have h4 : cylProj P (cylShift P (n * I.n) a.1) ∈ Δ.futSet b z₀ ε V := h3 ▸ a.2
    have h5 := page_component hVc h4 a'.2 h1.symm
    have h6 : c a = ⟨_, h4⟩ := Subtype.ext h3
    rw [h6]; exact h5
  · intro a a' h
    obtain ⟨n, hn⟩ := Δ₀.periodic.fiber _ _ h
    obtain ⟨⟨s, t⟩, ha⟩ := a
    obtain ⟨⟨s', t'⟩, ha'⟩ := a'
    simp only at hn
    subst hn
    have ha1 : (s, t') ∈ Δ₀.hypLift b := (Δ₀.mem_hypLift_add_int s t' n).1 ha'
    have h1 : c' ⟨(s + n, t'), ha'⟩ = c' ⟨(s, t'), ha1⟩ := Subtype.ext (Δ₀.cov_add_int s t' n)
    rw [h1]
    haveI : PreconnectedSpace {t : Icc (0 : ℝ) Real.pi | (s, t) ∈ Δ₀.hypLift b} :=
      isPreconnected_iff_preconnectedSpace.1 (Δ₀.isPreconnected_hypLift_fibre b s)
    have hg : Continuous fun t : {t : Icc (0 : ℝ) Real.pi | (s, t) ∈ Δ₀.hypLift b} => c' ⟨(s, t.1), t.2⟩ :=
      hc'.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
    exact coe_eq_of_isPreconnected (isPreconnected_range hg) ⟨⟨t, ha⟩, rfl⟩ ⟨⟨t', ha1⟩, rfl⟩
  · ext l
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨t, ht⟩ := (futPages_line F Δ₀ b _).1 ((I.futPages_iff b _).2 (mem_futPages_of_mem a.2))
      exact ⟨⟨_, ht⟩, rfl⟩
    · rintro ⟨⟨⟨s, t⟩, ht⟩, rfl⟩
      have h1 := (futPages_line F Δ₀ b s).2 ⟨t, ht⟩
      rw [← I.h.apply_symm_apply s, I.futPages_iff b] at h1
      obtain ⟨y, hy, hy'⟩ := exists_mem_futSet hε (hVo.mem_nhds hz₀) h1
      refine ⟨⟨y, hy'⟩, ?_⟩
      show Δ₀.E (I.h y.2.1) = Δ₀.E s
      rw [hy, Homeomorph.apply_symm_apply]

/-- **If the sheet is time-like the future is connected**: each page meets it in a convex set, which contains the future of the sheet. -/
theorem isConnected_futSet (hP : ∃ z ∈ P, TimeCone b z) (hε : 0 < ε) (hVo : IsOpen V) (hVc : Convex ℝ V) (hz₀ : z₀ ∈ V) :
    IsConnected (Δ.futSet b z₀ ε V) := by
  obtain ⟨z, hz, hzc⟩ := hP
  have hR := isFutureCone_timeCone (d := 2 + m) b
  -- a point of the sheet in the future of `z₀`
  have hc : ContinuousAt (fun s : ℝ => z₀ + s • (⟨z, hz⟩ : P)) 0 := by fun_prop
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), z₀ + s • (⟨z, hz⟩ : P) ∈ V := hc.eventually (by
    show V ∈ 𝓝 (z₀ + (0 : ℝ) • (⟨z, hz⟩ : P))
    rw [zero_smul, add_zero]; exact hVo.mem_nhds hz₀)
  obtain ⟨s, hsV, hs⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  set z₁ : P := z₀ + s • ⟨z, hz⟩ with hz₁
  have hz₁c : TimeCone b ((z₁ : 𝕄 (2 + m)) - (z₀ : 𝕄 (2 + m))) := by
    have e : (z₁ : 𝕄 (2 + m)) - (z₀ : 𝕄 (2 + m)) = s • z := by rw [hz₁]; simp
    rw [e]; exact hR.smul hs hzc
  have h0 : ((0 : ℂ), z₁) ∈ Δ.futSet b z₀ ε V := (mem_futSet_zero hε).2 ⟨hsV, hz₁c⟩
  refine ⟨⟨_, h0⟩, isPreconnected_of_forall ((0 : ℂ), z₁) fun q hq => ?_⟩
  -- the page of `q`, with the sheet
  have page : ∀ θ : ℝ, ∃ t ⊆ Δ.futSet b z₀ ε V, ((0 : ℂ), z₁) ∈ t ∧ IsPreconnected t ∧ (∀ z : P, ((0 : ℂ), z) ∈ Δ.futSet b z₀ ε V → ((0 : ℂ), z) ∈ t) ∧
      ∀ y : Ioi (0 : ℝ) × ℝ × P, y.2.1 = θ → cylProj P y ∈ Δ.futSet b z₀ ε V → cylProj P y ∈ t := fun θ => by
    have hK : Convex ℝ {p : ℝ × P | (0 ≤ p.1 ∧ p.1 < ε) ∧ p.2 ∈ V ∧ TimeCone b (((p.2 : 𝕄 (2 + m)) + p.1 • Δ.u θ) - (z₀ : 𝕄 (2 + m)))} := by
      have k1 : Convex ℝ {p : ℝ × P | 0 ≤ p.1 ∧ p.1 < ε} := (convex_Ico 0 ε).linear_preimage (LinearMap.fst ℝ ℝ P)
      have k2 : Convex ℝ {p : ℝ × P | p.2 ∈ V} := hVc.linear_preimage (LinearMap.snd ℝ ℝ P)
      exact k1.inter (k2.inter (convex_cone_page b z₀ θ))
    have hg : Continuous fun p : ℝ × P => (((p.1 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I), p.2) := by fun_prop
    refine ⟨_, ?_, ?_, hK.isPreconnected.image _ hg.continuousOn, fun z hz => ?_, fun y hy hyf => ?_⟩
    · rintro _ ⟨⟨r, z⟩, ⟨⟨hr0, hr⟩, hzV, hzc⟩, rfl⟩
      rcases hr0.eq_or_lt with h | h
      · have h' : r = 0 := h.symm
        subst h'
        have e : (((0 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I), z) = ((0 : ℂ), z) := by simp
        show (((0 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I), z) ∈ _
        rw [e]
        exact (mem_futSet_zero hε).2 ⟨hzV, by simpa using hzc⟩
      · exact mem_futSet_cylProj (y := (⟨r, h⟩, θ, z)).2 ⟨hr, hzV, hzc⟩
    · exact ⟨(0, z₁), ⟨⟨le_rfl, hε⟩, hsV, by simpa using hz₁c⟩, by simp⟩
    · obtain ⟨k1, k2⟩ := (mem_futSet_zero hε).1 hz
      exact ⟨(0, z), ⟨⟨le_rfl, hε⟩, k1, by simpa using k2⟩, by simp⟩
    · subst hy
      obtain ⟨k1, k2, k3⟩ := mem_futSet_cylProj.1 hyf
      exact ⟨((y.1 : ℝ), y.2.2), ⟨⟨(le_of_lt y.1.2), k1⟩, k2, k3⟩, rfl⟩
  by_cases h : q.1 = 0
  · obtain ⟨t, ht, k1, k2, k3, -⟩ := page 0
    have e : q = ((0 : ℂ), q.2) := Prod.ext h rfl
    exact ⟨t, ht, k1, by rw [e]; exact k3 _ (e ▸ hq), k2⟩
  · obtain ⟨y, rfl⟩ := exists_cylProj_eq h
    obtain ⟨t, ht, k1, k2, -, k3⟩ := page y.2.1
    exact ⟨t, ht, k1, k3 y rfl hq, k2⟩

end Count2

section Main

variable {m : ℕ} {P : Submodule ℝ (𝕄 (2 + m))} {L : Type} [TopologicalSpace L] [ChartedSpace (Dir P) L] [HasGroupoid L (gxGroupoid (fixer P) (Dir P))]
  {Δ : SheetDev P L} {z₀ : P} {ε : ℝ} {V : Set P}

/-- **The number of components is given by the type.** -/
theorem count_futSet (hP : finrank ℝ P = m + 1) (hL : IsCircle L) (Δ : SheetDev P L) (hε : 0 < ε) (hVo : IsOpen V) (hVc : Convex ℝ V) (hz₀ : z₀ ∈ V)
    {t : LinkType} (ht : t ∈ sheetClass hP hL) (b : Bool) :
    Nonempty (ConnectedComponents (Δ.futSet b z₀ ε V) ≃ Fin (if b then t.futureCount else t.pastCount)) := by
  obtain ⟨R, hR⟩ := exists_isSheetIso_line (L := L) hP hL
  letI := sheetCharts (Frame.std 2 m) (R.circle hL)
  have hP' : finrank ℝ ((Frame.std 2 m).leaf (ℝ ∙ (((R.circle hL).pt : HS 2) : 𝕄 2))) = m + 1 := by
    rw [Frame.finrank_leaf, finrank_span_singleton (raySphere_ne_zero _), add_comm]
  obtain ⟨Δ₀⟩ := (R.circle hL).nonempty_devData
  obtain ⟨I⟩ := hR.nonempty_iso hP' Δ (lineSheetDev (Frame.std 2 m) (R.circle hL) Δ₀)
  -- the count on the bisuspension
  have hcount : Nonempty (ConnectedComponents (Δ₀.hypPart b) ≃ Fin (if b then t.futureCount else t.pastCount)) := by
    rw [sheetClass_eq hP hL R] at ht
    have h1 := Δ₀.hypPart_count (R.circle hL).hasType_linkType
    have h2 : t.futureCount = (R.circle hL).linkType.futureCount ∧ t.pastCount = (R.circle hL).linkType.pastCount := by
      rcases ht with h | h
      · rw [h]; exact ⟨rfl, rfl⟩
      · rw [show t = _ from h]; exact LinkType.futureCount_antipode _
    rw [h2.1, h2.2]
    cases b
    · exact h1.2
    · exact h1.1
  have hpt : (R.circle hL).pt = R.p := rfl
  rcases lt_or_ge (𝐐 (((R.circle hL).pt : HS 2) : 𝕄 2)) 0 with hQ | hQ
  · -- time-like
    have hPc : ∃ z ∈ P, TimeCone b z := by
      have h1 : ∃ c : ℝ, TimeCone b (c • (((R.circle hL).pt : HS 2) : 𝕄 2)) := by
        rcases Causal.Flat.isFutureTimelike_or_neg hQ with h | h <;> cases b
        · exact ⟨-1, by show Causal.Flat.IsFutureTimelike (-_); rwa [neg_one_smul, neg_neg]⟩
        · exact ⟨1, by rw [one_smul]; exact h⟩
        · exact ⟨1, by rw [one_smul]; exact h⟩
        · exact ⟨-1, by show Causal.Flat.IsFutureTimelike _; rwa [neg_one_smul]⟩
      obtain ⟨c, hc⟩ := h1
      refine ⟨R.F (c • (((R.circle hL).pt : HS 2) : 𝕄 2), 0), ?_, (timeCone_frame_zero R.F).2 hc⟩
      have hm : c • (R.p : 𝕄 2) ∈ ℝ ∙ (R.p : 𝕄 2) := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      exact R.leaf_eq.le ((R.F.apply_mem_leaf (x := (c • (R.p : 𝕄 2), 0))).2 hm)
    obtain ⟨e₁⟩ := connectedComponents_equiv_fin_one (isConnected_futSet (Δ := Δ) (z₀ := z₀) hPc hε hVo hVc hz₀)
    obtain ⟨e₂⟩ := connectedComponents_equiv_fin_one (Δ₀.isConnected_hypPart_of_timelike hQ b)
    obtain ⟨e₃⟩ := hcount
    exact ⟨(e₁.trans e₂.symm).trans e₃⟩
  · have hPc : ∀ z ∈ P, ¬ TimeCone b z := fun z hz h => by
      rw [← R.leaf_eq] at hz
      obtain ⟨⟨a, w⟩, rfl⟩ := R.F.exists_apply_eq z
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (R.F.apply_mem_leaf.1 hz)
      have h1 := timeCone_frame R.F h
      have h2 : 𝐐 a < 0 := by
        cases b
        · have := h1.2; rwa [Causal.Flat.minkQ_neg] at this
        · exact h1.2
      have h3 : a = c • (R.p : 𝕄 2) := hc.symm
      rw [h3, Causal.Flat.minkQ_smul] at h2
      exact absurd h2 (not_lt.2 (mul_nonneg (sq_nonneg c) hQ))
    obtain ⟨e₁⟩ := components_futSet (Δ := Δ) (b := b) (z₀ := z₀) hPc hε hVo hVc hz₀ (Frame.std 2 m) hQ Δ₀ I
    obtain ⟨e₃⟩ := hcount
    exact ⟨e₁.trans e₃⟩

variable {M : Type*} [TopologicalSpace M] {S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) M} {φ : OpenPartialHomeomorph M (ℂ × P)}

/-- The open set `{|w| < ε} × V` contains the segments from `(0, z₀)` to its points, for `V` convex. -/
theorem pageSeg_mem (hVc : Convex ℝ V) (hz₀ : z₀ ∈ V) {q : ℂ × P} (hq : q ∈ Metric.ball (0 : ℂ) ε ×ˢ V) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    pageSeg z₀ q s ∈ Metric.ball (0 : ℂ) ε ×ˢ V := by
  refine ⟨?_, ?_⟩
  · have h1 : ‖q.1‖ < ε := mem_ball_zero_iff.1 hq.1
    rw [mem_ball_zero_iff]
    show ‖(s : ℂ) * q.1‖ < ε
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) h1
  · have := hVc hz₀ hq.2 (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
    have e : (1 - s) • z₀ + s • q.2 = z₀ + s • (q.2 - z₀) := by module
    rw [e] at this; exact this

/-- **The local future and the local past of a point of a sheet**, in every dimension `n + 1`, `n = 2 + m`. `x` is a singular point of a flat manifold, `φ` a
model at `x` over a circle `L`, `V` a convex open part of the sheet around the image `z₀` of `x`, such that `{|w| < ε} × V` is in the image
of `φ`, and `U` its preimage. The future of `x` in `U` is the set of the points whose developed values are in the future of `z₀`, the past the set of
those whose values are in its past; and their numbers of components are those of the type of `L`. -/
theorem local_future (hP : finrank ℝ P = m + 1) (hL : IsCircle L) (hφ : S.toChartStructure.IsIso Δ.model.toChartStructure φ) {x : M}
    (hx : x ∈ φ.source) (h0 : (φ x).1 = 0) (hs : x ∈ S.toChartStructure.sing) (hε : 0 < ε) (hVo : IsOpen V) (hVc : Convex ℝ V)
    (hz : (φ x).2 ∈ V) (hV : Metric.ball (0 : ℂ) ε ×ˢ V ⊆ φ.target) {t : LinkType} (ht : t ∈ sheetClass hP hL) :
    let U := φ.source ∩ φ ⁻¹' (Metric.ball (0 : ℂ) ε ×ˢ V)
    FutIn S Causal.Flat.IsFutureTimelike U x = {y | y ∈ U ∧ ∀ v, Δ.Val (φ y) v → Causal.Flat.IsFutureTimelike (v - ((φ x).2 : 𝕄 (2 + m)))} ∧
    PastIn S Causal.Flat.IsFutureTimelike U x = {y | y ∈ U ∧ ∀ v, Δ.Val (φ y) v → Causal.Flat.IsFutureTimelike (((φ x).2 : 𝕄 (2 + m)) - v)} ∧
    Nonempty (ConnectedComponents (FutIn S Causal.Flat.IsFutureTimelike U x) ≃ Fin t.futureCount) ∧
    Nonempty (ConnectedComponents (PastIn S Causal.Flat.IsFutureTimelike U x) ≃ Fin t.pastCount) := by
  intro U
  have hseg : ∀ q ∈ Metric.ball (0 : ℂ) ε ×ˢ V, ∀ s ∈ Icc (0 : ℝ) 1, pageSeg (φ x).2 q s ∈ Metric.ball (0 : ℂ) ε ×ˢ V :=
    fun q hq s hs => pageSeg_mem hVc hz hq hs
  have h1 := futIn_eq hP hL isFutureCone_timelike hφ hx h0 hs hV hseg
  have h2 := pastIn_eq' hP hL isFutureCone_timelike hφ hx h0 hs hV hseg
  have key : ∀ b : Bool, {y | y ∈ φ.source ∧ φ y ∈ Metric.ball (0 : ℂ) ε ×ˢ V ∧ ∀ v, Δ.Val (φ y) v → TimeCone b (v - ((φ x).2 : 𝕄 (2 + m)))} =
      φ.symm '' Δ.futSet b (φ x).2 ε V := fun b => by
    ext y
    constructor
    · rintro ⟨k1, k2, k3⟩
      exact ⟨φ y, ⟨k2, k3⟩, φ.left_inv k1⟩
    · rintro ⟨q, hq, rfl⟩
      have k := hV hq.1
      refine ⟨φ.map_target k, ?_, ?_⟩
      · rw [φ.right_inv k]; exact hq.1
      · rw [φ.right_inv k]; exact hq.2
  have hsub : ∀ b, Δ.futSet b (φ x).2 ε V ⊆ φ.target := fun b q hq => hV hq.1
  have h3 := h1.trans (key true)
  have h4 : PastIn S Causal.Flat.IsFutureTimelike U x = φ.symm '' Δ.futSet false (φ x).2 ε V := by
    rw [← key false]
    refine h2.trans (ext fun y => ?_)
    simp only [TimeCone, Bool.false_eq_true, if_false, neg_sub]
  refine ⟨h1.trans (ext fun y => (and_assoc).symm), h2.trans (ext fun y => (and_assoc).symm), ?_, ?_⟩
  · rw [h3]
    obtain ⟨e₁⟩ := nonempty_connectedComponents_image_symm φ (hsub true)
    obtain ⟨e₂⟩ := count_futSet hP hL Δ hε hVo hVc hz ht true
    exact ⟨e₁.trans e₂⟩
  · rw [h4]
    obtain ⟨e₁⟩ := nonempty_connectedComponents_image_symm φ (hsub false)
    obtain ⟨e₂⟩ := count_futSet hP hL Δ hε hVo hVc hz ht false
    exact ⟨e₁.trans e₂⟩

/-- **The numbers of futures and pasts of a point of a sheet of type `c`**: they are those of the type, in arbitrarily small neighbourhoods. -/
theorem HasSheetType.exists_nhds_count {x : M} {c : Set LinkType} (h : HasSheetType m (S := S) x c) {t : LinkType} (ht : t ∈ c) {N : Set M}
    (hN : N ∈ 𝓝 x) : ∃ U ⊆ N, IsOpen U ∧ x ∈ U ∧
      Nonempty (ConnectedComponents (FutIn S Causal.Flat.IsFutureTimelike U x) ≃ Fin t.futureCount) ∧
      Nonempty (ConnectedComponents (PastIn S Causal.Flat.IsFutureTimelike U x) ≃ Fin t.pastCount) := by
  obtain ⟨hs, P, hP, L, _, _, _, hL, Δ, φ, hx, h0, hφ, rfl⟩ := h
  have h1 : φ.target ∩ φ.symm ⁻¹' N ∈ 𝓝 (φ x) := inter_mem (φ.open_target.mem_nhds (φ.map_source hx))
    ((φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds (by rwa [φ.left_inv hx]))
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 h1
  have hA' : A ∈ 𝓝 (φ x).1 := hA
  rw [h0] at hA'
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA'
  obtain ⟨ρ, hρ, hρB⟩ := Metric.mem_nhds_iff.1 hB
  have hsub : Metric.ball (0 : ℂ) ε ×ˢ Metric.ball (φ x).2 ρ ⊆ φ.target ∩ φ.symm ⁻¹' N := (prod_mono hεA hρB).trans hAB
  obtain ⟨-, -, h2, h3⟩ := local_future hP hL hφ hx h0 hs hε Metric.isOpen_ball (convex_ball _ ρ) (Metric.mem_ball_self hρ)
    (hsub.trans inter_subset_left) ht
  refine ⟨_, fun y hy => ?_, φ.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball), ⟨hx, ?_⟩, h2, h3⟩
  · have := (hsub hy.2).2
    rwa [mem_preimage, φ.left_inv hy.1] at this
  · exact ⟨by rw [h0]; exact Metric.mem_ball_self hε, Metric.mem_ball_self hρ⟩

end Main

/-! ## 9. Misner -/

section Misner

/-- The unit vectors of `p^⊥` in the pages of a Misner circle: `a(s) p + r(s) w(s)`, `w` the lift, with `a` and `r > 0` continuous and of period `1`; in
one of the two senses, along the circle, their differences are future and time-like, near each parameter. -/
theorem exists_misner_vectors {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ₀ : C.DevData) (h : C.HasType .misner) :
    ∃ (a r : ℝ → ℝ) (κ : ℝ), Continuous a ∧ Continuous r ∧ (∀ s, 0 < r s) ∧ (∀ s, a (s + 1) = a s) ∧ (∀ s, r (s + 1) = r s) ∧ (κ = 1 ∨ κ = -1) ∧
      ∀ s, ∃ δ > 0, ∀ s₁ ∈ Ioo (s - δ) (s + δ), ∀ s₂ ∈ Ioo (s - δ) (s + δ), s₁ < s₂ →
        Causal.Flat.IsFutureTimelike ((a (κ * s₂) • (C.pt : 𝕄 2) + r (κ * s₂) • Δ₀.vlift (κ * s₂)) -
          (a (κ * s₁) • (C.pt : 𝕄 2) + r (κ * s₁) • Δ₀.vlift (κ * s₁))) := by
  have hp : C.pt ∈ HS.piece 2 .deSitter := by
    obtain ⟨θ, -, E', D', f, -, hr, -⟩ := id h
    exact HS.mem_piece_iff_region.2 hr
  have hQ : 0 < 𝐐 (C.pt : 𝕄 2) := hp
  have hQu := Δ₀.minkQ_uVec_pos_of_misner h
  obtain ⟨κ, hκ, hmono⟩ := exists_sign_strictMonoOn (GammaLinkCircle.DevData.continuous_aC hp hQu) (GammaLinkCircle.DevData.aC_locally_injOn hp hQu)
  let l : ℝ → ℝ := fun s => (√(𝐐 (Δ₀.uVec s)))⁻¹
  have hl : Continuous l := (Real.continuous_sqrt.comp (Causal.Flat.continuous_minkQ.comp GammaLinkCircle.DevData.continuous_uVec)).inv₀
    fun s => (Real.sqrt_pos.2 (hQu s)).ne'
  have hl0 : ∀ s, 0 < l s := fun s => inv_pos.2 (Real.sqrt_pos.2 (hQu s))
  have hl1 : ∀ s, l (s + 1) = l s := fun s => by
    simp only [l]; rw [GammaLinkCircle.DevData.uVec_add_one, Causal.Flat.lorentz.minkQ_apply (Δ₀.hol : lorentz 2).2]
  have hB : ∀ s, 𝐁 (C.pt : 𝕄 2) (Δ₀.vlift (s + 1)) = 𝐁 (C.pt : 𝕄 2) (Δ₀.vlift s) := fun s => by
    rw [Δ₀.vlift_add_one]
    have h1 : ((Δ₀.hol : lorentz 2) : 𝕄 2 ≃ₗ[ℝ] 𝕄 2) (C.pt : 𝕄 2) = C.pt := Δ₀.hol.2
    conv_lhs => rw [← h1]
    exact Causal.Flat.lorentz.minkB_apply (Δ₀.hol : lorentz 2).2 _ _
  have hw : ∀ s, (-(l s * 𝐁 (C.pt : 𝕄 2) (Δ₀.vlift s))) • (C.pt : 𝕄 2) + (l s * 𝐐 (C.pt : 𝕄 2)) • Δ₀.vlift s = dsHat (Δ₀.yPt s) := fun s => by
    rw [GammaLinkCircle.DevData.dsHat_yPt hp hQu, GammaLinkCircle.DevData.uHat, GammaLinkCircle.DevData.uVec, perpLin_apply]
    show _ = l s • _
    module
  refine ⟨fun s => -(l s * 𝐁 (C.pt : 𝕄 2) (Δ₀.vlift s)), fun s => l s * 𝐐 (C.pt : 𝕄 2), κ, ?_, hl.mul continuous_const, fun s => mul_pos (hl0 s) hQ,
    fun s => by beta_reduce; rw [hl1, hB], fun s => by beta_reduce; rw [hl1], hκ, fun s => ?_⟩
  · have h1 : Continuous fun s => 𝐁 (C.pt : 𝕄 2) (Δ₀.vlift s) := by
      have := Δ₀.continuous_vlift
      unfold Causal.Flat.minkB; fun_prop
    exact (hl.mul h1).neg
  · obtain ⟨δ, hδ, hm⟩ := hmono s
    refine ⟨δ, hδ, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
    rw [hw, hw]
    exact (Δ₀.dsLt_yPt hp hQu (hm h₁ h₂ h12)).2.2

variable {m : ℕ} {M : Type*} [TopologicalSpace M] {S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) M}

theorem exists_closed_line {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ₀ : C.DevData) (hm : C.HasType .misner) (F : Frame 2 m) :
    letI := sheetCharts F C
    ∀ {φ : OpenPartialHomeomorph M (ℂ × F.leaf (ℝ ∙ (C.pt : 𝕄 2)))}, S.toChartStructure.IsIso (lineSheetDev F C Δ₀).model.toChartStructure φ →
      ∀ {x : M}, x ∈ φ.source → (φ x).1 = 0 → x ∈ S.toChartStructure.sing → ∀ {U : Set M}, U ∈ 𝓝 x →
        ∃ γ : ℝ → M, IsFlatCurve S Causal.Flat.IsFutureTimelike γ ∧ γ 0 = γ 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U ∧ γ s ∉ S.toChartStructure.sing := by
  letI := sheetCharts F C
  intro φ hφ x hx h0 hs U hU
  have hax := sing_iff_of_isIso hφ hx h0 hs
  obtain ⟨a, r, κ, hac, hrc, hr0, ha1, hr1, hκ, hw⟩ := exists_misner_vectors Δ₀ hm
  set z₀ := (φ x).2 with hz₀
  have hxe : φ x = ((0 : ℂ), z₀) := Prod.ext h0 rfl
  have hpm : F ((C.pt : 𝕄 2), 0) ∈ F.leaf (ℝ ∙ (C.pt : 𝕄 2)) := (F.apply_mem_leaf (x := ((C.pt : 𝕄 2), 0))).2 (Submodule.mem_span_singleton_self _)
  let p : F.leaf (ℝ ∙ (C.pt : 𝕄 2)) := ⟨F ((C.pt : 𝕄 2), 0), hpm⟩
  -- the curve at the scale `η`, in the cylinder
  let Y : Ioi (0 : ℝ) → ℝ → Ioi (0 : ℝ) × ℝ × F.leaf (ℝ ∙ (C.pt : 𝕄 2)) := fun η s =>
    (⟨η * r (κ * s), mul_pos η.2 (hr0 _)⟩, κ * s, z₀ + ((η : ℝ) * a (κ * s)) • p)
  have hYc : ∀ η, Continuous (Y η) := fun η =>
    (Continuous.subtype_mk (by fun_prop) _).prodMk ((continuous_const_mul κ).prodMk (by fun_prop))
  have hYp : ∀ η, cylProj _ (Y η 0) = cylProj _ (Y η 1) := fun η => by
    rcases hκ with rfl | rfl
    · refine cylProj_eq_iff.2 ⟨1, ?_⟩
      have e1 : r (1 * 1) = r (1 * 0) := by simpa using hr1 0
      have e2 : a (1 * 1) = a (1 * 0) := by simpa using ha1 0
      simp only [Y, cylShift, e1, e2]; norm_num
    · refine cylProj_eq_iff.2 ⟨-1, ?_⟩
      have e1 : r (-1 * 1) = r (-1 * 0) := by simpa using (hr1 (-1)).symm
      have e2 : a (-1 * 1) = a (-1 * 0) := by simpa using (ha1 (-1)).symm
      simp only [Y, cylShift, e1, e2]; norm_num
  have hval : ∀ η s, leafDev _ (lineSheetDev F C Δ₀).u (Y η s) =
      (z₀ : 𝕄 (2 + m)) + (η : ℝ) • F (a (κ * s) • (C.pt : 𝕄 2) + r (κ * s) • Δ₀.vlift (κ * s), 0) := fun η s => by
    have e : F (a (κ * s) • (C.pt : 𝕄 2) + r (κ * s) • Δ₀.vlift (κ * s), 0) =
        a (κ * s) • F ((C.pt : 𝕄 2), 0) + r (κ * s) • F (Δ₀.vlift (κ * s), 0) := by
      rw [← F.smul_fst, ← F.smul_fst, ← F.add_apply]; congr 1; exact Prod.ext rfl (add_zero _).symm
    rw [e, smul_add, smul_smul, smul_smul, ← add_assoc]
    rfl
  -- for `η` small the curve is in the image of `U`
  have hN : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 ((0 : ℂ), z₀) := by
    rw [← hxe]
    exact inter_mem (φ.open_target.mem_nhds (φ.map_source hx))
      ((φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds (by rwa [φ.left_inv hx]))
  have hG : Continuous fun q : ℝ × ℝ => ((((q.1 * r (κ * q.2) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * (κ * q.2) : ℝ) * Complex.I),
      z₀ + (q.1 * a (κ * q.2)) • p) : ℂ × F.leaf (ℝ ∙ (C.pt : 𝕄 2))) := by fun_prop
  obtain ⟨η, hη, hηU⟩ : ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Icc (0 : ℝ) 1, ((((η * r (κ * s) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * (κ * s) : ℝ) * Complex.I),
      z₀ + (η * a (κ * s)) • p) : ℂ × F.leaf (ℝ ∙ (C.pt : 𝕄 2))) ∈ φ.target ∩ φ.symm ⁻¹' U := by
    have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ((((η * r (κ * s) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * (κ * s) : ℝ) * Complex.I),
        z₀ + (η * a (κ * s)) • p) : ℂ × F.leaf (ℝ ∙ (C.pt : 𝕄 2))) ∈ φ.target ∩ φ.symm ⁻¹' U := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
      refine hG.continuousAt.eventually ?_
      have e : ((((0 : ℝ) * r (κ * s) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * (κ * s) : ℝ) * Complex.I), z₀ + ((0 : ℝ) * a (κ * s)) • p) =
          ((0 : ℂ), z₀) := by simp
      show _ ∈ 𝓝 (((((0 : ℝ) * r (κ * s) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * (κ * s) : ℝ) * Complex.I), z₀ + ((0 : ℝ) * a (κ * s)) • p))
      rw [e]; exact hN
    obtain ⟨η, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨η, h3, h2⟩
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, cylProj _ (Y ⟨η, hη⟩ s) ∈ φ.target ∩ φ.symm ⁻¹' U := hηU
  have hγc : ContinuousOn (fun s => φ.symm (cylProj _ (Y ⟨η, hη⟩ s))) (Icc 0 1) :=
    φ.continuousOn_symm.comp (isLocalHomeomorph_cylProj.continuous.comp (hYc _)).continuousOn fun s hs => (hmem s hs).1
  have hreg : ∀ s ∈ Icc (0 : ℝ) 1, φ.symm (cylProj _ (Y ⟨η, hη⟩ s)) ∉ S.toChartStructure.sing := fun s hs h => by
    have h1 := (hax _ (φ.map_target (hmem s hs).1)).2 h
    rw [φ.right_inv (hmem s hs).1] at h1
    exact cylProj_fst_ne_zero _ h1
  refine ⟨fun s => φ.symm (cylProj _ (Y ⟨η, hη⟩ s)), ⟨hγc, fun s hs => ⟨fun _ => ?_, fun h => absurd h (hreg s hs)⟩⟩, by simp only [hYp],
    fun s hs => ⟨(hmem s hs).2, hreg s hs⟩⟩
  obtain ⟨δ, hδ, hw⟩ := hw s
  refine regClause_of_cyl isFutureCone_timelike hφ hax hγc hs (φ.map_target (hmem s hs).1) (y := Y ⟨η, hη⟩) (hYc _).continuousWithinAt hδ
    (fun u hu => φ.right_inv (hmem u hu.2).1) fun u hu w hw' huw => ?_
  rw [hval, hval, add_sub_add_left_eq_sub, ← smul_sub]
  refine isFutureCone_timelike.smul hη ?_
  have h1 := hw u hu.1 w hw'.1 huw
  have e : ∀ v v' : 𝕄 2, F (v, 0) - F (v', 0) = F (v - v', 0) := fun v v' => by
    rw [← map_sub F.toEquiv]; congr 1; exact Prod.ext rfl (sub_zero _)
  rw [e]
  exact (timeCone_frame_zero (b := true) F).2 h1

/-- **Near a point of a sheet of Misner type there are closed future curves**, in every dimension, in each neighbourhood; they are made of regular points. -/
theorem HasSheetType.exists_closed_of_misner {x : M} {c : Set LinkType} (h : HasSheetType m (S := S) x c) (hc : LinkType.misner ∈ c) {U : Set M}
    (hU : U ∈ 𝓝 x) : ∃ γ : ℝ → M, IsFlatCurve S Causal.Flat.IsFutureTimelike γ ∧ γ 0 = γ 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U ∧ γ s ∉ S.toChartStructure.sing := by
  obtain ⟨hs, P, hP, L, _, _, _, hL, Δ, φ₀, hx₀, h00, hφ₀, rfl⟩ := h
  -- a model along a line times `ℝᵐ`
  obtain ⟨R, hR⟩ := exists_isSheetIso_line (L := L) hP hL
  have hm : (R.circle hL).HasType .misner := by
    rw [sheetClass_eq hP hL R] at hc
    have h1 := (R.circle hL).hasType_linkType
    rcases hc with h | h
    · rwa [← h] at h1
    · have h2 := congrArg LinkType.antipode (show LinkType.misner = _ from h)
      rw [LinkType.antipode_antipode] at h2
      rw [← h2] at h1; exact h1
  have hP' : finrank ℝ ((Frame.std 2 m).leaf (ℝ ∙ (((R.circle hL).pt : HS 2) : 𝕄 2))) = m + 1 := by
    rw [Frame.finrank_leaf, finrank_span_singleton (raySphere_ne_zero _), add_comm]
  obtain ⟨Δ₀⟩ := (R.circle hL).nonempty_devData
  letI := sheetCharts (Frame.std 2 m) (R.circle hL)
  obtain ⟨I⟩ := hR.nonempty_iso hP' Δ (lineSheetDev (Frame.std 2 m) (R.circle hL) Δ₀)
  obtain ⟨Ψ, -, hΨ, hΨ', -⟩ := I.exists_model_iso hP'
  exact exists_closed_line (S := S) Δ₀ hm (Frame.std 2 m) (hφ₀.trans (isIso_of_isAEMorphismOf hΨ')) (by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx₀, trivial⟩)
    ((hΨ _).2 h00) hs hU

end Misner

/-- **The table**: one future and one past for a massive particle; `m` and `m` for a sheet which is not time-like, with `m` turns; one future and no past for a
beginning; no future and one past for an end; none for Misner. (A light-like circle of degree `0` is of type `cuspidal` or `extremeBTZ` according to the
side of `p`, and `{t, t⁻}` contains both names.) -/
theorem futureCount_table (b s : Bool) (α : ℝ) (k : ℕ) :
    ((LinkType.timelike b α).futureCount = 1 ∧ (LinkType.timelike b α).pastCount = 1) ∧
    ((LinkType.spacelike s (2 * k)).futureCount = k ∧ (LinkType.spacelike s (2 * k)).pastCount = k) ∧
    ((LinkType.lightlike b s (2 * k)).futureCount = k ∧ (LinkType.lightlike b s (2 * k)).pastCount = k) ∧
    ((LinkType.trivialHolonomy (2 * k)).futureCount = k ∧ (LinkType.trivialHolonomy (2 * k)).pastCount = k) ∧
    (LinkType.btzPast.futureCount = 1 ∧ LinkType.btzPast.pastCount = 0) ∧ (LinkType.btzFuture.futureCount = 0 ∧ LinkType.btzFuture.pastCount = 1) ∧
    (LinkType.misner.futureCount = 0 ∧ LinkType.misner.pastCount = 0) ∧
    ((LinkType.extremeBTZ b).futureCount, (LinkType.extremeBTZ b).pastCount) = (if b then (0, 1) else (1, 0)) := by
  cases b <;> simp [LinkType.futureCount, LinkType.pastCount, LinkType.toLine, LineType.futureCount, LineType.pastCount]

/-! ## 10. Instances, in every dimension -/

section Instances

open scoped Real

/-- **The string of angle `α ≠ 2π`**, `𝔼_α × ℝᵐ`: each of its singular points has arbitrarily small neighbourhoods in which its future and its past are
connected, and not empty. -/
theorem string_local_future {α : ℝ} (h : 0 < α) (h2 : α ≠ 2 * π) (m : ℕ) {x : MassModel α × EuclideanSpace ℝ (Fin m)}
    (hx : letI := stringStructure h m; x ∈ Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (MassModel α × EuclideanSpace ℝ (Fin m)))
    {N : Set (MassModel α × EuclideanSpace ℝ (Fin m))} (hN : N ∈ 𝓝 x) :
    ∃ U ⊆ N, IsOpen U ∧ x ∈ U ∧ IsConnected (FutIn (stringStructure h m) Causal.Flat.IsFutureTimelike U x) ∧
      IsConnected (PastIn (stringStructure h m) Causal.Flat.IsFutureTimelike U x) := by
  have h3 := (string_hasSheetType_iff h h2 m hx {.timelike true α, .timelike false α}).2 rfl
  obtain ⟨U, hU, hUo, hxU, h4, h5⟩ := h3.exists_nhds_count (Or.inl rfl) hN
  exact ⟨U, hU, hUo, hxU, isConnected_of_equiv_fin_one h4, isConnected_of_equiv_fin_one h5⟩

/-- **There are sheets of Misner type in every dimension**: at each of their points there are closed future curves as near as one wants, and there are
arbitrarily small neighbourhoods in which the point has no future and no past. -/
theorem exists_misner_sheet (m : ℕ) : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L)
    (S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) (ℂ × (Frame.std 2 m).leaf (ℝ ∙ (C.pt : 𝕄 2)))), ∀ v, HasSheetType m (S := S) ((0 : ℂ), v) {.misner} ∧
      ∀ N ∈ 𝓝 ((0 : ℂ), v), (∃ γ : ℝ → _, IsFlatCurve S Causal.Flat.IsFutureTimelike γ ∧ γ 0 = γ 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ N) ∧
        ∃ U ⊆ N, IsOpen U ∧ ((0 : ℂ), v) ∈ U ∧ FutIn S Causal.Flat.IsFutureTimelike U ((0 : ℂ), v) = ∅ ∧
          PastIn S Causal.Flat.IsFutureTimelike U ((0 : ℂ), v) = ∅ := by
  obtain ⟨L, _, C, Δ₀, hC, -⟩ := exists_misner_futpast
  have ht : C.linkType = .misner := GammaLinkCircle.hasType_iff.1 hC
  have hp : C.pt ∈ HS.piece 2 .deSitter := by
    obtain ⟨θ, -, E', D', f, -, hr, -⟩ := id hC
    exact HS.mem_piece_iff_region.2 hr
  have hA : Δ₀.hol ≠ 1 := Δ₀.hol_ne_one_of_degree_eq_zero (by rw [ht]; rfl) (not_lt.2 (le_of_lt hp))
  have hcl : C.linkType.antiClass = {.misner} := by
    rw [ht]; exact pair_eq_singleton _
  letI := sheetCharts (Frame.std 2 m) C
  refine ⟨L, inferInstance, C, (lineSheetDev (Frame.std 2 m) C Δ₀).model, fun v => ?_⟩
  have h1 := hasSheetType_line (Frame.std 2 m) C Δ₀ hA v
  rw [hcl] at h1
  refine ⟨h1, fun N hN => ⟨?_, ?_⟩⟩
  · obtain ⟨γ, h2, h3, h4⟩ := h1.exists_closed_of_misner rfl hN
    exact ⟨γ, h2, h3, fun s hs => (h4 s hs).1⟩
  · obtain ⟨U, hU, hUo, hxU, h4, h5⟩ := h1.exists_nhds_count rfl hN
    exact ⟨U, hU, hUo, hxU, eq_empty_of_equiv_fin_zero h4, eq_empty_of_equiv_fin_zero h5⟩

end Instances

end GX.Leaf
