import GX.BBS.CauchyPrinted
import GX.BBS.GHNonGH
import GX.Lorentz.LineStaticDevRel

/-!
# BBS § 6.4, the word « inextendible »: for κ ≤ 0, lean-causal's inextensible curves are the maximal causal curves of record, so the printed Cauchy surfaces are defined by the curves of record alone

Target `T-bbs-inextensible-curves` (`roadmap/roadmap.toml`). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.2450–2466; the causal curves through singular points are
those of l.1032–1033. Imports the strict `GX.BBS.CauchyPrinted`, `GX.BBS.GHNonGH`,
`GX.Lorentz.LineStaticDevRel`. 0 `sorry`, standard axioms only. No label is marked here: the
definitions of record and their marks are in `GX.BBS.CauchySurface`. The proof of § 2–4 was first
written in the audit of `T-bbs-cauchy-printed`
(`lean-gx/campaign/T-bbs-cauchy-printed/AUDIT-1.json`).

> A space-like surface $S$ is a Cauchy surface if it is acausal and intersects every inextendible
> causal curve in $M$. (l.2451)

> A singular AdS spacetime is globally hyperbolic if it admits a Cauchy surface. (l.2465)

> Hence, we can extend the notion of causal curves, allowing them to cross an interaction or a
> space-like singular line, or to go for a while along a time-like or a light-like singular line.
> (l.1032–1033)

## Main declarations

`A` is a singular κ-structure on `M`; « causal curve of record » is `A.IsCurve (KLe κ)` (FutPast), a
map read on `[0, 1]`; SCOPE (b) for the interactions.

* **Definitions** (every `κ`; no Causality in them). `IsCausalCurveOver A I c`: `I` is a non-empty
  interval of `ℝ`, and on every segment `[a, b]` of `I`, `a < b`, the map `c`, reparametrised by
  `[0, 1]`, is a causal curve of record. `StrictlyExtends A I c I' c'`: `c'` is one over `I'`,
  `c = c' ∘ φ` on `I` for a strictly increasing `φ` from `I` onto a sub-interval of `I'`, and `c'`
  takes on `I'` a value which `c` does not take on `I`. `IsMaximalCausalCurve A I c`:
  `IsCausalCurveOver A I c`, and nothing strictly extends `(I, c)`. `IsCauchySurfaceOfCurves A S`: a
  space-like surface, acausal, which intersects every maximal causal curve of record.
* **The interval `I`** may be of any kind. Over `[0, 1]` these are the causal curves of record
  (`isCausalCurveOver_Icc_iff`); over a point every map is one (`isCausalCurveOver_singleton`).
* **Over `[0, 1]`** `isCurve_iff_curveOn` (every `κ`; `R` invariant, transitive near the diagonal,
  reflexive on `X_κ`): `A.IsCurve R c` iff `c` is a lean-causal curve over `[0, 1]` for the chains of
  `R`-curves of record. From right to left, at a regular point `exists_opens_rel_of_isCurve`, at a
  point of a singular line, of any kind and any link, `exists_nhds_devRel_of_isCurve`: a curve inside
  a small neighbourhood has `R`-related ends; at an interaction `A.IsCurve R` asks continuity only.
* **The comparison**, `κ ≤ 0`, `C.toPrecausality = A.precausality`, no hypothesis on the singular
  points of `A`: `causalCurveIn_iff` (`C.CausalCurveIn ⊤ I c ↔ IsCausalCurveOver A I c`),
  `strictlyExtends_iff`, `inextensible_iff` (`C.Inextensible ⊤ I c ↔ IsMaximalCausalCurve A I c`),
  `inextensible_iff_of_isCausalCurveOver` (`c` a causal curve of record over `I`: inextensible iff no
  causal curve of record strictly extends it).
* **The printed definitions.** `isCauchySurfacePrinted_iff`, same hypotheses:
  `A.IsCauchySurfacePrinted C S ↔ IsCauchySurfaceOfCurves A S`. `isCauchySurfaceFor_iff`, with no
  interaction: `A.IsCauchySurfaceFor C S ↔ IsCauchySurfaceOfCurves A S`.
  `isGloballyHyperbolic_iff_curves` (`κ = −1`, `A` a particle structure):
  `A.IsGloballyHyperbolic ↔ ∃ S, IsCauchySurfaceOfCurves A S`.
* **Existence** `IsCausalCurveOver.exists_maximal` (`κ ≤ 0`, some `C` extending `A.precausality`, `M`
  T1 and second countable): every causal curve of record over `I` is contained in a maximal one, up to
  a non-decreasing reparametrisation.
* **Instance** `exists_isCauchySurfaceOfCurves_instance`: the static particle domain, `κ = −1`, a
  singular point `x` on the surface, a maximal causal curve of record through `x` and through a
  regular point. **An interaction** `onePoint_isCauchySurfaceOfCurves`: on one point,
  `isCauchySurfaceFor_iff` fails without « no interaction ».

## Hypothesis checklist

| BBS / target | here |
|---|---|
| `κ ≤ 0` | ✓ carried; ⚠ weakened in `isCurve_iff_curveOn`: every `κ`, for `R` invariant, transitive near the diagonal and reflexive on `X_κ` |
| « `C` a Causality with `C.toPrecausality = A.precausality` » | ✓ carried; not in `isCurve_iff_curveOn`, nor in the statement of `isGloballyHyperbolic_iff_curves` |
| « `A` a singular κ-structure » | ✓ no hypothesis on `A`, except « no interaction » in `isCauchySurfaceFor_iff` and `A.IsParticleStructure` in `isGloballyHyperbolic_iff_curves` (§ 6, l.2276–2277: any cone angle, so wider than « massive particules ») |
| « a causal curve of record on every segment of `I` » | ✓ `IsCausalCurveOver`, with « `I` is a non-empty interval », which lean-causal's `CausalCurveIn` asks too |
| « no causal curve of record strictly extends `c` » | ✓ `StrictlyExtends`, the clauses of lean-causal's; `C.Inextensible` also asks that `c` be a causal curve, and so does `IsMaximalCausalCurve` |
| « space-like surface », « acausal » (l.2451) | ✓ `A.IsSpacelikeSurface`, `A.IsAcausal`, unchanged |

## SCOPE (disclosed)

* **(a) The reading that stays.** The paper does not define « inextendible ». That it means « no
  causal curve strictly extends it », with a reparametrisation `φ` allowed and a new value asked, is
  DEC-269 (a), through lean-causal's definition. What is proved here is that the curves in it are the
  causal curves of record. The usual wording « without end point in `M` » is not compared with it: under
  causality hypotheses, and when the end point has a past (a future), lean-causal extends a curve with a
  first point (`extensible_of_isLeast`), a last point (`extensible_of_isGreatest`) or a limit at an open
  first end (`extensible_of_tendsto`). « Smooth » is `C¹` (`IsSpacelikeC1`, DEC-257).
* **(b) Interactions.** `A.IsCurve` asks only continuity at an interaction (DEC-255 (a)), and
  `A.precausality` is made of these curves. « Of record » is used in this sense here, as in
  `GX.BBS.CauchyPrinted`. DEC-269 (c) adds a clause at the interactions (`IsCurveV`), which is not
  treated; the two agree for a curve which meets no interaction
  (`GX.SingularChartStructure.isCurveV_iff_of_not_interaction`), so for every curve in § 6 of BBS. The
  only instance here with an interaction is the one-point structure: whether some `C` extends the
  precausality of a structure with a non-isolated interaction is not treated.
* **(c) `κ > 0`.** That `KLe κ` is transitive near the diagonal is in the library for `κ ≤ 0` only.
* **(d) Time-like curves** are not compared: `KLt κ` is not reflexive on `X_κ`, and
  `isCurve_iff_curveOn` asks it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.CauchyPrinted`.
-/

noncomputable section

open Set Filter Topology Relation

namespace GX.InextensibleCurves

open GX.SingularChartStructure GX.GammaLinkCircle.DevData GX.CauchyPrinted

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Propagation along `[0, 1]` -/

/-- **Propagation**: a property of the parameters which holds at `0`, and which near every `t`
passes from the earlier parameters to `t` and from `t` to the later ones, holds at `1`. -/
theorem propagate {P : ℝ → Prop} (h0 : P 0)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ s ∈ parWin t ε,
      (s < t → P s → P t) ∧ (t < s → P t → P s)) : P 1 := by
  -- `t` is the supremum of the parameters up to which `P` holds
  set S := {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ∀ s ∈ Icc 0 t, P s}
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, fun s hs => by rwa [le_antisymm hs.2 hs.1]⟩
  have hb : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  set t := sSup S
  have ht0 : 0 ≤ t := le_csSup hb hS0
  have ht1 : t ≤ 1 := csSup_le ⟨0, hS0⟩ fun t ht => ht.1.2
  obtain ⟨ε, hε, hw⟩ := hs t ⟨ht0, ht1⟩
  have hbelow : ∀ r ∈ Icc 0 t, r < t → P r := fun r hr h => by
    obtain ⟨s, hsS, hrs⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ h
    exact hsS.2 r ⟨hr.1, hrs.le⟩
  have hPt : P t := by
    rcases ht0.eq_or_lt with h | h
    · rwa [← h]
    · have h1 : max 0 (t - ε / 2) < t := max_lt h (by linarith)
      have h2 := le_max_left 0 (t - ε / 2)
      have h3 := le_max_right 0 (t - ε / 2)
      exact (hw _ ⟨⟨by linarith, by linarith⟩, h2, h1.le.trans ht1⟩).1 h1 (hbelow _ ⟨h2, h1.le⟩ h1)
  rcases ht1.eq_or_lt with h | h
  · rwa [← h]
  · exfalso
    have hut : t < min (t + ε / 2) 1 := lt_min (by linarith) h
    have hu1 : min (t + ε / 2) 1 ≤ 1 := min_le_right _ _
    have hue : min (t + ε / 2) 1 ≤ t + ε / 2 := min_le_left _ _
    refine absurd (le_csSup hb (?_ : min (t + ε / 2) 1 ∈ S)) (not_le.2 hut)
    refine ⟨⟨by linarith, hu1⟩, fun r hr => ?_⟩
    rcases lt_trichotomy r t with h' | rfl | h'
    · exact hbelow r ⟨hr.1, h'.le⟩ h'
    · exact hPt
    · exact (hw r ⟨⟨by linarith, by linarith [hr.2]⟩, hr.1, hr.2.trans hu1⟩).2 h' hPt

/-- Near a parameter `t` of `[0, 1]`, a function continuous on `[0, 1]` stays in a given
neighbourhood of its value: the window form. -/
theorem exists_parWin {X : Type*} [TopologicalSpace X] {f : ℝ → X} {t : ℝ}
    (hf : ContinuousWithinAt f (Icc 0 1) t) {V : Set X} (hV : V ∈ 𝓝 (f t)) :
    ∃ δ > 0, ∀ s ∈ parWin t δ, f s ∈ V := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hf.preimage_mem_nhdsWithin hV)
  refine ⟨δ, hδ, fun s hs => hball ⟨?_, hs.2⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩

theorem parWin_mono {t ε δ : ℝ} (h : ε ≤ δ) : parWin t ε ⊆ parWin t δ := fun _ hs =>
  ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩, hs.2⟩

theorem self_mem_parWin {t ε : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) : t ∈ parWin t ε :=
  ⟨⟨by linarith, by linarith⟩, ht⟩

/-! ## 2. A curve near a point of a singular line -/

section Model

variable {κ : ℝ} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- The action of `B ∈ Γ_p` on the ambient space of `X_κ`. -/
local notation "act" B => kLin (((B : GammaP _) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)

/-- **Two developed values of one point differ by an element of `Γ_p`** (every `κ`). -/
theorem exists_gammaP_of_isDevVal (Δ : C.DevData) {y : Susp (BiSusp L)} {q q' : KAmb 2}
    (h : Δ.IsDevVal κ y q) (h' : Δ.IsDevVal κ y q') : ∃ g : GammaP C.pt, q' = (act g) q := by
  rcases h with ⟨hn, e, he, hy, rfl⟩ | ⟨hs, rfl⟩
  · rcases h' with ⟨-, e', he', hy', rfl⟩ | ⟨hs, -⟩
    · exact Δ.exists_gammaP_of_mem_atlas he he' hy hy'
    · exact absurd hs hn
  · rcases h' with ⟨hn, -⟩ | ⟨-, rfl⟩
    · exact absurd hs hn
    · exact ⟨1, (kLin_lineVal κ 1 y).symm⟩

/-- `y₁` and `y₂` have `R`-related developed values which one `B ∈ Γ_p` brings into `N`. -/
def RelIn (Δ : C.DevData) (κ : ℝ) (R : KAmb 2 → KAmb 2 → Prop) (N : Set (KAmb 2))
    (y₁ y₂ : Susp (BiSusp L)) : Prop :=
  ∃ q₁ q₂, Δ.IsDevVal κ y₁ q₁ ∧ Δ.IsDevVal κ y₂ q₂ ∧ R q₁ q₂ ∧
    ∃ B : GammaP C.pt, (act B) q₁ ∈ N ∧ (act B) q₂ ∈ N

/-- `R` is transitive on `N ∩ X_κ`. -/
def TransOn (κ : ℝ) (R : KAmb 2 → KAmb 2 → Prop) (N : Set (KAmb 2)) : Prop :=
  ∀ a ∈ N ∩ kModel κ 2, ∀ b ∈ N ∩ kModel κ 2, ∀ c ∈ N ∩ kModel κ 2, R a b → R b c → R a c

/-- **One step**: `q₀ ∈ N` is fixed by `Γ_p` and `R`-related to every developed value of `y₁`; if
`RelIn R N y₁ y₂`, then `q₀` is `R`-related to every developed value of `y₂`. `R` is `Γ_p`-invariant
on `X_κ` and transitive on `N ∩ X_κ`. The hypotheses pass to `fun a b => R b a`. -/
theorem RelIn.step {Δ : C.DevData} {R : KAmb 2 → KAmb 2 → Prop}
    (hR : ∀ (B : GammaP C.pt), ∀ a ∈ kModel κ 2, ∀ b ∈ kModel κ 2, R ((act B) a) ((act B) b) ↔ R a b)
    {N : Set (KAmb 2)} (hN : TransOn κ R N) {q₀ : KAmb 2} (hm : q₀ ∈ kModel κ 2) (h0 : q₀ ∈ N)
    (hfix : ∀ B : GammaP C.pt, (act B) q₀ = q₀) {y₁ y₂ : Susp (BiSusp L)}
    (h : RelIn Δ κ R N y₁ y₂) (hP : ∀ q, Δ.IsDevVal κ y₁ q → R q₀ q) :
    ∀ q, Δ.IsDevVal κ y₂ q → R q₀ q := by
  intro q hq
  obtain ⟨q₁, q₂, h₁, h₂, h12, B, hB₁, hB₂⟩ := h
  have hmem : ∀ {q}, q ∈ kModel κ 2 → (act B) q ∈ kModel κ 2 := fun hq =>
    kGroup_mem_kModel (kLinGroup κ 2 (B : Causal.Flat.lorentz 2)).2 hq
  have m₁ := (IsDevVal.mem Δ h₁).1
  have m₂ := (IsDevVal.mem Δ h₂).1
  -- transitivity at `q₀`, `B q₁`, `B q₂`
  have k₁ : R q₀ ((act B) q₁) := by simpa only [hfix] using (hR B _ hm _ m₁).2 (hP q₁ h₁)
  have k₂ : R q₀ ((act B) q₂) :=
    hN _ ⟨h0, hm⟩ _ ⟨hB₁, hmem m₁⟩ _ ⟨hB₂, hmem m₂⟩ k₁ ((hR B _ m₁ _ m₂).2 h12)
  have k₃ : R q₀ q₂ := (hR B _ hm _ m₂).1 (by rwa [hfix])
  -- the other developed values of `y₂` are the `g q₂`
  obtain ⟨g, rfl⟩ := exists_gammaP_of_isDevVal Δ h₂ hq
  simpa only [hfix] using (hR g _ hm _ m₂).2 k₃

/-- **Near every parameter, an `R`-curve of `e(𝔢(L))` relates the parameter to its neighbours in
`N`**, if `N` is open and every developed value along the curve is brought into `N` by `Γ_p`. -/
theorem exists_window_relIn (Δ : C.DevData) {R : KAmb 2 → KAmb 2 → Prop} {N : Set (KAmb 2)}
    (hNo : IsOpen N) {γ : ℝ → Susp (BiSusp L)} (hγ : Δ.IsCurve κ R γ)
    (hV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, Δ.IsDevVal κ (γ s) q → ∃ B : GammaP C.pt, (act B) q ∈ N) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ s ∈ parWin t ε,
      (s < t → RelIn Δ κ R N (γ s) (γ t)) ∧ (t < s → RelIn Δ κ R N (γ t) (γ s)) := by
  intro t ht
  by_cases hs : γ t ∈ (Δ.liftedSusp.kSuspStructure κ).sing
  · -- on the line: the line clause, the value of `γ t` being fixed by `Γ_p`
    obtain ⟨ε, hε, hw⟩ := hγ.2.2 t ht hs
    have ht0 := self_mem_parWin ht hε
    have hdt : Δ.IsDevVal κ (γ t) (C.lineVal κ (γ t)) := Or.inr ⟨hs, rfl⟩
    have hBt : ∀ B : GammaP C.pt, (act B) (C.lineVal κ (γ t)) ∈ N := fun B => by
      obtain ⟨B', hB'⟩ := hV t ht _ hdt
      rw [kLin_lineVal] at hB' ⊢
      exact hB'
    refine ⟨ε, hε, fun s hs' => ?_⟩
    obtain ⟨q, hq⟩ := Δ.exists_isDevVal κ (γ s)
    obtain ⟨B, hB⟩ := hV s hs'.2 q hq
    exact ⟨fun hst => ⟨q, _, hq, hdt, hw s hs' t ht0 hst (Or.inr hs) _ _ hq hdt, B, hB, hBt B⟩,
      fun hst => ⟨_, q, hdt, hq, hw t ht0 s hs' hst (Or.inl hs) _ _ hdt hq, B, hBt B, hB⟩⟩
  · -- at a regular point: one chart, and continuity of `B ∘ e ∘ γ`
    obtain ⟨e, he, ε, hε, hw⟩ := hγ.2.1 t ht hs
    have ht0 := self_mem_parWin ht hε
    have hdev : ∀ s ∈ parWin t ε, Δ.IsDevVal κ (γ s) (e (γ s) : KAmb 2) := fun s hs' =>
      Or.inl ⟨(Δ.liftedSusp.kSuspStructure κ).notMem_sing_of_mem_source he (hw s hs').1, e, he,
        (hw s hs').1, rfl⟩
    obtain ⟨B, hB⟩ := hV t ht _ (hdev t ht0)
    have hcB : Continuous fun q : KAmb 2 => (act B) q :=
      (act B).toLinearMap.continuous_of_finiteDimensional
    have hc : ContinuousWithinAt (fun s => (act B) (e (γ s) : KAmb 2)) (Icc 0 1) t :=
      hcB.continuousAt.comp_continuousWithinAt
        (continuous_subtype_val.continuousAt.comp_continuousWithinAt
          ((e.continuousAt (hw t ht0).1).comp_continuousWithinAt (hγ.1 t ht)))
    obtain ⟨δ, hδ, hball⟩ := exists_parWin hc (hNo.mem_nhds hB)
    refine ⟨min ε δ, lt_min hε hδ, fun s hs' => ?_⟩
    have hsε := parWin_mono (min_le_left ε δ) hs'
    have hBs := hball s (parWin_mono (min_le_right ε δ) hs')
    exact ⟨fun h => ⟨_, _, hdev s hsε, hdev t ht0, (hw s hsε).2 t ht0 h, B, hBs, hB⟩,
      fun h => ⟨_, _, hdev t ht0, hdev s hsε, (hw t ht0).2 s hsε h, B, hB, hBs⟩⟩

/-- **The developed relation along a curve near the line** (every `κ`, every link): `R` invariant,
transitive near the diagonal, reflexive on `X_κ`. Every point `z` of the singular line of `e(𝔢(L))`
has a neighbourhood `V` such that an `R`-curve inside `V` with one end on the line has `R`-related
ends, for all developed values. -/
theorem exists_nhds_devRel_of_isCurve (Δ : C.DevData) {R : KAmb 2 → KAmb 2 → Prop}
    (hR : IsKInvariant κ R) (hT : IsLocTrans κ R) (hrefl : ∀ a ∈ kModel κ 2, R a a)
    {z : Susp (BiSusp L)} (hz : z ∈ (Δ.liftedSusp.kSuspStructure κ).sing) :
    ∃ V ∈ 𝓝 z, ∀ γ, Δ.IsCurve κ R γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ V) →
      (γ 0 ∈ (Δ.liftedSusp.kSuspStructure κ).sing ∨
        γ 1 ∈ (Δ.liftedSusp.kSuspStructure κ).sing) → Δ.DevRel κ R (γ 0) (γ 1) := by
  obtain ⟨N', hN', hNt'⟩ := hT _ (IsDevVal.mem Δ (Or.inr ⟨hz, rfl⟩ : Δ.IsDevVal κ z _)).1
  obtain ⟨N, hNN, hNo, hzN⟩ := mem_nhds_iff.1 hN'
  have hNt : TransOn κ R N := fun a ha b hb c hc =>
    hNt' a ⟨hNN ha.1, ha.2⟩ b ⟨hNN hb.1, hb.2⟩ c ⟨hNN hc.1, hc.2⟩
  have hRB : ∀ (B : GammaP C.pt), ∀ a ∈ kModel κ 2, ∀ b ∈ kModel κ 2,
      R ((act B) a) ((act B) b) ↔ R a b := fun B a ha b _ =>
    hR (kLinGroup κ 2 (B : Causal.Flat.lorentz 2)) a b ha
  refine ⟨_, eventually_devVal_near_gammaP Δ hz (hNo.mem_nhds hzN), fun γ hγ hV hor => ?_⟩
  have hwin := exists_window_relIn Δ hNo hγ hV
  -- the developed value `q` of a point `γ s` of the line: one value, in `N`, fixed by `Γ_p`
  have line : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (Δ.liftedSusp.kSuspStructure κ).sing →
      ∀ q, Δ.IsDevVal κ (γ s) q → q ∈ kModel κ 2 ∧ q ∈ N ∧ (∀ B : GammaP C.pt, (act B) q = q) ∧
        ∀ q', Δ.IsDevVal κ (γ s) q' → q' = q := fun s hs hss q hq => by
    have hu : ∀ q', Δ.IsDevVal κ (γ s) q' → q' = C.lineVal κ (γ s) := by
      rintro q' (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd hss h
      · exact h
    obtain ⟨B, hB⟩ := hV s hs q hq
    have m := (IsDevVal.mem Δ hq).1
    obtain rfl := hu q hq
    rw [kLin_lineVal] at hB
    exact ⟨m, hB, fun B => kLin_lineVal κ B _, hu⟩
  intro q₁ q₂ hq₁ hq₂
  rcases hor with h | h
  · -- the first end is on the line: propagate `R q₁ ·` from `0` to `1`
    obtain ⟨m, n, f, u⟩ := line 0 ⟨le_rfl, zero_le_one⟩ h q₁ hq₁
    refine propagate (P := fun s => ∀ q, Δ.IsDevVal κ (γ s) q → R q₁ q)
      (fun q hq => by rw [u q hq]; exact hrefl _ m) (fun t ht => ?_) q₂ hq₂
    obtain ⟨ε, hε, hw⟩ := hwin t ht
    exact ⟨ε, hε, fun s hs => ⟨fun h => ((hw s hs).1 h).step hRB hNt m n f,
      fun h => ((hw s hs).2 h).step hRB hNt m n f⟩⟩
  · -- the last end is on the line: the same for `fun a b => R b a` and `s ↦ γ (1 - s)`
    obtain ⟨m, n, f, u⟩ := line 1 ⟨zero_le_one, le_rfl⟩ h q₂ hq₂
    have hstep : ∀ {y₁ y₂}, RelIn Δ κ R N y₁ y₂ → (∀ q, Δ.IsDevVal κ y₂ q → R q q₂) →
        ∀ q, Δ.IsDevVal κ y₁ q → R q q₂ := by
      rintro y₁ y₂ ⟨a, b, ha, hb, hab, B, hB₁, hB₂⟩
      exact RelIn.step (R := fun a b => R b a) (fun B a ha b hb => hRB B b hb a ha)
        (fun a ha b hb c hc h1 h2 => hNt c hc b hb a ha h2 h1) m n f
        ⟨b, a, hb, ha, hab, B, hB₂, hB₁⟩
    refine propagate (P := fun s => ∀ q, Δ.IsDevVal κ (γ (1 - s)) q → R q q₂)
      (fun q hq => by rw [sub_zero] at hq; rw [u q hq]; exact hrefl _ m) (fun t ht => ?_) q₁
      (by rwa [sub_self])
    obtain ⟨ε, hε, hw⟩ := hwin (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨ε, hε, fun s hs => ?_⟩
    have hs' : 1 - s ∈ parWin (1 - t) ε := ⟨⟨by linarith [hs.1.2], by linarith [hs.1.1]⟩,
      by linarith [hs.2.2], by linarith [hs.2.1]⟩
    exact ⟨fun h => hstep ((hw _ hs').2 (by linarith)), fun h => hstep ((hw _ hs').1 (by linarith))⟩

end Model

/-! ## 3. lean-causal's causal curves over `[0, 1]` are the curves of record -/

section Curves

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}

/-- **The relation along a curve near a regular point** (every `κ`): `R` as above, `e` a chart of
`A` at `x`. The point `x` has an open neighbourhood `V` in the source of `e` such that an `R`-curve
of record inside `V` has `R`-related ends, read in `e`. -/
theorem exists_opens_rel_of_isCurve {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R)
    (hT : IsLocTrans κ R) (hrefl : ∀ a ∈ kModel κ 2, R a a)
    {e : OpenPartialHomeomorph M (kModel κ 2)} (he : e ∈ A.atlas) {x : M} (hx : x ∈ e.source) :
    ∃ V : TopologicalSpace.Opens M, x ∈ V ∧ (V : Set M) ⊆ e.source ∧
      ∀ γ, A.IsCurve R γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ V) →
        R (e (γ 0) : KAmb 2) (e (γ 1) : KAmb 2) := by
  obtain ⟨N, hN, hNt⟩ := hT _ (e x).2
  obtain ⟨V, hVW, hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem (e.open_source.mem_nhds hx)
    ((continuous_subtype_val.continuousAt.comp (e.continuousAt hx)).preimage_mem_nhds hN))
  refine ⟨⟨V, hVo⟩, hxV, fun y hy => (hVW hy).1, fun γ hγ hV => ?_⟩
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, (e (γ s) : KAmb 2) ∈ N ∩ kModel κ 2 := fun s hs =>
    ⟨(hVW (hV s hs)).2, (e (γ s)).2⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine propagate (P := fun s => s ∈ Icc (0 : ℝ) 1 → R (e (γ 0) : KAmb 2) (e (γ s)))
    (fun _ => hrefl _ (e (γ 0)).2) (fun t ht => ?_) ⟨zero_le_one, le_rfl⟩
  -- near `t` the curve is monotone in some chart `e'`, and `e' = g • e` near `γ t`
  have hte : γ t ∈ e.source := (hVW (hV t ht)).1
  obtain ⟨e', he', ε, hε, hw⟩ := hγ.2.1 t ht (A.notMem_sing_of_mem_source he hte)
  have ht0 := self_mem_parWin ht hε
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hte (hw t ht0).1
  obtain ⟨δ, hδ, hball⟩ := exists_parWin (hγ.1 t ht) hg
  have hgt : e' (γ t) = g • e (γ t) := hg.self_of_nhds
  refine ⟨min ε δ, lt_min hε hδ, fun s hs => ?_⟩
  have hsε := parWin_mono (min_le_left ε δ) hs
  have hgs : e' (γ s) = g • e (γ s) := hball s (parWin_mono (min_le_right ε δ) hs)
  refine ⟨fun h hP _ => hNt _ (hin 0 i0) _ (hin s hs.2) _ (hin t ht) (hP hs.2) ?_,
    fun h hP _ => hNt _ (hin 0 i0) _ (hin t ht) _ (hin s hs.2) (hP ht) ?_⟩
  · have := (hw s hsε).2 t ht0 h
    rw [hgs, hgt] at this
    exact (hR g _ _ (e (γ s)).2).1 this
  · have := (hw t ht0).2 s hsε h
    rw [hgs, hgt] at this
    exact (hR g _ _ (e (γ t)).2).1 this

/-- **The curves of record are the curves of their chains** (every `κ`, every singular κ-structure,
interactions included): `R` invariant, transitive near the diagonal and reflexive on `X_κ`. `c` is
an `R`-curve of record iff it is a lean-causal curve over `[0, 1]` for the relations « a chain of
`R`-curves of record inside `U` joins `x` to `y` ». -/
theorem isCurve_iff_curveOn {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R)
    (hT : IsLocTrans κ R) (hrefl : ∀ a ∈ kModel κ 2, R a a) {c : ℝ → M} :
    A.IsCurve R c ↔
      Causal.CurveOn (fun U => TransGen (CurveJoin (A.IsCurve R) (U : Set M))) ⊤ c 0 1 := by
  refine ⟨fun h => h.curveOn fun _ _ => trivial, fun hc => ?_⟩
  have hcont : ContinuousOn c (Icc 0 1) := hc.continuousOn
    ⟨transGen_curveJoin_mem_left, transGen_curveJoin_mem_right, TransGen.trans,
      fun h _ _ h' => h'.mono fun _ _ => CurveJoin.mono_set h⟩
  -- near `t`, two ordered parameters are joined by one curve of record inside a given `V`
  have win : ∀ t ∈ Icc (0 : ℝ) 1, ∀ V : TopologicalSpace.Opens M, c t ∈ V → ∃ ε > 0,
      ∀ s ∈ parWin t ε, c s ∈ V ∧
        ∀ s' ∈ parWin t ε, s < s' → CurveJoin (A.IsCurve R) V (c s) (c s') := by
    intro t ht V htV
    obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht V le_top htV
    obtain ⟨δ, hδ, hball⟩ := exists_parWin (hcont t ht) (V.isOpen.mem_nhds htV)
    refine ⟨min δ (min (t - l) (u - t)), lt_min hδ (lt_min (by linarith) (by linarith)),
      fun s hs => ⟨hball s (parWin_mono (min_le_left _ _) hs), fun s' hs' h => ?_⟩⟩
    have m2 := (min_le_right δ (min (t - l) (u - t))).trans (min_le_left _ _)
    have m3 := (min_le_right δ (min (t - l) (u - t))).trans (min_le_right _ _)
    exact (transGen_curveJoin_iff_all hR hT).1
      (hrel s hs.2 s' hs'.2 (by linarith [hs.1.1]) h (by linarith [hs'.1.2]))
  refine ⟨hcont, fun t ht hr => ?_, fun t ht hl => ?_⟩
  · -- a regular point
    obtain ⟨e, he, hte⟩ := A.exists_chart hr
    obtain ⟨V, hxV, hVs, hV⟩ := exists_opens_rel_of_isCurve hR hT hrefl he hte
    obtain ⟨ε, hε, hw⟩ := win t ht V hxV
    refine ⟨e, he, ε, hε, fun s hs => ⟨hVs (hw s hs).1, fun s' hs' h => ?_⟩⟩
    obtain ⟨γ, hγ, hγV, h0, h1⟩ := (hw s hs).2 s' hs' h
    rw [← h0, ← h1]
    exact hV γ hγ hγV
  · -- a point of a singular line, read in a local model `φ`
    obtain ⟨hs, L, tL, C, Δ, φ, hxφ, -, hφ⟩ := hl
    obtain ⟨V, hV, hVc⟩ := exists_nhds_devRel_of_isCurve Δ hR hT hrefl ((hφ.1 _ hxφ).2 hs)
    obtain ⟨W, hWs, hWo, hxW⟩ := mem_nhds_iff.1
      (inter_mem (φ.open_source.mem_nhds hxφ) ((φ.continuousAt hxφ).preimage_mem_nhds hV))
    obtain ⟨ε, hε, hw⟩ := win t ht ⟨W, hWo⟩ hxW
    refine ⟨L, tL, C, Δ, φ, hφ, ε, hε, fun s hs => (hWs (hw s hs).1).1, ?_⟩
    intro s hs s' hs' h hor
    obtain ⟨γ, hγ, hγV, h0, h1⟩ := (hw s hs).2 s' hs' h
    have hsing : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ A.sing →
        φ (γ r) ∈ (Δ.liftedSusp.kSuspStructure κ).sing := fun r hr =>
      (hφ.1 _ (hWs (hγV r hr)).1).2
    rw [← h0, ← h1] at hor ⊢
    exact hVc (φ ∘ γ) (hφ.isCurve_model_all hR hγ fun r hr => (hWs (hγV r hr)).1)
      (fun r hr => (hWs (hγV r hr)).2)
      (hor.imp (hsing 0 ⟨le_rfl, zero_le_one⟩) (hsing 1 ⟨zero_le_one, le_rfl⟩))

end Curves

/-! ## 4. Causal curves of record over an interval, and the maximal ones -/

section Interval

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

/-- **A causal curve of record over the interval `I`** (every `κ`): `I` is a non-empty interval of
`ℝ`, of any kind, and on every segment `[a, b]` of `I`, `a < b`, the map `c`, reparametrised by
`[0, 1]`, is a causal curve of record. Only the values on `I` matter. « Of record » is
`A.IsCurve (KLe κ)`, which asks only continuity at an interaction (SCOPE (b)). -/
def IsCausalCurveOver (A : SingularKStructure κ M) (I : Set ℝ) (c : ℝ → M) : Prop :=
  I.Nonempty ∧ I.OrdConnected ∧
    ∀ a ∈ I, ∀ b ∈ I, a < b → A.IsCurve (KLe κ) fun r => c (a + (b - a) * r)

/-- **`(I', c')` strictly extends `(I, c)`**: `c'` is a causal curve of record over `I'`; `c` is
`c' ∘ φ` on `I` for a strictly increasing `φ` from `I` onto a sub-interval of `I'`; and `c'` takes on
`I'` a value which `c` does not take on `I`. -/
structure StrictlyExtends (A : SingularKStructure κ M) (I : Set ℝ) (c : ℝ → M) (I' : Set ℝ)
    (c' : ℝ → M) : Prop where
  curve : IsCausalCurveOver A I' c'
  reparam : ∃ φ : ℝ → ℝ, StrictMonoOn φ I ∧ MapsTo φ I I' ∧ (φ '' I).OrdConnected ∧
    ∀ t ∈ I, c' (φ t) = c t
  grows : ∃ t' ∈ I', ∀ t ∈ I, c' t' ≠ c t

/-- **A maximal causal curve of record**: a causal curve of record over `I` which no causal curve of
record strictly extends. -/
def IsMaximalCausalCurve (A : SingularKStructure κ M) (I : Set ℝ) (c : ℝ → M) : Prop :=
  IsCausalCurveOver A I c ∧ ¬ ∃ I' c', StrictlyExtends A I c I' c'

variable {A : SingularKStructure κ M}

/-- Over `[0, 1]`, the causal curves of record over an interval are the causal curves of record
(every `κ`). -/
theorem isCausalCurveOver_Icc_iff {γ : ℝ → M} :
    IsCausalCurveOver A (Icc 0 1) γ ↔ A.IsCurve (KLe κ) γ := by
  constructor
  · rintro ⟨-, -, h⟩
    simpa using h 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ one_pos
  · exact fun h => ⟨⟨0, le_rfl, zero_le_one⟩, ordConnected_Icc,
      fun a ha b hb hab => h.comp_affine ha.1 hab hb.2⟩

/-- Over a point, every map is a causal curve of record (every `κ`). -/
theorem isCausalCurveOver_singleton (t : ℝ) (c : ℝ → M) : IsCausalCurveOver A {t} c :=
  ⟨singleton_nonempty t, ordConnected_singleton, fun a ha b hb hab => by
    rw [mem_singleton_iff] at ha hb
    exact absurd hab (by rw [ha, hb]; exact lt_irrefl t)⟩

variable {C : Causal.Causality M} {I : Set ℝ} {c : ℝ → M}

/-- **lean-causal's causal curves over an interval are the causal curves of record**: `κ ≤ 0`, every
singular κ-structure, interactions included, `C` extending `A.precausality`, every `I`. -/
theorem causalCurveIn_iff (hκ : κ ≤ 0) (hC : C.toPrecausality = A.precausality) :
    C.CausalCurveIn ⊤ I c ↔ IsCausalCurveOver A I c := by
  have hle : C.le = A.precausality.le := congrArg Causal.Precausality.le hC
  -- on a segment `[a, b]`: the reparametrisation, in the two directions
  have key : ∀ {a b : ℝ}, a < b →
      (C.CausalCurveOn ⊤ c a b ↔ A.IsCurve (KLe κ) fun r => c (a + (b - a) * r)) := by
    intro a b hab
    have hk : 0 < b - a := sub_pos.2 hab
    rw [isCurve_iff_curveOn (isKInvariant_kle κ) (isLocTrans_kle_of_nonpos hκ)
      fun _ h => kle_refl h]
    change Causal.CurveOn C.le ⊤ c a b ↔ Causal.CurveOn A.precausality.le ⊤ _ 0 1
    rw [hle]
    constructor
    · intro h
      refine (Causal.CurveOn.comp_affine (a' := 0) (b' := 1) (m := a) hk (c := c) ?_).congr
        fun r _ => by rw [add_comm]
      rwa [mul_zero, zero_add, mul_one, sub_add_cancel]
    · intro h
      refine (Causal.CurveOn.comp_affine (a' := a) (b' := b) (m := -(b - a)⁻¹ * a)
        (c := fun r => c (a + (b - a) * r)) (inv_pos.2 hk) ?_).congr fun t _ => ?_
      · rwa [show (b - a)⁻¹ * a + -(b - a)⁻¹ * a = 0 by ring,
          show (b - a)⁻¹ * b + -(b - a)⁻¹ * a = 1 by field_simp; ring]
      · show c (a + (b - a) * ((b - a)⁻¹ * t + -(b - a)⁻¹ * a)) = c t
        congr 1
        field_simp
        ring
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun a ha b hb hab => (key hab).1 (h3 a ha b hb)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun a ha b hb => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact (key hab).2 (h3 a ha b hb hab)
    · exact ⟨fun _ _ => trivial, fun t _ N _ _ => ⟨t - 1, t + 1, by linarith, by linarith,
        fun s hs s' hs' _ h _ => by linarith [hs.1, hs'.2]⟩⟩
    · exact Causal.CurveOn.of_lt hab

/-- **lean-causal's strict extensions are those of record**, under the same hypotheses. -/
theorem strictlyExtends_iff (hκ : κ ≤ 0) (hC : C.toPrecausality = A.precausality) {I' : Set ℝ}
    {c' : ℝ → M} : C.StrictlyExtends ⊤ I c I' c' ↔ StrictlyExtends A I c I' c' :=
  ⟨fun h => ⟨(causalCurveIn_iff hκ hC).1 h.1, h.2, h.3⟩,
    fun h => ⟨(causalCurveIn_iff hκ hC).2 h.1, h.2, h.3⟩⟩

/-- **lean-causal's inextensible curves are the maximal causal curves of record**: `κ ≤ 0`, every
singular κ-structure, interactions included, `C` extending `A.precausality`, every `I`. -/
theorem inextensible_iff (hκ : κ ≤ 0) (hC : C.toPrecausality = A.precausality) :
    C.Inextensible ⊤ I c ↔ IsMaximalCausalCurve A I c :=
  and_congr (causalCurveIn_iff hκ hC) (not_congr
    (exists_congr fun _ => exists_congr fun _ => strictlyExtends_iff hκ hC))

/-- **For a causal curve of record, « inextensible » is « no causal curve of record strictly extends
it »**, under the same hypotheses. -/
theorem inextensible_iff_of_isCausalCurveOver (hκ : κ ≤ 0)
    (hC : C.toPrecausality = A.precausality) (hc : IsCausalCurveOver A I c) :
    C.Inextensible ⊤ I c ↔ ¬ ∃ I' c', StrictlyExtends A I c I' c' := by
  rw [inextensible_iff hκ hC]
  exact and_iff_right hc

/-- **Every causal curve of record is contained in a maximal one**: `κ ≤ 0`, some `C` extending
`A.precausality`, `M` a T1 second countable space. The reparametrisation `φ` is non-decreasing. -/
theorem IsCausalCurveOver.exists_maximal [T1Space M] [SecondCountableTopology M] (hκ : κ ≤ 0)
    (hC : C.toPrecausality = A.precausality) (hc : IsCausalCurveOver A I c) :
    ∃ (J : Set ℝ) (γ : ℝ → M) (φ : ℝ → ℝ), IsMaximalCausalCurve A J γ ∧ MonotoneOn φ I ∧
      MapsTo φ I J ∧ ∀ t ∈ I, γ (φ t) = c t := by
  obtain ⟨J, γ, φ, hγ, h1, h2, -, h3⟩ :=
    exists_inextensible_monotone_of_t1_secondCountable ((causalCurveIn_iff hκ hC).2 hc)
  exact ⟨J, γ, φ, (inextensible_iff hκ hC).1 hγ, h1, h2, h3⟩

end Interval

/-! ## 5. The printed definitions, in the curves of record alone -/

section Printed

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

/-- **The printed Cauchy surfaces, in the curves of record alone** (l.2451): a space-like surface,
acausal, which intersects every maximal causal curve of record. No Causality enters. The curves are those
of `A.IsCurve`; with no interaction, the case of § 6, they are also those of DEC-269 (c). -/
def IsCauchySurfaceOfCurves (A : SingularKStructure κ M) (S : Set M) : Prop :=
  A.IsSpacelikeSurface S ∧ A.IsAcausal S ∧
    ∀ (I : Set ℝ) (c : ℝ → M), IsMaximalCausalCurve A I c → (c '' I ∩ S).Nonempty

variable {A : SingularKStructure κ M} {C : Causal.Causality M} {S : Set M}

/-- **`IsCauchySurfacePrinted` is the printed definition with the curves of record alone**: `κ ≤ 0`,
every singular κ-structure, interactions included, `C` extending `A.precausality`. -/
theorem isCauchySurfacePrinted_iff (hκ : κ ≤ 0) (hC : C.toPrecausality = A.precausality) :
    A.IsCauchySurfacePrinted C S ↔ IsCauchySurfaceOfCurves A S := by
  unfold SingularChartStructure.IsCauchySurfacePrinted IsCauchySurfaceOfCurves
  simp only [inextensible_iff hκ hC]

/-- **The Cauchy surfaces of record are the printed ones, in the curves of record alone**: `κ ≤ 0`,
no interaction, `C` extending `A.precausality`. -/
theorem isCauchySurfaceFor_iff (hκ : κ ≤ 0) (hA : ∀ x, ¬ A.IsInteraction x)
    (hC : C.toPrecausality = A.precausality) :
    A.IsCauchySurfaceFor C S ↔ IsCauchySurfaceOfCurves A S :=
  (isCauchySurfaceFor_iff_printed hκ hA hC).trans (isCauchySurfacePrinted_iff hκ hC)

/-- **« Globally hyperbolic if it admits a Cauchy surface » (l.2465), in the curves of record
alone**: `κ = −1`, `A` a particle structure. -/
theorem isGloballyHyperbolic_iff_curves {A : SingularKStructure (-1) M}
    (hA : A.IsParticleStructure) : A.IsGloballyHyperbolic ↔ ∃ S, IsCauchySurfaceOfCurves A S :=
  (isGloballyHyperbolic_particle_iff hA).trans
    (exists_congr fun _ => isCauchySurfacePrinted_iff (by norm_num) rfl)

end Printed

/-! ## 6. The instance, and an interaction -/

open TopologicalSpace in
/-- **Instance, with a particle on the surface**: the static particle domain `M` of
`exists_staticParticleCauchy_instance` (cone angle `π`), `κ = −1`, `B` its particle structure, `D`
its Causality, `T` the slice. The hypotheses hold (`D` extends `B.precausality`, no interaction);
`T` is a Cauchy surface for the curves of record alone; it contains a singular point `x`; and some
maximal causal curve of record passes through `x` and through a regular point. -/
theorem exists_isCauchySurfaceOfCurves_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (M : Opens (Susp (BiSusp L))) (D : Causal.Causality M) (T : Set M) (x : M),
      C.coneAngle = Real.pi ∧
      ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).IsParticleStructure ∧
      (∀ y, ¬ ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).IsInteraction y) ∧
      D.toPrecausality = ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).precausality ∧
      IsCauchySurfaceOfCurves ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M) T ∧
      x ∈ T ∩ ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).sing ∧
      ∃ (I : Set ℝ) (c : ℝ → M),
        IsMaximalCausalCurve ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M) I c ∧
        x ∈ c '' I ∧
        ∃ y ∈ c '' I, y ∉ ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).sing := by
  obtain ⟨L, _, C, Δ, hA, hθ, M, T, x, -, hx, hK, hS⟩ := exists_staticParticleCauchy_instance
  have hB := hA.restrictOpens (U := M)
  haveI : T2Space (BiSusp L) := C.t2Space_susp
  haveI : SecondCountableTopology M := hK.1.1.2.1
  obtain ⟨γ, hγ, -, h1, h2⟩ := exists_isCurve_klt_sing_reg hB hx.2
  obtain ⟨J, c, φ, hc, -, hφ, he⟩ :=
    (isCausalCurveOver_Icc_iff.2 (hγ.mono fun _ _ => KLt.kle)).exists_maximal (by norm_num) hS.1
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have i2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨L, inferInstance, C, Δ, M, _, T, x, hθ, hB, hB.not_isInteraction, hS.1,
    (isCauchySurfaceFor_iff (by norm_num) hB.not_isInteraction hS.1).1 hS, hx, J, c, hc,
    ⟨φ 1, hφ i1, (he 1 i1).trans h1⟩, γ (1 / 2), ⟨φ (1 / 2), hφ i2, he _ i2⟩, h2⟩

/-- **« No interaction » is needed in `isCauchySurfaceFor_iff`** (`κ ≤ 0`), and
`isCauchySurfacePrinted_iff` has an instance with an interaction: on the one-point structure
`onePoint κ`, whose point is an interaction, some `C` extends the precausality, `M` itself is a
Cauchy surface for the curves of record alone, and it is not one of record. `M` is not a
3-manifold. -/
theorem onePoint_isCauchySurfaceOfCurves {κ : ℝ} (hκ : κ ≤ 0) :
    ∃ C : Causal.Causality PUnit.{1}, C.toPrecausality = (onePoint κ).precausality ∧
      (∀ x, (onePoint κ).IsInteraction x) ∧ IsCauchySurfaceOfCurves (onePoint κ) univ ∧
        ¬ (onePoint κ).IsCauchySurfaceFor C univ := by
  obtain ⟨C, hC, hi, h, h'⟩ := onePoint_printed_and_not_record κ
  exact ⟨C, hC, hi, (isCauchySurfacePrinted_iff hκ hC).1 h, h'⟩

end GX.InextensibleCurves
