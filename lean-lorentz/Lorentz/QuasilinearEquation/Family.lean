import Lorentz.QuasilinearEquation.Overlap
import Causal.CBG.CausalConvex

/-!
# One causality for every function, for a subluminal equation

Programme target T-loc-quasilinear-equation (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:102–108`.

> $T^\mu = -g^{\mu\nu} (dx^0)_\nu = -g^{0 \mu}$ defines a time orientation so $(M,g)$ is time orientable. (`:108`)

* `waveCausality hsub u`: for a subluminal `g`, the causality of `g(u, du)` read in `ℝ × F`, to increasing `x⁰`: the `cau` of the
  ERS theorems.
* `waveCausality_isForwardCausalityOf`: it is the right one on every open `U` where `g(u, du)` is a continuous Lorentzian metric.
  `isForwardCausalityOf_iff`: any other one with this property has the same relations on `U`.
* `waveCausality_causalityFollows`: it follows the solution (`Causal.CausalityFollows`).

## Hypothesis checklist

| paper | here |
|---|---|
| the equation is subluminal, for all values of `(u, du)` (`:102`, `:973`) | ✓ `IsSubluminal` |
| `u` a hyperbolic solution | ⚠ weakened: any function `u`; `waveCausality` sees the largest open set where `g(u, du)` is continuous and Lorentzian |
| time orientation `-g^{0μ}` | ✓ increasing `x⁰`, the same thing (`sameOrientationAt_of_forward`) |

## SCOPE (disclosed)

* Outside that open set a point is related to itself only.
* For a `g` that is not subluminal no family is built here; for two solutions, `Quasilinear.followsSolution`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u v w

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {g : ℝ → ((ℝ × F) →L[ℝ] ℝ) → (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ} {u₁ u₂ u : ℝ × F → ℝ} {U U₁ U₂ W : Opens (ℝ × F)}

/-! ### One causality for each function -/

/-- Two time orientations to increasing `x⁰` agree at every common point, for a subluminal `g`. -/
theorem sameOrientationAt_of_forward {h₁ : IsHyperbolicOn g u₁ U₁} {h₂ : IsHyperbolicOn g u₂ U₂}
    (hs : IsSubluminalOn g u₁ U₁)
    {σ₁ : TimeOrientation (metric h₁)} {σ₂ : TimeOrientation (metric h₂)} (hσ₁ : ∀ x : U₁, 0 < (σ₁.field x : ℝ × F).1)
    (hσ₂ : ∀ x : U₂, 0 < (σ₂.field x : ℝ × F).1) {x : ℝ × F} (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂)
    (he : field g u₁ x = field g u₂ x) : SameOrientationAt σ₁ σ₂ x := by
  -- the vector `-g^{0μ}` is future-directed for both
  obtain ⟨σ, -, hσ⟩ := exists_timeOrientation h₁ hs
  have hT := hσ ⟨x, hx₁⟩
  set T : ℝ × F := σ.field ⟨x, hx₁⟩ with hTdef
  have h3 : field g u₁ x T T < 0 := σ.timelike ⟨x, hx₁⟩
  refine ⟨hx₁, hx₂, T, ⟨h3, ?_⟩, ⟨?_, ?_⟩⟩
  · change field g u₁ x (σ₁.field ⟨x, hx₁⟩ : ℝ × F) T < 0
    rw [(h₁.lorentz x hx₁).symm, hT]
    exact neg_lt_zero.2 (hσ₁ _)
  · change field g u₂ x T T < 0
    rwa [← he]
  · change field g u₂ x (σ₂.field ⟨x, hx₂⟩ : ℝ × F) T < 0
    rw [← he, (h₁.lorentz x hx₁).symm, hT]
    exact neg_lt_zero.2 (hσ₂ _)

omit [FiniteDimensional ℝ F] in
theorem isHyperbolicOn_sSup (g : ℝ → ((ℝ × F) →L[ℝ] ℝ) → (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ) (u : ℝ × F → ℝ) :
    IsHyperbolicOn g u (sSup {U | IsHyperbolicOn g u U}) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> obtain ⟨U, hU, hxU⟩ := Opens.mem_sSup.1 hx
  · exact hU.lorentz x hxU
  · exact (hU.continuousOn.continuousAt (U.isOpen.mem_nhds hxU)).continuousWithinAt

/-- **The causality of `g(u, du)` for a subluminal `g` and any function `u`**, as a causality of `ℝ × F`: that of the metric
`g(u, du)` on the largest open set where it is a continuous Lorentzian metric, time-oriented to increasing `x⁰`; outside, a
point is related to itself only. It is the `cau` of ERS Theorems 4.79 and 4.80. The time orientation is not a choice:
`isForwardCausalityOf_iff`. -/
def waveCausality (hsub : IsSubluminal g) (u : ℝ × F → ℝ) : Causal.Causality (ℝ × F) :=
  (exists_timeOrientation (isHyperbolicOn_sSup g u) (hsub.isSubluminalOn (isHyperbolicOn_sSup g u))).choose.ambientCausality

/-- Two causalities that are, on `U₁` and on `U₂`, those of `g(u₁, du₁)` and `g(u₂, du₂)` to increasing `x⁰`, agree on
`W ⊆ U₁ ∩ U₂` when `u₁ = u₂` there. -/
theorem IsForwardCausalityOf.agree {D₁ D₂ : Causal.Causality (ℝ × F)} (hsub : IsSubluminal g)
    (h₁ : IsForwardCausalityOf g D₁ u₁ U₁) (h₂ : IsForwardCausalityOf g D₂ u₂ U₂) (hW₁ : W ≤ U₁) (hW₂ : W ≤ U₂)
    (hu : EqOn u₁ u₂ W) {O : Opens (ℝ × F)} (hO : O ≤ W) (x y : ℝ × F) :
    (D₁.le O x y ↔ D₂.le O x y) ∧ (D₁.lt O x y ↔ D₂.lt O x y) := by
  obtain ⟨h₁, σ₁, hσ₁, e₁⟩ := h₁
  obtain ⟨h₂, σ₂, hσ₂, e₂⟩ := h₂
  have a₁ := (Causal.LocalCausality.restrict_toSubtype_eq_iff_extend _).1 e₁ O (hO.trans hW₁) x y
  have a₂ := (Causal.LocalCausality.restrict_toSubtype_eq_iff_extend _).1 e₂ O (hO.trans hW₂) x y
  have b := ambientCausality_iff_of_eqOn σ₁ σ₂ hW₁ hW₂ hu (fun z hz ↦ ⟨z, mem_connectedComponentIn hz,
    sameOrientationAt_of_forward (hsub.isSubluminalOn h₁) hσ₁ hσ₂ (hW₁ hz) (hW₂ hz) (field_eqOn hu hz)⟩) hO x y
  exact ⟨a₁.1.trans (b.1.trans a₂.1.symm), a₁.2.trans (b.2.trans a₂.2.symm)⟩

/-- `waveCausality` is on every open `U` where `g(u, du)` is a continuous Lorentzian metric the causality of this metric,
time-oriented to increasing `x⁰`. -/
theorem waveCausality_isForwardCausalityOf (hsub : IsSubluminal g) (h : IsHyperbolicOn g u U) :
    IsForwardCausalityOf g (waveCausality hsub u) u U := by
  have H := (exists_timeOrientation (isHyperbolicOn_sSup g u)
    (hsub.isSubluminalOn (isHyperbolicOn_sSup g u))).choose_spec
  obtain ⟨σ', hpos', -⟩ := exists_timeOrientation h (hsub.isSubluminalOn h)
  refine ⟨h, σ', hpos', (Causal.LocalCausality.restrict_toSubtype_eq_iff_extend _).2 fun O hO x y ↦ ?_⟩
  exact ambientCausality_iff_of_eqOn _ σ' (le_sSup h) le_rfl (fun _ _ ↦ rfl) (fun z hz ↦ ⟨z, mem_connectedComponentIn hz,
    sameOrientationAt_of_forward (hsub.isSubluminalOn (isHyperbolicOn_sSup g u)) H.1 hpos'
      ((le_sSup h : U ≤ _) hz) hz rfl⟩) hO x y

/-- A causality of `ℝ × F` is on `U` that of `g(u, du)` to increasing `x⁰` iff it has there the relations of
`waveCausality`. -/
theorem isForwardCausalityOf_iff (hsub : IsSubluminal g) (h : IsHyperbolicOn g u U) (D : Causal.Causality (ℝ × F)) :
    IsForwardCausalityOf g D u U ↔ ∀ O ≤ U, ∀ x y, (D.le O x y ↔ (waveCausality hsub u).le O x y) ∧
      (D.lt O x y ↔ (waveCausality hsub u).lt O x y) := by
  have h1 := waveCausality_isForwardCausalityOf hsub h
  refine ⟨fun hD O hO x y ↦ hD.agree hsub h1 le_rfl le_rfl (fun _ _ ↦ rfl) hO x y, fun H ↦ ?_⟩
  obtain ⟨h, σ, hσ, e⟩ := h1
  refine ⟨h, σ, hσ, (Causal.LocalCausality.restrict_toSubtype_eq_iff_extend _).2 fun O hO x y ↦ ?_⟩
  have a := (Causal.LocalCausality.restrict_toSubtype_eq_iff_extend _).1 e O hO x y
  exact ⟨(H O hO x y).1.trans a.1, (H O hO x y).2.trans a.2⟩

/-- **The causality follows the solution**, for a subluminal `g`: the hypothesis `hfollow` of ERS Theorems 4.79 and 4.80. -/
theorem waveCausality_causalityFollows (hsub : IsSubluminal g) : Causal.CausalityFollows (waveCausality hsub) := by
  have key : ∀ ⦃u v : ℝ × F → ℝ⦄ ⦃W : Opens (ℝ × F)⦄, EqOn u v W → ∀ O ≤ W, ∀ x y,
      (waveCausality hsub u).le O x y → (waveCausality hsub v).le O x y := by
    intro u v W huv O hO x y hxy
    rcases Causal.LocalCausality.extend_le_cases hxy with ⟨rfl, hx⟩ | hxy
    · exact (waveCausality hsub v).le_refl hx
    set H := sSup {U | IsHyperbolicOn g u U}
    have h1 : IsHyperbolicOn g u (O ⊓ H) :=
      ⟨fun x hx ↦ (isHyperbolicOn_sSup g u).lorentz x hx.2,
        (isHyperbolicOn_sSup g u).continuousOn.mono fun _ hx ↦ hx.2⟩
    have huv' : EqOn u v (O ⊓ H : Opens (ℝ × F)) := fun x hx ↦ huv (hO hx.1)
    exact (waveCausality hsub v).le_mono inf_le_left
      (((waveCausality_isForwardCausalityOf hsub h1).agree hsub (waveCausality_isForwardCausalityOf hsub (h1.congr huv'))
        le_rfl le_rfl huv' le_rfl x y).1.1 hxy)
  exact fun u v W huv O hO x y ↦ ⟨key huv O hO x y, key huv.symm O hO x y⟩

end Quasilinear

end Lorentz
