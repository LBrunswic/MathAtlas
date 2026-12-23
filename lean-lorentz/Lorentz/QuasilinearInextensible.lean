import Lorentz.TimelikeLines
import Lorentz.AmbientReading.Examples

/-!
# Inextensible causal curves of a subluminal `g(u, du)` are inextensible for Minkowski

Programme target T-loc-quasilinear-inextensible (`programme/roadmap.toml`; layer 3, model `quasilinear`; provides
`inextensible_nested`). **No label is marked.** Source: Eperon–Reall–Sbierski 1802.03020
(`papers/ers-predictability`), Theorems 4.79 and 4.80, where the domain of dependence of `S` in `U₁` for Minkowski is
said to give an m-GHD (`ghd_02_19.tex:1061`): `S` must be a Cauchy surface of it for `g(u₁, du₁)` too. It is the hypothesis `hinext` of `Causal.ers_theorem_4_79_secondCountable` and
`Causal.ers_theorem_4_80_secondCountable`.

* `Quasilinear.inextensibleNestedOn_minkowski`: `InextensibleNestedOn C_g C_m U`, the time orientation of `g(u, du)`
  pointing to increasing `x⁰`; `inextensibleNestedOn_minkowski_or_dual` for any time orientation, `U` preconnected.
* `Quasilinear.IsForwardCausalityOf.inextensibleNestedOn`: the same for any causality of `ℝ × F` that is on `U` the one
  of `g(u, du)`: the form of `hinext`.
* Instance: `Quasilinear.band_inextensibleNestedOn`, `g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²`, `u = t`, on a band.

The proof is `TimeOrientation.inextensibleNestedOn_of_curveNestedOn` (`Lorentz.TimelikeLines.EndPoints`) with the field
`T^μ = -g^{0μ}`. There the limit of a causal curve is its causal end point, because `≤` is closed in a convex
neighbourhood, and the curve is then extended along `T`.

## Hypothesis checklist

| target | here |
|---|---|
| `g` smooth, `u` a smooth solution on `U` | ⚠ weakened: `g` of class C², `u` of class C³ on `U`; the equation is not used |
| `g` Lorentz metric valued | ⚠ weakened: `g(u, du)` Lorentzian on `U` (`IsHyperbolicOn`) |
| subluminal | ⚠ weakened: along `u` on `U` (`IsSubluminalOn`) |
| time orientation, implicit in the title | named: to increasing `x⁰`; for any other, `C_g` or its dual, `U` preconnected |
| `U` open in `ℝ^{d+1}` | ✓ in `ℝ × F`, `F` of finite dimension; preconnected only for an arbitrary time orientation |
| `C_m` | ✓ the causality of `Lorentz.minkowskiTime` |

## SCOPE (disclosed)

* The classes C² and C³ come from the convex neighbourhoods of the package; that they are needed is not claimed.
* It does not go through the local criterion of T-abs-inextensible-nested-local.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace
open scoped ContDiff

namespace Lorentz

namespace Quasilinear

universe u

set_option maxSynthPendingDepth 3

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {g : ℝ → ((ℝ × F) →L[ℝ] ℝ) → (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ} {u : ℝ × F → ℝ} {U : Opens (ℝ × F)}

/-- **A `g(u, du)`-inextensible causal curve of `U` is inextensible in `U` for Minkowski**, `g(u, du)` subluminal and
time-oriented to increasing `x⁰`. -/
theorem inextensibleNestedOn_minkowski {h : IsHyperbolicOn g u U} (hs : IsSubluminalOn g u U)
    (hg : ContDiff ℝ 2 (fun p : ℝ × ((ℝ × F) →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu : ContDiffOn ℝ 3 u U)
    {σ : TimeOrientation (metric h)} (hσ : ∀ x : U, 0 < (σ.field x : ℝ × F).1) :
    Causal.Causality.InextensibleNestedOn σ.ambientCausality (minkowskiTime F).causality U := by
  have hf : ContDiffOn ℝ 2 (field g u) U := contDiffOn_field hg (by convert hu using 1; norm_num)
  set T : ℝ × F → ℝ × F := fun x ↦ (field g u x).inverse (-ContinuousLinearMap.fst ℝ ℝ F) with hT
  have hTw : ∀ x ∈ U, ∀ w : ℝ × F, field g u x (T x) w = -w.1 := fun x hx w ↦
    congrArg (fun L : (ℝ × F) →L[ℝ] ℝ ↦ L w)
      ((h.lorentz x hx).isInvertible.self_apply_inverse (-ContinuousLinearMap.fst ℝ ℝ F))
  have hTc : ContDiffOn ℝ 1 T U := fun x hx ↦
    (((h.lorentz x hx).isInvertible.contDiffAt_map_inverse (n := 1)).comp_contDiffWithinAt x
      ((hf x hx).of_le (by norm_num))).clm_apply contDiffWithinAt_const
  obtain ⟨σ', hpos, hσ'⟩ := exists_timeOrientation h hs
  have hTe : ∀ x : U, T x = (σ'.field x : ℝ × F) := fun x ↦ (h.lorentz x x.2).injective
    (ContinuousLinearMap.ext fun w ↦ (hTw x x.2 w).trans (hσ' x w).symm)
  have hF : ∀ x : U, σ.IsFutureCausal (x := x) (T x : ℝ × F) := fun x ↦ by
    have hp : 0 < (T x).1 := hTe x ▸ hpos x
    refine ⟨⟨fun h0 ↦ hp.ne' (congrArg Prod.fst (h0 : T x = 0)), ?_⟩, ?_⟩
    · change field g u x (T x) (T x) ≤ 0
      rw [hTw x x.2]; linarith
    · change field g u x (σ.field x : ℝ × F) (T x) < 0
      rw [(h.lorentz x x.2).symm, hTw x x.2]; linarith [hσ x]
  have hcaus := ambientCausality_isCausal hs hσ
  exact TimeOrientation.inextensibleNestedOn_of_curveNestedOn
    ((Metric.ofFormOn_isCkMetric_iff _ _ _ 2).2 hf) hTc hF
    (fun x y h h' ↦ hcaus (σ.ambientCausality.le_mono le_top h) (σ.ambientCausality.le_mono le_top h'))
    (curveNestedOn_minkowski hs hσ)

/-- **The same for any time orientation of `g(u, du)` on a preconnected `U`**: for `C_g` or for its dual, according to
the direction of `x⁰` taken as future. -/
theorem inextensibleNestedOn_minkowski_or_dual {h : IsHyperbolicOn g u U} (hs : IsSubluminalOn g u U)
    (hg : ContDiff ℝ 2 (fun p : ℝ × ((ℝ × F) →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu : ContDiffOn ℝ 3 u U)
    (hU : IsPreconnected (U : Set (ℝ × F))) (σ : TimeOrientation (metric h)) :
    Causal.Causality.InextensibleNestedOn σ.ambientCausality (minkowskiTime F).causality U ∨
      Causal.Causality.InextensibleNestedOn σ.ambientCausality.dual (minkowskiTime F).causality U := by
  rcases forall_field_fst_pos_or_neg hs hU σ with hσ | hσ
  · exact Or.inl (inextensibleNestedOn_minkowski hs hg hu hσ)
  · right
    rw [← TimeOrientation.reverse_ambientCausality]
    exact inextensibleNestedOn_minkowski hs hg hu hσ

/-- **The hypothesis `hinext` of ERS Theorems 4.79 and 4.80**, for a causality `D` of `ℝ × F` that is on `U` the one of
`g(u, du)`. -/
theorem IsForwardCausalityOf.inextensibleNestedOn {D : Causal.Causality (ℝ × F)}
    (h : IsForwardCausalityOf g D u U) (hs : IsSubluminalOn g u U)
    (hg : ContDiff ℝ 2 (fun p : ℝ × ((ℝ × F) →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu : ContDiffOn ℝ 3 u U) :
    Causal.Causality.InextensibleNestedOn D (minkowskiTime F).causality U := by
  obtain ⟨h, σ, hσ, e⟩ := h
  have e' := (Causal.LocalCausality.restrict_toSubtype_eq_iff_extend _).1 e
  exact fun I c hc ↦ inextensibleNestedOn_minkowski hs hg hu hσ
    (Causal.Causality.inextensible_of_agree (fun V hV x y ↦ (e' V hV x y).1) hc)

variable (F) in
/-- **Instance**: `-dt² + (2 + t²) |dx|²` on the band `{a < t < b}`. -/
theorem band_inextensibleNestedOn (a b : ℝ) :
    Causal.Causality.InextensibleNestedOn (bandTime F a b).ambientCausality (minkowskiTime F).causality (band F a b) :=
  inextensibleNestedOn_minkowski ((exG_isSubluminal F).isSubluminalOn (exU_isHyperbolicOn F (band F a b)))
    (contDiff_exG F 2) contDiff_fst.contDiffOn fun _ ↦ one_pos

end Quasilinear

end Lorentz
