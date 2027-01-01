import Causal.CBG.EventsGeometry
import Causal.Flat.CBG

/-!
# Flat spacetimes with the relation `≤` only

No paper label is certified. This module imports a model. It is the instance of `Causal.CBG.EventsGeometry`: the flat spacetimes of
dimension `d + 1`, with the same charts and the same isometries, in which `≪` is replaced by the empty relation.

* `CBG.flatGeometry_forgetLt_not_kGeometry`: this geometry is not a `KGeometry`, so the conditions asked before 2027-01-01 fail for it.
* **`CBG.flat_forgetLt_cbg_gh`**: every globally hyperbolic flat spacetime, `≪` being forgotten, has a maximal Cauchy extension, by
  `Causal.CBG.cbg`. `CBG.flat_forgetLt_cbg_minkowski`: the case of Minkowski space.
* `CBG.ShortGeometry.exists_events`: the short list is satisfied by a rigid geometry with the restart property whose second relation is
  empty on every spacetime.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology TopologicalSpace Flat

namespace CBG

variable {d : ℕ}

/-- **Flat spacetimes with `≪` forgotten do not satisfy the conditions on `≪` and `K^±`.** -/
theorem flatGeometry_forgetLt_not_kGeometry (d : ℕ) :
    ¬ ∃ 𝔎 : KGeometry.{0}, 𝔎.toGeometry = (flatGeometry d).toGeometry.forgetLt :=
  (flatGeometry d).toGeometry.not_exists_kGeometry_forgetLt (M := Minkowski d)
    (flatStr flat_isCompact_Jplus_inter_Jminus flat_isCompact_Jminus_inter_Jplus (Minkowski d))
    (by
      have h := gh_minkowskiSpace (d := d)
      have hc : (flatGeometry d).causality
          (flatStr flat_isCompact_Jplus_inter_Jminus flat_isCompact_Jminus_inter_Jplus (Minkowski d)) =
            flatCausality d (Minkowski d) := causality_flatStr (Minkowski d)
      exact hc ▸ h)

/-- **The maximal Cauchy extension of a flat spacetime, with `≤` only**: a globally hyperbolic flat spacetime `M₀` has a universal Cauchy
development in the geometry of the flat spacetimes where `≪` is forgotten. -/
theorem flat_forgetLt_cbg_gh {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] [ConnectedSpace M₀]
    [ChartedSpace (Minkowski d) M₀] [HasGroupoid M₀ (gxGroupoid (isom d) (Minkowski d))]
    (hGH : (flatCausality d M₀).GloballyHyperbolic) :
    ∃ Mbar : Dev (flatGeometry d).toGeometry.forgetLt.toPreGeometry
      (flatStr flat_isCompact_Jplus_inter_Jminus flat_isCompact_Jminus_inter_Jplus M₀), Mbar.IsUniversal := by
  haveI : SecondCountableTopology M₀ := flat_secondCountableTopology (d := d) M₀
  obtain ⟨S, hS⟩ := flatGerochGH (FlatSpacetime.of (d := d) M₀) hGH
  have hc : (flatGeometry d).causality (flatStr flat_isCompact_Jplus_inter_Jminus flat_isCompact_Jminus_inter_Jplus M₀) =
      flatCausality d M₀ := causality_flatStr M₀
  exact cbg (𝔊 := (flatGeometry d).toGeometry.forgetLt)
    (flatStr flat_isCompact_Jplus_inter_Jminus flat_isCompact_Jminus_inter_Jplus M₀)
    (show ((flatGeometry d).causality _).GloballyHyperbolic from hc ▸ hGH) (S := S)
    (Causality.forgetLt_isCauchySurface.2 (show ((flatGeometry d).causality _).IsCauchySurface S from hc ▸ hS))

/-- The case of Minkowski space. -/
theorem flat_forgetLt_cbg_minkowski :
    ∃ Mbar : Dev (flatGeometry d).toGeometry.forgetLt.toPreGeometry
      (flatStr flat_isCompact_Jplus_inter_Jminus flat_isCompact_Jminus_inter_Jplus (Minkowski d)), Mbar.IsUniversal :=
  flat_forgetLt_cbg_gh (gh_minkowskiSpace (d := d))

/-- **A rigid geometry with the restart property, by the short list, whose second relation is empty**, with a globally hyperbolic
spacetime which has a Cauchy surface. -/
theorem ShortGeometry.exists_events (d : ℕ) : ∃ 𝔖 : ShortGeometry.{0}, 𝔖.Rigid ∧ 𝔖.RestartFuture ∧ 𝔖.RestartPast ∧
    (∀ {M : Type} [TopologicalSpace M] (s : 𝔖.Str M) (U : Opens M) (x y : M), ¬ (𝔖.causality s).lt U x y) ∧
    ∃ (s : 𝔖.Str (Minkowski d)) (S : Set (Minkowski d)), (𝔖.causality s).GloballyHyperbolic ∧ (𝔖.causality s).IsCauchySurface S := by
  have hGH := gh_minkowskiSpace (d := d)
  obtain ⟨S, hS⟩ := flatGerochGH (FlatSpacetime.of (d := d) (Minkowski d)) hGH
  have hc : (flatGeometry d).causality
      (flatStr flat_isCompact_Jplus_inter_Jminus flat_isCompact_Jminus_inter_Jplus (Minkowski d)) =
        flatCausality d (Minkowski d) := causality_flatStr (Minkowski d)
  exact ⟨.ofGeometry (flatGeometry d).toGeometry.forgetLt, ShortGeometry.rigid_ofGeometry _, ShortGeometry.restartFuture_ofGeometry _,
    ShortGeometry.restartPast_ofGeometry _, fun _ _ _ _ h => h,
    flatStr flat_isCompact_Jplus_inter_Jminus flat_isCompact_Jminus_inter_Jplus (Minkowski d), S,
    show ((flatGeometry d).causality _).GloballyHyperbolic from hc ▸ hGH,
    Causality.forgetLt_isCauchySurface.2 (show ((flatGeometry d).causality _).IsCauchySurface S from hc ▸ hS)⟩

end CBG

end Causal
