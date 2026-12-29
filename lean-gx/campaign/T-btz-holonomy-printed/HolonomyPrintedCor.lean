import GXScaffold.BTZ.HolonomyPrinted
import GXScaffold.BTZ.CuspCauchy

/-!
# btz l.1153 in the words of l.227

Target T-btz-holonomy-printed. `GX.HolonomyPrinted.isAdmissible_holonomy` with « Cauchy-compact » as l.227 has it, by
`GX.CuspCauchy.isCauchyComplete_reg_e0` and `GX.CuspCauchy.isCauchyComplete_regFlat` (T-btz-cusp-cauchy).
-/

namespace GX

open Set

namespace HolonomyPrinted

open EGeZeroBridge E0Class BTZAdm

/-- **The holonomy of a globally hyperbolic Cauchy-compact `𝔼₀`-manifold is admissible** (l.1153–1155), with the notations of l.1124–1140: `M` is connected,
Cauchy-maximal among the `𝔼_A`-manifolds, for any `A` that contains `0`, there is a smooth space-like Cauchy surface that is compact, or only metrically
complete, and `μ` is a marking. -/
theorem isAdmissible_holonomy_of_isCauchyCompact {M : Type} [TopologicalSpace M] [SingularGXStructure (Causal.Flat.isom 2) (Causal.Minkowski 2) M]
    [T2Space M] [ConnectedSpace M] {C : Causal.Causality M} (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic)
    (hK : CuspCauchy.IsCauchyCompact C ∨ CuspCauchy.IsCauchyComplete C) {A : Set ℝ} (hA : (0 : ℝ) ∈ A) (hmax : IsCauchyMaximal C A)
    {g s : ℕ} (hgs : 0 < 2 * (g : ℤ) - 2 + s) {x₀ : regOpens M}
    {D : Causal.UniversalCover (regFlat M) x₀ → Causal.Minkowski 2}
    {ρ : Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) →* Causal.Flat.isom 2}
    (hpair : Causal.Flat.IsDevelopingPair (M := regFlat M) x₀ D ρ) (μ : Marking M g s x₀) :
    IsAdmissible ((ρ.comp Causal.UniversalCover.deckHom).comp μ.equiv.toMonoidHom) := by
  obtain ⟨h1, h2, h3⟩ := CuspCauchy.isCauchyComplete_reg_e0 hC hM hG hA hmax hK.symm
  exact isAdmissible_holonomy hC hM hG (CuspCauchy.isCauchyComplete_regFlat h1 h2 h3) hgs hpair μ

end HolonomyPrinted

end GX
