import Lorentz.QuasilinearEquation.Theorems
import Lorentz.QuasilinearFrontier.Ers

/-!
# ERS Theorems 4.79 and 4.80 without the hypothesis `hstay`

Programme targets T-loc-quasilinear-equation and T-loc-quasilinear-frontier (`programme/roadmap.toml`; layer 3, model
`quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:880`, `:1055–1074`.

> Moreover, $\gamma([0,1]) \subseteq U_2$, since $\gamma(0) \in U_2$ and by the smoothness of $u_2$, $\gamma$ is also a past directed null
> geodesic in the globally hyperbolic $U_2$ -- hence, it cannot leave $U_2$ without first crossing $S$. (`:880`)

* `WaveData.frontierStaysIn_of_isGHD`: `FrontierStaysIn` for two GHDs of the same data and a common one (Theorem 4.64, Step 2).
* `WaveData.ers_theorem_4_79_printed_of_restart`, `ers_theorem_4_80_printed_of_restart`: the `_printed` theorems with five hypotheses.

## Hypothesis checklist

| paper | here |
|---|---|
| as in `Theorems` | the same, less `hstay` |

## SCOPE (disclosed)

* `hex`, `hDm`, `hG`, `hlocal`, `hstep` stay named; `hstep` is proved in `Lorentz.QuasilinearSlice`. In `hlocal` and `hstep` the first development is an m-GHD.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff
set_option maxSynthPendingDepth 3
noncomputable section
namespace Lorentz
namespace Quasilinear
universe u v w

namespace WaveData
variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {g : ℝ → ((ℝ × X) →L[ℝ] ℝ) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ} {F : ℝ → ((ℝ × X) →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] [PreconnectedSpace Sig] (D : WaveData g K Sig)
  (hsub : IsSubluminal g) (hg : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ g p.1 p.2))
include hg

/-- **The hypothesis `hstay` of `ers_theorem_4_79_printed` and `ers_theorem_4_80_printed`**, for two GHDs. -/
theorem frontierStaysIn_of_isGHD {U₁ U₂ O : Opens (ℝ × X)} {u₁ u₂ : ℝ × X → ℝ} (h₁ : D.IsGHD F U₁ u₁)
    (h₂ : D.IsGHD F U₂ u₂) (hO : O ≤ U₁ ⊓ U₂) (hD : D.IsGHD F O u₁) (hu : EqOn u₁ u₂ O) :
    (waveCausality hsub u₁).FrontierStaysIn U₁ D.surface O ((U₁ ⊓ U₂ : Opens (ℝ × X)) : Set (ℝ × X)) := by
  have hn : ∀ n : ℕ, (n : ℕ∞ω) ≤ ∞ := fun n ↦ by exact_mod_cast le_top
  obtain ⟨d₁, g₁⟩ := (D.isGHD_iff hsub hg).1 h₁
  obtain ⟨d₂, g₂⟩ := (D.isGHD_iff hsub hg).1 h₂
  exact IsForwardCausalityOf.frontierStaysIn hsub (D.solves_facts hsub hg U₁ u₁ h₁.1).1.2
    (D.solves_facts hsub hg U₂ u₂ h₂.1).1.2 (hg.of_le (hn 2)) (h₁.1.1.contDiffOn.of_le (hn 3)) g₁ d₁.cauchy g₂ d₂.cauchy
    ⟨hO, hD.2.1, hu, ((D.isGHD_iff hsub hg).1 hD).1.cauchy⟩

variable (hmacausal : (minkowskiTime X).causality.IsAcausal D.surface)
  (hex : ∃ U u, D.IsGHD F U u)
  (hDm : ∀ U u, D.IsGHD F U u → ∃ W : Opens (ℝ × X), W ≤ U ∧ D.surface ⊆ W ∧
    (minkowskiTime X).causality.GloballyHyperbolicOn W ∧ (minkowskiTime X).IsTimelikeCauchyOn ∞ W D.surface)
  (hG : ∀ U u, Causal.IsDevelopment (D.Solves F) (waveCausality hsub) D.surface U u →
    (waveCausality hsub u).GloballyHyperbolicOn U)
  (hlocal : ∀ U₁ u₁ U₂ u₂, D.IsMGHD F U₁ u₁ → D.IsGHD F U₂ u₂ → ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O)
  (hstep : ∀ U₁ u₁ U₂ u₂, D.IsMGHD F U₁ u₁ → D.IsGHD F U₂ u₂ → ∀ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ → EqOn u₁ u₂ O →
    (waveCausality hsub u₁).SliceRestart U₁ D.surface O ((U₁ ⊓ U₂ : Opens (ℝ × X)) : Set (ℝ × X)) (fun _ ↦
      ∃ O' ≤ U₁ ⊓ U₂, D.IsGHD F O' u₁ ∧ EqOn u₁ u₂ O' ∧ O < O'))
include hsub hmacausal hex hDm hG hlocal hstep

/-- **ERS Theorem 4.79 in the paper's words, Step 2 of Theorem 4.64 proved.** -/
theorem ers_theorem_4_79_printed_of_restart : ∃ U u, D.IsMUGHD F U u :=
  D.ers_theorem_4_79_printed hsub hg hmacausal hex hDm hG hlocal
    (fun _ _ _ _ h₁ h₂ _ hO hD hu ↦ D.frontierStaysIn_of_isGHD hsub hg h₁.1 h₂ hO hD hu) hstep

/-- **ERS Theorem 4.80 in the paper's words, Step 2 of Theorem 4.64 proved.** -/
theorem ers_theorem_4_80_printed_of_restart : ∃ U u, D.IsMaximalMGHD F U u :=
  D.ers_theorem_4_80_printed hsub hg hmacausal hex hDm hG hlocal
    (fun _ _ _ _ h₁ h₂ _ hO hD hu ↦ D.frontierStaysIn_of_isGHD hsub hg h₁.1 h₂ hO hD hu) hstep

end WaveData
end Quasilinear
end Lorentz
