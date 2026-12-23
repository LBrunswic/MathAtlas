import Causal.Model.EAlphaCurves
import Causal.Remarks.EModelsBPrime

/-!
# The causal structure of the model spaces `E_α` and of `E_{≥0}`-manifolds, assembled

**`defi:causal_Ealpha`** — `ETT.tex:1335`.

> The causal and chronological orders of $\mass{\alpha}$ give rise to a sheaf with values in
> $\mathbf{C}$: for $\U\subset \mass{\alpha}$ open and $x,y\in \U$, one sets $x\leq_\U y$ (resp.
> $x\ll_\U y$) if and only if there is a future causal (resp. chronological) curve from $x$ to $y$
> in $\U$. On any $\mass{\geq0}$-manifold $M$ there is then a unique causal structure inducing that
> of $\mass{\alpha}$ in every chart, and $I^\pm(x)$ is always an open --- possibly empty --- subset
> of $M$. For $\alpha>0$ the singular line is timelike, hence locally chronal.
> (`ETT.tex:1336–1341`)

`causal_Ealpha` states the four sentences together; the parts are proved in
`Causal.Model.EAlphaCurves`, `Causal.Port.E0Causality`, `Causal.Remarks.EModelsBPrime` and
`Causal.Model.Massive`.

## Hypothesis checklist

| paper | here |
|---|---|
| « a sheaf with values in `𝐂` » | ✓ `massive κ`, `E0.causality` are `Causality`s, which glue (DEC-167, DEC-308) |
| future causal, chronological curves of `E_α`, `α > 0` | ✓ `IsFutureCausalCurve`, `IsFutureChronalCurve`: brunswic2021cauchy's (`BTZ_1.tex:218`) in the flat charts, future-directed in time on the singular line |
| future causal, chronological curves of `E₀` | ✓ as ruled (DEC-33, DEC-150): along them some developments are locally related in `𝐌³` |
| `E_{≥0}`-manifold; « inducing that of `E_α` in every chart » | ✓ as ruled (DEC-25, DEC-152): `IsAtlasCausalityDEC25`, every chart of the maximal a.e. atlas and every `X_A`-chart an isomorphism |
| « unique » | ✓ outright |
| `I^±(x)` open, « possibly empty » | ✓ in every open `U`; empty at a BTZ point: `EModelsBPrime.causal_Ealpha_e0_Iminus_eq_empty` |
| « timelike, hence locally chronal » | ✓ at the model; in a chart of `M`, `EModelsBPrime.causal_Ealpha_lt_singLine` |

## SCOPE (disclosed)

* The metric is not formalized: `E_α`, `α > 0`, is `ℝ × C_α` with the cone's distance
  (`Causal.Model.Cone`), its flat charts are those of `Causal.Model.EAlphaGX`, and the curves are
  read in them.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

attribute [local instance] MassAModelsInstance.massAModelSingularGX

universe u

/-- **`defi:causal_Ealpha`** (`ETT.tex:1335–1341`), assembled: at every `E_κ`, `κ > 0`, `≤_U` and
`≪_U` are given by the future causal and chronological curves of `U`; so they are at `E₀`, for the
curves of its developing map (DEC-150, DEC-33); every `E_{≥0}`-manifold (DEC-25) has exactly one
causality that induces the model's in every chart, and `I^±_U(x)` is open for it; for `κ > 0` the
singular line is chronal near each of its points, in every open set. -/
theorem causal_Ealpha :
    (∀ (κ : ℝ) [Fact (0 < κ)] (U : Opens (Massive κ)) (x y : Massive κ),
      ((massive κ).le U x y ↔ ∃ γ, IsFutureCausalCurve U γ ∧ γ 0 = x ∧ γ 1 = y) ∧
      ((massive κ).lt U x y ↔ ∃ γ, IsFutureChronalCurve U γ ∧ γ 0 = x ∧ γ 1 = y)) ∧
    (∀ (U : Opens E0) (x y : E0),
      (E0.causality.le U x y ↔ ∃ a b : ℝ, a ≤ b ∧ ∃ c : ℝ → E0,
        CurveOn (E0.relOn E0.Le) U c a b ∧ c a = x ∧ c b = y) ∧
      (E0.causality.lt U x y ↔ ∃ a b : ℝ, a < b ∧ ∃ c : ℝ → E0,
        CurveOn (E0.relOn E0.Lt) U c a b ∧ c a = x ∧ c b = y)) ∧
    (∀ (M : Type u) [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M],
      (∀ x ∈ Sing (Flat.isom 2) (Minkowski 2) M, ∃ o,
        ∃ e : OpenPartialHomeomorph M (MassAModel o), IsAEChart (Flat.isom 2) (Minkowski 2) e ∧
          x ∈ e.source) →
      ∃ C : Causality M, IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality ∧
        (∀ C' : Causality M, IsAtlasCausalityDEC25 (Flat.isom 2) C' (minkowski 2)
          massAModelCausality → C' = C) ∧
        ∀ (U : Opens M) (x : M), IsOpen (C.Iplus U {x}) ∧ IsOpen (C.Iminus U {x})) ∧
    ∀ (κ : ℝ) [Fact (0 < κ)] (W : Opens (Massive κ)) (t : ℝ),
      ((t, Cone.apex) : Massive κ) ∈ W → ∃ ε > 0,
        (massive κ).ChronalCurveOn W (fun τ => (τ, (Cone.apex : Cone κ))) (t - ε) (t + ε) := by
  refine ⟨fun κ _ U x y => ⟨massive_le_iff_exists_futureCausalCurve,
    massive_lt_iff_exists_futureChronalCurve⟩, fun U x y => ⟨Iff.rfl, Iff.rfl⟩,
    fun M _ _ hcov => ?_, fun κ _ W t ht => ?_⟩
  · obtain ⟨C, hC, huniq, hop⟩ := EModelsBPrime.causal_Ealpha_manifolds (M := M) hcov
    exact ⟨C, hC, fun C' hC' => huniq C' hC'.2.2 (hC'.isoChartsCover hcov), hop⟩
  · obtain ⟨ε, hε, h, -⟩ := singLine_locallyChronal ht
    exact ⟨ε, hε, h⟩

end Causal
