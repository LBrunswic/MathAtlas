import Lorentz.QuasilinearFrontier.Component
import Lorentz.QuasilinearUniqueness
import Lorentz.BornInfeldMghds.Theorems
import Lorentz.ConvexCausality.Relations
import Causal.NestedClosed

/-!
# The subluminal wave equations are causal equations with local uniqueness

Programme target T-loc-common-development-component. The instance of `Causal.IsCausalEquation` and `Causal.LocallyUnique`
(`QuasilinearFrontier.Component`): every hypothesis is proved, nothing is cited. Source: Eperon–Reall–Sbierski 1802.03020,
`ghd_02_19.tex`, (4.61), Proposition 4.63, Theorem 4.64 (Steps 3 to 5), Theorem 4.80, Theorem 3.45. **No label is marked**: Theorems 4.64
and 3.45 have their marks in `Lorentz.QuasilinearUniqueness` and `Lorentz.BornInfeldGHDs`; Theorem 4.80, whose row has no mark (OQ-188), is in
`Lorentz.SubluminalMughd`.

* `WaveData.isCausalEquation`: `D.Solves F`, with `waveCausality` (the causality of `g(u, du)`, time-oriented to increasing `x⁰`).
* `WaveData.isGHD_iff_isHyperbolicDevelopment`: a GHD is a `Causal.IsHyperbolicDevelopment`.
* `WaveData.locallyUnique`: Proposition 4.63 and the restart.
* `WaveData.exists_isMaximalMGHD`: `LocallyUnique.exists_isLargest_of_slower` applied: the conclusion of Theorem 4.80 from an m-GHD.
* `BornInfeld.not_exists_isLargestDevelopment`: for the data of Theorem 3.45 all the hypotheses hold, all the solutions are slower than
  Minkowski space, for which `S = {x⁰ = 0}` is acausal, there are developments, and there is no largest one.
* `waveData_exists_isLargestDevelopment`: `LocallyUnique.exists_isLargestDevelopment_of_faster` applied to the linear wave equation, in every
  dimension, with `T` the causality of Minkowski space.

## Hypothesis checklist

| paper | here |
|---|---|
| `g`, `F` smooth | ✓ `ContDiff ℝ ∞` |
| the equation is subluminal | ⚠ added for the instance: `waveCausality` is defined for a subluminal `g`, where Minkowski space gives the time orientation |
| data on a connected embedded spacelike `S` | ✓ `WaveData`, `ConnectedSpace` or `PreconnectedSpace` |
| `S` acausal for Minkowski (4.80) | ✓ carried |

## SCOPE (disclosed)

* For an equation which is not subluminal, the causality of a solution needs a choice of the time orientation, as a function of the
  solution; it is not made here. The theorems for (4.62) are in `Lorentz.UniqueMaximalGhd`, without `IsCausalEquation`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.Quasilinear

universe u v w

namespace WaveData

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {g : ℝ → ((ℝ × X) →L[ℝ] ℝ) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ} {F : ℝ → ((ℝ × X) →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] {D : WaveData g K Sig}
  (hsub : IsSubluminal g) (hg : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ g p.1 p.2))
include hg

/-- **The solutions of a subluminal (4.61), with their data, are a causal equation.** -/
theorem isCausalEquation : Causal.IsCausalEquation (D.Solves F) (waveCausality hsub) := by
  haveI := FiniteDimensional.proper ℝ X
  have key : ∀ U u, D.Solves F U u → IsForwardCausalityOf g (waveCausality hsub u) u U := fun U u h ↦ (D.solves_facts hsub hg U u h).1.2
  refine ⟨D.solves_solutionLocal, D.solves_solutionRestricts, D.solves_solutionsGlue, waveCausality_causalityFollows hsub,
    fun U u h ↦ (key U u h).isCausalityOf.causallyArcConnectedOn, fun U u h ↦ ?_,
    fun U u h ↦ (key U u h).isCausalityOf.chronalNeighboursOn⟩
  obtain ⟨k, σ, -, e⟩ := key U u h
  have e' := (Causal.LocalCausality.restrict_toSubtype_eq_iff_extend _).1 e
  have hlip := (metric_isCkMetric k hg (h.1.contDiffOn.of_le (by rfl))).isLocallyLipschitz_of_one_le
    (show ((1 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  intro O hO x y z
  have a := σ.ambientCausality_pushUpOn hlip U O hO (x := x) (y := y) (z := z)
  exact ⟨fun h1 h2 ↦ (e' O hO x z).2.2 (a.1 ((e' O hO x y).2.1 h1) ((e' O hO y z).1.1 h2)),
    fun h1 h2 ↦ (e' O hO x z).2.2 (a.2 ((e' O hO x y).1.1 h1) ((e' O hO y z).2.1 h2))⟩

/-- A GHD is a hyperbolic development of the causal equation. -/
theorem isGHD_iff_isHyperbolicDevelopment [PreconnectedSpace Sig] {U : Opens (ℝ × X)} {u : ℝ × X → ℝ} :
    D.IsGHD F U u ↔ Causal.IsHyperbolicDevelopment (D.Solves F) (waveCausality hsub) D.surface U u := D.isGHD_iff hsub hg

/-- **Local uniqueness**: Proposition 4.63 and Steps 3 to 5 of Theorem 4.64. -/
theorem locallyUnique [PreconnectedSpace Sig] (hF : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ F p.1 p.2)) :
    Causal.LocallyUnique (D.Solves F) (waveCausality hsub) D.surface := by
  intro U₁ u₁ U₂ u₂ h₁ h₂
  have hiff := fun U u ↦ isGHD_iff_isHyperbolicDevelopment (D := D) (F := F) hsub hg (U := U) (u := u)
  constructor
  · obtain ⟨O, a, b, c⟩ := ers_prop_4_63_printed hg hF ((hiff _ _).2 h₁) ((hiff _ _).2 h₂)
    exact ⟨O, a, b.2.1, c, ((hiff _ _).1 b).1.cauchy⟩
  · intro O hO
    exact IsCausalityOf.sliceRestart (smoothUniqueNear _ g F hg hF) hg h₁.1.solves.1
      (D.solves_facts hsub hg U₁ u₁ h₁.1.solves).1.2.isCausalityOf h₂.1.solves.1 h₁.2 h₁.1.cauchy hO

/-- Every solution is slower than Minkowski space. -/
theorem curveNestedOn_of_solves (U : Opens (ℝ × X)) (u : ℝ × X → ℝ) (h : D.Solves F U u) :
    Causal.Causality.CurveNestedOn (waveCausality hsub u) (minkowskiTime X).causality U :=
  (D.solves_facts hsub hg U u h).1.2.curveNestedOn (hsub.isSubluminalOn (Solves.isHyperbolicOn hg h))

include hsub in
/-- **The conclusion of Theorem 4.80 by the abstract theorem**, from one m-GHD. -/
theorem exists_isMaximalMGHD [ConnectedSpace Sig] (hF : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ F p.1 p.2))
    (hac : (minkowskiTime X).causality.IsAcausal D.surface) (hex : ∃ U u, D.IsMGHD F U u) : ∃ U u, D.IsMaximalMGHD F U u := by
  have hiff := fun U u ↦ D.isMGHD_iff (F := F) (U := U) (u := u) hsub hg hac
  obtain ⟨-, h⟩ := (locallyUnique (D := D) hsub hg hF).exists_isLargest_of_slower (isCausalEquation hsub hg)
    ⟨range_nonempty _, D.isPreconnected_surface⟩ (minkowskiTime_isCausal X) hac
    fun U u h ↦ curveNestedOn_of_solves hsub hg U u h.1.solves
  obtain ⟨U, u, h0⟩ := hex
  obtain ⟨⟨a, b⟩, c⟩ := (hiff U u).1 h0
  obtain ⟨W, w, ⟨h1, h2⟩, h3⟩ := h ⟨U, u, ⟨a, c⟩, b⟩
  refine ⟨W, w, (hiff W w).2 ⟨⟨h1.1, h2⟩, h1.2⟩, fun U' u' h' ↦ ?_⟩
  obtain ⟨⟨a, b⟩, c⟩ := (hiff U' u').1 h'
  exact h3 U' u' ⟨a, c⟩ b

end WaveData

/-- **Slower alone is not enough** (Theorem 3.45, Born–Infeld): there are data on `{x⁰ = 0}`, acausal for Minkowski space, for which
solutions are locally unique and slower than Minkowski space, there are developments, and there is no largest one. -/
theorem BornInfeld.not_exists_isLargestDevelopment : ∃ D : WaveData (biForm 1) ℝ ℝ, D.surface = {x | x.1 = 0} ∧
    (minkowskiTime ℝ).causality.IsAcausal D.surface ∧ ∃ cau : (ℝ × ℝ → ℝ) → Causal.Causality (ℝ × ℝ),
      Causal.IsCausalEquation (D.Solves fun _ _ ↦ 0) cau ∧ Causal.LocallyUnique (D.Solves fun _ _ ↦ 0) cau D.surface ∧
      (∀ U u, D.Solves (fun _ _ ↦ 0) U u → Causal.Causality.CurveNestedOn (cau u) (minkowskiTime ℝ).causality U) ∧
      (∃ U u, Causal.IsHyperbolicDevelopment (D.Solves fun _ _ ↦ 0) cau D.surface U u) ∧
      ¬ ∃ U u, Causal.IsLargestDevelopment (D.Solves fun _ _ ↦ 0) cau D.surface U u := by
  obtain ⟨D, Ua, Ub, Φa, Φb, hS, -, -, ha, hb, x, hx, hne⟩ := ers_theorem_3_45
  have hsub : IsSubluminal (F := ℝ) (biForm 1) := biForm_isSubluminal one_pos
  have hg := contDiff_biForm 1 ∞
  have hiff := fun U u ↦ WaveData.isGHD_iff_isHyperbolicDevelopment (D := D) (F := fun _ _ ↦ 0) hsub hg (U := U) (u := u)
  refine ⟨D, hS, ?_, waveCausality hsub, WaveData.isCausalEquation hsub hg, WaveData.locallyUnique hsub hg contDiff_const,
    WaveData.curveNestedOn_of_solves hsub hg, ⟨Ua, Φa, (hiff _ _).1 ha⟩, ?_⟩
  · rw [hS]; exact isAcausal_slice 0
  · rintro ⟨U, u, -, h⟩
    exact hne (((h _ _ ((hiff _ _).1 ha)).2 hx.1).symm.trans ((h _ _ ((hiff _ _).1 hb)).2 hx.2))

/-- **The faster case, with every hypothesis proved**: the data `u = 0`, `du = dt` on `{t = 0}` for the linear wave equation on `ℝ × X`.
Every solution has the causality of Minkowski space, which is `T`. -/
theorem waveData_exists_isLargestDevelopment (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] :
    ∃ U u, Causal.IsLargestDevelopment ((waveData X).Solves fun _ _ ↦ 0) (waveCausality (waveG_isSubluminal X)) (waveData X).surface
      U u := by
  haveI := FiniteDimensional.proper ℝ X
  haveI : ConnectedSpace X := inferInstance
  have hS := waveData_surface X
  have hGH : (minkowskiTime X).causality.GloballyHyperbolic := minkowskiTime_globallyHyperbolic
  have hT := (minkowskiTime X).causality_tarentin
  have hC : (minkowskiTime X).causality.IsCauchySurface (waveData X).surface := by rw [hS]; exact minkowskiTime_isCauchySurface
  refine (WaveData.locallyUnique (D := waveData X) (waveG_isSubluminal X) (contDiff_waveG X ∞) contDiff_const).exists_isLargestDevelopment_of_faster
    (WaveData.isCausalEquation (waveG_isSubluminal X) (contDiff_waveG X ∞)) ⟨range_nonempty _, (waveData X).isPreconnected_surface⟩
    (minkowskiTime_isCausal X) (minkowskiTime X).causality_causallyArcConnected
    (Metric.causality_noCausalEndpoint (minkowski_isCkMetric X 2) (minkowskiTime X))
    (fun p ↦ Causal.Causality.localLimitsAt_of_stronglyCausal (minkowskiTime X).causality_causallyArcConnected (hGH.stronglyCausal hT)
      ⟨⊤, trivial, fun z hz ↦ (hGH.isClosed_le_and_isClosed_J hT).1.closure_subset hz.1⟩)
    (fun I γ h y hy z hz ↦ (hC I γ h).unique hy hz)
    (fun U u _ ↦ by rw [waveCausality_waveG]; exact fun _ _ _ h ↦ h) ⟨⊤, exU X, ⟨⟨⟨?_, fun _ _ ↦ ⟨rfl, rfl⟩⟩, fun _ _ ↦ trivial, ?_⟩, ?_⟩⟩
  · exact ⟨contDiff_fst.contDiffOn, fun _ _ ↦ waveG_isLorentzForm X _ _, fun x _ ↦ by rw [fderiv_fderiv_exU, formTrace_zero]⟩
  · rw [waveCausality_waveG]; exact hC
  · rw [waveCausality_waveG]; exact Causal.Causality.globallyHyperbolicOn_top.2 hGH

end Lorentz.Quasilinear
