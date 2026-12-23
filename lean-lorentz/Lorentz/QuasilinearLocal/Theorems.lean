import Lorentz.QuasilinearSlice.Smooth
import Lorentz.QuasilinearLocal.Proposition

/-!
# The neighbourhood `DS_p` for all solutions, and ERS Theorems 4.75, 4.79, 4.80 with Proposition 4.63 proved

Programme target T-loc-quasilinear-local-development (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:843`, `:850`, `:1001–1022`, `:1055–1074`.

Theorem 4.64, Remark 4.67 and Corollaries 4.68, 4.69, 4.71 are in `Lorentz.QuasilinearUniqueness`.

`g` and `F` are smooth. The theorems `…_of_prop_4_63` of `Lorentz.Quasilinear.WaveData`, their hypothesis `hlocal` given by `ers_prop_4_63_printed`:

* `ers_theorem_4_64_component_smooth`: the maximal common GHD is the component of `U₁ ∩ U₂` that contains `S` (`:850`); no cited hypothesis is left.
* `ers_theorem_4_79_smooth`, `ers_theorem_4_80_smooth`: left `hex`, `hDm`, `hG`; `hDm` is proved in `Lorentz.HypersurfaceDevelopment`.
* `ers_theorem_4_75_eqOn_of_data`: the agreement of local developments of the same data; `localUniq` proved, left `hmeet` and `hσ`.
* `eqOn_of_solves`: a solution on the domain of a connected development, with the same data, is that development. Nothing is asked of its metric.
* `exists_localDevelopment_forall`: **the paper's `DS_p`: one neighbourhood, globally hyperbolic with Cauchy surface `S_p`, on which every solution
  with the data on `S_p` is equal to `u₁`.** `UniqueNear` compares two solutions; the restart of Theorem 4.64 makes the neighbourhood one for all.

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth, Lorentz metric valued | ✓ smooth; ⚠ weakened: Lorentzian along the solutions only |
| `F` smooth, `F(0, 0) = 0` | ✓ smooth; `F(0, 0) = 0` ⚠ not asked |
| two GHDs of the same data on a connected `S` | ✓ `IsGHD`, `[PreconnectedSpace Sig]`; a point of `S` is given in the component form |
| `U₁ ∩ U₂` | not asked connected |
| 4.79, 4.80: `S` acausal for Minkowski | ✓ carried |
| 4.75: the integral curves of `N` | ⚠ named: `hmeet`, `hσ` |

## SCOPE (disclosed)

* Theorem 4.82 is not here: as printed it is in `Lorentz.GluedRestart`.
* `DS_p` depends on `u₁`, one given solution near `p`, as in the paper, where `W_p ⊆ U₁ ∩ U₂`. That a solution exists is not proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

namespace WaveData

universe u v w

private theorem natCast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top

section General

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] {D : WaveData g K Sig}
  {u₁ u₂ : V → ℝ} {U₁ U₂ : Opens V}

/-! ### One neighbourhood for all solutions -/

section Uniform

variable (hU : UniqueNear g F) (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
include hU hg

/-- **A solution on the domain of a connected development, with the same data, is that development.** `(U₁, g(u₁, du₁))` is globally hyperbolic with Cauchy
surface `S ∩ U₁`; `S` need not be contained in `U₁`. Of `g(u₂, du₂)` nothing is asked. -/
theorem eqOn_of_solves {h₁ : IsHyperbolicOn g u₁ U₁} (σ₁ : TimeOrientation (metric h₁)) (hs₁ : D.Solves F U₁ u₁)
    (hs₂ : D.Solves F U₁ u₂) (hG : σ₁.ambientCausality.GloballyHyperbolicOn U₁)
    (hC : σ₁.ambientCausality.IsCauchySurfaceOn U₁ (D.surface ∩ U₁)) (hconn : IsPreconnected (U₁ : Set V)) : EqOn u₁ u₂ U₁ := by
  haveI := FiniteDimensional.proper ℝ V
  have hG' := σ₁.ambientCausality_globallyHyperbolicOn_iff.1 hG
  have hC' := σ₁.ambientCausality_isCauchySurfaceOn_iff.1 hC
  have hloc := D.localUniqueness hU (hg.of_le (natCast_le_infty 2)) σ₁ hs₁.1 le_rfl hs₁.2 hs₂
  have hcom := Causal.Causality.ers_prop_4_63_globallyHyperbolicOn_secondCountable (U₁ := U₁) (U₂ := U₁)
    (Causal.agreementGlues_eqOn u₁ u₂) hG hC (σ₁.ambientCausality_causallyArcConnectedOn U₁) (by rwa [inf_idem])
  have key := ers_theorem_4_64 (U₂ := U₁) (u₂ := u₂) σ₁ (hg.of_le (natCast_le_infty 1))
    (hs₁.1.contDiffOn.of_le (natCast_le_infty 2)) hG' hC' (by rwa [inf_idem]) ⟨_, hcom.1⟩
    (fun O _ q _ ↦ ⟨fun _ x hx ↦ ?_, fun _ x hx ↦ ?_⟩)
    (fun O hO ↦ sliceRestart_isCommonDevelopment hU hg hs₁.1 hs₂.1 σ₁ hG' hC' hO)
  · have h := key.1
    rwa [inf_idem] at h
  all_goals
    obtain ⟨⟨-, s, -, h⟩, -⟩ := hx
    rw [inf_idem]
  · exact σ₁.ambientCausality.le_mem_right h
  · exact σ₁.ambientCausality.le_mem_left h

/-- **The neighbourhood `DS_p` of the proof of Prop 4.63, for all solutions** (`ghd_02_19.tex:843`): `u₁` a solution with the data on an open `W ∋ p`, `p ∈ S`. There is
an open neighbourhood `O ⊆ W` of `p`, connected, globally hyperbolic for `g(u₁, du₁)` with Cauchy surface `S ∩ O`, such that every solution
on `O` with the data on `S ∩ O` is equal to `u₁` on `O`. -/
theorem exists_localDevelopment_forall {W : Opens V} {h₁ : IsHyperbolicOn g u₁ W} (σ₁ : TimeOrientation (metric h₁)) (hs₁ : D.Solves F W u₁)
    {p : Sig} (hp : D.emb p ∈ W) : ∃ O : Opens V, D.emb p ∈ O ∧ O ≤ W ∧ IsPreconnected (O : Set V) ∧
      σ₁.ambientCausality.GloballyHyperbolicOn O ∧ σ₁.ambientCausality.IsCauchySurfaceOn O (D.surface ∩ O) ∧
      ∀ v, D.Solves F O v → EqOn u₁ v O := by
  obtain ⟨O, h1, h2, -, h4, h5, h6⟩ := D.exists_localDevelopment hU (hg.of_le (natCast_le_infty 2)) σ₁ hs₁.1 le_rfl hs₁.2 hs₁ hp
  refine ⟨O, h1, h2, h6, h4, h5, fun v hv ↦ ?_⟩
  have h' : IsHyperbolicOn g u₁ O := ⟨fun x hx ↦ h₁.lorentz x (h2 hx), h₁.continuousOn.mono h2⟩
  have e := σ₁.restrictOfLE_globallyHyperbolic_iff h2
  exact eqOn_of_solves (h₁ := h') hU hg (σ₁.restrictOfLE h2) (D.solves_solutionRestricts h2 hs₁) hv
    ((σ₁.restrictOfLE h2).ambientCausality_globallyHyperbolicOn_iff.2 (e.2 h4))
    ((σ₁.restrictOfLE_isCauchySurfaceOn_iff h2 le_rfl).2 h5) h6

end Uniform

/-! ### The component form of Theorem 4.64, and Theorem 4.75 -/

section Smooth

variable [PreconnectedSpace Sig] (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
  (hF : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2))
include hg hF

/-- **The MCGHD is the component of `U₁ ∩ U₂` that contains `S`** (`:850`), no cited hypothesis. -/
theorem ers_theorem_4_64_component_smooth (h₁ : D.IsGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂) {s₀ : V} (hs₀ : s₀ ∈ D.surface) :
    IsGreatest {O | O ≤ U₁ ⊓ U₂ ∧ D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O} (Causal.componentOpens (U₁ ⊓ U₂) s₀) :=
  ers_theorem_4_64_component_of_prop_4_63 hg hF h₁ h₂ hs₀ (ers_prop_4_63_printed hg hF h₁ h₂)

omit [PreconnectedSpace Sig] in
/-- **ERS Theorem 4.75, the agreement of local developments `(Dᵢ, wᵢ)` of the same data `𝒟`**: `S ∩ Dᵢ` is a Cauchy surface of `Dᵢ`. Prop 4.63 in the components
of the overlaps, the field `localUniq` of `Causal.Causality.RestartsIn`, is proved. Left: a component of `Dᵢ ∩ Dⱼ` meets `S`, and the time orientations agree on `S`. -/
theorem ers_theorem_4_75_eqOn_of_data (𝒟 : WaveData g K Sig) {ι : Type*} {U : ι → Opens V} {w : ι → V → ℝ}
    {h : ∀ i, IsHyperbolicOn g (w i) (U i)} (σ : ∀ i, TimeOrientation (metric (h i))) (hw : ∀ i, 𝒟.Solves F (U i) (w i))
    (hG : ∀ i, (σ i).causality.GloballyHyperbolic) (hS : ∀ i, (σ i).causality.IsCauchySurface (Subtype.val ⁻¹' 𝒟.surface))
    (hσ : ∀ i j, (σ i).SameFutureOn (σ j) 𝒟.surface)
    (hmeet : ∀ i j, i ≠ j → ∀ x ∈ U i ⊓ U j, (𝒟.surface ∩ Causal.componentOpens (U i ⊓ U j) x).Nonempty) (i j : ι) :
    EqOn (w i) (w j) (U i ⊓ U j : Opens V) ∧ (σ i).ambientCausality.IsCauchySurfaceOn (U i ⊓ U j) 𝒟.surface :=
  ers_theorem_4_75_eqOn_of_prop_4_63 σ hg hF (fun i ↦ (hw i).1) hG hS hσ hmeet (fun i j _ x _ ↦
    have hle := Causal.componentOpens_le (U i ⊓ U j) x
    𝒟.localUniqueness (smoothUniqueNear V g F hg hF) (hg.of_le (natCast_le_infty 2)) (σ i) (hw i).1 (hle.trans inf_le_left)
      (𝒟.solves_solutionRestricts (hle.trans inf_le_left) (hw i)).2 (𝒟.solves_solutionRestricts (hle.trans inf_le_right) (hw j))) i j

end Smooth

end General

section Subluminal

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {g : ℝ → ((ℝ × X) →L[ℝ] ℝ) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ} {F : ℝ → ((ℝ × X) →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] [PreconnectedSpace Sig] {D : WaveData g K Sig}
  (hsub : IsSubluminal g) (hg : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ g p.1 p.2))
  (hF : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ F p.1 p.2))
  (hmacausal : (minkowskiTime X).causality.IsAcausal D.surface)
include hsub hg hF hmacausal

variable (hex : ∃ U u, D.IsGHD F U u)
  (hDm : ∀ U u, D.IsGHD F U u → ∃ W : Opens (ℝ × X), W ≤ U ∧ D.surface ⊆ W ∧
    (minkowskiTime X).causality.GloballyHyperbolicOn W ∧ (minkowskiTime X).IsTimelikeCauchyOn ∞ W D.surface)
  (hG : ∀ U u, Causal.IsDevelopment (D.Solves F) (waveCausality hsub) D.surface U u →
    (waveCausality hsub u).GloballyHyperbolicOn U)
include hex hDm hG

/-- **ERS Theorem 4.79**, from `hex`, `hDm` and `hG`. -/
theorem ers_theorem_4_79_smooth : ∃ U u, D.IsMUGHD F U u :=
  ers_theorem_4_79_of_prop_4_63 hsub hg hF hmacausal hex hDm hG fun _ _ _ _ h₁ h₂ ↦ ers_prop_4_63_printed hg hF h₁.1 h₂

/-- **ERS Theorem 4.80**, from `hex`, `hDm` and `hG`. -/
theorem ers_theorem_4_80_smooth : ∃ U u, D.IsMaximalMGHD F U u :=
  ers_theorem_4_80_of_prop_4_63 hsub hg hF hmacausal hex hDm hG fun _ _ _ _ h₁ h₂ ↦ ers_prop_4_63_printed hg hF h₁.1 h₂

end Subluminal

end WaveData

end Quasilinear

end Lorentz
