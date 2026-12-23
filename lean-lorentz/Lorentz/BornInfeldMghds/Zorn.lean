import Lorentz.SubluminalMughd
import Lorentz.GluedRestart

/-!
# A globally hyperbolic development is contained in a maximal one, by Zorn's lemma

Programme target T-loc-born-infeld-mghds (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `ghd_02_19.tex:732`: « an application of Zorn's Lemma (!) to the set of globally hyperbolic extensions of `Φ_a : U_a → ℝ`
shows that there exists a MGHD which contains `Φ_a : U_a → ℝ` ».

* `WaveData.IsGHD.exists_isMaximalGHD`: for a subluminal equation (4.61), `g` and `F` smooth, and data on a connected `S` that is acausal for Minkowski's metric, every globally hyperbolic
  development `(U, u)` is contained in a maximal one, equal to `u` on `U`. **The proof uses Zorn's lemma**, so the axiom of choice, as the paper's. The upper bound of a chain is its
  union, `WaveData.IsGHD.iSup`.

`Causal.exists_isMaximalDevelopment` (lean-causal) is the form for an abstract equation, where global hyperbolicity is not part of a development. Here the maximal development is globally
hyperbolic, and maximal among those that are.

## Hypothesis checklist

| paper | here |
|---|---|
| the Born–Infeld equation, `c = 1`, data on `{x⁰ = -T}` | ⚠ weakened: any subluminal (4.61), any connected `S` acausal for Minkowski's metric |
| a GHD, a MGHD (`:115`, `:1094`) | ✓ `WaveData.IsGHD`, `WaveData.IsMaximalGHD` |

## SCOPE (disclosed)

* That the equation is subluminal and `S` acausal is used only for the union of a chain. By hand, less is enough for a chain: of two members one contains the other, so their intersection
  has the Cauchy surface `S`. This is not here.
* Existence only: no maximal development is described, and nothing is said on their number.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.Quasilinear.WaveData

universe u v w

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {g : ℝ → ((ℝ × X) →L[ℝ] ℝ) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ} {F : ℝ → ((ℝ × X) →L[ℝ] ℝ) → ℝ} {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K]
  {Sig : Type w} [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] [PreconnectedSpace Sig] {D : WaveData g K Sig} {U : Opens (ℝ × X)}
  {u : ℝ × X → ℝ}

/-- **Every globally hyperbolic development is contained in a maximal one**, for a subluminal equation and data on a connected `S` acausal for Minkowski's metric.
By Zorn's lemma (`exists_maximal_of_chains_bounded`). -/
theorem IsGHD.exists_isMaximalGHD (hsub : IsSubluminal g) (hg : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ g p.1 p.2))
    (hF : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ F p.1 p.2)) (hac : (minkowskiTime X).causality.IsAcausal D.surface) (h : D.IsGHD F U u) :
    ∃ (W : Opens (ℝ × X)) (w : ℝ × X → ℝ), D.IsMaximalGHD F W w ∧ U ≤ W ∧ EqOn w u U := by
  let P := {p : Opens (ℝ × X) × (ℝ × X → ℝ) // D.IsGHD F p.1 p.2 ∧ U ≤ p.1 ∧ EqOn p.2 u U}
  let R : P → P → Prop := fun p q ↦ p.1.1 ≤ q.1.1 ∧ EqOn p.1.2 q.1.2 p.1.1
  have htrans : ∀ {a b c : P}, R a b → R b c → R a c := fun h1 h2 ↦ ⟨h1.1.trans h2.1, fun x hx ↦ (h1.2 hx).trans (h2.2 (h1.1 hx))⟩
  -- the union of a chain
  have hbd : ∀ C : Set P, IsChain R C → ∃ ub, ∀ a ∈ C, R a ub := fun C hC ↦ by
    rcases C.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact ⟨⟨(U, u), h, le_rfl, fun _ _ ↦ rfl⟩, fun a ha ↦ absurd ha (notMem_empty a)⟩
    haveI : Nonempty C := ⟨⟨p₀, hp₀⟩⟩
    have hag : ∀ p ∈ C, ∀ q ∈ C, ∀ x, x ∈ p.1.1 → x ∈ q.1.1 → p.1.2 x = q.1.2 x := fun p hp q hq x h1 h2 ↦ by
      by_cases hpq : p = q
      · rw [hpq]
      · rcases hC hp hq hpq with h3 | h3
        exacts [h3.2 h1, (h3.2 h2).symm]
    classical
    let v : ℝ × X → ℝ := fun x ↦ if hx : ∃ p : C, x ∈ p.1.1.1 then hx.choose.1.1.2 x else 0
    have hv : ∀ p ∈ C, EqOn p.1.2 v p.1.1 := fun p hp x hx ↦ by
      have hx' : ∃ p : C, x ∈ p.1.1.1 := ⟨⟨p, hp⟩, hx⟩
      simp only [v, dif_pos hx']
      exact hag p hp _ hx'.choose.2 x hx hx'.choose_spec
    have hle := le_iSup (fun p : C ↦ p.1.1.1) ⟨p₀, hp₀⟩
    exact ⟨⟨(⨆ p : C, p.1.1.1, v), IsGHD.iSup hsub hg hac fun p ↦ p.1.2.1.congr (hv p.1 p.2), p₀.2.2.1.trans hle, fun x hx ↦
      (hv p₀ hp₀ (p₀.2.2.1 hx)).symm.trans (p₀.2.2.2 hx)⟩, fun a ha ↦ ⟨le_iSup (fun p : C ↦ p.1.1.1) ⟨a, ha⟩, hv a ha⟩⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hbd htrans
  refine ⟨m.1.1, m.1.2, (isMaximalGHD_iff_not_extendible hg hF).2 ⟨m.2.1, ?_⟩, m.2.2.1, m.2.2.2⟩
  rintro ⟨U', u', h1, h2, h3⟩
  exact absurd (hm ⟨(U', u'), h1, m.2.2.1.trans h2.le, fun x hx ↦ (h3 (m.2.2.1 hx)).symm.trans (m.2.2.2 hx)⟩ ⟨h2.le, h3⟩).1 (not_le_of_gt h2)

end Lorentz.Quasilinear.WaveData
