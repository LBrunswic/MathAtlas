import Lorentz.Dominating.System
import Causal.DominatingSlab.Normed

/-!
# Symmetric systems on an open set of a normed space

Target `T-loc-dominating-energy` (`programme/roadmap.toml`, DEC-386). **No label is marked**: no label of `ETT.tex`. Lecture notes:
`lectures/ett/16-dominating.tex`; their labels are given between brackets.

On a normed space `V`, or on an open set `O` of it, a symmetric system is given by `S : V → W → (V →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] W` and `f : V → W → W`, with the usual derivatives.

* `SymmetricSystem.ofNormed`, `ofNormed_isSolution_iff`: on `V`; the solutions are the `u` of class `C¹` with `∑ i, S(x, u)(dxⁱ) ∂_i u = f(x, u)`.
* `SymmetricSystem.ofOpens`, `ofOpens_isSolution`: on `O`, the coefficients being of class `C¹` on `O × W`.
* `chartD_self`, `chartD_opens`, `dMap_eq_fderiv`, `dMap_opens`: the charts have the derivative `id`, and the derivative on the manifold is the usual one.

## Hypothesis checklist

| `def:energy-current` | here |
|---|---|
| `M` a manifold | an open set of a normed space |
| `S`, `f` of class `C¹` | ✓ carried, for the usual derivative |

## SCOPE (disclosed)

* On `O` only the sufficient condition `ofOpens_isSolution` is stated, for a solution which is the restriction of a map of `V`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module
open scoped Manifold ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace SymmetricHyperbolic

universe u w

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type w}

/-! ### Charts -/

theorem chartD_self (x₀ q : V) : chartD x₀ q = .id ℝ V := by
  have : (chartAt V x₀ : V → V) = id := by simp
  rw [chartD, this]
  exact mfderiv_id

omit [NormedSpace ℝ V] in
theorem chart_opens_symm {O : Opens V} (x₀ : O) {q : V} (hq : q ∈ (chartAt V x₀).target) :
    ((chartAt V x₀).symm q : V) = q := (chartAt V x₀).right_inv hq

theorem chartD_opens {O : Opens V} (x₀ : O) (q : V) : chartD x₀ q = .id ℝ V := by
  ext z
  exact Causal.mfderiv_subtype_val_apply O ((chartAt V x₀).symm q) z

section Derivative

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem dMap_eq_fderiv (u : V → W) (x : V) : dMap u x = fderiv ℝ u x := mfderiv_eq_fderiv

/-- The derivative of the restriction of a map to an open set. -/
theorem dMap_opens {O : Opens V} {u : V → W} {x : O} (hu : DifferentiableAt ℝ u x) : dMap (fun x : O ↦ u x) x = fderiv ℝ u x := by
  have hv := (contMDiff_subtype_val (I := 𝓘(ℝ, V)) (n := 1) (U := O)).mdifferentiable one_ne_zero x
  have h := mfderiv_comp x (g := u) hu.mdifferentiableAt hv
  rw [mfderiv_eq_fderiv] at h
  ext z
  refine (congrArg (fun L : V →L[ℝ] W ↦ L z) h).trans ?_
  exact congrArg (fderiv ℝ u x) (Causal.mfderiv_subtype_val_apply O x z)

theorem contMDiffAt_opens {O : Opens V} {u : V → W} {x : O} (hu : ContDiffAt ℝ 1 u x) :
    ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, W) 1 (fun x : O ↦ u x) x :=
  (contMDiffAt_iff_contDiffAt.2 hu).comp x (contMDiff_subtype_val x)

/-- A symbol on a normed space. -/
abbrev NormedSymbol (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] (W : Type w) [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  V → W → (V →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] W

end Derivative

/-! ### The two constructions -/

namespace SymmetricSystem

variable [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **A symmetric system on a normed space**, with the usual derivatives: `S(x, z)(σ)`, of class `C¹` in `(x, z)`, and `f` of class `C¹`. -/
def ofNormed (S : NormedSymbol V W) (f : V → W → W) (hsymm : ∀ x z σ, (S x z σ : W →ₗ[ℝ] W).IsSymmetric)
    (hS : ContDiff ℝ 1 fun p : V × W ↦ S p.1 p.2) (hf : ContDiff ℝ 1 fun p : V × W ↦ f p.1 p.2) : SymmetricSystem V V W where
  symbol x z := S x z
  source := f
  isSymmetric := hsymm
  contDiffOn_symbol x₀ := by
    refine hS.contDiffOn.congr fun p _ ↦ ?_
    ext σ w
    simp only [readSymbol, chartD_self]
    simp [Symbol.toModel]
  contMDiff_source := by
    have h := hf.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h

/-- **A symmetric system on an open set `O` of a normed space**, with the usual derivatives; only the values over `O` play a role. -/
def ofOpens (O : Opens V) (S : NormedSymbol V W) (f : V → W → W) (hsymm : ∀ x ∈ O, ∀ z σ, (S x z σ : W →ₗ[ℝ] W).IsSymmetric)
    (hS : ContDiffOn ℝ 1 (fun p : V × W ↦ S p.1 p.2) ((O : Set V) ×ˢ univ))
    (hf : ContDiffOn ℝ 1 (fun p : V × W ↦ f p.1 p.2) ((O : Set V) ×ˢ univ)) : SymmetricSystem V O W where
  symbol x z := S x z
  source x z := f x z
  isSymmetric x := hsymm x x.2
  contDiffOn_symbol x₀ := by
    refine (hS.mono fun p hp ↦ ⟨?_, trivial⟩).congr fun p hp ↦ ?_
    · rw [← chart_opens_symm x₀ hp.1]; exact Subtype.coe_prop _
    · ext σ w
      simp only [readSymbol, chartD_opens]
      simp [Symbol.toModel, chart_opens_symm x₀ hp.1]
  contMDiff_source := fun p ↦ by
    have h1 : ContMDiffAt 𝓘(ℝ, V × W) 𝓘(ℝ, W) 1 (fun p : V × W ↦ f p.1 p.2) ((p.1 : V), p.2) :=
      contMDiffAt_iff_contDiffAt.2 (hf.contDiffAt ((O.isOpen.prod isOpen_univ).mem_nhds ⟨p.1.2, trivial⟩))
    have h2 : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, W)) 𝓘(ℝ, V × W) 1 (fun p : O × W ↦ ((p.1 : V), p.2)) p := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact ((contMDiff_subtype_val (I := 𝓘(ℝ, V)) (n := 1) (U := O)).comp contMDiff_fst p).prodMk contMDiffAt_snd
    exact h1.comp p h2

variable [FiniteDimensional ℝ V]

/-- **The solutions, with the usual derivative.** -/
theorem ofNormed_isSolution_iff {S : NormedSymbol V W} {f : V → W → W} {hsymm hS hf} {u : V → W} :
    (ofNormed S f hsymm hS hf).equation.IsSolution u ↔
      ContDiff ℝ 1 u ∧ ∀ x, ∑ i, S x (u x) (coordForm V i) (fderiv ℝ u x (finBasis ℝ V i)) = f x (u x) := by
  rw [isSolution_iff, contMDiff_iff_contDiff]
  simp only [dMap_eq_fderiv]
  rfl

/-- **A map of class `C¹` on `O` which satisfies the system, with the usual derivative.** -/
theorem ofOpens_isSolution {O : Opens V} {S : NormedSymbol V W} {f : V → W → W} {hsymm hS hf} {u : V → W} (hu : ContDiffOn ℝ 1 u O)
    (h : ∀ x ∈ O, ∑ i, S x (u x) (coordForm V i) (fderiv ℝ u x (finBasis ℝ V i)) = f x (u x)) :
    (ofOpens O S f hsymm hS hf).equation.IsSolution fun x : O ↦ u x := by
  have h1 : ∀ x : O, ContDiffAt ℝ 1 u x := fun x ↦ hu.contDiffAt (O.isOpen.mem_nhds x.2)
  refine (isSolution_iff _).2 ⟨fun x ↦ contMDiffAt_opens (h1 x), fun x ↦ ?_⟩
  rw [dMap_opens ((h1 x).differentiableAt one_ne_zero)]
  exact h x x.2

end SymmetricSystem

end SymmetricHyperbolic
