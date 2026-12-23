import Lorentz.QuasilinearExistence.Orientation

/-!
# ERS, Theorem 4.75, and Theorems 4.79, 4.80, from the cited local existence

Programme target T-loc-quasilinear-existence (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked**: `ersthm:ThmEx`, `ersthm:ThmMUGHD` and
`ersthm:consider_subluminal_quasilinear_wave` wait on OQ-188.
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:1001–1022`, `:1055–1073`.

> Given initial data for a quasilinear wave equation \eqref{QuasilinearEq}, there exists a globally hyperbolic development. (Theorem 4.75)

> The standard energy methods in the literature (see for example \cite{Sogge}) yield that there exists a globally hyperbolic development
> $u_p : DS_p \to \R$ for \eqref{QuasilinearEq} of the initial data on $S_p$, where $DS_p \subseteq W_p$. (`:1012`)

* `LocalExistence g F`: for all data on a connected `S`, near each point of `S` there is a solution that takes the data.
* `ers_theorem_4_75`: Theorem 4.75 from it. `WaveData.exists_isGHD_iff_hasLocalSolutions`: for given data, a GHD exists iff local solutions do.
* `WaveData.exists_isGHD_of_isTimelikeField`, `WaveData.exists_isGHD_of_isSubluminal`: the same for an equation with (4.62), or subluminal, `g` Lorentzian along the
  solutions only.
* `WaveData.ers_theorem_4_79_of_localExistence`, `WaveData.ers_theorem_4_80_of_localExistence`.
* `LocalExistence` is proved for the wave equation in the plane, in `WaveLine`.

## What `LocalExistence` asks, and what is cited

At `:1012` the paper takes from the literature, for a neighbourhood `S_p` of `p` in `S`, a GHD `u_p : DS_p → ℝ` of the data on `S_p`. `S` being embedded, `S_p = S ∩ O` with
`O` open, and `u_p` on `DS_p ∩ O` is a solution that takes the data on `S ∩ (DS_p ∩ O)`: this is what `LocalExistence` asks. It does not ask that the domain be globally
hyperbolic, nor that `S_p` be a Cauchy surface of it. `:1007` cites the case of data on `{t = 0}`; `LocalExistence` is about any `S`, as `:1012` is.

For given data it is weaker than the conclusion of Theorem 4.75 only in form: by `exists_isGHD_iff_hasLocalSolutions`, which is the patching, the two are equivalent.

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth, Lorentz metric valued (`:812`) | ✓ in `ers_theorem_4_75`, for all arguments; used for the time orientation |
| `F` smooth, `F(0, 0) = 0` | ✓ smooth; `F(0, 0) = 0` ⚠ not asked |
| `S` a connected hypersurface (`:814`) | ✓ embedded, without boundary; not asked closed |
| 4.79, 4.80: subluminal, `S` acausal for `m` | ✓ carried |
| local existence (`:1012`, Sogge) | ⚠ named: `LocalExistence g F` |

## SCOPE (disclosed)

* The footnote of `:812` extends the results to equations whose `g` is not Lorentz metric valued, for hyperbolic solutions. For Theorem 4.75 this needs the data to be time-orientable.
  By hand, not in Lean: let `S ⊆ ℝ³` be an open Möbius band, relatively compact in a larger one, `n` its unit normal up to sign, `f₀ = |x|²/2`, `α₀ = ⟨x, ·⟩`, and `g` smooth, equal
  to `δ - 2 n ⊗ n` at `(f₀, α₀)(x)`, `x ∈ S`. The data are smooth, `S` is spacelike, and a time orientation of an open `U ⊇ S` would give a continuous normal of `S`. So no GHD exists in
  the sense of `IsGHD`, which asks a time orientation, whether or not there are local solutions.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.Quasilinear

universe u v w

section Existence

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Local existence for (4.61)** (`ghd_02_19.tex:1012`, « the standard energy methods in the literature », cited): all data on a connected `S` have solutions near each point
of `S`. The paper takes more from the literature: a globally hyperbolic development of the data on a neighbourhood of the point in `S`. -/
def LocalExistence (g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ) (F : ℝ → (V →L[ℝ] ℝ) → ℝ) : Prop :=
  ∀ (K : Type v) [NormedAddCommGroup K] [NormedSpace ℝ K] (Sig : Type w) [TopologicalSpace Sig] [ChartedSpace K Sig]
    [IsManifold 𝓘(ℝ, K) ∞ Sig] [ConnectedSpace Sig] (D : WaveData g K Sig), D.HasLocalSolutions F

/-- **ERS Theorem 4.75** (`ghd_02_19.tex:1001`) with the cited local existence as its hypothesis, `g` Lorentz metric valued as at `:812`, `S` any
connected embedded hypersurface without boundary. -/
theorem ers_theorem_4_75 {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hL : ∀ a p, IsLorentzForm (g a p))
    (hF : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2)) (hex : LocalExistence.{u, v, w} g F)
    {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w} [TopologicalSpace Sig] [ChartedSpace K Sig]
    [IsManifold 𝓘(ℝ, K) ∞ Sig] [ConnectedSpace Sig] (D : WaveData g K Sig) : ∃ U u, D.IsGHD F U u :=
  WaveData.exists_isGHD_of_hasLocalSolutions hg hF
    (fun _ _ h hu ↦ nonempty_timeOrientation_of_isLorentzForm hg.continuous hL h (hu.of_le (by exact_mod_cast le_top))) (hex K Sig D)

/-- **For given data, a GHD exists if and only if local solutions do.** `S` need not be connected. -/
theorem WaveData.exists_isGHD_iff_hasLocalSolutions {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hL : ∀ a p, IsLorentzForm (g a p))
    (hF : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2)) {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
    [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] (D : WaveData g K Sig) :
    (∃ U u, D.IsGHD F U u) ↔ D.HasLocalSolutions F :=
  ⟨fun ⟨U, u, h⟩ p ↦ ⟨U, u, h.2.1 ⟨p, rfl⟩, h.1⟩, exists_isGHD_of_hasLocalSolutions hg hF
    fun _ _ h hu ↦ nonempty_timeOrientation_of_isLorentzForm hg.continuous hL h (hu.of_le (by exact_mod_cast le_top))⟩

/-- The same with (4.62) in place of a Lorentz metric valued `g`: `T` a continuous vector field, timelike for all `u`, `du`. It gives the hypothesis « the data have a GHD » of
Theorem 4.77. -/
theorem WaveData.exists_isGHD_of_isTimelikeField {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hF : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2))
    {T : V → V} (hT : Continuous T) (hgT : IsTimelikeField g T) {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
    [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] {D : WaveData g K Sig} (hloc : D.HasLocalSolutions F) :
    ∃ U u, D.IsGHD F U u :=
  exists_isGHD_of_hasLocalSolutions hg hF (fun _ _ h _ ↦ ⟨.ofFieldOn T hT.continuousOn fun x ↦ hgT.neg_of_mem h x⟩) hloc

end Existence

section Subluminal

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {g : ℝ → ((ℝ × X) →L[ℝ] ℝ) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ} {F : ℝ → ((ℝ × X) →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] {D : WaveData g K Sig}
  (hsub : IsSubluminal g) (hg : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ g p.1 p.2))
  (hF : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ F p.1 p.2))
include hsub hg hF

/-- Theorem 4.75 for a subluminal equation, from local solutions; nothing is asked of `g` where it is not Lorentzian, nor of `S`. -/
theorem WaveData.exists_isGHD_of_isSubluminal (hloc : D.HasLocalSolutions F) : ∃ U u, D.IsGHD F U u :=
  exists_isGHD_of_hasLocalSolutions hg hF (fun _ _ h _ ↦ (exists_timeOrientation h (hsub.isSubluminalOn h)).nonempty) hloc

variable [ConnectedSpace Sig] (hac : (minkowskiTime X).causality.IsAcausal D.surface) (hex : LocalExistence.{u, v, w} g F)
include hac hex

/-- **ERS Theorem 4.79** (`ghd_02_19.tex:1055`) with the cited local existence as its one hypothesis. -/
theorem WaveData.ers_theorem_4_79_of_localExistence : (∃ U u, D.IsMUGHD F U u) ∧
    ∀ U u U' u', D.IsMUGHD F U u → D.IsMUGHD F U' u' → U = U' ∧ EqOn u u' U :=
  ers_theorem_4_79_of_exists hsub hg hac hF (exists_isGHD_of_isSubluminal hsub hg hF (hex K Sig D))

/-- **ERS Theorem 4.80** (`ghd_02_19.tex:1066`) with the cited local existence as its one hypothesis. -/
theorem WaveData.ers_theorem_4_80_of_localExistence : (∃ U u, D.IsMaximalMGHD F U u) ∧
    ∀ U u U' u', D.IsMaximalMGHD F U u → D.IsMaximalMGHD F U' u' → U = U' ∧ EqOn u u' U :=
  ers_theorem_4_80_of_exists hsub hg hac hF (exists_isGHD_of_isSubluminal hsub hg hF (hex K Sig D))

end Subluminal

end Lorentz.Quasilinear
