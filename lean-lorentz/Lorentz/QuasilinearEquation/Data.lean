import Lorentz.CauchyNotions
import Lorentz.QuasilinearEquation.Equation

/-!
# Initial data on a hypersurface for (4.61)

Programme target T-loc-quasilinear-equation (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:814`.

> Let $S \subseteq \R^{d+1}$ be a connected hypersurface of $\R^{d+1}$. Initial data for (4.61) on $S$ consists of a smooth real
> valued function $f_0 : S \to R$ and a smooth one form $\alpha_0$ (with values in $T^*\R^{d+1}$) along $S$ such that
> $X(f_0) = \alpha_0(X)$ holds for all vectors $X$ tangent to $S$ and such that the hypersurface $S$ is spacelike with respect to
> the Lorentzian metric $g(f_0, \alpha_0)$.

> A globally hyperbolic development (GHD) of initial data $(f_0, \alpha_0)$ on a hypersurface $S$ for (4.61) consists of a smooth
> solution $u : U \to \R$ of (4.61) ($U \subseteq \R^{d+1}$ being open) with $S \subseteq U$ and $u|_S = f_0$, $du|_S = \alpha_0$, and such
> that $U$ is globally hyperbolic with respect to the Lorentzian metric $g(u, d u)$ with Cauchy hypersurface $S$.

* `WaveData g K Sig`: the data. `WaveData.HasData`: `u|_S = f₀`, `du|_S = α₀`. `WaveData.Solves F U u`: the equation on `U` and
  the data on `S ∩ U`.
* `solves_solutionLocal`, `solves_solutionsGlue`, `solves_solutionRestricts`: the three locality hypotheses of the ERS theorems.
* `WaveData.ofSolution`: the data induced by a solution on a spacelike hypersurface.
* `WaveData.IsGHD F U u`: a globally hyperbolic development, for any `g`, subluminal or not.
* `isSpacelikeHypersurface`: `S` is a spacelike hypersurface of `(U, g(u, du))`. `isTimelikeCauchyOn_iff`: the two notions of
  Cauchy hypersurface agree in a globally hyperbolic development.

## Hypothesis checklist

| paper | here |
|---|---|
| `S ⊆ ℝ^{d+1}` a hypersurface | ✓ the image of a smooth embedding (a topological embedding with injective differential, from « spacelike ») of a smooth manifold `Sig`, `dim K + 1 = dim V`. A reading: embedded, without boundary |
| `S` connected | `[PreconnectedSpace Sig]`, in the theorems that use it: ⚠ weakened, `S` may be empty |
| a GHD (`:814`) | ✓ `IsGHD`, for some time orientation, the paper prescribing none; « Cauchy hypersurface »: met in exactly one point by every inextendible timelike curve, piecewise smooth (O'Neill's; the paper gives no definition) |
| `f₀`, `α₀` smooth, `X(f₀) = α₀(X)`, `S` spacelike for the Lorentzian `g(f₀, α₀)` | ✓ carried |

## SCOPE (disclosed)

* `Sig` may be empty.
* `isTimelikeCauchyOn_iff` is for global hyperbolicity in ETT's sense, which is O'Neill's.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u v w

/-- **Initial data for (4.61) on a hypersurface `S ⊆ V = ℝ^{d+1}`** (`ghd_02_19.tex:814`): `S` is the image of a smooth
embedding `emb` of a manifold `Sig` modelled on `K`, `dim K + 1 = dim V`; `val` is the smooth function `f₀` on `S`; `form`
is the smooth one-form `α₀` along `S`, with values in `V*`; `X(f₀) = α₀(X)` for `X` tangent to `S`; `g(f₀, α₀)` is
Lorentzian and `S` is spacelike for it. That `S` is connected is asked in the theorems (`[PreconnectedSpace Sig]`, which allows the empty `S`). -/
structure WaveData {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ) (K : Type v) [NormedAddCommGroup K] [NormedSpace ℝ K] (Sig : Type w)
    [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] where
  /-- The embedding of `S`. -/
  emb : Sig → V
  /-- The function `f₀`. -/
  val : Sig → ℝ
  /-- The one-form `α₀`. -/
  form : Sig → V →L[ℝ] ℝ
  isEmbedding : IsEmbedding emb
  contMDiff_emb : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, V) ∞ emb
  contMDiff_val : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, ℝ) ∞ val
  contMDiff_form : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ form
  finrank_add_one : finrank ℝ K + 1 = finrank ℝ V
  compatible : ∀ (p : Sig) (X : TangentSpace 𝓘(ℝ, K) p),
    (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, ℝ) val p X : ℝ) = form p (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, V) emb p X : V)
  lorentz : ∀ p, IsLorentzForm (g (val p) (form p))
  spacelike : ∀ (p : Sig) (X : TangentSpace 𝓘(ℝ, K) p), X ≠ 0 →
    0 < g (val p) (form p) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, V) emb p X : V) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, V) emb p X : V)

namespace WaveData

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] {F : ℝ → (V →L[ℝ] ℝ) → ℝ}
  (D : WaveData g K Sig) {u v : V → ℝ} {U W : Opens V}

/-- The hypersurface `S`. -/
def surface : Set V := range D.emb

theorem isPreconnected_surface [PreconnectedSpace Sig] : IsPreconnected D.surface :=
  isPreconnected_range D.isEmbedding.continuous

/-- **`u` takes the data on `S ∩ U`**: `u|_S = f₀` and `du|_S = α₀` (`:814`). -/
def HasData (U : Opens V) (u : V → ℝ) : Prop :=
  ∀ p, D.emb p ∈ U → u (D.emb p) = D.val p ∧ fderiv ℝ u (D.emb p) = D.form p

variable (F) in
/-- **`u` solves the initial value problem on `U`**: (4.61) on `U`, and the data on `S ∩ U`. The predicate `sol` of the
theorems of `Lorentz.AmbientReading.Ers`. -/
def Solves (U : Opens V) (u : V → ℝ) : Prop := IsSolution g F U u ∧ D.HasData U u

/-! ### The three locality facts -/

theorem solves_solutionLocal : Causal.SolutionLocal (D.Solves F) := fun U u v huv h ↦
  ⟨h.1.congr huv, fun p hp ↦ by
    have h1 : u =ᶠ[𝓝 (D.emb p)] v := eventuallyEq_of_mem (U.isOpen.mem_nhds hp) huv
    rw [← huv hp, ← h1.fderiv_eq]
    exact h.2 p hp⟩

theorem solves_solutionRestricts : Causal.SolutionRestricts (D.Solves F) := fun _ _ _ hVU h ↦
  ⟨h.1.mono hVU, fun p hp ↦ h.2 p (hVU hp)⟩

theorem solves_solutionsGlue : Causal.SolutionsGlue (D.Solves F) := fun _ _ _ h ↦
  ⟨.sSup fun U hU ↦ (h U hU).1, fun p hp ↦ by
    obtain ⟨U, hU, hpU⟩ := Opens.mem_sSup.1 hp
    exact (h U hU).2 p hpU⟩

/-! ### The data of a solution -/

/-- **The data induced by a solution** `u` on `U` on an embedded hypersurface `S ⊆ U`, spacelike for `g(u, du)`. -/
def ofSolution {u : V → ℝ} {U : Opens V} (h : IsSolution g F U u) {ι : Sig → V} (hι : IsEmbedding ι)
    (hιs : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, V) ∞ ι) (hd : finrank ℝ K + 1 = finrank ℝ V) (hU : ∀ p, ι p ∈ U)
    (hpos : ∀ (p : Sig) (X : TangentSpace 𝓘(ℝ, K) p), X ≠ 0 →
      0 < field g u (ι p) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, V) ι p X : V) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, V) ι p X : V)) :
    WaveData g K Sig where
  emb := ι
  val p := u (ι p)
  form p := fderiv ℝ u (ι p)
  isEmbedding := hι
  contMDiff_emb := hιs
  contMDiff_val p := (h.contDiffOn.contDiffAt (U.isOpen.mem_nhds (hU p))).contMDiffAt.comp p (hιs p)
  contMDiff_form p := ((h.contDiffOn.contDiffAt (U.isOpen.mem_nhds (hU p))).fderiv_right
    (m := ∞) (by rfl)).contMDiffAt.comp p (hιs p)
  finrank_add_one := hd
  compatible p X := by
    have h1 : DifferentiableAt ℝ u (ι p) :=
      (h.contDiffOn.contDiffAt (U.isOpen.mem_nhds (hU p))).differentiableAt (by simp)
    have h2 := mfderiv_comp p h1.mdifferentiableAt (hιs.mdifferentiable (by simp) p)
    refine (congrArg (fun L : K →L[ℝ] ℝ ↦ L X) h2).trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  lorentz p := h.lorentz _ (hU p)
  spacelike := hpos

theorem ofSolution_solves {u : V → ℝ} {U : Opens V} (h : IsSolution g F U u) {ι : Sig → V} (hι : IsEmbedding ι)
    (hιs : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, V) ∞ ι) (hd : finrank ℝ K + 1 = finrank ℝ V) (hU : ∀ p, ι p ∈ U)
    (hpos : ∀ (p : Sig) (X : TangentSpace 𝓘(ℝ, K) p), X ≠ 0 →
      0 < field g u (ι p) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, V) ι p X : V) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, V) ι p X : V)) :
    (ofSolution h hι hιs hd hU hpos).Solves F U u :=
  ⟨h, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-! ### `S` in a development -/

/-- **`S` is a spacelike hypersurface of the spacetime `(U, g(u, du))`** when `u` takes the data on `U ⊇ S`. -/
theorem isSpacelikeHypersurface (hu : D.HasData U u) (hS : D.surface ⊆ U) (h : IsHyperbolicOn g u U) :
    (metric h).IsSpacelikeHypersurface K (fun p ↦ (⟨D.emb p, hS ⟨p, rfl⟩⟩ : U)) := by
  set κ : Sig → U := fun p ↦ ⟨D.emb p, hS ⟨p, rfl⟩⟩
  have hκ : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, V) 1 κ := fun p ↦
    contMDiffAt_opens_val_comp_iff.1 ((D.contMDiff_emb.of_le (by simp)) p)
  refine ⟨hκ, fun p q h ↦ D.isEmbedding.injective (congrArg Subtype.val h), D.finrank_add_one, fun p X hX ↦ ?_⟩
  have e : (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, V) κ p X : V) = (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, V) D.emb p X : V) :=
    (mfderiv_opens_val_comp (g := κ) (hκ.mdifferentiable one_ne_zero p) X).symm
  change 0 < g (u (D.emb p)) (fderiv ℝ u (D.emb p)) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, V) κ p X : V)
    (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, V) κ p X : V)
  rw [e, (hu p (hS ⟨p, rfl⟩)).1, (hu p (hS ⟨p, rfl⟩)).2]
  exact D.spacelike p X hX

variable (F) in
/-- **A globally hyperbolic development (GHD)** of the data `D` for (4.61) (`ghd_02_19.tex:814`), for any `g`: `u` solves on
`U ⊇ S` and takes the data; for a time orientation, `(U, g(u, du))` is globally hyperbolic and every inextendible timelike
curve of it, piecewise smooth, meets `S` in exactly one point. No time orientation is prescribed, as in the paper; for a subluminal
`g` it can be taken to increasing `x⁰` (`IsGHD.exists_forward`). -/
def IsGHD (U : Opens V) (u : V → ℝ) : Prop :=
  D.Solves F U u ∧ D.surface ⊆ U ∧ ∃ (h : IsHyperbolicOn g u U) (σ : TimeOrientation (metric h)),
    σ.causality.GloballyHyperbolic ∧ σ.IsTimelikeCauchyOn ∞ ⊤ (Subtype.val ⁻¹' D.surface)

/-- **The two notions of Cauchy hypersurface agree in a development**: for `g` smooth, `u` a solution with the data on
`U ⊇ S`, `(U, g(u, du))` globally hyperbolic, `S` is met once by every inextendible timelike curve, piecewise smooth, iff
it is met once by every inextensible causal curve, only continuous (ETT's). -/
theorem isTimelikeCauchyOn_iff [FiniteDimensional ℝ V] (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
    (hu : D.Solves F U u) (hS : D.surface ⊆ U) {h : IsHyperbolicOn g u U} (σ : TimeOrientation (metric h))
    (hG : σ.causality.GloballyHyperbolic) :
    σ.IsTimelikeCauchyOn ∞ ⊤ (Subtype.val ⁻¹' D.surface) ↔ σ.ambientCausality.IsCauchySurfaceOn U D.surface := by
  haveI := FiniteDimensional.proper ℝ V
  haveI : IsManifold 𝓘(ℝ, K) 1 Sig := .of_le (n := ∞) (by simp)
  have hk : (metric h).IsCkMetric ∞ := metric_isCkMetric h hg (hu.1.contDiffOn.of_le (by rfl))
  have h1 := D.isSpacelikeHypersurface hu.2 hS h
  have h2 : IsEmbedding (fun p ↦ (⟨D.emb p, hS ⟨p, rfl⟩⟩ : U)) := D.isEmbedding.codRestrict _ _
  have e : Subtype.val ⁻¹' D.surface = range (fun p ↦ (⟨D.emb p, hS ⟨p, rfl⟩⟩ : U)) := by
    ext x
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, congrArg Subtype.val hp⟩⟩
  rw [σ.ambientCausality_isCauchySurfaceOn_iff, e]
  exact h1.isTimelikeCauchyOn_iff h2 hk (subset_univ _) (Causal.Causality.globallyHyperbolicOn_top.2 hG)

end WaveData

end Quasilinear

end Lorentz
