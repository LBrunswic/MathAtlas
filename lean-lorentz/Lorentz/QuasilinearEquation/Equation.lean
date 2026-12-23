import Lorentz.Constraints.Calculus
import Lorentz.QuasilinearInextensible

/-!
# The quasilinear wave equation (4.61), and local uniqueness as a proposition

Programme target T-loc-quasilinear-equation (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:809–812`, `:843`.

> we consider a quasilinear wave equation of the form $g^{\mu \nu}(u, du) \partial_\mu \partial_\nu u = F(u, du)$, where
> $u : \R^{d+1} \supseteq U \to \R$, $g$ is a smooth Lorentz metric valued function, $F$ is smooth with $F(0,0) =0$, and the
> coordinates used for defining (4.61) are the canonical coordinates $x^\mu$ on $\R^{d+1}$. (`:808–812`)

* `formTrace_eq_sum`: `Lorentz.formTrace b T` is `∑ b^{ij} T_{ij}` in any basis, `b^{ij}` the inverse matrix.
* `Quasilinear.IsSolution g F U u`; `isSolution_iff_coordinates`: it is (4.61) as printed, in the coordinates of any basis.
  `IsSolution.congr`, `.mono`, `.sSup`: it is local.
* `Quasilinear.UniqueNear g F`: uniqueness across a spacelike hypersurface, **a proposition**, true for `g` C¹ and `F` locally Lipschitz
  (`Quasilinear.uniqueNear`, `Lorentz.WaveUniqueness.Linear`); `uniqueNear_iff_hasGradient`: with `Lorentz.Metric.HasGradient`.
  `Quasilinear.SmoothUniqueNear V`: the theorem that the paper cites, near one point, for all smooth `g` and `F`; proved there,
  `Quasilinear.smoothUniqueNear`.

## Hypothesis checklist

| paper | here |
|---|---|
| `u` a smooth solution on an open `U` | ✓ C^∞ on `U`, a function on the whole space of which only the values on `U` count |
| `g^{μν}(u, du)`, inverse of `g_{μν}` | ✓ `g` has the covariant components, as in `Lorentz.Quasilinear.IsHyperbolicOn`; the inverse is taken in the equation |
| `g` Lorentz metric valued | ⚠ weakened: Lorentzian along `u` on `U`, the paper's hyperbolic solutions (`:100`, footnote at `:812`). For `g` Lorentz metric valued: `isSolution_iff_of_isLorentzForm` |
| `g`, `F` smooth, `F(0, 0) = 0` | ⚠ not in the definitions. Smoothness is a hypothesis where it is used; `F(0, 0) = 0` is not used |
| `ℝ^{d+1}`, canonical coordinates | ⚠ weakened: a real normed space `V`, any basis. The definitions have a meaning for `V` of finite dimension only (SCOPE) |

## SCOPE (disclosed)

* One equation, not a system (`:93`, footnote).
* `U` may be empty or disconnected; `:100` asks a hyperbolic solution to have a connected domain, `:812` does not.
* In infinite dimension `LinearMap.trace` is `0`, so the equation reads `0 = F(u, du)` there. Every theorem on developments
  has `V` of finite dimension.
* `g` is a function of all `(a, p)`. Where a theorem asks it smooth, it is smooth everywhere, also at the values where it is
  not Lorentzian. For an equation given by `g^{μν}`, hyperbolic along its solutions only (footnote at `:812`), one takes a
  smooth `g_{μν}` that is the inverse near the values of the solutions.
* `UniqueNear g F` has no smoothness of `g` and `F` inside. For some `(g, F)` with `F` only continuous it is false
  (`not_uniqueNear_sqrt`). The theorem that the paper cites is `SmoothUniqueNear V`: `UniqueNear g F` for all smooth `g`, `F`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u

/-! ### The trace in a basis -/

section Trace

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] {b T : K →L[ℝ] K →L[ℝ] ℝ}

/-- **`formTrace b T = ∑ b^{ij} T_{ij}`** in any basis, `b^{ij}` the inverse of the matrix `b(e_i, e_j)`. -/
theorem formTrace_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (hb : b.IsInvertible)
    (hs : ∀ v w, b v w = b w v) (T : K →L[ℝ] K →L[ℝ] ℝ) (e : Basis ι ℝ K) :
    formTrace b T = ∑ i, ∑ j, (Matrix.of fun i j ↦ b (e i) (e j))⁻¹ i j * T (e i) (e j) := by
  haveI : FiniteDimensional ℝ K := .of_basis e
  set B : Matrix ι ι ℝ := Matrix.of fun i j ↦ b (e i) (e j) with hB
  have hBt : B.transpose = B := by ext i j; exact hs _ _
  have key : ∀ T : K →L[ℝ] K →L[ℝ] ℝ,
      B * LinearMap.toMatrix e e (raise b T : K →ₗ[ℝ] K) = (Matrix.of fun i j ↦ T (e i) (e j)).transpose := by
    intro T
    ext k j
    have h1 := raise_spec hb T (e j) (e k)
    rw [← e.sum_repr (raise b T (e j)), map_sum] at h1
    simp only [map_smul, sum_apply, smul_eq_mul, smul_apply] at h1
    rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.toMatrix_apply, hB, Matrix.of_apply, hs, mul_comm]
    rfl
  have hdet : IsUnit B.det := by
    let T₀ : K →L[ℝ] K →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.smulRight (LinearMap.toContinuousLinearMap (e.coord i))
      (LinearMap.toContinuousLinearMap (e.coord i))
    have h1 : (Matrix.of fun i j ↦ T₀ (e i) (e j)).transpose = 1 := by
      ext i j
      simp [T₀, Matrix.one_apply, Finsupp.single_apply]
    exact (Matrix.isUnit_iff_isUnit_det B).1 (.of_mul_eq_one _ ((key T₀).trans h1))
  have h2 : LinearMap.toMatrix e e (raise b T : K →ₗ[ℝ] K) =
      B⁻¹ * (Matrix.of fun i j ↦ T (e i) (e j)).transpose := by
    rw [← key T, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [formTrace, LinearMap.trace_eq_matrix_trace ℝ e, h2, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  rfl

/-- The trace of `c ℓ ⊗ ℓ` is `c b⁻¹(ℓ, ℓ)`: `ℓ(n)` for `n` the vector with `b(n, ·) = ℓ`. -/
theorem formTrace_smulRight [FiniteDimensional ℝ K] (hb : b.IsInvertible) {ℓ : K →L[ℝ] ℝ} {n : K} (hn : b n = ℓ) (c : ℝ) :
    formTrace b (ℓ.smulRight (c • ℓ)) = c * ℓ n := by
  have h1 : (raise b (ℓ.smulRight (c • ℓ)) : K →ₗ[ℝ] K) = LinearMap.smulRight (ℓ : K →ₗ[ℝ] ℝ) (c • n) := by
    ext v
    refine (eq_raise hb fun w ↦ ?_).symm
    simp [hn]
  rw [formTrace, h1, LinearMap.trace_smulRight]
  simp

end Trace

namespace Quasilinear

/-! ### Solutions -/

section Solution

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **`u` is a solution of (4.61) on `U`** (`ghd_02_19.tex:809–812`): `u` is smooth on the open set `U`, `g(u, du)` is
Lorentzian there, and `g^{μν}(u, du) ∂_μ ∂_ν u = F(u, du)`. The left side is the trace of `D²u(x)` for the form
`g(u(x), du(x))`; in coordinates, `isSolution_iff_coordinates`. -/
structure IsSolution (g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ) (F : ℝ → (V →L[ℝ] ℝ) → ℝ) (U : Opens V)
    (u : V → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ u U
  lorentz : ∀ x ∈ U, IsLorentzForm (field g u x)
  equation : ∀ x ∈ U, formTrace (field g u x) (fderiv ℝ (fderiv ℝ u) x) = F (u x) (fderiv ℝ u x)

variable {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ} {u v : V → ℝ} {U : Opens V}

/-- For `g` Lorentz metric valued, as at `:812`, the middle clause is empty. -/
theorem isSolution_iff_of_isLorentzForm (hg : ∀ a p, IsLorentzForm (g a p)) :
    IsSolution g F U u ↔ ContDiffOn ℝ ∞ u U ∧
      ∀ x ∈ U, formTrace (field g u x) (fderiv ℝ (fderiv ℝ u) x) = F (u x) (fderiv ℝ u x) :=
  ⟨fun h ↦ ⟨h.1, h.3⟩, fun h ↦ ⟨h.1, fun _ _ ↦ hg _ _, h.2⟩⟩

/-- **(4.61) as printed, in the coordinates of any basis**, the canonical one of `ℝ^{d+1}` for instance:
`∑_{μ,ν} g^{μν}(u, du) ∂_μ (∂_ν u) = F(u, du)`, `g^{μν}` the inverse matrix of `g_{μν} = g(e_μ, e_ν)`. -/
theorem isSolution_iff_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι ℝ V) :
    IsSolution g F U u ↔ ContDiffOn ℝ ∞ u U ∧ (∀ x ∈ U, IsLorentzForm (field g u x)) ∧
      ∀ x ∈ U, ∑ μ, ∑ ν, (Matrix.of fun μ ν ↦ g (u x) (fderiv ℝ u x) (e μ) (e ν))⁻¹ μ ν *
        fderiv ℝ (fun y ↦ fderiv ℝ u y (e ν)) x (e μ) = F (u x) (fderiv ℝ u x) := by
  haveI : FiniteDimensional ℝ V := .of_basis e
  have key : ContDiffOn ℝ ∞ u U → (∀ x ∈ U, IsLorentzForm (field g u x)) → ∀ x ∈ U,
      formTrace (field g u x) (fderiv ℝ (fderiv ℝ u) x) =
        ∑ μ, ∑ ν, (Matrix.of fun μ ν ↦ g (u x) (fderiv ℝ u x) (e μ) (e ν))⁻¹ μ ν *
          fderiv ℝ (fun y ↦ fderiv ℝ u y (e ν)) x (e μ) := fun hu hL x hx ↦ by
    rw [formTrace_eq_sum (hL x hx).isInvertible (hL x hx).symm _ e]
    have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
      ((hu.contDiffAt (U.isOpen.mem_nhds hx)).fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp [field]
  exact ⟨fun h ↦ ⟨h.1, h.2, fun x hx ↦ (key h.1 h.2 x hx).symm.trans (h.3 x hx)⟩,
    fun h ↦ ⟨h.1, h.2.1, fun x hx ↦ (key h.1 h.2.1 x hx).trans (h.2.2 x hx)⟩⟩

/-- A solution is a hyperbolic function: `g(u, du)` is a continuous Lorentzian metric on `U`. -/
theorem IsSolution.isHyperbolicOn (h : IsSolution g F U u)
    (hg : Continuous (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) : IsHyperbolicOn g u U :=
  ⟨h.lorentz, continuousOn_field hg (h.contDiffOn.of_le (by simp))⟩

/-- A solution sees only its domain. -/
theorem IsSolution.congr (h : IsSolution g F U u) (huv : EqOn u v U) : IsSolution g F U v := by
  have h1 : ∀ x ∈ U, u =ᶠ[𝓝 x] v := fun x hx ↦ eventuallyEq_of_mem (U.isOpen.mem_nhds hx) huv
  refine ⟨h.contDiffOn.congr fun x hx ↦ (huv hx).symm, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← field_eqOn huv hx]; exact h.lorentz x hx
  · rw [← field_eqOn huv hx, ← (h1 x hx).fderiv.fderiv_eq, ← huv hx, ← (h1 x hx).fderiv_eq]
    exact h.equation x hx

theorem IsSolution.mono {W : Opens V} (h : IsSolution g F U u) (hWU : W ≤ U) : IsSolution g F W u :=
  ⟨h.contDiffOn.mono hWU, fun x hx ↦ h.lorentz x (hWU hx), fun x hx ↦ h.equation x (hWU hx)⟩

theorem IsSolution.sSup {𝒰 : Set (Opens V)} (h : ∀ U ∈ 𝒰, IsSolution g F U u) : IsSolution g F (sSup 𝒰) u := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> obtain ⟨U, hU, hxU⟩ := Opens.mem_sSup.1 hx
  · exact ((h U hU).contDiffOn.contDiffAt (U.isOpen.mem_nhds hxU)).contDiffWithinAt
  · exact (h U hU).lorentz x hxU
  · exact (h U hU).equation x hxU

/-! ### Uniqueness across a spacelike hypersurface -/

/-- **Local uniqueness across a spacelike hypersurface, a proposition about `(g, F)`**, proved for `g` C¹ and `F` locally
Lipschitz in `Lorentz.WaveUniqueness.Linear` (`uniqueNear`). Two
solutions `u₁`, `u₂` on an open `W`, equal with their differentials on `{f = 0} ∩ W`, `f` smooth on `W`, are equal near
every `x₀ ∈ W` with `f(x₀) = 0` at which the gradient `w` of `f` for `g(u₁, du₁)` is timelike. For `g` and `F` smooth it is
the pointwise form of what the proof of ERS Prop. 4.63 cites (`ghd_02_19.tex:843`, Sogge). It fails for some continuous `F`
(`not_uniqueNear_sqrt`). In terms of `Metric.HasGradient`: `uniqueNear_iff_hasGradient`. -/
def UniqueNear (g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ) (F : ℝ → (V →L[ℝ] ℝ) → ℝ) : Prop :=
  ∀ (W : Opens V) (u₁ u₂ f : V → ℝ), IsSolution g F W u₁ → IsSolution g F W u₂ → ContDiffOn ℝ ∞ f W →
    (∀ x ∈ W, f x = 0 → u₁ x = u₂ x ∧ fderiv ℝ u₁ x = fderiv ℝ u₂ x) →
    ∀ x₀ ∈ W, f x₀ = 0 → (∃ w, field g u₁ x₀ w w < 0 ∧ field g u₁ x₀ w = fderiv ℝ f x₀) → u₁ =ᶠ[𝓝 x₀] u₂

/-- **The local uniqueness theorem that the proof of ERS Prop. 4.63 cites** (`ghd_02_19.tex:843`, Sogge), **in its form near one point**, a closed
proposition, proved in `Lorentz.WaveUniqueness.Linear` (`smoothUniqueNear`): `UniqueNear g F` for every smooth `g` and `F`, `V` of finite dimension. The paper cites more: one
neighbourhood `DS_p` of a piece of `S`, globally hyperbolic, on which any two solutions with the data agree. Here the neighbourhood of
`x₀` may depend on the two solutions; for two given developments, as in Prop. 4.63, that is what is needed. The difference
`w = u₁ - u₂` of two solutions solves near `x₀` a linear wave equation for the metric `g(u₁, du₁)`, with smooth coefficients and
no source, and has no data on the spacelike `{f = 0}`. A theorem on one equation takes `UniqueNear g F`, which is weaker. -/
def SmoothUniqueNear (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] : Prop :=
  ∀ (g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ) (F : ℝ → (V →L[ℝ] ℝ) → ℝ),
    ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2) → ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2) →
      UniqueNear g F

theorem metric_hasGradient_iff (h : IsHyperbolicOn g u U) {f : V → ℝ} (x : U) (hf : DifferentiableAt ℝ f x) (w : V) :
    (metric h).HasGradient (fun y : U ↦ f y) x w ↔ field g u x w = fderiv ℝ f x := by
  have h1 : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (fun y : U ↦ f y) x : V →L[ℝ] ℝ) = fderiv ℝ f x := by
    refine ContinuousLinearMap.ext fun v ↦ (mfderiv_comp_opens_val (E' := ℝ) (f := f) hf.mdifferentiableAt v).trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  exact ⟨fun H ↦ ContinuousLinearMap.ext fun v ↦ (H v).trans (congrArg (fun L : V →L[ℝ] ℝ ↦ L v) h1),
    fun H v ↦ (congrArg (fun L : V →L[ℝ] ℝ ↦ L v) (H.trans h1.symm) :)⟩

/-- `UniqueNear` with the gradient of `Lorentz.Metric.HasGradient`, for the metric `g(u₁, du₁)` of `W`. -/
theorem uniqueNear_iff_hasGradient (hg : Continuous (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) :
    UniqueNear g F ↔ ∀ (W : Opens V) (u₁ u₂ f : V → ℝ) (h₁ : IsSolution g F W u₁), IsSolution g F W u₂ →
      ContDiffOn ℝ ∞ f W → (∀ x ∈ W, f x = 0 → u₁ x = u₂ x ∧ fderiv ℝ u₁ x = fderiv ℝ u₂ x) →
      ∀ x₀ : W, f x₀ = 0 → (∃ w : TangentSpace 𝓘(ℝ, V) x₀, (metric (h₁.isHyperbolicOn hg)).IsTimelike w ∧
        (metric (h₁.isHyperbolicOn hg)).HasGradient (fun y : W ↦ f y) x₀ w) → u₁ =ᶠ[𝓝 (x₀ : V)] u₂ := by
  have key : ∀ (W : Opens V) (f : V → ℝ), ContDiffOn ℝ ∞ f W → ∀ x : W, DifferentiableAt ℝ f x := fun W f hf x ↦
    (hf.contDiffAt (W.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  constructor
  · rintro H W u₁ u₂ f h₁ h₂ hf he x₀ h0 ⟨w, hw, hw'⟩
    exact H W u₁ u₂ f h₁ h₂ hf he x₀ x₀.2 h0 ⟨w, hw, (metric_hasGradient_iff _ x₀ (key W f hf x₀) w).1 hw'⟩
  · rintro H W u₁ u₂ f h₁ h₂ hf he x₀ hx h0 ⟨w, hw, hw'⟩
    exact H W u₁ u₂ f h₁ h₂ hf he ⟨x₀, hx⟩ h0 ⟨w, hw, (metric_hasGradient_iff _ ⟨x₀, hx⟩ (key W f hf ⟨x₀, hx⟩) w).2 hw'⟩

end Solution

end Quasilinear

end Lorentz
