import Lorentz.BornInfeld.Hodograph

/-!
# The Born–Infeld equation in 1+1 dimensions and its solutions by the hodograph map

Programme target T-loc-born-infeld-solution (`programme/roadmap.toml`; layer 3, model `quasilinear`).
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/labeled/ghd_02_19.tex` (same line numbers as `legacy/orig`).

* **`ersthm:diffeo_theorem`** — Theorem 3.22, `:298–301`, cited there, proved here: `Lorentz.Quasilinear.BornInfeld.IsProfile.ers_theorem_3_22`.
* **`erslem:lemma_sing`** — Lemma 3.25, `:319–322`: `Lorentz.Quasilinear.BornInfeld.IsProfile.ers_lemma_3_25`.
* **`erslem:grhosigma`** — Lemma 3.27, `:335–342`: `Lorentz.Quasilinear.BornInfeld.IsProfile.ers_lemma_3_27`.
* **`ersthm:global_theorem`** — Theorem 3.35, `:401–404`: `Lorentz.Quasilinear.BornInfeld.IsProfile.ers_theorem_3_35`.

> Let $\Phi_1(\rho)$ and $\Phi_2(\sigma)$ be smooth functions defined for all $(\rho,\sigma) \in \R^2$. Let $V$ be a connected open subset of
> $\mathbb{R}^2$. If the map $\Psi:V \rightarrow U \subset \mathbb{R}^2$ defined by (\ref{xisol}) and (\ref{etasol}) is a diffeomorphism then
> (\ref{Phi_sol}) defines a smooth solution $\Phi: U \rightarrow  \mathbb{R}$ of the Born-Infeld scalar equation of motion.
> (Theorem 3.22)

> Assume that $\Psi:V\rightarrow U$ is a diffeomorphism such that $\Phi_1'(\rho) \Phi_2'(\sigma) \rightarrow 1$ as $(\rho,\sigma) \rightarrow
> (\rho_0,\sigma_0)$ for some $(\rho_0,\sigma_0) \in \partial V$. Let $\gamma:(0,1) \rightarrow V$ be a smooth curve with $\gamma(t) \rightarrow
> (\rho_0,\sigma_0)$ as $t \rightarrow 1$. Then the gradient of the solution $\Phi$ at the point $\Psi(\gamma(t))$ diverges as $t \rightarrow 1$.
> (Lemma 3.25)

> Consider a Born-Infeld solution constructed as in Theorem \ref{diffeo_theorem}. In coordinates $(\rho,\sigma)$, the metric (\ref{gdef}) is \be g
> =c  \left( 1 + \Phi_1'(\rho) \Phi_2'(\sigma) \right)^2 d\rho d\sigma \ee
> (Lemma 3.27)

> Let $\Phi_1$ and $\Phi_2$ be smooth functions on the real line such that the integrals in (\ref{xisol}) and (\ref{etasol}) converge for $\rho
> \rightarrow -\infty$ and $\sigma \rightarrow \infty$. Assume that  $\Phi_1'(\rho)^2 \Phi_2'(\sigma)^2 < 1$ for all $(\rho,\sigma)$. Then the map
> $\Psi: \mathbb{R}^2 \rightarrow \mathbb{R}^2$ defined by (\ref{xisol}), (\ref{etasol}) is a diffeomorphism and so the Born-Infeld solution of
> Theorem \ref{diffeo_theorem} is a globally defined smooth solution.
> (Theorem 3.35)

* The equation (3.7) is `IsSolution (biForm c) (fun _ _ ↦ 0) U Φ`, the package's (4.61) for the metric (3.9), `biForm c`. It is the printed equation,
  with the matrix (3.8), for a hyperbolic solution: `isSolution_biForm_iff`; written out, (3.40): `isSolution_biForm_iff_expanded`.
* `c = 1` is subluminal in the package's sense, `biForm_isSubluminal`; `c = -1` is superluminal for its own Minkowski metric (3.16), whose time is
  `x¹`, `biForm_isSuperluminal`; `minkC_neg_one_swap` compares the two Minkowski metrics.
* The solution (3.21) is `hodographSolution Φ₁ Φ₂ V`; the theorems take any `Φ` with `Φ ∘ Ψ = Φ₁(ρ) + Φ₂(σ)` on `V`, `IsHodographSolution`.
* Theorem 3.22 is a computation: `D²Φ(∂_ρ, ∂_σ) = 0` (`IsProfile.hessian_solution`), and `∂_ρ`, `∂_σ` are the null directions of `g` (3.27).

## Hypothesis checklist

| paper | here |
|---|---|
| `Φ₁`, `Φ₂` smooth, the integrals in (3.19), (3.20) convergent (`:290`) | ✓ `IsProfile` |
| `c = 1` or `c = -1` | ⚠ weakened: any `c ≠ 0`, with `m = -c (dx⁰)² + c (dx¹)²` as in (3.16) |
| `V` connected | ⚠ weakened: not used. `U` is then connected, `IsDiffeoOn.isConnected_inMink` |
| `U ⊂ ℝ²`, coordinates `(ξ, η)` | ✓ `inMink U` is `U` in the coordinates `(x⁰, x¹)` of the equation |
| 3.35: the integrals converge also for `ρ → -∞` and `σ → ∞` | ⚠ weakened: not used; `IsProfile.of_integrable` gives `IsProfile` from it |
| 3.25: `γ` smooth | ⚠ weakened: any `γ` with values in `V` on `(0, 1)`; also along `V`, `IsProfile.tendsto_gradient` |

## SCOPE (disclosed)

* The convergence of the integrals is not repeated in Theorem 3.22. It is the assumption of `:290`, without which (3.19) and (3.20) have no meaning.
* « The gradient diverges » (3.25): `|∂_ξ Φ|` and `|∂_η Φ|`, the two components that the proof computes (3.26), and the norm of `dΦ` tend to `+∞`: the three are
  in the conclusion. A component in other coordinates, `∂₀Φ` for instance, need not.
* « In coordinates `(ρ, σ)` » (3.27): the pull-back by `(ρ, σ) ↦ x`, with `dρ dσ` the symmetric product: `g` is symmetric by (3.9),
  and `:489–497` gives `m̂ = -(dy⁰)² + (dy¹)²` for `ρ = y¹ - y⁰`, `σ = y¹ + y⁰`, `c = 1`. In the same way (3.16) is `c dξ dη` (`minkC_eq_mhat`).
* `IsSolution` asks the metric (3.9) to be Lorentzian, (3.11). It is part of the conclusion of Theorem 3.22, which does not print it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

/-! ### Symmetric forms on the plane -/

section Plane

variable {B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}

theorem planeForm_apply (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (v w : ℝ × ℝ) :
    B v w = v.1 * w.1 * B (1, 0) (1, 0) + v.1 * w.2 * B (1, 0) (0, 1) + v.2 * w.1 * B (0, 1) (1, 0) +
      v.2 * w.2 * B (0, 1) (0, 1) := by
  have h : ∀ v : ℝ × ℝ, v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := fun v ↦ by ext <;> simp
  conv_lhs => rw [h v, h w]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

/-- **A symmetric form on the plane is Lorentzian if and only if its determinant is negative.** -/
theorem isLorentzForm_iff_det_neg (hs : ∀ v w, B v w = B w v) :
    IsLorentzForm B ↔ B (1, 0) (1, 0) * B (0, 1) (0, 1) - B (1, 0) (0, 1) ^ 2 < 0 := by
  have hB := planeForm_apply B
  rw [hs (0, 1) (1, 0)] at hB
  generalize B (1, 0) (1, 0) = A at hB ⊢
  generalize B (1, 0) (0, 1) = C at hB ⊢
  generalize B (0, 1) (0, 1) = D at hB ⊢
  have key : ∀ t v : ℝ × ℝ, B t t * B v v - B t v ^ 2 = (A * D - C ^ 2) * (t.1 * v.2 - t.2 * v.1) ^ 2 := fun t v ↦ by
    rw [hB t t, hB v v, hB t v]; ring
  constructor
  · rintro ⟨-, t, ht, hpos⟩
    let v : ℝ × ℝ := (-(t.1 * C + t.2 * D), t.1 * A + t.2 * C)
    have h1 : B t v = 0 := by rw [hB]; ring
    have h2 : t.1 * v.2 - t.2 * v.1 = B t t := by rw [hB]; ring
    have h3 : v ≠ 0 := fun h ↦ ht.ne (by rw [← h2, h]; simp)
    have h4 := key t v
    have h5 := mul_neg_of_neg_of_pos ht (hpos v h1 h3)
    rw [h1, h2] at h4
    have h6 : (A * D - C ^ 2) * B t t ^ 2 < 0 := by rw [← h4]; simpa using h5
    exact neg_of_mul_neg_left h6 (sq_nonneg _)
  · intro hdet
    have hex : ∃ t, B t t < 0 := by
      rcases lt_trichotomy A 0 with hA | hA | hA
      · exact ⟨(1, 0), by rw [hB]; simpa using hA⟩
      · have hC : C ≠ 0 := by rintro rfl; simp [hA] at hdet
        refine ⟨(-(D + 1) / (2 * C), 1), ?_⟩
        rw [hB, hA]
        have : -(D + 1) / (2 * C) * 1 * C + 1 * (-(D + 1) / (2 * C)) * C = -(D + 1) := by field_simp; ring
        simp only
        linarith
      · refine ⟨(-C, A), ?_⟩
        rw [hB]
        have := mul_neg_of_pos_of_neg hA hdet
        simp only
        linarith
    obtain ⟨t, ht⟩ := hex
    refine ⟨hs, t, ht, fun v hv hv0 ↦ ?_⟩
    have h1 := key t v
    rw [hv] at h1
    have h2 : t.1 * v.2 - t.2 * v.1 ≠ 0 := fun h ↦ hv0 (by
      have e1 : v.1 * B t t = t.1 * B t v := by rw [hB, hB]; linear_combination (-(C * t.1) - D * t.2) * h
      have e2 : v.2 * B t t = t.2 * B t v := by rw [hB, hB]; linear_combination (A * t.1 + C * t.2) * h
      rw [hv, mul_zero] at e1 e2
      exact Prod.ext ((mul_eq_zero.1 e1).resolve_right ht.ne) ((mul_eq_zero.1 e2).resolve_right ht.ne))
    have h3 : B t t * B v v < 0 := by
      have := mul_neg_of_neg_of_pos hdet (sq_pos_of_ne_zero h2)
      linarith
    exact pos_of_mul_neg_right h3 ht.le

/-- In a basis of null vectors of `b` the trace of `T` for `b` is a multiple of `T(e₁, e₂) + T(e₂, e₁)`. -/
theorem formTrace_eq_zero_of_null {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] {b T : K →L[ℝ] K →L[ℝ] ℝ}
    (hb : b.IsInvertible) (hs : ∀ v w, b v w = b w v) (e : Basis (Fin 2) ℝ K) (h0 : b (e 0) (e 0) = 0)
    (h1 : b (e 1) (e 1) = 0) (hT : T (e 0) (e 1) = 0) (hT' : T (e 1) (e 0) = 0) : formTrace b T = 0 := by
  rw [formTrace_eq_sum hb hs T e]
  simp [Fin.sum_univ_two, Matrix.inv_def, Matrix.adjugate_fin_two, h0, h1, hT, hT']

end Plane

namespace Quasilinear

namespace BornInfeld

/-! ### The equation -/

/-- **The null coordinates (3.17)** (`ghd_02_19.tex:272–275`): `x = (x⁰, x¹) ↦ (ξ, η) = (x¹ - x⁰, x¹ + x⁰)`. -/
def nullCoord : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ))
    ((1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun v ↦ by ext <;> simp <;> ring) (fun v ↦ by ext <;> simp <;> ring)

@[simp] theorem nullCoord_apply (x : ℝ × ℝ) : nullCoord x = (x.2 - x.1, x.2 + x.1) := rfl

theorem nullCoord_symm_apply (y : ℝ × ℝ) : nullCoord.symm y = ((y.2 - y.1) / 2, (y.1 + y.2) / 2) := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  ext <;> simp <;> ring

/-- **Minkowski's metric (3.16)**, `m = -c (dx⁰)² + c (dx¹)²` (`ghd_02_19.tex:267–271`). For `c = 1` it is `Lorentz.minkowskiForm ℝ`. -/
def minkC (c : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := c • minkowskiForm ℝ

@[simp] theorem minkC_apply (c : ℝ) (v w : ℝ × ℝ) : minkC c v w = c * (-(v.1 * w.1) + v.2 * w.2) := by
  simp [minkC, mul_comm w.2]

theorem minkC_one : minkC 1 = minkowskiForm ℝ := one_smul _ _

/-- `m = c dξ dη`. -/
theorem minkC_eq_mhat (c : ℝ) (v w : ℝ × ℝ) : minkC c v w = mhat c (nullCoord v) (nullCoord w) := by
  simp only [minkC_apply, mhat_apply, nullCoord_apply]; ring

/-- For `c = -1` the metric (3.16) is Minkowski's with `x¹` as time: the exchange of `x⁰` and `x¹` carries one to the other. -/
theorem minkC_neg_one_swap (v w : ℝ × ℝ) : minkC (-1) v.swap w.swap = minkowskiForm ℝ v w := by
  rw [← minkC_one]; simp only [minkC_apply, Prod.fst_swap, Prod.snd_swap]; ring

/-- **The metric (3.9) of the Born–Infeld scalar**, `g_{μν} = m_{μν} + c ∂_μΦ ∂_νΦ` (`ghd_02_19.tex:176–180`), as a function
of the values of `Φ` and `dΦ`. -/
def biForm (c : ℝ) (_ : ℝ) (p : (ℝ × ℝ) →L[ℝ] ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := minkC c + c • p.smulRight p

@[simp] theorem biForm_apply (c a : ℝ) (p : (ℝ × ℝ) →L[ℝ] ℝ) (v w : ℝ × ℝ) :
    biForm c a p v w = c * (-(v.1 * w.1) + v.2 * w.2) + c * (p v * p w) := by
  simp [biForm]

theorem biForm_symm (c a : ℝ) (p : (ℝ × ℝ) →L[ℝ] ℝ) (v w : ℝ × ℝ) : biForm c a p v w = biForm c a p w v := by
  simp only [biForm_apply]; ring

theorem contDiff_biForm (c : ℝ) (n : ℕ∞ω) : ContDiff ℝ n (fun q : ℝ × ((ℝ × ℝ) →L[ℝ] ℝ) ↦ biForm c q.1 q.2) :=
  by
  have h1 : ContDiff ℝ n (fun q : ℝ × ((ℝ × ℝ) →L[ℝ] ℝ) ↦ q.2.smulRight q.2) := contDiff_snd.smulRight contDiff_snd
  exact contDiff_const.add (h1.const_smul c)

/-- **(3.11): `g` is Lorentzian if and only if `1 + c m^{ρσ} ∂_ρΦ ∂_σΦ > 0`** (`ghd_02_19.tex:181–189`). With
`m^{ρσ} = c⁻¹ diag(-1, 1)` the left side is `1 - (∂₀Φ)² + (∂₁Φ)²`. -/
theorem biForm_isLorentzForm_iff {c : ℝ} (hc : c ≠ 0) (a : ℝ) (p : (ℝ × ℝ) →L[ℝ] ℝ) :
    IsLorentzForm (biForm c a p) ↔ 0 < 1 - p (1, 0) ^ 2 + p (0, 1) ^ 2 := by
  rw [isLorentzForm_iff_det_neg (biForm_symm c a p)]
  have h2 : 0 < c ^ 2 := by positivity
  simp only [biForm_apply]
  have e : (c * (-(1 * 1) + 0 * 0) + c * (p (1, 0) * p (1, 0))) * (c * (-(0 * 0) + 1 * 1) + c * (p (0, 1) * p (0, 1))) -
      (c * (-(1 * 0) + 0 * 1) + c * (p (1, 0) * p (0, 1))) ^ 2 = -(c ^ 2 * (1 - p (1, 0) ^ 2 + p (0, 1) ^ 2)) := by ring
  rw [e, neg_lt_zero]
  exact mul_pos_iff_of_pos_left h2

/-- **`c = 1` is subluminal** (`ghd_02_19.tex:196`), in the package's sense; so is every `c > 0`. -/
theorem biForm_isSubluminal {c : ℝ} (hc : 0 < c) : IsSubluminal (biForm c) := fun a p _ v _ h ↦ by
  rw [← minkC_one, minkC_apply]
  rw [biForm_apply, ← mul_add] at h
  have := nonpos_of_mul_nonpos_right h hc
  nlinarith [mul_self_nonneg (p v)]

/-- **`c = -1` is superluminal** (`ghd_02_19.tex:196`, definition `:102`): every vector causal for `m` is causal for `g`,
`m` being (3.16) with this `c`. So is every `c < 0`. -/
theorem biForm_isSuperluminal {c : ℝ} (hc : c < 0) (a : ℝ) (p : (ℝ × ℝ) →L[ℝ] ℝ) (_ : IsLorentzForm (biForm c a p))
    (v : ℝ × ℝ) (_ : v ≠ 0) (h : minkC c v v ≤ 0) : biForm c a p v v ≤ 0 := by
  rw [minkC_apply] at h
  rw [biForm_apply]
  nlinarith [mul_nonneg (neg_nonneg.2 hc.le) (mul_self_nonneg (p v))]

/-- `m^{μν}`, the inverse of (3.16): `c⁻¹ diag(-1, 1)`. -/
def minkInv (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-c⁻¹, 0; 0, c⁻¹]

/-- **(3.8) as printed** (`ghd_02_19.tex:172–175`), for the gradient `d = (∂₀Φ, ∂₁Φ)`:
`g^{μν} = m^{μν} - c m^{μρ} m^{νσ} ∂_ρΦ ∂_σΦ / (1 + c m^{λτ} ∂_λΦ ∂_τΦ)`. -/
def biInv (c : ℝ) (d : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := .of fun μ ν ↦
  minkInv c μ ν - c * (∑ ρ, ∑ σ, minkInv c μ ρ * minkInv c ν σ * d ρ * d σ) /
    (1 + c * ∑ l, ∑ τ, minkInv c l τ * d l * d τ)

theorem one_add_minkInv {c : ℝ} (hc : c ≠ 0) (d : Fin 2 → ℝ) :
    1 + c * ∑ l, ∑ τ, minkInv c l τ * d l * d τ = 1 - d 0 ^ 2 + d 1 ^ 2 := by
  simp [minkInv, Fin.sum_univ_two]; field_simp; ring

/-- (3.8) is the inverse matrix of (3.9). -/
theorem biForm_inv {c : ℝ} (hc : c ≠ 0) (a : ℝ) (p : (ℝ × ℝ) →L[ℝ] ℝ) (hN : 1 - p (1, 0) ^ 2 + p (0, 1) ^ 2 ≠ 0) :
    (Matrix.of fun i j ↦ biForm c a p (Basis.finTwoProd ℝ i) (Basis.finTwoProd ℝ j))⁻¹ = biInv c ![p (1, 0), p (0, 1)] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [biInv, Matrix.of_apply, one_add_minkInv hc]
  fin_cases i <;> fin_cases j <;> simp [minkInv, Fin.sum_univ_two] <;> field_simp <;> ring

/-- **The equation of motion (3.7) as printed** (`ghd_02_19.tex:167–189`). `IsSolution (biForm c) 0 U Φ` says: `Φ` is smooth
on `U`, (3.11) holds on `U`, that is the solution is hyperbolic, and `g^{μν} ∂_μ ∂_ν Φ = 0` on `U` with `g^{μν}` the matrix (3.8). -/
theorem isSolution_biForm_iff {c : ℝ} (hc : c ≠ 0) {U : Opens (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ} :
    IsSolution (biForm c) (fun _ _ ↦ 0) U Φ ↔ ContDiffOn ℝ ∞ Φ U ∧
      (∀ x ∈ U, 0 < 1 + c * ∑ l, ∑ τ, minkInv c l τ * ![fderiv ℝ Φ x (1, 0), fderiv ℝ Φ x (0, 1)] l *
        ![fderiv ℝ Φ x (1, 0), fderiv ℝ Φ x (0, 1)] τ) ∧
      ∀ x ∈ U, ∑ μ, ∑ ν, biInv c ![fderiv ℝ Φ x (1, 0), fderiv ℝ Φ x (0, 1)] μ ν *
        fderiv ℝ (fun y ↦ fderiv ℝ Φ y (![(1, 0), (0, 1)] ν)) x (![(1, 0), (0, 1)] μ) = 0 := by
  rw [isSolution_iff_coordinates (Basis.finTwoProd ℝ)]
  refine and_congr_right fun _ ↦ ?_
  have h1 : (∀ x ∈ U, IsLorentzForm (field (biForm c) Φ x)) ↔ ∀ x ∈ U, 0 < 1 + c * ∑ l, ∑ τ, minkInv c l τ *
      ![fderiv ℝ Φ x (1, 0), fderiv ℝ Φ x (0, 1)] l * ![fderiv ℝ Φ x (1, 0), fderiv ℝ Φ x (0, 1)] τ :=
    forall₂_congr fun x _ ↦ by rw [one_add_minkInv hc]; exact biForm_isLorentzForm_iff hc _ _
  rw [← h1]
  refine and_congr_right fun hL ↦ forall₂_congr fun x hx ↦ ?_
  rw [biForm_inv hc _ _ ((biForm_isLorentzForm_iff hc _ _).1 (hL x hx)).ne']
  have e : ∀ i, (Basis.finTwoProd ℝ i : ℝ × ℝ) = ![(1, 0), (0, 1)] i := fun i ↦ by fin_cases i <;> simp
  simp only [e]

/-- **(3.40)** (`ghd_02_19.tex:440–442`), the equation written out, for every `c ≠ 0`: the two theories have the same functions `Φ` as
hyperbolic solutions (the transformation of `:198` keeps `Φ`). -/
theorem isSolution_biForm_iff_expanded {c : ℝ} (hc : c ≠ 0) {U : Opens (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ} :
    IsSolution (biForm c) (fun _ _ ↦ 0) U Φ ↔ ContDiffOn ℝ ∞ Φ U ∧
      (∀ x ∈ U, 0 < 1 - fderiv ℝ Φ x (1, 0) ^ 2 + fderiv ℝ Φ x (0, 1) ^ 2) ∧
      ∀ x ∈ U, -(1 + fderiv ℝ Φ x (0, 1) ^ 2) * fderiv ℝ (fderiv ℝ Φ) x (1, 0) (1, 0) +
        2 * fderiv ℝ Φ x (1, 0) * fderiv ℝ Φ x (0, 1) * fderiv ℝ (fderiv ℝ Φ) x (1, 0) (0, 1) +
        (1 - fderiv ℝ Φ x (1, 0) ^ 2) * fderiv ℝ (fderiv ℝ Φ) x (0, 1) (0, 1) = 0 := by
  rw [isSolution_biForm_iff hc]
  refine and_congr_right fun hΦ ↦ ?_
  simp only [one_add_minkInv hc, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine and_congr_right fun hN ↦ forall₂_congr fun x hx ↦ ?_
  have hC := hΦ.contDiffAt (U.isOpen.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ Φ) x := (hC.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
  have hsymm : fderiv ℝ (fderiv ℝ Φ) x (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ Φ) x (1, 0) (0, 1) :=
    (hC.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) _ _
  have e : ∀ v w : ℝ × ℝ, fderiv ℝ (fun y ↦ fderiv ℝ Φ y w) x v = fderiv ℝ (fderiv ℝ Φ) x v w := fun v w ↦ by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
  have hN' := (hN x hx).ne'
  simp only [Fin.sum_univ_two, biInv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, e,
    minkInv, hsymm]
  generalize fderiv ℝ Φ x (1, 0) = s at hN' ⊢
  generalize fderiv ℝ Φ x (0, 1) = t at hN' ⊢
  generalize fderiv ℝ (fderiv ℝ Φ) x (1, 0) (1, 0) = A
  generalize fderiv ℝ (fderiv ℝ Φ) x (1, 0) (0, 1) = C
  generalize fderiv ℝ (fderiv ℝ Φ) x (0, 1) (0, 1) = D
  have h3 : c⁻¹ * (1 - s ^ 2 + t ^ 2)⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hc) (inv_ne_zero hN')
  have hden : 1 + c * (-c⁻¹ * s * s + 0 * s * t + (0 * t * s + c⁻¹ * t * t)) = 1 - s ^ 2 + t ^ 2 := by field_simp; ring
  rw [hden]
  have key : ∀ L R : ℝ, L = c⁻¹ * (1 - s ^ 2 + t ^ 2)⁻¹ * R → (L = 0 ↔ R = 0) := fun L R e ↦ by
    rw [e, mul_eq_zero, or_iff_right h3]
  refine key _ _ ?_
  field_simp
  ring

/-! ### The solution -/

/-- The point `x = (x⁰, x¹)` with `(ξ, η) = Ψ(ρ, σ)`. -/
def hodographPt (Φ₁ Φ₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := nullCoord.symm (hodograph Φ₁ Φ₂ p)

/-- A set `U` of the plane `(ξ, η)`, read in the coordinates `(x⁰, x¹)`. -/
def inMink (U : Opens (ℝ × ℝ)) : Opens (ℝ × ℝ) := ⟨nullCoord ⁻¹' U, U.isOpen.preimage nullCoord.continuous⟩

@[simp] theorem mem_inMink {U : Opens (ℝ × ℝ)} {x : ℝ × ℝ} : x ∈ inMink U ↔ nullCoord x ∈ U := Iff.rfl

@[simp] theorem inMink_top : inMink ⊤ = ⊤ := rfl

/-- **(3.21)**: `Φ(ξ, η) = Φ₁(ρ(ξ, η)) + Φ₂(σ(ξ, η))`, that is `Φ ∘ Ψ = Φ₁(ρ) + Φ₂(σ)` on `V`. It determines `Φ` on `Ψ(V)`. -/
def IsHodographSolution (Φ₁ Φ₂ : ℝ → ℝ) (V : Opens (ℝ × ℝ)) (Φ : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ V, Φ (hodographPt Φ₁ Φ₂ p) = Φ₁ p.1 + Φ₂ p.2

/-- **(3.21) as a function of `x`**: `Φ₁(ρ) + Φ₂(σ)` for `(ρ, σ) ∈ V` the point with `Ψ(ρ, σ) = (ξ, η)`. -/
def hodographSolution (Φ₁ Φ₂ : ℝ → ℝ) (V : Opens (ℝ × ℝ)) (x : ℝ × ℝ) : ℝ :=
  Φ₁ (Function.invFunOn (hodograph Φ₁ Φ₂) V (nullCoord x)).1 + Φ₂ (Function.invFunOn (hodograph Φ₁ Φ₂) V (nullCoord x)).2

/-- The differential `P dξ + Q dη`. -/
def nullCovec (P Q : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (P • ContinuousLinearMap.fst ℝ ℝ ℝ + Q • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L (nullCoord : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)

@[simp] theorem nullCovec_apply (P Q : ℝ) (v : ℝ × ℝ) : nullCovec P Q v = P * (v.2 - v.1) + Q * (v.2 + v.1) := by
  simp [nullCovec]

theorem nullCovec_nullCoord_symm (P Q : ℝ) (y : ℝ × ℝ) : nullCovec P Q (nullCoord.symm y) = P * y.1 + Q * y.2 := by
  simp [nullCovec, -nullCoord_apply]

variable {Φ₁ Φ₂ : ℝ → ℝ} {V U : Opens (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ} {c : ℝ}

theorem IsDiffeoOn.isHodographSolution (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) :
    IsHodographSolution Φ₁ Φ₂ V (hodographSolution Φ₁ Φ₂ V) := fun p hp ↦ by
  have h1 : nullCoord (hodographPt Φ₁ Φ₂ p) = hodograph Φ₁ Φ₂ p := nullCoord.apply_symm_apply _
  have h2 : Function.invFunOn (hodograph Φ₁ Φ₂) V (hodograph Φ₁ Φ₂ p) = p := hd.injOn.leftInvOn_invFunOn hp
  rw [hodographSolution, h1, h2]

theorem mem_inMink_hodographPt (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) {p : ℝ × ℝ} (hp : p ∈ V) :
    hodographPt Φ₁ Φ₂ p ∈ inMink U := by
  rw [mem_inMink, hodographPt, nullCoord.apply_symm_apply]; exact hd.2.1 hp

theorem exists_hodographPt_eq (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) {x : ℝ × ℝ} (hx : x ∈ inMink U) :
    ∃ p ∈ V, hodographPt Φ₁ Φ₂ p = x := by
  obtain ⟨p, hp, e⟩ := hd.image_eq.symm.subset (mem_inMink.1 hx)
  exact ⟨p, hp, by rw [hodographPt, e, nullCoord.symm_apply_apply]⟩

/-- The solution of (3.21) is unique on `U`. -/
theorem IsHodographSolution.eqOn {Φ' : ℝ × ℝ → ℝ} (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U)
    (hΦ : IsHodographSolution Φ₁ Φ₂ V Φ) (hΦ' : IsHodographSolution Φ₁ Φ₂ V Φ') : EqOn Φ Φ' (inMink U) := fun x hx ↦ by
  obtain ⟨p, hp, rfl⟩ := exists_hodographPt_eq hd hx
  rw [hΦ p hp, hΦ' p hp]

/-- The domain is connected when `V` is: a hyperbolic solution in the sense of `ghd_02_19.tex:100`. -/
theorem IsDiffeoOn.isConnected_inMink (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (hV : IsConnected (V : Set (ℝ × ℝ))) :
    IsConnected (inMink U : Set (ℝ × ℝ)) := by
  have : (inMink U : Set (ℝ × ℝ)) = nullCoord.symm '' (hodograph Φ₁ Φ₂ '' V) := by
    rw [hd.image_eq]; exact (nullCoord.symm.toEquiv.image_eq_preimage_symm _).symm
  rw [this]
  exact (hV.image _ hd.1.continuousOn).image _ nullCoord.symm.continuous.continuousOn

namespace IsProfile

variable (h : IsProfile Φ₁ Φ₂)
include h

theorem hasFDerivAt_hodographPt (p : ℝ × ℝ) : HasFDerivAt (hodographPt Φ₁ Φ₂)
    ((nullCoord.symm : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) ∘L jac (deriv Φ₁ p.1) (deriv Φ₂ p.2)) p :=
  nullCoord.symm.hasFDerivAt.comp p (h.hasFDerivAt_hodograph p)

theorem contDiffOn_solution (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (hΦ : IsHodographSolution Φ₁ Φ₂ V Φ) :
    ContDiffOn ℝ ∞ Φ (inMink U) := by
  obtain ⟨-, -, k, hk, hkm, hl, hr⟩ := id hd
  have h1 : ContDiffOn ℝ ∞ (fun x ↦ k (nullCoord x)) (inMink U) := hk.comp nullCoord.contDiff.contDiffOn fun x hx ↦ hx
  refine ((h.smooth₁.comp_contDiffOn (contDiff_fst.comp_contDiffOn h1)).add
    (h.smooth₂.comp_contDiffOn (contDiff_snd.comp_contDiffOn h1))).congr fun x hx ↦ ?_
  have h2 := hΦ (k (nullCoord x)) (hkm hx)
  rwa [hodographPt, hr hx, nullCoord.symm_apply_apply] at h2

theorem one_sub_ne_zero (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) {p : ℝ × ℝ} (hp : p ∈ V) :
    1 - deriv Φ₁ p.1 * deriv Φ₂ p.2 ≠ 0 ∧ 1 + deriv Φ₁ p.1 * deriv Φ₂ p.2 ≠ 0 := by
  have := h.jacobian_ne_zero hd hp
  rw [show 1 - deriv Φ₁ p.1 ^ 2 * deriv Φ₂ p.2 ^ 2 =
    (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2) * (1 + deriv Φ₁ p.1 * deriv Φ₂ p.2) by ring] at this
  exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩

/-- **(3.26), the differential of the solution** (`ghd_02_19.tex:324–327`): at `Ψ(ρ, σ)`,
`dΦ = Φ₁'/(1 - Φ₁'Φ₂') dξ + Φ₂'/(1 - Φ₁'Φ₂') dη`. -/
theorem fderiv_solution (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (hΦ : IsHodographSolution Φ₁ Φ₂ V Φ) {p : ℝ × ℝ}
    (hp : p ∈ V) : fderiv ℝ Φ (hodographPt Φ₁ Φ₂ p) =
      nullCovec (deriv Φ₁ p.1 / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2)) (deriv Φ₂ p.2 / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2)) := by
  have h0 := (h.one_sub_ne_zero hd hp).1
  have hj := h.jacobian_ne_zero hd hp
  have h1 := (((h.contDiffOn_solution hd hΦ).contDiffAt ((inMink U).isOpen.mem_nhds
    (mem_inMink_hodographPt hd hp))).differentiableAt (by simp)).hasFDerivAt.comp p (h.hasFDerivAt_hodographPt p)
  have h2 : HasFDerivAt (Φ ∘ hodographPt Φ₁ Φ₂)
      (deriv Φ₁ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + deriv Φ₂ p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (((h.hasDerivAt₁ p.1).comp_hasFDerivAt p hasFDerivAt_fst).add
      ((h.hasDerivAt₂ p.2).comp_hasFDerivAt p hasFDerivAt_snd)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (V.isOpen.mem_nhds hp) fun q hq ↦ hΦ q hq)
  have h3 := h1.unique h2
  refine ContinuousLinearMap.ext fun v ↦ ?_
  obtain ⟨w, rfl⟩ := ((jacEquiv hj).trans nullCoord.symm).surjective v
  have h4 : ((jacEquiv hj).trans nullCoord.symm) w =
      ((nullCoord.symm : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) ∘L jac (deriv Φ₁ p.1) (deriv Φ₂ p.2)) w := rfl
  rw [h4, ← ContinuousLinearMap.comp_apply, h3]
  change _ = nullCovec _ _ (nullCoord.symm (jac _ _ w))
  rw [nullCovec_nullCoord_symm, jac_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp
  ring

/-- **(3.26) as printed**: `∂_ξ Φ` and `∂_η Φ` in the coordinates `(ξ, η)`. -/
theorem partial_solution (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (hΦ : IsHodographSolution Φ₁ Φ₂ V Φ) {p : ℝ × ℝ}
    (hp : p ∈ V) :
    fderiv ℝ (fun y ↦ Φ (nullCoord.symm y)) (hodograph Φ₁ Φ₂ p) (1, 0) = deriv Φ₁ p.1 / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2) ∧
      fderiv ℝ (fun y ↦ Φ (nullCoord.symm y)) (hodograph Φ₁ Φ₂ p) (0, 1) =
        deriv Φ₂ p.2 / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2) := by
  have h1 := (((h.contDiffOn_solution hd hΦ).contDiffAt ((inMink U).isOpen.mem_nhds
    (mem_inMink_hodographPt hd hp))).differentiableAt (by simp)).hasFDerivAt
  rw [h.fderiv_solution hd hΦ hp] at h1
  have h2 := (h1.comp (hodograph Φ₁ Φ₂ p) nullCoord.symm.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ Φ (nullCoord.symm y)) _ = _ at h2
  rw [h2]
  constructor <;> refine (nullCovec_nullCoord_symm _ _ _).trans ?_ <;> simp

/-- **ERS Lemma 3.27** (`ghd_02_19.tex:335–340`): in the coordinates `(ρ, σ)`, that is pulled back by `Ψ`, the metric (3.9)
of the solution is `c (1 + Φ₁'(ρ) Φ₂'(σ))² dρ dσ = (1 + Φ₁'(ρ) Φ₂'(σ))² m̂`. -/
theorem ers_lemma_3_27 (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (hΦ : IsHodographSolution Φ₁ Φ₂ V Φ) (c : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ V) : (field (biForm c) Φ (hodographPt Φ₁ Φ₂ p)).bilinearComp (fderiv ℝ (hodographPt Φ₁ Φ₂) p)
      (fderiv ℝ (hodographPt Φ₁ Φ₂) p) = (1 + deriv Φ₁ p.1 * deriv Φ₂ p.2) ^ 2 • mhat c := by
  have h0 := (h.one_sub_ne_zero hd hp).1
  rw [(h.hasFDerivAt_hodographPt p).fderiv]
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  change biForm c (Φ (hodographPt Φ₁ Φ₂ p)) (fderiv ℝ Φ (hodographPt Φ₁ Φ₂ p)) (nullCoord.symm (jac _ _ v)) (nullCoord.symm (jac _ _ w)) =
    (1 + deriv Φ₁ p.1 * deriv Φ₂ p.2) ^ 2 * mhat c v w
  rw [h.fderiv_solution hd hΦ hp]
  have e : ∀ (P : (ℝ × ℝ) →L[ℝ] ℝ) (x y : ℝ × ℝ), biForm c (Φ (hodographPt Φ₁ Φ₂ p)) P x y = minkC c x y + c * (P x * P y) :=
    fun P x y ↦ by simp
  rw [e, minkC_eq_mhat, nullCoord.apply_symm_apply, nullCoord.apply_symm_apply, nullCovec_nullCoord_symm,
    nullCovec_nullCoord_symm]
  have key : ∀ v : ℝ × ℝ, deriv Φ₁ p.1 / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2) * (v.1 - deriv Φ₂ p.2 ^ 2 * v.2) +
      deriv Φ₂ p.2 / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2) * (v.2 - deriv Φ₁ p.1 ^ 2 * v.1) =
      deriv Φ₁ p.1 * v.1 + deriv Φ₂ p.2 * v.2 := fun v ↦ by
    field_simp
    ring
  simp only [mhat_apply, jac_apply, key]
  ring

/-- The metric (3.9) of the solution is Lorentzian: (3.11) reads `((1 + Φ₁'Φ₂')/(1 - Φ₁'Φ₂'))² > 0`. -/
theorem isLorentzForm_solution (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (hΦ : IsHodographSolution Φ₁ Φ₂ V Φ) (hc : c ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ V) : IsLorentzForm (field (biForm c) Φ (hodographPt Φ₁ Φ₂ p)) := by
  obtain ⟨h0, h1⟩ := h.one_sub_ne_zero hd hp
  refine (biForm_isLorentzForm_iff hc _ _).2 ?_
  rw [h.fderiv_solution hd hΦ hp]
  have : 1 - nullCovec (deriv Φ₁ p.1 / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2)) (deriv Φ₂ p.2 / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2)) (1, 0) ^ 2 +
      nullCovec (deriv Φ₁ p.1 / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2)) (deriv Φ₂ p.2 / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2)) (0, 1) ^ 2 =
      ((1 + deriv Φ₁ p.1 * deriv Φ₂ p.2) / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2)) ^ 2 := by
    simp only [nullCovec_apply]
    field_simp
    ring
  rw [this]
  exact sq_pos_of_ne_zero (div_ne_zero h1 h0)

/-- `∂_ρ` and `∂_σ` are conjugate for the Hessian of the solution: `D²Φ(∂_ρ, ∂_σ) = D²Φ(∂_σ, ∂_ρ) = 0`. -/
theorem hessian_solution (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (hΦ : IsHodographSolution Φ₁ Φ₂ V Φ) {p : ℝ × ℝ}
    (hp : p ∈ V) :
    fderiv ℝ (fderiv ℝ Φ) (hodographPt Φ₁ Φ₂ p) (nullCoord.symm (jac (deriv Φ₁ p.1) (deriv Φ₂ p.2) (1, 0)))
        (nullCoord.symm (jac (deriv Φ₁ p.1) (deriv Φ₂ p.2) (0, 1))) = 0 ∧
      fderiv ℝ (fderiv ℝ Φ) (hodographPt Φ₁ Φ₂ p) (nullCoord.symm (jac (deriv Φ₁ p.1) (deriv Φ₂ p.2) (0, 1)))
        (nullCoord.symm (jac (deriv Φ₁ p.1) (deriv Φ₂ p.2) (1, 0))) = 0 := by
  have h0 := (h.one_sub_ne_zero hd hp).1
  have hM : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (hodographPt Φ₁ Φ₂ p)) (hodographPt Φ₁ Φ₂ p) :=
    ((((h.contDiffOn_solution hd hΦ).contDiffAt ((inMink U).isOpen.mem_nhds
      (mem_inMink_hodographPt hd hp))).fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp := hM.comp p (h.hasFDerivAt_hodographPt p)
  have a1 : HasDerivAt (deriv Φ₁) (deriv (deriv Φ₁) p.1) p.1 := (h.contDiff_deriv₁.differentiable (by simp) _).hasDerivAt
  have a2 : HasDerivAt (deriv Φ₂) (deriv (deriv Φ₂) p.2) p.2 := (h.contDiff_deriv₂.differentiable (by simp) _).hasDerivAt
  have c1 : HasDerivAt (fun r : ℝ ↦ ((r, p.2) : ℝ × ℝ)) (1, 0) p.1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have c2 : HasDerivAt (fun s : ℝ ↦ ((p.1, s) : ℝ × ℝ)) (0, 1) p.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  constructor
  · set w := nullCoord.symm (jac (deriv Φ₁ p.1) (deriv Φ₂ p.2) (0, 1)) with hw
    have d1 := (HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ ↦ ((r, p.2) : ℝ × ℝ)) p.1 hcomp c1).clm_apply
      (hasDerivAt_const p.1 w)
    have hden := (a1.mul_const (deriv Φ₂ p.2)).const_sub 1
    have d2 := ((a1.div hden h0).mul_const (-deriv Φ₂ p.2 ^ 2)).add
      (((hasDerivAt_const p.1 (deriv Φ₂ p.2)).div hden h0).mul_const 1)
    have d3 := d1.unique (d2.congr_of_eventuallyEq ?_)
    · simp only [map_zero, add_zero] at d3
      refine d3.trans ?_
      field_simp
      ring
    · filter_upwards [c1.continuousAt.eventually_mem (V.isOpen.mem_nhds hp)] with r hr
      change fderiv ℝ Φ (hodographPt Φ₁ Φ₂ (r, p.2)) w = _
      rw [h.fderiv_solution hd hΦ hr, hw, nullCovec_nullCoord_symm]
      simp
  · set w := nullCoord.symm (jac (deriv Φ₁ p.1) (deriv Φ₂ p.2) (1, 0)) with hw
    have d1 := (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ ((p.1, s) : ℝ × ℝ)) p.2 hcomp c2).clm_apply
      (hasDerivAt_const p.2 w)
    have hden := (a2.const_mul (deriv Φ₁ p.1)).const_sub 1
    have d2 := (((hasDerivAt_const p.2 (deriv Φ₁ p.1)).div hden h0).mul_const 1).add
      ((a2.div hden h0).mul_const (-deriv Φ₁ p.1 ^ 2))
    have d3 := d1.unique (d2.congr_of_eventuallyEq ?_)
    · simp only [map_zero, add_zero] at d3
      refine d3.trans ?_
      field_simp
      ring
    · filter_upwards [c2.continuousAt.eventually_mem (V.isOpen.mem_nhds hp)] with s hs
      change fderiv ℝ Φ (hodographPt Φ₁ Φ₂ (p.1, s)) w = _
      rw [h.fderiv_solution hd hΦ hs, hw, nullCovec_nullCoord_symm]
      simp

/-- **ERS Theorem 3.22, for every function `Φ` given by (3.21)**: it is a solution of (3.7) on `U`, for every `c ≠ 0`. -/
theorem isSolution_of_isHodographSolution (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (hΦ : IsHodographSolution Φ₁ Φ₂ V Φ)
    (hc : c ≠ 0) : IsSolution (biForm c) (fun _ _ ↦ 0) (inMink U) Φ := by
  refine ⟨h.contDiffOn_solution hd hΦ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> obtain ⟨p, hp, rfl⟩ := exists_hodographPt_eq hd hx
  · exact h.isLorentzForm_solution hd hΦ hc hp
  · have hL := h.isLorentzForm_solution hd hΦ hc hp
    let L := (jacEquiv (h.jacobian_ne_zero hd hp)).trans nullCoord.symm
    let e : Basis (Fin 2) ℝ (ℝ × ℝ) := (Basis.finTwoProd ℝ).map L.toLinearEquiv
    have e0 : e 0 = nullCoord.symm (jac (deriv Φ₁ p.1) (deriv Φ₂ p.2) (1, 0)) := by
      simp only [e, Basis.map_apply, Basis.finTwoProd_zero]; rfl
    have e1 : e 1 = nullCoord.symm (jac (deriv Φ₁ p.1) (deriv Φ₂ p.2) (0, 1)) := by
      simp only [e, Basis.map_apply, Basis.finTwoProd_one]; rfl
    have key := h.ers_lemma_3_27 hd hΦ c hp
    rw [(h.hasFDerivAt_hodographPt p).fderiv] at key
    have g0 := congrArg (fun B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ ↦ B (1, 0) (1, 0)) key
    have g1 := congrArg (fun B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ ↦ B (0, 1) (0, 1)) key
    have H := h.hessian_solution hd hΦ hp
    refine formTrace_eq_zero_of_null hL.isInvertible hL.symm e ?_ ?_ ?_ ?_
    · rw [e0]; exact g0.trans (by simp)
    · rw [e1]; exact g1.trans (by simp)
    · rw [e0, e1]; exact H.1
    · rw [e0, e1]; exact H.2

/-- **ERS Theorem 3.22** (`ghd_02_19.tex:298–301`): if `Ψ : V → U` is a diffeomorphism, (3.21) defines a smooth solution
`Φ : U → ℝ` of the equation of motion (3.7) of the Born–Infeld scalar, for `c = 1`, `c = -1` and any `c ≠ 0`. It is hyperbolic. -/
theorem ers_theorem_3_22 (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (hc : c ≠ 0) :
    IsSolution (biForm c) (fun _ _ ↦ 0) (inMink U) (hodographSolution Φ₁ Φ₂ V) :=
  h.isSolution_of_isHodographSolution hd hd.isHodographSolution hc

/-- **ERS Theorem 3.35** (`ghd_02_19.tex:401–404`): if `Φ₁'(ρ)² Φ₂'(σ)² < 1` everywhere, `Ψ : ℝ² → ℝ²` is a diffeomorphism and the
solution of Theorem 3.22 is defined on the whole of Minkowski's plane. -/
theorem ers_theorem_3_35 (hlt : ∀ ρ σ, deriv Φ₁ ρ ^ 2 * deriv Φ₂ σ ^ 2 < 1) :
    IsDiffeoOn (hodograph Φ₁ Φ₂) ⊤ ⊤ ∧
      ∀ c : ℝ, c ≠ 0 → IsSolution (biForm c) (fun _ _ ↦ 0) ⊤ (hodographSolution Φ₁ Φ₂ ⊤) :=
  ⟨h.isDiffeoOn_top hlt, fun _ hc ↦ h.ers_theorem_3_22 (h.isDiffeoOn_top hlt) hc⟩

/-- **Lemma 3.25, along `V`**: `|∂_ξ Φ|`, `|∂_η Φ|` and the norm of the gradient at `Ψ(ρ, σ)` tend to infinity as
`(ρ, σ) → (ρ₀, σ₀)` in `V`. -/
theorem tendsto_gradient (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (hΦ : IsHodographSolution Φ₁ Φ₂ V Φ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ frontier (V : Set (ℝ × ℝ)))
    (hlim : Tendsto (fun p : ℝ × ℝ ↦ deriv Φ₁ p.1 * deriv Φ₂ p.2) (𝓝[V] p₀) (𝓝 1)) :
    Tendsto (fun p ↦ |fderiv ℝ (fun y ↦ Φ (nullCoord.symm y)) (hodograph Φ₁ Φ₂ p) (1, 0)|) (𝓝[V] p₀) atTop ∧
      Tendsto (fun p ↦ |fderiv ℝ (fun y ↦ Φ (nullCoord.symm y)) (hodograph Φ₁ Φ₂ p) (0, 1)|) (𝓝[V] p₀) atTop ∧
      Tendsto (fun p ↦ ‖fderiv ℝ Φ (hodographPt Φ₁ Φ₂ p)‖) (𝓝[V] p₀) atTop := by
  haveI : (𝓝[(V : Set (ℝ × ℝ))] p₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hp₀)
  have c1 : Continuous fun p : ℝ × ℝ ↦ deriv Φ₁ p.1 := h.contDiff_deriv₁.continuous.comp continuous_fst
  have c2 : Continuous fun p : ℝ × ℝ ↦ deriv Φ₂ p.2 := h.contDiff_deriv₂.continuous.comp continuous_snd
  have h1 : deriv Φ₁ p₀.1 * deriv Φ₂ p₀.2 = 1 :=
    tendsto_nhds_unique (((c1.mul c2).tendsto p₀).mono_left nhdsWithin_le_nhds) hlim
  have hV : ∀ᶠ p in 𝓝[(V : Set (ℝ × ℝ))] p₀, p ∈ V := eventually_mem_nhdsWithin
  have hinv : Tendsto (fun p : ℝ × ℝ ↦ |1 - deriv Φ₁ p.1 * deriv Φ₂ p.2|⁻¹) (𝓝[V] p₀) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · simpa using (hlim.const_sub 1).abs
    · filter_upwards [hV] with p hp using abs_pos.2 (h.one_sub_ne_zero hd hp).1
  have key : ∀ f : ℝ × ℝ → ℝ, Continuous f → f p₀ ≠ 0 →
      Tendsto (fun p ↦ |f p / (1 - deriv Φ₁ p.1 * deriv Φ₂ p.2)|) (𝓝[V] p₀) atTop := fun f hf h0 ↦ by
    refine (Tendsto.pos_mul_atTop (abs_pos.2 h0) (((hf.tendsto p₀).mono_left nhdsWithin_le_nhds).abs) hinv).congr fun p ↦ ?_
    rw [abs_div, div_eq_mul_inv]
  have k1 := key _ c1 (left_ne_zero_of_mul_eq_one h1)
  have k2 := key _ c2 (right_ne_zero_of_mul_eq_one h1)
  refine ⟨k1.congr' ?_, k2.congr' ?_, tendsto_atTop_mono' _ ?_ k1⟩
  · filter_upwards [hV] with p hp
    rw [(h.partial_solution hd hΦ hp).1]
  · filter_upwards [hV] with p hp
    rw [(h.partial_solution hd hΦ hp).2]
  · filter_upwards [hV] with p hp
    rw [h.fderiv_solution hd hΦ hp]
    refine le_trans (le_of_eq ?_) (ContinuousLinearMap.unit_le_opNorm _ ((-1 / 2, 1 / 2) : ℝ × ℝ) ?_)
    · rw [nullCovec_apply, Real.norm_eq_abs]; congr 1; ring
    · rw [Prod.norm_def, max_le_iff]; constructor <;> simp only [Real.norm_eq_abs] <;> rw [abs_le] <;> norm_num

/-- **ERS Lemma 3.25** (`ghd_02_19.tex:319–321`): along a curve `γ` of `V` that tends to `(ρ₀, σ₀)` as `t → 1`, the gradient of the
solution at `Ψ(γ(t))` diverges: `|∂_ξ Φ|`, `|∂_η Φ|` and the norm of `dΦ` tend to infinity. -/
theorem ers_lemma_3_25 (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (hΦ : IsHodographSolution Φ₁ Φ₂ V Φ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ frontier (V : Set (ℝ × ℝ)))
    (hlim : Tendsto (fun p : ℝ × ℝ ↦ deriv Φ₁ p.1 * deriv Φ₂ p.2) (𝓝[V] p₀) (𝓝 1)) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ V) (hγ₁ : Tendsto γ (𝓝[<] 1) (𝓝 p₀)) :
    Tendsto (fun t ↦ |fderiv ℝ (fun y ↦ Φ (nullCoord.symm y)) (hodograph Φ₁ Φ₂ (γ t)) (1, 0)|) (𝓝[<] 1) atTop ∧
      Tendsto (fun t ↦ |fderiv ℝ (fun y ↦ Φ (nullCoord.symm y)) (hodograph Φ₁ Φ₂ (γ t)) (0, 1)|) (𝓝[<] 1) atTop ∧
      Tendsto (fun t ↦ ‖fderiv ℝ Φ (hodographPt Φ₁ Φ₂ (γ t))‖) (𝓝[<] 1) atTop := by
  have hγV : Tendsto γ (𝓝[<] 1) (𝓝[V] p₀) := tendsto_nhdsWithin_iff.2 ⟨hγ₁, by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht using hγ t ht⟩
  obtain ⟨h1, h2, h3⟩ := h.tendsto_gradient hd hΦ hp₀ hlim
  exact ⟨h1.comp hγV, h2.comp hγV, h3.comp hγV⟩

end IsProfile

end BornInfeld

end Quasilinear

end Lorentz
