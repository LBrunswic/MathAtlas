import Lorentz.NoUGHDFlat.Development

/-!
# ERS, Conjecture 4.81 in every dimension with a flat initial hypersurface

Programme target T-loc-quasilinear-no-ughd-flat (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:1053`, `:1077–1088`.

> There are quasilinear wave equations of the form (4.61) for which there exists initial data such that there does not exist *any* UGHD. (`:1080`)

> there exists a quasilinear wave equation of the form (4.61) and initial data such that there exists an infinite family of GHDs the domains of which bend round back
> towards the initial data hypersurface `S` and approach it arbitrarily closely […] This would imply that there is no neighbourhood of `S` on which the solution is uniquely
> defined. (`:1082`)

* **`ers_conjecture_4_81_flat`: the sentence of `:1080` on `ℝ^{d+1}` for every `d ≥ 1`, with `S` the hyperplane `{x⁰ = 0}`.** A GHD exists, and no GHD is a UGHD. Nothing is cited and nothing
  assumed.
* `flatLine_no_ughd`: the same on `ℝ^{n+2}` with the equation and the data in coordinates. It is the product of the equation of `Lorentz.NoUGHDLine` with the Euclidean metric
  `∑_{i ≥ 2} (dx^i)²`, the solution not depending on `x², …, x^{n+1}`:
  `g(u) = cos 2u ((dx¹)² - (dx⁰)²) + 2 sin 2u dx⁰ dx¹ + ∑_{i ≥ 2} (dx^i)²`, `F(u, du) = -8 (cos u ∂₁u + sin u ∂₀u) (cos u ∂₀u - sin u ∂₁u)`; on `S`, `u = 0` and
  `du = x¹ / (1 + (x¹)²) dx⁰`.
* `flatLine_family`: the family of GHDs `flatLineU δ`, `0 < δ < π/2`, and where it comes back to `S`. `flatLine_not_uniquely_defined`: in every open `N ⊇ S` two GHDs have different values at
  one point. They are stated on `V ≃ ℂ × X`, `X` any inner product space of finite dimension, also 0.
* The general lemma: the product of a globally hyperbolic Lorentzian manifold with a Euclidean space is globally hyperbolic, with Cauchy surface `S × F`, the product metric being C²
  (`TimeOrientation.IsProductWith.globallyHyperbolic`, `Lorentz.NoUGHDFlat.Product`).

The mechanism, a family of GHDs that bend round and come back to a straight `S`, is the authors' (`:1082`, Figure 16). What is here is an equation, data and a family that do it.

## Hypothesis checklist

| paper | here |
|---|---|
| a quasilinear wave equation (4.61) (`:808–812`) | ✓ `g`, `F` smooth in `(u, du)`; `g` Lorentz metric valued for all `(u, du)`; `F(0, 0) = 0` |
| initial data on a connected hypersurface `S` (`:814`) | ✓ `WaveData`, `S = {x⁰ = 0}`, closed and connected; smooth data on all of it, `S` spacelike |
| a hyperbolic solution has a connected domain (`:100`, `:115`) | ⚠ not asked in `IsGHD`; `:812` does not ask it either. It makes no difference: the domains of the family, the only competitors used, are connected (`flatLineDom_isConnected`) |
| « there does not exist any UGHD » | ✓ no GHD, whatever its domain and its time orientation, is a UGHD (`WaveData.IsUniqueGHD`, `:1053`); and there is a GHD |

## SCOPE (disclosed)

* `F ≠ 0`, a quadratic form in `du` with coefficients that depend on `u`, as for `d = 1`. (4.61) allows it; an example with `F = 0` and a closed `S` is not here.
* The data and the solutions do not depend on `x², …, x^d`, and are not of compact support.
* `{±i} × X` is on the frontier of every domain, and `du` is unbounded near it. The data are smooth and bounded on all of `S`.
* The family comes back near `(x, w)` for `x < -sinh (π/2)` only: that is what is proved.
* That the sharpness remark of `:1082` concerns Proposition 4.63 is the paper's sentence; what is proved is `flatLine_not_uniquely_defined`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u v w

section General

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {X : Type v} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  (L : V ≃L[ℝ] ℂ × X) {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] (θ : K ≃L[ℝ] ℝ × X)

/-- **The family of GHDs that come back to `S`.** For every `δ` in `]0, π/2[`, `flatLineU δ` on `lineDom × X` is a GHD of the data on `S = {Im z = 0}`. For every GHD `u₁` of the
data, every `x < -sinh (π/2)`, every `w` in `X` and every neighbourhood `N` of the point `(x, w)` of `S`, one of the family has at a point of `N` above `S`, in both domains, a value different from
that of `u₁`. -/
theorem flatLine_family :
    (∀ (δ : ℝ) (h0 : 0 < δ) (h1 : δ < Real.pi / 2), (flatLineData L θ).IsGHD (flatLineF L) (flatLineDom L h0 h1) (flatLineU L δ)) ∧
      ∀ (U₁ : Opens V) (u₁ : V → ℝ), (flatLineData L θ).IsGHD (flatLineF L) U₁ u₁ → ∀ x < -Real.sinh (Real.pi / 2), ∀ w : X, ∀ N ∈ 𝓝 (L.symm ((x : ℂ), w)),
        ∃ (δ : ℝ) (h0 : 0 < δ) (h1 : δ < Real.pi / 2), ∃ z ∈ N, 0 < (L z).1.im ∧ z ∈ U₁ ⊓ flatLineDom L h0 h1 ∧ u₁ z ≠ flatLineU L δ z := by
  refine ⟨fun δ h0 h1 ↦ flatLineData_isGHD L θ h0 h1, fun U₁ u₁ h x hx w N hN ↦ ?_⟩
  have hs : Real.pi / 2 < Real.arsinh (-x) := by
    rw [← Real.sinh_lt_sinh, Real.sinh_arsinh]; linarith
  have e : -Real.sinh (Real.arsinh (-x)) = x := by rw [Real.sinh_arsinh, neg_neg]
  obtain ⟨δ, h0, h1, -, z, hz, him, hzU, h2, h3⟩ := flatLineData_exists_ne L θ h hs w (N := N) (by rwa [e])
  exact ⟨δ, h0, h1, z, hz, him, hzU, (h2.trans h3).ne⟩

theorem flatLineData_exists_isGHD : ∃ U u, (flatLineData L θ).IsGHD (flatLineF L) U u :=
  ⟨_, _, flatLineData_isGHD L θ (δ := 1) one_pos (by linarith [Real.pi_gt_three])⟩

/-- No GHD of the data on `{Im z = 0}` is a UGHD. -/
theorem flatLineData_not_isUniqueGHD (U : Opens V) (u : V → ℝ) : ¬ (flatLineData L θ).IsUniqueGHD (flatLineF L) U u := fun h ↦ by
  obtain ⟨δ, h0, h1, z, -, -, hz, hne⟩ := (flatLine_family L θ).2 U u h.1 (-Real.sinh (Real.pi / 2) - 1) (by linarith) 0 univ univ_mem
  exact hne (h.2 _ _ (flatLineData_isGHD L θ h0 h1) hz)

/-- **« There is no neighbourhood of `S` on which the solution is uniquely defined »** (`ghd_02_19.tex:1082`): in every open `N ⊇ S` two GHDs of the data have different values at
one point. -/
theorem flatLine_not_uniquely_defined {N : Opens V} (hN : (flatLineData L θ).surface ⊆ N) :
    ∃ (U₁ U₂ : Opens V) (u₁ u₂ : V → ℝ), (flatLineData L θ).IsGHD (flatLineF L) U₁ u₁ ∧ (flatLineData L θ).IsGHD (flatLineF L) U₂ u₂ ∧
      ∃ z ∈ N, z ∈ U₁ ⊓ U₂ ∧ u₁ z ≠ u₂ z := by
  obtain ⟨U, u, h⟩ := flatLineData_exists_isGHD L θ
  obtain ⟨δ, h0, h1, z, hz, -, hzU, hne⟩ := (flatLine_family L θ).2 U u h (-Real.sinh (Real.pi / 2) - 1) (by linarith) 0 N
    (N.isOpen.mem_nhds (hN (by rw [flatLineData_surface, mem_setOf_eq, coilP_symm]; exact Complex.ofReal_im _)))
  exact ⟨_, _, _, _, h, flatLineData_isGHD L θ h0 h1, z, hz, hzU, hne⟩

end General

/-! ### `ℝ^{n+2}` -/

/-- `x ↦ (x¹ + i x⁰, (x², …, x^{n+1}))`. -/
def flatSplit (n : ℕ) : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] ℂ × EuclideanSpace ℝ (Fin n) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun x ↦ (⟨x 1, x 0⟩, WithLp.toLp 2 fun i ↦ x i.succ.succ)
    map_add' := fun x y ↦ by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
      ext i; simp
    map_smul' := fun c x ↦ by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
      ext i; simp
    invFun := fun q ↦ WithLp.toLp 2 (Fin.cons q.1.im (Fin.cons q.1.re fun i ↦ q.2 i))
    left_inv := fun x ↦ by
      ext i
      refine Fin.cases rfl (fun i ↦ Fin.cases rfl (fun i ↦ rfl) i) i
    right_inv := fun q ↦ rfl }

theorem coilP_flatSplit {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 2))) : coilP (flatSplit n) x = ⟨x 1, x 0⟩ := rfl

theorem coilY_flatSplit {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin n) : coilY (flatSplit n) x i = x i.succ.succ := rfl

/-- `y ↦ (y¹, (y², …, y^{n+1}))`. -/
def flatParam (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun y ↦ (y 0, WithLp.toLp 2 fun i ↦ y i.succ)
    map_add' := fun x y ↦ rfl
    map_smul' := fun c x ↦ rfl
    invFun := fun q ↦ WithLp.toLp 2 (Fin.cons q.1 fun i ↦ q.2 i)
    left_inv := fun x ↦ by
      ext i
      refine Fin.cases rfl (fun i ↦ rfl) i
    right_inv := fun q ↦ rfl }

/-- A vector of the plane `(x¹, x⁰)` in the canonical basis. -/
theorem flatSplit_symm_plane {n : ℕ} (z : ℂ) : (flatSplit n).symm (z, 0) = z.re • EuclideanSpace.single 1 (1 : ℝ) + z.im • EuclideanSpace.single 0 (1 : ℝ) := by
  refine coil_ext (flatSplit n) ?_ ?_
  · rw [coilP_symm, coilP_flatSplit]
    apply Complex.ext <;> simp
  · rw [coilY_symm]
    ext i
    rw [coilY_flatSplit]
    simp [Fin.ext_iff]

/-- **The example written out on `ℝ^{n+2}`**, `x = (x⁰, …, x^{n+1})`, `p_μ = p(e_μ)`.
The equation: `g(u) = cos 2u ((dx¹)² - (dx⁰)²) + 2 sin 2u dx⁰ dx¹ + ∑_{i ≥ 2} (dx^i)²`, `F(u, p) = -8 (cos u p₁ + sin u p₀) (cos u p₀ - sin u p₁)`. The data: `S = {x⁰ = 0}`, parametrised by
`y ↦ (0, y)`; `u = 0` and `du = x¹ / (1 + (x¹)²) dx⁰` on it. The equation is neither subluminal nor superluminal, for any flat Lorentzian metric. There is a GHD, and no GHD is a UGHD. -/
theorem flatLine_no_ughd (n : ℕ) :
    (∀ (a : ℝ) (p : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ) (v w : EuclideanSpace ℝ (Fin (n + 2))), flatLineG (flatSplit n) a p v w =
        Real.cos (2 * a) * (v 1 * w 1 - v 0 * w 0) + Real.sin (2 * a) * (v 0 * w 1 + v 1 * w 0) + ∑ i : Fin n, v i.succ.succ * w i.succ.succ) ∧
      (∀ (a : ℝ) (p : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ), flatLineF (flatSplit n) a p =
        -8 * ((Real.cos a * p (EuclideanSpace.single 1 1) + Real.sin a * p (EuclideanSpace.single 0 1)) *
          (Real.cos a * p (EuclideanSpace.single 0 1) - Real.sin a * p (EuclideanSpace.single 1 1)))) ∧
      (∀ y : EuclideanSpace ℝ (Fin (n + 1)), (flatLineData (flatSplit n) (flatParam n)).emb y 0 = 0 ∧
        (∀ i, (flatLineData (flatSplit n) (flatParam n)).emb y (Fin.succ i) = y i) ∧ (flatLineData (flatSplit n) (flatParam n)).val y = 0 ∧
          ∀ v : EuclideanSpace ℝ (Fin (n + 2)), (flatLineData (flatSplit n) (flatParam n)).form y v = y 0 / (1 + y 0 ^ 2) * v 0) ∧
      (∀ m : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ, IsLorentzForm m →
        (∃ a p v, v ≠ 0 ∧ flatLineG (flatSplit n) a p v v ≤ 0 ∧ 0 < m v v) ∧ ∃ a p v, v ≠ 0 ∧ m v v ≤ 0 ∧ 0 < flatLineG (flatSplit n) a p v v) ∧
      (∃ U u, (flatLineData (flatSplit n) (flatParam n)).IsGHD (flatLineF (flatSplit n)) U u) ∧
        ¬ ∃ U u, (flatLineData (flatSplit n) (flatParam n)).IsUniqueGHD (flatLineF (flatSplit n)) U u := by
  have hexp : ∀ a : ℝ, Complex.exp (a * Complex.I) = ⟨Real.cos a, Real.sin a⟩ := fun a ↦ by
    apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  refine ⟨fun a p v w ↦ ?_, fun a p ↦ ?_, fun y ↦ ⟨rfl, fun i ↦ ?_, rfl, fun v ↦ rfl⟩,
    fun _ hm ↦ ⟨flatLineG_not_subluminal _ hm, flatLineG_not_superluminal _ hm⟩, flatLineData_exists_isGHD _ _,
    fun ⟨U, u, h⟩ ↦ flatLineData_not_isUniqueGHD _ _ U u h⟩
  · have e : Complex.exp (-(2 * a * Complex.I)) = ⟨Real.cos (2 * a), -Real.sin (2 * a)⟩ := by
      rw [show -(2 * (a : ℂ) * Complex.I) = ((-(2 * a) : ℝ) : ℂ) * Complex.I by push_cast; ring, hexp, Real.cos_neg, Real.sin_neg]
    rw [flatLineG_apply, lineG_apply, e, coilP_flatSplit, coilP_flatSplit]
    have e2 : inner ℝ (coilY (flatSplit n) v) (coilY (flatSplit n) w) = ∑ i : Fin n, v i.succ.succ * w i.succ.succ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [coilY_flatSplit, coilY_flatSplit]; simp [mul_comm]
    rw [e2]
    simp only [Complex.mul_re, Complex.mul_im]
    ring
  · rw [flatLineF_apply, flatSplit_symm_plane, flatSplit_symm_plane, hexp]
    simp only [map_add, map_smul, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  · exact Fin.cases rfl (fun i ↦ rfl) i

/-- **ERS, Conjecture 4.81** (`ghd_02_19.tex:1080`) **on `ℝ^{d+1}` for every `d ≥ 1`, with initial data on the hyperplane `{x⁰ = 0}`**: there are a quasilinear wave equation
`g^{μν}(u, du) ∂_μ ∂_ν u = F(u, du)`, `g` smooth and Lorentz metric valued, `F` smooth, `F(0, 0) = 0`, and initial data for it on `S = {x⁰ = 0}`, that have a globally hyperbolic development and no
unique globally hyperbolic development; and in every open set that contains `S` two globally hyperbolic developments have different values at one point. -/
theorem ers_conjecture_4_81_flat (d : ℕ) (hd : 1 ≤ d) :
    ∃ (g : ℝ → (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)
      (F : ℝ → (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) → ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) ↦ g p.1 p.2) ∧ (∀ a p, IsLorentzForm (g a p)) ∧
      ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) ↦ F p.1 p.2) ∧ F 0 0 = 0 ∧
      ∃ D : WaveData g (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)),
        D.surface = {x | x 0 = 0} ∧ IsClosed D.surface ∧ IsConnected D.surface ∧ (∃ U u, D.IsGHD F U u) ∧ (¬ ∃ U u, D.IsUniqueGHD F U u) ∧
          ∀ N : Opens (EuclideanSpace ℝ (Fin (d + 1))), D.surface ⊆ N → ∃ U₁ U₂ u₁ u₂, D.IsGHD F U₁ u₁ ∧ D.IsGHD F U₂ u₂ ∧ ∃ x ∈ N, x ∈ U₁ ⊓ U₂ ∧ u₁ x ≠ u₂ x := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact ⟨flatLineG (flatSplit n), flatLineF (flatSplit n), contDiff_flatLineG _, flatLineG_isLorentzForm _, contDiff_flatLineF _, flatLineF_zero _ 0,
    flatLineData (flatSplit n) (flatParam n), flatLineData_surface _ _, flatLineData_surface_isClosed _ _,
    isConnected_range (flatLineData (flatSplit n) (flatParam n)).isEmbedding.continuous, flatLineData_exists_isGHD _ _,
    fun ⟨U, u, h⟩ ↦ flatLineData_not_isUniqueGHD _ _ U u h, fun _ hN ↦ flatLine_not_uniquely_defined _ _ hN⟩

end Quasilinear

end Lorentz
