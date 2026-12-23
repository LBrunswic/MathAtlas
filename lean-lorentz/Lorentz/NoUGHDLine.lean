import Lorentz.NoUGHDLine.Development

/-!
# ERS, Conjecture 4.81 with a straight, closed initial line: no unique globally hyperbolic development

Programme target T-loc-quasilinear-no-ughd-closed (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:1053`, `:1077–1088`.

> There are quasilinear wave equations of the form (4.61) for which there exists initial data such that there does not exist *any* UGHD. (`:1080`)

> there exists a quasilinear wave equation of the form (4.61) and initial data such that there exists an infinite family of GHDs the domains of which bend round back
> towards the initial data hypersurface `S` and approach it arbitrarily closely […] This would imply that there is no neighbourhood of `S` on which the solution is uniquely
> defined. (`:1082`)

In the plane `ℝ^{1+1} = ℂ`, `z = x + iy`, `x⁰ = y`:

* **`ers_conjecture_4_81_line`: the sentence of `:1080`, for `d = 1`, with `S` the closed straight line `{y = 0}`.** A GHD exists, and no GHD is a UGHD. Nothing is cited and nothing assumed.
* `lineData_no_ughd`: the same with the equation and the data written out. `g(u)(v, w) = Re (e^{-2iu} v w)`, `F(u, du) = -8 du(e^{iu}) du(i e^{iu})`; on `S`, `u = 0` and
  `du = x / (1 + x²) dy`. The equation is neither subluminal nor superluminal, for any flat Lorentzian metric.
* `line_family`: the family of GHDs `lineU δ`, `0 < δ < π/2`. For every GHD `u₁ : U₁ → ℝ` and every point `(x, 0)` of `S` with `x < -sinh (π/2)`, one of them has, at a point of `U₁` and of its own domain,
  above `S` and arbitrarily near `(x, 0)`, a value different from that of `u₁`.
* `line_not_uniquely_defined`: « there is no neighbourhood of `S` on which the solution is uniquely defined » (`:1082`): in every open `N ⊇ S` two GHDs have different values at one point.

The mechanism, a family of GHDs that bend round and come back to a straight `S`, is the authors' (`:1082`, Figure 16). What is here is an equation, data and a family that do it.

## Hypothesis checklist

| paper | here |
|---|---|
| a quasilinear wave equation (4.61) (`:808–812`) | ✓ `g`, `F` smooth in `(u, du)`; `g` Lorentz metric valued for all `(u, du)`; `F(0, 0) = 0` |
| initial data on a connected hypersurface `S` (`:814`) | ✓ `WaveData`, `S = {y = 0}`, closed and connected; smooth data on all of it, `S` spacelike |
| « there does not exist any UGHD » | ✓ no GHD, whatever its domain and its time orientation, is a UGHD (`WaveData.IsUniqueGHD`, `:1053`); and there is a GHD |

## SCOPE (disclosed)

* `d = 1` only. For every `d ≥ 1`, with `S` the hyperplane `{x⁰ = 0}`, see `Lorentz.NoUGHDFlat`, the product of this example with a Euclidean space.
* `F ≠ 0`, a quadratic form in `du` with coefficients that depend on `u`. (4.61) allows it; an example with `F = 0` and a closed `S` is not here.
* The points `±i` are on the frontier of every `lineDom`, and `du` is unbounded near them: the domains bend round a singular point of the solution. The data are smooth and bounded on all of `S`.
* The family comes back near `(x, 0)` for `x < -sinh (π/2)` only: that is what is proved, and in these domains it does not come back near the points with `-sinh (π/2) < x < 0`.
* That the sharpness remark of `:1082` concerns Proposition 4.63 is the paper's sentence; what is proved is `line_not_uniquely_defined`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

/-- **The family of GHDs that come back to `S`.** For every `δ` in `]0, π/2[`, `lineU δ` on `lineDom` is a GHD of the data on the line. For every GHD `u₁` of the
data, every `x < -sinh (π/2)` and every neighbourhood `N` of the point `(x, 0)` of `S`, one of the family has at a point of `N` above `S`, in both domains, a value different from that of `u₁`. -/
theorem line_family :
    (∀ (δ : ℝ) (h0 : 0 < δ) (h1 : δ < Real.pi / 2), lineData.IsGHD lineF (lineDom h0 h1) (lineU δ)) ∧
      ∀ (U₁ : Opens ℂ) (u₁ : ℂ → ℝ), lineData.IsGHD lineF U₁ u₁ → ∀ x < -Real.sinh (Real.pi / 2), ∀ N ∈ 𝓝 (x : ℂ),
        ∃ (δ : ℝ) (h0 : 0 < δ) (h1 : δ < Real.pi / 2), ∃ z ∈ N, 0 < z.im ∧ z ∈ U₁ ⊓ lineDom h0 h1 ∧ u₁ z ≠ lineU δ z := by
  refine ⟨fun δ h0 h1 ↦ lineData_isGHD h0 h1, fun U₁ u₁ h x hx N hN ↦ ?_⟩
  have hs : Real.pi / 2 < Real.arsinh (-x) := by
    rw [← Real.sinh_lt_sinh, Real.sinh_arsinh]; linarith
  have e : -Real.sinh (Real.arsinh (-x)) = x := by rw [Real.sinh_arsinh, neg_neg]
  obtain ⟨δ, h0, h1, -, z, hz, him, hzU, h2, h3⟩ := lineData_exists_ne h hs (N := N) (by rwa [e])
  exact ⟨δ, h0, h1, z, hz, him, hzU, (h2.trans h3).ne⟩

/-- No GHD of the data on the line is a UGHD. -/
theorem lineData_not_isUniqueGHD (U : Opens ℂ) (u : ℂ → ℝ) : ¬ lineData.IsUniqueGHD lineF U u := fun h ↦ by
  obtain ⟨δ, h0, h1, z, -, -, hz, hne⟩ := line_family.2 U u h.1 (-Real.sinh (Real.pi / 2) - 1) (by linarith) univ univ_mem
  exact hne (h.2 _ _ (lineData_isGHD h0 h1) hz)

theorem lineData_exists_isGHD : ∃ U u, lineData.IsGHD lineF U u :=
  ⟨_, _, lineData_isGHD (δ := 1) one_pos (by linarith [Real.pi_gt_three])⟩

/-- **« There is no neighbourhood of `S` on which the solution is uniquely defined »** (`ghd_02_19.tex:1082`): in every open `N ⊇ S` two GHDs of the data have different values at
one point. -/
theorem line_not_uniquely_defined {N : Opens ℂ} (hN : lineData.surface ⊆ N) :
    ∃ (U₁ U₂ : Opens ℂ) (u₁ u₂ : ℂ → ℝ), lineData.IsGHD lineF U₁ u₁ ∧ lineData.IsGHD lineF U₂ u₂ ∧ ∃ z ∈ N, z ∈ U₁ ⊓ U₂ ∧ u₁ z ≠ u₂ z := by
  obtain ⟨U, u, h⟩ := lineData_exists_isGHD
  obtain ⟨δ, h0, h1, z, hz, -, hzU, hne⟩ := line_family.2 U u h (-Real.sinh (Real.pi / 2) - 1) (by linarith) N (N.isOpen.mem_nhds (hN ⟨_, rfl⟩))
  exact ⟨_, _, _, _, h, lineData_isGHD h0 h1, z, hz, hzU, hne⟩

/-- **The example written out.** The equation: `g(u)(v, w) = Re (e^{-2iu} v w)`, `F(u, du) = -8 du(e^{iu}) du(i e^{iu})`. The data: on `S = {y = 0}`, parametrised by `x`, `u = 0` and
`du = x / (1 + x²) dy`. The equation is neither subluminal nor superluminal, for any flat Lorentzian metric.
There is a GHD, and no GHD is a UGHD. -/
theorem lineData_no_ughd :
    (∀ (a : ℝ) (p : ℂ →L[ℝ] ℝ) (v w : ℂ), lineG a p v w = (Complex.exp (-(2 * a * Complex.I)) * v * w).re) ∧
      (∀ (a : ℝ) (p : ℂ →L[ℝ] ℝ), lineF a p = -8 * (p (Complex.exp (a * Complex.I)) * p (Complex.exp (a * Complex.I) * Complex.I))) ∧
      (∀ x : ℝ, lineData.emb x = x ∧ lineData.val x = 0 ∧ ∀ v : ℂ, lineData.form x v = x / (1 + x ^ 2) * v.im) ∧
      (∀ m : ℂ →L[ℝ] ℂ →L[ℝ] ℝ, IsLorentzForm m →
        (∃ a p v, v ≠ 0 ∧ lineG a p v v ≤ 0 ∧ 0 < m v v) ∧ ∃ a p v, v ≠ 0 ∧ m v v ≤ 0 ∧ 0 < lineG a p v v) ∧
      (∃ U u, lineData.IsGHD lineF U u) ∧ ¬ ∃ U u, lineData.IsUniqueGHD lineF U u :=
  ⟨lineG_apply, fun _ _ ↦ rfl, fun _ ↦ ⟨rfl, rfl, fun _ ↦ rfl⟩, fun _ hm ↦ ⟨lineG_not_subluminal hm, lineG_not_superluminal hm⟩,
    lineData_exists_isGHD, fun ⟨U, u, h⟩ ↦ lineData_not_isUniqueGHD U u h⟩

/-- **ERS, Conjecture 4.81** (`ghd_02_19.tex:1080`) **on `ℝ^{1+1}`, with initial data on the closed straight line `{y = 0}`**: there are a quasilinear wave equation
`g^{μν}(u, du) ∂_μ ∂_ν u = F(u, du)`, `g` smooth and Lorentz metric valued, `F` smooth, `F(0, 0) = 0`, and initial data for it on `S = {y = 0}`, that have a globally hyperbolic development and no
unique globally hyperbolic development. -/
theorem ers_conjecture_4_81_line :
    ∃ (g : ℝ → (ℂ →L[ℝ] ℝ) → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (F : ℝ → (ℂ →L[ℝ] ℝ) → ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × (ℂ →L[ℝ] ℝ) ↦ g p.1 p.2) ∧ (∀ a p, IsLorentzForm (g a p)) ∧
      ContDiff ℝ ∞ (fun p : ℝ × (ℂ →L[ℝ] ℝ) ↦ F p.1 p.2) ∧ F 0 0 = 0 ∧
      ∃ D : WaveData g ℝ ℝ, D.surface = {z : ℂ | z.im = 0} ∧ IsClosed D.surface ∧ IsConnected D.surface ∧
        (∃ U u, D.IsGHD F U u) ∧ ¬ ∃ U u, D.IsUniqueGHD F U u :=
  ⟨lineG, lineF, contDiff_lineG, lineG_isLorentzForm, contDiff_lineF, lineF_zero 0, lineData, lineData_surface, lineData_surface_isClosed,
    isConnected_range lineData.isEmbedding.continuous, lineData_exists_isGHD, fun ⟨U, u, h⟩ ↦ lineData_not_isUniqueGHD U u h⟩

end Quasilinear

end Lorentz
