import Lorentz.QuasilinearCones.Energy
import Lorentz.SmoothCauchyTime.Theorem
import Lorentz.MetricCone.Lipschitz
import Lorentz.Dominating.LinearWave

/-!
# The light cones of `G(x, u, du)` dominate `∑ G^{αβ}(x, u, du) ∂_α ∂_β u = F(x, u, du)`

Target `T-lor-metric-own-causality` (`programme/roadmap.toml`, DEC-387). **No label is marked**: no label of `ETT.tex`. Lecture notes: `lectures/ett/18-two-causalities.tex`,
Theorem `thm:metric-waves`.

> Let $M$ be an open set of $\R^{1+n}$ and $m\geq1$. Let $G$ be a map of class $C^1$ from an open set $Z$ of $\R^m$ to the symmetric matrices
> $(G^{\alpha\beta})_{0\leq\alpha,\beta\leq n}$ of Lorentzian signature, and $F:M\times Z\times\mathscr L(\R^{1+n},\R^m)\to\R^m$ a map of class $C^1$ […]. For an open set $U$ of
> $M$, let $\mathrm{Sol}(U)$ be the set of the maps $u:U\to Z$ of class $C^2$ such that $\sum_{\alpha,\beta}G^{\alpha\beta}(u)\,\partial_\alpha\partial_\beta u=F(x,u,du)$. Let
> $u\in\mathrm{Sol}(M)$, and let $g$ be the metric on $M$ whose inverse matrix at $x$ is $G(u(x))$. Assume that $g$ has a time orientation. Then the causality of $g$ dominates the
> equation at $u$.

* `jet f x = (f(x), df(x))`; `equation O G F k`: the equation on the open set `O` of `V`, for the maps of class `C^k` with values in `Z`, `G` and `F` being functions of `(x, u, du)`;
  `solvesAt_iff_sum`: in the coordinates of any basis. `equationOn O D G F k`: the same, for the maps with `(x, u(x), du(x)) ∈ D`.
* `eventuallyEq_of_lt`: the local step, for two solutions.
* `uniqueAcross`: the solution `u` is unique across the hypersurfaces of the cones of `g = G(x, u, du)⁻¹`.
* **`dominates`**: the causality of the light cones of `g` dominates the equation at `u`; `dominates_causality`: the variant with `≤` by piecewise `C¹` curves, for `g` of class `C²`.
* **`eventuallyEq_of_mem_domain`**: a solution `v` on `O` which is `u` near a closed `S` is `u` near each point of `D⁺(S) ∪ D⁻(S)`, for the light cones of `u`.
* `IsLorentzTensor`: « a symmetric matrix `G^{αβ}` of Lorentzian signature »; `unknownMetric`: the metric whose inverse is `G(x, u, du)`.
* **`dominates_of_contDiffOn`** [`thm:metric-waves`]: `G` and `F` of class `C¹` on an open set `D` of states, `G` with values in the Lorentzian tensors on `D`.

## Hypothesis checklist

| the text | here |
|---|---|
| `M` open in `ℝ^{1+n}` | ✓ `O` open in a real normed space `V` of finite dimension |
| `G : Z → {symmetric, Lorentzian}` of class `C¹`, `Z` open | ⚠ weakened: `G` is a function of `(x, u, du)`, `C¹` on an open set `D` of states (`dominates_of_contDiffOn`); in `dominates`, `G` is Lipschitz in `(u, du)` near the jet of `u`, and `x ↦ G(x, u, du)` is `C¹` |
| `F` of class `C¹` | ⚠ weakened in `dominates`: Lipschitz in `(u, du)` near the jet of `u`, locally uniformly in `x`; nothing is asked of its dependence on `x` |
| `u`, `v` of class `C²` | ✓ `C^k`, `k ≥ 2`. That `G` depends on `du` asks for no more: for `u` of class `C²`, `G(x, u, du)` is of class `C¹` |
| `g` has a time orientation | ✓ carried, as the datum `τ` |
| the other solution `v` | nothing is asked: `G(x, v, dv)` may be degenerate, or of another signature |

## SCOPE (disclosed)

* `O` is an open set of a vector space, and not a manifold: `∂_α ∂_β u` needs coordinates.
* Where a map `f : O → Z` is differentiated, it is its extension by `0` to `V` which is; this changes nothing at the points of `O`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module WaveUniqueness
open scoped Manifold ContDiff
open Causal (Equation localEquation mem_localEquation_iff localEquation_isSolution_iff zeroExt zeroExt_of_mem zeroExt_restrict_eventuallyEq UniqueAcross IncAt dAt)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.WaveSystem

universe u v w

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {Z : Type v} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-! ### The equation -/

/-- **The jet** `(f(x), df(x))`. -/
def jet (f : V → Z) (x : V) : Z × (V →L[ℝ] Z) := (f x, fderiv ℝ f x)

theorem jet_congr {f g : V → Z} {x : V} (h : f =ᶠ[𝓝 x] g) : jet f x = jet g x := by rw [jet, jet, h.fderiv_eq, h.self_of_nhds]

/-- **`H(x, j)` is Lipschitz in `j` near `j₀`, uniformly in `x` near `x₀`.** Nothing is asked of the dependence on `x`. -/
def LipschitzNear {J W : Type*} [PseudoEMetricSpace J] [PseudoEMetricSpace W] (H : V → J → W) (x₀ : V) (j₀ : J) : Prop :=
  ∃ K, ∃ N ∈ 𝓝 j₀, ∀ᶠ x in 𝓝 x₀, LipschitzOnWith K (H x) N

/-- A map of class `C¹` is so. -/
theorem lipschitzNear_of_contDiffAt {J W : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup W] [NormedSpace ℝ W] {H : V → J → W} {x₀ : V}
    {j₀ : J} (h : ContDiffAt ℝ 1 (fun q : V × J ↦ H q.1 q.2) (x₀, j₀)) : LipschitzNear H x₀ j₀ := by
  obtain ⟨K, t, ht, hK⟩ := h.exists_lipschitzOnWith
  obtain ⟨Q, hQ, N, hN, hQN⟩ := mem_nhds_prod_iff.1 ht
  refine ⟨K, N, hN, ?_⟩
  filter_upwards [hQ] with x hx
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  simpa [Prod.dist_eq] using hK.dist_le_mul (x, a) (hQN ⟨hx, ha⟩) (x, b) (hQN ⟨hx, hb⟩)

variable [FiniteDimensional ℝ V]

section Equation

variable (G : V → Z × (V →L[ℝ] Z) → (V →L[ℝ] ℝ) →L[ℝ] V) (F : V → Z × (V →L[ℝ] Z) → Z) (k : ℕ∞ω)

/-- **`∑ G^{αβ}(x, f, df) ∂_α ∂_β f = F(x, f, df)` at `x`**, and `f` is of class `C^k` at `x`. -/
def SolvesAt (f : V → Z) (x : V) : Prop :=
  ContDiffAt ℝ k f x ∧ contract (G x (jet f x)) (fderiv ℝ (fderiv ℝ f) x) = F x (jet f x)

variable {G F k} in
theorem SolvesAt.congr {f g : V → Z} {x : V} (h : f =ᶠ[𝓝 x] g) (hf : SolvesAt G F k f x) : SolvesAt G F k g x :=
  ⟨hf.1.congr_of_eventuallyEq h.symm, by rw [← jet_congr h, ← h.fderiv.fderiv_eq]; exact hf.2⟩

/-- **In the coordinates of a basis `b`**: `∑ G^{αβ}(x, f, df) ∂_α (∂_β f) = F(x, f, df)`, with `G^{αβ} = b^α(G b^β)`. -/
theorem solvesAt_iff_sum {ι : Type*} [Fintype ι] (b : Basis ι ℝ V) (hk : 2 ≤ k) {f : V → Z} {x : V} : SolvesAt G F k f x ↔
    ContDiffAt ℝ k f x ∧ ∑ α, ∑ β, dualForm b α (G x (jet f x) (dualForm b β)) • fderiv ℝ (fun y ↦ fderiv ℝ f y (b β)) x (b α) = F x (jet f x) := by
  refine and_congr_right fun hf ↦ ?_
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := (((hf.of_le hk).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have h1 : ∀ α β, fderiv ℝ (fun y ↦ fderiv ℝ f y (b β)) x (b α) = fderiv ℝ (fderiv ℝ f) x (b α) (b β) := fun α β ↦ by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  simp only [h1, contract_eq_sum b]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Near a point of `O`, in `O` or in `V`. -/
theorem eventually_opens_iff {O : Opens V} {P : V → Prop} {x : O} : (∀ᶠ y in 𝓝 (x : V), P y) ↔ ∀ᶠ y : O in 𝓝 x, P y := by
  rw [← map_nhds_subtype_coe_eq_nhds x.2 (O.isOpen.mem_nhds x.2), eventually_map]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedSpace ℝ Z] in
/-- A map on `O`, extended by `0`. -/
theorem zeroExt_congr_opens {O : Opens V} {f g : O → Z} {x : O} (h : f =ᶠ[𝓝 x] g) : zeroExt O f =ᶠ[𝓝 (x : V)] zeroExt O g := by
  refine eventually_opens_iff.2 (h.mono fun y hy ↦ ?_)
  rw [zeroExt_of_mem y.2, zeroExt_of_mem y.2]
  exact hy

/-- **The equation** `∑ G^{αβ}(x, u, du) ∂_α ∂_β u = F(x, u, du)` on the open set `O` of `V`, the same operator for all the components of `u`. On an open `U ⊆ O`, the solutions are
the maps `U → Z` of class `C^k` which satisfy it at each point; `k = 2` in the text. -/
def equation (O : Opens V) : Equation O Z :=
  localEquation (fun f x ↦ SolvesAt G F k (zeroExt O f) x) fun _ _ _ h hf ↦ hf.congr (zeroExt_congr_opens h)

/-- **The same, for the maps with `(x, u(x), du(x)) ∈ D`**: for instance with values in an open set of `Z`. -/
def equationOn (O : Opens V) (D : Set (V × (Z × (V →L[ℝ] Z)))) : Equation O Z :=
  localEquation (fun f x ↦ SolvesAt G F k (zeroExt O f) x ∧ ((x : V), jet (zeroExt O f) x) ∈ D)
    fun _ _ _ h hf ↦ ⟨hf.1.congr (zeroExt_congr_opens h), jet_congr (zeroExt_congr_opens h) ▸ hf.2⟩

variable {G F k} {O : Opens V}

theorem isSolution_iff {f : O → Z} : (equation G F k O).IsSolution f ↔ ∀ x : O, SolvesAt G F k (zeroExt O f) x := localEquation_isSolution_iff

theorem isSolutionOn_iff {D : Set (V × (Z × (V →L[ℝ] Z)))} {f : O → Z} : (equationOn G F k O D).IsSolution f ↔
    (equation G F k O).IsSolution f ∧ ∀ x : O, ((x : V), jet (zeroExt O f) x) ∈ D := by
  rw [isSolution_iff]
  exact localEquation_isSolution_iff.trans forall_and

theorem equationOn_sol_subset {D : Set (V × (Z × (V →L[ℝ] Z)))} (U : Opens O) : (equationOn G F k O D).Sol U ⊆ (equation G F k O).Sol U :=
  fun _ hv p hp ↦ (hv p hp).1

/-- The restriction to `O` of a map of `V`. -/
theorem isSolution_restrict_iff {f : V → Z} : (equation G F k O).IsSolution (fun x : O ↦ f x) ↔ ∀ x ∈ O, SolvesAt G F k f x := by
  rw [isSolution_iff]
  exact ⟨fun h x hx ↦ (h ⟨x, hx⟩).congr (zeroExt_restrict_eventuallyEq f hx), fun h x ↦ (h x x.2).congr (zeroExt_restrict_eventuallyEq f x.2).symm⟩

omit [FiniteDimensional ℝ V] in
theorem jet_restrict {f : V → Z} (x : O) : jet (zeroExt O fun x : O ↦ f x) x = jet f x := jet_congr (zeroExt_restrict_eventuallyEq f x.2)

end Equation

/-! ### Lorentzian tensors -/

/-- **`G` is a symmetric contravariant tensor of Lorentzian signature**: as `Lorentz.IsLorentzForm`, for the form `(q, q') ↦ q(G q')` on the dual. -/
structure IsLorentzTensor (G₀ : (V →L[ℝ] ℝ) →L[ℝ] V) : Prop where
  symm : ∀ q q' : V →L[ℝ] ℝ, q (G₀ q') = q' (G₀ q)
  signature : ∃ σ : V →L[ℝ] ℝ, σ (G₀ σ) < 0 ∧ ∀ q : V →L[ℝ] ℝ, q (G₀ σ) = 0 → q ≠ 0 → 0 < q (G₀ q)

theorem IsLorentzTensor.isInvertible {G₀ : (V →L[ℝ] ℝ) →L[ℝ] V} (h : IsLorentzTensor G₀) : G₀.IsInvertible := by
  obtain ⟨σ, -, hσ⟩ := h.signature
  have hinj : Function.Injective G₀ := (injective_iff_map_eq_zero G₀).2 fun q hq ↦ by
    by_contra h0
    have h1 := hσ q (by rw [h.symm, hq, map_zero]) h0
    rw [hq, map_zero] at h1
    exact lt_irrefl _ h1
  have hdim : finrank ℝ (V →L[ℝ] ℝ) = finrank ℝ V :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ)).finrank_eq.symm.trans Subspace.dual_finrank_eq
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (G₀ : (V →L[ℝ] ℝ) →ₗ[ℝ] V) hinj hdim).toContinuousLinearEquiv, by ext; rfl⟩

/-- The inverse of a Lorentzian tensor is a Lorentzian form. -/
theorem IsLorentzTensor.isLorentzForm_inverse {G₀ : (V →L[ℝ] ℝ) →L[ℝ] V} (h : IsLorentzTensor G₀) : IsLorentzForm G₀.inverse := by
  have hi := h.isInvertible
  have e : ∀ v, ∃ q, G₀ q = v := hi.bijective.2
  have e1 : ∀ q, G₀.inverse (G₀ q) = q := hi.inverse_apply_self
  obtain ⟨σ, h1, h2⟩ := h.signature
  refine ⟨fun v w ↦ ?_, G₀ σ, by rw [e1]; exact h1, fun v hv hv0 ↦ ?_⟩
  · obtain ⟨q, rfl⟩ := e v
    obtain ⟨r, rfl⟩ := e w
    rw [e1, e1, h.symm]
  · obtain ⟨q, rfl⟩ := e v
    rw [e1] at hv ⊢
    exact h2 q (by rw [h.symm, hv]) fun h0 ↦ hv0 (by rw [h0, map_zero])

/-- The inverse of a Lorentzian form is a Lorentzian tensor. -/
theorem isLorentzTensor_inverse {b : V →L[ℝ] V →L[ℝ] ℝ} (h : IsLorentzForm b) : IsLorentzTensor b.inverse := by
  have e1 : ∀ r, b (b.inverse r) = r := h.isInvertible.self_apply_inverse
  obtain ⟨t, h1, h2⟩ := h.signature
  refine ⟨fun q q' ↦ ?_, b t, by rw [h.isInvertible.inverse_apply_self]; exact h1, fun q hq hq0 ↦ ?_⟩
  · calc q (b.inverse q') = b (b.inverse q) (b.inverse q') := by rw [e1]
      _ = b (b.inverse q') (b.inverse q) := h.symm _ _
      _ = q' (b.inverse q) := by rw [e1]
  · rw [h.isInvertible.inverse_apply_self] at hq
    have h3 := h2 (b.inverse q) (by rw [h.symm, e1, hq]) fun h0 ↦ hq0 (by rw [← e1 q, h0, map_zero])
    rwa [e1] at h3

/-! ### The local step -/

variable [FiniteDimensional ℝ Z] {G : V → Z × (V →L[ℝ] Z) → (V →L[ℝ] ℝ) →L[ℝ] V} {F : V → Z × (V →L[ℝ] Z) → Z} {k : ℕ∞ω}

/-- **The local step**: `u` and `v` are two solutions near `p`; the coefficients `G(x, u, du)` of the solution `u` are of class `C¹` and symmetric near `p`, of Lorentzian signature at
`p`, with `dψ` timelike at `p`. If `v = u` at the points near `p` where `ψ < ψ(p)`, then `v = u` near `p`. Nothing is asked of `G(x, v, dv)`. -/
theorem eventuallyEq_of_lt {u v : V → Z} {ψ : V → ℝ} {p : V} (hk : 2 ≤ k) (hu : ∀ᶠ x in 𝓝 p, SolvesAt G F k u x) (hv : ∀ᶠ x in 𝓝 p, SolvesAt G F k v x)
    (hG : LipschitzNear G p (jet u p)) (hF : LipschitzNear F p (jet u p)) (hGu : ContDiffAt ℝ 1 (fun x ↦ G x (jet u x)) p)
    (hsymm : ∀ᶠ x in 𝓝 p, ∀ q q' : V →L[ℝ] ℝ, q (G x (jet u x) q') = q' (G x (jet u x) q)) (hψ : ContDiffAt ℝ 1 ψ p)
    (htime : fderiv ℝ ψ p (G p (jet u p) (fderiv ℝ ψ p)) < 0)
    (hL : ∀ q : V →L[ℝ] ℝ, q (G p (jet u p) (fderiv ℝ ψ p)) = 0 → q ≠ 0 → 0 < q (G p (jet u p) q)) (h : ∀ᶠ x in 𝓝 p, ψ x < ψ p → v x = u x) :
    v =ᶠ[𝓝 p] u := by
  have cu := hu.self_of_nhds.1.of_le hk
  have cv := hv.self_of_nhds.1.of_le hk
  have hd : fderiv ℝ ψ p ≠ 0 := fun h0 ↦ by rw [h0] at htime; simp at htime
  have hjet : ∀ {f : V → Z}, ContDiffAt ℝ 2 f p → ContinuousAt (jet f) p := fun hf ↦
    hf.continuousAt.prodMk (hf.fderiv_right (m := 0) (by norm_num)).continuousAt
  -- the two jets are equal at `p`
  have hj : jet v p = jet u p := by
    by_contra hne
    have h1 : ∀ᶠ x in 𝓝 p, ψ x < ψ p → jet v x = jet u x := by
      filter_upwards [h.eventually_nhds, hψ.eventually (by simp)] with x h1 h2 hx
      refine jet_congr ?_
      filter_upwards [h1, h2.continuousAt.eventually_lt_const hx] with y h4 h5 using h4 h5
    have h2 : ∀ᶠ x in 𝓝 p, jet v x - jet u x ≠ 0 := ((hjet cv).sub (hjet cu)).eventually_ne (sub_ne_zero.2 hne)
    obtain ⟨x, h3, h4, h5⟩ := ((SymmetricHyperbolic.eventually_frequently_lt hψ hd).self_of_nhds.and_eventually (h1.and h2)).exists
    exact h5 (sub_eq_zero.2 (h4 h3))
  obtain ⟨K₁, N₁, hN₁, h₁⟩ := hG
  obtain ⟨K₂, N₂, hN₂, h₂⟩ := hF
  have mu := (hjet cu).eventually (inter_mem hN₁ hN₂)
  have mv : ∀ᶠ x in 𝓝 p, jet v x ∈ N₁ ∩ N₂ := (hjet cv).eventually (by rw [hj]; exact inter_mem hN₁ hN₂)
  have hD : ContinuousAt (fderiv ℝ (fderiv ℝ v)) p :=
    ((cv.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  set A := ‖fderiv ℝ (fderiv ℝ v) p‖ + 1
  obtain ⟨K, hK0, hK⟩ := exists_norm_contract_le V Z
  have key : (fun x ↦ v x - u x) =ᶠ[𝓝 p] 0 := by
    refine eventuallyEq_zero_of_norm_contract_le (C := K₂ + K * (K₁ * A)) hGu hsymm (cv.sub cu) hψ htime hL ?_ (h.mono fun x hx hlt ↦ sub_eq_zero.2 (hx hlt))
    filter_upwards [hu, hv, mu, mv, h₁, h₂, hD.norm.eventually_lt_const (lt_add_one _), (cu.eventually (by simp)).eventually_nhds,
      (cv.eventually (by simp)).eventually_nhds] with x su sv xu xv l₁ l₂ hA du dv
    have d1 : fderiv ℝ (fun x ↦ v x - u x) =ᶠ[𝓝 x] fun x ↦ fderiv ℝ v x - fderiv ℝ u x := by
      filter_upwards [du, dv] with y y1 y2
      exact fderiv_fun_sub (y2.differentiableAt two_ne_zero) (y1.differentiableAt two_ne_zero)
    have d2 : fderiv ℝ (fderiv ℝ fun x ↦ v x - u x) x = fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ u) x := by
      rw [d1.fderiv_eq]
      exact fderiv_fun_sub ((dv.self_of_nhds.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        ((du.self_of_nhds.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have e1 : contract (G x (jet u x)) (fderiv ℝ (fderiv ℝ fun x ↦ v x - u x) x) =
        (F x (jet v x) - F x (jet u x)) - contract (G x (jet v x) - G x (jet u x)) (fderiv ℝ (fderiv ℝ v) x) := by
      rw [d2, contract_sub_right, contract_sub_left, su.2, sv.2]; abel
    rw [e1, d1.self_of_nhds]
    set z := ‖fderiv ℝ v x - fderiv ℝ u x‖ + ‖v x - u x‖
    have hz : dist (jet v x) (jet u x) ≤ z := by
      rw [dist_eq_norm, jet, jet, Prod.mk_sub_mk, Prod.norm_mk]
      exact max_le (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
    have b1 : ‖F x (jet v x) - F x (jet u x)‖ ≤ K₂ * z := by
      rw [← dist_eq_norm]; exact (l₂.dist_le_mul _ xv.2 _ xu.2).trans (by gcongr)
    have b2 : ‖G x (jet v x) - G x (jet u x)‖ ≤ K₁ * z := by
      rw [← dist_eq_norm]; exact (l₁.dist_le_mul _ xv.1 _ xu.1).trans (by gcongr)
    have b3 : ‖contract (G x (jet v x) - G x (jet u x)) (fderiv ℝ (fderiv ℝ v) x)‖ ≤ K * (K₁ * z * A) :=
      (hK _ _).trans (by gcongr)
    exact ((norm_sub_le _ _).trans (add_le_add b1 b3)).trans_eq (by ring)
  exact key.mono fun x hx ↦ sub_eq_zero.1 hx

/-! ### The theorem -/

variable {O : Opens V} {g : Metric V O} {u : O → Z}

/-- **The solution `u` is unique across the hypersurfaces of the light cones of `g`**, `g` being the metric with inverse `G(x, u, du)`. -/
theorem uniqueAcross (hk : 2 ≤ k) (hg : g.IsCkMetric 1) (τ : TimeOrientation g) (hgG : ∀ x : O, G x (jet (zeroExt O u) x) = (g.form x).inverse)
    (hG : ∀ x : O, LipschitzNear G x (jet (zeroExt O u) x)) (hF : ∀ x : O, LipschitzNear F x (jet (zeroExt O u) x)) (hu : (equation G F k O).IsSolution u) :
    UniqueAcross τ.conePair.causal (equation G F k O) u := by
  have hu' := isSolution_iff.1 hu
  have hform : ∀ p : O, ContDiffAt ℝ 1 (fun x ↦ G x (jet (zeroExt O u) x)) p := fun p ↦ by
    have h1 : ContDiffAt ℝ 1 (zeroExt O g.form) p := by
      refine contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 ?_)
      have e : (fun x : O ↦ zeroExt O g.form x) = g.form := funext fun x ↦ zeroExt_of_mem x.2
      rw [e]
      exact (g.isCkMetric_iff_contMDiff_form 1).1 hg p
    have h2 : (zeroExt O g.form p).IsInvertible := by rw [zeroExt_of_mem p.2]; exact (g.isLorentzForm_form p).isInvertible
    refine ((h2.contDiffAt_map_inverse (n := 1)).comp (p : V) h1).congr_of_eventuallyEq (eventually_opens_iff.2 (Eventually.of_forall fun x ↦ ?_))
    change G x (jet (zeroExt O u) x) = (zeroExt O g.form x).inverse
    rw [hgG, zeroExt_of_mem x.2]
  have hsymm : ∀ p : O, ∀ᶠ x in 𝓝 (p : V), ∀ q q' : V →L[ℝ] ℝ, q (G x (jet (zeroExt O u) x) q') = q' (G x (jet (zeroExt O u) x) q) := fun p ↦
    eventually_opens_iff.2 (Eventually.of_forall fun x ↦ by rw [hgG]; exact (isLorentzTensor_inverse (g.isLorentzForm_form x)).symm)
  -- the local step on `O`
  have step : ∀ {p : O} {f : O → Z} {ψ : V → ℝ} {n : V}, (∀ᶠ x : O in 𝓝 p, SolvesAt G F k (zeroExt O f) x) → ContDiffAt ℝ 1 ψ p →
      g.form p n = fderiv ℝ ψ p → g.form p n n < 0 → (∀ᶠ x : O in 𝓝 p, ψ x < ψ p → f x = u x) → f =ᶠ[𝓝 p] u := fun {p f ψ n} hf hψ hn hnt h ↦ by
    have hB := g.isLorentzForm_form p
    have hGn : (g.form p).inverse (fderiv ℝ ψ p) = n := by rw [← hn]; exact hB.isInvertible.inverse_apply_self n
    have h1 := eventuallyEq_of_lt (G := G) (F := F) (u := zeroExt O u) (v := zeroExt O f) (ψ := ψ) hk
      (eventually_opens_iff.2 (Eventually.of_forall hu')) (eventually_opens_iff.2 hf) (hG p) (hF p) (hform p) (hsymm p) hψ
      (by rw [hgG, hGn, ← hn]; exact hnt) (fun q hq hq0 ↦ by
        rw [hgG] at hq ⊢
        rw [hGn] at hq
        have e1 : g.form p ((g.form p).inverse q) = q := hB.isInvertible.self_apply_inverse q
        have h1 : g.form p n ((g.form p).inverse q) = 0 := by rw [hB.symm, e1, hq]
        have h2 := hB.pos_of_orthogonal hnt h1 fun h ↦ hq0 (by rw [← e1, h, map_zero])
        rwa [e1] at h2)
      (eventually_opens_iff.2 (h.mono fun x hx hlt ↦ by rw [zeroExt_of_mem x.2, zeroExt_of_mem x.2]; exact hx hlt))
    exact (eventually_opens_iff.1 h1).mono fun x hx ↦ by rwa [zeroExt_of_mem x.2, zeroExt_of_mem x.2] at hx
  have hsol : ∀ {U : Opens O} {v : U → Z} {p : O}, v ∈ (equation G F k O).Sol U → p ∈ U → ∀ᶠ x : O in 𝓝 p, SolvesAt G F k (zeroExt O (zeroExt U v)) x :=
    fun {U v p} hv hp ↦ by filter_upwards [U.isOpen.mem_nhds hp] with x hx using hv x hx
  -- the function `φ` read on `V`, and its gradient
  have hφ : ∀ {U : Opens O} {φ : O → ℝ} {p : O}, p ∈ U → ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ φ U → IncAt τ.conePair.causal φ p →
      ContDiffAt ℝ 1 (zeroExt O φ) p ∧ ∃ n : V, g.form p n = fderiv ℝ (zeroExt O φ) p ∧ g.form p n n < 0 := fun {U φ p} hp hφ hinc ↦ by
    have e : (fun x : O ↦ zeroExt O φ x) = φ := funext fun x ↦ zeroExt_of_mem x.2
    have h1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) 1 φ p := (hφ.contMDiffAt (U.isOpen.mem_nhds hp)).of_le (by norm_cast)
    have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) 1 (zeroExt O φ) (p : V) := contMDiffAt_subtype_iff.1 (by rw [e]; exact h1)
    refine ⟨contMDiffAt_iff_contDiffAt.1 h2, ?_⟩
    obtain ⟨n, hn1, hn2⟩ := τ.exists_past_gradient (l := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) φ p) fun z hz ↦ hinc z hz
    have hnt : g.val p n n < 0 := by simpa [Metric.IsTimelike] using hn1.1
    refine ⟨n, ContinuousLinearMap.ext fun z ↦ ?_, hnt⟩
    refine (hn2 z).trans ?_
    have h3 := mfderiv_comp_opens_val (f := zeroExt O φ) (h2.mdifferentiableAt one_ne_zero) z
    rw [e, mfderiv_eq_fderiv] at h3
    exact h3
  constructor
  · intro U p hp v hv φ hφ1 hinc hvu
    obtain ⟨h1, n, h2, h3⟩ := hφ hp hφ1 hinc
    have h4 := step (hsol hv hp) h1 h2 h3 (by
      filter_upwards [U.isOpen.mem_nhds hp] with x hx hlt
      rw [zeroExt_of_mem x.2, zeroExt_of_mem p.2] at hlt
      rw [zeroExt_of_mem hx]
      exact hvu ⟨x, hx⟩ hlt)
    filter_upwards [h4] with x hx hxU
    rw [← hx, zeroExt_of_mem hxU]
  · intro U p hp v hv φ hφ1 hinc hvu
    obtain ⟨h1, n, h2, h3⟩ := hφ hp hφ1 hinc
    have h4 := step (ψ := fun x ↦ -zeroExt O φ x) (n := -n) (hsol hv hp) h1.neg (by rw [map_neg, h2, fderiv_fun_neg]) (by simpa using h3) (by
      filter_upwards [U.isOpen.mem_nhds hp] with x hx hlt
      rw [neg_lt_neg_iff, zeroExt_of_mem x.2, zeroExt_of_mem p.2] at hlt
      rw [zeroExt_of_mem hx]
      exact hvu ⟨x, hx⟩ hlt)
    filter_upwards [h4] with x hx hxU
    rw [← hx, zeroExt_of_mem hxU]

/-- **The causality of the metric is the causality of the equation** (`thm:metric-waves`). `u` is a solution on `O` of `∑ G^{αβ}(x, u, du) ∂_α ∂_β u = F(x, u, du)`, and `G(x, u, du)` is
the inverse of a Lorentzian metric `g` of class `C¹`, with a time orientation. `G` and `F` are Lipschitz in `(u, du)` near the jets of `u`, locally uniformly in `x`. Then the causality
of the light cones of `g` dominates the equation at `u`: `u` is determined by the past and by the future for it. -/
theorem dominates (hk : 2 ≤ k) (hg : g.IsCkMetric 1) (τ : TimeOrientation g) (hgG : ∀ x : O, G x (jet (zeroExt O u) x) = (g.form x).inverse)
    (hG : ∀ x : O, LipschitzNear G x (jet (zeroExt O u) x)) (hF : ∀ x : O, LipschitzNear F x (jet (zeroExt O u) x)) (hu : (equation G F k O).IsSolution u) :
    τ.coneCausality.Dominates (equation G F k O) u := by
  haveI : ProperSpace V := FiniteDimensional.proper_real V
  haveI : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  exact (uniqueAcross hk hg τ hgG hG hF hu).dominates τ.conePair_isRegularCone

/-- The variant for the causality with `≤` by piecewise `C¹` curves, for `g` of class `C²`; then this causality is that of the cones. -/
theorem dominates_causality (hk : 2 ≤ k) (hg : g.IsCkMetric 2) (τ : TimeOrientation g) (hgG : ∀ x : O, G x (jet (zeroExt O u) x) = (g.form x).inverse)
    (hG : ∀ x : O, LipschitzNear G x (jet (zeroExt O u) x)) (hF : ∀ x : O, LipschitzNear F x (jet (zeroExt O u) x)) (hu : (equation G F k O).IsSolution u) :
    τ.causality.Dominates (equation G F k O) u :=
  τ.causality_eq_coneCausality hg ▸ dominates hk (hg.of_le (by norm_num)) τ hgG hG hF hu

/-- **The domain of dependence is that of the light cones of one of the two solutions**: a solution `v` on `O`, equal to `u` near each point of a closed `S`, is equal to `u` near each
point of `D⁺(S)` and of `D⁻(S)`, for the light cones of `u`. -/
theorem eventuallyEq_of_mem_domain (hk : 2 ≤ k) (hg : g.IsCkMetric 1) (τ : TimeOrientation g) (hgG : ∀ x : O, G x (jet (zeroExt O u) x) = (g.form x).inverse)
    (hG : ∀ x : O, LipschitzNear G x (jet (zeroExt O u) x)) (hF : ∀ x : O, LipschitzNear F x (jet (zeroExt O u) x)) (hu : (equation G F k O).IsSolution u)
    {v : O → Z} (hv : (equation G F k O).IsSolution v) {S : Set O} (hS : IsClosed S) (huv : ∀ x ∈ S, v =ᶠ[𝓝 x] u) {p : O}
    (hp : p ∈ τ.coneCausality.futureDomain ⊤ S ∪ τ.coneCausality.pastDomain ⊤ S) : v =ᶠ[𝓝 p] u :=
  (dominates hk hg τ hgG hG hF hu).eventuallyEq_of_mem_union τ.conePair.causality_causallyArcConnected hS hv huv hp

/-! ### With `G` of class `C¹` -/

/-- What the metric of the equation needs: along `u` of class `C²`, `G` is of class `C¹` at the jets of `u`, with Lorentzian values. -/
structure IsHyperbolicAlong (G : V → Z × (V →L[ℝ] Z) → (V →L[ℝ] ℝ) →L[ℝ] V) (u : O → Z) : Prop where
  contDiffAt : ∀ x : O, ContDiffAt ℝ 2 (zeroExt O u) x
  coeff : ∀ x : O, ContDiffAt ℝ 1 (fun q : V × (Z × (V →L[ℝ] Z)) ↦ G q.1 q.2) ((x : V), jet (zeroExt O u) x)
  lorentz : ∀ x : O, IsLorentzTensor (G x (jet (zeroExt O u) x))

omit [FiniteDimensional ℝ Z] in
theorem IsHyperbolicAlong.contDiffAt_inverse (h : IsHyperbolicAlong G u) (x : O) : ContDiffAt ℝ 1 (fun y ↦ (G y (jet (zeroExt O u) y)).inverse) x := by
  have h1 : ContDiffAt ℝ 1 (fun y ↦ (y, jet (zeroExt O u) y)) (x : V) :=
    contDiffAt_id.prodMk (((h.contDiffAt x).of_le (by norm_num)).prodMk ((h.contDiffAt x).fderiv_right (by norm_num)))
  have h2 := ContDiffAt.comp (x : V) (g := fun q : V × (Z × (V →L[ℝ] Z)) ↦ G q.1 q.2) (h.coeff x) h1
  exact ((h.lorentz x).isInvertible.contDiffAt_map_inverse (n := 1)).comp (x : V) h2

/-- **The metric of the equation at `u`**: the Lorentzian metric on `O` whose inverse at `x` is `G(x, u(x), du(x))`. -/
def unknownMetric (h : IsHyperbolicAlong G u) : Metric V O :=
  Metric.ofFormOn O (fun x ↦ (G x (jet (zeroExt O u) x)).inverse) (fun x hx ↦ (h.lorentz ⟨x, hx⟩).isLorentzForm_inverse)
    fun x hx ↦ (h.contDiffAt_inverse ⟨x, hx⟩).continuousAt.continuousWithinAt

omit [FiniteDimensional ℝ Z] in
theorem form_unknownMetric (h : IsHyperbolicAlong G u) (x : O) : (unknownMetric h).form x = (G x (jet (zeroExt O u) x)).inverse := rfl

omit [FiniteDimensional ℝ Z] in
/-- It is of class `C¹`, for `u` of class `C²`. -/
theorem unknownMetric_isCkMetric (h : IsHyperbolicAlong G u) : (unknownMetric h).IsCkMetric 1 :=
  (Metric.ofFormOn_isCkMetric_iff _ _ _ 1).2 fun x hx ↦ (h.contDiffAt_inverse ⟨x, hx⟩).contDiffWithinAt

/-- **The causality of the metric is the causality of the equation**, for `G` and `F` of class `C¹` at the jets of `u`. -/
theorem dominates_unknownMetric (hk : 2 ≤ k) (h : IsHyperbolicAlong G u)
    (hF : ∀ x : O, ContDiffAt ℝ 1 (fun q : V × (Z × (V →L[ℝ] Z)) ↦ F q.1 q.2) ((x : V), jet (zeroExt O u) x)) (hu : (equation G F k O).IsSolution u)
    (τ : TimeOrientation (unknownMetric h)) : τ.coneCausality.Dominates (equation G F k O) u := by
  refine dominates hk (unknownMetric_isCkMetric h) τ (fun x ↦ ?_) (fun x ↦ lipschitzNear_of_contDiffAt (h.coeff x)) (fun x ↦ lipschitzNear_of_contDiffAt (hF x)) hu
  rw [form_unknownMetric, (h.lorentz x).isInvertible.inverse_inverse]

omit [FiniteDimensional ℝ Z] in
/-- A solution with its states in an open set where `G` is of class `C¹` and Lorentzian is hyperbolic. -/
theorem isHyperbolicAlong_of_contDiffOn {D : Set (V × (Z × (V →L[ℝ] Z)))} (hD : IsOpen D) (hG : ContDiffOn ℝ 1 (fun q : V × (Z × (V →L[ℝ] Z)) ↦ G q.1 q.2) D)
    (hL : ∀ x j, (x, j) ∈ D → IsLorentzTensor (G x j)) (hk : 2 ≤ k) (hu : (equationOn G F k O D).IsSolution u) : IsHyperbolicAlong G u where
  contDiffAt x := ((isSolution_iff.1 (isSolutionOn_iff.1 hu).1 x).1).of_le hk
  coeff x := hG.contDiffAt (hD.mem_nhds ((isSolutionOn_iff.1 hu).2 x))
  lorentz x := hL _ _ ((isSolutionOn_iff.1 hu).2 x)

/-- **The light cones of the unknown** (`thm:metric-waves`). `D` is an open set of states `(x, u, du)`; `G` and `F` are of class `C¹` on `D`, and `G` has its values in the symmetric
tensors of Lorentzian signature. `Sol(U)` is the set of the maps `u : U → Z` of class `C^k`, `k ≥ 2`, with `(x, u, du) ∈ D` and `∑ G^{αβ}(x, u, du) ∂_α ∂_β u = F(x, u, du)`. Let
`u ∈ Sol(O)`, and `g` the metric on `O` with inverse `G(x, u, du)`, with a time orientation. Then the causality of `g` dominates the equation at `u`. In the text `G` is a function of `u`
only, and `D = O × Z₀ × L(V, Z)` with `Z₀` open (`dominates_of_contDiffOn_values`). -/
theorem dominates_of_contDiffOn {D : Set (V × (Z × (V →L[ℝ] Z)))} (hD : IsOpen D) (hG : ContDiffOn ℝ 1 (fun q : V × (Z × (V →L[ℝ] Z)) ↦ G q.1 q.2) D)
    (hL : ∀ x j, (x, j) ∈ D → IsLorentzTensor (G x j)) (hF : ContDiffOn ℝ 1 (fun q : V × (Z × (V →L[ℝ] Z)) ↦ F q.1 q.2) D) (hk : 2 ≤ k)
    (hu : (equationOn G F k O D).IsSolution u) (τ : TimeOrientation (unknownMetric (isHyperbolicAlong_of_contDiffOn hD hG hL hk hu))) :
    τ.coneCausality.Dominates (equationOn G F k O D) u :=
  (dominates_unknownMetric hk _ (fun x ↦ hF.contDiffAt (hD.mem_nhds ((isSolutionOn_iff.1 hu).2 x))) (isSolutionOn_iff.1 hu).1 τ).of_sol_subset
    equationOn_sol_subset

/-- **The statement of the text**: `G` is a function of the values of `u`, `C¹` on an open set `Z₀` of `Z`, and the solutions have their values in `Z₀`. -/
theorem dominates_of_contDiffOn_values {Z₀ : Set Z} (hZ : IsOpen Z₀) {G : Z → (V →L[ℝ] ℝ) →L[ℝ] V} (hG : ContDiffOn ℝ 1 G Z₀) (hL : ∀ z ∈ Z₀, IsLorentzTensor (G z))
    (hF : ContDiffOn ℝ 1 (fun q : V × (Z × (V →L[ℝ] Z)) ↦ F q.1 q.2) ((O : Set V) ×ˢ (Z₀ ×ˢ univ))) (hk : 2 ≤ k)
    (hu : (equationOn (fun _ j ↦ G j.1) F k O ((O : Set V) ×ˢ (Z₀ ×ˢ univ))).IsSolution u) :
    ∃ g : Metric V O, (∀ x : O, (g.form x).inverse = G (u x)) ∧ ∀ τ : TimeOrientation g,
      τ.coneCausality.Dominates (equationOn (fun _ j ↦ G j.1) F k O ((O : Set V) ×ˢ (Z₀ ×ˢ univ))) u := by
  have hD : IsOpen ((O : Set V) ×ˢ (Z₀ ×ˢ (univ : Set (V →L[ℝ] Z)))) := O.isOpen.prod (hZ.prod isOpen_univ)
  have hG' : ContDiffOn ℝ 1 (fun q : V × (Z × (V →L[ℝ] Z)) ↦ G q.2.1) ((O : Set V) ×ˢ (Z₀ ×ˢ univ)) :=
    hG.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun q hq ↦ hq.2.1
  have hL' : ∀ (x : V) (j : Z × (V →L[ℝ] Z)), (x, j) ∈ (O : Set V) ×ˢ (Z₀ ×ˢ (univ : Set (V →L[ℝ] Z))) → IsLorentzTensor (G j.1) := fun x j h ↦ hL _ h.2.1
  refine ⟨unknownMetric (isHyperbolicAlong_of_contDiffOn (G := fun _ j ↦ G j.1) hD hG' hL' hk hu), fun x ↦ ?_, fun τ ↦
    dominates_of_contDiffOn hD hG' hL' hF hk hu τ⟩
  have h1 := (isHyperbolicAlong_of_contDiffOn (G := fun _ j ↦ G j.1) hD hG' hL' hk hu).lorentz x
  rw [form_unknownMetric, h1.isInvertible.inverse_inverse]
  exact congrArg G (zeroExt_of_mem x.2)

end Lorentz.WaveSystem
