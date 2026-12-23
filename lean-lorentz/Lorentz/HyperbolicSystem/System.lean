import Lorentz.HyperbolicSystem.Local

/-!
# Uniqueness across a hypersurface for symmetric hyperbolic systems

Programme target T-lor-hyperbolic-system-uniqueness (`programme/roadmap.toml`). **No label is marked.** Pure analysis, namespace
`SymmetricHyperbolic`: `V` is a real normed space of finite dimension. The principal part is `∑ i, S i x (∂_{X i} U)`: finitely many C¹ vector
fields `X i` on `V`, and fields `S i` of endomorphisms of `W`. For `X i` a basis of `V` these are the coefficients `A^i`; a moving frame is
allowed.

* **`eventuallyEq_zero_of_norm_le`**: `W` an inner product space, `S i` symmetric, `∑ i, dφ(X i) S i` positive definite at `x₀`,
  `|∑ i, S i ∂_{X i} U| ≤ C |U|` near `x₀`, `U = 0` on `{φ = 0}`: `U = 0` near `x₀`, on both sides.
* `eventuallyEq_of_linear`: two solutions of `∑ i, S i ∂_{X i} U + B U = f` equal on `{φ = 0}` are equal near `x₀`.
* `eventuallyEq_zero_of_symmetrizer`, `exists_nhds_forall_eq_zero_of_symmetrizer`, `exists_nhds_forall_eqOn_of_linear`: the same with a
  symmetrizer, a field `h` of bilinear forms with `h (S i ·, ·)` symmetric; and one neighbourhood for all solutions on a given `O`.
* **`exists_nhds_forall_eq_zero_transport`**, `eventuallyEq_zero_transport`: a transport equation `∂_Y v = O(|v| + |r|)`, `dφ(Y) > 0`, coupled with
  a symmetric hyperbolic system `∑ i, S i ∂_{X i} r = O(|v| + |r|)`.

## Hypothesis checklist

| target | here |
|---|---|
| `U` of class C¹ near `x₀` | ✓ carried |
| `W` a finite-dimensional inner product space | ✓ carried in the first two; ⚠ weakened with a symmetrizer: any norm |
| `A^i` a C¹ field of symmetric endomorphisms | ✓ carried; ⚠ weakened with a symmetrizer: `h (S i ·, ·)` is C¹, and `h` continuous at `x₀` |
| `A(dφ)` positive definite at `x₀` | ✓ carried; needed: `HyperbolicSystem.Examples` |
| `φ` of class C¹ | ✓ carried, near `x₀` |
| `|A^i ∂_i U| ≤ C |U|`, `U = 0` on `{φ = 0}` | ✓ carried, near `x₀` |

## SCOPE (disclosed)

* `h` need not be positive: only `h (A(dφ) w, w) > 0` at `x₀` is used.
* The transport block has one vector field `Y`, for all components of `v`. For several, iterate `prodForm` of `HyperbolicSystem.Local`.
* Uniqueness only: no existence theorem.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Module WaveUniqueness
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace SymmetricHyperbolic

variable {V W W₁ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] {ι : Type*} [Fintype ι]
  {h : V → W →L[ℝ] W →L[ℝ] ℝ} {S : ι → V → W →L[ℝ] W} {X : ι → V → V} {φ : V → ℝ} {x₀ : V}

/-! ### The energy form of a system -/

/-- **The energy form** `(w, w') ↦ ∑ i, h(S i w, w') X i` of the principal part `∑ i, S i ∂_{X i}` with the symmetrizer `h`. -/
def systemForm (h : V → W →L[ℝ] W →L[ℝ] ℝ) (S : ι → V → W →L[ℝ] W) (X : ι → V → V) (x : V) : W →L[ℝ] W →L[ℝ] V :=
  ∑ i, (ContinuousLinearMap.smulRightL ℝ W V).flip (X i x) ∘L (h x ∘L S i x)

theorem systemForm_apply (x : V) (w w' : W) : systemForm h S X x w w' = ∑ i, h x (S i x w) w' • X i x := by
  simp only [systemForm, sum_apply]
  rfl

/-- The pairing of the principal part with `w`. -/
theorem traceL_systemForm [FiniteDimensional ℝ V] (x : V) (w : W) (D : V →L[ℝ] W) :
    traceL V ((systemForm h S X x).flip w ∘L D) = h x (∑ i, S i x (D (X i x))) w := by
  have : (systemForm h S X x).flip w ∘L D = ∑ i, ((h x).flip w ∘L S i x ∘L D).smulRight (X i x) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, systemForm_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply]
  rw [this, map_sum]
  simp only [traceL_smulRight, map_sum, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

/-- On a space of finite dimension a positive definite form is coercive. -/
theorem exists_coercive [FiniteDimensional ℝ W] (b : W →L[ℝ] W →L[ℝ] ℝ) (hb : ∀ w ≠ 0, 0 < b w w) :
    ∃ c > 0, ∀ w, c * ‖w‖ ^ 2 ≤ b w w := by
  obtain ⟨c, hc, h1⟩ : ∃ c > 0, ∀ w ∈ Metric.sphere (0 : W) 1, c ≤ b w w :=
    (isCompact_sphere (0 : W) 1).exists_forall_le' (f := fun w ↦ b w w) (by fun_prop)
      fun w hw ↦ hb w (by rintro rfl; simp at hw)
  refine ⟨c, hc, fun w ↦ ?_⟩
  by_cases hw : w = 0
  · simp [hw]
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h4 := h1 (‖w‖⁻¹ • w) (by simp [norm_smul, hn])
  have h5 : b (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) = (‖w‖⁻¹) ^ 2 * b w w := by
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  rwa [h5, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h4

theorem symmHypAt_systemForm [FiniteDimensional ℝ W] {σ : V →L[ℝ] ℝ} (hX : ∀ i, ContDiffAt ℝ 1 (X i) x₀)
    (hS : ∀ i, ContDiffAt ℝ 1 (fun x ↦ h x ∘L S i x) x₀)
    (hsymm : ∀ᶠ x in 𝓝 x₀, ∀ (p : V →L[ℝ] ℝ) (w w' : W),
      ∑ i, p (X i x) * h x (S i x w) w' = ∑ i, p (X i x) * h x (S i x w') w)
    (hpos : ∀ w ≠ 0, 0 < ∑ i, σ (X i x₀) * h x₀ (S i x₀ w) w) : SymmHypAt (systemForm h S X) σ x₀ where
  contDiffAt := ContDiffAt.sum fun i _ ↦
    ((ContinuousLinearMap.smulRightL ℝ W V).flip.contDiff.contDiffAt.comp x₀ (hX i)).clm_comp (hS i)
  symm := by
    filter_upwards [hsymm] with x hx w w'
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun p ↦ ?_
    simpa [systemForm_apply, map_sum, mul_comm] using hx p w w'
  coercive := by
    refine exists_coercive ((ContinuousLinearMap.compL ℝ W V ℝ σ) ∘L systemForm h S X x₀) fun w hw ↦ ?_
    have e : ((ContinuousLinearMap.compL ℝ W V ℝ σ) ∘L systemForm h S X x₀) w w = σ (systemForm h S X x₀ w w) := rfl
    rw [e, systemForm_apply]
    simpa [map_sum, mul_comm] using hpos w hw

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-! ### Uniqueness with a symmetrizer -/

/-- **Uniqueness across a hypersurface for a symmetrizable system, with one neighbourhood.** `X i` are C¹ vector fields, `S i` fields of
endomorphisms of `W`, `h` a field of bilinear forms on `W` continuous at `x₀`, such that `h(S i ·, ·)` is C¹ and
`∑ i, p(X i) h(S i ·, ·)` is symmetric near `x₀` for every covector `p`, and positive definite at `x₀` for `p = dφ(x₀)`; `φ` is C¹, `φ(x₀) = 0`.
For every neighbourhood `O` of `x₀` there is a neighbourhood `N` of `x₀` on which `U = 0`, for every `U` that is C¹ on `O`, vanishes on
`O ∩ {φ = 0}` and satisfies `|∑ i, S i ∂_{X i} U| ≤ C |U|` on `O`, for some `C`. -/
theorem exists_nhds_forall_eq_zero_of_symmetrizer (hX : ∀ i, ContDiffAt ℝ 1 (X i) x₀) (hh : ContinuousAt h x₀)
    (hS : ∀ i, ContDiffAt ℝ 1 (fun x ↦ h x ∘L S i x) x₀)
    (hsymm : ∀ᶠ x in 𝓝 x₀, ∀ (p : V →L[ℝ] ℝ) (w w' : W),
      ∑ i, p (X i x) * h x (S i x w) w' = ∑ i, p (X i x) * h x (S i x w') w)
    (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0)
    (hpos : ∀ w ≠ 0, 0 < ∑ i, fderiv ℝ φ x₀ (X i x₀) * h x₀ (S i x₀ w) w) {O : Set V} (hO : O ∈ 𝓝 x₀) :
    ∃ N ∈ 𝓝 x₀, ∀ (U : V → W) (C : ℝ), (∀ x ∈ O, ContDiffAt ℝ 1 U x) →
      (∀ x ∈ O, ‖∑ i, S i x (fderiv ℝ U x (X i x))‖ ≤ C * ‖U x‖) →
      (∀ x ∈ O, φ x = 0 → U x = 0) → ∀ x ∈ N, U x = 0 := by
  obtain ⟨N, hN, H⟩ := exists_nhds_forall_eq_zero (symmHypAt_systemForm hX hS hsymm hpos) hφ h0
    (inter_mem hO (hh.norm.eventually_lt_const (lt_add_one _)))
  refine ⟨N, hN, fun U C hU heq hd ↦ H U ((‖h x₀‖ + 1) * C) (fun x hx ↦ hU x hx.1) (fun x hx w ↦ ?_) fun x hx ↦ hd x hx.1⟩
  rw [traceL_systemForm]
  refine ((h x).le_opNorm₂ _ w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul (le_of_lt hx.2) (heq x hx.1) (norm_nonneg _) (by positivity)

/-- **Uniqueness across a hypersurface for a symmetrizable system**, for one function, with hypotheses near `x₀`. -/
theorem eventuallyEq_zero_of_symmetrizer {U : V → W} {C : ℝ} (hX : ∀ i, ContDiffAt ℝ 1 (X i) x₀) (hh : ContinuousAt h x₀)
    (hS : ∀ i, ContDiffAt ℝ 1 (fun x ↦ h x ∘L S i x) x₀)
    (hsymm : ∀ᶠ x in 𝓝 x₀, ∀ (p : V →L[ℝ] ℝ) (w w' : W),
      ∑ i, p (X i x) * h x (S i x w) w' = ∑ i, p (X i x) * h x (S i x w') w)
    (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0)
    (hpos : ∀ w ≠ 0, 0 < ∑ i, fderiv ℝ φ x₀ (X i x₀) * h x₀ (S i x₀ w) w) (hU : ContDiffAt ℝ 1 U x₀)
    (heq : ∀ᶠ x in 𝓝 x₀, ‖∑ i, S i x (fderiv ℝ U x (X i x))‖ ≤ C * ‖U x‖)
    (hdata : ∀ᶠ x in 𝓝 x₀, φ x = 0 → U x = 0) : U =ᶠ[𝓝 x₀] 0 := by
  obtain ⟨N, hN, H⟩ := exists_nhds_forall_eq_zero_of_symmetrizer hX hh hS hsymm hφ h0 hpos
    ((hU.eventually (by simp)).and (heq.and hdata))
  filter_upwards [hN] with x hx using H U C (fun x hx ↦ hx.1) (fun x hx ↦ hx.2.1) (fun x hx ↦ hx.2.2) x hx

/-- **Uniqueness for a linear equation** `∑ i, S i ∂_{X i} U + B U = f`, with one neighbourhood `N` for all solutions on `O`: two solutions that
are equal on `O ∩ {φ = 0}` are equal on `N`. `B` is only bounded near `x₀`, and nothing is asked of `f`. -/
theorem exists_nhds_forall_eqOn_of_linear {B : V → W →L[ℝ] W} {f : V → W} {K : ℝ} (hX : ∀ i, ContDiffAt ℝ 1 (X i) x₀)
    (hh : ContinuousAt h x₀) (hS : ∀ i, ContDiffAt ℝ 1 (fun x ↦ h x ∘L S i x) x₀)
    (hsymm : ∀ᶠ x in 𝓝 x₀, ∀ (p : V →L[ℝ] ℝ) (w w' : W),
      ∑ i, p (X i x) * h x (S i x w) w' = ∑ i, p (X i x) * h x (S i x w') w)
    (hB : ∀ᶠ x in 𝓝 x₀, ‖B x‖ ≤ K) (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0)
    (hpos : ∀ w ≠ 0, 0 < ∑ i, fderiv ℝ φ x₀ (X i x₀) * h x₀ (S i x₀ w) w) {O : Set V} (hO : O ∈ 𝓝 x₀) :
    ∃ N ∈ 𝓝 x₀, ∀ U₁ U₂ : V → W, (∀ x ∈ O, ContDiffAt ℝ 1 U₁ x) → (∀ x ∈ O, ContDiffAt ℝ 1 U₂ x) →
      (∀ x ∈ O, ∑ i, S i x (fderiv ℝ U₁ x (X i x)) + B x (U₁ x) = f x) →
      (∀ x ∈ O, ∑ i, S i x (fderiv ℝ U₂ x (X i x)) + B x (U₂ x) = f x) →
      (∀ x ∈ O, φ x = 0 → U₁ x = U₂ x) → EqOn U₁ U₂ N := by
  obtain ⟨N, hN, H⟩ := exists_nhds_forall_eq_zero_of_symmetrizer hX hh hS hsymm hφ h0 hpos (inter_mem hO hB)
  refine ⟨N, hN, fun U₁ U₂ h₁ h₂ e₁ e₂ hd x hx ↦ sub_eq_zero.1 ?_⟩
  refine H (fun x ↦ U₁ x - U₂ x) K (fun x hx ↦ (h₁ x hx.1).sub (h₂ x hx.1)) (fun x hx ↦ ?_)
    (fun x hx h ↦ sub_eq_zero.2 (hd x hx.1 h)) x hx
  have e : fderiv ℝ (fun x ↦ U₁ x - U₂ x) x = fderiv ℝ U₁ x - fderiv ℝ U₂ x :=
    fderiv_fun_sub ((h₁ x hx.1).differentiableAt one_ne_zero) ((h₂ x hx.1).differentiableAt one_ne_zero)
  have e' : ∑ i, S i x (fderiv ℝ (fun x ↦ U₁ x - U₂ x) x (X i x)) = -(B x (U₁ x - U₂ x)) := by
    simp only [e, sub_apply, map_sub, Finset.sum_sub_distrib]
    rw [eq_sub_of_add_eq (e₁ x hx.1), eq_sub_of_add_eq (e₂ x hx.1)]
    abel
  rw [e', norm_neg]
  exact (B x).le_of_opNorm_le hx.2 _

/-! ### Uniqueness for symmetric coefficients on an inner product space -/

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : ι → V → E →L[ℝ] E} {U : V → E}

/-- **Uniqueness across a hypersurface for a symmetric hyperbolic system.** `E` is an inner product space of finite dimension, `A i` are C¹
fields of symmetric endomorphisms of `E` near `x₀`, `X i` C¹ vector fields (for instance a basis of `V`), `φ` is C¹ near `x₀`, `φ(x₀) = 0`, and
`∑ i, dφ(X i) A i` is positive definite at `x₀`. If `U` is C¹ near `x₀`, `|∑ i, A i ∂_{X i} U| ≤ C |U|`, and `U = 0` on `{φ = 0}`, then `U = 0` near
`x₀`, on both sides of `{φ = 0}`. -/
theorem eventuallyEq_zero_of_norm_le {C : ℝ} (hX : ∀ i, ContDiffAt ℝ 1 (X i) x₀) (hA : ∀ i, ContDiffAt ℝ 1 (A i) x₀)
    (hsymm : ∀ i, ∀ᶠ x in 𝓝 x₀, (A i x : E →ₗ[ℝ] E).IsSymmetric) (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0)
    (hpos : ∀ w ≠ 0, 0 < ∑ i, fderiv ℝ φ x₀ (X i x₀) * ⟪A i x₀ w, w⟫) (hU : ContDiffAt ℝ 1 U x₀)
    (heq : ∀ᶠ x in 𝓝 x₀, ‖∑ i, A i x (fderiv ℝ U x (X i x))‖ ≤ C * ‖U x‖)
    (hdata : ∀ᶠ x in 𝓝 x₀, φ x = 0 → U x = 0) : U =ᶠ[𝓝 x₀] 0 := by
  refine eventuallyEq_zero_of_symmetrizer (h := fun _ ↦ innerSL ℝ) hX continuousAt_const (fun i ↦ contDiffAt_const.clm_comp (hA i))
    ?_ hφ h0 hpos hU heq hdata
  filter_upwards [eventually_all.2 hsymm] with x hx p w w'
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : ⟪A i x w, w'⟫ = ⟪A i x w', w⟫ := (hx i w w').trans (real_inner_comm _ _)
  exact congrArg _ this

/-- **Uniqueness for a linear symmetric hyperbolic equation** `∑ i, A i ∂_{X i} U + B U = f`, `B` continuous at `x₀`: two C¹ solutions equal on
`{φ = 0}` are equal near `x₀`, on both sides. -/
theorem eventuallyEq_of_linear {B : V → E →L[ℝ] E} {f U₁ U₂ : V → E} (hX : ∀ i, ContDiffAt ℝ 1 (X i) x₀)
    (hA : ∀ i, ContDiffAt ℝ 1 (A i) x₀) (hsymm : ∀ i, ∀ᶠ x in 𝓝 x₀, (A i x : E →ₗ[ℝ] E).IsSymmetric) (hB : ContinuousAt B x₀)
    (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0) (hpos : ∀ w ≠ 0, 0 < ∑ i, fderiv ℝ φ x₀ (X i x₀) * ⟪A i x₀ w, w⟫)
    (hU₁ : ContDiffAt ℝ 1 U₁ x₀) (hU₂ : ContDiffAt ℝ 1 U₂ x₀)
    (h₁ : ∀ᶠ x in 𝓝 x₀, ∑ i, A i x (fderiv ℝ U₁ x (X i x)) + B x (U₁ x) = f x)
    (h₂ : ∀ᶠ x in 𝓝 x₀, ∑ i, A i x (fderiv ℝ U₂ x (X i x)) + B x (U₂ x) = f x)
    (hdata : ∀ᶠ x in 𝓝 x₀, φ x = 0 → U₁ x = U₂ x) : U₁ =ᶠ[𝓝 x₀] U₂ := by
  have key : (fun x ↦ U₁ x - U₂ x) =ᶠ[𝓝 x₀] 0 := by
    refine eventuallyEq_zero_of_norm_le (C := ‖B x₀‖ + 1) hX hA hsymm hφ h0 hpos (hU₁.sub hU₂) ?_
      (hdata.mono fun x hx h ↦ sub_eq_zero.2 (hx h))
    filter_upwards [h₁, h₂, hB.norm.eventually_lt_const (lt_add_one _), hU₁.eventually (by simp), hU₂.eventually (by simp)]
      with x e₁ e₂ hBx d₁ d₂
    have e : fderiv ℝ (fun x ↦ U₁ x - U₂ x) x = fderiv ℝ U₁ x - fderiv ℝ U₂ x :=
      fderiv_fun_sub (d₁.differentiableAt one_ne_zero) (d₂.differentiableAt one_ne_zero)
    have e' : ∑ i, A i x (fderiv ℝ (fun x ↦ U₁ x - U₂ x) x (X i x)) = -(B x (U₁ x - U₂ x)) := by
      simp only [e, sub_apply, map_sub, Finset.sum_sub_distrib]
      rw [eq_sub_of_add_eq e₁, eq_sub_of_add_eq e₂]
      abel
    rw [e', norm_neg]
    exact (B x).le_of_opNorm_le hBx.le _
  exact key.mono fun x hx ↦ sub_eq_zero.1 hx

end Inner

/-! ### Transport equations coupled with a symmetric hyperbolic system -/

variable (W₁) in
/-- A space of finite dimension has a positive definite symmetric form. -/
theorem exists_symm_posDef [FiniteDimensional ℝ W₁] :
    ∃ q : W₁ →L[ℝ] W₁ →L[ℝ] ℝ, (∀ a b, q a b = q b a) ∧ ∀ a ≠ 0, 0 < q a a := by
  let T : W₁ →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W₁)) := (toEuclidean (E := W₁)).toContinuousLinearMap
  refine ⟨(innerSL ℝ).bilinearComp T T, fun a b ↦ real_inner_comm (T b) (T a), fun a ha ↦ ?_⟩
  have h : T a ≠ 0 := (map_ne_zero_iff _ (toEuclidean (E := W₁)).injective).2 ha
  exact real_inner_self_pos.2 h

/-- **Uniqueness for transport equations coupled with a symmetric hyperbolic system.** `v : V → W₁` satisfies
`|∂_Y v| ≤ C (|v| + |r|)`, `Y` a C¹ vector field with `dφ(Y) > 0` at `x₀`, and `r : V → W` satisfies `|∑ i, S i ∂_{X i} r| ≤ C (|v| + |r|)`, with
the symmetrizer `h` as in `exists_nhds_forall_eq_zero_of_symmetrizer`. If `v = 0` and `r = 0` on `{φ = 0}`, then both vanish on a neighbourhood
of `x₀`, the same for all `(v, r)` and `C` with these properties on `O`, on both sides of `{φ = 0}`. No norm is asked to come from an inner product. -/
theorem exists_nhds_forall_eq_zero_transport [FiniteDimensional ℝ W₁] {Y : V → V} (hY : ContDiffAt ℝ 1 Y x₀)
    (hYpos : 0 < fderiv ℝ φ x₀ (Y x₀)) (hX : ∀ i, ContDiffAt ℝ 1 (X i) x₀) (hh : ContinuousAt h x₀)
    (hS : ∀ i, ContDiffAt ℝ 1 (fun x ↦ h x ∘L S i x) x₀)
    (hsymm : ∀ᶠ x in 𝓝 x₀, ∀ (p : V →L[ℝ] ℝ) (w w' : W),
      ∑ i, p (X i x) * h x (S i x w) w' = ∑ i, p (X i x) * h x (S i x w') w)
    (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0)
    (hpos : ∀ w ≠ 0, 0 < ∑ i, fderiv ℝ φ x₀ (X i x₀) * h x₀ (S i x₀ w) w) {O : Set V} (hO : O ∈ 𝓝 x₀) :
    ∃ N ∈ 𝓝 x₀, ∀ (v : V → W₁) (r : V → W) (C : ℝ), (∀ x ∈ O, ContDiffAt ℝ 1 v x) → (∀ x ∈ O, ContDiffAt ℝ 1 r x) →
      (∀ x ∈ O, ‖fderiv ℝ v x (Y x)‖ ≤ C * (‖v x‖ + ‖r x‖)) →
      (∀ x ∈ O, ‖∑ i, S i x (fderiv ℝ r x (X i x))‖ ≤ C * (‖v x‖ + ‖r x‖)) →
      (∀ x ∈ O, φ x = 0 → v x = 0 ∧ r x = 0) → ∀ x ∈ N, v x = 0 ∧ r x = 0 := by
  obtain ⟨q, hq, hq0⟩ := exists_symm_posDef W₁
  have h₁ : SymmHypAt (systemForm (ι := Unit) (fun _ ↦ q) (fun _ _ ↦ ContinuousLinearMap.id ℝ W₁) (fun _ ↦ Y)) (fderiv ℝ φ x₀) x₀ :=
    symmHypAt_systemForm (fun _ ↦ hY) (fun _ ↦ contDiffAt_const) (Eventually.of_forall fun x p w w' ↦ by simp [hq w w'])
      fun w hw ↦ by simpa using mul_pos hYpos (hq0 w hw)
  obtain ⟨N, hN, H⟩ := exists_nhds_forall_eq_zero_prod h₁ (symmHypAt_systemForm hX hS hsymm hpos) hφ h0
    (inter_mem hO (hh.norm.eventually_lt_const (lt_add_one _)))
  refine ⟨N, hN, fun v r C hv hr e₁ e₂ hd ↦ H v r (max ‖q‖ (‖h x₀‖ + 1) * C) (fun x hx ↦ hv x hx.1) (fun x hx ↦ hr x hx.1)
    (fun x hx w ↦ ?_) (fun x hx w ↦ ?_) fun x hx ↦ hd x hx.1⟩
  · rw [traceL_systemForm]
    refine (q.le_opNorm₂ _ w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [mul_assoc]
    exact mul_le_mul (le_max_left _ _) (by simpa using e₁ x hx.1) (norm_nonneg _) (by positivity)
  · rw [traceL_systemForm]
    refine ((h x).le_opNorm₂ _ w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [mul_assoc]
    exact mul_le_mul ((le_of_lt hx.2).trans (le_max_right _ _)) (e₂ x hx.1) (norm_nonneg _) (by positivity)

/-- **Uniqueness for transport equations coupled with a symmetric hyperbolic system**, for one pair `(v, r)`, with hypotheses near `x₀`. -/
theorem eventuallyEq_zero_transport [FiniteDimensional ℝ W₁] {Y : V → V} {v : V → W₁} {r : V → W} {C : ℝ} (hY : ContDiffAt ℝ 1 Y x₀)
    (hYpos : 0 < fderiv ℝ φ x₀ (Y x₀)) (hX : ∀ i, ContDiffAt ℝ 1 (X i) x₀) (hh : ContinuousAt h x₀)
    (hS : ∀ i, ContDiffAt ℝ 1 (fun x ↦ h x ∘L S i x) x₀)
    (hsymm : ∀ᶠ x in 𝓝 x₀, ∀ (p : V →L[ℝ] ℝ) (w w' : W),
      ∑ i, p (X i x) * h x (S i x w) w' = ∑ i, p (X i x) * h x (S i x w') w)
    (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0)
    (hpos : ∀ w ≠ 0, 0 < ∑ i, fderiv ℝ φ x₀ (X i x₀) * h x₀ (S i x₀ w) w)
    (hv : ContDiffAt ℝ 1 v x₀) (hr : ContDiffAt ℝ 1 r x₀)
    (e₁ : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ v x (Y x)‖ ≤ C * (‖v x‖ + ‖r x‖))
    (e₂ : ∀ᶠ x in 𝓝 x₀, ‖∑ i, S i x (fderiv ℝ r x (X i x))‖ ≤ C * (‖v x‖ + ‖r x‖))
    (hdata : ∀ᶠ x in 𝓝 x₀, φ x = 0 → v x = 0 ∧ r x = 0) : v =ᶠ[𝓝 x₀] 0 ∧ r =ᶠ[𝓝 x₀] 0 := by
  obtain ⟨N, hN, H⟩ := exists_nhds_forall_eq_zero_transport (W₁ := W₁) hY hYpos hX hh hS hsymm hφ h0 hpos
    ((hv.eventually (by simp)).and ((hr.eventually (by simp)).and (e₁.and (e₂.and hdata))))
  have := H v r C (fun x hx ↦ hx.1) (fun x hx ↦ hx.2.1) (fun x hx ↦ hx.2.2.1) (fun x hx ↦ hx.2.2.2.1) fun x hx ↦ hx.2.2.2.2
  exact ⟨eventually_of_mem hN fun x hx ↦ (this x hx).1, eventually_of_mem hN fun x hx ↦ (this x hx).2⟩

end SymmetricHyperbolic
