import Lorentz.Dominating.Form
import Lorentz.WaveUniqueness.Local

/-!
# The energy lemma for a second order operator with values in a vector space

Target `T-lor-metric-own-causality` (`programme/roadmap.toml`, DEC-387). **No label is marked**: no label of `ETT.tex`.

Pure analysis on a real normed space `V` of finite dimension; the unknown `w : V → Z` has its values in a space `Z` of finite dimension.

* `contract G T = ∑ G^{αβ} T_{αβ}`, for `G` a map from the dual of `V` to `V` (a contravariant 2-tensor) and `T` a bilinear map with values in `Z`; the same in any basis
  (`contract_eq_sum`), and component by component (`apply_contract`).
* `waveEnergy G X`: the energy form of the operator `∑ G^{αβ} ∂_α ∂_β` for the unknown `(dw, w)`, with the multiplier `X`: the sum of the scalar ones, for the components of `w`.
* **`eventuallyEq_zero_of_norm_contract_le`**: if `‖∑ G^{αβ} ∂_α ∂_β w‖ ≤ C (‖dw‖ + ‖w‖)` near `p`, and `w = 0` where `ψ < ψ(p)`, near `p`, with `dψ` timelike at `p`,
  then `w = 0` near `p`.

The scalar lemma is `Lorentz.eventuallyEq_zero_of_abs_formTrace_le` (`Lorentz.WaveUniqueness`). It does not apply to each component, since the bound couples the components. The
proof here is not that one: `(dw, w)` satisfies a first order system which is symmetric hyperbolic, and the lemma is that of `Lorentz.HyperbolicSystem`.

## Hypothesis checklist

| the text | here |
|---|---|
| `G` of class `C¹`, symmetric, of Lorentzian signature | ⚠ weakened: `C¹` and symmetric near `p`; the signature at `p` only, as `htime` and `hL` |
| `w` of class `C²` | ✓ carried, near `p` |

## SCOPE (disclosed)

* The neighbourhood on which `w = 0` may depend on `w`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Module WaveUniqueness
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.WaveSystem

universe u v

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Z : Type v} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-! ### The contraction -/

/-- The linear form `bⁱ` of the dual basis of a basis `b`. -/
def dualForm {ι : Type*} (b : Basis ι ℝ V) (i : ι) : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)

omit [FiniteDimensional ℝ V] in
theorem dualForm_apply [FiniteDimensional ℝ V] {ι : Type*} (b : Basis ι ℝ V) (i : ι) (v : V) : dualForm b i v = b.repr v i := rfl

/-- **The contraction** `∑ G^{αβ} T_{αβ}`, `G^{αβ} = e^α(G e^β)`, of a contravariant tensor `G` and a bilinear map `T`. It is written with a fixed basis of `V`; it is the same
with any basis (`contract_eq_sum`). -/
def contract (G : (V →L[ℝ] ℝ) →L[ℝ] V) (T : V →L[ℝ] V →L[ℝ] Z) : Z :=
  ∑ i, ∑ j, dualForm (finBasis ℝ V) i (G (dualForm (finBasis ℝ V) j)) • T (finBasis ℝ V i) (finBasis ℝ V j)

/-- The trace of `G ∘ S` in a basis. -/
theorem traceL_comp_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι ℝ V) (G : (V →L[ℝ] ℝ) →L[ℝ] V) (S : V →L[ℝ] V →L[ℝ] ℝ) :
    traceL V (G ∘L S) = ∑ i, ∑ j, dualForm b i (G (dualForm b j)) * S (b i) (b j) := by
  classical
  have h1 : ∀ l : V →L[ℝ] ℝ, l = ∑ j, l (b j) • dualForm b j := fun l ↦ by
    ext y
    conv_lhs => rw [← b.sum_repr y]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, dualForm_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [traceL_apply, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change dualForm b i (G (S (b i))) = _
  conv_lhs => rw [h1 (S (b i))]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **The contraction, component by component.** -/
theorem apply_contract (l : Z →L[ℝ] ℝ) (G : (V →L[ℝ] ℝ) →L[ℝ] V) (T : V →L[ℝ] V →L[ℝ] Z) :
    l (contract G T) = traceL V (G ∘L (ContinuousLinearMap.compL ℝ V Z ℝ l ∘L T)) := by
  rw [traceL_comp_eq_sum (finBasis ℝ V)]
  simp only [contract, map_sum, map_smul, smul_eq_mul]
  rfl

/-- The same for the second derivative of a map `h : V → Z`: the component `l ∘ h` has the contraction `∑ G^{αβ} ∂_α ∂_β (l ∘ h)`. -/
theorem apply_contract_fderiv (l : Z →L[ℝ] ℝ) (G : (V →L[ℝ] ℝ) →L[ℝ] V) {h : V → Z} {x : V} (hh : ContDiffAt ℝ 2 h x) :
    l (contract G (fderiv ℝ (fderiv ℝ h) x)) = traceL V (G ∘L fderiv ℝ (fderiv ℝ fun y ↦ l (h y)) x) := by
  have h1 : fderiv ℝ (fun y ↦ l (h y)) =ᶠ[𝓝 x] fun y ↦ ContinuousLinearMap.compL ℝ V Z ℝ l (fderiv ℝ h y) := by
    filter_upwards [hh.eventually (by simp)] with y hy
    exact (l.hasFDerivAt.comp y (hy.differentiableAt two_ne_zero).hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fderiv ℝ fun y ↦ l (h y)) x = ContinuousLinearMap.compL ℝ V Z ℝ l ∘L fderiv ℝ (fderiv ℝ h) x := by
    rw [h1.fderiv_eq]
    exact ((ContinuousLinearMap.compL ℝ V Z ℝ l).hasFDerivAt.comp x
      ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rw [h2, apply_contract]

/-- **`∑ G^{αβ} T_{αβ}` in any basis.** -/
theorem contract_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι ℝ V) (G : (V →L[ℝ] ℝ) →L[ℝ] V) (T : V →L[ℝ] V →L[ℝ] Z) :
    contract G T = ∑ i, ∑ j, dualForm b i (G (dualForm b j)) • T (b i) (b j) := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun l ↦ ?_
  rw [apply_contract, traceL_comp_eq_sum b]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

/-- For a real valued `T` it is the trace of `G ∘ T`. -/
theorem contract_real (G : (V →L[ℝ] ℝ) →L[ℝ] V) (T : V →L[ℝ] V →L[ℝ] ℝ) : contract G T = traceL V (G ∘L T) := by
  rw [traceL_comp_eq_sum (finBasis ℝ V)]; rfl

theorem contract_sub_right (G : (V →L[ℝ] ℝ) →L[ℝ] V) (T T' : V →L[ℝ] V →L[ℝ] Z) : contract G (T - T') = contract G T - contract G T' := by
  simp only [contract, sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem contract_sub_left (G G' : (V →L[ℝ] ℝ) →L[ℝ] V) (T : V →L[ℝ] V →L[ℝ] Z) : contract (G - G') T = contract G T - contract G' T := by
  simp only [contract, sub_apply, map_sub, sub_smul, Finset.sum_sub_distrib]

variable (V Z) in
/-- The contraction is bounded. -/
theorem exists_norm_contract_le : ∃ K, 0 ≤ K ∧ ∀ (G : (V →L[ℝ] ℝ) →L[ℝ] V) (T : V →L[ℝ] V →L[ℝ] Z), ‖contract G T‖ ≤ K * (‖G‖ * ‖T‖) := by
  let e := finBasis ℝ V
  refine ⟨∑ i, ∑ j, ‖dualForm e i‖ * ‖dualForm e j‖ * (‖e i‖ * ‖e j‖), by positivity, fun G T ↦ ?_⟩
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [norm_smul]
  have h1 : ‖dualForm e i (G (dualForm e j))‖ ≤ ‖dualForm e i‖ * (‖G‖ * ‖dualForm e j‖) :=
    ((dualForm e i).le_opNorm _).trans (by gcongr; exact G.le_opNorm _)
  have h2 : ‖T (e i) (e j)‖ ≤ ‖T‖ * ‖e i‖ * ‖e j‖ := T.le_opNorm₂ _ _
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

/-! ### The energy form -/

/-- The scalar energy form `(P, a), (P', a') ↦ P(X) G P' + P'(X) G P - (P'(G P) + a a') X`. -/
def scalarEnergy (G : (V →L[ℝ] ℝ) →L[ℝ] V) (X : V) : (V →L[ℝ] ℝ) × ℝ →L[ℝ] (V →L[ℝ] ℝ) × ℝ →L[ℝ] V :=
  let E := V →L[ℝ] ℝ
  let T : E →L[ℝ] E →L[ℝ] V := ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] V) (ContinuousLinearMap.apply ℝ ℝ X) G
  let T' : E →L[ℝ] E →L[ℝ] V := (ContinuousLinearMap.compL ℝ E ℝ V (ContinuousLinearMap.toSpanSingleton ℝ X)) ∘L (ContinuousLinearMap.id ℝ E).flip ∘L G
  (T + T.flip - T').bilinearComp (.fst ℝ E ℝ) (.fst ℝ E ℝ) -
    (ContinuousLinearMap.compL ℝ (E × ℝ) ℝ V (ContinuousLinearMap.toSpanSingleton ℝ X)) ∘L
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (.snd ℝ E ℝ) (.snd ℝ E ℝ)

omit [FiniteDimensional ℝ V] in
theorem scalarEnergy_apply (G : (V →L[ℝ] ℝ) →L[ℝ] V) (X : V) (q q' : (V →L[ℝ] ℝ) × ℝ) :
    scalarEnergy G X q q' = q.1 X • G q'.1 + q'.1 X • G q.1 - q'.1 (G q.1) • X - (q.2 * q'.2) • X := rfl

variable [FiniteDimensional ℝ Z]

variable (V Z) in
/-- The `i`-th component of `(dw, w)`. -/
def jetComp (i : Fin (finrank ℝ Z)) : (V →L[ℝ] Z) × Z →L[ℝ] (V →L[ℝ] ℝ) × ℝ :=
  (ContinuousLinearMap.compL ℝ V Z ℝ (dualForm (finBasis ℝ Z) i)).prodMap (dualForm (finBasis ℝ Z) i)

/-- **The energy form for the unknown `(dw, w)`**: the sum of the scalar energy forms of the components of `w`. -/
def waveEnergy (G : (V →L[ℝ] ℝ) →L[ℝ] V) (X : V) : (V →L[ℝ] Z) × Z →L[ℝ] (V →L[ℝ] Z) × Z →L[ℝ] V :=
  ∑ i, (scalarEnergy G X).bilinearComp (jetComp V Z i) (jetComp V Z i)

omit [FiniteDimensional ℝ V] in
theorem waveEnergy_apply (G : (V →L[ℝ] ℝ) →L[ℝ] V) (X : V) (q q' : (V →L[ℝ] Z) × Z) :
    waveEnergy G X q q' = ∑ i, scalarEnergy G X (jetComp V Z i q) (jetComp V Z i q') := by
  simp only [waveEnergy, sum_apply]; rfl

theorem contDiff_waveEnergy (X : V) : ContDiff ℝ 1 fun G : (V →L[ℝ] ℝ) →L[ℝ] V ↦ waveEnergy (Z := Z) G X := by
  let L : ((V →L[ℝ] ℝ) →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] Z) × Z →L[ℝ] (V →L[ℝ] Z) × Z →L[ℝ] V :=
    { toFun := fun G ↦ waveEnergy G X - waveEnergy 0 X
      map_add' := fun G G' ↦ ContinuousLinearMap.ext fun q ↦ ContinuousLinearMap.ext fun q' ↦ by
        simp only [sub_apply, add_apply, waveEnergy_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [scalarEnergy_apply, add_apply, zero_apply, map_add, map_zero, smul_add, add_smul, zero_smul, smul_zero]
        abel
      map_smul' := fun c G ↦ ContinuousLinearMap.ext fun q ↦ ContinuousLinearMap.ext fun q' ↦ by
        simp only [sub_apply, smul_apply, waveEnergy_apply, ← Finset.sum_sub_distrib, Finset.smul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [scalarEnergy_apply, smul_apply, zero_apply, map_smul, map_zero, zero_smul, smul_zero, smul_eq_mul]
        module }
  have h : (fun G : (V →L[ℝ] ℝ) →L[ℝ] V ↦ waveEnergy (Z := Z) G X) = fun G ↦ LinearMap.toContinuousLinearMap L G + waveEnergy 0 X :=
    funext fun G ↦ (sub_add_cancel _ _).symm
  rw [h]
  exact (LinearMap.toContinuousLinearMap L).contDiff.add contDiff_const

omit [FiniteDimensional ℝ V] in
theorem jetComp_apply (i : Fin (finrank ℝ Z)) (q : (V →L[ℝ] Z) × Z) :
    jetComp V Z i q = (dualForm (finBasis ℝ Z) i ∘L q.1, dualForm (finBasis ℝ Z) i q.2) := rfl

omit [FiniteDimensional ℝ V] in
theorem exists_jetComp_ne_zero {q : (V →L[ℝ] Z) × Z} (hq : q ≠ 0) : ∃ i, jetComp V Z i q ≠ 0 := by
  by_contra! h
  have h1 : ∀ z : Z, (∀ i, dualForm (finBasis ℝ Z) i z = 0) → z = 0 := fun z hz ↦ (finBasis ℝ Z).ext_elem fun i ↦ by
    simpa [dualForm_apply] using hz i
  refine hq (Prod.ext (ContinuousLinearMap.ext fun v ↦ h1 _ fun i ↦ ?_) (h1 _ fun i ↦ congrArg Prod.snd (h i)))
  exact congrArg (fun r : (V →L[ℝ] ℝ) × ℝ ↦ r.1 v) (h i)

/-- **The symmetric hyperbolic form.** -/
theorem symmHypAt_waveEnergy {G : V → (V →L[ℝ] ℝ) →L[ℝ] V} {σ : V →L[ℝ] ℝ} {p : V} (hG : ContDiffAt ℝ 1 G p)
    (hsymm : ∀ᶠ x in 𝓝 p, ∀ q q' : V →L[ℝ] ℝ, q (G x q') = q' (G x q)) (htime : σ (G p σ) < 0)
    (hL : ∀ q : V →L[ℝ] ℝ, q (G p σ) = 0 → q ≠ 0 → 0 < q (G p q)) :
    SymmetricHyperbolic.SymmHypAt (fun x ↦ waveEnergy (Z := Z) (G x) (G p σ)) σ p := by
  set X := G p σ with hX
  refine ⟨(contDiff_waveEnergy (Z := Z) X).contDiffAt.comp p hG, ?_, ?_⟩
  · filter_upwards [hsymm] with x hx q q'
    rw [waveEnergy_apply, waveEnergy_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [scalarEnergy_apply, scalarEnergy_apply, hx (jetComp V Z i q').1, mul_comm (jetComp V Z i q).2]
    abel
  · refine SymmetricHyperbolic.exists_coercive ((ContinuousLinearMap.compL ℝ ((V →L[ℝ] Z) × Z) V ℝ σ) ∘L waveEnergy (G p) X) fun q hq ↦ ?_
    change 0 < σ (waveEnergy (G p) X q q)
    rw [waveEnergy_apply, map_sum]
    have key : ∀ r : (V →L[ℝ] ℝ) × ℝ, σ (scalarEnergy (G p) X r r) = (2 * r.1 X * σ (G p r.1) - r.1 (G p r.1) * σ X) + r.2 ^ 2 * -σ X := fun r ↦ by
      simp only [scalarEnergy_apply, map_sub, map_add, map_smul, smul_eq_mul]; ring
    have hpos : ∀ r : (V →L[ℝ] ℝ) × ℝ, r ≠ 0 → 0 < σ (scalarEnergy (G p) X r r) := fun r hr ↦ by
      rw [key]
      have h2 : 0 < -σ X := neg_pos.2 htime
      by_cases h1 : r.1 = 0
      · have h3 : r.2 ≠ 0 := fun h3 ↦ hr (Prod.ext h1 h3)
        rw [h1]
        simp only [zero_apply, map_zero, mul_zero, zero_mul, sub_zero, zero_add]
        positivity
      · have h3 := current_pos hsymm.self_of_nhds htime hL h1
        have h4 := mul_nonneg (sq_nonneg r.2) h2.le
        exact add_pos_of_pos_of_nonneg h3 h4
    obtain ⟨i, hi⟩ := exists_jetComp_ne_zero hq
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, hpos _ hi⟩
    by_cases hj : jetComp V Z j q = 0
    · rw [hj]; simp
    · exact (hpos _ hj).le

/-- **The divergence**: the trace of `v ↦ A(D(dw, w)(v), (P', a'))`. The second derivatives enter only through `∑ G^{αβ} ∂_α ∂_β w`. -/
theorem traceL_waveEnergy {G : (V →L[ℝ] ℝ) →L[ℝ] V} (X : V) (hsymm : ∀ q q' : V →L[ℝ] ℝ, q (G q') = q' (G q)) {T : V →L[ℝ] V →L[ℝ] Z}
    (hT : ∀ v v', T v v' = T v' v) (P : V →L[ℝ] Z) (q' : (V →L[ℝ] Z) × Z) :
    traceL V ((waveEnergy G X).flip q' ∘L T.prod P) =
      ∑ i, (dualForm (finBasis ℝ Z) i (q'.1 X) * dualForm (finBasis ℝ Z) i (contract G T) -
        dualForm (finBasis ℝ Z) i q'.2 * dualForm (finBasis ℝ Z) i (P X)) := by
  let l := dualForm (finBasis ℝ Z)
  let S : Fin (finrank ℝ Z) → V →L[ℝ] V →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.compL ℝ V Z ℝ (l i) ∘L T
  have h1 : (waveEnergy G X).flip q' ∘L T.prod P = ∑ i, (((S i).flip X).smulRight (G (l i ∘L q'.1)) + l i (q'.1 X) • (G ∘L S i) -
      ((l i ∘L q'.1) ∘L G ∘L S i).smulRight X - l i q'.2 • (l i ∘L P).smulRight X) := by
    ext v
    rw [sum_apply]
    change waveEnergy G X (T v, P v) q' = _
    rw [waveEnergy_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [scalarEnergy_apply, mul_comm (jetComp V Z i (T v, P v)).2, mul_smul]
    rfl
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_sub, map_add, map_smul, traceL_smulRight, smul_eq_mul]
  rw [apply_contract]
  have h2 : ((l i ∘L q'.1) ∘L G ∘L S i) X = (S i).flip X (G (l i ∘L q'.1)) := by
    change (l i ∘L q'.1) (G (S i X)) = l i (T (G (l i ∘L q'.1)) X)
    rw [hsymm, hT]; rfl
  rw [h2]
  change _ + l i (q'.1 X) * traceL V (G ∘L S i) - _ - l i q'.2 * l i (P X) = l i (q'.1 X) * traceL V (G ∘L S i) - l i q'.2 * l i (P X)
  ring

/-! ### The lemma -/

/-- **The energy lemma for a second order inequality, with values in `Z`.** `G` is a `C¹` field of contravariant symmetric tensors near `p`, of Lorentzian signature at `p`, `ψ` is
of class `C¹` near `p` and `dψ` is timelike at `p`. If `w : V → Z` is of class `C²` near `p`, `‖∑ G^{αβ} ∂_α ∂_β w‖ ≤ C (‖dw‖ + ‖w‖)` near `p`, and `w = 0` at the points near
`p` where `ψ < ψ(p)`, then `w = 0` near `p`. -/
theorem eventuallyEq_zero_of_norm_contract_le {G : V → (V →L[ℝ] ℝ) →L[ℝ] V} {w : V → Z} {ψ : V → ℝ} {p : V} {C : ℝ} (hG : ContDiffAt ℝ 1 G p)
    (hsymm : ∀ᶠ x in 𝓝 p, ∀ q q' : V →L[ℝ] ℝ, q (G x q') = q' (G x q)) (hw : ContDiffAt ℝ 2 w p) (hψ : ContDiffAt ℝ 1 ψ p)
    (htime : fderiv ℝ ψ p (G p (fderiv ℝ ψ p)) < 0) (hL : ∀ q : V →L[ℝ] ℝ, q (G p (fderiv ℝ ψ p)) = 0 → q ≠ 0 → 0 < q (G p q))
    (heq : ∀ᶠ x in 𝓝 p, ‖contract (G x) (fderiv ℝ (fderiv ℝ w) x)‖ ≤ C * (‖fderiv ℝ w x‖ + ‖w x‖)) (hdata : ∀ᶠ x in 𝓝 p, ψ x < ψ p → w x = 0) :
    w =ᶠ[𝓝 p] 0 := by
  let l := dualForm (finBasis ℝ Z)
  set X := G p (fderiv ℝ ψ p)
  set U : V → (V →L[ℝ] Z) × Z := fun x ↦ (fderiv ℝ w x, w x) with hU
  have hU1 : ContDiffAt ℝ 1 U p := (hw.fderiv_right (by norm_num)).prodMk (hw.of_le (by norm_num))
  have key : U =ᶠ[𝓝 p] 0 := by
    refine SymmetricHyperbolic.eventuallyEq_zero_of_lt (C := ∑ i, ‖l i‖ * ‖l i‖ * (‖X‖ * (|C| * 2 + 1))) (symmHypAt_waveEnergy hG hsymm htime hL) hψ hU1 ?_ ?_
    · filter_upwards [hsymm, hw.eventually (by simp), heq] with x h1 h2 h3 q'
      have d1 : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x) x :=
        ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have d2 : fderiv ℝ U x = (fderiv ℝ (fderiv ℝ w) x).prod (fderiv ℝ w x) :=
        (d1.prodMk (h2.differentiableAt two_ne_zero).hasFDerivAt).fderiv
      rw [d2, traceL_waveEnergy X h1 (h2.isSymmSndFDerivAt (by simp))]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have n1 : ‖fderiv ℝ w x‖ ≤ ‖U x‖ := norm_fst_le (U x)
      have n2 : ‖w x‖ ≤ ‖U x‖ := norm_snd_le (U x)
      have n3 : ‖q'.1‖ ≤ ‖q'‖ := norm_fst_le q'
      have n4 : ‖q'.2‖ ≤ ‖q'‖ := norm_snd_le q'
      have b1 : |l i (q'.1 X)| ≤ ‖l i‖ * (‖q'‖ * ‖X‖) :=
        ((l i).le_opNorm _).trans (by gcongr; exact (q'.1.le_opNorm X).trans (by gcongr))
      have b2 : |l i (contract (G x) (fderiv ℝ (fderiv ℝ w) x))| ≤ ‖l i‖ * (|C| * (‖U x‖ + ‖U x‖)) := by
        refine ((l i).le_opNorm _).trans ?_
        gcongr
        refine h3.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
        gcongr
      have b3 : |l i q'.2| ≤ ‖l i‖ * ‖q'‖ := ((l i).le_opNorm _).trans (by gcongr)
      have b4 : |l i (fderiv ℝ w x X)| ≤ ‖l i‖ * (‖U x‖ * ‖X‖) :=
        ((l i).le_opNorm _).trans (by gcongr; exact ((fderiv ℝ w x).le_opNorm X).trans (by gcongr))
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      refine (add_le_add (mul_le_mul b1 b2 (abs_nonneg _) (by positivity)) (mul_le_mul b3 b4 (abs_nonneg _) (by positivity))).trans_eq ?_
      ring
    · filter_upwards [hdata.eventually_nhds, hψ.eventually (by simp)] with x h1 h2 hx
      have h3 : w =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [h1, h2.continuousAt.eventually_lt_const hx] with y h4 h5 using h4 h5
      have h4 : fderiv ℝ w x = 0 := by rw [h3.fderiv_eq]; exact fderiv_const_apply _
      exact Prod.ext h4 h3.self_of_nhds
  exact key.mono fun x hx ↦ congrArg Prod.snd hx

end Lorentz.WaveSystem
