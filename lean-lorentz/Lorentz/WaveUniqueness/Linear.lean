import Lorentz.WaveUniqueness.Local
import Lorentz.QuasilinearEquation.Equation

/-!
# Uniqueness for linear and quasilinear wave equations across a spacelike hypersurface

Programme target T-lor-linear-wave-uniqueness (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, proof of Prop. 4.63, `:843`.

> The standard literature methods (see for example \cite{Sogge}) ensure that there is an open  neighbourhood $DS_p \subseteq W_p$ of $S_p$
> with the property that any two solutions, which are defined on $DS_p$ and attain the given initial data on $S_p$, agree

* `linearWave_eventuallyEq_zero`: `b^{ij} ∂_i ∂_j w + B^i ∂_i w + c w = 0` near `x₀`, `w = 0` and `dw = 0` on `{φ = 0}`, the `b`-gradient of `φ`
  timelike at `x₀`: `w = 0` near `x₀`. `b` is a C¹ field of Lorentzian forms on `V`, `b^{ij}` its inverse (`Lorentz.formTrace`).
* `linearWave_eventuallyEq_zero_of_basis`: the same with the coefficients `b^{ij}` given, in the coordinates of any basis.
* `eventuallyEq_zero_of_abs_formTrace_le`: the same for the inequality `|b^{ij} ∂_i ∂_j w| ≤ C (|dw| + |w|)`.
* `Quasilinear.uniqueNear`: `UniqueNear g F` for `g` of class C¹ and `F` locally Lipschitz.
* **`Quasilinear.smoothUniqueNear`**: `SmoothUniqueNear V`, the proposition stated in `Lorentz.QuasilinearEquation.Equation`.

## Hypothesis checklist

| target | here |
|---|---|
| `w` of class C² near `x₀` | ✓ carried |
| `b` a C¹ field of Lorentzian forms | ⚠ weakened: C¹ and symmetric near `x₀`, Lorentzian at `x₀` |
| `B`, `c` continuous | ⚠ weakened: continuous at `x₀` |
| `φ` of class C² | ⚠ weakened: C¹ near `x₀` |
| the gradient of `φ` timelike at `x₀` | ✓ carried; needed: `Lorentz.WaveUniqueness.Examples` |
| `g`, `F` smooth | ⚠ weakened in `uniqueNear`: `g` C¹, `F` locally Lipschitz |

## SCOPE (disclosed)

* The neighbourhood on which `w = 0` may depend on `w`, as in `UniqueNear`: no uniform one is stated. The paper cites one neighbourhood `DS_p`
  for all solutions, globally hyperbolic with Cauchy surface `S_p`; neither is stated here. So this is not Prop. 4.63,
  which is `WaveData.ers_prop_4_63_exists_common` in `Lorentz.QuasilinearLocal`, with one neighbourhood for all solutions.
* In `uniqueNear` the two solutions are C^∞, as in `IsSolution`.
* `w` is a real function: one equation, not a system. For first order systems: `Lorentz.HyperbolicSystem`.
* Finite dimension.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem formTrace_eq_traceL (b T : V →L[ℝ] V →L[ℝ] ℝ) : formTrace b T = WaveUniqueness.traceL V (b.inverse ∘L T) := rfl

/-- **Uniqueness across a spacelike hypersurface, for a differential inequality**, `b` a C¹ field of symmetric forms on `V` near `x₀`,
Lorentzian at `x₀`. -/
theorem eventuallyEq_zero_of_abs_formTrace_le {b : V → V →L[ℝ] V →L[ℝ] ℝ} {w φ : V → ℝ} {x₀ n : V} {C : ℝ}
    (hb : ContDiffAt ℝ 1 b x₀) (hL : IsLorentzForm (b x₀)) (hs : ∀ᶠ x in 𝓝 x₀, ∀ v v', b x v v' = b x v' v)
    (hw : ContDiffAt ℝ 2 w x₀) (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0) (hn : b x₀ n = fderiv ℝ φ x₀) (hnt : b x₀ n n < 0)
    (heq : ∀ᶠ x in 𝓝 x₀, |formTrace (b x) (fderiv ℝ (fderiv ℝ w) x)| ≤ C * (‖fderiv ℝ w x‖ + |w x|))
    (hdata : ∀ᶠ x in 𝓝 x₀, φ x = 0 → w x = 0 ∧ fderiv ℝ w x = 0) : w =ᶠ[𝓝 x₀] 0 := by
  have hinv : (b x₀).IsInvertible := hL.isInvertible
  have hinv' : ∀ᶠ x in 𝓝 x₀, (b x).IsInvertible := by
    obtain ⟨e, he⟩ := hinv
    have := hb.continuousAt.eventually (he ▸ e.nhds)
    exact this
  have hG : ContDiffAt ℝ 1 (fun x ↦ (b x).inverse) x₀ := (hinv.contDiffAt_map_inverse (n := 1)).comp x₀ hb
  have hGn : (b x₀).inverse (fderiv ℝ φ x₀) = n := by rw [← hn]; exact hinv.inverse_apply_self n
  refine WaveUniqueness.eventuallyEq_zero_of_abs_trace_le hG ?_ hw hφ h0 ?_ ?_ heq hdata
  · filter_upwards [hs, hinv'] with x h1 h2 p q
    have e1 : ∀ r, b x ((b x).inverse r) = r := fun r ↦ h2.self_apply_inverse r
    calc p ((b x).inverse q) = b x ((b x).inverse p) ((b x).inverse q) := by rw [e1]
      _ = b x ((b x).inverse q) ((b x).inverse p) := h1 _ _
      _ = q ((b x).inverse p) := by rw [e1]
  · rw [hGn, ← hn]; exact hnt
  · intro q hq hq0
    rw [hGn] at hq
    have e1 : b x₀ ((b x₀).inverse q) = q := hinv.self_apply_inverse q
    have h1 : b x₀ n ((b x₀).inverse q) = 0 := by rw [hL.symm, e1, hq]
    have h2 := hL.pos_of_orthogonal hnt h1 fun h ↦ hq0 (by rw [← e1, h, map_zero])
    rwa [e1] at h2

/-- **Uniqueness for a linear wave equation across a spacelike hypersurface.** Near `x₀`, `w` is C² and solves
`b^{ij} ∂_i ∂_j w + B^i ∂_i w + c w = 0`, `b` is a C¹ field of symmetric forms, `φ` is C¹, and `w = 0`, `dw = 0` on `{φ = 0}`. At `x₀`, `φ = 0`, `b` is
Lorentzian, `B` and `c` are continuous, and the `b`-gradient `n` of `φ` is timelike. Then `w = 0` near `x₀`, on both sides of `{φ = 0}`. -/
theorem linearWave_eventuallyEq_zero {b : V → V →L[ℝ] V →L[ℝ] ℝ} {B : V → V} {c w φ : V → ℝ} {x₀ n : V}
    (hb : ContDiffAt ℝ 1 b x₀) (hL : IsLorentzForm (b x₀)) (hs : ∀ᶠ x in 𝓝 x₀, ∀ v v', b x v v' = b x v' v)
    (hB : ContinuousAt B x₀) (hc : ContinuousAt c x₀)
    (hw : ContDiffAt ℝ 2 w x₀) (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0) (hn : b x₀ n = fderiv ℝ φ x₀) (hnt : b x₀ n n < 0)
    (heq : ∀ᶠ x in 𝓝 x₀, formTrace (b x) (fderiv ℝ (fderiv ℝ w) x) + fderiv ℝ w x (B x) + c x * w x = 0)
    (hdata : ∀ᶠ x in 𝓝 x₀, φ x = 0 → w x = 0 ∧ fderiv ℝ w x = 0) : w =ᶠ[𝓝 x₀] 0 := by
  refine eventuallyEq_zero_of_abs_formTrace_le (C := ‖B x₀‖ + 1 + (|c x₀| + 1)) hb hL hs hw hφ h0 hn hnt ?_ hdata
  filter_upwards [heq, hB.norm.eventually_lt_const (lt_add_one _), hc.abs.eventually_lt_const (lt_add_one _)] with x h1 h2 h3
  have h4 : formTrace (b x) (fderiv ℝ (fderiv ℝ w) x) = -(fderiv ℝ w x (B x) + c x * w x) := by linarith
  have h5 : |fderiv ℝ w x (B x)| ≤ ‖fderiv ℝ w x‖ * ‖B x‖ := (fderiv ℝ w x).le_opNorm _
  rw [h4, abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have a1 := norm_nonneg (fderiv ℝ w x)
  have a2 := abs_nonneg (w x)
  nlinarith [mul_le_mul_of_nonneg_left h2.le a1, mul_le_mul_of_nonneg_right h3.le a2, norm_nonneg (B x₀), abs_nonneg (c x₀),
    mul_nonneg a1 (abs_nonneg (c x₀)), mul_nonneg a2 (norm_nonneg (B x₀))]

/-- **The same with the coefficients `b^{ij}` given**, in the coordinates of any basis `e` of `V`: the symmetric matrix `b^{ij}` is C¹ near `x₀` and
of signature `(-, +, …, +)` at `x₀`, stated as for `Lorentz.IsLorentzForm`, and `b^{ij} ∂_i φ ∂_j φ < 0` at `x₀`. -/
theorem linearWave_eventuallyEq_zero_of_basis {ι : Type*} [Fintype ι] (e : Basis ι ℝ V) {b : ι → ι → V → ℝ} {B : ι → V → ℝ}
    {c w φ : V → ℝ} {x₀ : V} (hb : ∀ i j, ContDiffAt ℝ 1 (b i j) x₀) (hs : ∀ᶠ x in 𝓝 x₀, ∀ i j, b i j x = b j i x)
    (hL : ∃ τ : ι → ℝ, ∑ i, ∑ j, b i j x₀ * τ i * τ j < 0 ∧
      ∀ ξ : ι → ℝ, ∑ i, ∑ j, b i j x₀ * τ i * ξ j = 0 → ξ ≠ 0 → 0 < ∑ i, ∑ j, b i j x₀ * ξ i * ξ j)
    (hB : ∀ i, ContinuousAt (B i) x₀) (hc : ContinuousAt c x₀)
    (hw : ContDiffAt ℝ 2 w x₀) (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0)
    (htime : ∑ i, ∑ j, b i j x₀ * fderiv ℝ φ x₀ (e i) * fderiv ℝ φ x₀ (e j) < 0)
    (heq : ∀ᶠ x in 𝓝 x₀, ∑ i, ∑ j, b i j x * fderiv ℝ (fun y ↦ fderiv ℝ w y (e j)) x (e i) + ∑ i, B i x * fderiv ℝ w x (e i)
      + c x * w x = 0)
    (hdata : ∀ᶠ x in 𝓝 x₀, φ x = 0 → w x = 0 ∧ fderiv ℝ w x = 0) : w =ᶠ[𝓝 x₀] 0 := by
  let ev : V → (V →L[ℝ] ℝ) →L[ℝ] ℝ := fun v ↦ ContinuousLinearMap.apply ℝ ℝ v
  let G : V → (V →L[ℝ] ℝ) →L[ℝ] V := fun x ↦ ∑ i, ∑ j, b i j x • (ev (e j)).smulRight (e i)
  have hGa : ∀ x (p q : V →L[ℝ] ℝ), p (G x q) = ∑ i, ∑ j, b i j x * p (e i) * q (e j) := fun x p q ↦ by
    simp only [G, ev, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_sum, map_smul, smul_eq_mul,
      ContinuousLinearMap.apply_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hG : ContDiffAt ℝ 1 G x₀ := by
    refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ (hb i j).smul contDiffAt_const
  have hsG : ∀ᶠ x in 𝓝 x₀, ∀ p q : V →L[ℝ] ℝ, p (G x q) = q (G x p) := by
    filter_upwards [hs] with x hx p q
    rw [hGa, hGa, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hx j i]; ring
  -- a covector from its components
  have hco : ∀ ξ : ι → ℝ, ∃ p : V →L[ℝ] ℝ, ∀ i, p (e i) = ξ i := fun ξ ↦
    ⟨LinearMap.toContinuousLinearMap (e.constr ℝ ξ), fun i ↦ by
      rw [LinearMap.coe_toContinuousLinearMap', e.constr_basis]⟩
  have hL' : ∀ q : V →L[ℝ] ℝ, q (G x₀ (fderiv ℝ φ x₀)) = 0 → q ≠ 0 → 0 < q (G x₀ q) := by
    obtain ⟨τ, h1, h2⟩ := hL
    obtain ⟨t, ht⟩ := hco τ
    let L : (V →L[ℝ] ℝ) →ₗ[ℝ] (V →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun p q ↦ p (G x₀ q)) (by simp) (by simp) (by simp) (by simp)
    intro q hq hq0
    refine Metric.pos_of_orthogonal_of_neg L (fun p q ↦ hsG.self_of_nhds p q) (t := t) (fun q hq hq0 ↦ ?_)
      (u := fderiv ℝ φ x₀) (by change fderiv ℝ φ x₀ (G x₀ _) < 0; rw [hGa]; exact htime)
      (by change fderiv ℝ φ x₀ (G x₀ q) = 0; rw [hsG.self_of_nhds]; exact hq) hq0
    change 0 < q (G x₀ q)
    rw [hGa]
    refine h2 (fun i ↦ q (e i)) ?_ fun h ↦ hq0 ?_
    · have : t (G x₀ q) = 0 := hq
      simpa [hGa, ht] using this
    · exact ContinuousLinearMap.coe_injective (e.ext fun i ↦ by simpa using congrFun h i)
  have htr : ∀ x (T : V →L[ℝ] V →L[ℝ] ℝ), WaveUniqueness.traceL V (G x ∘L T) = ∑ i, ∑ j, b i j x * T (e i) (e j) := fun x T ↦ by
    have : G x ∘L T = ∑ i, ∑ j, b i j x • (T.flip (e j)).smulRight (e i) := by
      ext v; simp [G, ev]
    rw [this]
    simp [map_sum]
  set K : ℝ := ∑ i, (|B i x₀| + 1) * ‖e i‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ by positivity
  refine WaveUniqueness.eventuallyEq_zero_of_abs_trace_le (C := K + (|c x₀| + 1)) hG hsG hw hφ h0 (by rw [hGa]; exact htime) hL' ?_ hdata
  have hB' : ∀ᶠ x in 𝓝 x₀, ∀ i, |B i x| < |B i x₀| + 1 := eventually_all.2 fun i ↦ (hB i).abs.eventually_lt_const (lt_add_one _)
  filter_upwards [heq, hB', hc.abs.eventually_lt_const (lt_add_one _), hw.eventually (by simp)] with x h1 h2 h3 h4
  have hd : DifferentiableAt ℝ (fderiv ℝ w) x := (h4.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h5 : ∀ i j, fderiv ℝ (fun y ↦ fderiv ℝ w y (e j)) x (e i) = fderiv ℝ (fderiv ℝ w) x (e i) (e j) := fun i j ↦ by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  simp only [h5] at h1
  rw [htr, show ∑ i, ∑ j, b i j x * fderiv ℝ (fderiv ℝ w) x (e i) (e j) = -(∑ i, B i x * fderiv ℝ w x (e i) + c x * w x) by
    linarith, abs_neg]
  have h6 : |∑ i, B i x * fderiv ℝ w x (e i)| ≤ K * ‖fderiv ℝ w x‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hK, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul, mul_assoc, mul_comm ‖e i‖]
    exact mul_le_mul (h2 i).le ((fderiv ℝ w x).le_opNorm _) (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have a1 := norm_nonneg (fderiv ℝ w x)
  have a2 := abs_nonneg (w x)
  nlinarith [mul_le_mul_of_nonneg_right h3.le a2, mul_nonneg a1 (abs_nonneg (c x₀)), mul_nonneg a2 hK0]

namespace Quasilinear

/-- **Local uniqueness across a spacelike hypersurface for `g^{μν}(u, du) ∂_μ ∂_ν u = F(u, du)`**, `g` of class C¹ and `F` locally Lipschitz: the
difference `w` of two solutions satisfies `|g^{μν}(u₁, du₁) ∂_μ ∂_ν w| ≤ C (|dw| + |w|)` near `x₀`. -/
theorem uniqueNear {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ}
    (hg : ContDiff ℝ 1 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hF : LocallyLipschitz (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2)) :
    UniqueNear g F := by
  intro W u₁ u₂ f h₁ h₂ hf hdata x₀ hx₀ hf0 ⟨n, hnt, hn⟩
  have hW : (W : Set V) ∈ 𝓝 x₀ := W.isOpen.mem_nhds hx₀
  have s₁ : ContDiffAt ℝ ∞ u₁ x₀ := h₁.contDiffOn.contDiffAt hW
  have s₂ : ContDiffAt ℝ ∞ u₂ x₀ := h₂.contDiffOn.contDiffAt hW
  have d₁ : ContDiffAt ℝ 1 (fderiv ℝ u₁) x₀ := s₁.fderiv_right (by norm_cast)
  have d₂ : ContDiffAt ℝ 1 (fderiv ℝ u₂) x₀ := s₂.fderiv_right (by norm_cast)
  have j₁ : ContDiffAt ℝ 1 (fun x ↦ (u₁ x, fderiv ℝ u₁ x)) x₀ := (s₁.of_le (by norm_cast)).prodMk d₁
  have j₂ : ContDiffAt ℝ 1 (fun x ↦ (u₂ x, fderiv ℝ u₂ x)) x₀ := (s₂.of_le (by norm_cast)).prodMk d₂
  have hj : (u₂ x₀, fderiv ℝ u₂ x₀) = (u₁ x₀, fderiv ℝ u₁ x₀) := by rw [(hdata x₀ hx₀ hf0).1, (hdata x₀ hx₀ hf0).2]
  have hb : ContDiffAt ℝ 1 (field g u₁) x₀ := hg.contDiffAt.comp x₀ j₁
  have hw : ContDiffAt ℝ 2 (fun x ↦ u₁ x - u₂ x) x₀ := (s₁.sub s₂).of_le (by norm_cast)
  -- `g⁻¹` and `F` are Lipschitz near the common value at `x₀`
  obtain ⟨K₁, t₁, ht₁, hK₁⟩ : ∃ K, ∃ t ∈ 𝓝 (u₁ x₀, fderiv ℝ u₁ x₀), LipschitzOnWith K
      (fun p : ℝ × (V →L[ℝ] ℝ) ↦ (g p.1 p.2).inverse) t :=
    ContDiffAt.exists_lipschitzOnWith (((h₁.lorentz x₀ hx₀).isInvertible.contDiffAt_map_inverse (n := 1)).comp
      (u₁ x₀, fderiv ℝ u₁ x₀) hg.contDiffAt)
  obtain ⟨K₂, t₂, ht₂, hK₂⟩ := hF (u₁ x₀, fderiv ℝ u₁ x₀)
  have m₁ := j₁.continuousAt.eventually (inter_mem ht₁ ht₂)
  have m₂ : ∀ᶠ x in 𝓝 x₀, (u₂ x, fderiv ℝ u₂ x) ∈ t₁ ∩ t₂ := j₂.continuousAt.eventually (by
    change _ ∈ 𝓝 (u₂ x₀, fderiv ℝ u₂ x₀)
    rw [hj]; exact inter_mem ht₁ ht₂)
  have hD : ContinuousAt (fderiv ℝ (fderiv ℝ u₂)) x₀ := (d₂.fderiv_right (m := 0) (by norm_num)).continuousAt
  set A := ‖fderiv ℝ (fderiv ℝ u₂) x₀‖ + 1
  set τ := ‖WaveUniqueness.traceL V‖
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ W ∧ fderiv ℝ (fun x ↦ u₁ x - u₂ x) =ᶠ[𝓝 x] fun x ↦ fderiv ℝ u₁ x - fderiv ℝ u₂ x := by
    have : ∀ᶠ x in 𝓝 x₀, x ∈ W := hW
    filter_upwards [this] with x hx
    refine ⟨hx, eventuallyEq_of_mem (W.isOpen.mem_nhds hx) fun y hy ↦ ?_⟩
    exact fderiv_fun_sub ((h₁.contDiffOn.contDiffAt (W.isOpen.mem_nhds hy)).differentiableAt (by simp))
      ((h₂.contDiffOn.contDiffAt (W.isOpen.mem_nhds hy)).differentiableAt (by simp))
  have key : (fun x ↦ u₁ x - u₂ x) =ᶠ[𝓝 x₀] 0 := by
    refine eventuallyEq_zero_of_abs_formTrace_le (C := K₂ + τ * (K₁ * A)) hb (h₁.lorentz x₀ hx₀) ?_ hw
      ((hf.contDiffAt hW).of_le (by norm_cast)) hf0 hn hnt ?_ ?_
    · filter_upwards [hev] with x hx using (h₁.lorentz x hx.1).symm
    · filter_upwards [hev, m₁, m₂, hD.norm.eventually_lt_const (lt_add_one _)] with x hx p₁ p₂ hA
      have e1 := h₁.equation x hx.1
      have e2 := h₂.equation x hx.1
      have c₁ : DifferentiableAt ℝ (fderiv ℝ u₁) x := ((h₁.contDiffOn.contDiffAt (W.isOpen.mem_nhds hx.1)).fderiv_right
        (m := 1) (by norm_cast)).differentiableAt one_ne_zero
      have c₂ : DifferentiableAt ℝ (fderiv ℝ u₂) x := ((h₂.contDiffOn.contDiffAt (W.isOpen.mem_nhds hx.1)).fderiv_right
        (m := 1) (by norm_cast)).differentiableAt one_ne_zero
      have e3 : fderiv ℝ (fderiv ℝ fun x ↦ u₁ x - u₂ x) x = fderiv ℝ (fderiv ℝ u₁) x - fderiv ℝ (fderiv ℝ u₂) x := by
        rw [hx.2.fderiv_eq, fderiv_fun_sub c₁ c₂]
      rw [e3, hx.2.eq_of_nhds, formTrace_sub, e1]
      set z := ‖fderiv ℝ u₁ x - fderiv ℝ u₂ x‖ + |u₁ x - u₂ x|
      have hz : dist (u₁ x, fderiv ℝ u₁ x) (u₂ x, fderiv ℝ u₂ x) ≤ z := by
        rw [dist_eq_norm, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs]
        exact max_le (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))
      have b1 : |F (u₁ x) (fderiv ℝ u₁ x) - F (u₂ x) (fderiv ℝ u₂ x)| ≤ K₂ * z :=
        (hK₂.dist_le_mul _ p₁.2 _ p₂.2).trans (by gcongr)
      have b2 : ‖(field g u₁ x).inverse - (field g u₂ x).inverse‖ ≤ K₁ * z := by
        rw [← dist_eq_norm]
        exact (hK₁.dist_le_mul _ p₁.1 _ p₂.1).trans (by gcongr)
      have b3 : |formTrace (field g u₁ x) (fderiv ℝ (fderiv ℝ u₂) x) - formTrace (field g u₂ x) (fderiv ℝ (fderiv ℝ u₂) x)| ≤
          τ * (K₁ * z * A) := by
        rw [formTrace_eq_traceL, formTrace_eq_traceL, ← map_sub, ← ContinuousLinearMap.sub_comp]
        refine ((WaveUniqueness.traceL V).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
      rw [e2] at b3
      calc |F (u₁ x) (fderiv ℝ u₁ x) - formTrace (field g u₁ x) (fderiv ℝ (fderiv ℝ u₂) x)|
          = |(F (u₁ x) (fderiv ℝ u₁ x) - F (u₂ x) (fderiv ℝ u₂ x))
              - (formTrace (field g u₁ x) (fderiv ℝ (fderiv ℝ u₂) x) - F (u₂ x) (fderiv ℝ u₂ x))| := by congr 1; ring
        _ ≤ K₂ * z + τ * (K₁ * z * A) := (abs_sub _ _).trans (add_le_add b1 b3)
        _ = (K₂ + τ * (K₁ * A)) * z := by ring
    · filter_upwards [hev] with x hx hfx
      rw [hx.2.eq_of_nhds, (hdata x hx.1 hfx).1, (hdata x hx.1 hfx).2]
      simp
  filter_upwards [key] with x hx
  exact sub_eq_zero.1 hx

variable (V) in
/-- **The local uniqueness theorem that the proof of ERS Prop. 4.63 cites** (`ghd_02_19.tex:843`, Sogge), in its form near one point. -/
theorem smoothUniqueNear : SmoothUniqueNear V := fun _ _ hg hF ↦
  uniqueNear (hg.of_le (by norm_cast)) (hF.of_le (by norm_cast) : ContDiff ℝ 1 _).locallyLipschitz

end Quasilinear

end Lorentz
