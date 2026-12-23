import Lorentz.QuasilinearEquation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The hodograph map `Ψ` of the Born–Infeld scalar in 1+1 dimensions

Programme target T-loc-born-infeld-solution (`programme/roadmap.toml`; layer 3, model `quasilinear`).
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/labeled/ghd_02_19.tex` (same line numbers as `legacy/orig`).

* **`erslem:nec_cond`** — Lemma 3.23, `:304–307`: `Lorentz.Quasilinear.BornInfeld.IsProfile.ers_lemma_3_23`; « although not sufficient »:
  `Lorentz.Quasilinear.BornInfeld.ers_lemma_3_23_not_sufficient` (`Examples`).
* **`erslem:sep_lemma`** — Lemma 3.32, `:380–383`: `Lorentz.Quasilinear.BornInfeld.IsProfile.ers_lemma_3_32`.

> A necessary (although not sufficient) condition for $\Psi:V \rightarrow U$ to be a diffeomorphism is that either $ \Phi_1'(\rho)^2
> \Phi_2'(\sigma)^2 <1$ throughout $V$ or $ \Phi_1'(\rho)^2 \Phi_2'(\sigma)^2 >1$ throughout $V$.
> (Lemma 3.23)

> Let $p,\,q$ be distinct points such that $\Psi(p)=\Psi(q)$. Then the straight line connecting $p,q$ in the $(\rho,\sigma)$ plane is spacelike
> w.r.t. $\hat{m}$ in the subluminal case and timelike in the superluminal case.
> (Lemma 3.32)

Of Theorem 3.35 the map is here, `IsProfile.isDiffeoOn_top` and `IsProfile.exists_diffeomorph`; the theorem is in `Solution`.

* `hodograph Φ₁ Φ₂` is `Ψ` ((3.18)–(3.20)); `IsProfile Φ₁ Φ₂`: both smooth, with the integrals of (3.19) and (3.20) convergent.
* `IsProfile.det_fderiv_hodograph` is (3.24); `IsProfile.hodograph_eq_iff` is (3.33); `IsProfile.delta_mul_pos` is (3.34).
* `IsProfile.isDiffeoOn_of_injOn`: where `Ψ` is injective and `Φ₁'² Φ₂'² ≠ 1`, it is a diffeomorphism onto an open set.

## Hypothesis checklist

| paper | here |
|---|---|
| `Φ₁`, `Φ₂` smooth on `ℝ` | ✓ C^∞ |
| the integrals in (3.19), (3.20) converge | ✓ `(Φ₁')²` integrable on every `[ρ, ∞)`, `(Φ₂')²` on every `(-∞, σ]`; for these functions the same as the existence of the limits (`integrableOn_Ioi_iff_tendsto`, `integrableOn_Iic_iff_tendsto`) |
| 3.23: `V` connected and open | ⚠ weakened: preconnected |
| 3.35: the integrals converge also for `ρ → -∞` and `σ → ∞` | ⚠ weakened: not used. `IsProfile.of_integrable` gives `IsProfile` from it |
| `Ψ : V → U` a diffeomorphism | ✓ `IsDiffeoOn`: `V`, `U` open, a C^∞ inverse on `U` |
| 3.32: `m̂ = c dρ dσ`, `c = 1` or `c = -1` | ⚠ weakened: every `c > 0`, every `c < 0` |

## SCOPE (disclosed)

* 3.32: the straight line from `p` to `q` has the constant tangent `q - p`, and `m̂` has constant coefficients: the statement is the sign of
  `m̂(q - p, q - p)`.
* `:290` says that `Φ₁'` and `Φ₂'` « decay at infinity fast enough to ensure that the integrals converge »: only the convergence is asked here. The proof of 3.35
  (`:423`) uses that `Φ₁'` tends to `0` at `±∞`, a decay that the convergence alone does not give; it is not needed, the integral in `F(ρ; η)` being
  between `0` and `∫_{-∞}^η Φ₂'²`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

namespace BornInfeld

/-! ### Diffeomorphisms between open sets -/

/-- **`f : V → U` is a (smooth) diffeomorphism** of the open set `V` onto the open set `U`: `f` is smooth on `V`, and some
`h`, smooth on `U`, is its inverse. Of `f` only the values on `V` count. -/
def IsDiffeoOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (V : Opens E) (U : Opens F) : Prop :=
  ContDiffOn ℝ ∞ f V ∧ MapsTo f V U ∧
    ∃ h : F → E, ContDiffOn ℝ ∞ h U ∧ MapsTo h U V ∧ LeftInvOn h f V ∧ RightInvOn h f U

theorem IsDiffeoOn.injOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {V : Opens E} {U : Opens F} (h : IsDiffeoOn f V U) : InjOn f V := by
  obtain ⟨-, -, k, -, -, hl, -⟩ := h
  exact hl.injOn

theorem IsDiffeoOn.image_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {V : Opens E} {U : Opens F} (h : IsDiffeoOn f V U) : f '' V = U := by
  obtain ⟨-, hm, k, -, hk, -, hr⟩ := h
  exact (hm.image_subset).antisymm fun y hy ↦ ⟨k y, hk hy, hr hy⟩

/-- An injective smooth map with invertible differential is a diffeomorphism onto its image, an open set. -/
theorem isDiffeoOn_of_injOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nonempty E] {f : E → F} {V : Opens E} (hf : ContDiffOn ℝ ∞ f V) (hi : InjOn f V)
    (hd : ∀ x ∈ V, ∃ L : E ≃L[ℝ] F, HasFDerivAt f (L : E →L[ℝ] F) x) :
    ∃ U : Opens F, IsDiffeoOn f V U := by
  have hc : ∀ x ∈ V, ContDiffAt ℝ ∞ f x := fun x hx ↦ hf.contDiffAt (V.isOpen.mem_nhds hx)
  have ho : IsOpenMap ((V : Set E).restrict f) := by
    refine isOpenMap_iff_nhds_le.2 fun x ↦ ?_
    obtain ⟨L, hL⟩ := hd x x.2
    have h1 := ((hc x x.2).hasStrictFDerivAt' hL (by simp)).map_nhds_eq_of_equiv
    rw [show (V : Set E).restrict f = f ∘ Subtype.val from rfl, ← Filter.map_map, map_nhds_subtype_coe_eq_nhds x.2
      (V.isOpen.mem_nhds x.2), h1]
    rfl
  let e : OpenPartialHomeomorph E F := OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f V)
    hf.continuousOn ho V.isOpen
  refine ⟨⟨f '' V, e.open_target⟩, hf, mapsTo_image f V, e.symm, fun y hy ↦ ?_, e.symm.mapsTo, e.leftInvOn, e.rightInvOn⟩
  obtain ⟨L, hL⟩ := hd (e.symm y) (e.map_target hy)
  exact (e.contDiffAt_symm hy hL (hc _ (e.map_target hy))).contDiffWithinAt

/-! ### The map `Ψ` -/

/-- **The profiles**: `Φ₁`, `Φ₂` smooth, with convergent integrals in (3.19) and (3.20) (`ghd_02_19.tex:281–290`). -/
structure IsProfile (Φ₁ Φ₂ : ℝ → ℝ) : Prop where
  smooth₁ : ContDiff ℝ ∞ Φ₁
  smooth₂ : ContDiff ℝ ∞ Φ₂
  conv₁ : ∀ ρ, IntegrableOn (fun x ↦ deriv Φ₁ x ^ 2) (Ioi ρ)
  conv₂ : ∀ σ, IntegrableOn (fun x ↦ deriv Φ₂ x ^ 2) (Iic σ)

/-- **`Ψ(ρ, σ) = (ξ, η) = (ρ - ∫_{-∞}^σ Φ₂'(x)² dx, σ + ∫_ρ^∞ Φ₁'(x)² dx)`** (`ghd_02_19.tex:276–289`). -/
def hodograph (Φ₁ Φ₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - ∫ x in Iic p.2, deriv Φ₂ x ^ 2, p.2 + ∫ x in Ioi p.1, deriv Φ₁ x ^ 2)

/-- The flat form **`m̂ = c dρ dσ`** (`ghd_02_19.tex:368`), `dρ dσ` the symmetric product: `m̂(v, v) = c v_ρ v_σ`. -/
def mhat (c : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (c / 2) • ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (.fst ℝ ℝ ℝ) (.snd ℝ ℝ ℝ) +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (.snd ℝ ℝ ℝ) (.fst ℝ ℝ ℝ))

@[simp] theorem mhat_apply (c : ℝ) (v w : ℝ × ℝ) : mhat c v w = c / 2 * (v.1 * w.2 + v.2 * w.1) := by
  simp [mhat]
  ring

theorem mhat_self (c : ℝ) (v : ℝ × ℝ) : mhat c v v = c * (v.1 * v.2) := by rw [mhat_apply]; ring

/-- `m̂` is a Lorentzian form for every `c ≠ 0`. -/
theorem mhat_isLorentzForm {c : ℝ} (hc : c ≠ 0) : IsLorentzForm (mhat c) := by
  have h2 := mul_self_pos.2 hc
  refine ⟨fun v w ↦ by simp only [mhat_apply]; ring, (1, -c), by rw [mhat_self]; linarith, fun v hv hv0 ↦ ?_⟩
  rw [mhat_apply] at hv
  have h1 : v.2 = c * v.1 := by
    have h3 : c / 2 * (v.2 - c * v.1) = 0 := by linear_combination hv
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (by simpa using hc)
    · linarith
  have h4 : v.1 ≠ 0 := fun h ↦ hv0 (Prod.ext h (by rw [h1, h, mul_zero]; rfl))
  rw [mhat_self, h1]
  have := mul_pos h2 (mul_self_pos.2 h4)
  linarith

/-- The matrix `((1, -b²), (-a², 1))`, the differential of `Ψ` for `a = Φ₁'(ρ)`, `b = Φ₂'(σ)`. -/
def jac (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ - (b ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ - (a ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp] theorem jac_apply (a b : ℝ) (v : ℝ × ℝ) : jac a b v = (v.1 - b ^ 2 * v.2, v.2 - a ^ 2 * v.1) := by
  simp [jac]

theorem det_jac (a b : ℝ) : (jac a b).det = 1 - a ^ 2 * b ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

/-- `jac a b` is invertible for `a² b² ≠ 1`. -/
def jacEquiv {a b : ℝ} (h : 1 - a ^ 2 * b ^ 2 ≠ 0) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  ContinuousLinearEquiv.equivOfInverse (jac a b)
    ((1 - a ^ 2 * b ^ 2)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ + (b ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ + (a ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ))
    (fun v ↦ by ext <;> simp <;> field_simp <;> ring) (fun v ↦ by ext <;> simp <;> field_simp <;> ring)

@[simp] theorem coe_jacEquiv {a b : ℝ} (h : 1 - a ^ 2 * b ^ 2 ≠ 0) : (jacEquiv h : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) = jac a b := rfl

section Profile

variable {Φ₁ Φ₂ : ℝ → ℝ}

/-- **"The integrals converge"** for a smooth `Φ`: the function `(Φ')²` being nonnegative, the improper integral
`lim_{r → -∞} ∫_r^σ Φ'²` exists if and only if `(Φ')²` is integrable on `(-∞, σ]`. -/
theorem integrableOn_Iic_iff_tendsto {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (σ : ℝ) :
    IntegrableOn (fun x ↦ deriv Φ x ^ 2) (Iic σ) ↔ ∃ I, Tendsto (fun r ↦ ∫ x in r..σ, deriv Φ x ^ 2) atBot (𝓝 I) := by
  have hc : Continuous fun x ↦ deriv Φ x ^ 2 := (hΦ.continuous_deriv (by simp)).pow 2
  refine ⟨fun h ↦ ⟨_, intervalIntegral_tendsto_integral_Iic σ h tendsto_id⟩, fun ⟨I, h⟩ ↦ ?_⟩
  refine integrableOn_Iic_of_intervalIntegral_norm_tendsto I σ (fun i ↦ (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
    tendsto_id (h.congr fun r ↦ ?_)
  simp

/-- The same at `+∞`. -/
theorem integrableOn_Ioi_iff_tendsto {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (ρ : ℝ) :
    IntegrableOn (fun x ↦ deriv Φ x ^ 2) (Ioi ρ) ↔ ∃ I, Tendsto (fun r ↦ ∫ x in ρ..r, deriv Φ x ^ 2) atTop (𝓝 I) := by
  have hc : Continuous fun x ↦ deriv Φ x ^ 2 := (hΦ.continuous_deriv (by simp)).pow 2
  refine ⟨fun h ↦ ⟨_, intervalIntegral_tendsto_integral_Ioi ρ h tendsto_id⟩, fun ⟨I, h⟩ ↦ ?_⟩
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto I ρ (fun i ↦ (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
    tendsto_id (h.congr fun r ↦ ?_)
  simp

/-- The hypothesis of Theorem 3.35 on the integrals contains that of (3.19), (3.20). -/
theorem IsProfile.of_integrable (h₁ : ContDiff ℝ ∞ Φ₁) (h₂ : ContDiff ℝ ∞ Φ₂) (i₁ : Integrable fun x ↦ deriv Φ₁ x ^ 2)
    (i₂ : Integrable fun x ↦ deriv Φ₂ x ^ 2) : IsProfile Φ₁ Φ₂ :=
  ⟨h₁, h₂, fun _ ↦ i₁.integrableOn, fun _ ↦ i₂.integrableOn⟩

namespace IsProfile

variable (h : IsProfile Φ₁ Φ₂)
include h

theorem contDiff_deriv₁ : ContDiff ℝ ∞ (deriv Φ₁) := (contDiff_infty_iff_deriv.1 h.smooth₁).2

theorem contDiff_deriv₂ : ContDiff ℝ ∞ (deriv Φ₂) := (contDiff_infty_iff_deriv.1 h.smooth₂).2

theorem hasDerivAt₁ (x : ℝ) : HasDerivAt Φ₁ (deriv Φ₁ x) x := (h.smooth₁.differentiable (by simp) x).hasDerivAt

theorem hasDerivAt₂ (x : ℝ) : HasDerivAt Φ₂ (deriv Φ₂ x) x := (h.smooth₂.differentiable (by simp) x).hasDerivAt

theorem hasDerivAt_integral₂ (σ : ℝ) : HasDerivAt (fun s ↦ ∫ x in Iic s, deriv Φ₂ x ^ 2) (deriv Φ₂ σ ^ 2) σ := by
  have hc : Continuous fun x ↦ deriv Φ₂ x ^ 2 := h.contDiff_deriv₂.continuous.pow 2
  have e : (fun s ↦ ∫ x in Iic s, deriv Φ₂ x ^ 2) =
      fun s ↦ (∫ x in Iic (0 : ℝ), deriv Φ₂ x ^ 2) + ∫ x in (0 : ℝ)..s, deriv Φ₂ x ^ 2 := by
    funext s
    rw [← intervalIntegral.integral_Iic_sub_Iic (h.conv₂ 0) (h.conv₂ s)]
    ring
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _)
    hc.continuousAt).const_add _

theorem hasDerivAt_integral₁ (ρ : ℝ) : HasDerivAt (fun r ↦ ∫ x in Ioi r, deriv Φ₁ x ^ 2) (-deriv Φ₁ ρ ^ 2) ρ := by
  have hc : Continuous fun x ↦ deriv Φ₁ x ^ 2 := h.contDiff_deriv₁.continuous.pow 2
  have e : (fun r ↦ ∫ x in Ioi r, deriv Φ₁ x ^ 2) =
      fun r ↦ (∫ x in Ioi (0 : ℝ), deriv Φ₁ x ^ 2) - ∫ x in (0 : ℝ)..r, deriv Φ₁ x ^ 2 := by
    funext s
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (h.conv₁ 0) (h.conv₁ s)]
    ring
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _)
    hc.continuousAt).const_sub _

/-- **The differential of `Ψ`.** -/
theorem hasFDerivAt_hodograph (p : ℝ × ℝ) :
    HasFDerivAt (hodograph Φ₁ Φ₂) (jac (deriv Φ₁ p.1) (deriv Φ₂ p.2)) p := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sub
    ((h.hasDerivAt_integral₂ p.2).comp_hasFDerivAt p hasFDerivAt_snd)
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).add
    ((h.hasDerivAt_integral₁ p.1).comp_hasFDerivAt p hasFDerivAt_fst)
  refine (h1.prodMk h2).congr_fderiv ?_
  ext <;> simp

theorem contDiff_hodograph : ContDiff ℝ ∞ (hodograph Φ₁ Φ₂) := by
  have h1 : ContDiff ℝ ∞ fun r ↦ ∫ x in Ioi r, deriv Φ₁ x ^ 2 :=
    contDiff_infty_iff_deriv.2 ⟨fun x ↦ (h.hasDerivAt_integral₁ x).differentiableAt, by
      rw [funext fun x ↦ (h.hasDerivAt_integral₁ x).deriv]; exact (h.contDiff_deriv₁.pow 2).neg⟩
  have h2 : ContDiff ℝ ∞ fun s ↦ ∫ x in Iic s, deriv Φ₂ x ^ 2 :=
    contDiff_infty_iff_deriv.2 ⟨fun x ↦ (h.hasDerivAt_integral₂ x).differentiableAt, by
      rw [funext fun x ↦ (h.hasDerivAt_integral₂ x).deriv]; exact h.contDiff_deriv₂.pow 2⟩
  exact (contDiff_fst.sub (h2.comp contDiff_snd)).prodMk (contDiff_snd.add (h1.comp contDiff_fst))

/-- **(3.24), the Jacobian of `Ψ`** (`ghd_02_19.tex:309–313`): `det ∂(ξ, η)/∂(ρ, σ) = 1 - Φ₁'(ρ)² Φ₂'(σ)²`. -/
theorem det_fderiv_hodograph (p : ℝ × ℝ) :
    (fderiv ℝ (hodograph Φ₁ Φ₂) p).det = 1 - deriv Φ₁ p.1 ^ 2 * deriv Φ₂ p.2 ^ 2 := by
  rw [(h.hasFDerivAt_hodograph p).fderiv, det_jac]

theorem continuous_prod_sq : Continuous fun p : ℝ × ℝ ↦ deriv Φ₁ p.1 ^ 2 * deriv Φ₂ p.2 ^ 2 :=
  ((h.contDiff_deriv₁.continuous.comp continuous_fst).pow 2).mul ((h.contDiff_deriv₂.continuous.comp continuous_snd).pow 2)

/-- Where `Ψ` is a diffeomorphism its Jacobian does not vanish. -/
theorem jacobian_ne_zero {V U : Opens (ℝ × ℝ)} (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) {p : ℝ × ℝ} (hp : p ∈ V) :
    1 - deriv Φ₁ p.1 ^ 2 * deriv Φ₂ p.2 ^ 2 ≠ 0 := by
  obtain ⟨-, hm, k, hk, -, hl, -⟩ := hd
  have h1 := ((hk.contDiffAt (U.isOpen.mem_nhds (hm hp))).differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.comp p (h.hasFDerivAt_hodograph p)
  have h3 : HasFDerivAt (k ∘ hodograph Φ₁ Φ₂) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    (hasFDerivAt_id p).congr_of_eventuallyEq (eventuallyEq_of_mem (V.isOpen.mem_nhds hp) fun q hq ↦ hl hq)
  have h4 := congrArg ContinuousLinearMap.det (h2.unique h3)
  rw [← det_jac]
  intro h0
  have h5 : (fderiv ℝ k (hodograph Φ₁ Φ₂ p) ∘L jac (deriv Φ₁ p.1) (deriv Φ₂ p.2)).det =
      (fderiv ℝ k (hodograph Φ₁ Φ₂ p)).det * (jac (deriv Φ₁ p.1) (deriv Φ₂ p.2)).det := LinearMap.det_comp _ _
  rw [h5, h0, mul_zero] at h4
  have h6 : (ContinuousLinearMap.id ℝ (ℝ × ℝ)).det = 1 := LinearMap.det_id
  exact zero_ne_one (h4.trans h6)

/-- An injective `Ψ|_V` with non-vanishing Jacobian is a diffeomorphism onto its image. -/
theorem isDiffeoOn_of_injOn {V : Opens (ℝ × ℝ)} (hi : InjOn (hodograph Φ₁ Φ₂) V)
    (hj : ∀ p ∈ V, deriv Φ₁ p.1 ^ 2 * deriv Φ₂ p.2 ^ 2 ≠ 1) : ∃ U, IsDiffeoOn (hodograph Φ₁ Φ₂) V U :=
  BornInfeld.isDiffeoOn_of_injOn h.contDiff_hodograph.contDiffOn hi fun p hp ↦
    ⟨jacEquiv (sub_ne_zero.2 (hj p hp).symm), h.hasFDerivAt_hodograph p⟩

/-- **ERS Lemma 3.23, the necessary condition** (`ghd_02_19.tex:304–306`). -/
theorem ers_lemma_3_23 {V U : Opens (ℝ × ℝ)} (hV : IsPreconnected (V : Set (ℝ × ℝ)))
    (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) :
    (∀ p ∈ V, deriv Φ₁ p.1 ^ 2 * deriv Φ₂ p.2 ^ 2 < 1) ∨ ∀ p ∈ V, 1 < deriv Φ₁ p.1 ^ 2 * deriv Φ₂ p.2 ^ 2 := by
  by_contra! hn
  obtain ⟨⟨p, hp, h1⟩, q, hq, h2⟩ := hn
  obtain ⟨r, hr, h3⟩ := hV.intermediate_value hq hp h.continuous_prod_sq.continuousOn ⟨h2, h1⟩
  exact h.jacobian_ne_zero hd hr (by rw [sub_eq_zero]; exact h3.symm)

/-! ### Two preimages of one point -/

/-- **(3.33)** (`ghd_02_19.tex:388`): `δρ = ∫_{σ₁}^{σ₂} Φ₂'²`, `δσ = ∫_{ρ₁}^{ρ₂} Φ₁'²`. -/
theorem hodograph_eq_iff (p q : ℝ × ℝ) : hodograph Φ₁ Φ₂ p = hodograph Φ₁ Φ₂ q ↔
    q.1 - p.1 = ∫ x in p.2..q.2, deriv Φ₂ x ^ 2 ∧ q.2 - p.2 = ∫ x in p.1..q.1, deriv Φ₁ x ^ 2 := by
  rw [← intervalIntegral.integral_Iic_sub_Iic (h.conv₂ _) (h.conv₂ _),
    ← intervalIntegral.integral_Ioi_sub_Ioi' (h.conv₁ _) (h.conv₁ _), Prod.ext_iff]
  simp only [hodograph]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **(3.34)** (`ghd_02_19.tex:393`): `δρ δσ > 0`. -/
theorem delta_mul_pos {p q : ℝ × ℝ} (hpq : p ≠ q) (he : hodograph Φ₁ Φ₂ p = hodograph Φ₁ Φ₂ q) :
    0 < (q.1 - p.1) * (q.2 - p.2) := by
  wlog hle : p.2 ≤ q.2 generalizing p q
  · have := this hpq.symm he.symm (le_of_not_ge hle)
    linarith
  obtain ⟨h1, h2⟩ := (h.hodograph_eq_iff p q).1 he
  have h3 : 0 ≤ q.1 - p.1 := by
    rw [h1]; exact intervalIntegral.integral_nonneg hle fun _ _ ↦ sq_nonneg _
  have h4 : q.2 - p.2 ≠ 0 := fun h0 ↦ hpq (by
    rw [show q.2 = p.2 by linarith, intervalIntegral.integral_same] at h1
    exact Prod.ext (by linarith) (by linarith))
  have h5 : q.1 - p.1 ≠ 0 := fun h0 ↦ h4 (by
    rw [h2, show q.1 = p.1 by linarith, intervalIntegral.integral_same])
  exact mul_pos (lt_of_le_of_ne h3 h5.symm) (lt_of_le_of_ne (by linarith) h4.symm)

/-- **ERS Lemma 3.32** (`ghd_02_19.tex:380–382`): the straight line between two preimages of one point, of tangent `q - p`,
is spacelike for `m̂ = c dρ dσ` when `c > 0`, the subluminal case, and timelike when `c < 0`, the superluminal case. -/
theorem ers_lemma_3_32 {p q : ℝ × ℝ} (hpq : p ≠ q) (he : hodograph Φ₁ Φ₂ p = hodograph Φ₁ Φ₂ q) {c : ℝ} :
    (0 < c → 0 < mhat c (q - p) (q - p)) ∧ (c < 0 → mhat c (q - p) (q - p) < 0) := by
  have h1 := h.delta_mul_pos hpq he
  rw [mhat_self]
  exact ⟨fun hc ↦ mul_pos hc h1, fun hc ↦ mul_neg_of_neg_of_pos hc h1⟩

/-! ### The global diffeomorphism -/

/-- `F(ρ; η) = ρ - ∫_{-∞}^{σ_η(ρ)} Φ₂'²`, `σ_η(ρ) = η - ∫_ρ^∞ Φ₁'²`: its derivative, (3.38). -/
theorem hasDerivAt_reduced (η ρ : ℝ) :
    HasDerivAt (fun r ↦ r - ∫ x in Iic (η - ∫ x in Ioi r, deriv Φ₁ x ^ 2), deriv Φ₂ x ^ 2)
      (1 - deriv Φ₁ ρ ^ 2 * deriv Φ₂ (η - ∫ x in Ioi ρ, deriv Φ₁ x ^ 2) ^ 2) ρ := by
  have h1 := (h.hasDerivAt_integral₁ ρ).const_sub η
  refine ((hasDerivAt_id ρ).sub ((h.hasDerivAt_integral₂ _).comp ρ h1)).congr_deriv ?_
  ring

theorem bijective_hodograph (hlt : ∀ ρ σ, deriv Φ₁ ρ ^ 2 * deriv Φ₂ σ ^ 2 < 1) :
    Function.Bijective (hodograph Φ₁ Φ₂) := by
  set S : ℝ → ℝ → ℝ := fun η r ↦ η - ∫ x in Ioi r, deriv Φ₁ x ^ 2 with hS
  set F : ℝ → ℝ → ℝ := fun η r ↦ r - ∫ x in Iic (S η r), deriv Φ₂ x ^ 2 with hF
  have hd : ∀ η r, HasDerivAt (F η) (1 - deriv Φ₁ r ^ 2 * deriv Φ₂ (S η r) ^ 2) r := h.hasDerivAt_reduced
  have hmono : ∀ η, StrictMono (F η) := fun η ↦ strictMono_of_deriv_pos fun r ↦ by
    rw [(hd η r).deriv]; linarith [hlt r (S η r)]
  constructor
  · intro p q he
    have e1 : ∀ p : ℝ × ℝ, S (hodograph Φ₁ Φ₂ p).2 p.1 = p.2 := fun p ↦ by simp [hS, hodograph]
    have e2 : ∀ p : ℝ × ℝ, F (hodograph Φ₁ Φ₂ p).2 p.1 = (hodograph Φ₁ Φ₂ p).1 := fun p ↦ by
      simp only [hF, e1]; rfl
    have h1 : p.1 = q.1 := (hmono (hodograph Φ₁ Φ₂ p).2).injective (by rw [e2, he, e2])
    exact Prod.ext h1 (by rw [← e1 p, ← e1 q, he, h1])
  · rintro ⟨ξ, η⟩
    have hnn : ∀ s, 0 ≤ ∫ x in Iic s, deriv Φ₂ x ^ 2 := fun s ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hle : ∀ r, S η r ≤ η := fun r ↦ by
      have : 0 ≤ ∫ x in Ioi r, deriv Φ₁ x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      simp only [hS]; linarith
    have hup : ∀ r, ∫ x in Iic (S η r), deriv Φ₂ x ^ 2 ≤ ∫ x in Iic η, deriv Φ₂ x ^ 2 := fun r ↦
      setIntegral_mono_set (h.conv₂ η) (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Iic_subset_Iic.2 (hle r)).eventuallyLE
    have hsur : Function.Surjective (F η) := by
      refine Continuous.surjective (continuous_iff_continuousAt.2 fun r ↦ (hd η r).continuousAt) ?_ ?_
      · exact tendsto_atTop_mono (fun r ↦ sub_le_sub_left (hup r) r) (tendsto_atTop_add_const_right _ _ tendsto_id)
      · exact tendsto_atBot_mono (fun r ↦ sub_le_self r (hnn _)) tendsto_id
    obtain ⟨r, hr⟩ := hsur ξ
    exact ⟨(r, S η r), Prod.ext hr (by simp [hS, hodograph])⟩

/-- **ERS Theorem 3.35, the map** (`ghd_02_19.tex:401–403`): `Ψ` is a diffeomorphism of `ℝ²` when `Φ₁'² Φ₂'² < 1`. -/
theorem isDiffeoOn_top (hlt : ∀ ρ σ, deriv Φ₁ ρ ^ 2 * deriv Φ₂ σ ^ 2 < 1) :
    IsDiffeoOn (hodograph Φ₁ Φ₂) ⊤ ⊤ := by
  obtain ⟨U, hU⟩ := h.isDiffeoOn_of_injOn (V := ⊤) (h.bijective_hodograph hlt).1.injOn fun p _ ↦ (hlt _ _).ne
  have : U = ⊤ := Opens.ext (by
    rw [← hU.image_eq, Opens.coe_top, image_univ, (h.bijective_hodograph hlt).2.range_eq])
  exact this ▸ hU

/-- The same as a term of mathlib's type of diffeomorphisms. -/
theorem exists_diffeomorph (hlt : ∀ ρ σ, deriv Φ₁ ρ ^ 2 * deriv Φ₂ σ ^ 2 < 1) :
    ∃ Θ : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞, ⇑Θ = hodograph Φ₁ Φ₂ := by
  obtain ⟨h1, -, k, hk, -, hl, hr⟩ := h.isDiffeoOn_top hlt
  exact ⟨⟨⟨hodograph Φ₁ Φ₂, k, fun x ↦ hl (mem_univ x), fun x ↦ hr (mem_univ x)⟩,
    h.contDiff_hodograph.contMDiff, (contDiffOn_univ.1 hk).contMDiff⟩, rfl⟩

end IsProfile

end Profile

end BornInfeld

end Quasilinear

end Lorentz
