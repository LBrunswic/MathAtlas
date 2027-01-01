import Lorentz.OsgoodClassical.Uniform
import Lorentz.QuasilinearCones.Examples

/-!
# The Cauchy problem in a half space

Programme target `T-lor-osgood-classical` (`programme/roadmap.toml`). **No label is marked**: there is no paper and no ledger.

* **`eventually_eq_zero_of_halfSpace`**: `H = {τ ≥ τ(p)}`, `τ` a linear form, for instance `{t ≥ 0}`. Everything is given on `H` only: the coefficients, of modulus `C ϖ` with `∫₀ ds/ϖ = ∞`; the
  function `w`, of class `C²` on `H` near `p`, up to the boundary; the inequality. If `w = 0` and `∂_e w = 0` on `{τ = τ(p)}`, for a vector `e` with `τ(e) ≠ 0`, then `w = 0` on `H` near `p`.
* `hasFDerivAt_indicator_halfSpace`: the extension by `0` of a function on `H` which vanishes with its derivative on the boundary.
* `Osgood.comp_mul_left`: `ϖ(K r)` satisfies Osgood's condition if `ϖ` does.

On the boundary `∂²w = ζ τ ⊗ τ`, and the inequality gives `G(τ, τ) ζ = 0`. So the extension of `w` by `0` is of class `C²`; the coefficients are extended by a projection on `H`.

* `exists_nhds_forall_eq_zero_of_halfSpace`: the same, with one neighbourhood for all the solutions.

## SCOPE (disclosed)

* `H` is a half space. For a curved hypersurface and `w` of class `C²` on both sides, see `eventuallyEq_zero_of_data`.
* The derivatives are those within `H` (`fderivWithin`), which are determined at the points of the boundary.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Module MeasureTheory
open Lorentz.WaveSystem (contract contract_rankOne)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

theorem IsModulus.comp_mul_left {ϖ : ℝ → ℝ} (h : IsModulus ϖ) {K : ℝ} (hK : 0 < K) : IsModulus fun s ↦ ϖ (K * s) where
  continuousOn := h.continuousOn.comp (by fun_prop) fun _ hs ↦ mul_nonneg hK.le hs
  monotoneOn a ha b hb hab := h.monotoneOn (mul_nonneg hK.le ha) (mul_nonneg hK.le hb) (mul_le_mul_of_nonneg_left hab hK.le)
  zero := by simp [h.zero]
  pos _ hs := h.pos _ (mul_pos hK hs)

theorem Osgood.comp_mul_left {ϖ : ℝ → ℝ} (hO : Osgood ϖ) (h : IsModulus ϖ) {K : ℝ} (hK : 0 < K) : Osgood fun s ↦ ϖ (K * s) := by
  intro hI
  refine (h.osgood_iff_of_pos hK).1 hO ?_
  have h1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hI).comp_mul_left (c := K⁻¹)
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hK.le]
  simpa [hK.ne'] using h1

namespace OsgoodClassical

universe u v

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {Z : Type v} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **The tangential derivatives on the boundary**: `f = 0` on `{τ = c}`. -/
theorem apply_eq_zero_of_tangent {f : V → Z} {f' : V →L[ℝ] Z} {τ : V →L[ℝ] ℝ} {c : ℝ} {x a : V} (hf : HasFDerivWithinAt f f' {y | c ≤ τ y} x) (hx : τ x = c)
    (h0 : ∀ᶠ y in 𝓝 x, τ y = c → f y = 0) (ha : τ a = 0) : f' a = 0 := by
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • a) a 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
  have hτ : ∀ t : ℝ, τ (x + t • a) = c := fun t ↦ by simp [ha, hx]
  have h1 : HasDerivAt (fun t : ℝ ↦ f (x + t • a)) (f' a) 0 := by
    have h2 := HasFDerivWithinAt.comp_hasDerivWithinAt (l := f) (f := fun t : ℝ ↦ x + t • a) (s := univ) (0 : ℝ) (by simpa using hf) hl.hasDerivWithinAt fun t _ ↦ (hτ t).ge
    exact hasDerivWithinAt_univ.1 h2
  have h2 : (fun t : ℝ ↦ f (x + t • a)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    have h3 : Tendsto (fun t : ℝ ↦ x + t • a) (𝓝 0) (𝓝 x) := by simpa using hl.continuousAt.tendsto
    exact (h3.eventually h0).mono fun t ht ↦ ht (hτ t)
  exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : Z)).congr_of_eventuallyEq h2)

/-- **The extension by `0`** of a function on the half space, which vanishes with its derivative at the points of the boundary. -/
theorem hasFDerivAt_indicator_halfSpace {f : V → Z} {f' : V → V →L[ℝ] Z} {τ : V →L[ℝ] ℝ} {c : ℝ} {x : V} (hf : c ≤ τ x → HasFDerivWithinAt f (f' x) {y | c ≤ τ y} x)
    (h0 : τ x = c → f x = 0 ∧ f' x = 0) : HasFDerivAt ({y | c < τ y}.indicator f) ({y | c < τ y}.indicator f' x) x := by
  rcases lt_trichotomy (τ x) c with h | h | h
  · rw [indicator_of_notMem (show x ∉ {y | c < τ y} from h.le.not_gt)]
    refine (hasFDerivAt_const (0 : Z) x).congr_of_eventuallyEq ?_
    filter_upwards [τ.continuous.continuousAt.eventually_lt_const h] with y hy
    exact indicator_of_notMem (show y ∉ {y | c < τ y} from hy.le.not_gt) _
  · obtain ⟨h1, h2⟩ := h0 h
    have hxn : x ∉ {y | c < τ y} := h.le.not_gt
    have h3 := hf h.ge
    rw [h2, hasFDerivWithinAt_iff_isLittleO] at h3
    rw [indicator_of_notMem hxn, hasFDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
    filter_upwards [eventually_nhdsWithin_iff.1 (Asymptotics.isLittleO_iff.1 h3 hε)] with y hy
    by_cases hyc : c < τ y
    · simpa [indicator_of_notMem hxn, indicator_of_mem (show y ∈ {y | c < τ y} from hyc), h1] using hy hyc.le
    · rw [indicator_of_notMem hxn, indicator_of_notMem (show y ∉ {y | c < τ y} from hyc)]
      simpa using mul_nonneg hε.le (norm_nonneg (y - x))
  · rw [indicator_of_mem (show x ∈ {y | c < τ y} from h)]
    refine ((hf h.le).hasFDerivAt ?_).congr_of_eventuallyEq ?_
    · filter_upwards [τ.continuous.continuousAt.eventually_const_lt h] with y hy using le_of_lt hy
    · filter_upwards [τ.continuous.continuousAt.eventually_const_lt h] with y hy
      exact indicator_of_mem (show y ∈ {y | c < τ y} from hy) _

omit [NormedSpace ℝ Z] in
theorem continuousAt_indicator_halfSpace {f : V → Z} {τ : V →L[ℝ] ℝ} {c : ℝ} {x : V} (hf : c ≤ τ x → ContinuousWithinAt f {y | c ≤ τ y} x) (h0 : τ x = c → f x = 0) :
    ContinuousAt ({y | c < τ y}.indicator f) x := by
  rcases lt_trichotomy (τ x) c with h | h | h
  · refine (continuousAt_const (y := (0 : Z))).congr ?_
    filter_upwards [τ.continuous.continuousAt.eventually_lt_const h] with y hy
    exact (indicator_of_notMem (show y ∉ {y | c < τ y} from hy.le.not_gt) _).symm
  · have h1 := hf h.ge
    rw [ContinuousWithinAt, h0 h, Metric.tendsto_nhdsWithin_nhds] at h1
    rw [ContinuousAt, indicator_of_notMem (show x ∉ {y | c < τ y} from h.le.not_gt), Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h2⟩ := h1 ε hε
    refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
    by_cases hyc : c < τ y
    · rw [indicator_of_mem (show y ∈ {y | c < τ y} from hyc)]; exact h2 hyc.le hy
    · rw [indicator_of_notMem (show y ∉ {y | c < τ y} from hyc), dist_self]; exact hε
  · refine ((hf h.le).continuousAt ?_).congr ?_
    · filter_upwards [τ.continuous.continuousAt.eventually_const_lt h] with y hy using le_of_lt hy
    · filter_upwards [τ.continuous.continuousAt.eventually_const_lt h] with y hy
      exact (indicator_of_mem (show y ∈ {y | c < τ y} from hy) _).symm

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]

/-- **The Cauchy problem in a half space.** `H = {x | τ p ≤ τ x}`. On `H`, near `p`: `G` has a modulus `C ϖ` with `∫₀ ds/ϖ = ∞` and is symmetric, `w` is of class `C²` up to the boundary, and
`‖∑ G^{ij} ∂_i ∂_j w‖ ≤ B (‖dw‖ + ‖w‖)`. At `p`, `G` is of Lorentzian signature and `τ` is timelike. If `w = 0` and `∂_e w = 0` on the boundary near `p`, with `τ(e) ≠ 0`, then `w = 0` on `H`
near `p`. Nothing is asked outside `H`. -/
theorem eventually_eq_zero_of_halfSpace {G : V → (V →L[ℝ] ℝ) →L[ℝ] V} {w : V → Z} {τ : V →L[ℝ] ℝ} {p e : V} {B : ℝ}
    (hG : ∃ ϖ, IsModulus ϖ ∧ Osgood ϖ ∧ ∃ C : ℝ, ∃ N ∈ 𝓝 p, ∀ y ∈ N, ∀ z ∈ N, τ p ≤ τ y → τ p ≤ τ z → ‖G y - G z‖ ≤ C * ϖ ‖y - z‖)
    (hsymm : ∀ᶠ x in 𝓝[{x | τ p ≤ τ x}] p, ∀ q q' : V →L[ℝ] ℝ, q (G x q') = q' (G x q)) (hw : ContDiffWithinAt ℝ 2 w {x | τ p ≤ τ x} p)
    (htime : τ (G p τ) < 0) (hL : ∀ q : V →L[ℝ] ℝ, q (G p τ) = 0 → q ≠ 0 → 0 < q (G p q))
    (heq : ∀ᶠ x in 𝓝[{x | τ p ≤ τ x}] p, ‖contract (G x) (fderivWithin ℝ (fderivWithin ℝ w {x | τ p ≤ τ x}) {x | τ p ≤ τ x} x)‖ ≤
      B * (‖fderivWithin ℝ w {x | τ p ≤ τ x} x‖ + ‖w x‖))
    (he : τ e ≠ 0) (hdata : ∀ᶠ x in 𝓝 p, τ x = τ p → w x = 0 ∧ fderivWithin ℝ w {x | τ p ≤ τ x} x e = 0) : ∀ᶠ x in 𝓝[{x | τ p ≤ τ x}] p, w x = 0 := by
  set c := τ p with hc
  set H : Set V := {x | c ≤ τ x} with hH
  have hHc : IsClosed H := isClosed_le continuous_const τ.continuous
  have hpH : p ∈ H := le_refl c
  -- the normalised vector
  set n : V := (τ e)⁻¹ • e with hn
  have hτn : τ n = 1 := by rw [hn, map_smul, smul_eq_mul, inv_mul_cancel₀ he]
  have hsplit : ∀ a, τ (a - τ a • n) = 0 := fun a ↦ by rw [map_sub, map_smul, hτn, smul_eq_mul, mul_one, sub_self]
  have hint : ∀ x ∈ H, x ∈ closure (interior H) := fun x hx ↦ by
    have h1 : Tendsto (fun t : ℝ ↦ x + t • n) (𝓝[>] 0) (𝓝 x) :=
      ((by fun_prop : Continuous fun t : ℝ ↦ x + t • n).tendsto' 0 x (by simp)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h2 : {y | c < τ y} ⊆ interior H := interior_maximal (fun y (hy : c < τ y) ↦ hy.le) (isOpen_lt continuous_const τ.continuous)
    refine h2 (show c < τ (x + t • n) from ?_)
    have h3 : (0 : ℝ) < t := ht
    have h4 : c ≤ τ x := hx
    rw [map_add, map_smul, hτn, smul_eq_mul, mul_one]; linarith
  have hHu : UniqueDiffOn ℝ H := uniqueDiffOn_convex (convex_halfSpace_ge τ.isLinear c) (closure_nonempty_iff.1 ⟨p, hint p hpH⟩)
  set D := fderivWithin ℝ w H with hD
  set D2 := fderivWithin ℝ D H with hD2
  -- the projection on `H`, and the coefficients extended by it
  let P : V → V := fun x ↦ x + max (c - τ x) 0 • n
  have hPH : ∀ x, c ≤ τ (P x) := fun x ↦ by
    simp only [P, map_add, map_smul, hτn, smul_eq_mul, mul_one]; linarith [le_max_left (c - τ x) 0]
  have hPe : ∀ x, c ≤ τ x → P x = x := fun x hx ↦ by simp only [P]; rw [max_eq_right (by linarith), zero_smul, add_zero]
  have hPp : P p = p := hPe p hpH
  have hPc : Continuous P := continuous_id.add (((continuous_const.sub τ.continuous).max continuous_const).smul continuous_const)
  have hK : 0 < 1 + ‖τ‖ * ‖n‖ := by positivity
  have hPL : ∀ y z, ‖P y - P z‖ ≤ (1 + ‖τ‖ * ‖n‖) * ‖y - z‖ := fun y z ↦ by
    have e1 : P y - P z = (y - z) + (max (c - τ y) 0 - max (c - τ z) 0) • n := by simp only [P, sub_smul]; abel
    have e2 : |max (c - τ y) 0 - max (c - τ z) 0| ≤ ‖τ‖ * ‖y - z‖ := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [show c - τ y - (c - τ z) = -τ (y - z) by rw [map_sub]; ring, abs_neg]
      exact τ.le_opNorm _
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_right e2 (norm_nonneg n)]
  have hGo : OsgoodAt (fun x ↦ G (P x)) p := by
    obtain ⟨ϖ, h1, h2, C, N, hN, hC⟩ := hG
    refine ⟨_, h1.comp_mul_left hK, h2.comp_mul_left h1 hK, |C|, P ⁻¹' N, hPc.continuousAt (by rwa [hPp]), fun y hy z hz ↦ ?_⟩
    refine (hC _ hy _ hz (hPH y) (hPH z)).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (h1.nonneg (norm_nonneg _))).trans ?_)
    exact mul_le_mul_of_nonneg_left (h1.monotoneOn (mem_Ici.2 (norm_nonneg _)) (mem_Ici.2 (mul_nonneg hK.le (norm_nonneg _))) (hPL y z)) (abs_nonneg C)
  have hGt : ∀ᶠ x in 𝓝 p, τ (G (P x) τ) < 0 :=
    (τ.continuous.continuousAt.comp (hGo.continuousAt.clm_apply (continuousAt_const (y := τ)))).eventually_lt_const (show τ (G (P p) τ) < 0 by rwa [hPp])
  have hsy : ∀ᶠ x in 𝓝 p, ∀ q q' : V →L[ℝ] ℝ, q (G (P x) q') = q' (G (P x) q) := by
    have h1 : Tendsto P (𝓝 p) (𝓝[H] p) := tendsto_nhdsWithin_iff.2 ⟨by simpa only [hPp] using hPc.tendsto p, Eventually.of_forall hPH⟩
    exact h1.eventually hsymm
  -- a ball where everything holds
  have hw2 : ∀ᶠ x in 𝓝[H] p, ContDiffWithinAt ℝ 2 w H x := by
    have := hw.eventually (by simp)
    rwa [insert_eq_of_mem hpH] at this
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_nhdsWithin_iff.1 hw2).and ((eventually_nhdsWithin_iff.1 heq).and (hdata.eventually_nhds.and hGt)))
  set Q := Metric.ball p R
  have hQ : IsOpen Q := Metric.isOpen_ball
  have d1 : ∀ x ∈ Q, c ≤ τ x → HasFDerivWithinAt w (D x) H x := fun x hx h ↦ (((hball x hx).1 h).differentiableWithinAt two_ne_zero).hasFDerivWithinAt
  have cD : ∀ x ∈ Q, c ≤ τ x → ContDiffWithinAt ℝ 1 D H x := fun x hx h ↦ ((hball x hx).1 h).fderivWithin_right hHu (by norm_num) h
  have d2 : ∀ x ∈ Q, c ≤ τ x → HasFDerivWithinAt D (D2 x) H x := fun x hx h ↦ ((cD x hx h).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have c2 : ∀ x ∈ Q, c ≤ τ x → ContinuousWithinAt D2 H x := fun x hx h ↦ ((cD x hx h).fderivWithin_right (m := 0) hHu (by norm_num) h).continuousWithinAt
  -- on the boundary
  have b1 : ∀ x ∈ Q, τ x = c → D x = 0 := fun x hx h ↦ ContinuousLinearMap.ext fun a ↦ by
    have h1 := apply_eq_zero_of_tangent (d1 x hx h.ge) h ((hball x hx).2.2.1.mono fun y hy hyc ↦ (hy hyc).1) (hsplit a)
    have h2 : D x n = 0 := by rw [hn, map_smul, ((hball x hx).2.2.1.self_of_nhds h).2, smul_zero]
    rw [map_sub, map_smul, h2, smul_zero, sub_zero] at h1
    exact h1
  have b2 : ∀ x ∈ Q, τ x = c → D2 x = 0 := fun x hx h ↦ by
    have h1 : ∀ a, D2 x a = τ a • D2 x n := fun a ↦ by
      have h2 := apply_eq_zero_of_tangent (d2 x hx h.ge) h (by filter_upwards [hQ.mem_nhds hx] with y hy hyc using b1 y hy hyc) (hsplit a)
      rw [map_sub, map_smul, sub_eq_zero] at h2
      exact h2
    have hs : ∀ a a', D2 x a a' = D2 x a' a := ((hball x hx).1 h.ge).isSymmSndFDerivWithinAt (by simp) hHu (hint x h.ge) h.ge
    have h3 : D2 x = τ.smulRight (τ.smulRight (D2 x n n)) := by
      ext a a'
      rw [h1 a, smul_apply, hs n a', h1 a']
      rfl
    have h4 := (hball x hx).2.1 h.ge
    rw [b1 x hx h, ((hball x hx).2.2.1.self_of_nhds h).1, norm_zero, norm_zero, add_zero, mul_zero, norm_le_zero_iff] at h4
    have h5 := (hball x hx).2.2.2
    rw [hPe x h.ge] at h5
    have h6 : τ (G x τ) • D2 x n n = 0 := by
      rw [← contract_rankOne, ← h3]
      exact h4
    have h7 := (smul_eq_zero.1 h6).resolve_left h5.ne
    rw [h3, h7]
    ext; simp
  -- the extension by `0` is of class `C²`
  have e1 : ∀ x ∈ Q, HasFDerivAt ({y | c < τ y}.indicator w) ({y | c < τ y}.indicator D x) x := fun x hx ↦
    hasFDerivAt_indicator_halfSpace (d1 x hx) fun h ↦ ⟨((hball x hx).2.2.1.self_of_nhds h).1, b1 x hx h⟩
  have f1 : ∀ x ∈ Q, fderiv ℝ ({y | c < τ y}.indicator w) =ᶠ[𝓝 x] {y | c < τ y}.indicator D := fun x hx ↦ by
    filter_upwards [hQ.mem_nhds hx] with y hy using (e1 y hy).fderiv
  have e2 : ∀ x ∈ Q, HasFDerivAt (fderiv ℝ ({y | c < τ y}.indicator w)) ({y | c < τ y}.indicator D2 x) x := fun x hx ↦
    (hasFDerivAt_indicator_halfSpace (d2 x hx) fun h ↦ ⟨b1 x hx h, b2 x hx h⟩).congr_of_eventuallyEq (f1 x hx)
  have hC2 : ContDiffOn ℝ 2 ({y | c < τ y}.indicator w) Q := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hQ]
    refine ⟨fun x hx ↦ (e1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hQ]
    refine ⟨fun x hx ↦ (e2 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact ContinuousOn.congr (fun x hx ↦ (continuousAt_indicator_halfSpace (c2 x hx) (b2 x hx)).continuousWithinAt) fun x hx ↦ (e2 x hx).fderiv
  have hdτ : fderiv ℝ (fun x ↦ τ x) p = τ := τ.fderiv
  have key := eventuallyEq_zero_of_norm_contract_le (G := fun x ↦ G (P x)) (φ := fun x ↦ τ x) (B := B) hGo hsy (hC2.contDiffAt (Metric.ball_mem_nhds p hR)) τ.contDiff.contDiffAt
    (by rw [hdτ, hPp]; exact htime) (by rw [hdτ, hPp]; exact hL) (by
      filter_upwards [Metric.ball_mem_nhds p hR] with x hx
      rw [(e2 x hx).fderiv, (e1 x hx).fderiv]
      by_cases h : c < τ x
      · simpa only [indicator_of_mem (show x ∈ {y | c < τ y} from h), hPe x h.le] using (hball x hx).2.1 h.le
      · simp [indicator_of_notMem (show x ∉ {y | c < τ y} from h), contract]) (Eventually.of_forall fun x hx ↦ indicator_of_notMem (show x ∉ {y | c < τ y} from not_lt.2 (le_of_lt hx)) _)
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [key, hdata] with x h1 h2 hx
  rcases (show c ≤ τ x from hx).lt_or_eq with h | h
  · simpa [indicator_of_mem (show x ∈ {y | c < τ y} from h)] using h1
  · exact (h2 h.symm).1

/-- **The Cauchy problem in a half space, on one neighbourhood for all the solutions.** The hypotheses are those of `eventually_eq_zero_of_halfSpace`; `Ω'` depends only on `G`, `τ`, `e` and `Ω`. -/
theorem exists_nhds_forall_eq_zero_of_halfSpace {G : V → (V →L[ℝ] ℝ) →L[ℝ] V} {τ : V →L[ℝ] ℝ} {p e : V} {Ω : Set V} (hΩ : Ω ∈ 𝓝 p)
    (hG : ∃ ϖ, IsModulus ϖ ∧ Osgood ϖ ∧ ∃ C : ℝ, ∃ N ∈ 𝓝 p, ∀ y ∈ N, ∀ z ∈ N, τ p ≤ τ y → τ p ≤ τ z → ‖G y - G z‖ ≤ C * ϖ ‖y - z‖)
    (hsymm : ∀ᶠ x in 𝓝[{x | τ p ≤ τ x}] p, ∀ q q' : V →L[ℝ] ℝ, q (G x q') = q' (G x q))
    (htime : τ (G p τ) < 0) (hL : ∀ q : V →L[ℝ] ℝ, q (G p τ) = 0 → q ≠ 0 → 0 < q (G p q)) (he : τ e ≠ 0) :
    ∃ Ω' ∈ 𝓝 p, ∀ w : V → Z, (∀ x ∈ Ω, τ p ≤ τ x → ContDiffWithinAt ℝ 2 w {x | τ p ≤ τ x} x) →
      (∀ x ∈ Ω, τ p ≤ τ x → ∃ B, ∀ᶠ y in 𝓝[{x | τ p ≤ τ x}] x, ‖contract (G y) (fderivWithin ℝ (fderivWithin ℝ w {x | τ p ≤ τ x}) {x | τ p ≤ τ x} y)‖ ≤
        B * (‖fderivWithin ℝ w {x | τ p ≤ τ x} y‖ + ‖w y‖)) →
      (∀ x ∈ Ω, τ x = τ p → w x = 0 ∧ fderivWithin ℝ w {x | τ p ≤ τ x} x e = 0) → ∀ x ∈ Ω', τ p ≤ τ x → w x = 0 := by
  set c := τ p with hc
  set H : Set V := {x | c ≤ τ x} with hH
  have hpH : p ∈ H := le_refl c
  set n : V := (τ e)⁻¹ • e with hn
  have hτn : τ n = 1 := by rw [hn, map_smul, smul_eq_mul, inv_mul_cancel₀ he]
  -- the projection on `H`, and the coefficients extended by it
  let P : V → V := fun x ↦ x + max (c - τ x) 0 • n
  have hPH : ∀ x, c ≤ τ (P x) := fun x ↦ by
    simp only [P, map_add, map_smul, hτn, smul_eq_mul, mul_one]; linarith [le_max_left (c - τ x) 0]
  have hPe : ∀ x, c ≤ τ x → P x = x := fun x hx ↦ by simp only [P]; rw [max_eq_right (by linarith), zero_smul, add_zero]
  have hPp : P p = p := hPe p hpH
  have hPc : Continuous P := continuous_id.add (((continuous_const.sub τ.continuous).max continuous_const).smul continuous_const)
  have hK : 0 < 1 + ‖τ‖ * ‖n‖ := by positivity
  have hPL : ∀ y z, ‖P y - P z‖ ≤ (1 + ‖τ‖ * ‖n‖) * ‖y - z‖ := fun y z ↦ by
    have e1 : P y - P z = (y - z) + (max (c - τ y) 0 - max (c - τ z) 0) • n := by simp only [P, sub_smul]; abel
    have e2 : |max (c - τ y) 0 - max (c - τ z) 0| ≤ ‖τ‖ * ‖y - z‖ := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [show c - τ y - (c - τ z) = -τ (y - z) by rw [map_sub]; ring, abs_neg]
      exact τ.le_opNorm _
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_right e2 (norm_nonneg n)]
  have hGo : OsgoodAt (fun x ↦ G (P x)) p := by
    obtain ⟨ϖ, h1, h2, C, N, hN, hC⟩ := hG
    refine ⟨_, h1.comp_mul_left hK, h2.comp_mul_left h1 hK, |C|, P ⁻¹' N, hPc.continuousAt (by rwa [hPp]), fun y hy z hz ↦ ?_⟩
    refine (hC _ hy _ hz (hPH y) (hPH z)).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (h1.nonneg (norm_nonneg _))).trans ?_)
    exact mul_le_mul_of_nonneg_left (h1.monotoneOn (mem_Ici.2 (norm_nonneg _)) (mem_Ici.2 (mul_nonneg hK.le (norm_nonneg _))) (hPL y z)) (abs_nonneg C)
  have hsy : ∀ᶠ x in 𝓝 p, ∀ q q' : V →L[ℝ] ℝ, q (G (P x) q') = q' (G (P x) q) := by
    have h1 : Tendsto P (𝓝 p) (𝓝[H] p) := tendsto_nhdsWithin_iff.2 ⟨by simpa only [hPp] using hPc.tendsto p, Eventually.of_forall hPH⟩
    exact h1.eventually hsymm
  obtain ⟨ϖ, h1, h2, C, N, hN, hC⟩ := hG
  have hdτ : fderiv ℝ (fun x ↦ τ x) p = τ := τ.fderiv
  have hsig := (hGo.continuousAt.prodMk (continuousAt_const (y := τ))).eventually (by simpa only [hPp] using eventually_signature htime hL)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_mem_set.2 hΩ).and ((eventually_mem_set.2 hN).and (hsy.and hsig)))
  have hQ : IsOpen (Metric.ball p R) := Metric.isOpen_ball
  obtain ⟨Ω', k1, k2⟩ := exists_nhds_forall_eq_zero (Z := Z) (G := fun x ↦ G (P x)) (φ := fun x ↦ τ x) (Metric.ball_mem_nhds p hR) hGo hsy τ.contDiff.contDiffAt
    (by rw [hdτ, hPp]; exact htime) (by rw [hdτ, hPp]; exact hL)
  refine ⟨Ω' ∩ Ω, inter_mem k1 hΩ, fun w hw heq hdata x hx hxH ↦ ?_⟩
  -- the extension by `0` is `0` near the boundary and near the points outside, and it is `w` near the points inside
  have hloc : ∀ x ∈ Metric.ball p R, {y | c < τ y}.indicator w =ᶠ[𝓝 x] 0 ∨ (c < τ x ∧ {y | c < τ y}.indicator w =ᶠ[𝓝 x] w) := fun x hx ↦ by
    rcases lt_trichotomy (τ x) c with h | h | h
    · left
      filter_upwards [τ.continuous.continuousAt.eventually_lt_const h] with y hy using indicator_of_notMem (show y ∉ {y | c < τ y} from hy.le.not_gt) _
    · left
      obtain ⟨a1, a2, a3, a4, a5⟩ := hball x hx
      obtain ⟨B, hB⟩ := heq x a1 h.ge
      have hPx := hPe x h.ge
      have h3 := eventually_eq_zero_of_halfSpace (G := G) (w := w) (τ := τ) (p := x) (e := e) (B := B)
        ⟨ϖ, h1, h2, C, Metric.ball p R, hQ.mem_nhds hx, fun y hy z hz hy' hz' ↦ hC y (hball y hy).2.1 z (hball z hz).2.1 (h ▸ hy') (h ▸ hz')⟩
        (eventually_nhdsWithin_iff.2 (by
          filter_upwards [hQ.mem_nhds hx] with y hy hyH
          have := (hball y hy).2.2.1
          rwa [hPe y (h ▸ hyH)] at this))
        (by rw [h]; exact hw x a1 h.ge) (by rw [hPx] at a4; exact a4) (by rw [hPx] at a5; exact a5) (by rw [h]; exact hB) he
        (by rw [h]; filter_upwards [hQ.mem_nhds hx] with y hy hyc using hdata y (hball y hy).1 hyc)
      rw [h] at h3
      filter_upwards [eventually_nhdsWithin_iff.1 h3] with y hy
      by_cases hyc : c < τ y
      · rw [indicator_of_mem (show y ∈ {y | c < τ y} from hyc)]; exact hy hyc.le
      · exact indicator_of_notMem (show y ∉ {y | c < τ y} from hyc) _
    · right
      refine ⟨h, ?_⟩
      filter_upwards [τ.continuous.continuousAt.eventually_const_lt h] with y hy using indicator_of_mem (show y ∈ {y | c < τ y} from hy) _
  have hHn : ∀ {y}, c < τ y → H ∈ 𝓝 y := fun {y} h ↦ by
    filter_upwards [τ.continuous.continuousAt.eventually_const_lt h] with z hz using le_of_lt hz
  have key := k2 ({y | c < τ y}.indicator w) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x _ hx ↦ indicator_of_notMem (show x ∉ {y | c < τ y} from not_lt.2 (le_of_lt hx)) _) x hx.1
  · rcases hxH.lt_or_eq with h | h
    · simpa [indicator_of_mem (show x ∈ {y | c < τ y} from h)] using key
    · exact (hdata x hx.2 h.symm).1
  · rcases hloc x hx with h | ⟨h, h'⟩
    · exact contDiffAt_const.congr_of_eventuallyEq h
    · exact ((hw x (hball x hx).1 h.le).contDiffAt (hHn h)).congr_of_eventuallyEq h'
  · rcases hloc x hx with h | ⟨h, h'⟩
    · refine ⟨0, ?_⟩
      filter_upwards [h.eventually_nhds] with y hy
      have g1 : fderiv ℝ (fderiv ℝ ({y | c < τ y}.indicator w)) y = 0 := by
        have g2 : fderiv ℝ ({y | c < τ y}.indicator w) =ᶠ[𝓝 y] 0 := by simpa using Filter.EventuallyEq.fderiv (𝕜 := ℝ) hy
        rw [g2.fderiv_eq]; simp
      rw [g1]; simp [contract]
    · obtain ⟨B, hB⟩ := heq x (hball x hx).1 h.le
      refine ⟨B, ?_⟩
      rw [nhdsWithin_eq_nhds.2 (hHn h)] at hB
      filter_upwards [hB, h'.eventually_nhds, τ.continuous.continuousAt.eventually_const_lt h] with y hy hy' hyc
      replace hy' : {y | c < τ y}.indicator w =ᶠ[𝓝 y] w := hy'
      have g1 : ∀ᶠ z in 𝓝 y, fderivWithin ℝ w H z = fderiv ℝ w z := by
        filter_upwards [τ.continuous.continuousAt.eventually_const_lt hyc] with z hz using fderivWithin_of_mem_nhds (hHn hz)
      rw [hy'.fderiv.fderiv_eq, hy'.fderiv_eq, hy'.eq_of_nhds, hPe y hyc.le]
      rw [fderivWithin_of_mem_nhds (hHn hyc), Filter.EventuallyEq.fderiv_eq g1, fderivWithin_of_mem_nhds (hHn hyc)] at hy
      exact hy

end OsgoodClassical

end Lorentz
