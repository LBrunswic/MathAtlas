import Lorentz.Osgood.Modulus
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Moduli of continuity: a condition with an exponential, and Osgood's condition

Programme target `T-lor-waves-log-lipschitz` (`programme/roadmap.toml`). Pure analysis of one variable. **No label is marked.**

* `ExpSmall ω`: `liminf_{ε → 0} ω(ε) exp(T ω(ε)/ε) = 0` for some `T > 0`. It is what one mollification, with one scale for all the times, asks of a modulus of continuity. `s` and `s log (1/s)` satisfy it (`expSmall_id`, `expSmall_logModulus`).
* **`IsConcaveModulus.osgood_of_expSmall`: for a concave modulus it implies Osgood's condition.** The converse is false: `logLogModulus`, `s log(1/s) log log(1/s)`, satisfies Osgood's condition and not this one (`osgood_logLogModulus`,
  `not_expSmall_logLogModulus`).
* `chainModulus ω s = s + inf_{t > 0} (1 + s/t) ω(t)`: a concave modulus. A function on a convex set which has the modulus `C ω` has the modulus `C chainModulus ω` (`IsModulus.norm_sub_le_chainModulus`): cut the segment in
  pieces of length `≤ t`. So « concave » costs nothing for the functions, and **`ExpSmall.osgood_chainModulus`**: with `ExpSmall ω`, and `ω` not concave, this other modulus satisfies Osgood's condition.

## SCOPE (disclosed)

* That `ExpSmall ω` does not imply `Osgood ω` for a modulus which is not concave is known by hand only (`campaign/T-lor-waves-log-lipschitz/HAND.md`, section 4).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory

noncomputable section

namespace Lorentz

variable {ω : ℝ → ℝ}

/-! ### The condition with an exponential -/

/-- **`liminf_{ε → 0} ω(ε) exp(T ω(ε)/ε) = 0` for some `T > 0`**: for each `η > 0` there are arbitrarily small `ε > 0` with `ω(ε) exp(T ω(ε)/ε) < η`. -/
def ExpSmall (ω : ℝ → ℝ) : Prop := ∃ T > 0, ∀ η > 0, ∃ᶠ ε in 𝓝[>] (0 : ℝ), ω ε * Real.exp (T * (ω ε / ε)) < η

/-- The Lipschitz modulus satisfies it. -/
theorem expSmall_id : ExpSmall fun s ↦ s := by
  refine ⟨1, one_pos, fun η hη ↦ Eventually.frequently ?_⟩
  have he := Real.exp_pos 1
  filter_upwards [Ioo_mem_nhdsGT (div_pos hη he)] with ε hε
  rw [div_self hε.1.ne', mul_one]
  exact (lt_div_iff₀ he).1 hε.2

/-- **The log-Lipschitz modulus satisfies it**, with `T = 1/2`; each `T < 1` would do. -/
theorem expSmall_logModulus : ExpSmall logModulus := by
  refine ⟨1 / 2, by norm_num, fun η hη ↦ Eventually.frequently ?_⟩
  have h1 : Tendsto (fun x : ℝ ↦ -(Real.log x * x ^ (1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)).neg
  filter_upwards [h1.eventually (gt_mem_nhds hη), Ioo_mem_nhdsGT (Real.exp_pos (-1))] with ε h2 hε
  have h0 := hε.1
  have e1 : logModulus ε = -(ε * Real.log ε) := by rw [logModulus, min_eq_left hε.2.le, Real.negMulLog]; ring
  have e2 : 1 / 2 * (logModulus ε / ε) = -(Real.log ε * (1 / 2)) := by rw [e1]; field_simp
  have e3 : Real.exp (-(Real.log ε * (1 / 2))) = (ε ^ (1 / 2 : ℝ))⁻¹ := by rw [Real.exp_neg, Real.rpow_def_of_pos h0]
  have e4 : ε ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ) = ε := by rw [← Real.rpow_add h0]; norm_num
  have e5 : 0 < ε ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos h0 _
  rw [e2, e3, e1]
  refine lt_of_eq_of_lt ?_ h2
  rw [← div_eq_mul_inv, div_eq_iff e5.ne']
  linear_combination Real.log ε * e4

/-- The computation: if `ω₁(s) ≤ s (1 + 2 ω(ε)/ε)` for `s ≥ ε`, and `ω` satisfies the condition with an exponential, `ω₁` satisfies Osgood's. -/
theorem osgood_of_expSmall_of_le {ω₁ : ℝ → ℝ} (h1 : IsModulus ω₁) (hE : ExpSmall ω) (hle : ∀ ε > 0, ∀ s, ε ≤ s → ω₁ s ≤ s * (1 + 2 * (ω ε / ε)))
    (h0 : ∀ ε > 0, 0 ≤ ω ε) : Osgood ω₁ := by
  intro hI
  obtain ⟨T, hT, hE⟩ := hE
  -- the integral on `]0, r]` is small
  have hc : ContinuousOn (fun x ↦ ∫ s in Ioc 0 x, (ω₁ s)⁻¹) (Icc 0 1) :=
    intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc).2 hI)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫ s in Ioc 0 r, (ω₁ s)⁻¹ < T / 4 := by
    have h3 := (hc 0 ⟨le_rfl, zero_le_one⟩).tendsto
    simp only [Ioc_self, Measure.restrict_empty, integral_zero_measure] at h3
    have h4 := h3.eventually (gt_mem_nhds (by positivity : 0 < T / 4))
    refine Filter.Eventually.filter_mono ?_ h4
    exact (nhdsWithin_le_iff).2 (Icc_mem_nhdsGT one_pos)
  obtain ⟨r, hr, hr0, hr1⟩ := (h2.and (Ioo_mem_nhdsGT one_pos)).exists
  have hsmall : 0 < min (r * Real.exp (-(3 * T / 4))) (r ^ 2 * Real.exp (-(T / 2))) := by positivity
  obtain ⟨ε, hε, hε0, hε1⟩ := ((hE 1 one_pos).and_eventually (Ioo_mem_nhdsGT hsmall)).exists
  have hεa := hε1.trans_le (min_le_left _ _)
  have hεb := hε1.trans_le (min_le_right _ _)
  have hεr : ε < r := hεa.trans_le (mul_le_of_le_one_right hr0.le (Real.exp_le_one_iff.2 (by linarith)))
  set lam := ω ε / ε with hlam
  have hlam0 : 0 ≤ lam := div_nonneg (h0 ε hε0) hε0.le
  have hωε : ω ε = ε * lam := by rw [hlam]; field_simp
  set L := Real.log (r / ε) with hL
  have hre : r / ε = Real.exp L := (Real.exp_log (by positivity)).symm
  -- the lower bound
  have h3 : L / (1 + 2 * lam) < T / 4 := by
    refine lt_of_le_of_lt ?_ hr
    have h4 : L / (1 + 2 * lam) = ∫ s in ε..r, s⁻¹ * (1 + 2 * lam)⁻¹ := by
      rw [intervalIntegral.integral_mul_const, integral_inv_of_pos hε0 hr0]; rfl
    rw [h4, intervalIntegral.integral_of_le hεr.le]
    have hi : IntegrableOn (fun s ↦ (ω₁ s)⁻¹) (Ioc 0 r) := hI.mono_set (Ioc_subset_Ioc_right hr1.le)
    have hi2 : IntegrableOn (fun s : ℝ ↦ s⁻¹ * (1 + 2 * lam)⁻¹) (Ioc ε r) := by
      have : ContinuousOn (fun s : ℝ ↦ s⁻¹ * (1 + 2 * lam)⁻¹) (Icc ε r) :=
        (continuousOn_id.inv₀ fun s hs ↦ (hε0.trans_le hs.1).ne').mul continuousOn_const
      exact this.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine (setIntegral_mono_on hi2 (hi.mono_set (Ioc_subset_Ioc_left hε0.le)) measurableSet_Ioc fun s hs ↦ ?_).trans
      (setIntegral_mono_set hi ?_ (Ioc_subset_Ioc_left hε0.le).eventuallyLE)
    · have hs0 := hε0.trans hs.1
      rw [← mul_inv]
      exact inv_anti₀ (h1.pos s hs0) (hle ε hε0 s hs.1.le)
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs ↦ inv_nonneg.2 (h1.pos s hs.1).le)
  rw [div_lt_iff₀ (by linarith)] at h3
  have hL1 : 3 * T / 4 < L := by
    rw [← Real.exp_lt_exp, ← hre, lt_div_iff₀ hε0]
    have h4 := mul_lt_mul_of_pos_left hεa (Real.exp_pos (3 * T / 4))
    have h5 : Real.exp (3 * T / 4) * (r * Real.exp (-(3 * T / 4))) = r := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have hlam1 : 1 < lam := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hT.le
    linarith
  have h6 : 2 * L - T / 2 < T * lam := by linarith
  have h7 : (r / ε) ^ 2 * Real.exp (-(T / 2)) ≤ Real.exp (T * lam) := by
    rw [hre, ← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have h8 : 1 < ω ε * Real.exp (T * lam) := by
    have e1 : 1 < ε * ((r / ε) ^ 2 * Real.exp (-(T / 2))) := by
      have : ε * ((r / ε) ^ 2 * Real.exp (-(T / 2))) = r ^ 2 * Real.exp (-(T / 2)) / ε := by field_simp
      rw [this, lt_div_iff₀ hε0]; linarith
    have e2 := mul_le_mul_of_nonneg_left h7 hε0.le
    have e3 : ε * Real.exp (T * lam) ≤ ω ε * Real.exp (T * lam) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [hωε]; exact le_mul_of_one_le_right hε0.le hlam1.le
    linarith
  exact absurd hε (not_lt.2 h8.le)

/-- **For a concave modulus the condition with an exponential implies Osgood's condition.** -/
theorem IsConcaveModulus.osgood_of_expSmall (h : IsConcaveModulus ω) (hE : ExpSmall ω) : Osgood ω := by
  refine osgood_of_expSmall_of_le h.isModulus hE (fun ε hε s hs ↦ ?_) fun ε hε ↦ (h.pos ε hε).le
  have hs0 := hε.trans_le hs
  have h1 := h.concaveOn.2 (show s ∈ Ici 0 from hs0.le) (show (0 : ℝ) ∈ Ici 0 from self_mem_Ici) (div_nonneg hε.le hs0.le)
    (sub_nonneg.2 ((div_le_one hs0).2 hs)) (add_sub_cancel _ _)
  simp only [smul_eq_mul, h.zero, mul_zero, add_zero, div_mul_cancel₀ ε hs0.ne'] at h1
  have h2 : ω s ≤ s * (ω ε / ε) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs0] at h1
    rw [mul_div_assoc', le_div_iff₀ hε]; linarith
  have h3 : 0 ≤ s * (ω ε / ε) := mul_nonneg hs0.le (div_nonneg (h.pos ε hε).le hε.le)
  linarith

/-! ### A modulus which is not concave -/

/-- `s + inf_{t > 0} (1 + s/t) ω(t)`. -/
def chainModulus (ω : ℝ → ℝ) (s : ℝ) : ℝ := s + ⨅ t : Ioi (0 : ℝ), (1 + s / t) * ω t

section Chain

variable (h : IsModulus ω)
include h

private theorem chain_nonneg {s : ℝ} (hs : 0 ≤ s) (t : Ioi (0 : ℝ)) : 0 ≤ (1 + s / t) * ω t := by
  have h1 : (0 : ℝ) < t := t.2
  have := h.pos _ h1
  positivity

private theorem bddBelow_chain {s : ℝ} (hs : 0 ≤ s) : BddBelow (range fun t : Ioi (0 : ℝ) ↦ (1 + s / t) * ω t) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact chain_nonneg h hs t⟩

private theorem iInf_chain_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ ⨅ t : Ioi (0 : ℝ), (1 + s / t) * ω t :=
  haveI : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.2 one_pos⟩⟩
  le_ciInf fun t ↦ chain_nonneg h hs t

theorem chainModulus_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) : chainModulus ω s ≤ s + (1 + s / t) * ω t :=
  add_le_add le_rfl (ciInf_le (bddBelow_chain h hs) ⟨t, ht⟩)

/-- It is a concave modulus of continuity. -/
theorem IsModulus.isConcaveModulus_chainModulus : IsConcaveModulus (chainModulus ω) := by
  haveI : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.2 one_pos⟩⟩
  have hω0 : Tendsto ω (𝓝[>] 0) (𝓝 0) := by
    have := (h.continuousOn 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    rwa [h.zero] at this
  have hconc : ConcaveOn ℝ (Ici 0) (chainModulus ω) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx : 0 ≤ x := hx
    have hy : 0 ≤ y := hy
    have h1 : a * (⨅ t : Ioi (0 : ℝ), (1 + x / t) * ω t) + b * (⨅ t : Ioi (0 : ℝ), (1 + y / t) * ω t) ≤ ⨅ t : Ioi (0 : ℝ), (1 + (a * x + b * y) / t) * ω t := by
      refine le_ciInf fun t ↦ ?_
      have e1 := mul_le_mul_of_nonneg_left (ciInf_le (bddBelow_chain h hx) t) ha
      have e2 := mul_le_mul_of_nonneg_left (ciInf_le (bddBelow_chain h hy) t) hb
      refine (add_le_add e1 e2).trans_eq ?_
      linear_combination ω t * hab
    simp only [chainModulus, smul_eq_mul]
    linarith
  have hzero : chainModulus ω 0 = 0 := by
    refine le_antisymm ?_ (add_nonneg le_rfl (iInf_chain_nonneg h le_rfl))
    refine ge_of_tendsto hω0 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using chainModulus_le h le_rfl (mem_Ioi.1 ht)
  refine ⟨fun s hs ↦ ?_, hconc, hzero, fun s hs ↦ add_pos_of_pos_of_nonneg hs (iInf_chain_nonneg h hs.le)⟩
  rcases (show (0 : ℝ) ≤ s from hs).eq_or_lt with h0 | h0
  · subst h0
    rw [ContinuousWithinAt, hzero, ← Ioi_insert, nhdsWithin_insert, tendsto_sup]
    refine ⟨by rw [tendsto_pure_left]; intro t ht; rw [hzero]; exact mem_of_mem_nhds ht, ?_⟩
    have h1 : Tendsto (fun s ↦ s + 2 * ω s) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (α := ℝ) (x := 𝓝 0))).add (hω0.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact add_nonneg (le_of_lt ht) (iInf_chain_nonneg h (le_of_lt ht))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : 0 < t := ht
      have := chainModulus_le h ht.le ht
      rw [div_self ht.ne'] at this
      linarith
  · have h1 : ContinuousOn (chainModulus ω) (interior (Ici 0)) := hconc.continuousOn_interior
    rw [interior_Ici] at h1
    exact (h1.continuousAt (Ioi_mem_nhds h0)).continuousWithinAt

/-- **A function on a convex set which has the modulus `C ω` has the modulus `C chainModulus ω`.** -/
theorem IsModulus.norm_sub_le_chainModulus {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] {G : E → F} {s : Set E} (hs : Convex ℝ s)
    {C : ℝ} (hC : 0 ≤ C) (hG : ∀ x ∈ s, ∀ y ∈ s, ‖G x - G y‖ ≤ C * ω ‖x - y‖) : ∀ x ∈ s, ∀ y ∈ s, ‖G x - G y‖ ≤ C * chainModulus ω ‖x - y‖ := by
  intro x hx y hy
  haveI : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.2 one_pos⟩⟩
  have key : ∀ t : ℝ, 0 < t → ‖G x - G y‖ ≤ C * ((1 + ‖x - y‖ / t) * ω t) := fun t ht ↦ by
    have hCω : 0 ≤ C * ω t := mul_nonneg hC (h.pos t ht).le
    set n := ⌈‖x - y‖ / t⌉₊ with hn
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have h1 : ‖x - y‖ / t ≤ 0 := Nat.ceil_eq_zero.1 h0
      have h2 : ‖x - y‖ = 0 := le_antisymm (by rw [div_le_iff₀ ht] at h1; linarith) (norm_nonneg _)
      rw [sub_eq_zero.1 (norm_eq_zero.1 h2), sub_self, norm_zero, sub_self, norm_zero, zero_div, add_zero, one_mul]
      exact hCω
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h0
    set z : ℕ → E := fun i ↦ x + ((i : ℝ) / n) • (y - x) with hz
    have hzs : ∀ i, i ≤ n → z i ∈ s := fun i hi ↦
      hs.add_smul_sub_mem hx hy ⟨by positivity, (div_le_one hn0).2 (by exact_mod_cast hi)⟩
    have hstep : ∀ i, ‖z i - z (i + 1)‖ ≤ t := fun i ↦ by
      have e1 : z i - z (i + 1) = (-(1 / n : ℝ)) • (y - x) := by
        simp only [hz]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring
      rw [e1, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), norm_sub_rev, one_div, inv_mul_le_iff₀ hn0]
      have := Nat.le_ceil (‖x - y‖ / t)
      rw [div_le_iff₀ ht] at this
      exact this
    have hsum : ∀ i, i ≤ n → ‖G x - G (z i)‖ ≤ i * (C * ω t) := fun i ↦ by
      induction i with
      | zero => intro _; simp [hz]
      | succ i ih =>
        intro hi
        have e1 := ih (by omega)
        have e2 := (hG _ (hzs i (by omega)) _ (hzs (i + 1) hi)).trans
          (mul_le_mul_of_nonneg_left (h.monotoneOn (mem_Ici.2 (norm_nonneg _)) ht.le (hstep i)) hC)
        have e3 : ‖G x - G (z (i + 1))‖ ≤ ‖G x - G (z i)‖ + ‖G (z i) - G (z (i + 1))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        push_cast
        linarith
    have h1 := hsum n le_rfl
    have h2 : z n = y := by simp [hz, div_self hn0.ne']
    rw [h2] at h1
    have h3 : (n : ℝ) ≤ 1 + ‖x - y‖ / t := by have := (Nat.ceil_lt_add_one (div_nonneg (norm_nonneg (x - y)) ht.le)).le; linarith
    have := mul_le_mul_of_nonneg_right h3 hCω
    linarith
  rcases hC.eq_or_lt with h0 | h0
  · have := key 1 one_pos
    rw [← h0, zero_mul] at this ⊢; exact this
  · have h1 : ‖G x - G y‖ / C ≤ ⨅ t : Ioi (0 : ℝ), (1 + ‖x - y‖ / t) * ω t := le_ciInf fun t ↦ by
      rw [div_le_iff₀ h0]; linarith [key t t.2]
    rw [div_le_iff₀ h0] at h1
    rw [chainModulus, mul_add]
    have := mul_nonneg hC (norm_nonneg (x - y))
    linarith

end Chain

/-- **With the condition with an exponential, the concave modulus satisfies Osgood's condition**, and `ω` need not be concave. -/
theorem ExpSmall.osgood_chainModulus {ω : ℝ → ℝ} (hE : ExpSmall ω) (h : IsModulus ω) : Osgood (chainModulus ω) := by
  refine osgood_of_expSmall_of_le h.isConcaveModulus_chainModulus.isModulus hE (fun ε hε s hs ↦ ?_) fun ε hε ↦ (h.pos ε hε).le
  refine (chainModulus_le h (hε.le.trans hs) hε).trans ?_
  have h1 : 1 ≤ s / ε := (one_le_div hε).2 hs
  have h2 := mul_le_mul_of_nonneg_right h1 (h.pos ε hε).le
  have h3 : s * (1 + 2 * (ω ε / ε)) = s + 2 * (s / ε * ω ε) := by ring
  rw [h3]; linarith

/-! ### `s log(1/s) log log(1/s)` -/

/-- **`s log(1/s) log log(1/s)`** on `[0, e^{-e}]`, and constant after. -/
def logLogModulus (s : ℝ) : ℝ := Real.negMulLog (min s (Real.exp (-Real.exp 1))) * Real.log (-Real.log (min s (Real.exp (-Real.exp 1))))

theorem logLogModulus_eq {s : ℝ} (hs : s ≤ Real.exp (-Real.exp 1)) : logLogModulus s = s * -Real.log s * Real.log (-Real.log s) := by
  rw [logLogModulus, min_eq_left hs, Real.negMulLog]; ring

/-- `log(1/s) ≥ e` and `log log(1/s) ≥ 1` there. -/
private theorem logLog_bounds {s : ℝ} (h0 : 0 < s) (hs : s ≤ Real.exp (-Real.exp 1)) : Real.exp 1 ≤ -Real.log s ∧ 1 ≤ Real.log (-Real.log s) := by
  have h1 := Real.log_le_log h0 hs
  rw [Real.log_exp] at h1
  have h2 : Real.exp 1 ≤ -Real.log s := by linarith
  refine ⟨h2, ?_⟩
  have := Real.log_le_log (Real.exp_pos 1) h2
  rwa [Real.log_exp] at this

private theorem two_le_exp_one : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith

theorem isModulus_logLogModulus : IsModulus logLogModulus := by
  set s₀ := Real.exp (-Real.exp 1) with hs₀
  have h00 : 0 < s₀ := Real.exp_pos _
  have hzero : logLogModulus 0 = 0 := by rw [logLogModulus, min_eq_left h00.le]; simp
  have hpos : ∀ s, 0 < s → 0 < logLogModulus s := fun s hs ↦ by
    have hm : 0 < min s s₀ := lt_min hs h00
    obtain ⟨h1, h2⟩ := logLog_bounds hm (min_le_right _ _)
    have h3 := Real.exp_pos 1
    rw [logLogModulus, Real.negMulLog, ← hs₀]
    have h4 : 0 < -Real.log (min s s₀) := h3.trans_le h1
    have h5 := mul_pos hm h4
    have h6 : 0 < Real.log (-Real.log (min s s₀)) := one_pos.trans_le h2
    have := mul_pos h5 h6
    linarith
  -- antitone in `y = log (1/s)`
  have hφ : AntitoneOn (fun y ↦ Real.exp (-y) * (y * Real.log y)) (Ici (Real.exp 1)) := by
    have hd : ∀ y ∈ Ici (Real.exp 1), HasDerivAt (fun y ↦ Real.exp (-y) * (y * Real.log y)) (Real.exp (-y) * (Real.log y + 1 - y * Real.log y)) y := fun y hy ↦ by
      have hy0 : 0 < y := (Real.exp_pos 1).trans_le hy
      have h1 : HasDerivAt (fun y ↦ Real.exp (-y)) (Real.exp (-y) * -1) y := (hasDerivAt_neg y).exp
      refine (h1.mul ((hasDerivAt_id y).mul (Real.hasDerivAt_log hy0.ne'))).congr_deriv ?_
      simp only [id, Pi.mul_apply]
      field_simp
      ring
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    have hy := interior_subset hy
    rw [(hd y hy).deriv]
    have h1 : 1 ≤ Real.log y := by have := Real.log_le_log (Real.exp_pos 1) hy; rwa [Real.log_exp] at this
    have h2 : 2 ≤ y := two_le_exp_one.trans hy
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by nlinarith)
  have hval : ∀ s, 0 < s → logLogModulus s = (fun y ↦ Real.exp (-y) * (y * Real.log y)) (-Real.log (min s s₀)) := fun s hs ↦ by
    have hm : 0 < min s s₀ := lt_min hs h00
    simp only [logLogModulus, Real.negMulLog, ← hs₀, neg_neg, Real.exp_log hm]
    ring
  refine ⟨fun s hs ↦ ?_, fun a ha b hb hab ↦ ?_, hzero, hpos⟩
  · rcases (show (0 : ℝ) ≤ s from hs).eq_or_lt with h0 | h0
    · subst h0
      rw [ContinuousWithinAt, hzero, ← Ioi_insert, nhdsWithin_insert, tendsto_sup]
      refine ⟨by rw [tendsto_pure_left]; intro t ht; rw [hzero]; exact mem_of_mem_nhds ht, ?_⟩
      have h1 : Tendsto (fun x : ℝ ↦ (Real.log x * x ^ (1 / 2 : ℝ)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)).pow 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht using (hpos t ht).le
      · filter_upwards [Ioo_mem_nhdsGT h00] with t ht
        obtain ⟨h1, h2⟩ := logLog_bounds ht.1 ht.2.le
        have h3 : 0 < -Real.log t := (Real.exp_pos 1).trans_le h1
        have h4 : Real.log (-Real.log t) ≤ -Real.log t := (Real.log_le_sub_one_of_pos h3).trans (by linarith)
        have h5 : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by rw [← Real.rpow_add ht.1]; norm_num
        rw [logLogModulus_eq ht.2.le]
        have h6 : (Real.log t * t ^ (1 / 2 : ℝ)) ^ 2 = t * -Real.log t * -Real.log t := by linear_combination Real.log t ^ 2 * h5
        rw [h6]
        exact mul_le_mul_of_nonneg_left h4 (mul_nonneg ht.1.le h3.le)
    · have hm : 0 < min s s₀ := lt_min h0 h00
      obtain ⟨h1, -⟩ := logLog_bounds hm (min_le_right _ _)
      have h3 : 0 < -Real.log (min s s₀) := (Real.exp_pos 1).trans_le h1
      have hmc : ContinuousAt (fun s ↦ min s s₀) s := (continuous_id.min continuous_const).continuousAt
      have hlog : ContinuousAt (fun s ↦ -Real.log (min s s₀)) s := (hmc.log hm.ne').neg
      exact ((Real.continuous_negMulLog.continuousAt.comp hmc).mul (hlog.log h3.ne')).continuousWithinAt
  · rcases (show (0 : ℝ) ≤ a from ha).eq_or_lt with h0 | h0
    · subst h0
      rcases (show (0 : ℝ) ≤ b from hb).eq_or_lt with h1 | h1
      · rw [← h1]
      · rw [hzero]; exact (hpos b h1).le
    · have hb0 := h0.trans_le hab
      rw [hval a h0, hval b hb0]
      have hma : 0 < min a s₀ := lt_min h0 h00
      have hmb : 0 < min b s₀ := lt_min hb0 h00
      refine hφ (logLog_bounds hmb (min_le_right _ _)).1 (logLog_bounds hma (min_le_right _ _)).1 ?_
      exact neg_le_neg (Real.log_le_log hma (min_le_min hab le_rfl))

/-- **`s log(1/s) log log(1/s)` satisfies Osgood's condition.** -/
theorem osgood_logLogModulus : Osgood logLogModulus := by
  have h00 : 0 < Real.exp (-Real.exp 1) := Real.exp_pos _
  have hd : ∀ᶠ s : ℝ in 𝓝[>] 0, HasDerivAt (fun s ↦ Real.log (Real.log (-Real.log s))) (-(logLogModulus s)⁻¹) s := by
    filter_upwards [Ioo_mem_nhdsGT h00] with s hs
    obtain ⟨h1, h2⟩ := logLog_bounds hs.1 hs.2.le
    have h3 : 0 < -Real.log s := (Real.exp_pos 1).trans_le h1
    have h4 : 0 < Real.log (-Real.log s) := one_pos.trans_le h2
    have h5 : HasDerivAt (fun s ↦ Real.log (-Real.log s)) (-s⁻¹ / -Real.log s) s := (Real.hasDerivAt_log hs.1.ne').neg.log h3.ne'
    refine (h5.log h4.ne').congr_deriv ?_
    rw [logLogModulus_eq hs.2.le]
    have h6 : Real.log s ≠ 0 := by linarith
    have := hs.1.ne'
    have := h4.ne'
    field_simp
  refine not_integrableOn_of_tendsto_norm_atTop_of_deriv_isBigO_filter (f := fun s ↦ Real.log (Real.log (-Real.log s))) (𝓝[>] (0 : ℝ))
    (Ioc_mem_nhdsGT one_pos) (hd.mono fun s h ↦ h.differentiableAt) ?_ ?_
  · refine tendsto_norm_atTop_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)))
  · refine Asymptotics.IsBigO.of_bound 1 (hd.mono fun s h ↦ ?_)
    rw [h.deriv, norm_neg, one_mul]

/-- **It does not satisfy the condition with an exponential**, for any `T > 0`. -/
theorem not_expSmall_logLogModulus : ¬ ExpSmall logLogModulus := by
  rintro ⟨T, hT, hE⟩
  have h00 : 0 < Real.exp (-Real.exp 1) := Real.exp_pos _
  have hlim : Tendsto (fun s ↦ Real.log (-Real.log s)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  obtain ⟨ε, h1, h2, hε⟩ := ((hE 1 one_pos).and_eventually ((hlim.eventually_ge_atTop (1 / T)).and (Ioo_mem_nhdsGT h00))).exists
  obtain ⟨h3, h4⟩ := logLog_bounds hε.1 hε.2.le
  rw [logLogModulus_eq hε.2.le] at h1
  set L := -Real.log ε with hL
  have hL1 : 1 ≤ L := by linarith [two_le_exp_one]
  have e1 : ε * L * Real.log L / ε = L * Real.log L := by have := hε.1.ne'; field_simp
  have e2 : ε = Real.exp (-L) := by rw [hL, neg_neg, Real.exp_log hε.1]
  have e3 : 1 ≤ T * Real.log L := by rw [div_le_iff₀ hT] at h2; linarith
  have e4 : Real.exp L ≤ Real.exp (T * (L * Real.log L)) := Real.exp_le_exp.2 (by nlinarith)
  have e5 : 1 ≤ L * Real.log L := one_le_mul_of_one_le_of_one_le hL1 h4
  rw [e1] at h1
  refine absurd h1 (not_lt.2 ?_)
  have e6 : 1 = ε * Real.exp L := by rw [e2, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc (1 : ℝ) = ε * Real.exp L := e6
    _ ≤ ε * Real.exp (T * (L * Real.log L)) := mul_le_mul_of_nonneg_left e4 hε.1.le
    _ ≤ ε * L * Real.log L * Real.exp (T * (L * Real.log L)) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [mul_assoc]; exact le_mul_of_one_le_right hε.1.le e5

end Lorentz
