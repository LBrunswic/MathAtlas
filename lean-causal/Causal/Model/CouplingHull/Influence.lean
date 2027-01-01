import Causal.Model.CouplingHull.Dominates

/-!
# Coupling fills the hull: the influence of an event, for two coupled transports

Target `T-loc-coupling-hull` (`programme/roadmap.toml`); layer 3: a model. **No label is marked**: no label of `ETT.tex`. Result R12 of the author's catalogue of equations, in
dimension 1+1 and for transports in place of waves; `αβ < 0` is allowed (question Q9).

> *Two transports on ℝ × ℝ with speeds c₁ < c₂, coupled by constants (α,β) ≠ (0,0), have solutions which begin in an arbitrarily small disc and are not 0 near any given event
> between the two characteristics; without coupling they stay on the characteristics.*

* `feet c₁ c₂ p`: the closed interval between `x - c₁t` and `x - c₂t`, for `p = (t, x)`. `zero_mem_feet_iff`: for `t ≥ 0` the origin is in it iff `c₁t ≤ x ≤ c₂t`.
* **`coupling_fills_hull`** (1): `(α,β) ≠ (0,0)`, `t > 0`, `c₁t < x < c₂t`, `ε > 0`: a solution of class `C^∞` on the whole plane, `0` near each `(0, y)` with `|y| ≥ ε`, and not
  `0` **at** `(t, x)`. `exists_solution_ne_zero`: the same for any open set `O` of the initial line which meets the feet of `p`, and any sign of `t`.
* `eq_zero_of_feet`: a solution which is `0` on the feet of `p` is `0` at `p`. `uncoupled_eq`: without coupling, the two end points are enough.
* **`determined_iff_of_coupled`, `determined_iff_of_uncoupled`**: for `S ⊆ ℝ` closed, the initial condition on `S` determines the solution at `p` iff `S` contains all the feet of `p`
  (with a coupling), iff it contains the two end points (without).
* **`influence_of_coupled`, `influence_of_uncoupled`** (1), (3): the influence of the origin is the hull, or the two characteristics. **`influence_eq_hull_iff`**: it is the hull iff
  `(α, β) ≠ (0, 0)`.

## The proof

`W(p)` is the integral of `h` along the feet of `p`, with the weight `Φ₀(kt²θ(1-θ))`, which is analytic in `θ` and is `1` for `θ = 0`. So its zeros are isolated, also for `k < 0`, and a
hump `h` near a foot where it is not `0` gives `W(p) ≠ 0`.

## Hypothesis checklist

| the roadmap | here |
|---|---|
| a solution on `{t > ε}`, or with a source | ⚠ stronger: on the whole plane, without source; the small disc is replaced by a small interval of the initial line |
| not `0` near `p` | ⚠ stronger: not `0` at `p` |
| `(α, β) ≠ (0, 0)`, `αβ < 0` allowed | ✓ |
| `p` strictly between the characteristics | ✓; on them too in `influence_of_coupled` |

## SCOPE (disclosed)

* « Influence » is taken with the initial condition on the line `t = 0`, and both the past and the future: `influence` is the double cone. For `t ≥ 0` it is the hull (`zero_mem_feet_iff`).
* `S` is closed in the two equivalences.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter TopologicalSpace Metric
open scoped ContDiff Manifold

noncomputable section

namespace Causal.CouplingHull

variable {n : ℕ∞} {c₁ c₂ α β k : ℝ} {h : ℝ → ℝ} {w : ℝ × ℝ → ℝ × ℝ} {p q : ℝ × ℝ} {S O : Set ℝ}

/-! ### The feet of an event -/

/-- **The feet of `p = (t, x)`**: the closed interval between `x - c₁t` and `x - c₂t`; `t` may be negative. -/
def feet (c₁ c₂ : ℝ) (p : ℝ × ℝ) : Set ℝ := uIcc (p.2 - c₁ * p.1) (p.2 - c₂ * p.1)

/-- The foot of parameter `θ`. -/
def foot (c₁ c₂ : ℝ) (p : ℝ × ℝ) (θ : ℝ) : ℝ := p.2 - p.1 * (c₁ + θ * (c₂ - c₁))

theorem foot_zero : foot c₁ c₂ p 0 = p.2 - c₁ * p.1 := by unfold foot; ring

theorem foot_one : foot c₁ c₂ p 1 = p.2 - c₂ * p.1 := by unfold foot; ring

theorem continuous_foot : Continuous fun z : (ℝ × ℝ) × ℝ ↦ foot c₁ c₂ z.1 z.2 := by unfold foot; fun_prop

theorem feet_eq_image : feet c₁ c₂ p = foot c₁ c₂ p '' Icc 0 1 := by
  rw [feet, ← segment_eq_uIcc, segment_eq_image']
  refine image_congr fun θ _ ↦ ?_
  simp only [foot, smul_eq_mul]; ring

theorem feet_slice (x : ℝ) : feet c₁ c₂ (0, x) = {x} := by simp [feet]

theorem feet_swap : feet c₂ c₁ p = feet c₁ c₂ p := uIcc_comm _ _

theorem feet_neg : feet c₁ c₂ (-p) = -feet c₁ c₂ p := by
  rw [feet_eq_image, feet_eq_image]
  ext s
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ, hθ, by simp only [foot, Prod.fst_neg, Prod.snd_neg]; ring⟩
  · rintro ⟨θ, hθ, h⟩
    exact ⟨θ, hθ, by rw [← neg_neg s, ← h]; simp only [foot, Prod.fst_neg, Prod.snd_neg]; ring⟩

/-- For `t ≥ 0`: the origin is a foot of `(t, x)` iff `c₁t ≤ x ≤ c₂t`. -/
theorem zero_mem_feet_iff (hc : c₁ ≤ c₂) (ht : 0 ≤ p.1) : (0 : ℝ) ∈ feet c₁ c₂ p ↔ c₁ * p.1 ≤ p.2 ∧ p.2 ≤ c₂ * p.1 := by
  have := mul_le_mul_of_nonneg_right hc ht
  rw [feet, mem_uIcc]
  constructor
  · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
  · rintro ⟨h1, h2⟩; exact Or.inr ⟨by linarith, by linarith⟩

/-- In general: the two sides of the double cone. -/
theorem zero_mem_feet_iff' : (0 : ℝ) ∈ feet c₁ c₂ p ↔ (p.2 - c₁ * p.1) * (p.2 - c₂ * p.1) ≤ 0 := by
  rw [feet, mem_uIcc, mul_nonpos_iff]
  tauto

/-! ### Where the explicit solutions are `0` -/

theorem sol_eq_zero (hh : ∀ θ ∈ Icc (0 : ℝ) 1, h (foot c₁ c₂ p θ) = 0) : sol₁ c₁ c₂ α β h p = 0 ∧ sol₂ c₁ c₂ α β h p = 0 := by
  have h0 : ∀ θ ∈ uIcc (0 : ℝ) 1, h (p.2 - p.1 * (c₁ + θ * (c₂ - c₁))) = 0 := fun θ hθ ↦ hh θ (by rwa [uIcc_of_le zero_le_one] at hθ)
  have h0' : ∀ θ ∈ uIcc (0 : ℝ) 1, h (p.2 - p.1 * (c₂ + θ * (c₁ - c₂))) = 0 := fun θ hθ ↦ by
    rw [uIcc_of_le zero_le_one] at hθ
    have := hh (1 - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    rw [← this]; congr 1; unfold foot; ring
  have hW : ∀ k, wFun k c₁ c₂ h p = 0 := fun k ↦ by
    rw [wFun, intervalIntegral.integral_congr (g := fun _ ↦ 0) fun θ hθ ↦ by simp only [wInt, h0 θ hθ, mul_zero]]
    simp
  have hV : ∀ k, vFun k c₁ c₂ h p = 0 := fun k ↦ by
    rw [vFun, intervalIntegral.integral_congr (g := fun _ ↦ 0) fun θ hθ ↦ by simp only [vInt, h0 θ hθ, mul_zero],
      ← foot_one (c₁ := c₁), hh 1 ⟨zero_le_one, le_rfl⟩]
    simp
  have hV' : ∀ k, vFun k c₂ c₁ h p = 0 := fun k ↦ by
    rw [vFun, intervalIntegral.integral_congr (g := fun _ ↦ 0) fun θ hθ ↦ by simp only [vInt, h0' θ hθ, mul_zero],
      ← foot_zero (c₂ := c₂), hh 0 ⟨le_rfl, zero_le_one⟩]
    simp
  exact ⟨by simp [sol₁, hW, hV'], by simp [sol₂, hW, hV]⟩

/-- If the support of the initial condition does not meet the feet of `q`, the solution is `0` near `q`. -/
theorem sol_eventually_zero (hh : Disjoint (feet c₁ c₂ q) (tsupport h)) :
    (∀ᶠ z in 𝓝 q, sol₁ c₁ c₂ α β h z = 0) ∧ ∀ᶠ z in 𝓝 q, sol₂ c₁ c₂ α β h z = 0 := by
  have h1 : ∀ᶠ z in 𝓝 q, ∀ θ ∈ Icc (0 : ℝ) 1, h (foot c₁ c₂ z θ) = 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ ↦ ?_
    have h2 : foot c₁ c₂ q θ ∈ (tsupport h)ᶜ := disjoint_left.1 hh (feet_eq_image ▸ mem_image_of_mem _ hθ)
    have h3 := (continuous_foot (c₁ := c₁) (c₂ := c₂)).continuousAt.preimage_mem_nhds (x := (q, θ))
      ((isClosed_tsupport h).isOpen_compl.mem_nhds h2)
    filter_upwards [h3] with z hz using image_eq_zero_of_notMem_tsupport hz
  exact ⟨h1.mono fun z hz ↦ (sol_eq_zero hz).1, h1.mono fun z hz ↦ (sol_eq_zero hz).2⟩

/-! ### Not `0` at a given event -/

/-- **`W` is not `0` at `p`**, for some hump `h ≥ 0` in an open set which contains a foot of `p` between the two characteristics. `k` may be negative. -/
theorem exists_wFun_ne_zero (k : ℝ) (hc : c₁ ≠ c₂) (hp : p.1 ≠ 0) (hO : IsOpen O) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (h0 : foot c₁ c₂ p θ₀ ∈ O) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ tsupport h ⊆ O ∧ wFun k c₁ c₂ h p ≠ 0 := by
  have hd : c₂ - c₁ ≠ 0 := sub_ne_zero.2 hc.symm
  have hfc : Continuous (foot c₁ c₂ p) := continuous_foot.comp (by fun_prop : Continuous fun θ : ℝ ↦ (p, θ))
  set F : ℝ → ℝ := fun θ ↦ ser 0 (k * p.1 ^ 2 * θ * (1 - θ)) with hF
  have hFc : Continuous F := (contDiff_ser 0).continuous.comp (by fun_prop)
  have hev : ∀ᶠ θ in 𝓝 θ₀, θ ∈ Ioo (0 : ℝ) 1 ∧ foot c₁ c₂ p θ ∈ O := inter_mem (isOpen_Ioo.mem_nhds hθ₀) ((hO.preimage hfc).mem_nhds h0)
  obtain ⟨θ₁, h1, h2, h3⟩ := ((frequently_ser_ne_zero (k * p.1 ^ 2) θ₀).and_eventually hev).exists
  -- the inverse of `foot`
  set g : ℝ → ℝ := fun s ↦ ((p.2 - s) / p.1 - c₁) / (c₂ - c₁) with hg
  have hgc : Continuous g := by fun_prop
  have hgf : ∀ θ, g (foot c₁ c₂ p θ) = θ := fun θ ↦ by
    simp only [hg, foot, sub_sub_cancel, mul_div_cancel_left₀ _ hp, add_sub_cancel_left, mul_div_cancel_right₀ _ hd]
  have hN : IsOpen {θ | 0 < F θ₁ * F θ} := isOpen_lt continuous_const (by fun_prop)
  have hN1 : θ₁ ∈ {θ | 0 < F θ₁ * F θ} := mul_self_pos.2 h1
  obtain ⟨f, hf1, -, hf2, hf3, hf4⟩ := exists_contDiff_tsupport_subset (n := ⊤) (x := foot c₁ c₂ p θ₁) (s := O ∩ g ⁻¹' {θ | 0 < F θ₁ * F θ})
    (inter_mem (hO.mem_nhds h3) ((hN.preimage hgc).mem_nhds (by rw [mem_preimage, hgf]; exact hN1)))
  refine ⟨f, hf2, hf1.trans inter_subset_left, fun h4 ↦ ?_⟩
  have hfc' := hf2.continuous
  have hf0 : ∀ s, 0 ≤ f s := fun s ↦ (hf3 (mem_range_self s)).1
  have hpos : 0 < ∫ θ in (0 : ℝ)..1, F θ₁ * F θ * f (foot c₁ c₂ p θ) := by
    refine intervalIntegral.integral_pos zero_lt_one (by fun_prop : Continuous fun θ ↦ F θ₁ * F θ * f (foot c₁ c₂ p θ)).continuousOn (fun θ _ ↦ ?_) ⟨θ₁, Ioo_subset_Icc_self h2, ?_⟩
    · by_cases h5 : foot c₁ c₂ p θ ∈ tsupport f
      · have h6 := (hf1 h5).2
        rw [mem_preimage, hgf] at h6
        exact mul_nonneg h6.le (hf0 _)
      · rw [image_eq_zero_of_notMem_tsupport h5, mul_zero]
    · rw [hf4, mul_one]; exact hN1
  have h5 : F θ₁ * wFun k c₁ c₂ f p = p.1 * ∫ θ in (0 : ℝ)..1, F θ₁ * F θ * f (foot c₁ c₂ p θ) := by
    rw [wFun, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [wInt, hF, foot]; ring
  rw [h4, mul_zero] at h5
  exact (mul_ne_zero hp hpos.ne') h5.symm

/-- A hump at a point of an open set. -/
theorem exists_hump (hO : IsOpen O) {s : ℝ} (hs : s ∈ O) : ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ tsupport h ⊆ O ∧ h s = 1 :=
  let ⟨f, h1, _, h3, _, h5⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hO.mem_nhds hs)
  ⟨f, h3, h1, h5⟩

/-- **With a coupling, each foot counts**: if `(α, β) ≠ (0, 0)` and the open set `O ⊆ ℝ` meets the feet of `p`, there is a solution of class `C^∞` on the whole
plane, which is `0` near each event whose feet are not in `O` — so near `(0, x)` for each `x ∉ O` — and which is not `0` at `p`. -/
theorem exists_solution_ne_zero (hc : c₁ ≠ c₂) (hab : α ≠ 0 ∨ β ≠ 0) (hO : IsOpen O) (hp : (feet c₁ c₂ p ∩ O).Nonempty) :
    ∃ w, (equation n c₁ c₂ α β).IsSolution w ∧ ContDiff ℝ ∞ w ∧ (∀ q, Disjoint (feet c₁ c₂ q) O → ∀ᶠ z in 𝓝 q, w z = 0) ∧ w p ≠ 0 := by
  have hsm : ∀ {h : ℝ → ℝ}, ContDiff ℝ ∞ h → ContDiff ℝ ∞ (sol₁ c₁ c₂ α β h) ∧ ContDiff ℝ ∞ (sol₂ c₁ c₂ α β h) := fun hh ↦
    ⟨(contDiff_vFun hh).prodMk (contDiff_const.mul (contDiff_wFun hh)), (contDiff_const.mul (contDiff_wFun hh)).prodMk (contDiff_vFun hh)⟩
  by_cases ht : p.1 = 0
  · obtain ⟨t, x⟩ := p
    simp only at ht
    subst ht
    rw [feet_slice] at hp
    obtain ⟨_, rfl, hx⟩ := hp
    obtain ⟨h, h1, h2, h3⟩ := exists_hump hO hx
    refine ⟨_, sol₂_isSolution h1, (hsm h1).2, fun q hq ↦ (sol_eventually_zero (hq.mono_right h2)).2, fun h4 ↦ ?_⟩
    rw [sol₂_slice, h3] at h4
    exact one_ne_zero (congrArg Prod.snd h4)
  · obtain ⟨θ₀, hθ₀, h0⟩ : ∃ θ₀ ∈ Ioo (0 : ℝ) 1, foot c₁ c₂ p θ₀ ∈ O := by
      rw [feet_eq_image] at hp
      obtain ⟨_, ⟨θ, hθ, rfl⟩, hθO⟩ := hp
      rw [← closure_Ioo zero_ne_one] at hθ
      have hfc : Continuous (foot c₁ c₂ p) := continuous_foot.comp (by fun_prop : Continuous fun θ : ℝ ↦ (p, θ))
      obtain ⟨θ₀, h1, h2⟩ := mem_closure_iff.1 hθ _ (hO.preimage hfc) hθO
      exact ⟨θ₀, h2, h1⟩
    obtain ⟨h, h1, h2, h3⟩ := exists_wFun_ne_zero (α * β) hc ht hO hθ₀ h0
    rcases hab with hα | hβ
    · exact ⟨_, sol₂_isSolution h1, (hsm h1).2, fun q hq ↦ (sol_eventually_zero (hq.mono_right h2)).2, fun h4 ↦ mul_ne_zero hα h3 (congrArg Prod.fst h4)⟩
    · exact ⟨_, sol₁_isSolution h1, (hsm h1).1, fun q hq ↦ (sol_eventually_zero (hq.mono_right h2)).1, fun h4 ↦ mul_ne_zero hβ h3 (congrArg Prod.snd h4)⟩

/-- **Coupling fills the hull** (1): `(α, β) ≠ (0, 0)`. For each event `p = (t, x)` with `t > 0` and `c₁t < x < c₂t`, and each `ε > 0`, there is a solution of class `C^∞`
on the whole of `ℝ × ℝ` which is `0` near each `(0, y)` with `|y| ≥ ε`, and is not `0` at `p`. -/
theorem coupling_fills_hull (hab : α ≠ 0 ∨ β ≠ 0) (hp : 0 < p.1) (h1 : c₁ * p.1 < p.2) (h2 : p.2 < c₂ * p.1) {ε : ℝ} (hε : 0 < ε) :
    ∃ w, (equation ⊤ c₁ c₂ α β).IsSolution w ∧ (∀ y, ε ≤ |y| → ∀ᶠ z in 𝓝 ((0, y) : ℝ × ℝ), w z = 0) ∧ w p ≠ 0 := by
  have hc : c₁ < c₂ := lt_of_mul_lt_mul_right (h1.trans h2) hp.le
  obtain ⟨w, hw, -, h3, h4⟩ := exists_solution_ne_zero (n := ⊤) (p := p) hc.ne hab (isOpen_ball (x := (0 : ℝ)) (ε := ε))
    ⟨0, (zero_mem_feet_iff hc.le hp.le).2 ⟨h1.le, h2.le⟩, mem_ball_self hε⟩
  refine ⟨w, hw, fun y hy ↦ h3 _ ?_, h4⟩
  rw [feet_slice, disjoint_singleton_left, mem_ball_zero_iff, Real.norm_eq_abs, not_lt]
  exact hy

/-! ### What the initial condition determines -/

/-- **A solution which is `0` on the feet of `p`, at the time `0`, is `0` at `p`**, with or without coupling. -/
theorem eq_zero_of_feet (hn : 1 ≤ n) (hc : c₁ ≤ c₂) (hw : (equation n c₁ c₂ α β).IsSolution w) (h0 : ∀ x ∈ feet c₁ c₂ p, w (0, x) = 0) : w p = 0 := by
  have key : ∀ {α β : ℝ} {w : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}, (∀ z, CoupledAt n c₁ c₂ α β w z) → 0 ≤ p.1 → (∀ x ∈ feet c₁ c₂ p, w (0, x) = 0) → w p = 0 := by
    intro α β w p hw hp h0
    refine eq_zero_of_tri (t₀ := 0) hn hc hp (fun y _ ↦ hw y) fun y hy hy0 ↦ ?_
    obtain ⟨t, x⟩ := y
    obtain ⟨-, -, h3, h4⟩ := hy
    simp only at hy0 h3 h4
    subst hy0
    rw [sub_zero] at h3 h4
    exact h0 x (mem_uIcc.2 (Or.inr ⟨h3, h4⟩))
  have hw' := equation_isSolution_iff.1 hw
  rcases le_total 0 p.1 with hp | hp
  · exact key hw' hp h0
  · have := key (w := fun z ↦ w (-z)) (p := -p) (fun z ↦ (hw' (-z)).reflect) (neg_nonneg.2 hp) fun x hx ↦ by
      rw [feet_neg] at hx
      have := h0 (-x) hx
      rwa [Prod.neg_mk, neg_zero]
    rwa [neg_neg] at this

/-- **Without coupling, the value at `p` is given by the two end points of the feet.** -/
theorem uncoupled_eq (hn : 1 ≤ n) (hw : (equation n c₁ c₂ 0 0).IsSolution w) (p : ℝ × ℝ) :
    w p = ((w (0, p.2 - c₁ * p.1)).1, (w (0, p.2 - c₂ * p.1)).2) := by
  have hn' : (n : ℕ∞ω) ≠ 0 := by
    have : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
    exact_mod_cast this
  have hw' := equation_isSolution_iff.1 hw
  have hder : ∀ c s, HasDerivAt (fun s ↦ w (s, p.2 - c * (p.1 - s))) (fderiv ℝ w (s, p.2 - c * (p.1 - s)) (1, c)) s := fun c s ↦ by
    have h3 : HasDerivAt (fun s : ℝ ↦ ((s, p.2 - c * (p.1 - s)) : ℝ × ℝ)) (1, c) s :=
      (hasDerivAt_id s).prodMk ((((hasDerivAt_id s).const_sub p.1).const_mul c).const_sub p.2 |>.congr_deriv (by simp))
    exact ((hw' _).1.differentiableAt hn').hasFDerivAt.comp_hasDerivAt s h3
  have hfst : ∀ s, HasDerivAt (fun s ↦ (w (s, p.2 - c₁ * (p.1 - s))).1) (fderiv ℝ w (s, p.2 - c₁ * (p.1 - s)) (1, c₁)).1 s := fun s ↦ (hder c₁ s).fst
  have hsnd : ∀ s, HasDerivAt (fun s ↦ (w (s, p.2 - c₂ * (p.1 - s))).2) (fderiv ℝ w (s, p.2 - c₂ * (p.1 - s)) (1, c₂)).2 s := fun s ↦ (hder c₂ s).snd
  have h1 := is_const_of_deriv_eq_zero (f := fun s ↦ (w (s, p.2 - c₁ * (p.1 - s))).1) (fun s ↦ (hfst s).differentiableAt)
    (fun s ↦ (hfst s).deriv.trans ((hw' _).2.1.trans (zero_mul _))) p.1 0
  have h2 := is_const_of_deriv_eq_zero (f := fun s ↦ (w (s, p.2 - c₂ * (p.1 - s))).2) (fun s ↦ (hsnd s).differentiableAt)
    (fun s ↦ (hsnd s).deriv.trans ((hw' _).2.2.trans (zero_mul _))) p.1 0
  simp only [sub_self, mul_zero, sub_zero] at h1 h2
  exact Prod.ext h1 h2

/-- **With a coupling**: for `S ⊆ ℝ` closed, the initial condition on `S` determines the solution at `p` iff **all** the feet of `p` are in `S`. -/
theorem determined_iff_of_coupled (hn : 1 ≤ n) (hc : c₁ < c₂) (hab : α ≠ 0 ∨ β ≠ 0) (hS : IsClosed S) :
    (∀ w, (equation n c₁ c₂ α β).IsSolution w → (∀ x ∈ S, w (0, x) = 0) → w p = 0) ↔ feet c₁ c₂ p ⊆ S := by
  refine ⟨fun h ↦ ?_, fun h w hw h0 ↦ eq_zero_of_feet hn hc.le hw fun x hx ↦ h0 x (h hx)⟩
  by_contra hcon
  obtain ⟨x, hx, hxS⟩ := not_subset.1 hcon
  obtain ⟨w, hw, -, h1, h2⟩ := exists_solution_ne_zero (n := n) hc.ne hab hS.isOpen_compl ⟨x, hx, hxS⟩
  refine h2 (h w hw fun y hy ↦ (h1 (0, y) ?_).self_of_nhds)
  rw [feet_slice, disjoint_singleton_left]; exact fun h ↦ h hy

/-- **Without coupling**: iff the **two end points** are in `S`. -/
theorem determined_iff_of_uncoupled (hn : 1 ≤ n) (hS : IsClosed S) :
    (∀ w, (equation n c₁ c₂ 0 0).IsSolution w → (∀ x ∈ S, w (0, x) = 0) → w p = 0) ↔ p.2 - c₁ * p.1 ∈ S ∧ p.2 - c₂ * p.1 ∈ S := by
  constructor
  · refine fun h ↦ ⟨?_, ?_⟩ <;> by_contra hcon
    · obtain ⟨f, h1, h2, h3⟩ := exists_hump hS.isOpen_compl hcon
      have h4 := h _ (sol₁_isSolution h1) fun x hx ↦ by
        rw [sol₁_slice, image_eq_zero_of_notMem_tsupport fun h ↦ h2 h hx]; rfl
      have h5 : vFun (0 * 0) c₂ c₁ f p = 0 := congrArg Prod.fst h4
      rw [vFun, h3] at h5
      simp at h5
    · obtain ⟨f, h1, h2, h3⟩ := exists_hump hS.isOpen_compl hcon
      have h4 := h _ (sol₂_isSolution h1) fun x hx ↦ by
        rw [sol₂_slice, image_eq_zero_of_notMem_tsupport fun h ↦ h2 h hx]; rfl
      have h5 : vFun (0 * 0) c₁ c₂ f p = 0 := congrArg Prod.snd h4
      rw [vFun, h3] at h5
      simp at h5
  · rintro ⟨h1, h2⟩ w hw h0
    rw [uncoupled_eq hn hw, h0 _ h1, h0 _ h2]

/-! ### The influence of the origin -/

/-- **The domain of influence of the origin**, in the past and in the future: the `p` such that, for each `ε > 0`, some solution on the whole plane is `0` near each
`(0, x)` with `|x| ≥ ε`, and is not `0` near `p`. -/
def influence (n : ℕ∞) (c₁ c₂ α β : ℝ) : Set (ℝ × ℝ) :=
  {p | ∀ ε > 0, ∃ w, (equation n c₁ c₂ α β).IsSolution w ∧ (∀ x, ε ≤ |x| → ∀ᶠ z in 𝓝 ((0, x) : ℝ × ℝ), w z = 0) ∧ ¬ ∀ᶠ z in 𝓝 p, w z = 0}

/-- **With a coupling, the influence of the origin is the whole hull** (1). -/
theorem influence_of_coupled (hn : 1 ≤ n) (hc : c₁ < c₂) (hab : α ≠ 0 ∨ β ≠ 0) :
    influence n c₁ c₂ α β = {p | (0 : ℝ) ∈ feet c₁ c₂ p} := by
  ext p
  constructor
  · intro hp
    by_contra h0
    have hfc : ContinuousOn (fun θ ↦ |foot c₁ c₂ p θ|) (Icc 0 1) :=
      (continuous_foot.comp (by fun_prop : Continuous fun θ : ℝ ↦ (p, θ))).abs.continuousOn
    obtain ⟨θ₁, hθ₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hfc
    have hm : 0 < |foot c₁ c₂ p θ₁| := abs_pos.2 fun h ↦ h0 (by
      change (0 : ℝ) ∈ feet c₁ c₂ p; rw [feet_eq_image]; exact ⟨θ₁, hθ₁, h⟩)
    obtain ⟨w, hw, h1, h2⟩ := hp _ (half_pos hm)
    refine h2 ?_
    have h3 : ∀ᶠ z in 𝓝 p, ∀ θ ∈ Icc (0 : ℝ) 1, |foot c₁ c₂ p θ₁| / 2 < |foot c₁ c₂ z θ| := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ ↦ ?_
      have h4 : |foot c₁ c₂ p θ₁| ≤ |foot c₁ c₂ p θ| := hmin hθ
      exact (continuous_foot (c₁ := c₁) (c₂ := c₂)).abs.continuousAt.eventually (lt_mem_nhds (a := |foot c₁ c₂ p θ₁| / 2) (by linarith))
    filter_upwards [h3] with z hz
    refine eq_zero_of_feet hn hc.le hw fun x hx ↦ ?_
    rw [feet_eq_image] at hx
    obtain ⟨θ, hθ, rfl⟩ := hx
    exact (h1 _ (hz θ hθ).le).self_of_nhds
  · intro hp ε hε
    obtain ⟨w, hw, -, h1, h2⟩ := exists_solution_ne_zero (n := n) (p := p) hc.ne hab (isOpen_ball (x := (0 : ℝ)) (ε := ε)) ⟨0, hp, mem_ball_self hε⟩
    refine ⟨w, hw, fun x hx ↦ h1 _ ?_, fun h ↦ h2 h.self_of_nhds⟩
    rw [feet_slice, disjoint_singleton_left, mem_ball_zero_iff, Real.norm_eq_abs, not_lt]
    exact hx

/-- **Without coupling, the influence of the origin is the two characteristics** (3). -/
theorem influence_of_uncoupled (hn : 1 ≤ n) : influence n c₁ c₂ 0 0 = {p | p.2 = c₁ * p.1 ∨ p.2 = c₂ * p.1} := by
  ext p
  constructor
  · intro hp
    by_contra h0
    change ¬ (p.2 = c₁ * p.1 ∨ p.2 = c₂ * p.1) at h0
    rw [not_or] at h0
    have h1 : 0 < |p.2 - c₁ * p.1| := abs_pos.2 (sub_ne_zero.2 h0.1)
    have h2 : 0 < |p.2 - c₂ * p.1| := abs_pos.2 (sub_ne_zero.2 h0.2)
    set m := min |p.2 - c₁ * p.1| |p.2 - c₂ * p.1| with hm
    have hm0 : 0 < m := lt_min h1 h2
    obtain ⟨w, hw, h3, h4⟩ := hp _ (half_pos hm0)
    refine h4 ?_
    have e1 : ∀ᶠ z : ℝ × ℝ in 𝓝 p, m / 2 < |z.2 - c₁ * z.1| :=
      (by fun_prop : Continuous fun z : ℝ × ℝ ↦ |z.2 - c₁ * z.1|).continuousAt.eventually (lt_mem_nhds (by linarith [min_le_left |p.2 - c₁ * p.1| |p.2 - c₂ * p.1|]))
    have e2 : ∀ᶠ z : ℝ × ℝ in 𝓝 p, m / 2 < |z.2 - c₂ * z.1| :=
      (by fun_prop : Continuous fun z : ℝ × ℝ ↦ |z.2 - c₂ * z.1|).continuousAt.eventually (lt_mem_nhds (by linarith [min_le_right |p.2 - c₁ * p.1| |p.2 - c₂ * p.1|]))
    filter_upwards [e1, e2] with z hz1 hz2
    rw [uncoupled_eq hn hw, (h3 _ hz1.le).self_of_nhds, (h3 _ hz2.le).self_of_nhds]
  · intro hp ε hε
    obtain ⟨f, h1, h2, h3⟩ := exists_hump (isOpen_ball (x := (0 : ℝ)) (ε := ε)) (mem_ball_self hε)
    have hdis : ∀ x : ℝ, ε ≤ |x| → Disjoint (feet c₁ c₂ (0, x)) (tsupport f) := fun x hx ↦ by
      rw [feet_slice, disjoint_singleton_left]
      intro h
      have := h2 h
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at this
      linarith
    rcases hp with hp | hp
    · refine ⟨_, sol₁_isSolution h1, fun x hx ↦ (sol_eventually_zero (hdis x hx)).1, fun h ↦ ?_⟩
      have h5 : vFun (0 * 0) c₂ c₁ f p = 0 := congrArg Prod.fst h.self_of_nhds
      rw [vFun, hp, sub_self, h3] at h5
      simp at h5
    · refine ⟨_, sol₂_isSolution h1, fun x hx ↦ (sol_eventually_zero (hdis x hx)).2, fun h ↦ ?_⟩
      have h5 : vFun (0 * 0) c₁ c₂ f p = 0 := congrArg Prod.snd h.self_of_nhds
      rw [vFun, hp, sub_self, h3] at h5
      simp at h5

/-- **The influence of the origin fills the hull iff there is a coupling.** Compare with `dominates_iff`, which is the same for all `α`, `β`. -/
theorem influence_eq_hull_iff (hn : 1 ≤ n) (hc : c₁ < c₂) :
    influence n c₁ c₂ α β = {p | (0 : ℝ) ∈ feet c₁ c₂ p} ↔ α ≠ 0 ∨ β ≠ 0 := by
  refine ⟨fun h ↦ ?_, influence_of_coupled hn hc⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨rfl, rfl⟩ := hcon
  rw [influence_of_uncoupled hn] at h
  have h1 : ((1, (c₁ + c₂) / 2) : ℝ × ℝ) ∈ {p : ℝ × ℝ | (0 : ℝ) ∈ feet c₁ c₂ p} :=
    (zero_mem_feet_iff hc.le zero_le_one).2 ⟨by simp only; linarith, by simp only; linarith⟩
  rw [← h] at h1
  rcases h1 with h1 | h1 <;> simp only at h1 <;> linarith

end Causal.CouplingHull
