import GX.BTZ.DomainQuotient
import GX.BTZ.EGeZeroGluing
import GX.BTZ.AdmissibleLinear
import GX.BTZ.EGeZeroSpears
import Causal.Flat.LipschitzGraph

/-!
# btz § 4.2: the tube of a cusp is in the domain of dependence, and embeds in the quotient as the regular part of a neighbourhood of a BTZ half-line

Target `T-btz-surj-cusp-tube` (`roadmap/roadmap.toml`; plan: `lean-gx/campaign/T-btz-headline-repr/PLAN.md` § 2, step 4).
`papers/btz/legacy/labeled/BTZ_1.tex`, l.1221–1245, for the surface `{κx + f(x)}` of the plan instead of the polyhedra. 0 `sorry`, standard axioms. **No
row is marked**: this is one step of `btzprop:surjective` (l.1250).

> We parameterize $J^+(\Delta)$ by $\mass{0\infty}$ via $p_c+\D_0$ […] The holonomy $\rho(c)$ acts by fixing $\Delta$ and sending the points
> $(\tau,\r,\theta)$ of $J^+(\Delta)$ to $(\tau,\r,\theta+\Theta)$ […], up to composing $\widehat \D$ by a hyperbolic isometry we may assume
> $\Theta=2\pi$ […] The quotient by $\rho(c)$ of the domain covered by these horocycles is a spear neighborhood in
> $J^+(\Delta)/\rho(c)\simeq \mass{0}$. (l.1234–1244)

## The objects, with no frame

`u` a future null vector, `p` a point; `r(x) = −⟨x − p | u⟩` (`hgt`). As `⟨x − p, x − p⟩ = −2r(τ − r/2)`:

* `cuspPart p u κ r₀`: `0 < r < r₀`, `⟨x − p, x − p⟩ = −κ²`; it is the part `−⟨h | u⟩ < r₀/κ` of `p + κℋ` (`mem_cuspPart_iff`).
* `cuspTube p u κ r₀`: `0 < r < r₀`, `τ − r/2 > κ²/2r₀`. The lower face is the future light cone of the point `τ = κ²/2r₀` of the line.

## Main declarations

* `tube_subset_dependenceDomain`: `S` entire, acausal, `cuspPart ⊆ S`; then `cuspTube ⊆` the interior of the domain of dependence of `S`.
* `Jplus_inter_subset_cusp`, `Jminus_inter_subset_cusp`: for `q` in the tube `J^±(q) ∩ S ⊆ cuspPart`. `inter_eq_cuspPart`: `S ∩ {r < r₀}` is the cusp part, so
  `cuspPart ⊆ S` is all that « `S` coincides with `p + κℋ` » asks.
* `disjoint_cuspTube`: tubes over disjoint cusp parts are disjoint, two cusps or two translates of one; `disjoint_smul_tube`, `disjoint_image_tube`.
* `IsCusp Γ S p u κ r₀ c`: the hypotheses at a cusp; `IsCusp.mono`, `IsCusp.smul`: for a smaller `r₀`, for a multiple of `u`.
* `exists_normal_frame`: « we may assume `Θ = 2π` »: `c ≠ 1` that fixes `p` and `u` is `g btzHol 0 (±2π) g⁻¹`, `g(0) = p`, `g(∂_τ) = λu`, `λ > 0`.
* `exists_tubeEmbedding`: the theorem; `B = Γ∖W` any quotient. `exists_tubeEmbedding_domOpens`: for `W = D(S)`, from `CCAction Γ S` and `IsCusp` alone.
  `IsTubeEmbedding S pr g κ R j`: `j` goes from the regular part `regTube v R` of the open tube `{r < R, τ − r/2 > v}` of `𝔼₀`, `v = κ²/2R`, to `B`; it is an open
  embedding, an a.e. `𝕄`-morphism, `(τ, r, θ) ↦ π(g 𝒟₀(τ, r, θ))`; its image is that of the tube; `Γ∖S` is `τ = r/2 + κ²/2r` in it; it is closed at the top.
* `tubeMfd`, with its axis of BTZ points (`mem_singType_tubeMfd_iff`), extends `regTube` (`isBTZEmbedding_regTube`); `flatMfd B`: a flat spacetime as an
  `𝔼_{≥0}`-manifold, with its flat causality (`isSpacetime_flatMfd`). `IsTubeEmbedding.exists_glued`: with them `GX.EGeZeroGluing.exists_glued` applies to `j`.

**The proof.** On a causal line `s ↦ x + sv` with `⟨v | u⟩ < 0` the form `⟨· − p, · − p⟩` goes from below `−κ²` to `≥ 0` where `r = 0`, in the past; if `x` is under `S`,
`τ − r/2` does not decrease (`hgt_mul_le`), so the line is above the rim when `r = r₀`, in the future. In both cases it meets `cuspPart`. If `s ∈ S` is after `q` and
`r(s) ≥ r₀`, then `s` is above the rim, and a point of the cusp part of the same angle, near the rim, is before `s`: excluded. « Closed at the top »: if `π(z)` is near `b`,
`z` high, a turn of a fixed `x₀ ∈ cuspPart` is before `z`, so its image by `γ` is before a point of `W`; there are finitely many such images.

## Hypothesis checklist

| the title | here |
|---|---|
| `S` coincides with `p + κℋ` near `u` | ✓ carried, weakened: `cuspPart p u κ r₀ ⊆ S`; `S` entire and acausal |
| `u` fixed by `c` | ✓ carried: `linOf c u = u`; ⚠ added: `c • p = p` and `c ≠ 1`, which the text has at l.1192 and l.1242 (`p_c` is on the line fixed by `ρ(c)`) |
| « its translates by `γ ∉ ⟨c⟩` are disjoint from it » | ⚠ hypothesis added on `S`: `γ • cuspPart ∩ cuspPart = ∅` for these `γ` (`IsCusp.stab`). It is needed: the cusp part is in the tube (`cuspPart_subset_cuspTube`), so disjoint tubes have disjoint cusp parts; it fails for `r₀` large |
| the tube is in `D(S)` | ✓ proved |
| « embeds in the quotient » | ✓ proved, for every `B` and every projection `π` (`GX.DomainQuotient.IsQuotProj`) |
| « a neighbourhood of a BTZ half-line » | ✓ `tubeMfd v R`, `{r = 0, τ > v}` its BTZ points |

## SCOPE (disclosed)

* (a) `IsCusp.stab` is not derived from « `c` generates the stabilizer of the ray `ℝ₊u` in `Γ` »: it needs in addition `r₀` small and a positive lower bound of
  `−⟨L(γ)u | u⟩`, `γ ∉ ⟨c⟩`, from the discreteness: `GX.CuspOrbits.exists_range_horoballs`, for an admissible `ρ`. The passage to `S = {κx + f(x)}` is for `T-btz-surj-potential` (`isCusp_of_pairing`,
  `compiled_probe` of `lean-gx/campaign/T-btz-surj-cusp-tube/AUDIT-1.json`). In the instance it is proved. One `r₀` for all the cusps: `IsCusp.mono`.
* (b) The length of `u` is free, so `R = λr₀`, `λ` given by `c` (`exists_normal_frame`).
* (c) The orientation of `c` is free: both signs of `±2π` occur.
* (d) The manifold with the line put in is not shown here to be globally hyperbolic: it is `GX.CuspFill.exists_fill`, for all the cusps at once. It takes the tubes
  as maps from `GX.CuspFill.bluntTube`, the same set as `regTube`; the passage is `GX.CuspFillCauchy.exists_cuspFamily`. It does not need `closed_top`.
* (e) `flatStr` is equal by definition to that of `GX.CuspFill`, which is for spaces in `Type`; here the universe is free.

## Instance

`isCusp_level_four`, `exists_instance`: `S = ℋ`, `Γ` the image of the level 4 subgroup of `SL₂(ℤ)`, not commutative, `p = 0`, `r₀ = 4`, `c` the image of `(1 4; 0 1)`:
all the hypotheses at once, `B` globally hyperbolic. It is linear; none with a translation part is given.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned in `lake-manifest.json`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real Pointwise

namespace CuspTube

/-- The quadratic form of `ð`. -/
local notation "𝐐" => Causal.Flat.minkQ

/-! ## 1. The height of a null direction -/

section Algebra

open Causal Causal.Flat

variable {d : ℕ}

/-- The radial coordinate `r(x) = −⟨x − p | u⟩` of the null line `p + ℝu`. -/
noncomputable def hgt (p u x : Minkowski d) : ℝ := -minkB (x - p) u

/-- **The tube** `{0 < r < r₀, τ − r/2 > κ²/2r₀}` around `p + ℝu`: as `τ − r/2 = −⟨x − p, x − p⟩ / 2r`, it is `{0 < r < r₀, κ² r < −r₀ ⟨x − p, x − p⟩}`. -/
def cuspTube (p u : Minkowski d) (κ r₀ : ℝ) : Set (Minkowski d) :=
  {x | 0 < hgt p u x ∧ hgt p u x < r₀ ∧ κ ^ 2 * hgt p u x < r₀ * -𝐐 (x - p)}

/-- **The cusp part** `{0 < r < r₀}` of `p + κℋ`. -/
def cuspPart (p u : Minkowski d) (κ r₀ : ℝ) : Set (Minkowski d) :=
  {x | 0 < hgt p u x ∧ hgt p u x < r₀ ∧ 𝐐 (x - p) = -κ ^ 2}

variable {p u x v : Minkowski d} {κ r₀ : ℝ}

theorem continuous_hgt (p u : Minkowski d) : Continuous (hgt p u) := by
  unfold hgt minkB; fun_prop

theorem isOpen_cuspTube : IsOpen (cuspTube p u κ r₀) := by
  have h1 := continuous_hgt p u
  have h2 : Continuous fun x : Minkowski d => 𝐐 (x - p) := continuous_minkQ.comp (by fun_prop)
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    (isOpen_lt (h1.const_smul (κ ^ 2)) (h2.neg.const_smul r₀)))

theorem hgt_add (p u x v : Minkowski d) : hgt p u (x + v) = hgt p u x + -minkB v u := by
  rw [hgt, hgt, add_sub_right_comm, minkB_add_left]; ring

theorem hgt_add_smul (p u x v : Minkowski d) (s : ℝ) : hgt p u (x + s • v) = hgt p u x + s * -minkB v u := by
  rw [hgt_add, minkB_smul_left]; ring

theorem minkQ_add_smul_sub (p x v : Minkowski d) (s : ℝ) :
    𝐐 (x + s • v - p) = 𝐐 (x - p) + 2 * s * minkB (x - p) v + s ^ 2 * 𝐐 v := by
  rw [add_sub_right_comm, minkQ_add, minkQ_smul, minkB_smul_right]; ring

theorem minkB_self_null (hu : 𝐐 u = 0) : minkB u u = 0 := by rw [← minkQ_eq_minkB, hu]

theorem hgt_add_u (hu : 𝐐 u = 0) (s : ℝ) : hgt p u (x + s • u) = hgt p u x := by
  rw [hgt_add_smul, minkB_self_null hu]; ring

theorem minkQ_add_u (hu : 𝐐 u = 0) (s : ℝ) : 𝐐 (x + s • u - p) = 𝐐 (x - p) - 2 * s * hgt p u x := by
  rw [minkQ_add_smul_sub, hu, hgt]; ring

/-- On `{r = 0}` the form is `≥ 0`. -/
theorem minkQ_nonneg_of_hgt_eq_zero (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (h : hgt p u x = 0) : 0 ≤ 𝐐 (x - p) := by
  by_contra hn
  have hB : minkB (x - p) u = 0 := by rw [hgt] at h; linarith
  have hune : u ≠ 0 := fun h0 => by rw [h0] at hu0; exact lt_irrefl _ hu0
  rcases isFutureTimelike_or_neg (not_le.1 hn) with h1 | h1
  · exact (minkB_neg_of_isFutureTimelike h1 ⟨hu0.le, hu.le⟩ hune).ne hB
  · refine (minkB_neg_of_isFutureTimelike h1 ⟨hu0.le, hu.le⟩ hune).ne ?_
    rw [minkB_neg_left, hB, neg_zero]

/-- `r` does not decrease along future causal vectors. -/
theorem neg_minkB_nonneg (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (hv : IsFutureCausal v) : 0 ≤ -minkB v u := by
  have := minkB_nonpos_of_isFutureCausal hv (⟨hu0.le, hu.le⟩ : IsFutureCausal u)
  linarith

/-- A causal vector on which `r` does not change is along `u`. -/
theorem eq_smul_of_minkB_eq_zero {v : Minkowski 2} {u : Minkowski 2} (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (hv : IsFutureCausal v)
    (h : minkB v u = 0) : ∃ l : ℝ, v = l • u := by
  obtain ⟨e, w, F⟩ := exists_isNullFrame2 (fun h0 => by rw [h0] at hu0; exact lt_irrefl _ hu0) hu
  refine ⟨_, F.eq_smul_of_null_orth (le_antisymm hv.2 ?_) h⟩
  have := minkQ_nonneg_of_hgt_eq_zero (p := 0) (x := v) hu hu0 (by rw [hgt, sub_zero, h, neg_zero])
  rwa [sub_zero] at this

/-- **`τ − r/2 = −⟨x − p, x − p⟩ / 2r` does not decrease along future causal curves.** -/
theorem hgt_mul_le (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (hx : 0 < hgt p u x) (hm : 𝐐 (x - p) < 0) (hv : IsFutureCausal v) :
    hgt p u (x + v) * -𝐐 (x - p) ≤ hgt p u x * -𝐐 (x + v - p) := by
  have h1 := minkQ_add_smul_sub p x v 1
  rw [one_smul] at h1
  rw [hgt_add, h1]
  set z := x - p with hz
  set r := hgt p u x with hr
  have hzu : minkB z u = -r := by rw [hr, hgt, neg_neg]
  set y := (2 * r) • z + 𝐐 z • u with hy
  have hyq : 𝐐 y = 0 := by
    rw [hy, minkQ_add, minkQ_smul, minkQ_smul, hu, minkB_smul_left, minkB_smul_right, hzu]; ring
  have hyz : minkB y z = r * 𝐐 z := by
    rw [hy, minkB_add_left, minkB_smul_left, minkB_smul_left, ← minkQ_eq_minkB, minkB_comm u, hzu]; ring
  have hzf : IsFutureTimelike z := by
    refine (isFutureTimelike_or_neg hm).resolve_right fun h => ?_
    have := minkB_nonpos_of_isFutureCausal h.isFutureCausal (⟨hu0.le, hu.le⟩ : IsFutureCausal u)
    rw [minkB_neg_left, hzu] at this; linarith
  have hyf : IsFutureCausal y := by
    refine (isFutureCausal_or_neg_of_minkQ_nonpos hyq.le).resolve_right fun h => ?_
    have := minkB_nonpos_of_isFutureCausal h hzf.isFutureCausal
    rw [minkB_neg_left, hyz] at this
    nlinarith [mul_neg_of_pos_of_neg hx hm]
  have h2 := minkB_nonpos_of_isFutureCausal hyf hv
  rw [hy, minkB_add_left, minkB_smul_left, minkB_smul_left, minkB_comm u] at h2
  nlinarith [mul_nonneg hx.le (neg_nonneg.2 hv.2)]

end Algebra

/-! ## 2. The tube is in the domain of dependence -/

section Tube

open Causal Causal.Flat

variable {p u x v : Causal.Minkowski 2} {κ r₀ : ℝ}

theorem minkQ_neg_of_mem_cuspTube (hx : x ∈ cuspTube p u κ r₀) : 𝐐 (x - p) < 0 := by
  obtain ⟨h1, h2, h3⟩ := hx
  have h4 : 0 ≤ κ ^ 2 * hgt p u x := by positivity
  by_contra h
  nlinarith [mul_nonneg (h1.trans h2).le (not_lt.1 h)]

/-- The point of the cusp part on the `u`-line of a point with `0 < r < r₀`. -/
theorem add_smul_mem_cuspPart (hu : 𝐐 u = 0) (h1 : 0 < hgt p u x) (h2 : hgt p u x < r₀) :
    x + ((κ ^ 2 + 𝐐 (x - p)) / (2 * hgt p u x)) • u ∈ cuspPart p u κ r₀ := by
  refine ⟨by rwa [hgt_add_u hu], by rwa [hgt_add_u hu], ?_⟩
  rw [minkQ_add_u hu]; field_simp; ring

/-- **Each causal line through a point of the tube meets the cusp part.** -/
theorem exists_add_smul_mem_cuspPart (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (hκ : 0 < κ) (hx : x ∈ cuspTube p u κ r₀) (hv : IsFutureCausal v)
    (hv0 : v ≠ 0) : ∃ s : ℝ, x + s • v ∈ cuspPart p u κ r₀ := by
  have hm := minkQ_neg_of_mem_cuspTube hx
  obtain ⟨h1, h2, h3⟩ := hx
  have hκ2 : 0 < κ ^ 2 := by positivity
  rcases (neg_minkB_nonneg hu hu0 hv).eq_or_lt with hb | hb
  · obtain ⟨l, rfl⟩ := eq_smul_of_minkB_eq_zero hu hu0 hv (by linarith)
    have hl : l ≠ 0 := fun h => hv0 (by rw [h, zero_smul])
    refine ⟨((κ ^ 2 + 𝐐 (x - p)) / (2 * hgt p u x)) / l, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hl]
    exact add_smul_mem_cuspPart hu h1 h2
  · set β := -minkB v u with hβ
    set r := hgt p u x with hr
    have hc : Continuous fun s : ℝ => 𝐐 (x + s • v - p) := continuous_minkQ.comp (by fun_prop)
    have hpos : ∀ s : ℝ, hgt p u (x + s • v) = r + s * β := fun s => by rw [hgt_add_smul]
    rcases le_or_gt (𝐐 (x - p)) (-κ ^ 2) with hq | hq
    · -- the past half-line reaches `r = 0`, where the form is `≥ 0`
      have ha : -(r / β) ≤ 0 := by rw [neg_nonpos]; positivity
      have e0 : hgt p u (x + (-(r / β)) • v) = 0 := by rw [hpos]; field_simp; ring
      have e1 := minkQ_nonneg_of_hgt_eq_zero hu hu0 e0
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' ha hc.continuousOn
        (show -κ ^ 2 ∈ Icc _ _ from ⟨by simpa using hq, by linarith⟩)
      refine ⟨s, ?_, ?_, hs'⟩
      · have h5 : 0 ≤ hgt p u (x + s • v) := by
          rw [hpos]
          have : -(r / β) * β ≤ s * β := mul_le_mul_of_nonneg_right hs.1 hb.le
          rw [neg_mul, div_mul_cancel₀ _ hb.ne'] at this; linarith
        refine lt_of_le_of_ne h5 fun h6 => ?_
        have := minkQ_nonneg_of_hgt_eq_zero hu hu0 h6.symm
        simp only at hs'; linarith
      · rw [hpos]; nlinarith [hs.2]
    · -- the future half-line reaches `r = r₀` above the rim
      set s₁ := (r₀ - r) / β with hs₁
      have hs₁0 : 0 < s₁ := div_pos (by linarith) hb
      have e0 : hgt p u (x + s₁ • v) = r₀ := by rw [hpos, hs₁, div_mul_cancel₀ _ hb.ne']; ring
      have hsv : IsFutureCausal (s₁ • v) := ⟨by simpa using mul_nonneg hs₁0.le hv.1, by
        rw [minkQ_smul]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv.2⟩
      have e1 := hgt_mul_le hu hu0 h1 hm hsv
      rw [e0] at e1
      have e2 : 𝐐 (x + s₁ • v - p) < -κ ^ 2 := by
        by_contra h
        have : r * -𝐐 (x + s₁ • v - p) ≤ r * κ ^ 2 := mul_le_mul_of_nonneg_left (by linarith) h1.le
        linarith
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Ioo' hs₁0.le hc.continuousOn
        (show -κ ^ 2 ∈ Ioo _ _ from ⟨e2, by simpa using hq⟩)
      refine ⟨s, ?_, ?_, hs'⟩
      · rw [hpos]; have := mul_pos hs.1 hb; linarith
      · rw [← e0, hpos, hpos]; have := mul_lt_mul_of_pos_right hs.2 hb; linarith

/-- **The tube is in the domain of dependence of `S`**, `S` acausal and entire. -/
theorem tube_subset_dependenceDomain {S : Set (Causal.Minkowski 2)} (hS : IsEntireAcausalGraph S) (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (hκ : 0 < κ)
    (hc : cuspPart p u κ r₀ ⊆ S) : cuspTube p u κ r₀ ⊆ interior ((minkowski 2).dependenceDomain ⊤ S) := by
  refine interior_maximal (fun x hx => ?_) isOpen_cuspTube
  obtain ⟨f, hf, rfl⟩ := isEntireAcausalGraph_iff.1 hS
  exact mem_dependenceDomain_of_meets hf fun v hv hv0 => (exists_add_smul_mem_cuspPart hu hu0 hκ hx hv hv0).imp fun _ h => hc h

/-! ## 3. What is related to a point of the tube, in an acausal set -/

variable {S : Set (Causal.Minkowski 2)}

/-- `λy + tu` is future causal for `y` future causal, `λ, t ≥ 0`. -/
theorem isFutureCausal_smul_add (hu : 𝐐 u = 0) (hu0 : 0 < u.1) {y : Causal.Minkowski 2} (hy : IsFutureCausal y) {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) :
    IsFutureCausal (l • y + t • u) := by
  refine isFutureCausal_add ⟨by simpa using mul_nonneg hl hy.1, ?_⟩ ⟨by simpa using mul_nonneg ht hu0.le, ?_⟩
  · rw [minkQ_smul]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hy.2
  · rw [minkQ_smul, hu, mul_zero]

theorem isFutureTimelike_of_hgt (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (h1 : 0 < hgt p u x) (h2 : 𝐐 (x - p) < 0) : IsFutureTimelike (x - p) := by
  refine (isFutureTimelike_or_neg h2).resolve_right fun h => ?_
  have := minkB_nonpos_of_isFutureCausal h.isFutureCausal (⟨hu0.le, hu.le⟩ : IsFutureCausal u)
  rw [minkB_neg_left] at this; rw [hgt] at h1; linarith

/-- An acausal set that contains the cusp part is in `{r > 0}`. -/
theorem hgt_pos_of_mem (hS : (minkowski 2).IsAcausal S) (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hc : cuspPart p u κ r₀ ⊆ S) (hx : x ∈ S) : 0 < hgt p u x := by
  by_contra hn
  have hn' : hgt p u x ≤ 0 := not_lt.1 hn
  have hκ2 : 0 < κ ^ 2 := by positivity
  -- a future time-like vector
  obtain ⟨y, hy, hyr⟩ : ∃ y : Causal.Minkowski 2, IsFutureCausal y ∧ 0 < -minkB y u := by
    refine ⟨(1, 0), ⟨by simp, by simp [Causal.Flat.minkQ]⟩, by simp [minkB, hu0]⟩
  set b := -minkB y u with hb
  set l₀ := -hgt p u x / b with hl₀
  have hl₀0 : 0 ≤ l₀ := div_nonneg (by linarith) hyr.le
  have hh : ∀ l : ℝ, hgt p u (x + l • y) = hgt p u x + l * b := fun l => hgt_add_smul p u x y l
  have e0 : hgt p u (x + l₀ • y) = 0 := by rw [hh, hl₀, div_mul_cancel₀ _ hyr.ne']; ring
  have e1 := minkQ_nonneg_of_hgt_eq_zero hu hu0 e0
  have hc1 : Continuous fun l : ℝ => 𝐐 (x + l • y - p) := continuous_minkQ.comp (by fun_prop)
  have hc2 : Continuous fun l : ℝ => hgt p u (x + l • y) := (continuous_hgt p u).comp (by fun_prop)
  have hev : ∀ᶠ l in 𝓝 l₀, -κ ^ 2 < 𝐐 (x + l • y - p) ∧ hgt p u (x + l • y) < r₀ :=
    (hc1.continuousAt.eventually (lt_mem_nhds (by simp only; linarith))).and
      (hc2.continuousAt.eventually (gt_mem_nhds (by simp only; linarith)))
  obtain ⟨l, ⟨h1, h2⟩, h3⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi l₀))).exists
  have h3' : l₀ < l := h3
  have h4 : 0 < hgt p u (x + l • y) := by
    rw [← e0, hh, hh]; have := mul_lt_mul_of_pos_right h3' hyr; linarith
  have h5 := add_smul_mem_cuspPart (κ := κ) hu h4 h2
  set t := (κ ^ 2 + 𝐐 (x + l • y - p)) / (2 * hgt p u (x + l • y)) with ht
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have hle : (minkowski 2).le ⊤ x (x + l • y + t • u) := by
    rw [le_top_iff_minkQ, show x + l • y + t • u - x = l • y + t • u by abel]
    exact isFutureCausal_smul_add hu hu0 hy (hl₀0.trans h3'.le) ht0.le
  have h6 := hS x hx _ (hc h5) hle
  have h7 := congrArg (hgt p u) h6
  rw [hgt_add_u hu] at h7; linarith

/-- **In `{r < r₀}` an acausal set that contains the cusp part is the cusp part.** -/
theorem mem_cuspPart_of_hgt_lt (hS : (minkowski 2).IsAcausal S) (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hc : cuspPart p u κ r₀ ⊆ S) (hx : x ∈ S) (h : hgt p u x < r₀) : x ∈ cuspPart p u κ r₀ := by
  have h1 := hgt_pos_of_mem hS hu hu0 hκ hr₀ hc hx
  have h2 := add_smul_mem_cuspPart (κ := κ) hu h1 h
  set t := (κ ^ 2 + 𝐐 (x - p)) / (2 * hgt p u x)
  have hsm : ∀ s : ℝ, 0 ≤ s → IsFutureCausal (s • u) := fun s hs => ⟨by simpa using mul_nonneg hs hu0.le, by rw [minkQ_smul, hu, mul_zero]⟩
  have h3 : x = x + t • u := by
    rcases le_total 0 t with ht | ht
    · refine hS x hx _ (hc h2) ?_
      rw [le_top_iff_minkQ, add_sub_cancel_left]; exact hsm t ht
    · refine (hS _ (hc h2) x hx ?_).symm
      rw [le_top_iff_minkQ, sub_add_cancel_left, ← neg_smul]; exact hsm _ (by linarith)
  rwa [← h3] at h2

theorem inter_eq_cuspPart (hS : (minkowski 2).IsAcausal S) (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hc : cuspPart p u κ r₀ ⊆ S) : S ∩ {x | hgt p u x < r₀} = cuspPart p u κ r₀ :=
  Subset.antisymm (fun _ hx => mem_cuspPart_of_hgt_lt hS hu hu0 hκ hr₀ hc hx.1 hx.2) fun _ hx => ⟨hc hx, hx.2.1⟩

/-- **`J⁺(q) ∩ S` is in the cusp part**, `q` in the tube. -/
theorem Jplus_inter_subset_cusp (hS : (minkowski 2).IsAcausal S) (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (hκ : 0 < κ)
    (hc : cuspPart p u κ r₀ ⊆ S) {q : Causal.Minkowski 2} (hq : q ∈ cuspTube p u κ r₀) :
    (minkowski 2).Jplus ⊤ {q} ∩ S ⊆ cuspPart p u κ r₀ := by
  rintro s ⟨⟨q', rfl, hqs⟩, hs⟩
  have hm := minkQ_neg_of_mem_cuspTube hq
  obtain ⟨h1, h2, h3⟩ := hq
  have hr₀ := h1.trans h2
  refine mem_cuspPart_of_hgt_lt hS hu hu0 hκ hr₀ hc hs ?_
  by_contra hn
  have hn' : r₀ ≤ hgt p u s := not_lt.1 hn
  have h4 := hgt_mul_le hu hu0 h1 hm (le_top_iff_minkQ.1 hqs)
  rw [add_sub_cancel] at h4
  set R := hgt p u s
  set m := -𝐐 (s - p) with hmdef
  have hR : 0 < R := hr₀.trans_le hn'
  have hκ2 : 0 < κ ^ 2 := by positivity
  -- `s` is above the rim
  have h5 : κ ^ 2 * R < r₀ * m := by
    have e1 : κ ^ 2 * hgt p u q' * R < r₀ * (R * -𝐐 (q' - p)) := by nlinarith
    have e2 : r₀ * (R * -𝐐 (q' - p)) ≤ r₀ * (hgt p u q' * m) := mul_le_mul_of_nonneg_left h4 hr₀.le
    nlinarith
  have hm0 : 0 < m := by nlinarith [mul_pos hκ2 hR]
  -- the point of the cusp part of the same angle, with `r` near `r₀`
  obtain ⟨l, hl1, hl2⟩ := exists_between (show κ ^ 2 / m < r₀ / R by rw [div_lt_div_iff₀ hm0 hR]; linarith)
  have hl0 : 0 < l := lt_trans (by positivity) hl1
  rw [div_lt_iff₀ hm0] at hl1
  rw [lt_div_iff₀ hR] at hl2
  have hl' : l < 1 := by nlinarith
  set z := p + l • (s - p) with hz
  have hz1 : hgt p u z = l * R := by
    show -minkB (p + l • (s - p) - p) u = l * -minkB (s - p) u
    rw [add_sub_cancel_left, minkB_smul_left]; ring
  have hz2 : 𝐐 (z - p) = -(l ^ 2 * m) := by rw [hz, add_sub_cancel_left, minkQ_smul, hmdef]; ring
  have h6 := add_smul_mem_cuspPart (κ := κ) hu (x := z) (p := p) (r₀ := r₀) (by rw [hz1]; positivity) (by rw [hz1]; exact hl2)
  rw [hz1, hz2] at h6
  set t := (κ ^ 2 + -(l ^ 2 * m)) / (2 * (l * R)) with ht
  have h7 : s - (z + t • u) = (1 - l) • (s - p) + (-t) • u := by rw [hz]; module
  have h8 : 𝐐 (s - (z + t • u)) < 0 := by
    rw [h7, minkQ_add, minkQ_smul, minkQ_smul, hu, minkB_smul_left, minkB_smul_right, show minkB (s - p) u = -R from (neg_neg _).symm,
      show 𝐐 (s - p) = -m by rw [hmdef, neg_neg]]
    have e : (1 - l) ^ 2 * -m + 2 * ((1 - l) * (-t * -R)) + (-t) ^ 2 * 0 = -((1 - l) / l * (l * m - κ ^ 2)) := by
      rw [ht]; field_simp; ring
    rw [e, neg_lt_zero]
    exact mul_pos (div_pos (by linarith) hl0) (by linarith)
  have h9 : 0 < hgt (z + t • u) u s := by
    show 0 < -minkB (s - (z + t • u)) u
    rw [h7, minkB_add_left, minkB_smul_left, minkB_smul_left, minkB_self_null hu, show minkB (s - p) u = -R from (neg_neg _).symm]
    nlinarith
  have h10 := hS _ (hc h6) s hs (le_top_iff_minkQ.2 (isFutureTimelike_of_hgt hu hu0 h9 h8).isFutureCausal)
  rw [h10, sub_self, minkQ_zero] at h8
  exact lt_irrefl _ h8

/-- **`J⁻(q) ∩ S` is in the cusp part**, `q` in the tube. -/
theorem Jminus_inter_subset_cusp (hS : (minkowski 2).IsAcausal S) (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (hκ : 0 < κ)
    (hc : cuspPart p u κ r₀ ⊆ S) {q : Causal.Minkowski 2} (hq : q ∈ cuspTube p u κ r₀) :
    (minkowski 2).Jminus ⊤ {q} ∩ S ⊆ cuspPart p u κ r₀ := by
  rintro s ⟨⟨q', rfl, hqs⟩, hs⟩
  refine mem_cuspPart_of_hgt_lt hS hu hu0 hκ (hq.1.trans hq.2.1) hc hs (lt_of_le_of_lt ?_ hq.2.1)
  have h1 := hgt_add p u s (q' - s)
  rw [add_sub_cancel] at h1
  have := neg_minkB_nonneg hu hu0 (le_top_iff_minkQ.1 hqs)
  linarith

/-- **Tubes over disjoint cusp parts are disjoint.** -/
theorem disjoint_cuspTube (hS : (minkowski 2).IsAcausal S) {p' u' : Causal.Minkowski 2} {κ' r₀' : ℝ} (hu : 𝐐 u = 0) (hu0 : 0 < u.1)
    (hc : cuspPart p u κ r₀ ⊆ S) (hu' : 𝐐 u' = 0) (hu0' : 0 < u'.1) (hκ' : 0 < κ') (hc' : cuspPart p' u' κ' r₀' ⊆ S)
    (h : Disjoint (cuspPart p u κ r₀) (cuspPart p' u' κ' r₀')) : Disjoint (cuspTube p u κ r₀) (cuspTube p' u' κ' r₀') := by
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  have h1 := add_smul_mem_cuspPart (κ := κ) hu hx.1 hx.2.1
  refine Set.disjoint_left.1 h h1 ?_
  set t := (κ ^ 2 + 𝐐 (x - p)) / (2 * hgt p u x)
  have hsm : ∀ s : ℝ, 0 ≤ s → IsFutureCausal (s • u) := fun s hs => ⟨by simpa using mul_nonneg hs hu0.le, by rw [minkQ_smul, hu, mul_zero]⟩
  rcases le_total 0 t with ht | ht
  · exact Jplus_inter_subset_cusp hS hu' hu0' hκ' hc' hx' ⟨⟨x, rfl, le_top_iff_minkQ.2 (by rw [add_sub_cancel_left]; exact hsm t ht)⟩, hc h1⟩
  · exact Jminus_inter_subset_cusp hS hu' hu0' hκ' hc' hx' ⟨⟨x, rfl, le_top_iff_minkQ.2 (by
      rw [sub_add_cancel_left, ← neg_smul]; exact hsm _ (by linarith))⟩, hc h1⟩

end Tube

/-! ## 4. The action of the isometries; the size and the normalisation -/

section Action

open Causal Causal.Flat

variable {p u x : Causal.Minkowski 2} {κ r₀ : ℝ}

theorem smul_sub_smul (g : isom 2) (x y : Causal.Minkowski 2) : g • x - g • y = linOf g (x - y) := by
  rw [smul_eq_lin_add, smul_eq_lin_add, map_sub]; abel

theorem hgt_smul (g : isom 2) (p u x : Causal.Minkowski 2) : hgt (g • p) (linOf g u) (g • x) = hgt p u x := by
  rw [hgt, hgt, smul_sub_smul, minkB_linOf]

theorem mem_cuspTube_smul_iff (g : isom 2) : g • x ∈ cuspTube (g • p) (linOf g u) κ r₀ ↔ x ∈ cuspTube p u κ r₀ := by
  simp only [cuspTube, mem_setOf_eq, hgt_smul, isom_minkQ_sub]

theorem mem_cuspPart_smul_iff (g : isom 2) : g • x ∈ cuspPart (g • p) (linOf g u) κ r₀ ↔ x ∈ cuspPart p u κ r₀ := by
  simp only [cuspPart, mem_setOf_eq, hgt_smul, isom_minkQ_sub]

/-- An isometry takes the tube of `p + ℝu` to that of its image. -/
theorem smul_cuspTube (g : isom 2) : g • cuspTube p u κ r₀ = cuspTube (g • p) (linOf g u) κ r₀ := by
  ext y
  rw [mem_smul_set_iff_inv_smul_mem, ← mem_cuspTube_smul_iff g, smul_inv_smul]

theorem smul_cuspPart (g : isom 2) : g • cuspPart p u κ r₀ = cuspPart (g • p) (linOf g u) κ r₀ := by
  ext y
  rw [mem_smul_set_iff_inv_smul_mem, ← mem_cuspPart_smul_iff g, smul_inv_smul]

/-- An isometry that fixes `p` and `u` keeps the tube. -/
theorem smul_mem_cuspTube {c : isom 2} (hp : c • p = p) (hu : linOf c u = u) (hx : x ∈ cuspTube p u κ r₀) : c • x ∈ cuspTube p u κ r₀ := by
  have := (mem_cuspTube_smul_iff (p := p) (u := u) (x := x) (κ := κ) (r₀ := r₀) c).2 hx
  rwa [hp, hu] at this

theorem hgt_smul_right (p u x : Causal.Minkowski 2) (l : ℝ) : hgt p (l • u) x = l * hgt p u x := by
  rw [hgt, hgt, minkB_smul_right]; ring

/-- The tube depends on the null line and not on the length of `u`: `r` and `r₀` are multiplied by the same number. -/
theorem cuspTube_smul {l : ℝ} (hl : 0 < l) : cuspTube p (l • u) κ (l * r₀) = cuspTube p u κ r₀ := by
  ext x
  simp only [cuspTube, mem_setOf_eq, hgt_smul_right]
  refine and_congr (mul_pos_iff_of_pos_left hl) (and_congr (mul_lt_mul_iff_right₀ hl) ?_)
  rw [show κ ^ 2 * (l * hgt p u x) = l * (κ ^ 2 * hgt p u x) by ring, mul_assoc]
  exact mul_lt_mul_iff_right₀ hl

theorem cuspPart_smul {l : ℝ} (hl : 0 < l) : cuspPart p (l • u) κ (l * r₀) = cuspPart p u κ r₀ := by
  ext x
  simp only [cuspPart, mem_setOf_eq, hgt_smul_right]
  exact and_congr (mul_pos_iff_of_pos_left hl) (and_congr (mul_lt_mul_iff_right₀ hl) Iff.rfl)

/-- A smaller `r₀` gives a smaller cusp part, so the hypotheses on `r₀` pass to every smaller one. -/
theorem cuspPart_mono {r₁ : ℝ} (h : r₁ ≤ r₀) : cuspPart p u κ r₁ ⊆ cuspPart p u κ r₀ := fun _ hx => ⟨hx.1, hx.2.1.trans_le h, hx.2.2⟩

/-- The cusp part is in the tube. So the tubes are disjoint only if the cusp parts are. -/
theorem cuspPart_subset_cuspTube (hκ : 0 < κ) : cuspPart p u κ r₀ ⊆ cuspTube p u κ r₀ := fun x hx => by
  refine ⟨hx.1, hx.2.1, ?_⟩
  rw [hx.2.2, neg_neg, mul_comm]; exact mul_lt_mul_of_pos_right hx.2.1 (by positivity)

theorem cuspTube_mono {r₁ : ℝ} (h : r₁ ≤ r₀) : cuspTube p u κ r₁ ⊆ cuspTube p u κ r₀ := fun x hx => by
  have hm := minkQ_neg_of_mem_cuspTube hx
  exact ⟨hx.1, hx.2.1.trans_le h, hx.2.2.trans_le (mul_le_mul_of_nonneg_right h (by linarith))⟩

/-- **The cusp part is a horoball of the hyperboloid**, multiplied by `κ` and moved to `p`: the form in which the surfaces `κx + f(x)`, `f = p` near `u`,
have it. -/
theorem mem_cuspPart_iff (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (hκ : 0 < κ) : x ∈ cuspPart p u κ r₀ ↔
    ∃ h : Causal.Minkowski 2, 0 < h.1 ∧ 𝐐 h = -1 ∧ κ * -minkB h u < r₀ ∧ x = p + κ • h := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hF := isFutureTimelike_of_hgt hu hu0 h1 (by rw [h3]; have := pow_pos hκ 2; linarith)
    refine ⟨κ⁻¹ • (x - p), by simpa using mul_pos (inv_pos.2 hκ) hF.1, by rw [minkQ_smul, h3]; field_simp, ?_, ?_⟩
    · rw [minkB_smul_left, ← mul_neg, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]; exact h2
    · rw [smul_smul, mul_inv_cancel₀ hκ.ne', one_smul, add_sub_cancel]
  · rintro ⟨h, h1, h2, h3, rfl⟩
    have hF : IsFutureTimelike h := ⟨h1, by rw [h2]; norm_num⟩
    have h4 := minkB_neg_of_isFutureTimelike hF (⟨hu0.le, hu.le⟩ : IsFutureCausal u) fun h0 => by rw [h0] at hu0; exact lt_irrefl _ hu0
    have h5 : hgt p u (p + κ • h) = κ * -minkB h u := by rw [hgt, add_sub_cancel_left, minkB_smul_left]; ring
    exact ⟨by rw [h5]; exact mul_pos hκ (by linarith), by rwa [h5], by rw [add_sub_cancel_left, minkQ_smul, h2]; ring⟩

/-- An isometry takes a future null vector to a future null vector. -/
theorem null_linOf (g : isom 2) (hu : 𝐐 u = 0) (hu0 : 0 < u.1) : 𝐐 (linOf g u) = 0 ∧ 0 < (linOf g u).1 := by
  have hq : 𝐐 (linOf g u) = 0 := (lorentz.minkQ_apply g.2 u).trans hu
  have hf : IsFutureCausal (linOf g u) := lorentz.isFutureCausal_apply g.2 ⟨hu0.le, hu.le⟩
  refine ⟨hq, lt_of_le_of_ne hf.1 fun h1 => ?_⟩
  have := (linOf g).map_eq_zero_iff.1 (eq_zero_of_fst_eq_zero h1.symm hf.2)
  rw [this] at hu0; exact lt_irrefl _ hu0

variable {S : Set (Causal.Minkowski 2)}

/-- **The translates of the tube by the `γ` that move the cusp part off itself are disjoint from it.** -/
theorem disjoint_smul_tube (hS : (minkowski 2).IsAcausal S) (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (hκ : 0 < κ) (hc : cuspPart p u κ r₀ ⊆ S) {γ : isom 2}
    (hγ : γ • S ⊆ S) (h : Disjoint (γ • cuspPart p u κ r₀) (cuspPart p u κ r₀)) : Disjoint (γ • cuspTube p u κ r₀) (cuspTube p u κ r₀) := by
  rw [smul_cuspTube]
  rw [smul_cuspPart] at h
  obtain ⟨hq, hp⟩ := null_linOf γ hu hu0
  exact disjoint_cuspTube hS hq hp (by rw [← smul_cuspPart]; exact (smul_set_mono hc).trans hγ) hu hu0 hκ hc h

end Action

/-! ## 5. The normal frame at a cusp -/

section Frame

open Causal Causal.Flat

/-- The null direction `∂_τ` of the axis of `𝔼₀`, read in `𝕄`: `u₀ = (1, (1, 0))`, of time coordinate `1`. -/
noncomputable def u₀ : Causal.Minkowski 2 := nullToMink (2, 0, 0)

theorem minkB_nullToMink (y z : ℝ × ℝ × ℝ) : minkB (nullToMink y) (nullToMink z) = -(y.1 * z.2.1 + y.2.1 * z.1) / 2 + y.2.2 * z.2.2 := by
  simp only [minkB, nullToMink_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

theorem minkQ_u₀ : 𝐐 u₀ = 0 := by rw [u₀, minkQ_nullToMink]; simp [nullQ]

theorem u₀_fst_pos : 0 < u₀.1 := by rw [u₀, fst_nullToMink]; simp

/-- `r` and `τ` in the coordinates `(τ, r, θ)`. -/
theorem hgt_btzPaperDev (q : ℝ × ℝ × ℝ) : hgt 0 u₀ (btzPaperDev q) = q.2.1 := by
  rw [hgt, sub_zero, btzPaperDev_eq_nullToMink, u₀, minkB_nullToMink]; simp only [btzPaperNull]; ring

theorem minkQ_btzPaperDev (q : ℝ × ℝ × ℝ) : 𝐐 (btzPaperDev q - 0) = -(2 * q.2.1 * (q.1 - q.2.1 / 2)) := by
  rw [sub_zero, btzPaperDev_eq_nullToMink, minkQ_nullToMink]; simp only [btzPaperNull, nullQ]; ring

/-- **The tube in the coordinates `(τ, r, θ)`**: `0 < r < r₀`, `τ − r/2 > κ²/2r₀`. -/
theorem btzPaperDev_mem_cuspTube_iff {κ r₀ : ℝ} (q : ℝ × ℝ × ℝ) :
    btzPaperDev q ∈ cuspTube 0 u₀ κ r₀ ↔ 0 < q.2.1 ∧ q.2.1 < r₀ ∧ κ ^ 2 / (2 * r₀) < q.1 - q.2.1 / 2 := by
  simp only [cuspTube, mem_setOf_eq, hgt_btzPaperDev, minkQ_btzPaperDev]
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  have h3 := h1.trans h2
  rw [div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **The cusp part in the coordinates `(τ, r, θ)`**: `τ = r/2 + κ²/2r`, `0 < r < r₀`. -/
theorem btzPaperDev_mem_cuspPart_iff {κ r₀ : ℝ} (q : ℝ × ℝ × ℝ) :
    btzPaperDev q ∈ cuspPart 0 u₀ κ r₀ ↔ 0 < q.2.1 ∧ q.2.1 < r₀ ∧ q.1 = q.2.1 / 2 + κ ^ 2 / (2 * q.2.1) := by
  simp only [cuspPart, mem_setOf_eq, hgt_btzPaperDev, minkQ_btzPaperDev]
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [neg_inj, ← sub_eq_iff_eq_add', eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- Two isometries that agree everywhere are equal. -/
theorem isom_eq_of_eqOn' {g g' : isom 2} (h : ∀ q : Causal.Minkowski 2, g • q = g' • q) : g = g' := Subtype.ext (AffineEquiv.ext h)

/-- Two null frames are exchanged by an element of `SO₀(1, 2)`, up to the sign of `e`. -/
theorem exists_lorentz_of_frames {u e w u' e' w' : Causal.Minkowski 2} (F : IsNullFrame2 u e w) (F' : IsNullFrame2 u' e' w') (hu : 0 < u.1)
    (hu' : 0 < u'.1) : ∃ A ∈ lorentz 2, A u = u' := by
  have hQu : 𝐐 u = 0 := by rw [minkQ_eq_minkB]; exact F.uu
  have hQu' : 𝐐 u' = 0 := by rw [minkQ_eq_minkB]; exact F'.uu
  -- the linear map that exchanges the bases
  have key : ∀ {e₁ : Causal.Minkowski 2} (F₁ : IsNullFrame2 u' e₁ w'), ∃ A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2,
      A u = u' ∧ A e = e₁ ∧ A w = w' ∧ ∀ v, 𝐐 (A v) = 𝐐 v := by
    intro e₁ F₁
    set A := F.basis.equiv F₁.basis (Equiv.refl _) with hA
    have h : ∀ i, A (![u, e, w] i) = ![u', e₁, w'] i := fun i => by
      rw [← F.basis_apply, ← F₁.basis_apply, hA, Module.Basis.equiv_apply]; rfl
    have h0 : A u = u' := h 0
    have h1 : A e = e₁ := h 1
    have h2 : A w = w' := h 2
    refine ⟨A, h0, h1, h2, fun v => ?_⟩
    have h3 : A v = (-minkB v w) • u' + minkB v e • e₁ + (-minkB v u) • w' := by
      conv_lhs => rw [F.expand v]
      rw [map_add, map_add, map_smul, map_smul, map_smul, h0, h1, h2]
    rw [minkQ_eq_minkB, minkQ_eq_minkB, h3, F.minkB_eq v v]
    simp only [minkB_add_left, minkB_add_right, minkB_smul_left, minkB_smul_right, F₁.uu, F₁.ue, F₁.uw, F₁.eu, F₁.ee, F₁.ew, F₁.wu, F₁.we, F₁.ww]
    ring
  -- it keeps the future
  have fut : ∀ A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2, A u = u' → (∀ v, 𝐐 (A v) = 𝐐 v) → ∀ v, IsFutureCausal v → IsFutureCausal (A v) := by
    intro A h0 hQ v hv
    have hB : ∀ x y, minkB (A x) (A y) = minkB x y := fun x y => minkB_map hQ x y
    rcases isFutureCausal_or_neg_of_minkQ_nonpos (show 𝐐 (A v) ≤ 0 by rw [hQ]; exact hv.2) with h | h
    · exact h
    have h1 := minkB_nonpos_of_isFutureCausal h (⟨hu'.le, hQu'.le⟩ : IsFutureCausal u')
    have h2 := minkB_nonpos_of_isFutureCausal hv (⟨hu.le, hQu.le⟩ : IsFutureCausal u)
    rw [minkB_neg_left, ← h0, hB] at h1
    obtain ⟨l, rfl⟩ := eq_smul_of_minkB_eq_zero hQu hu hv (by linarith)
    have hl : 0 ≤ l := by
      have := hv.1
      rw [Prod.smul_fst, smul_eq_mul] at this
      exact nonneg_of_mul_nonneg_left this hu
    rw [map_smul, h0]
    exact ⟨by simpa using mul_nonneg hl hu'.le, by rw [minkQ_smul, hQu', mul_zero]⟩
  have F'' : IsNullFrame2 u' (-e') w' := ⟨F'.uu, F'.ww, F'.uw, by rw [minkB_neg_left, minkB_neg_right, neg_neg, F'.ee],
    by rw [minkB_neg_right, F'.ue, neg_zero], by rw [minkB_neg_right, F'.we, neg_zero]⟩
  obtain ⟨A, h0, h1, h2, hQ⟩ := key F'
  obtain ⟨A', h0', h1', h2', hQ'⟩ := key F''
  have hd : LinearMap.det (A : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2) = 1 ∨ LinearMap.det (A : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2) = -1 :=
    by
      have h3 := det_sq_of_minkQ (A := (A : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2)) hQ
      rcases mul_eq_zero.1 (show (LinearMap.det (A : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2) - 1) *
        (LinearMap.det (A : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2) + 1) = 0 by linear_combination h3) with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  rcases hd with hd | hd
  · exact ⟨A, ⟨hQ, fut A h0 hQ, hd⟩, h0⟩
  · refine ⟨A', ⟨hQ', fut A' h0' hQ', ?_⟩, h0'⟩
    set R : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2 := (A' : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2) ∘ₗ (A.symm : Causal.Minkowski 2 →ₗ[ℝ] _) with hR
    have hRv : ∀ v, R (A v) = A' v := fun v => congrArg A' (A.symm_apply_apply v)
    have hRA : (A' : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2) = R ∘ₗ (A : Causal.Minkowski 2 →ₗ[ℝ] _) := LinearMap.ext fun v => (hRv v).symm
    have r0 : R u' = u' := by have := hRv u; rwa [h0, h0'] at this
    have r1 : R e' = -e' := by have := hRv e; rwa [h1, h1'] at this
    have r2 : R w' = w' := by have := hRv w; rwa [h2, h2'] at this
    have hdR : LinearMap.det R = -1 := by
      rw [← LinearMap.det_toMatrix F'.basis, Matrix.det_fin_three]
      simp only [F'.toMatrix_apply, frameCoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        r0, r1, r2, minkB_neg_left, F'.uu, F'.ue, F'.uw, F'.eu, F'.ee, F'.ew, F'.wu, F'.we, F'.ww]
      norm_num
    rw [hRA, LinearMap.det_comp, hdR, hd]; norm_num

/-- **The frame at `p + ℝu`**: an isometry that takes the axis of `𝔼₀` to `p + ℝu`, and `∂_τ` to `u`. -/
theorem exists_frame {u : Causal.Minkowski 2} (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (p : Causal.Minkowski 2) :
    ∃ g : isom 2, g • (0 : Causal.Minkowski 2) = p ∧ linOf g u₀ = u := by
  obtain ⟨e, w, F⟩ := exists_isNullFrame2 (fun h => by rw [h] at hu0; exact lt_irrefl _ hu0) hu
  obtain ⟨e', w', F'⟩ := exists_isNullFrame2 (u := u₀) (fun h => by have := u₀_fst_pos; rw [h] at this; exact lt_irrefl _ this) minkQ_u₀
  obtain ⟨A, hA, h⟩ := exists_lorentz_of_frames F' F u₀_fst_pos hu0
  refine ⟨⟨AffineEquiv.constVAdd ℝ (Causal.Minkowski 2) p, constVAdd_mem_isom p⟩ * ⟨A.toAffineEquiv, hA⟩, ?_, ?_⟩
  · rw [mul_smul]
    show p +ᵥ A 0 = p
    rw [map_zero, vadd_eq_add, add_zero]
  · rw [linOf_mul]; exact h

theorem btzHol_smul (a : ℝ) (y : ℝ × ℝ × ℝ) : btzHol 0 a • nullToMink y = nullToMink (parab a y) := by
  have h := btzHol_zpow_smul 0 a 1 y
  rw [zpow_one, parabAff_zpow] at h
  rw [h]; simp

theorem isNullFrame2_std : IsNullFrame2 u₀ (nullToMink (0, 0, 1)) (nullToMink (0, 1, 0)) := by
  constructor <;> simp only [u₀, minkB_nullToMink] <;> norm_num

/-- `|c x − x|² = a² r(x)²` for `c` the null rotation of angle `a` around `p + ℝu`. -/
theorem minkQ_conj_smul_sub {g : isom 2} (a : ℝ) (x : Causal.Minkowski 2) :
    𝐐 ((g * btzHol 0 a * g⁻¹) • x - x) = a ^ 2 * hgt (g • (0 : Causal.Minkowski 2)) (linOf g u₀) x ^ 2 := by
  obtain ⟨x, rfl⟩ : ∃ y, x = g • y := ⟨g⁻¹ • x, by rw [smul_inv_smul]⟩
  rw [hgt_smul, mul_smul, mul_smul, inv_smul_smul, isom_minkQ_sub]
  obtain ⟨y, rfl⟩ := nullToMink.surjective x
  rw [btzHol_smul, ← map_sub, minkQ_nullToMink, hgt, sub_zero, u₀, minkB_nullToMink]
  simp only [parab_apply, nullQ, Prod.fst_sub, Prod.snd_sub]
  ring

/-- An isometry that fixes `p` and `u` is a null rotation around `p + ℝu`. -/
theorem exists_eq_conj {p u : Causal.Minkowski 2} {g c : isom 2} (hg : g • (0 : Causal.Minkowski 2) = p) (hgu : linOf g u₀ = u) (hp : c • p = p)
    (hcu : linOf c u = u) : ∃ a : ℝ, c = g * btzHol 0 a * g⁻¹ := by
  have F := isNullFrame2_std
  set k := g⁻¹ * c * g with hk
  have k0 : k • (0 : Causal.Minkowski 2) = 0 := by rw [hk, mul_smul, mul_smul, hg, hp, ← hg, inv_smul_smul]
  have ku : linOf k u₀ = u₀ := by
    rw [hk, linOf_mul, linOf_mul, linOf_inv]
    show (linOf g).symm (linOf c (linOf g u₀)) = u₀
    rw [hgu, hcu, ← hgu, LinearEquiv.symm_apply_apply]
  have hlin : ∀ (h : isom 2), h • (0 : Causal.Minkowski 2) = 0 → ∀ x, h • x = linOf h x := fun h h0 x => by
    have := smul_sub_smul h x 0
    rwa [h0, sub_zero, sub_zero] at this
  set a := -minkB (linOf k (nullToMink (0, 0, 1))) (nullToMink (0, 1, 0)) with ha
  have h1 := F.isNullRot2_of_fix (linOf_mem k) ku
  have b0 : btzHol 0 a • (0 : Causal.Minkowski 2) = 0 := by
    have := btzHol_smul a 0
    rwa [map_zero, map_zero, map_zero] at this
  have h2 : IsNullRot2 u₀ (nullToMink (0, 0, 1)) (nullToMink (0, 1, 0)) a (linOf (btzHol 0 a)) := by
    constructor <;> rw [← hlin _ b0] <;> simp only [u₀, btzHol_smul, ← map_smul, ← map_add] <;> congr 1 <;>
      simp only [parab_apply, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
  have h3 : linOf k = linOf (btzHol 0 a) := F.ext (by rw [h1.hu, h2.hu]) (by rw [h1.he, h2.he]) (by rw [h1.hw, h2.hw])
  have h4 : k = btzHol 0 a := isom_eq_of_eqOn' fun x => by rw [hlin k k0, hlin _ b0, h3]
  refine ⟨a, ?_⟩
  rw [← h4, hk]; group

/-- **The normal form of the holonomy of a cusp** (« up to composing `𝒟̂` by a hyperbolic isometry we may assume `Θ = 2π` », l.1242): if `c ≠ 1` fixes `p` and
`u`, there is a multiple `λu` of `u` and a frame in which `c` is the holonomy of `𝔼₀`, or its inverse. -/
theorem exists_normal_frame {p u : Causal.Minkowski 2} {c : isom 2} (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (hp : c • p = p) (hcu : linOf c u = u) (hc : c ≠ 1) :
    ∃ l : ℝ, 0 < l ∧ ∃ g : isom 2, g • (0 : Causal.Minkowski 2) = p ∧ linOf g u₀ = l • u ∧
      (c = g * btzHol 0 (2 * π) * g⁻¹ ∨ c = g * btzHol 0 (-(2 * π)) * g⁻¹) := by
  obtain ⟨g, hg, hgu⟩ := exists_frame hu hu0 p
  obtain ⟨a, ha⟩ := exists_eq_conj hg hgu hp hcu
  have ha0 : a ≠ 0 := by
    rintro rfl
    refine hc (ha.trans ?_)
    have : btzHol 0 0 = 1 := isom_eq_of_eqOn' fun x => by
      obtain ⟨y, rfl⟩ := nullToMink.surjective x
      rw [btzHol_smul, parab_zero, one_smul]
    rw [this]; group
  have hπ := Real.pi_pos
  set l := |a| / (2 * π) with hl
  have hl0 : 0 < l := div_pos (abs_pos.2 ha0) (by positivity)
  obtain ⟨g', hg', hgu'⟩ := exists_frame (u := l • u) (by rw [minkQ_smul, hu, mul_zero]) (by simpa using mul_pos hl0 hu0) p
  obtain ⟨a', ha'⟩ := exists_eq_conj hg' hgu' hp (by rw [map_smul, hcu])
  refine ⟨l, hl0, g', hg', hgu', ?_⟩
  have h1 := minkQ_conj_smul_sub (g := g) a (g • btzPaperDev (0, 1, 0))
  have h2 := minkQ_conj_smul_sub (g := g') a' (g • btzPaperDev (0, 1, 0))
  rw [← ha, hgt_smul, hgt_btzPaperDev] at h1
  rw [← ha', hg', hgu', hgt_smul_right, ← hg, ← hgu, hgt_smul, hgt_btzPaperDev, h1] at h2
  have h3 : a' ^ 2 = (2 * π) ^ 2 := by
    have h4 : l ^ 2 * (2 * π) ^ 2 = a ^ 2 := by rw [hl, div_pow, sq_abs]; field_simp
    have h5 : 0 < l ^ 2 := by positivity
    simp only [one_pow, mul_one] at h2
    refine mul_left_cancel₀ h5.ne' ?_
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
  · exact Or.inl (h ▸ ha')
  · exact Or.inr (h ▸ ha')

end Frame

/-! ## 6. The tubes of `𝔼₀`; a flat spacetime as an `𝔼_{≥0}`-manifold -/

section Manifolds

open EGeZeroBridge EGeZeroExtensions IsomFamily SingSubmanifold

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

universe u

/-- `𝔼₀`, as an `𝔼_{≥0}`-manifold. -/
@[reducible] noncomputable def mod0 : EGeZeroMfd.{0} := .ofSpacetime (isSpacetime_model none)

/-- The coordinates `(τ, r e^{iθ})` of `𝔼₀`. -/
noncomputable abbrev co : mod0 ≃ₜ E0 := E0.toPaper

/-- **The open tube `{r < R, τ − r/2 > v}` of `𝔼₀`**, the interior of the spear of vertex `(v, 0)` and radius `R`. -/
def fullTube (v R : ℝ) : Opens mod0 :=
  ⟨{x | v < E0.fcoord (co x) ∧ E0.rad (co x) < R}, (isOpen_lt continuous_const (E0.continuous_fcoord.comp co.continuous)).inter
    (isOpen_lt (E0.continuous_rad.comp co.continuous) continuous_const)⟩

/-- The open tube as an `𝔼_{≥0}`-manifold: a neighbourhood of the BTZ half-line `{r = 0, τ > v}`. -/
@[reducible] noncomputable def tubeMfd (v R : ℝ) : EGeZeroMfd.{0} := mod0.opens (fullTube v R)

/-- **The regular part of the open tube.** -/
@[reducible] noncomputable def regTube (v R : ℝ) : EGeZeroMfd.{0} := (tubeMfd v R).opens (regPos (tubeMfd v R))

theorem mem_singType_mod0_iff (x : mod0) : x ∈ singType mod0 0 ↔ (co x).2 = 0 := by
  refine ⟨fun h => ?_, fun h => ⟨fun hr => (E0.mem_reg_iff_toPaper x).1 hr h, hasType_model none x⟩⟩
  by_contra h0
  exact h.1 ((E0.mem_reg_iff_toPaper x).2 h0)

/-- **The BTZ points of the tube** are those of its axis. -/
theorem mem_singType_tubeMfd_iff {v R : ℝ} (x : tubeMfd v R) : x ∈ singType (tubeMfd v R) 0 ↔ (co x.1).2 = 0 := by
  rw [← mem_singType_mod0_iff]
  exact (mem_singType_iff_of_isOpenEmbedding (isAEMorphism_opensSingular_val (fullTube v R)) (fullTube v R).isOpen.isOpenEmbedding_subtypeVal).symm

/-- The coordinates of a point of the regular part of the tube. -/
noncomputable def cd {v R : ℝ} (x : regTube v R) : E0 := co x.1.1

variable {v R : ℝ}

theorem cd_injective : Injective (cd : regTube v R → E0) := fun _ _ h => Subtype.ext (Subtype.ext (co.injective h))

theorem continuous_cd : Continuous (cd : regTube v R → E0) := co.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)

theorem cd_snd_ne_zero (x : regTube v R) : (cd x).2 ≠ 0 := fun h => x.2 ((mem_singType_tubeMfd_iff x.1).2 h)

theorem rad_cd_pos (x : regTube v R) : 0 < E0.rad (cd x) := norm_pos_iff.2 (cd_snd_ne_zero x)

theorem rad_cd_lt (x : regTube v R) : E0.rad (cd x) < R := x.1.2.2

theorem lt_fcoord_cd (x : regTube v R) : v < E0.fcoord (cd x) := x.1.2.1

/-- The points of the regular part of the tube. -/
theorem exists_cd_eq {w : E0} (h0 : 0 < E0.rad w) (h1 : E0.rad w < R) (h2 : v < E0.fcoord w) : ∃ x : regTube v R, cd x = w := by
  have e : co (co.symm w) = w := co.apply_symm_apply w
  refine ⟨⟨⟨co.symm w, ?_⟩, ?_⟩, e⟩
  · show v < E0.fcoord (co (co.symm w)) ∧ E0.rad (co (co.symm w)) < R
    rw [e]; exact ⟨h2, h1⟩
  · intro h
    have := (mem_singType_tubeMfd_iff _).1 h
    rw [e] at this
    exact h0.ne' (norm_eq_zero.2 this)

/-- The regular part of the tube has no singular point of type `0`. -/
theorem singType_regTube : singType (regTube v R) 0 = ∅ :=
  eq_empty_iff_forall_notMem.2 fun x hx => x.2 ((mem_singType_iff_of_isOpenEmbedding (isAEMorphism_opensSingular_val (regPos (tubeMfd v R)))
    (regPos (tubeMfd v R)).isOpen.isOpenEmbedding_subtypeVal).2 hx)

/-- The tube is a BTZ-extension of its regular part. -/
theorem isBTZEmbedding_regTube : EGeZeroExtensions.IsBTZEmbedding (M := regTube v R) (N := tubeMfd v R) (Subtype.val : regTube v R → tubeMfd v R) := isBTZEmbedding_regPos

/-- The inclusion in `𝔼₀` is an a.e. morphism and an open embedding. -/
theorem regTube_incl : IsAEMorphism 𝐆 𝐗 (fun x : regTube v R => (x.1.1 : mod0)) ∧ IsOpenEmbedding fun x : regTube v R => (x.1.1 : mod0) :=
  ⟨(isAEMorphism_opensSingular_val (fullTube v R)).comp (isAEMorphism_opensSingular_val (regPos (tubeMfd v R))),
    (fullTube v R).isOpen.isOpenEmbedding_subtypeVal.comp (regPos (tubeMfd v R)).isOpen.isOpenEmbedding_subtypeVal⟩

/-! ### Flat spacetimes -/

variable (B : Causal.Flat.FlatSpacetime.{u} 2)

theorem isAEAtlas_flat : IsAEAtlas 𝐆 (atlas 𝐗 B) := by
  have hs : support (atlas 𝐗 B) = univ := support_eq_univ_iff.2 fun x => ⟨_, chart_mem_atlas 𝐗 x, mem_chart_source 𝐗 x⟩
  refine ⟨isGXAtlas_of_eventually fun e he e' he' x hx => ?_, by
    haveI := ChartedSpace.locallyConnectedSpace 𝐗 B
    rw [hs]; exact isPortly_univ⟩
  obtain ⟨g, O, hxO, -, h⟩ := Causal.exists_smul_eq_of_mem_gxGroupoid (HasGroupoid.compatible (G := Causal.gxGroupoid 𝐆 𝐗) he he') hx.1 hx.2
  exact ⟨g, mem_of_superset (O.isOpen.mem_nhds hxO) h⟩

/-- The singular `𝕄`-structure of a flat spacetime: that of its flat charts, with no singular point. -/
@[reducible] noncomputable def flatStr : SingularGXStructure 𝐆 𝐗 B := ⟨_, (isAEAtlas_flat B).isMaximalAEAtlas_maximalAEAtlas⟩

theorem mem_aeAtlas_flat {e : OpenPartialHomeomorph B 𝐗} (he : e ∈ atlas 𝐗 B) : letI := flatStr B; e ∈ aeAtlas 𝐆 𝐗 B :=
  (isAEAtlas_flat B).subset_maximalAEAtlas he

/-- **A flat spacetime as an `𝔼_{≥0}`-manifold.** -/
noncomputable def flatMfd : EGeZeroMfd.{u} :=
  letI := flatStr B
  { carrier := B, isEManifold := fun x hx => absurd (mem_support.2 ⟨_, mem_aeAtlas_flat B (chart_mem_atlas 𝐗 x), mem_chart_source 𝐗 x⟩) hx }

/-- It is regular. -/
theorem reg_flatMfd : Reg 𝐆 𝐗 (flatMfd B) = univ :=
  letI := flatStr B
  eq_univ_of_forall (s := Reg 𝐆 𝐗 B) fun x => mem_support.2 ⟨_, mem_aeAtlas_flat B (chart_mem_atlas 𝐗 x), mem_chart_source 𝐗 x⟩

theorem singType_flatMfd (α : ℝ) : singType (flatMfd B) α = ∅ :=
  eq_empty_iff_forall_notMem.2 fun x hx => hx.1 (by rw [reg_flatMfd]; trivial)

/-- The flat causality of `B`. -/
noncomputable def flatC : Causal.Causality (flatMfd B) := Causal.Flat.flatCausality 2 B

/-- **Its natural causality is the flat one**: so `B` globally hyperbolic is, as an `𝔼_{≥0}`-manifold, what the gluing asks. -/
theorem isSpacetime_flatMfd : IsSpacetime (flatC B) := by
  letI := flatStr B
  exact (⟨inferInstance, inferInstance, (flatMfd B).isEManifold, Causal.Flat.flatCausality_absolutelyMinimal, fun x =>
    Or.inl ⟨_, mem_aeAtlas_flat B (chart_mem_atlas 𝐗 x), mem_chart_source 𝐗 x, Causal.Flat.flatCausality_chartIso_chartAt x⟩⟩ :
      IsSpacetime (M := B) (Causal.Flat.flatCausality 2 B))

/-! ## 7. The tube in a quotient -/

open Causal.Flat (linOf)
open DomainQuotient (IsQuotProj domOpens)

variable {B}

/-- `𝒟₀(τ, r, θ)` moved by `g`, for `w = (τ, z)`, `r = |z|`. -/
noncomputable def dv (g : 𝐆) (w : E0) (θ : ℝ) : 𝐗 := g • btzPaperDev (w.1, E0.rad w, θ)

theorem btzHol_smul_dev (a τ r θ : ℝ) : btzHol 0 a • btzPaperDev (τ, r, θ) = btzPaperDev (τ, r, θ - a) := by
  rw [btzPaperDev_eq_nullToMink, btzPaperDev_eq_nullToMink, btzHol_smul]
  congr 1
  simp only [btzPaperNull, parab_apply]
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp only <;> ring

theorem btzHol_zpow (a : ℝ) (k : ℤ) : btzHol 0 a ^ k = btzHol 0 (k * a) := isom_eq_of_eqOn' fun x => by
  obtain ⟨y, rfl⟩ := nullToMink.surjective x
  rw [btzHol_zpow_smul, parabAff_zpow, btzHol_smul, zero_add, sub_zero]

theorem conj_btzHol_smul_dv (g : 𝐆) (a : ℝ) (w : E0) (θ : ℝ) : (g * btzHol 0 a * g⁻¹) • dv g w θ = dv g w (θ - a) := by
  rw [dv, mul_smul, mul_smul, inv_smul_smul, btzHol_smul_dev, dv]

theorem btzPaperDev_injOn {q q' : ℝ × ℝ × ℝ} (hq : 0 < q.2.1) (h : btzPaperDev q = btzPaperDev q') : q = q' := by
  rw [btzPaperDev_eq_nullToMink, btzPaperDev_eq_nullToMink] at h
  have h1 := nullToMink.injective h
  obtain ⟨τ, r, θ⟩ := q
  obtain ⟨τ', r', θ'⟩ := q'
  simp only [btzPaperNull, Prod.mk.injEq] at h1 hq
  obtain ⟨h2, rfl, h3⟩ := h1
  have h4 : θ = θ' := mul_left_cancel₀ hq.ne' (by linarith)
  subst h4
  have h5 : τ = τ' := by linarith
  rw [h5]

variable {p u : 𝐗} {κ r₀ : ℝ} {g : 𝐆}

/-- The tube of `p + ℝu` is the image of that of `𝔼₀`. -/
theorem dv_mem_cuspTube_iff (hg : g • (0 : 𝐗) = p) (hgu : linOf g u₀ = u) (w : E0) (θ : ℝ) :
    dv g w θ ∈ cuspTube p u κ r₀ ↔ 0 < E0.rad w ∧ E0.rad w < r₀ ∧ κ ^ 2 / (2 * r₀) < E0.fcoord w := by
  rw [← hg, ← hgu, dv, mem_cuspTube_smul_iff, btzPaperDev_mem_cuspTube_iff]; rfl

theorem dv_mem_cuspPart_iff (hg : g • (0 : 𝐗) = p) (hgu : linOf g u₀ = u) (w : E0) (θ : ℝ) :
    dv g w θ ∈ cuspPart p u κ r₀ ↔ 0 < E0.rad w ∧ E0.rad w < r₀ ∧ w.1 = E0.rad w / 2 + κ ^ 2 / (2 * E0.rad w) := by
  rw [← hg, ← hgu, dv, mem_cuspPart_smul_iff, btzPaperDev_mem_cuspPart_iff]

/-- Each point of `{r > 0}` is some `𝒟₀(τ, r, θ)`. -/
theorem exists_dv_eq (hg : g • (0 : 𝐗) = p) (hgu : linOf g u₀ = u) {z : 𝐗} (hz : 0 < hgt p u z) :
    ∃ (w : E0) (θ : ℝ), E0.Polar w θ ∧ E0.rad w = hgt p u z ∧ dv g w θ = z := by
  obtain ⟨y, rfl⟩ : ∃ y, z = g • y := ⟨g⁻¹ • z, by rw [smul_inv_smul]⟩
  obtain ⟨⟨A, b, c⟩, rfl⟩ := nullToMink.surjective y
  rw [← hg, ← hgu, hgt_smul] at hz ⊢
  have hb : hgt 0 u₀ (nullToMink (A, b, c)) = b := by rw [hgt, sub_zero, u₀, minkB_nullToMink]; simp only; ring
  rw [hb] at hz ⊢
  set θ := -c / b with hθ
  have hr : E0.rad (((A - b * θ ^ 2 + b) / 2, (b : ℂ) * Complex.exp (θ * Complex.I)) : E0) = b := by
    rw [E0.rad, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hz.le]
  refine ⟨((A - b * θ ^ 2 + b) / 2, (b : ℂ) * Complex.exp (θ * Complex.I)), θ, by rw [E0.Polar, hr], hr, ?_⟩
  rw [dv, hr, btzPaperDev_eq_nullToMink]
  congr 2
  simp only [btzPaperNull]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · simp only; ring
  · simp only [hθ]; field_simp

/-- **The embedding of the regular part of the tube.** `T ⊆ W` the tube of `p + ℝu`, which meets no other translate than those by the powers of the null
rotation `g btzHol 0 (2pr) g⁻¹ ∈ Γ`. -/
theorem exists_embedding {Γ : Subgroup 𝐆} {W : Opens 𝐗} {pr : W → B} (hπ : IsQuotProj Γ pr) (hg : g • (0 : 𝐗) = p) (hgu : linOf g u₀ = u)
    (hT : cuspTube p u κ r₀ ⊆ W) (hc : g * btzHol 0 (2 * π) * g⁻¹ ∈ Γ)
    (hΓ : ∀ γ ∈ Γ, (γ • cuspTube p u κ r₀ ∩ cuspTube p u κ r₀).Nonempty → γ ∈ Subgroup.zpowers (g * btzHol 0 (2 * π) * g⁻¹)) :
    ∃ j : regTube (κ ^ 2 / (2 * r₀)) r₀ → flatMfd B, IsOpenEmbedding j ∧ IsAEMorphism 𝐆 𝐗 j ∧
      ∀ x θ, E0.Polar (cd x) θ → ∃ h : dv g (cd x) θ ∈ W, j x = pr ⟨_, h⟩ := by
  letI := flatStr B
  have hmT : ∀ (x : regTube (κ ^ 2 / (2 * r₀)) r₀) θ, dv g (cd x) θ ∈ cuspTube p u κ r₀ := fun x θ =>
    (dv_mem_cuspTube_iff hg hgu _ _).2 ⟨rad_cd_pos x, rad_cd_lt x, lt_fcoord_cd x⟩
  have hck : ∀ k : ℤ, (g * btzHol 0 (2 * π) * g⁻¹) ^ k = g * btzHol 0 (k * (2 * π)) * g⁻¹ := fun k => by rw [conj_zpow, btzHol_zpow]
  let j : regTube (κ ^ 2 / (2 * r₀)) r₀ → B := fun x => pr ⟨dv g (cd x) (Complex.arg (cd x).2), hT (hmT x _)⟩
  have hj : ∀ x θ, E0.Polar (cd x) θ → j x = pr ⟨dv g (cd x) θ, hT (hmT x _)⟩ := fun x θ hθ => by
    obtain ⟨k, hk⟩ := hθ.eq_add_int (E0.polar_arg (cd x)) (rad_cd_pos x)
    refine (hπ.fibre _ _).2 ⟨_, Γ.zpow_mem hc k, ?_⟩
    show (g * btzHol 0 (2 * π) * g⁻¹) ^ k • dv g (cd x) (Complex.arg (cd x).2) = dv g (cd x) θ
    rw [hck, conj_btzHol_smul_dv, hk]; congr 1; ring
  have hinj : Injective j := fun x y hxy => by
    obtain ⟨γ, hγ, h⟩ := (hπ.fibre _ _).1 hxy
    have h' : γ • dv g (cd x) (Complex.arg (cd x).2) = dv g (cd y) (Complex.arg (cd y).2) := h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hΓ γ hγ ⟨_, ⟨_, hmT x _, h'⟩, hmT y _⟩)
    rw [← hk, hck, conj_btzHol_smul_dv] at h'
    have h1 := btzPaperDev_injOn (rad_cd_pos x) (MulAction.injective g h')
    simp only [Prod.mk.injEq] at h1
    obtain ⟨h2, h3, h4⟩ := h1
    refine cd_injective (Prod.ext h2 ?_)
    have h5 : E0.Polar (cd x) (Complex.arg (cd y).2) := by
      have := (E0.polar_arg (cd x)).add_int (-k)
      rwa [show Complex.arg (cd x).2 + 2 * π * ((-k : ℤ) : ℝ) = Complex.arg (cd y).2 by rw [← h4]; push_cast; ring] at this
    rw [E0.Polar] at h5
    rw [h5, h3]; exact (E0.polar_arg (cd y)).symm
  -- near `x`, with the angle continuous
  have hloc : ∀ x, ∃ P : regTube (κ ^ 2 / (2 * r₀)) r₀ → W, (∀ y, j y = pr (P y)) ∧ ContinuousAt P x ∧
      ∃ c ∈ aeAtlas 𝐆 𝐗 (regTube (κ ^ 2 / (2 * r₀)) r₀), x ∈ c.source ∧ ∃ h : 𝐆, ∀ᶠ y in 𝓝 x, (P y : 𝐗) = h • c y := by
    intro x
    set θ₀ := Complex.arg (cd x).2
    let ϑ : regTube (κ ^ 2 / (2 * r₀)) r₀ → ℝ := fun y => Complex.arg ((cd y).2 / (cd x).2) + θ₀
    have hϑ : ∀ y, E0.Polar (cd y) (ϑ y) := fun y => by
      have e1 := E0.polar_arg (cd x)
      have e2 := Complex.norm_mul_exp_arg_mul_I ((cd y).2 / (cd x).2)
      have hx0 := cd_snd_ne_zero x
      have hn : (‖(cd x).2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx0)
      rw [E0.Polar] at e1
      rw [norm_div, Complex.ofReal_div] at e2
      have hn' : (E0.rad (cd x) : ℂ) ≠ 0 := hn
      have e4 : (cd y).2 = (E0.rad (cd y) : ℂ) / (E0.rad (cd x) : ℂ) * Complex.exp (Complex.arg ((cd y).2 / (cd x).2) * Complex.I) *
          ((E0.rad (cd x) : ℂ) * Complex.exp (θ₀ * Complex.I)) := (div_mul_cancel₀ _ hx0).symm.trans (congrArg₂ (· * ·) e2.symm e1)
      refine e4.trans ?_
      simp only [ϑ, Complex.ofReal_add, add_mul, Complex.exp_add]
      field_simp
    refine ⟨fun y => ⟨dv g (cd y) (ϑ y), hT (hmT y _)⟩, fun y => hj y _ (hϑ y), ?_⟩
    have hdv : ∀ y, dv g (cd y) (ϑ y) = (g * BTZIsom.gShift 0 θ₀) • flat none (cd x) (cd y) := fun y => by
      rw [mul_smul]
      show g • btzPaperDev _ = g • BTZIsom.gShift 0 θ₀ • btzPaperDev (cylAt (cd x) (cd y))
      rw [← BTZIsom.btzPaperDev_shift_angle]
      simp only [cylAt, add_zero]; rfl
    have hι := regTube_incl (v := κ ^ 2 / (2 * r₀)) (R := r₀)
    have hxr : x ∈ Reg 𝐆 𝐗 (regTube (κ ^ 2 / (2 * r₀)) r₀) :=
      (mem_reg_iff_of_isOpenEmbedding hι.2 hι.1 x).1 ((E0.mem_reg_iff_toPaper _).2 (cd_snd_ne_zero x))
    obtain ⟨c, hc, c', hc', hxc, hxc', g₁, hg₁⟩ := exists_charts hι.1 hι.2 hxr
    obtain ⟨g₂, hg₂⟩ := flat_chart (a := none) (x := x.1.1) (cd_snd_ne_zero x) hc' hxc'
    have hev : ∀ᶠ y in 𝓝 x, dv g (cd y) (ϑ y) = (g * BTZIsom.gShift 0 θ₀ * g₂ * g₁) • c y := by
      filter_upwards [hg₁, hι.2.continuous.continuousAt.eventually hg₂] with y h1 h2
      have h2' : flat none (cd x) (cd y) = g₂ • c' y.1.1 := h2
      rw [hdv, h2', h1]; simp only [mul_smul]
    refine ⟨?_, c, hc, hxc, _, hev⟩
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    refine ContinuousAt.congr ?_ (hev.mono fun _ h => h.symm)
    exact ((continuous_const_smul _).continuousAt).comp (c.continuousAt hxc)
  have hcont : Continuous j := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨P, h1, h2, -⟩ := hloc x
    rw [show j = pr ∘ P from funext h1]
    exact hπ.covering.continuous.continuousAt.comp h2
  have hae : IsAEMorphism 𝐆 𝐗 j := by
    refine isAEMorphismOf_of_charts (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 _).1 (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 B).1 hcont (isPortly_reg 𝐆 𝐗 _) fun x _ => ?_
    obtain ⟨P, h1, h2, c, hc, hxc, h, hev⟩ := hloc x
    obtain ⟨k, hk⟩ := (Causal.Flat.isLocalIsometry_iff_eventually.1 hπ.isometry).2 (P x)
    refine ⟨c, hc, chartAt 𝐗 (j x), mem_aeAtlas_flat B (chart_mem_atlas 𝐗 _), hxc, mem_chart_source 𝐗 _, k * h, ?_⟩
    filter_upwards [hev, h2.eventually hk] with y h3 h4
    rw [h1, h1 y, h4, mul_smul, ← h3]; rfl
  exact ⟨j, (isEmbedding_iff_injective (regTube _ _).isEManifold (flatMfd B).isEManifold hae).2.2 hinj, hae, fun x θ hθ => ⟨hT (hmT x θ), hj x θ hθ⟩⟩

/-! ## 8. A cusp, and the theorem -/

section Main

open Causal.Flat (IsEntireAcausalGraph isom_minkQ_sub)

variable {Γ : Subgroup 𝐆} {W : Opens 𝐗} {pr : W → B} {S : Set 𝐗} {c : 𝐆}

/-- **A cusp of the `Γ`-invariant surface `S`**: near the null direction `u`, `S` is `p + κℋ`, and `c ∈ Γ`, a null rotation around `p + ℝu`, generates
the elements of `Γ` that do not move the cusp part off itself. -/
structure IsCusp (Γ : Subgroup 𝐆) (S : Set 𝐗) (p u : 𝐗) (κ r₀ : ℝ) (c : 𝐆) : Prop where
  null : 𝐐 u = 0
  fst_pos : 0 < u.1
  κ_pos : 0 < κ
  r₀_pos : 0 < r₀
  subset : cuspPart p u κ r₀ ⊆ S
  mem : c ∈ Γ
  smul_p : c • p = p
  lin_u : linOf c u = u
  ne_one : c ≠ 1
  stab : ∀ γ ∈ Γ, (γ • cuspPart p u κ r₀ ∩ cuspPart p u κ r₀).Nonempty → γ ∈ Subgroup.zpowers c

/-- A cusp stays one for each smaller `r₀`. -/
theorem IsCusp.mono (h : IsCusp Γ S p u κ r₀ c) {r₁ : ℝ} (h0 : 0 < r₁) (h1 : r₁ ≤ r₀) : IsCusp Γ S p u κ r₁ c :=
  { h with
    r₀_pos := h0
    subset := (cuspPart_mono h1).trans h.subset
    stab := fun γ hγ hn => h.stab γ hγ (hn.mono (inter_subset_inter (smul_set_mono (cuspPart_mono h1)) (cuspPart_mono h1))) }

/-- A cusp does not depend on the length of `u`. -/
theorem IsCusp.smul (h : IsCusp Γ S p u κ r₀ c) {l : ℝ} (hl : 0 < l) : IsCusp Γ S p (l • u) κ (l * r₀) c where
  null := by rw [Causal.Flat.minkQ_smul, h.null, mul_zero]
  fst_pos := by simpa using mul_pos hl h.fst_pos
  κ_pos := h.κ_pos
  r₀_pos := mul_pos hl h.r₀_pos
  subset := by rw [cuspPart_smul hl]; exact h.subset
  mem := h.mem
  smul_p := h.smul_p
  lin_u := by rw [map_smul, h.lin_u]
  ne_one := h.ne_one
  stab := by rw [cuspPart_smul hl]; exact h.stab

/-- **The translate of the tube by `γ ∈ Γ`, `γ ∉ ⟨c⟩`, is disjoint from it.** -/
theorem IsCusp.disjoint_smul_tube (h : IsCusp Γ S p u κ r₀ c) (hS : (Causal.minkowski 2).IsAcausal S) {γ : 𝐆} (hγΓ : γ ∈ Γ) (hγ : γ • S ⊆ S)
    (hn : γ ∉ Subgroup.zpowers c) : Disjoint (γ • cuspTube p u κ r₀) (cuspTube p u κ r₀) := by
  refine CuspTube.disjoint_smul_tube hS h.null h.fst_pos h.κ_pos h.subset hγ ?_
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra h0
  exact hn (h.stab γ hγΓ (nonempty_iff_ne_empty.2 h0))

/-- The powers of `c` keep the tube. -/
theorem IsCusp.smul_tube (h : IsCusp Γ S p u κ r₀ c) (k : ℤ) : c ^ k • cuspTube p u κ r₀ = cuspTube p u κ r₀ := by
  have h1 : c • cuspTube p u κ r₀ = cuspTube p u κ r₀ := by rw [smul_cuspTube, h.smul_p, h.lin_u]
  exact Subgroup.zpow_mem (MulAction.stabilizer 𝐆 (cuspTube p u κ r₀)) (show c ∈ _ from h1) k

theorem IsCusp.zpow_smul_p (h : IsCusp Γ S p u κ r₀ c) (k : ℤ) : c ^ k • p = p :=
  Subgroup.zpow_mem (MulAction.stabilizer 𝐆 p) (show c ∈ _ from h.smul_p) k

/-- A future causal vector from the form and the sign of `r`. -/
theorem le_of_hgt (hu : 𝐐 u = 0) (hu0 : 0 < u.1) {x y : 𝐗} (h1 : hgt p u x < hgt p u y) (h2 : 𝐐 (y - x) ≤ 0) : (Causal.minkowski 2).le ⊤ x y := by
  refine Causal.Flat.le_top_iff_minkQ.2 ((Causal.Flat.isFutureCausal_or_neg_of_minkQ_nonpos h2).resolve_right fun h => ?_)
  have h3 := neg_minkB_nonneg hu hu0 h
  rw [Causal.Flat.minkB_neg_left, Causal.Flat.minkB_sub_left] at h3
  rw [hgt, hgt, Causal.Flat.minkB_sub_left, Causal.Flat.minkB_sub_left] at h1
  linarith

theorem minkQ_dv_sub (g : 𝐆) (w w' : E0) (θ θ' : ℝ) : 𝐐 (dv g w' θ' - dv g w θ) =
    E0.rad w * E0.rad w' * (θ' - θ) ^ 2 - 2 * (E0.rad w' - E0.rad w) * (E0.fcoord w' - E0.fcoord w) := by
  rw [dv, dv, isom_minkQ_sub, btzPaperDev_eq_nullToMink, btzPaperDev_eq_nullToMink, ← map_sub, minkQ_nullToMink]
  simp only [btzPaperNull, nullQ, Prod.fst_sub, Prod.snd_sub, E0.fcoord]
  ring

/-- **A turn before a high point.** `w₀` and `w` two points of `𝔼₀` with `r(w) ≥ 2 r(w₀)`, `w` high enough above `w₀`: a power of the null rotation `c` takes the
point over `w₀` before the point over `w`. -/
theorem exists_zpow_smul_le (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (hg : g • (0 : 𝐗) = p) (hgu : linOf g u₀ = u)
    (hc : c = g * btzHol 0 (2 * π) * g⁻¹ ∨ c = g * btzHol 0 (-(2 * π)) * g⁻¹) {w₀ w : E0} (h0 : 0 < E0.rad w₀) (h1 : 2 * E0.rad w₀ ≤ E0.rad w) (θ : ℝ)
    (h2 : E0.fcoord w₀ + E0.rad w₀ * π ^ 2 ≤ E0.fcoord w) : ∃ k : ℤ, (Causal.minkowski 2).le ⊤ (c ^ k • dv g w₀ 0) (dv g w θ) := by
  have hπ0 := Real.pi_pos
  set θ₁ := (round (θ / (2 * π)) : ℝ) * (2 * π) with hθ₁
  obtain ⟨k, hk⟩ : ∃ k : ℤ, c ^ k • dv g w₀ 0 = dv g w₀ θ₁ := by
    rcases hc with hc | hc
    · refine ⟨-round (θ / (2 * π)), ?_⟩
      rw [hc, conj_zpow, btzHol_zpow, conj_btzHol_smul_dv]; congr 1; push_cast; ring
    · refine ⟨round (θ / (2 * π)), ?_⟩
      rw [hc, conj_zpow, btzHol_zpow, conj_btzHol_smul_dv]; congr 1; ring
  refine ⟨k, hk ▸ le_of_hgt hu hu0 (p := p) ?_ ?_⟩
  · have h3 : ∀ w θ, hgt p u (dv g w θ) = E0.rad w := fun w θ => by rw [← hg, ← hgu, dv, hgt_smul, hgt_btzPaperDev]
    rw [h3, h3]; linarith
  · have hθ : (θ - θ₁) ^ 2 ≤ π ^ 2 := by
      have h1 := abs_sub_round (θ / (2 * π))
      have h2 : θ - θ₁ = (θ / (2 * π) - round (θ / (2 * π))) * (2 * π) := by rw [hθ₁]; field_simp
      refine sq_le_sq' ?_ ?_ <;> rw [h2] <;> obtain ⟨h3, h4⟩ := abs_le.1 h1 <;> nlinarith
    rw [minkQ_dv_sub]
    set r₁ := E0.rad w₀
    set R := E0.rad w
    have h3 : r₁ * R * (θ - θ₁) ^ 2 ≤ r₁ * R * π ^ 2 := mul_le_mul_of_nonneg_left hθ (by nlinarith)
    have h4 : R / 2 * (r₁ * π ^ 2) ≤ (R - r₁) * (E0.fcoord w - E0.fcoord w₀) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    nlinarith

/-- The points of an orbit on `S` before a point of `W` are finitely many. -/
theorem finite_orbit_Jminus (hS : IsEntireAcausalGraph S) (hC : (Causal.minkowski 2).IsCauchySurfaceOn W S) (hπ : IsQuotProj Γ pr) {q' : 𝐗} (hq'W : q' ∈ W)
    (x₀ : 𝐗) : {y ∈ (Causal.minkowski 2).Jminus ⊤ {q'} ∩ S | ∃ δ ∈ Γ, δ • x₀ = y}.Finite := by
  -- the compact part of `S` before `q'`
  set K : Set 𝐗 := (Causal.minkowski 2).Jminus ⊤ {q'} ∩ S with hK
  have hKc : IsCompact K ∧ K ⊆ W := by
    obtain ⟨f, hf, rfl⟩ := Causal.Flat.isEntireAcausalGraph_iff.1 hS
    obtain ⟨h1, h2⟩ := Causal.Flat.isCompact_Jminus_inter_timeSub hf hC hq'W
    have hsub : K ⊆ (Causal.minkowski 2).Jminus ⊤ {q'} ∩ {q | 0 ≤ Causal.Flat.timeSub f q} := fun x hx =>
      ⟨hx.1, (Causal.Flat.mem_graph_iff_timeSub.1 hx.2).ge⟩
    refine ⟨?_, hsub.trans h2⟩
    have hK2 : K = ((Causal.minkowski 2).Jminus ⊤ {q'} ∩ {q | 0 ≤ Causal.Flat.timeSub f q}) ∩ {q | Causal.Flat.timeSub f q = 0} := by
      ext x
      exact ⟨fun hx => ⟨hsub hx, Causal.Flat.mem_graph_iff_timeSub.1 hx.2⟩, fun hx => ⟨hx.1.1, Causal.Flat.mem_graph_iff_timeSub.2 hx.2⟩⟩
    rw [hK2]
    exact h1.inter_right (isClosed_eq (Causal.Flat.continuous_timeSub hf.lipschitzWith) continuous_const)
  set F : Set 𝐗 := {y ∈ K | ∃ δ ∈ Γ, δ • x₀ = y} with hF
  have hFfin : F.Finite := by
    rcases F.eq_empty_or_nonempty with h0 | ⟨y₀, hy₀K, δ₀, hδ₀, hy₀⟩
    · rw [h0]; exact finite_empty
    set b' := pr ⟨y₀, hKc.2 hy₀K⟩
    have hd : DiscreteTopology (pr ⁻¹' {b'}) := (hπ.covering b').1
    have hKW : IsCompact (Subtype.val ⁻¹' K : Set W) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hKc.2)]; exact hKc.1
    have hfin : (Subtype.val ⁻¹' K ∩ pr ⁻¹' {b'} : Set W).Finite := by
      refine (hKW.inter_right (isClosed_singleton.preimage hπ.covering.continuous)).finite ?_
      exact (isDiscrete_iff_discreteTopology.2 hd).mono inter_subset_right
    refine (hfin.image Subtype.val).subset ?_
    rintro y ⟨hyK, δ, hδ, hy⟩
    refine ⟨⟨y, hKc.2 hyK⟩, ⟨hyK, (hπ.fibre _ _).2 ⟨δ₀ * δ⁻¹, Γ.mul_mem hδ₀ (Γ.inv_mem hδ), ?_⟩⟩, rfl⟩
    show (δ₀ * δ⁻¹) • y = y₀
    rw [mul_smul, ← hy, inv_smul_smul, hy₀]
  exact hFfin

/-- **Closed at the top**: for `a > 0`, a point `b` of the quotient has a neighbourhood that contains no point of the tube with `r ≥ a` and `τ − r/2`
large. The proof: `π(z) → b`, `z = z(τ)`; a point `x₀` of the cusp part with `r < a` is before `z`, so the `γx₀` for which `γz` is near a lift of `b` are in a compact set
`J⁻(q') ∩ S`; they are finitely many. -/
theorem IsCusp.exists_nhds (h : IsCusp Γ S p u κ r₀ c) (hS : IsEntireAcausalGraph S) (hC : (Causal.minkowski 2).IsCauchySurfaceOn W S)
    (hSΓ : ∀ γ ∈ Γ, γ • S ⊆ S) (hπ : IsQuotProj Γ pr) (hg : g • (0 : 𝐗) = p) (hgu : linOf g u₀ = u)
    (hc : c = g * btzHol 0 (2 * π) * g⁻¹ ∨ c = g * btzHol 0 (-(2 * π)) * g⁻¹) {a : ℝ} (ha : 0 < a) (b : B) :
    ∃ U ∈ 𝓝 b, ∃ t : ℝ, ∀ z : W, a ≤ hgt p u z → 2 * t * hgt p u z ≤ -𝐐 ((z : 𝐗) - p) → pr z ∉ U := by
  obtain ⟨q, rfl⟩ := hπ.surjective b
  -- a point of `W` after `q`
  obtain ⟨q', hq'W, hqq'⟩ : ∃ q' ∈ W, (Causal.minkowski 2).lt ⊤ (q : 𝐗) q' := by
    have hcont : Continuous fun s : ℝ => (q : 𝐗) + s • ((1, 0) : 𝐗) := by fun_prop
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), (q : 𝐗) + s • ((1, 0) : 𝐗) ∈ W :=
      hcont.continuousAt.eventually (W.isOpen.mem_nhds (by simp))
    obtain ⟨s, hs, hs0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have hs0' : 0 < s := hs0
    refine ⟨_, hs, Causal.Flat.lt_top_iff_minkQ.2 ?_⟩
    rw [add_sub_cancel_left]
    exact ⟨by simpa using hs0', by
      rw [Causal.Flat.minkQ_smul, show 𝐐 ((1, 0) : 𝐗) = -1 by simp [Causal.Flat.minkQ]]; have := pow_pos hs0' 2; linarith⟩
  -- the point `x₀` of the cusp part
  set r₁ := min a (r₀ / 2) / 2 with hr₁
  have hr₀ := h.r₀_pos
  have hr₁0 : 0 < r₁ := by rw [hr₁]; have := lt_min ha (half_pos hr₀); linarith
  have hr₁a : 2 * r₁ ≤ a := by rw [hr₁]; linarith [min_le_left a (r₀ / 2)]
  have hr₁r : r₁ < r₀ := by rw [hr₁]; linarith [min_le_right a (r₀ / 2)]
  set w₀ : E0 := (r₁ / 2 + κ ^ 2 / (2 * r₁), (r₁ : ℂ)) with hw₀
  have hw₀r : E0.rad w₀ = r₁ := by rw [E0.rad, hw₀, Complex.norm_real, Real.norm_of_nonneg hr₁0.le]
  have hx₀ : ∀ θ, dv g w₀ θ ∈ cuspPart p u κ r₀ := fun θ => (dv_mem_cuspPart_iff hg hgu _ _).2 (by rw [hw₀r]; exact ⟨hr₁0, hr₁r, rfl⟩)
  -- the finitely many `δx₀` before `q'`
  set F : Set 𝐗 := {y ∈ (Causal.minkowski 2).Jminus ⊤ {q'} ∩ S | ∃ δ ∈ Γ, δ • dv g w₀ 0 = y} with hF
  have hFfin : F.Finite := finite_orbit_Jminus hS hC hπ hq'W _
  choose! δ hδ hδx using fun y (hy : y ∈ F) => hy.2
  obtain ⟨M, hM⟩ := (hFfin.image fun y => -𝐐 ((δ y)⁻¹ • (q : 𝐗) - p)).bddAbove
  have hcontQ : ∀ y : 𝐗, Continuous fun w : W => -𝐐 ((δ y)⁻¹ • (w : 𝐗) - p) := fun y =>
    (Causal.Flat.continuous_minkQ.comp (((continuous_const_smul _).comp continuous_subtype_val).sub continuous_const)).neg
  have hO : ∀ᶠ w : W in 𝓝 q, (Causal.minkowski 2).le ⊤ (w : 𝐗) q' ∧ ∀ y ∈ F, -𝐐 ((δ y)⁻¹ • (w : 𝐗) - p) < M + 1 := by
    refine Filter.Eventually.and ?_ ((eventually_all_finite hFfin).2 fun y hy =>
      (hcontQ y).continuousAt.eventually (gt_mem_nhds (lt_of_le_of_lt (hM ⟨y, hy, rfl⟩) (lt_add_one M))))
    have h1 : IsOpen {w : 𝐗 | Causal.Flat.IsFutureTimelike (q' - w)} :=
      Causal.Flat.isOpen_setOf_isFutureTimelike.preimage (continuous_const.sub continuous_id)
    filter_upwards [(continuous_subtype_val.continuousAt (x := q)).eventually (h1.mem_nhds (Causal.Flat.lt_top_iff_minkQ.1 hqq'))] with w hw
    exact Causal.Flat.le_top_iff_minkQ.2 (Causal.Flat.IsFutureTimelike.isFutureCausal hw)
  refine ⟨pr '' {w : W | (Causal.minkowski 2).le ⊤ (w : 𝐗) q' ∧ ∀ y ∈ F, -𝐐 ((δ y)⁻¹ • (w : 𝐗) - p) < M + 1}, hπ.covering.isOpenMap.image_mem_nhds hO, max (max ((M + 1) / (2 * a)) (κ ^ 2 / (2 * r₁) + r₁ * π ^ 2)) 0, ?_⟩
  set t := max (max ((M + 1) / (2 * a)) (κ ^ 2 / (2 * r₁) + r₁ * π ^ 2)) 0 with ht
  rintro z hza hzt ⟨w, ⟨hwq, hwF⟩, hwz⟩
  have ht0 : 0 ≤ t := le_max_right _ _
  have ht1 : M + 1 ≤ 2 * t * a := by
    have : (M + 1) / (2 * a) ≤ t := (le_max_left _ _).trans (le_max_left _ _)
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have ht2 : κ ^ 2 / (2 * r₁) + r₁ * π ^ 2 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨γ, hγ, hγz⟩ := (hπ.fibre z w).1 hwz.symm
  have hr0 : 0 < hgt p u z := ha.trans_le hza
  obtain ⟨wz, θ, -, hwr, hwd⟩ := exists_dv_eq hg hgu hr0
  have hf : 𝐐 ((z : 𝐗) - p) = -(2 * E0.rad wz * E0.fcoord wz) := by
    rw [← hwd, ← hg, dv, isom_minkQ_sub, minkQ_btzPaperDev]; rfl
  have hf2 : t ≤ E0.fcoord wz := by
    rw [hf, ← hwr] at hzt
    rw [← hwr] at hr0
    exact le_of_mul_le_mul_left (by linarith : 2 * E0.rad wz * t ≤ 2 * E0.rad wz * E0.fcoord wz) (by linarith)
  obtain ⟨k, hle⟩ : ∃ k : ℤ, (Causal.minkowski 2).le ⊤ (c ^ k • dv g w₀ 0) z := by
    rw [← hwd]
    refine exists_zpow_smul_le h.null h.fst_pos hg hgu hc (by rw [hw₀r]; exact hr₁0) (by rw [hw₀r, hwr]; linarith) θ ?_
    rw [hw₀r, show E0.fcoord w₀ = κ ^ 2 / (2 * r₁) by rw [E0.fcoord, hw₀r, hw₀]; ring]; linarith
  -- `γ c^k x₀` is one of the finitely many
  have hy : (γ * c ^ k) • dv g w₀ 0 ∈ F := by
    have hmem : γ * c ^ k ∈ Γ := Γ.mul_mem hγ (Γ.zpow_mem h.mem k)
    refine ⟨⟨⟨q', rfl, ?_⟩, hSΓ _ hmem (smul_mem_smul_set (h.subset (hx₀ 0)))⟩, _, hmem, rfl⟩
    rw [mul_smul]
    refine (Causal.minkowski 2).le_trans ((Causal.Flat.isom_le_top_iff γ).2 hle) ?_
    rw [hγz]; exact hwq
  set y := (γ * c ^ k) • dv g w₀ 0 with hyd
  -- the element `(δ y)⁻¹ γ` fixes `p`
  have hε : ((δ y)⁻¹ * (γ * c ^ k)) • p = p := by
    have hmem : (δ y)⁻¹ * (γ * c ^ k) ∈ Γ := Γ.mul_mem (Γ.inv_mem (hδ y hy)) (Γ.mul_mem hγ (Γ.zpow_mem h.mem k))
    have hx : ((δ y)⁻¹ * (γ * c ^ k)) • dv g w₀ 0 = dv g w₀ 0 := by rw [mul_smul, ← hyd, inv_smul_eq_iff, hδx y hy]
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (h.stab _ hmem ⟨_, ⟨_, hx₀ 0, hx⟩, hx₀ 0⟩)
    rw [← hm]; exact h.zpow_smul_p m
  have hε' : (δ y)⁻¹ • γ • p = p := by
    rw [mul_smul, mul_smul, h.zpow_smul_p] at hε; exact hε
  have h5 : 𝐐 ((δ y)⁻¹ • (w : 𝐗) - p) = 𝐐 ((z : 𝐗) - p) := by
    conv_lhs => rw [← hγz, ← hε']
    rw [isom_minkQ_sub, isom_minkQ_sub]
  have h6 := hwF y hy
  rw [h5] at h6
  have h7 : 2 * t * a ≤ 2 * t * hgt p u z := mul_le_mul_of_nonneg_left hza (by linarith)
  linarith

/-- **The regular part of the tube of `𝔼₀` embedded in `B`**, at a cusp: `g` is the frame, `R` the radius, `κ²/2R` the vertex. -/
structure IsTubeEmbedding (S : Set 𝐗) (pr : W → B) (g : 𝐆) (κ R : ℝ) (j : regTube (κ ^ 2 / (2 * R)) R → flatMfd B) : Prop where
  /-- it is an open embedding … -/
  isOpenEmbedding : IsOpenEmbedding j
  /-- … and an a.e. `𝕄`-morphism. -/
  isAEMorphism : IsAEMorphism 𝐆 𝐗 j
  /-- It is `(τ, r, θ) ↦ π(g 𝒟₀(τ, r, θ))`, for every determination `θ` of the angle. -/
  apply : ∀ x θ, E0.Polar (cd x) θ → ∃ h : g • btzPaperDev ((cd x).1, E0.rad (cd x), θ) ∈ W, j x = pr ⟨_, h⟩
  /-- Its image is that of the tube of `𝕄`. -/
  range_eq : range j = pr '' (Subtype.val ⁻¹' cuspTube (g • 0) (linOf g u₀) κ R)
  /-- **In the tube the surface `Γ∖S` is `τ = r/2 + κ²/2r`.** -/
  mem_surface_iff : ∀ x, j x ∈ pr '' (Subtype.val ⁻¹' S) ↔ (cd x).1 = E0.rad (cd x) / 2 + κ ^ 2 / (2 * E0.rad (cd x))
  /-- **Closed at the top**: a point of `B` has a neighbourhood that the points with `r ≥ a > 0` and `τ` large do not enter. -/
  closed_top : ∀ a > 0, ∀ b : B, ∃ U ∈ 𝓝 b, ∃ t : ℝ, ∀ x, a ≤ E0.rad (cd x) → t ≤ (cd x).1 → j x ∉ (U : Set B)

/-- **The tube of a cusp embeds in the quotient, as the regular part of a neighbourhood of a BTZ half-line** (l.1221–1245). `S` an entire acausal
surface, `Γ`-invariant, a Cauchy surface of `W`; `B = Γ∖W`; `T ⊆ W` the tube of a cusp `(p, u, κ, r₀, c)`. Then for one `λ > 0` and one frame `g`,
`g(0) = p`, `g(∂_τ) = λu`, in which `c` is the holonomy of `𝔼₀` or its inverse, the regular part of the open tube `{r < λr₀, τ − r/2 > κ²/2λr₀}` of `𝔼₀` is
embedded in `B`, with image `π(T)`. -/
theorem exists_tubeEmbedding (hS : IsEntireAcausalGraph S) (hC : (Causal.minkowski 2).IsCauchySurfaceOn W S) (hSΓ : ∀ γ ∈ Γ, γ • S ⊆ S)
    (hπ : IsQuotProj Γ pr) (h : IsCusp Γ S p u κ r₀ c) (hT : cuspTube p u κ r₀ ⊆ W) :
    ∃ l : ℝ, 0 < l ∧ ∃ g : 𝐆, g • (0 : 𝐗) = p ∧ linOf g u₀ = l • u ∧ (c = g * btzHol 0 (2 * π) * g⁻¹ ∨ c = g * btzHol 0 (-(2 * π)) * g⁻¹) ∧
      ∃ j : regTube (κ ^ 2 / (2 * (l * r₀))) (l * r₀) → flatMfd B, IsTubeEmbedding S pr g κ (l * r₀) j ∧ range j = pr '' (Subtype.val ⁻¹' cuspTube p u κ r₀) := by
  obtain ⟨l, hl, g, hg, hgu, hc⟩ := exists_normal_frame h.null h.fst_pos h.smul_p h.lin_u h.ne_one
  have h' := h.smul hl
  have hT' : cuspTube p (l • u) κ (l * r₀) ⊆ W := by rw [cuspTube_smul hl]; exact hT
  have hinv : (g * btzHol 0 (2 * π) * g⁻¹)⁻¹ = g * btzHol 0 (-(2 * π)) * g⁻¹ := by
    have := btzHol_zpow (2 * π) (-1)
    rw [zpow_neg_one] at this
    rw [mul_inv_rev, mul_inv_rev, inv_inv, this, ← mul_assoc]; congr 3; push_cast; ring
  have hz : Subgroup.zpowers c = Subgroup.zpowers (g * btzHol 0 (2 * π) * g⁻¹) := by
    rcases hc with hc | hc
    · rw [hc]
    · rw [hc, ← hinv, Subgroup.zpowers_inv]
  have hcΓ : g * btzHol 0 (2 * π) * g⁻¹ ∈ Γ := by
    rcases hc with hc | hc
    · rw [← hc]; exact h.mem
    · rw [← inv_inv (g * btzHol 0 (2 * π) * g⁻¹), hinv, ← hc]; exact Γ.inv_mem h.mem
  obtain ⟨j, h1, h2, h3⟩ := exists_embedding hπ hg hgu hT' hcΓ fun γ hγ hn => by
    rw [← hz]
    by_contra h0
    exact (h'.disjoint_smul_tube hS.acausal hγ (hSΓ γ hγ) h0).inter_eq.not_gt (by simpa [nonempty_iff_ne_empty, bot_lt_iff_ne_bot] using hn)
  have hr : range j = pr '' (Subtype.val ⁻¹' cuspTube p (l • u) κ (l * r₀)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨h4, h5⟩ := h3 x _ (E0.polar_arg (cd x))
      exact ⟨_, (dv_mem_cuspTube_iff hg hgu _ _).2 ⟨rad_cd_pos x, rad_cd_lt x, lt_fcoord_cd x⟩, h5.symm⟩
    · rintro ⟨⟨z, hzW⟩, hz, rfl⟩
      have hz' : z ∈ cuspTube p (l • u) κ (l * r₀) := hz
      obtain ⟨w, θ, hθ, -, rfl⟩ := exists_dv_eq hg hgu hz'.1
      obtain ⟨h4, h5, h6⟩ := (dv_mem_cuspTube_iff hg hgu _ _).1 hz'
      obtain ⟨x, rfl⟩ := exists_cd_eq h4 h5 h6
      obtain ⟨_, h7⟩ := h3 x θ hθ
      exact ⟨x, h7⟩
  refine ⟨l, hl, g, hg, hgu, hc, j, ⟨h1, h2, h3, by rw [hg, hgu]; exact hr, fun x => ?_, fun a ha b => ?_⟩, by rw [hr, cuspTube_smul hl]⟩
  · obtain ⟨h4, h5⟩ := h3 x _ (E0.polar_arg (cd x))
    have hxT := (dv_mem_cuspTube_iff (κ := κ) hg hgu (cd x) (Complex.arg (cd x).2)).2 ⟨rad_cd_pos x, rad_cd_lt x, lt_fcoord_cd x⟩
    have key : dv g (cd x) (Complex.arg (cd x).2) ∈ S ↔ (cd x).1 = E0.rad (cd x) / 2 + κ ^ 2 / (2 * E0.rad (cd x)) := by
      refine ⟨fun hs => ((dv_mem_cuspPart_iff hg hgu _ _).1 (mem_cuspPart_of_hgt_lt hS.acausal h'.null h'.fst_pos h'.κ_pos h'.r₀_pos h'.subset hs hxT.2.1)).2.2,
        fun hs => h'.subset ((dv_mem_cuspPart_iff hg hgu _ _).2 ⟨rad_cd_pos x, rad_cd_lt x, hs⟩)⟩
    rw [← key, h5]
    refine ⟨?_, fun hs => ⟨_, hs, rfl⟩⟩
    rintro ⟨z, hz, hzx⟩
    obtain ⟨γ, hγ, hγz⟩ := (hπ.fibre _ _).1 hzx
    have hγz' : γ • (z : 𝐗) = dv g (cd x) (Complex.arg (cd x).2) := hγz
    rw [← hγz']
    exact hSΓ γ hγ (smul_mem_smul_set hz)
  · obtain ⟨U, hU, t, h4⟩ := h'.exists_nhds hS hC hSΓ hπ hg hgu hc ha b
    refine ⟨U, hU, max t 0 + l * r₀, fun x hxa hxt hxU => ?_⟩
    obtain ⟨h5, h6⟩ := h3 x _ (E0.polar_arg (cd x))
    have h7 : hgt p (l • u) (dv g (cd x) (Complex.arg (cd x).2)) = E0.rad (cd x) := by rw [← hg, ← hgu, dv, hgt_smul, hgt_btzPaperDev]
    refine h4 ⟨_, h5⟩ (by rw [h7]; exact hxa) ?_ (h6 ▸ hxU)
    have h8 : 𝐐 (dv g (cd x) (Complex.arg (cd x).2) - p) = -(2 * E0.rad (cd x) * E0.fcoord (cd x)) := by
      rw [← hg, dv, isom_minkQ_sub, minkQ_btzPaperDev]; rfl
    rw [h7, h8]
    have h9 : t ≤ E0.fcoord (cd x) := by
      have := rad_cd_lt x; have := rad_cd_pos x; have := le_max_left t 0
      rw [E0.fcoord]; linarith
    nlinarith [rad_cd_pos x]

/-- **The same for `B = Γ∖D(S)`**, `D(S)` the domain of dependence of `S`, under the hypotheses of `GX.DomainQuotient`: nothing is asked of the tube. -/
theorem exists_tubeEmbedding_domOpens {pr : domOpens S → B} (hS : Causal.Flat.CCAction Γ S) (hπ : IsQuotProj Γ pr) (h : IsCusp Γ S p u κ r₀ c) :
    ∃ l : ℝ, 0 < l ∧ ∃ g : 𝐆, g • (0 : 𝐗) = p ∧ linOf g u₀ = l • u ∧ (c = g * btzHol 0 (2 * π) * g⁻¹ ∨ c = g * btzHol 0 (-(2 * π)) * g⁻¹) ∧
      ∃ j : regTube (κ ^ 2 / (2 * (l * r₀))) (l * r₀) → flatMfd B, IsTubeEmbedding S pr g κ (l * r₀) j ∧ range j = pr '' (Subtype.val ⁻¹' cuspTube p u κ r₀) :=
  exists_tubeEmbedding hS.cc.entire (DomainQuotient.isCauchySurfaceOn_domOpens hS.cc.entire) (fun γ hγ => (hS.inv γ hγ).subset) hπ h
    (tube_subset_dependenceDomain hS.cc.entire h.null h.fst_pos h.κ_pos h.subset)

/-- **The tubes of two cusps are disjoint in the quotient** when no `γ ∈ Γ` takes a point of the first cusp part in the second one. -/
theorem disjoint_image_tube (hS : (Causal.minkowski 2).IsAcausal S) (hSΓ : ∀ γ ∈ Γ, γ • S ⊆ S) (hπ : IsQuotProj Γ pr) {p' u' : 𝐗} {κ' r₀' : ℝ} {c' : 𝐆}
    (h : IsCusp Γ S p u κ r₀ c) (h' : IsCusp Γ S p' u' κ' r₀' c') (hd : ∀ γ ∈ Γ, Disjoint (γ • cuspPart p u κ r₀) (cuspPart p' u' κ' r₀')) :
    Disjoint (pr '' (Subtype.val ⁻¹' cuspTube p u κ r₀)) (pr '' (Subtype.val ⁻¹' cuspTube p' u' κ' r₀')) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  obtain ⟨γ, hγ, e⟩ := (hπ.fibre x y).1 hxy.symm
  obtain ⟨h1, h2⟩ := null_linOf γ h.null h.fst_pos
  have hd' := hd γ hγ
  rw [smul_cuspPart] at hd'
  have h3 := disjoint_cuspTube hS h1 h2 (by rw [← smul_cuspPart]; exact (smul_set_mono h.subset).trans (hSΓ γ hγ)) h'.null h'.fst_pos h'.κ_pos h'.subset hd'
  rw [← smul_cuspTube] at h3
  exact Set.disjoint_left.1 h3 (smul_mem_smul_set hx) (e ▸ hy)

/-- `sing₀` on the two sides, both empty: the hypothesis of `GX.EGeZeroGluing.exists_glued`. -/
theorem singType_flatMfd_eq_image (j : regTube v R → flatMfd B) : singType (flatMfd B) 0 = j '' singType (regTube v R) 0 := by
  rw [singType_flatMfd, singType_regTube, image_empty]

/-- **The embedding is what the gluing asks**: for `B` globally hyperbolic, the open tube of `𝔼₀` and `B` are glued along `j` into one
`𝔼_{≥0}`-manifold `N`, a BTZ-extension of `B`. That `N` is globally hyperbolic is not here: `GX.CuspFill.exists_fill`. -/
theorem IsTubeEmbedding.exists_glued {R : ℝ} {j : regTube (κ ^ 2 / (2 * R)) R → flatMfd B} (h : IsTubeEmbedding S pr g κ R j) (hB : Causal.Flat.GH B) :
    ∃ (N : EGeZeroMfd.{u}) (i₁ : tubeMfd (κ ^ 2 / (2 * R)) R → N) (i₂ : flatMfd B → N), IsOpenEmbedding i₁ ∧ IsAEMorphism 𝐆 𝐗 i₁ ∧
      EGeZeroExtensions.IsBTZEmbedding i₂ ∧ ∀ x, i₁ x.1 = i₂ (j x) := by
  obtain ⟨N, e, ⟨h1, h2⟩, h3⟩ := EGeZeroGluing.exists_glued isBTZEmbedding_regTube h.isOpenEmbedding.isEmbedding h.isAEMorphism
    (isSpacetime_flatMfd B) (show (flatC B).GloballyHyperbolic from hB) (singType_flatMfd_eq_image j)
  exact ⟨N, _, _, h1, h2, h3, fun x => congrArg e (Causal.Gluing.ι₁_j₁ x)⟩

end Main

/-! ## 9. An instance: the cusp at infinity of the level 4 subgroup of `SL₂(ℤ)` -/

section Instance

open Causal.Flat (graph hyperboloid gamma4 upperIsom sl2Lin CCAction)

/-- The hyperboloid. -/
local notation "ℋ" => (graph (hyperboloid 2) : Set (Causal.Minkowski 2))

/-- `X ↦ M X Mᵀ` in null coordinates. -/
theorem sl2Lin_nullToMink (a b c d : ℝ) (y : ℝ × ℝ × ℝ) : sl2Lin (n := 0) a b c d (nullToMink y) =
    nullToMink (a ^ 2 * y.1 + 2 * a * b * y.2.2 + b ^ 2 * y.2.1, c ^ 2 * y.1 + 2 * c * d * y.2.2 + d ^ 2 * y.2.1,
      a * c * y.1 + (a * d + b * c) * y.2.2 + b * d * y.2.1) := by
  rw [Causal.Flat.sl2Lin_apply]
  have h0 : Causal.Flat.abelCoordT (n := 0) (nullToMink y) = (y.1 + y.2.1) / 2 := by rw [Causal.Flat.abelCoordT_eq]; rfl
  have h1 : Causal.Flat.abelCoord0 (n := 0) (nullToMink y) = (y.1 - y.2.1) / 2 := by
    simp [Causal.Flat.minkB, Causal.Flat.spaceUnit, nullToMink_apply, PiLp.inner_apply]
  have h2 : Causal.Flat.abelCoord1 (n := 0) (nullToMink y) = y.2.2 := by
    simp [Causal.Flat.minkB, Causal.Flat.spaceUnit, nullToMink_apply, PiLp.inner_apply]
  rw [h0, h1, h2]
  simp only [Causal.Flat.sl2T, Causal.Flat.sl2X0, Causal.Flat.sl2X1, nullToMink_apply, Causal.Flat.timeUnit, Causal.Flat.spaceUnit]
  refine Prod.ext ?_ ?_
  · simp; ring
  · ext i; fin_cases i
    · simp; ring
    · simp; ring

/-- `(1 σ; 0 1)` is the null rotation of angle `σ` of the frame of `𝔼₀`. -/
theorem upperIsom_eq (σ : ℝ) : upperIsom (n := 0) σ = btzHol 0 σ := isom_eq_of_eqOn' fun x => by
  obtain ⟨y, rfl⟩ := nullToMink.surjective x
  rw [Causal.Flat.upperIsom_smul, sl2Lin_nullToMink, btzHol_smul]
  congr 1
  simp only [parab_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- **A cusp of a group that is not cyclic**: `S = ℋ`, `Γ` the image in `SO₀(1, 2)` of the subgroup of level 4 of `SL₂(ℤ)`, `p = 0`, `u = u₀`, `κ = 1`,
`r₀ = 4`, `c` the image of `(1 4; 0 1)`. For `γ = (∗ ∗; c d)`, `c ≠ 0`, one has `r(x) r(γx) ≥ c² ≥ 16` on `ℋ`. -/
theorem isCusp_level_four : IsCusp (gamma4 0) ℋ 0 u₀ 1 4 (upperIsom (n := 0) 4) where
  null := minkQ_u₀
  fst_pos := u₀_fst_pos
  κ_pos := one_pos
  r₀_pos := by norm_num
  subset := fun x hx => by
    obtain ⟨h, h1, h2, -, rfl⟩ := (mem_cuspPart_iff minkQ_u₀ u₀_fst_pos one_pos).1 hx
    rw [Causal.Flat.graph_hyperboloid, zero_add, one_smul]; exact ⟨h2, h1⟩
  mem := Causal.Flat.upperIsom_mem
  smul_p := Causal.Flat.gamma4_smul_zero Causal.Flat.upperIsom_mem
  lin_u := by
    have h0 : upperIsom (n := 0) 4 • (0 : 𝐗) = 0 := Causal.Flat.gamma4_smul_zero Causal.Flat.upperIsom_mem
    have h1 := smul_sub_smul (upperIsom (n := 0) 4) u₀ 0
    rw [h0, sub_zero, sub_zero] at h1
    rw [← h1, upperIsom_eq, u₀, btzHol_smul]; simp [parab_apply]
  ne_one := Causal.Flat.upperIsom_ne_one
  stab := by
    rintro γ ⟨a, b, c, d, hdet, hγ⟩ ⟨_, ⟨x, hx, rfl⟩, hx'⟩
    have hx' : γ • x ∈ cuspPart 0 u₀ 1 4 := hx'
    obtain ⟨⟨A, B, C⟩, rfl⟩ := nullToMink.surjective x
    have hh : ∀ y : ℝ × ℝ × ℝ, hgt 0 u₀ (nullToMink y) = y.2.1 := fun y => by rw [hgt, sub_zero, u₀, minkB_nullToMink]; simp only; ring
    rw [hγ, Causal.Flat.cong4Lin, sl2Lin_nullToMink] at hx'
    obtain ⟨h1, h2, h3⟩ := hx
    obtain ⟨h4, h5, -⟩ := hx'
    rw [hh] at h1 h2 h4 h5
    rw [sub_zero, minkQ_nullToMink, nullQ] at h3
    simp only at h1 h2 h3 h4 h5
    have hc : c = 0 := by
      by_contra hc
      have h6 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by exact_mod_cast Int.one_le_abs hc |>.trans (by rw [← sq_abs]; nlinarith [Int.one_le_abs hc])
      set B' := (4 * (c : ℝ)) ^ 2 * A + 2 * (4 * (c : ℝ)) * (1 + 4 * (d : ℝ)) * C + (1 + 4 * (d : ℝ)) ^ 2 * B with hB'
      have h7 : B * B' = 16 * (c : ℝ) ^ 2 + (4 * c * C + (1 + 4 * d) * B) ^ 2 := by
        rw [hB']; linear_combination (-(16 * (c : ℝ) ^ 2)) * h3
      have h8 : B * B' < 4 * 4 := mul_lt_mul'' h2 h5 h1.le h4.le
      nlinarith [sq_nonneg (4 * c * C + (1 + 4 * d) * B)]
    subst hc
    have hdet' : (1 + 4 * a) * (1 + 4 * d) = 1 := by unfold Causal.Flat.IsCong4 at hdet; linarith
    have ha : a = 0 ∧ d = 0 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet' with h | h
      · have : a = 0 := by omega
        subst this; exact ⟨rfl, by omega⟩
      · omega
    obtain ⟨rfl, rfl⟩ := ha
    refine Subgroup.mem_zpowers_iff.2 ⟨b, ?_⟩
    rw [upperIsom_eq, btzHol_zpow, ← upperIsom_eq]
    refine isom_eq_of_eqOn' fun x => ?_
    rw [hγ, Causal.Flat.upperIsom_smul, Causal.Flat.cong4Lin]
    congr 2 <;> push_cast <;> ring

/-- **All the hypotheses at once**: a quotient `B` of `D(ℋ) = I⁺(0)` by the level 4 group, with the regular part of a tube of `𝔼₀` embedded at its cusp. -/
theorem exists_instance : CCAction (gamma4 0) ℋ ∧ ∃ (B : Causal.Flat.FlatSpacetime.{0} 2) (pr : domOpens ℋ → B), IsQuotProj (gamma4 0) pr ∧ Causal.Flat.GH B ∧
    ∃ (g : 𝐆) (R : ℝ) (j : regTube (1 ^ 2 / (2 * R)) R → flatMfd B), 0 < R ∧ IsTubeEmbedding ℋ pr g 1 R j := by
  have h : CCAction (gamma4 0) ℋ := Causal.Flat.ccAction_gamma4
  obtain ⟨B, hB⟩ := DomainQuotient.exists_quotient_dependenceDomain h
  obtain ⟨pr, hπ⟩ := DomainQuotient.exists_isQuotProj hB
  obtain ⟨l, hl, g, -, -, -, j, hj, -⟩ := exists_tubeEmbedding_domOpens h hπ isCusp_level_four
  exact ⟨h, B, pr, hπ, DomainQuotient.globallyHyperbolic h hπ, g, _, j, by positivity, hj⟩

end Instance

end Manifolds

end CuspTube

end GX
