import GX.BBS.PosposReturnMap

/-!
# The pospos return map destroys every closed orbit exactly when `λz₀ > tanh(ζ/4)`

Research target `T-bbs-pospos-threshold` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`
N57 § 2), a piece of (d) of T-bbs-pospos-surgery: the exact threshold of the return map behind
the last sentence of `bbsrem:pospos` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2169–2171), in pure
`SL(2,ℝ)` acting on `ℝP¹`. `GX.BBS.PosposReturnMap` proved destruction above `coth(ζ/4)` and
survival below `tanh(ζ/4)`; this file closes the elliptic range and both parabolic values: the
threshold is `tanh(ζ/4)`, sharp. No label is marked: `bbsrem:pospos` (marked in `GX.BBS.HSModelGamma`) claims the
surgered surface, which this file does not build. 0 `sorry`, standard axioms only.

> But if the surgery is performed in the negative way, with a sufficiently big parabolic
> element, the closed leaves of $\cF_{2}$ in $T$ are destroyed, and every leaf of the new
> foliation $\cF_{2}$ in the new singular surface joins the two boundary components of the de
> Sitter region, which is therefore causal. (l.2169–2171)

## Main declarations

Data as `GX.BBS.PosposReturnMap`: `ζ > 0`, `z₀ > 0`, `λ ∈ ℝ`, `GX.Pospos.R ζ z₀ λ = P_λ S`,
`GX.Pospos.E ζ z₀ = pt '' [z₀, e^ζ z₀]`.

* **The lift argument** (`GX.exists_pow_smul_mem_arc`), for any `g ∈ SL(2,ℝ)` and any arc
  `proj '' [a, b]` (`a < b`) of `ℝP¹`: if `g` sends the end `proj a` to the end `proj b` and fixes
  no point outside the arc, then every point outside the arc enters it under a positive power of
  `g` and under a positive power of `g⁻¹`. Its real-line core: `GX.exists_iterate_mem_Icc_add_one_of_lift`
  and `GX.exists_iterate_mem_Icc_of_lift` (a monotone bounded orbit converges to a fixed point).
* **(1) The end map** (`GX.Pospos.R_smul_pt_exp_mul`): `R_λ • pt (e^ζ z₀) = pt z₀`, every `λ`.
  `E` on `ℝP̃¹` is `proj '' [ptLift (e^ζ z₀), ptLift z₀]` (`GX.Pospos.E_eq_proj_image`,
  `ptLift z = 1/2 − arctan z / π`, `GX.Pospos.proj_ptLift`; the order is reversed).
* **(2) Fixed points** (`GX.Pospos.exists_fixed_notMem_E_iff`):
  `(∃ w ∉ E, R_λ • w = w) ↔ λz₀ ≤ tanh(ζ/4)`; `GX.Pospos.R_smul_ne_of_notMem_E` (above),
  `GX.Pospos.exists_fixed_notMem_E` (at and below: the double root at equality),
  `GX.Pospos.discrim_quad_neg` (the discriminant is negative strictly between the thresholds).
* **(3) Destruction, sharp** (`GX.Pospos.destruction_sharp`): for `λz₀ > tanh(ζ/4)`, every
  `w ∉ E` has `n ≥ 1` with `R_λ^n • w ∈ E` and `m ≥ 1` with `(R_λ⁻¹)^m • w ∈ E`.
* **(4) Survival** (`GX.Pospos.survival_orbit`): for `λz₀ ≤ tanh(ζ/4)`, a fixed `w ∉ E` with
  `R_λ^n • w ∉ E` and `(R_λ⁻¹)^n • w ∉ E` for every `n`. Together:
  `GX.Pospos.destruction_iff` (entry both ways for every `w ∉ E` ↔ `λz₀ > tanh(ζ/4)`).
* **Instances** `ζ = z₀ = 1`: `GX.Pospos.posposThreshold_one_instance` (`λ = 1`, elliptic:
  `R • ∞ = pt 2 ∈ E`, `R⁻¹ • ∞ = pt 0 ∉ E`, `R⁻² • ∞ = pt (e/2) ∈ E`) and
  `GX.Pospos.posposThreshold_survival_instance` (`λ = −1` and `λ = 0`).

## Hypothesis checklist

| N57 § 2 / roadmap | here |
|---|---|
| `ζ > 0`, `z₀ > 0` | ✓ carried; (1) holds for every `ζ, z₀, λ` (⚠ weakened) |
| `λz₀ > tanh(ζ/4)` (destruction) | ✓ carried, and shown necessary (`destruction_iff`) |
| lift `[α, β]` with `β − α < 1` | the lift argument assumes only `α < β` (⚠ weakened); `β − α < 1` holds here (`ptLift_sub_lt_one`) |
| « `R^{−m}` » | read `(R_λ⁻¹)^m`, as `destruction` |

## SCOPE (disclosed)

* **(a) Not here.** The surgered surface, its foliation `𝓕₂` and the reading of the return map on
  it (T-bbs-pospos-leaf-return), and the causality of the surgered region (N57 § 6).
* **(b) The sign.** Every statement is in `λ`, both signs covered (for `λ ≤ 0` survival always
  holds). `λ` here is the opposite of that of the surgery `GX.PosposGlue.parab`
  (`GX.BBS.HSPosposLeafReturn`, SCOPE (b)), for which the printed « negative way » (l.2169) is `λ < 0`
  (DEC-388 (h)): here it is `λ > 0`.
* **(c) Nothing printed is asserted or refuted**: « sufficiently big » is read, in this frame, as
  `λz₀ > tanh(ζ/4)`, and proved sharp.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.PosposReturnMap` only (no `Causal.*`, DEC-33).
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups

namespace GX

/-! ## 1. Orbits of a degree-one lift beside an interval -/

/-- **Forward orbits beside an interval.** `h` increasing, continuous, commuting with
`t ↦ t + 1`, with `h a = b` (`a < b`) and no fixed point in `(b, a + 1)`: every orbit from
`(b, a + 1)` reaches `[a + 1, b + 1]` (otherwise it increases, stays below `a + 1`, and its limit
is a fixed point). -/
theorem exists_iterate_mem_Icc_add_one_of_lift {h : ℝ → ℝ} (hc : Continuous h)
    (hm : StrictMono h) (h1 : ∀ t, h (t + 1) = h t + 1) {a b : ℝ} (hab : a < b)
    (hend : h a = b) (hfix : ∀ x ∈ Ioo b (a + 1), h x ≠ x) {x : ℝ} (hx : x ∈ Ioo b (a + 1)) :
    ∃ n : ℕ, 1 ≤ n ∧ h^[n] x ∈ Icc (a + 1) (b + 1) := by
  -- `h > id` on `[b, a + 1]`
  have hg : Continuous fun t => h t - t := hc.sub continuous_id
  have hb : b < h b := by have := hm hab; rwa [hend] at this
  have ha1 : a + 1 < h (a + 1) := by rw [h1, hend]; linarith
  have hpos : ∀ y ∈ Icc b (a + 1), y < h y := by
    intro y hy
    by_contra hle
    push Not at hle
    have hyb : b < y := lt_of_le_of_ne hy.1 (by rintro rfl; linarith)
    have hya : y < a + 1 := lt_of_le_of_ne hy.2 (by rintro rfl; linarith)
    have hlt : h y < y := lt_of_le_of_ne hle (hfix y ⟨hyb, hya⟩)
    obtain ⟨c, hc', hc0⟩ := intermediate_value_Ioo' hyb.le hg.continuousOn
      (show (0 : ℝ) ∈ Ioo (h y - y) (h b - b) from ⟨by linarith, by linarith⟩)
    exact hfix c ⟨hc'.1, hc'.2.trans hya⟩ (by simp only at hc0; linarith)
  by_contra hne
  push Not at hne
  have stay : ∀ n : ℕ, h^[n] x ∈ Ioo b (a + 1) := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h2 := hpos _ (Ioo_subset_Icc_self ih)
      have h3 : h (h^[n] x) < b + 1 := by rw [← hend, ← h1]; exact hm ih.2
      refine ⟨ih.1.trans h2, ?_⟩
      by_contra h4
      push Not at h4
      have := hne (n + 1) (by omega)
      rw [Function.iterate_succ_apply'] at this
      exact this ⟨h4, h3.le⟩
  have hmono : Monotone fun n : ℕ => h^[n] x := by
    refine monotone_nat_of_le_succ fun n => ?_
    simp only [Function.iterate_succ_apply']
    exact (hpos _ (Ioo_subset_Icc_self (stay n))).le
  have hbdd : BddAbove (range fun n : ℕ => h^[n] x) :=
    ⟨a + 1, by rintro _ ⟨n, rfl⟩; exact (stay n).2.le⟩
  have ht := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ n : ℕ, h^[n] x
  have hL : h L = L := by
    have e1 : Tendsto (fun n : ℕ => h (h^[n] x)) atTop (𝓝 (h L)) :=
      (hc.tendsto L).comp ht
    have e2 : Tendsto (fun n : ℕ => h (h^[n] x)) atTop (𝓝 L) := by
      have := ht.comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, Function.iterate_succ_apply']
    exact tendsto_nhds_unique e1 e2
  have hxL : x ≤ L := le_ciSup hbdd 0
  have hLa : L ≤ a + 1 := ciSup_le fun n => (stay n).2.le
  have := hpos L ⟨hx.1.le.trans hxL, hLa⟩
  linarith

/-- **Backward orbits beside an interval.** `k` as above with `k b = a`: every orbit from
`(b, a + 1)` reaches `[a, b]`. -/
theorem exists_iterate_mem_Icc_of_lift {k : ℝ → ℝ} (hc : Continuous k)
    (hm : StrictMono k) (h1 : ∀ t, k (t + 1) = k t + 1) {a b : ℝ} (hab : a < b)
    (hend : k b = a) (hfix : ∀ x ∈ Ioo b (a + 1), k x ≠ x) {x : ℝ} (hx : x ∈ Ioo b (a + 1)) :
    ∃ n : ℕ, 1 ≤ n ∧ k^[n] x ∈ Icc a b := by
  -- `k < id` on `[b, a + 1]`
  have hg : Continuous fun t => k t - t := hc.sub continuous_id
  have hb : k b < b := by rw [hend]; exact hab
  have ha1 : k (a + 1) < a + 1 := by
    have := hm hab; rw [hend] at this; rw [h1]; linarith
  have hneg : ∀ y ∈ Icc b (a + 1), k y < y := by
    intro y hy
    by_contra hle
    push Not at hle
    have hyb : b < y := lt_of_le_of_ne hy.1 (by rintro rfl; linarith)
    have hya : y < a + 1 := lt_of_le_of_ne hy.2 (by rintro rfl; linarith)
    have hlt : y < k y := lt_of_le_of_ne hle (hfix y ⟨hyb, hya⟩).symm
    obtain ⟨c, hc', hc0⟩ := intermediate_value_Ioo hyb.le hg.continuousOn
      (show (0 : ℝ) ∈ Ioo (k b - b) (k y - y) from ⟨by linarith, by linarith⟩)
    exact hfix c ⟨hc'.1, hc'.2.trans hya⟩ (by simp only at hc0; linarith)
  by_contra hne
  push Not at hne
  have stay : ∀ n : ℕ, k^[n] x ∈ Ioo b (a + 1) := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h2 := hneg _ (Ioo_subset_Icc_self ih)
      have h3 : a < k (k^[n] x) := by rw [← hend]; exact hm ih.1
      refine ⟨?_, h2.trans ih.2⟩
      by_contra h4
      push Not at h4
      have := hne (n + 1) (by omega)
      rw [Function.iterate_succ_apply'] at this
      exact this ⟨h3.le, h4⟩
  have hmono : Antitone fun n : ℕ => k^[n] x := by
    refine antitone_nat_of_succ_le fun n => ?_
    simp only [Function.iterate_succ_apply']
    exact (hneg _ (Ioo_subset_Icc_self (stay n))).le
  have hbdd : BddBelow (range fun n : ℕ => k^[n] x) :=
    ⟨b, by rintro _ ⟨n, rfl⟩; exact (stay n).1.le⟩
  have ht := tendsto_atTop_ciInf hmono hbdd
  set L := ⨅ n : ℕ, k^[n] x
  have hL : k L = L := by
    have e1 : Tendsto (fun n : ℕ => k (k^[n] x)) atTop (𝓝 (k L)) :=
      (hc.tendsto L).comp ht
    have e2 : Tendsto (fun n : ℕ => k (k^[n] x)) atTop (𝓝 L) := by
      have := ht.comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, Function.iterate_succ_apply']
    exact tendsto_nhds_unique e1 e2
  have hxL : L ≤ x := ciInf_le hbdd 0
  have hLb : b ≤ L := le_ciInf fun n => (stay n).1.le
  have := hneg L ⟨hLb, hxL.trans hx.2.le⟩
  linarith

/-- A point of `(b, a + 1)` does not project into `proj '' [a, b]`. -/
theorem RP1.proj_notMem_image_Icc {a b y : ℝ} (hy : y ∈ Ioo b (a + 1)) :
    RP1.proj y ∉ RP1.proj '' Icc a b := by
  rintro ⟨s, hs, he⟩
  obtain ⟨n, hn⟩ := RP1.proj_eq_proj_iff.1 he.symm
  have h0 : (0 : ℝ) < n := by linarith [hs.2, hy.1]
  have h1 : (n : ℝ) < 1 := by linarith [hs.1, hy.2]
  have h0' : (0 : ℤ) < n := by exact_mod_cast h0
  have h1' : n < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- A point outside `proj '' [a, b]` is the projection of a point of `(b, a + 1)`. -/
theorem RP1.exists_mem_Ioo_proj_eq {a b : ℝ} (hab : a ≤ b) {w : RP1}
    (hw : w ∉ RP1.proj '' Icc a b) :
    ∃ y ∈ Ioo b (a + 1), RP1.proj y = w := by
  obtain ⟨t, rfl⟩ := RP1.proj_surjective w
  have hy : RP1.proj (t + ((-⌊t - b⌋ : ℤ) : ℝ)) = RP1.proj t := RP1.proj_add_int _ _
  set y := t + ((-⌊t - b⌋ : ℤ) : ℝ) with hydef
  have hfr : y = b + Int.fract (t - b) := by
    rw [hydef, Int.fract]; push_cast; ring
  have hlo : b ≤ y := by rw [hfr]; linarith [Int.fract_nonneg (t - b)]
  have hhi : y < b + 1 := by rw [hfr]; linarith [Int.fract_lt_one (t - b)]
  refine ⟨y, ⟨lt_of_le_of_ne hlo ?_, ?_⟩, hy⟩
  · rintro he
    exact hw ⟨b, ⟨hab, le_rfl⟩, by rw [he, hy]⟩
  · by_contra h
    push Not at h
    refine hw ⟨y - 1, ⟨by linarith, by linarith⟩, ?_⟩
    rw [← hy, ← RP1.proj_add_one (y - 1), sub_add_cancel]

/-- The iterates of a lift lift the powers. -/
theorem IsSLLift.proj_iterate {g : SL(2, ℝ)} {f : ℝ → ℝ} (hf : IsSLLift g f) (n : ℕ) (t : ℝ) :
    RP1.proj (f^[n] t) = (g ^ n) • RP1.proj t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', hf.proj_apply, ih, pow_succ', mul_smul]

/-- **The lift argument (N57 § 2).** `g ∈ SL(2,ℝ)` sending the end `proj a` of the arc
`proj '' [a, b]` to its other end `proj b`, with no fixed point outside the arc: every point
outside the arc enters it under a positive power of `g` and of `g⁻¹`. -/
theorem exists_pow_smul_mem_arc {g : SL(2, ℝ)} {a b : ℝ} (hab : a < b)
    (hend : g • RP1.proj a = RP1.proj b)
    (hfix : ∀ w ∉ RP1.proj '' Icc a b, g • w ≠ w) :
    ∀ w ∉ RP1.proj '' Icc a b,
      (∃ n : ℕ, 1 ≤ n ∧ (g ^ n) • w ∈ RP1.proj '' Icc a b) ∧
        ∃ m : ℕ, 1 ≤ m ∧ (g⁻¹ ^ m) • w ∈ RP1.proj '' Icc a b := by
  intro w hw
  obtain ⟨x, hx, rfl⟩ := RP1.exists_mem_Ioo_proj_eq hab.le hw
  -- the lift `h` of `g` with `h a = b`
  obtain ⟨f, hf⟩ := exists_isSLLift g
  obtain ⟨n, hn⟩ := RP1.proj_eq_proj_iff.1 ((hf.proj_apply a).trans hend)
  have hh := hf.add_int (-n)
  have hha : f a + ((-n : ℤ) : ℝ) = b := by rw [hn]; push_cast; ring
  -- the lift `k` of `g⁻¹` with `k b = a`
  have hend' : g⁻¹ • RP1.proj b = RP1.proj a := by rw [← hend, inv_smul_smul]
  obtain ⟨f', hf'⟩ := exists_isSLLift g⁻¹
  obtain ⟨n', hn'⟩ := RP1.proj_eq_proj_iff.1 ((hf'.proj_apply b).trans hend')
  have hk := hf'.add_int (-n')
  have hkb : f' b + ((-n' : ℤ) : ℝ) = a := by rw [hn']; push_cast; ring
  have hfixR : ∀ y ∈ Ioo b (a + 1), g • RP1.proj y ≠ RP1.proj y := fun y hy =>
    hfix _ (RP1.proj_notMem_image_Icc hy)
  constructor
  · obtain ⟨m, hm1, hm⟩ := exists_iterate_mem_Icc_add_one_of_lift hh.continuous hh.strictMono
      hh.add_one hab hha (fun y hy he => hfixR y hy (by rw [← hh.proj_apply, he])) hx
    refine ⟨m, hm1, (fun t => f t + ((-n : ℤ) : ℝ))^[m] x - 1,
      ⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_⟩
    rw [← hh.proj_iterate, ← RP1.proj_add_one, sub_add_cancel]
  · have hfixK : ∀ y ∈ Ioo b (a + 1), f' y + ((-n' : ℤ) : ℝ) ≠ y := by
      intro y hy he
      have h1 : g⁻¹ • RP1.proj y = RP1.proj y := by rw [← hk.proj_apply, he]
      apply hfixR y hy
      conv_lhs => rw [← h1]
      rw [smul_inv_smul]
    obtain ⟨m, hm1, hm⟩ := exists_iterate_mem_Icc_of_lift hk.continuous hk.strictMono
      hk.add_one hab hkb hfixK hx
    exact ⟨m, hm1, _, hm, hk.proj_iterate m x⟩

namespace Pospos

/-- The lift to `ℝP̃¹` of the affine point `pt z`: `1/2 − arctan z / π ∈ (0, 1)`. -/
def ptLift (z : ℝ) : ℝ := 1 / 2 - Real.arctan z / Real.pi

/-- `ptLift z` lies over `pt z`. -/
theorem proj_ptLift (z : ℝ) : RP1.proj (ptLift z) = pt z := by
  rw [RP1.proj_eq_mk, pt, Circle.coe_exp,
    mk_eq_mk_iff_cross (Complex.exp_ne_zero _) (pt_vec_ne_zero z)]
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.add_re,
    Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im, Complex.ofReal_im, Complex.I_im,
    zero_add, mul_one]
  have e : Real.pi * ptLift z = Real.pi / 2 - Real.arctan z := by
    rw [ptLift]; field_simp
  rw [e, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hc := Real.cos_arctan_pos z
  have ht := Real.tan_arctan z
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hc.ne'] at ht
  linarith

theorem continuous_ptLift : Continuous ptLift := by
  unfold ptLift; fun_prop

theorem ptLift_strictAnti : StrictAnti ptLift := fun x y hxy => by
  have := Real.arctan_strictMono hxy
  rw [ptLift, ptLift]
  have := Real.pi_pos
  have : Real.arctan x / Real.pi < Real.arctan y / Real.pi := div_lt_div_of_pos_right ‹_› ‹_›
  linarith

theorem ptLift_sub_lt_one (x y : ℝ) : ptLift x - ptLift y < 1 := by
  rw [ptLift, ptLift]
  have h1 := Real.arctan_lt_pi_div_two y
  have h2 := Real.neg_pi_div_two_lt_arctan x
  have hp := Real.pi_pos
  have : (Real.arctan y - Real.arctan x) / Real.pi < 1 := by
    rw [div_lt_one hp]; linarith
  have e : 1 / 2 - Real.arctan x / Real.pi - (1 / 2 - Real.arctan y / Real.pi) =
      (Real.arctan y - Real.arctan x) / Real.pi := by ring
  linarith

/-- `E` read on `ℝP̃¹`: the image of `[ptLift (e^ζ z₀), ptLift z₀]` (the order is reversed). -/
theorem E_eq_proj_image {ζ z₀ : ℝ} (hζ : 0 ≤ ζ) (hz₀ : 0 ≤ z₀) :
    E ζ z₀ = RP1.proj '' Icc (ptLift (Real.exp ζ * z₀)) (ptLift z₀) := by
  have hle : z₀ ≤ Real.exp ζ * z₀ :=
    le_mul_of_one_le_left hz₀ (Real.one_le_exp hζ)
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨ptLift z, ⟨ptLift_strictAnti.antitone hz.2, ptLift_strictAnti.antitone hz.1⟩,
      proj_ptLift z⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc' hle continuous_ptLift.continuousOn hs
    exact ⟨z, hz, (proj_ptLift z).symm⟩

/-- **The end map.** `S` sends `e^ζ z₀` to `z₀` and `P_λ` fixes `z₀`: `R_λ` maps the end
`e^ζ z₀` of `E` to its other end `z₀`, for every `λ`. -/
theorem R_smul_pt_exp_mul (ζ z₀ l : ℝ) : R ζ z₀ l • pt (Real.exp ζ * z₀) = pt z₀ := by
  rw [pt, pt, RP1.sl_smul_mk _ (pt_vec_ne_zero _),
    mk_eq_mk_iff_cross (slLin_ne_zero _ (pt_vec_ne_zero _)) (pt_vec_ne_zero _), slLin_R]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
    Complex.ofReal_im, Complex.I_im, zero_add, mul_one]
  have hAB := exp_half_mul ζ
  have hB := exp_eq_sq ζ
  rw [hB]
  linear_combination (-(l * z₀ ^ 2) - z₀ * (1 - l * z₀) + (1 + l * z₀) * z₀ * Real.exp (ζ / 2)
    - l * z₀ * z₀ * Real.exp (ζ / 2) + z₀) * hAB

/-- `tanh(ζ/4) > 0` for `ζ > 0`. -/
theorem tanh_quarter_pos {ζ : ℝ} (hζ : 0 < ζ) : 0 < Real.tanh (ζ / 4) := by
  rw [tanh_quarter]
  have := exp_neg_half_lt_one hζ
  have := Real.exp_pos (-(ζ / 2))
  exact div_pos (by linarith) (by linarith)

/-- The discriminant of `f` is negative strictly between `tanh(ζ/4)` and `coth(ζ/4)`. -/
theorem discrim_quad_neg {ζ z₀ l : ℝ} (hζ : 0 < ζ) (hl : Real.tanh (ζ / 4) < l * z₀)
    (hl' : l * z₀ < (Real.tanh (ζ / 4))⁻¹) :
    discrim (l * Real.exp (-ζ)) ((1 - Real.exp (-ζ)) - l * z₀ * (1 + Real.exp (-ζ)))
      (l * z₀ ^ 2) < 0 := by
  rw [discrim_quad_eq_mul]
  have hA : 0 < Real.exp (-(ζ / 2)) := Real.exp_pos _
  have hA1 := exp_neg_half_lt_one hζ
  rw [tanh_quarter, div_lt_iff₀ (by linarith)] at hl
  rw [coth_quarter, lt_div_iff₀ (by linarith)] at hl'
  refine mul_neg_of_pos_of_neg (by nlinarith) (mul_neg_of_pos_of_neg (by linarith) (by linarith))

/-- **No fixed point outside `E` above `tanh(ζ/4)`**: for `λz₀ > tanh(ζ/4)`, `R_λ` fixes no point
of `ℝP¹ ∖ E` (`∞` is not fixed as `λ > 0`; between the thresholds `f` has no real root; at and
above `coth(ζ/4)` its roots lie in `(z₀, e^ζ z₀)`). -/
theorem R_smul_ne_of_notMem_E {ζ z₀ l : ℝ} (hζ : 0 < ζ) (hz₀ : 0 < z₀)
    (hl : Real.tanh (ζ / 4) < l * z₀) {w : RP1} (hw : w ∉ E ζ z₀) : R ζ z₀ l • w ≠ w := by
  have ht0 := tanh_quarter_pos hζ
  have hl0 : 0 < l := by
    by_contra h
    push Not at h
    nlinarith
  rcases eq_inf_or_pt w with rfl | ⟨z, rfl⟩
  · rw [Ne, R_smul_inf_eq_iff]; exact hl0.ne'
  rw [Ne, R_smul_pt_eq_iff]
  intro hq
  have hz : z ∉ Icc z₀ (Real.exp ζ * z₀) := fun h => hw (pt_mem_E_iff.2 h)
  have ha0 : 0 < Real.exp (-ζ) := Real.exp_pos _
  have ha1 : Real.exp (-ζ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have haZ : Real.exp (-ζ) * (Real.exp ζ * z₀) = z₀ := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rw [mem_Icc, not_and_or, not_le, not_le] at hz
  rcases hz with hz | hz
  · rcases le_or_gt z 0 with hz0 | hz0
    · by_cases hc : l * z₀ < (Real.tanh (ζ / 4))⁻¹
      · have hd := discrim_eq_sq_of_quadratic_eq_zero (a := l * Real.exp (-ζ))
          (b := (1 - Real.exp (-ζ)) - l * z₀ * (1 + Real.exp (-ζ))) (c := l * z₀ ^ 2) (x := z)
          (by rw [quad] at hq; linear_combination hq)
        have := discrim_quad_neg hζ hl hc
        nlinarith [sq_nonneg (2 * (l * Real.exp (-ζ)) * z +
          ((1 - Real.exp (-ζ)) - l * z₀ * (1 + Real.exp (-ζ))))]
      · push Not at hc
        have hA : 0 < Real.exp (-(ζ / 2)) := Real.exp_pos _
        have hA1 := exp_neg_half_lt_one hζ
        rw [coth_quarter, div_le_iff₀ (by linarith)] at hc
        have hμ : 1 < l * z₀ := by nlinarith
        have hb : (1 - Real.exp (-ζ)) - l * z₀ * (1 + Real.exp (-ζ)) < 0 := by nlinarith
        rw [quad] at hq
        nlinarith [mul_nonneg (mul_nonneg hl0.le ha0.le) (sq_nonneg z),
          mul_nonneg_of_nonpos_of_nonpos hb.le hz0, mul_pos hl0 (pow_pos hz₀ 2)]
    · rw [quad_eq] at hq
      have h1 : 0 < (1 - Real.exp (-ζ)) * z := mul_pos (by linarith) hz0
      have h2 : Real.exp (-ζ) * z < z := by nlinarith
      have h3 : 0 < l * (z - z₀) * (Real.exp (-ζ) * z - z₀) :=
        mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hl0 (by linarith)) (by linarith)
      linarith
  · rw [quad_eq] at hq
    have hZ : 0 < Real.exp ζ * z₀ := mul_pos (Real.exp_pos _) hz₀
    have h1 : 0 < (1 - Real.exp (-ζ)) * z := mul_pos (by linarith) (by linarith)
    have h2 : z₀ < Real.exp (-ζ) * z := by
      rw [← haZ]; exact mul_lt_mul_of_pos_left hz ha0
    have h3 : 0 < l * (z - z₀) * (Real.exp (-ζ) * z - z₀) :=
      mul_pos (mul_pos hl0 (by linarith)) (by linarith)
    linarith

/-- For `λz₀ ≤ tanh(ζ/4)`, `R_λ` fixes a point outside `E`: below, by `survival`; at
`λz₀ = tanh(ζ/4)`, the double root of `f`, outside `E` by `quad_pos`. -/
theorem exists_fixed_notMem_E {ζ z₀ l : ℝ} (hζ : 0 < ζ) (hz₀ : 0 < z₀)
    (hl : l * z₀ ≤ Real.tanh (ζ / 4)) : ∃ w ∉ E ζ z₀, R ζ z₀ l • w = w := by
  rcases lt_or_eq_of_le hl with hl | hl
  · obtain ⟨-, w₁, w₂, -, hfix, h1, -⟩ := survival hζ hz₀ hl
    exact ⟨w₁, h1, (hfix w₁).2 (Or.inl rfl)⟩
  have ht0 := tanh_quarter_pos hζ
  have hl0 : 0 < l := by
    by_contra h
    push Not at h
    nlinarith
  have hA : 0 < Real.exp (-(ζ / 2)) := Real.exp_pos _
  have hA1 := exp_neg_half_lt_one hζ
  have hcoth : l * z₀ < (Real.tanh (ζ / 4))⁻¹ := by
    rw [hl, coth_quarter, tanh_quarter, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hX : (1 + Real.exp (-(ζ / 2))) * (l * z₀) - (1 - Real.exp (-(ζ / 2))) = 0 := by
    rw [hl, tanh_quarter]; field_simp; ring
  have hD : discrim (l * Real.exp (-ζ)) ((1 - Real.exp (-ζ)) - l * z₀ * (1 + Real.exp (-ζ)))
      (l * z₀ ^ 2) = 0 := by
    rw [discrim_quad_eq_mul, hX]; ring
  have ha : l * Real.exp (-ζ) ≠ 0 := (mul_pos hl0 (Real.exp_pos _)).ne'
  set z := -((1 - Real.exp (-ζ)) - l * z₀ * (1 + Real.exp (-ζ))) / (2 * (l * Real.exp (-ζ)))
  have hq : quad ζ z₀ l z = 0 := by
    have := (quadratic_eq_zero_iff_of_discrim_eq_zero ha hD z).2 rfl
    rw [quad]; linear_combination this
  have hfix : R ζ z₀ l • pt z = pt z := (R_smul_pt_eq_iff _ _ _ _).2 hq
  exact ⟨pt z, fun hE => smul_ne_of_mem_E hζ hz₀ hcoth hE hfix, hfix⟩

/-- **(2) The fixed points outside `E`.** `R_λ` fixes a point of `ℝP¹ ∖ E` iff
`λz₀ ≤ tanh(ζ/4)`. -/
theorem exists_fixed_notMem_E_iff {ζ z₀ l : ℝ} (hζ : 0 < ζ) (hz₀ : 0 < z₀) :
    (∃ w ∉ E ζ z₀, R ζ z₀ l • w = w) ↔ l * z₀ ≤ Real.tanh (ζ / 4) := by
  refine ⟨fun ⟨w, hw, hfix⟩ => ?_, exists_fixed_notMem_E hζ hz₀⟩
  by_contra h
  push Not at h
  exact R_smul_ne_of_notMem_E hζ hz₀ h hw hfix

/-- **(3) Destruction, sharp.** For `λz₀ > tanh(ζ/4)`, every point outside `E` enters `E` under
a positive power of `R_λ` and under a positive power of `R_λ⁻¹`: the lift argument
(`GX.exists_pow_smul_mem_arc`) on the lift `[ptLift (e^ζ z₀), ptLift z₀]` of `E`, with the end
map `R_smul_pt_exp_mul` and no fixed point outside `E` (`R_smul_ne_of_notMem_E`). -/
theorem destruction_sharp {ζ z₀ l : ℝ} (hζ : 0 < ζ) (hz₀ : 0 < z₀)
    (hl : Real.tanh (ζ / 4) < l * z₀) :
    ∀ w ∉ E ζ z₀, (∃ n : ℕ, 1 ≤ n ∧ (R ζ z₀ l ^ n) • w ∈ E ζ z₀) ∧
      ∃ m : ℕ, 1 ≤ m ∧ ((R ζ z₀ l)⁻¹ ^ m) • w ∈ E ζ z₀ := by
  have hE := E_eq_proj_image hζ.le hz₀.le
  have hlt : ptLift (Real.exp ζ * z₀) < ptLift z₀ :=
    ptLift_strictAnti (lt_mul_of_one_lt_left hz₀ (Real.one_lt_exp_iff.2 hζ))
  rw [hE]
  refine exists_pow_smul_mem_arc hlt ?_ ?_
  · rw [proj_ptLift, proj_ptLift, R_smul_pt_exp_mul]
  · intro w hw
    rw [← hE] at hw
    exact R_smul_ne_of_notMem_E hζ hz₀ hl hw

/-- A fixed point is fixed by every power. -/
theorem pow_smul_eq_of_smul_eq {g : SL(2, ℝ)} {w : RP1} (h : g • w = w) (n : ℕ) :
    (g ^ n) • w = w := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, h, ih]

/-- **(4) Survival of a closed orbit.** For `λz₀ ≤ tanh(ζ/4)`, a fixed point `w ∉ E` of `R_λ`:
no power of `R_λ` or of `R_λ⁻¹` takes it into `E`. -/
theorem survival_orbit {ζ z₀ l : ℝ} (hζ : 0 < ζ) (hz₀ : 0 < z₀)
    (hl : l * z₀ ≤ Real.tanh (ζ / 4)) :
    ∃ w ∉ E ζ z₀, R ζ z₀ l • w = w ∧
      ∀ n : ℕ, (R ζ z₀ l ^ n) • w ∉ E ζ z₀ ∧ ((R ζ z₀ l)⁻¹ ^ n) • w ∉ E ζ z₀ := by
  obtain ⟨w, hw, hfix⟩ := exists_fixed_notMem_E hζ hz₀ hl
  have hinv : (R ζ z₀ l)⁻¹ • w = w := by rw [inv_smul_eq_iff, hfix]
  exact ⟨w, hw, hfix, fun n => by
    rw [pow_smul_eq_of_smul_eq hfix, pow_smul_eq_of_smul_eq hinv]; exact ⟨hw, hw⟩⟩

/-- **The threshold is sharp**: every point outside `E` enters `E` both ways iff
`λz₀ > tanh(ζ/4)`. -/
theorem destruction_iff {ζ z₀ l : ℝ} (hζ : 0 < ζ) (hz₀ : 0 < z₀) :
    (∀ w ∉ E ζ z₀, (∃ n : ℕ, 1 ≤ n ∧ (R ζ z₀ l ^ n) • w ∈ E ζ z₀) ∧
      ∃ m : ℕ, 1 ≤ m ∧ ((R ζ z₀ l)⁻¹ ^ m) • w ∈ E ζ z₀) ↔ Real.tanh (ζ / 4) < l * z₀ := by
  refine ⟨fun h => ?_, destruction_sharp hζ hz₀⟩
  by_contra hl
  push Not at hl
  obtain ⟨w, hw, -, hn⟩ := survival_orbit hζ hz₀ hl
  obtain ⟨n, -, hnE⟩ := (h w hw).1
  exact (hn n).1 hnE

/-! ## The instances `ζ = z₀ = 1`: `λ = 1` (elliptic, destruction) and `λ = −1`, `λ = 0`
(survival) -/

theorem tanh_quarter_one_lt_one : Real.tanh (1 / 4) < 1 * 1 := by
  rw [tanh_quarter, mul_one, div_lt_one (by positivity)]
  have := Real.exp_pos (-(1 / 2 : ℝ))
  linarith

theorem one_lt_coth_quarter_one : 1 * 1 < (Real.tanh (1 / 4))⁻¹ := by
  rw [coth_quarter, mul_one]
  have hA1 := exp_neg_half_lt_one (ζ := 1) one_pos
  have := Real.exp_pos (-(1 / 2 : ℝ))
  rw [one_lt_div (by linarith)]
  linarith

theorem R_one_smul_inf : R 1 1 1 • inf = pt 2 := by
  rw [inf, pt, RP1.sl_smul_mk _ one_ne_zero,
    mk_eq_mk_iff_cross (slLin_ne_zero _ one_ne_zero) (pt_vec_ne_zero _), slLin_R]
  simp only [Complex.one_re, Complex.one_im, Complex.add_re, Complex.ofReal_re, Complex.I_re,
    Complex.add_im, Complex.ofReal_im, Complex.I_im]
  ring

theorem R_one_smul_pt_zero : R 1 1 1 • pt 0 = inf := by
  rw [inf, pt, RP1.sl_smul_mk _ (pt_vec_ne_zero _),
    mk_eq_mk_iff_cross (slLin_ne_zero _ (pt_vec_ne_zero _)) one_ne_zero, slLin_R]
  simp only [Complex.one_re, Complex.one_im, Complex.add_re, Complex.ofReal_re, Complex.I_re,
    Complex.add_im, Complex.ofReal_im, Complex.I_im]
  ring

theorem R_one_smul_pt_exp_div_two : R 1 1 1 • pt (Real.exp 1 / 2) = pt 0 := by
  rw [pt, pt, RP1.sl_smul_mk _ (pt_vec_ne_zero _),
    mk_eq_mk_iff_cross (slLin_ne_zero _ (pt_vec_ne_zero _)) (pt_vec_ne_zero _), slLin_R]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.add_im, Complex.ofReal_im,
    Complex.I_im, Complex.ofReal_zero, Complex.zero_re, Complex.zero_im]
  have hAB := exp_half_mul 1
  have hB := exp_eq_sq 1
  rw [hB]
  linear_combination Real.exp (1 / 2) * hAB

/-- **The instance `ζ = z₀ = 1`, `λ = 1`** (`tanh(1/4) < 1 < coth(1/4)`, the elliptic range,
which `destruction` does not reach): `R_1` is elliptic (trace `2e^{−1/2}`); `R_1 • ∞ = pt 2 ∈ E`
(one step forward); `R_1⁻¹ • ∞ = pt 0 ∉ E` and `R_1⁻² • ∞ = pt (e/2) ∈ E` (two steps back); and
every point outside `E = [1, e]` enters `E` both ways. -/
theorem posposThreshold_one_instance :
    Real.tanh (1 / 4) < 1 * 1 ∧ 1 * 1 < (Real.tanh (1 / 4))⁻¹ ∧
    PSL2.IsElliptic (pslMk (R 1 1 1)) ∧
    R 1 1 1 • inf = pt 2 ∧ pt 2 ∈ E 1 1 ∧
    (R 1 1 1)⁻¹ • inf = pt 0 ∧ pt 0 ∉ E 1 1 ∧
    ((R 1 1 1)⁻¹ ^ 2) • inf = pt (Real.exp 1 / 2) ∧ pt (Real.exp 1 / 2) ∈ E 1 1 ∧
    ∀ w ∉ E 1 1, (∃ n : ℕ, 1 ≤ n ∧ (R 1 1 1 ^ n) • w ∈ E 1 1) ∧
      ∃ m : ℕ, 1 ≤ m ∧ ((R 1 1 1)⁻¹ ^ m) • w ∈ E 1 1 := by
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv0 : (R 1 1 1)⁻¹ • inf = pt 0 := by rw [inv_smul_eq_iff, R_one_smul_pt_zero]
  have hinv1 : (R 1 1 1)⁻¹ • pt 0 = pt (Real.exp 1 / 2) := by
    rw [inv_smul_eq_iff, R_one_smul_pt_exp_div_two]
  refine ⟨tanh_quarter_one_lt_one, one_lt_coth_quarter_one, ?_, R_one_smul_inf, ?_, hinv0, ?_,
    ?_, ?_, destruction_sharp one_pos one_pos tanh_quarter_one_lt_one⟩
  · rw [PSL2.IsElliptic, PSL2.trSq_mk, trace_R_eq]
    have hA1 := exp_neg_half_lt_one (ζ := 1) one_pos
    have := Real.exp_pos (-(1 / 2 : ℝ))
    nlinarith
  · rw [pt_mem_E_iff]; exact ⟨by norm_num, by linarith⟩
  · rw [pt_mem_E_iff]; intro h; linarith [h.1]
  · rw [pow_two, mul_smul, hinv0, hinv1]
  · rw [pt_mem_E_iff]; exact ⟨by linarith, by linarith⟩

/-- **The instances `ζ = z₀ = 1`, `λ = −1` and `λ = 0`** (`λz₀ ≤ tanh(1/4)`): a fixed point
outside `E` whose orbit never enters `E`. -/
theorem posposThreshold_survival_instance :
    (∃ w ∉ E 1 1, R 1 1 (-1) • w = w ∧
      ∀ n : ℕ, (R 1 1 (-1) ^ n) • w ∉ E 1 1 ∧ ((R 1 1 (-1))⁻¹ ^ n) • w ∉ E 1 1) ∧
    ∃ w ∉ E 1 1, R 1 1 0 • w = w ∧
      ∀ n : ℕ, (R 1 1 0 ^ n) • w ∉ E 1 1 ∧ ((R 1 1 0)⁻¹ ^ n) • w ∉ E 1 1 :=
  ⟨survival_orbit one_pos one_pos neg_one_lt_tanh_quarter_one.le,
    survival_orbit one_pos one_pos (by rw [zero_mul]; exact (tanh_quarter_pos one_pos).le)⟩

end Pospos

end GX
