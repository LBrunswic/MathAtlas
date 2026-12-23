import Lorentz.Kruskal.Radius
import Lorentz.Kruskal.Maps

/-!
# The plane of the maximal Schwarzschild spacetime

Programme target T-loc-schwarzschild-plane (`programme/roadmap.toml`; layer 3, model `schwarzschild`), part 3. Source: Sbierski, arXiv 1507.00601, § 4.1 (`InexSchwarzschild2.tex:670–752`).
**No label is marked**: § 4.1 has no ledger row.

> We now set `H := {(u,v) ∈ ℝ² | uv < r₊ e^{(d-2) W(0)/r₊}}` […] define `r : H → (0, ∞)` by `r(u,v) := F̃⁻¹(-uv)`. Finally, the Lorentzian metric on `\Mmax` is given by
> `\gmax = - 2r₊/((d-2) F̃′(r)) (du ⊗ dv + dv ⊗ du) + r² γ̊`. The time orientation is fixed by stipulating that `∂_u + ∂_v` is future pointing. (`:748–752`)

* `kruskalPlane d m c`: the open set `H`; connected. `kruskalR`: `r(u, v)`, smooth and positive; `kruskalR_eq_rPlus_iff`: `r = r₊` exactly on `{uv = 0}`, `r > r₊` where `uv < 0`, `r < r₊` where `uv > 0`.
* **`kruskalMetric`**: `-(2r₊/((d-2) F̃′(r))) (du ⊗ dv + dv ⊗ du)`, a smooth Lorentzian metric on all of `H`, the horizon `{uv = 0}` included. `kruskalCoef_mul`: where `uv ≠ 0` the coefficient is
  `-2 (r₊/(d-2))² D(r)/(uv)`, a quotient of two functions with a simple zero at the horizon. `kruskalCoef_three`: for `d = 3` it is `-(16m³/r) e^{-r/2m} (du ⊗ dv + dv ⊗ du)` on `{uv < 1}` (`:704`).
* **`kruskalTime`**: the orientation by `∂_u + ∂_v`. `kruskalTime_isFutureTimelike_iff`: `(a, b)` is future timelike iff `a > 0` and `b > 0`; causal, `≥`. So `u` and `v` increase strictly along `≪`
  (`kruskal_lt_of_lt`), and one of them along `≤` (`kruskal_le_of_le`).
* The regions `regionI`, …, `regionIV`, open.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried |
| `r^*` normalised by `c > r₊`, or by (RStar) for `d = 3` | ⚠ weakened: any `c ≥ 0`, an argument of the definitions |

## SCOPE (disclosed)

* « Analytic »: here C^∞.
* That the metric is Ricci-flat, or that the extension is maximal, is not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable (d : ℕ) (m : ℝ)

/-! ### The set `H` and the function `r` -/

/-- **`H = {uv < r₊ e^{(d-2) W(0)/r₊}}`** (`:748`); for `d = 3` and (RStar), `{uv < 1}` (`kruskalBound_three`). -/
def kruskalPlane (c : ℝ) : Opens (ℝ × ℝ) := ⟨{p | p.1 * p.2 < kruskalBound d m c}, isOpen_lt (by fun_prop) continuous_const⟩

/-- **`r(u, v) = F̃⁻¹(-uv)`** (`:748`). -/
def kruskalR (c : ℝ) (p : ℝ × ℝ) : ℝ := invTildeF d m c (-(p.1 * p.2))

/-- The coefficient `2r₊/((d-2) F̃′(r))` of `g_max` (`:750`). -/
def kruskalCoef (c r : ℝ) : ℝ := 2 * rPlus d m / (((d : ℝ) - 2) * deriv (tildeF d m c) r)

/-- `du ⊗ dv + dv ⊗ du`. -/
def nullForm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp] theorem nullForm_apply (v w : ℝ × ℝ) : nullForm v w = v.1 * w.2 + v.2 * w.1 := rfl

/-- `-(2r₊/((d-2) F̃′(r))) (du ⊗ dv + dv ⊗ du)`. -/
def kruskalForm (c : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := (-kruskalCoef d m c (kruskalR d m c p)) • nullForm

variable {d m} {c : ℝ}

theorem kruskalForm_apply (p v w : ℝ × ℝ) : kruskalForm d m c p v w = -kruskalCoef d m c (kruskalR d m c p) * (v.1 * w.2 + v.2 * w.1) := rfl

theorem mem_kruskalPlane {p : ℝ × ℝ} : p ∈ kruskalPlane d m c ↔ p.1 * p.2 < kruskalBound d m c := Iff.rfl

variable [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] {p : ℝ × ℝ}

omit hd in
/-- `H` is connected: a segment from the origin to a point of `H` is in `H`. -/
theorem isConnected_kruskalPlane : IsConnected (kruskalPlane d m c : Set (ℝ × ℝ)) := by
  have h0 := kruskalBound_pos (d := d) (m := m) (c := c)
  have h1 : (0 : ℝ × ℝ) ∈ (kruskalPlane d m c : Set (ℝ × ℝ)) := by change (0 : ℝ) * 0 < _; simpa using h0
  refine (StarConvex.isPathConnected (starConvex_zero_iff.2 fun p hp a ha0 ha1 ↦ ?_) h1).isConnected
  change a * p.1 * (a * p.2) < _
  have hp' : p.1 * p.2 < kruskalBound d m c := hp
  rcases le_or_gt (p.1 * p.2) 0 with h | h
  · nlinarith [mul_nonneg ha0 ha0]
  · nlinarith [mul_nonneg ha0 ha0, mul_le_one₀ ha1 ha0 ha1]

omit hd in
instance connectedSpace_kruskalPlane : ConnectedSpace (kruskalPlane d m c) := isConnected_iff_connectedSpace.1 isConnected_kruskalPlane

omit hd hm in
theorem neg_mul_mem (hp : p ∈ kruskalPlane d m c) : -kruskalBound d m c < -(p.1 * p.2) := neg_lt_neg hp

theorem kruskalR_pos (hc : 0 ≤ c) (hp : p ∈ kruskalPlane d m c) : 0 < kruskalR d m c p := invTildeF_pos hc (neg_mul_mem hp)

/-- `F̃(r) = -uv`. -/
theorem tildeF_kruskalR (hc : 0 ≤ c) (hp : p ∈ kruskalPlane d m c) : tildeF d m c (kruskalR d m c p) = -(p.1 * p.2) := tildeF_invTildeF hc (neg_mul_mem hp)

/-- **`r(u, v)` is smooth on `H`.** -/
theorem contDiffOn_kruskalR (hc : 0 ≤ c) : ContDiffOn ℝ ∞ (kruskalR d m c) (kruskalPlane d m c) :=
  (contDiffOn_invTildeF hc).comp (by fun_prop) fun _ hp ↦ neg_mul_mem hp

/-- `r > r₊` where `uv < 0`, `r < r₊` where `uv > 0` (`:752`). -/
theorem kruskalR_lt_iff (hc : 0 ≤ c) (hp : p ∈ kruskalPlane d m c) :
    (rPlus d m < kruskalR d m c p ↔ p.1 * p.2 < 0) ∧ (kruskalR d m c p < rPlus d m ↔ 0 < p.1 * p.2) := by
  have h := rPlus_lt_invTildeF_iff (d := d) (m := m) hc (neg_mul_mem hp)
  exact ⟨h.1.trans neg_pos, h.2.trans neg_lt_zero⟩

/-- **`r = r₊` exactly on the horizon `{u = 0} ∪ {v = 0}`** (`:752`). -/
theorem kruskalR_eq_rPlus_iff (hc : 0 ≤ c) (hp : p ∈ kruskalPlane d m c) : kruskalR d m c p = rPlus d m ↔ p.1 = 0 ∨ p.2 = 0 := by
  have h := kruskalR_lt_iff hc hp
  rw [← mul_eq_zero]
  constructor
  · intro h1
    rw [h1] at h
    exact le_antisymm (not_lt.1 fun h2 ↦ lt_irrefl _ (h.2.2 h2)) (not_lt.1 fun h2 ↦ lt_irrefl _ (h.1.2 h2))
  · intro h1
    rw [h1] at h
    exact le_antisymm (not_lt.1 fun h2 ↦ lt_irrefl _ (h.1.1 h2)) (not_lt.1 fun h2 ↦ lt_irrefl _ (h.2.1 h2))

/-! ### The metric -/

theorem kruskalCoef_pos {r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) : 0 < kruskalCoef d m c r :=
  div_pos (mul_pos two_pos rPlus_pos) (mul_pos sub_two_pos (deriv_tildeF_pos hc hr))

/-- **The coefficient at the two sides of the horizon**: `F̃′(r) = -uv / ((r₊/(d-2)) D(r))`, so where `uv ≠ 0` the coefficient of `-(du ⊗ dv + dv ⊗ du)` is `-2 (r₊/(d-2))² D(r)/(uv)`. Both `D(r)`
and `uv` vanish at the horizon; the coefficient is positive and smooth there. -/
theorem kruskalCoef_mul (hc : 0 ≤ c) (hp : p ∈ kruskalPlane d m c) : kruskalCoef d m c (kruskalR d m c p) * (p.1 * p.2) = -(2 * scale d m ^ 2 * D d m (kruskalR d m c p)) := by
  set r := kruskalR d m c p
  have hr : 0 < r := kruskalR_pos hc hp
  have h1 := tildeF_kruskalR hc hp
  have h2 : scale d m * D d m r * dTildeF d m c r = tildeF d m c r := by
    have h3 := (geomS_pos (d := d) (m := m) hr.le).ne'
    have h4 := (scale_pos (d := d) (m := m)).ne'
    have h5 := (pow_pos hr (d - 2)).ne'
    rw [dTildeF, tildeF, D_eq, one_sub_div h5, ← geomS_mul]
    field_simp
  have h3 := (dTildeF_pos (d := d) (m := m) (c := c) hr).ne'
  have h4 := (sub_two_pos (d := d)).ne'
  rw [kruskalCoef, deriv_tildeF hc hr.le, show p.1 * p.2 = -tildeF d m c r by rw [h1, neg_neg], ← h2]
  unfold scale
  field_simp

theorem contDiffOn_kruskalForm (hc : 0 ≤ c) : ContDiffOn ℝ ∞ (kruskalForm d m c) (kruskalPlane d m c) := by
  have h1 : ContDiffOn ℝ ∞ (fun p ↦ dTildeF d m c (kruskalR d m c p)) (kruskalPlane d m c) := (contDiffOn_dTildeF hc).comp (contDiffOn_kruskalR hc) fun _ hp ↦ kruskalR_pos hc hp
  have h2 : ContDiffOn ℝ ∞ (fun p ↦ kruskalCoef d m c (kruskalR d m c p)) (kruskalPlane d m c) := by
    refine ((contDiffOn_const (c := 2 * rPlus d m)).div (contDiffOn_const.mul h1) fun p hp ↦ (mul_pos (sub_two_pos (d := d)) (dTildeF_pos (d := d) (m := m) (kruskalR_pos hc hp))).ne').congr fun p hp ↦ ?_
    rw [kruskalCoef, deriv_tildeF hc (kruskalR_pos hc hp).le]
    rfl
  exact h2.neg.smul contDiffOn_const

theorem isLorentzForm_kruskalForm (hc : 0 ≤ c) (hp : p ∈ kruskalPlane d m c) : IsLorentzForm (kruskalForm d m c p) := by
  have hq := kruskalCoef_pos (d := d) (m := m) hc (kruskalR_pos hc hp)
  refine ⟨fun v w ↦ by rw [kruskalForm_apply, kruskalForm_apply]; ring, (1, 1), ?_, ?_⟩
  · rw [kruskalForm_apply]; norm_num; exact hq
  · rintro ⟨a, b⟩ h h0
    rw [kruskalForm_apply] at h
    have h1 : a = -b := by
      rcases mul_eq_zero.1 h with h2 | h2
      · exact absurd h2 (neg_ne_zero.2 hq.ne')
      · dsimp only at h2; linarith
    subst h1
    have hb : b ≠ 0 := by rintro rfl; exact h0 (by simp)
    rw [kruskalForm_apply]
    have := mul_pos hq (mul_self_pos.2 hb)
    dsimp only
    nlinarith

/-- **The metric of the plane `H`**: `-(2r₊/((d-2) F̃′(r))) (du ⊗ dv + dv ⊗ du)`. -/
def kruskalMetric (hc : 0 ≤ c) : Metric (ℝ × ℝ) (kruskalPlane d m c) :=
  Metric.ofFormOn (kruskalPlane d m c) (kruskalForm d m c) (fun _ hp ↦ isLorentzForm_kruskalForm hc hp) (contDiffOn_kruskalForm hc).continuousOn

theorem kruskalMetric_form (hc : 0 ≤ c) (p : kruskalPlane d m c) (v w : ℝ × ℝ) :
    (kruskalMetric hc).form p v w = -kruskalCoef d m c (kruskalR d m c p) * (v.1 * w.2 + v.2 * w.1) := rfl

/-- **It is smooth**, across the horizon. -/
theorem kruskalMetric_isCkMetric (hc : 0 ≤ c) : (kruskalMetric (d := d) (m := m) hc).IsCkMetric ∞ := (Metric.ofFormOn_isCkMetric_iff _ _ _ ∞).2 (contDiffOn_kruskalForm hc)

/-- **For `d = 3`** and the normalisation (RStar): `-(16m³/r) e^{-r/2m} (du ⊗ dv + dv ⊗ du)` (`:704`). -/
theorem kruskalCoef_three [Fact (3 ≤ 3)] (h0 : 0 ≤ c) (hc : IsPrintedNormalisation m c) (p : kruskalPlane 3 m c) :
    kruskalCoef 3 m c (kruskalR 3 m c p) = 16 * m ^ 3 / kruskalR 3 m c p * Real.exp (-(kruskalR 3 m c p / (2 * m))) := by
  have hr := kruskalR_pos (d := 3) (m := m) h0 p.2
  have h1 : 0 < m := hm.out
  rw [kruskalCoef, deriv_tildeF_three hc, rPlus_three, Real.exp_neg]
  have h2 := Real.exp_pos (kruskalR 3 m c p / (2 * m))
  field_simp
  norm_num

/-! ### The time orientation -/

/-- **The time orientation of `H` by `∂_u + ∂_v`** (`:706`, `:752`). -/
def kruskalTime (hc : 0 ≤ c) : TimeOrientation (kruskalMetric (d := d) (m := m) hc) :=
  TimeOrientation.ofFieldOn (fun _ ↦ (1, 1)) continuousOn_const fun x ↦ by
    change kruskalForm d m c x.1 ((1, 1) : ℝ × ℝ) (1, 1) < 0
    rw [kruskalForm_apply]
    have := kruskalCoef_pos (d := d) (m := m) hc (kruskalR_pos hc x.2)
    dsimp only
    linarith

/-- **`a ∂_u + b ∂_v` is future timelike iff `a > 0` and `b > 0`** (`:800`). -/
theorem kruskalTime_isFutureTimelike_iff (hc : 0 ≤ c) {x : kruskalPlane d m c} {v : ℝ × ℝ} : (kruskalTime hc).IsFutureTimelike (x := x) v ↔ 0 < v.1 ∧ 0 < v.2 := by
  have hq := kruskalCoef_pos (d := d) (m := m) hc (kruskalR_pos hc x.2)
  change kruskalForm d m c x.1 v v < 0 ∧ kruskalForm d m c x.1 (1, 1) v < 0 ↔ _
  rw [kruskalForm_apply, kruskalForm_apply]
  generalize kruskalCoef d m c (kruskalR d m c x.1) = q at hq
  dsimp only
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : 0 < v.1 * v.2 := by nlinarith
    have h4 : 0 < v.1 + v.2 := by nlinarith
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h3 with h | h
    · exact h
    · linarith [h.1, h.2]
  · rintro ⟨h1, h2⟩
    have := mul_pos hq (mul_pos h1 h2)
    have := mul_pos hq (add_pos h1 h2)
    constructor <;> nlinarith

/-- `a ∂_u + b ∂_v` is future causal iff `a ≥ 0`, `b ≥ 0`, not both `0`. -/
theorem kruskalTime_isFutureCausal_iff (hc : 0 ≤ c) {x : kruskalPlane d m c} {v : ℝ × ℝ} : (kruskalTime hc).IsFutureCausal (x := x) v ↔ 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ 0 < v.1 + v.2 := by
  have hq := kruskalCoef_pos (d := d) (m := m) hc (kruskalR_pos hc x.2)
  change (v ≠ 0 ∧ kruskalForm d m c x.1 v v ≤ 0) ∧ kruskalForm d m c x.1 (1, 1) v < 0 ↔ _
  rw [kruskalForm_apply, kruskalForm_apply]
  generalize kruskalCoef d m c (kruskalR d m c x.1) = q at hq
  dsimp only
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    have h3 : 0 ≤ v.1 * v.2 := by nlinarith
    have h4 : 0 < v.1 + v.2 := by nlinarith
    refine ⟨?_, ?_, h4⟩ <;> by_contra h <;> push Not at h <;> nlinarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun h ↦ by rw [h] at h3; simp at h3, ?_⟩, ?_⟩
    · have := mul_nonneg hq.le (mul_nonneg h1 h2); nlinarith
    · have := mul_pos hq h3; nlinarith

section Increase

variable {U : Opens (kruskalPlane d m c)} {x y : kruskalPlane d m c}

omit hd hm in
private theorem coord_mfderiv {f : ℝ × ℝ → ℝ} (L : ℝ × ℝ →L[ℝ] ℝ) (hf : ∀ p, f p = L p) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 1 (fun x : kruskalPlane d m c ↦ f x.1) ∧
    ∀ (x : kruskalPlane d m c) (v : ℝ × ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun x : kruskalPlane d m c ↦ f x.1) x v : ℝ) = L v := by
  obtain rfl : f = L := funext hf
  refine ⟨L.contDiff.contMDiff.comp contMDiff_subtype_val, fun x v ↦ ?_⟩
  have h1 := L.hasFDerivAt.hasMFDerivAt.comp x ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) (U := kruskalPlane d m c)).mdifferentiable one_ne_zero x).hasMFDerivAt
  refine (congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ ↦ A v) h1.mfderiv).trans ?_
  exact congrArg L (mfderiv_opens_val (kruskalPlane d m c) x v)

/-- **`u` and `v` increase strictly along `≪`** (`:800`), in every open set. -/
theorem kruskal_lt_of_lt (hc : 0 ≤ c) (hxy : (kruskalTime hc).causality.lt U x y) : x.1.1 < y.1.1 ∧ x.1.2 < y.1.2 := by
  have h1 := coord_mfderiv (d := d) (m := m) (c := c) (f := Prod.fst) (ContinuousLinearMap.fst ℝ ℝ ℝ) fun _ ↦ rfl
  have h2 := coord_mfderiv (d := d) (m := m) (c := c) (f := Prod.snd) (ContinuousLinearMap.snd ℝ ℝ ℝ) fun _ ↦ rfl
  exact ⟨TimeOrientation.lt_of_lt_of_mfderiv_pos (f := fun x : kruskalPlane d m c ↦ x.1.1) h1.1 (fun x v hv ↦ by rw [h1.2 x v]; exact ((kruskalTime_isFutureTimelike_iff hc).1 hv).1) hxy,
    TimeOrientation.lt_of_lt_of_mfderiv_pos (f := fun x : kruskalPlane d m c ↦ x.1.2) h2.1 (fun x v hv ↦ by rw [h2.2 x v]; exact ((kruskalTime_isFutureTimelike_iff hc).1 hv).2) hxy⟩

/-- `u` and `v` do not decrease along `≤`, and `u + v` increases unless the points are equal. -/
theorem kruskal_le_of_le (hc : 0 ≤ c) (hxy : (kruskalTime hc).causality.le U x y) : x.1.1 ≤ y.1.1 ∧ x.1.2 ≤ y.1.2 ∧ (x = y ∨ x.1.1 + x.1.2 < y.1.1 + y.1.2) := by
  have h1 := coord_mfderiv (d := d) (m := m) (c := c) (f := Prod.fst) (ContinuousLinearMap.fst ℝ ℝ ℝ) fun _ ↦ rfl
  have h2 := coord_mfderiv (d := d) (m := m) (c := c) (f := Prod.snd) (ContinuousLinearMap.snd ℝ ℝ ℝ) fun _ ↦ rfl
  have h3 := coord_mfderiv (d := d) (m := m) (c := c) (f := fun p ↦ p.1 + p.2) (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) fun _ ↦ rfl
  have h3' : ∀ (x : kruskalPlane d m c) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x), (kruskalTime hc).IsFutureCausal v →
      (0 : ℝ) < mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun x : kruskalPlane d m c ↦ x.1.1 + x.1.2) x v := fun x v hv ↦ by
    rw [h3.2 x v]; exact ((kruskalTime_isFutureCausal_iff hc).1 hv).2.2
  exact ⟨TimeOrientation.le_of_le_of_mfderiv_nonneg (f := fun x : kruskalPlane d m c ↦ x.1.1) h1.1 h3.1 (fun x v hv ↦ by rw [h1.2 x v]; exact ((kruskalTime_isFutureCausal_iff hc).1 hv).1) h3' hxy,
    TimeOrientation.le_of_le_of_mfderiv_nonneg (f := fun x : kruskalPlane d m c ↦ x.1.2) h2.1 h3.1 (fun x v hv ↦ by rw [h2.2 x v]; exact ((kruskalTime_isFutureCausal_iff hc).1 hv).2.1) h3' hxy,
    TimeOrientation.eq_or_lt_of_le_of_mfderiv_pos h3.1 h3' hxy⟩

/-- The plane is causal. -/
theorem kruskalTime_isCausal (hc : 0 ≤ c) : (kruskalTime (d := d) (m := m) hc).causality.IsCausal := fun x y h1 h2 ↦ by
  rcases (kruskal_le_of_le hc h1).2.2 with h | h
  · exact h
  · have := kruskal_le_of_le hc h2
    linarith [this.1, this.2.1]

end Increase

/-! ### The four regions -/

variable (d m c)

/-- `I = {u < 0 < v}` (`:673`). -/
def regionI : Opens (kruskalPlane d m c) := ⟨{x | x.1.1 < 0 ∧ 0 < x.1.2}, (isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).inter (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val))⟩

/-- `II = {u > 0, v > 0}`. -/
def regionII : Opens (kruskalPlane d m c) := ⟨{x | 0 < x.1.1 ∧ 0 < x.1.2}, (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val))⟩

/-- `III = {u < 0, v < 0}`. -/
def regionIII : Opens (kruskalPlane d m c) := ⟨{x | x.1.1 < 0 ∧ x.1.2 < 0}, (isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).inter (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)⟩

/-- `IV = {v < 0 < u}`. -/
def regionIV : Opens (kruskalPlane d m c) := ⟨{x | 0 < x.1.1 ∧ x.1.2 < 0}, (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)⟩

end Schwarzschild

end Lorentz
