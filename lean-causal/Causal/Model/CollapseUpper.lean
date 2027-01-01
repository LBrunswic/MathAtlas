import Causal.Model.CollapseProfile
import Causal.Model.CollapseTools
import Causal.Model.MarginBubble

/-!
# The cones `dx ≥ 0`, `du ≤ f(u) dx`: `≤` of Minkowski space, and a `≪` which does not cross the zeros of `f`

A model file. No paper label is certified. On the plane of the `(x, u)`, with `f ≥ 0` continuous. The light-like curves of the upper edge, `u' = f(u)`, have a
solution `u = φ(x)` which crosses the zeros of `f` (`LightProfile f φ`), and a time-like curve is strictly slower: where `f = 0`, it goes down. With
`f(u) = 2√|u|` this is the pair `Causal.MarginBubble.risePair`.

## What is proved

* `upPair_symm_le`: `x - φ⁻¹(u)` does not decrease along a causal curve. `upPair_le_iff`, **`upPair_isConstantCone`**: in the continuous coordinates
  `(x, w) = (x, φ⁻¹(u))`, `≤` is `0 ≤ dx`, `dw ≤ dx`, which is the causal relation of Minkowski space of dimension two.
* **`upPair_snd_lt`**: if `f(c) = 0`, `p ≪_U q` and `u(p) ≤ c`, then `u(q) < c`: no time-like curve crosses, or leaves upwards, the level `c`.
* **`upPair_lt_iff`**: on a product of intervals, `p ≪ q` if and only if `0 < dx`, `dw < dx` and, for every zero `c` of `f` with `u(p) ≤ c`, `u(q) < c`.
  `upPair_bubble_iff`: the bubble is the set of the pairs with `p ≺ q` and a zero of `f` between `u(p)` and `u(q)`, the ends included.
* `upPair_collapses`, **`upPair_chronologyCollapse_iff`**, `upPair_pushUp_iff`: (A), (B), (D) hold; (C), and push-up, hold if and only if `f` has no zero.
* **`exists_upPair`**: for every closed `Z ⊂ ℝ` of Lebesgue measure zero there are such an `f` and such a `φ`, with the zeros of `f` at the times of `Z`.
  `exists_upPair_cantorSet`: for the Cantor set.
* `risePair_collapses`: for `f(u) = 2√|u|`, only (C) fails. `risePair_bubble_mem_Kplus`: `K⁺(0)` contains the bubble of the origin.

## Hypothesis checklist

| the question | here |
|---|---|
| `Z` closed, of measure zero | ✓ |
| `f ≥ 0` continuous, which vanishes exactly on the image of `Z` | ✓ `f u = 0 ↔ φ.symm u ∈ Z` |
| `p ≪ q` and the level of `p` is `≤ z ∈ Z` | then the level of `q` is `< z`, also if the level of `p` is `z` |
| cones of a metric | by hand, `dx du - f(u) dx²` with the time orientation `∂_x - ∂_u`, as for `risePair` (not stated here) |

## SCOPE (disclosed)

* `Z` of positive measure is excluded. By hand, a curve then crosses the levels of `Z` in no time, so `dw ≤ dx` is false for `≤`; the coordinate must be
  changed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Relation MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Causal.Collapse

open MarginBubble (riseCone riseCone_isCone mem_interior_riseCone risePair)

/-! ## 1. The cones `dx ≥ 0`, `du ≤ f(u) dx` -/

section Pair

/-- **The cones `dx ≥ 0`, `du ≤ f(u) dx`**, on the plane of the `(x, u)`, with strict inequalities for the open ones. -/
def upPair (f : ℝ → ℝ) (hf : Continuous f) : ConePair (ℝ × ℝ) (ℝ × ℝ) where
  timelike :=
    { carrier := {p | 0 < (p.2 : ℝ × ℝ).1 ∧ (p.2 : ℝ × ℝ).2 < f (p.1 : ℝ × ℝ).2 * (p.2 : ℝ × ℝ).1}
      isCone := fun x ↦
        ⟨fun k v hk hv ↦ by
          obtain ⟨h1, h2⟩ := hv
          have h2' := mul_lt_mul_of_pos_left h2 hk
          refine ⟨mul_pos hk h1, ?_⟩
          change k * (v : ℝ × ℝ).2 < _ * (k * (v : ℝ × ℝ).1); linarith,
        fun v w hv hw ↦ by
          obtain ⟨h1, h2⟩ := hv
          obtain ⟨k1, k2⟩ := hw
          refine ⟨add_pos (α := ℝ) h1 k1, ?_⟩
          change (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2 < _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1); linarith⟩
      isOpen := by
        have c1 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.2 : ℝ × ℝ) := continuous_snd_tangent
        have c2 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ f (p.1 : ℝ × ℝ).2 :=
          hf.comp (continuous_snd.comp continuous_fst_tangent)
        exact (isOpen_lt continuous_const c1.fst).inter (isOpen_lt c1.snd (c2.mul c1.fst)) }
  causal :=
    { carrier := {p | (p.2 : ℝ × ℝ) ≠ 0 ∧ 0 ≤ (p.2 : ℝ × ℝ).1 ∧ (p.2 : ℝ × ℝ).2 ≤ f (p.1 : ℝ × ℝ).2 * (p.2 : ℝ × ℝ).1}
      isCone := fun x ↦
        ⟨fun k v hk hv ↦ by
          obtain ⟨h0, h1, h2⟩ := hv
          have h2' := mul_le_mul_of_nonneg_left h2 hk.le
          refine ⟨smul_ne_zero (M := ℝ × ℝ) hk.ne' h0, mul_nonneg hk.le h1, ?_⟩
          change k * (v : ℝ × ℝ).2 ≤ _ * (k * (v : ℝ × ℝ).1); linarith,
        fun v w hv hw ↦ by
          obtain ⟨h0, h1, h2⟩ := hv
          obtain ⟨k0, k1, k2⟩ := hw
          refine ⟨fun h => h0 ?_, add_nonneg (α := ℝ) h1 k1, ?_⟩
          · have e1 : (v : ℝ × ℝ).1 + (w : ℝ × ℝ).1 = 0 := congrArg Prod.fst h
            have e2 : (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2 = 0 := congrArg Prod.snd h
            have e3 : (v : ℝ × ℝ).1 = 0 := by linarith
            have e4 : (w : ℝ × ℝ).1 = 0 := by linarith
            rw [e3, mul_zero] at h2
            rw [e4, mul_zero] at k2
            exact Prod.ext e3 (show (v : ℝ × ℝ).2 = 0 by linarith)
          · change (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2 ≤ _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1); linarith⟩
      full_or_regular := fun x ↦ Or.inr ⟨(f (x : ℝ × ℝ).2 + 1) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ,
        fun v hv ↦ by
          obtain ⟨h0, h1, h2⟩ := hv
          change 0 < (f (x : ℝ × ℝ).2 + 1) * (v : ℝ × ℝ).1 - (v : ℝ × ℝ).2
          rcases h1.eq_or_lt with h | h
          · rw [← h, mul_zero] at h2 ⊢
            have : (v : ℝ × ℝ).2 ≠ 0 := fun h3 => h0 (Prod.ext h.symm h3)
            have := lt_of_le_of_ne h2 this
            linarith
          · linarith⟩
      isClosed := by
        have c1 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.2 : ℝ × ℝ) := continuous_snd_tangent
        have c2 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ f (p.1 : ℝ × ℝ).2 :=
          hf.comp (continuous_snd.comp continuous_fst_tangent)
        have hcl : IsClosed {p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) | 0 ≤ (p.2 : ℝ × ℝ).1 ∧
            (p.2 : ℝ × ℝ).2 ≤ f (p.1 : ℝ × ℝ).2 * (p.2 : ℝ × ℝ).1} :=
          (isClosed_le continuous_const c1.fst).inter (isClosed_le c1.snd (c2.mul c1.fst))
        convert hcl using 1
        ext ⟨x, v⟩
        constructor
        · rintro (⟨-, h⟩ | h)
          · exact h
          · obtain rfl : v = 0 := h
            exact ⟨le_rfl, (mul_zero _).ge⟩
        · intro h
          by_cases h0 : v = 0
          · exact Or.inr h0
          · exact Or.inl ⟨h0, h⟩ }
  subset := fun _ h ↦ ⟨fun h0 => (ne_of_gt h.1) (congrArg Prod.fst h0), h.1.le, h.2.le⟩

/-- The pair of `Causal.Model.MarginBubble` is one of them. -/
theorem risePair_eq : risePair = upPair (fun u => 2 * √|u|) (by fun_prop) := rfl

variable {f : ℝ → ℝ} {hf : Continuous f}

theorem mem_upPair_iff {z v : ℝ × ℝ} : (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ (upPair f hf).causal.withZero ↔
    0 ≤ v.1 ∧ v.2 ≤ f z.2 * v.1 := by
  constructor
  · rintro (⟨-, h⟩ | h)
    · exact h
    · obtain rfl : v = 0 := h
      exact ⟨le_rfl, (mul_zero _).ge⟩
  · intro h
    by_cases h0 : v = 0
    · exact Or.inr h0
    · exact Or.inl ⟨h0, h⟩

theorem upPair_isMatched (h0 : ∀ u, 0 ≤ f u) : (upPair f hf).IsMatched := fun x ↦ by
  have hs := h0 (x : ℝ × ℝ).2
  refine ⟨⟨((1 : ℝ), (-1 : ℝ)), one_pos, show (-1 : ℝ) < f (x : ℝ × ℝ).2 * 1 by linarith⟩, fun v hv w hw ↦ ?_⟩
  obtain ⟨-, h1, h2⟩ := hv
  obtain ⟨k1, k2⟩ := hw
  refine ⟨add_pos_of_nonneg_of_pos (α := ℝ) h1 k1, ?_⟩
  change (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2 < _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1); linarith

theorem upPair_chronalNeighbours (h0 : ∀ u, 0 ≤ f u) : (upPair f hf).causality.ChronalNeighbours :=
  ConePair.chronalNeighbours (upPair_isMatched h0).nonempty

end Pair

/-! ## 2. The causal relation: Minkowski space in dimension two -/

section Relation

variable {f : ℝ → ℝ} {hf : Continuous f} {φ : ℝ ≃ₜ ℝ} {p q : ℝ × ℝ}

theorem upPair_fst_le {U : Opens (ℝ × ℝ)} (h : (upPair f hf).causality.le U p q) : p.1 ≤ q.1 := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  refine hγ.monotoneOn_comp (φ := Prod.fst) (fun t _ ↦ contDiffAt_fst) (fun t _ v hv ↦ ?_) ⟨le_rfl, hγ.le⟩ ⟨hγ.le, le_rfl⟩ hγ.le
  rw [fderiv_fst]
  exact (mem_upPair_iff.1 hv).1

/-- **`x - φ⁻¹(u)` does not decrease along a causal curve**, whatever the zeros of `f`. -/
theorem upPair_symm_le (hφ : LightProfile f φ) {U : Opens (ℝ × ℝ)} (h : (upPair f hf).causality.le U p q) :
    φ.symm q.2 - φ.symm p.2 ≤ q.1 - p.1 := by
  have h0 := hφ.nonneg
  have key : ∀ l, 0 < l → delay f l q.2 - delay f l p.2 ≤ q.1 - p.1 := by
    intro l hl
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
    have hm : MonotoneOn (fun t ↦ (γ t).1 - delay f l (γ t).2) (Icc a b) := by
      refine hγ.monotoneOn_comp (φ := fun z ↦ z.1 - delay f l z.2)
        (fun t _ ↦ contDiffAt_fst.sub ((contDiff_delay hf h0 hl).contDiffAt.comp (γ t) contDiffAt_snd)) fun t _ v hv ↦ ?_
      have hF : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 - delay f l z.2)
          (ContinuousLinearMap.fst ℝ ℝ ℝ - (f (γ t).2 + l)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (γ t) :=
        hasFDerivAt_fst.sub ((hasDerivAt_delay hf h0 hl (γ t).2).comp_hasFDerivAt (γ t) hasFDerivAt_snd)
      rw [hF.fderiv]
      change 0 ≤ v.1 - (f (γ t).2 + l)⁻¹ * v.2
      have h1 := h0 (γ t).2
      obtain ⟨h2, h3⟩ := mem_upPair_iff.1 hv
      rw [sub_nonneg, inv_mul_le_iff₀ (by positivity)]
      nlinarith
    have := hm ⟨le_rfl, hγ.le⟩ ⟨hγ.le, le_rfl⟩ hγ.le
    simp only at this
    linarith
  have h1 := hφ.tendsto_delay_sub (φ.symm p.2) (φ.symm q.2)
  rw [φ.apply_symm_apply, φ.apply_symm_apply] at h1
  exact le_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with l hl using key l hl)

/-- The coordinates `(x, φ⁻¹(u))`. -/
def upCoord (φ : ℝ ≃ₜ ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr φ.symm

@[simp] theorem upCoord_apply (z : ℝ × ℝ) : upCoord φ z = (z.1, φ.symm z.2) := rfl

section Product

variable {O : Opens (ℝ × ℝ)} {I J : Set ℝ} (hO : (O : Set (ℝ × ℝ)) = I ×ˢ J) (hI : I.OrdConnected) (hJ : J.OrdConnected)
include hO

private theorem mem_O (z : ℝ × ℝ) : z ∈ O ↔ z.1 ∈ I ∧ z.2 ∈ J := by rw [← SetLike.mem_coe, hO, mem_prod]

include hI hJ

/-- **On a product of intervals, `p ≤ q` is `0 ≤ dx`, `dw ≤ dx`**, with `w = φ⁻¹(u)`. -/
theorem upPair_le_iff (hφ : LightProfile f φ) : (upPair f hf).causality.le O p q ↔ p ∈ O ∧ q ∈ O ∧ upCoord φ q - upCoord φ p ∈ riseCone := by
  have h0 := hφ.nonneg
  have mem := mem_O hO
  constructor
  · intro h
    exact ⟨Precausality.le_mem_left _ h, Precausality.le_mem_right _ h, sub_nonneg.2 (show p.1 ≤ q.1 from upPair_fst_le h), upPair_symm_le hφ h⟩
  rintro ⟨hp, hq, h1, h2⟩
  have h1 : p.1 ≤ q.1 := sub_nonneg.1 h1
  have h2 : φ.symm q.2 - φ.symm p.2 ≤ q.1 - p.1 := h2
  obtain ⟨p1, p2⟩ := (mem p).1 hp
  obtain ⟨q1, q2⟩ := (mem q).1 hq
  -- a segment from `(x, u)` to `(y, v)` with `v ≤ u`
  have down : ∀ x y u v : ℝ, x ∈ I → y ∈ I → u ∈ J → v ∈ J → x ≤ y → v ≤ u → (upPair f hf).causality.le O (x, u) (y, v) :=
    fun x y u v hx hy hu hv hxy huv => by
      refine ⟨fun t => (x + t * (y - x), u + t * (v - u)), 0, 1, (isTimeArc_of_hasDerivAt (γ' := fun _ => (y - x, v - u)) zero_lt_one
        (fun t => ?_) continuous_const (fun t ht => (mem _).2 ⟨hI.out hx hy ⟨?_, ?_⟩, hJ.out hv hu ⟨?_, ?_⟩⟩) fun t _ => ?_).isLipCurve, by simp, by simp⟩
      · exact (((hasDerivAt_id t).mul_const (y - x)).const_add x |>.congr_deriv (by ring)).prodMk
          (((hasDerivAt_id t).mul_const (v - u)).const_add u |>.congr_deriv (by ring))
      · nlinarith [ht.1, ht.2]
      · nlinarith [ht.1, ht.2]
      · nlinarith [ht.1, ht.2]
      · nlinarith [ht.1, ht.2]
      · refine mem_upPair_iff.2 ⟨sub_nonneg.2 hxy, ?_⟩
        have := mul_nonneg (h0 (u + t * (v - u))) (sub_nonneg.2 hxy)
        change v - u ≤ f (u + t * (v - u)) * (y - x)
        linarith
  rcases le_total q.2 p.2 with hle | hle
  · exact down p.1 q.1 p.2 q.2 p1 q1 p2 q2 h1 hle
  -- along `x`, then along the light-like curve `u = φ(x)`
  have hw := hφ.symm_mono.monotone hle
  have hx : q.1 - (φ.symm q.2 - φ.symm p.2) ∈ Icc p.1 q.1 := ⟨by linarith, by linarith⟩
  refine Precausality.le_trans _ (down p.1 (q.1 - (φ.symm q.2 - φ.symm p.2)) p.2 p.2 p1 (hI.out p1 q1 hx) p2 p2 hx.1 le_rfl) ?_
  rcases hw.eq_or_lt with h3 | h3
  · have h4 : p.2 = q.2 := φ.symm.injective h3
    rw [← h3, sub_self, sub_zero, h4]
    exact Precausality.le_refl _ hq
  refine ⟨fun t => (q.1 - (φ.symm q.2 - t), φ t), φ.symm p.2, φ.symm q.2, (isTimeArc_of_hasDerivAt (γ' := fun t => (1, f (φ t))) h3
    (fun t => ?_) (continuous_const.prodMk (hf.comp φ.continuous)) (fun t ht => (mem _).2 ⟨hI.out (hI.out p1 q1 hx) q1 ⟨?_, ?_⟩,
      hJ.out p2 q2 ⟨?_, ?_⟩⟩) fun t _ => mem_upPair_iff.2 ⟨zero_le_one, (mul_one _).ge⟩).isLipCurve, by simp, by simp⟩
  · exact (((hasDerivAt_id t).const_sub _).const_sub _ |>.congr_deriv (by ring)).prodMk (hφ.deriv t)
  · simp only; linarith [ht.1]
  · simp only; linarith [ht.2]
  · rw [← φ.apply_symm_apply p.2]; exact hφ.mono.monotone ht.1
  · rw [← φ.apply_symm_apply q.2]; exact hφ.mono.monotone ht.2

end Product

/-- **`≤` is the causal relation of Minkowski space of dimension two, in the continuous coordinates `(x, φ⁻¹(u))`.** -/
theorem upPair_isConstantCone (hφ : LightProfile f φ) : IsConstantCone (upPair f hf).causality (upCoord φ) riseCone := by
  intro W x hx
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 W.isOpen x hx
  refine ⟨⟨Metric.ball x ε, Metric.isOpen_ball⟩, hb, Metric.mem_ball_self hε, fun a b =>
    upPair_le_iff (I := Metric.ball x.1 ε) (J := Metric.ball x.2 ε) (ball_prod_same x.1 x.2 ε).symm ?_ ?_ hφ⟩
  · rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
  · rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo

theorem interior_riseCone : interior riseCone = {v | 0 < v.1 ∧ v.2 < v.1} := by
  refine Subset.antisymm (fun v hv => ?_) fun v hv => mem_interior_riseCone hv.1 hv.2
  have key : ∀ c : ℝ → ℝ × ℝ, Continuous c → c 0 = v → ∃ s, 0 < s ∧ c s ∈ riseCone := fun c hc h0 => by
    obtain ⟨s, hs, hs0⟩ := (((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
      (mem_interior_iff_mem_nhds.1 (by rw [h0]; exact hv)) |>.and self_mem_nhdsWithin).exists
    exact ⟨s, hs0, hs⟩
  obtain ⟨s, hs, h1, -⟩ := key (fun s => (v.1 - s, v.2)) (by fun_prop) (by simp)
  obtain ⟨t, ht, -, h2⟩ := key (fun s => (v.1, v.2 + s)) (by fun_prop) (by simp)
  simp only at h1 h2
  exact ⟨by linarith, by linarith⟩

end Relation

/-! ## 3. The chronology: no zero of `f` is crossed upwards -/

section Chronology

variable {f : ℝ → ℝ} {hf : Continuous f} {φ : ℝ ≃ₜ ℝ} {p q : ℝ × ℝ}

/-- **No time-like arc crosses a zero `c` of `f` upwards**: if `p ≪ q` and `u(p) ≤ c`, then `u(q) < c`. -/
theorem upPair_snd_lt {U : Opens (ℝ × ℝ)} {c : ℝ} (hc0 : f c = 0) (h : (upPair f hf).causality.lt U p q) (hp : p.2 ≤ c) : q.2 < c := by
  -- at a time where `u = c`, the derivative of `u` is negative
  have hder : ∀ (γ : ℝ → ℝ × ℝ) (a b : ℝ), IsTimeArc (upPair f hf).timelike.carrier (U : Set (ℝ × ℝ)) γ a b → ∀ t ∈ Icc a b, (γ t).2 = c →
      ∃ d < 0, HasDerivAt (fun t => (γ t).2) d t := fun γ a b hγ t ht h0 => by
    have hd := (mdifferentiableAt_iff_differentiableAt.1 ((hγ.contMDiffAt t ht).mdifferentiableAt one_ne_zero)).hasDerivAt
    have hv := hγ.vel_mem t ht
    rw [vel_eq_of_hasDerivAt hd] at hv
    obtain ⟨-, hv2⟩ : 0 < (deriv γ t).1 ∧ (deriv γ t).2 < f (γ t).2 * (deriv γ t).1 := hv
    rw [h0, hc0, zero_mul] at hv2
    exact ⟨_, hv2, (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd⟩
  have hle : ∀ (γ : ℝ → ℝ × ℝ) (a b : ℝ), IsTimeArc (upPair f hf).timelike.carrier (U : Set (ℝ × ℝ)) γ a b → (γ a).2 ≤ c → (γ b).2 ≤ c := by
    intro γ a b hγ ha
    by_contra hb
    rw [not_le] at hb
    have hc : ContinuousOn (fun t => (γ t).2) (Icc a b) := continuous_snd.comp_continuousOn hγ.continuousOn
    have hK : IsCompact (Icc a b ∩ (fun t => (γ t).2) ⁻¹' Iic c) :=
      isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨t₀, ⟨ht, ht0⟩, htg⟩ := hK.exists_isGreatest ⟨a, ⟨le_rfl, hγ.lt.le⟩, ha⟩
    have ht0 : (γ t₀).2 ≤ c := ht0
    have htb : t₀ < b := lt_of_le_of_ne ht.2 fun e => absurd ht0 (not_le.2 (e ▸ hb))
    have hpos : ∀ᶠ t in 𝓝[>] t₀, c < (γ t).2 := by
      filter_upwards [Ioc_mem_nhdsGT htb] with t k
      by_contra hcon
      exact absurd (htg ⟨⟨ht.1.trans k.1.le, k.2⟩, not_lt.1 hcon⟩) (not_le.2 k.1)
    have h0 : (γ t₀).2 = c := by
      refine le_antisymm ht0 ?_
      have h1 : Tendsto (fun t => (γ t).2) (𝓝[>] t₀) (𝓝 (γ t₀).2) := by
        have h2 := (hc t₀ ht).tendsto
        refine h2.mono_left ?_
        rw [← nhdsWithin_Ioc_eq_nhdsGT htb]
        exact nhdsWithin_mono _ fun t k => ⟨ht.1.trans k.1.le, k.2⟩
      exact ge_of_tendsto h1 (hpos.mono fun _ h => h.le)
    obtain ⟨d, hd0, hd⟩ := hder γ a b hγ t₀ ht h0
    have hneg := ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun t (ht : t₀ < t) => ht.ne')).eventually (gt_mem_nhds hd0)
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((hpos.and hneg).and self_mem_nhdsWithin).exists
    have h3 : t₀ < t := h3
    rw [slope_def_field, h0] at h2
    exact absurd (div_pos (sub_pos.2 h1) (sub_pos.2 h3)) (not_lt.2 h2.le)
  have step : ∀ p q : ℝ × ℝ, TimeStep (upPair f hf).timelike.carrier (U : Set (ℝ × ℝ)) p q → p.2 ≤ c → q.2 < c := by
    rintro _ _ ⟨γ, a, b, hγ, rfl, rfl⟩ ha
    refine lt_of_le_of_ne (hle γ a b hγ ha) fun h0 => ?_
    obtain ⟨d, hd0, hd⟩ := hder γ a b hγ b ⟨hγ.lt.le, le_rfl⟩ h0
    have hneg := ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left (show 𝓝[<] b ≤ 𝓝[≠] b from nhdsWithin_mono _ fun t ht => ne_of_lt ht)).eventually (gt_mem_nhds hd0)
    obtain ⟨t, h2, h3⟩ := (hneg.and (Ioo_mem_nhdsLT hγ.lt)).exists
    have h4 := hle γ a t (hγ.subarc le_rfl h3.1 h3.2.le fun s hs => hγ.mem s ⟨hs.1, hs.2.trans h3.2.le⟩) ha
    rw [slope_def_field, h0] at h2
    exact absurd (div_nonneg_of_nonpos (sub_nonpos.2 h4) (sub_nonpos.2 h3.2.le)) (not_le.2 h2)
  have h' : TransGen (TimeStep (upPair f hf).timelike.carrier (U : Set (ℝ × ℝ))) p q := h
  clear h
  induction h' with
  | single h => exact step _ _ h hp
  | tail _ h ih => exact step _ _ h ih.le

/-- **The chronology, on a product of intervals**: `p ≪ q` if and only if `0 < dx`, `dw < dx`, and no zero of `f` is between `u(p)` and `u(q)`, the
ends included, if `u(p) ≤ u(q)`. -/
theorem upPair_lt_iff {O : Opens (ℝ × ℝ)} {I J : Set ℝ} (hO : (O : Set (ℝ × ℝ)) = I ×ˢ J) (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hφ : LightProfile f φ) : (upPair f hf).causality.lt O p q ↔
      p ∈ O ∧ q ∈ O ∧ p.1 < q.1 ∧ φ.symm q.2 - φ.symm p.2 < q.1 - p.1 ∧ ∀ c, f c = 0 → p.2 ≤ c → q.2 < c := by
  have h0 := hφ.nonneg
  have mem := mem_O hO
  constructor
  · intro h
    have hm := (IsConstantCone.margin_iff fun a b => upPair_le_iff (hf := hf) hO hI hJ hφ).1 (Causality.lt_margin h)
    rw [interior_riseCone] at hm
    obtain ⟨h1, h2, h3, h4⟩ := hm
    exact ⟨h1, h2, sub_pos.1 h3, h4, fun c hc hp => upPair_snd_lt hc h hp⟩
  rintro ⟨hp, hq, h1, h2, h3⟩
  obtain ⟨p1, p2⟩ := (mem p).1 hp
  obtain ⟨q1, q2⟩ := (mem q).1 hq
  rcases le_or_gt q.2 p.2 with hle | hlt
  · -- a segment
    refine .single ⟨fun t => (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2)), 0, 1, isTimeArc_of_hasDerivAt
      (γ' := fun _ => (q.1 - p.1, q.2 - p.2)) zero_lt_one (fun t => ?_) continuous_const
      (fun t ht => (mem _).2 ⟨hI.out p1 q1 ⟨?_, ?_⟩, hJ.out q2 p2 ⟨?_, ?_⟩⟩) fun t _ => ⟨sub_pos.2 h1, ?_⟩, by simp, by simp⟩
    · exact (((hasDerivAt_id t).mul_const (q.1 - p.1)).const_add p.1 |>.congr_deriv (by ring)).prodMk
        (((hasDerivAt_id t).mul_const (q.2 - p.2)).const_add p.2 |>.congr_deriv (by ring))
    · nlinarith [ht.1, ht.2]
    · nlinarith [ht.1, ht.2]
    · nlinarith [ht.1, ht.2]
    · nlinarith [ht.1, ht.2]
    · change q.2 - p.2 < f (p.2 + t * (q.2 - p.2)) * (q.1 - p.1)
      rcases hle.eq_or_lt with e | hl
      · rw [e, sub_self, mul_zero, add_zero]
        refine mul_pos (lt_of_le_of_ne (h0 _) fun h4 => ?_) (sub_pos.2 h1)
        exact absurd (h3 p.2 h4.symm le_rfl) (not_lt.2 e.ge)
      · have := mul_nonneg (h0 (p.2 + t * (q.2 - p.2))) (sub_pos.2 h1).le
        linarith
  · -- the curve `u = φ`, a little slower
    have hw := hφ.symm_mono hlt
    set k := (q.1 - p.1) / (φ.symm q.2 - φ.symm p.2) with hk
    have hk1 : 1 < k := by rw [hk, lt_div_iff₀ (sub_pos.2 hw)]; linarith
    have hkw : k * (φ.symm q.2 - φ.symm p.2) = q.1 - p.1 := div_mul_cancel₀ _ (sub_pos.2 hw).ne'
    refine .single ⟨fun t => (p.1 + k * (t - φ.symm p.2), φ t), φ.symm p.2, φ.symm q.2, isTimeArc_of_hasDerivAt
      (γ' := fun t => (k, f (φ t))) hw (fun t => ?_) (continuous_const.prodMk (hf.comp φ.continuous))
      (fun t ht => (mem _).2 ⟨hI.out p1 q1 ⟨?_, ?_⟩, hJ.out p2 q2 ⟨?_, ?_⟩⟩) fun t ht => ⟨one_pos.trans hk1, ?_⟩, by simp, ?_⟩
    · exact ((((hasDerivAt_id t).sub_const _).const_mul k).const_add p.1 |>.congr_deriv (by ring)).prodMk (hφ.deriv t)
    · have := ht.1; simp only; nlinarith
    · have := ht.2; simp only; nlinarith
    · rw [← φ.apply_symm_apply p.2]; exact hφ.mono.monotone ht.1
    · rw [← φ.apply_symm_apply q.2]; exact hφ.mono.monotone ht.2
    · change f (φ t) < f (φ t) * k
      have h5 : 0 < f (φ t) := lt_of_le_of_ne (h0 _) fun h4 => by
        have h6 := h3 (φ t) h4.symm (by rw [← φ.apply_symm_apply p.2]; exact hφ.mono.monotone ht.1)
        rw [← φ.apply_symm_apply q.2] at h6
        exact absurd h6 (not_lt.2 (hφ.mono.monotone ht.2))
      nlinarith
    · exact Prod.ext (by simp only; linarith) (by simp)

/-- **The opening of `≤`, on a product of intervals.** -/
theorem upPair_margin_iff {O : Opens (ℝ × ℝ)} {I J : Set ℝ} (hO : (O : Set (ℝ × ℝ)) = I ×ˢ J) (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hφ : LightProfile f φ) : (upPair f hf).causality.Margin O p q ↔
      p ∈ O ∧ q ∈ O ∧ p.1 < q.1 ∧ φ.symm q.2 - φ.symm p.2 < q.1 - p.1 := by
  rw [IsConstantCone.margin_iff fun a b => upPair_le_iff (hf := hf) hO hI hJ hφ, interior_riseCone]
  change _ ∧ _ ∧ 0 < q.1 - p.1 ∧ φ.symm q.2 - φ.symm p.2 < q.1 - p.1 ↔ _
  rw [sub_pos]

/-- **The bubble**: `p` opens on `q`, and not `p ≪ q`, if and only if a zero of `f` must be crossed upwards, left upwards or reached from below. -/
theorem upPair_bubble_iff {O : Opens (ℝ × ℝ)} {I J : Set ℝ} (hO : (O : Set (ℝ × ℝ)) = I ×ˢ J) (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hφ : LightProfile f φ) : (upPair f hf).causality.Margin O p q ∧ ¬ (upPair f hf).causality.lt O p q ↔
      (upPair f hf).causality.Margin O p q ∧ ∃ c, f c = 0 ∧ p.2 ≤ c ∧ c ≤ q.2 := by
  refine and_congr_right fun hm => ?_
  rw [upPair_lt_iff hO hI hJ hφ]
  obtain ⟨h1, h2, h3, h4⟩ := (upPair_margin_iff hO hI hJ hφ).1 hm
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h ⟨h1, h2, h3, h4, hc⟩
  · rintro ⟨c, hc, h5, h6⟩ h
    exact absurd (h.2.2.2.2 c hc h5) (not_lt.2 h6)

/-! ## 4. The collapses -/

/-- **(A), (B) and (D) hold**, for every light profile. -/
theorem upPair_collapses (hφ : LightProfile f φ) : (upPair f hf).causality.CoreCollapse ∧ (upPair f hf).causality.SidesCollapse ∧
    ∀ U, (upPair f hf).causality.ReachCollapse U :=
  Causality.collapses_of_classical (upPair_isConstantCone hφ).causallyOpen
    (Causality.interiorNeighbours_of_chronalNeighbours (upPair_chronalNeighbours hφ.nonneg))

/-- **(C) holds if and only if `f` has no zero.** -/
theorem upPair_chronologyCollapse_iff (hφ : LightProfile f φ) : (upPair f hf).causality.ChronologyCollapse ↔ ∀ c, f c ≠ 0 := by
  have hA := (upPair_collapses (hf := hf) hφ).1
  constructor
  · intro hC c hc
    refine Causality.not_chronologyCollapse (U := ⊤) (x := (0, c)) (y := (1, φ (φ.symm c + 1 / 2)))
      ((upPair_margin_iff (I := univ) (J := univ) (by simp) ordConnected_univ ordConnected_univ hφ).2
        ⟨trivial, trivial, zero_lt_one, by simp only [φ.symm_apply_apply]; norm_num⟩) hA (fun h => ?_) hC
    have h1 := upPair_snd_lt hc h le_rfl
    have h2 := hφ.mono (show φ.symm c < φ.symm c + 1 / 2 by linarith)
    rw [φ.apply_symm_apply] at h2
    exact lt_asymm h1 h2
  · intro hz
    refine Causality.chronologyCollapse_of_local (upPair_chronalNeighbours hφ.nonneg) fun W x hx => ?_
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 W.isOpen x hx
    have h1 : (Metric.ball x.1 ε).OrdConnected := by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
    have h2 : (Metric.ball x.2 ε).OrdConnected := by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
    refine ⟨⟨Metric.ball x ε, Metric.isOpen_ball⟩, hb, Metric.mem_ball_self hε, fun a b hab => ?_⟩
    obtain ⟨k1, k2, k3, k4⟩ := (upPair_margin_iff (ball_prod_same x.1 x.2 ε).symm h1 h2 hφ).1 ((Causality.margin_core_iff hA).1.1 hab)
    exact (upPair_lt_iff (ball_prod_same x.1 x.2 ε).symm h1 h2 hφ).2 ⟨k1, k2, k3, k4, fun c hc => absurd hc (hz c)⟩

/-- **Push-up holds if and only if `f` has no zero.** -/
theorem upPair_pushUp_iff (hφ : LightProfile f φ) : (upPair f hf).causality.PushUp ↔ ∀ c, f c ≠ 0 := by
  rw [Causality.pushUp_iff_collapses (upPair_chronalNeighbours hφ.nonneg), upPair_chronologyCollapse_iff hφ,
    and_iff_right (upPair_collapses hφ).1]

end Chronology

/-! ## 5. Every closed set of measure zero -/

/-- **For every closed set `Z ⊂ ℝ` of Lebesgue measure zero**, there is a continuous `f ≥ 0` and a homeomorphism `φ` of `ℝ`, such that, for the cones
`dx ≥ 0`, `du ≤ f(u) dx`: `≤` is, in the coordinates `(x, w) = (x, φ⁻¹(u))`, the causal relation of Minkowski space of dimension two; (A), (B) and (D) hold;
**no time-like curve crosses a level `w = z`, `z ∈ Z`, upwards**; and (C), or push-up, holds if and only if `Z` is empty. -/
theorem exists_upPair {Z : Set ℝ} (hZ : IsClosed Z) (hnull : volume Z = 0) :
    ∃ (f : ℝ → ℝ) (hf : Continuous f) (φ : ℝ ≃ₜ ℝ), (∀ u, 0 ≤ f u) ∧ (∀ u, f u = 0 ↔ φ.symm u ∈ Z) ∧ (upPair f hf).IsMatched ∧
      IsConstantCone (upPair f hf).causality (upCoord φ) riseCone ∧
      ((upPair f hf).causality.CoreCollapse ∧ (upPair f hf).causality.SidesCollapse ∧ ∀ U, (upPair f hf).causality.ReachCollapse U) ∧
      (∀ U p q, (upPair f hf).causality.lt U p q → ∀ z ∈ Z, φ.symm p.2 ≤ z → φ.symm q.2 < z) ∧
      ((upPair f hf).causality.ChronologyCollapse ↔ Z = ∅) ∧ ((upPair f hf).causality.PushUp ↔ Z = ∅) := by
  obtain ⟨f, φ, hφ, hz⟩ := exists_lightProfile hZ hnull
  have hz' : ∀ u, f u = 0 ↔ φ.symm u ∈ Z := fun u => by rw [← hz, φ.apply_symm_apply]
  have he : (∀ c, f c ≠ 0) ↔ Z = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    exact ⟨fun h z hzZ => h (φ z) ((hz z).2 hzZ), fun h c hc => h _ ((hz' c).1 hc)⟩
  refine ⟨f, hφ.cont, φ, hφ.nonneg, hz', upPair_isMatched hφ.nonneg, upPair_isConstantCone hφ, upPair_collapses hφ, fun U p q h z hzZ hp => ?_,
    (upPair_chronologyCollapse_iff hφ).trans he, (upPair_pushUp_iff hφ).trans he⟩
  have h1 := upPair_snd_lt ((hz z).2 hzZ) h (by rw [← φ.apply_symm_apply p.2]; exact hφ.mono.monotone hp)
  have h2 := hφ.symm_mono h1
  rwa [φ.symm_apply_apply] at h2

/-- **With the Cantor set**: `≤` is that of Minkowski space of dimension two, and there is a set of levels homeomorphic to the Cantor set, which no time-like
curve crosses upwards. -/
theorem exists_upPair_cantorSet : ∃ (f : ℝ → ℝ) (hf : Continuous f) (φ : ℝ ≃ₜ ℝ), (∀ u, 0 ≤ f u) ∧ (∀ u, f u = 0 ↔ φ.symm u ∈ cantorSet) ∧
    IsConstantCone (upPair f hf).causality (upCoord φ) riseCone ∧ (upPair f hf).causality.CoreCollapse ∧
      ¬ (upPair f hf).causality.ChronologyCollapse ∧
      ∀ U p q, (upPair f hf).causality.lt U p q → ∀ z ∈ cantorSet, φ.symm p.2 ≤ z → φ.symm q.2 < z := by
  obtain ⟨f, hf, φ, h1, h2, -, h3, h4, h5, h6, -⟩ := exists_upPair isClosed_cantorSet volume_cantorSet
  exact ⟨f, hf, φ, h1, h2, h3, h4.1, fun h => (h6.1 h ▸ zero_mem_cantorSet : (0 : ℝ) ∈ (∅ : Set ℝ)), h5⟩

/-! ## 6. One zero: the pair of the metric `dx du - 2√|u| dx²` -/

/-- **For `2√|u| ` only (C) fails.** -/
theorem risePair_collapses : risePair.causality.CoreCollapse ∧ risePair.causality.SidesCollapse ∧ ¬ risePair.causality.ChronologyCollapse ∧
    ∀ U, risePair.causality.ReachCollapse U := by
  obtain ⟨-, -, hO, hI, -⟩ := MarginBubble.risePair_facts
  obtain ⟨hA, hB, hD⟩ := Causality.collapses_of_classical hO hI
  obtain ⟨h1, h2⟩ := MarginBubble.risePair_bubble (x := 1) (u := 1 / 4) one_pos (by norm_num) (by norm_num)
  exact ⟨hA, hB, Causality.not_chronologyCollapse h1 hA h2, hD⟩

end Causal.Collapse

namespace Causal

/-- **`K⁺` contains the bubble** of the cones `du ≤ 2√|u| dx`, light leaving the axis on the outer edge. -/
theorem risePair_bubble_mem_Kplus {x u : ℝ} (hx : 0 < x) (hu : 0 < u) (hux : u < x ^ 2) :
    (x, u) ∈ MarginBubble.risePair.causality.Kplus ⊤ {(0, 0)} := by
  obtain ⟨-, -, hO, hI, -⟩ := MarginBubble.risePair_facts
  exact (Causality.openings_collapse hO hI).2.2.2.2.2 (MarginBubble.risePair_bubble hx hu hux).1

end Causal
