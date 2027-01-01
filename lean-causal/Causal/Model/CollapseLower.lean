import Causal.Model.CollapseProfile
import Causal.Model.CollapseTools
import Causal.Model.MarginCones

/-!
# The cones `f(u) dx ≤ du ≤ (f(u) + 1) dx`: `≤` is larger than its open core, and `≪` is the opening of the core

A model file. No paper label is certified. On the plane of the `(x, u)`, with `f ≥ 0` continuous and bounded, which vanishes at `u = 0` only. The equation
`u' = f(u)` of the lower edge has a solution `u = φ(x)` which crosses the axis (`LightProfile f φ`), and the solution `u = 0`. This is the mechanism of the
causal bubble of Chruściel and Grant: a light-like curve may wait on the axis, and leave it when it wants. With `f(u) = 2√|u|` (cut at `|u| = 1`), this
is the pair `Causal.bubblePair`, studied in `Causal.Model.CollapseBubble`.

Write `w(u) = φ⁻¹(u)`, the time of the lower edge, and `v(u) = ∫₀ᵘ ds/(f(s) + 1)`, the time of the upper edge (`delay f 1`).

## What is proved

* `lowPair_delay_le`: `x - v(u)` does not decrease along a causal curve. `lowPair_symm_le`: `w(u) - x` does not decrease along a causal curve which does
  not meet the axis.
* **`lowPair_core_symm_le`**: for the relations of the open core, `w(u) - x` does not decrease at all. By hand: if `p ≤° q` and `p` is on the axis or above it,
  the past of a small open set around `q` contains points a little above `p`, from which the axis is not met. If `p` is below the axis and `q` above it,
  the relation is cut into steps shorter than `ε`; one step at most crosses the axis, and it loses at most `ε`.
* **`lowPair_core_isConstantCone`**: in the coordinates `(w(u) - x, x - v(u))` of the plane (`lowCoord`, a homeomorphism), the core is the constant quadrant.
* **`lowPair_chronologyCollapse`**: (C) holds, on every open set. `lowPair_not_coreCollapse`: (A) fails.
* On the whole plane, for `p = (x, u)` and `q = (x', u')`, if `dv ≤ dx` (or `<`, for the last three rows):

  | relation | condition on `dw = w(u') - w(u)` and `dx` | theorem |
  |---|---|---|
  | `p ≤° q` | `dx ≤ dw` | `lowPair_core_le_top_iff` |
  | `p ≤ q` | `dx ≤ dw`, or `u ≤ 0 ≤ u'` | `lowPair_le_top_iff` |
  | `p ≪ q` | `dx < dw` | `lowPair_lt_top_iff` |
  | `q ∈ Int J⁺(p)` | `dx < dw`, or `u ≤ 0 < u'` | `lowPair_margin_top_iff` |
  | `p ∈ Int J⁻(q)` | `dx < dw`, or `u < 0 ≤ u'` | `lowPair_dual_margin_top_iff` |

* **`lowPair_bubble_iff`**: the bubble, `q ∈ Int J⁺(p)` and not `p ≪ q`, is `u ≤ 0 < u'`, `dv < dx`, `dw ≤ dx`.
* **`lowPair_mem_K`**: if `u < 0 < u'` and `dv < dx`, then `q ∈ K⁺(p)` and `p ∈ K⁻(q)`, in the bubble or not. `lowPair_notMem_Kplus`: if `u = 0` and `dw ≤ dx`,
  then `q ∉ K⁺(p)`; `lowPair_notMem_Kminus`: if `u' = 0` and `dw ≤ dx`, then `p ∉ K⁻(q)`. So `K⁺` sees the bubble of a point below the axis, and not
  the one of a point of the axis.
* `lowPair_margin_ne_dual`, `lowPair_Kminus_ne_margin`: for `≤`, the opening to the future is neither the opening to the past, nor `K⁻`.

## Hypothesis checklist

| by hand | here |
|---|---|
| `f` continuous, `f ≥ 0`, `f = 0` at `u = 0` only | ✓ `hz` |
| `1/f` has a finite integral near `0` | `LightProfile f φ`, with the time `w = φ⁻¹` |
| `f` bounded | ✓ `hB`, asked for the coordinates to be onto; not used in § 2, § 3 and for the core inequality |

## SCOPE (disclosed)

* One zero of `f` only. By hand, for a light profile whose zeros are at the times of a Cantor set, (A) fails and **(C) fails too**: at a level of the Cantor set
  which is a limit of other ones on both sides, one may wait, and the causality with these waits only is still causally open. It is then inside the core,
  and it is larger than the quadrant.
* The cones of `ex:bubble` itself (`Causal.MarginBubbleMetric.holderPair`) have another upper edge. They are not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Relation
open scoped Manifold ContDiff

noncomputable section

namespace Causal.Collapse

/-! ## 1. The cones `f(u) dx ≤ du ≤ (f(u) + 1) dx` -/

section Pair

variable {f : ℝ → ℝ}

/-- **The cones `f(u) dx ≤ du ≤ (f(u) + 1) dx`, `dx > 0`**, on the plane of the `(x, u)`, with strict inequalities for the open ones. -/
def lowPair (f : ℝ → ℝ) (hf : Continuous f) : ConePair (ℝ × ℝ) (ℝ × ℝ) where
  timelike :=
    { carrier := {p | 0 < (p.2 : ℝ × ℝ).1 ∧ f (p.1 : ℝ × ℝ).2 * (p.2 : ℝ × ℝ).1 < (p.2 : ℝ × ℝ).2 ∧
        (p.2 : ℝ × ℝ).2 < (f (p.1 : ℝ × ℝ).2 + 1) * (p.2 : ℝ × ℝ).1}
      isCone := fun x ↦
        ⟨fun k v hk hv ↦ by
          obtain ⟨h1, h2, h3⟩ := hv
          have h2' := mul_lt_mul_of_pos_left h2 hk
          have h3' := mul_lt_mul_of_pos_left h3 hk
          refine ⟨mul_pos hk h1, ?_, ?_⟩
          · change _ * (k * (v : ℝ × ℝ).1) < k * (v : ℝ × ℝ).2; linarith
          · change k * (v : ℝ × ℝ).2 < _ * (k * (v : ℝ × ℝ).1); linarith,
        fun v w hv hw ↦ by
          obtain ⟨h1, h2, h3⟩ := hv
          obtain ⟨k1, k2, k3⟩ := hw
          refine ⟨add_pos (α := ℝ) h1 k1, ?_, ?_⟩
          · change _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1) < (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2; linarith
          · change (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2 < _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1); linarith⟩
      isOpen := by
        have c1 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.2 : ℝ × ℝ) := continuous_snd_tangent
        have c2 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ f (p.1 : ℝ × ℝ).2 :=
          hf.comp (continuous_snd.comp continuous_fst_tangent)
        exact (isOpen_lt continuous_const c1.fst).inter ((isOpen_lt (c2.mul c1.fst) c1.snd).inter
          (isOpen_lt c1.snd ((c2.add continuous_const).mul c1.fst))) }
  causal :=
    { carrier := {p | 0 < (p.2 : ℝ × ℝ).1 ∧ f (p.1 : ℝ × ℝ).2 * (p.2 : ℝ × ℝ).1 ≤ (p.2 : ℝ × ℝ).2 ∧
        (p.2 : ℝ × ℝ).2 ≤ (f (p.1 : ℝ × ℝ).2 + 1) * (p.2 : ℝ × ℝ).1}
      isCone := fun x ↦
        ⟨fun k v hk hv ↦ by
          obtain ⟨h1, h2, h3⟩ := hv
          have h2' := mul_le_mul_of_nonneg_left h2 hk.le
          have h3' := mul_le_mul_of_nonneg_left h3 hk.le
          refine ⟨mul_pos hk h1, ?_, ?_⟩
          · change _ * (k * (v : ℝ × ℝ).1) ≤ k * (v : ℝ × ℝ).2; linarith
          · change k * (v : ℝ × ℝ).2 ≤ _ * (k * (v : ℝ × ℝ).1); linarith,
        fun v w hv hw ↦ by
          obtain ⟨h1, h2, h3⟩ := hv
          obtain ⟨k1, k2, k3⟩ := hw
          refine ⟨add_pos (α := ℝ) h1 k1, ?_, ?_⟩
          · change _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1) ≤ (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2; linarith
          · change (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2 ≤ _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1); linarith⟩
      full_or_regular := fun x ↦ Or.inr ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, fun _ hv ↦ hv.1⟩
      isClosed := by
        have c1 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.2 : ℝ × ℝ) := continuous_snd_tangent
        have c2 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ f (p.1 : ℝ × ℝ).2 :=
          hf.comp (continuous_snd.comp continuous_fst_tangent)
        have hcl : IsClosed {p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) | 0 ≤ (p.2 : ℝ × ℝ).1 ∧
            f (p.1 : ℝ × ℝ).2 * (p.2 : ℝ × ℝ).1 ≤ (p.2 : ℝ × ℝ).2 ∧
              (p.2 : ℝ × ℝ).2 ≤ (f (p.1 : ℝ × ℝ).2 + 1) * (p.2 : ℝ × ℝ).1} :=
          (isClosed_le continuous_const c1.fst).inter ((isClosed_le (c2.mul c1.fst) c1.snd).inter
            (isClosed_le c1.snd ((c2.add continuous_const).mul c1.fst)))
        convert hcl using 1
        ext ⟨x, v⟩
        constructor
        · rintro (⟨h1, h2, h3⟩ | h)
          · exact ⟨h1.le, h2, h3⟩
          · obtain rfl : v = 0 := h
            exact ⟨le_rfl, (mul_zero _).le, (mul_zero _).ge⟩
        · rintro ⟨h1, h2, h3⟩
          rcases h1.eq_or_lt with h | h
          · refine Or.inr (Prod.ext h.symm ?_)
            have h2' : f (x : ℝ × ℝ).2 * (v : ℝ × ℝ).1 ≤ (v : ℝ × ℝ).2 := h2
            have h3' : (v : ℝ × ℝ).2 ≤ (f (x : ℝ × ℝ).2 + 1) * (v : ℝ × ℝ).1 := h3
            have h' : (v : ℝ × ℝ).1 = 0 := h.symm
            rw [h', mul_zero] at h2' h3'
            exact le_antisymm h3' h2'
          · exact Or.inl ⟨h, h2, h3⟩ }
  subset := fun _ h ↦ ⟨h.1, h.2.1.le, h.2.2.le⟩

/-- The bubble pair is one of them. -/
theorem bubblePair_eq : bubblePair = lowPair bubbleSlope continuous_bubbleSlope := rfl

variable {hf : Continuous f}

theorem lowPair_isMatched : (lowPair f hf).IsMatched := fun x ↦ by
  refine ⟨⟨((1 : ℝ), f (x : ℝ × ℝ).2 + 1 / 2), one_pos, ?_, ?_⟩, fun v hv w hw ↦ ?_⟩
  · change f (x : ℝ × ℝ).2 * 1 < f (x : ℝ × ℝ).2 + 1 / 2; linarith
  · change f (x : ℝ × ℝ).2 + 1 / 2 < (f (x : ℝ × ℝ).2 + 1) * 1; linarith
  · obtain ⟨h1, h2, h3⟩ := hv
    obtain ⟨k1, k2, k3⟩ := hw
    refine ⟨add_pos (α := ℝ) h1 k1, ?_, ?_⟩
    · change _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1) < (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2; linarith
    · change (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2 < _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1); linarith

theorem lowPair_chronalNeighbours : (lowPair f hf).causality.ChronalNeighbours :=
  ConePair.chronalNeighbours lowPair_isMatched.nonempty

theorem mem_lowPair {z v : ℝ × ℝ} (h : (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ (lowPair f hf).causal.withZero) :
    0 ≤ v.1 ∧ f z.2 * v.1 ≤ v.2 ∧ v.2 ≤ (f z.2 + 1) * v.1 := by
  rcases h with ⟨h1, h2, h3⟩ | h
  · exact ⟨le_of_lt h1, h2, h3⟩
  · obtain rfl : v = 0 := h
    simp

end Pair

/-! ## 2. The two coordinates -/

section Curves

variable {f : ℝ → ℝ} {hf : Continuous f} {U : Opens (ℝ × ℝ)} {p q : ℝ × ℝ}

/-- `u` does not decrease along a causal curve. -/
theorem lowPair_snd_le (h0 : ∀ u, 0 ≤ f u) (h : (lowPair f hf).causality.le U p q) : p.2 ≤ q.2 := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  refine hγ.monotoneOn_comp (φ := Prod.snd) (fun t _ ↦ contDiffAt_snd) (fun t _ v hv ↦ ?_) ⟨le_rfl, hγ.le⟩ ⟨hγ.le, le_rfl⟩ hγ.le
  rw [fderiv_snd]
  have := mem_lowPair hv
  exact (mul_nonneg (h0 _) this.1).trans this.2.1

/-- `x` does not decrease along a causal curve. -/
theorem lowPair_fst_le (h : (lowPair f hf).causality.le U p q) : p.1 ≤ q.1 := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  refine hγ.monotoneOn_comp (φ := Prod.fst) (fun t _ ↦ contDiffAt_fst) (fun t _ v hv ↦ ?_) ⟨le_rfl, hγ.le⟩ ⟨hγ.le, le_rfl⟩ hγ.le
  rw [fderiv_fst]
  exact (mem_lowPair hv).1

private theorem hasFDerivAt_delay (hf : Continuous f) (h0 : ∀ u, 0 ≤ f u) {l : ℝ} (hl : 0 < l) (z : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ delay f l z.2) ((f z.2 + l)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
  (hasDerivAt_delay hf h0 hl z.2).comp_hasFDerivAt z hasFDerivAt_snd

/-- **`x - ∫ du / (f + 1)` does not decrease along a causal curve**: one cannot go faster than the upper edge. -/
theorem lowPair_delay_le (h0 : ∀ u, 0 ≤ f u) (h : (lowPair f hf).causality.le U p q) : delay f 1 q.2 - delay f 1 p.2 ≤ q.1 - p.1 := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  have hm : MonotoneOn (fun t ↦ (γ t).1 - delay f 1 (γ t).2) (Icc a b) := by
    refine hγ.monotoneOn_comp (φ := fun z ↦ z.1 - delay f 1 z.2)
      (fun t _ ↦ contDiffAt_fst.sub ((contDiff_delay hf h0 one_pos).contDiffAt.comp (γ t) contDiffAt_snd)) fun t _ v hv ↦ ?_
    have hF : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 - delay f 1 z.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ - (f (γ t).2 + 1)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (γ t) :=
      hasFDerivAt_fst.sub (hasFDerivAt_delay hf h0 one_pos (γ t))
    rw [hF.fderiv]
    change 0 ≤ v.1 - (f (γ t).2 + 1)⁻¹ * v.2
    have h1 := h0 (γ t).2
    rw [sub_nonneg, inv_mul_le_iff₀ (by positivity)]
    exact (mem_lowPair hv).2.2
  have := hm ⟨le_rfl, hγ.le⟩ ⟨hγ.le, le_rfl⟩ hγ.le
  simp only at this
  linarith

variable {φ : ℝ ≃ₜ ℝ} (hφ : LightProfile f φ)
include hφ

/-- **Where `f` does not vanish, `φ⁻¹(u) - x` does not decrease along a causal curve**: one cannot go slower than the lower edge. -/
theorem lowPair_symm_le (h : (lowPair f hf).causality.le U p q) (hne : ∀ u ∈ Icc p.2 q.2, f u ≠ 0) :
    q.1 - p.1 ≤ φ.symm q.2 - φ.symm p.2 := by
  have h0 := hφ.nonneg
  have hpq := lowPair_snd_le h0 h
  have hx := lowPair_fst_le h
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hpq) hf.continuousOn
  have hm : 0 < f u₀ := lt_of_le_of_ne (h0 _) (hne u₀ hu₀).symm
  have hmin : ∀ u ∈ Icc p.2 q.2, f u₀ ≤ f u := fun u hu => hmin hu
  have key : ∀ l, 0 < l → f u₀ / (f u₀ + l) * (q.1 - p.1) ≤ delay f l q.2 - delay f l p.2 := by
    intro l hl
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
    have hu : ∀ t ∈ Icc a b, (γ t).2 ∈ Icc (γ a).2 (γ b).2 := fun t ht => by
      have hs : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → (γ s).2 ≤ (γ t).2 := fun s t hs ht hst =>
        lowPair_snd_le h0 (hf := hf) (U := ⊤) ⟨γ, s, t, hγ.subarc hs.1 hst ht.2 fun _ _ => trivial, rfl, rfl⟩
      exact ⟨hs a t ⟨le_rfl, hγ.le⟩ ht ht.1, hs t b ht ⟨hγ.le, le_rfl⟩ ht.2⟩
    have hM : MonotoneOn (fun t ↦ delay f l (γ t).2 - f u₀ / (f u₀ + l) * (γ t).1) (Icc a b) := by
      refine hγ.monotoneOn_comp (φ := fun z ↦ delay f l z.2 - f u₀ / (f u₀ + l) * z.1)
        (fun t _ ↦ ((contDiff_delay hf h0 hl).contDiffAt.comp (γ t) contDiffAt_snd).sub (contDiffAt_const.mul contDiffAt_fst)) fun t ht v hv ↦ ?_
      have hF : HasFDerivAt (fun z : ℝ × ℝ ↦ delay f l z.2 - f u₀ / (f u₀ + l) * z.1)
          ((f (γ t).2 + l)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ - (f u₀ / (f u₀ + l)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (γ t) :=
        (hasFDerivAt_delay hf h0 hl (γ t)).sub ((hasFDerivAt_fst (p := γ t)).const_mul _)
      rw [hF.fderiv]
      change 0 ≤ (f (γ t).2 + l)⁻¹ * v.2 - f u₀ / (f u₀ + l) * v.1
      obtain ⟨h1, h2, -⟩ := mem_lowPair hv
      have h3 := hmin _ (hu t (Ioo_subset_Icc_self ht))
      have h4 : 0 < f (γ t).2 + l := by linarith
      have h5 : f u₀ / (f u₀ + l) ≤ f (γ t).2 / (f (γ t).2 + l) := by
        rw [div_le_div_iff₀ (by positivity) h4]; nlinarith
      have h6 : f (γ t).2 / (f (γ t).2 + l) * v.1 ≤ (f (γ t).2 + l)⁻¹ * v.2 := by
        rw [div_eq_inv_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith [mul_le_mul_of_nonneg_right h5 h1]
    have := hM ⟨le_rfl, hγ.le⟩ ⟨hγ.le, le_rfl⟩ hγ.le
    simp only at this
    linarith
  have h1 := hφ.tendsto_delay_sub (φ.symm p.2) (φ.symm q.2)
  rw [φ.apply_symm_apply, φ.apply_symm_apply] at h1
  have h2 : Tendsto (fun l => f u₀ / (f u₀ + l) * (q.1 - p.1)) (𝓝[>] 0) (𝓝 (q.1 - p.1)) := by
    have hc : ContinuousAt (fun l => f u₀ / (f u₀ + l) * (q.1 - p.1)) 0 :=
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by simpa using hm.ne')).mul continuousAt_const
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [hm.ne'] using this
  exact le_of_tendsto_of_tendsto h2 h1 (by filter_upwards [self_mem_nhdsWithin] with l hl using key l hl)

/-! ## 3. The curves of the quadrant -/

/-- **From `p` to `q` if `φ⁻¹(u) - x` and `x - ∫ du / (f + 1)` do not decrease**: one causal curve, along which they do not decrease. If they increase
strictly, one time-like arc. -/
theorem lowPair_curve (hU : ∀ z : ℝ × ℝ, φ.symm p.2 - p.1 ≤ φ.symm z.2 - z.1 → φ.symm z.2 - z.1 ≤ φ.symm q.2 - q.1 →
      p.1 - delay f 1 p.2 ≤ z.1 - delay f 1 z.2 → z.1 - delay f 1 z.2 ≤ q.1 - delay f 1 q.2 → z ∈ U)
    (h1 : φ.symm p.2 - p.1 ≤ φ.symm q.2 - q.1) (h2 : p.1 - delay f 1 p.2 ≤ q.1 - delay f 1 q.2) :
    (lowPair f hf).causality.le U p q ∧ (φ.symm p.2 - p.1 < φ.symm q.2 - q.1 → p.1 - delay f 1 p.2 < q.1 - delay f 1 q.2 →
      (lowPair f hf).causality.lt U p q) := by
  have h0 := hφ.nonneg
  -- `u` does not decrease
  have hu : p.2 ≤ q.2 := by
    by_contra hc
    rw [not_le] at hc
    have h3 := hφ.delay_sub_lt one_pos (hφ.symm_mono hc)
    rw [φ.apply_symm_apply, φ.apply_symm_apply] at h3
    linarith
  rcases hu.eq_or_lt with hu | hu
  · have hpq : p = q := Prod.ext (by rw [hu] at h1 h2; linarith) hu
    subst hpq
    exact ⟨(lowPair f hf).causality.le_refl (hU p le_rfl le_rfl le_rfl le_rfl), fun h => absurd h (lt_irrefl _)⟩
  have hw := hφ.symm_mono hu
  have h3 := hφ.exists_delay_eq (a := φ.symm p.2) (b := φ.symm q.2) (X := q.1 - p.1)
    (by rw [φ.apply_symm_apply, φ.apply_symm_apply]; linarith) (by linarith)
  rw [φ.apply_symm_apply, φ.apply_symm_apply] at h3
  rcases h3 with hX | ⟨l, hl, hl1, hX⟩
  · -- along the lower edge
    refine ⟨⟨fun t => (p.1 + (t - φ.symm p.2), φ t), φ.symm p.2, φ.symm q.2, (isTimeArc_of_hasDerivAt (γ' := fun t => (1, f (φ t))) hw
      (fun t => ((hasDerivAt_id t).sub_const _ |>.const_add _).prodMk (hφ.deriv t)) (continuous_const.prodMk (hf.comp φ.continuous))
      (fun t ht => hU _ ?_ ?_ ?_ ?_) fun t _ => ?_).isLipCurve, ?_, ?_⟩, fun h => absurd hX (by linarith)⟩
    · simp only [φ.symm_apply_apply, id]; linarith
    · simp only [φ.symm_apply_apply, id]; linarith
    · have := hφ.delay_sub_le one_pos ht.1
      rw [φ.apply_symm_apply] at this
      simp only [id]; linarith
    · have := hφ.delay_sub_le one_pos ht.2
      rw [φ.apply_symm_apply] at this
      simp only [id]; linarith
    · have := h0 (φ t)
      exact Or.inl ⟨one_pos, show f (φ t) * 1 ≤ f (φ t) by linarith, show f (φ t) ≤ (f (φ t) + 1) * 1 by linarith⟩
    · simp
    · simp [← hX]
  · -- along the speed `f + l`
    have harc : ∀ S : Set (TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)),
        (∀ t, (⟨(p.1 + (delay f l t - delay f l p.2), t), ((f t + l)⁻¹, 1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ S) →
          TimeStep S (U : Set (ℝ × ℝ)) p q := by
      intro S hS
      refine ⟨fun t => (p.1 + (delay f l t - delay f l p.2), t), p.2, q.2, isTimeArc_of_hasDerivAt (γ' := fun t => ((f t + l)⁻¹, 1)) hu
        (fun t => (((hasDerivAt_delay hf h0 hl t).sub_const _).const_add _).prodMk (hasDerivAt_id t))
        ((continuous_speed_inv hf h0 hl).prodMk continuous_const) (fun t ht => hU _ ?_ ?_ ?_ ?_) fun t _ => hS t, by simp, ?_⟩
      · have := hφ.delay_sub_le hl (hφ.symm_mono.monotone ht.1)
        rw [φ.apply_symm_apply, φ.apply_symm_apply] at this
        simp only; linarith
      · have := hφ.delay_sub_le hl (hφ.symm_mono.monotone ht.2)
        rw [φ.apply_symm_apply, φ.apply_symm_apply] at this
        simp only; linarith
      · have := delay_sub_antitone hf h0 hl hl1 ht.1
        simp only; linarith
      · have := delay_sub_antitone hf h0 hl hl1 ht.2
        simp only; linarith
      · exact Prod.ext (by simp only; linarith) rfl
    constructor
    · obtain ⟨γ, a, b, hγ, ha, hb⟩ := harc (lowPair f hf).causal.withZero fun t => by
        have h4 := h0 t
        have h5 : 0 < f t + l := by positivity
        refine Or.inl ⟨inv_pos.2 h5, show f t * (f t + l)⁻¹ ≤ 1 from ?_, show 1 ≤ (f t + 1) * (f t + l)⁻¹ from ?_⟩
        · rw [mul_inv_le_iff₀ h5]; linarith
        · rw [le_mul_inv_iff₀ h5]; linarith
      exact ⟨γ, a, b, hγ.isLipCurve, ha, hb⟩
    · intro _ h7
      have hl1' : l < 1 := lt_of_le_of_ne hl1 fun e => by rw [e] at hX; linarith
      refine .single (harc _ fun t => ?_)
      have h4 := h0 t
      have h5 : 0 < f t + l := by positivity
      refine ⟨inv_pos.2 h5, show f t * (f t + l)⁻¹ < 1 from ?_, show 1 < (f t + 1) * (f t + l)⁻¹ from ?_⟩
      · rw [mul_inv_lt_iff₀ h5]; linarith
      · rw [lt_mul_inv_iff₀ h5]; linarith

/-! ## 4. The open core -/

/-- **The relations of the core do not decrease `φ⁻¹(u) - x`**, if `f` vanishes at `0` at most. For `≤` this is false: one can wait on the axis. -/
theorem lowPair_core_symm_le (hz : ∀ u, f u = 0 → u = 0) (h : (lowPair f hf).causality.core.le U p q) :
    φ.symm p.2 - p.1 ≤ φ.symm q.2 - q.1 := by
  set C := (lowPair f hf).causality
  have h0 := hφ.nonneg
  have hLc : Continuous fun z : ℝ × ℝ => φ.symm z.2 - z.1 := (φ.symm.continuous.comp continuous_snd).sub continuous_fst
  -- from above the axis
  have hup : ∀ p q : ℝ × ℝ, C.core.le ⊤ p q → 0 ≤ p.2 → φ.symm p.2 - p.1 ≤ φ.symm q.2 - q.1 := by
    intro p q h hp
    by_contra hc
    rw [not_le] at hc
    let V : Opens (ℝ × ℝ) := ⟨{z | φ.symm z.2 - z.1 < ((φ.symm p.2 - p.1) + (φ.symm q.2 - q.1)) / 2}, isOpen_lt hLc continuous_const⟩
    have hV : p ∈ C.core.Jminus ⊤ V := ⟨q, show φ.symm q.2 - q.1 < ((φ.symm p.2 - p.1) + (φ.symm q.2 - q.1)) / 2 by linarith, h⟩
    have hT : Tendsto (fun s : ℝ ↦ ((p.1, p.2 + s) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 p) := by
      have := ((by fun_prop : Continuous fun s : ℝ ↦ ((p.1, p.2 + s) : ℝ × ℝ)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have hT2 := (hLc.tendsto p).comp hT
    obtain ⟨s, ⟨⟨q', hq', hs⟩, hs2⟩, hs0⟩ := (((hT.eventually ((C.core_causallyOpen.2 ⊤ V le_top).mem_nhds hV)).and
      (hT2.eventually (lt_mem_nhds (show ((φ.symm p.2 - p.1) + (φ.symm q.2 - q.1)) / 2 < φ.symm p.2 - p.1 by linarith)))).and
        self_mem_nhdsWithin).exists
    have hs0 : 0 < s := hs0
    have hq' : φ.symm q'.2 - q'.1 < ((φ.symm p.2 - p.1) + (φ.symm q.2 - q.1)) / 2 := hq'
    have h1 := lowPair_symm_le hφ (Causality.core_le hs) fun u hu hu0 => by
      have := hz u hu0
      have := hu.1
      simp only at this
      linarith
    simp only [Function.comp_apply] at h1 hs2
    linarith
  -- from below the axis
  have hdown : ∀ p q : ℝ × ℝ, C.core.le ⊤ p q → q.2 ≤ 0 → φ.symm p.2 - p.1 ≤ φ.symm q.2 - q.1 := by
    intro p q h hq
    by_contra hc
    rw [not_le] at hc
    let V : Opens (ℝ × ℝ) := ⟨{z | ((φ.symm p.2 - p.1) + (φ.symm q.2 - q.1)) / 2 < φ.symm z.2 - z.1}, isOpen_lt continuous_const hLc⟩
    have hV : q ∈ C.core.Jplus ⊤ V := ⟨p, show ((φ.symm p.2 - p.1) + (φ.symm q.2 - q.1)) / 2 < φ.symm p.2 - p.1 by linarith, h⟩
    have hT : Tendsto (fun s : ℝ ↦ ((q.1, q.2 - s) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 q) := by
      have := ((by fun_prop : Continuous fun s : ℝ ↦ ((q.1, q.2 - s) : ℝ × ℝ)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have hT2 := (hLc.tendsto q).comp hT
    obtain ⟨s, ⟨⟨p', hp', hs⟩, hs2⟩, hs0⟩ := (((hT.eventually ((C.core_causallyOpen.1 ⊤ V le_top).mem_nhds hV)).and
      (hT2.eventually (gt_mem_nhds (show φ.symm q.2 - q.1 < ((φ.symm p.2 - p.1) + (φ.symm q.2 - q.1)) / 2 by linarith)))).and
        self_mem_nhdsWithin).exists
    have hs0 : 0 < s := hs0
    have hp' : ((φ.symm p.2 - p.1) + (φ.symm q.2 - q.1)) / 2 < φ.symm p'.2 - p'.1 := hp'
    have h1 := lowPair_symm_le hφ (Causality.core_le hs) fun u hu hu0 => by
      have := hz u hu0
      have := hu.2
      simp only at this
      linarith
    simp only [Function.comp_apply] at h1 hs2
    linarith
  -- through the axis, with steps shorter than `ε`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hch := (C.core.glues ⊤ {O | ∀ a ∈ O, ∀ b ∈ O, b.1 - a.1 ≤ ε} (fun z _ => ⟨⟨{w | |w.1 - z.1| < ε / 2},
    isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const⟩, fun a ha b hb => by
      have ha : |a.1 - z.1| < ε / 2 := ha
      have hb : |b.1 - z.1| < ε / 2 := hb
      rw [abs_lt] at ha hb
      linarith, show |z.1 - z.1| < ε / 2 by simpa using half_pos hε⟩) ⊤ le_rfl p q).1 (C.core.le_mono le_top h)
  have hmem : ∀ a b, (∃ O ∈ {O : Opens (ℝ × ℝ) | ∀ a ∈ O, ∀ b ∈ O, b.1 - a.1 ≤ ε}, C.core.le (⊤ ⊓ O) a b) → C.core.le ⊤ a b ∧ b.1 - a.1 ≤ ε := by
    rintro a b ⟨O, hO, hab⟩
    exact ⟨C.core.le_mono inf_le_left hab, hO a (C.core.le_mem_left hab).2 b (C.core.le_mem_right hab).2⟩
  suffices h : C.core.le ⊤ p q ∧ φ.symm p.2 - p.1 ≤ φ.symm q.2 - q.1 + ε from h.2
  clear h
  induction hch with
  | single h =>
    obtain ⟨h, h'⟩ := hmem _ _ h
    have := hφ.symm_mono.monotone (lowPair_snd_le h0 (Causality.core_le h))
    exact ⟨h, by linarith⟩
  | @tail b q _ h ih =>
    obtain ⟨h, h'⟩ := hmem _ _ h
    refine ⟨C.core.le_trans ih.1 h, ?_⟩
    rcases le_total 0 b.2 with hb | hb
    · linarith [hup b q h hb, ih.2]
    · have h1 := hdown p b ih.1 hb
      have h2 := hφ.symm_mono.monotone (lowPair_snd_le h0 (Causality.core_le h))
      linarith

end Curves

/-! ### The coordinates -/

/-- The quadrant `a ≥ 0`, `b ≥ 0`. -/
def quad : Set (ℝ × ℝ) := {v | 0 ≤ v.1 ∧ 0 ≤ v.2}

theorem quad_isCone : IsCone quad where
  smul _ _ hk hv := ⟨mul_nonneg hk.le hv.1, mul_nonneg hk.le hv.2⟩
  add _ _ hv hw := ⟨add_nonneg hv.1 hw.1, add_nonneg hv.2 hw.2⟩

theorem interior_quad : interior quad = {v | 0 < v.1 ∧ 0 < v.2} := by
  have : quad = Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by ext v; rfl
  rw [this, interior_prod_eq, interior_Ici]; rfl

section Core

variable {f : ℝ → ℝ} {hf : Continuous f} {U : Opens (ℝ × ℝ)} {p q : ℝ × ℝ} {φ : ℝ ≃ₜ ℝ} {B : ℝ}

/-- **The coordinates `(φ⁻¹(u) - x, x - ∫ du / (f + 1))` of the plane.** They are continuous. The first one is not differentiable where `f = 0`. -/
def lowCoord (hφ : LightProfile f φ) (hB : ∀ u, f u ≤ B) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun z := (φ.symm z.2 - z.1, z.1 - delay f 1 z.2)
  invFun v := (v.2 + delay f 1 ((hφ.gap_strictMono.orderIsoOfSurjective _ (hφ.gap_surjective hB)).symm (v.1 + v.2)),
    (hφ.gap_strictMono.orderIsoOfSurjective _ (hφ.gap_surjective hB)).symm (v.1 + v.2))
  left_inv z := by
    have h1 : φ.symm z.2 - z.1 + (z.1 - delay f 1 z.2) = hφ.gap_strictMono.orderIsoOfSurjective _ (hφ.gap_surjective hB) z.2 := by
      change _ = φ.symm z.2 - delay f 1 z.2; ring
    simp only [h1, OrderIso.symm_apply_apply]
    exact Prod.ext (by simp) rfl
  right_inv v := by
    set u := (hφ.gap_strictMono.orderIsoOfSurjective _ (hφ.gap_surjective hB)).symm (v.1 + v.2)
    have h1 : φ.symm u - delay f 1 u = v.1 + v.2 :=
      (hφ.gap_strictMono.orderIsoOfSurjective _ (hφ.gap_surjective hB)).apply_symm_apply (v.1 + v.2)
    exact Prod.ext (by simp only; linarith) (by simp)
  continuous_toFun := ((φ.symm.continuous.comp continuous_snd).sub continuous_fst).prodMk
    (continuous_fst.sub ((contDiff_delay hφ.cont hφ.nonneg one_pos).continuous.comp continuous_snd))
  continuous_invFun := by
    have h1 : Continuous fun v : ℝ × ℝ => (hφ.gap_strictMono.orderIsoOfSurjective _ (hφ.gap_surjective hB)).symm (v.1 + v.2) :=
      (OrderIso.continuous _).comp (continuous_fst.add continuous_snd)
    exact (continuous_snd.add ((contDiff_delay hφ.cont hφ.nonneg one_pos).continuous.comp h1)).prodMk h1

@[simp] theorem lowCoord_apply (hφ : LightProfile f φ) (hB : ∀ u, f u ≤ B) (z : ℝ × ℝ) :
    lowCoord hφ hB z = (φ.symm z.2 - z.1, z.1 - delay f 1 z.2) := rfl

theorem sub_mem_quad (hφ : LightProfile f φ) (hB : ∀ u, f u ≤ B) : lowCoord hφ hB q - lowCoord hφ hB p ∈ quad ↔
    φ.symm p.2 - p.1 ≤ φ.symm q.2 - q.1 ∧ p.1 - delay f 1 p.2 ≤ q.1 - delay f 1 q.2 := by
  change 0 ≤ _ - _ ∧ 0 ≤ _ - _ ↔ _
  rw [sub_nonneg, sub_nonneg]; rfl

/-- The preimage of a ball is a set of `lowPair_curve`. -/
private theorem box_convex (hφ : LightProfile f φ) (hB : ∀ u, f u ≤ B) {c : ℝ × ℝ} {ε : ℝ} (hp : lowCoord hφ hB p ∈ Metric.ball c ε)
    (hq : lowCoord hφ hB q ∈ Metric.ball c ε) (z : ℝ × ℝ) (h1 : φ.symm p.2 - p.1 ≤ φ.symm z.2 - z.1) (h2 : φ.symm z.2 - z.1 ≤ φ.symm q.2 - q.1)
    (h3 : p.1 - delay f 1 p.2 ≤ z.1 - delay f 1 z.2) (h4 : z.1 - delay f 1 z.2 ≤ q.1 - delay f 1 q.2) : lowCoord hφ hB z ∈ Metric.ball c ε := by
  rw [← ball_prod_same, mem_prod, Real.ball_eq_Ioo, Real.ball_eq_Ioo] at *
  exact ⟨⟨hp.1.1.trans_le h1, h2.trans_lt hq.1.2⟩, ⟨hp.2.1.trans_le h3, h4.trans_lt hq.2.2⟩⟩

/-- A small box around `x` in the coordinates. -/
private theorem exists_box (hφ : LightProfile f φ) (hB : ∀ u, f u ≤ B) (W : Opens (ℝ × ℝ)) {x : ℝ × ℝ} (hx : x ∈ W) :
    ∃ ε, 0 < ε ∧ (lowCoord hφ hB) ⁻¹' Metric.ball (lowCoord hφ hB x) ε ⊆ W := by
  have h : (lowCoord hφ hB).symm ⁻¹' W ∈ 𝓝 (lowCoord hφ hB x) :=
    (lowCoord hφ hB).symm.continuous.continuousAt.preimage_mem_nhds (by rw [Homeomorph.symm_apply_apply]; exact W.isOpen.mem_nhds hx)
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨ε, hε, fun z hz => ?_⟩
  have := h hz
  rwa [mem_preimage, Homeomorph.symm_apply_apply] at this

private theorem quad_zero : (0 : ℝ × ℝ) ∈ quad := ⟨le_rfl, le_rfl⟩

/-- The causality of the quadrant, carried to the plane of the `(x, u)`. -/
private def quadCausality (hφ : LightProfile f φ) (hB : ∀ u, f u ≤ B) : Causality (ℝ × ℝ) :=
  (coneCausality quad_zero quad_isCone).transport (lowCoord hφ hB).symm

private theorem quadCausality_le_iff (hφ : LightProfile f φ) (hB : ∀ u, f u ≤ B) {O : Opens (ℝ × ℝ)} {S : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    (hO : (O : Set (ℝ × ℝ)) = lowCoord hφ hB ⁻¹' S) : (quadCausality hφ hB).le O p q ↔
      p ∈ O ∧ q ∈ O ∧ lowCoord hφ hB q - lowCoord hφ hB p ∈ quad := by
  have h1 : (((lowCoord hφ hB).symm.symm.opensCongr O : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) = S := by
    rw [Homeomorph.symm_symm, coe_opensCongr, hO, (lowCoord hφ hB).image_preimage]
  refine (conePrecausality_le_iff quad_zero quad_isCone (U := (lowCoord hφ hB).symm.symm.opensCongr O) (by rw [h1]; exact hS)).trans ?_
  rw [← SetLike.mem_coe, ← SetLike.mem_coe, h1, ← SetLike.mem_coe (p := O), ← SetLike.mem_coe (p := O), hO]; rfl

private theorem quadCausality_isConstantCone (hφ : LightProfile f φ) (hB : ∀ u, f u ≤ B) :
    IsConstantCone (quadCausality hφ hB) (lowCoord hφ hB) quad := by
  intro W x hx
  obtain ⟨ε, hε, h⟩ := exists_box hφ hB W hx
  exact ⟨⟨_, Metric.isOpen_ball.preimage (lowCoord hφ hB).continuous⟩, h, Metric.mem_ball_self hε,
    fun a b => quadCausality_le_iff hφ hB (convex_ball _ ε) rfl⟩

private theorem quadCausality_openIn (hφ : LightProfile f φ) (hB : ∀ u, f u ≤ B) : (lowPair f hf).causality.OpenIn (quadCausality hφ hB) := by
  have hO := (quadCausality_isConstantCone hφ hB).causallyOpen
  refine ⟨fun U V hV => ⟨hO.1 U V hV, hO.2 U V hV⟩, fun U x y h => ?_⟩
  have h1 := ((quadCausality hφ hB).glues U {O | O ≤ U ∧ ∀ a b, (quadCausality hφ hB).le O a b → (lowPair f hf).causality.le O a b}
    (fun z hz => by
      obtain ⟨ε, hε, h⟩ := exists_box hφ hB U hz
      refine ⟨⟨_, Metric.isOpen_ball.preimage (lowCoord hφ hB).continuous⟩, ⟨h, fun a b hab => ?_⟩, Metric.mem_ball_self hε⟩
      obtain ⟨ha, hb, hq⟩ := (quadCausality_le_iff hφ hB (convex_ball _ ε) rfl).1 hab
      rw [sub_mem_quad] at hq
      exact (lowPair_curve hφ (box_convex hφ hB ha hb) hq.1 hq.2).1) U le_rfl x y).1 h
  clear h
  induction h1 with
  | single h => obtain ⟨O, ⟨h1, h2⟩, h3⟩ := h; exact Precausality.le_mono _ h1 (h2 _ _ (Precausality.le_mono _ inf_le_right h3))
  | tail _ h ih =>
    obtain ⟨O, ⟨h1, h2⟩, h3⟩ := h
    exact Precausality.le_trans _ ih (Precausality.le_mono _ h1 (h2 _ _ (Precausality.le_mono _ inf_le_right h3)))

/-- On a set which is a convex set of the coordinates, the core is the quadrant. -/
theorem lowPair_core_le_iff (hφ : LightProfile f φ) (hB : ∀ u, f u ≤ B) (hz : ∀ u, f u = 0 → u = 0) {O : Opens (ℝ × ℝ)} {S : Set (ℝ × ℝ)}
    (hS : Convex ℝ S) (hO : (O : Set (ℝ × ℝ)) = lowCoord hφ hB ⁻¹' S) : (lowPair f hf).causality.core.le O p q ↔
      p ∈ O ∧ q ∈ O ∧ lowCoord hφ hB q - lowCoord hφ hB p ∈ quad := by
  refine ⟨fun h => ⟨Precausality.le_mem_left _ h, Precausality.le_mem_right _ h, (sub_mem_quad hφ hB).2 ⟨lowPair_core_symm_le hφ hz h, ?_⟩⟩, fun h =>
    Causality.le_core (quadCausality_openIn hφ hB) ((quadCausality_le_iff hφ hB hS hO).2 h)⟩
  linarith [lowPair_delay_le hφ.nonneg (Causality.core_le h)]

/-- **The open core is a constant quadrant, in the coordinates `(φ⁻¹(u) - x, x - ∫ du / (f + 1))`.** -/
theorem lowPair_core_isConstantCone (hφ : LightProfile f φ) (hB : ∀ u, f u ≤ B) (hz : ∀ u, f u = 0 → u = 0) :
    IsConstantCone (lowPair f hf).causality.core (lowCoord hφ hB) quad := by
  intro W x hx
  obtain ⟨ε, hε, h⟩ := exists_box hφ hB W hx
  exact ⟨⟨_, Metric.isOpen_ball.preimage (lowCoord hφ hB).continuous⟩, h, Metric.mem_ball_self hε,
    fun a b => lowPair_core_le_iff hφ hB hz (convex_ball _ ε) rfl⟩

/-- **(C) holds**: on every open set, `≪` is the opening of the core. -/
theorem lowPair_chronologyCollapse (hφ : LightProfile f φ) (hB : ∀ u, f u ≤ B) (hz : ∀ u, f u = 0 → u = 0) :
    (lowPair f hf).causality.ChronologyCollapse := by
  refine Causality.chronologyCollapse_of_local lowPair_chronalNeighbours fun W x hx => ?_
  obtain ⟨ε, hε, h⟩ := exists_box hφ hB W hx
  refine ⟨⟨_, Metric.isOpen_ball.preimage (lowCoord hφ hB).continuous⟩, h, Metric.mem_ball_self hε, fun a b hab => ?_⟩
  obtain ⟨ha, hb, hq⟩ := (IsConstantCone.margin_iff fun a b => lowPair_core_le_iff hφ hB hz (convex_ball _ ε) rfl).1 hab
  rw [interior_quad] at hq
  obtain ⟨h1, h2⟩ : 0 < (φ.symm b.2 - b.1) - (φ.symm a.2 - a.1) ∧ 0 < (b.1 - delay f 1 b.2) - (a.1 - delay f 1 a.2) := hq
  exact (lowPair_curve hφ (box_convex hφ hB ha hb) (by linarith) (by linarith)).2 (by linarith) (by linarith)

/-! ## 5. The relations on the whole plane -/

/-- **The core, on the whole plane.** -/
theorem lowPair_core_le_top_iff (hφ : LightProfile f φ) (hB : ∀ u, f u ≤ B) (hz : ∀ u, f u = 0 → u = 0) :
    (lowPair f hf).causality.core.le ⊤ p q ↔
      φ.symm p.2 - p.1 ≤ φ.symm q.2 - q.1 ∧ p.1 - delay f 1 p.2 ≤ q.1 - delay f 1 q.2 := by
  rw [lowPair_core_le_iff hφ hB hz (S := univ) convex_univ (by simp), sub_mem_quad]
  simp

/-- **`≪`, on the whole plane.** -/
theorem lowPair_lt_top_iff (hφ : LightProfile f φ) (hB : ∀ u, f u ≤ B) (hz : ∀ u, f u = 0 → u = 0) :
    (lowPair f hf).causality.lt ⊤ p q ↔
      φ.symm p.2 - p.1 < φ.symm q.2 - q.1 ∧ p.1 - delay f 1 p.2 < q.1 - delay f 1 q.2 := by
  rw [lowPair_chronologyCollapse hφ hB hz, IsConstantCone.margin_iff fun a b => lowPair_core_le_iff hφ hB hz (S := univ) convex_univ (by simp),
    interior_quad]
  change _ ∧ _ ∧ 0 < (φ.symm q.2 - q.1) - (φ.symm p.2 - p.1) ∧ 0 < (q.1 - delay f 1 q.2) - (p.1 - delay f 1 p.2) ↔ _
  rw [sub_pos, sub_pos]
  simp

/-- One can wait on the axis. -/
theorem lowPair_axis (h0 : f 0 = 0) {a b : ℝ} (hab : a ≤ b) : (lowPair f hf).causality.le ⊤ (a, 0) (b, 0) := by
  rcases hab.eq_or_lt with rfl | hab
  · exact Precausality.le_refl _ trivial
  refine ⟨fun t ↦ (t, 0), a, b, (isTimeArc_of_hasDerivAt (γ' := fun _ ↦ (1, 0)) hab
    (fun t ↦ (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))) continuous_const (U := univ) (fun _ _ => trivial) fun t _ ↦
      Or.inl ⟨one_pos, ?_, ?_⟩).isLipCurve, rfl, rfl⟩
  · change f 0 * 1 ≤ 0; rw [h0, zero_mul]
  · change (0 : ℝ) ≤ (f 0 + 1) * 1; rw [h0]; norm_num

/-- **`≤`, on the whole plane**: `x - ∫ du / (f + 1)` does not decrease, and either `φ⁻¹(u) - x` does not decrease, or the axis is met, where one can
wait. -/
theorem lowPair_le_top_iff (hφ : LightProfile f φ) (hz : ∀ u, f u = 0 ↔ u = 0) : (lowPair f hf).causality.le ⊤ p q ↔
    p.1 - delay f 1 p.2 ≤ q.1 - delay f 1 q.2 ∧ (φ.symm p.2 - p.1 ≤ φ.symm q.2 - q.1 ∨ p.2 ≤ 0 ∧ 0 ≤ q.2) := by
  constructor
  · intro h
    refine ⟨by linarith [lowPair_delay_le hφ.nonneg h], ?_⟩
    by_cases h1 : p.2 ≤ 0 ∧ 0 ≤ q.2
    · exact Or.inr h1
    · refine Or.inl ?_
      have := lowPair_symm_le hφ h fun u hu hu0 => h1 (by rw [(hz u).1 hu0] at hu; exact hu)
      linarith
  · rintro ⟨h1, h2⟩
    have hc : ∀ {p q : ℝ × ℝ}, φ.symm p.2 - p.1 ≤ φ.symm q.2 - q.1 → p.1 - delay f 1 p.2 ≤ q.1 - delay f 1 q.2 →
        (lowPair f hf).causality.le ⊤ p q := fun h1 h2 => (lowPair_curve hφ (U := ⊤) (fun _ _ _ _ _ => trivial) h1 h2).1
    rcases le_total (φ.symm p.2 - p.1) (φ.symm q.2 - q.1) with h | h
    · exact hc h h1
    rcases h2 with h2 | ⟨hp, hq⟩
    · exact hc h2 h1
    have k1 := hφ.delay_sub_le one_pos (hφ.symm_mono.monotone hp)
    have k2 := hφ.delay_sub_le one_pos (hφ.symm_mono.monotone hq)
    simp only [φ.apply_symm_apply] at k1 k2
    refine Precausality.le_trans _ (y := (p.1 + (φ.symm 0 - φ.symm p.2), 0)) (hc (by simp only; linarith) (by simp only; linarith))
      (Precausality.le_trans _ (y := (q.1 - (φ.symm q.2 - φ.symm 0), 0)) (lowPair_axis ((hz 0).2 rfl) (by linarith))
        (hc (by simp only; linarith) (by simp only; linarith)))

private theorem exists_pos_of_mem_interior {S : Set (ℝ × ℝ)} {c : ℝ → ℝ × ℝ} (hc : Continuous c) (h0 : c 0 ∈ interior S) :
    ∃ s, 0 < s ∧ c s ∈ S := by
  obtain ⟨s, hs, hs0⟩ := (((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually (mem_interior_iff_mem_nhds.1 h0)
    |>.and self_mem_nhdsWithin).exists
  exact ⟨s, hs0, hs⟩

/-- **The opening to the future of `≤`, on the whole plane**: either `≪`, or the axis is crossed, or left. -/
theorem lowPair_margin_top_iff (hφ : LightProfile f φ) (hz : ∀ u, f u = 0 ↔ u = 0) : (lowPair f hf).causality.Margin ⊤ p q ↔
    p.1 - delay f 1 p.2 < q.1 - delay f 1 q.2 ∧ (φ.symm p.2 - p.1 < φ.symm q.2 - q.1 ∨ p.2 ≤ 0 ∧ 0 < q.2) := by
  have hJ : (lowPair f hf).causality.Jplus ⊤ {p} = {q | p.1 - delay f 1 p.2 ≤ q.1 - delay f 1 q.2 ∧
      (φ.symm p.2 - p.1 ≤ φ.symm q.2 - q.1 ∨ p.2 ≤ 0 ∧ 0 ≤ q.2)} := by
    ext z; rw [Precausality.mem_Jplus_singleton, lowPair_le_top_iff hφ hz]; rfl
  have hw := φ.symm.continuous
  have hd := (contDiff_delay hφ.cont hφ.nonneg one_pos).continuous
  rw [Causality.Margin, hJ]
  constructor
  · intro h
    obtain ⟨s, hs, h1, -⟩ := exists_pos_of_mem_interior (c := fun s => (q.1 - s, q.2)) (by fun_prop) (by simpa using h)
    refine ⟨by simp only at h1; linarith, or_iff_not_imp_left.2 fun hn => ?_⟩
    obtain ⟨s, hs, -, h2⟩ := exists_pos_of_mem_interior (c := fun s => (q.1, q.2 - s)) (by fun_prop) (by simpa using h)
    have h3 := hφ.symm_mono (show q.2 - s < q.2 by linarith)
    simp only at h2
    rcases h2 with h2 | ⟨h2, h4⟩
    · exact absurd (by linarith) hn
    · exact ⟨h2, by linarith⟩
  · rintro ⟨h1, h2⟩
    have o1 : IsOpen {z : ℝ × ℝ | p.1 - delay f 1 p.2 < z.1 - delay f 1 z.2} := isOpen_lt continuous_const (by fun_prop)
    rcases h2 with h2 | h2
    · exact interior_maximal (fun z hz => And.intro (le_of_lt hz.1) (Or.inl (le_of_lt hz.2)))
        (o1.inter (isOpen_lt continuous_const (by fun_prop) : IsOpen {z : ℝ × ℝ | φ.symm p.2 - p.1 < φ.symm z.2 - z.1})) ⟨h1, h2⟩
    · exact interior_maximal (fun z hz => And.intro (le_of_lt hz.1) (Or.inr ⟨h2.1, le_of_lt hz.2⟩))
        (o1.inter (isOpen_lt continuous_const (by fun_prop) : IsOpen {z : ℝ × ℝ | 0 < z.2})) ⟨h1, h2.2⟩

/-- **The opening to the past of `≤`, on the whole plane**: either `≪`, or the axis is crossed, or reached. -/
theorem lowPair_dual_margin_top_iff (hφ : LightProfile f φ) (hz : ∀ u, f u = 0 ↔ u = 0) : (lowPair f hf).causality.dual.Margin ⊤ q p ↔
    p.1 - delay f 1 p.2 < q.1 - delay f 1 q.2 ∧ (φ.symm p.2 - p.1 < φ.symm q.2 - q.1 ∨ p.2 < 0 ∧ 0 ≤ q.2) := by
  have hJ : (lowPair f hf).causality.Jminus ⊤ {q} = {p | p.1 - delay f 1 p.2 ≤ q.1 - delay f 1 q.2 ∧
      (φ.symm p.2 - p.1 ≤ φ.symm q.2 - q.1 ∨ p.2 ≤ 0 ∧ 0 ≤ q.2)} := by
    ext z; rw [Precausality.mem_Jminus_singleton, lowPair_le_top_iff hφ hz]; rfl
  have hw := φ.symm.continuous
  have hd := (contDiff_delay hφ.cont hφ.nonneg one_pos).continuous
  change p ∈ interior ((lowPair f hf).causality.Jminus ⊤ {q}) ↔ _
  rw [hJ]
  constructor
  · intro h
    obtain ⟨s, hs, h1, -⟩ := exists_pos_of_mem_interior (c := fun s => (p.1 + s, p.2)) (by fun_prop) (by simpa using h)
    refine ⟨by simp only at h1; linarith, or_iff_not_imp_left.2 fun hn => ?_⟩
    obtain ⟨s, hs, -, h2⟩ := exists_pos_of_mem_interior (c := fun s => (p.1, p.2 + s)) (by fun_prop) (by simpa using h)
    have h3 := hφ.symm_mono (show p.2 < p.2 + s by linarith)
    simp only at h2
    rcases h2 with h2 | ⟨h2, h4⟩
    · exact absurd (by linarith) hn
    · exact ⟨by linarith, h4⟩
  · rintro ⟨h1, h2⟩
    have o1 : IsOpen {z : ℝ × ℝ | z.1 - delay f 1 z.2 < q.1 - delay f 1 q.2} := isOpen_lt (by fun_prop) continuous_const
    rcases h2 with h2 | h2
    · exact interior_maximal (fun z hz => And.intro (le_of_lt hz.1) (Or.inl (le_of_lt hz.2)))
        (o1.inter (isOpen_lt (by fun_prop) continuous_const : IsOpen {z : ℝ × ℝ | φ.symm z.2 - z.1 < φ.symm q.2 - q.1})) ⟨h1, h2⟩
    · exact interior_maximal (fun z hz => And.intro (le_of_lt hz.1) (Or.inr ⟨le_of_lt hz.2, h2.2⟩))
        (o1.inter (isOpen_lt (by fun_prop) continuous_const : IsOpen {z : ℝ × ℝ | z.2 < 0})) ⟨h1, h2.1⟩

/-! ## 6. The bubble -/

/-- **(A) fails**: a point of the axis is before the later ones, and not for the core. -/
theorem lowPair_not_coreCollapse (hφ : LightProfile f φ) (hz : ∀ u, f u = 0 ↔ u = 0) : ¬ (lowPair f hf).causality.CoreCollapse := fun h => by
  have h1 := lowPair_core_symm_le hφ (fun u => (hz u).1) ((h ⊤ (0, 0) (1, 0)).2 (lowPair_axis ((hz 0).2 rfl) zero_le_one))
  simp only at h1
  linarith

/-- **The bubble**: `p` opens on `q` for `≤`, and not `p ≪ q`, if and only if `p` is not above the axis, `q` is above it, `q` is later than the upper edge
from `p`, and not earlier than the lower edge. -/
theorem lowPair_bubble_iff (hφ : LightProfile f φ) (hB : ∀ u, f u ≤ B) (hz : ∀ u, f u = 0 ↔ u = 0) :
    (lowPair f hf).causality.Margin ⊤ p q ∧ ¬ (lowPair f hf).causality.lt ⊤ p q ↔
      p.2 ≤ 0 ∧ 0 < q.2 ∧ p.1 - delay f 1 p.2 < q.1 - delay f 1 q.2 ∧ φ.symm q.2 - q.1 ≤ φ.symm p.2 - p.1 := by
  rw [lowPair_margin_top_iff hφ hz, lowPair_lt_top_iff hφ hB fun u => (hz u).1]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : ¬ φ.symm p.2 - p.1 < φ.symm q.2 - q.1 := fun h => h3 ⟨h, h1⟩
    obtain ⟨h5, h6⟩ := h2.resolve_left h4
    exact ⟨h5, h6, h1, not_lt.1 h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h3, Or.inr ⟨h1, h2⟩⟩, fun h => absurd h.1 (not_lt.2 h4)⟩

/-- **`K^±` see the bubble across the axis**: if `p` is below the axis, `q` above it, and `q` later than the upper edge from `p`, then `q ∈ K⁺(p)` and
`p ∈ K⁻(q)`, with or without `p ≪ q`. -/
theorem lowPair_mem_K (hφ : LightProfile f φ) (hB : ∀ u, f u ≤ B) (hz : ∀ u, f u = 0 ↔ u = 0) (hp : p.2 < 0) (hq : 0 < q.2)
    (h : p.1 - delay f 1 p.2 < q.1 - delay f 1 q.2) :
    q ∈ (lowPair f hf).causality.Kplus ⊤ {p} ∧ p ∈ (lowPair f hf).causality.Kminus ⊤ {q} := by
  have k1 := hφ.delay_sub_lt one_pos (hφ.symm_mono hp)
  have k2 := hφ.delay_sub_lt one_pos (hφ.symm_mono hq)
  simp only [φ.apply_symm_apply] at k1 k2
  -- two points of the axis, a little after the upper edge from `p`, and a little before the upper edge to `q`
  obtain ⟨η, hη, h1, h2, h3⟩ : ∃ η, 0 < η ∧ η < (φ.symm 0 - φ.symm p.2) - (delay f 1 0 - delay f 1 p.2) ∧
      η < (φ.symm q.2 - φ.symm 0) - (delay f 1 q.2 - delay f 1 0) ∧ η < ((q.1 - delay f 1 q.2) - (p.1 - delay f 1 p.2)) / 2 := by
    obtain ⟨η, hη, h⟩ := exists_between (lt_min (lt_min (sub_pos.2 k1) (sub_pos.2 k2)) (half_pos (sub_pos.2 h)))
    rw [lt_min_iff, lt_min_iff] at h
    exact ⟨η, hη, h.1.1, h.1.2, h.2⟩
  have hz' := fun u => (hz u).1
  refine Causality.mem_K_of_lt_le_lt (a := (p.1 + (delay f 1 0 - delay f 1 p.2) + η, 0)) (b := (q.1 - (delay f 1 q.2 - delay f 1 0) - η, 0))
    ((lowPair_lt_top_iff hφ hB hz').2 ⟨by simp only; linarith, by simp only; linarith⟩)
    (lowPair_axis ((hz 0).2 rfl) (by linarith)) ((lowPair_lt_top_iff hφ hB hz').2 ⟨by simp only; linarith, by simp only; linarith⟩)

/-- **`K⁺` does not see the bubble of a point of the axis.** -/
theorem lowPair_notMem_Kplus (hφ : LightProfile f φ) (hz : ∀ u, f u = 0 ↔ u = 0) (hp : p.2 = 0) (h : φ.symm q.2 - q.1 ≤ φ.symm p.2 - p.1) :
    q ∉ (lowPair f hf).causality.Kplus ⊤ {p} := fun hK => by
  have h1 := (lowPair_dual_margin_top_iff hφ hz).1 (Causality.margin_of_mem_Kminus (C := (lowPair f hf).causality.dual) hK)
  rcases h1.2 with h2 | h2
  · linarith
  · rw [hp] at h2; exact lt_irrefl _ h2.1

/-- **`K⁻` does not see the bubble of a point of the axis**, for the past. -/
theorem lowPair_notMem_Kminus (hφ : LightProfile f φ) (hz : ∀ u, f u = 0 ↔ u = 0) (hq : q.2 = 0) (h : φ.symm q.2 - q.1 ≤ φ.symm p.2 - p.1) :
    p ∉ (lowPair f hf).causality.Kminus ⊤ {q} := fun hK => by
  have h1 := (lowPair_margin_top_iff hφ hz).1 (Causality.margin_of_mem_Kminus hK)
  rcases h1.2 with h2 | h2
  · linarith
  · rw [hq] at h2; exact lt_irrefl _ h2.2

/-- **For `≤`, the two openings are not the same one**: a point `p` of the axis opens to the future on a `q` above the axis, later than the lower edge from `p`,
and `q` does not open to the past on `p`. -/
theorem lowPair_margin_ne_dual (hφ : LightProfile f φ) (hz : ∀ u, f u = 0 ↔ u = 0) (hp : p.2 = 0) (hq : 0 < q.2)
    (h : φ.symm q.2 - q.1 ≤ φ.symm p.2 - p.1) :
    (lowPair f hf).causality.Margin ⊤ p q ∧ ¬ (lowPair f hf).causality.dual.Margin ⊤ q p := by
  have k2 := hφ.delay_sub_lt one_pos (hφ.symm_mono hq)
  simp only [φ.apply_symm_apply] at k2
  rw [lowPair_margin_top_iff hφ hz, lowPair_dual_margin_top_iff hφ hz, hp]
  rw [hp] at h
  refine ⟨⟨by linarith, Or.inr ⟨le_rfl, hq⟩⟩, ?_⟩
  rintro ⟨-, h2 | h2⟩
  · linarith
  · exact lt_irrefl _ h2.1

/-- **For `≤`, `K⁻` is not the opening to the future**: on the lower edge from a point `p` of the axis, `p` opens on `q`, and `p ∉ K⁻(q)`. -/
theorem lowPair_Kminus_ne_margin (hφ : LightProfile f φ) (hz : ∀ u, f u = 0 ↔ u = 0) (hp : p.2 = 0) (hq : 0 < q.2)
    (h : φ.symm q.2 - q.1 = φ.symm p.2 - p.1) :
    (lowPair f hf).causality.Margin ⊤ p q ∧ p ∉ (lowPair f hf).causality.Kminus ⊤ {q} := by
  have hm := (lowPair_margin_ne_dual (hf := hf) hφ hz hp hq h.le).1
  refine ⟨hm, fun hK => ?_⟩
  have hR := ((lowPair_margin_top_iff hφ hz).1 hm).1
  have hw := φ.symm.continuous
  have hd := (contDiff_delay hφ.cont hφ.nonneg one_pos).continuous
  -- a sequence which tends to `q`, later
  have hu : Tendsto (fun n : ℕ => (q.1 + 1 / ((n : ℝ) + 1), q.2)) atTop (𝓝 q) := by
    have := (tendsto_const_nhds (x := q.1)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at this
    exact this.prodMk_nhds tendsto_const_nhds
  obtain ⟨N, -, hN⟩ := Causality.mem_Kminus_singleton.1 hK _ hu
  -- the points of the lower edge from `p`
  let c : ℝ → ℝ × ℝ := fun s => (p.1 + (φ.symm s - φ.symm 0), s)
  have hc : Continuous c := by fun_prop
  have hc0 : c 0 = p := Prod.ext (by simp [c]) hp.symm
  have hcw : Tendsto c (𝓝[>] 0) (𝓝 p) := by rw [← hc0]; exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hJ : ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ∈ (lowPair f hf).causality.Jminus ⊤ {q} := by
    have h1 : Continuous fun s => (c s).1 - delay f 1 (c s).2 := by fun_prop
    have h2 := ((h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually (gt_mem_nhds (by rw [hc0]; exact hR))
    filter_upwards [h2] with s hs
    rw [Precausality.mem_Jminus_singleton, lowPair_le_top_iff hφ hz]
    exact ⟨le_of_lt hs, Or.inl (by rw [hp] at h; simp only [c]; linarith)⟩
  obtain ⟨s, hs, hs0⟩ := (((tendsto_nhdsWithin_iff.2 ⟨hcw, hJ⟩).eventually hN).and self_mem_nhdsWithin).exists
  have hs0 : 0 < s := hs0
  have h1 := hs.2
  simp only [mem_iInter] at h1
  have h2 := h1 N le_rfl
  rw [Precausality.mem_Jminus_singleton, lowPair_le_top_iff hφ hz] at h2
  have h3 : 0 < 1 / ((N : ℝ) + 1) := by positivity
  rcases h2.2 with h4 | h4
  · rw [hp] at h; simp only [c] at h4; linarith
  · exact absurd h4.1 (not_le.2 hs0)

end Core

end Causal.Collapse
