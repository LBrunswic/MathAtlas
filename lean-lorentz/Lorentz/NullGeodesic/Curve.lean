import Lorentz.NullGeodesic.Corner
import Causal.Inextensible

/-!
# O'Neill's Proposition 10.46: a causal curve without `≪` between its ends is a null geodesic

Target T-lor-null-geodesics (`programme/roadmap.toml`; layer 3), part 2. No label is marked. The number 10.46 is
O'Neill's *Semi-Riemannian Geometry*, from memory: the repository has no copy of the statement, which is taken here
from the title of the target.

The curves are those of ETT (`Causal.Causality.CausalCurveOn U c a b`): continuous, and locally increasing for
`≤`; no velocity is assumed.

* `TimeOrientation.IsNullPregeodesicOn c a b`: **`c` is a null geodesic up to its parameter** over `[a, b]`:
  `c = γ ∘ φ` with `γ` a null future-directed geodesic over `[0, 1]` and `φ : [a, b] → [0, 1]` continuous,
  monotone (`c` may stop, so `φ` need not be injective), `φ(a) = 0`, `φ(b) = 1`.
* `TimeOrientation.isNullPregeodesicOn_of_not_lt`: **Proposition 10.46**. A causal curve of the open set `U` from
  `x` to `y ≠ x`, not `x ≪_U y`, is one. `TimeOrientation.eqOn_or_isNullPregeodesicOn_of_not_lt`: for `x = y`
  too, the curve is constant or a null geodesic that comes back to its starting point.
* `TimeOrientation.lt_of_not_isNullPregeodesicOn`: the contrapositive, in every open set that contains the
  curve: so the timelike curve from `x` to `y` can be taken arbitrarily near `c`.
* `TimeOrientation.exists_isNullGeodesicOn_of_le_of_not_lt`: `x ≤_U y`, `x ≠ y`, not `x ≪_U y` give a null
  geodesic of `U` from `x` to `y`.
* `Metric.IsConvexNormal.eqOn_or_isNullPregeodesicOn`: the local step, in a convex set.
* `TimeOrientation.IsNullPregeodesicOn.trans`: two consecutive pieces make one, or give `≪`.

**Proof.** In a convex `V`, the points of `c` between `x` and `y` are on the geodesic from `x` to `y`
(`Corner`), and the parameter is read off `w x (c t)`. The segment is cut by a Lebesgue number, and two
consecutive pieces are joined at `z` by the geodesic of `z`: their velocities there are proportional, else the
corner gives `≪_U`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `g` of class C², `M` of class C³, Hausdorff | ✓ carried |
| `E` finite-dimensional | ✓ carried |
| `c` piecewise C¹ | ⚠ weakened: continuous, locally `≤`-increasing |
| `M` connected, second countable, causal | ⚠ weakened: not used |

## SCOPE (disclosed)

* `c` itself need not be differentiable (`Lorentz.stopping_null_curve`, `NullGeodesic/Examples.lean`); `γ` is.
* The converse is false and not claimed: the ends of a null geodesic may be in the relation `≪`.
* `γ` and `φ` are for a compact segment `[a, b]`; no single `γ` is built for a curve over an open interval.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace TimeOrientation

variable {g : Metric E M} {τ : TimeOrientation g} {c : ℝ → M} {a b d : ℝ}

variable (τ) in
/-- `c` is, over `[a, b]` and **up to its parameter, a null future-directed geodesic**: `c = γ ∘ φ`, with `φ`
continuous and monotone from `[a, b]` onto `[0, 1]`. -/
def IsNullPregeodesicOn (c : ℝ → M) (a b : ℝ) : Prop :=
  ∃ (γ : ℝ → M) (φ : ℝ → ℝ), τ.IsNullGeodesicOn γ (Icc 0 1) ∧ ContinuousOn φ (Icc a b) ∧
    MonotoneOn φ (Icc a b) ∧ φ a = 0 ∧ φ b = 1 ∧ ∀ t ∈ Icc a b, c t = γ (φ t)

/-- `φ` maps `[a, b]` onto `[0, 1]`. -/
theorem image_Icc_of_monotoneOn {φ : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn φ (Icc a b))
    (hm : MonotoneOn φ (Icc a b)) (h0 : φ a = 0) (h1 : φ b = 1) : φ '' Icc a b = Icc 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨h0 ▸ hm (left_mem_Icc.2 hab) ht ht.1, h1 ▸ hm ht (right_mem_Icc.2 hab) ht.2⟩
  · have := intermediate_value_Icc hab hc
    rwa [h0, h1] at this

/-- A null geodesic up to its parameter has the image of its geodesic. -/
theorem IsNullPregeodesicOn.exists_image_eq (hab : a ≤ b) (h : τ.IsNullPregeodesicOn c a b) :
    ∃ γ : ℝ → M, τ.IsNullGeodesicOn γ (Icc 0 1) ∧ γ 0 = c a ∧ γ 1 = c b ∧ γ '' Icc 0 1 = c '' Icc a b := by
  obtain ⟨γ, φ, hγ, hφ, hm, h0, h1, hc⟩ := h
  refine ⟨γ, hγ, ?_, ?_, ?_⟩
  · rw [hc a (left_mem_Icc.2 hab), h0]
  · rw [hc b (right_mem_Icc.2 hab), h1]
  · rw [← image_Icc_of_monotoneOn hab hφ hm h0 h1, image_image]
    exact image_congr fun t ht ↦ (hc t ht).symm

end TimeOrientation

section Finite

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M]

namespace Metric

variable {g : Metric E M} {τ : TimeOrientation g} {m : ℕ∞ω} {V : Opens M}
  {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x} {c : ℝ → M} {a b : ℝ}

/-- **The local step**: in a convex set `V`, a causal curve over `[a, b]`, not `c(a) ≪_V c(b)`, is constant or,
up to its parameter, the null geodesic from `c(a)` to `c(b)`. -/
theorem IsConvexNormal.eqOn_or_isNullPregeodesicOn (hm : m ≠ 0) (h : g.IsConvexNormal m V w)
    (hg : g.IsCkMetric 2) (hab : a ≤ b) (hc : τ.causality.CausalCurveOn V c a b)
    (hn : ¬ τ.causality.lt V (c a) (c b)) :
    (∀ t ∈ Icc a b, c t = c a) ∨ τ.IsNullPregeodesicOn c a b := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have hle := hc.le_of_le le_rfl hab le_rfl
  have hxV := hc.mem a ha
  have hyV := hc.mem b hb
  rcases eq_or_ne (c b) (c a) with hne | hne
  · exact .inl fun t ht ↦ h.eq_of_le_of_le hm hg (hne ▸ hc.le_of_le ht.1 ht.2 le_rfl)
      (hc.le_of_le le_rfl ht.1 ht.2)
  refine .inr ?_
  set v : TangentSpace 𝓘(ℝ, E) (c a) := w (c a) (c b) with hv
  have hvc : τ.IsFutureCausal v := ((h.le_iff hm hg hxV hyV).1 hle).resolve_left hne
  have hvn : τ.IsFutureNull v := hvc.isFutureNull fun h1 ↦ hn ((h.lt_iff hm hg hxV hyV).2 h1)
  obtain ⟨hγ, hγ0, hγ1⟩ := h.isGeodesicOn hg hxV hyV
  have harc := h.isArc_of_le hm hg hle hne
  set γ : ℝ → M := fun t ↦ g.exp ⟨c a, t • v⟩ with hγdef
  have hcurve : τ.causality.CausalCurveOn V γ 0 1 := harc.causalCurveOn
  have hnull : τ.IsNullGeodesicOn γ (Icc 0 1) :=
    hγ.isNullGeodesicOn (hg.of_le (by norm_num)) ordConnected_Icc (s := 0) (by simp)
      ((TimeOrientation.isFutureNull_congr
        (isGeodesicOn_exp_smul hg (h.exp_eq _ hxV _ hyV).1).2.2).2 hvn)
  -- the parameter is a linear function of `w (c a) (c t)`
  obtain ⟨l, hl⟩ : ∃ l : E →L[ℝ] ℝ, l v = 1 := SeparatingDual.exists_eq_one (R := ℝ) (V := E) hvc.1.1
  have hpt : ∀ t ∈ Icc a b, l (w (c a) (c t)) ∈ Icc (0 : ℝ) 1 ∧ c t = γ (l (w (c a) (c t))) := fun t ht ↦ by
    obtain ⟨s, hs, h1⟩ := h.exists_eq_exp_of_not_lt hm hg (hc.le_of_le le_rfl ht.1 ht.2)
      (hc.le_of_le ht.1 ht.2 le_rfl) hn
    have h2 : l (w (c a) (c t)) = s := by
      have h3 := h.smul hg hxV hyV hs
      rw [← h1] at h3
      have h4 : l (s • v) = s := by
        have h5 : l (s • v) = s • l v := l.map_smul s v
        rw [h5, hl, smul_eq_mul, mul_one]
      exact (congrArg (fun q : E ↦ l q) h3).trans h4
    rw [h2]
    exact ⟨hs, h1⟩
  have hcc : ContinuousOn c (Icc a b) := hc.continuousOn τ.causality.isRelFamily_le
  refine ⟨γ, fun t ↦ l (w (c a) (c t)), hnull, ?_, ?_, ?_, ?_, fun t ht ↦ (hpt t ht).2⟩
  · exact l.continuous.comp_continuousOn
      ((h.contMDiffOn_right hxV).continuousOn.comp hcc fun t ht ↦ hc.mem t ht)
  · intro s hs t ht hst
    by_contra h1
    push Not at h1
    have h2 := hcurve.le_of_le (hpt t ht).1.1 h1.le (hpt s hs).1.2
    rw [← (hpt t ht).2, ← (hpt s hs).2] at h2
    have h3 := h.eq_of_le_of_le hm hg h2 (hc.le_of_le hs.1 hst ht.2)
    simp only [h3, lt_self_iff_false] at h1
  · have h1 : (w (c a) (c a) : E) = 0 := h.self hxV
    exact (congrArg (fun q : E ↦ l q) h1).trans l.map_zero
  · exact hl

end Metric

namespace TimeOrientation

variable {g : Metric E M} {τ : TimeOrientation g} {c : ℝ → M} {a b d : ℝ} {U : Opens M}

/-- **Two consecutive pieces make one null geodesic, or give `≪`.** -/
theorem IsNullPregeodesicOn.trans (hg : g.IsCkMetric 2) (hab : a ≤ b) (hbd : b ≤ d)
    (hU : ∀ t ∈ Icc a d, c t ∈ U) (h₁ : τ.IsNullPregeodesicOn c a b) (h₂ : τ.IsNullPregeodesicOn c b d)
    (hn : ¬ τ.causality.lt U (c a) (c d)) : τ.IsNullPregeodesicOn c a d := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  obtain ⟨γ₁, φ₁, hγ₁, hc₁, hm₁, h10, h11, e₁⟩ := h₁
  obtain ⟨γ₂, φ₂, hγ₂, hc₂, hm₂, h20, h21, e₂⟩ := h₂
  have i₁ := image_Icc_of_monotoneOn hab hc₁ hm₁ h10 h11
  have i₂ := image_Icc_of_monotoneOn hbd hc₂ hm₂ h20 h21
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have hb' : b ∈ Icc b d := left_mem_Icc.2 hbd
  have hd : d ∈ Icc b d := right_mem_Icc.2 hbd
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hz₁ : γ₁ 1 = c b := by rw [e₁ b hb, h11]
  have hz₂ : γ₂ 0 = c b := by rw [e₂ b hb', h20]
  have hU₁ : MapsTo γ₁ (Icc 0 1) U := by
    rw [← i₁]; rintro _ ⟨t, ht, rfl⟩
    rw [← e₁ t ht]; exact hU t ⟨ht.1, ht.2.trans hbd⟩
  have hU₂ : MapsTo γ₂ (Icc 0 1) U := by
    rw [← i₂]; rintro _ ⟨t, ht, rfl⟩
    rw [← e₂ t ht]; exact hU t ⟨hab.trans ht.1, ht.2⟩
  -- no corner
  obtain ⟨l, hl, hlv⟩ : ∃ l : ℝ, 0 < l ∧
      (⟨γ₂ 0, Metric.velocityOn γ₂ (Icc 0 1) 0⟩ : TangentBundle 𝓘(ℝ, E) M) =
        ⟨γ₁ 1, l • Metric.velocityOn γ₁ (Icc 0 1) 1⟩ := by
    by_contra h1
    push Not at h1
    refine hn ?_
    have h2 := lt_of_corner hg hγ₁.1 hγ₂.1 hU₁ hU₂ (hz₁.trans hz₂.symm) (hγ₁.2 1 h1m).1 (hγ₂.2 0 h0m).1 h1
    rwa [← h10, ← e₁ a ha, ← h21, ← e₂ d hd] at h2
  have hoc : (Icc (0 : ℝ) 1).OrdConnected := ordConnected_Icc
  have hu := uniqueDiffOn_Icc_zero_one
  obtain ⟨z, hz⟩ : ∃ z, z = γ₁ 1 := ⟨_, rfl⟩
  set p : TangentSpace 𝓘(ℝ, E) (γ₁ 1) := Metric.velocityOn (E := E) γ₁ (Icc 0 1) 1 with hp
  -- both pieces by the exponential map at the junction
  have k₁ : ∀ t ∈ Icc (0 : ℝ) 1, (⟨γ₁ 1, (t - 1) • p⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain ∧
      g.exp ⟨γ₁ 1, (t - 1) • p⟩ = γ₁ t := fun t ht ↦ hγ₁.1.exp_sub_smul hg hoc hu h1m ht
  have k₂ : ∀ t ∈ Icc (0 : ℝ) 1, (⟨γ₁ 1, (t * l) • p⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain ∧
      g.exp ⟨γ₁ 1, (t * l) • p⟩ = γ₂ t := fun t ht ↦ by
    have h1 := hγ₂.1.exp_sub_smul hg hoc hu h0m ht
    rw [sub_zero] at h1
    obtain ⟨h2, h3⟩ := TotalSpace.mk.inj hlv
    have h4 : (⟨γ₂ 0, t • Metric.velocityOn γ₂ (Icc 0 1) 0⟩ : TangentBundle 𝓘(ℝ, E) M) =
        ⟨γ₁ 1, (t * l) • p⟩ :=
      tangentBundle_mk_eq (E := E) h2 ((congrArg (fun q : E ↦ t • q) (eq_of_heq h3)).trans
        (smul_smul t l (p : E)))
    rwa [h4] at h1
  have hl1 : 0 < 1 + l := by linarith
  obtain ⟨hγ, hγv⟩ := Metric.isGeodesicOn_exp_join hg hl (p := p)
    (by have := (k₁ 0 h0m).1; rwa [zero_sub] at this)
    (by have := (k₂ 1 h1m).1; rwa [one_mul] at this)
  have hsm : (1 + l)⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨(inv_pos.2 hl1).le, inv_le_one_of_one_le₀ (by linarith)⟩
  refine ⟨_, fun t ↦ (1 + l)⁻¹ * (φ₁ (min t b) + l * φ₂ (max t b)),
    hγ.isNullGeodesicOn (hg.of_le (by norm_num)) hoc hsm
      ((isFutureNull_congr hγv).2 ((hγ₁.2 1 h1m).smul hl1)), ?_, ?_, ?_, ?_, fun t ht ↦ ?_⟩
  · have m₁ : MapsTo (fun t ↦ min t b) (Icc a d) (Icc a b) := fun t ht ↦ ⟨le_min ht.1 hab, min_le_right _ _⟩
    have m₂ : MapsTo (fun t ↦ max t b) (Icc a d) (Icc b d) := fun t ht ↦ ⟨le_max_right _ _, max_le ht.2 hbd⟩
    exact continuousOn_const.mul ((hc₁.comp (by fun_prop) m₁).add
      (continuousOn_const.mul (hc₂.comp (by fun_prop) m₂)))
  · intro s hs t ht hst
    have h1 := hm₁ (a := min s b) (b := min t b) ⟨le_min hs.1 hab, min_le_right _ _⟩
      ⟨le_min ht.1 hab, min_le_right _ _⟩ (min_le_min_right _ hst)
    have h2 := hm₂ (a := max s b) (b := max t b) ⟨le_max_right _ _, max_le hs.2 hbd⟩
      ⟨le_max_right _ _, max_le ht.2 hbd⟩ (max_le_max_right _ hst)
    have h3 := mul_le_mul_of_nonneg_left h2 hl.le
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hl1).le
  · simp only [min_eq_left hab, max_eq_right hab, h10, h20]; ring
  · simp only [min_eq_right hbd, max_eq_left hbd, h11, h21]; field_simp
  · have h1 : (1 + l) * ((1 + l)⁻¹ * (φ₁ (min t b) + l * φ₂ (max t b))) + -1 =
        φ₁ (min t b) + l * φ₂ (max t b) - 1 := by
      rw [mul_inv_cancel_left₀ hl1.ne']; ring
    simp only [h1]
    rcases le_total t b with h2 | h2
    · have htm : t ∈ Icc a b := ⟨ht.1, h2⟩
      rw [min_eq_left h2, max_eq_right h2, h20, mul_zero, add_zero,
        (k₁ _ (i₁ ▸ mem_image_of_mem φ₁ htm)).2, e₁ t htm]
    · have htm : t ∈ Icc b d := ⟨h2, ht.2⟩
      rw [min_eq_right h2, max_eq_left h2, h11, add_sub_cancel_left, mul_comm l,
        (k₂ _ (i₂ ▸ mem_image_of_mem φ₂ htm)).2, e₂ t htm]

/-- « Constant or null geodesic » for two consecutive pieces. -/
theorem eqOn_or_isNullPregeodesicOn_trans (hg : g.IsCkMetric 2) (hab : a ≤ b) (hbd : b ≤ d)
    (hU : ∀ t ∈ Icc a d, c t ∈ U) (h₁ : (∀ t ∈ Icc a b, c t = c a) ∨ τ.IsNullPregeodesicOn c a b)
    (h₂ : (∀ t ∈ Icc b d, c t = c b) ∨ τ.IsNullPregeodesicOn c b d)
    (hn : ¬ τ.causality.lt U (c a) (c d)) :
    (∀ t ∈ Icc a d, c t = c a) ∨ τ.IsNullPregeodesicOn c a d := by
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have m₁ : MapsTo (fun t ↦ min t b) (Icc a d) (Icc a b) := fun t ht ↦ ⟨le_min ht.1 hab, min_le_right _ _⟩
  have m₂ : MapsTo (fun t ↦ max t b) (Icc a d) (Icc b d) := fun t ht ↦ ⟨le_max_right _ _, max_le ht.2 hbd⟩
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · refine .inl fun t ht ↦ ?_
    rcases le_total t b with h | h
    · exact h₁ t ⟨ht.1, h⟩
    · rw [h₂ t ⟨h, ht.2⟩, h₁ b hb]
  · obtain ⟨γ, φ, hγ, hc, hm, h0, h1, e⟩ := h₂
    refine .inr ⟨γ, fun t ↦ φ (max t b), hγ, hc.comp (by fun_prop) m₂,
      fun s hs t ht hst ↦ hm (m₂ hs) (m₂ ht) (max_le_max_right _ hst), ?_, ?_, fun t ht ↦ ?_⟩
    · simp only [max_eq_right hab, h0]
    · simp only [max_eq_left hbd, h1]
    · rw [← e _ (m₂ ht)]
      beta_reduce
      rcases le_total t b with h | h
      · rw [max_eq_right h, h₁ t ⟨ht.1, h⟩, h₁ b hb]
      · rw [max_eq_left h]
  · obtain ⟨γ, φ, hγ, hc, hm, h0, h1, e⟩ := h₁
    refine .inr ⟨γ, fun t ↦ φ (min t b), hγ, hc.comp (by fun_prop) m₁,
      fun s hs t ht hst ↦ hm (m₁ hs) (m₁ ht) (min_le_min_right _ hst), ?_, ?_, fun t ht ↦ ?_⟩
    · simp only [min_eq_left hab, h0]
    · simp only [min_eq_right hbd, h1]
    · rw [← e _ (m₁ ht)]
      beta_reduce
      rcases le_total t b with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, h₂ t ⟨h, ht.2⟩]
  · exact .inr (h₁.trans hg hab hbd hU h₂ hn)

/-- **O'Neill's Proposition 10.46, for the causal curves of ETT**: a causal curve of the open set `U` over
`[a, b]`, not `c(a) ≪_U c(b)`, is constant or, up to its parameter, a null future-directed geodesic. -/
theorem eqOn_or_isNullPregeodesicOn_of_not_lt (hg : g.IsCkMetric 2) (hab : a ≤ b)
    (hc : τ.causality.CausalCurveOn U c a b) (hn : ¬ τ.causality.lt U (c a) (c b)) :
    (∀ t ∈ Icc a b, c t = c a) ∨ τ.IsNullPregeodesicOn c a b := by
  -- no two points of the curve are in the relation `≪_U`
  have hn' : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ¬ τ.causality.lt U (c s) (c t) := fun s t hs hst ht h ↦
    hn ((hg.pushUp_iff τ U).1 ((hg.pushUp_iff τ U).2 (hc.le_of_le le_rfl hs (hst.trans ht)) h)
      (hc.le_of_le (hs.trans hst) ht le_rfl))
  -- the local step
  have hloc : ∀ r : Icc a b, ∃ l u, l < r.1 ∧ r.1 < u ∧ ∀ s t, a ≤ s → s ≤ t → t ≤ b → l < s → t < u →
      (∀ q ∈ Icc s t, c q = c s) ∨ τ.IsNullPregeodesicOn c s t := by
    rintro ⟨r, hr⟩
    obtain ⟨V, hVU, hrV, -, w, hw⟩ := Metric.exists_isConvexNormal (m := 1) one_ne_zero (n := 2) (k := 3)
      (by norm_num) (by norm_num) hg (x₀ := c r) (U.isOpen.mem_nhds (hc.mem r hr))
    let V₀ : Opens M := ⟨V, hw.isOpen⟩
    have hw₀ : g.IsConvexNormal ((1 : ℕ∞) : ℕ∞ω) (V₀ : Set M) w := hw
    have hVU₀ : V₀ ≤ U := hVU
    have h1 := (hc.continuousOn τ.causality.isRelFamily_le) r hr (hw.isOpen.mem_nhds hrV)
    obtain ⟨ε, hε, h2⟩ := _root_.Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨r - ε, r + ε, by linarith, by linarith, fun s t hs hst ht hls htu ↦ ?_⟩
    have h3 : ∀ q ∈ Icc s t, c q ∈ V₀ := fun q hq ↦ h2 ⟨by
      rw [_root_.Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hq.1], by linarith [hq.2]⟩, hs.trans hq.1, hq.2.trans ht⟩
    exact hw₀.eqOn_or_isNullPregeodesicOn (by simp) hg hst (Causal.CurveOn.restrict hc hs ht hVU₀ h3)
      fun h4 ↦ hn' s t hs hst ht (τ.causality.lt_mono hVU₀ h4)
  choose l u hl hu hrel using hloc
  obtain ⟨t, ht0, hmono, ⟨N, hN⟩, htmem, ht⟩ := Causal.exists_subdivision_Icc hab
    (O := fun r : Icc a b ↦ Ioo (l r) (u r)) (fun _ ↦ isOpen_Ioo)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hl ⟨x, hx⟩, hu ⟨x, hx⟩⟩)
  have hind : ∀ n, (∀ q ∈ Icc a (t n), c q = c a) ∨ τ.IsNullPregeodesicOn c a (t n) := by
    intro n
    induction n with
    | zero =>
      refine .inl fun q hq ↦ ?_
      rw [ht0] at hq
      rw [le_antisymm hq.2 hq.1]
    | succ n ih =>
      have h1 := hmono (Nat.le_succ n)
      obtain ⟨r, hr⟩ := ht n
      exact eqOn_or_isNullPregeodesicOn_trans hg (htmem n).1 h1
        (fun q hq ↦ hc.mem q ⟨hq.1, hq.2.trans (htmem (n + 1)).2⟩) ih
        (hrel r _ _ (htmem n).1 h1 (htmem (n + 1)).2 (hr (left_mem_Icc.2 h1)).1 (hr (right_mem_Icc.2 h1)).2)
        (hn' _ _ le_rfl (htmem (n + 1)).1 (htmem (n + 1)).2)
  have h := hind N
  rwa [hN N le_rfl] at h

/-- **O'Neill's Proposition 10.46**: if `x ≤_U y`, `x ≠ y`, and not `x ≪_U y`, every causal curve of `U` from `x`
to `y` is, up to its parameter, a null geodesic. -/
theorem isNullPregeodesicOn_of_not_lt (hg : g.IsCkMetric 2) (hab : a ≤ b)
    (hc : τ.causality.CausalCurveOn U c a b) (hne : c a ≠ c b) (hn : ¬ τ.causality.lt U (c a) (c b)) :
    τ.IsNullPregeodesicOn c a b :=
  (eqOn_or_isNullPregeodesicOn_of_not_lt hg hab hc hn).resolve_left fun h ↦
    hne (h b (right_mem_Icc.2 hab)).symm

/-- **The contrapositive, near the curve**: a causal curve that is neither constant nor a null geodesic up to its
parameter has its ends in the relation `≪_N`, for every open `N` that contains it, however thin. -/
theorem lt_of_not_isNullPregeodesicOn (hg : g.IsCkMetric 2) (hab : a ≤ b)
    (hc : τ.causality.CausalCurveOn U c a b) (hne : ∃ t ∈ Icc a b, c t ≠ c a)
    (hn : ¬ τ.IsNullPregeodesicOn c a b) {N : Opens M} (hN : ∀ t ∈ Icc a b, c t ∈ N) :
    τ.causality.lt N (c a) (c b) := by
  by_contra h
  have hc' : τ.causality.CausalCurveOn (N ⊓ U) c a b :=
    Causal.CurveOn.restrict hc le_rfl le_rfl inf_le_right fun t ht ↦ ⟨hN t ht, hc.mem t ht⟩
  rcases eqOn_or_isNullPregeodesicOn_of_not_lt hg hab hc'
    (fun h1 ↦ h (τ.causality.lt_mono inf_le_left h1)) with h1 | h1
  · obtain ⟨t, ht, h2⟩ := hne
    exact h2 (h1 t ht)
  · exact hn h1

/-- **Points in the relation `≤_U` and not `≪_U` are joined by a null geodesic of `U`.** -/
theorem exists_isNullGeodesicOn_of_le_of_not_lt (hg : g.IsCkMetric 2) {x y : M}
    (hxy : τ.causality.le U x y) (hne : x ≠ y) (hn : ¬ τ.causality.lt U x y) :
    ∃ γ : ℝ → M, τ.IsNullGeodesicOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) U ∧ γ 0 = x ∧ γ 1 = y := by
  obtain ⟨c, hc, rfl, rfl⟩ := (τ.causality_causallyArcConnected U le_top x y).1.1 hxy
  obtain ⟨γ, hγ, h0, h1, him⟩ :=
    (isNullPregeodesicOn_of_not_lt hg zero_le_one hc hne hn).exists_image_eq zero_le_one
  refine ⟨γ, hγ, ?_, h0, h1⟩
  rw [mapsTo_iff_image_subset, him]
  rintro _ ⟨t, ht, rfl⟩
  exact hc.mem t ht

end TimeOrientation

end Finite

end Lorentz
