import Causal.Model.MarginCones
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The metric with a causal bubble of the notes is not causally open

The example `ex:bubble` of `lectures/ett`, for the theory with one relation (`Causal.Margin`). No paper label is certified.

> On $\R^2$ with coordinates $(u,x)$, Chruściel and Grant consider, for $0<\alpha<1$, $g=-\bigl(du+(1-\abs u^{\alpha})\,dx\bigr)^2+dx^2$, the future
> being the side of $\partial_u$. […] A vector $(u',x')\neq0$ is in $C_g$ if and only if $u'+(1-\abs u^\alpha)x'\geq\abs{x'}$, and in $\Omega_g$ if the
> inequality is strict.

## What is proved

* `holderPair α`: the cone pair of these cones. `mem_causal_iff_form`, `mem_timelike_iff_form`: they are the cones `C_g` and `Ω_g` of
  `def:metric`, for the bilinear form of `g` and the time orientation `∂_u`.
* **`holderPair_not_causallyOpenFuture`**, for `0 < α < 1`: in the strip `|u| < 1`, the future of a small open set around the origin is not open. It
  contains the event `(u, x) = (0, 1)`, by the axis, and no event `(-s, 1)`, `s > 0`: below the axis, `-|u|^{1-α}/(1-α) - x` does not decrease along the
  causal curves.
* **`holderPair_margin_facts`**: this spacetime is tarentin and in the classical case, and it is **not causally open**, so not plain.

So for this metric the property which fails is `CausallyOpen`. This is not so for every metric with a bubble: see `Causal.Model.MarginBubble`.

## Hypothesis checklist

| the notes | here |
|---|---|
| `0 < α < 1` | ✓ for the failure; `0 < α` in the definition |
| the metric `g`, the time orientation `∂_u` | `form`, and the vector `(1, 0)` |

## SCOPE (disclosed)

* The package has no metrics. The causality of `g` in `lean-lorentz` is that of the same cones (`Lorentz.CausalBubble.causality_eq_coneCausality`).
* The past is not treated. By hand, `(u, x) ↦ (-u, -x)` reverses the time, so the pasts of the open sets are not all open either.
* For `α ≥ 1` the metric is locally Lipschitz, and it has push-up (`lean-lorentz`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal.MarginBubbleMetric

/-- `u' + (1 - |u|^α) x'`, for the vector `v = (u', x')` at the point `z = (u, x)`. -/
def height (α : ℝ) (z v : ℝ × ℝ) : ℝ := v.1 + (1 - |z.1| ^ α) * v.2

theorem continuous_height {α : ℝ} (hα : 0 < α) :
    Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ height α (p.1 : ℝ × ℝ) (p.2 : ℝ × ℝ) := by
  have c1 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.2 : ℝ × ℝ) := continuous_snd_tangent
  have c2 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ |(p.1 : ℝ × ℝ).1| ^ α :=
    (continuous_fst.comp (continuous_fst_tangent (V := ℝ × ℝ))).abs.rpow_const fun _ => Or.inr hα.le
  exact c1.fst.add ((continuous_const.sub c2).mul c1.snd)

theorem height_smul (α k : ℝ) (z v : ℝ × ℝ) : height α z (k • v) = k * height α z v := by
  simp only [height, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem height_add (α : ℝ) (z v w : ℝ × ℝ) : height α z (v + w) = height α z v + height α z w := by
  simp only [height, Prod.fst_add, Prod.snd_add]; ring

/-- A vector of the closed cone with height `0` is `0`. -/
theorem eq_zero_of_height {α : ℝ} {z v : ℝ × ℝ} (h : |v.2| ≤ height α z v) (h0 : height α z v ≤ 0) : v = 0 := by
  have h2 : v.2 = 0 := abs_nonpos_iff.1 (h.trans h0)
  have h1 : v.1 = height α z v := by simp [height, h2]
  exact Prod.ext (by have := (abs_nonneg _).trans h; simpa [h1] using le_antisymm h0 this) h2

theorem isCone_lt (α : ℝ) (z : ℝ × ℝ) : IsCone {v : ℝ × ℝ | |v.2| < height α z v} where
  smul k v hk hv := by
    change |k * v.2| < height α z (k • v)
    rw [height_smul, abs_mul, abs_of_pos hk]; exact mul_lt_mul_of_pos_left hv hk
  add v w hv hw := by
    change |v.2 + w.2| < height α z (v + w)
    rw [height_add]; exact (abs_add_le _ _).trans_lt (add_lt_add hv hw)

theorem isCone_le (α : ℝ) (z : ℝ × ℝ) : IsCone {v : ℝ × ℝ | v ≠ 0 ∧ |v.2| ≤ height α z v} where
  smul k v hk hv := by
    refine ⟨smul_ne_zero hk.ne' hv.1, ?_⟩
    change |k * v.2| ≤ height α z (k • v)
    rw [height_smul, abs_mul, abs_of_pos hk]; exact mul_le_mul_of_nonneg_left hv.2 hk.le
  add v w hv hw := by
    have hw' : |w.2| ≤ height α z w := hw.2
    refine ⟨fun h => hv.1 (eq_zero_of_height hv.2 ?_), ?_⟩
    · have h1 := height_add α z v w
      rw [h] at h1
      have h2 : height α z 0 = 0 := by simp [height]
      linarith [(abs_nonneg _).trans hw']
    · change |v.2 + w.2| ≤ height α z (v + w)
      rw [height_add]; exact (abs_add_le _ _).trans (add_le_add hv.2 hw')

/-- **The cones of `ex:bubble`**: `|x'| ≤ u' + (1 - |u|^α) x'`, and `<` for the open ones. -/
def holderPair (α : ℝ) (hα : 0 < α) : ConePair (ℝ × ℝ) (ℝ × ℝ) where
  timelike :=
    { carrier := {p | |(p.2 : ℝ × ℝ).2| < height α (p.1 : ℝ × ℝ) (p.2 : ℝ × ℝ)}
      isCone := fun x ↦ isCone_lt α x
      isOpen := isOpen_lt (continuous_snd_tangent (V := ℝ × ℝ)).snd.abs (continuous_height hα) }
  causal :=
    { carrier := {p | (p.2 : ℝ × ℝ) ≠ 0 ∧ |(p.2 : ℝ × ℝ).2| ≤ height α (p.1 : ℝ × ℝ) (p.2 : ℝ × ℝ)}
      isCone := fun x ↦ isCone_le α x
      full_or_regular := fun x ↦ Or.inr
        ⟨ContinuousLinearMap.fst ℝ ℝ ℝ + (1 - |(x : ℝ × ℝ).1| ^ α) • ContinuousLinearMap.snd ℝ ℝ ℝ, fun v hv ↦ by
          obtain ⟨h0, hv⟩ : (v : ℝ × ℝ) ≠ 0 ∧ |(v : ℝ × ℝ).2| ≤ height α x (v : ℝ × ℝ) := hv
          exact lt_of_not_ge fun h => h0 (eq_zero_of_height hv h)⟩
      isClosed := by
        have hcl : IsClosed {p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) | |(p.2 : ℝ × ℝ).2| ≤ height α (p.1 : ℝ × ℝ) (p.2 : ℝ × ℝ)} :=
          isClosed_le (continuous_snd_tangent (V := ℝ × ℝ)).snd.abs (continuous_height hα)
        convert hcl using 1
        ext ⟨x, v⟩
        constructor
        · rintro (⟨-, h⟩ | h)
          · exact h
          · obtain rfl : v = 0 := h
            change |(0 : ℝ)| ≤ height α x 0
            simp [height]
        · intro h
          by_cases h0 : v = 0
          · exact Or.inr h0
          · exact Or.inl ⟨h0, h⟩ }
  subset := fun p h ↦ by
    have h : |(p.2 : ℝ × ℝ).2| < height α (p.1 : ℝ × ℝ) (p.2 : ℝ × ℝ) := h
    refine ⟨fun h0 => ?_, h.le⟩
    have h1 : |(0 : ℝ × ℝ).2| < height α (p.1 : ℝ × ℝ) 0 := h0 ▸ h
    simp [height] at h1

variable {α : ℝ} {hα : 0 < α}

/-- The bilinear form of `g = -(du + (1 - |u|^α) dx)² + dx²` at the point `z = (u, x)`. -/
def form (α : ℝ) (z v w : ℝ × ℝ) : ℝ := -(height α z v * height α z w) + v.2 * w.2

/-- The open cones are `g(v, v) < 0`, `g(∂_u, v) < 0`. -/
theorem mem_timelike_iff_form {z v : ℝ × ℝ} : (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ (holderPair α hα).timelike.carrier ↔
    form α z v v < 0 ∧ form α z (1, 0) v < 0 := by
  change |v.2| < height α z v ↔ _
  have e : form α z (1, 0) v = -height α z v := by simp [form, height]
  rw [e, form, neg_lt_zero]
  constructor
  · intro h
    have h1 := (abs_nonneg _).trans_lt h
    exact ⟨by nlinarith [abs_mul_abs_self v.2, abs_nonneg v.2], h1⟩
  · rintro ⟨h1, h2⟩
    exact abs_lt_of_sq_lt_sq (by nlinarith) h2.le

/-- The closed cones are `v ≠ 0`, `g(v, v) ≤ 0`, `g(∂_u, v) < 0`. -/
theorem mem_causal_iff_form {z v : ℝ × ℝ} : (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ (holderPair α hα).causal.carrier ↔
    v ≠ 0 ∧ form α z v v ≤ 0 ∧ form α z (1, 0) v < 0 := by
  change v ≠ 0 ∧ |v.2| ≤ height α z v ↔ _
  have e : form α z (1, 0) v = -height α z v := by simp [form, height]
  rw [e, form, neg_lt_zero]
  refine and_congr_right fun h0 => ⟨fun h => ?_, fun ⟨h1, h2⟩ => abs_le_of_sq_le_sq (by nlinarith) h2.le⟩
  have h1 := (abs_nonneg _).trans h
  exact ⟨by nlinarith [abs_mul_abs_self v.2, abs_nonneg v.2], lt_of_not_ge fun h2 => h0 (eq_zero_of_height h h2)⟩

/-- The direction `∂_u` is in each open cone. -/
theorem holderPair_nonempty (x : ℝ × ℝ) : (coneAt (holderPair α hα).timelike.carrier x).Nonempty :=
  ⟨((1 : ℝ), (0 : ℝ)), show |(0 : ℝ)| < height α x (1, 0) by simp [height]⟩

/-- On a causal vector, `u' ≥ |u|^α x'`. -/
theorem le_of_mem_withZero {z v : ℝ × ℝ} (h : (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ (holderPair α hα).causal.withZero) :
    |v.2| ≤ height α z v := by
  rcases h with ⟨-, h⟩ | h
  · exact h
  · obtain rfl : v = 0 := h
    simp [height]

/-- The strip `|u| < 1`. -/
def strip : Opens (ℝ × ℝ) := ⟨{z | |z.1| < 1}, isOpen_lt continuous_fst.abs continuous_const⟩

/-- **For `0 < α < 1`, the futures of the open sets are not all open.** -/
theorem holderPair_not_causallyOpenFuture (hα1 : α < 1) : ¬ (holderPair α hα).causality.CausallyOpenFuture := by
  intro h
  have h1α : 0 < 1 - α := by linarith
  let V : Opens (ℝ × ℝ) := ⟨{z | |z.1| < 1 ∧ |z.1| ^ (1 - α) / (1 - α) < 1 / 4 ∧ |z.2| < 1 / 4},
    (isOpen_lt continuous_fst.abs continuous_const).inter
      ((isOpen_lt ((continuous_fst.abs.rpow_const fun _ => Or.inr h1α.le).div_const _) continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const))⟩
  have hO := h strip V fun z hz => hz.1
  have h0V : ((0, 0) : ℝ × ℝ) ∈ V := by
    refine ⟨by simp, ?_, by simp⟩
    simp [Real.zero_rpow h1α.ne']
  have hmem : ((0, 1) : ℝ × ℝ) ∈ (holderPair α hα).causality.Jplus strip V := by
    refine ⟨(0, 0), h0V, fun t ↦ (0, t), 0, 1, (isTimeArc_of_hasDerivAt (γ' := fun _ ↦ (0, 1)) one_pos
      (fun t ↦ (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)) continuous_const (fun t _ => ?_) fun t _ ↦ ?_).isLipCurve, rfl, rfl⟩
    · change |(0 : ℝ)| < 1; simp
    · refine Or.inl ⟨fun h => one_ne_zero (congrArg Prod.snd h), ?_⟩
      change |(1 : ℝ)| ≤ height α (0, t) (0, 1)
      simp [height, Real.zero_rpow hα.ne']
  have hc : Tendsto (fun s : ℝ ↦ ((-s, 1) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (0, 1)) := by
    have := ((by fun_prop : Continuous fun s : ℝ ↦ ((-s, 1) : ℝ × ℝ)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  obtain ⟨s, ⟨v, hv, γ, a, b, hγ, rfl, hb⟩, hs⟩ := ((hc.eventually (hO.mem_nhds hmem)).and self_mem_nhdsWithin).exists
  have hs0 : 0 < s := hs
  obtain ⟨-, hv2, hv3⟩ := hv
  have ha' : a ∈ Icc a b := ⟨le_rfl, hγ.le⟩
  have hb' : b ∈ Icc a b := ⟨hγ.le, le_rfl⟩
  -- `u` does not decrease
  have hu : MonotoneOn (fun t ↦ (γ t).1) (Icc a b) := by
    refine hγ.monotoneOn_comp (φ := Prod.fst) (fun t _ ↦ contDiffAt_fst) fun t ht v hv ↦ ?_
    rw [fderiv_fst]
    change 0 ≤ v.1
    have h2 := le_of_mem_withZero hv
    have h3 : |(γ t).1| ^ α ≤ 1 := Real.rpow_le_one (abs_nonneg _) (show |(γ t).1| < 1 from hγ.mem t (Ioo_subset_Icc_self ht)).le hα.le
    have h4 : 0 ≤ |(γ t).1| ^ α := by positivity
    rw [height] at h2
    rcases abs_cases v.2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rw [h5] at h2; nlinarith
    · rw [h5] at h2; nlinarith
  have hneg : ∀ t ∈ Icc a b, (γ t).1 < 0 := fun t ht ↦ by
    have := hu ht hb' ht.2
    simp only [hb] at this; linarith
  -- below the axis, `-|u|^(1-α)/(1-α) - x` does not decrease
  have hm : MonotoneOn (fun t ↦ -((-(γ t).1) ^ (1 - α) / (1 - α)) - (γ t).2) (Icc a b) := by
    refine hγ.monotoneOn_comp (φ := fun z ↦ -((-z.1) ^ (1 - α) / (1 - α)) - z.2) (fun t ht ↦ ?_) fun t ht v hv ↦ ?_
    · exact (((contDiffAt_fst.neg).rpow_const_of_ne (by have := hneg t ht; linarith)).div_const _).neg.sub contDiffAt_snd
    · have hn := hneg t (Ioo_subset_Icc_self ht)
      have hd : HasDerivAt (fun u : ℝ => -((-u) ^ (1 - α) / (1 - α))) ((-(γ t).1) ^ (-α)) (γ t).1 := by
        have h1 := (Real.hasDerivAt_rpow_const (x := -(γ t).1) (p := 1 - α) (Or.inl (by linarith))).comp (γ t).1 (hasDerivAt_neg (γ t).1)
        refine (h1.div_const (1 - α)).neg.congr_deriv ?_
        rw [show 1 - α - 1 = -α by ring]
        field_simp
      have hF : HasFDerivAt (fun z : ℝ × ℝ ↦ -((-z.1) ^ (1 - α) / (1 - α)) - z.2)
          ((-(γ t).1) ^ (-α) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (γ t) :=
        (hd.comp_hasFDerivAt (γ t) hasFDerivAt_fst).sub hasFDerivAt_snd
      rw [hF.fderiv]
      change 0 ≤ (-(γ t).1) ^ (-α) * v.1 - v.2
      have h2 := le_of_mem_withZero hv
      rw [height, abs_of_neg hn] at h2
      have hp : 0 < (-(γ t).1) ^ (-α) := Real.rpow_pos_of_pos (by linarith) _
      have hpp : (-(γ t).1) ^ (-α) * (-(γ t).1) ^ α = 1 := by
        rw [← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero]
      have h3 : (-(γ t).1) ^ α * v.2 ≤ v.1 := by linarith [le_abs_self v.2]
      have h4 := mul_le_mul_of_nonneg_left h3 hp.le
      rw [← mul_assoc, hpp, one_mul] at h4
      linarith
  have hfin := hm ha' hb' hγ.le
  have h5 : 0 ≤ (-(γ b).1) ^ (1 - α) / (1 - α) := div_nonneg (Real.rpow_nonneg (by linarith [hneg b hb']) _) h1α.le
  have h6 : (γ b).2 = 1 := by rw [hb]
  rw [abs_of_neg (hneg a ha')] at hv2
  simp only [h6] at hfin
  have := abs_lt.1 hv3
  linarith [this.2]

/-- **The metric of `ex:bubble`, `0 < α < 1`**: tarentin, in the classical case, **not causally open**, and not causally plain. -/
theorem holderPair_margin_facts (hα1 : α < 1) : (holderPair α hα).causality.Tarentin ∧ (holderPair α hα).causality.InteriorNeighbours ∧
    ¬ (holderPair α hα).causality.CausallyOpen ∧ ¬ (holderPair α hα).causality.CausallyPlain ∧ ¬ (holderPair α hα).causality.PushUp := by
  have h := ConePair.tarentin_and_interiorNeighbours (P := holderPair α hα) holderPair_nonempty
  have hn : ¬ (holderPair α hα).causality.CausallyOpen := fun hO => holderPair_not_causallyOpenFuture hα1 hO.future
  exact ⟨h.1, h.2, hn, fun hp => hn ((ConePair.causallyPlain_iff_causallyOpen_and_margin holderPair_nonempty).1 hp).1,
    fun hp => hn ((ConePair.pushUp_iff_causallyOpen_and_margin holderPair_nonempty).1 hp).1⟩

end Causal.MarginBubbleMetric
