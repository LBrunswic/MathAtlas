import Causal.Cone.Causality
import Causal.Cone.Limit
import Causal.Model.ConeFieldInterior

/-!
# Curves timelike except at their first point

Target `T-cone-causality`, DEC-343 (3): which `≪` where no open cone fits, as on a BTZ line. No label of ETT is certified; cited:
`defi:causal_E0` — `ETT.tex:1344`, `ex:causalities_lines` — `ETT.tex:265`. **In the scaffold because it rests on a question put to
the author**; it has no `sorry`. The other reading, the interior of `≤`, is `Causal.InteriorChronology`.

`ConePair.startPrecausality`: `≤` of the pair, and `≪_U` by chains of causal curves of `U` timelike except perhaps at their first
point.

* It glues, lies in `≤`, contains `≪` of the pair, and `I⁺_U(x)` is open (`startPrecausality_glues`, `le_of_startLt`,
  `startLt_of_lt`, `isOpen_startLt_right`).
* `I⁻_U(x)` need **not** be open: `halfLine_not_isOpen_start_left`, on `ℝ` with the cone `v > 0` on `x ≥ 0`. When it is,
  `ConePair.startCausality` is a causality.
* On the lightlike line it gives the empty `≪`, as ETT (`lightlikePair_not_startLt`).

## SCOPE (disclosed)

By hand, not formalized (`campaign/T-cone-causality/AUDIT-1.json`):

* For the timelike cones of `E₀` with their hull, it is the library's `≪_U`, for every open `U`.
* It is not its own time reversal. On the line of `E_κ` with an empty open cone there, and on the reversed `E₀`, the exception is
  needed at the last point.
* **It can be larger than `≪` of the pair where no open cone is empty.** On the plane `(t, x)` with the cones `-dt < dx < 2β(x) dt`,
  `β(x) = min(√|x|, 1)`, those of a continuous Lorentzian metric, `t ↦ (t, t²/4)` is timelike except at `t = 0`, and no timelike arc from
  `(0, 0)` reaches `x > 0`. So the exception is to be allowed only at the points whose open cone is empty.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Relation
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Causal

universe u v

/-! ### Curves timelike except at their first point -/

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- A causal curve of `U` over `[a, b]`, `a < b`, which is a timelike arc over `[c, b]` for every `c ∈ (a, b)`: timelike
except perhaps at its first point. -/
structure IsStartArc (P : ConePair E M) (U : Set M) (γ : ℝ → M) (a b : ℝ) : Prop where
  lt : a < b
  isLipCurve : IsLipCurve P.causal.withZero U γ a b
  isTimeArc : ∀ c ∈ Ioo a b, IsTimeArc P.timelike.carrier U γ c b

theorem IsStartArc.subarc {P : ConePair E M} {U U' : Set M} {γ : ℝ → M} {a b a' b' : ℝ} (h : IsStartArc P U γ a b)
    (ha : a ≤ a') (hab : a' < b') (hb : b' ≤ b) (hU : ∀ t ∈ Icc a' b', γ t ∈ U') : IsStartArc P U' γ a' b' :=
  ⟨hab, h.isLipCurve.subarc ha hab.le hb hU, fun c hc ↦ (h.isTimeArc c ⟨ha.trans_lt hc.1, hc.2.trans_le hb⟩).subarc
    le_rfl hc.2 hb fun t ht ↦ hU t ⟨hc.1.le.trans ht.1, ht.2⟩⟩

/-- One curve of `U`, timelike except perhaps at its first point, goes from `x` to `y`. -/
def StartStep (P : ConePair E M) (U : Set M) (x y : M) : Prop :=
  ∃ (γ : ℝ → M) (a b : ℝ), IsStartArc P U γ a b ∧ γ a = x ∧ γ b = y

theorem TimeStep.startStep {P : ConePair E M} {U : Set M} {x y : M} (h : TimeStep P.timelike.carrier U x y) :
    StartStep P U x y := by
  obtain ⟨γ, a, b, hγ, h1, h2⟩ := h
  exact ⟨γ, a, b, ⟨hγ.lt, hγ.isLipCurve.mono P.timelike_subset_withZero Subset.rfl,
    fun c hc ↦ hγ.subarc hc.1.le hc.2 le_rfl fun t ht ↦ hγ.mem t ⟨hc.1.le.trans ht.1, ht.2⟩⟩, h1, h2⟩

namespace ConePair

variable (P : ConePair E M)

theorem startStep_mem {P : ConePair E M} {U : Set M} {x y : M} (h : StartStep P U x y) : x ∈ U ∧ y ∈ U := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  exact ⟨hγ.isLipCurve.mem a ⟨le_rfl, hγ.lt.le⟩, hγ.isLipCurve.mem b ⟨hγ.lt.le, le_rfl⟩⟩

/-- **The precausality of these curves**: `≤` of the pair, and `≪_U` by chains of curves of `U` timelike except perhaps
at their first point. -/
def startPrecausality : Precausality M where
  le := P.causality.le
  lt U x y := TransGen (StartStep P (U : Set M)) x y
  le_mem_left := P.causality.le_mem_left
  le_mem_right := P.causality.le_mem_right
  lt_mem_left h := by
    obtain ⟨_, h, -⟩ := TransGen.head'_iff.1 h
    exact (startStep_mem h).1
  lt_mem_right h := by
    obtain ⟨_, -, h⟩ := TransGen.tail'_iff.1 h
    exact (startStep_mem h).2
  le_refl := P.causality.le_refl
  le_trans := P.causality.le_trans
  lt_trans h h' := TransGen.trans h h'
  le_mono := P.causality.le_mono
  lt_mono hVU _ _ h := by
    refine TransGen.mono (fun x y h ↦ ?_) h
    obtain ⟨γ, a, b, hγ, h1, h2⟩ := h
    exact ⟨γ, a, b, hγ.subarc le_rfl hγ.lt le_rfl fun t ht ↦ hVU (hγ.isLipCurve.mem t ht), h1, h2⟩

variable {P} {U : Opens M} {x y : M}

theorem startLt_of_lt (h : P.causality.lt U x y) : P.startPrecausality.lt U x y :=
  TransGen.mono (fun _ _ h ↦ h.startStep) h

theorem le_of_startLt (h : P.startPrecausality.lt U x y) : P.causality.le U x y := by
  have h' : TransGen (StartStep P (U : Set M)) x y := h
  clear h
  have step : ∀ x y, StartStep P (U : Set M) x y → P.causality.le U x y := by
    rintro x y ⟨γ, a, b, hγ, h1, h2⟩
    exact ⟨γ, a, b, hγ.isLipCurve, h1, h2⟩
  induction h' with
  | single h => exact step _ _ h
  | tail _ h ih => exact P.causality.le_trans ih (step _ _ h)

variable (P) in
/-- `I⁺_U(x)` is open. -/
theorem isOpen_startLt_right (U : Opens M) (x : M) : IsOpen {y | P.startPrecausality.lt U x y} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨z, hz, γ, a, b, hγ, rfl, rfl⟩ := TransGen.tail'_iff.1 hy
  obtain ⟨s, hs⟩ := exists_between hγ.lt
  have h1 : StartStep P (U : Set M) (γ a) (γ s) :=
    ⟨γ, a, s, hγ.subarc le_rfl hs.1 hs.2.le fun t ht ↦ hγ.isLipCurve.mem t ⟨ht.1, ht.2.trans hs.2.le⟩, rfl, rfl⟩
  filter_upwards [(hγ.isTimeArc s hs).eventually_coneLt P.timelike.isOpen U.isOpen] with y' hy'
  exact TransGen.trans (TransGen.tail' hz h1) (startLt_of_lt (U := U) hy')

variable (P) in
/-- **It glues.** -/
theorem startPrecausality_glues : P.startPrecausality.Glues := by
  refine P.startPrecausality.glues_of_curves P.exists_curveOn_le fun U x y h ↦ ?_
  refine CurveOn.exists_of_transGen P.startPrecausality.isRelFamily_lt ?_ h
  rintro _ _ ⟨γ, a, b, hγ, rfl, rfl⟩
  refine CurveOn.exists_unit hγ.lt ⟨hγ.isLipCurve.mem, fun t ht N _ htN ↦ ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hγ.isLipCurve.continuousOn t ht (N.isOpen.mem_nhds htN))
  refine ⟨t - δ, t + δ, by linarith, by linarith, fun s hs s' hs' h1 h2 h3 ↦ ?_⟩
  refine .single ⟨γ, s, s', hγ.subarc hs.1 h2 hs'.2 fun q hq ↦ hsub ⟨?_, hs.1.trans hq.1, hq.2.trans hs'.2⟩, rfl, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

variable (P) in
/-- **It is a causality when its chronological pasts are open.** -/
def startCausality (h : ∀ (U : Opens M) (x : M), IsOpen {y | P.startPrecausality.lt U y x}) : Causality M where
  toPrecausality := P.startPrecausality
  le_of_lt h := le_of_startLt h
  isOpen_lt_right := P.isOpen_startLt_right
  isOpen_lt_left := h
  glues := P.startPrecausality_glues

/-- A pair without timelike vectors has an empty `≪` here too. -/
theorem not_startLt_of_empty (h : P.timelike.carrier = ∅) : ¬ P.startPrecausality.lt U x y := by
  intro hxy
  obtain ⟨_, -, γ, a, b, hγ, rfl, rfl⟩ := TransGen.tail'_iff.1 hxy
  obtain ⟨s, hs⟩ := exists_between hγ.lt
  have := (hγ.isTimeArc s hs).vel_mem s ⟨le_rfl, hs.2.le⟩
  rw [h] at this
  exact this

end ConePair

/-! ### The lightlike line and the half line -/

section Line

/-- The lightlike line keeps an empty `≪`. -/
theorem lightlikePair_not_startLt {U : Opens ℝ} {x y : ℝ} : ¬ lightlikePair.startPrecausality.lt U x y :=
  ConePair.not_startLt_of_empty rfl

/-- **The half line**: on `ℝ`, the cone `v > 0` at the points `x ≥ 0` and the empty cone at `x < 0`; the open cone is
`v > 0` at `x > 0`. -/
def positiveHalfLinePair : ConePair ℝ ℝ where
  timelike :=
    { carrier := {p | 0 < p.1 ∧ (p.2 : ℝ) ∈ Ioi (0 : ℝ)}
      isCone := fun _ ↦ ⟨fun _ _ hk hv ↦ ⟨hv.1, isCone_Ioi.smul hk hv.2⟩, fun _ _ hv hw ↦ ⟨hv.1, isCone_Ioi.add hv.2 hw.2⟩⟩
      isOpen := (isOpen_lt continuous_const (FiberBundle.continuous_proj ℝ (TangentSpace 𝓘(ℝ, ℝ)))).inter
        (isOpen_Ioi.preimage continuous_snd_tangent) }
  causal :=
    { carrier := {p | 0 ≤ p.1 ∧ (p.2 : ℝ) ∈ Ioi (0 : ℝ)}
      isCone := fun _ ↦ ⟨fun _ _ hk hv ↦ ⟨hv.1, isCone_Ioi.smul hk hv.2⟩, fun _ _ hv hw ↦ ⟨hv.1, isCone_Ioi.add hv.2 hw.2⟩⟩
      full_or_regular := fun _ ↦ Or.inr ⟨ContinuousLinearMap.id ℝ ℝ, fun _ h ↦ h.2⟩
      isClosed := by
        have : {p : TangentBundle 𝓘(ℝ, ℝ) ℝ | 0 ≤ p.1 ∧ (p.2 : ℝ) ∈ Ioi (0 : ℝ)} ∪ zeroVec ℝ ℝ =
            {p | 0 ≤ p.1 ∧ (p.2 : ℝ) ∈ Ici (0 : ℝ)} ∪ {p | (p.2 : ℝ) ∈ ({0} : Set ℝ)} := by
          ext ⟨x, (v : ℝ)⟩
          change (0 ≤ x ∧ 0 < v) ∨ v = 0 ↔ (0 ≤ x ∧ 0 ≤ v) ∨ v = 0
          constructor
          · rintro (h | h)
            exacts [Or.inl ⟨h.1, h.2.le⟩, Or.inr h]
          · rintro (h | h)
            · rcases h.2.eq_or_lt with h' | h'
              exacts [Or.inr h'.symm, Or.inl ⟨h.1, h'⟩]
            · exact Or.inr h
        rw [this]
        exact ((isClosed_le continuous_const (FiberBundle.continuous_proj ℝ (TangentSpace 𝓘(ℝ, ℝ)))).inter
          (isClosed_Ici.preimage continuous_snd_tangent)).union
            (isClosed_singleton.preimage continuous_snd_tangent) }
  subset := fun _ h ↦ ⟨h.1.le, h.2⟩

/-- `0 ≪ 1`: the curve `t ↦ t` is timelike except at `0`. -/
theorem halfLine_startLt : positiveHalfLinePair.startPrecausality.lt ⊤ 0 1 := by
  have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := mem_Ioi.2 one_pos
  have hv : ∀ t : ℝ, vel ℝ (fun t : ℝ ↦ t) t = ⟨t, (1 : ℝ)⟩ := fun t ↦ vel_eq_of_hasDerivAt (hasDerivAt_id t)
  have hc : ∀ t : ℝ, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t : ℝ ↦ t) t := fun t ↦ contMDiffAt_id
  have h2 : IsTimeArc positiveHalfLinePair.causal.withZero ((⊤ : Opens ℝ) : Set ℝ) (fun t : ℝ ↦ t) 0 1 :=
    ⟨one_pos, fun _ _ ↦ trivial, fun t _ ↦ hc t, fun t ht ↦ by rw [hv]; exact Or.inl ⟨ht.1, h1⟩⟩
  exact .single ⟨fun t ↦ t, 0, 1, ⟨one_pos, h2.isLipCurve, fun c hc' ↦
    ⟨hc'.2, fun _ _ ↦ trivial, fun t _ ↦ hc t, fun t ht ↦ by rw [hv]; exact ⟨hc'.1.trans_le ht.1, h1⟩⟩⟩, rfl, rfl⟩

/-- No causal curve of the half line goes from `x < 0` to `1`. -/
theorem halfLine_not_le {x : ℝ} (hx : x < 0) : ¬ positiveHalfLinePair.causality.le ⊤ x 1 := by
  rintro ⟨γ, a, b, hγ, rfl, h1⟩
  set m : ℝ → ℝ := fun t ↦ min (γ t) 0 with hm
  have hd : ∀ᵐ t : ℝ, t ∈ Ioo a b → deriv m t = 0 := by
    filter_upwards [hγ.vel_mem] with t ht ht'
    obtain ⟨h2, h3⟩ := ht ht'
    have h4 := (mdifferentiableAt_iff_differentiableAt.1 h2).hasDerivAt
    rcases lt_trichotomy (γ t) 0 with h | h | h
    · have he : m =ᶠ[𝓝 t] γ := by
        filter_upwards [h4.continuousAt (Iio_mem_nhds h)] with s hs using min_eq_left (le_of_lt hs)
      rw [he.deriv_eq]
      rw [vel_eq_of_hasDerivAt h4] at h3
      rcases h3 with h3 | h3
      · exact absurd h (not_lt.2 h3.1)
      · exact h3
    · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s ↦ ?_)
      simp only [hm, h, min_self]
      exact min_le_right _ _
    · have he : m =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [h4.continuousAt (Ioi_mem_nhds h)] with s hs using min_eq_right (le_of_lt hs)
      rw [he.deriv_eq, deriv_const]
  have hl : ∀ t ∈ Icc a b, ∃ K : ℝ≥0, ∃ N ∈ 𝓝[Icc a b] t, LipschitzOnWith K m N := by
    intro t ht
    obtain ⟨-, K, N, hN, hK⟩ := hγ.lip t ht
    exact ⟨1 * K, N, hN, (LipschitzWith.id.min_const 0).comp_lipschitzOnWith hK⟩
  have hl' : ∀ t ∈ Icc a b, ∃ K : ℝ≥0, ∃ N ∈ 𝓝[Icc a b] t, LipschitzOnWith K (fun t ↦ -m t) N := by
    intro t ht
    obtain ⟨K, N, hN, hK⟩ := hl t ht
    exact ⟨K, N, hN, hK.neg⟩
  have h5 := monotoneOn_of_ae_deriv_nonneg hl' (hd.mono fun t h ht ↦ by
    rw [show deriv (fun t ↦ -m t) t = -deriv m t from deriv.fun_neg, h ht, neg_zero])
    (left_mem_Icc.2 hγ.le) (right_mem_Icc.2 hγ.le) hγ.le
  simp only [hm, h1] at h5
  rw [min_eq_left hx.le, min_eq_right zero_le_one] at h5
  linarith

/-- **The chronological pasts need not be open**: on the half line, `0 ≪ 1` and no `x < 0` is in the past of
`1`. So it is not a causality for every cone pair. -/
theorem halfLine_not_isOpen_start_left : ¬ IsOpen {x : ℝ | positiveHalfLinePair.startPrecausality.lt ⊤ x 1} := by
  intro h
  have h0 : {x : ℝ | positiveHalfLinePair.startPrecausality.lt ⊤ x 1} ∈ 𝓝[<] (0 : ℝ) :=
    nhdsWithin_le_nhds (h.mem_nhds halfLine_startLt)
  obtain ⟨x, hx, hx0⟩ := Filter.nonempty_of_mem (inter_mem h0 self_mem_nhdsWithin)
  exact halfLine_not_le hx0 (ConePair.le_of_startLt hx)

end Line

end Causal
