import Lorentz.InteriorCompact.Orientation
import Lorentz.InteriorCompact.Separation

/-!
# Steps 1.1 and 1.2 of Theorem 4.11: the chart that avoids `S_aux`, and (PastPreserving)

Programme target T-loc-schw-interior-compact (`programme/roadmap.toml`; layer 3, model `schwarzschild`). **No label is marked.** Source: Sbierski, arXiv 1507.00601, proof of
`schwthm:Inex` (Theorem 4.11), `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`.

Steps 1.1 and 1.2, `:1576–1637`. `InteriorExit` is the set-up of the proof, which is by contradiction, so its hypotheses are to be refuted by Theorem 4.11 itself; `ExitChart` is the chart. `σ` is the time orientation of
`Õ = φ.source` by `∂/∂x₀`; no time orientation of `M̃` is asked. In the chart the curve is `s ↦ γ̃(k s)`.

* `auxSurface γ r₀`: `S_aux`, `:1577`, compact. **`InteriorExit.exists_exitChart`**: the chart, whose domain does not meet `ι(S_aux)`, inside a given neighbourhood of `γ̃(0)`.
* `ExitChart.axis_mem_agreeSet`: the time orientations of `M_int` and of `Õ` agree along `γ`.
* **`ExitChart.pastPreserving`**: (PastPreserving), `:1591–1602`. Hypotheses on `q`: the time orientations agree at `q` (`agreeSet`), and `IsPastCaught γ r₀ q`: `r(q) < r₀` and the causal past of `q` has the radius `r₀` on
  `S_aux` only. The point `p` found has the same two properties. **`pastPreserving_printed`**: with the hypotheses of the print, a connectedness component and `I⁺(I⁻(γ) ∩ {r < r₀})`. `pastPreserving_cone`,
  `vertical_mem_range`: in the coordinates of the chart.
* **`ExitChart.confinement`**: the inclusion of (FuturePastPreserving) that is used later. `futurePastPreserving`: both inclusions; **`futurePastPreserving₂`**: (FuturePastPreserving2), `:1628–1635`.
* `ExitChart.closure_sepSet`: `ι` sends the closure of `K` into `Õ`, in a closed double cone of the chart. `closedConeDiamond_subset`: the choice of `y₀⁻`, `:1607`: every `y₀⁻` in `]-ε/5, 0[` will do.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `ι` a C⁰-extension of `M_int` (Definition 2.15) | ✓ carried |
| `γ̃` over `[-1, 0]` and `γ` over `[-1, 0[` timelike, `γ̃ = ι ∘ γ`, `r(γ(s)) → 0` | ✓ carried; that `γ` is future-directed and `γ̃(0) ∉ ι(M_int)` is proved |
| `r(γ(-1)) < r₀ < r₊` | ✓ carried |
| `S_aux = {r = r₀} ∩ {t₀ < t < t₁}` | explicit and closed: `|t - t(γ(-1))| ≤ 4 |r^*_int(r₀)|` |
| the chart of Step 1.1 | proved to exist from `InteriorExit` alone (`exists_exitChart`); every field of `ExitChart` comes from there |

## SCOPE (disclosed)

* **The set-up is to be refuted.** By Theorem 4.11 (`Lorentz.InteriorInextendible`) no `InteriorExit` exists, and the statements that assume one hold of nothing. They have no instance, and none is claimed. Its fields are the
  hypotheses of Theorem 4.11 (`:790–792`) and nothing else.
* Steps 1.4 and 1.5, and the four properties of the chart of Step 1, `:1564–1572`, are in `Lorentz.InteriorChart`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff Lorentz.WarpedProduct

noncomputable section

namespace Lorentz

namespace Schwarzschild

universe u v

variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)]
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gM : Metric E' M} {ι : Interior d m → M} {γ : ℝ → Interior d m} {γ' : ℝ → M}

private theorem inf_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

/-! ### The set-up -/

variable (gM ι γ γ') in
/-- **The set-up of the proof of Theorem 4.11** (`:1560`), which is by contradiction: `ι : M_int → M̃` is a C⁰-extension (Definition 2.15; `M̃` has no time orientation), `γ̃ : [-1, 0] → M̃` a
timelike curve, `γ = ι⁻¹ ∘ γ̃` over `[-1, 0[` a timelike curve of `M_int`, and `r(γ(s)) → 0`. -/
structure InteriorExit : Prop where
  isCkExtension : (intTime d m).IsCkExtension gM 0 ι
  timelike : (intMetric d m).IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) γ
  timelike' : gM.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ'
  eqOn : EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0)
  tendsto_radius : Tendsto (fun s ↦ (γ s).1.1.2) (𝓝[<] 0) (𝓝 0)

/-- **The surface `S_aux`** (`:1577`), here with closed bounds, so compact: the points of radius `r₀` with `|t - t(γ(-1))| ≤ 4 |r^*_int(r₀)|`. -/
def auxSurface (γ : ℝ → Interior d m) (r₀ : ℝ) : Set (Interior d m) := {x | x.1.1.2 = r₀ ∧ |x.1.1.1 - (γ (-1)).1.1.1| ≤ -(4 * rStarInt d m r₀)}

variable {r₀ : ℝ}

omit hd hm in
theorem isCompact_auxSurface (h₀ : 0 < r₀) (h₀' : r₀ < rPlus d m) : IsCompact (auxSurface γ r₀) := by
  convert isCompact_intBox (d := d) (m := m) (γ (-1)).1.1.1 (-(4 * rStarInt d m r₀)) h₀ h₀' using 1
  ext x
  exact ⟨fun h ↦ ⟨h.2, h.1.ge, h.1.le⟩, fun h ↦ ⟨le_antisymm h.2.2 h.2.1, h.1⟩⟩

/-- **The points to which (PastPreserving) applies**: `r(q) < r₀`, and every point of the causal past of `q` that has the radius `r₀` is in `S_aux`. It contains the paper's
`I⁺(I⁻(γ) ∩ {r < r₀})` (`isPastCaught_of_lt`). -/
def IsPastCaught (γ : ℝ → Interior d m) (r₀ : ℝ) (q : Interior d m) : Prop :=
  q.1.1.2 < r₀ ∧ ∀ z, (intTime d m).causality.le ⊤ z q → z.1.1.2 = r₀ → z ∈ auxSurface γ r₀

/-- It passes to the causal past, in `{r < r₀}`. -/
theorem IsPastCaught.of_le {p q : Interior d m} (h : IsPastCaught γ r₀ q) (hpq : (intTime d m).causality.le ⊤ p q) (hp : p.1.1.2 < r₀) : IsPastCaught γ r₀ p :=
  ⟨hp, fun _ hz hzr ↦ h.2 _ ((intTime d m).causality.le_trans hz hpq) hzr⟩

namespace InteriorExit

variable (X : InteriorExit gM ι γ γ')
include X

/-- `γ` is future-directed: along a past-directed curve `r` increases. -/
theorem isPiecewiseTimelike : (intTime d m).IsPiecewiseTimelike ∞ (Ico (-1) 0) γ := by
  refine ((Metric.isPiecewiseTimelikeCurve_iff (intTime d m) inf_ne_zero).1 X.timelike).2.resolve_right fun h ↦ ?_
  have h1 : ∀ᶠ s in 𝓝[<] (0 : ℝ), (γ (-1)).1.1.2 ≤ (γ s).1.1.2 := by
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with s hs
    have h2 := h.lt_of_lt inf_ne_zero (W := ⊤) (fun _ _ ↦ trivial) (show (-1 : ℝ) ∈ Ico (-1 : ℝ) 0 by norm_num) ⟨hs.1.le, hs.2⟩ hs.1
    rw [TimeOrientation.reverse_lt_iff] at h2
    exact (int_lt_of_lt h2).1.le
  exact absurd (ge_of_tendsto X.tendsto_radius h1) (not_le.2 (γ (-1)).1.2.1)

theorem lt {s s' : ℝ} (hs : s ∈ Ico (-1 : ℝ) 0) (hs' : s' ∈ Ico (-1 : ℝ) 0) (h : s < s') : (intTime d m).causality.lt ⊤ (γ s) (γ s') :=
  X.isPiecewiseTimelike.lt_of_lt inf_ne_zero (W := ⊤) (fun _ _ ↦ trivial) hs hs' h

theorem le {s s' : ℝ} (hs : s ∈ Ico (-1 : ℝ) 0) (hs' : s' ∈ Ico (-1 : ℝ) 0) (h : s ≤ s') : (intTime d m).causality.le ⊤ (γ s) (γ s') := by
  rcases h.eq_or_lt with rfl | h
  exacts [(intTime d m).causality.le_refl trivial, (intTime d m).causality.le_of_lt (X.lt hs hs' h)]

theorem isIsometricMap : (intMetric d m).IsIsometricMap gM ι := X.isCkExtension.isIsometricMap

/-- **`γ̃(0)` is not in `ι(M_int)`**: otherwise `r(γ(s))` would have a positive limit. -/
theorem notMem_range : γ' 0 ∉ range ι := by
  rintro ⟨x, hx⟩
  have hc : ContinuousOn γ' (Icc (-1) 0) := X.timelike'.piecewise.continuousOn inf_ne_zero ordConnected_Icc
  have h1 : Tendsto γ' (𝓝[<] 0) (𝓝 (ι x)) := by
    have := (hc 0 (by norm_num)).mono (Ico_subset_Icc_self : Ico (-1 : ℝ) 0 ⊆ Icc (-1) 0)
    rwa [ContinuousWithinAt, nhdsWithin_Ico_eq_nhdsLT (by norm_num), ← hx] at this
  have h2 : Tendsto γ (𝓝[<] 0) (𝓝 x) := by
    refine (X.isCkExtension.isOpenEmbedding.isInducing.tendsto_nhds_iff).2 (h1.congr' ?_)
    filter_upwards [Ico_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with s hs using X.eqOn hs
  have h3 : Tendsto (fun s ↦ (γ s).1.1.2) (𝓝[<] 0) (𝓝 x.1.1.2) :=
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).tendsto x).comp h2
  exact x.1.2.1.ne' (tendsto_nhds_unique h3 X.tendsto_radius)

/-- **The choice of `S_aux`** (`:1577`): for `p` in the causal past of `γ` with `r(p) < r₀`, `p ≤ q` gives that (PastPreserving) applies to `q`. -/
theorem isPastCaught_of_le (h₀ : 0 < r₀) (h₀' : r₀ < rPlus d m) (hγr : (γ (-1)).1.1.2 < r₀) {p q : Interior d m} {s : ℝ} (hs : s ∈ Ico (-1 : ℝ) 0)
    (hps : (intTime d m).causality.le ⊤ p (γ s)) (hp : p.1.1.2 < r₀) (hpq : (intTime d m).causality.le ⊤ p q) : IsPastCaught γ r₀ q := by
  have hR : ∀ x : Interior d m, x.1.1.2 ≤ r₀ → rStarInt d m r₀ ≤ rStarInt d m x.1.1.2 := fun x hx ↦
    strictAntiOn_rStarInt.antitoneOn ⟨x.1.2.1.le, x.1.2.2⟩ ⟨h₀.le, h₀'⟩ hx
  have hneg : ∀ x : Interior d m, rStarInt d m x.1.1.2 < 0 := fun x ↦ rStarInt_neg x.1.2.1 x.1.2.2
  have hqr : q.1.1.2 < r₀ := ((int_le_of_le hpq).1).elim (fun h ↦ h ▸ hp) fun h ↦ h.trans hp
  refine ⟨hqr, fun z hz hzr ↦ ⟨hzr, ?_⟩⟩
  have a1 := int_abs_le_of_le (X.le (by norm_num) hs hs.1)
  have a2 := int_abs_le_of_le hps
  have a3 := int_abs_le_of_le hpq
  have a4 := int_abs_le_of_le hz
  rw [hzr] at a4
  have b1 := hR (γ (-1)) hγr.le
  have b2 := hR p hp.le
  have c1 := hneg (γ s)
  have c2 := hneg q
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-- It applies to the points of `I⁺(I⁻(γ) ∩ {r < r₀})`, the set of the print (`:1596`). -/
theorem isPastCaught_of_lt (h₀ : 0 < r₀) (h₀' : r₀ < rPlus d m) (hγr : (γ (-1)).1.1.2 < r₀) {p q : Interior d m} {s : ℝ} (hs : s ∈ Ico (-1 : ℝ) 0)
    (hps : (intTime d m).causality.lt ⊤ p (γ s)) (hp : p.1.1.2 < r₀) (hpq : (intTime d m).causality.lt ⊤ p q) : IsPastCaught γ r₀ q :=
  X.isPastCaught_of_le h₀ h₀' hγr hs ((intTime d m).causality.le_of_lt hps) hp ((intTime d m).causality.le_of_lt hpq)

theorem radius_le {s : ℝ} (hs : s ∈ Ico (-1 : ℝ) 0) : (γ s).1.1.2 ≤ (γ (-1)).1.1.2 :=
  ((int_le_of_le (X.le (by norm_num) hs hs.1)).1).elim (fun h ↦ by rw [← h]) le_of_lt

/-- It applies to the points of `γ`. -/
theorem isPastCaught_curve (h₀ : 0 < r₀) (h₀' : r₀ < rPlus d m) (hγr : (γ (-1)).1.1.2 < r₀) {s : ℝ} (hs : s ∈ Ico (-1 : ℝ) 0) : IsPastCaught γ r₀ (γ s) :=
  X.isPastCaught_of_le h₀ h₀' hγr hs ((intTime d m).causality.le_refl trivial) ((X.radius_le hs).trans_lt hγr) ((intTime d m).causality.le_refl trivial)

end InteriorExit

/-! ### The chart -/

variable (gM ι γ γ') in
/-- **The chart `φ̃ : Õ → ]-ε, ε[^{d+1}` of Step 1.1** (`:1578–1583`), `Õ = φ.source`: near-Minkowskian with the `δ` of the cones `5/6`, `5/8`; along the vertical axis it reads
`s ↦ γ̃(k s)`, the reparametrised curve; `σ` is the time orientation of `Õ` by `∂/∂x₀`; and `Õ` does not meet `ι(S_aux)`. -/
structure ExitChart (r₀ k ε : ℝ) (φ : OpenPartialHomeomorph M (CoordSpace d)) (σ : TimeOrientation (gM.restrict (chartDomain φ))) : Prop where
  pos : 0 < k
  near : gM.IsNearMinkowskiChart ∞ (coneDelta d) ε φ
  axis : ∀ s ∈ Ioc (-ε) 0, k * s ∈ Icc (-1 : ℝ) 0 ∧ γ' (k * s) ∈ φ.source ∧ φ (γ' (k * s)) = s • stdVec 0
  orientation : TimeOrientation.IsChartOrientation φ σ
  avoid : ∀ x ∈ auxSurface γ r₀, ι x ∉ φ.source

/-- **Step 1.1: the chart exists**, for every `r₀` with `r(γ(-1)) < r₀ < r₊`, inside a given neighbourhood of `γ̃(0)`. The factor `k` does not depend on `r₀` nor on the neighbourhood. -/
theorem InteriorExit.exists_exitChart (X : InteriorExit gM ι γ γ') : ∃ k > (0 : ℝ), ∀ r₀, (γ (-1)).1.1.2 < r₀ → r₀ < rPlus d m → ∀ O ∈ 𝓝 (γ' 0),
    ∃ (ε : ℝ) (φ : OpenPartialHomeomorph M (CoordSpace d)) (σ : TimeOrientation (gM.restrict (chartDomain φ))), ExitChart gM ι γ γ' r₀ k ε φ σ ∧ φ.source ⊆ O := by
  haveI := X.isCkExtension.setting.finiteDimensional
  haveI := X.isCkExtension.setting.smooth
  haveI := X.isCkExtension.setting.t2
  have hdim : Module.finrank ℝ E' = d + 1 := X.isCkExtension.finrank_eq.symm.trans (finrank_model d)
  obtain ⟨k, hk, h1⟩ := Metric.sbierski_lemma_2_4 hdim gM (n := ⊤) (by simp) X.timelike'
  refine ⟨k, hk, fun r₀ hγr h₀' O hO ↦ ?_⟩
  have h₀ : 0 < r₀ := (γ (-1)).1.2.1.trans hγr
  have hcl : IsClosed (ι '' auxSurface γ r₀) := ((isCompact_auxSurface h₀ h₀').image X.isIsometricMap.contMDiff.continuous).isClosed
  have hN : (ι '' auxSurface γ r₀)ᶜ ∈ 𝓝 (γ' 0) := hcl.isOpen_compl.mem_nhds fun ⟨x, _, hx⟩ ↦ X.notMem_range ⟨x, hx⟩
  obtain ⟨ε, φ, h2, h3, -, -, h4, -, -⟩ := h1 (coneDelta d) (coneDelta_pos d) _ (inter_mem hN hO)
  obtain ⟨σ, hσ⟩ := TimeOrientation.exists_isChartOrientation inf_ne_zero h2
  exact ⟨ε, φ, σ, ⟨hk, h2, h4, hσ, fun x hx hx' ↦ (h3 hx').1 (mem_image_of_mem ι hx)⟩, fun y hy ↦ (h3 hy).2⟩

namespace ExitChart

variable {k ε : ℝ} {φ : OpenPartialHomeomorph M (CoordSpace d)} {σ : TimeOrientation (gM.restrict (chartDomain φ))}
  (C : ExitChart gM ι γ γ' r₀ k ε φ σ) (X : InteriorExit gM ι γ γ')

section Basic

include C

omit hd hm in
theorem eps_pos : 0 < ε := C.near.pos

omit hd hm in
/-- `x₀` increases along `≪` of `Õ`. -/
theorem lt_coord {p q : chartDomain φ} (h : σ.causality.lt ⊤ p q) : φ p 0 < φ q 0 := by
  have h1 := (mem_conePlus (by norm_num)).1 ((C.orientation.cones inf_ne_zero C.near p q).2.1 h)
  rw [PiLp.sub_apply] at h1
  have := (by positivity : (0 : ℝ) ≤ 5 / 8 * ‖φ q - φ p‖).trans_lt h1
  linarith

omit hd hm in
theorem not_lt_self (p : chartDomain φ) : ¬ σ.causality.lt ⊤ p p := fun h ↦ lt_irrefl _ (C.lt_coord h)

include X

/-- The points of the axis, `-ε < s < 0`. -/
theorem axis_mem {s : ℝ} (hs : s ∈ Ioo (-ε) 0) : k * s ∈ Ico (-1 : ℝ) 0 ∧ ι (γ (k * s)) ∈ φ.source ∧ φ (ι (γ (k * s))) = s • stdVec 0 := by
  obtain ⟨h1, h2, h3⟩ := C.axis s ⟨hs.1, hs.2.le⟩
  have h4 : k * s ∈ Ico (-1 : ℝ) 0 := ⟨h1.1, mul_neg_of_pos_of_neg C.pos hs.2⟩
  rw [X.eqOn h4] at h2 h3
  exact ⟨h4, h2, h3⟩

/-- **The time orientation of `M_int` and that of `Õ` agree along `γ`** (`:1583`, « with respect to which `γ̃` is future directed »). -/
theorem axis_mem_agreeSet {s : ℝ} (hs : s ∈ Ioo (-ε) 0) : γ (k * s) ∈ TimeOrientation.agreeSet ι (intTime d m) σ := by
  have hι := X.isIsometricMap
  have hC := X.isPiecewiseTimelike
  refine (TimeOrientation.mem_agreeSet_or (σ := σ) hι (C.axis_mem X hs).2.1).resolve_right fun h ↦ ?_
  -- the segment of the axis from `s` to `s/2`
  have hs' : s / 2 ∈ Ioo (-ε) 0 := ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩
  have hk := C.pos
  have hsub : ∀ x ∈ Icc (k * s) (k * (s / 2)), x / k ∈ Ioo (-ε) 0 ∧ k * (x / k) = x := fun x hx ↦ by
    have e : k * (x / k) = x := by field_simp
    refine ⟨⟨hs.1.trans_le ?_, lt_of_le_of_lt ?_ hs'.2⟩, e⟩
    · rw [le_div_iff₀ hk]; linarith [hx.1]
    · rw [div_le_iff₀ hk]; linarith [hx.2]
  have hIsub : Icc (k * s) (k * (s / 2)) ⊆ Ico (-1) 0 := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hsub x hx
    exact h2 ▸ (C.axis_mem X h1).1
  have hlt : k * s < k * (s / 2) := by nlinarith [hs.2]
  have hS : γ '' Icc (k * s) (k * (s / 2)) ⊆ TimeOrientation.agreeSet ι (intTime d m) σ.reverse :=
    TimeOrientation.subset_agreeSet hι (isPreconnected_Icc.image γ ((hC.continuousOn inf_ne_zero).mono hIsub))
      (by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨h1, h2⟩ := hsub x hx
        exact h2 ▸ (C.axis_mem X h1).2.1)
      (mem_image_of_mem γ (left_mem_Icc.2 hlt.le)) h
  have h1 : (intTime d m).causality.lt ⟨_, TimeOrientation.isOpen_agreeSet (τ := intTime d m) (σ := σ.reverse) hι⟩ (γ (k * s)) (γ (k * (s / 2))) :=
    (hC.mono hIsub ordConnected_Icc).lt_of_lt inf_ne_zero (fun x hx ↦ hS (mem_image_of_mem γ hx)) (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
  have h2 := TimeOrientation.lt_of_lt_agreeSet hι (σ := σ.reverse) subset_rfl h1 (C.axis_mem X hs).2.1 (C.axis_mem X hs').2.1
  rw [TimeOrientation.reverse_lt_iff] at h2
  have h3 := C.lt_coord h2
  simp only [(C.axis_mem X hs).2.2, (C.axis_mem X hs').2.2, PiLp.smul_apply, smul_eq_mul] at h3
  simp at h3
  linarith [hs.2]

/-! ### (PastPreserving) -/

/-- **(PastPreserving)** (`:1591–1602`). `q` is a point of `M_int` with `ι(q) ∈ Õ`, where the time orientations of `M_int` and of `Õ` agree, and whose past is caught by `S_aux`. Then
`I⁻(ι(q), Õ) ⊆ ι(I⁻(q, M_int))`; and at the point `p` found the orientations agree, `r(p) < r₀`, and the past of `p` is caught: the theorem applies to `p` again. -/
theorem pastPreserving {q : Interior d m} (hq : q ∈ TimeOrientation.agreeSet ι (intTime d m) σ) (hqr : IsPastCaught γ r₀ q) (h₀' : r₀ < rPlus d m) {p' : chartDomain φ}
    (h : σ.causality.lt ⊤ p' ⟨ι q, hq.1⟩) : ∃ p, ι p = p' ∧ (intTime d m).causality.lt ⊤ p q ∧ p ∈ TimeOrientation.agreeSet ι (intTime d m) σ ∧ IsPastCaught γ r₀ p := by
  haveI := X.isCkExtension.setting.smooth
  haveI := X.isCkExtension.setting.t2
  haveI := X.isCkExtension.setting.finiteDimensional
  have hι := X.isIsometricMap
  have hιc : Continuous ι := hι.contMDiff.continuous
  have hinj := X.isCkExtension.isEmbedding.injective
  obtain ⟨c', hc', -, h0, h1⟩ := (TimeOrientation.causality_lt_iff_exists_curveOn_Icc (n := ∞) inf_ne_zero zero_lt_one).1 h
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hc'c : ContinuousOn (fun u ↦ (c' u).1) (Icc 0 1) := continuous_subtype_val.comp_continuousOn (hc'.continuousOn inf_ne_zero)
  -- a final piece of the curve that is in `ι(M_int)`, read in `M_int`
  have key : ∀ J ⊆ Icc (0 : ℝ) 1, J.OrdConnected → (1 : ℝ) ∈ J → (∃ s ∈ J, s < 1) → (∀ u ∈ J, (c' u).1 ∈ range ι) →
      ∃ c : ℝ → Interior d m, (intTime d m).IsPiecewiseTimelike ∞ J c ∧ (∀ u ∈ J, ι (c u) = c' u) ∧ c 1 = q ∧
        ∀ u ∈ J, c u ∈ TimeOrientation.agreeSet ι (intTime d m) σ ∧ (c u).1.1.2 < r₀ := by
    rintro J hJ hJo hJ1 ⟨s, hs, hs1⟩ hJr
    have h2 : gM.IsPiecewiseTimelikeCurve ∞ J fun u ↦ (c' u).1 :=
      ((Metric.isPiecewiseTimelikeCurve_iff σ inf_ne_zero).2 ⟨⟨s, hs, 1, hJ1, hs1.ne⟩, .inl (hc'.mono hJ hJo)⟩).opens_val
    obtain ⟨c, hc, he⟩ := hι.exists_lift X.isCkExtension.finrank_eq hinj inf_ne_zero X.isCkExtension.contMDiff h2 hJr
    have he : ∀ u ∈ J, ι (c u) = c' u := fun u hu ↦ (he hu).symm
    have hc1 : c 1 = q := hinj ((he 1 hJ1).trans (congrArg Subtype.val h1))
    have hcc : ContinuousOn c J := hc.piecewise.continuousOn inf_ne_zero hJo
    have hag : c '' J ⊆ TimeOrientation.agreeSet ι (intTime d m) σ :=
      TimeOrientation.subset_agreeSet hι (hJo.isPreconnected.image c hcc) (by rintro _ ⟨u, hu, rfl⟩; exact he u hu ▸ (c' u).2) ⟨1, hJ1, hc1⟩ hq
    let W : Opens (Interior d m) := ⟨_, TimeOrientation.isOpen_agreeSet (τ := intTime d m) (σ := σ) hι⟩
    -- it is future-directed
    have hfut : (intTime d m).IsPiecewiseTimelike ∞ J c := ((Metric.isPiecewiseTimelikeCurve_iff (intTime d m) inf_ne_zero).1 hc).2.resolve_right fun h3 ↦ by
      have h4 := h3.lt_of_lt inf_ne_zero (W := W) (fun u hu ↦ hag (mem_image_of_mem c hu)) hs hJ1 hs1
      rw [TimeOrientation.reverse_causality] at h4
      have h4 : (intTime d m).causality.lt W (c 1) (c s) := h4
      have h5 := TimeOrientation.lt_of_lt_agreeSet hι (W := W) subset_rfl h4 (he 1 hJ1 ▸ (c' 1).2) (he s hs ▸ (c' s).2)
      have h6 := C.lt_coord h5
      have h7 := C.lt_coord (hc'.lt_of_lt inf_ne_zero (W := ⊤) (fun _ _ ↦ trivial) (hJ hs) i1 hs1)
      simp only [he 1 hJ1, he s hs] at h6
      exact lt_asymm h6 h7
    refine ⟨c, hfut, he, hc1, fun u hu ↦ ⟨hag (mem_image_of_mem c hu), ?_⟩⟩
    -- the radius `r₀` is reached on `S_aux` only
    by_contra hr
    push Not at hr
    have hsub : Icc u 1 ⊆ J := hJo.out hu hJ1
    obtain ⟨w, hw, hwr⟩ : r₀ ∈ (fun s ↦ (c s).1.1.2) '' Icc u 1 :=
      intermediate_value_Icc' (hJ hu).2 ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).comp_continuousOn (hcc.mono hsub))
        ⟨by simp only [Function.comp_apply, hc1]; exact hqr.1.le, hr⟩
    have hwJ := hsub hw
    have hle : (intTime d m).causality.le ⊤ (c w) q := by
      rw [← hc1]
      rcases hw.2.eq_or_lt with h3 | h3
      · rw [h3]; exact (intTime d m).causality.le_refl trivial
      · exact (intTime d m).causality.le_of_lt (hfut.lt_of_lt inf_ne_zero (W := ⊤) (fun _ _ ↦ trivial) hwJ hJ1 h3)
    exact C.avoid _ (hqr.2 _ hle hwr) (he w hwJ ▸ (c' w).2)
  -- the curve does not leave `ι(M_int)`
  have hall : ∀ u ∈ Icc (0 : ℝ) 1, (c' u).1 ∈ range ι := by
    by_contra hex
    push Not at hex
    obtain ⟨u₀, hu₀, hu₀r⟩ := hex
    have hB : IsCompact (Icc (0 : ℝ) 1 ∩ (fun u ↦ (c' u).1) ⁻¹' (range ι)ᶜ) := isCompact_Icc.of_isClosed_subset
      (hc'c.preimage_isClosed_of_isClosed isClosed_Icc X.isCkExtension.isOpenEmbedding.isOpen_range.isClosed_compl) inter_subset_left
    obtain ⟨a, ⟨haI, har⟩, hmax⟩ := hB.exists_isGreatest ⟨u₀, hu₀, hu₀r⟩
    have ha1 : a < 1 := lt_of_le_of_ne haI.2 fun e ↦ (show (c' a).1 ∉ range ι from har) ⟨q, by rw [e]; exact (congrArg Subtype.val h1).symm⟩
    have hsub : Ioc a 1 ⊆ Icc 0 1 := fun u hu ↦ ⟨haI.1.trans hu.1.le, hu.2⟩
    obtain ⟨c, hc, he, -, hcr⟩ := key (Ioc a 1) hsub ordConnected_Ioc ⟨ha1, le_rfl⟩ ⟨(a + 1) / 2, ⟨by linarith, by linarith⟩, by linarith⟩ fun u hu ↦ by
      by_contra h2
      exact absurd (hmax ⟨hsub hu, h2⟩) (not_le.2 hu.1)
    obtain ⟨x, hx⟩ := int_exists_tendsto_past inf_ne_zero ha1 h₀' hc fun u hu ↦ (hcr u hu).2.le
    have h2 : Tendsto (fun u ↦ (c' u).1) (𝓝[>] a) (𝓝 (ι x)) := ((hιc.tendsto x).comp hx).congr' (by
      filter_upwards [Ioc_mem_nhdsGT ha1] with u hu using he u hu)
    have h3 : Tendsto (fun u ↦ (c' u).1) (𝓝[>] a) (𝓝 (c' a).1) := by
      have := (hc'c a haI).mono hsub
      rwa [ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsGT ha1] at this
    exact har ⟨x, tendsto_nhds_unique h2 h3⟩
  obtain ⟨c, hc, he, hc1, hcr⟩ := key _ subset_rfl ordConnected_Icc i1 ⟨0, i0, zero_lt_one⟩ hall
  have hlt : (intTime d m).causality.lt ⊤ (c 0) q := by
    have := hc.lt_of_lt inf_ne_zero (W := ⊤) (fun _ _ ↦ trivial) i0 i1 zero_lt_one
    rwa [hc1] at this
  exact ⟨c 0, (he 0 i0).trans (congrArg Subtype.val h0), hlt, (hcr 0 i0).1, hqr.of_le ((intTime d m).causality.le_of_lt hlt) (hcr 0 i0).2⟩

/-- **(PastPreserving) in coordinates**: every point `y` of the box below `φ̃(ι(q))`, in the open backward cone of opening `5/6` from it, is in `φ̃(ι(M_int))`. With `y = φ̃(ι(q)) - u ∂/∂x₀`,
`u > 0`, it is the vertical line of the chart below `ι(q)`. -/
theorem pastPreserving_cone {q : Interior d m} (hq : q ∈ TimeOrientation.agreeSet ι (intTime d m) σ) (hqr : IsPastCaught γ r₀ q) (h₀' : r₀ < rPlus d m) {y : CoordSpace d}
    (hy : y ∈ coordBox d ε) (h : φ (ι q) - y ∈ conePlus d (5 / 6)) :
    ∃ p, φ (ι p) = y ∧ ι p = φ.symm y ∧ (intTime d m).causality.lt ⊤ p q ∧ p ∈ TimeOrientation.agreeSet ι (intTime d m) σ ∧ IsPastCaught γ r₀ p := by
  have hyt := C.near.mem_target.2 hy
  have h1 : σ.causality.lt ⊤ ⟨φ.symm y, φ.map_target hyt⟩ ⟨ι q, hq.1⟩ := (C.orientation.cones inf_ne_zero C.near _ _).1 (by
    change φ (ι q) - φ (φ.symm y) ∈ _
    rwa [φ.right_inv hyt])
  obtain ⟨p, h2, h3⟩ := C.pastPreserving X hq hqr h₀' h1
  have h2 : ι p = φ.symm y := h2
  exact ⟨p, by rw [h2, φ.right_inv hyt], h2, h3⟩

/-- **The vertical line below a point**: for `q` as in `pastPreserving` and `u > 0`, the point `φ̃(ι(q)) - u ∂/∂x₀` of the box is in `φ̃(ι(M_int))`. It is what Step 3.1 (`:1982`) uses. -/
theorem vertical_mem_range {q : Interior d m} (hq : q ∈ TimeOrientation.agreeSet ι (intTime d m) σ) (hqr : IsPastCaught γ r₀ q) (h₀' : r₀ < rPlus d m) {u : ℝ} (hu : 0 < u)
    (hy : φ (ι q) - u • stdVec 0 ∈ coordBox d ε) : φ.symm (φ (ι q) - u • stdVec 0) ∈ range ι := by
  obtain ⟨p, -, h, -⟩ := C.pastPreserving_cone X hq hqr h₀' hy (by
    rw [sub_sub_cancel, mem_conePlus (by norm_num), norm_smul, Real.norm_of_nonneg hu.le]
    simp
    linarith)
  exact ⟨p, h⟩

/-- **« In the same connectedness component as `γ̃(]-ε, 0[)` »** (`:1595`) gives that the time orientations agree. -/
theorem mem_agreeSet_of_connected {q : Interior d m} {s : ℝ} (hs : s ∈ Ioo (-ε) 0) (hq : ι q ∈ connectedComponentIn (φ.source ∩ range ι) (ι (γ (k * s)))) :
    q ∈ TimeOrientation.agreeSet ι (intTime d m) σ := by
  set S := connectedComponentIn (φ.source ∩ range ι) (ι (γ (k * s))) with hS
  have hsub : S ⊆ φ.source ∩ range ι := connectedComponentIn_subset _ _
  have hemb := X.isCkExtension.isOpenEmbedding
  have h1 : IsPreconnected (ι ⁻¹' S) := (isPreconnected_connectedComponentIn).preimage_of_isOpenMap hemb.injective hemb.isOpenMap fun y hy ↦ (hsub hy).2
  exact TimeOrientation.subset_agreeSet X.isIsometricMap h1 (fun x hx ↦ (hsub hx).1)
    (mem_connectedComponentIn ⟨(C.axis_mem X hs).2.1, mem_range_self _⟩ : γ (k * s) ∈ ι ⁻¹' S) (C.axis_mem_agreeSet X hs) hq

/-- **(PastPreserving) as printed** (`:1592–1597`): `ι(q)` is in the connectedness component of `Õ ∩ ι(M_int)` that contains `γ̃(]-ε, 0[)`, and `q ∈ I⁺(I⁻(γ(]-1, 0[)) ∩ {r < r₀})`. Then
`I⁻(ι(q), Õ) ⊆ ι(I⁻(q, M_int))`. -/
theorem pastPreserving_printed (hγr : (γ (-1)).1.1.2 < r₀) (h₀' : r₀ < rPlus d m) {q : Interior d m} (hqU : ι q ∈ φ.source) {s : ℝ} (hs : s ∈ Ioo (-ε) 0)
    (hq : ι q ∈ connectedComponentIn (φ.source ∩ range ι) (ι (γ (k * s))))
    (hq' : ∃ p, (∃ s ∈ Ioo (-1 : ℝ) 0, (intTime d m).causality.lt ⊤ p (γ s)) ∧ p.1.1.2 < r₀ ∧ (intTime d m).causality.lt ⊤ p q) :
    ∀ p' : chartDomain φ, σ.causality.lt ⊤ p' ⟨ι q, hqU⟩ → p'.1 ∈ ι '' {p | (intTime d m).causality.lt ⊤ p q} := by
  obtain ⟨p, ⟨s', hs', h1⟩, h2, h3⟩ := hq'
  intro p' hp'
  obtain ⟨x, hx, hxq, -⟩ := C.pastPreserving X (C.mem_agreeSet_of_connected X hs hq)
    (X.isPastCaught_of_lt ((γ (-1)).1.2.1.trans hγr) h₀' hγr ⟨hs'.1.le, hs'.2⟩ h1 h2 h3) h₀' hp'
  exact ⟨x, hxq, hx⟩

/-! ### (FuturePastPreserving) -/

/-- **The confinement** (`:1623–1626`): for `-ε < a < b < 0`, a point `x` with `γ(k a) ≪ x ≪ γ(k b)` in `M_int` is sent to `Õ`, into the closed double cone of `φ̃` with vertices `(a, 0)` and
`0`; the time orientations agree there, and `γ̃(k a) ≪ ι(x) ≪ γ̃(k b)` in `Õ`. -/
theorem confinement {a b : ℝ} (ha : -ε < a) (hab : a < b) (hb : b < 0) {x : Interior d m} (h1 : (intTime d m).causality.lt ⊤ (γ (k * a)) x)
    (h2 : (intTime d m).causality.lt ⊤ x (γ (k * b))) :
    x ∈ TimeOrientation.agreeSet ι (intTime d m) σ ∧ φ (ι x) ∈ closedConeDiamond d (-a) ∧
      ∀ (hx : ι x ∈ φ.source) (ha' : ι (γ (k * a)) ∈ φ.source) (hb' : ι (γ (k * b)) ∈ φ.source),
        σ.causality.lt ⊤ ⟨ι (γ (k * a)), ha'⟩ ⟨ι x, hx⟩ ∧ σ.causality.lt ⊤ ⟨ι x, hx⟩ ⟨ι (γ (k * b)), hb'⟩ := by
  haveI := X.isCkExtension.setting.smooth
  haveI := X.isCkExtension.setting.t2
  have hι := X.isIsometricMap
  have hk := C.pos
  have haI : a ∈ Ioo (-ε) 0 := ⟨ha, hab.trans hb⟩
  have hbI : b ∈ Ioo (-ε) 0 := ⟨ha.trans hab, hb⟩
  have A := C.axis_mem X haI
  have B := C.axis_mem X hbI
  have ha1 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha2 : (1 / 2 : ℝ) < 1 := by norm_num
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have im : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  -- a curve from `γ(k a)` to `γ(k b)` through `x`
  obtain ⟨c, hc, hc0, hcm, hc1⟩ : ∃ c : ℝ → Interior d m, (intTime d m).IsPiecewiseTimelike ∞ (Icc 0 1) c ∧ c 0 = γ (k * a) ∧ c (1 / 2) = x ∧ c 1 = γ (k * b) := by
    obtain ⟨c₁, h3, -, h4, h5⟩ := (TimeOrientation.causality_lt_iff_exists_curveOn_Icc (n := ∞) inf_ne_zero ha1).1 h1
    obtain ⟨c₂, h6, -, h7, h8⟩ := (TimeOrientation.causality_lt_iff_exists_curveOn_Icc (n := ∞) inf_ne_zero ha2).1 h2
    let c : ℝ → Interior d m := fun u ↦ if u ≤ 1 / 2 then c₁ u else c₂ u
    have e1 : EqOn c c₁ (Icc 0 (1 / 2)) := fun u hu ↦ if_pos hu.2
    have e2 : EqOn c c₂ (Icc (1 / 2) 1) := fun u hu ↦ by
      rcases hu.1.eq_or_lt with h | h
      · rw [← h]; exact (if_pos le_rfl).trans (h5.trans h7.symm)
      · exact if_neg (not_le.2 h)
    have h9 := (h3.congr e1).union (h6.congr e2) (isGreatest_Icc ha1.le) (isLeast_Icc ha2.le)
    rw [Icc_union_Icc_eq_Icc ha1.le ha2.le] at h9
    exact ⟨c, h9, (e1 (left_mem_Icc.2 ha1.le)).trans h4, (e1 (right_mem_Icc.2 ha1.le)).trans h5, (e2 (right_mem_Icc.2 ha2.le)).trans h8⟩
  -- the piece of `γ`
  have hka : k * a < k * b := by nlinarith
  have htime : ∀ u ∈ Icc (0 : ℝ) 1, (k * b - k * a) * u + k * a ∈ Icc (k * a) (k * b) := fun u hu ↦ by
    have := sub_pos.2 hka
    exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hsub : Icc (k * a) (k * b) ⊆ Ico (-1) 0 := fun t ht ↦ ⟨A.1.1.trans ht.1, ht.2.trans_lt B.1.2⟩
  have hγ1 : (intTime d m).IsFutureDirectedCurve ∞ (Icc 0 1) fun u ↦ γ ((k * b - k * a) * u + k * a) := by
    have h3 := (X.isPiecewiseTimelike.mono hsub ordConnected_Icc).comp_affine inf_ne_zero (sub_pos.2 hka) (k * a)
    refine (TimeOrientation.isFutureDirectedCurve_iff inf_ne_zero).2 ⟨⟨0, i0, 1, i1, zero_ne_one⟩, ?_⟩
    convert h3 using 1
    ext u
    refine ⟨htime u, fun ⟨h5, h6⟩ ↦ ?_⟩
    have := sub_pos.2 hka
    constructor <;> nlinarith
  obtain ⟨-, -, -, -, Γ, hΓ⟩ := interior_isFutureOneConnected (d := d) (m := m) (k := ⊤) (by simp) (γ (k * a)) (γ (k * b)) _ c hγ1 (by simp) (by simp)
    ((TimeOrientation.isFutureDirectedCurve_iff inf_ne_zero).2 ⟨⟨0, i0, 1, i1, zero_ne_one⟩, hc⟩) hc0 hc1
  have h0b : (0 : ℝ) < -b := by linarith
  have hba : -b < -a := by linarith
  have hae : -a < ε := by linarith
  have hconf := timelikeHomotopy_mapsTo_chart inf_ne_zero inf_ne_zero C.near h0b hba hae (H := fun t u ↦ ι (Γ t u))
    (hι.contMDiff.continuous.comp_continuousOn hΓ.continuousOn)
    (fun t ht ↦ hι.isPiecewiseTimelikeCurve_comp (intTime d m) inf_ne_zero X.isCkExtension.contMDiff (hΓ.futureDirected t ht).1)
    (fun t ht ↦ by rw [hΓ.source t ht, neg_neg, ← A.2.2, φ.left_inv A.2.1]; simp)
    (fun t ht ↦ by rw [hΓ.target t ht, neg_neg, ← B.2.2, φ.left_inv B.2.1]; simp)
    (fun u hu ↦ by
      have hv := htime u hu
      rw [hΓ.eqOn_zero hu]
      have e : k * (((k * b - k * a) * u + k * a) / k) = (k * b - k * a) * u + k * a := by field_simp
      have h3 : ((k * b - k * a) * u + k * a) / k ∈ Ioo (-ε) 0 :=
        ⟨ha.trans_le (by rw [le_div_iff₀ hk]; linarith [hv.1]), lt_of_le_of_lt (by rw [div_le_iff₀ hk]; linarith [hv.2]) hb⟩
      have h4 := (C.axis_mem X h3).2.1
      rwa [e] at h4)
  have hcU : ∀ u ∈ Icc (0 : ℝ) 1, ι (c u) ∈ φ.source := fun u hu ↦ by
    have := hconf 1 i1 u hu; rwa [hΓ.eqOn_one hu] at this
  have hag : c '' Icc 0 1 ⊆ TimeOrientation.agreeSet ι (intTime d m) σ :=
    TimeOrientation.subset_agreeSet hι (isPreconnected_Icc.image c (hc.continuousOn inf_ne_zero)) (by rintro _ ⟨u, hu, rfl⟩; exact hcU u hu) ⟨0, i0, hc0⟩
      (C.axis_mem_agreeSet X haI)
  let W : Opens (Interior d m) := ⟨_, TimeOrientation.isOpen_agreeSet (τ := intTime d m) (σ := σ) hι⟩
  have hW : MapsTo c (Icc 0 1) W := fun u hu ↦ hag (mem_image_of_mem c hu)
  refine ⟨hcm ▸ hag (mem_image_of_mem c im), ?_, fun hx ha' hb' ↦ ⟨?_, ?_⟩⟩
  · have h3 := mem_closedConeDiamond_of_curve inf_ne_zero inf_ne_zero C.near h0b hba (c := fun u ↦ ι (c u))
      (hι.isPiecewiseTimelikeCurve_comp (intTime d m) inf_ne_zero X.isCkExtension.contMDiff
        ((TimeOrientation.isFutureDirectedCurve_iff inf_ne_zero).2 ⟨⟨0, i0, 1, i1, zero_ne_one⟩, hc⟩).1) hcU
      (by rw [hc0, neg_neg]; exact A.2.2) (by rw [hc1, neg_neg]; exact B.2.2) (1 / 2) im
    rwa [hcm] at h3
  · have h3 : (intTime d m).causality.lt W (γ (k * a)) x := by rw [← hc0, ← hcm]; exact hc.lt_of_lt inf_ne_zero hW i0 im ha1
    exact TimeOrientation.lt_of_lt_agreeSet hι subset_rfl h3 ha' hx
  · have h3 : (intTime d m).causality.lt W x (γ (k * b)) := by rw [← hc1, ← hcm]; exact hc.lt_of_lt inf_ne_zero hW im i1 ha2
    exact TimeOrientation.lt_of_lt_agreeSet hι subset_rfl h3 hx hb'

/-- **(FuturePastPreserving)** (`:1612–1626`), both inclusions, for `-ε < a < b < 0` (`y₀⁻`, `s`): `I⁻(γ̃(b), Õ) ∩ I⁺(γ̃(a), Õ) = ι(I⁻(γ(b), M_int) ∩ I⁺(γ(a), M_int))`, in the parameter of the
chart. -/
theorem futurePastPreserving (hγr : (γ (-1)).1.1.2 < r₀) (h₀' : r₀ < rPlus d m) {a b : ℝ} (ha : a ∈ Ioo (-ε) 0) (hb : b ∈ Ioo (-ε) 0) (hab : a < b) :
    {p' : M | ∃ h : p' ∈ φ.source, σ.causality.lt ⊤ ⟨p', h⟩ ⟨ι (γ (k * b)), (C.axis_mem X hb).2.1⟩ ∧ σ.causality.lt ⊤ ⟨ι (γ (k * a)), (C.axis_mem X ha).2.1⟩ ⟨p', h⟩} =
      ι '' {x | (intTime d m).causality.lt ⊤ x (γ (k * b)) ∧ (intTime d m).causality.lt ⊤ (γ (k * a)) x} := by
  have h₀ : 0 < r₀ := (γ (-1)).1.2.1.trans hγr
  ext p'
  constructor
  · rintro ⟨h, h1, h2⟩
    obtain ⟨x, rfl, h3, h4, h5⟩ := C.pastPreserving X (C.axis_mem_agreeSet X hb) (X.isPastCaught_curve h₀ h₀' hγr (C.axis_mem X hb).1) h₀' h1
    obtain ⟨y, h6, h7, -⟩ := C.pastPreserving X h4 h5 h₀' h2
    have h8 : y = γ (k * a) := X.isCkExtension.isEmbedding.injective h6
    exact ⟨x, ⟨h3, h8 ▸ h7⟩, rfl⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    obtain ⟨h3, -, h4⟩ := C.confinement X ha.1 hab hb.2 h2 h1
    obtain ⟨h5, h6⟩ := h4 h3.1 (C.axis_mem X ha).2.1 (C.axis_mem X hb).2.1
    exact ⟨h3.1, h6, h5⟩

/-- **(FuturePastPreserving2)** (`:1629–1635`): `I⁻(γ̃(0), Õ) ∩ I⁺(γ̃(a), Õ) = ι[(⋃_{-ε < s < 0} I⁻(γ(s), M_int)) ∩ I⁺(γ(a), M_int)]`, in the parameter of the chart. -/
theorem futurePastPreserving₂ (hγr : (γ (-1)).1.1.2 < r₀) (h₀' : r₀ < rPlus d m) {a : ℝ} (ha : a ∈ Ioo (-ε) 0) (h0 : γ' 0 ∈ φ.source) :
    {p' : M | ∃ h : p' ∈ φ.source, σ.causality.lt ⊤ ⟨p', h⟩ ⟨γ' 0, h0⟩ ∧ σ.causality.lt ⊤ ⟨ι (γ (k * a)), (C.axis_mem X ha).2.1⟩ ⟨p', h⟩} =
      ι '' {x | (∃ s ∈ Ioo (-ε) 0, (intTime d m).causality.lt ⊤ x (γ (k * s))) ∧ (intTime d m).causality.lt ⊤ (γ (k * a)) x} := by
  have hφ0 : φ (γ' 0) = 0 := by simpa using (C.axis 0 ⟨by linarith [C.eps_pos], le_rfl⟩).2.2
  have hk := C.pos
  ext p'
  constructor
  · rintro ⟨h, h1, h2⟩
    -- `≪` is open and `γ̃(k s) → γ̃(0)`
    have h3 : Tendsto (fun s : ℝ ↦ φ.symm (s • stdVec 0)) (𝓝[<] 0) (𝓝 (γ' 0)) := by
      have h4 : ContinuousAt φ.symm (φ (γ' 0)) := φ.continuousAt_symm (φ.map_source h0)
      rw [ContinuousAt, φ.left_inv h0, hφ0] at h4
      have h5 : Tendsto (fun s : ℝ ↦ s • (stdVec 0 : CoordSpace d)) (𝓝[<] 0) (𝓝 0) := by
        have : Tendsto (fun s : ℝ ↦ s • (stdVec 0 : CoordSpace d)) (𝓝 0) (𝓝 ((0 : ℝ) • stdVec 0)) := Continuous.tendsto (by fun_prop) 0
        rw [zero_smul] at this; exact this.mono_left nhdsWithin_le_nhds
      exact h4.comp h5
    have hO : {z : M | ∃ hz : z ∈ φ.source, σ.causality.lt ⊤ ⟨p', h⟩ ⟨z, hz⟩} ∈ 𝓝 (γ' 0) := by
      have h4 := φ.open_source.isOpenMap_subtype_val _ (σ.causality.isOpen_lt_right ⊤ ⟨p', h⟩)
      refine mem_of_superset (h4.mem_nhds ⟨⟨γ' 0, h0⟩, h1, rfl⟩) ?_
      rintro _ ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
    obtain ⟨s, ⟨hz, h4⟩, hs⟩ := ((h3.eventually hO).and (Ioo_mem_nhdsLT ha.2)).exists
    have hsI : s ∈ Ioo (-ε) 0 := ⟨ha.1.trans hs.1, hs.2⟩
    have e : φ.symm (s • stdVec 0) = ι (γ (k * s)) := by rw [← (C.axis_mem X hsI).2.2, φ.left_inv (C.axis_mem X hsI).2.1]
    have h5 : p' ∈ ι '' {x | (intTime d m).causality.lt ⊤ x (γ (k * s)) ∧ (intTime d m).causality.lt ⊤ (γ (k * a)) x} := by
      rw [← C.futurePastPreserving X hγr h₀' ha hsI hs.1]
      refine ⟨h, ?_, h2⟩
      have e' : (⟨φ.symm (s • stdVec 0), hz⟩ : chartDomain φ) = ⟨ι (γ (k * s)), (C.axis_mem X hsI).2.1⟩ := Subtype.ext e
      rwa [e'] at h4
    obtain ⟨x, h6, rfl⟩ := h5
    exact ⟨x, ⟨⟨s, hsI, h6.1⟩, h6.2⟩, rfl⟩
  · rintro ⟨x, ⟨⟨s, hs, h1⟩, h2⟩, rfl⟩
    -- a later time of the axis
    have hs' : max s (a / 2) ∈ Ioo (-ε) 0 := ⟨hs.1.trans_le (le_max_left _ _), max_lt hs.2 (by linarith [ha.2])⟩
    have has : a < max s (a / 2) := lt_of_lt_of_le (by linarith [ha.2]) (le_max_right _ _)
    have h3 : (intTime d m).causality.lt ⊤ x (γ (k * max s (a / 2))) := by
      rcases (le_max_left s (a / 2)).eq_or_lt with h | h
      · rwa [← h]
      · exact (intTime d m).causality.lt_trans h1 (X.lt (C.axis_mem X hs).1 (C.axis_mem X hs').1 (by nlinarith))
    obtain ⟨h4, -, h5⟩ := C.confinement X ha.1 has hs'.2 h2 h3
    obtain ⟨h6, h7⟩ := h5 h4.1 (C.axis_mem X ha).2.1 (C.axis_mem X hs').2.1
    refine ⟨h4.1, σ.causality.lt_trans h7 ((C.orientation.cones inf_ne_zero C.near _ _).1 ?_), h6⟩
    have hw : ∀ w : ℝ, w < 0 → 5 / 6 * ‖w • (stdVec 0 : CoordSpace d)‖ < (-(w • (stdVec 0 : CoordSpace d))) 0 := fun w hw ↦ by
      rw [norm_smul, Real.norm_of_nonpos hw.le]
      simp
      linarith
    rw [(C.axis_mem X hs').2.2, hφ0, zero_sub, mem_conePlus (by norm_num), norm_neg]
    exact hw _ hs'.2

/-- **The closure of `K` lies in the chart** (used at `:1751`), in the closed double cone of `φ̃` with vertices `(a, 0)` and `0`; `K` is `sepSet γ (k a) b`. -/
theorem closure_sepSet {a b : ℝ} (ha : a ∈ Ioo (-ε) 0) {x : Interior d m} (hx : x ∈ closure (sepSet γ (k * a) b)) :
    ι x ∈ φ.source ∧ φ (ι x) ∈ closedConeDiamond d (-a) := by
  haveI := X.isCkExtension.setting.t2
  obtain ⟨hK, hKb⟩ := isCompact_closedConeDiamond (d := d) (s := -a) (ε := ε) ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hKt : closedConeDiamond d (-a) ⊆ φ.target := fun y hy ↦ C.near.mem_target.2 (hKb hy)
  have hcl : IsClosed (ι ⁻¹' (φ.symm '' closedConeDiamond d (-a))) :=
    (hK.image_of_continuousOn (φ.continuousOn_symm.mono hKt)).isClosed.preimage X.isIsometricMap.contMDiff.continuous
  have hsub : sepSet γ (k * a) b ⊆ ι ⁻¹' (φ.symm '' closedConeDiamond d (-a)) := by
    rintro y ⟨⟨s, hs, h1⟩, h2, -⟩
    have hk := C.pos
    -- a time of the axis after `s` and `a`
    have h3 : max (s / k) a < 0 := max_lt (div_neg_of_neg_of_pos hs.2 hk) ha.2
    obtain ⟨b', hb1, hb2⟩ := exists_between h3
    have hb'I : b' ∈ Ioo (-ε) 0 := ⟨ha.1.trans ((le_max_right _ _).trans_lt hb1), hb2⟩
    have h4 : s < k * b' := by have := (le_max_left (s / k) a).trans_lt hb1; rw [div_lt_iff₀ hk] at this; linarith
    obtain ⟨h5, h6, -⟩ := C.confinement X ha.1 ((le_max_right _ _).trans_lt hb1) hb2 h2 ((intTime d m).causality.lt_trans h1 (X.lt hs (C.axis_mem X hb'I).1 h4))
    exact ⟨_, h6, φ.left_inv h5.1⟩
  obtain ⟨y, hy, e⟩ := closure_minimal hsub hcl hx
  rw [← e]
  exact ⟨φ.map_target (hKt hy), by rw [φ.right_inv (hKt hy)]; exact hy⟩

end Basic

end ExitChart

/-! ### The choice of `y₀⁻` -/

omit hd in
/-- **The choice of `y₀⁻`** (`:1607`): for `0 < s < ε/5` the closed double cone of opening `5/8` with vertices `(-s, 0)` and `0` is in the open double cone of opening `6/7` with vertices
`x^± = (±3ε/4, 0)`. -/
theorem closedConeDiamond_subset {s ε : ℝ} (hs : 0 < s) (hsε : s < ε / 5) {y : CoordSpace d} (hy : y ∈ closedConeDiamond d s) :
    y - (3 / 4 * ε) • stdVec 0 ∈ coneMinus d (6 / 7) ∧ y - (-(3 / 4 * ε)) • stdVec 0 ∈ conePlus d (6 / 7) := by
  obtain ⟨h1, h2⟩ := hy
  have hn : ∀ c : ℝ, ‖y + c • stdVec 0‖ ^ 2 = ‖y‖ ^ 2 + 2 * c * y 0 + c ^ 2 := fun c ↦ by
    rw [norm_add_sq_real, inner_smul_right, inner_stdVec_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp; ring
  have hy0 : y 0 ≤ 0 := by linarith [norm_nonneg y]
  have hys : 0 ≤ y 0 + s := by linarith [norm_nonneg (y + s • stdVec 0)]
  -- `|y′|² ≤ (39/25) (s/2)²`
  have h3 : (5 / 8 * ‖y‖) ^ 2 ≤ (y 0) ^ 2 := by rw [← neg_sq (y 0)]; exact pow_le_pow_left₀ (by positivity) h2 2
  have h4 : (5 / 8 * ‖y + s • stdVec 0‖) ^ 2 ≤ (y 0 + s) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, hn] at h4
  rw [mul_pow] at h3
  have h5 : ‖y‖ ^ 2 - y 0 ^ 2 ≤ 39 / 100 * s ^ 2 := by
    rcases le_total (-(y 0)) (s / 2) with h | h
    · nlinarith
    · nlinarith
  have hε : 0 < ε := by linarith
  constructor
  · rw [mem_coneMinus (by norm_num), sub_eq_add_neg, ← neg_smul]
    have h6 : (6 / 7 * ‖y + (-(3 / 4 * ε)) • stdVec 0‖) ^ 2 < (3 / 4 * ε - y 0) ^ 2 := by rw [mul_pow, hn]; nlinarith
    have h7 := lt_of_pow_lt_pow_left₀ 2 (by linarith) h6
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, if_true, mul_one]
    linarith
  · rw [mem_conePlus (by norm_num), neg_smul, sub_neg_eq_add]
    have h6 : (6 / 7 * ‖y + (3 / 4 * ε) • stdVec 0‖) ^ 2 < (y 0 + 3 / 4 * ε) ^ 2 := by rw [mul_pow, hn]; nlinarith
    have h7 := lt_of_pow_lt_pow_left₀ 2 (by linarith) h6
    simpa using h7

end Schwarzschild
end Lorentz
