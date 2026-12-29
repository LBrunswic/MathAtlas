import GX.BBS.FutPastConverse
import GX.BBS.FutPastLine
import GX.BBS.SingularCausality

/-!
# BBS § 6, the causality of a singular AdS spacetime with massive particles only: `I^±_U(x)` is a neighbourhood of each of its points on a time-like singular line (`κ = −1`), so a lean-causal `Causal.Causality`; the time-like `ℍ^±(𝔢(L))` is open at its apex

Target `T-bbs-s6-timelike-causality` (`roadmap/roadmap.toml`; research target on the prose of
§ 6, no label, so nothing is marked; DEC-213, DEC-214, DEC-259 (b), (c), DEC-260), on
`T-bbs-futpast-converse-semisimple`, `T-bbs-futpast-line-points` and `T-bbs-ads-loc-trans`. Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.1040–1046 and l.2266–2277. Imports the strict
`GX.BBS.FutPastConverse`, `GX.BBS.FutPastLine` and `GX.BBS.SingularCausality` only. **0 `sorry`**,
standard axioms only. It closes, at `κ = −1`, the two tagged `sorry`s of
`GXScaffold.BBS.SingularCausalityOpen` (`lt_right_mem_nhds_of_line`, `lt_left_mem_nhds_of_line`),
which keep their `κ ≤ 0` statements, proved by cases (`κ = −1` here, `κ ≠ −1` one tagged `sorry`).

> It follows that the causality relation in the neighborhood of a point in a time-like singular
> line has the same feature than the causality relation near a regular point: the local past and
> the local future are non-empty connected open subsets, bounded by light-like geodesics.
> (l.1043–1045)
>
> We already observed in section~\ref{sub.futpast} that the usual notions of causality (causal
> curves, future, past, time functions...) in regular Lorentzian manifolds still hold. (l.2266–2268)
>
> In all this section $M$ denotes a singular AdS manifold admitting as singularities only massive
> particules and no interaction. (l.2276–2277)

## Main declarations

* **`ℍ^±(𝔢(L))` is open** (§ 1, every `p`): `GX.GammaLinkCircle.DevData.hypPart_mem_nhds_north`,
  `…_south` (a neighbourhood of the apex `±p̄` when `±p ∈ ℍ²_b`: the invariants `⟨p, w(s)⟩`,
  `Q(w(s))` of the lift are bounded, `exists_bound_vlift`, so `cos t p + sin t w(s)` stays in the
  cone for small `t`, uniformly in `s`, `GX.hypCone_arcComb_of_bound`), hence
  `…isOpen_hypPart_all` and `…isOpen_hypPart_of_timelike` (HSFutPast SCOPE (b), « open at the
  apex »); `GX.isOpen_suspCone`.
* **Small centring translations** (§ 2, `κ = −1`, `Q(p) < 0`): `…centrePH_singLine_zero` (the
  translation centring `singLine L c` sends the vertex to `singLine L (−c)`, `μ = c/2`);
  `…exists_trMap_ball` (for small parameters a small ball around the vertex lies in the source and
  is sent into a given ball, uniformly: the tube lemma over the compact `L`); `…tendsto_centrePH`
  (`centrePH (−1) c → id` pointwise as `c → 0`, the parameter continuity of `trPH`).
* **The relay** (§ 3, `κ = −1`): `…exists_line_relay` — a point `z` of `e(ℍ^∓)` near the vertex is
  joined (time-like, inside a given ball) to a line point `w = singLine L c` on its side, and `w` to
  every point of a neighbourhood of the vertex (`DirJoin b`: in the direction `b`).
* **Openness and the causality** (§ 4, `κ = −1`): for every singular AdS structure
  `A : SingularKStructure (−1) M`, `GX.SingularChartStructure.lt_right_mem_nhds_of_timelike`,
  `…lt_left_mem_nhds_of_timelike` (`I^±_U(x)` is a neighbourhood of each of its points with a local
  model of time-like link, singular or not), and
  **`GX.SingularChartStructure.adsTimelikeCausality`** (`hA : A.HasTimelikeLines`), with
  `adsTimelikeCausality_toPrecausality : … = A.precausality` (`rfl`).
* **Instance** (§ 4): `GX.exists_adsTimelikeCausality_lt` — the local model `e(𝔢(L))` of a
  time-like line has time-like lines, and two of its singular points are chronologically related in
  its `adsTimelikeCausality`.

## Hypothesis checklist

| BBS / target | here |
|---|---|
| « singular AdS manifold » (l.2276) | ✓ every singular κ-structure at `κ = −1` (`SingularKStructure (−1) M`) |
| « only massive particules and no interaction » (l.2277) | ✓ `HasTimelikeLines`: every singular point has a local model `e(𝔢(L))` with `Q(p) < 0` |
| the local future and past « open » (l.1044) | ✓ for the chain precausality of record (DEC-213, DEC-260): `I^±_U(x)` is a neighbourhood of each of its points, every open `U`, every `x` |
| « non-empty connected … bounded by light-like geodesics » (l.1044–1045) | not here (FutPastLine `bbsprop_classising_line`: non-empty connected; the geodesic boundary: HSFutPast SCOPE (b)) |
| « the usual notions of causality … still hold » (l.2267) | ✓ a lean-causal `Causal.Causality` (`adsTimelikeCausality`) |

## SCOPE (disclosed)

* **(a) Reading** (DEC-213, the planner's, for the master to record): the strict Causality of
  record is at `κ = −1`, the AdS case of § 6 (l.2276), because FutPast's vertex futures
  (`chronFuture_vertex`, `suspCone_subset_radial`) and FutPastConverse's
  `futIn_subset_of_vertex`, on which the proof rests, are proved at `κ = −1` only; the `κ ≤ 0`
  statements stay in `GXScaffold.BBS.SingularCausalityOpen` (`κ ≠ −1`: one tagged `sorry` each).
* **(b) Not here.** Light-like and space-like lines (the hypothesis is `Q(p) < 0` throughout;
  interactions are excluded by `HasTimelikeLines`); the causal `J^±` (only `I^±` is opened); the
  geodesic boundary of `I^±`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `337f2ca`
through `GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology Relation NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The time-like `ℍ^±(𝔢(L))` is open at its apex -/

section HSOpen

theorem isFutureTimelike_arcComb_of_bound {P : 𝕄} (hP : Causal.Flat.IsFutureTimelike P) (K : ℝ) :
    ∃ η > 0, ∀ w : 𝕄, |Causal.Flat.minkB P w| ≤ K → |Causal.Flat.minkQ w| ≤ K →
      ∀ t ∈ Icc (0 : ℝ) η, Causal.Flat.IsFutureTimelike (arcComb P w t) := by
  set c := -Causal.Flat.minkQ P with hc
  have hc0 : 0 < c := by have := hP.2; linarith
  set K' := max K 0 + 1
  have hK' : 0 < K' := by have := le_max_right K 0; linarith
  refine ⟨min (1 / 2) (c / (8 * K')), lt_min (by norm_num) (by positivity), fun w hB hQw t ht => ?_⟩
  have hQ : ∀ t ∈ Icc (0 : ℝ) (min (1 / 2) (c / (8 * K'))),
      Causal.Flat.minkQ (arcComb P w t) < 0 := by
    intro t ht
    have ht1 : t ≤ 1 / 2 := ht.2.trans (min_le_left _ _)
    have ht2 : t ≤ c / (8 * K') := ht.2.trans (min_le_right _ _)
    have hs0 : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [Real.pi_gt_three])
    have hst : Real.sin t ≤ t := Real.sin_le ht.1
    have hcs := Real.cos_sq_add_sin_sq t
    have hco : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
    have hBK : |Causal.Flat.minkB P w| ≤ K' := hB.trans (by have := le_max_left K 0; linarith)
    have hQK : |Causal.Flat.minkQ w| ≤ K' := hQw.trans (by have := le_max_left K 0; linarith)
    unfold arcComb
    rw [minkQ_smul_add_smul]
    unfold trQf
    have e1 : 2 * Real.cos t * Real.sin t * Causal.Flat.minkB P w ≤ 2 * Real.sin t * K' := by
      have : Real.cos t * Causal.Flat.minkB P w ≤ K' := by
        have := abs_mul (Real.cos t) (Causal.Flat.minkB P w)
        have h2 : |Real.cos t| * |Causal.Flat.minkB P w| ≤ 1 * K' :=
          mul_le_mul hco hBK (abs_nonneg _) zero_le_one
        linarith [le_abs_self (Real.cos t * Causal.Flat.minkB P w)]
      nlinarith
    have e2 : Real.sin t ^ 2 * Causal.Flat.minkQ w ≤ Real.sin t * K' := by
      have : Causal.Flat.minkQ w ≤ K' := (le_abs_self _).trans hQK
      have hs1 : Real.sin t ≤ 1 := by linarith
      have h1 := mul_le_mul_of_nonneg_left this (sq_nonneg (Real.sin t))
      have h2 : Real.sin t ^ 2 * K' ≤ Real.sin t * K' :=
        mul_le_mul_of_nonneg_right (by nlinarith) hK'.le
      linarith
    have e3 : Real.sin t * K' ≤ c / 8 := by
      calc Real.sin t * K' ≤ c / (8 * K') * K' := mul_le_mul_of_nonneg_right (hst.trans ht2) hK'.le
        _ = c / 8 := by field_simp
    have e4 : Real.sin t ^ 2 ≤ 1 / 4 := by nlinarith
    have e5 : Real.cos t ^ 2 * Causal.Flat.minkQ P = -c + Real.sin t ^ 2 * c := by
      rw [hc]; nlinarith
    nlinarith
  refine ⟨?_, hQ t ht⟩
  -- the time component never vanishes, and starts positive
  set g : ℝ → ℝ := fun t => (arcComb P w t).1
  have hg : Continuous g := by
    show Continuous fun t => (Real.cos t • P + Real.sin t • w).1
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    fun_prop
  have hne : ∀ t ∈ Icc (0 : ℝ) (min (1 / 2) (c / (8 * K'))), g t ≠ 0 := fun t ht h => by
    have h1 := hQ t ht
    have h2 := Causal.Flat.minkQ_nonneg_of_fst_eq_zero h
    linarith
  have hg0 : g 0 = P.1 := by
    show (Real.cos 0 • P + Real.sin 0 • w).1 = P.1
    simp
  by_contra hpos
  push Not at hpos
  have hiv := intermediate_value_Icc' ht.1 hg.continuousOn
  obtain ⟨t', ht', h0⟩ := hiv ⟨hpos, by rw [hg0]; exact hP.1.le⟩
  exact hne t' ⟨ht'.1, ht'.2.trans ht.2⟩ h0

/-- **Small angles stay in the cone, uniformly**: if `P` lies in the open cone `HypCone b`, there
is `η > 0` with `cos t P + sin t w` in the cone for every `t ∈ [0, η]` and every `w` whose
invariants `⟨P, w⟩`, `Q(w)` are bounded by `K`. -/
theorem hypCone_arcComb_of_bound {b : Bool} {P : 𝕄} (hP : HypCone b P) (K : ℝ) :
    ∃ η > 0, ∀ w : 𝕄, |Causal.Flat.minkB P w| ≤ K → |Causal.Flat.minkQ w| ≤ K →
      ∀ t ∈ Icc (0 : ℝ) η, HypCone b (arcComb P w t) := by
  cases b
  · obtain ⟨η, hη, h⟩ := isFutureTimelike_arcComb_of_bound (P := -P) hP K
    refine ⟨η, hη, fun w hB hQ t ht => ?_⟩
    have := h (-w) (by rwa [Causal.Flat.minkB_neg_left, Causal.Flat.minkB_neg_right, neg_neg])
      (by rwa [Causal.Flat.minkQ_neg]) t ht
    show Causal.Flat.IsFutureTimelike (-arcComb P w t)
    convert this using 1
    simp [arcComb, smul_neg]; abel
  · exact isFutureTimelike_arcComb_of_bound hP K

/-- The cone over an open set is open. -/
theorem isOpen_suspCone {S : Type*} [TopologicalSpace S] {H : Set S} (hH : IsOpen H) :
    IsOpen (suspCone H) :=
  Susp.isOpen_image_mk (hH.prod isOpen_Ioi) fun _ hq => hq.2

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- The invariants `⟨p, w(s)⟩`, `Q(w(s))` of the lift are bounded. -/
theorem exists_bound_vlift : ∃ K : ℝ, ∀ s : ℝ,
    |Causal.Flat.minkB (C.pt : 𝕄) (Δ.vlift s)| ≤ K ∧ |Causal.Flat.minkQ (Δ.vlift s)| ≤ K := by
  haveI : CompactSpace L := (Classical.choice C.isCircle).symm.compactSpace
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn Δ.continuous_liftBQ.continuousOn
  refine ⟨K, fun s => ?_⟩
  have h := hK (Δ.E s) trivial
  rw [Δ.liftBQ_E s] at h
  exact ⟨(norm_fst_le _).trans h, (norm_snd_le _).trans h⟩

theorem hypPart_mem_nhds_north {b : Bool} (hb : C.pt ∈ HS.piece 2 (hypPiece b)) :
    haveI := C.nonempty
    Δ.hypPart b ∈ 𝓝 (BiSusp.north L) := by
  haveI := C.nonempty
  obtain ⟨K, hK⟩ := Δ.exists_bound_vlift
  obtain ⟨η, hη, h⟩ := hypCone_arcComb_of_bound ((mem_piece_hypPiece_iff _ b).1 hb) K
  refine Filter.mem_of_superset ((isOpen_lt BiSusp.continuous_ht continuous_const).mem_nhds
    (show BiSusp.ht (BiSusp.north L) < η by simp [BiSusp.north, hη])) fun x hx => ?_
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
  obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
  refine ⟨(s, t), ?_, rfl⟩
  rw [Δ.mem_hypLift_iff]
  have hx' : (t : ℝ) < η := by simpa using hx
  exact h _ (hK s).1 (hK s).2 t ⟨t.2.1, hx'.le⟩

theorem hypPart_mem_nhds_south {b : Bool} (hb : -C.pt ∈ HS.piece 2 (hypPiece b)) :
    haveI := C.nonempty
    Δ.hypPart b ∈ 𝓝 (BiSusp.south L) := by
  haveI := C.nonempty
  obtain ⟨K, hK⟩ := Δ.exists_bound_vlift
  have hb' : HypCone b (-(C.pt : 𝕄)) := by
    rw [← coe_neg_sphere]; exact (mem_piece_hypPiece_iff _ b).1 hb
  obtain ⟨η, hη, h⟩ := hypCone_arcComb_of_bound hb' K
  refine Filter.mem_of_superset ((isOpen_lt continuous_const BiSusp.continuous_ht).mem_nhds
    (show Real.pi - η < BiSusp.ht (BiSusp.south L) by simp [BiSusp.south, hη])) fun x hx => ?_
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
  obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
  refine ⟨(s, t), ?_, rfl⟩
  rw [Δ.mem_hypLift_iff]
  have hx' : Real.pi - η < (t : ℝ) := by simpa using hx
  have key := h (Δ.vlift s) (by rw [Causal.Flat.minkB_neg_left, abs_neg]; exact (hK s).1) (hK s).2
    (Real.pi - t) ⟨by linarith [t.2.2], by linarith⟩
  convert key using 1
  simp only [arcComb, Real.cos_pi_sub, Real.sin_pi_sub, smul_neg, neg_smul,
    neg_neg]

theorem isOpen_hypPart_all (b : Bool) : IsOpen (Δ.hypPart b) := by
  haveI := C.nonempty
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  by_cases hxp : x ∈ BiSusp.poles L
  · rcases hxp with h | h
    · have hxn : x = BiSusp.north L := by
        obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
        rw [BiSusp.north, BiSusp.mk_eq_mk]
        exact Or.inr (Or.inl ⟨by simpa using h, rfl⟩)
      subst hxn
      exact Δ.hypPart_mem_nhds_north ((Δ.north_mem_hypPart_iff b).1 hx)
    · have hxs : x = BiSusp.south L := by
        obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
        rw [BiSusp.south, BiSusp.mk_eq_mk]
        exact Or.inr (Or.inr ⟨by simpa using h, rfl⟩)
      subst hxs
      exact Δ.hypPart_mem_nhds_south ((Δ.south_mem_hypPart_iff b).1 hx)
  · set A := Δ.hypLift b ∩ {q | 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < Real.pi}
    have hA : IsOpen A := (Δ.isOpen_hypLift b).inter
      ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
    have hO := Δ.isOpen_cov_image hA fun q hq => hq.2
    refine Filter.mem_of_superset (hO.mem_nhds ?_) (image_mono inter_subset_left)
    obtain ⟨q, hq, rfl⟩ := hx
    refine ⟨q, ⟨hq, ?_⟩, rfl⟩
    have h0 := BiSusp.notMem_poles_iff.1 hxp
    simpa [cov] using h0

/-- **The time-like `ℍ^±(𝔢(L))` is open** (l.1044–1045, « open subsets »; HSFutPast SCOPE (b),
the clause « open at the apex »). -/
theorem isOpen_hypPart_of_timelike (_hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (b : Bool) :
    IsOpen (Δ.hypPart b) :=
  Δ.isOpen_hypPart_all b

end GammaLinkCircle.DevData

end HSOpen

/-! ## 2. Translations along a time-like line by small parameters, `κ = −1` -/

section Transl

/-- The denominator of the clamp `clampK`, `τ` clamped below at `−1/2`, never vanishes. -/
theorem one_add_max_ne_zero (a τ : ℝ) : 1 + max (min a 1) (max τ (-1 / 2)) ≠ 0 := by
  have h1 := le_max_right (min a 1) (max τ (-1 / 2))
  have h2 := le_max_right τ (-1 / 2)
  linarith

/-- The denominator `D(μ) = 1 − Q μ²` of `R_μ` at `κ = −1`, `Q < 0`, never vanishes. -/
theorem one_add_neg_ne_zero {Q : ℝ} (hQ : Q < 0) (μ : ℝ) : 1 + -1 * Q * μ ^ 2 ≠ 0 := by
  have : 0 ≤ -1 * Q * μ ^ 2 := by have := sq_nonneg μ; nlinarith
  linarith

/-- The six-parameter coordinates of the translation, `τ` clamped below at `−1/2`. -/
theorem continuous_trA_param {Q : ℝ} (hQ : Q < 0) :
    Continuous fun x : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      trA (-1) Q x.1 (max x.2.1 (-1 / 2)) x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have h1 := continuous_kStrX
  have h2 := continuous_kStrM
  unfold trA trX' trX trQf trBf clampK
  fun_prop (disch := first | exact fun _ => one_add_max_ne_zero _ _ |
    exact fun _ => one_add_neg_ne_zero hQ _)

/-- The `W`-coordinate, the same parameters. -/
theorem continuous_trB_param {Q : ℝ} (hQ : Q < 0) :
    Continuous fun x : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      trB (-1) Q x.1 (max x.2.1 (-1 / 2)) x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have h1 := continuous_kStrX
  have h2 := continuous_kStrM
  unfold trB trX' trX trQf trBf clampK
  fun_prop (disch := first | exact fun _ => one_add_max_ne_zero _ _ |
    exact fun _ => one_add_neg_ne_zero hQ _)

/-- The `x₀`-coordinate of `R_μ Ξ₋₁`, continuous in `μ` as well. -/
theorem continuous_trX'_param {Q : ℝ} (hQ : Q < 0) :
    Continuous fun x : ℝ × ℝ × ℝ × ℝ × ℝ =>
      trX' (-1) Q x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have h1 := continuous_kStrX
  have h2 := continuous_kStrM
  unfold trX' trX trQf trBf
  fun_prop (disch := exact fun _ => one_add_neg_ne_zero hQ _)

/-- **The trivial translation is the identity** on its source (`μ = τ = 0`, `trX > 0`). -/
theorem trA_zero_zero {κ Q b q α β : ℝ} (h : 0 < trX κ Q b q α β) :
    trA κ Q 0 0 b q α β = α ∧ trB κ Q 0 0 b q α β = β := by
  have hX' : trX' κ Q 0 b q α β = trX κ Q b q α β := by simp [trX']
  have key : clampK 0 (trX κ Q b q α β) * kStrM (κ * trQf Q b q α β) = 1 := by
    unfold clampK
    rw [max_eq_left (le_min h.le zero_le_one)]
    unfold trX
    set y := κ * trQf Q b q α β
    rcases le_or_gt y 0 with hy | hy
    · have h1 : 1 ≤ kStrX y := by
        rw [kStrX_of_nonpos hy]; exact Real.one_le_sqrt.2 (by linarith)
      rw [min_eq_right h1, kStrM_of_nonpos hy]; norm_num
    · have h1 : kStrX y ≤ 1 := by
        rw [kStrX_of_pos hy, div_le_one (by positivity)]; linarith
      rw [min_eq_left h1, kStrX_of_pos hy, kStrM_of_pos hy]
      field_simp
      ring
  constructor
  · unfold trA
    rw [hX']
    simp only [mul_zero, zero_div, neg_zero, zero_mul, add_zero]
    rw [← mul_assoc, key, one_mul]
  · unfold trB
    rw [hX', ← mul_assoc, key, one_mul]

/-- The parameter `μ_s` of the centring translation is continuous in `s`. -/
theorem continuous_kTrMu (κ : ℝ) (P : 𝕄) : Continuous (kTrMu κ P) := by
  have hy : Continuous fun s : ℝ => κ * Causal.Flat.minkQ (s • P) := by
    exact continuous_const.mul
      (Causal.Flat.continuous_minkQ.comp (continuous_id.smul continuous_const))
  unfold kTrMu
  refine ((continuous_kStrM.comp hy).mul continuous_id).div
    (continuous_const.add (continuous_kStrX.comp hy)) fun s => ?_
  have := neg_one_lt_kStrX (κ * Causal.Flat.minkQ (s • P))
  linarith

theorem kTrMu_zero (κ : ℝ) (P : 𝕄) : kTrMu κ P 0 = 0 := by
  simp [kTrMu]

/-- The clamp `τ_s` of the centring translation is continuous in `s`. -/
theorem continuous_trTau (κ : ℝ) (P : 𝕄) : Continuous (trTau κ P) := by
  have hy : Continuous fun s : ℝ => κ * Causal.Flat.minkQ (s • P) := by
    exact continuous_const.mul
      (Causal.Flat.continuous_minkQ.comp (continuous_id.smul continuous_const))
  unfold trTau
  exact (((continuous_kStrX.comp hy).sub continuous_const).div_const _).min continuous_const

theorem trTau_zero (κ : ℝ) (P : 𝕄) : trTau κ P 0 = 0 := by
  simp [trTau, kStrX_of_nonpos (le_refl (0:ℝ))]


variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

local notation "Pt" => ((C.pt : HS 2) : 𝕄)
local notation "Qp" => Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄)

omit [TopologicalSpace L] in
/-- The radius of the point `pagePt σ a b`. -/
theorem pagePt_r (σ : L) (a b : ℝ) : (pagePt σ a b).r = Real.toNNReal √(a ^ 2 + b ^ 2) := rfl

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

theorem exists_trMap_ball (hQ : Qp < 0) {δ₂ : ℝ≥0} (hδ₂ : 0 < δ₂) :
    ∃ δ₁ : ℝ≥0, 0 < δ₁ ∧ ∃ η > 0, ∀ μ τ : ℝ, |μ| < η → |τ| < η →
      ∀ z : Susp (BiSusp L), z.r < δ₁ → z ∈ Δ.trSrc (-1) μ τ ∧ (Δ.trMap (-1) μ τ z).r < δ₂ := by
  haveI : CompactSpace L := (Classical.choice C.isCircle).symm.compactSpace
  set F : (ℝ × ℝ × ℝ × ℝ) × L → Prop := fun z =>
    max z.1.2.1 (-1 / 2) < trX (-1) Qp (Δ.liftBQ z.2).1 (Δ.liftBQ z.2).2 z.1.2.2.1 z.1.2.2.2 ∧
    max z.1.2.1 (-1 / 2) <
      trX' (-1) Qp z.1.1 (Δ.liftBQ z.2).1 (Δ.liftBQ z.2).2 z.1.2.2.1 z.1.2.2.2 ∧
    trA (-1) Qp z.1.1 (max z.1.2.1 (-1 / 2)) (Δ.liftBQ z.2).1 (Δ.liftBQ z.2).2 z.1.2.2.1
        z.1.2.2.2 ^ 2 +
      trB (-1) Qp z.1.1 (max z.1.2.1 (-1 / 2)) (Δ.liftBQ z.2).1 (Δ.liftBQ z.2).2 z.1.2.2.1
        z.1.2.2.2 ^ 2 < (δ₂ : ℝ) ^ 2 with hF
  have hbq := Δ.continuous_liftBQ
  have hFo : IsOpen {z | F z} := by
    have c6 : Continuous fun z : (ℝ × ℝ × ℝ × ℝ) × L =>
        (z.1.1, z.1.2.1, (Δ.liftBQ z.2).1, (Δ.liftBQ z.2).2, z.1.2.2.1, z.1.2.2.2) := by
      fun_prop
    have c5 : Continuous fun z : (ℝ × ℝ × ℝ × ℝ) × L =>
        (z.1.1, (Δ.liftBQ z.2).1, (Δ.liftBQ z.2).2, z.1.2.2.1, z.1.2.2.2) := by
      fun_prop
    have c4 : Continuous fun z : (ℝ × ℝ × ℝ × ℝ) × L =>
        ((Δ.liftBQ z.2).1, (Δ.liftBQ z.2).2, z.1.2.2.1, z.1.2.2.2) := by
      fun_prop
    have cm : Continuous fun z : (ℝ × ℝ × ℝ × ℝ) × L => max z.1.2.1 (-1 / 2 : ℝ) := by fun_prop
    have hA := (continuous_trA_param hQ).comp c6
    have hB := (continuous_trB_param hQ).comp c6
    have hX := (continuous_trX (κ := -1) (Q := Qp)).comp c4
    have hX' := (continuous_trX'_param hQ).comp c5
    refine (isOpen_lt cm hX).inter ((isOpen_lt cm hX').inter
      (isOpen_lt ((hA.pow 2).add (hB.pow 2)) continuous_const))
  have hP : ∀ σ ∈ (univ : Set L), ∀ᶠ z : (ℝ × ℝ × ℝ × ℝ) × L in 𝓝 (0, σ), F (z.1, z.2) := by
    intro σ _
    refine hFo.mem_nhds ?_
    have hX0 : trX (-1) Qp (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 0 0 = 1 := by
      simp [trX, trQf, kStrX_of_nonpos (le_refl (0 : ℝ))]
    have hX'0 : trX' (-1) Qp 0 (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 0 0 = 1 := by
      simp [trX', hX0]
    have hm : max (0 : ℝ) (-1 / 2) = 0 := max_eq_left (by norm_num)
    obtain ⟨hA0, hB0⟩ := trA_zero_zero (κ := -1) (Q := Qp) (b := (Δ.liftBQ σ).1)
      (q := (Δ.liftBQ σ).2) (α := 0) (β := 0) (by rw [hX0]; norm_num)
    show F ((0, 0, 0, 0), σ)
    simp only [hF, hm, hX0, hX'0, hA0, hB0]
    refine ⟨by norm_num, by norm_num, ?_⟩
    have : (0 : ℝ) < (δ₂ : ℝ) := hδ₂
    nlinarith
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1
    (isCompact_univ.eventually_forall_of_forall_eventually (P := fun x σ => F (x, σ)) hP)
  refine ⟨ε.toNNReal, Real.toNNReal_pos.2 hε, min ε (1 / 2), lt_min hε (by norm_num),
    fun μ τ hμ hτ z hz => ?_⟩
  obtain ⟨σ, α, β, hβ, rfl⟩ := exists_eq_pagePt z
  rw [pagePt_r, Real.toNNReal_lt_toNNReal_iff hε] at hz
  have hα : |α| < ε := lt_of_le_of_lt (Real.abs_le_sqrt (by nlinarith [sq_nonneg β])) hz
  have hβ' : |β| < ε := lt_of_le_of_lt (Real.abs_le_sqrt (by nlinarith [sq_nonneg α])) hz
  have hμε : |μ| < ε := hμ.trans_le (min_le_left _ _)
  have hτε : |τ| < ε := hτ.trans_le (min_le_left _ _)
  have hd : dist ((μ, τ, α, β) : ℝ × ℝ × ℝ × ℝ) 0 < ε := by
    simp only [Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero]
    exact max_lt hμε (max_lt hτε (max_lt hα hβ'))
  have h := hεP hd σ trivial
  have hτm : max τ (-1 / 2) = τ := by
    have := (abs_lt.1 (hτ.trans_le (min_le_right _ _))).1
    exact max_eq_left (by linarith)
  simp only [hF, hτm] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(Δ.mem_trSrc_pagePt (-1) μ τ σ hβ).2 ⟨h1, h2⟩, ?_⟩
  rw [Δ.trMap_pagePt (-1) μ τ σ hβ, pagePt_r, Real.toNNReal_lt_iff_lt_coe (Real.sqrt_nonneg _),
    Real.sqrt_lt' (NNReal.coe_pos.2 hδ₂)]
  exact h3


theorem tendsto_centrePH (hQ : Qp < 0) {z : Susp (BiSusp L)} (hz : z ∈ Δ.trSrc (-1) 0 0) :
    Tendsto (fun c => Δ.centrePH (-1) c z) (𝓝 0) (𝓝 z) := by
  obtain ⟨σ, α, β, hβ, rfl⟩ := exists_eq_pagePt z
  have hz' := (Δ.mem_trSrc_pagePt (-1) 0 0 σ hβ).1 hz
  set g : ℝ → Susp (BiSusp L) := fun c => pagePt σ
    (trA (-1) Qp (kTrMu (-1) Pt c) (max (trTau (-1) Pt c) (-1 / 2)) (Δ.liftBQ σ).1 (Δ.liftBQ σ).2
      α β)
    (trB (-1) Qp (kTrMu (-1) Pt c) (max (trTau (-1) Pt c) (-1 / 2)) (Δ.liftBQ σ).1 (Δ.liftBQ σ).2
      α β) with hg
  have c6 : Continuous fun c : ℝ =>
      (kTrMu (-1) Pt c, trTau (-1) Pt c, (Δ.liftBQ σ).1, (Δ.liftBQ σ).2, α, β) :=
    (continuous_kTrMu _ _).prodMk ((continuous_trTau _ _).prodMk continuous_const)
  have hgc : Continuous g := continuous_pagePt.comp (continuous_const.prodMk
    (((continuous_trA_param hQ).comp c6).prodMk ((continuous_trB_param hQ).comp c6)))
  have hg0 : g 0 = pagePt σ α β := by
    obtain ⟨hA, hB⟩ := trA_zero_zero hz'.1
    simp only [hg, kTrMu_zero, trTau_zero, max_eq_left (show (-1 / 2 : ℝ) ≤ 0 by norm_num), hA, hB]
  have hev : g =ᶠ[𝓝 0] fun c => Δ.centrePH (-1) c (pagePt σ α β) := by
    have ht : ∀ᶠ c in 𝓝 (0 : ℝ), -1 / 2 < trTau (-1) Pt c :=
      continuousAt_const.eventually_lt (continuous_trTau (-1) Pt).continuousAt
        (by rw [trTau_zero]; norm_num)
    filter_upwards [ht] with c hc
    show g c = Δ.trMap (-1) (kTrMu (-1) Pt c) (trTau (-1) Pt c) (pagePt σ α β)
    rw [Δ.trMap_pagePt _ _ _ σ hβ, hg]
    simp only [max_eq_left hc.le]
  have := hgc.tendsto 0
  rw [hg0] at this
  exact this.congr' hev

/-- At `κ = −1`, `Q(P) < 0`: `μ_c = c/2` and `τ_c = −y/(4 + y)`, `y = −c²Q(P)`. -/
theorem kTrMu_neg_one {P : 𝕄} (c : ℝ) (hQ : Causal.Flat.minkQ P < 0) :
    kTrMu (-1) P c = c / 2 ∧ trTau (-1) P c = -(-(c ^ 2 * Causal.Flat.minkQ P)) /
      (4 + -(c ^ 2 * Causal.Flat.minkQ P)) := by
  have hy : (-1) * Causal.Flat.minkQ (c • P) = -(c ^ 2 * Causal.Flat.minkQ P) := by
    rw [Causal.Flat.minkQ_smul]; ring
  set y := -(c ^ 2 * Causal.Flat.minkQ P) with hydef
  have hy0 : 0 ≤ y := by have := sq_nonneg c; nlinarith
  have h4 : 0 < 4 + y := by linarith
  unfold kTrMu trTau
  rw [hy, kStrX_of_nonneg hy0, kStrM_of_nonneg hy0]
  constructor
  · field_simp; ring
  · rw [min_eq_left]
    · field_simp; ring
    · rw [div_nonpos_iff]; right
      refine ⟨?_, by norm_num⟩
      rw [div_sub_one h4.ne', div_nonpos_iff]; right; exact ⟨by linarith, h4.le⟩

theorem centrePH_singLine_zero (hQ : Qp < 0) (c : ℝ) :
    haveI := C.nonempty
    singLine L 0 ∈ (Δ.centrePH (-1) c).source ∧
      Δ.centrePH (-1) c (singLine L 0) = singLine L (-c) := by
  haveI := C.nonempty
  set σ := Classical.arbitrary L
  obtain ⟨hμ, hτ⟩ := kTrMu_neg_one c hQ
  set y := -(c ^ 2 * Qp) with hydef
  have hy0 : 0 ≤ y := by have := sq_nonneg c; nlinarith
  have h4 : 0 < 4 + y := by linarith
  have hne : 4 - c ^ 2 * Qp ≠ 0 := by rw [hydef] at h4; linarith
  have hne2 : 4 + -(c ^ 2 * Qp) ≠ 0 := by rw [hydef] at h4; linarith
  have hD : 1 + -1 * Qp * (c / 2) ^ 2 ≠ 0 := by
    have : 1 + -1 * Qp * (c / 2) ^ 2 = (4 + y) / 4 := by rw [hydef]; ring
    rw [this]; positivity
  have h4n : 4 + y ≠ 0 := h4.ne'
  have hX0 : trX (-1) Qp (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 0 0 = 1 := by
    simp [trX, trQf, kStrX_of_nonpos (le_refl (0 : ℝ))]
  have hX' : trX' (-1) Qp (c / 2) (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 0 0 = (4 - y) / (4 + y) := by
    unfold trX'
    rw [hX0]
    simp only [trBf, trQf, mul_zero, zero_mul, add_zero]
    rw [show (1 : ℝ) + -1 * Qp * (c / 2) ^ 2 = (4 + y) / 4 by rw [hydef]; ring]
    field_simp
    rw [hydef]
    ring
  refine ⟨?_, ?_⟩
  · show singLine L 0 ∈ Δ.trSrc (-1) (kTrMu (-1) Pt c) (trTau (-1) Pt c)
    rw [singLine_eq_pagePt σ, Δ.mem_trSrc_pagePt _ _ _ σ le_rfl, hμ, hτ, hX0, hX']
    constructor
    · rw [div_lt_one h4]; linarith
    · rw [div_lt_div_iff_of_pos_right h4]; linarith
  · show Δ.trMap (-1) (kTrMu (-1) Pt c) (trTau (-1) Pt c) (singLine L 0) = singLine L (-c)
    rw [singLine_eq_pagePt σ, singLine_eq_pagePt σ, Δ.trMap_pagePt _ _ _ σ le_rfl, trB_zero, hμ, hτ]
    congr 1
    unfold trA
    rw [hX', hX0]
    unfold clampK
    have hXle : (4 - y) / (4 + y) ≤ 1 := by rw [div_le_one h4]; linarith
    rw [min_eq_left hXle, max_eq_left]
    · simp only [trBf, trQf, mul_zero, zero_mul, add_zero]
      rw [show (1 : ℝ) + -1 * Qp * (c / 2) ^ 2 = (4 + y) / 4 by rw [hydef]; ring]
      field_simp
      ring
    · rw [div_le_div_iff_of_pos_right h4]; linarith

end GammaLinkCircle.DevData

end Transl

/-! ## 3. The relay through a line point, in the model -/

section Relay

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

local notation "Qp" => Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄)

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- **`a` is joined to `c` in the direction `b`** inside `S` by a time-like curve of `e(𝔢(L))`
(`κ = −1`): from `a` to `c` if `b = true`, from `c` to `a` if `b = false`. -/
def DirJoin (b : Bool) (S : Set (Susp (BiSusp L))) (a c : Susp (BiSusp L)) : Prop :=
  ∃ γ, Δ.IsCurve (-1) (KLt (-1)) γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ S) ∧
    γ (if b then 0 else 1) = a ∧ γ (if b then 1 else 0) = c

/-- **The future (`b`) half of the time-like line**: a sign `s₀ = ±1` such that `singLine L (s₀ ζ)`,
`ζ > 0`, is the point at height `ζ` over an apex of `ℍ^b(𝔢(L))`. -/
theorem exists_apex_sign (hQ : Qp < 0) (b : Bool) :
    haveI := C.nonempty
    ∃ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) ∧ ∃ a ∈ Δ.hypPart b, ∀ ζ : ℝ, 0 < ζ →
      singLine L (s₀ * ζ) = Susp.mk (a, ζ.toNNReal) := by
  haveI := C.nonempty
  have hneg : ((-C.pt : HS 2) : 𝕄) = -(C.pt : 𝕄) := coe_neg_sphere C.pt
  have hor : HypCone b (C.pt : 𝕄) ∨ HypCone b (-(C.pt : 𝕄)) := by
    rcases Causal.Flat.isFutureTimelike_or_neg hQ with h | h <;> cases b
    · right; show Causal.Flat.IsFutureTimelike (-(-(C.pt : 𝕄))); rwa [neg_neg]
    · left; exact h
    · left; exact h
    · right; exact h
  rcases hor with h | h
  · refine ⟨1, Or.inl rfl, BiSusp.north L,
      (Δ.north_mem_hypPart_iff b).2 ((mem_piece_hypPiece_iff _ b).2 h), fun ζ hζ => ?_⟩
    rw [one_mul]
    unfold singLine
    rw [if_neg (not_le.2 hζ)]
  · refine ⟨-1, Or.inr rfl, BiSusp.south L,
      (Δ.south_mem_hypPart_iff b).2 ((mem_piece_hypPiece_iff _ b).2 (by rw [hneg]; exact h)),
      fun ζ hζ => ?_⟩
    unfold singLine
    rw [if_pos (by linarith), neg_one_mul, neg_neg]

/-- **The relay** (`κ = −1`, a time-like line): for every `δ₂ > 0` there is `δ > 0` such that
every point `z` of `e(ℍ^{¬b})` in `{r < δ}` is joined in the direction `b`, inside `{r < δ₂}`, to
a point `w` of the line, itself joined in the direction `b` to every point of a neighbourhood of
the vertex. -/
theorem exists_line_relay (hQ : Qp < 0) (b : Bool) {δ₂ : ℝ≥0} (hδ₂ : 0 < δ₂) :
    haveI := C.nonempty
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ z ∈ suspCone (Δ.hypPart (!b)) ∩ Susp.ball δ, ∃ w : Susp (BiSusp L),
      ∃ N ∈ 𝓝 (singLine L 0), Δ.DirJoin b (Susp.ball δ₂) z w ∧
        ∀ u ∈ N, Δ.DirJoin b (Susp.ball δ₂) w u := by
  haveI := C.nonempty
  obtain ⟨s₀, hs₀, a, ha, hline⟩ := Δ.exists_apex_sign hQ b
  obtain ⟨δ₁, hδ₁, η, hη, hball⟩ := Δ.exists_trMap_ball hQ hδ₂
  set δ := min δ₁ δ₂ with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
  have hδδ₁ : δ ≤ δ₁ := min_le_left _ _
  refine ⟨δ, hδ0, fun z ⟨hzc, hzb⟩ => ?_⟩
  have hzb' : z.r < δ := hzb
  have hz00 : z ∈ Δ.trSrc (-1) 0 0 :=
    (hball 0 0 (by simpa using hη) (by simpa using hη) z (lt_of_lt_of_le hzb' hδδ₁)).1
  -- a small parameter `c = −s₀ ζ`
  set V := suspCone (Δ.hypPart (!b)) ∩ Susp.ball δ
  have hVo : IsOpen V := (isOpen_suspCone (Δ.isOpen_hypPart_all _)).inter (Susp.isOpen_ball δ)
  have hE : ∀ᶠ c in 𝓝 (0 : ℝ), |kTrMu (-1) (C.pt : 𝕄) c| < η ∧ |trTau (-1) (C.pt : 𝕄) c| < η ∧
      Δ.centrePH (-1) c z ∈ V ∧ |c| < (δ : ℝ) := by
    have h1 : ∀ᶠ c in 𝓝 (0 : ℝ), |kTrMu (-1) (C.pt : 𝕄) c| < η := by
      have := (continuous_kTrMu (-1) (C.pt : 𝕄)).abs.continuousAt (x := 0)
      exact this.eventually_lt continuousAt_const (by rw [kTrMu_zero, abs_zero]; exact hη)
    have h2 : ∀ᶠ c in 𝓝 (0 : ℝ), |trTau (-1) (C.pt : 𝕄) c| < η := by
      have := (continuous_trTau (-1) (C.pt : 𝕄)).abs.continuousAt (x := 0)
      exact this.eventually_lt continuousAt_const (by rw [trTau_zero, abs_zero]; exact hη)
    have h3 : ∀ᶠ c in 𝓝 (0 : ℝ), Δ.centrePH (-1) c z ∈ V :=
      (Δ.tendsto_centrePH hQ hz00).eventually (hVo.mem_nhds ⟨hzc, hzb⟩)
    have h4 : ∀ᶠ c in 𝓝 (0 : ℝ), |c| < (δ : ℝ) :=
      continuous_abs.continuousAt.eventually_lt continuousAt_const
        (by rw [abs_zero]; exact_mod_cast hδ0)
    exact h1.and (h2.and (h3.and h4))
  have hT : Tendsto (fun ζ : ℝ => -s₀ * ζ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun ζ : ℝ => -s₀ * ζ := continuous_const.mul continuous_id
    have := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  obtain ⟨ζ, ⟨hμ, hτ, hψz, hcδ⟩, hζ⟩ := ((hT.eventually hE).and self_mem_nhdsWithin).exists
  set c := -s₀ * ζ with hc
  have hζ0 : (0 : ℝ) < ζ := hζ
  have habs : |c| = ζ := by
    rcases hs₀ with h | h <;> simp [hc, h, abs_of_pos hζ0]
  have hsc : -c = s₀ * ζ := by rw [hc]; ring
  -- the centring translation `ψ` at `c`, and its inverse
  set ψ := Δ.centrePH (-1) c with hψ
  set μ := kTrMu (-1) (C.pt : 𝕄) c
  set τ := trTau (-1) (C.pt : 𝕄) c
  have hτ' : -1 < τ := neg_one_lt_trTau (-1) _ c
  have hτ1 : τ < 1 := trTau_lt_one (-1) _ c
  have hD' : 0 < kTrD (-1) (C.pt : 𝕄) (-μ) := by
    rw [kTrD_neg]; exact kTrD_kTrMu_pos (-1) _ c
  have hsrc : ∀ v : Susp (BiSusp L), v.r < δ₁ → v ∈ ψ.source := fun v hv =>
    (hball μ τ hμ hτ v hv).1
  have htgt : ∀ v : Susp (BiSusp L), v.r < δ₁ →
      v ∈ Δ.trSrc (-1) (-μ) τ ∧ (Δ.trMap (-1) (-μ) τ v).r < δ₂ := fun v hv =>
    hball (-μ) τ (by rwa [abs_neg]) hτ v hv
  have hsymm : ∀ v, ψ.symm v = Δ.trMap (-1) (-μ) τ v := fun _ => rfl
  -- carrying a join through `ψ⁻¹`
  have carry : ∀ {a' c' : Susp (BiSusp L)}, Δ.DirJoin b (Susp.ball δ₁) a' c' →
      Δ.DirJoin b (Susp.ball δ₂) (ψ.symm a') (ψ.symm c') := by
    rintro a' c' ⟨γ', hγ', hγS, h0, h1⟩
    refine ⟨Δ.trMap (-1) (-μ) τ ∘ γ', IsCurve.trMap Δ hτ' hτ1 hD' (isKInvariant_klt _) hγ'
      fun s hs => (htgt _ (hγS s hs)).1, fun s hs => (htgt _ (hγS s hs)).2, ?_, ?_⟩
    · simp only [Function.comp_apply, h0, hsymm]
    · simp only [Function.comp_apply, h1, hsymm]
  obtain ⟨hwsrc, hwO, -⟩ := Δ.centrePH_spec (-1) c
  obtain ⟨h0src, h0val⟩ := Δ.centrePH_singLine_zero hQ c
  have hzsrc : z ∈ ψ.source := hsrc z (lt_of_lt_of_le hzb' hδδ₁)
  refine ⟨singLine L c, ψ.source ∩ ψ ⁻¹' (suspCone (Δ.hypPart b) ∩ Susp.ball δ), ?_, ?_, ?_⟩
  · refine (ψ.isOpen_inter_preimage ((isOpen_suspCone (Δ.isOpen_hypPart_all b)).inter
      (Susp.isOpen_ball δ))).mem_nhds ⟨h0src, ?_⟩
    rw [mem_preimage, h0val, hsc, hline ζ hζ0]
    refine ⟨(mem_suspCone_mk_iff (Real.toNNReal_pos.2 hζ0)).2 ha, ?_⟩
    show (Real.toNNReal ζ) < δ
    rw [← habs]
    exact (Real.toNNReal_lt_iff_lt_coe (abs_nonneg c)).2 hcδ
  · -- `z` to the line point `w = singLine L c`
    obtain ⟨hψzc, hψzb⟩ := hψz
    obtain ⟨γ', hγ', h0, h1, hr⟩ := Δ.suspCone_subset_radial hwO (!b) hψzc
    have hj : Δ.DirJoin b (Susp.ball δ₁) (ψ z) (ψ (singLine L c)) := by
      refine ⟨γ', hγ', fun s hs => lt_of_le_of_lt (hr s hs)
        (lt_of_lt_of_le hψzb hδδ₁), ?_, ?_⟩ <;> cases b <;> simpa using ‹_›
    have := carry hj
    rwa [ψ.left_inv hzsrc, ψ.left_inv hwsrc] at this
  · rintro u ⟨husrc, huc, hub⟩
    obtain ⟨γ', hγ', h0, h1, hr⟩ := Δ.suspCone_subset_radial hwO b huc
    have hj : Δ.DirJoin b (Susp.ball δ₁) (ψ (singLine L c)) (ψ u) :=
      ⟨γ', hγ', fun s hs => lt_of_le_of_lt (hr s hs) (lt_of_lt_of_le hub hδδ₁), h0, h1⟩
    have := carry hj
    rwa [ψ.left_inv hwsrc, ψ.left_inv husrc] at this

end GammaLinkCircle.DevData

end Relay

/-! ## 4. Openness at time-like line points; the causality -/

section Causality

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **`I⁺_U(x)` is a neighbourhood of each of its points on a time-like singular line**
(`κ = −1`). -/
theorem lt_right_mem_nhds_of_timelike {U : TopologicalSpace.Opens M} {x y : M}
    (hy : TransGen (CurveJoin (A.IsCurve (KLt (-1))) U) x y)
    (hyl : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (φ : OpenPartialHomeomorph M (Susp (BiSusp L))), y ∈ φ.source ∧
        A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0) :
    {y' | TransGen (CurveJoin (A.IsCurve (KLt (-1))) U) x y'} ∈ 𝓝 y := by
  by_cases hys : y ∈ A.sing
  swap
  · exact lt_right_mem_nhds (hasChords_of_nonpos (by norm_num)) hy hys
  obtain ⟨L, tL, C, Δ, φ₀, hy0, hφ₀, hQ⟩ := hyl
  haveI := C.nonempty
  obtain ⟨φ, hyφ, hyO, hφ⟩ := hφ₀.isSingLinePointVia hy0 hys
  have h0O : singLine L 0 ∈ (Susp.O : Set (Susp (BiSusp L))) := by
    show (singLine L 0).r = 0
    simp [singLine]
  have hφy : φ y = singLine L 0 := Susp.eq_of_mem_O hyO h0O
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- a ball around the vertex inside `φ(U)`
  set W := φ.target ∩ φ.symm ⁻¹' (U : Set M)
  have hWo : IsOpen W := φ.isOpen_inter_preimage_symm U.isOpen
  have hyU : y ∈ U := transGen_curveJoin_mem_right hy
  have hφyW : φ y ∈ W := ⟨φ.map_source hyφ, by rw [mem_preimage, φ.left_inv hyφ]; exact hyU⟩
  obtain ⟨δ₂, hδ₂, hbW⟩ := Susp.exists_ball_subset_of_isOpen hWo hyO hφyW
  obtain ⟨δ, hδ, hrelay⟩ := Δ.exists_line_relay hQ true hδ₂
  -- model curves in the ball, read in `M`
  have back : ∀ {a c : Susp (BiSusp L)}, Δ.DirJoin true (Susp.ball δ₂) a c →
      CurveJoin (A.IsCurve (KLt (-1))) U (φ.symm (a)) (φ.symm (c)) := by
    rintro a c ⟨γ₁, hγ₁, hγ₁S, e0, e1⟩
    simp only [if_true] at e0 e1
    refine ⟨φ.symm ∘ γ₁, A.isCurve_of_model hφ (isKInvariant_klt _) hγ₁
      fun s hs => (hbW (hγ₁S s hs)).1, fun s hs => (hbW (hγ₁S s hs)).2, ?_, ?_⟩
    · simp only [Function.comp_apply, e0]
    · simp only [Function.comp_apply, e1]
  set U₁ := φ.source ∩ φ ⁻¹' Susp.ball δ
  have hU₁ : U₁ ∈ 𝓝 y := (φ.isOpen_inter_preimage (Susp.isOpen_ball δ)).mem_nhds
    ⟨hyφ, Susp.O_subset_ball hδ hyO⟩
  have hU₁s : U₁ ⊆ φ.source := inter_subset_left
  -- cut the last curve near its end
  obtain ⟨w', hxw', γ, hγ, hγU, hγ0, hγ1⟩ := TransGen.tail'_iff.1 hy
  have hpre : γ ⁻¹' U₁ ∈ 𝓝[Icc (0 : ℝ) 1] 1 := (hγ.1 1 h1).preimage_mem_nhdsWithin (hγ1 ▸ hU₁)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  set t := max (1 - ε / 2) (1 / 2) with ht
  have ht1 : t < 1 := max_lt (by linarith) (by norm_num)
  have ht0 : 0 < t := lt_max_of_lt_right (by norm_num)
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, γ (t + (1 - t) * s) ∈ U₁ := fun s hs => by
    have hI := affine_mem_Icc ht0.le ht1 le_rfl hs
    refine hεs ⟨?_, hI⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have := le_max_left (1 - ε / 2) (1 / 2)
    constructor <;> nlinarith [hs.1, hs.2]
  set z := γ t
  have hzP : z ∈ A.PastIn (KLt (-1)) U₁ y :=
    ⟨fun s => γ (t + (1 - t) * s), hγ.comp_affine ht0.le ht1 le_rfl, hin, by simp [z],
      by simp [hγ1]⟩
  obtain ⟨-, hsP⟩ := A.futIn_subset_of_vertex hyφ hyO hφ (Or.inl hQ.ne) hU₁s
  have hzU₁ : z ∈ U₁ := (hsP hzP).1
  obtain ⟨w, N, hN, hzw, hwu⟩ := hrelay (φ z) ⟨(hsP hzP).2, hzU₁.2⟩
  have hzw' := back hzw
  rw [φ.left_inv hzU₁.1] at hzw'
  have hwz : CurveJoin (A.IsCurve (KLt (-1))) U w' z :=
    ⟨fun s => γ (0 + (t - 0) * s), hγ.comp_affine le_rfl ht0 ht1.le,
      fun s hs => hγU _ (affine_mem_Icc le_rfl ht0 ht1.le hs), by simp [hγ0], by simp [z]⟩
  refine Filter.mem_of_superset (inter_mem (φ.open_source.mem_nhds hyφ)
    ((φ.continuousAt hyφ).preimage_mem_nhds (hφy ▸ hN))) fun y' ⟨hy'φ, hy'N⟩ => ?_
  have hwy' := back (hwu (φ y') hy'N)
  rw [φ.left_inv hy'φ] at hwy'
  exact ((TransGen.tail' hxw' hwz).tail hzw').tail hwy'

/-- **`I⁻_U(x)` is a neighbourhood of each of its points on a time-like singular line**
(`κ = −1`). -/
theorem lt_left_mem_nhds_of_timelike {U : TopologicalSpace.Opens M} {x y : M}
    (hy : TransGen (CurveJoin (A.IsCurve (KLt (-1))) U) y x)
    (hyl : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (φ : OpenPartialHomeomorph M (Susp (BiSusp L))), y ∈ φ.source ∧
        A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0) :
    {y' | TransGen (CurveJoin (A.IsCurve (KLt (-1))) U) y' x} ∈ 𝓝 y := by
  by_cases hys : y ∈ A.sing
  swap
  · exact lt_left_mem_nhds (hasChords_of_nonpos (by norm_num)) hy hys
  obtain ⟨L, tL, C, Δ, φ₀, hy0, hφ₀, hQ⟩ := hyl
  haveI := C.nonempty
  obtain ⟨φ, hyφ, hyO, hφ⟩ := hφ₀.isSingLinePointVia hy0 hys
  have h0O : singLine L 0 ∈ (Susp.O : Set (Susp (BiSusp L))) := by
    show (singLine L 0).r = 0
    simp [singLine]
  have hφy : φ y = singLine L 0 := Susp.eq_of_mem_O hyO h0O
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- a ball around the vertex inside `φ(U)`
  set W := φ.target ∩ φ.symm ⁻¹' (U : Set M)
  have hWo : IsOpen W := φ.isOpen_inter_preimage_symm U.isOpen
  have hyU : y ∈ U := transGen_curveJoin_mem_left hy
  have hφyW : φ y ∈ W := ⟨φ.map_source hyφ, by rw [mem_preimage, φ.left_inv hyφ]; exact hyU⟩
  obtain ⟨δ₂, hδ₂, hbW⟩ := Susp.exists_ball_subset_of_isOpen hWo hyO hφyW
  obtain ⟨δ, hδ, hrelay⟩ := Δ.exists_line_relay hQ false hδ₂
  -- model curves in the ball, read in `M`
  have back : ∀ {a c : Susp (BiSusp L)}, Δ.DirJoin false (Susp.ball δ₂) a c →
      CurveJoin (A.IsCurve (KLt (-1))) U (φ.symm (c)) (φ.symm (a)) := by
    rintro a c ⟨γ₁, hγ₁, hγ₁S, e0, e1⟩
    simp only [Bool.false_eq_true, if_false] at e0 e1
    refine ⟨φ.symm ∘ γ₁, A.isCurve_of_model hφ (isKInvariant_klt _) hγ₁
      fun s hs => (hbW (hγ₁S s hs)).1, fun s hs => (hbW (hγ₁S s hs)).2, ?_, ?_⟩
    · simp only [Function.comp_apply, e1]
    · simp only [Function.comp_apply, e0]
  set U₁ := φ.source ∩ φ ⁻¹' Susp.ball δ
  have hU₁ : U₁ ∈ 𝓝 y := (φ.isOpen_inter_preimage (Susp.isOpen_ball δ)).mem_nhds
    ⟨hyφ, Susp.O_subset_ball hδ hyO⟩
  have hU₁s : U₁ ⊆ φ.source := inter_subset_left
  -- cut the first curve near its start
  obtain ⟨w', ⟨γ, hγ, hγU, hγ0, hγ1⟩, hwx⟩ := TransGen.head'_iff.1 hy
  have hpre : γ ⁻¹' U₁ ∈ 𝓝[Icc (0 : ℝ) 1] 0 := (hγ.1 0 h0).preimage_mem_nhdsWithin (hγ0 ▸ hU₁)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  set t := min (ε / 2) (1 / 2) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, γ (0 + (t - 0) * s) ∈ U₁ := fun s hs => by
    have hI := affine_mem_Icc le_rfl ht0 ht1.le hs
    refine hεs ⟨?_, hI⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have := min_le_left (ε / 2) (1 / 2)
    constructor <;> nlinarith [hs.1, hs.2]
  set z := γ t
  have hzF : z ∈ A.FutIn (KLt (-1)) U₁ y :=
    ⟨fun s => γ (0 + (t - 0) * s), hγ.comp_affine le_rfl ht0 ht1.le, hin, by simp [hγ0],
      by simp [z]⟩
  obtain ⟨hsF, -⟩ := A.futIn_subset_of_vertex hyφ hyO hφ (Or.inl hQ.ne) hU₁s
  have hzU₁ : z ∈ U₁ := (hsF hzF).1
  obtain ⟨w, N, hN, hzw, hwu⟩ := hrelay (φ z) ⟨(hsF hzF).2, hzU₁.2⟩
  have hwz := back hzw
  rw [φ.left_inv hzU₁.1] at hwz
  have hzw' : CurveJoin (A.IsCurve (KLt (-1))) U z w' :=
    ⟨fun s => γ (t + (1 - t) * s), hγ.comp_affine ht0.le ht1 le_rfl,
      fun s hs => hγU _ (affine_mem_Icc ht0.le ht1 le_rfl hs), by simp [z], by simp [hγ1]⟩
  refine Filter.mem_of_superset (inter_mem (φ.open_source.mem_nhds hyφ)
    ((φ.continuousAt hyφ).preimage_mem_nhds (hφy ▸ hN))) fun y' ⟨hy'φ, hy'N⟩ => ?_
  have hy'w := back (hwu (φ y') hy'N)
  rw [φ.left_inv hy'φ] at hy'w
  exact TransGen.head' hy'w (ReflTransGen.head hwz (ReflTransGen.head hzw' hwx))

variable (A)

/-- **The causality of a singular AdS spacetime with time-like singular lines** (`κ = −1`, every
singular point on a time-like line, `HasTimelikeLines`): the precausality of `A`, its
chronological futures and pasts open. -/
def adsTimelikeCausality (hA : A.HasTimelikeLines) : Causal.Causality M :=
  curveCausality (A.IsCurve (KLe (-1))) (A.IsCurve (KLt (-1))) A.isCurve_const
    (fun _ hγ => hγ.mono fun _ _ => KLt.kle)
    (fun _ _ => isOpen_iff_mem_nhds.2 fun y hy => by
      by_cases hys : y ∈ A.sing
      · exact lt_right_mem_nhds_of_timelike hy (hA y hys)
      · exact lt_right_mem_nhds (hasChords_of_nonpos (by norm_num)) hy hys)
    (fun _ _ => isOpen_iff_mem_nhds.2 fun y hy => by
      by_cases hys : y ∈ A.sing
      · exact lt_left_mem_nhds_of_timelike hy (hA y hys)
      · exact lt_left_mem_nhds (hasChords_of_nonpos (by norm_num)) hy hys)
    A.precausality_glues

theorem adsTimelikeCausality_toPrecausality (hA : A.HasTimelikeLines) :
    (A.adsTimelikeCausality hA).toPrecausality = A.precausality := rfl

end SingularChartStructure

/-- **Instance** (`κ = −1`): a local model `e(𝔢(L))` of a time-like singular line (`L` of type
time-like, `Q(p) < 0`) has time-like lines, so it carries `adsTimelikeCausality`, and two of its
singular points are chronologically related in it (`exists_timelike_line_lt`). -/
theorem exists_adsTimelikeCausality_lt :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines),
      ∃ x y : Susp (BiSusp L), x ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
        y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
        ((Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hA).lt ⊤ x y := by
  obtain ⟨L, tL, C, Δ, a, ht, x, y, hx, hy, hlt⟩ := exists_timelike_line_lt
  have hQ : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 := by
    obtain ⟨θ, hθ, E, D, f, -, hreg, -⟩ := ht
    have hm := HS.mem_piece_region C.pt
    rw [hreg] at hm
    exact ((GammaLinkCircle.DevData.mem_piece_hypPiece_iff _ true).1 hm).2
  have hA : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines := fun _ _ =>
    ⟨L, tL, C, Δ, OpenPartialHomeomorph.refl _, trivial,
      SingularChartStructure.isIso_refl _, hQ⟩
  exact ⟨L, tL, C, Δ, hA, x, y, hx, hy, hlt⟩

end Causality

end GX
