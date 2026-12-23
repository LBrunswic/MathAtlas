import Lorentz.InteriorChart.Cones
import Lorentz.InteriorChart.Separation

/-!
# The future of `γ(-μ)` in the chart of Theorem 4.11

Programme target T-loc-schw-interior-chart (`programme/roadmap.toml`; layer 3, model `schwarzschild`). **No label is marked.** Source: Sbierski, arXiv 1507.00601, proof of
`schwthm:Inex` (Theorem 4.11), `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`.

Step 1.4, `:1751–1770`, and the first part of the end of Step 1, `:1827–1839`.

* `ExitChart.exists_segment`: a segment of the chart, of direction in `C⁺_{5/6}`, that is in `φ̃(ι(M_int))`, is the image of a future-directed timelike curve of `M_int`.
  `ExitChart.exists_segment_below`: the segment down from a point to which (PastPreserving) applies is in `φ̃(ι(M_int))`.
* **`ExitChart.exists_future_subset_doubleCone`**: there is `μ > 0` with `(φ̃ ∘ ι)(I⁺(γ(-μ), M_int)) ⊆ (x⁺ + C⁻_{6/7}) ∩ (x⁻ + C⁺_{6/7})`. The set `U` of Step 1.4 is in the proof.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| the set-up of the proof, `:1560` | `InteriorExit`, carried |
| the chart `φ̃` of Step 1.1 | `ExitChart`, which exists by `InteriorExit.exists_exitChart` |
| `r(γ(-1)) < r₀ < r₊` | ✓ carried |

## SCOPE (disclosed)

* **The set-up is to be refuted** (`Lorentz.InteriorCompact`): by Theorem 4.11 no `InteriorExit` exists. The statements of this file are steps of a proof by contradiction, and have no instance.
* `y₀⁻ = -ε/10` and `y₀⁺ = -ε/20`; the print has any `y₀⁻ ∈ ]-ε/5, 0[` and `y₀⁺ ∈ ]y₀⁻, 0[`. They give the bound `-ε/20 < -μ/k`, used for property 3.
* The curves of `M_int` are piecewise C¹ here.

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

private theorem one_le_inf : (1 : ℕ∞ω) ≤ ∞ := by simp

namespace ExitChart

variable {r₀ k ε : ℝ} {φ : OpenPartialHomeomorph M (CoordSpace d)} {σ : TimeOrientation (gM.restrict (chartDomain φ))}
  (C : ExitChart gM ι γ γ' r₀ k ε φ σ) (X : InteriorExit gM ι γ γ')
include C X

/-- **A segment of the chart, read in `M_int`** (`:1839`): if `y ∈ x + C⁺_{5/6}`, the segment `[x, y]` is in `φ̃(ι(M_int))`, and the time orientations agree at one of its points, then it is the
image of a future-directed timelike curve of `M_int`, along which they agree. -/
theorem exists_segment {x y : CoordSpace d} (hx : x ∈ coordBox d ε) (hy : y ∈ coordBox d ε) (hxy : y - x ∈ conePlus d (5 / 6))
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, φ.symm (x + t • (y - x)) ∈ range ι) {q : Interior d m} (hq : q ∈ TimeOrientation.agreeSet ι (intTime d m) σ) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hqt : ι q = φ.symm (x + t₀ • (y - x))) :
    ∃ c : ℝ → Interior d m, (intTime d m).IsPiecewiseTimelike 1 (Icc 0 1) c ∧ ∀ t ∈ Icc (0 : ℝ) 1, ι (c t) = φ.symm (x + t • (y - x)) ∧ c t ∈ TimeOrientation.agreeSet ι (intTime d m) σ := by
  haveI := X.isCkExtension.setting.t2
  haveI := X.isCkExtension.setting.finiteDimensional
  have hι := X.isIsometricMap
  have hinj := X.isCkExtension.isEmbedding.injective
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ φ.target := fun t ht ↦ C.near.mem_target.2 ((convex_coordBox d ε).add_smul_sub_mem hx hy ht)
  -- the segment, in `Õ`
  let p₀ : chartDomain φ := ⟨ι q, hq.1⟩
  have h1 := TimeOrientation.isArc_segment (P := fun v ↦ σ.IsFutureTimelike v) inf_ne_zero (C.near.chartOn inf_ne_zero p₀) hx hy
    fun z hz ↦ TimeOrientation.isFutureTimelike_of_mem_conePlus (C.near.chartOn inf_ne_zero p₀) (C.orientation.isFutureChart inf_ne_zero C.near p₀) hz hxy
  rw [chartDomain_chartOn] at h1
  set c' : ℝ → chartDomain φ := fun t ↦ (chartOn φ p₀).symm (x + t • (y - x)) with hc'
  have hc'v : ∀ t ∈ Icc (0 : ℝ) 1, (c' t).1 = φ.symm (x + t • (y - x)) := fun t ht ↦ chartOn_symm p₀ (hz t ht)
  have h2 := h1.isPiecewiseTimelike one_ne_zero h1.contMDiffOn
  -- in `M_int`
  have h3 : gM.IsPiecewiseTimelikeCurve 1 (Icc 0 1) fun t ↦ (c' t).1 :=
    ((Metric.isPiecewiseTimelikeCurve_iff σ one_ne_zero).2 ⟨⟨0, i0, 1, i1, zero_ne_one⟩, .inl h2⟩).opens_val
  obtain ⟨c, hc, he⟩ := hι.exists_lift X.isCkExtension.finrank_eq hinj one_ne_zero (X.isCkExtension.contMDiff.of_le one_le_inf) h3 fun t ht ↦ by
    simpa only [hc'v t ht] using hr t ht
  have he : ∀ t ∈ Icc (0 : ℝ) 1, ι (c t) = c' t := fun t ht ↦ (he ht).symm
  have hct : c t₀ = q := hinj ((he t₀ ht₀).trans ((hc'v t₀ ht₀).trans hqt.symm))
  have hag : c '' Icc 0 1 ⊆ TimeOrientation.agreeSet ι (intTime d m) σ :=
    TimeOrientation.subset_agreeSet hι (isPreconnected_Icc.image c (hc.piecewise.continuousOn one_ne_zero ordConnected_Icc)) (by rintro _ ⟨u, hu, rfl⟩; exact he u hu ▸ (c' u).2)
      ⟨t₀, ht₀, hct⟩ hq
  let W : Opens (Interior d m) := ⟨_, TimeOrientation.isOpen_agreeSet (τ := intTime d m) (σ := σ) hι⟩
  refine ⟨c, ((Metric.isPiecewiseTimelikeCurve_iff (intTime d m) one_ne_zero).1 hc).2.resolve_right fun h4 ↦ ?_, fun t ht ↦ ⟨(he t ht).trans (hc'v t ht), hag (mem_image_of_mem c ht)⟩⟩
  -- it is future-directed
  have h5 := h4.lt_of_lt one_ne_zero (W := W) (fun u hu ↦ hag (mem_image_of_mem c hu)) i0 i1 zero_lt_one
  rw [TimeOrientation.reverse_causality] at h5
  have h5 : (intTime d m).causality.lt W (c 1) (c 0) := h5
  have h6 := C.lt_coord (TimeOrientation.lt_of_lt_agreeSet hι (W := W) subset_rfl h5 (he 1 i1 ▸ (c' 1).2) (he 0 i0 ▸ (c' 0).2))
  have h7 := C.lt_coord (h2.lt_of_lt one_ne_zero (W := ⊤) (fun _ _ ↦ trivial) i0 i1 zero_lt_one)
  simp only [he 1 i1, he 0 i0] at h6
  exact lt_asymm h6 h7

/-- **The segment down from a point** (`:1839`): for `q` as in (PastPreserving) and `x` in the box with `φ̃(ι(q)) ∈ x + C⁺_{5/6}`, the segment `[x, φ̃(ι(q))]` is the image of a future-directed timelike
curve of `M_int` with end `q`. At its first point (PastPreserving) applies again. -/
theorem exists_segment_below {q : Interior d m} (hq : q ∈ TimeOrientation.agreeSet ι (intTime d m) σ) (hqr : IsPastCaught γ r₀ q) (h₀' : r₀ < rPlus d m) {x : CoordSpace d}
    (hx : x ∈ coordBox d ε) (h : φ (ι q) - x ∈ conePlus d (5 / 6)) :
    ∃ c : ℝ → Interior d m, (intTime d m).IsPiecewiseTimelike 1 (Icc 0 1) c ∧ c 1 = q ∧ (∀ t ∈ Icc (0 : ℝ) 1, φ (ι (c t)) = x + t • (φ (ι q) - x)) ∧
      c 0 ∈ TimeOrientation.agreeSet ι (intTime d m) σ ∧ IsPastCaught γ r₀ (c 0) := by
  have hinj := X.isCkExtension.isEmbedding.injective
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hqt : ι q ∈ φ.source := hq.1
  have hy : φ (ι q) ∈ coordBox d ε := C.near.mem_target.1 (φ.map_source hqt)
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (φ (ι q) - x) ∈ coordBox d ε := fun t ht ↦ (convex_coordBox d ε).add_smul_sub_mem hx hy ht
  have e1 : x + (1 : ℝ) • (φ (ι q) - x) = φ (ι q) := by simp
  obtain ⟨c, hc, h1⟩ := C.exists_segment X hx hy h (fun t ht ↦ by
    rcases ht.2.eq_or_lt with rfl | h2
    · rw [e1, φ.left_inv hqt]; exact mem_range_self q
    · obtain ⟨p, -, hp, -⟩ := C.pastPreserving_cone X hq hqr h₀' (hz t ht) (by
        rw [show φ (ι q) - (x + t • (φ (ι q) - x)) = (1 - t) • (φ (ι q) - x) by module]
        rw [mem_conePlus (by norm_num)] at h ⊢
        have h3 : 0 < 1 - t := sub_pos.2 h2
        rw [norm_smul, Real.norm_of_nonneg h3.le, PiLp.smul_apply, smul_eq_mul]
        nlinarith)
      exact ⟨p, hp⟩) hq i1 (by rw [e1, φ.left_inv hqt])
  have hc1 : c 1 = q := hinj (by rw [(h1 1 i1).1, e1, φ.left_inv hqt])
  obtain ⟨p, -, hp, -, hpa, hpc⟩ := C.pastPreserving_cone X hq hqr h₀' hx h
  have hc0 : c 0 = p := hinj (by rw [(h1 0 i0).1, hp]; simp)
  exact ⟨c, hc, hc1, fun t ht ↦ by rw [(h1 t ht).1, φ.right_inv (C.near.mem_target.2 (hz t ht))], hc0 ▸ hpa, hc0 ▸ hpc⟩

/-- **The end of Step 1, `:1827–1839`**: there is `w = γ(-μ)`, `-μ = k a` with `-ε/20 < a < 0`, whose future `I⁺(w, M_int)` is sent by `φ̃ ∘ ι` into the double cone
`(x⁺ + C⁻_{6/7}) ∩ (x⁻ + C⁺_{6/7})`, `x^± = (±¾ε, 0)`. At its points the time orientations agree and (PastPreserving) applies. -/
theorem exists_future_subset_doubleCone (hγr : (γ (-1)).1.1.2 < r₀) (h₀' : r₀ < rPlus d m) :
    ∃ a ∈ Ioo (-(ε / 20)) 0, ∀ z, (intTime d m).causality.lt ⊤ (γ (k * a)) z →
      z ∈ TimeOrientation.agreeSet ι (intTime d m) σ ∧ φ (ι z) ∈ doubleCone67 d (3 / 4 * ε) ∧ IsPastCaught γ r₀ z := by
  haveI := X.isCkExtension.setting.t2
  have hε := C.eps_pos
  have hk := C.pos
  have hs := slope67_pos
  have h₀ : 0 < r₀ := (γ (-1)).1.2.1.trans hγr
  have hιc : Continuous ι := X.isIsometricMap.contMDiff.continuous
  have hinj := X.isCkExtension.isEmbedding.injective
  have hirr : ∀ x, ¬ (intTime d m).causality.lt ⊤ x x := TimeOrientation.not_lt_self_of_isCausal (intTime_globallyHyperbolic (d := d) (m := m)).1
  have hγ1 := X.isPiecewiseTimelike.of_le one_le_inf
  -- the numbers `x⁻ = -¾ε`, `y₀⁻ = -ε/10`, `y₀⁺ = -ε/20`
  have hx : -(3 / 4 * ε) ∈ Ioo (-ε) 0 := ⟨by linarith, by linarith⟩
  have hy1 : -(ε / 10) ∈ Ioo (-ε) 0 := ⟨by linarith, by linarith⟩
  have hy2 : -(ε / 20) ∈ Ioo (-ε) 0 := ⟨by linarith, by linarith⟩
  have Ax := C.axis_mem X hx
  have A1 := C.axis_mem X hy1
  have A2 := C.axis_mem X hy2
  -- Step 1.4, the open set `U`
  set W : Set (Interior d m) := ι ⁻¹' (φ.source ∩ φ ⁻¹' doubleCone67 d (3 / 4 * ε)) with hW
  have hWo : IsOpen W := (φ.isOpen_inter_preimage (isOpen_doubleCone67 _)).preimage hιc
  have hK : closure (sepSet γ (k * -(ε / 10)) (k * -(ε / 20))) ⊆ W := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := C.closure_sepSet X hy1 hx
    exact ⟨h1, mem_doubleCone67_iff.2 (closedConeDiamond_subset (by linarith) (by linarith) h2)⟩
  -- Step 1.5
  obtain ⟨μ, hμ, hmeet⟩ := exists_forall_meets one_ne_zero hγ1 X.tendsto_radius A1.1.1 (by nlinarith) A2.1.2 hWo hK
    (X.lt Ax.1 A1.1 (by nlinarith) : (intTime d m).causality.lt ⊤ (γ (k * -(3 / 4 * ε))) _)
  have hka : k * (-μ / k) = -μ := by field_simp
  have ha : -μ / k ∈ Ioo (-(ε / 20)) 0 := ⟨by rw [lt_div_iff₀ hk]; linarith [hμ.1], div_neg_of_neg_of_pos hμ.2 hk⟩
  refine ⟨-μ / k, ha, fun z hz ↦ ?_⟩
  set a := -μ / k with hadef
  rw [← hka] at hmeet
  have haI : a ∈ Ioo (-ε) 0 := ⟨hy2.1.trans ha.1, ha.2⟩
  have Aw := C.axis_mem X haI
  set w := γ (k * a) with hw
  have hwr : w.1.1.2 < r₀ := (X.radius_le Aw.1).trans_lt hγr
  have hcaught : ∀ q, (intTime d m).causality.le ⊤ w q → IsPastCaught γ r₀ q := fun q hq ↦
    X.isPastCaught_of_le h₀ h₀' hγr Aw.1 ((intTime d m).causality.le_refl trivial) hwr hq
  have hwag := C.axis_mem_agreeSet X haI
  have hwW : w ∈ W := ⟨Aw.2.1, by
    change φ (ι w) ∈ doubleCone67 d (3 / 4 * ε)
    rw [Aw.2.2]
    have e1 : (a • stdVec 0 : CoordSpace d) 0 = a := by simp
    have e2 : spacePart d (a • stdVec 0 : CoordSpace d) = 0 := by rw [map_smul, spacePart_stdVec_zero, smul_zero]
    constructor <;> rw [e1, e2, norm_zero] <;> apply mul_pos hs <;> linarith [ha.1, ha.2]⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨c, hc, -, hc0, hc1⟩ := (TimeOrientation.causality_lt_iff_exists_curveOn_Icc (n := 1) one_ne_zero zero_lt_one).1 hz
  have hcc : ContinuousOn c (Icc 0 1) := hc.continuousOn one_ne_zero
  -- the curve does not leave `U`
  have hall : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ W := by
    by_contra hex
    push Not at hex
    obtain ⟨u₀, hu₀, hu₀W⟩ := hex
    have hB : IsCompact (Icc (0 : ℝ) 1 ∩ c ⁻¹' Wᶜ) := isCompact_Icc.of_isClosed_subset (hcc.preimage_isClosed_of_isClosed isClosed_Icc hWo.isClosed_compl) inter_subset_left
    obtain ⟨s, ⟨hsI, hsW⟩, hmin⟩ := hB.exists_isLeast ⟨u₀, hu₀, hu₀W⟩
    have hsW : c s ∉ W := hsW
    have hs0 : 0 < s := lt_of_le_of_ne hsI.1 fun h ↦ hsW (by rw [← h, hc0]; exact hwW)
    have hsub : Icc 0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hsI.2
    have hbelow : ∀ t ∈ Ico 0 s, c t ∈ W := fun t ht ↦ by
      by_contra h; exact absurd (hmin ⟨⟨ht.1, ht.2.le.trans hsI.2⟩, h⟩) (not_le.2 ht.2)
    -- `φ̃(ι(σ(s₀)))` is in the closed double cone
    obtain ⟨hcomp, hbox⟩ := isCompact_closedDoubleCone67 (d := d) (h := 3 / 4 * ε) (ε := ε) (by linarith)
    have htar : closedDoubleCone67 d (3 / 4 * ε) ⊆ φ.target := fun y hy ↦ C.near.mem_target.2 (hbox hy)
    have hcl : IsClosed (ι ⁻¹' (φ.symm '' closedDoubleCone67 d (3 / 4 * ε))) := ((hcomp.image_of_continuousOn (φ.symm.continuousOn.mono htar)).isClosed).preimage hιc
    have hcs : c s ∈ ι ⁻¹' (φ.symm '' closedDoubleCone67 d (3 / 4 * ε)) := by
      have h1 : ContinuousWithinAt c (Ico 0 s) s := (hcc s hsI).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans hsI.2⟩
      have h2 : s ∈ closure (Ico 0 s) := by rw [closure_Ico hs0.ne]; exact right_mem_Icc.2 hs0.le
      exact hcl.closure_subset_iff.2 (fun x hx ↦ hx) (h1.mem_closure h2 fun t ht ↦ ⟨φ (ι (c t)), doubleCone67_subset_closed _ (hbelow t ht).2, φ.left_inv (hbelow t ht).1⟩)
    obtain ⟨y, hy, hyc⟩ := hcs
    have hsrc : ι (c s) ∈ φ.source := hyc ▸ φ.map_target (htar hy)
    have hφ : φ (ι (c s)) = y := by rw [← hyc, φ.right_inv (htar hy)]
    have hyn : y ∉ doubleCone67 d (3 / 4 * ε) := fun h ↦ hsW ⟨hsrc, by change φ (ι (c s)) ∈ doubleCone67 d (3 / 4 * ε); rwa [hφ]⟩
    -- (PastPreserving) applies to it
    have hwcs : (intTime d m).causality.lt ⊤ w (c s) := by rw [← hc0]; exact hc.lt_of_lt one_ne_zero (W := ⊤) (fun _ _ ↦ trivial) i0 hsI hs0
    have hsag : c s ∈ TimeOrientation.agreeSet ι (intTime d m) σ :=
      TimeOrientation.subset_agreeSet X.isIsometricMap (isPreconnected_Icc.image c (hcc.mono hsub))
        (by
          rintro _ ⟨t, ht, rfl⟩
          rcases ht.2.eq_or_lt with rfl | h
          exacts [hsrc, (hbelow t ⟨ht.1, h⟩).1])
        ⟨0, left_mem_Icc.2 hs0.le, hc0⟩ hwag (mem_image_of_mem c (right_mem_Icc.2 hs0.le))
    have hscaught := hcaught _ ((intTime d m).causality.le_of_lt hwcs)
    -- it is not `x⁻`
    have hwx : (intTime d m).causality.lt ⊤ (γ (k * -(3 / 4 * ε))) w := X.lt Ax.1 Aw.1 (by nlinarith [ha.1])
    have hne : y ≠ (-(3 / 4 * ε)) • stdVec 0 := fun h ↦ by
      have h1 : γ (k * -(3 / 4 * ε)) = c s := hinj (φ.injOn Ax.2.1 hsrc (by rw [Ax.2.2, hφ, h]))
      exact hirr _ ((intTime d m).causality.lt_trans hwx (h1 ▸ hwcs))
    -- the way down to `x⁻`
    have hxbox : ((-(3 / 4 * ε)) • stdVec 0 : CoordSpace d) ∈ coordBox d ε := C.near.mem_target.1 (Ax.2.2 ▸ φ.map_source Ax.2.1)
    obtain ⟨p, hp, h1, h2, h3⟩ := exists_way_down (by have := hd.out; omega) (h := 3 / 4 * ε) (ε := ε) (by positivity) (by linarith) hy hyn hne
    obtain ⟨c', hc', hc'0, hc'1, hav⟩ : ∃ c' : ℝ → Interior d m, (intTime d m).IsPiecewiseTimelike 1 (Icc 0 1) c' ∧ c' 0 = γ (k * -(3 / 4 * ε)) ∧ c' 1 = c s ∧
        ∀ t ∈ Icc (0 : ℝ) 1, c' t ∉ W := by
      have start : ∀ c₁ : ℝ → Interior d m, c₁ 0 ∈ TimeOrientation.agreeSet ι (intTime d m) σ → φ (ι (c₁ 0)) = (-(3 / 4 * ε)) • stdVec 0 → c₁ 0 = γ (k * -(3 / 4 * ε)) := fun c₁ h4 h5 ↦
        hinj (φ.injOn h4.1 Ax.2.1 (by rw [h5, Ax.2.2]))
      rcases h1 with h1 | ⟨h1, h1'⟩
      · obtain ⟨c₁, k1, k2, k3, k4, -⟩ := C.exists_segment_below X hsag hscaught h₀' hxbox (by rw [hφ, h1]; exact h2)
        refine ⟨c₁, k1, start c₁ k4 (by rw [k3 0 i0]; simp), k2, fun t ht h ↦ h3 t ht ?_⟩
        rw [← h1, ← hφ, ← k3 t ht]; exact h.2
      · obtain ⟨c₂, k1, k2, k3, k4, k5⟩ := C.exists_segment_below X hsag hscaught h₀' hp (by rw [hφ]; exact h1)
        have k6 : φ (ι (c₂ 0)) = p := by rw [k3 0 i0]; simp
        obtain ⟨c₁, l1, l2, l3, l4, -⟩ := C.exists_segment_below X k4 k5 h₀' hxbox (by rw [k6]; exact h2)
        obtain ⟨c₃, n1, n2, n3, n4⟩ := l1.exists_concat one_ne_zero k1 l2
        refine ⟨c₃, n1, n2.trans (start c₁ l4 (by rw [l3 0 i0]; simp)), n3.trans k2, fun t ht h ↦ ?_⟩
        rcases n4 t ht with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
        · refine h3 u hu ?_
          rw [← k6, ← l3 u hu, ← e]; exact h.2
        · refine h1' u hu ?_
          rw [← hφ, ← k3 u hu, ← e]; exact h.2
    obtain ⟨t, ht, h4⟩ := hmeet _ hwcs c' hc' hc'0 hc'1
    exact hav t ht h4
  have hag : c 1 ∈ TimeOrientation.agreeSet ι (intTime d m) σ :=
    TimeOrientation.subset_agreeSet X.isIsometricMap (isPreconnected_Icc.image c hcc) (by rintro _ ⟨t, ht, rfl⟩; exact (hall t ht).1) ⟨0, i0, hc0⟩ hwag (mem_image_of_mem c i1)
  rw [hc1] at hag
  exact ⟨hag, (hc1 ▸ hall 1 i1).2, hcaught _ ((intTime d m).causality.le_of_lt hz)⟩

end ExitChart

end Schwarzschild
end Lorentz
