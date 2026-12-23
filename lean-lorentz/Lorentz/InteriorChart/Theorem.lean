import Lorentz.InteriorChart.Chart

/-!
# The end of Step 1 of Theorem 4.11: the chart `ψ̃`

Programme target T-loc-schw-interior-chart (`programme/roadmap.toml`; layer 3, model `schwarzschild`). **No label is marked.** Source: Sbierski, arXiv 1507.00601, proof of
`schwthm:Inex` (Theorem 4.11), `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`.

`:1564–1572` and `:1841–1850`. The hypothesis is `InteriorExit`, the set-up of the proof, which is by contradiction: Theorem 4.11 says that no instance exists, and none is given.

* **`StepOneChart`**: the chart `ψ̃`, with the numbers `μ, ε, ρ, δ`, and the properties 1 to 4 of the print; and a fifth one, used in Step 3: the vertical line of the chart below a point of
  `I⁺(γ(-μ))` is in `ι(M_int)`.
* **`InteriorExit.exists_stepOneChart`**: it exists, with `ρ = (√13/8) ε` and `δ = ε/25`.
* `StepOneChart.sSup_lt`: property 4 in the words of the print, by a supremum.

## Hypothesis checklist

| paper | here |
|---|---|
| the set-up of the proof, `:1560` | `InteriorExit`, carried |
| `B^d_{ρ+δ}(0)` | `Metric.ball 0 (ρ + δ)` of `EuclideanSpace ℝ (Fin d)`; `(s, y)` is `flowPoint s y`, `y` is `spacePart d x` |
| `ρ` with `{0} × B^d_ρ(0) = (x⁺ + C⁻_{6/7}) ∩ {x₀ = 0}`, `:1841` | `ρ = (√13/6)(3/4) ε` |
| « there exists a `δ > 0` », `:1842` | `δ = ε/25`; it serves for the properties 3 and 4 together, which ask `ρ + δ ≤ (√11/5) t` with `t = ¾ε + (time of γ̃(-μ)) + ⅕ε` and `t = ¾ε` |

## SCOPE (disclosed)

* **The set-up is to be refuted**: by Theorem 4.11 no `InteriorExit` exists, so `exists_stepOneChart` is a step of a proof by contradiction and has no instance.
* The chart does not depend on `r₀`: `S_aux` does not appear in the statement. Steps 2 and 3 are not here.
* `leaves` asks a time `s ∈ ]-ε, ε[` at which the line is outside `ι(M_int)`; `sSup_lt` deduces the printed form from it and from `slab`.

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

variable (gM ι γ γ') in
/-- **The chart `ψ̃ : Ũ → ]-ε, ε[ × B^d_{ρ+δ}(0)` of Step 1 of Theorem 4.11** (`:1564–1572`), `Ũ = ψ.source`, with the point `γ(-μ)`. `bounds`, `future`, `slab`, `leaves` are the properties 1 to
4 of the print, in this order; `below` is a fifth one, used in Step 3 (`:1933`, `:1982`). -/
structure StepOneChart (μ ε ρ δ : ℝ) (ψ : OpenPartialHomeomorph M (CoordSpace d)) : Prop where
  mu_mem : -μ ∈ Ioo (-1 : ℝ) 0
  eps_pos : 0 < ε
  rho_pos : 0 < ρ
  delta_pos : 0 < δ
  add_lt : ρ + δ < ε
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, CoordSpace d) ∞ ψ ψ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E') ∞ ψ.symm ψ.target
  mem_target : ∀ x, x ∈ ψ.target ↔ x 0 ∈ Ioo (-ε) ε ∧ spacePart d x ∈ _root_.Metric.ball 0 (ρ + δ)
  end_mem : γ' 0 ∈ ψ.source ∧ ψ (γ' 0) = 0
  bounds : ∃ C c : ℝ, c < 0 ∧ ∀ x ∈ ψ.target, (∀ μ ν, |gM.components ψ x μ ν| ≤ C) ∧ gM.components ψ x 0 0 ≤ c
  future : ∀ p, (intTime d m).causality.lt ⊤ (γ (-μ)) p → ι p ∈ ψ.source ∧ spacePart d (ψ (ι p)) ∈ _root_.Metric.ball 0 ρ
  slab : ∀ x ∈ ψ.target, x 0 ≤ -(19 / 20 * ε) → ∃ p, (intTime d m).causality.lt ⊤ p (γ (-μ)) ∧ ι p = ψ.symm x
  leaves : ∀ y ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ + δ), ∃ s ∈ Ioo (-ε) ε, ψ.symm (flowPoint s y) ∉ range ι
  below : ∀ p, (intTime d m).causality.lt ⊤ (γ (-μ)) p → ∀ s ∈ Ioc (-ε) (ψ (ι p) 0), ψ.symm (flowPoint s (spacePart d (ψ (ι p)))) ∈ range ι

/-- **Property 4 as printed** (`:1569`): the supremum of the `s₀ ∈ ]-ε, ε[` such that `ψ̃⁻¹(s, y) ∈ ι(M_int)` for all `s ∈ ]-ε, s₀[` is less than `ε`. The set is not empty and is bounded. -/
theorem StepOneChart.sSup_lt {μ ε ρ δ : ℝ} {ψ : OpenPartialHomeomorph M (CoordSpace d)} (h : StepOneChart gM ι γ γ' μ ε ρ δ ψ) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ _root_.Metric.ball 0 (ρ + δ)) :
    {s₀ | s₀ ∈ Ioo (-ε) ε ∧ ∀ s ∈ Ioo (-ε) s₀, ψ.symm (flowPoint s y) ∈ range ι}.Nonempty ∧
      sSup {s₀ | s₀ ∈ Ioo (-ε) ε ∧ ∀ s ∈ Ioo (-ε) s₀, ψ.symm (flowPoint s y) ∈ range ι} < ε := by
  have hε := h.eps_pos
  have hne : {s₀ | s₀ ∈ Ioo (-ε) ε ∧ ∀ s ∈ Ioo (-ε) s₀, ψ.symm (flowPoint s y) ∈ range ι}.Nonempty :=
    ⟨-(19 / 20 * ε), ⟨by linarith, by linarith⟩, fun s hs ↦ by
      obtain ⟨p, -, hp⟩ := h.slab (flowPoint s y) ((h.mem_target _).2 ⟨⟨hs.1, by change s < ε; linarith [hs.2]⟩, by rwa [spacePart_flowPoint]⟩) hs.2.le
      exact ⟨p, hp⟩⟩
  obtain ⟨s₁, hs₁, hs₁r⟩ := h.leaves y hy
  exact ⟨hne, (csSup_le hne fun s₀ hs₀ ↦ not_lt.1 fun h1 ↦ hs₁r (hs₀.2 s₁ ⟨hs₁.1, h1⟩)).trans_lt hs₁.2⟩

omit hd in
/-- `c ∂/∂x₀ + (0, z)` is in `C⁺_{5/6}` if `|z| ≤ (33/50) c`. -/
private theorem mem_cone_of {x y : CoordSpace d} (h0 : x 0 < y 0) (h : ‖spacePart d y - spacePart d x‖ ≤ 33 / 50 * (y 0 - x 0)) : y - x ∈ conePlus d (5 / 6) :=
  mem_conePlus_56_of_le (by rw [PiLp.sub_apply]; linarith) (by rwa [map_sub, PiLp.sub_apply])

/-- **Step 1 of the proof of Theorem 4.11** (`:1564–1850`): under the set-up of the proof the chart `ψ̃` exists, inside a given neighbourhood `O` of `γ̃(0)`. The numbers are `ρ = (√13/8) ε`, that of the
print (`:1841`), and `δ = ε/25`. -/
theorem InteriorExit.exists_stepOneChart (X : InteriorExit gM ι γ γ') {O : Set M} (hO : O ∈ 𝓝 (γ' 0)) :
    ∃ (μ ε ρ δ : ℝ) (ψ : OpenPartialHomeomorph M (CoordSpace d)), StepOneChart gM ι γ γ' μ ε ρ δ ψ ∧ ψ.source ⊆ O ∧ ρ = √13 / 8 * ε ∧ δ = ε / 25 := by
  obtain ⟨k, hk, hch⟩ := X.exists_exitChart
  obtain ⟨r₀, hγr, h₀'⟩ := exists_between (γ (-1)).1.2.2
  obtain ⟨ε, φ, σ, C, hφO⟩ := hch r₀ hγr h₀' O hO
  have hε := C.eps_pos
  have h₀ : 0 < r₀ := (γ (-1)).1.2.1.trans hγr
  obtain ⟨a, ha, hfut⟩ := C.exists_future_subset_doubleCone X hγr h₀'
  have hs := slope67_pos
  have hs1 := slope67_lt
  have haI : a ∈ Ioo (-ε) 0 := ⟨by linarith [ha.1], ha.2⟩
  have Aw := C.axis_mem X haI
  have hwag := C.axis_mem_agreeSet X haI
  have hwc := X.isPastCaught_curve h₀ h₀' hγr Aw.1
  have e0 : φ (ι (γ (k * a))) 0 = a := by rw [Aw.2.2]; simp
  have e0' : spacePart d (φ (ι (γ (k * a)))) = 0 := by rw [Aw.2.2, map_smul, spacePart_stdVec_zero, smul_zero]
  have hend := C.axis 0 ⟨by linarith, le_rfl⟩
  rw [mul_zero, zero_smul] at hend
  -- the numbers
  set ρ := slope67 * (3 / 4 * ε) with hρ
  set δ := ε / 25 with hδ
  have hρ0 : 0 < ρ := by positivity
  have hδ0 : 0 < δ := by positivity
  have hρδ : ρ + δ < 491 / 1000 * ε := by rw [hρ, hδ]; nlinarith
  -- the chart
  set T : Set (CoordSpace d) := {x | spacePart d x ∈ _root_.Metric.ball 0 (ρ + δ)} with hT
  have hTo : IsOpen T := _root_.Metric.isOpen_ball.preimage (spacePart d).continuous
  let ψ : OpenPartialHomeomorph M (CoordSpace d) := (φ.symm.restrOpen T hTo).symm
  have ht : ψ.target = φ.target ∩ T := rfl
  have hsource : ∀ q ∈ φ.source, φ q ∈ T → q ∈ ψ.source := fun q hq h ↦ by
    have h1 := ψ.map_target (show φ q ∈ ψ.target from ⟨φ.map_source hq, h⟩)
    rwa [show ψ.symm (φ q) = q from φ.left_inv hq] at h1
  have hsub : ψ.source ⊆ φ.source := fun q hq ↦ by
    have h1 : φ.symm (ψ q) = q := ψ.left_inv hq
    rw [← h1]; exact φ.map_target (ψ.map_source hq).1
  have hbox : ∀ x : CoordSpace d, x 0 ∈ Ioo (-ε) ε → spacePart d x ∈ _root_.Metric.ball 0 (ρ + δ) → x ∈ coordBox d ε := fun x h0 h ↦ by
    rw [mem_ball_zero_iff] at h
    refine Fin.cases h0 fun i ↦ ?_
    have h3 : |x i.succ| ≤ ‖spacePart d x‖ := by simpa using PiLp.norm_apply_le (spacePart d x) i
    have := abs_lt.1 (h3.trans_lt (h.trans_le (by linarith : ρ + δ ≤ ε)))
    exact this
  have hmt : ∀ x, x ∈ ψ.target ↔ x 0 ∈ Ioo (-ε) ε ∧ spacePart d x ∈ _root_.Metric.ball 0 (ρ + δ) := fun x ↦ by
    rw [ht]
    exact ⟨fun h ↦ ⟨C.near.mem_target.1 h.1 0, h.2⟩, fun h ↦ ⟨C.near.mem_target.2 (hbox x h.1 h.2), h.2⟩⟩
  -- property 3
  have hslab : ∀ x : CoordSpace d, x 0 ∈ Ioc (-ε) (-(19 / 20 * ε)) → spacePart d x ∈ _root_.Metric.ball 0 (ρ + δ) →
      ∃ p, ι p = φ.symm x ∧ (intTime d m).causality.lt ⊤ p (γ (k * a)) ∧ p ∈ TimeOrientation.agreeSet ι (intTime d m) σ ∧ IsPastCaught γ r₀ p := fun x h0 h ↦ by
    obtain ⟨p, -, h1⟩ := C.pastPreserving_cone X hwag hwc h₀' (hbox x ⟨h0.1, by linarith [h0.2]⟩ h) (mem_cone_of (by rw [e0]; linarith [h0.2, ha.1]) (by
      rw [e0, e0', zero_sub, norm_neg]
      rw [mem_ball_zero_iff] at h
      linarith [h0.2, ha.1]))
    exact ⟨p, h1⟩
  refine ⟨-(k * a), ε, ρ, δ, ψ, ⟨?_, hε, hρ0, hδ0, by linarith, C.near.contMDiffOn.mono hsub, C.near.contMDiffOn_symm.mono fun x hx ↦ hx.1, hmt, ?_, ?_, ?_, ?_, ?_, ?_⟩, hsub.trans hφO, ?_, rfl⟩
  · rw [neg_neg]
    refine ⟨?_, Aw.1.2⟩
    have h1 := (C.axis_mem X (s := -(ε / 20)) ⟨by linarith, by linarith⟩).1.1
    nlinarith [ha.1]
  · exact ⟨hsource _ hend.2.1 (by rw [hend.2.2]; simp [hT]; positivity), hend.2.2⟩
  · -- property 1
    refine ⟨1 + coneDelta d, -1 + coneDelta d, ?_, fun x hx ↦ ?_⟩
    · have h1 := coneDelta_mul d
      have h2 := coneDelta_pos d
      nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    · have h1 := C.near.near x (C.near.mem_target.1 hx.1)
      constructor
      · intro μ ν
        have h2 : |minkowskiMatrix d μ ν| ≤ 1 := by
          unfold minkowskiMatrix
          rw [Matrix.diagonal_apply]
          split_ifs
          · induction μ using Fin.cases <;> simp
          · simp
        have h3 : gM.components ψ x μ ν = minkowskiMatrix d μ ν + (gM.components φ x μ ν - minkowskiMatrix d μ ν) := by
          rw [add_sub_cancel]; rfl
        rw [h3]
        exact (abs_add_le _ _).trans (add_le_add h2 (h1 μ ν).le)
      · have h2 := (abs_lt.1 (h1 0 0)).2
        have h3 : minkowskiMatrix d 0 0 = -1 := by simp [minkowskiMatrix]
        rw [h3] at h2
        change gM.components φ x 0 0 ≤ _
        linarith
  · -- property 2
    intro p hp
    rw [neg_neg] at hp
    obtain ⟨h1, h2, -⟩ := hfut p hp
    have h3 := norm_spacePart_lt h2
    exact ⟨hsource _ h1.1 (by change spacePart d (φ (ι p)) ∈ _root_.Metric.ball 0 (ρ + δ); rw [mem_ball_zero_iff]; linarith), mem_ball_zero_iff.2 h3⟩
  · intro x hx h0
    obtain ⟨h1, h2⟩ := (hmt x).1 hx
    obtain ⟨p, hp, hpw, -⟩ := hslab x ⟨h1.1, h0⟩ h2
    exact ⟨p, by rwa [neg_neg], hp⟩
  · -- property 4
    intro y hy
    by_contra hall
    push Not at hall
    have hall : ∀ s ∈ Ioo (-ε) ε, φ.symm (flowPoint s y) ∈ range ι := hall
    have fp0 : ∀ s, (flowPoint s y : CoordSpace d) 0 = s := fun s ↦ rfl
    have hyb : ∀ s, spacePart d (flowPoint s y : CoordSpace d) ∈ _root_.Metric.ball 0 (ρ + δ) := fun s ↦ by rwa [spacePart_flowPoint]
    set s₁ := -(19 / 20 * ε) with hs₁
    set s₂ := 3 / 4 * ε with hs₂
    obtain ⟨p, hp, hpw, hpa, hpc⟩ := hslab (flowPoint s₁ y) ⟨by change -ε < s₁; linarith, le_rfl⟩ (hyb _)
    have hline : ∀ t : ℝ, (flowPoint s₁ y : CoordSpace d) + t • (flowPoint s₂ y - flowPoint s₁ y) = flowPoint (s₁ + t * (s₂ - s₁)) y := fun t ↦ by
      rw [flowPoint_add, show s₂ = s₁ + (s₂ - s₁) by ring, flowPoint_add, add_sub_cancel_left, smul_smul]; ring_nf
    have hb1 := hbox (flowPoint s₁ y) ⟨by change -ε < s₁; linarith, by change s₁ < ε; linarith⟩ (hyb _)
    have hb2 := hbox (flowPoint s₂ y) ⟨by change -ε < s₂; linarith, by change s₂ < ε; linarith⟩ (hyb _)
    have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    obtain ⟨c, hc, h1⟩ := C.exists_segment X hb1 hb2 (mem_cone_of (by rw [fp0, fp0]; linarith) (by rw [spacePart_flowPoint, spacePart_flowPoint, sub_self, norm_zero, fp0, fp0]; linarith))
      (fun t ht ↦ by rw [hline]; exact hall _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩) hpa i0 (by rw [hp]; simp)
    have hinj := X.isCkExtension.isEmbedding.injective
    have hc0 : c 0 = p := hinj (by rw [(h1 0 i0).1, hp]; simp)
    have hlt : (intTime d m).causality.lt ⊤ p (c 1) := by rw [← hc0]; exact hc.lt_of_lt one_ne_zero (W := ⊤) (fun _ _ ↦ trivial) i0 i1 zero_lt_one
    have hq : φ (ι (c 1)) = flowPoint s₂ y := by
      rw [(h1 1 i1).1, hline, show s₁ + 1 * (s₂ - s₁) = s₂ by ring, φ.right_inv (C.near.mem_target.2 hb2)]
    have hcaught := X.isPastCaught_of_le h₀ h₀' hγr Aw.1 ((intTime d m).causality.le_of_lt hpw) hpc.1 ((intTime d m).causality.le_of_lt hlt)
    obtain ⟨p₀, -, hp₀, -⟩ := C.pastPreserving_cone X (h1 1 i1).2 hcaught h₀' (zero_mem_coordBox hε) (mem_cone_of (by rw [hq, fp0]; simp only [PiLp.zero_apply]; linarith) (by
      rw [hq, spacePart_flowPoint, map_zero, sub_zero, fp0]
      rw [mem_ball_zero_iff] at hy
      simp only [PiLp.zero_apply]
      linarith))
    exact X.notMem_range ⟨p₀, by rw [hp₀, ← hend.2.2, φ.left_inv hend.2.1]⟩
  · -- the fifth property
    intro p hp s hs'
    rw [neg_neg] at hp
    obtain ⟨h1, h2, h3⟩ := hfut p hp
    change φ.symm (flowPoint s (spacePart d (φ (ι p)))) ∈ range ι
    have hs' : s ∈ Ioc (-ε) (φ (ι p) 0) := hs'
    have hpb : φ (ι p) ∈ coordBox d ε := C.near.mem_target.1 (φ.map_source h1.1)
    rcases hs'.2.eq_or_lt with h | h
    · rw [h, flowPoint_spacePart, φ.left_inv h1.1]; exact mem_range_self p
    · have e : flowPoint s (spacePart d (φ (ι p))) = φ (ι p) - (φ (ι p) 0 - s) • stdVec 0 :=
        eq_sub_of_add_eq (by rw [← flowPoint_add, add_sub_cancel, flowPoint_spacePart])
      rw [e]
      refine C.vertical_mem_range X h1 h3 h₀' (sub_pos.2 h) ?_
      rw [← e]
      refine hbox _ ⟨hs'.1, h.trans (hpb 0).2⟩ ?_
      rw [spacePart_flowPoint, mem_ball_zero_iff]
      linarith [norm_spacePart_lt h2]
  · rw [hρ]; unfold slope67; ring

end Schwarzschild
end Lorentz
