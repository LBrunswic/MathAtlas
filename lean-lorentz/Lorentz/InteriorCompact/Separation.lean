import Lorentz.InteriorOneConnected
import Lorentz.InteriorDiameter

/-!
# Step 1.3 of Theorem 4.11: the set `K` separates, and its closure is compact

Programme target T-loc-schw-interior-compact (`programme/roadmap.toml`; layer 3, model `schwarzschild`). **No label is marked.** Source: Sbierski, arXiv 1507.00601, proof of
`schwthm:Inex` (Theorem 4.11), `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`.

Step 1.3, `:1640–1749`. It is about `M_int` and a timelike curve `γ` of `M_int` only: no extension, no chart.

* `sepSet γ a b`: **the set `K` of (DefK)**, `:1642`, for the times `a = y₀⁻`, `b = y₀⁺`; `sepSet_eq`: the printed formula.
* **`sepSet_timelikeSeparated`**: Step 1.3.1, `:1647–1676`: `K` timelike separates `γ(]b, 0[)` from `I⁻(γ(a))`, in the sense of Definition 2.14.
* **`sepSet_subset_box`, `isCompact_closure_sepSet`**: Step 1.3.2, `:1679–1749`: `K` is in a compact box of `M_int`, so its closure is compact.
* `int_exists_tube`, `int_exists_radius`: the claim of Step 1.3.2, by openness of `≪` and an isometry in place of the deformation of `γ` (`:1691–1727`). First written in the audit of
  T-loc-schw-interior-infinite-diameter.
* `int_exists_tendsto_past`: a future timelike curve over `]a, b]` along which `r ≤ r₀ < r₊` has a limit at `a`. `sepSet_instance`: a radial line.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `γ` a timelike curve of `M_int` over `[-1, 0[` | ✓ carried, future-directed; ⚠ weakened: class C^n, `n ≠ 0` |
| `y₀⁻ < y₀⁺ < 0` | ✓ carried in Step 1.3.1; for the compactness only `-1 ≤ y₀⁺ < 0` |
| `r(γ(s)) → 0`; the extension `ι` | ⚠ weakened: not used |

## SCOPE (disclosed)

* The curves of Definition 2.14 are of the class C^n of `γ`.
* `r(γ(s)) → 0` is not used in this file: `sepSet_subset_box` holds for every timelike `γ` over `[-1, 0[`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter InnerProductGeometry
open scoped Manifold ContDiff Lorentz.WarpedProduct

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)]

/-! ### A tube of the future of a point -/

/-- **The tube of Step 1.3.2** (`:1681–1727`): if `y ≪ x` in `M_int` there is `δ > 0` such that `y ≪ p` for every `p` that has the radius of a point `x′ ≥ x` and is at a distance `< δ` from it in
`t` and on the sphere. `≪` is open, and a translation of `t` with a small rotation carries `x ≤ x′` to a point near `x` and to `p`. -/
theorem int_exists_tube {y x : Interior d m} (h : (intTime d m).causality.lt ⊤ y x) : ∃ δ > 0, ∀ x' p : Interior d m, (intTime d m).causality.le ⊤ x x' →
    p.1.1.2 = x'.1.1.2 → |p.1.1.1 - x'.1.1.1| < δ → angle (x'.2 : EuclideanSpace ℝ (Fin d)) p.2 < δ → (intTime d m).causality.lt ⊤ y p := by
  obtain ⟨lam, hl, κ, hκ, hb⟩ := int_exists_block h
  refine ⟨min lam κ, lt_min hl hκ, fun x' p hx hr ht hθ ↦ ?_⟩
  obtain ⟨A, -, hA, hA'⟩ := exists_rotation_sph x'.2 p.2
  set G := intIso m 1 (p.1.1.1 - x'.1.1.1) A with hG
  have h1 : G x' = p := by
    refine Prod.ext (Subtype.ext (Prod.ext ?_ hr.symm)) hA
    change (((1 : ℤˣ) : ℤ) : ℝ) * x'.1.1.1 + (p.1.1.1 - x'.1.1.1) = _
    simp
  have h2 : (intTime d m).causality.lt ⊤ y (G x) := by
    refine hb _ ?_ (le_of_eq rfl) ?_
    · change |((((1 : ℤˣ) : ℤ) : ℝ) * x.1.1.1 + (p.1.1.1 - x'.1.1.1)) - x.1.1.1| ≤ lam
      simpa using (ht.trans_le (min_le_left _ _)).le
    · rw [angle_comm]
      exact ((hA' x.2).trans_lt hθ).trans_le (min_le_right _ _)
  have h3 : (intTime d m).causality.le ⊤ (G x) (G x') := ((intIso_isIsometricMap 1 _ A).rel_iff rfl (intIso_preserves 1 _ A) (intIso m 1 _ A).injective (U := ⊤) (W := ⊤) (by simp)).1.1 hx
  rw [h1] at h3
  exact (Metric.IsCkMetric.causality_pushUp (intTime d m) le_rfl (intMetric_isCkMetric 1)).2.1.lt_of_lt_of_le h2 h3

/-- **The core of Step 1.3.2** (`:1729–1738`): if `y ≪ x` there is `r₁ > 0` such that `y ≪ p` for every `p` with `r(p) ≤ r₁`, `p ≤ q`, where `q ≥ x′ ≥ x` and `x′` has the radius of `p`. For
`x′`, `q` on the curve `γ`: `I⁻(γ(s)) ∩ {r ≤ r₁} ⊆ I⁺(y)`. -/
theorem int_exists_radius {y x : Interior d m} (h : (intTime d m).causality.lt ⊤ y x) : ∃ r₁ ∈ Ioo 0 x.1.1.2, ∀ x' q p : Interior d m,
    (intTime d m).causality.le ⊤ x x' → (intTime d m).causality.le ⊤ x' q → (intTime d m).causality.le ⊤ p q → p.1.1.2 = x'.1.1.2 → p.1.1.2 ≤ r₁ →
      (intTime d m).causality.lt ⊤ y p := by
  obtain ⟨δ, hδ, h1⟩ := int_exists_tube h
  obtain ⟨r₁, hr₁, h2⟩ := int_exists_reach_lt (d := d) (m := m) (half_pos hδ) x.1.2.1 x.1.2.2
  refine ⟨r₁, hr₁, fun x' q p hx hx'q hpq hr hr' ↦ h1 x' p hx hr ?_ ?_⟩
  · have a1 := (h2 hpq hr').2
    have a2 := (h2 hx'q (hr ▸ hr')).2
    rw [abs_sub_comm] at a1
    have := abs_sub_le p.1.1.1 q.1.1.1 x'.1.1.1
    linarith
  · have a1 := (h2 hpq hr').1
    have a2 := (h2 hx'q (hr ▸ hr')).1
    have := angle_le_angle_add_angle (x'.2 : EuclideanSpace ℝ (Fin d)) q.2 p.2
    rw [angle_comm (q.2 : EuclideanSpace ℝ (Fin d)) p.2] at this
    linarith

/-! ### Boxes of `M_int`, and curves that stay in one -/

omit hd hm in
/-- `{|t - t₀| ≤ T, r₁ ≤ r ≤ r₂}` is compact, for `0 < r₁` and `r₂ < r₊`. -/
theorem isCompact_intBox (t₀ T : ℝ) {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : r₂ < rPlus d m) :
    IsCompact {x : Interior d m | |x.1.1.1 - t₀| ≤ T ∧ r₁ ≤ x.1.1.2 ∧ x.1.1.2 ≤ r₂} := by
  let Q := Icc (t₀ - T) (t₀ + T) ×ˢ Icc r₁ r₂
  haveI : CompactSpace Q := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let F : Q × Sph d → Interior d m := fun p ↦ (⟨p.1.1, h1.trans_le p.1.2.2.1, p.1.2.2.2.trans_lt h2⟩, p.2)
  have hF : Continuous F := by fun_prop
  convert isCompact_range hF using 1
  ext x
  constructor
  · rintro ⟨h3, h4, h5⟩
    rw [abs_le] at h3
    exact ⟨(⟨x.1.1, ⟨by linarith [h3.1], by linarith [h3.2]⟩, h4, h5⟩, x.2), rfl⟩
  · rintro ⟨p, rfl⟩
    have h3 := p.1.2.1
    exact ⟨abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩, p.1.2.2.1, p.1.2.2.2⟩

/-- **A future timelike curve of `M_int` over `]a, b]` along which `r` stays below `r₀ < r₊` has a limit at `a`.** -/
theorem int_exists_tendsto_past {n : ℕ∞ω} (hn : n ≠ 0) {a b r₀ : ℝ} (hab : a < b) (h₀ : r₀ < rPlus d m) {c : ℝ → Interior d m} (hc : (intTime d m).IsPiecewiseTimelike n (Ioc a b) c)
    (hr : ∀ s ∈ Ioc a b, (c s).1.1.2 ≤ r₀) : ∃ x, Tendsto c (𝓝[>] a) (𝓝 x) := by
  have hle : ∀ s ∈ Ioc a b, ∀ s' ∈ Ioc a b, s ≤ s' → (intTime d m).causality.le ⊤ (c s) (c s') := fun s hs s' hs' hss ↦ by
    rcases hss.eq_or_lt with rfl | h
    · exact (intTime d m).causality.le_refl trivial
    · exact (intTime d m).causality.le_of_lt (hc.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hs hs' h)
  have hbI : b ∈ Ioc a b := ⟨hab, le_rfl⟩
  -- the limit of `r`
  have hanti : AntitoneOn (fun s ↦ (c s).1.1.2) (Ioo a b) := fun s hs s' hs' hss ↦
    ((int_le_of_le (hle s ⟨hs.1, hs.2.le⟩ s' ⟨hs'.1, hs'.2.le⟩ hss)).1).elim (fun h ↦ by simp only [h]; exact le_rfl) le_of_lt
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, Tendsto (fun s ↦ (c s).1.1.2) (𝓝[>] a) (𝓝 r₁) :=
    ⟨_, hanti.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 hab) ⟨r₀, by rintro _ ⟨s, hs, rfl⟩; exact hr s ⟨hs.1, hs.2.le⟩⟩⟩
  have hev : ∀ᶠ s in 𝓝[>] a, s ∈ Ioo a b := Ioo_mem_nhdsGT hab
  have h1 : (c b).1.1.2 ≤ r₁ := ge_of_tendsto hr₁ (hev.mono fun s hs ↦
    ((int_le_of_le (hle s ⟨hs.1, hs.2.le⟩ b hbI hs.2.le)).1).elim (fun h ↦ by rw [h]) le_of_lt)
  have h2 : r₁ ≤ r₀ := le_of_tendsto hr₁ (hev.mono fun s hs ↦ hr s ⟨hs.1, hs.2.le⟩)
  have hpos : 0 < r₁ := (c b).1.2.1.trans_le h1
  have hlt : r₁ < rPlus d m := h2.trans_lt h₀
  -- `(t, θ)` is Cauchy
  let R : ℝ → ℝ := fun s ↦ rStarInt d m (c s).1.1.2 - angleReach d m (c s).1.1.2
  have hR : Tendsto R (𝓝[>] a) (𝓝 (rStarInt d m r₁ - angleReach d m r₁)) :=
    ((hasDerivAt_rStarInt hpos hlt).continuousAt.tendsto.comp hr₁).sub ((continuous_angleReach.tendsto r₁).comp hr₁)
  have hdist : ∀ s ∈ Ioo a b, ∀ s' ∈ Ioo a b, dist ((c s).1.1.1, (c s).2) ((c s').1.1.1, (c s').2) ≤ dist (R s) (R s') := by
    have key : ∀ s ∈ Ioo a b, ∀ s' ∈ Ioo a b, s ≤ s' → dist ((c s).1.1.1, (c s).2) ((c s').1.1.1, (c s').2) ≤ dist (R s) (R s') := fun s hs s' hs' hss ↦ by
      have h3 := hle s ⟨hs.1, hs.2.le⟩ s' ⟨hs'.1, hs'.2.le⟩ hss
      have a1 := int_abs_le_of_le h3
      have a2 := int_angle_le h3
      have a3 := norm_sub_le_angle (norm_eq_of_mem_sphere (c s).2) (norm_eq_of_mem_sphere (c s').2)
      have a4 := abs_nonneg ((c s').1.1.1 - (c s).1.1.1)
      have a5 := angle_nonneg ((c s).2 : EuclideanSpace ℝ (Fin d)) (c s').2
      rw [dist_comm (R s), Real.dist_eq]
      refine le_trans ?_ (le_abs_self _)
      refine max_le ?_ ?_
      · change dist (c s).1.1.1 (c s').1.1.1 ≤ _
        rw [dist_comm, Real.dist_eq]; simp only [R]; linarith
      · change dist (c s).2 (c s').2 ≤ _
        rw [Subtype.dist_eq, dist_eq_norm]; simp only [R]; linarith
    intro s hs s' hs'
    rcases le_total s s' with h | h
    · exact key s hs s' hs' h
    · rw [dist_comm, dist_comm (R s)]; exact key s' hs' s hs h
  obtain ⟨z, hz⟩ : ∃ z : ℝ × Sph d, Tendsto (fun s ↦ ((c s).1.1.1, (c s).2)) (𝓝[>] a) (𝓝 z) := by
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
    obtain ⟨T, hT, hT'⟩ := (Metric.cauchy_iff.1 hR.cauchy_map).2 ε hε
    have hT1 : R ⁻¹' T ∩ Ioo a b ∈ 𝓝[>] a := inter_mem hT hev
    refine ⟨_, image_mem_map hT1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    exact (hdist s hs.2 s' hs'.2).trans_lt (hT' _ hs.1 _ hs'.1)
  refine ⟨(⟨(z.1, r₁), hpos, hlt⟩, z.2), ?_⟩
  have h5 : Tendsto (fun s ↦ (c s).1) (𝓝[>] a) (𝓝 (⟨(z.1, r₁), hpos, hlt⟩ : intPlane d m)) :=
    tendsto_subtype_rng.2 (((continuous_fst.tendsto z).comp hz).prodMk_nhds hr₁)
  exact h5.prodMk_nhds ((continuous_snd.tendsto z).comp hz)

/-! ### The set `K` -/

/-- **The set `K` of (DefK)** (`:1640–1644`), for a curve `γ` over `[-1, 0[` and two times `a`, `b` (`y₀⁻`, `y₀⁺`): the points `≪` some `γ(s)` and `≫ γ(a)`, without those `≫ γ(b)`. The
pasts of `γ(s)` increase with `s`, so the union over `s` near `0` is the same. -/
def sepSet (γ : ℝ → Interior d m) (a b : ℝ) : Set (Interior d m) :=
  {x | (∃ s ∈ Ico (-1 : ℝ) 0, (intTime d m).causality.lt ⊤ x (γ s)) ∧ (intTime d m).causality.lt ⊤ (γ a) x ∧ ¬ (intTime d m).causality.lt ⊤ (γ b) x}

variable {n : ℕ∞ω} {γ : ℝ → Interior d m} {a b : ℝ}

/-- `K` is the printed set, with the union over `]-ε, 0[`. -/
theorem sepSet_eq (hn : n ≠ 0) (hγ : (intTime d m).IsPiecewiseTimelike n (Ico (-1) 0) γ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    sepSet γ a b = ((⋃ s ∈ Ioo (-ε) 0, {x | (intTime d m).causality.lt ⊤ x (γ s)}) ∩ {x | (intTime d m).causality.lt ⊤ (γ a) x}) \ {x | (intTime d m).causality.lt ⊤ (γ b) x} := by
  ext x
  simp only [sepSet, mem_setOf_eq, Set.mem_sdiff, mem_inter_iff, mem_iUnion, exists_prop, and_assoc]
  refine and_congr_left fun _ ↦ ⟨?_, fun ⟨s, hs, h⟩ ↦ ⟨s, ⟨by linarith [hs.1], hs.2⟩, h⟩⟩
  rintro ⟨s, hs, h⟩
  have h1 : max s (-ε / 2) < 0 := max_lt hs.2 (by linarith)
  have h2 : -ε < max s (-ε / 2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨max s (-ε / 2), ⟨h2, h1⟩, ?_⟩
  rcases (le_max_left s (-ε / 2)).eq_or_lt with h3 | h3
  · rwa [← h3]
  · exact (intTime d m).causality.lt_trans h (hγ.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hs ⟨by linarith [hs.1], h1⟩ h3)

/-- **Step 1.3.1** (`:1648–1676`): `K` timelike separates `γ(]b, 0[)` from `I⁻(γ(a))` (Definition 2.14), for `a < b`. -/
theorem sepSet_timelikeSeparated (hn : n ≠ 0) (hγ : (intTime d m).IsPiecewiseTimelike n (Ico (-1) 0) γ) (ha : -1 ≤ a) (hab : a < b) (hb : b < 0) :
    (intMetric d m).TimelikeSeparated n (sepSet γ a b) (γ '' Ioo b 0) {x | (intTime d m).causality.lt ⊤ x (γ a)} := by
  set C := (intTime d m).causality with hC
  have hG := intTime_globallyHyperbolic (d := d) (m := m)
  have hpush := (Metric.IsCkMetric.causality_pushUp (intTime d m) le_rfl (intMetric_isCkMetric 1)).2.1
  have hirr : ∀ x, ¬ C.lt ⊤ x x := TimeOrientation.not_lt_self_of_isCausal hG.1
  have haI : a ∈ Ico (-1 : ℝ) 0 := ⟨ha, hab.trans hb⟩
  have hbI : b ∈ Ico (-1 : ℝ) 0 := ⟨ha.trans hab.le, hb⟩
  have hγlt : ∀ {s s'}, s ∈ Ico (-1 : ℝ) 0 → s' ∈ Ico (-1 : ℝ) 0 → s < s' → C.lt ⊤ (γ s) (γ s') := fun hs hs' h ↦ hγ.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hs hs' h
  rintro c hc ⟨s₁, hs₁, h0⟩ h1
  have hs₁I : s₁ ∈ Ico (-1 : ℝ) 0 := ⟨hbI.1.trans hs₁.1.le, hs₁.2⟩
  obtain ⟨-, h2⟩ := (Metric.isPiecewiseTimelikeCurve_iff (intTime d m) hn).1 hc
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : C.lt ⊤ (c 1) (γ a) := h1
  -- the curve is past-directed
  have hpast : (intTime d m).reverse.IsPiecewiseTimelike n (Icc 0 1) c := h2.resolve_left fun h3 ↦ by
    have h4 : C.lt ⊤ (c 0) (c 1) := h3.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) i0 i1 zero_lt_one
    rw [← h0] at h4
    exact hirr _ (C.lt_trans (C.lt_trans h4 h1) (hγlt haI hs₁I (hab.trans hs₁.1)))
  have hlt : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u < v → C.lt ⊤ (c v) (c u) := fun u hu v hv huv ↦
    (TimeOrientation.reverse_lt_iff).1 (hpast.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hu hv huv)
  have hcont : ContinuousOn c (Icc 0 1) := hpast.continuousOn hn
  let X := Icc (0 : ℝ) 1
  let e : X → Interior d m := fun u ↦ c u
  have he : Continuous e := continuousOn_iff_continuous_restrict.1 hcont
  -- the times where the curve is in `I⁺(γ(b))`, and those where it is in `J⁺(γ(b))`
  let P : Set X := {u | C.lt ⊤ (γ b) (e u)}
  let J : Set X := {u | C.le ⊤ (γ b) (e u)}
  have hP : IsOpen P := (C.isOpen_lt_right ⊤ (γ b)).preimage he
  have hJ : IsClosed J := (TimeOrientation.isClosed_le_of_globallyHyperbolic hG).1.preimage (continuous_const.prodMk he)
  have hP0 : (⟨0, i0⟩ : X) ∈ P := by
    change C.lt ⊤ (γ b) (c 0); rw [← h0]; exact hγlt hbI hs₁I hs₁.1
  have hJ1 : (⟨1, i1⟩ : X) ∉ J := fun h ↦ hirr _ (C.lt_trans (hpush.lt_of_le_of_lt h h1) (hγlt haI hbI hab))
  haveI : PreconnectedSpace X := Subtype.preconnectedSpace isPreconnected_Icc
  -- some time is in `J` and not in `P`
  obtain ⟨u, huJ, huP⟩ : ∃ u, u ∈ J ∧ u ∉ P := by
    by_contra h
    push Not at h
    have h3 : P = J := Subset.antisymm (fun u hu ↦ C.le_of_lt hu) h
    have h4 : P = univ := IsClopen.eq_univ ⟨h3 ▸ hJ, hP⟩ ⟨_, hP0⟩
    exact hJ1 (h3 ▸ h4 ▸ mem_univ _)
  refine ⟨u, u.2, ⟨s₁, hs₁I, ?_⟩, hpush.lt_of_lt_of_le (hγlt haI hbI hab) huJ, huP⟩
  have hu0 : 0 < u.1 := lt_of_le_of_ne u.2.1 fun h ↦ huP (by rwa [show u = ⟨0, i0⟩ from Subtype.ext h.symm])
  rw [h0]
  exact hlt 0 i0 u u.2 hu0

/-- **Step 1.3.2** (`:1678–1749`): `r` is bounded below by a positive number on `K`, and `K` is in a compact box of `M_int`. -/
theorem sepSet_subset_box (hn : n ≠ 0) (hγ : (intTime d m).IsPiecewiseTimelike n (Ico (-1) 0) γ) (hb : b ∈ Ico (-1 : ℝ) 0) :
    ∃ r₁ > 0, sepSet γ a b ⊆ {x | |x.1.1.1 - (γ a).1.1.1| ≤ -rStarInt d m (γ a).1.1.2 ∧ r₁ ≤ x.1.1.2 ∧ x.1.1.2 ≤ (γ a).1.1.2} := by
  set C := (intTime d m).causality with hC
  have hγlt : ∀ {s s'}, s ∈ Ico (-1 : ℝ) 0 → s' ∈ Ico (-1 : ℝ) 0 → s < s' → C.lt ⊤ (γ s) (γ s') := fun hs hs' h ↦ hγ.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hs hs' h
  have hγle : ∀ {s s'}, s ∈ Ico (-1 : ℝ) 0 → s' ∈ Ico (-1 : ℝ) 0 → s ≤ s' → C.le ⊤ (γ s) (γ s') := fun hs hs' h ↦ by
    rcases h.eq_or_lt with rfl | h
    exacts [C.le_refl trivial, C.le_of_lt (hγlt hs hs' h)]
  have hs₀ : b / 2 ∈ Ico (-1 : ℝ) 0 := ⟨by linarith [hb.1, hb.2], by linarith [hb.2]⟩
  obtain ⟨r₁, hr₁, h1⟩ := int_exists_radius (hγlt hb hs₀ (by linarith [hb.2]))
  refine ⟨r₁, hr₁.1, ?_⟩
  rintro p ⟨⟨s, hs, hps⟩, hap, hbp⟩
  have h2 := int_lt_of_lt hap
  have h3 := int_abs_lt_of_lt hap
  refine ⟨by linarith [rStarInt_neg p.1.2.1 p.1.2.2], ?_, h2.1.le⟩
  by_contra hlt
  push Not at hlt
  -- the time `s'` at which `γ` has the radius of `p`
  have hcont : ContinuousOn (fun s ↦ (γ s).1.1.2) (Ico (-1) 0) :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).comp_continuousOn (hγ.continuousOn hn)
  have hrs : (γ s).1.1.2 < p.1.1.2 := (int_lt_of_lt hps).1
  have hs₀s : b / 2 < s := by
    by_contra h
    rcases (hγle hs hs₀ (not_lt.1 h) |> int_le_of_le).1 with h4 | h4
    · rw [h4] at hrs; linarith [hr₁.2]
    · linarith [hr₁.2]
  obtain ⟨s', hs', hs'r⟩ : p.1.1.2 ∈ (fun s ↦ (γ s).1.1.2) '' Icc (b / 2) s :=
    intermediate_value_Icc' hs₀s.le (hcont.mono fun x hx ↦ ⟨hs₀.1.trans hx.1, hx.2.trans_lt hs.2⟩) ⟨hrs.le, (hlt.trans hr₁.2).le⟩
  have hs'I : s' ∈ Ico (-1 : ℝ) 0 := ⟨hs₀.1.trans hs'.1, hs'.2.trans_lt hs.2⟩
  exact hbp (h1 (γ s') (γ s) p (hγle hs₀ hs'I hs'.1) (hγle hs'I hs hs'.2) (C.le_of_lt hps) hs'r.symm hlt.le)

/-- **The closure of `K` is compact in `M_int`** (`:1678`, `:1748`). -/
theorem isCompact_closure_sepSet (hn : n ≠ 0) (hγ : (intTime d m).IsPiecewiseTimelike n (Ico (-1) 0) γ) (hb : b ∈ Ico (-1 : ℝ) 0) :
    IsCompact (closure (sepSet γ a b)) := by
  obtain ⟨r₁, h1, h2⟩ := sepSet_subset_box (a := a) hn hγ hb
  have h3 := isCompact_intBox (d := d) (m := m) (γ a).1.1.1 (-rStarInt d m (γ a).1.1.2) h1 (γ a).1.2.2
  exact h3.of_isClosed_subset isClosed_closure (closure_minimal h2 h3.isClosed)

/-- **An instance**: the radial line `γ(s) = (0, -s r₊/2, θ)` is a future timelike curve over `[-1, 0[` with `r → 0`; for `-1 ≤ a < b < 0` its set `K` contains `γ(b)`, and its closure is
compact. -/
theorem sepSet_instance (θ : Sph d) : ∃ γ : ℝ → Interior d m, (intTime d m).IsPiecewiseTimelike ∞ (Ico (-1) 0) γ ∧ Tendsto (fun s ↦ (γ s).1.1.2) (𝓝[<] 0) (𝓝 0) ∧
    ∀ a b : ℝ, -1 ≤ a → a < b → b < 0 → γ b ∈ sepSet γ a b ∧ IsCompact (closure (sepSet γ a b)) := by
  have h0 := rPlus_pos (d := d) (m := m)
  have hin : (∞ : ℕ∞ω) ≠ 0 := by simp
  let γ : ℝ → Interior d m := fun s ↦ if h : 0 < -s * (rPlus d m / 2) ∧ -s * (rPlus d m / 2) < rPlus d m then (⟨(0, -s * (rPlus d m / 2)), h⟩, θ)
    else (⟨(0, rPlus d m / 2), half_pos h0, half_lt_self h0⟩, θ)
  have hγ : ∀ s ∈ Ico (-1 : ℝ) 0, (γ s).1.1 = (0, -s * (rPlus d m / 2)) ∧ (γ s).2 = θ := fun s hs ↦ by
    have h1 : 0 < -s * (rPlus d m / 2) ∧ -s * (rPlus d m / 2) < rPlus d m := ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
    simp only [γ, dif_pos h1, and_self]
  have hr : ∀ s, HasDerivAt (fun s : ℝ ↦ -s * (rPlus d m / 2)) (-(rPlus d m / 2)) s := fun s ↦ by simpa using ((hasDerivAt_id s).neg).mul_const (rPlus d m / 2)
  have hseg : ∀ x ∈ Ico (-1 : ℝ) 0, ∀ y ∈ Ico (-1 : ℝ) 0, x < y → (intTime d m).IsTimelikeSegment ∞ γ x y := fun x hx y hy hxy ↦ by
    have hsub : ∀ s ∈ Icc x y, s ∈ Ico (-1 : ℝ) 0 := fun s hs ↦ ⟨hx.1.trans hs.1, hs.2.trans_lt hy.2⟩
    have e1 : EqOn (fun s ↦ (γ s).1.1.1) (fun _ ↦ 0) (Icc x y) := fun s hs ↦ congrArg Prod.fst (hγ s (hsub s hs)).1
    have e2 : EqOn (fun s ↦ (γ s).1.1.2) (fun s ↦ -s * (rPlus d m / 2)) (Icc x y) := fun s hs ↦ congrArg Prod.snd (hγ s (hsub s hs)).1
    have e3 : EqOn (fun s ↦ (γ s).2) (fun _ ↦ θ) (Icc x y) := fun s hs ↦ (hγ s (hsub s hs)).2
    refine (int_isTimelikeSegment_iff hin hxy).2 ⟨⟨contDiffOn_const.congr e1, (by fun_prop : ContDiffOn ℝ ∞ (fun s ↦ -s * (rPlus d m / 2)) (Icc x y)).congr e2,
      contMDiffOn_const.congr e3⟩, fun s hs ↦ ?_⟩
    have hu := uniqueDiffOn_Icc hxy s hs
    have d1 : derivWithin (fun s ↦ (γ s).1.1.1) (Icc x y) s = 0 := by rw [derivWithin_congr e1 (e1 hs)]; simp
    have d2 : derivWithin (fun s ↦ (γ s).1.1.2) (Icc x y) s = -(rPlus d m / 2) := by rw [derivWithin_congr e2 (e2 hs)]; exact (hr s).hasDerivWithinAt.derivWithin hu
    have d3 : (Metric.velocityOn (E := EuclideanSpace ℝ (Fin (d - 1))) (fun s ↦ (γ s).2) (Icc x y) s : EuclideanSpace ℝ (Fin (d - 1))) = 0 := by
      refine (Metric.velocityOn_congr (E := EuclideanSpace ℝ (Fin (d - 1))) e3 hs).trans ?_
      unfold Metric.velocityOn
      rw [mfderivWithin_const]; rfl
    have hD := neg_pos.2 (inv_lt_zero.2 (D_neg (γ s).1.2.1 (γ s).1.2.2))
    have d4 : sphForm d (γ s).2 0 0 = 0 := map_zero (sphForm d (γ s).2 0)
    rw [d1, d2, d3]
    refine ⟨by linarith, ?_⟩
    have h1 : -(D d m (γ s).1.1.2) * 0 ^ 2 + (γ s).1.1.2 ^ 2 * sphForm d (γ s).2 0 0 < -(D d m (γ s).1.1.2)⁻¹ * (-(rPlus d m / 2)) ^ 2 := by
      rw [d4, zero_pow two_ne_zero, mul_zero, mul_zero, add_zero]
      exact mul_pos hD (by rw [neg_sq]; exact pow_pos (half_pos h0) 2)
    exact h1
  have hc : (intTime d m).IsPiecewiseTimelike ∞ (Ico (-1) 0) γ := TimeOrientation.isPiecewiseTimelike_of_segments ordConnected_Ico hseg
  refine ⟨γ, hc, ?_, fun a b ha hab hb ↦ ⟨⟨⟨b / 2, ⟨by linarith, by linarith⟩, ?_⟩, ?_, ?_⟩, isCompact_closure_sepSet hin hc ⟨ha.trans hab.le, hb⟩⟩⟩
  · have h1 : Tendsto (fun s : ℝ ↦ -s * (rPlus d m / 2)) (𝓝[<] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ ↦ -s * (rPlus d m / 2)) (𝓝 0) (𝓝 (-0 * (rPlus d m / 2))) := Continuous.tendsto (by fun_prop) 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [Ico_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with s hs using (congrArg Prod.snd (hγ s hs).1).symm
  · exact hc.lt_of_lt hin (W := ⊤) (fun _ _ ↦ trivial) ⟨ha.trans hab.le, hb⟩ ⟨by linarith, by linarith⟩ (by linarith)
  · exact hc.lt_of_lt hin (W := ⊤) (fun _ _ ↦ trivial) ⟨ha, hab.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab
  · exact TimeOrientation.not_lt_self_of_isCausal intTime_globallyHyperbolic.1 _

end Schwarzschild
end Lorentz
