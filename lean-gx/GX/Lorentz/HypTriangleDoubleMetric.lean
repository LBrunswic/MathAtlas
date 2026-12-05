import GX.Lorentz.HypTriangleDouble

/-!
# BBS § 7.1, the distance of the double of a hyperbolic triangle: an explicit metric on `HypDouble t`, inducing its topology of record, complete, proper and geodesic

Target `T-bbs-hyp-double-dist` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N50 § 1; DEC-213, DEC-214). **No label is marked here.** This is research
toward `bbsrem:easy_construct_singular_hyperbolic` (`colI_v1.tex` l.2231–2233), the first of the two
steps to the cone metric of record of the double (the second, `IsConeMetric`, is
T-bbs-hyp-double-cone-metric).

> It is easy to construct singular hyperbolic spheres, \textit{i.e.} Big Bang or Big Crunch: take
> for example the double of a hyperbolic triangle. (`colI_v1.tex` l.2232–2233)

## Main declarations

* **(1) The hyperbolic distance of `ℍ²₊`**, `GX.HypTriangle.hDist z w = arcosh (−⟨z, w⟩)`: on the
  upper sheet it is the distance of `HypPlaneCone (2π)` read through `hypPlaneInv`
  (`GX.HypTriangle.hDist_eq_dist`; it is `GX.hypSnDist` through `snEmb`,
  `GX.HypTriangle.hypSnDist_hypSnPt`), hence symmetric, zero exactly on the diagonal, with the triangle
  inequality (`GX.HypTriangle.hDist_triangle`), continuous (`GX.HypTriangle.continuous_hDist_fold`);
  invariant under `SO₀(1,2)` and every reflection `t.σ k`.
* **The arc** `GX.HypTriangle.hArc z w s = (sinh((1−s)D) z + sinh(sD) w)/sinh D`: of constant speed
  `D = hDist z w` (`GX.HypTriangle.hDist_hArc`), and inside `T` when its ends are
  (`GX.HypTriangle.hArc_mem_T`, `T` being cut out by linear inequalities).
* **(2) The equator** `GX.HypTriangle.equator = {height = 0}`, compact and nonempty; the cross
  distance `GX.HypTriangle.crossDist y y' = inf_{e ∈ equator} d(f y, f e) + d(f e, f y')` (`f` the
  fold), attained (`GX.HypTriangle.exists_crossDist_eq`) and continuous.
* **(3) The distance of the double** `GX.HypTriangle.doubleDist`: `d(f y, f y')` when the heights
  have the same sign, `crossDist` otherwise; the two agree when a height vanishes
  (`GX.HypTriangle.crossDist_of_height_eq_zero_left`, `…_right`); continuous on the product
  (`GX.HypTriangle.continuous_doubleDist`); the metric axioms; `d ∘ f ≤ doubleDist`
  (`GX.HypTriangle.hDist_fold_le`, the fold is 1-Lipschitz).
* **(4) The metric space** `GX.HypTriangle.instMetricSpaceHypDouble`, built by
  `MetricSpace.replaceTopology` from `GX.HypTriangle.doubleMetric`: its topology **is** the topology
  of record of `HypDouble t` (`GX.HypTriangle.topology_eq_doubleMetric`, the identity is a continuous
  bijection from a compact space onto a Hausdorff one), definitionally
  (`GX.HypTriangle.topology_of_record`); hence `CompleteSpace` and `ProperSpace`.
* **(5) Geodesic.** `GX.HypTriangle.instGeodesicSpace : Causal.GeodesicSpace t.HypDouble`: on one
  closed sheet the arc lifted by the section `GX.HypTriangle.sheetLift` of the fold; across the
  sheets the concatenation through a minimising point of the equator (`GX.exists_geodesic_concat`,
  a general lemma of metric spaces).
* **The instance** `GX.exists_hypDouble_pi_div_four_dist`: for `α = (π/4, π/4, π/4)` the instances
  resolve and `0 < dist (t.vertex 0) (t.vertex 1)`.

## Hypothesis checklist

| the paper / the target | here |
|---|---|
| « the double of a hyperbolic triangle » (l.2233) | ✓ `GX.HypTriangle.HypDouble t` (T-bbs-hyp-triangle-double) |
| its distance (not printed) | ✓ definitional choice (DEC-213): the explicit folded distance of N50 § 1 |
| the topology of record | ✓ kept definitionally (`MetricSpace.replaceTopology`) |
| « complete » in § 7 (`[CompleteSpace S] [Causal.GeodesicSpace S]`, `[ProperSpace S]`) | ✓ all three |

## SCOPE (disclosed)

* **(a) Not the cone metric.** That the distance is, near each point, the model distance read in
  one chart (`IsConeMetric` of `t.coneStructure`) is T-bbs-hyp-double-cone-metric; nothing here
  compares the distance with the charts.
* **(b) The printed text gives no distance**: the formula is the definitional choice of N50 § 1
  (DEC-213); that it is the length metric of the cone structure is the content of (a).
* **(c) Geodesics are not unique** and none is canonical: `instGeodesicSpace` is a `Prop`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's
pin, through the strict import `GX.Lorentz.HypTriangleDouble` (`Causal.GeodesicSpace`) (DEC-33).
-/

noncomputable section

open Set Filter Topology Function Real

namespace GX

/-! ## 0. Concatenating two geodesics through a point of the segment -/

section Concat

variable {X : Type*} [MetricSpace X]

/-- **Two geodesics through a point `m` with `d(x, m) + d(m, y) = d(x, y)` concatenate** into a
geodesic from `x` to `y` (constant speed, in the sense of `Causal.GeodesicSpace`). -/
theorem exists_geodesic_concat {x m y : X} (hm : dist x m + dist m y = dist x y)
    (h₁ : ∃ g : ℝ → X, g 0 = x ∧ g 1 = m ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, dist (g s) (g s') = |s - s'| * dist x m)
    (h₂ : ∃ g : ℝ → X, g 0 = m ∧ g 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, dist (g s) (g s') = |s - s'| * dist m y) :
    ∃ g : ℝ → X, g 0 = x ∧ g 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, dist (g s) (g s') = |s - s'| * dist x y := by
  obtain ⟨g₁, h10, h11, hg₁⟩ := h₁
  obtain ⟨g₂, h20, h21, hg₂⟩ := h₂
  rcases (dist_nonneg : 0 ≤ dist x m).eq_or_lt with ha | ha
  · have hxm : x = m := dist_eq_zero.1 ha.symm
    subst hxm
    exact ⟨g₂, h20, h21, hg₂⟩
  rcases (dist_nonneg : 0 ≤ dist m y).eq_or_lt with hb | hb
  · have hmy : m = y := dist_eq_zero.1 hb.symm
    subst hmy
    exact ⟨g₁, h10, h11, hg₁⟩
  have hD : 0 < dist x y := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = dist x m / dist x y := ⟨_, rfl⟩
  have hLa : dist x m = L * dist x y := by rw [hL]; field_simp
  have hLb : dist m y = (1 - L) * dist x y := by rw [sub_mul, ← hLa]; linarith
  have hL0 : 0 < L := by rw [hL]; positivity
  have hL1 : L < 1 := by
    rw [hL, div_lt_one hD]; linarith
  have h1L : 0 < 1 - L := by linarith
  set D := dist x y with hDdef
  let g : ℝ → X := fun s => if s ≤ L then g₁ (s / L) else g₂ ((s - L) / (1 - L))
  have gle : ∀ s, s ≤ L → g s = g₁ (s / L) := fun s hs => if_pos hs
  have ggt : ∀ s, L < s → g s = g₂ ((s - L) / (1 - L)) := fun s hs => if_neg (not_le.2 hs)
  have m1 : ∀ s ∈ Icc (0 : ℝ) 1, s ≤ L → s / L ∈ Icc (0 : ℝ) 1 := fun s hs hsL =>
    ⟨div_nonneg hs.1 hL0.le, (div_le_one hL0).2 hsL⟩
  have m2 : ∀ s ∈ Icc (0 : ℝ) 1, L < s → (s - L) / (1 - L) ∈ Icc (0 : ℝ) 1 := fun s hs hsL =>
    ⟨div_nonneg (by linarith) h1L.le, (div_le_one h1L).2 (by linarith [hs.2])⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the same piece
  have same1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, s ≤ L → s' ≤ L →
      dist (g s) (g s') = |s - s'| * D := fun s hs s' hs' h h' => by
    rw [gle s h, gle s' h', hg₁ _ (m1 s hs h) _ (m1 s' hs' h'), hLa,
      show s / L - s' / L = (s - s') / L by ring, abs_div, abs_of_pos hL0]
    field_simp
  have same2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, L < s → L < s' →
      dist (g s) (g s') = |s - s'| * D := fun s hs s' hs' h h' => by
    rw [ggt s h, ggt s' h', hg₂ _ (m2 s hs h) _ (m2 s' hs' h'), hLb,
      show (s - L) / (1 - L) - (s' - L) / (1 - L) = (s - s') / (1 - L) by ring, abs_div,
      abs_of_pos h1L]
    field_simp
  -- distances to the ends and to `m`
  have dx : ∀ s ∈ Icc (0 : ℝ) 1, s ≤ L → dist x (g s) = s * D := fun s hs h => by
    rw [gle s h, ← h10, hg₁ _ i0 _ (m1 s hs h), hLa, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg hs.1 hL0.le)]
    field_simp
  have dm1 : ∀ s ∈ Icc (0 : ℝ) 1, s ≤ L → dist (g s) m = (L - s) * D := fun s hs h => by
    rw [gle s h, ← h11, hg₁ _ (m1 s hs h) _ i1, hLa, abs_of_nonpos (by linarith [(m1 s hs h).2])]
    field_simp
    ring
  have dm2 : ∀ s ∈ Icc (0 : ℝ) 1, L < s → dist m (g s) = (s - L) * D := fun s hs h => by
    rw [ggt s h, ← h20, hg₂ _ i0 _ (m2 s hs h), hLb, zero_sub, abs_neg,
      abs_of_nonneg (m2 s hs h).1]
    field_simp
  have dy : ∀ s ∈ Icc (0 : ℝ) 1, L < s → dist (g s) y = (1 - s) * D := fun s hs h => by
    rw [ggt s h, ← h21, hg₂ _ (m2 s hs h) _ i1, hLb, abs_of_nonpos (by linarith [(m2 s hs h).2])]
    field_simp
    ring
  -- across `m`
  have mixed : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, s ≤ L → L < s' →
      dist (g s) (g s') = |s - s'| * D := fun s hs s' hs' h h' => by
    rw [abs_of_neg (by linarith), neg_sub]
    refine le_antisymm ?_ ?_
    · have := dist_triangle (g s) m (g s')
      rw [dm1 s hs h, dm2 s' hs' h'] at this
      linarith
    · have t1 := dist_triangle x (g s) y
      have t2 := dist_triangle (g s) (g s') y
      rw [dx s hs h] at t1
      rw [dy s' hs' h'] at t2
      nlinarith
  refine ⟨g, ?_, ?_, fun s hs s' hs' => ?_⟩
  · rw [gle 0 hL0.le, zero_div, h10]
  · rw [ggt 1 hL1, div_self h1L.ne', h21]
  · rcases le_or_gt s L with h | h <;> rcases le_or_gt s' L with h' | h'
    · exact same1 s hs s' hs' h h'
    · exact mixed s hs s' hs' h h'
    · rw [dist_comm, abs_sub_comm]; exact mixed s' hs' s hs h' h
    · exact same2 s hs s' hs' h h'

end Concat

namespace HypTriangle

open Causal.Flat

/-! ## 1. The hyperbolic distance of `ℍ²₊` -/

section HDist

/-- **The hyperbolic distance** of the upper sheet `ℍ²₊ ⊂ ℝ^{1,2}`: `cosh d(z, w) = −⟨z, w⟩`. -/
def hDist (z w : Causal.Minkowski 2) : ℝ := arcosh (-minkB z w)

theorem kPolar_snEmb (z w : Causal.Minkowski 2) :
    kPolar (-1) (snEmb z) (snEmb w) = -minkB z w := by
  simp only [kPolar, snEmb, Causal.Flat.minkB]
  simp
  ring

/-- `hDist` is the distance `GX.hypSnDist` of `S_n`, read through `snEmb` (no sheet hypothesis). -/
theorem hypSnDist_hypSnPt {z w : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1)
    (hw : Causal.Flat.minkQ w = -1) : hypSnDist (hypSnPt z hz) (hypSnPt w hw) = hDist z w := by
  rw [hypSnDist, hDist]
  exact congrArg arcosh (kPolar_snEmb z w)

/-- On `ℍ²₊`, `hDist` is the distance of `HypPlaneCone (2π)` through `hypPlaneInv`. -/
theorem hDist_eq_dist {z w : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1) (hz1 : 0 < z.1)
    (hw : Causal.Flat.minkQ w = -1) (hw1 : 0 < w.1) :
    hDist z w = dist (hypPlaneInv (hypSnPt z hz)) (hypPlaneInv (hypSnPt w hw)) := by
  rw [dist_hypPlaneInv (hypSnPt_mem_hypUpper hz hz1) (hypSnPt_mem_hypUpper hw hw1), hDist]
  congr 1
  exact (kPolar_snEmb z w).symm

theorem one_le_neg_minkB {z w : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1)
    (hz1 : 0 < z.1) (hw : Causal.Flat.minkQ w = -1) (hw1 : 0 < w.1) : 1 ≤ -minkB z w := by
  have e := kPolar_hypPlaneEmb (hypPlaneInv (hypSnPt z hz)) (hypPlaneInv (hypSnPt w hw))
  rw [hypPlaneEmb_hypPlaneInv (hypSnPt_mem_hypUpper hz hz1),
    hypPlaneEmb_hypPlaneInv (hypSnPt_mem_hypUpper hw hw1)] at e
  have e' : kPolar (-1) (snEmb z) (snEmb w) = cosh _ := e
  rw [kPolar_snEmb] at e'
  rw [e']; exact one_le_cosh _

theorem cosh_hDist {z w : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1) (hz1 : 0 < z.1)
    (hw : Causal.Flat.minkQ w = -1) (hw1 : 0 < w.1) : cosh (hDist z w) = -minkB z w :=
  cosh_arcosh (one_le_neg_minkB hz hz1 hw hw1)

theorem hDist_nonneg {z w : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1) (hz1 : 0 < z.1)
    (hw : Causal.Flat.minkQ w = -1) (hw1 : 0 < w.1) : 0 ≤ hDist z w :=
  arcosh_nonneg (one_le_neg_minkB hz hz1 hw hw1)

theorem hDist_comm (z w : Causal.Minkowski 2) : hDist z w = hDist w z := by
  rw [hDist, hDist, minkB_comm]

theorem hDist_self {z : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1) : hDist z z = 0 := by
  rw [hDist, ← minkQ_eq_minkB, hz, neg_neg, arcosh_zero]

theorem eq_of_hDist_eq_zero {z w : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1)
    (hz1 : 0 < z.1) (hw : Causal.Flat.minkQ w = -1) (hw1 : 0 < w.1) (h : hDist z w = 0) :
    z = w := by
  rw [hDist_eq_dist hz hz1 hw hw1, dist_eq_zero] at h
  have h' := congrArg hypPlaneEmb h
  rw [hypPlaneEmb_hypPlaneInv (hypSnPt_mem_hypUpper hz hz1),
    hypPlaneEmb_hypPlaneInv (hypSnPt_mem_hypUpper hw hw1)] at h'
  have h'' : snEmb z = snEmb w := congrArg Subtype.val h'
  exact Prod.ext (congrArg (fun p : KAmb 2 => p.1) h'') (congrArg (fun p : KAmb 2 => p.2.2) h'')

theorem hDist_triangle {z w u : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1)
    (hz1 : 0 < z.1) (hw : Causal.Flat.minkQ w = -1) (hw1 : 0 < w.1)
    (hu : Causal.Flat.minkQ u = -1) (hu1 : 0 < u.1) : hDist z u ≤ hDist z w + hDist w u := by
  rw [hDist_eq_dist hz hz1 hu hu1, hDist_eq_dist hz hz1 hw hw1, hDist_eq_dist hw hw1 hu hu1]
  exact dist_triangle _ _ _

/-- `hDist` is invariant under `SO₀(1,2)`. -/
theorem hDist_lorentz {A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2} (hA : A ∈ lorentz 2)
    (z w : Causal.Minkowski 2) : hDist (A z) (A w) = hDist z w := by
  rw [hDist, hDist, lorentz.minkB_apply hA]

/-- `hDist` is invariant under every reflection `σ_k` of a triangle. -/
theorem hDist_σ (t : HypTriangle) (k : Fin 3) (z w : Causal.Minkowski 2) :
    hDist (t.σ k z) (t.σ k w) = hDist z w := by
  rw [hDist, hDist, σ, minkB_minkRefl]

theorem continuousOn_hDist :
    ContinuousOn (fun p : Causal.Minkowski 2 × Causal.Minkowski 2 => hDist p.1 p.2)
      {p | Causal.Flat.minkQ p.1 = -1 ∧ 0 < p.1.1 ∧ Causal.Flat.minkQ p.2 = -1 ∧ 0 < p.2.1} := by
  refine continuousOn_arcosh.comp ?_ ?_
  · have : Continuous fun p : Causal.Minkowski 2 × Causal.Minkowski 2 => -minkB p.1 p.2 := by
      unfold Causal.Flat.minkB; fun_prop
    exact this.continuousOn
  · rintro p ⟨h1, h2, h3, h4⟩
    exact one_le_neg_minkB h1 h2 h3 h4

end HDist

/-! ## 2. The arc of `ℍ²₊` and the convexity of `T` -/

section Arc

/-- **The hyperbolic arc** from `z` to `w`: `(sinh((1−s)D) z + sinh(sD) w)/sinh D`, `D = d(z, w)`
(constant at `z` if `D = 0`). -/
def hArc (z w : Causal.Minkowski 2) (s : ℝ) : Causal.Minkowski 2 :=
  if hDist z w = 0 then z else
    (sinh (hDist z w - s * hDist z w) / sinh (hDist z w)) • z +
      (sinh (s * hDist z w) / sinh (hDist z w)) • w

/-- The coefficients of the arc are nonnegative, and not both zero, on `[0, 1]`. -/
theorem hArc_coeff {D s : ℝ} (hD : 0 < D) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ sinh (D - s * D) / sinh D ∧ 0 ≤ sinh (s * D) / sinh D ∧
      0 < sinh (D - s * D) / sinh D + sinh (s * D) / sinh D := by
  have hS : 0 < sinh D := sinh_pos_iff.2 hD
  have h1 : 0 ≤ s * D := mul_nonneg hs.1 hD.le
  have h2 : s * D ≤ D := by nlinarith [hs.2]
  refine ⟨div_nonneg (sinh_nonneg_iff.2 (by linarith)) hS.le,
    div_nonneg (sinh_nonneg_iff.2 h1) hS.le, ?_⟩
  rw [← add_div]
  refine div_pos ?_ hS
  rcases le_or_gt s (1 / 2) with h3 | h3
  · have : 0 < sinh (D - s * D) := sinh_pos_iff.2 (by nlinarith)
    linarith [sinh_nonneg_iff.2 h1]
  · have : 0 < sinh (s * D) := sinh_pos_iff.2 (by nlinarith)
    linarith [sinh_nonneg_iff.2 (by linarith : 0 ≤ D - s * D)]

theorem hArc_of_ne {z w : Causal.Minkowski 2} (h : hDist z w ≠ 0) (s : ℝ) :
    hArc z w s = (sinh (hDist z w - s * hDist z w) / sinh (hDist z w)) • z +
      (sinh (s * hDist z w) / sinh (hDist z w)) • w := if_neg h

theorem hArc_of_eq {z w : Causal.Minkowski 2} (h : hDist z w = 0) (s : ℝ) : hArc z w s = z :=
  if_pos h

theorem hArc_zero {z w : Causal.Minkowski 2} : hArc z w 0 = z := by
  unfold hArc
  split_ifs with h
  · rfl
  · have hS : sinh (hDist z w) ≠ 0 := fun h' => h (Real.sinh_eq_zero.1 h')
    simp [div_self hS]

theorem hArc_one {z w : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1) (hz1 : 0 < z.1)
    (hw : Causal.Flat.minkQ w = -1) (hw1 : 0 < w.1) : hArc z w 1 = w := by
  unfold hArc
  split_ifs with h
  · exact eq_of_hDist_eq_zero hz hz1 hw hw1 h
  · have hS : sinh (hDist z w) ≠ 0 := fun h' => h (Real.sinh_eq_zero.1 h')
    simp [div_self hS]

/-- `⟨γ s, γ s'⟩ = −cosh((s − s') D)` along the arc. -/
theorem minkB_hArc {z w : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1) (hz1 : 0 < z.1)
    (hw : Causal.Flat.minkQ w = -1) (hw1 : 0 < w.1) (s s' : ℝ) :
    minkB (hArc z w s) (hArc z w s') = -cosh ((s - s') * hDist z w) := by
  by_cases h : hDist z w = 0
  · have hzw := eq_of_hDist_eq_zero hz hz1 hw hw1 h
    rw [hArc_of_eq h, hArc_of_eq h, h, mul_zero, cosh_zero, ← minkQ_eq_minkB, hz]
  · have hS : sinh (hDist z w) ≠ 0 := fun h' => h (Real.sinh_eq_zero.1 h')
    have hc := cosh_hDist hz hz1 hw hw1
    have e := sinh_slerp_identity hS (s * hDist z w) (s' * hDist z w)
    rw [hArc_of_ne h, hArc_of_ne h]
    simp only [Causal.Flat.minkB_add_left, Causal.Flat.minkB_add_right,
      Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, ← minkQ_eq_minkB, hz, hw]
    have hc' : minkB z w = -cosh (hDist z w) := by linarith
    rw [minkB_comm w z, hc',
      show (s - s') * hDist z w = s * hDist z w - s' * hDist z w by ring, ← e]
    ring

/-- The arc stays in every set cut out by `⟨n, ·⟩ ≥ 0` that contains its ends. -/
theorem minkB_hArc_nonneg {z w n : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1)
    (hz1 : 0 < z.1) (hw : Causal.Flat.minkQ w = -1) (hw1 : 0 < w.1) (hzn : 0 ≤ minkB n z)
    (hwn : 0 ≤ minkB n w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ minkB n (hArc z w s) := by
  by_cases h : hDist z w = 0
  · rw [hArc_of_eq h]; exact hzn
  · have hD : 0 < hDist z w := lt_of_le_of_ne (hDist_nonneg hz hz1 hw hw1) (Ne.symm h)
    obtain ⟨h1, h2, -⟩ := hArc_coeff hD hs
    rw [hArc_of_ne h, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right,
      Causal.Flat.minkB_smul_right]
    positivity

theorem hArc_fst_pos {z w : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1) (hz1 : 0 < z.1)
    (hw : Causal.Flat.minkQ w = -1) (hw1 : 0 < w.1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 < (hArc z w s).1 := by
  by_cases h : hDist z w = 0
  · rw [hArc_of_eq h]; exact hz1
  · have hD : 0 < hDist z w := lt_of_le_of_ne (hDist_nonneg hz hz1 hw hw1) (Ne.symm h)
    obtain ⟨h1, h2, h3⟩ := hArc_coeff hD hs
    rw [hArc_of_ne h]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    set a := sinh (hDist z w - s * hDist z w) / sinh (hDist z w)
    set b := sinh (s * hDist z w) / sinh (hDist z w)
    rcases h1.eq_or_lt with h4 | h4
    · rw [← h4] at h3 ⊢
      have : 0 < b * w.1 := mul_pos (by linarith) hw1
      linarith
    · have := mul_pos h4 hz1
      have := mul_nonneg h2 hw1.le
      linarith

theorem minkQ_hArc {z w : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1) (hz1 : 0 < z.1)
    (hw : Causal.Flat.minkQ w = -1) (hw1 : 0 < w.1) (s : ℝ) :
    Causal.Flat.minkQ (hArc z w s) = -1 := by
  rw [minkQ_eq_minkB, minkB_hArc hz hz1 hw hw1, sub_self, zero_mul, cosh_zero]

/-- **The arc has constant speed** `D = d(z, w)`. -/
theorem hDist_hArc {z w : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1) (hz1 : 0 < z.1)
    (hw : Causal.Flat.minkQ w = -1) (hw1 : 0 < w.1) (s s' : ℝ) :
    hDist (hArc z w s) (hArc z w s') = |s - s'| * hDist z w := by
  rw [hDist, minkB_hArc hz hz1 hw hw1, neg_neg, ← cosh_abs, abs_mul,
    abs_of_nonneg (hDist_nonneg hz hz1 hw hw1),
    arcosh_cosh (mul_nonneg (abs_nonneg _) (hDist_nonneg hz hz1 hw hw1))]

variable (t : HypTriangle)

/-- **`T` is convex**: the arc between two points of `T` stays in `T`. -/
theorem hArc_mem_T {z w : Causal.Minkowski 2} (hz : z ∈ t.T) (hw : w ∈ t.T) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : hArc z w s ∈ t.T :=
  ⟨minkQ_hArc hz.1 hz.2.1 hw.1 hw.2.1 s, hArc_fst_pos hz.1 hz.2.1 hw.1 hw.2.1 hs,
    fun k => minkB_hArc_nonneg hz.1 hz.2.1 hw.1 hw.2.1 (hz.2.2 k) (hw.2.2 k) hs⟩

end Arc

/-! ## 3. The equator, the cross distance and the distance of the double -/

section Dist

variable (t : HypTriangle)

theorem fold_minkQ (y : t.HypDouble) : Causal.Flat.minkQ (t.fold y) = -1 := (t.fold_mem_T y).1

theorem fold_fst_pos (y : t.HypDouble) : 0 < (t.fold y).1 := (t.fold_mem_T y).2.1

theorem hDist_fold_nonneg (y y' : t.HypDouble) : 0 ≤ hDist (t.fold y) (t.fold y') :=
  hDist_nonneg (t.fold_minkQ y) (t.fold_fst_pos y) (t.fold_minkQ y') (t.fold_fst_pos y')

theorem hDist_fold_triangle (x y z : t.HypDouble) :
    hDist (t.fold x) (t.fold z) ≤ hDist (t.fold x) (t.fold y) + hDist (t.fold y) (t.fold z) :=
  hDist_triangle (t.fold_minkQ x) (t.fold_fst_pos x) (t.fold_minkQ y) (t.fold_fst_pos y)
    (t.fold_minkQ z) (t.fold_fst_pos z)

theorem continuous_hDist_fold :
    Continuous fun p : t.HypDouble × t.HypDouble => hDist (t.fold p.1) (t.fold p.2) := by
  refine continuousOn_hDist.comp_continuous
    ((t.continuous_fold.comp continuous_fst).prodMk (t.continuous_fold.comp continuous_snd))
    fun p => ⟨t.fold_minkQ _, t.fold_fst_pos _, t.fold_minkQ _, t.fold_fst_pos _⟩

theorem continuous_hDist_fold_comp {Y : Type*} [TopologicalSpace Y] {f g : Y → t.HypDouble}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => hDist (t.fold (f a)) (t.fold (g a)) := by
  have h := t.continuous_hDist_fold.comp (hf.prodMk hg)
  exact h

/-- On one closed sheet the fold is injective. -/
theorem eq_of_fold_eq {y y' : t.HypDouble} (hh : 0 ≤ t.height y * t.height y')
    (hf : t.fold y = t.fold y') : y = y' := by
  have hd : t.disc y = t.disc y' := by rw [← t.wK_fold y, ← t.wK_fold y', hf]
  have h1 := t.height_sq_add y
  have h2 := t.height_sq_add y'
  rw [hd] at h1
  have hsq : t.height y ^ 2 = t.height y' ^ 2 := by linarith
  refine t.ext_height_disc ?_ hd
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
  · exact e
  · rw [e] at hh ⊢
    have : t.height y' ^ 2 = 0 := by nlinarith [sq_nonneg (t.height y')]
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    rw [this, neg_zero]

/-- **The equator** `{height = 0}` of the double: the fold carries it onto `∂T`. -/
def equator : Set t.HypDouble := {y | t.height y = 0}

theorem isCompact_equator : IsCompact t.equator :=
  (isClosed_eq t.continuous_height continuous_const).isCompact

theorem height_vertex (i : Fin 3) : t.height (t.vertex i) = 0 := by
  show t.height (t.chartMap i 0) = 0
  rw [t.height_chartMap i (t.Vv_subset_Kv i (t.zero_mem_Vv i)),
    t.sqrt_eq_zero_of_im_eq_zero i (by simp), mul_zero]

theorem vertex_mem_equator (i : Fin 3) : t.vertex i ∈ t.equator := t.height_vertex i

theorem equator_nonempty : t.equator.Nonempty := ⟨t.vertex 0, t.vertex_mem_equator 0⟩

/-- **The cross distance**: the shortest broken path through a point of `∂T`. -/
def crossDist (y y' : t.HypDouble) : ℝ :=
  sInf ((fun e => hDist (t.fold y) (t.fold e) + hDist (t.fold e) (t.fold y')) '' t.equator)

theorem crossDist_le (y y' : t.HypDouble) {e : t.HypDouble} (he : e ∈ t.equator) :
    t.crossDist y y' ≤ hDist (t.fold y) (t.fold e) + hDist (t.fold e) (t.fold y') := by
  refine csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ he)
  rintro _ ⟨e', -, rfl⟩
  exact add_nonneg (t.hDist_fold_nonneg _ _) (t.hDist_fold_nonneg _ _)

/-- **The minimum is attained.** -/
theorem exists_crossDist_eq (y y' : t.HypDouble) : ∃ e ∈ t.equator,
    t.crossDist y y' = hDist (t.fold y) (t.fold e) + hDist (t.fold e) (t.fold y') := by
  have hc : Continuous fun e : t.HypDouble =>
      hDist (t.fold y) (t.fold e) + hDist (t.fold e) (t.fold y') :=
    (t.continuous_hDist_fold_comp continuous_const continuous_id).add
      (t.continuous_hDist_fold_comp continuous_id continuous_const)
  obtain ⟨e, he, hmin⟩ := t.isCompact_equator.exists_isMinOn t.equator_nonempty hc.continuousOn
  refine ⟨e, he, ?_⟩
  exact IsLeast.csInf_eq ⟨mem_image_of_mem _ he, forall_mem_image.2 fun e' he' => hmin he'⟩

theorem continuous_crossDist :
    Continuous fun p : t.HypDouble × t.HypDouble => t.crossDist p.1 p.2 := by
  have hf : Continuous fun q : (t.HypDouble × t.HypDouble) × t.HypDouble =>
      hDist (t.fold q.1.1) (t.fold q.2) + hDist (t.fold q.2) (t.fold q.1.2) :=
    (t.continuous_hDist_fold_comp (continuous_fst.comp continuous_fst) continuous_snd).add
      (t.continuous_hDist_fold_comp continuous_snd (continuous_snd.comp continuous_fst))
  exact t.isCompact_equator.continuous_sInf
    (f := fun (p : t.HypDouble × t.HypDouble) (e : t.HypDouble) =>
      hDist (t.fold p.1) (t.fold e) + hDist (t.fold e) (t.fold p.2)) hf

theorem hDist_fold_le_crossDist (y y' : t.HypDouble) :
    hDist (t.fold y) (t.fold y') ≤ t.crossDist y y' := by
  obtain ⟨e, -, he⟩ := t.exists_crossDist_eq y y'
  rw [he]; exact t.hDist_fold_triangle y e y'

theorem crossDist_of_height_eq_zero_left {y y' : t.HypDouble} (hy : t.height y = 0) :
    t.crossDist y y' = hDist (t.fold y) (t.fold y') := by
  refine le_antisymm ?_ (t.hDist_fold_le_crossDist y y')
  have := t.crossDist_le y y' (e := y) hy
  rwa [hDist_self (t.fold_minkQ y), zero_add] at this

theorem crossDist_of_height_eq_zero_right {y y' : t.HypDouble} (hy' : t.height y' = 0) :
    t.crossDist y y' = hDist (t.fold y) (t.fold y') := by
  refine le_antisymm ?_ (t.hDist_fold_le_crossDist y y')
  have := t.crossDist_le y y' (e := y') hy'
  rwa [hDist_self (t.fold_minkQ y'), add_zero] at this

theorem crossDist_comm (y y' : t.HypDouble) : t.crossDist y y' = t.crossDist y' y := by
  have e : (fun e => hDist (t.fold y) (t.fold e) + hDist (t.fold e) (t.fold y')) =
      fun e => hDist (t.fold y') (t.fold e) + hDist (t.fold e) (t.fold y) :=
    funext fun e => by rw [hDist_comm (t.fold y), hDist_comm (t.fold e) (t.fold y'), add_comm]
  unfold crossDist
  rw [e]

/-- **The distance of the double**: the hyperbolic distance of the folds on one closed sheet, the
cross distance between the open sheets. -/
def doubleDist (y y' : t.HypDouble) : ℝ :=
  if 0 ≤ t.height y * t.height y' then hDist (t.fold y) (t.fold y') else t.crossDist y y'

theorem doubleDist_of_nonneg {y y' : t.HypDouble} (h : 0 ≤ t.height y * t.height y') :
    t.doubleDist y y' = hDist (t.fold y) (t.fold y') := if_pos h

theorem doubleDist_of_neg {y y' : t.HypDouble} (h : t.height y * t.height y' < 0) :
    t.doubleDist y y' = t.crossDist y y' := if_neg (not_le.2 h)

/-- **The fold is 1-Lipschitz.** -/
theorem hDist_fold_le (y y' : t.HypDouble) :
    hDist (t.fold y) (t.fold y') ≤ t.doubleDist y y' := by
  unfold doubleDist
  split_ifs
  · exact le_rfl
  · exact t.hDist_fold_le_crossDist y y'

theorem continuous_doubleDist :
    Continuous fun p : t.HypDouble × t.HypDouble => t.doubleDist p.1 p.2 := by
  have hg : Continuous fun p : t.HypDouble × t.HypDouble => t.height p.1 * t.height p.2 :=
    (t.continuous_height.comp continuous_fst).mul (t.continuous_height.comp continuous_snd)
  refine continuous_if_le (f := fun _ => (0 : ℝ)) continuous_const hg
    t.continuous_hDist_fold.continuousOn t.continuous_crossDist.continuousOn ?_
  intro p hp
  rcases mul_eq_zero.1 hp.symm with h | h
  · exact (t.crossDist_of_height_eq_zero_left h).symm
  · exact (t.crossDist_of_height_eq_zero_right h).symm

theorem doubleDist_self (y : t.HypDouble) : t.doubleDist y y = 0 := by
  rw [t.doubleDist_of_nonneg (mul_self_nonneg _), hDist_self (t.fold_minkQ y)]

theorem doubleDist_comm (y y' : t.HypDouble) : t.doubleDist y y' = t.doubleDist y' y := by
  by_cases h : 0 ≤ t.height y * t.height y'
  · rw [t.doubleDist_of_nonneg h, t.doubleDist_of_nonneg (by rwa [mul_comm]), hDist_comm]
  · push Not at h
    rw [t.doubleDist_of_neg h, t.doubleDist_of_neg (by rwa [mul_comm]), crossDist_comm]

theorem eq_of_doubleDist_eq_zero {y y' : t.HypDouble} (h : t.doubleDist y y' = 0) : y = y' := by
  by_cases hh : 0 ≤ t.height y * t.height y'
  · rw [t.doubleDist_of_nonneg hh] at h
    exact t.eq_of_fold_eq hh (eq_of_hDist_eq_zero (t.fold_minkQ y) (t.fold_fst_pos y)
      (t.fold_minkQ y') (t.fold_fst_pos y') h)
  · push Not at hh
    rw [t.doubleDist_of_neg hh] at h
    obtain ⟨e, he, hce⟩ := t.exists_crossDist_eq y y'
    have h0 : hDist (t.fold y) (t.fold e) = 0 := by
      have := t.hDist_fold_nonneg y e
      have := t.hDist_fold_nonneg e y'
      linarith
    have hye : y = e := t.eq_of_fold_eq (by rw [show t.height e = 0 from he, mul_zero])
      (eq_of_hDist_eq_zero (t.fold_minkQ y) (t.fold_fst_pos y) (t.fold_minkQ e)
        (t.fold_fst_pos e) h0)
    have : t.height y = 0 := hye ▸ he
    rw [this, zero_mul] at hh
    exact absurd hh (lt_irrefl 0)

/-- **The triangle inequality**, by the signs of the three heights. -/
theorem doubleDist_triangle (x y z : t.HypDouble) :
    t.doubleDist x z ≤ t.doubleDist x y + t.doubleDist y z := by
  by_cases hxz : 0 ≤ t.height x * t.height z
  · rw [t.doubleDist_of_nonneg hxz]
    exact (t.hDist_fold_triangle x y z).trans (add_le_add (t.hDist_fold_le x y) (t.hDist_fold_le y z))
  push Not at hxz
  rw [t.doubleDist_of_neg hxz]
  by_cases hxy : 0 ≤ t.height x * t.height y <;> by_cases hyz : 0 ≤ t.height y * t.height z
  · -- `y` on the equator
    have hy : t.height y = 0 := by
      by_contra hy
      rcases lt_or_gt_of_ne hy with hy | hy
      · have h1 : t.height x ≤ 0 := by nlinarith
        have h2 : t.height z ≤ 0 := by nlinarith
        nlinarith
      · have h1 : 0 ≤ t.height x := by nlinarith
        have h2 : 0 ≤ t.height z := by nlinarith
        nlinarith
    rw [t.doubleDist_of_nonneg hxy, t.doubleDist_of_nonneg hyz]
    exact t.crossDist_le x z hy
  · push Not at hyz
    rw [t.doubleDist_of_nonneg hxy, t.doubleDist_of_neg hyz]
    obtain ⟨e, he, hce⟩ := t.exists_crossDist_eq y z
    rw [hce]
    have := t.crossDist_le x z he
    have := t.hDist_fold_triangle x y e
    linarith
  · push Not at hxy
    rw [t.doubleDist_of_neg hxy, t.doubleDist_of_nonneg hyz]
    obtain ⟨e, he, hce⟩ := t.exists_crossDist_eq x y
    rw [hce]
    have := t.crossDist_le x z he
    have := t.hDist_fold_triangle e y z
    linarith
  · push Not at hxy hyz
    exfalso
    have : 0 < t.height x * t.height y * (t.height y * t.height z) := mul_pos_of_neg_of_neg hxy hyz
    nlinarith [sq_nonneg (t.height y)]

end Dist

/-! ## 4. The metric space -/

section Metric

variable (t : HypTriangle)

/-- The distance of the double as a metric (its own topology, before `replaceTopology`). -/
@[reducible] def doubleMetric : MetricSpace t.HypDouble where
  dist := t.doubleDist
  dist_self := t.doubleDist_self
  dist_comm := t.doubleDist_comm
  dist_triangle := t.doubleDist_triangle
  eq_of_dist_eq_zero := t.eq_of_doubleDist_eq_zero

/-- **The metric topology is the topology of record**: the identity is a continuous bijection from
the compact double onto a Hausdorff space. -/
theorem topology_eq_doubleMetric :
    (inferInstance : TopologicalSpace t.HypDouble) =
      t.doubleMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  have h1 : (inferInstance : TopologicalSpace t.HypDouble) ≤
      t.doubleMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    refine TopologicalSpace.le_def.2 fun u hu => ?_
    have hu' := (@Metric.isOpen_iff _ t.doubleMetric.toPseudoMetricSpace u).1 hu
    refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
    obtain ⟨ε, hε, hball⟩ := hu' x hx
    have hc : Continuous fun y : t.HypDouble => t.doubleDist y x := by
      have h := t.continuous_doubleDist.comp (continuous_id.prodMk (continuous_const (y := x)))
      exact h
    refine ⟨{y | t.doubleDist y x < ε}, hball, isOpen_lt hc continuous_const, ?_⟩
    show t.doubleDist x x < ε
    rw [t.doubleDist_self]; exact hε
  refine le_antisymm h1 ?_
  have hc := continuous_id_of_le h1
  have hT2 : @T2Space t.HypDouble
      t.doubleMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    letI := t.doubleMetric; infer_instance
  have hcm := @Continuous.isClosedMap _ _ inferInstance
    t.doubleMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ hT2 id hc
  refine TopologicalSpace.le_def.2 fun u hu => ?_
  have h2 := hcm uᶜ (isClosed_compl_iff.2 hu)
  rw [image_id] at h2
  exact (@isClosed_compl_iff _
    t.doubleMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace u).1 h2

/-- **The metric of the double**, with the topology of record kept definitionally. -/
instance instMetricSpaceHypDouble : MetricSpace t.HypDouble :=
  t.doubleMetric.replaceTopology t.topology_eq_doubleMetric

theorem dist_eq_doubleDist (y y' : t.HypDouble) : dist y y' = t.doubleDist y y' := rfl

/-- The topology of the metric is, definitionally, the topology of record. -/
theorem topology_of_record :
    (PseudoMetricSpace.toUniformSpace : UniformSpace t.HypDouble).toTopologicalSpace =
      (inferInstance : TopologicalSpace t.HypDouble) := rfl

instance : CompleteSpace t.HypDouble := inferInstance

instance : ProperSpace t.HypDouble := inferInstance

end Metric

/-! ## 5. Geodesics -/

section Geodesic

variable (t : HypTriangle)

/-- **The section of the fold over `T` on one sheet**: `c = 1` the upper copy, `c = −1` the lower. -/
def sheetLift (c : ℝ) (z : Causal.Minkowski 2) : t.HypDouble :=
  if hh : ‖(WithLp.toLp 2 (c * √(1 - ‖t.wK z‖ ^ 2), t.wK z) : Euc3)‖ = 1 then
    t.ofSph2 ⟨WithLp.toLp 2 (c * √(1 - ‖t.wK z‖ ^ 2), t.wK z), mem_sphere_zero_iff_norm.2 hh⟩
  else t.ofSph2 northPole

theorem norm_sheetLift_vec {c : ℝ} (hc : c ^ 2 = 1) {z : Causal.Minkowski 2} (hz : z ∈ t.T) :
    ‖(WithLp.toLp 2 (c * √(1 - ‖t.wK z‖ ^ 2), t.wK z) : Euc3)‖ = 1 := by
  have hle := t.norm_wK_le hz
  have hsq : ‖(WithLp.toLp 2 (c * √(1 - ‖t.wK z‖ ^ 2), t.wK z) : Euc3)‖ ^ 2 = 1 := by
    rw [norm_polarSum_sq]
    simp only [WithLp.fst, WithLp.snd]
    rw [mul_pow, hc, one_mul, Real.sq_sqrt (by nlinarith [norm_nonneg (t.wK z)])]
    ring
  nlinarith [norm_nonneg (WithLp.toLp 2 (c * √(1 - ‖t.wK z‖ ^ 2), t.wK z) : Euc3)]

theorem height_sheetLift {c : ℝ} (hc : c ^ 2 = 1) {z : Causal.Minkowski 2} (hz : z ∈ t.T) :
    t.height (t.sheetLift c z) = c * √(1 - ‖t.wK z‖ ^ 2) := by
  rw [sheetLift, dif_pos (t.norm_sheetLift_vec hc hz)]; rfl

theorem disc_sheetLift {c : ℝ} (hc : c ^ 2 = 1) {z : Causal.Minkowski 2} (hz : z ∈ t.T) :
    t.disc (t.sheetLift c z) = t.wK z := by
  rw [sheetLift, dif_pos (t.norm_sheetLift_vec hc hz)]; rfl

/-- **`sheetLift` is a section of the fold over `T`.** -/
theorem fold_sheetLift {c : ℝ} (hc : c ^ 2 = 1) {z : Causal.Minkowski 2} (hz : z ∈ t.T) :
    t.fold (t.sheetLift c z) = z := by
  rw [fold, t.disc_sheetLift hc hz, wK, Homeomorph.symm_apply_apply, hypPt_kleinOf hz.1 hz.2.1]

theorem sqrt_one_sub_norm_wK_fold (y : t.HypDouble) :
    √(1 - ‖t.wK (t.fold y)‖ ^ 2) = |t.height y| := by
  rw [wK_fold, show 1 - ‖t.disc y‖ ^ 2 = t.height y ^ 2 by linarith [t.height_sq_add y],
    Real.sqrt_sq_eq_abs]

theorem sheetLift_fold_of_nonneg {y : t.HypDouble} (hy : 0 ≤ t.height y) :
    t.sheetLift 1 (t.fold y) = y := by
  refine t.ext_height_disc ?_ ?_
  · rw [t.height_sheetLift (by norm_num) (t.fold_mem_T y), sqrt_one_sub_norm_wK_fold,
      abs_of_nonneg hy, one_mul]
  · rw [t.disc_sheetLift (by norm_num) (t.fold_mem_T y), wK_fold]

theorem sheetLift_fold_of_nonpos {y : t.HypDouble} (hy : t.height y ≤ 0) :
    t.sheetLift (-1) (t.fold y) = y := by
  refine t.ext_height_disc ?_ ?_
  · rw [t.height_sheetLift (by norm_num) (t.fold_mem_T y), sqrt_one_sub_norm_wK_fold,
      abs_of_nonpos hy]
    ring
  · rw [t.disc_sheetLift (by norm_num) (t.fold_mem_T y), wK_fold]

/-- **A geodesic on one closed sheet**: the arc of `T`, lifted. -/
theorem exists_geodesic_sheet {y y' : t.HypDouble} (hh : 0 ≤ t.height y * t.height y') :
    ∃ g : ℝ → t.HypDouble, g 0 = y ∧ g 1 = y' ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, dist (g s) (g s') = |s - s'| * dist y y' := by
  obtain ⟨c, hc, hcy, hcy'⟩ : ∃ c : ℝ, c ^ 2 = 1 ∧ t.sheetLift c (t.fold y) = y ∧
      t.sheetLift c (t.fold y') = y' := by
    rcases mul_nonneg_iff.1 hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨1, by norm_num, t.sheetLift_fold_of_nonneg h1, t.sheetLift_fold_of_nonneg h2⟩
    · exact ⟨-1, by norm_num, t.sheetLift_fold_of_nonpos h1, t.sheetLift_fold_of_nonpos h2⟩
  have hz := t.fold_mem_T y
  have hw := t.fold_mem_T y'
  refine ⟨fun s => t.sheetLift c (hArc (t.fold y) (t.fold y') s), ?_, ?_, fun s hs s' hs' => ?_⟩
  · simp only [hArc_zero, hcy]
  · simp only [hArc_one hz.1 hz.2.1 hw.1 hw.2.1, hcy']
  · have hs1 := t.hArc_mem_T hz hw hs
    have hs2 := t.hArc_mem_T hz hw hs'
    rw [dist_eq_doubleDist, dist_eq_doubleDist, t.doubleDist_of_nonneg hh,
      t.doubleDist_of_nonneg, t.fold_sheetLift hc hs1, t.fold_sheetLift hc hs2,
      hDist_hArc hz.1 hz.2.1 hw.1 hw.2.1]
    rw [t.height_sheetLift hc hs1, t.height_sheetLift hc hs2]
    have : 0 ≤ √(1 - ‖t.wK (hArc (t.fold y) (t.fold y') s)‖ ^ 2) *
        √(1 - ‖t.wK (hArc (t.fold y) (t.fold y') s')‖ ^ 2) := by positivity
    nlinarith

/-- **`Causal.GeodesicSpace (HypDouble t)`.** -/
instance instGeodesicSpace : Causal.GeodesicSpace t.HypDouble := by
  refine ⟨fun y y' => ?_⟩
  by_cases hh : 0 ≤ t.height y * t.height y'
  · exact t.exists_geodesic_sheet hh
  push Not at hh
  obtain ⟨e, he, hce⟩ := t.exists_crossDist_eq y y'
  have he' : t.height e = 0 := he
  have h1 : 0 ≤ t.height y * t.height e := by rw [he', mul_zero]
  have h2 : 0 ≤ t.height e * t.height y' := by rw [he', zero_mul]
  refine exists_geodesic_concat ?_ (t.exists_geodesic_sheet h1) (t.exists_geodesic_sheet h2)
  rw [dist_eq_doubleDist, dist_eq_doubleDist, dist_eq_doubleDist, t.doubleDist_of_nonneg h1,
    t.doubleDist_of_nonneg h2, t.doubleDist_of_neg hh, hce]

end Geodesic

end HypTriangle

/-- **The instance** `α = (π/4, π/4, π/4)`: the double is a complete, proper, geodesic metric space
in its topology of record, and two of its vertices are at positive distance. -/
theorem exists_hypDouble_pi_div_four_dist : ∃ t : HypTriangle, t.α = (fun _ => π / 4) ∧
    CompleteSpace t.HypDouble ∧ ProperSpace t.HypDouble ∧ Causal.GeodesicSpace t.HypDouble ∧
      0 < dist (t.vertex 0) (t.vertex 1) := by
  obtain ⟨t, ht⟩ := exists_hypTriangle_pi_div_four
  refine ⟨t, ht, inferInstance, inferInstance, inferInstance, ?_⟩
  exact dist_pos.2 fun h => absurd (t.vertex_injective h) (by decide)

end GX
