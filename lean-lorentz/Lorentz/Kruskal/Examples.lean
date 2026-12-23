import Lorentz.Kruskal.Cases

/-!
# An instance: a timelike curve across the horizon, for `d = 3`

Programme target T-loc-schwarzschild-plane (`programme/roadmap.toml`; layer 3, model `schwarzschild`), part 6. **No label is marked.**

* `kruskal_lt_of_segment`: if `u` and `v` are larger at `y` than at `x`, and the segment from `x` to `y` is in `H`, then `x ≪ y`.
* `maximal_three_instance`: `d = 3`, any `m > 0`, the normalisation (RStar) of the paper: `H = {uv < 1}`, and `(-1/2, 1/2, θ) ≪ (1/2, 1, θ)`, from region I to region II; no point of region II is `≪` a point of
  region I; `r = 2m` at `(0, 0, θ)`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `kruskal_lt_of_segment`: `d ≥ 3`, `m > 0`, `c ≥ 0`, the segment in `H` | ✓ carried |
| `maximal_three_instance`: `d = 3`, `m > 0` | ✓ carried; the zero `c` of `r^*` is that of (RStar) |

## SCOPE (disclosed)

* The segment must be in `H`, which is not convex. The converse, that `x ≪ y` when `u` and `v` are larger at `y`, is not discussed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Relation
open scoped Manifold ContDiff Lorentz.WarpedProduct Lorentz.Schwarzschild

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable {d : ℕ} {m c : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] (hc : 0 ≤ c)

/-- **`x ≪ y` when `u` and `v` increase from `x` to `y` and the segment is in `H`.** -/
theorem kruskal_lt_of_segment {x y : kruskalPlane d m c} (h1 : x.1.1 < y.1.1) (h2 : x.1.2 < y.1.2)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, x.1 + s • (y.1 - x.1) ∈ kruskalPlane d m c) : (kruskalTime hc).causality.lt ⊤ x y := by
  classical
  let γ : ℝ → kruskalPlane d m c := fun s ↦ if hs : x.1 + s • (y.1 - x.1) ∈ kruskalPlane d m c then ⟨_, hs⟩ else x
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).1 = x.1 + s • (y.1 - x.1) := fun s hs ↦ by simp only [γ, dif_pos (h s hs)]
  have hcd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 γ (Icc 0 1) :=
    contMDiffOn_opens_iff.2 ((contMDiffOn_iff_contDiffOn.2 (by fun_prop : ContDiffOn ℝ 1 (fun s : ℝ ↦ x.1 + s • (y.1 - x.1)) (Icc 0 1))).congr hγ)
  refine TransGen.single ⟨γ, hcd, fun _ _ ↦ trivial, fun s hs ↦ ?_, Subtype.ext ((hγ 0 (by simp)).trans (by simp)), Subtype.ext ((hγ 1 (by simp)).trans (by simp))⟩
  have hv : (velocity (E := ℝ × ℝ) γ s : ℝ × ℝ) = y.1 - x.1 := by
    rw [← velocity_opens hcd hs]
    unfold velocity
    rw [mfderivWithin_eq_fderivWithin]
    have h3 : HasDerivAt (fun s : ℝ ↦ x.1 + s • (y.1 - x.1)) (y.1 - x.1) s := by simpa using ((hasDerivAt_id s).smul_const (y.1 - x.1)).const_add x.1
    exact (h3.hasDerivWithinAt.congr hγ (hγ s hs)).derivWithin (uniqueDiffOn_Icc_zero_one s hs)
  refine (kruskalTime_isFutureTimelike_iff hc (x := γ s)).2 ?_
  rw [hv]
  exact ⟨sub_pos.2 h1, sub_pos.2 h2⟩

/-- **`d = 3`, with the normalisation of the paper**: `H = {uv < 1}`; `(-1/2, 1/2, θ) ≪ (1/2, 1, θ)` crosses the horizon from region I to region II; nothing goes from region II to region I; `r = 2m` at
`u = v = 0`. -/
theorem maximal_three_instance [Fact (3 ≤ 3)] : ∃ (c : ℝ) (hc : 0 ≤ c), IsPrintedNormalisation m c ∧ (∀ p : ℝ × ℝ, p ∈ kruskalPlane 3 m c ↔ p.1 * p.2 < 1) ∧
    (∀ (θ : Sph 3) (x y : kruskalPlane 3 m c), x.1 = (-1 / 2, 1 / 2) → y.1 = (1 / 2, 1) → (maxTime hc).causality.lt ⊤ (x, θ) (y, θ)) ∧
      (∀ x y : Maximal 3 m c, x.1 ∈ regionII 3 m c → y.1 ∈ regionI 3 m c → ¬ (maxTime hc).causality.lt ⊤ x y) ∧ kruskalR 3 m c (0, 0) = 2 * m := by
  obtain ⟨c, hcn⟩ := exists_normalisation_three (m := m)
  have hc : 0 ≤ c := (mul_pos two_pos hm.out).le.trans hcn.1.le
  have hmem : ∀ p : ℝ × ℝ, p ∈ kruskalPlane 3 m c ↔ p.1 * p.2 < 1 := fun p ↦ by rw [mem_kruskalPlane, kruskalBound_three hcn]
  refine ⟨c, hc, hcn, hmem, fun θ x y hx hy ↦ ?_, fun x y hx hy hxy ↦ ?_, ?_⟩
  · refine WarpedProduct.lt_slice (V := ⊤) (U := ⊤) θ (fun _ _ ↦ trivial) (kruskal_lt_of_segment hc (by rw [hx, hy]; norm_num) (by rw [hx, hy]; norm_num) fun s hs ↦ ?_)
    rw [hmem, hx, hy]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    nlinarith [hs.1, hs.2]
  · have h1 := (max_lt_of_lt hc hxy).1
    exact lt_asymm (hx.1.trans h1) hy.1
  · rw [kruskalR]
    simp only [mul_zero, neg_zero]
    rw [invTildeF_zero hc, rPlus_three]

end Schwarzschild

end Lorentz
