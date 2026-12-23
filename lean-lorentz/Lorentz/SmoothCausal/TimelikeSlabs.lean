import Lorentz.SliceLevel
import Lorentz.SecondCountable
import Causal.CompactSlabs

/-!
# The slabs under a Cauchy surface of the timelike curves are compact

Target T-loc-smooth-causal-ladder (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). **No label is marked.**
Source: Sbierski, arXiv:1309.7591, `papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex:657`:

> Since $M$ is globally hyperbolic, $J^-(\gamma(\varepsilon)) \cap J^+(\iota(\overline{M}))$ is compact

where the paper gives no reference (for causality theory it refers to O'Neill, Ch. 14, l. 556; the statement is
probably his Lemma 40, number from memory). The paper does not define a Cauchy surface; its
proofs use the inextendible **timelike** curves (l. 473, 502, 699, 767), which is `TimeOrientation.IsTimelikeCauchyOn`.
lean-causal proves the compactness for ETT's Cauchy surfaces (`Causal.Causality.compactSlabs_of_isCauchySurface`),
which ask more (OQ-184). Here it is proved for the timelike ones, so no ruling is needed.

* `IsTimelikeCauchyOn.reverse`: the notion does not depend on the sense of time.
* `not_lt_self_of_isCausal`: `≪` is irreflexive on a causal manifold, for a continuous metric.
* `exists_isPiecewiseTimelike_Iic`: a timelike curve over `]-∞, 0]` through a sequence `y (i + 1) ≪ y i`.
* `IsTimelikeCauchyOn.mem_or`, `not_mem_Iminus`, `isClosed_Jplus`: `M = S ∪ I⁺(S) ∪ I⁻(S)`, `J⁺(S) ∩ I⁻(S) = ∅`, `J⁺(S)`
  is closed, for a causal `M`.
* `IsTimelikeCauchyOn.compactSlabs`: **`CompactSlabs ⊤ S`**, that is `J⁻(q) ∩ J⁺(S)` and `J⁺(q) ∩ J⁻(S)` compact for
  every `q`. `compactSlabs_opens`: the same in an open `W`, everything read on `W`.

**The proof.** If `J⁻(q) ∩ J⁺(S)` is not compact, `q` is past-noncompact relatively to `J⁺(S)`
(`Causal.Causality.PastNoncompactAt`), and lean-causal's step `exists_pastNoncompactAt_frontier`, iterated along a
compact exhaustion, gives `q = z₀ ≥ z₁ ≥ …` in `J⁺(S)` leaving every compact set. Push-up gives `y_i ≫ z_i`,
`y_{i+1} ≪ y_i`, still leaving every compact set. The timelike curve through the `y_i`, prolonged to the future, is
inextendible, so it meets `S`, to the future of some `y_i`; and `y_i` is in `I⁺(S)`: a contradiction. No limit
curve, no time function, no acausality of `S`, which a null piece would violate.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `M` globally hyperbolic | ✓ carried; ⚠ weakened to causal for `isClosed_Jplus` |
| `S` a Cauchy surface | ✓ for the inextendible timelike curves, piecewise C^m; no smoothness of `S`, null pieces allowed |
| smooth | ⚠ weakened: C^n metric on a C^{n+1} manifold, `m + 1 ≤ n`, `m ≠ 0`, so C² at least |
| Hausdorff, finite dimension | ✓ carried |
| second countable | ✓ carried; Geroch's theorem gives it for a connected `M` (`secondCountableTopology_of_succ_le`, `Facts`) |

## SCOPE (disclosed)

* The curves are **piecewise** C^m. If a Cauchy surface is asked to meet only the inextendible timelike curves without
  corners, the hypothesis asks less, and that the two notions agree is not proved.
* For a metric that is C¹ or Lipschitz only the ETT form is proved (`Facts`): the timelike curves here are made of
  geodesics.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace TimeOrientation

variable {g : Metric E M} {τ : TimeOrientation g}

/-! ## 1. Time reversal of the timelike curves -/

section Reverse

variable {n : ℕ∞ω} {W : Opens M} {I : Set ℝ} {c : ℝ → M} {a b : ℝ}

/-- A timelike segment run backwards is one for the opposite orientation. -/
theorem IsTimelikeSegment.reverse (hn : n ≠ 0) (hab : a < b) (h : τ.IsTimelikeSegment n c a b) :
    τ.reverse.IsTimelikeSegment n (fun s ↦ c (-s)) (-b) (-a) := by
  have h0 : (fun s : ℝ ↦ (-1) * s + 0) ⁻¹' Icc a b = Icc (-b) (-a) := by
    ext s
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have key : τ.reverse.IsTimelikeSegment n (fun s ↦ c ((-1) * s + 0)) (-b) (-a) := by
    rw [IsTimelikeSegment, ← h0]
    refine ⟨h.1.comp (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) (mapsTo_preimage _ _), fun s hs ↦ ?_⟩
    have h1 := velocityOn_comp_affine_of_mdifferentiable (E := E) (J := Icc a b) (-1) 0 (s := s)
      ((h.1 _ hs).mdifferentiableWithinAt hn)
      (by rw [h0] at hs ⊢; exact uniqueDiffOn_Icc (by linarith) s hs)
    rw [neg_one_smul] at h1
    exact (iff_of_eq (congrArg (fun a : E ↦ τ.reverse.IsFutureTimelike (x := c ((-1) * s + 0)) a) h1)).2
      (τ.reverse_isFutureTimelike_neg (h.2 _ hs))
  exact key.congr fun s _ ↦ congrArg c (by ring)

/-- A timelike curve run backwards is one for the opposite orientation. -/
theorem IsPiecewiseTimelike.reverse (hn : n ≠ 0) (h : τ.IsPiecewiseTimelike n I c) :
    τ.reverse.IsPiecewiseTimelike n (-I) (fun s ↦ c (-s)) := by
  refine ⟨⟨fun x hx y hy z hz ↦ h.1.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩,
    fun t ht r hr hrt ↦ ?_, fun t ht r hr hrt ↦ ?_⟩
  · obtain ⟨a, ha, h1⟩ := h.right (-t) ht (-r) hr (neg_lt_neg hrt)
    exact ⟨-a, ⟨by linarith [ha.2], by linarith [ha.1]⟩, by simpa using h1.reverse hn ha.1⟩
  · obtain ⟨a, ha, h1⟩ := h.left (-t) ht (-r) hr (neg_lt_neg hrt)
    exact ⟨-a, ⟨by linarith [ha.2], by linarith [ha.1]⟩, by simpa using h1.reverse hn ha.2⟩

theorem IsInextendibleTimelike.reverse (hn : n ≠ 0) (h : τ.IsInextendibleTimelike n W I c) :
    τ.reverse.IsInextendibleTimelike n W (-I) (fun s ↦ c (-s)) where
  toIsPiecewiseTimelike := h.toIsPiecewiseTimelike.reverse hn
  nonempty := h.nonempty.neg
  mapsTo := fun _ hs ↦ h.mapsTo hs
  not_isFutureEnd := fun y hy hf ↦ h.not_isPastEnd y hy (isFutureEnd_neg.1 hf)
  not_isPastEnd := fun y hy hf ↦ h.not_isFutureEnd y hy (by
    have := isFutureEnd_neg.2 hf
    simpa using this)

/-- **The Cauchy surfaces of the timelike curves do not depend on the sense of time.** -/
theorem IsTimelikeCauchyOn.reverse (hn : n ≠ 0) {S : Set M} (h : τ.IsTimelikeCauchyOn n W S) :
    τ.reverse.IsTimelikeCauchyOn n W S := by
  intro I c hc
  have h1 := hc.reverse hn
  rw [reverse_reverse] at h1
  have h2 := h _ _ h1
  have h3 : (fun s ↦ c (-s)) '' (-I) = c '' I := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨-s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨-s, by simpa using hs, by simp⟩
  rwa [h3] at h2

theorem isTimelikeCauchyOn_reverse_iff (hn : n ≠ 0) {S : Set M} :
    τ.reverse.IsTimelikeCauchyOn n W S ↔ τ.IsTimelikeCauchyOn n W S :=
  ⟨fun h ↦ by simpa using h.reverse hn, fun h ↦ h.reverse hn⟩

end Reverse

/-! ## 2. Timelike curves through a sequence of points -/

/-- `≪` is irreflexive on a causal manifold: `I⁺(x) ∩ I⁻(x)` would be the open set `{x}`. -/
theorem not_lt_self_of_isCausal (hcaus : τ.causality.IsCausal) (x : M) : ¬ τ.causality.lt ⊤ x x := by
  intro hx
  have h1 : IsOpen ({x} : Set M) := by
    have h2 : ({x} : Set M) = τ.causality.Iplus ⊤ {x} ∩ τ.causality.Iminus ⊤ {x} := by
      ext z
      rw [mem_singleton_iff, mem_inter_iff, Causal.Precausality.mem_Iplus_singleton,
        Causal.Precausality.mem_Iminus_singleton]
      exact ⟨by rintro rfl; exact ⟨hx, hx⟩, fun ⟨h3, h4⟩ ↦
        (hcaus (τ.causality.le_of_lt h3) (τ.causality.le_of_lt h4)).symm⟩
    rw [h2]
    exact Causal.Causality.isOpen_Iplus.inter Causal.Causality.isOpen_Iminus
  haveI : Nontrivial E := ⟨⟨(τ.field x : E), 0, (τ.isFutureTimelike_field x).1.isCausalVector.1⟩⟩
  haveI : (𝓝[≠] (chartAt E x x)).NeBot := Module.punctured_nhds_neBot ℝ E _
  refine not_isOpen_singleton (chartAt E x x) ?_
  have h3 := (chartAt E x).isOpen_image_of_subset_source h1
    (singleton_subset_iff.2 (mem_chart_source E x))
  rwa [image_singleton] at h3

section Chain

variable {n : ℕ∞ω} {I : Set ℝ} {c : ℝ → M}

/-- An affine change of time of positive speed. -/
theorem IsPiecewiseTimelike.comp_affine (hn : n ≠ 0) (h : τ.IsPiecewiseTimelike n I c) {k : ℝ}
    (hk : 0 < k) (d : ℝ) :
    τ.IsPiecewiseTimelike n ((fun s ↦ k * s + d) ⁻¹' I) (fun s ↦ c (k * s + d)) := by
  have hmono : ∀ {x y : ℝ}, x ≤ y → k * x + d ≤ k * y + d := fun h ↦ by nlinarith
  refine ⟨⟨fun x hx y hy z hz ↦ h.1.out hx hy ⟨hmono hz.1, hmono hz.2⟩⟩,
    fun t ht r hr hrt ↦ ?_, fun t ht r hr hrt ↦ ?_⟩
  · obtain ⟨a, ha, h1⟩ := h.left _ ht _ hr (show k * r + d < k * t + d by nlinarith)
    refine ⟨(a - d) / k, ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hk]; linarith [ha.1]
    · rw [div_lt_iff₀ hk]; linarith [ha.2]
    · have := h1.comp_affine hn ha.2 (d := d) hk
      rwa [show (k * t + d - d) / k = t by field_simp; ring] at this
  · obtain ⟨a, ha, h1⟩ := h.right _ ht _ hr (show k * t + d < k * r + d by nlinarith)
    refine ⟨(a - d) / k, ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hk]; linarith [ha.1]
    · rw [div_le_iff₀ hk]; linarith [ha.2]
    · have := h1.comp_affine hn ha.1 (d := d) hk
      rwa [show (k * t + d - d) / k = t by field_simp; ring] at this

variable [FiniteDimensional ℝ E] [T2Space M]
  {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k M] (hg : g.IsCkMetric n)
include hm hmn hk hg

/-- `x ≪ y` by a timelike curve over a given segment. -/
theorem exists_isPiecewiseTimelike_Icc {x y : M} (hxy : τ.causality.lt ⊤ x y) {a b : ℝ} (hab : a < b) :
    ∃ c : ℝ → M, τ.IsPiecewiseTimelike m (Icc a b) c ∧ c a = x ∧ c b = y := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  obtain ⟨a', b', c, hab', hc, -, h1, h2⟩ := exists_isPiecewiseTimelike_of_lt hm hmn hk hg hxy
  have hk' : 0 < (b' - a') / (b - a) := div_pos (by linarith) (by linarith)
  have hba : b - a ≠ 0 := by linarith
  set q := (b' - a') / (b - a) with hq
  have hqb : q * (b - a) = b' - a' := by rw [hq]; field_simp
  have h3 := hc.comp_affine hm0 hk' (a' - q * a)
  have h4 : (fun s ↦ q * s + (a' - q * a)) ⁻¹' Icc a' b' = Icc a b := by
    ext s
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h5, h6⟩ <;> constructor <;> nlinarith
  rw [h4] at h3
  exact ⟨_, h3, by simp [h1], by
    rw [show q * b + (a' - q * a) = b' by linarith, h2]⟩

/-- **A timelike curve through a decreasing sequence**: if `y (i + 1) ≪ y i` for every `i`, a
timelike curve over `]-∞, 0]` passes through `y i` at the time `-i`. -/
theorem exists_isPiecewiseTimelike_Iic {y : ℕ → M} (hy : ∀ i, τ.causality.lt ⊤ (y (i + 1)) (y i)) :
    ∃ c : ℝ → M, τ.IsPiecewiseTimelike m (Iic 0) c ∧ ∀ i : ℕ, c (-i) = y i := by
  choose d hd hd1 hd0 using fun i : ℕ ↦ exists_isPiecewiseTimelike_Icc hm hmn hk hg (hy i)
    (a := -((i : ℝ) + 1)) (b := -i) (by linarith)
  let c : ℝ → M := fun t ↦ d ⌊-t⌋₊ t
  have hcy : ∀ i : ℕ, c (-i) = y i := fun i ↦ by
    simp only [c, neg_neg, Nat.floor_natCast]
    exact hd0 i
  have heq : ∀ i : ℕ, EqOn c (d i) (Icc (-((i : ℝ) + 1)) (-i)) := by
    intro i t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hd1]
      have := hcy (i + 1)
      rwa [Nat.cast_add, Nat.cast_one] at this
    · have : ⌊-t⌋₊ = i := (Nat.floor_eq_iff (by linarith [ht.2, i.cast_nonneg (α := ℝ)])).2
        ⟨by linarith [ht.2], by linarith⟩
      simp only [c, this]
  have hpw : ∀ i : ℕ, τ.IsPiecewiseTimelike m (Icc (-((i : ℝ) + 1)) (-i)) c := fun i ↦
    (hd i).congr (heq i)
  refine ⟨c, ⟨ordConnected_Iic, fun t ht r _ hrt ↦ ?_, fun t ht r hr hrt ↦ ?_⟩, hcy⟩
  · have ht : t ≤ 0 := ht
    have h1 := Nat.floor_le (show 0 ≤ -t by linarith)
    have h2 := Nat.lt_floor_add_one (-t)
    set i := ⌊-t⌋₊
    obtain ⟨a, ha, h3⟩ := (hpw i).left t ⟨by linarith, by linarith⟩ (max r (-((i : ℝ) + 1)))
      ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩ (max_lt hrt (by linarith))
    exact ⟨a, ⟨(le_max_left _ _).trans ha.1, ha.2⟩, h3⟩
  · have hr : r ≤ 0 := hr
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ceil_pos.2 (show 0 < -t by linarith)).ne'
    have h1 := Nat.le_ceil (-t)
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ -t by linarith)
    rw [hi, Nat.cast_add, Nat.cast_one] at h1 h2
    obtain ⟨a, ha, h3⟩ := (hpw i).right t ⟨by linarith, by linarith⟩ (min r (-(i : ℝ)))
      ⟨le_min (by linarith) (by linarith), min_le_right _ _⟩ (lt_min hrt (by linarith))
    exact ⟨a, ⟨ha.1, ha.2.trans (min_le_left _ _)⟩, h3⟩

/-- **A sequence `y (i + 1) ≪ y i` above a Cauchy surface does not leave every compact set.** Every
`y i` has a point of `S` in its chronological past; if every point had a neighbourhood that contains
`y i` for finitely many `i` only, the timelike curve through the `y i`, prolonged to the future, would
have no end point and would meet `S` at a point to the future of some `y i`, hence of another point of `S`. -/
theorem IsTimelikeCauchyOn.false_of_chain {S : Set M} (hS : τ.IsTimelikeCauchyOn m ⊤ S)
    (hcaus : τ.causality.IsCausal) {y : ℕ → M} (hy : ∀ i, τ.causality.lt ⊤ (y (i + 1)) (y i))
    (hyS : ∀ i, ∃ σ ∈ S, τ.causality.lt ⊤ σ (y i))
    (hesc : ∀ x, ∃ V ∈ 𝓝 x, ∀ᶠ i in atTop, y i ∉ V) : False := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  obtain ⟨c, hc, hcy⟩ := exists_isPiecewiseTimelike_Iic hm hmn hk hg hy
  obtain ⟨I₄, c₄, h₄, h04, hz⟩ := exists_isInextendibleTimelike_through hm hmn hk hg τ (y 0)
  have hL₄ : IsLeast (I₄ ∩ Ici 0) (0 : ℝ) := ⟨⟨h04, self_mem_Ici⟩, fun s hs ↦ hs.2⟩
  have hc0 : c 0 = y 0 := by simpa using hcy 0
  obtain ⟨f, hf, hf1, hf2, hfL⟩ := hc.exists_glue hm0 (h₄.toIsPiecewiseTimelike.mono inter_subset_left
    (h₄.ordConnected.inter ordConnected_Ici)) (isGreatest_Iic (a := (0 : ℝ))) hL₄ (hc0.trans hz.symm)
  simp only [sub_self, add_zero, preimage_id'] at hf hf2 hfL
  have hfy : ∀ i : ℕ, f (-i) = y i := fun i ↦ (hf1 (by simp)).trans (hcy i)
  have hmem : ∀ i : ℕ, (-i : ℝ) ∈ Iic (0 : ℝ) ∪ I₄ ∩ Ici 0 := fun i ↦ .inl (by simp)
  -- far enough in the past
  have hfar : ∀ (t : ℝ) (x : M), ∃ V ∈ 𝓝 x, ∃ i : ℕ, -(i : ℝ) < t ∧ y i ∉ V := fun t x ↦ by
    obtain ⟨V, hV, h1⟩ := hesc x
    obtain ⟨j, hj⟩ := exists_nat_gt (-t)
    obtain ⟨i, h2, h3⟩ := (h1.and (eventually_ge_atTop j)).exists
    have h3 : (j : ℝ) ≤ i := by exact_mod_cast h3
    exact ⟨V, hV, i, by linarith, h2⟩
  have hfi : τ.IsInextendibleTimelike m ⊤ (Iic (0 : ℝ) ∪ I₄ ∩ Ici 0) f := by
    refine ⟨hf, ⟨0, .inl self_mem_Iic⟩, fun _ _ ↦ trivial, fun q _ hq ↦ ?_, fun q _ hq ↦ ?_⟩
    · have h1 := hq.of_tail (J := I₄ ∩ Ici 0) subset_union_right hfL.1 (fun s hs hs' ↦ by
        rcases hs with hs | hs
        · rw [le_antisymm hs hs']; exact hfL.1
        · exact hs) hf2.symm
      exact h₄.not_isFutureEnd q trivial (IsFutureEnd.of_subset h1 inter_subset_left
        (fun j hj s hs hjs ↦ ⟨hs, le_trans (show (0 : ℝ) ≤ j from hj.2) hjs⟩) fun _ _ ↦ rfl)
    · obtain ⟨V, hV⟩ := hesc q
      obtain ⟨t, ht, h1⟩ := hq V hV.1
      obtain ⟨j, hj⟩ := exists_nat_gt (-t)
      obtain ⟨i, h2, h3⟩ := (hV.2.and (eventually_ge_atTop j)).exists
      have h3 : (j : ℝ) ≤ i := by exact_mod_cast h3
      exact h2 (hfy i ▸ h1 _ (hmem i) (by linarith))
  obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hS _ f hfi
  obtain ⟨V, hV, i, hi, hiV⟩ := hfar s (f s)
  obtain ⟨σ, hσ, hσy⟩ := hyS i
  have h1 := hfi.lt_of_lt hm0 hfi.mapsTo (hmem i) hs hi
  rw [hfy] at h1
  have h2 := hS.eq_of_lt_of_lt hm hmn hk hg hcaus hσ hsS hσy h1
  exact hiV (h2.2 ▸ mem_of_mem_nhds hV)

end Chain

/-! ## 3. The slabs under a Cauchy surface of the timelike curves -/

section Slabs

variable [FiniteDimensional ℝ E] [T2Space M]
  {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k M] (hg : g.IsCkMetric n) {S : Set M}
include hm hmn hk hg

/-- Every point is on `S`, or in the chronological future of `S`, or in its past. -/
theorem IsTimelikeCauchyOn.mem_or (hS : τ.IsTimelikeCauchyOn m ⊤ S) (x : M) :
    x ∈ S ∨ x ∈ τ.causality.Iplus ⊤ S ∨ x ∈ τ.causality.Iminus ⊤ S := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  obtain ⟨I, c, hc, h0, rfl⟩ := exists_isInextendibleTimelike_through hm hmn hk hg τ x
  obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hS I c hc
  rcases lt_trichotomy s 0 with h | rfl | h
  · exact .inr (.inl ⟨c s, hsS, hc.lt_of_lt hm0 hc.mapsTo hs h0 h⟩)
  · exact .inl hsS
  · exact .inr (.inr ⟨c s, hsS, hc.lt_of_lt hm0 hc.mapsTo h0 hs h⟩)

/-- No point of `J⁺(S)` is in `I⁻(S)`. -/
theorem IsTimelikeCauchyOn.not_mem_Iminus (hS : τ.IsTimelikeCauchyOn m ⊤ S)
    (hcaus : τ.causality.IsCausal) {x : M} (hx : x ∈ τ.causality.Jplus ⊤ S) :
    x ∉ τ.causality.Iminus ⊤ S := by
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have hPU := (Metric.IsCkMetric.causality_pushUp τ (by norm_num)
    (hg.of_le (two_le_of_succ_le hm hmn))).2.1
  rintro ⟨σ, hσ, hxσ⟩
  obtain ⟨σ', hσ', hσx⟩ := hx
  obtain ⟨z, hz, hzσ⟩ := τ.causality_chronalPastNeighbours
    ⟨τ.causality.Iplus ⊤ {x}, Causal.Causality.isOpen_Iplus⟩ σ
    (Causal.Precausality.mem_Iplus_singleton.2 hxσ)
  have h1 := hS.eq_of_lt_of_lt hm hmn hk hg hcaus hσ' hσ
    (hPU.lt_of_le_of_lt hσx (Causal.Precausality.mem_Iplus_singleton.1 hz))
    (τ.causality.lt_mono le_top hzσ)
  exact not_lt_self_of_isCausal hcaus σ (by
    have := τ.causality.lt_mono le_top hzσ; rwa [h1.2] at this)

/-- **`J⁺(S)` is closed**, for a Cauchy surface of the timelike curves of a causal spacetime: it is the
complement of `I⁻(S)`. Global hyperbolicity is not used. -/
theorem IsTimelikeCauchyOn.isClosed_Jplus (hS : τ.IsTimelikeCauchyOn m ⊤ S)
    (hcaus : τ.causality.IsCausal) : IsClosed (τ.causality.Jplus ⊤ S) := by
  have h : τ.causality.Jplus ⊤ S = (τ.causality.Iminus ⊤ S)ᶜ := by
    ext x
    refine ⟨fun hx ↦ hS.not_mem_Iminus hm hmn hk hg hcaus hx, fun hx ↦ ?_⟩
    rcases hS.mem_or hm hmn hk hg x with h | h | h
    · exact ⟨x, h, τ.causality.le_refl trivial⟩
    · exact Causal.Causality.Iplus_subset_Jplus h
    · exact absurd h hx
  rw [h]
  exact Causal.Causality.isOpen_Iminus.isClosed_compl

/-- One of the two slabs. -/
theorem IsTimelikeCauchyOn.isCompact_Jminus_inter_Jplus [SecondCountableTopology M]
    (hG : τ.causality.GloballyHyperbolic) (hS : τ.IsTimelikeCauchyOn m ⊤ S) (q : M) :
    IsCompact (τ.causality.Jminus ⊤ {q} ∩ τ.causality.Jplus ⊤ S) := by
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  haveI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have hPU := (Metric.IsCkMetric.causality_pushUp τ (by norm_num)
    (hg.of_le (two_le_of_succ_le hm hmn))).2.1
  have hle := (isClosed_le_of_globallyHyperbolic hG).1
  set J := τ.causality.Jplus ⊤ S with hJ
  have hJc : IsClosed J := hS.isClosed_Jplus hm hmn hk hg hG.1
  have hJJ : τ.causality.Jplus ⊤ J = J := by
    ext x
    refine ⟨fun ⟨y, ⟨s, hs, hsy⟩, hyx⟩ ↦ ⟨s, hs, τ.causality.le_trans hsy hyx⟩, fun hx ↦
      ⟨x, hx, τ.causality.le_refl trivial⟩⟩
  by_contra hcon
  -- `q` is past-noncompact relatively to `J⁺(S)`
  have hq : τ.causality.PastNoncompactAt J q := by
    rintro V hV ⟨K, hK, hsub⟩
    refine hcon (hK.of_isClosed_subset
      ((hG.isClosed_Jminus_singleton τ.causality_tarentin q).inter hJc) fun x hx ↦ hsub ⟨?_, hx.2⟩)
    exact ⟨q, mem_of_mem_nhds hV, Causal.Precausality.mem_Jminus_singleton.1 hx.1⟩
  have hqJ : ∀ z, τ.causality.PastNoncompactAt J z → z ∈ J := by
    intro z hz
    rw [← hJc.closure_eq, mem_closure_iff_nhds]
    intro V hV
    by_contra h1
    refine hz V hV ⟨∅, isCompact_empty, ?_⟩
    rintro x ⟨⟨v, hv, hxv⟩, hx⟩
    exact h1 ⟨v, hv, by rw [← hJJ]; exact ⟨x, hx, hxv⟩⟩
  -- a decreasing sequence of past-noncompact points that leaves every compact set
  let K := CompactExhaustion.choice M
  have hstep : ∀ (i : ℕ) (z : M), τ.causality.PastNoncompactAt J z →
      ∃ z', τ.causality.PastNoncompactAt J z' ∧ τ.causality.le ⊤ z' z ∧ z' ∉ interior (K i) := by
    intro i z hz
    obtain ⟨N, hN, hNz⟩ := exists_compact_mem_nhds z
    obtain ⟨z', h1, h2, -, h3⟩ := Causal.Causality.exists_pastNoncompactAt_frontier
      τ.causality_causallyArcConnected hle hJc (hJJ.symm ▸ hJc) hz (hN.union (K.isCompact i))
      (mem_interior_iff_mem_nhds.2 (mem_of_superset hNz subset_union_left))
    exact ⟨z', h3, h2, fun h4 ↦ h1.2 (interior_mono subset_union_right h4)⟩
  choose! F hF1 hF2 hF3 using hstep
  let z : ℕ → M := fun i ↦ Nat.rec q (fun i z ↦ F i z) i
  have hz : ∀ i, τ.causality.PastNoncompactAt J (z i) := fun i ↦ by
    induction i with
    | zero => exact hq
    | succ i ih => exact hF1 i _ ih
  -- the sequence `y`, a little to the future
  have hy' : ∀ (i : ℕ) (y : M), τ.causality.lt ⊤ (z i) y →
      ∃ y', τ.causality.lt ⊤ (z (i + 1)) y' ∧ τ.causality.lt ⊤ y' y ∧
        ∀ j, j + 1 ≤ i → y' ∉ K j := by
    intro i y hy
    have h1 : z (i + 1) ∉ interior (K i) := hF3 i _ (hz i)
    have h2 : τ.causality.lt ⊤ (z (i + 1)) y := hPU.lt_of_le_of_lt (hF2 i _ (hz i)) hy
    let V : Opens M := ⟨τ.causality.Iminus ⊤ {y} ∩ ⋂ j ∈ Finset.range i, (K j)ᶜ,
      Causal.Causality.isOpen_Iminus.inter (isOpen_biInter_finset fun j _ ↦
        (K.isCompact j).isClosed.isOpen_compl)⟩
    have hV : z (i + 1) ∈ V := ⟨Causal.Precausality.mem_Iminus_singleton.2 h2, mem_iInter₂.2
      fun j hj h3 ↦ h1 (K.subset_interior (Finset.mem_range.1 hj) h3)⟩
    obtain ⟨y', hy', h3⟩ := τ.causality_chronalFutureNeighbours V _ hV
    exact ⟨y', τ.causality.lt_mono le_top h3, Causal.Precausality.mem_Iminus_singleton.1 hy'.1,
      fun j hj ↦ mem_iInter₂.1 hy'.2 j (Finset.mem_range.2 (by omega))⟩
  choose! G hG1 hG2 hG3 using hy'
  obtain ⟨y₀, -, hy₀⟩ := τ.causality_chronalFutureNeighbours ⊤ q trivial
  let y : ℕ → M := fun i ↦ Nat.rec y₀ (fun i y ↦ G i y) i
  have hzy : ∀ i, τ.causality.lt ⊤ (z i) (y i) := fun i ↦ by
    induction i with
    | zero => exact hy₀
    | succ i ih => exact hG1 i _ ih
  refine hS.false_of_chain hm hmn hk hg hG.1 (y := y) (fun i ↦ hG2 i _ (hzy i)) (fun i ↦ ?_) fun x ↦ ?_
  · obtain ⟨σ, hσ, h1⟩ := hqJ _ (hz i)
    exact ⟨σ, hσ, hPU.lt_of_le_of_lt h1 (hzy i)⟩
  · obtain ⟨j, hj⟩ := K.exists_mem_nhds x
    refine ⟨_, hj, eventually_atTop.2 ⟨j + 2, fun i hi ↦ ?_⟩⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
    exact hG3 i _ (hzy i) j (by omega)

/-- **The slabs under a Cauchy surface of the timelike curves are compact**: `J⁻(q) ∩ J⁺(S)` and
`J⁺(q) ∩ J⁻(S)`, for every `q` (O'Neill, Ch. 14, Lemma 40). -/
theorem IsTimelikeCauchyOn.compactSlabs [SecondCountableTopology M]
    (hG : τ.causality.GloballyHyperbolic) (hS : τ.IsTimelikeCauchyOn m ⊤ S) :
    τ.causality.CompactSlabs ⊤ S := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  refine fun q ↦ ⟨hS.isCompact_Jminus_inter_Jplus hm hmn hk hg hG q, ?_⟩
  have h1 := (hS.reverse hm0).isCompact_Jminus_inter_Jplus hm hmn hk hg
    (by rw [reverse_causality]; exact Causal.Causality.dual_globallyHyperbolic.2 hG) q
  rw [reverse_causality] at h1
  exact h1

omit hm hmn hk hg [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) k M] in
/-- A Cauchy surface of the open set `W` is one of the manifold `W`. -/
theorem IsTimelikeCauchyOn.restrict {l : ℕ∞ω} (hl : l ≠ 0) {W : Opens M}
    (hS : τ.IsTimelikeCauchyOn l W S) :
    (τ.restrict W).IsTimelikeCauchyOn l ⊤ (Subtype.val ⁻¹' S : Set W) := by
  intro I c hc
  have hN : ∀ (y : M) (hy : y ∈ W), ∀ O ∈ 𝓝 (⟨y, hy⟩ : W), ∃ O' ∈ 𝓝 y, Subtype.val ⁻¹' O' ⊆ O :=
    fun y hy O hO ↦ (mem_nhds_subtype _ _ _).1 hO
  have h1 : τ.IsInextendibleTimelike l W I (fun t ↦ (c t).1) :=
    { toIsPiecewiseTimelike := hc.toIsPiecewiseTimelike.map hl le_rfl
        (IsMorOn.val τ l hl W ⊤) fun _ _ ↦ trivial
      nonempty := hc.nonempty
      mapsTo := fun t _ ↦ (c t).2
      not_isFutureEnd := fun y hy hf ↦ hc.not_isFutureEnd ⟨y, hy⟩ trivial fun O hO ↦ by
        obtain ⟨O', hO', h2⟩ := hN y hy O hO
        obtain ⟨t, ht, h3⟩ := hf O' hO'
        exact ⟨t, ht, fun s hs hts ↦ h2 (h3 s hs hts)⟩
      not_isPastEnd := fun y hy hf ↦ hc.not_isPastEnd ⟨y, hy⟩ trivial fun O hO ↦ by
        obtain ⟨O', hO', h2⟩ := hN y hy O hO
        obtain ⟨t, ht, h3⟩ := hf O' hO'
        exact ⟨t, ht, fun s hs hts ↦ h2 (h3 s hs hts)⟩ }
  obtain ⟨_, ⟨⟨t, ht, rfl⟩, htS⟩, huniq⟩ := hS I _ h1
  refine ⟨c t, ⟨mem_image_of_mem c ht, htS⟩, ?_⟩
  rintro _ ⟨⟨s, hs, rfl⟩, hsS⟩
  exact Subtype.ext (huniq _ ⟨⟨s, hs, rfl⟩, hsS⟩)

/-- **The form on an open set `W`**: `W` is globally hyperbolic and `S` is a Cauchy surface of `W` for the
timelike curves; then `J⁻_W(q) ∩ J⁺_W(S)` and `J⁺_W(q) ∩ J⁻_W(S)` are compact. -/
theorem IsTimelikeCauchyOn.compactSlabs_opens [SecondCountableTopology M] {W : Opens M}
    (hG : τ.causality.GloballyHyperbolicOn W) (hS : τ.IsTimelikeCauchyOn m W S) :
    τ.causality.CompactSlabs W S := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  refine Causal.Causality.compactSlabs_of_toSubtype ?_
  rw [← restrict_causality]
  refine (hS.restrict hm0).compactSlabs hm hmn hk (hg.restrict W) ?_
  rw [restrict_causality]
  exact Causal.Causality.globallyHyperbolic_toSubtype hG

end Slabs

end TimeOrientation

end Lorentz
