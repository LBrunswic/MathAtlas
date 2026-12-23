import Mathlib

/-!
# A compact connected 1-manifold is a circle

Target `T-bbs-compact-one-manifold` (`roadmap/roadmap.toml`; research, stream bbs). No ledger label. This is the statement that DEC-295 names a
cited input and that `GX.CompactOneManifoldInput` states (GX/BBS/HSPhotonGlobal.lean). This file imports mathlib only; the input in that form, and
the circles of photons, are in GX/BBS/HSPhotonCircles.lean.

> a compact connected Hausdorff space every point of which has an open neighbourhood homeomorphic to `ℝ` is homeomorphic to `Circle`.

It is proved here in every universe (`nonempty_homeomorph_circle`, with `hasLines_of_charts`), without second countability among the hypotheses,
without smooth structure and without triangulation.

**Route.** D. Gale, *The classification of 1-manifolds: a take-home exam*, Amer. Math. Monthly 94 (1987) 39–44, is the route proposed by the
roadmap; the text was not at hand and nothing is quoted from it. The proof here keeps the finite cover by open lines, and replaces the induction
on the number of charts by a maximal choice, and the study of the components of `U ∩ V` by `range_subset_of_mem_of_notMem`.

## The proof

A *line* is an open embedding `ℝ → X`; `HasLines X` says that every point is the value at `0` of a line.

1. `isOpenEmbedding_of_injective`: a continuous injective map `ℝ → X` is a line (intermediate values in a chart).
2. `range_subset_of_mem_of_notMem`: if `a < x < b`, `f x` is on the line `g` and `f a`, `f b` are not, then `g ⊆ f` (images are meant): the
   trace of `f([a, b])` on `g` is that of `f(]a, b[)`, so it is closed and open.
3. `exists_limit`: `X` being compact, a line `f` has a limit `y` at `+∞`, and `y ∉ f`: it passes at most once through each of the two ends of a
   small interval around a cluster point.
4. `exists_maximal_line`: cover `X` by finitely many lines, and take a line `f` for which the set of those contained in `f` is maximal. Let `y`
   be the limit of `f` at `+∞` and `g` a line of the cover through `y`, with `g 0 = y` and, after reversing `g` if necessary, the end of `f`
   in `g(]-∞, 0[)`.
5. By 2 and maximality `g(]-∞, 0[) ⊆ f`. If `g([0, ∞[)` does not meet `f`, then `f ∪ g` is a line (`exists_glue`, and 1), against maximality.
6. Otherwise there is `d ≥ 0` with `g([0, d])` outside `f` and `g(]d, s]) ⊆ f` for some `s > d`; then `f` tends to `g d` at `-∞`. So `f ∪ g([0, d[)`
   is a line `φ` (`exists_glue`) that has the limit `g d` at both ends, `g d ∉ φ`.
7. `circle_of_limits`: then `φ` and `g d` give a continuous injective map from `OnePoint ℝ`, that is from `Circle`
   (`nonempty_onePoint_homeomorph_circle`), to `X`; its image is open by 1, compact, hence `X`.

## Main declarations (all proved, 0 `sorry`, no axiom beyond the standard ones)

* `nonempty_homeomorph_circle`: `X` Hausdorff, compact, connected, `HasLines X`; then `X ≃ₜ Circle`. `hasLines_of_charts`: the charts of the
  statement give `HasLines X`.
* `isOpenEmbedding_of_injective`: a continuous injective map from `ℝ` into a space with `HasLines` is an open embedding.

## Hypothesis checklist

| roadmap | here |
|---|---|
| compact, connected, Hausdorff | ✓ carried |
| every point has an open neighbourhood homeomorphic to `ℝ` | ✓ carried; `HasLines X` in `nonempty_homeomorph_circle` |
| for every universe `u` | ✓ `X : Type u` |
| instance `Circle` | in GX/BBS/HSPhotonCircles.lean, `circle_instance` |

## SCOPE (disclosed)

* **(a)** The homeomorphism is topological: no orientation, no smooth or projective structure.
* **(b)** Non-compact 1-manifolds are not classified. Steps 1 and 2 do not use compactness.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology Function

universe u

namespace GX.CompactOneManifold

variable {X : Type u} [TopologicalSpace X]

/-- Every point is the value at `0` of an open embedding of `ℝ`. -/
def HasLines (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ g : ℝ → X, IsOpenEmbedding g ∧ g 0 = x

theorem hasLines_of_charts
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ ℝ)) : HasLines X := by
  intro x
  obtain ⟨U, hU, hx, ⟨e⟩⟩ := h x
  let a : ℝ ≃ₜ ℝ := Homeomorph.addRight (e ⟨x, hx⟩)
  refine ⟨fun t => (e.symm (a t) : X), hU.isOpenEmbedding_subtypeVal.comp
    (e.symm.isOpenEmbedding.comp a.isOpenEmbedding), ?_⟩
  simp [a]

/-- Invariance of domain in dimension one. -/
theorem isOpenEmbedding_of_injective (hX : HasLines X) {f : ℝ → X} (hf : Continuous f)
    (hi : Injective f) : IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap hf hi (isOpenMap_iff_nhds_le.2 fun t S hS => ?_)
  obtain ⟨g, hg, h0⟩ := hX (f t)
  have h1 : f ⁻¹' S ∩ f ⁻¹' (range g) ∈ 𝓝 t :=
    inter_mem hS (hf.continuousAt.preimage_mem_nhds
      (hg.isOpen_range.mem_nhds ⟨0, h0⟩))
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  rw [Real.closedBall_eq_Icc] at hb
  let e := hg.toOpenPartialHomeomorph g
  let h : ℝ → ℝ := fun s => e.symm (f s)
  have hgh : ∀ s ∈ Icc (t - ε) (t + ε), g (h s) = f s := fun s hs =>
    e.right_inv (by simpa [e] using (hb hs).2)
  have hc : ContinuousOn h (Icc (t - ε) (t + ε)) :=
    e.continuousOn_symm.comp hf.continuousOn fun s hs => by simpa [e] using (hb hs).2
  have hinj : InjOn h (Icc (t - ε) (t + ε)) := fun s hs s' hs' hss => hi <| by
    rw [← hgh s hs, ← hgh s' hs', hss]
  have hl : t - ε ∈ Icc (t - ε) (t + ε) := ⟨le_rfl, by linarith⟩
  have hm : t ∈ Icc (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hr : t + ε ∈ Icc (t - ε) (t + ε) := ⟨by linarith, le_rfl⟩
  have key : h '' Icc (t - ε) (t + ε) ∈ 𝓝 (h t) := by
    rcases hc.strictMonoOn_of_injOn_Icc' (by linarith) hinj with hmo | hmo
    · exact mem_of_superset (Icc_mem_nhds (hmo hl hm (by linarith)) (hmo hm hr (by linarith)))
        (intermediate_value_Icc (by linarith) hc)
    · exact mem_of_superset (Icc_mem_nhds (hmo hm hr (by linarith)) (hmo hl hm (by linarith)))
        (intermediate_value_Icc' (by linarith) hc)
  have h2 := hg.isOpenMap.image_mem_nhds key
  rw [hgh t hm] at h2
  refine mem_of_superset h2 ?_
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  rw [hgh s hs]
  exact (hb hs).1

/-- If a line `f` enters and leaves the line `g`, it contains it. -/
theorem range_subset_of_mem_of_notMem [T2Space X] {f g : ℝ → X} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) {a b x : ℝ} (hax : a < x) (hxb : x < b) (hx : f x ∈ range g)
    (ha : f a ∉ range g) (hb : f b ∉ range g) : range g ⊆ range f := by
  have h1 : g ⁻¹' (f '' Icc a b) = g ⁻¹' (f '' Ioo a b) := by
    refine Subset.antisymm ?_ (preimage_mono (image_mono Ioo_subset_Icc_self))
    rintro t ⟨s, hs, hst⟩
    refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, hst⟩
    · rintro rfl; exact ha ⟨t, hst.symm⟩
    · rintro rfl; exact hb ⟨t, hst.symm⟩
  have h2 : IsClopen (g ⁻¹' (f '' Icc a b)) :=
    ⟨(isCompact_Icc.image hf.continuous).isClosed.preimage hg.continuous,
      h1 ▸ (hf.isOpenMap _ isOpen_Ioo).preimage hg.continuous⟩
  obtain ⟨t, ht⟩ := hx
  have h3 := h2.eq_univ ⟨t, x, ⟨hax.le, hxb.le⟩, ht.symm⟩
  rintro _ ⟨s, rfl⟩
  obtain ⟨r, -, hr⟩ : s ∈ g ⁻¹' (f '' Icc a b) := h3 ▸ mem_univ s
  exact ⟨r, hr⟩

/-- In a compact space, a line converges at its end, to a point outside it. -/
theorem exists_limit [T2Space X] [CompactSpace X] (hX : HasLines X) {f : ℝ → X}
    (hf : IsOpenEmbedding f) : ∃ y ∉ range f, Tendsto f atTop (𝓝 y) := by
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map f atTop)
  have hfr : ∀ N ∈ 𝓝 y, ∀ T : ℝ, ∃ t > T, f t ∈ N := fun N hN T => by
    obtain ⟨t, ht, h⟩ := ((mapClusterPt_iff_frequently.1 hy N hN).and_eventually
      (eventually_gt_atTop T)).exists
    exact ⟨t, h, ht⟩
  refine ⟨y, ?_, fun N hN => ?_⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨t, ht, r, hr, hrt⟩ := hfr _ ((hf.isOpenMap _ isOpen_Ioo).mem_nhds
      ⟨s, ⟨sub_one_lt s, lt_add_one s⟩, rfl⟩) (s + 1)
    have := hf.injective hrt
    linarith [hr.2]
  · obtain ⟨g, hg, rfl⟩ := hX y
    obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hg.continuous.continuousAt.preimage_mem_nhds hN)
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hb
    have hav : ∀ p : X, ∃ T : ℝ, ∀ t > T, f t ≠ p := fun p => by
      by_cases hp : p ∈ range f
      · obtain ⟨s, rfl⟩ := hp
        exact ⟨s, fun t ht h => ht.ne' (hf.injective h)⟩
      · exact ⟨0, fun t _ h => hp ⟨t, h⟩⟩
    obtain ⟨T₁, h₁⟩ := hav (g (-ε))
    obtain ⟨T₂, h₂⟩ := hav (g ε)
    set T := max T₁ T₂
    have hio : IsOpen (g '' Ioo (-ε) ε) := hg.isOpenMap _ isOpen_Ioo
    have hcl : IsClosed (g '' Icc (-ε) ε) := (isCompact_Icc.image hg.continuous).isClosed
    obtain ⟨t₀, ht₀, h₀⟩ := hfr _ (hio.mem_nhds ⟨0, ⟨by linarith, hε⟩, rfl⟩) T
    have hsub : f '' Ioi T ⊆ g '' Ioo (-ε) ε := by
      refine (isPreconnected_Ioi.image _ hf.continuous.continuousOn).subset_of_closure_inter_subset
        hio ⟨_, ⟨t₀, ht₀, rfl⟩, h₀⟩ ?_
      rintro _ ⟨hz, t, ht, rfl⟩
      obtain ⟨s, hs, hst⟩ := closure_minimal (image_mono Ioo_subset_Icc_self) hcl hz
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, hst⟩
      · rintro rfl
        exact h₁ t ((le_max_left _ _).trans_lt ht) hst.symm
      · rintro rfl
        exact h₂ t ((le_max_right _ _).trans_lt ht) hst.symm
    refine mem_map.2 (mem_of_superset (Ioi_mem_atTop T) fun t ht => ?_)
    obtain ⟨s, hs, hst⟩ := hsub ⟨t, ht, rfl⟩
    show f t ∈ N
    rw [← hst]
    exact hb (Ioo_subset_Icc_self hs)

/-- A line and a half-line starting at its limit make a line. -/
theorem exists_glue {f k : ℝ → X} (hf : Continuous f) (hfi : Injective f)
    (hk : ContinuousOn k (Ici 0)) (hki : InjOn k (Ici 0)) (hlim : Tendsto f atTop (𝓝 (k 0)))
    (hd : ∀ s ∈ Ici (0 : ℝ), k s ∉ range f) :
    ∃ φ : ℝ → X, Continuous φ ∧ Injective φ ∧ range φ = range f ∪ k '' Ici 0 ∧
      EqOn φ k (Ici 0) ∧ ∀ l, Tendsto f atBot l → Tendsto φ atBot l := by
  let φ : ℝ → X := fun t => if t < 0 then f (-Real.log (-t)) else k t
  have hn : ∀ t < 0, φ t = f (-Real.log (-t)) := fun t ht => if_pos ht
  have hp : ∀ t, 0 ≤ t → φ t = k t := fun t ht => if_neg ht.not_gt
  refine ⟨φ, continuous_iff_continuousAt.2 fun t => ?_, ?_, ?_, fun t ht => hp t ht, ?_⟩
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · have h1 : ContinuousAt (fun s : ℝ => f (-Real.log (-s))) t :=
        hf.continuousAt.comp ((Real.continuousAt_log (by linarith : -t ≠ 0)).comp
          continuous_neg.continuousAt).neg
      exact h1.congr (by filter_upwards [Iio_mem_nhds ht] with s hs using (hn s hs).symm)
    · refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
      · have h1 : Tendsto (fun s : ℝ => -Real.log (-s)) (𝓝[<] 0) atTop := by
          refine tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp ?_)
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with s hs using neg_ne_zero.2 (ne_of_lt hs)
        show Tendsto φ _ (𝓝 (φ 0))
        rw [hp 0 le_rfl]
        exact (hlim.comp h1).congr' (by
          filter_upwards [self_mem_nhdsWithin] with s hs using (hn s hs).symm)
      · exact ((hk 0 self_mem_Ici).congr (fun s hs => hp s hs) (hp 0 le_rfl)).mono Ioi_subset_Ici_self
    · exact (hk.continuousAt (Ici_mem_nhds ht)).congr
        (by filter_upwards [Ioi_mem_nhds ht] with s hs using (hp s (le_of_lt hs)).symm)
  · intro s t hst
    rcases lt_or_ge s 0 with hs | hs <;> rcases lt_or_ge t 0 with ht | ht
    · rw [hn s hs, hn t ht] at hst
      have := Real.log_injOn_pos (mem_Ioi.2 (neg_pos.2 hs)) (mem_Ioi.2 (neg_pos.2 ht))
        (neg_injective (hfi hst))
      linarith
    · rw [hn s hs, hp t ht] at hst
      exact (hd t ht ⟨_, hst⟩).elim
    · rw [hp s hs, hn t ht] at hst
      exact (hd s hs ⟨_, hst.symm⟩).elim
    · rw [hp s hs, hp t ht] at hst
      exact hki hs ht hst
  · refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨t, rfl⟩
      rcases lt_or_ge t 0 with ht | ht
      · exact Or.inl ⟨_, (hn t ht).symm⟩
      · exact Or.inr ⟨t, ht, (hp t ht).symm⟩
    · rintro _ ⟨u, rfl⟩
      refine ⟨-Real.exp (-u), ?_⟩
      rw [hn _ (neg_neg_of_pos (Real.exp_pos _)), neg_neg, Real.log_exp, neg_neg]
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, hp t ht⟩
  · intro l hl
    have h1 : Tendsto (fun s : ℝ => -Real.log (-s)) atBot atBot :=
      tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp tendsto_neg_atBot_atTop)
    exact (hl.comp h1).congr' (by
      filter_upwards [Iio_mem_atBot 0] with s hs using (hn s hs).symm)

/-- The one-point compactification of the line is the circle. -/
theorem nonempty_onePoint_homeomorph_circle : Nonempty (OnePoint ℝ ≃ₜ Circle) := by
  have h : Module.finrank ℝ ℝ + 1 = Fintype.card (Fin 2) := by simp
  let e₁ := onePointEquivSphereOfFinrankEq h
  let i := Complex.orthonormalBasisOneI.repr
  have hi : ∀ z : ℂ, z ∈ Submonoid.unitSphere ℂ ↔
      i z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z => by
    simp [Submonoid.unitSphere]
  exact ⟨e₁.trans (i.toHomeomorph.subtype hi).symm⟩

/-- **A line with the same limit at both ends**: the space is the circle. -/
theorem circle_of_limits [T2Space X] [ConnectedSpace X] (hX : HasLines X) {φ : ℝ → X}
    (hφ : Continuous φ) (hi : Injective φ) {y : X} (hy : y ∉ range φ)
    (ht : Tendsto φ atTop (𝓝 y)) (hb : Tendsto φ atBot (𝓝 y)) : Nonempty (X ≃ₜ Circle) := by
  obtain ⟨e⟩ := nonempty_onePoint_homeomorph_circle
  have hco : Tendsto φ (coclosedCompact ℝ) (𝓝 y) := by
    rw [coclosedCompact_eq_cocompact, cocompact_eq_atBot_atTop]
    exact hb.sup ht
  let ψ : C(OnePoint ℝ, X) := OnePoint.continuousMapMk ⟨φ, hφ⟩ y hco
  have hψ : Injective ψ := by
    intro a b
    induction a using OnePoint.rec <;> induction b using OnePoint.rec
    · intro _; rfl
    · intro h; exact (hy ⟨_, h.symm⟩).elim
    · intro h; exact (hy ⟨_, h⟩).elim
    · intro h; exact congrArg _ (hi h)
  let χ : Circle → X := ψ ∘ e.symm
  have hχ : Continuous χ := ψ.continuous.comp e.symm.continuous
  have hχi : Injective χ := hψ.comp e.symm.injective
  have ho : IsOpen (range χ) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    let m : ℝ → X := fun s => χ (Circle.exp (θ + Real.arctan s))
    have hm : IsOpenEmbedding m := isOpenEmbedding_of_injective hX (by fun_prop) (by
      intro s t hst
      have h1 := hχi hst
      have h2 : ∀ r : ℝ, θ + Real.arctan r ∈ Icc (θ - Real.pi / 2) (θ + Real.pi / 2) := fun r =>
        ⟨by linarith [Real.neg_pi_div_two_lt_arctan r], by linarith [Real.arctan_lt_pi_div_two r]⟩
      exact Real.arctan_injective (add_left_cancel
        (Circle.exp_injOn_Icc (by linarith [Real.pi_pos]) (h2 s) (h2 t) h1)))
    refine mem_of_superset (hm.isOpen_range.mem_nhds ⟨0, by simp [m]⟩) ?_
    rintro _ ⟨s, rfl⟩
    exact mem_range_self _
  have hs : range χ = univ :=
    IsClopen.eq_univ ⟨(isCompact_range hχ).isClosed, ho⟩ (range_nonempty χ)
  exact ⟨(hχ.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective χ ⟨hχi, range_eq_univ.1 hs⟩)).symm⟩

/-- **A maximal line**: a line `f`, and through each point `y` a line `g`, such that a line that contains `f` and `g` exists only if `f`
contains `g`. -/
theorem exists_maximal_line [CompactSpace X] [Nonempty X] (hX : HasLines X) :
    ∃ f : ℝ → X, IsOpenEmbedding f ∧ ∀ y : X, ∃ g : ℝ → X, IsOpenEmbedding g ∧ y ∈ range g ∧
      ∀ φ : ℝ → X, IsOpenEmbedding φ → range f ⊆ range φ → range g ⊆ range φ →
        range g ⊆ range f := by
  choose g hg h0 using hX
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => range (g x))
    (fun x => (hg x).isOpen_range) (fun x _ => mem_iUnion.2 ⟨x, 0, h0 x⟩)
  let c : (ℝ → X) → Set F := fun f => {i | range (g i) ⊆ range f}
  obtain ⟨_, ⟨f, hf, rfl⟩, hmax⟩ := (wellFounded_gt (α := Set F)).has_min
    (c '' {f | IsOpenEmbedding f}) ⟨_, g (Classical.arbitrary X), hg _, rfl⟩
  refine ⟨f, hf, fun y => ?_⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hF (mem_univ y))
  refine ⟨g x, hg x, hy, fun φ hφ hfφ hgφ => ?_⟩
  by_contra hn
  exact hmax _ ⟨φ, hφ, rfl⟩ (ssubset_iff_exists.2
    ⟨fun i hi => hi.trans hfφ, ⟨x, hx⟩, hgφ, hn⟩)

/-- **The classification of compact connected 1-manifolds.** -/
theorem nonempty_homeomorph_circle [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hX : HasLines X) : Nonempty (X ≃ₜ Circle) := by
  obtain ⟨f, hf, hmax⟩ := exists_maximal_line hX
  obtain ⟨y, hy, hlim⟩ := exists_limit hX hf
  obtain ⟨g₀, hg₀, ⟨c, hc⟩, hm₀⟩ := hmax y
  -- the chart, centred at `y`, oriented so that the end of `f` arrives from the left
  obtain ⟨g, hg, hg0, hm, T, hT⟩ : ∃ g : ℝ → X, IsOpenEmbedding g ∧ g 0 = y ∧
      (∀ φ : ℝ → X, IsOpenEmbedding φ → range f ⊆ range φ → range g ⊆ range φ → False) ∧
      ∃ T : ℝ, ∀ t > T, f t ∈ g '' Iio 0 := by
    have h1 : ∀ a : ℝ ≃ₜ ℝ, range (g₀ ∘ a) = range g₀ := fun a => a.surjective.range_comp g₀
    let g₁ := g₀ ∘ Homeomorph.addRight c
    have hg₁ : IsOpenEmbedding g₁ := hg₀.comp (Homeomorph.isOpenEmbedding _)
    have h10 : g₁ 0 = y := by simp [g₁, hc]
    obtain ⟨T, hT⟩ := eventually_atTop.1
      (hlim.eventually (hg₁.isOpen_range.mem_nhds ⟨0, h10⟩))
    have hm₁ : ∀ g : ℝ → X, range g = range g₀ → ∀ φ : ℝ → X, IsOpenEmbedding φ →
        range f ⊆ range φ → range g ⊆ range φ → False := fun g h φ hφ h2 h3 =>
      hy (hm₀ φ hφ h2 (h ▸ h3) ⟨c, hc⟩)
    have hcon : IsPreconnected (f '' Ioi T) :=
      isPreconnected_Ioi.image _ hf.continuous.continuousOn
    have hsub : f '' Ioi T ⊆ g₁ '' Iio 0 ∪ g₁ '' Ioi 0 := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨s, hs⟩ := hT t (le_of_lt ht)
      rcases lt_trichotomy s 0 with h | rfl | h
      · exact Or.inl ⟨s, h, hs⟩
      · exact (hy ⟨t, by rw [← hs, h10]⟩).elim
      · exact Or.inr ⟨s, h, hs⟩
    have hdis : Disjoint (g₁ '' Iio 0) (g₁ '' Ioi 0) :=
      (disjoint_image_iff hg₁.injective).2 (disjoint_left.2 fun t (h : t < 0) (h' : 0 < t) => lt_asymm h h')
    rcases hcon.subset_or_subset (hg₁.isOpenMap _ isOpen_Iio) (hg₁.isOpenMap _ isOpen_Ioi)
      hdis hsub with h | h
    · exact ⟨g₁, hg₁, h10, hm₁ g₁ (h1 _), T, fun t ht => h ⟨t, ht, rfl⟩⟩
    · refine ⟨g₁ ∘ Homeomorph.neg ℝ, hg₁.comp (Homeomorph.isOpenEmbedding _), by simp [h10],
        hm₁ _ (((Homeomorph.neg ℝ).surjective.range_comp g₁).trans (h1 _)), T, fun t ht => ?_⟩
      obtain ⟨s, hs, hst⟩ := h ⟨t, ht, rfl⟩
      exact ⟨-s, neg_lt_zero.2 (mem_Ioi.1 hs), by simpa using hst⟩
  subst hg0
  have hfg : ¬ range f ⊆ range g := fun h => hm g hg h Subset.rfl
  -- the left half of the chart is contained in `f`
  have hleft : ∀ a < 0, g a ∈ range f := by
    intro a ha
    by_contra hna
    obtain ⟨t, ⟨r, hr, hrt⟩, ht⟩ := ((hlim.eventually ((hg.isOpenMap _
      (isOpen_Ioo (a := a) (b := 1))).mem_nhds ⟨0, ⟨ha, one_pos⟩, rfl⟩)).and
      (eventually_gt_atTop T)).exists
    obtain ⟨r', hr', hrt'⟩ := hT t ht
    obtain rfl := hg.injective (hrt.trans hrt'.symm)
    exact hfg (range_subset_of_mem_of_notMem hg hf hr.1 hr' ⟨t, hrt.symm⟩ hna hy)
  by_cases hmeet : ∃ s, 0 ≤ s ∧ g s ∈ range f
  · obtain ⟨s, hs0, hs⟩ := hmeet
    -- the last point `g d` before `s` outside `f`
    let D : Set ℝ := Icc 0 s ∩ g ⁻¹' (range f)ᶜ
    have hD : IsCompact D := isCompact_Icc.inter_right
      (hf.isOpen_range.isClosed_compl.preimage hg.continuous)
    obtain ⟨d, ⟨⟨hd0, hds⟩, hd⟩, hdmax⟩ := hD.exists_isGreatest ⟨0, ⟨le_rfl, hs0⟩, hy⟩
    have hd : g d ∉ range f := hd
    have hds' : d < s := lt_of_le_of_ne hds (by rintro rfl; exact hd hs)
    have hin : ∀ u ∈ Ioc d s, g u ∈ range f := fun u hu => by
      by_contra hn
      exact hu.1.not_ge (hdmax ⟨⟨hd0.trans hu.1.le, hu.2⟩, hn⟩)
    have hout : ∀ r, 0 ≤ r → r ≤ d → g r ∉ range f := fun r h0 h1 hr => by
      rcases h0.eq_or_lt with rfl | h0
      · exact hy hr
      rcases h1.eq_or_lt with rfl | h1
      · exact hd hr
      exact hfg (range_subset_of_mem_of_notMem hg hf h0 h1 hr hy hd)
    -- `f` tends to `g d` at `-∞`
    obtain ⟨z, hz, hzl⟩ := exists_limit hX
      (hf.comp (Homeomorph.neg ℝ).isOpenEmbedding)
    have hbot : Tendsto f atBot (𝓝 z) := by
      have := hzl.comp tendsto_neg_atBot_atTop
      simpa [Function.comp_def] using this
    have hzd : z = g d := by
      by_contra hne
      have hcp : IsClosed (insert z (f '' Iic (T + 1))) := by
        refine IsCompact.isClosed ?_
        have h1 : Tendsto (fun t : ℝ => f (min t (T + 1))) atBot (𝓝 z) :=
          hbot.congr' (by
            filter_upwards [Iic_mem_atBot (T + 1)] with t ht
            rw [min_eq_left ht])
        have h2 : IsCompact (insert z ((fun t : ℝ => f (T + 1 - |t|)) '' univ)) := by
          rw [image_univ]
          refine Tendsto.isCompact_insert_range_of_cocompact ?_
            (hf.continuous.comp (by fun_prop))
          refine hbot.comp ?_
          have h3 : Tendsto (fun t : ℝ => |t|) (cocompact ℝ) atTop :=
            tendsto_norm_cocompact_atTop
          exact tendsto_atBot_add_const_left _ (T + 1) (tendsto_neg_atTop_atBot.comp h3)
        convert h2 using 2
        ext x
        constructor
        · rintro ⟨t, ht, rfl⟩
          refine ⟨T + 1 - t, mem_univ _, ?_⟩
          show f (T + 1 - |T + 1 - t|) = f t
          rw [abs_of_nonneg (sub_nonneg.2 (mem_Iic.1 ht)), sub_sub_cancel]
        · rintro ⟨t, -, rfl⟩
          exact ⟨_, sub_le_self _ (abs_nonneg t), rfl⟩
      have hnot : g d ∈ (insert z (f '' Iic (T + 1)))ᶜ := by
        rintro (h | ⟨t, -, h⟩)
        · exact hne h.symm
        · exact hd ⟨t, h⟩
      have hev : ∀ᶠ u in 𝓝[>] d, g u ∉ insert z (f '' Iic (T + 1)) ∧ u ∈ Ioc d s :=
        ((hg.continuous.continuousAt.eventually
          (hcp.isOpen_compl.mem_nhds hnot)).filter_mono nhdsWithin_le_nhds).and
          (Ioc_mem_nhdsGT hds')
      obtain ⟨u, hu, hus⟩ := hev.exists
      obtain ⟨t, ht⟩ := hin u hus
      have htT : T < t := by
        by_contra hle
        exact hu (Or.inr ⟨t, by rw [mem_Iic]; linarith, ht⟩)
      obtain ⟨r, hr, hrt⟩ := hT t htT
      have := hg.injective (hrt.trans ht)
      have hr : r < 0 := hr
      linarith [hus.1]
    subst hzd
    rcases hd0.eq_or_lt with rfl | hd0
    · exact circle_of_limits hX hf.continuous hf.injective hy hlim hbot
    · -- glue `g` on `[0, d[`
      let k : ℝ → X := fun t => g (d * (t / (1 + t)))
      have hkc : ContinuousOn k (Ici 0) := hg.continuous.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id.div (by fun_prop) fun t ht => by
          have : (0 : ℝ) ≤ t := ht
          positivity))
      have hr : ∀ t ∈ Ici (0 : ℝ), 0 ≤ d * (t / (1 + t)) ∧ d * (t / (1 + t)) < d := by
        intro t ht
        have ht : (0 : ℝ) ≤ t := ht
        refine ⟨by positivity, ?_⟩
        have : t / (1 + t) < 1 := (div_lt_one (by positivity)).2 (by linarith)
        nlinarith
      have hki : InjOn k (Ici 0) := by
        intro a ha b hb hab
        have ha : (0 : ℝ) ≤ a := ha
        have hb : (0 : ℝ) ≤ b := hb
        have h1 := mul_left_cancel₀ hd0.ne' (hg.injective hab)
        rw [div_eq_div_iff (by positivity) (by positivity)] at h1
        linarith
      obtain ⟨φ, hφc, hφi, hφr, hφk, hφb⟩ := exists_glue hf.continuous hf.injective hkc hki
        (by simpa [k] using hlim) fun t ht => hout _ (hr t ht).1 (hr t ht).2.le
      refine circle_of_limits hX hφc hφi (y := g d) ?_ ?_ (hφb _ hbot)
      · rw [hφr]
        rintro (h | ⟨t, ht, h⟩)
        · exact hd h
        · exact (hr t ht).2.ne (hg.injective h)
      · have h1 : Tendsto (fun t : ℝ => d * (1 - (1 + t)⁻¹)) atTop (𝓝 (d * (1 - 0))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub
            (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)))
        rw [sub_zero, mul_one] at h1
        refine ((hg.continuous.tendsto d).comp h1).congr' ?_
        filter_upwards [Ici_mem_atTop 0] with t ht
        rw [hφk ht]
        have ht : (0 : ℝ) ≤ t := ht
        have : 1 + t ≠ 0 := by positivity
        simp only [k, comp_apply]
        congr 2
        field_simp
        ring
  · -- otherwise `f` and the chart make a larger line
    push Not at hmeet
    obtain ⟨φ, hφc, hφi, hφr, -, -⟩ := exists_glue hf.continuous hf.injective
      hg.continuous.continuousOn hg.injective.injOn hlim hmeet
    refine (hm φ (isOpenEmbedding_of_injective hX hφc hφi) (hφr ▸ subset_union_left) ?_).elim
    rw [hφr]
    rintro _ ⟨t, rfl⟩
    rcases lt_or_ge t 0 with ht | ht
    · exact Or.inl (hleft t ht)
    · exact Or.inr ⟨t, ht, rfl⟩

end GX.CompactOneManifold
