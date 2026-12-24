import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# A map open off a thin set is open across it

No ETT label is certified here. The topological half of the target `T-loc-branched-open`.

* `isPreconnected_box_diff`: in `I × B`, `I` a preconnected set of times and `B` a disc of `ℂ`, the complement of
  a closed set which meets every slice `{t} × ℂ` in at most one point is preconnected.
* `exists_compact_nhds_of_countable`: if the fibre of `f` through `x` is countable near `x`, then `x` has
  arbitrarily small compact neighbourhoods whose frontier avoids that fibre: spheres of all radii but countably
  many.
* **`nhds_le_map_of_thin`**: a continuous `f`, open at the points near `x` outside a closed set `Z` with dense
  complement, is open at `x` as soon as `f(Z)` is thin near `f x` (at most one point in each time slice of a chart
  into `ℝ × ℂ`) and `x` has such compact neighbourhoods. No degree, no covering: near `f x`, off the thin set, the
  image of a compact neighbourhood is open and closed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Filter Topology Metric

namespace BranchedOpen

/-- A disc of `ℂ` minus at most one point is connected. -/
theorem isConnected_ball_diff {c : ℂ} {r : ℝ} (hr : 0 < r) {E : Set ℂ} (hE : E.Subsingleton) :
    IsConnected (ball c r \ E) := by
  set φ := OpenPartialHomeomorph.univBall (E := ℂ) c r
  have hs : φ.source = univ := OpenPartialHomeomorph.univBall_source c r
  have ht : φ.target = ball c r := OpenPartialHomeomorph.univBall_target c hr
  have himg : φ '' (φ ⁻¹' E)ᶜ = ball c r \ E := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨ht ▸ φ.map_source (hs ▸ mem_univ x), hx⟩
    · rintro ⟨hy, hyE⟩
      have hy' : y ∈ φ.target := ht.symm ▸ hy
      exact ⟨φ.symm y, by show φ (φ.symm y) ∉ E; rwa [φ.right_inv hy'], φ.right_inv hy'⟩
  have hsub : (φ ⁻¹' E).Subsingleton := fun x hx y hy =>
    φ.injOn (hs ▸ mem_univ x) (hs ▸ mem_univ y) (hE hx hy)
  rw [← himg]
  refine IsConnected.image ?_ _ (φ.continuousOn.mono (by rw [hs]; exact subset_univ _))
  exact hsub.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)

/-- **The complement of a thin closed set in a box is preconnected.** -/
theorem isPreconnected_box_diff {I : Set ℝ} (hI : IsPreconnected I) {c : ℂ} {r : ℝ} (hr : 0 < r)
    {E : Set (ℝ × ℂ)} (hEc : IsClosed E)
    (hE : ∀ a ∈ E, ∀ b ∈ E, a ∈ I ×ˢ ball c r → b ∈ I ×ˢ ball c r → a.1 = b.1 → a = b) :
    IsPreconnected ((I ×ˢ ball c r) \ E) := by
  have hslice : ∀ t ∈ I, IsConnected (ball c r \ {w | w ∈ ball c r ∧ (t, w) ∈ E}) := fun t ht =>
    isConnected_ball_diff hr fun w hw w' hw' =>
      congrArg Prod.snd (hE _ hw.2 _ hw'.2 ⟨ht, hw.1⟩ ⟨ht, hw'.1⟩ rfl)
  refine isPreconnected_of_forall_constant fun g hg => ?_
  have hconst : ∀ t ∈ I, ∀ w w', ((t, w) : ℝ × ℂ) ∈ (I ×ˢ ball c r) \ E →
      ((t, w') : ℝ × ℂ) ∈ (I ×ˢ ball c r) \ E → g (t, w) = g (t, w') := by
    intro t ht w w' hw hw'
    refine (hslice t ht).isPreconnected.constant (f := fun w => g (t, w)) ?_ ⟨hw.1.2, fun h => hw.2 h.2⟩
      ⟨hw'.1.2, fun h => hw'.2 h.2⟩
    exact hg.comp (by fun_prop) fun z hz => ⟨⟨ht, hz.1⟩, fun h => hz.2 ⟨hz.1, h⟩⟩
  -- the common value on each slice is locally constant in time
  have hex : ∀ t ∈ I, ∃ w, ((t, w) : ℝ × ℂ) ∈ (I ×ˢ ball c r) \ E := fun t ht => by
    obtain ⟨w, hw⟩ := (hslice t ht).nonempty
    exact ⟨w, ⟨ht, hw.1⟩, fun h => hw.2 ⟨hw.1, h⟩⟩
  rintro ⟨t, w⟩ hx ⟨t', w'⟩ hy
  have key := hI.induction₂' (fun s s' => ∀ v v', ((s, v) : ℝ × ℂ) ∈ (I ×ˢ ball c r) \ E →
      ((s', v') : ℝ × ℂ) ∈ (I ×ˢ ball c r) \ E → g (s, v) = g (s', v')) (fun s hs => ?_)
    (fun a b d _ hb _ h1 h2 v v' hv hv' => by
      obtain ⟨u, hu⟩ := hex b hb
      exact (h1 v u hv hu).trans (h2 u v' hu hv')) hx.1.1 hy.1.1
  · exact key w w' hx hy
  · obtain ⟨u, hu⟩ := hex s hs
    have hcu : ContinuousWithinAt (fun a : ℝ => ((a, u) : ℝ × ℂ)) I s := by fun_prop
    have hoff : ∀ᶠ a in 𝓝[I] s, ((a, u) : ℝ × ℂ) ∈ (I ×ˢ ball c r) \ E := by
      filter_upwards [hcu.eventually (hEc.isOpen_compl.mem_nhds hu.2), self_mem_nhdsWithin] with a h1 h2
      exact ⟨⟨h2, hu.1.2⟩, h1⟩
    have hgu : ∀ᶠ a in 𝓝[I] s, g (a, u) = g (s, u) := by
      have h1 : Tendsto (fun a : ℝ => ((a, u) : ℝ × ℂ)) (𝓝[I] s)
          (𝓝[(I ×ˢ ball c r) \ E] (s, u)) := tendsto_nhdsWithin_iff.2 ⟨hcu, hoff⟩
      exact ((hg _ hu).tendsto.comp h1).eventually (isOpen_discrete {g (s, u)} |>.mem_nhds rfl)
    filter_upwards [hoff, hgu, self_mem_nhdsWithin] with a h1 h2 ha
    refine ⟨fun v v' hv hv' => ?_, fun v v' hv hv' => ?_⟩
    · rw [hconst s hs v u hv hu, ← h2, hconst a ha u v' h1 hv']
    · rw [hconst a ha v u hv h1, h2, hconst s hs u v' hu hv']

/-- A thin set has empty interior in the box. -/
theorem exists_notMem_of_isOpen {E W : Set (ℝ × ℂ)} (hW : IsOpen W) (hWn : W.Nonempty)
    (hE : ∀ a ∈ E ∩ W, ∀ b ∈ E ∩ W, a.1 = b.1 → a = b) : ∃ a ∈ W, a ∉ E := by
  by_contra h
  push Not at h
  obtain ⟨⟨t, w⟩, hw⟩ := hWn
  have hc : Tendsto (fun s : ℝ => ((t, w + (s : ℂ)) : ℝ × ℂ)) (𝓝[≠] 0) (𝓝 (t, w)) := by
    have : Continuous fun s : ℝ => ((t, w + (s : ℂ)) : ℝ × ℂ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := ((hc.eventually (hW.mem_nhds hw)).and self_mem_nhdsWithin).exists
  have := congrArg Prod.snd (hE _ ⟨h _ hs, hs⟩ _ ⟨h _ hw, hw⟩ rfl)
  simp only [add_eq_left, Complex.ofReal_eq_zero] at this
  exact hs0 this

section Maps

variable {M : Type*} [TopologicalSpace M] {N : Type*} [TopologicalSpace N] {f : M → N}

/-- A set of points isolated in a set `F`, inside the source of a chart into a second countable space, is
countable. -/
theorem countable_of_isolated {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    (e : OpenPartialHomeomorph M Y) {S F : Set M} (hS : S ⊆ e.source) (hSF : S ⊆ F)
    (h : ∀ p ∈ S, ∃ O ∈ 𝓝 p, ∀ q ∈ O, q ∈ F → q = p) : S.Countable := by
  have hd : DiscreteTopology (e '' S) := by
    rw [discreteTopology_subtype_iff]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨O, hO, hOp⟩ := h p hp
    have h1 : e.symm ⁻¹' O ∈ 𝓝 (e p) := (e.continuousAt_symm (e.map_source (hS hp))).preimage_mem_nhds
      (by rwa [e.left_inv (hS hp)])
    rw [← disjoint_iff, Filter.disjoint_principal_right, mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨_, h1, ?_⟩
    rintro y ⟨hy, hne⟩ ⟨q, hq, rfl⟩
    refine hne ?_
    rw [mem_preimage, e.left_inv (hS hq)] at hy
    rw [hOp q hy (hSF hq)]; rfl
  have h2 : Countable (e '' S) := countable_of_Lindelof_of_discrete
  exact (countable_of_injective_of_countable_image (e.injOn.mono hS) h2)

/-- **Compact neighbourhoods with frontier off a locally countable fibre.** -/
theorem exists_compact_nhds_of_countable {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (e : OpenPartialHomeomorph M Y) {x : M} (hx : x ∈ e.source) {F O₁ : Set M} (hO₁ : O₁ ∈ 𝓝 x)
    (hF : (F ∩ (e.source ∩ O₁)).Countable) {O : Set M} (hO : O ∈ 𝓝 x) :
    ∃ B ⊆ O, IsCompact B ∧ B ∈ 𝓝 x ∧ ∀ p ∈ B, p ∈ F → p ∈ interior B := by
  have hxt := e.map_source hx
  have h1 : e.target ∩ e.symm ⁻¹' (O ∩ O₁) ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds hxt) ((e.continuousAt_symm hxt).preimage_mem_nhds
      (by rw [e.left_inv hx]; exact inter_mem hO hO₁))
  obtain ⟨ε₀, hε₀, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  have hc : ((fun p => dist (e p) (e x)) '' (F ∩ (e.source ∩ O₁))).Countable := hF.image _
  obtain ⟨ε, hεS, hε⟩ := (hc.dense_compl ℝ).inter_open_nonempty (Ioo 0 ε₀) isOpen_Ioo
    ⟨ε₀ / 2, by linarith, by linarith⟩ |>.imp fun _ h => h.symm
  have hsub : closedBall (e x) ε ⊆ closedBall (e x) ε₀ := closedBall_subset_closedBall hε.2.le
  have hball : e.symm '' ball (e x) ε ⊆ interior (e.symm '' closedBall (e x) ε) := by
    refine interior_maximal (image_mono ball_subset_closedBall) ?_
    exact e.symm.isOpen_image_of_subset_source isOpen_ball
      fun y hy => (hb (hsub (ball_subset_closedBall hy))).1
  refine ⟨e.symm '' closedBall (e x) ε, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact (hb (hsub hy)).2.1
  · exact (isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono fun y hy => (hb (hsub hy)).1)
  · refine mem_interior_iff_mem_nhds.1 (hball ⟨e x, mem_ball_self hε.1, e.left_inv hx⟩)
  · rintro _ ⟨y, hy, rfl⟩ hyF
    have hy' := hb (hsub hy)
    refine hball ⟨y, mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hy) fun h => hεS ⟨e.symm y, ⟨hyF, e.map_target hy'.1, hy'.2.2⟩, ?_⟩), rfl⟩
    show dist (e (e.symm y)) (e x) = ε
    rw [e.right_inv hy'.1, h]

/-- **A continuous map open off a closed set `Z` is open at `x` when `f(Z)` is thin near `f x`** and `x` has small
compact neighbourhoods whose frontier avoids the fibre of `f x`. -/
theorem nhds_le_map_of_thin (hf : Continuous f) {x : M} {χ : OpenPartialHomeomorph N (ℝ × ℂ)}
    (hy : f x ∈ χ.source) {O₀ : Set M} (hO₀ : O₀ ∈ 𝓝 x) {Z : Set M} (hZ : IsClosed Z) (hZd : Dense Zᶜ)
    (hop : ∀ p ∈ O₀, p ∉ Z → 𝓝 (f p) ≤ map f (𝓝 p))
    (hthin : ∀ p ∈ O₀, p ∈ Z → ∀ q ∈ O₀, q ∈ Z → (χ (f p)).1 = (χ (f q)).1 → χ (f p) = χ (f q))
    (hB : ∀ O ∈ 𝓝 x, ∃ B ⊆ O, IsCompact B ∧ B ∈ 𝓝 x ∧ ∀ p ∈ B, f p = f x → p ∈ interior B) :
    𝓝 (f x) ≤ map f (𝓝 x) := by
  intro A hA
  obtain ⟨B, hBO, hBc, hBx, hBf⟩ := hB _ (inter_mem (inter_mem hA hO₀)
    (hf.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds hy)))
  have hBχ : ∀ p ∈ B, f p ∈ χ.source := fun p hp => (hBO hp).2
  set F : M → ℝ × ℂ := fun p => χ (f p) with hFdef
  have hFc : ContinuousOn F B := χ.continuousOn.comp hf.continuousOn hBχ
  have hFat : ∀ p ∈ B, ContinuousAt F p := fun p hp =>
    (χ.continuousAt (hBχ p hp)).comp hf.continuousAt
  have hinj : ∀ p ∈ B, F p = F x → f p = f x := fun p hp h => χ.injOn (hBχ p hp) hy h
  have hxB : x ∈ B := mem_of_mem_nhds hBx
  -- the frontier part, and the image of the bad set
  have hK : IsClosed (F '' (B \ interior B)) :=
    ((hBc.diff isOpen_interior).image_of_continuousOn (hFc.mono sdiff_subset)).isClosed
  have hE : IsClosed (F '' (B ∩ Z)) :=
    ((hBc.inter_right hZ).image_of_continuousOn (hFc.mono inter_subset_left)).isClosed
  have hG : IsClosed (F '' B) := (hBc.image_of_continuousOn hFc).isClosed
  have hU : χ.target ∩ (F '' (B \ interior B))ᶜ ∈ 𝓝 (F x) := by
    refine inter_mem (χ.open_target.mem_nhds (χ.map_source hy)) (hK.isOpen_compl.mem_nhds ?_)
    rintro ⟨p, hp, h⟩
    exact hp.2 (hBf p hp.1 (hinj p hp.1 h))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  set U : Set (ℝ × ℂ) := ball (F x).1 ε ×ˢ ball (F x).2 ε with hUdef
  have hUb : U = ball (F x) ε := ball_prod_same _ _ _
  have hUo : IsOpen U := hUb ▸ isOpen_ball
  have hxU : F x ∈ U := hUb ▸ mem_ball_self hε
  have hUs : U ⊆ χ.target ∩ (F '' (B \ interior B))ᶜ := hUb ▸ hball
  have hEthin : ∀ a ∈ F '' (B ∩ Z), ∀ b ∈ F '' (B ∩ Z), a.1 = b.1 → a = b := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    exact hthin p (hBO hp.1).1.2 hp.2 q (hBO hq.1).1.2 hq.2 h
  have hpre : IsPreconnected (U \ F '' (B ∩ Z)) :=
    isPreconnected_box_diff (by rw [Real.ball_eq_Ioo]; exact isPreconnected_Ioo) hε hE
      fun a ha b hb _ _ => hEthin a ha b hb
  -- off the bad image, `F(B)` is a neighbourhood of each of its points in `U`
  have hopenF : ∀ p ∈ B, F p ∈ U → p ∉ Z → F '' B ∈ 𝓝 (F p) := by
    intro p hp hpU hpZ
    have hpi : p ∈ interior B := by
      by_contra h
      exact (hUs hpU).2 ⟨p, ⟨hp, h⟩, rfl⟩
    have h1 : f '' B ∈ 𝓝 (f p) :=
      hop p (hBO hp).1.2 hpZ (image_mem_map (mem_interior_iff_mem_nhds.1 hpi))
    have h2 : χ '' (f '' B) ∈ 𝓝 (χ (f p)) := by
      rw [← χ.map_nhds_eq (hBχ p hp)]; exact image_mem_map h1
    rwa [image_image] at h2
  have hsub : U \ F '' (B ∩ Z) ⊆ F '' B := by
    -- a point of `F(B)` off the bad image
    obtain ⟨p, hp, hpZ⟩ : ∃ p ∈ interior B ∩ F ⁻¹' U, p ∉ Z := by
      have h1 : interior (B ∩ F ⁻¹' U) ∈ 𝓝 x := by
        rw [interior_mem_nhds]
        exact inter_mem hBx ((hFat x hxB).preimage_mem_nhds (hUo.mem_nhds hxU))
      obtain ⟨p, hp, hpZ⟩ := hZd.inter_open_nonempty _ isOpen_interior ⟨x, mem_of_mem_nhds h1⟩
      exact ⟨p, ⟨interior_mono inter_subset_left hp, (interior_subset hp).2⟩, hpZ⟩
    have hpB := interior_subset hp.1
    obtain ⟨W, hW, hWo, hpW⟩ := _root_.mem_nhds_iff.1 (inter_mem (hopenF p hpB hp.2 hpZ) (hUo.mem_nhds hp.2))
    obtain ⟨a, haW, haE⟩ := exists_notMem_of_isOpen (E := F '' (B ∩ Z)) hWo ⟨_, hpW⟩
      fun a ha b hb => hEthin a ha.1 b hb.1
    refine hpre.subset_of_closure_inter_subset (u := interior (F '' B)) isOpen_interior
      ⟨a, ⟨(hW haW).2, haE⟩, interior_maximal (hW.trans inter_subset_left) hWo haW⟩ ?_
      |>.trans interior_subset
    rintro b ⟨hb, hbU, hbE⟩
    obtain ⟨q, hq, rfl⟩ := hG.closure_subset_iff.2 interior_subset hb
    exact mem_interior_iff_mem_nhds.2 (hopenF q hq hbU fun hqZ => hbE ⟨q, ⟨hq, hqZ⟩, rfl⟩)
  have hUG : U ⊆ F '' B := by
    intro a ha
    rw [← hG.closure_eq]
    refine mem_closure_iff.2 fun W hWo haW => ?_
    obtain ⟨b, hb, hbE⟩ := exists_notMem_of_isOpen (E := F '' (B ∩ Z)) (hWo.inter hUo) ⟨a, haW, ha⟩
      fun a ha b hb => hEthin a ha.1 b hb.1
    exact ⟨b, hb.1, hsub ⟨hb.2, hbE⟩⟩
  -- back to `N`
  have hfin : f '' B ∈ 𝓝 (f x) := by
    filter_upwards [χ.open_source.mem_nhds hy, (χ.continuousAt hy).preimage_mem_nhds (hUo.mem_nhds hxU)]
      with z hz hzU
    obtain ⟨p, hp, h⟩ := hUG hzU
    exact ⟨p, hp, χ.injOn (hBχ p hp) hz h⟩
  exact mem_of_superset hfin (image_subset_iff.2 fun p hp => (hBO hp).1.1)

end Maps

end BranchedOpen

end Causal
