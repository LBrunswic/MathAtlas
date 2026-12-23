import Lorentz.C0Curves
import Lorentz.CauchyNotions

/-!
# Sbierski's Cauchy hypersurfaces of a continuous Lorentzian metric

Target T-loc-c0-extension (`programme/roadmap.toml`; layer 3, model C0), part 2. Source: Sbierski, arXiv 1507.00601, § 2.2,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`: `schwdef:cauchy_hypersurface` (Definition 2.12, `:369–377`). No label is
marked in this file; OQ-114 asks whether this notion or ETT's is of record.

> Let $(M,g)$ be a time-oriented Lorentzian manifold with a continuous metric. (1) We call a smooth embedded hypersurface $\Sigma$ of
> $M$ a \emph{Cauchy hypersurface} in $(M,g)$ if, and only if, $\Sigma$ is met exactly once by every inextendible timelike curve.
> (2) We say that a Lorentzian manifold $(M,g)$ is \emph{globally hyperbolic} if, and only if, there exists a Cauchy hypersurface
> $\Sigma$ in $(M,g)$.

The declarations:

* `IsEmbeddedHypersurface F ι`: a smooth embedded hypersurface, the image of a smooth embedding `ι` of a manifold of dimension `dim M - 1`. Null
  tangent vectors are allowed.
* `TimeOrientation.IsMetOnce n S`: « met exactly once by every inextendible timelike curve », with the curves of Definitions 2.1, 2.2 and 2.10,
  and **exactly one time** `s` with `c(s) ∈ S`. `isMetOnce_iff_forall_timelike`: the past-directed curves can be counted too.
* **Def 2.12 (1)**: `TimeOrientation.IsCauchyHypersurface F ι`. **Def 2.12 (2)**: `TimeOrientation.HasCauchyHypersurface`.
* The package's notion: `isMetOnce_iff_isTimelikeCauchyOn`, for a set without isolated points and any continuous metric: `IsMetOnce` is
  `IsTimelikeCauchyOn`, which counts the inextendible timelike curves over any interval, bounded or not, and asks for exactly one **point**.
  So for a hypersurface « exactly once » has one meaning, whether times or points are counted (`isCauchyHypersurface_iff`).
* ETT's notion: `isCauchyHypersurface_of_isCauchySurface`, for a continuous metric: a smooth embedded hypersurface that is a Cauchy surface of ETT
  is one of Def 2.12. `isCauchyHypersurface_iff_isCauchySurface`: the converse for a smooth metric, globally hyperbolic in ETT's sense, and a
  **spacelike** hypersurface. `isCauchySurface_iff`: for any embedded hypersurface, what is missing is local acausality. Without « spacelike »
  the converse is false, for a smooth hypersurface: `Lorentz.sbierski_def_2_12_not_ett` (`C0Extension/Examples.lean`).

## Hypothesis checklist

| paper | here |
|---|---|
| continuous metric, time-oriented | ✓ carried |
| `Σ` a smooth embedded hypersurface | ✓ carried |
| inextendible timelike curves, future-directed, over an interval with ends `a < b` (Def 2.10) | ✓ carried, piecewise smooth |
| smooth, Hausdorff, second countable, dimension at least 2 (`:228`) | ⚠ weakened: not asked by the definition; the dimension is asked by the comparisons |

## SCOPE (disclosed)

* `HasCauchyHypersurface` takes the abstract manifold `Σ` in the universe of `M`, and its model space in the universe of the model of `M`.
* It is not proved that `HasCauchyHypersurface` implies global hyperbolicity in ETT's sense, nor the converse.
* `Σ` is not asked to be connected, nor closed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v w w'

/-! ## 1. Embedded hypersurfaces -/

section Hypersurface

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace F Sig] {ι : Sig → M}

variable (E F) in
/-- **`ι(Sig)` is a smooth embedded hypersurface of `M`**: `ι` is a smooth embedding of the manifold `Sig`, modelled on `F`, with
`dim Sig + 1 = dim M`. No condition on the metric. -/
structure IsEmbeddedHypersurface (ι : Sig → M) : Prop where
  smooth : IsManifold 𝓘(ℝ, F) ∞ Sig
  contMDiff : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι
  isEmbedding : IsEmbedding ι
  mfderiv_injective : ∀ x, Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x)
  finrank_add_one : finrank ℝ F + 1 = finrank ℝ E

/-- A hypersurface of a manifold of dimension at least two has no isolated point. -/
theorem IsEmbeddedHypersurface.preperfect (h : IsEmbeddedHypersurface E F ι) (hE : 2 ≤ finrank ℝ E) : Preperfect (range ι) := by
  have hF : 0 < finrank ℝ F := by have := h.finrank_add_one; omega
  haveI : Nontrivial F := Module.nontrivial_of_finrank_pos hF
  rintro _ ⟨x, rfl⟩
  refine accPt_iff_nhds.2 fun V hV ↦ ?_
  have h1 : ι ⁻¹' V ∈ 𝓝 x := h.isEmbedding.continuous.continuousAt hV
  let φ := chartAt F x
  have hx : x ∈ φ.source := mem_chart_source F x
  have h2 : φ.target ∩ φ.symm ⁻¹' (ι ⁻¹' V) ∈ 𝓝 (φ x) := inter_mem (φ.open_target.mem_nhds (φ.map_source hx))
    ((φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds (by rwa [φ.left_inv hx]))
  haveI : (𝓝[≠] (φ x)).NeBot := Module.punctured_nhds_neBot ℝ F (φ x)
  obtain ⟨y, hy, hne⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds h2 : _ ∈ 𝓝[≠] (φ x)) self_mem_nhdsWithin)
  refine ⟨ι (φ.symm y), ⟨hy.2, mem_range_self _⟩, fun h3 ↦ hne ?_⟩
  have h4 := h.isEmbedding.injective h3
  rw [mem_singleton_iff, ← h4, φ.right_inv hy.1]

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- An embedded spacelike hypersurface given by a smooth map is a smooth embedded hypersurface. -/
theorem Metric.IsSpacelikeHypersurface.isEmbeddedHypersurface {g : Metric E M} [IsManifold 𝓘(ℝ, F) ∞ Sig]
    (h : g.IsSpacelikeHypersurface F ι) (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) (hι' : IsEmbedding ι) : IsEmbeddedHypersurface E F ι :=
  ⟨inferInstance, hι, hι', h.mfderiv_injective, h.finrank_add_one⟩

end Hypersurface

/-! ## 2. Definition 2.12 -/

section Def

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M}

namespace TimeOrientation

/-- **`S` is met exactly once by every inextendible timelike curve** (Sbierski 1507.00601, Definition 2.12): for every future-directed
timelike curve `c`, piecewise of class C^n (`n = ∞` in the paper), over an interval `I` with ends `a < b`, inextendible in the sense of
Definition 2.10, there is exactly one time `s ∈ I` with `c(s) ∈ S`. -/
def IsMetOnce (τ : TimeOrientation g) (n : ℕ∞ω) (S : Set M) : Prop :=
  ∀ (a b : ℝ) (I : Set ℝ) (c : ℝ → M), IsEndInterval a b I → τ.IsFutureDirectedCurve n I c → Inextendible a b I c → ∃! s, s ∈ I ∧ c s ∈ S

/-- **Sbierski 1507.00601, Definition 2.12 (1)**: the smooth embedded hypersurface `ι(Sig)` is a **Cauchy hypersurface** of `(M, g)`. -/
structure IsCauchyHypersurface (τ : TimeOrientation g) (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type w'}
    [TopologicalSpace Sig] [ChartedSpace F Sig] (ι : Sig → M) : Prop where
  isEmbeddedHypersurface : IsEmbeddedHypersurface E F ι
  isMetOnce : τ.IsMetOnce ∞ (range ι)

/-- **Sbierski 1507.00601, Definition 2.12 (2)**: `(M, g)` is « globally hyperbolic » in the sense of the paper, that is, has a Cauchy
hypersurface. (`Causal.Causality.GloballyHyperbolic` is ETT's notion, which is O'Neill's.) -/
def HasCauchyHypersurface (τ : TimeOrientation g) : Prop :=
  ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (Sig : Type v) (_ : TopologicalSpace Sig) (_ : ChartedSpace F Sig)
    (ι : Sig → M), τ.IsCauchyHypersurface F ι

variable {τ : TimeOrientation g} {n : ℕ∞ω} {S : Set M} {I : Set ℝ} {c : ℝ → M}

/-- **The direction of the curves does not matter**: the past-directed inextendible timelike curves meet `S` exactly once too. -/
theorem isMetOnce_iff_forall_timelike (hn : n ≠ 0) : τ.IsMetOnce n S ↔ ∀ (a b : ℝ) (I : Set ℝ) (c : ℝ → M), IsEndInterval a b I →
    g.IsPiecewiseTimelikeCurve n I c → Inextendible a b I c → ∃! s, s ∈ I ∧ c s ∈ S := by
  refine ⟨fun h a b I c hI hc hin ↦ ?_, fun h a b I c hI hc hin ↦ h a b I c hI hc.1 hin⟩
  rcases isFutureDirectedCurve_or_isPastDirectedCurve τ hn hc with h1 | h1
  · exact h a b I c hI h1 hin
  · have h2 : τ.IsFutureDirectedCurve n (-I) fun t ↦ c (-t) :=
      (isPastDirectedCurve_neg_iff hn).1 (by simpa using h1)
    have h3 : Inextendible (-b) (-a) (-I) fun t ↦ c (-t) := by
      refine ⟨fun h4 ↦ hin.2 (futureExtendible_neg_iff.1 h4), fun h4 ↦ hin.1 ?_⟩
      have h5 := futureExtendible_neg_iff.2 h4
      simpa using h5
    obtain ⟨s, ⟨hs, hsS⟩, hu⟩ := h _ _ _ _ hI.neg h2 h3
    refine ⟨-s, ⟨hs, hsS⟩, fun t ht ↦ ?_⟩
    have := hu (-t) ⟨by simpa using ht.1, by simpa using ht.2⟩
    rw [← this, neg_neg]

/-! ## 3. Exactly one time, exactly one point -/

/-- **Surgery**: if `c(s) ≪ q ≪ c(t)`, an inextendible timelike curve `c` can be changed between the times `s` and `t` to pass through `q`. -/
theorem IsInextendibleTimelike.exists_through (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] (hc : τ.IsInextendibleTimelike n ⊤ I c) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) (hst : s < t) {q : M} (h1 : τ.causality.lt ⊤ (c s) q) (h2 : τ.causality.lt ⊤ q (c t)) :
    ∃ d : ℝ → M, τ.IsInextendibleTimelike n ⊤ I d ∧ c s ∈ d '' I ∧ q ∈ d '' I := by
  obtain ⟨m, hsm, hmt⟩ := exists_between hst
  obtain ⟨e₁, he₁, -, h1s, h1m⟩ := (causality_lt_iff_exists_curveOn_Icc hn hsm).1 h1
  obtain ⟨e₂, he₂, -, h2m, h2t⟩ := (causality_lt_iff_exists_curveOn_Icc hn hmt).1 h2
  have hIo := hc.ordConnected
  have hm : m ∈ I := hIo.out hs ht ⟨hsm.le, hmt.le⟩
  let d : ℝ → M := fun r ↦ if r ≤ s then c r else if r ≤ m then e₁ r else if r ≤ t then e₂ r else c r
  have d1 : EqOn d c (I ∩ Iic s) := fun r hr ↦ if_pos hr.2
  have d2 : EqOn d e₁ (Icc s m) := fun r hr ↦ by
    rcases hr.1.eq_or_lt with h | h
    · rw [← h]; exact (if_pos le_rfl).trans h1s.symm
    · simp [d, not_le.2 h, hr.2]
  have d3 : EqOn d e₂ (Icc m t) := fun r hr ↦ by
    rcases hr.1.eq_or_lt with h | h
    · rw [← h, d2 ⟨hsm.le, le_rfl⟩, h1m, h2m]
    · simp [d, not_le.2 h, not_le.2 (hsm.trans h), hr.2]
  have d4 : EqOn d c (I ∩ Ici t) := fun r hr ↦ by
    rcases (show t ≤ r from hr.2).eq_or_lt with h | h
    · rw [← h, d3 ⟨hmt.le, le_rfl⟩, h2t]
    · simp [d, not_le.2 h, not_le.2 (hmt.trans h), not_le.2 (hst.trans h)]
  have hcp := hc.toIsPiecewiseTimelike
  have p1 := (hcp.mono inter_subset_left (hIo.inter ordConnected_Iic)).congr d1
  have p4 := (hcp.mono inter_subset_left (hIo.inter ordConnected_Ici)).congr d4
  have q1 := p1.union (he₁.congr d2) ⟨⟨hs, self_mem_Iic⟩, fun _ h ↦ h.2⟩ (isLeast_Icc hsm.le)
  have q2 := q1.union (he₂.congr d3) (t₀ := m) ⟨.inr (right_mem_Icc.2 hsm.le), by
    rintro r (hr | hr); exacts [le_trans hr.2 hsm.le, hr.2]⟩ (isLeast_Icc hmt.le)
  have q3 := q2.union p4 (t₀ := t) ⟨.inr (right_mem_Icc.2 hmt.le), by
    rintro r ((hr | hr) | hr); exacts [le_trans hr.2 hst.le, hr.2.trans hmt.le, hr.2]⟩ ⟨⟨ht, self_mem_Ici⟩, fun _ h ↦ h.2⟩
  have hI : I ∩ Iic s ∪ Icc s m ∪ Icc m t ∪ I ∩ Ici t = I := by
    ext r
    constructor
    · rintro (((hr | hr) | hr) | hr)
      exacts [hr.1, hIo.out hs hm hr, hIo.out hm ht hr, hr.1]
    · intro hr
      rcases le_total r s with h | h
      · exact .inl (.inl (.inl ⟨hr, h⟩))
      rcases le_total r m with h' | h'
      · exact .inl (.inl (.inr ⟨h, h'⟩))
      rcases le_total r t with h'' | h''
      · exact .inl (.inr ⟨h', h''⟩)
      · exact .inr ⟨hr, h''⟩
  rw [hI] at q3
  refine ⟨d, ⟨q3, hc.nonempty, fun _ _ ↦ trivial, fun y hy hf ↦ hc.not_isFutureEnd y hy fun O hO ↦ ?_,
    fun y hy hf ↦ hc.not_isPastEnd y hy fun O hO ↦ ?_⟩, ⟨s, hs, d1 ⟨hs, self_mem_Iic⟩⟩, ⟨m, hm, (d3 ⟨le_rfl, hmt.le⟩).trans h2m⟩⟩
  · obtain ⟨r, hr, h⟩ := hf O hO
    refine ⟨max r t, by rcases max_choice r t with h | h <;> rw [h] <;> assumption, fun x hx hrx ↦ ?_⟩
    rw [← d4 ⟨hx, (le_max_right _ _).trans hrx⟩]
    exact h x hx ((le_max_left _ _).trans hrx)
  · obtain ⟨r, hr, h⟩ := hf O hO
    refine ⟨min r s, by rcases min_choice r s with h | h <;> rw [h] <;> assumption, fun x hx hrx ↦ ?_⟩
    rw [← d1 ⟨hx, hrx.trans (min_le_right _ _)⟩]
    exact h x hx (hrx.trans (min_le_left _ _))

/-- An inextendible timelike curve has no last time. -/
theorem IsInextendibleTimelike.exists_gt (hc : τ.IsInextendibleTimelike n ⊤ I c) {t : ℝ} (ht : t ∈ I) : ∃ r ∈ I, t < r := by
  by_contra h
  push Not at h
  exact hc.not_isFutureEnd (c t) trivial fun O hO ↦ ⟨t, ht, fun r hr hrt ↦ by rw [le_antisymm (h r hr) hrt]; exact mem_of_mem_nhds hO⟩

theorem IsInextendibleTimelike.exists_lt (hc : τ.IsInextendibleTimelike n ⊤ I c) {t : ℝ} (ht : t ∈ I) : ∃ r ∈ I, r < t := by
  by_contra h
  push Not at h
  exact hc.not_isPastEnd (c t) trivial fun O hO ↦ ⟨t, ht, fun r hr hrt ↦ by rw [le_antisymm hrt (h r hr)]; exact mem_of_mem_nhds hO⟩

/-- If every inextendible timelike curve meets `S`, a set without isolated points, in exactly one point, it does so at exactly one time: a
curve that comes back to `p ∈ S` could be changed to pass through another point of `S`, close to `p`. -/
theorem IsTimelikeCauchyOn.existsUnique_time (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] (hS : Preperfect S)
    (h : τ.IsTimelikeCauchyOn n ⊤ S) (hc : τ.IsInextendibleTimelike n ⊤ I c) : ∃! s, s ∈ I ∧ c s ∈ S := by
  obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, hu⟩ := h I c hc
  have key : ∀ s ∈ I, ∀ t ∈ I, c s ∈ S → c s = c t → ¬ s < t := by
    intro s hs t ht hsS hst hlt
    obtain ⟨r, hr, htr⟩ := hc.exists_gt ht
    have hlt' : ∀ {x y : ℝ}, x ∈ I → y ∈ I → x < y → τ.causality.lt ⊤ (c x) (c y) := hc.toIsPiecewiseTimelike.lt_of_lt hn hc.mapsTo
    have h1 : τ.causality.lt ⊤ (c s) (c s) := by
      have := hlt' hs ht hlt
      rwa [← hst] at this
    have h2 : τ.causality.lt ⊤ (c s) (c r) := hlt' hs hr (hlt.trans htr)
    obtain ⟨q, ⟨⟨hq1, hq2⟩, hqS⟩, hne⟩ := accPt_iff_nhds.1 (hS (c s) hsS) _
      (inter_mem ((τ.causality.isOpen_lt_right ⊤ (c s)).mem_nhds h1) ((τ.causality.dual.isOpen_lt_right ⊤ (c r)).mem_nhds h2))
    obtain ⟨d, hd, h3, h4⟩ := hc.exists_through hn hs hr (hlt.trans htr) hq1 hq2
    exact hne ((h I d hd).unique ⟨h4, hqS⟩ ⟨h3, hsS⟩)
  refine ⟨s, ⟨hs, hsS⟩, fun t ht ↦ ?_⟩
  have h1 : c t = c s := hu _ ⟨mem_image_of_mem c ht.1, ht.2⟩
  exact le_antisymm (not_lt.1 (key s hs t ht.1 hsS h1.symm)) (not_lt.1 (key t ht.1 s hs ht.2 h1))

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The chain rule for the velocity of a curve. -/
theorem velocityOn_comp_of_hasDerivWithinAt {φ : ℝ → ℝ} {J J' : Set ℝ} {k s : ℝ}
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c J (φ s)) (hφ : HasDerivWithinAt φ k J' s) (hJ : MapsTo φ J' J)
    (hs : UniqueDiffWithinAt ℝ J' s) :
    (Metric.velocityOn (E := E) (fun s ↦ c (φ s)) J' s : E) = k • (Metric.velocityOn (E := E) c J (φ s) : E) := by
  have h2 := HasMFDerivWithinAt.comp (f := φ) s hc.hasMFDerivWithinAt hφ.hasFDerivWithinAt.hasMFDerivWithinAt hJ
  refine Metric.velocityOn_of_hasMFDerivWithinAt hs (h2.congr_mfderiv ?_)
  ext
  let A : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c J (φ s)
  change A (ContinuousLinearMap.toSpanSingleton ℝ k (1 : ℝ)) = ContinuousLinearMap.toSpanSingleton ℝ (k • A 1) (1 : ℝ)
  rw [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul, one_smul, ← map_smul,
    smul_eq_mul, mul_one]

/-- A timelike segment, with the time changed by `arctan`. -/
theorem IsTimelikeSegment.comp_tan {n : ℕ∞} (hn : (n : ℕ∞ω) ≠ 0) {a b : ℝ} (hab : a < b) (h : τ.IsTimelikeSegment n c a b) :
    τ.IsTimelikeSegment n (fun s ↦ c (Real.tan s)) (Real.arctan a) (Real.arctan b) := by
  have hcos : ∀ s ∈ Icc (Real.arctan a) (Real.arctan b), 0 < Real.cos s := fun s hs ↦ Real.cos_pos_of_mem_Ioo
    ⟨(Real.neg_pi_div_two_lt_arctan a).trans_le hs.1, hs.2.trans_lt (Real.arctan_lt_pi_div_two b)⟩
  have hmaps : MapsTo Real.tan (Icc (Real.arctan a) (Real.arctan b)) (Icc a b) := fun s hs ↦ by
    have h1 : Real.arctan (Real.tan s) = s := Real.arctan_tan ((Real.neg_pi_div_two_lt_arctan a).trans_le hs.1)
      (hs.2.trans_lt (Real.arctan_lt_pi_div_two b))
    constructor <;> refine Real.arctan_strictMono.le_iff_le.1 ?_ <;> rw [h1]
    exacts [hs.1, hs.2]
  have hlt := Real.arctan_strictMono hab
  refine ⟨h.1.comp (contMDiffOn_iff_contDiffOn.2 fun s hs ↦
    (Real.contDiffAt_tan.2 (hcos s hs).ne').contDiffWithinAt) hmaps, fun s hs ↦ ?_⟩
  have h1 := velocityOn_comp_of_hasDerivWithinAt (E := E) ((h.1 _ (hmaps hs)).mdifferentiableWithinAt hn)
    (Real.hasDerivAt_tan (hcos s hs).ne').hasDerivWithinAt hmaps (uniqueDiffOn_Icc hlt s hs)
  exact (iff_of_eq (congrArg (fun a : E ↦ τ.IsFutureTimelike (x := c (Real.tan s)) a) h1)).2
    ((h.2 _ (hmaps hs)).smul (by have := hcos s hs; positivity))

/-- **Every inextendible timelike curve is one over a bounded open interval**, up to its parameter. -/
theorem IsInextendibleTimelike.exists_bounded {n : ℕ∞} (hn : (n : ℕ∞ω) ≠ 0) (hc : τ.IsInextendibleTimelike n ⊤ I c) :
    ∃ a b, a < b ∧ Real.arctan '' I = Ioo a b ∧ τ.IsFutureDirectedCurve n (Ioo a b) (fun s ↦ c (Real.tan s)) ∧
      Inextendible a b (Ioo a b) fun s ↦ c (Real.tan s) := by
  set J := Real.arctan '' I with hJ
  have hIo := hc.ordConnected
  have hJo : J.OrdConnected := by
    have : IsPreconnected J := hIo.isPreconnected.image _ Real.continuous_arctan.continuousOn
    exact this.ordConnected
  have hbdd : BddAbove J ∧ BddBelow J := ⟨⟨Real.pi / 2, by rintro _ ⟨t, -, rfl⟩; exact (Real.arctan_lt_pi_div_two t).le⟩,
    ⟨-(Real.pi / 2), by rintro _ ⟨t, -, rfl⟩; exact (Real.neg_pi_div_two_lt_arctan t).le⟩⟩
  have hne : J.Nonempty := hc.nonempty.image _
  have hgt : ∀ s ∈ J, s < sSup J := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨r, hr, htr⟩ := hc.exists_gt ht
    exact (Real.arctan_strictMono htr).trans_le (le_csSup hbdd.1 (mem_image_of_mem _ hr))
  have hlt : ∀ s ∈ J, sInf J < s := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨r, hr, htr⟩ := hc.exists_lt ht
    exact (csInf_le hbdd.2 (mem_image_of_mem _ hr)).trans_lt (Real.arctan_strictMono htr)
  have hJI : J = Ioo (sInf J) (sSup J) := by
    refine Subset.antisymm (fun s hs ↦ ⟨hlt s hs, hgt s hs⟩) fun s hs ↦ ?_
    obtain ⟨x, hx, hxs⟩ := exists_lt_of_csInf_lt hne hs.1
    obtain ⟨y, hy, hsy⟩ := exists_lt_of_lt_csSup hne hs.2
    exact hJo.out hx hy ⟨hxs.le, hsy.le⟩
  obtain ⟨s₀, hs₀⟩ := hne
  have hab : sInf J < sSup J := (hlt s₀ hs₀).trans (hgt s₀ hs₀)
  have hcomp : τ.IsPiecewiseTimelike n J fun s ↦ c (Real.tan s) := by
    refine ⟨hJo, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨r, hr, rfl⟩ hrt
      obtain ⟨a, ha, h1⟩ := hc.left t ht r hr (Real.arctan_strictMono.lt_iff_lt.1 hrt)
      exact ⟨Real.arctan a, ⟨Real.arctan_strictMono.monotone ha.1, Real.arctan_strictMono ha.2⟩, h1.comp_tan hn ha.2⟩
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨r, hr, rfl⟩ hrt
      obtain ⟨a, ha, h1⟩ := hc.right t ht r hr (Real.arctan_strictMono.lt_iff_lt.1 hrt)
      exact ⟨Real.arctan a, ⟨Real.arctan_strictMono ha.1, Real.arctan_strictMono.monotone ha.2⟩, h1.comp_tan hn ha.1⟩
  have hin : τ.IsInextendibleTimelike n ⊤ J fun s ↦ c (Real.tan s) := by
    refine ⟨hcomp, ⟨s₀, hs₀⟩, fun _ _ ↦ trivial, fun y hy hf ↦ hc.not_isFutureEnd y hy fun O hO ↦ ?_,
      fun y hy hf ↦ hc.not_isPastEnd y hy fun O hO ↦ ?_⟩ <;>
    · obtain ⟨_, ⟨t, ht, rfl⟩, h1⟩ := hf O hO
      refine ⟨t, ht, fun r hr hrt ↦ ?_⟩
      have := h1 _ (mem_image_of_mem _ hr) (Real.arctan_strictMono.monotone hrt)
      simpa only [Real.tan_arctan] using this
  rw [hJI] at hin
  obtain ⟨m, hm, hm'⟩ := exists_between hab
  obtain ⟨m', hm1, hm2⟩ := exists_between hm'
  have hfd : τ.IsFutureDirectedCurve n (Ioo (sInf J) (sSup J)) fun s ↦ c (Real.tan s) := (isFutureDirectedCurve_iff hn).2
    ⟨⟨m, ⟨hm, hm'⟩, m', ⟨hm.trans hm1, hm2⟩, hm1.ne⟩, hin.toIsPiecewiseTimelike⟩
  exact ⟨_, _, hab, hJI, hfd, (isInextendibleTimelike_iff hn ⟨hab, .inl rfl⟩ hfd).2 hin⟩

/-- **« Met exactly once » is the package's `IsTimelikeCauchyOn`**, for a set without isolated points and a continuous metric. -/
theorem isMetOnce_iff_isTimelikeCauchyOn {n : ℕ∞} (hn : (n : ℕ∞ω) ≠ 0) [IsManifold 𝓘(ℝ, E) n M] (hS : Preperfect S) :
    τ.IsMetOnce n S ↔ τ.IsTimelikeCauchyOn n ⊤ S := by
  constructor
  · intro h I c hc
    obtain ⟨a, b, hab, hI, h1, h2⟩ := hc.exists_bounded hn
    obtain ⟨s, ⟨hs, hsS⟩, hu⟩ := h a b _ _ ⟨hab, .inl rfl⟩ h1 h2
    obtain ⟨t, ht, rfl⟩ : s ∈ Real.arctan '' I := hI ▸ hs
    rw [Real.tan_arctan] at hsS
    refine ⟨c t, ⟨mem_image_of_mem c ht, hsS⟩, ?_⟩
    rintro _ ⟨⟨r, hr, rfl⟩, hrS⟩
    have h3 := hu (Real.arctan r) ⟨hI ▸ mem_image_of_mem _ hr, by rwa [Real.tan_arctan]⟩
    rw [Real.arctan_injective h3]
  · intro h a b I c hI hc hin
    exact h.existsUnique_time hn hS ((isInextendibleTimelike_iff hn hI hc).1 hin)

/-! ## 4. The comparisons for hypersurfaces -/

variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace F Sig] {ι : Sig → M}

section

variable [IsManifold 𝓘(ℝ, E) ∞ M] (hE : 2 ≤ finrank ℝ E)
include hE

/-- **The Cauchy hypersurfaces of Definition 2.12 are the smooth embedded hypersurfaces that are Cauchy surfaces of the timelike curves for the
package**, for a continuous metric, in dimension at least two. -/
theorem isCauchyHypersurface_iff :
    τ.IsCauchyHypersurface F ι ↔ IsEmbeddedHypersurface E F ι ∧ τ.IsTimelikeCauchyOn ∞ ⊤ (range ι) :=
  ⟨fun h ↦ ⟨h.1, (isMetOnce_iff_isTimelikeCauchyOn (n := ⊤) (by simp) (h.1.preperfect hE)).1 h.2⟩,
    fun h ↦ ⟨h.1, (isMetOnce_iff_isTimelikeCauchyOn (n := ⊤) (by simp) (h.1.preperfect hE)).2 h.2⟩⟩

/-- **A smooth embedded hypersurface that is a Cauchy surface of ETT is a Cauchy hypersurface of Definition 2.12**, for a continuous metric. -/
theorem isCauchyHypersurface_of_isCauchySurface (h : IsEmbeddedHypersurface E F ι) (hS : τ.causality.IsCauchySurface (range ι)) :
    τ.IsCauchyHypersurface F ι :=
  (isCauchyHypersurface_iff hE).2 ⟨h, isTimelikeCauchyOn_of_isCauchySurfaceOn (by simp) hS⟩

variable [T2Space M] [SecondCountableTopology M] (hg : g.IsCkMetric ∞) (hG : τ.causality.GloballyHyperbolic)
include hg hG

/-- **What separates Definition 2.12 from ETT**, for a smooth metric, globally hyperbolic in ETT's sense: a smooth embedded hypersurface is a
Cauchy surface of ETT if and only if it is a Cauchy hypersurface of Definition 2.12 and is locally acausal. -/
theorem isCauchySurface_iff (h : IsEmbeddedHypersurface E F ι) :
    τ.causality.IsCauchySurface (range ι) ↔ τ.IsCauchyHypersurface F ι ∧ τ.IsLocallyAcausal (range ι) := by
  haveI : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  rw [isCauchyHypersurface_iff hE, and_assoc, and_iff_right h]
  exact isCauchySurfaceOn_iff_isTimelikeCauchyOn_and_isLocallyAcausal (m := ⊤) (by simp) (n := ∞) (k := ∞) (by rfl) (by rfl) hg
    (W := ⊤) (subset_univ _) (Causal.Causality.globallyHyperbolicOn_top.2 hG)

/-- **For a spacelike hypersurface Definition 2.12 is ETT's notion**, for a smooth metric, globally hyperbolic in ETT's sense. -/
theorem isCauchyHypersurface_iff_isCauchySurface (h : IsEmbeddedHypersurface E F ι) (hs : g.IsSpacelikeHypersurface F ι) :
    τ.IsCauchyHypersurface F ι ↔ τ.causality.IsCauchySurface (range ι) := by
  haveI : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  haveI := h.smooth
  haveI : IsManifold 𝓘(ℝ, F) 1 Sig := .of_le (n := ∞) (by simp)
  rw [isCauchySurface_iff hE hg hG h, and_iff_left (hs.isLocallyAcausal h.isEmbedding τ)]

end

end TimeOrientation

end Def

end Lorentz
