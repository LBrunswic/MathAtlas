import Lorentz.Hypersurface.TimeLevel
import Lorentz.Hypersurface.TimelikeCauchy
import Lorentz.ExtendIsometry.Examples
import Causal.CorrespondingSpacelike

/-!
# The spacelike slice at a boundary point with (3.10)

Target T-loc-vacuum-slice (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). **No label is marked.**
Source: Sbierski, *On the existence of a maximal Cauchy development* (arXiv:1309.7591), proof of Thm 3.6,
`papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex:662–693`; the same choice is made in ERS (arXiv:1802.03020),
Thm 4.64, Step 4. Geometry only: no field equation, no morphism.

`U` is an open set of the globally hyperbolic `M`, `S ⊆ U` a Cauchy surface of both, and `p ∈ ∂U ∩ J⁺(S)` satisfies
(3.10): `J⁻(p) ∩ ∂U ∩ J⁺(S) ⊆ {p}`.

1. **For a causality `C`, an ambient open set `A` and a function `f`** (namespace `Causal.Causality`; no metric):
   `IsPastSeparation C V q f`, what is used of `τ_q`; `slabOutside`, the set `J⁻_A(q) ∩ Uᶜ ∩ J⁺_A(S)`;
   `IsPastSeparation.exists_level`: **`f` has a maximum on it at a point `r₀ ∈ ∂U`, and in `J⁺_A(S)` the level
   through `r₀` is in `closure U`, the points above it in `U`**; `IsPastSeparation.diff_subset`: (3.10) at the points
   of the level. `Metric.IsConvexNormal.isPastSeparation`: `τ_q` is such an `f`.
   `Metric.IsConvexNormal.exists_level_of_subset_Iplus`: ERS's Step 4, for a convex `V ⊆ I⁺(S)`.
2. `TimeOrientation.IsSlice`: the slice, field by field. `IsSlice.spacelike`: (3.10) at `r₀`, in the form of
   `Causal.Causality.spacelike_iff` and as ERS's `IsSpacelikeBoundaryPoint`. `IsSlice.exists_regularLevel`: **the
   slice is a spacelike hypersurface**, C^{m+1}. `exists_isSlice_of_causallyConvexIn`: the slice exists, from the
   causal facts alone.
3. `TimeOrientation.exists_isSlice`: **the slice exists, from the Cauchy surface**; `exists_isSlice_past`: the past
   form. `IsTimelikeCauchyOn.Jplus_diff_subset_Iplus`: `J⁺(S) ∖ S ⊆ I⁺(S)`.
4. Minkowski space, `U = {t < a}`, `S = {t = 0}`, where `∂U = {t = a}`: `minkowski_halfSpace_hypotheses` (every
   hypothesis holds) and `minkowski_exists_isSlice`; `minkowski_compactSlabs`.

## Hypothesis checklist

| target | here |
|---|---|
| `M` globally hyperbolic | ✓ carried, ETT's `GloballyHyperbolic`; Hausdorff, finite-dimensional |
| `g` of class C² | ✓ `m = 1`, `n = 2`, `k = 3`: C^n metric, C^k manifold, `m + 1 ≤ n`, `n + 1 ≤ k` |
| `U` globally hyperbolic with Cauchy surface `S` | ⚠ added: `S` is a Cauchy surface of `M` too, as in both papers (`M` is a development of the same data). ⚠ weakened: Cauchy for the inextendible timelike curves piecewise C^m (`IsTimelikeCauchyOn`); ETT's Cauchy surfaces are (`isTimelikeCauchyOn_of_isCauchySurfaceOn`). `exists_isSlice_of_causallyConvexIn` names no Cauchy surface: `U` causally convex, `J⁺(S)` a neighbourhood of the points of `J⁺(S) ∖ S`. That `U` is globally hyperbolic is not used |
| `p ∈ ∂U ∩ J⁺(S)` with (3.10) | ✓ carried, `⊆ {p}` |
| (added) compact slabs | ⚠ added: `Causal.Causality.CompactSlabs ⊤ S`, O'Neill Ch. 14, used by the paper at l. 657; T-abs-compact-slabs proves it for ETT's Cauchy surfaces, on a second countable `M`; `IsTimelikeCauchyOn.compactSlabs` (`Lorentz.SmoothCausal.TimelikeSlabs`) for a surface that is only `IsTimelikeCauchyOn`; without the hypothesis, `exists_isSlice_of_isTimelikeCauchyOn`, for a connected `M`. Only the half `J⁻(x) ∩ J⁺(S)` is used (the other half in the past form) |

## SCOPE (disclosed)

* `V` is convex and `W ⊆ V` is causally convex in `M`; `W` itself is not said to be convex, and is not in the paper.
* `τ_q` is the separation in `V`. That it is the supremum over the curves of `M` on `W` (l. 666–674) is not stated.
* The hypersurface is the part of the level in `I⁺(S) ∩ W`, as in the paper. `mem_closure`, `mem_of_lt` and
  `diff_subset` hold on `J⁺(S) ∩ W`, which adds points of `S` only.
* The restart on the slice is in `Lorentz/VacuumRestart/`. The enlargement of `U` with the Cauchy surface `S` is
  `causality_slice_future` and `IsTimelikeCauchyOn.slice_future` (`Lorentz/SmoothCausal/`).
* Part 1 uses no metric. It is here because the pinned lean-causal does not move during this wave; it can move there
  unchanged.

## What the source leaves unsaid

* l. 682: a maximum at `r₀` outside `closure U` is excluded by moving `r₀` a little to the past « staying in
  `W ∩ Uᶜ` ». One must also stay in `J⁺(S)`. This holds since `r₀ ∉ U ⊇ S` and `J⁺(S) ∖ S ⊆ I⁺(S)`, which is open: here
  the Cauchy property of `S` is used (`IsTimelikeCauchyOn.Jplus_diff_subset_Iplus`). ERS take `W ⊆ I⁺(S)`.
* l. 670–674: formula (GivenByExp) needs `q ∈ W`. Lemma 3.11 does not say it; it follows, since `q` is itself in
  `J⁻(q) ∩ Uᶜ ∩ J⁺(S)`, by the causal convexity of `U`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

/-! ## 1. The choice of the level, for a causality and an open set -/

namespace Causal.Causality

universe u

variable {M : Type u} [TopologicalSpace M] {C : Causality M} {A V : Opens M} {U S : Set M} {q r r₀ : M}
  {f : M → ℝ}

/-- `f` **behaves on `V` as the time separation to `q`**: continuous, positive exactly on `I⁻_V(q)`, and
strictly decreasing there along `≤_V` and along `≪_V`. -/
structure IsPastSeparation (C : Causality M) (V : Opens M) (q : M) (f : M → ℝ) : Prop where
  continuousOn : ContinuousOn f V
  pos_iff : ∀ r, 0 < f r ↔ C.lt V r q
  lt_of_le : ∀ ⦃r r'⦄, C.le V r r' → C.lt V r' q → r ≠ r' → f r' < f r
  lt_of_lt : ∀ ⦃r r'⦄, C.lt V r r' → C.lt V r' q → f r' < f r

/-- **The points of the slab outside `U` below `q`**, `J⁻_A(q) ∩ Uᶜ ∩ J⁺_A(S)`: the set of Sbierski's
Lemma 3.11. -/
def slabOutside (C : Causality M) (A : Opens M) (U S : Set M) (q : M) : Set M :=
  C.Jminus A {q} ∩ Uᶜ ∩ C.Jplus A S

theorem mem_slabOutside : r ∈ C.slabOutside A U S q ↔ C.le A r q ∧ r ∉ U ∧ r ∈ C.Jplus A S := by
  simp [slabOutside, and_assoc]

namespace IsPastSeparation

/-- **A point of `J⁺_A(S)` outside `U` where `f` is at least its maximum on the slab outside `U` is in
`closure U`**: otherwise a little to its past `f` would be larger, still in `J⁺_A(S)` and outside `U`. -/
theorem mem_closure (hf : C.IsPastSeparation V q f) (hP : C.ChronalPastNeighbours) (hVA : V ≤ A)
    (hSU : S ⊆ U) (hsep : ∀ y ∈ V, y ∈ C.Jplus A S \ S → C.Jplus A S ∈ 𝓝 y)
    (hmax : ∀ x ∈ C.slabOutside A U S q, f x ≤ f r₀) (hrU : r ∉ U) (hrS : r ∈ C.Jplus A S)
    (hpos : 0 < f r) (hle : f r₀ ≤ f r) : r ∈ closure U := by
  by_contra hn
  have hrq : C.lt V r q := (hf.pos_iff r).1 hpos
  have hN : (closure U)ᶜ ∩ C.Jplus A S ∩ V ∈ 𝓝 r :=
    inter_mem (inter_mem (isClosed_closure.isOpen_compl.mem_nhds hn)
      (hsep r (C.lt_mem_left hrq) ⟨hrS, fun h ↦ hrU (hSU h)⟩)) (V.isOpen.mem_nhds (C.lt_mem_left hrq))
  obtain ⟨r₁, h1, h2⟩ := hP ⟨interior _, isOpen_interior⟩ r (mem_interior_iff_mem_nhds.2 hN)
  have h2 : C.lt ⟨_, isOpen_interior⟩ r₁ r := h2
  obtain ⟨⟨h3, h4⟩, -⟩ := interior_subset h1
  have h5 : C.lt V r₁ r := C.lt_mono (fun _ hx ↦ (interior_subset hx).2) h2
  have h6 := hf.lt_of_lt h5 hrq
  exact absurd (hmax r₁ (mem_slabOutside.2 ⟨C.le_mono hVA (C.le_of_lt (C.lt_trans h5 hrq)),
    fun h ↦ h3 (subset_closure h), h4⟩)) (not_le.2 (hle.trans_lt h6))

/-- **The choice of the level** (Sbierski, Thm 3.6, l. 681–691; ERS, Thm 4.64, Step 4). `K = J⁻_A(q) ∩ Uᶜ ∩
J⁺_A(S)` is compact, lies in `V`, and contains a point `p ≪_V q`; `S ⊆ U`; `J⁺_A(S)` is a neighbourhood of its points in
`V ∖ S`; `C` has chronal past neighbours. Then the separation has a maximum `f r₀ > 0`
on `K`, at a point `r₀` of the frontier of `U`; in `J⁺_A(S)` the level `{f = f r₀}` is in `closure U`, and the
points above the level are in `U`. -/
theorem exists_level (hf : C.IsPastSeparation V q f) (hP : C.ChronalPastNeighbours) (hVA : V ≤ A)
    (hSU : S ⊆ U) (hsep : ∀ y ∈ V, y ∈ C.Jplus A S \ S → C.Jplus A S ∈ 𝓝 y)
    (hK : IsCompact (C.slabOutside A U S q)) (hKV : C.slabOutside A U S q ⊆ V) {p : M}
    (hpU : p ∉ U) (hpS : p ∈ C.Jplus A S) (hpq : C.lt V p q) :
    ∃ r₀ ∈ C.slabOutside A U S q, r₀ ∈ frontier U ∧ 0 < f r₀ ∧
      (∀ x ∈ C.slabOutside A U S q, f x ≤ f r₀) ∧
      (∀ r ∈ C.Jplus A S, f r = f r₀ → r ∈ closure U) ∧
      ∀ r ∈ C.Jplus A S, f r₀ < f r → r ∈ U := by
  have hpK : p ∈ C.slabOutside A U S q :=
    mem_slabOutside.2 ⟨C.le_mono hVA (C.le_of_lt hpq), hpU, hpS⟩
  obtain ⟨r₀, h1, h2⟩ := hK.exists_isMaxOn ⟨p, hpK⟩ (hf.continuousOn.mono hKV)
  have hmax : ∀ x ∈ C.slabOutside A U S q, f x ≤ f r₀ := fun x hx ↦ h2 hx
  have h3 : 0 < f r₀ := ((hf.pos_iff p).2 hpq).trans_le (hmax p hpK)
  obtain ⟨-, h4, h5⟩ := mem_slabOutside.1 h1
  refine ⟨r₀, h1, ⟨hf.mem_closure hP hVA hSU hsep hmax h4 h5 h3 le_rfl, fun h ↦ h4 (interior_subset h)⟩,
    h3, hmax, fun r hr he ↦ ?_, fun r hr hlt ↦ ?_⟩
  · by_cases hrU : r ∈ U
    · exact subset_closure hrU
    · exact hf.mem_closure hP hVA hSU hsep hmax hrU hr (h3.trans_eq he.symm) he.ge
  · by_contra hrU
    exact absurd (hmax r (mem_slabOutside.2 ⟨C.le_mono hVA (C.le_of_lt ((hf.pos_iff r).1 (h3.trans hlt))),
      hrU, hr⟩)) (not_le.2 hlt)

/-- **ETT's form of (3.10) at every point of the level**: `J⁺_A(S) ∩ J⁻_A(r) ∖ {r} ⊆ U`, if `≤_A` is `≤_V`
between the points of a set `W` that contains the slab outside `U` below `q`. -/
theorem diff_subset (hf : C.IsPastSeparation V q f) (hVA : V ≤ A) {W : Set M}
    (hKW : C.slabOutside A U S q ⊆ W) (hW : ∀ x ∈ W, ∀ y ∈ W, C.le A x y → C.le V x y)
    (hmax : ∀ x ∈ C.slabOutside A U S q, f x ≤ f r₀) (hrW : r ∈ W) (hpos : 0 < f r) (hle : f r₀ ≤ f r) :
    (C.Jplus A S ∩ C.Jminus A {r}) \ {r} ⊆ U := by
  rintro x ⟨⟨hxS, hxr⟩, hne⟩
  by_contra hxU
  have hxr : C.le A x r := Precausality.mem_Jminus_singleton.1 hxr
  have hrq := (hf.pos_iff r).1 hpos
  have hxK : x ∈ C.slabOutside A U S q :=
    mem_slabOutside.2 ⟨C.le_trans hxr (C.le_mono hVA (C.le_of_lt hrq)), hxU, hxS⟩
  exact absurd (hmax x hxK) (not_le.2 (hle.trans_lt
    (hf.lt_of_le (hW x (hKW hxK) r hrW hxr) hrq hne)))

/-- The levels `{f = c}`, `c > 0`, are acausal in `V`. -/
theorem isAcausalOn (hf : C.IsPastSeparation V q f) {c : ℝ} (hc : 0 < c) :
    C.IsAcausalOn V {r | f r = c} := by
  intro x hx y hy hxy
  by_contra hne
  exact (hf.lt_of_le hxy ((hf.pos_iff y).1 (hc.trans_eq (Eq.symm hy))) hne).ne (Eq.trans hy (Eq.symm hx))

end IsPastSeparation

/-- ETT's form of (3.10) gives Sbierski's, and ERS's `IsSpacelikeBoundaryPoint`, at a frontier point of the open
set `U` that is in `J⁺_A(S)`. `U` is not asked to be causally convex; `spacelike_iff` is the equivalence, for `U` causally convex. -/
theorem isSpacelikeBoundaryPoint_of_diff_subset (hU : IsOpen U)
    (h : (C.Jplus A S ∩ C.Jminus A {r}) \ {r} ⊆ U) (hr : r ∈ frontier U) (hrS : r ∈ C.Jplus A S) :
    C.Jminus A {r} ∩ frontier U ∩ C.Jplus A S ⊆ {r} ∧ C.IsSpacelikeBoundaryPoint A S (frontier U) r := by
  have h1 : C.Jminus A {r} ∩ frontier U ∩ C.Jplus A S ⊆ {r} := by
    rintro x ⟨⟨hx1, hx2⟩, hx3⟩
    by_contra hne
    rw [hU.frontier_eq] at hx2
    exact hx2.2 (h ⟨⟨hx3, hx1⟩, hne⟩)
  refine ⟨h1, .inl (h1.antisymm ?_)⟩
  rintro _ rfl
  exact ⟨⟨Precausality.mem_Jminus_singleton.2 (C.le_refl (C.le_mem_right hrS.choose_spec.2)), hr⟩, hrS⟩

/-- `J⁺(S) ∖ S ⊆ I⁺(S)`, when `J⁺(S)` is a neighbourhood of the points of `J⁺(S) ∖ S`. -/
theorem Jplus_diff_subset_Iplus (hPU : C.PushUp) (hP : C.ChronalPastNeighbours)
    (hsep : ∀ y ∈ C.Jplus ⊤ S \ S, C.Jplus ⊤ S ∈ 𝓝 y) : C.Jplus ⊤ S \ S ⊆ C.Iplus ⊤ S := by
  intro y hy
  obtain ⟨z, h1, h2⟩ := hP ⟨interior _, isOpen_interior⟩ y (mem_interior_iff_mem_nhds.2 (hsep y hy))
  have h2 : C.lt ⟨_, isOpen_interior⟩ z y := h2
  obtain ⟨s, hs, hsz⟩ := interior_subset h1
  exact ⟨s, hs, (pushUp_iff.1 hPU ⊤).2 hsz (C.lt_mono le_top h2)⟩

end Causal.Causality

namespace Lorentz

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M}

/-- **The time separation of a convex set is a past separation** in the sense of part 1. -/
theorem Metric.IsConvexNormal.isPastSeparation [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M]
    {τ : TimeOrientation g} {m : ℕ∞ω} (hm : m ≠ 0) {V : Opens M} {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x}
    (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) {q : M} (hq : q ∈ V) :
    τ.causality.IsPastSeparation V q (τ.pastTimeSep V w q) where
  continuousOn := h.continuousOn_pastTimeSep hm hg hq
  pos_iff _ := h.pastTimeSep_pos_iff hm hg
  lt_of_le _ _ h1 h2 hne := h.pastTimeSep_lt_of_le hm hg h1 h2 hne
  lt_of_lt r r' h1 h2 := h.pastTimeSep_lt_of_le hm hg (τ.causality.le_of_lt h1) h2 (by
    rintro rfl
    have h5 := (h.isFutureTimelike_of_lt hm hg h1).1
    rw [h.self (τ.causality.lt_mem_left h1)] at h5
    exact h5.isCausalVector.1 rfl)

/-- **ERS, Thm 4.64, Step 4**: `V ⊆ I⁺(S)` is convex, `K = J⁻(q) ∩ Uᶜ ∩ J⁺(S)` is compact and in `V`, and `p ∈ V ∖ U` is
`≪_V q`. Then `τ_q` is maximal on `K` at a point `r₀ ∈ ∂U`, and the whole level set `{τ_q = τ_q(r₀)}` is in `closure U`.
Neither `U` nor `V` is asked to be causally convex, and `S` is any subset of `U`. (`M` is their `U₁`.)
That the level is a spacelike hypersurface is not in this statement: it is `tauLevel_isSpacelikeHypersurface`. -/
theorem Metric.IsConvexNormal.exists_level_of_subset_Iplus [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M]
    {τ : TimeOrientation g} {m : ℕ∞ω} (hm : m ≠ 0) {V : Opens M} {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x}
    (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) {U S : Set M} (hSU : S ⊆ U)
    (hVS : (V : Set M) ⊆ τ.causality.Iplus ⊤ S) {p q : M}
    (hK : IsCompact (τ.causality.Jminus ⊤ {q} ∩ Uᶜ ∩ τ.causality.Jplus ⊤ S))
    (hKV : τ.causality.Jminus ⊤ {q} ∩ Uᶜ ∩ τ.causality.Jplus ⊤ S ⊆ V) (hpU : p ∉ U)
    (hpq : τ.causality.lt V p q) :
    ∃ r₀ ∈ V, r₀ ∈ frontier U ∧ 0 < τ.pastTimeSep V w q r₀ ∧
      (∀ x ∈ τ.causality.Jminus ⊤ {q} ∩ Uᶜ ∩ τ.causality.Jplus ⊤ S,
        τ.pastTimeSep V w q x ≤ τ.pastTimeSep V w q r₀) ∧
      {r | τ.pastTimeSep V w q r = τ.pastTimeSep V w q r₀} ⊆ closure U := by
  have hVJ := hVS.trans Causal.Causality.Iplus_subset_Jplus
  obtain ⟨r₀, h1, h2, h3, h4, h5, -⟩ := (h.isPastSeparation (τ := τ) hm hg
    (τ.causality.lt_mem_right hpq)).exists_level τ.causality_chronalPastNeighbours le_top hSU
    (fun y hy _ ↦ mem_of_superset (V.isOpen.mem_nhds hy) hVJ) hK hKV hpU
    (hVJ (τ.causality.lt_mem_left hpq)) hpq
  exact ⟨r₀, hKV h1, h2, h3, h4, fun r hr ↦ h5 r (hVJ (τ.causality.lt_mem_left
    (TimeOrientation.lt_of_pastTimeSep_pos (h3.trans_eq (Eq.symm hr))))) hr⟩

/-! ## 2. The slice -/

namespace TimeOrientation

/-- **`{r ∈ W | r ∈ I⁺(S), τ_q(r) = c}` is a spacelike slice** of the open set `U`, near the point `p`, in the
sense of Sbierski's proof of Thm 3.6. The set `V` is convex, `W ⊆ V` causally convex in `M`, `p ≪ q`, both in `W`, and
`r₀` is a point of the slice on `∂U`. -/
structure IsSlice (τ : TimeOrientation g) (m : ℕ∞ω) (S : Set M) (U W V : Opens M)
    (w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x) (p q r₀ : M) (c : ℝ) : Prop where
  convex : g.IsConvexNormal m V w
  isCompact_closure : IsCompact (closure (W : Set M))
  closure_subset : closure (W : Set M) ⊆ V
  causallyConvexIn : τ.causality.CausallyConvexIn (W : Set M) ⊤
  mem : p ∈ W
  mem' : q ∈ W
  lt : τ.causality.lt V p q
  /-- Lemma 3.11. -/
  slab_subset : τ.causality.Jminus ⊤ {q} ∩ (U : Set M)ᶜ ∩ τ.causality.Jplus ⊤ S ⊆ W
  pos : 0 < c
  /-- The slice meets the frontier of `U`, at `r₀`. -/
  point_mem : r₀ ∈ W
  point_mem_frontier : r₀ ∈ frontier (U : Set M)
  point_mem_Iplus : r₀ ∈ τ.causality.Iplus ⊤ S
  point_eq : τ.pastTimeSep V w q r₀ = c
  /-- In `J⁺(S)` the level set is in `closure U`. -/
  mem_closure : ∀ r ∈ W, r ∈ τ.causality.Jplus ⊤ S → τ.pastTimeSep V w q r = c → r ∈ closure (U : Set M)
  /-- In `J⁺(S)` the points of `W` farther from `q` than the level are in `U`. -/
  mem_of_lt : ∀ r ∈ W, r ∈ τ.causality.Jplus ⊤ S → c < τ.pastTimeSep V w q r → r ∈ U
  /-- (3.10) in ETT's form, at every point of the level in `J⁺(S)`. -/
  diff_subset : ∀ r ∈ W, r ∈ τ.causality.Jplus ⊤ S → τ.pastTimeSep V w q r = c →
    (τ.causality.Jplus ⊤ S ∩ τ.causality.Jminus ⊤ {r}) \ {r} ⊆ U
  /-- No two points of the level in `W` are causally related in `M`. -/
  isAcausal : τ.causality.IsAcausal {r | r ∈ W ∧ τ.pastTimeSep V w q r = c}

/-- **The point `r₀` satisfies (3.10) again**, in Sbierski's form (the one of `Causal.Causality.spacelike_iff` and
`exists_lt_Jminus_compl_subset`) and in ERS's. -/
theorem IsSlice.spacelike {τ : TimeOrientation g} {m : ℕ∞ω} {S : Set M} {U W V : Opens M}
    {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x} {p q r₀ : M} {c : ℝ} (h : τ.IsSlice m S U W V w p q r₀ c) :
    τ.causality.Jminus ⊤ {r₀} ∩ frontier (U : Set M) ∩ τ.causality.Jplus ⊤ S ⊆ {r₀} ∧
      τ.causality.IsSpacelikeBoundaryPoint ⊤ S (frontier (U : Set M)) r₀ :=
  have h1 := Causal.Causality.Iplus_subset_Jplus h.point_mem_Iplus
  Causal.Causality.isSpacelikeBoundaryPoint_of_diff_subset U.isOpen
    (h.diff_subset r₀ h.point_mem h1 h.point_eq) h.point_mem_frontier h1

variable {τ : TimeOrientation g} [FiniteDimensional ℝ E] [T2Space M]
  {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k M] (hg : g.IsCkMetric n) {U : Opens M} {S : Set M}
include hm hmn hk hg

/-- **The level set of a slice is a spacelike hypersurface**, of class C^{m+1}: C² for a C² metric. -/
theorem IsSlice.exists_regularLevel [IsManifold 𝓘(ℝ, E) ((m : ℕ∞ω) + 1) M]
    {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (hK : finrank ℝ K + 1 = finrank ℝ E) {W V : Opens M}
    {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x} {p q r₀ : M} {c : ℝ} (h : τ.IsSlice m S U W V w p q r₀ c) :
    ∃ R : RegularLevel E M K ((m : ℕ∞ω) + 1),
      range R.val = {r | r ∈ W ∧ r ∈ τ.causality.Iplus ⊤ S ∧ τ.pastTimeSep V w q r = c} ∧
      g.IsSpacelikeHypersurface K R.val := by
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  have hg2 := hg.of_le (two_le_of_succ_le hm hmn)
  let P : Opens M := ⟨{r | τ.causality.lt V r q} ∩ (W ∩ τ.causality.Iplus ⊤ S),
    (τ.isOpen_setOf_lt V q).inter (W.isOpen.inter Causal.Causality.isOpen_Iplus)⟩
  have hgrad : ∀ x ∈ P, τ.pastTimeSep V w q x = c →
      ∃ v, g.IsTimelike v ∧ g.HasGradient (τ.pastTimeSep V w q) x v := fun x hx _ ↦
    ⟨_, (h.convex.isFutureTimelike_gradient hm0 hg2 hx.1).1, fun v ↦
      (h.convex.mfderiv_pastTimeSep_eq_val hm0 hg2 hx.1 v).symm⟩
  let R : RegularLevel E M K ((m : ℕ∞ω) + 1) := .ofTimelikeGradient g P (τ.pastTimeSep V w q) c
    (by simp) hK ((h.convex.contMDiffOn_succ_pastTimeSep hm0 hg2 (hg.of_le (le_self_add.trans hmn))
      le_rfl q).mono fun _ hx ↦ hx.1) hgrad
  refine ⟨R, ?_, R.isSpacelikeHypersurface g hgrad⟩
  rw [R.range_val]
  ext r
  exact ⟨fun hr ↦ ⟨hr.1.2.1, hr.1.2.2, hr.2⟩, fun hr ↦ ⟨⟨(h.convex.pastTimeSep_pos_iff hm0 hg2).1
    (h.pos.trans_eq hr.2.2.symm), hr.1, hr.2.1⟩, hr.2.2⟩⟩

/-- **The spacelike slice, from the causal facts.** `M` globally hyperbolic, `S ⊆ U`, `U` causally convex, `J⁺(S)`
a neighbourhood of the points of `J⁺(S) ∖ S`, compact slabs. At a point `p ∈ ∂U ∩ J⁺(S)` with (3.10), in every
neighbourhood `O` of `p`, there is a slice through a point `r₀` of `∂U`. -/
theorem exists_isSlice_of_causallyConvexIn (hG : τ.causality.GloballyHyperbolic) (hSU : S ⊆ U)
    (hcv : τ.causality.CausallyConvexIn (U : Set M) ⊤)
    (hsep : ∀ y ∈ τ.causality.Jplus ⊤ S \ S, τ.causality.Jplus ⊤ S ∈ 𝓝 y)
    (hK : τ.causality.CompactSlabs ⊤ S) {p : M} (hp : p ∈ frontier (U : Set M))
    (hpS : p ∈ τ.causality.Jplus ⊤ S)
    (h310 : τ.causality.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jplus ⊤ S ⊆ {p})
    {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ (V W : Opens M) (w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x) (q r₀ : M) (c : ℝ),
      closure (V : Set M) ⊆ O ∧ τ.IsSlice m S U W V w p q r₀ c := by
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  haveI : FirstCountableTopology M := ⟨fun x ↦ by
    rw [← (chartAt E x).symm_map_nhds_eq (mem_chart_source E x)]; infer_instance⟩
  haveI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  have hn2 := two_le_of_succ_le hm hmn
  have hg2 := hg.of_le hn2
  obtain ⟨-, hPU, -, hopen⟩ := Metric.IsCkMetric.causality_pushUp τ (by norm_num) hg2
  have hP := τ.causality_chronalPastNeighbours
  have hpU : p ∉ U := fun h ↦ by rw [U.isOpen.frontier_eq] at hp; exact hp.2 h
  obtain ⟨V, hpV, -, hVO, -, ⟨w, hV⟩, -⟩ :=
    Metric.exists_isConvexNormal_globallyHyperbolic hm hmn hk hg τ p hO
  -- the causally convex `W`
  obtain ⟨N, hN, hNV, hNc⟩ := local_compact_nhds (V.isOpen.mem_nhds hpV)
  obtain ⟨W, hpW, hWN, hWc⟩ := hG.stronglyCausalOpen τ.causality_tarentin hopen p N hN
  have hWcl : closure (W : Set M) ⊆ N := closure_minimal hWN hNc.isClosed
  have hWV : W ≤ V := hWN.trans hNV
  -- Lemma 3.11
  obtain ⟨q, hpq, hKW⟩ := Causal.Causality.exists_lt_Jminus_compl_subset hcv hSU
    (τ.causality_chronalNeighbours.mem_Zplus p) (hG.isClosed_Jplus_singleton τ.causality_tarentin)
    (hG.isClosed_Jminus_singleton τ.causality_tarentin)
    (τ.causality_kPastDenseOn.Jminus_subset_closure_Kminus hPU (τ.causality_stronglyTarentinPastOff ∅)
      τ.causality_kPastOn p) hsep (fun x ↦ by rw [inter_comm]; exact (hK x).1) hp h310
    (W.isOpen.mem_nhds hpW)
  have hpq' := τ.causality.le_of_lt hpq
  have hqU : q ∉ U := fun h ↦ by
    obtain ⟨s, hs, hsp⟩ := hpS
    exact hpU (hcv.2 s (hSU hs) q h (Causal.Causality.mem_diamond.2 ⟨hsp, hpq'⟩))
  have hqW : q ∈ W := hKW (Causal.Causality.mem_slabOutside.2 ⟨τ.causality.le_refl trivial, hqU,
    let ⟨s, hs, hsp⟩ := hpS; ⟨s, hs, τ.causality.le_trans hsp hpq'⟩⟩)
  have hpqV : τ.causality.lt V p q := (τ.lt_top_iff_lt_of_diamond_subset hWV hWc.2 hpW hqW).1 hpq
  have hle : ∀ x ∈ W, ∀ y ∈ W, τ.causality.le ⊤ x y → τ.causality.le V x y := fun x hx y hy ↦
    (τ.le_top_iff_le_of_diamond_subset hWV hWc.2 hx hy).1
  -- the maximum
  have hf := hV.isPastSeparation (τ := τ) hm0 hg2 (hWV hqW)
  have hKc : IsCompact (τ.causality.slabOutside ⊤ U S q) := by
    rw [Causal.Causality.slabOutside, inter_right_comm]
    exact (hK q).1.inter_right U.isOpen.isClosed_compl
  obtain ⟨r₀, h1, h2, h3, h4, h5, h6⟩ := hf.exists_level hP le_top hSU (fun y _ ↦ hsep y) hKc
    (hKW.trans hWV) hpU hpS hpqV
  have h7 := Causal.Causality.mem_slabOutside.1 h1
  refine ⟨V, W, w, q, r₀, _, hVO, ⟨hV, hNc.of_isClosed_subset isClosed_closure hWcl, hWcl.trans hNV, hWc,
    hpW, hqW, hpqV, hKW, h3, hKW h1, h2, ?_, rfl, fun r _ ↦ h5 r, fun r _ ↦ h6 r, fun r hr _ he ↦ ?_, ?_⟩⟩
  · exact Causal.Causality.Jplus_diff_subset_Iplus hPU hP hsep ⟨h7.2.2, fun h ↦ h7.2.1 (hSU h)⟩
  · exact hf.diff_subset le_top hKW hle h4 hr (h3.trans_eq he.symm) he.ge
  · intro x hx y hy hxy
    exact hf.isAcausalOn h3 x hx.2 y hy.2 (hle x hx.1 y hy.1 hxy)

/-! ## 3. Cauchy surfaces -/

/-- **`J⁺(S) ∖ S ⊆ I⁺(S)` for a Cauchy surface `S`** in the sense of the timelike curves. -/
theorem IsTimelikeCauchyOn.Jplus_diff_subset_Iplus (hS : τ.IsTimelikeCauchyOn m ⊤ S)
    (hcaus : τ.causality.IsCausal) : τ.causality.Jplus ⊤ S \ S ⊆ τ.causality.Iplus ⊤ S := by
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  have hPU := (Metric.IsCkMetric.causality_pushUp τ (by norm_num)
    (hg.of_le (two_le_of_succ_le hm hmn))).2.1
  rintro y ⟨⟨x, hx, hxy⟩, hy⟩
  obtain ⟨I, c, hc, h0, rfl⟩ := exists_isInextendibleTimelike_through hm hmn hk hg τ y
  obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hS I c hc
  rcases lt_trichotomy s 0 with h | rfl | h
  · exact ⟨c s, hsS, hc.lt_of_lt hm0 hc.mapsTo hs h0 h⟩
  · exact absurd hsS hy
  · exfalso -- `x ≪ c s`, both on `S`
    have h1 := hc.lt_of_lt hm0 hc.mapsTo h0 hs h
    have h2 : τ.causality.lt ⊤ x (c s) := (Causal.Causality.pushUp_iff.1 hPU ⊤).2 hxy h1
    obtain ⟨z, hz, hzs⟩ := τ.causality_chronalPastNeighbours
      ⟨τ.causality.Iplus ⊤ {x}, Causal.Causality.isOpen_Iplus⟩ (c s)
      (Causal.Precausality.mem_Iplus_singleton.2 h2)
    have h3 := hS.eq_of_lt_of_lt hm hmn hk hg hcaus hx hsS (Causal.Precausality.mem_Iplus_singleton.1 hz)
      (τ.causality.lt_mono le_top hzs)
    have h4 : x = c 0 := hcaus hxy (by rw [h3.1, h3.2]; exact τ.causality.le_of_lt h1)
    exact hy (h4 ▸ hx)

/-- The past form of `IsTimelikeCauchyOn.Jplus_diff_subset_Iplus`. -/
theorem IsTimelikeCauchyOn.Jminus_diff_subset_Iminus (hS : τ.IsTimelikeCauchyOn m ⊤ S)
    (hcaus : τ.causality.IsCausal) : τ.causality.Jminus ⊤ S \ S ⊆ τ.causality.Iminus ⊤ S := by
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  have hPU := (Metric.IsCkMetric.causality_pushUp τ (by norm_num)
    (hg.of_le (two_le_of_succ_le hm hmn))).2.1
  rintro y ⟨⟨x, hx, hxy⟩, hy⟩
  obtain ⟨I, c, hc, h0, rfl⟩ := exists_isInextendibleTimelike_through hm hmn hk hg τ y
  obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hS I c hc
  rcases lt_trichotomy s 0 with h | rfl | h
  · exfalso
    have h1 := hc.lt_of_lt hm0 hc.mapsTo hs h0 h
    have h2 : τ.causality.lt ⊤ (c s) x := (Causal.Causality.pushUp_iff.1 hPU ⊤).1 h1 hxy
    obtain ⟨z, hz, hzs⟩ := τ.causality_chronalFutureNeighbours
      ⟨τ.causality.Iminus ⊤ {x}, Causal.Causality.isOpen_Iminus⟩ (c s)
      (Causal.Precausality.mem_Iminus_singleton.2 h2)
    have h3 := hS.eq_of_lt_of_lt hm hmn hk hg hcaus hsS hx (τ.causality.lt_mono le_top hzs)
      (Causal.Precausality.mem_Iminus_singleton.1 hz)
    have h4 : c 0 = x := hcaus hxy (by rw [← h3.2, ← h3.1]; exact τ.causality.le_of_lt h1)
    exact hy (h4 ▸ hx)
  · exact absurd hsS hy
  · exact ⟨c s, hsS, hc.lt_of_lt hm0 hc.mapsTo h0 hs h⟩

/-- **The spacelike slice** (Sbierski, Thm 3.6, l. 662–691; ERS, Thm 4.64, Step 4). `M` is globally hyperbolic,
and `S ⊆ U` is a Cauchy surface of `M` and of the open `U`, for the inextendible timelike curves piecewise C^m. The
slabs of `S` are compact. The point `p ∈ ∂U ∩ J⁺(S)` satisfies (3.10). Then in every neighbourhood `O` of `p` there are
a convex `V`, a causally convex `W ⊆ V`, a point `q ≫ p` of `W` and `c > 0` such that `{τ_q = c}` is, in `J⁺(S) ∩ W`, a
spacelike slice in `closure U` through a point `r₀ ∈ ∂U`, and `r₀` satisfies (3.10). -/
theorem exists_isSlice (hG : τ.causality.GloballyHyperbolic) (hSU : S ⊆ U)
    (hS : τ.IsTimelikeCauchyOn m ⊤ S) (hS' : τ.IsTimelikeCauchyOn m U S)
    (hK : τ.causality.CompactSlabs ⊤ S) {p : M} (hp : p ∈ frontier (U : Set M))
    (hpS : p ∈ τ.causality.Jplus ⊤ S)
    (h310 : τ.causality.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jplus ⊤ S ⊆ {p})
    {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ (V W : Opens M) (w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x) (q r₀ : M) (c : ℝ),
      closure (V : Set M) ⊆ O ∧ τ.IsSlice m S U W V w p q r₀ c ∧
      τ.causality.Jminus ⊤ {r₀} ∩ frontier (U : Set M) ∩ τ.causality.Jplus ⊤ S ⊆ {r₀} := by
  obtain ⟨V, W, w, q, r₀, c, h1, h2⟩ := exists_isSlice_of_causallyConvexIn hm hmn hk hg hG hSU
    (hS.causallyConvexIn hm hmn hk hg hS' hG.1) (fun y hy ↦ mem_of_superset
      (Causal.Causality.isOpen_Iplus.mem_nhds (hS.Jplus_diff_subset_Iplus hm hmn hk hg hG.1 hy))
      Causal.Causality.Iplus_subset_Jplus) hK hp hpS h310 hO
  exact ⟨V, W, w, q, r₀, c, h1, h2, h2.spacelike.1⟩

/-- **The past form**: `p ∈ ∂U ∩ J⁻(S)` with `J⁺(p) ∩ ∂U ∩ J⁻(S) ⊆ {p}`. The slice is one of the opposite
orientation: `q ≪ p`, and the level is one of the future time separation. -/
theorem exists_isSlice_past (hG : τ.causality.GloballyHyperbolic) (hSU : S ⊆ U)
    (hS : τ.IsTimelikeCauchyOn m ⊤ S) (hS' : τ.IsTimelikeCauchyOn m U S)
    (hK : τ.causality.CompactSlabs ⊤ S) {p : M} (hp : p ∈ frontier (U : Set M))
    (hpS : p ∈ τ.causality.Jminus ⊤ S)
    (h310 : τ.causality.Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jminus ⊤ S ⊆ {p})
    {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ (V W : Opens M) (w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x) (q r₀ : M) (c : ℝ),
      closure (V : Set M) ⊆ O ∧ τ.reverse.IsSlice m S U W V w p q r₀ c ∧
      τ.causality.Jplus ⊤ {r₀} ∩ frontier (U : Set M) ∩ τ.causality.Jminus ⊤ S ⊆ {r₀} := by
  obtain ⟨V, W, w, q, r₀, c, h1, h2⟩ := exists_isSlice_of_causallyConvexIn (τ := τ.reverse) (S := S)
    (U := U) (p := p) hm hmn hk hg
    (by rw [reverse_causality]; exact Causal.Causality.dual_globallyHyperbolic.2 hG) hSU
    (by rw [reverse_causality]
        exact Causal.Causality.dual_causallyConvexIn.2 (hS.causallyConvexIn hm hmn hk hg hS' hG.1))
    (by rw [reverse_causality]
        exact fun y hy ↦ mem_of_superset (Causal.Causality.isOpen_Iminus.mem_nhds
          (hS.Jminus_diff_subset_Iminus hm hmn hk hg hG.1 hy)) Causal.Causality.Iminus_subset_Jminus)
    (by rw [reverse_causality]; exact fun q ↦ ⟨(hK q).2, (hK q).1⟩) hp
    (by rw [reverse_causality]; exact hpS) (by rw [reverse_causality]; exact h310) hO
  have h3 := h2.spacelike.1
  rw [reverse_causality] at h3
  exact ⟨V, W, w, q, r₀, c, h1, h2, h3⟩

end TimeOrientation

/-! ## 4. Minkowski space -/

section Minkowski

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem frontier_halfSpace (a : ℝ) : frontier (halfSpace F a : Set (ℝ × F)) = {z | z.1 = a} := by
  have h1 : (halfSpace F a : Set (ℝ × F)) = Iio a ×ˢ univ := by ext z; simp [halfSpace]
  rw [h1, frontier_prod_univ_eq, frontier_Iio]
  ext z; simp

theorem minkowski_mem_Jplus_slice {z : ℝ × F} :
    z ∈ (minkowskiTime F).causality.Jplus ⊤ {z | z.1 = 0} ↔ 0 ≤ z.1 := by
  refine ⟨fun ⟨x, hx, h⟩ ↦ ?_, fun h ↦ ⟨(0, z.2), rfl, minkowskiTime_le_iff.2 (by simpa using h)⟩⟩
  have h1 := (norm_nonneg _).trans (minkowskiTime_le_iff.1 h)
  rw [show x.1 = 0 from hx] at h1
  simpa using h1

theorem minkowski_mem_Jminus_slice {z : ℝ × F} :
    z ∈ (minkowskiTime F).causality.Jminus ⊤ {z | z.1 = 0} ↔ z.1 ≤ 0 := by
  refine ⟨fun ⟨x, hx, h⟩ ↦ ?_, fun h ↦ ⟨(0, z.2), rfl, minkowskiTime_le_iff.2 (by simpa using h)⟩⟩
  have h1 := (norm_nonneg _).trans (minkowskiTime_le_iff.1 h)
  rw [show x.1 = 0 from hx] at h1
  simpa using h1

variable [FiniteDimensional ℝ F]

/-- **The slabs of `{t = 0}` are compact** in Minkowski space. -/
theorem minkowski_compactSlabs :
    (minkowskiTime F).causality.CompactSlabs ⊤ {z : ℝ × F | z.1 = 0} := by
  haveI : ProperSpace F := FiniteDimensional.proper ℝ F
  have key : ∀ q : ℝ × F, IsClosed {z : ℝ × F | (minkowskiTime F).causality.le ⊤ z q} ∧
      IsClosed {z : ℝ × F | (minkowskiTime F).causality.le ⊤ q z} := fun q ↦ by
    simp only [minkowskiTime_le_iff]
    exact ⟨isClosed_le (by fun_prop) (by fun_prop), isClosed_le (by fun_prop) (by fun_prop)⟩
  refine fun q ↦ ⟨?_, ?_⟩
  · refine (isCompact_Icc.prod (isCompact_closedBall q.2 q.1) :
      IsCompact (Icc 0 q.1 ×ˢ _root_.Metric.closedBall q.2 q.1)).of_isClosed_subset ?_ ?_
    · convert (key q).1.inter (isClosed_le (continuous_const (y := (0 : ℝ))) continuous_fst) using 1
      ext z
      simp only [mem_inter_iff, Causal.Precausality.mem_Jminus_singleton, minkowski_mem_Jplus_slice,
        mem_setOf_eq]
    · rintro z ⟨h1, h2⟩
      have h1 := minkowskiTime_le_iff.1 (Causal.Precausality.mem_Jminus_singleton.1 h1)
      have h2 := minkowski_mem_Jplus_slice.1 h2
      have h3 := norm_nonneg (q.2 - z.2)
      refine ⟨⟨h2, by linarith⟩, ?_⟩
      rw [mem_closedBall_iff_norm, norm_sub_rev]
      linarith
  · refine (isCompact_Icc.prod (isCompact_closedBall q.2 (-q.1)) :
      IsCompact (Icc q.1 0 ×ˢ _root_.Metric.closedBall q.2 (-q.1))).of_isClosed_subset ?_ ?_
    · convert (key q).2.inter (isClosed_le continuous_fst (continuous_const (y := (0 : ℝ)))) using 1
      ext z
      simp only [mem_inter_iff, Causal.Precausality.mem_Jplus_singleton, minkowski_mem_Jminus_slice,
        mem_setOf_eq]
    · rintro z ⟨h1, h2⟩
      have h1 := minkowskiTime_le_iff.1 (Causal.Precausality.mem_Jplus_singleton.1 h1)
      have h2 := minkowski_mem_Jminus_slice.1 h2
      have h3 := norm_nonneg (z.2 - q.2)
      refine ⟨⟨by linarith, h2⟩, ?_⟩
      rw [mem_closedBall_iff_norm]
      linarith

/-- **Every hypothesis of `exists_isSlice` holds** for `U = {t < a}`, `a > 0`, `S = {t = 0}` and any point `p` of
`∂U = {t = a}`. -/
theorem minkowski_halfSpace_hypotheses {a : ℝ} (ha : 0 < a) {p : ℝ × F} (hp : p.1 = a) :
    (minkowskiTime F).causality.GloballyHyperbolic ∧
      ({z | z.1 = 0} : Set (ℝ × F)) ⊆ halfSpace F a ∧
      (minkowskiTime F).IsTimelikeCauchyOn ∞ ⊤ {z | z.1 = 0} ∧
      (minkowskiTime F).IsTimelikeCauchyOn ∞ (halfSpace F a) {z | z.1 = 0} ∧
      (minkowskiTime F).causality.CompactSlabs ⊤ {z | z.1 = 0} ∧
      p ∈ frontier (halfSpace F a : Set (ℝ × F)) ∧
      p ∈ (minkowskiTime F).causality.Jplus ⊤ {z | z.1 = 0} ∧
      (minkowskiTime F).causality.Jminus ⊤ {p} ∩ frontier (halfSpace F a : Set (ℝ × F)) ∩
        (minkowskiTime F).causality.Jplus ⊤ {z | z.1 = 0} ⊆ {p} := by
  refine ⟨minkowskiTime_globallyHyperbolic, fun z hz ↦ ?_,
    TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn (by simp) minkowskiTime_isCauchySurface,
    isTimelikeCauchyOn_halfSpace (by simp) ha, minkowski_compactSlabs, by rw [frontier_halfSpace]; exact hp,
    minkowski_mem_Jplus_slice.2 (by rw [hp]; exact ha.le), ?_⟩
  · change z.1 < a
    rw [show z.1 = 0 from hz]; exact ha
  · rintro z ⟨⟨h1, h2⟩, -⟩
    rw [frontier_halfSpace] at h2
    have h1 := minkowskiTime_le_iff.1 (Causal.Precausality.mem_Jminus_singleton.1 h1)
    rw [hp, show z.1 = a from h2, sub_self, norm_le_zero_iff, sub_eq_zero] at h1
    exact Prod.ext (Eq.trans h2 hp.symm) h1.symm

/-- **The slice in Minkowski space**: near every point `p` of `{t = a}`, of class C^∞, with its hypersurface. -/
theorem minkowski_exists_isSlice {a : ℝ} (ha : 0 < a) {p : ℝ × F} (hp : p.1 = a) {O : Set (ℝ × F)}
    (hO : O ∈ 𝓝 p) :
    ∃ (V W : Opens (ℝ × F)) (w : ∀ x : ℝ × F, ℝ × F → TangentSpace 𝓘(ℝ, ℝ × F) x) (q r₀ : ℝ × F) (c : ℝ),
      closure (V : Set (ℝ × F)) ⊆ O ∧
      (minkowskiTime F).IsSlice ∞ {z | z.1 = 0} (halfSpace F a) W V w p q r₀ c ∧
      ∃ R : RegularLevel (ℝ × F) (ℝ × F) F ∞, range R.val = {r | r ∈ W ∧
          r ∈ (minkowskiTime F).causality.Iplus ⊤ {z | z.1 = 0} ∧
          (minkowskiTime F).pastTimeSep V w q r = c} ∧
        (minkowski F).IsSpacelikeHypersurface F R.val := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := minkowski_halfSpace_hypotheses ha hp
  obtain ⟨V, W, w, q, r₀, c, h9, h10, -⟩ := TimeOrientation.exists_isSlice (m := ⊤) (by simp) (n := ∞)
    le_rfl (k := ∞) le_rfl (minkowski_isCkMetric F ∞) h1 h2 h3 h4 h5 h6 h7 h8 hO
  exact ⟨V, W, w, q, r₀, c, h9, h10, h10.exists_regularLevel (m := ⊤) (by simp) (n := ∞) le_rfl
    (k := ∞) le_rfl (minkowski_isCkMetric F ∞) (by simp [finrank_prod, add_comm])⟩

end Minkowski

end Lorentz
