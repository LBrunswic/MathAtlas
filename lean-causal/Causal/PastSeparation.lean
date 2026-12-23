import Causal.ErsUniqueness

/-!
# The level of a time separation through a frontier point: the abstract argument

ETT programme, layer 1 (T-abs-lorentz-modelfree-hoist; ETT-layer imports only, no model, no metric). **No label
is marked.** Moved from lean-lorentz (`Lorentz/SliceLevel.lean`, part 1, target T-loc-vacuum-slice), names and
statements unchanged. Source of the argument: Sbierski, *On the existence of a maximal Cauchy development*
(arXiv:1309.7591), proof of Thm 3.6, `papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex:662–693`; the same choice in
Eperon–Reall–Sbierski (arXiv:1802.03020), Thm 4.64, Step 4.

For a causality `C`, an ambient open set `A`, an open `V ≤ A`, sets `S ⊆ U` and a function `f`:

* `IsPastSeparation C V q f`: what the argument uses of the time separation `τ_q` to `q` in a convex set `V`;
* `slabOutside C A U S q`: the set `J⁻_A(q) ∩ Uᶜ ∩ J⁺_A(S)` of Sbierski's Lemma 3.11;
* `IsPastSeparation.exists_level`: `f` has a maximum on it at a point `r₀ ∈ ∂U`, and in `J⁺_A(S)` the level through `r₀`
  is in `closure U`, the points above it in `U`;
* `IsPastSeparation.diff_subset`: (3.10), in ETT's form, at the points of the level;
  `isSpacelikeBoundaryPoint_of_diff_subset`: from it Sbierski's form and ERS's `IsSpacelikeBoundaryPoint`;
* `IsPastSeparation.isAcausalOn`: the levels are acausal in `V`;
* `Jplus_diff_subset_Iplus`: `J⁺(S) ∖ S ⊆ I⁺(S)`, when `J⁺(S)` is a neighbourhood of the points of `J⁺(S) ∖ S`.

The model that proves `IsPastSeparation` for a Lorentzian metric is `Lorentz.Metric.IsConvexNormal.isPastSeparation`
(lean-lorentz, `Lorentz.SliceLevel`).

## Hypothesis checklist

| the source | here |
|---|---|
| `M` globally hyperbolic | ⚠ replaced: `slabOutside` compact and contained in `V` |
| `τ_q` the time separation of a C² metric in a convex set | ⚠ replaced: `IsPastSeparation`, four properties |
| `S` a Cauchy surface | ⚠ weakened: `J⁺_A(S)` a neighbourhood of its points in `V ∖ S` |
| `U` open, globally hyperbolic | ⚠ weakened: any set `U ⊇ S`; open in `isSpacelikeBoundaryPoint_of_diff_subset` only |
| the metric at `r₀` (points a little to its past) | ⚠ replaced: chronal past neighbours |

## SCOPE (disclosed)

* That the level is a hypersurface, and the restart on it, are not here: they need a metric.
* `Jplus_diff_subset_Iplus` takes the neighbourhood property as hypothesis and gives `I⁺(S)`;
  `Causal.Causality.IsCauchySurface.mem_Iplus_of_mem_Jplus_diff` (`Causal.CauchySliceCausal`) has the conclusion from a
  Cauchy surface, `Causal.Causality.Jplus_mem_nhds_of_mem_Iplus` the converse.
* Non-vacuity: `timelikeLine_isPastSeparation`, `timelikeLine_exists_level`, on the timelike line.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter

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

/-! ### On the timelike line -/

/-- **Witness** (kb/0011): on the timelike line `r ↦ q - r` is a past separation to `q`, on the whole line. -/
theorem timelikeLine_isPastSeparation (q : ℝ) : timelikeLine.IsPastSeparation ⊤ q (fun r ↦ q - r) where
  continuousOn := by fun_prop
  pos_iff r := by simp
  lt_of_le r r' h _ hne := sub_lt_sub_left (lt_of_le_of_ne h.1 hne) q
  lt_of_lt r r' h _ := sub_lt_sub_left h.1 q

/-- **Witness**: the hypotheses of `IsPastSeparation.exists_level` hold together on the timelike line, with
`U = ]-∞, 1/2[`, `S = {0}`, `p = 1/2` and `q = 1`. -/
theorem timelikeLine_exists_level : ∃ r₀ ∈ timelikeLine.slabOutside ⊤ (Iio (1 / 2)) {0} 1,
    r₀ ∈ frontier (Iio (1 / 2 : ℝ)) ∧ 0 < 1 - r₀ ∧
      ∀ r ∈ timelikeLine.Jplus ⊤ {0}, 1 - r₀ < 1 - r → r ∈ Iio (1 / 2 : ℝ) := by
  have hJ : timelikeLine.Jplus ⊤ {0} = Ici (0 : ℝ) := by ext x; simp
  have hK : timelikeLine.slabOutside ⊤ (Iio (1 / 2)) {0} 1 = Icc (1 / 2 : ℝ) 1 := by
    ext x
    rw [mem_slabOutside, hJ]
    simp only [timelikeLine_le, Opens.coe_top, subset_univ, and_true, mem_Iio, not_lt, mem_Ici, mem_Icc]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, by linarith [h.1]⟩⟩
  obtain ⟨r₀, h1, h2, h3, -, -, h4⟩ := (timelikeLine_isPastSeparation 1).exists_level
    timelikeLine_chronalNeighbours.1 le_rfl (U := Iio (1 / 2)) (S := {0}) (by simp)
    (fun y _ hy ↦ by
      rw [hJ] at hy ⊢
      exact Ici_mem_nhds (lt_of_le_of_ne hy.1 fun h ↦ hy.2 h.symm))
    (by rw [hK]; exact isCompact_Icc) (fun _ _ ↦ trivial) (p := 1 / 2) (by simp) (by rw [hJ]; norm_num)
    (by simp; norm_num)
  exact ⟨r₀, h1, h2, h3, h4⟩

end Causal.Causality
