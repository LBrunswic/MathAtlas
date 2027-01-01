import GX.Lorentz.DSTriangleApex

/-!
# BBS `bbsthm:thierry` (4), research: the double of every de Sitter triangle with time-like sides is a white hole with a black hole — causal, positive of record, no hyperbolic region; the kite realises the printed interaction

Target `T-bbs-wbh-realised` (`roadmap/roadmap.toml`; kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N52 § 1, step (d) of five; DEC-213, DEC-214, DEC-250 (b), DEC-293).
`papers/bbs/legacy/labeled/colI_v1.tex` l.2191–2192 (case (4) of `bbsthm:thierry`) and l.2233–2253
(`bbsrem:easy_construct_singular_hyperbolic`, second sentence on). Imports the strict
`GX.Lorentz.DSTriangleApex` only (DEC-33). **0 `sorry`**, standard axioms only.

`bbsrem:easy_construct_singular_hyperbolic` — `colI_v1.tex:2231` — not marked here: the
construction in `Σ_m` (l.2234–2250) is in `GX.BBS.WhiteBlackCut`. Proved, the remark's two existence claims (DEC-294): (i) singular hyperbolic spheres, the
double of a hyperbolic triangle, a Big Bang (`GX.HypTriangle.double_thierryBigBang`, strict
`GX.Lorentz.ThierryRealised`) and, through the antipode, a Big Crunch
(`GX.HypTriangle.double_thierryBigCrunch`, strict `GX.Lorentz.ThierryCrunch`); (ii) here, a white hole
with a BTZ black hole and a tachyon of positive mass (`IsPositiveGlue`: positive means attracting,
DEC-388), the double of a de Sitter triangle. The printed surface is that double:
`GX.PrintedCut.glued_isIso`.

`bbsthm:thierry` is **not marked** (the classification is not proved here; `GX.BBS.HSThierryCases` SCOPE (a)). The case
predicates are those of `GX.BBS.HSThierryCases`, read as ruled by **DEC-293**; case (4) is
`GX.SingularHSStructure.ThierryWhiteBlack`, the inclusive reading « at least one of each »
(the statement of record of the theorem has exactly one of each, DEC-388 (f), `GX.Thierry.example_dsDouble`). Causality is the predicate of record
`GX.SingularHSStructure.IsCausal`; positivity of record is `IsPositiveGlue` (DEC-250 (b)).

> (4) *Interaction of a white hole with a black hole:* There is no hyperbolic region. The surface
> $\Sigma$ contains one past BTZ-like singularity and one future BTZ-like singularity - these
> singularities may be extreme or not. (l.2191–2192)
>
> The resulting spacetime is as required an interaction between a BTZ black hole corresponding to
> $\bar{p}$ with a white hole corresponding to $\bar{q}'$ - it contains also a tachyon of positive
> mass corresponding to $\bar{q}$. (l.2250–2251)

## Main declarations (all proved, 0 `sorry`)

* **(1) The causal order of the vertices reads the cones.** `GX.DSTriangle.minkB_vtxTan_v_sub`,
  `…vtx_dirOf_mem_past_of_lt` / `…vtx_dirOf_mem_future_of_lt` (a vertex lower, resp. higher, in
  the time coordinate is seen in a past, resp. future, direction), `…v_fst_ne` (distinct vertices
  have distinct times: the sides are time-like). Hence for **every** triangle
  `…exists_vtx_past` (the top vertex: both sides past), `…exists_vtx_future` (the bottom vertex),
  `…exists_vtx_opp` (the middle vertex: one past, one future).
* **(2) The singularities of every double.** `GX.DSTriangle.exists_isFutureBTZLikeAt_double` (a
  black hole), `…exists_isPastBTZLikeAt_double` (a white hole), `…exists_tachyon_double` (a
  space-like link of degree `2`, library-negative, `IsPositiveGlue`), **`…noIsPositive_double`**
  (no double is `IsPositive`: the tachyon).
* **(3) The regions.** `GX.DSTriangle.vertex_mem_singPiece_deSitter`, **`…dsPart_double`**
  (`dS²(Σ) = Σ`), **`…hypPart_double`** (`ℍ²±(Σ) = ∅`), `…hypRegions_double`,
  **`…dsRegions_double`** (`{univ}`).
* **(4) Causality.** `GX.DSTriangle.noHighDegreeAt_double` (every link at a vertex has
  degree `0` or `2`, `GX.SingularHSStructure.IsApexLink.degree_eq`); the time of the fold:
  `…dsHat_ray`, `…rfold_of_nonpos`, `…rfold_dsHat_devRay` (a chart value unfolded across its side
  is the fold, on the hyperboloid), `…rfold_sub_of_nonneg`, `…rfold_sub_of_nonpos` (`σ_k` keeps
  the future cone, `GX.isFutureCausal_minkRefl`), `…rfold_sub_trans`, `…rfold_step` (a crossing
  of the side is cut at a zero, the intermediate value theorem), `…fold_time_local`;
  **`…noCCC_double`**, **`…isCausal_double`**.
* **(5) Case (4).** **`GX.DSTriangle.double_thierryWhiteBlack`**: for every de Sitter triangle
  with time-like sides, the double is a singular HS-surface `≃ₜ 𝕊²`, causal, `IsPositiveGlue`,
  `IsPositiveGlueEvery`, not `IsPositive`, with at most one hyperbolic region of each sign, in case
  (4) (`ThierryWhiteBlack`) and in none of (1)–(3), `hypRegions b = ∅`, `dsRegions = {univ}`,
  `dsPart = univ`.
* **(6)** `GX.SingularHSStructure.noBTZLikeAt_of_degree_two`: a point with a link of
  degree `2` is neither past nor future BTZ-like (extreme or not).
* **(7) The kite.** **`GX.dsKiteDouble_thierryWhiteBlack`** (the instance `GX.dsKite` of N52 § 1):
  all of (5), the black hole `IsFutureBTZLikeAt` over `p` (vertex `0`), the white hole
  `IsPastBTZLikeAt` over `q′` (vertex `2`), the tachyon over `q` (vertex `1`), and every BTZ-like
  point, past or future, over `p` or `q′`.

## Hypothesis checklist

| the paper / the target | here |
|---|---|
| « singular causal positive HS-surface homeomorphic to the sphere » (l.2176) | ✓ `IsSingularHSSurface`, `IsCausal`, `≃ₜ Sph2`; positive of record `IsPositiveGlue` (DEC-250 (b)); ⚠ not `IsPositive` (the tachyon, disclosed) |
| « at most one past and one future hyperbolic region » (l.2176–2177) | ✓ none at all |
| « There is no hyperbolic region » (l.2191) | ✓ `hypRegions true = hypRegions false = ∅`, indeed `hypPart b = ∅` |
| « one past BTZ-like singularity and one future BTZ-like singularity » (l.2191–2192) | ✓ at least one of each (`ThierryWhiteBlack`, the inclusive reading); « exactly one »: SCOPE (a) |
| « a BTZ black hole corresponding to `p̄` » (l.2250) | ✓ `IsFutureBTZLikeAt (dsKite.vertex 0)` |
| « a white hole corresponding to `q̄′` » (l.2251) | ✓ `IsPastBTZLikeAt (dsKite.vertex 2)` |
| « a tachyon of positive mass corresponding to `q̄` » (l.2251) | ✓ `.spacelike false 2`, `IsPositiveGlue`; ⚠ library-negative |
| « singular hyperbolic spheres, i.e. Big Bang or Big Crunch: … the double of a hyperbolic triangle » (l.2232–2233) | ✓ not in this file: `GX.HypTriangle.double_thierryBigBang` (`ThierryRealised`), `GX.HypTriangle.double_thierryBigCrunch` (`ThierryCrunch`), every hyperbolic triangle |
| the cut-and-glue in `Σ_m` (l.2234–2250) | not in this file: `GX.BBS.WhiteBlackCut` (SCOPE (b)) |
| the target: `dsRegions = {univ}`, the other cases excluded | ✓ `dsRegions_double`, `thierry_cases_pairwise_exclusive` |
| the target: « no CCC: the time coordinate of `dsHat ∘ fold` strictly increases along future causal curves » | ✓ `fold_time_local`, `noCCC_double` |
| the target: « no link of degree `≥ 4` » | ✓ `noHighDegreeAt_double` |

## SCOPE (disclosed)

* **(a) « Exactly one » of each is not stated here.** Over the kite every BTZ-like point is over `p`
  or `q′` (the tachyon has degree `2`). That `p̄` has no `.btzPast` / `.extremeBTZ false` link and `q̄′`
  no `.btzFuture` / `.extremeBTZ true` link is not stated in the library for the kite; the general fact
  it needs is there, two links at `p̄` of one point have the same type
  (`GX.SingularHSStructure.IsApexLink.linkType_eq`, `GX.BBS.HSApexDegreeZero`, not imported). The form
  of record of the theorem has exactly one of each (OQ-176, DEC-388 (f)).
* **(b) The quadrilateral of the paper** (removing a component of `Σ_m ∖ (l′₁ ∪ l′₂)` and gluing)
  is in `GX.BBS.WhiteBlackCut`, HS-isomorphic to the double.
* **(c) Positivity.** The library's `IsPositive` fails at the tachyon of every double
  (`noIsPositive_double`); the printed « tachyon of positive mass » holds in the paper's
  convention only (`IsPositiveGlue`, DEC-250 (b), `GX.BBS.HolonomyBridge`).
* **(d)** `bbsthm:thierry` itself (the classification) is not touched (`GX.BBS.HSThierryCases`
  SCOPE (a)); « oriented » is not a field of `GX.IsSingularHSSurface` (OQ-104).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict import `GX.Lorentz.DSTriangleApex` (DEC-33).
-/

noncomputable section

open Set Filter Topology Function

namespace GX

local notation "𝕄" => Causal.Minkowski 2

local notation "𝐁" => Causal.Flat.minkB

namespace DSTriangle

open Causal.Flat

variable (t : DSTriangle)

/-! ## 1. The causal order of the vertices reads the cones at a vertex -/

/-- `⟨v_j − ⟨v_i, v_j⟩ v_i, v_i − v_j⟩ = ⟨v_i, v_j⟩² − 1`. -/
theorem minkB_vtxTan_v_sub (i j : Fin 3) :
    𝐁 (t.vtxTan i j) (t.v i - t.v j) = 𝐁 (t.v i) (t.v j) ^ 2 - 1 := by
  have hc : 𝐁 (t.v j) (t.v i) = 𝐁 (t.v i) (t.v j) := minkB_comm _ _
  have hj : 𝐁 (t.v j) (t.v j) = 1 := t.vtx_minkB_v_self j
  have hi : 𝐁 (t.v i) (t.v i) = 1 := t.vtx_minkB_v_self i
  rw [vtxTan, minkB_sub_left, minkB_sub_right, minkB_sub_right, minkB_smul_left,
    minkB_smul_left, hi, hc, hj]
  ring

/-- **A vertex below `v_i` is seen from `v_i` in a past direction.** -/
theorem vtx_dirOf_mem_past_of_lt {i j : Fin 3} (h : i ≠ j) (hlt : (t.v j).1 < (t.v i).1) :
    dirOf (t.vRay i) (t.v j) ∈ dsPastDirs (t.vRay i) := by
  refine t.vtx_dirOf_mem_past h ?_
  have hw : IsFutureCausal (t.v i - t.v j) :=
    ⟨by simp only [Prod.fst_sub]; linarith, (t.minkQ_v_sub_v_neg h).le⟩
  have hq : Causal.Flat.minkQ (-t.vtxTan i j) < 0 := by rw [Causal.Flat.minkQ_neg]; exact t.minkQ_vtxTan h
  have hb := t.timelike i j h
  have hB : 𝐁 (-t.vtxTan i j) (t.v i - t.v j) < 0 := by
    rw [minkB_neg_left, t.minkB_vtxTan_v_sub]; nlinarith
  have := (Causal.Flat.isFutureTimelike_of_minkB_neg hq hw hB).1
  simp only [Prod.fst_neg] at this
  linarith

/-- **A vertex above `v_i` is seen from `v_i` in a future direction.** -/
theorem vtx_dirOf_mem_future_of_lt {i j : Fin 3} (h : i ≠ j) (hlt : (t.v i).1 < (t.v j).1) :
    dirOf (t.vRay i) (t.v j) ∈ dsFutureDirs (t.vRay i) := by
  refine t.vtx_dirOf_mem_future h ?_
  have hw : IsFutureCausal (t.v j - t.v i) :=
    ⟨by simp only [Prod.fst_sub]; linarith, (t.minkQ_v_sub_v_neg h.symm).le⟩
  have hb := t.timelike i j h
  have hB : 𝐁 (t.vtxTan i j) (t.v j - t.v i) < 0 := by
    rw [← neg_sub, minkB_neg_right, t.minkB_vtxTan_v_sub]; nlinarith
  exact (Causal.Flat.isFutureTimelike_of_minkB_neg (t.minkQ_vtxTan h) hw hB).1

/-- Distinct vertices have distinct time coordinates (the sides are time-like). -/
theorem v_fst_ne {i j : Fin 3} (h : i ≠ j) : (t.v i).1 ≠ (t.v j).1 := fun he => by
  have h0 : (t.v i - t.v j).1 = 0 := by simp only [Prod.fst_sub, he, sub_self]
  exact absurd (minkQ_nonneg_of_fst_eq_zero h0) (not_le.2 (t.minkQ_v_sub_v_neg h))

/-- **The top vertex sees both sides in the past** (the future BTZ-like vertex, a black hole). -/
theorem exists_vtx_past : ∃ i, t.vtxDir i ∈ dsPastDirs (t.vRay i) ∧
    t.vtxDir' i ∈ dsPastDirs (t.vRay i) := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => (t.v i).1)
    Finset.univ_nonempty
  refine ⟨m, t.vtx_dirOf_mem_past_of_lt (DSCircles.fin_ne_add_one m) ?_,
    t.vtx_dirOf_mem_past_of_lt (DSCircles.fin_ne_add_two m) ?_⟩
  · exact lt_of_le_of_ne (hm _ (Finset.mem_univ _)) (t.v_fst_ne (DSCircles.fin_ne_add_one m).symm)
  · exact lt_of_le_of_ne (hm _ (Finset.mem_univ _)) (t.v_fst_ne (DSCircles.fin_ne_add_two m).symm)

/-- **The bottom vertex sees both sides in the future** (the past BTZ-like vertex, a white
hole). -/
theorem exists_vtx_future : ∃ i, t.vtxDir i ∈ dsFutureDirs (t.vRay i) ∧
    t.vtxDir' i ∈ dsFutureDirs (t.vRay i) := by
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ (fun i => (t.v i).1)
    Finset.univ_nonempty
  refine ⟨m, t.vtx_dirOf_mem_future_of_lt (DSCircles.fin_ne_add_one m) ?_,
    t.vtx_dirOf_mem_future_of_lt (DSCircles.fin_ne_add_two m) ?_⟩
  · exact lt_of_le_of_ne (hm _ (Finset.mem_univ _)) (t.v_fst_ne (DSCircles.fin_ne_add_one m))
  · exact lt_of_le_of_ne (hm _ (Finset.mem_univ _)) (t.v_fst_ne (DSCircles.fin_ne_add_two m))

/-- **The middle vertex sees one side in the past and the other in the future** (the tachyon). -/
theorem exists_vtx_opp : ∃ i,
    (t.vtxDir i ∈ dsPastDirs (t.vRay i) ∧ t.vtxDir' i ∈ dsFutureDirs (t.vRay i)) ∨
    (t.vtxDir i ∈ dsFutureDirs (t.vRay i) ∧ t.vtxDir' i ∈ dsPastDirs (t.vRay i)) := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => (t.v i).1)
    Finset.univ_nonempty
  have h1 : (t.v (m + 1)).1 < (t.v m).1 :=
    lt_of_le_of_ne (hm _ (Finset.mem_univ _)) (t.v_fst_ne (DSCircles.fin_ne_add_one m).symm)
  have h2 : (t.v (m + 2)).1 < (t.v m).1 :=
    lt_of_le_of_ne (hm _ (Finset.mem_univ _)) (t.v_fst_ne (DSCircles.fin_ne_add_two m).symm)
  rcases lt_or_gt_of_ne (t.v_fst_ne (DSCircles.fin_add_one_ne_add_two m)) with h | h
  · -- `v_{m+1} < v_{m+2} < v_m`: the middle vertex is `m + 2`
    refine ⟨m + 2, Or.inr ⟨?_, ?_⟩⟩
    · have e : m + 2 + 1 = m := DSApex.fin_add_two_add_one m
      show dirOf _ (t.v (m + 2 + 1)) ∈ _
      rw [e]
      exact t.vtx_dirOf_mem_future_of_lt (DSCircles.fin_ne_add_two m).symm h2
    · have e : m + 2 + 2 = m + 1 := DSApex.fin_add_two_add_two m
      show dirOf _ (t.v (m + 2 + 2)) ∈ _
      rw [e]
      exact t.vtx_dirOf_mem_past_of_lt (DSCircles.fin_add_one_ne_add_two m).symm h
  · -- `v_{m+2} < v_{m+1} < v_m`: the middle vertex is `m + 1`
    refine ⟨m + 1, Or.inl ⟨?_, ?_⟩⟩
    · have e : m + 1 + 1 = m + 2 := DSApex.fin_add_one_add_one m
      show dirOf _ (t.v (m + 1 + 1)) ∈ _
      rw [e]
      exact t.vtx_dirOf_mem_past_of_lt (DSCircles.fin_add_one_ne_add_two m) h
    · have e : m + 1 + 2 = m := DSApex.fin_add_one_add_two m
      show dirOf _ (t.v (m + 1 + 2)) ∈ _
      rw [e]
      exact t.vtx_dirOf_mem_future_of_lt (DSCircles.fin_ne_add_one m).symm h1

/-! ## 2. The black hole, the white hole and the tachyon of every double -/

/-- **Every double has a black hole**: a future BTZ-like singularity (at the top vertex). -/
theorem exists_isFutureBTZLikeAt_double :
    ∃ i, t.dsDoubleStructure.IsFutureBTZLikeAt (t.vertex i) := by
  obtain ⟨i, hd, hd'⟩ := t.exists_vtx_past
  obtain ⟨L, _, C, hC, h1, -, -, -⟩ :=
    t.exists_isApexLink_sameCone i (K := dsPastDirs (t.vRay i)) (Or.inl rfl) hd hd'
  exact ⟨i, L, inferInstance, C, hC, Or.inl (h1 rfl)⟩

/-- **Every double has a white hole**: a past BTZ-like singularity (at the bottom vertex). -/
theorem exists_isPastBTZLikeAt_double :
    ∃ i, t.dsDoubleStructure.IsPastBTZLikeAt (t.vertex i) := by
  obtain ⟨i, hd, hd'⟩ := t.exists_vtx_future
  obtain ⟨L, _, C, hC, -, h2, -, -⟩ :=
    t.exists_isApexLink_sameCone i (K := dsFutureDirs (t.vRay i)) (Or.inr rfl) hd hd'
  exact ⟨i, L, inferInstance, C, hC, Or.inl (h2 rfl)⟩

/-- **Every double has a tachyon** (at the middle vertex): a space-like link of degree `2`,
library-negative, positive of record. -/
theorem exists_tachyon_double : ∃ i, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
    t.dsDoubleStructure.IsApexLink (t.vertex i) C ∧ C.HasType (.spacelike false 2) ∧
      C.IsSpacelikeNegative ∧ C.IsPositiveGlue ∧ ¬ C.IsPositive := by
  obtain ⟨i, h⟩ := t.exists_vtx_opp
  rcases h with ⟨hd, hd'⟩ | ⟨hd, hd'⟩
  · obtain ⟨L, _, C, hC, ht, hn, hg, -, hnP⟩ :=
      t.exists_isApexLink_oppCone i (K := dsPastDirs (t.vRay i))
        (K' := dsFutureDirs (t.vRay i)) (Or.inl ⟨rfl, rfl⟩) hd hd'
    exact ⟨i, L, inferInstance, C, hC, ht, hn, hg, hnP⟩
  · obtain ⟨L, _, C, hC, ht, hn, hg, -, hnP⟩ :=
      t.exists_isApexLink_oppCone i (K := dsFutureDirs (t.vRay i))
        (K' := dsPastDirs (t.vRay i)) (Or.inr ⟨rfl, rfl⟩) hd hd'
    exact ⟨i, L, inferInstance, C, hC, ht, hn, hg, hnP⟩

/-- **No double is positive in the library's convention**: positivity is the same through every
link at `p̄` (`GX.SingularHSStructure.IsApexLink.isPositive`), and the tachyon's link is not. -/
theorem noIsPositive_double : ¬ t.dsDoubleStructure.IsPositive := by
  intro hP
  obtain ⟨i, L₁, _, C₁, h₁, -, -, -, hnP⟩ := t.exists_tachyon_double
  obtain ⟨L, _, C, hC, hpos⟩ := hP (t.vertex i) ⟨i, rfl⟩
  exact hnP (hC.isPositive h₁ hpos)

/-! ## 3. The regions: no hyperbolic region, one de Sitter region, the whole double -/

/-- **Every vertex has a link at `p̄` at a point of `dS²`.** -/
theorem vertex_mem_singPiece_deSitter (i : Fin 3) :
    t.vertex i ∈ t.dsDoubleStructure.singPiece .deSitter := by
  obtain ⟨L, _, cs, hcs, hL, Δ, s₀, hV⟩ := t.exists_vertexPeriod_at i
  exact ⟨L, inferInstance, _, hV.isApexLink, t.vRay_mem_deSitter i⟩

/-- **`dS²(Σ)` is the whole double.** -/
theorem dsPart_double : t.dsDoubleStructure.dsPart = univ := by
  refine eq_univ_of_forall fun y => ?_
  by_cases hy : y ∈ range t.vertex
  · obtain ⟨i, rfl⟩ := hy
    exact Or.inr (t.vertex_mem_singPiece_deSitter i)
  · left
    rw [t.dsDoubleStructure_regDeSitter]
    exact hy

/-- **`ℍ²±(Σ)` is empty.** -/
theorem hypPart_double (b : Bool) : t.dsDoubleStructure.hypPart b = ∅ := by
  have h := t.dsDoubleStructure.disjoint_hypPart_dsPart b
  rw [t.dsPart_double, disjoint_univ] at h
  exact h

/-- **No hyperbolic region.** -/
theorem hypRegions_double (b : Bool) : t.dsDoubleStructure.hypRegions b = ∅ := by
  refine eq_empty_of_forall_notMem fun U ⟨x, hx, _⟩ => ?_
  rw [t.hypPart_double] at hx
  exact hx

/-- **One de Sitter region, the whole double.** -/
theorem dsRegions_double : t.dsDoubleStructure.dsRegions = {univ} := by
  ext U
  simp only [SingularHSStructure.dsRegions, t.dsPart_double, mem_univ, true_and,
    mem_setOf_eq, mem_singleton_iff, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨t.vertex 0, h⟩⟩

/-! ## 4. Causality -/

/-- **No singularity of degree `≥ 4`**: every link at a vertex has the degree of its known link,
`0` (BTZ-like) or `2` (the tachyon) (`GX.SingularHSStructure.IsApexLink.degree_eq`). -/
theorem noHighDegreeAt_double :
    ∀ x ∈ t.dsDoubleStructure.sing, ¬ t.dsDoubleStructure.HasHighDegreeAt x := by
  rintro _ ⟨i, rfl⟩ ⟨L, _, C, hC, hd⟩
  rw [LinkType.isHighDegree_iff] at hd
  obtain ⟨L₀, _, C₀, h₀, -, ht⟩ := t.exists_isApexLink i
  have he := h₀.degree_eq hC (by linarith)
  have h2 : C₀.linkType.degree ≤ 2 := by
    rcases ht with (h | h) | ⟨h, -⟩ <;> rw [GammaLinkCircle.hasType_iff.1 h] <;> decide
  linarith

/-- The point of the hyperboloid on the ray of a vector. -/
theorem dsHat_ray {v : 𝕄} (hv : v ≠ 0) : dsHat (ray v) = (Real.sqrt (Causal.Flat.minkQ v))⁻¹ • v :=
  dsHat_of_coe_eq (inv_pos.2 (norm_pos_iff.2 hv)) (coe_ray hv)

theorem rfold_of_nonpos {k : Fin 3} {z : 𝕄} (h : 𝐁 (t.n k) z ≤ 0) : t.rfold k z = t.σ k z := by
  rcases lt_or_eq_of_le h with h | h
  · exact t.rfold_of_neg h
  · rw [t.rfold_of_nonneg h.ge, t.σ_of_minkB_eq_zero h]

/-- **The chart value, unfolded across the side `k`, is the fold** (on the hyperboloid): the side
chart `k` reads `fold` on the upper copy and `σ_k ∘ fold` on the lower one, and `rfold k` undoes
`σ_k` on `⟨n_k, ·⟩ ≤ 0`. -/
theorem rfold_dsHat_devRay (k : Fin 3) (y : t.DSDouble) :
    t.rfold k (dsHat (t.devRay k y)) = dsHat (t.fold y) := by
  have hv0 := t.foldV_ne_zero y
  have hvT := t.foldV_mem_T y
  have ha : 0 < (Real.sqrt (Causal.Flat.minkQ (t.foldV y)))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (t.minkQ_pos_of_mem_T hvT hv0))
  rw [fold, dsHat_ray hv0, devRay]
  split_ifs with h
  · rw [dsHat_ray hv0, DSApex.rfold_smul t k ha, t.rfold_of_nonneg (hvT k)]
  · have hσ0 : t.σ k (t.foldV y) ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hv0
    have hQ : Causal.Flat.minkQ (t.σ k (t.foldV y)) = Causal.Flat.minkQ (t.foldV y) := minkQ_minkRefl _ _
    rw [dsHat_ray hσ0, hQ, DSApex.rfold_smul t k ha, t.rfold_of_nonpos (by
      rw [t.minkB_n_σ]; linarith [hvT k]), t.σ_σ]

/-- One causal step on the upper side of `n_k`. -/
theorem rfold_sub_of_nonneg {k : Fin 3} {z₁ z₂ : 𝕄} (h₁ : 0 ≤ 𝐁 (t.n k) z₁)
    (h₂ : 0 ≤ 𝐁 (t.n k) z₂) (h : IsFutureCausal (z₂ - z₁)) :
    IsFutureCausal (t.rfold k z₂ - t.rfold k z₁) ∧
      ((t.rfold k z₂ - t.rfold k z₁).1 = 0 → z₁ = z₂) := by
  rw [t.rfold_of_nonneg h₁, t.rfold_of_nonneg h₂]
  exact ⟨h, fun h0 => (sub_eq_zero.1 (eq_zero_of_fst_eq_zero h0 h.2)).symm⟩

/-- One causal step on the lower side of `n_k` (`σ_k` keeps the future cone). -/
theorem rfold_sub_of_nonpos {k : Fin 3} {z₁ z₂ : 𝕄} (h₁ : 𝐁 (t.n k) z₁ ≤ 0)
    (h₂ : 𝐁 (t.n k) z₂ ≤ 0) (h : IsFutureCausal (z₂ - z₁)) :
    IsFutureCausal (t.rfold k z₂ - t.rfold k z₁) ∧
      ((t.rfold k z₂ - t.rfold k z₁).1 = 0 → z₁ = z₂) := by
  rw [t.rfold_of_nonpos h₁, t.rfold_of_nonpos h₂, ← map_sub]
  have hσ : IsFutureCausal (t.σ k (z₂ - z₁)) := isFutureCausal_minkRefl (t.unit k) h
  refine ⟨hσ, fun h0 => ?_⟩
  have h' := eq_zero_of_fst_eq_zero h0 hσ.2
  rw [LinearEquiv.map_eq_zero_iff, sub_eq_zero] at h'
  exact h'.symm

/-- Two causal steps compose. -/
theorem rfold_sub_trans {k : Fin 3} {z₁ z₂ z₃ : 𝕄}
    (h₁ : IsFutureCausal (t.rfold k z₂ - t.rfold k z₁) ∧
      ((t.rfold k z₂ - t.rfold k z₁).1 = 0 → z₁ = z₂))
    (h₂ : IsFutureCausal (t.rfold k z₃ - t.rfold k z₂) ∧
      ((t.rfold k z₃ - t.rfold k z₂).1 = 0 → z₂ = z₃)) :
    IsFutureCausal (t.rfold k z₃ - t.rfold k z₁) ∧
      ((t.rfold k z₃ - t.rfold k z₁).1 = 0 → z₁ = z₃) := by
  have he : t.rfold k z₃ - t.rfold k z₁ =
      (t.rfold k z₃ - t.rfold k z₂) + (t.rfold k z₂ - t.rfold k z₁) := by abel
  rw [he]
  refine ⟨isFutureCausal_add h₂.1 h₁.1, fun h0 => ?_⟩
  have a₁ := h₁.1.1
  have a₂ := h₂.1.1
  rw [Prod.fst_add] at h0
  rw [h₁.2 (by linarith), h₂.2 (by linarith)]

/-- **Along a causal curve read in the side chart `k`, the unfolded hyperboloid point moves
causally**: if `c` is causally non-decreasing on `[a, b]` and the sign of `⟨n_k, c⟩` is that of a
continuous `g`, then `rfold_k (c b) − rfold_k (c a)` is future causal, and zero in time only if
`c a = c b`. A crossing of the side `k` is cut at a zero of `g` (the intermediate value theorem),
where `rfold_k` is the identity and `σ_k` both. -/
theorem rfold_step {k : Fin 3} {c : ℝ → 𝕄} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hgc : ∀ u ∈ Icc a b, ∃ r > 0, 𝐁 (t.n k) (c u) = r * g u)
    (hc : ∀ u₁ ∈ Icc a b, ∀ u₂ ∈ Icc a b, u₁ ≤ u₂ → IsFutureCausal (c u₂ - c u₁)) :
    IsFutureCausal (t.rfold k (c b) - t.rfold k (c a)) ∧
      ((t.rfold k (c b) - t.rfold k (c a)).1 = 0 → c a = c b) := by
  have hpos : ∀ u ∈ Icc a b, 0 ≤ g u → 0 ≤ 𝐁 (t.n k) (c u) := fun u hu h => by
    obtain ⟨r, hr, e⟩ := hgc u hu
    rw [e]; exact mul_nonneg hr.le h
  have hneg : ∀ u ∈ Icc a b, g u ≤ 0 → 𝐁 (t.n k) (c u) ≤ 0 := fun u hu h => by
    obtain ⟨r, hr, e⟩ := hgc u hu
    rw [e]; nlinarith
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  by_cases hga : 0 ≤ g a <;> by_cases hgb : 0 ≤ g b
  · exact t.rfold_sub_of_nonneg (hpos a ha hga) (hpos b hb hgb) (hc a ha b hb hab)
  · obtain ⟨s', hs', hz⟩ := intermediate_value_Icc' hab hg ⟨(not_le.1 hgb).le, hga⟩
    exact t.rfold_sub_trans
      (t.rfold_sub_of_nonneg (hpos a ha hga) (hpos s' hs' hz.ge) (hc a ha s' hs' hs'.1))
      (t.rfold_sub_of_nonpos (hneg s' hs' hz.le) (hneg b hb (not_le.1 hgb).le)
        (hc s' hs' b hb hs'.2))
  · obtain ⟨s', hs', hz⟩ := intermediate_value_Icc hab hg ⟨(not_le.1 hga).le, hgb⟩
    exact t.rfold_sub_trans
      (t.rfold_sub_of_nonpos (hneg a ha (not_le.1 hga).le) (hneg s' hs' hz.le)
        (hc a ha s' hs' hs'.1))
      (t.rfold_sub_of_nonneg (hpos s' hs' hz.ge) (hpos b hb hgb) (hc s' hs' b hb hs'.2))
  · exact t.rfold_sub_of_nonpos (hneg a ha (not_le.1 hga).le) (hneg b hb (not_le.1 hgb).le)
      (hc a ha b hb hab)

/-- **The time of the fold increases along future causal curves**, strictly between distinct
points: `y ↦ (dsHat (fold y))₀` is non-decreasing near every parameter of a future causal curve
of the double, and constant on a step only if the step is trivial. -/
theorem fold_time_local {γ : ℝ → t.DSDouble} (hγ : t.dsDoubleStructure.IsFutureCausalCurve γ)
    (s : ℝ) : ∃ ε > 0, ∀ a ∈ Ioo (s - ε) (s + ε), ∀ b ∈ Ioo (s - ε) (s + ε), a ≤ b →
      (dsHat (t.fold (γ a))).1 ≤ (dsHat (t.fold (γ b))).1 ∧
        ((dsHat (t.fold (γ a))).1 = (dsHat (t.fold (γ b))).1 → γ a = γ b) := by
  obtain ⟨hγc, hγ⟩ := hγ
  obtain ⟨e, he, ε, hε, H⟩ := hγ s
  obtain ⟨k, rfl⟩ := he
  refine ⟨ε, hε, fun a ha b hb hab => ?_⟩
  have hsub : Icc a b ⊆ Ioo (s - ε) (s + ε) := fun u hu =>
    ⟨by linarith [ha.1, hu.1], by linarith [hb.2, hu.2]⟩
  have hU : ∀ u ∈ Icc a b, γ u ∈ t.U k := fun u hu => by
    rw [← t.devK_source]; exact (H u (hsub hu)).1
  have hds : ∀ u ∈ Icc a b, t.devK k (γ u) ∈ HS.piece 2 .deSitter := fun u hu =>
    t.dsDoubleStructure_chart_mem_deSitter ⟨k, rfl⟩ (H u (hsub hu)).1
  set c : ℝ → 𝕄 := fun u => dsHat (t.devK k (γ u)) with hcdef
  have hcf : ∀ u ∈ Icc a b, dsHat (t.fold (γ u)) = t.rfold k (c u) := fun u hu => by
    rw [hcdef]; dsimp only
    rw [t.devK_apply (hU u hu), t.rfold_dsHat_devRay]
  have hcont : ContinuousOn (fun u => 𝐁 (t.n k) (t.devK k (γ u) : 𝕄)) (Icc a b) :=
    (continuous_minkB_fix (t.n k)).comp_continuousOn
      (continuous_subtype_val.comp_continuousOn ((t.devK k).continuousOn.comp
        hγc.continuousOn fun u hu => (H u (hsub hu)).1))
  have hscal : ∀ u ∈ Icc a b, ∃ r > 0, 𝐁 (t.n k) (c u) = r * 𝐁 (t.n k) (t.devK k (γ u) : 𝕄) :=
    fun u hu => by
      have hQ : 0 < Causal.Flat.minkQ (t.devK k (γ u) : 𝕄) := hds u hu
      refine ⟨(Real.sqrt (Causal.Flat.minkQ (t.devK k (γ u) : 𝕄)))⁻¹, inv_pos.2 (Real.sqrt_pos.2 hQ), ?_⟩
      rw [hcdef]; dsimp only
      rw [dsHat, minkB_smul_right]
  have hcaus : ∀ u₁ ∈ Icc a b, ∀ u₂ ∈ Icc a b, u₁ ≤ u₂ → IsFutureCausal (c u₂ - c u₁) :=
    fun u₁ h₁ u₂ h₂ h12 => ((H u₁ (hsub h₁)).2 u₂ (hsub h₂) h12).2.2
  obtain ⟨hF, hE⟩ := t.rfold_step hab hcont hscal hcaus
  have ha' : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb' : b ∈ Icc a b := right_mem_Icc.2 hab
  rw [hcf a ha', hcf b hb']
  refine ⟨by have := hF.1; rw [Prod.fst_sub] at this; linarith, fun he => ?_⟩
  have h0 := hE (by rw [Prod.fst_sub, he, sub_self])
  have hd : t.devK k (γ a) = t.devK k (γ b) := (dsHat_eq_iff (hds a ha') (hds b hb')).1 h0
  exact (t.devK k).injOn (H a (hsub ha')).1 (H b (hsub hb')).1 hd

/-- **No closed causal curve**: the time of the fold, `y ↦ (dsHat (fold y))₀`, is non-decreasing
along every future causal curve and strictly so between distinct points; on a closed curve it is
constant, so the curve is locally constant, hence constant. -/
theorem noCCC_double : ¬ t.dsDoubleStructure.HasCCC := by
  rintro ⟨γ, hγ, hper, s₁, s₂, hne⟩
  set h : t.DSDouble → ℝ := fun y => (dsHat (t.fold y)).1 with hdef
  have hloc := t.fold_time_local hγ
  have hmon : Monotone (h ∘ γ) := monotone_of_local fun s => by
    obtain ⟨ε, hε, H⟩ := hloc s
    exact ⟨ε, hε, fun a ha b hb hab => (H a ha b hb hab).1⟩
  have hp : Function.Periodic (h ∘ γ) 1 := fun s => by
    show h (γ (s + 1)) = h (γ s); rw [hper s]
  have hconst : ∀ s, h (γ s) = h (γ 0) := fun s => by
    have h1 : h (γ (s - ⌊s⌋)) = h (γ s) := by
      have := hp.sub_int_mul_eq ⌊s⌋ (x := s)
      simpa using this
    have h0 : h (γ 0) ≤ h (γ (s - ⌊s⌋)) := hmon (by linarith [Int.floor_le s])
    have h2 : h (γ (s - ⌊s⌋)) ≤ h (γ 1) := hmon (by linarith [Int.lt_floor_add_one s])
    have h3 : h (γ 1) = h (γ 0) := by
      have := hp 0; simpa using this
    linarith
  have hlc : IsLocallyConstant γ := by
    refine (IsLocallyConstant.iff_eventually_eq γ).2 fun s => ?_
    obtain ⟨ε, hε, H⟩ := hloc s
    have hs : s ∈ Ioo (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
    filter_upwards [isOpen_Ioo.mem_nhds hs] with a ha
    rcases le_total a s with has | has
    · exact (H a ha s hs has).2 (by have := hconst a; have := hconst s; simp only [hdef] at *; linarith)
    · exact ((H s hs a ha has).2 (by have := hconst a; have := hconst s; simp only [hdef] at *; linarith)).symm
  exact hne (hlc.apply_eq_of_preconnectedSpace s₁ s₂)

/-- **The double is causal** (`bbsdef:Hcausal`). -/
theorem isCausal_double : t.dsDoubleStructure.IsCausal :=
  ⟨t.noHighDegreeAt_double, t.noCCC_double⟩

/-! ## 5. Case (4) of `bbsthm:thierry` -/

/-- **The double of every de Sitter triangle with time-like sides is in case (4) of
`bbsthm:thierry`, a white hole with a black hole** (l.2191–2192, the inclusive reading). -/
theorem double_thierryWhiteBlack :
    IsSingularHSSurface t.DSDouble t.dsDoubleStructure ∧ Nonempty (t.DSDouble ≃ₜ Sph2) ∧
      t.dsDoubleStructure.IsCausal ∧ t.dsDoubleStructure.IsPositiveGlue ∧
      t.dsDoubleStructure.IsPositiveGlueEvery ∧ ¬ t.dsDoubleStructure.IsPositive ∧
      t.dsDoubleStructure.AtMostOneHypRegion ∧ t.dsDoubleStructure.ThierryWhiteBlack ∧
      ¬ t.dsDoubleStructure.ThierryRegular ∧ ¬ t.dsDoubleStructure.ThierryHoles ∧
      ¬ t.dsDoubleStructure.ThierryBigBang ∧
      t.dsDoubleStructure.hypRegions true = ∅ ∧ t.dsDoubleStructure.hypRegions false = ∅ ∧
      t.dsDoubleStructure.dsRegions = {univ} ∧ t.dsDoubleStructure.dsPart = univ := by
  obtain ⟨hS, -, hpg, hpge, -⟩ := t.isSingularHSSurface_double
  obtain ⟨i, hf⟩ := t.exists_isFutureBTZLikeAt_double
  obtain ⟨j, hp⟩ := t.exists_isPastBTZLikeAt_double
  have hwb : t.dsDoubleStructure.ThierryWhiteBlack :=
    ⟨t.hypRegions_double true, t.hypRegions_double false, ⟨_, hp⟩, ⟨_, hf⟩⟩
  obtain ⟨-, -, h3, -, h5, h6⟩ :=
    SingularHSStructure.thierry_cases_pairwise_exclusive (A := t.dsDoubleStructure)
  refine ⟨hS, ⟨t.homeoSph2⟩, t.isCausal_double, hpg, hpge, t.noIsPositive_double,
    fun b => by rw [t.hypRegions_double]; exact subsingleton_empty, hwb,
    fun h => h3 ⟨h, hwb⟩, fun h => h5 ⟨h, hwb⟩, fun h => h6 ⟨h, hwb⟩,
    t.hypRegions_double true, t.hypRegions_double false, t.dsRegions_double, t.dsPart_double⟩

end DSTriangle

/-! ## 6. No BTZ-like link at a tachyon -/

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

/-- **A point with a link of degree `2` has no link of degree `0`**, in particular no BTZ-like
or extreme BTZ-like link (`GX.SingularHSStructure.IsApexLink.degree_eq`). -/
theorem noBTZLikeAt_of_degree_two {x : M} {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (hC : A.IsApexLink x C) (hd : C.linkType.degree = 2) :
    ¬ A.IsFutureBTZLikeAt x ∧ ¬ A.IsPastBTZLikeAt x := by
  have key : ∀ (L₁ : Type) (_ : TopologicalSpace L₁) (C₁ : GammaLinkCircle L₁),
      A.IsApexLink x C₁ → C₁.linkType.degree = 0 → False := fun L₁ _ C₁ h₁ h0 => by
    have := h₁.degree_eq hC (by rw [hd]; norm_num)
    rw [h0, hd] at this
    exact absurd this (by norm_num)
  refine ⟨fun ⟨L₁, _, C₁, h₁, ht⟩ => key L₁ inferInstance C₁ h₁ ?_,
    fun ⟨L₁, _, C₁, h₁, ht⟩ => key L₁ inferInstance C₁ h₁ ?_⟩ <;>
    rcases ht with ht | ht <;> rw [GammaLinkCircle.hasType_iff.1 ht] <;> rfl

end SingularHSStructure

/-! ## 7. The kite: the printed white hole and black hole -/

/-- **The kite double is in case (4) of `bbsthm:thierry`** (l.2191–2192; the white hole–black hole
spacetime of l.2250–2251): a singular HS-surface `≃ₜ 𝕊²`, causal, positive of record
(`IsPositiveGlue`, DEC-250 (b)) and not positive in the library's convention, with no hyperbolic
region and the whole double as its one de Sitter region; a black hole (`IsFutureBTZLikeAt`) over
`p`, a white hole (`IsPastBTZLikeAt`) over `q′`, a tachyon over `q`; every BTZ-like point, past or
future, is over `p` or `q′`. -/
theorem dsKiteDouble_thierryWhiteBlack :
    IsSingularHSSurface dsKite.DSDouble dsKiteDouble ∧ Nonempty (dsKite.DSDouble ≃ₜ Sph2) ∧
      dsKiteDouble.IsCausal ∧ dsKiteDouble.IsPositiveGlue ∧ ¬ dsKiteDouble.IsPositive ∧
      dsKiteDouble.AtMostOneHypRegion ∧ dsKiteDouble.ThierryWhiteBlack ∧
      ¬ dsKiteDouble.ThierryRegular ∧ ¬ dsKiteDouble.ThierryHoles ∧
      ¬ dsKiteDouble.ThierryBigBang ∧
      dsKiteDouble.hypRegions true = ∅ ∧ dsKiteDouble.hypRegions false = ∅ ∧
      dsKiteDouble.dsRegions = {univ} ∧
      dsKiteDouble.IsFutureBTZLikeAt (dsKite.vertex 0) ∧
      dsKiteDouble.IsPastBTZLikeAt (dsKite.vertex 2) ∧
      (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
        dsKiteDouble.IsApexLink (dsKite.vertex 1) C ∧ C.HasType (.spacelike false 2) ∧
          C.IsSpacelikeNegative ∧ C.IsPositiveGlue ∧ ¬ C.IsPositive) ∧
      ∀ x, dsKiteDouble.IsFutureBTZLikeAt x ∨ dsKiteDouble.IsPastBTZLikeAt x →
        x = dsKite.vertex 0 ∨ x = dsKite.vertex 2 := by
  obtain ⟨hS, hh, hc, hpg, -, hnP, hm, hwb, h1, h2, h3, ht, hf, hds, -⟩ :=
    dsKite.double_thierryWhiteBlack
  obtain ⟨-, -, -, hF, hP, -, -⟩ := dsKiteDouble_isSingularHSSurface
  obtain ⟨L, _, C, hC, hty, hn, hg, -, hnp⟩ := dsKiteDouble_isApexLink_q
  refine ⟨hS, hh, hc, hpg, hnP, hm, hwb, h1, h2, h3, ht, hf, hds, hF, hP,
    ⟨L, inferInstance, C, hC, hty, hn, hg, hnp⟩, fun x hx => ?_⟩
  have hd : C.linkType.degree = 2 := by rw [GammaLinkCircle.hasType_iff.1 hty]; rfl
  have hsing : x ∈ dsKiteDouble.sing := by
    rcases hx with ⟨L₁, _, C₁, h₁, -⟩ | ⟨L₁, _, C₁, h₁, -⟩ <;> exact h₁.mem_sing
  obtain ⟨i, rfl⟩ := hsing
  fin_cases i
  · exact Or.inl rfl
  · exfalso
    obtain ⟨n1, n2⟩ := SingularHSStructure.noBTZLikeAt_of_degree_two hC hd
    rcases hx with hx | hx
    · exact n1 hx
    · exact n2 hx
  · exact Or.inr rfl

end GX
