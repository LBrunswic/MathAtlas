import GX.BBS.RestrictOpen

/-!
# BBS § 6.5, the frontier of the image of a Cauchy embedding is `S⁺ ⊔ S⁻`, each closed, achronal and edgeless, and the image lies between them

Target `T-bbs-s6-bordgh` (`roadmap/roadmap.toml`; DEC-213, DEC-214, DEC-273 (b), DEC-274 (a),
DEC-276 (a), (b); `papers/bbs/NOTES-3+1.md` N18 § 3, N19 § 1–2). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.2635–2647. Imports the strict `GX.BBS.RestrictOpen`
(through it `GX.BBS.CauchyConvex`, `GX.BBS.Achronal` and lean-causal's `LocateExtension`,
`LadderLocal`, `CurvesExtendSecondCountable`; DEC-33: no `Causal.*` import). 0 `sorry`, standard
axioms only.

* **`bbscor:bordgh`** — `colI_v1.tex:2635` — in the ruled reading DEC-276 (a), (b) (with
  DEC-274 (a) for the convexity it uses): `GX.SingularChartStructure.IsCauchyEmbeddingFor.bordgh`
  (the frontier of `i(M)` is `S⁺ ∪ S⁻`, disjoint, each closed, achronal for FutPast's time-like
  curves and for the Causality, edgeless, and the domain clause as three inclusions), and the
  printed equality `…IsCauchyEmbeddingFor.range_eq_Iminus_inter_Iplus` under its hypothesis.

> The boundary of the image of a Cauchy embedding $i: M \to M'$
> is the union of two closed edgeless achronal subsets $S^+$, $S^-$ of $M'$,
> and $i(M)$ is the intersection between the past of $S^+$ and the future of $S^-$. (l.2637–2639)
>
> Each of $S^+$, $S^-$ might be empty, and is not necessarily connected. (l.2642)
>
> This is a general property of causally convex open subsets: $S^+$ (resp. $S^-$) is the set of
> elements in the boundary of $i(M)$ whose past (resp. future) intersects $i(M)$. The proof is
> straightforward and left to the reader. (l.2645–2646)

## Main declarations

* § 1, for any Causality `D` and set `U`: `GX.bordPlus D U` (`S⁺`, the frontier points whose
  chronological past meets `U`, l.2645) and `GX.bordMinus D U := bordPlus D.dual U`; for `U` open and
  causally convex: `disjoint_bordPlus_bordMinus`, `isAchronal_bordPlus`, `isAchronal_bordMinus`,
  `Iminus_bordPlus_inter_Iplus_bordMinus_subset` (`I⁻(S⁺) ∩ I⁺(S⁻) ⊆ U`); for `U` open under causal
  arc-connectedness: `inter_Iminus_compl_subset` (`U ∩ I⁻(Uᶜ) ⊆ I⁻(S⁺)`, by the first exit of a
  chronal curve), `inter_Iplus_compl_subset`, and `eq_Iminus_bordPlus_inter_Iplus_bordMinus`;
  **the covering** `frontier_subset_bordPlus_union_bordMinus` (a Cauchy surface `T ⊆ U` of points of
  `Z⁻ ∩ Z⁺`, push-up, `N` T1 and second countable); `isClosed_bordPlus`, `isClosed_bordMinus` (from
  the partition); `isEdgeCond_of_frontier` (a continuous curve from one side of `U` to the other
  meets `∂U`, `exists_mem_frontier_of_isPreconnected`).
* § 2, in a singular κ-structure `B` with a Causality of record `D`: `isAchronal_of_causality`,
  `isEdgeless_bordPlus`, `isEdgeless_bordMinus` (FutPast's `IsEdgeless`, DEC-257, in the
  neighbourhood `I⁺(u)`, resp. `I⁻(u)`, of the point); **the corollary**
  `IsCauchyEmbeddingFor.bordgh` and `IsCauchyEmbeddingFor.range_eq_Iminus_inter_Iplus`.
* § 3 instances: the slab `|t| < 1` of the flat sheet (T-bbs-s6-restrict) meets every hypothesis,
  with `S⁺ = {t = 1}`, `S⁻ = {t = −1}`, both non-empty, and the printed equality
  (`GX.slab_bordgh_instance`, `GX.slab_bordPlus`, `GX.slab_bordMinus`, `GX.frontier_range_slab`);
  the identity of the sheet is a Cauchy embedding with `S^± = ∅`, where the printed equality fails
  (`GX.sheet_id_range_ne_Iminus_inter_Iplus`).
* § 4 the diamond of N18 § 3: `GX.diamond_frontier_not_covered`, in Minkowski `2+1` the open
  causally convex `I⁺(p) ∩ I⁻(q)` has a frontier point in neither `S⁺` nor `S⁻`: the « general
  property of causally convex open subsets » claimed in the proof (l.2645) fails; the Cauchy clause is
  what the covering uses.

## Hypothesis checklist

| BBS | here |
|---|---|
| `i : M → M'` a Cauchy embedding | ✓ `A.IsCauchyEmbeddingFor B C D i S` (DEC-273 (b)) |
| `M'` a singular AdS spacetime | ⚠ weakened: every κ, every singular κ-structure (DEC-214) |
| `M'` Hausdorff, second countable; `D` causal | ⚠ strengthened, DEC-274 (a): `[T2Space N]`, `[SecondCountableTopology N]`, `D.IsCausal`, those of `bbslem:causalconvex`, which the proof invokes (« causally convex open subsets ») |
| push-up `u ≪ y ≤ x ⇒ u ≪ x` | ⚠ strengthened, DEC-276 (a): `D.LocallyPushUp` (global push-up by `pushUp_of_locallyPushUp` and causal arc-connectedness); used only for the covering |
| chronal neighbours at `i(S)` | ⚠ strengthened, DEC-276 (a): `i '' S ⊆ D.Zminus ∩ D.Zplus`; used only for the covering |
| « boundary » | ✓ `frontier (range i)`; « union » proved with disjointness |
| « closed edgeless achronal » | ✓ `IsClosed`; FutPast's `B.IsEdgeless` and `B.IsAchronal` (DEC-257) and lean-causal's `D.IsAchronal` |
| `S⁺` (resp. `S⁻`) the frontier points whose past (future) meets `i(M)` (l.2645) | ✓ `bordPlus D (range i)`, `bordMinus D (range i)`, past and future chronological |
| « $i(M)$ is the intersection between the past of $S^+$ and the future of $S^-$ » | ⚠ reading DEC-276 (b): three inclusions, « the past of » as `I⁻`; the equality under « every point of `i(M)` has a chronological future and past leaving `i(M)` » |

## SCOPE (disclosed)

* **Reading DEC-276 (b).** As printed, the equality is imprecise: it fails when `S⁺` or `S⁻` is
  empty and `i(M)` is not, which l.2642 allows: the onto case (`sheet_id_range_ne_Iminus_inter_Iplus`). The
  inclusion `I⁻(S⁺) ∩ I⁺(S⁻) ⊆ i(M)` holds always, and `i(M) ∩ I⁻(i(M)ᶜ) ⊆ I⁻(S⁺)` with its dual.
* **The proof's « general property » fails** (§ 4, N18 § 3); the covering uses the Cauchy
  surface `i(S)`, push-up and the chronal neighbours of `i(S)` (DEC-276 (a)). The § 6 class
  has local push-up at κ = −1: `GX.SingularChartStructure.locallyPushUp_particle` and
  `…IsCauchyEmbeddingFor.bordgh_particle` (`GX.Lorentz.ParticleCausalLocal`).
* For an open causally convex `U` in any Causality `D`, with no Cauchy hypothesis: disjointness,
  closedness given the covering, achronality for `D`, and `I⁻(S⁺) ∩ I⁺(S⁻) ⊆ U`. The two one-sided
  inclusions `U ∩ I⁻(Uᶜ) ⊆ I⁻(S⁺)` and its dual further assume `D.CausallyArcConnected`;
  edgelessness and FutPast achronality assume that `D` is a Causality of record of a singular
  κ-structure `B` (`D.toPrecausality = B.precausality`). Both hold for the image of a Cauchy
  embedding (`causallyArcConnected`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`.
-/

noncomputable section

open Set Filter Topology Function
open Set.Notation

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The two halves of the frontier of an open set -/

section General

variable {N : Type*} [TopologicalSpace N]

/-- **`S⁺` of a set `U`** (l.2645): the points of the frontier of `U` whose chronological past
meets `U`. -/
def bordPlus (D : Causal.Causality N) (U : Set N) : Set N :=
  {x | x ∈ frontier U ∧ ∃ u ∈ U, D.lt ⊤ u x}

/-- **`S⁻`** (l.2645): the points of the frontier whose chronological future meets `U`; the `S⁺` of
the time reversal. -/
def bordMinus (D : Causal.Causality N) (U : Set N) : Set N := bordPlus D.dual U

theorem mem_bordPlus {D : Causal.Causality N} {U : Set N} {x : N} :
    x ∈ bordPlus D U ↔ x ∈ frontier U ∧ ∃ u ∈ U, D.lt ⊤ u x := Iff.rfl

theorem mem_bordMinus {D : Causal.Causality N} {U : Set N} {x : N} :
    x ∈ bordMinus D U ↔ x ∈ frontier U ∧ ∃ u ∈ U, D.lt ⊤ x u := Iff.rfl

theorem bordMinus_dual (D : Causal.Causality N) (U : Set N) :
    bordMinus D.dual U = bordPlus D U := rfl

/-- A preconnected set meeting an open set and its complement meets its frontier. -/
theorem exists_mem_frontier_of_isPreconnected {U K : Set N} (hU : IsOpen U)
    (hK : IsPreconnected K) (h1 : (K ∩ U).Nonempty) (h2 : (K \ U).Nonempty) :
    (K ∩ frontier U).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hne
  haveI := Subtype.preconnectedSpace hK
  rcases isClopen_iff.1 (isClopen_preimage_val hU hne.symm) with h | h
  · obtain ⟨x, hxK, hxU⟩ := h1
    have hx : (⟨x, hxK⟩ : K) ∈ (K ↓∩ U) := hxU
    rw [h] at hx
    exact hx
  · obtain ⟨x, hxK, hxU⟩ := h2
    have hx : (⟨x, hxK⟩ : K) ∈ (K ↓∩ U) := by rw [h]; trivial
    exact hxU hx

variable {D : Causal.Causality N} {U : Set N}

/-- Causal convexity is invariant under time reversal. -/
theorem causallyConvexIn_dual_iff :
    D.dual.CausallyConvexIn U ⊤ ↔ D.CausallyConvexIn U ⊤ := by
  constructor
  · rintro ⟨hsub, h⟩
    exact ⟨hsub, fun p hp q hq x hx => h q hq p hp ⟨hx.2, hx.1⟩⟩
  · rintro ⟨hsub, h⟩
    exact ⟨hsub, fun p hp q hq x hx => h q hq p hp ⟨hx.2, hx.1⟩⟩

/-- In a causally convex `U`, a point chronologically between two points of `closure U` is in `U`. -/
theorem mem_of_lt_of_lt_closure (hconv : D.CausallyConvexIn U ⊤) {s s' x : N}
    (hs : s ∈ closure U) (hs' : s' ∈ closure U) (h1 : D.lt ⊤ s x) (h2 : D.lt ⊤ x s') : x ∈ U := by
  obtain ⟨u, hu, huU⟩ := mem_closure_iff.1 hs _ (D.isOpen_lt_left ⊤ x) h1
  obtain ⟨u', hu', hu'U⟩ := mem_closure_iff.1 hs' _ (D.isOpen_lt_right ⊤ x) h2
  have hu1 : D.lt ⊤ u x := hu
  have hu2 : D.lt ⊤ x u' := hu'
  exact hconv.2 u huU u' hu'U
    ⟨Causal.Precausality.mem_Jminus_singleton.2 (D.le_of_lt hu2),
      Causal.Precausality.mem_Jplus_singleton.2 (D.le_of_lt hu1)⟩

/-- **`S⁺ ∩ S⁻ = ∅`** for an open causally convex `U`. -/
theorem disjoint_bordPlus_bordMinus (hU : IsOpen U) (hconv : D.CausallyConvexIn U ⊤) :
    Disjoint (bordPlus D U) (bordMinus D U) := by
  rw [Set.disjoint_left]
  rintro x ⟨hxf, u, hu, hux⟩ ⟨-, u', hu', hxu'⟩
  rw [hU.frontier_eq] at hxf
  exact hxf.2 (mem_of_lt_of_lt_closure hconv (subset_closure hu) (subset_closure hu') hux hxu')

/-- **`S⁺` is achronal** for an open causally convex `U`. -/
theorem isAchronal_bordPlus (hU : IsOpen U) (hconv : D.CausallyConvexIn U ⊤) :
    D.IsAchronal (bordPlus D U) := by
  rintro x ⟨hxf, u, hu, hux⟩ y ⟨hyf, -⟩ hxy
  rw [hU.frontier_eq] at hxf
  exact hxf.2 (mem_of_lt_of_lt_closure hconv (subset_closure hu) (frontier_subset_closure hyf)
    hux hxy)

/-- **`S⁻` is achronal.** -/
theorem isAchronal_bordMinus (hU : IsOpen U) (hconv : D.CausallyConvexIn U ⊤) :
    D.IsAchronal (bordMinus D U) := by
  have h := isAchronal_bordPlus (D := D.dual) hU (causallyConvexIn_dual_iff.2 hconv)
  exact fun x hx y hy hxy => h y hy x hx hxy

/-- **The domain clause, the inclusion that always holds**: `I⁻(S⁺) ∩ I⁺(S⁻) ⊆ U`. -/
theorem Iminus_bordPlus_inter_Iplus_bordMinus_subset (hconv : D.CausallyConvexIn U ⊤) :
    D.Iminus ⊤ (bordPlus D U) ∩ D.Iplus ⊤ (bordMinus D U) ⊆ U := by
  rintro x ⟨⟨s, ⟨hsf, -⟩, hxs⟩, ⟨s', ⟨hs'f, -⟩, hs'x⟩⟩
  exact mem_of_lt_of_lt_closure hconv (frontier_subset_closure hs'f) (frontier_subset_closure hsf)
    hs'x hxs

/-- **The domain clause, one-sided**: `U ∩ I⁻(Uᶜ) ⊆ I⁻(S⁺)`. -/
theorem inter_Iminus_compl_subset (hU : IsOpen U) (hC : D.CausallyArcConnected) :
    U ∩ D.Iminus ⊤ Uᶜ ⊆ D.Iminus ⊤ (bordPlus D U) := by
  rintro u ⟨hu, z, hz, huz⟩
  obtain ⟨c, hc, h0, h1⟩ := (hC ⊤ le_rfl u z).2.1 huz
  obtain ⟨γ, hγ, hmem, hγ1, hγ0⟩ :=
    Causal.Causality.ChronalCurveOn.exists_firstExit hc hU (h0 ▸ hu) (h1 ▸ hz)
  have hlt : D.lt ⊤ u (γ 1) := by
    have := hγ.lt_of_lt le_rfl zero_lt_one le_rfl
    rwa [hγ0, h0] at this
  have hf : γ 1 ∈ frontier U :=
    Causal.Causality.futureBoundary_subset_frontier hU ⟨hγ1, γ, hγ, hmem, rfl⟩
  exact ⟨γ 1, ⟨hf, u, hu, hlt⟩, hlt⟩

/-- **The domain clause, one-sided, past**: `U ∩ I⁺(Uᶜ) ⊆ I⁺(S⁻)`. -/
theorem inter_Iplus_compl_subset (hU : IsOpen U) (hC : D.CausallyArcConnected) :
    U ∩ D.Iplus ⊤ Uᶜ ⊆ D.Iplus ⊤ (bordMinus D U) := by
  exact inter_Iminus_compl_subset (D := D.dual) hU
    (Causal.Causality.dual_causallyArcConnectedOn.2 hC)

/-- **The printed equality** `U = I⁻(S⁺) ∩ I⁺(S⁻)`, when every point of `U` has its chronological
future and past leaving `U`. -/
theorem eq_Iminus_bordPlus_inter_Iplus_bordMinus (hU : IsOpen U) (hconv : D.CausallyConvexIn U ⊤)
    (hC : D.CausallyArcConnected)
    (hleave : ∀ x ∈ U, (∃ z ∉ U, D.lt ⊤ x z) ∧ ∃ z ∉ U, D.lt ⊤ z x) :
    U = D.Iminus ⊤ (bordPlus D U) ∩ D.Iplus ⊤ (bordMinus D U) := by
  refine Subset.antisymm (fun x hx => ⟨?_, ?_⟩) (Iminus_bordPlus_inter_Iplus_bordMinus_subset hconv)
  · obtain ⟨z, hz, hxz⟩ := (hleave x hx).1
    exact inter_Iminus_compl_subset hU hC ⟨hx, z, hz, hxz⟩
  · obtain ⟨z, hz, hzx⟩ := (hleave x hx).2
    exact inter_Iplus_compl_subset hU hC ⟨hx, z, hz, hzx⟩

/-- **`∂U ⊆ S⁺ ∪ S⁻`** for an open `U` containing a Cauchy surface `T` of points with chronological
neighbours in both directions, under push-up. -/
theorem frontier_subset_bordPlus_union_bordMinus [T1Space N] [SecondCountableTopology N]
    (hU : IsOpen U) (hP : D.PushUp) {T : Set N} (hTU : T ⊆ U) (hT : D.IsCauchySurface T)
    (hZ : T ⊆ D.Zminus ∩ D.Zplus) :
    frontier U ⊆ bordPlus D U ∪ bordMinus D U := by
  intro x hx
  rcases Causal.Causality.IsCauchySurface.cover_of_t1_secondCountable hT x with
    ⟨y, hy, hyx⟩ | ⟨y, hy, hxy⟩
  · obtain ⟨u, hu, huU⟩ := (hZ hy).1 U (hU.mem_nhds (hTU hy))
    have hx' : x ∈ D.Iplus ⊤ {u} := (hP ⊤ u).1.1
      ⟨y, Causal.Precausality.mem_Iplus_singleton.2
        (Causal.Precausality.mem_Iminus_singleton.1 hu), hyx⟩
    exact Or.inl ⟨hx, u, huU, Causal.Precausality.mem_Iplus_singleton.1 hx'⟩
  · obtain ⟨u, hu, huU⟩ := (hZ hy).2 U (hU.mem_nhds (hTU hy))
    have hx' : x ∈ D.Iminus ⊤ {u} := (hP ⊤ u).1.2
      ⟨y, Causal.Precausality.mem_Iminus_singleton.2
        (Causal.Precausality.mem_Iplus_singleton.1 hu), hxy⟩
    exact Or.inr (mem_bordMinus.2 ⟨hx, u, huU, Causal.Precausality.mem_Iminus_singleton.1 hx'⟩)

/-- **`S⁺` is closed** once `∂U = S⁺ ⊔ S⁻`. -/
theorem isClosed_bordPlus (hcov : frontier U ⊆ bordPlus D U ∪ bordMinus D U)
    (hdisj : Disjoint (bordPlus D U) (bordMinus D U)) : IsClosed (bordPlus D U) := by
  have heq : bordPlus D U = frontier U ∩ (D.Iminus ⊤ U)ᶜ := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, fun ⟨u, hu, hxu⟩ =>
        Set.disjoint_left.1 hdisj hx (mem_bordMinus.2 ⟨hx.1, u, hu, hxu⟩)⟩
    · rintro ⟨hxf, hxI⟩
      rcases hcov hxf with h | h
      · exact h
      · obtain ⟨-, u, hu, hxu⟩ := mem_bordMinus.1 h
        exact absurd ⟨u, hu, hxu⟩ hxI
  rw [heq]
  exact isClosed_frontier.inter
    (Causal.Causality.isOpen_Iminus (C := D) (U := ⊤) (A := U)).isClosed_compl

/-- **`S⁻` is closed** once `∂U = S⁺ ⊔ S⁻`. -/
theorem isClosed_bordMinus (hcov : frontier U ⊆ bordPlus D U ∪ bordMinus D U)
    (hdisj : Disjoint (bordPlus D U) (bordMinus D U)) : IsClosed (bordMinus D U) := by
  refine isClosed_bordPlus (D := D.dual) (fun x hx => ?_) hdisj.symm
  rcases hcov hx with h | h
  exacts [Or.inr h, Or.inl h]

/-- **The edge condition from the frontier**: if every curve of `Γc` is continuous on `[0, 1]`, the
frontier of the open `U` inside `V` lies in `S`, and the past and future of `x` in `V` lie on
opposite sides of `U`, then the edge condition holds at `x` in `V`. -/
theorem isEdgeCond_of_frontier {Γp Γc : (ℝ → N) → Prop} {S V : Set N} {x : N} (hU : IsOpen U)
    (hc : ∀ γ, Γc γ → ContinuousOn γ (Icc 0 1)) (hVS : V ∩ frontier U ⊆ S)
    (hsep : ∀ y ∈ pastFor Γp V x, ∀ z ∈ futFor Γp V x, (y ∈ U ∧ z ∉ U) ∨ (y ∉ U ∧ z ∈ U)) :
    IsEdgeCond Γp Γc S V x := by
  intro γ hγ hγV h0 h1
  have hK : IsPreconnected (γ '' Icc 0 1) := isPreconnected_Icc.image γ (hc γ hγ)
  have h0m : γ 0 ∈ γ '' Icc 0 1 := mem_image_of_mem γ (left_mem_Icc.2 zero_le_one)
  have h1m : γ 1 ∈ γ '' Icc 0 1 := mem_image_of_mem γ (right_mem_Icc.2 zero_le_one)
  have hne : (γ '' Icc 0 1 ∩ frontier U).Nonempty := by
    rcases hsep _ h0 _ h1 with ⟨hy, hz⟩ | ⟨hy, hz⟩
    · exact exists_mem_frontier_of_isPreconnected hU hK ⟨_, h0m, hy⟩ ⟨_, h1m, hz⟩
    · exact exists_mem_frontier_of_isPreconnected hU hK ⟨_, h1m, hz⟩ ⟨_, h0m, hy⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, hsf⟩ := hne
  exact ⟨s, hs, hVS ⟨hγV s hs, hsf⟩⟩

end General

/-! ## 2. In a singular κ-structure -/

namespace SingularChartStructure

variable {κ : ℝ} {N : Type*} [TopologicalSpace N] {B : SingularKStructure κ N}
  {D : Causal.Causality N} {U : Set N}

section Helpers

variable {Γ : (ℝ → N) → Prop} {V : Set N} {x y : N}

omit [TopologicalSpace N] in
theorem mem_of_mem_pastFor (hy : y ∈ pastFor Γ V x) : y ∈ V := by
  obtain ⟨γ, -, hV, h0, -⟩ := hy
  exact h0 ▸ hV 0 ⟨le_rfl, zero_le_one⟩

omit [TopologicalSpace N] in
theorem mem_of_mem_futFor (hy : y ∈ futFor Γ V x) : y ∈ V := by
  obtain ⟨γ, -, hV, -, h1⟩ := hy
  exact h1 ▸ hV 1 ⟨zero_le_one, le_rfl⟩

/-- A point of the time-like past of `x` inside `V` is in `I⁻(x)` for a Causality of record. -/
theorem lt_of_mem_pastFor (hDB : D.toPrecausality = B.precausality)
    (hy : y ∈ pastFor (B.IsCurve (KLt κ)) V x) : D.lt ⊤ y x := by
  obtain ⟨γ, hγ, -, h0, h1⟩ := hy
  exact (lt_iff_of_toPrecausality hDB ⊤ y x).2
    (Relation.TransGen.single ⟨γ, hγ, fun _ _ => trivial, h0, h1⟩)

/-- A point of the time-like future of `x` inside `V` is in `I⁺(x)` for a Causality of record. -/
theorem lt_of_mem_futFor (hDB : D.toPrecausality = B.precausality)
    (hy : y ∈ futFor (B.IsCurve (KLt κ)) V x) : D.lt ⊤ x y := by
  obtain ⟨γ, hγ, -, h0, h1⟩ := hy
  exact (lt_iff_of_toPrecausality hDB ⊤ x y).2
    (Relation.TransGen.single ⟨γ, hγ, fun _ _ => trivial, h0, h1⟩)

end Helpers

/-- A set achronal for a Causality of record of `B` is achronal for FutPast's time-like curves. -/
theorem isAchronal_of_causality (hDB : D.toPrecausality = B.precausality) {S : Set N}
    (h : D.IsAchronal S) : B.IsAchronal S := by
  intro γ hγ _ h0 h1 _
  exact h (γ 0) h0 (γ 1) h1 ((lt_iff_of_toPrecausality hDB ⊤ _ _).2
    (Relation.TransGen.single ⟨γ, hγ, fun _ _ => trivial, rfl, rfl⟩))

/-- **`S⁺` is edgeless** (l.2332–2335) for an open causally convex `U`. -/
theorem isEdgeless_bordPlus (hDB : D.toPrecausality = B.precausality) (hU : IsOpen U)
    (hconv : D.CausallyConvexIn U ⊤) : B.IsEdgeless (bordPlus D U) := by
  refine ⟨(isAchronal_of_causality hDB (isAchronal_bordPlus hU hconv)).isLocallyAchronal, ?_⟩
  rintro x ⟨hxf, u, hu, hux⟩
  have hxU : x ∉ U := by rw [hU.frontier_eq] at hxf; exact hxf.2
  refine ⟨{y | D.lt ⊤ u y}, (D.isOpen_lt_right ⊤ u).mem_nhds hux,
    isEdgeCond_of_frontier hU (fun γ hγ => hγ.1) ?_ ?_⟩
  · rintro y ⟨hy, hyf⟩
    exact mem_bordPlus.2 ⟨hyf, u, hu, hy⟩
  · intro y hy z hz
    exact Or.inl ⟨mem_of_lt_of_lt_closure hconv (subset_closure hu) (frontier_subset_closure hxf)
      (mem_of_mem_pastFor hy) (lt_of_mem_pastFor hDB hy), fun hzU => hxU
        (mem_of_lt_of_lt_closure hconv (subset_closure hu) (subset_closure hzU) hux
          (lt_of_mem_futFor hDB hz))⟩

/-- **`S⁻` is edgeless** for an open causally convex `U`. -/
theorem isEdgeless_bordMinus (hDB : D.toPrecausality = B.precausality) (hU : IsOpen U)
    (hconv : D.CausallyConvexIn U ⊤) : B.IsEdgeless (bordMinus D U) := by
  refine ⟨(isAchronal_of_causality hDB (isAchronal_bordMinus hU hconv)).isLocallyAchronal, ?_⟩
  intro x hx
  obtain ⟨hxf, u, hu, hxu⟩ := mem_bordMinus.1 hx
  have hxU : x ∉ U := by rw [hU.frontier_eq] at hxf; exact hxf.2
  refine ⟨{y | D.lt ⊤ y u}, (D.isOpen_lt_left ⊤ u).mem_nhds hxu,
    isEdgeCond_of_frontier hU (fun γ hγ => hγ.1) ?_ ?_⟩
  · rintro y ⟨hy, hyf⟩
    exact mem_bordMinus.2 ⟨hyf, u, hu, hy⟩
  · intro y hy z hz
    exact Or.inr ⟨fun hyU => hxU (mem_of_lt_of_lt_closure hconv (subset_closure hyU)
      (subset_closure hu) (lt_of_mem_pastFor hDB hy) hxu),
      mem_of_lt_of_lt_closure hconv (frontier_subset_closure hxf) (subset_closure hu)
        (lt_of_mem_futFor hDB hz) (by have hzV := mem_of_mem_futFor hz; exact hzV)⟩

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M} {C : Causal.Causality M}
  {i : M → N} {S : Set M}

/-- **`bbscor:bordgh`** (l.2635–2647), in the ruled reading DEC-276 (a), (b) with DEC-274 (a): for a
Cauchy embedding into a Hausdorff second countable `N` whose Causality `D` is causal, has local
push-up, and has chronal neighbours at `i(S)`, the frontier of `i(M)` is the disjoint union of
`S⁺ = bordPlus D (range i)` and `S⁻ = bordMinus D (range i)`, each closed, achronal (FutPast's
time-like curves and `D`) and edgeless (FutPast), and `I⁻(S⁺) ∩ I⁺(S⁻) ⊆ i(M)`,
`i(M) ∩ I⁻(i(M)ᶜ) ⊆ I⁻(S⁺)`, `i(M) ∩ I⁺(i(M)ᶜ) ⊆ I⁺(S⁻)`. -/
theorem IsCauchyEmbeddingFor.bordgh [T2Space N] [SecondCountableTopology N]
    (h : A.IsCauchyEmbeddingFor B C D i S) (hD : D.IsCausal) (hpush : D.LocallyPushUp)
    (hZ : i '' S ⊆ D.Zminus ∩ D.Zplus) :
    frontier (range i) = bordPlus D (range i) ∪ bordMinus D (range i) ∧
      Disjoint (bordPlus D (range i)) (bordMinus D (range i)) ∧
      IsClosed (bordPlus D (range i)) ∧ IsClosed (bordMinus D (range i)) ∧
      B.IsAchronal (bordPlus D (range i)) ∧ B.IsAchronal (bordMinus D (range i)) ∧
      D.IsAchronal (bordPlus D (range i)) ∧ D.IsAchronal (bordMinus D (range i)) ∧
      B.IsEdgeless (bordPlus D (range i)) ∧ B.IsEdgeless (bordMinus D (range i)) ∧
      D.Iminus ⊤ (bordPlus D (range i)) ∩ D.Iplus ⊤ (bordMinus D (range i)) ⊆ range i ∧
      range i ∩ D.Iminus ⊤ (range i)ᶜ ⊆ D.Iminus ⊤ (bordPlus D (range i)) ∧
      range i ∩ D.Iplus ⊤ (range i)ᶜ ⊆ D.Iplus ⊤ (bordMinus D (range i)) := by
  have hDB : D.toPrecausality = B.precausality := h.2.2.1
  have hC := causallyArcConnected hDB
  have hP := hC.pushUp_of_locallyPushUp hpush
  have hconv := h.causallyConvexIn_range hD
  have hU : IsOpen (range i) := h.1.isOpenEmbedding.isOpen_range
  have hT : D.IsCauchySurface (i '' S) := h.2.2.2.2.2.2.2
  have hcov := frontier_subset_bordPlus_union_bordMinus hU hP (image_subset_range i S) hT hZ
  have hdisj := disjoint_bordPlus_bordMinus hU hconv
  exact ⟨Subset.antisymm hcov (union_subset (fun x hx => hx.1) (fun x hx => hx.1)), hdisj,
    isClosed_bordPlus hcov hdisj, isClosed_bordMinus hcov hdisj,
    isAchronal_of_causality hDB (isAchronal_bordPlus hU hconv),
    isAchronal_of_causality hDB (isAchronal_bordMinus hU hconv),
    isAchronal_bordPlus hU hconv, isAchronal_bordMinus hU hconv,
    isEdgeless_bordPlus hDB hU hconv, isEdgeless_bordMinus hDB hU hconv,
    Iminus_bordPlus_inter_Iplus_bordMinus_subset hconv,
    inter_Iminus_compl_subset hU hC, inter_Iplus_compl_subset hU hC⟩

/-- **`bbscor:bordgh`, the printed equality** `i(M) = I⁻(S⁺) ∩ I⁺(S⁻)` (l.2638–2639), when every
point of `i(M)` has a chronological future and past leaving `i(M)` (DEC-276 (b)). -/
theorem IsCauchyEmbeddingFor.range_eq_Iminus_inter_Iplus [T2Space N] [SecondCountableTopology N]
    (h : A.IsCauchyEmbeddingFor B C D i S) (hD : D.IsCausal)
    (hleave : ∀ x ∈ range i, (∃ z ∉ range i, D.lt ⊤ x z) ∧ ∃ z ∉ range i, D.lt ⊤ z x) :
    range i = D.Iminus ⊤ (bordPlus D (range i)) ∩ D.Iplus ⊤ (bordMinus D (range i)) := by
  exact eq_Iminus_bordPlus_inter_Iplus_bordMinus h.1.isOpenEmbedding.isOpen_range
    (h.causallyConvexIn_range hD) (causallyArcConnected h.2.2.1) hleave

end SingularChartStructure

/-! ## 3. Instance: the slab `|t| < 1` of the flat sheet -/

section Slab

open SingularChartStructure

theorem frontier_range_slab :
    frontier (range (Subtype.val : slabOpens → 𝕄)) = {p : 𝕄 | p.1 = 1} ∪ {p : 𝕄 | p.1 = -1} := by
  have h : range (Subtype.val : slabOpens → 𝕄) = Prod.fst ⁻¹' Ioo (-1 : ℝ) 1 := by
    rw [Subtype.range_coe]; rfl
  rw [h, ← isOpenMap_fst.preimage_frontier_eq_frontier_preimage continuous_fst,
    frontier_Ioo (by norm_num)]
  ext p
  simp [or_comm]

theorem slab_bordPlus :
    bordPlus sheetCausality (range (Subtype.val : slabOpens → 𝕄)) = {p : 𝕄 | p.1 = 1} := by
  ext p
  constructor
  · rintro ⟨hpf, _, ⟨v, rfl⟩, hup⟩
    rw [frontier_range_slab] at hpf
    rw [sheetCausality_eq_minkowski, Causal.minkowski_lt_top_iff] at hup
    have hv : -1 < (v : 𝕄).1 := (Causal.Flat.mem_timeSlab.1 v.2).1
    have := norm_nonneg (p.2 - (v : 𝕄).2)
    rcases hpf with h | h
    · exact h
    · have h' : p.1 = -1 := h
      linarith
  · intro hp
    have hp1 : p.1 = 1 := hp
    let v : slabOpens := ⟨((0 : ℝ), p.2), Causal.Flat.mem_timeSlab.2 ⟨by norm_num, by norm_num⟩⟩
    refine mem_bordPlus.2 ⟨by rw [frontier_range_slab]; exact Or.inl hp, (v : 𝕄), mem_range_self v, ?_⟩
    rw [sheetCausality_eq_minkowski, Causal.minkowski_lt_top_iff]
    simp [v, hp1]

theorem slab_bordMinus :
    bordMinus sheetCausality (range (Subtype.val : slabOpens → 𝕄)) = {p : 𝕄 | p.1 = -1} := by
  ext p
  constructor
  · intro hp
    obtain ⟨hpf, _, ⟨v, rfl⟩, hpu⟩ := mem_bordMinus.1 hp
    rw [frontier_range_slab] at hpf
    rw [sheetCausality_eq_minkowski, Causal.minkowski_lt_top_iff] at hpu
    have hv : (v : 𝕄).1 < 1 := (Causal.Flat.mem_timeSlab.1 v.2).2
    have := norm_nonneg ((v : 𝕄).2 - p.2)
    rcases hpf with h | h
    · have h' : p.1 = 1 := h
      linarith
    · exact h
  · intro hp
    have hp1 : p.1 = -1 := hp
    let v : slabOpens := ⟨((0 : ℝ), p.2), Causal.Flat.mem_timeSlab.2 ⟨by norm_num, by norm_num⟩⟩
    refine mem_bordMinus.2 ⟨by rw [frontier_range_slab]; exact Or.inr hp, (v : 𝕄), mem_range_self v, ?_⟩
    rw [sheetCausality_eq_minkowski, Causal.minkowski_lt_top_iff]
    simp [v, hp1]

/-- **Instance of every hypothesis of `bbscor:bordgh`**, with `S^±` both non-empty and the printed
equality holding. -/
theorem slab_bordgh_instance :
    slabStructure.IsCauchyEmbeddingFor sheetStructure slabCausality sheetCausality
        (Subtype.val : slabOpens → 𝕄) slabSlice ∧
      T2Space 𝕄 ∧ SecondCountableTopology 𝕄 ∧ sheetCausality.IsCausal ∧
      sheetCausality.LocallyPushUp ∧
      (Subtype.val : slabOpens → 𝕄) '' slabSlice ⊆ sheetCausality.Zminus ∩ sheetCausality.Zplus ∧
      (bordPlus sheetCausality (range (Subtype.val : slabOpens → 𝕄))).Nonempty ∧
      (bordMinus sheetCausality (range (Subtype.val : slabOpens → 𝕄))).Nonempty ∧
      range (Subtype.val : slabOpens → 𝕄) =
        sheetCausality.Iminus ⊤ (bordPlus sheetCausality (range (Subtype.val : slabOpens → 𝕄))) ∩
          sheetCausality.Iplus ⊤ (bordMinus sheetCausality (range (Subtype.val : slabOpens → 𝕄))) := by
  have hD : sheetCausality.IsCausal := by
    rw [sheetCausality_eq_minkowski]; exact Causal.minkowski_isCausal
  have hpush : sheetCausality.LocallyPushUp := by
    rw [sheetCausality_eq_minkowski]; exact Causal.minkowski_pushUp.locallyPushUp
  have hZ : (Subtype.val : slabOpens → 𝕄) '' slabSlice ⊆
      sheetCausality.Zminus ∩ sheetCausality.Zplus := by
    intro p _
    rw [sheetCausality_eq_minkowski]
    refine ⟨(Causal.Causality.CausallyArcConnected.mem_Zminus_iff
        Causal.minkowski_causallyArcConnected).2 ⟨(p.1 - 1, p.2), ?_⟩,
      (Causal.Causality.CausallyArcConnected.mem_Zplus_iff
        Causal.minkowski_causallyArcConnected).2 ⟨(p.1 + 1, p.2), ?_⟩⟩
    · rw [Causal.Precausality.mem_Iminus_singleton, Causal.minkowski_lt_top_iff]; simp
    · rw [Causal.Precausality.mem_Iplus_singleton, Causal.minkowski_lt_top_iff]; simp
  have hleave : ∀ x ∈ range (Subtype.val : slabOpens → 𝕄),
      (∃ z ∉ range (Subtype.val : slabOpens → 𝕄), sheetCausality.lt ⊤ x z) ∧
        ∃ z ∉ range (Subtype.val : slabOpens → 𝕄), sheetCausality.lt ⊤ z x := by
    rintro _ ⟨v, rfl⟩
    have h1 : (v : 𝕄).1 < 1 := (Causal.Flat.mem_timeSlab.1 v.2).2
    have h2 : -1 < (v : 𝕄).1 := (Causal.Flat.mem_timeSlab.1 v.2).1
    rw [Subtype.range_coe, sheetCausality_eq_minkowski]
    refine ⟨⟨((2 : ℝ), (v : 𝕄).2), fun h => ?_, ?_⟩, ⟨((-2 : ℝ), (v : 𝕄).2), fun h => ?_, ?_⟩⟩
    · have h' : (2 : ℝ) < 1 := (Causal.Flat.mem_timeSlab.1 h).2
      norm_num at h'
    · rw [Causal.minkowski_lt_top_iff]; simp; linarith
    · rw [Subtype.range_coe] at h
      have h' := (Causal.Flat.mem_timeSlab.1 h).1
      norm_num at h'
    · rw [Causal.minkowski_lt_top_iff]; simp; linarith
  have h := slab_isCauchyEmbeddingFor
  refine ⟨h, inferInstance, inferInstance, hD, hpush, hZ, ?_, ?_,
    h.range_eq_Iminus_inter_Iplus hD hleave⟩
  · rw [slab_bordPlus]; exact ⟨((1 : ℝ), 0), rfl⟩
  · rw [slab_bordMinus]; exact ⟨((-1 : ℝ), 0), rfl⟩

/-- **The printed equality fails without the leaving hypothesis** (DEC-276 (b); « Each of $S^+$,
$S^-$ might be empty », l.2642): the identity of the sheet is a Cauchy embedding (the only hypothesis of
the printed corollary), `S⁺ = S⁻ = ∅`, and `i(M) = 𝕄 ≠ ∅ = I⁻(S⁺) ∩ I⁺(S⁻)`. -/
theorem sheet_id_range_ne_Iminus_inter_Iplus :
    sheetStructure.IsCauchyEmbeddingFor sheetStructure sheetCausality sheetCausality
        (id : 𝕄 → 𝕄) {p : 𝕄 | p.1 = 0} ∧
      bordPlus sheetCausality (range (id : 𝕄 → 𝕄)) = ∅ ∧
      bordMinus sheetCausality (range (id : 𝕄 → 𝕄)) = ∅ ∧
      range (id : 𝕄 → 𝕄) ≠
        sheetCausality.Iminus ⊤ (bordPlus sheetCausality (range (id : 𝕄 → 𝕄))) ∩
          sheetCausality.Iplus ⊤ (bordMinus sheetCausality (range (id : 𝕄 → 𝕄))) := by
  have hb : bordPlus sheetCausality (range (id : 𝕄 → 𝕄)) = ∅ := by
    rw [range_id]; ext x; simp [bordPlus]
  have hb' : bordMinus sheetCausality (range (id : 𝕄 → 𝕄)) = ∅ := by
    rw [range_id]; ext x; simp [bordMinus, bordPlus]
  refine ⟨sheetStructure_isCauchyEmbeddingFor_id, hb, hb', ?_⟩
  rw [hb, hb', range_id]
  intro h
  have h0 : (0 : 𝕄) ∈ sheetCausality.Iminus ⊤ (∅ : Set 𝕄) ∩ sheetCausality.Iplus ⊤ ∅ := h ▸ trivial
  simp at h0

end Slab

/-! ## 4. The diamond: a causally convex open set whose frontier is not `S⁺ ∪ S⁻` -/

/-- **The « general property of causally convex open subsets » (l.2645) fails**: in Minkowski
`2+1`, the diamond `I⁺(p) ∩ I⁻(q)` is open and causally convex, and a point of its rim is in its
frontier but in neither `S⁺` nor `S⁻`. -/
theorem diamond_frontier_not_covered :
    ∃ U : Set 𝕄, IsOpen U ∧ (Causal.minkowski 2).CausallyConvexIn U ⊤ ∧
      ∃ x ∈ frontier U, x ∉ bordPlus (Causal.minkowski 2) U ∧ x ∉ bordMinus (Causal.minkowski 2) U := by
  obtain ⟨w, hw⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  set v : EuclideanSpace ℝ (Fin 2) := (‖w‖⁻¹ : ℝ) • w with hvdef
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hw
  set p : 𝕄 := ((-1 : ℝ), 0) with hpdef
  set q : 𝕄 := ((1 : ℝ), 0) with hqdef
  set U : Set 𝕄 := {x | (Causal.minkowski 2).lt ⊤ p x ∧ (Causal.minkowski 2).lt ⊤ x q} with hUdef
  have hU : IsOpen U :=
    ((Causal.minkowski 2).isOpen_lt_right ⊤ p).inter ((Causal.minkowski 2).isOpen_lt_left ⊤ q)
  have hP := Causal.minkowski_pushUp (n := 2)
  have hconv : (Causal.minkowski 2).CausallyConvexIn U ⊤ := by
    refine ⟨fun _ _ => trivial, fun p' hp' q' hq' x hx => ?_⟩
    obtain ⟨hxq', hp'x⟩ := hx
    rw [Causal.Precausality.mem_Jminus_singleton] at hxq'
    rw [Causal.Precausality.mem_Jplus_singleton] at hp'x
    refine ⟨?_, ?_⟩
    · exact Causal.Precausality.mem_Iplus_singleton.1
        ((hP ⊤ p).1.1 ⟨p', Causal.Precausality.mem_Iplus_singleton.2 hp'.1, hp'x⟩)
    · exact Causal.Precausality.mem_Iminus_singleton.1
        ((hP ⊤ q).1.2 ⟨q', Causal.Precausality.mem_Iminus_singleton.2 hq'.2, hxq'⟩)
  set r : 𝕄 := ((0 : ℝ), v) with hrdef
  have hpr : ¬ (Causal.minkowski 2).lt ⊤ p r := by
    rw [Causal.minkowski_lt_top_iff]; simp [p, r, hv]
  have hrq : ¬ (Causal.minkowski 2).lt ⊤ r q := by
    rw [Causal.minkowski_lt_top_iff]; simp [q, r, hv]
  have hrU : r ∉ U := fun h => hpr h.1
  have hrcl : r ∈ closure U := by
    let f : ℝ → 𝕄 := fun t => ((0 : ℝ), t • v)
    have hf : Continuous f := continuous_const.prodMk (continuous_id.smul continuous_const)
    have hfU : f '' Ioo 0 1 ⊆ U := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨?_, ?_⟩ <;> rw [Causal.minkowski_lt_top_iff] <;>
        simp [f, p, q, norm_smul, hv, abs_of_pos ht.1, ht.2]
    have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one
    have := closure_mono hfU (hf.continuousWithinAt.mem_closure_image h1)
    simpa [f, r] using this
  refine ⟨U, hU, hconv, r, ?_, ?_, ?_⟩
  · rw [hU.frontier_eq]; exact ⟨hrcl, hrU⟩
  · rintro ⟨-, u, hu, hur⟩
    exact hpr ((Causal.minkowski 2).lt_trans hu.1 hur)
  · intro h
    obtain ⟨-, u, hu, hru⟩ := mem_bordMinus.1 h
    exact hrq ((Causal.minkowski 2).lt_trans hru hu.2)

end GX
