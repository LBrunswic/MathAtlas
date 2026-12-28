import Causal.NestedClosed.Chains
import Causal.NestedClosed.Curves
import Causal.ChartReentry
import Causal.NestedTransfer

/-!
# Nested causalities, the narrower one locally closed

Programme target `T-abs-nested-local-closedness` (layer 1). No label of `ETT.tex`: the assertions are the
target's. `C'` is wider than `C`. The results of `Causal.NestedCausalities` that pass from `C'` to `C` ask that the
diamonds of `C` be closed, or that `C` be globally hyperbolic. Here these hypotheses are replaced by a local one.

## The local hypothesis

`≤_U` is the causal relation of `C` in the open `U`. Two forms, written out in the statements.

* **(L)** Every point is in an open `U` such that a limit in `U × U` of pairs `≤_U` is a pair `≤_M` (or `≤_W`,
  on an open `W`). Both readings of DEC-148 imply it.
* **(L')** For every open `N ∋ p` there is an open `U ∋ p` such that a limit in `U × U` of pairs `≤_U` is a pair
  `≤_N`. It is `NestedClosed.LocalLimitsAt`. It follows from one open `U ∋ p` with `≤_U` closed in `U × U`, for a
  causal, causally arc-connected `C` on a locally compact Hausdorff space (`localLimitsAt_of_closedOn`), and from (L)
  for a strongly causal, causally arc-connected `C` (`localLimitsAt_of_stronglyCausal`).

Cone fields without singular point have both (`Causal.ConePair.exists_opens_closure_le`), and `E_{≥0}`-manifolds
(`Causal.SingularLocallyClosed.exists_opens_closure_le`).

## What is proved

* **Inextensible curves**, on every open `W`: `inextensibleNestedOn_of_localLimits`. The causal curves of `W` of `C`
  are curves of `C'`; `C` is antisymmetric on `W`, has (L') at the points of `W`, and from and to each point of `W`
  goes a causal curve of `W` that is not constant. Then inextensible curves of `W` of `C` are inextensible for `C'`,
  and each end separately (`futureInextensible_of_nested`, `pastInextensible_of_nested`). With the ladder's
  properties: `inextensibleNestedOn_of_causallyArcConnected` (causal, causally arc-connected, no causal end, T1).
* **Cauchy surfaces and domains of dependence** pass from `C'` to `C` on every open `W`:
  `isCauchySurfaceOn_of_nested_of_localLimits`, `dependenceDomain_subset_of_nested_of_localLimits`.
* **Global hyperbolicity**, on every open `W`: `globallyHyperbolicOn_of_nested_of_localLimits`. If `C'` is globally
  hyperbolic and tarentin on the Hausdorff `W`, and `C` has (L) there, then `C` is globally hyperbolic on `W`, and
  its `≤_W` is closed in `W × W` (`le_of_mem_closure_of_nested`). **Causal arc-connectedness of `C` is not needed**:
  the gluing of `C` is enough. `GloballyHyperbolic.of_nested_of_localLimits` is the case `W = M`.
* **Both**: `globallyHyperbolic_isCauchySurface_of_nested_of_localLimits`, with (L) only: strong causality comes from
  `C'`.

## Hypothesis checklist

| in `Causal.NestedCausalities` | here |
|---|---|
| `GloballyHyperbolic.of_nested`, `.of_nested_of_isClosed`, `.of_nested_of_isClosed_J`, `globallyHyperbolicOn_of_nested`: the diamonds, or `J^±(x)`, of `C` closed | ⚠ replaced by (L); `C'` tarentin and `M` Hausdorff are added |
| `inextensibleNestedOn_top`: `C` strongly causal, `J^±(x)` closed, `W = M` | ⚠ replaced by (L') and T1; every `W` |
| `GloballyHyperbolic.inextensibleNestedOn_top`, `.isCauchySurface_of_nested`, `.dependenceDomainOn_subset_of_nested`: `C` globally hyperbolic and tarentin, `W = M` | ⚠ replaced by `C` causal and (L'); every `W` |
| `globallyHyperbolic_isCauchySurface_of_nested`: diamonds of `C` closed, `C` tarentin | ⚠ replaced by (L) and `C'` tarentin |
| `dependenceDomainOn_subset_of_nested`, `IsCauchySurfaceOn.of_nested`: `InextensibleNestedOn` named | discharged by the first item |

## SCOPE (disclosed)

* **What cannot be dropped, in Lean.** (L): the line cut at `1` in the timelike line, causal, nested, fails it at `1`
  (`cutLine_not_localLimits`), is not inextensibly nested and not globally hyperbolic. No causal end: the spacelike
  line in the timelike line has every other hypothesis (`spacelikeLine_noEnd_needed`).
* **By hand.** (L') for the curves, no end being missing: three half-lines at `p`, `A` arriving at `p`, `B` and `D`
  leaving, `C'` the motion along them and `C` the same without the passage from `p`, or `A`, to `B`. (L') and not (L)
  alone, when `C` is not strongly causal: in a closed subset of `ℝ³`, a half-line `A` tends to `p`, a half-line `B`
  leaves `p` for infinity, a half-line `D` comes from infinity to `p`, and from `a_n ∈ A`, `a_n → p`, an arc follows `B`
  up to the distance `n`, goes over to `D` and follows it to `p`; locally the arcs tend to `B` and `D`. `C` is the
  motion along `A ∖ {p}`, `B`, `D` and the arcs; `C'` adds the passage from `A` to `p`. `C` is causal, causally
  arc-connected, without end, and has (L), since `a_n ≤ p` by the arc. It has not (L') at `p`, and `A` is inextensible
  for `C` and not for `C'`. `C` antisymmetric:
  on a cylinder, `C` the motion around each circle and `C'` the motions around and upwards; a full turn is
  inextensible for `C` and not for `C'`. `C'` globally hyperbolic: `C = C'` a punctured Minkowski space.
* **Not settled**: whether `C'` must be tarentin in the global hyperbolicity (the proof needs small compact convex
  sets).
* The theorems of `Causal.NestedCausalities` stay: those on diamonds do not ask `C'` tarentin, and
  `inextensibleNestedOn_top` asks `J^±(x)` closed at each point, which does not give (L').
* `CausalScaffold.GerochClosedOnly` and its chain lemma are not used: finitely many convex sets take its place.
* `causal_ladder` is not used: local closedness has no node.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter NestedClosed

universe u

namespace Causality

variable {M : Type u} [TopologicalSpace M] {C C' : Causality M} {W : Opens M} {I : Set ℝ} {c : ℝ → M}
  {S : Set M}

/-! ### The local hypothesis -/

/-- **(L') from one open set with `≤_U` closed**, for a causal, causally arc-connected causality on a locally
compact Hausdorff space: a curve of `U` between two points close to `p` stays close to `p`. -/
theorem localLimitsAt_of_closedOn [T2Space M] [LocallyCompactSpace M] (hC : C.CausallyArcConnected)
    (hcaus : C.IsCausal) {p : M} {U : Opens M} (hp : p ∈ U)
    (hU : closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
      {z : M × M | C.le U z.1 z.2}) : LocalLimitsAt C W p := by
  intro N _ hpN
  obtain ⟨K, hK, hKUN, hKc⟩ := local_compact_nhds (inter_mem (U.isOpen.mem_nhds hp) (N.isOpen.mem_nhds hpN))
  have hF : IsCompact (frontier K) :=
    hKc.of_isClosed_subset isClosed_frontier hKc.isClosed.frontier_subset
  have hnot : ∀ {a b : M}, a ∈ U → b ∈ U → ¬ C.le U a b →
      ∀ᶠ q : M × M in 𝓝 (a, b), ¬ C.le U q.1 q.2 := fun {a b} ha hb h => by
    have h1 : (a, b) ∉ closure {z : M × M | C.le U z.1 z.2} := fun h2 => h (hU ⟨h2, ha, hb⟩)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h1] with q hq h2 using hq (subset_closure h2)
  have h1 : ∀ᶠ q : M × M in 𝓝 (p, p), ∀ z ∈ frontier K, ¬ (C.le U q.1 z ∧ C.le U z q.2) := by
    refine hF.eventually_forall_of_forall_eventually fun z hz => ?_
    have hzU : z ∈ U := (hKUN (hKc.isClosed.frontier_subset hz)).1
    have hzp : z ≠ p := fun h => hz.2 (h ▸ mem_interior_iff_mem_nhds.2 hK)
    by_cases h : C.le U p z
    · have h' : ¬ C.le U z p := fun h' => hzp (hcaus (C.le_mono le_top h') (C.le_mono le_top h))
      have ht : Tendsto (fun q : (M × M) × M => (q.2, q.1.2)) (𝓝 ((p, p), z)) (𝓝 (z, p)) :=
        (by fun_prop : Continuous fun q : (M × M) × M => (q.2, q.1.2)).tendsto _
      filter_upwards [ht (hnot hzU hp h')] with q hq h2 using hq h2.2
    · have ht : Tendsto (fun q : (M × M) × M => (q.1.1, q.2)) (𝓝 ((p, p), z)) (𝓝 (p, z)) :=
        (by fun_prop : Continuous fun q : (M × M) × M => (q.1.1, q.2)).tendsto _
      filter_upwards [ht (hnot hp hzU h)] with q hq h2 using hq h2.1
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 h1
  set V : Opens M := ⟨interior (A ∩ B ∩ K), isOpen_interior⟩ with hV
  have hVsub : (V : Set M) ⊆ A ∩ B ∩ K := interior_subset
  have hVK : (V : Set M) ⊆ interior K := interior_mono inter_subset_right
  have hVU : V ≤ U := fun x hx => (hKUN (hVsub hx).2).1
  refine ⟨V, mem_interior_iff_mem_nhds.2 (inter_mem (inter_mem hA hB) hK), ?_⟩
  rintro ⟨a, b⟩ ⟨hcl, ha, hb⟩
  have hab : C.le U a b := hU ⟨closure_mono (fun z hz => C.le_mono hVU hz) hcl, hVU ha, hVU hb⟩
  -- the curve does not meet the frontier of `K`
  obtain ⟨γ, hγ, rfl, rfl⟩ := (hC U le_top a b).1.1 hab
  have hcont : ContinuousOn γ (Icc 0 1) := CurveOn.continuousOn C.isRelFamily_le hγ
  have hsub : γ '' Icc 0 1 ⊆ interior K ∪ (closure K)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases hi : γ t ∈ interior K
    · exact Or.inl hi
    · refine Or.inr fun hcl => hAB (show (γ 0, γ 1) ∈ A ×ˢ B from ⟨(hVsub ha).1.1, (hVsub hb).1.2⟩) (γ t)
        ⟨hcl, hi⟩ ⟨?_, ?_⟩
      · exact CausalCurveOn.le_of_le hγ le_rfl ht.1 ht.2
      · exact CausalCurveOn.le_of_le hγ ht.1 ht.2 le_rfl
  have hin := (isPreconnected_Icc.image γ hcont).subset_left_of_subset_union isOpen_interior
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left (interior_subset.trans subset_closure))
    hsub ⟨γ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hVK ha⟩
  have hNU : N ⊓ U ≤ U := inf_le_right
  have hγN : C.CausalCurveOn (N ⊓ U) γ 0 1 := CurveOn.restrict hγ le_rfl le_rfl hNU fun t ht =>
    (hKUN (interior_subset (hin ⟨t, ht, rfl⟩))).symm
  exact C.le_mono inf_le_left (hγN.le_of_le le_rfl zero_le_one le_rfl)

/-- **(L') from (L)**, for a strongly causal, causally arc-connected causality. -/
theorem localLimitsAt_of_stronglyCausal (hC : C.CausallyArcConnected) (hSC : C.StronglyCausal) {p : M}
    (hL : ∃ U : Opens M, p ∈ U ∧ closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
      {z : M × M | C.le ⊤ z.1 z.2}) : LocalLimitsAt C W p := by
  intro N _ hpN
  obtain ⟨U, hpU, hU⟩ := hL
  obtain ⟨V, hV, hVN, hVc⟩ := hSC p (U ∩ N) (inter_mem (U.isOpen.mem_nhds hpU) (N.isOpen.mem_nhds hpN))
  have hVU : (⟨interior V, isOpen_interior⟩ : Opens M) ≤ U := fun x hx => (hVN (interior_subset hx)).1
  refine ⟨⟨interior V, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hV, ?_⟩
  rintro ⟨a, b⟩ ⟨hcl, ha, hb⟩
  have hab : C.le ⊤ a b := hU ⟨closure_mono (fun z hz => C.le_mono hVU hz) hcl, hVU ha, hVU hb⟩
  exact le_of_causallyConvexIn hC hVc (fun x hx => (hVN hx).2) (interior_subset ha) (interior_subset hb) hab

/-! ### Inextensible curves, Cauchy surfaces, domains of dependence -/

section Curves

/-- **A future-inextensible curve of the narrower causality is future-inextensible for the wider one.** -/
theorem futureInextensible_of_nested (hnest : CurveNestedOn C C' W)
    (hcaus : ∀ ⦃x y : M⦄, C.le W x y → C.le W y x → x = y) (hL : ∀ p ∈ W, LocalLimitsAt C W p)
    (hfut : ∀ p ∈ W, ∃ (γ : ℝ → M) (a b : ℝ), a ≤ b ∧ C.CausalCurveOn W γ a b ∧ γ a = p ∧ γ b ≠ p)
    (hc : C.FutureInextensible W I c) : C'.FutureInextensible W I c :=
  ⟨hnest.causalCurveIn hc.1, fun h => hc.2 (futureExtensible_of_wider hcaus hL hfut hc.1 h)⟩

/-- **A past-inextensible curve of the narrower causality is past-inextensible for the wider one**, by time
reversal. -/
theorem pastInextensible_of_nested (hnest : CurveNestedOn C C' W)
    (hcaus : ∀ ⦃x y : M⦄, C.le W x y → C.le W y x → x = y) (hL : ∀ p ∈ W, LocalLimitsAt C W p)
    (hpast : ∀ p ∈ W, ∃ (γ : ℝ → M) (a b : ℝ), a ≤ b ∧ C.CausalCurveOn W γ a b ∧ γ b = p ∧ γ a ≠ p)
    (hc : C.PastInextensible W I c) : C'.PastInextensible W I c := by
  refine ⟨hnest.causalCurveIn hc.1, fun h => hc.2 (PastExtensible.of_dual_reverse
    (futureExtensible_of_wider (C := C.dual) (C' := C'.dual) (fun x y h1 h2 => hcaus h2 h1)
      (fun p hp => (hL p hp).dual) (fun p hp => ?_) hc.1.reverse ?_))⟩
  · obtain ⟨γ, a, b, hab, hγ, h1, h2⟩ := hpast p hp
    refine ⟨fun t => γ (-t), -b, -a, neg_le_neg hab, CurveOn.neg (r := C.le) (by rw [neg_neg, neg_neg]; exact hγ), ?_, ?_⟩
    · simpa using h1
    · simpa using h2
  · exact FutureExtensible.of_dual_reverse (C := C'.dual) (I := -I) (c := fun t => c (-t)) (by simpa using h)

/-- **Inextensible curves are nested on every open `W`**, when limits of pairs of `C` near each point of `W` are pairs
nearby, `C` is antisymmetric on `W`, and causal curves of `W` that are not constant start and end at each point. -/
theorem inextensibleNestedOn_of_localLimits (hnest : CurveNestedOn C C' W)
    (hcaus : ∀ ⦃x y : M⦄, C.le W x y → C.le W y x → x = y) (hL : ∀ p ∈ W, LocalLimitsAt C W p)
    (hpast : ∀ p ∈ W, ∃ (γ : ℝ → M) (a b : ℝ), a ≤ b ∧ C.CausalCurveOn W γ a b ∧ γ b = p ∧ γ a ≠ p)
    (hfut : ∀ p ∈ W, ∃ (γ : ℝ → M) (a b : ℝ), a ≤ b ∧ C.CausalCurveOn W γ a b ∧ γ a = p ∧ γ b ≠ p) :
    InextensibleNestedOn C C' W := fun _ _ hc =>
  have h := inextensible_iff.1 hc
  inextensible_iff.2 ⟨pastInextensible_of_nested hnest hcaus hL hpast h.1,
    futureInextensible_of_nested hnest hcaus hL hfut h.2⟩

/-- **The same from properties of `C` on `M`**: causal, causally arc-connected, no causal end, on a T1 space. -/
theorem inextensibleNestedOn_of_causallyArcConnected [T1Space M] (hnest : CurveNestedOn C C' W)
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) (hE : C.NoCausalEndpoint)
    (hL : ∀ p ∈ W, LocalLimitsAt C W p) : InextensibleNestedOn C C' W := by
  refine inextensibleNestedOn_of_localLimits hnest
    (fun x y h1 h2 => hcaus (C.le_mono le_top h1) (C.le_mono le_top h2)) hL (fun p hp => ?_)
    fun p hp => exists_curve_of_noFutureEndpoint hC hE.2 hp
  obtain ⟨γ, a, b, hab, hγ, h1, h2⟩ := exists_curve_of_noFutureEndpoint (C := C.dual)
    (dual_causallyArcConnectedOn.2 hC) (noCausalEndpoint_iff_future.1 hE).1 hp
  refine ⟨fun t => γ (-t), -b, -a, neg_le_neg hab, CurveOn.neg (r := C.dual.le)
    (by rw [neg_neg, neg_neg]; exact hγ), ?_, ?_⟩
  · simpa using h1
  · simpa using h2

/-- **A Cauchy surface of the wider causality on `W` is one of the narrower.** -/
theorem isCauchySurfaceOn_of_nested_of_localLimits [T1Space M] (hnest : CurveNestedOn C C' W)
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) (hE : C.NoCausalEndpoint)
    (hL : ∀ p ∈ W, LocalLimitsAt C W p) (hS : C'.IsCauchySurfaceOn W S) : C.IsCauchySurfaceOn W S :=
  hS.of_nested (inextensibleNestedOn_of_causallyArcConnected hnest hC hcaus hE hL)

/-- **The domains of dependence in `W` grow when the causality narrows.** -/
theorem dependenceDomain_subset_of_nested_of_localLimits [T1Space M] (hnest : CurveNestedOn C C' W)
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) (hE : C.NoCausalEndpoint)
    (hL : ∀ p ∈ W, LocalLimitsAt C W p) (S : Set M) : C'.dependenceDomain W S ⊆ C.dependenceDomain W S :=
  dependenceDomainOn_subset_of_nested (inextensibleNestedOn_of_causallyArcConnected hnest hC hcaus hE hL) S

end Curves

/-! ### Global hyperbolicity -/

section GH

variable [T2Space M]

/-- **`≤_W` of the narrower causality is closed in `W × W`**, when the wider one is globally hyperbolic and tarentin
on `W` and limits of pairs of `C` near each point of `W` are pairs of `W`. No causal arc-connectedness. -/
theorem le_of_mem_closure_of_nested (hle : ∀ x y, C.le W x y → C'.le W x y)
    (hG : C'.GloballyHyperbolicOn W) (hT : C'.TarentinOn W)
    (hL : ∀ p ∈ W, ∃ U : Opens M, p ∈ U ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆ {z : M × M | C.le W z.1 z.2})
    {x y : M} (hx : x ∈ W) (hy : y ∈ W) (hxy : (x, y) ∈ closure {z : M × M | C.le W z.1 z.2}) :
    C.le W x y := by
  obtain ⟨a, b', ha, -⟩ := hG.exists_diamond_subset hT hx univ_mem
  obtain ⟨a', b, hb, -⟩ := hG.exists_diamond_subset hT hy univ_mem
  have hconvex : C'.CausallyConvexIn (C'.diamond W a b) W := causallyConvexIn_diamond
  refine le_of_mem_closure hle (hG.2 a b) hconvex (fun p hp N hN => ?_)
    (fun p hp => hL p (hconvex.1 hp)) ?_
  · obtain ⟨r, s, hrs, hsub⟩ := hG.exists_diamond_subset hT (hconvex.1 hp) hN
    exact ⟨_, mem_interior_iff_mem_nhds.1 hrs, hsub, hG.2 r s, causallyConvexIn_diamond⟩
  · refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨⟨x', y'⟩, ⟨hN', hx', hy'⟩, h⟩ := mem_closure_iff_nhds.1 hxy _
      (inter_mem hN (prod_mem_nhds (mem_interior_iff_mem_nhds.1 ha) (mem_interior_iff_mem_nhds.1 hb)))
    have h1 : C'.le W a x' := (mem_diamond.1 hx').1
    have h2 : C'.le W y' b := (mem_diamond.1 hy').2
    have h3 : C'.le W x' y' := hle _ _ h
    exact ⟨(x', y'), hN', h, mem_diamond.2 ⟨h1, C'.le_trans h3 h2⟩, mem_diamond.2 ⟨C'.le_trans h1 h3, h2⟩⟩

/-- **Wider globally hyperbolic ⇒ narrower globally hyperbolic, on an open `W`**, for a narrower causality which is
locally closed: nothing is asked of its diamonds. -/
theorem globallyHyperbolicOn_of_nested_of_localLimits (hle : ∀ x y, C.le W x y → C'.le W x y)
    (hG : C'.GloballyHyperbolicOn W) (hT : C'.TarentinOn W)
    (hL : ∀ p ∈ W, ∃ U : Opens M, p ∈ U ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆ {z : M × M | C.le W z.1 z.2}) :
    C.GloballyHyperbolicOn W := by
  refine globallyHyperbolicOn_of_nested hle hG fun p q => ?_
  rintro z ⟨hz, hz'⟩
  have hzW : z ∈ W := C'.le_mem_right (mem_diamond.1 hz').1
  have hpW : p ∈ W := C'.le_mem_left (mem_diamond.1 hz').1
  have hqW : q ∈ W := C'.le_mem_right (mem_diamond.1 hz').2
  refine mem_diamond.2 ⟨le_of_mem_closure_of_nested hle hG hT hL hpW hzW ?_,
    le_of_mem_closure_of_nested hle hG hT hL hzW hqW ?_⟩
  · exact map_mem_closure (f := fun w : M => (p, w)) (by fun_prop) hz fun w hw => (mem_diamond.1 hw).1
  · exact map_mem_closure (f := fun w : M => (w, q)) (by fun_prop) hz fun w hw => (mem_diamond.1 hw).2

/-- **The narrower `≤_M` is closed.** -/
theorem isClosed_le_of_nested_of_localLimits (hle : ∀ x y, C.le ⊤ x y → C'.le ⊤ x y)
    (hG : C'.GloballyHyperbolic) (hT : C'.Tarentin)
    (hL : ∀ p : M, ∃ U : Opens M, p ∈ U ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆ {z : M × M | C.le ⊤ z.1 z.2}) :
    IsClosed {z : M × M | C.le ⊤ z.1 z.2} :=
  isClosed_of_closure_subset fun _ hz =>
    le_of_mem_closure_of_nested hle hG (tarentinOn_top.2 hT) (fun p _ => hL p) trivial trivial hz

/-- **Wider globally hyperbolic and tarentin ⇒ narrower globally hyperbolic**, for a narrower causality which is
locally closed. -/
theorem GloballyHyperbolic.of_nested_of_localLimits (hle : ∀ x y, C.le ⊤ x y → C'.le ⊤ x y)
    (hG : C'.GloballyHyperbolic) (hT : C'.Tarentin)
    (hL : ∀ p : M, ∃ U : Opens M, p ∈ U ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆ {z : M × M | C.le ⊤ z.1 z.2}) :
    C.GloballyHyperbolic :=
  globallyHyperbolicOn_of_nested_of_localLimits (W := ⊤) hle hG (tarentinOn_top.2 hT) fun p _ => hL p

/-- **Global hyperbolicity and the Cauchy surface pass together** to a locally closed, causally arc-connected
narrower causality without causal end. -/
theorem globallyHyperbolic_isCauchySurface_of_nested_of_localLimits (hle : LeNested C C')
    (hG : C'.GloballyHyperbolic) (hT : C'.Tarentin) (hC : C.CausallyArcConnected) (hE : C.NoCausalEndpoint)
    (hL : ∀ p : M, ∃ U : Opens M, p ∈ U ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆ {z : M × M | C.le ⊤ z.1 z.2})
    (hS : C'.IsCauchySurface S) : C.GloballyHyperbolic ∧ C.IsCauchySurface S := by
  have hGC := GloballyHyperbolic.of_nested_of_localLimits (fun _ _ h => hle h) hG hT hL
  have hSC : C.StronglyCausal := hle.stronglyCausal (hG.stronglyCausal hT)
  exact ⟨hGC, isCauchySurfaceOn_of_nested_of_localLimits (W := ⊤) (hle.curveNestedOn ⊤) hC hGC.1 hE
    (fun p _ => localLimitsAt_of_stronglyCausal hC hSC (hL p)) hS⟩

end GH

end Causality

/-! ### Witnesses -/

/-- **The line cut at `1` is not locally closed at `1`**: `x ≤ 1 + 1/n` for `x < 1`, and not `x ≤ 1`. -/
theorem cutLine_not_localLimits : ¬ ∃ U : Opens ℝ, (1 : ℝ) ∈ U ∧
    closure {z : ℝ × ℝ | (cutLine 1).le U z.1 z.2} ∩ ((U : Set ℝ) ×ˢ (U : Set ℝ)) ⊆
      {z : ℝ × ℝ | (cutLine 1).le ⊤ z.1 z.2} := by
  rintro ⟨U, h1, hU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 U.isOpen 1 h1
  rw [Real.ball_eq_Ioo] at hball
  have hx : 1 - ε / 2 ∈ U := hball ⟨by linarith, by linarith⟩
  have hcl : (1 - ε / 2, (1 : ℝ)) ∈ closure {z : ℝ × ℝ | (cutLine 1).le U z.1 z.2} := by
    have h2 : Tendsto (fun y : ℝ => (1 - ε / 2, y)) (𝓝[>] 1) (𝓝 (1 - ε / 2, 1)) :=
      ((by fun_prop : Continuous fun y : ℝ => (1 - ε / 2, y)).tendsto 1).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + ε by linarith)] with y hy
    exact Or.inr ⟨by linarith [hy.1], ne_of_gt hy.1, fun z hz =>
      hball ⟨by linarith [hz.1], hz.2.trans_lt hy.2⟩⟩
  have h3 : (cutLine 1).le ⊤ (1 - ε / 2) 1 := hU ⟨hcl, hx, h1⟩
  rcases h3 with ⟨h, -⟩ | ⟨-, h, -⟩
  · linarith
  · exact h rfl

/-- **Local closedness is needed**: the line cut at `1` is nested in the timelike line, which is globally hyperbolic
and tarentin with the Cauchy surface `{0}`; it is causal, and it is not locally closed, not globally hyperbolic and
does not have the Cauchy surface `{0}`. -/
theorem cutLine_localLimits_needed :
    (cutLine 1).LeNested timelikeLine ∧ timelikeLine.GloballyHyperbolic ∧ timelikeLine.Tarentin ∧
      timelikeLine.IsCauchySurface ({0} : Set ℝ) ∧ (cutLine 1).IsCausal ∧
      ¬ (cutLine 1).GloballyHyperbolic ∧ ¬ (cutLine 1).IsCauchySurface ({0} : Set ℝ) := by
  refine ⟨cutLine_leNested 1, timelikeLine_globallyHyperbolic, timelikeLine_tarentin,
    timelikeLine_isCauchySurface_zero, cutLine_isCausal 1, cutLine_not_globallyHyperbolic 1, fun h => ?_⟩
  obtain ⟨_, ⟨⟨t, ht, rfl⟩, hx⟩, -⟩ := h (Ici 1) id cutLine_inextensible_Ici
  have h1 : (1 : ℝ) ≤ t := ht
  rw [mem_singleton_iff, id] at hx
  linarith

/-- **« No causal end » is needed**: the spacelike line, nested in the timelike line, is causal, causally
arc-connected, and `≤` is closed; every point is an end, and `{0}` is a Cauchy surface of the timelike line and not
of the spacelike line. -/
theorem spacelikeLine_noEnd_needed :
    spacelikeLine.LeNested timelikeLine ∧ spacelikeLine.CausallyArcConnected ∧ spacelikeLine.IsCausal ∧
      (∀ (W : Opens ℝ) (p : ℝ), LocalLimitsAt spacelikeLine W p) ∧
      timelikeLine.IsCauchySurface ({0} : Set ℝ) ∧ ¬ spacelikeLine.IsCauchySurface ({0} : Set ℝ) ∧
      ¬ spacelikeLine.InextensibleNestedOn timelikeLine ⊤ := by
  have hS : ¬ spacelikeLine.IsCauchySurface ({0} : Set ℝ) := fun h => by
    have hc : spacelikeLine.Inextensible ⊤ {0} fun _ => (1 : ℝ) := by
      refine ⟨⟨⟨0, rfl⟩, ordConnected_singleton, fun _ _ _ _ => Causality.causalCurveOn_const trivial⟩, ?_⟩
      rintro ⟨I', c', hc', ⟨φ, -, hmaps, -, heq⟩, ⟨t', ht', hnew⟩⟩
      refine hnew 0 rfl ?_
      have h0 := hmaps (mem_singleton (0 : ℝ))
      rw [← heq 0 rfl]
      rcases le_total t' (φ 0) with h | h
      · exact (hc'.le_of_le ht' h0 h).1
      · exact (hc'.le_of_le h0 ht' h).1.symm
    obtain ⟨_, ⟨⟨t, -, rfl⟩, hx⟩, -⟩ := h _ _ hc
    exact one_ne_zero (mem_singleton_iff.1 hx)
  refine ⟨spacelikeLine_leNested_timelikeLine, spacelikeLine_causallyArcConnected, spacelikeLine_isCausal,
    fun W p => ?_, timelikeLine_isCauchySurface_zero, hS,
    fun h => hS (Causality.IsCauchySurfaceOn.of_nested h timelikeLine_isCauchySurface_zero)⟩
  refine Causality.localLimitsAt_of_closedOn spacelikeLine_causallyArcConnected spacelikeLine_isCausal
    (U := ⊤) trivial fun z hz => ?_
  have h : IsClosed {z : ℝ × ℝ | spacelikeLine.le ⊤ z.1 z.2} := by
    have : {z : ℝ × ℝ | spacelikeLine.le ⊤ z.1 z.2} = {z | z.1 = z.2} := by ext z; simp
    rw [this]; exact isClosed_eq continuous_fst continuous_snd
  exact h.closure_subset hz.1

/-- **The hypotheses are met together**: the lightlike line, where `≪` is empty, in the timelike line. The two have the
same `≤`; a pair with a strictly narrower `≤` is the cones `‖dx‖ ≤ a dt`, `a < 1`, in Minkowski space
(`Causal.Model.ConeFieldNested`). -/
theorem lightlikeLine_nestedClosed :
    lightlikeLine.LeNested timelikeLine ∧ timelikeLine.GloballyHyperbolic ∧ timelikeLine.Tarentin ∧
      lightlikeLine.CausallyArcConnected ∧ lightlikeLine.NoCausalEndpoint ∧
      (∀ p : ℝ, ∃ U : Opens ℝ, p ∈ U ∧
        closure {z : ℝ × ℝ | lightlikeLine.le U z.1 z.2} ∩ ((U : Set ℝ) ×ˢ (U : Set ℝ)) ⊆
          {z : ℝ × ℝ | lightlikeLine.le ⊤ z.1 z.2}) := by
  refine ⟨fun _ _ _ h => h, timelikeLine_globallyHyperbolic, timelikeLine_tarentin,
    lightlikeLine_causallyArcConnected, lightlikeLine_noCausalEndpoint, fun _ => ⟨⊤, trivial, fun z hz => ?_⟩⟩
  have h : IsClosed {z : ℝ × ℝ | lightlikeLine.le ⊤ z.1 z.2} := by
    simp only [lightlikeLine_le_top]
    exact isClosed_le continuous_fst continuous_snd
  exact h.closure_subset hz.1

end Causal
