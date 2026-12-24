import Causal.UnionGloballyHyperbolic
import Causal.OpenSetDictionary
import Causal.GluedArcs
import Causal.FlrwType

/-!
# The future of a point does not leave a boundary chart and come back (Sbierski 2312.07443, Prop 2.6)

Programme target `T-abs-chart-reentry` (`programme/roadmap.toml`; layer 1: ETT-layer imports only, no model; no
metric, curve length or geodesic in a statement). No label is marked: 2312.07443 is not ledgered. Source:
`references/sbierski/text/sbierski2023c.txt:407-435`, used at `:1276-1300` for (4.9) and (4.10).

> Furthermore, let s̃, r̃ ∈ Ũ_< with r̃ ∈ I⁺(s̃, Ũ) and let t̃ ∈ I⁺(s̃, Ũ) be such that J⁺_{g̃_w}(s̃, Ũ) ∩ J⁻_{g̃_w}(t̃, Ũ)
> is compact in Ũ. Assume that s := ι⁻¹(s̃), r := ι⁻¹(r̃) ∈ M are such that none of the future directed null
> geodesics in M emanating from s intersect any of those emanating from r. Then
> [ι(J⁺(r, M)) ∩ J⁺(s̃, Ũ_<) ∩ J⁻_{g̃_w}(t̃, Ũ)] ∖ J⁺(r̃, Ũ_<) = ∅.

* **`T-abs-chart-reentry/1-core`** — `Causality.le_of_le_of_forall_lt`: the curve from `r` to `z` followed back
  from `z` inside the chart. Causal curves and openness of `≪` only.
* **`T-abs-chart-reentry/2-target`** — `Causality.Jplus_inter_subset_of_lt_imp`: the statement of the target, for a
  set `A` stable by `≤_V`-pasts, with the closedness and the limit points as two hypotheses.
* **`T-abs-chart-reentry/3-compactness`** — `Causality.GloballyHyperbolicOn.isCompact_diamond_of_closure_subset`: a
  diamond of any open `V ≤ W` whose closure stays in `V` is compact, `W` being globally hyperbolic. It gives the
  two hypotheses, so that the relative compactness of the diamonds is all that is asked. The step behind it:
  `Causality.GloballyHyperbolicOn.closure_reachedIn_subset`, limits of causal curves of a compact set.
* **`T-abs-chart-reentry/4-null-cones`** — `Causality.GloballyHyperbolicOn.Jplus_inter_subset_of_disjoint_null`:
  the hypothesis on null geodesics read as « the null cones `J⁺_V(s) ∖ I⁺_V(s)` and `J⁺(r) ∖ I⁺(r)` are disjoint ».
  `Causality.disjoint_null_of_lt_imp`: it follows from « `s ≤_V x` and `s ≪ x` give `s ≪_V x` ».
* **`T-abs-chart-reentry/5-chart`** — `image_Jplus_inter_subset_of_disjoint_null` (future boundary, the printed orientation),
  `image_Jminus_inter_subset_of_disjoint_null` (past boundary), and the two `…_of_lt_imp`: for an open embedding
  `ι : N → M`, a causality of `N`, and another one read on the chart `Ũ`.
  `image_Jminus_inter_subset_of_pastBoundaryChartData`: (4.10) for the data of `Causal.FlrwType`.

Instances in other files: `Causal.Model.ChartReentry` (all the hypotheses, in Minkowski space); and, for an open `V`
that is not a boundary chart, `Causal.Model.ChartReentryCylinder` (false without the null hypothesis) and
`Causal.Model.ChartReentryWall` (false without the relative compactness).

## Hypothesis checklist

| Prop 2.6 | here (`image_Jplus_inter_subset_of_disjoint_null`) |
|---|---|
| `M` time-oriented, globally hyperbolic, `g ∈ C²` | ✓ `N` globally hyperbolic, tarentin, causally arc-connected, with push-up (layer 3) |
| `ι : M → M̃` a `C⁰`-extension | ⚠ weakened: an open embedding |
| `Ũ` a future boundary chart, `Ũ_<` | ⚠ weakened: any open `Ũ`, `V` with `frontier V ∩ Ũ ∩ ι(N) = ∅`, which is (2.3). (2.2), (2.4), the graph and the achronality are not used |
| the time orientation of `Ũ` | ✓ in `C'` only; `M` has none |
| `r̃ ∈ I⁺(s̃, Ũ)`, `r̃, s̃ ∈ Ũ_<` | ⚠ weakened: `s ≤ r` in `N` |
| `t̃ ∈ I⁺(s̃, Ũ)` | ⚠ not used |
| `J⁺_{g̃_w}(s̃, Ũ) ∩ J⁻_{g̃_w}(t̃, Ũ)` compact in `Ũ` | ⚠ weakened, for `M` Hausdorff: its closure in `Ũ`, for any `C'` whose `≤_Ũ` contains `≤_V` of `N` |
| no null geodesic from `s` meets one from `r` | ⚠ read on the null cones; the printed form implies it by one fact of layer 3, below |
| conclusion | ✓ `J⁺(·, Ũ_<)` is that of `N` in `ι⁻¹(V)`: the metrics and the time orientations agree there |

## SCOPE (disclosed)

* **Left to layer 3**: (a) a point of `J⁺_V(s) ∖ I⁺_V(s)`, or of `J⁺(r) ∖ I⁺(r)`, other than the origin, is on a null
  geodesic from the origin: with it the printed hypothesis gives the disjointness (the origins are not common
  points: `r ≤ s` is excluded by causality, and `s ≪_V r` by (2.4)); (b) the chart, (2.3), the
  inclusion of `≤_V` in the causality of the wide cones and the compactness; (c) for `K = -1`, « `x ≤_V y` and
  `x ≪ y` give `x ≪_V y` » (Prop 3.11, T-loc-flrw-hyperbolic-null).
* The disjointness is weaker than the printed hypothesis: null geodesics may meet beyond the null cones.
* `causal_ladder` is not used: no statement concludes a ladder property.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Function TopologicalSpace Topology Filter

universe u v

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable {C : Causality M} {V W : Opens M} {s r z : M}

/-! ## 1. A diamond of an open subset that is relatively compact in it is closed -/

/-- Around every point of a globally hyperbolic tarentin open set `W`, every neighbourhood contains a
diamond of `W` whose interior contains the point: `GloballyHyperbolic.exists_diamond_subset` on `W`. -/
theorem GloballyHyperbolicOn.exists_diamond_subset [T2Space M] (hG : C.GloballyHyperbolicOn W)
    (hT : C.TarentinOn W) {p : M} (hp : p ∈ W) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ a b, p ∈ C.openDiamond W a b ∧ C.diamond W a b ⊆ N := by
  obtain ⟨a, b, hab, hsub⟩ := (globallyHyperbolicOn_iff_toSubtype.1 hG).exists_diamond_subset
    (tarentinOn_iff_toSubtype.1 hT) (⟨p, hp⟩ : W) (continuous_subtype_val.continuousAt.preimage_mem_nhds hN)
  have hpre := preimage_diamond_toSubtype (C := C) (W := W) a b
  refine ⟨a, b, ?_, fun x hx => ?_⟩
  · rw [openDiamond, ← hpre] at hab
    have h := W.isOpen.isOpenMap_subtype_val.preimage_interior_eq_interior_preimage
      continuous_subtype_val (C.diamond W a b)
    exact h.symm.subset hab
  · have hxW : x ∈ W := C.le_mem_right (mem_diamond.1 hx).1
    exact hsub (show (⟨x, hxW⟩ : W) ∈ _ from hpre ▸ hx)

/-- `z` is reached from `s` along a causal curve of `W` that stays in `K`. -/
def ReachedIn (C : Causality M) (W : Opens M) (K : Set M) (s z : M) : Prop :=
  ∃ (c : ℝ → M) (a b : ℝ), a ≤ b ∧ C.CausalCurveOn W c a b ∧ c a = s ∧ c b = z ∧
    ∀ t ∈ Icc a b, c t ∈ K

/-- One step of the reachable set: from `T` one goes to the points related, inside one of the sets
`D i`, to a point of `T`. -/
private def reachStep (C : Causality M) (W : Opens M) (t : Finset M) (D : M → Set M) (T : Set M) : Set M :=
  T ∪ ⋃ i ∈ t, (C.Jplus W (T ∩ D i) ∩ D i)

private theorem reachStep_iterate_mono (t : Finset M) (D : M → Set M) (T : Set M) :
    Monotone fun k => (reachStep C W t D)^[k] T :=
  monotone_nat_of_le_succ fun k => by
    rw [iterate_succ_apply']
    exact subset_union_left

/-- The chain along a curve covered by finitely many closed sets: each `D i` is left at the last time
the curve is in it, and not used again. -/
private theorem mem_reachStep_iterate {t : Finset M} {D : M → Set M} (hD : ∀ i ∈ t, IsClosed (D i))
    {T : Set M} {c : ℝ → M} {a₀ e : ℝ} (hc : C.CausalCurveOn W c a₀ e) :
    ∀ (n : ℕ) (F : Finset M), F.card = n → F ⊆ t → ∀ (k : ℕ), ∀ a ∈ Icc a₀ e,
      c a ∈ (reachStep C W t D)^[k] T → (∀ u ∈ Icc a e, ∃ i ∈ F, c u ∈ D i) →
      c e ∈ (reachStep C W t D)^[k + n] T := by
  classical
  have hcont : ContinuousOn c (Icc a₀ e) := CurveOn.continuousOn C.isRelFamily_le hc
  intro n
  induction n with
  | zero =>
    intro F hF _ k a ha _ hcov
    obtain ⟨i, hi, -⟩ := hcov a ⟨le_rfl, ha.2⟩
    simp [Finset.card_eq_zero.1 hF] at hi
  | succ n ih =>
    intro F hF hFt k a ha hcak hcov
    obtain ⟨i, hi, hia⟩ := hcov a ⟨le_rfl, ha.2⟩
    have hsub : Icc a e ⊆ Icc a₀ e := Icc_subset_Icc_left ha.1
    have hB : IsClosed (Icc a e ∩ c ⁻¹' D i) :=
      (hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (hD i (hFt hi))
    have hBb : BddAbove (Icc a e ∩ c ⁻¹' D i) := ⟨e, fun u hu => hu.1.2⟩
    have hb := hB.csSup_mem ⟨a, ⟨le_rfl, ha.2⟩, hia⟩ hBb
    set b := sSup (Icc a e ∩ c ⁻¹' D i)
    have hbk : c b ∈ (reachStep C W t D)^[k + 1] T := by
      rw [iterate_succ_apply']
      exact Or.inr (mem_iUnion₂.2 ⟨i, hFt hi,
        ⟨c a, ⟨hcak, hia⟩, hc.le_of_le ha.1 hb.1.1 hb.1.2⟩, hb.2⟩)
    rcases hb.1.2.eq_or_lt with h1 | h1
    · rw [h1] at hbk
      exact reachStep_iterate_mono t D T (by omega) hbk
    · have hafter : ∀ u ∈ Ioc b e, c u ∈ ⋃ j ∈ F.erase i, D j := by
        intro u hu
        have hua : u ∈ Icc a e := ⟨hb.1.1.trans hu.1.le, hu.2⟩
        obtain ⟨j, hj, hju⟩ := hcov u hua
        refine mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨?_, hj⟩, hju⟩
        rintro rfl
        exact absurd (le_csSup hBb ⟨hua, hju⟩) (not_le.2 hu.1)
      have hclF : IsClosed (⋃ j ∈ F.erase i, D j) :=
        (F.erase i).finite_toSet.isClosed_biUnion fun j hj => hD j (hFt (Finset.mem_of_mem_erase hj))
      have hbF : c b ∈ ⋃ j ∈ F.erase i, D j := by
        have hcb : ContinuousWithinAt c (Ioc b e) b :=
          (hcont b (hsub hb.1)).mono fun u hu => hsub ⟨hb.1.1.trans hu.1.le, hu.2⟩
        have := hcb.mem_closure (by rw [closure_Ioc h1.ne]; exact ⟨le_rfl, h1.le⟩) hafter
        rwa [hclF.closure_eq] at this
      have := ih (F.erase i) (by rw [Finset.card_erase_of_mem hi, hF]; rfl)
        ((Finset.erase_subset _ _).trans hFt) (k + 1) b (hsub hb.1) hbk fun u hu => by
          rcases hu.1.eq_or_lt with h | h
          · obtain ⟨j, hj, h'⟩ := mem_iUnion₂.1 hbF
            exact ⟨j, hj, h ▸ h'⟩
          · obtain ⟨j, hj, h'⟩ := mem_iUnion₂.1 (hafter u ⟨h, hu.2⟩)
            exact ⟨j, hj, h'⟩
      rwa [show k + 1 + n = k + (n + 1) by omega] at this

/-- **Limits of causal curves of a compact set.** `W` is globally hyperbolic and tarentin (T2), `K` is a compact
subset of an open `V ≤ W`. A limit of points reached from `s` along causal curves of `W` that stay in `K` is in
`J⁺_V(s)`. `V` is neither causally convex nor globally hyperbolic. This replaces the limit of a sequence of causal
curves.

Proof: finitely many diamonds `D i ⊆ V` of `W` cover `K`. A causal curve that stays in `K`, cut at its last time
in one `D i`, then in another, is a chain of at most `#i` relations of `W`, each inside one `D i`, so a relation
of `V` (`Precausality.le_of_diamond_subset`, by gluing). The set of the points reached by `k` such relations is
compact, since `J⁺_W(K') ∩ J⁻_W(b)` is, for `K'` compact. -/
theorem GloballyHyperbolicOn.closure_reachedIn_subset [T2Space M] (hG : C.GloballyHyperbolicOn W)
    (hT : C.TarentinOn W) (hVW : V ≤ W) {K : Set M} (hK : IsCompact K) (hKV : K ⊆ V) (s : M) :
    closure {z | C.ReachedIn W K s z} ⊆ C.Jplus V {s} := by
  classical
  by_cases hsV : s ∈ V
  swap
  · have : {z | C.ReachedIn W K s z} = ∅ := eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨c, a, b, hab, -, ha, -, hm⟩ := hz
      exact hsV (hKV (ha ▸ hm a ⟨le_rfl, hab⟩))
    rw [this, closure_empty]; exact empty_subset _
  -- the cover
  have hcov : ∀ p ∈ K, ∃ a b, p ∈ C.openDiamond W a b ∧ C.diamond W a b ⊆ V := fun p hp =>
    hG.exists_diamond_subset hT (hVW (hKV hp)) (V.isOpen.mem_nhds (hKV hp))
  choose! a b hab habV using hcov
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun p => C.openDiamond W (a p) (b p))
    fun p hp => isOpen_openDiamond.mem_nhds (hab p hp)
  set D : M → Set M := fun p => C.diamond W (a p) (b p)
  have hDc : ∀ i ∈ t, IsClosed (D i) := fun i _ => (hG.2 _ _).isClosed
  -- the reachable sets: compact, and in `J⁺_V(s)`
  have hT' : ∀ k, IsCompact ((reachStep C W t D)^[k] {s}) ∧
      (reachStep C W t D)^[k] {s} ⊆ C.Jplus V {s} := by
    intro k
    induction k with
    | zero => exact ⟨isCompact_singleton, by
        rintro x rfl; exact Precausality.mem_Jplus_singleton.2 (C.le_refl hsV)⟩
    | succ k ih =>
      rw [iterate_succ_apply']
      refine ⟨ih.1.union (t.isCompact_biUnion fun i hi => ?_), union_subset ih.2 (iUnion₂_subset ?_)⟩
      · have h1 := GloballyHyperbolicOn.isCompact_Jplus_inter_Jminus hG hT
          (ih.1.inter_right (hDc i hi)) (fun x hx => hVW (habV i (htK i hi) hx.2)) (b i)
        have h2 : C.Jplus W ((reachStep C W t D)^[k] {s} ∩ D i) ∩ D i =
            C.Jplus W ((reachStep C W t D)^[k] {s} ∩ D i) ∩ C.Jminus W {b i} ∩ D i := by
          rw [inter_assoc, inter_eq_right.2 (diamond_subset_Jminus : D i ⊆ C.Jminus W {b i})]
        rw [h2]
        exact h1.inter_right (hDc i hi)
      · rintro i hi x ⟨⟨y, ⟨hyT, hyD⟩, hyx⟩, hxD⟩
        have hyV := Precausality.mem_Jplus_singleton.1 (ih.2 hyT)
        refine Precausality.mem_Jplus_singleton.2 (C.le_trans hyV ?_)
        exact Precausality.le_of_diamond_subset (P := C.toPrecausality) (C.absolutelyMinimalOn W)
          (hG.2 y x).isClosed hVW hyx ((diamond_subset_diamond hyD hxD).trans (habV i (htK i hi)))
  -- every point is reached in `#t` steps
  have hreach : {z | C.ReachedIn W K s z} ⊆ (reachStep C W t D)^[t.card] {s} := by
    rintro z ⟨c, a₀, e, hae, hc, ha, rfl, hm⟩
    have := mem_reachStep_iterate hDc (T := {s}) hc t.card t rfl Subset.rfl 0 a₀ ⟨le_rfl, hae⟩
      (by simpa using ha) fun u hu => by
        obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (ht (hm u hu))
        exact ⟨i, hi, openDiamond_subset_diamond h⟩
    rwa [zero_add] at this
  exact (closure_minimal hreach (hT' _).1.isClosed).trans (hT' _).2

/-- **The closure of a diamond of an open subset `V` stays in `J⁺_V(s)`, when it stays in `V`.** `W` is
globally hyperbolic, tarentin and causally arc-connected, `V ≤ W` is any open subset: a causal curve of `V` from
`s` to a point of the diamond stays in its closure, which is compact (`closure_reachedIn_subset`). -/
theorem GloballyHyperbolicOn.closure_diamond_subset_Jplus [T2Space M]
    (hG : C.GloballyHyperbolicOn W) (hT : C.TarentinOn W) (hC : C.CausallyArcConnectedOn W)
    (hVW : V ≤ W) (hcl : closure (C.diamond V s z) ⊆ V) :
    closure (C.diamond V s z) ⊆ C.Jplus V {s} := by
  have hL : IsCompact (closure (C.diamond V s z)) := (hG.2 s z).of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => mem_diamond.2
      ⟨C.le_mono hVW (mem_diamond.1 hx).1, C.le_mono hVW (mem_diamond.1 hx).2⟩) (hG.2 s z).isClosed)
  refine (closure_mono fun x hx => ?_).trans (hG.closure_reachedIn_subset hT hVW hL hcl s)
  obtain ⟨hsx, hxz⟩ := mem_diamond.1 hx
  obtain ⟨c, hc, h0, h1⟩ := (hC V hVW s x).1.1 hsx
  exact ⟨c, 0, 1, zero_le_one, CurveOn.mono_opens C.isRelFamily_le hc hVW, h0, h1, fun u hu =>
    subset_closure (mem_diamond.2 ⟨h0 ▸ hc.le_of_le le_rfl hu.1 hu.2,
      C.le_trans (hc.le_of_le hu.1 hu.2 le_rfl) (h1 ▸ hxz)⟩)⟩

/-- **A diamond of an open subset `V` whose closure stays in `V` is compact**, under the same hypotheses. -/
theorem GloballyHyperbolicOn.isCompact_diamond_of_closure_subset [T2Space M]
    (hG : C.GloballyHyperbolicOn W) (hT : C.TarentinOn W) (hC : C.CausallyArcConnectedOn W)
    (hVW : V ≤ W) (hcl : closure (C.diamond V s z) ⊆ V) : IsCompact (C.diamond V s z) := by
  have h1 := hG.closure_diamond_subset_Jplus hT hC hVW hcl
  have h2 := GloballyHyperbolicOn.closure_diamond_subset_Jplus (C := C.dual) (s := z) (z := s)
    (dual_globallyHyperbolicOn.2 hG) (dual_tarentinOn.2 hT) (dual_causallyArcConnectedOn.2 hC) hVW
    (by rwa [dual_diamond])
  rw [dual_diamond] at h2
  refine (hG.2 s z).of_isClosed_subset (isClosed_of_closure_subset fun x hx => ⟨h2 hx, h1 hx⟩)
    fun x hx => mem_diamond.2 ⟨C.le_mono hVW (mem_diamond.1 hx).1, C.le_mono hVW (mem_diamond.1 hx).2⟩

/-! ## 2. The causal core -/

/-- **The causal core of Prop 2.6.** Let `r ≤_W z` and `s ≤_V z`, `V ≤ W`. Suppose that

* `hlim`: a causal curve of `W` over `[0, 1]` that ends at `z` and is in the diamond `J_V(s, z)` on `(0, 1]`
  starts in `J⁺_V(s)`;
* `hlt`: a point of `J_V(s, z)` in the future of `r` in `W` is in `I⁺_V(s)`.

Then `r ≤_V z`. The curve from `r` to `z` is followed back from `z`: at the last parameter where it is still
in `J⁺_V(s)` the point is in the open set `I⁺_V(s)`, so this parameter is `0`. -/
theorem le_of_le_of_forall_lt (hC : C.JoinedByCurvesOn W) (hVW : V ≤ W) (hrz : C.le W r z)
    (hsz : C.le V s z)
    (hlim : ∀ c : ℝ → M, C.CausalCurveOn W c 0 1 → c 1 = z →
      (∀ t ∈ Ioc (0 : ℝ) 1, c t ∈ C.diamond V s z) → C.le V s (c 0))
    (hlt : ∀ x ∈ C.diamond V s z, C.le W r x → C.lt V s x) : C.le V r z := by
  obtain ⟨γ, hγ, h0, h1⟩ := hC hrz
  have hcont : ContinuousOn γ (Icc 0 1) := CurveOn.continuousOn C.isRelFamily_le hγ
  set T : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ∀ u ∈ Icc t 1, C.le V s (γ u)}
  -- in `T`, the curve is in `V` up to `z`
  have hTz : ∀ t ∈ T, C.le V (γ t) z := fun t ht => by
    rw [← h1]
    exact (show C.CausalCurveOn V γ t 1 from CurveOn.restrict hγ ht.1.1 le_rfl hVW
      fun u hu => C.le_mem_right (ht.2 u hu)).le_of_le le_rfl ht.1.2 le_rfl
  have hup : ∀ t ∈ T, ∀ u ∈ Icc t 1, u ∈ T := fun t ht u hu =>
    ⟨⟨ht.1.1.trans hu.1, hu.2⟩, fun v hv => ht.2 v ⟨hu.1.trans hv.1, hv.2⟩⟩
  have h1T : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, fun u hu => by
    rw [le_antisymm hu.2 hu.1, h1]; exact hsz⟩
  have hTb : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  set t₀ := sInf T
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := ⟨le_csInf ⟨1, h1T⟩ fun t ht => ht.1.1, csInf_le hTb h1T⟩
  have hafter : ∀ u ∈ Ioc t₀ 1, u ∈ T := fun u hu => by
    obtain ⟨t, ht, htu⟩ := exists_lt_of_csInf_lt ⟨1, h1T⟩ hu.1
    exact hup t ht u ⟨htu.le, hu.2⟩
  -- the infimum is attained
  have ht₀T : t₀ ∈ T := by
    rcases ht₀.2.eq_or_lt with h | h
    · rw [h]; exact h1T
    have hk : 0 < 1 - t₀ := sub_pos.2 h
    have hc : C.CausalCurveOn W (fun u => γ ((1 - t₀) * u + t₀)) 0 1 := by
      refine CurveOn.comp_affine hk ?_
      rw [mul_zero, zero_add, mul_one, sub_add_cancel]
      exact CurveOn.restrict hγ ht₀.1 le_rfl le_rfl fun u hu => hγ.mem u ⟨ht₀.1.trans hu.1, hu.2⟩
    have h2 := hlim _ hc (by simpa using h1) fun u hu => by
      have hu' := hafter ((1 - t₀) * u + t₀) ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      exact mem_diamond.2 ⟨hu'.2 _ ⟨le_rfl, hu'.1.2⟩, hTz _ hu'⟩
    refine ⟨ht₀, fun u hu => ?_⟩
    rcases hu.1.eq_or_lt with h' | h'
    · rw [← h']; simpa using h2
    · exact (hafter u ⟨h', hu.2⟩).2 u ⟨le_rfl, hu.2⟩
  -- the infimum is `0`, since `I⁺_V(s)` is open
  have hx : C.lt V s (γ t₀) := hlt _ (mem_diamond.2 ⟨ht₀T.2 _ ⟨le_rfl, ht₀.2⟩, hTz _ ht₀T⟩)
    (h0 ▸ hγ.le_of_le le_rfl ht₀.1 ht₀.2)
  rcases ht₀.1.eq_or_lt with h | h
  · rw [← h0, h]; exact hTz _ ht₀T
  exfalso
  have hN : γ ⁻¹' {y | C.lt V s y} ∈ 𝓝[Icc 0 1] t₀ :=
    hcont t₀ ht₀ ((C.isOpen_lt_right V s).mem_nhds hx)
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhdsWithin_iff.1 hN
  have hu0 : max 0 (t₀ - ε / 2) < t₀ := max_lt h (by linarith)
  have huT : max 0 (t₀ - ε / 2) ∈ T := by
    refine ⟨⟨le_max_left _ _, hu0.le.trans ht₀.2⟩, fun v hv => ?_⟩
    rcases le_or_gt t₀ v with h' | h'
    · exact ht₀T.2 v ⟨h', hv.2⟩
    · refine C.le_of_lt (hεN ⟨?_, (le_max_left _ _).trans hv.1, hv.2⟩)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [(le_max_right 0 (t₀ - ε / 2)).trans hv.1]
  exact absurd (csInf_le hTb huT) (not_le.2 hu0)

/-- **From the null cones to the hypothesis of the core.** `r` is not in the past of `s` in `W`, `J⁺_W(r)`
is closed in `W`, and no point of the diamond `J_V(s, z)` is both on the null cone `J⁺_V(s) ∖ I⁺_V(s)` and
on the null cone `J⁺_W(r) ∖ I⁺_W(r)`. Then a point of `J_V(s, z)` in the future of `r` in `W` is in
`I⁺_V(s)`. It is the second half of Sbierski's proof (`:427-433`): a causal curve of `V` from `s` to a point of
the null cone of `s` lies in this null cone, and enters `J⁺_W(r)` at a point of the null cone of `r`. -/
theorem lt_of_forall_null (hC : C.JoinedByCurvesOn V) (hpu : C.PushUpOn V) (hVW : V ≤ W)
    (hcl : closure (C.Jplus W {r}) ∩ W ⊆ C.Jplus W {r}) (hrs : ¬ C.le W r s)
    (hnull : ∀ y ∈ C.diamond V s z, ¬ C.lt V s y → C.le W r y → C.lt W r y) :
    ∀ x ∈ C.diamond V s z, C.le W r x → C.lt V s x := by
  intro x hx hrx
  by_contra hsx
  obtain ⟨hsx', hxz⟩ := mem_diamond.1 hx
  obtain ⟨σ, hσ, h0, h1⟩ := hC hsx'
  have hcont : ContinuousOn σ (Icc 0 1) := CurveOn.continuousOn C.isRelFamily_le hσ
  have hT : IsClosed (Icc (0 : ℝ) 1 ∩ σ ⁻¹' C.Jplus W {r}) := by
    have : Icc (0 : ℝ) 1 ∩ σ ⁻¹' C.Jplus W {r} = Icc 0 1 ∩ σ ⁻¹' closure (C.Jplus W {r}) := by
      ext t
      exact ⟨fun h => ⟨h.1, subset_closure h.2⟩, fun h => ⟨h.1, hcl ⟨h.2, hVW (hσ.mem t h.1)⟩⟩⟩
    rw [this]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
  have hTb : BddBelow (Icc (0 : ℝ) 1 ∩ σ ⁻¹' C.Jplus W {r}) := ⟨0, fun t ht => ht.1.1⟩
  have ht := hT.csInf_mem ⟨1, ⟨zero_le_one, le_rfl⟩, show σ 1 ∈ C.Jplus W {r} from
    Precausality.mem_Jplus_singleton.2 (h1 ▸ hrx)⟩ hTb
  set t₁ := sInf (Icc (0 : ℝ) 1 ∩ σ ⁻¹' C.Jplus W {r})
  have hry : C.le W r (σ t₁) := Precausality.mem_Jplus_singleton.1 ht.2
  have hpos : 0 < t₁ := ht.1.1.lt_of_ne fun h => hrs (by rw [← h0, h]; exact hry)
  have hyx : C.le V (σ t₁) x := h1 ▸ hσ.le_of_le ht.1.1 ht.1.2 le_rfl
  have hlt := hnull (σ t₁) (mem_diamond.2 ⟨h0 ▸ hσ.le_of_le le_rfl ht.1.1 ht.1.2, C.le_trans hyx hxz⟩)
    (fun h => hsx ((hpu V le_rfl).1 h hyx)) hry
  have hN : σ ⁻¹' {y | C.lt W r y} ∈ 𝓝[Icc 0 1] t₁ :=
    hcont t₁ ht.1 ((C.isOpen_lt_right W r).mem_nhds hlt)
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhdsWithin_iff.1 hN
  have hu0 : max 0 (t₁ - ε / 2) < t₁ := max_lt hpos (by linarith)
  have hu : max 0 (t₁ - ε / 2) ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, hu0.le.trans ht.1.2⟩
  refine absurd (csInf_le hTb ⟨hu, Precausality.mem_Jplus_singleton.2 (C.le_of_lt (hεN ⟨?_, hu⟩))⟩)
    (not_le.2 hu0)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [le_max_right 0 (t₁ - ε / 2)]

/-! ## 3. The proposition for an open subset -/

/-- **The form of the target.** Let `V ≤ W`, `s ≪_W r`, and let `A` be stable by `≤_V`-pasts. Suppose that

* `hnull`: every `x ∈ J⁺_V(s)` with `s ≪_W x` has `s ≪_V x`;
* `hclosed`: `J⁺_V(s) ∩ A` is closed in `V`;
* `hlim`: a causal curve that is in `J⁺_V(s) ∩ A` on `(0, 1]` starts in `V`.

Then `J⁺_W(r) ∩ J⁺_V(s) ∩ A ⊆ J⁺_V(r)`. No global hyperbolicity is asked. -/
theorem Jplus_inter_subset_of_lt_imp (hC : C.JoinedByCurvesOn W) (hpu : C.PushUpOn W) (hVW : V ≤ W)
    (hsr : C.lt W s r) {A : Set M} (hA : ∀ x y, C.le V x y → y ∈ A → x ∈ A)
    (hnull : ∀ x, C.le V s x → C.lt W s x → C.lt V s x)
    (hclosed : closure (C.Jplus V {s} ∩ A) ∩ V ⊆ C.Jplus V {s} ∩ A)
    (hlim : ∀ c : ℝ → M, C.CausalCurveOn W c 0 1 →
      (∀ t ∈ Ioc (0 : ℝ) 1, c t ∈ C.Jplus V {s} ∩ A) → c 0 ∈ V) :
    C.Jplus W {r} ∩ C.Jplus V {s} ∩ A ⊆ C.Jplus V {r} := by
  rintro z ⟨⟨hrz, hsz⟩, hzA⟩
  rw [Precausality.mem_Jplus_singleton] at hrz hsz ⊢
  refine le_of_le_of_forall_lt hC hVW hrz hsz (fun c hc _ hcm => ?_) fun x hx hrx =>
    hnull x (mem_diamond.1 hx).1 ((hpu W le_rfl).1 hsr hrx)
  have hcm' : ∀ t ∈ Ioc (0 : ℝ) 1, c t ∈ C.Jplus V {s} ∩ A := fun t ht =>
    ⟨diamond_subset_Jplus (hcm t ht), hA _ _ (mem_diamond.1 (hcm t ht)).2 hzA⟩
  have h0 : c 0 ∈ closure (C.Jplus V {s} ∩ A) :=
    ((CurveOn.continuousOn C.isRelFamily_le hc 0 (left_mem_Icc.2 zero_le_one)).mono
      Ioc_subset_Icc_self).mem_closure (by rw [closure_Ioc zero_ne_one]; exact left_mem_Icc.2 zero_le_one) hcm'
  exact Precausality.mem_Jplus_singleton.1 (hclosed ⟨h0, hlim c hc hcm'⟩).1

/-- **Prop 2.6, the printed hypothesis read on the null cones.** `W` is globally hyperbolic, tarentin,
causally arc-connected, with push-up; `V ≤ W` is open, `s ≤_W r`; `A` is a set of points `z` whose diamond
`J_V(s, z)` has its closure in `V`. If no point is both on the null cone `J⁺_V(s) ∖ I⁺_V(s)` and on the null
cone `J⁺_W(r) ∖ I⁺_W(r)`, then `J⁺_W(r) ∩ J⁺_V(s) ∩ A ⊆ J⁺_V(r)`. -/
theorem GloballyHyperbolicOn.Jplus_inter_subset_of_disjoint_null [T2Space M]
    (hG : C.GloballyHyperbolicOn W) (hT : C.TarentinOn W) (hC : C.CausallyArcConnectedOn W)
    (hpu : C.PushUpOn W) (hVW : V ≤ W) (hsr : C.le W s r) {A : Set M}
    (hcl : ∀ z ∈ A, closure (C.diamond V s z) ⊆ V)
    (hnull : Disjoint (C.Jplus V {s} \ C.Iplus V {s}) (C.Jplus W {r} \ C.Iplus W {r})) :
    C.Jplus W {r} ∩ C.Jplus V {s} ∩ A ⊆ C.Jplus V {r} := by
  rintro z ⟨⟨hrz, hsz⟩, hzA⟩
  by_cases hrs : C.le W r s
  · rwa [hG.1 hrs hsr]
  rw [Precausality.mem_Jplus_singleton] at hrz hsz ⊢
  refine le_of_le_of_forall_lt hC.joinedByCurvesOn hVW hrz hsz (fun c hc _ hcm => ?_) ?_
  · exact Precausality.mem_Jplus_singleton.1 (hG.closure_diamond_subset_Jplus hT hC hVW (hcl z hzA)
      (((CurveOn.continuousOn C.isRelFamily_le hc 0 (left_mem_Icc.2 zero_le_one)).mono
        Ioc_subset_Icc_self).mem_closure
          (by rw [closure_Ioc zero_ne_one]; exact left_mem_Icc.2 zero_le_one) hcm))
  · refine lt_of_forall_null (hC.mono hVW).joinedByCurvesOn (fun U hU => hpu U (hU.trans hVW)) hVW
      (hG.closure_Jplus_inter_subset hT r (C.le_mem_left hrz)) hrs fun y hy hsy hry => ?_
    by_contra hry'
    exact disjoint_left.1 hnull ⟨diamond_subset_Jplus hy, by simpa using hsy⟩
      ⟨by simpa using hry, by simpa using hry'⟩

/-- **The two readings of the null hypothesis.** If `s ≪_W r` and every `x ∈ J⁺_V(s)` with `s ≪_W x` has
`s ≪_V x`, then the null cone of `s` in `V` does not meet the causal future of `r` in `W`; so it does not
meet the null cone of `r`. Only push-up on `W` is used. -/
theorem disjoint_null_of_lt_imp (hpu : C.PushUpOn W) (hsr : C.lt W s r)
    (hnull : ∀ x, C.le V s x → C.lt W s x → C.lt V s x) :
    Disjoint (C.Jplus V {s} \ C.Iplus V {s}) (C.Jplus W {r} \ C.Iplus W {r}) := by
  refine disjoint_left.2 fun x hx hrx => hx.2 (Precausality.mem_Iplus_singleton.2
    (hnull x (Precausality.mem_Jplus_singleton.1 hx.1)
      ((hpu W le_rfl).1 hsr (Precausality.mem_Jplus_singleton.1 hrx.1))))

/-- **Prop 2.6 under the chronological hypothesis**: `Jplus_inter_subset_of_disjoint_null`, with
« every `x ∈ J⁺_V(s)` with `s ≪_W x` has `s ≪_V x` » for the null cones. -/
theorem GloballyHyperbolicOn.Jplus_inter_subset_of_lt_imp [T2Space M]
    (hG : C.GloballyHyperbolicOn W) (hT : C.TarentinOn W) (hC : C.CausallyArcConnectedOn W)
    (hpu : C.PushUpOn W) (hVW : V ≤ W) (hsr : C.lt W s r) {A : Set M}
    (hcl : ∀ z ∈ A, closure (C.diamond V s z) ⊆ V)
    (hnull : ∀ x, C.le V s x → C.lt W s x → C.lt V s x) :
    C.Jplus W {r} ∩ C.Jplus V {s} ∩ A ⊆ C.Jplus V {r} :=
  hG.Jplus_inter_subset_of_disjoint_null hT hC hpu hVW (C.le_of_lt hsr) hcl
    (disjoint_null_of_lt_imp hpu hsr hnull)

end Causality

/-! ## 4. The proposition for a chart of an extension -/

open Causality

section Embedding

variable {N : Type v} [TopologicalSpace N] {CN : Causality N} {ι : N → M} {C' : Causality M}
  {V Ũ : Opens M} {s r : N} {t : M}

/-- A point `z` of the past of `t` in the chart, for the wide causality, has its diamond `J_V(s, z)`
relatively compact in `V`: the printed compactness and (2.3) give the hypothesis of the theorems above. -/
theorem closure_diamond_preimage_subset (hι : Continuous ι)
    (hfr : ∀ x : N, ι x ∈ Ũ → ι x ∉ frontier (V : Set M))
    (hnest : ∀ x y : N, CN.le (preimageOpens hι V) x y → C'.le Ũ (ι x) (ι y))
    (hcl : closure (C'.diamond Ũ (ι s) t) ⊆ Ũ) {z : N} (hz : C'.le Ũ (ι z) t) :
    closure (CN.diamond (preimageOpens hι V) s z) ⊆ preimageOpens hι V := by
  intro x hx
  have h1 : ι x ∈ closure (C'.diamond Ũ (ι s) t) := map_mem_closure hι hx fun y hy =>
    mem_diamond.2 ⟨hnest _ _ (mem_diamond.1 hy).1, C'.le_trans (hnest _ _ (mem_diamond.1 hy).2) hz⟩
  have h2 : ι x ∈ closure (V : Set M) := map_mem_closure hι hx fun y hy =>
    CN.le_mem_right (mem_diamond.1 hy).1
  by_contra h
  exact hfr x (hcl h1) (V.isOpen.frontier_eq ▸ ⟨h2, h⟩)

/-- **Prop 2.6 for a chart**, future boundary. `ι : N → M` is an open embedding of a spacetime `N`, globally
hyperbolic, tarentin, causally arc-connected, with push-up. `Ũ` is an open set of `M` with a causality `C'` read
on `Ũ` only (that of `g̃_w`), `V` an open set of `M` whose frontier misses `ι(N)` in `Ũ` ((2.3), for
`V = Ũ_<`), and `≤` of `N` in `V` is in `≤` of `C'` in `Ũ`. Let `s ≤ r` in `N` and let
`J⁺_{C'}(ι s, Ũ) ∩ J⁻_{C'}(t, Ũ)` have its closure in `Ũ`. If the null cone of `s` in `V` and that of `r`
in `N` are disjoint, then

`ι(J⁺(r, N)) ∩ J⁺(ι s, V) ∩ J⁻_{C'}(t, Ũ) ⊆ J⁺(ι r, V)`.

No causality of `M` is related to that of `N` outside `V`, so no time orientation of the extension is asked. -/
theorem image_Jplus_inter_subset_of_disjoint_null [T2Space N] (hι : IsOpenEmbedding ι)
    (hG : CN.GloballyHyperbolic) (hT : CN.Tarentin) (hC : CN.CausallyArcConnected) (hpu : CN.PushUp)
    (hfr : ∀ x : N, ι x ∈ Ũ → ι x ∉ frontier (V : Set M))
    (hnest : ∀ x y : N, CN.le (preimageOpens hι.continuous V) x y → C'.le Ũ (ι x) (ι y))
    (hsr : CN.le ⊤ s r) (hcl : closure (C'.diamond Ũ (ι s) t) ⊆ Ũ)
    (hnull : Disjoint
      (CN.Jplus (preimageOpens hι.continuous V) {s} \ CN.Iplus (preimageOpens hι.continuous V) {s})
      (CN.Jplus ⊤ {r} \ CN.Iplus ⊤ {r})) :
    ι '' CN.Jplus ⊤ {r} ∩ ι '' CN.Jplus (preimageOpens hι.continuous V) {s} ∩ C'.Jminus Ũ {t} ⊆
      ι '' CN.Jplus (preimageOpens hι.continuous V) {r} := by
  rintro _ ⟨⟨⟨z, hrz, rfl⟩, ⟨z', hsz, hzz'⟩⟩, hzt⟩
  obtain rfl := hι.injective hzz'
  refine ⟨z', (globallyHyperbolicOn_top.2 hG).Jplus_inter_subset_of_disjoint_null
    (tarentinOn_top.2 hT) hC (pushUpOn_top.2 hpu) le_top hsr
    (A := {z | C'.le Ũ (ι z) t}) (fun z hz => closure_diamond_preimage_subset hι.continuous hfr
      hnest hcl hz) hnull ⟨⟨hrz, hsz⟩, Precausality.mem_Jminus_singleton.1 hzt⟩, rfl⟩

/-- **The same under the chronological hypothesis**: `s ≪ r`, and every `x ∈ J⁺_V(s)` with `s ≪ x` in `N`
has `s ≪_V x`. -/
theorem image_Jplus_inter_subset_of_lt_imp [T2Space N] (hι : IsOpenEmbedding ι)
    (hG : CN.GloballyHyperbolic) (hT : CN.Tarentin) (hC : CN.CausallyArcConnected) (hpu : CN.PushUp)
    (hfr : ∀ x : N, ι x ∈ Ũ → ι x ∉ frontier (V : Set M))
    (hnest : ∀ x y : N, CN.le (preimageOpens hι.continuous V) x y → C'.le Ũ (ι x) (ι y))
    (hsr : CN.lt ⊤ s r) (hcl : closure (C'.diamond Ũ (ι s) t) ⊆ Ũ)
    (hnull : ∀ x : N, CN.le (preimageOpens hι.continuous V) s x → CN.lt ⊤ s x →
      CN.lt (preimageOpens hι.continuous V) s x) :
    ι '' CN.Jplus ⊤ {r} ∩ ι '' CN.Jplus (preimageOpens hι.continuous V) {s} ∩ C'.Jminus Ũ {t} ⊆
      ι '' CN.Jplus (preimageOpens hι.continuous V) {r} :=
  image_Jplus_inter_subset_of_disjoint_null hι hG hT hC hpu hfr hnest (CN.le_of_lt hsr) hcl
    (disjoint_null_of_lt_imp (pushUpOn_top.2 hpu) hsr hnull)

/-- **Prop 2.6 for a chart, past boundary**: the time reversal, the form used for (4.10). -/
theorem image_Jminus_inter_subset_of_disjoint_null [T2Space N] (hι : IsOpenEmbedding ι)
    (hG : CN.GloballyHyperbolic) (hT : CN.Tarentin) (hC : CN.CausallyArcConnected) (hpu : CN.PushUp)
    (hfr : ∀ x : N, ι x ∈ Ũ → ι x ∉ frontier (V : Set M))
    (hnest : ∀ x y : N, CN.le (preimageOpens hι.continuous V) x y → C'.le Ũ (ι x) (ι y))
    (hrs : CN.le ⊤ r s) (hcl : closure (C'.diamond Ũ t (ι s)) ⊆ Ũ)
    (hnull : Disjoint
      (CN.Jminus (preimageOpens hι.continuous V) {s} \ CN.Iminus (preimageOpens hι.continuous V) {s})
      (CN.Jminus ⊤ {r} \ CN.Iminus ⊤ {r})) :
    ι '' CN.Jminus ⊤ {r} ∩ ι '' CN.Jminus (preimageOpens hι.continuous V) {s} ∩ C'.Jplus Ũ {t} ⊆
      ι '' CN.Jminus (preimageOpens hι.continuous V) {r} :=
  image_Jplus_inter_subset_of_disjoint_null (CN := CN.dual) (C' := C'.dual) hι
    (dual_globallyHyperbolic.2 hG) (dual_tarentin.2 hT) (dual_causallyArcConnectedOn.2 hC)
    (dual_pushUp.2 hpu) hfr (fun x y h => hnest y x h) hrs (by rwa [dual_diamond]) hnull

/-- **The past form under the chronological hypothesis.** -/
theorem image_Jminus_inter_subset_of_lt_imp [T2Space N] (hι : IsOpenEmbedding ι)
    (hG : CN.GloballyHyperbolic) (hT : CN.Tarentin) (hC : CN.CausallyArcConnected) (hpu : CN.PushUp)
    (hfr : ∀ x : N, ι x ∈ Ũ → ι x ∉ frontier (V : Set M))
    (hnest : ∀ x y : N, CN.le (preimageOpens hι.continuous V) x y → C'.le Ũ (ι x) (ι y))
    (hrs : CN.lt ⊤ r s) (hcl : closure (C'.diamond Ũ t (ι s)) ⊆ Ũ)
    (hnull : ∀ x : N, CN.le (preimageOpens hι.continuous V) x s → CN.lt ⊤ x s →
      CN.lt (preimageOpens hι.continuous V) x s) :
    ι '' CN.Jminus ⊤ {r} ∩ ι '' CN.Jminus (preimageOpens hι.continuous V) {s} ∩ C'.Jplus Ũ {t} ⊆
      ι '' CN.Jminus (preimageOpens hι.continuous V) {r} :=
  image_Jplus_inter_subset_of_lt_imp (CN := CN.dual) (C' := C'.dual) hι
    (dual_globallyHyperbolic.2 hG) (dual_tarentin.2 hT) (dual_causallyArcConnectedOn.2 hC)
    (dual_pushUp.2 hpu) hfr (fun x y h => hnest y x h) hrs (by rwa [dual_diamond]) hnull

/-- **(4.10) for the data of a past boundary chart.** `d` is a past boundary chart of `ι(N)` for a causality
`C₀` read on `Ũ` (that of `g̃`), with inside `V`; as in `Causal.FlrwTwoCausalities`, `C₀` and `N` have the same
chronology in `V`, and the frontier of `V` in `Ũ` misses `ι(N)`. `C'` (that of `g̃_w`) contains `≤` of `N` in
`V`. Let `ι r ∈ V` and `ι r ≪ ι s` in `Ũ` for `C₀`, and let `J⁺_{C'}(t, Ũ) ∩ J⁻_{C'}(ι s, Ũ)` have its closure
in `Ũ`. If every `x ∈ J⁻_V(s)` with `x ≪ s` in `N` has `x ≪_V s`, then
`ι(J⁻(r, N)) ∩ J⁻(ι s, V) ∩ J⁺_{C'}(t, Ũ) ⊆ J⁻(ι r, V)`. -/
theorem image_Jminus_inter_subset_of_pastBoundaryChartData [T2Space N] (hι : IsOpenEmbedding ι)
    (hG : CN.GloballyHyperbolic) (hT : CN.Tarentin) (hC : CN.CausallyArcConnected) (hpu : CN.PushUp)
    {C₀ : Causality M} {p : M} (d : C₀.PastBoundaryChartData ⟨range ι, hι.isOpen_range⟩ Ũ p)
    (hagree : ∀ U : Opens M, U ≤ d.inside → ∀ x y : N,
      CN.lt (preimageOpens hι.continuous U) x y ↔ C₀.lt U (ι x) (ι y))
    (hfr : ∀ x : N, ι x ∈ Ũ → ι x ∉ frontier (d.inside : Set M))
    (hnest : ∀ x y : N, CN.le (preimageOpens hι.continuous d.inside) x y → C'.le Ũ (ι x) (ι y))
    (hr : ι r ∈ d.inside) (hrs : C₀.lt Ũ (ι r) (ι s)) (hcl : closure (C'.diamond Ũ t (ι s)) ⊆ Ũ)
    (hnull : ∀ x : N, CN.le (preimageOpens hι.continuous d.inside) x s → CN.lt ⊤ x s →
      CN.lt (preimageOpens hι.continuous d.inside) x s) :
    ι '' CN.Jminus ⊤ {r} ∩ ι '' CN.Jminus (preimageOpens hι.continuous d.inside) {s} ∩
      C'.Jplus Ũ {t} ⊆ ι '' CN.Jminus (preimageOpens hι.continuous d.inside) {r} :=
  image_Jminus_inter_subset_of_lt_imp hι hG hT hC hpu hfr hnest
    (CN.lt_mono le_top ((hagree _ le_rfl r s).2 (Precausality.mem_Iplus_singleton.1
      (d.futureClosed _ hr (Precausality.mem_Iplus_singleton.2 hrs))))) hcl hnull

end Embedding

end Causal
