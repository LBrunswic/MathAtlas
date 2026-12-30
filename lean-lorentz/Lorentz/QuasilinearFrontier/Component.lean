import Lorentz.QuasilinearFrontier.Abstract
import Causal.Ers464WithoutArc
import Causal.UnionGloballyHyperbolic
import Causal.NestedClosed
import Causal.Ers482Solution
import Causal.CauchySliceCausal

/-!
# Where two developments agree, and when there is a largest one: the causal argument

Programme target T-loc-common-development-component (for the lecture notes, `lectures/ett/10-waves.tex`; no metric: the
imports are lean-causal and `Lorentz.QuasilinearFrontier.Abstract`, which has none). Source: Eperon–Reall–Sbierski 1802.03020, § 4.2, `ghd_02_19.tex`: Theorem 4.64 (`:858`) and the
component (`:850`), Lemmas 4.70 and 4.72, Corollaries 4.71 and 4.73, Theorems 4.77 and 4.80, Remark 4.78. **No label is marked**: the
equation is abstract, and its local uniqueness is a hypothesis. For the solutions of (4.61) the printed theorems are in
`Lorentz.QuasilinearUniqueness`, `Lorentz.SubluminalUniqueness`, `Lorentz.UniqueMaximalGhd` and `Lorentz.SubluminalMughd`.

> « Note that if U₁ ∩ U₂ is disconnected, the same argument shows that the domain W of the MCGHD equals the connected component of
> U₁ ∩ U₂ that contains S. » (`:850`)

* `Causality.frontierStaysIn_of_agree`: `FrontierStaysIn U₁ S V (U₁ ∩ U₂)` for a common development `V`, when the relations of the two
  causalities agree on `V`. `frontierStaysIn_of_transfer` asks more of the pair (a causal curve in `∂V` is causal for both).
* `Causality.maxCommonDevelopment_eq_connectedComponentIn`: the greatest common development is the component that contains `S`.
* `IsCausalEquation sol cau`: the solutions of an equation on the open sets of `M`, each with its causality.
  `IsHyperbolicDevelopment`, `LocallyUnique`, `IsLargestDevelopment`.
* `LocallyUnique.exists_component` (theorem « where two developments agree » of the notes), `LocallyUnique.eqOn`.
* `LocallyUnique.exists_iSup`: a family of developments, whose domains meet two by two in connected sets, has a union.
* `LocallyUnique.exists_isLargestDevelopment_iff`: there is a largest development if and only if there is one, and the domains of
  any two meet in a connected set.
* `LocallyUnique.exists_isLargestDevelopment_of_faster`: all developments are faster than a fixed causality `T`, each inextensible
  curve of which meets `S` at most once.
* `LocallyUnique.exists_isLargest_of_slower`: all are slower than a fixed causality `C'`, for which `S` is acausal. Then there is a
  largest one among those of which `S` is a Cauchy surface for `C'` too, and these agree with every development.

## Hypothesis checklist

| source | here |
|---|---|
| the background `ℝ^{d+1}` | ⚠ weakened: `M` Hausdorff, second countable |
| (4.61), the same data | ⚠ abstract: `IsCausalEquation`: solutions are local, restrict and glue; the causality depends on the solution only (`CausalityFollows`) |
| `g(u, du)` smooth, Lorentzian, time-oriented | ⚠ named, in `IsCausalEquation`: causally arc-connected, push-up, chronal neighbours; true for a locally Lipschitz metric |
| GHD | ✓ `IsHyperbolicDevelopment`: `S` in ETT's sense a Cauchy surface, and `U` globally hyperbolic |
| `S` connected | ✓ `IsConnected S` (non-empty, to name the component) |
| Proposition 4.63 | ⚠ named: `LocallyUnique`, a common development exists |
| Theorem 4.64, Steps 3 to 5 | ⚠ named: `LocallyUnique`, `SliceRestart` with a strictly larger common development |
| Theorem 4.64, Step 2, « γ([0,1]) ⊆ U₂ » | ✓ proved (`frontierStaysIn_of_agree`), without null geodesics |
| (4.62), the field `T` | ⚠ weakened: a causality `T` on `M`, causal, causally arc-connected, without causal end, a limit of its relations on a small open set being a relation (`LocalLimitsAt`; true if `≤_V` is closed on arbitrarily small open `V`, `localLimitsAt_of_small`), and `CurveNestedOn T (cau u) U` for every development |
| `S` meets each maximal integral curve of `T` at most once | ✓ for the inextensible curves of `T` |
| subluminal | ⚠ weakened: `CurveNestedOn (cau u) C' U` for every development, `C'` any causal causality |
| `S` acausal for Minkowski | ✓ `C'.IsAcausal S` |
| Theorem 4.75, a GHD exists | ⚠ carried; in the slower case, one of which `S` is a Cauchy surface for `C'` too |

## SCOPE (disclosed)

* « Largest » is among all the developments (or all those of a class) and has the values too: `U' ≤ U` and `u = u'` on `U'`.
* `LocallyUnique` asks the restart for every common development, not only for the greatest one, as `ers_theorem_4_64` does.
* A solution is a function on `M` of which only the values on `U` count, as in `Causal.ErsMughd`.
* Instances: `QuasilinearUniqueness.AbstractForm`. A subluminal equation (4.61) with smooth `g`, `F` is a causal equation with
  `LocallyUnique`, nothing cited; the slower and the faster theorems are applied, and for the Born–Infeld data of Theorem 3.45 there is no
  largest development. They cannot be in this file, which is below the uniqueness of the solutions.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter

namespace Causal

universe u v

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable {C D : Causality M} {U₁ U₂ V : Opens M} {S : Set M} [T2Space M] [SecondCountableTopology M]

/-- One half of `frontierStaysIn_of_agree`: the part in the past of `S`. The points `z` after `r` and close to it are in `V`, and
after `q` in `U₂`, since `q` is a limit of points of `V`; they are in the past of `S`; so `r` is in the closure of the compact set
`J⁺(q) ∩ J⁻(S)` of `U₂`. -/
theorem mem_of_mem_frontier_of_agree (hle : ∀ x y, C.le V x y → D.le V x y) (hG₁ : C.GloballyHyperbolicOn U₁)
    (hC₁ : C.CausallyArcConnectedOn U₁) (hP₁ : C.PushUpOn U₁) (hN₁ : C.ChronalNeighboursOn U₁)
    (hS₁ : C.IsCauchySurfaceOn U₁ S) (hG₂ : D.GloballyHyperbolicOn U₂) (hT₂ : D.TarentinOn U₂)
    (hK₂ : D.CompactSlabs U₂ S) (hVU : V ≤ U₁ ⊓ U₂) (hSV : S ⊆ V)
    (hS : C.IsCauchySurfaceOn V S) {q r : M} (hq : q ∈ frontier (V : Set M)) (hq2 : q ∈ U₂)
    (hqr : C.le U₁ q r) (hr : r ∈ frontier (V : Set M)) (hrJ : r ∈ C.Jminus U₁ S) : r ∈ U₂ := by
  have hV₁ := hVU.trans inf_le_left
  have hV₂ := hVU.trans inf_le_right
  have hrS : r ∉ S := fun h ↦ (V.isOpen.frontier_eq ▸ hr).2 (hSV h)
  obtain ⟨N, hrN, hNU, hNJ⟩ := exists_nhds_subset_Jminus hG₁ hC₁ hN₁ hS₁ hrJ hrS
  have hac := hS₁.isAcausalOn_of_t1_secondCountable hC₁
  have hcl : r ∈ closure (D.Jplus U₂ {q} ∩ D.Jminus U₂ S) := by
    refine mem_closure_iff.2 fun O hO hrO ↦ ?_
    obtain ⟨z, hz, hrz⟩ := (hN₁ (N ⊓ ⟨O, hO⟩) (inf_le_left.trans hNU) r ⟨hrN, hrO⟩).2
    have hrz' : C.lt U₁ r z := C.lt_mono (inf_le_left.trans hNU) hrz
    have hzJ := hNJ hz.1
    have hqz : C.lt U₁ q z := (hP₁ U₁ le_rfl).2 hqr hrz'
    obtain ⟨x', hx', hx'V⟩ := mem_closure_iff.1 hr.1 _ (C.isOpen_lt_left U₁ z) hrz'
    have hzV := C.le_mem_right (le_of_mem_Jminus hG₁.1 hC₁ hS₁ hV₁ hS hx'V (C.le_of_lt hx') hzJ)
    refine ⟨z, hz.2, ?_, ?_⟩
    · -- closedness in `U₂`
      have : q ∈ closure (D.Jminus U₂ {z}) := by
        refine mem_closure_iff.2 fun O' hO' hqO' ↦ ?_
        obtain ⟨v, ⟨hv1, hv2⟩, hvV⟩ := mem_closure_iff.1 hq.1 _ (hO'.inter (C.isOpen_lt_left U₁ z)) ⟨hqO', hqz⟩
        exact ⟨v, hv1, z, rfl, D.le_mono hV₂ (hle _ _ (le_of_mem_Jminus hG₁.1 hC₁ hS₁ hV₁ hS hvV (C.le_of_lt hv2) hzJ))⟩
      obtain ⟨z', rfl, h⟩ := hG₂.closure_Jminus_inter_subset hT₂ z (hV₂ hzV) ⟨this, hq2⟩
      exact ⟨q, rfl, h⟩
    · rcases splitBy_of_t1_secondCountable hS z hzV with ⟨s, hs, h⟩ | ⟨s, hs, h⟩
      · obtain ⟨s', hs', h'⟩ := hzJ
        have h1 := C.le_mono hV₁ h
        have h2 := hac s hs s' hs' (C.le_trans h1 h')
        subst h2
        have := hG₁.1 h1 h'
        subst this
        exact ⟨s, hs, D.le_refl (hV₂ hzV)⟩
      · exact ⟨s, hs, D.le_mono hV₂ (hle _ _ h)⟩
  have := (hK₂ q).2.isClosed.closure_subset hcl
  obtain ⟨⟨_, _, h⟩, _⟩ := this
  exact D.le_mem_right h

/-- **The frontier of `V` below a point of `U₂` stays in `U₂`**, from the inclusion of the relations on `V` only. So the hypothesis `hstay`
of `Causal.Causality.ers_theorem_4_64` can be dropped when `U₂` too is globally hyperbolic, for a causality `D` which agrees with `C` on the
common developments, and both have push-up and chronal neighbours (`maxCommonDevelopment_eq_connectedComponentIn`).
`Causal.Causality.frontierStaysIn_of_transfer` compares also the curves in `∂V`, but is for any union `L` of components, and `S ∩ L ⊆ V`. -/
theorem frontierStaysIn_of_agree (hle : ∀ x y, C.le V x y → D.le V x y) (hG₁ : C.GloballyHyperbolicOn U₁)
    (hC₁ : C.CausallyArcConnectedOn U₁) (hP₁ : C.PushUpOn U₁) (hN₁ : C.ChronalNeighboursOn U₁)
    (hS₁ : C.IsCauchySurfaceOn U₁ S) (hG₂ : D.GloballyHyperbolicOn U₂) (hT₂ : D.TarentinOn U₂)
    (hK₂ : D.CompactSlabs U₂ S) (hVU : V ≤ U₁ ⊓ U₂) (hSV : S ⊆ V)
    (hS : C.IsCauchySurfaceOn V S) : C.FrontierStaysIn U₁ S V ((U₁ ⊓ U₂ : Opens M) : Set M) := by
  refine fun q hq ↦ ⟨?_, ?_⟩
  · rintro - r ⟨⟨⟨q', rfl, hrq⟩, hrJ⟩, hr⟩
    refine ⟨C.le_mem_left hrq, ?_⟩
    exact mem_of_mem_frontier_of_agree (C := C.dual) (D := D.dual) (fun x y h ↦ hle y x h) (dual_globallyHyperbolicOn.2 hG₁)
      (dual_causallyArcConnectedOn.2 hC₁) (dual_pushUpOn.2 hP₁) (fun O hO v hv ↦ (hN₁ O hO v hv).symm)
      (dual_isCauchySurfaceOn.2 hS₁) (dual_globallyHyperbolicOn.2 hG₂) (dual_tarentinOn.2 hT₂)
      (fun x ↦ (hK₂ x).symm) hVU hSV (dual_isCauchySurfaceOn.2 hS) hq.1 hq.2.2 hrq hr hrJ
  · rintro - r ⟨⟨⟨q', rfl, hqr⟩, hrJ⟩, hr⟩
    exact ⟨C.le_mem_right hqr, mem_of_mem_frontier_of_agree hle hG₁ hC₁ hP₁ hN₁ hS₁ hG₂ hT₂ hK₂ hVU hSV hS hq.1 hq.2.2 hqr hr hrJ⟩

/-- **The greatest common development is the component of `U₁ ∩ U₂` that contains `S`**, `S` connected. `agree V` says that the two
solutions are equal on `V`, `C` and `D` are their causalities; the hypotheses left are the local uniqueness and the restart. -/
theorem maxCommonDevelopment_eq_connectedComponentIn {agree : Opens M → Prop} (hglue : AgreementGlues agree)
    (hle : ∀ V : Opens M, V ≤ U₁ ⊓ U₂ → agree V → ∀ x y, C.le V x y → D.le V x y)
    (hG₁ : C.GloballyHyperbolicOn U₁) (hC₁ : C.CausallyArcConnectedOn U₁) (hP₁ : C.PushUpOn U₁)
    (hN₁ : C.ChronalNeighboursOn U₁) (hS₁ : C.IsCauchySurfaceOn U₁ S)
    (hG₂ : D.GloballyHyperbolicOn U₂) (hC₂ : D.CausallyArcConnectedOn U₂) (hP₂ : D.PushUpOn U₂)
    (hN₂ : D.ChronalNeighboursOn U₂) (hS₂ : D.IsCauchySurfaceOn U₂ S) (hSc : IsPreconnected S)
    {s : M} (hs : s ∈ S) (hlocal : ∃ V, C.IsCommonDevelopment S U₁ U₂ agree V)
    (hstep : ∀ V, C.IsCommonDevelopment S U₁ U₂ agree V →
      C.SliceRestart U₁ S V ((U₁ ⊓ U₂ : Opens M) : Set M)
        (fun _ => ∃ V', C.IsCommonDevelopment S U₁ U₂ agree V' ∧ V < V')) :
    C.IsCommonDevelopment S U₁ U₂ agree (C.maxCommonDevelopment S U₁ U₂ agree) ∧
      (C.maxCommonDevelopment S U₁ U₂ agree : Set M) =
        connectedComponentIn ((U₁ ⊓ U₂ : Opens M) : Set M) s := by
  have hV₀ := isCommonDevelopment_maxCommonDevelopment_of_isCauchySurfaceOn_secondCountable hglue hG₁.1 hS₁ hlocal
  set V₀ := C.maxCommonDevelopment S U₁ U₂ agree
  refine ⟨hV₀, ?_⟩
  have hK₁ := compactSlabs_of_isCauchySurfaceOn hG₁ hC₁ hP₁ hN₁ hS₁
  have hK₂ := compactSlabs_of_isCauchySurfaceOn hG₂ hC₂ hP₂ hN₂ hS₂
  have hstay := frontierStaysIn_of_agree (hle _ hV₀.le hV₀.agree) hG₁ hC₁ hP₁ hN₁ hS₁ hG₂ (ChronalNeighboursOn.tarentinOn hN₂) hK₂
    hV₀.le hV₀.subset hV₀.cauchy
  have hfr : frontier (V₀ : Set M) ∩ ((U₁ ⊓ U₂ : Opens M) : Set M) = ∅ := by
    by_contra hne
    obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨p, hp, hsp⟩ := exists_isSpacelikeBoundaryPoint hG₁ (ChronalNeighboursOn.tarentinOn hN₁)
      (splitBy_of_t1_secondCountable hS₁) hK₁ (fun x hx => hx.1) hstay hq
    obtain ⟨V', hV', hlt⟩ := hstep _ hV₀ p hp hsp
    exact lt_irrefl _ (hlt.trans_le (le_sSup hV'))
  refine Subset.antisymm ((isPreconnected_of_isCauchySurfaceOn_of_t1_secondCountable hSc hV₀.subset
    hV₀.cauchy).subset_connectedComponentIn (hV₀.subset hs) hV₀.le) ?_
  by_contra hnot
  obtain ⟨x, hx, hxV⟩ := not_subset.1 hnot
  have hsub := connectedComponentIn_subset ((U₁ ⊓ U₂ : Opens M) : Set M) s
  obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_connectedComponentIn (V₀ : Set M) (closure (V₀ : Set M))ᶜ V₀.isOpen
    isClosed_closure.isOpen_compl (fun y hy ↦ by
      by_cases h : y ∈ closure (V₀ : Set M)
      · by_cases h' : y ∈ (V₀ : Set M)
        · exact Or.inl h'
        · exact absurd (show y ∈ frontier (V₀ : Set M) ∩ _ from ⟨V₀.isOpen.frontier_eq ▸ ⟨h, h'⟩, hsub hy⟩)
            (hfr ▸ notMem_empty y)
      · exact Or.inr h)
    ⟨s, mem_connectedComponentIn (hV₀.le (hV₀.subset hs)), hV₀.subset hs⟩
    ⟨x, hx, fun h ↦ (hfr ▸ notMem_empty x : x ∉ frontier (V₀ : Set M) ∩ _)
      ⟨V₀.isOpen.frontier_eq ▸ ⟨h, hxV⟩, hsub hx⟩⟩
  exact hz2 (subset_closure hz1)

end Causality

/-- The local hypothesis on `T` in the faster case, from arbitrarily small open sets `V` on which `≤_V` is closed. -/
theorem Causality.localLimitsAt_of_small {T : Causality M} {p : M} (h : ∀ N : Opens M, p ∈ N → ∃ V ≤ N, p ∈ V ∧
    closure {z : M × M | T.le V z.1 z.2} ∩ ((V : Set M) ×ˢ (V : Set M)) ⊆ {z : M × M | T.le V z.1 z.2}) :
    NestedClosed.LocalLimitsAt T ⊤ p := fun N _ hpN ↦ by
  obtain ⟨V, hVN, hpV, hV⟩ := h N hpN
  exact ⟨V, hpV, fun z hz ↦ T.le_mono hVN (hV hz)⟩

/-! ## An equation whose solutions have their own causality -/

variable {β : Type v}

/-- **The solutions of an equation on the open sets of `M`, each with its causality**: `sol U u` says that `u` is a solution on `U`, with
the initial data; `cau u` is on `U` the causality of `u`. -/
structure IsCausalEquation (sol : Opens M → (M → β) → Prop) (cau : (M → β) → Causality M) : Prop where
  isLocal : SolutionLocal sol
  restricts : SolutionRestricts sol
  glue : SolutionsGlue sol
  follows : CausalityFollows cau
  arcConnectedOn : ∀ U u, sol U u → (cau u).CausallyArcConnectedOn U
  pushUpOn : ∀ U u, sol U u → (cau u).PushUpOn U
  chronalNeighboursOn : ∀ U u, sol U u → (cau u).ChronalNeighboursOn U

/-- **A globally hyperbolic development** of `S`: `sol U u`, and `(cau u).IsGHDevelopment S U` of `Causal.UnionGloballyHyperbolic`. -/
def IsHyperbolicDevelopment (sol : Opens M → (M → β) → Prop) (cau : (M → β) → Causality M) (S : Set M) (U : Opens M) (u : M → β) :
    Prop := IsDevelopment sol cau S U u ∧ (cau u).GloballyHyperbolicOn U

/-- **Local uniqueness**: two developments have a common one, and a common development with a point of its frontier in `U₁ ∩ U₂` at which
this frontier is spacelike has a strictly larger one. -/
def LocallyUnique (sol : Opens M → (M → β) → Prop) (cau : (M → β) → Causality M) (S : Set M) : Prop :=
  ∀ U₁ u₁ U₂ u₂, IsHyperbolicDevelopment sol cau S U₁ u₁ → IsHyperbolicDevelopment sol cau S U₂ u₂ →
    (∃ V, (cau u₁).IsCommonDevelopment S U₁ U₂ (fun V : Opens M ↦ EqOn u₁ u₂ V) V) ∧
    ∀ V, (cau u₁).IsCommonDevelopment S U₁ U₂ (fun V : Opens M ↦ EqOn u₁ u₂ V) V →
      (cau u₁).SliceRestart U₁ S V ((U₁ ⊓ U₂ : Opens M) : Set M)
        (fun _ ↦ ∃ V', (cau u₁).IsCommonDevelopment S U₁ U₂ (fun V : Opens M ↦ EqOn u₁ u₂ V) V' ∧ V < V')

/-- **A largest development**: it contains and extends all the others. -/
def IsLargestDevelopment (sol : Opens M → (M → β) → Prop) (cau : (M → β) → Causality M) (S : Set M) (U : Opens M) (u : M → β) :
    Prop := IsHyperbolicDevelopment sol cau S U u ∧ ∀ U' u', IsHyperbolicDevelopment sol cau S U' u' → U' ≤ U ∧ EqOn u u' U'

/-- Two largest developments have the same domain and are equal on it. -/
theorem IsLargestDevelopment.unique {sol : Opens M → (M → β) → Prop} {cau : (M → β) → Causality M} {S : Set M} {U U' : Opens M}
    {u u' : M → β} (h : IsLargestDevelopment sol cau S U u) (h' : IsLargestDevelopment sol cau S U' u') : U = U' ∧ EqOn u u' U :=
  have e := le_antisymm (h'.2 _ _ h.1).1 (h.2 _ _ h'.1).1
  ⟨e, e ▸ (h.2 _ _ h'.1).2⟩

section

variable [T2Space M] [SecondCountableTopology M] {sol : Opens M → (M → β) → Prop} {cau : (M → β) → Causality M} {S : Set M}
  {U U₁ U₂ : Opens M} {u u₁ u₂ : M → β}

/-- An open set which has `S` as a Cauchy surface, in a development, is a development. -/
theorem IsHyperbolicDevelopment.mono (hE : IsCausalEquation sol cau) (h : IsHyperbolicDevelopment sol cau S U u) {V : Opens M}
    (hVU : V ≤ U) (hSV : S ⊆ V) (hS : (cau u).IsCauchySurfaceOn V S) :
    IsHyperbolicDevelopment sol cau S V u ∧ (cau u).CausallyConvexIn (V : Set M) U := by
  have hC := hE.arcConnectedOn _ _ h.1.solves
  have hcv := Causality.causallyConvexIn_of_isCauchySurfaceOn_of_secondCountable h.2.1 hC hVU hSV hS h.1.cauchy
  exact ⟨⟨⟨hE.restricts hVU h.1.solves, hSV, hS⟩, .of_causallyConvexIn hC h.2 hcv⟩, hcv⟩

omit [T2Space M] [SecondCountableTopology M] in
/-- Another function equal to `u` on `U` is the same development. -/
theorem IsHyperbolicDevelopment.congr (hE : IsCausalEquation sol cau) (h : IsHyperbolicDevelopment sol cau S U u) {v : M → β}
    (huv : EqOn u v U) : IsHyperbolicDevelopment sol cau S U v := by
  have e := hE.follows huv
  exact ⟨⟨hE.isLocal huv h.1.solves, h.1.subset, Causality.isCauchySurfaceOn_of_agree (fun V hV x y ↦ e V hV x y) h.1.cauchy⟩,
    fun x y h1 h2 ↦ h.2.1 ((e U le_rfl x y).2 h1) ((e U le_rfl y x).2 h2), fun p q ↦ by
      convert h.2.2 p q using 1
      ext z
      simp only [Causality.mem_diamond, e U le_rfl]⟩

namespace LocallyUnique

variable (hL : LocallyUnique sol cau S) (hE : IsCausalEquation sol cau) (hS : IsConnected S)
include hL hE hS

/-- **Where two developments agree**: the component `A` of `U₁ ∩ U₂` that contains `S` is a common development, and it contains every
other one. -/
theorem exists_component (h₁ : IsHyperbolicDevelopment sol cau S U₁ u₁) (h₂ : IsHyperbolicDevelopment sol cau S U₂ u₂) {s : M}
    (hs : s ∈ S) : ∃ A : Opens M, (A : Set M) = connectedComponentIn ((U₁ ⊓ U₂ : Opens M) : Set M) s ∧ EqOn u₁ u₂ A ∧
      IsHyperbolicDevelopment sol cau S A u₁ ∧
      ∀ V, (cau u₁).IsCommonDevelopment S U₁ U₂ (fun V : Opens M ↦ EqOn u₁ u₂ V) V → V ≤ A := by
  obtain ⟨a, b⟩ := hL _ _ _ _ h₁ h₂
  obtain ⟨c, d⟩ := Causality.maxCommonDevelopment_eq_connectedComponentIn (agreementGlues_eqOn u₁ u₂)
    (fun V _ hV x y ↦ (hE.follows hV V le_rfl x y).1) h₁.2 (hE.arcConnectedOn _ _ h₁.1.solves) (hE.pushUpOn _ _ h₁.1.solves)
    (hE.chronalNeighboursOn _ _ h₁.1.solves) h₁.1.cauchy h₂.2 (hE.arcConnectedOn _ _ h₂.1.solves)
    (hE.pushUpOn _ _ h₂.1.solves) (hE.chronalNeighboursOn _ _ h₂.1.solves) h₂.1.cauchy hS.isPreconnected hs a b
  exact ⟨_, d, c.agree, (h₁.mono hE (c.le.trans inf_le_left) c.subset c.cauchy).1, fun V hV ↦ le_sSup hV⟩

/-- **If `U₁ ∩ U₂` is connected, the developments agree on it**, and it is a development. -/
theorem eqOn (h₁ : IsHyperbolicDevelopment sol cau S U₁ u₁) (h₂ : IsHyperbolicDevelopment sol cau S U₂ u₂)
    (hconn : IsPreconnected ((U₁ ⊓ U₂ : Opens M) : Set M)) :
    EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens M) ∧ IsHyperbolicDevelopment sol cau S (U₁ ⊓ U₂) u₁ := by
  obtain ⟨s, hs⟩ := hS.nonempty
  obtain ⟨A, hA, h, h', -⟩ := hL.exists_component hE hS h₁ h₂ hs
  rw [hconn.connectedComponentIn ⟨h₁.1.subset hs, h₂.1.subset hs⟩] at hA
  obtain rfl : A = U₁ ⊓ U₂ := Opens.ext hA
  exact ⟨h, h'⟩

/-- **The union of developments** whose domains meet two by two in connected sets is a development, which extends them. -/
theorem exists_iSup {𝒟 : Set (Opens M × (M → β))} (hne : 𝒟.Nonempty) (h𝒟 : ∀ d ∈ 𝒟, IsHyperbolicDevelopment sol cau S d.1 d.2)
    (hconn : ∀ d ∈ 𝒟, ∀ d' ∈ 𝒟, IsPreconnected ((d.1 ⊓ d'.1 : Opens M) : Set M)) :
    ∃ v, IsHyperbolicDevelopment sol cau S (⨆ d : 𝒟, d.1.1) v ∧ ∀ d ∈ 𝒟, EqOn v d.2 d.1 := by
  obtain ⟨v, hv⟩ := exists_eqOn_of_pairwise hne fun d hd d' hd' ↦ (hL.eqOn hE hS (h𝒟 d hd) (h𝒟 d' hd') (hconn d hd d' hd')).1
  have hdev : ∀ d ∈ 𝒟, IsHyperbolicDevelopment sol cau S d.1 v := fun d hd ↦ (h𝒟 d hd).congr hE (hv d hd).symm
  have hsol : sol (⨆ d : 𝒟, d.1.1) v := by
    rw [← sSup_image']
    exact hE.glue _ v (hne.image _) (by rintro _ ⟨d, hd, rfl⟩; exact (hdev d hd).1.solves)
  have hle : ∀ d : 𝒟, d.1.1 ≤ ⨆ d : 𝒟, d.1.1 := fun d ↦ le_iSup (fun d : 𝒟 ↦ d.1.1) d
  obtain ⟨-, b, c⟩ := Causality.globallyHyperbolicOn_iSup (C := cau v) (S := S) (fun d : 𝒟 ↦ d.1.1)
    (hE.arcConnectedOn _ _ hsol).absolutelyMinimalOn (fun d ↦ (hdev _ d.2).2) (fun d ↦ hE.arcConnectedOn _ _ (hdev _ d.2).1.solves)
    (fun d ↦ hE.pushUpOn _ _ (hdev _ d.2).1.solves) (fun d ↦ hE.chronalNeighboursOn _ _ (hdev _ d.2).1.solves)
    (fun d ↦ (hdev _ d.2).1.cauchy) fun d d' ↦ (hL.eqOn hE hS (hdev _ d.2) (hdev _ d'.2) (hconn _ d.2 _ d'.2)).2.1.cauchy
  obtain ⟨d, hd⟩ := hne
  exact ⟨v, ⟨⟨hsol, (h𝒟 d hd).1.subset.trans (hle ⟨d, hd⟩), b⟩, c⟩, hv⟩

/-- **The criterion**: there is a largest development if and only if there is one, and the domains of any two meet in a connected set. -/
theorem exists_isLargestDevelopment_iff : (∃ U u, IsLargestDevelopment sol cau S U u) ↔
    (∃ U u, IsHyperbolicDevelopment sol cau S U u) ∧ ∀ U₁ u₁ U₂ u₂, IsHyperbolicDevelopment sol cau S U₁ u₁ →
      IsHyperbolicDevelopment sol cau S U₂ u₂ → IsPreconnected ((U₁ ⊓ U₂ : Opens M) : Set M) := by
  constructor
  · rintro ⟨U, u, h, hmax⟩
    refine ⟨⟨U, u, h⟩, fun U₁ u₁ U₂ u₂ h₁ h₂ ↦ ?_⟩
    have key : ∀ {U' u'}, IsHyperbolicDevelopment sol cau S U' u' → (cau u).CausallyConvexIn (U' : Set M) U := fun h' ↦
      (h.mono hE (hmax _ _ h').1 h'.1.subset (h'.congr hE (hmax _ _ h').2.symm).1.cauchy).2
    have hcv : (cau u).CausallyConvexIn ((U₁ ⊓ U₂ : Opens M) : Set M) U :=
      ⟨fun x hx ↦ (key h₁).1 hx.1, fun p hp q hq z hz ↦ ⟨(key h₁).2 p hp.1 q hq.1 hz, (key h₂).2 p hp.2 q hq.2 hz⟩⟩
    have hSV : S ⊆ (U₁ ⊓ U₂ : Opens M) := fun x hx ↦ ⟨h₁.1.subset hx, h₂.1.subset hx⟩
    exact Causality.isPreconnected_of_isCauchySurfaceOn_of_t1_secondCountable hS.isPreconnected hSV
      (Causality.IsCauchySurfaceOn.of_causallyConvexIn h.1.cauchy hcv hSV)
  · rintro ⟨⟨U, u, h⟩, hconn⟩
    let 𝒟 : Set (Opens M × (M → β)) := {d | IsHyperbolicDevelopment sol cau S d.1 d.2}
    obtain ⟨v, hv, hv'⟩ := hL.exists_iSup hE hS (𝒟 := 𝒟) ⟨(U, u), h⟩ (fun _ h ↦ h)
      fun d hd d' hd' ↦ hconn _ _ _ _ hd hd'
    exact ⟨_, v, hv, fun U' u' h' ↦ ⟨le_iSup (fun d : 𝒟 ↦ d.1.1) ⟨(U', u'), h'⟩, hv' (U', u') h'⟩⟩

/-- **All developments are faster than a fixed causality `T`**, each inextensible curve of which meets `S` at most once: there is a
largest one. -/
theorem exists_isLargestDevelopment_of_faster {T : Causality M} (hT : T.IsCausal) (hTC : T.CausallyArcConnected)
    (hTE : T.NoCausalEndpoint) (hTL : ∀ p, NestedClosed.LocalLimitsAt T ⊤ p)
    (honce : ∀ (I : Set ℝ) (γ : ℝ → M), T.Inextensible ⊤ I γ → (γ '' I ∩ S).Subsingleton)
    (hfast : ∀ U u, IsHyperbolicDevelopment sol cau S U u → Causality.CurveNestedOn T (cau u) U)
    (hex : ∃ U u, IsHyperbolicDevelopment sol cau S U u) : ∃ U u, IsLargestDevelopment sol cau S U u := by
  have hn : ∀ U u, IsHyperbolicDevelopment sol cau S U u → Causality.InextensibleNestedOn T (cau u) U := fun U u h ↦
    Causality.inextensibleNestedOn_of_causallyArcConnected (hfast U u h) hTC hT hTE fun p _ N _ hpN ↦ hTL p N le_top hpN
  exact (hL.exists_isLargestDevelopment_iff hE hS).2 ⟨hex, fun U₁ u₁ U₂ u₂ h₁ h₂ ↦
    Causality.ers_lemma_4_70_secondCountable hS.isPreconnected h₁.1.subset h₂.1.subset h₁.1.cauchy h₂.1.cauchy hT
      (fun I γ h y hy z hz ↦ honce I γ h hy hz) (hn _ _ h₁) (hn _ _ h₂)⟩

/-- **All developments are slower than a fixed causality `C'`**, for which `S` is acausal. A development of which `S` is a Cauchy
surface for `C'` too agrees with every development, and if there is one, there is a largest one. -/
theorem exists_isLargest_of_slower {C' : Causality M} (hC' : C'.IsCausal) (hac : C'.IsAcausal S)
    (hslow : ∀ U u, IsHyperbolicDevelopment sol cau S U u → Causality.CurveNestedOn (cau u) C' U) :
    (∀ U₁ u₁ U₂ u₂, IsHyperbolicDevelopment sol cau S U₁ u₁ → C'.IsCauchySurfaceOn U₁ S → IsHyperbolicDevelopment sol cau S U₂ u₂ →
      IsPreconnected ((U₁ ⊓ U₂ : Opens M) : Set M) ∧ EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens M)) ∧
    ((∃ U u, IsHyperbolicDevelopment sol cau S U u ∧ C'.IsCauchySurfaceOn U S) →
      ∃ U u, (IsHyperbolicDevelopment sol cau S U u ∧ C'.IsCauchySurfaceOn U S) ∧
        ∀ U' u', IsHyperbolicDevelopment sol cau S U' u' → C'.IsCauchySurfaceOn U' S → U' ≤ U ∧ EqOn u u' U') := by
  have key : ∀ U₁ u₁ U₂ u₂, IsHyperbolicDevelopment sol cau S U₁ u₁ → C'.IsCauchySurfaceOn U₁ S →
      IsHyperbolicDevelopment sol cau S U₂ u₂ → IsPreconnected ((U₁ ⊓ U₂ : Opens M) : Set M) := fun U₁ u₁ U₂ u₂ h₁ h h₂ ↦
    Causality.ers_lemma_4_72_secondCountable hS.isPreconnected h₁.1.subset h₂.1.subset hC' hac h h₂.1.cauchy (hslow _ _ h₂)
  refine ⟨fun U₁ u₁ U₂ u₂ h₁ h h₂ ↦ ⟨key _ _ _ _ h₁ h h₂, (hL.eqOn hE hS h₁ h₂ (key _ _ _ _ h₁ h h₂)).1⟩, ?_⟩
  rintro ⟨U, u, h, h'⟩
  let 𝒟 : Set (Opens M × (M → β)) := {d | IsHyperbolicDevelopment sol cau S d.1 d.2 ∧ C'.IsCauchySurfaceOn d.1 S}
  obtain ⟨v, hv, hv'⟩ := hL.exists_iSup hE hS (𝒟 := 𝒟) ⟨(U, u), h, h'⟩ (fun _ h ↦ h.1) fun d hd d' hd' ↦ key _ _ _ _ hd.1 hd.2 hd'.1
  refine ⟨_, v, ⟨hv, Causality.isCauchySurfaceOn_iSup_of_isAcausalOn
    (fun x y a b ↦ hC' (C'.le_mono le_top a) (C'.le_mono le_top b)) (hac.isAcausalOn _) fun d : 𝒟 ↦ d.2.2⟩, fun U' u' a b ↦ ?_⟩
  exact ⟨le_iSup (fun d : 𝒟 ↦ d.1.1) ⟨(U', u'), a, b⟩, hv' (U', u') ⟨a, b⟩⟩

end LocallyUnique

end

end Causal
