import Causal.CompactSlabs
import Causal.CorrespondingSpacelike
import Causal.ErsUniqueness
import Causal.CExtConnexeCauchy.SubArc
import Causal.CExtConnexeSecondCountable
import Causal.CauchySeparation
import Causal.CauchyDual
import Causal.Ladder.Rules

/-!
# The slice A4 is causal: enlarging a globally hyperbolic open set across a spacelike boundary point

Programme target `T-abs-cauchy-slice-causal` (`programme/roadmap.toml`; layer 1: ETT-layer imports
only, no model; no metric, curve length or geodesic in a statement). There is no statement of
`ETT.tex` behind it, so **no label is marked**. It replaces, for the causality only, the end of the
proof of Theorem 3.6 of Sbierski, arXiv 1309.7591
(`papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex:684–701`), and Step 5 of ERS 1802.03020,
Theorem 4.64 (SCOPE, first item); and it gives the fields A4 `slice_future`, `slice_past` of
`Causal.CBG.GermGeometry` over a `Causal.CBG.KGeometry` with `sing₀ = ∅`.

> Also note that `U ∪ N` is globally hyperbolic with Cauchy hypersurface `ι(M̄)`
> (Sbierski, `Maximal_GHD2.tex:699`)

## What is proved (no `sorry`)

`C` a causality on a Hausdorff, second countable `M`, globally hyperbolic, causally arc-connected,
with push-up and chronal neighbours; `S ⊆ U` a Cauchy surface of `M` and of the open `U`; the slabs
`J⁺(S) ∩ J⁻(x)` compact; `p ∈ ∂U ∩ J⁺(S)` with `J⁻(p) ∩ ∂U ∩ J⁺(S) ⊆ {p}`.

1. **The slice** (`Causality.exists_cauchy_slice_future`): for every neighbourhood `O` of `p` there
   is an open `U' ∋ p`, `U ⊊ U' ⊆ U ∪ O`, causally convex in `M`, globally hyperbolic, with
   Cauchy surface `S`. Past form by `C.dual` (`exists_cauchy_slice_past`). Without the hypothesis
   on the slabs: `exists_cauchy_slice_future_of_isCauchySurface`, `…_past_of_isCauchySurface`.
2. The same from `Z⁺(M) = M`, `Z⁻(M) = M` only (`…_of_stronglyTarentin`): this is what the A2 fields
   of a `Geometry` with `sing₀ = ∅` give, and it yields A4 there
   (`Causal.CBG.KGeometry.slice_future_of_sing_zero_eq_empty`, `Causal.CBG.GermGeometry`).
3. The enlargement explicitly (`exists_sliceSup_future`): `U' = U ∪ (I⁻(q) ∩ I⁺(S))`, `q ≫ p` from
   Lemma 3.11 (`Causality.exists_lt_Jminus_compl_subset`).
4. Two lemmas of independent use: `IsCauchySurfaceOn.of_causallyConvexIn` (T1, second countable: a
   Cauchy surface of `B` contained in an open `V` causally convex in `B` is one of `V`) and
   `IsCauchySurface.mem_Iplus_of_mem_Jplus_diff` (`J⁺(S) ∖ S ⊆ I⁺(S)` where `I⁻(y) ≠ ∅`; T2, second
   countable, causal, causally arc-connected, push-up; no compactness, no endpoint hypothesis). Its
   curve argument is that of `IsCauchySurface.exists_isOpen_of_Iminus_nonempty`
   (`Causal.CauchySeparation`), which concludes that `J⁺(S) ∖ S` is open near `y`, asking `¬ x ≪ x`
   on `S` in place of push-up.

## Hypothesis checklist

| the target | here |
|---|---|
| Hausdorff, second countable | ✓ carried |
| `C` globally hyperbolic, causally arc-connected, push-up | ✓ carried |
| chronal neighbours | ✓ in `exists_cauchy_slice_*`; ⚠ weakened to `Z^±(M) = M` in `…_of_stronglyTarentin` |
| tarentin | ⚠ weakened: not assumed, a consequence of `Z^±(M) = M` (`causal_ladder`) |
| `U` globally hyperbolic | ⚠ weakened: not assumed, a consequence of the Cauchy inclusion |
| `S ⊆ U` a Cauchy surface of `M` and of `U` | ✓ carried (DEC-14) |
| (not in the title) compact slabs | ⚠ strengthened, as the target's evidence allows: `CompactSlabs ⊤ S`, of which only the half `J⁻(x) ∩ J⁺(S)` is used (the other half in the past form). Used once, in Lemma 3.11. Discharged by `compactSlabs_of_isCauchySurface` (`Causal.CompactSlabs`) in the `…_of_isCauchySurface` forms, the title's |
| `J⁻(p) ∩ ∂U ∩ J⁺(S) = {p}` | ⚠ weakened: `⊆ {p}` |
| `O` an open neighbourhood of `p` | ⚠ weakened: any neighbourhood |

## SCOPE (disclosed)

* **The enlargement is not the papers'.** Sbierski's is `U ∪ N` and ERS's `V₀ ∪ O`, with `N`, `O`
  neighbourhoods of a slice given by local uniqueness. Here `O` is given and `U' ⊆ U ∪ O` is chosen;
  that `U ∪ O` itself is globally hyperbolic is not claimed. No slice is used, and `p ∈ U'`.
* **The Cauchy step is not the target's sketch.** The sketch keeps the past half of an inextensible
  curve of `U'` in the compact `J⁻(x) ∩ J⁺(S)`. Here the causal convexity of `U'` gives it, `S ⊆ U'`
  being a Cauchy surface of `M`, by extending the curve in `M`: no compactness.
* **Related.** `Causality.isCauchySurfaceOn_inf_of_secondCountable` (`Causal.CExtConnexeCauchy.Basic`)
  treats `V = A ⊓ B`, `S` being Cauchy in `M`, `A` and `B`, without causal arc-connectedness.
* Stated at `M`; a form inside an open `W` of `M` is not given, `exists_lt_Jminus_compl_subset`
  being stated at `M`.
* At a BTZ point `Z⁻` fails. `Causal.CauchySliceOrder` has the enlargement there, by another open set, with tarentin in
  place of `Z^±(M) = M` and no push-up.
* Instances (every hypothesis satisfied, `p ∈ ∂U`): `Causal.Model.CauchySliceCausal`,
  the timelike line and Minkowski space `ℝ^{1,n}` with `U = M ∖ J⁺(0)`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u

namespace Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M}

/-! ### A causally convex open set inherits the Cauchy surfaces it contains -/

/-- **A Cauchy surface of `B` contained in an open `V` causally convex in `B` is a Cauchy surface of
`V`** (T1, second countable; no compactness, no separation `J^±(S)`, no causal arc-connectedness,
no antisymmetry). An inextensible curve `c` of `V`, trimmed of its constant tails, is a sub-arc of
an inextensible curve `γ` of `B`, which meets `S` once. If the meeting point `γ u` is not on `c`,
the arc of `γ` between `γ u` and `c` has its values between a point of `S ⊆ V` and points of `c`,
hence in `V`, and strictly extends `c` in `V`. -/
theorem IsCauchySurfaceOn.of_causallyConvexIn [T1Space M] [SecondCountableTopology M]
    {V B : Opens M} {S : Set M} (hS : C.IsCauchySurfaceOn B S)
    (hV : C.CausallyConvexIn (V : Set M) B) (hSV : S ⊆ V) : C.IsCauchySurfaceOn V S := by
  intro I c hc
  have hVB : V ≤ B := hV.1
  obtain ⟨I₀, hI₀I, ρ, hne, ho, htf, hρm, hρmono, hρid, hρc, -⟩ :=
    exists_tailFree_retraction hc.1.nonempty hc.1.ordConnected
      (fun a ha b hb => CurveOn.continuousOn C.isRelFamily_le (hc.1.curve a ha b hb))
  have hc₀ : C.Inextensible V I₀ c := hc.of_retraction hI₀I hne ho hρm hρmono hρid hρc
  obtain ⟨J, γ, ψ, hγ, -, hψ, -, hmaps, hoc, heq⟩ :=
    exists_subArc_of_tailFree (hc₀.1.mono_opens hVB) htf
  obtain ⟨_, ⟨⟨u, hu, rfl⟩, huS⟩, huniq⟩ := hS J γ hγ
  -- the points of `c` on `S` are points of `γ` on `S`
  have hle : ∀ y ∈ c '' I ∩ S, y = γ u := by
    rintro _ ⟨⟨t, ht, rfl⟩, htS⟩
    refine huniq _ ⟨⟨ψ (ρ t), hmaps (hρm ht), ?_⟩, htS⟩
    rw [heq _ (hρm ht), hρc t ht]
  suffices hmeet : ∃ t ∈ I₀, γ u = c t by
    obtain ⟨t, ht, he⟩ := hmeet
    exact ⟨γ u, ⟨⟨t, hI₀I ht, he.symm⟩, huS⟩, hle⟩
  by_contra hno
  push Not at hno
  refine hc₀.2 ⟨{v | ∃ t ∈ I₀, v ∈ uIcc u (ψ t)}, γ, ⟨?_, ?_, ?_⟩,
    ⟨ψ, hψ, fun t ht => ⟨t, ht, right_mem_uIcc⟩, hoc, heq⟩, ⟨u, ?_, hno⟩⟩
  · obtain ⟨t, ht⟩ := hne
    exact ⟨u, t, ht, left_mem_uIcc⟩
  · refine ordConnected_of_uIcc_subset_left (x := u) ?_
    rintro v ⟨t, ht, hv⟩ w hw
    exact ⟨t, ht, uIcc_subset_uIcc left_mem_uIcc hv hw⟩
  · have hK : ∀ v, (∃ t ∈ I₀, v ∈ uIcc u (ψ t)) → v ∈ J ∧ γ v ∈ V := by
      rintro v ⟨t, ht, hv⟩
      have hvJ : v ∈ J := hγ.1.ordConnected.uIcc_subset hu (hmaps ht) hv
      refine ⟨hvJ, ?_⟩
      have hctV : γ (ψ t) ∈ (V : Set M) := by rw [heq t ht]; exact hc₀.1.mem ht
      rcases mem_uIcc.1 hv with h | h
      · exact hV.2 _ (hSV huS) _ hctV (mem_diamond.2
          ⟨hγ.1.le_of_le hu hvJ h.1, hγ.1.le_of_le hvJ (hmaps ht) h.2⟩)
      · exact hV.2 _ hctV _ (hSV huS) (mem_diamond.2
          ⟨hγ.1.le_of_le (hmaps ht) hvJ h.1, hγ.1.le_of_le hvJ hu h.2⟩)
    have hKo : OrdConnected {v | ∃ t ∈ I₀, v ∈ uIcc u (ψ t)} := by
      refine ordConnected_of_uIcc_subset_left (x := u) ?_
      rintro v ⟨t, ht, hv⟩ w hw
      exact ⟨t, ht, uIcc_subset_uIcc left_mem_uIcc hv hw⟩
    intro a ha b hb
    exact CurveOn.restrict (hγ.1.curve a (hK a ha).1 b (hK b hb).1) le_rfl le_rfl hVB
      fun v hv => (hK v (hKo.out ha hb hv)).2
  · obtain ⟨t, ht⟩ := hne
    exact ⟨t, ht, left_mem_uIcc⟩

/-! ### The enlarged open set `U ∪ (I⁻(q) ∩ I⁺(S))` -/

variable (C) in
/-- **The enlargement of `U` below `q`, above `S`**: `U ∪ (I⁻(q) ∩ I⁺(S))`. -/
def sliceSup (U : Opens M) (S : Set M) (q : M) : Opens M :=
  U ⊔ ⟨C.Iminus ⊤ {q} ∩ C.Iplus ⊤ S, isOpen_Iminus.inter isOpen_Iplus⟩

theorem mem_sliceSup {U : Opens M} {S : Set M} {q x : M} :
    x ∈ C.sliceSup U S q ↔ x ∈ U ∨ C.lt ⊤ x q ∧ x ∈ C.Iplus ⊤ S := by
  rw [sliceSup, Opens.mem_sup]
  refine or_congr Iff.rfl ?_
  show x ∈ C.Iminus ⊤ {q} ∩ C.Iplus ⊤ S ↔ _
  rw [mem_inter_iff, Precausality.mem_Iminus_singleton]

/-- **`J⁺(S) ∖ S ⊆ I⁺(S)`** for a Cauchy surface `S`, at a point `y` with `I⁻(y) ≠ ∅`: a chronal
curve from some `z ≪ y` to `y` lies on an inextensible causal curve `γ`, which meets `S` at `s`.
`s` is not at or above `y` (`S` acausal, `y ∉ S`); if it is below `z`, then `s ≪ y` by push-up; if it
is between, it is on the chronal curve. No compactness, no endpoint hypothesis: hence
`J⁺(S)` is a neighbourhood of `y` (`Jplus_mem_nhds_of_mem_Iplus`). -/
theorem IsCauchySurface.mem_Iplus_of_mem_Jplus_diff [T2Space M] [SecondCountableTopology M]
    {S : Set M} (hS : C.IsCauchySurface S) (hcaus : C.IsCausal) (hC : C.CausallyArcConnected)
    (hP : C.PushUp) {y : M} (hI : (C.Iminus ⊤ {y}).Nonempty) (hy : y ∈ C.Jplus ⊤ S \ S) :
    y ∈ C.Iplus ⊤ S := by
  have hac : C.IsAcausal S := hS.isAcausal_of_t1_secondCountable hC
  obtain ⟨⟨σ, hσ, hσy⟩, hyS⟩ := hy
  -- a point of `S` is not above `y`
  have habove : ∀ s ∈ S, ¬ C.le ⊤ y s := fun s hs hys => by
    have e : σ = s := hac σ hσ s hs (C.le_trans hσy hys)
    subst e
    exact hyS (hcaus hσy hys ▸ hσ)
  obtain ⟨z, hz⟩ := hI
  have hzy : C.lt ⊤ z y := by simpa using hz
  obtain ⟨c, hc, hc0, hc1⟩ := (hC ⊤ le_rfl z y).2.1 hzy
  obtain ⟨I, γ, hγ, hsub⟩ := curvesExtend_of_t1_secondCountable C c 0 1 zero_le_one hc.causalCurveOn
  obtain ⟨τ₀, hτ₀, h0⟩ := hsub ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨τ₁, hτ₁, h1⟩ := hsub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  obtain ⟨_, ⟨⟨u, hu, rfl⟩, huS⟩, -⟩ := hS I γ hγ
  have huτ : u < τ₁ := by
    by_contra h
    refine habove _ huS ?_
    rw [← hc1, ← h1]
    exact hγ.1.le_of_le hτ₁ hu (not_lt.1 h)
  refine ⟨γ u, huS, ?_⟩
  rcases le_total u τ₀ with h | h
  · refine hP.lt_of_le_of_lt ?_ hzy
    rw [← hc0, ← h0]
    exact hγ.1.le_of_le hu hτ₀ h
  · obtain ⟨t, ht, hct⟩ := CausalCurveIn.mem_image_of_between hcaus hc.causalCurveOn hγ.1 hsub
      hτ₀ hτ₁ h0 h1 h huτ.le
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun e => hyS (by rw [← hc1, ← e, hct]; exact huS)
    have := hc.lt_of_lt ht.1 ht1 le_rfl
    rwa [hct, hc1] at this

theorem Jplus_mem_nhds_of_mem_Iplus {S : Set M} {y : M} (hy : y ∈ C.Iplus ⊤ S) :
    C.Jplus ⊤ S ∈ 𝓝 y :=
  mem_of_superset (isOpen_Iplus.mem_nhds hy) Iplus_subset_Jplus

/-- **The enlargement is causally convex**: for `a ≤ z ≤ b`, if `z ∈ J⁺(S)` then `z` is below
`b ∈ U` and above `S ⊆ U`, or `z ≤ b ≪ q`; if `z ∈ J⁻(S)` then `a ∈ U` and `z ∈ U`, or
`a ∈ I⁺(S)` and `z ∈ S` by acausality. -/
theorem causallyConvexIn_sliceSup (hP : C.PushUp) (hcaus : C.IsCausal) {U : Opens M} {S : Set M}
    (hU : C.CausallyConvexIn (U : Set M) ⊤) (hSU : S ⊆ U) (hac : C.IsAcausal S)
    (hcov : ∀ x, x ∈ C.Jplus ⊤ S ∪ C.Jminus ⊤ S)
    (hI : ∀ y ∈ C.Jplus ⊤ S \ S, y ∈ C.Iplus ⊤ S) (q : M) :
    C.CausallyConvexIn (C.sliceSup U S q : Set M) ⊤ := by
  refine ⟨fun _ _ => trivial, fun a ha b hb z hz => ?_⟩
  obtain ⟨haz, hzb⟩ := mem_diamond.1 hz
  rw [SetLike.mem_coe, mem_sliceSup] at ha hb ⊢
  by_cases hzS : z ∈ S
  · exact Or.inl (hSU hzS)
  rcases hcov z with h | ⟨σ', hσ', hzσ'⟩
  · obtain ⟨σ, hσ, hσz⟩ := id h
    rcases hb with hb | ⟨hbq, -⟩
    · exact Or.inl (hU.2 σ (hSU hσ) b hb (mem_diamond.2 ⟨hσz, hzb⟩))
    · exact Or.inr ⟨hP.lt_of_le_of_lt hzb hbq, hI z ⟨h, hzS⟩⟩
  · rcases ha with ha | ⟨-, σ, hσ, hσa⟩
    · exact Or.inl (hU.2 a ha σ' (hSU hσ') (mem_diamond.2 ⟨haz, hzσ'⟩))
    · have hσz : C.le ⊤ σ z := C.le_trans (C.le_of_lt hσa) haz
      have e : σ = σ' := hac σ hσ σ' hσ' (C.le_trans hσz hzσ')
      subst e
      exact absurd (hcaus hσz hzσ' ▸ hσ) hzS

/-- `J⁻(x) ⊆ closure K⁻(x)` at every point when `Z⁻(M) = M` (`prop:K_densite_sing`, regular
case). -/
theorem Jminus_subset_closure_Kminus_of_stronglyTarentin [FirstCountableTopology M]
    (hP : C.PushUp) (hZm : C.dual.StronglyTarentinFuture) (x : M) :
    C.Jminus ⊤ {x} ⊆ closure (C.Kminus ⊤ {x}) :=
  KPastDenseOn.Jminus_subset_closure_Kminus (S := (∅ : Set M)) (fun _ h => absurd h (notMem_empty _))
    hP (fun y _ => hZm y) (fun _ h => absurd h (notMem_empty _)) x

/-! ### The slice -/

section Slice

variable [T2Space M] [SecondCountableTopology M] {U : Opens M} {S : Set M} {p : M}

/-- **The slice through a future boundary point, with the enlargement explicit** (Sbierski
1309.7591, end of the proof of Thm 3.6; the field A4 `slice_future` of `Causal.CBG.GermGeometry`): the
open set is `U ∪ (I⁻(q) ∩ I⁺(S))` for some `q ≫ p` given by Lemma 3.11
(`exists_lt_Jminus_compl_subset`). It is causally convex in `M`, so it is globally hyperbolic and
keeps the Cauchy surface `S` (`IsCauchySurfaceOn.of_causallyConvexIn`). -/
theorem exists_sliceSup_future (hG : C.GloballyHyperbolic) (hC : C.CausallyArcConnected)
    (hP : C.PushUp) (hZp : C.StronglyTarentinFuture) (hZm : C.dual.StronglyTarentinFuture)
    (hSU : S ⊆ U) (hS : C.IsCauchySurface S) (hSU' : C.IsCauchySurfaceOn U S)
    (hK : ∀ x, IsCompact (C.Jplus ⊤ S ∩ C.Jminus ⊤ {x})) (hp : p ∈ frontier (U : Set M))
    (hpS : p ∈ C.Jplus ⊤ S)
    (h310 : C.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jplus ⊤ S ⊆ {p}) {O : Set M}
    (hO : O ∈ 𝓝 p) :
    ∃ q, C.lt ⊤ p q ∧ p ∈ C.sliceSup U S q ∧ (C.sliceSup U S q : Set M) ⊆ U ∪ O ∧
      C.CausallyConvexIn (C.sliceSup U S q : Set M) ⊤ ∧
      C.GloballyHyperbolicOn (C.sliceSup U S q) ∧ C.IsCauchySurfaceOn (C.sliceSup U S q) S := by
  have hT : C.Tarentin := by causal_ladder
  have hcaus : C.IsCausal := by causal_ladder
  have hac : C.IsAcausal S := hS.isAcausal_of_t1_secondCountable hC
  have hU : C.CausallyConvexIn (U : Set M) ⊤ :=
    causallyConvexIn_of_isCauchySurfaceOn_of_secondCountable hcaus hC le_top hSU hSU' hS
  have hI : ∀ y ∈ C.Jplus ⊤ S \ S, y ∈ C.Iplus ⊤ S := fun y hy =>
    hS.mem_Iplus_of_mem_Jplus_diff hcaus hC hP (Iminus_nonempty_of_mem_Zminus (hZm y)) hy
  obtain ⟨q, hpq, hq⟩ := exists_lt_Jminus_compl_subset hU hSU (hZp p)
    (hG.isClosed_Jplus_singleton hT) (hG.isClosed_Jminus_singleton hT)
    (Jminus_subset_closure_Kminus_of_stronglyTarentin hP hZm p)
    (fun y hy => Jplus_mem_nhds_of_mem_Iplus (hI y hy)) hK hp h310 hO
  have hpU : p ∉ U := by rw [U.isOpen.frontier_eq] at hp; exact hp.2
  have hconv := causallyConvexIn_sliceSup hP hcaus hU hSU hac hS.cover_of_t1_secondCountable hI q
  refine ⟨q, hpq, mem_sliceSup.2 (Or.inr ⟨hpq, hI p ⟨hpS, fun h => hpU (hSU h)⟩⟩), ?_, hconv,
    GloballyHyperbolicOn.of_causallyConvexIn hC hG hconv,
    IsCauchySurfaceOn.of_causallyConvexIn hS hconv fun x hx => mem_sliceSup.2 (Or.inl (hSU hx))⟩
  intro x hx
  by_cases hxU : x ∈ U
  · exact Or.inl hxU
  · obtain ⟨hxq, hxS⟩ := (mem_sliceSup.1 hx).resolve_left hxU
    exact Or.inr (hq ⟨⟨by simpa using C.le_of_lt hxq, hxU⟩, Iplus_subset_Jplus hxS⟩)

/-- **The slice through a future boundary point**, from `Z⁺(M) = M` and `Z⁻(M) = M`: the form that
gives A4 over a `Causal.CBG.KGeometry` with `sing₀ = ∅` (its fields `causallyArcConnected`,
`pushUp`, `stronglyTarentinFuture`, `stronglyTarentinPast`, `isCompact_Jplus_inter_Jminus` are the
hypotheses). Tarentin is a
consequence, and the global hyperbolicity of `U` is not needed. -/
theorem exists_cauchy_slice_future_of_stronglyTarentin (hG : C.GloballyHyperbolic)
    (hC : C.CausallyArcConnected) (hP : C.PushUp) (hZp : C.StronglyTarentinFuture)
    (hZm : C.dual.StronglyTarentinFuture) (hSU : S ⊆ U) (hS : C.IsCauchySurface S)
    (hSU' : C.IsCauchySurfaceOn U S) (hK : ∀ x, IsCompact (C.Jplus ⊤ S ∩ C.Jminus ⊤ {x}))
    (hp : p ∈ frontier (U : Set M)) (hpS : p ∈ C.Jplus ⊤ S)
    (h310 : C.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jplus ⊤ S ⊆ {p}) {O : Set M}
    (hO : O ∈ 𝓝 p) :
    ∃ U' : Opens M, p ∈ U' ∧ U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      C.CausallyConvexIn (U' : Set M) ⊤ ∧ C.GloballyHyperbolicOn U' ∧
      C.IsCauchySurfaceOn U' S := by
  obtain ⟨q, -, hpU', hsub, h⟩ :=
    exists_sliceSup_future hG hC hP hZp hZm hSU hS hSU' hK hp hpS h310 hO
  have hpU : p ∉ U := by rw [U.isOpen.frontier_eq] at hp; exact hp.2
  exact ⟨_, hpU', lt_of_le_of_ne le_sup_left fun e => hpU (e ▸ hpU'), hsub, h⟩

/-- **The past form** (kb/0002): the future form for `C.dual`. -/
theorem exists_cauchy_slice_past_of_stronglyTarentin (hG : C.GloballyHyperbolic)
    (hC : C.CausallyArcConnected) (hP : C.PushUp) (hZp : C.StronglyTarentinFuture)
    (hZm : C.dual.StronglyTarentinFuture) (hSU : S ⊆ U) (hS : C.IsCauchySurface S)
    (hSU' : C.IsCauchySurfaceOn U S) (hK : ∀ x, IsCompact (C.Jminus ⊤ S ∩ C.Jplus ⊤ {x}))
    (hp : p ∈ frontier (U : Set M)) (hpS : p ∈ C.Jminus ⊤ S)
    (h310 : C.Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jminus ⊤ S ⊆ {p}) {O : Set M}
    (hO : O ∈ 𝓝 p) :
    ∃ U' : Opens M, p ∈ U' ∧ U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      C.CausallyConvexIn (U' : Set M) ⊤ ∧ C.GloballyHyperbolicOn U' ∧
      C.IsCauchySurfaceOn U' S := by
  obtain ⟨U', h1, h2, h3, h4, h5, h6⟩ :=
    exists_cauchy_slice_future_of_stronglyTarentin (C := C.dual) (dual_globallyHyperbolic.2 hG)
      (dual_causallyArcConnectedOn.2 hC) (dual_pushUp.2 hP) hZm hZp hSU
      (dual_isCauchySurfaceOn.2 hS) (dual_isCauchySurfaceOn.2 hSU') hK hp hpS h310 hO
  exact ⟨U', h1, h2, h3, dual_causallyConvexIn.1 h4, dual_globallyHyperbolicOn.1 h5,
    dual_isCauchySurfaceOn.1 h6⟩

/-- **The target, in the ladder's words**: chronal neighbours and compact slabs
(`CompactSlabs ⊤ S`, only its half above `S` being used). -/
theorem exists_cauchy_slice_future (hG : C.GloballyHyperbolic) (hC : C.CausallyArcConnected)
    (hP : C.PushUp) (hN : C.ChronalNeighbours) (hSU : S ⊆ U) (hS : C.IsCauchySurface S)
    (hSU' : C.IsCauchySurfaceOn U S) (hK : C.CompactSlabs ⊤ S) (hp : p ∈ frontier (U : Set M))
    (hpS : p ∈ C.Jplus ⊤ S)
    (h310 : C.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jplus ⊤ S ⊆ {p}) {O : Set M}
    (hO : O ∈ 𝓝 p) :
    ∃ U' : Opens M, p ∈ U' ∧ U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      C.CausallyConvexIn (U' : Set M) ⊤ ∧ C.GloballyHyperbolicOn U' ∧
      C.IsCauchySurfaceOn U' S :=
  exists_cauchy_slice_future_of_stronglyTarentin hG hC hP (by causal_ladder) (by causal_ladder)
    hSU hS hSU' (fun x => by rw [inter_comm]; exact (hK x).1) hp hpS h310 hO

/-- **The target's past form.** -/
theorem exists_cauchy_slice_past (hG : C.GloballyHyperbolic) (hC : C.CausallyArcConnected)
    (hP : C.PushUp) (hN : C.ChronalNeighbours) (hSU : S ⊆ U) (hS : C.IsCauchySurface S)
    (hSU' : C.IsCauchySurfaceOn U S) (hK : C.CompactSlabs ⊤ S) (hp : p ∈ frontier (U : Set M))
    (hpS : p ∈ C.Jminus ⊤ S)
    (h310 : C.Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jminus ⊤ S ⊆ {p}) {O : Set M}
    (hO : O ∈ 𝓝 p) :
    ∃ U' : Opens M, p ∈ U' ∧ U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      C.CausallyConvexIn (U' : Set M) ⊤ ∧ C.GloballyHyperbolicOn U' ∧
      C.IsCauchySurfaceOn U' S :=
  exists_cauchy_slice_past_of_stronglyTarentin hG hC hP (by causal_ladder) (by causal_ladder)
    hSU hS hSU' (fun x => by rw [inter_comm]; exact (hK x).2) hp hpS h310 hO

/-- **The slice through a future boundary point, no compactness assumed**: the slabs are compact by
`compactSlabs_of_isCauchySurface`. -/
theorem exists_cauchy_slice_future_of_isCauchySurface (hG : C.GloballyHyperbolic)
    (hC : C.CausallyArcConnected) (hP : C.PushUp) (hN : C.ChronalNeighbours) (hSU : S ⊆ U)
    (hS : C.IsCauchySurface S) (hSU' : C.IsCauchySurfaceOn U S) (hp : p ∈ frontier (U : Set M))
    (hpS : p ∈ C.Jplus ⊤ S)
    (h310 : C.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jplus ⊤ S ⊆ {p}) {O : Set M}
    (hO : O ∈ 𝓝 p) :
    ∃ U' : Opens M, p ∈ U' ∧ U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      C.CausallyConvexIn (U' : Set M) ⊤ ∧ C.GloballyHyperbolicOn U' ∧
      C.IsCauchySurfaceOn U' S :=
  exists_cauchy_slice_future hG hC hP hN hSU hS hSU'
    (compactSlabs_of_isCauchySurface hG hC hP hN hS) hp hpS h310 hO

/-- **The past form, no compactness assumed.** -/
theorem exists_cauchy_slice_past_of_isCauchySurface (hG : C.GloballyHyperbolic)
    (hC : C.CausallyArcConnected) (hP : C.PushUp) (hN : C.ChronalNeighbours) (hSU : S ⊆ U)
    (hS : C.IsCauchySurface S) (hSU' : C.IsCauchySurfaceOn U S) (hp : p ∈ frontier (U : Set M))
    (hpS : p ∈ C.Jminus ⊤ S)
    (h310 : C.Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jminus ⊤ S ⊆ {p}) {O : Set M}
    (hO : O ∈ 𝓝 p) :
    ∃ U' : Opens M, p ∈ U' ∧ U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      C.CausallyConvexIn (U' : Set M) ⊤ ∧ C.GloballyHyperbolicOn U' ∧
      C.IsCauchySurfaceOn U' S :=
  exists_cauchy_slice_past hG hC hP hN hSU hS hSU'
    (compactSlabs_of_isCauchySurface hG hC hP hN hS) hp hpS h310 hO

end Slice

end Causality

end Causal
