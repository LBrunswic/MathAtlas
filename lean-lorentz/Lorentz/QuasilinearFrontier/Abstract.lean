import Causal.SchwCausalLemmas
import Causal.PastInextensibleMeetsCauchy
import Causal.ErsUnions
import Causal.ErsSecondCountable
import Causal.CompactSlabs

/-!
# The frontier of a common development below a point of `L` stays in `L`: the causal argument

Programme target T-loc-quasilinear-frontier (`programme/roadmap.toml`), the part without a metric (lean-causal imports
only). Source: Eperon–Reall–Sbierski 1802.03020, proof of Theorem 4.64, Step 2 (`ghd_02_19.tex:879-880`). No label is
marked.

`C`, `D` are two causalities of `M` (in the use, those of `g(u₁, du₁)` and `g(u₂, du₂)`), `S` is a Cauchy surface of
`U₁` for `C`, of `U₂` for `D`, and of the open `V ⊆ U₁ ∩ U₂` for `C`.

* `Causality.mapsTo_of_mem_Jminus`: a causal curve of `U₁` from a point of `V` to a point of `J⁻(S, U₁)` stays in `V`.
* `Causality.mem_frontier_of_mem_Jminus`: a causal curve of `U₁` from `q` to `r`, both in `∂V ∩ J⁻(S, U₁)`, stays in `∂V`.
* `Causality.not_lt_of_mem_frontier`: `∂V ∩ J⁻(S, U₁)` is achronal in `U₁`.
* `Causality.FrontierTransfer`: the two properties of the pair `(C, D)` that a metric provides: `≤_V` of `C` is in that
  of `D`, and a causal curve of `C` in `U₁ ∩ U₂`, contained in `∂V` and achronal in `U₁`, is a causal curve of `D`.
* `Causality.frontierStaysIn_of_transfer`: then `C.FrontierStaysIn U₁ S V L`, for every union `L` of components of
  `U₁ ∩ U₂` with `S ∩ L ⊆ V`.

The statements are for `J⁻(S)`, where a curve leaves `U₂` in the future; those for `J⁺(S)` are the same for the dual
causalities (`_of_mem_Jplus`).

## Hypothesis checklist

| paper | here |
|---|---|
| `U₁` globally hyperbolic for `g(u₁)` | ✓ `C.GloballyHyperbolicOn U₁`, and arc-connected, push-up, chronal neighbours on `U₁` ⚠ named: true for a locally Lipschitz metric |
| `U₂` globally hyperbolic for `g(u₂)` | ✓ `D.GloballyHyperbolicOn U₂`, and arc-connected, chronal neighbours on `U₂` ⚠ named: true for a continuous metric |
| `S` a Cauchy hypersurface of `U₁`, `U₂`, `V` | in ETT's sense: met once by every inextensible causal curve |
| `V` globally hyperbolic | ⚠ weakened: not asked |
| `S ⊆ V` | ⚠ weakened: `S ∩ L ⊆ V` |
| `L = U₁ ∩ U₂`, connected | ⚠ weakened: `L` a union of components of `U₁ ∩ U₂` |

## SCOPE (disclosed)

* The passage from `g(u₁)` to `g(u₂)` is the hypothesis `FrontierTransfer`, proved for metrics in `Metric`
  (`Lorentz.TimeOrientation.frontierTransfer`). Nothing else here depends on a metric.
* The conclusion is only about frontier points in the past, or in the future, of `S` in `U₁`, as `FrontierStaysIn` is.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter

namespace Causal

universe u

variable {M : Type u} [TopologicalSpace M]

/-- **The first exit from an open set** of a curve that starts in it. -/
theorem exists_first_exit {c : ℝ → M} {a b : ℝ} (hc : ContinuousOn c (Icc a b)) {W : Opens M} (ha : c a ∈ W)
    (h : ∃ t ∈ Icc a b, c t ∉ W) : ∃ t ∈ Ioc a b, c t ∉ W ∧ ∀ s ∈ Ico a t, c s ∈ W := by
  have hcl : IsClosed (Icc a b ∩ c ⁻¹' (W : Set M)ᶜ) :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc W.isOpen.isClosed_compl
  obtain ⟨t₁, ht₁, h₁⟩ := h
  obtain ⟨t, ht, hmin⟩ := (isCompact_Icc.of_isClosed_subset hcl inter_subset_left).exists_isLeast ⟨t₁, ht₁, h₁⟩
  refine ⟨t, ⟨lt_of_le_of_ne ht.1.1 ?_, ht.1.2⟩, ht.2, fun s hs ↦ ?_⟩
  · rintro rfl; exact ht.2 ha
  · by_contra hn
    exact absurd (hmin ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, hn⟩) (not_le.2 hs.2)

namespace Causality

variable {C D : Causality M} {U₁ U₂ V : Opens M} {S L : Set M} {c : ℝ → M} {x y : M}

section One

variable [T2Space M] [SecondCountableTopology M]

/-- **A causal curve of `U₁` from `V` to the past of `S` stays in `V`**, when `S` is a Cauchy surface of `V` and of
`U₁`. `S ⊆ V` is not asked. -/
theorem mapsTo_of_mem_Jminus (hanti : ∀ ⦃x y : M⦄, C.le U₁ x y → C.le U₁ y x → x = y)
    (hC : C.CausallyArcConnectedOn U₁) (hS₁ : C.IsCauchySurfaceOn U₁ S) (hVU : V ≤ U₁) (hS : C.IsCauchySurfaceOn V S)
    (hc : C.CausalCurveOn U₁ c 0 1) (h0 : c 0 ∈ V) (h1 : c 1 ∈ C.Jminus U₁ S) : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ V := by
  by_contra hn
  push Not at hn
  have hac := hS₁.isAcausalOn_of_t1_secondCountable hC
  obtain ⟨s, hs, h1s⟩ := h1
  obtain ⟨t, ht, htV, hlt⟩ := exists_first_exit (CurveOn.continuousOn C.isRelFamily_le hc) h0 hn
  have hc' : C.CausalCurveOn U₁ c 0 t := CurveOn.restrict hc le_rfl ht.2 le_rfl fun r hr ↦
    hc.mem r ⟨hr.1, hr.2.trans ht.2⟩
  have hinex := futureInextensible_of_leaving hc' ht.1 hVU hlt htV
  have h01 : ∀ r ∈ Icc (0 : ℝ) 1, C.le U₁ (c r) s := fun r hr ↦
    C.le_trans (hc.le_of_le hr.1 hr.2 le_rfl) h1s
  have hJ : c 0 ∈ C.Jminus V S := by
    rcases splitBy_of_t1_secondCountable hS (c 0) h0 with ⟨s', hs', h⟩ | h
    · have h2 := C.le_mono hVU h
      have h3 := hac s' hs' s hs (C.le_trans h2 (h01 0 ⟨le_rfl, zero_le_one⟩))
      subst h3
      have := hanti h2 (h01 0 ⟨le_rfl, zero_le_one⟩)
      exact ⟨c 0, this ▸ hs, C.le_refl h0⟩
    · exact h
  obtain ⟨r, hr, hrS⟩ := hinex.exists_mem_of_mem_Jminus hS (.mono hC hVU)
    (fun _ _ h h' ↦ hanti (C.le_mono hVU h) (C.le_mono hVU h')) ⟨0, ⟨le_rfl, ht.1⟩, hJ⟩
  have h4 := hac _ hrS s hs (h01 r ⟨hr.1, hr.2.le.trans ht.2⟩)
  have h5 : c t = c r := (hanti (hc.le_of_le hr.1 hr.2.le ht.2) (h4 ▸ h01 t ⟨ht.1.le, ht.2⟩)).symm
  exact htV (h5 ▸ hlt r hr)

/-- The points between `V` and the past of `S` are in `V`, and `≤_{U₁}` there is `≤_V`. -/
theorem le_of_mem_Jminus (hanti : ∀ ⦃x y : M⦄, C.le U₁ x y → C.le U₁ y x → x = y)
    (hC : C.CausallyArcConnectedOn U₁) (hS₁ : C.IsCauchySurfaceOn U₁ S) (hVU : V ≤ U₁) (hS : C.IsCauchySurfaceOn V S)
    (hx : x ∈ V) (hxy : C.le U₁ x y) (hy : y ∈ C.Jminus U₁ S) : C.le V x y := by
  obtain ⟨c, hc, rfl, rfl⟩ := (hC U₁ le_rfl x y).1.1 hxy
  have h := mapsTo_of_mem_Jminus hanti hC hS₁ hVU hS hc hx hy
  have h' : C.CausalCurveOn V c 0 1 := CurveOn.restrict hc le_rfl le_rfl hVU h
  exact h'.le_of_le le_rfl zero_le_one le_rfl

variable (hG : C.GloballyHyperbolicOn U₁) (hC : C.CausallyArcConnectedOn U₁) (hP : C.PushUpOn U₁)
  (hN : C.ChronalNeighboursOn U₁) (hS₁ : C.IsCauchySurfaceOn U₁ S) (hVU : V ≤ U₁) (hS : C.IsCauchySurfaceOn V S)
include hG hC hS₁

omit [T2Space M] in
/-- A point of the past of `S`, not on `S`, is not in the future of `S`. -/
theorem notMem_Jplus_of_mem_Jminus [T1Space M] (hx : x ∈ C.Jminus U₁ S) (hxS : x ∉ S) : x ∉ C.Jplus U₁ S := by
  rintro ⟨s', hs', h'⟩
  obtain ⟨s, hs, h⟩ := hx
  have := hS₁.isAcausalOn_of_t1_secondCountable hC s' hs' s hs (C.le_trans h' h)
  subst this
  exact hxS (hG.1 h' h ▸ hs')

include hN in
/-- Near a point of the past of `S`, not on `S`, all the points of `U₁` are in the past of `S`. -/
theorem exists_nhds_subset_Jminus (hx : x ∈ C.Jminus U₁ S) (hxS : x ∉ S) :
    ∃ N : Opens M, x ∈ N ∧ N ≤ U₁ ∧ (N : Set M) ⊆ C.Jminus U₁ S := by
  have hxU : x ∈ U₁ := by obtain ⟨_, _, h⟩ := hx; exact C.le_mem_left h
  have hcl := (closure_Jplus_Jminus_inter_subset_of_isCauchySurfaceOn hG hC hN hS₁).1
  refine ⟨U₁ ⊓ ⟨(closure (C.Jplus U₁ S))ᶜ, isClosed_closure.isOpen_compl⟩, ⟨hxU, fun h ↦ ?_⟩, inf_le_left, ?_⟩
  · exact notMem_Jplus_of_mem_Jminus hG hC hS₁ hx hxS (hcl ⟨h, hxU⟩)
  · rintro z ⟨hzU, hz⟩
    rcases splitBy_of_t1_secondCountable hS₁ z hzU with h | h
    · exact absurd (subset_closure h) hz
    · exact h

include hVU hS

/-- **`∂V ∩ J⁻(S, U₁)` is achronal in `U₁`** (`ghd_02_19.tex:880`, second sentence; there for `J⁺(S, U₁)`). -/
theorem not_lt_of_mem_frontier (hx : x ∈ frontier (V : Set M)) (hy : y ∈ frontier (V : Set M))
    (hyJ : y ∈ C.Jminus U₁ S) : ¬ C.lt U₁ x y := fun h ↦ by
  obtain ⟨x', hx', hx'V⟩ := mem_closure_iff.1 hx.1 _ (C.isOpen_lt_left U₁ y) h
  have := C.le_mem_right (le_of_mem_Jminus hG.1 hC hS₁ hVU hS hx'V (C.le_of_lt hx') hyJ)
  exact (V.isOpen.frontier_eq ▸ hy).2 this

include hP hN

/-- **A causal curve of `U₁` from `q` to `r`, both in `∂V ∩ J⁻(S, U₁)`, stays in `∂V`** (`ghd_02_19.tex:880`). -/
theorem mem_frontier_of_mem_Jminus (hc : C.CausalCurveOn U₁ c 0 1) (h0 : c 0 ∈ frontier (V : Set M))
    (h1 : c 1 ∈ frontier (V : Set M)) (hJ : c 1 ∈ C.Jminus U₁ S) : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ frontier (V : Set M) := by
  intro t ht
  have hac := hS₁.isAcausalOn_of_t1_secondCountable hC
  rw [V.isOpen.frontier_eq] at h0 h1 ⊢
  have ht1 := hc.le_of_le ht.1 ht.2 le_rfl
  refine ⟨?_, fun htV ↦ h1.2 (C.le_mem_right (le_of_mem_Jminus hG.1 hC hS₁ hVU hS htV ht1 hJ))⟩
  by_contra htc
  obtain ⟨s, hs, h1s⟩ := hJ
  have htJ : c t ∈ C.Jminus U₁ S := ⟨s, hs, C.le_trans ht1 h1s⟩
  have htS : c t ∉ S := fun h ↦ by
    have h2 := hac _ h s hs (C.le_trans ht1 h1s)
    have h3 := hG.1 ht1 (h2 ▸ h1s)
    exact htc (h3 ▸ h1.1)
  obtain ⟨N, htN, hNU, hNJ⟩ := exists_nhds_subset_Jminus hG hC hN hS₁ htJ htS
  obtain ⟨z, hz, htz⟩ := (hN (N ⊓ ⟨(closure (V : Set M))ᶜ, isClosed_closure.isOpen_compl⟩)
    (inf_le_left.trans hNU) (c t) ⟨htN, htc⟩).2
  have h2 : C.lt U₁ (c 0) z := (hP U₁ le_rfl).2 (hc.le_of_le le_rfl ht.1 ht.2)
    (C.lt_mono (inf_le_left.trans hNU) htz)
  obtain ⟨x', hx', hx'V⟩ := mem_closure_iff.1 h0.1 _ (C.isOpen_lt_left U₁ z) h2
  exact hz.2 (subset_closure
    (C.le_mem_right (le_of_mem_Jminus hG.1 hC hS₁ hVU hS hx'V (C.le_of_lt hx') (hNJ hz.1))))

end One

/-! ### The two causalities -/

variable (C D) in
/-- **What two metrics that agree on `V` give of their causalities**: on `V` the relation of `C` is contained in that
of `D`; and a causal curve of `C` in `U₁ ∩ U₂`, over any interval, contained in `∂V` and with no two points in the
relation `≪_{U₁}`, is a causal curve of `D`. In a smooth spacetime the second is ERS's « by the smoothness of `u₂`, `γ` is also a past
directed null geodesic in the globally hyperbolic `U₂` » (`ghd_02_19.tex:880`). -/
structure FrontierTransfer (U₁ U₂ V : Opens M) : Prop where
  le : ∀ ⦃x y : M⦄, C.le V x y → D.le V x y
  curve : ∀ (I : Set ℝ) (c : ℝ → M), C.CausalCurveIn (U₁ ⊓ U₂) I c → MapsTo c I (frontier (V : Set M)) →
    (∀ s ∈ I, ∀ t ∈ I, ¬ C.lt U₁ (c s) (c t)) → D.CausalCurveIn (U₁ ⊓ U₂) I c

theorem FrontierTransfer.dual (h : C.FrontierTransfer D U₁ U₂ V) : C.dual.FrontierTransfer D.dual U₁ U₂ V := by
  refine ⟨fun _ _ hxy ↦ h.le hxy, fun I c hc hcV hac ↦ ?_⟩
  have h1 : C.CausalCurveIn (U₁ ⊓ U₂) (-I) (fun t ↦ c (-t)) := hc.reverse
  have h2 := h.curve (-I) _ h1 (fun t ht ↦ hcV ht) fun s hs t ht hlt ↦ hac _ ht _ hs hlt
  have h3 := h2.reverse
  simpa using h3

variable [T2Space M] [SecondCountableTopology M]

/-- One half of `frontierStaysIn_of_transfer`: the part in the past of `S`. -/
theorem mem_of_transfer (hT : C.FrontierTransfer D U₁ U₂ V) (hG₁ : C.GloballyHyperbolicOn U₁)
    (hC₁ : C.CausallyArcConnectedOn U₁) (hP₁ : C.PushUpOn U₁) (hN₁ : C.ChronalNeighboursOn U₁)
    (hS₁ : C.IsCauchySurfaceOn U₁ S) (hG₂ : D.GloballyHyperbolicOn U₂) (hC₂ : D.CausallyArcConnectedOn U₂)
    (hN₂ : D.ChronalNeighboursOn U₂) (hS₂ : D.IsCauchySurfaceOn U₂ S) (hVU : V ≤ U₁ ⊓ U₂)
    (hS : C.IsCauchySurfaceOn V S) (hSV : S ∩ L ⊆ V) (hLU : L ⊆ (U₁ ⊓ U₂ : Opens M))
    (hL : ∀ x ∈ L, connectedComponentIn ((U₁ ⊓ U₂ : Opens M) : Set M) x ⊆ L) {q r : M}
    (hq : q ∈ frontier (V : Set M) ∩ L) (hqr : C.le U₁ q r) (hr : r ∈ frontier (V : Set M))
    (hrJ : r ∈ C.Jminus U₁ S) : r ∈ L := by
  have hV₁ := hVU.trans inf_le_left
  have hV₂ := hVU.trans inf_le_right
  obtain ⟨c, hc, rfl, rfl⟩ := (hC₁ U₁ le_rfl q r).1.1 hqr
  have hcc := CurveOn.continuousOn C.isRelFamily_le hc
  have hfr := mem_frontier_of_mem_Jminus hG₁ hC₁ hP₁ hN₁ hS₁ hV₁ hS hc hq.1 hr hrJ
  have hJ : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ C.Jminus U₁ S := fun t ht ↦ by
    obtain ⟨s, hs, h⟩ := hrJ
    exact ⟨s, hs, C.le_trans (hc.le_of_le ht.1 ht.2 le_rfl) h⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- a piece of `c` from `q` that is in `U₂` is in the component of `q`, so in `L`
  have hcomp : ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc 0 t, c s ∈ U₂) → c t ∈ L := fun t ht h ↦
    hL _ hq.2 ((isPreconnected_Icc.image c (hcc.mono (Icc_subset_Icc_right ht.2))).subset_connectedComponentIn
      (mem_image_of_mem c ⟨le_rfl, ht.1⟩) (by
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨hc.mem s ⟨hs.1, hs.2.trans ht.2⟩, h s hs⟩) (mem_image_of_mem c ⟨ht.1, le_rfl⟩))
  by_contra hrL
  obtain ⟨t, ht, htU, hlt⟩ := exists_first_exit hcc (hLU hq.2).2 (W := U₂) (by
    by_contra hn
    push Not at hn
    exact hrL (hcomp 1 ⟨zero_le_one, le_rfl⟩ hn))
  have hsub : Ico 0 t ⊆ Icc (0 : ℝ) 1 := fun s hs ↦ ⟨hs.1, hs.2.le.trans ht.2⟩
  -- the piece over `[0, t[` is a causal curve for `D`
  have hcC : C.CausalCurveIn (U₁ ⊓ U₂) (Ico 0 t) c := by
    refine ⟨⟨0, le_rfl, ht.1⟩, ordConnected_Ico, fun a ha b hb ↦ ?_⟩
    rcases le_or_gt a b with hab | hab
    · exact CurveOn.restrict hc ha.1 (hsub hb).2 inf_le_left fun s hs ↦
        ⟨hc.mem s ⟨ha.1.trans hs.1, hs.2.trans (hsub hb).2⟩, hlt s ⟨ha.1.trans hs.1, hs.2.trans_lt hb.2⟩⟩
    · exact CurveOn.of_lt hab
  have hcD : D.CausalCurveIn U₂ (Ico 0 t) c :=
    (hT.curve _ c hcC (fun s hs ↦ hfr s (hsub hs)) fun s hs s' hs' ↦
      not_lt_of_mem_frontier hG₁ hC₁ hS₁ hV₁ hS (hfr s (hsub hs)) (hfr s' (hsub hs')) (hJ s' (hsub hs'))).mono_opens
      inf_le_right
  -- it has no end point in `U₂`
  have hlim : Tendsto c (𝓝[<] t) (𝓝 (c t)) := by
    rw [← nhdsWithin_Ico_eq_nhdsLT ht.1]
    exact ((hcc t ⟨ht.1.le, ht.2⟩).mono hsub).tendsto
  have hinex : D.FutureInextensible U₂ (Ico 0 t) c := futureInextensible_of_forall_not_tendsto hcD (isLUB_Ico ht.1)
    (fun h ↦ lt_irrefl t h.2) (forall_not_tendsto_of_tendsto_notMem hlim htU)
  -- `q` is in the past of `S` for `D` too, `J⁻(S, U₂)` being closed
  have hqS : c 0 ∉ S := fun h ↦ (V.isOpen.frontier_eq ▸ hq.1).2 (hSV ⟨h, hq.2⟩)
  obtain ⟨N, hqN, -, hNJ⟩ := exists_nhds_subset_Jminus hG₁ hC₁ hN₁ hS₁ (hJ 0 h0) hqS
  have hqJ : c 0 ∈ D.Jminus U₂ S := by
    refine (closure_Jplus_Jminus_inter_subset_of_isCauchySurfaceOn hG₂ hC₂ hN₂ hS₂).2 ⟨?_, (hLU hq.2).2⟩
    refine mem_closure_iff.2 fun O hO hqO ↦ ?_
    obtain ⟨x, hx, hxV⟩ := mem_closure_iff.1 hq.1.1 _ (hO.inter N.isOpen) ⟨hqO, hqN⟩
    obtain ⟨s, hs, hxs⟩ := hNJ hx.2
    exact ⟨x, hx.1, s, hs, D.le_mono hV₂ (hT.le (le_of_mem_Jminus hG₁.1 hC₁ hS₁ hV₁ hS hxV hxs
      ⟨s, hs, C.le_refl (C.le_mem_right hxs)⟩))⟩
  -- so it meets `S`, in `L`, hence in `V`: but it is in `∂V`
  obtain ⟨a, ha, haS⟩ := hinex.exists_mem_of_mem_Jminus hS₂ hC₂ hG₂.1 ⟨0, ⟨le_rfl, ht.1⟩, hqJ⟩
  have haL := hcomp a (hsub ha) fun s hs ↦ hlt s ⟨hs.1, hs.2.trans_lt ha.2⟩
  exact (V.isOpen.frontier_eq ▸ hfr a (hsub ha)).2 (hSV ⟨haS, haL⟩)

/-- **The frontier below a point of `L` stays in `L`** (ERS, Theorem 4.64, Step 2, `ghd_02_19.tex:879-880`), for `L`
a union of connected components of `U₁ ∩ U₂`: `U₁ ∩ U₂` itself, or one of its components. -/
theorem frontierStaysIn_of_transfer (hT : C.FrontierTransfer D U₁ U₂ V) (hG₁ : C.GloballyHyperbolicOn U₁)
    (hC₁ : C.CausallyArcConnectedOn U₁) (hP₁ : C.PushUpOn U₁) (hN₁ : C.ChronalNeighboursOn U₁)
    (hS₁ : C.IsCauchySurfaceOn U₁ S) (hG₂ : D.GloballyHyperbolicOn U₂) (hC₂ : D.CausallyArcConnectedOn U₂)
    (hN₂ : D.ChronalNeighboursOn U₂) (hS₂ : D.IsCauchySurfaceOn U₂ S) (hVU : V ≤ U₁ ⊓ U₂)
    (hS : C.IsCauchySurfaceOn V S) (hSV : S ∩ L ⊆ V) (hLU : L ⊆ (U₁ ⊓ U₂ : Opens M))
    (hL : ∀ x ∈ L, connectedComponentIn ((U₁ ⊓ U₂ : Opens M) : Set M) x ⊆ L) : C.FrontierStaysIn U₁ S V L := by
  have hdN : ∀ {A : Causality M} {W : Opens M}, A.ChronalNeighboursOn W → A.dual.ChronalNeighboursOn W :=
    fun h O hO v hv ↦ (h O hO v hv).symm
  refine fun q hq ↦ ⟨?_, ?_⟩
  · rintro - r ⟨⟨⟨q', rfl, hrq⟩, hrJ⟩, hr⟩
    exact mem_of_transfer (C := C.dual) (D := D.dual) hT.dual (dual_globallyHyperbolicOn.2 hG₁)
      (dual_causallyArcConnectedOn.2 hC₁) (dual_pushUpOn.2 hP₁) (hdN hN₁) (dual_isCauchySurfaceOn.2 hS₁)
      (dual_globallyHyperbolicOn.2 hG₂) (dual_causallyArcConnectedOn.2 hC₂) (hdN hN₂) (dual_isCauchySurfaceOn.2 hS₂)
      hVU (dual_isCauchySurfaceOn.2 hS) hSV hLU hL hq hrq hr hrJ
  · rintro - r ⟨⟨⟨q', rfl, hqr⟩, hrJ⟩, hr⟩
    exact mem_of_transfer hT hG₁ hC₁ hP₁ hN₁ hS₁ hG₂ hC₂ hN₂ hS₂ hVU hS hSV hLU hL hq hqr hr hrJ

omit [T2Space M] [SecondCountableTopology M] in
/-- `U₁ ∩ U₂` is a union of its components. -/
theorem connectedComponentIn_subset_inf (x : M) (_ : x ∈ ((U₁ ⊓ U₂ : Opens M) : Set M)) :
    connectedComponentIn ((U₁ ⊓ U₂ : Opens M) : Set M) x ⊆ ((U₁ ⊓ U₂ : Opens M) : Set M) :=
  connectedComponentIn_subset _ _

omit [T2Space M] [SecondCountableTopology M] in
/-- And so is a component. -/
theorem connectedComponentIn_subset_componentOpens [LocallyConnectedSpace M] {W : Opens M} (x₀ x : M)
    (hx : x ∈ (componentOpens W x₀ : Set M)) :
    connectedComponentIn (W : Set M) x ⊆ (componentOpens W x₀ : Set M) :=
  (connectedComponentIn_eq (show x ∈ connectedComponentIn (W : Set M) x₀ from hx)).symm.subset

end Causality

end Causal
