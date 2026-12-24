import Causal.CompactSlabsBase
import Causal.CauchySeparation

/-!
# Chains above a Cauchy surface

ETT programme, layer 1 (T-abs-geroch-closed-only). **No label is marked.** The tools of
`CausalScaffold.GerochClosedOnly`.

* `exists_tendsto_of_chain_mem_Jplus`, new: a strictly decreasing chain of points of `J⁺(S)`, `S` a
  Cauchy surface, converges. This is what replaces the openness of `J^∓` in the Geroch engine.
* `exists_inextensible_through_chain`, `exists_tendsto_of_forall_lt`: the two halves of the engine's
  `exists_inextensible_above_chain`.
* `exists_pastNoncompactAt_frontier_of_closedOn`, `exists_frontier_closure_Jplus`, `exists_antitone_chain`,
  `exists_causalCurveIn_univ_of_chain`, `tendsto_of_mapClusterPt_of_chain`,
  `isClosed_inter_setOf_le`: repeated, proofs unchanged, from the engine section of
  `CausalScaffold.GerochEquiv`, which may be read and not imported (OQ-202).

## SCOPE (disclosed)

* The repeated lemmas are in the namespace `Causal.GerochClosedOnly`, so that this module and
  `GerochEquiv` can be imported together. `PastUnboundedAt` there is the library's
  `PastNoncompactAt`, used here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace GerochClosedOnly

open Set TopologicalSpace Topology Filter Metric Causality

variable {M : Type*} [TopologicalSpace M] {C : Causality M}

/-- On a closed `N` on which `≤_M` is closed, `N ∩ J⁻(y)` is closed for `y ∈ N`. -/
theorem isClosed_inter_setOf_le {N : Set M} (hNc : IsClosed N)
    (hNR : closure {z : M × M | C.le ⊤ z.1 z.2} ∩ (N ×ˢ N) ⊆ {z : M × M | C.le ⊤ z.1 z.2})
    {y : M} (hy : y ∈ N) : IsClosed (N ∩ {z | C.le ⊤ z y}) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  have hzN : z ∈ N := hNc.closure_subset (closure_mono inter_subset_left hz)
  have hcl : (fun w : M => ((w, y) : M × M)) z ∈ closure {w : M × M | C.le ⊤ w.1 w.2} :=
    map_mem_closure (f := fun w : M => ((w, y) : M × M)) (continuous_id.prodMk continuous_const)
      hz fun w (hw : w ∈ N ∩ {z | C.le ⊤ z y}) => hw.2
  exact ⟨hzN, hNR ⟨hcl, hzN, hy⟩⟩

/-- **The step, relative to a closed future set `A`**: a past-noncompact `y` has a past-noncompact
`z ≤ y` in `A` on the frontier of any compact `N`, `y ∈ int N`, on which `≤_M` is closed. With
`A = J⁺(S)` this is `Causal.CompactSlabsBase`'s step with its global closedness replaced by
closedness on `N × N`. -/
theorem exists_pastNoncompactAt_frontier_of_closedOn [T2Space M] (hC : C.CausallyArcConnected) {A : Set M}
    (hAc : IsClosed A) (hAf : ∀ x ∈ A, ∀ z, C.le ⊤ x z → z ∈ A) {y : M}
    (hy : C.PastNoncompactAt A y) {N : Set M} (hN : IsCompact N) (hyN : y ∈ interior N)
    (hNR : closure {z : M × M | C.le ⊤ z.1 z.2} ∩ (N ×ˢ N) ⊆ {z : M × M | C.le ⊤ z.1 z.2}) :
    ∃ z ∈ frontier N, C.le ⊤ z y ∧ z ∈ A ∧ C.PastNoncompactAt A z := by
  by_contra hcon
  push Not at hcon
  have hNc : IsClosed N := hN.isClosed
  have hfrN : frontier N ⊆ N := frontier_subset_closure.trans hNc.closure_eq.subset
  have hyN' : y ∈ N := interior_subset hyN
  set Z := frontier N ∩ ((N ∩ {z | C.le ⊤ z y}) ∩ A) with hZdef
  have hZ : IsCompact Z := hN.of_isClosed_subset
    (isClosed_frontier.inter ((isClosed_inter_setOf_le hNc hNR hyN').inter hAc))
    (inter_subset_left.trans hfrN)
  have hgood : ∀ z ∈ Z, ∃ V ∈ 𝓝 z, ∃ K : Set M, IsCompact K ∧ C.Jminus ⊤ V ∩ A ⊆ K := by
    rintro z ⟨hzfr, ⟨-, hzy⟩, hzA⟩
    have := hcon z hzfr hzy hzA
    unfold PastNoncompactAt at this
    push Not at this
    exact this
  choose! V hV K hK hVK using hgood
  obtain ⟨t, htZ, hcov⟩ := hZ.elim_nhds_subcover (fun z => interior (V z))
    (fun z hz => interior_mem_nhds.2 (hV z hz))
  set W := ⋃ z ∈ t, interior (V z) with hWdef
  have hWo : IsOpen W := isOpen_biUnion fun _ _ => isOpen_interior
  set Kc := ⋃ z ∈ t, K z with hKcdef
  have hKc : IsCompact Kc := t.isCompact_biUnion fun z hz => hK z (htZ z hz)
  have hW : C.Jminus ⊤ W ∩ A ⊆ Kc := by
    rintro x ⟨⟨w, hw, hxw⟩, hxA⟩
    obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.1 hw
    exact mem_iUnion₂.2 ⟨z, hzt, hVK z (htZ z hzt) ⟨⟨w, interior_subset hwz, hxw⟩, hxA⟩⟩
  set F := frontier N ∩ A ∩ Wᶜ with hFdef
  have hF : IsCompact F := hN.of_isClosed_subset
    ((isClosed_frontier.inter hAc).inter hWo.isClosed_compl)
    (inter_subset_left.trans (inter_subset_left.trans hfrN))
  set Q := (F ×ˢ N) ∩ {z : M × M | C.le ⊤ z.1 z.2} with hQdef
  have hQc : IsClosed Q := by
    refine isClosed_of_closure_subset fun w hw => ?_
    have h1 : w ∈ F ×ˢ N :=
      (hF.isClosed.prod hNc).closure_subset (closure_mono inter_subset_left hw)
    exact ⟨h1, hNR ⟨closure_mono inter_subset_right hw, hfrN h1.1.1.1, h1.2⟩⟩
  have hQ : IsCompact Q := (hF.prod hN).of_isClosed_subset hQc inter_subset_left
  set P := Prod.snd '' Q with hPdef
  have hP : IsClosed P := (hQ.image continuous_snd).isClosed
  have hyP : y ∉ P := by
    rintro ⟨⟨z, ℓ⟩, ⟨⟨hzF, -⟩, hzℓ⟩, rfl⟩
    have hzZ : z ∈ Z := ⟨hzF.1.1, ⟨hfrN hzF.1.1, hzℓ⟩, hzF.1.2⟩
    exact hzF.2 (hcov hzZ)
  set L := interior N ∩ Pᶜ with hLdef
  have hL : L ∈ 𝓝 y := (isOpen_interior.inter hP.isOpen_compl).mem_nhds ⟨hyN, hyP⟩
  refine hy L hL ⟨(N ∩ A) ∪ Kc, (hN.inter_right hAc).union hKc, ?_⟩
  rintro x ⟨⟨ℓ, hℓL, hxℓ⟩, hxA⟩
  by_cases hxN : x ∈ N
  · exact Or.inl ⟨hxN, hxA⟩
  right
  obtain ⟨z, hzfr, hxz, hzℓ⟩ := exists_frontier_of_le hC hxN hℓL.1 hxℓ
  have hzA : z ∈ A := hAf x hxA z hxz
  by_cases hzW : z ∈ W
  · exact hW ⟨⟨z, hzW, hxz⟩, hxA⟩
  · exact absurd ⟨(z, ℓ), ⟨⟨⟨⟨hzfr, hzA⟩, hzW⟩, interior_subset hℓL.1⟩, hzℓ⟩, rfl⟩ hℓL.2

/-- **The step for closedness**: a point `y` of `closure J⁺(p) ∖ J⁺(p)` has a point `z ≤ y` of
`closure J⁺(p) ∖ J⁺(p)` on the frontier of any compact `N`, `y ∈ int N`, on which `≤_M` is
closed. (`p ∉ N`, else `p ≤ y` by closedness; then a curve from `p` to a point of `J⁺(p)` near `y`
exits through the frontier.) -/
theorem exists_frontier_closure_Jplus [T2Space M] (hC : C.CausallyArcConnected) {p y : M}
    (hy : y ∈ closure (C.Jplus ⊤ {p})) (hy' : y ∉ C.Jplus ⊤ {p}) {N : Set M} (hN : IsCompact N)
    (hyN : y ∈ interior N)
    (hNR : closure {z : M × M | C.le ⊤ z.1 z.2} ∩ (N ×ˢ N) ⊆ {z : M × M | C.le ⊤ z.1 z.2}) :
    ∃ z ∈ frontier N, C.le ⊤ z y ∧ z ∈ closure (C.Jplus ⊤ {p}) ∧ z ∉ C.Jplus ⊤ {p} := by
  have hNc : IsClosed N := hN.isClosed
  have hfrN : frontier N ⊆ N := frontier_subset_closure.trans hNc.closure_eq.subset
  have hyN' : y ∈ N := interior_subset hyN
  -- `p ∉ N`: otherwise `(p, y)` is a limit of related pairs of `N × N`
  have hpN : p ∉ N := by
    intro hpN
    have hcl : (fun w : M => ((p, w) : M × M)) y ∈ closure {z : M × M | C.le ⊤ z.1 z.2} :=
      map_mem_closure (f := fun w : M => ((p, w) : M × M)) (continuous_const.prodMk continuous_id)
        hy fun w (hw : w ∈ C.Jplus ⊤ {p}) => Precausality.mem_Jplus_singleton.1 hw
    exact hy' (Precausality.mem_Jplus_singleton.2 (hNR ⟨hcl, hpN, hyN'⟩))
  by_contra hcon
  push Not at hcon
  set F := frontier N ∩ closure (C.Jplus ⊤ {p}) with hFdef
  have hF : IsCompact F := hN.of_isClosed_subset (isClosed_frontier.inter isClosed_closure)
    (inter_subset_left.trans hfrN)
  set Q := (F ×ˢ N) ∩ {z : M × M | C.le ⊤ z.1 z.2} with hQdef
  have hQc : IsClosed Q := by
    refine isClosed_of_closure_subset fun w hw => ?_
    have h1 : w ∈ F ×ˢ N :=
      (hF.isClosed.prod hNc).closure_subset (closure_mono inter_subset_left hw)
    exact ⟨h1, hNR ⟨closure_mono inter_subset_right hw, hfrN h1.1.1, h1.2⟩⟩
  have hQ : IsCompact Q := (hF.prod hN).of_isClosed_subset hQc inter_subset_left
  set P := Prod.snd '' Q with hPdef
  have hP : IsClosed P := (hQ.image continuous_snd).isClosed
  have hyP : y ∉ P := by
    rintro ⟨⟨z, ℓ⟩, ⟨⟨hzF, -⟩, hzℓ⟩, rfl⟩
    have hzJ := hcon z hzF.1 hzℓ hzF.2
    exact hy' (Precausality.mem_Jplus_singleton.2
      (C.le_trans (Precausality.mem_Jplus_singleton.1 hzJ) hzℓ))
  set L := interior N ∩ Pᶜ with hLdef
  have hL : L ∈ 𝓝 y := (isOpen_interior.inter hP.isOpen_compl).mem_nhds ⟨hyN, hyP⟩
  obtain ⟨y', hy'L, hy'J⟩ := mem_closure_iff_nhds.1 hy L hL
  have hpy' : C.le ⊤ p y' := Precausality.mem_Jplus_singleton.1 hy'J
  obtain ⟨z, hzfr, hpz, hzy'⟩ := exists_frontier_of_le hC hpN hy'L.1 hpy'
  have hzF : z ∈ F := ⟨hzfr, subset_closure (Precausality.mem_Jplus_singleton.2 hpz)⟩
  exact hy'L.2 ⟨(z, y'), ⟨⟨hzF, interior_subset hy'L.1⟩, hzy'⟩, rfl⟩

/-- **A chain that does not converge**, general topology: if every point `y` of `P` has, for
every compact `N ∋ y` in whose interior it lies and on which `R` is closed, a point `z ∈ P ∩ ∂N`
with `(z, y) ∈ R`, then from any `x ∈ P` there is a sequence in `P`, each term `R`-below the
previous one and distinct from it, with no limit. The `N` are closed balls of a compatible metric
of radius half the largest admissible one, so a limit would force the steps to stay long. -/
theorem exists_antitone_chain [MetrizableSpace M] {R : Set (M × M)}
    (hloc : ∀ p : M, ∃ K ∈ 𝓝 p, IsCompact K ∧ closure R ∩ (K ×ˢ K) ⊆ R) {P : Set M}
    (hstep : ∀ y ∈ P, ∀ N : Set M, IsCompact N → y ∈ interior N → closure R ∩ (N ×ˢ N) ⊆ R →
      ∃ z ∈ frontier N, (z, y) ∈ R ∧ z ∈ P) {x : M} (hx : x ∈ P) :
    ∃ z : ℕ → M, z 0 = x ∧ (∀ k, z k ∈ P) ∧ (∀ k, (z (k + 1), z k) ∈ R) ∧
      (∀ k, z (k + 1) ≠ z k) ∧ ∀ y, ¬ Tendsto z atTop (𝓝 y) := by
  letI := metrizableSpaceMetric M
  set g : M → ℝ → Prop := fun a s => IsCompact (closedBall a s) ∧
    closure R ∩ (closedBall a s ×ˢ closedBall a s) ⊆ R with hg
  have hmono : ∀ {a b : M} {s t : ℝ}, g a s → closedBall b t ⊆ closedBall a s → g b t := by
    intro a b s t h hsub
    exact ⟨h.1.of_isClosed_subset isClosed_closedBall hsub,
      fun w hw => h.2 ⟨hw.1, hsub hw.2.1, hsub hw.2.2⟩⟩
  have hpos : ∀ a : M, ∃ s, 0 < s ∧ s ≤ 1 ∧ g a s := by
    intro a
    obtain ⟨K, hK, hKc, hKR⟩ := hloc a
    obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.1 hK
    refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _, ?_⟩
    have hsub : closedBall a (min (ε / 2) 1) ⊆ K :=
      (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))).trans hεK
    exact ⟨hKc.of_isClosed_subset isClosed_closedBall hsub,
      fun w hw => hKR ⟨hw.1, hsub hw.2.1, hsub hw.2.2⟩⟩
  set T : M → Set ℝ := fun a => {s | 0 < s ∧ s ≤ 1 ∧ g a s} with hT
  have hTbdd : ∀ a, BddAbove (T a) := fun a => ⟨1, fun s hs => hs.2.1⟩
  have hTne : ∀ a, (T a).Nonempty := fun a => let ⟨s, hs⟩ := hpos a; ⟨s, hs⟩
  set rad : M → ℝ := fun a => sSup (T a) / 2 with hrad
  have hrad_pos : ∀ a, 0 < rad a := by
    intro a
    obtain ⟨s, hs⟩ := hTne a
    have := le_csSup (hTbdd a) hs
    simp only [hrad]
    linarith [hs.1]
  have hrad_g : ∀ a, g a (rad a) := by
    intro a
    have hlt : rad a < sSup (T a) := by
      have := hrad_pos a
      simp only [hrad] at this ⊢
      linarith
    obtain ⟨s, hs, hlt'⟩ := exists_lt_of_lt_csSup (hTne a) hlt
    exact hmono hs.2.2 (closedBall_subset_closedBall hlt'.le)
  have hrad_ge : ∀ a s, s ∈ T a → s / 2 ≤ rad a := by
    intro a s hs
    have := le_csSup (hTbdd a) hs
    simp only [hrad]
    linarith
  have hnext : ∀ a : P, ∃ b : P, b.1 ∈ sphere a.1 (rad a.1) ∧ (b.1, a.1) ∈ R := by
    rintro ⟨a, ha⟩
    obtain ⟨b, hbfr, hbR, hbP⟩ := hstep a ha (closedBall a (rad a)) (hrad_g a).1
      (ball_subset_interior_closedBall (mem_ball_self (hrad_pos a))) (hrad_g a).2
    exact ⟨⟨b, hbP⟩, frontier_closedBall_subset_sphere hbfr, hbR⟩
  choose next hnext_sphere hnext_R using hnext
  let seq : ℕ → P := fun k => Nat.rec ⟨x, hx⟩ (fun _ a => next a) k
  have hseqS : ∀ k, seq (k + 1) = next (seq k) := fun k => rfl
  refine ⟨fun k => (seq k).1, rfl, fun k => (seq k).2, fun k => ?_, fun k => ?_, fun y hy => ?_⟩
  · simp only [hseqS]
    exact hnext_R _
  · intro heq
    have hd := hnext_sphere (seq k)
    rw [← hseqS, mem_sphere] at hd
    simp only at heq
    rw [heq, dist_self] at hd
    exact (hrad_pos _).ne hd
  · obtain ⟨s₀, hs₀, hs₀1, hgs₀⟩ := hpos y
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hy) (s₀ / 8) (by positivity)
    have hk : dist (seq K).1 y < s₀ / 8 := hK K le_rfl
    have hk1 : dist (seq (K + 1)).1 y < s₀ / 8 := hK (K + 1) (Nat.le_succ K)
    have hsub : closedBall (seq K).1 (s₀ / 2) ⊆ closedBall y s₀ :=
      closedBall_subset_closedBall' (by linarith)
    have hTK : s₀ / 2 ∈ T (seq K).1 := ⟨by positivity, by linarith, hmono hgs₀ hsub⟩
    have hge := hrad_ge _ _ hTK
    have hd := hnext_sphere (seq K)
    rw [mem_sphere, ← hseqS] at hd
    have htri := dist_triangle (seq (K + 1)).1 y (seq K).1
    rw [dist_comm y] at htri
    linarith

/-- **Concatenation of a chain**: a sequence `z (k+1) ≤ z k` lies on one causal curve over `ℝ`,
`c(-k) = z k`, constant `= z 0` on `[0, ∞)`. -/
theorem exists_causalCurveIn_univ_of_chain (hC : C.CausallyArcConnected) {z : ℕ → M}
    (hz : ∀ k, C.le ⊤ (z (k + 1)) (z k)) :
    ∃ c : ℝ → M, C.CausalCurveIn ⊤ univ c ∧ ∀ k : ℕ, c (-(k : ℝ)) = z k := by
  have hγ : ∀ k, ∃ γ : ℝ → M, C.CausalCurveOn ⊤ γ 0 1 ∧ γ 0 = z (k + 1) ∧ γ 1 = z k :=
    fun k => (hC ⊤ le_rfl _ _).1.1 (hz k)
  choose γ hγc hγ0 hγ1 using hγ
  set c : ℝ → M := fun t => if 0 ≤ t then z 0 else γ ⌊-t⌋₊ (t + ⌊-t⌋₊ + 1) with hcdef
  -- on `[-(k + 1), -k]`, `c` is `γ k` translated
  have hpiece : ∀ k : ℕ, ∀ t ∈ Icc (-((k : ℝ) + 1)) (-(k : ℝ)), c t = γ k (t + k + 1) := by
    intro k t ht
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rcases eq_or_lt_of_le ht.1 with h | h
    · have ht0 : ¬ 0 ≤ t := by rw [← h]; linarith
      have hfl : ⌊-t⌋₊ = k + 1 := by
        rw [← h, neg_neg]
        exact_mod_cast Nat.floor_natCast (k + 1)
      simp only [hcdef, ht0, if_false, hfl]
      rw [← h]
      push_cast
      have e1 : -((k : ℝ) + 1) + ((k : ℝ) + 1) + 1 = 1 := by ring
      have e2 : -((k : ℝ) + 1) + (k : ℝ) + 1 = 0 := by ring
      rw [e1, e2, hγ1, hγ0]
    · by_cases ht0 : 0 ≤ t
      · have hk : k = 0 := by
          have : (k : ℝ) ≤ 0 := by linarith [ht.2]
          exact_mod_cast le_antisymm this hk0
        subst hk
        have ht' : t = 0 := by simp at ht; linarith [ht.2]
        subst ht'
        simp only [hcdef, le_refl, if_true]
        norm_num [hγ1]
      · simp only [hcdef, ht0, if_false]
        have hfl : ⌊-t⌋₊ = k := by
          rw [Nat.floor_eq_iff (by linarith)]
          constructor <;> linarith [ht.2, h]
        rw [hfl]
  have hseg : ∀ k : ℕ, C.CausalCurveOn ⊤ c (-((k : ℝ) + 1)) (-(k : ℝ)) := by
    intro k
    have h1 : C.CausalCurveOn ⊤ (γ k) (1 * (-((k : ℝ) + 1)) + ((k : ℝ) + 1))
        (1 * (-(k : ℝ)) + ((k : ℝ) + 1)) := by
      have e1 : 1 * (-((k : ℝ) + 1)) + ((k : ℝ) + 1) = 0 := by ring
      have e2 : 1 * (-(k : ℝ)) + ((k : ℝ) + 1) = 1 := by ring
      rw [e1, e2]
      exact hγc k
    refine (CurveOn.comp_affine one_pos h1).congr fun t ht => ?_
    simp only
    rw [hpiece k t ht]
    congr 1
    ring
  have hlong : ∀ n : ℕ, C.CausalCurveOn ⊤ c (-(n : ℝ)) 0 := by
    intro n
    induction n with
    | zero =>
      refine (causalCurveOn_const (show z 0 ∈ (⊤ : Opens M) from trivial)).congr
        fun t ht => ?_
      have : t = 0 := by simpa using ht
      subst this
      simp [hcdef]
    | succ n ih =>
      have h := CurveOn.concat C.isRelFamily_le (hseg n) ih (by linarith)
        (by simp) rfl
      push_cast
      exact h.congr fun t _ => by simp
  have hposit : ∀ b : ℝ, 0 ≤ b → C.CausalCurveOn ⊤ c 0 b := by
    intro b hb
    exact (causalCurveOn_const (show z 0 ∈ (⊤ : Opens M) from trivial)).congr
      fun t ht => by simp [hcdef, ht.1]
  refine ⟨c, ⟨univ_nonempty, ordConnected_univ, fun a _ b _ => ?_⟩, fun k => ?_⟩
  · rcases lt_or_ge b a with hba | hab
    · exact CurveOn.of_lt hba
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    have hbig := CurveOn.concat C.isRelFamily_le (hlong n) (hposit (max b 0) (le_max_right _ _))
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (le_max_right _ _) rfl
    have hbig' : C.CausalCurveOn ⊤ c (-(n : ℝ)) (max b 0) := hbig.congr fun t _ => by simp
    exact hbig'.restrict (by linarith) (le_max_left _ _) le_rfl fun _ _ => trivial
  · rcases k with _ | j
    · simp [hcdef]
    · have := hpiece j (-((j : ℝ) + 1)) ⟨le_rfl, by linarith⟩
      push_cast
      rw [this]
      have e : -((j : ℝ) + 1) + (j : ℝ) + 1 = 0 := by ring
      rw [e, hγ0]

/-- **An inextensible curve through a strictly decreasing chain**, in a T1, second countable
spacetime: it passes through `z k` at a parameter `t k`, and `t` decreases strictly. -/
theorem exists_inextensible_through_chain [T1Space M] [SecondCountableTopology M]
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) {z : ℕ → M}
    (hz : ∀ k, C.le ⊤ (z (k + 1)) (z k)) (hne : ∀ k, z (k + 1) ≠ z k) :
    ∃ (J : Set ℝ) (G : ℝ → M) (t : ℕ → ℝ), C.Inextensible ⊤ J G ∧ StrictAnti t ∧
      ∀ k, t k ∈ J ∧ G (t k) = z k := by
  obtain ⟨c, hc, hcz⟩ := exists_causalCurveIn_univ_of_chain hC hz
  obtain ⟨J, G, hG, hsub⟩ := exists_inextensible_of_t1_secondCountable hc
  have ht : ∀ k, ∃ t ∈ J, G t = z k := fun k => by
    obtain ⟨t, ht, e⟩ := hsub ⟨-(k : ℝ), trivial, hcz k⟩
    exact ⟨t, ht, e⟩
  choose t htJ htz using ht
  refine ⟨J, G, t, hG, strictAnti_nat_of_succ_lt fun k => ?_, fun k => ⟨htJ k, htz k⟩⟩
  by_contra hle
  push Not at hle
  have h1 : C.le ⊤ (G (t k)) (G (t (k + 1))) := hG.1.le_of_le (htJ k) (htJ (k + 1)) hle
  rw [htz, htz] at h1
  exact hne k (hcaus (hz k) h1)

/-- **A curve through a chain, below the chain**: if the curve has a point at a parameter `s` below
every `t k`, the chain converges to a point of the curve above `G s`. -/
theorem exists_tendsto_of_forall_lt {J : Set ℝ} {G : ℝ → M} {t : ℕ → ℝ} {z : ℕ → M}
    (hG : C.CausalCurveIn ⊤ J G) (hA : StrictAnti t) (ht : ∀ k, t k ∈ J ∧ G (t k) = z k) {s : ℝ}
    (hs : s ∈ J) (hlt : ∀ k, s < t k) : ∃ y, C.le ⊤ (G s) y ∧ Tendsto z atTop (𝓝 y) := by
  have hbdd : BddBelow (range t) := ⟨s, by rintro _ ⟨k, rfl⟩; exact (hlt k).le⟩
  have htend : Tendsto t atTop (𝓝 (⨅ k, t k)) := tendsto_atTop_ciInf hA.antitone hbdd
  have hst : s ≤ ⨅ k, t k := le_ciInf fun k => (hlt k).le
  have ht₀ : (⨅ k, t k) ≤ t 0 := ciInf_le hbdd 0
  have hcont : ContinuousOn G (Icc s (t 0)) :=
    CurveOn.continuousOn C.isRelFamily_le (hG.curve s hs (t 0) (ht 0).1)
  have hmem : ∀ k, t k ∈ Icc s (t 0) := fun k => ⟨(hlt k).le, hA.antitone (Nat.zero_le k)⟩
  have hGt : Tendsto (fun k => G (t k)) atTop (𝓝 (G (⨅ k, t k))) :=
    (hcont _ ⟨hst, ht₀⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hmem⟩)
  exact ⟨_, hG.le_of_le hs (hG.ordConnected.out hs (ht 0).1 ⟨hst, ht₀⟩) hst,
    by simpa [(ht _).2] using hGt⟩

/-- **A chain above an acausal Cauchy surface converges**: a strictly decreasing chain of points of
`J⁺(S)` has a limit, and the limit is in `J⁺(S)`. The curve through the chain meets `S` at one point
`w`. If `w` were above a term `z k ≥ σ ∈ S`, then `σ = z k = w`, and `z (k + 1) = w` in the same way.
So `w` is below the whole chain, and the chain converges on the curve. No openness, no closedness,
no strong causality. -/
theorem exists_tendsto_of_chain_mem_Jplus [T1Space M] [SecondCountableTopology M]
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) {S : Set M} (hS : C.IsCauchySurface S)
    {z : ℕ → M} (hz : ∀ k, C.le ⊤ (z (k + 1)) (z k)) (hne : ∀ k, z (k + 1) ≠ z k)
    (hzS : ∀ k, z k ∈ C.Jplus ⊤ S) : ∃ y ∈ C.Jplus ⊤ S, Tendsto z atTop (𝓝 y) := by
  have hac : C.IsAcausal S := hS.isAcausal_of_t1_secondCountable hC
  obtain ⟨J, G, t, hG, hA, ht⟩ := exists_inextensible_through_chain hC hcaus hz hne
  obtain ⟨w, ⟨⟨s, hs, rfl⟩, hwS⟩, -⟩ := hS J G hG
  have key : ∀ j, C.le ⊤ (z j) (G s) → z j = G s := by
    intro j hj
    obtain ⟨σ, hσ, hσz⟩ := hzS j
    have h := hac σ hσ _ hwS (C.le_trans hσz hj)
    subst h
    exact hcaus hj hσz
  have hlt : ∀ k, s < t k := by
    intro k
    by_contra hle
    push Not at hle
    have hk : C.le ⊤ (z k) (G s) := by rw [← (ht k).2]; exact hG.1.le_of_le (ht k).1 hs hle
    exact hne k ((key _ (C.le_trans (hz k) hk)).trans (key _ hk).symm)
  obtain ⟨y, hy, hlim⟩ := exists_tendsto_of_forall_lt hG.1 hA ht hs hlt
  exact ⟨y, ⟨_, hwS, hy⟩, hlim⟩

/-- In a strongly causal spacetime a decreasing chain tends to each of its cluster points (the
sequence form of `tendsto_of_mapClusterPt`). -/
theorem tendsto_of_mapClusterPt_of_chain (hSC : C.StronglyCausal) {z : ℕ → M}
    (hz : ∀ k, C.le ⊤ (z (k + 1)) (z k)) {y : M} (hy : MapClusterPt y atTop z) :
    Tendsto z atTop (𝓝 y) := by
  have hmono : ∀ j k, j ≤ k → C.le ⊤ (z k) (z j) := by
    intro j k hjk
    induction hjk with
    | refl => exact C.le_refl trivial
    | step _ ih => exact C.le_trans (hz _) ih
  intro N hN
  obtain ⟨V, hV, hVN, hVc⟩ := hSC y N hN
  have hfreq := frequently_atTop.1 (mapClusterPt_iff_frequently.1 hy V hV)
  obtain ⟨k₁, -, hk₁⟩ := hfreq 0
  refine mem_map.2 (mem_atTop_sets.2 ⟨k₁, fun k hk => hVN ?_⟩)
  obtain ⟨k₂, hk₂, hk₂V⟩ := hfreq k
  exact hVc.2 _ hk₂V _ hk₁ (mem_diamond.2 ⟨hmono _ _ hk₂, hmono _ _ hk⟩)

end GerochClosedOnly

end Causal
