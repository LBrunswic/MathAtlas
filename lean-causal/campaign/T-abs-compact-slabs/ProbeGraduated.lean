import Causal.CauchyDual
import Causal.CurvesExtend
import Causal.ErsSecondCountable
import Causal.GluedPgcd
import Causal.Ladder.Rules
/-! Probe: the post-graduation form in one file. The original names, in the namespaces of
`Causal.Flat.CBGCompact` and `Causal.Flat.CBG`; the main module with `SlabsHoist.` removed. -/
namespace Causal
open Set Topology Filter Function TopologicalSpace
namespace Causality

section General

variable {M : Type*} [TopologicalSpace M] {C : Causality M}

variable (C) in
/-- `x` is **past-noncompact** relative to `S`: for every neighbourhood `V` of `x`, `J⁻(V) ∩ S`
is contained in no compact set. -/
def PastNoncompactAt (S : Set M) (x : M) : Prop :=
  ∀ V ∈ 𝓝 x, ¬ ∃ K : Set M, IsCompact K ∧ C.Jminus ⊤ V ∩ S ⊆ K

/-- The past-noncompact points form a closed set. -/
theorem pastNoncompactAt_of_mem_closure {S : Set M} {x : M}
    (hx : x ∈ closure {y | PastNoncompactAt C S y}) : PastNoncompactAt C S x := by
  intro V hV hK
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff_nhds.1 hx _ (interior_mem_nhds.2 hV)
  exact hy V (mem_interior_iff_mem_nhds.1 hyV) hK

/-- The past-noncompact points form a future set, when `J⁻` of an open set is open. -/
theorem PastNoncompactAt.of_le (hJo : ∀ W : Set M, IsOpen W → IsOpen (C.Jminus ⊤ W))
    {S : Set M} {x w : M} (hx : PastNoncompactAt C S x) (hxw : C.le ⊤ x w) :
    PastNoncompactAt C S w := by
  rintro V hV ⟨K, hK, hsub⟩
  refine hx (C.Jminus ⊤ (interior V))
    ((hJo _ isOpen_interior).mem_nhds ⟨w, mem_interior_iff_mem_nhds.2 hV, hxw⟩) ⟨K, hK, ?_⟩
  rintro y ⟨⟨v, ⟨w', hw', hvw'⟩, hyv⟩, hyS⟩
  exact hsub ⟨⟨w', interior_subset hw', C.le_trans hyv hvw'⟩, hyS⟩

/-- **Exit through the frontier**: if `x ≤ ℓ`, `x ∉ N`, `ℓ ∈ int N`, then some frontier point
`z` of `N` satisfies `x ≤ z ≤ ℓ` (a causal curve from `x` to `ℓ`, connectedness of its image). -/
theorem exists_frontier_of_le (hC : C.CausallyArcConnected) {N : Set M} {x ℓ : M} (hx : x ∉ N) (hℓ : ℓ ∈ interior N) (hxℓ : C.le ⊤ x ℓ) :
    ∃ z ∈ frontier N, C.le ⊤ x z ∧ C.le ⊤ z ℓ := by
  obtain ⟨γ, hγ, h0, h1⟩ := ((hC ⊤ le_rfl x ℓ).1).1 hxℓ
  have hcont : ContinuousOn γ (Icc 0 1) := CurveOn.continuousOn C.isRelFamily_le hγ
  have hpc : IsPreconnected (γ '' Icc 0 1) := isPreconnected_Icc.image γ hcont
  by_contra hne
  have hsub : γ '' Icc 0 1 ⊆ interior N ∪ (closure N)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases hi : γ t ∈ interior N
    · exact Or.inl hi
    · refine Or.inr fun hcl => hne ⟨γ t, ⟨hcl, hi⟩, ?_, ?_⟩
      · rw [← h0]; exact hγ.le_of_le le_rfl ht.1 ht.2
      · rw [← h1]; exact hγ.le_of_le ht.1 ht.2 le_rfl
  have hdisj : Disjoint (interior N) (closure N)ᶜ :=
    disjoint_compl_right.mono_left (interior_subset.trans subset_closure)
  have hin := hpc.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl hdisj
    hsub ⟨ℓ, ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩, hℓ⟩
  exact hx (interior_subset (hin ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩))

/-- `J⁻(y)` is closed when the causal relation is closed. -/
theorem isClosed_Jminus_singleton_of_isClosed_le (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2})
    (y : M) : IsClosed (C.Jminus ⊤ {y}) := by
  have : C.Jminus ⊤ {y} = (fun x => (x, y)) ⁻¹' {z : M × M | C.le ⊤ z.1 z.2} := by
    ext x; simp [Precausality.mem_Jminus_singleton]
  rw [this]
  exact hle.preimage (continuous_id.prodMk continuous_const)

/-- **The step**: a past-noncompact `y` has a past-noncompact `z ≤ y` on the frontier of any
compact `N` with `y ∈ int N`, and `z ∈ J⁺(S)`. -/
theorem exists_pastNoncompactAt_frontier [T2Space M] (hC : C.CausallyArcConnected)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) {S : Set M} (hSc : IsClosed S)
    (hSp : IsClosed (C.Jplus ⊤ S)) {y : M} (hy : PastNoncompactAt C S y) {N : Set M}
    (hN : IsCompact N) (hyN : y ∈ interior N) :
    ∃ z ∈ frontier N, C.le ⊤ z y ∧ z ∈ C.Jplus ⊤ S ∧ PastNoncompactAt C S z := by
  by_contra hcon
  push Not at hcon
  have hNc : IsClosed N := hN.isClosed
  have hfrN : frontier N ⊆ N := frontier_subset_closure.trans hNc.closure_eq.subset
  set Z := frontier N ∩ (C.Jminus ⊤ {y} ∩ C.Jplus ⊤ S) with hZdef
  have hZ : IsCompact Z := hN.of_isClosed_subset
    (isClosed_frontier.inter ((isClosed_Jminus_singleton_of_isClosed_le hle y).inter hSp))
    (inter_subset_left.trans hfrN)
  have hgood : ∀ z ∈ Z, ∃ V ∈ 𝓝 z, ∃ K : Set M, IsCompact K ∧ C.Jminus ⊤ V ∩ S ⊆ K := by
    rintro z ⟨hzfr, hzy, hzS⟩
    have := hcon z hzfr (Precausality.mem_Jminus_singleton.1 hzy) hzS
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
  have hW : C.Jminus ⊤ W ∩ S ⊆ Kc := by
    rintro x ⟨⟨w, hw, hxw⟩, hxS⟩
    obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.1 hw
    exact mem_iUnion₂.2 ⟨z, hzt, hVK z (htZ z hzt) ⟨⟨w, interior_subset hwz, hxw⟩, hxS⟩⟩
  set F := frontier N ∩ C.Jplus ⊤ S ∩ Wᶜ with hFdef
  have hF : IsCompact F := hN.of_isClosed_subset
    ((isClosed_frontier.inter hSp).inter hWo.isClosed_compl)
    (inter_subset_left.trans (inter_subset_left.trans hfrN))
  set Q := (F ×ˢ N) ∩ {z : M × M | C.le ⊤ z.1 z.2} with hQdef
  have hQ : IsCompact Q := (hF.prod hN).inter_right hle
  set P := Prod.snd '' Q with hPdef
  have hP : IsClosed P := (hQ.image continuous_snd).isClosed
  have hyP : y ∉ P := by
    rintro ⟨⟨z, ℓ⟩, ⟨⟨hzF, -⟩, hzℓ⟩, rfl⟩
    have hzZ : z ∈ Z := ⟨hzF.1.1, Precausality.mem_Jminus_singleton.2 hzℓ, hzF.1.2⟩
    exact hzF.2 (hcov hzZ)
  set L := interior N ∩ Pᶜ with hLdef
  have hL : L ∈ 𝓝 y := (isOpen_interior.inter hP.isOpen_compl).mem_nhds ⟨hyN, hyP⟩
  refine hy L hL ⟨(N ∩ S) ∪ Kc, (hN.inter_right hSc).union hKc, ?_⟩
  rintro x ⟨⟨ℓ, hℓL, hxℓ⟩, hxS⟩
  by_cases hxN : x ∈ N
  · exact Or.inl ⟨hxN, hxS⟩
  right
  obtain ⟨z, hzfr, hxz, hzℓ⟩ := exists_frontier_of_le hC hxN hℓL.1 hxℓ
  have hzS : z ∈ C.Jplus ⊤ S := ⟨x, hxS, hxz⟩
  by_cases hzW : z ∈ W
  · exact hW ⟨⟨z, hzW, hxz⟩, hxS⟩
  · exact absurd ⟨(z, ℓ), ⟨⟨⟨⟨hzfr, hzS⟩, hzW⟩, interior_subset hℓL.1⟩, hzℓ⟩, rfl⟩ hℓL.2

/-- A past-noncompact point is not on an acausal `S` (the step, at a point of `S`). -/
theorem not_pastNoncompactAt_of_mem [T2Space M] [LocallyCompactSpace M]
    (hcaus : C.IsCausal) (hC : C.CausallyArcConnected)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) {S : Set M} (hSc : IsClosed S)
    (hSp : IsClosed (C.Jplus ⊤ S)) (hac : C.IsAcausal S) {x : M} (hxS : x ∈ S) :
    ¬ PastNoncompactAt C S x := by
  intro hx
  obtain ⟨N, hNc, hNn⟩ := exists_compact_mem_nhds x
  obtain ⟨z, hzfr, hzx, ⟨σ, hσS, hσz⟩, -⟩ := exists_pastNoncompactAt_frontier hC hle hSc hSp hx
    hNc (mem_interior_iff_mem_nhds.2 hNn)
  have hσx : σ = x := hac σ hσS x hxS (C.le_trans hσz hzx)
  subst hσx
  have hzx' : z = σ := hcaus hzx hσz
  subst hzx'
  exact hzfr.2 (mem_interior_iff_mem_nhds.2 hNn)

/-- **`J⁻(p) ∩ Σ` is compact** for an acausal Cauchy surface `Σ` with `J^±(Σ)` closed, in a causal,
causally arc-connected, T2, locally compact spacetime with closed causal relation, a continuous
function `τ` strictly increasing along `≤`, and `J⁻` of open sets open. No limit curve: Zorn on
time graphs inside the past-noncompact set (see the module docstring). -/
theorem isCompact_Jminus_inter_of_isCauchySurface [T2Space M] [LocallyCompactSpace M]
    (hcaus : C.IsCausal) (hC : C.CausallyArcConnected)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) {τ : M → ℝ} (hτc : Continuous τ)
    (hτ : ∀ x y, C.le ⊤ x y → x ≠ y → τ x < τ y)
    (hJo : ∀ W : Set M, IsOpen W → IsOpen (C.Jminus ⊤ W)) {S : Set M}
    (hS : C.IsCauchySurface S) (hac : C.IsAcausal S) (hSp : IsClosed (C.Jplus ⊤ S))
    (hSm : IsClosed (C.Jminus ⊤ S)) (p : M) : IsCompact (C.Jminus ⊤ {p} ∩ S) := by
  -- `S` is closed: `S = J⁺(S) ∩ J⁻(S)`
  have hSc : IsClosed S := by
    have : S = C.Jplus ⊤ S ∩ C.Jminus ⊤ S := by
      refine Subset.antisymm (fun x hx => ⟨⟨x, hx, C.le_refl trivial⟩, ⟨x, hx, C.le_refl trivial⟩⟩) ?_
      rintro x ⟨⟨σ, hσ, hσx⟩, ⟨σ', hσ', hxσ'⟩⟩
      have h := hac σ hσ σ' hσ' (C.le_trans hσx hxσ')
      subst h
      exact hcaus hσx hxσ' ▸ hσ
    rw [this]; exact hSp.inter hSm
  have hclosed : IsClosed (C.Jminus ⊤ {p} ∩ S) :=
    (isClosed_Jminus_singleton_of_isClosed_le hle p).inter hSc
  by_contra hp
  have hB : PastNoncompactAt C S p := by
    rintro V hV ⟨K, hK, hsub⟩
    refine hp (hK.of_isClosed_subset hclosed fun x hx => hsub ⟨?_, hx.2⟩)
    exact ⟨p, mem_of_mem_nhds hV, Precausality.mem_Jminus_singleton.1 hx.1⟩
  haveI : Nonempty M := ⟨p⟩
  set B : Set M := {x | PastNoncompactAt C S x} with hBdef
  have hBcl : closure B ⊆ B := fun x hx => pastNoncompactAt_of_mem_closure hx
  have hBle : ∀ {x w : M}, x ∈ B → C.le ⊤ x w → w ∈ B := fun hx hxw =>
    PastNoncompactAt.of_le hJo hx hxw
  let 𝒮 : Set (Set M) := {K | C.IsTimeGraph ⊤ τ K ∧ K ⊆ B}
  have h0 : ((fun _ : ℝ => p) '' Icc (0 : ℝ) 0) ∈ 𝒮 := by
    refine ⟨CausalCurveIn.isTimeGraph_image hτc hτ
      ((causalCurveOn_const (C := C) (a := 0) (b := 0) (show p ∈ (⊤ : Opens M) from trivial)).causalCurveIn_Icc
        le_rfl), ?_⟩
    rintro _ ⟨_, _, rfl⟩
    exact hB
  obtain ⟨K, -, hK⟩ := zorn_subset_nonempty 𝒮
    (fun ch hch hchain hne => ⟨⋃₀ ch, ⟨isTimeGraph_sUnion hchain hne fun K hK => (hch hK).1,
      sUnion_subset fun K hK => (hch hK).2⟩, fun _ hs => subset_sUnion_of_mem hs⟩) _ h0
  have hKtg : C.IsTimeGraph ⊤ τ K := hK.1.1
  have hKB : K ⊆ B := hK.1.2
  have hmax : ∀ K' : Set M, C.IsTimeGraph ⊤ τ K' → K' ⊆ B → K ⊆ K' → K' ⊆ K :=
    fun K' h1 h2 h3 => hK.2 ⟨h1, h2⟩ h3
  -- no least point
  have hnoleast : ∀ a, ¬ IsLeast (τ '' K) a := by
    intro a ha
    have hc₀a := IsTimeGraph.time_invFunOn (T := τ) ha.1
    obtain ⟨N, hNc, hNn⟩ := exists_compact_mem_nhds (invFunOn τ K a)
    obtain ⟨z, hzfr, hzy, -, hzB⟩ := exists_pastNoncompactAt_frontier hC hle hSc hSp
      (hKB hc₀a.1) hNc (mem_interior_iff_mem_nhds.2 hNn)
    have hzne : z ≠ invFunOn τ K a := by
      rintro rfl; exact hzfr.2 (mem_interior_iff_mem_nhds.2 hNn)
    obtain ⟨c', hc', hc'eq, hc'a⟩ := exists_prepend hC hKtg.2 ha hzy
    have hK'B : c' '' (Icc (a - 1) a ∪ τ '' K) ⊆ B := by
      rintro _ ⟨s, hs, rfl⟩
      have hs1 : a - 1 ≤ s := by
        rcases hs with hs | hs
        · exact hs.1
        · linarith [ha.2 hs]
      have hle' := hc'.le_of_le (Or.inl ⟨le_rfl, by linarith⟩) hs hs1
      rw [hc'a] at hle'
      exact hBle hzB hle'
    have hsub : K ⊆ c' '' (Icc (a - 1) a ∪ τ '' K) := fun x hx =>
      ⟨τ x, Or.inr (mem_image_of_mem τ hx), by
        rw [hc'eq _ (mem_image_of_mem τ hx)]; exact hKtg.invFunOn_time hx⟩
    have hzK : z ∈ K := hmax _ (hc'.isTimeGraph_image hτc hτ) hK'B hsub
      ⟨a - 1, Or.inl ⟨le_rfl, by linarith⟩, hc'a⟩
    have h1 := ha.2 (mem_image_of_mem τ hzK)
    have h2 := hτ z _ hzy hzne
    rw [hc₀a.2] at h2
    linarith
  -- inextensible
  have hinext : C.Inextensible ⊤ (τ '' K) (invFunOn τ K) := by
    refine ⟨hKtg.2, ?_⟩
    rintro ⟨I', c', hcurve, ⟨φ, -, hφmaps, -, hφeq⟩, ⟨t', ht', hgrow⟩⟩
    set A := φ '' (τ '' K) with hAdef
    have hAI : A ⊆ I' := by rintro _ ⟨u, hu, rfl⟩; exact hφmaps hu
    have hAK : ∀ u ∈ τ '' K, c' (φ u) ∈ K := fun u hu => by
      rw [hφeq u hu]; exact (IsTimeGraph.time_invFunOn hu).1
    have hKsub : ∀ L ⊆ I', L.OrdConnected → A ⊆ L → (∀ s ∈ L, c' s ∈ B) →
        ∀ s ∈ L, c' s ∈ K := by
      intro L hLI hLoc hAL hLB s hs
      have hL : C.CausalCurveIn ⊤ L c' :=
        ⟨⟨s, hs⟩, hLoc, fun a ha b hb => hcurve.curve a (hLI ha) b (hLI hb)⟩
      refine hmax _ (hL.isTimeGraph_image hτc hτ) (by rintro _ ⟨s, hs, rfl⟩; exact hLB s hs) ?_
        ⟨s, hs, rfl⟩
      intro x hx
      refine ⟨φ (τ x), hAL ⟨τ x, mem_image_of_mem τ hx, rfl⟩, ?_⟩
      rw [hφeq _ (mem_image_of_mem τ hx)]
      exact hKtg.invFunOn_time hx
    -- the new point is below every point of `A`
    have ht'A : ∀ a ∈ A, t' < a := by
      rintro _ ⟨u, hu, rfl⟩
      by_contra hle'
      push Not at hle'
      set L := {s ∈ I' | ∃ a ∈ A, a ≤ s} with hLdef
      have hLoc : L.OrdConnected := ⟨fun x hx y hy z hz =>
        ⟨hcurve.ordConnected.out hx.1 hy.1 hz,
          let ⟨a, ha, hax⟩ := hx.2; ⟨a, ha, hax.trans hz.1⟩⟩⟩
      have hLB : ∀ s ∈ L, c' s ∈ B := by
        rintro s ⟨hs, _, ⟨v, hv, rfl⟩, hvs⟩
        exact hBle (hKB (hAK v hv)) (hcurve.le_of_le (hφmaps hv) hs hvs)
      have hmem := hKsub L (fun s hs => hs.1) hLoc (fun a ha => ⟨hAI ha, a, ha, le_rfl⟩) hLB t'
        ⟨ht', φ u, ⟨u, hu, rfl⟩, hle'⟩
      rw [← hKtg.image_invFunOn] at hmem
      obtain ⟨t, ht, e⟩ := hmem
      exact hgrow t ht e.symm
    obtain ⟨u₁, hu₁⟩ := hKtg.2.nonempty
    have ha₁ : φ u₁ ∈ A := ⟨u₁, hu₁, rfl⟩
    have hAne : A.Nonempty := ⟨_, ha₁⟩
    have hAbdd : BddBelow A := ⟨t', fun a ha => (ht'A a ha).le⟩
    set s₀ := sInf A with hs₀def
    have hs₀a : ∀ a ∈ A, s₀ ≤ a := fun a ha => csInf_le hAbdd ha
    have ht's₀ : t' ≤ s₀ := le_csInf hAne fun a ha => (ht'A a ha).le
    have hs₀I : s₀ ∈ I' := hcurve.ordConnected.out ht' (hφmaps hu₁) ⟨ht's₀, hs₀a _ ha₁⟩
    -- `c' s₀` is in the closure of `K`
    have hcl : c' s₀ ∈ closure K := by
      have hcont : ContinuousOn c' (Icc s₀ (φ u₁)) :=
        CurveOn.continuousOn C.isRelFamily_le (hcurve.curve s₀ hs₀I _ (hφmaps hu₁))
      have hglb : IsGLB (A ∩ Icc s₀ (φ u₁)) s₀ := by
        refine ⟨fun a ha => ha.2.1, fun b hb => le_csInf hAne fun a ha => ?_⟩
        by_cases h : a ≤ φ u₁
        · exact hb ⟨ha, hs₀a a ha, h⟩
        · exact (hb ⟨ha₁, hs₀a _ ha₁, le_rfl⟩).trans (not_le.1 h).le
      have hmem : s₀ ∈ closure (A ∩ Icc s₀ (φ u₁)) :=
        hglb.mem_closure ⟨_, ha₁, hs₀a _ ha₁, le_rfl⟩
      have := ((hcont s₀ ⟨le_rfl, hs₀a _ ha₁⟩).mono inter_subset_right).mem_closure_image hmem
      refine closure_mono ?_ this
      rintro _ ⟨a, ⟨⟨u, hu, rfl⟩, -⟩, rfl⟩
      exact hAK u hu
    have hs₀B : c' s₀ ∈ B := hBcl (closure_mono hKB hcl)
    set L := {s ∈ I' | s₀ ≤ s} with hLdef
    have hLoc : L.OrdConnected := ⟨fun x hx y hy z hz =>
      ⟨hcurve.ordConnected.out hx.1 hy.1 hz, hx.2.trans hz.1⟩⟩
    have hy : c' s₀ ∈ K := hKsub L (fun s hs => hs.1) hLoc (fun a ha => ⟨hAI ha, hs₀a a ha⟩)
      (fun s hs => hBle hs₀B (hcurve.le_of_le hs₀I hs.1 hs.2)) s₀ ⟨hs₀I, le_rfl⟩
    refine hnoleast (τ (c' s₀)) ⟨mem_image_of_mem τ hy, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxe : c' (φ (τ x)) = x := by
      rw [hφeq _ (mem_image_of_mem τ hx)]; exact hKtg.invFunOn_time hx
    have hle' := hcurve.le_of_le hs₀I (hφmaps (mem_image_of_mem τ hx))
      (hs₀a _ ⟨τ x, mem_image_of_mem τ hx, rfl⟩)
    rw [hxe] at hle'
    rcases eq_or_ne (c' s₀) x with e | e
    · rw [e]
    · exact (hτ _ _ hle' e).le
  -- the Cauchy surface meets `K ⊆ B`
  obtain ⟨x, ⟨hxK, hxS⟩, -⟩ := hS (τ '' K) (invFunOn τ K) hinext
  rw [hKtg.image_invFunOn] at hxK
  exact not_pastNoncompactAt_of_mem hcaus hC hle hSc hSp hac hxS (hKB hxK)

/-- **Past form**: `J⁺(p) ∩ Σ` is compact (`C.dual`, kb/0002). -/
theorem isCompact_Jplus_inter_of_isCauchySurface [T2Space M] [LocallyCompactSpace M]
    (hcaus : C.IsCausal) (hC : C.CausallyArcConnected)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) {τ : M → ℝ} (hτc : Continuous τ)
    (hτ : ∀ x y, C.le ⊤ x y → x ≠ y → τ x < τ y)
    (hJo : ∀ W : Set M, IsOpen W → IsOpen (C.Jplus ⊤ W)) {S : Set M}
    (hS : C.IsCauchySurface S) (hac : C.IsAcausal S) (hSp : IsClosed (C.Jplus ⊤ S))
    (hSm : IsClosed (C.Jminus ⊤ S)) (p : M) : IsCompact (C.Jplus ⊤ {p} ∩ S) := by
  have hle' : IsClosed {z : M × M | C.dual.le ⊤ z.1 z.2} :=
    hle.preimage (continuous_snd.prodMk continuous_fst)
  exact isCompact_Jminus_inter_of_isCauchySurface (C := C.dual)
    (fun x y h1 h2 => hcaus h2 h1) (dual_causallyArcConnectedOn.2 hC) hle'
    (τ := fun x => -τ x) hτc.neg
    (fun x y h hne => neg_lt_neg (hτ y x h (Ne.symm hne))) hJo
    (dual_isCauchySurfaceOn.2 hS) (fun x hx y hy h => (hac y hy x hx h).symm) hSm hSp p

/-- **GH form**: in a tarentin GH Hausdorff locally compact spacetime. -/
theorem GloballyHyperbolic.isCompact_Jminus_inter_of_isCauchySurface [T2Space M]
    [LocallyCompactSpace M] (hT : C.Tarentin) (hG : C.GloballyHyperbolic)
    (hC : C.CausallyArcConnected) {τ : M → ℝ} (hτc : Continuous τ)
    (hτ : ∀ x y, C.le ⊤ x y → x ≠ y → τ x < τ y)
    (hJo : ∀ W : Set M, IsOpen W → IsOpen (C.Jminus ⊤ W)) {S : Set M}
    (hS : C.IsCauchySurface S) (hac : C.IsAcausal S) (hSp : IsClosed (C.Jplus ⊤ S))
    (hSm : IsClosed (C.Jminus ⊤ S)) (p : M) : IsCompact (C.Jminus ⊤ {p} ∩ S) :=
  Causality.isCompact_Jminus_inter_of_isCauchySurface hG.1 hC (hG.isClosed_le hT) hτc hτ hJo hS
    hac hSp hSm p

/-- **GH form, past**. -/
theorem GloballyHyperbolic.isCompact_Jplus_inter_of_isCauchySurface [T2Space M]
    [LocallyCompactSpace M] (hT : C.Tarentin) (hG : C.GloballyHyperbolic)
    (hC : C.CausallyArcConnected) {τ : M → ℝ} (hτc : Continuous τ)
    (hτ : ∀ x y, C.le ⊤ x y → x ≠ y → τ x < τ y)
    (hJo : ∀ W : Set M, IsOpen W → IsOpen (C.Jplus ⊤ W)) {S : Set M}
    (hS : C.IsCauchySurface S) (hac : C.IsAcausal S) (hSp : IsClosed (C.Jplus ⊤ S))
    (hSm : IsClosed (C.Jminus ⊤ S)) (p : M) : IsCompact (C.Jplus ⊤ {p} ∩ S) :=
  Causality.isCompact_Jplus_inter_of_isCauchySurface hG.1 hC (hG.isClosed_le hT) hτc hτ hJo hS
    hac hSp hSm p

end General


end Causality
namespace CBG
/-! ### From `Causal.Flat.CBG`: the slab from the compactness of `J⁻(p) ∩ Σ` -/

/-- **R1 from the compactness of `J⁻(p) ∩ Σ`** (any causality): in a tarentin GH Hausdorff spacetime
with `J⁺(Σ)` closed, if `J⁻(p) ∩ Σ` is compact then so is `J⁺(Σ) ∩ J⁻(p)` — cover `J⁻(p) ∩ Σ` by
finitely many open diamonds `I(a_i, b_i)`; a point `x` of `J⁺(Σ) ∩ J⁻(p)` lies above some `σ ∈ Σ`,
which is in `J⁻(p) ∩ Σ`, so `x ∈ J(a_i, p)` for some `i`; the set is closed in the finite union of
the compact diamonds `J(a_i, p)`. -/
theorem isCompact_Jplus_inter_Jminus_of_isCompact {M : Type*} [TopologicalSpace M]
    [T2Space M] {C : Causality M} (hT : C.Tarentin) (hG : C.GloballyHyperbolic) {S : Set M}
    (hSc : IsClosed (C.Jplus ⊤ S)) {p : M} (hK : IsCompact (C.Jminus ⊤ {p} ∩ S)) :
    IsCompact (C.Jplus ⊤ S ∩ C.Jminus ⊤ {p}) := by
  choose a _ b _ hab using fun z => hT z univ univ_mem
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z => C.openDiamond ⊤ (a z) (b z))
    (fun _ => Causality.isOpen_openDiamond) (fun z _ => mem_iUnion.2 ⟨z, hab z⟩)
  refine (t.isCompact_biUnion fun i _ => hG.2 (a i) p).of_isClosed_subset
    (hSc.inter (hG.isClosed_Jminus_singleton hT p)) ?_
  rintro x ⟨⟨σ, hσS, hσx⟩, hxp⟩
  rw [Precausality.mem_Jminus_singleton] at hxp
  have hσ : σ ∈ C.Jminus ⊤ {p} ∩ S :=
    ⟨Precausality.mem_Jminus_singleton.2 (C.le_trans hσx hxp), hσS⟩
  obtain ⟨i, hi, hσi⟩ := mem_iUnion₂.1 (ht hσ)
  exact mem_iUnion₂.2 ⟨i, hi, Causality.mem_diamond.2
    ⟨C.le_trans (Causality.mem_diamond.1 (Causality.openDiamond_subset_diamond hσi)).1 hσx, hxp⟩⟩

/-- **R1 from the compactness of `J⁺(p) ∩ Σ`, past form** (`C.dual`, kb/0002). -/
theorem isCompact_Jminus_inter_Jplus_of_isCompact {M : Type*} [TopologicalSpace M]
    [T2Space M] {C : Causality M} (hT : C.Tarentin) (hG : C.GloballyHyperbolic) {S : Set M}
    (hSc : IsClosed (C.Jminus ⊤ S)) {p : M} (hK : IsCompact (C.Jplus ⊤ {p} ∩ S)) :
    IsCompact (C.Jminus ⊤ S ∩ C.Jplus ⊤ {p}) :=
  isCompact_Jplus_inter_Jminus_of_isCompact (C := C.dual) (Causality.dual_tarentin.2 hT)
    (Causality.dual_globallyHyperbolic.2 hG) hSc hK


end CBG
end Causal

namespace Causal

open Set Topology Filter Function TopologicalSpace

universe u

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable {C : Causality M} {W : Opens M} {S : Set M}

/-! ## 1. Compact slabs and time reversal -/

/-- Time reversal exchanges the two slabs. -/
theorem dual_compactSlabs : C.dual.CompactSlabs W S ↔ C.CompactSlabs W S :=
  ⟨fun h q => ⟨(h q).2, (h q).1⟩, fun h q => ⟨(h q).2, (h q).1⟩⟩

/-! ## 2. `J^±(S)` are closed -/

/-- **`J⁺(S)` is closed for a Cauchy surface `S`** of a tarentin globally hyperbolic, causally
arc-connected spacetime (Hausdorff, second countable) in which every point has a non-empty
chronological future. No causal flow and no push-up.

Let `p ∉ J⁺(S)` and `p ≪ r`, along a chronal curve `c`. An inextensible causal curve through `c`
meets `S` at some `z`, and `z ≰ p`. As `J⁺(z)` is closed, `z ≰ c t` for some small `t > 0`; both
lie on one causal curve, so `c t ≤ z`. Then `c t ∉ J⁺(S)`: `s ≤ c t ≤ z` with `s ∈ S` gives
`s = z` (`S` acausal), and `z ≤ c t`. So `I⁻(c t)` is a neighbourhood of `p` missing `J⁺(S)`. -/
theorem isClosed_Jplus_of_isCauchySurface [T2Space M] [SecondCountableTopology M]
    (hG : C.GloballyHyperbolic) (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hI : ∀ p : M, (C.Iplus ⊤ {p}).Nonempty) (hS : C.IsCauchySurface S) :
    IsClosed (C.Jplus ⊤ S) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  by_contra hpJ
  obtain ⟨r, hr⟩ := hI p
  obtain ⟨c, hc, hc0, hc1⟩ := (hC ⊤ le_rfl p r).2.1 (Precausality.mem_Iplus_singleton.1 hr)
  obtain ⟨I, c', hc', hsub⟩ :=
    curvesExtendOn_of_t1_secondCountable C ⊤ c 0 1 zero_le_one hc.causalCurveOn
  obtain ⟨_, ⟨⟨u, hu, rfl⟩, hzS⟩, -⟩ := hS I c' hc'
  -- `c t ∉ J⁺(z)` for some `t ∈ ]0, 1]`
  have hcont : ContinuousOn c (Icc 0 1) := CurveOn.continuousOn C.isRelFamily_lt hc
  have hzp : c 0 ∈ (C.Jplus ⊤ {c' u})ᶜ := fun h =>
    hpJ ⟨c' u, hzS, hc0 ▸ Precausality.mem_Jplus_singleton.1 h⟩
  have hev : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), c t ∈ (C.Jplus ⊤ {c' u})ᶜ :=
    (hcont 0 ⟨le_rfl, zero_le_one⟩).eventually
      ((hG.isClosed_Jplus_singleton hT _).isOpen_compl.mem_nhds hzp)
  have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.2
      (mem_of_superset (Ioc_mem_nhdsGT one_pos) Ioc_subset_Icc_self))
  obtain ⟨t, htz, ht⟩ := ((hev.filter_mono hle).and hev').exists
  have hzt : ¬ C.le ⊤ (c' u) (c t) := fun h => htz (Precausality.mem_Jplus_singleton.2 h)
  -- on the inextensible curve, `c t ≤ z`
  have htle : C.le ⊤ (c t) (c' u) := by
    obtain ⟨v, hv, hvt⟩ := hsub (mem_image_of_mem c (Ioc_subset_Icc_self ht))
    rw [← hvt] at hzt ⊢
    rcases le_total v u with h | h
    · exact hc'.1.le_of_le hv hu h
    · exact absurd (hc'.1.le_of_le hu hv h) hzt
  have hpt : C.lt ⊤ p (c t) := hc0 ▸ hc.lt_of_lt le_rfl ht.1 ht.2
  obtain ⟨q, hq, s, hsS, hsq⟩ := mem_closure_iff_nhds.1 hp _
    ((isOpen_Iminus (C := C) (U := ⊤) (A := {c t})).mem_nhds (Precausality.mem_Iminus_singleton.2 hpt))
  have hst : C.le ⊤ s (c t) :=
    C.le_trans hsq (C.le_of_lt (Precausality.mem_Iminus_singleton.1 hq))
  have hsz : s = c' u :=
    IsCauchySurfaceOn.eq_of_le_of_t1_secondCountable hS hC hsS hzS (C.le_trans hst htle)
  exact hzt (hsz ▸ hst)

/-- **`J⁻(S)` is closed**, the past form (`C.dual`, kb/0002). -/
theorem isClosed_Jminus_of_isCauchySurface [T2Space M] [SecondCountableTopology M]
    (hG : C.GloballyHyperbolic) (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hI : ∀ p : M, (C.Iminus ⊤ {p}).Nonempty) (hS : C.IsCauchySurface S) :
    IsClosed (C.Jminus ⊤ S) :=
  isClosed_Jplus_of_isCauchySurface (C := C.dual) (dual_globallyHyperbolic.2 hG)
    (dual_tarentin.2 hT) (dual_causallyArcConnectedOn.2 hC) hI (dual_isCauchySurfaceOn.2 hS)

/-! ## 3. The slabs are compact -/

/-- **The slabs are compact, `J^±(S)` closed being given**: a tarentin globally hyperbolic,
causally arc-connected, causally open spacetime (Hausdorff, second countable), `S` a Cauchy surface
with `J^±(S)` closed. No chronal neighbours: the form for spacetimes whose chronological pasts may
be empty. The time function is Levin's (`GloballyHyperbolic.hasTimeFunction`), acausality is
`IsCauchySurfaceOn.isAcausalOn_of_t1_secondCountable`. -/
theorem compactSlabs_of_isCauchySurface_of_isClosed [T2Space M] [SecondCountableTopology M]
    (hG : C.GloballyHyperbolic) (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hO : C.CausallyOpen) (hS : C.IsCauchySurface S) (hSp : IsClosed (C.Jplus ⊤ S))
    (hSm : IsClosed (C.Jminus ⊤ S)) : C.CompactSlabs ⊤ S := by
  haveI := locallyCompactSpace_of_globallyHyperbolic hT hG
  obtain ⟨τ, hτc, hτ⟩ : C.HasTimeFunction := by causal_ladder
  have hac : C.IsAcausal S := IsCauchySurfaceOn.isAcausalOn_of_t1_secondCountable hS hC
  intro q
  constructor
  · rw [inter_comm]
    exact CBG.isCompact_Jplus_inter_Jminus_of_isCompact hT hG hSp
      (GloballyHyperbolic.isCompact_Jminus_inter_of_isCauchySurface hT hG hC hτc hτ
        (fun V hV => hO.2 ⊤ ⟨V, hV⟩ le_top) hS hac hSp hSm q)
  · rw [inter_comm]
    exact CBG.isCompact_Jminus_inter_Jplus_of_isCompact hT hG hSm
      (GloballyHyperbolic.isCompact_Jplus_inter_of_isCauchySurface hT hG hC hτc hτ
        (fun V hV => hO.1 ⊤ ⟨V, hV⟩ le_top) hS hac hSp hSm q)

/-- **Slabs under a Cauchy surface are compact** (target `T-abs-compact-slabs`): in a globally
hyperbolic, causally arc-connected causality with push-up and chronal neighbours, on a Hausdorff,
second countable space, a Cauchy surface `S` has `J⁻(q) ∩ J⁺(S)` and `J⁺(q) ∩ J⁻(S)` compact for
every `q`. The tarentin property is not a hypothesis: chronal neighbours give it
(`ChronalNeighbours.tarentin`). -/
theorem compactSlabs_of_isCauchySurface [T2Space M] [SecondCountableTopology M]
    (hG : C.GloballyHyperbolic) (hC : C.CausallyArcConnected) (hP : C.PushUp)
    (hN : C.ChronalNeighbours) (hS : C.IsCauchySurface S) : C.CompactSlabs ⊤ S := by
  have hT : C.Tarentin := by causal_ladder
  have hO : C.CausallyOpen := by causal_ladder
  exact compactSlabs_of_isCauchySurface_of_isClosed hG hT hC hO hS
    (isClosed_Jplus_of_isCauchySurface hG hT hC hN.Iplus_nonempty hS)
    (isClosed_Jminus_of_isCauchySurface hG hT hC hN.Iminus_nonempty hS)

/-- **`J^±(S)` are closed**, under the hypotheses of `compactSlabs_of_isCauchySurface`, push-up
excepted. -/
theorem isClosed_Jplus_and_Jminus_of_isCauchySurface [T2Space M] [SecondCountableTopology M]
    (hG : C.GloballyHyperbolic) (hC : C.CausallyArcConnected) (hN : C.ChronalNeighbours)
    (hS : C.IsCauchySurface S) : IsClosed (C.Jplus ⊤ S) ∧ IsClosed (C.Jminus ⊤ S) :=
  ⟨isClosed_Jplus_of_isCauchySurface hG hN.tarentin hC hN.Iplus_nonempty hS,
    isClosed_Jminus_of_isCauchySurface hG hN.tarentin hC hN.Iminus_nonempty hS⟩

/-! ## 4. The form on an open set `W` -/

/-- **Chronal neighbours in every open subset of `W`**: `ChronalNeighbours` for the open set `W`
seen as a spacetime (kb/0001). -/
def ChronalNeighboursOn (C : Causality M) (W : Opens M) : Prop :=
  ∀ V : Opens M, V ≤ W → ∀ v ∈ V, (∃ p ∈ V, C.lt V p v) ∧ ∃ p ∈ V, C.lt V v p

theorem chronalNeighboursOn_top : C.ChronalNeighboursOn ⊤ ↔ C.ChronalNeighbours :=
  ⟨fun h => ⟨fun V v hv => (h V le_top v hv).1, fun V v hv => (h V le_top v hv).2⟩,
    fun h V _ v hv => ⟨h.1 V v hv, h.2 V v hv⟩⟩

theorem ChronalNeighbours.chronalNeighboursOn (h : C.ChronalNeighbours) (W : Opens M) :
    C.ChronalNeighboursOn W := fun V _ v hv => ⟨h.1 V v hv, h.2 V v hv⟩

section Subtype

private theorem toSubtype_le_top {x y : W} : ((C.restrict W).toSubtype).le ⊤ x y ↔ C.le W x y := by
  show C.le (imageOpens (⊤ : Opens W)) x y ↔ _
  rw [imageOpens_top]

/-- A curve of `imageOpens V` is a curve of `V` in the space `↥W`. -/
private theorem exists_curveOn_toSubtype {r : Opens M → M → M → Prop} {V : Opens W} {p q : W}
    (h : ∃ c : ℝ → M, CurveOn r (imageOpens V) c 0 1 ∧ c 0 = p ∧ c 1 = q) :
    ∃ c : ℝ → W, CurveOn (fun (N : Opens W) (x y : W) => r (imageOpens N) x y) V c 0 1 ∧
      c 0 = p ∧ c 1 = q := by
  classical
  obtain ⟨c, hc, hc0, hc1⟩ := h
  have hcW : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ W := fun t ht => imageOpens_le _ (hc.mem t ht)
  let d : ℝ → W := fun t => if h : c t ∈ W then ⟨c t, h⟩ else p
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, (d t : M) = c t := fun t ht => by
    simp only [d, dif_pos (hcW t ht)]
  refine ⟨d, ⟨fun t ht => ?_, fun t ht N hN htN => ?_⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact val_mem_imageOpens.1 (by rw [hd t ht]; exact hc.mem t ht)
  · obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht (imageOpens N) (imageOpens_mono hN)
      (by rw [← hd t ht]; exact val_mem_imageOpens.2 htN)
    refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => ?_⟩
    show r (imageOpens N) (d s) (d s')
    rw [hd s hs, hd s' hs']
    exact hrel s hs s' hs' h1 h2 h3
  · rw [hd 0 ⟨le_rfl, zero_le_one⟩, hc0]
  · rw [hd 1 ⟨zero_le_one, le_rfl⟩, hc1]

/-- Causal arc-connectedness of `W` is that of the space `↥W` (the direction used). -/
theorem CausallyArcConnectedOn.toSubtype (h : C.CausallyArcConnectedOn W) :
    ((C.restrict W).toSubtype).CausallyArcConnected :=
  causallyArcConnectedOn_iff.2 fun V _ p q =>
    ⟨fun hpq => exists_curveOn_toSubtype ((h (imageOpens V) (imageOpens_le V) p q).1.1 hpq),
      fun hpq => exists_curveOn_toSubtype ((h (imageOpens V) (imageOpens_le V) p q).2.1 hpq)⟩

/-- Push-up in `W` is push-up of the space `↥W` (the direction used). -/
theorem PushUpOn.toSubtype (h : C.PushUpOn W) : ((C.restrict W).toSubtype).PushUp :=
  pushUp_iff.2 fun V x y z =>
    h (imageOpens V) (imageOpens_le V) (x := x) (y := y) (z := z)

/-- Chronal neighbours in the open subsets of `W` are those of the space `↥W` (the direction
used). -/
theorem ChronalNeighboursOn.toSubtype (h : C.ChronalNeighboursOn W) : ((C.restrict W).toSubtype).ChronalNeighbours := by
  refine ⟨fun V v hv => ?_, fun V v hv => ?_⟩
  · obtain ⟨p, ⟨p', hp', rfl⟩, hpv⟩ :=
      (h (imageOpens V) (imageOpens_le V) v (val_mem_imageOpens.2 hv)).1
    exact ⟨p', hp', hpv⟩
  · obtain ⟨p, ⟨p', hp', rfl⟩, hpv⟩ :=
      (h (imageOpens V) (imageOpens_le V) v (val_mem_imageOpens.2 hv)).2
    exact ⟨p', hp', hpv⟩

/-- A Cauchy surface of `W` traces a Cauchy surface of the space `↥W`; `S ⊆ W` is not asked. -/
theorem IsCauchySurfaceOn.toSubtype (h : C.IsCauchySurfaceOn W S) :
    ((C.restrict W).toSubtype).IsCauchySurface (Subtype.val ⁻¹' S) := by
  have h' : C.IsCauchySurfaceOn W (S ∩ W) := h.of_inter_eq (by rw [inter_assoc, inter_self])
  have key := IsEMorphismOn.isCauchySurfaceOn_image_iff (isEMorphism_val_restrict C W)
    Subtype.val_injective.injOn (V := ⊤) le_rfl (U := W)
    (by rw [Opens.coe_top, image_univ, Subtype.range_coe]) (subset_univ (Subtype.val ⁻¹' S))
  rw [image_preimage_eq_inter_range, Subtype.range_coe] at key
  exact key.2 h'

private theorem preimage_Jplus :
    Subtype.val ⁻¹' C.Jplus W S = ((C.restrict W).toSubtype).Jplus ⊤ (Subtype.val ⁻¹' S) := by
  ext x
  constructor
  · rintro ⟨s, hs, hsx⟩
    exact ⟨⟨s, C.le_mem_left hsx⟩, hs, toSubtype_le_top.2 hsx⟩
  · rintro ⟨s, hs, hsx⟩
    exact ⟨s, hs, toSubtype_le_top.1 hsx⟩

private theorem preimage_Jminus :
    Subtype.val ⁻¹' C.Jminus W S = ((C.restrict W).toSubtype).Jminus ⊤ (Subtype.val ⁻¹' S) := by
  ext x
  constructor
  · rintro ⟨s, hs, hsx⟩
    exact ⟨⟨s, C.le_mem_right hsx⟩, hs, toSubtype_le_top.2 hsx⟩
  · rintro ⟨s, hs, hsx⟩
    exact ⟨s, hs, toSubtype_le_top.1 hsx⟩

private theorem isCompact_of_preimage {K : Set M} (hK : K ⊆ W)
    (h : IsCompact (Subtype.val ⁻¹' K : Set W)) : IsCompact K :=
  (IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hK)).1 h

/-- Compact slabs of the space `↥W` are compact slabs of `W`. -/
theorem compactSlabs_of_toSubtype (h : ((C.restrict W).toSubtype).CompactSlabs ⊤ (Subtype.val ⁻¹' S)) :
    C.CompactSlabs W S := by
  intro q
  by_cases hq : q ∈ W
  · have hsing : (Subtype.val ⁻¹' {q} : Set W) = {⟨q, hq⟩} := by
      ext x; simp [Subtype.ext_iff]
    have h1 := h ⟨q, hq⟩
    rw [← hsing, ← preimage_Jminus, ← preimage_Jplus, ← preimage_Jplus, ← preimage_Jminus,
      ← preimage_inter, ← preimage_inter] at h1
    exact ⟨isCompact_of_preimage (fun x ⟨⟨_, _, hx⟩, _⟩ => C.le_mem_left hx) h1.1,
      isCompact_of_preimage (fun x ⟨⟨_, _, hx⟩, _⟩ => C.le_mem_right hx) h1.2⟩
  · have hm : C.Jminus W {q} = ∅ := eq_empty_of_forall_notMem fun x hx =>
      hq (C.le_mem_right (Precausality.mem_Jminus_singleton.1 hx))
    have hp : C.Jplus W {q} = ∅ := eq_empty_of_forall_notMem fun x hx =>
      hq (C.le_mem_left (Precausality.mem_Jplus_singleton.1 hx))
    rw [hm, hp, empty_inter, empty_inter]
    exact ⟨isCompact_empty, isCompact_empty⟩

end Subtype

/-- **Slabs under a Cauchy surface of an open set `W` are compact**: every hypothesis is read on
`W` alone. `S ⊆ W` is not asked. `W = ⊤` is `compactSlabs_of_isCauchySurface`, applied here to the
space `↥W`. -/
theorem compactSlabs_of_isCauchySurfaceOn [T2Space M] [SecondCountableTopology M]
    (hG : C.GloballyHyperbolicOn W) (hC : C.CausallyArcConnectedOn W) (hP : C.PushUpOn W)
    (hN : C.ChronalNeighboursOn W) (hS : C.IsCauchySurfaceOn W S) : C.CompactSlabs W S :=
  compactSlabs_of_toSubtype (compactSlabs_of_isCauchySurface (globallyHyperbolic_toSubtype hG)
    hC.toSubtype hP.toSubtype hN.toSubtype hS.toSubtype)

/-- **The form on `W` from the ladder properties of `M`**: only global hyperbolicity and the Cauchy
surface are read on `W`; the other properties pass to open sets. -/
theorem compactSlabs_of_isCauchySurfaceOn_of_ladder [T2Space M] [SecondCountableTopology M]
    (hG : C.GloballyHyperbolicOn W) (hC : C.CausallyArcConnected) (hP : C.PushUp)
    (hN : C.ChronalNeighbours) (hS : C.IsCauchySurfaceOn W S) : C.CompactSlabs W S :=
  compactSlabs_of_isCauchySurfaceOn hG (CausallyArcConnectedOn.mono hC le_top)
    (fun U _ => pushUp_iff.1 hP U) (hN.chronalNeighboursOn W) hS

/-- **`J^±_W(S)` are closed in `W`**, for a Cauchy surface `S` of `W`; push-up is not used. -/
theorem closure_Jplus_Jminus_inter_subset_of_isCauchySurfaceOn [T2Space M]
    [SecondCountableTopology M] (hG : C.GloballyHyperbolicOn W) (hC : C.CausallyArcConnectedOn W)
    (hN : C.ChronalNeighboursOn W) (hS : C.IsCauchySurfaceOn W S) :
    closure (C.Jplus W S) ∩ W ⊆ C.Jplus W S ∧ closure (C.Jminus W S) ∩ W ⊆ C.Jminus W S := by
  obtain ⟨h1, h2⟩ := isClosed_Jplus_and_Jminus_of_isCauchySurface
    (globallyHyperbolic_toSubtype hG) hC.toSubtype hN.toSubtype hS.toSubtype
  rw [← preimage_Jplus] at h1
  rw [← preimage_Jminus] at h2
  have key : ∀ A : Set M, A ⊆ W → IsClosed (Subtype.val ⁻¹' A : Set W) → closure A ∩ W ⊆ A := by
    rintro A hA h x ⟨hx, hxW⟩
    have : (⟨x, hxW⟩ : W) ∈ closure (Subtype.val ⁻¹' A : Set W) := by
      rw [closure_subtype, image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hA]
      exact hx
    rwa [h.closure_eq] at this
  exact ⟨key _ (fun x ⟨_, _, hx⟩ => C.le_mem_right hx) h1,
    key _ (fun x ⟨_, _, hx⟩ => C.le_mem_left hx) h2⟩

/-! ## 5. Non-vacuity on the timelike line -/

/-- **Witness** (kb/0011): the hypotheses of `compactSlabs_of_isCauchySurface` hold together on
the timelike line with `S = {0}`, and the theorem applies. Minkowski space of every dimension is in
`CausalScaffold.CompactSlabs.Examples`. -/
theorem timelikeLine_compactSlabs_zero : timelikeLine.CompactSlabs ⊤ ({0} : Set ℝ) :=
  compactSlabs_of_isCauchySurface timelikeLine_globallyHyperbolic
    timelikeLine_causallyArcConnected timelikeLine_pushUp timelikeLine_chronalNeighbours
    timelikeLine_isCauchySurface_zero

end Causality

end Causal

#print axioms Causal.Causality.compactSlabs_of_isCauchySurface
