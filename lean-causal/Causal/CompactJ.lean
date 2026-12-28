import Causal.GlobalHyperbolicity
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Compactness of `J(K, K')` for compact `K`, `K'`

Target `T-cone-hyperbolic`, the part that reads only a causality. No label of ETT is certified; cited:
`def:globally_hyperbolic` — `ETT.tex:995`, `prop:GH_Jferme` — `ETT.tex:1178`. Source: Bernard–Suhr, arXiv 1512.08410, § 1.1 and Lemma 5.11.

> (GH2) The set J_C(K, K′) := J⁺_C(K) ∩ J⁻_C(K′) is compact for each compact sets K and K′.
> (GH3) The set J_C(x, y) = J⁺_C(x) ∩ J⁻_C(y) is compact for each x and y in M.

* `Causality.CompactJ C`: (GH2).
* `CompactJ.isClosed_le`: on a locally compact Hausdorff space it closes `≤` in `M × M` (Bernard–Suhr, Lemma 5.11,
  prove that each `J^±(x)` is closed). No causality, no tarentin.
* `compactJ_iff`: (GH2) is « `≤` closed and `J(K, K')` in a compact set ».
* `CausallyCompact.compactJ`: on a tarentin Hausdorff spacetime (GH3), which is the library's `CausallyCompact`, gives
  (GH2), with no flow and no manifold (Bernard–Suhr, Proposition 1.6).
* `CompactJ.exists_exhaustion`: a compact exhaustion with `J(K_i, K_i)` in the interior of `K_{i+1}`.
* `IsCausal.exists_tendsto_of_chain`: when `≤` is closed and antisymmetric, a chain `x_n ≤ x_{n+1}` in a compact set converges.

## SCOPE (disclosed)

* The exhaustion made here starts with the empty set.
* `CausallyCompact.isClosed_Jplus_singleton` is `GloballyHyperbolic.isClosed_Jplus_singleton`, whose proof does not use « causal »; both are kept.
* On a tarentin globally hyperbolic Hausdorff spacetime, `CBG.isCompact_Jplus_inter_Jminus_of_isCompact` treats `J⁺(S) ∩ J⁻(p)` for a closed `S`; here both sides are compact.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable (C : Causality M)

/-- **`J(K, K')` is compact for all compact `K`, `K'`** (Bernard–Suhr, (GH2)). -/
def CompactJ : Prop :=
  ∀ K K' : Set M, IsCompact K → IsCompact K' → IsCompact (C.Jplus ⊤ K ∩ C.Jminus ⊤ K')

variable {C}

theorem mem_slab {K K' : Set M} {z : M} :
    z ∈ C.Jplus ⊤ K ∩ C.Jminus ⊤ K' ↔ (∃ x ∈ K, C.le ⊤ x z) ∧ ∃ y ∈ K', C.le ⊤ z y := Iff.rfl

theorem slab_mono {K K' L L' : Set M} (h : K ⊆ L) (h' : K' ⊆ L') :
    C.Jplus ⊤ K ∩ C.Jminus ⊤ K' ⊆ C.Jplus ⊤ L ∩ C.Jminus ⊤ L' :=
  inter_subset_inter (Precausality.Jplus_mono h) (Precausality.Jminus_mono h')

theorem subset_slab (K : Set M) : K ⊆ C.Jplus ⊤ K ∩ C.Jminus ⊤ K := fun x hx ↦
  ⟨⟨x, hx, C.le_refl trivial⟩, ⟨x, hx, C.le_refl trivial⟩⟩

/-- Time reversal. -/
theorem CompactJ.dual (h : C.CompactJ) : C.dual.CompactJ := fun K K' hK hK' ↦ by
  have h1 := h K' K hK' hK
  rw [inter_comm] at h1
  exact h1

/-- (GH2) gives (GH3). -/
theorem CompactJ.isCompact_diamond (h : C.CompactJ) (p q : M) : IsCompact (C.diamond ⊤ p q) := by
  have h1 := h {p} {q} isCompact_singleton isCompact_singleton
  rwa [inter_comm] at h1

/-- **(GH2) and causal give globally hyperbolic**, for every causality. -/
theorem CompactJ.globallyHyperbolic (h : C.CompactJ) (hc : C.IsCausal) : C.GloballyHyperbolic :=
  ⟨hc, h.isCompact_diamond⟩

/-- `J⁺(x)` is closed under (GH2) (Bernard–Suhr, Lemma 5.11). -/
theorem CompactJ.isClosed_Jplus_singleton [T2Space M] [LocallyCompactSpace M] (h : C.CompactJ) (x : M) :
    IsClosed (C.Jplus ⊤ {x}) := by
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  obtain ⟨K, hK, hy'⟩ := exists_compact_mem_nhds y
  have h1 : y ∈ closure (C.Jplus ⊤ {x} ∩ C.Jminus ⊤ K) := by
    refine mem_closure_iff_nhds.2 fun N hN ↦ ?_
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := mem_closure_iff_nhds.1 hy _ (inter_mem hN hy')
    exact ⟨z, hz1, hz3, z, hz2, C.le_refl trivial⟩
  rw [(h {x} K isCompact_singleton hK).isClosed.closure_eq] at h1
  exact h1.1

/-- **(GH2) closes `≤`** on a locally compact Hausdorff space. -/
theorem CompactJ.isClosed_le [T2Space M] [LocallyCompactSpace M] (h : C.CompactJ) :
    IsClosed {z : M × M | C.le ⊤ z.1 z.2} := by
  refine isClosed_of_closure_subset ?_
  rintro ⟨x, y⟩ hxy
  have h1 : y ∈ closure (C.Jplus ⊤ {x}) := by
    refine mem_closure_iff_nhds.2 fun N hN ↦ ?_
    obtain ⟨K', hK'y, hK'N, hK'⟩ := local_compact_nhds hN
    obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
    have h2 : x ∈ closure (C.Jplus ⊤ K ∩ C.Jminus ⊤ K') := by
      refine mem_closure_iff_nhds.2 fun V hV ↦ ?_
      obtain ⟨⟨a, b⟩, ⟨⟨ha, haK⟩, hb⟩, hab⟩ := mem_closure_iff_nhds.1 hxy _
        (prod_mem_nhds (inter_mem hV hKx) hK'y)
      exact ⟨a, ha, ⟨a, haK, C.le_refl trivial⟩, ⟨b, hb, hab⟩⟩
    rw [(h K K' hK hK').isClosed.closure_eq] at h2
    obtain ⟨-, b, hb, hxb⟩ := h2
    exact ⟨b, hK'N hb, x, rfl, hxb⟩
  rw [(h.isClosed_Jplus_singleton x).closure_eq] at h1
  exact Precausality.mem_Jplus_singleton.1 h1

/-- `J(K, K')` is closed when `≤` is. -/
theorem isClosed_slab (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) {K K' : Set M} (hK : IsCompact K) (hK' : IsCompact K') :
    IsClosed (C.Jplus ⊤ K ∩ C.Jminus ⊤ K') :=
  (isClosed_Jplus_of_isCompact hle hK).inter (isClosed_Jminus_of_isCompact hle hK')

/-- **A criterion for (GH2)**: `≤` is closed and `J(K, K)` lies in a compact set, for the `K` of a family that absorbs the compact sets. -/
theorem compactJ_of_isClosed_le (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) {ι : Type*} (S : ι → Set M)
    (hS : ∀ K, IsCompact K → ∃ i, K ⊆ S i) (h : ∀ i, ∃ L, IsCompact L ∧ C.Jplus ⊤ (S i) ∩ C.Jminus ⊤ (S i) ⊆ L) :
    C.CompactJ := by
  intro K K' hK hK'
  obtain ⟨i, hi⟩ := hS _ (hK.union hK')
  obtain ⟨L, hL, hSL⟩ := h i
  exact hL.of_isClosed_subset (isClosed_slab hle hK hK')
    ((slab_mono (subset_union_left.trans hi) (subset_union_right.trans hi)).trans hSL)

/-- **(GH2) is « `≤` closed and every `J(K, K')` in a compact set »**, on a locally compact Hausdorff space. -/
theorem compactJ_iff [T2Space M] [LocallyCompactSpace M] : C.CompactJ ↔
    IsClosed {z : M × M | C.le ⊤ z.1 z.2} ∧
      ∀ K, IsCompact K → ∃ L, IsCompact L ∧ C.Jplus ⊤ K ∩ C.Jminus ⊤ K ⊆ L :=
  ⟨fun h ↦ ⟨h.isClosed_le, fun K hK ↦ ⟨_, h K K hK hK, Subset.rfl⟩⟩, fun h ↦
    compactJ_of_isClosed_le (ι := {K : Set M // IsCompact K}) h.1 (fun K ↦ K.1) (fun K hK ↦ ⟨⟨K, hK⟩, Subset.rfl⟩)
      fun K ↦ h.2 K.1 K.2⟩

/-- `J⁺(p)` is closed when the diamonds are compact and `C` is tarentin; causality is not used
(`GloballyHyperbolic.isClosed_Jplus_singleton` asks for it). -/
theorem CausallyCompact.isClosed_Jplus_singleton [T2Space M] (hT : C.Tarentin) (h : C.CausallyCompact) (p : M) :
    IsClosed (C.Jplus ⊤ {p}) := by
  refine isClosed_of_closure_subset fun q hq ↦ ?_
  obtain ⟨a, -, b, -, hqab⟩ := hT q univ univ_mem
  have hqd : q ∈ closure (C.diamond ⊤ p b) := by
    refine mem_closure_iff_nhds.2 fun N hN ↦ ?_
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := mem_closure_iff_nhds.1 hq _ (inter_mem hN (isOpen_openDiamond.mem_nhds hqab))
    exact ⟨z, hz1, (openDiamond_subset_diamond hz2).1, hz3⟩
  rw [(h p b).isClosed.closure_eq] at hqd
  exact hqd.2

theorem CausallyCompact.isClosed_le [T2Space M] (hT : C.Tarentin) (h : C.CausallyCompact) :
    IsClosed {z : M × M | C.le ⊤ z.1 z.2} := by
  refine Causality.isClosed_le hT (h.isClosed_Jplus_singleton hT) fun p ↦ ?_
  have h' : C.dual.CausallyCompact := fun p q ↦ by
    have h1 := h q p
    rw [diamond, inter_comm] at h1
    exact h1
  exact h'.isClosed_Jplus_singleton (dual_tarentin.2 hT) p

/-- **(GH3) gives (GH2) on a tarentin spacetime**: `J(K, K')` is closed in a finite union of diamonds. Bernard–Suhr,
Proposition 1.6, with « tarentin » for « a non-empty open cone at each point ». Causality is not used. -/
theorem CausallyCompact.compactJ [T2Space M] (hT : C.Tarentin) (hG : C.CausallyCompact) : C.CompactJ := by
  intro K K' hK hK'
  choose a _ b _ hab using fun z ↦ hT z univ univ_mem
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun z ↦ C.openDiamond ⊤ (a z) (b z))
    fun z _ ↦ isOpen_openDiamond.mem_nhds (hab z)
  obtain ⟨t', -, ht'⟩ := hK'.elim_nhds_subcover (fun z ↦ C.openDiamond ⊤ (a z) (b z))
    fun z _ ↦ isOpen_openDiamond.mem_nhds (hab z)
  refine (t.isCompact_biUnion fun i _ ↦ t'.isCompact_biUnion fun j _ ↦ hG (a i) (b j)).of_isClosed_subset
    (isClosed_slab (hG.isClosed_le hT) hK hK') ?_
  rintro z ⟨⟨x, hx, hxz⟩, y, hy, hzy⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 (ht' hy)
  exact mem_iUnion₂.2 ⟨i, hi, mem_iUnion₂.2 ⟨j, hj, mem_diamond.2
    ⟨C.le_trans (mem_diamond.1 (openDiamond_subset_diamond hxi)).1 hxz,
      C.le_trans hzy (mem_diamond.1 (openDiamond_subset_diamond hyj)).2⟩⟩⟩

/-- **On a tarentin Hausdorff spacetime, « causal and (GH2) » is global hyperbolicity.** -/
theorem isCausal_and_compactJ_iff [T2Space M] (hT : C.Tarentin) :
    C.IsCausal ∧ C.CompactJ ↔ C.GloballyHyperbolic :=
  ⟨fun h ↦ h.2.globallyHyperbolic h.1, fun h ↦ ⟨h.1, CausallyCompact.compactJ hT h.2⟩⟩

/-- **An exhaustion adapted to `J`**: `J(K_i, K_i)` is in the interior of `K_{i+1}`. -/
theorem CompactJ.exists_exhaustion [LocallyCompactSpace M] [SigmaCompactSpace M] (h : C.CompactJ) :
    ∃ K : CompactExhaustion M, ∀ i, C.Jplus ⊤ (K i) ∩ C.Jminus ⊤ (K i) ⊆ interior (K (i + 1)) := by
  let S : CompactExhaustion M := default
  have hex : ∀ (n : ℕ) (L : {L : Set M // IsCompact L}), ∃ L' : {L : Set M // IsCompact L},
      S n ∪ (C.Jplus ⊤ L.1 ∩ C.Jminus ⊤ L.1) ⊆ interior L'.1 := fun n L ↦ by
    obtain ⟨L', h1, h2⟩ := exists_compact_superset ((S.isCompact n).union (h L.1 L.1 L.2 L.2))
    exact ⟨⟨L', h1⟩, h2⟩
  choose next hnext using hex
  let K : ℕ → {L : Set M // IsCompact L} := fun n ↦ Nat.rec ⟨∅, isCompact_empty⟩ (fun n L ↦ next n L) n
  have hs : ∀ n, S n ∪ (C.Jplus ⊤ (K n).1 ∩ C.Jminus ⊤ (K n).1) ⊆ interior (K (n + 1)).1 := fun n ↦ hnext n (K n)
  refine ⟨⟨fun n ↦ (K n).1, fun n ↦ (K n).2, fun n ↦ (subset_slab _).trans (subset_union_right.trans (hs n)), ?_⟩,
    fun i ↦ subset_union_right.trans (hs i)⟩
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨n, hn⟩ := S.exists_mem x
  exact mem_iUnion.2 ⟨n + 1, interior_subset (hs n (Or.inl hn))⟩

/-- **A chain in a compact set converges**, when `≤` is closed and antisymmetric: its limit points are related both ways. -/
theorem IsCausal.exists_tendsto_of_chain (hc : C.IsCausal) (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2})
    {K : Set M} (hK : IsCompact K) {x : ℕ → M} (hx : ∀ n, x n ∈ K) (hchain : ∀ n, C.le ⊤ (x n) (x (n + 1))) :
    ∃ y ∈ K, Tendsto x atTop (𝓝 y) ∧ ∀ n, C.le ⊤ (x n) y := by
  have hmono : ∀ m n, m ≤ n → C.le ⊤ (x m) (x n) := fun m n hmn ↦ by
    induction hmn with
    | refl => exact C.le_refl trivial
    | step _ ih => exact C.le_trans ih (hchain _)
  -- every term is below every limit point
  have hbelow : ∀ y, MapClusterPt y atTop x → ∀ n, C.le ⊤ (x n) y := fun y hy n ↦ by
    have hcl : IsClosed {z | C.le ⊤ (x n) z} := hle.preimage (Continuous.prodMk_right (x n))
    exact hcl.mem_of_mapClusterPt hy ((eventually_ge_atTop n).mono fun m hm ↦ hmono n m hm)
  -- so two limit points are related
  have hle' : ∀ y z, MapClusterPt y atTop x → MapClusterPt z atTop x → C.le ⊤ y z := fun y z hy hz ↦ by
    have hcl : IsClosed {w | C.le ⊤ w z} := hle.preimage (Continuous.prodMk_left z)
    exact hcl.mem_of_mapClusterPt hy (Eventually.of_forall (hbelow z hz))
  obtain ⟨y, hyK, hy⟩ := hK.exists_mapClusterPt (u := x) (f := atTop) (tendsto_principal.2 (Eventually.of_forall hx))
  exact ⟨y, hyK, hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hx) fun z _ hz ↦
    hc (hle' z y hz hy) (hle' y z hy hz), hbelow y hy⟩

end Causality

end Causal
