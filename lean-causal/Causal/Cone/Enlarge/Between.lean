import Causal.Cone.Enlarge.Local
import Mathlib.Topology.Compactness.Paracompact

/-!
# An open cone field between a closed and an open one, with its hull

Target `T-cone-enlargements`. No label of ETT is certified. Source: Bernard–Suhr, arXiv 1512.08410, Lemma 2.8.

> If E is an open enlargement of the closed cone field C, then there exists an open cone field E′ such that
> C ⊂ E′ ⊂ Ê′ ⊂ E.

* `OpenConeField.iInterOn`: the intersection of open cone fields `G i`, each full off a set `B i`, is open when the `B i`
  are locally finite. `OpenConeField.inf`: the intersection of two.
* **`ClosedConeField.exists_open_between`**: Lemma 2.8, on a Hausdorff paracompact `C¹` manifold of finite dimension. If `C` has no
  singular point, neither has the hull of `E′`.

## The argument

Near each point `y`, `C` is separated from `E` by finitely many linear forms of a chart (`ClosedConeField.exists_forms`). They give an open cone field,
full off a small closed set, and a closed one containing it, full off an open set, inside `E` there. The intersections over a
locally finite cover answer. So no convex hull of a union is taken: the paper adds cones (its Lemmas 2.6 and 2.7), here
they are intersected, and an intersection of closed cone fields is one.

## Hypothesis checklist

| Bernard–Suhr, Lemma 2.8 | here |
|---|---|
| `M` with a complete Riemannian metric | ⚠ weakened: Hausdorff, paracompact, `C¹`, finite dimension |
| singular and degenerate points of `C` allowed | ✓ |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-! ### Intersections of open cone fields -/

variable (E M) in
/-- The full cones, as an open cone field. -/
def OpenConeField.full : OpenConeField E M := ⟨univ, fun _ ↦ isCone_univ, isOpen_univ⟩

/-- **A locally finite intersection of open cone fields**: `G i` is full off `B i`, and the `B i` are locally finite. -/
def OpenConeField.iInterOn {ι : Type*} (G : ι → OpenConeField E M) (B : ι → Set M) (hB : LocallyFinite B)
    (hG : ∀ i, ∀ p : TangentBundle 𝓘(ℝ, E) M, p.1 ∉ B i → p ∈ (G i).carrier) : OpenConeField E M where
  carrier := {p | ∀ i, p ∈ (G i).carrier}
  isCone x := ⟨fun _ _ hk hv i ↦ ((G i).isCone x).smul hk (hv i),
    fun _ _ hv hw i ↦ ((G i).isCone x).add (hv i) (hw i)⟩
  isOpen := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨t, ht, hf⟩ := hB p.1
    have h1 : TotalSpace.proj ⁻¹' t ∈ 𝓝 p := (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).continuousAt ht
    have h2 : (⋂ i ∈ {i | (B i ∩ t).Nonempty}, (G i).carrier) ∈ 𝓝 p :=
      (biInter_mem hf).2 fun i _ ↦ (G i).isOpen.mem_nhds (hp i)
    filter_upwards [h1, h2] with q hq1 hq2 i
    by_cases hi : (B i ∩ t).Nonempty
    · exact mem_iInter₂.1 hq2 i hi
    · exact hG i q fun h ↦ hi ⟨q.1, h, hq1⟩

/-- The intersection of two open cone fields. -/
def OpenConeField.inf (G H : OpenConeField E M) : OpenConeField E M where
  carrier := G.carrier ∩ H.carrier
  isCone x := ⟨fun _ _ hk hv ↦ ⟨(G.isCone x).smul hk hv.1, (H.isCone x).smul hk hv.2⟩,
    fun _ _ hv hw ↦ ⟨(G.isCone x).add hv.1 hw.1, (H.isCone x).add hv.2 hw.2⟩⟩
  isOpen := G.isOpen.inter H.isOpen

/-- An open cone field containing the zero vector at `x` is full at the points near `x`. -/
theorem OpenConeField.eventually_full (Ω : OpenConeField E M) {x : M}
    (h : (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ Ω.carrier) : ∀ᶠ z in 𝓝 x, coneAt Ω.carrier z = univ := by
  have hc : Continuous fun z : M ↦ (⟨z, 0⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    Bundle.Trivialization.continuous_zeroSection ℝ (F := E) (E := TangentSpace 𝓘(ℝ, E))
  filter_upwards [hc.continuousAt.preimage_mem_nhds (Ω.isOpen.mem_nhds h)] with z hz
  refine eq_univ_of_forall fun v ↦ ?_
  have hs : Continuous fun s : ℝ ↦ (⟨z, s • v⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    (FiberBundle.continuous_totalSpaceMk E (TangentSpace 𝓘(ℝ, E)) z).comp (continuous_id.smul continuous_const)
  have h0 : (fun s : ℝ ↦ (⟨z, s • v⟩ : TangentBundle 𝓘(ℝ, E) M)) ⁻¹' Ω.carrier ∈ 𝓝[>] (0 : ℝ) := by
    refine nhdsWithin_le_nhds (hs.continuousAt.preimage_mem_nhds (Ω.isOpen.mem_nhds ?_))
    simp only [zero_smul]; exact hz
  obtain ⟨s, hs1, hs2⟩ := Filter.nonempty_of_mem (inter_mem h0 self_mem_nhdsWithin)
  have h3 := (Ω.isCone z).smul (inv_pos.2 hs2) (show s • v ∈ coneAt Ω.carrier z from hs1)
  rwa [inv_smul_smul₀ (ne_of_gt hs2)] at h3

/-! ### Between a closed and an open cone field -/

variable [FiniteDimensional ℝ E] [T2Space M]

/-- **The local step**: a neighbourhood `W` of `y` such that, for every open `O ⊆ W`, there are an open field `G`, full off the closure
of `O`, and a closed field `D` around it, inside `Ω` over `O`, with `C ⊆ G ⊆ D`. -/
theorem ClosedConeField.exists_local_between [LocallyCompactSpace M] (C : ClosedConeField E M) (Ω : OpenConeField E M)
    (hCΩ : C.carrier ⊆ Ω.carrier) (y : M) :
    ∃ W : Set M, IsOpen W ∧ y ∈ W ∧ ∀ O : Set M, IsOpen O → O ⊆ W → ∃ (G : OpenConeField E M) (D : ClosedConeField E M),
      C.carrier ⊆ G.carrier ∧ G.carrier ⊆ D.carrier ∧ (∀ p : TangentBundle 𝓘(ℝ, E) M, p.1 ∉ closure O → p ∈ G.carrier) ∧
      (∀ p : TangentBundle 𝓘(ℝ, E) M, p.1 ∈ O → p ∈ D.carrier → p ∈ Ω.carrier) ∧
      (IsRegularCone (coneAt C.carrier y) → ∀ z ∈ O, IsRegularCone (coneAt D.carrier z)) := by
  rcases C.full_or_regular y with hfull | hreg
  · -- a singular point: `Ω` is full near it
    have h0 : (⟨y, 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ Ω.carrier := hCΩ (eq_univ_iff_forall.1 hfull 0)
    obtain ⟨W, hW, hWo, hyW⟩ := mem_nhds_iff.1 (Ω.eventually_full h0)
    refine ⟨W, hWo, hyW, fun O _ hOW ↦ ⟨.full E M, .top E M, subset_univ _, Subset.rfl, fun _ _ ↦ trivial,
      fun p hp _ ↦ eq_univ_iff_forall.1 (hW (hOW hp)) p.2, fun hr ↦ ?_⟩⟩
    exact absurd (eq_univ_iff_forall.1 hfull 0) hr.zero_notMem
  · obtain ⟨L, p₀, hLf, hp₀L, hLp, N, hN, hNs, hNp⟩ := C.exists_forms Ω hCΩ hreg
    obtain ⟨F, hF, hFc, hFN⟩ := exists_mem_nhds_isClosed_subset hN
    refine ⟨interior F, isOpen_interior, mem_interior_iff_mem_nhds.2 hF, fun O hO hOW ↦ ?_⟩
    have hcl : closure O ⊆ N := (closure_minimal (hOW.trans interior_subset) hFc).trans hFN
    have hON : O ⊆ N := subset_closure.trans hcl
    refine ⟨.piece y hLf isClosed_closure (hcl.trans hNs), .piece y hLp hO (hON.trans hNs),
      fun p hp hpO ↦ (hNp p (hcl hpO)).1 hp, fun p hp hpO ↦ ?_, fun p hp hpO ↦ absurd hpO hp,
      fun p hpO hp ↦ (hNp p (hON hpO)).2 (hp hpO).1 (hp hpO).2, fun _ z hz ↦ ClosedConeField.piece_isRegular hLp hO _ hz⟩
    have h1 := hp (subset_closure hpO)
    refine ⟨fun h0 ↦ ?_, fun l hl ↦ (h1 l hl).le⟩
    have h2 := h1 p₀ hp₀L
    rw [(chartCoord_eq_zero (hNs (hON hpO))).2 h0, map_zero] at h2
    exact lt_irrefl _ h2

/-- **Bernard–Suhr, Lemma 2.8**: between a closed cone field `C` and an open one `Ω` around it there is an open cone field `Ω'`
with `C ⊆ Ω' ⊆ hull Ω' ⊆ Ω`. If no cone of `C` is full, no cone of `hull Ω'` is. -/
theorem ClosedConeField.exists_open_between [ParacompactSpace M] (C : ClosedConeField E M) (Ω : OpenConeField E M)
    (hCΩ : C.carrier ⊆ Ω.carrier) : ∃ Ω' : OpenConeField E M, C.carrier ⊆ Ω'.carrier ∧
      (ClosedConeField.hull Ω'.carrier).carrier ⊆ Ω.carrier ∧
      ((∀ x, IsRegularCone (coneAt C.carrier x)) →
        ∀ x, IsRegularCone (coneAt (ClosedConeField.hull Ω'.carrier).carrier x)) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  choose W hWo hyW hW using C.exists_local_between Ω hCΩ
  obtain ⟨v, hvo, hvc, hvf, hvW⟩ := precise_refinement W hWo (iUnion_eq_univ_iff.2 fun y ↦ ⟨y, hyW y⟩)
  choose G D hCG hGD hGfull hDΩ hDreg using fun y ↦ hW y (v y) (hvo y) (hvW y)
  set Ω' := OpenConeField.iInterOn G (fun y ↦ closure (v y)) hvf.closure hGfull with hΩ'
  have hhull : ∀ y, (ClosedConeField.hull Ω'.carrier).carrier ⊆ (D y).carrier := fun y ↦
    ClosedConeField.hull_subset fun p hp ↦ hGD y (hp y)
  refine ⟨Ω', fun p hp y ↦ hCG y hp, fun p hp ↦ ?_, fun hreg x ↦ ?_⟩
  · obtain ⟨y, hy⟩ := iUnion_eq_univ_iff.1 hvc p.1
    exact hDΩ y p hy (hhull y hp)
  · obtain ⟨y, hy⟩ := iUnion_eq_univ_iff.1 hvc x
    exact (hDreg y (hreg y) x hy).mono fun _ hw ↦ hhull y hw

end Causal
