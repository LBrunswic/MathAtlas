import GX.BBS.HSPhotonGlobal
import GX.Topology.CompactOneManifold

/-!
# The circles of photons are circles: the input of DEC-295 is a theorem

Target `T-bbs-compact-one-manifold` (`roadmap/roadmap.toml`; research, stream bbs). `papers/bbs/legacy/labeled/colI_v1.tex` l.1866–1873. No ledger
label. GX/Topology/CompactOneManifold.lean proves that a compact connected Hausdorff space every point of which has an open neighbourhood
homeomorphic to `ℝ` is homeomorphic to `Circle`. This file puts it in the form of `GX.CompactOneManifoldInput` (GX/BBS/HSPhotonGlobal.lean), the
named cited input of DEC-295, and applies it to the photons of a singular HS-surface.

> The set of photons, denoted $\mathcal{P}(\Sigma)$, […] is the disjoint union of a finite number of isolated points […] and of a compact embedded
> one dimensional manifold, *i.e.* a finite union of circles. (l.1869–1873)

## Main declarations (all proved, 0 `sorry`, no axiom beyond the standard ones)

* `compactOneManifoldInput : CompactOneManifoldInput.{u}`, for every universe `u`. A theorem with the hypothesis `hI : CompactOneManifoldInput.{u}`
  is applied to it.
* `circle_instance`: `Circle` satisfies the hypotheses of `nonempty_homeomorph_circle`.
* `nonisolatedComponents_circle`: for a singular HS-surface on a compact space, no singular photon of which has degree `≥ 4`, every component
  of the non-isolated photons is homeomorphic to `Circle`; no cited input.
* `degree_needed`: that condition on the degrees cannot be dropped: for all `b`, `c`, the suspension of some circle of type `.lightlike b c 4`
  has a component of the non-isolated photons, through `p̄`, not homeomorphic to `Circle`. By `not_circle_of_three_arcs`: a set that contains
  three arcs from a point, any two of which have no other common point, is not homeomorphic to `Circle`.

## Hypothesis checklist

| roadmap | here |
|---|---|
| `GX.CompactOneManifoldInput.{u}` for every universe `u` | ✓ `compactOneManifoldInput.{u}` |
| instance `Circle` | ✓ `circle_instance` |
| a singular HS-surface on a compact space | ✓ carried |
| « every component is homeomorphic to Circle » | ⚠ strengthened: no singular photon of degree `≥ 4`, as in `GX.IsSingularHSSurface.photonPart_global`; not droppable (`degree_needed`). The paper has it: « causal » (l.1116, l.1862) |

## SCOPE (disclosed)

* **(a)** The circles are topological: no regularity, no projective structure. That they are finitely many, and the isolated photons, are in
  `GX.IsSingularHSSurface.photonPart_global_topology`.
* **(b)** The theorems of the library that have `CompactOneManifoldInput` as a hypothesis are not restated here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology Function


universe u

namespace GX.CompactOneManifold

/-! ## The input of DEC-295, and the circles of photons -/

/-- **The classification, in the form of `GX.CompactOneManifoldInput`** (DEC-295), in every universe. -/
theorem compactOneManifoldInput : CompactOneManifoldInput.{u} := fun _ _ _ _ _ h =>
  nonempty_homeomorph_circle (hasLines_of_charts h)

/-- **Instance**: `Circle` satisfies the hypotheses of `nonempty_homeomorph_circle`. -/
theorem circle_instance : T2Space Circle ∧ CompactSpace Circle ∧ ConnectedSpace Circle ∧ HasLines Circle :=
  ⟨inferInstance, inferInstance, inferInstance, hasLines_of_charts circle_locally_real.2.2.2⟩

/-- **The circles of photons**: on a compact space, for a singular HS-surface without singular photon of degree `≥ 4`, every component of
the non-isolated photons is homeomorphic to `Circle`. -/
theorem nonisolatedComponents_circle {M : Type u} [TopologicalSpace M] [CompactSpace M] {A : SingularHSStructure M}
    (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) :
    ∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle) := fun Z hZ =>
  ((hA.photonPart_global hhd compactOneManifoldInput).2.2.2.2.2.2 Z hZ).2.2

/-- A subset that contains three arcs from `p`, any two of which meet at `p` only, is not homeomorphic to `Circle`. -/
theorem not_circle_of_three_arcs {Y : Type*} [TopologicalSpace Y] {K : Set Y} {p : Y} {a : Fin 3 → Ico (0 : ℝ) 1 → Y}
    (hc : ∀ i, Continuous (a i)) (hi : ∀ i, Injective (a i)) (h0 : ∀ i, a i ⟨0, le_rfl, one_pos⟩ = p) (hK : ∀ i v, a i v ∈ K)
    (hd : ∀ i j v w, a i v = a j w → 0 < (v : ℝ) → 0 < (w : ℝ) → i = j) : ¬ Nonempty (K ≃ₜ Circle) := by
  rintro ⟨e⟩
  have hX : HasLines K := fun x => by
    obtain ⟨g, hg, h⟩ := circle_instance.2.2.2 (e x)
    exact ⟨e.symm ∘ g, e.symm.isOpenEmbedding.comp hg, by simp [h]⟩
  let q : ℝ → Ico (0 : ℝ) 1 := fun t => ⟨|t| / (1 + |t|), by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have hq : Continuous q := Continuous.subtype_mk
    (continuous_abs.div (by fun_prop) fun t => by positivity) _
  have hq0 : q 0 = ⟨0, le_rfl, one_pos⟩ := Subtype.ext (by simp [q])
  have hqpos : ∀ t, t ≠ 0 → 0 < (q t : ℝ) := fun t ht => by
    have := abs_pos.2 ht
    show 0 < |t| / (1 + |t|)
    positivity
  have hqi : ∀ s t, q s = q t → |s| = |t| := fun s t h => by
    have h : |s| / (1 + |s|) = |t| / (1 + |t|) := congrArg Subtype.val h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    linarith
  let b : Fin 3 → Ico (0 : ℝ) 1 → K := fun i v => ⟨a i v, hK i v⟩
  have hb : ∀ i, Continuous (b i) := fun i => (hc i).subtype_mk _
  let φ : ℝ → K := fun t => if t ≤ 0 then b 0 (q t) else b 1 (q t)
  have hφ : Continuous φ := by
    refine Continuous.if_le ((hb 0).comp hq) ((hb 1).comp hq) continuous_id continuous_const ?_
    rintro t rfl
    exact Subtype.ext (by show a 0 (q 0) = a 1 (q 0); rw [hq0, h0, h0])
  have hφi : Injective φ := by
    intro s t hst
    simp only [φ] at hst
    split_ifs at hst with h1 h2 h2
    · have := hqi s t (hi 0 (congrArg Subtype.val hst))
      rwa [abs_of_nonpos h1, abs_of_nonpos h2, neg_inj] at this
    · have hs : a 0 (q s) = a 1 (q t) := congrArg Subtype.val hst
      have ht := hqpos t (not_le.1 h2).ne'
      rcases eq_or_ne s 0 with rfl | hs0
      · rw [hq0, h0, ← h0 1] at hs
        exact absurd (congrArg Subtype.val (hi 1 hs)) ht.ne
      · exact absurd (hd 0 1 _ _ hs (hqpos s hs0) ht) (by decide)
    · have hs : a 1 (q s) = a 0 (q t) := congrArg Subtype.val hst
      have ht := hqpos s (not_le.1 h1).ne'
      rcases eq_or_ne t 0 with rfl | hs0
      · rw [hq0, h0, ← h0 1] at hs
        exact absurd (congrArg Subtype.val (hi 1 hs)) ht.ne'
      · exact absurd (hd 1 0 _ _ hs ht (hqpos t hs0)) (by decide)
    · have := hqi s t (hi 1 (congrArg Subtype.val hst))
      rwa [abs_of_pos (not_le.1 h1), abs_of_pos (not_le.1 h2)] at this
  have ho := (isOpenEmbedding_of_injective hX hφ hφi).isOpen_range
  have h2 : φ 0 = b 2 (q 0) := Subtype.ext (by
    simp only [φ, le_refl, if_true]
    show a 0 (q 0) = a 2 (q 0)
    rw [hq0, h0, h0])
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), b 2 (q t) ∈ range φ ∧ t ≠ 0 :=
    ((((hb 2).comp hq).continuousAt.eventually (ho.mem_nhds ⟨0, h2⟩)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, ⟨s, hs⟩, ht⟩ := hev.exists
  have ht' := hqpos t ht
  have key : ∀ i, i ≠ 2 → a i (q s) = a 2 (q t) → False := fun i hi2 h => by
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [hq0, h0, ← h0 2] at h
      exact ht'.ne (congrArg Subtype.val (hi 2 h))
    · exact hi2 (hd i 2 _ _ h (hqpos s hs0) ht')
  simp only [φ] at hs
  split_ifs at hs with h1
  · exact key 0 (by decide) (congrArg Subtype.val hs)
  · exact key 1 (by decide) (congrArg Subtype.val hs)

/-- **The hypothesis on the degrees of `nonisolatedComponents_circle` cannot be dropped**: for all `b`, `c`, the suspension of some circle
of type `.lightlike b c 4` is a compact singular HS-surface with a component of the non-isolated photons, through `p̄`, that is not
homeomorphic to `Circle`. -/
theorem degree_needed (b c : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.lightlike b c 4) ∧ CompactSpace (BiSusp L) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      ∃ Z ∈ nonisolatedComponents Δ.suspStructure.photonPart, @BiSusp.north L C.nonempty ∈ Z ∧ ¬ Nonempty (Z ≃ₜ Circle) := by
  obtain ⟨L, _, C, Δ, hC, hq, hn, hni⟩ := exists_lightlike_photon_arcs b c 2 (by norm_num)
  replace hC : C.HasType (.lightlike b c 4) := by simpa using hC
  haveI := C.nonempty
  haveI : T2Space (BiSusp L) := C.t2Space_susp
  haveI : CompactSpace L := (Classical.choice C.isCircle).symm.compactSpace
  obtain ⟨δ, ε, σ, -, -, -, -, -, -, -, hA, hN, -, -, hF⟩ := Δ.photon_arcs hq
  set P := Δ.suspStructure.photonPart
  have hNi : BiSusp.north L ∈ P \ isolatedPts P := ⟨hN, fun h => by
    obtain ⟨U, hU, hU'⟩ := h.2
    obtain ⟨y, hy, hne⟩ := hni U hU
    rw [hU'] at hy
    exact hne hy⟩
  refine ⟨L, inferInstance, C, Δ, hC, ?_, Δ.isSingularHSSurface, _, ⟨_, hNi, rfl⟩, mem_connectedComponentIn hNi, ?_⟩
  · infer_instance
  obtain ⟨z, hz⟩ : ∃ z : Fin 3 → ℝ, Injective z ∧ ∀ i, z i ∈ {z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0} := by
    have hfin := Set.finite_of_ncard_ne_zero (s := {z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0}) (by omega)
    haveI := hfin.fintype
    have hcard : Fintype.card (Fin 3) ≤ Fintype.card {z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0} := by
      rw [← Nat.card_eq_fintype_card (α := {z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0}), Nat.card_coe_set_eq, hn]
      simp
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
    exact ⟨fun i => f i, Subtype.val_injective.comp f.injective, fun i => (f i).2⟩
  let a : Fin 3 → Ico (0 : ℝ) 1 → BiSusp L := fun i v => Δ.photonArc (z i) (σ (z i)) ε v
  have ha : ∀ i, IsEmbedding (a i) := fun i => (hA _ (hz.2 i).2).2.1
  have h0 : ∀ i, a i ⟨0, le_rfl, one_pos⟩ = BiSusp.north L := fun i => (hA _ (hz.2 i).2).2.2.1
  have hP : ∀ i v, a i v ∈ P := fun i v => by
    rcases v.2.1.eq_or_lt with h | h
    · have : v = ⟨0, le_rfl, one_pos⟩ := Subtype.ext h.symm
      rw [this, h0]; exact hN
    · exact ((hA _ (hz.2 i).2).2.2.2 v ⟨h, v.2.2.le⟩).1
  have hS : ∀ i, range (a i) ⊆ P \ isolatedPts P := by
    rintro i _ ⟨v, rfl⟩
    refine ⟨hP i v, fun h => ?_⟩
    obtain ⟨U, hU, hU'⟩ := h.2
    have h1 : ∀ᶠ w in 𝓝 v, w = v := by
      filter_upwards [(ha i).continuous.continuousAt.preimage_mem_nhds hU] with w hw
      have : a i w ∈ U ∩ P := ⟨hw, hP i w⟩
      rw [hU'] at this
      exact (ha i).injective this
    obtain ⟨s, hs, hsv⟩ := mem_nhds_subtype _ _ _ |>.1 h1
    have h2 : s ∩ Iio 1 ∈ 𝓝 (v : ℝ) := inter_mem hs (Iio_mem_nhds v.2.2)
    obtain ⟨w, hw, hvw⟩ := (𝓝[>] (v : ℝ)).nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds h2) self_mem_nhdsWithin)
    have := hsv (a := ⟨w, v.2.1.trans (le_of_lt hvw), hw.2⟩) hw.1
    exact (ne_of_gt hvw) (congrArg Subtype.val this)
  haveI : PreconnectedSpace (Ico (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ico
  refine not_circle_of_three_arcs (a := a) (fun i => (ha i).continuous) (fun i => (ha i).injective) h0
    (fun i v => (isPreconnected_range (ha i).continuous).subset_connectedComponentIn
      ⟨_, h0 i⟩ (hS i) (mem_range_self v)) fun i j v w h hv hw => hz.1 ?_
  exact hF _ _ (hz.2 i).1 (hz.2 j).1 (hz.2 i).2 (hz.2 j).2 v ⟨hv, v.2.2.le⟩ w ⟨hw, w.2.2.le⟩ h

end GX.CompactOneManifold
