import Causal.CBG.CausalConvex
import Causal.CauchySliceCausal
import Causal.CurvesExtendSecondCountable

/-!
# Points whose causal slabs over a Cauchy surface lie in a given open set

Target T-loc-vacuum-geometry (`programme/roadmap.toml`). No label is marked. Model-free: a causality `C` on `M` and a
Cauchy surface `S`. It is the tool that turns morphisms near each point of `S` into one morphism near `S`
(`VacuumGeometry/FirstJet`).

* `slabsIn C S O`: the points `y` with `J⁺(S) ∩ J⁻(y) ⊆ O` and `J⁻(S) ∩ J⁺(y) ⊆ O`: every causal curve between `y` and `S`
  stays in `O`.
* `isOpen_slabsIn`: it is open, for `O` open, when `≤` is closed, the slabs are compact and `M` is tarentin.
* `causallyConvexIn_iUnion_slabsIn`: the union of these sets, over a family of `O`, is causally convex. So it is globally
  hyperbolic with Cauchy surface `S`, when the family covers `S`.
* `exists_isPreconnected_of_mem_slabsIn`: a point of two of these sets is joined to `S` inside both `O`'s.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `S` a Cauchy surface | used through `S` acausal, `M = J⁺(S) ∪ J⁻(S)`, and compact slabs, each a hypothesis |
| `M` globally hyperbolic | causal, `≤` closed, tarentin, causally arc-connected: each a hypothesis of the lemmas that use it |

## SCOPE (disclosed)

* No metric. By hand: the set is contained in the domain of dependence of `S ∩ O`. The two are not compared in Lean.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter

namespace Causal.Causality

universe u v

variable {M : Type u} [TopologicalSpace M] {C : Causality M} {S O O' : Set M}

/-- **The points whose causal slabs over `S` lie in `O`.** -/
def slabsIn (C : Causality M) (S O : Set M) : Set M :=
  {y | C.Jplus ⊤ S ∩ C.Jminus ⊤ {y} ⊆ O ∧ C.Jminus ⊤ S ∩ C.Jplus ⊤ {y} ⊆ O}

/-- One half of `isOpen_slabsIn`, for a closed relation `r` with compact slabs `T ∩ r⁻(y)`. -/
private theorem isOpen_setOf_slab_subset {r : M → M → Prop} (hr : IsClosed {z : M × M | r z.1 z.2}) {T : Set M}
    (hK : ∀ y, IsCompact (T ∩ {z | r z y})) (hn : ∀ y, ∃ y', {z | ∀ w, r w z → r w y'} ∈ 𝓝 y) (hO : IsOpen O) :
    IsOpen {y | T ∩ {z | r z y} ⊆ O} := by
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  obtain ⟨y', hy'⟩ := hn y
  have hKc : IsCompact ((T ∩ {z | r z y'}) \ O) := (hK y').diff hO
  haveI := isCompact_iff_compactSpace.1 hKc
  -- the points `z` near `y` with a point of the compact set below them form a closed set
  have h1 : IsClosed {q : ((T ∩ {z | r z y'}) \ O : Set M) × M | r q.1.1 q.2} :=
    hr.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have h2 := isClosedMap_snd_of_compactSpace _ h1
  have h3 : y ∉ Prod.snd '' {q : ((T ∩ {z | r z y'}) \ O : Set M) × M | r q.1.1 q.2} := by
    rintro ⟨⟨w, z⟩, hw, rfl⟩
    exact w.2.2 (hy ⟨w.2.1.1, hw⟩)
  filter_upwards [hy', h2.isOpen_compl.mem_nhds h3] with z hz hz' w hw
  by_contra hwO
  exact hz' ⟨(⟨w, ⟨hw.1, hz w hw.2⟩, hwO⟩, z), hw.2, rfl⟩

/-- **`slabsIn C S O` is open** for `O` open: `≤` is closed, the slabs `J^±(S) ∩ J^∓(y)` are compact, and `M` is tarentin:
every point is in the interior of a diamond. -/
theorem isOpen_slabsIn (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) (hT : C.Tarentin)
    (hK : ∀ y, IsCompact (C.Jplus ⊤ S ∩ C.Jminus ⊤ {y})) (hK' : ∀ y, IsCompact (C.Jminus ⊤ S ∩ C.Jplus ⊤ {y}))
    (hO : IsOpen O) : IsOpen (C.slabsIn S O) := by
  have hm : ∀ y, C.Jminus ⊤ {y} = {z | C.le ⊤ z y} := fun y ↦ by ext z; simp [Precausality.Jminus]
  have hp : ∀ y, C.Jplus ⊤ {y} = {z | C.le ⊤ y z} := fun y ↦ by ext z; simp [Precausality.Jplus]
  simp only [hm] at hK
  simp only [hp] at hK'
  have h1 := isOpen_setOf_slab_subset (r := C.le ⊤) hle hK (fun y ↦ by
    obtain ⟨p, -, q, -, h⟩ := hT y univ univ_mem
    exact ⟨q, mem_of_superset (isOpen_openDiamond.mem_nhds h)
      fun z hz w hw ↦ C.le_trans hw (mem_diamond.1 (openDiamond_subset_diamond hz)).2⟩) hO
  have h2 := isOpen_setOf_slab_subset (r := fun a b ↦ C.le ⊤ b a)
    (hle.preimage (continuous_snd.prodMk continuous_fst)) hK' (fun y ↦ by
    obtain ⟨p, -, q, -, h⟩ := hT y univ univ_mem
    exact ⟨p, mem_of_superset (isOpen_openDiamond.mem_nhds h)
      fun z hz w hw ↦ C.le_trans (mem_diamond.1 (openDiamond_subset_diamond hz)).1 hw⟩) hO
  simp only [slabsIn, hm, hp]
  exact h1.inter h2

theorem slabsIn_subset (hS : ∀ y, y ∈ C.Jplus ⊤ S ∪ C.Jminus ⊤ S) : C.slabsIn S O ⊆ O := fun y hy ↦ by
  rcases hS y with h | h
  · exact hy.1 ⟨h, y, rfl, C.le_refl trivial⟩
  · exact hy.2 ⟨h, y, rfl, C.le_refl trivial⟩

/-- A point of `S ∩ O` is in `slabsIn C S O`, `S` being acausal. -/
theorem mem_slabsIn (hcaus : C.IsCausal) (hac : C.IsAcausal S) {y : M} (hy : y ∈ S) (hyO : y ∈ O) :
    y ∈ C.slabsIn S O := by
  constructor
  · rintro z ⟨⟨s, hs, hsz⟩, _, rfl, hzy⟩
    obtain rfl := hac s hs _ hy (C.le_trans hsz hzy)
    rwa [hcaus hzy hsz]
  · rintro z ⟨⟨s, hs, hzs⟩, _, rfl, hyz⟩
    obtain rfl := hac _ hy s hs (C.le_trans hyz hzs)
    rwa [hcaus hzs hyz]

/-- **The union of the sets `slabsIn C S (O i)` is causally convex.** -/
theorem causallyConvexIn_iUnion_slabsIn (hcaus : C.IsCausal) (hac : C.IsAcausal S)
    (hS : ∀ y, y ∈ C.Jplus ⊤ S ∪ C.Jminus ⊤ S) {ι : Sort v} (O : ι → Set M) :
    C.CausallyConvexIn (⋃ i, C.slabsIn S (O i)) ⊤ := by
  refine ⟨fun _ _ ↦ trivial, fun p hp q hq b hb ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  obtain ⟨j, hj⟩ := mem_iUnion.1 hq
  obtain ⟨hpb, hbq⟩ := Causality.mem_diamond.1 hb
  rcases hS b with ⟨s, hs, hsb⟩ | ⟨s, hs, hbs⟩
  · refine mem_iUnion.2 ⟨j, fun z hz ↦ hj.1 ⟨hz.1, q, rfl, ?_⟩, ?_⟩
    · obtain ⟨_, rfl, h⟩ := hz.2
      exact C.le_trans h hbq
    · rintro z ⟨⟨s', hs', hzs'⟩, _, rfl, hbz⟩
      obtain rfl := hac s hs s' hs' (C.le_trans hsb (C.le_trans hbz hzs'))
      obtain rfl := hcaus hsb (C.le_trans hbz hzs')
      obtain rfl := hcaus hbz hzs'
      exact hj.1 ⟨⟨_, hs, C.le_refl trivial⟩, q, rfl, hbq⟩
  · refine mem_iUnion.2 ⟨i, ?_, fun z hz ↦ hi.2 ⟨hz.1, p, rfl, ?_⟩⟩
    · rintro z ⟨⟨s', hs', hs'z⟩, _, rfl, hzb⟩
      obtain rfl := hac s' hs' s hs (C.le_trans hs'z (C.le_trans hzb hbs))
      obtain rfl := hcaus (C.le_trans hs'z hzb) hbs
      obtain rfl := hcaus hs'z hzb
      exact hi.2 ⟨⟨_, hs, C.le_refl trivial⟩, p, rfl, hpb⟩
    · obtain ⟨_, rfl, h⟩ := hz.2
      exact C.le_trans hpb h

/-- **A point of `slabsIn C S O ∩ slabsIn C S O'` is joined to `S` by a connected set inside `O ∩ O'`**, a causal curve. -/
theorem exists_isPreconnected_of_mem_slabsIn (hC : C.CausallyArcConnected)
    (hS : ∀ y, y ∈ C.Jplus ⊤ S ∪ C.Jminus ⊤ S) {y : M} (hy : y ∈ C.slabsIn S O) (hy' : y ∈ C.slabsIn S O') :
    ∃ p ∈ S, ∃ A : Set M, IsPreconnected A ∧ p ∈ A ∧ y ∈ A ∧ A ⊆ O ∩ O' := by
  have key : ∀ a b : M, C.le ⊤ a b → ∃ A : Set M, IsPreconnected A ∧ a ∈ A ∧ b ∈ A ∧
      ∀ z ∈ A, C.le ⊤ a z ∧ C.le ⊤ z b := fun a b hab ↦ by
    obtain ⟨c, hc, h0, h1⟩ := (hC ⊤ le_rfl a b).1.1 hab
    have hle : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → C.le ⊤ (c s) (c t) := fun s hs t ht h ↦
      hc.le_of_le hs.1 h ht.2
    refine ⟨c '' Icc 0 1, isPreconnected_Icc.image _ (CurveOn.continuousOn C.isRelFamily_le hc),
      ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨h0 ▸ hle 0 ⟨le_rfl, zero_le_one⟩ t ht ht.1, h1 ▸ hle t ht 1 ⟨zero_le_one, le_rfl⟩ ht.2⟩
  rcases hS y with ⟨p, hp, h⟩ | ⟨p, hp, h⟩
  · obtain ⟨A, hA, hpA, hyA, hz⟩ := key p y h
    exact ⟨p, hp, A, hA, hpA, hyA, fun z hzA ↦
      ⟨hy.1 ⟨⟨p, hp, (hz z hzA).1⟩, y, rfl, (hz z hzA).2⟩, hy'.1 ⟨⟨p, hp, (hz z hzA).1⟩, y, rfl, (hz z hzA).2⟩⟩⟩
  · obtain ⟨A, hA, hyA, hpA, hz⟩ := key y p h
    exact ⟨p, hp, A, hA, hpA, hyA, fun z hzA ↦
      ⟨hy.2 ⟨⟨p, hp, (hz z hzA).2⟩, y, rfl, (hz z hzA).1⟩, hy'.2 ⟨⟨p, hp, (hz z hzA).2⟩, y, rfl, (hz z hzA).1⟩⟩⟩

end Causal.Causality
