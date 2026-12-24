import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Closed and open cone fields on a C¹ manifold

Target `T-cone-causality`, layer « cone field causality », between the topological spacetimes of ETT and
the Lorentzian metrics. No label of ETT is certified. Source: P. Bernard, S. Suhr, *Lyapounov functions
of closed cone fields*, arXiv 1512.08410, § 1, Definitions 1.1–1.3.

> We say the C ⊂ E is a closed cone if it is a convex cone which is either singular or regular and if
> C ∪ {0} is a closed subset of E.

> We say the C ⊂ TM is a closed cone field if it is a cone field such that C ∪ T⁰M (the zero section) is
> a closed subset of TM and such that C(x) is a closed cone for each x.

* `IsCone`, `IsRegularCone`: convex cones of a topological vector space; regular when a continuous linear
  form is positive on them. The empty set is regular.
* `ClosedConeField E M`, `OpenConeField E M`: subsets of `T M`, `M` a `C¹` manifold modelled on `E`.
* `ClosedConeField.sInf`: an intersection of closed cone fields is one; `ClosedConeField.top`: the full
  cones; `ClosedConeField.hull S`: the closed hull of a subset of `T M` (Definition 1.3).
* `ClosedConeField.fibre_eq_univ_of_mem_closure`, `hull_fibre_eq_univ`: a closed cone field has the full
  cone at `x` as soon as its closure contains two opposite non-zero vectors at `x`. So the hull of an open
  half space is the whole space in dimension at least 2 (`hull_fibre_eq_univ_of_halfSpace`), and the hull at `x`
  reads the cones at the points near `x`, not those at `x` only.
* `ConePair`: the datum, an open cone field inside a closed one; `ConePair.ofOpen`: with the hull.
* `reverse`: time reversal; `pullback`: along a `C¹` immersion.

## Hypothesis checklist

| Bernard–Suhr | here |
|---|---|
| `M` with a complete Riemannian metric | ⚠ weakened: a `C¹` manifold without boundary, no metric |
| finite dimension | ⚠ weakened: `E` a normed space (used later, for the limits of curves) |
| regular: not empty and contained in an open half-space | ✓ a continuous linear form positive on the cone; the empty cone, « degenerate » in the source, is counted as regular (as in the note after Definition 1.1) |

## SCOPE (disclosed)

* « The closed hull of an open half space is the full space » (Bernard–Suhr, after Definition 1.1) needs
  dimension at least 2: in dimension 1 the open half line is a closed cone in the sense of Definition 1.1, so it is
  its own hull. Nothing in the source depends on it.
* A cone field invariant under a group is not descended to the quotient here. Along a covering the pair of the quotient
  is known by its pullback (`Cone.Pullback`).
* No Lorentzian metric.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v w

/-! ### Cones of a vector space -/

section Cone

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

omit [TopologicalSpace V] in
/-- A convex cone: stable by positive multiples and by sums. It may be empty and need not contain `0`. -/
structure IsCone (C : Set V) : Prop where
  smul : ∀ ⦃k : ℝ⦄ ⦃v : V⦄, 0 < k → v ∈ C → k • v ∈ C
  add : ∀ ⦃v w : V⦄, v ∈ C → w ∈ C → v + w ∈ C

/-- A regular cone: a continuous linear form is positive on it. The empty cone is regular, and a regular
cone does not contain `0`. -/
def IsRegularCone (C : Set V) : Prop := ∃ p : V →L[ℝ] ℝ, ∀ v ∈ C, 0 < p v

omit [TopologicalSpace V] in
theorem IsCone.convex {C : Set V} (h : IsCone C) : Convex ℝ C := by
  intro v hv w hw a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simpa using hw
  rcases hb.eq_or_lt with rfl | hb
  · obtain rfl : a = 1 := by linarith
    simpa using hv
  exact h.add (h.smul ha hv) (h.smul hb hw)

omit [TopologicalSpace V] in
theorem isCone_univ : IsCone (univ : Set V) := ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

omit [TopologicalSpace V] in
/-- A cone with the origin added is a cone. -/
theorem IsCone.union_zero {C : Set V} (h : IsCone C) : IsCone (C ∪ {0}) where
  smul := by
    rintro k v hk (hv | rfl)
    exacts [Or.inl (h.smul hk hv), Or.inr (smul_zero k)]
  add := by
    rintro v w (hv | rfl) (hw | rfl)
    exacts [Or.inl (h.add hv hw), Or.inl (by simpa using hv), Or.inl (by simpa using hw), Or.inr (add_zero _)]

theorem IsRegularCone.zero_notMem {C : Set V} (h : IsRegularCone C) : (0 : V) ∉ C := fun h0 ↦ by
  obtain ⟨p, hp⟩ := h
  simpa using hp 0 h0

theorem isRegularCone_empty : IsRegularCone (∅ : Set V) := ⟨0, fun _ h ↦ h.elim⟩

theorem IsRegularCone.mono {C D : Set V} (h : IsRegularCone D) (hCD : C ⊆ D) : IsRegularCone C :=
  h.imp fun _ hp v hv ↦ hp v (hCD hv)

end Cone

/-! ### Cone fields -/

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : Type v) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The zero section of `T M`, as a set. -/
def zeroVec : Set (TangentBundle 𝓘(ℝ, E) M) := {p | p.2 = 0}

variable {E M} in
omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The fibre at `x` of a subset of `T M`. -/
def coneAt (S : Set (TangentBundle 𝓘(ℝ, E) M)) (x : M) : Set (TangentSpace 𝓘(ℝ, E) x) := {v | ⟨x, v⟩ ∈ S}

/-- **A closed cone field** (Bernard–Suhr, Definition 1.2): a subset of `T M`, closed with the zero section,
whose fibres are convex cones, each regular (perhaps empty) or the whole tangent space. -/
@[ext]
structure ClosedConeField where
  /-- The vectors of the field. -/
  carrier : Set (TangentBundle 𝓘(ℝ, E) M)
  isCone : ∀ x : M, IsCone (coneAt carrier x)
  full_or_regular : ∀ x : M, coneAt carrier x = univ ∨ IsRegularCone (coneAt carrier x)
  isClosed : IsClosed (carrier ∪ zeroVec E M)

/-- **An open cone field** (Bernard–Suhr, Definition 1.2): an open subset of `T M` whose fibres are convex
cones, perhaps empty. -/
@[ext]
structure OpenConeField where
  /-- The vectors of the field. -/
  carrier : Set (TangentBundle 𝓘(ℝ, E) M)
  isCone : ∀ x : M, IsCone (coneAt carrier x)
  isOpen : IsOpen carrier

variable {E M}

namespace ClosedConeField

/-- The vectors of the field and the zero vectors: the velocities allowed to a causal curve. -/
def withZero (C : ClosedConeField E M) : Set (TangentBundle 𝓘(ℝ, E) M) := C.carrier ∪ zeroVec E M

variable (E M) in
/-- The full cones: every vector is causal. -/
def top : ClosedConeField E M where
  carrier := univ
  isCone _ := isCone_univ
  full_or_regular _ := Or.inl rfl
  isClosed := by rw [univ_union]; exact isClosed_univ

/-- **An intersection of closed cone fields is a closed cone field**; the empty intersection is `top`. -/
def sInf (𝒮 : Set (ClosedConeField E M)) : ClosedConeField E M where
  carrier := {p | ∀ C ∈ 𝒮, p ∈ C.carrier}
  isCone x := ⟨fun _ _ hk hv C hC ↦ (C.isCone x).smul hk (hv C hC),
    fun _ _ hv hw C hC ↦ (C.isCone x).add (hv C hC) (hw C hC)⟩
  full_or_regular x := by
    by_cases h : ∃ C ∈ 𝒮, IsRegularCone (coneAt C.carrier x)
    · obtain ⟨C, hC, h⟩ := h
      exact Or.inr (h.mono fun v hv ↦ hv C hC)
    · refine Or.inl (eq_univ_of_forall fun v C hC ↦ ?_)
      rcases C.full_or_regular x with h' | h'
      · exact eq_univ_iff_forall.1 h' v
      · exact absurd ⟨C, hC, h'⟩ h
  isClosed := by
    have : {p : TangentBundle 𝓘(ℝ, E) M | ∀ C ∈ 𝒮, p ∈ C.carrier} ∪ zeroVec E M =
        ⋂ C ∈ 𝒮, (C.carrier ∪ zeroVec E M) := by
      ext p
      simp only [mem_union, mem_setOf_eq, mem_iInter]
      exact ⟨fun h C hC ↦ h.imp_left fun h ↦ h C hC, fun h ↦ or_iff_not_imp_right.2 fun hp C hC ↦
        (h C hC).resolve_right hp⟩
    rw [this]
    exact isClosed_biInter fun C _ ↦ C.isClosed

/-- **The closed hull** of a set of tangent vectors (Bernard–Suhr, Definition 1.3): the smallest closed
cone field containing it. -/
def hull (S : Set (TangentBundle 𝓘(ℝ, E) M)) : ClosedConeField E M := sInf {C | S ⊆ C.carrier}

theorem subset_hull (S : Set (TangentBundle 𝓘(ℝ, E) M)) : S ⊆ (hull S).carrier := fun _ hp _ hC ↦ hC hp

/-- The hull is the smallest closed cone field containing `S`. -/
theorem hull_subset {S : Set (TangentBundle 𝓘(ℝ, E) M)} {C : ClosedConeField E M} (h : S ⊆ C.carrier) :
    (hull S).carrier ⊆ C.carrier := fun _ hp ↦ hp C h

theorem hull_mono {S T : Set (TangentBundle 𝓘(ℝ, E) M)} (h : S ⊆ T) :
    (hull S).carrier ⊆ (hull T).carrier := hull_subset (h.trans (subset_hull T))

theorem hull_carrier (C : ClosedConeField E M) : hull C.carrier = C :=
  ClosedConeField.ext (Subset.antisymm (hull_subset Subset.rfl) (subset_hull _))

/-- **A closed cone field whose closure contains two opposite non-zero vectors at `x` has the full cone at
`x`.** -/
theorem fibre_eq_univ_of_mem_closure (C : ClosedConeField E M) {x : M} {w : TangentSpace 𝓘(ℝ, E) x}
    (hw : w ≠ 0) (h : (⟨x, w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ closure C.carrier)
    (h' : (⟨x, -w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ closure C.carrier) : coneAt C.carrier x = univ := by
  have key : ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 →
      (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ closure C.carrier → v ∈ coneAt C.carrier x := fun v hv h ↦
    (closure_minimal subset_union_left C.isClosed h).resolve_right hv
  refine (C.full_or_regular x).resolve_right ?_
  rintro ⟨p, hp⟩
  have h1 := hp _ (key w hw h)
  have h2 := hp _ (key (-w) (neg_ne_zero.2 hw) h')
  rw [map_neg] at h2
  linarith

/-- The hull of `S` is the full cone at `x` when the closure of `S` in `T M` contains two opposite non-zero
vectors at `x`. The closure is taken in `T M`: the cones of `S` at the points near `x` count. -/
theorem hull_fibre_eq_univ {S : Set (TangentBundle 𝓘(ℝ, E) M)} {x : M} {w : TangentSpace 𝓘(ℝ, E) x}
    (hw : w ≠ 0) (h : (⟨x, w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ closure S)
    (h' : (⟨x, -w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ closure S) : coneAt (hull S).carrier x = univ :=
  (hull S).fibre_eq_univ_of_mem_closure hw (closure_mono (subset_hull S) h)
    (closure_mono (subset_hull S) h')

/-- **The hull of an open half space is the full space**, in dimension at least 2: `w ≠ 0` is a vector of the
bounding hyperplane. It is enough that `S` contains the half space at `x`. In dimension 1 there is no `w`, and
the open half line is a closed cone. -/
theorem hull_fibre_eq_univ_of_halfSpace {S : Set (TangentBundle 𝓘(ℝ, E) M)} {x : M}
    {p : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ} (hp : p ≠ 0) (h : ∀ v, 0 < p v → v ∈ coneAt S x)
    {w : TangentSpace 𝓘(ℝ, E) x} (hw : w ≠ 0) (hpw : p w = 0) : coneAt (hull S).carrier x = univ := by
  obtain ⟨u, hu⟩ : ∃ u, 0 < p u := by
    obtain ⟨u, hu⟩ : ∃ u, p u ≠ 0 := by
      by_contra h
      exact hp (ContinuousLinearMap.ext fun u ↦ not_not.1 fun hu ↦ h ⟨u, hu⟩)
    rcases hu.lt_or_gt with hu | hu
    exacts [⟨-u, by rw [map_neg]; linarith⟩, ⟨u, hu⟩]
  have key : ∀ v : TangentSpace 𝓘(ℝ, E) x, p v = 0 → (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ closure S := by
    intro v hv
    have hc : Continuous fun s : ℝ ↦ (⟨x, v + s • u⟩ : TangentBundle 𝓘(ℝ, E) M) :=
      (FiberBundle.continuous_totalSpaceMk E (TangentSpace 𝓘(ℝ, E)) x).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have ht : Filter.Tendsto (fun s : ℝ ↦ (⟨x, v + s • u⟩ : TangentBundle 𝓘(ℝ, E) M)) (𝓝[>] 0)
        (𝓝 ⟨x, v⟩) := by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact h _ (by rw [map_add, hv, map_smul, zero_add, smul_eq_mul]; exact mul_pos hs hu)
  exact hull_fibre_eq_univ hw (key w hpw) (key (-w) (by rw [map_neg, hpw, neg_zero]))

end ClosedConeField

variable (E M) in
/-- **A cone pair**: an open cone field inside a closed one. The curves of `≤` have their velocities in the
closed field or zero, those of `≪` in the open field. -/
@[ext]
structure ConePair where
  /-- The timelike vectors. -/
  timelike : OpenConeField E M
  /-- The causal vectors. -/
  causal : ClosedConeField E M
  subset : timelike.carrier ⊆ causal.carrier

namespace ConePair

/-- An open cone field with its closed hull. -/
def ofOpen (Ω : OpenConeField E M) : ConePair E M := ⟨Ω, .hull Ω.carrier, ClosedConeField.subset_hull _⟩

variable (E M) in
/-- The open cone field without vectors. -/
def _root_.Causal.OpenConeField.empty : OpenConeField E M where
  carrier := ∅
  isCone _ := ⟨fun _ _ _ h ↦ h.elim, fun _ _ h _ ↦ h.elim⟩
  isOpen := isOpen_empty

/-- A closed cone field without timelike vectors. -/
def ofClosed (C : ClosedConeField E M) : ConePair E M := ⟨.empty E M, C, empty_subset _⟩

/-- **The inclusion of the cones**, for both fields. -/
def Le (P Q : ConePair E M) : Prop :=
  P.timelike.carrier ⊆ Q.timelike.carrier ∧ P.causal.carrier ⊆ Q.causal.carrier

theorem Le.refl (P : ConePair E M) : P.Le P := ⟨Subset.rfl, Subset.rfl⟩

theorem Le.trans {P Q R : ConePair E M} (h : P.Le Q) (h' : Q.Le R) : P.Le R :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- The hull is monotone: an open field and its hull lie in every pair whose timelike field contains it. -/
theorem ofOpen_le {Ω : OpenConeField E M} {Q : ConePair E M} (h : Ω.carrier ⊆ Q.timelike.carrier) :
    (ofOpen Ω).Le Q := ⟨h, ClosedConeField.hull_subset (h.trans Q.subset)⟩

end ConePair

/-! ### Time reversal -/

/-- The opposite of a tangent vector. -/
def negVec (p : TangentBundle 𝓘(ℝ, E) M) : TangentBundle 𝓘(ℝ, E) M := ⟨p.1, -p.2⟩

omit [IsManifold 𝓘(ℝ, E) 1 M] in
@[simp] theorem negVec_negVec (p : TangentBundle 𝓘(ℝ, E) M) : negVec (negVec p) = p :=
  TotalSpace.ext rfl (heq_of_eq (neg_neg p.2))

theorem continuous_negVec : Continuous (negVec : TangentBundle 𝓘(ℝ, E) M → TangentBundle 𝓘(ℝ, E) M) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hid : ContinuousAt (fun q : TangentBundle 𝓘(ℝ, E) M ↦ q) p := continuousAt_id
  rw [FiberBundle.continuousAt_totalSpace] at hid ⊢
  refine ⟨hid.1, hid.2.neg.congr ?_⟩
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p.proj
  have : ∀ᶠ q : TangentBundle 𝓘(ℝ, E) M in 𝓝 p, q.proj ∈ e.baseSet :=
    hid.1.eventually (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p.proj))
  filter_upwards [this] with q hq
  exact ((e.linear ℝ hq).map_neg q.2).symm

omit [IsManifold 𝓘(ℝ, E) 1 M] in
private theorem reverse_isCone {S : Set (TangentBundle 𝓘(ℝ, E) M)} {x : M}
    (h : IsCone (coneAt S x)) : IsCone (coneAt (negVec ⁻¹' S) x) where
  smul k v hk hv := by
    have := h.smul hk (v := -v) hv
    rw [smul_neg] at this
    exact this
  add v w hv hw := by
    have := h.add (v := -v) (w := -w) hv hw
    rw [← neg_add] at this
    exact this

/-- Time reversal of a closed cone field. -/
def ClosedConeField.reverse (C : ClosedConeField E M) : ClosedConeField E M where
  carrier := negVec ⁻¹' C.carrier
  isCone x := reverse_isCone (C.isCone x)
  full_or_regular x := by
    refine (C.full_or_regular x).imp (fun h ↦ eq_univ_of_forall fun v ↦ ?_) ?_
    · exact eq_univ_iff_forall.1 h (-v)
    · rintro ⟨p, hp⟩
      exact ⟨-p, fun v hv ↦ by simpa using hp (-v) hv⟩
  isClosed := by
    have : negVec ⁻¹' C.carrier ∪ zeroVec E M = negVec ⁻¹' (C.carrier ∪ zeroVec E M) := by
      ext p
      refine or_congr Iff.rfl ?_
      change p.2 = 0 ↔ -p.2 = 0
      exact neg_eq_zero.symm
    rw [this]
    exact C.isClosed.preimage continuous_negVec

/-- Time reversal of an open cone field. -/
def OpenConeField.reverse (Ω : OpenConeField E M) : OpenConeField E M where
  carrier := negVec ⁻¹' Ω.carrier
  isCone x := reverse_isCone (Ω.isCone x)
  isOpen := Ω.isOpen.preimage continuous_negVec

/-- **Time reversal of a cone pair.** -/
def ConePair.reverse (P : ConePair E M) : ConePair E M :=
  ⟨P.timelike.reverse, P.causal.reverse, preimage_mono P.subset⟩

@[simp] theorem ConePair.reverse_reverse (P : ConePair E M) : P.reverse.reverse = P := by
  obtain ⟨⟨c, h1, h2⟩, ⟨d, h3, h4, h5⟩, h⟩ := P
  simp only [ConePair.reverse, OpenConeField.reverse, ClosedConeField.reverse, ConePair.mk.injEq,
    OpenConeField.mk.injEq, ClosedConeField.mk.injEq]
  constructor <;> ext p <;> simp

/-! ### Pullback along an immersion -/

section Pullback

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : Type w} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) 1 N] {f : N → M}

omit [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, F) 1 N] in
private theorem pullback_isCone {S : Set (TangentBundle 𝓘(ℝ, E) M)} {x : N}
    (h : IsCone (coneAt S (f x))) :
    IsCone (coneAt (tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) f ⁻¹' S) x) where
  smul k v hk hv := by
    have := h.smul hk hv
    rw [← map_smul] at this
    exact this
  add v w hv hw := by
    have := h.add hv hw
    rw [← map_add] at this
    exact this

/-- The pullback of an open cone field by a `C¹` map. -/
def OpenConeField.pullback (Ω : OpenConeField E M) (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 1 f) :
    OpenConeField F N where
  carrier := tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) f ⁻¹' Ω.carrier
  isCone x := pullback_isCone (Ω.isCone (f x))
  isOpen := Ω.isOpen.preimage (hf.continuous_tangentMap le_rfl)

/-- The pullback of a closed cone field by a `C¹` immersion. -/
def ClosedConeField.pullback (C : ClosedConeField E M) (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 1 f)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x)) : ClosedConeField F N where
  carrier := tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) f ⁻¹' C.carrier
  isCone x := pullback_isCone (C.isCone (f x))
  full_or_regular x := by
    refine (C.full_or_regular (f x)).imp (fun h ↦ eq_univ_of_forall fun v ↦ ?_) ?_
    · exact eq_univ_iff_forall.1 h (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x v)
    · rintro ⟨p, hp⟩
      exact ⟨p.comp (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x), fun v hv ↦ hp _ hv⟩
  isClosed := by
    have : tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) f ⁻¹' C.carrier ∪ zeroVec F N =
        tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) f ⁻¹' (C.carrier ∪ zeroVec E M) := by
      ext ⟨x, v⟩
      refine or_congr Iff.rfl ?_
      change v = 0 ↔ mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x v = 0
      exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ hi x (by rw [h, map_zero])⟩
    rw [this]
    exact C.isClosed.preimage (hf.continuous_tangentMap le_rfl)

/-- **The pullback of a cone pair by a `C¹` immersion.** -/
def ConePair.pullback (P : ConePair E M) (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 1 f)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x)) : ConePair F N :=
  ⟨P.timelike.pullback hf, P.causal.pullback hf hi, preimage_mono P.subset⟩

end Pullback

end Causal
