import Lorentz.StructureGlue
import Causal.CBG.Geometry

/-! Probe: the fields `transport`, `isMor_transport` and `glue` of `Causal.CBG.Geometry`, in their exact
shape, for `Lorentz.LorentzStructure`: smooth, then with a metric in a local class, then of finite class.
Not part of the library. -/

open Set TopologicalSpace Topology
open scoped Manifold ContDiff

universe u
namespace Probe

/-! ### The types of the fields, copied from `Causal/CBG/Geometry.lean` -/

def Transport (P : Causal.CBG.PreGeometry.{u}) : Type (u + 1) :=
  ∀ {M M' : Type u} [TopologicalSpace M] [TopologicalSpace M'], (M ≃ₜ M') → P.Str M → P.Str M'

def IsMorTransport (P : Causal.CBG.PreGeometry.{u}) (transport : Transport P) : Prop :=
  ∀ {M M' : Type u} [TopologicalSpace M] [TopologicalSpace M'] (e : M ≃ₜ M')
    (s : P.Str M), P.IsMor s (transport e s) ⊤ e

def Glue (P : Causal.CBG.PreGeometry.{u}) : Prop :=
  ∀ {Z : Type u} [TopologicalSpace Z] [T2Space Z] [PreconnectedSpace Z] {ι : Type u}
    (M : ι → Type u) [∀ i, TopologicalSpace (M i)] (s : ∀ i, P.Str (M i)) (e : ∀ i, M i → Z)
    (he : ∀ i, IsOpenEmbedding (e i)), (∀ z, ∃ i, z ∈ range (e i)) →
    (∀ i j, ∃ φ : M i → M j,
      P.IsMor (s i) (s j) ⟨e i ⁻¹' range (e j), (he j).isOpen_range.preimage (he i).continuous⟩ φ ∧
        ∀ x, e i x ∈ range (e j) → e j (φ x) = e i x) →
    ∃ t : P.Str Z, ∀ i, P.IsMor (s i) t ⊤ (e i)

/-! They are the fields: every `Geometry` has them by projection. -/

def transport_is_field (G : Causal.CBG.Geometry.{u}) : Transport G.toPreGeometry := G.transport
example (G : Causal.CBG.Geometry.{u}) : IsMorTransport G.toPreGeometry (transport_is_field G) :=
  G.isMor_transport
example (G : Causal.CBG.Geometry.{u}) : Glue G.toPreGeometry := G.glue

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem top_add_one : (∞ : ℕ∞ω) + 1 ≤ ∞ := ENat.coe_top_add_one.le
theorem two_le_top : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

/-! ### Any class -/

noncomputable def pre (k n : ℕ∞ω) : Causal.CBG.PreGeometry.{u} where
  Str M _ := Lorentz.LorentzStructure E k n M
  causality s := s.causality
  IsMor s t W f := s.IsMor t W f

noncomputable def transport {k n : ℕ∞ω} (h : n + 1 ≤ k) : Transport (pre E k n) :=
  fun e s ↦ Lorentz.LorentzStructure.transport h e s
theorem isMor_transport {k n : ℕ∞ω} (h : n + 1 ≤ k) : IsMorTransport (pre E k n) (transport E h) :=
  fun e s ↦ Lorentz.LorentzStructure.isMor_transport h e s
theorem glue [FiniteDimensional ℝ E] {k n : ℕ∞ω} (hn : 2 ≤ n) (h : n + 1 ≤ k) : Glue (pre E k n) :=
  fun M _ s e he hcov ht ↦ Lorentz.LorentzStructure.glue hn h M s e he hcov ht

/-! ### Smooth structures: `k = n = ∞` -/

noncomputable def smoothTransport : Transport (pre E ∞ ∞) := transport E top_add_one
theorem smooth_isMor_transport : IsMorTransport (pre E ∞ ∞) (smoothTransport E) :=
  isMor_transport E top_add_one
theorem smooth_glue [FiniteDimensional ℝ E] : Glue (pre E ∞ ∞) := glue E two_le_top top_add_one

/-- C² metrics on C³ manifolds, and analytic ones. -/
example [FiniteDimensional ℝ E] : Glue (pre E 3 2) := glue E le_rfl (by norm_num)
example [FiniteDimensional ℝ E] : Glue (pre E ω ω) := glue E le_top le_top

/-! ### The structures of `campaign/T-loc-vacuum-rigid/Probe.lean`: the same fields -/

structure Str (M : Type u) [TopologicalSpace M] where
  [cs : ChartedSpace E M]
  [man : IsManifold 𝓘(ℝ, E) ∞ M]
  [man1 : IsManifold 𝓘(ℝ, E) 1 M]
  g : Lorentz.Metric E M
  smooth : g.IsCkMetric ∞
  τ : Lorentz.TimeOrientation g

noncomputable def preStr : Causal.CBG.PreGeometry.{u} where
  Str M _ := Str E M
  causality s := letI := s.cs; haveI := s.man1; s.τ.causality
  IsMor s t W f := letI := s.cs; haveI := s.man1; letI := t.cs; haveI := t.man1
    s.τ.IsMorOn t.τ ∞ W f

variable {E} in
def toL {M : Type u} [TopologicalSpace M] (s : Str E M) : Lorentz.LorentzStructure E ∞ ∞ M :=
  letI := s.cs; haveI := s.man; haveI := s.man1; ⟨s.g, s.smooth, s.τ⟩
variable {E} in
def ofL {M : Type u} [TopologicalSpace M] (s : Lorentz.LorentzStructure E ∞ ∞ M) : Str E M :=
  letI := s.cs; haveI := s.man; haveI := s.man1; ⟨s.g, s.isCk, s.τ⟩

noncomputable def strTransport : Transport (preStr E) := fun e s ↦ ofL (smoothTransport E e (toL s))
theorem str_isMor_transport : IsMorTransport (preStr E) (strTransport E) :=
  fun e s ↦ smooth_isMor_transport E e (toL s)
theorem str_glue [FiniteDimensional ℝ E] : Glue (preStr E) := fun M _ s e he hcov ht ↦ by
  obtain ⟨t, h⟩ := smooth_glue E M (fun i ↦ toL (s i)) e he hcov ht
  exact ⟨ofL t, h⟩

/-! ### Smooth structures whose metric is in a local class (OQ-186 stays open) -/

section Class

variable {E} (P : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M],
  Lorentz.Metric E M → Prop)

noncomputable def preClass : Causal.CBG.PreGeometry.{u} where
  Str M _ := {s : Lorentz.LorentzStructure E ∞ ∞ M // s.InClass P}
  causality s := s.1.causality
  IsMor s t W f := s.1.IsMor t.1 W f

variable {P} [FiniteDimensional ℝ E] (hP : Lorentz.IsLocalClass ∞ ∞ P)

noncomputable def classTransport : Transport (preClass P) :=
  fun e s ↦ ⟨s.1.transport top_add_one e, s.2.transport hP top_add_one e⟩
theorem class_isMor_transport : IsMorTransport (preClass P) (classTransport hP) :=
  fun e s ↦ Lorentz.LorentzStructure.isMor_transport top_add_one e s.1
include hP in
theorem class_glue : Glue (preClass P) := fun M _ s e he hcov ht ↦ by
  obtain ⟨t, h, h'⟩ := Lorentz.LorentzStructure.InClass.glue hP two_le_top top_add_one M
    (fun i ↦ (s i).1) (fun i ↦ (s i).2) e he hcov ht
  exact ⟨⟨t, h⟩, h'⟩

end Class

/-! ### Instances -/

/-- The empty space, covered by no piece. -/
example : ∃ _ : Lorentz.LorentzStructure (ℝ × ℝ) ∞ ∞ PEmpty.{1}, True := by
  obtain ⟨t, -⟩ := smooth_glue (ℝ × ℝ) (Z := PEmpty.{1}) (ι := PEmpty.{1}) (fun _ ↦ PUnit)
    (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim) (fun z ↦ z.elim) (fun i ↦ i.elim)
  exact ⟨t, trivial⟩

/-- Two pieces, through the field itself. -/
example : ∃ t : (pre (ℝ × ℝ) ∞ ∞).Str (ℝ × ℝ), ∀ i,
    (pre (ℝ × ℝ) ∞ ∞).IsMor (Lorentz.TwoPieces.piece i) t ⊤ (Lorentz.TwoPieces.emb i) :=
  smooth_glue (ℝ × ℝ) _ Lorentz.TwoPieces.piece Lorentz.TwoPieces.emb
    Lorentz.TwoPieces.emb_isOpenEmbedding Lorentz.TwoPieces.emb_cover Lorentz.TwoPieces.transitions

end Probe

#print axioms Probe.smoothTransport
#print axioms Probe.smooth_isMor_transport
#print axioms Probe.smooth_glue
#print axioms Probe.str_isMor_transport
#print axioms Probe.str_glue
#print axioms Probe.class_isMor_transport
#print axioms Probe.class_glue
#print axioms Lorentz.LorentzStructure.exists_glued_metric
#print axioms Lorentz.LorentzStructure.glue_of_paracompact
#print axioms Lorentz.LorentzStructure.glue
#print axioms Lorentz.exists_metric_of_metricsAgree
#print axioms Lorentz.exists_timeOrientation_of_orientationsAgree
#print axioms Lorentz.IsLocalClass.of_cover
#print axioms Lorentz.isLocalClass_isLocallyIsometricTo
#print axioms Lorentz.TwoPieces.exists_glued
