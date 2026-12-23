import Lorentz.IsometryRigid

/-! Probe: the laws of `IsMorOn` have the exact shape of the fields of `Causal.CBG.Geometry`, for the
structures « smooth time-oriented Lorentzian metric modelled on `E` ». Not part of the library. -/

open Set TopologicalSpace Function
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

universe u
namespace Probe

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Str (M : Type u) [TopologicalSpace M] where
  [cs : ChartedSpace E M]
  [man : IsManifold 𝓘(ℝ, E) ∞ M]
  [man1 : IsManifold 𝓘(ℝ, E) 1 M]
  g : Lorentz.Metric E M
  smooth : g.IsCkMetric ∞
  τ : Lorentz.TimeOrientation g

noncomputable def pre : Causal.CBG.PreGeometry.{u} where
  Str M _ := Str E M
  causality s := letI := s.cs; haveI := s.man1; s.τ.causality
  IsMor s t W f := letI := s.cs; haveI := s.man1; letI := t.cs; haveI := t.man1
    s.τ.IsMorOn t.τ ∞ W f

noncomputable def res {M : Type u} [TopologicalSpace M] (s : Str E M) (W : Opens M) : Str E W :=
  letI := s.cs; haveI := s.man; haveI := s.man1
  { g := s.g.restrict W, smooth := s.smooth.restrict W, τ := s.τ.restrict W }

variable {E} [FiniteDimensional ℝ E] {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace P]

section
variable {s : Str E M} {t : Str E N} {r : Str E P}

theorem mono {W W' : Opens M} {f : M → N} (h : (pre E).IsMor s t W f) (hW : W' ≤ W) :
    (pre E).IsMor s t W' f := by
  obtain ⟨g, hg, τ⟩ := s; obtain ⟨g', hg', τ'⟩ := t
  exact Lorentz.TimeOrientation.IsMorOn.mono (τN := τ) (τM := τ') h hW
theorem loc {W : Opens M} {f : M → N}
    (h : ∀ x ∈ W, ∃ V : Opens M, V ≤ W ∧ x ∈ V ∧ (pre E).IsMor s t V f) :
    (pre E).IsMor s t W f := by
  obtain ⟨g, hg, τ⟩ := s; obtain ⟨g', hg', τ'⟩ := t
  exact Lorentz.TimeOrientation.IsMorOn.of_locally (τN := τ) (τM := τ') h
theorem ident (W : Opens M) : (pre E).IsMor s s W id := by
  obtain ⟨g, hg, τ⟩ := s
  exact Lorentz.TimeOrientation.IsMorOn.id τ _ W
theorem comp {W : Opens M} {V : Opens N} {f : M → N} {k : N → P} (hk : (pre E).IsMor t r V k)
    (hf : (pre E).IsMor s t W f) (h : MapsTo f W V) : (pre E).IsMor s r W (k ∘ f) := by
  obtain ⟨g, hg, τ⟩ := s; obtain ⟨g', hg', τ'⟩ := t; obtain ⟨g'', hg'', τ''⟩ := r
  exact Lorentz.TimeOrientation.IsMorOn.comp (τN := τ) (τM := τ') (τP := τ'') (n := ∞) (by simp)
    hk hf h
theorem congr {W : Opens M} {f k : M → N} (hf : (pre E).IsMor s t W f) (h : EqOn f k W) :
    (pre E).IsMor s t W k := by
  obtain ⟨g, hg, τ⟩ := s; obtain ⟨g', hg', τ'⟩ := t
  exact Lorentz.TimeOrientation.IsMorOn.congr (τN := τ) (τM := τ') hf h
theorem isE {W : Opens M} {f : M → N} (hf : (pre E).IsMor s t W f) :
    Causal.IsEMorphismOn ((pre E).causality s) ((pre E).causality t) W f := by
  obtain ⟨g, hg, τ⟩ := s; obtain ⟨g', hg', τ'⟩ := t
  exact Lorentz.TimeOrientation.IsMorOn.isEMorphismOn (τN := τ) (τM := τ') (n := ∞) rfl hf (by simp)
theorem absMin (W : Opens M) : ((pre E).causality s).AbsolutelyMinimalOn W := by
  obtain ⟨g, hg, τ⟩ := s
  exact Lorentz.TimeOrientation.causality_absolutelyMinimalOn τ W
theorem inv [Nonempty M] {W : Opens M} {f : M → N} (h : (pre E).IsMor s t W f) (hi : InjOn f W) :
    (pre E).IsMor t s ((isE h).imageOpens W le_rfl) (invFunOn f W) := by
  obtain ⟨g, hg, τ⟩ := s; obtain ⟨g', hg', τ'⟩ := t
  exact Lorentz.TimeOrientation.IsMorOn.inv (τN := τ) (τM := τ') (n := ∞) rfl h (by simp) hi
theorem corestrict (s : Str E M) (W : Opens M) (t : Str E N) (V : Opens N) (k : N → W) :
    (pre E).IsMor t (res E s W) V k ↔ (pre E).IsMor t s V (Subtype.val ∘ k) := by
  obtain ⟨g, hg, τ⟩ := s; obtain ⟨g', hg', τ'⟩ := t
  exact Lorentz.TimeOrientation.IsMorOn.corestrict_iff (τN := τ') (τM := τ) (n := ∞) (by simp)
theorem rigid [T2Space N] (s : Str E M) (t : Str E N) :
    Causal.CBG.IsRigidFor ((pre E).IsMor s t) := by
  obtain ⟨g, hg, τ⟩ := s; obtain ⟨g', hg', τ'⟩ := t
  have h3 : (3 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤)
  have h2 : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le h3
  haveI : IsManifold 𝓘(ℝ, E) 3 N := .of_le h3
  exact Lorentz.TimeOrientation.isRigidFor rfl (hg.of_le h2) (hg'.of_le h2) τ τ' h2
end

end Probe

#print axioms Lorentz.Metric.IsIsometricMap.eq_of_firstOrderEqAt
#print axioms Lorentz.Metric.IsIsometricMap.eq_of_firstOrderEqAt_of_surjective
#print axioms Lorentz.Metric.IsIsometricOn.eqOn_of_firstOrderEqAt
#print axioms Lorentz.TimeOrientation.isRigidFor
#print axioms Lorentz.TimeOrientation.IsMorOn.inv
#print axioms Lorentz.TimeOrientation.IsMorOn.isEMorphismOn
#print axioms Lorentz.TimeOrientation.IsMorOn.corestrict_iff
#print axioms Lorentz.TimeOrientation.IsMorOn.restrict_iff
#print axioms Lorentz.minkowski_eqOn_of_eqOn
#print axioms Lorentz.boost_isMorOn
#print axioms Lorentz.reflection_isMorOn_ne
#print axioms Lorentz.timeAxis_hyperbola
