import Lorentz.Ricci.Tensor
import Lorentz.StructureGlue.LocalClass
import Lorentz.IsometryRigid.Rigid

/-!
# The Ricci-flat metrics are a local class of metrics

Target T-lor-ricci (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

* `IsRicciFlat M g`: `g` is of class C² and its Ricci tensor vanishes. It has the shape of the classes `P` of `IsLocalClass` and
  `LocalUniqueness`: `P := fun M _ _ _ g ↦ IsRicciFlat M g`.
* `Metric.ricci_restrict`: the Ricci tensor of the restriction to an open subset.
* `isRicciFlat_iff_forall_restrict`: **locality**. `IsRicciFlat.restrict`: **the class passes to open subsets**.
* `Metric.IsIsometricOn.isRicciFlat_of_surjective`, `isRicciFlat_iff_of_diffeomorph`: the class is kept by isometric maps.
* `isLocalClass_isRicciFlat`: **the Ricci-flat metrics are an `IsLocalClass k n`**, for `2 ≤ n` and `3 ≤ k`. `Ricci/Examples` gives
  metrics in it and a metric that is not.
* `isRicciFlat_of_isLocallyIsometricTo`: a metric locally isometric to a Ricci-flat one of the same dimension is Ricci-flat.

**What is not proved.** That this class has local uniqueness (`LocalUniqueness` for this `P`) is a consequence of Sbierski 1309.7591,
Thm 2.6, the theorem of Choquet-Bruhat (1952). The theorem is cited, not proved; the argument from it is
`CommonDevelopment.localUniqueness` (`Lorentz/InitialData.lean`). Whether a
theorem that takes it as a hypothesis is the form of record for vacuum is OQ-186, open; nothing here decides it.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `g` of class C² | part of `IsRicciFlat`: `Metric.ricci` is a junk value for a metric that is not C² |
| manifolds of class C³ | carried |
| isometries of class C³ | weakened to C² in the statements on maps; `IsLocalClass k n` has those of class C^k |
| `E` finite-dimensional | carried in `isLocalClass_isRicciFlat` and `isRicciFlat_of_isLocallyIsometricTo`; weakened to `g.IsStrong` in the rest. In infinite dimension the class has no meaning: `Metric.ricci` is `0` there |

## SCOPE (disclosed)

* The vacuum equation is `Ric = 0`, without a cosmological constant.
* In dimension 2 or 3 a Ricci-flat metric is flat (not proved here). `Ricci/Kasner` gives a Ricci-flat metric that is
  not flat, in dimension 4. Schwarzschild's metric is not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {N : Type v'} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') 1 N]

/-- **The Ricci-flat metrics**, a class of metrics: `g` is of class C² and `Ric = 0`. It is meant on a manifold of class C³ and of
finite dimension: in infinite dimension `Metric.ricci` is `0`, a junk value, and every C² metric is in the class. -/
structure IsRicciFlat (M : Type v) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] (g : Metric E M) :
    Prop where
  isCkMetric : g.IsCkMetric 2
  ricci_eq_zero : ∀ x, g.ricci x = 0

/-! ### Isometric maps -/

section Strong

variable [IsManifold 𝓘(ℝ, E) 3 M] [IsManifold 𝓘(ℝ, E') 3 N]
  {gM : Metric E M} {gN : Metric E' N} [gM.IsStrong] [gN.IsStrong] {f : M → N} {W : Opens M}

/-- At the points of `W`, `Ric = 0` at `x` exactly when `Ric = 0` at `f x`, for `f` isometric on `W` with `df` onto. -/
theorem Metric.IsIsometricOn.ricci_eq_zero_iff (h : gM.IsIsometricOn gN 2 W f) (hgM : gM.IsCkMetric 2)
    (hgN : gN.IsCkMetric 2) (hs : ∀ x ∈ W, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x)) {x : M} (hx : x ∈ W) :
    gM.ricci x = 0 ↔ gN.ricci (f x) = 0 := by
  constructor
  · refine fun h0 ↦ LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
    obtain ⟨v, rfl⟩ := hs x hx a
    obtain ⟨w, rfl⟩ := hs x hx b
    rw [h.ricci_mfderiv hgM hgN hs hx, h0]
    rfl
  · refine fun h0 ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
    rw [← h.ricci_mfderiv hgM hgN hs hx, h0]
    rfl

/-- **The image of a Ricci-flat metric by an isometric map** of class C², onto, with `df` onto, is Ricci-flat. -/
theorem Metric.IsIsometricOn.isRicciFlat_of_surjective (h : gM.IsIsometricOn gN 2 ⊤ f) (hgN : gN.IsCkMetric 2)
    (hs : ∀ x, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x)) (hf : Surjective f) (hM : IsRicciFlat M gM) :
    IsRicciFlat N gN :=
  ⟨hgN, fun y ↦ by
    obtain ⟨x, rfl⟩ := hf y
    exact (h.ricci_eq_zero_iff hM.isCkMetric hgN (fun z _ ↦ hs z) (x := x) trivial).1 (hM.ricci_eq_zero x)⟩

end Strong

/-! ### Open subsets -/

section Opens

variable [IsManifold 𝓘(ℝ, E) 3 M] {g : Metric E M} [g.IsStrong]

/-- **The Ricci tensor of the restriction to an open subset** is that of the metric. -/
theorem Metric.ricci_restrict (hg : g.IsCkMetric 2) (W : Opens M) (x : W) :
    ((g.restrict W).ricci x : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) = g.ricci x.1 := by
  have h : (g.restrict W).IsIsometricOn g 2 ⊤ Subtype.val :=
    .of_isIsometricMap (g.restrict_isIsometricMap W) contMDiff_subtype_val ⊤
  refine LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
  have h1 := h.ricci_mfderiv (hg.restrict W) hg (fun z _ a ↦ ⟨a, mfderiv_opens_val (E' := E) W z a⟩) (x := x) trivial v w
  have h2 : ∀ a : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : W → M) x a : E) = a := mfderiv_opens_val W x
  rw [← h1]
  exact congrArg₂ (fun a b : E ↦ (g.ricci x.1 : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) a b) (h2 v) (h2 w)

/-- **The class of the Ricci-flat metrics passes to open subsets.** -/
theorem IsRicciFlat.restrict (h : IsRicciFlat M g) (W : Opens M) : IsRicciFlat W (g.restrict W) :=
  ⟨h.isCkMetric.restrict W, fun x ↦ (Metric.ricci_restrict h.isCkMetric W x).trans (h.ricci_eq_zero x.1)⟩

/-- **Locality**: a C² metric is Ricci-flat exactly when it is near each point. -/
theorem isRicciFlat_iff_forall_restrict (hg : g.IsCkMetric 2) :
    IsRicciFlat M g ↔ ∀ x, ∃ U : Opens M, x ∈ U ∧ IsRicciFlat U (g.restrict U) := by
  refine ⟨fun h x ↦ ⟨⊤, trivial, h.restrict ⊤⟩, fun h ↦ ⟨hg, fun x ↦ ?_⟩⟩
  obtain ⟨U, hx, hU⟩ := h x
  exact (Metric.ricci_restrict hg U ⟨x, hx⟩).symm.trans (hU.ricci_eq_zero ⟨x, hx⟩)

end Opens

/-! ### The local class -/

/-- An isometric diffeomorphism of class C² keeps the class. -/
theorem isRicciFlat_iff_of_diffeomorph [IsManifold 𝓘(ℝ, E) 3 M] [IsManifold 𝓘(ℝ, E') 3 N] {gM : Metric E M}
    {gN : Metric E' N} [gM.IsStrong] [gN.IsStrong] (hgM : gM.IsCkMetric 2) (hgN : gN.IsCkMetric 2)
    (Φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ N) (hΦ : gM.IsIsometricMap gN Φ) : IsRicciFlat M gM ↔ IsRicciFlat N gN := by
  have h : gM.IsIsometricOn gN 2 ⊤ Φ := .of_isIsometricMap hΦ Φ.contMDiff ⊤
  have hs : ∀ x, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') Φ x) := fun x ↦
    ((Φ.isLocalDiffeomorph).mfderivToContinuousLinearEquiv two_ne_zero x).surjective
  exact ⟨h.isRicciFlat_of_surjective hgN hs Φ.surjective, fun hN ↦ ⟨hgM, fun x ↦
    (h.ricci_eq_zero_iff hgM hgN (fun z _ ↦ hs z) (x := x) trivial).2 (hN.ricci_eq_zero _)⟩⟩

/-- **The Ricci-flat metrics are a local class of metrics, kept by isometries**, for metrics of class C^n on manifolds of class
C^k, `2 ≤ n`, `3 ≤ k`; for smooth ones in particular. -/
theorem isLocalClass_isRicciFlat [FiniteDimensional ℝ E] {k n : ℕ∞ω} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    IsLocalClass.{u, v} (E := E) k n (fun M _ _ _ g ↦ IsRicciFlat M g) where
  of_locally {M} _ _ _ _ g hg h := by
    haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le hk
    exact (isRicciFlat_iff_forall_restrict (hg.of_le hn)).2 h
  of_isometry {M N} _ _ _ _ _ _ _ _ gM gN hgM hgN Φ hΦ h := by
    haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le hk
    haveI : IsManifold 𝓘(ℝ, E) 3 N := .of_le hk
    have h2 : (2 : ℕ∞ω) ≤ k := le_trans (by norm_num) hk
    let Φ₂ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N :=
      { toEquiv := Φ.toEquiv
        contMDiff_toFun := Φ.contMDiff.of_le h2
        contMDiff_invFun := Φ.symm.contMDiff.of_le h2 }
    exact (isRicciFlat_iff_of_diffeomorph (hgM.of_le hn) (hgN.of_le hn) Φ₂ hΦ).1 h

/-- **A metric locally isometric to a Ricci-flat one of the same dimension is Ricci-flat.** -/
theorem isRicciFlat_of_isLocallyIsometricTo [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hd : Module.finrank ℝ E = Module.finrank ℝ E') [IsManifold 𝓘(ℝ, E) 3 M] [IsManifold 𝓘(ℝ, E') 3 N]
    {g₀ : Metric E' N} (h₀ : IsRicciFlat N g₀) {k : ℕ∞ω} (hk : 2 ≤ k) {g : Metric E M} (hg : g.IsCkMetric 2)
    (h : g₀.IsLocallyIsometricTo k M g) : IsRicciFlat M g := by
  refine ⟨hg, fun x ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_⟩
  obtain ⟨W, f, hx, hf⟩ := h x
  rw [← (hf.of_le hk).ricci_mfderiv_of_finrank_eq hd hg h₀.isCkMetric hx, h₀.ricci_eq_zero]
  rfl

end Lorentz
