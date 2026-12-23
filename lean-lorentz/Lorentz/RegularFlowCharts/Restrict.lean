import Lorentz.RegularFlowCharts.Pull

/-!
# Regular flow charts under isometries and under restriction to a causally convex open set

Programme target T-lor-regular-flow-charts (`programme/roadmap.toml`; layer 3, model C0). **No label is marked**: the lemmas have no ledger row. Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, the proof of Theorem 4.11, Step 3, `:1922–1991`. Line numbers refer to this file.

* **`IsPullChart.isFlowLineChart`**: composed with a surjective isometric map a chart of Definition 5.2 keeps its image, so its `B` and the coordinate diameter of `B` (`:1987–1989`).
* `restrictMap`, `isIsometricMap_restrictMap`: an isometry of `M` that maps an open `W` into itself is an isometric map of `W`.
* **`Metric.IsVerticalChart.exists_isFlowLineChart`**: the restriction to a causally convex open set, over an open base (`:1967–1973`).
* `IsEmbeddedHypersurface.codRestrict`, `comp_val`: embedded hypersurfaces and open sets.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `J_x` the maximal interval in `N` (`:1967`) | the set of all times in `N`; it is an interval since `N` is causally convex |
| the lines are inextendible in `N` (`:1974`, « obvious ») | ⚠ hypothesis `hend`: the whole lines have no end point in `W`. That the ends of `J_y` inside the line are outside `W` is proved |

## SCOPE (disclosed)

* The finite diameter of `B` is in `RegularFlowCharts.Cover`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {N : Type v'} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') 1 N]
  {g : Metric E M} {gN : Metric E' N} {ι : N → M} {d : ℕ} {ψ : OpenPartialHomeomorph M (CoordSpace d)}

/-! ### Embedded hypersurfaces and open sets -/

section Open

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type*} [TopologicalSpace Sig] [ChartedSpace F Sig]

/-- An embedded hypersurface of `M` with values in an open set `W` is one of `W`. -/
theorem IsEmbeddedHypersurface.codRestrict {W : Opens M} {κ : Sig → W} (h : IsEmbeddedHypersurface E F fun x ↦ (κ x).1) : IsEmbeddedHypersurface E F κ := by
  have hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ κ := fun x ↦ contMDiffAt_opens_val_comp_iff.1 (h.contMDiff x)
  haveI := h.smooth
  haveI : IsManifold 𝓘(ℝ, F) 1 Sig := .of_le (n := ∞) (by simp)
  refine ⟨h.smooth, hs, .of_comp hs.continuous continuous_subtype_val h.isEmbedding, fun x v w hvw ↦ h.mfderiv_injective x ?_, h.finrank_add_one⟩
  have h1 := mfderiv_opens_val_comp ((hs x).mdifferentiableAt (by simp))
  exact (h1 v).trans (Eq.trans hvw (h1 w).symm)

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- An open part of an embedded hypersurface. -/
theorem IsEmbeddedHypersurface.comp_val {κ : Sig → M} (h : IsEmbeddedHypersurface E F κ) (P : Opens Sig) : IsEmbeddedHypersurface E F fun x : P ↦ κ x := by
  haveI := h.smooth
  haveI : IsManifold 𝓘(ℝ, F) 1 Sig := .of_le (n := ∞) (by simp)
  refine ⟨inferInstance, h.contMDiff.comp contMDiff_subtype_val, h.isEmbedding.comp IsEmbedding.subtypeVal, fun x v w hvw ↦ ?_, h.finrank_add_one⟩
  have h3 := mfderiv_comp x ((h.contMDiff x.1).mdifferentiableAt (by simp))
    (((contMDiff_subtype_val (I := 𝓘(ℝ, F)) (n := 1) (U := P))).mdifferentiable one_ne_zero x)
  have h4 : ∀ v : F, (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (fun x : P ↦ κ x) x v : E) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) κ x.1 v := fun v ↦ by
    let A : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) κ x.1
    exact (congrArg (fun L : F →L[ℝ] E ↦ L v) h3).trans (congrArg A (mfderiv_opens_val P x v))
  exact h.mfderiv_injective x.1 ((h4 v).symm.trans (Eq.trans hvw (h4 w)))

end Open

namespace IsPullChart

variable {T : Set (CoordSpace d)} {χ : OpenPartialHomeomorph N (CoordSpace d)} (h : IsPullChart g gN ι ψ T χ)
include h

theorem bounds (hb : ∃ C c : ℝ, c < 0 ∧ ∀ x ∈ ψ.target, (∀ μ ν, |g.components ψ x μ ν| ≤ C) ∧ g.components ψ x 0 0 ≤ c) :
    ∃ C c : ℝ, c < 0 ∧ ∀ x ∈ χ.target, (∀ μ ν, |gN.components χ x μ ν| ≤ C) ∧ gN.components χ x 0 0 ≤ c := by
  obtain ⟨C, c, hc, h1⟩ := hb
  refine ⟨C, c, hc, fun x hx ↦ ?_⟩
  obtain ⟨h2, h3⟩ := h1 x ((h.mem_target x).1 hx).1
  exact ⟨fun μ ν ↦ by rw [h.components x hx]; exact h2 μ ν, by rw [h.components x hx]; exact h3⟩

/-- `ι` sends the lines of `ψ ∘ ι` to those of `ψ`. -/
theorem map_chartLine {y : EuclideanSpace ℝ (Fin d)} {s : ℝ} (hs : s ∈ lineTimes χ y) : ι (chartLine χ y s) = chartLine ψ y s := h.symm_apply _ hs

/-- `ψ ∘ ι` is a chart with timelike lines if the lines of its image are intervals. -/
theorem isVerticalChart (hψ : g.IsVerticalChart ψ) (ho : ∀ y, (lineTimes χ y).OrdConnected) : gN.IsVerticalChart χ :=
  ⟨h.contMDiffOn, h.contMDiffOn_symm, h.bounds hψ.bounds, ho⟩

end IsPullChart

/-- **A regular flow chart composed with an isometry is one** (`:1987`), with the same image `D`, so with the same `B` and the same coordinate diameter. `ι` is a surjective isometric map, for
example `R_k⁻¹`. -/
theorem IsPullChart.isFlowLineChart {χ : OpenPartialHomeomorph N (CoordSpace d)} (h : IsPullChart g gN ι ψ univ χ) (hc : Continuous ι) (hsur : Surjective ι)
    {B : Set (EuclideanSpace ℝ (Fin d))} {I : EuclideanSpace ℝ (Fin d) → Set ℝ} (hψ : g.IsFlowLineChart ψ B I) : gN.IsFlowLineChart χ B I := by
  have ht : χ.target = ψ.target := by
    ext x; rw [h.mem_target, hsur.range_eq]; simp
  have hline : ∀ y ∈ B, EqOn (fun s ↦ ψ.symm (flowPoint s y)) (fun s ↦ ι (χ.symm (flowPoint s y))) (I y) := fun y hy s hs ↦
    (h.symm_apply _ (by rw [ht]; exact hψ.flowPoint_mem hy hs)).symm
  exact ⟨h.contMDiffOn, h.contMDiffOn_symm, h.bounds hψ.bounds, ht.trans hψ.target_eq, hψ.isOpen, hψ.ordConnected, hψ.nonempty, fun y hy p ↦
    ⟨fun hp ↦ (hψ.inextendible y hy (ι p)).1 ((hp.map hc.continuousAt).congr (hline y hy)),
      fun hp ↦ (hψ.inextendible y hy (ι p)).2 ((hp.map hc.continuousAt).congr (hline y hy))⟩⟩

/-! ### Isometries that keep an open set -/

section Isometry

variable [IsManifold 𝓘(ℝ, E) ∞ M] {W : Opens M} {A : M → M}

/-- A map that keeps `W`, on `W`. -/
def restrictMap (hW : ∀ p, p ∈ W → A p ∈ W) (p : W) : W := ⟨A p, hW p p.2⟩

omit [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem contMDiff_restrictMap (hW : ∀ p, p ∈ W → A p ∈ W) (hA : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ A) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (restrictMap hW) := fun p ↦
  contMDiffAt_opens_val_comp_iff.1 ((hA.comp contMDiff_subtype_val) p)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **An isometry of `M` that keeps `W` is an isometry of `(W, g|_W)`.** -/
theorem isIsometricMap_restrictMap (hW : ∀ p, p ∈ W → A p ∈ W) (hA : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ A) (hiso : g.IsIsometricMap g A) :
    (g.restrict W).IsIsometricMap (g.restrict W) (restrictMap hW) := by
  have hs := contMDiff_restrictMap hW hA
  refine ⟨hs.of_le (by simp), fun p v w ↦ ?_⟩
  have key : ∀ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (restrictMap hW) p v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) A p.1 v := fun v ↦ by
    have h1 := mfderiv_opens_val_comp ((hs p).mdifferentiableAt (by simp)) v
    have h2 := (hA p.1).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have h3 := mfderiv_comp p h2 ((contMDiff_subtype_val (I := 𝓘(ℝ, E)) (n := 1) (U := W)).mdifferentiable one_ne_zero p)
    have h4 := congrArg (fun L : E →L[ℝ] E ↦ L v) h3
    let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) A p.1
    exact h1.symm.trans (h4.trans (congrArg D (mfderiv_opens_val W p v)))
  have h5 : ∀ (a b a' b' : E), a = a' → b = b' → (g.val (A p.1) : E →L[ℝ] E →L[ℝ] ℝ) a b = (g.val (A p.1) : E →L[ℝ] E →L[ℝ] ℝ) a' b' := by
    rintro a b _ _ rfl rfl; rfl
  exact (h5 _ _ _ _ (key v) (key w)).trans (hiso.val_mfderiv p.1 v w)

end Isometry

/-! ### Restriction to a causally convex open set -/

theorem ordConnectedComponent_eq_self {J : Set ℝ} (hJ : J.OrdConnected) {t : ℝ} (ht : t ∈ J) : ordConnectedComponent J t = J := by
  ext s
  exact ⟨fun h ↦ ordConnectedComponent_subset h, fun hs ↦ mem_ordConnectedComponent.2 (hJ.uIcc_subset ht hs)⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {τ : TimeOrientation g}

/-- **A chart with timelike lines restricts to a causally convex open set `W`** (`:1967–1973`): over an open base `B` whose lines all meet `W` and have no end point in `W`, the restriction has
the properties of Definition 5.2 of Sbierski 1507.00601, but for the coordinate diameter of `B`. The interval of `y` is the set `J_y` of the times that the line of `y` spends in `W`. An end of
`J_y` that is not an end of the whole line is a point outside `W`. -/
theorem Metric.IsVerticalChart.exists_isFlowLineChart (hψ : g.IsVerticalChart ψ) (hd : finrank ℝ E = d + 1) {W : Opens M} [Nonempty W]
    (hW : τ.causality.CausallyConvexIn (W : Set M) ⊤) {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsOpen B)
    (hne : ∀ y ∈ B, ∃ s ∈ lineTimes ψ y, chartLine ψ y s ∈ W)
    (hend : ∀ y ∈ B, ∀ p ∈ W, ¬ IsFutureEnd (lineTimes ψ y) (chartLine ψ y) p ∧ ¬ IsPastEnd (lineTimes ψ y) (chartLine ψ y) p) :
    ∃ χ : OpenPartialHomeomorph W (CoordSpace d), IsPullChart g (g.restrict W) Subtype.val ψ {x | spacePart d x ∈ B} χ ∧
      (g.restrict W).IsFlowLineChart χ B fun y ↦ {s | s ∈ lineTimes ψ y ∧ chartLine ψ y s ∈ W} := by
  obtain ⟨χ, h⟩ := exists_isPullChart (g := g) (gN := g.restrict W) hd hd contMDiff_subtype_val (g.restrict_isIsometricMap W) Subtype.val_injective
    hψ.contMDiffOn hψ.contMDiffOn_symm (T := {x | spacePart d x ∈ B}) (hB.preimage (spacePart d).continuous)
  have hmem : ∀ y ∈ B, ∀ s, flowPoint s y ∈ χ.target ↔ s ∈ lineTimes ψ y ∧ chartLine ψ y s ∈ W := fun y hy s ↦ by
    rw [h.mem_target, Subtype.range_coe]
    simp only [mem_setOf_eq, spacePart_flowPoint]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, hy⟩⟩
  have hoc := hψ.ordConnected_times hW
  have hopen : ∀ y, IsOpen {s | s ∈ lineTimes ψ y ∧ chartLine ψ y s ∈ W} := fun y ↦
    (continuousOn_chartLine ψ y).isOpen_inter_preimage (isOpen_lineTimes ψ y) W.isOpen
  have hline : ∀ y ∈ B, EqOn (chartLine ψ y) (fun s ↦ (χ.symm (flowPoint s y)).1) {s | s ∈ lineTimes ψ y ∧ chartLine ψ y s ∈ W} := fun y hy s hs ↦
    (h.symm_apply _ ((hmem y hy s).2 hs)).symm
  refine ⟨χ, h, h.contMDiffOn, h.contMDiffOn_symm, h.bounds hψ.bounds, ?_, fun y _ ↦ hopen y, fun y _ ↦ hoc y, hne, fun y hy p ↦ ?_⟩
  · ext x
    constructor
    · intro hx
      have hxB : spacePart d x ∈ B := ((h.mem_target x).1 hx).2.2
      refine mem_iUnion₂.2 ⟨spacePart d x, hxB, x 0, (hmem _ hxB _).1 ?_, flowPoint_spacePart x⟩
      rwa [flowPoint_spacePart]
    · intro hx
      obtain ⟨y, hy, s, hs, rfl⟩ := mem_iUnion₂.1 hx
      exact (hmem y hy s).2 hs
  · obtain ⟨t, ht⟩ := hne y hy
    have e : ordConnectedComponent (lineTimes ψ y ∩ chartLine ψ y ⁻¹' W) t = {s | s ∈ lineTimes ψ y ∧ chartLine ψ y s ∈ W} := ordConnectedComponent_eq_self (hoc y) ht
    constructor
    · intro hp
      refine (hend y hy p p.2).1 (IsFutureEnd.of_ordConnectedComponent (U := W) (hψ.ordConnected y) (continuousOn_chartLine ψ y) W.isOpen ht.1 ht.2 p.2 ?_)
      rw [e]; exact (hp.map continuous_subtype_val.continuousAt).congr (hline y hy)
    · intro hp
      refine (hend y hy p p.2).2 (IsPastEnd.of_ordConnectedComponent (U := W) (hψ.ordConnected y) (continuousOn_chartLine ψ y) W.isOpen ht.1 ht.2 p.2 ?_)
      rw [e]; exact (hp.map continuous_subtype_val.continuousAt).congr (hline y hy)

end Lorentz
