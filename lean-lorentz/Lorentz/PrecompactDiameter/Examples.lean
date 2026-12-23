import Lorentz.PrecompactDiameter.Theorem

/-!
# An instance of Theorem 5.7 in Minkowski space

Programme target T-loc-c0-spacelike-diameter (`programme/roadmap.toml`; layer 3, model C0). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, Theorem 5.7, `:1241–1245`, and its proof, `:1249–1421`. Line numbers refer to this file.
**No label is marked.**

* **`ConeInstance.spacelikeDiam_cone_lt_top`**: the open double cone `{‖x‖ + |t| < 1}` of Minkowski space of any dimension `d + 1 ≥ 2`, with `ψ(y) = (0, y)`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| those of `sbierski_theorem_5_7` | ✓ all proved |

## SCOPE (disclosed)

* The value of the diameter is not computed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace ConeInstance

variable {d : ℕ}

/-- `ℝ^d`. -/
abbrev Sp (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- `N = {‖x‖ + |t| < 1}` in Minkowski space. -/
def cone (d : ℕ) : Opens (ℝ × Sp d) := ⟨{x | ‖x.2‖ + |x.1| < 1}, isOpen_lt (by fun_prop) continuous_const⟩

theorem cone_causallyConvexIn : (minkowskiTime (Sp d)).causality.CausallyConvexIn (cone d : Set (ℝ × Sp d)) ⊤ := by
  refine ⟨subset_univ _, fun p hp q hq z hz ↦ ?_⟩
  obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
  have h1 := minkowskiTime_norm_le_of_le h1
  have h2 := minkowskiTime_norm_le_of_le h2
  have hp : ‖p.2‖ + |p.1| < 1 := hp
  have hq : ‖q.2‖ + |q.1| < 1 := hq
  change ‖z.2‖ + |z.1| < 1
  rcases le_total 0 z.1 with h | h
  · rw [abs_of_nonneg h]
    linarith [norm_le_norm_add_norm_sub q.2 z.2, le_abs_self q.1]
  · rw [abs_of_nonpos h]
    linarith [norm_le_norm_add_norm_sub' z.2 p.2, neg_abs_le p.1]

/-- `ψ(y) = (0, y)`. -/
def slice (y : Sp d) : ℝ × Sp d := (0, y)

theorem slice_isSmoothBallEmbedding : IsSmoothBallEmbedding (ℝ × Sp d) (slice (d := d)) := by
  have h := isEmbeddedHypersurface_graph (f := fun _ : Sp d ↦ (0 : ℝ)) contDiff_const
  exact ⟨h.contMDiff.contMDiffOn, h.isEmbedding.comp IsEmbedding.subtypeVal, fun y _ ↦ h.mfderiv_injective y⟩

/-- `ψ` over the unit ball, with values in `N`. -/
def coneSlice (y : openUnitBall (Sp d)) : cone d := ⟨slice y.1, by
  have h : ‖y.1‖ < 1 := mem_ball_zero_iff.1 y.2
  change ‖y.1‖ + |(0 : ℝ)| < 1; simpa using h⟩

theorem coneSlice_isCauchySurface : ((minkowskiTime (Sp d)).restrict (cone d)).causality.IsCauchySurface (range (coneSlice (d := d))) := by
  have h0 : (minkowskiTime (Sp d)).causality.IsCauchySurface (range (slice (d := d))) := by
    convert minkowskiTime_isCauchySurface (F := Sp d) using 1
    ext z
    exact ⟨by rintro ⟨y, rfl⟩; rfl, fun hz ↦ ⟨z.2, Prod.ext (Eq.symm hz) rfl⟩⟩
  have h1 : (minkowskiTime (Sp d)).causality.IsCauchySurfaceOn (cone d) (range (slice (d := d))) := by
    refine Causal.Causality.IsCauchySurfaceOn.of_causallyConvexIn_of_related (B := ⊤) h0 cone_causallyConvexIn ?_
    rintro _ ⟨y, rfl⟩ x hx h
    have hx : ‖x.2‖ + |x.1| < 1 := hx
    change ‖y‖ + |(0 : ℝ)| < 1
    rw [abs_zero, add_zero]
    rcases h with h | h
    · have h2 := minkowskiTime_norm_le_of_le h
      change ‖x.2 - y‖ ≤ x.1 - 0 at h2
      linarith [norm_le_norm_add_norm_sub x.2 y, le_abs_self x.1]
    · have h2 := minkowskiTime_norm_le_of_le h
      change ‖y - x.2‖ ≤ 0 - x.1 at h2
      linarith [norm_le_norm_add_norm_sub' y x.2, neg_abs_le x.1]
  have h3 : range (coneSlice (d := d)) = Subtype.val ⁻¹' range (slice (d := d)) := ?_
  · rw [TimeOrientation.restrict_causality, h3]
    exact h1.toSubtype
  ext x
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y.1, rfl⟩
  · rintro ⟨y, hy⟩
    have h2 : ‖x.1.2‖ + |x.1.1| < 1 := x.2
    rw [← hy] at h2
    exact ⟨⟨y, mem_ball_zero_iff.2 (by change ‖y‖ + |(0 : ℝ)| < 1 at h2; simpa using h2)⟩, Subtype.ext hy⟩

/-- The closure of `N` is compact. -/
theorem isCompact_closure_cone : IsCompact (closure (cone d : Set (ℝ × Sp d))) := by
  refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_closedBall (0 : Sp d) 1)).closure_of_subset fun x hx ↦ ?_
  have hx : ‖x.2‖ + |x.1| < 1 := hx
  exact ⟨abs_le.1 (by linarith [norm_nonneg x.2]), mem_closedBall_zero_iff.2 (by linarith [abs_nonneg x.1])⟩

/-- **An instance of Theorem 5.7**, in every dimension `d + 1 ≥ 2`: the open double cone `{‖x‖ + |t| < 1}` of Minkowski space has a finite spacelike diameter. All the hypotheses hold. -/
theorem spacelikeDiam_cone_lt_top (hd1 : 1 ≤ d) : ((minkowskiTime (Sp d)).restrict (cone d)).spacelikeDiam < ⊤ := by
  have hfr : finrank ℝ (ℝ × Sp d) = d + 1 := by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, add_comm]
  have hC := TimeOrientation.isCauchyHypersurface_of_isCauchySurface (by omega) (slice_isSmoothBallEmbedding.isEmbeddedHypersurface hfr (κ := coneSlice (d := d)) fun _ ↦ rfl) coneSlice_isCauchySurface
  exact (sbierski_theorem_5_7 (minkowskiTime (Sp d)) hfr hd1 (cone d) isCompact_closure_cone slice_isSmoothBallEmbedding (fun _ ↦ rfl) hC).2.2

end ConeInstance

end Lorentz
