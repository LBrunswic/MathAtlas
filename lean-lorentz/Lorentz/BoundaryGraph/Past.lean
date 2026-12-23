import Lorentz.BoundaryGraph.Graph

/-!
# The past boundary

Programme target T-loc-c0-boundary-graph (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the papers have no ledger. Sources: Sbierski, arXiv 1711.11380, Proposition 2.2, quoted by
the lines of `references/sbierski/text/sbierski2017proof.txt`, and arXiv 2312.07443, Proposition 2.1, `references/sbierski/text/sbierski2023c.txt`.

* `flipChart`: a chart with `x₀` reversed; `components_flipChart`: `|g̃_{μν} - m_{μν}|` is the same.
* **`IsPastBoundaryChart`**, **`exists_isPastBoundaryChart`**: the propositions with the time reversed, from the future ones for the opposite time orientation.
* `exists_isPastBoundaryChart_of_isCauchyHypersurface`, `exists_isFutureBoundaryChart_of_isCauchyHypersurface`: for a Cauchy hypersurface in the sense of 1507.00601, Definition 2.12.

## SCOPE (disclosed)

* The vertical curves as chronal curves, (4.1), the compact diamond, and the predicate `PastBoundaryChart` of `Causal.FlrwType` are not here (T-loc-c0-past-boundary-chart).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

/-! ### The reversal of `x₀` in a chart -/

section Flip

variable {d : ℕ}

variable (d) in
/-- `(x₀, x') ↦ (-x₀, x')`. -/
def flipTime : CoordSpace d →L[ℝ] CoordSpace d :=
  ContinuousLinearMap.id ℝ _ - (2 : ℝ) • (EuclideanSpace.proj 0 : CoordSpace d →L[ℝ] ℝ).smulRight (stdVec 0)

theorem flipTime_apply (x : CoordSpace d) : flipTime d x = x - (2 * x 0) • stdVec 0 := by simp [flipTime, smul_smul]

@[simp] theorem flipTime_zero (x : CoordSpace d) : flipTime d x 0 = -x 0 := by rw [flipTime_apply]; simp; ring

@[simp] theorem spacePart_flipTime (x : CoordSpace d) : spacePart d (flipTime d x) = spacePart d x := by
  rw [flipTime_apply, map_sub, map_smul, spacePart_stdVec_zero, smul_zero, sub_zero]

@[simp] theorem flipTime_flipTime (x : CoordSpace d) : flipTime d (flipTime d x) = x := by
  rw [flipTime_apply (flipTime d x), flipTime_zero, flipTime_apply]; module

/-- The sign of the coordinate vector `e_μ` under the reversal. -/
private def sgn (μ : Fin (d + 1)) : ℝ := if μ = 0 then -1 else 1

private theorem flipTime_stdVec (μ : Fin (d + 1)) : flipTime d (stdVec μ) = sgn μ • stdVec μ := by
  rw [flipTime_apply]
  by_cases h : μ = 0
  · subst h; simp [sgn]; module
  · have : (stdVec μ : CoordSpace d) 0 = 0 := by simp [Ne.symm h]
    rw [this]; simp [sgn, h]

variable (d) in
/-- The reversal, a homeomorphism. -/
def flipHomeo : CoordSpace d ≃ₜ CoordSpace d where
  toFun := flipTime d
  invFun := flipTime d
  left_inv := flipTime_flipTime
  right_inv := flipTime_flipTime
  continuous_toFun := (flipTime d).continuous
  continuous_invFun := (flipTime d).continuous

variable {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M]
  {ψ : OpenPartialHomeomorph M (CoordSpace d)}

/-- The chart `ψ` with `x₀` reversed. -/
def flipChart (ψ : OpenPartialHomeomorph M (CoordSpace d)) : OpenPartialHomeomorph M (CoordSpace d) := ψ.transHomeomorph (flipHomeo d)

omit [ChartedSpace E' M] in
theorem mem_flipChart_target {x : CoordSpace d} : x ∈ (flipChart ψ).target ↔ flipTime d x ∈ ψ.target := Iff.rfl

theorem chartVector_flipChart (hψ : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E') ∞ ψ.symm ψ.target) {x : CoordSpace d} (hx : flipTime d x ∈ ψ.target) (Z : CoordSpace d) :
    (chartVector (E := E') (flipChart ψ) x Z : E') = chartVector (E := E') ψ (flipTime d x) (flipTime d Z) := by
  have h1 := ((hψ.contMDiffAt (ψ.open_target.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x (flipTime d).hasFDerivAt.hasMFDerivAt
  exact congrArg (fun L : CoordSpace d →L[ℝ] E' ↦ L Z) h1.mfderiv

variable [IsManifold 𝓘(ℝ, E') 1 M] {gM : Metric E' M}

/-- The components change by the signs of the coordinate vectors. -/
theorem components_flipChart (hψ : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E') ∞ ψ.symm ψ.target) {x : CoordSpace d} (hx : flipTime d x ∈ ψ.target) (μ ν : Fin (d + 1)) :
    |gM.components (flipChart ψ) x μ ν - minkowskiMatrix d μ ν| = |gM.components ψ (flipTime d x) μ ν - minkowskiMatrix d μ ν| := by
  have hs : ∀ μ : Fin (d + 1), sgn μ = 1 ∨ sgn μ = -1 := fun μ ↦ by unfold sgn; split_ifs <;> simp
  have h1 : gM.components (flipChart ψ) x μ ν = sgn μ * sgn ν * gM.components ψ (flipTime d x) μ ν := by
    change (gM.form (ψ.symm (flipTime d x)) (chartVector (E := E') (flipChart ψ) x (stdVec μ) : E')) (chartVector (E := E') (flipChart ψ) x (stdVec ν) : E') = _
    rw [chartVector_flipChart hψ hx, chartVector_flipChart hψ hx, flipTime_stdVec, flipTime_stdVec]
    have key : ∀ (L : CoordSpace d →L[ℝ] E') (B : E' →L[ℝ] E' →L[ℝ] ℝ) (a b : ℝ) (v w : CoordSpace d), B (L (a • v)) (L (b • w)) = a * b * B (L v) (L w) := fun L B a b v w ↦ by
      simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring
    exact key (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E') ψ.symm (flipTime d x)) _ _ _ _ _
  have h2 : minkowskiMatrix d μ ν = sgn μ * sgn ν * minkowskiMatrix d μ ν := by
    by_cases h : μ = ν
    · subst h; rcases hs μ with h | h <;> rw [h] <;> ring
    · simp [minkowskiMatrix, Matrix.diagonal_apply_ne _ h]
  rw [h1]; nth_rw 1 [h2]
  rw [← mul_sub, abs_mul]
  rcases hs μ with h | h <;> rcases hs ν with h' | h' <;> rw [h, h'] <;> simp

end Flip

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {l k : ℕ∞} {τ : TimeOrientation gN} {d : ℕ} {S : Set N}

variable (gM ι τ) in
/-- **A past boundary chart around `p`**: `IsFutureBoundaryChart` with the time reversed. The points over the graph of `f` are in `ι(I⁻(Σ, N))`, and `∂/∂x₀` is future-directed there; the graph is in `∂⁻ι(N)` and
is achronal; if the end with the smaller `x₀` of a timelike curve of `Ũ` is over the graph, so is the other. -/
structure IsPastBoundaryChart (S : Set N) (δ ε₀ ε₁ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : OpenPartialHomeomorph M (CoordSpace d)) (p : M) : Prop where
  pos₀ : 0 < ε₀
  pos₁ : 0 < ε₁
  mem_source : p ∈ ψ.source
  apply_eq_zero : ψ p = 0
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, CoordSpace d) ∞ ψ ψ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E') ∞ ψ.symm ψ.target
  mem_target : ∀ x, x ∈ ψ.target ↔ x 0 ∈ Ioo (-ε₀) ε₀ ∧ spacePart d x ∈ spaceCube d ε₁
  near : ∀ x ∈ ψ.target, ∀ μ ν, |gM.components ψ x μ ν - minkowskiMatrix d μ ν| < δ
  lipschitz : ∃ K, LipschitzOnWith K f (spaceCube d ε₁)
  mem_Ioo : ∀ y ∈ spaceCube d ε₁, f y ∈ Ioo (-ε₀) ε₀
  zero : f 0 = 0
  above : ∀ x ∈ ψ.target, f (spacePart d x) < x 0 → ∃ q, (∃ z ∈ S, τ.causality.lt ⊤ q z) ∧ ι q = ψ.symm x
  orientation : ∀ q, ι q ∈ ψ.source → f (spacePart d (ψ (ι q))) < ψ (ι q) 0 →
    gM.form (ι q) (chartVector (E := E') ψ (ψ (ι q)) (stdVec 0)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι q (τ.field q) : E') < 0
  graph : ∀ x ∈ ψ.target, x 0 = f (spacePart d x) → ψ.symm x ∈ τ.pastBoundary gM ι
  achronal : ∀ c : ℝ → M, gM.IsPiecewiseTimelikeCurve ∞ (Icc 0 1) c → MapsTo c (Icc 0 1) ψ.source → ψ (c 0) 0 = f (spacePart d (ψ (c 0))) → ψ (c 1) 0 ≠ f (spacePart d (ψ (c 1)))
  stays_above : ∀ c : ℝ → M, gM.IsPiecewiseTimelikeCurve ∞ (Icc 0 1) c → MapsTo c (Icc 0 1) ψ.source →
    (ψ (c 0) 0 < ψ (c 1) 0 → f (spacePart d (ψ (c 0))) < ψ (c 0) 0 → f (spacePart d (ψ (c 1))) < ψ (c 1) 0) ∧
      (ψ (c 1) 0 < ψ (c 0) 0 → f (spacePart d (ψ (c 1))) < ψ (c 1) 0 → f (spacePart d (ψ (c 0))) < ψ (c 0) 0)

/-- A future boundary chart for the opposite time orientation is a past boundary chart, with `x₀` reversed. -/
theorem IsFutureBoundaryChart.flip {δ ε₀ ε₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {ψ : OpenPartialHomeomorph M (CoordSpace d)} {p : M}
    (h : IsFutureBoundaryChart gM ι τ.reverse S δ ε₀ ε₁ f ψ p) : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ (fun y ↦ -f y) (flipChart ψ) p where
  pos₀ := h.pos₀
  pos₁ := h.pos₁
  mem_source := h.mem_source
  apply_eq_zero := by change flipTime d (ψ p) = 0; rw [h.apply_eq_zero, map_zero]
  contMDiffOn := (contMDiff_iff_contDiff.2 (flipTime d).contDiff).comp_contMDiffOn h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm.comp (contMDiff_iff_contDiff.2 (flipTime d).contDiff).contMDiffOn fun _ hx ↦ hx
  mem_target x := by
    rw [mem_flipChart_target, h.mem_target, flipTime_zero, spacePart_flipTime]
    refine and_congr_left fun _ ↦ ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  near x hx μ ν := by rw [components_flipChart h.contMDiffOn_symm hx]; exact h.near _ hx μ ν
  lipschitz := h.lipschitz.imp fun K hK ↦ hK.neg
  mem_Ioo y hy := ⟨neg_lt_neg (h.mem_Ioo y hy).2, by linarith [(h.mem_Ioo y hy).1]⟩
  zero := by rw [h.zero, neg_zero]
  above x hx hxf := by
    obtain ⟨q, ⟨z, hz, hzq⟩, h1⟩ := h.below (flipTime d x) hx (by rw [flipTime_zero, spacePart_flipTime]; linarith)
    exact ⟨q, ⟨z, hz, TimeOrientation.reverse_lt_iff.1 hzq⟩, h1⟩
  orientation q hq hqf := by
    have e1 : flipChart ψ (ι q) = flipTime d (ψ (ι q)) := rfl
    rw [e1, spacePart_flipTime, flipTime_zero] at hqf
    have h1 := h.orientation q hq (by linarith)
    have h2 : (chartVector (E := E') (flipChart ψ) (flipChart ψ (ι q)) (stdVec 0) : E') = -(chartVector (E := E') ψ (ψ (ι q)) (stdVec 0) : E') := by
      rw [e1, chartVector_flipChart h.contMDiffOn_symm (by rw [flipTime_flipTime]; exact ψ.map_source hq), flipTime_flipTime, flipTime_stdVec]
      have key : ∀ (L : CoordSpace d →L[ℝ] E') (v : CoordSpace d), L (sgn (0 : Fin (d + 1)) • v) = -L v := fun L v ↦ by simp [sgn]
      exact key (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E') ψ.symm (ψ (ι q))) _
    have key : ∀ (B : E' →L[ℝ] E' →L[ℝ] ℝ) (L : E →L[ℝ] E') (a a' : E') (w : E), a = -a' → B a' (L (-w)) < 0 → B a (L w) < 0 := by
      rintro B L _ a' w rfl h3
      simpa using h3
    exact key (gM.form (ι q)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι q) _ _ (τ.field q) h2 h1
  graph x hx hxf := h.graph (flipTime d x) hx (by rw [flipTime_zero, spacePart_flipTime]; linarith)
  achronal c hc hcm h0 h1 := by
    refine h.achronal c hc hcm ?_ ?_
    · have h2 : flipTime d (ψ (c 0)) 0 = -f (spacePart d (flipTime d (ψ (c 0)))) := h0
      rw [flipTime_zero, spacePart_flipTime] at h2; linarith
    · have h2 : flipTime d (ψ (c 1)) 0 = -f (spacePart d (flipTime d (ψ (c 1)))) := h1
      rw [flipTime_zero, spacePart_flipTime] at h2; linarith
  stays_above c hc hcm := by
    have e : ∀ t, flipChart ψ (c t) = flipTime d (ψ (c t)) := fun _ ↦ rfl
    obtain ⟨h1, h2⟩ := h.stays_below c hc hcm
    simp only [e, flipTime_zero, spacePart_flipTime]
    exact ⟨fun h3 h4 ↦ by linarith [h2 (by linarith) (by linarith)], fun h3 h4 ↦ by linarith [h1 (by linarith) (by linarith)]⟩

/-- **Sbierski 1711.11380, Proposition 2.2, and 2312.07443, Proposition 2.1, for the past boundary**: « a past boundary chart around `p` » (2312.07443, `:1058–1059`). -/
theorem exists_isPastBoundaryChart (X : τ.IsExtensionOfClass gM l k ι) (hd : finrank ℝ E' = d + 1) (hS : Preperfect S) (hSm : τ.IsMetOnce ∞ S) {p : M} (hp : p ∈ τ.pastBoundary gM ι)
    {δ : ℝ} (hδ : 0 < δ) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ ε₀ > 0, ∃ r > 0, ∀ ε₁ ∈ Ioc 0 r, ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : OpenPartialHomeomorph M (CoordSpace d)),
      IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p ∧ ψ.source ⊆ O := by
  obtain ⟨ε₀, h1, r, h2, h3⟩ := exists_isFutureBoundaryChart (X.congr τ.reverse) hd hS hSm.reverse hp hδ hO
  refine ⟨ε₀, h1, r, h2, fun ε₁ hε₁ ↦ ?_⟩
  obtain ⟨f, ψ, h4, h5⟩ := h3 ε₁ hε₁
  exact ⟨_, _, h4.flip, h5⟩

/-- **The same with a Cauchy hypersurface `Σ`** of `N` (Sbierski 1507.00601, Definition 2.12), as the print has it. -/
theorem exists_isPastBoundaryChart_of_isCauchyHypersurface {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type*} [TopologicalSpace Sig] [ChartedSpace F Sig] {j : Sig → N}
    (X : τ.IsExtensionOfClass gM l k ι) (hd : finrank ℝ E' = d + 1) (hj : τ.IsCauchyHypersurface F j) {p : M} (hp : p ∈ τ.pastBoundary gM ι) {δ : ℝ} (hδ : 0 < δ) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ ε₀ > 0, ∃ r > 0, ∀ ε₁ ∈ Ioc 0 r, ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : OpenPartialHomeomorph M (CoordSpace d)),
      IsPastBoundaryChart gM ι τ (range j) δ ε₀ ε₁ f ψ p ∧ ψ.source ⊆ O :=
  exists_isPastBoundaryChart X hd (hj.isEmbeddedHypersurface.preperfect X.setting_source.two_le_finrank) hj.isMetOnce hp hδ hO

/-- The same for the future boundary. -/
theorem exists_isFutureBoundaryChart_of_isCauchyHypersurface {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type*} [TopologicalSpace Sig] [ChartedSpace F Sig] {j : Sig → N}
    (X : τ.IsExtensionOfClass gM l k ι) (hd : finrank ℝ E' = d + 1) (hj : τ.IsCauchyHypersurface F j) {p : M} (hp : p ∈ τ.futureBoundary gM ι) {δ : ℝ} (hδ : 0 < δ) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ ε₀ > 0, ∃ r > 0, ∀ ε₁ ∈ Ioc 0 r, ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : OpenPartialHomeomorph M (CoordSpace d)),
      IsFutureBoundaryChart gM ι τ (range j) δ ε₀ ε₁ f ψ p ∧ ψ.source ⊆ O :=
  exists_isFutureBoundaryChart X hd (hj.isEmbeddedHypersurface.preperfect X.setting_source.two_le_finrank) hj.isMetOnce hp hδ hO

end Lorentz
