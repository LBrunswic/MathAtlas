import GX.Lorentz.FuchsianSpacetime
import GX.BBS.ConeSliceSmooth
import GX.Lorentz.SmoothSlices

/-!
# Cylindrical neighbourhoods of a point of a particle and of the interaction `p₀` in `e(Σ)`, isometric off the cones (BBS § 7.2)

Target `T-bbs-s7-surgery-cor` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N69 § 3); `l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`, standard axioms only.

`bbscor:hs_sphere_lemma_surgery_key_spacetime` — `colI_v1.tex:3042`, marked in `GX/BBS/AcausalSlice.lean`, for an acausal slice (DEC-389); here the slice is a Cauchy surface, and so are `S₋`, `S₊`. See SCOPE.

> Let $\Sigma$ be a HS-sphere as in Lemma \ref{surgery-key}. Given an $AdS$ spacetime $M$ homeomorphic to $S\times\mathbb R$ containing a particle of angle $\theta$, let us fix a point $p$ on it and suppose that a spacelike slice through $p$ exists.
> There is a cylindrical neighborhood $C$ of $p$ and a cylindrical neighborhood $C_0$ of the interaction point $p_0$ in $e(\Sigma)$ such that $C\setminus ( I^+(p)\cup I^-(p))$ is isometric to $C_0\setminus(I^+(p_0)\cup I^-(p_0))$. (l.3043–3050)
>
> $U$ is topologically a ball; $\partial_\pm C:=\partial U\cap I^\pm(p)$ is a spacelike disk; there are two disjoint closed spacelike slices $S_-, S_+$ homeomorphic to $S$ such that $S_-\subset I^-(S_+)$ and $I^\pm(p)\cap S_\pm= \partial_\pm C$. (l.3023–3027)

## Main declarations

* **`IsCylindricalWith P R T p U`**, the definition of l.3019–3029 on any space, for a class `P` of surfaces and a relation `R` (`y ≪ z`): `I⁺(p) = {y | R p y}`, `I⁻(p) = {y | R y p}`, and `S₋ ⊂ I⁻(S₊)` says that every point of `S₋` is `≪` some point of `S₊`. `IsCylindricalWith.caps_disc`: each cap is a disc contained in a surface of the class.
  * `SingularChartStructure.IsCylindricalFor A R`: `P` is `GX.SingularChartStructure.IsSpacelikeSurface`, `C¹` off the lines. `isCylindricalFor_lt_iff`: for `≪` of a Causality it is the definition of record `GX.SingularChartStructure.IsCylindrical`.
  * `SingularChartStructure.IsSmoothCylindricalFor A R`: `P` is `GX.SmoothGraph.IsSmoothSpacelikeSurface`, `C^∞` off the lines. `IsSmoothCylindricalFor.isCylindricalFor`: it implies the former; for `≪` of a Causality it is `SmoothSlices.IsSmoothCylindrical` (`isSmoothCylindricalFor_lt_iff`).
* **`ownLt B y z`**: an own time-like curve of `e(Σ)` goes from `y` to `z` (DEC-331). It gives `ownChronFuture`, `ownChronPast` (`setOf_ownLt`, `setOf_ownLt'`).
* **`IsSurgeryPair P P₀ A C T p B x U C₀`**, the conclusion: `U` is cylindrical at `p` for `C` and `T`, `C₀` at the vertex `x` for `ownLt B` and `ℂ`, and there is a homeomorphism of `C₀ ∖ (I⁺(x) ∪ I⁻(x))` on `U ∖ (I⁺(p) ∪ I⁻(p))`, `x ↦ p`, an isometry of record (`GX.SurgeryKey.IsEmbeddingOn`) in both directions.
* **`surgery_corollary_smooth`**, the theorem: all the slices are `C^∞` off the lines, `S₋`, `S₊` in `M` are Cauchy surfaces besides, `U` and `closure C₀` are in any given neighbourhoods; the slice of the hypothesis is any Cauchy surface through `p`, smooth or not. `surgery_corollary_smooth_instance`: its hypotheses hold together, every `θ > 0`, the vertex an interaction with three singular lines.
* `surgery_corollary`: its case for a slice of record, `C¹`, with countably many components, and the slices of the conclusion of record.
* **For any classes of slices.** `isSurgeryPair_of`: from a `GX.SliceFlat.IsFlatCylinder` and a `GX.ConeSlice.IsConeSlice` of the same size, whose slices are in the classes `P`, `P₀`. `exists_isSurgeryPair_of`: the same in given neighbourhoods.
* `nonempty_susp_homeo`: `e(Σ) ≃ₜ ℂ × ℝ`, « homeomorphic to `S × ℝ` » (l.3020) for `S = ℂ`.

## The proof

`ConeSliceSmooth.cone_slice_smooth` gives a collar `Ψ` of the vertex in `𝒫_θ`, `x ↦ (0, apex)`, and `C₀` for all `0 < δ < r ≤ r₀`, with `Ψ` an embedding of record of `C₀ ∖ (I⁺ ∪ I⁻)` onto `{|t| < δ, σ < r, |t| ≤ σ}`. `GX.ParticleChart.exists_isIso_particle` gives a chart `g` into `𝒫_θ` with `g p = (0, apex)`; `SmoothSlices.exists_smooth_flat_cylinders_of_isTopCauchySurfaceFor` the tube `U = g⁻¹{|t| < δ, σ < r}` for all `0 < δ < r ≤ r₁`, with `g(U ∖ (I⁺ ∪ I⁻))` the same set. Take `r = min r₀ r₁`, `δ = r/2`; the bijection is `g⁻¹ ∘ Ψ` (`GX.SliceFlat.IsFlatCylinder.exists_homeo`).

## Hypothesis checklist

| the paper | here |
|---|---|
| `Σ` as in Lemma surgery-key, `C₊` of elliptic structure of angle `θ` | ✓ the terms of `GX.SurgeryKey.surgery_key` (DEC-330, DEC-335) |
| the interaction point `p₀` of `e(Σ)` | ⚠ weakened: the vertex, for every lifted structure `B` of `Σ`; that it is an interaction is not asked |
| `M` an AdS spacetime | ⚠ read (DEC-389 (c)): a Hausdorff particle structure at `κ = −1` with its Causality of record |
| `M` homeomorphic to `S × ℝ` | ⚠ read: `T ≃ₜ S₀`, `T` is the printed `S`, `S₀` the slice (DEC-292), see SCOPE (f); `M ≃ₜ T × ℝ` is neither assumed nor claimed |
| `p` on a particle of angle `θ` | ✓ `p` is on a time-like singular line of cone angle `θ`, every `θ > 0` |
| a space-like slice through `p` | ⚠ read: a Cauchy surface `S₀ ∋ p` (DEC-292), which is more than a space-like surface; then weakened: smooth or not (`GX.CauchySmoothing.IsTopCauchySurfaceFor`, DEC-337 (a)) |
| (not printed) | ⚠ strengthened: `SecondCountableTopology M` (as DEC-337 (c)); it is the same as `S₀` second countable (`GX.CauchySmoothing.secondCountable_iff`), and follows from countably many components for a slice of record |
| `C`, `C₀` cylindrical, « smooth » slices (l.2369) | ✓ for `C`, the definition of record with `C^∞` slices; for `C₀` the same clauses with the own time-like curves, see SCOPE (b) |
| « isometric » | ✓ as in DEC-335 (a), in both directions, the light cones and the point `p₀ ↦ p` included |

## SCOPE (disclosed)

* **(a) The class of `M`**: no line of `M` but particles, that is time-like lines, of any cone angle, `≥ 2π` included (DEC-389 (c)).
* **(b) « Cylindrical » at `p₀`.** The text defines the word in a spacetime `≃ S × ℝ` and uses it in `e(Σ)`, where `p₀` has no chart. Here the clauses are the printed ones, the relation is `ownLt B`, the curves of DEC-331 (a), and `S = ℂ`; by hand, no other surface `S` has `S × ℝ ≃ e(Σ)`. This is the reading of DEC-389 (g).
* **(c) « Smooth »** is `C^∞` off the lines; at the points of the lines the slices have the clauses of l.2368 only (DEC-337 (d)).
* **(d) Nothing at the vertex** is said by « isometric », but that the map is a topological embedding and that `p₀`, `p` are both singular (DEC-335 (a)).
* **(e) Not here**: the glued spacetime of l.3053–3060; any property in the large of the slices `S±⁰` of `e(Σ)`, which are not said to be Cauchy surfaces; that the isometry sends the light cone of `p₀` to that of `p`.
* **(f) `M ≃ S × ℝ` alone does not give `S₀ ≃ S`**: by hand, a torus less a point and a sphere less three points have homeomorphic products with `ℝ`. The `S` of the conclusion is the type of the slice of the hypothesis.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the strict imports (DEC-33). The proof of the assembly is that of `campaign/T-bbs-s7-cone-slice/AUDIT-1.json`, rearranged.
-/

noncomputable section

open Set Filter Topology Metric
open GX.AnnulusIso GX.EndsProjective GX.SurgeryKey GX.SphHemiCone GX.SliceFlat GX.ParticleChart GX.ConeSlice GX.SmoothGraph GX.CauchySmoothing

namespace GX

/-! ## 1. « Cylindrical », for a class of surfaces and a relation -/

/-- **Cylindrical neighbourhood** (l.3019–3029), for a class `P` of surfaces and a relation `R` on the points, `R y z` being « `y ≪ z` »: `U ∋ p` is open and a ball; the caps `∂U ∩ {y | p ≪ y}`, `∂U ∩ {y | y ≪ p}` are discs; there are disjoint `S₋`, `S₊` in the class, homeomorphic to `T`, every point of `S₋` being `≪` a point of `S₊`, with `I^±(p) ∩ S± = ∂U ∩ I^±(p)`. -/
def IsCylindricalWith {M : Type*} [TopologicalSpace M] (P : Set M → Prop) (R : M → M → Prop) (T : Type*) [TopologicalSpace T] (p : M) (U : Set M) : Prop :=
  IsOpen U ∧ p ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 3)) ∧
    Nonempty (↥(frontier U ∩ {y | R p y}) ≃ₜ ℂ) ∧ Nonempty (↥(frontier U ∩ {y | R y p}) ≃ₜ ℂ) ∧
    ∃ Sm Sp : Set M, P Sm ∧ P Sp ∧ Disjoint Sm Sp ∧
      Nonempty (Sm ≃ₜ T) ∧ Nonempty (Sp ≃ₜ T) ∧ (∀ y ∈ Sm, ∃ z ∈ Sp, R y z) ∧
      {y | R p y} ∩ Sp = frontier U ∩ {y | R p y} ∧ {y | R y p} ∩ Sm = frontier U ∩ {y | R y p}

section Definition

variable {M : Type*} [TopologicalSpace M] {P Q : Set M → Prop} {R : M → M → Prop} {T : Type*} [TopologicalSpace T] {p : M} {U : Set M}

/-- A larger class of surfaces gives a weaker notion. -/
theorem IsCylindricalWith.mono (h : IsCylindricalWith P R T p U) (hPQ : ∀ S, P S → Q S) : IsCylindricalWith Q R T p U := by
  obtain ⟨h1, h2, h3, h4, h5, Sm, Sp, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, Sm, Sp, hPQ _ h6, hPQ _ h7, h8⟩

theorem IsCylindricalWith.mem_nhds (h : IsCylindricalWith P R T p U) : U ∈ 𝓝 p :=
  h.1.mem_nhds h.2.1

/-- **« Spacelike disk »** (l.3024): each cap is a disc contained in a surface of the class. -/
theorem IsCylindricalWith.caps_disc (h : IsCylindricalWith P R T p U) :
    (Nonempty (↥(frontier U ∩ {y | R p y}) ≃ₜ ℂ) ∧ ∃ Sp, P Sp ∧ frontier U ∩ {y | R p y} ⊆ Sp) ∧
      (Nonempty (↥(frontier U ∩ {y | R y p}) ≃ₜ ℂ) ∧ ∃ Sm, P Sm ∧ frontier U ∩ {y | R y p} ⊆ Sm) := by
  obtain ⟨-, -, -, h4, h5, Sm, Sp, h6, h7, -, -, -, -, h8, h9⟩ := h
  exact ⟨⟨h4, Sp, h7, h8 ▸ inter_subset_right⟩, h5, Sm, h6, h9 ▸ inter_subset_right⟩

variable {κ : ℝ}

/-- **Cylindrical, for a relation**, on a singular κ-structure: the slices are space-like surfaces of record, `C¹` off the lines (DEC-257 (d)). -/
def SingularChartStructure.IsCylindricalFor (A : SingularKStructure κ M) (R : M → M → Prop) (T : Type*) [TopologicalSpace T] (p : M) (U : Set M) : Prop :=
  IsCylindricalWith A.IsSpacelikeSurface R T p U

/-- **Cylindrical, for a relation, with smooth slices**: the slices are space-like surfaces, `C^∞` off the lines. -/
def SingularChartStructure.IsSmoothCylindricalFor (A : SingularKStructure κ M) (R : M → M → Prop) (T : Type*) [TopologicalSpace T] (p : M) (U : Set M) : Prop :=
  IsCylindricalWith (IsSmoothSpacelikeSurface A) R T p U

variable {A : SingularKStructure κ M} {C : Causal.Causality M}

/-- With `C^∞` slices it is cylindrical with slices of record. -/
theorem SingularChartStructure.IsSmoothCylindricalFor.isCylindricalFor (h : SingularChartStructure.IsSmoothCylindricalFor A R T p U) : SingularChartStructure.IsCylindricalFor A R T p U :=
  IsCylindricalWith.mono h fun _ hS => (isSmoothSpacelikeSurface_iff.1 hS).1

/-- **For `≪` of a Causality it is the definition of record** `GX.SingularChartStructure.IsCylindrical`. -/
theorem isCylindricalFor_lt_iff : SingularChartStructure.IsCylindricalFor A (C.lt ⊤) T p U ↔ A.IsCylindrical C T p U := by
  have e1 : C.Iplus ⊤ {p} = {y | C.lt ⊤ p y} := by ext y; simp [Causal.Precausality.Iplus]
  have e2 : C.Iminus ⊤ {p} = {y | C.lt ⊤ y p} := by ext y; simp [Causal.Precausality.Iminus]
  unfold SingularChartStructure.IsCylindricalFor IsCylindricalWith GX.SingularChartStructure.IsCylindrical
  rw [e1, e2]
  rfl

/-- With `C^∞` slices, for `≪` of a Causality, it implies the definition of record. -/
theorem SingularChartStructure.IsSmoothCylindricalFor.isCylindrical (h : SingularChartStructure.IsSmoothCylindricalFor A (C.lt ⊤) T p U) : A.IsCylindrical C T p U :=
  isCylindricalFor_lt_iff.1 h.isCylindricalFor

/-- With `C^∞` slices, for `≪` of a Causality, it is `SmoothSlices.IsSmoothCylindrical`. -/
theorem isSmoothCylindricalFor_lt_iff {A : SingularKStructure (-1) M} : SingularChartStructure.IsSmoothCylindricalFor A (C.lt ⊤) T p U ↔ SmoothSlices.IsSmoothCylindrical A C T p U := by
  have e1 : C.Iplus ⊤ {p} = {y | C.lt ⊤ p y} := by ext y; simp [Causal.Precausality.Iplus]
  have e2 : C.Iminus ⊤ {p} = {y | C.lt ⊤ y p} := by ext y; simp [Causal.Precausality.Iminus]
  unfold SingularChartStructure.IsSmoothCylindricalFor IsCylindricalWith SmoothSlices.IsSmoothCylindrical
  rw [e1, e2]
  rfl

end Definition

namespace SurgeryCorollary

universe u

variable {S : Type u} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {x : Susp S}

/-! ## 2. The relation in `e(Σ)`, and the pair of neighbourhoods -/

/-- `y ≪ z` in `e(Σ)`: an own time-like curve goes from `y` to `z` (DEC-331 (a)). -/
def ownLt (B : LiftedSingularHSStructure S) (y z : Susp S) : Prop := z ∈ B.ownChronFuture (-1) y

theorem setOf_ownLt : {y | ownLt B x y} = B.ownChronFuture (-1) x := rfl

theorem setOf_ownLt' : {y | ownLt B y x} = B.ownChronPast (-1) x := rfl

/-- **The conclusion of the corollary** (l.3046–3050), for classes `P`, `P₀` of slices in `M` and in `e(Σ)`: `U` is cylindrical at `p`, for the Causality `C` and the type `T`; `C₀` is cylindrical at the vertex `x`, for the own time-like curves and `ℂ`; and `C₀ ∖ (I⁺(x) ∪ I⁻(x))` is isometric to `U ∖ (I⁺(p) ∪ I⁻(p))`, `x ↦ p`: a homeomorphism `Θ` which is, as its inverse, an embedding of record of a subset (DEC-335 (a)). -/
structure IsSurgeryPair {M : Type*} [TopologicalSpace M] (P : Set M → Prop) (P₀ : Set (Susp S) → Prop) (A : SingularKStructure (-1) M) (C : Causal.Causality M) (T : Type*) [TopologicalSpace T] (p : M) (B : LiftedSingularHSStructure S) (x : Susp S) (U : Set M) (C₀ : Set (Susp S)) : Prop where
  cylindrical : IsCylindricalWith P (C.lt ⊤) T p U
  cylindrical_vertex : IsCylindricalWith P₀ (ownLt B) ℂ x C₀
  isometric : ∃ Θ : (C₀ \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x) : Set (Susp S)) ≃ₜ (U \ (C.Iplus ⊤ {p} ∪ C.Iminus ⊤ {p}) : Set M),
    IsEmbeddingOn (B.kSuspStructure (-1)) _ A (fun z => (Θ z : M)) ∧
      IsEmbeddingOn A _ (B.kSuspStructure (-1)) (fun w => (Θ.symm w : Susp S)) ∧
      ∃ hx : x ∈ C₀ \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x), (Θ ⟨x, hx⟩ : M) = p

section Assembly

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {T : Type*} [TopologicalSpace T] {p : M} {U : Set M} {C₀ : Set (Susp S)} {P Q : Set M → Prop} {P₀ Q₀ : Set (Susp S) → Prop}

/-- Larger classes of slices give a weaker statement. -/
theorem IsSurgeryPair.mono (h : IsSurgeryPair P P₀ A C T p B x U C₀) (h1 : ∀ S, P S → Q S) (h2 : ∀ S, P₀ S → Q₀ S) : IsSurgeryPair Q Q₀ A C T p B x U C₀ :=
  ⟨h.cylindrical.mono h1, h.cylindrical_vertex.mono h2, h.isometric⟩

variable {θ : ℝ} [Fact (0 < θ)] {t₀ : ℝ} {N : Set S} {Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ} {δ r : ℝ}

/-- The `C₀` of a `GX.ConeSlice.IsConeSlice` is cylindrical at the vertex, for any class that has its two slices. -/
theorem isCylindricalWith_of_isConeSlice {Sm Sp : Set (Susp S)} (h : IsConeSlice B x t₀ N Ψ δ r Sm Sp C₀) (hm : P₀ Sm) (hp : P₀ Sp) : IsCylindricalWith P₀ (ownLt B) ℂ x C₀ :=
  ⟨h.isOpen, h.mem, h.ball, h.cap_future_homeo, h.cap_past_homeo, Sm, Sp, hm, hp, h.disjoint, h.homeo_past, h.homeo_future, h.joined, h.cap_future, h.cap_past⟩

omit [Fact (0 < θ)] in
/-- The tube of a `GX.SliceFlat.IsFlatCylinder` is cylindrical at `p`, for any class that has its two slices. -/
theorem isCylindricalWith_of_isFlatCylinder {g : OpenPartialHomeomorph M (ParticleSpace θ)} {ρ : ℝ} {S' Sm Sp : Set M} (h : IsFlatCylinder A C T g p t₀ ρ δ r S' Sm Sp) (hm : P Sm) (hp : P Sp) : IsCylindricalWith P (C.lt ⊤) T p (particleTube g t₀ δ r) := by
  have e1 : C.Iplus ⊤ {p} = {y | C.lt ⊤ p y} := by ext y; simp [Causal.Precausality.Iplus]
  have e2 : C.Iminus ⊤ {p} = {y | C.lt ⊤ y p} := by ext y; simp [Causal.Precausality.Iminus]
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h.isCylindrical
  have h6 := h.frontier_future
  have h7 := h.frontier_past
  rw [e1] at h4 h6
  rw [e2] at h5 h7
  refine ⟨h1, h2, h3, h4, h5, Sm, Sp, hm, hp, h.slices.disjoint, h.slices.homeo_past, h.slices.homeo_future, fun y hy => ?_, h6, h7⟩
  simpa [Causal.Precausality.Iminus] using h.slices.past_subset hy

/-- **The assembly, for any classes of slices**: a flat cylinder at `p` and a cylinder at the vertex, of the same `t₀`, `δ`, `r`, whose slices are in the classes `P`, `P₀`. -/
theorem isSurgeryPair_of {g : OpenPartialHomeomorph M (ParticleSpace θ)} (hg : A.IsIso (particleStructure θ) g) (hpg : p ∈ g.source) (h0 : g p = (t₀, apex))
    {ρ : ℝ} {S' Sm Sp : Set M} (h : IsFlatCylinder A C T g p t₀ ρ δ r S' Sm Sp) (hm : P Sm) (hp : P Sp)
    {Sm₀ Sp₀ : Set (Susp S)} (h' : IsConeSlice B x t₀ N Ψ δ r Sm₀ Sp₀ C₀) (hm' : P₀ Sm₀) (hp' : P₀ Sp₀) :
    IsSurgeryPair P P₀ A C T p B x (particleTube g t₀ δ r) C₀ := by
  obtain ⟨hsub, hxx, e1, e2, e3⟩ := h'.emb
  obtain ⟨Θ, f1, f2, f3⟩ := h.exists_homeo hg e1 e2
  refine ⟨isCylindricalWith_of_isFlatCylinder h hm hp, isCylindricalWith_of_isConeSlice h' hm' hp', Θ, f2, f3, hxx, ?_⟩
  have := f1 ⟨x, hxx⟩
  rw [e3, ← h0] at this
  exact g.injOn (Θ ⟨x, hxx⟩).2.1.1 hpg this

/-- **The assembly in given neighbourhoods.** If, for `δ < r` small, there are at `p` flat cylinders with slices in `P`, and at the vertex cylinders with slices in `P₀`, both arbitrarily small, then there are arbitrarily small pairs as in the corollary. -/
theorem exists_isSurgeryPair_of {g : OpenPartialHomeomorph M (ParticleSpace θ)} (hg : A.IsIso (particleStructure θ) g) (hpg : p ∈ g.source) (h0 : g p = (t₀, apex))
    (hM : ∀ O ∈ 𝓝 p, ∃ r₁, 0 < r₁ ∧ ∀ δ r, 0 < δ → δ < r → r ≤ r₁ → particleTube g t₀ δ r ⊆ O ∧
      ∃ (ρ : ℝ) (S' Sm Sp : Set M), IsFlatCylinder A C T g p t₀ ρ δ r S' Sm Sp ∧ P Sm ∧ P Sp)
    (hV : ∀ O₀ ∈ 𝓝 x, ∃ r₀, 0 < r₀ ∧ ∀ δ r, 0 < δ → δ < r → r ≤ r₀ →
      ∃ Sm Sp C₀ : Set (Susp S), IsConeSlice B x t₀ N Ψ δ r Sm Sp C₀ ∧ closure C₀ ⊆ O₀ ∧ P₀ Sm ∧ P₀ Sp) :
    ∀ O ∈ 𝓝 p, ∀ O₀ ∈ 𝓝 x, ∃ (U : Set M) (C₀ : Set (Susp S)), U ⊆ O ∧ closure C₀ ⊆ O₀ ∧ IsSurgeryPair P P₀ A C T p B x U C₀ := by
  intro O hO O₀ hO₀
  obtain ⟨r₁, m1, m2⟩ := hM O hO
  obtain ⟨r₀, k1, k2⟩ := hV O₀ hO₀
  have hr : 0 < min r₀ r₁ := lt_min k1 m1
  obtain ⟨Sm₀, Sp₀, C₀, c1, c2, c3, c4⟩ := k2 (min r₀ r₁ / 2) (min r₀ r₁) (half_pos hr) (half_lt_self hr) (min_le_left _ _)
  obtain ⟨n1, ρ, S', Sm, Sp, n2, n3, n4⟩ := m2 (min r₀ r₁ / 2) (min r₀ r₁) (half_pos hr) (half_lt_self hr) (min_le_right _ _)
  exact ⟨_, C₀, n1, c2, isSurgeryPair_of hg hpg h0 n2 n3 n4 c1 c3 c4⟩

end Assembly

/-! ## 3. The corollary -/

/-- **The corollary** (l.3042–3050), with slices `C^∞` off the lines. `Σ = (S, A₀)` is a causally regular HS-sphere with elliptic singularities only, `Cp` the circle of photons which bounds its future hyperbolic part, with a lifted holonomy `f` elliptic or central of angle `θ`: the hypotheses of `GX.SurgeryKey.surgery_key`.
`M` is a Hausdorff, second countable particle structure at `κ = −1`, `C` its Causality of record, `S₀ ∋ p` a Cauchy surface, smooth or not, homeomorphic to `T`; `p` is on a particle, a time-like singular line, of cone angle `θ`. Then `Σ` has lifted structures `B`, and for each of them, `x` the vertex of `e(Σ)`, and any neighbourhoods `O` of `p` and `O₀` of `x`, there are `U ⊆ O` cylindrical at `p` and `C₀`, `closure C₀ ⊆ O₀`, cylindrical at `x` for the own time-like curves, both with `C^∞` slices, with `C₀ ∖ (I⁺(x) ∪ I⁻(x))` isometric to `U ∖ (I⁺(p) ∪ I⁻(p))`, `x ↦ p` (`IsSurgeryPair`). The slices of `U` may be taken to be smooth Cauchy surfaces: this is the class in the last clause. -/
theorem surgery_corollary_smooth {θ : ℝ} {A₀ : SingularHSStructure S} {T₀ Hm Hp Cm Cp : Set S} {f : GTilde} (hA₀ : IsRegularSphere A₀) (hP : Thierry.RegularPicture A₀ T₀ Hm Hp Cm Cp) (hf : HasHolonomy A₀ Cp f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hθ : GTilde.angle f = θ)
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} (hA : A.IsParticleStructure) {S₀ : Set M} (hS : IsTopCauchySurfaceFor A C S₀)
    {T : Type*} [TopologicalSpace T] (hT : Nonempty (S₀ ≃ₜ T)) {p : M} (hpS : p ∈ S₀)
    {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData} (hv : A.IsSingLinePointVia p Δ) (hq : Causal.Flat.minkQ (Γ.pt : Causal.Minkowski 2) < 0) (hΓ : Γ.coneAngle = θ) :
    (∃ B : LiftedSingularHSStructure S, B.toSingular = A₀ ∧ IsLiftedSingularHSSurface S B) ∧
      ∀ B : LiftedSingularHSStructure S, B.toSingular = A₀ → IsLiftedSingularHSSurface S B → ∀ x ∈ (Susp.O : Set (Susp S)), ∀ O ∈ 𝓝 p, ∀ O₀ ∈ 𝓝 x,
        ∃ (U : Set M) (C₀ : Set (Susp S)), U ⊆ O ∧ closure C₀ ⊆ O₀ ∧
          SingularChartStructure.IsSmoothCylindricalFor A (C.lt ⊤) T p U ∧
          SingularChartStructure.IsSmoothCylindricalFor (B.kSuspStructure (-1)) (ownLt B) ℂ x C₀ ∧
          IsSurgeryPair (IsSmoothCauchySurfaceFor A C) (IsSmoothSpacelikeSurface (B.kSuspStructure (-1))) A C T p B x U C₀ := by
  obtain ⟨h1, h0, h2⟩ := ConeSliceSmooth.cone_slice_smooth hA₀ hP hf he hθ
  refine ⟨h1, fun B hB hB' x hx O hO O₀ hO₀ => ?_⟩
  haveI : Fact (0 < θ) := ⟨h0⟩
  obtain ⟨N, Ψ, -, -, -, -, h3⟩ := h2 B hB hB' x hx 0
  obtain ⟨g, g1, -, g2, g3⟩ := exists_isIso_particle hv hq hΓ (O := univ) univ_mem 0
  obtain ⟨U, C₀, k1, k2, k3⟩ := exists_isSurgeryPair_of (P := IsSmoothCauchySurfaceFor A C) (P₀ := IsSmoothSpacelikeSurface (B.kSuspStructure (-1))) (C := C) (T := T) g3 g1 g2 (fun O hO => by
      obtain ⟨H, ρ, r₁, -, -, -, -, -, m1, -, m2⟩ := SmoothSlices.exists_smooth_flat_cylinders_of_isTopCauchySurfaceFor hA hS g3 hT hpS g1 g2 isOpen_univ (subset_univ _) hO
      refine ⟨r₁, m1, fun δ r d1 d2 d3 => ?_⟩
      obtain ⟨n1, Sm, Sp, n2, n3, -, n4⟩ := m2 δ r d1 d2 d3
      exact ⟨n1, ρ, _, Sm, Sp, n4, n2, n3⟩) (fun O₀ hO₀ => by
      obtain ⟨r₀, m1, -, m2⟩ := h3 O₀ hO₀
      refine ⟨r₀, m1, fun δ r d1 d2 d3 => ?_⟩
      obtain ⟨Sm, Sp, C₀, c1, c2⟩ := m2 δ r d1 d2 d3
      exact ⟨Sm, Sp, C₀, c1.toIsConeSlice, c2, c1.smooth_past, c1.smooth_future⟩) O hO O₀ hO₀
  exact ⟨U, C₀, k1, k2, k3.cylindrical.mono fun _ h => isSmoothSpacelikeSurface_iff.2 ⟨h.1.2.1, h.2⟩, k3.cylindrical_vertex, k3⟩

/-- **The corollary for a slice of record**: `S₀` a Cauchy surface of record, `C¹` off the lines, with countably many components (which makes `M` second countable), and the slices of the conclusion of record. It is a case of `surgery_corollary_smooth`, whose conclusion is stronger. -/
theorem surgery_corollary {θ : ℝ} {A₀ : SingularHSStructure S} {T₀ Hm Hp Cm Cp : Set S} {f : GTilde} (hA₀ : IsRegularSphere A₀) (hP : Thierry.RegularPicture A₀ T₀ Hm Hp Cm Cp) (hf : HasHolonomy A₀ Cp f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hθ : GTilde.angle f = θ)
    {M : Type*} [TopologicalSpace M] [T2Space M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} (hA : A.IsParticleStructure) {S₀ : Set M} (hS : A.IsCauchySurfaceFor C S₀) [Countable (ConnectedComponents S₀)]
    {T : Type*} [TopologicalSpace T] (hT : Nonempty (S₀ ≃ₜ T)) {p : M} (hpS : p ∈ S₀)
    {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData} (hv : A.IsSingLinePointVia p Δ) (hq : Causal.Flat.minkQ (Γ.pt : Causal.Minkowski 2) < 0) (hΓ : Γ.coneAngle = θ) :
    (∃ B : LiftedSingularHSStructure S, B.toSingular = A₀ ∧ IsLiftedSingularHSSurface S B) ∧
      ∀ B : LiftedSingularHSStructure S, B.toSingular = A₀ → IsLiftedSingularHSSurface S B → ∀ x ∈ (Susp.O : Set (Susp S)), ∀ O ∈ 𝓝 p, ∀ O₀ ∈ 𝓝 x,
        ∃ (U : Set M) (C₀ : Set (Susp S)), U ⊆ O ∧ closure C₀ ⊆ O₀ ∧ A.IsCylindrical C T p U ∧
          SingularChartStructure.IsCylindricalFor (B.kSuspStructure (-1)) (ownLt B) ℂ x C₀ ∧
          IsSurgeryPair A.IsSpacelikeSurface (B.kSuspStructure (-1)).IsSpacelikeSurface A C T p B x U C₀ := by
  haveI := GX.SlicePushOffSeq.secondCountableTopology_of_isCauchySurfaceFor hA hS
  obtain ⟨h1, h2⟩ := surgery_corollary_smooth hA₀ hP hf he hθ hA (isTopCauchySurfaceFor_of_record hS) hT hpS hv hq hΓ
  refine ⟨h1, fun B hB hB' x hx O hO O₀ hO₀ => ?_⟩
  obtain ⟨U, C₀, k1, k2, k3, k4, k5⟩ := h2 B hB hB' x hx O hO O₀ hO₀
  exact ⟨U, C₀, k1, k2, k3.isCylindrical, k4.isCylindricalFor, k5.mono (fun _ h => h.1.2.1) fun _ h => (isSmoothSpacelikeSurface_iff.1 h).1⟩

/-- **Instance**, every `θ > 0`: `M = ℝ × HypPlaneCone θ` with its static Causality, `S₀ = {t = 0}`, `p = (0, apex)` on the particle of cone angle `θ`; `Σ` the sphere with three singular points of `GX.AnnulusCollar.instance_collar`, the vertex an interaction. All the hypotheses of `surgery_corollary_smooth` at once, those of `surgery_corollary` too, and one pair `U`, `C₀` as in the conclusion of the former. -/
theorem surgery_corollary_smooth_instance (θ : ℝ) (hθ : 0 < θ) : haveI : Fact (0 < θ) := ⟨hθ⟩
    let A := (HypPlaneCone.selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    let S₀ : Set (ℝ × HypPlaneCone θ) := {x | x.1 = 0}
    let p : ℝ × HypPlaneCone θ := (0, HypPlaneCone.apex)
    T2Space (ℝ × HypPlaneCone θ) ∧ SecondCountableTopology (ℝ × HypPlaneCone θ) ∧ A.IsParticleStructure ∧ IsTopCauchySurfaceFor A C S₀ ∧ IsSmoothCauchySurfaceFor A C S₀ ∧ Countable (ConnectedComponents S₀) ∧ p ∈ S₀ ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (Γ : GammaLinkCircle L) (Δ : Γ.DevData), A.IsSingLinePointVia p Δ ∧ Causal.Flat.minkQ (Γ.pt : Causal.Minkowski 2) < 0 ∧ Γ.coneAngle = θ) ∧
    ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (T Hm Hp Cm Cp : Set S) (f : GTilde) (x : Susp S), IsLiftedSingularHSSurface S B ∧ IsRegularSphere B.toSingular ∧ Thierry.RegularPicture B.toSingular T Hm Hp Cm Cp ∧ HasHolonomy B.toSingular Cp f ∧
      (GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) ∧ GTilde.angle f = θ ∧ x ∈ (Susp.O : Set (Susp S)) ∧ (∃ a₁ ∈ B.sing, ∃ a₂ ∈ B.sing, ∃ a₃ ∈ B.sing, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃) ∧ (B.kSuspStructure (-1)).IsInteraction x ∧
      ∃ (U : Set (ℝ × HypPlaneCone θ)) (C₀ : Set (Susp S)), SingularChartStructure.IsSmoothCylindricalFor A (C.lt ⊤) S₀ p U ∧ SingularChartStructure.IsSmoothCylindricalFor (B.kSuspStructure (-1)) (ownLt B) ℂ x C₀ ∧
        IsSurgeryPair (IsSmoothCauchySurfaceFor A C) (IsSmoothSpacelikeSurface (B.kSuspStructure (-1))) A C S₀ p B x U C₀ := by
  haveI : Fact (0 < θ) := ⟨hθ⟩
  intro A C S₀ p
  obtain ⟨⟨h1, h2, h3, h4, h5, -, h6, -⟩, -⟩ := SmoothSlices.smooth_slices_instance (θ := θ) 0
  obtain ⟨-, -, -, -, -, -, -, h7, -⟩ := HypPlaneCone.spacetime_particle_corresponding_singular_self θ
  obtain ⟨L, _, Γ, Δ, a1, a2, a3⟩ := h7 0
  obtain ⟨S, _, B, T, Hm, Hp, Cm, Cp, f, x, hB, hA, hP, hf, he, ha, hx, h3', hI, -⟩ := GX.AnnulusCollar.instance_collar hθ
  haveI := h1; haveI := h2
  have ht := isTopCauchySurfaceFor_of_record h4.1
  obtain ⟨-, k⟩ := surgery_corollary_smooth hA hP hf he ha h3 ht ⟨Homeomorph.refl S₀⟩ h6 a3 a2 a1
  obtain ⟨U, C₀, -, -, k1, k2, k3⟩ := k B rfl hB x hx univ univ_mem univ univ_mem
  exact ⟨h1, h2, h3, ht, h4, h5, h6, ⟨L, _, Γ, Δ, a3, a2, a1⟩, S, _, B, T, Hm, Hp, Cm, Cp, f, x, hB, hA, hP, hf, he, ha, hx, h3', hI, U, C₀, k1, k2, k3⟩

/-- **`e(Σ) ≃ₜ ℂ × ℝ`**, `Σ` a sphere: « homeomorphic to `S × ℝ` » (l.3020) with `S = ℂ`. -/
theorem nonempty_susp_homeo (e : S ≃ₜ Sph2) : Nonempty (Susp S ≃ₜ ℂ × ℝ) := by
  have h : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact ⟨(suspHomeoR3 e).trans h.toHomeomorph⟩

end SurgeryCorollary

end GX
