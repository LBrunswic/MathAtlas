import Lorentz.InitialData

/-!
# The maximal common globally hyperbolic development, in vacuum: Sbierski's Theorems 3.4, 3.6 and 3.13

Target T-loc-vacuum-initial-data (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.
Source: Sbierski, *On the existence of a maximal Cauchy development* (arXiv:1309.7591),
`papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex`: Def 2.4 (`:383`), Theorems 3.4 (`:485`), 3.6 (`:537`), 3.13 (`:708`).

> Given two GHDs $M$ and $M'$ of the same initial data, there exists a unique CGHD $U$ of $M$ and $M'$ with the property that if
> $V$ is another CGHD of $M$ and $M'$, then $U$ is an extension of $V$. (Thm 3.4)

> Let $M$ and $M'$ be GHDs of the same initial data, and say $U$ is a CGHD of $M$ and $M'$. If there are corresponding boundary
> points of $U$ in $M$ and $M'$, then there exists a strictly larger extension of $U$ that is also a CGHD of $M$ and $M'$. In
> particular, $U$ is not the MCGHD of $M$ and $M'$. (Thm 3.6)

> Let $M$ and $M'$ be GHDs of the same initial data, and let $U$ be the MCGHD of $M$ and $M'$. Then $U$ does not have
> corresponding boundary points in $M$ and $M'$. (Thm 3.13)

* `IsCommonGHD K s₁ ι₁ s₂ ι₂ U ψ`: `U ⊆ M₁`, with `ψ : U → M₂`, is a CGHD, Def 2.4. `IsCommonGHD.isGHD`: `U` is then a connected
  development of the same data, of which `M₁` and `M₂` are extensions (Def 2.3).
* `CommonDevelopment.exists_isCommonGHD`: Theorem 2.6, second half, gives one.
* `vacuum_exists_maximal_isCommonGHD`: **Theorem 3.4.** `vacuum_isCommonGHD_exists_larger`: **Theorem 3.6.**
  `vacuum_isCommonGHD_not_corresponds`: **Theorem 3.13.** Without `vacuum_`: the same for a class `P` of metrics.
* `IsCommonGHD.le_of_isMor`: `U` contains `V` as soon as it is an extension of `V`.
* `minkowski_halfSpace_isCommonGHD`, `minkowski_halfSpace_corresponds`: an instance of the hypotheses of Theorem 3.6, the half-space
  `{t < a}` of Minkowski space.

The union of all the common developments is the maximal one, as in the paper; no choice of a maximal element.

## Hypothesis checklist

| paper | here |
|---|---|
| two GHDs of the same initial data | ✓ carried: `IsGHD D`, connected, Hausdorff; the checklist of `InitialData` applies |
| `Ric(g) = 0` | ✓ carried: `IsRicciFlat` |
| Theorem 2.6, second half (Choquet-Bruhat) | `VacuumCommonDevelopment E K`, a hypothesis here, proved in `Lorentz/VacuumUniqueness/Local.lean` |
| `U` a CGHD, a subset of `M` (Def 2.4) | ✓ carried, `IsCommonGHD` |
| « `U` is an extension of `V` » | strengthened in the existence: `V ⊆ U`, and the map of `V` is the restriction of `ψ`; as printed in the uniqueness |
| « unique » | ✓ the same open set, and the same map on it |
| corresponding boundary points (Def 3.5) | ✓ `p ∈ ∂U`, `q ∈ ∂ψ(U)`, `Causal.CBG.Corresponds` |

## SCOPE (disclosed)

* The maps `ψ` are functions on `M₁`; only their values on `U` matter.
* « `U` is the MCGHD » is, in Theorems 3.6 and 3.13, « `U` contains every common development ». It is the same as the printed « `U` is an
  extension of every common development », by `IsCommonGHD.le_of_isMor`.
* `M₁`, `M₂` and `Sig` are in the universe of `E`.
* The theorems on the printed definitions, without the hypothesis, are in `Lorentz/VacuumUniqueness/Theorems.lean`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

open Causal.CBG

universe u v w

/-! ### Common developments inside `M₁`: Def 2.4, Theorems 3.4, 3.6 and 3.13 -/

section Common

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M], Metric E M → Prop}
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K]
  {Sig : Type u} [TopologicalSpace Sig] [ChartedSpace K Sig]

variable (K) in
/-- **`(U, g|_U, ι₁)`, with `ψ : U → M₂`, is a common globally hyperbolic development** of `(M₁, s₁, ι₁)` and `(M₂, s₂, ι₂)`
(Sbierski's second definition of a CGHD, Def 2.4, `Maximal_GHD2.tex:383`): `U ⊆ M₁` is open and globally hyperbolic with the
Cauchy surface `ι₁(Sig)`, and `ψ` is a smooth isometric embedding of `U` in `M₂` that preserves the time orientation, with
`ψ ∘ ι₁ = ι₂`. That `U` is then connected and a development of the same data is `IsCommonGHD.isGHD`. -/
structure IsCommonGHD {M₁ M₂ : Type u} [TopologicalSpace M₁] [TopologicalSpace M₂] (s₁ : (classPreGeometry P).Str M₁)
    (ι₁ : Sig → M₁) (s₂ : (classPreGeometry P).Str M₂) (ι₂ : Sig → M₂) (U : Opens M₁) (ψ : M₁ → M₂) : Prop where
  isDevelopmentOf : letI := s₁.1.cs; haveI := s₁.1.man1; s₁.1.τ.IsDevelopmentOf K U ι₁
  isMor : (classPreGeometry P).IsMor s₁ s₂ U ψ
  injOn : InjOn ψ U
  comp_eq : ψ ∘ ι₁ = ι₂

variable [IsManifold 𝓘(ℝ, K) 1 Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] {D : InitialData K Sig}
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [TopologicalSpace M₂] [T2Space M₂]
  {s₁ : (classPreGeometry P).Str M₁} {s₂ : (classPreGeometry P).Str M₂} {ι₁ : Sig → M₁} {ι₂ : Sig → M₂}
  {U V : Opens M₁} {ψ χ : M₁ → M₂}

omit [IsManifold 𝓘(ℝ, K) 1 Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] in
/-- An open set in which the Cauchy surface of a development is Cauchy is globally hyperbolic. -/
theorem isDevelopmentOf_of_isTimelikeCauchyOn {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) ∞ M] {g : Metric E M} (hg : g.IsCkMetric ∞) {τ : TimeOrientation g}
    {ι : Sig → M} (h : τ.IsDevelopmentOf K ⊤ ι) {A : Opens M} (hA : range ι ⊆ A)
    (hS : τ.IsTimelikeCauchyOn ∞ A (range ι)) : τ.IsDevelopmentOf K A ι :=
  ⟨h.contMDiff, h.isEmbedding, h.isSpacelikeHypersurface, hA,
    Causal.Causality.GloballyHyperbolicOn.of_causallyConvexIn τ.causality_causallyArcConnected h.globallyHyperbolicOn
      (h.isTimelikeCauchyOn.causallyConvexIn (m := ⊤) (by simp) (n := ∞) (k := ∞) (by rfl) (by rfl) hg hS
        (Causal.Causality.globallyHyperbolicOn_top.1 h.globallyHyperbolicOn).1), hS⟩

omit [T2Space M₂] in
/-- **A common development is a development of the same data, connected, and `M₁`, `M₂` are extensions of it**: Def 2.4
gives Def 2.3. -/
theorem IsCommonGHD.isGHD [ConnectedSpace Sig] (hopen : PassesToOpens.{u, u} ∞ ∞ P) (h₁ : IsGHD D s₁ ι₁)
    (h : IsCommonGHD K s₁ ι₁ s₂ ι₂ U ψ) :
    ConnectedSpace U ∧ ∃ κ : Sig → U, IsGHD D (P := P) (M := U) ⟨s₁.1.restrict U, s₁.2.restrict hopen U⟩ κ ∧
      IsExtensionOf s₁ ι₁ (P := P) (M := U) ⟨s₁.1.restrict U, s₁.2.restrict hopen U⟩ κ ∧
      IsExtensionOf s₂ ι₂ (P := P) (M := U) ⟨s₁.1.restrict U, s₁.2.restrict hopen U⟩ κ := by
  letI := s₁.1.cs; haveI := s₁.1.man1; haveI := s₁.1.man; letI := s₂.1.cs; haveI := s₂.1.man1; haveI := s₂.1.man
  have a := isGHD_restrict (D := D) hopen s₁.1.isCk s₁.2 h.isDevelopmentOf h₁.induced_eq h₁.second_eq
  have hi : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hm : s₁.1.τ.IsMorOn s₂.1.τ ∞ U ψ := h.isMor
  refine ⟨TimeOrientation.IsTimelikeCauchyOn.connectedSpace (τ := s₁.1.τ.restrict U) (s₁.1.isCk.restrict U)
    (TimeOrientation.IsDevelopmentOf.isTimelikeCauchyOn (τ := s₁.1.τ.restrict U) a.isPaperDev)
    (isConnected_range (TimeOrientation.IsDevelopmentOf.isEmbedding (τ := s₁.1.τ.restrict U) a.isPaperDev).continuous),
    _, a, ⟨Subtype.val, TimeOrientation.IsMorOn.val s₁.1.τ ∞ hi U ⊤, Subtype.val_injective, rfl⟩,
    ⟨fun y ↦ ψ y, (TimeOrientation.IsMorOn.restrict_iff hi).1 hm, fun x y hxy ↦ Subtype.ext (h.injOn x.2 y.2 hxy), h.comp_eq⟩⟩

omit [FiniteDimensional ℝ E] [T2Space M₁] [T2Space M₂] [IsManifold 𝓘(ℝ, K) 1 Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] in
/-- A common development in the sense of `TimeOrientation.IsCommonDevelopment`. -/
theorem IsCommonGHD.isCommonDevelopment (h₁ : IsPaperDev K s₁ ι₁) (h₂ : IsPaperDev K s₂ ι₂)
    (h : IsCommonGHD K s₁ ι₁ s₂ ι₂ U ψ) :
    letI := s₁.1.cs; haveI := s₁.1.man1; letI := s₂.1.cs; haveI := s₂.1.man1
    s₁.1.τ.IsCommonDevelopment s₂.1.τ ∞ ∞ U ψ (range ι₁) := by
  letI := s₁.1.cs; haveI := s₁.1.man1; letI := s₂.1.cs; haveI := s₂.1.man1
  have a₁ : s₁.1.τ.IsDevelopmentOf K ⊤ ι₁ := h₁
  have a₂ : s₂.1.τ.IsDevelopmentOf K ⊤ ι₂ := h₂
  have b := h.isDevelopmentOf
  refine ⟨h.isMor, h.injOn, Causal.Causality.globallyHyperbolicOn_top.1 a₁.globallyHyperbolicOn,
    Causal.Causality.globallyHyperbolicOn_top.1 a₂.globallyHyperbolicOn, b.range_subset, a₁.isTimelikeCauchyOn,
    b.isTimelikeCauchyOn, ?_⟩
  rw [← range_comp, h.comp_eq]
  exact a₂.isTimelikeCauchyOn

omit [IsManifold 𝓘(ℝ, K) 1 Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] in
/-- Two common developments agree on their intersection (Cor 3.2). -/
theorem IsCommonGHD.eqOn (h₁ : IsPaperDev K s₁ ι₁) (h : IsCommonGHD K s₁ ι₁ s₂ ι₂ U ψ) (h' : IsCommonGHD K s₁ ι₁ s₂ ι₂ V χ) :
    EqOn ψ χ (U ⊓ V : Opens M₁) := by
  letI := s₁.1.cs; haveI := s₁.1.man1; haveI := s₁.1.man; letI := s₂.1.cs; haveI := s₂.1.man1; haveI := s₂.1.man
  haveI : IsManifold 𝓘(ℝ, E) 3 M₂ := .of_le (n := ∞) (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  have a₁ : s₁.1.τ.IsDevelopmentOf K ⊤ ι₁ := h₁
  exact TimeOrientation.eqOn_inf_of_eqOn_isTimelikeCauchyOn rfl (m := ⊤) (by simp) (n := ∞) (k := ∞) (by rfl) (by rfl)
    s₁.1.isCk (s₂.1.isCk.of_le h2i) h2i (Causal.Causality.globallyHyperbolicOn_top.1 a₁.globallyHyperbolicOn).1
    a₁.isTimelikeCauchyOn h.isDevelopmentOf.isTimelikeCauchyOn h'.isDevelopmentOf.isTimelikeCauchyOn h.isMor h'.isMor
    (by rintro _ ⟨x, rfl⟩; exact congrFun (h.comp_eq.trans h'.comp_eq.symm) x)

omit [T2Space M₂] [IsManifold 𝓘(ℝ, K) 1 Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] in
/-- **A common development `U` that is an extension of `V` contains `V`**: an isometric embedding `j : V → U` over `Sig` is the inclusion
(Cor 3.2). So « `U` contains every common development » is « `U` is an extension of every common development », the printed property of
the maximal one. -/
theorem IsCommonGHD.le_of_isMor (h₁ : IsPaperDev K s₁ ι₁) (h : IsCommonGHD K s₁ ι₁ s₂ ι₂ V χ) {j : M₁ → M₁}
    (hj : (classPreGeometry P).IsMor s₁ s₁ V j) (hjU : MapsTo j V U) (hje : j ∘ ι₁ = ι₁) : V ≤ U := by
  letI := s₁.1.cs; haveI := s₁.1.man1; haveI := s₁.1.man
  haveI : IsManifold 𝓘(ℝ, E) 3 M₁ := .of_le (n := ∞) (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  have a₁ : s₁.1.τ.IsDevelopmentOf K ⊤ ι₁ := h₁
  have hC := h.isDevelopmentOf.isTimelikeCauchyOn
  have h3 : EqOn j id (V ⊓ V : Opens M₁) := TimeOrientation.eqOn_inf_of_eqOn_isTimelikeCauchyOn rfl (m := ⊤) (by simp) (n := ∞)
    (k := ∞) (by rfl) (by rfl) s₁.1.isCk (s₁.1.isCk.of_le h2i) h2i
    (Causal.Causality.globallyHyperbolicOn_top.1 a₁.globallyHyperbolicOn).1 a₁.isTimelikeCauchyOn hC hC hj
    (.id s₁.1.τ ∞ V) (by rintro _ ⟨x, rfl⟩; exact congrFun hje x)
  intro x hx
  have h5 := hjU hx
  rwa [h3 ⟨hx, hx⟩] at h5

variable [ConnectedSpace M₁] [ConnectedSpace M₂] [ConnectedSpace Sig]

/-- **Theorem 2.6, second half, gives a common development inside `M₁`** (Def 2.3 gives Def 2.4). -/
theorem CommonDevelopment.exists_isCommonGHD (huniq : CommonDevelopment.{u, w} E K P) (h₁ : IsGHD D s₁ ι₁)
    (h₂ : IsGHD D s₂ ι₂) : ∃ (U : Opens M₁) (ψ : M₁ → M₂), IsCommonGHD K s₁ ι₁ s₂ ι₂ U ψ := by
  obtain ⟨W, _, _, _, t, κ, hW, ⟨f, hf, hfi, hfκ⟩, ⟨f', hf', hfi', hfκ'⟩⟩ := huniq D s₁ s₂ ι₁ ι₂ h₁ h₂
  letI := s₁.1.cs; haveI := s₁.1.man1; haveI := s₁.1.man; letI := s₂.1.cs; haveI := s₂.1.man1; haveI := s₂.1.man
  letI := t.1.cs; haveI := t.1.man1; haveI := t.1.man
  have hi : (∞ : ℕ∞ω) ≠ 0 := by simp
  have b : t.1.τ.IsMorOn s₁.1.τ ∞ ⊤ f := hf
  have b' : t.1.τ.IsMorOn s₂.1.τ ∞ ⊤ f' := hf'
  have c : t.1.τ.IsDevelopmentOf K ⊤ κ := hW.isPaperDev
  have himg : f '' range κ = range ι₁ := by rw [← range_comp, hfκ]
  let A := (b.isEMorphismOn rfl hi).imageOpens ⊤ le_rfl
  have hl : ∀ y, invFunOn f ((⊤ : Opens W) : Set W) (f y) = y := fun y ↦
    hfi.injOn.leftInvOn_invFunOn (show y ∈ ((⊤ : Opens W) : Set W) from trivial)
  refine ⟨A, f' ∘ invFunOn f ((⊤ : Opens W) : Set W), isDevelopmentOf_of_isTimelikeCauchyOn s₁.1.isCk h₁.isPaperDev ?_ ?_,
    b'.comp hi (b.inv rfl hi hfi.injOn) fun _ _ ↦ trivial, ?_, ?_⟩
  · rw [← himg]; exact image_mono (subset_univ _)
  · rw [← himg]; exact c.isTimelikeCauchyOn.image rfl hi b hfi.injOn rfl (subset_univ _)
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hxy
    rw [comp_apply, comp_apply, hl, hl] at hxy
    rw [hfi' hxy]
  · funext x
    rw [comp_apply, ← hfκ, comp_apply, comp_apply, hl]
    exact congrFun hfκ' x

/-- **Theorem 3.4 for a class of metrics** (Sbierski, `Maximal_GHD2.tex:485`): two developments of the same initial data have a
maximal common globally hyperbolic development `(U, ψ)`: it contains every other one, whose map is the restriction of `ψ`. It is
the only common development that is an extension of every other. -/
theorem exists_maximal_isCommonGHD (huniq : CommonDevelopment.{u, w} E K P) (h₁ : IsGHD D s₁ ι₁) (h₂ : IsGHD D s₂ ι₂) :
    ∃ (U : Opens M₁) (ψ : M₁ → M₂), IsCommonGHD K s₁ ι₁ s₂ ι₂ U ψ ∧
      (∀ (V : Opens M₁) (χ : M₁ → M₂), IsCommonGHD K s₁ ι₁ s₂ ι₂ V χ → V ≤ U ∧ EqOn χ ψ V) ∧
      ∀ (U' : Opens M₁) (ψ' : M₁ → M₂), IsCommonGHD K s₁ ι₁ s₂ ι₂ U' ψ' →
        (∀ (V : Opens M₁) (χ : M₁ → M₂), IsCommonGHD K s₁ ι₁ s₂ ι₂ V χ →
          ∃ j : M₁ → M₁, (classPreGeometry P).IsMor s₁ s₁ V j ∧ InjOn j V ∧ MapsTo j V U' ∧ j ∘ ι₁ = ι₁) →
        U' = U ∧ EqOn ψ' ψ U := by
  classical
  haveI := classPreGeometry_secondCountable s₁
  letI := s₁.1.cs; haveI := s₁.1.man1; haveI := s₁.1.man; letI := s₂.1.cs; haveI := s₂.1.man1; haveI := s₂.1.man
  haveI : IsManifold 𝓘(ℝ, E) 3 M₁ := .of_le (n := ∞) (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  have hi : (∞ : ℕ∞ω) ≠ 0 := by simp
  have a₁ : s₁.1.τ.IsDevelopmentOf K ⊤ ι₁ := h₁.isPaperDev
  have a₂ : s₂.1.τ.IsDevelopmentOf K ⊤ ι₂ := h₂.isPaperDev
  let J := {p : Opens M₁ × (M₁ → M₂) // IsCommonGHD K s₁ ι₁ s₂ ι₂ p.1 p.2}
  obtain ⟨U₀, ψ₀, h₀⟩ := huniq.exists_isCommonGHD h₁ h₂
  let U : Opens M₁ := ⨆ p : J, p.1.1
  let ψ : M₁ → M₂ := fun x ↦ if h : ∃ p : J, x ∈ p.1.1 then h.choose.1.2 x else ψ₀ x
  have heq : ∀ p : J, EqOn p.1.2 ψ p.1.1 := fun p x hx ↦ by
    have h : ∃ p : J, x ∈ p.1.1 := ⟨p, hx⟩
    have h3 : ψ x = h.choose.1.2 x := dif_pos h
    rw [h3]
    exact p.2.eqOn h₁.isPaperDev h.choose.2 ⟨hx, h.choose_spec⟩
  have hle : ∀ p : J, p.1.1 ≤ U := le_iSup fun p : J ↦ p.1.1
  have hSU : range ι₁ ⊆ U := h₀.isDevelopmentOf.range_subset.trans (hle ⟨(U₀, ψ₀), h₀⟩)
  have hC : s₁.1.τ.IsTimelikeCauchyOn ∞ U (range ι₁) := TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn hi
    (Causal.Causality.isCauchySurfaceOn_iSup_of_secondCountable (B := ⊤) a₁.globallyHyperbolicOn.1 (fun _ ↦ le_top)
      (fun p : J ↦ p.2.isDevelopmentOf.isCauchySurfaceOn s₁.1.isCk) (a₁.isCauchySurfaceOn s₁.1.isCk))
  have hm : s₁.1.τ.IsMorOn s₂.1.τ ∞ U ψ := by
    refine .of_locally fun x hx ↦ ?_
    obtain ⟨p, hp⟩ := Opens.mem_iSup.1 hx
    have hpm : s₁.1.τ.IsMorOn s₂.1.τ ∞ p.1.1 p.1.2 := p.2.isMor
    exact ⟨p.1.1, hle p, hp, hpm.congr fun y hy ↦ heq p hy⟩
  have hc : ψ ∘ ι₁ = ι₂ := by
    funext x
    exact (heq ⟨(U₀, ψ₀), h₀⟩ (h₀.isDevelopmentOf.range_subset (mem_range_self x))).symm.trans (congrFun h₀.comp_eq x)
  have hinj : InjOn ψ U := by
    have h3 := TimeOrientation.injective_of_mapsTo_isTimelikeCauchyOn (m := ⊤) (S := (Subtype.val ⁻¹' range ι₁ : Set U))
      (S' := range ι₂) rfl (by simp) (n := ∞) (k := ∞) (by simp) (by simp) (s₁.1.isCk.restrict U) s₂.1.isCk h2i
      ((TimeOrientation.IsMorOn.restrict_iff hi).1 hm)
      (Causal.Causality.globallyHyperbolicOn_top.1 a₂.globallyHyperbolicOn).1 (hC.restrict hi) a₂.isTimelikeCauchyOn
      (by rintro ⟨_, hx⟩ ⟨y, rfl⟩; exact ⟨y, (congrFun hc y).symm⟩)
      (by
        rintro ⟨_, hx⟩ ⟨y, rfl⟩ ⟨_, hx'⟩ ⟨y', rfl⟩ hxy
        have h4 : ι₂ y = ι₂ y' := (congrFun hc y).symm.trans (hxy.trans (congrFun hc y'))
        exact Subtype.ext (congrArg ι₁ (a₂.isEmbedding.injective h4)))
    exact fun x hx y hy hxy ↦ congrArg Subtype.val (@h3 ⟨x, hx⟩ ⟨y, hy⟩ hxy)
  have hU : IsCommonGHD K s₁ ι₁ s₂ ι₂ U ψ := ⟨isDevelopmentOf_of_isTimelikeCauchyOn s₁.1.isCk a₁ hSU hC, hm, hinj, hc⟩
  refine ⟨U, ψ, hU, fun V χ h ↦ ⟨hle ⟨(V, χ), h⟩, heq ⟨(V, χ), h⟩⟩, fun U' ψ' h' hmax ↦ ?_⟩
  obtain ⟨j, hj, -, hjU, hje⟩ := hmax U ψ hU
  have h4 : U ≤ U' := hU.le_of_isMor h₁.isPaperDev hj hjU hje
  have h6 : U' = U := le_antisymm (hle ⟨(U', ψ'), h'⟩) h4
  exact ⟨h6, h6 ▸ heq ⟨(U', ψ'), h'⟩⟩

section Boundary

variable (hopen : PassesToOpens.{u, u} ∞ ∞ P) (huniq : CommonDevelopment.{u, w} E K P)
include hopen huniq

omit [IsManifold 𝓘(ℝ, K) ∞ Sig] in
/-- **Theorem 3.6 for a class of metrics, on the data** (Sbierski, `Maximal_GHD2.tex:537`): a common development with corresponding
boundary points is contained in a strictly larger one, whose map extends `ψ`; so it is not the maximal one. -/
theorem IsCommonGHD.exists_larger (h₁ : IsGHD D s₁ ι₁) (h₂ : IsGHD D s₂ ι₂) (h : IsCommonGHD K s₁ ι₁ s₂ ι₂ U ψ)
    (hc : ∃ p ∈ frontier (U : Set M₁), ∃ q ∈ frontier (ψ '' U), Corresponds (U : Set M₁) ψ p q) :
    (∃ (U' : Opens M₁) (ψ' : M₁ → M₂), U < U' ∧ EqOn ψ' ψ U ∧ IsCommonGHD K s₁ ι₁ s₂ ι₂ U' ψ') ∧
      ¬ ∀ (V : Opens M₁) (χ : M₁ → M₂), IsCommonGHD K s₁ ι₁ s₂ ι₂ V χ → V ≤ U := by
  letI := s₁.1.cs; haveI := s₁.1.man1; haveI := s₁.1.man; letI := s₂.1.cs; haveI := s₂.1.man1; haveI := s₂.1.man
  have a₁ : s₁.1.τ.IsDevelopmentOf K ⊤ ι₁ := h₁.isPaperDev
  haveI := a₁.isSpacelikeHypersurface.finiteDimensional_model
  obtain ⟨⟨U', ψ', hlt, heq, -, h'⟩, -⟩ := TimeOrientation.IsCommonDevelopment.sbierski_theorem_3_6
    (huniq.localUniqueness hopen) a₁.isSpacelikeHypersurface.finrank_add_one s₁.1.isCk s₂.1.isCk s₁.2 s₂.2
    (h.isCommonDevelopment h₁.isPaperDev h₂.isPaperDev) hc
  have key : IsCommonGHD K s₁ ι₁ s₂ ι₂ U' ψ' := ⟨isDevelopmentOf_of_isTimelikeCauchyOn s₁.1.isCk a₁ h'.subset h'.cauchyOn,
    h'.isMorOn, h'.injOn, by
      funext x
      exact (heq (h.isDevelopmentOf.range_subset (mem_range_self x))).trans (congrFun h.comp_eq x)⟩
  exact ⟨⟨U', ψ', hlt, heq, key⟩, fun hmax ↦ not_le_of_gt hlt (hmax U' ψ' key)⟩

omit [IsManifold 𝓘(ℝ, K) ∞ Sig] in
/-- **Theorem 3.13 for a class of metrics** (Sbierski, `Maximal_GHD2.tex:708`): the maximal common development has no corresponding
boundary points. -/
theorem IsCommonGHD.not_corresponds (h₁ : IsGHD D s₁ ι₁) (h₂ : IsGHD D s₂ ι₂) (h : IsCommonGHD K s₁ ι₁ s₂ ι₂ U ψ)
    (hmax : ∀ (V : Opens M₁) (χ : M₁ → M₂), IsCommonGHD K s₁ ι₁ s₂ ι₂ V χ → V ≤ U) :
    ∀ p ∈ frontier (U : Set M₁), ∀ q ∈ frontier (ψ '' U), ¬ Corresponds (U : Set M₁) ψ p q :=
  fun p hp q hq hpq ↦ (h.exists_larger hopen huniq h₁ h₂ ⟨p, hp, q, hq, hpq⟩).2 hmax

end Boundary

end Common

section VacuumCommon

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Type w} [NormedAddCommGroup K]
  [NormedSpace ℝ K] {Sig : Type u} [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) 1 Sig]
  [IsManifold 𝓘(ℝ, K) ∞ Sig] [ConnectedSpace Sig] {D : InitialData K Sig}
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [ConnectedSpace M₁] [TopologicalSpace M₂] [T2Space M₂] [ConnectedSpace M₂]
  {s₁ : (vacuumPreGeometry E).Str M₁} {s₂ : (vacuumPreGeometry E).Str M₂} {ι₁ : Sig → M₁} {ι₂ : Sig → M₂}
  {U : Opens M₁} {ψ : M₁ → M₂}

/-- **Existence of the maximal common globally hyperbolic development** (Sbierski 1309.7591, Theorem 3.4,
`Maximal_GHD2.tex:485`), in vacuum, for the data `D = (Sig, ḡ, k̄)`. The hypothesis `huniq`, Theorem 2.6, second half, is `vacuumCommonDevelopment`. -/
theorem vacuum_exists_maximal_isCommonGHD (huniq : VacuumCommonDevelopment E K) (h₁ : IsGHD D s₁ ι₁) (h₂ : IsGHD D s₂ ι₂) :
    ∃ (U : Opens M₁) (ψ : M₁ → M₂), IsCommonGHD K s₁ ι₁ s₂ ι₂ U ψ ∧
      (∀ (V : Opens M₁) (χ : M₁ → M₂), IsCommonGHD K s₁ ι₁ s₂ ι₂ V χ → V ≤ U ∧ EqOn χ ψ V) ∧
      ∀ (U' : Opens M₁) (ψ' : M₁ → M₂), IsCommonGHD K s₁ ι₁ s₂ ι₂ U' ψ' →
        (∀ (V : Opens M₁) (χ : M₁ → M₂), IsCommonGHD K s₁ ι₁ s₂ ι₂ V χ →
          ∃ j : M₁ → M₁, (vacuumPreGeometry E).IsMor s₁ s₁ V j ∧ InjOn j V ∧ MapsTo j V U' ∧ j ∘ ι₁ = ι₁) →
        U' = U ∧ EqOn ψ' ψ U :=
  exists_maximal_isCommonGHD huniq h₁ h₂

omit [IsManifold 𝓘(ℝ, K) ∞ Sig] in
/-- **Theorem 3.6** (Sbierski 1309.7591, `Maximal_GHD2.tex:537`), in vacuum, for the data `D = (Sig, ḡ, k̄)`: a common development
with corresponding boundary points has a strictly larger one, so it is not the maximal one. `huniq`, Theorem 2.6, second half, is
`vacuumCommonDevelopment`. -/
theorem vacuum_isCommonGHD_exists_larger (huniq : VacuumCommonDevelopment E K) (h₁ : IsGHD D s₁ ι₁) (h₂ : IsGHD D s₂ ι₂)
    (h : IsCommonGHD K s₁ ι₁ s₂ ι₂ U ψ)
    (hc : ∃ p ∈ frontier (U : Set M₁), ∃ q ∈ frontier (ψ '' U), Corresponds (U : Set M₁) ψ p q) :
    (∃ (U' : Opens M₁) (ψ' : M₁ → M₂), U < U' ∧ EqOn ψ' ψ U ∧ IsCommonGHD K s₁ ι₁ s₂ ι₂ U' ψ') ∧
      ¬ ∀ (V : Opens M₁) (χ : M₁ → M₂), IsCommonGHD K s₁ ι₁ s₂ ι₂ V χ → V ≤ U :=
  h.exists_larger (passesToOpens_isRicciFlat (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)) huniq h₁ h₂ hc

omit [IsManifold 𝓘(ℝ, K) ∞ Sig] in
/-- **Theorem 3.13** (Sbierski 1309.7591, `Maximal_GHD2.tex:708`), in vacuum, for the data `D = (Sig, ḡ, k̄)`: the maximal common
development has no corresponding boundary points. `huniq`, Theorem 2.6, second half, is `vacuumCommonDevelopment`. -/
theorem vacuum_isCommonGHD_not_corresponds (huniq : VacuumCommonDevelopment E K) (h₁ : IsGHD D s₁ ι₁) (h₂ : IsGHD D s₂ ι₂)
    (h : IsCommonGHD K s₁ ι₁ s₂ ι₂ U ψ)
    (hmax : ∀ (V : Opens M₁) (χ : M₁ → M₂), IsCommonGHD K s₁ ι₁ s₂ ι₂ V χ → V ≤ U) :
    ∀ p ∈ frontier (U : Set M₁), ∀ q ∈ frontier (ψ '' U), ¬ Corresponds (U : Set M₁) ψ p q :=
  h.not_corresponds (passesToOpens_isRicciFlat (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)) huniq h₁ h₂ hmax

end VacuumCommon

/-! ### An instance -/

section Instance

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **An instance of the hypotheses of Theorem 3.6 on `U`**, with `minkowski_halfSpace_corresponds`: the half-space `{t < a}`, `a > 0`,
with the identity, is a common development of Minkowski space and itself, for the flat data. Theorem 2.6 is not used here; the
conclusion of Theorem 3.6 needs it: `minkowskiGHD_halfSpace_exists_larger`. -/
theorem minkowski_halfSpace_isCommonGHD {a : ℝ} (ha : 0 < a) :
    IsCommonGHD F (flatToVacuum F (minkowskiStr F)) (graphMap (0 : F)) (flatToVacuum F (minkowskiStr F)) (graphMap (0 : F))
      (halfSpace F a) id where
  isDevelopmentOf := by
    have h : (minkowskiTime F).IsDevelopmentOf F ⊤ (graphMap (0 : F)) := (minkowski_isGHD F).isPaperDev
    refine isDevelopmentOf_of_isTimelikeCauchyOn (minkowski_isCkMetric F ∞) h ?_ ?_
    · rw [range_graphMap_zero]; intro z hz; change z.1 < a; rw [show z.1 = 0 from hz]; exact ha
    · rw [range_graphMap_zero]; exact isTimelikeCauchyOn_halfSpace (by simp) ha
  isMor := TimeOrientation.IsMorOn.id (minkowskiTime F) ∞ (halfSpace F a)
  injOn := injective_id.injOn
  comp_eq := rfl

omit [FiniteDimensional ℝ F] in
/-- The boundary points `(a, x)` of this common development correspond to themselves. -/
theorem minkowski_halfSpace_corresponds (a : ℝ) (x : F) :
    ((a, x) : ℝ × F) ∈ frontier (halfSpace F a : Set (ℝ × F)) ∧ ((a, x) : ℝ × F) ∈ frontier (id '' (halfSpace F a : Set (ℝ × F))) ∧
      Corresponds (halfSpace F a : Set (ℝ × F)) id ((a, x) : ℝ × F) ((a, x) : ℝ × F) := by
  have h1 : ((a, x) : ℝ × F) ∈ closure (halfSpace F a : Set (ℝ × F)) := by
    have h2 : Filter.Tendsto (fun s : ℝ ↦ ((s, x) : ℝ × F)) (𝓝[<] a) (𝓝 (a, x)) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ ((s, x) : ℝ × F)).tendsto a).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto h2 (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hs)
  have h3 : ((a, x) : ℝ × F) ∈ frontier (halfSpace F a : Set (ℝ × F)) := by
    rw [(halfSpace F a).isOpen.frontier_eq]
    exact ⟨h1, fun h ↦ lt_irrefl a h⟩
  refine ⟨h3, by rwa [image_id], fun O hO O' hO' ↦ ?_⟩
  obtain ⟨y, hy, hyU⟩ := mem_closure_iff_nhds.1 h1 (O ∩ O') (Filter.inter_mem hO hO')
  exact ⟨y, hyU, hy.1, hy.2⟩

end Instance

end Lorentz
