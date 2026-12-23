import Lorentz.VacuumRestart.SmallDevelopment
import Lorentz.StructureGlue

/-!
# Local uniqueness of a class of metrics

Target T-loc-vacuum-restart (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.
Source: Sbierski, *On the existence of a maximal Cauchy development* (arXiv:1309.7591),
`papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex`, Thm 2.6 (`:403–408`), and its use in the proof of Thm 3.6 (`:695`):

> Given initial data for the vacuum Einstein equations, there exists a GHD, and for any two GHDs of the same initial data,
> there exists a CGHD.

> By Theorem 2.6 there exists a globally hyperbolic development $N \subseteq M$ of $(S, \bar{g}_S,k_S)$ together with an
> isometric embedding $\phi : N \to M'$ such that $\phi|_S = \psi|_S$.

* `LocalUniqueness E K P`: **the named hypothesis on a class `P` of metrics** (DEC-162's pattern). It is a consequence
  of the second half of Thm 2.6, with `P` in place of the vacuum equation.
* `TimeOrientation.IsDevelopmentOf`: an open set is a globally hyperbolic development of the data induced on an embedded
  spacelike hypersurface. `FirstJetAgree`: a diffeomorphism identifies two metrics to first order along a set.
* `FirstJetAgree.firstOrderEqAt`: a morphism with the values of `φ` on the hypersurface has its differential too.
* `LocalUniqueness.exists_isMorOn`: **local uniqueness near one point of a level set with timelike gradient**. No
  development is asked there: the two small ones are built (`exists_doubleCone`).

## What supplies the hypothesis, and with which argument

For the metrics with `Ric = 0` it is a theorem, `vacuumLocalUniqueness` (`Lorentz/VacuumUniqueness/Local.lean`), proved without Thm 2.6. It is
equivalent to the second half of Thm 2.6, due to Choquet-Bruhat (1952); the argument from Thm 2.6 as printed is in Lean, `CommonDevelopment.localUniqueness` (`Lorentz/InitialData.lean`), with
`vacuumLocalTheory_iff` for the constraint equations (`Lorentz/Constraints/Development.lean`):

1. `A ⊆ M` and `B ⊆ N`, with the restricted metrics, are vacuum, globally hyperbolic, and have the Cauchy surface `Sig`;
   they are connected, since `Sig` is and every point is on a timelike curve that meets it, hence second countable
   (Geroch, `Metric.secondCountableTopology`). So is `Sig`, embedded in `A`.
2. They are developments of the same data `(ḡ, k̄)`. This step is in Lean, `FirstJetAgree.sameDataAt`
   (`Lorentz/SecondFundamentalForm/Natural.lean`), and so is its converse, `exists_firstJetAgree_of_sameData_of_connected`. `(ḡ, k̄)` satisfies the
   constraint equations, by those of Gauss and Codazzi, since the metrics are vacuum: `IsGHD.satisfiesVacuumConstraints`.
3. The common development of Thm 2.6 is an open `O ⊇ ι(Sig)` of `A` with a morphism `f` on it, `f ∘ ι = φ ∘ ι`. The
   conclusion below asks less: one `O` near each point, no Cauchy property, no injectivity.

Thms 3.6, 3.13 and 2.7 in vacuum, with no such hypothesis, are in `Lorentz/VacuumUniqueness/Theorems.lean`.

**In dimension two it is false for the class of all smooth metrics** (`not_localUniqueness_all`, `VacuumRestart/Examples`).
In every dimension it is a theorem for the flat ones (`localUniqueness_flat`, `VacuumRestart/Flat`).

## Hypothesis checklist

| Thm 2.6 | in `LocalUniqueness` |
|---|---|
| `Ric = 0` | replaced by the class `P`, asked of the metrics of `M` and `N` |
| two GHDs of the same data `(ḡ, k̄)` | open sets `A`, `B` that are developments of the hypersurface, and first jets that agree along it |
| `M̄` connected | ✓ carried |
| a CGHD exists | ⚠ weakened: a morphism near each point of the hypersurface, equal to `φ` on it |
| dimension `d + 1`, `d ≥ 1` | `dim K + 1 = dim E`, part of `IsSpacelikeHypersurface`; `d = 0` is not excluded, and is not covered by Thm 2.6 |
| existence of a GHD | not asked, not used in the proof of Thm 3.6 |

## SCOPE (disclosed)

* `P` speaks of metrics on types of one universe, so `M` and `N` are in one universe.
* The Ricci-flat metrics are a class `P` of the package, `IsRicciFlat` (`Lorentz/Ricci/Class.lean`). That they have local uniqueness
  is `vacuumLocalUniqueness`, for `E` of finite dimension.
* The equivalent hypothesis on the data `(ḡ, k̄)`, with no `φ`, is `LocalUniquenessOfData` (`Lorentz/SecondFundamentalForm/Uniqueness.lean`).
* `IsDevelopmentOf` asks the Cauchy surface for the piecewise smooth timelike curves and `GloballyHyperbolicOn` for the
  piecewise C¹ causal curves; for a smooth metric these are the paper's (`Lorentz.SmoothCausal.SmoothCurves`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-! ### The hypothesis -/

variable (K) in
/-- **The open set `A` is a smooth globally hyperbolic development of the data that `g` induces on the embedded
spacelike hypersurface `ι : Sig → M`** (Sbierski 1309.7591, Def. 2.1, the field equation apart): `ι` is a smooth
embedding with `ι^* g` positive definite, `A` is globally hyperbolic, and `ι(Sig)` is a Cauchy surface of `A`, for the
inextendible piecewise smooth timelike curves. -/
structure TimeOrientation.IsDevelopmentOf {g : Metric E M} (τ : TimeOrientation g) (A : Opens M)
    {Sig : Type v'} [TopologicalSpace Sig] [ChartedSpace K Sig] (ι : Sig → M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ ι
  isEmbedding : IsEmbedding ι
  isSpacelikeHypersurface : g.IsSpacelikeHypersurface K ι
  range_subset : range ι ⊆ A
  globallyHyperbolicOn : τ.causality.GloballyHyperbolicOn A
  isTimelikeCauchyOn : τ.IsTimelikeCauchyOn ∞ A (range ι)

/-- **`φ` identifies the metrics to first order along the set `S`**, time orientations included: at the points of `S`,
in every chart of the smooth atlas, the coefficients of `φ^* gN` and of `gM` have the same values and the same first
derivatives, and `dφ` sends the orienting field of `M` to a future-directed vector.

Along a spacelike hypersurface `S` this gives the same induced metric and the same second fundamental form, for the
future normals, to `S ⊆ M` and `φ(S) ⊆ N`: `FirstJetAgree.sameDataAt` (`Lorentz/SecondFundamentalForm/Natural.lean`). -/
structure FirstJetAgree {gM : Metric E M} {gN : Metric E N} (τM : TimeOrientation gM) (τN : TimeOrientation gN)
    (φ : M → N) (S : Set M) : Prop where
  coordIn_eq : ∀ x ∈ S, ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, x ∈ e.source →
    gN.pullCoordIn φ e (e x) = gM.coordIn e (e x)
  fderiv_eq : ∀ x ∈ S, ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, x ∈ e.source →
    fderiv ℝ (gN.pullCoordIn φ e) (e x) = fderiv ℝ (gM.coordIn e) (e x)
  isFutureTimelike : ∀ x ∈ S, τN.IsFutureTimelike (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (τM.field x))

variable (E K) in
/-- **Local uniqueness, for a class `P` of metrics**: the named hypothesis of the restart (DEC-162's pattern).

`gM` and `gN` are smooth metrics of the class `P`, and `ι : Sig → M` is an embedded spacelike hypersurface, `Sig` connected.
The open sets `A ⊆ M` and `B ⊆ N` are globally hyperbolic developments of `ι` and of `φ ∘ ι`, for a diffeomorphism `φ` between
open sets that identifies the two metrics to first order along `ι(Sig)`. **Then near each point of `ι(Sig)` there is an
isometry `f`, preserving the time orientation, with `f = φ` on `ι(Sig)`.**

For the metrics with `Ric = 0` this is a theorem, `vacuumLocalUniqueness` (`Lorentz/VacuumUniqueness/Local.lean`); it is equivalent to the second half of
Sbierski's Thm 2.6 (`Maximal_GHD2.tex:403–408`), due to Choquet-Bruhat (1952). It is **false for the class of all smooth metrics** in dimension two (`not_localUniqueness_all`), and proved for the flat
ones (`localUniqueness_flat`). -/
def LocalUniqueness (P : ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M],
    Metric E M → Prop) : Prop :=
  ∀ {M N Sig : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [TopologicalSpace Sig] [ChartedSpace K Sig]
    [IsManifold 𝓘(ℝ, K) ∞ Sig] [ConnectedSpace Sig]
    {gM : Metric E M} {gN : Metric E N}, gM.IsCkMetric ∞ → gN.IsCkMetric ∞ → P M gM → P N gN →
    ∀ (τM : TimeOrientation gM) (τN : TimeOrientation gN) (A : Opens M) (B : Opens N) (ι : Sig → M)
      (φ : OpenPartialHomeomorph M N), ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ φ.source →
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm φ.target → range ι ⊆ φ.source →
      FirstJetAgree τM τN φ (range ι) → τM.IsDevelopmentOf K A ι → τN.IsDevelopmentOf K B (φ ∘ ι) →
      ∀ x : Sig, ∃ (O : Opens M) (f : M → N), ι x ∈ O ∧ τM.IsMorOn τN ∞ O f ∧
        ∀ y : Sig, ι y ∈ O → f (ι y) = φ (ι y)

/-! ### Consequences of the first-order agreement -/

/-- For a C¹ map `f` on the open set `s`, the function `x ↦ g(T_N, df(T_M))` that decides whether `df` preserves the time
orientation is continuous on `s`. -/
theorem TimeOrientation.continuousOn_val_field_mfderiv {gM : Metric E M} {gN : Metric E N} (τM : TimeOrientation gM)
    (τN : TimeOrientation gN) {s : Set M} (hs : IsOpen s) {f : M → N} (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f s) :
    ContinuousOn (fun z ↦ gN.val (f z) (τN.field (f z)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f z (τM.field z))) s := by
  have h1 := hf.continuousOn_tangentMapWithin le_rfl hs.uniqueMDiffOn
  have h2 : ContinuousOn (fun z ↦ gN.val (f z) (τN.field (f z))
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) f s z (τM.field z))) s :=
    τN.continuous_val_field.comp_continuousOn (h1.comp τM.continuous_field.continuousOn fun z hz ↦ hz)
  refine h2.congr fun z hz ↦ ?_
  change _ = gN.val (f z) (τN.field (f z)) (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) f s z (τM.field z))
  rw [mfderivWithin_of_isOpen hs hz]

namespace FirstJetAgree

variable {gM : Metric E M} {gN : Metric E N} {τM : TimeOrientation gM} {τN : TimeOrientation gN} {φ : M → N}
  {S S' : Set M}

theorem mono (h : FirstJetAgree τM τN φ S) (hS : S' ⊆ S) : FirstJetAgree τM τN φ S' :=
  ⟨fun x hx ↦ h.coordIn_eq x (hS hx), fun x hx ↦ h.fderiv_eq x (hS hx), fun x hx ↦ h.isFutureTimelike x (hS hx)⟩

/-- `φ` is isometric at the points of `S`. -/
theorem val_mfderiv [IsManifold 𝓘(ℝ, E) ∞ M] (h : FirstJetAgree τM τN φ S) {x : M} (hx : x ∈ S)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    gN.val (φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x w) = gM.val x v w :=
  Metric.val_mfderiv_eq_of_pullCoordIn_eq (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source E x)
    (h.coordIn_eq x hx _ (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source E x)) v w

theorem mfderiv_injective [IsManifold 𝓘(ℝ, E) ∞ M] (h : FirstJetAgree τM τN φ S) {x : M} (hx : x ∈ S) :
    Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ gM.eq_zero_of_forall_val_eq_zero fun w ↦ ?_
  rw [← h.val_mfderiv hx, hv]
  simp

/-- A vector with a future causal image is future causal, at the points of `S`. -/
theorem isFutureCausal_of_mfderiv [IsManifold 𝓘(ℝ, E) ∞ M] (h : FirstJetAgree τM τN φ S) {x : M} (hx : x ∈ S)
    {v : TangentSpace 𝓘(ℝ, E) x} (hv : τN.IsFutureCausal (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v)) :
    τM.IsFutureCausal v := by
  have h1 : gM.IsCausalVector v := by
    refine ⟨fun h0 ↦ hv.1.1 (by rw [h0, map_zero]), ?_⟩
    rw [← h.val_mfderiv hx]; exact hv.1.2
  refine ⟨h1, lt_of_le_of_ne ?_ (τM.val_field_ne_zero h1)⟩
  rw [← h.val_mfderiv hx]
  exact (Metric.val_neg_of_isFutureTimelike (h.isFutureTimelike x hx) hv).le

/-- **A morphism that agrees with `φ` on a spacelike hypersurface agrees with it to first order there**: Sbierski's
argument for Cor 3.2, `φ` being isometric at one point only. -/
theorem firstOrderEqAt [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] {Sig : Type v'} [TopologicalSpace Sig]
    [ChartedSpace K Sig] {ι : Sig → M} (hι : gM.IsSpacelikeHypersurface K ι) (h : FirstJetAgree τM τN φ S) {x : Sig}
    (hx : ι x ∈ S) (hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (ι x)) {O : Opens M} {f : M → N}
    (hf : τM.IsMorOn τN ∞ O f) (hxO : ι x ∈ O) (heq : ∀ᶠ y in 𝓝 x, f (ι y) = φ (ι y)) :
    FirstOrderEqAt E E f φ (ι x) := by
  have h0 : f (ι x) = φ (ι x) := heq.self_of_nhds
  let L₁ : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (ι x)
  let L₂ : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (ι x)
  have hιd := hι.contMDiff.mdifferentiable one_ne_zero x
  have h3 : ∀ v : K, L₁ (diffAt E K ι x v) = L₂ (diffAt E K ι x v) := fun v ↦ by
    have h4 := mfderiv_comp x (hf.mdifferentiableAt (by simp) hxO) hιd
    have h5 := mfderiv_comp x hφ hιd
    have h6 : (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) (f ∘ ι) x : K →L[ℝ] E) =
        mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) (φ ∘ ι) x := Filter.EventuallyEq.mfderiv_eq heq
    exact (congrArg (fun L : K →L[ℝ] E ↦ L v) h4).symm.trans
      ((congrArg (fun L : K →L[ℝ] E ↦ L v) h6).trans (congrArg (fun L : K →L[ℝ] E ↦ L v) h5))
  have hf₂ : gN.form (f (ι x)) (τN.field (f (ι x))) (L₂ (τM.field (ι x))) < 0 := by
    have key : ∀ (y z : N) (a : E), y = z →
      gN.form y (τN.field y) a = gN.form z (τN.field z) a := by rintro y _ a rfl; rfl
    rw [key _ _ _ h0]
    exact (h.isFutureTimelike _ hx).2
  have hL₂ : ∀ v w, gN.form (f (ι x)) (L₂ v) (L₂ w) = gM.form (ι x) v w := fun v w ↦ by
    rw [h0]
    exact h.val_mfderiv hx v w
  have h4 : L₁ = L₂ := (gM.isLorentzForm_form (ι x)).eq_of_eqOn_spacelike
    (gN.isLorentzForm_form (f (ι x))) rfl (τM.timelike (ι x)) (τN.timelike (f (ι x)))
    (hι.finrank_tangentHyperplane x) (hι.pos_of_mem x) (hf.val_mfderiv (ι x) hxO) hL₂
    (hf.val_field_neg (ι x) hxO) hf₂ (by rintro _ ⟨v, rfl⟩; exact h3 v)
  exact firstOrderEqAt_iff.2 ⟨h0, fun v ↦ congrArg (fun L : E →L[ℝ] E ↦ L v) h4⟩

end FirstJetAgree

/-! ### Local uniqueness near one point of a slice -/

section Near

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ K]
  {P : ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M], Metric E M → Prop}
  {gM : Metric E M} {gN : Metric E N} {τM : TimeOrientation gM} {τN : TimeOrientation gN}

/-- **Local uniqueness near one point of a level set.** `F` is smooth on the open `U`, with a past-directed timelike gradient
at the points of `U` where `F = c`; `φ` identifies the metrics to first order along `U ∩ {F = c}`. Then near a point `r` of this
level set there is a morphism `f` with the first jet of `φ` at the points of the level set.

No global hyperbolicity and no Cauchy surface are asked: `M` and `N` have small developments of a piece of the level set
through `r` and of its image, the double cones of one chart. -/
theorem LocalUniqueness.exists_isMorOn (hP : LocalUniqueness.{u, v, w} E K P)
    (hgM : gM.IsCkMetric ∞) (hgN : gN.IsCkMetric ∞) (hPM : P M gM) (hPN : P N gN)
    (hK : finrank ℝ K + 1 = finrank ℝ E) {U : Opens M} {F : M → ℝ} {c : ℝ}
    (hF : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F U)
    (hgrad : ∀ x ∈ U, F x = c → ∃ v, τM.IsFutureTimelike (x := x) (-v) ∧ gM.HasGradient F x v)
    {φ : OpenPartialHomeomorph M N} (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ φ.source)
    (hφ' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm φ.target)
    (hjet : FirstJetAgree τM τN φ {x | x ∈ U ∧ F x = c}) {r : M} (hr : r ∈ U) (hrc : F r = c)
    (hrφ : r ∈ φ.source) :
    ∃ (O : Opens M) (f : M → N), r ∈ O ∧ (O : Set M) ⊆ φ.source ∧ τM.IsMorOn τN ∞ O f ∧
      ∀ x ∈ O, x ∈ U → F x = c → FirstOrderEqAt E E f φ x := by
  have hi : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h1i : (1 : ℕ∞ω) ≤ ∞ := ENat.one_le_iff_ne_zero_withTop.2 hi
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (n := ∞)
    (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, E) 3 N := .of_le (n := ∞)
    (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  -- a chart `Θ = (F - c, k)` centred at `r`
  let U₁ : Opens M := U ⊓ ⟨φ.source, φ.open_source⟩
  obtain ⟨v₀, hv₀, hv₀g⟩ := hgrad r hr hrc
  have hv₀t : gM.IsTimelike v₀ := by simpa [Metric.IsTimelike] using hv₀.1
  obtain ⟨Θ₁, hrΘ₁, hΘ₁U, hΘ₁F, hΘ₁, hΘ₁'⟩ := exists_straightening (K := K) (U := U₁) hi hK c
    (hF.mono fun x hx ↦ hx.1) (p := r) ⟨hr, hrφ⟩ (hv₀g.mfderiv_ne_zero hv₀t)
  let T : (ℝ × K) ≃ₜ (ℝ × K) := Homeomorph.addRight (-Θ₁ r)
  let Θ : OpenPartialHomeomorph M (ℝ × K) := Θ₁.trans T.toOpenPartialHomeomorph
  have hΘs : Θ.source = Θ₁.source := by simp [Θ]
  have hΘa : ∀ x, Θ x = Θ₁ x - Θ₁ r := fun x ↦ by simp [Θ, T, sub_eq_add_neg]
  have hr1 : (Θ₁ r).1 = 0 := by rw [hΘ₁F r hrΘ₁, hrc, sub_self]
  have hΘF : ∀ x ∈ Θ.source, (Θ x).1 = F x - c := fun x hx ↦ by
    rw [hΘa, Prod.fst_sub, hr1, sub_zero, hΘ₁F x (hΘs ▸ hx)]
  have hrΘ : r ∈ Θ.source := hΘs ▸ hrΘ₁
  have hΘr : Θ r = 0 := by rw [hΘa, sub_self]
  have hΘU : Θ.source ⊆ U₁ := hΘs ▸ hΘ₁U
  have hΘc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ × K) ∞ Θ Θ.source := by
    rw [hΘs]
    have h1 : ContDiff ℝ ∞ fun p : ℝ × K ↦ p - Θ₁ r := contDiff_id.sub contDiff_const
    exact (h1.contMDiff.comp_contMDiffOn hΘ₁).congr fun x _ ↦ hΘa x
  -- the chart of `N`
  let Θ' : OpenPartialHomeomorph N (ℝ × K) := φ.symm.trans Θ
  have hΘ's : ∀ y, y ∈ Θ'.source ↔ y ∈ φ.target ∧ φ.symm y ∈ Θ.source := fun y ↦ by simp [Θ']
  have hΘ'a : ∀ y, Θ' y = Θ (φ.symm y) := fun y ↦ rfl
  have hΘ'c : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ × K) ∞ Θ' Θ'.source :=
    hΘc.comp (hφ'.mono fun y hy ↦ ((hΘ's y).1 hy).1) fun y hy ↦ ((hΘ's y).1 hy).2
  have hrΘ' : φ r ∈ Θ'.source := (hΘ's _).2 ⟨φ.map_source hrφ, by rw [φ.left_inv hrφ]; exact hrΘ⟩
  have hΘ'r : Θ' (φ r) = 0 := by rw [hΘ'a, φ.left_inv hrφ, hΘr]
  -- `dt > 0` on the causal vectors, on both sides
  have hΘd : ∀ x ∈ Θ.source, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × K) Θ x := fun x hx ↦
    ((hΘc x hx).contMDiffAt (Θ.open_source.mem_nhds hx)).mdifferentiableAt hi
  have hdt : ∀ v : E, (chartDeriv E Θ r v).1 = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F r v := fun v ↦ by
    have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x ↦ (Θ x).1 + c) r
        ((ContinuousLinearMap.fst ℝ ℝ K).comp (chartDeriv E Θ r)) :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := Θ r)).add_const c).hasMFDerivAt.comp r (hΘd r hrΘ).hasMFDerivAt
    have h2 : F =ᶠ[𝓝 r] fun x ↦ (Θ x).1 + c := by
      filter_upwards [Θ.open_source.mem_nhds hrΘ] with x hx
      rw [hΘF x hx, sub_add_cancel]
    rw [(h1.congr_of_eventuallyEq h2).mfderiv]
    rfl
  have hposM : ∀ v : TangentSpace 𝓘(ℝ, E) r, τM.IsFutureCausal v → 0 < (chartDeriv E Θ r v).1 := fun v hv ↦ by
    rw [hdt]; exact τM.mfderiv_pos_of_gradient hv₀ hv₀g hv
  have hφd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ r :=
    ((hφ r hrφ).contMDiffAt (φ.open_source.mem_nhds hrφ)).mdifferentiableAt hi
  have hposN : ∀ v : TangentSpace 𝓘(ℝ, E) (φ r), τN.IsFutureCausal v → 0 < (chartDeriv E Θ' (φ r) v).1 := by
    intro v' hv'
    have hinj := hjet.mfderiv_injective (x := r) ⟨hr, hrc⟩
    let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ r
    obtain ⟨v, hv⟩ : ∃ v : E, A v = v' :=
      (LinearMap.injective_iff_surjective (f := (A : E →ₗ[ℝ] E))).1 hinj v'
    have h1 : τM.IsFutureCausal (x := r) v := by
      refine hjet.isFutureCausal_of_mfderiv (x := r) ⟨hr, hrc⟩ ?_
      exact (iff_of_eq (congrArg (fun a : E ↦ τN.IsFutureCausal (x := φ r) a) hv)).2 hv'
    have h2 : (Θ' ∘ φ : M → ℝ × K) =ᶠ[𝓝 r] Θ := by
      filter_upwards [φ.open_source.mem_nhds hrφ] with x hx
      change Θ (φ.symm (φ x)) = Θ x
      rw [φ.left_inv hx]
    have h3 := mfderiv_comp r (((hΘ'c _ hrΘ').contMDiffAt (Θ'.open_source.mem_nhds hrΘ')).mdifferentiableAt hi) hφd
    have h4 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × K) (Θ' ∘ φ) r : E →L[ℝ] ℝ × K) = chartDeriv E Θ r := h2.mfderiv_eq
    have h5 : chartDeriv E Θ' (φ r) v' = chartDeriv E Θ r v := by
      rw [← hv]
      exact (congrArg (fun L : E →L[ℝ] ℝ × K ↦ L v) (h4.symm.trans h3)).symm
    rw [h5]; exact hposM v h1
  -- the two small developments
  obtain ⟨Λ₁, hΛ₁, h1⟩ := exists_doubleCone τM (hgM.of_le h2i) hrΘ hΘr (hΘc.of_le h1i) hposM univ_mem
  obtain ⟨Λ₂, hΛ₂, h2⟩ := exists_doubleCone τN (hgN.of_le h2i) hrΘ' hΘ'r (hΘ'c.of_le h1i) hposN univ_mem
  set Λ := max Λ₁ Λ₂ with hΛ
  obtain ⟨ρ₁, hρ₁, h1⟩ := h1 Λ (le_max_left _ _)
  obtain ⟨ρ₂, hρ₂, h2⟩ := h2 Λ (le_max_right _ _)
  set ρ := min ρ₁ ρ₂ with hρdef
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  obtain ⟨-, hct, hAG, hAC⟩ := h1 ρ hρ (min_le_left _ _)
  obtain ⟨-, -, hBG, hBC⟩ := h2 ρ hρ (min_le_right _ _)
  set A := doubleCone Θ Λ ρ with hA
  set B := doubleCone Θ' Λ ρ with hB
  have hAs : ∀ x ∈ A, x ∈ Θ.source := fun x hx ↦ hx.1
  have hrA : r ∈ A := ⟨hrΘ, by change Λ * |(Θ r).1| + ‖(Θ r).2‖ < ρ; rw [hΘr]; simpa using hρ⟩
  -- the slice of `A`
  let R : RegularLevel E M K ∞ := .ofTimelikeGradient gM A F c hi hK
    (hF.mono fun x hx ↦ (hΘU (hAs x hx)).1) fun x hx hxc ↦ by
      obtain ⟨v, hv, h⟩ := hgrad x (hΘU (hAs x hx)).1 hxc
      exact ⟨v, by simpa [Metric.IsTimelike] using hv.1, h⟩
  have hRs : gM.IsSpacelikeHypersurface K R.val := R.isSpacelikeHypersurface gM fun x hx hxc ↦ by
    obtain ⟨v, hv, h⟩ := hgrad x (hΘU (hAs x hx)).1 hxc
    exact ⟨v, by simpa [Metric.IsTimelike] using hv.1, h⟩
  have hRr : range R.val = {x | x ∈ A ∧ (Θ x).1 = 0} := by
    rw [R.range_val]
    ext x
    refine and_congr_right fun hx ↦ ?_
    rw [hΘF x (hAs x hx), sub_eq_zero]
    rfl
  have hRφ : range R.val ⊆ φ.source := fun x hx ↦ (hΘU (hAs x (hRr ▸ hx).1)).2
  have hRU : range R.val ⊆ {x | x ∈ U ∧ F x = c} := by
    rintro _ ⟨p, rfl⟩; exact ⟨(hΘU (hAs _ (R.mem_U p))).1, R.f_val p⟩
  haveI : ConnectedSpace R.Carrier := by
    have h3 : range R.val = Θ.symm '' ((fun k : K ↦ ((0 : ℝ), k)) '' _root_.Metric.ball 0 ρ) := by
      rw [hRr, image_image]
      ext x
      constructor
      · rintro ⟨hx, hx0⟩
        have h4 : ((0 : ℝ), (Θ x).2) = Θ x := Prod.ext hx0.symm rfl
        refine ⟨(Θ x).2, ?_, (congrArg Θ.symm h4).trans (Θ.left_inv (hAs x hx))⟩
        have h5 : Λ * |(Θ x).1| + ‖(Θ x).2‖ < ρ := hx.2
        rw [hx0] at h5
        simpa using h5
      · rintro ⟨k, hk, rfl⟩
        have h4 : ((0 : ℝ), k) ∈ {p : ℝ × K | Λ * |p.1| + ‖p.2‖ < ρ} := by simpa using hk
        refine ⟨⟨Θ.map_target (hct h4), ?_⟩, by
          change (Θ (Θ.symm (0, k))).1 = 0
          rw [Θ.right_inv (hct h4)]⟩
        rw [mem_preimage, Θ.right_inv (hct h4)]; exact h4
    have h4 : IsConnected (range R.val) := by
      rw [h3]
      refine ((((convex_ball (0 : K) ρ).isConnected ⟨0, _root_.Metric.mem_ball_self hρ⟩).image _
        (by fun_prop)).image _ (Θ.continuousOn_symm.mono ?_))
      rintro _ ⟨k, hk, rfl⟩
      exact hct (by simpa using hk)
    rw [← image_univ] at h4
    exact { isPreconnected_univ := R.isEmbedding_val.isInducing.isPreconnected_image.1 h4.2
            toNonempty := nonempty_iff_univ_nonempty.2 h4.1.of_image }
  -- the developments
  have hAB : ∀ x ∈ φ.source, x ∈ A → φ x ∈ B := fun x hxφ hx ↦ by
    refine ⟨(hΘ's _).2 ⟨φ.map_source hxφ, by rw [φ.left_inv hxφ]; exact hAs x hx⟩, ?_⟩
    rw [mem_preimage, hΘ'a, φ.left_inv hxφ]; exact hx.2
  have hdevA : τM.IsDevelopmentOf K A R.val :=
    ⟨R.contMDiff_val, R.isEmbedding_val, hRs, by rw [hRr]; exact fun x hx ↦ hx.1, hAG, by
      rw [hRr]; exact hAC ∞ hi⟩
  have hdevB : τN.IsDevelopmentOf K B (φ ∘ R.val) := by
    refine ⟨hφ.comp_contMDiff R.contMDiff_val fun p ↦ hRφ (mem_range_self p), ?_, ?_, ?_, hBG, ?_⟩
    · have h3 : IsEmbedding (Set.codRestrict R.val φ.source fun p ↦ hRφ (mem_range_self p)) :=
        R.isEmbedding_val.codRestrict _ _
      exact φ.isOpenEmbedding_restrict.isEmbedding.comp h3
    · refine ⟨(hφ.comp_contMDiff R.contMDiff_val fun p ↦ hRφ (mem_range_self p)).of_le h1i, fun p q hpq ↦
        R.injective_val (φ.injOn (hRφ (mem_range_self p)) (hRφ (mem_range_self q)) hpq), hK, fun p v hv ↦ ?_⟩
      have h3 := mfderiv_comp p (((hφ _ (hRφ (mem_range_self p))).contMDiffAt
        (φ.open_source.mem_nhds (hRφ (mem_range_self p)))).mdifferentiableAt hi)
        (R.contMDiff_val.mdifferentiable hi p)
      have h4 := hjet.val_mfderiv (hRU (mem_range_self p)) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) R.val p v)
        (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) R.val p v)
      have h5 := hRs.val_pos p v hv
      rw [← h4] at h5
      rw [h3]
      exact h5
    · rintro _ ⟨p, rfl⟩
      exact hAB _ (hRφ (mem_range_self p)) (R.mem_U p)
    · have h3 : range (φ ∘ R.val) = {y | y ∈ B ∧ (Θ' y).1 = 0} := by
        rw [range_comp, hRr]
        ext y
        constructor
        · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
          have hxφ := (hΘU (hAs x hx)).2
          exact ⟨hAB x hxφ hx, by rw [hΘ'a, φ.left_inv hxφ]; exact hx0⟩
        · rintro ⟨hy, hy0⟩
          obtain ⟨h4, h5⟩ := (hΘ's y).1 hy.1
          exact ⟨φ.symm y, ⟨⟨h5, hy.2⟩, hy0⟩, φ.right_inv h4⟩
      rw [h3]; exact hBC ∞ hi
  obtain ⟨p, hp⟩ : r ∈ range R.val := by rw [hRr]; exact ⟨hrA, by rw [hΘr]; rfl⟩
  obtain ⟨O, f, hpO, hf, hfφ⟩ := hP hgM hgN hPM hPN τM τN A B R.val φ hφ hφ' hRφ (hjet.mono hRU) hdevA hdevB p
  rw [hp] at hpO
  refine ⟨O ⊓ A, f, ⟨hpO, hrA⟩, fun x hx ↦ (hΘU (hAs x hx.2)).2, hf.mono inf_le_left, fun x hx hxU hxc ↦ ?_⟩
  obtain ⟨q, rfl⟩ : x ∈ range R.val := by
    rw [hRr]; exact ⟨hx.2, by rw [hΘF x (hAs x hx.2), hxc, sub_self]⟩
  refine hjet.firstOrderEqAt hRs ⟨hxU, hxc⟩ (((hφ _ (hRφ (mem_range_self q))).contMDiffAt
    (φ.open_source.mem_nhds (hRφ (mem_range_self q)))).mdifferentiableAt hi) hf hx.1 ?_
  filter_upwards [(O.isOpen.preimage R.isEmbedding_val.continuous).mem_nhds hx.1] with y hy
  exact hfφ y hy

end Near

end Lorentz
