import Lorentz.ExtendIsometry.Global
import Lorentz.ExtendIsometry.TimelikeCauchy

/-!
# Sbierski 1309.7591, Lemma 3.8: the isometry of a common development extends to the corresponding points

Certified:

* **`mghdlem:ExtendIso`** — `Maximal_GHD2.tex:585–588` (proof `:590–611`):
  `Lorentz.TimeOrientation.IsCommonDevelopment.sbierski_lemma_3_8`.

> Let $U$ be a CGHD of $M$ and $M'$ with isometric embedding $\psi : U \subseteq M \to M'$. Then the set $C$ is
> open in $\partial U$ and the isometric embedding $\psi : U \to M'$ extends smoothly to
> $\psi : U \cup C \to M'$. (`:587`)

> […] we denote the set of points in $\partial U$ that have a corresponding boundary point in
> $\partial \psi(U)$ with $C$. (`:583`)

Target T-loc-vacuum-rigid-germ (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). The paper's `M`, `M'` are
`N`, `M`. `TimeOrientation.IsCommonDevelopment` is the setting. The theorem gives more than the statement: `Ψ` is
injective on `U ∪ C`, and near each point it is the restriction of a smooth diffeomorphism `φ` between open sets,
with `φ^* g' = g` and all derivatives on `closure U`. `exists_extension_of_class` is the same for metrics of class C^n;
`exists_local_extension` has the formula `φ = exp ∘ dψ ∘ exp⁻¹`; `correspondingSet_eq` compares `C` with the paper's.

## Hypothesis checklist

| paper | here |
|---|---|
| `M`, `M'` globally hyperbolic (Def. 2.1) | ✓ carried: `GloballyHyperbolic`, O'Neill's by `TimeOrientation.globallyHyperbolic_iff` |
| `ι(M̄)` a Cauchy surface of `M`, of `U`, and `ι'(M̄) = ψ(ι(M̄))` one of `M'` (Def. 2.1, 2.2, 2.4) | ✓ carried, for the inextendible piecewise smooth **timelike** curves (`IsTimelikeCauchyOn ∞`), the weakest of these notions; ETT's Cauchy surfaces have it (`of_isCauchySurface`) |
| `U` globally hyperbolic | ⚠ weakened: not used (it follows from causal convexity) |
| the vacuum equations, the data `(ḡ, k̄)`, `ι` smooth | ⚠ weakened: not used |
| `ψ` a time orientation preserving isometric embedding on `U` | ✓ carried: `IsMorOn` and injective |
| smooth manifolds and metrics (l.340) | ✓ carried in `sbierski_lemma_3_8`; ⚠ weakened to C^n in `exists_extension_of_class` |
| the same dimension `d + 1` (l.343) | ✓ carried: `finrank E = finrank E'`, both finite |
| Hausdorff | ✓ carried |
| connected, second countable, `d ≥ 1` | ⚠ weakened: not used |

No compactness of slabs `J⁺(S) ∩ J⁻(x)` is assumed or used.

## SCOPE (disclosed)

* « Extends smoothly to `U ∪ C` » is read in the strongest local sense: near each point of `U ∪ C`, `Ψ` is the
  restriction of a smooth map of an open set (`ContMDiffOn` follows and is stated). `∂U` is not a smooth
  hypersurface in general.
* `φ` is shown isometric on `φ.source ∩ closure U` only; beyond, it need not be (not proved here).
* The paper does not define a Cauchy surface; its proofs count inextendible timelike curves (l.473, 502, 699,
  767), as O'Neill does. The hypothesis here is implied by that notion with causal curves, and by ETT's.
* `GloballyHyperbolic` is for the piecewise C¹ causal curves; the paper's is for piecewise smooth ones. The two
  agree for a smooth metric (`globallyHyperbolic_iff_ofClass`, `Lorentz.SmoothCausal.SmoothCurves`).
* `C` may be empty: that is the case of the maximal common development, with no corresponding points.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]

/-! ### The consequences of order `0` and `1` -/

/-- Equality of the derivatives of order `0` and `1`, in the usual form. -/
theorem eq_and_fderiv_eq_of_iteratedFDeriv_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : X → Y} {a : X}
    (h0 : iteratedFDeriv ℝ 0 f a = iteratedFDeriv ℝ 0 g a)
    (h1 : iteratedFDeriv ℝ 1 f a = iteratedFDeriv ℝ 1 g a) : f a = g a ∧ fderiv ℝ f a = fderiv ℝ g a := by
  constructor
  · simpa using congrArg (fun T ↦ T 0) h0
  · ext v
    simpa using congrArg (fun T ↦ T fun _ ↦ v) h1

/-- If the coefficients of `φ^* g'` and of `g` in a chart are equal at `x`, `φ` is isometric at `x`. -/
theorem Metric.val_mfderiv_eq_of_pullCoordIn_eq {g : Metric E N} {g' : Metric E' M} {φ : N → M}
    {e : OpenPartialHomeomorph N E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 N) {x : N}
    (hx : x ∈ e.source) (h : g'.pullCoordIn φ e (e x) = g.coordIn e (e x)) (v w : TangentSpace 𝓘(ℝ, E) x) :
    g'.val (φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ x w) = g.val x v w := by
  have h1 := Metric.dsymm_comp_dchart he hx
  have h2 : ∀ u : E, Metric.dsymm e (e x) (Metric.dchart e x u) = u := fun u ↦
    congrArg (fun L : E →L[ℝ] E ↦ L u) h1
  have h3 := congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦ B (Metric.dchart e x v) (Metric.dchart e x w)) h
  have key : ∀ z : N, z = x → ∀ a b : E,
      (g'.form (φ z) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ z : E →L[ℝ] E') a)
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ z : E →L[ℝ] E') b) = g.form z a b) →
      g'.form (φ x) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ x : E →L[ℝ] E') a)
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ x : E →L[ℝ] E') b) = g.form x a b := by
    rintro z rfl a b h; exact h
  refine key _ (e.left_inv hx) v w ?_
  have h4 : g'.form (φ (e.symm (e x)))
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ (e.symm (e x)) : E →L[ℝ] E')
        (Metric.dsymm e (e x) (Metric.dchart e x v)))
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ (e.symm (e x)) : E →L[ℝ] E')
        (Metric.dsymm e (e x) (Metric.dchart e x w))) =
      g.form (e.symm (e x)) (Metric.dsymm e (e x) (Metric.dchart e x v))
        (Metric.dsymm e (e x) (Metric.dchart e x w)) := h3
  rwa [h2, h2] at h4

/-- **`U` is a common globally hyperbolic development of `N` and `M`, with the isometric embedding
`ψ : U → M`** (Sbierski, Def. 2.4 with 2.1 and 2.2, `Maximal_GHD2.tex:360–386`), as far as the metrics and
the Cauchy surface `S` (the image of the data) are concerned:

* `ψ` is of class C^l on the open `U ⊆ N`, isometric, preserves the time orientation, and is injective;
* `N` and `M` are globally hyperbolic;
* `S ⊆ U` is a Cauchy surface of `N` and of `U`, and `ψ(S)`, the image of the same data in `M`, one of `M`,
  for the inextendible timelike curves that are piecewise of class C^m.

The field equation and the data on `S` are not asked, nor that `U` is globally hyperbolic. -/
structure TimeOrientation.IsCommonDevelopment {gN : Metric E N} {gM : Metric E' M}
    (τN : TimeOrientation gN) (τM : TimeOrientation gM) (l m : ℕ∞ω) (U : Opens N) (ψ : N → M)
    (S : Set N) : Prop where
  isMorOn : τN.IsMorOn τM l U ψ
  injOn : InjOn ψ U
  globallyHyperbolic : τN.causality.GloballyHyperbolic
  globallyHyperbolic' : τM.causality.GloballyHyperbolic
  subset : S ⊆ U
  cauchy : τN.IsTimelikeCauchyOn m ⊤ S
  cauchyOn : τN.IsTimelikeCauchyOn m U S
  cauchy' : τM.IsTimelikeCauchyOn m ⊤ (ψ '' S)

namespace TimeOrientation.IsCommonDevelopment

variable {gN : Metric E N} {gM : Metric E' M} {τN : TimeOrientation gN} {τM : TimeOrientation gM}
  {l : ℕ∞ω} {U : Opens N} {ψ : N → M} {S : Set N}

/-- The same with the Cauchy surfaces of ETT (`Causal.Causality.IsCauchySurface`), which every inextensible
causal curve meets once. -/
theorem of_isCauchySurface {m : ℕ∞ω} (hm : m ≠ 0) (h1 : τN.IsMorOn τM l U ψ) (h2 : InjOn ψ U)
    (h3 : τN.causality.GloballyHyperbolic) (h4 : τM.causality.GloballyHyperbolic) (h5 : S ⊆ U)
    (h6 : τN.causality.IsCauchySurface S) (h7 : τN.causality.IsCauchySurfaceOn U S)
    (h8 : τM.causality.IsCauchySurface (ψ '' S)) : τN.IsCommonDevelopment τM l m U ψ S :=
  ⟨h1, h2, h3, h4, h5, isTimelikeCauchyOn_of_isCauchySurfaceOn hm h6,
    isTimelikeCauchyOn_of_isCauchySurfaceOn hm h7, isTimelikeCauchyOn_of_isCauchySurfaceOn hm h8⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space N] [T2Space M]
  (hdim : Module.finrank ℝ E = Module.finrank ℝ E')

section Class

variable {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k N] [IsManifold 𝓘(ℝ, E') k M] (hgN : gN.IsCkMetric n)
  (hgM : gM.IsCkMetric n) (hl : 2 ≤ l) (hml : (m : ℕ∞ω) ≤ l)
  (h : τN.IsCommonDevelopment τM l m U ψ S)
include hdim hm hmn hk hgN hgM hml h

/-- `U` is causally convex in `N`, its image is open and causally convex in `M`, and every point of `∂U` is
in the chronological future or past of a point of `U`. -/
theorem causallyConvexIn : τN.causality.CausallyConvexIn (U : Set N) ⊤ ∧
    (∃ V : Opens M, (V : Set M) = ψ '' U ∧ τM.causality.CausallyConvexIn (V : Set M) ⊤) ∧
    ∀ p ∉ U, ∃ y ∈ U, τN.causality.lt ⊤ y p ∨ τN.causality.lt ⊤ p y := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  haveI : IsManifold 𝓘(ℝ, E) m N := .of_le (n := k) (le_self_add.trans (hmn.trans (le_self_add.trans hk)))
  haveI : IsManifold 𝓘(ℝ, E') m M := .of_le (n := k) (le_self_add.trans (hmn.trans (le_self_add.trans hk)))
  have hψ := h.isMorOn.of_le hml
  refine ⟨h.cauchy.causallyConvexIn hm hmn hk hgN h.cauchyOn h.globallyHyperbolic.1,
    ⟨(hψ.isEMorphismOn hdim hm0).imageOpens U le_rfl, rfl, ?_⟩,
    fun p hp ↦ h.cauchy.exists_lt_or_lt hm hmn hk hgN h.subset hp⟩
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨le_top, by rintro _ ⟨x, -, -⟩; exact hN.elim x⟩
  · exact h.cauchy'.causallyConvexIn hm hmn hk hgM
      (h.cauchyOn.image hdim hm0 hψ h.injOn rfl h.subset) h.globallyHyperbolic'.1

include hl

/-- **The local extension `ψ̂ = exp ∘ dψ ∘ exp⁻¹`** at a point `p` with a corresponding point `q`, for metrics
of class C^n on manifolds of class C^{n+1}, `m + 1 ≤ n`: `φ` is a C^m diffeomorphism of an open neighbourhood
of `p` onto an open set of `M`, with `φ p = q` and `φ = ψ` in `U`. -/
theorem exists_local_extension {p : N} {q : M} (hp : p ∈ frontier (U : Set N))
    (hc : Causal.CBG.Corresponds (U : Set N) ψ p q) :
    ∃ φ : OpenPartialHomeomorph N M, p ∈ φ.source ∧ φ p = q ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') m φ φ.source ∧ ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) m φ.symm φ.target ∧
      EqOn φ ψ (φ.source ∩ U) ∧
      ∃ x₀ ∈ U, ∀ z ∈ φ.source, ∃ v : TangentSpace 𝓘(ℝ, E) x₀,
        (⟨x₀, v⟩ : TangentBundle 𝓘(ℝ, E) N) ∈ gN.expDomain ∧ gN.exp ⟨x₀, v⟩ = z ∧
        (⟨ψ x₀, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ x₀ v⟩ : TangentBundle 𝓘(ℝ, E') M) ∈ gM.expDomain ∧
        φ z = gM.exp ⟨ψ x₀, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ x₀ v⟩ := by
  haveI : Nonempty N := ⟨p⟩
  obtain ⟨hU, ⟨V, hVU, hV⟩, hside⟩ := h.causallyConvexIn hdim hm hmn hk hgN hgM hml
  have hl0 : l ≠ 0 := (lt_of_lt_of_le (by norm_num) hl).ne'
  refine exists_extension hdim hm hmn hk hgN hgM hl h.isMorOn
    (h.isMorOn.isCorrPair hdim hl0 h.injOn hVU hU hV) h.globallyHyperbolic h.globallyHyperbolic' hU hV hc
    (hside p ?_)
  rw [U.isOpen.frontier_eq] at hp; exact hp.2

/-- **Sbierski's Lemma 3.8 in finite regularity**: metrics of class C^n on manifolds of class C^{n+1},
`m + 1 ≤ n`, and `ψ` of class C^l, `l ≥ 2`, `l ≥ m`. The conclusions are those of `sbierski_lemma_3_8`, with
C^m in place of smooth and the derivatives of the metrics up to the order `m - 1`. -/
theorem exists_extension_of_class :
    (∃ O : Opens N, Causal.CBG.correspondingSet (U : Set N) ψ = (O : Set N) ∩ frontier (U : Set N)) ∧
    ∃ Ψ : N → M, EqOn Ψ ψ U ∧
      (∀ p ∈ Causal.CBG.correspondingSet (U : Set N) ψ, Ψ p ∈ frontier (ψ '' U) ∧
        Causal.CBG.Corresponds (U : Set N) ψ p (Ψ p)) ∧
      InjOn Ψ (U ∪ Causal.CBG.correspondingSet (U : Set N) ψ) ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') m Ψ (U ∪ Causal.CBG.correspondingSet (U : Set N) ψ) ∧
      ∀ p ∈ (U : Set N) ∪ Causal.CBG.correspondingSet (U : Set N) ψ,
        ∃ φ : OpenPartialHomeomorph N M, p ∈ φ.source ∧
          ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') m φ φ.source ∧
          ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) m φ.symm φ.target ∧
          EqOn φ Ψ (φ.source ∩ (U ∪ Causal.CBG.correspondingSet (U : Set N) ψ)) ∧
          φ.source ∩ frontier (U : Set N) ⊆ Causal.CBG.correspondingSet (U : Set N) ψ ∧
          ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k N, ∀ x ∈ φ.source ∩ closure (U : Set N),
            x ∈ e.source → ∀ i : ℕ, (i : ℕ∞ω) + 1 ≤ m →
              iteratedFDeriv ℝ i (gM.pullCoordIn φ e) (e x) =
                iteratedFDeriv ℝ i (gN.coordIn e) (e x) := by
  obtain ⟨hU, ⟨V, hVU, hV⟩, hside⟩ := h.causallyConvexIn hdim hm hmn hk hgN hgM hml
  refine exists_extension_correspondingSet hdim hm hmn hk hgN hgM hl h.isMorOn h.globallyHyperbolic
    h.globallyHyperbolic' hml h.injOn hVU hU hV fun p hp ↦ hside p ?_
  rw [U.isOpen.frontier_eq] at hp; exact hp.2

end Class

/-! ### Smooth metrics -/

section Smooth

variable [IsManifold 𝓘(ℝ, E) ∞ N] [IsManifold 𝓘(ℝ, E') ∞ M] (hgN : gN.IsCkMetric ∞)
  (hgM : gM.IsCkMetric ∞) (h : τN.IsCommonDevelopment τM ∞ ∞ U ψ S)
include hdim hgN hgM h

/-- **Sbierski 1309.7591, Lemma 3.8** (`Maximal_GHD2.tex:585–588`). Let `U` be a common globally hyperbolic
development of `N` and `M`, with the isometric embedding `ψ : U → M`, all smooth, and let
`C = Causal.CBG.correspondingSet U ψ` be the set of the points of `∂U` with a corresponding boundary point.

1. **`C` is open in `∂U`.**
2. **`ψ` extends smoothly to `Ψ : U ∪ C → M`.** `Ψ = ψ` on `U`, and `Ψ p ∈ ∂ψ(U)` is the point corresponding to
   `p ∈ C`; `Ψ` is injective on `U ∪ C` and smooth there; and near each point of `U ∪ C` it is the restriction
   of a **smooth diffeomorphism `φ` of an open set onto an open set of `M`**.
3. **`φ^* g' = g` with all the derivatives at the points of `closure U`** in the source of `φ`: `φ` is
   isometric at these points, and in every chart of the smooth atlas the coefficients of the two metrics have
   the same derivatives of every order (`eq_and_fderiv_eq_of_iteratedFDeriv_eq` for the first one). -/
theorem sbierski_lemma_3_8 :
    (∃ O : Opens N, Causal.CBG.correspondingSet (U : Set N) ψ = (O : Set N) ∩ frontier (U : Set N)) ∧
    ∃ Ψ : N → M, EqOn Ψ ψ U ∧
      (∀ p ∈ Causal.CBG.correspondingSet (U : Set N) ψ, Ψ p ∈ frontier (ψ '' U) ∧
        Causal.CBG.Corresponds (U : Set N) ψ p (Ψ p)) ∧
      InjOn Ψ (U ∪ Causal.CBG.correspondingSet (U : Set N) ψ) ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ Ψ (U ∪ Causal.CBG.correspondingSet (U : Set N) ψ) ∧
      ∀ p ∈ (U : Set N) ∪ Causal.CBG.correspondingSet (U : Set N) ψ,
        ∃ φ : OpenPartialHomeomorph N M, p ∈ φ.source ∧
          ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ φ.source ∧
          ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ.symm φ.target ∧
          EqOn φ Ψ (φ.source ∩ (U ∪ Causal.CBG.correspondingSet (U : Set N) ψ)) ∧
          φ.source ∩ frontier (U : Set N) ⊆ Causal.CBG.correspondingSet (U : Set N) ψ ∧
          (∀ x ∈ φ.source ∩ closure (U : Set N), ∀ v w : TangentSpace 𝓘(ℝ, E) x,
            gM.val (φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ x w) =
              gN.val x v w) ∧
          ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ N, ∀ x ∈ φ.source ∩ closure (U : Set N),
            x ∈ e.source → ∀ i : ℕ,
              iteratedFDeriv ℝ i (gM.pullCoordIn φ e) (e x) =
                iteratedFDeriv ℝ i (gN.coordIn e) (e x) := by
  obtain ⟨h1, Ψ, h2, h3, h4, h5, h6⟩ := h.exists_extension_of_class (m := ⊤) hdim (by simp) (n := ∞)
    (k := ∞) (by simp) (by simp) hgN hgM
    (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top) le_rfl
  refine ⟨h1, Ψ, h2, h3, h4, h5, fun p hp ↦ ?_⟩
  obtain ⟨φ, h7, h8, h9, h10, h11, h12⟩ := h6 p hp
  have h13 : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ N, ∀ x ∈ φ.source ∩ closure (U : Set N),
      x ∈ e.source → ∀ i : ℕ, iteratedFDeriv ℝ i (gM.pullCoordIn φ e) (e x) =
        iteratedFDeriv ℝ i (gN.coordIn e) (e x) := fun e he x hx hxe i ↦
    h12 e he x hx hxe i (by exact_mod_cast le_top)
  refine ⟨φ, h7, h8, h9, h10, h11, fun x hx v w ↦ ?_, h13⟩
  have h14 := h13 _ (IsManifold.chart_mem_maximalAtlas x) x hx (mem_chart_source E x)
  exact Metric.val_mfderiv_eq_of_pullCoordIn_eq (IsManifold.chart_mem_maximalAtlas x)
    (mem_chart_source E x) (eq_and_fderiv_eq_of_iteratedFDeriv_eq (h14 0) (h14 1)).1 v w

/-- **The set `C` of the paper**, whose corresponding points are asked in `∂ψ(U)`, is
`Causal.CBG.correspondingSet`. -/
theorem correspondingSet_eq : Causal.CBG.correspondingSet (U : Set N) ψ =
    {p | p ∈ frontier (U : Set N) ∧ ∃ q ∈ frontier (ψ '' U), Causal.CBG.Corresponds (U : Set N) ψ p q} := by
  obtain ⟨-, Ψ, -, h1, -⟩ := h.sbierski_lemma_3_8 hdim hgN hgM
  ext p
  exact ⟨fun hp ↦ ⟨hp.1, Ψ p, h1 p hp⟩, fun ⟨h2, q, _, h3⟩ ↦ ⟨h2, q, h3⟩⟩

end Smooth

end TimeOrientation.IsCommonDevelopment

end Lorentz
