import Lorentz.CommonDevelopments
import Lorentz.Constraints
import Lorentz.CauchyNotions
import Causal.GluingHausdorff

/-!
# Sbierski's definitions 2.1–2.4 and 3.5, as printed, in vacuum

Target T-loc-vacuum-definitions (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 1. Certified (Sbierski, *On the existence of
a maximal Cauchy development*, arXiv:1309.7591, `papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex`):

* **`mghddef:globally_hyperbolic_development_ghd`** — Definition 2.1, `:360–367`: `Lorentz.GHD`, of the initial data `Lorentz.VacuumData`.
* **`mghddef:extension`** — Definition 2.2, `:369–372`: `Lorentz.GHD.IsExtension`.
* **`mghddef:PreDefCGHD`** — Definition 2.3, `:374–377`: `Lorentz.GHD.IsCGHD`.
* **`mghddef:DefCGHD`** — Definition 2.4, `:383–386`: `Lorentz.GHD.IsCGHDIn`.
* **`mghddef:DefBound`** — Definition 3.5, `:527–533`: `Lorentz.GHD.IsCorrespondingBoundaryPoints`.

Stipulations: `:340–343`; initial data: `:353–358`. The definitions, in this order:

> A \emph{globally hyperbolic development} (GHD) $(M,g,\iota)$ of initial data $(\overline{M},\bar{g},\bar{k})$ is a time
> oriented, globally hyperbolic Lorentzian manifold $(M,g)$ that satisfies the vacuum Einstein equations, together with an
> embedding $\iota : \overline{M} \to M$ such that (1) $\iota^*(g) = \bar{g}$ (2) $\iota^*(k) = \bar{k}$, where $k$ denotes
> the second fundamental form of $\iota(\overline{M})$ in $M$ with respect to the future normal (3) $\iota(\overline{M})$ is
> a Cauchy surface in $(M,g)$.

> Given two GHDs $(M,g,\iota)$ and $(M',g',\iota')$ of the same initial data, we say that $(M',g',\iota')$ is an
> \emph{extension} of $(M,g,\iota)$ iff there exists a time orientation preserving isometric embedding\footnote{We lay down
> some terminology here: An \emph{isometry} is a diffeomorphism that preserves the metric. An \emph{isometric immersion} is
> an immersion that preserves the metric. Finally, an \emph{isometric embedding} is an isometric immersion that is a
> diffeomorphism onto its image.} $\psi : M \to M'$ that preserves the initial data, i.e.\ $\psi \circ \iota = \iota'$.

> Given two GHDs $(M,g,\iota)$ and $(M',g',\iota')$ of initial data $(\overline{M},\bar{g},\bar{k})$, we say that a GHD
> $(U,g_U,\iota_U)$ of the same initial data is a \emph{common globally hyperbolic development} (CGHD) of $(M,g,\iota)$ and
> $(M',g',\iota')$ iff both $(M,g,\iota)$ and $(M',g',\iota')$ are extensions of $(U,g_U,\iota_U)$.

> Given two GHDs $(M,g,\iota)$ and $(M',g',\iota')$ of initial data $(\overline{M},\bar{g},\bar{k})$, we say that a GHD $(U
> \subseteq M,g|_U,\iota)$ is a \emph{common globally hyperbolic development} (CGHD) of $(M,g,\iota)$ and $(M',g',\iota')$
> iff $(M',g',\iota')$ is an extension of $(U,g_U,\iota_U)$.

> Let $U$ be a CGHD of $M$ and $M'$, and let us denote the isometric embedding of $U$ into $M'$ with $\psi$. Two points $p
> \in \partial U \subseteq M$ and $p' \in \partial \psi(U) \subseteq M'$ are called \emph{corresponding boundary points} of
> $U$ iff for all neighbourhoods $V$ of $p$ and for all neighbourhoods $V'$ of $p'$ one has $$ \psi^{-1}\big( V' \cap
> \psi(U)\big) \cap V \neq \emptyset\;. $$

The declarations:

* `VacuumData K`: **initial data for the vacuum Einstein equations**: a connected `d`-dimensional Riemannian manifold, `d ≥ 1`, with a
  symmetric tensor field, that satisfy the constraint equations.
* `GHD E D`: **Def 2.1**, a globally hyperbolic development of `D`: a connected Hausdorff manifold with a smooth time-oriented
  Ricci-flat metric and an embedding of the data. `isGHD_iff_printed`: the clauses of `IsGHD`, one by one, with O'Neill's global
  hyperbolicity.
* `GHD.IsExtension M' M`: **Def 2.2**. `GHD.isExtension_iff_printed`: with a diffeomorphism onto an open set, as in the footnote.
* `GHD.IsCGHD U M M'`: **Def 2.3**. `GHD.IsCGHDIn M M' U`: **Def 2.4**, `U` an open subset of `M`.
  `GHD.isCGHDIn_iff`: it is `IsCommonGHD` of `Lorentz/CommonDevelopments.lean`.
* `GHD.IsCorrespondingBoundaryPoints M M' U p p'`: **Def 3.5**. `GHD.isCorrespondingBoundaryPoints_iff`: the printed condition.

## Hypothesis checklist

| paper | here |
|---|---|
| all manifolds and tensor fields smooth | ✓ carried |
| Lorentzian manifolds connected, time oriented | ✓ carried, in `GHD` |
| manifolds Hausdorff, second countable | ✓ carried; for `M` second countability is derived (`GHD.secondCountableTopology`, Geroch) |
| dimension `d + 1`, `d ≥ 1` | ✓ carried: `VacuumData.one_le_finrank`, `GHD.finrank_add_one` |
| `ḡ` Riemannian, `k̄` symmetric, `M̄` connected | ✓ carried |
| the constraint equations | ✓ carried: `VacuumData.constraints` |
| `Ric(g) = 0` | ✓ carried: `GHD.isRicciFlat` |
| `ι^* g = ḡ`, `ι^* k = k̄`, future normal | ✓ carried; `k(v, w) = g(∇_v N, w)`, the paper gives no sign |
| `ι(M̄)` a Cauchy surface | ✓ carried, for the inextendible piecewise smooth timelike curves; equivalent to ETT's notion (`GHD.isCauchySurface`, `isGHD_iff_causal`) |

## SCOPE (disclosed)

* The model spaces: `M̄` is modelled on `K`, `M` on `E`, real normed spaces of dimension `d` and `d + 1`.
* The spacetimes and `M̄` are in the universe of `E`: `GHD E D` is in the next one, the paper's « proper class ».
* « `U ⊆ M` » in Def 2.4 is an open subset: `(U, g|_U)` is a Lorentzian manifold of the dimension of `M`.
* `M̄` second countable is asked, as part of « manifold ». By hand it follows from the rest, a connected Riemannian manifold being metrizable.
* The sign of `k` is a convention that the paper does not give. With the other one a GHD of `(ḡ, k̄)` is, here, a GHD of `(ḡ, -k̄)`, which are
  initial data too (`InitialData.satisfiesVacuumConstraints_neg_iff`).
* The paper gives no definition of a Cauchy surface; its proofs count inextendible timelike curves (`:473`, `:502`, `:699`, `:767`), here
  **piecewise** smooth, as in Cor 3.2 and Lemma 3.8. If only curves without corners were counted, the condition would ask less; that it is the
  same is not proved.
* Nothing here uses Theorem 2.6, so nothing depends on OQ-186. Nor on OQ-184: `isGHD_iff_causal`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

open Causal.CBG

universe u w

/-! ### Initial data -/

/-- **Initial data `(M̄, ḡ, k̄)` for the vacuum Einstein equations** (Sbierski 1309.7591, `Maximal_GHD2.tex:353–358`), modelled on `K`: a
connected `d`-dimensional smooth manifold, `d ≥ 1` (`:343`), a smooth Riemannian metric `ḡ` and a smooth symmetric 2-covariant tensor field
`k̄`, that satisfy the constraint equations. -/
structure VacuumData (K : Type w) [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] where
  /-- The manifold `M̄`. -/
  carrier : Type u
  [top : TopologicalSpace carrier]
  [cs : ChartedSpace K carrier]
  [man1 : IsManifold 𝓘(ℝ, K) 1 carrier]
  [man : IsManifold 𝓘(ℝ, K) ∞ carrier]
  [t2 : T2Space carrier]
  [sc : SecondCountableTopology carrier]
  [conn : ConnectedSpace carrier]
  /-- The metric `ḡ` and the tensor field `k̄`. -/
  data : InitialData K carrier
  constraints : data.SatisfiesVacuumConstraints
  one_le_finrank : 1 ≤ finrank ℝ K

attribute [instance] VacuumData.top VacuumData.cs VacuumData.man1 VacuumData.man VacuumData.t2 VacuumData.sc VacuumData.conn

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-! ### Def 2.1 -/

section Printed

variable {Sig : Type u} [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) 1 Sig] {D : InitialData K Sig}
  {M : Type u} [TopologicalSpace M] {s : (vacuumPreGeometry E).Str M} {ι : Sig → M}

/-- **Def 2.1, clause by clause** (`Maximal_GHD2.tex:360–367`), on a Hausdorff `M` with a smooth time-oriented Ricci-flat metric (these are in
`s`): `ι` is a smooth embedding, the dimension is `d + 1`, `ι^* g = ḡ`, `ι^* k = k̄` with `k` the second fundamental form for the future
normal, `M` is globally hyperbolic in O'Neill's sense, and `ι(Sig)` is met exactly once by every inextendible timelike curve. -/
theorem isGHD_iff_printed [T2Space M] : letI := s.1.cs; haveI := s.1.man1; IsGHD D s ι ↔
    ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ ι ∧ IsEmbedding ι ∧ (∀ x, Injective (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι x)) ∧ finrank ℝ K + 1 = finrank ℝ E ∧
    (∀ (x : Sig) (v w : TangentSpace 𝓘(ℝ, K) x),
      s.1.g.val (ι x) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι x v) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι x w) = D.metric.inner x v w) ∧
    (∃ h : s.1.g.IsSpacelikeHypersurface K ι, ∀ (x : Sig) (v w : TangentSpace 𝓘(ℝ, K) x),
      h.secondFundamentalForm s.1.τ x v w = D.second x v w) ∧
    ((∀ p : M, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ c : ℝ → M,
        s.1.τ.causality.CausalCurveOn ⊤ c 0 1 → c 0 ∈ V → c 1 ∈ V → ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ U) ∧
      ∀ p q : M, s.1.τ.causality.le ⊤ p q → p ≠ q →
        IsCompact (s.1.τ.causality.Jplus ⊤ {p} ∩ s.1.τ.causality.Jminus ⊤ {q})) ∧
    ∀ (I : Set ℝ) (c : ℝ → M), s.1.τ.IsInextendibleTimelike ∞ ⊤ I c → ∃! x, x ∈ c '' I ∩ range ι := by
  letI := s.1.cs; haveI := s.1.man1
  constructor
  · intro h
    have a : s.1.τ.IsDevelopmentOf K ⊤ ι := h.isPaperDev
    exact ⟨a.contMDiff, a.isEmbedding, a.isSpacelikeHypersurface.mfderiv_injective, a.isSpacelikeHypersurface.finrank_add_one,
      h.induced_eq, ⟨a.isSpacelikeHypersurface, h.second_eq⟩,
      s.1.τ.globallyHyperbolic_iff_oNeill.1 (Causal.Causality.globallyHyperbolicOn_top.1 a.globallyHyperbolicOn),
      a.isTimelikeCauchyOn⟩
  · rintro ⟨h1, h2, -, -, h5, ⟨h6, h7⟩, h8, h9⟩
    have a : s.1.τ.IsDevelopmentOf K ⊤ ι := ⟨h1, h2, h6, subset_univ _,
      Causal.Causality.globallyHyperbolicOn_top.2 (s.1.τ.globallyHyperbolic_iff_oNeill.2 h8), h9⟩
    exact ⟨a, h5, h7⟩

/-- **Def 2.1 does not depend on the curves that define the Cauchy surfaces**: it is the same with ETT's, which count the inextensible causal
curves, only continuous. (OQ-184 asks which notion is of record; for Def 2.1 the two give the same developments.) -/
theorem isGHD_iff_causal [T2Space M] [ConnectedSpace M] : letI := s.1.cs; haveI := s.1.man1; IsGHD D s ι ↔
    ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ ι ∧ IsEmbedding ι ∧ s.1.τ.causality.GloballyHyperbolic ∧
    s.1.τ.causality.IsCauchySurface (range ι) ∧
    (∀ (x : Sig) (v w : TangentSpace 𝓘(ℝ, K) x),
      s.1.g.val (ι x) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι x v) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι x w) = D.metric.inner x v w) ∧
    ∃ h : s.1.g.IsSpacelikeHypersurface K ι, ∀ (x : Sig) (v w : TangentSpace 𝓘(ℝ, K) x),
      h.secondFundamentalForm s.1.τ x v w = D.second x v w := by
  letI := s.1.cs; haveI := s.1.man1; haveI := s.1.man
  haveI := classPreGeometry_secondCountable s
  constructor
  · intro h
    have a : s.1.τ.IsDevelopmentOf K ⊤ ι := h.isPaperDev
    exact ⟨a.contMDiff, a.isEmbedding, Causal.Causality.globallyHyperbolicOn_top.1 a.globallyHyperbolicOn,
      a.isCauchySurfaceOn s.1.isCk, h.induced_eq, a.isSpacelikeHypersurface, h.second_eq⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have a : s.1.τ.IsDevelopmentOf K ⊤ ι := ⟨h1, h2, h6, subset_univ _, Causal.Causality.globallyHyperbolicOn_top.2 h3,
      TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn (by simp) h4⟩
    exact ⟨a, h5, h7⟩

end Printed

variable [FiniteDimensional ℝ K]

variable (E) in
/-- **A globally hyperbolic development `(M, g, ι)` of the initial data `D`** (Sbierski's Def 2.1, `Maximal_GHD2.tex:360–367`): a connected
(`:343`) Hausdorff manifold `M`, modelled on `E`, with a smooth time-oriented Lorentzian metric with `Ric(g) = 0` (`str`), globally
hyperbolic, and a smooth embedding `ι : M̄ → M` with `ι^* g = ḡ`, `ι^* k = k̄`, and `ι(M̄)` a Cauchy surface (`isGHD`;
`isGHD_iff_printed` spells it out). -/
structure GHD (D : VacuumData.{u} K) where
  /-- The manifold `M`. -/
  carrier : Type u
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [conn : ConnectedSpace carrier]
  /-- The atlas, the metric `g`, Ricci-flat, and the time orientation. -/
  str : (vacuumPreGeometry E).Str carrier
  /-- The embedding `ι`. -/
  emb : D.carrier → carrier
  isGHD : IsGHD D.data str emb

attribute [instance] GHD.top GHD.t2 GHD.conn

namespace GHD

variable {D : VacuumData.{u} K}

instance (M : GHD E D) : ChartedSpace E M.carrier := M.str.1.cs
instance (M : GHD E D) : IsManifold 𝓘(ℝ, E) 1 M.carrier := M.str.1.man1
instance (M : GHD E D) : IsManifold 𝓘(ℝ, E) ∞ M.carrier := M.str.1.man

/-- The metric `g`. -/
def metric (M : GHD E D) : Metric E M.carrier := M.str.1.g

/-- The time orientation of `(M, g)`. -/
def orientation (M : GHD E D) : TimeOrientation M.metric := M.str.1.τ

variable (M : GHD E D)

theorem isCkMetric : M.metric.IsCkMetric ∞ := M.str.1.isCk

/-- `Ric(g) = 0`. -/
theorem isRicciFlat : IsRicciFlat M.carrier M.metric := M.str.2

theorem isDevelopmentOf : M.orientation.IsDevelopmentOf K ⊤ M.emb := M.isGHD.isPaperDev

include M in
/-- The dimension of `M` is `d + 1`. -/
theorem finrank_add_one : finrank ℝ K + 1 = finrank ℝ E := M.isDevelopmentOf.isSpacelikeHypersurface.finrank_add_one

/-- `M` is second countable (Geroch). -/
theorem secondCountableTopology : SecondCountableTopology M.carrier := classPreGeometry_secondCountable M.str

theorem globallyHyperbolic : M.orientation.causality.GloballyHyperbolic :=
  Causal.Causality.globallyHyperbolicOn_top.1 M.isDevelopmentOf.globallyHyperbolicOn

/-- `ι(M̄)` is a Cauchy surface of ETT too. -/
theorem isCauchySurface : M.orientation.causality.IsCauchySurface (range M.emb) :=
  haveI := M.secondCountableTopology
  M.isDevelopmentOf.isCauchySurfaceOn M.isCkMetric

/-! ### Def 2.2 -/

variable {M} {M' : GHD E D}

/-- `ψ : M → M'` is a **time orientation preserving isometric embedding that preserves the initial data**, `ψ ∘ ι = ι'` (Def 2.2,
`Maximal_GHD2.tex:369–372`): smooth, `ψ^* g' = g`, `dψ` preserves the future, `ψ` injective. -/
structure IsExtensionMap (M M' : GHD E D) (ψ : M.carrier → M'.carrier) : Prop where
  isMorOn : M.orientation.IsMorOn M'.orientation ∞ ⊤ ψ
  injective : Injective ψ
  comp_eq : ψ ∘ M.emb = M'.emb

/-- **`M'` is an extension of `M`** (Sbierski's Def 2.2, `Maximal_GHD2.tex:369–372`). -/
def IsExtension (M' M : GHD E D) : Prop := ∃ ψ : M.carrier → M'.carrier, IsExtensionMap M M' ψ

theorem isExtension_iff_isExtensionOf : M'.IsExtension M ↔ IsExtensionOf M'.str M'.emb M.str M.emb :=
  ⟨fun ⟨f, a, b, c⟩ ↦ ⟨f, a, b, c⟩, fun ⟨f, a, b, c⟩ ↦ ⟨f, a, b, c⟩⟩

theorem IsExtensionMap.isOpenEmbedding {ψ : M.carrier → M'.carrier} (h : IsExtensionMap M M' ψ) : IsOpenEmbedding ψ := by
  have h1 := h.isMorOn.isEMorphismOn rfl (by simp)
  refine .of_continuous_injective_isOpenMap ?_ h.injective fun U hU ↦ h1.isOpen_image ⟨U, hU⟩ le_top
  exact continuousOn_univ.1 h1.continuousOn

theorem isMorOn_top_iff {ψ : M.carrier → M'.carrier} : M.orientation.IsMorOn M'.orientation ∞ ⊤ ψ ↔
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ ∧ M.metric.IsIsometricMap M'.metric ψ ∧ M.orientation.PreservesTimeOrientation M'.orientation ψ := by
  constructor
  · intro h
    have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ := contMDiffOn_univ.1 h.contMDiffOn
    exact ⟨h1, ⟨h1.of_le (by simp), fun x ↦ h.val_mfderiv x trivial⟩, fun x ↦ h.val_field_neg x trivial⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1.contMDiffOn, fun x _ ↦ h2.val_mfderiv x⟩, fun x _ ↦ h3 x⟩

/-- **Def 2.2 with the words of its footnote** (`Maximal_GHD2.tex:371`): `ψ = Φ`, read in `M'`, is an isometric immersion that is a
diffeomorphism `Φ` onto its image, the open set `V`; it preserves the time orientation and the initial data. -/
theorem isExtension_iff_printed : M'.IsExtension M ↔
    ∃ (V : Opens M'.carrier) (Φ : M.carrier ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ V),
      M.metric.IsIsometricMap M'.metric (Subtype.val ∘ Φ) ∧
      M.orientation.PreservesTimeOrientation M'.orientation (Subtype.val ∘ Φ) ∧ (Subtype.val ∘ Φ) ∘ M.emb = M'.emb := by
  constructor
  · rintro ⟨ψ, h⟩
    let V : Opens M'.carrier := ⟨range ψ, h.isOpenEmbedding.isOpen_range⟩
    let f : M.carrier → V := fun x ↦ ⟨ψ x, mem_range_self x⟩
    have hf : M.orientation.IsMorOn (M'.orientation.restrict V) ∞ ⊤ f :=
      (TimeOrientation.IsMorOn.corestrict_iff (by simp)).2 h.isMorOn
    obtain ⟨Φ, hΦ⟩ := hf.toIsIsometricOn.exists_diffeomorph (by simp)
      ⟨fun x y hxy ↦ h.injective (congrArg Subtype.val hxy), by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩⟩
    have h1 : Subtype.val ∘ Φ = ψ := by rw [hΦ]; rfl
    refine ⟨V, Φ, ?_⟩
    rw [h1]
    exact ⟨(isMorOn_top_iff.1 h.isMorOn).2.1, (isMorOn_top_iff.1 h.isMorOn).2.2, h.comp_eq⟩
  · rintro ⟨V, Φ, h1, h2, h3⟩
    exact ⟨_, isMorOn_top_iff.2 ⟨fun x ↦ contMDiffAt_opens_val_comp_iff.2 (Φ.contMDiff x), h1, h2⟩,
      Subtype.val_injective.comp Φ.injective, h3⟩

/-! ### Def 2.3 -/

/-- **`U` is a common globally hyperbolic development of `M` and `M'`** (Sbierski's first definition, Def 2.3, `Maximal_GHD2.tex:374–377`):
« both `M` and `M'` are extensions of `U` ». -/
def IsCGHD (U M M' : GHD E D) : Prop := M.IsExtension U ∧ M'.IsExtension U

/-! ### Def 2.4 -/

/-- **`(U, g|_U, ι)` is a GHD** of the data `D` of `M`, for an open `U ⊆ M`: `ι(M̄) ⊆ U`, `U` is connected, and the restricted structure is a
globally hyperbolic development. -/
structure IsSubGHD (M : GHD E D) (U : Opens M.carrier) : Prop where
  range_subset : range M.emb ⊆ U
  connectedSpace : ConnectedSpace U
  isGHD : IsGHD D.data (E := E) (P := fun M _ _ _ g ↦ IsRicciFlat M g) (M := U)
    ⟨M.str.1.restrict U, M.str.2.restrict (passesToOpens_isRicciFlat (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)) U⟩
    fun x ↦ ⟨M.emb x, range_subset (mem_range_self x)⟩

/-- The GHD `(U, g|_U, ι)`. -/
def restrict (M : GHD E D) (U : Opens M.carrier) (h : M.IsSubGHD U) : GHD E D :=
  haveI := h.connectedSpace
  { carrier := U
    str := ⟨M.str.1.restrict U,
      M.str.2.restrict (passesToOpens_isRicciFlat (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)) U⟩
    emb := fun x ↦ ⟨M.emb x, h.range_subset (mem_range_self x)⟩
    isGHD := h.isGHD }

/-- **`U ⊆ M` is a common globally hyperbolic development of `M` and `M'`** (Sbierski's second definition, Def 2.4,
`Maximal_GHD2.tex:383–386`): `(U ⊆ M, g|_U, ι)` is a GHD of the data, and « `M'` is an extension of `(U, g|_U, ι)` ». -/
def IsCGHDIn (M M' : GHD E D) (U : Opens M.carrier) : Prop := ∃ h : M.IsSubGHD U, M'.IsExtension (M.restrict U h)

/-- The inclusion of `U` in `M`: `M` is an extension of its open sub-development `U`. -/
theorem isExtensionMap_val {U : Opens M.carrier} (h : M.IsSubGHD U) : IsExtensionMap (M.restrict U h) M Subtype.val :=
  ⟨TimeOrientation.IsMorOn.val M.orientation ∞ (by simp) U ⊤, Subtype.val_injective, rfl⟩

theorem IsExtensionMap.comp {N : GHD E D} {ψ : M.carrier → M'.carrier} {χ : M'.carrier → N.carrier} (hχ : IsExtensionMap M' N χ)
    (hψ : IsExtensionMap M M' ψ) : IsExtensionMap M N (χ ∘ ψ) :=
  ⟨hχ.isMorOn.comp (by simp) hψ.isMorOn fun _ _ ↦ trivial, hχ.injective.comp hψ.injective, by
    rw [comp_assoc, hψ.comp_eq, hχ.comp_eq]⟩

theorem IsExtension.trans {N : GHD E D} (h : N.IsExtension M') (h' : M'.IsExtension M) : N.IsExtension M :=
  ⟨_, h.choose_spec.comp h'.choose_spec⟩

theorem isExtensionMap_id (M : GHD E D) : IsExtensionMap M M id := ⟨.id M.orientation ∞ ⊤, injective_id, rfl⟩

theorem IsExtension.refl (M : GHD E D) : M.IsExtension M := ⟨id, M.isExtensionMap_id⟩

/-- **The image of an extension map is an open sub-development.** -/
theorem IsExtensionMap.isDevelopmentOf_image {W : GHD E D} {ψ : W.carrier → M.carrier} (h : IsExtensionMap W M ψ)
    {U : Opens M.carrier} (hU : (U : Set M.carrier) = range ψ) : M.orientation.IsDevelopmentOf K U M.emb := by
  have himg : ψ '' range W.emb = range M.emb := by rw [← range_comp, h.comp_eq]
  refine isDevelopmentOf_of_isTimelikeCauchyOn M.isCkMetric M.isDevelopmentOf ?_ ?_
  · rw [← himg, hU]; exact image_subset_range _ _
  · rw [← himg]
    exact W.isDevelopmentOf.isTimelikeCauchyOn.image rfl (by simp) h.isMorOn h.injective.injOn
      (by rw [hU, Opens.coe_top, image_univ]) (subset_univ _)

/-- An open sub-development, in the terms of `TimeOrientation.IsDevelopmentOf`: `U` is globally hyperbolic with the Cauchy surface `ι(M̄)`. -/
theorem isSubGHD_iff {U : Opens M.carrier} : M.IsSubGHD U ↔ M.orientation.IsDevelopmentOf K U M.emb := by
  constructor
  · intro h
    exact (isExtensionMap_val h).isDevelopmentOf_image Subtype.range_coe.symm
  · intro h
    have a := isGHD_restrict (D := D.data) (P := fun M _ _ _ g ↦ IsRicciFlat M g)
      (passesToOpens_isRicciFlat (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)) M.isCkMetric M.isRicciFlat h
      M.isGHD.induced_eq M.isGHD.second_eq
    exact ⟨h.range_subset, TimeOrientation.IsTimelikeCauchyOn.connectedSpace (τ := M.orientation.restrict U) (M.isCkMetric.restrict U)
      (TimeOrientation.IsDevelopmentOf.isTimelikeCauchyOn (τ := M.orientation.restrict U) a.isPaperDev)
      (isConnected_range (TimeOrientation.IsDevelopmentOf.isEmbedding (τ := M.orientation.restrict U) a.isPaperDev).continuous), a⟩

/-- A map `ψ` on `U` and its values on `M`: the restriction of `ψ` to `U` is an extension map exactly when `(U, ψ)` is an `IsCommonGHD`. -/
theorem isExtensionMap_restrict_iff {U : Opens M.carrier} (h : M.IsSubGHD U) {ψ : M.carrier → M'.carrier} :
    IsExtensionMap (M.restrict U h) M' (fun x : U ↦ ψ x) ↔ IsCommonGHD K M.str M.emb M'.str M'.emb U ψ := by
  constructor
  · intro a
    exact ⟨isSubGHD_iff.1 h, (TimeOrientation.IsMorOn.restrict_iff (τN := M.orientation) (τM := M'.orientation) (n := ∞) (by simp)).2
      a.isMorOn, fun x hx y hy hxy ↦ congrArg Subtype.val (@a.injective ⟨x, hx⟩ ⟨y, hy⟩ hxy), a.comp_eq⟩
  · intro a
    exact ⟨(TimeOrientation.IsMorOn.restrict_iff (τN := M.orientation) (τM := M'.orientation) (n := ∞) (by simp)).1 a.isMor,
      fun x y hxy ↦ Subtype.ext (a.injOn x.2 y.2 hxy), a.comp_eq⟩

/-- Every map on `U` is the restriction of a map on `M`. -/
theorem exists_eq_restrict {X Y : Type*} [Nonempty Y] {U : Set X} (f : U → Y) : ∃ g : X → Y, (fun x : U ↦ g x) = f := by
  classical
  exact ⟨fun x ↦ if h : x ∈ U then f ⟨x, h⟩ else Classical.arbitrary Y, funext fun x ↦ by simp⟩

/-- **Def 2.4 is `IsCommonGHD`**, the notion of `Lorentz/CommonDevelopments.lean`. -/
theorem isCGHDIn_iff {U : Opens M.carrier} : IsCGHDIn M M' U ↔ ∃ ψ, IsCommonGHD K M.str M.emb M'.str M'.emb U ψ := by
  constructor
  · rintro ⟨h, f, hf⟩
    obtain ⟨ψ, rfl⟩ := exists_eq_restrict (U := (U : Set M.carrier)) f
    exact ⟨ψ, (isExtensionMap_restrict_iff h).1 hf⟩
  · rintro ⟨ψ, h⟩
    have h1 : M.IsSubGHD U := isSubGHD_iff.2 h.isDevelopmentOf
    exact ⟨h1, _, (isExtensionMap_restrict_iff h1).2 h⟩

/-- **An extension map is unique** (Cor 3.2). -/
theorem IsExtensionMap.eq {ψ χ : M.carrier → M'.carrier} (h : IsExtensionMap M M' ψ) (h' : IsExtensionMap M M' χ) : ψ = χ := by
  have key : ∀ {f : M.carrier → M'.carrier}, IsExtensionMap M M' f → IsCommonGHD K M.str M.emb M'.str M'.emb ⊤ f := fun a ↦
    ⟨M.isDevelopmentOf, a.isMorOn, a.injective.injOn, a.comp_eq⟩
  exact funext fun x ↦ (key h).eqOn M.isGHD.isPaperDev (key h') ⟨trivial, trivial⟩

/-! ### Def 3.5 -/

/-- **Corresponding boundary points** (Sbierski's Def 3.5, `Maximal_GHD2.tex:527–533`) of a CGHD `U ⊆ M` of `M` and `M'`: with `ψ` the isometric
embedding of `U` into `M'`, `p ∈ ∂U`, `p' ∈ ∂ψ(U)`, and `ψ⁻¹(V' ∩ ψ(U)) ∩ V ≠ ∅` for all neighbourhoods `V` of `p`, `V'` of `p'`. The
topological condition is `Causal.Gluing.IsCorrespondingBoundaryPair`, for the inclusion of `U` and `ψ`; `ψ` is unique
(`isCorrespondingBoundaryPoints_iff`). -/
def IsCorrespondingBoundaryPoints (M M' : GHD E D) (U : Opens M.carrier) (p : M.carrier) (p' : M'.carrier) : Prop :=
  ∃ (h : M.IsSubGHD U) (ψ : U → M'.carrier), IsExtensionMap (M.restrict U h) M' ψ ∧
    Causal.Gluing.IsCorrespondingBoundaryPair (Subtype.val : U → M.carrier) ψ p p'

/-- **Def 3.5 as printed**, for « the isometric embedding `ψ` of `U` into `M'` ». -/
theorem isCorrespondingBoundaryPoints_iff {U : Opens M.carrier} (h : M.IsSubGHD U) {ψ : U → M'.carrier}
    (hψ : IsExtensionMap (M.restrict U h) M' ψ) {p : M.carrier} {p' : M'.carrier} :
    IsCorrespondingBoundaryPoints M M' U p p' ↔ p ∈ frontier (U : Set M.carrier) ∧ p' ∈ frontier (range ψ) ∧
      ∀ V ∈ 𝓝 p, ∀ V' ∈ 𝓝 p', (Subtype.val '' (ψ ⁻¹' (V' ∩ range ψ)) ∩ V).Nonempty := by
  have key : Causal.Gluing.IsCorrespondingBoundaryPair (Subtype.val : U → M.carrier) ψ p p' ↔
      p ∈ frontier (U : Set M.carrier) ∧ p' ∈ frontier (range ψ) ∧
        ∀ V ∈ 𝓝 p, ∀ V' ∈ 𝓝 p', (Subtype.val '' (ψ ⁻¹' (V' ∩ range ψ)) ∩ V).Nonempty := by
    rw [Causal.Gluing.IsCorrespondingBoundaryPair, show range (Subtype.val : U → M.carrier) = U from Subtype.range_coe]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₄_congr fun V _ V' _ ↦ ⟨?_, ?_⟩
    · rintro ⟨w, h1, h2⟩; exact ⟨w, ⟨w, ⟨h2, mem_range_self w⟩, rfl⟩, h1⟩
    · rintro ⟨_, ⟨w, ⟨h2, -⟩, rfl⟩, h1⟩; exact ⟨w, h1, h2⟩
  rw [← key]
  constructor
  · rintro ⟨h', χ, hχ, hc⟩
    rwa [show ψ = χ from hψ.eq hχ]
  · exact fun hc ↦ ⟨h, ψ, hψ, hc⟩

/-- The notion of `Lorentz/CommonDevelopments.lean`, for a map `ψ` on `M`. -/
theorem isCorrespondingBoundaryPoints_iff_corresponds {U : Opens M.carrier} {ψ : M.carrier → M'.carrier}
    (h : IsCommonGHD K M.str M.emb M'.str M'.emb U ψ) {p : M.carrier} {p' : M'.carrier} :
    IsCorrespondingBoundaryPoints M M' U p p' ↔
      p ∈ frontier (U : Set M.carrier) ∧ p' ∈ frontier (ψ '' U) ∧ Corresponds (U : Set M.carrier) ψ p p' := by
  have h1 : M.IsSubGHD U := isSubGHD_iff.2 h.isDevelopmentOf
  rw [isCorrespondingBoundaryPoints_iff h1 ((isExtensionMap_restrict_iff h1).2 h), image_eq_range]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₄_congr fun V _ V' _ ↦ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨w, ⟨h2, -⟩, rfl⟩, h3⟩; exact ⟨w, w.2, h3, h2⟩
  · rintro ⟨w, hw, h3, h2⟩; exact ⟨w, ⟨⟨w, hw⟩, ⟨h2, mem_range_self (f := fun x : U ↦ ψ x) ⟨w, hw⟩⟩, rfl⟩, h3⟩

end GHD

end Lorentz
