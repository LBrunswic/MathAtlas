import GX.BBS.KappaVertex
import GX.BBS.HSSuspension
import GX.BBS.HSCheminsing
import GX.Suspension.Affine

/-!
# Singular κ-spacetimes, at every κ, and the suspension `e(Σ)` of a singular HS-surface: the cone over `Σ`, singular along the vertex and the rays over `𝒮`

Target `T-bbs-singular-ads-spacetime` (`roadmap/roadmap.toml`; DEC-213, DEC-214, DEC-216,
DEC-225 (a)–(c), DEC-226 (a), DEC-251). Source `papers/bbs/legacy/labeled/colI_v1.tex`,
l.955–964. Imports the strict `GX.BBS.KappaVertex` (with `GX.BBS.KappaSuspension`,
`GX.BBS.KappaModel`), `GX.BBS.HSSuspension`, `GX.BBS.HSCheminsing`, `GX.Suspension.Affine`.
0 `sorry`, standard axioms only. **Not marked** (readings, SCOPE (a)–(c)):

* `bbsdef:singular_ads_spacetime_manifold` — `colI_v1.tex:957` — `GX.IsSingularKSpacetime κ M A`
  (every `κ`, DEC-214), stated at `κ = −1` as `GX.IsSingularAdSSpacetime`; the variants
  `GX.IsSingularKSpacetimeCentred` (`x ↦ p̄`) and `GX.IsSingularKSpacetimeLiteral` (a
  neighbourhood isomorphic to the whole of `e(Σ)`, the printed words) both imply it.

> The construction of AdS-manifolds $e(\Sigma)$ extends to singular HS-surfaces: (l.955)
>
> A singular AdS spacetime is a 3-manifold $M$ containing a closed subset $\cL$ (the singular
> set) such that $M \setminus \cL$ is a regular AdS-spacetime, and such that every $x$ in $\cL$
> admits a neighborhood AdS-isomorphic to the suspension $e(\Sigma)$ of a singular HS-surface.
> (l.957–960)
>
> Since we require $M$ to be a manifold, each cone $e(\Sigma)$ must be a 3-ball, \textit{i.e.}
> each surface $\Sigma$ must be actually homeomorphic to the 2-sphere. (l.963–964)

## Main declarations

* **Singular `(G, X)`-structures** `GX.SingularChartStructure G X M` (a set `𝓛`, an atlas of
  `M ∖ 𝓛` with chart changes in `G`; `GX.SingularHSStructure` is the case `(SO₀(1,2), HS²)`),
  `𝓛` closed (`isClosed_sing`), `M ∖ 𝓛` a `(G, X)`-manifold (`hasGroupoid_reg`), isomorphisms of
  open sets `IsIso` (`isIso_refl`); `GX.SingularKStructure κ M` at `(G_κ, X_κ)`.
  **3-manifolds** `GX.IsTopologicalManifold 3` (`n = 2` is `IsTopologicalSurface`,
  `isTopologicalManifold_two_iff`).
* **The radial trivialisation.** `GX.LiftedChart`: an HS-chart `χ` with a continuous lift
  `V σ = ‖V σ‖ χ(σ)`; `GX.LiftedSingularHSStructure` (lifts changing by `SO₀(1,2)`), its HS-structure
  `toSingular`, lifted isomorphisms `IsLiftedIso` (`IsLiftedIso.isIso`). **`GX.IsLiftedSingularHSSurface`**:
  near each point of `𝒮` a lifted isomorphism onto an open subset of `𝔢(L)` carrying the lifts
  `cos t · p + sin t · W(σ)` of developing data `Δ` (`GX.GammaLinkCircle.DevData.liftedSusp`,
  `GX.liftedConeChart`, `GX.suspVec`; forgetting the lifts gives `suspStructure`:
  `toSingular_liftedSusp`); it implies `GX.IsSingularHSSurface`
  (`IsLiftedSingularHSSurface.isSingularHSSurface`).
* **`e(Σ)`** (`GX.LiftedSingularHSStructure.kSuspStructure κ B`): the cone `susp(Σ)`, singular set
  the vertex and the rays over `𝒮` (`kSuspStructure_sing`, complement `susp*(Σ ∖ 𝒮)`:
  `compl_kSuspSing`), charts the κ-cone charts `[σ, r] ↦ Ξ_κ(r V(σ))` (`GX.LiftedChart.kConeChart`,
  through `radialChart` and `GX.kStraightChart`) onto the pieces `e(U) ∖ p₀` (`kConeChart_target`),
  changing by `diag(1, g)` (`kConeChart_eventually_eq`).
* **The regular part is gx's `e*(Σ ∖ 𝒮)`** (the title's « `e(Σ ∖ 𝒮) ∖ p̄` »):
  `LiftedSingularHSStructure.regHomeoGlue : (e(Σ) ∖ 𝓛) ≃ₜ GX.KSuspReg κ 2 (Σ ∖ 𝒮)`, over `Σ ∖ 𝒮`
  (`proj_regHomeoGlue`) and the identity in charts (`chartFun_regHomeoGlue`), so a
  `(G_κ, X_κ)`-isomorphism onto the strict gluing of `GX.BBS.KappaSuspension`; independent of
  the lifted chart used (`glueAt_congr`, `radAt_congr`).
* **l.963–964, the « if » half**: `Σ ≃ₜ S²` ⇒ `e(Σ) ≃ₜ ℝ³` (`GX.suspHomeoR3`,
  `GX.isTopologicalManifold_susp`).
* **Instances.** `e(Σ)` is a singular κ-spacetime, literally, for every lifted singular
  HS-surface `Σ ≅ S²` (`LiftedSingularHSStructure.isSingularKSpacetime`, `…Literal`); **`e(𝔢(L))`
  for every `(Γ_p, ℓ(p))`-circle, every `Δ`, every `κ`** (`GammaLinkCircle.DevData.isSingularKSpacetime`),
  singular set the line through the vertex over `±p̄` (`kSuspStructure_sing_eq`, `GX.singLine`
  continuous and injective); **at `κ = −1`, an elliptic `L` of cone angle `3π ≠ 2π`**
  (`GX.exists_singularAdS_elliptic`); `e(HS²)` with `𝓛 = ∅` (`GX.isSingularKSpacetime_kSuspVHS`,
  on gx's `e(HS²) = KSuspV κ (KAtlas.single 2) ≃ₜ E_κ(p₀)`), and the cone `e(HS²)` with
  `𝓛 = {p̄}`, centred and literal (`GX.isSingularKSpacetimeCentred_hs2`).

## Hypothesis checklist

| BBS | here |
|---|---|
| « a 3-manifold `M` » (l.957) | ⚠ reading: Hausdorff, locally `≃ₜ ℝ³` (`IsTopologicalManifold 3`), as DEC-216 reads « surface » |
| « a closed subset `𝓛` » (l.957–958) | ✓ `A.sing`, closed by construction (`isClosed_sing`) |
| « `M ∖ 𝓛` a regular AdS-spacetime » (l.958) | ✓ an atlas of `M ∖ 𝓛` with chart changes in `G_κ` (`hasGroupoid_reg`); `κ = −1`: `(kGroup (−1) 2, kModel (−1) 2)`, KappaModel SCOPE (a)–(b) |
| « a neighborhood AdS-isomorphic to the suspension `e(Σ)` » (l.959–960) | ⚠ reading: to an open subset of `e(Σ)` (SCOPE (a)); the printed and the centred readings are `…Literal`, `…Centred`, both imply it |
| « `e(Σ)` of a singular HS-surface » (l.955, l.960) | ⚠ reading: `Σ` with a radial trivialisation (SCOPE (b)); forgetting it, a singular HS-surface |
| « each `Σ` must be … the 2-sphere » (l.963–964, prose after the definition) | ⚠ partial: the « if » half (`suspHomeoR3`); the « only if » half not formalized, and under the reading of record not a consequence at points of the singular rays (SCOPE (c)) |
| κ (DEC-214) | ✓ every `κ`; stated at `κ = −1` |

## SCOPE (disclosed)

* **(a) « a neighborhood AdS-isomorphic to `e(Σ)` ».** Read as `bbsdef:singular_hs_surface_oriented_surface`
  reads its local models (l.951–952, « an open subset of the suspension »): `x` has an open
  neighbourhood isomorphic to an open subset of `e(Σ)`, `x` not necessarily sent to the vertex.
  The whole `e(Σ)` has a fixed size for `κ ≠ 0` (`E_κ(p₀)` is bounded by the conjugate points),
  so the literal reading would constrain how close singular points may be ([r], not formalized);
  the centred reading
  (`x ↦ p̄`) is the one l.966–981 use for singular lines. Both are defined and imply the reading
  of record; the converse (centring a point of a singular ray by a translation along the ray,
  l.979–981) is not formalized.
* **(b) `e(Σ)` for a singular `Σ`** (l.955 « extends » without a construction). The pieces `e(U)`
  of the regular part glue as in l.646–651; the topology at the rays over `𝒮` and at the
  vertex is taken here through a radial trivialisation (NOTES-3+1 N6; `GX.BBS.KappaVertex`
  SCOPE (c)); that one is needed is [r]: a lift-free gluing of `e*(Σ ∖ 𝒮)` to local pieces
  `e(𝔢(V))` along their regular parts is not ruled out. The trivialisation is taken as data, a lifted atlas, required to agree near `𝒮` with the lifts of developing data of the
  local model `𝔢(L)` (`IsLiftedSingularHSSurface`); for `𝔢(L)` itself these are canonical given
  `Δ`. Off `𝓛` the lifts do not matter: `e(Σ) ∖ 𝓛` is gx's `e*(Σ ∖ 𝒮)` (`regHomeoGlue`).
  **Lift existence is the obstacle to a mark**: only « lifted ⇒ singular HS-surface » is proved
  (`IsLiftedSingularHSSurface.isSingularHSSurface`); the converse (every singular HS-surface
  admits such lifts) is likely routine for paracompact `Σ ∖ 𝒮` (a positive cocycle, a
  coboundary by a partition of unity, the lifts near `𝒮` pinned to the model's) and is open in
  DEC-216's non-paracompact generality. Without it the definition sits inside the printed one.
  Not formalized either: that `e(Σ)` is independent of the lifts (and of `Δ`) up to isomorphism
  near `𝓛`.
* **(c) Not here.** The « only if » of l.963–964 (`e(Σ)` a manifold ⇒ `Σ ≅ S²`) needs invariance
  of domain or local homology; that the rays over the apices of `𝔢(L)` are genuinely singular when
  `L ≇ ℓ(p)` (here they are in `𝓛` by construction, as DEC-226 (a) allows); `bbsdef:singline`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Singular `(G, X)`-chart structures -/

section ChartStructure

/-- **A singular `(G, X)`-structure** on `M`: a set `𝓛` and a `(G, X)`-atlas of charts of `M`
whose sources cover exactly `M ∖ 𝓛`. -/
structure SingularChartStructure (G : Type*) (X : Type*) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (M : Type*) [TopologicalSpace M] where
  /-- the singular set `𝓛` -/
  sing : Set M
  /-- the charts of `M ∖ 𝓛` -/
  atlas : Set (OpenPartialHomeomorph M X)
  /-- the chart changes lie in `G` -/
  compatible : ∀ e ∈ atlas, ∀ e' ∈ atlas, e.symm.trans e' ∈ gxGroupoid G X
  /-- the charts cover exactly `M ∖ 𝓛` -/
  support_eq : support atlas = singᶜ

namespace SingularChartStructure

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

theorem isOpen_compl_sing (A : SingularChartStructure G X M) : IsOpen A.singᶜ := by
  rw [← A.support_eq]
  exact isOpen_biUnion fun e _ => e.open_source

/-- **The singular set is closed.** -/
theorem isClosed_sing (A : SingularChartStructure G X M) : IsClosed A.sing :=
  isOpen_compl_iff.1 A.isOpen_compl_sing

/-- An isomorphism of singular `(G, X)`-structures between the open sets `φ.source` and
`φ.target`: a homeomorphism matching the singular sets which reads, near every regular point and
in any two charts, as an element of `G`. -/
def IsIso (A : SingularChartStructure G X M) (B : SingularChartStructure G X N)
    (φ : OpenPartialHomeomorph M N) : Prop :=
  (∀ x ∈ φ.source, φ x ∈ B.sing ↔ x ∈ A.sing) ∧
    ∀ x ∈ φ.source, x ∉ A.sing → ∀ e ∈ A.atlas, x ∈ e.source → ∀ e' ∈ B.atlas, φ x ∈ e'.source →
      ∃ g : G, ∀ᶠ y in 𝓝 x, e' (φ y) = g • e y

theorem isIso_refl (A : SingularChartStructure G X M) :
    A.IsIso A (OpenPartialHomeomorph.refl M) :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ e he hxe e' he' hxe' =>
    eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hxe hxe'⟩

/-- The regular part `M ∖ 𝓛`, an open set. -/
def regOpens (A : SingularChartStructure G X M) : TopologicalSpace.Opens M :=
  ⟨A.singᶜ, A.isOpen_compl_sing⟩

theorem exists_chart (A : SingularChartStructure G X M) {x : M} (hx : x ∉ A.sing) :
    ∃ e ∈ A.atlas, x ∈ e.source :=
  mem_support.1 (by rw [A.support_eq]; exact hx)

/-- A chart of `A` at a regular point (a choice). -/
def chartFor (A : SingularChartStructure G X M) (x : A.regOpens) : OpenPartialHomeomorph M X :=
  (A.exists_chart x.2).choose

theorem chartFor_mem (A : SingularChartStructure G X M) (x : A.regOpens) :
    A.chartFor x ∈ A.atlas :=
  (A.exists_chart x.2).choose_spec.1

theorem mem_chartFor_source (A : SingularChartStructure G X M) (x : A.regOpens) :
    (x : M) ∈ (A.chartFor x).source :=
  (A.exists_chart x.2).choose_spec.2

/-- The charted space structure of `M ∖ 𝓛` over `X`: the charts of `A`, restricted. -/
@[reducible] def regChartedSpace (A : SingularChartStructure G X M) :
    ChartedSpace X A.regOpens where
  atlas := {f | ∃ e ∈ A.atlas, ∃ h : Nonempty A.regOpens, f = e.subtypeRestr h}
  chartAt x := (A.chartFor x).subtypeRestr ⟨x⟩
  mem_chart_source x := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact A.mem_chartFor_source x
  chart_mem_atlas x := ⟨A.chartFor x, A.chartFor_mem x, ⟨x⟩, rfl⟩

/-- **`M ∖ 𝓛` is a `(G, X)`-manifold.** -/
theorem hasGroupoid_reg (A : SingularChartStructure G X M) :
    letI := A.regChartedSpace
    HasGroupoid A.regOpens (gxGroupoid G X) := by
  letI := A.regChartedSpace
  refine ⟨fun {f f'} hf hf' => ?_⟩
  obtain ⟨e, he, h, rfl⟩ := hf
  obtain ⟨e', he', h', rfl⟩ := hf'
  refine symm_trans_mem_gxGroupoid fun x hx => ?_
  have hx1 : (x : M) ∈ e.source := by
    have := hx.1
    rwa [OpenPartialHomeomorph.subtypeRestr_source] at this
  have hx2 : (x : M) ∈ e'.source := by
    have := hx.2
    rwa [OpenPartialHomeomorph.subtypeRestr_source] at this
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hx1 hx2
  exact ⟨g, continuous_subtype_val.continuousAt.eventually hg⟩

end SingularChartStructure

end ChartStructure

/-! ## 2. Topological manifolds of dimension `n` -/

section Manifold

/-- **A topological `n`-manifold** (the reading of « a 3-manifold », l.957, as DEC-216 reads
« surface »): a Hausdorff space locally homeomorphic to `ℝⁿ`; no countability, no connectedness. -/
structure IsTopologicalManifold (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop where
  t2Space : T2Space M
  exists_chart : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- In dimension `2` it is `GX.IsTopologicalSurface` (DEC-216). -/
theorem isTopologicalManifold_two_iff :
    IsTopologicalManifold 2 M ↔ IsTopologicalSurface M :=
  ⟨fun h => ⟨h.t2Space, h.exists_chart⟩, fun h => ⟨h.t2Space, h.exists_chart⟩⟩

/-- A space homeomorphic to `ℝⁿ` is a topological `n`-manifold. -/
theorem isTopologicalManifold_of_homeomorph {n : ℕ} (f : M ≃ₜ EuclideanSpace ℝ (Fin n)) :
    IsTopologicalManifold n M :=
  ⟨f.symm.t2Space, fun _ => ⟨f.toOpenPartialHomeomorph, by
    rw [Homeomorph.toOpenPartialHomeomorph_source]; trivial⟩⟩

end Manifold

/-! ## 3. Lifted HS-charts: the radial trivialisation of `e(Σ)` -/

section Lifted

/-- **A lifted HS-chart** of `Σ`: a chart `χ : Σ ⇀ HS²` together with a continuous vector lift
`V : Σ → ℝ^{1,2} ∖ 0`, `V σ = ‖V σ‖ · χ(σ)`. The lift is the radial trivialisation (NOTES-3+1 N6)
of the cone over the chart: `[σ, r] ↦ r V(σ)`. -/
structure LiftedChart (S : Type*) [TopologicalSpace S] where
  /-- the HS-chart -/
  chart : OpenPartialHomeomorph S (HS 2)
  /-- the vector lift -/
  lift : S → 𝕄
  continuousOn_lift : ContinuousOn lift chart.source
  lift_ne : ∀ σ ∈ chart.source, lift σ ≠ 0
  lift_eq : ∀ σ ∈ chart.source, lift σ = ‖lift σ‖ • ((chart σ : HS 2) : 𝕄)

namespace LiftedChart

variable {S : Type*} [TopologicalSpace S]

theorem chart_eq_rayNormalize (a : LiftedChart S) {σ : S} (hσ : σ ∈ a.chart.source)
    (σ₀ : HS 2) : a.chart σ = rayNormalize σ₀ (a.lift σ) := by
  refine Subtype.ext ?_
  rw [coe_rayNormalize σ₀ (a.lift_ne σ hσ)]
  rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.2 (a.lift_ne σ hσ))]
  exact (a.lift_eq σ hσ).symm

end LiftedChart

/-- **A lifted singular HS-structure** on `Σ`: a set `𝒮` and an atlas of lifted HS-charts of
`Σ ∖ 𝒮` whose lifts are related, near every common point, by an element of `SO₀(1,2)`. -/
structure LiftedSingularHSStructure (S : Type*) [TopologicalSpace S] where
  /-- the singular set `𝒮` -/
  sing : Set S
  /-- the lifted charts of `Σ ∖ 𝒮` -/
  atlas : Set (LiftedChart S)
  /-- the lifts change by elements of `SO₀(1,2)` -/
  compatible : ∀ a ∈ atlas, ∀ b ∈ atlas, ∀ x ∈ a.chart.source ∩ b.chart.source,
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 x, b.lift y = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y)
  /-- the charts cover exactly `Σ ∖ 𝒮` -/
  support_eq : support (LiftedChart.chart '' atlas) = singᶜ

namespace LiftedSingularHSStructure

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- The lifts determine the charts: lift-compatible charts are HS-compatible. -/
theorem eventually_chart_eq_smul (B : LiftedSingularHSStructure S) {a b : LiftedChart S}
    (ha : a ∈ B.atlas) (hb : b ∈ B.atlas) {x : S} (hx : x ∈ a.chart.source ∩ b.chart.source) :
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 x, b.chart y = g • a.chart y := by
  obtain ⟨g, hg⟩ := B.compatible a ha b hb x hx
  refine ⟨g, ?_⟩
  filter_upwards [hg, a.chart.open_source.mem_nhds hx.1, b.chart.open_source.mem_nhds hx.2]
    with y hy hya hyb
  rw [a.chart_eq_rayNormalize hya (HS.pole 2), b.chart_eq_rayNormalize hyb (HS.pole 2), hy,
    lorentz_smul_rayNormalize g (a.lift_ne y hya)]

/-- **The underlying singular HS-structure** (the lifts forgotten). -/
def toSingular (B : LiftedSingularHSStructure S) : SingularHSStructure S where
  sing := B.sing
  atlas := LiftedChart.chart '' B.atlas
  compatible := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact symm_trans_mem_gxGroupoid fun x hx => B.eventually_chart_eq_smul ha hb hx
  support_eq := B.support_eq

/-- **A lifted HS-isomorphism**: a homeomorphism of open sets matching the singular sets which
reads, near every regular point and in any lifted charts, as an element of `SO₀(1,2)` on the
lifts. -/
def IsLiftedIso (B : LiftedSingularHSStructure S) (B' : LiftedSingularHSStructure S')
    (φ : OpenPartialHomeomorph S S') : Prop :=
  (∀ x ∈ φ.source, φ x ∈ B'.sing ↔ x ∈ B.sing) ∧
    ∀ x ∈ φ.source, x ∉ B.sing → ∀ a ∈ B.atlas, x ∈ a.chart.source → ∀ b ∈ B'.atlas,
      φ x ∈ b.chart.source →
      ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 x, b.lift (φ y) = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y)

theorem isLiftedIso_refl (B : LiftedSingularHSStructure S) :
    B.IsLiftedIso B (OpenPartialHomeomorph.refl S) :=
  ⟨fun _ _ => Iff.rfl, fun x _ _ a ha hxa b hb hxb => B.compatible a ha b hb x ⟨hxa, hxb⟩⟩

/-- **A lifted HS-isomorphism is an HS-isomorphism.** -/
theorem IsLiftedIso.isIso {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'}
    {φ : OpenPartialHomeomorph S S'} (h : B.IsLiftedIso B' φ) :
    B.toSingular.IsIso B'.toSingular φ := by
  refine ⟨h.1, ?_⟩
  rintro x hx hxs _ ⟨a, ha, rfl⟩ hxa _ ⟨b, hb, rfl⟩ hxb
  obtain ⟨g, hg⟩ := h.2 x hx hxs a ha hxa b hb hxb
  refine ⟨g, ?_⟩
  have hφ : ∀ᶠ y in 𝓝 x, φ y ∈ b.chart.source :=
    (φ.continuousAt hx).preimage_mem_nhds (b.chart.open_source.mem_nhds hxb)
  filter_upwards [hg, a.chart.open_source.mem_nhds hxa, hφ] with y hy hya hyb
  rw [a.chart_eq_rayNormalize hya (HS.pole 2), b.chart_eq_rayNormalize hyb (HS.pole 2), hy,
    lorentz_smul_rayNormalize g (a.lift_ne y hya)]

end LiftedSingularHSStructure

end Lifted

/-! ## 4. `𝔢(L)` with the lifts of its developing data -/

section LiftedSusp

variable {p : HS 2} {L : Type*} [TopologicalSpace L]

variable (p) in
/-- **The vector of the cone chart** `[σ, t] ↦ cos t · p + sin t · W(σ)`, constant on the ends
(`p` at `t = 0`, `−p` at `t = π`): the lift of `GX.suspMap`. -/
def suspVec (W : L → 𝕄) : BiSusp L → 𝕄 :=
  BiSusp.lift (fun σ t => arcVec p (W σ) t) (fun _ _ => by simp [arcVec])
    (fun _ _ => by simp [arcVec])

omit [TopologicalSpace L] in
theorem suspVec_mk (W : L → 𝕄) (σ : L) (t : Icc (0 : ℝ) Real.pi) :
    suspVec p W (BiSusp.mk σ t) = arcVec p (W σ) t := rfl

omit [TopologicalSpace L] in
theorem suspVec_mk' (W : L → 𝕄) (q : L × Icc (0 : ℝ) Real.pi) :
    suspVec p W (BiSusp.mk' q) = arcVec p (W q.1) q.2 := rfl

/-- **The lifted cone chart** over a chart `c` of `L` with lift `W`. -/
def liftedConeChart (c : OpenPartialHomeomorph L (Link p)) (W : L → 𝕄) (hW : IsConeLift c W) :
    LiftedChart (BiSusp L) where
  chart := suspChart c W hW
  lift := suspVec p W
  continuousOn_lift := by
    rintro _ ⟨q, hq, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hqr : q ∈ BiSusp.regSet (univ : Set L) := ⟨trivial, hq.2⟩
    unfold ContinuousAt
    rw [BiSusp.nhds_mk hqr, tendsto_map'_iff]
    have hW' : ContinuousAt W q.1 := hW.continuousOn.continuousAt (c.open_source.mem_nhds hq.1)
    have hf : ContinuousAt (fun q' : L × Icc (0 : ℝ) Real.pi => arcVec p (W q'.1) q'.2) q := by
      unfold arcVec
      have ht : Continuous fun q' : L × Icc (0 : ℝ) Real.pi => (q'.2 : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      exact ((Real.continuous_cos.comp ht).continuousAt.smul continuousAt_const).add
        ((Real.continuous_sin.comp ht).continuousAt.smul (hW'.comp continuous_fst.continuousAt))
    exact hf
  lift_ne := by
    rintro _ ⟨q, hq, rfl⟩
    exact arcVec_ne_zero p (hW.tpMk_ne _ hq.1) _
  lift_eq := by
    rintro _ ⟨q, hq, rfl⟩
    have hv := arcVec_ne_zero p (hW.tpMk_ne _ hq.1) q.2
    show arcVec p (W q.1) q.2 = ‖arcVec p (W q.1) q.2‖ • ((arcPt p (W q.1) q.2 : HS 2) : 𝕄)
    rw [arcPt, coe_rayNormalize _ hv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv),
      one_smul]

namespace GammaLinkCircle.DevData

variable {C : GammaLinkCircle L} (Δ : C.DevData)

/-- **The lifted cone charts of `𝔢(L)`**: the cone charts of `GX.GammaLinkCircle.DevData.suspAtlas`
with the lifts `cos t · p + sin t · W(σ)`. -/
def liftedAtlas : Set (LiftedChart (BiSusp L)) :=
  {a | ∃ (c : OpenPartialHomeomorph L (Link C.pt)) (W : L → 𝕄) (hW : IsConeLift c W),
    Δ.IsLiftOf c W ∧ a = liftedConeChart c W hW}

theorem chart_image_liftedAtlas : LiftedChart.chart '' Δ.liftedAtlas = Δ.suspAtlas := by
  ext χ
  constructor
  · rintro ⟨a, ⟨c, W, hW, hl, rfl⟩, rfl⟩
    exact ⟨c, W, hW, hl, rfl⟩
  · rintro ⟨c, W, hW, hl, rfl⟩
    exact ⟨_, ⟨c, W, hW, hl, rfl⟩, rfl⟩

/-- **The lifts of `𝔢(L)` change by elements of `Γ_p`**, near every common point. -/
theorem liftedAtlas_compatible {a b : LiftedChart (BiSusp L)} (ha : a ∈ Δ.liftedAtlas)
    (hb : b ∈ Δ.liftedAtlas) {x : BiSusp L} (hx : x ∈ a.chart.source ∩ b.chart.source) :
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 x, b.lift y = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y) := by
  obtain ⟨c, W, hW, hl, rfl⟩ := ha
  obtain ⟨c', W', hW', hl', rfl⟩ := hb
  obtain ⟨⟨q, hq, rfl⟩, ⟨q', hq', hqq'⟩⟩ := hx
  have hqe : q' = q := BiSusp.mk'_injOn_regSet ⟨trivial, hq'.2⟩ ⟨trivial, hq.2⟩ hqq'
  rw [hqe] at hq'
  obtain ⟨s, hs, A, hA⟩ := hl q.1 hq.1
  obtain ⟨s', hs', A', hA'⟩ := hl' q.1 hq'.1
  obtain ⟨n, hn⟩ := Δ.periodic.fiber s s' (hs.trans hs'.symm)
  set g : GammaP C.pt := A' * Δ.hol ^ n * A⁻¹ with hg
  have hev : ∀ᶠ s'' in 𝓝 s, W' (Δ.E s'') =
      ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (W (Δ.E s'')) := by
    have hA'' : ∀ᶠ s'' in 𝓝 s, W' (Δ.E (s'' + n)) =
        ((A' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift (s'' + n)) := by
      have ht : Tendsto (fun s'' => s'' + (n : ℝ)) (𝓝 s) (𝓝 s') := by
        rw [hn]
        exact (continuous_add_const _).tendsto s
      exact ht.eventually hA'
    filter_upwards [hA, hA''] with s'' h1 h2
    rw [show W' (Δ.E s'') = W' (Δ.E (s'' + n)) by rw [Δ.periodic.add_int], h2,
      Δ.vlift_add_int n s'', h1, hg, gammaP_coe_mul_apply, gammaP_coe_mul_apply,
      gammaP_coe_inv_apply]
  have hevσ : ∀ᶠ σ'' in 𝓝 q.1, W' σ'' = ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (W σ'') := by
    rw [← hs]
    exact Δ.eventually_of_eventually_E hev
  refine ⟨g, ?_⟩
  rw [BiSusp.nhds_mk ⟨trivial, hq.2⟩, eventually_map]
  have hσ' : ∀ᶠ q'' in 𝓝 q, W' q''.1 = ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (W q''.1) :=
    continuous_fst.continuousAt.eventually hevσ
  filter_upwards [hσ'] with q'' h2
  have hBp : ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (C.pt : 𝕄) = C.pt := g.2
  show arcVec C.pt (W' q''.1) q''.2 =
    ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (arcVec C.pt (W q''.1) q''.2)
  rw [h2]
  simp only [arcVec, map_add, map_smul, hBp]

/-- **`𝔢(L)` as a lifted singular HS-structure**: singular set the apices `p̄, −p̄`, lifted cone
charts `liftedAtlas`. -/
def liftedSusp : LiftedSingularHSStructure (BiSusp L) where
  sing := BiSusp.poles L
  atlas := Δ.liftedAtlas
  compatible _ ha _ hb _ hx := Δ.liftedAtlas_compatible ha hb hx
  support_eq := by rw [Δ.chart_image_liftedAtlas, Δ.support_suspAtlas]

/-- Forgetting the lifts gives `𝔢(L)`'s singular HS-structure `GX.GammaLinkCircle.DevData.suspStructure`. -/
theorem toSingular_liftedSusp : Δ.liftedSusp.toSingular = Δ.suspStructure := by
  show SingularHSStructure.mk _ _ _ _ = SingularHSStructure.mk _ _ _ _
  congr 1
  exact Δ.chart_image_liftedAtlas

end GammaLinkCircle.DevData

end LiftedSusp

/-! ## 5. Lifted singular HS-surfaces -/

section LiftedSurface

/-- **A lifted singular HS-surface**: `bbsdef:singular_hs_surface_oriented_surface`
(`GX.IsSingularHSSurface`) with the radial trivialisation of the suspension: a topological
surface `Σ`, a discrete singular set `𝒮`, a lifted HS-atlas of `Σ ∖ 𝒮`, and near every point of
`𝒮` a lifted HS-isomorphism onto an open subset of `𝔢(L)` with the lifts of developing data
`Δ` of a `(Γ_p, ℓ(p))`-circle `L`. -/
def IsLiftedSingularHSSurface (S : Type*) [TopologicalSpace S] (B : LiftedSingularHSStructure S) :
    Prop :=
  IsTopologicalSurface S ∧ DiscreteTopology B.sing ∧
    ∀ x ∈ B.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (φ : OpenPartialHomeomorph S (BiSusp L)), x ∈ φ.source ∧ B.IsLiftedIso Δ.liftedSusp φ

/-- **A lifted singular HS-surface is a singular HS-surface** (`GX.IsSingularHSSurface`). -/
theorem IsLiftedSingularHSSurface.isSingularHSSurface {S : Type*} [TopologicalSpace S]
    {B : LiftedSingularHSStructure S} (h : IsLiftedSingularHSSurface S B) :
    IsSingularHSSurface S B.toSingular := by
  refine ⟨h.1, h.2.1, fun x hx => ?_⟩
  obtain ⟨L, _, C, Δ, φ, hxφ, hφ⟩ := h.2.2 x hx
  refine ⟨L, inferInstance, C, Δ, φ, hxφ, ?_⟩
  rw [← Δ.toSingular_liftedSusp]
  exact hφ.isIso

/-- **`𝔢(L)`, with the lifts of developing data, is a lifted singular HS-surface** (its own local
model). -/
theorem GammaLinkCircle.DevData.isLiftedSingularHSSurface {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (Δ : C.DevData) :
    IsLiftedSingularHSSurface (BiSusp L) Δ.liftedSusp := by
  haveI : Nonempty L := C.nonempty
  haveI := C.t2Space_susp
  refine ⟨C.isTopologicalSurface_susp, ?_, fun x _ => ⟨L, inferInstance, C, Δ,
    OpenPartialHomeomorph.refl _, trivial, Δ.liftedSusp.isLiftedIso_refl⟩⟩
  have hfin : (BiSusp.poles L).Finite := by
    rw [BiSusp.poles_eq]
    exact Set.toFinite _
  haveI := hfin.to_subtype
  show DiscreteTopology (BiSusp.poles L)
  infer_instance

end LiftedSurface

/-! ## 6. The cone charts and `e(Σ)` -/

section Cone

/-- **The straightening as a chart of `X_κ`**: `Ξ_κ : ℝ^{1,2} ≃ₜ E_κ(p₀)` (`GX.kStraightHomeo`)
followed by the inclusion of the open set `E_κ(p₀) = {x₀ > −1}` into `X_κ`. -/
def kStraightChart (κ : ℝ) : OpenPartialHomeomorph 𝕄 (kModel κ 2) where
  toFun u := ⟨kStraight κ u, kE_subset κ (kStraight_mem_kE κ u)⟩
  invFun q := kStraightInv (q : KAmb 2)
  source := univ
  target := {q | -1 < (q : KAmb 2).1}
  map_source' u _ := (kStraight_mem_kE κ u).2
  map_target' _ _ := trivial
  left_inv' u _ := kStraightInv_kStraight κ u
  right_inv' q hq := Subtype.ext (kStraight_kStraightInv ⟨q.2, hq⟩)
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
  continuousOn_toFun := ((continuous_kStraight κ).subtype_mk _).continuousOn
  continuousOn_invFun := continuousOn_kStraightInv.comp continuous_subtype_val.continuousOn
    fun _ hq => hq

theorem coe_kStraightChart (κ : ℝ) (u : 𝕄) : (kStraightChart κ u : KAmb 2) = kStraight κ u := rfl

namespace LiftedChart

variable {S : Type*} [TopologicalSpace S]

/-- The radial map `[σ, r] ↦ r V(σ)` of a lifted chart, on `susp(Σ)`. -/
def radial (a : LiftedChart S) : Susp S → 𝕄 :=
  Quotient.lift (fun q : S × ℝ≥0 => (q.2 : ℝ) • a.lift q.1) (by
    rintro x y (rfl | ⟨h1, h2⟩)
    · rfl
    · show (x.2 : ℝ) • a.lift x.1 = (y.2 : ℝ) • a.lift y.1
      rw [h1, h2, NNReal.coe_zero, zero_smul, zero_smul])

theorem radial_mk (a : LiftedChart S) (q : S × ℝ≥0) :
    a.radial (Susp.mk q) = (q.2 : ℝ) • a.lift q.1 := rfl

/-- **The lifted cone chart** `susp*(χ) → ℝ^{1,2} ∖ 0`, `[σ, r] ↦ r V(σ)`, a homeomorphism onto
the open cone over `χ.target`. -/
def radialChart (a : LiftedChart S) : OpenPartialHomeomorph (Susp S) 𝕄 where
  toFun := a.radial
  invFun u := Susp.mk (a.chart.symm (rayNormalize (HS.pole 2) u),
    Real.toNNReal (‖u‖ / ‖a.lift (a.chart.symm (rayNormalize (HS.pole 2) u))‖))
  source := Susp.mk '' (a.chart.source ×ˢ Ioi 0)
  target := {u | u ≠ 0 ∧ rayNormalize (HS.pole 2) u ∈ a.chart.target}
  map_source' := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have hr : (0 : ℝ) < q.2 := NNReal.coe_pos.2 hq2
    refine ⟨smul_ne_zero hr.ne' (a.lift_ne _ hq1), ?_⟩
    show rayNormalize (HS.pole 2) ((q.2 : ℝ) • a.lift q.1) ∈ a.chart.target
    rw [rayNormalize_smul_of_pos _ (a.lift_ne _ hq1) hr, ← a.chart_eq_rayNormalize hq1]
    exact a.chart.map_source hq1
  map_target' := by
    rintro u ⟨hu, hut⟩
    refine ⟨_, ⟨a.chart.map_target hut, ?_⟩, rfl⟩
    exact Real.toNNReal_pos.2 (div_pos (norm_pos_iff.2 hu)
      (norm_pos_iff.2 (a.lift_ne _ (a.chart.map_target hut))))
  left_inv' := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have hr : (0 : ℝ) < q.2 := NNReal.coe_pos.2 hq2
    have h1 : rayNormalize (HS.pole 2) ((q.2 : ℝ) • a.lift q.1) = a.chart q.1 := by
      rw [rayNormalize_smul_of_pos _ (a.lift_ne _ hq1) hr, ← a.chart_eq_rayNormalize hq1]
    show Susp.mk (a.chart.symm (rayNormalize (HS.pole 2) ((q.2 : ℝ) • a.lift q.1)),
      Real.toNNReal (‖(q.2 : ℝ) • a.lift q.1‖ /
        ‖a.lift (a.chart.symm (rayNormalize (HS.pole 2) ((q.2 : ℝ) • a.lift q.1)))‖)) = Susp.mk q
    rw [h1, a.chart.left_inv hq1, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      mul_div_assoc, div_self (norm_ne_zero_iff.2 (a.lift_ne _ hq1)), mul_one, Real.toNNReal_coe]
  right_inv' := by
    rintro u ⟨hu, hut⟩
    set σ := a.chart.symm (rayNormalize (HS.pole 2) u) with hσ
    have hσs : σ ∈ a.chart.source := a.chart.map_target hut
    have hl := a.lift_ne σ hσs
    show (Real.toNNReal (‖u‖ / ‖a.lift σ‖) : ℝ) • a.lift σ = u
    rw [Real.coe_toNNReal _ (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hc : ((a.chart σ : HS 2) : 𝕄) = ‖u‖⁻¹ • u := by
      rw [hσ, a.chart.right_inv hut, coe_rayNormalize _ hu]
    have hV := a.lift_eq σ hσs
    rw [hc] at hV
    have h1 : ‖a.lift σ‖ ≠ 0 := norm_ne_zero_iff.2 hl
    have h2 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    set l := ‖a.lift σ‖ with hl'
    rw [hV, smul_smul, smul_smul]
    convert one_smul ℝ u using 2
    field_simp
  open_source := Susp.isOpen_image_mk (a.chart.open_source.prod isOpen_Ioi) fun _ hq => hq.2
  open_target := by
    have hc : ContinuousOn (rayNormalize (HS.pole 2)) {u : 𝕄 | u ≠ 0} := fun u hu =>
      (continuousAt_rayNormalize _ hu).continuousWithinAt
    exact hc.isOpen_inter_preimage isOpen_ne a.chart.open_target
  continuousOn_toFun := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    unfold ContinuousAt
    rw [Susp.nhds_mk_of_pos hq2, tendsto_map'_iff]
    have hl : ContinuousAt a.lift q.1 :=
      a.continuousOn_lift.continuousAt (a.chart.open_source.mem_nhds hq1)
    exact (NNReal.continuous_coe.comp continuous_snd).continuousAt.smul
      (hl.comp continuous_fst.continuousAt)
  continuousOn_invFun := by
    have hc : ContinuousOn (rayNormalize (HS.pole 2)) {u : 𝕄 | u ≠ 0} := fun u hu =>
      (continuousAt_rayNormalize _ hu).continuousWithinAt
    have h1 : ContinuousOn (fun u => a.chart.symm (rayNormalize (HS.pole 2) u))
        {u : 𝕄 | u ≠ 0 ∧ rayNormalize (HS.pole 2) u ∈ a.chart.target} :=
      a.chart.continuousOn_symm.comp (hc.mono fun _ hu => hu.1) fun _ hu => hu.2
    have h2 : ContinuousOn (fun u => a.lift (a.chart.symm (rayNormalize (HS.pole 2) u)))
        {u : 𝕄 | u ≠ 0 ∧ rayNormalize (HS.pole 2) u ∈ a.chart.target} :=
      a.continuousOn_lift.comp h1 fun _ hu => a.chart.map_target hu.2
    refine Susp.continuous_mk.comp_continuousOn (h1.prodMk ?_)
    exact continuous_real_toNNReal.comp_continuousOn (continuous_norm.continuousOn.div h2.norm
      fun _ hu => norm_ne_zero_iff.2 (a.lift_ne _ (a.chart.map_target hu.2)))

theorem radialChart_source (a : LiftedChart S) :
    a.radialChart.source = Susp.mk '' (a.chart.source ×ˢ Ioi 0) := rfl

/-- **The κ-cone chart** of a lifted chart: `[σ, r] ↦ Ξ_κ(r V(σ)) ∈ X_κ`. -/
def kConeChart (κ : ℝ) (a : LiftedChart S) : OpenPartialHomeomorph (Susp S) (kModel κ 2) :=
  a.radialChart.trans (kStraightChart κ)

theorem kConeChart_source (κ : ℝ) (a : LiftedChart S) :
    (a.kConeChart κ).source = Susp.mk '' (a.chart.source ×ˢ Ioi 0) := by
  rw [kConeChart, OpenPartialHomeomorph.trans_source]
  show a.radialChart.source ∩ a.radialChart ⁻¹' univ = _
  rw [preimage_univ, inter_univ, radialChart_source]

theorem kConeChart_mk (κ : ℝ) (a : LiftedChart S) (q : S × ℝ≥0) :
    (a.kConeChart κ (Susp.mk q) : KAmb 2) = kStraight κ ((q.2 : ℝ) • a.lift q.1) := rfl

/-- **The image of a cone chart is the paper's piece `e(U) ∖ p₀`** (l.633, l.646–651), `U` the
image of the HS-chart. -/
theorem kConeChart_target (κ : ℝ) (a : LiftedChart S) :
    (a.kConeChart κ).target = {q : kModel κ 2 | (q : KAmb 2) ∈ kSusp κ a.chart.target \ {kBase 2}} := by
  ext q
  rw [kConeChart, OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage, mem_setOf_eq,
    mem_kSusp_diff_iff]
  show (-1 < (q : KAmb 2).1 ∧ kStraightInv (q : KAmb 2) ≠ 0 ∧
      rayNormalize (HS.pole 2) (kStraightInv (q : KAmb 2)) ∈ a.chart.target) ↔ _
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hq2 : (q : KAmb 2).2 ≠ 0 := fun h => h2 (by simp [kStraightInv, h])
    refine ⟨q.2, h1, hq2, ?_⟩
    rwa [← rayNormalize_kStraightInv _ ⟨q.2, h1⟩ hq2]
  · rintro ⟨-, h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · exact smul_ne_zero (div_pos two_pos (one_add_min_pos h1)).ne' h2
    · rwa [rayNormalize_kStraightInv _ ⟨q.2, h1⟩ h2]

/-- **Cone charts change by `diag(1, g)`** where the lifts change by `g`. -/
theorem kConeChart_eventually_eq (κ : ℝ) {a b : LiftedChart S} {x : S} {g : Causal.Flat.lorentz 2}
    (hg : ∀ᶠ y in 𝓝 x, b.lift y = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y)) {r : ℝ≥0} (hr : 0 < r) :
    ∀ᶠ z in 𝓝 (Susp.mk (x, r)), b.kConeChart κ z = kLinGroup κ 2 g • a.kConeChart κ z := by
  rw [Susp.nhds_mk_of_pos (p := (x, r)) hr, eventually_map]
  have hg' : ∀ᶠ q in 𝓝 (x, r), b.lift q.1 = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift q.1) :=
    (continuous_fst.tendsto (x, r)).eventually hg
  filter_upwards [hg'] with q hq
  apply Subtype.ext
  show kStraight κ ((q.2 : ℝ) • b.lift q.1) = kLin (g : 𝕄 ≃ₗ[ℝ] 𝕄) (kStraight κ ((q.2 : ℝ) • a.lift q.1))
  rw [hq, ← map_smul, kStraight_lorentz κ g.2]

end LiftedChart

/-- A singular `(G_κ, X_κ)`-structure: a singular κ-spacetime's charts (`κ = −1`: AdS). -/
abbrev SingularKStructure (κ : ℝ) (M : Type*) [TopologicalSpace M] :=
  SingularChartStructure (kGroup κ 2) (kModel κ 2) M

namespace LiftedSingularHSStructure

variable {S : Type*} [TopologicalSpace S]

/-- The singular set of `e(Σ)`: the vertex `p̄` and the rays over `𝒮`. -/
def kSuspSing (B : LiftedSingularHSStructure S) : Set (Susp S) :=
  Susp.O ∪ Susp.mk '' (B.sing ×ˢ univ)

theorem compl_kSuspSing (B : LiftedSingularHSStructure S) :
    B.kSuspSingᶜ = Susp.mk '' (B.singᶜ ×ˢ Ioi 0) := by
  ext z
  obtain ⟨q, rfl⟩ := Susp.mk_surjective z
  simp only [kSuspSing, mem_compl_iff, mem_union, not_or]
  constructor
  · rintro ⟨h0, hs⟩
    have hq2 : 0 < q.2 := pos_iff_ne_zero.2 h0
    exact ⟨q, ⟨fun h => hs ⟨q, ⟨h, trivial⟩, rfl⟩, hq2⟩, rfl⟩
  · rintro ⟨q', ⟨h1, h2⟩, he⟩
    have hqe : q' = q := Susp.eq_of_mk_eq_of_pos he h2
    subst hqe
    refine ⟨fun h => (ne_of_gt h2) (show q'.2 = 0 from h), ?_⟩
    rintro ⟨q'', ⟨h3, -⟩, he'⟩
    rcases Susp.mk_eq_mk.1 he' with h | h
    · exact h1 (h ▸ h3)
    · exact (ne_of_gt h2) h.2

/-- **`e(Σ)`, the κ-suspension of a lifted singular HS-surface** (DEC-214: every `κ`): the cone
`susp(Σ)`, singular along the vertex and the rays over `𝒮`, with the κ-cone charts of the lifted
charts of `Σ ∖ 𝒮` on `e(Σ ∖ 𝒮) ∖ p̄ = susp*(Σ ∖ 𝒮)`. -/
def kSuspStructure (κ : ℝ) (B : LiftedSingularHSStructure S) : SingularKStructure κ (Susp S) where
  sing := B.kSuspSing
  atlas := LiftedChart.kConeChart κ '' B.atlas
  compatible := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine symm_trans_mem_gxGroupoid fun z hz => ?_
    rw [LiftedChart.kConeChart_source, LiftedChart.kConeChart_source] at hz
    obtain ⟨⟨q, hq, rfl⟩, ⟨q', hq', hqq'⟩⟩ := hz
    have hqe : q' = q := Susp.eq_of_mk_eq_of_pos hqq' hq'.2
    rw [hqe] at hq'
    obtain ⟨g, hg⟩ := B.compatible a ha b hb q.1 ⟨hq.1, hq'.1⟩
    exact ⟨kLinGroup κ 2 g, LiftedChart.kConeChart_eventually_eq κ hg hq.2⟩
  support_eq := by
    rw [compl_kSuspSing, ← B.support_eq]
    ext z
    rw [mem_support]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hz⟩
      rw [LiftedChart.kConeChart_source] at hz
      obtain ⟨q, ⟨h1, h2⟩, rfl⟩ := hz
      exact ⟨q, ⟨mem_support.2 ⟨a.chart, ⟨a, ha, rfl⟩, h1⟩, h2⟩, rfl⟩
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      obtain ⟨_, ⟨a, ha, rfl⟩, h1⟩ := mem_support.1 h1
      exact ⟨_, ⟨a, ha, rfl⟩, by rw [LiftedChart.kConeChart_source]; exact ⟨q, ⟨h1, h2⟩, rfl⟩⟩

theorem kSuspStructure_sing (κ : ℝ) (B : LiftedSingularHSStructure S) :
    (B.kSuspStructure κ).sing = Susp.O ∪ Susp.mk '' (B.sing ×ˢ univ) := rfl

end LiftedSingularHSStructure

end Cone

/-! ## 7. `Σ ≅ S²` makes `e(Σ)` a 3-ball (l.963–964, the « if » half) -/

section Ball

/-- The suspension of a homeomorphism. -/
def suspCongr {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] (f : S ≃ₜ T) :
    Susp S ≃ₜ Susp T where
  toFun := Susp.map f
  invFun := Susp.map f.symm
  left_inv x := by
    obtain ⟨q, rfl⟩ := Susp.mk_surjective x
    simp
  right_inv x := by
    obtain ⟨q, rfl⟩ := Susp.mk_surjective x
    simp
  continuous_toFun := Susp.continuous_map f.continuous
  continuous_invFun := Susp.continuous_map f.symm.continuous

/-- `ℝ^{1,2} ≃ₜ ℝ³`. -/
def minkHomeoR3 : 𝕄 ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearEquiv.ofFinrankEq (by
    show Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = _
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Module.finrank_self])).toHomeomorph

/-- **`Σ ≅ S²` ⇒ `e(Σ) = susp(Σ)` is an open 3-ball**, `≃ₜ ℝ³` (l.963–964, the « if » half:
`susp(S²) ≃ₜ ℝ^{1,2}` by `[σ, r] ↦ r σ`, `GX.sphereSusp`). -/
def suspHomeoR3 {S : Type*} [TopologicalSpace S] (f : S ≃ₜ Sph2) :
    Susp S ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  (suspCongr (f.trans hs2HomeomorphSph2.symm)).trans ((sphereSusp (HS.pole 2)).trans minkHomeoR3)

theorem isTopologicalManifold_susp {S : Type*} [TopologicalSpace S] (f : S ≃ₜ Sph2) :
    IsTopologicalManifold 3 (Susp S) :=
  isTopologicalManifold_of_homeomorph (suspHomeoR3 f)

end Ball

/-! ## 8. Singular κ-spacetimes (`bbsdef:singular_ads_spacetime_manifold`) -/

section Spacetime

/-- **`bbsdef:singular_ads_spacetime_manifold`, at every κ** (DEC-214; `κ = −1`:
`GX.IsSingularAdSSpacetime`): `M` is a 3-manifold, its singular set `𝓛 = A.sing` is closed
(`GX.SingularChartStructure.isClosed_sing`), `M ∖ 𝓛` is a regular `(G_κ, X_κ)`-manifold (the atlas
of `A`, `GX.SingularChartStructure.hasGroupoid_reg`), and every `x ∈ 𝓛` has a neighbourhood
isomorphic to an open subset of the suspension `e(Σ)` of a (lifted) singular HS-surface. -/
def IsSingularKSpacetime (κ : ℝ) (M : Type*) [TopologicalSpace M] (A : SingularKStructure κ M) :
    Prop :=
  IsTopologicalManifold 3 M ∧
    ∀ x ∈ A.sing, ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S),
      IsLiftedSingularHSSurface S B ∧ ∃ φ : OpenPartialHomeomorph M (Susp S),
        x ∈ φ.source ∧ A.IsIso (B.kSuspStructure κ) φ

/-- **A singular AdS spacetime** (`bbsdef:singular_ads_spacetime_manifold` as printed, `κ = −1`). -/
abbrev IsSingularAdSSpacetime (M : Type*) [TopologicalSpace M] (A : SingularKStructure (-1) M) :
    Prop :=
  IsSingularKSpacetime (-1) M A

/-- The centred variant: `x` goes to the vertex of `e(Σ)`. -/
def IsSingularKSpacetimeCentred (κ : ℝ) (M : Type*) [TopologicalSpace M]
    (A : SingularKStructure κ M) : Prop :=
  IsTopologicalManifold 3 M ∧
    ∀ x ∈ A.sing, ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S),
      IsLiftedSingularHSSurface S B ∧ ∃ φ : OpenPartialHomeomorph M (Susp S),
        x ∈ φ.source ∧ φ x ∈ (Susp.O : Set (Susp S)) ∧ A.IsIso (B.kSuspStructure κ) φ

/-- The literal variant of l.959–960: a neighbourhood isomorphic to the whole of `e(Σ)`. -/
def IsSingularKSpacetimeLiteral (κ : ℝ) (M : Type*) [TopologicalSpace M]
    (A : SingularKStructure κ M) : Prop :=
  IsTopologicalManifold 3 M ∧
    ∀ x ∈ A.sing, ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S),
      IsLiftedSingularHSSurface S B ∧ ∃ φ : OpenPartialHomeomorph M (Susp S),
        x ∈ φ.source ∧ φ.target = univ ∧ A.IsIso (B.kSuspStructure κ) φ

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}

theorem IsSingularKSpacetimeCentred.isSingularKSpacetime (h : IsSingularKSpacetimeCentred κ M A) :
    IsSingularKSpacetime κ M A := by
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨S, _, B, hB, φ, h1, -, h3⟩ := h.2 x hx
  exact ⟨S, inferInstance, B, hB, φ, h1, h3⟩

theorem IsSingularKSpacetimeLiteral.isSingularKSpacetime (h : IsSingularKSpacetimeLiteral κ M A) :
    IsSingularKSpacetime κ M A := by
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨S, _, B, hB, φ, h1, -, h3⟩ := h.2 x hx
  exact ⟨S, inferInstance, B, hB, φ, h1, h3⟩

/-- The singular set of a singular κ-spacetime is closed. -/
theorem IsSingularKSpacetime.isClosed_sing (_ : IsSingularKSpacetime κ M A) : IsClosed A.sing :=
  A.isClosed_sing

/-- Its regular part is a `(G_κ, X_κ)`-manifold. -/
theorem IsSingularKSpacetime.hasGroupoid_reg (_ : IsSingularKSpacetime κ M A) :
    letI := A.regChartedSpace
    HasGroupoid A.regOpens (gxGroupoid (kGroup κ 2) (kModel κ 2)) :=
  A.hasGroupoid_reg

end Spacetime

/-! ## 9. Instances -/

section Instances

/-- **`e(Σ)` is a singular κ-spacetime** for every lifted singular HS-surface `Σ ≅ S²`, every
`κ`: singular set the vertex and the rays over `𝒮` (`kSuspStructure_sing`), its own local model. -/
theorem LiftedSingularHSStructure.isSingularKSpacetime (κ : ℝ) {S : Type} [TopologicalSpace S]
    {B : LiftedSingularHSStructure S} (hB : IsLiftedSingularHSSurface S B) (f : S ≃ₜ Sph2) :
    IsSingularKSpacetime κ (Susp S) (B.kSuspStructure κ) :=
  ⟨isTopologicalManifold_susp f, fun _ _ => ⟨S, inferInstance, B, hB,
    OpenPartialHomeomorph.refl _, trivial, (B.kSuspStructure κ).isIso_refl⟩⟩

/-- The singular line of `e(𝔢(L))`: `s ↦ [p̄, s]` for `s ≥ 0`, `[−p̄, −s]` for `s ≤ 0`. -/
def singLine (L : Type*) [TopologicalSpace L] [Nonempty L] : ℝ → Susp (BiSusp L) := fun s =>
  if s ≤ 0 then Susp.mk (BiSusp.south L, Real.toNNReal (-s))
  else Susp.mk (BiSusp.north L, Real.toNNReal s)

theorem continuous_singLine (L : Type*) [TopologicalSpace L] [Nonempty L] :
    Continuous (singLine L) := by
  refine continuous_if_le continuous_id continuous_const ?_ ?_ fun s hs => ?_
  · exact (Susp.continuous_mk.comp (continuous_const.prodMk
      (continuous_real_toNNReal.comp continuous_neg))).continuousOn
  · exact (Susp.continuous_mk.comp (continuous_const.prodMk
      continuous_real_toNNReal)).continuousOn
  · rw [show s = 0 from hs, neg_zero, Real.toNNReal_zero]
    exact Susp.mk_zero_eq _ _

theorem singLine_injective (L : Type*) [TopologicalSpace L] [Nonempty L] :
    Function.Injective (singLine L) := by
  intro s s' h
  have hns : BiSusp.north L ≠ BiSusp.south L := BiSusp.north_ne_south
  unfold singLine at h
  split_ifs at h with h1 h2 h2 <;> rcases Susp.mk_eq_mk.1 h with h | h
  · have := congrArg Prod.snd h
    simp only at this
    rw [Real.toNNReal_eq_toNNReal_iff (by linarith) (by linarith)] at this
    linarith
  · simp only [Real.toNNReal_eq_zero] at h
    linarith [h.1, h.2]
  · exact absurd (congrArg Prod.fst h).symm hns
  · simp only [Real.toNNReal_eq_zero] at h
    linarith [h.1, h.2]
  · exact absurd (congrArg Prod.fst h) hns
  · simp only [Real.toNNReal_eq_zero] at h
    linarith [h.1, h.2]
  · have := congrArg Prod.snd h
    simp only at this
    rw [Real.toNNReal_eq_toNNReal_iff (by linarith) (by linarith)] at this
    exact this
  · simp only [Real.toNNReal_eq_zero] at h
    linarith [h.1, h.2]

/-- **The singular set of `e(𝔢(L))` is the line through the vertex over `±p̄`.** -/
theorem GammaLinkCircle.DevData.kSuspStructure_sing_eq {L : Type*} [TopologicalSpace L]
    {C : GammaLinkCircle L} (Δ : C.DevData) (κ : ℝ) :
    haveI : Nonempty L := C.nonempty
    (Δ.liftedSusp.kSuspStructure κ).sing = range (singLine L) := by
  haveI : Nonempty L := C.nonempty
  have hN : BiSusp.north L ∈ BiSusp.poles L := by rw [BiSusp.poles_eq]; exact Or.inl rfl
  have hS : BiSusp.south L ∈ BiSusp.poles L := by rw [BiSusp.poles_eq]; exact Or.inr rfl
  rw [LiftedSingularHSStructure.kSuspStructure_sing]
  ext z
  constructor
  · rintro (hz | ⟨q, ⟨hq, -⟩, rfl⟩)
    · refine ⟨0, ?_⟩
      have h0 : singLine L 0 = Susp.mk (BiSusp.south L, 0) := by
        simp [singLine]
      rw [h0]
      exact Susp.eq_of_mem_O (show Susp.mk (BiSusp.south L, (0 : ℝ≥0)) ∈ Susp.O from rfl) hz
    · change q.1 ∈ BiSusp.poles L at hq
      rw [BiSusp.poles_eq] at hq
      rcases hq with hq | hq
      · rcases eq_zero_or_pos q.2 with h0 | h0
        · refine ⟨0, ?_⟩
          simp only [singLine, le_refl, if_true, neg_zero, Real.toNNReal_zero]
          rw [show q = (q.1, q.2) from rfl, h0]
          exact Susp.mk_zero_eq _ _
        · refine ⟨(q.2 : ℝ), ?_⟩
          have hpos : ¬ ((q.2 : ℝ) ≤ 0) := not_le.2 (NNReal.coe_pos.2 h0)
          simp only [singLine, hpos, if_false, Real.toNNReal_coe]
          rw [← hq]
      · refine ⟨-(q.2 : ℝ), ?_⟩
        have hle : -(q.2 : ℝ) ≤ 0 := neg_nonpos.2 q.2.2
        simp only [singLine, hle, if_true, neg_neg, Real.toNNReal_coe]
        rw [← hq]
  · rintro ⟨s, rfl⟩
    right
    unfold singLine
    split_ifs
    · exact ⟨(BiSusp.south L, _), ⟨hS, trivial⟩, rfl⟩
    · exact ⟨(BiSusp.north L, _), ⟨hN, trivial⟩, rfl⟩

/-- **`e(𝔢(L))` is a singular κ-spacetime** for every `(Γ_p, ℓ(p))`-circle `L`, every developing
datum `Δ` and every `κ`. -/
theorem GammaLinkCircle.DevData.isSingularKSpacetime {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (Δ : C.DevData) (κ : ℝ) :
    IsSingularKSpacetime κ (Susp (BiSusp L)) (Δ.liftedSusp.kSuspStructure κ) :=
  LiftedSingularHSStructure.isSingularKSpacetime κ Δ.isLiftedSingularHSSurface
    (BiSusp.homeomorphSph2 (Classical.choice C.isCircle))

theorem minkQ_pole_neg : Causal.Flat.minkQ ((HS.pole 2 : HS 2) : 𝕄) < 0 := by
  simp [Causal.Flat.minkQ, HS.pole]

/-- **The instance at `κ = −1`**: an elliptic `(Γ_p, ℓ(p))`-circle `L` (`p` time-like) of cone
angle `3π ≠ 2π` (`GX.HSCheminsing.exists_mass_neg`) and developing data `Δ`; `e(𝔢(L))` is a
singular AdS spacetime whose singular set is the line through the vertex over `±p̄`. -/
theorem exists_singularAdS_elliptic :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧ C.coneAngle ≠ 2 * Real.pi ∧
      IsSingularAdSSpacetime (Susp (BiSusp L)) (Δ.liftedSusp.kSuspStructure (-1)) ∧
      ∃ _ : Nonempty L, (Δ.liftedSusp.kSuspStructure (-1)).sing = range (singLine L) := by
  obtain ⟨L, _, C, hp, hθ, -, -, -⟩ := HSCheminsing.exists_mass_neg minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  refine ⟨L, inferInstance, C, Δ, hp ▸ minkQ_pole_neg, ?_, Δ.isSingularKSpacetime (-1),
    C.nonempty, Δ.kSuspStructure_sing_eq (-1)⟩
  rw [hθ]
  nlinarith [Real.pi_pos]

/-- The identity chart of `HS²`, with the tautological lift `σ ↦ σ`. -/
def LiftedChart.hs2 : LiftedChart (HS 2) where
  chart := OpenPartialHomeomorph.refl (HS 2)
  lift σ := (σ : 𝕄)
  continuousOn_lift := continuous_subtype_val.continuousOn
  lift_ne σ _ := raySphere_ne_zero σ
  lift_eq σ _ := by
    show (σ : 𝕄) = ‖(σ : 𝕄)‖ • (σ : 𝕄)
    rw [norm_raySphere, one_smul]

/-- **`HS²` as a lifted singular HS-surface**, `𝒮 = ∅`, one lifted chart. -/
def LiftedSingularHSStructure.hs2 : LiftedSingularHSStructure (HS 2) where
  sing := ∅
  atlas := {LiftedChart.hs2}
  compatible := by
    rintro a rfl b rfl x -
    exact ⟨1, Eventually.of_forall fun _ => rfl⟩
  support_eq := by
    rw [compl_empty, image_singleton]
    exact eq_univ_of_forall fun x => mem_support.2 ⟨_, rfl, trivial⟩

theorem isLiftedSingularHSSurface_hs2 :
    IsLiftedSingularHSSurface (HS 2) LiftedSingularHSStructure.hs2 := by
  refine ⟨isTopologicalSurface_hs2, ?_, fun x hx => absurd hx (notMem_empty x)⟩
  show DiscreteTopology (∅ : Set (HS 2))
  infer_instance

/-- **`e(Σ)` is literally a singular κ-spacetime** (a neighbourhood of every singular point is
the whole of `e(Σ)`), for every lifted singular HS-surface `Σ ≅ S²`. -/
theorem LiftedSingularHSStructure.isSingularKSpacetimeLiteral (κ : ℝ) {S : Type}
    [TopologicalSpace S] {B : LiftedSingularHSStructure S} (hB : IsLiftedSingularHSSurface S B)
    (f : S ≃ₜ Sph2) : IsSingularKSpacetimeLiteral κ (Susp S) (B.kSuspStructure κ) :=
  ⟨isTopologicalManifold_susp f, fun _ _ => ⟨S, inferInstance, B, hB,
    OpenPartialHomeomorph.refl _, trivial, rfl, (B.kSuspStructure κ).isIso_refl⟩⟩

/-- **The cone `e(HS²)` with `𝓛 = {p̄}`** is a centred (and literal) singular κ-spacetime: the
vertex, declared singular, is its own centred local model. -/
theorem isSingularKSpacetimeCentred_hs2 (κ : ℝ) :
    IsSingularKSpacetimeCentred κ (Susp (HS 2)) (LiftedSingularHSStructure.hs2.kSuspStructure κ) ∧
      IsSingularKSpacetimeLiteral κ (Susp (HS 2))
        (LiftedSingularHSStructure.hs2.kSuspStructure κ) ∧
      (LiftedSingularHSStructure.hs2.kSuspStructure κ).sing = Susp.O := by
  have hsing : (LiftedSingularHSStructure.hs2.kSuspStructure κ).sing = Susp.O := by
    rw [LiftedSingularHSStructure.kSuspStructure_sing]
    show Susp.O ∪ Susp.mk '' ((∅ : Set (HS 2)) ×ˢ univ) = Susp.O
    rw [empty_prod, image_empty, union_empty]
  refine ⟨⟨isTopologicalManifold_susp hs2HomeomorphSph2, fun x hx => ⟨HS 2, inferInstance,
    LiftedSingularHSStructure.hs2, isLiftedSingularHSSurface_hs2, OpenPartialHomeomorph.refl _,
    trivial, ?_, (LiftedSingularHSStructure.hs2.kSuspStructure κ).isIso_refl⟩⟩,
    LiftedSingularHSStructure.isSingularKSpacetimeLiteral κ isLiftedSingularHSSurface_hs2
      hs2HomeomorphSph2, hsing⟩
  rw [hsing] at hx
  exact hx

/-- The chart of `e(HSᵈ) = E_κ(p₀)` (`GX.kSuspVHS`), defined on the whole of `e(HS²)`, vertex
included. -/
def kSuspVHSChart (κ : ℝ) : OpenPartialHomeomorph (KSuspV κ (KAtlas.single 2)) (kModel κ 2) :=
  ((kSuspVHS κ).trans (kStraightHomeo 2 κ).symm).toOpenPartialHomeomorph.trans (kStraightChart κ)

theorem kSuspVHSChart_source (κ : ℝ) : (kSuspVHSChart κ).source = univ := by
  rw [kSuspVHSChart, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source]
  exact univ_inter _

/-- **`e(HS²)` with `𝓛 = ∅`**: the regular `(G_κ, X_κ)`-structure of `E_κ(p₀)` on `e(HS²)`. -/
def kSuspVHSStructure (κ : ℝ) : SingularKStructure κ (KSuspV κ (KAtlas.single 2)) where
  sing := ∅
  atlas := {kSuspVHSChart κ}
  compatible := by
    rintro e rfl e' rfl
    exact symm_trans_mem_gxGroupoid fun _ _ =>
      ⟨1, Eventually.of_forall fun _ => (one_smul _ _).symm⟩
  support_eq := by
    rw [compl_empty]
    exact eq_univ_of_forall fun x => mem_support.2 ⟨_, rfl, by rw [kSuspVHSChart_source]; trivial⟩

/-- **`e(HS²)` is a singular κ-spacetime with `𝓛 = ∅`** (a regular one), every `κ`. -/
theorem isSingularKSpacetime_kSuspVHS (κ : ℝ) :
    IsSingularKSpacetime κ (KSuspV κ (KAtlas.single 2)) (kSuspVHSStructure κ) ∧
      (kSuspVHSStructure κ).sing = ∅ :=
  ⟨⟨isTopologicalManifold_of_homeomorph ((kSuspVHSMink κ).trans minkHomeoR3),
    fun _ hx => absurd hx (notMem_empty _)⟩, rfl⟩

end Instances


/-! ## 10. The regular part of `e(Σ)` is gx's gluing `e*(Σ ∖ 𝒮)` -/

section RegPart

namespace LiftedSingularHSStructure

variable {S : Type} [TopologicalSpace S] (B : LiftedSingularHSStructure S)

/-- The singular HS-structure of `B` as a singular `(SO₀(1,2), HS²)`-chart structure. -/
def toChart : SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) S where
  sing := B.sing
  atlas := LiftedChart.chart '' B.atlas
  compatible := B.toSingular.compatible
  support_eq := B.support_eq

/-- **`Σ ∖ 𝒮`**, an HS-surface (a type synonym carrying the charts of `B`). -/
def RegSurf : Type := B.toChart.regOpens

instance : TopologicalSpace B.RegSurf := inferInstanceAs (TopologicalSpace B.toChart.regOpens)

instance : ChartedSpace (HS 2) B.RegSurf := B.toChart.regChartedSpace

instance : HasGroupoid B.RegSurf (gxGroupoid (Causal.Flat.lorentz 2) (HS 2)) :=
  B.toChart.hasGroupoid_reg

/-- The point of `Σ` under a point of `Σ ∖ 𝒮`. -/
def RegSurf.val {B : LiftedSingularHSStructure S} (x : B.RegSurf) : S := Subtype.val x

theorem RegSurf.val_notMem {B : LiftedSingularHSStructure S} (x : B.RegSurf) : x.val ∉ B.sing :=
  Subtype.prop x

/-- A lifted chart, restricted to `Σ ∖ 𝒮`. -/
def rchart (a : LiftedChart S) (x : B.RegSurf) : OpenPartialHomeomorph B.RegSurf (HS 2) :=
  a.chart.subtypeRestr (s := B.toChart.regOpens) ⟨x⟩

theorem rchart_mem {a : LiftedChart S} (ha : a ∈ B.atlas) (x : B.RegSurf) :
    B.rchart a x ∈ (gxGroupoid (Causal.Flat.lorentz 2) (HS 2)).maximalAtlas B.RegSurf :=
  StructureGroupoid.subset_maximalAtlas _ ⟨a.chart, ⟨a, ha, rfl⟩, ⟨x⟩, rfl⟩

theorem mem_rchart_source {a : LiftedChart S} {x y : B.RegSurf} :
    y ∈ (B.rchart a x).source ↔ y.val ∈ a.chart.source := by
  unfold rchart
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  rfl

theorem rchart_apply (a : LiftedChart S) (x y : B.RegSurf) : B.rchart a x y = a.chart y.val := rfl

theorem RegSurf.continuous_val : Continuous (RegSurf.val : B.RegSurf → S) :=
  continuous_subtype_val

theorem exists_atlas {σ : S} (hσ : σ ∉ B.sing) : ∃ a ∈ B.atlas, σ ∈ a.chart.source := by
  have h : σ ∈ support (LiftedChart.chart '' B.atlas) := by rw [B.support_eq]; exact hσ
  obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := mem_support.1 h
  exact ⟨a, ha, h⟩

omit B in
/-- The chart changes of lifted charts are those of their lifts. -/
theorem chart_eventually_of_lift {a b : LiftedChart S} {x : S} {g : Causal.Flat.lorentz 2}
    (hx : x ∈ a.chart.source ∩ b.chart.source)
    (hg : ∀ᶠ y in 𝓝 x, b.lift y = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y)) :
    ∀ᶠ y in 𝓝 x, b.chart y = g • a.chart y := by
  filter_upwards [hg, a.chart.open_source.mem_nhds hx.1, b.chart.open_source.mem_nhds hx.2]
    with y hy hya hyb
  rw [a.chart_eq_rayNormalize hya (HS.pole 2), b.chart_eq_rayNormalize hyb (HS.pole 2), hy,
    lorentz_smul_rayNormalize g (a.lift_ne y hya)]

variable (κ : ℝ)

theorem smul_ne_zero_lift {a : LiftedChart S} {σ : S} (hσ : σ ∈ a.chart.source) {r : ℝ≥0}
    (hr : 0 < r) : (r : ℝ) • a.lift σ ≠ 0 :=
  smul_ne_zero (NNReal.coe_pos.2 hr).ne' (a.lift_ne σ hσ)

theorem kProj_kStraightPunct_lift {a : LiftedChart S} {σ : S} (hσ : σ ∈ a.chart.source) {r : ℝ≥0}
    (hr : 0 < r) : kProj κ 2 (kStraightPunct κ (smul_ne_zero_lift hσ hr)) = a.chart σ := by
  rw [kProj_kStraightPunct, rayNormalize_smul_of_pos _ (a.lift_ne σ hσ) (NNReal.coe_pos.2 hr),
    ← a.chart_eq_rayNormalize hσ]

/-- The point `[σ, r]` of `susp*(Σ ∖ 𝒮)`, read in gx's gluing through the lifted chart `a`:
`[a|, σ, Ξ_κ(r V(σ))]`. -/
def glueAt {a : LiftedChart S} (ha : a ∈ B.atlas) (x : B.RegSurf) (hx : x.val ∈ a.chart.source)
    {r : ℝ≥0} (hr : 0 < r) : KSuspReg κ 2 B.RegSurf :=
  GXGlue.mk (π := kProj κ 2) (B.rchart a x) (B.rchart_mem ha x) x
    (kStraightPunct κ (smul_ne_zero_lift hx hr)) ((B.mem_rchart_source).2 hx)
    (kProj_kStraightPunct_lift κ hx hr)

/-- **`glueAt` does not depend on the lifted chart.** -/
theorem glueAt_congr {a a' : LiftedChart S} (ha : a ∈ B.atlas) (ha' : a' ∈ B.atlas)
    (x : B.RegSurf) (hx : x.val ∈ a.chart.source) (hx' : x.val ∈ a'.chart.source) {r : ℝ≥0}
    (hr : 0 < r) : B.glueAt κ ha x hx hr = B.glueAt κ ha' x hx' hr := by
  obtain ⟨g, hg⟩ := B.compatible a ha a' ha' x.val ⟨hx, hx'⟩
  refine GXGlue.mk_eq_mk_iff.2 ⟨rfl, g, ?_, ?_⟩
  · have h := chart_eventually_of_lift ⟨hx, hx'⟩ hg
    exact (RegSurf.continuous_val B).continuousAt.eventually h
  · apply Subtype.ext
    apply Subtype.ext
    show kStraight κ ((r : ℝ) • a'.lift x.val) =
      kLin (g : 𝕄 ≃ₗ[ℝ] 𝕄) (kStraight κ ((r : ℝ) • a.lift x.val))
    rw [hg.self_of_nhds, ← map_smul, kStraight_lorentz κ g.2]

theorem mem_kReg_iff {z : Susp S} :
    z ∈ (B.kSuspStructure κ).regOpens ↔ ∃ q : S × ℝ≥0, q.1 ∉ B.sing ∧ 0 < q.2 ∧ Susp.mk q = z := by
  show z ∈ B.kSuspSingᶜ ↔ _
  rw [compl_kSuspSing]
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    exact ⟨q, h1, h2, rfl⟩
  · rintro ⟨q, h1, h2, rfl⟩
    exact ⟨q, ⟨h1, h2⟩, rfl⟩

/-- `[σ, r]` in gx's gluing, through a chosen lifted chart. -/
def glueOf (q : S × ℝ≥0) (h1 : q.1 ∉ B.sing) (h2 : 0 < q.2) : KSuspReg κ 2 B.RegSurf :=
  B.glueAt κ (B.exists_atlas h1).choose_spec.1 ⟨q.1, h1⟩ (B.exists_atlas h1).choose_spec.2 h2

theorem glueOf_eq {q : S × ℝ≥0} (h1 : q.1 ∉ B.sing) (h2 : 0 < q.2) {a : LiftedChart S}
    (ha : a ∈ B.atlas) (hσ : q.1 ∈ a.chart.source) :
    B.glueOf κ q h1 h2 = B.glueAt κ ha ⟨q.1, h1⟩ hσ h2 :=
  B.glueAt_congr κ _ ha ⟨q.1, h1⟩ _ hσ h2

theorem glueOf_congr {q q' : S × ℝ≥0} (e : q = q') (h1 : q.1 ∉ B.sing) (h2 : 0 < q.2)
    (h1' : q'.1 ∉ B.sing) (h2' : 0 < q'.2) : B.glueOf κ q h1 h2 = B.glueOf κ q' h1' h2' := by
  subst e; rfl

/-- **The map `susp*(Σ ∖ 𝒮) → e*(Σ ∖ 𝒮)`**, `[σ, r] ↦ [a|, σ, Ξ_κ(r V_a(σ))]` for any lifted chart
`a` at `σ`. -/
def toGlue (z : (B.kSuspStructure κ).regOpens) : KSuspReg κ 2 B.RegSurf :=
  B.glueOf κ ((B.mem_kReg_iff κ).1 z.2).choose ((B.mem_kReg_iff κ).1 z.2).choose_spec.1
    ((B.mem_kReg_iff κ).1 z.2).choose_spec.2.1

theorem toGlue_eq (z : (B.kSuspStructure κ).regOpens) {q : S × ℝ≥0} (h1 : q.1 ∉ B.sing)
    (h2 : 0 < q.2) (hz : Susp.mk q = z) : B.toGlue κ z = B.glueOf κ q h1 h2 := by
  have h := ((B.mem_kReg_iff κ).1 z.2).choose_spec
  have e : ((B.mem_kReg_iff κ).1 z.2).choose = q :=
    Susp.eq_of_mk_eq_of_pos (h.2.2.trans hz.symm) h.2.1
  exact B.glueOf_congr κ e _ _ _ _

/-- The radius of a point of gx's gluing, read in a lifted chart `a`. -/
def radAt {a : LiftedChart S} (ha : a ∈ B.atlas) (w : KSuspReg κ 2 B.RegSurf) : ℝ :=
  ‖kStraightInv (kVal (GXGlue.chartFun (B.rchart a (GXGlue.proj w)) (B.rchart_mem ha _) w))‖ /
    ‖a.lift (GXGlue.proj w).val‖

theorem kStraightInv_chartFun {a : LiftedChart S} (ha : a ∈ B.atlas) (w : KSuspReg κ 2 B.RegSurf)
    (hw : (GXGlue.proj w).val ∈ a.chart.source) :
    kStraightInv (kVal (GXGlue.chartFun (B.rchart a (GXGlue.proj w)) (B.rchart_mem ha _) w)) =
      B.radAt κ ha w • a.lift (GXGlue.proj w).val := by
  set y := GXGlue.chartFun (B.rchart a (GXGlue.proj w)) (B.rchart_mem ha _) w
  have hw' : GXGlue.proj w ∈ (B.rchart a (GXGlue.proj w)).source := (B.mem_rchart_source).2 hw
  have hp : kProj κ 2 y = a.chart (GXGlue.proj w).val := GXGlue.proj_chartFun hw'
  have hV := a.lift_eq _ hw
  have hl : ‖a.lift (GXGlue.proj w).val‖ ≠ 0 := norm_ne_zero_iff.2 (a.lift_ne _ hw)
  rw [kStraightInv_kVal_eq y, hp]
  have h : B.radAt κ ha w * ‖a.lift (GXGlue.proj w).val‖ = ‖kStraightInv (kVal y)‖ := by
    show ‖kStraightInv (kVal y)‖ / ‖a.lift (GXGlue.proj w).val‖ * ‖a.lift (GXGlue.proj w).val‖ = _
    exact div_mul_cancel₀ _ hl
  calc ‖kStraightInv (kVal y)‖ • ((a.chart (GXGlue.proj w).val : HS 2) : 𝕄)
      = (B.radAt κ ha w * ‖a.lift (GXGlue.proj w).val‖) •
          ((a.chart (GXGlue.proj w).val : HS 2) : 𝕄) := by rw [h]
    _ = B.radAt κ ha w • (‖a.lift (GXGlue.proj w).val‖ •
          ((a.chart (GXGlue.proj w).val : HS 2) : 𝕄)) := by rw [smul_smul]
    _ = B.radAt κ ha w • a.lift (GXGlue.proj w).val := by rw [← hV]

theorem radAt_pos {a : LiftedChart S} (ha : a ∈ B.atlas) (w : KSuspReg κ 2 B.RegSurf)
    (hw : (GXGlue.proj w).val ∈ a.chart.source) : 0 < B.radAt κ ha w :=
  div_pos (norm_pos_iff.2 (kStraightInv_kVal_ne_zero _)) (norm_pos_iff.2 (a.lift_ne _ hw))

/-- **The radius does not depend on the lifted chart.** -/
theorem radAt_congr {a a' : LiftedChart S} (ha : a ∈ B.atlas) (ha' : a' ∈ B.atlas)
    (w : KSuspReg κ 2 B.RegSurf) (hw : (GXGlue.proj w).val ∈ a.chart.source)
    (hw' : (GXGlue.proj w).val ∈ a'.chart.source) : B.radAt κ ha w = B.radAt κ ha' w := by
  set x := GXGlue.proj w
  obtain ⟨g, hg⟩ := B.compatible a ha a' ha' x.val ⟨hw, hw'⟩
  have hc : ∀ᶠ y in 𝓝 x, B.rchart a' x y = g • B.rchart a x y :=
    (RegSurf.continuous_val B).continuousAt.eventually (chart_eventually_of_lift ⟨hw, hw'⟩ hg)
  have hx : x ∈ (B.rchart a x).source := (B.mem_rchart_source).2 hw
  have hx' : x ∈ (B.rchart a' x).source := (B.mem_rchart_source).2 hw'
  have hy' : GXGlue.chartFun (B.rchart a' x) (B.rchart_mem ha' x) w =
      g • GXGlue.chartFun (B.rchart a x) (B.rchart_mem ha x) w := by
    conv_lhs => rw [← GXGlue.mk_chartFun (hc := B.rchart_mem ha x) hx]
    exact GXGlue.chartFun_mk_of_eventually (hx := hx') hc
  have h1 := B.kStraightInv_chartFun κ ha w hw
  have h2 := B.kStraightInv_chartFun κ ha' w hw'
  rw [hy', kVal_smul, kStraightInv_kLin, h1, map_smul, ← hg.self_of_nhds] at h2
  have hl : ‖a'.lift x.val‖ ≠ 0 := norm_ne_zero_iff.2 (a'.lift_ne _ hw')
  have := congrArg norm h2
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (B.radAt_pos κ ha w hw), abs_of_pos (B.radAt_pos κ ha' w hw')] at this
  exact mul_right_cancel₀ hl this

/-- **The map `e*(Σ ∖ 𝒮) → susp*(Σ ∖ 𝒮)`**, `w ↦ [proj w, radius]`. -/
def ofGlue (w : KSuspReg κ 2 B.RegSurf) : (B.kSuspStructure κ).regOpens :=
  ⟨Susp.mk ((GXGlue.proj w).val, Real.toNNReal (B.radAt κ
      (B.exists_atlas (GXGlue.proj w).val_notMem).choose_spec.1 w)),
    (B.mem_kReg_iff κ).2 ⟨_, (GXGlue.proj w).val_notMem, Real.toNNReal_pos.2 (B.radAt_pos κ _ w
      (B.exists_atlas (GXGlue.proj w).val_notMem).choose_spec.2), rfl⟩⟩

theorem ofGlue_eq (w : KSuspReg κ 2 B.RegSurf) {a : LiftedChart S} (ha : a ∈ B.atlas)
    (hw : (GXGlue.proj w).val ∈ a.chart.source) :
    (B.ofGlue κ w : Susp S) =
      Susp.mk ((GXGlue.proj w).val, Real.toNNReal (B.radAt κ ha w)) := by
  show Susp.mk _ = _
  rw [B.radAt_congr κ _ ha w (B.exists_atlas (GXGlue.proj w).val_notMem).choose_spec.2 hw]

theorem proj_glueAt {a : LiftedChart S} (ha : a ∈ B.atlas) (x : B.RegSurf)
    (hx : x.val ∈ a.chart.source) {r : ℝ≥0} (hr : 0 < r) :
    GXGlue.proj (B.glueAt κ ha x hx hr) = x := rfl

theorem chartFun_glueAt {a : LiftedChart S} (ha : a ∈ B.atlas) (x : B.RegSurf)
    (hx : x.val ∈ a.chart.source) {r : ℝ≥0} (hr : 0 < r) :
    GXGlue.chartFun (B.rchart a x) (B.rchart_mem ha x) (B.glueAt κ ha x hx hr) =
      kStraightPunct κ (smul_ne_zero_lift hx hr) :=
  GXGlue.chartFun_mk

theorem chartFun_glueAt' {a : LiftedChart S} (ha : a ∈ B.atlas) (x : B.RegSurf)
    (hx : x.val ∈ a.chart.source) {r : ℝ≥0} (hr : 0 < r) :
    GXGlue.chartFun (B.rchart a (GXGlue.proj (B.glueAt κ ha x hx hr))) (B.rchart_mem ha _)
      (B.glueAt κ ha x hx hr) = kStraightPunct κ (smul_ne_zero_lift hx hr) :=
  GXGlue.chartFun_mk

theorem ofGlue_toGlue (z : (B.kSuspStructure κ).regOpens) : B.ofGlue κ (B.toGlue κ z) = z := by
  obtain ⟨q, h1, h2, hz⟩ := (B.mem_kReg_iff κ).1 z.2
  obtain ⟨a, ha, hσ⟩ := B.exists_atlas h1
  apply Subtype.ext
  rw [B.toGlue_eq κ z h1 h2 hz, B.glueOf_eq κ h1 h2 ha hσ,
    B.ofGlue_eq κ (B.glueAt κ ha ⟨q.1, h1⟩ hσ h2) ha hσ, ← hz]
  have hr := B.kStraightInv_chartFun κ ha (B.glueAt κ ha ⟨q.1, h1⟩ hσ h2) hσ
  rw [chartFun_glueAt', kVal_kStraightPunct, kStraightInv_kStraight] at hr
  have hl : a.lift q.1 ≠ 0 := a.lift_ne _ hσ
  have hrad : B.radAt κ ha (B.glueAt κ ha ⟨q.1, h1⟩ hσ h2) = q.2 := by
    have := congrArg norm hr
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (NNReal.coe_pos.2 h2),
      abs_of_pos (B.radAt_pos κ ha (B.glueAt κ ha ⟨q.1, h1⟩ hσ h2) hσ)] at this
    exact (mul_right_cancel₀ (norm_ne_zero_iff.2 hl) this).symm
  show Susp.mk (q.1, Real.toNNReal (B.radAt κ ha (B.glueAt κ ha ⟨q.1, h1⟩ hσ h2))) = Susp.mk q
  rw [hrad, Real.toNNReal_coe]

theorem toGlue_ofGlue (w : KSuspReg κ 2 B.RegSurf) : B.toGlue κ (B.ofGlue κ w) = w := by
  set x := GXGlue.proj w
  obtain ⟨a, ha, hσ⟩ := B.exists_atlas x.val_notMem
  have hpos := B.radAt_pos κ ha w hσ
  have hr : 0 < Real.toNNReal (B.radAt κ ha w) := Real.toNNReal_pos.2 hpos
  rw [B.toGlue_eq κ _ (q := (x.val, Real.toNNReal (B.radAt κ ha w))) x.val_notMem hr
    (B.ofGlue_eq κ w ha hσ).symm, B.glueOf_eq κ x.val_notMem hr ha hσ]
  have hx : x ∈ (B.rchart a x).source := (B.mem_rchart_source).2 hσ
  conv_rhs => rw [← GXGlue.mk_chartFun (hc := B.rchart_mem ha x) hx]
  unfold glueAt
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  show kStraight κ ((Real.toNNReal (B.radAt κ ha w) : ℝ) • a.lift x.val) =
    kVal (GXGlue.chartFun (B.rchart a x) (B.rchart_mem ha x) w)
  rw [Real.coe_toNNReal _ hpos.le, ← B.kStraightInv_chartFun κ ha w hσ,
    kStraight_kStraightInv (kVal_mem_kE _)]

theorem source_subset {a : LiftedChart S} (ha : a ∈ B.atlas) : a.chart.source ⊆ B.singᶜ := by
  intro σ hσ
  rw [← B.support_eq]
  exact mem_support.2 ⟨a.chart, ⟨a, ha, rfl⟩, hσ⟩

/-- On the cone over a lifted chart, `toGlue` is `[σ, r] ↦ [a|, σ, Ξ_κ(r V(σ))]`. -/
theorem toGlue_mk {a : LiftedChart S} (ha : a ∈ B.atlas) (z : (B.kSuspStructure κ).regOpens)
    {q : S × ℝ≥0} (hσ : q.1 ∈ a.chart.source) (h2 : 0 < q.2) (hz : Susp.mk q = z) :
    B.toGlue κ z = B.glueAt κ ha ⟨q.1, B.source_subset ha hσ⟩ hσ h2 := by
  rw [B.toGlue_eq κ z (B.source_subset ha hσ) h2 hz, B.glueOf_eq κ _ h2 ha hσ]

open Classical in
/-- `v ↦ v` from `X_κ` to `E_κ(p₀) ∖ p₀`, with a junk value `y₀` off it. -/
def toPunct (y₀ : kPunct κ 2) (v : kModel κ 2) : kPunct κ 2 :=
  if h : v ∈ kPunct κ 2 then ⟨v, h⟩ else y₀

omit B in
theorem continuousOn_toPunct (y₀ : kPunct κ 2) :
    ContinuousOn (toPunct κ y₀) (kPunct κ 2 : Set (kModel κ 2)) := by
  rw [continuousOn_iff_continuous_restrict]
  refine continuous_induced_rng.2 ?_
  refine continuous_subtype_val.congr fun v => ?_
  simp [toPunct]

omit B in
theorem toPunct_of_mem (y₀ : kPunct κ 2) {v : kModel κ 2} (h : v ∈ kPunct κ 2) :
    toPunct κ y₀ v = ⟨v, h⟩ := by
  simp [toPunct, h]

/-- **`toGlue` is continuous.** -/
theorem continuous_toGlue : Continuous (B.toGlue κ) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨q, h1, h2, hz⟩ := (B.mem_kReg_iff κ).1 z.2
  obtain ⟨a, ha, hσ⟩ := B.exists_atlas h1
  set x : B.RegSurf := ⟨q.1, h1⟩
  set c := B.rchart a x
  have hc := B.rchart_mem ha x
  set y₀ : kPunct κ 2 := kStraightPunct κ (smul_ne_zero_lift hσ h2)
  set w₀ := B.toGlue κ z
  set Φ : (B.kSuspStructure κ).regOpens → KSuspReg κ 2 B.RegSurf := fun z' =>
    GXGlue.chartInv c hc w₀ (toPunct κ y₀ (a.kConeChart κ z'))
  have hV : IsOpen (Subtype.val ⁻¹' (a.kConeChart κ).source :
      Set (B.kSuspStructure κ).regOpens) :=
    (a.kConeChart κ).open_source.preimage continuous_subtype_val
  have hzV : (z : Susp S) ∈ (a.kConeChart κ).source := by
    rw [LiftedChart.kConeChart_source, ← hz]; exact ⟨q, ⟨hσ, h2⟩, rfl⟩
  have hmemP : ∀ {q' : S × ℝ≥0} (hq1 : q'.1 ∈ a.chart.source) (hq2 : 0 < q'.2),
      toPunct κ y₀ (a.kConeChart κ (Susp.mk q')) = kStraightPunct κ (smul_ne_zero_lift hq1 hq2) :=
    fun hq1 hq2 => by
      have hm : a.kConeChart κ (Susp.mk _) ∈ kPunct κ 2 :=
        (kStraightPunct κ (smul_ne_zero_lift hq1 hq2)).2
      rw [toPunct_of_mem κ y₀ hm]
      rfl
  have heq : ∀ᶠ z' in 𝓝 z, B.toGlue κ z' = Φ z' := by
    filter_upwards [hV.mem_nhds hzV] with z' hz'
    obtain ⟨q', ⟨hq1, hq2⟩, hq'⟩ := (show (z' : Susp S) ∈ (a.kConeChart κ).source from hz') |>.out
      |> fun h => by rw [LiftedChart.kConeChart_source] at h; exact h
    rw [B.toGlue_mk κ ha z' hq1 hq2 hq']
    show _ = GXGlue.chartInv c hc w₀ (toPunct κ y₀ (a.kConeChart κ (z' : Susp S)))
    rw [← hq', hmemP hq1 hq2]
    have hk : kProj κ 2 (kStraightPunct κ (smul_ne_zero_lift hq1 hq2)) ∈ c.target := by
      rw [kProj_kStraightPunct_lift κ hq1 hq2]
      exact (B.rchart a x).map_source (x := ⟨q'.1, B.source_subset ha hq1⟩)
        ((B.mem_rchart_source (y := ⟨q'.1, B.source_subset ha hq1⟩)).2 hq1)
    rw [GXGlue.chartInv_of_mem hk]
    refine GXGlue.mk_congr_point ?_
    have : kProj κ 2 (kStraightPunct κ (smul_ne_zero_lift hq1 hq2)) =
        c ⟨q'.1, B.source_subset ha hq1⟩ := kProj_kStraightPunct_lift κ hq1 hq2
    rw [this, c.left_inv ((B.mem_rchart_source (y := ⟨q'.1, B.source_subset ha hq1⟩)).2 hq1)]
  refine ContinuousAt.congr ?_ (heq.mono fun _ h => h.symm)
  have hzz : a.kConeChart κ (z : Susp S) = (y₀ : kModel κ 2) := by
    rw [← hz]; rfl
  have hP : ContinuousAt (fun z' : (B.kSuspStructure κ).regOpens =>
      toPunct κ y₀ (a.kConeChart κ z')) z := by
    have h1' : ContinuousAt (fun z' : (B.kSuspStructure κ).regOpens => a.kConeChart κ z') z :=
      ((a.kConeChart κ).continuousAt hzV).comp continuous_subtype_val.continuousAt
    have h2' : ContinuousAt (toPunct κ y₀) (a.kConeChart κ (z : Susp S)) := by
      rw [hzz]
      exact (continuousOn_toPunct κ y₀).continuousAt ((kPunct κ 2).isOpen.mem_nhds y₀.2)
    exact ContinuousAt.comp (g := toPunct κ y₀)
      (f := fun z' : (B.kSuspStructure κ).regOpens => a.kConeChart κ z') h2' h1'
  have hval : toPunct κ y₀ (a.kConeChart κ (z : Susp S)) = y₀ := by
    rw [hzz, toPunct_of_mem κ y₀ y₀.2]
  have hy₀ : kProj κ 2 y₀ ∈ c.target := by
    rw [kProj_kStraightPunct_lift κ hσ h2]
    exact (B.rchart a x).map_source (x := x) ((B.mem_rchart_source).2 hσ)
  have hI : ContinuousAt (GXGlue.chartInv c hc w₀) y₀ :=
    (GXGlue.chart c hc w₀).continuousAt_symm (x := y₀) hy₀
  show ContinuousAt (fun z' : (B.kSuspStructure κ).regOpens =>
    GXGlue.chartInv c hc w₀ (toPunct κ y₀ (a.kConeChart κ (z' : Susp S)))) z
  refine ContinuousAt.comp (g := GXGlue.chartInv c hc w₀) ?_ hP
  rw [hval]
  exact hI

/-- **`ofGlue` is continuous.** -/
theorem continuous_ofGlue : Continuous (B.ofGlue κ) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  set x := GXGlue.proj w
  obtain ⟨a, ha, hσ⟩ := B.exists_atlas x.val_notMem
  set c := B.rchart a x
  have hc := B.rchart_mem ha x
  have hU : IsOpen (GXGlue.proj ⁻¹' c.source : Set (KSuspReg κ 2 B.RegSurf)) :=
    c.open_source.preimage GXGlue.continuous_proj
  have hwU : w ∈ (GXGlue.proj ⁻¹' c.source : Set (KSuspReg κ 2 B.RegSurf)) :=
    (B.mem_rchart_source (x := x)).2 hσ
  set R : KSuspReg κ 2 B.RegSurf → ℝ := fun w' =>
    ‖kStraightInv (kVal (GXGlue.chartFun c hc w'))‖ / ‖a.lift (GXGlue.proj w').val‖
  have heq : ∀ᶠ w' in 𝓝 w, (B.ofGlue κ w' : Susp S) =
      Susp.mk ((GXGlue.proj w').val, Real.toNNReal (R w')) := by
    filter_upwards [hU.mem_nhds hwU] with w' hw'
    exact B.ofGlue_eq κ w' ha ((B.mem_rchart_source (x := x)).1 hw')
  rw [IsInducing.subtypeVal.continuousAt_iff]
  refine ContinuousAt.congr ?_ (heq.mono fun _ h => h.symm)
  have hp : Continuous fun w' : KSuspReg κ 2 B.RegSurf => (GXGlue.proj w').val :=
    (RegSurf.continuous_val B).comp GXGlue.continuous_proj
  have hcf : ContinuousAt (GXGlue.chartFun c hc) w :=
    (GXGlue.continuousOn_chartFun c hc).continuousAt (hU.mem_nhds hwU)
  have hks : Continuous fun y : kPunct κ 2 => kStraightInv (kVal y) :=
    continuousOn_kStraightInv.comp_continuous (continuous_kVal κ) fun y => (kVal_mem_kE y).2
  have hl : ContinuousAt (fun w' : KSuspReg κ 2 B.RegSurf => a.lift (GXGlue.proj w').val) w :=
    ContinuousAt.comp (g := a.lift)
      (f := fun w' : KSuspReg κ 2 B.RegSurf => (GXGlue.proj w').val)
      (a.continuousOn_lift.continuousAt (a.chart.open_source.mem_nhds hσ)) hp.continuousAt
  have hR : ContinuousAt R w :=
    ((hks.continuousAt.comp hcf).norm).div hl.norm (norm_ne_zero_iff.2 (a.lift_ne _ hσ))
  exact Susp.continuous_mk.continuousAt.comp
    (hp.continuousAt.prodMk (continuous_real_toNNReal.continuousAt.comp hR))

/-- **The regular part of `e(Σ)` is gx's gluing `e*(Σ ∖ 𝒮) = GX.KSuspReg κ 2 (Σ ∖ 𝒮)`**
(l.646–651 off the vertex, over the maximal atlas, `GX.BBS.KappaSuspension`): a homeomorphism
`susp*(Σ ∖ 𝒮) ≃ₜ e*(Σ ∖ 𝒮)` over `Σ ∖ 𝒮` (`proj_regHomeoGlue`), reading as the identity in the
corresponding charts (`chartFun_regHomeoGlue`): a `(G_κ, X_κ)`-isomorphism. -/
def regHomeoGlue : (B.kSuspStructure κ).regOpens ≃ₜ KSuspReg κ 2 B.RegSurf where
  toFun := B.toGlue κ
  invFun := B.ofGlue κ
  left_inv := B.ofGlue_toGlue κ
  right_inv := B.toGlue_ofGlue κ
  continuous_toFun := B.continuous_toGlue κ
  continuous_invFun := B.continuous_ofGlue κ

theorem proj_regHomeoGlue (z : (B.kSuspStructure κ).regOpens) {q : S × ℝ≥0}
    (h1 : q.1 ∉ B.sing) (h2 : 0 < q.2) (hz : Susp.mk q = z) :
    GXGlue.proj (B.regHomeoGlue κ z) = ⟨q.1, h1⟩ := by
  show GXGlue.proj (B.toGlue κ z) = _
  rw [B.toGlue_eq κ z h1 h2 hz]
  rfl

/-- **In the charts, the identification is the identity**: the chart of `e*(Σ ∖ 𝒮)` over the
restriction of a lifted chart `a` reads `regHomeoGlue z` as the κ-cone chart of `a` at `z`. -/
theorem chartFun_regHomeoGlue {a : LiftedChart S} (ha : a ∈ B.atlas) (x : B.RegSurf)
    (z : (B.kSuspStructure κ).regOpens) (hz : (z : Susp S) ∈ (a.kConeChart κ).source) :
    kVal (GXGlue.chartFun (π := kProj κ 2) (B.rchart a x) (B.rchart_mem ha x)
      (B.regHomeoGlue κ z)) = a.kConeChart κ z := by
  rw [LiftedChart.kConeChart_source] at hz
  obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := hz
  show kVal (GXGlue.chartFun (π := kProj κ 2) (B.rchart a x) (B.rchart_mem ha x)
    (B.toGlue κ z)) = _
  rw [B.toGlue_mk κ ha z hq1 hq2 hq, ← hq]
  have := B.chartFun_glueAt κ ha ⟨q.1, B.source_subset ha hq1⟩ hq1 hq2
  exact congrArg kVal this

end LiftedSingularHSStructure

end RegPart

end GX
