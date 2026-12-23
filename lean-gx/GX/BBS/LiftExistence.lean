import GX.BBS.SingularAdS
import Mathlib.Topology.PartitionOfUnity

/-!
# Lift existence: every paracompact singular HS-surface carries a radial trivialisation agreeing with its local models, so `e(Σ)` exists for it

Target `T-bbs-lift-existence` (`roadmap/roadmap.toml`; DEC-252 (b), DEC-216, DEC-251, DEC-250 (c),
DEC-213 widened). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.948–964. Imports the strict
`GX.BBS.SingularAdS` and mathlib's partitions of unity. Marked, in the reading of DEC-253 (a) (the
local models over paracompact `Σ`, SCOPE (a)):

* **`bbsdef:singular_ads_spacetime_manifold`** (marked under DEC-252 and DEC-253 (a)) — `colI_v1.tex:957` — its local models `e(Σ)` are
  defined (`GX.LiftedSingularHSStructure.kSuspStructure`) on *lifted* singular HS-surfaces
  (`GX.IsLiftedSingularHSSurface`); here every singular HS-surface `Σ` (`GX.IsSingularHSSurface`)
  with `Σ` paracompact is shown to be one, with the same HS-structure:
  `GX.IsSingularHSSurface.exists_lifted`.

> The construction of AdS-manifolds $e(\Sigma)$ extends to singular HS-surfaces: (l.955)
>
> A singular AdS spacetime is a 3-manifold $M$ containing a closed subset $\cL$ (the singular
> set) such that $M \setminus \cL$ is a regular AdS-spacetime, and such that every $x$ in $\cL$
> admits a neighborhood AdS-isomorphic to the suspension $e(\Sigma)$ of a singular HS-surface.
> (l.957–960)

## Main declarations

* **`GX.IsSingularHSSurface.exists_lifted`**: `Σ` paracompact, `A` a singular HS-structure with
  `IsSingularHSSurface Σ A` ⇒ there is a lifted singular HS-structure `B` with
  `B.toSingular = A` (same `𝒮`, same charts) and `IsLiftedSingularHSSurface Σ B`.
  The dispatch's form: `GX.IsSingularHSSurface.exists_lifted_isIso` (`B.sing = A.sing`, the
  identity an HS-isomorphism `A ≅ B.toSingular`).
* **The construction** (`GX.LiftCover.lifted`): over a cover `O i` of `Σ` carrying reference lifts
  `R i` (lift-compatible, HS-compatible with `A`: `GX.LiftCover`) and a subordinate partition of
  unity `ρ`, the lift of a chart `χ` of `A` is `V = exp(∑ᵢ ρᵢ log λᵢ) · χ`, `λᵢ` the norm of the
  reference lift of `i` read in `χ` (`GX.refFactor`, well defined by rigidity:
  `GX.IsRefPair.apply_eq`). The cocycle `λᵢ^{χ'} = λᵢ^{χ} ‖g χ‖` (`GX.liftExponent_eq_add`) makes
  the lifts change by `g` (`compatible`); where `ρ` is concentrated on one `i` the lift is
  `i`'s reference (`GX.LiftCover.liftOf_eventually_eq`). Near `s ∈ 𝒮` the reference is the
  pull-back of `𝔢(L)`'s lifts `Δ.liftedSusp` (`GX.LiftedChart.pullback`), and `ρ ≡ 1` there
  (`GX.PartitionOfUnity.eventually_eq_zero_of_forall_mem`): the lifted isomorphism to `𝔢(L)`.
  Every singular HS-surface has a lift cover (`GX.IsSingularHSSurface.exists_liftCover`; on
  `𝔢(L)`: `GX.GammaLinkCircle.DevData.exists_liftCover`); instances of the auxiliary predicates:
  `GX.isLiftCompatible_singleton`, `GX.isRefPair_unit`.
* **Instances.** (1) every compact singular HS-surface (`GX.IsSingularHSSurface.exists_lifted_of_compact`);
  (2) `𝔢(L)` with the unlifted `Δ.suspStructure` (`GX.GammaLinkCircle.DevData.exists_lifted_suspStructure`);
  (3) for every singular HS-surface `Σ ≃ₜ S²` and every `κ`, `e(Σ)` (for some lifts) is a
  singular κ-spacetime with the HS-structure of `Σ` (`GX.IsSingularHSSurface.exists_isSingularKSpacetime`;
  `κ = −1`: `…exists_isSingularAdSSpacetime`), literally (`…exists_isSingularKSpacetimeLiteral`).

## Hypothesis checklist

| BBS / target | here |
|---|---|
| « a singular HS-surface » (l.948–953, l.960) | ✓ `GX.IsSingularHSSurface Σ A`, any `A` |
| (target title) « `Σ ∖ 𝒮` paracompact » | ⚠ strengthened: `Σ` paracompact (`ParacompactSpace Σ`) is assumed, SCOPE (a) |
| « `e(Σ)` exists » (l.955) | ✓ lifts `B` with `B.toSingular = A`: `e(Σ) = B.kSuspStructure κ` |
| « each `Σ` … the 2-sphere » (l.963–964) | ⚠ partial: for `Σ ≃ₜ S²`, `e(Σ)` exists (compact, hence paracompact: instance (3)); the « must be `S²` » half is not formalized |

## SCOPE (disclosed)

* **(a) Paracompactness.** The hypothesis is `ParacompactSpace Σ`, not the target title's
  « `Σ ∖ 𝒮` paracompact ». The proof needs a partition of unity on `Σ` itself, so that near
  each `s ∈ 𝒮` only `s`'s own piece is seen; on `Σ ∖ 𝒮` alone this needs a discrete family of
  neighbourhoods of `𝒮`. That « `Σ ∖ 𝒮` paracompact ⇒ `Σ` paracompact » holds for surfaces
  (the points of `𝒮` are isolated ends of the components of `Σ ∖ 𝒮`, hence countably many per
  component) is [r], not formalized. Both hold for compact `Σ`, the case l.963–964 makes the
  relevant one. The non-paracompact case of DEC-216 is neither proved nor refuted.
* **(b)** The lifts are not unique, and independence of `e(Σ)` from them is not claimed (the
  quantifier of `bbsdef:singular_ads_spacetime_manifold` is existential).
* **(c)** The mark of `bbsdef:singular_ads_spacetime_manifold` rests on DEC-253 (a): its local
  models are read as paracompact singular HS-surfaces, which every one admits lifts over
  (`exists_lifted`); lift existence for non-paracompact `Σ` stays open, outside the label's span.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Two lifted charts: the unit lift and the pull-back -/

section Charts

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

namespace LiftedChart

/-- **The unit lift** of an HS-chart: `V σ = χ(σ)`, a point of `HS²` read as a vector of `𝕄`. -/
def unit (e : OpenPartialHomeomorph S (HS 2)) : LiftedChart S where
  chart := e
  lift y := (e y : 𝕄)
  continuousOn_lift := continuous_subtype_val.comp_continuousOn e.continuousOn
  lift_ne _ _ := raySphere_ne_zero _
  lift_eq y _ := by rw [norm_raySphere, one_smul]

/-- **The pull-back of a lifted chart** along an open partial homeomorphism `φ : S ⇀ T`. -/
def pullback (b : LiftedChart T) (φ : OpenPartialHomeomorph S T) : LiftedChart S where
  chart := φ.trans b.chart
  lift y := b.lift (φ y)
  continuousOn_lift :=
    b.continuousOn_lift.comp (φ.continuousOn.mono inter_subset_left) fun _ hy => hy.2
  lift_ne _ hy := b.lift_ne _ hy.2
  lift_eq _ hy := b.lift_eq _ hy.2

/-- `g V(σ) = ‖g V(σ)‖ · (g · χ(σ))`. -/
theorem lorentz_lift_eq (r : LiftedChart S) {y : S} (hy : y ∈ r.chart.source)
    (g : Causal.Flat.lorentz 2) :
    (g : 𝕄 ≃ₗ[ℝ] 𝕄) (r.lift y) = ‖(g : 𝕄 ≃ₗ[ℝ] 𝕄) (r.lift y)‖ • ((g • r.chart y : HS 2) : 𝕄) := by
  have hv : (g : 𝕄 ≃ₗ[ℝ] 𝕄) (r.lift y) ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 (r.lift_ne y hy)
  rw [r.chart_eq_rayNormalize hy (HS.pole 2), lorentz_smul_rayNormalize g (r.lift_ne y hy),
    coe_rayNormalize _ hv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]

end LiftedChart

/-- The chart changes of lifted charts are those of their lifts (any universe). -/
theorem LiftedChart.chart_eventually_of_lift {a b : LiftedChart S} {x : S}
    {g : Causal.Flat.lorentz 2} (hx : x ∈ a.chart.source ∩ b.chart.source)
    (hg : ∀ᶠ y in 𝓝 x, b.lift y = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y)) :
    ∀ᶠ y in 𝓝 x, b.chart y = g • a.chart y := by
  filter_upwards [hg, a.chart.open_source.mem_nhds hx.1, b.chart.open_source.mem_nhds hx.2]
    with y hy hya hyb
  rw [a.chart_eq_rayNormalize hya (HS.pole 2), b.chart_eq_rayNormalize hyb (HS.pole 2), hy,
    lorentz_smul_rayNormalize g (a.lift_ne y hya)]

/-- `g p = ‖g p‖ · (g · p)` for `p ∈ HS²`. -/
theorem lorentz_apply_hs_eq (g : Causal.Flat.lorentz 2) (p : HS 2) :
    (g : 𝕄 ≃ₗ[ℝ] 𝕄) (p : 𝕄) = ‖(g : 𝕄 ≃ₗ[ℝ] 𝕄) (p : 𝕄)‖ • ((g • p : HS 2) : 𝕄) :=
  (LiftedChart.unit (OpenPartialHomeomorph.refl (HS 2))).lorentz_lift_eq (y := p) trivial g

end Charts

/-! ## 2. Reference lifts and the factor `λ` -/

section Factor

variable {S : Type*} [TopologicalSpace S]

/-- `(r, g)` is a **reference pair** of the chart `e` at `y` from the set `R` of lifted charts:
`r ∈ R`, `y ∈ r.chart.source`, and `e = g · r.chart` near `y`. -/
def IsRefPair (R : Set (LiftedChart S)) (e : OpenPartialHomeomorph S (HS 2)) (y : S)
    (r : LiftedChart S) (g : Causal.Flat.lorentz 2) : Prop :=
  r ∈ R ∧ y ∈ r.chart.source ∧ ∀ᶠ z in 𝓝 y, e z = g • r.chart z

/-- A set of lifted charts whose lifts change by elements of `SO₀(1,2)`. -/
def IsLiftCompatible (R : Set (LiftedChart S)) : Prop :=
  ∀ r ∈ R, ∀ r' ∈ R, ∀ y ∈ r.chart.source ∩ r'.chart.source,
    ∃ k : Causal.Flat.lorentz 2, ∀ᶠ z in 𝓝 y, r'.lift z = (k : 𝕄 ≃ₗ[ℝ] 𝕄) (r.lift z)

open Classical in
/-- **The factor `λ`**: the norm of the reference lift of `R` read in the chart `e` at `y`,
`‖g V_r(y)‖` for a reference pair `(r, g)` (independent of the pair: `IsRefPair.apply_eq`);
`1` if there is none. -/
def refFactor (R : Set (LiftedChart S)) (e : OpenPartialHomeomorph S (HS 2)) (y : S) : ℝ :=
  if h : ∃ q : LiftedChart S × Causal.Flat.lorentz 2, IsRefPair R e y q.1 q.2 then
    ‖(h.choose.2 : 𝕄 ≃ₗ[ℝ] 𝕄) (h.choose.1.lift y)‖
  else 1

variable {R : Set (LiftedChart S)} {e e' : OpenPartialHomeomorph S (HS 2)} {y : S}
  {r r' : LiftedChart S} {g g' : Causal.Flat.lorentz 2}

/-- **Rigidity**: two reference pairs of `e` at `y` carry the same vector. -/
theorem IsRefPair.apply_eq (hR : IsLiftCompatible R) (h : IsRefPair R e y r g)
    (h' : IsRefPair R e y r' g') :
    (g : 𝕄 ≃ₗ[ℝ] 𝕄) (r.lift y) = (g' : 𝕄 ≃ₗ[ℝ] 𝕄) (r'.lift y) := by
  obtain ⟨k, hk⟩ := hR r h.1 r' h'.1 y ⟨h.2.1, h'.2.1⟩
  have hc := LiftedChart.chart_eventually_of_lift ⟨h.2.1, h'.2.1⟩ hk
  have h2 : ∀ᶠ z in 𝓝 y, e z = (g' * k) • r.chart z := by
    filter_upwards [h'.2.2, hc] with z h1 h2
    rw [h1, h2, mul_smul]
  have hgk : g = g' * k := GXGlue.eq_of_eventually_smul_eq h.2.1 h.2.2 h2
  rw [hgk, hk.self_of_nhds]
  rfl

theorem refFactor_eq (hR : IsLiftCompatible R) (h : IsRefPair R e y r g) :
    refFactor R e y = ‖(g : 𝕄 ≃ₗ[ℝ] 𝕄) (r.lift y)‖ := by
  have hex : ∃ q : LiftedChart S × Causal.Flat.lorentz 2, IsRefPair R e y q.1 q.2 := ⟨(r, g), h⟩
  rw [refFactor, dif_pos hex, IsRefPair.apply_eq hR hex.choose_spec h]

theorem refFactor_pos : 0 < refFactor R e y := by
  unfold refFactor
  split_ifs with h
  · exact norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2
      (h.choose.1.lift_ne y h.choose_spec.2.1))
  · exact one_pos

theorem IsRefPair.eventually (h : IsRefPair R e y r g) : ∀ᶠ z in 𝓝 y, IsRefPair R e z r g := by
  filter_upwards [r.chart.open_source.mem_nhds h.2.1, h.2.2.eventually_nhds] with z h1 h2
  exact ⟨h.1, h1, h2⟩

theorem IsRefPair.smul {h : Causal.Flat.lorentz 2} (he : ∀ᶠ z in 𝓝 y, e' z = h • e z)
    (hp : IsRefPair R e y r g) : IsRefPair R e' y r (h * g) :=
  ⟨hp.1, hp.2.1, by
    filter_upwards [he, hp.2.2] with z h1 h2
    rw [h1, h2, mul_smul]⟩

/-- The reference vector read in `e`: `g V_r(y) = ‖g V_r(y)‖ · e(y)`. -/
theorem IsRefPair.apply_eq_smul (hp : IsRefPair R e y r g) :
    (g : 𝕄 ≃ₗ[ℝ] 𝕄) (r.lift y) = ‖(g : 𝕄 ≃ₗ[ℝ] 𝕄) (r.lift y)‖ • (e y : 𝕄) := by
  rw [hp.2.2.self_of_nhds]
  exact r.lorentz_lift_eq hp.2.1 g

/-- Instance of `IsLiftCompatible`: one lifted chart. -/
theorem isLiftCompatible_singleton (a : LiftedChart S) : IsLiftCompatible {a} := by
  rintro r rfl r' rfl y -
  exact ⟨1, Eventually.of_forall fun _ => rfl⟩

/-- Instance of `IsRefPair`: the unit lift of `e` is a reference pair of `e`, with `g = 1`. -/
theorem isRefPair_unit (e : OpenPartialHomeomorph S (HS 2)) (hy : y ∈ e.source) :
    IsRefPair {LiftedChart.unit e} e y (LiftedChart.unit e) 1 :=
  ⟨rfl, hy, Eventually.of_forall fun _ => (one_smul _ _).symm⟩

end Factor

/-! ## 3. Lift covers and the glued lifts -/

section Cover

variable {S : Type*} [TopologicalSpace S] (A : SingularHSStructure S) {ι : Type*}

/-- **A lift cover** of a singular HS-structure `A`: sets `O i` with sets `R i` of lifted charts,
lift-compatible, HS-compatible with the charts of `A`, and covering the regular points of
`O i`. -/
structure LiftCover (O : ι → Set S) (R : ι → Set (LiftedChart S)) : Prop where
  compat : ∀ i, IsLiftCompatible (R i)
  hs_compat : ∀ i, ∀ r ∈ R i, ∀ e ∈ A.atlas, ∀ y ∈ r.chart.source ∩ e.source,
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ z in 𝓝 y, e z = g • r.chart z
  cover : ∀ i, ∀ y ∈ O i, y ∉ A.sing → ∃ r ∈ R i, y ∈ r.chart.source

/-- **The exponent** `∑ᵢ ρᵢ log λᵢ` of the glued lift in the chart `e`. -/
def liftExponent (R : ι → Set (LiftedChart S)) (f : PartitionOfUnity ι S)
    (e : OpenPartialHomeomorph S (HS 2)) (y : S) : ℝ :=
  ∑ᶠ i, f i y * Real.log (refFactor (R i) e y)

/-- **The glued lift** of the chart `e`: `V = exp(∑ᵢ ρᵢ log λᵢ) · e`. -/
def liftOf (R : ι → Set (LiftedChart S)) (f : PartitionOfUnity ι S)
    (e : OpenPartialHomeomorph S (HS 2)) (y : S) : 𝕄 :=
  Real.exp (liftExponent R f e y) • (e y : 𝕄)

variable {A} {O : ι → Set S} {R : ι → Set (LiftedChart S)} {f : PartitionOfUnity ι S}

theorem notMem_sing_of_mem_source {e : OpenPartialHomeomorph S (HS 2)} (he : e ∈ A.atlas)
    {y : S} (hy : y ∈ e.source) : y ∉ A.sing := by
  have : y ∈ support A.atlas := mem_support.2 ⟨e, he, hy⟩
  rw [A.support_eq] at this
  exact this

namespace LiftCover

theorem exists_pair (hC : LiftCover A O R) {e : OpenPartialHomeomorph S (HS 2)} (he : e ∈ A.atlas)
    {y : S} (hy : y ∈ e.source) {i : ι} (hi : y ∈ O i) :
    ∃ r g, IsRefPair (R i) e y r g := by
  obtain ⟨r, hr, hyr⟩ := hC.cover i y hi (notMem_sing_of_mem_source he hy)
  obtain ⟨g, hg⟩ := hC.hs_compat i r hr e he y ⟨hyr, hy⟩
  exact ⟨r, g, hr, hyr, hg⟩

theorem continuousAt_term (hC : LiftCover A O R) (hf : f.IsSubordinate O)
    {e : OpenPartialHomeomorph S (HS 2)} (he : e ∈ A.atlas) {y : S} (hy : y ∈ e.source) (i : ι) :
    ContinuousAt (fun z => f i z * Real.log (refFactor (R i) e z)) y := by
  by_cases hi : y ∈ O i
  · obtain ⟨r, g, hp⟩ := hC.exists_pair he hy hi
    have hev : ∀ᶠ z in 𝓝 y, refFactor (R i) e z = ‖(g : 𝕄 ≃ₗ[ℝ] 𝕄) (r.lift z)‖ :=
      hp.eventually.mono fun z hz => refFactor_eq (hC.compat i) hz
    have hg : Continuous fun v : 𝕄 => (g : 𝕄 ≃ₗ[ℝ] 𝕄) v :=
      LinearMap.continuous_of_finiteDimensional ((g : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)
    have hcont : ContinuousAt (fun z => ‖(g : 𝕄 ≃ₗ[ℝ] 𝕄) (r.lift z)‖) y :=
      (hg.continuousAt.comp (r.continuousOn_lift.continuousAt
        (r.chart.open_source.mem_nhds hp.2.1))).norm
    have hne : ‖(g : 𝕄 ≃ₗ[ℝ] 𝕄) (r.lift y)‖ ≠ 0 :=
      norm_ne_zero_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (r.lift_ne y hp.2.1))
    refine ((f i).continuous.continuousAt.mul (hcont.log hne)).congr ?_
    filter_upwards [hev] with z hz
    rw [hz]
    rfl
  · have h0 : f i =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hi (hf i h)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [h0] with z hz
    rw [show f i z = 0 from hz, zero_mul]

theorem continuousAt_liftExponent (hC : LiftCover A O R) (hf : f.IsSubordinate O)
    {e : OpenPartialHomeomorph S (HS 2)} (he : e ∈ A.atlas) {y : S} (hy : y ∈ e.source) :
    ContinuousAt (liftExponent R f e) y := by
  have hlf : LocallyFinite fun i =>
      Function.support (fun z => f i z * Real.log (refFactor (R i) e z)) :=
    f.locallyFinite.subset fun i => Function.support_mul_subset_left _ _
  obtain ⟨s, hs⟩ := finsum_eventually_eq_sum hlf y
  refine ContinuousAt.congr ?_ (EventuallyEq.symm hs)
  exact tendsto_finsetSum _ fun i _ => hC.continuousAt_term hf he hy i

/-- **The cocycle**: where `e' = h · e`, the exponents differ by `log ‖h e‖`. -/
theorem liftExponent_eq_add (hC : LiftCover A O R) (hf : f.IsSubordinate O)
    {e e' : OpenPartialHomeomorph S (HS 2)} (he : e ∈ A.atlas) {z : S} (hz : z ∈ e.source)
    {h : Causal.Flat.lorentz 2} (hh : ∀ᶠ w in 𝓝 z, e' w = h • e w) :
    liftExponent R f e' z =
      liftExponent R f e z + Real.log ‖(h : 𝕄 ≃ₗ[ℝ] 𝕄) (e z : 𝕄)‖ := by
  have hterm : ∀ i, f i z * Real.log (refFactor (R i) e' z) =
      f i z * Real.log (refFactor (R i) e z) + f i z * Real.log ‖(h : 𝕄 ≃ₗ[ℝ] 𝕄) (e z : 𝕄)‖ := by
    intro i
    by_cases hi : f i z = 0
    · rw [hi, zero_mul, zero_mul, zero_mul, add_zero]
    · obtain ⟨r, g, hp⟩ := hC.exists_pair he hz (hf i (subset_tsupport _ hi))
      rw [refFactor_eq (hC.compat i) (hp.smul hh), refFactor_eq (hC.compat i) hp]
      have hv : (g : 𝕄 ≃ₗ[ℝ] 𝕄) (r.lift z) ≠ 0 :=
        (LinearEquiv.map_ne_zero_iff _).2 (r.lift_ne z hp.2.1)
      have he0 : (h : 𝕄 ≃ₗ[ℝ] 𝕄) (e z : 𝕄) ≠ 0 :=
        (LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero _)
      have h1 : ((h * g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (r.lift z) =
          (h : 𝕄 ≃ₗ[ℝ] 𝕄) ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (r.lift z)) := rfl
      have key : ‖(h : 𝕄 ≃ₗ[ℝ] 𝕄) ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (r.lift z))‖ =
          ‖(g : 𝕄 ≃ₗ[ℝ] 𝕄) (r.lift z)‖ * ‖(h : 𝕄 ≃ₗ[ℝ] 𝕄) (e z : 𝕄)‖ := by
        conv_lhs => rw [hp.apply_eq_smul]
        rw [map_smul, norm_smul, norm_norm]
      rw [h1, key, Real.log_mul (norm_ne_zero_iff.2 hv) (norm_ne_zero_iff.2 he0), mul_add]
  have hfin : (Function.support fun i => f i z).Finite := f.locallyFinite.point_finite z
  have hfin1 : (Function.support fun i => f i z * Real.log (refFactor (R i) e z)).Finite :=
    hfin.subset (Function.support_mul_subset_left _ _)
  have hfin2 : (Function.support fun i =>
      f i z * Real.log ‖(h : 𝕄 ≃ₗ[ℝ] 𝕄) (e z : 𝕄)‖).Finite :=
    hfin.subset (Function.support_mul_subset_left _ _)
  rw [liftExponent, liftExponent, finsum_congr hterm, finsum_add_distrib hfin1 hfin2,
    ← finsum_mul, f.sum_eq_one (mem_univ z), one_mul]

/-- **The glued lifted chart** of a chart `e` of `A`. -/
def liftedChart (hC : LiftCover A O R) (hf : f.IsSubordinate O)
    (e : OpenPartialHomeomorph S (HS 2)) (he : e ∈ A.atlas) : LiftedChart S where
  chart := e
  lift := liftOf R f e
  continuousOn_lift := fun _ hy =>
    ((Real.continuous_exp.continuousAt.comp (hC.continuousAt_liftExponent hf he hy)).smul
      (continuous_subtype_val.continuousAt.comp (e.continuousAt hy))).continuousWithinAt
  lift_ne := fun _ _ => smul_ne_zero (Real.exp_pos _).ne' (raySphere_ne_zero _)
  lift_eq := fun y _ => by
    rw [liftOf, norm_smul, norm_raySphere, mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]

/-- **The glued lifted singular HS-structure**: the charts of `A`, with the glued lifts. -/
def lifted (hC : LiftCover A O R) (hf : f.IsSubordinate O) : LiftedSingularHSStructure S where
  sing := A.sing
  atlas := {a | ∃ (e : OpenPartialHomeomorph S (HS 2)) (he : e ∈ A.atlas),
    a = hC.liftedChart hf e he}
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x ⟨hx, hx'⟩
    obtain ⟨h, hh⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hx hx'
    refine ⟨h, ?_⟩
    filter_upwards [hh.eventually_nhds, e.open_source.mem_nhds hx] with z h1 h2
    show liftOf R f e' z = (h : 𝕄 ≃ₗ[ℝ] 𝕄) (liftOf R f e z)
    have he0 : (h : 𝕄 ≃ₗ[ℝ] 𝕄) (e z : 𝕄) ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero _)
    rw [liftOf, liftOf, hC.liftExponent_eq_add hf he h2 h1, Real.exp_add,
      Real.exp_log (norm_pos_iff.2 he0), map_smul, h1.self_of_nhds]
    conv_rhs => rw [lorentz_apply_hs_eq h (e z)]
    rw [smul_smul]
  support_eq := by
    have : LiftedChart.chart '' {a | ∃ (e : OpenPartialHomeomorph S (HS 2)) (he : e ∈ A.atlas),
        a = hC.liftedChart hf e he} = A.atlas := by
      ext e
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
        exact he
      · intro he
        exact ⟨_, ⟨e, he, rfl⟩, rfl⟩
    rw [this, A.support_eq]

theorem lifted_sing (hC : LiftCover A O R) (hf : f.IsSubordinate O) :
    (hC.lifted hf).sing = A.sing := rfl

/-- Two singular HS-structures with the same singular set and the same atlas are equal. -/
theorem _root_.GX.SingularHSStructure.ext' {A B : SingularHSStructure S} (h1 : A.sing = B.sing)
    (h2 : A.atlas = B.atlas) : A = B := by
  cases A
  cases B
  cases h1
  cases h2
  rfl

/-- **Forgetting the glued lifts gives back `A`.** -/
theorem toSingular_lifted (hC : LiftCover A O R) (hf : f.IsSubordinate O) :
    (hC.lifted hf).toSingular = A := by
  refine SingularHSStructure.ext' rfl ?_
  ext e
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact he
  · intro he
    exact ⟨_, ⟨e, he, rfl⟩, rfl⟩

/-- **Where `ρ` is concentrated on `s`, the glued lift is `s`'s reference lift.** -/
theorem liftOf_eventually_eq (hC : LiftCover A O R) {e : OpenPartialHomeomorph S (HS 2)}
    {x : S} {s : ι} (hpin : ∀ᶠ z in 𝓝 x, ∀ i, i ≠ s → f i z = 0) {r : LiftedChart S}
    {g : Causal.Flat.lorentz 2} (hp : IsRefPair (R s) e x r g) :
    ∀ᶠ z in 𝓝 x, liftOf R f e z = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (r.lift z) := by
  filter_upwards [hpin, hp.eventually] with z h1 h2
  have hs1 : f s z = 1 := by
    rw [← f.sum_eq_one (mem_univ z), finsum_eq_single (fun i => f i z) s h1]
  have hexp : liftExponent R f e z = Real.log (refFactor (R s) e z) := by
    rw [liftExponent, finsum_eq_single _ s fun i hi => by rw [h1 i hi, zero_mul], hs1, one_mul]
  rw [liftOf, hexp, Real.exp_log refFactor_pos, refFactor_eq (hC.compat s) h2,
    ← h2.apply_eq_smul]

end LiftCover

/-- **A subordinate partition of unity is concentrated near a point lying in a single `O s`**:
near `x`, every `ρᵢ` with `i ≠ s` vanishes. -/
theorem PartitionOfUnity.eventually_eq_zero_of_forall_mem {X : Type*} [TopologicalSpace X]
    {ι : Type*} (f : PartitionOfUnity ι X) {O : ι → Set X} (hf : f.IsSubordinate O) {x : X}
    {s : ι} (hs : ∀ i, x ∈ O i → i = s) : ∀ᶠ z in 𝓝 x, ∀ i, i ≠ s → f i z = 0 := by
  obtain ⟨t, ht, hfin⟩ := f.locallyFinite x
  have h2 : ∀ᶠ z in 𝓝 x, ∀ i ∈ {i | (Function.support (f i) ∩ t).Nonempty}, i ≠ s →
      z ∉ tsupport (f i) := by
    rw [eventually_all_finite hfin]
    intro i _
    by_cases his : i = s
    · exact Eventually.of_forall fun _ h => absurd his h
    · have hmem : (tsupport (f i))ᶜ ∈ 𝓝 x :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds fun hx => his (hs i (hf i hx))
      exact Filter.mem_of_superset hmem fun _ hz _ => hz
  filter_upwards [ht, h2] with z hz h2 i hi
  by_contra hne
  exact h2 i ⟨z, hne, hz⟩ hi (subset_tsupport _ hne)

end Cover

/-! ## 4. Lift existence -/

section Existence

variable {S : Type*} [TopologicalSpace S] {A : SingularHSStructure S}

/-- **The reference of a point**: a regular point gets the unit lift of one chart of `A`; a
singular point `s` gets the pull-backs of `𝔢(L)`'s lifts along its local model `φ`, on a
neighbourhood `O ⊆ φ.source` meeting `𝒮` only in `s`. -/
theorem IsSingularHSSurface.exists_ref (hA : IsSingularHSSurface S A) (x : S) :
    ∃ (O : Set S) (R : Set (LiftedChart S)), IsOpen O ∧ x ∈ O ∧ IsLiftCompatible R ∧
      (∀ r ∈ R, ∀ e ∈ A.atlas, ∀ y ∈ r.chart.source ∩ e.source,
        ∃ g : Causal.Flat.lorentz 2, ∀ᶠ z in 𝓝 y, e z = g • r.chart z) ∧
      (∀ y ∈ O, y ∉ A.sing → ∃ r ∈ R, y ∈ r.chart.source) ∧
      (∀ y ∈ O, y ∈ A.sing → y = x) ∧
      (x ∈ A.sing → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L)
        (Δ : C.DevData) (φ : OpenPartialHomeomorph S (BiSusp L)), O ⊆ φ.source ∧
        A.IsIso Δ.suspStructure φ ∧ ∀ b ∈ Δ.liftedAtlas, b.pullback φ ∈ R) := by
  by_cases hx : x ∈ A.sing
  · obtain ⟨L, _, C, Δ, φ, hxφ, hφ⟩ := hA.2.2 x hx
    haveI := hA.2.1
    have hopen : IsOpen ({⟨x, hx⟩} : Set A.sing) := isOpen_discrete _
    obtain ⟨T, hT, hTeq⟩ := isOpen_induced_iff.1 hopen
    have hxT : x ∈ T := by
      have : (⟨x, hx⟩ : A.sing) ∈ Subtype.val ⁻¹' T := by rw [hTeq]; rfl
      exact this
    refine ⟨φ.source ∩ T, (fun b => b.pullback φ) '' Δ.liftedAtlas, φ.open_source.inter hT,
      ⟨hxφ, hxT⟩, ?_, ?_, ?_, ?_, fun _ => ⟨L, inferInstance, C, Δ, φ, inter_subset_left, hφ,
        fun b hb => ⟨b, hb, rfl⟩⟩⟩
    · rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩ y ⟨hy, hy'⟩
      obtain ⟨k, hk⟩ := Δ.liftedAtlas_compatible hb hb' ⟨hy.2, hy'.2⟩
      exact ⟨k, (φ.continuousAt hy.1).eventually hk⟩
    · rintro _ ⟨b, hb, rfl⟩ e he y ⟨hy, hye⟩
      have hbs : b.chart ∈ Δ.suspStructure.atlas := by
        show b.chart ∈ Δ.suspAtlas
        rw [← Δ.chart_image_liftedAtlas]
        exact mem_image_of_mem _ hb
      obtain ⟨g, hg⟩ := hφ.2 y hy.1 (notMem_sing_of_mem_source he hye) e he hye b.chart hbs hy.2
      refine ⟨g⁻¹, hg.mono fun z hz => ?_⟩
      show e z = g⁻¹ • b.chart (φ z)
      rw [hz, inv_smul_smul]
    · rintro y ⟨hyφ, -⟩ hys
      have hφy : φ y ∉ Δ.suspStructure.sing := fun h => hys ((hφ.1 y hyφ).1 h)
      have hsup : φ y ∈ support Δ.suspStructure.atlas := by
        rw [Δ.suspStructure.support_eq]
        exact hφy
      obtain ⟨χ, hχ, hyχ⟩ := mem_support.1 hsup
      have hχ' : χ ∈ LiftedChart.chart '' Δ.liftedAtlas := by
        rw [Δ.chart_image_liftedAtlas]
        exact hχ
      obtain ⟨b, hb, rfl⟩ := hχ'
      exact ⟨b.pullback φ, ⟨b, hb, rfl⟩, hyφ, hyχ⟩
    · rintro y ⟨-, hyT⟩ hys
      have : (⟨y, hys⟩ : A.sing) ∈ Subtype.val ⁻¹' T := hyT
      rw [hTeq] at this
      exact congrArg Subtype.val this
  · obtain ⟨e, he, hxe⟩ := A.exists_chart hx
    refine ⟨e.source, {LiftedChart.unit e}, e.open_source, hxe, ?_, ?_, ?_, ?_,
      fun h => absurd h hx⟩
    · rintro r rfl r' rfl y -
      exact ⟨1, Eventually.of_forall fun _ => rfl⟩
    · rintro r rfl e' he' y ⟨hy, hy'⟩
      exact eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hy hy'
    · intro y hy _
      exact ⟨LiftedChart.unit e, rfl, hy⟩
    · intro y hy hys
      exact absurd hys (notMem_sing_of_mem_source he hy)

/-- **A lift cover exists** on every singular HS-surface (instance of `GX.LiftCover`). -/
theorem IsSingularHSSurface.exists_liftCover (hA : IsSingularHSSurface S A) :
    ∃ (O : S → Set S) (R : S → Set (LiftedChart S)), (∀ x, IsOpen (O x)) ∧ (∀ x, x ∈ O x) ∧
      LiftCover A O R := by
  choose O R hO hxO hcompat hhs hcov _ _ using hA.exists_ref
  exact ⟨O, R, hO, hxO, hcompat, hhs, hcov⟩

/-- **Lift existence** (DEC-252, T-bbs-lift-existence): every singular HS-surface `Σ` with `Σ`
paracompact carries a lifted singular HS-structure `B` with the same HS-structure,
`B.toSingular = A`, which is a lifted singular HS-surface: near every point of `𝒮` its lifts are
those of the local model `𝔢(L)`. So `e(Σ) = B.kSuspStructure κ` exists for it. -/
theorem IsSingularHSSurface.exists_lifted [ParacompactSpace S] (hA : IsSingularHSSurface S A) :
    ∃ B : LiftedSingularHSStructure S, B.toSingular = A ∧ IsLiftedSingularHSSurface S B := by
  haveI := hA.1.t2Space
  choose O R hO hxO hcompat hhs hcov hsing hpin using hA.exists_ref
  have hC : LiftCover A O R := ⟨hcompat, hhs, hcov⟩
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ O hO
    fun x _ => mem_iUnion.2 ⟨x, hxO x⟩
  refine ⟨hC.lifted hf, hC.toSingular_lifted hf, hA.1, hA.2.1, fun s hs => ?_⟩
  obtain ⟨L, _, C, Δ, φ, hOφ, hφ, hR⟩ := hpin s hs
  have hev := GX.PartitionOfUnity.eventually_eq_zero_of_forall_mem f hf (s := s) fun i hi => (hsing i s hi hs).symm
  obtain ⟨M, hMsub, hMo, hsM⟩ := mem_nhds_iff.1 hev
  refine ⟨L, inferInstance, C, Δ, φ.restrOpen (M ∩ O s) (hMo.inter (hO s)), ⟨hOφ (hxO s),
    hsM, hxO s⟩, ?_, ?_⟩
  · rintro x ⟨hx, -⟩
    exact hφ.1 x hx
  · rintro x ⟨hxφ, hxM, -⟩ hxs _ ⟨e, he, rfl⟩ hxe b hb hxb
    have hr : b.pullback φ ∈ R s := hR b hb
    obtain ⟨g, hg⟩ := hhs s (b.pullback φ) hr e he x ⟨⟨hxφ, hxb⟩, hxe⟩
    have hp : IsRefPair (R s) e x (b.pullback φ) g := ⟨hr, ⟨hxφ, hxb⟩, hg⟩
    have hpin' : ∀ᶠ z in 𝓝 x, ∀ i, i ≠ s → f i z = 0 :=
      Filter.mem_of_superset (hMo.mem_nhds hxM) hMsub
    refine ⟨g⁻¹, (hC.liftOf_eventually_eq hpin' hp).mono fun z hz => ?_⟩
    show b.lift (φ z) = ((g⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (liftOf R f e z)
    rw [hz]
    exact (LinearEquiv.symm_apply_apply _ _).symm

/-- **Lift existence, in the dispatch's form**: `B.sing = A.sing`, the identity an
HS-isomorphism `A ≅ B.toSingular`, and `B` a lifted singular HS-surface. -/
theorem IsSingularHSSurface.exists_lifted_isIso [ParacompactSpace S]
    (hA : IsSingularHSSurface S A) :
    ∃ B : LiftedSingularHSStructure S, B.sing = A.sing ∧
      A.IsIso B.toSingular (OpenPartialHomeomorph.refl S) ∧ IsLiftedSingularHSSurface S B := by
  obtain ⟨B, hB, hl⟩ := hA.exists_lifted
  refine ⟨B, ?_, ?_, hl⟩
  · rw [← hB]
    rfl
  · rw [hB]
    exact A.isIso_refl

/-! ## 5. Instances -/

/-- **Instance (1): every compact singular HS-surface** carries such lifts. -/
theorem IsSingularHSSurface.exists_lifted_of_compact [CompactSpace S]
    (hA : IsSingularHSSurface S A) :
    ∃ B : LiftedSingularHSStructure S, B.toSingular = A ∧ IsLiftedSingularHSSurface S B :=
  hA.exists_lifted

/-- **Instance (2): `𝔢(L)` with its unlifted singular HS-structure** `Δ.suspStructure`: the
theorem recovers a lifted structure for it (`Δ.liftedSusp` is another one). -/
theorem GammaLinkCircle.DevData.exists_lifted_suspStructure {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (Δ : C.DevData) :
    ∃ B : LiftedSingularHSStructure (BiSusp L), B.toSingular = Δ.suspStructure ∧
      IsLiftedSingularHSSurface (BiSusp L) B := by
  haveI : CompactSpace (BiSusp L) := C.suspHomeomorph.symm.compactSpace
  exact Δ.isSingularHSSurface.exists_lifted

/-- **Instance (3): `e(Σ)` is a singular κ-spacetime** for every singular HS-surface
`Σ ≃ₜ S²` and every `κ`, for lifts `B` with `B.toSingular = A`. -/
theorem IsSingularHSSurface.exists_isSingularKSpacetime {S : Type} [TopologicalSpace S]
    {A : SingularHSStructure S} (hA : IsSingularHSSurface S A) (f : S ≃ₜ Sph2) (κ : ℝ) :
    ∃ B : LiftedSingularHSStructure S, B.toSingular = A ∧ IsLiftedSingularHSSurface S B ∧
      IsSingularKSpacetime κ (Susp S) (B.kSuspStructure κ) := by
  haveI : CompactSpace S := f.symm.compactSpace
  obtain ⟨B, hB, hl⟩ := hA.exists_lifted
  exact ⟨B, hB, hl, LiftedSingularHSStructure.isSingularKSpacetime κ hl f⟩

/-- Instance of `GX.LiftCover` on `𝔢(L)` with its unlifted structure `Δ.suspStructure`. -/
theorem GammaLinkCircle.DevData.exists_liftCover {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (Δ : C.DevData) :
    ∃ (O : BiSusp L → Set (BiSusp L)) (R : BiSusp L → Set (LiftedChart (BiSusp L))),
      (∀ x, IsOpen (O x)) ∧ (∀ x, x ∈ O x) ∧ LiftCover Δ.suspStructure O R :=
  Δ.isSingularHSSurface.exists_liftCover

/-- Instance (3), literally (a neighbourhood of every singular point is the whole of `e(Σ)`). -/
theorem IsSingularHSSurface.exists_isSingularKSpacetimeLiteral {S : Type} [TopologicalSpace S]
    {A : SingularHSStructure S} (hA : IsSingularHSSurface S A) (f : S ≃ₜ Sph2) (κ : ℝ) :
    ∃ B : LiftedSingularHSStructure S, B.toSingular = A ∧ IsLiftedSingularHSSurface S B ∧
      IsSingularKSpacetimeLiteral κ (Susp S) (B.kSuspStructure κ) := by
  haveI : CompactSpace S := f.symm.compactSpace
  obtain ⟨B, hB, hl⟩ := hA.exists_lifted
  exact ⟨B, hB, hl, LiftedSingularHSStructure.isSingularKSpacetimeLiteral κ hl f⟩

/-- Instance (3) at `κ = −1`: `e(Σ)` is a singular AdS spacetime. -/
theorem IsSingularHSSurface.exists_isSingularAdSSpacetime {S : Type} [TopologicalSpace S]
    {A : SingularHSStructure S} (hA : IsSingularHSSurface S A) (f : S ≃ₜ Sph2) :
    ∃ B : LiftedSingularHSStructure S, B.toSingular = A ∧
      IsSingularAdSSpacetime (Susp S) (B.kSuspStructure (-1)) := by
  obtain ⟨B, hB, -, h⟩ := hA.exists_isSingularKSpacetime f (-1)
  exact ⟨B, hB, h⟩

end Existence

end GX
