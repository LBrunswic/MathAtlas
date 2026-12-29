import GX.BTZ.AbsMax
import GX.BTZ.SingSubmanifold
import Causal.CausalIsoInvariance
import Causal.CBG.Pgcd
import Causal.GluingGeneric.Basic
import Causal.Port.SFALocal
import Causal.Remarks.EModelsBPrime

/-!
# btz § 2.1 and § 5.3: the `𝔼_{≥0}`-manifolds of lean-gx and those of lean-causal are the same

Target `T-btz-egezero-bridge` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**, no hypothesis stands for a
theorem. No row is marked: this file is the dictionary with which lean-causal's `Causal.SingularComponents.exists_btzMax` (hub commit
`926fdf2c`, not in the present pin `51cbb004`) can be stated in lean-gx's words. Rows it is for: `btzthm:BTZ_ext` (`BTZ_1.tex:1528`),
`btzthm:maximal_btz_extension` (l.1269), `btzthm:globally_hyperbolic_manifolds_exists` (l.331).

> A point $p$ in a singular $\mass{}$-manifold is of type $\alpha$ is there exists a neighborhood of $p$ which embeds by an a.e.
> $\mass{}$-morphism into $\mass{\alpha}$. (l.271)
>
> Let $M$ be globally hyperbolic $\mass{\geq 0}$-manifolds, there exists a globally hyperbolic BTZ-extension
> $M\xrightarrow{\iota} N$ which is maximal among such extensions. Moreover, $M\xrightarrow{\iota}N$ is unique up to equivalence.
> (l.1529–1530)

`𝕄 = Causal.Minkowski 2`, `Isom₀(𝕄) = Causal.Flat.isom 2`, `Causal.ChartIso` and `Causal.Causality` are common to the two libraries. Three
things are written twice: the class `SingularGXStructure` with its vocabulary, the models, the types.

## The dictionary

* **Structures.** `strEquiv : GX.SingularGXStructure G X M ≃ Causal.SingularGXStructure G X M`, for every `(G, X)` and `M`; the two round
  trips are `rfl`, the maximal atlas is the same set. `isAEAtlas_iff`, `isMaximalAEAtlas_iff`, `maximalAEAtlas_eq`, `isRegularOn_iff`,
  `isAEMorphismOf_iff_causal`; `isAEMorphism_iff_causal`, `reg_eq`, `sing_eq`; `causalStr_opens`: the induced structures of an open set.
* **Models.** `modelIso a : 𝔼_a ≃ₜ E_a`, for `𝔼_0 = GX.BTZE0`, `E_0 = Causal.E0`, and `𝔼_α = GX.MassModel α`, `E_α = Causal.Massive α`,
  every `α > 0`, `2π` included. It is an a.e. morphism (`isAEMorphism_modelIso`) and an isomorphism for the causalities
  (`isCausalIso_modelIso`).
* **The coordinates.** For `α > 0` nothing differs: `(r, φ, t) ↦ (t, r, φ mod α)` (`modelIso_some_eMk`); the printed angle `θ` of
  l.267, of period `2π`, is `φ = αθ/2π` (`modelIso_some_printed`). For `α = 0` the cylinder of lean-gx has time `2τ` and angle `−θ`:
  `(r, φ, t) ↦ (τ, z) = (t/2, r e^{−iφ})` (`modelIso_none_orbitMk`); in the printed `(τ, r, θ)`, which are `GX.E0.toPaper`, nothing differs,
  the charts and the causality are the same terms (`e0_sectorChart_eq`, `e0_causality_le_iff`, `e0_causality_lt_iff`). The parameter `α`
  and the time orientation are the same in all cases.
* **Types.** `embedsIn_iff_exists_chart`: « embeds in `𝔼_α` » is « is in the source of an `X_α`-chart ». `singType_eq_sing`:
  `sing_α(M)` is the same set, for every real `α`. **`isEManifold_nonneg_iff`**: `GX.BTZType.IsEManifold M {α | 0 ≤ α}` iff
  `Causal.SFALocal.MassACovered M`; `isEManifold_iff`, the same for the types in any `A`.
* **Causality.** `IsNatural C`, in lean-gx's words: near each point a chart into `𝕄` or into a model is an isomorphism for `C`.
  `isNatural_iff`: it is `Causal.IsoChartsCoverDEC25` for lean-causal's models. `existsUnique_isNatural`: each `𝔼_{≥0}`-manifold has one.
* **The words of the rows.** `IsSpacetime`, `IsBTZEmbedding`, `IsBTZMaximal`, and `isSpacetime_iff`, `isBTZEmbedding_iff`,
  `isBTZMaximal_iff` with lean-causal's words on the right. `forall_str_iff`, `exists_str_iff`: the quantifiers over the structures.
* **Instance.** `exists_instance`: for `α > 0`, `α ≠ 2π`, `𝔼_α ⊔ reg(𝔼_0) → 𝔼_α ⊔ 𝔼_0` is a BTZ-embedding, not onto, of globally hyperbolic
  `𝔼_{≥0}`-manifolds; the second has massive points of type `α` and BTZ points, for both libraries.

## Hypothesis checklist

| paper | here |
|---|---|
| singular `𝕄`-manifold: Hausdorff, second countable (l.261) | ✓ in `IsSpacetime`; not used in the dictionary |
| `𝔼_{≥0}`-manifold (l.273) | ✓ `GX.BTZType.IsEManifold M {α \| 0 ≤ α}` |
| « embeds » (l.271) | ⚠ reading: as an open subset (`GX.BTZType.EmbedsIn`, DEC-350); lean-causal's charts are the same reading |
| globally hyperbolic (l.224: a Cauchy surface) | ⚠ reading: `Causal.Causality.GloballyHyperbolic`, causal with compact diamonds, as in `exists_btzMax` |
| BTZ-extension (l.325), maximal (l.1273) | ✓ `IsBTZEmbedding`, `IsBTZMaximal`: the points not in the image are singular of type 0; every BTZ-embedding is onto. `M` is not asked connected; ⚠ both manifolds globally hyperbolic, as in the rows and not in l.325; « embedding » is « injective » (l.1264) |

## SCOPE (disclosed)

* **The three rows are not proved here.** The definitions `Causal.SingularGeneral.MassCovered`, `atlasCausality`,
  `Causal.SingularComponents.IsMassManifold`, `IsBTZMax`, `Causal.SingularCBG.IsMassBTZEmbedding` and the theorem `exists_btzMax` are not in
  the pin; none is copied. The right-hand sides here are written with what the pin has.
* `IsSpacetime` asks that `C` is absolutely minimal. In the pin a `Causality` need not glue, and uniqueness is proved among those that are
  absolutely minimal only; in the newer lean-causal every `Causality` is absolutely minimal, and the clause is free.
* `GX.MassModel α` had no causality in lean-gx: `modelCausality` is that of `Causal.Massive α`, brought by `modelIso`; globally
  it is `dist ≤ t' − t` on the cone (`modelCausality_some_le_top_iff`). The relations of the singular `κ`-structures of `GX/BBS` at
  `κ = 0` are not compared with it.
* `IsBTZEmbedding` is not the definition of l.325 for all manifolds: it asks both to be globally hyperbolic. That an injective a.e.
  morphism is an embedding (l.1264) is not proved here; it is `Causal.SingularCBG.isOpenEmbedding_of_injective` of the newer lean-causal.
* The `𝔼_0`-manifolds of `GX/BTZ/Embeddings.lean` (`GX.E0Mfd`, charts in `𝕄 ⊕ 𝔼_0`, with `GX.IsBTZEmbedding`) are another class of
  lean-gx, not compared with this one here: they are the `𝔼_{≥0}`-manifolds whose singular points have type 0 (`GX/BTZ/E0Class.lean`), with the same
  BTZ-embeddings (`GX/BTZ/EGeZeroExtensions.lean`).
* The manifolds of the instance are not connected.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `51cbb004`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real

namespace EGeZeroBridge

open IsomFamily SingSubmanifold

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

universe u v w y z

/-! ## 1. The two classes of singular structures -/

section Dict
variable {G : Type w} {X : Type v} [TopologicalSpace X] [Group G] [MulAction G X] {M : Type u} [TopologicalSpace M]
  {N : Type y} [TopologicalSpace N]

/-- Portly sets are the same. -/
theorem isPortly_iff {U : Set M} : IsPortly U ↔ Causal.IsPortly U :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- A.e. atlases are the same. -/
theorem isAEAtlas_iff {A : Set (OpenPartialHomeomorph M X)} : IsAEAtlas G A ↔ Causal.IsAEAtlas G A :=
  and_congr Iff.rfl isPortly_iff

/-- Maximal a.e. atlases are the same. -/
theorem isMaximalAEAtlas_iff {A : Set (OpenPartialHomeomorph M X)}  : IsMaximalAEAtlas G A ↔ Causal.IsMaximalAEAtlas G A :=
  ⟨fun h => ⟨isAEAtlas_iff.1 h.1, fun B hB hAB => h.2 B (isAEAtlas_iff.2 hB) hAB⟩,
    fun h => ⟨isAEAtlas_iff.2 h.1, fun B hB hAB => h.2 B (isAEAtlas_iff.1 hB) hAB⟩⟩

/-- « `f` induces a `(G,X)`-morphism on `U` » is the same. -/
theorem isRegularOn_iff {A : Set (OpenPartialHomeomorph M X)} {B : Set (OpenPartialHomeomorph N X)} {f : M → N} {U : Set M} :
    IsRegularOn G A B f U ↔ Causal.IsRegularOn G A B f U :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

/-- The maximal atlas of an atlas is the same. -/
theorem maximalAEAtlas_eq (A : Set (OpenPartialHomeomorph M X)) : maximalAEAtlas G A = Causal.maximalAEAtlas G A := by
  unfold maximalAEAtlas Causal.maximalAEAtlas
  simp only [isAEAtlas_iff]; rfl

/-- **A.e. morphisms are the same**, for given atlases. -/
theorem isAEMorphismOf_iff_causal {A : Set (OpenPartialHomeomorph M X)} {B : Set (OpenPartialHomeomorph N X)} {f : M → N} :
    IsAEMorphismOf G A B f ↔ Causal.IsAEMorphismOf G A B f := by
  constructor
  · rintro ⟨hc, U, V, hU, hV, h1, h2, h3⟩
    exact ⟨hc, U, V, isPortly_iff.1 hU, isPortly_iff.1 hV, h1, h2, isRegularOn_iff.1 h3⟩
  · rintro ⟨hc, U, V, hU, hV, h1, h2, h3⟩
    exact ⟨hc, U, V, isPortly_iff.2 hU, isPortly_iff.2 hV, h1, h2, isRegularOn_iff.2 h3⟩

variable (G X M) in
/-- **The singular `(G,X)`-structures of lean-gx are those of lean-causal**: the same maximal atlas. Both round trips are `rfl`. -/
def strEquiv : SingularGXStructure G X M ≃ Causal.SingularGXStructure G X M where
  toFun s := ⟨s.aeAtlas, isMaximalAEAtlas_iff.1 s.isMaximalAEAtlas_aeAtlas⟩
  invFun s := ⟨s.aeAtlas, isMaximalAEAtlas_iff.2 s.isMaximalAEAtlas_aeAtlas⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Dict

/-! ## 2. The cones: `𝔼_α` of lean-gx and `E_α` of lean-causal, `α > 0` -/

section Cone
open Causal.EAlphaSector
variable {α : ℝ}

/-- The point `(r, φ mod α)` of lean-causal's cone. -/
noncomputable def conePt (α : ℝ) (p : DInfty) : Causal.Cone α := Causal.Cone.mk ⟨p.r, (p.θ : AddCircle α), p.r_nonneg⟩

/-- The distance of `conePt α p` to the apex is `r`. -/
theorem dist_apex_conePt (p : DInfty) : dist Causal.Cone.apex (conePt α p) = p.r := Causal.Cone.rad_mk _

/-- The apex goes to the apex. -/
theorem conePt_apex : conePt α DInfty.apex = Causal.Cone.apex := Causal.Cone.mk_eq_apex rfl

/-- The position of `p` in the plane, seen from the direction `φ`. -/
noncomputable def turn (φ : ℝ) (p : DInfty) : ℂ := DInfty.cplx (2 * π) (DInfty.rot (-φ) p)

/-- `turn φ` is continuous. -/
theorem continuous_turn (φ : ℝ) : Continuous (turn φ) := (DInfty.continuous_cplx _).comp (DInfty.continuous_rot _)

/-- `turn φ` is open. -/
theorem isOpenMap_turn (φ : ℝ) : IsOpenMap (turn φ) := by
  refine (DInfty.isOpenMap_cplx Real.two_pi_pos.ne').comp fun U hU => ?_
  have : DInfty.rot (-φ) '' U = DInfty.rot φ ⁻¹' U := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_preimage, ← DInfty.rot_add, add_neg_cancel, DInfty.rot_zero]; exact hp
    · intro hq
      exact ⟨_, hq, by rw [← DInfty.rot_add, neg_add_cancel, DInfty.rot_zero]⟩
  rw [this]; exact hU.preimage (DInfty.continuous_rot φ)

/-- `turn φ` in polar coordinates. -/
theorem turn_of_pos (φ : ℝ) {p : DInfty} (hp : 0 < p.r) : turn φ p = (p.r : ℂ) * Complex.exp ((p.θ - φ : ℝ) * Complex.I) := by
  rw [turn, DInfty.rot_of_pos hp, DInfty.cplx]
  simp only
  congr 4
  field_simp
  ring

/-- Seen from its own direction, `p` is on the positive axis. -/
theorem turn_self {p : DInfty} (hp : 0 < p.r) : turn p.θ p = (p.r : ℂ) := by rw [turn_of_pos _ hp]; simp

/-- lean-causal's polar chart of direction `φ` sends the position of `p` to `conePt α p`, for an angle less than `π` away from `φ`. -/
theorem fromPlane_turn {φ : ℝ} {p : DInfty} (hp : 0 < p.r) (h : |p.θ - φ| < π) :
    fromPlane (φ : AddCircle α) (turn φ p) = conePt α p := by
  rw [abs_lt] at h
  have h1 : ‖turn φ p‖ = p.r := by
    rw [turn, DInfty.norm_cplx, DInfty.rot_r]
  have h2 : Complex.arg (turn φ p) = p.θ - φ := by
    rw [turn_of_pos _ hp, Complex.arg_real_mul _ hp, BTZIsom.arg_exp_mul_I_of_mem h.1 h.2.le]
  unfold fromPlane conePt
  congr 1
  ext
  · exact h1
  · simp only [h2]
    rw [← AddCircle.coe_add, add_sub_cancel]

/-- The angle is continuous where `r > 0`. -/
theorem eventually_angle {p : DInfty} (hp : 0 < p.r) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ q in 𝓝 p, 0 < q.r ∧ |q.θ - p.θ| < ε := by
  have h1 := DInfty.isOpen_pos.mem_nhds hp
  have h2 : ContinuousAt (fun q : DInfty => q.θ) p := DInfty.continuousOn_θ'.continuousAt h1
  filter_upwards [h1, h2.eventually (Metric.ball_mem_nhds _ hε)] with q h3 h4
  exact ⟨h3, h4⟩

/-- The same, near `p`, in the direction of `p`. -/
theorem eventually_conePt {p : DInfty} (hp : 0 < p.r) : ∀ᶠ q in 𝓝 p, conePt α q = fromPlane (p.θ : AddCircle α) (turn p.θ q) :=
  (eventually_angle hp Real.pi_pos).mono fun _ hq => (fromPlane_turn hq.1 hq.2).symm

variable [hα : Fact (0 < α)]

/-- The index of the sector chart at `p`. -/
def idxAt (α : ℝ) {p : DInfty} (hp : 0 < p.r) : Index α := ⟨⟨p.r, (p.θ : AddCircle α), p.r_nonneg⟩, hp⟩

/-- The position of `p` is in the domain of the polar chart at `p`. -/
theorem turn_mem_planeDisc {p : DInfty} (hp : 0 < p.r) : turn p.θ p ∈ planeDisc α p.r := by
  rw [turn_self hp]
  exact Metric.mem_ball_self (mul_pos hp sin_halfAngle_pos)

/-- `conePt α` sends the neighbourhoods of `p` onto those of its image. -/
theorem map_nhds_conePt (p : DInfty) : map (conePt α) (𝓝 p) = 𝓝 (conePt α p) := by
  rcases p.pos_or_eq_apex with hp | rfl
  · have h1 : map (conePt α) (𝓝 p) = map (planeChart (idxAt α hp) ∘ turn p.θ) (𝓝 p) := map_congr (eventually_conePt hp)
    have h2 : map (turn p.θ) (𝓝 p) = 𝓝 (turn p.θ p) :=
      le_antisymm (continuous_turn _).continuousAt ((isOpenMap_turn _).nhds_le p)
    have h3 : turn p.θ p ∈ (planeChart (idxAt α hp)).source := turn_mem_planeDisc hp
    rw [h1, ← map_map, h2, (planeChart (idxAt α hp)).map_nhds_eq h3, planeChart_apply]
    exact congrArg 𝓝 (eventually_conePt hp).self_of_nhds.symm
  · rw [conePt_apex]
    refine ((DInfty.hasBasis_nhds_apex.map _).ext Metric.nhds_basis_ball ?_ ?_)
    all_goals
      intro ε hε
      refine ⟨ε, hε, ?_⟩
    · intro x hx
      obtain ⟨q, rfl⟩ := Causal.Cone.mk_surjective x
      obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective q.θ
      have hr : q.r < ε := by
        have : dist (Causal.Cone.mk q) Causal.Cone.apex < ε := hx
        rw [dist_comm] at this
        rwa [← Causal.Cone.rad_mk q]
      rcases q.r_nonneg.lt_or_eq with h0 | h0
      · refine ⟨⟨q.r, φ, Or.inl h0⟩, hr, ?_⟩
        unfold conePt; congr 1; ext
        · rfl
        · exact hφ
      · exact ⟨DInfty.apex, hε, by rw [conePt_apex, Causal.Cone.mk_eq_apex h0.symm]⟩
    · rintro _ ⟨q, hq, rfl⟩
      show dist _ _ < ε
      rw [dist_comm, dist_apex_conePt]; exact hq

omit hα in
/-- `conePt α` is onto. -/
theorem conePt_surjective : Surjective (conePt α) := fun x => by
  obtain ⟨q, rfl⟩ := Causal.Cone.mk_surjective x
  obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective q.θ
  rcases q.r_nonneg.lt_or_eq with h0 | h0
  · refine ⟨⟨q.r, φ, Or.inl h0⟩, ?_⟩
    unfold conePt; congr 1; ext
    · rfl
    · exact hφ
  · exact ⟨DInfty.apex, by rw [conePt_apex, Causal.Cone.mk_eq_apex h0.symm]⟩

omit hα in
/-- The fibres of `conePt α` are the orbits of `Γ_α`. -/
theorem conePt_eq_iff (p q : DInfty) : conePt α p = conePt α q ↔ ∃ k : GammaA α, k • p = q := by
  constructor
  · intro h
    have hr : p.r = q.r := by rw [← dist_apex_conePt (α := α) p, h, dist_apex_conePt]
    rcases p.pos_or_eq_apex with hp | rfl
    · have hq : 0 < q.r := hr ▸ hp
      have h' : fromPlane (p.θ : AddCircle α) (p.r : ℂ) = fromPlane (q.θ : AddCircle α) (q.r : ℂ) := by
        rw [fromPlane_ofReal _ p.r_nonneg, fromPlane_ofReal _ q.r_nonneg]; exact h
      have h2 := (fromPlane_eq_fromPlane (Complex.ofReal_ne_zero.2 hp.ne') h').2
      rw [Complex.arg_ofReal_of_nonneg p.r_nonneg, Complex.arg_ofReal_of_nonneg q.r_nonneg, AddCircle.coe_zero, add_zero, add_zero] at h2
      obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_iff_sub_mem.1 h2.symm)
      refine ⟨GammaA.ofInt n, ?_⟩
      rw [DInfty.smul_def, DInfty.rot_of_pos hp]
      ext
      · exact hr
      · simp only [GammaA.toInt_ofInt]
        simp only [zsmul_eq_mul] at hn
        linarith
    · refine ⟨1, ?_⟩
      rw [one_smul]
      exact (DInfty.eq_apex_of_not_pos (by rw [← hr]; simp)).symm
  · rintro ⟨k, rfl⟩
    rw [DInfty.smul_def]
    rcases p.pos_or_eq_apex with hp | rfl
    · rw [DInfty.rot_of_pos hp]
      unfold conePt; congr 1; ext
      · rfl
      · simp
    · rw [DInfty.rot_apex]

/-- `(p, t) ↦ (t, conePt p)`. -/
noncomputable def massFun (α : ℝ) (y : DInfty × ℝ) : Causal.Massive α := (y.2, conePt α y.1)

/-- `conePt α` is continuous. -/
theorem continuous_conePt : Continuous (conePt α) := continuous_iff_continuousAt.2 fun p => (map_nhds_conePt p).le

/-- `conePt α` is open. -/
theorem isOpenMap_conePt : IsOpenMap (conePt α) := isOpenMap_iff_nhds_le.2 fun p => (map_nhds_conePt p).ge

/-- `massFun α` is continuous. -/
theorem continuous_massFun : Continuous (massFun α) := continuous_snd.prodMk (continuous_conePt.comp continuous_fst)

/-- `massFun α` is open. -/
theorem isOpenMap_massFun : IsOpenMap (massFun α) :=
  (Homeomorph.prodComm _ _).isOpenMap.comp (isOpenMap_conePt.prodMap IsOpenMap.id)

/-- **`𝔼_α` of lean-gx and `E_α` of lean-causal are homeomorphic**, `α > 0`: `(r, φ, t) ↦ (t, r, φ mod α)`. -/
noncomputable def massIso (α : ℝ) [Fact (0 < α)] : MassModel α ≃ₜ Causal.Massive α :=
  homeomorphOfOrbits (massFun α) continuous_massFun isOpenMap_massFun
    (fun x => by
      obtain ⟨p, hp⟩ := conePt_surjective x.2
      exact ⟨(p, x.1), Prod.ext rfl hp⟩)
    fun x y => by
      rw [massFun, massFun, Prod.ext_iff]
      simp only [conePt_eq_iff, DInfty.smul_prod_def]
      constructor
      · rintro ⟨h2, k, hk⟩; exact ⟨k, Prod.ext hk h2⟩
      · rintro ⟨k, hk⟩
        exact ⟨(Prod.ext_iff.1 hk).2, k, (Prod.ext_iff.1 hk).1⟩

/-- `massIso α` on the cylinder. -/
theorem massIso_massMk (y : DInfty × ℝ) : massIso α (massMk α y) = (y.2, conePt α y.1) := rfl

/-- Near a point of `{r > 0}`, the sector chart of `E_α` is a rotation of the developing map of `𝔼_α`. -/
theorem eventually_chart {y : DInfty × ℝ} (hy : 0 < y.1.r) :
    massFun α y ∈ (chart (idxAt α hy)).source ∧
    ∀ᶠ y' in 𝓝 y, chart (idxAt α hy) (massFun α y') = massRot (-y.1.θ) • massDevM y' := by
  have h0 : ∀ᶠ y' in 𝓝 y, planeChart (idxAt α hy) (turn y.1.θ y'.1) = conePt α y'.1 ∧
      turn y.1.θ y'.1 ∈ (planeChart (idxAt α hy)).source := by
    have h1 := continuous_fst.continuousAt.eventually (eventually_conePt (α := α) hy)
    have h2 := ((continuous_turn y.1.θ).comp continuous_fst).continuousAt.preimage_mem_nhds
      ((planeChart (idxAt α hy)).open_source.mem_nhds (turn_mem_planeDisc hy))
    filter_upwards [h1, h2] with y' h3 h4
    exact ⟨h3.symm, h4⟩
  constructor
  · rw [chart_source]
    refine ⟨trivial, ?_⟩
    have := h0.self_of_nhds
    show conePt α y.1 ∈ _
    rw [← this.1]
    exact (planeChart (idxAt α hy)).map_source this.2
  · filter_upwards [h0] with y' h
    rw [chart_apply, coneChart_apply]
    show (y'.2, Complex.orthonormalBasisOneI.repr ((planeChart (idxAt α hy)).symm (conePt α y'.1))) = _
    rw [← h.1, (planeChart (idxAt α hy)).left_inv h.2, massRot_smul]
    refine Prod.ext rfl ?_
    show massRepr _ = massRepr _
    congr 1
    simp only [massDevM, LinearIsometryEquiv.symm_apply_apply]
    rw [turn, DInfty.cplx_rot, Circle.coe_exp]
    congr 3
    field_simp

end Cone

/-! ## 3. The isomorphisms of the models -/

section ModelMor

attribute [local instance] btzE0Structure

/-- A continuous map which, read in charts near the points of a portly set, is an element of `𝐆`, is an a.e. morphism. -/
theorem isAEMorphismOf_of_charts {M : Type u} [TopologicalSpace M] {N : Type y} [TopologicalSpace N]
    {A : Set (OpenPartialHomeomorph M 𝐗)} {B : Set (OpenPartialHomeomorph N 𝐗)} (hA : IsAEAtlas 𝐆 A) (hB : IsAEAtlas 𝐆 B) {e : M → N} (he : Continuous e)
    {U : Set M} (hU : IsPortly U)
    (h : ∀ x ∈ U, ∃ c ∈ A, ∃ c' ∈ B, x ∈ c.source ∧ e x ∈ c'.source ∧ ∃ g : 𝐆, ∀ᶠ y in 𝓝 x, c' (e y) = g • c y) :
    IsAEMorphismOf 𝐆 A B e := by
  refine (isAEMorphismOf_iff hB).2 ⟨he, U, hU, IsRegularOn.of_exists hA.1 hB.1 hU.isOpen (fun x hx => ?_) (fun x hx => ?_)
    he.continuousOn h⟩
  · obtain ⟨c, hc, -, -, h1, -⟩ := h x hx
    exact mem_support.2 ⟨c, hc, h1⟩
  · obtain ⟨-, -, c', hc', -, h1, -⟩ := h x hx
    exact mem_support.2 ⟨c', hc', h1⟩

/-- The preimage of a portly set by a homeomorphism is portly. -/
theorem isPortly_preimage {M : Type u} [TopologicalSpace M] {N : Type y} [TopologicalSpace N] (e : M ≃ₜ N) {V : Set N} (hV : IsPortly V) :
    IsPortly (e ⁻¹' V) := by
  refine ⟨hV.isOpen.preimage e.continuous, hV.dense.preimage e.isOpenMap, fun W hW hWc => ?_⟩
  have h := (hV.locallyConnectedIn _ (e.isOpenMap W hW) (hWc.image e e.continuous.continuousOn)).image e.symm e.symm.continuous.continuousOn
  rwa [show e.symm '' (e '' W ∩ V) = W ∩ e ⁻¹' V by
    rw [e.symm.image_eq_preimage_symm, e.symm_symm, preimage_inter, preimage_image_eq _ e.injective]] at h

/-- **`𝔼₀`**: `GX.E0.toPaper` is an a.e. morphism from `GX.BTZE0` to `Causal.E0`. -/
theorem isAEMorphismOf_toPaper : Causal.IsAEMorphismOf 𝐆 (aeAtlas 𝐆 𝐗 BTZE0)
    (Causal.maximalAEAtlas 𝐆 Causal.E0GX.sectorAtlas) E0.toPaper := by
  refine isAEMorphismOf_iff_causal.1 (isAEMorphismOf_of_charts (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 BTZE0).1
    (isAEAtlas_iff.2 Causal.E0GX.isAEAtlas_sectorAtlas.maximalAEAtlas) E0.toPaper.continuous
    (isPortly_preimage E0.toPaper (isPortly_iff.2 Causal.E0GX.isPortly_compl_axis)) fun x hx => ?_)
  have hy : (E0.toPaper x).2 ≠ 0 := hx
  exact ⟨_, E0.sectorChartBTZ_mem_aeAtlas hy, Causal.E0.sectorChart (E0.toPaper x) hy,
    Causal.E0GX.sectorAtlas_subset_aeAtlas (Causal.E0GX.sectorChart_mem_sectorAtlas hy),
    (BTZIsom.mem_sectorChartBTZ_source hy).2 (E0.mem_sector_self hy), E0.mem_sector_self hy, 1,
    Eventually.of_forall fun y => (one_smul _ _).symm⟩

/-- **`𝔼_α`, `α > 0`**: `massIso α` is an a.e. morphism from `GX.MassModel α` to `Causal.Massive α`. -/
theorem isAEMorphismOf_massIso {α : ℝ} [hα : Fact (0 < α)] [SingularGXStructure 𝐆 𝐗 (MassModel α)] (hs : IsMassStructure α) :
    Causal.IsAEMorphismOf 𝐆 (aeAtlas 𝐆 𝐗 (MassModel α)) (Causal.maximalAEAtlas 𝐆 (Causal.EAlphaGX.sectorAtlas α)) (massIso α) := by
  refine isAEMorphismOf_iff_causal.1 (isAEMorphismOf_of_charts (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (MassModel α)).1
    (isAEAtlas_iff.2 Causal.EAlphaGX.isAEAtlas_sectorAtlas.maximalAEAtlas) (massIso α).continuous
    (isPortly_preimage (massIso α) (isPortly_iff.2 Causal.EAlphaGX.isPortly_regPart)) fun x hx => ?_)
  obtain ⟨y, rfl⟩ := Quotient.mk''_surjective (s₁ := MulAction.orbitRel (GammaA α) (DInfty × ℝ)) x
  have hy : 0 < y.1.r := by
    rcases y.1.pos_or_eq_apex with h | h
    · exact h
    · exact absurd (show conePt α y.1 = _ by rw [h, conePt_apex]) hx
  have hreg : massMk α y ∈ Reg 𝐆 𝐗 (MassModel α) := by
    by_contra h
    obtain ⟨y', hy', he⟩ := quotientBase_sing_subset hα.out.ne' isLocalHomeomorphOn_massDevM
      (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (MassModel α)) hs h
    have h1 : conePt α y'.1 = conePt α y.1 := congrArg (fun q => (massIso α q).2) he
    have h2 : y'.1.r = y.1.r := by rw [← dist_apex_conePt (α := α), h1, dist_apex_conePt]
    exact hy.ne' (h2 ▸ hy')
  obtain ⟨c, hc, hxc⟩ := mem_support.1 hreg
  letI : SingularGXStructure 𝐆 𝐗 (Orbits (GammaA α) (DInfty × ℝ)) := ‹SingularGXStructure 𝐆 𝐗 (MassModel α)›
  obtain ⟨g, hg⟩ := cyl_eventually_chart (α := α) isLocalHomeomorphOn_massDevM hs hy hc hxc
  obtain ⟨h1, h2⟩ := eventually_chart (α := α) hy
  refine ⟨c, hc, _, Causal.EAlphaGX.sectorAtlas_subset_aeAtlas (Causal.EAlphaGX.chart_mem_sectorAtlas (idxAt α hy)), hxc, h1,
    massRot (-y.1.θ) * g, (isOpenMap_quotient_mk'_mul.nhds_le y) (eventually_map.2 ?_)⟩
  filter_upwards [hg, h2] with y' h3 h4
  rw [mul_smul]
  exact h4.trans (congrArg _ h3)


/-- **`𝔼_α` of lean-gx and `E_α` of lean-causal**, for every `α ≥ 0`. The indices are the same type. -/
noncomputable def modelIso : ∀ a : AIdx, EAll a ≃ₜ Causal.MassAModel a
  | none => E0.toPaper
  | some θ => @massIso θ.1 ⟨θ.2⟩

/-! ### The coordinates -/

/-- **`α > 0`**: the cylinder point `(r, φ, t)` goes to `(t, r, φ mod α)`. No normalisation differs. -/
theorem modelIso_some_eMk (θ : {θ : ℝ // 0 < θ}) (y : DInfty × ℝ) :
    modelIso (some θ) (eMk θ y) = (y.2, Causal.Cone.mk ⟨y.1.r, (y.1.θ : AddCircle θ.1), y.1.r_nonneg⟩) := rfl

/-- **`α > 0`, in the printed coordinates** `(t, r, ϑ)` of `BTZ_1.tex:267`, `ϑ` of period `2π`: the angle on the cone of lean-causal is
`αϑ/2π`. -/
theorem modelIso_some_printed (θ : {θ : ℝ // 0 < θ}) {r : ℝ} (hr : 0 < r) (t ϑ : ℝ) :
    modelIso (some θ) ((eCoord (some θ)).symm (t, (r : ℂ) * Complex.exp (ϑ * Complex.I))) =
      (t, Causal.Cone.mk ⟨r, ((θ.1 / (2 * π) * ϑ : ℝ) : AddCircle θ.1), hr.le⟩) := by
  have h : (eCoord (some θ)).symm (t, (r : ℂ) * Complex.exp (ϑ * Complex.I)) =
      eMk θ (DInfty.posEmb ⟨(r, θ.1 / (2 * π) * ϑ), hr⟩, t) := by
    rw [Homeomorph.symm_apply_eq, eCoord_eMk]
    refine Prod.ext rfl ?_
    have hθ := θ.2.ne'
    simp only [DInfty.cplx, DInfty.posEmb_r, DInfty.posEmb_θ]
    congr 4
    field_simp
  rw [h, modelIso_some_eMk]
  rfl

/-- **`α = 0`**: the cylinder point `(r, φ, t)` of lean-gx goes to `(τ, z) = (t/2, r e^{−iφ})`: half the time, and the opposite angle. In the
printed `(τ, r, θ)`: `GX.E0.toPaper_posEmb`. -/
theorem modelIso_none_orbitMk (y : DInfty × ℝ) :
    modelIso none (orbitMk (GammaA (2 * π)) y) = (y.2 / 2, (starRingEnd ℂ) (DInfty.cplx (2 * π) y.1)) := rfl

/-- The sector charts of `𝔼₀` are the same. -/
theorem e0_sectorChart_eq (x : E0) (hx : x.2 ≠ 0) : E0.sectorChart x hx = Causal.E0.sectorChart x hx := rfl

/-- The causal relations of `𝔼₀` are the same, on every open set. -/
theorem e0_causality_le_iff {U : Opens E0} {x y : E0} : E0.causality.le U x y ↔ Causal.E0.causality.le U x y := Iff.rfl

/-- The chronological relations of `𝔼₀` are the same, on every open set. -/
theorem e0_causality_lt_iff {U : Opens E0} {x y : E0} : E0.causality.lt U x y ↔ Causal.E0.causality.lt U x y := Iff.rfl

/-- The structure of `M` in lean-causal's class. -/
@[reducible] noncomputable def causalStr {M : Type u} [TopologicalSpace M] [s : SingularGXStructure 𝐆 𝐗 M] : Causal.SingularGXStructure 𝐆 𝐗 M :=
  strEquiv 𝐆 𝐗 M s

attribute [local instance] causalStr

/-- **The structures of the models agree**, for every `α ≥ 0`; for the inverse, `IsAEMorphism.symm_of_homeomorph`. -/
theorem isAEMorphism_modelIso : ∀ a : AIdx, Causal.IsAEMorphism 𝐆 𝐗 (modelIso a)
  | none => isAEMorphismOf_toPaper
  | some θ => @isAEMorphismOf_massIso θ.1 ⟨θ.2⟩ (eAllStr (some θ)) (isMassStructure_eAll θ)

section Charts

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type y} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]
  {N' : Type z} [TopologicalSpace N'] [SingularGXStructure 𝐆 𝐗 N']

/-- **A.e. morphisms are the same.** -/
theorem isAEMorphism_iff_causal {f : M → N} : IsAEMorphism 𝐆 𝐗 f ↔ Causal.IsAEMorphism 𝐆 𝐗 f := isAEMorphismOf_iff_causal

/-- The regular loci are the same. -/
theorem reg_eq : Reg 𝐆 𝐗 M = Causal.Reg 𝐆 𝐗 M := rfl

/-- The singular loci are the same. -/
theorem sing_eq : Sing 𝐆 𝐗 M = Causal.Sing 𝐆 𝐗 M := rfl

/-- The induced structures on an open set agree. -/
theorem causalStr_opens (U : Opens M) : (causalStr : Causal.SingularGXStructure 𝐆 𝐗 U) = Causal.opensSingularGXStructure U := by
  have h : Causal.aeAtlas 𝐆 𝐗 U = (Causal.opensSingularGXStructure U : Causal.SingularGXStructure 𝐆 𝐗 U).aeAtlas :=
    Causal.IsAEMorphismOf.eq_of_isMaximalAEAtlas (Causal.isMaximalAEAtlas_aeAtlas 𝐆 𝐗 U)
      (Causal.opensSingularGXStructure U : Causal.SingularGXStructure 𝐆 𝐗 U).isMaximalAEAtlas_aeAtlas
      (isAEMorphism_iff_causal.1 (isAEMorphism_opensSingular_val U)) (Causal.isAEMorphism_opensSingular_val U)
  exact congrArg (fun s : {A // Causal.IsMaximalAEAtlas 𝐆 A} => (⟨s.1, s.2⟩ : Causal.SingularGXStructure 𝐆 𝐗 U))
    (Subtype.ext h : (⟨_, Causal.isMaximalAEAtlas_aeAtlas 𝐆 𝐗 U⟩ : {A // Causal.IsMaximalAEAtlas 𝐆 A}) =
      ⟨_, (Causal.opensSingularGXStructure U : Causal.SingularGXStructure 𝐆 𝐗 U).isMaximalAEAtlas_aeAtlas⟩)

/-- « A neighbourhood of `x` embeds in `N` as an open subset by an a.e. morphism » is « `x` is in the source of an a.e. isomorphism chart into
`N` » of lean-causal. -/
theorem embedsIn_iff_exists_isAEChart [LocallyConnectedSpace N] {x : M} : BTZType.EmbedsIn 𝐆 𝐗 N x ↔
    ∃ e : OpenPartialHomeomorph M N, Causal.IsAEChart 𝐆 𝐗 e ∧ x ∈ e.source := by
  constructor
  · rintro ⟨U, hxU, f, hf, hfa⟩
    haveI : Nonempty U := ⟨⟨x, hxU⟩⟩
    set V : Opens N := ⟨range f, hf.isOpen_range⟩
    set φ : U ≃ₜ V := hf.isEmbedding.toHomeomorph
    have hφ : IsAEMorphism 𝐆 𝐗 (φ : U → V) := isAEMorphism_of_val_comp V hfa
    have hφ' := IsAEMorphism.symm_of_homeomorph (φ := φ) hφ
    rw [isAEMorphism_iff_causal, causalStr_opens, causalStr_opens] at hφ hφ'
    set ι := U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → M) with hι
    set e : OpenPartialHomeomorph M N := ι.symm.trans (hf.toOpenPartialHomeomorph f) with he
    have hs : e.source = U := by simp [he, hι]
    have ht : e.target = V := by simp [he, hι]; rfl
    have h1 : ∀ y : U, e y = φ y := fun y => by
      show f (ι.symm y) = f y
      rw [show ι.symm (y : M) = y from U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv]
    have h2 : ∀ y : V, e.symm y = φ.symm y := fun y => by
      have h3 : (φ.symm y : M) ∈ e.source := by rw [hs]; exact (φ.symm y).2
      rw [← e.left_inv h3, h1, φ.apply_symm_apply]
    refine ⟨e, ⟨?_, ?_⟩, by rw [hs]; exact hxU⟩
    · rw [hs]; exact Causal.isRegularOn_of_isAEMorphism φ hφ (hs ▸ e.continuousOn) h1
    · rw [ht]; exact Causal.isRegularOn_of_isAEMorphism φ.symm hφ' (ht ▸ e.continuousOn_symm) h2
  · rintro ⟨e, he, hx⟩
    set U : Opens M := ⟨e.source, e.open_source⟩
    set V : Opens N := ⟨e.target, e.open_target⟩
    set φ : U ≃ₜ V := e.toHomeomorphSourceTarget
    have hφ := Causal.isAEMorphism_of_isAEChart he φ rfl fun _ => rfl
    rw [← causalStr_opens, ← causalStr_opens, ← isAEMorphism_iff_causal] at hφ
    haveI : LocallyConnectedSpace U := φ.isOpenEmbedding.locallyConnectedSpace
    exact ⟨U, hx, Subtype.val ∘ φ, V.isOpen.isOpenEmbedding_subtypeVal.comp φ.isOpenEmbedding, (isAEMorphism_opensSingular_val V).comp hφ⟩

end Charts

section Iso

variable {P : Type u} {Q : Type y} [TopologicalSpace P] [TopologicalSpace Q] [Causal.SingularGXStructure 𝐆 𝐗 P] [Causal.SingularGXStructure 𝐆 𝐗 Q]
  {k : P ≃ₜ Q}

/-- An isomorphism induces a morphism on the regular part. -/
theorem isRegularOn_of_homeomorph (hk : Causal.IsAEMorphism 𝐆 𝐗 k) :
    Causal.IsRegularOn 𝐆 (Causal.aeAtlas 𝐆 𝐗 P) (Causal.aeAtlas 𝐆 𝐗 Q) k (univ ∩ Causal.Reg 𝐆 𝐗 P) := by
  have h := Causal.isRegularOn_regLocusOf (G := 𝐆) (Causal.aeAtlas 𝐆 𝐗 P) (Causal.aeAtlas 𝐆 𝐗 Q) k
  have h1 := hk.regLocus_eq
  rw [(hk.preimage_reg_sing k.isLocalHomeomorph).1, inter_self] at h1
  rw [univ_inter, ← h1]
  exact h

/-- An isomorphism is a chart. -/
theorem isAEChart_of_homeomorph (hk : Causal.IsAEMorphism 𝐆 𝐗 k) : Causal.IsAEChart 𝐆 𝐗 k.toOpenPartialHomeomorph :=
  ⟨isRegularOn_of_homeomorph hk, isRegularOn_of_homeomorph (k := k.symm) (Causal.IsAEMorphism.symm_of_homeomorph (φ := k) hk)⟩

end Iso


/-! ## 4. The types -/

section Types

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M]

/-- The angle of an index. -/
theorem alpha_eq_angle : ∀ a : AIdx, alpha a = Causal.SFALocal.angle a
  | none => rfl
  | some _ => rfl

/-- `modelIso a` is a chart. -/
theorem isAEChart_modelIso (a : AIdx) : Causal.IsAEChart 𝐆 𝐗 (modelIso a).toOpenPartialHomeomorph := isAEChart_of_homeomorph (isAEMorphism_modelIso a)

/-- Embedding in `𝔼_α` of lean-gx, and `X_α`-charts of lean-causal. -/
theorem embedsIn_iff_exists_chart {a : AIdx} {x : M} : BTZType.EmbedsIn 𝐆 𝐗 (EAll a) x ↔
    ∃ e : OpenPartialHomeomorph M (Causal.MassAModel a), Causal.IsAEChart 𝐆 𝐗 e ∧ x ∈ e.source := by
  rw [embedsIn_iff_exists_isAEChart]
  constructor
  · rintro ⟨e, he, hx⟩
    exact ⟨e.trans (modelIso a).toOpenPartialHomeomorph, he.trans (isAEChart_modelIso a), by simpa using hx⟩
  · rintro ⟨e, he, hx⟩
    exact ⟨e.trans (modelIso a).symm.toOpenPartialHomeomorph, he.trans (isAEChart_modelIso a).symm, by simpa using hx⟩

/-- A type, through the index of its model. -/
theorem hasType_iff_embedsIn {α : ℝ} {x : M} : BTZType.HasType α x ↔ ∃ a : AIdx, alpha a = α ∧ BTZType.EmbedsIn 𝐆 𝐗 (EAll a) x := by
  constructor
  · rintro (⟨rfl, h⟩ | ⟨h0, h⟩)
    exacts [⟨none, rfl, h⟩, ⟨some ⟨α, h0⟩, rfl, h⟩]
  · rintro ⟨a, rfl, h⟩; exact hasType_of_embedsIn h

/-- **« Of type `α` » of lean-gx**, with the charts of lean-causal. At a point that is not singular also. -/
theorem hasType_iff_exists_chart {α : ℝ} {x : M} : BTZType.HasType α x ↔ ∃ o, Causal.SFALocal.angle o = α ∧
    ∃ e : OpenPartialHomeomorph M (Causal.MassAModel o), Causal.IsAEChart 𝐆 𝐗 e ∧ x ∈ e.source := by
  simp only [hasType_iff_embedsIn, embedsIn_iff_exists_chart, alpha_eq_angle]

/-- **`sing_α(M)` is the same set**, for every real `α`: empty for `α < 0` and for `α = 2π`. -/
theorem singType_eq_sing (α : ℝ) : singType M α = Causal.SFALocal.sing M α := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨o, ho, e, he, hxe⟩ := hasType_iff_exists_chart.1 h
    exact ⟨o, ho, Causal.SFALocal.mem_singAt_of_mem_source he hxe hx⟩
  · intro hx
    refine ⟨Causal.SFALocal.sing_subset α hx, hasType_iff_exists_chart.2 ?_⟩
    obtain ⟨o, ho, e, he, hxe, -⟩ := hx
    exact ⟨o, ho, e, he, hxe⟩

/-- **`𝔼_A`-manifolds are the same**, for every set `A` of types. The right-hand side is the definition of
`Causal.SingularGeneral.MassCovered`, which is not in the pin. -/
theorem isEManifold_iff {A : Set ℝ} : BTZType.IsEManifold M A ↔ ∀ x ∈ Causal.Sing 𝐆 𝐗 M, ∃ o, Causal.SFALocal.angle o ∈ A ∧
    ∃ e : OpenPartialHomeomorph M (Causal.MassAModel o), Causal.IsAEChart 𝐆 𝐗 e ∧ x ∈ e.source := by
  refine forall₂_congr fun x _ => ?_
  simp only [hasType_iff_exists_chart]
  constructor
  · rintro ⟨_, h, o, rfl, h'⟩; exact ⟨o, h, h'⟩
  · rintro ⟨o, h, h'⟩; exact ⟨_, h, o, rfl, h'⟩

/-- **`𝔼_{≥0}`-manifolds are the same.** -/
theorem isEManifold_nonneg_iff : BTZType.IsEManifold M {α | 0 ≤ α} ↔ Causal.SFALocal.MassACovered M := by
  rw [isEManifold_iff]
  exact forall₂_congr fun x _ => exists_congr fun o => and_iff_right (Causal.SFALocal.angle_nonneg o)

end Types

/-! ## 5. The causalities -/

section Causality

/-- The causalities of the models of lean-gx: `GX.E0.causalityBTZE0` for `𝔼₀`, and for `𝔼_α`, `α > 0`, that of `Causal.Massive α`. -/
noncomputable def modelCausality : ∀ a : AIdx, Causal.Causality (EAll a)
  | none => E0.causalityBTZE0
  | some θ => (Causal.massiveOf θ).transport (@massIso θ.1 ⟨θ.2⟩).symm

/-- **The causalities of the models agree.** For `𝔼₀` each library has its own. -/
theorem isCausalIso_modelIso : ∀ a : AIdx, Causal.IsCausalIso (modelCausality a) (Causal.massAModelCausality a) (modelIso a)
  | none => Causal.isCausalIso_iff_chartIso.2 (E0.chartIso_transport E0.toPaper E0.causality)
  | some θ => (Causal.isCausalIso_transport (Causal.massiveOf θ) (@massIso θ.1 ⟨θ.2⟩).symm).symm

/-- The causal relation of `𝔼_α`, `α > 0`: the distance on the cone is at most the time. The future is that of increasing `t`. -/
theorem modelCausality_some_le_top_iff (θ : {θ : ℝ // 0 < θ}) {x y : EAll (some θ)} : (modelCausality (some θ)).le ⊤ x y ↔
    dist (modelIso (some θ) x).2 (modelIso (some θ) y).2 ≤ (modelIso (some θ) y).1 - (modelIso (some θ) x).1 :=
  (isCausalIso_modelIso (some θ)).le_top_iff.trans (@Causal.massive_le_top_iff θ.1 ⟨θ.2⟩ _ _)

/-- The chronological relation of `𝔼_α`, `α > 0`. -/
theorem modelCausality_some_lt_top_iff (θ : {θ : ℝ // 0 < θ}) {x y : EAll (some θ)} : (modelCausality (some θ)).lt ⊤ x y ↔
    dist (modelIso (some θ) x).2 (modelIso (some θ) y).2 < (modelIso (some θ) y).1 - (modelIso (some θ) x).1 :=
  (isCausalIso_modelIso (some θ)).lt_top_iff.trans (@Causal.massive_lt_top_iff θ.1 ⟨θ.2⟩ _ _)

/-- The same, as a chart. -/
theorem chartIso_modelIso (a : AIdx) : Causal.ChartIso (modelCausality a) (Causal.massAModelCausality a) (modelIso a).toOpenPartialHomeomorph :=
  Causal.isCausalIso_iff_chartIso.1 (isCausalIso_modelIso a)

/-- The same for the inverse. -/
theorem chartIso_modelIso_symm (a : AIdx) : Causal.ChartIso (Causal.massAModelCausality a) (modelCausality a) (modelIso a).symm.toOpenPartialHomeomorph :=
  Causal.isCausalIso_iff_chartIso.1 (isCausalIso_modelIso a).symm

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type y} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]

/-- An a.e. isomorphism chart, in lean-gx's words: `e` and its inverse induce morphisms on the regular parts of their sources. -/
structure IsIsoChart (e : OpenPartialHomeomorph M N) : Prop where
  regularOn : IsRegularOn 𝐆 (aeAtlas 𝐆 𝐗 M) (aeAtlas 𝐆 𝐗 N) e (e.source ∩ Reg 𝐆 𝐗 M)
  regularOn_symm : IsRegularOn 𝐆 (aeAtlas 𝐆 𝐗 N) (aeAtlas 𝐆 𝐗 M) e.symm (e.target ∩ Reg 𝐆 𝐗 N)

/-- The charts are those of lean-causal. -/
theorem isIsoChart_iff {e : OpenPartialHomeomorph M N} : IsIsoChart e ↔ Causal.IsAEChart 𝐆 𝐗 e :=
  ⟨fun h => ⟨isRegularOn_iff.1 h.1, isRegularOn_iff.1 h.2⟩, fun h => ⟨isRegularOn_iff.2 h.1, isRegularOn_iff.2 h.2⟩⟩

/-- `C` is natural at `x`: a chart of the maximal atlas at `x`, or an a.e. isomorphism chart at `x` into a model `𝔼_α`, is an isomorphism for
the causalities. -/
def IsNaturalAt (C : Causal.Causality M) (x : M) : Prop :=
  (∃ e ∈ aeAtlas 𝐆 𝐗 M, x ∈ e.source ∧ Causal.ChartIso C (Causal.minkowski 2) e) ∨
    ∃ a : AIdx, ∃ e : OpenPartialHomeomorph M (EAll a), IsIsoChart e ∧ x ∈ e.source ∧ Causal.ChartIso C (modelCausality a) e

/-- **`C` is the natural causality of `M`**: it is natural at each point. With `C.AbsolutelyMinimal` it is unique (`existsUnique_isNatural`). -/
def IsNatural (C : Causal.Causality M) : Prop := ∀ x : M, IsNaturalAt C x

/-- Naturality is carried by a chart which is an isomorphism for the causalities. -/
theorem IsNaturalAt.pull {e : OpenPartialHomeomorph M N} (he : Causal.IsAEChart 𝐆 𝐗 e) {C : Causal.Causality M} {D : Causal.Causality N}
    (hC : Causal.ChartIso C D e) {x : M} (hx : x ∈ e.source) (h : IsNaturalAt D (e x)) : IsNaturalAt C x := by
  rcases h with ⟨c, hc, hxc, h⟩ | ⟨a, c, hc, hxc, h⟩
  · exact Or.inl ⟨e.trans c, he.trans_chart_mem_aeAtlas hc, by simpa using ⟨hx, hxc⟩, E0.chartIso_trans hC h⟩
  · exact Or.inr ⟨a, e.trans c, isIsoChart_iff.2 (he.trans (isIsoChart_iff.1 hc)), by simpa using ⟨hx, hxc⟩, E0.chartIso_trans hC h⟩

/-- **Natural causalities are the same.** -/
theorem isNatural_iff {C : Causal.Causality M} : IsNatural C ↔
    Causal.IsoChartsCoverDEC25 𝐆 C (Causal.minkowski 2) Causal.massAModelCausality := by
  refine forall_congr' fun x => or_congr Iff.rfl (exists_congr fun a => ?_)
  constructor
  · rintro ⟨e, he, hx, hC⟩
    exact ⟨e.trans (modelIso a).toOpenPartialHomeomorph, (isIsoChart_iff.1 he).trans (isAEChart_modelIso a), by simpa using hx,
      E0.chartIso_trans hC (chartIso_modelIso a)⟩
  · rintro ⟨e, he, hx, hC⟩
    exact ⟨e.trans (modelIso a).symm.toOpenPartialHomeomorph, isIsoChart_iff.2 (he.trans (isAEChart_modelIso a).symm), by simpa using hx,
      E0.chartIso_trans hC (chartIso_modelIso_symm a)⟩

/-- Every `𝔼_{≥0}`-manifold has one natural causality, and one only. -/
theorem existsUnique_isNatural (hM : BTZType.IsEManifold M {α | 0 ≤ α}) : ∃! C : Causal.Causality M, C.AbsolutelyMinimal ∧ IsNatural C := by
  obtain ⟨C, hC, h, -⟩ := Causal.EModelsBPrime.massA_singular_all (isEManifold_nonneg_iff.1 hM)
  exact ⟨C, ⟨hC.2.2, isNatural_iff.2 (hC.isoChartsCover (isEManifold_nonneg_iff.1 hM))⟩, fun C' hC' => h C' hC'.1 (isNatural_iff.1 hC'.2)⟩

end Causality

/-! ## 6. Spacetimes, BTZ-embeddings, maximality -/

section Spacetime

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type v} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]

/-- **An `𝔼_{≥0}`-manifold with its causality** (`BTZ_1.tex:261–273`): Hausdorff, second countable, each singular point of a type `α ≥ 0`, not
asked connected. -/
structure IsSpacetime (C : Causal.Causality M) : Prop where
  t2 : T2Space M
  secondCountable : SecondCountableTopology M
  isEManifold : BTZType.IsEManifold M {α | 0 ≤ α}
  absolutelyMinimal : C.AbsolutelyMinimal
  isNatural : IsNatural C

/-- **The same in lean-causal's words.** -/
theorem isSpacetime_iff {C : Causal.Causality M} : IsSpacetime C ↔ T2Space M ∧ SecondCountableTopology M ∧ Causal.SFALocal.MassACovered M ∧
    C.AbsolutelyMinimal ∧ Causal.IsoChartsCoverDEC25 𝐆 C (Causal.minkowski 2) Causal.massAModelCausality := by
  rw [← isEManifold_nonneg_iff, ← isNatural_iff]
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- **A BTZ-embedding** (`BTZ_1.tex:325`) of globally hyperbolic spacetimes: an injective a.e. morphism, the points not in its image being
singular points of type `0`. -/
structure IsBTZEmbedding (C : Causal.Causality M) (D : Causal.Causality N) (φ : M → N) : Prop where
  globallyHyperbolic_source : C.GloballyHyperbolic
  globallyHyperbolic_target : D.GloballyHyperbolic
  isAEMorphism : IsAEMorphism 𝐆 𝐗 φ
  injective : Injective φ
  compl_range_subset : (range φ)ᶜ ⊆ singType N 0

/-- **The same in lean-causal's words.** The causalities are not changed, nor « globally hyperbolic ». -/
theorem isBTZEmbedding_iff {C : Causal.Causality M} {D : Causal.Causality N} {φ : M → N} : IsBTZEmbedding C D φ ↔
    C.GloballyHyperbolic ∧ D.GloballyHyperbolic ∧ Causal.IsAEMorphism 𝐆 𝐗 φ ∧ Injective φ ∧ (range φ)ᶜ ⊆ Causal.SFALocal.sing N 0 := by
  rw [← singType_eq_sing, ← isAEMorphism_iff_causal]
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- **Maximal**: every BTZ-embedding in an `𝔼_{≥0}`-manifold is onto (`BTZ_1.tex:1273`). -/
def IsBTZMaximal (C : Causal.Causality M) : Prop :=
  ∀ (N : Type w) [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] (D : Causal.Causality N) (φ : M → N),
    IsSpacetime D → IsBTZEmbedding C D φ → Surjective φ

/-- « For every structure » is the same in the two libraries. -/
theorem forall_str_iff {N : Type w} [TopologicalSpace N] {P : Causal.SingularGXStructure 𝐆 𝐗 N → Prop} :
    (∀ s : SingularGXStructure 𝐆 𝐗 N, P (strEquiv 𝐆 𝐗 N s)) ↔ ∀ s, P s := (strEquiv 𝐆 𝐗 N).forall_congr_right

/-- The other quantifier. -/
theorem exists_str_iff {N : Type w} [TopologicalSpace N] {P : Causal.SingularGXStructure 𝐆 𝐗 N → Prop} :
    (∃ s : SingularGXStructure 𝐆 𝐗 N, P (strEquiv 𝐆 𝐗 N s)) ↔ ∃ s, P s := (strEquiv 𝐆 𝐗 N).exists_congr_right

/-- **The same in lean-causal's words**, the structures of the extensions included. -/
theorem isBTZMaximal_iff {C : Causal.Causality M} : IsBTZMaximal.{u, w} C ↔
    ∀ (N : Type w) [TopologicalSpace N] [Causal.SingularGXStructure 𝐆 𝐗 N] (D : Causal.Causality N) (φ : M → N),
      T2Space N ∧ SecondCountableTopology N ∧ Causal.SFALocal.MassACovered N ∧ D.AbsolutelyMinimal ∧
        Causal.IsoChartsCoverDEC25 𝐆 D (Causal.minkowski 2) Causal.massAModelCausality →
      C.GloballyHyperbolic ∧ D.GloballyHyperbolic ∧ Causal.IsAEMorphism 𝐆 𝐗 φ ∧ Injective φ ∧ (range φ)ᶜ ⊆ Causal.SFALocal.sing N 0 →
        Surjective φ := by
  refine forall₂_congr fun N _ => ?_
  rw [← forall_str_iff]
  simp only [isSpacetime_iff, isBTZEmbedding_iff]

end Spacetime

/-! ## 7. The instance -/

section Instance

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type v} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]

/-- An open embedding which is a morphism is a chart. -/
theorem isAEChart_of_isOpenEmbedding {ι : M → N} (hι : IsAEMorphism 𝐆 𝐗 ι) (ho : IsOpenEmbedding ι) {e : OpenPartialHomeomorph M N} (he : ι = e) :
    Causal.IsAEChart 𝐆 𝐗 e :=
  Causal.isAEChart_of_isAEMorphism_of_isLocalHomeomorph (isAEMorphism_iff_causal.1 hι) ho.isLocalHomeomorph he

/-- The induced causality of an open set. -/
abbrev openCausality (C : Causal.Causality M) (W : Opens M) : Causal.Causality W := (C.restrict W).toSubtype

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- The inclusion of an open set is an isomorphism for the causalities. -/
theorem chartIso_opens (C : Causal.Causality M) (W : Opens M) [Nonempty W] :
    Causal.ChartIso (openCausality C W) C (W.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : W → M)) := by
  intro V _ a _ b _
  have h1 : Causal.chartImage (W.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : W → M)) V = Causal.imageOpens V := by
    apply SetLike.coe_injective
    rw [Causal.coe_chartImage]
    simp [Causal.imageOpens]
  rw [h1]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- An open subset of a spacetime is one. -/
theorem isSpacetime_opens {C : Causal.Causality M} (h : IsSpacetime C) (W : Opens M) (hW : C.AbsolutelyMinimalOn W) :
    IsSpacetime (openCausality C W) := by
  haveI := h.t2; haveI := h.secondCountable
  refine ⟨inferInstance, inferInstance, ?_, (Causal.Causality.restrict_toSubtype_absolutelyMinimal_iff C W).2 hW, ?_⟩
  · rintro x hx
    rw [sing_opensSingular] at hx
    obtain ⟨α, hα, h1⟩ := h.isEManifold x hx
    obtain ⟨o, ho, e, he, hxe⟩ := hasType_iff_exists_chart.1 h1
    haveI : Nonempty W := ⟨x⟩
    have h2 := isAEChart_of_isOpenEmbedding (isAEMorphism_opensSingular_val W) W.isOpen.isOpenEmbedding_subtypeVal
      (e := W.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _) rfl
    exact ⟨α, hα, hasType_iff_exists_chart.2 ⟨o, ho, _, h2.trans he, by simpa using hxe⟩⟩
  · intro x
    haveI : Nonempty W := ⟨x⟩
    refine IsNaturalAt.pull (isAEChart_of_isOpenEmbedding (isAEMorphism_opensSingular_val W) W.isOpen.isOpenEmbedding_subtypeVal
      (e := W.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _) rfl) (chartIso_opens C W) (by simp) (h.isNatural x)

attribute [local instance] sumStructure

omit [SingularGXStructure 𝐆 𝐗 M] [SingularGXStructure 𝐆 𝐗 N] in
/-- `inl`, read backwards, is an isomorphism for the causalities. -/
theorem chartIso_inl_symm [Nonempty M] (C : Causal.Causality M) (D : Causal.Causality N) :
    Causal.ChartIso (E0.sumCausality C D) C (IsOpenEmbedding.inl.toOpenPartialHomeomorph (Sum.inl : M → M ⊕ N)).symm := by
  set e := (IsOpenEmbedding.inl.toOpenPartialHomeomorph (Sum.inl : M → M ⊕ N)).symm
  have he : ∀ m, e (Sum.inl m) = m := fun m => IsOpenEmbedding.inl.toOpenPartialHomeomorph_left_inv
  intro V hV x hx y hy
  have hVs : ∀ z ∈ V, ∃ m, Sum.inl m = z := fun z hz => by
    have h := hV hz
    rwa [Causal.mem_chartSource, OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target] at h
  obtain ⟨a, rfl⟩ := hVs x hx
  obtain ⟨b, rfl⟩ := hVs y hy
  have himg : Causal.chartImage e V = E0.leftOpens V := by
    ext m
    rw [Causal.coe_chartImage_of_le hV]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m', rfl⟩ := hVs u hu
      rw [he]; exact hu
    · exact fun hm => ⟨Sum.inl m, hm, he m⟩
  rw [himg, he, he]
  exact ⟨Iff.rfl, Iff.rfl⟩

omit [SingularGXStructure 𝐆 𝐗 M] [SingularGXStructure 𝐆 𝐗 N] in
/-- `inr`, read backwards, is an isomorphism for the causalities. -/
theorem chartIso_inr_symm [Nonempty N] (C : Causal.Causality M) (D : Causal.Causality N) :
    Causal.ChartIso (E0.sumCausality C D) D (IsOpenEmbedding.inr.toOpenPartialHomeomorph (Sum.inr : N → M ⊕ N)).symm := by
  set e := (IsOpenEmbedding.inr.toOpenPartialHomeomorph (Sum.inr : N → M ⊕ N)).symm
  have he : ∀ m, e (Sum.inr m) = m := fun m => IsOpenEmbedding.inr.toOpenPartialHomeomorph_left_inv
  intro V hV x hx y hy
  have hVs : ∀ z ∈ V, ∃ m, Sum.inr m = z := fun z hz => by
    have h := hV hz
    rwa [Causal.mem_chartSource, OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target] at h
  obtain ⟨a, rfl⟩ := hVs x hx
  obtain ⟨b, rfl⟩ := hVs y hy
  have himg : Causal.chartImage e V = E0.rightOpens V := by
    ext m
    rw [Causal.coe_chartImage_of_le hV]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m', rfl⟩ := hVs u hu
      rw [he]; exact hu
    · exact fun hm => ⟨Sum.inr m, hm, he m⟩
  rw [himg, he, he]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- An open embedding which is a morphism keeps the types. -/
theorem hasType_image {ι : M → N} (hι : IsAEMorphism 𝐆 𝐗 ι) (ho : IsOpenEmbedding ι) {α : ℝ} {x : M} (h : BTZType.HasType α x) :
    BTZType.HasType α (ι x) := by
  obtain ⟨o, hα, e, he, hx⟩ := hasType_iff_exists_chart.1 h
  haveI : Nonempty M := ⟨x⟩
  have h2 := isAEChart_of_isOpenEmbedding hι ho (e := ho.toOpenPartialHomeomorph ι) rfl
  have h3 : ((ho.toOpenPartialHomeomorph ι).symm) (ι x) = x := ho.toOpenPartialHomeomorph_left_inv
  exact hasType_iff_exists_chart.2 ⟨o, hα, _, h2.symm.trans he, by simp [h3, hx]⟩

/-- … and the loci `sing_α`. -/
theorem mem_singType_image {ι : M → N} (hι : IsAEMorphism 𝐆 𝐗 ι) (ho : IsOpenEmbedding ι) {α : ℝ} {x : M} (h : x ∈ singType M α) :
    ι x ∈ singType N α :=
  ⟨(Set.ext_iff.1 (hι.preimage_reg_sing ho.isLocalHomeomorph).2 x).2 h.1, hasType_image hι ho h.2⟩

omit [SingularGXStructure 𝐆 𝐗 M] [SingularGXStructure 𝐆 𝐗 N] in
/-- The disjoint union of absolutely minimal causalities is absolutely minimal. -/
theorem absolutelyMinimal_sum {C : Causal.Causality M} {D : Causal.Causality N} (hC : C.AbsolutelyMinimal) (hD : D.AbsolutelyMinimal) :
    (E0.sumCausality C D).AbsolutelyMinimal := by
  rw [Causal.Precausality.absolutelyMinimal_iff] at hC hD ⊢
  intro S hS V _ x y
  have h1 := hC (E0.leftOpens '' S) (fun m _ => by
    obtain ⟨O, hO, hm⟩ := hS (Sum.inl m) trivial
    exact ⟨_, ⟨O, hO, rfl⟩, hm⟩) (E0.leftOpens V) le_top
  have h2 := hD (E0.rightOpens '' S) (fun m _ => by
    obtain ⟨O, hO, hm⟩ := hS (Sum.inr m) trivial
    exact ⟨_, ⟨O, hO, rfl⟩, hm⟩) (E0.rightOpens V) le_top
  rcases x with a | a <;> rcases y with b | b
  · refine ⟨fun h => ((h1 a b).1 h).lift _ ?_, fun h => ((h1 a b).2 h).lift _ ?_⟩ <;>
      · rintro p q ⟨_, ⟨O, hO, rfl⟩, h⟩; exact ⟨O, hO, h⟩
  · exact ⟨fun h => h.elim, fun h => h.elim⟩
  · exact ⟨fun h => h.elim, fun h => h.elim⟩
  · refine ⟨fun h => ((h2 a b).1 h).lift _ ?_, fun h => ((h2 a b).2 h).lift _ ?_⟩ <;>
      · rintro p q ⟨_, ⟨O, hO, rfl⟩, h⟩; exact ⟨O, hO, h⟩

/-- An open embedding which is a morphism, read in charts at a regular point. -/
theorem exists_charts {f : M → N} (hf : IsAEMorphism 𝐆 𝐗 f) (ho : IsOpenEmbedding f) {x : M} (hx : x ∈ Reg 𝐆 𝐗 M) :
    ∃ c ∈ aeAtlas 𝐆 𝐗 M, ∃ c' ∈ aeAtlas 𝐆 𝐗 N, x ∈ c.source ∧ f x ∈ c'.source ∧ ∃ g : 𝐆, ∀ᶠ y in 𝓝 x, c' (f y) = g • c y := by
  have h1 : f x ∈ Reg 𝐆 𝐗 N := (Set.ext_iff.1 (hf.preimage_reg_sing ho.isLocalHomeomorph).1 x).2 hx
  obtain ⟨c, hc, hxc⟩ := mem_support.1 hx
  obtain ⟨c', hc', hxc'⟩ := mem_support.1 h1
  have h2 : x ∈ regLocus 𝐆 𝐗 f := by rw [hf.regLocus_eq]; exact ⟨hx, h1⟩
  exact ⟨c, hc, c', hc', hxc, hxc', (isRegularOn_regLocusOf _ _ _).exists_smul_eq x h2 c hc c' hc' hxc hxc'⟩

/-- Such a reading is carried by open embeddings `i`, `j` with `F ∘ i = j ∘ f`. -/
theorem lift_charts {P Q P' Q' : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace P'] [TopologicalSpace Q']
    {i : P → P'} (hi : IsOpenEmbedding i) {j : Q → Q'} (hj : IsOpenEmbedding j) {f : P → Q} {F : P' → Q'} (hF : ∀ p, F (i p) = j (f p))
    {A : Set (OpenPartialHomeomorph P 𝐗)} {B : Set (OpenPartialHomeomorph Q 𝐗)} {A' : Set (OpenPartialHomeomorph P' 𝐗)}
    {B' : Set (OpenPartialHomeomorph Q' 𝐗)} (hA : ∀ c ∈ A, c.lift_openEmbedding hi ∈ A') (hB : ∀ c ∈ B, c.lift_openEmbedding hj ∈ B') {x : P}
    (h : ∃ c ∈ A, ∃ c' ∈ B, x ∈ c.source ∧ f x ∈ c'.source ∧ ∃ g : 𝐆, ∀ᶠ y in 𝓝 x, c' (f y) = g • c y) :
    ∃ c ∈ A', ∃ c' ∈ B', i x ∈ c.source ∧ F (i x) ∈ c'.source ∧ ∃ g : 𝐆, ∀ᶠ y in 𝓝 (i x), c' (F y) = g • c y := by
  obtain ⟨c, hc, c', hc', h1, h2, g, hg⟩ := h
  refine ⟨_, hA c hc, _, hB c' hc', ⟨x, h1, rfl⟩, ⟨f x, h2, (hF x).symm⟩, g, ?_⟩
  rw [← hi.map_nhds_eq, eventually_map]
  filter_upwards [hg] with y hy
  rw [hF, c.lift_openEmbedding_apply, c'.lift_openEmbedding_apply, hy]

/-- The sum of two open embeddings which are morphisms is a morphism. -/
theorem isAEMorphism_sumMap {M' : Type y} [TopologicalSpace M'] [SingularGXStructure 𝐆 𝐗 M'] {N' : Type z} [TopologicalSpace N']
    [SingularGXStructure 𝐆 𝐗 N'] {f : M → M'} {g : N → N'} (hf : IsAEMorphism 𝐆 𝐗 f) (hfo : IsOpenEmbedding f) (hg : IsAEMorphism 𝐆 𝐗 g)
    (hgo : IsOpenEmbedding g) : IsAEMorphism 𝐆 𝐗 (Sum.map f g) := by
  refine isAEMorphismOf_of_charts (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (M ⊕ N)).1 (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (M' ⊕ N')).1
    (hfo.continuous.sumMap hgo.continuous) (isPortly_reg 𝐆 𝐗 (M ⊕ N)) ?_
  rintro (x | x) hx
  · exact lift_charts IsOpenEmbedding.inl IsOpenEmbedding.inl (f := f) (fun _ => rfl)
      (fun c hc => isAEAtlas_sumAtlas.subset_maximalAEAtlas (Or.inl ⟨c, hc, rfl⟩))
      (fun c hc => isAEAtlas_sumAtlas.subset_maximalAEAtlas (Or.inl ⟨c, hc, rfl⟩))
      (exists_charts hf hfo ((Set.ext_iff.1 (isAEMorphism_inl.preimage_reg_sing IsOpenEmbedding.inl.isLocalHomeomorph).1 x).1 hx))
  · exact lift_charts IsOpenEmbedding.inr IsOpenEmbedding.inr (f := g) (fun _ => rfl)
      (fun c hc => isAEAtlas_sumAtlas.subset_maximalAEAtlas (Or.inr ⟨c, hc, rfl⟩))
      (fun c hc => isAEAtlas_sumAtlas.subset_maximalAEAtlas (Or.inr ⟨c, hc, rfl⟩))
      (exists_charts hg hgo ((Set.ext_iff.1 (isAEMorphism_inr.preimage_reg_sing IsOpenEmbedding.inr.isLocalHomeomorph).1 x).1 hx))

/-- The disjoint union of two spacetimes is one. -/
theorem isSpacetime_sum {C : Causal.Causality M} {D : Causal.Causality N} (hC : IsSpacetime C) (hD : IsSpacetime D)
    (hCD : (E0.sumCausality C D).AbsolutelyMinimal) : IsSpacetime (E0.sumCausality C D) := by
  haveI := hC.t2; haveI := hC.secondCountable; haveI := hD.t2; haveI := hD.secondCountable
  refine ⟨inferInstance, inferInstance, ?_, hCD, ?_⟩
  · rintro (x | x) hx
    · obtain ⟨α, hα, h⟩ := hC.isEManifold x ((Set.ext_iff.1 (isAEMorphism_inl.preimage_reg_sing IsOpenEmbedding.inl.isLocalHomeomorph).2 x).1 hx)
      exact ⟨α, hα, hasType_image isAEMorphism_inl IsOpenEmbedding.inl h⟩
    · obtain ⟨α, hα, h⟩ := hD.isEManifold x ((Set.ext_iff.1 (isAEMorphism_inr.preimage_reg_sing IsOpenEmbedding.inr.isLocalHomeomorph).2 x).1 hx)
      exact ⟨α, hα, hasType_image isAEMorphism_inr IsOpenEmbedding.inr h⟩
  · rintro (x | x)
    · haveI : Nonempty M := ⟨x⟩
      refine IsNaturalAt.pull (isAEChart_of_isOpenEmbedding isAEMorphism_inl IsOpenEmbedding.inl
        (e := IsOpenEmbedding.inl.toOpenPartialHomeomorph _) rfl).symm (chartIso_inl_symm C D) (by simp) ?_
      rw [IsOpenEmbedding.inl.toOpenPartialHomeomorph_left_inv]; exact hC.isNatural x
    · haveI : Nonempty N := ⟨x⟩
      refine IsNaturalAt.pull (isAEChart_of_isOpenEmbedding isAEMorphism_inr IsOpenEmbedding.inr
        (e := IsOpenEmbedding.inr.toOpenPartialHomeomorph _) rfl).symm (chartIso_inr_symm C D) (by simp) ?_
      rw [IsOpenEmbedding.inr.toOpenPartialHomeomorph_left_inv]; exact hD.isNatural x

omit [SingularGXStructure 𝐆 𝐗 M] [SingularGXStructure 𝐆 𝐗 N] in
/-- The disjoint union of two globally hyperbolic spacetimes is globally hyperbolic. -/
theorem globallyHyperbolic_sum {C : Causal.Causality M} {D : Causal.Causality N} (hC : C.GloballyHyperbolic) (hD : D.GloballyHyperbolic) :
    (E0.sumCausality C D).GloballyHyperbolic := by
  constructor
  · rintro (a | a) (b | b) h h'
    · exact congrArg _ (hC.1 h h')
    · exact h.elim
    · exact h.elim
    · exact congrArg _ (hD.1 h h')
  · rintro (a | a) (b | b)
    · have : (E0.sumCausality C D).diamond ⊤ (Sum.inl a) (Sum.inl b) = Sum.inl '' C.diamond ⊤ a b := by
        ext (z | z)
        · rw [Sum.inl_injective.mem_set_image, Causal.Causality.mem_diamond, Causal.Causality.mem_diamond]; exact Iff.rfl
        · rw [Causal.Causality.mem_diamond]; exact ⟨fun h => h.1.elim, by rintro ⟨_, _, h⟩; cases h⟩
      rw [this]; exact (hC.2 a b).image continuous_inl
    · convert isCompact_empty (X := M ⊕ N)
      refine eq_empty_of_forall_notMem fun z hz => ?_
      rw [Causal.Causality.mem_diamond] at hz
      exact ((E0.sumCausality C D).le_trans hz.1 hz.2).elim
    · convert isCompact_empty (X := M ⊕ N)
      refine eq_empty_of_forall_notMem fun z hz => ?_
      rw [Causal.Causality.mem_diamond] at hz
      exact ((E0.sumCausality C D).le_trans hz.1 hz.2).elim
    · have : (E0.sumCausality C D).diamond ⊤ (Sum.inr a) (Sum.inr b) = Sum.inr '' D.diamond ⊤ a b := by
        ext (z | z)
        · rw [Causal.Causality.mem_diamond]; exact ⟨fun h => h.1.elim, by rintro ⟨_, _, h⟩; cases h⟩
        · rw [Sum.inr_injective.mem_set_image, Causal.Causality.mem_diamond, Causal.Causality.mem_diamond]; exact Iff.rfl
      rw [this]; exact (hD.2 a b).image continuous_inr

/-! ### The models -/

/-- The models are causally arc-connected. -/
theorem causallyArcConnected_model (a : AIdx) : (modelCausality a).CausallyArcConnected :=
  (isCausalIso_modelIso a).causallyArcConnected_iff.2 (Causal.massAModel_facts a).1

/-- The models are globally hyperbolic. -/
theorem globallyHyperbolic_model (a : AIdx) : (modelCausality a).GloballyHyperbolic := by
  refine (isCausalIso_modelIso a).globallyHyperbolic_iff.2 ?_
  rcases a with _ | θ
  · exact Causal.E0.globallyHyperbolic
  · exact @Causal.massive_globallyHyperbolic θ.1 ⟨θ.2⟩

/-- Every point of `𝔼_α` has type `α`. -/
theorem hasType_model (a : AIdx) (x : EAll a) : BTZType.HasType (alpha a) x :=
  hasType_range (ι := id) IsOpenEmbedding.id isAEMorphism_id x

/-- The type of an index is `≥ 0`. -/
theorem alpha_nonneg : ∀ a : AIdx, 0 ≤ alpha a
  | none => le_rfl
  | some θ => θ.2.le

/-- **The models are spacetimes.** -/
theorem isSpacetime_model (a : AIdx) : IsSpacetime (modelCausality a) :=
  ⟨inferInstance, (eCoord a).secondCountableTopology, fun x _ => ⟨alpha a, alpha_nonneg a, hasType_model a x⟩,
    (causallyArcConnected_model a).absolutelyMinimal, fun _ => Or.inr ⟨a, OpenPartialHomeomorph.refl _,
      isIsoChart_iff.2 (isAEChart_of_homeomorph (k := Homeomorph.refl (EAll a)) (isAEMorphism_iff_causal.1 isAEMorphism_id)), mem_univ _,
      Causal.isCausalIso_iff_chartIso.1 (Causal.IsCausalIso.refl _)⟩⟩

/-- The regular part of `𝔼₀`. -/
def regE0 : Opens (EAll none) := ⟨Reg 𝐆 𝐗 (EAll none), isOpen_reg 𝐆 𝐗 (EAll none)⟩

/-- The regular part of `𝔼₀` is globally hyperbolic. -/
theorem globallyHyperbolic_regE0 : (openCausality (modelCausality none) regE0).GloballyHyperbolic := by
  refine Causal.Causality.globallyHyperbolic_toSubtype ((isCausalIso_modelIso none).globallyHyperbolicOn_iff.2 ?_)
  refine E0AbsMax.globallyHyperbolicOn_reg Causal.E0.singularFlatAxioms Causal.E0.globallyHyperbolic ?_
  ext x
  rw [Causal.coe_opensCongr, Causal.E0.singE0_zero, mem_compl_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact (E0.mem_reg_iff_toPaper y).1 hy
  · exact fun hx => ⟨E0.toPaper.symm x, (E0.mem_reg_iff_toPaper _).2 (by rwa [Homeomorph.apply_symm_apply]), E0.toPaper.apply_symm_apply x⟩

/-- **An instance with massive points and BTZ points**, for `α > 0`, `α ≠ 2π`: the inclusion of `𝔼_α ⊔ reg(𝔼₀)` in `𝔼_α ⊔ 𝔼₀` is a BTZ-embedding of
globally hyperbolic `𝔼_{≥0}`-manifolds which is not onto. The first has massive points of type `α`; the second has them and BTZ points, and so it is
for lean-causal. -/
theorem exists_instance {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) :
    ∃ (M N : Type) (_ : TopologicalSpace M) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 M) (_ : SingularGXStructure 𝐆 𝐗 N)
      (C : Causal.Causality M) (D : Causal.Causality N) (φ : M → N), IsSpacetime C ∧ IsSpacetime D ∧ IsBTZEmbedding C D φ ∧ ¬ Surjective φ ∧
        (singType M α).Nonempty ∧ (singType N α).Nonempty ∧ (singType N 0).Nonempty ∧
          Causal.SFALocal.MassACovered N ∧ (Causal.SFALocal.sing N α).Nonempty ∧ (Causal.SFALocal.sing N 0).Nonempty := by
  let a : AIdx := some ⟨α, h0⟩
  have ha : a ≠ twoPi := fun h => h2 (congrArg Subtype.val (Option.some_injective _ h))
  let W := regE0
  have hsW : IsSpacetime (openCausality (modelCausality none) W) :=
    isSpacetime_opens (isSpacetime_model none) W ((causallyArcConnected_model none).absolutelyMinimalOn_all W)
  let C := E0.sumCausality (modelCausality a) (openCausality (modelCausality none) W)
  let D := E0.sumCausality (modelCausality a) (modelCausality none)
  have hC : IsSpacetime C := isSpacetime_sum (isSpacetime_model a) hsW
    (absolutelyMinimal_sum (isSpacetime_model a).4 hsW.4)
  have hD : IsSpacetime D := isSpacetime_sum (isSpacetime_model a) (isSpacetime_model none)
    (absolutelyMinimal_sum (isSpacetime_model a).4 (isSpacetime_model none).4)
  let φ : EAll a ⊕ W → EAll a ⊕ EAll none := Sum.map id Subtype.val
  have hφ : IsAEMorphism 𝐆 𝐗 φ := isAEMorphism_sumMap isAEMorphism_id IsOpenEmbedding.id (isAEMorphism_opensSingular_val W)
    W.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨x, hx⟩ := exists_mem_sing ha
  obtain ⟨y, hy⟩ := exists_mem_sing (a := none) (by simp [twoPi])
  have hNα : (singType (EAll a ⊕ EAll none) α).Nonempty :=
    ⟨_, mem_singType_image isAEMorphism_inl IsOpenEmbedding.inl ⟨hx, hasType_model a x⟩⟩
  have hN0 : (singType (EAll a ⊕ EAll none) 0).Nonempty :=
    ⟨_, mem_singType_image isAEMorphism_inr IsOpenEmbedding.inr ⟨hy, hasType_model none y⟩⟩
  refine ⟨EAll a ⊕ W, EAll a ⊕ EAll none, _, _, _, _, C, D, φ, hC, hD, ⟨?_, ?_, hφ, ?_, ?_⟩, ?_, ?_, hNα, hN0, isEManifold_nonneg_iff.1 hD.3, ?_, ?_⟩
  · exact globallyHyperbolic_sum (globallyHyperbolic_model a) globallyHyperbolic_regE0
  · exact globallyHyperbolic_sum (globallyHyperbolic_model a) (globallyHyperbolic_model none)
  · exact Sum.map_injective.2 ⟨injective_id, Subtype.val_injective⟩
  · rintro (z | z) hz
    · exact absurd ⟨Sum.inl z, rfl⟩ hz
    · have h1 : z ∈ Sing 𝐆 𝐗 (EAll none) := fun h => hz ⟨Sum.inr ⟨z, h⟩, rfl⟩
      exact mem_singType_image isAEMorphism_inr IsOpenEmbedding.inr ⟨h1, hasType_model none z⟩
  · intro h
    obtain ⟨(z | z), hz⟩ := h (Sum.inr y)
    · cases hz
    · exact hy (Sum.inr_injective hz ▸ z.2)
  · exact ⟨_, mem_singType_image isAEMorphism_inl IsOpenEmbedding.inl ⟨hx, hasType_model a x⟩⟩
  · rw [← singType_eq_sing]; exact hNα
  · rw [← singType_eq_sing]; exact hN0

end Instance

end ModelMor
end EGeZeroBridge
end GX
