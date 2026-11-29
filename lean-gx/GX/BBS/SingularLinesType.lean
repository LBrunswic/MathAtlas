import GX.BBS.SingularLines

/-!
# The rays at a singular point of `e(Σ)`, the discreteness of interactions, and the type of a singular line

Target `T-bbs-singular-lines-type` (`roadmap/roadmap.toml`; DEC-213 (widened: definitional
choices), DEC-214, DEC-252 (a), (b), (d), DEC-253 (a), (b), DEC-254). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.983–994: prose after `bbsdef:singline`, no label of its
own. Imports the strict `GX.BBS.SingularLines` only. 0 `sorry`, standard axioms only. Nothing is
marked (no label; the well-definedness of the type is open, SCOPE (c)).

> Therefore, we can define the type of the singular line: it is the type of the
> $(\Gamma_p, \ell(p))$-circle describing the singularity type of each of its elements. Therefore,
> a singular line is time-like, space-like or light-like, and it has a degree. (l.983–985)
>
> Let $\bar{p}$ be a singularity of $\Sigma_x$. It defines in $e(\Sigma)$ a ray, and for every $y$
> in this ray, the link of $y$ is isomorphic to the suspension $e(L)$ of the
> $(\Gamma_p, \ell(p))$-circle defining the singular point $\bar{p}$. (l.988–989)
>
> It follows that the interactions form a discrete closed subset. In the neighborhood of an
> interaction, with the interaction removed, the singular set is an union of singular lines, along
> which the singularity-type is constant (however see Remark~\ref{rk:p-p}). (l.992–994)

## Main declarations

* **The suspension of a lifted isomorphism** (§ 1): for a lifted HS-isomorphism `φ` (the lifts
  read by `g ∈ SO₀(1,2)`), `susp*(φ) = GX.Susp.posChart φ` is an isomorphism of the κ-suspensions
  (`LiftedSingularHSStructure.IsLiftedIso.kSusp_isIso`; in cone charts it reads `diag(1, g)`,
  `kConeChart_map_eventually_eq`), and `susp(f) = GX.suspCongr f` for a global one, vertex included
  (`IsLiftedIso.kSusp_isIso_congr`). Every `κ`.
* **The flip** (§ 2): `[σ, t] ↦ [σ, π − t]` is a lifted isomorphism `𝔢(L) ≅ 𝔢(L⁻)`
  (`GammaLinkCircle.DevData.isLiftedIso_flip`), so a singular-line point with link `𝔢(L)` also has
  link `𝔢(L⁻)` (`IsSingLinePointVia.antipode`); at a time-like `p` the antipode changes the type
  (`GammaLinkCircle.linkType_antipode_ne`).
* **l.988–989** (§ 3): every point `[p̄, r]`, `r > 0`, of the ray over a singular point `p̄` of a
  lifted singular HS-surface `Σ` is a singular-line point of `e(Σ)` with link `𝔢(L)`, `L` the circle
  of the local model of `Σ` at `p̄` (`LiftedSingularHSStructure.isSingLinePointVia_ray`); hence every
  singular point of `e(Σ)` off the vertex is one (`…isSingLinePoint_of_notMem_O`), and likewise in
  every local model of a singular κ-spacetime (`SingularChartStructure.IsIso.isSingLinePoint_of_notMem_O`);
  isomorphisms pull singular-line points back (`IsIso.isSingLinePointVia_of`).
* **l.992** (§ 4): an interaction is sent to the vertex by every local model
  (`IsInteraction.map_mem_O`); every point of a singular κ-spacetime has a neighbourhood with at most
  one interaction (`IsSingularKSpacetime.exists_nhds_subsingleton`); **the interactions form a
  discrete closed subset** (`IsSingularKSpacetime.isDiscrete_isClosed_interactions`,
  `…discreteTopology_interactions`).
* **l.992–994** (§ 5): near an interaction `x`, every singular `y ≠ x` lies on a singular line
  `ℓ ⊆ U ∖ {x}` (a segment of a ray) all of whose points have one and the same link
  (`IsSingularKSpacetime.exists_nhds_interaction`, from `IsIso.exists_singularLine_ray`).
* **l.983–986** (§ 6): the line type `HasLineType A x t` (a link `𝔢(L)` of `x` with
  `L.linkType.toLine = t`), `GX.LineType.degree` (`LinkType.degree_toLine`); the line type
  propagates to nearby singular points (`HasLineType.eventually`); **the reduction**: on a singular
  line at whose points the line type is well defined, it is constant
  (`IsSingularLine.hasLineType_of_unique`). **The type of record (DEC-254)** is the antipodal
  class `GX.LinkType.antiClass t = {t, t⁻}`, with `HasLineClass A x c`: every singular-line point
  has one (`IsSingLinePoint.exists_hasLineClass`), `toLine` factors through it
  (`LinkType.toLine_eq_of_antiClass_eq`, `HasLineClass.hasLineType`), the same reduction
  (`IsSingularLine.hasLineClass_of_unique`, from the generic `IsSingularLine.const_of_unique`).
* **Instances** (§ 7): `GX.exists_singLine_two_linkTypes` (the printed type is not well defined:
  links `𝔢(L)`, `𝔢(L⁻)` at every point of the line of `e(𝔢(L))`, `L` elliptic, types
  `timelike true π ≠ timelike false π`, same line type); its light-like form
  `IsSingLinePointVia.cuspidal_antipode` (cuspidal ↔ extreme BTZ-like, other time direction, same
  class); `DevData.isSingLinePointVia_ray_north` (the
  ray theorem's hypotheses on `Σ = 𝔢(L)`); `GX.exists_interaction_discrete` (`e(HS²)` with
  `𝓛 = {p̄}`: interactions = the vertex, nonempty, discrete, closed);
  `DevData.hasLineType_singLine`.

## Hypothesis checklist

| BBS | here |
|---|---|
| « a singular AdS spacetime » (l.957, l.970) | ⚠ weakened: a singular κ-spacetime (`IsSingularKSpacetime`, DEC-252, DEC-253 (a)), every `κ` (DEC-214); § 3's ray theorem needs only a lifted singular HS-surface `Σ`; AdS at `κ = −1` |
| « `p̄` a singularity of `Σ_x`, the circle `L` defining `p̄` » (l.988–989) | ✓ `p̄ ∈ 𝒮` with a lifted isomorphism onto an open subset of `𝔢(L)` (`IsLiftedSingularHSSurface`, the local model of record); `x` need not be an interaction |
| « the link of `y` is isomorphic to `e(L)` » (l.989) | ✓ `IsSingLinePointVia (e(Σ)) y Δ` (DEC-253 (b), the germ reading), for every `y` of the ray, `r > 0` |
| « the interactions form a discrete closed subset » (l.992) | ✓ `IsDiscrete` and `IsClosed`; stronger: locally at most one interaction |
| « with the interaction removed, the singular set is an union of singular lines, along which the singularity-type is constant » (l.992–994) | ✓ each singular `y ≠ x` near `x` on a singular line of constant link `𝔢(L)` (the same `Δ` at every point) |
| « the type of the singular line: the type of the circle … of each of its elements » (l.983–984) | ⚠ reading DEC-254 (SCOPE (b)): the antipodal class `{t, t⁻}` (`antiClass`, `HasLineClass`); the printed type is defined only up to the antipode (instances (1), (1′)); its well-definedness is open (SCOPE (c)) |
| « a singular line is time-like, space-like or light-like, and it has a degree » (l.984–985) | ⚠ `LineType`, `LineType.degree`; constancy proved under well-definedness (`hasLineType_of_unique`) |

## SCOPE (disclosed)

* **(a) Rays: the lifts.** The ray theorem uses the local models of record of `Σ`
  (`IsLiftedSingularHSSurface`: a *lifted* isomorphism onto `𝔢(L)` with the lifts of developing data,
  DEC-252 (b), DEC-253 (a)); with the lifts, `susp*(φ)` is directly an isomorphism of the
  κ-suspensions. A non-lifted HS-isomorphism would need the lifts rescaled by a positive function,
  not done here (not needed: the definition of record carries the lifts).
* **(b) « The type of the singular line ».** The printed rule (« the type of the circle describing
  … each of its elements ») is ambiguous at every point: the flip gives every singular-line point
  with link `𝔢(L)` the link `𝔢(L⁻)` too, and `type(L⁻) = type(L)⁻` differs from `type(L)` for
  time-like (future ↔ past) and light-like (cuspidal ↔ extreme BTZ-like, future ↔ past) circles
  (`exists_singLine_two_linkTypes`, `IsSingLinePointVia.cuspidal_antipode`); l.994 points at Remark
  `rk:p-p` for this. Of record, **DEC-254**: the type of a singular line is the antipodal class
  `{t, t⁻}` (`LinkType.antiClass`), the finest apex-independent invariant the flip leaves. The line
  type `GX.LinkType.toLine` of `HSClassification` § 10 factors through it and is strictly coarser:
  it forgets the cone angle of time-like types **and the positive/negative flag** of space-like and
  light-like types of degree `≥ 1` (`spacelike s k ↦ spacelike k`, `lightlike b s k ↦ lightlike k`);
  it is kept for the degree (`LineType.degree`).
* **(c) Not here: well-definedness.** That two links `𝔢(L)`, `𝔢(L′)` of one point have
  `type(L′) ∈ {type(L), type(L)⁻}` (hence one line type, constant along every singular line) is the
  tagged `sorry` of `GXScaffold.BBS.SingularLinesTypeOpen` (its SCOPE (a): the descent of a vertex
  germ of `e(𝔢(L))` to an apex germ of `𝔢(L)`, then the converse of l.850–853 and the invariance of
  the type under moved isomorphisms). This file proves the reduction (`hasLineType_of_unique`) and
  everything that does not need it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The suspension of a lifted isomorphism -/

section SuspIso

namespace LiftedSingularHSStructure

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- A point `[σ, r]`, `r > 0`, of `e(Σ)` is singular iff `σ ∈ 𝒮`. -/
theorem mk_mem_kSuspSing_iff (B : LiftedSingularHSStructure S) {q : S × ℝ≥0} (hq : 0 < q.2) :
    Susp.mk q ∈ B.kSuspSing ↔ q.1 ∈ B.sing := by
  constructor
  · rintro (h0 | ⟨q', ⟨h1, -⟩, he⟩)
    · exact absurd (Susp.mk_mem_O.1 h0) (ne_of_gt hq)
    · rcases Susp.mk_eq_mk.1 he with h | h
      · exact h ▸ h1
      · exact absurd h.2 (ne_of_gt hq)
  · intro h
    exact Or.inr ⟨q, ⟨h, trivial⟩, rfl⟩

/-- **Cone charts read a radial map by `diag(1, g)`** where the lifts read it by `g`. -/
theorem kConeChart_map_eventually_eq (κ : ℝ) {f : S → S'} {a : LiftedChart S}
    {b : LiftedChart S'} {x : S} {g : Causal.Flat.lorentz 2}
    (hg : ∀ᶠ y in 𝓝 x, b.lift (f y) = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y)) {r : ℝ≥0} (hr : 0 < r) :
    ∀ᶠ z in 𝓝 (Susp.mk (x, r)),
      b.kConeChart κ (Susp.map f z) = kLinGroup κ 2 g • a.kConeChart κ z := by
  rw [Susp.nhds_mk_of_pos (p := (x, r)) hr, eventually_map]
  have hg' : ∀ᶠ q in 𝓝 (x, r), b.lift (f q.1) = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift q.1) :=
    (continuous_fst.tendsto (x, r)).eventually hg
  filter_upwards [hg'] with q hq
  apply Subtype.ext
  show kStraight κ ((q.2 : ℝ) • b.lift (f q.1)) =
    kLin (g : 𝕄 ≃ₗ[ℝ] 𝕄) (kStraight κ ((q.2 : ℝ) • a.lift q.1))
  rw [hq, ← map_smul, kStraight_lorentz κ g.2]

/-- **`e(φ)` of a lifted isomorphism `φ`** reads, near every regular point of `susp*(φ.source)`,
as an element of `G_κ`. -/
theorem IsLiftedIso.exists_kSusp_chart {κ : ℝ} {B : LiftedSingularHSStructure S}
    {B' : LiftedSingularHSStructure S'} {φ : OpenPartialHomeomorph S S'} (h : B.IsLiftedIso B' φ)
    {q : S × ℝ≥0} (hq1 : q.1 ∈ φ.source) (hq2 : 0 < q.2)
    (hqs : Susp.mk q ∉ (B.kSuspStructure κ).sing) {e : OpenPartialHomeomorph (Susp S) (kModel κ 2)}
    (he : e ∈ (B.kSuspStructure κ).atlas) (hqe : Susp.mk q ∈ e.source)
    {e' : OpenPartialHomeomorph (Susp S') (kModel κ 2)} (he' : e' ∈ (B'.kSuspStructure κ).atlas)
    (hqe' : Susp.mk (φ q.1, q.2) ∈ e'.source) :
    ∃ g : kGroup κ 2, ∀ᶠ z in 𝓝 (Susp.mk q), e' (Susp.map φ z) = g • e z := by
  obtain ⟨a, ha, rfl⟩ := he
  obtain ⟨b, hb, rfl⟩ := he'
  have hqa : q.1 ∈ a.chart.source := by
    rw [LiftedChart.kConeChart_source] at hqe
    obtain ⟨q', hq', e⟩ := hqe
    rw [← Susp.eq_of_mk_eq_of_pos e hq'.2]
    exact hq'.1
  have hqb : φ q.1 ∈ b.chart.source := by
    rw [LiftedChart.kConeChart_source] at hqe'
    obtain ⟨q', hq', e⟩ := hqe'
    rw [show φ q.1 = (φ q.1, q.2).1 from rfl, ← Susp.eq_of_mk_eq_of_pos e hq'.2]
    exact hq'.1
  have hq1s : q.1 ∉ B.sing := fun hs => hqs ((B.mk_mem_kSuspSing_iff hq2).2 hs)
  obtain ⟨g, hg⟩ := h.2 q.1 hq1 hq1s a ha hqa b hb hqb
  exact ⟨kLinGroup κ 2 g, kConeChart_map_eventually_eq κ hg hq2⟩

/-- **The suspension of a lifted HS-isomorphism is an isomorphism of κ-suspensions**, off the
vertex: `susp*(φ) : [σ, r] ↦ [φ σ, r]` on `susp*(φ.source)` (`GX.Susp.posChart`). -/
theorem IsLiftedIso.kSusp_isIso (κ : ℝ) {B : LiftedSingularHSStructure S}
    {B' : LiftedSingularHSStructure S'} {φ : OpenPartialHomeomorph S S'}
    (h : B.IsLiftedIso B' φ) :
    (B.kSuspStructure κ).IsIso (B'.kSuspStructure κ) (Susp.posChart φ) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    show Susp.mk (φ q.1, q.2) ∈ B'.kSuspSing ↔ Susp.mk q ∈ B.kSuspSing
    rw [B'.mk_mem_kSuspSing_iff (q := (φ q.1, q.2)) hq2, B.mk_mem_kSuspSing_iff hq2]
    exact h.1 q.1 hq1
  · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩ hqs e he hqe e' he' hqe'
    exact h.exists_kSusp_chart hq1 hq2 hqs he hqe he' hqe'

/-- **The suspension of a global lifted HS-isomorphism is an isomorphism of κ-suspensions**,
vertex included: `susp(f) : [σ, r] ↦ [f σ, r]` (`GX.suspCongr`). -/
theorem IsLiftedIso.kSusp_isIso_congr (κ : ℝ) {B : LiftedSingularHSStructure S}
    {B' : LiftedSingularHSStructure S'} {f : S ≃ₜ S'}
    (h : B.IsLiftedIso B' f.toOpenPartialHomeomorph) :
    (B.kSuspStructure κ).IsIso (B'.kSuspStructure κ) (suspCongr f).toOpenPartialHomeomorph := by
  refine ⟨fun z _ => ?_, fun z _ hzs e he hze e' he' hze' => ?_⟩
  · obtain ⟨q, rfl⟩ := Susp.mk_surjective z
    show Susp.mk (f q.1, q.2) ∈ B'.kSuspSing ↔ Susp.mk q ∈ B.kSuspSing
    rcases eq_zero_or_pos q.2 with h0 | hq2
    · have e1 : Susp.mk (f q.1, q.2) ∈ (Susp.O : Set (Susp S')) := Susp.mk_mem_O.2 h0
      have e2 : Susp.mk q ∈ (Susp.O : Set (Susp S)) := Susp.mk_mem_O.2 h0
      exact ⟨fun _ => Or.inl e2, fun _ => Or.inl e1⟩
    · rw [B'.mk_mem_kSuspSing_iff (q := (f q.1, q.2)) hq2, B.mk_mem_kSuspSing_iff hq2]
      exact h.1 q.1 trivial
  · obtain ⟨q, rfl⟩ := Susp.mk_surjective z
    have hq2 : 0 < q.2 := by
      rcases eq_zero_or_pos q.2 with h0 | h0
      · exact absurd (Or.inl (Susp.mk_mem_O.2 h0)) hzs
      · exact h0
    exact h.exists_kSusp_chart (φ := f.toOpenPartialHomeomorph) trivial hq2 hzs he hze he' hze'

end LiftedSingularHSStructure

end SuspIso

/-! ## 2. The flip is a lifted isomorphism `𝔢(L) ≅ 𝔢(L⁻)`; the link of a singular-line point is defined up to the antipode -/

section Flip

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- `cos(π − t)(−p) + sin(π − t) w = cos t · p + sin t · w`: the lifts of `𝔢(L⁻)` over the flip are
those of `𝔢(L)`. -/
theorem suspVec_negPt_flip (p : HS 2) (W : L → 𝕄) (y : BiSusp L) :
    suspVec (-p) W (BiSusp.flip y) = suspVec p W y := by
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
  rw [BiSusp.flip_mk, suspVec_mk, suspVec_mk, arcVec, arcVec, coe_iccFlip, coe_neg_hs,
    Real.cos_pi_sub, Real.sin_pi_sub, neg_smul, smul_neg, neg_neg]

/-- **The flip `[σ, t] ↦ [σ, π − t]` is a lifted HS-isomorphism** `𝔢(L) ≅ 𝔢(L⁻)` (the lifts of
the developing data of `L` and of `L⁻ = GX.GammaLinkCircle.antipode L`): it reads as the identity
on the lifts, the lifted form of `GX.GammaLinkCircle.DevData.isIso_flip`. -/
theorem GammaLinkCircle.DevData.isLiftedIso_flip (Δ : C.DevData) :
    Δ.liftedSusp.IsLiftedIso Δ.antipode.liftedSusp
      (BiSusp.flip (S := L)).toOpenPartialHomeomorph := by
  refine ⟨fun x _ => BiSusp.flip_mem_poles_iff x, fun x _ _ a ha hxa b hb hxb => ?_⟩
  obtain ⟨c', W', hW', hl', rfl⟩ := hb
  have hW'' : IsConeLift (c'.trans (linkNeg C.pt).symm.toOpenPartialHomeomorph) W' :=
    isConeLift_negPt hW'
  have hb' : liftedConeChart _ W' hW'' ∈ Δ.liftedAtlas :=
    ⟨_, W', hW'', Δ.isLiftOf_of_antipode hl', rfl⟩
  obtain ⟨q, hq, hqx⟩ := hxb
  have hxq : x = BiSusp.mk' (flipFun q) := by
    rw [← BiSusp.flipMap_mk', ← BiSusp.flipMap_flipMap x]
    exact congrArg BiSusp.flipMap hqx.symm
  have hx'' : x ∈ (liftedConeChart _ W' hW'').chart.source :=
    ⟨flipFun q, BiSusp.flipFun_mem_regSet (U := (c'.trans _).source) ⟨⟨hq.1, trivial⟩, hq.2⟩,
      hxq.symm⟩
  obtain ⟨g, hg⟩ := Δ.liftedAtlas_compatible ha hb' ⟨hxa, hx''⟩
  refine ⟨g, ?_⟩
  filter_upwards [hg] with y hy
  rw [← hy]
  exact suspVec_negPt_flip C.pt W' y

/-- **A singular-line point with link `𝔢(L)` is a singular-line point with link `𝔢(L⁻)`**: compose
with the suspension of the flip (`suspCongr`), which fixes the vertex. -/
theorem SingularChartStructure.IsSingLinePointVia.antipode {κ : ℝ} {M : Type*}
    [TopologicalSpace M] {A : SingularKStructure κ M} {x : M} {Δ : C.DevData}
    (h : A.IsSingLinePointVia x Δ) : A.IsSingLinePointVia x Δ.antipode := by
  obtain ⟨φ, hx, hO, hφ⟩ := h
  have hF := Δ.isLiftedIso_flip.kSusp_isIso_congr κ
  refine ⟨φ.trans (suspCongr (BiSusp.flip (S := L))).toOpenPartialHomeomorph, ?_, ?_,
    hφ.trans hF⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx, trivial⟩
  · obtain ⟨q, hq⟩ := Susp.mk_surjective (φ x)
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hq]
    rw [← hq] at hO
    exact Susp.mk_mem_O.2 (Susp.mk_mem_O.1 hO)

/-- At a time-like `p`, the antipode changes the type (future ↔ past). -/
theorem GammaLinkCircle.linkType_antipode_ne (C : GammaLinkCircle L)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) : C.antipode.linkType ≠ C.linkType := by
  rw [C.linkType_antipode]
  have hreg : HS.region C.pt = .hypPlus ∨ HS.region C.pt = .hypMinus := by
    unfold HS.region
    rw [if_neg (not_lt.2 hp.le), if_pos hp]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have ht := C.hasType_linkType
  generalize C.linkType = t at ht ⊢
  obtain ⟨θ, -, E, D, f, -, hP⟩ := ht
  rcases t with ⟨_ | _, a⟩ | _ | _ | _ | (_ | _) | (_ | _) | ⟨_ | _, k⟩ | ⟨_ | _, _ | _, k⟩ | k <;>
    first
    | (simp [LinkType.antipode]; done)
    | (exfalso
       obtain ⟨h1, -⟩ := hP
       rcases hreg with h | h <;> rw [h] at h1 <;> exact absurd h1 (by decide))
    | (exfalso
       obtain ⟨h1, h2, -⟩ := hP
       rcases hreg with h | h <;> rw [h] at h1 h2 <;> simp at h1 h2)

end Flip

/-! ## 3. The rays over the singular points of `Σ` (l.988–989) -/

section Rays

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}
  {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S}

/-- **Isomorphisms carry singular-line points**: if `φ` is an isomorphism of `A` into `A'` and
`φ x` is a singular-line point of `A'` with link `𝔢(L)`, so is `x` in `A`. -/
theorem SingularChartStructure.IsIso.isSingLinePointVia_of {N : Type*} [TopologicalSpace N]
    {A' : SingularKStructure κ N} {φ : OpenPartialHomeomorph M N} (hφ : A.IsIso A' φ) {x : M}
    (hx : x ∈ φ.source) {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
    (h : A'.IsSingLinePointVia (φ x) Δ) : A.IsSingLinePointVia x Δ := by
  obtain ⟨ψ, hψx, hO, hψ⟩ := h
  refine ⟨φ.trans ψ, ?_, hO, hφ.trans hψ⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨hx, hψx⟩

/-- **l.988–989, in `e(Σ)`**: let `p̄ ∈ 𝒮` be a singular point of `Σ`, with a lifted
HS-isomorphism `φ` of a neighbourhood of `p̄` onto an open subset of `𝔢(L)` (the circle `L` defining
`p̄`). Then every point `[p̄, r]`, `r > 0`, of the ray over `p̄` in `e(Σ)` is a singular-line point
with link `𝔢(L)`: `susp*(φ)` sends it onto the singular line of `e(𝔢(L))`, where the centring
translation moves it to the vertex. -/
theorem LiftedSingularHSStructure.isSingLinePointVia_ray (κ : ℝ) {σ : S} (hσ : σ ∈ B.sing)
    {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
    {φ : OpenPartialHomeomorph S (BiSusp L)} (hσφ : σ ∈ φ.source)
    (hφ : B.IsLiftedIso Δ.liftedSusp φ) {r : ℝ≥0} (hr : 0 < r) :
    (B.kSuspStructure κ).IsSingLinePointVia (Susp.mk (σ, r)) Δ :=
  (hφ.kSusp_isIso κ).isSingLinePointVia ⟨(σ, r), ⟨hσφ, hr⟩, rfl⟩
    ((B.mk_mem_kSuspSing_iff (q := (σ, r)) hr).2 hσ)

/-- **Every singular point of `e(Σ)` off the vertex is a singular-line point** (`Σ` a lifted
singular HS-surface): it lies on the ray over some `p̄ ∈ 𝒮`, and its link is `𝔢(L)` for the circle
`L` of the local model of `Σ` at `p̄`. -/
theorem LiftedSingularHSStructure.isSingLinePoint_of_notMem_O (κ : ℝ)
    (hB : IsLiftedSingularHSSurface S B) {z : Susp S} (hz : z ∈ (B.kSuspStructure κ).sing)
    (hzO : z ∉ (Susp.O : Set (Susp S))) :
    ∃ (σ : S) (r : ℝ≥0), σ ∈ B.sing ∧ 0 < r ∧ z = Susp.mk (σ, r) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
        (φ : OpenPartialHomeomorph S (BiSusp L)), σ ∈ φ.source ∧ B.IsLiftedIso Δ.liftedSusp φ ∧
        (B.kSuspStructure κ).IsSingLinePointVia z Δ := by
  rcases hz with h0 | ⟨q, ⟨hq, -⟩, rfl⟩
  · exact absurd h0 hzO
  have hr : 0 < q.2 := pos_iff_ne_zero.2 fun h => hzO (Susp.mk_mem_O.2 h)
  obtain ⟨L, _, C, Δ, φ, hσφ, hφ⟩ := hB.2.2 q.1 hq
  exact ⟨q.1, q.2, hq, hr, rfl, L, inferInstance, C, Δ, φ, hσφ, hφ,
    B.isSingLinePointVia_ray κ hq hσφ hφ hr⟩

/-- **In a local model, a singular point off the vertex is a singular-line point**: if `φ` is an
isomorphism of `A` into `e(Σ)` (`Σ` a lifted singular HS-surface), every singular `y ∈ φ.source`
with `φ y` not the vertex is a singular-line point of `A`, with the link of the ray of `φ y`. -/
theorem SingularChartStructure.IsIso.isSingLinePoint_of_notMem_O (hB : IsLiftedSingularHSSurface S B)
    {φ : OpenPartialHomeomorph M (Susp S)} (hφ : A.IsIso (B.kSuspStructure κ) φ) {y : M}
    (hy : y ∈ φ.source) (hys : y ∈ A.sing) (hO : φ y ∉ (Susp.O : Set (Susp S))) :
    A.IsSingLinePoint y := by
  obtain ⟨-, -, -, -, -, L, _, C, Δ, -, -, -, hv⟩ :=
    B.isSingLinePoint_of_notMem_O κ hB ((hφ.1 y hy).2 hys) hO
  exact ⟨hys, L, inferInstance, C, Δ, hφ.isSingLinePointVia_of hy hv⟩

end Rays

/-! ## 4. The interactions form a discrete closed subset (l.992) -/

section Discrete

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}

/-- **An interaction is sent to the vertex by every local model**: if `φ` is an isomorphism of a
neighbourhood of an interaction `x` into `e(Σ)`, then `φ x` is the vertex (off the vertex, every
singular point of `e(Σ)` is on a singular line). -/
theorem SingularChartStructure.IsInteraction.map_mem_O {S : Type*} [TopologicalSpace S]
    {B : LiftedSingularHSStructure S} (hB : IsLiftedSingularHSSurface S B)
    {φ : OpenPartialHomeomorph M (Susp S)} (hφ : A.IsIso (B.kSuspStructure κ) φ) {x : M}
    (hx : A.IsInteraction x) (hxφ : x ∈ φ.source) : φ x ∈ (Susp.O : Set (Susp S)) := by
  rw [SingularChartStructure.isInteraction_iff] at hx
  by_contra hO
  exact hx.2 (hφ.isSingLinePoint_of_notMem_O hB hxφ hx.1 hO)

/-- **Interactions are locally at most one** (l.992, the discreteness, in its locally finite
form): every point of a singular κ-spacetime has a neighbourhood containing at most one
interaction. In a local model `e(Σ)`, all interactions go to the vertex. -/
theorem IsSingularKSpacetime.exists_nhds_subsingleton (hM : IsSingularKSpacetime κ M A) (x : M) :
    ∃ U ∈ 𝓝 x, ({y | A.IsInteraction y} ∩ U).Subsingleton := by
  by_cases hxs : x ∈ A.sing
  · obtain ⟨S, _, B, hB, φ, hxφ, hφ⟩ := hM.2 x hxs
    refine ⟨φ.source, φ.open_source.mem_nhds hxφ, ?_⟩
    rintro y ⟨hy, hyφ⟩ z ⟨hz, hzφ⟩
    exact φ.injOn hyφ hzφ (Susp.eq_of_mem_O (hy.map_mem_O hB hφ hyφ) (hz.map_mem_O hB hφ hzφ))
  · refine ⟨A.singᶜ, A.isOpen_compl_sing.mem_nhds hxs, ?_⟩
    rintro y ⟨hy, hyc⟩
    exact absurd hy.1 hyc

/-- **l.992: the interactions of a singular κ-spacetime form a discrete closed subset**: closed
(`GX.SingularChartStructure.isClosed_setOf_isInteraction`) and discrete (`IsDiscrete`, i.e. the
subspace topology is discrete), every `κ` (AdS at `κ = −1`). -/
theorem IsSingularKSpacetime.isDiscrete_isClosed_interactions (hM : IsSingularKSpacetime κ M A) :
    IsDiscrete {y | A.IsInteraction y} ∧ IsClosed {y | A.IsInteraction y} := by
  refine ⟨isDiscrete_iff_nhdsNE.2 fun x hx => ?_, A.isClosed_setOf_isInteraction⟩
  obtain ⟨U, hU, hsub⟩ := hM.exists_nhds_subsingleton x
  rw [inf_principal_eq_bot, ← eventually_mem_set, eventually_nhdsWithin_iff]
  filter_upwards [hU] with y hyU hyx hy
  exact hyx (hsub ⟨hy, hyU⟩ ⟨hx, mem_of_mem_nhds hU⟩)

/-- The same, as `DiscreteTopology` of the subtype. -/
theorem IsSingularKSpacetime.discreteTopology_interactions (hM : IsSingularKSpacetime κ M A) :
    DiscreteTopology {y | A.IsInteraction y} :=
  isDiscrete_iff_discreteTopology.1 hM.isDiscrete_isClosed_interactions.1

end Discrete

/-! ## 5. Near an interaction, the singular set is a union of singular lines of constant link (l.992–994) -/

section NearInteraction

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}

/-- **A segment of the ray over `p̄ ∈ 𝒮` through a point of a local model is a singular line of
constant link**: if `φ` is an isomorphism of `A` into `e(Σ)` and `φ y = [p̄, r]`, `r > 0`,
`p̄ ∈ 𝒮`, there is a connected set `ℓ ∋ y` of singular points, `ℓ ⊆ φ.source` sent off the vertex,
every point of which is a singular-line point with the same link `𝔢(L)`. -/
theorem SingularChartStructure.IsIso.exists_singularLine_ray {S : Type*} [TopologicalSpace S]
    {B : LiftedSingularHSStructure S} {φ : OpenPartialHomeomorph M (Susp S)}
    (hφ : A.IsIso (B.kSuspStructure κ) φ) {σ : S} (hσ : σ ∈ B.sing)
    {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
    {ψ : OpenPartialHomeomorph S (BiSusp L)} (hσψ : σ ∈ ψ.source)
    (hψ : B.IsLiftedIso Δ.liftedSusp ψ) {y : M} (hy : y ∈ φ.source) {r : ℝ≥0} (hr : 0 < r)
    (hyr : φ y = Susp.mk (σ, r)) :
    ∃ ℓ ⊆ φ.source, y ∈ ℓ ∧ A.IsSingularLine ℓ ∧ (∀ z ∈ ℓ, φ z ∉ (Susp.O : Set (Susp S))) ∧
      ∀ z ∈ ℓ, A.IsSingLinePointVia z Δ := by
  set γ : ℝ≥0 → Susp S := fun s => Susp.mk (σ, s) with hγ
  have hγc : Continuous γ := Susp.continuous_mk.comp (continuous_const.prodMk continuous_id)
  have hT : γ ⁻¹' φ.target ∩ Ioi 0 ∈ 𝓝 r :=
    inter_mem (hγc.continuousAt.preimage_mem_nhds
      (φ.open_target.mem_nhds (by rw [show γ r = φ y from hyr.symm]; exact φ.map_source hy)))
      (Ioi_mem_nhds hr)
  obtain ⟨l, u, hlu, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, hr⟩ ⟨r + 1, by
    exact lt_add_of_pos_right r one_pos⟩).1 hT
  set ℓ := (fun s => φ.symm (γ s)) '' Ioo l u with hℓ
  have hmem : ∀ s ∈ Ioo l u, φ.symm (γ s) ∈ φ.source ∧ φ (φ.symm (γ s)) = γ s ∧ 0 < s :=
    fun s hs => ⟨φ.map_target (hsub hs).1, φ.right_inv (hsub hs).1, (hsub hs).2⟩
  have hsing : ∀ s ∈ Ioo l u, φ.symm (γ s) ∈ A.sing := fun s hs => by
    obtain ⟨h1, h2, h3⟩ := hmem s hs
    refine (hφ.1 _ h1).1 ?_
    rw [h2]
    exact (B.mk_mem_kSuspSing_iff (q := (σ, s)) h3).2 hσ
  have hvia : ∀ s ∈ Ioo l u, A.IsSingLinePointVia (φ.symm (γ s)) Δ := fun s hs => by
    obtain ⟨h1, h2, h3⟩ := hmem s hs
    refine hφ.isSingLinePointVia_of h1 ?_
    rw [h2]
    exact B.isSingLinePointVia_ray κ hσ hσψ hψ h3
  have hyℓ : y ∈ ℓ := ⟨r, hlu, by
    show φ.symm (Susp.mk (σ, r)) = y
    rw [← hyr, φ.left_inv hy]⟩
  refine ⟨ℓ, ?_, hyℓ, ⟨⟨⟨y, hyℓ⟩, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (hmem s hs).1
  · refine isPreconnected_Ioo.image _ ?_
    refine (φ.continuousOn_symm.comp hγc.continuousOn fun s hs => (hsub hs).1)
  · rintro _ ⟨s, hs, rfl⟩
    exact hsing s hs
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨hsing s hs, L, inferInstance, C, Δ, hvia s hs⟩
  · rintro _ ⟨s, hs, rfl⟩
    rw [(hmem s hs).2.1]
    exact fun h => ne_of_gt (hmem s hs).2.2 (Susp.mk_mem_O.1 h)
  · rintro _ ⟨s, hs, rfl⟩
    exact hvia s hs

/-- **l.992–994: in the neighbourhood of an interaction, with the interaction removed, the
singular set is a union of singular lines, along which the singularity type is constant.** For an
interaction `x` of a singular κ-spacetime there is an open `U ∋ x` containing no other interaction,
and every singular `y ∈ U ∖ {x}` lies on a singular line `ℓ ⊆ U ∖ {x}` all of whose points are
singular-line points with one and the same link `𝔢(L)` (the circle `L` of the singular point
`p̄` of `Σ_x` whose ray carries `y`). -/
theorem IsSingularKSpacetime.exists_nhds_interaction (hM : IsSingularKSpacetime κ M A) {x : M}
    (hx : A.IsInteraction x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ (∀ y ∈ U, A.IsInteraction y → y = x) ∧
      ∀ y ∈ U, y ∈ A.sing → y ≠ x → ∃ ℓ ⊆ U \ {x}, y ∈ ℓ ∧ A.IsSingularLine ℓ ∧
        ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
          ∀ z ∈ ℓ, A.IsSingLinePointVia z Δ := by
  obtain ⟨S, _, B, hB, φ, hxφ, hφ⟩ := hM.2 x hx.1
  have hxO := hx.map_mem_O hB hφ hxφ
  refine ⟨φ.source, φ.open_source, hxφ, fun y hy hyi => φ.injOn hy hxφ
    (Susp.eq_of_mem_O (hyi.map_mem_O hB hφ hy) hxO), fun y hy hys hyx => ?_⟩
  have hyO : φ y ∉ (Susp.O : Set (Susp S)) := fun h =>
    hyx (φ.injOn hy hxφ (Susp.eq_of_mem_O h hxO))
  obtain ⟨σ, r, hσ, hr, hyr, L, _, C, Δ, ψ, hσψ, hψ, -⟩ :=
    B.isSingLinePoint_of_notMem_O κ hB ((hφ.1 y hy).2 hys) hyO
  obtain ⟨ℓ, hℓφ, hyℓ, hℓ, hℓO, hℓv⟩ := hφ.exists_singularLine_ray hσ hσψ hψ hy hr hyr
  refine ⟨ℓ, fun z hz => ⟨hℓφ hz, fun hzx => hℓO z hz ?_⟩, hyℓ, hℓ, L, inferInstance, C, Δ, hℓv⟩
  rw [mem_singleton_iff.1 hzx]
  exact hxO

end NearInteraction

/-! ## 6. The type of a singular line (l.983–986) -/

section LineType

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}

/-- **The degree of a line type** (l.985, « it has a degree »): `k` for the space-like, light-like
and trivial-holonomy lines of degree `k`, `0` otherwise. -/
def LineType.degree : LineType → ℤ
  | .spacelike k => k
  | .lightlike k => k
  | .trivialHolonomy k => k
  | _ => 0

/-- The degree of a link type is that of its line type. -/
theorem LinkType.degree_toLine (t : LinkType) : t.toLine.degree = t.degree := by
  rcases t with ⟨_ | _, a⟩ | _ | _ | _ | (_ | _) | (_ | _) | ⟨_ | _, k⟩ | ⟨_ | _, _ | _, k⟩ | k <;>
    rfl

/-- **`x` is a singular-line point of line type `t`**: some link `𝔢(L)` of `x` (in the sense of
`IsSingLinePointVia`) has a circle `L` of line type `t` (`GX.LinkType.toLine`, the type of record of
singular lines, which does not depend on the apex: `GX.LinkType.toLine_antipode`). -/
def SingularChartStructure.HasLineType (A : SingularKStructure κ M) (x : M) (t : LineType) :
    Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
    A.IsSingLinePointVia x Δ ∧ C.linkType.toLine = t

/-- **The printed type is defined only up to the antipode** (l.983–984 against `bbsrem:p_p`): a
singular-line point with link `𝔢(L)` also has link `𝔢(L⁻)`, whose circle has the antipodal type;
the line type `toLine` is the same for both. -/
theorem SingularChartStructure.IsSingLinePointVia.linkType_antipode {x : M} {L : Type}
    [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} (h : A.IsSingLinePointVia x Δ) :
    A.IsSingLinePointVia x Δ.antipode ∧ C.antipode.linkType = C.linkType.antipode ∧
      C.antipode.linkType.toLine = C.linkType.toLine :=
  ⟨h.antipode, C.linkType_antipode, C.linkType_antipode_toLine⟩

/-- **The line type propagates to the nearby singular points** (l.979–982): if `x` has line type
`t`, so does every singular point near `x`. -/
theorem SingularChartStructure.HasLineType.eventually {x : M} {t : LineType}
    (h : A.HasLineType x t) : ∀ᶠ y in 𝓝 x, y ∈ A.sing → A.HasLineType y t := by
  obtain ⟨L, _, C, Δ, hv, ht⟩ := h
  filter_upwards [hv.eventually] with y hy hys
  exact ⟨L, inferInstance, C, Δ, hy hys, ht⟩

/-- Every singular-line point has a line type. -/
theorem SingularChartStructure.IsSingLinePoint.exists_hasLineType {x : M}
    (h : A.IsSingLinePoint x) : ∃ t, A.HasLineType x t := by
  obtain ⟨-, L, _, C, Δ, hv⟩ := h
  exact ⟨_, L, inferInstance, C, Δ, hv, rfl⟩

/-- **l.983–986, the reduction: the type is constant along a singular line once it is well defined
at its points.** If at every point of a singular line `ℓ` all links have the same line type, then
all points of `ℓ` have the same line type: the points of a given type form an open part of `ℓ`
(`HasLineType.eventually`), and `ℓ` is connected. -/
theorem SingularChartStructure.IsSingularLine.hasLineType_of_unique {ℓ : Set M}
    (hℓ : A.IsSingularLine ℓ)
    (hwd : ∀ x ∈ ℓ, ∀ t t', A.HasLineType x t → A.HasLineType x t' → t = t')
    {x y : M} (hx : x ∈ ℓ) (hy : y ∈ ℓ) {t : LineType} (ht : A.HasLineType x t) :
    A.HasLineType y t := by
  set u : Set M := {z | ∀ᶠ w in 𝓝 z, w ∈ A.sing → A.HasLineType w t} with hu
  set v : Set M := {z | ∃ t', t' ≠ t ∧ ∀ᶠ w in 𝓝 z, w ∈ A.sing → A.HasLineType w t'} with hv
  have hou : IsOpen u := isOpen_setOf_eventually_nhds
  have hov : IsOpen v := isOpen_iff_mem_nhds.2 fun z ⟨t', h1, h2⟩ => by
    filter_upwards [h2.eventually_nhds] with z' h
    exact ⟨t', h1, h⟩
  have hcov : ℓ ⊆ u ∪ v := fun z hz => by
    obtain ⟨t', ht'⟩ := (hℓ.2.2 z hz).exists_hasLineType
    by_cases e : t' = t
    · subst e
      exact Or.inl ht'.eventually
    · exact Or.inr ⟨t', e, ht'.eventually⟩
  have hmem : ∀ z ∈ ℓ, z ∈ u → A.HasLineType z t := fun z hz hzu =>
    hzu.self_of_nhds (hℓ.2.1 hz)
  by_contra hyt
  have hyv : y ∈ v := (hcov hy).resolve_left fun hyu => hyt (hmem y hy hyu)
  obtain ⟨z, hz, hzu, t', ht't, hzv⟩ :=
    hℓ.1.2 u v hou hov hcov ⟨x, hx, ht.eventually⟩ ⟨y, hy, hyv⟩
  exact ht't (hwd z hz t' t (hzv.self_of_nhds (hℓ.2.1 hz)) (hmem z hz hzu))

/-- **The type of a singular line of record (DEC-254): the antipodal class** `{t, t⁻}` of a link
type under `GX.LinkType.antipode` (an involution, `LinkType.antipode_antipode`). It keeps the cone
angle and the positive/negative flag, which `toLine` forgets. -/
def LinkType.antiClass (t : LinkType) : Set LinkType := {t, t.antipode}

theorem LinkType.antiClass_antipode (t : LinkType) : t.antipode.antiClass = t.antiClass := by
  rw [LinkType.antiClass, LinkType.antiClass, LinkType.antipode_antipode, pair_comm]

theorem LinkType.mem_antiClass_self (t : LinkType) : t ∈ t.antiClass := Or.inl rfl

/-- Two types have the same class iff they are equal or antipodal. -/
theorem LinkType.antiClass_eq_iff {t t' : LinkType} :
    t'.antiClass = t.antiClass ↔ t' = t ∨ t' = t.antipode := by
  constructor
  · intro h
    have : t' ∈ t.antiClass := h ▸ t'.mem_antiClass_self
    exact this
  · rintro (rfl | rfl)
    · rfl
    · exact t.antiClass_antipode

/-- **`toLine` factors through the antipodal class.** -/
theorem LinkType.toLine_eq_of_antiClass_eq {t t' : LinkType} (h : t'.antiClass = t.antiClass) :
    t'.toLine = t.toLine := by
  rcases LinkType.antiClass_eq_iff.1 h with rfl | rfl
  · rfl
  · exact LinkType.toLine_antipode t

/-- `toLine` as a function of the class: the line type of any member. -/
theorem LinkType.toLine_of_mem_antiClass {t t' : LinkType} (h : t' ∈ t.antiClass) :
    t'.toLine = t.toLine := by
  rcases h with rfl | h
  · rfl
  · rw [mem_singleton_iff.1 h, LinkType.toLine_antipode]

/-- **`x` is a singular-line point of class `c`** (DEC-254): some link `𝔢(L)` of `x` has
`L.linkType.antiClass = c`. -/
def SingularChartStructure.HasLineClass (A : SingularKStructure κ M) (x : M) (c : Set LinkType) :
    Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
    A.IsSingLinePointVia x Δ ∧ C.linkType.antiClass = c

/-- **Every singular-line point has a class** (sorry-free). -/
theorem SingularChartStructure.IsSingLinePoint.exists_hasLineClass {x : M}
    (h : A.IsSingLinePoint x) : ∃ c, A.HasLineClass x c := by
  obtain ⟨-, L, _, C, Δ, hv⟩ := h
  exact ⟨_, L, inferInstance, C, Δ, hv, rfl⟩

/-- The class determines the line type: a point of class `t.antiClass` has line type `t.toLine`. -/
theorem SingularChartStructure.HasLineClass.hasLineType {x : M} {t : LinkType}
    (h : A.HasLineClass x t.antiClass) : A.HasLineType x t.toLine := by
  obtain ⟨L, _, C, Δ, hv, hc⟩ := h
  exact ⟨L, inferInstance, C, Δ, hv, LinkType.toLine_eq_of_antiClass_eq hc⟩

theorem SingularChartStructure.HasLineClass.eventually {x : M} {c : Set LinkType}
    (h : A.HasLineClass x c) : ∀ᶠ y in 𝓝 x, y ∈ A.sing → A.HasLineClass y c := by
  obtain ⟨L, _, C, Δ, hv, hc⟩ := h
  filter_upwards [hv.eventually] with y hy hys
  exact ⟨L, inferInstance, C, Δ, hy hys, hc⟩

/-- **The generic reduction**: a property `P y c` of singular points, propagating to nearby
singular points, present at every point of a singular line and unique at each of them, is
constant along the line (connectedness). -/
theorem SingularChartStructure.IsSingularLine.const_of_unique {α : Type*} {ℓ : Set M}
    (hℓ : A.IsSingularLine ℓ) (P : M → α → Prop)
    (hev : ∀ x c, P x c → ∀ᶠ y in 𝓝 x, y ∈ A.sing → P y c) (hex : ∀ x ∈ ℓ, ∃ c, P x c)
    (hwd : ∀ x ∈ ℓ, ∀ c c', P x c → P x c' → c = c')
    {x y : M} (hx : x ∈ ℓ) (hy : y ∈ ℓ) {t : α} (ht : P x t) : P y t := by
  set u : Set M := {z | ∀ᶠ w in 𝓝 z, w ∈ A.sing → P w t} with hu
  set v : Set M := {z | ∃ t', t' ≠ t ∧ ∀ᶠ w in 𝓝 z, w ∈ A.sing → P w t'} with hv
  have hou : IsOpen u := isOpen_setOf_eventually_nhds
  have hov : IsOpen v := isOpen_iff_mem_nhds.2 fun z ⟨t', h1, h2⟩ => by
    filter_upwards [h2.eventually_nhds] with z' h
    exact ⟨t', h1, h⟩
  have hcov : ℓ ⊆ u ∪ v := fun z hz => by
    obtain ⟨t', ht'⟩ := hex z hz
    by_cases e : t' = t
    · subst e
      exact Or.inl (hev _ _ ht')
    · exact Or.inr ⟨t', e, hev _ _ ht'⟩
  have hmem : ∀ z ∈ ℓ, z ∈ u → P z t := fun z hz hzu => hzu.self_of_nhds (hℓ.2.1 hz)
  by_contra hyt
  have hyv : y ∈ v := (hcov hy).resolve_left fun hyu => hyt (hmem y hy hyu)
  obtain ⟨z, hz, hzu, t', ht't, hzv⟩ :=
    hℓ.1.2 u v hou hov hcov ⟨x, hx, hev _ _ ht⟩ ⟨y, hy, hyv⟩
  exact ht't (hwd z hz t' t (hzv.self_of_nhds (hℓ.2.1 hz)) (hmem z hz hzu))

/-- **l.983–986 for the type of record (DEC-254), the reduction**: on a singular line at whose
points the class is well defined, the class is constant. -/
theorem SingularChartStructure.IsSingularLine.hasLineClass_of_unique {ℓ : Set M}
    (hℓ : A.IsSingularLine ℓ)
    (hwd : ∀ x ∈ ℓ, ∀ c c', A.HasLineClass x c → A.HasLineClass x c' → c = c')
    {x y : M} (hx : x ∈ ℓ) (hy : y ∈ ℓ) {c : Set LinkType} (hc : A.HasLineClass x c) :
    A.HasLineClass y c :=
  hℓ.const_of_unique _ (fun _ _ h => h.eventually)
    (fun z hz => (hℓ.2.2 z hz).exists_hasLineClass) hwd hx hy hc

/-- **On the singular line of `e(𝔢(L))`, every point has the line type of `L`** (and so the
hypothesis of `IsSingularLine.hasLineType_of_unique` is the only open point). -/
theorem GammaLinkCircle.DevData.hasLineType_singLine {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (Δ : C.DevData) (κ : ℝ) (s : ℝ) :
    haveI : Nonempty L := C.nonempty
    (Δ.liftedSusp.kSuspStructure κ).HasLineType (singLine L s) C.linkType.toLine :=
  ⟨L, inferInstance, C, Δ, Δ.isSingLinePointVia_singLine κ s, rfl⟩

end LineType

/-! ## 7. Instances -/

section Instances

/-- **Instance (1): the printed type is not well defined.** At `κ` arbitrary, an elliptic `L` (`p`
the pole, time-like, cone angle `π`) and developing data `Δ`: the vertex of `e(𝔢(L))` (and every
point of its singular line) is a singular-line point with link `𝔢(L)` and with link `𝔢(L⁻)`, and
the two circles have different types (`timelike true π`, `timelike false π`: future and past), but
the same line type. -/
theorem exists_singLine_two_linkTypes (κ : ℝ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (_ : Nonempty L), Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧
      IsSingularKSpacetime κ (Susp (BiSusp L)) (Δ.liftedSusp.kSuspStructure κ) ∧
      ∀ s, (Δ.liftedSusp.kSuspStructure κ).IsSingLinePointVia (singLine L s) Δ ∧
        (Δ.liftedSusp.kSuspStructure κ).IsSingLinePointVia (singLine L s) Δ.antipode ∧
        C.antipode.linkType ≠ C.linkType ∧ C.antipode.linkType.toLine = C.linkType.toLine := by
  obtain ⟨L, _, C, hp, -⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI : Nonempty L := C.nonempty
  have hp' : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hp ▸ minkQ_pole_neg
  refine ⟨L, inferInstance, C, Δ, inferInstance, hp', Δ.isSingularKSpacetime κ, fun s => ?_⟩
  have hv := Δ.isSingLinePointVia_singLine κ s
  exact ⟨hv, hv.antipode, C.linkType_antipode_ne hp', C.linkType_antipode_toLine⟩

/-- **Instance (1′), light-like: the antipode exchanges cuspidal and extreme BTZ-like.** At a
singular-line point with link `𝔢(L)`, `L` cuspidal (future or past), the link `𝔢(L⁻)` is extreme
BTZ-like of the other time direction: a different type, the same class and line type. -/
theorem SingularChartStructure.IsSingLinePointVia.cuspidal_antipode {κ : ℝ} {M : Type*}
    [TopologicalSpace M] {A : SingularKStructure κ M} {x : M} {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} {Δ : C.DevData} (h : A.IsSingLinePointVia x Δ) {b : Bool}
    (hb : C.linkType = .cuspidal b) :
    A.IsSingLinePointVia x Δ.antipode ∧ C.antipode.linkType = .extremeBTZ (!b) ∧
      C.antipode.linkType ≠ C.linkType ∧
      C.antipode.linkType.antiClass = C.linkType.antiClass := by
  refine ⟨h.antipode, ?_, ?_, ?_⟩
  · rw [C.linkType_antipode, hb]; cases b <;> rfl
  · rw [C.linkType_antipode, hb]; cases b <;> decide
  · rw [C.linkType_antipode, LinkType.antiClass_antipode]

/-- **Instance (2): the ray theorem's hypotheses** on `Σ = 𝔢(L)` itself (its own local model at
`p̄`, `φ = id`): every point `[p̄, r]`, `r > 0`, is a singular-line point with link `𝔢(L)`. -/
theorem GammaLinkCircle.DevData.isSingLinePointVia_ray_north {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (Δ : C.DevData) (κ : ℝ) {r : ℝ≥0} (hr : 0 < r) :
    haveI : Nonempty L := C.nonempty
    IsLiftedSingularHSSurface (BiSusp L) Δ.liftedSusp ∧
      BiSusp.north L ∈ Δ.liftedSusp.sing ∧
      (Δ.liftedSusp.kSuspStructure κ).IsSingLinePointVia (Susp.mk (BiSusp.north L, r)) Δ := by
  haveI : Nonempty L := C.nonempty
  have hN : BiSusp.north L ∈ Δ.liftedSusp.sing := Or.inl (by rw [BiSusp.north, BiSusp.ht_mk])
  exact ⟨Δ.isLiftedSingularHSSurface, hN, Δ.liftedSusp.isSingLinePointVia_ray κ hN (φ := OpenPartialHomeomorph.refl _) trivial
    Δ.liftedSusp.isLiftedIso_refl hr⟩

/-- **Instance (3): a singular κ-spacetime with an interaction**, to which the discreteness and the
neighbourhood theorems apply: the cone `e(HS²)` with `𝓛 = {p̄}` (`GX.isInteraction_hs2_vertex`);
its set of interactions is the vertex, nonempty, discrete and closed. -/
theorem exists_interaction_discrete (κ : ℝ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S),
      IsSingularKSpacetime κ (Susp S) (B.kSuspStructure κ) ∧
      {y | (B.kSuspStructure κ).IsInteraction y} = Susp.O ∧ (Susp.O : Set (Susp S)).Nonempty ∧
      IsDiscrete {y | (B.kSuspStructure κ).IsInteraction y} ∧
      IsClosed {y | (B.kSuspStructure κ).IsInteraction y} := by
  have hM := (isInteraction_hs2_vertex κ (x := Susp.mk (HS.pole 2, 0)) rfl).1
  have hset : {y | (LiftedSingularHSStructure.hs2.kSuspStructure κ).IsInteraction y} =
      (Susp.O : Set (Susp (HS 2))) := by
    ext y
    refine ⟨fun hy => ?_, fun hy => (isInteraction_hs2_vertex κ hy).2⟩
    obtain ⟨-, -, hsing⟩ := isSingularKSpacetimeCentred_hs2 κ
    have := hy.1
    rwa [hsing] at this
  exact ⟨HS 2, inferInstance, LiftedSingularHSStructure.hs2, hM, hset, ⟨Susp.mk (HS.pole 2, 0), Susp.mk_mem_O.2 rfl⟩,
    hM.isDiscrete_isClosed_interactions.1, hM.isDiscrete_isClosed_interactions.2⟩

end Instances

end GX
