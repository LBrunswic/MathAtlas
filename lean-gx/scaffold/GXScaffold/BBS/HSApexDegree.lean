import GXScaffold.BBS.HSClassification
import GXScaffold.BBS.HSRemarkReadings

/-!
# BBS `bbsdef:Hcausal`, the apex degree: an HS-isomorphism of a neighbourhood of an apex of `𝔢(L)` onto a neighbourhood of the apex `p̄′` of `𝔢(L′)` reads as one `G ∈ SO₀(1,2)` with `G p = p′`, and the links have the same degree

Target `T-bbs-hcausal-apex-degree` (`roadmap/roadmap.toml`; BBS layer L2 in lean-gx).
`papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`. Imports `GXScaffold.BBS.HSClassification`
(the types of `(Γ_p, ℓ(p))`-circles) and `GXScaffold.BBS.HSRemarkReadings` (moved-`p`
isomorphisms), both sorry-free. Used by `GXScaffold.BBS.HSCausal` to close the degree half of
`bbsdef:Hcausal`'s « in other words » for singular lines.

* `bbsdef:Hcausal` — `colI_v1.tex:1114` — the degree half (supporting, unmarked here; the row is
  `GXScaffold.BBS.HSCausal`'s): `GX.GammaLinkCircle.DevData.degree_eq_of_isApexLink`, every link
  at `p̄` of an apex of `𝔢(L)` of degree `≥ 1` has the degree of `L` (that of its antipodal circle
  at `−p̄`, the same, `GX.LinkType.degree_antipode`).

> A singular HS-surface is causal if it admits no singularity of degree $\geq 4$ and no CCC.
> A singular line is causal if the suspension $\mathfrak{e}(L)$ of the associated
> $(\Gamma_p, \ell(p))$-circle $L$ is causal. (l.1115–1117)
>
> We invite the reader to convince himself that the $\R\PP^1$-structure and the additional data
> of $i^\pm(L)$ determine the $(\Gamma_p, \ell(p))$-structure on the link, hence the HS-singular
> point up to HS-isomorphism. (l.850–852)

## Main declarations (all proved, 0 `sorry`)

* **HS-isomorphisms** compose and invert: `GX.SingularHSStructure.IsIso.trans`, `…IsIso.symm`.
* **The degree of a type**, `GX.LinkType.degree` (`k` for the space-like, light-like and
  trivial-holonomy types, `0` otherwise), kept by the antipode (`GX.LinkType.degree_antipode`);
  read on any oriented lifted developing pair (`GX.GammaLinkCircle.IsLiftedDev.linkType_degree`,
  `…IsLiftedDev.exists_of_one_le_degree`).
* **Lifted developing pairs along given developing data**: `GX.GammaLinkCircle.DevData.exists_lift`
  (a lift `D` of `Δ.d` through `linkCover` with a lifted holonomy) and
  `GX.GammaLinkCircle.DevData.isLiftedDev_or` (it is a lifted pair along `E` or along `E(−·)`).
* **The apex reading** `GX.GammaLinkCircle.DevData.apex_reading`: an HS-isomorphism `φ` from a
  neighbourhood of `p̄` in `𝔢(L)` with `φ(p̄) = p̄′`, when the developing map of `L′` is onto
  `ℝP̃¹` (degree `≠ 0`), reads on the punctured cone `L̃ × ]0, δ[` as one `G ∈ SO₀(1,2)`
  (`[cos t′ p′ + sin t′ w′(s′)] = G · [cos t p + sin t w(s)]`), `G p = p′`, and sends the radial
  segment over `s` to the one over `Σ(s)`, `Σ(s + 1) = Σ(s) + m`, with
  `d′(Σ(s)) = [G](d(s))`. The punctured cone is lifted to the covering
  (`GX.GammaLinkCircle.DevData.exists_lift_sheet`), the local readings are unique by rigidity and
  glue on the connected sheet; `G p = p′` because a radial segment developed by `G` ends at `G p`,
  while the lifted segment of `𝔢(L′)` stays over a compact set of `L̃′` (its direction cannot turn,
  `D′` being onto) and so ends at `p′`.
* **The degree**: `GX.GammaLinkCircle.DevData.le_degree_of_isIso_north` (`D′ ∘ Σ` is a lifted
  pair of `L` with holonomy `f′ʲ`, `j ≥ 1`), `…degree_eq_of_isIso_north` (applied to `φ⁻¹`), and
  `…degree_eq_of_isApexLink` (the apex `−p̄` through the flip, HSAntipodal); for any singular
  HS-surface, two links at `p̄` of one point, one of degree `≥ 1`, have the same degree
  (`GX.SingularHSStructure.IsApexLink.degree_eq`).
* **Non-vacuity**: `GX.exists_isApexLink_south_degree_four` (a degree-`4` circle, the link at `−p̄`
  through the flip).
* The regular part `GX.BiSusp.regHomeo` (`S × ]0, π[ ≃ₜ BiSusp S ∖ {±p̄}`), moved here from
  `GXScaffold.BBS.HSCausal`, names unchanged.

## Hypothesis checklist

| BBS | here |
|---|---|
| « singularity of degree `≥ 4` » (l.1116), « every link » | ✓ every link at `p̄` of degree `≥ 1` has the degree of `L` (OQ-139 (c), DEC-231: « some link » is of record; this gives « every link » too) |
| « determine the HS-singular point up to HS-isomorphism » (l.850–852) | ⚠ the converse direction, in degree `≠ 0`: an HS-isomorphism of the singularities reads as one `G` with `G p = p′` and matches the developing maps of the links (`apex_reading`); the degree is invariant; a homeomorphism of the links (`IsIsoVia`) is not built |

## SCOPE (disclosed)

* **(a)** The apex reading needs the developing map of `L′` onto `ℝP̃¹` (degree `≠ 0`); in degree
  `0` the lifted radial segment may leave every compact set of `L̃′`, and `G p = p′` is not proved.
  The degree statements need only one of the two links of degree `≥ 1`.
* **(b)** The map `Σ` descends to a map `L → L′` of topological degree `m`; that `m = ±1` (it is a
  homeomorphism, so that the links are isomorphic through the move `G`, `IsIsoVia`) is not
  formalized; the degree equality is obtained instead from `φ` and `φ⁻¹`.
* **(c)** Readings carried: `𝔢(L)` for given developing data (HSSuspension SCOPE (b)), HS-isomorphisms
  `SingularHSStructure.IsIso` (OQ-126), links at `p̄` (`IsApexLink`, HSPositive SCOPE (d)).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `ca2ad78`
through `GX.BBS.IPm`.
-/

noncomputable section

open Set Filter Topology

namespace GX

set_option linter.unusedSectionVars false

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. HS-isomorphisms compose and invert -/

namespace SingularHSStructure

variable {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- **The inverse of an HS-isomorphism is an HS-isomorphism.** -/
theorem IsIso.symm {A : SingularHSStructure M} {B : SingularHSStructure N}
    {φ : OpenPartialHomeomorph M N} (h : A.IsIso B φ) : B.IsIso A φ.symm := by
  refine ⟨fun y hy => ?_, fun y hy hyB e he hye e' he' hye' => ?_⟩
  · have hx : φ.symm y ∈ φ.source := φ.map_target hy
    rw [← h.1 _ hx, φ.right_inv hy]
  · have hx : φ.symm y ∈ φ.source := φ.map_target hy
    have hxA : φ.symm y ∉ A.sing := by rw [← h.1 _ hx, φ.right_inv hy]; exact hyB
    obtain ⟨g, hg⟩ := h.2 _ hx hxA e' he' hye' e he (by rw [φ.right_inv hy]; exact hye)
    refine ⟨g⁻¹, ?_⟩
    have ht : Tendsto φ.symm (𝓝 y) (𝓝 (φ.symm y)) := φ.continuousAt_symm hy
    filter_upwards [ht.eventually hg, φ.open_target.mem_nhds hy] with y' h1 h2
    rw [φ.right_inv h2] at h1
    rw [h1, inv_smul_smul]

/-- **HS-isomorphisms compose.** -/
theorem IsIso.trans {A : SingularHSStructure M} {B : SingularHSStructure N}
    {D : SingularHSStructure P} {φ : OpenPartialHomeomorph M N} {ψ : OpenPartialHomeomorph N P}
    (h₁ : A.IsIso B φ) (h₂ : B.IsIso D ψ) : A.IsIso D (φ.trans ψ) := by
  refine ⟨fun x hx => ?_, fun x hx hxA e he hxe e'' he'' hxe'' => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source] at hx
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, h₂.1 _ hx.2, h₁.1 _ hx.1]
  · rw [OpenPartialHomeomorph.trans_source] at hx
    have hyB : φ x ∉ B.sing := by rw [h₁.1 _ hx.1]; exact hxA
    obtain ⟨e', he', hye'⟩ := B.exists_chart hyB
    obtain ⟨g₁, hg₁⟩ := h₁.2 x hx.1 hxA e he hxe e' he' hye'
    obtain ⟨g₂, hg₂⟩ := h₂.2 (φ x) hx.2 hyB e' he' hye' e'' he'' hxe''
    refine ⟨g₂ * g₁, ?_⟩
    filter_upwards [hg₁, (φ.continuousAt hx.1).eventually hg₂] with y h1 h2
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, h2, h1, mul_smul]

end SingularHSStructure

/-! ## 2. The degree of a type -/

/-- **The degree of a type**: `k` for the space-like and light-like types of degree `k` and for the
trivial holonomy `δᵏ`; `0` for the time-like types and the degree-`0` types. -/
def LinkType.degree : LinkType → ℤ
  | .spacelike _ k => k
  | .lightlike _ _ k => k
  | .trivialHolonomy k => k
  | _ => 0

/-- The antipode keeps the degree. -/
theorem LinkType.degree_antipode (t : LinkType) : t.antipode.degree = t.degree := by
  rcases t with ⟨_ | _, a⟩ | _ | _ | _ | (_ | _) | (_ | _) | ⟨_ | _, k⟩ | ⟨_ | _, _ | _, k⟩ | k <;>
    rfl

/-! ## 3. Lifted developing pairs along given developing data, and the degree they read -/

section Lifted

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- `D (s + n) = fⁿ (D s)` for a lifted holonomy `f`. -/
theorem apply_add_int_of_add_one {D : ℝ → ℝ} {f : GTilde} (hf : ∀ s, D (s + 1) = f (D s))
    (n : ℤ) (s : ℝ) : D (s + n) = (f ^ n) (D s) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show s + ((k : ℤ) + 1 : ℤ) = (s + (k : ℤ)) + 1 by push_cast; ring, hf, ih,
      add_comm (k : ℤ) 1, zpow_add, zpow_one, GTilde.coe_mul_apply]
  | pred k ih =>
    have h := hf (s + ((-(k : ℤ) - 1 : ℤ) : ℝ))
    rw [show s + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring,
      ih] at h
    rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by ring, zpow_add, zpow_neg_one, GTilde.coe_mul_apply,
      h, GTilde.inv_apply_apply]
    congr 2; push_cast; ring

/-- **A lift of the developing map of `Δ` through `linkCover`**, with its lifted holonomy. -/
theorem GammaLinkCircle.DevData.exists_lift (Δ : C.DevData) (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) :
    ∃ (D : ℝ → ℝ) (f : GTilde), Continuous D ∧ (∀ s, linkCover C.pt θ (D s) = Δ.d s) ∧
      ∀ s, D (s + 1) = f (D s) := by
  have hdc : Continuous Δ.d := Δ.dev.continuous Δ.periodic.isCoveringMap.continuous
  obtain ⟨e₀, he₀⟩ := linkCover_surjective C.pt θ (Δ.d 0)
  obtain ⟨D₀, ⟨-, hD₀⟩, -⟩ := (isCoveringMap_linkCover C.pt θ).existsUnique_continuousMap_lifts
    ⟨Δ.d, hdc⟩ 0 e₀ he₀
  have hD : ∀ s, linkCover C.pt θ (D₀ s) = Δ.d s := fun s => congrFun hD₀ s
  obtain ⟨F, hF⟩ := exists_rayLift C.pt (θ := θ) (θ' := θ) (g₀ := 1)
    (fun σ => (one_smul _ _).symm) Δ.hol
  obtain ⟨n, hn⟩ := linkCover_lift_eq C.pt (D₀.continuous.comp (continuous_add_const 1))
    ((GTilde.continuous F).comp D₀.continuous) (fun s => by
      simp only [Function.comp_apply]; rw [hD, Δ.d_add_one, hF, hD])
  refine ⟨D₀, GTilde.delta ^ (2 * n) * F, D₀.continuous, hD, fun s => ?_⟩
  have := hn s
  simp only [Function.comp_apply] at this
  rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply, this]; push_cast; ring

/-- **A lift of the developing map of `Δ` is a lifted developing pair**, along `E` or, reversed,
along `E(−·)`. -/
theorem GammaLinkCircle.DevData.isLiftedDev_or (Δ : C.DevData) {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
    {D : ℝ → ℝ} (hDc : Continuous D) (hD : ∀ s, linkCover C.pt θ (D s) = Δ.d s) {f : GTilde}
    (hf : ∀ s, D (s + 1) = f (D s)) :
    C.IsLiftedDev θ Δ.E D f ∨ C.IsLiftedDev θ (Δ.E ∘ Neg.neg) (D ∘ Neg.neg) f⁻¹ := by
  letI := C.atlas
  have hE := Δ.periodic
  have hEl := hE.isCoveringMap.isLocalHomeomorph
  have hd' : C.IsDevAlong Δ.E (linkCover C.pt θ ∘ D) := by
    have : linkCover C.pt θ ∘ D = Δ.d := funext hD
    rw [this]; exact Δ.dev
  have hdl : IsLocalHomeomorph (linkCover C.pt θ ∘ D) := by
    letI := pullbackChartedSpace (X := Link C.pt) hEl
    exact ((C.isDevAlong_iff_isGXMorphism hEl).1 hd').isLocalHomeomorph
  have hDl : IsLocalHomeomorph D := IsLocalHomeomorph.of_comp hdl
    (isCoveringMap_linkCover C.pt θ).isLocalHomeomorph hDc
  have hinj := injective_of_isOpenMap_real hDc hDl.isOpenMap
  rcases hDc.strictMono_of_inj hinj with hmono | hanti
  · exact Or.inl ⟨hE, hDc, hmono, hd', hf⟩
  · refine Or.inr ⟨⟨hE.isCoveringMap.comp_homeomorph (Homeomorph.neg ℝ),
      hE.surjective.comp neg_surjective, fun s => ?_, fun s t hst => ?_⟩,
      hDc.comp continuous_neg, hanti.comp (fun _ _ h => neg_lt_neg h),
      hd'.comp_reparam continuous_neg, fun s => ?_⟩
    · simp only [Function.comp_apply]
      rw [← hE.add_one (-(s + 1)), show -(s + 1) + 1 = -s by ring]
    · obtain ⟨m, hm⟩ := hE.fiber _ _ hst
      exact ⟨-m, by push_cast; linarith⟩
    · simp only [Function.comp_apply]
      rw [show -s = -(s + 1) + 1 by ring, hf, GTilde.inv_apply_apply]

/-- **The degree read on an oriented lifted pair** whose holonomy is `δᵏ g`, `k ≥ 1`, `g` with a
fixed point, at a non-time-like `p`: the degree of the type of `C` is `k`. -/
theorem GammaLinkCircle.IsLiftedDev.linkType_degree {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
    (hθ : IsOrientedTangent C.pt θ) {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde}
    (h : C.IsLiftedDev θ E D f) {k : ℤ} (hk : 1 ≤ k) {g : GTilde} (hg : ∃ x, g x = x)
    (hfg : f = GTilde.delta ^ k * g) (hreg : HS.region C.pt ≠ .hypPlus ∧
      HS.region C.pt ≠ .hypMinus) : C.linkType.degree = k := by
  have ht := C.hasType_linkType.pairType hθ h
  generalize C.linkType = t at ht
  rcases t with ⟨_ | _, a⟩ | _ | _ | _ | (_ | _) | (_ | _) | ⟨_ | _, k₂⟩ | ⟨b, _ | _, k₂⟩ | k₂
  · exact absurd ht.1 hreg.2
  · exact absurd ht.1 hreg.1
  all_goals first
    | exact absurd ht.2.2.1 fun hfix => GTilde.degree_clash hfix hk hfg hg
    | (obtain ⟨-, -, g₂, hg₂, -, hfg₂, -⟩ := ht
       exact (factor_eq hg hg₂ hfg hfg₂).1.symm)
    | exact (factor_eq hg ⟨0, GTilde.one_apply 0⟩ hfg (by rw [ht.2.2, mul_one]; rfl)).1.symm

/-- **A type of degree `k ≥ 1` is read on every oriented lifted pair** as a holonomy `δᵏ g`, `g`
with a fixed point, at a non-time-like `p`. -/
theorem GammaLinkCircle.IsLiftedDev.exists_of_one_le_degree {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
    (hθ : IsOrientedTangent C.pt θ) {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde}
    (h : C.IsLiftedDev θ E D f) (hk : 1 ≤ C.linkType.degree) :
    ∃ g : GTilde, (∃ x, g x = x) ∧ f = GTilde.delta ^ C.linkType.degree * g ∧
      HS.region C.pt ≠ .hypPlus ∧ HS.region C.pt ≠ .hypMinus := by
  have ht := C.hasType_linkType.pairType hθ h
  generalize C.linkType = t at ht hk
  rcases t with ⟨_ | _, a⟩ | _ | _ | _ | (_ | _) | (_ | _) | ⟨_ | _, k₂⟩ | ⟨b, _ | _, k₂⟩ | k₂
  all_goals first
    | exact absurd hk (show ¬ (1 : ℤ) ≤ 0 by norm_num)
    | (obtain ⟨hr, -, g₂, hg₂, -, hfg₂, -⟩ := ht
       exact ⟨g₂, hg₂, hfg₂, by rw [hr]; decide, by rw [hr]; decide⟩)
    | (obtain ⟨hr, -, g₂, hg₂, -, hfg₂, -⟩ := ht
       exact ⟨g₂, hg₂, hfg₂, by rw [hr]; cases b <;> decide, by rw [hr]; cases b <;> decide⟩)
    | exact ⟨1, ⟨0, GTilde.one_apply 0⟩, (show f = _ by rw [ht.2.2, mul_one]; rfl), ht.1, ht.2.1⟩

end Lifted

/-! ## 4. The regular part of `𝔢(L)`, its lifts to the covering, and the cone charts on them -/

namespace BiSusp

variable {S : Type*} [TopologicalSpace S]

/-- `mk'` on the regular set, as a map into the complement of the poles. -/
def regMap (q : regSet (univ : Set S)) : ((poles S)ᶜ : Set (BiSusp S)) :=
  ⟨mk' q.1, by rw [← image_mk'_regSet_univ]; exact ⟨q.1, q.2, rfl⟩⟩

theorem regMap_bijective : Function.Bijective (regMap (S := S)) := by
  refine ⟨fun a b h => Subtype.ext (mk'_injOn_regSet a.2 b.2 (congrArg Subtype.val h)), fun x => ?_⟩
  have hx : (x : BiSusp S) ∈ mk' '' regSet (univ : Set S) := by
    rw [image_mk'_regSet_univ]; exact x.2
  obtain ⟨q, hq, hqx⟩ := hx
  exact ⟨⟨q, hq⟩, Subtype.ext hqx⟩

theorem continuous_regMap : Continuous (regMap (S := S)) :=
  (continuous_mk'.comp continuous_subtype_val).subtype_mk _

theorem isOpenMap_regMap : IsOpenMap (regMap (S := S)) := by
  intro U hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  have hO : IsOpen (mk' '' (V ∩ regSet (univ : Set S))) :=
    isOpen_image_mk' (hV.inter (isOpen_regSet isOpen_univ)) inter_subset_right
  have e : regMap '' (Subtype.val ⁻¹' V) =
      Subtype.val ⁻¹' (mk' '' (V ∩ regSet (univ : Set S))) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.1, ⟨hq, q.2⟩, rfl⟩
    · rintro ⟨q, ⟨hqV, hq⟩, hqx⟩
      exact ⟨⟨q, hq⟩, hqV, Subtype.ext hqx⟩
  rw [e]
  exact hO.preimage continuous_subtype_val

/-- **The regular part of `BiSusp S` is `S × ]0, π[`**: `mk'` restricted to `regSet univ` is a
homeomorphism onto the complement of the poles. -/
def regHomeo : regSet (univ : Set S) ≃ₜ ((poles S)ᶜ : Set (BiSusp S)) :=
  (Equiv.ofBijective _ regMap_bijective).toHomeomorphOfContinuousOpen continuous_regMap
    isOpenMap_regMap

theorem coe_regHomeo (q : regSet (univ : Set S)) : (regHomeo q : BiSusp S) = mk' q.1 := rfl

end BiSusp

namespace GammaLinkCircle.DevData

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **A map of a simply connected space into `𝔢(L) ∖ {±p̄}` lifts to the covering**:
`Z x = [E (ŝ x), τ x]`. -/
theorem exists_lift_sheet (Δ : C.DevData) {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocPathConnectedSpace X] {Z : X → BiSusp L} (hc : Continuous Z)
    (hZ : ∀ x, Z x ∉ BiSusp.poles L) :
    ∃ (ŝ : X → ℝ) (τ : X → Icc (0 : ℝ) Real.pi), Continuous ŝ ∧ Continuous τ ∧
      (∀ x, 0 < (τ x : ℝ) ∧ (τ x : ℝ) < Real.pi) ∧ ∀ x, Z x = BiSusp.mk (Δ.E (ŝ x)) (τ x) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  set Z' : X → ((BiSusp.poles L)ᶜ : Set (BiSusp L)) := fun x => ⟨Z x, hZ x⟩
  have hZ' : Continuous Z' := hc.subtype_mk _
  set q : X → BiSusp.regSet (univ : Set L) := fun x => BiSusp.regHomeo.symm (Z' x)
  have hq : Continuous q := BiSusp.regHomeo.symm.continuous.comp hZ'
  have hσ : Continuous fun x => (q x).1.1 := continuous_fst.comp (continuous_subtype_val.comp hq)
  have hτ : Continuous fun x => (q x).1.2 := continuous_snd.comp (continuous_subtype_val.comp hq)
  obtain ⟨e₀, he₀⟩ := Δ.periodic.surjective (q x₀).1.1
  obtain ⟨ŝ, ⟨-, hŝ⟩, -⟩ := Δ.periodic.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨fun x => (q x).1.1, hσ⟩ x₀ e₀ he₀
  refine ⟨ŝ, fun x => (q x).1.2, ŝ.continuous, hτ, fun x => ⟨(q x).2.2.1, (q x).2.2.2⟩,
    fun x => ?_⟩
  have h1 : Δ.E (ŝ x) = (q x).1.1 := congrFun hŝ x
  have h2 : Z x = BiSusp.mk' (q x).1 := by
    rw [← BiSusp.coe_regHomeo, Homeomorph.apply_symm_apply]
  rw [h2, BiSusp.mk'_eq_mk, h1]

/-- **A cone chart of `𝔢(L)` on a lifted family**: near every parameter it sends
`[E (ŝ x), τ x]` to `g · [cos τ p + sin τ w(ŝ x)]` for one `g ∈ Γ_p`. -/
theorem eventually_chart_lift' {Δ : C.DevData} {X : Type*} [TopologicalSpace X]
    {e : OpenPartialHomeomorph (BiSusp L) (HS 2)} (he : e ∈ Δ.suspAtlas)
    {ŝ : X → ℝ} (hŝ : Continuous ŝ) {τ : X → Icc (0 : ℝ) Real.pi} {x₀ : X}
    (hτ0 : 0 < (τ x₀ : ℝ)) (hτπ : (τ x₀ : ℝ) < Real.pi)
    (h : BiSusp.mk (Δ.E (ŝ x₀)) (τ x₀) ∈ e.source) :
    ∃ g : GammaP C.pt, ∀ᶠ x in 𝓝 x₀, e (BiSusp.mk (Δ.E (ŝ x)) (τ x)) =
      (g : Causal.Flat.lorentz 2) • arcPt C.pt (Δ.vlift (ŝ x)) (τ x) := by
  obtain ⟨c, W, hW, hl, rfl⟩ := he
  obtain ⟨q, hq, hqx⟩ := h
  have hqe := BiSusp.mk'_injOn_regSet ⟨trivial, hq.2⟩ ⟨trivial, hτ0, hτπ⟩ hqx
  have hEx : Δ.E (ŝ x₀) ∈ c.source := by
    have := hq.1; rw [hqe] at this; exact this
  obtain ⟨s₀, hs₀, A, hA⟩ := hl _ hEx
  obtain ⟨n, hn⟩ := Δ.periodic.fiber s₀ (ŝ x₀) hs₀
  refine ⟨A * Δ.hol ^ (-n), ?_⟩
  have ht : Tendsto (fun x => ŝ x + ((-n : ℤ) : ℝ)) (𝓝 x₀) (𝓝 s₀) := by
    have : ŝ x₀ + ((-n : ℤ) : ℝ) = s₀ := by rw [hn]; push_cast; ring
    rw [← this]
    exact ((hŝ.add continuous_const).tendsto x₀)
  filter_upwards [ht.eventually hA] with x h2
  have hW' : W (Δ.E (ŝ x)) = (((A * Δ.hol ^ (-n) : GammaP C.pt) : Causal.Flat.lorentz 2) :
      𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift (ŝ x)) := by
    rw [← Δ.periodic.add_int (ŝ x) (-n), h2, Δ.vlift_add_int, gammaP_coe_mul_apply]
  show arcPt C.pt (W (Δ.E (ŝ x))) (τ x : ℝ) = _
  rw [hW', ← smul_arcPt _ _ (Δ.tpMk_vlift_ne _)]

end GammaLinkCircle.DevData

/-! ## 5. Moves: directions of a moved segment -/

section MoveDir

variable {p p' : HS 2}

/-- `tpMk p' (B • q) = ‖B q‖⁻¹ · tpMk p' (B q)`. -/
theorem tpMk_coe_smul (B : Causal.Flat.lorentz 2) (q : HS 2) :
    tpMk p' ((B • q : HS 2) : 𝕄) = ‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) q‖⁻¹ • tpMk p' ((B : 𝕄 ≃ₗ[ℝ] 𝕄) q) := by
  rw [coe_hs_smul]; exact Submodule.Quotient.mk_smul _ _ _

/-- If `B p` lies on the line `ℝp′`, `B` maps directions at `p` to directions at `p′`. -/
theorem tpMk_apply_ne_zero {B : Causal.Flat.lorentz 2} (hBp : tpMk p' ((B : 𝕄 ≃ₗ[ℝ] 𝕄) p) = 0)
    {w : 𝕄} (hw : tpMk p w ≠ 0) : tpMk p' ((B : 𝕄 ≃ₗ[ℝ] 𝕄) w) ≠ 0 := by
  intro h
  obtain ⟨c', hc'⟩ := (tpMk_eq_zero_iff p').1 hBp
  obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p').1 h
  have hc'0 : c' ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc'
    exact raySphere_ne_zero p (((LinearEquiv.map_eq_zero_iff _).1 hc'))
  apply hw
  refine (tpMk_eq_zero_iff p).2 ⟨c / c', (B : 𝕄 ≃ₗ[ℝ] 𝕄).injective ?_⟩
  rw [map_smul, hc', hc, smul_smul, div_mul_cancel₀ _ hc'0]

/-- **The direction from `p′` of a moved segment** `B · [cos t p + sin t w]`, when `B p ∈ ℝp′`
(`B p = ±p′`): it is the direction of `B w`, for every `0 < t < π`. -/
theorem dirOf_smul_arcPt {B : Causal.Flat.lorentz 2} (hBp : tpMk p' ((B : 𝕄 ≃ₗ[ℝ] 𝕄) p) = 0)
    {w : 𝕄} (hw : tpMk p w ≠ 0) {t : ℝ} (ht0 : 0 < t) (htπ : t < Real.pi) :
    dirOf p' ((B • arcPt p w t : HS 2) : 𝕄) = dirOf p' ((B : 𝕄 ≃ₗ[ℝ] 𝕄) w) := by
  have hBw := tpMk_apply_ne_zero hBp hw
  have hv := arcVec_ne_zero p hw t
  obtain ⟨c, hc, key⟩ : ∃ c : ℝ, 0 < c ∧
      tpMk p' ((B • arcPt p w t : HS 2) : 𝕄) = c • tpMk p' ((B : 𝕄 ≃ₗ[ℝ] 𝕄) w) := by
    refine ⟨‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) (arcPt p w t)‖⁻¹ * (‖arcVec p w t‖⁻¹ * Real.sin t),
      mul_pos (inv_pos.2 (norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2
        (raySphere_ne_zero _)))) (mul_pos (inv_pos.2 (norm_pos_iff.2 hv))
          (Real.sin_pos_of_pos_of_lt_pi ht0 htπ)), ?_⟩
    rw [tpMk_coe_smul, mul_smul]
    congr 1
    rw [arcPt, coe_rayNormalize _ hv, map_smul, arcVec, map_add, map_smul, map_smul]
    simp only [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_add]
    rw [show (Submodule.Quotient.mk ((B : 𝕄 ≃ₗ[ℝ] 𝕄) p) : TpHS p') = 0 from hBp, smul_zero,
      zero_add, smul_smul]
  have key2 : tpMk p' ((B • arcPt p w t : HS 2) : 𝕄) = tpMk p' (c • (B : 𝕄 ≃ₗ[ℝ] 𝕄) w) := by
    rw [key]; exact (Submodule.Quotient.mk_smul _ _ _).symm
  rw [dirOf_congr p' key2, dirOf_smul_of_pos p' hBw hc]

/-- `[B]` on directions: `[B]([w]) = [B w]`. -/
theorem linkMove_dirOf (B : Causal.Flat.lorentz 2) (h : B • p = p') {w : 𝕄} (hw : tpMk p w ≠ 0) :
    linkMove B h (dirOf p w) = dirOf p' ((B : 𝕄 ≃ₗ[ℝ] 𝕄) w) := by
  have hBw : tpMk p' ((B : 𝕄 ≃ₗ[ℝ] 𝕄) w) ≠ 0 := by
    rw [← tpMove_mk B h]; exact (LinearEquiv.map_ne_zero_iff _).2 hw
  apply Subtype.ext
  rw [coe_linkMove, coe_dirOf p hw, coe_dirOf p' hBw, map_smul, tpMove_mk,
    normalize_smul_pos (inv_pos.2 (norm_pos_iff.2 hw))]

/-- `tpMk p' (B p) = 0` when `B • p = p′`. -/
theorem tpMk_apply_eq_zero_of_smul_eq {B : Causal.Flat.lorentz 2} (h : B • p = p') :
    tpMk p' ((B : 𝕄 ≃ₗ[ℝ] 𝕄) p) = 0 := by
  have h1 : tpMk p' ((B • p : HS 2) : 𝕄) = 0 := by rw [h]; exact tpMk_self p'
  rw [tpMk_coe_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_left (inv_ne_zero (norm_ne_zero_iff.2
    ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero _))))

/-- `[B⁻¹] ∘ [B]` is the identity of `ℓ(p)`. -/
theorem linkMove_inv_linkMove (B : Causal.Flat.lorentz 2) (h : B • p = p')
    (h' : B⁻¹ • p' = p) (σ : Link p) : linkMove B⁻¹ h' (linkMove B h σ) = σ := by
  have e : ∀ z : TpHS p, tpMove B⁻¹ h' (tpMove B h z) = z := fun z => by
    induction z using Submodule.Quotient.induction_on with
    | H w => exact congrArg (tpMk p) (lorentz_inv_apply B w)
  apply Subtype.ext
  rw [coe_linkMove, coe_linkMove, map_smul, e,
    normalize_smul_pos (inv_pos.2 (norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2
      (raySphere_ne_zero σ)))), norm_raySphere, inv_one, one_smul]

end MoveDir

/-! ## 6. Two facts of real analysis -/

/-- A continuous `h` whose image under `linkCover` avoids `σ` on `]−∞, r₁]` is bounded there. -/
theorem bounded_of_linkCover_ne {p : HS 2} {θ : TpHS p ≃ₗ[ℝ] ℂ} {h : ℝ → ℝ} (hc : Continuous h)
    {r₁ : ℝ} {σ : Link p} (hne : ∀ r ≤ r₁, linkCover p θ (h r) ≠ σ) :
    ∃ a b : ℝ, ∀ r ≤ r₁, h r ∈ Icc a b := by
  obtain ⟨b₀, hb₀⟩ := linkCover_surjective p θ σ
  set n : ℤ := ⌊(h r₁ - b₀) / 2⌋
  set a : ℝ := b₀ + 2 * n
  have hcov : ∀ m : ℤ, linkCover p θ (b₀ + 2 * m) = σ := fun m => by
    rw [linkCover_add_two_mul, hb₀]
  have hpre : IsPreconnected (h '' Iic r₁) := isPreconnected_Iic.image h hc.continuousOn
  have hr₁ : h r₁ ∈ h '' Iic r₁ := ⟨r₁, mem_Iic.2 le_rfl, rfl⟩
  have hfl := Int.floor_le ((h r₁ - b₀) / 2)
  have hlt := Int.lt_floor_add_one ((h r₁ - b₀) / 2)
  have hnot : ∀ y ∈ h '' Iic r₁, ∀ m : ℤ, y ≠ b₀ + 2 * m := by
    rintro _ ⟨r, hr, rfl⟩ m hm
    exact hne r hr (by rw [hm, hcov])
  refine ⟨a, a + 2, fun r hr => ⟨?_, ?_⟩⟩
  · by_contra hlt'
    push Not at hlt'
    have : a ∈ h '' Iic r₁ := hpre.Icc_subset ⟨r, hr, rfl⟩ hr₁
      ⟨hlt'.le, by simp only [a]; linarith⟩
    exact hnot _ this n rfl
  · by_contra hlt'
    push Not at hlt'
    have : a + 2 ∈ h '' Iic r₁ := hpre.Icc_subset hr₁ ⟨r, hr, rfl⟩
      ⟨by simp only [a]; linarith, hlt'.le⟩
    exact hnot _ this (n + 1) (by simp only [a]; push_cast; ring)

/-- **A family of segments over a compact set of the covering with heights `→ 0` converges to `p`**. -/
theorem tendsto_arcPt_of_bounded {p : HS 2} {w : ℝ → 𝕄} (hw : Continuous w)
    (hw0 : ∀ s, tpMk p (w s) ≠ 0) {α : Type*} {l : Filter α} {S T : α → ℝ} {a b : ℝ}
    (hS : ∀ᶠ x in l, S x ∈ Icc a b) (hT : Tendsto T l (𝓝 0)) :
    Tendsto (fun x => arcPt p (w (S x)) (T x)) l (𝓝 p) := by
  intro V hV
  have hP : ∀ s ∈ Icc a b, ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), s), arcPt p (w z.2) z.1 ∈ V := by
    intro s _
    have hca : ContinuousAt (fun z : ℝ × ℝ => arcPt p (w z.2) z.1) ((0 : ℝ), s) :=
      ContinuousAt.comp (g := fun q : 𝕄 × ℝ => arcPt p q.1 q.2)
        (f := fun z : ℝ × ℝ => (w z.2, z.1)) (continuousAt_arcPt p (hw0 s) 0)
        ((hw.comp continuous_snd).prodMk continuous_fst).continuousAt
    apply hca.preimage_mem_nhds
    show V ∈ 𝓝 (arcPt p (w s) 0)
    rw [arcPt_zero]; exact hV
  have h := IsCompact.eventually_forall_of_forall_eventually
    (P := fun t s => arcPt p (w s) t ∈ V) isCompact_Icc hP
  show ∀ᶠ x in l, arcPt p (w (S x)) (T x) ∈ V
  filter_upwards [hS, hT.eventually h] with x h1 h2 using h2 _ h1

/-! ## 7. The apex reading -/

/-- **A neighbourhood of the apex `p̄` contains a cone `{ht < δ}`** (`S` compact). -/
theorem BiSusp.exists_ht_lt_subset {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    {U : Set (BiSusp S)} (hU : IsOpen U) (hN : BiSusp.north S ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧ ∀ (σ : S) (t : Icc (0 : ℝ) Real.pi), (t : ℝ) < δ →
      BiSusp.mk σ t ∈ U := by
  set t₀ : Icc (0 : ℝ) Real.pi := ⟨0, le_rfl, Real.pi_pos.le⟩
  have hO : IsOpen (BiSusp.mk' ⁻¹' U : Set (S × Icc (0 : ℝ) Real.pi)) :=
    hU.preimage BiSusp.continuous_mk'
  have hmem : ∀ σ : S, (σ, t₀) ∈ (BiSusp.mk' ⁻¹' U : Set (S × Icc (0 : ℝ) Real.pi)) := fun σ => by
    show BiSusp.mk σ t₀ ∈ U
    have : BiSusp.mk σ t₀ = BiSusp.north S := by
      rw [BiSusp.north, BiSusp.mk_eq_mk]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    rw [this]; exact hN
  have hev : ∀ σ ∈ (univ : Set S), ∀ᶠ z : Icc (0 : ℝ) Real.pi × S in 𝓝 (t₀, σ),
      (z.2, z.1) ∈ (BiSusp.mk' ⁻¹' U : Set (S × Icc (0 : ℝ) Real.pi)) := fun σ _ =>
    continuous_swap.continuousAt.preimage_mem_nhds (hO.mem_nhds (hmem σ))
  have h := IsCompact.eventually_forall_of_forall_eventually
    (P := fun t σ => (σ, t) ∈ (BiSusp.mk' ⁻¹' U : Set (S × Icc (0 : ℝ) Real.pi))) isCompact_univ hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min (ε / 2) (Real.pi / 2), lt_min (by linarith) (by linarith [Real.pi_pos]),
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]), fun σ t ht => ?_⟩
  refine hball ?_ σ trivial
  rw [Subtype.dist_eq, Real.dist_eq]
  show |(t : ℝ) - 0| < ε
  rw [sub_zero, abs_of_nonneg t.2.1]
  linarith [min_le_left (ε / 2) (Real.pi / 2)]

theorem BiSusp.eq_north_of_ht {S : Type*} [TopologicalSpace S] [Nonempty S] {x : BiSusp S}
    (h : BiSusp.ht x = 0) : x = BiSusp.north S := by
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
  rw [BiSusp.north, BiSusp.mk_eq_mk]
  exact Or.inr (Or.inl ⟨h, rfl⟩)

theorem BiSusp.eq_south_of_ht {S : Type*} [TopologicalSpace S] [Nonempty S] {x : BiSusp S}
    (h : BiSusp.ht x = Real.pi) : x = BiSusp.south S := by
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
  rw [BiSusp.south, BiSusp.mk_eq_mk]
  exact Or.inr (Or.inr ⟨h, rfl⟩)

/-- The heights `τ r = δ / (1 + e^{−r})` of the punctured cone, `0 < τ r < δ`, `τ → 0` at `−∞`. -/
def coneHt (δ r : ℝ) : ℝ := δ / (1 + Real.exp (-r))

theorem coneHt_pos {δ : ℝ} (hδ : 0 < δ) (r : ℝ) : 0 < coneHt δ r :=
  div_pos hδ (by positivity)

theorem coneHt_lt {δ : ℝ} (hδ : 0 < δ) (r : ℝ) : coneHt δ r < δ := by
  rw [coneHt, div_lt_iff₀ (by positivity)]
  nlinarith [Real.exp_pos (-r)]

theorem continuous_coneHt (δ : ℝ) : Continuous (coneHt δ) :=
  continuous_const.div (continuous_const.add (Real.continuous_exp.comp continuous_neg))
    fun r => by positivity

theorem strictMono_coneHt {δ : ℝ} (hδ : 0 < δ) : StrictMono (coneHt δ) := by
  intro a b hab
  unfold coneHt
  apply div_lt_div_of_pos_left hδ (by positivity)
  linarith [Real.exp_lt_exp.2 (neg_lt_neg hab)]

theorem tendsto_coneHt (δ : ℝ) : Tendsto (coneHt δ) atBot (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => 1 + Real.exp (-r)) atBot atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  exact h.const_div_atTop δ

namespace GammaLinkCircle.DevData

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **The apex reading.** Let `φ` be an HS-isomorphism from a neighbourhood of the apex `p̄` of
`𝔢(L)` into `𝔢(L′)`, with `φ(p̄) = p̄′`, and let the developing map of `L′` lift to an injective
`D₀` onto `ℝP̃¹` (degree `≠ 0`). Then `φ` reads as one `G ∈ SO₀(1,2)` on the punctured cone, with
`G p = p′`, and there is a continuous `ψ` of the covering with `ψ (s + 1) = ψ s + m` and
`d′ ∘ ψ = [G] ∘ d`: the radial segment over `E s` goes to the one over `E′ (ψ s)`. -/
theorem apex_reading [Nonempty L] (Δ : C.DevData) (Δ' : C'.DevData)
    {φ : OpenPartialHomeomorph (BiSusp L) (BiSusp L')} (hN : BiSusp.north L ∈ φ.source)
    (hφ : Δ.suspStructure.IsIso Δ'.suspStructure φ) (h0 : BiSusp.ht (φ (BiSusp.north L)) = 0)
    {θ' : TpHS C'.pt ≃ₗ[ℝ] ℂ} {D₀ : ℝ → ℝ} (hD₀c : Continuous D₀)
    (hD₀ : ∀ s, linkCover C'.pt θ' (D₀ s) = Δ'.d s)
    (hD₀m : StrictMono D₀ ∨ StrictAnti D₀) (hD₀u : range D₀ = univ) :
    ∃ (G : Causal.Flat.lorentz 2) (hG : G • C.pt = C'.pt) (ψ : ℝ → ℝ) (m : ℤ), Continuous ψ ∧
      (∀ s, ψ (s + 1) = ψ s + m) ∧ ∀ s, Δ'.d (ψ s) = linkMove G hG (Δ.d s) := by
  haveI : CompactSpace L := by obtain ⟨e⟩ := C.isCircle; exact e.symm.compactSpace
  -- 1. the punctured cone `L̃ × ]0, δ[`, parametrised by `ℝ × ℝ`
  obtain ⟨δ, hδ, hδπ, hδU⟩ := BiSusp.exists_ht_lt_subset φ.open_source hN
  set τ : ℝ → ℝ := coneHt δ
  have hτ0 : ∀ r, 0 < τ r := coneHt_pos hδ
  have hτδ : ∀ r, τ r < δ := coneHt_lt hδ
  have hτπ : ∀ r, τ r < Real.pi := fun r => (hτδ r).trans hδπ
  have hτc : Continuous τ := continuous_coneHt δ
  set τI : ℝ → Icc (0 : ℝ) Real.pi := fun r => ⟨τ r, (hτ0 r).le, (hτπ r).le⟩
  have hτIc : Continuous τI := hτc.subtype_mk _
  set M : ℝ × ℝ → BiSusp L := fun x => BiSusp.mk (Δ.E x.1) (τI x.2)
  have hMc : Continuous M := BiSusp.continuous_mk'.comp
    ((Δ.periodic.isCoveringMap.continuous.comp continuous_fst).prodMk (hτIc.comp continuous_snd))
  have hMs : ∀ x, M x ∈ φ.source := fun x => hδU _ _ (hτδ x.2)
  have hMreg : ∀ x, M x ∉ BiSusp.poles L := fun x =>
    BiSusp.notMem_poles_iff.2 ⟨hτ0 x.2, hτπ x.2⟩
  set Z : ℝ × ℝ → BiSusp L' := fun x => φ (M x)
  have hZc : Continuous Z := φ.continuousOn.comp_continuous hMc hMs
  have hZreg : ∀ x, Z x ∉ BiSusp.poles L' := fun x h => hMreg x ((hφ.1 _ (hMs x)).1 h)
  -- 2. its lift to the covering of `𝔢(L′) ∖ {±C.pt̄′}`
  obtain ⟨S', T', hS'c, hT'c, hT', hZe⟩ := Δ'.exists_lift_sheet hZc hZreg
  set dev : ℝ × ℝ → HS 2 := fun x => arcPt C.pt (Δ.vlift x.1) (τ x.2)
  set dev' : ℝ × ℝ → HS 2 := fun x => arcPt C'.pt (Δ'.vlift (S' x)) (T' x)
  -- 3. local readings
  have hchart : ∀ x₁ : ℝ × ℝ, ∃ e ∈ Δ.suspAtlas, ∃ g : GammaP C.pt, M x₁ ∈ e.source ∧
      ∀ᶠ x in 𝓝 x₁, M x ∈ e.source ∧ e (M x) = (g : Causal.Flat.lorentz 2) • dev x := by
    intro x₁
    obtain ⟨e, he, hxe⟩ := Δ.suspStructure.exists_chart (hMreg x₁)
    obtain ⟨g, hg⟩ := eventually_chart_lift' (Δ := Δ) (ŝ := Prod.fst) (τ := τI ∘ Prod.snd) he
      continuous_fst (x₀ := x₁) (hτ0 x₁.2) (hτπ x₁.2) hxe
    exact ⟨e, he, g, hxe, (show ∀ᶠ x in 𝓝 x₁, M x ∈ e.source from
      hMc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe)).and hg⟩
  have hloc : ∀ x₁ : ℝ × ℝ, ∃ G : Causal.Flat.lorentz 2, ∀ᶠ x in 𝓝 x₁, dev' x = G • dev x := by
    intro x₁
    obtain ⟨e, he, g, hxe, hg⟩ := hchart x₁
    obtain ⟨e', he', hxe'⟩ := Δ'.suspStructure.exists_chart (hZreg x₁)
    obtain ⟨g₀, hg₀⟩ := hφ.2 (M x₁) (hMs x₁) (hMreg x₁) e he hxe e' he' hxe'
    obtain ⟨g', hg'⟩ := eventually_chart_lift' (Δ := Δ') (ŝ := S') (τ := T') he' hS'c
      (x₀ := x₁) (hT' x₁).1 (hT' x₁).2 (by rw [← hZe x₁]; exact hxe')
    refine ⟨((g' : Causal.Flat.lorentz 2))⁻¹ * g₀ * (g : Causal.Flat.lorentz 2), ?_⟩
    filter_upwards [hg, hg', hMc.continuousAt.eventually hg₀] with x h1 h2 h3
    rw [← hZe x] at h2
    have h3' : e' (Z x) = g₀ • e (M x) := h3
    rw [h2, h1.2] at h3'
    rw [mul_smul, mul_smul, ← h3', inv_smul_smul]
  -- 4. uniqueness of the reading (rigidity)
  have huniq : ∀ (x₁ : ℝ × ℝ) (G₁ G₂ : Causal.Flat.lorentz 2), (∀ᶠ x in 𝓝 x₁, dev' x = G₁ • dev x) →
      (∀ᶠ x in 𝓝 x₁, dev' x = G₂ • dev x) → G₁ = G₂ := by
    intro x₁ G₁ G₂ h₁ h₂
    obtain ⟨e, he, g, hxe, hg⟩ := hchart x₁
    obtain ⟨u, v, hu, hxu, hv, hxv, huv⟩ := mem_nhds_prod_iff'.1 (h₁.and (h₂.and hg))
    obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv x₁.2 hxv
    set J : Set ℝ := Ioo (τ (x₁.2 - ε / 2)) (τ (x₁.2 + ε / 2))
    have hJ : ∀ t ∈ J, ∃ r ∈ v, τ r = t := by
      intro t ht
      obtain ⟨r, hr, hrt⟩ := intermediate_value_Icc (by linarith : x₁.2 - ε / 2 ≤ x₁.2 + ε / 2)
        hτc.continuousOn ⟨ht.1.le, ht.2.le⟩
      refine ⟨r, hεv ?_, hrt⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2]
    set W : Set (BiSusp L) := BiSusp.mk' '' ((Δ.E '' u) ×ˢ {t : Icc (0 : ℝ) Real.pi | (t : ℝ) ∈ J})
    have hWo : IsOpen W := by
      refine BiSusp.isOpen_image_mk' ((Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap u
        hu).prod (isOpen_Ioo.preimage continuous_subtype_val)) ?_
      rintro ⟨σ, t⟩ ⟨-, ht⟩
      obtain ⟨r, -, hr⟩ := hJ _ ht
      exact ⟨trivial, hr ▸ hτ0 r, hr ▸ hτπ r⟩
    have hWM : ∀ y ∈ W, ∃ x ∈ u ×ˢ v, y = M x := by
      rintro _ ⟨⟨σ, t⟩, ⟨⟨a, ha, rfl⟩, ht⟩, rfl⟩
      obtain ⟨r, hr, hrt⟩ := hJ _ ht
      refine ⟨(a, r), ⟨ha, hr⟩, ?_⟩
      show BiSusp.mk (Δ.E a) t = BiSusp.mk (Δ.E a) (τI r)
      congr 1
      exact Subtype.ext hrt.symm
    have hWs : W ⊆ e.source := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hWM y hy
      exact (huv hx).2.2.1
    have hmid : τ (x₁.2 - ε / 2) < τ x₁.2 ∧ τ x₁.2 < τ (x₁.2 + ε / 2) :=
      ⟨strictMono_coneHt hδ (by linarith), strictMono_coneHt hδ (by linarith)⟩
    have hx₁W : M x₁ ∈ W := ⟨(Δ.E x₁.1, τI x₁.2), ⟨⟨x₁.1, hxu, rfl⟩, hmid⟩, rfl⟩
    set V : Set (HS 2) := (fun z => ((g : Causal.Flat.lorentz 2))⁻¹ • z) '' (e '' W)
    have hVo : IsOpen V := isOpenMap_smul _ _ (e.isOpen_image_of_subset_source hWo hWs)
    refine hs_eq_of_eqOn hVo ⟨_, _, ⟨M x₁, hx₁W, rfl⟩, rfl⟩ ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hWM y hy
    obtain ⟨hx1, hx2, -, hx3⟩ := huv hx
    show G₁ • ((g : Causal.Flat.lorentz 2))⁻¹ • e (M x) = G₂ • ((g : Causal.Flat.lorentz 2))⁻¹ • e (M x)
    rw [hx3, inv_smul_smul, ← hx1, ← hx2]
  -- 5. one reading on the connected sheet
  obtain ⟨G, hG0⟩ := hloc (0, 0)
  have hglob : ∀ x, dev' x = G • dev x := by
    set U : Set (ℝ × ℝ) := {x | ∀ᶠ y in 𝓝 x, dev' y = G • dev y}
    have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx
    have hUc : IsClosed U := by
      refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
      obtain ⟨Gx, hGx⟩ := hloc x
      filter_upwards [eventually_eventually_nhds.2 hGx] with y hy hyU
      apply hx
      have := huniq y _ _ hy hyU
      show ∀ᶠ y in 𝓝 x, dev' y = G • dev y
      rw [← this]; exact hGx
    have hU : U = univ := IsClopen.eq_univ ⟨hUc, hUo⟩ ⟨(0, 0), hG0⟩
    intro x
    have hx : x ∈ U := hU ▸ trivial
    exact hx.self_of_nhds
  -- 6. directions
  have hdir : ∀ x, dirOf C'.pt (dev' x : 𝕄) = Δ'.d (S' x) := fun x => by
    rw [dirOf_arcPt C'.pt (Δ'.tpMk_vlift_ne _) (hT' x).1 (hT' x).2, Δ'.dirOf_vlift]
  -- 7. the radial segment over `s = 0`: `G C.pt = C.pt′`
  set c : ℝ → ℝ × ℝ := fun r => (0, r)
  have hdev_lim : Tendsto (fun r => dev (c r)) atBot (𝓝 C.pt) := by
    have h1 : Tendsto (fun r => ((Δ.vlift 0, τ r) : 𝕄 × ℝ)) atBot (𝓝 (Δ.vlift 0, 0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_coneHt δ)
    have h := (continuousAt_arcPt C.pt (Δ.tpMk_vlift_ne 0) 0).tendsto.comp h1
    rw [arcPt_zero] at h
    exact h
  have hdev'_lim : Tendsto (fun r => dev' (c r)) atBot (𝓝 (G • C.pt)) := by
    have := ((continuous_const_smul G).tendsto C.pt).comp hdev_lim
    refine this.congr (fun r => ?_)
    simp only [Function.comp_apply]; exact (hglob (c r)).symm
  have hT'_lim : Tendsto (fun r => (T' (c r) : ℝ)) atBot (𝓝 0) := by
    have hMlim : Tendsto (fun r => M (c r)) atBot (𝓝 (BiSusp.north L)) := by
      have h1 : Tendsto τI atBot (𝓝 ⟨0, le_rfl, Real.pi_pos.le⟩) :=
        tendsto_subtype_rng.2 (tendsto_coneHt δ)
      have h2 : Continuous fun t : Icc (0 : ℝ) Real.pi => BiSusp.mk (Δ.E 0) t :=
        BiSusp.continuous_mk'.comp (continuous_const.prodMk continuous_id)
      have h3 := (h2.tendsto _).comp h1
      have h4 : BiSusp.mk (Δ.E 0) ⟨0, le_rfl, Real.pi_pos.le⟩ = BiSusp.north L :=
        BiSusp.eq_north_of_ht rfl
      rw [h4] at h3; exact h3
    have hZlim := (BiSusp.continuous_ht.tendsto _).comp ((φ.continuousAt hN).tendsto.comp hMlim)
    rw [h0] at hZlim
    refine hZlim.congr (fun r => ?_)
    simp only [Function.comp_apply]
    show BiSusp.ht (Z (c r)) = _
    rw [hZe, BiSusp.ht_mk]
  obtain ⟨v, hv⟩ : ∃ v : Link C'.pt, Tendsto (fun r => Δ'.d (S' (c r))) atBot (𝓝 v) := by
    by_cases hq : tpMk C'.pt ((G : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt) = 0
    · refine ⟨dirOf C'.pt ((G : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift 0)), tendsto_const_nhds.congr fun r => ?_⟩
      rw [← hdir (c r), hglob (c r)]
      exact (dirOf_smul_arcPt hq (Δ.tpMk_vlift_ne 0) (hτ0 r) (hτπ r)).symm
    · have hq' : tpMk C'.pt ((G • C.pt : HS 2) : 𝕄) ≠ 0 := by
        rw [tpMk_coe_smul]
        exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 ((LinearEquiv.map_ne_zero_iff _).2
          (raySphere_ne_zero _)))) hq
      have hcont : ContinuousAt (fun y : HS 2 => dirOf C'.pt (y : 𝕄)) (G • C.pt) := by
        have hopen : IsOpen {w : 𝕄 | tpMk C'.pt w ≠ 0} :=
          isOpen_ne_fun (continuous_tpMk C'.pt) continuous_const
        exact ((continuousOn_dirOf C'.pt).continuousAt (hopen.mem_nhds hq')).comp
          continuous_subtype_val.continuousAt
      refine ⟨_, (hcont.tendsto.comp hdev'_lim).congr fun r => ?_⟩
      simp only [Function.comp_apply]; exact hdir _
  have hvv : v ≠ -v := (neg_ne_self_link C'.pt v).symm
  have hev : ∀ᶠ r in atBot, linkCover C'.pt θ' (D₀ (S' (c r))) ≠ -v := by
    filter_upwards [hv.eventually (isOpen_ne.mem_nhds hvv)] with r hr
    rw [hD₀]; exact hr
  obtain ⟨r₁, hr₁⟩ := Filter.eventually_atBot.1 hev
  obtain ⟨a, b, hab⟩ := bounded_of_linkCover_ne (θ := θ')
    (hD₀c.comp (hS'c.comp (continuous_const.prodMk continuous_id))) hr₁
  obtain ⟨sa, hsa⟩ : ∃ sa, D₀ sa = a := by
    have : a ∈ range D₀ := by rw [hD₀u]; trivial
    exact this
  obtain ⟨sb, hsb⟩ : ∃ sb, D₀ sb = b := by
    have : b ∈ range D₀ := by rw [hD₀u]; trivial
    exact this
  have hSb : ∀ r ≤ r₁, S' (c r) ∈ Icc (min sa sb) (max sa sb) := by
    intro r hr
    obtain ⟨h1, h2⟩ := hab r hr
    rw [← hsa] at h1
    rw [← hsb] at h2
    rcases hD₀m with hm | hm
    · exact ⟨(min_le_left _ _).trans ((StrictMono.le_iff_le hm).1 h1),
        ((StrictMono.le_iff_le hm).1 h2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans ((StrictAnti.le_iff_ge hm).1 h2),
        ((StrictAnti.le_iff_ge hm).1 h1).trans (le_max_left _ _)⟩
  have hlim' : Tendsto (fun r => dev' (c r)) atBot (𝓝 C'.pt) :=
    tendsto_arcPt_of_bounded Δ'.continuous_vlift Δ'.tpMk_vlift_ne
      (Filter.eventually_atBot.2 ⟨r₁, hSb⟩) hT'_lim
  have hG : G • C.pt = C'.pt := tendsto_nhds_unique hdev'_lim hlim'
  -- 8. the map of the coverings
  have hGq : tpMk C'.pt ((G : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt) = 0 := tpMk_apply_eq_zero_of_smul_eq hG
  set ψ : ℝ → ℝ := fun s => S' (s, 0)
  have hψc : Continuous ψ := hS'c.comp (continuous_id.prodMk continuous_const)
  have hψd : ∀ s, Δ'.d (ψ s) = linkMove G hG (Δ.d s) := fun s => by
    show Δ'.d (S' (s, 0)) = _
    rw [← hdir (s, 0), hglob (s, 0), ← Δ.dirOf_vlift s, linkMove_dirOf G hG (Δ.tpMk_vlift_ne s)]
    exact dirOf_smul_arcPt hGq (Δ.tpMk_vlift_ne s) (hτ0 0) (hτπ 0)
  have hψE : ∀ s, Δ'.E (ψ (s + 1)) = Δ'.E (ψ s) := fun s => by
    have hM1 : M (s + 1, 0) = M (s, 0) := by
      show BiSusp.mk (Δ.E (s + 1)) _ = BiSusp.mk (Δ.E s) _
      rw [Δ.periodic.add_one]
    have hZ1 : Z (s + 1, 0) = Z (s, 0) := by
      show φ (M _) = φ (M _)
      rw [hM1]
    rw [hZe, hZe] at hZ1
    exact congrArg Prod.fst (BiSusp.mk'_injOn_regSet ⟨trivial, hT' _⟩ ⟨trivial, hT' _⟩ hZ1)
  obtain ⟨m, hm⟩ := Δ'.periodic.fiber (ψ 0) (ψ (0 + 1)) (hψE 0).symm
  have heq := Δ'.periodic.isCoveringMap.eq_of_comp_eq (g₁ := fun s => ψ (s + 1))
    (g₂ := fun s => ψ s + m) (hψc.comp (continuous_add_const 1)) (hψc.add continuous_const)
    (funext fun s => by
      simp only [Function.comp_apply]
      rw [hψE, Δ'.periodic.add_int]) 0 hm
  exact ⟨G, hG, ψ, m, hψc, fun s => congrFun heq s, hψd⟩

end GammaLinkCircle.DevData

/-! ## 8. The degree of an apex link -/

/-- A fixed point of `g` is a fixed point of every power of `g`. -/
theorem GTilde.zpow_apply_of_fixed {g : GTilde} {x : ℝ} (hx : g x = x) (n : ℤ) :
    (g ^ n) x = x := by
  have hx' : g⁻¹ x = x := by
    have := GTilde.inv_apply_apply g x
    rwa [hx] at this
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [zpow_add_one, GTilde.coe_mul_apply, hx, ih]
  | pred k ih => rw [zpow_sub_one, GTilde.coe_mul_apply, hx', ih]

namespace GammaLinkCircle.DevData

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **The degree of the link at `p̄′` is at most that of `L`**, for an HS-isomorphism of a
neighbourhood of `p̄` with `φ(p̄) = p̄′`, when the link at `p̄′` has degree `k ≥ 1`: `D′ ∘ ψ` is a
lifted developing pair of `L` (through `θ′ ∘ [G]`) with holonomy `f′ʲ = δᵏʲ gʲ`, and `j ≥ 1`. -/
theorem le_degree_of_isIso_north [Nonempty L] (Δ : C.DevData) (Δ' : C'.DevData)
    {φ : OpenPartialHomeomorph (BiSusp L) (BiSusp L')} (hN : BiSusp.north L ∈ φ.source)
    (hφ : Δ.suspStructure.IsIso Δ'.suspStructure φ) (h0 : BiSusp.ht (φ (BiSusp.north L)) = 0)
    (hk : 1 ≤ C'.linkType.degree) : C'.linkType.degree ≤ C.linkType.degree := by
  obtain ⟨θ', hθ'⟩ := exists_isOrientedTangent C'.pt
  obtain ⟨D₀, f₀, hD₀c, hD₀, hf₀⟩ := Δ'.exists_lift θ'
  set k := C'.linkType.degree with hkdef
  -- 1. the lifted pair of `L′`: holonomy `f₀^ε = δᵏ g`
  obtain ⟨ε, hε, g, hg, hfg, hreg', hD₀m, hD₀u⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ g : GTilde,
      (∃ x, g x = x) ∧ f₀ ^ ε = GTilde.delta ^ k * g ∧
      (HS.region C'.pt ≠ .hypPlus ∧ HS.region C'.pt ≠ .hypMinus) ∧
      (StrictMono D₀ ∨ StrictAnti D₀) ∧ range D₀ = univ := by
    rcases Δ'.isLiftedDev_or hD₀c hD₀ hf₀ with h | h
    · obtain ⟨g, hg, hfg, hr1, hr2⟩ := h.exists_of_one_le_degree hθ' hk
      exact ⟨1, Or.inl rfl, g, hg, by rw [zpow_one]; exact hfg, ⟨hr1, hr2⟩, Or.inl h.2.2.1,
        h.range_eq_univ (by omega) hg hfg⟩
    · obtain ⟨g, hg, hfg, hr1, hr2⟩ := h.exists_of_one_le_degree hθ' hk
      refine ⟨-1, Or.inr rfl, g, hg, by rw [zpow_neg_one]; exact hfg, ⟨hr1, hr2⟩, Or.inr ?_, ?_⟩
      · intro a b hab
        have := h.2.2.1 (neg_lt_neg hab)
        simpa only [Function.comp_apply, neg_neg] using this
      · have hr := h.range_eq_univ (by omega) hg hfg
        refine eq_univ_of_forall fun y => ?_
        obtain ⟨s, hs⟩ : y ∈ range (D₀ ∘ Neg.neg) := hr ▸ trivial
        exact ⟨-s, hs⟩
  -- 2. the apex reading
  obtain ⟨G, hG, ψ, m, hψc, hψm, hψd⟩ := Δ.apex_reading Δ' hN hφ h0 hD₀c hD₀ hD₀m hD₀u
  have hinv : G⁻¹ • C'.pt = C.pt := by rw [← hG, inv_smul_smul]
  have hθ : IsOrientedTangent C.pt (tangentAlong G⁻¹ hinv θ') :=
    isOrientedTangent_tangentAlong G⁻¹ hinv hθ'
  -- 3. `D₀ ∘ ψ` lifts the developing map of `L`
  have hDc : Continuous (D₀ ∘ ψ) := hD₀c.comp hψc
  have hD : ∀ s, linkCover C.pt (tangentAlong G⁻¹ hinv θ') ((D₀ ∘ ψ) s) = Δ.d s := fun s => by
    rw [← linkMove_linkCover_along G⁻¹ hinv θ' ((D₀ ∘ ψ) s), Function.comp_apply, hD₀, hψd,
      linkMove_inv_linkMove]
  have hf : ∀ s, (D₀ ∘ ψ) (s + 1) = (f₀ ^ m) ((D₀ ∘ ψ) s) := fun s => by
    simp only [Function.comp_apply]; rw [hψm, apply_add_int_of_add_one hf₀]
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨E₁, D₁, j, hpair⟩ : ∃ (E₁ : ℝ → L) (D₁ : ℝ → ℝ) (j : ℤ),
      C.IsLiftedDev (tangentAlong G⁻¹ hinv θ') E₁ D₁ ((f₀ ^ ε) ^ j) := by
    rcases Δ.isLiftedDev_or hDc hD hf with h | h
    · refine ⟨Δ.E, D₀ ∘ ψ, ε * m, ?_⟩
      rwa [← zpow_mul, ← mul_assoc, hεε, one_mul]
    · refine ⟨Δ.E ∘ Neg.neg, (D₀ ∘ ψ) ∘ Neg.neg, -(ε * m), ?_⟩
      rwa [← zpow_mul, mul_neg, ← mul_assoc, hεε, one_mul, zpow_neg]
  -- 4. its holonomy is `δᵏʲ gʲ`, `j ≥ 1`
  have hcomm : Commute (GTilde.delta ^ k) g :=
    ((Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ GTilde.delta_mem_center k)) g).symm
  have hfj : (f₀ ^ ε) ^ j = GTilde.delta ^ (k * j) * g ^ j := by
    rw [hfg, hcomm.mul_zpow, ← zpow_mul]
  obtain ⟨x₀, hx₀⟩ := hg
  have hgj : ∃ x, (g ^ j) x = x := ⟨x₀, GTilde.zpow_apply_of_fixed hx₀ j⟩
  have hD₁m := hpair.2.2.1
  have hj : 1 ≤ j := by
    by_contra hlt
    push Not at hlt
    rcases lt_or_eq_of_le (show j ≤ 0 by omega) with hneg | hzero
    · have hkj : k * j < 0 := mul_neg_of_pos_of_neg (by omega) hneg
      have hr := hpair.range_eq_univ hkj.ne hgj hfj
      obtain ⟨s₀, hs₀⟩ : x₀ ∈ range D₁ := hr ▸ trivial
      have h1 := hpair.2.2.2.2 s₀
      rw [hfj, hs₀, GTilde.coe_mul_apply, GTilde.zpow_apply_of_fixed hx₀,
        GTilde.delta_zpow_apply] at h1
      have h2 := hD₁m (lt_add_one s₀)
      rw [h1, hs₀] at h2
      have : ((k * j : ℤ) : ℝ) < 0 := by exact_mod_cast hkj
      linarith
    · subst hzero
      have h1 := hpair.2.2.2.2 0
      rw [zpow_zero, GTilde.one_apply] at h1
      have h2 := hD₁m (lt_add_one (0 : ℝ))
      rw [h1] at h2
      exact lt_irrefl _ h2
  -- 5. the degree of `L` is `k j ≥ k`
  have hreg : HS.region C.pt ≠ .hypPlus ∧ HS.region C.pt ≠ .hypMinus := by
    have := HS.region_smul G C.pt
    rw [hG] at this
    rw [← this]; exact hreg'
  have hdeg := hpair.linkType_degree hθ (k := k * j) (by nlinarith) hgj hfj hreg
  rw [hdeg]; nlinarith

/-- **The links at `p̄` and `p̄′` have the same degree**, for an HS-isomorphism of a
neighbourhood of `p̄` with `φ(p̄) = p̄′`, when one of them has degree `≥ 1` (`φ⁻¹` gives the other
inequality). -/
theorem degree_eq_of_isIso_north [Nonempty L] [Nonempty L'] (Δ : C.DevData) (Δ' : C'.DevData)
    {φ : OpenPartialHomeomorph (BiSusp L) (BiSusp L')} (hN : BiSusp.north L ∈ φ.source)
    (hφ : Δ.suspStructure.IsIso Δ'.suspStructure φ) (h0 : BiSusp.ht (φ (BiSusp.north L)) = 0)
    (hk : 1 ≤ C'.linkType.degree) : C.linkType.degree = C'.linkType.degree := by
  have h1 := Δ.le_degree_of_isIso_north Δ' hN hφ h0 hk
  have hφN : φ (BiSusp.north L) = BiSusp.north L' := BiSusp.eq_north_of_ht h0
  have hN' : BiSusp.north L' ∈ φ.symm.source := by
    rw [OpenPartialHomeomorph.symm_source, ← hφN]; exact φ.map_source hN
  have hsN : φ.symm (BiSusp.north L') = BiSusp.north L := by rw [← hφN]; exact φ.left_inv hN
  have h2 := Δ'.le_degree_of_isIso_north Δ hN' hφ.symm (by rw [hsN]; rfl) (hk.trans h1)
  omega

/-- **`bbsdef:Hcausal`, the apex degree: every link of an apex of `𝔢(L)` of degree `≥ 1` has the
degree of `L`.** At `p̄` by `degree_eq_of_isIso_north`; at `−p̄` through the flip
`𝔢(L) ≅ 𝔢(L⁻)` (`GX.GammaLinkCircle.DevData.isIso_flip`), the antipodal circle having the degree
of `L` (`GX.GammaLinkCircle.linkType_antipode`, `GX.LinkType.degree_antipode`). -/
theorem degree_eq_of_isApexLink (Δ : C.DevData) {x : BiSusp L} (hx : x ∈ Δ.suspStructure.sing)
    (hC' : Δ.suspStructure.IsApexLink x C') (hk : 1 ≤ C'.linkType.degree) :
    C.linkType.degree = C'.linkType.degree := by
  haveI := C.nonempty
  haveI := C'.nonempty
  obtain ⟨Δ', φ, hxs, hφ, h0⟩ := hC'
  rcases hx with hx | hx
  · obtain rfl := BiSusp.eq_north_of_ht hx
    exact Δ.degree_eq_of_isIso_north Δ' hxs hφ h0 hk
  · obtain rfl := BiSusp.eq_south_of_ht hx
    have hF : Δ.antipode.suspStructure.IsIso Δ'.suspStructure
        ((BiSusp.flip (S := L)).toOpenPartialHomeomorph.symm.trans φ) :=
      Δ.isIso_flip.symm.trans hφ
    have hFN : (BiSusp.flip (S := L)).toOpenPartialHomeomorph.symm (BiSusp.north L) =
        BiSusp.south L := by
      show (BiSusp.flip (S := L)).symm (BiSusp.north L) = _
      exact (Homeomorph.symm_apply_eq _).2 BiSusp.flip_south.symm
    have hN : BiSusp.north L ∈
        ((BiSusp.flip (S := L)).toOpenPartialHomeomorph.symm.trans φ).source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨trivial, by rw [mem_preimage, hFN]; exact hxs⟩
    have h0' : BiSusp.ht (((BiSusp.flip (S := L)).toOpenPartialHomeomorph.symm.trans φ)
        (BiSusp.north L)) = 0 := by
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hFN]; exact h0
    have := Δ.antipode.degree_eq_of_isIso_north Δ' hN hF h0' hk
    rwa [C.linkType_antipode, LinkType.degree_antipode] at this

end GammaLinkCircle.DevData

/-- **Two links at `p̄` of one point of a singular HS-surface have the same degree**, when one of
them has degree `≥ 1`: `φ₂ ∘ φ₁⁻¹` is an HS-isomorphism of a neighbourhood of `p̄₁` in `𝔢(L₁)`
onto a neighbourhood of `p̄₂` in `𝔢(L₂)` (OQ-139 (c): « some link » and « every link » agree on the
degree). -/
theorem SingularHSStructure.IsApexLink.degree_eq {M : Type*} [TopologicalSpace M]
    {A : SingularHSStructure M} {x : M} {L₁ L₂ : Type} [TopologicalSpace L₁] [TopologicalSpace L₂]
    {C₁ : GammaLinkCircle L₁} {C₂ : GammaLinkCircle L₂} (h₁ : A.IsApexLink x C₁)
    (h₂ : A.IsApexLink x C₂) (hk : 1 ≤ C₂.linkType.degree) :
    C₁.linkType.degree = C₂.linkType.degree := by
  haveI := C₁.nonempty
  haveI := C₂.nonempty
  obtain ⟨Δ₁, φ₁, hx₁, hφ₁, h0₁⟩ := h₁
  obtain ⟨Δ₂, φ₂, hx₂, hφ₂, h0₂⟩ := h₂
  have hN₁ : φ₁ x = BiSusp.north L₁ := BiSusp.eq_north_of_ht h0₁
  have hs : φ₁.symm (BiSusp.north L₁) = x := by rw [← hN₁]; exact φ₁.left_inv hx₁
  have hN : BiSusp.north L₁ ∈ (φ₁.symm.trans φ₂).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · rw [OpenPartialHomeomorph.symm_source, ← hN₁]; exact φ₁.map_source hx₁
    · rw [mem_preimage, hs]; exact hx₂
  have h0 : BiSusp.ht ((φ₁.symm.trans φ₂) (BiSusp.north L₁)) = 0 := by
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hs]; exact h0₂
  exact Δ₁.degree_eq_of_isIso_north Δ₂ hN (hφ₁.symm.trans hφ₂) h0 hk

/-! ## 9. The hypotheses inhabited -/

/-- **Non-vacuity**: a circle `L` of degree `4` (the trivial holonomy `δ⁴`, at a de Sitter point)
and its suspension `𝔢(L)`, with the link at `−p̄` read through the flip — a non-identity
HS-isomorphism onto a neighbourhood of the apex of `𝔢(L⁻)`: the hypotheses of
`degree_eq_of_isApexLink` hold, and its conclusion reads `deg L = deg L⁻ = 4`. -/
theorem exists_isApexLink_south_degree_four :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      haveI := C.nonempty
      BiSusp.south L ∈ Δ.suspStructure.sing ∧ Δ.suspStructure.IsApexLink (BiSusp.south L) C.antipode ∧
        C.antipode.linkType.degree = 4 ∧ C.linkType.degree = C.antipode.linkType.degree := by
  obtain ⟨p, hp⟩ := HS.piece_nonempty (d := 2) (by norm_num) .deSitter
  obtain ⟨L, _, C, -, ht, -, -⟩ := exists_hasType_trivialHolonomy_four hp
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI := C.nonempty
  have hS : BiSusp.south L ∈ Δ.suspStructure.sing := Or.inr rfl
  have hlink : Δ.suspStructure.IsApexLink (BiSusp.south L) C.antipode :=
    ⟨Δ.antipode, (BiSusp.flip (S := L)).toOpenPartialHomeomorph, trivial, Δ.isIso_flip,
      by show BiSusp.ht (BiSusp.flip (BiSusp.south L)) = 0; rw [BiSusp.flip_south]; rfl⟩
  have hdeg : C.antipode.linkType.degree = 4 := by
    rw [C.linkType_antipode, LinkType.degree_antipode, GammaLinkCircle.hasType_iff.1 ht]; rfl
  exact ⟨L, inferInstance, C, Δ, hS, hlink, hdeg,
    Δ.degree_eq_of_isApexLink hS hlink (by rw [hdeg]; norm_num)⟩

end GX
