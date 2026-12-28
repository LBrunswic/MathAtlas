import GX.BBS.HSAnnulusNormalForm

/-!
# Two de Sitter annuli with conjugate holonomies are isomorphic; the annulus of an elliptic circle of angle `θ` is the one of the suspension of `L_θ`

Research target `T-bbs-ds-annulus-iso` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N67 § 4), the second step towards `bbslem:surgery_key` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2950–3011). **No label is marked** (SCOPE (a)). 0 `sorry`, standard axioms only.

> Suppose that the circle of photons $C_+$ bounding the future hyperbolic part
> of $\Sigma$ carries an elliptic structure of angle $\theta$. (l.2953–2954)
>
> To prove that $e(D)$ embeds in $\mathcal P_\theta$ it is
> sufficient to prove that $D$ is isometric to the de Sitter part of the
> HS sphere $\Sigma_\theta$ that is the link of a singular point of
> $\mathcal P_\theta$. Such de Sitter surface is the quotient of
> $\tilde{dS}_2$ under an elliptic transformation of $\tilde{SO}(2,1)$
> of angle $\theta$. (l.2964–2969)

## Main declarations

`A` is the HS-structure on `Σ = M`, `T` a de Sitter region, `Z` its circle of photons of sign `b` (`true` future), `Z₁` the other one, both with `GX.DeSitterSide.Hyps`; `(E, D)` a de Sitter-side pair of `Z`, `D (a + 1) = f (D a)`, `f ∈ G̃`; the same letters with a prime for a second surface, with the same `b`.

* **The isomorphism** `IsAnnulusIso A A' T Z Z₁ T' Z' Z₁' φ`, for `φ : closure T ≃ₜ closure T'`: `φ` maps `T` onto `T'`, `Z` onto `Z'`, `Z₁` onto `Z₁'`; near every `p ∈ closure T`, in every chart of `A` at `p` and every chart of `A'` at `φ p`, it is the restriction of one `G ∈ SO₀(1,2)`.
* **(1) Conjugate holonomies** `exists_iso`: if `f' = g f g⁻¹`, `g ∈ G̃`, such a `φ` exists, and it is `g` on the labels (`SendsLabels`): if `D' a' = g (D a)`, then `φ (E a) = E' a'`, and for `η = ±1` the `η`-leaf through `p ∈ T` ends at `E a` if and only if the one through `φ p` ends at `E' a'`.
  `exists_iso_of_form`: from two normal forms `GX.AnnulusNormalForm.IsAnnulusForm`, `φ (Ψ (x, y)) = Ψ' (g x, g y)`. `same_sense`: `D` and `D'` then both increase or both decrease.
* **The class of the circle** `HasSideHolonomy A T Z b f`: `f` is the holonomy of a pair of `Z` with `D` increasing. These `f` exist (`exists_hasSideHolonomy`), are one conjugacy class of `G̃` (`HasSideHolonomy.iff_conj`), are those of the other circle (`HasSideHolonomy.other`), and for a circle without singular point those of record,
  `GX.EndsProjective.HasHolonomy` (`hasSideHolonomy_iff_hasHolonomy`). `hasSideHolonomy_of_pair`: if `D` decreases, it is `f⁻¹`. `exists_iso_of_conj`: (1) in these terms.
* **« An elliptic structure of angle `θ` »** `IsEllipticOfAngle A T Z b θ`: such an `f` is elliptic or central, of real angle `θ` (`GX.GTilde.angle`, `angle δ = 2π`). Equivalently `R̃(θ) : x ↦ x + θ/2π` is one (`isEllipticOfAngle_iff_rot`); for a circle without singular point it is the angle of record `GX.EndsProjective.HasAngle` (`isEllipticOfAngle_iff_hasAngle`);
  `θ` is unique and positive (`IsEllipticOfAngle.unique`, `IsEllipticOfAngle.pos`). `exists_iso_of_angle`: two circles of the same angle have isomorphic annuli.
* **(2) The angle of a suspension** `hasSideHolonomy_susp`, `isEllipticOfAngle_susp`: for a circle `L` of cone angle `θ` (`GX.GammaLinkCircle.coneAngle`) over a time-like point, every circle of photons of `𝔢(L)` that has `Hyps` with a de Sitter region carries an elliptic structure of angle `θ`: `R̃(θ)` is a lifted holonomy. No factor `2`.
* **(3) The comparison** `exists_iso_susp`: `T` with two circles, `Z` of angle `θ`; then `closure T` is isomorphic to the closure of the de Sitter region of `𝔢(L)`, for every `L` of cone angle `θ` over a time-like point for which the two circles satisfy `Hyps`. **`iso_suspension`**: the form for the lemma: `Σ` a causally regular HS-sphere whose singular points are time-like (`IsRegularSphere`), `C₊` with an elliptic or central lifted holonomy of real angle `θ`, in the
  charts; then `θ > 0`, circles `L_θ` over points of `ℍ²₊` exist, and for each of them `closure T` is isomorphic to its analogue in `𝔢(L_θ)`, `C₊` to the future circle, `C₋` to the past one; no singular point is in the two closures.
* **(4) For the suspension of `φ`.** `IsAnnulusIso.exists_radius`: on lifted structures of `A` and `A'`, if `T` is open, `closure T` is compact and the two closures have no singular point, `ρ(q) c(φ q) = G a(q)` near every point of `closure T`, `ρ` continuous on `closure T`, `0 < m ≤ ρ ≤ m'`: the local condition of `GX.LiftedSingularHSStructure.IsScaledLiftedIso`, up to the two circles.
  `IsAnnulusIso.exists_isIso`: on the open `T`, `φ` is an HS-isomorphism of record, `GX.SingularHSStructure.IsIso`, if `T` and `T'` are open, `T` is not empty and they have no singular point.
* **Instances.** `instance_elliptic`: for every `θ > 0`, `p`, `p' ∈ ℍ²₊`, two suspensions of circles over `p` and over `p'`, with all the hypotheses of `iso_suspension`, the isomorphism of its conclusion and the factor `ρ`. `instance_hs2`: `HS²`, where `f = δ`, and the suspension of any circle of cone angle `2π` over a point of `ℍ²₊`, both signs `b`, with the hypotheses and the conclusion of `exists_iso_of_conj`.

## The proof

*(1)* By `GX.AnnulusNormalForm.exists_form`, `closure T` is the closed strip `{x − 1 ≤ y ≤ x}` modulo `(f, f)`, and `Ψ` is a quotient map; `(x, y) ↦ (g x, g y)` preserves the strip and its sides and carries the orbits of `f` to those of `g f g⁻¹`. In charts `Ψ = G · pt`, `Ψ' = G' · pt`, and `pt(g x, g y) = lor g · pt(x, y)`, so `φ` reads as `G' (lor g) G⁻¹`.

*(2)* (`hasSideHolonomy_susp`.) In a frame `p = κ e_t`; the half-line of `𝔢(L)` over `s ∈ ℝ` is spanned by `p` and `w(s)`, of space coordinate `|z(s)| e^{iΦ(s)}` with `Φ (s + 1) = Φ s + c`, `|c| = θ` (`GX.GammaLinkCircle.DevData.exists_angle`). It has exactly one photon of sign `b`, `[(±1, e^{iΦ(s)})]` (`arcPt_mem_bdPiece_iff`), of label `Φ(s)/2π` in `∂ℍ²₊`, `Φ(s)/2π + 1/2` in `∂ℍ²₋`. So `D (s + 1) = D s + c/2π`, and the
pair is run backwards if `c < 0`. Nothing distinguishes `θ < 2π`, `θ = 2π`, `θ > 2π`.

*(4)* `ρ` is the ratio of the norms of the two lifts read by `G`; it does not depend on the charts, since an element of `SO₀(1,2)` is determined near a point of `closure T` by its action on the open `T`.

## Hypothesis checklist

| roadmap (T-bbs-ds-annulus-iso) | here |
|---|---|
| « `(A, M, T, Z, b, E, D, f)` and `(A′, …, f′)` as in T-bbs-ds-annulus-normal-form » | ✓ `Hyps` for the two circles of `T` and of `T'`, any pairs; « no isolated photon in `frontier T` » not asked. If only one circle is given, `GX.AnnulusNormalForm.exists_other_circle` gives the other, when `T` has no singular point and `frontier T` no isolated photon |
| « `f′ = g f g⁻¹`, `g ∈ G̃` » | ✓ |
| « `φ : T ≃ₜ T′`, an isomorphism of HS-structures » | ✓ `IsAnnulusIso.region`, `reads`; `exists_isIso` |
| « sends the leaf over `x` to the leaf over `g x` » | ✓ `SendsLabels.leaf`, both foliations |
| « extends to `closure T ≃ₜ closure T′`, circles to circles of the same sign, light-like points allowed » | ✓ |
| « near every regular point of `closure T` whose image is regular … one element of `SO₀(1,2)` » | ✓ `IsAnnulusIso.reads` |
| « `C₊` an elliptic circle of real angle `θ > 0` » (l.2953–2954) | ✓ `IsEllipticOfAngle`, `HasHolonomy` in `iso_suspension`; ⚠ central holonomies included (SCOPE (b)); `θ > 0` is proved |
| « the suspension of an elliptic circle `L_θ` of cone angle `θ` » | ✓ every such circle over a point of `ℍ²₊` in `iso_suspension` |
| « causally regular HS-sphere containing only elliptic singularities » (l.2951–2952) | ✓ `IsRegularSphere`, the readings of `GX.EndsProjective.projective_isomorphism` |

## SCOPE (disclosed)

* **(a) What this is not.** `bbslem:surgery_key` is not proved here: neither the map on `e(Σ)` nor `𝒫_θ` is here; for `Σ` as in `IsRegularSphere`, with an elliptic or central lifted holonomy of real angle `θ` on `C₊`, both are in `GX.SurgeryKey.surgery_key`. That the de Sitter part of `Σ_θ` is a quotient of `d̃S₂` (l.2967–2969) is read as (2) with the normal form `GX.AnnulusNormalForm.IsAnnulusForm`; `d` (l.2971) and its properness are not used.
* **(b) « Elliptic » for `θ ∈ 2πℤ`.** The holonomy is then a power of `δ`, trivial in `PSL(2, ℝ)`, and not `GX.GTilde.IsElliptic`; it is included. The ellipticity is needed: a parabolic or hyperbolic `f` of degree `k` has the real angle `2πk` too (`GX.GTilde.angle_eq_of_delta_zpow_mul`), and is not conjugate to `R̃(2πk)`.
* **(c) Which structure on the circle.** `HasSideHolonomy` reads `Z` from the side of `T` (l.1907–1922). For a circle with light-like points this is not claimed to be the holonomy of the structure from the hyperbolic side; for a circle without singular point the two are read in the same charts.
* **(d) Singular points on the circles.** That `φ` sends a light-like singular point to a regular photon is not excluded; nothing is said on `φ` at such a point but the continuity. `T` itself has no singular point, by the two circles (`GX.EndsProjective.sing_eq_empty`). No instance of this file has a light-like point on a circle; `GX.LiteralSphere.exists_iso_model` (`GX.BBS.ThierryLiteralSphere`) compares a region with one light-like point on each circle to a suspension without any.
* **(e) The senses.** An element of `G̃` increases; so a pair with `D` increasing and one with `D'` decreasing never have conjugate holonomies (`same_sense`). Run one of them backwards (`isSidePair_reverse`). `D` increasing is the canonical orientation of l.729–737.
* **(f) The same sign `b`** on both sides. An isomorphism that exchanges the future and the past circles is not considered.
* **(g) « Isometric »** (l.2965) is in the charts: `G` is an isometry of `dS²`; no metric is written.
* **(h) Not stated:** that conversely isomorphic annuli have conjugate holonomies; the uniqueness of `φ`. The double of a triangle with one future and two past vertices (l.2844–2848) is an instance: `GX.HSTri.HSTriangle.isRegularSphere` (GX/Lorentz/HSTriangle.lean).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSAnnulusNormalForm`; the proof of `exists_iso_of_form` starts from a source compiled in the audit of T-bbs-ds-annulus-normal-form.
-/

noncomputable section

open Set Filter Topology
open scoped NNReal
open GX.LeafEndsRegular GX.RegionAnnulus GX.DeSitterSide GX.AnnulusNormalForm GX.EndsProjective
open GX.AnnulusFullTurn (IsDevPair BdDev signed regSetHomeo acot acot_mem acot_injective eq_acot_iff)
open GX.LeafSinkLight (conePt continuous_conePt)

namespace GX.AnnulusIso

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Two normal forms with conjugate holonomies -/

section Iso

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {A : SingularHSStructure M} {A' : SingularHSStructure M'} {T Z Z₁ : Set M} {T' Z' Z₁' : Set M'}
  {b : Bool} {E : ℝ → Z} {E₁ : ℝ → Z₁} {E' : ℝ → Z'} {E₁' : ℝ → Z₁'} {D D' : ℝ → ℝ} {f f' g : GTilde} {Ψ : ℝ × ℝ → M} {Ψ' : ℝ × ℝ → M'}

/-- **An isomorphism of closed de Sitter annuli**, `φ : closure T ≃ₜ closure T'`: it sends `T` onto `T'`, the circle `Z` onto `Z'` and `Z₁` onto `Z₁'`; and near every `p ∈ closure T`, in a chart `e` of `A` at `p` and a chart `e'` of `A'` at `φ p`,
it is the restriction of one element `G ∈ SO₀(1,2)`. At a point `p` where one of the two charts does not exist (`p` or `φ p` singular) the last clause says nothing. -/
structure IsAnnulusIso (A : SingularHSStructure M) (A' : SingularHSStructure M') (T Z Z₁ : Set M) (T' Z' Z₁' : Set M') (φ : closure T ≃ₜ closure T') : Prop where
  region : ∀ p, (φ p : M') ∈ T' ↔ (p : M) ∈ T
  circle : ∀ p, (φ p : M') ∈ Z' ↔ (p : M) ∈ Z
  circle' : ∀ p, (φ p : M') ∈ Z₁' ↔ (p : M) ∈ Z₁
  reads : ∀ p : closure T, ∀ e ∈ A.atlas, (p : M) ∈ e.source → ∀ e' ∈ A'.atlas, (φ p : M') ∈ e'.source → ∃ G : Causal.Flat.lorentz 2, ∀ᶠ q in 𝓝 p, e' (φ q) = G • e q

/-- **`φ` is `g` on the labels**, `g ∈ G̃`: the points and the leaves over `x = D a` go to the points and the leaves over `g x = D' a'`, on both circles; the leaves, for both foliations `η = ±1`, are given by their ends of sign `b`. -/
structure SendsLabels (A : SingularHSStructure M) (A' : SingularHSStructure M') (b : Bool) (E : ℝ → Z) (E₁ : ℝ → Z₁) (D : ℝ → ℝ) (E' : ℝ → Z') (E₁' : ℝ → Z₁') (D' : ℝ → ℝ)
    (g : GTilde) (φ : closure T ≃ₜ closure T') : Prop where
  photon : ∀ a a', D' a' = g (D a) → ∀ p : closure T, (p : M) = E a → (φ p : M') = E' a'
  photon' : ∀ a a', D' a' = g (D a) → ∀ p : closure T, (p : M) = E₁ a → (φ p : M') = E₁' a'
  leaf : ∀ η : ℝ, η ^ 2 = 1 → ∀ a a', D' a' = g (D a) → ∀ p : closure T, (p : M) ∈ T → (EndsAt A b η p (E a) ↔ EndsAt A' b η (φ p) (E' a'))

theorem conj_zpow_apply (h : f' = g * f * g⁻¹) (n : ℤ) (x : ℝ) : (f' ^ n) (g x) = g ((f ^ n) x) := by
  have : f' ^ n * g = g * f ^ n := by rw [h, conj_zpow]; group
  exact congrArg (fun k : GTilde => k x) this

theorem endsAt_unique [T2Space M] {η : ℝ} (hη : η ^ 2 = 1) {p z z' : M} (h : EndsAt A b η p z) (h' : EndsAt A b η p z') : z = z' := by
  cases b
  · exact futureEnd_unique ((pastEnd_iff_neg hη).1 h) ((pastEnd_iff_neg hη).1 h')
  · exact futureEnd_unique h h'

/-- The ends on `Z` of the two leaves through `Ψ (x, y)` are the photons `E a` with `D a` in the orbit of `x`, respectively of `y`. -/
theorem ends_iff [T2Space M] (h : IsAnnulusForm A T b E E₁ D f Ψ) (hE : IsPeriodicCover E) (hD : Function.Bijective D) (hf : ∀ a, D (a + 1) = f (D a)) {w : ℝ × ℝ} (hw : w ∈ strip) (a : ℝ) :
    (EndsAt A b (leafSign b) (Ψ w) (E a) ↔ ∃ n : ℤ, D a = (f ^ n) w.1) ∧ (EndsAt A b (-leafSign b) (Ψ w) (E a) ↔ ∃ n : ℤ, D a = (f ^ n) w.2) := by
  have key : ∀ (η y : ℝ), η ^ 2 = 1 → (∀ a, D a = y → EndsAt A b η (Ψ w) (E a)) → (EndsAt A b η (Ψ w) (E a) ↔ ∃ n : ℤ, D a = (f ^ n) y) := fun η y hη hy => by
    obtain ⟨a₀, rfl⟩ := hD.2 y
    constructor
    · intro h1
      obtain ⟨n, rfl⟩ := hE.fiber a₀ a (Subtype.ext (endsAt_unique hη (hy a₀ rfl) h1))
      exact ⟨n, apply_add_int_of_add_one hf n a₀⟩
    · rintro ⟨n, hn⟩
      rw [← apply_add_int_of_add_one hf n a₀] at hn
      obtain rfl := hD.1 hn
      rw [hE.add_int]; exact hy a₀ rfl
  exact ⟨key _ _ (leafSign_sq b) fun a ha => (h.leaf w hw a ha).1, key _ _ (by rw [neg_sq, leafSign_sq]) fun a ha => h.leaf_neg w hw a ha⟩

/-- **Two normal forms with conjugate holonomies**: the map `Ψ (x, y) ↦ Ψ' (g x, g y)` is an isomorphism of the closed annuli. -/
theorem exists_iso_of_form [T2Space M] [T2Space M'] (h : IsAnnulusForm A T b E E₁ D f Ψ) (h' : IsAnnulusForm A' T' b E' E₁' D' f' Ψ') (hE : IsPeriodicCover E) (hE₁ : Function.Surjective E₁)
    (hE' : IsPeriodicCover E') (hE₁' : Function.Surjective E₁') (hD : Function.Bijective D) (hD' : Function.Bijective D') (hf : ∀ a, D (a + 1) = f (D a)) (hf' : ∀ a, D' (a + 1) = f' (D' a))
    (hg : f' = g * f * g⁻¹) :
    ∃ φ : closure T ≃ₜ closure T', IsAnnulusIso A A' T Z Z₁ T' Z' Z₁' φ ∧ SendsLabels A A' b E E₁ D E' E₁' D' g φ ∧
      ∀ (w : ℝ × ℝ) (hw : w ∈ closedStrip), (φ ⟨Ψ w, h.mapsTo_closed hw⟩ : M') = Ψ' (g w.1, g w.2) := by
  have hgi : ∀ x, g (g⁻¹ x) = x := fun x => congrArg (fun k : GTilde => k x) (mul_inv_cancel g)
  have hig : ∀ x, g⁻¹ (g x) = x := fun x => congrArg (fun k : GTilde => k x) (inv_mul_cancel g)
  let r := h.mapsTo_closed.restrict Ψ closedStrip (closure T)
  let r' := h'.mapsTo_closed.restrict Ψ' closedStrip (closure T')
  have hr : Function.Surjective r := fun z => by obtain ⟨w, hw, h1⟩ := h.surjOn_closed z.2; exact ⟨⟨w, hw⟩, Subtype.ext h1⟩
  have hr' : Function.Surjective r' := fun z => by obtain ⟨w, hw, h1⟩ := h'.surjOn_closed z.2; exact ⟨⟨w, hw⟩, Subtype.ext h1⟩
  have hq : IsQuotientMap r := h.homeo_closed.isOpenMap.isQuotientMap h.homeo_closed.continuous hr
  have hq' : IsQuotientMap r' := h'.homeo_closed.isOpenMap.isQuotientMap h'.homeo_closed.continuous hr'
  let γ : closedStrip ≃ₜ closedStrip :=
    { toFun := fun w => ⟨(g w.1.1, g w.1.2), (apply_mem_strip g).2 w.2⟩
      invFun := fun w => ⟨(g⁻¹ w.1.1, g⁻¹ w.1.2), (apply_mem_strip g⁻¹).2 w.2⟩
      left_inv := fun w => Subtype.ext (Prod.ext (hig _) (hig _))
      right_inv := fun w => Subtype.ext (Prod.ext (hgi _) (hgi _))
      continuous_toFun := by
        have := GTilde.continuous g
        exact Continuous.subtype_mk (by fun_prop) _
      continuous_invFun := by
        have := GTilde.continuous g⁻¹
        exact Continuous.subtype_mk (by fun_prop) _ }
  have key : ∀ w w', r w = r w' ↔ r' (γ w) = r' (γ w') := fun w w' => by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    refine (h.eq_iff _ w.2 _ w'.2).trans (Iff.trans (exists_congr fun n => ?_) (h'.eq_iff _ (γ w).2 _ (γ w').2).symm)
    show _ ↔ ((g w'.1.1, g w'.1.2) : ℝ × ℝ) = ((f' ^ n) (g w.1.1), (f' ^ n) (g w.1.2))
    rw [conj_zpow_apply hg, conj_zpow_apply hg]
    have hi := (GTilde.strictMono g).injective
    simp only [Prod.ext_iff, hi.eq_iff]
  let s := Function.surjInv hr
  let s' := Function.surjInv hr'
  have hs : ∀ z, r (s z) = z := Function.surjInv_eq hr
  have hs' : ∀ z, r' (s' z) = z := Function.surjInv_eq hr'
  have e1 : ∀ w, r' (γ (s (r w))) = r' (γ w) := fun w => (key _ _).1 (hs _)
  have e2 : ∀ w, r (γ.symm (s' (r' w))) = r (γ.symm w) := fun w => (key _ _).2 (by simp only [Homeomorph.apply_symm_apply]; exact hs' _)
  let φ : closure T ≃ₜ closure T' :=
    { toFun := fun z => r' (γ (s z))
      invFun := fun z => r (γ.symm (s' z))
      left_inv := fun z => by show r (γ.symm (s' (r' _))) = z; rw [e2, γ.symm_apply_apply, hs]
      right_inv := fun z => by show r' (γ (s (r _))) = z; rw [e1, γ.apply_symm_apply, hs']
      continuous_toFun := hq.continuous_iff.2 ((h'.homeo_closed.continuous.comp γ.continuous).congr fun w => (e1 w).symm)
      continuous_invFun := hq'.continuous_iff.2 ((h.homeo_closed.continuous.comp γ.symm.continuous).congr fun w => (e2 w).symm) }
  have hφ : ∀ w, φ (r w) = r' (γ w) := e1
  have hφv : ∀ (w : ℝ × ℝ) (hw : w ∈ closedStrip) (p : closure T), (p : M) = Ψ w → (φ p : M') = Ψ' (g w.1, g w.2) := fun w hw p hp => by
    obtain rfl : p = r ⟨w, hw⟩ := Subtype.ext hp
    exact congrArg Subtype.val (hφ ⟨w, hw⟩)
  have hφs : ∀ (w : ℝ × ℝ) (hw : w ∈ closedStrip) (p : closure T), (φ p : M') = Ψ' w → (p : M) = Ψ (g⁻¹ w.1, g⁻¹ w.2) := fun w hw p hp => by
    have h1 : φ p = φ (r (γ.symm ⟨w, hw⟩)) := by rw [hφ, γ.apply_symm_apply]; exact Subtype.ext hp
    exact congrArg Subtype.val (φ.injective h1)
  have hd : ∀ x : ℝ, (x, x) ∈ closedStrip := fun x => ⟨by simp only; linarith, le_rfl⟩
  have hd' : ∀ x : ℝ, (x, x - 1) ∈ closedStrip := fun x => ⟨le_rfl, by simp only; linarith⟩
  have ph : ∀ a a', D' a' = g (D a) → ∀ p : closure T, (p : M) = E a → (φ p : M') = E' a' := fun a a' ha p hp => by
    rw [hφv _ (hd (D a)) p (by rw [h.side, hp]), ← h'.side, ha]
  have ph' : ∀ a a', D' a' = g (D a) → ∀ p : closure T, (p : M) = E₁ a → (φ p : M') = E₁' a' := fun a a' ha p hp => by
    rw [hφv _ (hd' (D a)) p (by rw [h.side', hp]), ← h'.side', ha, apply_sub_one]
  refine ⟨φ, ⟨fun p => ⟨fun hp => ?_, fun hp => ?_⟩, fun p => ⟨fun hp => ?_, fun hp => ?_⟩, fun p => ⟨fun hp => ?_, fun hp => ?_⟩, fun p e he hp e' he' hp' => ?_⟩,
    ⟨ph, ph', fun η hη a a' ha p hp => ?_⟩, fun w hw => hφv w hw _ rfl⟩
  · obtain ⟨w, hw, h1⟩ := h'.surjOn hp
    rw [hφs w (strip_subset hw) p h1.symm]; exact h.mapsTo ((apply_mem_strip g⁻¹).1 hw)
  · obtain ⟨w, hw, h1⟩ := h.surjOn hp
    rw [hφv w (strip_subset hw) p h1.symm]; exact h'.mapsTo ((apply_mem_strip g).1 hw)
  · obtain ⟨a', ha'⟩ := hE'.surjective ⟨_, hp⟩
    obtain ⟨a, ha⟩ := hD.2 (g⁻¹ (D' a'))
    rw [hφs _ (hd (D' a')) p (by rw [h'.side, ha']), ← ha, h.side]; exact (E a).2
  · obtain ⟨a, ha⟩ := hE.surjective ⟨_, hp⟩
    obtain ⟨a', ha'⟩ := hD'.2 (g (D a))
    rw [ph a a' ha' p (by rw [ha])]; exact (E' a').2
  · obtain ⟨a', ha'⟩ := hE₁' ⟨_, hp⟩
    obtain ⟨a, ha⟩ := hD.2 (g⁻¹ (D' a'))
    rw [hφs _ (hd' (D' a')) p (by rw [h'.side', ha'])]
    simp only
    rw [apply_sub_one, ← ha, h.side']; exact (E₁ a).2
  · obtain ⟨a, ha⟩ := hE₁ ⟨_, hp⟩
    obtain ⟨a', ha'⟩ := hD'.2 (g (D a))
    rw [ph' a a' ha' p (by rw [ha])]; exact (E₁' a').2
  · obtain ⟨w, rfl⟩ := hr p
    rw [hφ] at hp'
    obtain ⟨G, hG⟩ := h.reads w w.2 e he hp
    obtain ⟨G', hG'⟩ := h'.reads _ (γ w).2 e' he' hp'
    refine ⟨G' * ConeRecutCircle.lor g * G⁻¹, ?_⟩
    rw [← h.homeo_closed.map_nhds_eq, eventually_map]
    have a1 : ∀ᶠ w' : closedStrip in 𝓝 w, e (Ψ w') = G • labelPt b w' := by
      rw [nhds_subtype_eq_comap, ← comap_nhdsWithin_range, Subtype.range_coe]; exact hG.comap _
    have a2 : ∀ᶠ w' : closedStrip in 𝓝 (γ w), e' (Ψ' w') = G' • labelPt b w' := by
      rw [nhds_subtype_eq_comap, ← comap_nhdsWithin_range, Subtype.range_coe]; exact hG'.comap _
    filter_upwards [a1, γ.continuous.continuousAt.eventually a2] with w' h1 h2
    have h3 : e' (φ (r w')) = G' • labelPt b (γ w') := by rw [hφ]; exact h2
    refine h3.trans ?_
    show G' • labelPt b (g w'.1.1, g w'.1.2) = _ • e (Ψ w')
    rw [h1, labelPt_apply b g w'.2, mul_smul, mul_smul, inv_smul_smul]
  · obtain ⟨w, hw, h1⟩ := h.surjOn hp
    rw [hφv w (strip_subset hw) p h1.symm, ← h1]
    have k := ends_iff h hE hD hf hw a
    have k' := ends_iff h' hE' hD' hf' ((apply_mem_strip g).1 hw) a'
    have hx : ∀ x, (∃ n : ℤ, D a = (f ^ n) x) ↔ ∃ n : ℤ, D' a' = (f' ^ n) (g x) := fun x => exists_congr fun n => by
      rw [ha, conj_zpow_apply hg, (GTilde.strictMono g).injective.eq_iff]
    have hη' : η = leafSign b ∨ η = -leafSign b := by
      have := leafSign_sq b
      exact sq_eq_sq_iff_eq_or_eq_neg.1 (hη.trans this.symm)
    rcases hη' with rfl | rfl
    · rw [k.1, k'.1, hx]
    · rw [k.2, k'.2, hx]

end Iso

/-! ## 2. The holonomy of a circle, from the side of `T` -/

section Holonomy

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {A : SingularHSStructure M} {A' : SingularHSStructure M'} {T Z Z₁ : Set M} {T' Z' Z₁' : Set M'}
  {b : Bool} {E : ℝ → Z} {E' : ℝ → Z'} {D D' : ℝ → ℝ} {f f' g : GTilde} {θ θ' : ℝ}

/-- **`f ∈ G̃` is a lifted holonomy of the circle `Z`, from the side of `T`**, for the canonical orientation (l.729–737): `D (a + 1) = f (D a)` for a de Sitter-side pair `(E, D)` with `D` increasing. The points of `Z` may be singular. -/
def HasSideHolonomy (A : SingularHSStructure M) (T Z : Set M) (b : Bool) (f : GTilde) : Prop :=
  ∃ (E : ℝ → Z) (D : ℝ → ℝ), IsSidePair A T Z b E D ∧ StrictMono D ∧ ∀ a, D (a + 1) = f (D a)

theorem hasSideHolonomy_iff (h : Hyps A T Z b) : letI := sideChartedSpace h
    HasSideHolonomy A T Z b f ↔ HasLiftedHolonomy Z f := by
  letI := sideChartedSpace h
  constructor
  · rintro ⟨E, D, hP, hm, hf⟩
    obtain ⟨h1, h2, h3⟩ := (isSidePair_iff_isDevPair h).1 hP
    exact ⟨E, D, h1, h2, hm, h3, hf⟩
  · rintro ⟨E, D, h1, h2, hm, h3, hf⟩
    exact ⟨E, D, (isSidePair_iff_isDevPair h).2 ⟨h1, h2, h3⟩, hm, hf⟩

theorem exists_hasSideHolonomy (h : Hyps A T Z b) : ∃ f, HasSideHolonomy A T Z b f := by
  letI := sideChartedSpace h
  haveI := side_hasGroupoid h
  obtain ⟨f, hf⟩ := exists_hasLiftedHolonomy h.circle
  exact ⟨f, (hasSideHolonomy_iff h).2 hf⟩

/-- **The lifted holonomies of one circle are one conjugacy class of `G̃`.** -/
theorem HasSideHolonomy.iff_conj (h : Hyps A T Z b) (hf : HasSideHolonomy A T Z b f) : HasSideHolonomy A T Z b f' ↔ ∃ g : GTilde, f' = g * f * g⁻¹ := by
  letI := sideChartedSpace h
  haveI := side_hasGroupoid h
  constructor
  · exact fun hf' => ((hasSideHolonomy_iff h).1 hf).conj ((hasSideHolonomy_iff h).1 hf')
  · rintro ⟨g, rfl⟩
    obtain ⟨E, D, hP, hm, hf⟩ := hf
    obtain ⟨h1, h2, h3⟩ := (isSidePair_iff_isDevPair h).1 hP
    refine ⟨E, fun a => g (D a), (isSidePair_iff_isDevPair h).2 ⟨h1, (GTilde.continuous g).comp h2, fun s => ?_⟩, (GTilde.strictMono g).comp hm, fun a => ?_⟩
    · obtain ⟨k, hk⟩ := h3 s
      refine ⟨GTilde.toPSL g * k, hk.mono fun s' h4 => ?_⟩
      rw [mul_smul, ← h4]
      exact GTilde.proj_apply g _
    · have h4 := conj_zpow_apply (f' := g * f * g⁻¹) (g := g) (f := f) rfl 1 (D a)
      rw [zpow_one, zpow_one] at h4
      show g (D (a + 1)) = (g * f * g⁻¹) (g (D a))
      rw [hf, h4]

/-- For a circle without singular point these are the lifted holonomies of record, `GX.EndsProjective.HasHolonomy`, read in the charts of `A` along `Z`. -/
theorem hasSideHolonomy_iff_hasHolonomy (h : Hyps A T Z b) (hns : ∀ z ∈ Z, z ∉ A.sing) : HasSideHolonomy A T Z b f ↔ HasHolonomy A Z f := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  constructor
  · rintro ⟨E, D, hP, hm, hf⟩
    obtain ⟨hC, h1, h2, h3⟩ := (isSidePair_iff_isDev h hns).1 hP
    exact ⟨hC, _, D, h1, h2, hm, h3, hf⟩
  · rintro ⟨hC, E, D, h1, h2, hm, h3, hf⟩
    exact ⟨_, D, (isDev_iff_isSidePair h hns).1 ⟨hC, h1, h2, h3⟩, hm, hf⟩

/-- **A pair run backwards.** -/
theorem isSidePair_reverse (h : Hyps A T Z b) (hP : IsSidePair A T Z b E D) : IsSidePair A T Z b (E ∘ Neg.neg) (D ∘ Neg.neg) := by
  letI := sideChartedSpace h
  haveI := side_hasGroupoid h
  obtain ⟨h1, h2, h3⟩ := (isSidePair_iff_isDevPair h).1 hP
  exact (isSidePair_iff_isDevPair h).2 ⟨h1.comp_neg, h2.comp continuous_neg, h3.comp_continuous continuous_neg⟩

/-- **The two senses**: for every pair with `D (a + 1) = f (D a)`, `f` is a lifted holonomy of `Z` if `D` increases, and `f⁻¹` is one if `D` decreases. -/
theorem hasSideHolonomy_of_pair (h : Hyps A T Z b) (hP : IsSidePair A T Z b E D) (hf : ∀ a, D (a + 1) = f (D a)) :
    (StrictMono D ∧ HasSideHolonomy A T Z b f) ∨ (StrictAnti D ∧ HasSideHolonomy A T Z b f⁻¹) := by
  rcases hP.cont.strictMono_of_inj (injective_of_isOpenMap_real hP.cont (hP.isLocalHomeomorph h).isOpenMap) with hm | hm
  · exact Or.inl ⟨hm, E, D, hP, hm, hf⟩
  · exact Or.inr ⟨hm, _, _, isSidePair_reverse h hP, fun x y hxy => hm (neg_lt_neg hxy), ConeRecutCircle.apply_neg_add_one hf⟩

/-- **« An elliptic structure of angle `θ` »** (l.2953–2954) on the circle `Z`, from the side of `T`: a lifted holonomy is elliptic, or central (`θ ∈ 2πℤ`), of real angle `θ` (`GX.GTilde.angle`, `angle δ = 2π`). -/
def IsEllipticOfAngle (A : SingularHSStructure M) (T Z : Set M) (b : Bool) (θ : ℝ) : Prop :=
  ∃ f, HasSideHolonomy A T Z b f ∧ (GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) ∧ GTilde.angle f = θ

theorem isElliptic_or_central_rot (θ : ℝ) : GTilde.IsElliptic (GTilde.rot θ) ∨ GTilde.toPSL (GTilde.rot θ) = 1 := by
  by_cases hs : Real.sin (θ / 2) = 0
  · refine Or.inr ?_
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
    have h1 : GTilde.rot θ = GTilde.delta ^ n := GTilde.ext' fun x => by
      rw [GTilde.rot_apply, GTilde.delta_zpow_apply, show θ = 2 * (n * Real.pi) by linarith]
      field_simp
    have h2 : GTilde.delta ^ n ∈ GTilde.toPSL.ker := by rw [GTilde.ker_toPSL]; exact Subgroup.zpow_mem_zpowers _ n
    rw [h1]; exact h2
  · refine Or.inl ?_
    show PSL2.trSq _ < 4
    rw [GTilde.toPSL_rot, PSL2.trSq_mk, Matrix.trace_fin_two]
    show (Real.cos (θ / 2) + Real.cos (θ / 2)) ^ 2 < 4
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2), sq_pos_of_ne_zero hs]

/-- It is the same that `R̃(θ) : x ↦ x + θ/2π` be a lifted holonomy. -/
theorem isEllipticOfAngle_iff_rot (h : Hyps A T Z b) : IsEllipticOfAngle A T Z b θ ↔ HasSideHolonomy A T Z b (GTilde.rot θ) := by
  constructor
  · rintro ⟨f, hf, he, rfl⟩
    obtain ⟨k, hk⟩ := GTilde.isRotLift_angle he
    refine (hf.iff_conj h).2 ⟨k⁻¹, ?_⟩
    conv_rhs => rw [hk]
    group
  · exact fun hf => ⟨_, hf, isElliptic_or_central_rot θ, GTilde.angle_rot θ⟩

/-- In the words of the record, for a circle without singular point: a lifted holonomy in the charts of `A` (`HasHolonomy`) is elliptic or central, and the angle of the circle (`HasAngle`) is `θ`. -/
theorem isEllipticOfAngle_iff_hasAngle (h : Hyps A T Z b) (hns : ∀ z ∈ Z, z ∉ A.sing) :
    IsEllipticOfAngle A T Z b θ ↔ (∃ f, HasHolonomy A Z f ∧ (GTilde.IsElliptic f ∨ GTilde.toPSL f = 1)) ∧ HasAngle A Z θ := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  constructor
  · rintro ⟨f, hf, he, rfl⟩
    have h1 := (hasSideHolonomy_iff_hasHolonomy h hns).1 hf
    obtain ⟨hC, h2⟩ := h1
    exact ⟨⟨f, ⟨hC, h2⟩, he⟩, hC, f, h2, rfl⟩
  · rintro ⟨⟨f, ⟨hC, hf⟩, he⟩, hC', hθ⟩
    letI := hC.rp1ChartedSpace
    haveI := hC.rp1_hasGroupoid
    exact ⟨f, (hasSideHolonomy_iff_hasHolonomy h hns).2 ⟨hC, hf⟩, he, HasRealAngle.unique (L := AnnulusFullTurn.regSet A Z) ⟨f, hf, rfl⟩ hθ⟩

/-- **The angle is unique and positive.** -/
theorem IsEllipticOfAngle.unique (h : Hyps A T Z b) (h1 : IsEllipticOfAngle A T Z b θ) (h2 : IsEllipticOfAngle A T Z b θ') : θ = θ' := by
  obtain ⟨g, hg⟩ := (((isEllipticOfAngle_iff_rot h).1 h1).iff_conj h).1 ((isEllipticOfAngle_iff_rot h).1 h2)
  rw [← GTilde.angle_rot θ', hg, GTilde.angle_conj, GTilde.angle_rot]

theorem IsEllipticOfAngle.pos (h : Hyps A T Z b) (h1 : IsEllipticOfAngle A T Z b θ) : 0 < θ := by
  obtain ⟨E, D, hP, hm, hf⟩ := (isEllipticOfAngle_iff_rot h).1 h1
  have h2 := hm (lt_add_one (0 : ℝ))
  rw [hf, GTilde.rot_apply] at h2
  have h3 : 0 < θ / (2 * Real.pi) := by linarith
  exact (div_pos_iff_of_pos_right (by positivity)).1 h3

/-- **The other circle of `T` has the same lifted holonomies.** -/
theorem HasSideHolonomy.other (h : Hyps A T Z b) (h₁ : Hyps A T Z₁ (!b)) (hf : HasSideHolonomy A T Z b f) : HasSideHolonomy A T Z₁ (!b) f := by
  obtain ⟨E, D, hP, hm, hf⟩ := hf
  obtain ⟨E₁, -, hP₁⟩ := exists_ends h h₁ hP
  exact ⟨E₁, D, hP₁, hm, hf⟩

theorem bijective_of_two [T2Space M] (h : Hyps A T Z b) (h₁ : Hyps A T Z₁ (!b)) (hP : IsSidePair A T Z b E D) : Function.Bijective D := by
  obtain ⟨E₁, hEn, -⟩ := exists_ends h h₁ hP
  have ho := (hP.isLocalHomeomorph h).isOpenMap
  exact ⟨injective_of_isOpenMap_real hP.cont ho, hEn.between.surjective hP.cover hP.reads hP.cont ho⟩

/-! ## 3. The isomorphism -/

/-- **Two de Sitter annuli with conjugate holonomies are isomorphic**, for given pairs. `T` a region with two circles `Z` (sign `b`) and `Z₁`, `(E, D)` a pair of `Z`, `D (a + 1) = f (D a)`; the same for `T'`; `f' = g f g⁻¹`. Then there is an isomorphism `φ` of `closure T`
onto `closure T'` that is `g` on the labels, for some pairs `(E₁, D)`, `(E₁', D')` of the other circles. -/
theorem exists_iso (h : Hyps A T Z b) (h₁ : Hyps A T Z₁ (!b)) (h' : Hyps A' T' Z' b) (h₁' : Hyps A' T' Z₁' (!b)) (hP : IsSidePair A T Z b E D) (hP' : IsSidePair A' T' Z' b E' D')
    (hf : ∀ a, D (a + 1) = f (D a)) (hf' : ∀ a, D' (a + 1) = f' (D' a)) (hg : f' = g * f * g⁻¹) :
    ∃ (E₁ : ℝ → Z₁) (E₁' : ℝ → Z₁') (φ : closure T ≃ₜ closure T'), IsSidePair A T Z₁ (!b) E₁ D ∧ IsSidePair A' T' Z₁' (!b) E₁' D' ∧
      IsAnnulusIso A A' T Z Z₁ T' Z' Z₁' φ ∧ SendsLabels A A' b E E₁ D E' E₁' D' g φ := by
  haveI := h.surface.1.t2Space
  haveI := h'.surface.1.t2Space
  obtain ⟨E₁, Ψ, hP₁, hΨ⟩ := exists_form h h₁ hP hf
  obtain ⟨E₁', Ψ', hP₁', hΨ'⟩ := exists_form h' h₁' hP' hf'
  obtain ⟨φ, k1, k2, -⟩ := exists_iso_of_form hΨ hΨ' hP.cover hP₁.cover.surjective hP'.cover hP₁'.cover.surjective (bijective_of_two h h₁ hP) (bijective_of_two h' h₁' hP') hf hf' hg
  exact ⟨E₁, E₁', φ, hP₁, hP₁', k1, k2⟩

/-- An element `g ∈ G̃` is increasing, so under the hypotheses of `exists_iso` the two developing maps `D`, `D'` have the same sense: both increase or both decrease. -/
theorem same_sense (h : Hyps A T Z b) (h₁ : Hyps A T Z₁ (!b)) (h' : Hyps A' T' Z' b) (h₁' : Hyps A' T' Z₁' (!b)) (hP : IsSidePair A T Z b E D) (hP' : IsSidePair A' T' Z' b E' D')
    (hf : ∀ a, D (a + 1) = f (D a)) (hf' : ∀ a, D' (a + 1) = f' (D' a)) (hg : f' = g * f * g⁻¹) : (StrictMono D ∧ StrictMono D') ∨ (StrictAnti D ∧ StrictAnti D') := by
  haveI := h.surface.1.t2Space
  haveI := h'.surface.1.t2Space
  have s1 := holonomy_sign (bijective_of_two h h₁ hP).2 hf
  have s2 := holonomy_sign (bijective_of_two h' h₁' hP').2 hf'
  have h1 : f' (g 0) = g (f 0) := by simpa using conj_zpow_apply hg 1 0
  have hm := GTilde.strictMono g
  rcases hasSideHolonomy_of_pair h hP hf with ⟨k, -⟩ | ⟨k, -⟩ <;> rcases hasSideHolonomy_of_pair h' hP' hf' with ⟨k', -⟩ | ⟨k', -⟩
  · exact Or.inl ⟨k, k'⟩
  · have a1 := hm (s1.1 k 0)
    have a2 := s2.2 k' (g 0)
    rw [h1] at a2; exact absurd a1 a2.not_gt
  · have a1 := hm (s1.2 k 0)
    have a2 := s2.1 k' (g 0)
    rw [h1] at a2; exact absurd a1 a2.not_gt
  · exact Or.inr ⟨k, k'⟩

/-- **The same for the circles**: a lifted holonomy of `Z` and one of `Z'` are conjugate in `G̃`. -/
theorem exists_iso_of_conj (h : Hyps A T Z b) (h₁ : Hyps A T Z₁ (!b)) (h' : Hyps A' T' Z' b) (h₁' : Hyps A' T' Z₁' (!b)) (hf : HasSideHolonomy A T Z b f) (hf' : HasSideHolonomy A' T' Z' b f')
    (hg : ∃ g : GTilde, f' = g * f * g⁻¹) : ∃ φ : closure T ≃ₜ closure T', IsAnnulusIso A A' T Z Z₁ T' Z' Z₁' φ := by
  obtain ⟨E, D, hP, -, hf⟩ := hf
  obtain ⟨E', D', hP', -, hf'⟩ := hf'
  obtain ⟨g, hg⟩ := hg
  obtain ⟨-, -, φ, -, -, h1, -⟩ := exists_iso h h₁ h' h₁' hP hP' hf hf' hg
  exact ⟨φ, h1⟩

/-- **Two circles with an elliptic structure of the same angle**, `θ ∈ 2πℤ` included, have isomorphic annuli. -/
theorem exists_iso_of_angle (h : Hyps A T Z b) (h₁ : Hyps A T Z₁ (!b)) (h' : Hyps A' T' Z' b) (h₁' : Hyps A' T' Z₁' (!b)) (hθ : IsEllipticOfAngle A T Z b θ) (hθ' : IsEllipticOfAngle A' T' Z' b θ) :
    ∃ φ : closure T ≃ₜ closure T', IsAnnulusIso A A' T Z Z₁ T' Z' Z₁' φ := by
  obtain ⟨f, hf, he, e⟩ := hθ
  obtain ⟨f', hf', he', e'⟩ := hθ'
  exact exists_iso_of_conj h h₁ h' h₁' hf hf' (GTilde.exists_conj_of_angle_eq he he' (e.trans e'.symm))

/-- **On the open annulus**: an isomorphism of closed annuli, `T` and `T'` open and without singular point, `T` not empty, is, on `T`, an HS-isomorphism of record `GX.SingularHSStructure.IsIso` onto `T'`. -/
theorem IsAnnulusIso.exists_isIso {φ : closure T ≃ₜ closure T'} (h : IsAnnulusIso A A' T Z Z₁ T' Z' Z₁' φ) (hT : IsOpen T) (hT' : IsOpen T') (hne : T.Nonempty)
    (hs : T ∩ A.sing = ∅) (hs' : T' ∩ A'.sing = ∅) :
    ∃ Φ : OpenPartialHomeomorph M M', Φ.source = T ∧ Φ.target = T' ∧ A.IsIso A' Φ ∧ ∀ p : closure T, (p : M) ∈ T → Φ p = φ p := by
  classical
  obtain ⟨p₀, hp₀⟩ := hne
  set P₀ : closure T := ⟨p₀, subset_closure hp₀⟩
  let F : M → M' := fun p => if hp : p ∈ closure T then φ ⟨p, hp⟩ else φ P₀
  let F' : M' → M := fun p => if hp : p ∈ closure T' then φ.symm ⟨p, hp⟩ else P₀
  have hF : ∀ p : closure T, F p = φ p := fun p => by simp only [F, dif_pos p.2]
  have hF' : ∀ p : closure T', F' p = φ.symm p := fun p => by simp only [F', dif_pos p.2]
  have hm : ∀ p ∈ T, F p ∈ T' := fun p hp => by
    rw [hF ⟨p, subset_closure hp⟩]; exact (h.region _).2 hp
  have hm' : ∀ p ∈ T', F' p ∈ T := fun p hp => by
    rw [hF' ⟨p, subset_closure hp⟩]
    refine (h.region _).1 ?_
    rw [φ.apply_symm_apply]; exact hp
  have hl : ∀ p ∈ T, F' (F p) = p := fun p hp => by
    rw [hF ⟨p, subset_closure hp⟩, hF', φ.symm_apply_apply]
  have hr : ∀ p ∈ T', F (F' p) = p := fun p hp => by
    rw [hF' ⟨p, subset_closure hp⟩, hF, φ.apply_symm_apply]
  have hc : ContinuousOn F (closure T) := by
    rw [continuousOn_iff_continuous_restrict]
    exact (continuous_subtype_val.comp φ.continuous).congr fun p => (hF p).symm
  have hc' : ContinuousOn F' (closure T') := by
    rw [continuousOn_iff_continuous_restrict]
    exact (continuous_subtype_val.comp φ.symm.continuous).congr fun p => (hF' p).symm
  refine ⟨⟨⟨F, F', T, T', hm, hm', hl, hr⟩, hT, hT', hc.mono subset_closure, hc'.mono subset_closure⟩, rfl, rfl,
    ⟨fun p hp => iff_of_false (fun h1 => ?_) fun h1 => ?_, fun p hp _ e he hpe e' he' hpe' => ?_⟩, fun p _ => hF p⟩
  · exact (hs' ▸ (⟨hm p hp, h1⟩ : F p ∈ T' ∩ A'.sing) : F p ∈ (∅ : Set M'))
  · exact (hs ▸ (⟨hp, h1⟩ : p ∈ T ∩ A.sing) : p ∈ (∅ : Set M))
  · change F p ∈ e'.source at hpe'
    show ∃ G : Causal.Flat.lorentz 2, ∀ᶠ q in 𝓝 p, e' (F q) = G • e q
    rw [hF ⟨p, subset_closure hp⟩] at hpe'
    obtain ⟨G, hG⟩ := h.reads ⟨p, subset_closure hp⟩ e he hpe e' he' hpe'
    refine ⟨G, ?_⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at hG
    filter_upwards [hG, hT.mem_nhds hp] with q h1 h2
    rw [hF ⟨q, subset_closure h2⟩]
    exact h1 _ rfl

end Holonomy

/-! ## 4. The change of radius -/

section Radius

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {A : SingularHSStructure M} {A' : SingularHSStructure M'} {B : LiftedSingularHSStructure M} {B' : LiftedSingularHSStructure M'} {T Z Z₁ : Set M} {T' Z' Z₁' : Set M'}

/-- **`φ` on the lifts, with one bounded factor.** `B`, `B'` lifted structures of `A`, `A'`, `φ` an isomorphism of the closed annuli, `T` open, `closure T` compact and without singular point, `closure T'` without singular point. Then there is a continuous `ρ : closure T → ]0, ∞[`,
between two positive constants, such that near every `p`, in lifted charts `a` at `p` and `c` at `φ p`, `ρ(q) c(φ q) = G a(q)` for one `G ∈ SO₀(1,2)`: the condition of `GX.LiftedSingularHSStructure.IsScaledLiftedIso`, on `closure T`. -/
theorem IsAnnulusIso.exists_radius {φ : closure T ≃ₜ closure T'} (h : IsAnnulusIso A A' T Z Z₁ T' Z' Z₁' φ) (hB : B.toSingular = A) (hB' : B'.toSingular = A') (hT : IsOpen T) (hcpt : IsCompact (closure T))
    (hs : closure T ∩ A.sing = ∅) (hs' : closure T' ∩ A'.sing = ∅) :
    ∃ (ρ : closure T → ℝ≥0) (m m' : ℝ≥0), Continuous ρ ∧ 0 < m ∧ (∀ p, m ≤ ρ p ∧ ρ p ≤ m') ∧
      ∀ p : closure T, ∀ a ∈ B.atlas, (p : M) ∈ a.chart.source → ∀ c ∈ B'.atlas, (φ p : M') ∈ c.chart.source →
        ∃ G : Causal.Flat.lorentz 2, ∀ᶠ q in 𝓝 p, ((ρ q : ℝ≥0) : ℝ) • c.lift (φ q) = (G : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift q) := by
  subst hB hB'
  have ex : ∀ p : closure T, ∃ (a : LiftedChart M) (c : LiftedChart M') (G : Causal.Flat.lorentz 2), a ∈ B.atlas ∧ c ∈ B'.atlas ∧ (p : M) ∈ a.chart.source ∧ (φ p : M') ∈ c.chart.source ∧
      ∀ᶠ q in 𝓝 p, c.chart (φ q) = G • a.chart q := fun p => by
    obtain ⟨_, ⟨a, ha, rfl⟩, hpa⟩ := B.toSingular.exists_chart (x := (p : M)) fun hp => (hs ▸ (⟨p.2, hp⟩ : (p : M) ∈ closure T ∩ B.sing) : (p : M) ∈ (∅ : Set M))
    obtain ⟨_, ⟨c, hc, rfl⟩, hpc⟩ := B'.toSingular.exists_chart (x := (φ p : M')) fun hp => (hs' ▸ (⟨(φ p).2, hp⟩ : (φ p : M') ∈ closure T' ∩ B'.sing) : (φ p : M') ∈ (∅ : Set M'))
    obtain ⟨G, hG⟩ := h.reads p _ ⟨a, ha, rfl⟩ hpa _ ⟨c, hc, rfl⟩ hpc
    exact ⟨a, c, G, ha, hc, hpa, hpc, hG⟩
  choose a c G ha hc hpa hpc hG using ex
  have hval : Continuous fun q : closure T => (φ q : M') := continuous_subtype_val.comp φ.continuous
  -- one element is determined by a reading near a point of `closure T`
  have uniq : ∀ (p : closure T) (e : LiftedChart M), (p : M) ∈ e.chart.source → ∀ G G' : Causal.Flat.lorentz 2, (∀ᶠ q : closure T in 𝓝 p, G • e.chart (q : M) = G' • e.chart (q : M)) → G = G' := fun p e hpe G G' hq => by
    rw [nhds_subtype_eq_comap, eventually_comap] at hq
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (hq.and (e.chart.open_source.mem_nhds hpe))
    obtain ⟨q, hqU, hqT⟩ := mem_closure_iff.1 p.2 U hUo hpU
    refine HypExpDisc.lorentz_eq_of_eventually (σ := e.chart q) ?_
    rw [← e.chart.map_nhds_eq (hU q hqU).2, eventually_map]
    filter_upwards [(hUo.inter hT).mem_nhds ⟨hqU, hqT⟩] with y hy
    exact (hU y hy.1).1 ⟨y, subset_closure hy.2⟩ rfl
  -- the factor of one reading
  let R : closure T → ℝ := fun p => ‖((G p : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((a p).lift p)‖ / ‖(c p).lift (φ p)‖
  have ray : ∀ (q : closure T) (e : LiftedChart M) (e' : LiftedChart M') (K : Causal.Flat.lorentz 2), (q : M) ∈ e.chart.source → (φ q : M') ∈ e'.chart.source → e'.chart (φ q) = K • e.chart q →
      ∃ k : ℝ, 0 < k ∧ (K : 𝕄 ≃ₗ[ℝ] 𝕄) (e.lift q) = k • e'.lift (φ q) := fun q e e' K hq hq' hK => by
    have h1 := e.lift_ne q hq
    have h2 := e'.lift_ne _ hq'
    have h3 : (K : 𝕄 ≃ₗ[ℝ] 𝕄) (e.lift q) ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 h1
    rw [e.chart_eq_rayNormalize hq (HS.pole 2), e'.chart_eq_rayNormalize hq' (HS.pole 2), lorentz_smul_rayNormalize K h1] at hK
    have h4 := congrArg (Subtype.val) hK
    rw [coe_rayNormalize _ h2, coe_rayNormalize _ h3] at h4
    refine ⟨‖(K : 𝕄 ≃ₗ[ℝ] 𝕄) (e.lift q)‖ * ‖e'.lift (φ q)‖⁻¹, mul_pos (norm_pos_iff.2 h3) (inv_pos.2 (norm_pos_iff.2 h2)), ?_⟩
    rw [mul_smul, h4, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h3), one_smul]
  have main : ∀ p : closure T, ∀ e ∈ B.atlas, (p : M) ∈ e.chart.source → ∀ e' ∈ B'.atlas, (φ p : M') ∈ e'.chart.source → ∀ K : Causal.Flat.lorentz 2,
      (∀ᶠ q in 𝓝 p, e'.chart (φ q) = K • e.chart q) → ∀ᶠ q in 𝓝 p, 0 < R q ∧ R q • e'.lift (φ q) = (K : 𝕄 ≃ₗ[ℝ] 𝕄) (e.lift q) := fun p e he hpe e' he' hpe' K hK => by
    filter_upwards [hK.eventually_nhds, continuous_subtype_val.continuousAt.preimage_mem_nhds (e.chart.open_source.mem_nhds hpe),
      hval.continuousAt.preimage_mem_nhds (e'.chart.open_source.mem_nhds hpe')] with q h1 h2 h3
    change (q : M) ∈ e.chart.source at h2
    change (φ q : M') ∈ e'.chart.source at h3
    obtain ⟨g, hg⟩ := B.compatible e he (a q) (ha q) q ⟨h2, hpa q⟩
    obtain ⟨g', hg'⟩ := B'.compatible e' he' (c q) (hc q) (φ q) ⟨h3, hpc q⟩
    obtain ⟨k, hk, hkq⟩ := ray q e e' K h2 h3 h1.self_of_nhds
    have h4 : g' * K = G q * g := by
      refine uniq q e h2 _ _ ?_
      filter_upwards [h1, hG q, continuous_subtype_val.continuousAt.eventually hg, hval.continuousAt.eventually hg',
        continuous_subtype_val.continuousAt.preimage_mem_nhds (e.chart.open_source.mem_nhds h2), continuous_subtype_val.continuousAt.preimage_mem_nhds ((a q).chart.open_source.mem_nhds (hpa q)),
        hval.continuousAt.preimage_mem_nhds (e'.chart.open_source.mem_nhds h3), hval.continuousAt.preimage_mem_nhds ((c q).chart.open_source.mem_nhds (hpc q))] with y y1 y2 y3 y4 y5 y6 y7 y8
      rw [mul_smul, mul_smul, ← y1]
      have z1 : (a q).chart (y : M) = g • e.chart (y : M) := by
        rw [(a q).chart_eq_rayNormalize y6 (HS.pole 2), e.chart_eq_rayNormalize y5 (HS.pole 2), y3, lorentz_smul_rayNormalize g (e.lift_ne _ y5)]
      have z2 : (c q).chart (φ y : M') = g' • e'.chart (φ y : M') := by
        rw [(c q).chart_eq_rayNormalize y8 (HS.pole 2), e'.chart_eq_rayNormalize y7 (HS.pole 2), y4, lorentz_smul_rayNormalize g' (e'.lift_ne _ y7)]
      rw [← z1, ← z2, y2]
    have h5 : (G q : 𝕄 ≃ₗ[ℝ] 𝕄) ((a q).lift q) = k • (c q).lift (φ q) := by
      rw [hg.self_of_nhds, hg'.self_of_nhds]
      show ((G q * g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (e.lift q) = _
      rw [← h4, ← map_smul, ← hkq]; rfl
    have h6 : R q = k := by
      have := norm_ne_zero_iff.2 ((c q).lift_ne _ (hpc q))
      show ‖_‖ / ‖_‖ = k
      rw [h5, norm_smul, Real.norm_of_nonneg hk.le, mul_div_assoc, div_self this, mul_one]
    rw [h6]; exact ⟨hk, hkq.symm⟩
  have hpos : ∀ p, 0 < R p := fun p => ((main p _ (ha p) (hpa p) _ (hc p) (hpc p) _ (hG p)).self_of_nhds).1
  have hcont : Continuous R := continuous_iff_continuousAt.2 fun p => by
    have h1 : ContinuousAt (fun q : closure T => ‖((G p : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((a p).lift q)‖ / ‖(c p).lift (φ q)‖) p := by
      have k1 : ContinuousAt (fun q : closure T => (a p).lift (q : M)) p :=
        ((a p).continuousOn_lift.continuousAt ((a p).chart.open_source.mem_nhds (hpa p))).comp continuous_subtype_val.continuousAt
      have k2 : ContinuousAt (fun q : closure T => (c p).lift (φ q : M')) p :=
        ((c p).continuousOn_lift.continuousAt ((c p).chart.open_source.mem_nhds (hpc p))).comp (f := fun q : closure T => (φ q : M')) hval.continuousAt
      have k3 : Continuous ((G p : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) := LinearMap.continuous_of_finiteDimensional (((G p : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)
      exact (k3.continuousAt.comp k1).norm.div k2.norm (norm_ne_zero_iff.2 ((c p).lift_ne _ (hpc p)))
    refine h1.congr ?_
    filter_upwards [main p _ (ha p) (hpa p) _ (hc p) (hpc p) _ (hG p), hval.continuousAt.preimage_mem_nhds ((c p).chart.open_source.mem_nhds (hpc p))] with q h2 h3
    have := norm_ne_zero_iff.2 ((c p).lift_ne _ h3)
    rw [← h2.2, norm_smul, Real.norm_of_nonneg h2.1.le, mul_div_assoc, div_self this, mul_one]
  let ρ : closure T → ℝ≥0 := fun p => ⟨R p, (hpos p).le⟩
  have hρ : Continuous ρ := hcont.subtype_mk _
  haveI : CompactSpace (closure T) := isCompact_iff_compactSpace.1 hcpt
  have hread : ∀ p : closure T, ∀ a ∈ B.atlas, (p : M) ∈ a.chart.source → ∀ c ∈ B'.atlas, (φ p : M') ∈ c.chart.source →
        ∃ G : Causal.Flat.lorentz 2, ∀ᶠ q in 𝓝 p, ((ρ q : ℝ≥0) : ℝ) • c.lift (φ q) = (G : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift q) := fun p e he hpe e' he' hpe' => by
    obtain ⟨K, hK⟩ := h.reads p _ ⟨e, he, rfl⟩ hpe _ ⟨e', he', rfl⟩ hpe'
    exact ⟨K, (main p e he hpe e' he' hpe' K hK).mono fun q h1 => h1.2⟩
  rcases isEmpty_or_nonempty (closure T) with h0 | h0
  · exact ⟨ρ, 1, 1, hρ, one_pos, fun p => h0.elim p, hread⟩
  · obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hρ.continuousOn
    obtain ⟨p', -, hp'⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hρ.continuousOn
    exact ⟨ρ, ρ p, ρ p', hρ, hpos p, fun q => ⟨hp (mem_univ q), hp' (mem_univ q)⟩, hread⟩

end Radius

/-! ## 5. The circles of photons of the suspension of an elliptic circle -/

section Susp

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {b : Bool} {T Z Z₁ : Set (BiSusp L)}

/-- The label of the photon of sign `b` in the direction of angle `φ`: `φ/2π` on `∂ℍ²₊`, and `φ/2π + 1/2` on `∂ℍ²₋`, whose photon in that direction is the opposite of the one of `∂ℍ²₊` in the direction `φ + π`. -/
def dirLabel (b : Bool) (φ : ℝ) : ℝ := φ / (2 * Real.pi) + cond b 0 (1 / 2)

theorem coe_labelPt_dir (b : Bool) (φ : ℝ) : ((labelPt b (dirLabel b φ, dirLabel b φ) : HS 2) : 𝕄) = mink3 (leafSign b) (Real.cos φ) (Real.sin φ) := by
  have hπ := Real.pi_pos.ne'
  rw [(labelPt_sides b _).1]
  cases b
  · show ((-(bdAngle _ : HS 2) : HS 2) : 𝕄) = _
    rw [coe_neg_sphere, coe_bdAngle, dirLabel, show 2 * Real.pi * (φ / (2 * Real.pi) + cond false 0 (1 / 2)) = φ + Real.pi by simp only [cond_false]; field_simp, Real.cos_add_pi, Real.sin_add_pi]
    apply mink3_ext <;> simp [leafSign]
  · show ((bdAngle _ : HS 2) : 𝕄) = _
    rw [coe_bdAngle, dirLabel, show 2 * Real.pi * (φ / (2 * Real.pi) + cond true 0 (1 / 2)) = φ by simp only [cond_true]; field_simp; ring]
    rfl

/-- In a frame, the ray of a vector of time coordinate `± r` and space coordinate `r e^{iφ}`, `r > 0`, is the photon of sign `±` and of label `dirLabel b φ`, moved by the frame. -/
theorem rayNormalize_photon {p : HS 2} (F : TFrame p) (σ₀ : HS 2) {v : 𝕄} {r φ : ℝ} (hr : 0 < r) (h1 : F.ta v = leafSign b * r) (h2 : F.cz v = r * (Circle.exp φ : ℂ)) :
    rayNormalize σ₀ v = F.A • labelPt b (dirLabel b φ, dirLabel b φ) := by
  have h3 : F.co v = r • ((labelPt b (dirLabel b φ, dirLabel b φ) : HS 2) : 𝕄) := by
    rw [coe_labelPt_dir]
    have e1 := congrArg Complex.re h2
    have e2 := congrArg Complex.im h2
    simp only [TFrame.cz, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at e1 e2
    refine mink3_ext ?_ ?_ ?_
    · show F.ta v = r * leafSign b
      rw [h1, mul_comm]
    · simpa using e1
    · simpa using e2
  have hne := raySphere_ne_zero (labelPt b (dirLabel b φ, dirLabel b φ))
  have h4 : rayNormalize σ₀ ((labelPt b (dirLabel b φ, dirLabel b φ) : HS 2) : 𝕄) = labelPt b (dirLabel b φ, dirLabel b φ) := Subtype.ext (by
    rw [coe_rayNormalize σ₀ hne, norm_raySphere, inv_one, one_smul])
  conv_lhs => rw [F.eq_of_co v, h3, ← lorentz_smul_rayNormalize F.A (smul_ne_zero hr.ne' hne), rayNormalize_smul_of_pos σ₀ hne hr, h4]

theorem mem_bdPiece_iff_leafSign {σ : HS 2} : σ ∈ HS.piece 2 (bdPiece b) ↔ Causal.Flat.minkQ (σ : 𝕄) = 0 ∧ 0 < leafSign b * (σ : 𝕄).1 := by
  cases b
  · show Causal.Flat.minkQ (σ : 𝕄) = 0 ∧ (σ : 𝕄).1 < 0 ↔ _
    simp [leafSign]
  · show Causal.Flat.minkQ (σ : 𝕄) = 0 ∧ 0 < (σ : 𝕄).1 ↔ _
    simp [leafSign]

/-- `cot t` for the photon `[cos t · p + sin t · w(s)]` of sign `b` on the half-line `s`. -/
def phCot (Δ : C.DevData) (F : TFrame C.pt) (b : Bool) (s : ℝ) : ℝ := (leafSign b * ‖F.cz (Δ.vlift s)‖ - F.ta (Δ.vlift s)) / F.κ

theorem ta_arcVec {p : HS 2} (F : TFrame p) (w : 𝕄) (t : ℝ) : F.ta (arcVec p w t) = Real.cos t * F.κ + Real.sin t * F.ta w := by
  rw [arcVec, F.ta_add, F.ta_smul, F.ta_smul, F.ta_p]

theorem cz_arcVec {p : HS 2} (F : TFrame p) (w : 𝕄) (t : ℝ) : F.cz (arcVec p w t) = Real.sin t * F.cz w := by
  rw [arcVec, F.cz_add, F.cz_smul, F.cz_smul, F.cz_p, mul_zero, zero_add]

/-- The point `[cos t · p + sin t · w(s)]`, `0 < t < π`, is a photon of sign `b` if and only if `t = acot (phCot s)`. -/
theorem arcPt_mem_bdPiece_iff (Δ : C.DevData) (F : TFrame C.pt) {s t : ℝ} (ht : t ∈ Ioo 0 Real.pi) : arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 (bdPiece b) ↔ t = acot (phCot Δ F b s) := by
  have hsn := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hz : 0 < ‖F.cz (Δ.vlift s)‖ := norm_pos_iff.2 (Δ.cz_vlift_ne F s)
  have hls := leafSign_sq b
  set v := arcVec C.pt (Δ.vlift s) t with hv
  have hcz : ‖F.cz v‖ = Real.sin t * ‖F.cz (Δ.vlift s)‖ := by rw [cz_arcVec, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsn.le]
  have hv0 : F.co v ≠ 0 := fun h0 => by
    have : F.cz v = 0 := by apply Complex.ext <;> simp [TFrame.cz, h0]
    rw [this, norm_zero] at hcz
    exact (mul_pos hsn hz).ne hcz
  have h1 : arcPt C.pt (Δ.vlift s) t = F.A • rayNormalize C.pt (F.co v) := by
    rw [lorentz_smul_rayNormalize F.A hv0, ← F.eq_of_co]; rfl
  rw [h1, HS.smul_mem_piece_iff, mem_bdPiece_iff_leafSign, coe_rayNormalize _ hv0, Causal.Flat.minkQ_smul, ← eq_acot_iff ht, phCot]
  have hn : 0 < ‖F.co v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv0)
  have hQ : Causal.Flat.minkQ (F.co v) = -F.ta v ^ 2 + ‖F.cz v‖ ^ 2 := by
    rw [← F.minkQ_eq v]; exact Causal.Flat.lorentz.minkQ_apply (F.A⁻¹).2 v
  have h2 : leafSign b * (‖F.co v‖⁻¹ • F.co v).1 = ‖F.co v‖⁻¹ * (leafSign b * F.ta v) := by
    show leafSign b * (‖F.co v‖⁻¹ * F.ta v) = _
    ring
  have h3 : Real.cos t = (leafSign b * ‖F.cz (Δ.vlift s)‖ - F.ta (Δ.vlift s)) / F.κ * Real.sin t ↔ F.ta v = leafSign b * ‖F.cz v‖ := by
    rw [ta_arcVec, hcz, div_mul_eq_mul_div, eq_div_iff F.hκ]
    constructor <;> intro h <;> linarith
  rw [h2, h3, hQ, mul_eq_zero, or_iff_right (pow_pos hn 2).ne', mul_pos_iff_of_pos_left hn]
  have hc0 : 0 < ‖F.cz v‖ := by rw [hcz]; exact mul_pos hsn hz
  constructor
  · rintro ⟨k1, k2⟩
    have k3 : leafSign b * F.ta v = ‖F.cz v‖ := by
      refine (sq_eq_sq₀ k2.le hc0.le).1 ?_
      rw [mul_pow, hls]; linarith
    rw [← k3, ← mul_assoc, ← sq, hls, one_mul]
  · intro k
    rw [k]
    exact ⟨by rw [mul_pow, hls]; ring, by rw [← mul_assoc, ← sq, hls, one_mul]; exact hc0⟩

/-- **The angle of the circles of photons of a suspension.** `L` a circle over a time-like point `p`, of cone angle `θ = C.coneAngle`; `Z` a circle of photons of `𝔢(L)`, of sign `b`, beside a de Sitter region `T`. Then `R̃(θ) : x ↦ x + θ/2π` is a lifted holonomy of `Z` from the side of `T`. -/
theorem hasSideHolonomy_susp (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (h : Hyps Δ.suspStructure T Z b) : HasSideHolonomy Δ.suspStructure T Z b (GTilde.rot C.coneAngle) := by
  haveI := C.nonempty
  haveI := h.surface.1.t2Space
  have hpi := Real.pi_pos
  obtain ⟨F⟩ := exists_tFrame hp
  obtain ⟨Φ, c, hΦc, hΦ, hΦ1, hΦi, hc, hcone⟩ := Δ.exists_angle F
  set A := Δ.suspStructure
  have hns := HyphypRegular.photon_regular Δ hp.ne
  -- the photon on each half-line
  have hcot : Continuous (phCot Δ F b) := ((continuous_const.mul (Δ.continuous_cz_vlift F).norm).sub (F.continuous_ta.comp Δ.continuous_vlift)).div_const _
  have hper : ∀ s, phCot Δ F b (s + 1) = phCot Δ F b s := fun s => by
    obtain ⟨u, hu, hrot⟩ := F.exists_rot Δ.hol
    rw [phCot, phCot, Δ.vlift_add_one, (hrot _).1, (hrot _).2, norm_mul, hu, one_mul]
  obtain ⟨cL, hcL, hcE⟩ := Δ.periodic.exists_descend hcot hper
  let q : L → BiSusp L := fun σ => BiSusp.mk σ ⟨acot (cL σ), Ioo_subset_Icc_self (acot_mem _)⟩
  have hqc : Continuous q := BiSusp.continuous_mk'.comp (continuous_id.prodMk
    ((continuous_const.sub (Real.continuous_arctan.comp hcL)).subtype_mk fun σ => Ioo_subset_Icc_self (acot_mem _)))
  have hqi : Function.Injective q := fun σ σ' h1 => by
    have h2 := acot_mem (cL σ)
    rcases BiSusp.mk_eq_mk.1 h1 with ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨h3, -⟩
    · exact h3
    · exact absurd h3 h2.1.ne'
    · exact absurd h3 h2.2.ne
  have hreg : ∀ (s : ℝ) (t : Icc (0 : ℝ) Real.pi), (t : ℝ) ∈ Ioo 0 Real.pi → (BiSusp.mk (Δ.E s) t ∈ A.regPiece (bdPiece b) ↔ (t : ℝ) = acot (phCot Δ F b s)) := fun s t ht => by
    rw [← arcPt_mem_bdPiece_iff Δ F ht]
    have hsing : BiSusp.mk (Δ.E s) t ∉ A.sing := by
      show _ ∉ BiSusp.poles L
      rw [BiSusp.notMem_poles_iff, BiSusp.ht_mk]; exact ht
    have key : ∀ e ∈ A.atlas, BiSusp.mk (Δ.E s) t ∈ e.source → (e (BiSusp.mk (Δ.E s) t) ∈ HS.piece 2 (bdPiece b) ↔ arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 (bdPiece b)) := fun e he hqe => by
      obtain ⟨g, hg⟩ := Δ.eventually_chart_lift' (X := Unit) (x₀ := ()) he (ŝ := fun _ => s) continuous_const (τ := fun _ => t) ht.1 ht.2 hqe
      rw [hg.self_of_nhds, HS.smul_mem_piece_iff]
    constructor
    · rintro ⟨e, he, hqe, h1⟩
      exact (key e he hqe).1 h1
    · intro h1
      obtain ⟨e, he, hqe⟩ := A.exists_chart hsing
      exact ⟨e, he, hqe, (key e he hqe).2 h1⟩
  have hqs : ∀ s, q (Δ.E s) = BiSusp.mk (Δ.E s) ⟨acot (phCot Δ F b s), Ioo_subset_Icc_self (acot_mem _)⟩ := fun s => by
    simp only [q, hcE]
  have hqr : ∀ σ, q σ ∈ A.regPiece (bdPiece b) := fun σ => by
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    rw [hqs]
    exact (hreg s _ (acot_mem _)).2 rfl
  -- they are the circle `Z`
  obtain ⟨hZT, hZb⟩ := h.photon
  obtain ⟨x₀, hx₀, hZx⟩ := RegionGraph.component_of_mem_nonisolatedComponents h.component
  have hZph : Z ⊆ A.photonPart := hZx ▸ connectedComponentIn_subset _ _
  have hZq : Z ⊆ range q := fun z hz => by
    have h1 : z ∈ A.regPiece (bdPiece b) := (hZb hz).resolve_right fun h2 => hns z (hZph hz) (A.singPiece_subset_sing _ h2)
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective z
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    have ht : (t : ℝ) ∈ Ioo 0 Real.pi := by
      have h2 : BiSusp.mk (Δ.E s) t ∉ BiSusp.poles L := hns _ (hZph hz)
      rwa [BiSusp.notMem_poles_iff, BiSusp.ht_mk] at h2
    exact ⟨Δ.E s, by rw [hqs]; congr 1; exact Subtype.ext ((hreg s t ht).1 h1).symm⟩
  have φL : L ≃ₜ Circle := Classical.choice C.isCircle
  haveI : ConnectedSpace L := φL.symm.surjective.connectedSpace φL.symm.continuous
  haveI : CompactSpace L := φL.symm.compactSpace
  have hqZ : range q ⊆ Z := by
    obtain ⟨z, hz⟩ : Z.Nonempty := h.adjacent.mono fun x hx => hx.1.1
    have h1 : range q ⊆ connectedComponentIn A.photonPart z := (isPreconnected_range hqc).subset_connectedComponentIn (hZq hz)
      (range_subset_iff.2 fun σ => AnnulusFullTurn.mem_photonPart_of_regPiece (hqr σ))
    rwa [← connectedComponentIn_eq (hZx ▸ hz : z ∈ connectedComponentIn A.photonPart x₀), ← hZx] at h1
  let k₀ : L ≃ Z := Equiv.ofBijective (fun σ => ⟨q σ, hqZ ⟨σ, rfl⟩⟩) ⟨fun σ σ' h1 => hqi (congrArg Subtype.val h1), fun z => by
    obtain ⟨σ, hσ⟩ := hZq z.2
    exact ⟨σ, Subtype.ext hσ⟩⟩
  let k : L ≃ₜ Z := Continuous.homeoOfEquivCompactToT2 (f := k₀) (hqc.subtype_mk _)
  have hcov : IsPeriodicCover (k ∘ Δ.E) := isPeriodicCover_homeomorph_comp k Δ.periodic
  -- the reading in the charts
  have hread : ∀ e ∈ A.atlas, ∀ s, q (Δ.E s) ∈ e.source → ∃ G : Causal.Flat.lorentz 2, ∀ᶠ s' in 𝓝 s, e (q (Δ.E s')) = G • labelPt b (dirLabel b (Φ s'), dirLabel b (Φ s')) := fun e he s hs => by
    rw [hqs] at hs
    obtain ⟨g, hg⟩ := Δ.eventually_chart_lift' (x₀ := s) he (ŝ := fun s => s) continuous_id (τ := fun s => ⟨acot (phCot Δ F b s), Ioo_subset_Icc_self (acot_mem _)⟩) (acot_mem _).1 (acot_mem _).2 hs
    refine ⟨g * F.A, hg.mono fun s' h1 => ?_⟩
    rw [hqs, h1, mul_smul]
    congr 1
    have ht := acot_mem (phCot Δ F b s')
    have hsn := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hz : 0 < ‖F.cz (Δ.vlift s')‖ := norm_pos_iff.2 (Δ.cz_vlift_ne F s')
    have hz' : (‖F.cz (Δ.vlift s')‖ : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
    refine rayNormalize_photon F C.pt (mul_pos hsn hz) ?_ ?_
    · rw [ta_arcVec, (eq_acot_iff ht).2 rfl, phCot]
      have := F.hκ
      field_simp
      ring
    · rw [cz_arcVec, hΦ]
      push_cast
      field_simp
  have hDc : Continuous fun s => dirLabel b (Φ s) := (hΦc.div_const _).add continuous_const
  have hpair : IsSidePair A T Z b (k ∘ Δ.E) fun s => dirLabel b (Φ s) := by
    refine (isSidePair_iff_one h (one_pow 2)).2 ⟨hcov, hDc, (readsEnds_iff_bdDev h (fun z hz => hns z (hZph hz)) hcov.isCoveringMap.continuous (one_pow 2)).2 ?_⟩
    intro e he s hs
    cases b
    · obtain ⟨e', he', rfl⟩ := he
      obtain ⟨G, hG⟩ := hread e' he' s (by rw [SingularHSStructure.negChart_source] at hs; exact hs)
      refine ⟨G, hG.mono fun s' h1 => ?_⟩
      show -(e' (q (Δ.E s'))) = _
      rw [h1, (labelPt_sides false _).1, ← hs_smul_neg]
      exact congrArg (G • ·) (neg_neg _)
    · obtain ⟨G, hG⟩ := hread e he s hs
      refine ⟨G, hG.mono fun s' h1 => ?_⟩
      show e (q (Δ.E s')) = _
      rw [h1, (labelPt_sides true _).1]; rfl
  have hD1 : ∀ s, dirLabel b (Φ (s + 1)) = GTilde.rot c (dirLabel b (Φ s)) := fun s => by
    rw [GTilde.rot_apply, dirLabel, dirLabel, hΦ1]; ring
  rw [hcone]
  rcases hasSideHolonomy_of_pair h hpair hD1 with ⟨hm, h1⟩ | ⟨hm, h1⟩
  · have h2 := hm (lt_add_one (0 : ℝ))
    simp only [hD1, GTilde.rot_apply] at h2
    have h3 : 0 < c / (2 * Real.pi) := by linarith
    rwa [abs_of_pos ((div_pos_iff_of_pos_right (by positivity)).1 h3)]
  · have h2 := hm (lt_add_one (0 : ℝ))
    simp only [hD1, GTilde.rot_apply] at h2
    have h3 : c / (2 * Real.pi) < 0 := by linarith
    rw [ConeRecutCircle.rot_inv] at h1
    rwa [abs_of_neg (by by_contra h4; exact h3.not_ge (div_nonneg (not_lt.1 h4) (by positivity)))]

/-- In words: **the circles of photons of the suspension of a circle of cone angle `θ` over a time-like point carry an elliptic structure of angle `θ`**; for `θ ∈ 2πℤ` the holonomy is central. -/
theorem isEllipticOfAngle_susp (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (h : Hyps Δ.suspStructure T Z b) : IsEllipticOfAngle Δ.suspStructure T Z b C.coneAngle :=
  (isEllipticOfAngle_iff_rot h).2 (hasSideHolonomy_susp Δ hp h)

end Susp

/-! ## 6. The comparison with the suspension of `L_θ` -/

section Model

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T Hm Hp Cm Cp Z Z₁ : Set M} {b : Bool} {θ : ℝ} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **« `D` is isometric to the de Sitter part of the HS sphere `Σ_θ` »** (l.2965–2967), for a region with two circles, light-like points on the circles allowed: if one circle has an elliptic structure of angle `θ` from the side of `T`, and `L` is a circle of cone angle `θ` over a time-like point,
then `closure T` is isomorphic to the closure of the de Sitter region of `𝔢(L)`. -/
theorem exists_iso_susp (h : Hyps A T Z b) (h₁ : Hyps A T Z₁ (!b)) (hθ : IsEllipticOfAngle A T Z b θ) (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (hC : C.coneAngle = θ)
    {T' Z' Z₁' : Set (BiSusp L)} (h' : Hyps Δ.suspStructure T' Z' b) (h₁' : Hyps Δ.suspStructure T' Z₁' (!b)) :
    ∃ φ : closure T ≃ₜ closure T', IsAnnulusIso A Δ.suspStructure T Z Z₁ T' Z' Z₁' φ :=
  exists_iso_of_angle h h₁ h' h₁' hθ (hC ▸ isEllipticOfAngle_susp Δ hp h')

/-- The hypotheses of `bbslem:surgery_key` on `Σ`: a singular HS-surface homeomorphic to the sphere, causal and causally regular, every singular point of which is time-like (« elliptic »). -/
structure IsRegularSphere (A : SingularHSStructure M) : Prop where
  surface : IsSingularHSSurface M A
  causal : A.IsCausal
  sphere : Nonempty (M ≃ₜ Sph2)
  regular : A.ThierryRegular
  timelike : ∀ x ∈ A.sing, ∃ b, x ∈ A.singPiece (hypPiece b)

theorem isRegularSphere_susp (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .hypPlus) : IsRegularSphere Δ.suspStructure := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hypotheses_of_timelike Δ hp
  exact ⟨h1, h2, h3, h4, h5⟩

theorem IsRegularSphere.exists_picture (hA : IsRegularSphere A) : ∃ T Hm Hp Cm Cp, Thierry.RegularPicture A T Hm Hp Cm Cp := by
  obtain ⟨T, Hm, Hp, Cm, Cp, hP, -⟩ := projective_isomorphism hA.surface hA.causal hA.sphere hA.regular hA.timelike
  exact ⟨T, Hm, Hp, Cm, Cp, hP⟩

/-- On such a sphere the de Sitter region has its two circles, no singular point is in its closure, and its closure is its union with the circles. -/
theorem IsRegularSphere.annulus (hA : IsRegularSphere A) (hP : Thierry.RegularPicture A T Hm Hp Cm Cp) :
    Hyps A T Cm false ∧ Hyps A T Cp true ∧ closure T ∩ A.sing = ∅ ∧ T ∪ Cm ∪ Cp = closure T := by
  haveI : CompactSpace M := hA.sphere.some.symm.compactSpace
  have hT : T ∈ A.dsRegions := by rw [hP.ds]; rfl
  obtain ⟨h1, h2⟩ := hyps_of_picture hA.surface hA.causal (fun x hx hd => by
    obtain ⟨b, hb⟩ := hA.timelike x hx
    exact Set.disjoint_left.1 (A.disjoint_hypPart_dsPart b) (Or.inr hb) hd) hP
  refine ⟨h1, h2, LeafEndsRegular.closure_inter_sing_of_hyp (fun x hx => ?_) hT, by rw [union_assoc, ← hP.frontier_ds, closure_eq_self_union_frontier]⟩
  obtain ⟨b, hb⟩ := hA.timelike x hx
  cases b
  · exact Or.inr (Or.inr hb)
  · exact Or.inl (Or.inr hb)

/-- **The form for `bbslem:surgery_key`.** `Σ` as in the lemma, `T` its de Sitter region, `C₋ = Cm`, `C₊ = Cp` its circles of photons; `C₊` « carries an elliptic structure of angle `θ` » (l.2953–2954): a lifted holonomy `f`, in the charts, is elliptic or central, of real angle `θ`. Then `θ > 0`, there are circles
`L_θ` of cone angle `θ` over a future time-like point, and for every such circle `closure T` is isomorphic to the closure of the de Sitter region of `𝔢(L_θ)`, `C₊` to its future circle, `C₋` to its past circle. No singular point is in the two closures. -/
theorem iso_suspension (hA : IsRegularSphere A) (hP : Thierry.RegularPicture A T Hm Hp Cm Cp) {f : GTilde} (hf : HasHolonomy A Cp f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hθ : GTilde.angle f = θ) :
    0 < θ ∧ closure T ∩ A.sing = ∅ ∧ (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), Nonempty C.DevData ∧ C.pt ∈ HS.piece 2 .hypPlus ∧ C.coneAngle = θ) ∧
      ∀ (L : Type) [TopologicalSpace L] (C : GammaLinkCircle L) (Δ : C.DevData), C.pt ∈ HS.piece 2 .hypPlus → C.coneAngle = θ →
        ∃ (T' Hm' Hp' Cm' Cp' : Set (BiSusp L)) (φ : closure T ≃ₜ closure T'), Thierry.RegularPicture Δ.suspStructure T' Hm' Hp' Cm' Cp' ∧ closure T' ∩ Δ.suspStructure.sing = ∅ ∧
          IsAnnulusIso A Δ.suspStructure T Cp Cm T' Cp' Cm' φ := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.annulus hP
  have hns : ∀ z ∈ Cp, z ∉ A.sing := fun z hz hs => (h3 ▸ (⟨h4 ▸ Or.inr hz, hs⟩ : z ∈ closure T ∩ A.sing) : z ∈ (∅ : Set M))
  have hE : IsEllipticOfAngle A T Cp true θ := ⟨f, (hasSideHolonomy_iff_hasHolonomy h2 hns).2 hf, he, hθ⟩
  have h0 := hE.pos h2
  refine ⟨h0, h3, ?_, fun L _ C Δ hp hC => ?_⟩
  · obtain ⟨L, _, C, h5, h6, -⟩ := exists_elliptic_coneAngle (p := HS.pole 2) (minkQ_lt_zero_of_mem_hypPiece (b := true) HS.pole_mem_hypPlus) h0
    exact ⟨L, inferInstance, C, C.nonempty_devData, h5 ▸ HS.pole_mem_hypPlus, h6⟩
  · have hB := isRegularSphere_susp Δ hp
    obtain ⟨T', Hm', Hp', Cm', Cp', hP'⟩ := hB.exists_picture
    obtain ⟨k1, k2, k3, -⟩ := hB.annulus hP'
    obtain ⟨φ, hφ⟩ := exists_iso_susp h2 h1 hE Δ (minkQ_lt_zero_of_mem_hypPiece (b := true) hp) hC k2 k1
    exact ⟨T', Hm', Hp', Cm', Cp', φ, hP', k3, hφ⟩

end Model

/-! ## 7. Instances -/

section Instances

/-- **Instance: two suspensions of circles over different points**, every angle `θ > 0`. For `p`, `p' ∈ ℍ²₊` there are circles `L`, `L'` of cone angle `θ` over `p`, `p'`; `𝔢(L)` has all the hypotheses of `iso_suspension`, with `f = R̃(θ)`, and `L'` those on `L_θ`; the closed de Sitter annuli are isomorphic, and on the lifts of record
the isomorphism has a factor `ρ` as in `IsAnnulusIso.exists_radius`. -/
theorem instance_elliptic {θ : ℝ} (hθ : 0 < θ) {p p' : HS 2} (hp : p ∈ HS.piece 2 .hypPlus) (hp' : p' ∈ HS.piece 2 .hypPlus) :
    ∃ (L L' : Type) (_ : TopologicalSpace L) (_ : TopologicalSpace L') (C : GammaLinkCircle L) (C' : GammaLinkCircle L') (Δ : C.DevData) (Δ' : C'.DevData),
      C.pt = p ∧ C'.pt = p' ∧ C.coneAngle = θ ∧ C'.coneAngle = θ ∧ IsRegularSphere Δ.suspStructure ∧
      ∃ T Hm Hp Cm Cp, Thierry.RegularPicture Δ.suspStructure T Hm Hp Cm Cp ∧ HasHolonomy Δ.suspStructure Cp (GTilde.rot θ) ∧
        (GTilde.IsElliptic (GTilde.rot θ) ∨ GTilde.toPSL (GTilde.rot θ) = 1) ∧ GTilde.angle (GTilde.rot θ) = θ ∧
        ∃ (T' Hm' Hp' Cm' Cp' : Set (BiSusp L')) (φ : closure T ≃ₜ closure T'), Thierry.RegularPicture Δ'.suspStructure T' Hm' Hp' Cm' Cp' ∧
          IsAnnulusIso Δ.suspStructure Δ'.suspStructure T Cp Cm T' Cp' Cm' φ ∧
          ∃ (ρ : closure T → ℝ≥0) (m m' : ℝ≥0), Continuous ρ ∧ 0 < m ∧ (∀ x, m ≤ ρ x ∧ ρ x ≤ m') ∧
            ∀ x : closure T, ∀ a ∈ Δ.liftedSusp.atlas, (x : BiSusp L) ∈ a.chart.source → ∀ c ∈ Δ'.liftedSusp.atlas, (φ x : BiSusp L') ∈ c.chart.source →
              ∃ G : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 x, ((ρ y : ℝ≥0) : ℝ) • c.lift (φ y) = (G : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y) := by
  have hq := minkQ_lt_zero_of_mem_hypPiece (b := true) hp
  have hq' := minkQ_lt_zero_of_mem_hypPiece (b := true) hp'
  obtain ⟨L, _, C, rfl, hC, -⟩ := exists_elliptic_coneAngle hq hθ
  obtain ⟨L', _, C', rfl, hC', -⟩ := exists_elliptic_coneAngle hq' hθ
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨Δ'⟩ := C'.nonempty_devData
  have hA := isRegularSphere_susp Δ hp
  obtain ⟨T, Hm, Hp, Cm, Cp, hP⟩ := hA.exists_picture
  obtain ⟨h1, h2, h3, h4⟩ := hA.annulus hP
  have hns : ∀ z ∈ Cp, z ∉ Δ.suspStructure.sing := fun z hz hs => (h3 ▸ (⟨h4 ▸ Or.inr hz, hs⟩ : z ∈ closure T ∩ Δ.suspStructure.sing) : z ∈ (∅ : Set _))
  have hf := (hasSideHolonomy_iff_hasHolonomy h2 hns).1 (hasSideHolonomy_susp Δ hq h2)
  rw [hC] at hf
  obtain ⟨-, -, -, h5⟩ := iso_suspension hA hP hf (isElliptic_or_central_rot θ) (GTilde.angle_rot θ)
  obtain ⟨T', Hm', Hp', Cm', Cp', φ, k1, k2, k3⟩ := h5 L' C' Δ' hp' hC'
  haveI : CompactSpace (BiSusp L) := h1.compact
  exact ⟨L, L', inferInstance, inferInstance, C, C', Δ, Δ', rfl, rfl, hC, hC', hA, T, Hm, Hp, Cm, Cp, hP, hf, isElliptic_or_central_rot θ, GTilde.angle_rot θ,
    T', Hm', Hp', Cm', Cp', φ, k1, k3, k3.exists_radius Δ.toSingular_liftedSusp Δ'.toSingular_liftedSusp (hA.surface.isOpen_of_mem_dsRegions h1.region) isClosed_closure.isCompact h3 k2⟩

/-- **Instance with a central holonomy, on two surfaces built differently**: `HS²` itself, where `δ` is a lifted holonomy, and the suspension of every circle of cone angle `2π` over a point of `ℍ²₊`; both signs `b`. All the hypotheses of `exists_iso_of_conj`, and its conclusion. -/
theorem instance_hs2 (b : Bool) {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .hypPlus) (hC : C.coneAngle = 2 * Real.pi) :
    let A := SingularHSStructure.ofHSSurface (HS 2)
    let T := HS.piece 2 .deSitter
    Hyps A T (HS.piece 2 (bdPiece b)) b ∧ Hyps A T (HS.piece 2 (bdPiece !b)) (!b) ∧ HasSideHolonomy A T (HS.piece 2 (bdPiece b)) b GTilde.delta ∧
      ∃ T' Z' Z₁' : Set (BiSusp L), Hyps Δ.suspStructure T' Z' b ∧ Hyps Δ.suspStructure T' Z₁' (!b) ∧ HasSideHolonomy Δ.suspStructure T' Z' b (GTilde.rot (2 * Real.pi)) ∧
        (∃ g : GTilde, GTilde.rot (2 * Real.pi) = g * GTilde.delta * g⁻¹) ∧
        ∃ φ : closure T ≃ₜ closure T', IsAnnulusIso A Δ.suspStructure T (HS.piece 2 (bdPiece b)) (HS.piece 2 (bdPiece !b)) T' Z' Z₁' φ := by
  intro A T
  obtain ⟨h, -, -, -, E, -, hE, hf⟩ := AnnulusNormalForm.instance_hs2 b
  have h₁ := (AnnulusNormalForm.instance_hs2 (!b)).1
  have hδ : HasSideHolonomy A T (HS.piece 2 (bdPiece b)) b GTilde.delta := ⟨E, id, hE, strictMono_id, hf⟩
  have hg : ∃ g : GTilde, GTilde.rot (2 * Real.pi) = g * GTilde.delta * g⁻¹ := ⟨1, GTilde.ext' fun x => by
    rw [one_mul, inv_one, mul_one, GTilde.rot_apply, GTilde.delta_apply, div_self (by positivity)]⟩
  have hB := isRegularSphere_susp Δ hp
  obtain ⟨T', Hm', Hp', Cm', Cp', hP'⟩ := hB.exists_picture
  obtain ⟨k1, k2, -, -⟩ := hB.annulus hP'
  have key : ∀ Z' Z₁' : Set (BiSusp L), Hyps Δ.suspStructure T' Z' b → Hyps Δ.suspStructure T' Z₁' (!b) → _ := fun Z' Z₁' h' h₁' => by
    have h2 := hasSideHolonomy_susp Δ (minkQ_lt_zero_of_mem_hypPiece (b := true) hp) h'
    rw [hC] at h2
    exact (⟨h', h₁', h2, hg, exists_iso_of_conj h h₁ h' h₁' hδ h2 hg⟩ : Hyps Δ.suspStructure T' Z' b ∧ Hyps Δ.suspStructure T' Z₁' (!b) ∧ HasSideHolonomy Δ.suspStructure T' Z' b (GTilde.rot (2 * Real.pi)) ∧
        (∃ g : GTilde, GTilde.rot (2 * Real.pi) = g * GTilde.delta * g⁻¹) ∧
        ∃ φ : closure T ≃ₜ closure T', IsAnnulusIso A Δ.suspStructure T (HS.piece 2 (bdPiece b)) (HS.piece 2 (bdPiece !b)) T' Z' Z₁' φ)
  refine ⟨h, h₁, hδ, T', ?_⟩
  cases b
  · exact ⟨Cm', Cp', key _ _ k1 k2⟩
  · exact ⟨Cp', Cm', key _ _ k2 k1⟩

end Instances

end GX.AnnulusIso
