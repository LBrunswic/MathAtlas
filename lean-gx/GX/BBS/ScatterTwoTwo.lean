import GX.BBS.ScatterTwistRigid
import GX.BBS.ThierryLiteralSphere

/-!
# Two particles into two: the incoming particles do not determine what comes out

Research target `T-gx-scatter-two-two` (`roadmap/roadmap.toml`), for the introduction and Chapter 8 of `lectures/particles`. Source:
`lectures/particles/audit/dossier-5-scattering.md`, § 4.3, S6 and § 10, F6. No ledger label is claimed. 0 `sorry`.

> A family of causal spheres `Σ_s`, `s ∈ ℝ/Θℤ`, with the same past disc (two particles) and the same future disc, two by two not isomorphic. It is the theorem « the
> incoming particles do not determine what comes out ». Corollary: if `2π ∉ Θℤ`, two of them have the same holonomy. (dossier 5, F6)

## Main declarations (namespace `GX.ScatterGlue`)

* `TwoTwo Θ β β'`, **the family**: a past disc and a future disc, each with two named particles, of angles `2β_i` and `2β'_i`, the total angle `Θ`, and for each `s ∈ ℝ/Θℤ` a collision
  made of these two discs, in which the ray of angle `x` of the past circle arrives at the angle `x + s` of the future one. `nonempty_twoTwo`: it exists for `Θ = 2γ`, if
  `γ > 0`, `β_i, β'_i < π`, `β₁ + β₂ > π + γ`, `β'₁ + β'₂ > π + γ`. `TwoTwo.sphere`: what each collision is.
* `TwoTwo.named_iso_iff`, **with names**: an isomorphism of the collisions `s` and `s'` which respects the names of the four particles exists if and only if `s = s'`.
* `TwoTwo.two_eq_of_iso`, **without names**: if any isomorphism exists, `2s = 2s'` in `ℝ/Θℤ`, so `s' = s` or `s' = s + Θ/2`.
* `incoming_not_enough`, **the sentence of the introduction**: two collisions with isomorphic incoming discs, isomorphic outgoing discs, and the same angles, and no isomorphism between
  them, with names or without. The relative rapidity of a pair is the distance of its two points in the disc, so it is the same in the two collisions, for the pair which comes in and for
  the pair which goes out; only the direction of the one with respect to the other is not. The total angle `2γ` is in `TwoTwo.sphere`.
* `IsFrame`, `IsCarried`, `IsHol`: a chart carried along a path, and the holonomy of a loop of regular points, in `SO₀(1,2)`. `existsUnique_isHol`: every such loop has exactly one.
  `IsHol.smul`: another frame conjugates all the holonomies by one element.
* `SameMomenta`, **the same momenta**: a homeomorphism of the two spheres, equal to the identity on the two closed discs, which keeps the holonomies of **all** the loops around the
  particles, up to one element of `SO₀(1,2)` for all of them.
* `sameMomenta_turn`, `TwoTwo.sameMomenta`, `TwoTwo.sameMomenta_turns`: the collisions `s` and `s + 2πn` have the same momenta. `TwoTwo.turn_not_iso`: if `2π` is not a multiple of `Θ`, the collisions `s`
  and `s + 2π` are different, with names; if `4π` is not one, also without names.
* Instance: `example_same_momenta`, `270° + 270° → 252° + 288°`, total angle `160°`.

## The proof

*Without names.* An isometry of a disc is a rotation of its circle. Its square fixes the two particles, so it is the identity: the rotation is by `0` or `Θ/2`.
*Same momenta.* The closed annulus is the strip `x − 1 ≤ y ≤ x` modulo the holonomy. `Φ` is the identity on the discs and `(x, y) ↦ (x − t, y − t)`, `t = y − x + 1`, on the strip: a full twist. It is
compatible with the gluings `s` and `s + 2π`. A frame at a point of the first sphere has a correspondent at the image: on the discs it is the same one, on the strip the one with the same expression
in the labels. On the future circle the two rules differ by the turn of `2π`, which is `1` in `SO₀(1,2)`; so they agree, and the correspondence commutes with the transport.

## Hypothesis checklist

| dossier | here |
|---|---|
| `β₁ + β₂ > π + Θ/2`, `β'₁ + β'₂ > π + Θ/2` | ✓ with `Θ = 2γ`; also `β_i, β'_i < π`, the masses are positive |
| « the same past disc, the same future disc » | ✓ the same region with its collar in all the collisions of the family |
| « two by two not isomorphic » | ⚠ with names. Without names it is false in general: SCOPE (b) |
| « the same holonomy » | ✓ `SameMomenta`, for all the loops at once |
| `2π ∉ Θℤ` | ✓ with names; without names `4π ∉ Θℤ` |

## SCOPE (disclosed)

* **(a) The orientation.** An isomorphism keeps it. By hand, the angles counted from a particle of each disc, the reflection of the collision `s` is the collision `2π − s`.
* **(b) The circle without names**, by hand for the converse. If the two outgoing particles have the same angle, or the two incoming ones, a half-turn of the disc exchanges them, and the collisions
  `s` and `s + Θ/2` are the same one up to the names: the circle has length `Θ/2`. If in both pairs the angles are different, the isomorphisms respect the names and the circle has length `Θ`.
* **(c) Exactly these.** By hand: two collisions of the family have the same momenta only if `s' = s + 2πn` in `ℝ/Θℤ`. The two holonomies of a disc commute with no element but `1`, so the
  frames agree on the two discs, and the turn of `s' − s + nΘ` is `1` in `SO₀(1,2)`. So the condition is a real one. The number of the collisions with given momenta is the order of `2π` in `ℝ/Θℤ`.
* **(d) One `Φ`.** `Φ` is the identity on the discs, so the names are kept, and so is the system of loops in each disc: with any homeomorphism which sends particles to particles there would be more
  pairs of collisions « with the same momenta ». So the property proved here is the strongest one. The definition asks for one `Φ` which keeps the holonomies. The homeomorphisms equal to the identity on the two discs differ by twists of the annulus, and the other ones
  need not keep them. In `sameMomenta_turn` it is the full twist.
* **(e) Another pair of discs** with the same four angles and the same total angle is not considered; that there is none is T-gx-scatter-pair-double. So « the circle » is that of two given discs.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on `GX.BBS.ScatterTwist`, `GX.BBS.ScatterTwistRigid` and the strict `GX.BBS.HSAnnulusNormalForm`, `GX.Structure.Developing`.
-/

noncomputable section

open Set Filter Topology unitInterval

namespace GX.ScatterGlue

open GX.EndsProjective (HasHolonomy IsProjectiveEnds)
open GX.AnnulusIso (IsRegularSphere)
open GX.LeafEndsRegular (FutureEnd PastEnd)
open GX.AnnulusNormalForm (strip closedStrip strip_subset isOpen_strip labelPt labelPt_sides labelPt_apply closedStrip_subset_closure)
open GX.ConeRecutCircle (lor)
open GX.HypExpDisc (bdPt lorentz_eq_of_arc)

/-! ## 1. Particles which are not named -/

section Unnamed

variable {X Y S S' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace S'] {A : SingularHSStructure X}
  {A₁ : SingularHSStructure X} {A₂ : SingularHSStructure Y} {H Z H₁ Z₁ : Set X} {H₂ Z₂ : Set Y} {b : Bool} {Θ ε : ℝ}

/-- An isometry acts on the circle of light as a rotation. -/
theorem IsDiscMap.exists_rotation {u : OpenPartialHomeomorph X X} (hu : IsDiscMap A A H H u) (h : IsLightDisc A H Z b) (h0 : 0 < Θ) (hΘ : Real.sin (Θ / 2) ≠ 0)
    {P : AddCircle Θ ≃ₜ Z} (hP : IsAngle A Z b Θ P) : ∃ t : AddCircle Θ, ∀ x, u (P x) = P (x + t) := by
  obtain ⟨t, ht⟩ := (isProj_iff_add h.regular h.regular h0 hΘ hP hP (hu.circ h h)).1 (hu.isProj_circ h h)
  exact ⟨t, fun x => congrArg Subtype.val (ht x)⟩

/-- **The square of an isometry of a rigid disc with two particles is the identity**: it may exchange them. So on the circle of light it is the rotation by `0` or by `Θ/2`. -/
theorem IsDiscMap.two_rotation {u : OpenPartialHomeomorph X X} (hu : IsDiscMap A A H H u) (h : IsLightDisc A H Z b) (hr : IsRigid A H) {v : Fin 2 → X}
    (hv : Function.Injective v) (hvs : A.sing ∩ H = range v) {P : AddCircle Θ ≃ₜ Z} {t : AddCircle Θ} (ht : ∀ x, u (P x) = P (x + t)) : t + t = 0 := by
  have hvH : ∀ i, v i ∈ A.sing ∩ H := fun i => hvs ▸ mem_range_self i
  have hsrc : ∀ i, v i ∈ u.source := fun i => hu.source (subset_closure (hvH i).2)
  have hτ : ∀ i, ∃ j, v j = u (v i) := fun i => by
    have : u (v i) ∈ range v := hvs ▸ ⟨(hu.iso.1 _ (hsrc i)).2 (hvH i).1, hu.image ▸ mem_image_of_mem u (hvH i).2⟩
    exact this
  choose τ hτ using hτ
  have hτi : Function.Injective τ := fun i j hij => hv (u.injOn (hsrc i) (hsrc j) (by rw [← hτ, ← hτ, hij]))
  have hττ : ∀ i, τ (τ i) = i := by
    revert hτi
    generalize τ = ρ
    revert ρ
    decide
  have hid := hr _ (hu.trans hu h h) fun x hx hxs => by
    have : x ∈ range v := hvs ▸ ⟨hxs, hx⟩
    obtain ⟨i, rfl⟩ := this
    show u (u (v i)) = _
    rw [← hτ, ← hτ, hττ]
  have h1 := hid (P 0) (h.mem_closure.2 (Or.inr (P 0).2))
  have h2 : u (u (P 0)) = P 0 := h1
  rw [ht, ht, zero_add] at h2
  exact P.injective (Subtype.ext h2)

/-- **Without names the circle may be shorter, by a factor `2` at most**: two collisions of gluings `x ↦ x + s` and `x ↦ x + s'` made of two rigid discs with two particles each, which are
isomorphic by any isomorphism, have `2s = 2s'` in `ℝ/Θℤ`. -/
theorem two_smul_eq_of_iso {B : SingularHSStructure S} {B' : SingularHSStructure S'} {T : Set S} {T' : Set S'} {F₁ : OpenPartialHomeomorph X S} {F₂ : OpenPartialHomeomorph Y S}
    {F₁' : OpenPartialHomeomorph X S'} {F₂' : OpenPartialHomeomorph Y S'} {h h' : Z₁ ≃ₜ Z₂} (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true)
    (C : IsCollision A₁ A₂ H₁ H₂ h ε B T F₁ F₂) (C' : IsCollision A₁ A₂ H₁ H₂ h' ε B' T' F₁' F₂') (hε : ε ^ 2 = 1) (r₁ : IsRigid A₁ H₁) (r₂ : IsRigid A₂ H₂)
    {v : Fin 2 → X} {w : Fin 2 → Y} (hv : Function.Injective v) (hw : Function.Injective w) (hvs : A₁.sing ∩ H₁ = range v) (hws : A₂.sing ∩ H₂ = range w)
    (h0 : 0 < Θ) (hΘ : Real.sin (Θ / 2) ≠ 0) {P₁ : AddCircle Θ ≃ₜ Z₁} {P₂ : AddCircle Θ ≃ₜ Z₂} (hP₁ : IsAngle A₁ Z₁ false Θ P₁) (hP₂ : IsAngle A₂ Z₂ true Θ P₂)
    {s s' : AddCircle Θ} (hs : ∀ x, h (P₁ x) = P₂ (x + s)) (hs' : ∀ x, h' (P₁ x) = P₂ (x + s')) (hΦ : ∃ Φ : S ≃ₜ S', B.IsIso B' Φ.toOpenPartialHomeomorph) : s + s = s' + s' := by
  obtain ⟨u₁, u₂, hu₁, hu₂, hc⟩ := (iso_iff h₁ h₂ C C' hε).1 hΦ
  obtain ⟨t₁, ht₁⟩ := hu₁.exists_rotation h₁ h0 hΘ hP₁
  obtain ⟨t₂, ht₂⟩ := hu₂.exists_rotation h₂ h0 hΘ hP₂
  have k₁ := hu₁.two_rotation h₁ r₁ hv hvs ht₁
  have k₂ := hu₂.two_rotation h₂ r₂ hw hws ht₂
  have l1 := hc (P₁ 0)
  have e1 : hu₁.circ h₁ h₁ (P₁ 0) = P₁ (0 + t₁) := Subtype.ext (ht₁ 0)
  rw [e1, hs', hs, ht₂] at l1
  have l2 := P₂.injective (Subtype.ext l1)
  rw [zero_add, zero_add] at l2
  have l3 : (t₁ + t₁) + (s' + s') = (s + s) + (t₂ + t₂) := by
    calc (t₁ + t₁) + (s' + s') = (t₁ + s') + (t₁ + s') := by abel
      _ = (s + t₂) + (s + t₂) := by rw [l2]
      _ = _ := by abel
  rw [k₁, k₂, zero_add, add_zero] at l3
  exact l3.symm

end Unnamed

/-! ## 2. The circle of the collisions of two particles into two -/

section TwoTwo

/-- **The data of two into two**: a past disc and a future disc, each with two named particles, and for every `s ∈ ℝ/Θℤ` a collision made of them, in which the light ray of the family `1` from
the point of angle `x` of the past circle goes to the point of angle `x + s` of the future one. The origins of the two angles are a choice: another one adds a constant to `s`. -/
structure TwoTwo (Θ : ℝ) (β β' : Fin 2 → ℝ) where
  /-- the surfaces around the discs -/
  X : Type
  Y : Type
  [topX : TopologicalSpace X]
  [topY : TopologicalSpace Y]
  A₁ : SingularHSStructure X
  A₂ : SingularHSStructure Y
  /-- the discs and their circles -/
  H₁ : Set X
  Z₁ : Set X
  H₂ : Set Y
  Z₂ : Set Y
  /-- the particles -/
  v : Fin 2 → X
  w : Fin 2 → Y
  /-- the angles on the circles -/
  P₁ : AddCircle Θ ≃ₜ Z₁
  P₂ : AddCircle Θ ≃ₜ Z₂
  /-- the gluings -/
  glue : AddCircle Θ → (Z₁ ≃ₜ Z₂)
  /-- the collisions -/
  S : AddCircle Θ → Type
  [topS : ∀ s, TopologicalSpace (S s)]
  B : ∀ s, SingularHSStructure (S s)
  T : ∀ s, Set (S s)
  F₁ : ∀ s, OpenPartialHomeomorph X (S s)
  F₂ : ∀ s, OpenPartialHomeomorph Y (S s)
  disc₁ : IsLightDisc A₁ H₁ Z₁ false
  disc₂ : IsLightDisc A₂ H₂ Z₂ true
  rigid₁ : IsRigid A₁ H₁
  rigid₂ : IsRigid A₂ H₂
  inj₁ : Function.Injective v
  inj₂ : Function.Injective w
  sing₁ : A₁.sing ∩ H₁ = range v
  sing₂ : A₂.sing ∩ H₂ = range w
  particle₁ : ∀ i, HasParticle A₁ (v i) (2 * β i)
  particle₂ : ∀ i, HasParticle A₂ (w i) (2 * β' i)
  angle₁ : IsAngle A₁ Z₁ false Θ P₁
  angle₂ : IsAngle A₂ Z₂ true Θ P₂
  /-- the total angle -/
  total : ∃ f : GTilde, HasHolonomy A₁ Z₁ f ∧ GTilde.IsElliptic f ∧ GTilde.angle f = Θ
  glue_apply : ∀ s x, glue s (P₁ x) = P₂ (x + s)
  collision : ∀ s, IsCollision A₁ A₂ H₁ H₂ (glue s) 1 (B s) (T s) (F₁ s) (F₂ s)

attribute [instance] TwoTwo.topX TwoTwo.topY TwoTwo.topS

/-- **It exists** for `γ > 0`, `β_i, β'_i < π`, `β₁ + β₂ > π + γ`, `β'₁ + β'₂ > π + γ`, with `Θ = 2γ`. -/
theorem nonempty_twoTwo {γ : ℝ} (hγ : 0 < γ) {β β' : Fin 2 → ℝ} (hβ : ∀ i, β i < Real.pi) (hβ' : ∀ i, β' i < Real.pi) (h1 : γ + Real.pi < β 0 + β 1)
    (h2 : γ + Real.pi < β' 0 + β' 1) : Nonempty (TwoTwo (2 * γ) β β') := by
  obtain ⟨X, _, A₁, H₁, Z₁, v, f, d₁, hf, he, hθ, v1, v2, v3, r₁⟩ := exists_pair_disc hγ hβ h1
  obtain ⟨Y, _, A₂, H₂, Z₂, w, f', d₂, hf', he', hθ', w1, w2, w3, r₂⟩ := exists_pair_disc hγ hβ' h2
  have dn : IsLightDisc A₂.neg H₂ Z₂ true := d₂.neg
  have hfn : HasHolonomy A₂.neg Z₂ f' := (isProj_neg (A := A₂) (b := false)).hasHolonomy d₂ dn hf'
  obtain ⟨P₁, P₂, e, k1, k2, k3, k4, -, -⟩ := exists_circle d₁ dn hf hfn he he' hθ hθ' (one_pow 2)
  choose S top B T F₁ F₂ hC using k4
  exact ⟨{
      X := X, Y := Y, A₁ := A₁, A₂ := A₂.neg, H₁ := H₁, Z₁ := Z₁, H₂ := H₂, Z₂ := Z₂, v := v, w := w, P₁ := P₁, P₂ := P₂, glue := e, S := S, B := B, T := T, F₁ := F₁,
      F₂ := F₂, disc₁ := d₁, disc₂ := dn, rigid₁ := r₁, rigid₂ := r₂.neg, inj₁ := v1, inj₂ := w1, sing₁ := v2, sing₂ := w2, particle₁ := v3,
      particle₂ := fun i => by
        obtain ⟨L, _, C, l1, l2, l3⟩ := w3 i
        exact ⟨L, inferInstance, C.neg, l1.neg, by
          show Causal.Flat.minkQ (((-C.pt : HS 2)) : Causal.Minkowski 2) < 0
          rw [coe_neg_sphere, Causal.Flat.minkQ_neg]; exact l2, (GammaLinkCircle.coneAngle_neg C).trans l3⟩
      angle₁ := k1, angle₂ := k2, total := ⟨f, hf, he, hθ⟩, glue_apply := k3, collision := hC }⟩

namespace TwoTwo

variable {Θ : ℝ} {β β' : Fin 2 → ℝ} (D : TwoTwo Θ β β')

include D in
theorem pos : 0 < Θ := by
  obtain ⟨f, hf, he, hθ⟩ := D.total
  exact hθ ▸ angle_pos hf (Or.inl he)

include D in
theorem sin_ne : Real.sin (Θ / 2) ≠ 0 := by
  obtain ⟨f, hf, he, hθ⟩ := D.total
  exact hθ ▸ sin_ne_zero_of_isElliptic he

end TwoTwo

end TwoTwo

/-! ## 3. The holonomy of a loop around the particles -/

section Holonomy

variable {S : Type*} [TopologicalSpace S] {B : SingularHSStructure S} {x : S} {ψ ψ' : S → HS 2}

/-- **A frame of `B` at `x`**: a function which near the regular point `x` is a chart followed by an element of `SO₀(1,2)`. Only its germ at `x` matters. -/
def IsFrame (B : SingularHSStructure S) (x : S) (ψ : S → HS 2) : Prop :=
  x ∉ B.sing ∧ ∀ e ∈ B.atlas, x ∈ e.source → ∃ G : Causal.Flat.lorentz 2, ψ =ᶠ[𝓝 x] fun y => G • e y

theorem chart_unique {e : OpenPartialHomeomorph S (HS 2)} (hx : x ∈ e.source) {G G' : Causal.Flat.lorentz 2}
    (h : (fun y => G • e y) =ᶠ[𝓝 x] fun y => G' • e y) : G = G' := eq_of_eventuallyEq_smul hx h

theorem isFrame_of {e : OpenPartialHomeomorph S (HS 2)} (he : e ∈ B.atlas) (hx : x ∈ e.source) {G : Causal.Flat.lorentz 2} (h : ψ =ᶠ[𝓝 x] fun y => G • e y) : IsFrame B x ψ := by
  refine ⟨fun hxs => ?_, fun e' he' hx' => ?_⟩
  · have : x ∈ B.singᶜ := by rw [← B.support_eq]; exact mem_support.2 ⟨e, he, hx⟩
    exact this hxs
  · obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (B.compatible e' he' e he) hx' hx
    refine ⟨G * g, ?_⟩
    filter_upwards [h, hg] with y h1 h2
    rw [h1, h2, mul_smul]

theorem isFrame_chart {e : OpenPartialHomeomorph S (HS 2)} (he : e ∈ B.atlas) (hx : x ∈ e.source) : IsFrame B x e :=
  isFrame_of he hx (G := 1) (Eventually.of_forall fun _ => (one_smul _ _).symm)

namespace IsFrame

theorem congr (h : IsFrame B x ψ) (h' : ψ' =ᶠ[𝓝 x] ψ) : IsFrame B x ψ' :=
  ⟨h.1, fun e he hx => by obtain ⟨G, hG⟩ := h.2 e he hx; exact ⟨G, h'.trans hG⟩⟩

theorem smul (h : IsFrame B x ψ) (G : Causal.Flat.lorentz 2) : IsFrame B x fun y => G • ψ y :=
  ⟨h.1, fun e he hx => by
    obtain ⟨k, hk⟩ := h.2 e he hx
    refine ⟨G * k, ?_⟩
    filter_upwards [hk] with y hy
    rw [hy, mul_smul]⟩

theorem eventually (h : IsFrame B x ψ) : ∀ᶠ y in 𝓝 x, IsFrame B y ψ := by
  obtain ⟨e, he, hx⟩ := B.exists_chart h.1
  obtain ⟨G, hG⟩ := h.2 e he hx
  filter_upwards [e.open_source.mem_nhds hx, eventually_eventually_nhds.2 hG] with y h1 h2
  exact isFrame_of he h1 h2

/-- Two frames at `x` differ by one element of `SO₀(1,2)`, … -/
theorem exists_smul (h : IsFrame B x ψ) (h' : IsFrame B x ψ') : ∃ G : Causal.Flat.lorentz 2, ψ' =ᶠ[𝓝 x] fun y => G • ψ y := by
  obtain ⟨e, he, hx⟩ := B.exists_chart h.1
  obtain ⟨G, hG⟩ := h.2 e he hx
  obtain ⟨G', hG'⟩ := h'.2 e he hx
  refine ⟨G' * G⁻¹, ?_⟩
  filter_upwards [hG, hG'] with y h1 h2
  rw [h1, h2, mul_smul, inv_smul_smul]

/-- … and only one. -/
theorem unique (h : IsFrame B x ψ) {G G' : Causal.Flat.lorentz 2} (hG : (fun y => G • ψ y) =ᶠ[𝓝 x] fun y => G' • ψ y) : G = G' := by
  obtain ⟨e, he, hx⟩ := B.exists_chart h.1
  obtain ⟨k, hk⟩ := h.2 e he hx
  have : G * k = G' * k := chart_unique hx (by
    filter_upwards [hG, hk] with y h1 h2
    rw [mul_smul, mul_smul, ← h2]; exact h1)
  exact mul_right_cancel this

end IsFrame

/-- **The frame `ψ` carried along the path `γ`** gives `c t` at the time `t`: near each time it is one and the same function. -/
structure IsCarried (B : SingularHSStructure S) (γ : C(I, S)) (c : I → S → HS 2) : Prop where
  frame : ∀ t, IsFrame B (γ t) (c t)
  const : ∀ t, ∀ᶠ t' in 𝓝 t, c t' =ᶠ[𝓝 (γ t')] c t

/-- A frame is carried in one way only. -/
theorem IsCarried.unique {γ : C(I, S)} {c c' : I → S → HS 2} (h : IsCarried B γ c) (h' : IsCarried B γ c') (h0 : c 0 =ᶠ[𝓝 (γ 0)] c' 0) (t : I) :
    c t =ᶠ[𝓝 (γ t)] c' t := by
  choose G hG using fun t => (h.frame t).exists_smul (h'.frame t)
  have hl : IsLocallyConstant G := IsLocallyConstant.iff_eventually_eq G |>.2 fun t => by
    have h1 := γ.continuous.continuousAt.eventually (eventually_eventually_nhds.2 (hG t))
    filter_upwards [h.const t, h'.const t, h1] with t' k1 k2 k3
    refine (h.frame t').unique ?_
    filter_upwards [hG t', k1, k2, k3] with y l1 l2 l3 l4
    rw [← l1, l3, l2]; exact l4
  have h1 : G t = G 0 := hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)
  have h2 : G 0 = 1 := (h.frame 0).unique (by
    filter_upwards [hG 0, h0] with y l1 l2
    rw [← l1, one_smul, l2])
  filter_upwards [hG t] with y hy
  rw [hy, h1, h2, one_smul]

/-- **Every frame can be carried along every path of regular points** (the space of the germs is a covering, `GX.DevSpace.isCoveringMap_pt`). -/
theorem exists_isCarried {γ : C(I, S)} (hγ : ∀ t, γ t ∉ B.sing) (hψ : IsFrame B (γ 0) ψ) : ∃ c, IsCarried B γ c ∧ c 0 =ᶠ[𝓝 (γ 0)] ψ := by
  classical
  letI := B.regChartedSpace
  haveI := B.hasGroupoid_reg
  let γ' : C(I, B.regOpens) := ⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩
  let germ : DevSpace (Causal.Flat.lorentz 2) (HS 2) B.regOpens → S → HS 2 := fun d y => d.g • B.chartFor d.pt y
  have hch : ∀ (p : B.regOpens) (y : B.regOpens), chartAt (HS 2) p y = B.chartFor p y := fun p y => rfl
  have hup : ∀ {d d' : DevSpace (Causal.Flat.lorentz 2) (HS 2) B.regOpens} {y : B.regOpens}, d.germ =ᶠ[𝓝 y] d'.germ → germ d =ᶠ[𝓝 (y : S)] germ d' := by
    intro d d' y h
    have h1 := (B.regOpens.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq y) ▸ (Filter.eventually_map.2 h : ∀ᶠ z in map Subtype.val (𝓝 y), germ d z = germ d' z)
    exact h1
  have hfr : ∀ d : DevSpace (Causal.Flat.lorentz 2) (HS 2) B.regOpens, IsFrame B d.pt (germ d) := fun d =>
    isFrame_of (B.chartFor_mem d.pt) (B.mem_chartFor_source d.pt) (G := d.g) (Eventually.of_forall fun _ => rfl)
  obtain ⟨G, hG⟩ := hψ.2 _ (B.chartFor_mem (γ' 0)) (B.mem_chartFor_source (γ' 0))
  have cov := DevSpace.isCoveringMap_pt (G := Causal.Flat.lorentz 2) (X := HS 2) (N := B.regOpens)
  let Γ := cov.liftPath γ' ⟨γ' 0, G⟩ rfl
  have hΓ : ∀ t, (Γ t).pt = γ' t := fun t => congrFun (cov.liftPath_lifts γ' ⟨γ' 0, G⟩ rfl) t
  have hΓ0 : Γ 0 = ⟨γ' 0, G⟩ := cov.liftPath_zero γ' ⟨γ' 0, G⟩ rfl
  refine ⟨fun t => germ (Γ t), ⟨fun t => ?_, fun t => ?_⟩, ?_⟩
  · have := hfr (Γ t)
    rw [hΓ] at this; exact this
  · have h1 : Γ ⁻¹' DevSpace.basic (Γ t) univ ∈ 𝓝 t :=
      Γ.continuous.continuousAt.preimage_mem_nhds (DevSpace.basic_mem_nhds isOpen_univ (mem_univ _))
    filter_upwards [h1] with t' ht'
    have h2 := hup ht'.2
    rw [hΓ] at h2; exact h2
  · show germ (Γ 0) =ᶠ[_] _
    rw [hΓ0]
    exact hG.symm

/-- **`G` is the holonomy of the loop `γ` in the frame `ψ`**: the frame `ψ`, carried along `γ`, comes back as `G ψ`. -/
def IsHol (B : SingularHSStructure S) (γ : Path x x) (ψ : S → HS 2) (G : Causal.Flat.lorentz 2) : Prop :=
  ∃ c, IsCarried B γ.toContinuousMap c ∧ c 0 =ᶠ[𝓝 x] ψ ∧ c 1 =ᶠ[𝓝 x] fun y => G • ψ y

/-- **Every loop of regular points has one holonomy** in a given frame. -/
theorem existsUnique_isHol {γ : Path x x} (hγ : ∀ t, γ t ∉ B.sing) (hψ : IsFrame B x ψ) : ∃! G, IsHol B γ ψ G := by
  obtain ⟨c, hc, h0⟩ := exists_isCarried (B := B) (γ := γ.toContinuousMap) (ψ := ψ) hγ (by simpa using hψ)
  have h0' : c 0 =ᶠ[𝓝 x] ψ := by simpa using h0
  have h1 : IsFrame B x (c 1) := by simpa using hc.frame 1
  obtain ⟨G, hG⟩ := hψ.exists_smul h1
  refine ⟨G, ⟨c, hc, h0', hG⟩, ?_⟩
  rintro G' ⟨c', hc', k0, k1⟩
  have h2 := hc'.unique hc (by simpa using k0.trans h0'.symm) 1
  have h3 : c' 1 =ᶠ[𝓝 x] c 1 := by simpa using h2
  exact hψ.unique (k1.symm.trans (h3.trans hG))

/-- Another frame gives a conjugate holonomy, by the same element for all the loops. -/
theorem IsHol.smul {γ : Path x x} {G : Causal.Flat.lorentz 2} (h : IsHol B γ ψ G) (k : Causal.Flat.lorentz 2) : IsHol B γ (fun y => k • ψ y) (k * G * k⁻¹) := by
  obtain ⟨c, hc, h0, h1⟩ := h
  refine ⟨fun t y => k • c t y, ⟨fun t => (hc.frame t).smul k, fun t => ?_⟩, ?_, ?_⟩
  · filter_upwards [hc.const t] with t' ht'
    filter_upwards [ht'] with y hy
    rw [hy]
  · filter_upwards [h0] with y hy
    rw [hy]
  · filter_upwards [h1] with y hy
    rw [hy, mul_smul, mul_smul, inv_smul_smul]

end Holonomy

/-! ## 4. Two spheres made of the same pieces -/

section Pieces

variable {X Y S S' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace S'] {A : SingularHSStructure X} {B : SingularHSStructure S}
  {B' : SingularHSStructure S'} {H : Set X} {F : OpenPartialHomeomorph X S} {F' : OpenPartialHomeomorph X S'} {z : X}

/-! ### A disc in the two spheres -/

theorem IsFrame.pull {ψ : S → HS 2} (hF : A.IsIso B F) (hz : z ∈ F.source) (h : IsFrame B (F z) ψ) {e : OpenPartialHomeomorph X (HS 2)} (he : e ∈ A.atlas) (hze : z ∈ e.source) :
    ∃ G : Causal.Flat.lorentz 2, ∀ᶠ z' in 𝓝 z, ψ (F z') = G • e z' := by
  obtain ⟨e', he', hze'⟩ := B.exists_chart h.1
  obtain ⟨g, hg⟩ := hF.2 z hz (fun hzs => h.1 ((hF.1 z hz).2 hzs)) e he hze e' he' hze'
  obtain ⟨G, hG⟩ := h.2 e' he' hze'
  refine ⟨G * g, ?_⟩
  filter_upwards [hg, (F.continuousAt hz).eventually hG] with y h1 h2
  rw [h2, h1, mul_smul]

theorem frames_eq_of_disc (hF : A.IsIso B F) (hz : z ∈ F.source) (hH : IsOpen H) (hzH : z ∈ closure H) {ψ₁ ψ₂ : S → HS 2} (h₁ : IsFrame B (F z) ψ₁) (h₂ : IsFrame B (F z) ψ₂)
    (h : ∀ᶠ z' in 𝓝[closure H] z, ψ₁ (F z') = ψ₂ (F z')) : ψ₁ =ᶠ[𝓝 (F z)] ψ₂ := by
  obtain ⟨e, he, hze⟩ := A.exists_chart (fun hzs => h₁.1 ((hF.1 z hz).2 hzs) : z ∉ A.sing)
  obtain ⟨G₁, k₁⟩ := h₁.pull hF hz he hze
  obtain ⟨G₂, k₂⟩ := h₂.pull hF hz he hze
  have h3 := (eventually_nhdsWithin_iff.1 h).and (k₁.and (k₂.and (e.open_source.mem_nhds hze)))
  obtain ⟨z', l1, hz'⟩ := ((eventually_eventually_nhds.2 h3).and_frequently (mem_closure_iff_frequently.1 hzH)).exists
  have l2 := l1.self_of_nhds
  have hG : G₁ = G₂ := chart_unique (l2.2.2.2) (by
    filter_upwards [l1, hH.mem_nhds hz'] with y m1 m2
    rw [← m1.2.1, ← m1.2.2.1]; exact m1.1 (subset_closure m2))
  subst hG
  have h4 : ∀ᶠ z' in 𝓝 z, ψ₁ (F z') = ψ₂ (F z') := by filter_upwards [k₁, k₂] with y m1 m2; rw [m1, m2]
  have h5 : ContinuousAt F.symm (F z) := F.symm.continuousAt (F.map_source hz)
  have h6 := h5.eventually ((F.left_inv hz).symm ▸ h4 : ∀ᶠ z' in 𝓝 (F.symm (F z)), ψ₁ (F z') = ψ₂ (F z'))
  filter_upwards [h6, F.open_target.mem_nhds (F.map_source hz)] with y m1 m2
  rwa [F.right_inv m2] at m1

theorem exists_frame_disc (hF : A.IsIso B F) (hF' : A.IsIso B' F') (hz : z ∈ F.source) (hz' : z ∈ F'.source) {ψ : S → HS 2} (h : IsFrame B (F z) ψ) :
    ∃ ψ', IsFrame B' (F' z) ψ' ∧ ∀ᶠ y in 𝓝 z, ψ (F y) = ψ' (F' y) := by
  have hzs : z ∉ A.sing := fun hzs => h.1 ((hF.1 z hz).2 hzs)
  obtain ⟨e, he, hze⟩ := A.exists_chart hzs
  obtain ⟨G, hG⟩ := h.pull hF hz he hze
  obtain ⟨e', he', hze'⟩ := B'.exists_chart (fun h => hzs ((hF'.1 z hz').1 h) : F' z ∉ B'.sing)
  obtain ⟨g, hg⟩ := hF'.2 z hz' hzs e he hze e' he' hze'
  refine ⟨fun y => (G * g⁻¹) • e' y, (isFrame_chart he' hze').smul _, ?_⟩
  filter_upwards [hG, hg] with y h1 h2
  rw [h1, h2, mul_smul, inv_smul_smul]

/-! ### The annulus in the two spheres -/

/-- `ℓ` is a system of labels on the closed strip: it is the one of the normal form on the two sides, … -/
structure IsLabels (c : ℝ) (ℓ : ℝ × ℝ → HS 2) : Prop where
  past : ∀ x, ℓ (x, x - 1) = labelPt true (x, x - 1)
  fut : ∀ x, ℓ (x, x) = labelPt true (x, x)
  /-- … it determines an element of `SO₀(1,2)`, … -/
  unique : ∀ w ∈ closedStrip, ∀ G G' : Causal.Flat.lorentz 2, (∀ᶠ w' in 𝓝[closedStrip] w, G • ℓ w' = G' • ℓ w') → G = G'
  /-- … and the translation by `c` is an element of `SO₀(1,2)`. -/
  trans : ∀ n : ℤ, ∃ k : Causal.Flat.lorentz 2, ∀ w ∈ closedStrip, ℓ (w.1 + n * c, w.2 + n * c) = k • ℓ w

/-- `Ψ` is the closed annulus of a sphere `B` with its labels. -/
structure IsSpread (B : SingularHSStructure S) (F₁ : OpenPartialHomeomorph X S) (F₂ : OpenPartialHomeomorph Y S) (K₁ : Set X) (K₂ : Set Y) (p₁ : ℝ → X) (p₂ : ℝ → Y) (c : ℝ)
    (Ψ : ℝ × ℝ → S) (ℓ : ℝ × ℝ → HS 2) : Prop where
  quot : IsQuotientMap (Sum.elim (fun z : K₁ => F₁ z) (Sum.elim (fun z : K₂ => F₂ z) (fun w : closedStrip => Ψ w)))
  disj : ∀ z ∈ K₁, ∀ y ∈ K₂, F₁ z ≠ F₂ y
  past : ∀ z ∈ K₁, ∀ w ∈ closedStrip, F₁ z = Ψ w ↔ w.2 = w.1 - 1 ∧ z = p₁ w.1
  fut : ∀ z ∈ K₂, ∀ w ∈ closedStrip, F₂ z = Ψ w ↔ w.2 = w.1 ∧ z = p₂ w.1
  eq_iff : ∀ w ∈ closedStrip, ∀ w' ∈ closedStrip, Ψ w = Ψ w' ↔ ∃ n : ℤ, w' = (w.1 + n * c, w.2 + n * c)
  reg : ∀ w ∈ closedStrip, Ψ w ∉ B.sing
  reads : ∀ w ∈ closedStrip, ∀ e ∈ B.atlas, Ψ w ∈ e.source → ∃ G : Causal.Flat.lorentz 2, ∀ᶠ w' in 𝓝[closedStrip] w, e (Ψ w') = G • ℓ w'

namespace IsSpread

variable {F₁ : OpenPartialHomeomorph X S} {F₂ : OpenPartialHomeomorph Y S} {K₁ : Set X} {K₂ : Set Y} {p₁ : ℝ → X} {p₂ : ℝ → Y} {c : ℝ}
    {Ψ : ℝ × ℝ → S} {ℓ : ℝ × ℝ → HS 2} {w : ℝ × ℝ}

theorem cont (h : IsSpread B F₁ F₂ K₁ K₂ p₁ p₂ c Ψ ℓ) : Continuous fun w : closedStrip => Ψ w :=
  h.quot.continuous.comp (continuous_inr.comp continuous_inr)

theorem tendsto (h : IsSpread B F₁ F₂ K₁ K₂ p₁ p₂ c Ψ ℓ) (hw : w ∈ closedStrip) : Tendsto Ψ (𝓝[closedStrip] w) (𝓝 (Ψ w)) :=
  (continuousOn_iff_continuous_restrict.2 h.cont) w hw

theorem frame (h : IsSpread B F₁ F₂ K₁ K₂ p₁ p₂ c Ψ ℓ) (hw : w ∈ closedStrip) {ψ : S → HS 2} (hψ : IsFrame B (Ψ w) ψ) :
    ∃ k : Causal.Flat.lorentz 2, ∀ᶠ w' in 𝓝[closedStrip] w, ψ (Ψ w') = k • ℓ w' := by
  obtain ⟨e, he, hwe⟩ := B.exists_chart hψ.1
  obtain ⟨G, hG⟩ := hψ.2 e he hwe
  obtain ⟨g, hg⟩ := h.reads w hw e he hwe
  refine ⟨G * g, ?_⟩
  filter_upwards [hg, (h.tendsto hw).eventually hG] with y h1 h2
  rw [h2, h1, mul_smul]

theorem exists_frame (h : IsSpread B F₁ F₂ K₁ K₂ p₁ p₂ c Ψ ℓ) (hw : w ∈ closedStrip) (k : Causal.Flat.lorentz 2) :
    ∃ ψ, IsFrame B (Ψ w) ψ ∧ ∀ᶠ w' in 𝓝[closedStrip] w, ψ (Ψ w') = k • ℓ w' := by
  obtain ⟨e, he, hwe⟩ := B.exists_chart (h.reg w hw)
  obtain ⟨g, hg⟩ := h.reads w hw e he hwe
  refine ⟨fun y => (k * g⁻¹) • e y, (isFrame_chart he hwe).smul _, ?_⟩
  filter_upwards [hg] with y h1
  rw [h1, mul_smul, inv_smul_smul]

theorem frames_eq (h : IsSpread B F₁ F₂ K₁ K₂ p₁ p₂ c Ψ ℓ) (hℓ : IsLabels c ℓ) (hw : w ∈ closedStrip) {ψ₁ ψ₂ : S → HS 2} (h₁ : IsFrame B (Ψ w) ψ₁) (h₂ : IsFrame B (Ψ w) ψ₂)
    {k : Causal.Flat.lorentz 2} (k₁ : ∀ᶠ w' in 𝓝[closedStrip] w, ψ₁ (Ψ w') = k • ℓ w') (k₂ : ∀ᶠ w' in 𝓝[closedStrip] w, ψ₂ (Ψ w') = k • ℓ w') : ψ₁ =ᶠ[𝓝 (Ψ w)] ψ₂ := by
  obtain ⟨G, hG⟩ := h₁.exists_smul h₂
  have : G * k = k := hℓ.unique w hw _ _ (by
    filter_upwards [k₁, k₂, (h.tendsto hw).eventually hG] with y l1 l2 l3
    rw [← l2, l3, l1, mul_smul])
  have h1 : G = 1 := mul_eq_right.1 this
  filter_upwards [hG] with y hy
  rw [hy, h1, one_smul]

end IsSpread

end Pieces

section Two

variable {X Y S S' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace S'] {A₁ : SingularHSStructure X} {A₂ : SingularHSStructure Y}
  {B : SingularHSStructure S} {B' : SingularHSStructure S'} {H₁ : Set X} {H₂ : Set Y} {F₁ : OpenPartialHomeomorph X S} {F₂ : OpenPartialHomeomorph Y S}
  {F₁' : OpenPartialHomeomorph X S'} {F₂' : OpenPartialHomeomorph Y S'} {p₁ : ℝ → X} {p₂ : ℝ → Y} {c : ℝ} {Ψ : ℝ × ℝ → S} {Ψ' : ℝ × ℝ → S'} {ℓ ℓ' : ℝ × ℝ → HS 2}

/-- The pieces of a sphere. -/
abbrev Pieces (K₁ : Set X) (K₂ : Set Y) : Type _ := K₁ ⊕ K₂ ⊕ closedStrip

/-- The pieces on the sphere. -/
def piecesMap (F₁ : OpenPartialHomeomorph X S) (F₂ : OpenPartialHomeomorph Y S) (K₁ : Set X) (K₂ : Set Y) (Ψ : ℝ × ℝ → S) : Pieces K₁ K₂ → S :=
  Sum.elim (fun z : K₁ => F₁ z) (Sum.elim (fun z : K₂ => F₂ z) (fun w : closedStrip => Ψ w))

/-- **The correspondence of the frames** of two spheres made of the same pieces. -/
def Corr (F₁ : OpenPartialHomeomorph X S) (F₂ : OpenPartialHomeomorph Y S) (F₁' : OpenPartialHomeomorph X S') (F₂' : OpenPartialHomeomorph Y S') (K₁ : Set X) (K₂ : Set Y)
    (Ψ : ℝ × ℝ → S) (Ψ' : ℝ × ℝ → S') (ℓ ℓ' : ℝ × ℝ → HS 2) : Pieces K₁ K₂ → (S → HS 2) → (S' → HS 2) → Prop
  | Sum.inl z, ψ, ψ' => ∀ᶠ y : K₁ in 𝓝 z, ψ (F₁ y) = ψ' (F₁' y)
  | Sum.inr (Sum.inl z), ψ, ψ' => ∀ᶠ y : K₂ in 𝓝 z, ψ (F₂ y) = ψ' (F₂' y)
  | Sum.inr (Sum.inr w), ψ, ψ' => ∃ k : Causal.Flat.lorentz 2, ∀ᶠ w' : closedStrip in 𝓝 w, ψ (Ψ w') = k • ℓ w' ∧ ψ' (Ψ' w') = k • ℓ' w'

/-- The data of two spheres with the same pieces. -/
structure IsPair (A₁ : SingularHSStructure X) (A₂ : SingularHSStructure Y) (H₁ : Set X) (H₂ : Set Y) (B : SingularHSStructure S) (B' : SingularHSStructure S')
    (F₁ : OpenPartialHomeomorph X S) (F₂ : OpenPartialHomeomorph Y S) (F₁' : OpenPartialHomeomorph X S') (F₂' : OpenPartialHomeomorph Y S')
    (p₁ : ℝ → X) (p₂ : ℝ → Y) (c : ℝ) (Ψ : ℝ × ℝ → S) (Ψ' : ℝ × ℝ → S') (ℓ ℓ' : ℝ × ℝ → HS 2) : Prop where
  spread : IsSpread B F₁ F₂ (closure H₁) (closure H₂) p₁ p₂ c Ψ ℓ
  spread' : IsSpread B' F₁' F₂' (closure H₁) (closure H₂) p₁ p₂ c Ψ' ℓ'
  labels : IsLabels c ℓ
  labels' : IsLabels c ℓ'
  trans : ∀ n : ℤ, ∃ k : Causal.Flat.lorentz 2, ∀ w ∈ closedStrip, ℓ (w.1 + n * c, w.2 + n * c) = k • ℓ w ∧ ℓ' (w.1 + n * c, w.2 + n * c) = k • ℓ' w
  open₁ : IsOpen H₁
  open₂ : IsOpen H₂
  iso₁ : A₁.IsIso B F₁
  iso₂ : A₂.IsIso B F₂
  iso₁' : A₁.IsIso B' F₁'
  iso₂' : A₂.IsIso B' F₂'
  source₁ : closure H₁ ⊆ F₁.source
  source₂ : closure H₂ ⊆ F₂.source
  source₁' : closure H₁ ⊆ F₁'.source
  source₂' : closure H₂ ⊆ F₂'.source
  mem₁ : ∀ x, p₁ x ∈ closure H₁
  mem₂ : ∀ x, p₂ x ∈ closure H₂
  cont₁ : Continuous p₁
  cont₂ : Continuous p₂
  /-- the points of the circles are read by the labels of the sides -/
  reads₁ : ∀ x, ∀ e ∈ A₁.atlas, p₁ x ∈ e.source → ∃ m : Causal.Flat.lorentz 2, ∀ᶠ x' in 𝓝 x, e (p₁ x') = m • labelPt true (x', x' - 1)
  reads₂ : ∀ x, ∀ e ∈ A₂.atlas, p₂ x ∈ e.source → ∃ m : Causal.Flat.lorentz 2, ∀ᶠ x' in 𝓝 x, e (p₂ x') = m • labelPt true (x', x')

theorem side_unique (τ : Bool) {x : ℝ} {G G' : Causal.Flat.lorentz 2}
    (h : ∀ᶠ x' in 𝓝 x, G • labelPt true (x', cond τ x' (x' - 1)) = G' • labelPt true (x', cond τ x' (x' - 1))) : G = G' := by
  refine lorentz_eq_of_arc (b := τ) (D := id) (a := x) IsOpenMap.id ?_
  filter_upwards [h] with x' hx'
  cases τ
  · have e : labelPt true (x', x' - 1) = bdPt false x' := by rw [(labelPt_sides true x').2, (labelPt_sides true x').1]; rfl
    change G • labelPt true (x', x' - 1) = G' • labelPt true (x', x' - 1) at hx'
    rw [e] at hx'; exact hx'
  · have e : labelPt true (x', x') = bdPt true x' := (labelPt_sides true x').1
    change G • labelPt true (x', x') = G' • labelPt true (x', x') at hx'
    rw [e] at hx'; exact hx'

/-- **On a circle the two correspondences agree**: that of the disc and that of the annulus. -/
theorem seam (τ : Bool) {X : Type*} [TopologicalSpace X] {A : SingularHSStructure X} {H : Set X} {F : OpenPartialHomeomorph X S} {F' : OpenPartialHomeomorph X S'} {p : ℝ → X}
    (hF : A.IsIso B F) (hF' : A.IsIso B' F') (hs : closure H ⊆ F.source) (hs' : closure H ⊆ F'.source) (hp : Continuous p) (hpH : ∀ x, p x ∈ closure H)
    (hr : ∀ x, ∀ e ∈ A.atlas, p x ∈ e.source → ∃ m : Causal.Flat.lorentz 2, ∀ᶠ x' in 𝓝 x, e (p x') = m • labelPt true (x', cond τ x' (x' - 1)))
    (hq : ∀ x, F (p x) = Ψ (x, cond τ x (x - 1))) (hq' : ∀ x, F' (p x) = Ψ' (x, cond τ x (x - 1)))
    (hℓ : ∀ x, ℓ (x, cond τ x (x - 1)) = labelPt true (x, cond τ x (x - 1))) (hℓ' : ∀ x, ℓ' (x, cond τ x (x - 1)) = labelPt true (x, cond τ x (x - 1)))
    {ψ : S → HS 2} {ψ' : S' → HS 2} {x : ℝ} (hψ : IsFrame B (F (p x)) ψ) (hψ' : IsFrame B' (F' (p x)) ψ')
    (hk : ∃ k : Causal.Flat.lorentz 2, ∀ᶠ w' in 𝓝[closedStrip] (x, cond τ x (x - 1)), ψ (Ψ w') = k • ℓ w')
    (hk' : ∃ k : Causal.Flat.lorentz 2, ∀ᶠ w' in 𝓝[closedStrip] (x, cond τ x (x - 1)), ψ' (Ψ' w') = k • ℓ' w') :
    (∀ᶠ y in 𝓝[closure H] (p x), ψ (F y) = ψ' (F' y)) ↔
      ∃ k : Causal.Flat.lorentz 2, ∀ᶠ w' in 𝓝[closedStrip] (x, cond τ x (x - 1)), ψ (Ψ w') = k • ℓ w' ∧ ψ' (Ψ' w') = k • ℓ' w' := by
  have hm : ∀ x : ℝ, (x, cond τ x (x - 1)) ∈ closedStrip := fun x => by cases τ <;> constructor <;> simp
  have hc : Tendsto (fun x' : ℝ => (x', cond τ x' (x' - 1))) (𝓝 x) (𝓝[closedStrip] (x, cond τ x (x - 1))) :=
    tendsto_nhdsWithin_iff.2 ⟨(by cases τ <;> simp only [cond_true, cond_false] <;> fun_prop : Continuous fun x' : ℝ => (x', cond τ x' (x' - 1))).continuousAt, Eventually.of_forall hm⟩
  have hd : Tendsto p (𝓝 x) (𝓝[closure H] (p x)) := tendsto_nhdsWithin_iff.2 ⟨hp.continuousAt, Eventually.of_forall hpH⟩
  constructor
  · intro h
    obtain ⟨k, hk⟩ := hk
    obtain ⟨k', hk'⟩ := hk'
    have : k = k' := side_unique τ (x := x) (by
      filter_upwards [hd.eventually h, hc.eventually hk, hc.eventually hk'] with x' l1 l2 l3
      rw [← hℓ, ← l2, ← hq, l1, hq', l3, hℓ', hℓ])
    subst this
    exact ⟨k, hk.and hk'⟩
  · rintro ⟨k, hk⟩
    obtain ⟨e, he, hxe⟩ := A.exists_chart (fun hzs => hψ.1 ((hF.1 _ (hs (hpH x))).2 hzs) : p x ∉ A.sing)
    obtain ⟨G₁, k₁⟩ := hψ.pull hF (hs (hpH x)) he hxe
    obtain ⟨G₂, k₂⟩ := hψ'.pull hF' (hs' (hpH x)) he hxe
    obtain ⟨m, hm⟩ := hr x e he hxe
    have : G₁ * m = G₂ * m := side_unique τ (x := x) (by
      filter_upwards [hm, hp.continuousAt.eventually k₁, hp.continuousAt.eventually k₂, hc.eventually hk] with x' l1 l2 l3 l4
      rw [mul_smul, mul_smul, ← l1, ← l2, ← l3, hq, hq', l4.1, l4.2, hℓ, hℓ'])
    have hG := mul_right_cancel this
    subst hG
    refine nhdsWithin_le_nhds ?_
    filter_upwards [k₁, k₂] with y l1 l2
    rw [l1, l2]

namespace IsPair

variable (h : IsPair A₁ A₂ H₁ H₂ B B' F₁ F₂ F₁' F₂' p₁ p₂ c Ψ Ψ' ℓ ℓ')
include h

/-- The two spheres are glued in the same way. -/
theorem fibres (n m : Pieces (closure H₁) (closure H₂)) :
    piecesMap F₁ F₂ (closure H₁) (closure H₂) Ψ n = piecesMap F₁ F₂ (closure H₁) (closure H₂) Ψ m ↔
      piecesMap F₁' F₂' (closure H₁) (closure H₂) Ψ' n = piecesMap F₁' F₂' (closure H₁) (closure H₂) Ψ' m := by
  have a := h.spread
  have b := h.spread'
  rcases n with ⟨z, hz⟩ | ⟨z, hz⟩ | ⟨w, hw⟩ <;> rcases m with ⟨z', hz'⟩ | ⟨z', hz'⟩ | ⟨w', hw'⟩
  · exact (F₁.injOn.eq_iff (h.source₁ hz) (h.source₁ hz')).trans (F₁'.injOn.eq_iff (h.source₁' hz) (h.source₁' hz')).symm
  · exact iff_of_false (a.disj z hz z' hz') (b.disj z hz z' hz')
  · exact (a.past z hz w' hw').trans (b.past z hz w' hw').symm
  · exact iff_of_false (a.disj z' hz' z hz).symm (b.disj z' hz' z hz).symm
  · exact (F₂.injOn.eq_iff (h.source₂ hz) (h.source₂ hz')).trans (F₂'.injOn.eq_iff (h.source₂' hz) (h.source₂' hz')).symm
  · exact (a.fut z hz w' hw').trans (b.fut z hz w' hw').symm
  · exact eq_comm.trans ((a.past z' hz' w hw).trans ((b.past z' hz' w hw).symm.trans eq_comm))
  · exact eq_comm.trans ((a.fut z' hz' w hw).trans ((b.fut z' hz' w hw).symm.trans eq_comm))
  · exact (a.eq_iff w hw w' hw').trans (b.eq_iff w hw w' hw').symm

/-- **The homeomorphism of the two spheres which is the identity on the pieces.** -/
theorem exists_homeo : ∃ Φ : S ≃ₜ S', ∀ n, Φ (piecesMap F₁ F₂ (closure H₁) (closure H₂) Ψ n) = piecesMap F₁' F₂' (closure H₁) (closure H₂) Ψ' n := by
  have hq : IsQuotientMap (piecesMap F₁ F₂ (closure H₁) (closure H₂) Ψ) := h.spread.quot
  have hq' : IsQuotientMap (piecesMap F₁' F₂' (closure H₁) (closure H₂) Ψ') := h.spread'.quot
  let f : S → S' := fun x => piecesMap F₁' F₂' (closure H₁) (closure H₂) Ψ' (Function.surjInv hq.surjective x)
  let g : S' → S := fun x => piecesMap F₁ F₂ (closure H₁) (closure H₂) Ψ (Function.surjInv hq'.surjective x)
  have hf : ∀ n, f (piecesMap F₁ F₂ (closure H₁) (closure H₂) Ψ n) = piecesMap F₁' F₂' (closure H₁) (closure H₂) Ψ' n := fun n => (h.fibres _ _).1 (Function.surjInv_eq hq.surjective _)
  have hg : ∀ n, g (piecesMap F₁' F₂' (closure H₁) (closure H₂) Ψ' n) = piecesMap F₁ F₂ (closure H₁) (closure H₂) Ψ n := fun n => (h.fibres _ _).2 (Function.surjInv_eq hq'.surjective _)
  refine ⟨⟨⟨f, g, fun x => ?_, fun x => ?_⟩, hq.continuous_iff.2 ?_, hq'.continuous_iff.2 ?_⟩, hf⟩
  · obtain ⟨n, rfl⟩ := hq.surjective x; rw [hf, hg]
  · obtain ⟨n, rfl⟩ := hq'.surjective x; rw [hg, hf]
  · rw [show f ∘ _ = _ from funext hf]; exact hq'.continuous
  · rw [show g ∘ _ = _ from funext hg]; exact hq.continuous

end IsPair

end Two

section Two

variable {X Y S S' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace S'] {A₁ : SingularHSStructure X} {A₂ : SingularHSStructure Y}
  {B : SingularHSStructure S} {B' : SingularHSStructure S'} {H₁ : Set X} {H₂ : Set Y} {F₁ : OpenPartialHomeomorph X S} {F₂ : OpenPartialHomeomorph Y S}
  {F₁' : OpenPartialHomeomorph X S'} {F₂' : OpenPartialHomeomorph Y S'} {p₁ : ℝ → X} {p₂ : ℝ → Y} {c : ℝ} {Ψ : ℝ × ℝ → S} {Ψ' : ℝ × ℝ → S'} {ℓ ℓ' : ℝ × ℝ → HS 2}

namespace IsPair

variable (h : IsPair A₁ A₂ H₁ H₂ B B' F₁ F₂ F₁' F₂' p₁ p₂ c Ψ Ψ' ℓ ℓ')
include h

local notation "qq" => piecesMap F₁ F₂ (closure H₁) (closure H₂) Ψ
local notation "qq'" => piecesMap F₁' F₂' (closure H₁) (closure H₂) Ψ'
local notation "CC" => Corr F₁ F₂ F₁' F₂' (closure H₁) (closure H₂) Ψ Ψ' ℓ ℓ'

omit h in
theorem corr_strip {w : closedStrip} {ψ : S → HS 2} {ψ' : S' → HS 2} : CC (Sum.inr (Sum.inr w)) ψ ψ' ↔
    ∃ k : Causal.Flat.lorentz 2, ∀ᶠ w' in 𝓝[closedStrip] (w : ℝ × ℝ), ψ (Ψ w') = k • ℓ w' ∧ ψ' (Ψ' w') = k • ℓ' w' :=
  exists_congr fun k => eventually_nhds_subtype_iff closedStrip w fun w' => ψ (Ψ w') = k • ℓ w' ∧ ψ' (Ψ' w') = k • ℓ' w'

omit h in
theorem corr_disc₁ {z : closure H₁} {ψ : S → HS 2} {ψ' : S' → HS 2} : CC (Sum.inl z) ψ ψ' ↔ ∀ᶠ y in 𝓝[closure H₁] (z : X), ψ (F₁ y) = ψ' (F₁' y) :=
  eventually_nhds_subtype_iff (closure H₁) z fun y => ψ (F₁ y) = ψ' (F₁' y)

omit h in
theorem corr_disc₂ {z : closure H₂} {ψ : S → HS 2} {ψ' : S' → HS 2} : CC (Sum.inr (Sum.inl z)) ψ ψ' ↔ ∀ᶠ y in 𝓝[closure H₂] (z : Y), ψ (F₂ y) = ψ' (F₂' y) :=
  eventually_nhds_subtype_iff (closure H₂) z fun y => ψ (F₂ y) = ψ' (F₂' y)

/-- A frame has a correspondent, … -/
theorem corr_exists (n : Pieces (closure H₁) (closure H₂)) {ψ : S → HS 2} (hψ : IsFrame B (qq n) ψ) : ∃ ψ', IsFrame B' (qq' n) ψ' ∧ CC n ψ ψ' := by
  rcases n with z | z | w
  · obtain ⟨ψ', h1, h2⟩ := exists_frame_disc h.iso₁ h.iso₁' (h.source₁ z.2) (h.source₁' z.2) hψ
    exact ⟨ψ', h1, corr_disc₁.2 (nhdsWithin_le_nhds h2)⟩
  · obtain ⟨ψ', h1, h2⟩ := exists_frame_disc h.iso₂ h.iso₂' (h.source₂ z.2) (h.source₂' z.2) hψ
    exact ⟨ψ', h1, corr_disc₂.2 (nhdsWithin_le_nhds h2)⟩
  · obtain ⟨k, hk⟩ := h.spread.frame w.2 hψ
    obtain ⟨ψ', h1, h2⟩ := h.spread'.exists_frame w.2 k
    exact ⟨ψ', h1, corr_strip.2 ⟨k, hk.and h2⟩⟩

/-- … and only one germ. -/
theorem corr_unique (n : Pieces (closure H₁) (closure H₂)) {ψ : S → HS 2} {ψ₁ ψ₂ : S' → HS 2} (h₁ : IsFrame B' (qq' n) ψ₁) (h₂ : IsFrame B' (qq' n) ψ₂) (k₁ : CC n ψ ψ₁) (k₂ : CC n ψ ψ₂) :
    ψ₁ =ᶠ[𝓝 (qq' n)] ψ₂ := by
  rcases n with z | z | w
  · refine frames_eq_of_disc h.iso₁' (h.source₁' z.2) h.open₁ z.2 h₁ h₂ ?_
    filter_upwards [corr_disc₁.1 k₁, corr_disc₁.1 k₂] with y l1 l2
    rw [← l1, l2]
  · refine frames_eq_of_disc h.iso₂' (h.source₂' z.2) h.open₂ z.2 h₁ h₂ ?_
    filter_upwards [corr_disc₂.1 k₁, corr_disc₂.1 k₂] with y l1 l2
    rw [← l1, l2]
  · obtain ⟨a, ha⟩ := corr_strip.1 k₁
    obtain ⟨b, hb⟩ := corr_strip.1 k₂
    have : a = b := h.labels.unique w w.2 _ _ (by filter_upwards [ha, hb] with y l1 l2; rw [← l1.1, l2.1])
    subst this
    exact h.spread'.frames_eq h.labels' w.2 h₁ h₂ (ha.mono fun _ l => l.2) (hb.mono fun _ l => l.2)

omit h in
theorem corr_smul (n : Pieces (closure H₁) (closure H₂)) {ψ : S → HS 2} {ψ' : S' → HS 2} (k : CC n ψ ψ') (G : Causal.Flat.lorentz 2) : CC n (fun y => G • ψ y) (fun y => G • ψ' y) := by
  rcases n with z | z | w
  · exact Eventually.mono k fun y hy => congrArg (G • ·) hy
  · exact Eventually.mono k fun y hy => congrArg (G • ·) hy
  · obtain ⟨a, ha⟩ := k
    refine ⟨G * a, ha.mono fun y hy => ?_⟩
    constructor
    · show G • ψ (Ψ y) = _; rw [hy.1, mul_smul]
    · show G • ψ' (Ψ' y) = _; rw [hy.2, mul_smul]

omit h in
theorem corr_eventually (n : Pieces (closure H₁) (closure H₂)) {ψ : S → HS 2} {ψ' : S' → HS 2} (k : CC n ψ ψ') : ∀ᶠ m in 𝓝 n, CC m ψ ψ' := by
  rcases n with z | z | w
  · rw [nhds_inl, eventually_map]; exact eventually_eventually_nhds.2 k
  · rw [nhds_inr, eventually_map, nhds_inl, eventually_map]; exact eventually_eventually_nhds.2 k
  · rw [nhds_inr, eventually_map, nhds_inr, eventually_map]
    obtain ⟨a, ha⟩ := k
    exact (eventually_eventually_nhds.2 ha).mono fun _ hm => ⟨a, hm⟩

theorem corr_congr (n : Pieces (closure H₁) (closure H₂)) {ψ ψ₁ : S → HS 2} {ψ' : S' → HS 2} (k : CC n ψ ψ') (e : ψ₁ =ᶠ[𝓝 (qq n)] ψ) : CC n ψ₁ ψ' := by
  have hc : Continuous qq := h.spread.quot.continuous
  have h1 := hc.continuousAt.eventually e
  rcases n with z | z | w
  · rw [nhds_inl, eventually_map] at h1
    filter_upwards [k, h1] with y l1 l2
    exact Eq.trans l2 l1
  · rw [nhds_inr, eventually_map, nhds_inl, eventually_map] at h1
    filter_upwards [k, h1] with y l1 l2
    exact Eq.trans l2 l1
  · rw [nhds_inr, eventually_map, nhds_inr, eventually_map] at h1
    obtain ⟨a, ha⟩ := k
    refine ⟨a, ?_⟩
    filter_upwards [ha, h1] with y l1 l2
    exact ⟨Eq.trans l2 l1.1, l1.2⟩

theorem mem_p₁ (x : ℝ) : p₁ x ∈ closure H₁ ∧ F₁ (p₁ x) = Ψ (x, x - 1) ∧ F₁' (p₁ x) = Ψ' (x, x - 1) := by
  have hm : (x, x - 1) ∈ closedStrip := ⟨le_rfl, by simp⟩
  exact ⟨h.mem₁ x, (h.spread.past _ (h.mem₁ x) _ hm).2 ⟨rfl, rfl⟩, (h.spread'.past _ (h.mem₁ x) _ hm).2 ⟨rfl, rfl⟩⟩

theorem mem_p₂ (x : ℝ) : p₂ x ∈ closure H₂ ∧ F₂ (p₂ x) = Ψ (x, x) ∧ F₂' (p₂ x) = Ψ' (x, x) := by
  have hm : (x, x) ∈ closedStrip := ⟨by simp, le_rfl⟩
  exact ⟨h.mem₂ x, (h.spread.fut _ (h.mem₂ x) _ hm).2 ⟨rfl, rfl⟩, (h.spread'.fut _ (h.mem₂ x) _ hm).2 ⟨rfl, rfl⟩⟩

theorem seam₁ {x : ℝ} {ψ : S → HS 2} {ψ' : S' → HS 2} (hψ : IsFrame B (F₁ (p₁ x)) ψ) (hψ' : IsFrame B' (F₁' (p₁ x)) ψ') :
    (∀ᶠ y in 𝓝[closure H₁] (p₁ x), ψ (F₁ y) = ψ' (F₁' y)) ↔
      ∃ k : Causal.Flat.lorentz 2, ∀ᶠ w' in 𝓝[closedStrip] (x, x - 1), ψ (Ψ w') = k • ℓ w' ∧ ψ' (Ψ' w') = k • ℓ' w' := by
  have hm : (x, x - 1) ∈ closedStrip := ⟨le_rfl, by simp⟩
  exact seam false h.iso₁ h.iso₁' h.source₁ h.source₁' h.cont₁ (fun x => (h.mem_p₁ x).1) h.reads₁ (fun x => (h.mem_p₁ x).2.1) (fun x => (h.mem_p₁ x).2.2) h.labels.past h.labels'.past hψ hψ'
    (h.spread.frame hm ((h.mem_p₁ x).2.1 ▸ hψ)) (h.spread'.frame hm ((h.mem_p₁ x).2.2 ▸ hψ'))

theorem seam₂ {x : ℝ} {ψ : S → HS 2} {ψ' : S' → HS 2} (hψ : IsFrame B (F₂ (p₂ x)) ψ) (hψ' : IsFrame B' (F₂' (p₂ x)) ψ') :
    (∀ᶠ y in 𝓝[closure H₂] (p₂ x), ψ (F₂ y) = ψ' (F₂' y)) ↔
      ∃ k : Causal.Flat.lorentz 2, ∀ᶠ w' in 𝓝[closedStrip] (x, x), ψ (Ψ w') = k • ℓ w' ∧ ψ' (Ψ' w') = k • ℓ' w' := by
  have hm : (x, x) ∈ closedStrip := ⟨by simp, le_rfl⟩
  exact seam true h.iso₂ h.iso₂' h.source₂ h.source₂' h.cont₂ (fun x => (h.mem_p₂ x).1) h.reads₂ (fun x => (h.mem_p₂ x).2.1) (fun x => (h.mem_p₂ x).2.2) h.labels.fut h.labels'.fut hψ hψ'
    (h.spread.frame hm ((h.mem_p₂ x).2.1 ▸ hψ)) (h.spread'.frame hm ((h.mem_p₂ x).2.2 ▸ hψ'))

/-- The translation of the strip by `c` keeps the correspondence. -/
theorem corr_trans {w w' : ℝ × ℝ} (n : ℤ) (e : w' = (w.1 + n * c, w.2 + n * c)) {ψ : S → HS 2} {ψ' : S' → HS 2}
    (k : ∃ k : Causal.Flat.lorentz 2, ∀ᶠ v in 𝓝[closedStrip] w, ψ (Ψ v) = k • ℓ v ∧ ψ' (Ψ' v) = k • ℓ' v) :
    ∃ k : Causal.Flat.lorentz 2, ∀ᶠ v in 𝓝[closedStrip] w', ψ (Ψ v) = k • ℓ v ∧ ψ' (Ψ' v) = k • ℓ' v := by
  obtain ⟨k, hk⟩ := k
  obtain ⟨g, hg⟩ := h.trans (-n)
  refine ⟨k * g, ?_⟩
  have hm : ∀ v ∈ closedStrip, (v.1 + ((-n : ℤ) : ℝ) * c, v.2 + ((-n : ℤ) : ℝ) * c) ∈ closedStrip := fun v hv =>
    ⟨by simp only; linarith [hv.1], by simp only; linarith [hv.2]⟩
  have hc : Tendsto (fun v : ℝ × ℝ => (v.1 + ((-n : ℤ) : ℝ) * c, v.2 + ((-n : ℤ) : ℝ) * c)) (𝓝[closedStrip] w') (𝓝[closedStrip] w) := by
    have h1 : w = (w'.1 + ((-n : ℤ) : ℝ) * c, w'.2 + ((-n : ℤ) : ℝ) * c) := by rw [e]; push_cast; ext <;> simp
    rw [h1]
    exact tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun v : ℝ × ℝ => (v.1 + ((-n : ℤ) : ℝ) * c, v.2 + ((-n : ℤ) : ℝ) * c)).tendsto w').mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall hm⟩
  filter_upwards [hc.eventually hk, self_mem_nhdsWithin] with v hv hvs
  rw [(h.spread.eq_iff v hvs _ (hm v hvs)).2 ⟨-n, rfl⟩, (h.spread'.eq_iff v hvs _ (hm v hvs)).2 ⟨-n, rfl⟩, hv.1, hv.2, (hg v hvs).1, (hg v hvs).2, mul_smul, mul_smul]
  exact ⟨rfl, rfl⟩

/-- **The correspondence depends on the point only**, not on the piece in which it is read. -/
theorem corr_fibre {n m : Pieces (closure H₁) (closure H₂)} (e : qq n = qq m) {ψ : S → HS 2} {ψ' : S' → HS 2} (hψ : IsFrame B (qq n) ψ) (hψ' : IsFrame B' (qq' n) ψ')
    (k : CC n ψ ψ') : CC m ψ ψ' := by
  have e' := (h.fibres n m).1 e
  rcases n with z | z | w <;> rcases m with z' | z' | w'
  · obtain rfl : z = z' := Subtype.ext (F₁.injOn (h.source₁ z.2) (h.source₁ z'.2) e)
    exact k
  · exact absurd e (h.spread.disj z z.2 z' z'.2)
  · obtain ⟨⟨a, b⟩, hw⟩ := w'
    obtain ⟨z, hz⟩ := z
    obtain ⟨h1, h2⟩ := (h.spread.past z hz _ hw).1 e
    simp only at h1 h2
    subst h1 h2
    exact corr_strip.2 ((h.seam₁ hψ hψ').1 (corr_disc₁.1 k))
  · exact absurd e.symm (h.spread.disj z' z'.2 z z.2)
  · obtain rfl : z = z' := Subtype.ext (F₂.injOn (h.source₂ z.2) (h.source₂ z'.2) e)
    exact k
  · obtain ⟨⟨a, b⟩, hw⟩ := w'
    obtain ⟨z, hz⟩ := z
    obtain ⟨h1, h2⟩ := (h.spread.fut z hz _ hw).1 e
    simp only at h1 h2
    subst h1 h2
    exact corr_strip.2 ((h.seam₂ hψ hψ').1 (corr_disc₂.1 k))
  · rw [e] at hψ; rw [e'] at hψ'
    obtain ⟨⟨a, b⟩, hw⟩ := w
    obtain ⟨z, hz⟩ := z'
    obtain ⟨h1, h2⟩ := (h.spread.past z hz _ hw).1 e.symm
    simp only at h1 h2
    subst h1 h2
    exact corr_disc₁.2 ((h.seam₁ hψ hψ').2 (corr_strip.1 k))
  · rw [e] at hψ; rw [e'] at hψ'
    obtain ⟨⟨a, b⟩, hw⟩ := w
    obtain ⟨z, hz⟩ := z'
    obtain ⟨h1, h2⟩ := (h.spread.fut z hz _ hw).1 e.symm
    simp only at h1 h2
    subst h1 h2
    exact corr_disc₂.2 ((h.seam₂ hψ hψ').2 (corr_strip.1 k))
  · obtain ⟨j, hj⟩ := (h.spread.eq_iff w w.2 w' w'.2).1 e
    exact corr_strip.2 (h.corr_trans j hj (corr_strip.1 k))

/-- **Near a point the correspondence holds at all the points.** -/
theorem corr_near (n : Pieces (closure H₁) (closure H₂)) {ψ : S → HS 2} {ψ' : S' → HS 2} (hψ : IsFrame B (qq n) ψ)
    (hψ' : IsFrame B' (qq' n) ψ') (k : CC n ψ ψ') : ∀ᶠ x in 𝓝 (qq n), ∀ m, qq m = x → CC m ψ ψ' := by
  have hq : IsQuotientMap qq := h.spread.quot
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 hψ.eventually
  obtain ⟨V', hV', hVo', hxV'⟩ := eventually_nhds_iff.1 hψ'.eventually
  let W : Set (Pieces (closure H₁) (closure H₂)) := {m | qq m ∈ V ∧ qq' m ∈ V' ∧ CC m ψ ψ'}
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun m hm => by
    have c1 : Continuous qq := hq.continuous
    have c2 : Continuous qq' := h.spread'.quot.continuous
    filter_upwards [c1.continuousAt.preimage_mem_nhds (hVo.mem_nhds hm.1), c2.continuousAt.preimage_mem_nhds (hVo'.mem_nhds hm.2.1), corr_eventually m hm.2.2] with y l1 l2 l3
    exact ⟨l1, l2, l3⟩
  have hsat : ∀ m m', qq m = qq m' → m ∈ W → m' ∈ W := fun m m' e hm =>
    ⟨e ▸ hm.1, (h.fibres m m').1 e ▸ hm.2.1, h.corr_fibre e (hV _ hm.1) (hV' _ hm.2.1) hm.2.2⟩
  have hU : IsOpen (qq '' W) := hq.isOpen_preimage.1 (by
    convert hW using 1
    ext m
    exact ⟨fun ⟨m', h1, h2⟩ => hsat _ _ h2 h1, fun hm => ⟨m, hm, rfl⟩⟩)
  filter_upwards [hU.mem_nhds ⟨n, ⟨hxV, hxV', k⟩, rfl⟩] with x hx m hm
  obtain ⟨m', h1, h2⟩ := hx
  exact (hsat m' m (h2.trans hm.symm) h1).2.2

/-- **The two spheres have the same holonomies**: `Φ` the homeomorphism which is the identity on the pieces. For every frame `ψ` at a regular point `x` there is a frame `ψ'`
at `Φ x` such that every loop at `x` and its image have the same holonomy, in the frames `ψ` and `ψ'`. -/
theorem exists_frame_isHol (Φ : S ≃ₜ S') (hΦ : ∀ n, Φ (qq n) = qq' n) {x : S} {ψ : S → HS 2} (hψ : IsFrame B x ψ) :
    ∃ ψ', IsFrame B' (Φ x) ψ' ∧ ∀ γ : Path x x, (∀ t, γ t ∉ B.sing) → ∀ G, IsHol B γ ψ G ↔ IsHol B' (γ.map Φ.continuous) ψ' G := by
  have hq : IsQuotientMap qq := h.spread.quot
  obtain ⟨n, rfl⟩ := hq.surjective x
  obtain ⟨ψ', f1, f2⟩ := h.corr_exists n hψ
  have hreg : ∀ x, x ∉ B.sing → Φ x ∉ B'.sing := fun x hx => by
    obtain ⟨m, rfl⟩ := hq.surjective x
    obtain ⟨e, he, hxe⟩ := B.exists_chart hx
    obtain ⟨χ, k1, -⟩ := h.corr_exists m (isFrame_chart he hxe)
    rw [hΦ m]; exact k1.1
  have key : ∀ γ : Path (qq n) (qq n), ∀ G, IsHol B γ ψ G → IsHol B' (γ.map Φ.continuous) ψ' G := by
    rintro γ G ⟨a, ha, h0, h1⟩
    choose m hm using fun t => hq.surjective (γ t)
    have hfr : ∀ t, IsFrame B (qq (m t)) (a t) := fun t => (hm t).symm ▸ ha.frame t
    choose b hb hc using fun t => h.corr_exists (m t) (hfr t)
    have hgm : ∀ t, (γ.map Φ.continuous) t = qq' (m t) := fun t => by rw [← hΦ, hm]; rfl
    -- two correspondents of one germ have one germ
    have huni : ∀ (x : S) (i : Pieces (closure H₁) (closure H₂)) (_ : qq i = x) {χ : S → HS 2} {χ₁ χ₂ : S' → HS 2}, IsFrame B' (Φ x) χ₁ → IsFrame B' (Φ x) χ₂ →
        CC i χ χ₁ → CC i χ χ₂ → χ₁ =ᶠ[𝓝 (Φ x)] χ₂ := by
      rintro _ i rfl χ χ₁ χ₂ k1 k2 k3 k4
      rw [hΦ] at k1 k2 ⊢
      exact h.corr_unique i k1 k2 k3 k4
    have hcar : IsCarried B' (γ.map Φ.continuous).toContinuousMap b := by
      refine ⟨fun t => ?_, fun t => ?_⟩
      · have := hb t; rw [← hgm] at this; exact this
      · have l1 := h.corr_near (m t) (hfr t) (hb t) (hc t)
        rw [hm] at l1
        have l2 := (hb t).eventually
        rw [← hgm] at l2
        filter_upwards [γ.continuous.continuousAt.eventually l1, (γ.map Φ.continuous).continuous.continuousAt.eventually l2, ha.const t] with t' q1 q2 q3
        have q4 : IsFrame B' (Φ (γ t')) (b t') := by have := hb t'; rw [← hgm] at this; exact this
        refine huni (γ t') (m t') (hm t') q4 q2 (hc t') (h.corr_congr _ (q1 _ (hm t')) ?_)
        rw [hm]; exact q3
    refine ⟨b, hcar, ?_, ?_⟩
    · have e0 : qq (m 0) = qq n := (hm 0).trans γ.source
      have q1 : IsFrame B' (Φ (qq n)) (b 0) := by rw [← e0, hΦ]; exact hb 0
      refine huni _ (m 0) e0 q1 (by rw [hΦ]; exact f1) (hc 0) ?_
      refine h.corr_congr _ (h.corr_fibre e0.symm hψ f1 f2) ?_
      rw [e0]; exact h0
    · have e0 : qq (m 1) = qq n := (hm 1).trans γ.target
      have q1 : IsFrame B' (Φ (qq n)) (b 1) := by rw [← e0, hΦ]; exact hb 1
      refine huni _ (m 1) e0 q1 (by rw [hΦ]; exact f1.smul G) (hc 1) ?_
      refine h.corr_congr _ (h.corr_fibre e0.symm (hψ.smul G) (f1.smul G) (corr_smul n f2 G)) ?_
      rw [e0]; exact h1
  refine ⟨ψ', by rw [hΦ]; exact f1, fun γ hγ G => ⟨key γ G, fun hG => ?_⟩⟩
  obtain ⟨G₀, hG₀, -⟩ := existsUnique_isHol hγ hψ
  have f1' : IsFrame B' (Φ (qq n)) ψ' := by rw [hΦ]; exact f1
  have := (existsUnique_isHol (γ := γ.map Φ.continuous) (fun t => hreg _ (hγ t)) f1').unique hG (key γ G₀ hG₀)
  rw [this]; exact hG₀

end IsPair

end Two

/-! ## 5. The closed annulus and its full twist -/

section Labels

theorem rot_zpow_apply (Θ : ℝ) (n : ℤ) (x : ℝ) : (GTilde.rot Θ ^ n) x = x + n * (Θ / (2 * Real.pi)) := by
  have h : ∀ n : ℕ, (GTilde.rot Θ) ^ n = GTilde.rot (n * Θ) := fun n => by
    induction n with
    | zero => simp [GTilde.rot_zero]
    | succ n ih => rw [pow_succ, ih, ← GTilde.rot_add]; congr 1; push_cast; ring
  have h' : (GTilde.rot Θ) ^ n = GTilde.rot (n * Θ) := by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast, h]; push_cast; rfl
    · rw [zpow_neg, zpow_natCast, h, inv_eq_iff_mul_eq_one, ← GTilde.rot_add]
      push_cast
      rw [show (m : ℝ) * Θ + -m * Θ = 0 by ring, GTilde.rot_zero]
  rw [h', GTilde.rot_apply]; ring

/-- The translation of a label. -/
theorem labelPt_trans (Θ : ℝ) (n : ℤ) {w : ℝ × ℝ} (hw : w ∈ closedStrip) :
    labelPt true (w.1 + n * (Θ / (2 * Real.pi)), w.2 + n * (Θ / (2 * Real.pi))) = lor (GTilde.rot Θ ^ n) • labelPt true w := by
  rw [← labelPt_apply true _ hw, rot_zpow_apply, rot_zpow_apply]

theorem isLabels (Θ : ℝ) : IsLabels (Θ / (2 * Real.pi)) (labelPt true) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun w hw G G' h => ?_, fun n => ⟨_, fun w hw => labelPt_trans Θ n hw⟩⟩
  obtain ⟨U, hU, hUo, hwU⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  obtain ⟨v, hvU, hv⟩ := mem_closure_iff.1 (closedStrip_subset_closure hw) U hUo hwU
  refine LiteralSphere.eq_of_eventually_labelPt (b := true) hv ?_
  filter_upwards [hUo.mem_nhds hvU, isOpen_strip.mem_nhds hv] with w' l1 l2
  exact hU w' l1 (strip_subset l2)

/-- **The twist of the annulus by a full turn**: it fixes the side `y = x − 1` and moves the side `y = x` by `−1`. -/
def fullTwist (w : ℝ × ℝ) : ℝ × ℝ := (2 * w.1 - w.2 - 1, w.1 - 1)

/-- … which is a homeomorphism. -/
def fullTwistHomeo : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun := fullTwist
  invFun w := (w.2 + 1, 2 * w.2 - w.1 + 1)
  left_inv w := by ext <;> simp only [fullTwist] <;> ring
  right_inv w := by ext <;> simp only [fullTwist] <;> ring
  continuous_toFun := by unfold fullTwist; fun_prop
  continuous_invFun := by fun_prop

theorem fullTwist_mem {w : ℝ × ℝ} : fullTwist w ∈ closedStrip ↔ w ∈ closedStrip := by
  show (2 * w.1 - w.2 - 1 - 1 ≤ w.1 - 1 ∧ w.1 - 1 ≤ 2 * w.1 - w.2 - 1) ↔ (w.1 - 1 ≤ w.2 ∧ w.2 ≤ w.1)
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem tendsto_fullTwist (w : ℝ × ℝ) : Tendsto fullTwist (𝓝[closedStrip] w) (𝓝[closedStrip] (fullTwist w)) :=
  tendsto_nhdsWithin_iff.2 ⟨fullTwistHomeo.continuous.continuousAt.mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ h => fullTwist_mem.2 h⟩

theorem fullTwist_past (x : ℝ) : fullTwist (x, x - 1) = (x, x - 1) := by simp only [fullTwist]; ext <;> simp only; ring

theorem fullTwist_fut (x : ℝ) : fullTwist (x, x) = (x - 1, x - 1) := by simp only [fullTwist]; ext <;> simp only; ring

theorem fullTwist_trans (w : ℝ × ℝ) (r : ℝ) : fullTwist (w.1 + r, w.2 + r) = ((fullTwist w).1 + r, (fullTwist w).2 + r) := by
  simp only [fullTwist]; ext <;> simp only <;> ring

theorem labelPt_fut_sub_one (x : ℝ) : labelPt true (x - 1, x - 1) = labelPt true (x, x) := by
  have h : labelPt true (GTilde.delta ((x - 1, x - 1) : ℝ × ℝ).1, GTilde.delta ((x - 1, x - 1) : ℝ × ℝ).2) = lor GTilde.delta • labelPt true (x - 1, x - 1) :=
    labelPt_apply true GTilde.delta ⟨by simp, le_rfl⟩
  have h1 : lor GTilde.delta = 1 := by simpa using LiteralSphere.lor_delta_zpow 1
  rw [h1, one_smul] at h
  rw [← h]
  have : GTilde.delta (x - 1) = x := by simpa using GTilde.delta_zpow_apply 1 (x - 1)
  simp only [this]

theorem isLabels_twist (Θ : ℝ) : IsLabels (Θ / (2 * Real.pi)) (labelPt true ∘ fullTwist) := by
  refine ⟨fun x => by rw [Function.comp_apply, fullTwist_past], fun x => by rw [Function.comp_apply, fullTwist_fut, labelPt_fut_sub_one], fun w hw G G' h => ?_,
    fun n => ⟨_, fun w hw => by rw [Function.comp_apply, fullTwist_trans, labelPt_trans Θ n (fullTwist_mem.2 hw)]; rfl⟩⟩
  refine (isLabels Θ).unique (fullTwist w) (fullTwist_mem.2 hw) G G' ?_
  have h1 : Tendsto fullTwistHomeo.symm (𝓝[closedStrip] (fullTwist w)) (𝓝[closedStrip] w) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun v hv => fullTwist_mem.1 ?_⟩
    · have := fullTwistHomeo.symm.continuous.tendsto (fullTwist w)
      rw [show fullTwistHomeo.symm (fullTwist w) = w from fullTwistHomeo.symm_apply_apply w] at this
      exact this.mono_left nhdsWithin_le_nhds
    · rw [show fullTwist (fullTwistHomeo.symm v) = v from fullTwistHomeo.apply_symm_apply v]; exact hv
  filter_upwards [h1.eventually h] with v hv
  have e : fullTwist (fullTwistHomeo.symm v) = v := fullTwistHomeo.apply_symm_apply v
  simp only [Function.comp_apply, e] at hv
  exact hv

end Labels

section Spread

variable {X Y S : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] {A₁ : SingularHSStructure X} {A₂ : SingularHSStructure Y} {B : SingularHSStructure S}
  {H₁ Z₁ : Set X} {H₂ Z₂ : Set Y} {F₁ : OpenPartialHomeomorph X S} {F₂ : OpenPartialHomeomorph Y S} {h : Z₁ ≃ₜ Z₂} {T : Set S} {Θ : ℝ}
  {P₁ : AddCircle Θ ≃ₜ Z₁} {P₂ : AddCircle Θ ≃ₜ Z₂} {s : ℝ}

/-- The strip followed by the full twist. -/
theorem IsSpread.twist {K₁ : Set X} {K₂ : Set Y} {p₁ : ℝ → X} {p₂ : ℝ → Y} {c : ℝ} {Ψ : ℝ × ℝ → S} {ℓ : ℝ × ℝ → HS 2} (a : IsSpread B F₁ F₂ K₁ K₂ p₁ p₂ c Ψ ℓ) :
    IsSpread B F₁ F₂ K₁ K₂ p₁ (fun x => p₂ (x - 1)) c (Ψ ∘ fullTwist) (ℓ ∘ fullTwist) := by
  refine ⟨?_, a.disj, fun z hz w hw => ?_, fun z hz w hw => ?_, fun w hw w' hw' => ?_, fun w hw => a.reg _ (fullTwist_mem.2 hw), fun w hw e he hwe => ?_⟩
  · let φ : closedStrip ≃ₜ closedStrip := fullTwistHomeo.subtype fun w => (fullTwist_mem (w := w)).symm
    have h1 : IsQuotientMap (Sum.map id (Sum.map id φ) : K₁ ⊕ K₂ ⊕ closedStrip → K₁ ⊕ K₂ ⊕ closedStrip) :=
      ((Homeomorph.refl K₁).sumCongr ((Homeomorph.refl K₂).sumCongr φ)).isQuotientMap
    convert a.quot.comp h1 using 1
    funext n
    rcases n with z | z | w <;> rfl
  · refine (a.past z hz _ (fullTwist_mem.2 hw)).trans ?_
    constructor
    · rintro ⟨h1, h2⟩
      simp only [fullTwist] at h1 h2
      have : w.2 = w.1 - 1 := by linarith
      exact ⟨this, by rw [h2, this]; congr 1; ring⟩
    · rintro ⟨h1, h2⟩
      simp only [fullTwist]
      exact ⟨by rw [h1]; ring, by rw [h2, h1]; congr 1; ring⟩
  · refine (a.fut z hz _ (fullTwist_mem.2 hw)).trans ?_
    constructor
    · rintro ⟨h1, h2⟩
      simp only [fullTwist] at h1 h2
      have : w.2 = w.1 := by linarith
      exact ⟨this, by rw [h2, this]; congr 1; ring⟩
    · rintro ⟨h1, h2⟩
      simp only [fullTwist]
      exact ⟨by rw [h1]; ring, by rw [h2, h1]; congr 1; ring⟩
  · refine (a.eq_iff _ (fullTwist_mem.2 hw) _ (fullTwist_mem.2 hw')).trans (exists_congr fun n => ?_)
    rw [← fullTwist_trans]
    exact fullTwistHomeo.injective.eq_iff
  · obtain ⟨G, hG⟩ := a.reads _ (fullTwist_mem.2 hw) e he hwe
    exact ⟨G, (tendsto_fullTwist w).eventually hG⟩

/-- **The closed annulus of a collision**, with its labels: the side `y = x − 1` is the past circle, by `x ↦ P₁ (2πx)`, the side `y = x` the future one, by
`x ↦ P₂ (2πx + s)`. -/
theorem IsCollision.exists_spread (C : IsCollision A₁ A₂ H₁ H₂ h 1 B T F₁ F₂) (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (h0 : 0 < Θ)
    (hP₁ : IsAngle A₁ Z₁ false Θ P₁) (hh : ∀ x, h (P₁ x) = P₂ (x + s)) :
    ∃ Ψ, IsSpread B F₁ F₂ (closure H₁) (closure H₂) (fun x => P₁ ((2 * Real.pi * x : ℝ) : AddCircle Θ)) (fun x => P₂ ((2 * Real.pi * x + s : ℝ) : AddCircle Θ)) (Θ / (2 * Real.pi)) Ψ (labelPt true) := by
  have hpi := Real.pi_pos
  have hS := C.regular
  have hP := C.picture
  haveI := hS.surface.1.t2Space
  haveI : CompactSpace S := hS.sphere.some.symm.compactSpace
  obtain ⟨d₁, d₂⟩ := lightDiscs hS hP
  obtain ⟨y1, y2, hTs, hTc⟩ := hS.annulus hP
  obtain ⟨o1, o2, o3, o4⟩ := IsReplaced.parts_old hP
  obtain ⟨h₀, hh₀, -⟩ := EndsProjective.existsUnique_projectiveEnds y1 y2 (one_pow 2)
  have hE := (C.disc₁.isProj_circ h₁ d₁).cov (hP₁.cov h0) h₁.regular
  have e1 := (DeSitterSide.isSidePair_iff_isDev y1 d₁.regular).2 ((cov_iff_isDev d₁).1 hE)
  have e2 := (hh₀.pair _ _).1 e1
  obtain ⟨E', Ψ, -, hΨ⟩ := AnnulusNormalForm.exists_form (f := GTilde.rot Θ) y2 y1 e2 (fun a => by rw [GTilde.rot_apply]; field_simp)
  set D : ℝ → ℝ := fun a => Θ * a / (2 * Real.pi) with hD
  have hDa : ∀ x, D (2 * Real.pi * x / Θ) = x := fun x => by rw [hD]; field_simp
  have hΘa : ∀ x, Θ * (2 * Real.pi * x / Θ) = 2 * Real.pi * x := fun x => by field_simp
  -- the two sides
  have hfut : ∀ x, Ψ (x, x) = F₂ (P₂ ((2 * Real.pi * x + s : ℝ) : AddCircle Θ)) := fun x => by
    have l1 := hΨ.side (2 * Real.pi * x / Θ)
    rw [hDa] at l1
    rw [l1]
    refine (C.leaf_eq hh₀ _).trans ?_
    simp only [hΘa, hh]
    rw [AddCircle.coe_add]
  have hpast : ∀ x, Ψ (x, x - 1) = F₁ (P₁ ((2 * Real.pi * x : ℝ) : AddCircle Θ)) := fun x => by
    have l1 := hΨ.side' (2 * Real.pi * x / Θ)
    rw [hDa] at l1
    have hw : (D (2 * Real.pi * x / Θ), D (2 * Real.pi * x / Θ) - 1 / 2) ∈ strip := ⟨by simp only; linarith, by simp only; linarith⟩
    obtain ⟨l3, l2⟩ := hΨ.leaf _ hw _ rfl
    have l4 := (hh₀.ends _ (hΨ.mapsTo hw) _).2 l3
    have l2 : PastEnd B 1 _ _ := l2
    rw [EndsProjective.pastEnd_iff_neg (one_pow 2)] at l2 l4
    have l5 := DeSitterSide.futureEnd_unique l2 l4
    rw [l1, l5]
    show F₁ (P₁ _) = _
    simp only [hΘa]
  -- the closed discs and the annulus
  have i1 : ∀ z ∈ closure H₁, F₁ z ∈ closure (F₁ '' H₁) := fun z hz => by rw [← C.disc₁.image_closure h₁ d₁]; exact mem_image_of_mem _ hz
  have i2 : ∀ z ∈ closure H₂, F₂ z ∈ closure (F₂ '' H₂) := fun z hz => by rw [← C.disc₂.image_closure h₂ d₂]; exact mem_image_of_mem _ hz
  have hmp : ∀ x, x ∈ closure (F₁ '' H₁) → x ∉ closure (F₂ '' H₂) := fun x hx hx' => by
    have hd := Set.disjoint_left.1 (B.disjoint_hypPart)
    rw [o1, o2] at hd
    rcases d₁.mem_closure.1 hx with l1 | l1 <;> rcases d₂.mem_closure.1 hx' with l2 | l2
    · exact hd l2 l1
    · exact d₂.subset_photon l2 (Or.inl (Or.inr (o1 ▸ l1)))
    · exact d₁.subset_photon l1 (Or.inl (Or.inl (o2 ▸ l2)))
    · exact Set.disjoint_left.1 hP.disjoint l1 l2
  have hT3 : ∀ x ∈ T, x ∉ closure (F₁ '' H₁) ∧ x ∉ closure (F₂ '' H₂) := fun x hx => by
    have hxd : x ∈ B.dsPart := o3 ▸ hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases d₁.mem_closure.1 h with l | l
      · exact Set.disjoint_left.1 (B.disjoint_hypPart_dsPart false) (o1 ▸ l) hxd
      · exact d₁.subset_photon l (Or.inr hxd)
    · rcases d₂.mem_closure.1 h with l | l
      · exact Set.disjoint_left.1 (B.disjoint_hypPart_dsPart true) (o2 ▸ l) hxd
      · exact d₂.subset_photon l (Or.inr hxd)
  have j1 : ∀ x : AddCircle Θ, (P₁ x : X) ∈ closure H₁ := fun x => h₁.mem_closure.2 (Or.inr (P₁ x).2)
  have j2 : ∀ x : AddCircle Θ, (P₂ x : Y) ∈ closure H₂ := fun x => h₂.mem_closure.2 (Or.inr (P₂ x).2)
  have hcases : ∀ w ∈ closedStrip, w ∈ strip ∨ w = (w.1, w.1 - 1) ∨ w = (w.1, w.1) := fun w hw => by
    rcases hw.1.eq_or_lt with l | l
    · exact Or.inr (Or.inl (Prod.ext rfl l.symm))
    rcases hw.2.eq_or_lt with l' | l'
    · exact Or.inr (Or.inr (Prod.ext rfl l'))
    · exact Or.inl ⟨l, l'⟩
  have hcont : Continuous fun w : closedStrip => Ψ w := continuous_subtype_val.comp hΨ.homeo_closed.continuous
  refine ⟨Ψ, ?_, fun z hz y hy e => hmp _ (i1 z hz) (e ▸ i2 y hy), fun z hz w hw => ⟨fun e => ?_, ?_⟩, fun z hz w hw => ⟨fun e => ?_, ?_⟩, fun w hw w' hw' => ?_, fun w hw hs => ?_, hΨ.reads⟩
  · have hc : Continuous (Sum.elim (fun z : closure H₁ => F₁ z) (Sum.elim (fun z : closure H₂ => F₂ z) (fun w : closedStrip => Ψ w))) :=
      (F₁.continuousOn.comp_continuous continuous_subtype_val fun z => C.source₁ z.2).sumElim
        ((F₂.continuousOn.comp_continuous continuous_subtype_val fun z => C.source₂ z.2).sumElim hcont)
    have hTq : IsQuotientMap (hΨ.mapsTo_closed.restrict Ψ closedStrip (closure T)) :=
      hΨ.homeo_closed.isOpenMap.isQuotientMap hΨ.homeo_closed.continuous (by
        rintro ⟨x, hx⟩
        obtain ⟨w, hw, rfl⟩ := hΨ.surjOn_closed hx
        exact ⟨⟨w, hw⟩, rfl⟩)
    have hcov : ∀ x, x ∈ closure (F₁ '' H₁) ∨ x ∈ closure (F₂ '' H₂) ∨ x ∈ closure T := fun x => by
      rcases IsReplaced.mem_cases hP x with l | l | l | l | l
      · exact Or.inr (Or.inr (subset_closure l))
      · exact Or.inl (subset_closure l)
      · exact Or.inr (Or.inl (subset_closure l))
      · exact Or.inl (d₁.mem_closure.2 (Or.inr l))
      · exact Or.inr (Or.inl (d₂.mem_closure.2 (Or.inr l)))
    refine isQuotientMap_iff_isClosed.2 ⟨fun x => ?_, fun K => ⟨fun hK => hK.preimage hc, fun hK => ?_⟩⟩
    · rcases hcov x with l | l | l
      · rw [← C.disc₁.image_closure h₁ d₁] at l
        obtain ⟨z, hz, rfl⟩ := l
        exact ⟨Sum.inl ⟨z, hz⟩, rfl⟩
      · rw [← C.disc₂.image_closure h₂ d₂] at l
        obtain ⟨z, hz, rfl⟩ := l
        exact ⟨Sum.inr (Sum.inl ⟨z, hz⟩), rfl⟩
      · obtain ⟨w, hw, rfl⟩ := hΨ.surjOn_closed l
        exact ⟨Sum.inr (Sum.inr ⟨w, hw⟩), rfl⟩
    · obtain ⟨k1, k2⟩ := isClosed_sum_iff.1 hK
      obtain ⟨k2, k3⟩ := isClosed_sum_iff.1 k2
      haveI : CompactSpace (closure H₁) := isCompact_iff_compactSpace.1 h₁.compact
      haveI : CompactSpace (closure H₂) := isCompact_iff_compactSpace.1 h₂.compact
      have m1 := (k1.isCompact.image (hc.comp continuous_inl)).isClosed
      have m2 := (k2.isCompact.image (hc.comp (continuous_inr.comp continuous_inl))).isClosed
      have m3 : IsClosed ((↑) ⁻¹' K : Set (closure T)) := hTq.isClosed_preimage.1 k3
      have m4 := isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _ m3
      convert m1.union (m2.union m4) using 1
      ext x
      constructor
      · intro hx
        rcases hcov x with l | l | l
        · rw [← C.disc₁.image_closure h₁ d₁] at l
          obtain ⟨z, hz, rfl⟩ := l
          exact Or.inl ⟨⟨z, hz⟩, hx, rfl⟩
        · rw [← C.disc₂.image_closure h₂ d₂] at l
          obtain ⟨z, hz, rfl⟩ := l
          exact Or.inr (Or.inl ⟨⟨z, hz⟩, hx, rfl⟩)
        · exact Or.inr (Or.inr ⟨⟨x, l⟩, hx, rfl⟩)
      · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) <;> exact hz
  · rcases hcases w hw with l | l | l
    · exact absurd (i1 z hz) (e ▸ (hT3 _ (hΨ.mapsTo l)).1)
    · refine ⟨congrArg Prod.snd l, F₁.injOn (C.source₁ hz) (C.source₁ (j1 _)) ?_⟩
      rw [← hpast, e, ← l]
    · rw [l, hfut] at e
      exact absurd (i2 _ (j2 _)) (e ▸ hmp _ (i1 z hz))
  · rintro ⟨l, rfl⟩
    rw [← hpast]
    exact congrArg Ψ (Prod.ext rfl l.symm)
  · rcases hcases w hw with l | l | l
    · exact absurd (i2 z hz) (e ▸ (hT3 _ (hΨ.mapsTo l)).2)
    · rw [l, hpast] at e
      exact absurd (i2 z hz) (e ▸ hmp _ (i1 _ (j1 _)))
    · refine ⟨congrArg Prod.snd l, F₂.injOn (C.source₂ hz) (C.source₂ (j2 _)) ?_⟩
      rw [← hfut, e, ← l]
  · rintro ⟨l, rfl⟩
    rw [← hfut]
    exact congrArg Ψ (Prod.ext rfl l.symm)
  · refine (hΨ.eq_iff w hw w' hw').trans (exists_congr fun n => ?_)
    rw [rot_zpow_apply, rot_zpow_apply]
  · exact (hTs ▸ (⟨hΨ.mapsTo_closed hw, hs⟩ : Ψ w ∈ closure T ∩ B.sing) : Ψ w ∈ (∅ : Set S))

end Spread

/-! ## 6. The momenta -/

section Momenta

variable {X Y S S' S'' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace S''] {A₁ : SingularHSStructure X} {A₂ : SingularHSStructure Y}
  {B : SingularHSStructure S} {B' : SingularHSStructure S'} {B'' : SingularHSStructure S''} {H₁ Z₁ : Set X} {H₂ Z₂ : Set Y} {F₁ : OpenPartialHomeomorph X S} {F₂ : OpenPartialHomeomorph Y S}
  {F₁' : OpenPartialHomeomorph X S'} {F₂' : OpenPartialHomeomorph Y S'} {F₁'' : OpenPartialHomeomorph X S''} {F₂'' : OpenPartialHomeomorph Y S''}
  {h h' : Z₁ ≃ₜ Z₂} {T : Set S} {T' : Set S'} {Θ : ℝ} {P₁ : AddCircle Θ ≃ₜ Z₁} {P₂ : AddCircle Θ ≃ₜ Z₂}

/-- **Two collisions made of the same two discs have the same momenta**: there is a homeomorphism `Φ` of the two spheres which is the identity on the two closed discs
(so it sends each particle to the particle of the same name) and keeps all the holonomies: for a frame at a regular point `x` there is a frame at `Φ x` such that **every**
loop at `x` which avoids the particles, and its image by `Φ`, have the same holonomy in `SO₀(1,2)`. -/
def SameMomenta (H₁ : Set X) (H₂ : Set Y) (B : SingularHSStructure S) (F₁ : OpenPartialHomeomorph X S) (F₂ : OpenPartialHomeomorph Y S)
    (B' : SingularHSStructure S') (F₁' : OpenPartialHomeomorph X S') (F₂' : OpenPartialHomeomorph Y S') : Prop :=
  ∃ Φ : S ≃ₜ S', (∀ z ∈ closure H₁, Φ (F₁ z) = F₁' z) ∧ (∀ z ∈ closure H₂, Φ (F₂ z) = F₂' z) ∧ (∀ x, Φ x ∈ B'.sing ↔ x ∈ B.sing) ∧
    ∀ x ψ, IsFrame B x ψ → ∃ ψ', IsFrame B' (Φ x) ψ' ∧ ∀ γ : Path x x, (∀ t, γ t ∉ B.sing) → ∀ G, IsHol B γ ψ G ↔ IsHol B' (γ.map Φ.continuous) ψ' G

theorem SameMomenta.trans (a : SameMomenta H₁ H₂ B F₁ F₂ B' F₁' F₂') (b : SameMomenta H₁ H₂ B' F₁' F₂' B'' F₁'' F₂'') : SameMomenta H₁ H₂ B F₁ F₂ B'' F₁'' F₂'' := by
  obtain ⟨Φ, a1, a2, a3, a4⟩ := a
  obtain ⟨Φ', b1, b2, b3, b4⟩ := b
  refine ⟨Φ.trans Φ', fun z hz => (congrArg Φ' (a1 z hz)).trans (b1 z hz), fun z hz => (congrArg Φ' (a2 z hz)).trans (b2 z hz), fun x => (b3 _).trans (a3 x), fun x ψ hψ => ?_⟩
  obtain ⟨ψ', h1, h2⟩ := a4 x ψ hψ
  obtain ⟨ψ'', h3, h4⟩ := b4 _ ψ' h1
  exact ⟨ψ'', h3, fun γ hγ G => (h2 γ hγ G).trans (h4 (γ.map Φ.continuous) (fun t hs => hγ t ((a3 _).1 hs)) G)⟩

/-- **The collisions of the gluings `x ↦ x + s` and `x ↦ x + s + 2π` have the same momenta**: the turn of `2π` is the identity in `SO₀(1,2)`. `Φ` is the identity on the discs and a full
twist of the annulus. -/
theorem sameMomenta_turn (C : IsCollision A₁ A₂ H₁ H₂ h 1 B T F₁ F₂) (C' : IsCollision A₁ A₂ H₁ H₂ h' 1 B' T' F₁' F₂') (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true)
    (h0 : 0 < Θ) (hP₁ : IsAngle A₁ Z₁ false Θ P₁) (hP₂ : IsAngle A₂ Z₂ true Θ P₂) {s : AddCircle Θ} (hh : ∀ x, h (P₁ x) = P₂ (x + s))
    (hh' : ∀ x, h' (P₁ x) = P₂ (x + (s + ((2 * Real.pi : ℝ) : AddCircle Θ)))) : SameMomenta H₁ H₂ B F₁ F₂ B' F₁' F₂' := by
  have hpi := Real.pi_pos
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨Ψ, a⟩ := C.exists_spread h₁ h₂ h0 hP₁ hh
  obtain ⟨Ψ', b⟩ := C'.exists_spread (s := s + 2 * Real.pi) h₁ h₂ h0 hP₁ (fun x => by rw [hh' x, AddCircle.coe_add])
  have b' := b.twist
  have e : (fun x : ℝ => (P₂ ((2 * Real.pi * (x - 1) + (s + 2 * Real.pi) : ℝ) : AddCircle Θ) : Y)) = fun x : ℝ => (P₂ ((2 * Real.pi * x + s : ℝ) : AddCircle Θ) : Y) := by
    funext x; congr 3; ring
  rw [e] at b'
  haveI := h₁.surface.1.t2Space
  have h : IsPair A₁ A₂ H₁ H₂ B B' F₁ F₂ F₁' F₂' (fun x => P₁ ((2 * Real.pi * x : ℝ) : AddCircle Θ)) (fun x => P₂ ((2 * Real.pi * x + s : ℝ) : AddCircle Θ)) (Θ / (2 * Real.pi)) Ψ
      (Ψ' ∘ fullTwist) (labelPt true) (labelPt true ∘ fullTwist) :=
    { spread := a
      spread' := b'
      labels := isLabels Θ
      labels' := isLabels_twist Θ
      trans := fun n => ⟨_, fun w hw => ⟨labelPt_trans Θ n hw, by rw [Function.comp_apply, fullTwist_trans, labelPt_trans Θ n (fullTwist_mem.2 hw)]; rfl⟩⟩
      open₁ := h₁.surface.isOpen_of_mem_hypRegions h₁.region
      open₂ := h₂.surface.isOpen_of_mem_hypRegions h₂.region
      iso₁ := C.iso₁
      iso₂ := C.iso₂
      iso₁' := C'.iso₁
      iso₂' := C'.iso₂
      source₁ := C.source₁
      source₂ := C.source₂
      source₁' := C'.source₁
      source₂' := C'.source₂
      mem₁ := fun x => h₁.mem_closure.2 (Or.inr (P₁ _).2)
      mem₂ := fun x => h₂.mem_closure.2 (Or.inr (P₂ _).2)
      cont₁ := continuous_subtype_val.comp (P₁.continuous.comp ((AddCircle.continuous_mk' Θ).comp (by fun_prop)))
      cont₂ := continuous_subtype_val.comp (P₂.continuous.comp ((AddCircle.continuous_mk' Θ).comp (by fun_prop)))
      reads₁ := fun x e he hx => by
        obtain ⟨G, hG⟩ := hP₁ (2 * Real.pi * x) e he hx
        refine ⟨G, ?_⟩
        filter_upwards [(by fun_prop : Continuous fun x : ℝ => 2 * Real.pi * x).continuousAt.eventually hG] with x' l
        rw [l, (labelPt_sides true x').2, (labelPt_sides true x').1, mul_div_cancel_left₀ _ (by positivity)]
        rfl
      reads₂ := fun x e he hx => by
        obtain ⟨G, hG⟩ := hP₂.reads_real (2 * Real.pi * x) s he hx
        refine ⟨G, ?_⟩
        filter_upwards [(by fun_prop : Continuous fun x : ℝ => 2 * Real.pi * x).continuousAt.eventually hG] with x' l
        rw [l, (labelPt_sides true x').1, mul_div_cancel_left₀ _ (by positivity)]
        rfl }
  obtain ⟨Φ, hΦ⟩ := h.exists_homeo
  refine ⟨Φ, fun z hz => hΦ (Sum.inl ⟨z, hz⟩), fun z hz => hΦ (Sum.inr (Sum.inl ⟨z, hz⟩)), fun x => ?_, fun x ψ hψ => h.exists_frame_isHol Φ hΦ hψ⟩
  obtain ⟨n, rfl⟩ := a.quot.surjective x
  refine (show Φ _ = _ from hΦ n) ▸ ?_
  rcases n with ⟨z, hz⟩ | ⟨z, hz⟩ | ⟨w, hw⟩
  · exact (C'.iso₁.1 z (C'.source₁ hz)).trans (C.iso₁.1 z (C.source₁ hz)).symm
  · exact (C'.iso₂.1 z (C'.source₂ hz)).trans (C.iso₂.1 z (C.source₂ hz)).symm
  · exact iff_of_false (b'.reg w hw) (a.reg w hw)

end Momenta

namespace TwoTwo

variable {Θ : ℝ} {β β' : Fin 2 → ℝ} (D : TwoTwo Θ β β')

/-- **Names**: two collisions of the family are isomorphic, by an isomorphism which respects the names of the four particles, if and only if they are the same. -/
theorem named_iso_iff (s s' : AddCircle Θ) :
    (∃ Φ : D.S s ≃ₜ D.S s', (D.B s).IsIso (D.B s') Φ.toOpenPartialHomeomorph ∧ (∀ i, Φ (D.F₁ s (D.v i)) = D.F₁ s' (D.v i)) ∧ ∀ i, Φ (D.F₂ s (D.w i)) = D.F₂ s' (D.w i)) ↔ s = s' := by
  have hg : D.glue s = D.glue s' ↔ s = s' := ⟨fun h => by
    have l := D.P₂.injective ((D.glue_apply s 0).symm.trans ((DFunLike.congr_fun h (D.P₁ 0)).trans (D.glue_apply s' 0)))
    simpa using l, fun h => by rw [h]⟩
  rw [← hg, ← ScatterGlue.named_iso_iff D.disc₁ D.disc₂ (D.collision s) (D.collision s') (one_pow 2) D.rigid₁ D.rigid₂]
  refine exists_congr fun Φ => and_congr_right fun _ => and_congr ⟨fun h x hx hxs => ?_, fun h i => ?_⟩ ⟨fun h x hx hxs => ?_, fun h i => ?_⟩
  · obtain ⟨i, rfl⟩ := (D.sing₁ ▸ (⟨hxs, hx⟩ : x ∈ D.A₁.sing ∩ D.H₁) : x ∈ range D.v); exact h i
  · have : D.v i ∈ D.A₁.sing ∩ D.H₁ := D.sing₁ ▸ mem_range_self i
    exact h _ this.2 this.1
  · obtain ⟨i, rfl⟩ := (D.sing₂ ▸ (⟨hxs, hx⟩ : x ∈ D.A₂.sing ∩ D.H₂) : x ∈ range D.w); exact h i
  · have : D.w i ∈ D.A₂.sing ∩ D.H₂ := D.sing₂ ▸ mem_range_self i
    exact h _ this.2 this.1

/-- **No names**: two collisions of the family which are isomorphic, by any isomorphism, are `s` and `s'` with `2s = 2s'`, so `s' = s` or `s' = s + Θ/2`. -/
theorem two_eq_of_iso {s s' : AddCircle Θ} (h : ∃ Φ : D.S s ≃ₜ D.S s', (D.B s).IsIso (D.B s') Φ.toOpenPartialHomeomorph) : s + s = s' + s' :=
  two_smul_eq_of_iso D.disc₁ D.disc₂ (D.collision s) (D.collision s') (one_pow 2) D.rigid₁ D.rigid₂ D.inj₁ D.inj₂ D.sing₁ D.sing₂ D.pos D.sin_ne D.angle₁ D.angle₂
    (D.glue_apply s) (D.glue_apply s') h

/-- Every collision of the family has the same momenta as the one turned by `2π` … -/
theorem sameMomenta (s : AddCircle Θ) : SameMomenta D.H₁ D.H₂ (D.B s) (D.F₁ s) (D.F₂ s) (D.B (s + ((2 * Real.pi : ℝ) : AddCircle Θ)))
    (D.F₁ (s + ((2 * Real.pi : ℝ) : AddCircle Θ))) (D.F₂ (s + ((2 * Real.pi : ℝ) : AddCircle Θ))) :=
  sameMomenta_turn (D.collision s) (D.collision _) D.disc₁ D.disc₂ D.pos D.angle₁ D.angle₂ (D.glue_apply s) (D.glue_apply _)

end TwoTwo

/-- An isomorphism carries a particle to a particle of the same angle. -/
theorem HasParticle.map {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {A : SingularHSStructure X} {B : SingularHSStructure S} {F : OpenPartialHomeomorph X S}
    {x : X} {θ : ℝ} (h : HasParticle A x θ) (hF : A.IsIso B F) (hx : x ∈ F.source) : HasParticle B (F x) θ := by
  obtain ⟨L, _, C, l1, l2, l3⟩ := h
  exact ⟨L, inferInstance, C, (ConeRecut.isApexLink_iff_of_isIso hF hx C).2 l1, l2, l3⟩

namespace TwoTwo

variable {Θ : ℝ} {β β' : Fin 2 → ℝ} (D : TwoTwo Θ β β')

theorem v_mem (i : Fin 2) : D.v i ∈ D.H₁ := (D.sing₁ ▸ mem_range_self i : D.v i ∈ D.A₁.sing ∩ D.H₁).2

theorem w_mem (i : Fin 2) : D.w i ∈ D.H₂ := (D.sing₂ ▸ mem_range_self i : D.w i ∈ D.A₂.sing ∩ D.H₂).2

/-- **Each collision**: a causally regular sphere, whose singular points are the four particles, two in the past disc and two in the future one, with their angles. -/
theorem sphere (s : AddCircle Θ) : IsRegularSphere (D.B s) ∧ (D.B s).sing = range (D.F₁ s ∘ D.v) ∪ range (D.F₂ s ∘ D.w) ∧
    (∀ i, D.F₁ s (D.v i) ∈ (D.B s).hypPart false ∧ HasParticle (D.B s) (D.F₁ s (D.v i)) (2 * β i)) ∧
    (∀ i, D.F₂ s (D.w i) ∈ (D.B s).hypPart true ∧ HasParticle (D.B s) (D.F₂ s (D.w i)) (2 * β' i)) ∧
    ∃ f : GTilde, HasHolonomy (D.B s) (D.F₁ s '' D.Z₁) f ∧ GTilde.IsElliptic f ∧ GTilde.angle f = Θ := by
  have C := D.collision s
  obtain ⟨o1, o2, -, -⟩ := IsReplaced.parts_old C.picture
  have hv : ∀ i, D.v i ∈ (D.F₁ s).source := fun i => C.source₁ (subset_closure (D.v_mem i))
  have hw : ∀ i, D.w i ∈ (D.F₂ s).source := fun i => C.source₂ (subset_closure (D.w_mem i))
  refine ⟨C.regular, subset_antisymm (fun y hy => ?_) ?_, fun i => ⟨o1 ▸ mem_image_of_mem _ (D.v_mem i), (D.particle₁ i).map C.iso₁ (hv i)⟩,
    fun i => ⟨o2 ▸ mem_image_of_mem _ (D.w_mem i), (D.particle₂ i).map C.iso₂ (hw i)⟩, ?_⟩
  · obtain ⟨b, hb⟩ := C.regular.timelike y hy
    have hb' : y ∈ (D.B s).hypPart b := Or.inr hb
    cases b
    · rw [o1] at hb'
      obtain ⟨x, hx, rfl⟩ := hb'
      have hxs := (C.iso₁.1 x (C.source₁ (subset_closure hx))).1 hy
      obtain ⟨i, rfl⟩ : x ∈ range D.v := D.sing₁ ▸ ⟨hxs, hx⟩
      exact Or.inl ⟨i, rfl⟩
    · rw [o2] at hb'
      obtain ⟨x, hx, rfl⟩ := hb'
      have hxs := (C.iso₂.1 x (C.source₂ (subset_closure hx))).1 hy
      obtain ⟨i, rfl⟩ : x ∈ range D.w := D.sing₂ ▸ ⟨hxs, hx⟩
      exact Or.inr ⟨i, rfl⟩
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (C.iso₁.1 _ (hv i)).2 (D.sing₁ ▸ mem_range_self i : D.v i ∈ D.A₁.sing ∩ D.H₁).1
    · exact (C.iso₂.1 _ (hw i)).2 (D.sing₂ ▸ mem_range_self i : D.w i ∈ D.A₂.sing ∩ D.H₂).1
  · obtain ⟨f, h1, h2, h3⟩ := D.total
    exact ⟨f, C.hasHolonomy D.disc₁ h1, h2, h3⟩

/-- All the collisions have isomorphic incoming discs, by an isomorphism which keeps the names, … -/
theorem incoming (s s' : AddCircle Θ) : ∃ P, IsDiscMap (D.B s) (D.B s') ((D.B s).hypPart false) ((D.B s').hypPart false) P ∧ ∀ i, P (D.F₁ s (D.v i)) = D.F₁ s' (D.v i) := by
  have C := D.collision s
  have C' := D.collision s'
  obtain ⟨d, -⟩ := lightDiscs C.regular C.picture
  rw [(IsReplaced.parts_old C.picture).1, (IsReplaced.parts_old C'.picture).1]
  exact ⟨_, (C.disc₁.symm D.disc₁ d).trans C'.disc₁ d D.disc₁, fun i => congrArg (D.F₁ s') ((D.F₁ s).left_inv (C.source₁ (subset_closure (D.v_mem i))))⟩

/-- … and isomorphic outgoing discs. -/
theorem outgoing (s s' : AddCircle Θ) : ∃ P, IsDiscMap (D.B s) (D.B s') ((D.B s).hypPart true) ((D.B s').hypPart true) P ∧ ∀ i, P (D.F₂ s (D.w i)) = D.F₂ s' (D.w i) := by
  have C := D.collision s
  have C' := D.collision s'
  obtain ⟨-, d⟩ := lightDiscs C.regular C.picture
  rw [(IsReplaced.parts_old C.picture).2.1, (IsReplaced.parts_old C'.picture).2.1]
  exact ⟨_, (C.disc₂.symm D.disc₂ d).trans C'.disc₂ d D.disc₂, fun i => congrArg (D.F₂ s') ((D.F₂ s).left_inv (C.source₂ (subset_closure (D.w_mem i))))⟩

/-- The collisions `0` and `Θ/4` are not isomorphic, by any isomorphism. -/
theorem quarter_not_iso : ¬ ∃ Φ : D.S 0 ≃ₜ D.S ((Θ / 4 : ℝ) : AddCircle Θ), (D.B 0).IsIso (D.B ((Θ / 4 : ℝ) : AddCircle Θ)) Φ.toOpenPartialHomeomorph := fun h => by
  have h1 := D.two_eq_of_iso h
  have h0 := D.pos
  rw [add_zero, ← AddCircle.coe_add, eq_comm, AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨n, hn⟩ := h1
  rw [zsmul_eq_mul] at hn
  have h2 : (n : ℝ) * 2 = 1 := by
    have : ((n : ℝ) * 2 - 1) * Θ = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right h0.ne'
    linarith
  have h3 : n * 2 = 1 := by exact_mod_cast h2
  omega

/-- **Same momenta, different collisions.** If `2π` is not a multiple of `Θ`, no isomorphism of the collisions `s` and `s + 2π`, which have the same momenta (`sameMomenta`), respects the
names of the particles; if `4π` is not a multiple of `Θ`, there is no isomorphism at all. -/
theorem turn_not_iso (s : AddCircle Θ) :
    ((∀ n : ℤ, 2 * Real.pi ≠ n * Θ) → ¬ ∃ Φ : D.S s ≃ₜ D.S (s + ((2 * Real.pi : ℝ) : AddCircle Θ)), (D.B s).IsIso (D.B (s + ((2 * Real.pi : ℝ) : AddCircle Θ))) Φ.toOpenPartialHomeomorph ∧
        (∀ i, Φ (D.F₁ s (D.v i)) = D.F₁ _ (D.v i)) ∧ ∀ i, Φ (D.F₂ s (D.w i)) = D.F₂ _ (D.w i)) ∧
      ((∀ n : ℤ, 4 * Real.pi ≠ n * Θ) → ¬ ∃ Φ : D.S s ≃ₜ D.S (s + ((2 * Real.pi : ℝ) : AddCircle Θ)), (D.B s).IsIso (D.B (s + ((2 * Real.pi : ℝ) : AddCircle Θ))) Φ.toOpenPartialHomeomorph) := by
  refine ⟨fun hn h => ?_, fun hn h => ?_⟩
  · have h1 := (D.named_iso_iff _ _).1 h
    have h2 : ((2 * Real.pi : ℝ) : AddCircle Θ) = 0 := by simpa using h1.symm
    obtain ⟨n, hn'⟩ := (AddCircle.coe_eq_zero_iff _).1 h2
    exact hn n (by rw [← hn', zsmul_eq_mul])
  · have h1 := D.two_eq_of_iso h
    have h2 : ((2 * Real.pi : ℝ) : AddCircle Θ) + ((2 * Real.pi : ℝ) : AddCircle Θ) = 0 := by
      have : (s + s) + (((2 * Real.pi : ℝ) : AddCircle Θ) + ((2 * Real.pi : ℝ) : AddCircle Θ)) = s + s := Eq.trans (by abel) h1.symm
      simpa using this
    rw [← AddCircle.coe_add] at h2
    obtain ⟨n, hn'⟩ := (AddCircle.coe_eq_zero_iff _).1 h2
    exact hn n (by rw [zsmul_eq_mul] at hn'; linarith)

/-- After `n` turns also the momenta are the same. So the collisions with the same momenta are at least as many as the multiples of `2π` in `ℝ/Θℤ`. -/
theorem sameMomenta_turns (s : AddCircle Θ) (n : ℕ) : SameMomenta D.H₁ D.H₂ (D.B s) (D.F₁ s) (D.F₂ s) (D.B (s + (n + 1) • ((2 * Real.pi : ℝ) : AddCircle Θ)))
    (D.F₁ (s + (n + 1) • ((2 * Real.pi : ℝ) : AddCircle Θ))) (D.F₂ (s + (n + 1) • ((2 * Real.pi : ℝ) : AddCircle Θ))) := by
  induction n with
  | zero => rw [zero_add, one_smul]; exact D.sameMomenta s
  | succ n ih =>
    have h := ih.trans (D.sameMomenta _)
    rwa [add_assoc, ← succ_nsmul] at h

end TwoTwo

/-- **The incoming particles do not determine what comes out.** For `γ > 0`, `β_i, β'_i < π`, `β₁ + β₂ > π + γ`, `β'₁ + β'₂ > π + γ` there are two collisions of two massive particles into two,
with the same angles of the particles (they are two collisions of `nonempty_twoTwo`, of total angle `2γ`), with isomorphic incoming discs and isomorphic outgoing discs, by isomorphisms which keep the names, and which are not isomorphic, by any isomorphism. -/
theorem incoming_not_enough {γ : ℝ} (hγ : 0 < γ) {β β' : Fin 2 → ℝ} (hβ : ∀ i, β i < Real.pi) (hβ' : ∀ i, β' i < Real.pi) (h1 : γ + Real.pi < β 0 + β 1)
    (h2 : γ + Real.pi < β' 0 + β' 1) : ∃ (S S' : Type) (_ : TopologicalSpace S) (_ : TopologicalSpace S') (B : SingularHSStructure S) (B' : SingularHSStructure S')
      (p q : Fin 2 → S) (p' q' : Fin 2 → S') (P Q : OpenPartialHomeomorph S S'),
      (IsRegularSphere B ∧ B.sing = range p ∪ range q ∧ (∀ i, p i ∈ B.hypPart false ∧ HasParticle B (p i) (2 * β i)) ∧ ∀ i, q i ∈ B.hypPart true ∧ HasParticle B (q i) (2 * β' i)) ∧
      (IsRegularSphere B' ∧ B'.sing = range p' ∪ range q' ∧ (∀ i, p' i ∈ B'.hypPart false ∧ HasParticle B' (p' i) (2 * β i)) ∧ ∀ i, q' i ∈ B'.hypPart true ∧ HasParticle B' (q' i) (2 * β' i)) ∧
      (IsDiscMap B B' (B.hypPart false) (B'.hypPart false) P ∧ ∀ i, P (p i) = p' i) ∧ (IsDiscMap B B' (B.hypPart true) (B'.hypPart true) Q ∧ ∀ i, Q (q i) = q' i) ∧
      ¬ ∃ Φ : S ≃ₜ S', B.IsIso B' Φ.toOpenPartialHomeomorph := by
  obtain ⟨D⟩ := nonempty_twoTwo hγ hβ hβ' h1 h2
  obtain ⟨a1, a2, a3, a4, -⟩ := D.sphere 0
  obtain ⟨b1, b2, b3, b4, -⟩ := D.sphere (((2 * γ) / 4 : ℝ) : AddCircle (2 * γ))
  obtain ⟨P, hP⟩ := D.incoming 0 (((2 * γ) / 4 : ℝ) : AddCircle (2 * γ))
  obtain ⟨Q, hQ⟩ := D.outgoing 0 (((2 * γ) / 4 : ℝ) : AddCircle (2 * γ))
  exact ⟨_, _, _, _, _, _, _, _, _, _, P, Q, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, hP, hQ, D.quarter_not_iso⟩

/-- **An example with the same momenta**: two particles of `270°` come in, two particles of `252°` and `288°` go out, and the total angle is `160°`. There are two collisions, made of the same discs,
which have the same momenta and are not isomorphic, by any isomorphism. -/
theorem example_same_momenta : ∃ (D : TwoTwo (8 * Real.pi / 9) (fun _ => 3 * Real.pi / 4) ![7 * Real.pi / 10, 4 * Real.pi / 5]) (s s' : AddCircle (8 * Real.pi / 9)),
    SameMomenta D.H₁ D.H₂ (D.B s) (D.F₁ s) (D.F₂ s) (D.B s') (D.F₁ s') (D.F₂ s') ∧ ¬ ∃ Φ : D.S s ≃ₜ D.S s', (D.B s).IsIso (D.B s') Φ.toOpenPartialHomeomorph := by
  have hpi := Real.pi_pos
  have h := nonempty_twoTwo (γ := 4 * Real.pi / 9) (by positivity) (β := fun _ => 3 * Real.pi / 4) (β' := ![7 * Real.pi / 10, 4 * Real.pi / 5]) (fun _ => by linarith)
    (fun i => by fin_cases i <;> simp <;> linarith) (by linarith) (by simp; linarith)
  rw [show 2 * (4 * Real.pi / 9) = 8 * Real.pi / 9 by ring] at h
  obtain ⟨D⟩ := h
  refine ⟨D, 0, _, D.sameMomenta 0, (D.turn_not_iso 0).2 fun n hn => ?_⟩
  have h2 : ((n : ℝ) * 2 - 9) * Real.pi = 0 := by linarith
  have h3 : (n : ℝ) * 2 = 9 := by linarith [(mul_eq_zero.1 h2).resolve_right hpi.ne']
  have h4 : n * 2 = 9 := by exact_mod_cast h3
  omega

end GX.ScatterGlue
