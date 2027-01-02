import GX.BBS.SurgerySeveralScatter

/-!
# Several particles arrive: one initial surface, and a circle of universes

Research target `T-gx-surgery-several-particles` (`roadmap/roadmap.toml`), last file of four, for `thm:surgery` and `thm:freedom` of `lectures/particles/13-anti-de-sitter.tex`. No ledger label is claimed. 0 `sorry`.

> So let `D₊` be a future disc of the same total angle […]. The scatterings `Σ_s`, `s ∈ ℝ/Θℤ`, […] give a circle of spacetimes, which have the same initial surface, and no two of them are isometric by an isometry which extends `ψ` and respects the names of the particles. (`thm:freedom`)

## What « the same initial surface » means

`Z` is a Cauchy surface of `M` just before `p`. It is not in the new spacetimes: its disc `Z ∩ J⁻(p)` is in the past cone of `p`, which is replaced. In their place there are, once for all, a spacetime `N` and a surface `Y₀ ⊆ N` (`IsExchanged`):
`N = (M ∖ (J⁺(p) ∪ J⁻(p))) ∪ (the past cone of the collision)`, and `Y₀` is `Z` outside `J⁻(p)` and a compact part of the new past cone in it. They depend on `M`, `p` and the past disc, and not on what goes out. Every `M_Σ` contains this `N`, as exactly what is not after its collision, and `Y₀` is a Cauchy surface of all of them. « The identity near the initial surface » is: to commute
with the inclusions of `N` near `Y₀`.

## Main declarations (namespace `GX.SurgerySeveral`)

* `surgery_several_particles`, **the theorem**. `M` is globally hyperbolic without collision, `p` a point of a particle of angle `θ`, `H₁` a past disc with at least two particles and with a circle of light of angle `θ`. There are `Z`, as near to `p` as one wants in its past, and `N`, `Y₀`, such that for every rigid future disc `H₂` of angle `θ` the gluings form a circle `g s`, `s ∈ ℝ/θℤ`, and
  (1) for every `s` there is a spacetime with one collision, of directions `H₁ ∪ H₂` glued by `g s`, with the past `N` and the Cauchy surface `Y₀`;
  (2) if an isometry of the one of `s` into the one of `s'` keeps the names of the outgoing particles, and is the identity near `Y₀`, then `s = s'`. If `H₁` is rigid too and the names of the arriving particles are kept, nothing is asked near `Y₀`: an isometry
  sends the collision to the collision, and it cannot turn the scattering, since it fixes the directions of two arriving particles.
* `exists_initial`: the same `N` and `Y₀` for all the future discs and all the gluings, without « rigid ».
* `exists_isometry_iff_gluing`, `isScattering_of_eq`, **the exact answer**: a scattering with the gluing `h` has an isometry, which is the identity near `Y₀`, into some scattering with the gluing `h'`, if and only if `h' = u ∘ h` for an isometry `u` of the future disc. With `GX.SurgeryAnyCollision.exists_half_turn`: two outgoing particles of the same angle, without names, and `s` and `s + θ/2` are the same.
* `instance_two_into_two`: `M = ℝ × ℍ²_θ`, every `θ ∈ ]0, 2π[`, two particles of different angles into two of the same angles: for `s ≠ s'` there is no isometry at all of one into the other.

## Hypothesis checklist

| the target | here |
|---|---|
| « the spacetime `M_Σ` in which both cones of `p` are replaced » | ✓ `IsScattering`, with `IsExchanged`: `M` less the two closed cones of `p` is in it |
| « a Cauchy surface of it before the collision, obtained from `Z` by exchanging its disc » | ✓ `IsExchanged.outside`, `disc`, `cauchy`, and `IsScattering.cauchy` |
| « one universe for each `s` » | ✓ one exists for each `s`, and different `s` give different ones |
| « a fixed past disc » | ✓ light-like boundary, elliptic of angle `θ`, at least two particles. With one, `GX.SurgeryAnyCollision.surgery_any_collision` is better: `Z` is not changed |
| « a fixed rigid future disc » | ✓ at least one particle |
| « two particles into two » | ✓ `instance_two_into_two`, the discs of `GX.ScatterGlue.exists_pair_disc` |
| the total angle of `H₁` is that of `p` | carried: it is the conservation law |

## SCOPE (disclosed)

* **(a)** `Z` is chosen, just before `p`; a given Cauchy surface far before `p` is not treated. For it one would need that the past cone of `p`, from the surface to `p`, is a cone of the model of a particle.
* **(b)** The new past cone goes to the bottom of a tube only, and the future of the collision to its top. These spacetimes are not maximal; each has a maximal extension (`GX.InteractionExists.exists_maximal_extension`).
* **(c)** One collision, in the place of one point.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. `isScattering_of_eq` and `exists_isometry_iff_gluing` follow `GX.SurgeryAnyCollision.isBreaking_of_eq` and `exists_isometry_iff`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped NNReal
open GX.SphHemiCone GX.SurgeryKey GX.AdSCover GX.SurgeryExample GX.SurgerySlice GX.SliceFlat
open GX.SingularChartStructure GX.CylindricalRetract GX.CauchySmoothing GX.CollisionGlue GX.CollisionCauchy GX.ConeValue GX.InextensibleCurves
open GX.ConeSlice GX.ConeSliceSmooth GX.AnnulusCollar GX.SmoothGraph GX.RadialGraph GX.SurgeryAnyCollision
open GX.AnnulusNormalForm (leafSign leafSign_sq)

namespace GX.SurgerySeveral

universe u v

local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The same initial surface -/

section Initial

open GX.InteractionExtension
open GX.AnnulusIso (IsRegularSphere)
open GX.EndsProjective (HasHolonomy)
open GX.ScatterGlue

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {Z : Set M} {p : M} {W : Type} [TopologicalSpace W] {A₁ : SingularHSStructure W} {H₁ Z₁ : Set W}

/-- **The initial surface with its disc exchanged.** `M` is the spacetime of one particle which passes by `p`, `Z` a Cauchy surface before `p`. `N` is the spacetime which is not after the collision: `M` less the closed cones `J⁺(p)`, `J⁻(p)`, included by `k`, together with the past cone of the collision, made of the rays `R x` of the
closed past disc `H₁`. `Y₀` is the exchanged surface: it is `Z` outside `J⁻(p)`, a compact part of the new past cone (that it is a disc there is not stated), and it is a smooth Cauchy surface of `N`. -/
structure IsExchanged (hA : A.IsParticleStructure) (hZ : A.IsCauchySurfaceFor C Z) (p : M) (H₁ : Set W) {N : Type u} [TopologicalSpace N] (AN : SingularKStructure (-1) N) (k : offCones hA hZ p → N) (Y₀ : Set N) (R : W → ℝ≥0 → N) : Prop where
  t2 : T2Space N
  countable : SecondCountableTopology N
  particles : AN.IsParticleStructure
  emb : (A.restrictOpens (offCones hA hZ p)).IsIsometricEmbedding AN k
  outside : ∀ n, k n ∈ Y₀ ↔ (n : M) ∈ Z
  disc : IsCompact (Y₀ \ range k)
  smooth : IsSmoothSpacelikeSurface AN Y₀
  cauchy : IsCauchySurfaceV AN Y₀
  stay : ∀ γ, AN.IsCurve (KLe (-1)) γ → γ 0 ∈ range k → γ 1 ∈ range k
  rays : ∀ x ∈ closure H₁, ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), R x s ∉ range k
  cone : ∀ y, y ∉ range k → ∃ x ∈ closure H₁, ∃ s > 0, R x s = y

variable {θ : ℝ} [hθ0 : Fact (0 < θ)] {ψ : OpenPartialHomeomorph M (ParticleSpace θ)}
  {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {β : Set Bool} {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} {V : Susp S → 𝕄} {r₀ d : ℝ} {E F : Set (Susp S)}
  {hA : A.IsParticleStructure} {hZ : A.IsCauchySurfaceFor C Z} {Φ : OpenPartialHomeomorph (Susp S) (offCones hA hZ p)} {X : Type u} [TopologicalSpace X] {Ax : SingularKStructure (-1) X} {i : offCones hA hZ p → X}
  {K : OpenPartialHomeomorph (Susp S) X} {p₀ : X}

/-- The exchange gives such initial data. -/
theorem IsExchange.isExchanged (H : IsExchange hA hZ ψ p B ω β J V r₀ d E F Φ Ax i K p₀) (hS : IsRegularSphere B.toSingular) {Φ' : OpenPartialHomeomorph (Susp S) H.before_}
    (hP : IsPlace (Ax.restrictOpens H.before_) B V r₀ r₀ Φ') (Hat : IsAttached (Ax.restrictOpens H.before_) B V r₀ r₀ Φ' Ax (Subtype.val : H.before_ → X) K p₀) {G₁ : OpenPartialHomeomorph W S}
    (himg : G₁ '' closure H₁ = closure (B.toSingular.hypPart false)) (hne : Nonempty H.before_) :
    IsExchanged hA hZ p H₁ (Ax.restrictOpens H.before_) (fun n => (⟨i n, H.i_mem n⟩ : H.before_)) H.surface (fun x s => Φ' (Susp.mk (G₁ x, s))) := by
  haveI := H.t2
  haveI := H.compactSpace
  haveI := H.glued.countable
  have hr : ∀ y : H.before_, y ∈ range (fun n => (⟨i n, H.i_mem n⟩ : H.before_)) ↔ (y : X) ∈ range i := fun y =>
    ⟨fun ⟨n, hn⟩ => ⟨n, congrArg Subtype.val hn⟩, fun ⟨n, hn⟩ => ⟨n, Subtype.ext hn⟩⟩
  have hval : ∀ z ∈ Φ'.source, ((Φ' z : H.before_) : X) = K z := fun z hz => (Hat.glue z hz).symm
  have hsrc : ∀ z ∈ Φ'.source, z ∈ K.source ∧ |tm (V z)| < Real.pi / 2 := fun z hz => by
    rw [hP.source] at hz
    exact ⟨by rw [Hat.source]; exact hz.1, hz.1.1.trans H.pos.2.2⟩
  set χ := H.before_.openPartialHomeomorphSubtypeCoe hne with hχ
  have hχs : ∀ x : H.before_, x ∈ χ.source := fun x => by rw [hχ, Opens.openPartialHomeomorphSubtypeCoe_source]; trivial
  have hχi : (Ax.restrictOpens H.before_).IsIso Ax χ := Ax.isIso_restrictOpens_incl H.before_ hne
  have hCY := H.isCauchySurfaceV_surface hne
  refine ⟨inferInstance, inferInstance, H.isParticleStructure_before, ?_, fun n => ?_, ?_, ?_, hCY, fun γ hγ h0 => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · -- the inclusion of `M` less the cones
    obtain ⟨χ', h1, h2, h3⟩ := H.glued.emb
    have h2' : ∀ n, χ' n = i n := fun n => congrFun h2 n
    have h4 : (χ'.trans χ.symm).source = univ := by
      refine eq_univ_of_forall fun n => ?_
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨h1 ▸ mem_univ n, ?_⟩
      show χ' n ∈ χ.target
      rw [h2', hχ, Opens.openPartialHomeomorphSubtypeCoe_target]; exact H.i_mem n
    refine ⟨χ'.trans χ.symm, h4, funext fun n => Subtype.ext ?_, h3.trans hχi.symm⟩
    show (χ (χ.symm (χ' n)) : X) = i n
    rw [h2', χ.right_inv]
    rw [hχ, Opens.openPartialHomeomorphSubtypeCoe_target]; exact H.i_mem n
  · obtain ⟨-, hs, -⟩ := GX.CauchyTrap.sides_and_graph hA H.before.cauchy.1.1 H.before.cauchy.1.2.2.2.2.1 H.before.cauchy.1.2.2.2.2.2
    show i n ∈ joined i K (Z ∪ C.Iplus ⊤ Z) E \ joined i K (C.Iplus ⊤ Z) F ↔ _
    rw [Set.mem_sdiff, H.mem_joined_i fun z hz => (H.compat z hz).1, H.mem_joined_i fun z hz => (H.compat z hz).2]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h, disjoint_left.1 hs.disjoint_future h⟩⟩
  · have hYc : IsCompact {z : Susp S | (z ∈ E ∧ rd (V z) ≤ -tm (V z)) ∧ z ∉ F} := H.slice.compact.inter_right H.slice.isOpen.isClosed_compl
    have hY : ∀ z ∈ {z : Susp S | (z ∈ E ∧ rd (V z) ≤ -tm (V z)) ∧ z ∉ F}, z ∈ K.source ∧ tm (V z) < rd (V z) := fun z hz => by
      refine ⟨by rw [H.glued.source]; exact H.slice.small z hz.1.1 hz.1.2, ?_⟩
      by_contra hn
      exact hz.2 (H.slice.future z (not_lt.1 hn))
    convert H.isCompact_part hYc hY using 1
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨k1, k2, -⟩ := H.past_of y.2 fun h => h2 ((hr y).2 h)
      have h1 : (y : X) ∈ joined i K (Z ∪ C.Iplus ⊤ Z) E \ joined i K (C.Iplus ⊤ Z) F := h1
      rw [Set.mem_sdiff, ← K.right_inv k1, H.mem_joined_K (fun z hz => (H.compat z hz).1) (K.map_target k1), H.mem_joined_K (fun z hz => (H.compat z hz).2) (K.map_target k1)] at h1
      exact ⟨K.symm y, ⟨⟨h1.1, k2⟩, h1.2⟩, K.right_inv k1⟩
    · rintro ⟨z, hz, hzy⟩
      obtain ⟨k1, k2⟩ := hY z hz
      refine ⟨?_, fun h => ?_⟩
      · show (y : X) ∈ joined i K (Z ∪ C.Iplus ⊤ Z) E \ joined i K (C.Iplus ⊤ Z) F
        rw [← hzy, Set.mem_sdiff, H.mem_joined_K (fun z hz => (H.compat z hz).1) k1, H.mem_joined_K (fun z hz => (H.compat z hz).2) k1]
        exact ⟨hz.1.1, hz.2⟩
      · have h2 := (hr y).1 h
        rw [← hzy, H.mem_i_iff k1] at h2
        linarith [hz.1.2, neg_le_abs (tm (V z))]
  · refine isSmoothSpacelikeSurface_of_clausesAt hCY.1.1 fun y hy => ?_
    have h1 := GX.SurgerySlab.smoothClausesAt_image hχi.symm (z := (y : X)) (by rw [OpenPartialHomeomorph.symm_source, hχ, Opens.openPartialHomeomorphSubtypeCoe_target]; exact y.2) hy (smoothClausesAt_of_surface H.smooth hy)
    have e1 : χ.symm (y : X) = y := χ.left_inv (hχs y)
    rw [e1] at h1
    convert h1 using 1
    ext w
    constructor
    · exact fun h => ⟨w, ⟨h, by rw [OpenPartialHomeomorph.symm_source, hχ, Opens.openPartialHomeomorphSubtypeCoe_target]; exact w.2⟩, χ.left_inv (hχs w)⟩
    · rintro ⟨w', ⟨h2, h3⟩, rfl⟩
      show ((χ.symm w' : H.before_) : X) ∈ joined i K (Z ∪ C.Iplus ⊤ Z) E \ joined i K (C.Iplus ⊤ Z) F
      have e2 : ((χ.symm w' : H.before_) : X) = w' := χ.right_inv h3
      rw [e2]; exact h2
  · exact (hr _).2 (H.stay ((isCurve_restrictOpens_iff (isKInvariant_kle _)).1 hγ) (fun s _ => (γ s).2) ((hr _).1 h0))
  · have hc : Continuous fun s : ℝ≥0 => Susp.mk (G₁ x, s) := Susp.continuous_mk.comp (continuous_const.prodMk continuous_id)
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), Susp.mk (G₁ x, s) ∈ SurgeryAnyCollision.tube V r₀ r₀ :=
      ((hc.tendsto 0).eventually ((isOpen_tube H.model).mem_nhds (hP.mem_tube H.model (show Susp.mk (G₁ x, 0) ∈ (Susp.O : Set (Susp S)) from rfl)))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hev, self_mem_nhdsWithin] with s h2 hs
    have hs : 0 < s := hs
    have h3 : G₁ x ∈ B.causPart false := by rw [GX.SurgerySlab.causPart_eq_closure hS, ← himg]; exact mem_image_of_mem G₁ hx
    obtain ⟨h4, h5⟩ := (before_iff H.model (h2.1.trans H.pos.2.2) hs).2 (by rw [Susp.dir_mk_of_pos hs]; exact h3)
    have h6 : Susp.mk (G₁ x, s) ∈ Φ'.source := by rw [hP.source]; exact ⟨h2, h5.trans_le (rd_nonneg _)⟩
    rw [hr, hval _ h6, H.mem_i_iff (hsrc _ h6).1]
    exact not_lt.2 (by rw [abs_of_neg h5]; exact h4)
  · obtain ⟨k1, k2, k3⟩ := H.past_of y.2 fun h => hy ((hr y).2 h)
    have hzK := K.map_target k1
    have hzO : K.symm y ∉ (Susp.O : Set (Susp S)) := fun h1 => by rw [H.model.vertex h1, tm_zero] at k3; exact lt_irrefl _ k3
    have h0 := Susp.notMem_O_iff.1 hzO
    have h1 := (before_iff H.model (H.half k1) h0).1 ⟨k2, k3⟩
    rw [GX.SurgerySlab.causPart_eq_closure hS, ← himg] at h1
    obtain ⟨x, hx, hxz⟩ := h1
    refine ⟨x, hx, (K.symm y).r, h0, Subtype.ext ?_⟩
    have h2 : Susp.mk (G₁ x, (K.symm y).r) = K.symm y := by rw [hxz, Susp.mk_dir_r]
    rw [h2, hval _ (by rw [hP.source]; exact ⟨H.glued.source ▸ hzK, k3.trans_le (rd_nonneg _)⟩), K.right_inv k1]

/-- **Several arriving particles: the initial surface is exchanged once.** `M` is globally hyperbolic, with particles only, and a particle of angle `θ` passes by `p`. `H₁` is a past disc with at least two particles, whose circle of light has the angle `θ`.
There are a smooth Cauchy surface `Z` of `M`, without a point after `p`, whose disc in the past of `p` is as near to `p` as one wants, and initial data `N`, `Y₀`, `R` which depend on the past disc only: `Y₀` is `Z` with its disc in the past of `p` exchanged. For every future disc `H₂` with a particle and every gluing `h` of the two circles of light, there is a scattering with this past. -/
theorem exists_initial (hA : A.IsParticleStructure) (hG : A.IsGloballyHyperbolicFor C) {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData}
    (hv : A.IsSingLinePointVia p Δ) (hQ : Causal.Flat.minkQ (Γ.pt : 𝕄) < 0) (hθ : Γ.coneAngle = θ) (h₁ : IsLightDisc A₁ H₁ Z₁ false) {a a' : W} (ha : a ∈ H₁ ∩ A₁.sing) (ha' : a' ∈ H₁ ∩ A₁.sing) (haa : a' ≠ a) {f : GTilde}
    (hf : HasHolonomy A₁ Z₁ f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hfθ : GTilde.angle f = θ) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ (Z : Set M) (hZ : A.IsCauchySurfaceFor C Z) (N : Type u) (_ : TopologicalSpace N) (AN : SingularKStructure (-1) N) (k : offCones hA hZ p → N) (Y₀ : Set N) (R : W → ℝ≥0 → N),
      IsSmoothCauchySurfaceFor A C Z ∧ (∀ z ∈ Z, ¬ C.le ⊤ p z) ∧ (∀ z ∈ Z, C.le ⊤ z p → z ∈ O) ∧ IsExchanged hA hZ p H₁ AN k Y₀ R ∧
      ∀ (Y : Type) (_ : TopologicalSpace Y) (A₂ : SingularHSStructure Y) (H₂ Z₂ : Set Y) (ε : ℝ) (h : Z₁ ≃ₜ Z₂), IsLightDisc A₂ H₂ Z₂ true → (H₂ ∩ A₂.sing).Nonempty → ε ^ 2 = 1 → IsProj A₁ A₂ false true h →
        ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (F₁ : OpenPartialHomeomorph W S) (F₂ : OpenPartialHomeomorph Y S) (X : Type u) (_ : TopologicalSpace X) (Ax : SingularKStructure (-1) X)
          (e : N → X) (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X), IsScattering AN Y₀ R A₁ A₂ H₁ H₂ h ε B F₁ F₂ Ax e K p₀ := by
  -- the past disc and its mirror image
  obtain ⟨S, tS, B₁, T, G₁, G₂, Co⟩ := exists_isCollision h₁ h₁.neg (isProj_neg (A := A₁) (b := false)) hf he (one_pow 2)
  have h3 : ThreeParticles A₁ A₁.neg H₁ H₁ := ⟨a, ha, a, ⟨ha.1, ha.2⟩, Or.inl ⟨a', ha', haa⟩⟩
  haveI : CompactSpace S := Co.regular.sphere.some.symm.compactSpace
  obtain ⟨B, hBe, hB⟩ := Co.regular.surface.exists_lifted
  subst hBe
  obtain ⟨d₁, d₂⟩ := lightDiscs Co.regular Co.picture
  obtain ⟨o1, o2, -, -⟩ := IsReplaced.parts_old Co.picture
  obtain ⟨ψ, r₀, ω, J, V, hT, d₀, hd₀, hex⟩ := exists_exchange hA hG hv hQ hθ hB Co.regular Co.picture (hasHolonomy_future Co h₁ hf) he hfθ (isInteraction_of_collision Co h3)
  obtain ⟨d₁', hd₁', hnear⟩ := hT.exists_near hO
  obtain ⟨Z, hZ, E, F, Φ, X, tX, Ax, i, K, p₀, H⟩ := hex (min (d₀ / 2) d₁') (lt_min (by linarith) hd₁') ((min_le_left _ _).trans_lt (by linarith))
  have hne : Nonempty H.before_ := by
    obtain ⟨y, hy⟩ := exists_rad (θ := θ) (s := r₀ / 2) (by linarith [H.pos.1]) (by linarith [H.pos.1, H.pos.2.2])
    have hw : ((0, y) : ParticleSpace θ) ∈ ψ.target := H.tube.target ⟨by show |(0 : ℝ)| ≤ r₀; rw [abs_zero]; exact H.pos.1.le, by show rad y ≤ r₀; rw [hy]; linarith [H.pos.1]⟩
    have hxN : ψ.symm (0, y) ∈ offCones hA hZ p := by
      rw [H.tube.mem_off_iff (ψ.map_target hw) (by rw [ψ.right_inv hw]; show |(0 : ℝ)| ≤ r₀; rw [abs_zero]; exact H.pos.1.le) (by rw [ψ.right_inv hw]; show rad y ≤ r₀; rw [hy]; linarith [H.pos.1]), ψ.right_inv hw]
      show |(0 : ℝ)| < rad y
      rw [abs_zero, hy]; linarith [H.pos.1]
    exact ⟨⟨_, H.i_mem ⟨_, hxN⟩⟩⟩
  obtain ⟨Φ', hP', Hat⟩ := H.exists_attached_before hne
  have hEx := H.isExchanged (H₁ := H₁) Co.regular hP' Hat (by rw [Co.disc₁.image_closure h₁ d₁, o1]) hne
  haveI := H.t2
  haveI := H.glued.countable
  refine ⟨Z, hZ, H.before_, inferInstance, Ax.restrictOpens H.before_, _, H.surface, _, H.before.cauchy, H.before.before, fun z hz hzp => hnear _ (min_le_right _ _) _ H.before z hz hzp, hEx, fun Y _ A₂ H₂ Z₂ ε h h₂ hb hε hh => ?_⟩
  obtain ⟨b, hb⟩ := hb
  refine exists_scattering H.isParticleStructure_before hEx.cauchy hB H.model Hat hP' ?_ Co h₁ h₂ ⟨a, ha, b, hb, Or.inl ⟨a', ha', haa⟩⟩ hf he hfθ hε hh
  have e : (Subtype.val : H.before_ → X) '' H.surface = joined i K (Z ∪ C.Iplus ⊤ Z) E \ joined i K (C.Iplus ⊤ Z) F := by
    rw [IsExchange.surface, image_preimage_eq_inter_range, Subtype.range_coe]; exact inter_eq_left.2 H.surface_subset
  rw [e]; exact H.smooth.1

end Initial

/-! ## 2. The circle of the scatterings -/

section Circle

open GX.InteractionExtension
open GX.AnnulusIso (IsRegularSphere)
open GX.EndsProjective (HasHolonomy)
open GX.ScatterGlue

section Same

variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y] {A₁ : SingularHSStructure W} {A₂ : SingularHSStructure Y} {H₁ Z₁ : Set W} {H₂ Z₂ : Set Y} {ε : ℝ}
  {N : Type u} [TopologicalSpace N] {A : SingularKStructure (-1) N} {Y₀ : Set N} {R : W → ℝ≥0 → N} {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'}
  {F₁ : OpenPartialHomeomorph W S} {F₂ : OpenPartialHomeomorph Y S} {F₁' : OpenPartialHomeomorph W S'} {F₂' : OpenPartialHomeomorph Y S'} {X : Type v} [TopologicalSpace X]
  {Ax : SingularKStructure (-1) X} {e : N → X} {K : OpenPartialHomeomorph (Susp S) X} {p₀ : X} {h h' : Z₁ ≃ₜ Z₂}

/-- **The same spacetime for two gluings**: if `h' = u ∘ h`, `u` an isometry of the future disc, a scattering with the gluing `h` is one with the gluing `h'`, for another chart at the collision. -/
theorem isScattering_of_eq (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (hε : ε ^ 2 = 1) (U : IsScattering A Y₀ R A₁ A₂ H₁ H₂ h ε B F₁ F₂ Ax e K p₀)
    (hB' : IsLiftedSingularHSSurface S' B') {T' : Set S'} (Co' : IsCollision A₁ A₂ H₁ H₂ h' ε B'.toSingular T' F₁' F₂') {u : OpenPartialHomeomorph Y Y} (hu : IsDiscMap A₂ A₂ H₂ H₂ u) (hh : ∀ z : Z₁, (h' z : Y) = u (h z)) :
    ∃ K' : OpenPartialHomeomorph (Susp S') X, IsScattering A Y₀ R A₁ A₂ H₁ H₂ h' ε B' F₁' F₂' Ax e K' p₀ := by
  obtain ⟨T, Co⟩ := U.collision
  haveI : CompactSpace S := Co.regular.sphere.some.symm.compactSpace
  haveI : Nonempty S := ⟨Co.regular.sphere.some.symm (Classical.arbitrary _)⟩
  obtain ⟨f, hf, hf1, -⟩ := (iso_iff_of_discs h₁ h₂ Co Co' hε (isDiscMap_refl _) hu).2 hh
  have hf1 : ∀ x ∈ closure H₁, f (F₁ x) = F₁' x := hf1
  obtain ⟨Ξ, ρ, k1, k2, k3⟩ := exists_susp_iso Co.regular U.lifted hB' hf
  have hO : ∀ z ∈ (Susp.O : Set (Susp S')), Ξ.symm z ∈ (Susp.O : Set (Susp S)) := fun z hz => by
    have h5 : Ξ (Susp.mk (Classical.arbitrary S, 0)) = z := by rw [k3]; exact Susp.eq_of_mem_O (show ρ _ * 0 = 0 from mul_zero _) hz
    rw [← h5, Ξ.symm_apply_apply]; rfl
  refine ⟨Ξ.symm.toOpenPartialHomeomorph.trans K, { U with
    lifted := hB'
    collision := ⟨T', Co'⟩
    chart := k1.symm.trans U.chart
    vertex := fun z hz => ⟨?_, (U.vertex _ (hO z hz)).2⟩
    past := fun x hx => ?_ }⟩
  · rw [OpenPartialHomeomorph.trans_source]; exact ⟨mem_univ _, (U.vertex _ (hO z hz)).1⟩
  · obtain ⟨k, hk, l4⟩ := U.past x hx
    have ht : Tendsto (fun s : ℝ≥0 => s / ρ (F₁ x)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ≥0 => s / ρ (F₁ x)) (𝓝 0) (𝓝 (0 / ρ (F₁ x))) := (continuous_id.div_const _).tendsto 0
        rw [zero_div] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using div_pos hs (k2 _)
    refine ⟨k / ρ (F₁ x), div_pos hk (k2 _), ?_⟩
    filter_upwards [ht.eventually l4] with s hs
    have e2 : Ξ (Susp.mk (F₁ x, s / ρ (F₁ x))) = Susp.mk (F₁' x, s) := by rw [k3, hf1 x hx, mul_div_cancel₀ _ (k2 _).ne']
    show K (Ξ.symm (Susp.mk (F₁' x, s))) = _
    rw [← e2, Ξ.symm_apply_apply, hs, div_mul_eq_mul_div, mul_div_assoc]

/-- **When are two scatterings with one past the same?** `X` is a scattering with the gluing `h`, and `h'` is another gluing. There is a scattering with the gluing `h'` and an isometry of `X` into it, which is the identity near the initial surface, if and only if `h'` is `h` followed by an isometry of the future disc. -/
theorem exists_isometry_iff_gluing [T2Space N] [SecondCountableTopology N] (hN : A.IsParticleStructure) (hY : IsCauchySurfaceV A Y₀) (h₁ : IsLightDisc A₁ H₁ Z₁ false) (h₂ : IsLightDisc A₂ H₂ Z₂ true) (hε : ε ^ 2 = 1)
    (U : IsScattering A Y₀ R A₁ A₂ H₁ H₂ h ε B F₁ F₂ Ax e K p₀) (hB' : IsLiftedSingularHSSurface S' B') {T' : Set S'} (Co' : IsCollision A₁ A₂ H₁ H₂ h' ε B'.toSingular T' F₁' F₂') :
    (∃ (X' : Type v) (_ : TopologicalSpace X') (Ax' : SingularKStructure (-1) X') (e' : N → X') (K' : OpenPartialHomeomorph (Susp S') X') (p₀' : X') (Ψ : X → X'), IsScattering A Y₀ R A₁ A₂ H₁ H₂ h' ε B' F₁' F₂' Ax' e' K' p₀' ∧
        Ax.IsIsometricEmbedding Ax' Ψ ∧ ∃ O : Set N, IsOpen O ∧ Y₀ ⊆ O ∧ ∀ x ∈ O, Ψ (e x) = e' x) ↔
      ∃ u : OpenPartialHomeomorph Y Y, IsDiscMap A₂ A₂ H₂ H₂ u ∧ ∀ z : Z₁, (h' z : Y) = u (h z) := by
  constructor
  · rintro ⟨X', tX', Ax', e', K', p₀', Ψ, U', hΨ, hid⟩
    obtain ⟨-, -, u, hu, h3, -⟩ := scattering_of_isometry hN hY h₁ h₂ hε U U' hΨ hid
    exact ⟨u, hu, h3⟩
  · rintro ⟨u, hu, hh⟩
    obtain ⟨K', U'⟩ := isScattering_of_eq h₁ h₂ hε U hB' Co' hu hh
    exact ⟨X, inferInstance, Ax, e, K', p₀, id, U', IsIsometricEmbedding.id Ax, univ, isOpen_univ, subset_univ _, fun _ _ => rfl⟩

end Same

/-- **Scattering of several arriving particles, from one and the same initial surface.** `M` is a globally hyperbolic AdS spacetime with particles only, and a particle passes by `p`. `H₁` is a past disc with at least two particles, whose circle of light has the angle `θ` of the particle of `p`: so, several particles which arrive at one point with the total of
that particle. There are a smooth Cauchy surface `Z` of `M` without a point after `p`, and initial data `N`, `Y₀`, `R` (`IsExchanged`): `Y₀` is `Z` with its disc in the past of `p` exchanged, and it is a smooth Cauchy surface of `N`.
For every rigid future disc `H₂` of angle `θ` with a particle there is a circle `g s`, `s ∈ ℝ/θℤ`, of gluings, which are all the projective ones, and
(1) for every `s` a globally hyperbolic spacetime with this past, in which the particles of `H₁` arrive at one point and the particles of `H₂` leave it, with the gluing `g s`; `Y₀` is a Cauchy surface of all of them;
(2) if an isometry of the spacetime of `s` into that of `s'` keeps the names of the outgoing particles, or these are told apart by their angles, and if it is the identity near `Y₀`, then `s = s'`. If `H₁` is rigid too, it is enough that it keeps the names of the arriving particles, or that these are told apart by their angles: nothing is asked near `Y₀`. -/
theorem surgery_several_particles {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {p : M} (hA : A.IsParticleStructure) (hG : A.IsGloballyHyperbolicFor C)
    {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData} (hv : A.IsSingLinePointVia p Δ) (hQ : Causal.Flat.minkQ (Γ.pt : 𝕄) < 0)
    {W : Type} [TopologicalSpace W] {A₁ : SingularHSStructure W} {H₁ Z₁ : Set W} (h₁ : IsLightDisc A₁ H₁ Z₁ false) {a a' : W} (ha : a ∈ H₁ ∩ A₁.sing) (ha' : a' ∈ H₁ ∩ A₁.sing) (haa : a' ≠ a) {f : GTilde} (hf : HasHolonomy A₁ Z₁ f) (he : GTilde.IsElliptic f)
    (hfθ : GTilde.angle f = Γ.coneAngle) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ (Z : Set M) (hZ : A.IsCauchySurfaceFor C Z) (N : Type u) (_ : TopologicalSpace N) (AN : SingularKStructure (-1) N) (k : offCones hA hZ p → N) (Y₀ : Set N) (R : W → ℝ≥0 → N) (P₁ : AddCircle Γ.coneAngle ≃ₜ Z₁),
      IsSmoothCauchySurfaceFor A C Z ∧ (∀ z ∈ Z, ¬ C.le ⊤ p z) ∧ (∀ z ∈ Z, C.le ⊤ z p → z ∈ O) ∧ IsExchanged hA hZ p H₁ AN k Y₀ R ∧ IsAngle A₁ Z₁ false Γ.coneAngle P₁ ∧
      ∀ (Y : Type) (_ : TopologicalSpace Y) (A₂ : SingularHSStructure Y) (H₂ Z₂ : Set Y) (ε : ℝ) (f₂ : GTilde), IsLightDisc A₂ H₂ Z₂ true → HasHolonomy A₂ Z₂ f₂ → GTilde.IsElliptic f₂ → GTilde.angle f₂ = Γ.coneAngle → (H₂ ∩ A₂.sing).Nonempty → IsRigid A₂ H₂ → ε ^ 2 = 1 →
        ∃ (P₂ : AddCircle Γ.coneAngle ≃ₜ Z₂) (g : AddCircle Γ.coneAngle → (Z₁ ≃ₜ Z₂)), IsAngle A₂ Z₂ true Γ.coneAngle P₂ ∧ (∀ s x, g s (P₁ x) = P₂ (x + s)) ∧ (∀ h : Z₁ ≃ₜ Z₂, IsProj A₁ A₂ false true h ↔ ∃ s, h = g s) ∧
          (∀ s, ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (F₁ : OpenPartialHomeomorph W S) (F₂ : OpenPartialHomeomorph Y S) (X : Type u) (_ : TopologicalSpace X) (Ax : SingularKStructure (-1) X)
            (e : N → X) (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X), IsScattering AN Y₀ R A₁ A₂ H₁ H₂ (g s) ε B F₁ F₂ Ax e K p₀) ∧
          ∀ (s s' : AddCircle Γ.coneAngle) (S S' : Type) (_ : TopologicalSpace S) (_ : TopologicalSpace S') (B : LiftedSingularHSStructure S) (B' : LiftedSingularHSStructure S') (F₁ : OpenPartialHomeomorph W S) (F₂ : OpenPartialHomeomorph Y S)
            (F₁' : OpenPartialHomeomorph W S') (F₂' : OpenPartialHomeomorph Y S') (X X' : Type u) (_ : TopologicalSpace X) (_ : TopologicalSpace X') (Ax : SingularKStructure (-1) X) (Ax' : SingularKStructure (-1) X')
            (e : N → X) (e' : N → X') (K : OpenPartialHomeomorph (Susp S) X) (K' : OpenPartialHomeomorph (Susp S') X') (p₀ : X) (p₀' : X') (Ψ : X → X'),
            IsScattering AN Y₀ R A₁ A₂ H₁ H₂ (g s) ε B F₁ F₂ Ax e K p₀ → IsScattering AN Y₀ R A₁ A₂ H₁ H₂ (g s') ε B' F₁' F₂' Ax' e' K' p₀' → Ax.IsIsometricEmbedding Ax' Ψ → KeepsNames A₂ H₂ F₂ F₂' K K' Ψ →
            ((∃ O : Set N, IsOpen O ∧ Y₀ ⊆ O ∧ ∀ x ∈ O, Ψ (e x) = e' x) ∨ IsRigid A₁ H₁ ∧ KeepsNames A₁ H₁ F₁ F₁' K K' Ψ) → s = s' := by
  have h0 : 0 < Γ.coneAngle := Γ.coneAngle_pos_of_timelike hQ
  haveI : Fact (0 < Γ.coneAngle) := ⟨h0⟩
  obtain ⟨Z, hZ, N, tN, AN, k, Y₀, R, k1, k2, k3, hEx, hsc⟩ := exists_initial hA hG hv hQ rfl h₁ ha ha' haa hf (Or.inl he) hfθ hO
  obtain ⟨P₁, hP₁⟩ := exists_isAngle h₁ hf (Or.inl he) hfθ
  refine ⟨Z, hZ, N, tN, AN, k, Y₀, R, P₁, k1, k2, k3, hEx, hP₁, fun Y _ A₂ H₂ Z₂ ε f₂ h₂ hf₂ he₂ hθ₂ hne hrig hε => ?_⟩
  obtain ⟨P₂, hP₂⟩ := exists_isAngle h₂ hf₂ (Or.inl he₂) hθ₂
  obtain ⟨g, hg⟩ := exists_gluings h₁ h₂ h0 (hfθ ▸ sin_ne_zero_of_isElliptic he) hP₁ hP₂
  haveI := hEx.t2
  haveI := hEx.countable
  refine ⟨P₂, fun s => (g s).1, hP₂, hg, fun h => ⟨fun hh => ⟨g.symm ⟨h, hh⟩, (congrArg Subtype.val (g.apply_symm_apply ⟨h, hh⟩)).symm⟩, ?_⟩, fun s => hsc Y _ A₂ H₂ Z₂ ε (g s).1 h₂ hne hε (g s).2, ?_⟩
  · rintro ⟨s, rfl⟩; exact (g s).2
  intro s s' S S' _ _ B B' F₁ F₂ F₁' F₂' X X' _ _ Ax Ax' e e' K K' p₀ p₀' Ψ U U' hΨ hn hc
  refine g.injective (Subtype.ext ?_)
  rcases hc with hid | ⟨hr₁, hn₁⟩
  · exact gluing_eq_of_scattering hEx.particles hEx.cauchy h₁ h₂ hε U U' hΨ hid hrig hn
  · exact gluing_eq_of_embedding h₁ h₂ hε hr₁ hrig U U' hΨ hn₁ hn

end Circle

/-! ## 3. Instance: two particles into two -/

section Instance

open GX.InteractionExtension
open GX.EndsProjective (HasHolonomy)
open GX.ScatterGlue

/-- **Two particles of different angles into two particles of the same angles, for every total angle `θ ∈ ]0, 2π[`.** `M = ℝ × ℍ²_θ`, the spacetime of one particle of angle `θ`, and `p = (0, apex)`. There are two arriving particles, of angles `2 β₀ ≠ 2 β₁`, the future disc is the mirror image of the past one, and there is a smooth Cauchy surface `Z` of `M` before `p` whose disc in
the past of `p` is exchanged, once; then, from this one initial surface, a globally hyperbolic spacetime for every `s ∈ ℝ/θℤ`, and for `s ≠ s'` there is no isometry at all of one into the other. -/
theorem instance_two_into_two {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) : haveI : Fact (0 < θ) := ⟨h0⟩
    let A := (HypPlaneCone.selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    let p : ℝ × HypPlaneCone θ := (0, HypPlaneCone.apex)
    ∃ (_ : T2Space (ℝ × HypPlaneCone θ)) (_ : SecondCountableTopology (ℝ × HypPlaneCone θ)) (hA : A.IsParticleStructure) (Z : Set (ℝ × HypPlaneCone θ)) (hZ : A.IsCauchySurfaceFor C Z)
      (W : Type) (_ : TopologicalSpace W) (A₁ : SingularHSStructure W) (H₁ Z₁ : Set W) (q : Fin 2 → W) (β : Fin 2 → ℝ) (N : Type) (_ : TopologicalSpace N) (AN : SingularKStructure (-1) N) (k : offCones hA hZ p → N) (Y₀ : Set N) (R : W → ℝ≥0 → N)
      (g : AddCircle θ → (Z₁ ≃ₜ Z₁)),
      IsSmoothCauchySurfaceFor A C Z ∧ (∀ z ∈ Z, ¬ C.le ⊤ p z) ∧ IsLightDisc A₁ H₁ Z₁ false ∧ Function.Injective q ∧ A₁.sing ∩ H₁ = range q ∧ (∀ i, HasParticle A₁ (q i) (2 * β i)) ∧ β 0 ≠ β 1 ∧ IsExchanged hA hZ p H₁ AN k Y₀ R ∧
      (∀ s, ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (F₁ : OpenPartialHomeomorph W S) (F₂ : OpenPartialHomeomorph W S) (X : Type) (_ : TopologicalSpace X) (Ax : SingularKStructure (-1) X)
        (e : N → X) (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X), IsScattering AN Y₀ R A₁ A₁.neg H₁ H₁ (g s) 1 B F₁ F₂ Ax e K p₀) ∧
      ∀ (s s' : AddCircle θ) (S S' : Type) (_ : TopologicalSpace S) (_ : TopologicalSpace S') (B : LiftedSingularHSStructure S) (B' : LiftedSingularHSStructure S') (F₁ F₂ : OpenPartialHomeomorph W S)
        (F₁' F₂' : OpenPartialHomeomorph W S') (X X' : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace X') (Ax : SingularKStructure (-1) X) (Ax' : SingularKStructure (-1) X')
        (e : N → X) (e' : N → X') (K : OpenPartialHomeomorph (Susp S) X) (K' : OpenPartialHomeomorph (Susp S') X') (p₀ : X) (p₀' : X') (Ψ : X → X'),
        IsScattering AN Y₀ R A₁ A₁.neg H₁ H₁ (g s) 1 B F₁ F₂ Ax e K p₀ → IsScattering AN Y₀ R A₁ A₁.neg H₁ H₁ (g s') 1 B' F₁' F₂' Ax' e' K' p₀' → Ax.IsIsometricEmbedding Ax' Ψ → s = s' := by
  haveI : Fact (0 < θ) := ⟨h0⟩
  intro A C p
  obtain ⟨a1, a2, a3, -, a4, -, -, ⟨L, _, Γ, Δ, a6, a7, a8⟩, -⟩ := GX.SurgeryCorollary.surgery_corollary_smooth_instance θ h0
  have hG : A.IsGloballyHyperbolicFor C := ⟨_, a4.1⟩
  have hπ := Real.pi_pos
  let β : Fin 2 → ℝ := ![(θ / 2 + 3 * Real.pi) / 4, (θ / 2 + 5 * Real.pi) / 6]
  have β0 : β 0 = (θ / 2 + 3 * Real.pi) / 4 := rfl
  have β1 : β 1 = (θ / 2 + 5 * Real.pi) / 6 := rfl
  have hβne : β 0 ≠ β 1 := by rw [β0, β1]; intro h; linarith
  obtain ⟨W, tW, A₁, H, Z₀, v, f, b1, b2, b3, b4, b5, b6, b7, b8⟩ := exists_pair_disc (γ := θ / 2) (by linarith) (β := β) (fun i => by fin_cases i; exacts [by show β 0 < _; rw [β0]; linarith, by show β 1 < _; rw [β1]; linarith]) (by rw [β0, β1]; linarith)
  have hv : ∀ i, v i ∈ H ∩ A₁.sing := fun i => by
    have : v i ∈ A₁.sing ∩ H := b6 ▸ mem_range_self i
    exact ⟨this.2, this.1⟩
  have hf := (isProj_neg (A := A₁) (b := false)).hasHolonomy b1 b1.neg b2
  have hθ : GTilde.angle f = θ := by rw [b4]; ring
  subst a8
  obtain ⟨Z, hZ, N, tN, AN, k, Y₀, R, P₁, c1, c2, -, c4, -, c6⟩ := surgery_several_particles a3 hG a6 a7 b1 (hv 0) (hv 1) (b5.ne (by decide)) b2 b3 hθ univ_mem
  obtain ⟨P₂, g, -, -, -, d1, d2⟩ := c6 W tW A₁.neg H Z₀ 1 f b1.neg hf b3 hθ ⟨v 0, hv 0⟩ b8.neg (one_pow 2)
  -- the particles are told apart by their angles
  have key : ∀ A' : SingularHSStructure W, (∀ x, x ∈ A'.sing → x ∈ A₁.sing) → (∀ i, HasParticle A' (v i) (2 * β i)) → ∀ x ∈ H ∩ A'.sing, ∀ y ∈ H ∩ A'.sing, (∀ α, HasParticle A' x α → HasParticle A' y α) → x = y := by
    intro A' hA' hb x hx y hy hxy
    have hr : ∀ x ∈ H ∩ A'.sing, ∃ i, v i = x := fun x hx => by
      have : x ∈ A₁.sing ∩ H := ⟨hA' _ hx.2, hx.1⟩
      rw [b6] at this; exact this
    obtain ⟨i, rfl⟩ := hr x hx
    obtain ⟨j, rfl⟩ := hr y hy
    obtain ⟨L₁, _, Γ₁, l1, l2, l3⟩ := hxy _ (hb i)
    obtain ⟨L₂, _, Γ₂, m1, m2, m3⟩ := hb j
    have h5 := l1.coneAngle_eq m1 m2
    rw [l3, m3] at h5
    have h6 : β i = β j := by linarith
    congr 1
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h6 hβne
    · exact absurd h6.symm hβne
    · rfl
  refine ⟨a1, a2, a3, Z, hZ, W, tW, A₁, H, Z₀, v, β, N, tN, AN, k, Y₀, R, g, c1, c2, b1, b5, b6, b7, hβne, c4, d1, ?_⟩
  intro s s' S S' _ _ B B' F₁ F₂ F₁' F₂' X X' _ _ Ax Ax' e e' K K' p₀ p₀' Ψ U U' hΨ
  refine d2 s s' S S' _ _ B B' F₁ F₂ F₁' F₂' X X' _ _ Ax Ax' e e' K K' p₀ p₀' Ψ U U' hΨ (Or.inr (key A₁.neg (fun _ h => h) fun i => (b7 i).neg)) (Or.inr ⟨b8, Or.inr (key A₁ (fun _ h => h) b7)⟩)

end Instance

end GX.SurgerySeveral
