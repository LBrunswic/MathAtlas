import GX.BBS.SurgeryExample
import GX.BBS.HSApexDegreeZero
import GX.BBS.SingularLinesTypeOpen
import GX.BBS.LiftExistence
import GX.Lorentz.DSTriangleApex

/-!
# BBS l.1508–1512, « positive » for an HS-surface, an interaction, a singular line: the definition relative to the sign of the space-like and light-like singularities

Target `T-bbs-positive-relative` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N76 § 2, N73 § 2.4). Source `papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`, standard axioms.

* **`bbsdef:hs_surface_interaction_singular_line`** — `colI_v1.tex:1508` — marked under DEC-354, with DEC-217 and DEC-226, as a definition relative to the sign of l.896–921: `GX.SingularHSStructure.IsPositiveRel`,
  `GX.SingularChartStructure.IsPositiveInteractionRel`, `GX.SingularChartStructure.IsPositiveLineRel`. **That sign is certified nowhere in this file.** The author means the attracting one, `GX.SignConvention.gluing` (OQ-179, DEC-388).

> A HS-surface, an interaction or a singular line is *positive* if all space-like and light-like singularities of degree $\geq 2$ therein are positive, and if all time-like singularities have a
> cone angle less that $2\pi$. (l.1509–1511)
>
> In other words, the singularity is positive if and only if for every $x$ in $I^+$ we have $gx \geq x$. (l.915)

## What the definition says when the sign is a parameter

L.1508–1512 define one word for three objects by means of the same word for a fourth, a space-like or light-like singularity of degree `≥ 2`, which l.896–921 define. The sentence uses that word once
and says nothing of it; the line that introduces the definition, l.1505–1506, does: it speaks of the singular lines « having an attracting behavior on lightrays ». That line is not certified here. Its own content is: « all »; « therein »; the bound `2π`; the three objects. That content is the same for the two readings of l.896–921, and it is what is proved here for
every `GX.SignConvention`. So the relative form is the printed definition, for either sign. L.1505–1506, which introduce the definition and are not part of it, say « the ones having an attracting
behavior on lightrays »: that is the first reading below, and it is not certified here. The relative form is not the definition of « positive HS-surface » as the later statements use that word: for that the
convention must be named. The file shows that the choice matters instead of leaving it unseen: on every space-like or light-like singularity of degree `≥ 2` with `g ≠ 1` the two readings are opposite
(`GX.GammaLinkCircle.isPositiveRel_gluing_iff_not_holonomy`), and no surface with such a singularity is positive for both (`GX.SingularHSStructure.isPositiveRel_ne`).

## Main declarations

* **The parameter** `GX.SignConvention`: a property of `(Γ_p, ℓ(p))`-circles, invariant under the isomorphisms of links and the same at `p̄` and `−p̄`. It has many values, a constant one included; the two readings of l.896–921 are: `GX.SignConvention.gluing`,
  `g` the isometry by which one glues (attracting), and `GX.SignConvention.holonomy`, `g` the factor of `δᵏ g` in l.739.
* **One singularity** `GX.GammaLinkCircle.IsPositiveRel P C`; no `P` at a time-like point (`…isPositiveRel_iff_of_timelike`), only `P` at the others of degree `≥ 2` (`…isPositiveRel_iff_of_graded`);
  invariant (`GX.GammaLinkCircle.IsIsoMoved.isPositiveRel_iff`, `GX.GammaLinkCircle.isPositiveRel_antipode_iff`).
* **An HS-surface** `GX.SingularHSStructure.IsPositiveRel P A`. Some link iff every link: `GX.IsSingularHSSurface.isPositiveRel_iff_every` (without the hypothesis on `A`,
  `GX.SingularHSStructure.isPositiveRel_iff_every`). `𝔢(L)` iff `L`: `GX.GammaLinkCircle.DevData.isPositiveRel_iff`.
* **A singular line** `GX.SingularChartStructure.IsPositiveLineRel P A ℓ`, in any singular κ-structure. One link of one point decides: `GX.SingularChartStructure.IsSingularLine.isPositiveLineRel_iff`;
  iff `Σ_x = 𝔢(L)` is: `…isPositiveLineRel_iff_link`; some link iff every link: `…isPositiveLineRel_iff_every`.
* **An interaction** `GX.SingularChartStructure.IsPositiveInteractionRel P A x`. Iff its HS-surface is, whichever is taken: `GX.SingularChartStructure.IsInteraction.isPositiveInteractionRel_iff`;
  iff the singular lines that end at `x` are: `GX.IsSingularKSpacetime.isPositiveInteractionRel_iff_lines`.
* **The two values**: `IsPositiveGlue` and `IsPositive`, on circles (`GX.GammaLinkCircle.isPositiveRel_gluing_iff`, `….isPositiveRel_holonomy_iff`), on surfaces
  (`GX.SingularHSStructure.isPositiveRel_values`), on lines (`GX.SingularChartStructure.isPositiveLineRel_values`), on interactions (`….IsInteraction.isPositiveInteractionRel_values`).
* **Instances**, every `κ`: `GX.exists_isPositiveLineRel_and_not`, at every `p ∈ dS²` a line and its surface `𝔢(L)` positive for the first reading only, and one for the second only;
  `GX.exists_isPositiveInteractionRel_and_not`, an interaction of a black hole, a white hole and a tachyon, positive for the first reading only.

## Hypothesis checklist

| BBS | here |
|---|---|
| « A HS-surface » (l.1509) | ✓ any `GX.SingularHSStructure`; « some link iff every link » on every `GX.IsSingularHSSurface` |
| « an interaction » | ✓ `IsInteraction` (l.974), through `Σ_x`: a germ of isomorphism at `x` onto the vertex of `e(Σ)`; every choice of `Σ` gives the same answer |
| « a singular line » | ✓ `IsSingularLine` (l.971–973), through the circle of its points (l.983–984); one point, one link decide |
| « therein » | ✓ the points of `𝒮` for a surface; the points of the line; for an interaction the singularities of `Σ_x`, equivalently the lines that end at `x` |
| « space-like and light-like […] of degree `≥ 2` » | ✓ `0 ≤ Q(p)` and `2 ≤ linkType.degree` |
| « are positive » | ⚠ the parameter `P`; both readings of l.896–921 are values of it; the paper's is the first (the author, OQ-179, DEC-388) |
| « cone angle less that `2π` » | ✓ `coneAngle` (DEC-217) |
| « singularities » | ⚠ a regular circle is not one (DEC-226 (a)), here for every kind of point; for both readings a regular circle is positive anyway |

## SCOPE (disclosed)

* **(a)** Nothing here says which value of `P` is the word of l.896–921, nor that the space-like and the light-like clause are read with the same `g`: a convention that differs on the two is a
  `GX.SignConvention` too. The degree `k` is the same for both readings: only the factor `g` is inverted (`GX.BBS.HolonomyBridge`, SCOPE (a)).
* **(b)** At a trivial `Γ_p`-holonomy and degree `≥ 4` both values are positive (l.915 with equality), while l.908–913 call such a circle neither positive nor negative (`GX.BBS.HSPositive`,
  SCOPE (c)); a convention that calls it not positive is again a value of `P`.
* **(c)** The invariance asked of `P` is used only in the theorems (some link iff every link, `𝔢(L)` iff `L`, one point of a line, the lines at an interaction); the
  definitions do not use it.
* **(d)** The instance for interactions is given for one direction; for lines and surfaces both are.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology Real NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The parameter: a sign for the space-like and light-like singularities -/

/-- **A sign convention**: the word « positive » of l.896–921 for the space-like and light-like singularities of degree `≥ 2`, as a parameter: a property of `(Γ_p, ℓ(p))`-circles which
does not change under the isomorphisms of links (through a move `B ∈ SO₀(1,2)`, `GX.GammaLinkCircle.IsIsoMoved`) and is the same at `p̄` and at `−p̄` (`GX.GammaLinkCircle.antipode`). Only its values on
space-like and light-like circles of degree `≥ 2` are used below. It contains no choice between the readings of l.896–921, and not every value is a reading of them: the constant properties are values too. -/
structure SignConvention where
  /-- the circle is « positive » -/
  pos : ∀ {L : Type} [TopologicalSpace L], GammaLinkCircle L → Prop
  /-- isomorphic links have the same sign -/
  moved : ∀ {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L} {C' : GammaLinkCircle L'}, C.IsIsoMoved C' → pos C → pos C'
  /-- the two apices of `𝔢(L)` have the same sign -/
  antipode : ∀ {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}, pos C.antipode ↔ pos C

namespace SignConvention

/-- An isomorphism of links through a move is an HS-isomorphism of the germs at the apices. -/
private theorem exists_isIso_north {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L} {C' : GammaLinkCircle L'} (h : C.IsIsoMoved C') :
    haveI := C.nonempty
    ∃ (Δ : C.DevData) (Δ' : C'.DevData) (φ : OpenPartialHomeomorph (BiSusp L) (BiSusp L')), BiSusp.north L ∈ φ.source ∧ Δ.suspStructure.IsIso Δ'.suspStructure φ ∧ BiSusp.ht (φ (BiSusp.north L)) = 0 := by
  haveI := C.nonempty
  haveI := C'.nonempty
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨Δ'⟩ := C'.nonempty_devData
  obtain ⟨φ, hN, h0, hφ⟩ := Δ.germIso_north_of_isIsoMoved Δ' h
  exact ⟨Δ, Δ', φ, hN, hφ, by rw [h0]; rfl⟩

/-- **The first reading of l.896–921**: `g` is the isometry by which one glues, so that positive means attracting (l.1249, l.1476). It is `GX.GammaLinkCircle.IsPositiveGlue`. -/
def gluing : SignConvention where
  pos C := C.IsPositiveGlue
  moved {_ _ _ _ C C'} h hC := by
    haveI := C.nonempty
    haveI := C'.nonempty
    obtain ⟨Δ, Δ', φ, hN, hφ, h0⟩ := exists_isIso_north h
    exact Δ.isPositiveGlue_of_isIso_north Δ' hN hφ h0 hC
  antipode := GammaLinkCircle.isPositiveGlue_antipode_iff

/-- **The second reading of l.896–921**: `g` is the factor of the lifted holonomy `δᵏ g` of l.739, and positive is `g x ≥ x`. It is `GX.GammaLinkCircle.IsPositive`. -/
def holonomy : SignConvention where
  pos C := C.IsPositive
  moved {_ _ _ _ C C'} h hC := by
    haveI := C.nonempty
    haveI := C'.nonempty
    obtain ⟨Δ, Δ', φ, hN, hφ, h0⟩ := exists_isIso_north h
    exact Δ.isPositive_of_isIso_north Δ' hN hφ h0 hC
  antipode := GammaLinkCircle.isPositive_antipode_iff

end SignConvention

/-! ## 2. Positive circles -/

section Circle

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L} {C' : GammaLinkCircle L'} {P : SignConvention}

/-- **A `P`-positive singularity** (l.1510–1511, one singularity, read on its circle; a regular circle is no singularity, DEC-226 (a)): if it is time-like, its cone angle is less than `2π`; if it is
space-like or light-like of degree `≥ 2`, it is positive for `P`. -/
structure GammaLinkCircle.IsPositiveRel (P : SignConvention) (C : GammaLinkCircle L) : Prop where
  /-- « all time-like singularities have a cone angle less that `2π` » -/
  timelike : Causal.Flat.minkQ (C.pt : 𝕄) < 0 → ¬ C.IsRegular → C.coneAngle < 2 * π
  /-- « all space-like and light-like singularities of degree `≥ 2` […] are positive » -/
  graded : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄) → ¬ C.IsRegular → 2 ≤ C.linkType.degree → P.pos C

/-- At a time-like point the type is `timelike b a`, `a` the cone angle. -/
theorem GammaLinkCircle.exists_linkType_timelike (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) : ∃ b, C.linkType = .timelike b C.coneAngle := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
  have hr : ∃ b, HS.region C.pt = hypPiece b := by
    unfold HS.region
    rw [if_neg (not_lt.2 hp.le), if_pos hp]
    split_ifs
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  obtain ⟨b, hb⟩ := hr
  exact ⟨b, GammaLinkCircle.hasType_iff.1 ⟨θ, hθ, E, D, f, h, hb, (GammaLinkCircle.coneAngle_eq hθ h).symm⟩⟩

/-- A non-time-like point is in none of `ℍ²±`. -/
theorem HS.region_ne_of_nonneg {p : HS 2} (hp : 0 ≤ Causal.Flat.minkQ (p : 𝕄)) : HS.region p ≠ .hypPlus ∧ HS.region p ≠ .hypMinus := by
  exact ⟨fun h => not_lt.2 hp (minkQ_lt_zero_of_mem_hypPiece (b := true) (HS.mem_piece_iff_region.2 h)), fun h => not_lt.2 hp (minkQ_lt_zero_of_mem_hypPiece (b := false) (HS.mem_piece_iff_region.2 h))⟩

/-- **Regular iff of type `trivialHolonomy 2`**, at a space-like or light-like point. -/
theorem GammaLinkCircle.isRegular_iff_linkType (hp : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄)) : C.IsRegular ↔ C.linkType = .trivialHolonomy 2 := by
  obtain ⟨h1, h2⟩ := HS.region_ne_of_nonneg hp
  constructor
  · intro hr
    obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
    obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
    exact GammaLinkCircle.hasType_iff.1 ⟨θ, hθ, E, D, f, h, h1, h2, hr.eq_delta_sq hθ h⟩
  · intro h
    obtain ⟨θ, hθ, E, D, f, h, -, -, hf⟩ := GammaLinkCircle.hasType_iff.2 h
    have hf' : f = GTilde.delta ^ 2 := hf
    exact (hf' ▸ h).isRegular_of_eq_delta_sq

/-- Two circles whose types agree up to the antipode, at points of the same sign of `Q`, with the same `P`: `P`-positive together. -/
theorem GammaLinkCircle.IsPositiveRel.of_linkType (hq : Causal.Flat.minkQ (C'.pt : 𝕄) < 0 ↔ Causal.Flat.minkQ (C.pt : 𝕄) < 0)
    (ht : C'.linkType = C.linkType ∨ C'.linkType = C.linkType.antipode) (hP : P.pos C → P.pos C') (hC : C.IsPositiveRel P) : C'.IsPositiveRel P := by
  refine ⟨fun hp hr => ?_, fun hp hr hd => ?_⟩
  · have hp0 := hq.1 hp
    obtain ⟨b, hb⟩ := C.exists_linkType_timelike hp0
    obtain ⟨b', hb'⟩ := C'.exists_linkType_timelike hp
    have hc : C'.coneAngle = C.coneAngle := by
      rw [hb, hb'] at ht
      rcases ht with h | h <;> simp only [LinkType.antipode, LinkType.timelike.injEq] at h <;> exact h.2
    rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hp, hc, ← GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hp0] at hr
    rw [hc]
    exact hC.timelike hp0 hr
  · have hp0 : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄) := not_lt.1 fun h => not_lt.2 hp (hq.2 h)
    refine hP (hC.graded hp0 (fun h => hr ?_) ?_)
    · rw [GammaLinkCircle.isRegular_iff_linkType hp0] at h
      rw [GammaLinkCircle.isRegular_iff_linkType hp]
      rcases ht with e | e <;> rw [e, h]
      rfl
    · rcases ht with e | e <;> rw [e] at hd
      · exact hd
      · rwa [LinkType.degree_antipode] at hd

/-- **`P`-positivity is invariant under the isomorphisms of links.** -/
theorem GammaLinkCircle.IsIsoMoved.isPositiveRel_iff (h : C.IsIsoMoved C') : C'.IsPositiveRel P ↔ C.IsPositiveRel P := by
  have key : ∀ {K K' : Type} [TopologicalSpace K] [TopologicalSpace K'] {D : GammaLinkCircle K} {D' : GammaLinkCircle K'}, D.IsIsoMoved D' → D.IsPositiveRel P → D'.IsPositiveRel P := by
    intro K K' _ _ D D' h hD
    refine hD.of_linkType ?_ (Or.inl h.linkType_eq) (P.moved h)
    obtain ⟨B, hB, -⟩ := h
    rw [← hB]
    exact PositiveEvery.minkQ_smul_lt_zero_iff B D.pt
  exact ⟨key h.symm, key h⟩

/-- **`P`-positivity is the same at the two apices of `𝔢(L)`.** -/
theorem GammaLinkCircle.isPositiveRel_antipode_iff : C.antipode.IsPositiveRel P ↔ C.IsPositiveRel P := by
  refine ⟨fun h => h.of_linkType (by rw [C.minkQ_antipode_pt]) (Or.inr ?_) P.antipode.1, fun h => h.of_linkType (by rw [C.minkQ_antipode_pt]) (Or.inr C.linkType_antipode) P.antipode.2⟩
  rw [C.linkType_antipode, LinkType.antipode_antipode]

/-- A regular circle is `P`-positive, for every `P`: it is no singularity. -/
theorem GammaLinkCircle.IsRegular.isPositiveRel (h : C.IsRegular) : C.IsPositiveRel P := ⟨fun _ hr => absurd h hr, fun _ hr => absurd h hr⟩

/-- **At a time-like point no convention enters**: `P`-positive iff the cone angle is less than `2π`. -/
theorem GammaLinkCircle.isPositiveRel_iff_of_timelike (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (hr : ¬ C.IsRegular) : C.IsPositiveRel P ↔ C.coneAngle < 2 * π :=
  ⟨fun h => h.timelike hp hr, fun h => ⟨fun _ _ => h, fun h0 => absurd h0 (not_le.2 hp)⟩⟩

/-- **At a space-like or light-like singularity of degree `≥ 2` the convention is all**: `P`-positive iff positive for `P`. -/
theorem GammaLinkCircle.isPositiveRel_iff_of_graded (hp : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄)) (hr : ¬ C.IsRegular) (hd : 2 ≤ C.linkType.degree) : C.IsPositiveRel P ↔ P.pos C :=
  ⟨fun h => h.graded hp hr hd, fun h => ⟨fun h0 => absurd h0 (not_lt.2 hp), fun _ _ _ => h⟩⟩

private theorem two_le_degree (hp : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄)) {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent C.pt θ) {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde} (h : C.IsLiftedDev θ E D f)
    {k : ℤ} {g : GTilde} (hg : ∃ x, g x = x) (hfg : f = GTilde.delta ^ k * g) (hk : 2 ≤ k) : 2 ≤ C.linkType.degree := by
  rw [h.linkType_degree hθ (by omega) hg hfg (HS.region_ne_of_nonneg hp)]
  exact hk

/-- **The value at the first reading is `IsPositiveGlue`.** -/
theorem GammaLinkCircle.isPositiveRel_gluing_iff : C.IsPositiveRel .gluing ↔ C.IsPositiveGlue := by
  refine ⟨fun h => ?_, fun h => ⟨h.timelike, fun _ _ _ => h⟩⟩
  by_cases hr : C.IsRegular
  · exact hr.isPositiveGlue
  · exact ⟨h.timelike,
      fun hp θ hθ E D f hf k g hg hfg hk => (h.graded (le_of_lt hp) hr (two_le_degree (le_of_lt hp) hθ hf hg hfg hk)).spacelike hp θ hθ E D f hf k g hg hfg hk,
      fun hp θ hθ E D f hf k g hg hfg hk => (h.graded hp.ge hr (two_le_degree hp.ge hθ hf hg hfg hk)).lightlike hp θ hθ E D f hf k g hg hfg hk⟩

/-- **The value at the second reading is `IsPositive`.** -/
theorem GammaLinkCircle.isPositiveRel_holonomy_iff : C.IsPositiveRel .holonomy ↔ C.IsPositive := by
  refine ⟨fun h => ?_, fun h => ⟨h.timelike, fun _ _ _ => h⟩⟩
  by_cases hr : C.IsRegular
  · exact hr.isPositive
  · exact ⟨h.timelike,
      fun hp θ hθ E D f hf k g hg hfg hk => (h.graded (le_of_lt hp) hr (two_le_degree (le_of_lt hp) hθ hf hg hfg hk)).spacelike hp θ hθ E D f hf k g hg hfg hk,
      fun hp θ hθ E D f hf k g hg hfg hk => (h.graded hp.ge hr (two_le_degree hp.ge hθ hf hg hfg hk)).lightlike hp θ hθ E D f hf k g hg hfg hk⟩

/-- **The two readings are opposite at every such singularity with `g ≠ 1`**: at a space-like or light-like circle of degree `≥ 2` whose `Γ_p`-holonomy is not trivial, positive for the one iff
not positive for the other. -/
theorem GammaLinkCircle.isPositiveRel_gluing_iff_not_holonomy (hd : 2 ≤ C.linkType.degree) (ht : ∀ k, C.linkType ≠ .trivialHolonomy k) : C.IsPositiveRel .gluing ↔ ¬ C.IsPositiveRel .holonomy := by
  rw [GammaLinkCircle.isPositiveRel_gluing_iff, GammaLinkCircle.isPositiveRel_holonomy_iff]
  have h := C.hasType_linkType
  generalize C.linkType = t at h hd ht
  rcases t with ⟨b, a⟩ | _ | _ | _ | b | b | ⟨_ | _, k⟩ | ⟨b, _ | _, k⟩ | k
  iterate 6 exact absurd hd (by simp [LinkType.degree])
  · exact iff_of_true h.isSpacelikeNegative.isPositiveGlue h.isSpacelikeNegative.not_isPositive
  · exact iff_of_false h.isSpacelikePositive.not_isPositiveGlue (not_not.2 h.isSpacelikePositive.isPositive)
  · have hG := h.isLightlikeNegative.isPositiveGlue
    obtain ⟨hp, θ, hθ, E, D, f, k', g, hf, hk, hg, hpar, hfg, -⟩ := h.isLightlikeNegative
    exact GammaLinkCircle.isPositiveGlue_iff_not_isPositive_of_null hp hθ hf hk hg hpar hfg
  · exact iff_of_false h.isLightlikePositive.not_isPositiveGlue (not_not.2 h.isLightlikePositive.isPositive)
  · exact absurd rfl (ht k)

/-- **Elsewhere they agree**: at a time-like point, in degree `< 2`, and at a trivial `Γ_p`-holonomy. -/
theorem GammaLinkCircle.isPositiveRel_gluing_iff_holonomy (h : C.linkType.degree < 2 ∨ ∃ k, C.linkType = .trivialHolonomy k) : C.IsPositiveRel .gluing ↔ C.IsPositiveRel .holonomy := by
  rcases h with h | ⟨k, h⟩
  · exact ⟨fun hC => ⟨hC.timelike, fun _ _ hd => absurd hd (not_le.2 h)⟩, fun hC => ⟨hC.timelike, fun _ _ hd => absurd hd (not_le.2 h)⟩⟩
  · obtain ⟨θ, hθ, E, D, f, hf, h1, h2, hk⟩ := GammaLinkCircle.hasType_iff.2 h
    have key : ∀ {θ' : TpHS C.pt ≃ₗ[ℝ] ℂ} {E' : ℝ → L} {D' : ℝ → ℝ} {f' g' : GTilde} {k' : ℤ}, IsOrientedTangent C.pt θ' → C.IsLiftedDev θ' E' D' f' → (∃ x, g' x = x) → f' = GTilde.delta ^ k' * g' → g' = 1 := by
      intro θ' E' D' f' g' k' hθ' hf' hg' hfg'
      have hp := (GammaLinkCircle.hasType_iff.2 h).pairType hθ' hf'
      exact (factor_eq hg' ⟨0, GTilde.one_apply 0⟩ hfg' (by rw [hp.2.2, mul_one])).2
    rw [GammaLinkCircle.isPositiveRel_gluing_iff, GammaLinkCircle.isPositiveRel_holonomy_iff]
    refine ⟨fun hC => ⟨hC.timelike, fun _ θ' hθ' E' D' f' hf' k' g' hg' hfg' _ s _ => ?_, fun _ θ' hθ' E' D' f' hf' k' g' hg' hfg' _ x => ?_⟩,
      fun hC => ⟨hC.timelike, fun _ θ' hθ' E' D' f' hf' k' g' hg' hfg' _ s _ => ?_, fun _ θ' hθ' E' D' f' hf' k' g' hg' hfg' _ x => ?_⟩⟩ <;>
      (obtain rfl := key hθ' hf' hg' hfg'; simp)

end Circle

/-! ## 3. Positive singular HS-surfaces -/

section Surface

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {P : SignConvention} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **A `P`-positive HS-surface** (l.1508–1512): every singularity of `Σ` is `P`-positive, read on a link at `p̄`. -/
def SingularHSStructure.IsPositiveRel (P : SignConvention) (A : SingularHSStructure M) : Prop :=
  ∀ x ∈ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧ C.IsPositiveRel P

/-- The same, read on every link at `p̄` of every singular point. -/
def SingularHSStructure.IsPositiveRelEvery (P : SignConvention) (A : SingularHSStructure M) : Prop :=
  ∀ x ∈ A.sing, ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C → C.IsPositiveRel P

/-- **« Some link » and « every link » agree**, for every `P`. -/
theorem SingularHSStructure.isPositiveRel_iff_every : A.IsPositiveRel P ↔ A.IsPositiveRelEvery P ∧ A.HasApexLinks := by
  constructor
  · refine fun h => ⟨fun x hx L _ C hC => ?_, fun x hx => ?_⟩
    · obtain ⟨L₁, _, C₁, h₁, hP⟩ := h x hx
      exact (h₁.isIsoMoved hC).isPositiveRel_iff.2 hP
    · obtain ⟨L₁, _, C₁, h₁, -⟩ := h x hx
      exact ⟨L₁, _, C₁, h₁⟩
  · rintro ⟨h, hL⟩ x hx
    obtain ⟨L, _, C, hC⟩ := hL x hx
    exact ⟨L, _, C, hC, h x hx L _ C hC⟩

/-- On a singular HS-surface every singular point has a link at `p̄`, so « some link » and « every link » agree without more. -/
theorem IsSingularHSSurface.isPositiveRel_iff_every (hA : IsSingularHSSurface M A) : A.IsPositiveRel P ↔ A.IsPositiveRelEvery P := by
  exact SingularHSStructure.isPositiveRel_iff_every.trans (and_iff_left hA.hasApexLinks)

/-- A regular HS-surface is `P`-positive. -/
theorem SingularHSStructure.isPositiveRel_ofHSSurface (M : Type*) [TopologicalSpace M] [ChartedSpace (HS 2) M] [IsHSSurface M] : (SingularHSStructure.ofHSSurface M).IsPositiveRel P :=
  fun x hx => absurd hx (notMem_empty x)

/-- **`𝔢(L)` is `P`-positive iff `L` is**: both apices. -/
theorem GammaLinkCircle.DevData.isPositiveRel_iff (Δ : C.DevData) : Δ.suspStructure.IsPositiveRel P ↔ C.IsPositiveRel P := by
  haveI := C.nonempty
  constructor
  · exact fun h => (SingularHSStructure.isPositiveRel_iff_every.1 h).1 _ (Or.inl rfl) L _ C Δ.isApexLink_north
  · rintro h x (hx | hx)
    · obtain rfl := BiSusp.eq_north_of_ht hx
      exact ⟨L, _, C, Δ.isApexLink_north, h⟩
    · obtain rfl := BiSusp.eq_south_of_ht hx
      exact ⟨L, _, C.antipode, Δ.isApexLink_south, GammaLinkCircle.isPositiveRel_antipode_iff.2 h⟩

/-- **The values on surfaces**: `IsPositiveGlue` at the first reading, `IsPositive` at the second. -/
theorem SingularHSStructure.isPositiveRel_values : (A.IsPositiveRel .gluing ↔ A.IsPositiveGlue) ∧ (A.IsPositiveRel .holonomy ↔ A.IsPositive) := by
  simp only [SingularHSStructure.IsPositiveRel, SingularHSStructure.IsPositiveGlue, SingularHSStructure.IsPositiveGlueAt, SingularHSStructure.IsPositive, SingularHSStructure.IsPositiveAt,
    GammaLinkCircle.isPositiveRel_gluing_iff, GammaLinkCircle.isPositiveRel_holonomy_iff, and_self]

/-- **The question of the sign is not hidden**: no surface with a space-like or light-like singularity of degree `≥ 2` and non-trivial holonomy is positive for both readings. -/
theorem SingularHSStructure.isPositiveRel_ne {x : M} (hC : A.IsApexLink x C) (hx : x ∈ A.sing) (hd : 2 ≤ C.linkType.degree) (ht : ∀ k, C.linkType ≠ .trivialHolonomy k) :
    ¬ (A.IsPositiveRel .gluing ∧ A.IsPositiveRel .holonomy) := fun ⟨h, h'⟩ =>
  (GammaLinkCircle.isPositiveRel_gluing_iff_not_holonomy hd ht).1 ((SingularHSStructure.isPositiveRel_iff_every.1 h).1 x hx L _ C hC) ((SingularHSStructure.isPositiveRel_iff_every.1 h').1 x hx L _ C hC)

/-- On a surface with no such singularity the two readings agree. -/
theorem SingularHSStructure.isPositiveRel_agree (hA : ∀ x ∈ A.sing, ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C → C.linkType.degree < 2 ∨ ∃ k, C.linkType = .trivialHolonomy k) :
    A.IsPositiveRel .gluing ↔ A.IsPositiveRel .holonomy := by
  constructor <;> intro h x hx <;> obtain ⟨L, _, C, hC, hP⟩ := h x hx
  · exact ⟨L, _, C, hC, (GammaLinkCircle.isPositiveRel_gluing_iff_holonomy (hA x hx L _ C hC)).1 hP⟩
  · exact ⟨L, _, C, hC, (GammaLinkCircle.isPositiveRel_gluing_iff_holonomy (hA x hx L _ C hC)).2 hP⟩

end Surface

/-! ## 4. Positive singular lines -/

section Line

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M} {x : M} {ℓ : Set M} {P : SignConvention}
  {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L} {C' : GammaLinkCircle L'} {Δ : C.DevData} {Δ' : C'.DevData}

/-- **Two links `𝔢(L)`, `𝔢(L′)` of one point of a singular line are `P`-positive together.** -/
theorem SingularChartStructure.IsSingLinePointVia.isPositiveRel_iff (h : A.IsSingLinePointVia x Δ) (h' : A.IsSingLinePointVia x Δ') : C'.IsPositiveRel P ↔ C.IsPositiveRel P := by
  obtain ⟨ψ, x₀, hx₀, hO, hO', hψ⟩ := h.exists_vertex_germ h'
  rcases GammaLinkCircle.DevData.isIsoMoved_or_antipode_of_vertex_all κ Δ Δ' hx₀ hO hO' hψ with e | e
  · exact e.isPositiveRel_iff
  · rw [← e.isPositiveRel_iff, GammaLinkCircle.isPositiveRel_antipode_iff]

/-- **A `P`-positive singular line** (l.1508–1512; the type of a line is that of the circle of each of its points, l.983–984): a singular line, every point of which has a link `𝔢(L)` with `L`
`P`-positive. -/
def SingularChartStructure.IsPositiveLineRel (P : SignConvention) (A : SingularKStructure κ M) (ℓ : Set M) : Prop :=
  A.IsSingularLine ℓ ∧ ∀ x ∈ ℓ, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia x Δ ∧ C.IsPositiveRel P

/-- **One link of one point decides**: a singular line is `P`-positive iff `L` is, `𝔢(L)` any link of any of its points. -/
theorem SingularChartStructure.IsSingularLine.isPositiveLineRel_iff (hℓ : A.IsSingularLine ℓ) (hx : x ∈ ℓ) (h : A.IsSingLinePointVia x Δ) : A.IsPositiveLineRel P ℓ ↔ C.IsPositiveRel P := by
  constructor
  · rintro ⟨-, hP⟩
    obtain ⟨L₁, _, C₁, Δ₁, h₁, hC₁⟩ := hP x hx
    exact (h₁.isPositiveRel_iff h).2 hC₁
  · refine fun hC => ⟨hℓ, fun y hy => ?_⟩
    have := hℓ.const_of_unique (α := Prop) (fun z c => ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia z Δ ∧ (C.IsPositiveRel P ↔ c)) ?_ ?_ ?_ hx hy
      (t := True) ⟨L, _, C, Δ, h, iff_true_intro hC⟩
    · obtain ⟨L₁, _, C₁, Δ₁, h₁, hC₁⟩ := this
      exact ⟨L₁, _, C₁, Δ₁, h₁, hC₁.2 trivial⟩
    · rintro z c ⟨L₁, _, C₁, Δ₁, h₁, hC₁⟩
      filter_upwards [h₁.eventually] with w hw hws
      exact ⟨L₁, _, C₁, Δ₁, hw hws, hC₁⟩
    · intro z hz
      obtain ⟨-, L₁, _, C₁, Δ₁, h₁⟩ := hℓ.2.2 z hz
      exact ⟨_, L₁, _, C₁, Δ₁, h₁, Iff.rfl⟩
    · rintro z - c c' ⟨L₁, _, C₁, Δ₁, h₁, hC₁⟩ ⟨L₂, _, C₂, Δ₂, h₂, hC₂⟩
      exact propext (hC₁.symm.trans ((h₂.isPositiveRel_iff h₁).trans hC₂))

/-- **A singular line is `P`-positive iff the HS-surface `Σ_x = 𝔢(L)` of any of its points is.** -/
theorem SingularChartStructure.IsSingularLine.isPositiveLineRel_iff_link (hℓ : A.IsSingularLine ℓ) (hx : x ∈ ℓ) (h : A.IsSingLinePointVia x Δ) :
    A.IsPositiveLineRel P ℓ ↔ Δ.suspStructure.IsPositiveRel P := by
  rw [hℓ.isPositiveLineRel_iff hx h, Δ.isPositiveRel_iff]

/-- « Some link » and « every link » agree on a singular line. -/
theorem SingularChartStructure.IsSingularLine.isPositiveLineRel_iff_every (hℓ : A.IsSingularLine ℓ) :
    A.IsPositiveLineRel P ℓ ↔ ∀ x ∈ ℓ, ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia x Δ → C.IsPositiveRel P := by
  refine ⟨fun h x hx L _ C Δ hv => (hℓ.isPositiveLineRel_iff hx hv).1 h, fun h => ⟨hℓ, fun x hx => ?_⟩⟩
  obtain ⟨-, L, _, C, Δ, hv⟩ := hℓ.2.2 x hx
  exact ⟨L, _, C, Δ, hv, h x hx L _ C Δ hv⟩

/-- **The values on lines**: every point has a link `𝔢(L)` with `L.IsPositiveGlue`, respectively `L.IsPositive`. -/
theorem SingularChartStructure.isPositiveLineRel_values :
    (A.IsPositiveLineRel .gluing ℓ ↔ A.IsSingularLine ℓ ∧ ∀ x ∈ ℓ, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia x Δ ∧ C.IsPositiveGlue) ∧
    (A.IsPositiveLineRel .holonomy ℓ ↔ A.IsSingularLine ℓ ∧ ∀ x ∈ ℓ, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia x Δ ∧ C.IsPositive) := by
  simp only [SingularChartStructure.IsPositiveLineRel, GammaLinkCircle.isPositiveRel_gluing_iff, GammaLinkCircle.isPositiveRel_holonomy_iff, and_self]

/-- The question is not hidden on lines either: a singular line of degree `≥ 2`, not time-like, of non-trivial holonomy, is positive for exactly one of the two readings. -/
theorem SingularChartStructure.IsSingularLine.isPositiveLineRel_gluing_iff_not_holonomy (hℓ : A.IsSingularLine ℓ) (hx : x ∈ ℓ) (h : A.IsSingLinePointVia x Δ) (hd : 2 ≤ C.linkType.degree)
    (ht : ∀ k, C.linkType ≠ .trivialHolonomy k) : A.IsPositiveLineRel .gluing ℓ ↔ ¬ A.IsPositiveLineRel .holonomy ℓ := by
  rw [hℓ.isPositiveLineRel_iff hx h, hℓ.isPositiveLineRel_iff hx h, GammaLinkCircle.isPositiveRel_gluing_iff_not_holonomy hd ht]

end Line

/-! ## 5. Positive interactions -/

section Interaction

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M} {x : M} {P : SignConvention} {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S}

/-- `Σ` **is the HS-surface of `x`** (l.971–981, l.987): an isomorphism of a neighbourhood of `x` onto an open neighbourhood of the vertex of `e(Σ)`, `x` sent to the vertex. -/
def SingularChartStructure.IsLinkSurface (A : SingularKStructure κ M) (x : M) (B : LiftedSingularHSStructure S) : Prop :=
  IsLiftedSingularHSSurface S B ∧ ∃ φ : OpenPartialHomeomorph M (Susp S), x ∈ φ.source ∧ φ x ∈ (Susp.O : Set (Susp S)) ∧ A.IsIso (B.kSuspStructure κ) φ

/-- **A `P`-positive interaction** (l.1508–1512): an interaction whose HS-surface `Σ_x` is `P`-positive. -/
def SingularChartStructure.IsPositiveInteractionRel (P : SignConvention) (A : SingularKStructure κ M) (x : M) : Prop :=
  A.IsInteraction x ∧ ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S), A.IsLinkSurface x B ∧ B.toSingular.IsPositiveRel P

/-- An interaction of a singular κ-spacetime has an HS-surface. -/
theorem IsSingularKSpacetime.exists_isLinkSurface (hM : IsSingularKSpacetime κ M A) (hx : A.IsInteraction x) :
    ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S), A.IsLinkSurface x B := by
  obtain ⟨S, _, B, hB, φ, hxφ, hφ⟩ := hM.2 x hx.1
  exact ⟨S, _, B, hB, φ, hxφ, hx.map_mem_O hB hφ hxφ, hφ⟩

/-- **The HS-surface of `x` is `P`-positive iff the singular lines that end at `x` are**: iff, near `x`, every singular point `y ≠ x` is a point of a singular line with a `P`-positive link. -/
theorem SingularChartStructure.IsLinkSurface.isPositiveRel_iff (hB : A.IsLinkSurface x B) :
    B.toSingular.IsPositiveRel P ↔ ∀ᶠ y in 𝓝 x, y ∈ A.sing → y ≠ x → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia y Δ ∧ C.IsPositiveRel P := by
  obtain ⟨hB, φ, hxφ, hO, hφ⟩ := hB
  constructor
  · intro h
    filter_upwards [φ.open_source.mem_nhds hxφ] with y hy hys hne
    have hyO : φ y ∉ (Susp.O : Set (Susp S)) := fun h0 => hne (φ.injOn hy hxφ (Susp.eq_of_mem_O h0 hO))
    obtain ⟨σ, r, hσ, hr, hz, -⟩ := B.isSingLinePoint_of_notMem_O κ hB ((hφ.1 y hy).2 hys) hyO
    obtain ⟨L, _, C, Δ, hC, hv⟩ := BigBangFuture.exists_ray_link hB κ hσ
    refine ⟨L, _, C, Δ, hφ.isSingLinePointVia_of hy (hv _ ?_), (SingularHSStructure.isPositiveRel_iff_every.1 h).1 σ hσ L _ C hC⟩
    rw [hz]
    exact ⟨(σ, r), ⟨rfl, hr⟩, rfl⟩
  · intro h σ hσ
    obtain ⟨L, _, C, Δ, hC, hv⟩ := BigBangFuture.exists_ray_link hB κ hσ
    refine ⟨L, _, C, hC, ?_⟩
    -- a point of the ray over `σ`, near the vertex
    have hγ : Continuous fun r : ℝ≥0 => Susp.mk (σ, r) := Susp.continuous_mk.comp (continuous_const.prodMk continuous_id)
    have h0 : Susp.mk (σ, (0 : ℝ≥0)) = φ x := Susp.eq_of_mem_O (Susp.mk_mem_O.2 rfl) hO
    have hs : φ.symm (Susp.mk (σ, 0)) = x := by rw [h0, φ.left_inv hxφ]
    have ht : Susp.mk (σ, (0 : ℝ≥0)) ∈ φ.target := by rw [h0]; exact φ.map_source hxφ
    have hc : ContinuousAt (fun r : ℝ≥0 => φ.symm (Susp.mk (σ, r))) 0 :=
      ContinuousAt.comp (f := fun r : ℝ≥0 => Susp.mk (σ, r)) (φ.continuousAt_symm ht) hγ.continuousAt
    have h' := hc.eventually (p := fun y => y ∈ A.sing → y ≠ x → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia y Δ ∧ C.IsPositiveRel P)
      (by simp only [hs]; exact h)
    have h'' := (hγ.continuousAt (x := 0)).eventually (φ.open_target.mem_nhds ht)
    obtain ⟨r, hr, h1, h2⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ≥0)) (s := Ioi 0)).and ((h'.and h'').filter_mono nhdsWithin_le_nhds)).exists
    have hr : 0 < r := hr
    have hy := φ.map_target h2
    have hφy := φ.right_inv h2
    have hray : Susp.mk (σ, r) ∈ suspCone ({σ} : Set S) := ⟨(σ, r), ⟨rfl, hr⟩, rfl⟩
    have hvy : A.IsSingLinePointVia (φ.symm (Susp.mk (σ, r))) Δ := hφ.isSingLinePointVia_of hy (by rw [hφy]; exact hv _ hray)
    obtain ⟨L₁, _, C₁, Δ₁, hv₁, hP⟩ := h1 ((hφ.1 _ hy).1 (by rw [hφy]; exact (B.mk_mem_kSuspSing_iff (q := (σ, r)) hr).2 hσ))
      (fun e => ne_of_gt hr (Susp.mk_mem_O.1 (by rw [← hφy, e]; exact hO)))
    exact (hv₁.isPositiveRel_iff hvy).2 hP

/-- **An interaction is `P`-positive iff its HS-surface is**, whichever HS-surface of `x` is taken. -/
theorem SingularChartStructure.IsInteraction.isPositiveInteractionRel_iff (hx : A.IsInteraction x) (hB : A.IsLinkSurface x B) : A.IsPositiveInteractionRel P x ↔ B.toSingular.IsPositiveRel P := by
  refine ⟨fun ⟨_, S', _, B', hB', hP⟩ => ?_, fun h => ⟨hx, S, _, B, hB, h⟩⟩
  rw [hB.isPositiveRel_iff]
  exact hB'.isPositiveRel_iff.1 hP

/-- **An interaction is `P`-positive iff the singular lines that end at it are** (« therein »): every singular `y ≠ x` near `x` is on a `P`-positive singular line. -/
theorem IsSingularKSpacetime.isPositiveInteractionRel_iff_lines (hM : IsSingularKSpacetime κ M A) (hx : A.IsInteraction x) :
    A.IsPositiveInteractionRel P x ↔ ∀ᶠ y in 𝓝 x, y ∈ A.sing → y ≠ x → ∃ ℓ, y ∈ ℓ ∧ A.IsPositiveLineRel P ℓ := by
  obtain ⟨S, _, B, hB⟩ := hM.exists_isLinkSurface hx
  rw [hx.isPositiveInteractionRel_iff hB, hB.isPositiveRel_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> filter_upwards [h] with y hy hys hne
  · obtain ⟨L, _, C, Δ, hv, hP⟩ := hy hys hne
    have hl := (show A.IsSingLinePoint y from ⟨hys, L, _, C, Δ, hv⟩).isSingularLine_singleton
    exact ⟨{y}, rfl, (hl.isPositiveLineRel_iff rfl hv).2 hP⟩
  · obtain ⟨ℓ, hyℓ, -, hℓ⟩ := hy hys hne
    exact hℓ y hyℓ

/-- **The values on interactions**: `Σ_x.IsPositiveGlue`, respectively `Σ_x.IsPositive`. -/
theorem SingularChartStructure.IsInteraction.isPositiveInteractionRel_values (hx : A.IsInteraction x) (hB : A.IsLinkSurface x B) :
    (A.IsPositiveInteractionRel .gluing x ↔ B.toSingular.IsPositiveGlue) ∧ (A.IsPositiveInteractionRel .holonomy x ↔ B.toSingular.IsPositive) := by
  rw [hx.isPositiveInteractionRel_iff hB, hx.isPositiveInteractionRel_iff hB]
  exact SingularHSStructure.isPositiveRel_values

end Interaction

/-! ## 6. Instances -/

section Instances

/-- **Lines**, every `κ` and every `p ∈ dS²`: the singular line of `e(𝔢(L))` positive for the first reading and not for the second, and one the other way round. -/
theorem exists_isPositiveLineRel_and_not (κ : ℝ) {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (ℓ : Set (Susp (BiSusp L))), C.pt = p ∧
      (Δ.liftedSusp.kSuspStructure κ).IsPositiveLineRel .gluing ℓ ∧ ¬ (Δ.liftedSusp.kSuspStructure κ).IsPositiveLineRel .holonomy ℓ ∧
      Δ.suspStructure.IsPositiveRel .gluing ∧ ¬ Δ.suspStructure.IsPositiveRel .holonomy) ∧
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (ℓ : Set (Susp (BiSusp L))), C.pt = p ∧
      ¬ (Δ.liftedSusp.kSuspStructure κ).IsPositiveLineRel .gluing ℓ ∧ (Δ.liftedSusp.kSuspStructure κ).IsPositiveLineRel .holonomy ℓ ∧
      ¬ Δ.suspStructure.IsPositiveRel .gluing ∧ Δ.suspStructure.IsPositiveRel .holonomy := by
  obtain ⟨L, L', _, _, C, C', hC, hC', hpos, hneg, -⟩ := exists_positive_negative hp
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨Δ'⟩ := C'.nonempty_devData
  haveI := C.nonempty
  haveI := C'.nonempty
  have hl : ∀ (Q : SignConvention), (Δ.liftedSusp.kSuspStructure κ).IsPositiveLineRel Q (range (singLine L)) ↔ C.IsPositiveRel Q := fun Q =>
    (Δ.isSingularLine_range κ).isPositiveLineRel_iff (mem_range_self 0) (Δ.isSingLinePointVia_singLine κ 0)
  have hl' : ∀ (Q : SignConvention), (Δ'.liftedSusp.kSuspStructure κ).IsPositiveLineRel Q (range (singLine L')) ↔ C'.IsPositiveRel Q := fun Q =>
    (Δ'.isSingularLine_range κ).isPositiveLineRel_iff (mem_range_self 0) (Δ'.isSingLinePointVia_singLine κ 0)
  refine ⟨⟨L', _, C', Δ', _, hC', (hl' _).2 ?_, (hl' _).not.2 ?_, Δ'.isPositiveRel_iff.2 ?_, Δ'.isPositiveRel_iff.not.2 ?_⟩,
    ⟨L, _, C, Δ, _, hC, (hl _).not.2 ?_, (hl _).2 ?_, Δ.isPositiveRel_iff.not.2 ?_, Δ.isPositiveRel_iff.2 ?_⟩⟩ <;>
    simp only [GammaLinkCircle.isPositiveRel_gluing_iff, GammaLinkCircle.isPositiveRel_holonomy_iff]
  exacts [hneg.isPositiveGlue, hneg.not_isPositive, hneg.isPositiveGlue, hneg.not_isPositive, hpos.not_isPositiveGlue, hpos.isPositive, hpos.not_isPositiveGlue, hpos.isPositive]

/-- **An interaction**, every `κ`: the vertex of `e(Σ)`, `Σ` the double of a de Sitter quadrilateral (l.2242–2251: a black hole, a white hole and a tachyon, `GX.dsKiteDouble`), is positive for the
first reading and not for the second. -/
theorem exists_isPositiveInteractionRel_and_not (κ : ℝ) :
    ∃ (B : LiftedSingularHSStructure dsKite.DSDouble) (x : Susp dsKite.DSDouble), B.toSingular = dsKiteDouble ∧ IsSingularKSpacetime κ (Susp dsKite.DSDouble) (B.kSuspStructure κ) ∧
      (B.kSuspStructure κ).IsPositiveInteractionRel .gluing x ∧ ¬ (B.kSuspStructure κ).IsPositiveInteractionRel .holonomy x := by
  obtain ⟨hS, ⟨f⟩, hn, -, -, hg, hnp⟩ := dsKiteDouble_isSingularHSSurface
  obtain ⟨B, hB, hl, hK⟩ := hS.exists_isSingularKSpacetime f κ
  have hs : B.sing = dsKiteDouble.sing := by rw [← hB]; rfl
  obtain ⟨a, b, c, hab, hac, hbc, h3⟩ := Set.ncard_eq_three.1 hn
  rw [← hs] at h3
  obtain ⟨x, hx⟩ : ∃ x : Susp dsKite.DSDouble, x ∈ (Susp.O : Set (Susp dsKite.DSDouble)) := ⟨Susp.mk (a, 0), Susp.mk_mem_O.2 rfl⟩
  have hI := SurgeryExample.isInteraction_vertex_of_three κ (B := B) (by rw [h3]; simp) (by rw [h3]; simp) (by rw [h3]; simp) hab hac hbc hx
  have hL : (B.kSuspStructure κ).IsLinkSurface x B := ⟨hl, OpenPartialHomeomorph.refl _, trivial, hx, SingularChartStructure.isIso_refl _⟩
  refine ⟨B, x, hB, hK, (hI.isPositiveInteractionRel_iff hL).2 ?_, (hI.isPositiveInteractionRel_iff hL).not.2 ?_⟩ <;> rw [hB]
  · exact SingularHSStructure.isPositiveRel_values.1.2 hg
  · exact fun h => hnp (SingularHSStructure.isPositiveRel_values.2.1 h)

end Instances

end GX
