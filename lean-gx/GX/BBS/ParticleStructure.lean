import GX.BBS.TimelikeCausality
import GX.BBS.SingularLinesTypeSemisimple

/-!
# BBS § 6, the standing hypothesis « only massive particles and no interaction » as two predicates: `IsParticleStructure` (every singular point read at the vertex of a time-like local model) and `IsMassiveParticleStructure` (cone angle `< 2π`); no interaction, `HasTimelikeLines` and the § 6 Causality follow

Target `T-bbs-s6-particle-structure` (`roadmap/roadmap.toml`; research target on the prose of § 6,
no label, so nothing is marked; DEC-213 (widened: definitional choices), DEC-214, DEC-255 (a),
DEC-259 (b), DEC-265, DEC-267 (a)), on `T-bbs-s6-timelike-causality`. Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.2276–2277 and l.2294–2298. Imports the strict
`GX.BBS.TimelikeCausality` and `GX.BBS.SingularLinesTypeSemisimple` only. **0 `sorry`**, standard
axioms only.

> In all this section $M$ denotes a singular AdS manifold admitting as singularities only massive
> particules and no interaction. (l.2276–2277)
>
> For the singular case considered here, any point $x$ lying on a singular line $l$ (a massive
> particule of mass $m$), the same expression holds, but we have to remove a wedge
> $\{ 2\alpha\pi < Arg(z) < 2\pi \}$ where $\alpha = 1-m$ is positive, and to glue the two sides of
> this wedge. (l.2294–2298)

## Main declarations

* **The two predicates** (§ 2, every `κ`, DEC-259 (b), DEC-267 (a)):
  `GX.SingularChartStructure.IsParticleStructure` — every singular point `x` has a vertex reading
  `IsSingLinePointVia x Δ` (a germ at `x` sent to the vertex of `e(𝔢(L))`, « some local model »,
  DEC-255 (a)) with `Q(p) < 0`; `GX.SingularChartStructure.IsMassiveParticleStructure` — the same
  with cone angle `C.coneAngle < 2π` (`…isMassiveParticleStructure_iff_mass_pos`: mass
  `1 − θ/2π > 0`, l.2296); `…IsMassiveParticleStructure.isParticleStructure`.
* **The cone angle and the time-like type are invariants of the point** (§ 1, every `κ`):
  `GX.SingularChartStructure.IsSingLinePointVia.coneAngle_eq_of_timelike` (two vertex readings of
  one point, one time-like: both time-like, the same cone angle; from
  `linkType_eq_or_antipode_of_semisimple`); hence the « some local model » and « every local
  model » readings of the massive predicate agree
  (`…isMassiveParticleStructure_iff_forall`).
* **No interaction is a theorem** (§ 3): `…IsParticleStructure.isSingLinePoint`,
  `…IsParticleStructure.isSingularLine_singleton`, `…IsParticleStructure.not_isInteraction`.
* **Time-like lines** (§ 3): `…IsParticleStructure.hasTimelikeLines`, and the converse at every
  `κ`, by the centring translation along the line (`…isParticleStructure_iff_hasTimelikeLines`).
* **The § 6 Causality** (§ 4, `κ = −1`): `GX.SingularChartStructure.adsParticleCausality`
  (`hA : A.IsParticleStructure`), `…adsParticleCausality_toPrecausality : … = A.precausality`
  (`rfl`).
* **Instances** (§ 5): `GX.GammaLinkCircle.DevData.isParticleStructure`,
  `…isMassiveParticleStructure` (the local model `e(𝔢(L))`, every `κ`);
  `GX.exists_isMassiveParticleStructure` (the elliptic `L = ℝ/⟨δ⟩` of cone angle `π`, non-empty
  singular set); `GX.exists_isParticleStructure_not_massive` (the elliptic `L = ℝ/⟨δ³⟩` of cone angle
  `3π`: a particle structure which is not massive, so the two predicates differ);
  `GX.exists_adsParticleCausality_lt` (a particle structure, `κ = −1`, whose § 6 Causality relates two
  singular points chronologically).

## Hypothesis checklist

| BBS / target | here |
|---|---|
| « singular AdS manifold » (l.2276) | ⚠ weakened for the predicates: every singular κ-structure `A : SingularKStructure κ M` (DEC-214); `κ = −1` for the Causality (DEC-265) |
| « only massive particules » (l.2277) | ✓ `IsParticleStructure`: every singular point is read at the vertex of `e(𝔢(L))` with `Q(p) < 0`. In the paper's terms a massive particle is any time-like line, of any cone angle, negative mass included (l.276, l.535, l.1169–1171). The positive-mass form `IsMassiveParticleStructure` adds `coneAngle < 2π` (DEC-259 (b), DEC-267 (a)); the wedge coordinates of l.2294–2298 presuppose it (`α < 1`) |
| « and no interaction » (l.2277) | ✓ a theorem, not a clause (`IsParticleStructure.not_isInteraction`, DEC-267 (a)) |
| « a massive particule of mass $m$ » (l.2296), `α = 1 − m` positive | ✓ `GammaLinkCircle.mass = 1 − θ/2π`; `0 < mass ↔ θ < 2π`; `α = θ/2π > 0` at every time-like `p` (`coneAngle_pos_of_timelike`) |
| « some local model » versus « every local model » | ✓ equivalent for both predicates' cone-angle clause (`isMassiveParticleStructure_iff_forall`) |

## SCOPE (disclosed)

* **(a) Readings** (DEC-267 (a), DEC-259 (b), DEC-255 (a)): a particle is a singular-line point
  read through `IsSingLinePointVia` with a time-like link; the cone angle of record is
  `GammaLinkCircle.coneAngle` and the mass `GammaLinkCircle.mass`. The paper's « massive
  particle » is any time-like line, negative mass included (l.276, l.535, l.1169–1171), so the
  printed l.2277 is `IsParticleStructure`; the § 6 Causality uses only it.
  `IsMassiveParticleStructure` (`m > 0`, cone angle `< 2π`) is the positive-mass form, which § 6's
  local coordinates presuppose: the wedge `{2απ < Arg z < 2π}` of l.2297–2298 is a wedge only
  when `α = 1 − m < 1`.
* **(b) Not here**: the closure lemma, the push-off (T-bbs-s6-pushoff), light-like and space-like
  lines, the wedge coordinates of l.2294–2302 (no metric tensor in the κ-layer, DEC-262 (b)).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`
through `GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology Real

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The cone angle of a time-like link is an invariant of the point -/

section ConeAngle

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- A time-like `p` lies in `ℍ²₊` or `ℍ²₋`. -/
theorem GammaLinkCircle.region_of_timelike (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) :
    HS.region C.pt = .hypPlus ∨ HS.region C.pt = .hypMinus := by
  have h1 : ¬ 0 < Causal.Flat.minkQ (C.pt : 𝕄) := not_lt.2 hp.le
  unfold HS.region
  rw [if_neg h1, if_pos hp]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The type of a time-like circle is time-like, with its cone angle.** -/
theorem GammaLinkCircle.exists_linkType_eq_timelike (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) :
    ∃ b, C.linkType = .timelike b C.coneAngle := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
  rw [GammaLinkCircle.coneAngle_eq hθ h]
  rcases GammaLinkCircle.region_of_timelike hp with hr | hr
  · exact ⟨true, GammaLinkCircle.hasType_iff.1 ⟨θ, hθ, E, D, f, h, hr, rfl⟩⟩
  · exact ⟨false, GammaLinkCircle.hasType_iff.1 ⟨θ, hθ, E, D, f, h, hr, rfl⟩⟩

/-- **A time-like type carries the cone angle and a time-like `p`.** -/
theorem GammaLinkCircle.coneAngle_eq_of_linkType {b : Bool} {a : ℝ}
    (h : C.linkType = .timelike b a) :
    C.coneAngle = a ∧ Causal.Flat.minkQ (C.pt : 𝕄) < 0 := by
  obtain ⟨θ, hθ, E, D, f, hD, hr, ha⟩ := GammaLinkCircle.hasType_iff.2 h
  refine ⟨(GammaLinkCircle.coneAngle_eq hθ hD).trans ha, ?_⟩
  have hm := HS.mem_piece_region C.pt
  rw [hr, GammaLinkCircle.DevData.mem_piece_hypPiece_iff] at hm
  cases b
  · have := hm.2
    rwa [Causal.Flat.minkQ_neg] at this
  · exact hm.2

end ConeAngle

section Invariance

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M} {x : M}
  {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **Two vertex readings of one point, one of them time-like: both are time-like, with the same
cone angle** (every `κ`). -/
theorem SingularChartStructure.IsSingLinePointVia.coneAngle_eq_of_timelike {Δ : C.DevData}
    {Δ' : C'.DevData} (h : A.IsSingLinePointVia x Δ) (h' : A.IsSingLinePointVia x Δ')
    (hp' : Causal.Flat.minkQ (C'.pt : 𝕄) < 0) :
    C.coneAngle = C'.coneAngle ∧ Causal.Flat.minkQ (C.pt : 𝕄) < 0 := by
  obtain ⟨b, hb⟩ := GammaLinkCircle.exists_linkType_eq_timelike hp'
  have hor := h.linkType_eq_or_antipode_of_semisimple h' (Or.inl hp'.ne)
  have hC : ∃ b', C.linkType = .timelike b' C'.coneAngle := by
    rcases hor with e | e
    · exact ⟨b, e ▸ hb⟩
    · refine ⟨!b, ?_⟩
      rw [← LinkType.antipode_antipode C.linkType, ← e, hb]
      rfl
  obtain ⟨b', hb'⟩ := hC
  exact GammaLinkCircle.coneAngle_eq_of_linkType hb'

end Invariance

/-! ## 2. The two predicates -/

section Predicates

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

/-- **A particle structure** (§ 6 standing hypothesis, l.2276–2277, DEC-259 (b), DEC-267 (a)):
every singular point `x` is read at the vertex of a local model `e(𝔢(L))` (`IsSingLinePointVia`,
« some local model », DEC-255 (a)) with a time-like `p`. No condition on the cone angle. -/
def SingularChartStructure.IsParticleStructure (A : SingularKStructure κ M) : Prop :=
  ∀ x ∈ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
    A.IsSingLinePointVia x Δ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0

/-- **A massive particle structure** (« only massive particules », l.2277): the same with cone
angle `< 2π` (positive mass `1 − θ/2π`, l.2296). -/
def SingularChartStructure.IsMassiveParticleStructure (A : SingularKStructure κ M) : Prop :=
  ∀ x ∈ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
    A.IsSingLinePointVia x Δ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧ C.coneAngle < 2 * π

namespace SingularChartStructure

variable {A : SingularKStructure κ M}

theorem IsMassiveParticleStructure.isParticleStructure (hA : A.IsMassiveParticleStructure) :
    A.IsParticleStructure := by
  intro x hx
  obtain ⟨L, _, C, Δ, h, hp, -⟩ := hA x hx
  exact ⟨L, inferInstance, C, Δ, h, hp⟩

/-- **Massive is positive mass** (l.2296): `0 < m = 1 − θ/2π`. -/
theorem isMassiveParticleStructure_iff_mass_pos :
    A.IsMassiveParticleStructure ↔
      ∀ x ∈ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L)
        (Δ : C.DevData), A.IsSingLinePointVia x Δ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧
          0 < C.mass := by
  simp only [IsMassiveParticleStructure, GammaLinkCircle.mass_pos_iff]

/-- **« Some local model » and « every local model » agree**: a structure is massive iff it is a
particle structure and every vertex reading of every singular point has cone angle `< 2π`. -/
theorem isMassiveParticleStructure_iff_forall :
    A.IsMassiveParticleStructure ↔ A.IsParticleStructure ∧
      ∀ x ∈ A.sing, ∀ (L : Type) [TopologicalSpace L] (C : GammaLinkCircle L) (Δ : C.DevData),
        A.IsSingLinePointVia x Δ → Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧
          C.coneAngle < 2 * π := by
  constructor
  · intro hA
    refine ⟨hA.isParticleStructure, fun x hx L _ C Δ h => ?_⟩
    obtain ⟨L', _, C', Δ', h', hp', hθ'⟩ := hA x hx
    obtain ⟨e, hp⟩ := h.coneAngle_eq_of_timelike h' hp'
    exact ⟨hp, e ▸ hθ'⟩
  · rintro ⟨hA, hall⟩ x hx
    obtain ⟨L, _, C, Δ, h, hp⟩ := hA x hx
    exact ⟨L, inferInstance, C, Δ, h, hp, (hall x hx L C Δ h).2⟩

/-! ## 3. No interaction; time-like lines -/

variable {x : M}

theorem IsParticleStructure.isSingLinePoint (hA : A.IsParticleStructure) (hx : x ∈ A.sing) :
    A.IsSingLinePoint x := by
  obtain ⟨L, _, C, Δ, h, -⟩ := hA x hx
  exact ⟨hx, L, inferInstance, C, Δ, h⟩

theorem IsParticleStructure.isSingularLine_singleton (hA : A.IsParticleStructure)
    (hx : x ∈ A.sing) : A.IsSingularLine {x} := by
  exact (hA.isSingLinePoint hx).isSingularLine_singleton

/-- **« No interaction » is a theorem** (DEC-267 (a)). -/
theorem IsParticleStructure.not_isInteraction (hA : A.IsParticleStructure) (x : M) :
    ¬ A.IsInteraction x := by
  rw [isInteraction_iff]
  exact fun ⟨hx, h⟩ => h (hA.isSingLinePoint hx)

theorem IsParticleStructure.hasTimelikeLines (hA : A.IsParticleStructure) :
    A.HasTimelikeLines := by
  intro x hx
  obtain ⟨L, _, C, Δ, ⟨φ, h1, -, h3⟩, hp⟩ := hA x hx
  exact ⟨L, inferInstance, C, Δ, φ, h1, h3, hp⟩

/-- **The converse, every `κ`**: an open-subset reading at a singular point composes with the
centring translation along the line into a vertex reading with the same `Δ`. -/
theorem isParticleStructure_iff_hasTimelikeLines :
    A.IsParticleStructure ↔ A.HasTimelikeLines := by
  refine ⟨IsParticleStructure.hasTimelikeLines, fun hA x hx => ?_⟩
  obtain ⟨L, _, C, Δ, φ, h1, h3, hp⟩ := hA x hx
  haveI : Nonempty L := C.nonempty
  have hφx : φ x ∈ (Δ.liftedSusp.kSuspStructure κ).sing := (h3.1 x h1).2 hx
  rw [Δ.kSuspStructure_sing_eq κ] at hφx
  obtain ⟨s, hs⟩ := hφx
  obtain ⟨hsrc, hO, hiso⟩ := Δ.centrePH_spec κ s
  refine ⟨L, inferInstance, C, Δ, ⟨φ.trans (Δ.centrePH κ s), ?_, ?_, h3.trans hiso⟩, hp⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨h1, by rw [mem_preimage, ← hs]; exact hsrc⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hs]
    exact hO

end SingularChartStructure

end Predicates

/-! ## 4. The § 6 Causality (`κ = −1`) -/

section Causality

variable {M : Type*} [TopologicalSpace M]

namespace SingularChartStructure

variable (A : SingularKStructure (-1) M)

/-- **The causality of § 6** (`κ = −1`, a particle structure, l.2276–2277): `adsTimelikeCausality`
through `IsParticleStructure.hasTimelikeLines`. -/
def adsParticleCausality (hA : A.IsParticleStructure) : Causal.Causality M :=
  A.adsTimelikeCausality hA.hasTimelikeLines

theorem adsParticleCausality_toPrecausality (hA : A.IsParticleStructure) :
    (A.adsParticleCausality hA).toPrecausality = A.precausality := rfl

end SingularChartStructure

end Causality

/-! ## 5. Instances -/

section Instances

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)

/-- **The local model `e(𝔢(L))` of a time-like line is a particle structure**, every `κ`. -/
theorem GammaLinkCircle.DevData.isParticleStructure (κ : ℝ)
    (hp : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0) :
    (Δ.liftedSusp.kSuspStructure κ).IsParticleStructure := by
  intro x hx
  haveI : Nonempty L := C.nonempty
  rw [Δ.kSuspStructure_sing_eq κ] at hx
  obtain ⟨s, rfl⟩ := hx
  exact ⟨L, inferInstance, C, Δ, Δ.isSingLinePointVia_singLine κ s, hp⟩

/-- **…and a massive one when its cone angle is `< 2π`.** -/
theorem GammaLinkCircle.DevData.isMassiveParticleStructure (κ : ℝ)
    (hp : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0) (hθ : C.coneAngle < 2 * π) :
    (Δ.liftedSusp.kSuspStructure κ).IsMassiveParticleStructure := by
  intro x hx
  haveI : Nonempty L := C.nonempty
  rw [Δ.kSuspStructure_sing_eq κ] at hx
  obtain ⟨s, rfl⟩ := hx
  exact ⟨L, inferInstance, C, Δ, Δ.isSingLinePointVia_singLine κ s, hp, hθ⟩

/-- **Instance of `IsMassiveParticleStructure`** with singular points, every `κ`: the elliptic
circle `ℝ/⟨δ⟩` of cone angle `π` (`GX.exists_elliptic_pi`). -/
theorem exists_isMassiveParticleStructure :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.coneAngle = π ∧ ∀ κ : ℝ, (Δ.liftedSusp.kSuspStructure κ).IsMassiveParticleStructure ∧
        (Δ.liftedSusp.kSuspStructure κ).sing.Nonempty := by
  obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI : Nonempty L := C.nonempty
  have hp : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 := hpC ▸ minkQ_pole_neg
  refine ⟨L, inferInstance, C, Δ, hθ, fun κ =>
    ⟨Δ.isMassiveParticleStructure κ hp (by rw [hθ]; linarith [Real.pi_pos]), ?_⟩⟩
  exact ⟨Susp.mk (BiSusp.north L, 0), Δ.mem_sing_of_mem_O rfl⟩

/-- **The two predicates differ**, every `κ`: the elliptic circle `ℝ/⟨δ³⟩` of cone angle `3π`
(`GX.HSCheminsing.exists_mass_neg`) gives a particle structure which is not massive (the cone
angle of its singular points is `3π` in every vertex reading). -/
theorem exists_isParticleStructure_not_massive :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.coneAngle = 3 * π ∧ ∀ κ : ℝ, (Δ.liftedSusp.kSuspStructure κ).IsParticleStructure ∧
        ¬ (Δ.liftedSusp.kSuspStructure κ).IsMassiveParticleStructure ∧
        (Δ.liftedSusp.kSuspStructure κ).sing.Nonempty := by
  obtain ⟨L, _, C, hpC, hθ, -, -, -⟩ := HSCheminsing.exists_mass_neg minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI : Nonempty L := C.nonempty
  have hp : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 := hpC ▸ minkQ_pole_neg
  refine ⟨L, inferInstance, C, Δ, hθ, fun κ => ⟨Δ.isParticleStructure κ hp, fun hA => ?_,
    ⟨Susp.mk (BiSusp.north L, 0), Δ.mem_sing_of_mem_O rfl⟩⟩⟩
  have hx : singLine L 0 ∈ (Δ.liftedSusp.kSuspStructure κ).sing := by
    rw [Δ.kSuspStructure_sing_eq κ]; exact mem_range_self _
  obtain ⟨L', _, C', Δ', h', hp', hθ'⟩ := hA _ hx
  obtain ⟨e, -⟩ := (Δ.isSingLinePointVia_singLine κ 0).coneAngle_eq_of_timelike h' hp'
  rw [← e, hθ] at hθ'
  linarith [Real.pi_pos]

/-- **Instance of the § 6 Causality** (`κ = −1`): the local model `e(𝔢(L))` of a time-like line
of `GX.exists_timelike_line_lt` is a particle structure, and two of its singular points are
chronologically related in its `adsParticleCausality`. -/
theorem exists_adsParticleCausality_lt :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure),
      ∃ x y : Susp (BiSusp L), x ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
        y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
        ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).lt ⊤ x y := by
  obtain ⟨L, _, C, Δ, a, ht, x, y, hx, hy, hlt⟩ := exists_timelike_line_lt
  have hp := (GammaLinkCircle.coneAngle_eq_of_linkType (GammaLinkCircle.hasType_iff.1 ht)).2
  exact ⟨L, inferInstance, C, Δ, Δ.isParticleStructure (-1) hp, x, y, hx, hy, hlt⟩

end Instances

end GX
