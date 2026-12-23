import GX.BBS.ClassisingAssembly
import GX.BBS.SingularLinesTypeOpen
import GX.BBS.LinkDeterminesTimelike
import GX.BBS.HSDegree
import GX.BBS.HSCuspExtreme
import GX.BBS.ParticleStructure
import GX.BBS.VertexGermSuspension
import GX.BBS.InteractionClause

/-!
# BBS § 3, `bbsprop:classising` (l.531–546) in one theorem: a singular line of a singular AdS spacetime has one type and one kind of links, in a list where every entry occurs; the characterisations by the local future and past; the Misner curves; degree `k ≥ 4` as a `k/2`-branched cover, down to the spacetimes `e(𝔢(L)) → e(𝔢(L₁))`

Target `T-bbs-classising-printed` (`roadmap/roadmap.toml`; DEC-213, DEC-227, DEC-229, DEC-254,
DEC-255, DEC-256, DEC-332), route `papers/bbs/NOTES-3+1.md` N67 § 2. Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.531–546, with l.969–986 (singular lines, their type) and
l.1036–1060 (local future and past). **0 `sorry`**, standard axioms only.

* **`bbsprop:classising`** — `colI_v1.tex:531` — marked under DEC-227, DEC-229, DEC-254 and DEC-332:
  `GX.SingularChartStructure.IsSingularLine.bbsprop_classising_printed`, with
  `GX.LineType.isListed_iff_exists_singularLine` for « the various types […] are ». One clause is in a
  corrected form: « space-like, but has no future » alone also holds of the Misner lines, so the
  future BTZ-like lines are characterised by « no future, but a past », the past ones by symmetry
  (SCOPE (a)); the list has one entry more than the printed one (SCOPE (b)).

> The various types of singular lines in $\AdS$ spacetimes are: (l.533)
> Time-like lines: they correspond to massive particles […]. (l.535)
> Light-like lines of degree $2$: they correspond to photons […]. (l.536)
> Space-like lines of degree $2$: they correspond to tachyons […]. (l.537)
> Future BTZ-like singular lines: These singularities are characterized by the property that it is
> space-like, but has no future. (l.538) Past BTZ-like singular lines: […] space-like, but has no
> past. (l.539)
> (Past or future) extreme BTZ-like singular lines: they look like past/future BTZ-like singular
> lines, except that they are light-like. (l.540)
> Misner lines: they are space-like, but have no future and no past. Moreover, any neighborhood of
> the singular lines contains closed time-like curves. (l.541–542)
> Light-like or space-like lines of degree $k \geq 4$: they can be described has $k/2$-branched
> cover over light-like or space-like lines of degree $2$. They have the ``unphysical'' property of
> admitting a non-connected future. (l.543–544)

## Main declarations

* **The kind of a point** (§ 1): `GX.SingularChartStructure.HasLinkSign A x s`, the sign of `Q(p)`
  for a link `𝔢(L)` of `x`, `L` a `(Γ_p, ℓ(p))`-circle: `−1` time-like, `0` light-like, `1`
  space-like (« the links are based on `dS²` »). All links of `x` give the same sign
  (`…IsSingLinePointVia.sign_eq`, `…hasLinkSign_iff`), and it is constant along a singular line
  (`…IsSingularLine.hasLinkSign`).
* **The list** (§ 2): `GX.LineType.IsListed τ s`; the type and the sign of a circle are in it
  (`GX.GammaLinkCircle.HasType.isListed`).
* **No future, no past** (§ 3): `GX.SingularChartStructure.HasNoFuture`, `HasNoPast`; no local model of
  `x` is chosen. They say `I⁺(x) = ∅`, `I⁻(x) = ∅` (`…hasNoFuture_iff_chronFuture`), and are read on the
  counts (`…HasLineType.hasNoFuture_iff`).
* **Non-connected in every small neighbourhood** (§ 4):
  `…IsSingLinePointVia.exists_nhds_notPreconnected`.
* **Branched covers** (§§ 5–7): a continuous open and closed map with finite fibres is a complete
  spread (`GX.isSpread_isCompleteSpread_of_finite`); for a `k`-sheeted covering `pr : L → L₁` of
  circles, `Susp.map (BiSusp.map pr) : e(𝔢(L)) → e(𝔢(L₁))` is a branched covering, branched along the
  singular line for `k ≥ 2` (`GX.kSusp_kfold_branched_cover`), and a morphism of singular κ-structures
  (`GX.kSusp_map_isMorphism`).
* **The spacetime `e(𝔢(L))` does not depend on the developing data** (§ 8):
  `GX.GammaLinkCircle.DevData.exists_kSusp_isIso`, hence `…IsSingLinePointVia.of_devData`.
* **Degree `2m` over degree `2`** (§ 9): `GX.GammaLinkCircle.HasType.exists_branchedCover`.
* **The proposition** (§ 10): `…IsSingularLine.bbsprop_classising_printed`, and
  `…IsSingularLine.hasNoFuture_iff_of_spacelike` (what « space-like, but has no future » gives).
* **Occurrence** (§ 11): `GX.LineType.isListed_iff_exists_singularLine`.
* **Instances** (§ 12): `GX.exists_timelike_line_printed`, `GX.exists_misner_line_printed`,
  `GX.exists_spacelike_four_line_printed`.

## Hypothesis checklist

| BBS | here |
|---|---|
| « $\AdS$ spacetimes » (l.533) | ⚠ weakened: any singular `(G₋₁, X₋₁)`-structure `A` on a topological space `M` (`SingularKStructure (-1) M`); in `isListed_iff_exists_singularLine` and the instances, `IsSingularAdSSpacetime` |
| « singular lines » (l.533, l.969–972) | ✓ `A.IsSingularLine ℓ`: `ℓ` connected, made of singular points with a link `𝔢(L)` |
| « types » (l.533, l.983–986) | ✓ `HasLineType` (`LinkType.toLine`, DEC-229 (b); coarser than the class of DEC-254, as the list is) and `HasLinkSign`, for all links of all points of `ℓ` |
| « space-like », « light-like » (l.538–541) | ✓ `s = 1`, `s = 0`, a property of the point |
| « no future », « no past » (l.538–541) | ✓ `I⁺(x) = ∅`, `I⁻(x) = ∅` (l.1036–1037) at every point `x` of `ℓ`, through `hasNoFuture_iff_chronFuture` |
| « any neighborhood […] contains closed time-like curves » (l.541–542) | ✓ every neighbourhood of every point of `ℓ` |
| « `k/2`-branched cover over […] lines of degree `2` » (l.543) | ✓ on the circles, on `𝔢(L)` and on the local models `e(𝔢(L))` (DEC-227 for the notion) |
| « non-connected future » (l.544) | ✓ in every small neighbourhood of `x`; `k/2` components in the `U_ε` of every local model |

## SCOPE (disclosed)

* **(a) The corrected characterisation.** For a line of space-like kind, « no future » holds for the
  future BTZ-like lines and for the Misner lines (`hasNoFuture_iff_of_spacelike`), and Misner lines
  exist (`exists_misner_line_printed`). The theorem states: future BTZ-like iff space-like with no
  future and with a past; past BTZ-like by symmetry. For the light-like kind no correction is needed:
  future extreme BTZ-like iff light-like with no future.
* **(b) Trivial holonomy.** The list has the entry `trivialHolonomy k`, `k ≥ 2` even, `s = 0` or `1`
  (DEC-229 (a) for `k ≥ 4`, DEC-332 (c)): links with lifted holonomy `δᵏ`, neither hyperbolic nor
  parabolic. For `k = 2` the link is that of a regular point (`IsLiftedDev.isRegular_of_eq_delta_sq`),
  so these are regular points declared singular (DEC-323 (a) for `p ∈ dS²`). For
  `k ≥ 4` the last item of the proposition is proved for them too; their base of degree `2` is then
  of type `trivialHolonomy 2`.
* **(c) « Correspond to massive particles, photons, tachyons »** (l.535–537) is read as naming the
  types. For time-like lines the theorem adds that all links along `ℓ` have one cone angle `θ > 0`.
  The cut-and-paste constructions of the sections cited there are not in this file.
* **(d) Neighbourhoods.** The counts are for `U_ε = φ.source ∩ φ⁻¹{r < ε}`, `ε` small, for every local
  model `φ` at `x`; for another neighbourhood only `HasNoFuture`, `HasNoPast` and, in degree
  `k ≥ 4`, non-connectedness are stated.
* **(e) The future of the line** is not a set here: the clauses are on the futures and pasts of its
  points. The curves are those of `SingularChartStructure.IsCurve` (DEC-255); a point of a singular
  line is not an interaction, so the clause of DEC-269 (c) changes nothing in « no future ».
* **(f) The developing data of the cover.** Given a link `L` of `x` and developing data `Δ₁` of
  `L₁`, the cover is for some developing data `Δ` of `L`, and `x` has the local model `e(𝔢(L))` with
  this `Δ` too.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The kind of a singular-line point -/

section Kind

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M} {x : M}

/-- **The kind of a singular-line point**: some link `𝔢(L)` of `x`, `L` a `(Γ_p, ℓ(p))`-circle, has
`sign Q(p) = s`. `s = −1`: time-like (`p ∈ ℍ²±`); `s = 0`: light-like (`p ∈ ∂ℍ²±`); `s = 1`:
space-like (`p ∈ dS²`). It does not depend on the link: `IsSingLinePointVia.hasLinkSign_iff`. -/
def SingularChartStructure.HasLinkSign (A : SingularKStructure κ M) (x : M) (s : SignType) :
    Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
    A.IsSingLinePointVia x Δ ∧ SignType.sign (Causal.Flat.minkQ (C.pt : 𝕄)) = s

/-- **The kind does not depend on the local model**: two links `𝔢(L)`, `𝔢(L′)` of one point have
`sign Q(p′) = sign Q(p)` (every `κ`; from `B p = ±p′`, `exists_conj_hol_all`). -/
theorem SingularChartStructure.IsSingLinePointVia.sign_eq {L L' : Type} [TopologicalSpace L]
    [TopologicalSpace L'] {C : GammaLinkCircle L} {C' : GammaLinkCircle L'} {Δ : C.DevData}
    {Δ' : C'.DevData} (h : A.IsSingLinePointVia x Δ) (h' : A.IsSingLinePointVia x Δ') :
    SignType.sign (Causal.Flat.minkQ (C'.pt : 𝕄)) =
      SignType.sign (Causal.Flat.minkQ (C.pt : 𝕄)) := by
  obtain ⟨B, -, -, -, hB | hB⟩ := h.exists_conj_hol_all h'
  · exact (sign_minkQ_of_smul_eq B hB).symm
  · rw [sign_minkQ_of_smul_eq B hB, coe_neg_hs, Causal.Flat.minkQ_neg]

/-- The kind of `x` is read on any link of `x`. -/
theorem SingularChartStructure.IsSingLinePointVia.hasLinkSign_iff {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} {Δ : C.DevData} (h : A.IsSingLinePointVia x Δ) (s : SignType) :
    A.HasLinkSign x s ↔ SignType.sign (Causal.Flat.minkQ (C.pt : 𝕄)) = s := by
  constructor
  · rintro ⟨L', _, C', Δ', h', rfl⟩
    exact h'.sign_eq h
  · exact fun e => ⟨L, inferInstance, C, Δ, h, e⟩

/-- The line type of `x` is read on any link of `x`. -/
theorem SingularChartStructure.IsSingLinePointVia.hasLineType_iff {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} {Δ : C.DevData} (h : A.IsSingLinePointVia x Δ) (τ : LineType) :
    A.HasLineType x τ ↔ C.linkType.toLine = τ :=
  ⟨fun h' => SingularChartStructure.HasLineType.unique ⟨L, inferInstance, C, Δ, h, rfl⟩ h',
    fun e => ⟨L, inferInstance, C, Δ, h, e⟩⟩

/-- **The kind is constant along a singular line.** -/
theorem SingularChartStructure.IsSingularLine.hasLinkSign {ℓ : Set M} (hℓ : A.IsSingularLine ℓ)
    {y : M} (hx : x ∈ ℓ) (hy : y ∈ ℓ) {s : SignType} (hs : A.HasLinkSign x s) :
    A.HasLinkSign y s := by
  refine hℓ.const_of_unique (fun z s => A.HasLinkSign z s) ?_ ?_ ?_ hx hy hs
  · rintro z s ⟨L, _, C, Δ, h, hs⟩
    filter_upwards [h.eventually] with y hy hys
    exact ⟨L, inferInstance, C, Δ, hy hys, hs⟩
  · intro z hz
    obtain ⟨-, L, _, C, Δ, h⟩ := hℓ.2.2 z hz
    exact ⟨_, L, inferInstance, C, Δ, h, rfl⟩
  · rintro z - s s' ⟨L, _, C, Δ, h, rfl⟩ h'
    exact (h.hasLinkSign_iff s').1 h'

/-! ## 2. The list -/

/-- **The list of the proposition** (l.534–544), a line type `τ` with the kind `s` of its links: time-like;
light-like or space-like of degree `2`; future or past BTZ-like (space-like); future or past extreme
BTZ-like (light-like); Misner (space-like); light-like or space-like of even degree `k ≥ 4`; and, not
printed, trivial holonomy of even degree `k ≥ 2`, light-like or space-like (DEC-229 (a), DEC-332 (c);
`k = 2`: a regular point declared singular). -/
def LineType.IsListed (τ : LineType) (s : SignType) : Prop :=
  (τ = .timelike ∧ s = -1) ∨
  (τ = .lightlike 2 ∧ s = 0) ∨
  (τ = .spacelike 2 ∧ s = 1) ∨
  (τ = .btzFuture ∧ s = 1) ∨
  (τ = .btzPast ∧ s = 1) ∨
  (τ = .extremeBTZ true ∧ s = 0) ∨
  (τ = .extremeBTZ false ∧ s = 0) ∨
  (τ = .misner ∧ s = 1) ∨
  (∃ k : ℤ, 4 ≤ k ∧ Even k ∧ (τ = .lightlike k ∧ s = 0 ∨ τ = .spacelike k ∧ s = 1)) ∨
  (∃ k : ℤ, 2 ≤ k ∧ Even k ∧ τ = .trivialHolonomy k ∧ (s = 0 ∨ s = 1))

/-- The sign of `Q(p)` on each piece of `HS²`. -/
theorem sign_minkQ_of_region {p : HS 2} :
    (HS.region p = .hypPlus → SignType.sign (Causal.Flat.minkQ (p : 𝕄)) = -1) ∧
    (HS.region p = .hypMinus → SignType.sign (Causal.Flat.minkQ (p : 𝕄)) = -1) ∧
    (HS.region p = .bdPlus → SignType.sign (Causal.Flat.minkQ (p : 𝕄)) = 0) ∧
    (HS.region p = .bdMinus → SignType.sign (Causal.Flat.minkQ (p : 𝕄)) = 0) ∧
    (HS.region p = .deSitter → SignType.sign (Causal.Flat.minkQ (p : 𝕄)) = 1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have h' := HS.mem_piece_iff_region.2 h
  · exact sign_neg h'.2
  · exact sign_neg (by have := h'.2; rwa [Causal.Flat.minkQ_neg] at this)
  · rw [h'.1, sign_zero]
  · rw [h'.1, sign_zero]
  · exact sign_pos h'

/-- The line type of a `(Γ_p, ℓ(p))`-circle, with the sign of `Q(p)`, is in the list. -/
theorem GammaLinkCircle.HasType.isListed {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}
    {t : LinkType} (ht : C.HasType t) :
    t.toLine.IsListed (SignType.sign (Causal.Flat.minkQ (C.pt : 𝕄))) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := sign_minkQ_of_region (p := C.pt)
  have hdeg : ∀ b c k, t = .spacelike b k ∨ t = .lightlike b c k → Even k ∧ 2 ≤ k := by
    rintro b c k (rfl | rfl)
    · exact GammaLinkCircle.HasType.degree_even (c := true) (Or.inl ht)
    · exact GammaLinkCircle.HasType.degree_even (Or.inr ht)
  have htriv : ∀ k, t = .trivialHolonomy k → Even k ∧ 2 ≤ k := by
    rintro k rfl; exact ht.trivialHolonomy_two_le
  have four : ∀ k : ℤ, Even k ∧ 2 ≤ k → k = 2 ∨ 4 ≤ k := by
    rintro k ⟨⟨m, rfl⟩, h⟩; omega
  obtain ⟨θ, -, E, D, f, h, hp⟩ := ht
  unfold LineType.IsListed
  rcases t with ⟨_ | _, a⟩ | _ | _ | _ | (_ | _) | (_ | _) | ⟨b, k⟩ | ⟨b, c, k⟩ | k
  · exact Or.inl ⟨rfl, s2 hp.1⟩
  · exact Or.inl ⟨rfl, s1 hp.1⟩
  · simp [LinkType.toLine, s5 hp.1]
  · simp [LinkType.toLine, s5 hp.1]
  · simp [LinkType.toLine, s5 hp.1]
  · simp [LinkType.toLine, s4 hp.1]
  · simp [LinkType.toLine, s3 hp.1]
  · simp [LinkType.toLine, s4 hp.1]
  · simp [LinkType.toLine, s3 hp.1]
  · have hs := hdeg b b k (Or.inl rfl)
    have h1 : SignType.sign (Causal.Flat.minkQ (C.pt : 𝕄)) = 1 := by
      cases b <;> exact s5 hp.1
    rw [h1]
    rcases four k hs with rfl | h4
    · simp [LinkType.toLine]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨k, h4, hs.1, Or.inr ⟨rfl, rfl⟩⟩))))))))
  · have hs := hdeg b c k (Or.inr rfl)
    have h1 : SignType.sign (Causal.Flat.minkQ (C.pt : 𝕄)) = 0 := by
      cases b <;> cases c <;> first | exact s3 hp.1 | exact s4 hp.1
    rw [h1]
    rcases four k hs with rfl | h4
    · simp [LinkType.toLine]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨k, h4, hs.1, Or.inl ⟨rfl, rfl⟩⟩))))))))
  · have hs := htriv k rfl
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨k, hs.2, hs.1, rfl, ?_⟩))))))))
    obtain ⟨h1, h2, -⟩ := hp
    rcases hr : HS.region C.pt with _ | _ | _ | _ | _
    · exact absurd hr h1
    · exact absurd hr h2
    · exact Or.inr (s5 hr)
    · exact Or.inl (s3 hr)
    · exact Or.inl (s4 hr)

end Kind

/-! ## 3. No future, no past -/

section Local

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {x : M}

/-- The local future and past of `x` in `U` grow with `U`. -/
theorem SingularChartStructure.futIn_mono {κ : ℝ} (A : SingularKStructure κ M)
    (R : KAmb 2 → KAmb 2 → Prop) {U V : Set M} (h : U ⊆ V) (x : M) :
    A.FutIn R U x ⊆ A.FutIn R V x ∧ A.PastIn R U x ⊆ A.PastIn R V x :=
  ⟨fun _ ⟨γ, h1, h2, h3⟩ => ⟨γ, h1, fun s hs => h (h2 s hs), h3⟩,
    fun _ ⟨γ, h1, h2, h3⟩ => ⟨γ, h1, fun s hs => h (h2 s hs), h3⟩⟩

/-- **« Has no future »** at `x`: in some neighbourhood `U` of `x`, no future time-like curve of `A`
starts from `x`. Then the same holds in every smaller neighbourhood (`futIn_mono`), and it is the same
as `I⁺(x) = ∅` (`hasNoFuture_iff_chronFuture`). -/
def SingularChartStructure.HasNoFuture {κ : ℝ} (A : SingularKStructure κ M) (x : M) : Prop :=
  ∃ U ∈ 𝓝 x, A.FutIn (KLt κ) U x = ∅

/-- **« Has no past »** at `x`: in some neighbourhood `U` of `x`, no future time-like curve of `A`
ends at `x`. -/
def SingularChartStructure.HasNoPast {κ : ℝ} (A : SingularKStructure κ M) (x : M) : Prop :=
  ∃ U ∈ 𝓝 x, A.PastIn (KLt κ) U x = ∅

/-- **« Has no future » is `I⁺(x) = ∅`** (l.1036–1037), for the curves of the whole spacetime, every `κ`:
`HasNoFuture` at `x` iff no future time-like curve of `A` starts from `x`, `HasNoPast` iff none ends at
`x`; and, at a point `x` that is not an interaction, the same for the curves of record through
interactions (`IsCurveV`, DEC-269 (c)). -/
theorem SingularChartStructure.hasNoFuture_iff_chronFuture {κ : ℝ} (A : SingularKStructure κ M)
    (x : M) :
    (A.HasNoFuture x ↔ A.chronFuture x = ∅) ∧ (A.HasNoPast x ↔ A.chronPast x = ∅) ∧
      (¬ A.IsInteraction x →
        (A.HasNoFuture x ↔ A.chronFutureV x = ∅) ∧ (A.HasNoPast x ↔ A.chronPastV x = ∅)) := by
  have hpre : ∀ {γ : ℝ → M}, A.IsCurve (KLt κ) γ → ∀ {s₀ : ℝ}, s₀ ∈ Icc (0 : ℝ) 1 →
      ∀ U ∈ 𝓝 (γ s₀), ∃ b > 0, b ≤ 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, |s - s₀| ≤ b → γ s ∈ U := by
    intro γ hγ s₀ hs₀ U hU
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 ((hγ.1 s₀ hs₀).preimage_mem_nhdsWithin hU)
    exact ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun s hs h' =>
      h ⟨(h'.trans (min_le_left _ _)).trans_lt (half_lt_self hδ), hs⟩⟩
  have hF : A.HasNoFuture x → A.chronFuture x = ∅ := by
    rintro ⟨U, hU, he⟩
    refine eq_empty_iff_forall_notMem.2 fun y ⟨γ, hγ, h0, _⟩ => ?_
    obtain ⟨b, hb, hb1, h⟩ := hpre hγ (left_mem_Icc.2 zero_le_one) U (h0 ▸ hU)
    have hmem : γ (0 + (b - 0) * 1) ∈ A.FutIn (KLt κ) U x :=
      ⟨_, hγ.comp_affine le_rfl hb hb1, fun s hs => h _
        ⟨by nlinarith [hs.1], by nlinarith [hs.1, hs.2]⟩
        (by rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]), by simpa using h0, rfl⟩
    rw [he] at hmem; exact hmem
  have hP : A.HasNoPast x → A.chronPast x = ∅ := by
    rintro ⟨U, hU, he⟩
    refine eq_empty_iff_forall_notMem.2 fun y ⟨γ, hγ, _, h0⟩ => ?_
    obtain ⟨b, hb, hb1, h⟩ := hpre hγ (right_mem_Icc.2 zero_le_one) U (h0 ▸ hU)
    have hmem : γ ((1 - b) + (1 - (1 - b)) * 0) ∈ A.PastIn (KLt κ) U x :=
      ⟨_, hγ.comp_affine (a := 1 - b) (by linarith) (by linarith) le_rfl, fun s hs => h _
        ⟨by nlinarith [hs.1], by nlinarith [hs.1, hs.2]⟩
        (by rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]), rfl, by
          show γ _ = x
          rw [← h0]; congr 1; ring⟩
    rw [he] at hmem; exact hmem
  obtain ⟨u1, -, u2, -⟩ := A.futIn_univ x
  refine ⟨⟨hF, fun h => ⟨univ, univ_mem, u1.trans h⟩⟩, ⟨hP, fun h => ⟨univ, univ_mem, u2.trans h⟩⟩,
    fun hx => ?_⟩
  have hN : {y | A.IsInteraction y}ᶜ ∈ 𝓝 x := A.isClosed_setOf_isInteraction.isOpen_compl.mem_nhds hx
  refine ⟨⟨fun h => subset_eq_empty (A.chronFutureV_subset x) (hF h), fun h => ⟨_, hN, ?_⟩⟩,
    ⟨fun h => subset_eq_empty (A.chronPastV_subset x) (hP h), fun h => ⟨_, hN, ?_⟩⟩⟩
  · refine subset_eq_empty ?_ h
    rintro y ⟨γ, h1, h2, h3⟩
    exact ⟨γ, (isCurveV_iff_of_not_interaction h2).2 h1, h3⟩
  · refine subset_eq_empty ?_ h
    rintro y ⟨γ, h1, h2, h3⟩
    exact ⟨γ, (isCurveV_iff_of_not_interaction h2).2 h1, h3⟩

/-- A set with `n` components is empty iff `n = 0`. -/
theorem eq_empty_iff_of_equiv_fin {X : Type*} [TopologicalSpace X] {S : Set X} {n : ℕ}
    (h : Nonempty (ConnectedComponents S ≃ Fin n)) : S = ∅ ↔ n = 0 := by
  constructor
  · rintro rfl
    obtain ⟨e⟩ := h
    by_contra hn
    obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe (e.symm ⟨0, Nat.pos_of_ne_zero hn⟩)
    exact y.2
  · rintro rfl
    exact eq_empty_of_equiv_fin_zero h

/-- **No future, no past, read on the line type** (`κ = −1`): at a point of line type `τ`, no future iff
`τ.futureCount = 0`, no past iff `τ.pastCount = 0`. -/
theorem SingularChartStructure.HasLineType.hasNoFuture_iff {τ : LineType}
    (h : A.HasLineType x τ) :
    (A.HasNoFuture x ↔ τ.futureCount = 0) ∧ (A.HasNoPast x ↔ τ.pastCount = 0) := by
  obtain ⟨L, _, C, Δ, ⟨φ, hx, hO, hφ⟩, rfl⟩ := h
  obtain ⟨ε₀, hε₀, hball, hc⟩ := A.chron_count_ball hx hO hφ C.hasType_linkType
  obtain ⟨hOpen, hmem, -, hbasis⟩ := SingularChartStructure.ballNbhd_spec hx hO hε₀ hball
  refine ⟨⟨?_, fun h0 => ?_⟩, ⟨?_, fun h0 => ?_⟩⟩
  · rintro ⟨U, hU, he⟩
    obtain ⟨ε, h1, h2, h3⟩ := hbasis U hU
    exact (eq_empty_iff_of_equiv_fin (hc ε h1 h2).1).1
      (subset_eq_empty (A.futIn_mono _ h3 x).1 he)
  · exact ⟨_, (hOpen ε₀).mem_nhds (hmem ε₀ hε₀), (eq_empty_iff_of_equiv_fin (hc ε₀ hε₀ le_rfl).1).2 h0⟩
  · rintro ⟨U, hU, he⟩
    obtain ⟨ε, h1, h2, h3⟩ := hbasis U hU
    exact (eq_empty_iff_of_equiv_fin (hc ε h1 h2).2).1
      (subset_eq_empty (A.futIn_mono _ h3 x).2 he)
  · exact ⟨_, (hOpen ε₀).mem_nhds (hmem ε₀ hε₀), (eq_empty_iff_of_equiv_fin (hc ε₀ hε₀ le_rfl).2).2 h0⟩

/-! ## 4. Non-connected in every small neighbourhood -/

/-- **A non-connected local future stays non-connected in every smaller neighbourhood** (`κ = −1`): if
`L` has at least two components of future, there is a neighbourhood `N` of `x` such that the local
future of `x` is not preconnected in any neighbourhood `U ⊆ N` of `x`; the same for the past. -/
theorem SingularChartStructure.IsSingLinePointVia.exists_nhds_notPreconnected {L : Type}
    [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} (h : A.IsSingLinePointVia x Δ) :
    (2 ≤ C.linkType.futureCount →
      ∃ N ∈ 𝓝 x, ∀ U ∈ 𝓝 x, U ⊆ N → ¬ IsPreconnected (A.FutIn (KLt (-1)) U x)) ∧
    (2 ≤ C.linkType.pastCount →
      ∃ N ∈ 𝓝 x, ∀ U ∈ 𝓝 x, U ⊆ N → ¬ IsPreconnected (A.PastIn (KLt (-1)) U x)) := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨φ, hx, hO, hφ⟩ := h
  obtain ⟨ε₀, hε₀, hball, hc⟩ := A.futIn_ball_eq_all hx hO hφ
  obtain ⟨-, -, -, hbasis⟩ := SingularChartStructure.ballNbhd_spec hx hO hε₀ hball
  obtain ⟨cF, cP⟩ := Δ.hypPart_count C.hasType_linkType
  -- the common argument
  have key : ∀ (H : Set (BiSusp L)) (F : Set M → Set M), ¬ IsPreconnected H →
      (∀ U V, U ⊆ V → F U ⊆ F V) →
      (∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ → φ.source ∩ φ ⁻¹' (suspCone H ∩ Susp.ball ε) ⊆
        F (φ.source ∩ φ ⁻¹' Susp.ball ε)) →
      (∀ U, U ⊆ φ.source → F U ⊆ U ∩ φ ⁻¹' suspCone H) →
      ∀ U ∈ 𝓝 x, U ⊆ φ.source → ¬ IsPreconnected (F U) := by
    intro H F hH hmono hsup hsub U hU hUs hpre
    obtain ⟨ε, h1, h2, h3⟩ := hbasis U hU
    apply hH
    have hdir : ContinuousOn (fun z => (φ z).dir) (F U) := fun z hz => by
      obtain ⟨hz1, q, ⟨hq1, hq2⟩, hq3⟩ := hsub U hUs hz
      have hpos : 0 < (φ z).r := by rw [← hq3]; exact hq2
      exact ((Susp.continuousAt_dir hpos).comp (φ.continuousAt (hUs hz1))).continuousWithinAt
    have himg : (fun z => (φ z).dir) '' F U = H := by
      ext σ
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨hz1, q, ⟨hq1, hq2⟩, hq3⟩ := hsub U hUs hz
        show (φ z).dir ∈ H
        rw [← hq3, Susp.dir_mk_of_pos hq2]; exact hq1
      · intro hσ
        have hε2 : 0 < ε / 2 := half_pos h1
        have hb : Susp.mk (σ, ε / 2) ∈ (Susp.ball ε : Set (Susp (BiSusp L))) :=
          half_lt_self h1.ne'
        have ht := hball (Susp.ball_mono h2 hb)
        refine ⟨φ.symm (Susp.mk (σ, ε / 2)), hmono _ _ h3 (hsup ε h1 h2
          ⟨φ.map_target ht, ?_⟩), ?_⟩
        · rw [mem_preimage, φ.right_inv ht]
          exact ⟨⟨(σ, ε / 2), ⟨hσ, hε2⟩, rfl⟩, hb⟩
        · show (φ (φ.symm _)).dir = σ
          rw [φ.right_inv ht, Susp.dir_mk_of_pos hε2]
    rw [← himg]
    exact hpre.image _ hdir
  have hN : φ.source ∈ 𝓝 x := φ.open_source.mem_nhds hx
  refine ⟨fun h2 => ⟨φ.source, hN, ?_⟩, fun h2 => ⟨φ.source, hN, ?_⟩⟩
  · exact key (Δ.hypPart true) (fun U => A.FutIn (KLt (-1)) U x)
      (not_isPreconnected_of_equiv_fin h2 cF) (fun U V hUV => (A.futIn_mono _ hUV x).1)
      (fun ε h1 h2 => (hc ε h1 h2).1.symm.subset)
      (fun U hU => (A.futIn_subset_of_vertex_all hx hO hφ hU).1)
  · exact key (Δ.hypPart false) (fun U => A.PastIn (KLt (-1)) U x)
      (not_isPreconnected_of_equiv_fin h2 cP) (fun U V hUV => (A.futIn_mono _ hUV x).2)
      (fun ε h1 h2 => (hc ε h1 h2).2.symm.subset)
      (fun U hU => (A.futIn_subset_of_vertex_all hx hO hφ hU).2)

end Local

/-! ## 5. Finite branched coverings -/

section FiniteCover

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A continuous, open and closed map with finite fibres is a complete spread** (`X` Hausdorff, `X` and
`Y` locally connected). -/
theorem isSpread_isCompleteSpread_of_finite [T2Space X] [LocallyConnectedSpace X]
    [LocallyConnectedSpace Y] {F : X → Y} (hc : Continuous F) (ho : IsOpenMap F)
    (hcl : IsClosedMap F) (hfin : ∀ y, (F ⁻¹' {y}).Finite) : IsSpread F ∧ IsCompleteSpread F := by
  constructor
  · refine isSpread_iff_of_locallyConnectedSpace.2 ⟨hc, fun x O hO hxO => ?_⟩
    have hfin' : (F ⁻¹' {F x} \ {x}).Finite := (hfin _).subset sdiff_subset
    obtain ⟨V, W, hV, hW, hxV, hW', hVW⟩ := SeparatedNhds.of_singleton_finset (x := x)
      (s := hfin'.toFinset) (by simp)
    have hsub : F ⁻¹' {F x} ⊆ (V ∩ O) ∪ W := fun z hz => by
      by_cases h : z = x
      · exact Or.inl (h ▸ ⟨hxV rfl, hxO⟩)
      · exact Or.inr (hW' (by simp only [Finite.coe_toFinset]; exact ⟨hz, h⟩))
    set U : Set Y := (F '' ((V ∩ O) ∪ W)ᶜ)ᶜ
    have hUo : IsOpen U :=
      (hcl _ ((hV.inter hO).union hW).isClosed_compl).isOpen_compl
    have hxU : F x ∈ U := fun ⟨z, hz, hzx⟩ => hz (hsub hzx)
    have hpre : F ⁻¹' U ⊆ (V ∩ O) ∪ W := fun z hz => by
      by_contra h
      exact hz ⟨z, h, rfl⟩
    refine ⟨U, hUo, hxU, ?_⟩
    have := isPreconnected_connectedComponentIn (F := F ⁻¹' U) (x := x)
    have h1 := this.subset_left_of_subset_union (hV.inter hO) hW
      (hVW.mono_left inter_subset_left) ((connectedComponentIn_subset _ _).trans hpre)
      ⟨x, mem_connectedComponentIn hxU, hxV rfl, hxO⟩
    exact h1.trans inter_subset_right
  · rw [isCompleteSpread_iff]
    intro e
    -- every component over a connected neighbourhood meets the fibre
    have hmeet : ∀ U, IsCNbhd e.base U → ∃ x ∈ e U, F x = e.base := by
      intro U hU
      obtain ⟨x, hx, hxe⟩ := e.isCompOf U hU
      have hpo : IsOpen (F ⁻¹' U) := hU.isOpen.preimage hc
      have h1 : IsOpen (F '' e U) := by rw [hxe]; exact ho _ hpo.connectedComponentIn
      have h2 : IsOpen (F ⁻¹' U \ e U) := by
        refine isOpen_iff_mem_nhds.2 fun z hz => ?_
        refine mem_of_superset (hpo.connectedComponentIn.mem_nhds
          (mem_connectedComponentIn hz.1)) fun w hw => ⟨connectedComponentIn_subset _ _ hw, ?_⟩
        intro hwe
        apply hz.2
        rw [hxe] at hwe ⊢
        rw [connectedComponentIn_eq hwe, ← connectedComponentIn_eq hw]
        exact mem_connectedComponentIn hz.1
      have h3 := (hcl _ h2.isClosed_compl).isOpen_compl
      by_contra hne
      push Not at hne
      have hxeU : x ∈ e U := hxe ▸ mem_connectedComponentIn hx
      obtain ⟨z, -, ⟨w, hw, hwz⟩, hz⟩ := hU.isPreconnected (F '' e U) _ h1 h3
        (fun y hy => by
          by_cases h : y ∈ F '' e U
          · exact Or.inl h
          · refine Or.inr fun ⟨w, hw, hwy⟩ => h ⟨w, ?_, hwy⟩
            by_contra hwe
            exact hw ⟨by rw [mem_preimage, hwy]; exact hy, hwe⟩)
        ⟨F x, hx, x, hxeU, rfl⟩
        ⟨e.base, hU.mem, fun ⟨w, hw, hwy⟩ => hne w (by
          by_contra hwe
          exact hw ⟨by rw [mem_preimage, hwy]; exact hU.mem, hwe⟩) hwy⟩
      exact hz ⟨w, fun h => h.2 hw, hwz⟩
    by_contra hcon
    push Not at hcon
    choose U hU hxU using hcon
    haveI : Fintype (F ⁻¹' {e.base}) := (hfin _).fintype
    obtain ⟨V, hV, hVo, hVc⟩ : ∃ V, V ⊆ ⋂ x : F ⁻¹' {e.base}, U x.1 ∧ IsOpen V ∧
        IsPreconnected V ∧ e.base ∈ V := by
      have hopen : IsOpen (⋂ x : F ⁻¹' {e.base}, U x.1) :=
        isOpen_iInter_of_finite fun x => (hU x.1).isOpen
      exact ⟨connectedComponentIn (⋂ x : F ⁻¹' {e.base}, U x.1) e.base,
        connectedComponentIn_subset _ _, hopen.connectedComponentIn,
        isPreconnected_connectedComponentIn,
        mem_connectedComponentIn (mem_iInter.2 fun x => (hU x.1).mem)⟩
    have hVn : IsCNbhd e.base V := ⟨hVo, hVc⟩
    obtain ⟨x, hx, hxb⟩ := hmeet V hVn
    exact hxU x (e.mono V (U x) hVn (hU x)
      (hV.trans (iInter_subset (fun x : F ⁻¹' {e.base} => U x.1) ⟨x, hxb⟩)) hx)

/-- A point with at most one preimage, adherent to the points with at least two, is a branch point. -/
theorem notMem_ordY_of_card {F : X → Y} {y : Y} (h1 : (F ⁻¹' {y}).Subsingleton)
    (h2 : y ∈ closure {z | ¬ (F ⁻¹' {z}).Subsingleton}) : y ∉ ordY F := by
  rintro ⟨U, hU, hyU, -, hev⟩
  obtain ⟨z, hzU, hz⟩ := mem_closure_iff.1 h2 U hU hyU
  apply hz
  -- a component is all of the preimage
  have hall : ∀ a ∈ F ⁻¹' U, ∃ w ∈ connectedComponentIn (F ⁻¹' U) a, F w = y := by
    intro a ha
    obtain ⟨e, he⟩ := hev a ha
    exact ⟨e.symm ⟨y, hyU⟩, (e.symm ⟨y, hyU⟩).2, by rw [← he, e.apply_symm_apply]⟩
  intro a ha b hb
  have haU : a ∈ F ⁻¹' U := by rw [mem_preimage, show F a = z from ha]; exact hzU
  have hbU : b ∈ F ⁻¹' U := by rw [mem_preimage, show F b = z from hb]; exact hzU
  obtain ⟨w, hw, hwy⟩ := hall a haU
  obtain ⟨w', hw', hwy'⟩ := hall b hbU
  obtain rfl : w = w' := h1 hwy hwy'
  have hba : b ∈ connectedComponentIn (F ⁻¹' U) a := by
    rw [connectedComponentIn_eq hw, ← connectedComponentIn_eq hw']
    exact mem_connectedComponentIn hbU
  obtain ⟨e, he⟩ := hev a haU
  have : e ⟨a, mem_connectedComponentIn haU⟩ = e ⟨b, hba⟩ :=
    Subtype.ext (by rw [he, he]; exact (show F a = z from ha).trans (show F b = z from hb).symm)
  exact congrArg Subtype.val (e.injective this)

end FiniteCover

/-! ## 6. The suspension of a finite branched covering -/

section SuspCover

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- The radial extension of an open surjective map is open. -/
theorem Susp.isOpenMap_map {F : S → T} (ho : IsOpenMap F) (hs : Function.Surjective F) :
    IsOpenMap (Susp.map F) := by
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxO, rfl⟩
  obtain ⟨q, rfl⟩ := Susp.mk_surjective x
  rcases eq_zero_or_pos q.2 with h | h
  · obtain ⟨ε, hε, hεO⟩ := Susp.exists_ball_subset_of_isOpen hO (Susp.mk_mem_O.2 h) hxO
    refine mem_of_superset ((Susp.isOpen_ball ε).mem_nhds
      (Susp.O_subset_ball hε ((Susp.map_mem_O_iff F).2 (Susp.mk_mem_O.2 h)))) fun y hy => ?_
    obtain ⟨⟨τ, r⟩, rfl⟩ := Susp.mk_surjective y
    obtain ⟨σ, rfl⟩ := hs τ
    exact ⟨Susp.mk (σ, r), hεO hy, rfl⟩
  · rw [Susp.map_mk, Susp.nhds_mk_of_pos (p := (F q.1, q.2)) h]
    have h1 : Susp.mk ⁻¹' O ∈ 𝓝 q := (hO.preimage Susp.continuous_mk).mem_nhds hxO
    have h2 := (ho.prodMap IsOpenMap.id).image_mem_nhds h1
    refine mem_map.2 (mem_of_superset h2 ?_)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨Susp.mk a, ha, rfl⟩

/-- The radial extension of a continuous map from a compact space is closed. -/
theorem Susp.isClosedMap_map [CompactSpace S] [T2Space (Susp T)] [WeaklyLocallyCompactSpace (Susp T)]
    {F : S → T} (hc : Continuous F) : IsClosedMap (Susp.map F) := by
  refine (isProperMap_iff_isCompact_preimage.2 ⟨Susp.continuous_map hc, fun K hK => ?_⟩).isClosedMap
  obtain ⟨R, hR⟩ := (hK.image Susp.continuous_r).bddAbove
  have hcpt : IsCompact (Susp.mk '' ((univ : Set S) ×ˢ Icc (0 : ℝ≥0) R)) :=
    (isCompact_univ.prod isCompact_Icc).image Susp.continuous_mk
  refine hcpt.of_isClosed_subset (hK.isClosed.preimage (Susp.continuous_map hc)) fun x hx => ?_
  obtain ⟨q, rfl⟩ := Susp.mk_surjective x
  exact ⟨q, ⟨trivial, zero_le, hR ⟨_, hx, rfl⟩⟩, rfl⟩

omit [TopologicalSpace S] [TopologicalSpace T] in
/-- The fibre of `susp(F)` over `[τ, r]`, `r > 0`, is that of `F` over `τ`, at radius `r`. -/
theorem Susp.preimage_map_singleton {F : S → T} {q : T × ℝ≥0} (hq : 0 < q.2) :
    Susp.map F ⁻¹' {Susp.mk q} = (fun σ => Susp.mk (σ, q.2)) '' (F ⁻¹' {q.1}) := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨σ, r⟩, rfl⟩ := Susp.mk_surjective x
    have h : Susp.mk (F σ, r) = Susp.mk q := hx
    have := Susp.eq_of_mk_eq_of_pos h.symm hq
    rw [this]
    exact ⟨σ, rfl, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    show Susp.mk (F σ, q.2) = Susp.mk q
    rw [show F σ = q.1 from hσ]

omit [TopologicalSpace S] [TopologicalSpace T] in
/-- `susp(F)` and `F` have the same number of preimages, off the vertex. -/
theorem Susp.card_preimage_map {F : S → T} {q : T × ℝ≥0} (hq : 0 < q.2) :
    Nat.card (Susp.map F ⁻¹' {Susp.mk q}) = Nat.card (F ⁻¹' {q.1}) := by
  rw [Susp.preimage_map_singleton hq]
  refine Nat.card_image_of_injective (fun a b h => ?_) _
  exact congrArg Prod.fst (Susp.eq_of_mk_eq_of_pos h hq)

omit [TopologicalSpace S] [TopologicalSpace T] in
/-- The vertex has one preimage under `susp(F)`. -/
theorem Susp.preimage_map_O [Nonempty S] {F : S → T} {y : Susp T}
    (hy : y ∈ (Susp.O : Set (Susp T))) :
    Susp.map F ⁻¹' {y} = {Susp.mk (Classical.arbitrary S, 0)} := by
  ext x
  constructor
  · intro hx
    refine Susp.eq_of_mem_O ((Susp.map_mem_O_iff F).1 ?_) rfl
    rw [show Susp.map F x = y from hx]; exact hy
  · rintro rfl
    exact Susp.eq_of_mem_O (Susp.mk_mem_O.2 rfl) hy

/-- `susp(F)` is a local homeomorphism over `U` off the vertex if `F` is one on `U`. -/
theorem Susp.isLocalHomeomorphOn_map {F : S → T} {U : Set S} (hF : IsLocalHomeomorphOn F U) :
    IsLocalHomeomorphOn (Susp.map F) (Susp.mk '' (U ×ˢ Ioi 0)) := by
  refine IsLocalHomeomorphOn.mk _ _ ?_
  rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
  obtain ⟨φ, hφ, hφF⟩ := hF q.1 hq1
  refine ⟨Susp.posChart φ, ⟨q, ⟨hφ, hq2⟩, rfl⟩, ?_⟩
  rintro _ ⟨a, ⟨ha1, ha2⟩, rfl⟩
  show Susp.mk (F a.1, a.2) = Susp.mk (φ a.1, a.2)
  rw [hφF]

end SuspCover

/-! ## 7. The κ-suspension of the `k`-fold cover -/

section KCover

variable {κ : ℝ}

/-- **A morphism of singular `(G, X)`-structures**: a continuous map with `𝒮 = F⁻¹(𝒮′)` which reads in
charts, near every regular point, as an element of `G` (as `GX.SingularHSStructure.IsMorphism`). -/
def SingularChartStructure.IsMorphism {G X M N : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [TopologicalSpace M] [TopologicalSpace N] (A : SingularChartStructure G X M)
    (B : SingularChartStructure G X N) (F : M → N) : Prop :=
  Continuous F ∧ (∀ x, F x ∈ B.sing ↔ x ∈ A.sing) ∧
    ∀ x, x ∉ A.sing → ∀ e ∈ A.atlas, x ∈ e.source → ∀ e' ∈ B.atlas, F x ∈ e'.source →
      ∃ g : G, ∀ᶠ y in 𝓝 x, e' (F y) = g • e y

variable {p : HS 2} {L L₁ : Type} [TopologicalSpace L] [TopologicalSpace L₁]
  {cs : ChartedSpace (Link p) L} {hcs : HasGroupoid L (gxGroupoid (GammaP p) (Link p))}
  {hL : IsCircle L} {cs₁ : ChartedSpace (Link p) L₁}
  {hcs₁ : HasGroupoid L₁ (gxGroupoid (GammaP p) (Link p))} {hL₁ : IsCircle L₁}

/-- Along a `k`-fold cover, with the developing data of `L` pulled back from `L₁`, the lifts of `𝔢(L)`
and `𝔢(L₁)` match up to an element of `SO₀(1,2)`. -/
theorem liftedSusp_map_eventually {pr : L → L₁} {k : ℕ}
    {Δ : (GammaLinkCircle.mk p cs hcs hL).DevData}
    {Δ₁ : (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).DevData}
    (hE : ∀ s, pr (Δ.E s) = Δ₁.E (k * s)) (hv : ∀ s, Δ.vlift s = Δ₁.vlift (k * s))
    {x : BiSusp L} {a : LiftedChart (BiSusp L)} (ha : a ∈ Δ.liftedSusp.atlas)
    (hxa : x ∈ a.chart.source) {b : LiftedChart (BiSusp L₁)} (hb : b ∈ Δ₁.liftedSusp.atlas)
    (hxb : BiSusp.map pr x ∈ b.chart.source) :
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 x,
      b.lift (BiSusp.map pr y) = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y) := by
  obtain ⟨c, W, hW, hl, rfl⟩ := ha
  obtain ⟨c₁, W₁, hW₁, hl₁, rfl⟩ := hb
  obtain ⟨q, hq, rfl⟩ := hxa
  obtain ⟨q', hq', hqq'⟩ := hxb
  have hmq : BiSusp.map pr (BiSusp.mk' q) = BiSusp.mk' (pr q.1, q.2) := BiSusp.map_mk pr q.1 q.2
  have hqe : q' = (pr q.1, q.2) :=
    BiSusp.mk'_injOn_regSet ⟨trivial, hq'.2⟩ ⟨trivial, hq.2⟩ (hqq'.trans hmq)
  have hc₁ : pr q.1 ∈ c₁.source := by
    have := hq'.1
    rwa [hqe] at this
  obtain ⟨s, hs, A, hA⟩ := hl q.1 hq.1
  obtain ⟨u, hu, A₁, hA₁⟩ := hl₁ (pr q.1) hc₁
  obtain ⟨n, hn⟩ := Δ₁.periodic.fiber (k * s) u (by rw [← hE, hs, hu])
  set G : GammaP p := A₁ * Δ₁.hol ^ n * A⁻¹ with hG
  have hev : ∀ᶠ s' in 𝓝 s, W₁ (pr (Δ.E s')) =
      ((G : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (W (Δ.E s')) := by
    have ht : Tendsto (fun s' : ℝ => k * s' + (n : ℝ)) (𝓝 s) (𝓝 u) := by
      rw [hn]
      exact ((continuous_const_mul _).add continuous_const).tendsto s
    have hA₁' := ht.eventually hA₁
    filter_upwards [hA, hA₁'] with s' h1 h2
    rw [hE, show Δ₁.E (k * s') = Δ₁.E (k * s' + n) by rw [Δ₁.periodic.add_int], h2,
      Δ₁.vlift_add_int n, ← hv, h1, hG, gammaP_coe_mul_apply, gammaP_coe_mul_apply,
      gammaP_coe_inv_apply]
  have hevσ : ∀ᶠ σ' in 𝓝 q.1, W₁ (pr σ') =
      ((G : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (W σ') := by
    rw [← hs]
    exact Δ.eventually_of_eventually_E hev
  refine ⟨(G : Causal.Flat.lorentz 2), ?_⟩
  rw [BiSusp.nhds_mk ⟨trivial, hq.2⟩, eventually_map]
  filter_upwards [continuous_fst.continuousAt.eventually hevσ] with q'' h2
  show suspVec p W₁ (BiSusp.map pr (BiSusp.mk q''.1 q''.2)) =
    ((G : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (suspVec p W (BiSusp.mk q''.1 q''.2))
  rw [BiSusp.map_mk, suspVec_mk, suspVec_mk, h2, arcVec_gammaP_pt]

/-- **`e(𝔢(L)) → e(𝔢(L₁))` is a morphism of singular κ-structures**, every `κ`, for a continuous
`pr : L → L₁` along which the developing data are pulled back (`exists_pullback`). -/
theorem kSusp_map_isMorphism (κ : ℝ) {pr : L → L₁} (hprc : Continuous pr) {k : ℕ}
    {Δ : (GammaLinkCircle.mk p cs hcs hL).DevData}
    {Δ₁ : (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).DevData}
    (hE : ∀ s, pr (Δ.E s) = Δ₁.E (k * s)) (hv : ∀ s, Δ.vlift s = Δ₁.vlift (k * s)) :
    (Δ.liftedSusp.kSuspStructure κ).IsMorphism (Δ₁.liftedSusp.kSuspStructure κ)
      (Susp.map (BiSusp.map pr)) := by
  refine ⟨Susp.continuous_map (BiSusp.continuous_map hprc), fun z => ?_,
    fun z hzs e he hze e' he' hze' => ?_⟩
  · obtain ⟨q, rfl⟩ := Susp.mk_surjective z
    show Susp.mk (BiSusp.map pr q.1, q.2) ∈ Δ₁.liftedSusp.kSuspSing ↔
      Susp.mk q ∈ Δ.liftedSusp.kSuspSing
    rcases eq_zero_or_pos q.2 with h0 | hq2
    · have e1 : Susp.mk (BiSusp.map pr q.1, q.2) ∈ (Susp.O : Set (Susp (BiSusp L₁))) :=
        Susp.mk_mem_O.2 h0
      have e2 : Susp.mk q ∈ (Susp.O : Set (Susp (BiSusp L))) := Susp.mk_mem_O.2 h0
      exact ⟨fun _ => Or.inl e2, fun _ => Or.inl e1⟩
    · rw [LiftedSingularHSStructure.mk_mem_kSuspSing_iff _ (q := (BiSusp.map pr q.1, q.2)) hq2,
        LiftedSingularHSStructure.mk_mem_kSuspSing_iff _ hq2]
      exact BiSusp.map_mem_poles_iff pr q.1
  · obtain ⟨a, ha, rfl⟩ := he
    obtain ⟨b, hb, rfl⟩ := he'
    rw [LiftedChart.kConeChart_source] at hze hze'
    obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hze
    obtain ⟨q', ⟨hq'1, hq'2⟩, hqq'⟩ := hze'
    have hq'e := Susp.eq_of_mk_eq_of_pos hqq' hq'2
    rw [hq'e] at hq'1
    obtain ⟨g, hg⟩ := liftedSusp_map_eventually hE hv ha hq1 hb hq'1
    exact ⟨kLinGroup κ 2 g, LiftedSingularHSStructure.kConeChart_map_eventually_eq κ hg hq2⟩

/-- The regular part of `e(𝔢(L))`. -/
theorem GammaLinkCircle.DevData.compl_kSusp_sing {L : Type*} [TopologicalSpace L]
    {C : GammaLinkCircle L} (Δ : C.DevData) (κ : ℝ) :
    (Δ.liftedSusp.kSuspStructure κ).singᶜ = Susp.mk '' ((BiSusp.poles L)ᶜ ×ˢ Ioi 0) :=
  Δ.liftedSusp.compl_kSuspSing

/-- **`e(𝔢(L))` is a `k`-branched cover of `e(𝔢(L₁))` along its singular line**: for a `k`-sheeted
covering `pr : L → L₁` of circles, `k ≠ 0`, such that `𝔢(L) → 𝔢(L₁)` is a branched covering and a local
homeomorphism off the apices, `Susp.map (BiSusp.map pr)` is a branched covering in gx's sense, possibly
branched over the singular line only and branched exactly there for `k ≥ 2`, `k`-to-one off it and
one-to-one over it. -/
theorem kSusp_kfold_branched_cover {pr : L → L₁} (hprc : IsCoveringMap pr)
    (hsurj : Function.Surjective pr) {k : ℕ} (hk : k ≠ 0) (hcard : ∀ y, Nat.card (pr ⁻¹' {y}) = k)
    (hlh : IsLocalHomeomorphOn (BiSusp.map pr) (BiSusp.poles L)ᶜ)
    (hbc : IsBranchedCovering (BiSusp.map pr))
    (Δ : (GammaLinkCircle.mk p cs hcs hL).DevData)
    (Δ₁ : (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).DevData) (κ : ℝ) :
    IsBranchedCovering (Susp.map (BiSusp.map pr)) ∧
      IsPossiblyBranchedOver (Susp.map (BiSusp.map pr)) (Δ₁.liftedSusp.kSuspStructure κ).sing ∧
      (2 ≤ k → branchingLocus (Susp.map (BiSusp.map pr)) =
        (Δ₁.liftedSusp.kSuspStructure κ).sing) ∧
      (∀ y ∉ (Δ₁.liftedSusp.kSuspStructure κ).sing,
        Nat.card (Susp.map (BiSusp.map pr) ⁻¹' {y}) = k) ∧
      (∀ y ∈ (Δ₁.liftedSusp.kSuspStructure κ).sing,
        Nat.card (Susp.map (BiSusp.map pr) ⁻¹' {y}) = 1) := by
  haveI : Nonempty L := (GammaLinkCircle.mk p cs hcs hL).nonempty
  haveI : Nonempty L₁ := (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).nonempty
  obtain ⟨φ⟩ := id hL
  obtain ⟨φ₁⟩ := id hL₁
  haveI : CompactSpace (BiSusp L) := (BiSusp.homeomorphSph2 φ).symm.compactSpace
  haveI : ConnectedSpace (BiSusp L) := (BiSusp.homeomorphSph2 φ).symm.surjective.connectedSpace
    (BiSusp.homeomorphSph2 φ).symm.continuous
  haveI : ConnectedSpace (BiSusp L₁) := (BiSusp.homeomorphSph2 φ₁).symm.surjective.connectedSpace
    (BiSusp.homeomorphSph2 φ₁).symm.continuous
  haveI : LocPathConnectedSpace (BiSusp L) := (BiSusp.isTopologicalSurface φ).locPathConnectedSpace
  haveI : LocPathConnectedSpace (BiSusp L₁) :=
    (BiSusp.isTopologicalSurface φ₁).locPathConnectedSpace
  have h3 : Susp (BiSusp L) ≃ₜ EuclideanSpace ℝ (Fin 3) := suspHomeoR3 (BiSusp.homeomorphSph2 φ)
  have h3' : Susp (BiSusp L₁) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    suspHomeoR3 (BiSusp.homeomorphSph2 φ₁)
  haveI : T2Space (Susp (BiSusp L)) := h3.isEmbedding.t2Space
  haveI : T2Space (Susp (BiSusp L₁)) := h3'.isEmbedding.t2Space
  haveI : LocallyCompactSpace (Susp (BiSusp L₁)) := h3'.isClosedEmbedding.locallyCompactSpace
  haveI : LocPathConnectedSpace (Susp (BiSusp L)) := h3.isOpenEmbedding.locPathConnectedSpace
  haveI : LocPathConnectedSpace (Susp (BiSusp L₁)) := h3'.isOpenEmbedding.locPathConnectedSpace
  haveI : ConnectedSpace (Susp (BiSusp L)) :=
    h3.symm.surjective.connectedSpace h3.symm.continuous
  haveI : FirstCountableTopology (Susp (BiSusp L₁)) := h3'.isInducing.firstCountableTopology
  set F := BiSusp.map pr with hF
  set P := Susp.map F with hP
  obtain ⟨-, hpb, hfr, hfp⟩ := isBranchedCovering_susp_map hL hL₁ hprc.continuous hsurj hk hcard hlh
  have hFs : Function.Surjective F := hbc.surjective
  have hFc : Continuous F := BiSusp.continuous_map hprc.continuous
  haveI : T2Space (BiSusp L₁) := BiSusp.t2Space_of_homeomorph φ₁
  have hFo : IsOpenMap F := by
    intro O hO
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hxO, rfl⟩
    by_cases hx : x ∈ BiSusp.poles L
    · -- one point over an apex, and `F` is closed
      have h1 := hfp (F x) ((BiSusp.map_mem_poles_iff pr x).2 hx)
      obtain ⟨a, ha⟩ := Nat.card_eq_one_iff_exists.1 h1
      refine mem_of_superset ((hFc.isClosedMap _ hO.isClosed_compl).isOpen_compl.mem_nhds ?_) ?_
      · rintro ⟨z, hz, hzx⟩
        have e : (⟨z, hzx⟩ : F ⁻¹' {F x}) = ⟨x, rfl⟩ := (ha _).trans (ha _).symm
        exact hz (by rw [show z = x from congrArg Subtype.val e]; exact hxO)
      · intro y hy
        obtain ⟨z, rfl⟩ := hFs y
        by_contra h
        exact hy ⟨z, fun hzO => h ⟨z, hzO, rfl⟩, rfl⟩
    · obtain ⟨e, hxe, hFe⟩ := hlh x hx
      refine mem_of_superset ((e.isOpen_image_source_inter hO).mem_nhds
        ⟨x, ⟨hxe, hxO⟩, by rw [hFe]⟩) ?_
      rintro _ ⟨z, ⟨-, hzO⟩, rfl⟩
      exact ⟨z, hzO, by rw [hFe]⟩
  have hc : Continuous P := Susp.continuous_map hFc
  have ho : IsOpenMap P := Susp.isOpenMap_map hFo hFs
  have hcl : IsClosedMap P := Susp.isClosedMap_map hFc
  have hs : Function.Surjective P := Susp.map_surjective hFs
  have hsing₁ : (Δ₁.liftedSusp.kSuspStructure κ).singᶜ = Susp.mk '' ((BiSusp.poles L₁)ᶜ ×ˢ Ioi 0) :=
    Δ₁.compl_kSusp_sing κ
  have hsing : (Δ.liftedSusp.kSuspStructure κ).singᶜ = Susp.mk '' ((BiSusp.poles L)ᶜ ×ˢ Ioi 0) :=
    Δ.compl_kSusp_sing κ
  set S₁ := (Δ₁.liftedSusp.kSuspStructure κ).sing
  set S₀ := (Δ.liftedSusp.kSuspStructure κ).sing
  have hreg : ∀ y ∉ S₁, Nat.card (P ⁻¹' {y}) = k := by
    intro y hy
    obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ : y ∈ Susp.mk '' ((BiSusp.poles L₁)ᶜ ×ˢ Ioi 0) := hsing₁ ▸ hy
    rw [Susp.card_preimage_map hq2]
    exact hfr q.1 hq1
  have hsg : ∀ y ∈ S₁, Nat.card (P ⁻¹' {y}) = 1 := by
    intro y hy
    obtain ⟨q, rfl⟩ := Susp.mk_surjective y
    rcases eq_zero_or_pos q.2 with h0 | h0
    · rw [Susp.preimage_map_O (Susp.mk_mem_O.2 h0)]
      exact Nat.card_unique
    · rw [Susp.card_preimage_map h0]
      exact hfp q.1 ((Δ₁.liftedSusp.mk_mem_kSuspSing_iff h0).1 hy)
  have hfin : ∀ y, (P ⁻¹' {y}).Finite := fun y => by
    have : Nat.card (P ⁻¹' {y}) ≠ 0 := by
      by_cases hy : y ∈ S₁
      · rw [hsg y hy]; exact one_ne_zero
      · rw [hreg y hy]; exact hk
    haveI := Nat.finite_of_card_ne_zero this
    exact Set.toFinite _
  have hpre : P ⁻¹' S₁ᶜ = S₀ᶜ := by
    ext x
    obtain ⟨q, rfl⟩ := Susp.mk_surjective x
    rw [mem_preimage, hsing₁, hsing]
    constructor
    · rintro ⟨a, ⟨ha1, ha2⟩, ha⟩
      have h : Susp.mk a = Susp.mk (F q.1, q.2) := ha
      have := Susp.eq_of_mk_eq_of_pos h ha2
      rw [this] at ha1 ha2
      exact ⟨q, ⟨fun h => ha1 ((BiSusp.map_mem_poles_iff pr q.1).2 h), ha2⟩, rfl⟩
    · rintro ⟨a, ⟨ha1, ha2⟩, ha⟩
      obtain rfl := Susp.eq_of_mk_eq_of_pos ha ha2
      exact ⟨(F a.1, a.2), ⟨fun h => ha1 ((BiSusp.map_mem_poles_iff pr a.1).1 h), ha2⟩, rfl⟩
  have hlh' : IsLocalHomeomorphOn P S₀ᶜ := by
    rw [hsing]; exact Susp.isLocalHomeomorphOn_map hlh
  have hcovOn : IsCoveringMapOn P S₁ᶜ := by
    refine hcl.isCoveringMapOn_of_openPartialHomeomorph (fun y _ => hfin y) fun x hx => ?_
    rw [hpre] at hx
    obtain ⟨ψ, hxψ, hψ⟩ := hlh' x hx
    exact ⟨ψ, hxψ, hψ.symm⟩
  have hmaps : MapsTo P S₀ᶜ S₁ᶜ := fun x hx => by rw [← hpre] at hx; exact hx
  have hres : hmaps.restrict P _ _ = S₁ᶜ.restrictPreimage P ∘
      Homeomorph.setCongr hpre.symm := funext fun _ => rfl
  have hcov : IsCoveringMap (hmaps.restrict P _ _) := hres ▸
    (hcovOn.isCoveringMap_restrictPreimage).comp_homeomorph _
  have hsurjR : Function.Surjective (hmaps.restrict P _ _) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨⟨x, by rw [← hpre]; exact hy⟩, rfl⟩
  have hX₁ : IsPortly S₀ᶜ := by
    rw [hsing]; exact Susp.isPortly_image_mk (BiSusp.isPortly_compl_poles φ)
  have hY₁ : IsPortly S₁ᶜ := by
    rw [hsing₁]; exact Susp.isPortly_image_mk (BiSusp.isPortly_compl_poles φ₁)
  obtain ⟨hsp, hcomp⟩ := isSpread_isCompleteSpread_of_finite hc ho hcl hfin
  obtain ⟨hY, -, -⟩ := spread_partial_covering hc hX₁ hY₁.isOpen hmaps hcov hsurjR
  have hB : IsBranchedCovering P :=
    ((complete_path_carac.{0} hsp hX₁ hY₁ hmaps hcov hsurjR).out 1 0).1 hcomp
  have hpbP : IsPossiblyBranchedOver P S₁ := fun z hz => by
    by_contra h0
    exact hz (hY h0)
  refine ⟨hB, hpbP, fun h2 => subset_antisymm hpbP fun y hy => ?_, hreg, hsg⟩
  refine notMem_ordY_of_card ?_ (closure_mono (fun z hz => ?_) (hY₁.dense y))
  · obtain ⟨a, ha⟩ := Nat.card_eq_one_iff_exists.1 (hsg y hy)
    exact fun u hu v hv => congrArg Subtype.val ((ha ⟨u, hu⟩).trans (ha ⟨v, hv⟩).symm)
  · intro hsub
    have h1 := hreg z hz
    haveI : Subsingleton (P ⁻¹' {z}) := hsub.coe_sort
    have : Nat.card (P ⁻¹' {z}) ≤ 1 := Finite.card_le_one_iff_subsingleton.2 this
    omega

end KCover

/-! ## 8. The spacetime `e(𝔢(L))` does not depend on the developing data -/

section Independent

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- The radial factor of the reparametrisation `t ↦ suspAngle a b t`. -/
def reparamRad (a b t : ℝ) : ℝ := √((Real.cos t + b * Real.sin t) ^ 2 + (a * Real.sin t) ^ 2)

/-- **The vector form of `GX.arcPt_eq_arcPt_suspAngle`**: for `u = α w + β p`, `α > 0`, the vector
`cos t p + sin t w` is the one through `u` at the angle `suspAngle α⁻¹ (−β/α) t`, times
`reparamRad α⁻¹ (−β/α) t`. -/
theorem reparamRad_smul_arcVec (p : HS 2) {w u : 𝕄} {α β : ℝ}
    (hα : 0 < α) (hu : u = α • w + β • (p : 𝕄)) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    reparamRad α⁻¹ (-β / α) t • arcVec p u (suspAngle α⁻¹ (-β / α) t) = arcVec p w t := by
  have hpos := suspAngle_sq_pos (inv_ne_zero hα.ne') (-β / α) t
  have hr := Real.sqrt_pos.2 hpos
  have hY : 0 ≤ α⁻¹ * Real.sin t :=
    mul_nonneg (inv_nonneg.2 hα.le) (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
  rw [arcVec, arcVec, suspAngle, cos_upAngle hpos, sin_upAngle hpos hY, hu, reparamRad]
  set r := √((Real.cos t + -β / α * Real.sin t) ^ 2 + (α⁻¹ * Real.sin t) ^ 2)
  match_scalars
  · field_simp
    ring
  · field_simp

/-- **`e(𝔢(L))` does not depend on the developing data**: for two developing data `Δ`, `Δ′` of `L` there
is a homeomorphism of `e(𝔢(L))`, fixing the vertex, which is an isomorphism of the singular κ-structures
of `Δ` and `Δ′` for every `κ` (the spacetime form of `GX.GammaLinkCircle.DevData.exists_isIso`). -/
theorem GammaLinkCircle.DevData.exists_kSusp_isIso (Δ Δ' : C.DevData) :
    ∃ Φ : Susp (BiSusp L) ≃ₜ Susp (BiSusp L),
      (∀ z, Φ z ∈ (Susp.O : Set (Susp (BiSusp L))) ↔ z ∈ (Susp.O : Set (Susp (BiSusp L)))) ∧
      ∀ κ : ℝ, (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ)
        Φ.toOpenPartialHomeomorph := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨φc⟩ := C.isCircle
  haveI : CompactSpace (BiSusp L) := (BiSusp.homeomorphSph2 φc).symm.compactSpace
  haveI : Nonempty (BiSusp L) := ⟨BiSusp.north L⟩
  -- 1. `Δ′` read along the covering of `Δ`
  obtain ⟨ψ, ε, -, hψ1, hψE⟩ := Δ'.periodic.exists_rel Δ.periodic
  have hEl := Δ.periodic.isCoveringMap.isLocalHomeomorph
  have hcomp : Δ'.E ∘ ψ = Δ.E := funext fun s => (hψE s).symm
  have hdev : C.IsDevAlong Δ.E (Δ'.d ∘ ψ) := hcomp ▸ Δ'.dev.comp_reparam ψ.continuous
  obtain ⟨A, hA, -⟩ := Δ.dev.existsUnique_eq_smul hEl hdev
  have hA' : ∀ s, Δ'.d (ψ s) = A • Δ.d s := hA
  have hrel : Δ'.hol ^ ε * A = A * Δ.hol := by
    obtain ⟨B, -, hB⟩ := Δ.dev.existsUnique_eq_smul hEl (Δ.dev.smul (A * Δ.hol))
    have e1 : ∀ s, (A * Δ.hol) • Δ.d s = (Δ'.hol ^ ε * A) • Δ.d s := fun s => by
      rw [mul_smul, ← Δ.d_add_one, ← hA', hψ1, Δ'.d_add_int, hA', mul_smul]
    exact (hB _ e1).trans (hB _ fun s => rfl).symm
  have hrel' : A⁻¹ * Δ'.hol ^ ε = Δ.hol * A⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, hrel, inv_mul_cancel_left]
  let u : ℝ → 𝕄 := fun s =>
    (((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ'.vlift (ψ s))
  have hu1 : ∀ s, u (s + 1) = ((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (u s) := fun s => by
    show (((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ'.vlift (ψ (s + 1))) =
      ((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        ((((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ'.vlift (ψ s)))
    rw [hψ1, Δ'.vlift_add_int, ← gammaP_coe_mul_apply, ← gammaP_coe_mul_apply, hrel']
  have huc : Continuous u := (LinearMap.continuous_of_finiteDimensional
    ((((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)).comp
      (Δ'.continuous_vlift.comp ψ.continuous)
  have hune : ∀ s, tpMk C.pt (u s) ≠ 0 := fun s => tpMk_gammaP_ne_zero _ (Δ'.tpMk_vlift_ne _)
  have hud : ∀ s, dirOf C.pt (u s) = dirOf C.pt (Δ.vlift s) := fun s => by
    show dirOf C.pt ((((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (Δ'.vlift (ψ s))) = _
    rw [dirOf_gammaP _ _ (Δ'.tpMk_vlift_ne _), Δ'.dirOf_vlift, hA', inv_smul_smul, Δ.dirOf_vlift]
  -- 2. the coefficients `u = α w + β p`
  let α : ℝ → ℝ := fun s => arcRatio C.pt (u s) (Δ.vlift s)
  let β : ℝ → ℝ := fun s => hsDual C.pt (u s - α s • Δ.vlift s)
  have hdec : ∀ s, u s = α s • Δ.vlift s + β s • (C.pt : 𝕄) := fun s =>
    eq_arcRatio_smul_add C.pt (hune s) (Δ.tpMk_vlift_ne s) (hud s)
  have hαpos : ∀ s, 0 < α s := fun s => arcRatio_pos _ (hune s) (Δ.tpMk_vlift_ne s)
  have hαc : Continuous α :=
    ((continuous_tpMk C.pt).comp huc).norm.div
      ((continuous_tpMk C.pt).comp Δ.continuous_vlift).norm
      fun s => norm_ne_zero_iff.2 (Δ.tpMk_vlift_ne s)
  have hβc : Continuous β :=
    (hsDual C.pt).continuous.comp (huc.sub (hαc.smul Δ.continuous_vlift))
  have hper : ∀ s, α (s + 1) = α s ∧ β (s + 1) = β s := fun s => by
    have h1 := hdec (s + 1)
    rw [hu1, hdec s, map_add, map_smul, map_smul, gammaP_coe_apply_pt,
      ← Δ.vlift_add_one] at h1
    have h2 := coeff_unique C.pt (Δ.tpMk_vlift_ne (s + 1)) h1
    exact ⟨h2.1.symm, h2.2.symm⟩
  obtain ⟨aL, haLc, haL⟩ := Δ.periodic.exists_descend hαc fun s => (hper s).1
  obtain ⟨bL, hbLc, hbL⟩ := Δ.periodic.exists_descend hβc fun s => (hper s).2
  have haLpos : ∀ σ, 0 < aL σ := fun σ => by
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    rw [haL]
    exact hαpos s
  let a : L → ℝ := fun σ => (aL σ)⁻¹
  let b : L → ℝ := fun σ => -bL σ / aL σ
  have hac : Continuous a := haLc.inv₀ fun σ => (haLpos σ).ne'
  have hbc : Continuous b := hbLc.neg.div haLc fun σ => (haLpos σ).ne'
  have hapos : ∀ σ, 0 < a σ := fun σ => inv_pos.2 (haLpos σ)
  -- 3. the radial factor
  let ρ' : BiSusp L → ℝ := BiSusp.lift (fun σ t => reparamRad (a σ) (b σ) t)
    (fun _ _ => by simp [reparamRad]) (fun _ _ => by simp [reparamRad])
  have hρ'c : Continuous ρ' := by
    refine BiSusp.continuous_lift _ _ ?_
    have h1 := hac.comp (continuous_fst (X := L) (Y := Icc (0 : ℝ) Real.pi))
    have h2 := hbc.comp (continuous_fst (X := L) (Y := Icc (0 : ℝ) Real.pi))
    have h3 : Continuous fun q : L × Icc (0 : ℝ) Real.pi => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    unfold reparamRad
    exact (((Real.continuous_cos.comp h3).add (h2.mul (Real.continuous_sin.comp h3))).pow 2 |>.add
      ((h1.mul (Real.continuous_sin.comp h3)).pow 2)).sqrt
  have hρ'pos : ∀ x, 0 < ρ' x := fun x => by
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
    exact Real.sqrt_pos.2 (suspAngle_sq_pos (hapos σ).ne' _ _)
  let ρ : BiSusp L → ℝ≥0 := fun x => ⟨ρ' x, (hρ'pos x).le⟩
  have hρc : Continuous ρ := hρ'c.subtype_mk _
  have hρpos : ∀ x, 0 < ρ x := hρ'pos
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := BiSusp L)) hρc.continuousOn
  obtain ⟨m', -, hm'⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := BiSusp L))
    hρc.continuousOn
  have hlo : ∀ x, ρ m ≤ ρ x := fun x => hm (mem_univ x)
  have hhi : ∀ x, ρ x ≤ ρ m' := fun x => hm' (mem_univ x)
  -- 4. the scaled lifted isomorphism
  have hscaled : Δ.liftedSusp.IsScaledLiftedIso Δ'.liftedSusp (BiSusp.reparamHomeo hac hbc hapos)
      ρ := by
    refine ⟨fun x => ?_, fun x hx e he hxe e' he' hxe' => ?_⟩
    · obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
      show BiSusp.reparam a b (BiSusp.mk σ t) ∈ BiSusp.poles L ↔ BiSusp.mk σ t ∈ BiSusp.poles L
      rw [BiSusp.reparam_mk]
      simp only [BiSusp.poles, mem_setOf_eq, BiSusp.ht_mk]
      rw [suspAngle_eq_zero_iff (hapos σ) _ t.2, suspAngle_eq_pi_iff (hapos σ) _ t.2]
    · obtain ⟨c, W, hW, hl, rfl⟩ := he
      obtain ⟨c', W', hW', hl', rfl⟩ := he'
      obtain ⟨q, hq, rfl⟩ := hxe
      set t' : Icc (0 : ℝ) Real.pi := ⟨suspAngle (a q.1) (b q.1) q.2, suspAngle_mem _ _ _⟩
      have hFq : BiSusp.reparam a b (BiSusp.mk' q) = BiSusp.mk' (q.1, t') :=
        BiSusp.reparam_mk a b q.1 q.2
      have hreg : (q.1, t') ∈ BiSusp.regSet (univ : Set L) := by
        refine ⟨trivial, lt_of_le_of_ne t'.2.1 fun h => ?_, lt_of_le_of_ne t'.2.2 fun h => ?_⟩
        · exact hq.2.1.ne' ((suspAngle_eq_zero_iff (hapos _) _ q.2.2).1 h.symm)
        · exact hq.2.2.ne ((suspAngle_eq_pi_iff (hapos _) _ q.2.2).1 h)
      obtain ⟨q', hq', hqq'⟩ := hxe'
      have hq'e : q' = (q.1, t') :=
        BiSusp.mk'_injOn_regSet ⟨trivial, hq'.2⟩ hreg (hqq'.trans hFq)
      have hσ' : q.1 ∈ c'.source := by
        have := hq'.1
        rwa [hq'e] at this
      obtain ⟨s, hs, B, hB⟩ := hl q.1 hq.1
      obtain ⟨s', hs', B', hB'⟩ := hl' q.1 hσ'
      have hs'' : Δ'.E (ψ s) = q.1 := by rw [← hψE]; exact hs
      obtain ⟨n, hn⟩ := Δ'.periodic.fiber (ψ s) s' (hs''.trans hs'.symm)
      set g : GammaP C.pt := B' * Δ'.hol ^ n * A * B⁻¹ with hg
      have hev : ∀ᶠ r in 𝓝 s, W' (Δ.E r) = aL (Δ.E r) •
          ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (W (Δ.E r)) + bL (Δ.E r) • (C.pt : 𝕄) := by
        have ht : Tendsto (fun r => ψ r + (n : ℝ)) (𝓝 s) (𝓝 s') := by
          rw [hn]
          exact (ψ.continuous.add continuous_const).tendsto s
        filter_upwards [hB, ht.eventually hB'] with r h1 h2
        have e1 : W' (Δ.E r) = W' (Δ'.E (ψ r + n)) := by rw [hψE, Δ'.periodic.add_int]
        have e2 : Δ'.vlift (ψ r) = ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (u r) :=
          (gammaP_coe_apply_inv A _).symm
        rw [e1, h2, Δ'.vlift_add_int, e2, hdec r, h1, haL, hbL, hg]
        simp only [map_add, map_smul, gammaP_coe_mul_apply, gammaP_coe_inv_apply,
          gammaP_coe_apply_pt]
      have hevσ : ∀ᶠ σ in 𝓝 q.1, W' σ = aL σ •
          ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (W σ) + bL σ • (C.pt : 𝕄) := by
        rw [← hs]
        exact Δ.eventually_of_eventually_E hev
      refine ⟨(g : Causal.Flat.lorentz 2), ?_⟩
      rw [BiSusp.nhds_mk ⟨trivial, hq.2⟩, eventually_map]
      filter_upwards [continuous_fst.continuousAt.eventually hevσ] with q'' h2
      show reparamRad (a q''.1) (b q''.1) q''.2 •
          suspVec C.pt W' (BiSusp.reparam a b (BiSusp.mk q''.1 q''.2)) =
        ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (arcVec C.pt (W q''.1) q''.2)
      rw [BiSusp.reparam_mk, suspVec_mk, ← arcVec_gammaP_pt]
      exact reparamRad_smul_arcVec C.pt (haLpos _) h2 q''.2.2
  refine ⟨_, fun z => ?_, fun κ => hscaled.kSusp_isIso κ hρc (hρpos m) hlo hhi⟩
  obtain ⟨q, rfl⟩ := Susp.mk_surjective z
  show ρ q.1 * q.2 = 0 ↔ q.2 = 0
  rw [mul_eq_zero, or_iff_right (hρpos _).ne']

/-- A point with link `𝔢(L)` for some developing data of `L` has it for all. -/
theorem SingularChartStructure.IsSingLinePointVia.of_devData {κ : ℝ} {M : Type*}
    [TopologicalSpace M] {A : SingularKStructure κ M} {x : M} {Δ : C.DevData}
    (h : A.IsSingLinePointVia x Δ) (Δ' : C.DevData) : A.IsSingLinePointVia x Δ' := by
  obtain ⟨φ, hx, hO, hφ⟩ := h
  obtain ⟨Φ, hΦ, hiso⟩ := Δ.exists_kSusp_isIso Δ'
  refine ⟨φ.trans Φ.toOpenPartialHomeomorph, ?_, (hΦ _).2 hO, hφ.trans (hiso κ)⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨hx, trivial⟩

end Independent

/-! ## 9. Degree `2m` as an `m`-branched cover of degree `2` -/

section Cover

/-- **`e(𝔢(L))` is an `m`-branched cover of `e(𝔢(L₁))` along the singular line, by `pr : L → L₁`**: `L` and
`L₁` are at the same `p`; `pr` is an `m`-sheeted covering; `𝔢(L) → 𝔢(L₁)` is a morphism and a branched
covering, branched exactly at the apices for `m ≥ 2`; `e(𝔢(L)) → e(𝔢(L₁))` is a morphism of singular
κ-structures for every `κ` and a branched covering, branched exactly along the singular line of
`e(𝔢(L₁))` for `m ≥ 2`, `m`-to-one off it and one-to-one over it. -/
structure GammaLinkCircle.DevData.IsBranchedCoverOf {L L₁ : Type} [TopologicalSpace L]
    [TopologicalSpace L₁] {C : GammaLinkCircle L} {C₁ : GammaLinkCircle L₁} (Δ : C.DevData)
    (Δ₁ : C₁.DevData) (m : ℕ) (pr : L → L₁) : Prop where
  pt_eq : C₁.pt = C.pt
  link_covering : IsCoveringMap pr
  link_card : ∀ y, Nat.card (pr ⁻¹' {y}) = m
  hs_morphism : Δ.suspStructure.IsMorphism Δ₁.suspStructure (BiSusp.map pr)
  hs_branched : IsBranchedCovering (BiSusp.map pr)
  hs_locus : 2 ≤ m → branchingLocus (BiSusp.map pr) = BiSusp.poles L₁
  morphism : ∀ κ : ℝ, (Δ.liftedSusp.kSuspStructure κ).IsMorphism (Δ₁.liftedSusp.kSuspStructure κ)
    (Susp.map (BiSusp.map pr))
  branched : IsBranchedCovering (Susp.map (BiSusp.map pr))
  locus : 2 ≤ m → ∀ κ : ℝ, branchingLocus (Susp.map (BiSusp.map pr)) =
    (Δ₁.liftedSusp.kSuspStructure κ).sing
  card_off : ∀ κ : ℝ, ∀ y ∉ (Δ₁.liftedSusp.kSuspStructure κ).sing,
    Nat.card (Susp.map (BiSusp.map pr) ⁻¹' {y}) = m
  card_on : ∀ κ : ℝ, ∀ y ∈ (Δ₁.liftedSusp.kSuspStructure κ).sing,
    Nat.card (Susp.map (BiSusp.map pr) ⁻¹' {y}) = 1

/-- The type of degree `2` of the same kind and sign, for the types with a degree `k ≥ 1`. -/
def LinkType.degreeTwo : LinkType → LinkType
  | .spacelike b _ => .spacelike b 2
  | .lightlike b c _ => .lightlike b c 2
  | .trivialHolonomy _ => .trivialHolonomy 2
  | t => t

/-- The line type of degree `2` of the same kind, for the types with a degree `k ≥ 1`. -/
def LineType.degreeTwo : LineType → LineType
  | .spacelike _ => .spacelike 2
  | .lightlike _ => .lightlike 2
  | .trivialHolonomy _ => .trivialHolonomy 2
  | τ => τ

theorem LinkType.toLine_degreeTwo (t : LinkType) : t.degreeTwo.toLine = t.toLine.degreeTwo := by
  rcases t with ⟨_ | _, a⟩ | _ | _ | _ | (_ | _) | (_ | _) | ⟨_ | _, k⟩ | ⟨_ | _, _ | _, k⟩ | k <;>
    rfl

/-- **Degree `2m` is an `m`-branched cover of degree `2`** (l.543; DEC-227): a circle `L` of a type `t` of
degree `2m`, `m ≥ 1`, covers a circle `L₁` of type `t.degreeTwo` (same kind, same sign), and for all
developing data `Δ₁` of `L₁`, which exist, there are developing data `Δ` of `L` with
`Δ.IsBranchedCoverOf Δ₁ m pr`. -/
theorem GammaLinkCircle.HasType.exists_branchedCover {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} {t : LinkType} (ht : C.HasType t) {m : ℕ} (hm : 1 ≤ m)
    (hd : t.degree = 2 * m) :
    ∃ (L₁ : Type) (_ : TopologicalSpace L₁) (C₁ : GammaLinkCircle L₁) (pr : L → L₁),
      C₁.HasType t.degreeTwo ∧ Nonempty C₁.DevData ∧
      ∀ Δ₁ : C₁.DevData, ∃ Δ : C.DevData, Δ.IsBranchedCoverOf Δ₁ m pr := by
  obtain ⟨θ, hθ, E, D, f, h, hp⟩ := id ht
  -- the lifted holonomy
  obtain ⟨hQ, g, hg, hfg⟩ : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄) ∧ ∃ g : GTilde, (∃ x, g x = x) ∧
      f = GTilde.delta ^ (2 * m : ℤ) * g := by
    have hnn : ∀ {p : HS 2}, HS.region p ≠ .hypPlus → HS.region p ≠ .hypMinus →
        0 ≤ Causal.Flat.minkQ (p : 𝕄) := fun {p} h1 h2 => by
      obtain ⟨-, -, s3, s4, s5⟩ := sign_minkQ_of_region (p := p)
      rcases hr : HS.region p with _ | _ | _ | _ | _
      · exact absurd hr h1
      · exact absurd hr h2
      · exact (sign_eq_one_iff.1 (s5 hr)).le
      · exact (sign_eq_zero_iff.1 (s3 hr)).ge
      · exact (sign_eq_zero_iff.1 (s4 hr)).ge
    rcases t with ⟨_ | _, a⟩ | _ | _ | _ | (_ | _) | (_ | _) | ⟨_ | _, k⟩ | ⟨_ | _, _ | _, k⟩ | k <;>
      simp only [LinkType.degree] at hd <;>
      first
      | (exfalso; omega)
      | (subst hd
         first
         | exact ⟨hnn hp.1 hp.2.1, 1, ⟨0, rfl⟩, by rw [mul_one]; exact hp.2.2⟩
         | (obtain ⟨hr, -, g, hg, -, hfg, -⟩ := hp
            exact ⟨hnn (by rw [hr]; decide) (by rw [hr]; decide), g, hg, hfg⟩))
  obtain ⟨L₁, _, cs₁, hcs₁, hL₁, E₁, D₁, g₁, pr, E', h₁, hg₁, hg₁m, -, -, hcov, hcard, -,
    hhyp, hpar, hsp, hsn, hlp, hln, hcover⟩ := bbsrem_degk_link_hs hθ h hQ hm hg hfg
  set C₁ : GammaLinkCircle L₁ := GammaLinkCircle.mk C.pt cs₁ hcs₁ hL₁
  have hsurj : Function.Surjective pr := fun y => by
    have := hcard y
    haveI : Nonempty (pr ⁻¹' {y}) := (Nat.card_pos_iff.1 (by omega)).1
    exact ⟨_, (Classical.arbitrary (pr ⁻¹' {y})).2⟩
  refine ⟨L₁, inferInstance, C₁, pr, ?_, C₁.nonempty_devData, fun Δ₁ => ?_⟩
  · have hpt : C₁.pt = C.pt := rfl
    -- the light-like signs, read on `g₁`
    have hpos : C₁.IsLightlikePositive → ∀ x, x ≤ g₁ x := by
      rintro ⟨-, θ₂, hθ₂, E₂, D₂, f₂, k₂, g₂, h₂, -, hg₂, -, hfg₂, hle₂⟩
      obtain ⟨-, κ, -, -, hf⟩ := h₂.relate hθ₂ hθ h₁
      have hgg := (factor_eq (GTilde.fixed_conj hg₂ κ) hg₁
        (GTilde.conj_delta_mul hfg₂ κ) hf.symm).2
      intro x; rw [← hgg]; exact GTilde.le_conj_apply hle₂ κ x
    have hneg : C₁.IsLightlikeNegative → ∀ x, g₁ x ≤ x := by
      rintro ⟨-, θ₂, hθ₂, E₂, D₂, f₂, k₂, g₂, h₂, -, hg₂, -, hfg₂, hge₂⟩
      obtain ⟨-, κ, -, -, hf⟩ := h₂.relate hθ₂ hθ h₁
      have hgg := (factor_eq (GTilde.fixed_conj hg₂ κ) hg₁
        (GTilde.conj_delta_mul hfg₂ κ) hf.symm).2
      intro x; rw [← hgg]; exact GTilde.conj_apply_le hge₂ κ x
    refine ⟨θ, hθ, E₁, D₁, _, h₁, ?_⟩
    rcases t with ⟨_ | _, a⟩ | _ | _ | _ | (_ | _) | (_ | _) | ⟨b, k⟩ | ⟨b, c, k⟩ | k
    iterate 9 simp only [LinkType.degree] at hd; exfalso; omega
    · obtain rfl : k = 2 * m := hd
      have hr : HS.region C.pt = .deSitter := by cases b <;> exact hp.1
      have hgh : GTilde.IsHyperbolic g := by
        cases b <;>
        · obtain ⟨-, -, g', hg', hh', hfg', -⟩ := hp
          rw [GTilde.isHyperbolic_iff_of_delta_mul hfg]
          rwa [← GTilde.isHyperbolic_iff_of_delta_mul hfg']
      have hh₁ := (hhyp (HS.mem_piece_iff_region.2 hr)).1 hgh
      cases b
      · exact ⟨hr, one_le_two, g₁, hg₁, hh₁, rfl, fun s hs =>
          (hsn.1 ht.isSpacelikeNegative).forall hθ h₁ hg₁ rfl s ((h₁.mem_iPlusL_iff s).2 hs)⟩
      · exact ⟨hr, one_le_two, g₁, hg₁, hh₁, rfl, fun s hs =>
          (hsp.1 ht.isSpacelikePositive).forall hθ h₁ hg₁ rfl s ((h₁.mem_iPlusL_iff s).2 hs)⟩
    · obtain rfl : k = 2 * m := hd
      have hr : HS.region C.pt = bdPiece b := by cases b <;> cases c <;> exact hp.1
      have hQ0 : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := by
        cases b <;> exact (HS.mem_piece_iff_region.2 hr).1
      have hgp : GTilde.IsParabolic g := by
        cases b <;> cases c <;>
        · obtain ⟨-, -, g', hg', hh', hfg', -⟩ := hp
          rw [GTilde.isParabolic_iff_of_delta_mul hfg]
          rwa [← GTilde.isParabolic_iff_of_delta_mul hfg']
      have hp₁ := (hpar hQ0).1 hgp
      cases c
      · have := hneg (hln.1 ht.isLightlikeNegative)
        cases b <;> exact ⟨hr, one_le_two, g₁, hg₁, hp₁, rfl, this⟩
      · have := hpos (hlp.1 ht.isLightlikePositive)
        cases b <;> exact ⟨hr, one_le_two, g₁, hg₁, hp₁, rfl, this⟩
    · obtain rfl : k = 2 * m := hd
      have hg1 : g = 1 := by
        have h' := hp.2.2
        rw [hfg] at h'
        exact mul_eq_left.1 h'
      have : g₁ = 1 := GTilde.eq_one_of_pow_eq_one (by omega) (hg₁m.trans hg1)
      exact ⟨hp.1, hp.2.1, by rw [this, mul_one]⟩
  · obtain ⟨Δ, hE, -, -, hv, hmor, hbr, -, hloc, -, -⟩ := hcover Δ₁
    have hk0 : m ≠ 0 := by omega
    have key := fun κ => kSusp_kfold_branched_cover (cs := C.atlas) (hcs := C.hasGroupoid)
      (hL := C.isCircle) hcov hsurj hk0 hcard hmor.isLocalHomeomorphOn hbr Δ Δ₁ κ
    exact ⟨Δ, ⟨rfl, hcov, hcard, hmor, hbr, hloc,
      fun κ => kSusp_map_isMorphism (cs := C.atlas) (hcs := C.hasGroupoid) (hL := C.isCircle)
        κ hcov.continuous hE hv,
      (key 0).1, fun h2 κ => (key κ).2.2.1 h2, fun κ => (key κ).2.2.2.1,
      fun κ => (key κ).2.2.2.2⟩⟩

end Cover

/-! ## 10. The proposition -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **The counts characterize the degree-`0` types**: for a listed pair `(τ, s)`, `s = −1` iff `τ` is
time-like; for `s = 1` the pairs `(futureCount, pastCount)` with a zero are `(0, ≠ 0)`, `(≠ 0, 0)`,
`(0, 0)`, exactly at the future BTZ-like, past BTZ-like and Misner types; for `s = 0` they are
`(0, ≠ 0)` and `(≠ 0, 0)`, exactly at the two extreme BTZ-like types. -/
theorem LineType.count_iff {τ : LineType} {s : SignType} (h : τ.IsListed s) :
    (τ = .timelike ↔ s = -1) ∧
    (τ = .btzFuture ↔ s = 1 ∧ τ.futureCount = 0 ∧ τ.pastCount ≠ 0) ∧
    (τ = .btzPast ↔ s = 1 ∧ τ.pastCount = 0 ∧ τ.futureCount ≠ 0) ∧
    (τ = .extremeBTZ true ↔ s = 0 ∧ τ.futureCount = 0) ∧
    (τ = .extremeBTZ false ↔ s = 0 ∧ τ.pastCount = 0) ∧
    (τ = .misner ↔ s = 1 ∧ τ.futureCount = 0 ∧ τ.pastCount = 0) ∧
    (τ.futureCount = 0 ∧ τ.pastCount = 0 → τ = .misner) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, hk, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨k, hk, -, rfl, rfl | rfl⟩
  iterate 8 simp [LineType.futureCount, LineType.pastCount]
  all_goals
    have hk2 : (k / 2).toNat ≠ 0 := by omega
    simp [LineType.futureCount, LineType.pastCount, hk2]

/-- A line type of degree `k ≥ 4` has `k/2` components of future and `k/2` of past. -/
theorem LineType.count_of_degree {τ : LineType} {k : ℤ} (hk : 4 ≤ k) (h : τ.degree = k) :
    τ.futureCount = (k / 2).toNat ∧ τ.pastCount = (k / 2).toNat := by
  rcases τ with _ | j | j | _ | _ | b | _ | j <;> simp only [LineType.degree] at h <;>
    first
    | (exfalso; omega)
    | (subst h; exact ⟨rfl, rfl⟩)

/-- **The classification of the singular lines** (`bbsprop:classising`, l.531–546), for a singular line `ℓ`
of a singular AdS spacetime (`κ = −1`; only the singular structure `A` on `M` is used). There are a line type `τ` and a sign `s` such that:
* at every point of `ℓ`, `τ` is the only line type and `s` the only kind; `(τ, s)` is in the list
  (`GX.LineType.IsListed`); `τ` is time-like iff `s = −1`, and then all links along `ℓ` have one cone
  angle `θ > 0`;
* at every `x ∈ ℓ`: `τ` is future BTZ-like iff `s = 1` and `x` has no future but a past; past BTZ-like
  iff `s = 1` and `x` has no past but a future; future (past) extreme BTZ-like iff `s = 0` and `x` has
  no future (no past); Misner iff `s = 1` and `x` has no future and no past; and only a Misner line has
  neither;
* if `τ` is Misner, every neighbourhood of every `x ∈ ℓ` contains a closed time-like curve;
* if `τ` has degree `k ≥ 4`, then at every `x ∈ ℓ` the local future and the local past are not connected
  in any small neighbourhood of `x`; and every link `L` of `x` covers a circle `L₁` of degree `2`, of the
  same kind and sign, such that for all developing data `Δ₁` of `L₁`, the singular line of `e(𝔢(L₁))`
  has type `τ.degreeTwo` and kind `s`, and `e(𝔢(L))`, with some developing data for which it is a local
  model at `x`, is a `k/2`-branched cover of `e(𝔢(L₁))` (`IsBranchedCoverOf`);
* for every local model `φ` at every `x ∈ ℓ` and every small `ε`, in the open neighbourhood
  `U_ε = φ.source ∩ φ⁻¹{r < ε}` of `x` (a basis at `x`), the local future has `τ.futureCount`
  components and the local past `τ.pastCount`: `(1, 1)` time-like and degree `2`, `(0, 1)` and `(1, 0)`
  future and past BTZ-like, extreme or not, `(0, 0)` Misner, `(k/2, k/2)` in degree `k`.
As `ℓ` is not empty, `τ` and `s` are unique. -/
theorem SingularChartStructure.IsSingularLine.bbsprop_classising_printed {ℓ : Set M}
    (hℓ : A.IsSingularLine ℓ) :
    ∃ (τ : LineType) (s : SignType),
      (∀ x ∈ ℓ, ∀ τ', A.HasLineType x τ' ↔ τ' = τ) ∧
      (∀ x ∈ ℓ, ∀ s', A.HasLinkSign x s' ↔ s' = s) ∧
      τ.IsListed s ∧
      (τ = .timelike ↔ s = -1) ∧
      (τ = .timelike → ∃ θ : ℝ, 0 < θ ∧ ∀ x ∈ ℓ, ∀ (L : Type) (_ : TopologicalSpace L)
        (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia x Δ → C.coneAngle = θ) ∧
      (∀ x ∈ ℓ,
        (τ = .btzFuture ↔ s = 1 ∧ A.HasNoFuture x ∧ ¬ A.HasNoPast x) ∧
        (τ = .btzPast ↔ s = 1 ∧ A.HasNoPast x ∧ ¬ A.HasNoFuture x) ∧
        (τ = .extremeBTZ true ↔ s = 0 ∧ A.HasNoFuture x) ∧
        (τ = .extremeBTZ false ↔ s = 0 ∧ A.HasNoPast x) ∧
        (τ = .misner ↔ s = 1 ∧ A.HasNoFuture x ∧ A.HasNoPast x) ∧
        (A.HasNoFuture x ∧ A.HasNoPast x → τ = .misner)) ∧
      (τ = .misner → ∀ x ∈ ℓ, ∀ U ∈ 𝓝 x,
        ∃ Γ : ℝ → M, A.IsClosedCurve (KLt (-1)) Γ ∧ ∀ r, Γ r ∈ U) ∧
      (∀ k : ℤ, 4 ≤ k → τ.degree = k → ∀ x ∈ ℓ,
        (∃ N ∈ 𝓝 x, ∀ U ∈ 𝓝 x, U ⊆ N →
          ¬ IsPreconnected (A.FutIn (KLt (-1)) U x) ∧
          ¬ IsPreconnected (A.PastIn (KLt (-1)) U x)) ∧
        ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ₀ : C.DevData),
          A.IsSingLinePointVia x Δ₀ →
          ∃ (L₁ : Type) (_ : TopologicalSpace L₁) (C₁ : GammaLinkCircle L₁) (pr : L → L₁),
            C₁.linkType = C.linkType.degreeTwo ∧ Nonempty C₁.DevData ∧
            ∀ Δ₁ : C₁.DevData,
              (∀ y ∈ (Δ₁.liftedSusp.kSuspStructure (-1)).sing,
                (Δ₁.liftedSusp.kSuspStructure (-1)).HasLineType y τ.degreeTwo ∧
                (Δ₁.liftedSusp.kSuspStructure (-1)).HasLinkSign y s) ∧
              ∃ Δ : C.DevData, A.IsSingLinePointVia x Δ ∧
                Δ.IsBranchedCoverOf Δ₁ (k / 2).toNat pr) ∧
      (∀ x ∈ ℓ, ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
        (φ : OpenPartialHomeomorph M (Susp (BiSusp L))), x ∈ φ.source →
        φ x ∈ (Susp.O : Set (Susp (BiSusp L))) →
        A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ →
        ∃ ε₀ > 0, (∀ N ∈ 𝓝 x, ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ ε₀ ∧ φ.source ∩ φ ⁻¹' Susp.ball ε ⊆ N) ∧
          ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
            IsOpen (φ.source ∩ φ ⁻¹' Susp.ball ε) ∧ x ∈ φ.source ∩ φ ⁻¹' Susp.ball ε ∧
            Nonempty (ConnectedComponents
              (A.FutIn (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x) ≃ Fin τ.futureCount) ∧
            Nonempty (ConnectedComponents
              (A.PastIn (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x) ≃ Fin τ.pastCount)) := by
  obtain ⟨x₀, hx₀⟩ := hℓ.1.1
  obtain ⟨-, L₀, _, C₀, Δ₀, h₀⟩ := hℓ.2.2 x₀ hx₀
  have hT₀ : A.HasLineType x₀ C₀.linkType.toLine := ⟨L₀, inferInstance, C₀, Δ₀, h₀, rfl⟩
  have hS₀ : A.HasLinkSign x₀ (SignType.sign (Causal.Flat.minkQ (C₀.pt : 𝕄))) :=
    ⟨L₀, inferInstance, C₀, Δ₀, h₀, rfl⟩
  have hlist := C₀.hasType_linkType.isListed
  set τ := C₀.linkType.toLine with hτ
  set s := SignType.sign (Causal.Flat.minkQ (C₀.pt : 𝕄)) with hs
  have hT : ∀ x ∈ ℓ, A.HasLineType x τ := fun x hx => hℓ.hasLineType hx₀ hx hT₀
  have hS : ∀ x ∈ ℓ, A.HasLinkSign x s := fun x hx => hℓ.hasLinkSign hx₀ hx hS₀
  have hTL : ∀ x ∈ ℓ, ∀ {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData},
      A.IsSingLinePointVia x Δ → C.linkType.toLine = τ := fun x hx _ _ _ _ h =>
    (h.hasLineType_iff τ).1 (hT x hx)
  have hSL : ∀ x ∈ ℓ, ∀ {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData},
      A.IsSingLinePointVia x Δ → SignType.sign (Causal.Flat.minkQ (C.pt : 𝕄)) = s :=
    fun x hx _ _ _ _ h => (h.hasLinkSign_iff s).1 (hS x hx)
  obtain ⟨c1, c2⟩ := LineType.count_iff hlist
  have hF : ∀ x ∈ ℓ, (A.HasNoFuture x ↔ τ.futureCount = 0) ∧
      (A.HasNoPast x ↔ τ.pastCount = 0) := fun x hx => (hT x hx).hasNoFuture_iff
  refine ⟨τ, s, fun x hx τ' => ⟨fun h => h.unique (hT x hx), fun h => h ▸ hT x hx⟩,
    fun x hx s' => ⟨?_, fun h => h ▸ hS x hx⟩, hlist, c1, fun hτt => ?_, fun x hx => ?_,
    fun hm x hx U hU => ?_, fun k hk hdeg x hx => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨L, _, C, Δ, h, rfl⟩
    exact hSL x hx h
  · have hneg₀ : Causal.Flat.minkQ (C₀.pt : 𝕄) < 0 := sign_eq_neg_one_iff.1 (c1.1 hτt)
    refine ⟨C₀.coneAngle, GammaLinkCircle.coneAngle_pos_of_timelike hneg₀, ?_⟩
    have key : ∀ x ∈ ℓ, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L)
        (Δ : C.DevData), A.IsSingLinePointVia x Δ ∧ C.coneAngle = C₀.coneAngle := by
      intro x hx
      refine hℓ.const_of_unique (fun z θ => ∃ (L : Type) (_ : TopologicalSpace L)
        (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia z Δ ∧ C.coneAngle = θ)
        ?_ ?_ ?_ hx₀ hx ⟨L₀, inferInstance, C₀, Δ₀, h₀, rfl⟩
      · rintro z θ ⟨L, _, C, Δ, h, hθ⟩
        filter_upwards [h.eventually] with y hy hys
        exact ⟨L, inferInstance, C, Δ, hy hys, hθ⟩
      · intro z hz
        obtain ⟨-, L, _, C, Δ, h⟩ := hℓ.2.2 z hz
        exact ⟨_, L, inferInstance, C, Δ, h, rfl⟩
      · rintro z hz θ θ' ⟨L, _, C, Δ, h, rfl⟩ ⟨L', _, C', Δ', h', rfl⟩
        exact (h.coneAngle_eq_of_timelike h' (sign_eq_neg_one_iff.1
          ((hSL z hz h').trans (c1.1 hτt)))).1
    intro x hx L _ C Δ h
    obtain ⟨L', _, C', Δ', h', e⟩ := key x hx
    exact ((h.coneAngle_eq_of_timelike h' (sign_eq_neg_one_iff.1
      ((hSL x hx h').trans (c1.1 hτt)))).1).trans e
  · rw [(hF x hx).1, (hF x hx).2]
    exact c2
  · exact ((hm ▸ hT x hx : A.HasLineType x .misner).exists_closedCurve_of_misner hU).1
  · obtain ⟨-, L, _, C, Δ, h⟩ := hℓ.2.2 x hx
    obtain ⟨n1, n2⟩ := LineType.count_of_degree hk hdeg
    have h2 : 2 ≤ (k / 2).toNat := by omega
    obtain ⟨p1, p2⟩ := h.exists_nhds_notPreconnected
    obtain ⟨N₁, hN₁, h₁⟩ := p1 (by rw [LinkType.futureCount, hTL x hx h, n1]; exact h2)
    obtain ⟨N₂, hN₂, h₂⟩ := p2 (by rw [LinkType.pastCount, hTL x hx h, n2]; exact h2)
    exact ⟨N₁ ∩ N₂, inter_mem hN₁ hN₂, fun U hU hUN =>
      ⟨h₁ U hU (hUN.trans inter_subset_left), h₂ U hU (hUN.trans inter_subset_right)⟩⟩
  · intro L _ C Δ' h
    have hd : C.linkType.degree = k := by rw [← LinkType.degree_toLine, hTL x hx h, hdeg]
    have hev : Even k := by
      rcases hlist with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ |
        ⟨h', -⟩ | ⟨j, -, he, ⟨h', -⟩ | ⟨h', -⟩⟩ | ⟨j, -, he, h', -⟩ <;> rw [h'] at hdeg <;>
        simp only [LineType.degree] at hdeg <;> first | (exfalso; omega) | exact hdeg ▸ he
    have hm2 : k = 2 * ((k / 2).toNat : ℤ) := by obtain ⟨j, rfl⟩ := hev; omega
    obtain ⟨L₁, _, C₁, pr, hC₁, hne, hcov⟩ := C.hasType_linkType.exists_branchedCover
      (m := (k / 2).toNat) (by omega) (hd.trans hm2)
    refine ⟨L₁, inferInstance, C₁, pr, GammaLinkCircle.hasType_iff.1 hC₁, hne, fun Δ₁ => ?_⟩
    obtain ⟨Δ, hΔ⟩ := hcov Δ₁
    refine ⟨fun y hy => ?_, Δ, h.of_devData Δ, hΔ⟩
    haveI : Nonempty L₁ := C₁.nonempty
    rw [Δ₁.kSuspStructure_sing_eq] at hy
    obtain ⟨r, rfl⟩ := hy
    have hv := Δ₁.isSingLinePointVia_singLine (-1) r
    refine ⟨(hv.hasLineType_iff _).2 ?_, (hv.hasLinkSign_iff _).2 ?_⟩
    · rw [GammaLinkCircle.hasType_iff.1 hC₁, LinkType.toLine_degreeTwo, hTL x hx h]
    · rw [hΔ.pt_eq]; exact hSL x hx h
  · intro x hx L _ C Δ φ hxφ hO hφ
    obtain ⟨ε₀, hε₀, hball, hc⟩ := A.chron_count_ball hxφ hO hφ C.hasType_linkType
    obtain ⟨hOpen, hmem, -, hbasis⟩ := SingularChartStructure.ballNbhd_spec hxφ hO hε₀ hball
    have e := hTL x hx (Δ := Δ) ⟨φ, hxφ, hO, hφ⟩
    refine ⟨ε₀, hε₀, hbasis, fun ε h1 h2 => ⟨hOpen ε, hmem ε h1, ?_, ?_⟩⟩
    · have := (hc ε h1 h2).1; rwa [LinkType.futureCount, e] at this
    · have := (hc ε h1 h2).2; rwa [LinkType.pastCount, e] at this

/-- **What the printed « space-like, but has no future » gives** (l.538–539): at a point of a singular
line of space-like kind, no future iff the line is future BTZ-like **or Misner**; no past iff it is past
BTZ-like or Misner. -/
theorem SingularChartStructure.IsSingularLine.hasNoFuture_iff_of_spacelike {ℓ : Set M}
    (hℓ : A.IsSingularLine ℓ) {x : M} (hx : x ∈ ℓ) (hs : A.HasLinkSign x 1) :
    (A.HasNoFuture x ↔ A.HasLineType x .btzFuture ∨ A.HasLineType x .misner) ∧
      (A.HasNoPast x ↔ A.HasLineType x .btzPast ∨ A.HasLineType x .misner) := by
  obtain ⟨τ, s, h1, h2, -, -, -, h3, -⟩ := hℓ.bbsprop_classising_printed
  obtain ⟨a, b, -, -, c, -⟩ := h3 x hx
  have e := (h2 x hx 1).1 hs
  simp only [← e, true_and] at a b c
  rw [h1 x hx, h1 x hx, h1 x hx, eq_comm (a := LineType.btzFuture), eq_comm (a := LineType.misner),
    eq_comm (a := LineType.btzPast), a, b, c]
  constructor <;> tauto

end Main

/-! ## 11. Every listed type occurs -/

section Occurrence

/-- Every entry of the list is the line type and the sign of some `(Γ_p, ℓ(p))`-circle. -/
theorem exists_linkType_of_isListed {τ : LineType} {s : SignType} (h : τ.IsListed s) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.linkType.toLine = τ ∧ SignType.sign (Causal.Flat.minkQ (C.pt : 𝕄)) = s := by
  have hreg : ∀ k : HSPiece, HS.region (HS.base (d := 2) (by norm_num) k) = k := fun k =>
    HS.mem_piece_iff_region.1 (HS.base_mem (d := 2) (by norm_num) k)
  have hds := HS.base_mem (d := 2) (by norm_num) .deSitter
  obtain ⟨-, -, s3, -, -⟩ := sign_minkQ_of_region (p := HS.base (d := 2) (by norm_num) .bdPlus)
  obtain ⟨-, -, -, s4, -⟩ := sign_minkQ_of_region (p := HS.base (d := 2) (by norm_num) .bdMinus)
  obtain ⟨-, -, -, -, s5⟩ := sign_minkQ_of_region (p := HS.base (d := 2) (by norm_num) .deSitter)
  have s3 := s3 (hreg _)
  have s4 := s4 (hreg _)
  have s5 := s5 (hreg _)
  have fin : ∀ {p : HS 2} {t : LinkType}, (∃ (L : Type) (_ : TopologicalSpace L)
      (C : GammaLinkCircle L), C.pt = p ∧ C.HasType t) → t.toLine = τ →
      SignType.sign (Causal.Flat.minkQ (p : 𝕄)) = s →
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
        C.linkType.toLine = τ ∧ SignType.sign (Causal.Flat.minkQ (C.pt : 𝕄)) = s := by
    rintro p t ⟨L, _, C, rfl, hC⟩ h1 h2
    exact ⟨L, inferInstance, C, by rw [GammaLinkCircle.hasType_iff.1 hC, h1], h2⟩
  have triv : ∀ (p : HS 2) (k : ℤ), HS.region p ≠ .hypPlus → HS.region p ≠ .hypMinus → 2 ≤ k →
      Even k → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
        C.HasType (.trivialHolonomy k) := by
    intro p k h1 h2 hk hev
    obtain ⟨θ, hθ⟩ := exists_isOrientedTangent p
    obtain ⟨L, _, cs, hcs, hL, E, D, -, hd, -⟩ :=
      exists_kfold_cover_regular p θ (k := (k / 2).toNat) (by omega)
    have e : (2 * ((k / 2).toNat : ℤ)) = k := by obtain ⟨j, rfl⟩ := hev; omega
    exact ⟨L, inferInstance, ⟨p, cs, hcs, hL⟩, rfl, θ, hθ, E, D, _, hd, h1, h2, by rw [e]⟩
  have deg : ∀ k : ℤ, 2 ≤ k → Even k → 1 ≤ (k / 2).toNat ∧ (2 * ((k / 2).toNat : ℤ)) = k := by
    rintro k hk ⟨j, rfl⟩; omega
  have sl : ∀ k : ℤ, 2 ≤ k → Even k → ∃ (L : Type) (_ : TopologicalSpace L)
      (C : GammaLinkCircle L), C.pt = HS.base (d := 2) (by norm_num) .deSitter ∧
        C.HasType (.spacelike true k) := fun k hk he => by
    obtain ⟨h1, h2⟩ := deg k hk he
    have := (exists_hasType_listed.1 _ hds).2 true (k / 2).toNat h1
    rwa [h2] at this
  have ll : ∀ k : ℤ, 2 ≤ k → Even k → ∃ (L : Type) (_ : TopologicalSpace L)
      (C : GammaLinkCircle L), C.pt = HS.base (d := 2) (by norm_num) .bdPlus ∧
        C.HasType (.lightlike true true k) := fun k hk he => by
    obtain ⟨h1, h2⟩ := deg k hk he
    have := exists_hasType_listed.2 true _ (hreg .bdPlus) true (k / 2).toNat h1
    rwa [h2] at this
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, hk, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨k, hk, he, rfl, rfl | rfl⟩
  · obtain ⟨L, _, C, Δ, a, hC, hQ, -⟩ := exists_timelike_line_futpast
    exact fin ⟨L, inferInstance, C, rfl, hC⟩ rfl (sign_neg hQ)
  · exact fin (ll 2 le_rfl even_two) rfl s3
  · exact fin (sl 2 le_rfl even_two) rfl s5
  · exact fin (exists_hasType_btzFuture hds) rfl s5
  · exact fin (exists_hasType_btzPast hds) rfl s5
  · exact fin (exists_hasType_extremeBTZ (b := true) (hreg .bdPlus)) rfl s3
  · exact fin (exists_hasType_extremeBTZ (b := false) (hreg .bdMinus)) rfl s4
  · exact fin (exists_hasType_listed.1 _ hds).1 rfl s5
  · exact fin (ll k (by omega) he) rfl s3
  · exact fin (sl k (by omega) he) rfl s5
  · exact fin (triv _ k (by rw [hreg .bdPlus]; decide) (by rw [hreg .bdPlus]; decide) hk he) rfl s3
  · exact fin (triv _ k (by rw [hreg .deSitter]; decide) (by rw [hreg .deSitter]; decide) hk he)
      rfl s5

/-- **« The various types of singular lines in AdS spacetimes are »** (l.533): a pair `(τ, s)` is in the
list iff some singular AdS spacetime has a singular line of type `τ` and kind `s`. -/
theorem LineType.isListed_iff_exists_singularLine (τ : LineType) (s : SignType) :
    τ.IsListed s ↔ ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularKStructure (-1) M)
      (ℓ : Set M), IsSingularAdSSpacetime M A ∧ A.IsSingularLine ℓ ∧
        ∀ x ∈ ℓ, A.HasLineType x τ ∧ A.HasLinkSign x s := by
  constructor
  · intro h
    obtain ⟨L, _, C, hτ, hs⟩ := exists_linkType_of_isListed h
    obtain ⟨Δ⟩ := C.nonempty_devData
    haveI : Nonempty L := C.nonempty
    refine ⟨Susp (BiSusp L), inferInstance, Δ.liftedSusp.kSuspStructure (-1), range (singLine L),
      Δ.isSingularKSpacetime (-1), Δ.isSingularLine_range (-1), ?_⟩
    rintro _ ⟨r, rfl⟩
    have hv := Δ.isSingLinePointVia_singLine (-1) r
    exact ⟨(hv.hasLineType_iff _).2 hτ, (hv.hasLinkSign_iff _).2 hs⟩
  · rintro ⟨M, _, A, ℓ, -, hℓ, h⟩
    obtain ⟨x, hx⟩ := hℓ.1.1
    obtain ⟨τ', s', h1, h2, h3, -⟩ := hℓ.bbsprop_classising_printed
    rw [(h1 x hx τ).1 (h x hx).1, (h2 x hx s).1 (h x hx).2]
    exact h3

end Occurrence

/-! ## 12. Instances -/

section Instances

/-- **Instance, a time-like line**: every point has a future and a past. -/
theorem exists_timelike_line_printed :
    ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularKStructure (-1) M) (ℓ : Set M),
      IsSingularAdSSpacetime M A ∧ A.IsSingularLine ℓ ∧
      ∀ x ∈ ℓ, A.HasLineType x .timelike ∧ ¬ A.HasNoFuture x ∧ ¬ A.HasNoPast x := by
  obtain ⟨M, _, A, ℓ, hM, hℓ, h⟩ :=
    (LineType.isListed_iff_exists_singularLine .timelike (-1)).1 (Or.inl ⟨rfl, rfl⟩)
  refine ⟨M, inferInstance, A, ℓ, hM, hℓ, fun x hx => ⟨(h x hx).1, ?_, ?_⟩⟩
  · rw [(h x hx).1.hasNoFuture_iff.1]; exact one_ne_zero
  · rw [(h x hx).1.hasNoFuture_iff.2]; exact one_ne_zero

/-- **Instance, a Misner line**: at every point the kind is space-like, there is no future and no past,
the type is neither future nor past BTZ-like, and every neighbourhood contains a closed time-like curve.
So « space-like, but has no future » (l.538) does not characterise the future BTZ-like lines. -/
theorem exists_misner_line_printed :
    ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularKStructure (-1) M) (ℓ : Set M),
      IsSingularAdSSpacetime M A ∧ A.IsSingularLine ℓ ∧
      ∀ x ∈ ℓ, A.HasLinkSign x 1 ∧ A.HasNoFuture x ∧ A.HasNoPast x ∧
        ¬ A.HasLineType x .btzFuture ∧ ¬ A.HasLineType x .btzPast ∧
        ∀ U ∈ 𝓝 x, ∃ Γ : ℝ → M, A.IsClosedCurve (KLt (-1)) Γ ∧ ∀ r, Γ r ∈ U := by
  obtain ⟨M, _, A, ℓ, hM, hℓ, h⟩ :=
    (LineType.isListed_iff_exists_singularLine .misner 1).1 (by simp [LineType.IsListed])
  refine ⟨M, inferInstance, A, ℓ, hM, hℓ, fun x hx => ⟨(h x hx).2, ?_, ?_, fun h' => ?_,
    fun h' => ?_, fun U hU => ((h x hx).1.exists_closedCurve_of_misner hU).1⟩⟩
  · exact (h x hx).1.hasNoFuture_iff.1.2 rfl
  · exact (h x hx).1.hasNoFuture_iff.2.2 rfl
  · exact absurd (h'.unique (h x hx).1) (by decide)
  · exact absurd (h'.unique (h x hx).1) (by decide)

/-- **Instance, a space-like line of degree `4`**: at every point the local future is not connected in any
small neighbourhood, and `e(𝔢(L))` is a `2`-branched cover of `e(𝔢(L₁))`, `L₁` space-like of
degree `2`. -/
theorem exists_spacelike_four_line_printed :
    ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularKStructure (-1) M) (ℓ : Set M),
      IsSingularAdSSpacetime M A ∧ A.IsSingularLine ℓ ∧
      ∀ x ∈ ℓ, A.HasLineType x (.spacelike 4) ∧ A.HasLinkSign x 1 ∧
        (∃ N ∈ 𝓝 x, ∀ U ∈ 𝓝 x, U ⊆ N → ¬ IsPreconnected (A.FutIn (KLt (-1)) U x)) ∧
        ∃ (L L₁ : Type) (_ : TopologicalSpace L) (_ : TopologicalSpace L₁)
          (C : GammaLinkCircle L) (C₁ : GammaLinkCircle L₁) (Δ : C.DevData) (Δ₁ : C₁.DevData)
          (pr : L → L₁), A.IsSingLinePointVia x Δ ∧ C₁.linkType.toLine = .spacelike 2 ∧
            Δ.IsBranchedCoverOf Δ₁ 2 pr := by
  obtain ⟨M, _, A, ℓ, hM, hℓ, h⟩ :=
    (LineType.isListed_iff_exists_singularLine (.spacelike 4) 1).1 (by
      unfold LineType.IsListed
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨4, le_rfl, by decide, Or.inr ⟨rfl, rfl⟩⟩)))))))))
  refine ⟨M, inferInstance, A, ℓ, hM, hℓ, fun x hx => ⟨(h x hx).1, (h x hx).2, ?_⟩⟩
  obtain ⟨τ, s, h1, -, -, -, -, -, -, h9, -⟩ := hℓ.bbsprop_classising_printed
  obtain rfl := (h1 x hx _).1 (h x hx).1
  obtain ⟨⟨N, hN, hU⟩, hc⟩ := h9 4 le_rfl rfl x hx
  refine ⟨⟨N, hN, fun U hU' hUN => (hU U hU' hUN).1⟩, ?_⟩
  obtain ⟨-, L, _, C, Δ₀, hv⟩ := hℓ.2.2 x hx
  obtain ⟨L₁, _, C₁, pr, hC₁, ⟨Δ₁⟩, hcov⟩ := hc L inferInstance C Δ₀ hv
  obtain ⟨-, Δ, hΔ, hb⟩ := hcov Δ₁
  refine ⟨L, L₁, inferInstance, inferInstance, C, C₁, Δ, Δ₁, pr, hΔ, ?_, hb⟩
  rw [hC₁, LinkType.toLine_degreeTwo, (hv.hasLineType_iff _).1 (h x hx).1]
  rfl

end Instances

end GX
