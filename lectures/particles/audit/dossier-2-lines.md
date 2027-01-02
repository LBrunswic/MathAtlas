# Dossier 2. Singular lines (BBS § 2 and § 3)

Sources: `lean-gx/GX/BBS`, `lean-gx/GX/Lorentz` (docstrings, statements, SCOPE), the ledger and curation of `papers/bbs`, DEC-388 and DEC-370 to 375, `lean-gx/kb`. Lines « l. » are those of
`papers/bbs/legacy/labeled/colI_v1.tex`. All Lean names below were found in strict files (`GX/…`); the file is between brackets when it helps. **[by hand]** marks what is not a Lean statement: it is my
argument, or an argument of a docstring, and it has to be proved or removed when the chapter is written.

Notation used here and proposed for the course.
`X_κ`: the model of curvature κ, dimension 3; `G_κ` its group; `p₀` its base point. `ũAdS₃`: the universal cover of `X₋₁`. `HS²`: the sphere of directions at `p₀`, with `ℍ²₊`, `ℍ²₋`, `∂ℍ²₊`, `∂ℍ²₋`, `dS²`.
For `p ∈ HS²`: `ℓ(p)` the circle of directions at `p` inside `HS²` (the *pages* of the line of `p`), `Γ_p` the group that fixes the vector `p` and so the whole line, `ℓ̃(p) ≅ ℝ` the universal cover of `ℓ(p)`,
oriented, `T` its translation by one full turn (`T = δ²` in the notation of the paper, where `δ` is the half-turn). `L`: a `(Γ_p, ℓ(p))`-circle, `𝔢(L)` its suspension, `e(𝔢(L))` the *model of a line*.

---

## 1. Structural points

### S1. The model and its cone at a point, one construction for every κ
**Statement (definition).** For κ real, `X_κ = {(x₀, w) ∈ ℝ × ℝ^{1,2} : x₀² + κQ(w) = 1}` with the metric `dx₀²/κ + Q(dw)` (for κ = 0: `Q(dw)`, and the sheet `x₀ = 1` is Minkowski space). The elements of `G_κ` that fix `p₀ = (1, 0)` are
the `diag(1, A)`, `A ∈ SO₀(1,2)`: so the sphere of directions at a point is `HS²`, always the same, with the same group, whatever κ. The ray `e(v)` is the geodesic of direction `v`, stopped before its first conjugate
point; `e(U)` is the union of the `e(v)`, `v ∈ U`; `e(HS²) = E_κ(p₀) = {x₀ > −1}`.
**The point.** *The curvature is only in the radius.* All the theory of lines is done on `HS²`, and κ enters once, when one suspends.
**Lean.** `GX.kModel`, `GX.kGroup`, `GX.kLorentz`, `GX.exists_kLin_of_mem_kStab`, `GX.kExp`, `GX.kExp_image_kDom`, `GX.kSusp`, `GX.kSusp_univ`, `GX.isOpen_kSusp_diff` (every κ, every dimension d); `GX.HS`, `GX.HS.orbitEquiv`
(five orbits), `GX.IsHSSurface`; `GX.kE_zero`.
**Needs.** Linear algebra of `Q`; the functions `cos√z` and `sin√z/√z`. **Rests on it.** Everything.
**Caution.** For κ > 0 the roles are exchanged: the space-like rays stop at a conjugate point, the time-like ones do not (`GX.kRay_eq_beforeConjugate`; KappaModel, SCOPE (c)). The rule of l.629–632 is for κ ≤ 0.

### S2. The circles of directions, and their classification: one number on a line
**Definition.** A `(Γ_p, ℓ(p))`-circle is a point `p ∈ HS²` and a `(Γ_p, ℓ(p))`-structure on a circle. This is *what one sees when one turns once around a line of direction p*.
**Theorem.** Let `Γ̃_p` be the group of the lifts to `ℓ̃(p)` of the elements of `Γ_p` (increasing homeomorphisms). For `f ∈ Γ̃_p` and a component `J` of `{t : t < f(t)}`, the quotient `L(f, J) = J/⟨f⟩` is a
`(Γ_p, ℓ(p))`-circle; conversely the developing map of every `(Γ_p, ℓ(p))`-circle is a homeomorphism from the universal cover onto such a `J`, and carries the generator to `f`. So there are two cases.
(a) `f` has no fixed point: then `J = ℓ̃(p)`, the developing map reaches every page; if `p` is not time-like, `f = T^m g` with `m ≥ 1` and `g ∈ Γ̃_p` with fixed points: *degree* `2m`.
(b) `f` has fixed points: then `J` is the interval between two successive ones: *degree* 0, and the developing map reaches a part of the pages only.
**Lean.** `GX.GammaLinkCircle`, `GX.GammaP`, `GX.Link`; quotients: `GX.exists_gxQuotientCircle`, `GX.exists_gammaLinkCircle_quotient`, `GX.exists_gammaLinkCircle_quotient_of_lt_apply`, `GX.exists_gammaLinkCircle_quotient_of_forall_lt`;
the converse: `GX.IsLiftedDevPair.exhaust`, `GX.GammaLinkCircle.IsLiftedDev`; the degree is even: `GX.GammaLinkCircle.IsLiftedDev.even_of_nonneg`; the trivial group is not a holonomy: `GX.not_hasLiftedHolonomy_one`.
The sentence in one piece, for `(Γ_p, ℓ(p))`, is an assembly **[by hand]**; the two halves are in Lean.
**Needs.** The fixed points of `Γ_p` on `ℓ(p)` (T1). **Rests on it.** The list (S5), the sign (S8), the constructions (S10).

### S3. The suspension 𝔢(L), the model of a line, and singular spacetimes
**Definitions.** `𝔢(L)`: for each `v ∈ L`, the segment from `p` to `−p` in the direction `v`; all the ends `p` are one point `p̄`, all the ends `−p` one point `−p̄`. It is a sphere, modelled on `HS²` off `±p̄`. A *singular
HS-surface* is a surface Σ with a discrete set 𝒮, modelled on `HS²` off 𝒮, and near each point of 𝒮 isomorphic to an open part of some `𝔢(L)`. `e(Σ)` is the cone over Σ, with the vertex and the rays over 𝒮 as its singular set.
A *singular spacetime* of curvature κ is a 3-manifold M with a closed set 𝓛, modelled on `(G_κ, X_κ)` off 𝓛, and near each point of 𝓛 isomorphic to an open set of some `e(Σ)`. A point of 𝓛 is *on a singular line* if a
germ at it is the vertex of some `e(𝔢(L))`; if not, it is an *interaction*.
**Lean.** `GX.BiSusp`, `GX.GammaLinkCircle.DevData.suspStructure`, `GX.GammaLinkCircle.suspHomeomorph`, `GX.GammaLinkCircle.DevData.regular_susp` (for `L = ℓ(p)` one gets `HS²`), `GX.IsSingularHSSurface`,
`GX.SingularChartStructure`, `GX.SingularKStructure`, `GX.LiftedSingularHSStructure.kSuspStructure`, `GX.IsSingularKSpacetime`, `GX.IsSingularAdSSpacetime`, `GX.SingularChartStructure.IsSingLinePointVia`, `GX.SingularChartStructure.IsSingularLine`,
`GX.SingularChartStructure.IsInteraction`. The choice of developing data does not matter: `GX.GammaLinkCircle.DevData.exists_isIso`.
**What is hidden.** `SO₀(1,2)` has no invariant radius, so the topology of `e(Σ)` at the vertex and along the rays needs a choice of radius (lifts of the charts). It exists for every paracompact Σ, `GX.IsSingularHSSurface.exists_lifted`.
For Σ compact, `e(Σ)` is the cone over Σ: `GX.kSuspV_compact`. The course can avoid the question: *define* `e(𝔢(L))` with its book coordinates (T3).
**Rests on it.** All what follows, and the chapters on collisions.

### S4. A line has one link, the same at all its points
**Theorem.** (1) In `e(𝔢(L))`, every point of the two rays over `±p̄` has the link `𝔢(L)` again. (2) Two links `𝔢(L)`, `𝔢(L′)` of one point of a singular line are isomorphic: some `B ∈ SO₀(1,2)` with `Bp = p′` or `Bp = −p′`
carries the developing map of `L` to that of `L′` or of its antipode `L′⁻`. (3) So the pair {type of `L`, type of `L⁻`} is constant along a singular line, and with it: time-like, light-like or space-like; the degree; the
cone angle; the sign. (4) The interactions are a closed discrete set; near an interaction the other singular points are on finitely many **[by hand: finitely; Lean: « on singular lines, each with one link »]** rays.
(5) Every κ.
**Lean.** (1) `GX.GammaLinkCircle.DevData.centrePH_spec`, `GX.LiftedSingularHSStructure.isSingLinePointVia_ray`; (2) `GX.GammaLinkCircle.DevData.vertex_germ_rigidity_all`, `GX.SingularChartStructure.IsSingLinePointVia.linkType_eq_or_antipode`, and on HS-surfaces
`GX.SingularHSStructure.germIso_iff_isIsoMoved` (an equivalence); (3) `GX.SingularChartStructure.IsSingularLine.hasLineClass`, `GX.SingularChartStructure.IsSingularLine.hasLineType`, `GX.SingularChartStructure.IsSingularLine.hasLinkSign`;
(4) `GX.IsSingularKSpacetime.isDiscrete_isClosed_interactions`, `GX.IsSingularKSpacetime.exists_nhds_interaction`.
**The antipode is needed.** A line has two directions, and one reads `L` in one and `L⁻` in the other (`GX.exists_singLine_two_linkTypes`). Future ↔ past for time-like and light-like links; future cusp ↔ past extreme BTZ-like.
The sign and the degree do not change: `GX.LinkType.antipode`, `GX.GammaLinkCircle.isPositiveGlue_antipode_iff`.

### S5. The list
**Theorem.** A singular line has exactly one of the following types, and each of them occurs, in every one of these cases.

| direction | degree 0 (pages missing) | degree 2 | degree `2m`, `m ≥ 2` |
|---|---|---|---|
| time-like | — | *massive particle*, one number: the angle `θ > 0` (here « degree » has no sense) | included: `θ` is any positive number |
| space-like | `J` = the future pages: *BTZ-like, past*; the past pages: *BTZ-like, future*; an arc of space-like pages: *Misner* | *tachyon*, positive or negative | `m`-fold branched cover of degree 2 |
| light-like | the pages on one side: *extreme BTZ-like*, past or future (read in the other direction, a *cusp*) | *photon*, positive or negative | the same |

and, for space-like and light-like directions, one more that the paper does not print: *trivial holonomy*, `f = T^m`. For `m = 1` it is a regular line that one has declared singular; for `m ≥ 2` a branched cover of it.
**Lean.** For circles: `GX.LinkType`, `GX.GammaLinkCircle.existsUnique_hasType`. For lines: `GX.LineType`, `GX.LineType.IsListed`, `GX.SingularChartStructure.IsSingularLine.bbsprop_classising_printed` (the whole theorem, S6 included), `GX.LineType.isListed_iff_exists_singularLine` (each
type occurs in a singular AdS spacetime). Branched covers: `GX.bbsrem_degk_link_hs`, `GX.kSusp_kfold_branched_cover`.
**Needs.** S2, S4, T1. **Rests on it.** The sign; the theorems on positive HS-surfaces; the topological classification.
**Complete invariants [by hand, worth a proposition].** Up to isomorphism, a line near one of its points is given by: θ (time-like); a real number `ζ ≠ 0`, signed (space-like, each degree `2m`); `ζ > 0` (BTZ-like); `ζ > 0` (Misner);
*only the sign* for light-like lines of degree `2m`, and *nothing* for the extreme BTZ-like ones. Reason: the group that preserves the ray `p` is larger than `Γ_p` when `p` is light-like, and its boosts change the scale of `Γ_p ≅ ℝ`.
The first course met it: the period ℓ of `𝔼₀` is brought to 2π. The ingredients are in Lean (`GX.GammaP.exists_eq_dsBoost`, `GX.GammaP.exists_eq_nullBoost`, `GX.PSL2.IsParabolic.isConj_iff`, `GX.IsAdsPhotonData.exists_affine`, `GX.rp1Iso_iff_conj`), not the statement.

### S6. The local future and past; closed causal curves
**Theorem.** κ = −1. Let `x` be on a singular line of M, `φ` a local model of M at `x` with values in `e(𝔢(L))`. Every small ball `U` of `φ` satisfies `I⁺_U(x) = U ∩ φ⁻¹(e(ℍ²₊(𝔢(L))))`, and the same for the past. So the
number of components (future, past) is `(1, 1)` for a time-like line and in degree 2; `(0, 1)` for the future BTZ-like lines, extreme or not; `(1, 0)` for the past ones; `(0, 0)` for the Misner lines; `(k/2, k/2)` in degree `k`.
Hence the characterisations: a light-like line is extreme BTZ-like future iff its points have no future; a space-like line is BTZ-like future iff its points have *no future but a past*; it is Misner iff they have neither, and then
there is a closed time-like curve in every neighbourhood of every point of the line (this last point for every κ).
**Lean.** `GX.SingularChartStructure.futIn_ball_eq_all`, `GX.GammaLinkCircle.DevData.chronFuture_vertex`, `GX.LineType.futureCount`, `GX.LineType.pastCount`, `GX.SingularChartStructure.chron_count_ball`, `GX.SingularChartStructure.HasNoFuture`,
`GX.SingularChartStructure.IsSingularLine.hasNoFuture_iff_of_spacelike`, `GX.SingularChartStructure.IsSingLinePointVia.exists_closedCurve_of_misner`. The inclusion `I⁺ ⊆ e(ℍ²₊)` at the vertex is for every κ: `GX.LiftedSingularHSStructure.ownChronFuture_subset`.
**Definition (causal line) and theorem.** A singular HS-surface is *causal* if it has no singularity of degree ≥ 4 and no closed causal curve. `L` is called causal if `𝔢(L)` is. `L` is causal iff it is not Misner and not of degree ≥ 4.
Lean: `GX.SingularHSStructure.IsCausal`, `GX.GammaLinkCircle.IsCausalLine`, `GX.GammaLinkCircle.isCausalLine_iff`.
**Lemma (closed causal curves, l.1068).** `e(Σ)` has a closed causal curve iff the de Sitter part of Σ has one, where in Σ and in `e(Σ)` the curves may pass through the space-like singularities; and then there is one as short as one wants in every
neighbourhood of the vertex. Lean: `GX.LiftedSingularHSStructure.bbslem_CTC`, `GX.IsSingularHSSurface.bbslem_CTC` (κ = −1); for the curves that avoid the singular sets, every κ: `GX.LiftedSingularHSStructure.bbslem_CTC_iff_reg`.

### S7. « Singular » is a fact, not a choice
**Theorem.** Let `x` be a point of a singular line whose link has a holonomy `ρ ≠ 1`. Then no chart of `X_κ` around `x` is compatible with the charts of M off the singular set. So, if all the links have a holonomy `≠ 1`, the singular set is determined by the regular part,
and two structures that agree on the regular part are equal.
**Lean.** `GX.SingularChartStructure.IsRegularInFact`, `GX.SingularChartStructure.IsSingLinePointVia.no_regular_extension` (every κ, every structure, every `L`).
**Rests on it.** All the uniqueness statements of the constructions; the word « the » in « the spacetime obtained by gluing ».
**Caution [by hand].** The Lean notion asks for a map that reads as an element of `G_κ` off the singular set, and not that it be injective. So a line with trivial holonomy, as a massive particle of angle 4π or `f = T^m`, `m ≥ 2`, is « regular in fact » in this
weak sense, and is not regular. For the course: define « regular » with a chart (a homeomorphism onto an open set), and the criterion is then « `L` is isomorphic to `ℓ(p)` ». One more line is then to be proved: when `ρ = 1` and `L ≠ ℓ(p)` the map is not injective.

### S8. The sign: positive means attracting
**Definition.** `p` not time-like, `L = L(f, ℓ̃(p))`, `f = T^m g`, `m ≥ 1`, `g` with fixed points. The *gluing map* is `h = g⁻¹`: it carries the first face that one meets when one turns in the positive sense to the second one. The line is *positive* if `h(t) ≥ t` at every
future time-like page `t` (`p` space-like), at every page (`p` light-like). A time-like line is positive if `θ < 2π`. In degree 0 there is no sign.
**Theorem (deflection).** Assume `g ≠ 1`. Let `t₀ < t₁` be the two successive light-like pages that bound a component of the future pages (for `p` light-like: two successive fixed pages). The line is positive iff the gluing map moves every time-like geodesic, at each
of its points whose page is in `]t₀, t₁[`, strictly towards `t₁`; iff the same holds for every light ray. If it is not positive, all go towards `t₀`. In the surgery: a ray that crosses the glued face in the positive sense comes closer to the second
light-like plane, a ray that crosses it in the other sense comes closer to the first one: on both sides, towards the line.
**Lean.** `GX.GammaLinkCircle.IsPositiveGlue`; `GX.GammaLinkCircle.IsLiftedDev.isPositiveGlue_iff_deflect`, `GX.GammaLinkCircle.IsLiftedDev.isPositiveGlue_iff_deflect_of_null`, `GX.GammaLinkCircle.IsLiftedDev.positive_iff_deflect_geodesics`, `GX.GammaLinkCircle.IsLiftedDev.positive_iff_deflect_geodesics_of_null`,
`GX.GammaLinkCircle.IsWedgeLink.attracting`, `GX.GammaLinkCircle.IsWedgeLink.attracting_of_null`. Some link and every link give the same sign: `GX.SingularHSStructure.isPositiveGlue_iff`. Independent of the
direction: `GX.GammaLinkCircle.isPositiveGlue_antipode_iff`. No sign in degree 0: `GX.GammaLinkCircle.bbsrem_however_no_positive_negative`.
**Warning on Lean.** `GX.GammaLinkCircle.IsPositive`, without « Glue », and the flags `true` of `GX.LinkType.spacelike` and `GX.LinkType.lightlike` are the *other* sign (factor of the holonomy of the developing map). The author's word is `IsPositiveGlue` (DEC-388).
**Rests on it.** All the theorems on positive HS-surfaces.

### S9. One theorem for the constructions
See § 8 for the statement. *Regular part first, then the lines*: a spacetime with singular lines is a regular spacetime N, and for each line an embedding in N of a neighbourhood of the line of some `e(𝔢(L))`, less the line.
**Lean.** `GX.Adjoin.Space`, `GX.Adjoin.glued`, `GX.Adjoin.sing_eq`, `GX.Adjoin.t2Space_iff`, `GX.Adjoin.exists_homeomorph` (any group and model, any pieces); complete for the BTZ-like lines, `GX.AdjoinLinesData.printed`; for one line with any link, `GX.CutGlueAdS.IsConeGlue.coneGlue_singular`.

### S10. The spacetimes of Bañados, Teitelboim and Zanelli, and what surrounds them
**Theorem.** Let `c` be a space-like geodesic of `ũAdS₃`, `c₊` the set of the first conjugate points in the future of the points of `c`, `E = I⁺(c) ∩ I⁻(c₊)`, `γ ≠ id` an isometry that fixes each point of `c`, `ζ > 0` its rapidity. (1) `E/⟨γ⟩` is a regular spacetime, and its metric is
`−(r² − M)dτ² + dr²/(r² − M) + r²dφ²`, `M = (ζ/2π)²`, off the horizon `r = √M`. (2) It becomes a singular AdS spacetime ℬ, homeomorphic to `S² × ℝ`, when one adds two lines: `c`, BTZ-like past, and `c₊`, BTZ-like future. (3) `I⁺(c) = ℬ ∖ c`, `I⁻(c₊) = ℬ ∖ c₊`, `I⁻(c) = I⁺(c₊) = ∅`.
(4) With `c` light-like and `γ` parabolic, the same with two extreme BTZ-like lines and `M = 0`; then the formula of the metric holds on the whole regular part.
**Lean.** `GX.AdSBTZData.btzMetric_printed`, `GX.adsBTZMetric_printed`, `GX.AdSBTZData.space_singular`, `GX.AdSBTZData.space_printed`, `GX.AdSBTZData.fundamental_printed`, `GX.AdSBTZData.regular_isometric`, `GX.adsBTZSpace_futures_printed`; extreme: `GX.ExtremeWedge.extremeWedge_singular`, `GX.WedgeGlue.photon_glue_printed`, `GX.WedgeGlue.line_printed`.
**Rests on it.** § 7 of the paper (`GX.AdjoinLinesData.printed`), the black hole created by a collision.

---

## 2. Tools, and the shortest proofs

### Tools
* **T1. The elements of `Γ_p`.** `p` time-like: rotations; the only ones with a fixed page are 1 and nothing else, the half-turn exchanges opposite pages. `p` space-like: boosts, whose fixed pages are the four light-like ones; `g` with fixed points moves the time-like pages in one sense and the space-like
  pages in the other (`GX.timelike_spacelike_dir`). `p` light-like: unipotent, two fixed pages (the directions tangent to `∂ℍ²`), and all the others move in one sense. Lean: `GX.GammaP.smul_ne_of_timelike`, `GX.GammaP.fixedPoints_eq_of_null`, `GX.GammaP.exists_eq_dsBoost`, `GX.GammaP.exists_eq_nullBoost`, `GX.GammaP.exists_pow_eq` (roots).
* **T2. The translation along a line.** For `P ∈ ℝ^{1,2}` there is `R_μ ∈ G_κ` that moves `p₀` along the geodesic of direction P, and it commutes with `Γ_P`; one formula for every κ and every type of P: `GX.kTrLin`, `GX.kTrEquiv_mem_kGroup`, `GX.kTrLin_kLin`.
* **T3. The book.** Near its line `e(𝔢(L))` has coordinates (page `s ∈ L`, `(α, β)`, `β ≥ 0`), the point `Ξ(αp + βw(s))`, the line being `β = 0`. All the proofs are made in these coordinates. Lean: `GX.pagePt`, `GX.pageLift`, `GX.GammaLinkCircle.DevData.suspDev`.
* **T4. The barrier.** κ = −1: a causal step that starts out of the open future of `p₀` enters it only through the light cone, which is achronal: `GX.klt_kBase_of_kle`.
* **T5. Rigidity of germs.** An isomorphism between the germs of `e(𝔢(L))` and `e(𝔢(L′))` at their vertices is read as `diag(1, B)`, with `B ρ B⁻¹ = ρ′^{±1}`, `Bp = ±p′`, and it carries rays to rays: `GX.GammaLinkCircle.DevData.vertex_germ_rigidity_all`. So causality is the same in all local models: `GX.SingularChartStructure.germ_independence_all`.
* **T6. Gluing a closed set to itself along a face**, in any topological space: proper quotient, Hausdorff, locally compact (`GX.AdSPhotonSpace.IsLeafGlue`, with `.cls_eq_iff`, `.isProperMap_cls`, `.t2Space`, `.locallyCompactSpace`). Useful in every chapter; two hypotheses only: the two faces are disjoint, and the gluing map fixes the points of the closure of the face that are not in the face.
* **T7. Gluing two structures along an open set**, and when it is Hausdorff: `GX.SingularChartStructure.glue`, `GX.SingularChartStructure.t2Space_glue_iff`. The first course has the causality of it.
* **T8. Quotients**: `GX.SingularChartStructure.quotient`; and the datum `(U, Φ_s, f)`, `f∘Φ_s = f + s`: `GX.ShiftQuotient.Datum`, `GX.ShiftQuotient.construction_printed`.
* **T9. Transitivity**: every configuration (geodesic, plane or half-plane, isometry) is the image of a configuration of record: `GX.isAdsSpacelikeGeod_iff_exists_lift`, `GX.isAdsLightlikeGeod_iff_exists_lift`, `GX.adsGeneralGeodesic_printed`, `GX.AdSBTZData.exists_normal`, `GX.GeneralLine.HalfPlanes.exists_normal`.

### Proofs
* **S2, the exhaustion.** A local homeomorphism from ℝ to ℝ is injective: so the developing map is a homeomorphism onto an interval J. J is invariant by `f`, which has no fixed point in it; each end of J, if finite, is a limit of an orbit, so a fixed point. *One idea: in dimension 1, develop and look at the order.*
  Conversely, `f` restricted to J is conjugate to `s ↦ s + 1`: choose any increasing map from `[0, 1]` onto `[t₀, f(t₀)]` and extend it by `f`.
* **S4 (1).** `R_μ` commutes with `Γ_p`, so the map « `R_μ` on each page » is well defined on the book: it is an isomorphism that moves the vertex along the line. *One idea: what fixes the line commutes with what moves along it.*
* **S4 (2).** In the book cover, the isomorphism is read as one `h ∈ G_κ` (analytic continuation on a connected set), which carries the holonomy to a power of the holonomy. If `ρ′ = 1` or `Q(p′) ≠ 0`, look at the fixed vectors: `h` fixes `p₀` and carries p to `±p′`. If `p′` is light-like and `ρ′ ≠ 1`, fixed vectors do not suffice; look at one page: its image stays in one page
  (step 2 of `GX.BBS.VertexGermRigidityAll`, to be read there). Then `h = diag(1, B)`. *One idea: the line is seen as what the holonomy fixes, and the vertex as where the pages are short.*
* **S4 (3).** The links that occur near a point of the line are, by (1), the link of this point; the line is connected.
* **S5.** Position of p, then S2, then T1 says which intervals there are between two fixed pages: for p space-like the future pages, the past pages, and the two arcs of space-like pages; for p light-like the two sides. Occurrence: `e(𝔢(L))` itself is a singular spacetime.
* **S6.** ⊇: radial geodesics. ⊆: T4 along the curve, the curve being read in `e(𝔢(L))`; the hidden step, which the paper calls « easy to see », is that the curves of M, read in *some* local model near each singular point, are curves in *every* local model; it is T5. Then count: `e(H) ∩ U` has as many components as H, and the components of `ℍ²₊(𝔢(L))` are the intervals of future pages in L.
  For Misner: a page `t` and the page `f(t)` are the same in L, and `f(t)` is in the future of `t` or in its past: join them on a small hyperboloid `{Q = ε}`. *One idea: the future is a union of pages, and pages are counted on a circle.*
* **S6, closed causal curves.** « If »: the hyperboloid `{Q = ε}` is a small copy of `dS²`. « Only if »: a causal curve that is at one time in the closed cone of the vertex stays there, and Q does not increase on it; so a closed one is off the closed cones, and is projected radially to a causal curve of Σ.
* **S7.** Suppose a chart; near the line, in the book cover, it would be one `g ∈ G_κ` followed by the developing map. One turn around the line does not change the chart, and changes the developing map by ρ. So ρ = 1. *Two lines.*
* **S8.** `h = g⁻¹` is increasing and has the light-like pages as its fixed points: on each interval between two of them it moves all in one sense (T1). The isometry fixes c pointwise, so it carries the page of a point of a geodesic to the page of the image. That is all: *the deflection is the action on the pages.*
* **S10 (1).** E is the set of the points whose page is future time-like, and the rapidity `φ` of the page is shifted by ζ. So a slab `{φ₁ < φ ≤ φ₁ + ζ}` is a fundamental domain, and `r` is the length of the Killing field ξ whose flow is γ at the time 2π. In Lean: `GX.ShiftQuotient.static`, `GX.WedgeGlue.isSlabGlue_static`.

---

## 3. Examples and counter-examples

| example | what it shows | Lean |
|---|---|---|
| The regular link, `L = ℓ(p)` | 𝔢(L) = HS²; a point can be declared singular without being so | `GX.GammaLinkCircle.regular`, `GX.GammaLinkCircle.DevData.regular_susp` |
| Massive particle of angle π as Minkowski space modulo a half-turn | the simplest singular line; a curve can go around it | `GX.FlatHalfCone.flat_half_cone` |
| Angle 3π | negative mass exists: `m = 1 − θ/2π` | `GX.HSCheminsing.exists_mass_neg`, `GX.exists_isParticleStructure_not_massive` |
| The particle 𝒫_θ in AdS, `ℝ × H_θ`, every θ > 0 | the wedge glued by a rotation; `e(𝔢(L))` is an open part of it | `GX.SurgeryKey.particleStructure`, `GX.SurgeryKey.isSingularAdSSpacetime_particle`, `GX.SurgeryKey.exists_particle_embedding_at` |
| Two massive particles of angle π in a flat spacetime, moving with respect to each other (Gott) | all the lines are causal, and there is a closed time-like curve: causality of the lines is local | `GX.GottPair.gott_pair` |
| A Misner line | « space-like without future » does not characterise the BTZ-like lines | `GX.exists_misner_line_printed`, `GX.exists_misner_spacetime` |
| The two apices of a Misner `𝔢(L)` | they are not isomorphic (opposite chiralities), although both are Misner; for every other space-like L they are | `GX.exists_misner_not_isIsoVia_antipode`, `GX.GammaLinkCircle.IsLiftedDev.isIsoVia_antipode_iff` |
| Trivial holonomy, degree 4 | a type that is not in the paper's list; « `L` is a hyperbolic circle » needs a non-trivial holonomy | `GX.exists_hasType_trivialHolonomy_four`, `GX.regular_not_isHyperbolic` |
| A wedge that turns k times | degree 2k, a k-fold branched cover of a tachyon of rapidity ζ/k | `GX.exists_isWedgeLinkTurns`, `GX.GammaLinkCircle.IsWedgeLinkTurns.factor`, `GX.exists_tachyon_link_turns`, `GX.exists_photon_link_turns` |
| The HS-torus, its quotient with four angles π, homeomorphic to the sphere | no excluded type and a closed causal curve: « causal » is not a condition on the types, for a surface | `GX.TorusPillow.not_forall_isCausal_of_not_isExcluded`, `GX.TorusPillow.not_forall_sphere_isCausal_of_not_isExcluded` |
| A closed surface with a curve closed through a tachyon | in the lemma on closed causal curves, the curves of Σ must be allowed through the singular points | `GX.LclosedCycle.ctc_fails` |
| Time-like wedge removed, space-like wedge removed | same type of line, opposite signs, no common germ | `GX.SpacelikeWedge.compare_tachyon` |
| From a particle to a photon to a tachyon | fix an arc of `∂ℍ²₊`, remove the wedge that one sees from x, and move x from `ℍ²₊` into `dS²`: the holonomy is continuous, and the line stays positive | `GX.cheminsing_every_arc` |
| One half of ℬ taken twice | without the separation condition the adjoined lines give a non-Hausdorff space | `GX.adsBTZAdjoin_doubled` |
| The disc of `dS²` cut along a light-like ray | the surgery on the link; every tachyon of degree 2 is obtained | `GX.CutDatum.Glued`, `GX.GammaLinkCircle.exists_surgered_disc`, `GX.CutDatum.positive_iff` |

---

## 4. The story

**The question.** *What can a line be, along which a spacetime of constant curvature is singular? And how does one recognise it from what happens around it?*
The answer: one turns once around the line, and one counts the pages. Everything about the line, its type, its degree, its sign, its future and its past, is a homeomorphism of a real line, the order of its points, and its fixed points.

**What surprises.**
* There are more particles than angles. A massive particle has an angle, a tachyon a rapidity, *a photon no parameter at all*, only a sign: its energy depends on who looks at it.
* « To remove a wedge » or « to insert a wedge » has no intrinsic meaning for a tachyon. The same germ is obtained when one removes a time-like wedge, when one inserts a space-like wedge, and when one cuts along a light-like half-plane *without removing anything* and shifts.
  All three are one circle L, cut open at a page `t₀` that is time-like, space-like, or light-like (**[by hand]**: Lean has the same type and sign, § 6, 3). A time-like and a space-like page move in opposite senses: this is why removing a space-like wedge gives the other sign.
* When pages are missing (degree 0) the line is a beginning or an end of the spacetime, or is surrounded by closed time-like curves. These are the singularities of the black holes without rotation, and Misner's.
* A pair of faces gives two spacetimes, one for each side. `W` glued: BTZ. The rest of `ũAdS₃` glued: two tachyons of the same sign. `V` glued: Misner. The rest: one tachyon of the other sign.
* In AdS the lines of these surgeries come in pairs, c and c₊, because geodesics meet again at the conjugate points. In the flat case there is only one **[by hand]**.

**What a naive reader would believe wrongly.**
* That c₊ has the sign opposite to c because « one enters there where one went out of c ». Both are positive: the orientation and the order of time are both read at c₊, and the two changes cancel (`GX.adsTachyon_lines_signs`, `GX.adsPhoton_lines_signs`).
* That a space-like line without future is a black hole. It can be a Misner line.
* That a causal link gives a causal neighbourhood in the large. Gott's pair.
* That the vertex or the line « can be crossed as one wants ». A causal curve that touches the closed light cone of the vertex never closes.
* That a light-like half-plane bounded by a light-like c is in the future of c. Its points are space-like to all the points of c.

---

## 5. Generality: state the general form
* **Every κ**: S1, S2, S3, S4, S5 as a list of types of links, S7, the inclusion `I^±(vertex) ⊆ e(ℍ²_±)`, the closed time-like curves near a Misner line, « closed causal curves of e(Σ) iff of Σ » for the curves off the singular sets, the branched covers, germ independence, the gluing and adjoining theorems. κ = −1 only: the equality
  for `I^±` and the counts, the full lemma on closed causal curves, and all the spaces made from `ũAdS₃`.
* **The model of a line exists for every κ**: `e(𝔢(L))`. At κ = 0 it *is* the flat spacetime with one line of type L, the whole of it; so flat photons, tachyons, Misner and extreme BTZ-like lines exist with no surgery. `𝔼_α` of the first course is the time-like case and `𝔼₀` the light-like one of degree 0 without past (`GX.FlatCones.massive_cone`, `GX.FlatCones.btz_cone`).
* **Every dimension d** for the model and the regular part of the suspension (`GX.kSuspReg_functorial`).
* **Every Σ** paracompact, not only compact (`GX.IsSingularHSSurface.exists_lifted`).
* **Every geodesic c**, space-like or light-like, and every pair of planes or half-planes, for 𝒯, ℬ, the complement of V, V, 𝒩, 𝒲 and the photon cut. Only the cut along `L₁⁺` and the insertion of V are at one geodesic of record.
* **No orientation of c is needed**, and no rule « enter by L₁, go out by L₂ »: the data are c and an isometry that fixes it.
* **Every cone angle θ > 0**, above 2π too.

---

## 6. What is missing, and what the paper says wrongly

**Missing, or only by hand.**
1. The general surgery statement of § 8 for any link, in one Lean theorem. The general part (`GX.Adjoin`) and the case BTZ-like (`GX.AdjoinLinesData.printed`) exist.
2. The complete invariants of a line (end of S5), and « two lines with the same invariants have isomorphic neighbourhoods ». Lean has: the same link gives isomorphic germs, and conversely.
3. The equality of the germs of the three constructions of a tachyon with the same ζ. Lean has the same type and the same sign (`GX.WedgeInsert.IsInsertLine.compare`).
4. Surgeries for κ = 0 and κ > 0, made in Minkowski or de Sitter space (for κ = 0 there is Gott's pair, a quotient). For κ > 0 I found no example but the models `e(𝔢(L))`.
5. The massive wedge as an instance of the general gluings: 𝒫_θ is built by itself, in coordinates. `GX.CutGlueAdS.IsConeGlue` excludes time-like lines **[by hand, in its docstring]**, because in `ũAdS₃` no single cone chart contains a whole time-like line.
6. The local future for κ ≠ −1 (equality). « Bounded by light-like geodesics » (l.1045) and « the past is an annulus times a line » (l.1050) are not stated in Lean for a general M.
7. « Every regular HS-structure on the sphere is HS² » (l.658): not in Lean. A simple proof: a local homeomorphism from a compact simply connected surface to HS² is a covering. « `e(Σ)` is a manifold only if Σ is a sphere » (l.656): the « if » is in Lean (`GX.suspHomeoR3`), the « only if » is not.
8. The deflection is proved for the geodesics of the quadric and the gluing map; that the geodesic of the glued space is ℓ before the face and γℓ after is the definition of the gluing, and is not in the statement.
9. « Continuous deformation » in the path from a particle to a tachyon is said of the gluing isometry, not of the surfaces.
10. Gluing maps that preserve c without fixing its points (a translation along c, a screw): the lines are then not singular lines in this sense. The paper does not treat them in § 3. To be said in one sentence.

**The paper, facts.**
* l.605: the counts of fixed points of a hyperbolic element are exchanged: two opposite pairs on `∂ℍ²_±`, one pair in `dS²`.
* l.794–800: « L is a hyperbolic (parabolic) circle » needs a non-trivial holonomy. « Generated by » one element: Γ_p is a one-parameter group.
* l.829: for p light-like the two directions tangent to `∂ℍ²` go into `dS²`; the past pages have to be defined without them, if one wants open sets.
* l.896–922: as printed, « positive » is the repelling sign; with the gluing map for g, it is the attracting one, which the author means (DEC-388).
* l.936: « always isomorphic » fails for the Misner lines, with isometries that preserve time. l.877: I is an open arc, not a closed component.
* l.538: « characterized by: space-like, but has no future » also holds of Misner lines; add « but a past ».
* l.1109–1125: the « in other words » is true for a line, false for a surface.
* l.1040: « easy to see » hides the independence from the local model. l.1080: the metric of `e(ℍ²₊)` is `−dt² + sin²t g`, `0 < t < π`.
* l.1068: say that the curves of Σ may pass through the space-like singularities.
* l.1206: the indexation of `L₁, L₂` depends on the orientation of c.
* l.1235 and l.1429: c₊ is positive, like c. l.1310: « past » should be « future ».
* l.1268: « alternative description of these singularities »: the removed space-like wedge gives those of the other sign. l.1276: S has to have boundary c.
* l.1381: the closure of W is to be taken in E. l.1412: the `P_i` are strips, not annuli, for a light-like c. l.1425: no component contains the future of c. l.1443: there are two light-like half-planes bounded by c, and none is in the causal future of c.

---

## 7. Order of the sections, and pictures

Proposed: two chapters. The first is the theory of one line, the second the constructions. No surgery before the local model exists; but the first section opens on one surgery told in words, as a motive.

**Chapter A. What can a singular line be?** (S1–S8)
1. *The directions at a point*: `X_κ`, `p₀`, `HS²`, the five parts. Example at once: the same for Minkowski, AdS, dS.
2. *The pages around a line*: `ℓ(p)`, `Γ_p`, how `Γ_p` moves the pages (T1). Three pictures.
3. *One turn*: S2. Example after the theorem: the angle of a massive particle; `θ > 2π`.
4. *The model of a line*: 𝔢(L), e(𝔢(L)), the book; singular spacetimes, lines, interactions (S3).
5. *A line has one link* (S4), and *singular is a fact* (S7).
6. *The list* (S5).
7. *The future of a line* (S6): a table; causal lines; closed curves near a Misner line; the lemma on closed causal curves (which prepares the collisions).
8. *The sign* (S8).

**Chapter B. Making spacetimes with lines** (S9, S10, § 8)
1. *Regular part first*: the theorem of § 8 (1).
2. *Sectors*: the theorem of § 8 (2); wedges removed, inserted, cuts.
3. *In anti-de Sitter space, lines come by pairs*: c and c₊; W and its complement: the table of § 8.
4. *The black holes without rotation*: S10, the metric; the extreme one.
5. *Misner's spacetime*.
6. *From a particle to a tachyon*; Gott's pair (why local is not global).

**Pictures.** (1) HS² with its five parts and one point p of each kind, with the circle ℓ(p). (2) The line `ℓ̃(p)` with its fixed pages and arrows, in three rows: time-like (no fixed page), light-like (arrows all in one sense), space-like (arrows alternate; time-like pages in blue, space-like ones in white). *This is the picture of the chapter; the definitions of degree, sign and of the types are read on it.*
(3) The same with the interval `[t₀, f(t₀)]` drawn from a time-like, a space-like and a light-like `t₀`: the three constructions. (4) The book: pages around a vertical line. (5) 𝔢(L) for each type, as a sphere with its hyperbolic caps (two caps; none at one side for BTZ-like; none at all for Misner; `k/2` and `k/2` in degree k).
(6) The section of `ũAdS₃` orthogonal to c: the strip with c and c₊, the diamond E between them, the planes `P₁`, `P₂` in it, `S₁`, `S₂` outside. (7) Deflection: two light rays on the two sides of a positive line. (8) ℬ as S² × ℝ with its two lines, the pages as meridians.

---

## 8. All the constructions as one theorem

### 8.1 What the Lean has, and what each lemma is
Each lemma below is the same picture, a sector of pages `[t₀, f(t₀)]` glued along its two ends; they differ by what is at hand away from the line.

| lemma | what it covers | what it gives |
|---|---|---|
| `GX.AdSPhotonSpace.IsLeafGlue` (any topological space) | a closed set F, a face P, σ with P ∩ σP = ∅, σ = id on `closure P ∖ P` | topology only: proper, Hausdorff, locally compact |
| `GX.AdSPhotonSpace.IsSlopeGlue` | the *outside* of a wedge: F is D with its faces `{f = a}`, `{f = a + s}` | regular structure, `spaceStructure`, unique (`spaceStructure_unique`) |
| `GX.ShiftQuotient.Datum` `(U, Φ_s, f)` | the region of the pages of an interval J, with the coordinate f of J that `Γ_p` translates | `U/⟨Φ_ζ⟩`: free, proper, Hausdorff, a slab as fundamental domain |
| `GX.WedgeGlue.IsSlabGlue` | the *inside*: the slab `{a ≤ f ≤ a + ζ}` with the lines Λ | the glued slab less Λ is `U/⟨Φ_ζ⟩`; with a cone chart along each line, all the clauses: `GX.WedgeGlue.IsSlabGlue.singular_of_lines` |
| `GX.GammaLinkCircle.DevData.IsGlueLine` | the *cone chart*: near Λ, F is the sector of one period of L | a neighbourhood of the line is `e(𝔢(L))`: `GX.GammaLinkCircle.DevData.IsGlueLine.leafHomeo` (for every `IsLeafGlue`), `…lineHomeo` (for `IsSlopeGlue`) |
| `GX.CutGlueAdS.IsConeGlue` | cuts and insertions: `ũAdS₃ ∖ (S ∪ Λ)` glued to `e(𝔢(L))`, where `L` has lost the pages of S | the whole conclusion, for every L: `GX.CutGlueAdS.IsConeGlue.coneGlue_singular`; the topology at the line is no choice: `…tendsto_cls_line_iff` |
| `GX.GeneralLine.IsGluedStr`, `GX.GeneralLine.Carries` | what « the glued structure » means, without a strip or a width; transport by an isometry | uniqueness: `GX.GeneralLine.IsGluedStr.isIso_refl` |
| `GX.Adjoin`, `GX.AdjoinLinesData` | lines adjoined to any regular spacetime | Hausdorff iff separated; recognition |

**Common content.** (i) Off the lines: a gluing of open sets of the model, by T7. (ii) Near a line: a sector of pages, by S2. (iii) The quotient is Hausdorff because the gluing map fixes what is at the edge of the face. (iv) Uniqueness by S7. The functions f (rapidity, slope) are the coordinate of J, and « slab » and « slope » are the two sides of one sector.

### 8.2 The constructions, one table
`f = T^m g`. `W` is the part of `I⁺(c) ∩ I⁻(c₊)` between the faces P₁ and P₂, and D the other side; `V = I⁺(S₁) ∩ I⁻(S₂)`. « + » is attracting. `t₀` is the page where the kept sector begins, when one turns in the positive sense.

| construction (paper) | `t₀` | `f(t₀)` | line(s) | Lean |
|---|---|---|---|---|
| wedge of angle `2π − θ` about a time-like c | any page | `t₀ + θ` | massive, θ | `GX.SurgeryKey.particleStructure`; link: `GX.GammaLinkCircle.IsWedgeLink.timelike` |
| W removed, D glued (l.1219) | time-like, the second face | less than one turn | c and c₊, tachyons, both + | `GX.GeneralLine.tachyon_printed`, `GX.GeneralLine.Tachyon.singular` |
| V removed (l.1271) | space-like, S₂ | less than one turn | c, tachyon, − | `GX.GeneralLine.HalfPlanes.cut_singular`, `GX.SpacelikeWedge.spacelikeWedge_singular` |
| V inserted (l.1276) | space-like, S | more than one turn | c, tachyon, + | `GX.WedgeInsert.IsInsertLine.insert_singular` |
| cut along `L₁⁺`, glued by γ (l.1284) | light-like, fixed by g | exactly one turn | c, tachyon, + iff γ moves `L₁⁺` into its causal past | `GX.CutGlueAdS.IsCutLine.cut_singular`, `GX.CutGlueAdS.IsCutLine.criterion` |
| W glued (l.1370) | time-like, J = the future pages | `t₀ < f(t₀)` in J | c BTZ-like past, c₊ BTZ-like future | `GX.AdSBTZData.space_singular` |
| V glued (l.1351) | space-like, J = an arc of space-like pages | the same | c, Misner | `GX.GeneralLine.HalfPlanes.misner_singular`, `GX.MisnerWedge.misnerWedge_singular` |
| c light-like, W removed (l.1425) | time-like plane | less than one turn | c and c₊, photons, both + | `GX.adsPhotonSpace_singular` |
| c light-like, W glued (l.1451) | J = one side | in J | extreme BTZ-like, past and future | `GX.ExtremeWedge.extremeWedge_singular` |
| c light-like, cut along `L⁺` (l.1445) | the fixed page | exactly one turn | c, photon, + iff γ moves `L⁺` into its causal past | `GX.PhotonCut.cut_every` |
| the wedge turning m times (l.1335) | any not fixed | near m turns | degree 2m | on the link: `GX.exists_isWedgeLinkTurns` |

Reading of the sign on the table, in one sentence: if `f(t₀)` is before the end of the turn, g moves `t₀` backwards, so the gluing map moves it forwards; if `t₀` is time-like this is « towards t₁ », attraction; if `t₀` is space-like the time-like pages go the other way, repulsion.

### 8.3 The statement the course should have
**Definition.** Let N be a regular spacetime of curvature κ (an `(G_κ, X_κ)`-manifold). A *family of ends* of N is: a set I; for each `i ∈ I`, a circle `L_i` which is not regular, an open set `V_i` of the model `e(𝔢(L_i))` whose intersection `r_i` with the singular line is connected and not empty, and an isometry `j_i` from `V_i ∖ r_i` onto
an open set of N. It is *separated* if (a) for no i is there a net of `V_i ∖ r_i` that converges to a point of `r_i` and whose image converges in N; (b) for `i ≠ k`, a point of `r_i` and a point of `r_k` have neighbourhoods in `V_i`, `V_k` whose images in N are disjoint.

**Theorem 1 (adjoining lines).** Let N be a Hausdorff regular spacetime with a family of ends, and M the quotient of `N ⊔ ⨆ V_i` by `x ∼ j_i(x)`.
1. M is Hausdorff if and only if the family is separated. Suppose it is.
2. M is a singular spacetime of curvature κ. N is an open dense part of it, its regular part. The singular set is the disjoint union of the `r_i`. The singular lines are the connected non-empty parts of the `r_i`, and there is no interaction.
3. Each link of each point of `r_i` is `L_i` or its antipode, up to an isometry. So the type, the degree, the sign, the numbers of local futures and pasts of `r_i` are those of `L_i`.
4. There is no other structure of singular spacetime on M which induces that of N. A singular spacetime covered by compatible isometric embeddings of N and of the `V_i`, in which the images of the `r_i` are disjoint, is isomorphic to M.
*Proof in five lines.* Glue (T7). The Hausdorff criterion is that of a gluing: two points that are not separated are on two boundaries. (2) is local, and N is dense because a line has an empty interior in the book. (3) is S4. (4) is S7, with the universal property of the gluing.

**Theorem 2 (sectors: how the ends come).** Let `X̃` be the universal cover of `X_κ`, F a closed subset, P ⊂ F (the *first face*), and σ an isometry with `σ(P) ⊂ F`, `P ∩ σ(P) = ∅`, and `σ(x) = x` for `x ∈ closure(P) ∖ P`; let Λ be a closed subset of F that contains `closure(P) ∖ P`, whose points σ fixes. Suppose that:
(i) off Λ, the faces are ordinary: each point of P has a neighbourhood O in `X̃` in which P is a hypersurface with two sides, one in F and the other one sent into F by σ; each point of `F ∖ Λ` off `P ∪ σ(P)` is interior to F;
(ii) Λ is a union of arcs of geodesics, and around each point x of Λ there are a cone chart of `X̃` along the line, a circle `L = L(f, J)` and `t₀ ∈ J` such that, in this chart, F is the union of the pages of `[t₀, f(t₀)]` (each of them once), P is the page `t₀`, and σ is the element of `Γ_p` under f.
Then `F/(x ∼ σ(x), x ∈ P)` is Hausdorff and locally compact, and it is a singular spacetime as in Theorem 1, where N is the image of `F ∖ Λ`, and the line through x has the link L.
*Proof.* T6 gives the topology, and the Hausdorff property once for all. (i) gives the charts of N. (ii) gives a local model at each point of Λ: the chart carries the sector with its ends glued onto `e(𝔢(L))`. Off Λ these charts are compatible. The assertions (2), (3), (4) of Theorem 1 then hold, with the same proofs, the lines being the components of the image of Λ.
If one cone chart contains a whole line, this is Theorem 1 with one end for each line; if not (time-like lines in `ũAdS₃`), several charts follow each other along one line, and Theorem 1 as stated does not apply.
**Remarks for the course.** (a) The same theorem with several faces `(P_a, σ_a)`, or with pieces `F_b` taken in `X̃` cut open along a hypersurface, gives the cuts and the insertions (F is then not a subset of `X̃`, but a surface-like domain over it) and the polyhedra of the first course (`thm:polyhedra`), whose theorem should then be quoted as the case of a finite family of polyhedra and of time-like or « first » light-like edges.
Theorem 2 removes the restriction on the edges: every edge whose turn `h_e` is the identity on it gives a singular line, or a regular one, with `f` the sum of the wedges. (b) A line that is long has one L: check (ii) at one point only, by S4. (c) In `X̃ = ũAdS₃` with c space-like or light-like, one cone chart contains the whole line; with c time-like it does not, and (ii) is asked around each point.

**What Lean needs for it.** Theorem 1: take `GX.AdjoinLinesData` with `e(𝔢(L_i))` in place of ℬ. The general part is `GX.Adjoin.*`, (3) is `GX.SingularChartStructure.IsSingLinePointVia.linkType_eq_or_antipode` and `GX.SingularChartStructure.IsIsoEmbedding.isSingLinePointVia`, (4) is `GX.Adjoin.exists_homeomorph` and `GX.SingularChartStructure.IsSingLinePointVia.no_regular_extension` (which wants `ρ ≠ 1`: see S7 for the lines with trivial
holonomy). Nothing in it uses κ = −1. Theorem 2: `GX.AdSPhotonSpace.IsLeafGlue` is general already, `GX.GammaLinkCircle.DevData.IsGlueLine.leafHomeo` is for `ũAdS₃`, and the regular structure of a glued closed set exists in the two cases « slab » and « slope » only. By hand until then; every construction of the table is already certified by its own theorem.

### 8.4 What these constructions become
With Theorem 2, each line of the table is an *example of two lines*: name F, P, σ, read `t₀` and `f(t₀)`, and look at the list (S5) and at the picture (2). The chapter should prove in full only: the surgery W removed / W glued for a space-like c (which needs the geometry of `c₊`: E is the set of the points whose page is future time-like, seen from c and from `c₊`), and the metric of S10.
The others are exercises with solutions: V removed and V glued; the light-like case, by the same words with « slope » for « rapidity »; the cut, with the criterion « + iff γ moves the half-plane into its causal past ».

Facts of geometry that these examples use, and where they are: `c₊` and the components of the complement of `c ∪ c₊ ∪ P₁ ∪ P₂` (space-like: `GX.AdSBTZData.isComponent_W_iff`, `GX.AdSBTZData.isComponent_other`; light-like: `GX.adsPhotonData_printed`); the isometry from one face to the other is unique (`GX.existsUnique_adsBTZData`, `GX.IsAdsPhotonData.existsUnique_glue`, `GX.GeneralLine.HalfPlanes.existsUnique_glue`);
two space-like half-planes with the same boundary are one above the other, or on opposite sides and then nothing can be glued (`GX.GeneralLine.pair_trichotomy`); the light-like half-planes (`GX.CutGlueAdS.nullPlane_causal`, `GX.PhotonCut.light_halfPlanes`); in which sense γ moves them (`GX.CutGlueAdS.push_iff`, `GX.PhotonCut.push_iff`).
