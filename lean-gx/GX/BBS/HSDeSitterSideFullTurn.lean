import GX.BBS.HSDeSitterSide
import GX.BBS.HSRegionShapes

/-!
# The developing map from the de Sitter side is onto, light-like points allowed on the two circles

Research target `T-bbs-ds-side-full-turn` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N65 § 5, case 2), the de Sitter half of `bbsprop:hyphyp`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2056–2148) when the two circles of photons carry light-like points. **No label is marked** (SCOPE (a)). 0 `sorry`, standard axioms only.

> If $C'$ is an extreme BTZ-like singularity, the proposition is proved. Hence we are
> reduced to the case where $C'$ is a circle of photons. (l.2069–2070)
>
> The developing map $\cD: \widetilde{T}' \to \R\PP^1 \times \R\PP^1 \setminus \kD$ maps every leaf of
> $\widetilde{\cF}'_{1}$ into a fiber $\{ \ast \} \times \R\PP^1$. Besides, as affine lines, they are complete affine lines,
> meaning that they still develop onto the entire geodesic $\{ \ast \} \times (\R\PP^1 \setminus \{ \ast \})$. (l.2107–2109)

## Main declarations

`A` is the HS-structure on `Σ = M`, `𝒮 = A.sing`, `b` a sign (`true` future), `ε = ±1` the foliation, `ℝP̃¹ = ℝ`. `(E, D)` is a de Sitter-side pair `IsSidePair A T Z b E D` of
`GX.BBS.HSDeSitterSide`: `E : ℝ → Z` a periodic covering, `D : ℝ → ℝ` a continuous map that reads the ends on `Z` of the leaves of `T`.

* **The theorem** `full_turn`: `Σ` compact, no photon of degree `≥ 4`, `T ∈ A.dsRegions`, `T ∩ 𝒮 = ∅`, no closed causal curve contained in `T`, no isolated photon in `frontier T`, `Z` a component of
  the non-isolated photons, a circle, with a point of sign `b` in `closure T`. Then a pair exists, and for **every** pair `D` is onto. `GX.DeSitterSide.IsSidePair.surjective`: the same from
  `GX.DeSitterSide.Hyps`. `holonomy_of_side`: the structure on `Z` from the de Sitter side (`GX.DeSitterSide.sideChartedSpace`) is not of degree `0`, in the sense of `GX.AnnulusFullTurn.IsDegreeZero` (no lifted holonomy has a
  fixed point), and `f x > x` for each of its lifted holonomies `f` and all `x`.
* **The leaf** `leaf_turn` (l.2107–2109): the `ε`-leaf of `T` that ends at `E a`, run by `c : ℝ → T`; the `(−ε)`-leaf through `c s` ends at `E (β s)`, `β` continuous; `s ↦ D (β s)` is injective with image
  `]D a, D a + 1[` or `]D a − 1, D a[`, according to the sign `ε · turnSign b`.
* **One element along a leaf** `exists_one_element`: at every `p ∈ T`, one `G ∈ SO₀(1,2)` reads the ends of the leaves of both foliations, for suitable parameters `a`, `a'` of the ends of the two half-leaves of `p`. In
  `GX.DeSitterSide.IsSidePair.reads_both` this is near `Z` only.
* **The steps**, for `Between A T Z`: the data of `GX.DeSitterSide.Side` near `Z`, saturation to the past, and at the other end of every leaf a photon, regular or singular, near which the de Sitter side has a development (`exists_dev`).
  `Between.exists_leafPath`, `Between.exists_readsBoth`, `Between.ne`, `Between.strictMono`, `Between.turn`, `Between.surjective`: the steps of `GX.AnnulusFullTurn`, where `Fibred` asks that `Z` and the past ends be regular.
  `Between.tendsto_bdAngle`, **the far end**: `−dev`, `dev` a development near the end `z` for the antipodal structure, reads the two labels of `c s` by one element on the whole end of the leaf, and both labels tend to `dev z`; so
  `D (β s)` returns to `D a` modulo `ℤ`. No chart at `z` is used, and no direction of the leaf at a singular `z`.
* **Instances** `instance_lightlike`, both signs `b`: for each of the types `.lightlike b c 2`, both `c`, and `.trivialHolonomy 2`, one circle of that type whose suspension satisfies all the hypotheses, with the singular apex `p̄` on `Z`,
  and with the singular apex `−p̄` as the other end of an `ε`-leaf of `T`, both `ε`.
* **The hypothesis on isolated photons is used** `isolated_needed`, both signs `b`: on the suspension of one circle of type `.extremeBTZ (!b)` all the other hypotheses hold, `p̄` is an isolated photon in `frontier T`, `Z` has no singular
  point, pairs exist and none is onto. `extreme_photons`: `Z` as a graph over the circle; `extreme_pair`: a pair that is not onto (in its proof, the developed photon is on an arc from `p` to `−p`, so never `−p`).

## Hypothesis checklist

| roadmap (T-bbs-ds-side-full-turn) / BBS | here |
|---|---|
| « `A` a singular HS-surface on a compact `M` » | ✓ carried |
| « no photon of degree `≥ 4` » | ✓ carried; for all the photons of `Σ`. In the paper it is part of « causal » (l.1116) |
| « `T ∈ A.dsRegions` with `T ∩ A.sing = ∅` » | ✓ carried; the second is **not in the paper** (SCOPE (b)) |
| « no closed causal curve contained in `T` » (l.2044) | ✓ carried |
| « no isolated photon in `frontier T` » | ✓ carried; used (`isolated_needed`) |
| « `Z ∈ nonisolatedComponents A.photonPart` homeomorphic to Circle with a point of sign `b` in `closure T` » | ✓ carried |
| « for every de Sitter-side pair `(E, D)` of `T`, `Z`, `b` » | ✓ and one exists |
| connected (l.1862), positive (l.2058) | ⚠ weakened: not used |

## SCOPE (disclosed)

* **(a) What is missing from `bbsprop:hyphyp`.** The hyperbolic region `H` does not appear, nor « `H̄` is not homeomorphic to the disk ». The conclusion is on the structure from the de Sitter side; at a light-like point of `Z` it is
  not compared here with the one from the hyperbolic side, which may differ from it (l.1923–1926) and is the one of `bbsprop:hypdegree0`; the comparison is `GX.LightlikeSides.lightlike_two_sides`. If `Z` has no singular point, whatever the photons at the other ends of the leaves are, the pairs
  are the developing pairs of the charts of `A` (`GX.DeSitterSide.isDev_iff_isSidePair`), so `Z` is not of degree `0` in the sense of `GX.AnnulusFullTurn.CircleOfDegreeZero`; this is not stated here. No contradiction is derived.
* **(b) The singular points in `T`** are excluded. For a BTZ-like point, the first alternative of the conclusion (l.2061), whether `D` is onto is not decided here. For a tachyon in `T` the paper uses its regularization (l.2074–2096); no
  surgery is made here, neither for tachyons nor for the light-like points of `Z`. If every singular point of `T` is in `S₂` and positive of record and `T` contains, for `ε = ±1`, no closed `ε`-leaf continued through `S₂`, the other hypotheses being those of `full_turn`, `D` is onto: `GX.TurnTachyon.turn_tachyon`.
* **(c) The isolated photons.** `isolated_needed` has an extreme BTZ-like point in `frontier T`, the second alternative of the conclusion (l.2061–2062).
* **(d) The closed causal curves.** The hypothesis on them is used: on the regular HS-torus, for one de Sitter region `T`, which contains a closed causal curve, and its circle of photons of sign `b` (both `b`), a de Sitter-side pair exists and no `D` is onto (`GX.SideLocal.instance_torus`).
  That the other hypotheses of `full_turn` hold there is compiled in `lean-gx/campaign/T-bbs-ds-side-tachyon/AUDIT-1.json`, `probe_torus`, not in the library. For the developing pairs in the charts of a circle without singular point see
  `GX.AnnulusFullTurn.no_ccc_needed_torus`.
* **(e) The circle.** `Z` homeomorphic to the circle is a hypothesis, proved in the instances. For the photons at the other ends of the leaves no circle is a hypothesis, and none is claimed.
* **(f) The structure** on `Z` is the reading of l.1907–1916 taken in `GX.BBS.HSDeSitterSide`, SCOPE (a) and (c).
* **(g)** In `leaf_turn` the image of `D ∘ β` is found from its limits at the two ends. The developing map of the universal cover of `T` (l.2107) is not constructed, nor `W` (l.2110). Under the hypotheses of `full_turn`, `T` is the strip `{x − 1 < y < x}` of the plane of labels modulo the holonomy: `GX.AnnulusNormalForm.annulus_normal_form`.
* **(h)** Positivity is not used, so neither convention (OQ-179) matters.
* **(i) Repeated proofs.** `Between.exists_leafPath`, `ne`, `strictMono`, `turn`, `surjective`, and much of `leaf_turn`, repeat proofs of `GX.BBS.HSAnnulusFullTurn`, which are stated for `Fibred`. `Fibred` implies `Between`; this is not
  stated here. One copy would do.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSDeSitterSide` (and through it on `GX.BBS.HSAnnulusFullTurn`, `GX.BBS.HSRegionAnnulus`,
`GX.BBS.HSLeafEndsNoTachyon`) and, for `isolated_needed`, `GX.BBS.HSRegionShapes`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular GX.LeafSinkLight GX.RegionAnnulus
open GX.AnnulusFullTurn (Reads ReadsBoth LeafPath signed turnSign int_eq_zero_of_abs strictMono_of_right eq_of_eventually_smul)
open GX.DeSitterSide

namespace GX.DeSitterSideFullTurn

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. A region between a circle of photons and photons of the other sign -/

section Turn

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M} {ε η : ℝ}

/-- **The data on `T`, future form**: those of `GX.DeSitterSide.Side` on the side of `Z`, where the points may be singular; `T` has no
singular point and is a union of leaves of both foliations; every past half-leaf ends at a photon `z` of `∂ℍ²₋(Σ)`, regular or singular, near
which the de Sitter side has a development for the antipodal structure (`GX.DeSitterSide.IsSideDev`). -/
structure Between (A : SingularHSStructure M) (T Z : Set M) : Prop extends Side A T Z where
  ds : T ⊆ A.regDeSitter
  sat' : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, ∀ w, A.IsoFutLeafRel ε w p → w ∈ T
  far : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, ∃ z, PastEnd A ε p z ∧ z ∈ PhotonSides.bdPart A.neg true ∧
    ∃ V ∈ 𝓝 z, ∃ dev, IsSideDev A.neg V dev

variable {E : ℝ → Z} {D : ℝ → ℝ} {e : OpenPartialHomeomorph M (HS 2)} {p : M} {a : ℝ} {G G' : Causal.Flat.lorentz 2}

theorem Between.prodT (hF : Between A T Z) (η : ℝ) (hη : η ^ 2 = 1) : ∃ Ψ : T ≃ₜ Z × ℝ, (∀ p : T, FutureEnd A η p (Ψ p).1) ∧
    ∀ p p' : T, A.IsoFutLeafRel η p p' ↔ (Ψ p).1 = (Ψ p').1 ∧ (Ψ p).2 ≤ (Ψ p').2 := by
  have h := hF.prod η hη
  rwa [show T \ A.sing = T from sdiff_eq_left.2 (Set.disjoint_left.2 fun p hp => (A.mem_regDeSitter_iff.1 (hF.ds hp)).1)] at h

/-- The points of `Z` are not de Sitter points. -/
theorem Between.notMem (hF : Between A T Z) {z : M} (hz : z ∈ Z) : z ∉ A.regDeSitter := fun h => by
  obtain ⟨V, hV, dev, hd⟩ := hF.dev z hz
  exact Set.disjoint_left.1 (HS.pairwise_disjoint_piece (by decide)) (hd.photon z (mem_of_mem_nhds hV) (hF.photon hz))
    (hd.mem_deSitter (mem_of_mem_nhds hV) h)

/-- Near the photon `E a`, regular or singular, the `η`-half-leaves end at `E a'`, `a'` near `a`. -/
theorem Between.eventually_moving [T2Space M] (hF : Between A T Z) (hη : η ^ 2 = 1) (hEo : IsOpenMap E)
    {N : Set ℝ} (hN : N ∈ 𝓝 a) : ∀ᶠ q in 𝓝 (E a : M), q ∈ T → ∃ a' ∈ N, FutureEnd A η q (E a') := by
  obtain ⟨V, hV, hVN⟩ := (mem_nhds_subtype _ _ _).1 (hEo.image_mem_nhds hN)
  obtain ⟨Ψ, h1, -⟩ := hF.prodT η hη
  filter_upwards [hF.sink η hη (E a) (E a).2 V hV] with q hq hqT
  obtain ⟨z', h2, -, h3, -⟩ := hq (hF.ds hqT)
  have h4 := futureEnd_unique h3 (h1 ⟨q, hqT⟩)
  rw [h4] at h2
  obtain ⟨a', ha', h5⟩ := hVN (show (Ψ ⟨q, hqT⟩).1 ∈ _ from h2)
  exact ⟨a', ha', by rw [h5]; exact h1 ⟨q, hqT⟩⟩

/-- **Existence of the leaf path over `a`**, with `β s → a` at the photon `E a`. -/
theorem Between.exists_leafPath [T2Space M] (hF : Between A T Z) (hε : ε ^ 2 = 1) (hE : IsPeriodicCover E) (a : ℝ) :
    ∃ c β, LeafPath A T E ε a c β ∧ Tendsto β atTop (𝓝 a) := by
  have hEo : IsOpenMap E := hE.isCoveringMap.isLocalHomeomorph.isOpenMap
  have hε' := neg_sq_eq_one hε
  obtain ⟨Ψ, h1, h2⟩ := hF.prodT ε hε
  obtain ⟨Φ, h3, -⟩ := hF.prodT (-ε) hε'
  set c₀ : ℝ → T := fun s => Ψ.symm (E a, s) with hc₀
  have hc₀c : Continuous c₀ := Ψ.symm.continuous.comp (by fun_prop)
  have hΨ : ∀ s, Ψ (c₀ s) = (E a, s) := fun s => Ψ.apply_symm_apply _
  have hfix : ∀ s, FutureEnd A ε (c₀ s) (E a) := fun s => by have := h1 (c₀ s); rwa [hΨ] at this
  have hrel : ∀ s s', A.IsoFutLeafRel ε (c₀ s) (c₀ s') ↔ s ≤ s' := fun s s' => by
    rw [h2, hΨ, hΨ]; simp
  have honto : ∀ s w, A.IsoFutLeafRel ε (c₀ s) w ∨ A.IsoFutLeafRel ε w (c₀ s) → ∃ s', (c₀ s' : M) = w := by
    intro s w hw
    have key : ∃ hw : w ∈ T, (Ψ ⟨w, hw⟩).1 = E a := by
      rcases hw with hw | hw
      · have hwT := hF.sat ε hε _ (c₀ s).2 w hw
        have := ((h2 (c₀ s) ⟨w, hwT⟩).1 hw).1
        rw [hΨ] at this
        exact ⟨hwT, this.symm⟩
      · have hwT := hF.sat' ε hε _ (c₀ s).2 w hw
        have := ((h2 ⟨w, hwT⟩ (c₀ s)).1 hw).1
        rw [hΨ] at this
        exact ⟨hwT, this⟩
    obtain ⟨hwT, h⟩ := key
    refine ⟨(Ψ ⟨w, hwT⟩).2, ?_⟩
    simp only [hc₀, ← h, Prod.mk.eta, Homeomorph.symm_apply_apply]
  have htop : Tendsto (fun s => (c₀ s : M)) atTop (𝓝 (E a : M)) := fun V hV => by
    obtain ⟨q, hq, hqV⟩ := ConvergesTo.eventually (hfix 0) SingularHSStructure.isoFutLeafRel_trans hV
    obtain ⟨s₁, rfl⟩ := honto 0 q (Or.inl hq)
    show ∀ᶠ s in atTop, (c₀ s : M) ∈ V
    filter_upwards [eventually_ge_atTop s₁] with s hs
    exact hqV _ ((hrel _ _).2 hs)
  -- the moving end, lifted
  set m : C(ℝ, Z) := ⟨fun s => (Φ (c₀ s)).1, continuous_fst.comp (Φ.continuous.comp hc₀c)⟩ with hm
  have hmoving : ∀ N ∈ 𝓝 a, ∀ᶠ s in atTop, ∃ a' ∈ N, E a' = m s := fun N hN => by
    filter_upwards [htop.eventually (eventually_moving hF hε' hEo hN)] with s hs
    obtain ⟨a', ha', h⟩ := hs (c₀ s).2
    exact ⟨a', ha', Subtype.ext (ConvergesTo.unique (h3 (c₀ s)) h SingularHSStructure.isoFutLeafRel_trans)⟩
  have hN₀ : Ioo (a - 1 / 2) (a + 1 / 2) ∈ 𝓝 a := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hmoving _ hN₀)
  obtain ⟨a₀, ha₀, hEa₀⟩ := hs₀ s₀ le_rfl
  obtain ⟨β, ⟨hβ0, hβ⟩, -⟩ := hE.isCoveringMap.existsUnique_continuousMap_lifts m s₀ a₀ hEa₀
  have hβ' : ∀ s, E (β s) = m s := fun s => congrFun hβ s
  -- it stays in the fundamental interval
  have hstay : ∀ s, s₀ ≤ s → β s ∈ Ioo (a - 1 / 2) (a + 1 / 2) := by
    have hno : ∀ s, s₀ ≤ s → β s ≠ a - 1 / 2 ∧ β s ≠ a + 1 / 2 := fun s hs => by
      obtain ⟨a', ha', h⟩ := hs₀ s hs
      obtain ⟨n, hn⟩ := hE.fiber _ _ (h.trans (hβ' s).symm)
      constructor <;> intro h' <;> rw [h'] at hn
      · have h4 : (-1 : ℝ) < n := by linarith [ha'.1, ha'.2]
        have h5 : (n : ℝ) < 0 := by linarith [ha'.1, ha'.2]
        have h4' : (-1 : ℤ) < n := by exact_mod_cast h4
        have h5' : n < (0 : ℤ) := by exact_mod_cast h5
        omega
      · have h4 : (0 : ℝ) < n := by linarith [ha'.1, ha'.2]
        have h5 : (n : ℝ) < 1 := by linarith [ha'.1, ha'.2]
        have h4' : (0 : ℤ) < n := by exact_mod_cast h4
        have h5' : n < (1 : ℤ) := by exact_mod_cast h5
        omega
    intro s hs
    have hc : ContinuousOn β (Icc s₀ s) := β.continuous.continuousOn
    constructor
    · by_contra hle
      obtain ⟨t, ht, h⟩ := intermediate_value_Icc' hs hc
        (show a - 1 / 2 ∈ Icc (β s) (β s₀) from ⟨not_lt.1 hle, by rw [hβ0]; exact ha₀.1.le⟩)
      exact (hno t ht.1).1 h
    · by_contra hle
      obtain ⟨t, ht, h⟩ := intermediate_value_Icc hs hc
        (show a + 1 / 2 ∈ Icc (β s₀) (β s) from ⟨by rw [hβ0]; exact ha₀.2.le, not_lt.1 hle⟩)
      exact (hno t ht.1).2 h
  refine ⟨fun s => c₀ s, β, ⟨continuous_subtype_val.comp hc₀c, fun s => (c₀ s).2, hfix, hrel, honto, β.continuous,
    fun s => by rw [hβ' s]; exact h3 (c₀ s)⟩, fun N hN => ?_⟩
  show ∀ᶠ s in atTop, β s ∈ N
  filter_upwards [hmoving _ (inter_mem hN hN₀), eventually_ge_atTop s₀] with s ⟨a', ha', h⟩ hs
  obtain ⟨n, hn⟩ := hE.fiber _ _ (h.trans (hβ' s).symm)
  have h4 := hstay s hs
  have h5 := ha'.2
  have : n = 0 := int_eq_zero_of_abs (abs_lt.2 ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩)
  rw [this, Int.cast_zero, add_zero] at hn
  show β s ∈ N
  rw [hn]; exact ha'.1

/-- `K` reads the ends in `f : M → HS²`, a chart or not: for `q ∈ T` near `p` whose future `η`-half-leaf ends at `E a'`, `a'` near `a`, the end of
the `η`-leaf of `f q` in `dS²` is `K • bdAngle (D a')`. For `f` a chart this is `GX.AnnulusFullTurn.Reads`. -/
def ReadsBy (A : SingularHSStructure M) (T : Set M) (E : ℝ → Z) (D : ℝ → ℝ) (η : ℝ) (f : M → HS 2) (p : M) (a : ℝ)
    (K : Causal.Flat.lorentz 2) : Prop :=
  ∀ᶠ x : M × ℝ in 𝓝 (p, a), x.1 ∈ T → FutureEnd A η x.1 (E x.2) → isoField η (f x.1) = K • (bdAngle (D x.2) : HS 2)

/-- **The element is unique**, for one foliation. -/
theorem Between.readsBy_unique [T2Space M] (hF : Between A T Z) (hη : η ^ 2 = 1) (hEc : Continuous E) (hDo : IsOpenMap D) (hp : p ∈ T)
    (hpE : FutureEnd A η p (E a)) {f : M → HS 2} (h : ReadsBy A T E D η f p a G) (h' : ReadsBy A T E D η f p a G') : G = G' := by
  obtain ⟨σ, hσ, hσz, hσT, hσE⟩ := hF.exists_transversal hη hp hpE
  refine eq_of_eventually_smul hDo (a := a) ?_
  have ht : Tendsto (fun a' => (σ (E a'), a')) (𝓝 a) (𝓝 (p, a)) := by
    have := (hσ.comp hEc).tendsto a
    rw [Function.comp_apply, hσz] at this
    exact this.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually h, ht.eventually h'] with a' h3 h4
  rw [← h3 (hσT _) (hσE _), h4 (hσT _) (hσE _)]

variable {c : ℝ → M} {β : ℝ → ℝ}

/-- **One element reads the two ends, all along the leaf**, light-like points allowed on `Z`: it does near `E a` (`GX.DeSitterSide.Side.reads_both`), and
the elements given by the two foliations are locally constant along the leaf. -/
theorem Between.exists_readsBoth [T2Space M] (hF : Between A T Z) (hε : ε ^ 2 = 1) (hEc : Continuous E)
    (hR : ∀ η : ℝ, η ^ 2 = 1 → ReadsEnds A T E D η) (hDo : IsOpenMap D) (hP : LeafPath A T E ε a c β)
    (hβ : Tendsto β atTop (𝓝 a)) (s : ℝ) :
    ∀ e ∈ A.atlas, c s ∈ e.source → ∃ G, ReadsBoth A T E D ε a c β e s G := by
  have hε' := neg_sq_eq_one hε
  have hloc : IsLocallyConstant fun s => ∀ e ∈ A.atlas, c s ∈ e.source →
      ∃ G, ReadsBoth A T E D ε a c β e s G := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    obtain ⟨e, he, hse, -⟩ := id (hF.ds (hP.mem s))
    obtain ⟨G₁, h1⟩ := hR ε hε a (c s) (hP.mem s) (hP.fixed s) e he hse
    obtain ⟨G₂, h2⟩ := hR (-ε) hε' (β s) (c s) (hP.mem s) (hP.moving s) e he hse
    have key : ∀ᶠ s' in 𝓝 s, (∀ e ∈ A.atlas, c s' ∈ e.source → ∃ G, ReadsBoth A T E D ε a c β e s' G) ↔ G₁ = G₂ := by
      have h3 : ContinuousAt (fun s' => (c s', a)) s := (hP.cont.prodMk continuous_const).continuousAt
      have h4 : ContinuousAt (fun s' => (c s', β s')) s := (hP.cont.prodMk hP.contβ).continuousAt
      filter_upwards [h3.eventually (eventually_eventually_nhds.2 h1),
        h4.eventually (eventually_eventually_nhds.2 h2),
        hP.cont.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hse)] with s' h5 h6 h7
      constructor
      · intro h
        obtain ⟨G, h8, h9⟩ := h e he h7
        rw [hF.readsBy_unique hε hEc hDo (hP.mem s') (hP.fixed s') h5 h8,
          hF.readsBy_unique hε' hEc hDo (hP.mem s') (hP.moving s') h6 h9]
      · rintro rfl e' he' h8
        obtain ⟨g, hg⟩ := AnnulusFullTurn.reads_chart (T := T) (E := fun a => (E a : M)) (D := D) he he'
          (hF.ds (hP.mem s')) h7 h8
        exact ⟨_, hg ε hε _ _ h5, hg (-ε) hε' _ _ h6⟩
    filter_upwards [key] with s' hs'
    exact propext (hs'.trans key.self_of_nhds.symm)
  -- near the photon
  obtain ⟨N, hN, W, hW, hNW⟩ := hF.reads_both hEc hε (hR ε hε) a
  obtain ⟨s₀, h1, h2⟩ := ((hP.tendsto_end.eventually hW).and (hβ.eventually hN)).exists
  rw [hloc.apply_eq_of_preconnectedSpace s s₀]
  intro e he hse
  obtain ⟨G, hG⟩ := hNW (c s₀) h1 (hF.ds (hP.mem s₀)) e he hse
  exact ⟨G, hG ε hε a (mem_of_mem_nhds hN), hG (-ε) hε' (β s₀) h2⟩

/-- **The moving label is never the fixed one.** -/
theorem Between.ne [T2Space M] (hF : Between A T Z) (hε : ε ^ 2 = 1) (hP : LeafPath A T E ε a c β)
    (hB : ∀ s, ∀ e ∈ A.atlas, c s ∈ e.source → ∃ G, ReadsBoth A T E D ε a c β e s G) (s : ℝ) (n : ℤ) :
    D (β s) ≠ D a + n := fun h => by
  obtain ⟨e, he, hse, hd⟩ := hF.ds (hP.mem s)
  obtain ⟨G, hG⟩ := hB s e he hse
  obtain ⟨h1, h2⟩ := hG.eq hP
  refine AnnulusFullTurn.isoField_ne hε hd ?_
  rw [h1, h2, bdAngle_eq_bdAngle_iff.2 ⟨n, h⟩]

/-- **The moving label turns in the direction `ε`** along the leaf. -/
theorem Between.strictMono [T2Space M] (hF : Between A T Z) (hε : ε ^ 2 = 1) (hDc : Continuous D)
    (hP : LeafPath A T E ε a c β)
    (hB : ∀ s, ∀ e ∈ A.atlas, c s ∈ e.source → ∃ G, ReadsBoth A T E D ε a c β e s G) :
    StrictMono fun s => ε * D (β s) := by
  refine strictMono_of_right (continuous_const.mul (hDc.comp hP.contβ)) fun s => ?_
  obtain ⟨e, he, hse, hd⟩ := hF.ds (hP.mem s)
  obtain ⟨G, hG⟩ := hB s e he hse
  set σ : HS.piece 2 .deSitter := ⟨e (c s), hd⟩ with hσ
  obtain ⟨g, hgc, hgm, hg⟩ := exists_continuous_bdAngle_isoCurve hε σ
  obtain ⟨F, hFc, hFm, hFG⟩ := exists_continuous_strictMono_bdAngle_smul G
  -- the arc of the leaf after `c s`, in the chart
  have h0 : isoCurve ε (e (c s)) 0 ∈ e.target := by rw [isoCurve_zero]; exact e.map_source hse
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    ((continuous_isoCurve hε hd).continuousAt.preimage_mem_nhds (e.open_target.mem_nhds h0))
    (hgc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (g 0) (show (0 : ℝ) < 1 / 2 by norm_num))))
  have hin : ∀ t ∈ Icc 0 (δ / 2), t ∈ Metric.ball (0 : ℝ) δ := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
  have htar : ∀ t ∈ Icc 0 (δ / 2), isoCurve ε (e (c s)) t ∈ e.target := fun t ht => (hball (hin t ht)).1
  have hc0 : e.symm (isoCurve ε (e (c s)) 0) = c s := by rw [isoCurve_zero, e.left_inv hse]
  have hδ0 : 0 ≤ δ / 2 := by linarith
  have harc : A.IsoFutLeafRel ε (c s) (e.symm (isoCurve ε (e (c s)) (δ / 2))) := by
    have := isoFutArc_of_isoCurve hε he hd hδ0 htar
    rw [hc0] at this
    exact Relation.TransGen.single this
  obtain ⟨s₁, hs₁⟩ := hP.onto s _ (Or.inl harc)
  have hss : s < s₁ := by
    refine ((hP.rel s s₁).1 (by rw [hs₁]; exact harc)).lt_of_ne fun h => ?_
    rw [← h] at hs₁
    have h1 := congrArg e hs₁
    rw [e.right_inv (htar _ ⟨hδ0, le_rfl⟩)] at h1
    have h2 : isoCurve ε (e (c s)) 0 = isoCurve ε (e (c s)) (δ / 2) := by rw [isoCurve_zero]; exact h1
    have := isoCurve_injective hε hd h2
    linarith
  have hreach : ∀ s' ∈ Ioo s s₁, ∃ t ∈ Ioc 0 (δ / 2), c s' = e.symm (isoCurve ε (e (c s)) t) := by
    intro s' hs'
    have hstd : A.IsoStdArc ε e (e (c s)) (δ / 2) := ⟨he, hd, hδ0, htar⟩
    rcases mem_arc_or hε (z := (E a : M)) (hF.notMem (E a).2) hstd
      (by rw [← hs₁]; exact hP.fixed s₁) (w := c s') (by rw [hc0]; exact (hP.rel _ _).2 hs'.1.le) with ⟨t, ht, h⟩ | h
    · refine ⟨t, ⟨ht.1.lt_of_ne ?_, ht.2⟩, h.symm⟩
      rintro rfl
      rw [hc0] at h
      exact hs'.1.ne (hP.injective hF.ds h)
    · rw [← hs₁] at h
      exact absurd ((hP.rel _ _).1 h) (not_le.2 hs'.2)
  -- the labels
  have hlab : ∀ s' t, ReadsBoth A T E D ε a c β e s' G → e (c s') = isoCurve ε (e (c s)) t →
      ∃ n : ℤ, F (D (β s')) = g t + n := fun s' t h h' => by
    have h1 := (h.eq hP).2
    have h2 : isoField (-ε) (e (c s')) = (bdAngle (g t) : HS 2) := by
      rw [h', ← hg]; exact AnnulusFullTurn.isoField_neg_eq hε (isoCurvePt hε σ t)
    rw [h2, ← coe_smul_piece, hFG] at h1
    exact bdAngle_eq_bdAngle_iff.1 (Subtype.ext h1.symm)
  obtain ⟨n, hn⟩ := hlab s 0 hG (by rw [isoCurve_zero])
  have hnear : ∀ᶠ s' in 𝓝 s, F (D (β s')) ∈ Metric.ball (F (D (β s))) (1 / 2) :=
    (hFc.comp (hDc.comp hP.contβ)).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by norm_num))
  filter_upwards [Ioo_mem_nhdsGT hss, nhdsWithin_le_nhds (hG.eventually hP), nhdsWithin_le_nhds hnear]
    with s' h1 h2 h3
  obtain ⟨t, ht, h4⟩ := hreach s' h1
  have ht' : t ∈ Icc 0 (δ / 2) := ⟨ht.1.le, ht.2⟩
  obtain ⟨n', hn'⟩ := hlab s' t h2 (by rw [h4, e.right_inv (htar t ht')])
  have h5 : |g t - g 0| < 1 / 2 := by
    have := (hball (hin t ht')).2; rwa [mem_preimage, Metric.mem_ball, Real.dist_eq] at this
  rw [Metric.mem_ball, Real.dist_eq, hn, hn'] at h3
  have h6 : n' - n = 0 := int_eq_zero_of_abs (by
    push_cast
    have := abs_lt.1 h3; have := abs_lt.1 h5
    exact abs_lt.2 ⟨by linarith, by linarith⟩)
  obtain rfl : n' = n := by omega
  have h7 : ε * g 0 < ε * g t := hgm ht.1
  have h8 : ε * F (D (β s)) < ε * F (D (β s')) := by rw [hn, hn', mul_add, mul_add]; linarith
  show ε * D (β s) < ε * D (β s')
  rcases eq_one_or_neg_one hε with rfl | rfl
  · rw [one_mul, one_mul] at h8 ⊢; exact hFm.lt_iff_lt.1 h8
  · rw [neg_one_mul, neg_one_mul, neg_lt_neg_iff] at h8 ⊢; exact hFm.lt_iff_lt.1 h8

/-- **At the other end the moving label returns to the fixed one**, also when the other end is a light-like point: near it a development of the
de Sitter side for the antipodal structure reads the two labels with one element, and both tend to its value there. -/
theorem Between.tendsto_bdAngle [T2Space M] (hF : Between A T Z) (hε : ε ^ 2 = 1) (hEc : Continuous E)
    (hDo : IsOpenMap D) (hP : LeafPath A T E ε a c β)
    (hB : ∀ s, ∀ e ∈ A.atlas, c s ∈ e.source → ∃ G, ReadsBoth A T E D ε a c β e s G) :
    Tendsto (fun s => bdAngle (D (β s))) atBot (𝓝 (bdAngle (D a))) := by
  have hε' := neg_sq_eq_one hε
  obtain ⟨z, hz, hzb, V, hV, dev, hd⟩ := hF.far ε hε (c 0) (hP.mem 0)
  have hcz := hP.tendsto_past hz
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 (hcz.eventually hV)
  have hneg : ∀ s, c s ∈ A.neg.regDeSitter := fun s => by
    rw [SingularHSStructure.regDeSitter_neg]; exact hF.ds (hP.mem s)
  have hdd : ∀ s ≤ s₂, dev (c s) ∈ HS.piece 2 .deSitter := fun s hs => hd.mem_deSitter (hs₂ s hs) (hneg s)
  -- the function read: minus the development
  set f : M → HS 2 := fun w => -dev w with hf
  have hfd : ∀ s ≤ s₂, f (c s) ∈ HS.piece 2 .deSitter := fun s hs => neg_mem_deSitter_iff'.2 (hdd s hs)
  let RB : ℝ → Causal.Flat.lorentz 2 → Prop := fun s K =>
    ReadsBy A T E D ε f (c s) a K ∧ ReadsBy A T E D (-ε) f (c s) (β s) K
  have hex : ∀ s ≤ s₂, ∃ K, RB s K := by
    intro s hs
    obtain ⟨_, ⟨e, he, rfl⟩, hse, g, hg⟩ := hd.reads (c s) (hs₂ s hs) (hneg s)
    replace hse : c s ∈ e.source := by rwa [SingularHSStructure.negChart_source] at hse
    obtain ⟨G, hG⟩ := hB s e he hse
    have hg' : ∀ᶠ w in 𝓝 (c s), e w = g • f w := by
      filter_upwards [hg] with w hw
      have hw' : -(e w) = g • dev w := hw
      rw [hf]; simp only; rw [hs_smul_neg, ← hw', neg_neg]
    have hev : ∀ᶠ w in 𝓝 (c s), w ∈ e.source := e.open_source.mem_nhds hse
    have key : ∀ (η : ℝ) (_ : η ^ 2 = 1) (a' : ℝ), Reads A T (fun a => (E a : M)) D η e (c s) a' G →
        ReadsBy A T E D η f (c s) a' (g⁻¹ * G) := fun η hη a' h => by
      filter_upwards [h, continuousAt_fst.eventually hg', continuousAt_fst.eventually hev] with x h1 h2 h3 hT hE
      have h4 := h1 hT hE
      have h5 : f x.1 = g⁻¹ • e x.1 := by rw [h2, inv_smul_smul]
      rw [h5, isoField_smul hη _ ((A.mem_regDeSitter_iff.1 (hF.ds hT)).2 e he h3), h4, mul_smul]
    exact ⟨g⁻¹ * G, key ε hε a hG.1, key (-ε) hε' (β s) hG.2⟩
  -- one element on the whole end of the leaf
  have hRBev : ∀ {s K}, RB s K → ∀ᶠ s' in 𝓝 s, RB s' K := fun {s K} h => by
    have h1 : ContinuousAt (fun s' => (c s', a)) s := (hP.cont.prodMk continuous_const).continuousAt
    have h2 : ContinuousAt (fun s' => (c s', β s')) s := (hP.cont.prodMk hP.contβ).continuousAt
    exact (h1.eventually (eventually_eventually_nhds.2 h.1)).and (h2.eventually (eventually_eventually_nhds.2 h.2))
  have huniq : ∀ {s K K'}, RB s K → RB s K' → K = K' := fun {s} _ _ h h' =>
    hF.readsBy_unique hε hEc hDo (hP.mem s) (hP.fixed s) h.1 h'.1
  obtain ⟨K, hK⟩ := hex s₂ le_rfl
  have hall : ∀ s ≤ s₂, RB s K := fun s hs =>
    (isPreconnected_Iic (a := s₂)).induction₂' (fun x y => ∀ K, RB x K → RB y K) (fun x hx => by
        obtain ⟨K₀, hK₀⟩ := hex x hx
        filter_upwards [nhdsWithin_le_nhds (hRBev hK₀)] with y hy
        exact ⟨fun K h => huniq hK₀ h ▸ hy, fun K h => huniq hy h ▸ hK₀⟩)
      (fun x y z _ _ _ h1 h2 K h => h2 K (h1 K h)) self_mem_Iic hs K hK
  have heq : ∀ s ≤ s₂, isoField ε (f (c s)) = K • (bdAngle (D a) : HS 2) ∧
      isoField (-ε) (f (c s)) = K • (bdAngle (D (β s)) : HS 2) := fun s hs =>
    ⟨(hall s hs).1.self_of_nhds (hP.mem s) (hP.fixed s), (hall s hs).2.self_of_nhds (hP.mem s) (hP.moving s)⟩
  -- both labels tend to the value of the development at the end
  have hdz : dev z ∈ HS.piece 2 .bdPlus := hd.photon z (mem_of_mem_nhds hV) hzb
  have hfz : f z ∈ HS.piece 2 .bdMinus := HS.neg_mem_bdMinus_iff.2 hdz
  have hlimf : Tendsto (fun s => f (c s)) atBot (𝓝 (f z)) := by
    have h1 : Tendsto (fun s => dev (c s)) atBot (𝓝 (dev z)) :=
      (hd.cont z ⟨mem_of_mem_nhds hV, Or.inr hzb⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hcz, (eventually_le_atBot s₂).mono fun s hs => ⟨hs₂ s hs, Or.inl (hneg s)⟩⟩)
    exact (continuous_neg.tendsto _).comp h1
  have hzc : f z ∈ HS.closedDS := HS.mem_closedDS_iff.2 (Or.inr (Or.inr hfz))
  have hlim : ∀ η : ℝ, η ^ 2 = 1 → Tendsto (fun s => isoField η (f (c s))) atBot (𝓝 (-(f z))) := by
    intro η hη
    have hη' := neg_sq_eq_one hη
    have hc : Continuous fun σ : HS.closedDS => (iota (-η) hη' σ : HS 2) :=
      continuous_subtype_val.comp (continuous_iota hη')
    intro V hV
    have h1 : (fun σ : HS.closedDS => (iota (-η) hη' σ : HS 2)) ⁻¹' V ∈ 𝓝 (⟨f z, hzc⟩ : HS.closedDS) := by
      refine hc.continuousAt.preimage_mem_nhds ?_
      rw [iota_of_mem_bdMinus hη' (σ := ⟨f z, hzc⟩) hfz]
      exact hV
    obtain ⟨U, hU, hUV⟩ := (mem_nhds_subtype _ _ _).1 h1
    show ∀ᶠ s in atBot, isoField η (f (c s)) ∈ V
    filter_upwards [hlimf.eventually hU, eventually_le_atBot s₂] with s h2 h3
    rw [coe_isoField_eq_iota hη ⟨_, mem_closedDS_of_mem_deSitter (hfd s h3)⟩]
    exact hUV (show (⟨f (c s), mem_closedDS_of_mem_deSitter (hfd s h3)⟩ : HS.closedDS).1 ∈ U from h2)
  have h1 : K • (bdAngle (D a) : HS 2) = -(f z) := by
    refine tendsto_nhds_unique ((tendsto_const_nhds (f := (atBot : Filter ℝ))).congr' ?_) (hlim ε hε)
    filter_upwards [eventually_le_atBot s₂] with s hs
    exact (heq s hs).1.symm
  have h2 : Tendsto (fun s => K • (bdAngle (D (β s)) : HS 2)) atBot (𝓝 (K • (bdAngle (D a) : HS 2))) := by
    rw [h1]
    refine (hlim (-ε) hε').congr' ?_
    filter_upwards [eventually_le_atBot s₂] with s hs
    exact (heq s hs).2
  have h3 := ((continuous_const_smul K⁻¹).tendsto _).comp h2
  simp only [Function.comp_def, inv_smul_smul] at h3
  exact tendsto_subtype_rng.2 h3

/-- **The moving label runs over a full turn** (l.2108–2109: the leaves « develop onto the entire geodesic »): from the
other end of the `ε`-leaf over `a` to the photon `E a`, `ε (D (β s) − D a)` increases from `−1` to `0`. -/
theorem Between.turn [T2Space M] (hF : Between A T Z) (hε : ε ^ 2 = 1) (hE : IsPeriodicCover E)
    (hR : ∀ η : ℝ, η ^ 2 = 1 → ReadsEnds A T E D η) (hDc : Continuous D) (hDo : IsOpenMap D) (a : ℝ) :
    ∃ c β, LeafPath A T E ε a c β ∧ StrictMono (fun s => ε * (D (β s) - D a)) ∧
      Tendsto (fun s => ε * (D (β s) - D a)) atTop (𝓝 0) ∧
      Tendsto (fun s => ε * (D (β s) - D a)) atBot (𝓝 (-1)) := by
  have hEc := hE.isCoveringMap.continuous
  obtain ⟨c, β, hP, hβ⟩ := hF.exists_leafPath hε hE a
  have hB := hF.exists_readsBoth hε hEc hR hDo hP hβ
  have hεε : ε * ε = 1 := by rw [← sq]; exact hε
  set f : ℝ → ℝ := fun s => ε * (D (β s) - D a) with hf
  have hfc : Continuous f := continuous_const.mul ((hDc.comp hP.contβ).sub continuous_const)
  have hm : StrictMono f := fun s s' h => by
    have := hF.strictMono hε hDc hP hB h
    simp only [hf, mul_sub]
    simp only at this
    linarith
  have hDf : ∀ s, D (β s) = D a + ε * f s := fun s => by
    simp only [hf]; rw [← mul_assoc, hεε]; ring
  have htop : Tendsto f atTop (𝓝 0) := by
    have : Tendsto (fun s => ε * (D (β s) - D a)) atTop (𝓝 (ε * (D a - D a))) :=
      (((hDc.tendsto a).comp hβ).sub_const _).const_mul _
    rwa [sub_self, mul_zero] at this
  have hno : ∀ s, f s ≠ -1 := fun s h => by
    obtain ⟨n, hn⟩ := exists_int_mul_eq hε (-1)
    refine hF.ne hε hP hB s n ?_
    rw [hDf, h, ← hn]; push_cast; ring
  have hgt : ∀ s, -1 < f s := fun s => by
    by_contra hle
    obtain ⟨s', hs', h1⟩ := ((eventually_ge_atTop s).and
      (htop.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)))).exists
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc hs' hfc.continuousOn
      (show (-1 : ℝ) ∈ Icc (f s) (f s') from ⟨not_lt.1 hle, h1.le⟩)
    exact hno t ht
  have hlt : ∀ s, f s < 0 := fun s => (hm (lt_add_one s)).trans_le (hm.monotone.ge_of_tendsto htop _)
  have hbdd : BddBelow (range f) := ⟨-1, by rintro _ ⟨s, rfl⟩; exact (hgt s).le⟩
  have hbot := tendsto_atBot_ciInf hm.monotone hbdd
  set l := ⨅ s, f s with hl
  have hl0 : l < 0 := (ciInf_le hbdd 0).trans_lt (hlt 0)
  have hl1 : -1 ≤ l := le_ciInf fun s => (hgt s).le
  have h1 : bdAngle (D a + ε * l) = bdAngle (D a) := by
    refine tendsto_nhds_unique ?_ (hF.tendsto_bdAngle hε hEc hDo hP hB)
    have h2 : Continuous fun x : ℝ => bdAngle (D a + ε * x) :=
      rp1ToBdPlus.continuous.comp (RP1.continuous_proj.comp (by fun_prop))
    refine ((h2.tendsto l).comp hbot).congr fun s => ?_
    show bdAngle (D a + ε * f s) = _
    rw [← hDf]
  obtain ⟨n, hn⟩ := bdAngle_eq_bdAngle_iff.1 h1
  obtain ⟨m, hm'⟩ := exists_int_mul_eq hε n
  have h3 : l = m := by
    rw [← hm', ← add_left_cancel hn, ← mul_assoc, hεε, one_mul]
  have h4 : m = -1 := by
    rw [h3] at hl0 hl1
    have h5 : m < (0 : ℤ) := by exact_mod_cast hl0
    have h6 : (-1 : ℤ) ≤ m := by exact_mod_cast hl1
    omega
  refine ⟨c, β, hP, hm, htop, ?_⟩
  rw [h3, h4] at hbot
  simpa using hbot

/-- **`D` is onto.** -/
theorem Between.surjective [T2Space M] (hF : Between A T Z) (hE : IsPeriodicCover E)
    (hR : ∀ η : ℝ, η ^ 2 = 1 → ReadsEnds A T E D η) (hDc : Continuous D) (hDo : IsOpenMap D) : Function.Surjective D := by
  have key : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ a, ∀ r < (1 : ℝ), ∃ a', r < ε * (D a - D a') := fun ε hε a r hr => by
    obtain ⟨c, β, -, -, -, h⟩ := hF.turn hε hE hR hDc hDo a
    obtain ⟨s, hs⟩ := (h.eventually (gt_mem_nhds (show (-1 : ℝ) < -r by linarith))).exists
    exact ⟨β s, by linarith [show ε * (D a - D (β s)) = -(ε * (D (β s) - D a)) by ring]⟩
  -- not bounded, above nor below
  have hun : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ x, ∃ a, ε * D a < x := fun ε hε x => by
    by_contra hcon
    push Not at hcon
    have hb : BddBelow (range fun a => ε * D a) := ⟨x, by rintro _ ⟨a, rfl⟩; exact hcon a⟩
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_csInf_lt (range_nonempty fun a => ε * D a)
      (lt_add_of_pos_right _ (show (0 : ℝ) < 1 / 2 by norm_num))
    obtain ⟨a', ha'⟩ := key ε hε a (1 / 2) (by norm_num)
    have := csInf_le hb ⟨a', rfl⟩
    simp only at ha this
    linarith [mul_sub ε (D a) (D a')]
  intro x
  obtain ⟨u, hu⟩ := hun 1 (one_pow 2) x
  obtain ⟨v, hv⟩ := hun (-1) neg_one_sq (-x)
  exact mem_range_of_exists_le_of_exists_ge hDc ⟨u, by linarith⟩ ⟨v, by linarith⟩

end Turn

/-! ## 2. The hypotheses -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M} {b : Bool}

/-- `A⁻⁻ = A`. -/
theorem neg_neg_eq (A : SingularHSStructure M) : A.neg.neg = A := by
  have h : ∀ e : OpenPartialHomeomorph M (HS 2), SingularHSStructure.negChart (SingularHSStructure.negChart e) = e := fun e =>
    OpenPartialHomeomorph.ext _ _ (fun x => by simp) (fun x => by
      show e.symm (-(-x)) = e.symm x
      rw [neg_neg]) (by rw [SingularHSStructure.negChart_source, SingularHSStructure.negChart_source])
  have h' : A.neg.neg.atlas = A.atlas := by
    show SingularHSStructure.negChart '' (SingularHSStructure.negChart '' A.atlas) = A.atlas
    rw [image_image]
    simp only [h, image_id']
  cases A
  simp only [SingularHSStructure.neg, SingularHSStructure.mk.injEq] at h' ⊢
  exact ⟨trivial, h'⟩

/-- **Near a non-isolated photon of `∂ℍ²₊(Σ)` in the closure of a de Sitter region there is a development of the de Sitter side**, light-like points
allowed: the argument of `GX.DeSitterSide.side_core`, for a photon on no given circle. -/
theorem exists_dev (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions) {z : M} (hzT : z ∈ closure T)
    (hzb : z ∈ PhotonSides.bdPart A true) (hni : ¬ IsIsolatedPt A.photonPart z) : ∃ V ∈ 𝓝 z, ∃ dev, IsSideDev A V dev := by
  rcases LeafEndsNoTachyon.photon_types hT hzT hzb with h | ⟨L, _, C, hC, hp, h | ⟨k, -, hk, hd, -⟩⟩
  · obtain ⟨e, he, hze, -⟩ := h
    exact ⟨_, e.open_source.mem_nhds hze, e, isSideDev_chart he⟩
  · exact absurd (hC.photon_isolated_of_cuspExtreme ⟨true, Or.inr rfl⟩ h) hni
  · refine exists_isSideDev_apex hC ?_ hp (by omega)
    haveI := hA.2.1
    obtain ⟨W, hW, h⟩ := (mem_nhds_subtype _ _ _).1 ((isOpen_discrete ({⟨z, hC.mem_sing⟩} : Set A.sing)).mem_nhds rfl)
    exact ⟨W, hW, fun y hy => congrArg Subtype.val (h (show (⟨y, hy.2⟩ : A.sing) ∈ _ from hy.1))⟩

theorem region_subset (hT : T ∈ A.dsRegions) (hTs : T ∩ A.sing = ∅) : T ⊆ A.regDeSitter := fun p hp =>
  (PhotonSides.dsRegions_subset hT hp).resolve_right fun h =>
    (hTs ▸ (⟨hp, A.singPiece_subset_sing _ h⟩ : p ∈ T ∩ A.sing) : p ∈ (∅ : Set M))

theorem between_core (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions) (hS : Side A T Z) (hTs : T ∩ A.sing = ∅)
    (hiso : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z)
    (hpast : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, ∃ z ∈ frontier T, z ∈ PhotonSides.bdPart A false ∧ PastEnd A ε p z) :
    Between A T Z where
  toSide := hS
  ds := region_subset hT hTs
  sat' ε hε p hp w hw := past_subset hε hT hp hw
  far ε hε p hp := by
    obtain ⟨z, hz, hzb, h⟩ := hpast ε hε p hp
    refine ⟨z, h, by rwa [bdPart_neg], exists_dev hA.neg (T := T) (by rwa [SingularHSStructure.dsRegions_neg])
      (frontier_subset_closure hz) (by rwa [bdPart_neg]) ?_⟩
    rw [photonPart_neg]; exact hiso z hz

/-- **The data on `T`**, for `signed A b`. -/
theorem _root_.GX.DeSitterSide.Hyps.between (h : Hyps A T Z b) (hTs : T ∩ A.sing = ∅)
    (hiso : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z) : Between (signed A b) T Z := by
  haveI := h.compact
  have hA := h.surface
  have hends := fun (ε : ℝ) (hε : ε ^ 2 = 1) p (hp : p ∈ T) =>
    LeafEndsNoTachyon.leaf_ends hA hε h.region h.no_ccc h.btz hp (region_subset h.region hTs hp)
  have hno : ∀ {b' z}, LeafEndsNoTachyon.IsEnd A T b' z → z ∈ frontier T ∧ z ∈ PhotonSides.bdPart A b' := by
    rintro b' z (⟨hz, L, _, C, hC, -⟩ | hz)
    · exact absurd (hTs ▸ (⟨hz, hC.mem_sing⟩ : z ∈ T ∩ A.sing) : z ∈ (∅ : Set M)) (notMem_empty z)
    · exact hz
  cases b
  · refine between_core (A := A.neg) hA.neg (by rw [SingularHSStructure.dsRegions_neg]; exact h.region) h.side hTs
      (by rw [photonPart_neg]; exact hiso) fun ε hε p hp => ?_
    have hε' := neg_sq_eq_one hε
    obtain ⟨⟨z, hz, hE, -⟩, -⟩ := hends (-ε) hε' p hp
    refine ⟨z, (hno hz).1, ?_, ?_⟩
    · rw [← bdPart_neg, neg_neg_eq]; exact (hno hz).2
    · have h1 := isoFutLeafRel_antipodal (A := A) hε'
      rw [neg_neg] at h1
      show ConvergesTo (fun x y => (antipodal A).IsoFutLeafRel ε y x) p z
      rw [h1]; exact hE
  · refine between_core hA h.region h.side hTs hiso fun ε hε p hp => ?_
    obtain ⟨-, z, hz, hE, -⟩ := hends ε hε p hp
    exact ⟨z, (hno hz).1, (hno hz).2, hE⟩

/-! ## 3. The theorem -/

variable {E : ℝ → Z} {D : ℝ → ℝ}

/-- **The hypotheses of the target**: with `T ∩ 𝒮 = ∅` the clause of `GX.DeSitterSide.Hyps` on BTZ-like points is empty. -/
theorem hyps_of [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions) (hTs : T ∩ A.sing = ∅)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hZ : Z ∈ nonisolatedComponents A.photonPart)
    (hadj : (Z ∩ closure T ∩ PhotonSides.bdPart A b).Nonempty) (hcirc : IsCircle Z) : Hyps A T Z b :=
  ⟨inferInstance, hA, hhd, hT, hc, fun x hx => absurd (hTs ▸ hx : x ∈ (∅ : Set M)) (notMem_empty x), hZ, hadj, hcirc⟩

/-- **The leaf over `a`** (l.2107–2109), light-like points allowed on the two circles. `(E, D)` a de Sitter-side pair of `T`, `Z`, `b`; `T` without singular
point, no isolated photon in `frontier T`; `ε = ±1`, `a : ℝ`. There is a curve `c` that runs over a whole `ε`-leaf in `T`, to the future, the end of sign `b` of
which is `E a`, and a continuous `β` such that the `(−ε)`-leaf of `c s` has its end of sign `b` at `E (β s)`; and `s ↦ D (β s)` runs injectively over a full
turn: over `]D a, D a + 1[` if `ε = turnSign b`, over `]D a − 1, D a[` otherwise. -/
theorem leaf_turn (h : Hyps A T Z b) (hTs : T ∩ A.sing = ∅) (hiso : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z)
    (hP : IsSidePair A T Z b E D) {ε : ℝ} (hε : ε ^ 2 = 1) (a : ℝ) :
    ∃ (c : ℝ → M) (β : ℝ → ℝ), Continuous c ∧ (∀ s s', A.IsoFutLeafRel ε (c s) (c s') ↔ s ≤ s') ∧
      (∀ s, range c = A.isoFolLeaf ε (c s)) ∧ range c ⊆ T ∧ Continuous β ∧
      (∀ s, EndsAt A b ε (c s) (E a)) ∧ (∀ s, EndsAt A b (-ε) (c s) (E (β s))) ∧
      Function.Injective (fun s => D (β s)) ∧ range (fun s => ε * turnSign b * (D (β s) - D a)) = Ioo 0 1 := by
  haveI := h.surface.1.t2Space
  have hF := h.between hTs hiso
  have hE := hP.cover
  have hDc := hP.cont
  have hDo : IsOpenMap D := (hP.isLocalHomeomorph h).isOpenMap
  -- the range, from the limits
  have hrange : ∀ {f : ℝ → ℝ}, Continuous f → StrictMono f → Tendsto f atTop (𝓝 0) → Tendsto f atBot (𝓝 (-1)) →
      range f = Ioo (-1) 0 := fun {f} hf hm h1 h2 => by
    apply Subset.antisymm
    · rintro _ ⟨s, rfl⟩
      exact ⟨(hm.monotone.le_of_tendsto h2 _).trans_lt (hm (sub_one_lt s)),
        (hm (lt_add_one s)).trans_le (hm.monotone.ge_of_tendsto h1 _)⟩
    · rintro x ⟨hx1, hx2⟩
      obtain ⟨u, hu⟩ := (h2.eventually (gt_mem_nhds hx1)).exists
      obtain ⟨v, hv⟩ := (h1.eventually (lt_mem_nhds hx2)).exists
      exact mem_range_of_exists_le_of_exists_ge hf ⟨u, hu.le⟩ ⟨v, hv.le⟩
  have hinj : ∀ {η : ℝ} {β : ℝ → ℝ}, StrictMono (fun s => η * (D (β s) - D a)) → Function.Injective fun s => D (β s) :=
    fun hm s s' h => hm.injective (by simp only at h ⊢; rw [h])
  have hrange' : ∀ {η : ℝ} {β : ℝ → ℝ}, range (fun s => η * (D (β s) - D a)) = Ioo (-1) 0 →
      range (fun s => -η * (D (β s) - D a)) = Ioo 0 1 := fun {η β} h => by
    have : (fun s => -η * (D (β s) - D a)) = Neg.neg ∘ fun s => η * (D (β s) - D a) :=
      funext fun s => by simp
    rw [this, range_comp, h, image_neg_eq_neg, neg_Ioo, neg_zero, neg_neg]
  -- the curve, whatever the sign
  have core : ∃ (c : ℝ → M) (β : ℝ → ℝ), Continuous c ∧ (∀ s s', A.IsoFutLeafRel ε (c s) (c s') ↔ s ≤ s') ∧
      (∀ s w, A.IsoFutLeafRel ε (c s) w ∨ A.IsoFutLeafRel ε w (c s) → ∃ s', c s' = w) ∧ (∀ s, c s ∈ T) ∧ Continuous β ∧
      (∀ s, EndsAt A b ε (c s) (E a)) ∧ (∀ s, EndsAt A b (-ε) (c s) (E (β s))) ∧
      Function.Injective (fun s => D (β s)) ∧
      range (fun s => ε * turnSign b * (D (β s) - D a)) = Ioo 0 1 := by
    cases b
    · have hε' := neg_sq_eq_one hε
      obtain ⟨c, β, hL, hm, h1, h2⟩ := hF.turn hε' hE hP.reads hDc hDo a
      have hrel : ∀ p p', A.neg.IsoFutLeafRel (-ε) p p' ↔ A.IsoFutLeafRel ε p' p := fun p p' =>
        isoFutLeafRel_antipodal_iff hε
      have hpe : ∀ (η : ℝ), η ^ 2 = 1 → ∀ p z, EndsAt A false η p z ↔ FutureEnd A.neg (-η) p z := fun η hη p z => by
        show PastEnd A η p z ↔ _
        rw [LeafSink.pastEnd_eq hη]; rfl
      refine ⟨fun s => c (-s), fun s => β (-s), hL.cont.comp continuous_neg, fun s s' => ?_, fun s w hw => ?_,
        fun s => hL.mem _, hL.contβ.comp continuous_neg, fun s => (hpe ε hε _ _).2 (hL.fixed _),
        fun s => (hpe (-ε) hε' _ _).2 (hL.moving _), (hinj hm).comp neg_injective, ?_⟩
      · rw [← hrel]; exact (hL.rel _ _).trans neg_le_neg_iff
      · obtain ⟨s', hs'⟩ := hL.onto (-s) w (hw.symm.imp (hrel _ _).2 (hrel _ _).2)
        exact ⟨-s', by simpa using hs'⟩
      · have h3 := hrange' (hrange (continuous_const.mul ((hDc.comp hL.contβ).sub continuous_const)) hm h1 h2)
        rw [← h3, neg_neg]
        show range ((fun s => ε * 1 * (D (β s) - D a)) ∘ Neg.neg) = _
        rw [neg_surjective.range_comp, mul_one]
    · obtain ⟨c, β, hL, hm, h1, h2⟩ := hF.turn hε hE hP.reads hDc hDo a
      refine ⟨c, β, hL.cont, hL.rel, hL.onto, hL.mem, hL.contβ, hL.fixed, hL.moving, hinj hm, ?_⟩
      show range (fun s => ε * -1 * (D (β s) - D a)) = _
      rw [mul_neg_one]
      exact hrange' (hrange (continuous_const.mul ((hDc.comp hL.contβ).sub continuous_const)) hm h1 h2)
  obtain ⟨c, β, h1, h2, h3, h4, h5⟩ := core
  refine ⟨c, β, h1, h2, fun s => ?_, range_subset_iff.2 h4, h5⟩
  have hsd := region_subset h.region hTs (h4 s)
  have hself := SingularHSStructure.mem_isoFolLeaf_self (ε := ε) hsd
  apply Subset.antisymm
  · rintro _ ⟨s', rfl⟩
    rcases le_total s s' with h | h
    · exact ((h2 s s').2 h).isoLeafRel
    · exact SingularHSStructure.isoLeafRel_symm hε ((h2 s' s).2 h).isoLeafRel
  · intro w hw
    exact h3 s w (SingularHSStructure.isoFutLeafRel_total hε hself hw)

/-- **`D` is onto**, from the structure of the hypotheses. -/
theorem _root_.GX.DeSitterSide.IsSidePair.surjective (hP : IsSidePair A T Z b E D) (h : Hyps A T Z b) (hTs : T ∩ A.sing = ∅)
    (hiso : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z) : Function.Surjective D := by
  haveI := h.surface.1.t2Space
  exact (h.between hTs hiso).surjective hP.cover hP.reads hP.cont (hP.isLocalHomeomorph h).isOpenMap

/-- **The theorem** (T-bbs-ds-side-full-turn). `Σ` a compact singular HS-surface, no photon of degree `≥ 4`; `T` a de Sitter region without
singular point that contains no closed causal curve, with no isolated photon in its frontier; `Z` a component of the non-isolated photons, homeomorphic to the circle, with a
point of sign `b` in `closure T`. For **every** de Sitter-side pair `(E, D)` of `T`, `Z`, `b`, `D` is onto; and such a pair exists. The points of `Z`, and the photons
at the other ends of the leaves of `T`, may be singular. -/
theorem full_turn [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions) (hTs : T ∩ A.sing = ∅)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hiso : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z)
    (hZ : Z ∈ nonisolatedComponents A.photonPart) (hadj : (Z ∩ closure T ∩ PhotonSides.bdPart A b).Nonempty) (hcirc : IsCircle Z) :
    (∃ E D, IsSidePair A T Z b E D) ∧ ∀ E D, IsSidePair A T Z b E D → Function.Surjective D := by
  have h := hyps_of hA hhd hT hTs hc hZ hadj hcirc
  exact ⟨exists_isSidePair h, fun E D hP => hP.surjective h hTs hiso⟩

/-- **The structure on `Z` from the de Sitter side is not of degree `0`**, and every lifted holonomy `f ∈ G̃` of it satisfies `f x > x` for all
`x ∈ ℝP̃¹`. -/
theorem holonomy_of_side (h : Hyps A T Z b) (hTs : T ∩ A.sing = ∅) (hiso : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z) :
    letI := sideChartedSpace h
    ¬ AnnulusFullTurn.IsDegreeZero Z ∧ ∀ f : GTilde, HasLiftedHolonomy Z f → ∀ x, x < f x := by
  letI := sideChartedSpace h
  haveI := side_hasGroupoid h
  obtain ⟨E, D, hP⟩ := exists_isSidePair h
  have h0 : ¬ AnnulusFullTurn.IsDegreeZero Z := fun h' => (hP.isDegreeZero_iff h).1 h' (hP.surjective h hTs hiso)
  exact ⟨h0, fun f hf => (AnnulusFullTurn.not_isDegreeZero h0 hf).1⟩

/-- **One element for both foliations at every point of `T`**, not only near `Z`: for `p ∈ T` and a chart `e` at `p` there are parameters `a`, `a'` of the ends of its two
half-leaves of sign `b`, and one `G ∈ SO₀(1,2)` that reads the ends of the `ε`-leaves near `p` from `D` near `a`, and those of the `(−ε)`-leaves from `D` near `a'`. Charts, `ε` and
half-leaves are those of `signed A b`: for `b = false`, the antipodal structure, the two foliations of `A` are exchanged (`GX.DeSitterSide.endsAt_iff_signed`). -/
theorem exists_one_element (h : Hyps A T Z b) (hTs : T ∩ A.sing = ∅) (hiso : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z)
    (hP : IsSidePair A T Z b E D) {ε : ℝ} (hε : ε ^ 2 = 1) {p : M} (hp : p ∈ T) {e : OpenPartialHomeomorph M (HS 2)}
    (he : e ∈ (signed A b).atlas) (hpe : p ∈ e.source) :
    ∃ (a a' : ℝ) (G : Causal.Flat.lorentz 2), FutureEnd (signed A b) ε p (E a) ∧ FutureEnd (signed A b) (-ε) p (E a') ∧
      Reads (signed A b) T (fun a => (E a : M)) D ε e p a G ∧ Reads (signed A b) T (fun a => (E a : M)) D (-ε) e p a' G := by
  haveI := h.surface.1.t2Space
  have hF := h.between hTs hiso
  obtain ⟨Ψ, h1, h2⟩ := hF.prodT ε hε
  obtain ⟨a, ha⟩ := hP.cover.surjective (Ψ ⟨p, hp⟩).1
  obtain ⟨c, β, hL, hβ⟩ := hF.exists_leafPath hε hP.cover a
  obtain ⟨s, rfl⟩ : ∃ s, c s = p := by
    have h3 : (Ψ ⟨c 0, hL.mem 0⟩).1 = (Ψ ⟨p, hp⟩).1 := by
      rw [← ha]; exact Subtype.ext (futureEnd_unique (h1 _) (hL.fixed 0))
    refine hL.onto 0 p ?_
    rcases le_total (Ψ ⟨c 0, hL.mem 0⟩).2 (Ψ ⟨p, hp⟩).2 with h4 | h4
    · exact Or.inl ((h2 ⟨c 0, hL.mem 0⟩ ⟨p, hp⟩).2 ⟨h3, h4⟩)
    · exact Or.inr ((h2 ⟨p, hp⟩ ⟨c 0, hL.mem 0⟩).2 ⟨h3.symm, h4⟩)
  obtain ⟨G, hG⟩ := hF.exists_readsBoth hε hP.cover.isCoveringMap.continuous hP.reads (hP.isLocalHomeomorph h).isOpenMap hL hβ s e he hpe
  exact ⟨a, β s, G, hL.fixed s, hL.moving s, hG.1, hG.2⟩

end Main

/-! ## 4. Instances: the suspension of a light-like circle of degree `2` -/

section Instances

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- The suspension of a circle at a light-like point has at most one de Sitter region. -/
theorem region_unique (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) {T T' : Set (BiSusp L)}
    (hT : T ∈ Δ.suspStructure.dsRegions) (hT' : T' ∈ Δ.suspStructure.dsRegions) : T = T' := by
  have hds : Δ.suspStructure.dsPart = Δ.suspStructure.regDeSitter := by
    refine union_eq_left.2 fun x hx => ?_
    exfalso
    have hxP : x ∈ Δ.suspStructure.photonPart := by
      have hxs := Δ.suspStructure.singPiece_subset_sing _ hx
      rw [(LeafEndsNoTachyon.susp_basic Δ).2.2.2] at hxs
      rcases hxs with rfl | rfl
      · exact Δ.isApexLink_north.mem_photonPart_iff_minkQ.2 hp
      · refine Δ.isApexLink_south.mem_photonPart_iff_minkQ.2 ?_
        rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, Causal.Flat.minkQ_neg]; exact hp
    exact hxP (Or.inr (Or.inr hx))
  have hpre : IsPreconnected Δ.suspStructure.dsPart := hds ▸ isPreconnected_regDeSitter_susp Δ hp
  obtain ⟨x, hx, rfl⟩ := hT
  obtain ⟨y, hy, rfl⟩ := hT'
  rw [hpre.connectedComponentIn hx, hpre.connectedComponentIn hy]

/-- **Instances, both signs `b`, with a light-like point on each of the two circles**: for the types `.lightlike b c 2`, both `c`, and `.trivialHolonomy 2`, a circle of that
type at a point of `∂ℍ²±`, sign `b`, whose suspension satisfies all the hypotheses of `full_turn`, with the apex `p̄` on `Z`; the other apex `−p̄`, also singular, is on the other side of `T`: for both `ε`
an `ε`-leaf of `T` has its other end there. So every `D` is onto. -/
theorem instance_lightlike (b : Bool) (t : LinkType) (ht : (∃ c, t = .lightlike b c 2) ∨ t = .trivialHolonomy 2) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType t ∧ C.linkType.degree = 2 ∧
      ∃ T Z : Set (BiSusp L), CompactSpace (BiSusp L) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
        (∀ x ∈ Δ.suspStructure.sing, x ∈ Δ.suspStructure.photonPart → ¬ Δ.suspStructure.HasHighDegreeAt x) ∧
        T ∈ Δ.suspStructure.dsRegions ∧ T ∩ Δ.suspStructure.sing = ∅ ∧
        (¬ ∃ γ : ℝ → BiSusp L, Δ.suspStructure.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
        (∀ z ∈ frontier T, ¬ IsIsolatedPt Δ.suspStructure.photonPart z) ∧
        Z ∈ nonisolatedComponents Δ.suspStructure.photonPart ∧
        (Z ∩ closure T ∩ PhotonSides.bdPart Δ.suspStructure b).Nonempty ∧ IsCircle Z ∧
        @BiSusp.north L C.nonempty ∈ Z ∩ Δ.suspStructure.sing ∧
        (@BiSusp.south L C.nonempty ∈ frontier T ∩ Δ.suspStructure.sing ∧
          ∀ ε : ℝ, ε ^ 2 = 1 → ∃ p ∈ T, EndsAt Δ.suspStructure (!b) ε p (@BiSusp.south L C.nonempty)) ∧
        (∃ E D, IsSidePair Δ.suspStructure T Z b E D) ∧ ∀ E D, IsSidePair Δ.suspStructure T Z b E D → Function.Surjective D := by
  obtain ⟨L, _, C, Δ, hC, hdeg, T, Z, hH, ⟨hNZ, hNs⟩, -⟩ := DeSitterSide.instance_singular_photon b t ht
  haveI := C.nonempty
  haveI := hH.compact
  have hA := hH.surface
  haveI := hA.1.t2Space
  set A := Δ.suspStructure with hAdef
  have hsing : A.sing = {BiSusp.north L, BiSusp.south L} := (LeafEndsNoTachyon.susp_basic Δ).2.2.2
  have hNP : BiSusp.north L ∈ A.photonPart := by
    obtain ⟨x, hx, hZ⟩ := RegionGraph.component_of_mem_nonisolatedComponents hH.component
    exact connectedComponentIn_subset _ _ (hZ ▸ hNZ)
  have hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := Δ.isApexLink_north.mem_photonPart_iff_minkQ.1 hNP
  have hSP : BiSusp.south L ∈ A.photonPart := by
    refine Δ.isApexLink_south.mem_photonPart_iff_minkQ.2 ?_
    rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, Causal.Flat.minkQ_neg]; exact hp
  have hSs := Δ.isApexLink_south.mem_sing
  have hsP : ∀ x ∈ A.sing, x ∈ A.photonPart := fun x hx => by
    rw [hsing] at hx
    rcases hx with rfl | rfl
    · exact hNP
    · exact hSP
  have hTs : T ∩ A.sing = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    exact hsP x hx.2 (Or.inr (PhotonSides.dsRegions_subset hH.region hx.1))
  have hdeg' : C.antipode.linkType.degree = 2 := by
    rw [GammaLinkCircle.linkType_antipode, LinkType.degree_antipode, hdeg]
  have hni : ∀ x ∈ A.photonPart, ¬ IsIsolatedPt A.photonPart x := by
    intro x hx hi
    have hnh : ¬ A.HasHighDegreeAt x := fun h => by
      obtain ⟨L', _, C', hC', h'⟩ := id h
      exact hH.degrees x hC'.mem_sing hx h
    obtain ⟨hs, b', -, h⟩ := PhotonSides.isolated_photon_sides hA hx hnh hi
    have key : ∀ (C' : GammaLinkCircle L), A.IsApexLink x C' → C'.linkType.degree = 2 → False := fun C' hC' hd => by
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [GammaLinkCircle.hasType_iff.1 (h L C' hC')] at hd <;> simp [LinkType.degree] at hd
    rw [hsing] at hs
    rcases hs with rfl | rfl
    · exact key C Δ.isApexLink_north hdeg
    · exact key C.antipode Δ.isApexLink_south hdeg'
  have hiso : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z := fun z _ hi => hni z hi.mem hi
  -- the other apex
  set Z' := connectedComponentIn (A.photonPart \ isolatedPts A.photonPart) (BiSusp.south L) with hZ'
  have hSmem : BiSusp.south L ∈ A.photonPart \ isolatedPts A.photonPart := ⟨hSP, fun h => hni _ hSP h.2⟩
  have hZ'c : Z' ∈ nonisolatedComponents A.photonPart := ⟨_, hSmem, rfl⟩
  have hSZ' : BiSusp.south L ∈ Z' := mem_connectedComponentIn hSmem
  obtain ⟨b₁, T₁, H₁, hS₁⟩ := PhotonSides.component_sides hA hH.degrees hZ'c
  obtain rfl : T₁ = T := region_unique Δ hp hS₁.mem_ds hH.region
  have hScl := hS₁.closure_ds hSZ'
  have hSb : BiSusp.south L ∈ PhotonSides.bdPart A (!b) := by
    refine Or.inr ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, ?_⟩
    have hN := Δ.isApexLink_north
    have h1 := (hH.photon.2 hNZ).resolve_left fun h => A.regPiece_subset_compl_sing _ h hNs
    obtain ⟨L', _, C', hC', hp'⟩ := h1
    have h2 : C.pt ∈ HS.piece 2 (bdPiece b) :=
      HS.mem_piece_iff_region.2 ((hC'.region_eq_all hN).trans (HS.region_eq_of_mem hp'))
    rw [GammaLinkCircle.antipode_pt]
    cases b
    · exact neg_mem_bdPlus_iff'.2 h2
    · exact HS.neg_mem_bdMinus_iff.2 h2
  have hR := regionOver_of_adjacent hA hH.degrees hH.region hH.no_ccc hH.btz hZ'c ⟨_, ⟨hSZ', hScl⟩, hSb⟩
  refine ⟨L, inferInstance, C, Δ, hC, hdeg, T₁, Z, hH.compact, hA, hH.degrees, hH.region, hTs, hH.no_ccc, hiso, hH.component, hH.adjacent,
    hH.circle, ⟨hNZ, hNs⟩, ⟨⟨mem_frontier hH.region hScl hSP, hSs⟩, fun ε hε => ?_⟩, ?_⟩
  · obtain ⟨p, hpT, hpd, -, h⟩ := hR.leaves ε hε _ hSZ'
    refine ⟨p, hpT, ?_⟩
    have : p ∈ {q | EndsAt A (!b) ε q (BiSusp.south L)} := by
      rw [h]; exact SingularHSStructure.mem_isoFolLeaf_self hpd
    exact this
  · exact full_turn hA hH.degrees hH.region hTs hH.no_ccc hiso hH.component hH.adjacent hH.circle

end Instances

/-! ## 5. The hypothesis on the isolated photons is used -/

section Isolated

/-- An injective continuous image, through a periodic covering, of a circle in a Hausdorff space is a circle, with the corresponding periodic covering. -/
theorem exists_cover_range {L X : Type*} [TopologicalSpace L] [TopologicalSpace X] [T2Space X] (hL : IsCircle L) {E : ℝ → L}
    (hE : IsPeriodicCover E) {g : ℝ → X} (hg : Continuous g) (h : ∀ s t, g s = g t ↔ E s = E t) :
    ∃ F : ℝ → range g, IsPeriodicCover F ∧ ∀ s, (F s : X) = g s := by
  obtain ⟨φ⟩ := hL
  haveI : CompactSpace L := φ.symm.compactSpace
  have hq : Topology.IsQuotientMap E := hE.isCoveringMap.isQuotientMap hE.surjective
  set k : L → X := fun x => g (hE.surjective x).choose with hk
  have hkE : ∀ s, k (E s) = g s := fun s => (h _ _).2 (hE.surjective (E s)).choose_spec
  have hkc : Continuous k := hq.continuous_iff.2 (by convert hg using 1; exact funext hkE)
  have hki : Function.Injective k := by
    intro x y hxy
    obtain ⟨s, rfl⟩ := hE.surjective x
    obtain ⟨t, rfl⟩ := hE.surjective y
    rw [hkE, hkE] at hxy
    exact (h s t).1 hxy
  have hr : range k = range g := by
    rw [← hE.surjective.range_comp k]; exact congrArg range (funext hkE)
  let ψ : L ≃ₜ range g := (hkc.isClosedEmbedding hki).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  exact ⟨ψ ∘ E, ⟨hE.isCoveringMap.homeomorph_comp _, ψ.surjective.comp hE.surjective, fun s => congrArg ψ (hE.add_one s),
    fun s t h' => hE.fiber s t (ψ.injective h')⟩, hkE⟩

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **The non-isolated photons of the suspension of an extreme BTZ-like circle** are one graph `s ↦ [E s, τ s]` over the circle. -/
theorem extreme_photons (Δ : C.DevData) {b : Bool} (hC : C.HasType (.extremeBTZ b)) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ (∀ s, τ s ∈ Ioo 0 Real.pi) ∧
      (∀ s t, conePt Δ s (τ s) = conePt Δ t (τ t) ↔ Δ.E s = Δ.E t) ∧
      Δ.suspStructure.photonPart \ isolatedPts Δ.suspStructure.photonPart = range fun s => conePt Δ s (τ s) := by
  haveI := C.nonempty
  set A := Δ.suspStructure with hAdef
  have hce : LinkType.IsCuspExtreme (.extremeBTZ b) := ⟨b, Or.inr rfl⟩
  have hp := (GammaLinkCircle.cuspExtreme_data hce hC).1
  have hNi : IsIsolatedPt A.photonPart (BiSusp.north L) := Δ.isApexLink_north.photon_isolated_of_cuspExtreme hce hC
  have hSi : IsIsolatedPt A.photonPart (BiSusp.south L) :=
    Δ.isApexLink_south.photon_isolated_of_cuspExtreme hce.antipode hC.antipode
  -- the photons that are not isolated
  have hB := PhotonSides.photonB_pos_of_extremeBTZ Δ hC
  set τ : ℝ → ℝ := fun s => AnnulusFullTurn.acot (-Δ.photonQ s / (2 * Δ.photonB s)) with hτ
  have hτm : ∀ s, τ s ∈ Ioo 0 Real.pi := fun s => AnnulusFullTurn.acot_mem _
  have hτc : Continuous τ := by
    refine continuous_const.sub (Real.continuous_arctan.comp ?_)
    exact Δ.continuous_photonQ.neg.div (continuous_const.mul Δ.continuous_photonB) fun s => by have := hB s; positivity
  set g : ℝ → BiSusp L := fun s => conePt Δ s (τ s) with hg
  have hgc : Continuous g := continuous_conePt Δ continuous_id hτc
  have hgE : ∀ s t, g s = g t ↔ Δ.E s = Δ.E t := fun s t => by
    constructor
    · intro h
      exact (BiSusp.eq_of_mk_eq_mk_of_pos (by rw [coe_proj (hτm s).1 (hτm s).2]; exact (hτm s).1)
        (by rw [coe_proj (hτm s).1 (hτm s).2]; exact (hτm s).2) (show conePt Δ s (τ s) = conePt Δ t (τ t) from h)).1
    · intro h
      obtain ⟨n, rfl⟩ := Δ.periodic.fiber s t h
      simp only [hg, conePt, hτ]
      rw [Δ.photonB_add_int, Δ.photonQ_add_int, h]
  have hph : ∀ s t, t ∈ Ioo 0 Real.pi → (conePt Δ s t ∈ A.photonPart ↔ t = τ s) := fun s t ht => by
    have e := coe_proj ht.1 ht.2
    rw [conePt, Δ.mem_photonPart_iff hp s _ (by rw [e]; exact ht.1) (by rw [e]; exact ht.2), e, ← AnnulusFullTurn.eq_acot_iff ht]
    have := hB s
    constructor
    · intro h; field_simp; linarith
    · intro h; field_simp at h; linarith
  have hgs : ∀ s, g s ∉ A.sing := fun s => conePt_notMem_poles Δ s (hτm s).1 (hτm s).2
  have hgP : ∀ s, g s ∈ A.photonPart := fun s => (hph s _ (hτm s)).2 rfl
  have hset : A.photonPart \ isolatedPts A.photonPart = range g := by
    ext x
    constructor
    · rintro ⟨hx, hxi⟩
      obtain ⟨s, t, hts, rfl⟩ := Δ.exists_eq_mk x
      have hcp : BiSusp.mk (Δ.E s) t = conePt Δ s t := by rw [conePt, projIcc_val]
      have h0 : 0 < (t : ℝ) := t.2.1.lt_of_ne fun h => hxi ⟨hx, by
        rw [BiSusp.eq_north_of_ht (hts.symm.trans h.symm)]; exact hNi⟩
      have hπ : (t : ℝ) < Real.pi := t.2.2.lt_of_ne fun h => hxi ⟨hx, by
        rw [BiSusp.eq_south_of_ht (hts.symm.trans h)]; exact hSi⟩
      rw [hcp] at hx ⊢
      exact ⟨s, by simp only [hg]; rw [← (hph s t ⟨h0, hπ⟩).1 hx]⟩
    · rintro ⟨s, rfl⟩
      exact ⟨hgP s, fun h => (A.hasRealLineChart_photonPart (hgs s) (hgP s)).nonisolated h.2⟩
  exact ⟨τ, hτc, hτm, hgE, hset⟩

/-- **A pair that is not onto**, for the circle of these photons: the developed photon is on an arc from `p` to `−p`, so it is never `−p`. -/
theorem extreme_pair (Δ : C.DevData) {b₁ : Bool} (hC : C.HasType (.extremeBTZ (!b₁))) {τ : ℝ → ℝ} (hτc : Continuous τ)
    (hτm : ∀ s, τ s ∈ Ioo 0 Real.pi) (hgE : ∀ s t, conePt Δ s (τ s) = conePt Δ t (τ t) ↔ Δ.E s = Δ.E t) {T : Set (BiSusp L)}
    (hh : Hyps Δ.suspStructure T (range fun s => conePt Δ s (τ s)) b₁)
    (hpb : -C.pt ∈ HS.piece 2 (bdPiece b₁)) :
    ∃ E D, IsSidePair Δ.suspStructure T (range fun s => conePt Δ s (τ s)) b₁ E D ∧ ¬ Function.Surjective D := by
  haveI := C.nonempty
  haveI := hh.surface.1.t2Space
  have hp := (GammaLinkCircle.cuspExtreme_data ⟨!b₁, Or.inr rfl⟩ hC).1
  have hB := PhotonSides.photonB_pos_of_extremeBTZ Δ hC
  set A := Δ.suspStructure with hAdef
  set g : ℝ → BiSusp L := fun s => conePt Δ s (τ s) with hg
  have hgc : Continuous g := continuous_conePt Δ continuous_id hτc
  have hgs : ∀ s, g s ∉ A.sing := fun s => conePt_notMem_poles Δ s (hτm s).1 (hτm s).2
  have hns : ∀ z ∈ range g, z ∉ A.sing := by rintro _ ⟨s, rfl⟩; exact hgs s
  -- the developed photons
  set γ : ℝ → HS 2 := fun s => arcPt C.pt (Δ.vlift s) (τ s) with hγ
  have hγc : Continuous γ := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    have hv : Continuous fun s => arcVec C.pt (Δ.vlift s) (τ s) :=
      ((Real.continuous_cos.comp hτc).smul continuous_const).add ((Real.continuous_sin.comp hτc).smul Δ.continuous_vlift)
    exact ContinuousAt.comp (f := fun s => arcVec C.pt (Δ.vlift s) (τ s)) (g := rayNormalize C.pt)
      (continuousAt_rayNormalize _ (arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne s) (τ s))) hv.continuousAt
  have hγb : ∀ s, γ s ∈ HS.piece 2 (bdPiece b₁) := fun s => by
    have h := (hh.photon.2 (mem_range_self s)).resolve_right fun h => hgs s (A.singPiece_subset_sing _ h)
    exact (mem_regPiece_conePt (φ := OpenPartialHomeomorph.refl _) Δ.suspStructure.isIso_refl (hτm s).1 (hτm s).2 trivial).1 h
  have hγp : ∀ s, γ s ≠ -C.pt := fun s h => by
    have hv := arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne s) (τ s)
    have h1 : Causal.Flat.minkB (C.pt : 𝕄) (γ s : 𝕄) = 0 := by
      rw [h, coe_neg_sphere, Causal.Flat.minkB_neg_right, ← Causal.Flat.minkQ_eq_minkB, hp, neg_zero]
    simp only [hγ] at h1
    rw [arcPt, coe_rayNormalize _ hv, Causal.Flat.minkB_smul_right, arcVec, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right,
      Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB, hp, mul_zero, zero_add] at h1
    have h2 := Real.sin_pos_of_pos_of_lt_pi (hτm s).1 (hτm s).2
    have h3 : 0 < ‖arcVec C.pt (Δ.vlift s) (τ s)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
    exact (mul_pos h3 (mul_pos h2 (hB s))).ne' h1
  let sg : HS 2 → HS 2 := fun σ => cond b₁ σ (-σ)
  have hsgc : Continuous sg := by cases b₁ <;> [exact continuous_neg; exact continuous_id]
  have hsgi : Function.Injective sg := by cases b₁ <;> [exact neg_injective; exact Function.injective_id]
  have hsgb : ∀ σ ∈ HS.piece 2 (bdPiece b₁), sg σ ∈ HS.piece 2 .bdPlus := fun σ hσ => by
    cases b₁
    · exact neg_mem_bdPlus_iff'.2 hσ
    · exact hσ
  let δ : C(ℝ, RP1) := ⟨fun s => rp1ToBdPlus.symm ⟨sg (γ s), hsgb _ (hγb s)⟩,
    rp1ToBdPlus.symm.continuous.comp ((hsgc.comp hγc).subtype_mk _)⟩
  obtain ⟨D₀, hD₀⟩ := RP1.proj_surjective (δ 0)
  obtain ⟨D, ⟨-, hD⟩, -⟩ := RP1.isCoveringMap_proj.existsUnique_continuousMap_lifts δ 0 D₀ hD₀
  have hDv : ∀ s, (bdAngle (D s) : HS 2) = sg (γ s) := fun s => by
    rw [bdAngle, show RP1.proj (D s) = δ s from congrFun hD s]
    show ((rp1ToBdPlus (rp1ToBdPlus.symm _) : HS.piece 2 .bdPlus) : HS 2) = _
    rw [Homeomorph.apply_symm_apply]
  obtain ⟨F, hF, hFv⟩ := exists_cover_range C.isCircle Δ.periodic hgc hgE
  have hpair : IsSidePair A T (range g) b₁ F D := by
    refine (isSidePair_iff_one hh (one_pow 2)).2 ⟨hF, D.continuous, ?_⟩
    refine (readsEnds_iff_bdDev hh hns hF.isCoveringMap.continuous (one_pow 2)).2 ?_
    have key : ∀ e ∈ A.atlas, ∀ a, g a ∈ e.source → ∃ G : Causal.Flat.lorentz 2, ∀ᶠ a' in 𝓝 a, e (g a') = G • γ a' := by
      intro e he a hae
      obtain ⟨G, hG⟩ := Δ.eventually_chart_lift' (X := ℝ) he (ŝ := id) continuous_id
        (τ := fun s => projIcc 0 Real.pi Real.pi_pos.le (τ s)) (x₀ := a)
        (by rw [coe_proj (hτm a).1 (hτm a).2]; exact (hτm a).1) (by rw [coe_proj (hτm a).1 (hτm a).2]; exact (hτm a).2) hae
      refine ⟨G, hG.mono fun a' h => ?_⟩
      rw [coe_proj (hτm a').1 (hτm a').2] at h
      exact h
    cases b₁
    · rintro _ ⟨e, he, rfl⟩ a hae
      replace hae : g a ∈ e.source := by
        rw [← hFv]; rwa [SingularHSStructure.negChart_source] at hae
      obtain ⟨G, hG⟩ := key e he a hae
      refine ⟨G, hG.mono fun a' h => ?_⟩
      show -(e (F a')) = _
      rw [hFv, h, hDv, ← hs_smul_neg]; rfl
    · intro e he a hae
      obtain ⟨G, hG⟩ := key e he a (by rw [← hFv]; exact hae)
      refine ⟨G, hG.mono fun a' h => ?_⟩
      show e (F a') = _
      rw [hFv, h, hDv]; rfl
  have hnot : ¬ Function.Surjective D := fun hsj => by
    obtain ⟨x, hx⟩ := RP1.proj_surjective (rp1ToBdPlus.symm ⟨sg (-C.pt), hsgb _ hpb⟩)
    obtain ⟨s, rfl⟩ := hsj x
    refine hγp s (hsgi ?_)
    rw [← hDv, bdAngle, hx, Homeomorph.apply_symm_apply]
  exact ⟨F, D, hpair, hnot⟩

/-- **The hypothesis « no isolated photon in `frontier T` » is used.** For both signs `b`: the suspension of an extreme BTZ-like circle of sign `!b`, `T` its
de Sitter region, `Z` its circle of photons, of sign `b`, all regular. All the other hypotheses of `full_turn` hold; the apex `p̄` is an isolated photon in `frontier T`; there
are de Sitter-side pairs, and none is onto. -/
theorem isolated_needed (b : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType (.extremeBTZ (!b)) ∧
      ∃ T Z : Set (BiSusp L), Hyps Δ.suspStructure T Z b ∧ T ∩ Δ.suspStructure.sing = ∅ ∧
        @BiSusp.north L C.nonempty ∈ frontier T ∧ IsIsolatedPt Δ.suspStructure.photonPart (@BiSusp.north L C.nonempty) ∧
        (∀ z ∈ Z, z ∉ Δ.suspStructure.sing) ∧
        (∃ E D, IsSidePair Δ.suspStructure T Z b E D) ∧ ∀ E D, IsSidePair Δ.suspStructure T Z b E D → ¬ Function.Surjective D := by
  obtain ⟨L, _, C, Δ, hC, -, hH, hinst⟩ := LeafEndsNoTachyon.instances (!b) (.extremeBTZ (!b)) (Or.inr (Or.inl rfl))
  haveI := C.nonempty
  haveI := hH.compact
  have hA := hH.surface
  haveI := hA.1.t2Space
  set A := Δ.suspStructure with hAdef
  have hsing : A.sing = {BiSusp.north L, BiSusp.south L} := (LeafEndsNoTachyon.susp_basic Δ).2.2.2
  have hce : LinkType.IsCuspExtreme (.extremeBTZ (!b)) := ⟨!b, Or.inr rfl⟩
  have hp := (GammaLinkCircle.cuspExtreme_data hce hC).1
  have hN := Δ.isApexLink_north
  have hS := Δ.isApexLink_south
  have hNP : BiSusp.north L ∈ A.photonPart := hN.mem_photonPart_iff_minkQ.2 hp
  have hSP : BiSusp.south L ∈ A.photonPart := by
    refine hS.mem_photonPart_iff_minkQ.2 ?_
    rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, Causal.Flat.minkQ_neg]; exact hp
  have hNi : IsIsolatedPt A.photonPart (BiSusp.north L) := hN.photon_isolated_of_cuspExtreme hce hC
  have hSi : IsIsolatedPt A.photonPart (BiSusp.south L) := hS.photon_isolated_of_cuspExtreme hce.antipode hC.antipode
  have hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x := fun x hx _ =>
    Δ.not_hasHighDegreeAt (by rw [GammaLinkCircle.hasType_iff.1 hC]; exact id) x hx
  obtain ⟨T, hT, hE, p, hpT, hpd, hpE⟩ := hinst 1 (one_pow 2)
  have hTs : T ∩ A.sing = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have : x ∈ A.photonPart := by
      have hxs := hx.2
      rw [hsing] at hxs
      rcases hxs with rfl | rfl
      · exact hNP
      · exact hSP
    exact this (Or.inr (PhotonSides.dsRegions_subset hT hx.1))
  obtain ⟨hNf, hNb⟩ := hE.resolve_left fun h => hNP (Or.inr (PhotonSides.dsRegions_subset hT h.1))
  have hc : ¬ ∃ γ : ℝ → BiSusp L, A.IsClosedCausalCurve γ ∧ range γ ⊆ T := fun ⟨γ, h', _⟩ => hH.no_ccc ⟨γ, h'⟩
  have hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x := fun x hx => absurd (hTs ▸ hx : x ∈ (∅ : Set _)) (notMem_empty x)
  obtain ⟨Z, hZ, b₁, hZf, hR⟩ := RegionShapes.exists_regionOver hA hhd hT hc hs
  have hZni : ∀ z ∈ Z, ¬ IsIsolatedPt A.photonPart z := fun z hz hi => by
    obtain ⟨x, hx, rfl⟩ := hZ
    exact (connectedComponentIn_subset _ _ hz).2 ⟨hi.mem, hi⟩
  -- the sign of `Z`
  obtain rfl : b₁ = b := by
    by_contra hne
    obtain rfl : b₁ = !b := Bool.eq_not.2 hne
    obtain ⟨z, hz, h⟩ := hR.ends 1 (one_pow 2) p hpT hpd
    obtain rfl := EndsAt.unique h hpE
    exact hZni _ hz hNi
  obtain ⟨τ, hτc, hτm, hgE, hset⟩ := extreme_photons Δ hC
  set g : ℝ → BiSusp L := fun s => conePt Δ s (τ s) with hg
  have hgc : Continuous g := continuous_conePt Δ continuous_id hτc
  have hgs : ∀ s, g s ∉ A.sing := fun s => conePt_notMem_poles Δ s (hτm s).1 (hτm s).2
  obtain rfl : Z = range g := by
    obtain ⟨x, hx, rfl⟩ := hZ
    rw [hset] at hx ⊢
    exact (isPreconnected_range hgc).connectedComponentIn hx
  have hcirc : IsCircle (range g) := (AnnulusFullTurn.isCircle_range C.isCircle Δ.periodic hgc hgE).1
  have hns : ∀ z ∈ range g, z ∉ A.sing := by rintro _ ⟨s, rfl⟩; exact hgs s
  have hh : Hyps A T (range g) b₁ := ⟨inferInstance, hA, hhd, hT, hc, hs, hZ,
    ⟨g 0, ⟨mem_range_self 0, frontier_subset_closure (hZf (mem_range_self 0)).1⟩, (hZf (mem_range_self 0)).2⟩, hcirc⟩
  have hpb : -C.pt ∈ HS.piece 2 (bdPiece b₁) := by
    obtain ⟨L', _, C', hC', hp'⟩ := hNb.resolve_left fun h => A.regPiece_subset_compl_sing _ h hN.mem_sing
    have h2 : C.pt ∈ HS.piece 2 (bdPiece (!b₁)) :=
      HS.mem_piece_iff_region.2 ((hC'.region_eq_all hN).trans (HS.region_eq_of_mem hp'))
    cases b₁
    · exact HS.neg_mem_bdMinus_iff.2 h2
    · exact neg_mem_bdPlus_iff'.2 h2
  obtain ⟨F, D, hpair, hnot⟩ := extreme_pair Δ hC hτc hτm hgE hh hpb
  exact ⟨L, inferInstance, C, Δ, hC, T, range g, hh, hTs, hNf, hNi, hns, ⟨F, D, hpair⟩, fun E' D' h' hsj =>
    hnot ((hpair.surjective_iff hh h').2 hsj)⟩

end Isolated

end GX.DeSitterSideFullTurn
