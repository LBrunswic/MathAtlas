import GX.BBS.PhotonPair

/-!
# Two light-like particles that form a black hole, the spacetime: the past hyperbolic region is a whole `ℍ²`, the hole, and the interaction `e(Σ)`

Research target `T-bbs-photon-pair-hole` (`roadmap/roadmap.toml`); `papers/bbs/NOTES-3+1.md` N76 § 3. **No label is marked**, no row of the ledger closes. 0 `sorry`, standard axioms only.

> the creation of a BTZ black-hole by a pair of light-like particles, or by a pair of massive particles. In our terminology, these spacetimes contains three singularities: a pair of light-like or time-like positive singular lines, and a BTZ-like future singularity. (`colI_v1.tex` l.1398–1400)

`Σ = T.double` is the sphere of `GX.PhotonPair.PhotonTriangle.sphere`: `v₀ ∈ dS²`, `v₁, v₂` past light-like, `⟨v₀, v₁⟩, ⟨v₀, v₂⟩ > 0`. This file is for `Σ` what `GX.BBS.GottBlackHole` is for two massive particles.

## Main declarations (namespace `GX.PhotonPair`), for every `T`

* **`PhotonTriangle.whole_plane`** (`IsWholePlane`). `H = ℍ²₋(Σ)` is the only hyperbolic region, without singular point, an open disc; and one chart of the atlas, the side chart `0` around `]v₁, v₂[`, maps it onto the whole of `ℍ²₋` (`hypChart`, `isIso_hypChart`).
* **`PhotonTriangle.hole`** (`IsHole`). One de Sitter region `D`, an open disc, whose frontier is the circle of photons, with `v₀` as only BTZ-like point, future; `GX.Thierry.HolePicture` with sign `false`; situation (2) of `bbsthm:thierry`; `D` reaches `H` only, along one circle. This circle goes through `v₁` and `v₂`.
  **From the side of `H` it develops onto `ℝP̃¹`**: `circ_pair` is a pair with `D = id`, so the lifted holonomy is `s ↦ s + 1`, and all pairs are onto.
* **`PhotonTriangle.momentum`**: `σ₁σ₂ = (σ₁σ₀)(σ₀σ₂)`, two parabolic momenta, fixing `v₂` and `v₁`, with product a boost of rapidity `2ℓ`, `ℓ = T.rap > 0`.
* **`PhotonTriangle.collision`** (`IsCollision`). In `e(Σ)` the vertex `x` is an interaction. The singular set is `x` and three half-lines, for every `κ`. For `κ = −1` two of them, light-like, are in `J⁻(x) ∖ I⁻(x)`; the third is future BTZ-like and space-like, in neither `J⁺(x)` nor `J⁻(x)`. `I⁺(x) = ∅`, `J⁺(x) = {x}`. No closed causal curve in the regular part.
  `I⁻(x)` is the cone over `H`, without singular point, and the domain of one chart into `X_κ`, onto `e(ℍ²₋) ∖ {p₀}` (`exists_past_chart`): for `κ = −1` this is, by hand, `I⁻(p₀)` in the part `x₀ > −1` of `AdS₃` (`kE`), not in the whole of `AdS₃`, whose closed time-like curves put every point in the past of `p₀`.
  `I±(x)`, `J±(x)` are for the own curves of `e(Σ)` (`ownChronPast`, …, DEC-331 (a)), which may pass through singular points.
* **The signs** of the two light-like lines, both: `IsPositiveGlue`, the gluing-map convention, holds; `IsPositive`, the holonomy convention, fails. Which one the « positive » of the text is, is OQ-179; nothing here presumes its answer.
* **The instance** `pair_hole`: `v₀ = (0, 1, 0)`, `v₁ = (−√2, 1, −1)`, `v₂ = (−√2, 1, 1)`, `cosh ℓ = 3`, all the conclusions on one object.

## What « black hole » means here, and what changes from two massive particles

The words are those of `GX.GottHole.HoleTriangle`: `HolePicture` for `Σ`; and in `e(Σ)` a future BTZ-like line, with nothing in the future of `x`. No horizon and no region of no escape is defined.

| `HoleTriangle.black_hole`, `collision` | here |
|---|---|
| `H` a disc with two cone points | `H` a whole `ℍ²`, no singular point |
| the circle of photons is regular | it goes through the two particles |
| `f`, from the side of `H`, hyperbolic with a fixed point; the pair not onto | **false**: `f` is `s ↦ s + 1`, the pair is onto |
| `GX.BlackHole.Example`, so `black_hole`, `whole_surface` | **false** for every choice (`neg_example`): their hypothesis fails, the conclusion holds, from `GX.Thierry.thierry` |
| the momenta elliptic, the total one a boost of rapidity `2ℓ` | parabolic; the same |
| particles of cone angle `< 2π`, positive in the two conventions | type `.lightlike false false 2`; `IsPositiveGlue` and not `IsPositive` |
| the particles in `I⁻(x)` | in `J⁻(x) ∖ I⁻(x)` |

The reason: no massive particle is inside `H`, so the holonomy of its end is trivial. The hyperbolic holonomy is read around `v₀`, inside `D`; the two readings of the circle differ since it has singular points.

## The proof

`n₁ = n₀ + c v₂`, `n₂ = n₀ + c' v₁`, `c, c' < 0`, so the half-plane of `ℍ²₋` beyond `[v₁, v₂]` is in the triangle (`half_plane`). Hence the unfolding across this side covers `ℍ²₋`; its inverse extends to the closed disc, one to one, the ends of the side included (`injOn_closure`). `Thierry.thierry` and `situations_described` give the hole, `BigBangFuture.exists_ray_link` and `ownCausalPast_vertex` the lines and the pasts.

## Hypothesis checklist

| the target | here |
|---|---|
| « the hole picture from `GX.Thierry.thierry` » | ✓ `hole` |
| « a regular open disc, a whole `ℍ²` » | ✓ `whole_plane`; « isometric » is an HS-isomorphism onto `ℍ²₋`: no distance is defined |
| « an interaction with two light-like singular lines in its past » | ✓ `collision`, and nothing else is singular |
| « and a future BTZ-like line » | ⚠ « future » is its type; it is space-like, as for two massive particles |

## SCOPE (disclosed)

* **(a) Not Matschull's spacetime** (l.1394–1402). `e(Σ)` is the κ-suspension of a sphere, where `x₀ > −1`; that it is his, or a part of his, is not claimed, and [matschull] was not consulted. Not here: where the particles come from, beyond `x₀ > −1`; a boundary at infinity, a horizon, maximality.
* **(b) Closed causal curves.** The text concludes that such a spacetime « may exhibit big CCC ». None is here: for every `κ`, no closed, non-constant causal curve of `e(Σ)` avoids the singular points. By `IsClosedOwnCurve.notMem_causHull` a closed own causal curve meets neither `x` nor the two light-like lines; those through the BTZ-like line are not treated. For two massive particles one appears in an extension beyond a part of the BTZ-like line (`GX.BBS.ThreeLinesCCC`); its `exists_extension` applies to `e(Σ)` too, with the same part taken away (`PhotonTriangle.three_lines`, in `GX.BBS.PhotonThreeLines`): the curve is owed to the BTZ-like line, not to the particles. Whether the row needs it is OQ-212, not presumed.
* **(c)** Not all pairs of light-like particles: only the spheres that are doubles of triangles. The case `⟨v₀, v_i⟩ < 0` is not a light-like particle (`GX.BBS.PhotonPair`, SCOPE (a)).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `half_plane` is by the auditor of `T-bbs-photon-pair-sphere`; `picture`, `momentum_boost`, `collision` follow `GX.BBS.GottBlackHole`.
-/

noncomputable section

open Set Filter Topology Real GX.HSTri GX.HSCheminsing

namespace GX.PhotonPair

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

open Causal.Flat

namespace PhotonTriangle

variable (T : PhotonTriangle)

/-! ## 1. The half-plane beyond the side `[v₁, v₂]` is in the triangle -/

/-- **The half-plane of `ℍ²₋` on the inner side of `[v₁, v₂]` is in the triangle**: `n₁ = n₀ + c v₂` and `n₂ = n₀ + c' v₁`, `c, c' < 0`. -/
theorem half_plane {z : 𝕄} (hz : IsFutureTimelike (-z)) (h0 : 0 ≤ minkB (T.n 0) z) : 0 < minkB (T.n 1) z ∧ 0 < minkB (T.n 2) z := by
  have hq : Causal.Flat.minkQ z < 0 := by have := hz.2; rwa [Causal.Flat.minkQ_neg] at this
  have key : ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → i ≠ j → minkB (T.n 0) (T.n j) = 1 → 0 < minkB (T.n j) z := by
    intro i j hi hj hij hg
    -- `n_j - n_0` is null, orthogonal to `v_i`
    have hw : ∃ c : ℝ, T.n j = T.n 0 + c • T.v i := by
      have hQ : Causal.Flat.minkQ (T.n j - T.n 0) = 0 := by
        rw [Causal.Flat.minkQ_eq_minkB, minkB_sub_left, minkB_sub_right, minkB_sub_right, minkB_comm (T.n j) (T.n 0), hg, ← Causal.Flat.minkQ_eq_minkB, ← Causal.Flat.minkQ_eq_minkB, T.unit, T.unit]; ring
      have hB : minkB (T.v i) (T.n j - T.n 0) = 0 := by
        rw [minkB_comm, minkB_sub_left, T.orth i j hij.symm, T.orth i 0 hi.symm]; ring
      rcases lt_trichotomy (T.n j - T.n 0).1 0 with h | h | h
      · by_contra hc
        refine (minkB_neg_of_null (T.null hi) hQ (T.past hi) h fun c hc' => hc ⟨c, ?_⟩).ne hB
        rw [← hc']; abel
      · refine ⟨0, ?_⟩
        rw [minkQ_coords, h] at hQ
        have h1 : (T.n j - T.n 0).2 0 = 0 := by nlinarith [sq_nonneg ((T.n j - T.n 0).2 0), sq_nonneg ((T.n j - T.n 0).2 1)]
        have h2 : (T.n j - T.n 0).2 1 = 0 := by nlinarith [sq_nonneg ((T.n j - T.n 0).2 0), sq_nonneg ((T.n j - T.n 0).2 1)]
        have : T.n j - T.n 0 = 0 := mink3_ext h h1 h2
        rw [zero_smul, add_zero]; exact sub_eq_zero.1 this
      · by_contra hc
        have hQ' : Causal.Flat.minkQ (-(T.n j - T.n 0)) = 0 := by rw [Causal.Flat.minkQ_neg, hQ]
        have := minkB_neg_of_null (T.null hi) hQ' (T.past hi) (by rw [Prod.fst_neg]; linarith) fun c hc' => hc ⟨-c, by
          rw [neg_smul, ← hc']; abel⟩
        rw [minkB_neg_right, hB, neg_zero] at this; exact lt_irrefl _ this
    obtain ⟨c, hc⟩ := hw
    have h1 := T.inside j
    rw [hc, minkB_add_left, minkB_smul_left, T.orth j 0 hj.symm, zero_add] at h1
    have h2 : minkB (T.v i) (T.v j) < 0 := by
      have := T.minkB₁₂
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi | exact absurd rfl hj | exact absurd rfl hij | exact this | (rw [minkB_comm]; exact this)
    have h3 : minkB (T.v i) z < 0 := by
      have h4 : minkB (-T.v i) (-z) ≤ 0 := minkB_le_zero_of_isFutureCausal (T.fc hi) ⟨hz.1.le, hz.2.le⟩
      rw [minkB_neg_neg] at h4
      refine h4.lt_of_ne fun h5 => ?_
      have h6 := T.past hi
      have h7 := T.null hi
      have h8 := hz.1
      rw [Prod.fst_neg] at h8
      rw [minkQ_coords] at h7 hq
      rw [minkB_coords] at h5
      nlinarith [sq_nonneg ((T.v i).2 0 * z.2 1 - (T.v i).2 1 * z.2 0), mul_pos_of_neg_of_neg h6 (neg_pos.1 h8), sq_nonneg ((T.v i).1), sq_nonneg z.1, mul_pos_of_neg_of_neg h6 h6]
    have h9 : c < 0 := by by_contra h; push Not at h; nlinarith
    rw [hc, minkB_add_left, minkB_smul_left]
    nlinarith [mul_pos_of_neg_of_neg h9 h3]
  exact ⟨key 2 1 (by decide) (by decide) (by decide) T.gram.2, key 1 2 (by decide) (by decide) (by decide) T.gram.1⟩

theorem minkQ_σ (k : Fin 3) (z : 𝕄) : Causal.Flat.minkQ (T.σ k z) = Causal.Flat.minkQ z := minkQ_minkRefl _ _

/-- The unfolding across the side `0` keeps the past time cone. -/
theorem rfold_past {z : 𝕄} (hz : IsFutureTimelike (-z)) : IsFutureTimelike (-(T.rfold 0 z)) := by
  unfold SideTriangle.rfold
  split_ifs
  · exact hz
  · rw [← map_neg]
    have h1 := isFutureCausal_minkRefl (T.unit 0) (v := -z) ⟨hz.1.le, hz.2.le⟩
    have h2 : Causal.Flat.minkQ (T.σ 0 (-z)) < 0 := by rw [T.minkQ_σ]; exact hz.2
    exact ⟨h1.1.lt_of_ne fun h0 => by
      have := minkQ_nonneg_of_fst_eq_zero h0.symm
      exact absurd h2 (not_lt.2 this), h2⟩

/-- **The side chart `0` takes every value in `ℍ²₋`.** -/
theorem hyp_subset_Vv : HS.piece 2 .hypMinus ⊆ T.Vv 0 := by
  intro r hr j hj
  have h1 := T.rfold_past (z := r) hr
  obtain ⟨a, b⟩ := T.half_plane h1 (by rw [T.minkB_n_rfold]; exact abs_nonneg _)
  rw [T.μ_pos_iff]
  fin_cases j
  · exact absurd rfl hj
  · exact a
  · exact b

theorem closure_subset_Kv : closure (HS.piece 2 .hypMinus) ⊆ T.Kv 0 :=
  closure_minimal (T.hyp_subset_Vv.trans (T.Vv_subset_Kv 0)) (T.isCompact_Kv 0).isClosed

/-- The fold of a value of the inverse of the side chart. -/
theorem foldV_chartMap (t : SideTriangle) {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) :
    ∃ c : ℝ, 0 < c ∧ t.foldV (t.chartMap k r) = c • t.rfold k r :=
  ⟨_, inv_pos.2 (t.tot_pos (t.rfold_mem hr) (t.rfold_ne_zero k r)), t.ext_μ fun j => by
    rw [t.μ_foldV, t.μ_smul, SideTriangle.chartMap, bary_mkD (t.nrm_rfold_mem hr), t.bc_nrm (t.rfold_mem hr) (t.rfold_ne_zero k r), div_eq_inv_mul]⟩

theorem minkQ_chartMap {r : HS 2} (hr : r ∈ T.Kv 0) : ∃ c : ℝ, 0 < c ∧ Causal.Flat.minkQ (T.foldV (T.chartMap 0 r)) = c * Causal.Flat.minkQ (r : 𝕄) := by
  obtain ⟨c, hc, e⟩ := foldV_chartMap T.toSideTriangle hr
  refine ⟨c ^ 2, pow_pos hc 2, ?_⟩
  rw [e, Causal.Flat.minkQ_smul]
  congr 1
  unfold SideTriangle.rfold
  split_ifs
  · rfl
  · exact T.minkQ_σ 0 _

/-! ## 2. The past hyperbolic region is the domain of a chart onto `ℍ²₋` -/

/-- The past time-like part of the double. -/
def H : Set Dbl := {y | Causal.Flat.minkQ (T.foldV y) < 0}

/-- **The photons of the double**: the points over the null vectors of the triangle, `v₁` and `v₂` included. -/
def photons : Set Dbl := {y | Causal.Flat.minkQ (T.foldV y) = 0}

theorem isOpen_H : IsOpen T.H := isOpen_lt (Causal.Flat.continuous_minkQ.comp T.continuous_foldV) continuous_const

/-- A causal point of the triangle on a side through `v₀` is the light-like end of this side. -/
theorem eq_vertex_of {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) {y : Dbl} (h : Causal.Flat.minkQ (T.foldV y) ≤ 0) (h0 : bary y i = 0) : y = vertex j := by
  have hp : 0 < minkB (T.v 0) (T.v j) := by
    fin_cases j
    · exact absurd rfl hj
    · exact T.pos₁
    · exact T.pos₂
  have e : T.foldV y = bary y 0 • T.v 0 + bary y j • T.v j := by
    rw [SideTriangle.foldV, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hi
      | exact absurd rfl hj
      | exact absurd rfl hij
      | (simp only [Fin.mk_one, Fin.reduceFinMk] at h0 ⊢; rw [h0, zero_smul]; abel)
  rw [e, Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul, T.v₀_unit, T.null hj, minkB_smul_left, minkB_smul_right] at h
  have b0 := bary_nonneg y 0
  have b1 := mul_nonneg (mul_nonneg b0 (bary_nonneg y j)) hp.le
  have h00 : bary y 0 = 0 := by nlinarith
  refine (eq_vertex_iff y j).2 fun l hl => ?_
  have : l = 0 ∨ l = i := by revert hi hj hij hl; clear * -; revert i j l; decide
  rcases this with rfl | rfl
  · exact h00
  · exact h0

theorem H_subset_U : T.H ⊆ U 0 := by
  intro y hy j hj
  refine (bary_nonneg y j).lt_of_ne fun h0 => ?_
  have hy' : Causal.Flat.minkQ (T.foldV y) < 0 := hy
  obtain ⟨l, hl, hjl⟩ : ∃ l : Fin 3, l ≠ 0 ∧ j ≠ l := by clear * - hj; revert j; decide
  rw [T.eq_vertex_of hj hl hjl hy'.le h0.symm, T.foldV_vertex, T.null hl] at hy'
  exact lt_irrefl _ hy'

theorem devK_mem_hyp_iff {y : Dbl} (hy : y ∈ U 0) : T.devK 0 y ∈ HS.piece 2 .hypMinus ↔ y ∈ T.H := by
  have hs : y ∉ T.double.sing := (exists_mem_U_iff y).1 ⟨0, hy⟩
  rw [← T.mem_regPiece hy .hypMinus, show T.H = T.double.hypPart false from T.hypPart_false.symm]
  exact ⟨Or.inl, fun h => h.resolve_right fun h' => hs (T.double.singPiece_subset_sing _ h')⟩

/-- **The chart of the past hyperbolic region**: the side chart `0`, the chart of the atlas of the double around the side `]v₁, v₂[`, restricted to `T.H`. -/
def hypChart : OpenPartialHomeomorph Dbl (HS 2) := (T.devK 0).restrOpen T.H T.isOpen_H

theorem hypChart_source : T.hypChart.source = T.H := by
  rw [hypChart, OpenPartialHomeomorph.restrOpen_source, T.devK_source]
  exact inter_eq_right.2 T.H_subset_U

theorem hypChart_apply (y : Dbl) : T.hypChart y = T.devK 0 y := rfl

theorem chartMap_mem_H {r : HS 2} (hr : r ∈ HS.piece 2 .hypMinus) : T.chartMap 0 r ∈ T.H := by
  obtain ⟨c, hc, e⟩ := T.minkQ_chartMap (T.Vv_subset_Kv 0 (T.hyp_subset_Vv hr))
  show Causal.Flat.minkQ _ < 0
  rw [e]
  have h := (show IsFutureTimelike (-(r : 𝕄)) from hr).2
  rw [Causal.Flat.minkQ_neg] at h
  exact mul_neg_of_pos_of_neg hc h

theorem devK_chartMap {r : HS 2} (hr : r ∈ T.Vv 0) : T.devK 0 (T.chartMap 0 r) = r := by
  rw [T.devK_apply ((T.chartMap_mem_U_iff (T.Vv_subset_Kv 0 hr)).2 hr), T.devRay_chartMap hr]

/-- **The image of the chart is the whole of `ℍ²₋`.** -/
theorem hypChart_target : T.hypChart.target = HS.piece 2 .hypMinus := by
  rw [← T.hypChart.image_source_eq_target, T.hypChart_source]
  ext r
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (T.devK_mem_hyp_iff (T.H_subset_U hy)).2 hy
  · intro hr
    exact ⟨_, T.chartMap_mem_H hr, T.devK_chartMap (T.hyp_subset_Vv hr)⟩

/-- **The past hyperbolic region is `ℍ²`, the whole of it**: the chart is an HS-isomorphism of `T.H` onto `ℍ²₋ ⊂ HS²`. -/
theorem isIso_hypChart : T.double.IsIso (SingularHSStructure.ofHSSurface (HS 2)) T.hypChart := by
  have hU : ∀ x ∈ T.hypChart.source, x ∈ U 0 := fun x hx => T.H_subset_U (T.hypChart_source ▸ hx)
  refine ⟨fun x hx => iff_of_false (notMem_empty _) ((exists_mem_U_iff x).1 ⟨0, hU x hx⟩), fun x hx _ e he hxe e' he' _ => ?_⟩
  rw [SingularHSStructure.mem_atlas_ofHSSurface_hs2.1 he']
  exact eventually_smul_eq_of_mem_gxGroupoid (T.double.compatible e he (T.devK 0) ⟨0, rfl⟩) hxe (by rw [T.devK_source]; exact hU x hx)

/-- **The past hyperbolic region is an open disc.** -/
theorem isOpenDisk_H : IsOpenDisk T.H :=
  ⟨T.isOpen_H, ⟨(Homeomorph.setCongr T.hypChart_source.symm).trans (T.hypChart.toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr T.hypChart_target).trans HS.hypMinusHomeomorphPlane))⟩⟩

theorem isPreconnected_H : IsPreconnected T.H := (isConnected_of_homeomorph T.isOpenDisk_H.2.some).isPreconnected

theorem hypRegions_eq : T.double.hypRegions false = {T.H} ∧ T.double.hypRegions true = ∅ := by
  obtain ⟨y, hy⟩ := T.hypPart_false_nonempty
  have hH : T.double.hypPart false = T.H := T.hypPart_false
  constructor
  · ext V
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hH] at hx ⊢
      exact T.isPreconnected_H.connectedComponentIn hx
    · rintro rfl
      exact ⟨y, hy, by rw [hH] at hy ⊢; exact (T.isPreconnected_H.connectedComponentIn hy).symm⟩
  · refine eq_empty_of_forall_notMem fun V ⟨x, hx, _⟩ => ?_
    rw [T.hypPart_true] at hx; exact hx

/-! ## 3. The circle of photons, from the side of the past hyperbolic region: it develops onto `ℝP̃¹` -/

open GX.HypExpDisc (bdPt continuous_bdPt bdPt_eq_iff bdPt_mem bdPt_mem_closure exists_bdPt IsHypSidePair IsSideMap IsHSMap)

/-- **The circle of photons**: `ℝP̃¹ → Σ`, the inverse of the side chart `0` on `∂ℍ²₋`, extended to the rays of `v₁`, `v₂`. -/
def circ (s : ℝ) : Dbl := T.chartMap 0 (bdPt false s)

theorem bd_mem_Kv (s : ℝ) : bdPt false s ∈ T.Kv 0 := T.closure_subset_Kv (bdPt_mem_closure false s)

theorem continuous_circ : Continuous T.circ := (T.continuousOn_chartMap 0).comp_continuous (continuous_bdPt false) T.bd_mem_Kv

theorem minkQ_nonpos_of_closure {r : HS 2} (hr : r ∈ closure (HS.piece 2 .hypMinus)) : Causal.Flat.minkQ (r : 𝕄) ≤ 0 := by
  have hc : IsClosed {r : HS 2 | Causal.Flat.minkQ (r : 𝕄) ≤ 0} := isClosed_le (Causal.Flat.continuous_minkQ.comp continuous_subtype_val) continuous_const
  refine closure_minimal (fun r hr => ?_) hc hr
  have h := (show IsFutureTimelike (-(r : 𝕄)) from hr).2
  rw [Causal.Flat.minkQ_neg] at h
  exact h.le

/-- **The inverse of the side chart `0` is injective on the closed disc `ℍ²₋ ∪ ∂ℍ²₋`**, the ends `v₁`, `v₂` of the side included. -/
theorem injOn_closure : InjOn (T.chartMap 0) (closure (HS.piece 2 .hypMinus)) := by
  have key : ∀ r ∈ closure (HS.piece 2 .hypMinus), r ∉ T.Vv 0 → T.rfold 0 (r : 𝕄) = r := by
    intro r hr hV
    have hK := T.closure_subset_Kv hr
    have hU := mt (T.chartMap_mem_U_iff hK).1 hV
    obtain ⟨c, hc, e⟩ := T.minkQ_chartMap hK
    have hQ : Causal.Flat.minkQ (T.foldV (T.chartMap 0 r)) ≤ 0 := by rw [e]; exact mul_nonpos_of_nonneg_of_nonpos hc.le (minkQ_nonpos_of_closure hr)
    have h0 : bary (T.chartMap 0 r) 0 = 0 := by
      have : ∃ j : Fin 3, j ≠ 0 ∧ bary (T.chartMap 0 r) j = 0 := by
        by_contra h
        push Not at h
        exact hU fun j hj => (bary_nonneg _ j).lt_of_ne (h j hj).symm
      obtain ⟨j, hj, hj0⟩ := this
      obtain ⟨l, hl, hjl⟩ : ∃ l : Fin 3, l ≠ 0 ∧ j ≠ l := by clear * - hj; revert j; decide
      rw [T.eq_vertex_of hj hl hjl hQ hj0, bary_vertex, if_neg hl.symm]
    obtain ⟨c', hc', e'⟩ := foldV_chartMap T.toSideTriangle hK
    rw [← T.μ_foldV, e', T.μ_smul, mul_eq_zero, or_iff_right hc'.ne', T.μ_eq_zero_iff, T.minkB_n_rfold, abs_eq_zero] at h0
    exact if_pos h0.ge
  intro r hr r' hr' h
  have hK := T.closure_subset_Kv hr
  have hK' := T.closure_subset_Kv hr'
  by_cases hV : r ∈ T.Vv 0
  · exact T.injOn_chartMap 0 hV ((T.chartMap_mem_U_iff hK').1 (h ▸ (T.chartMap_mem_U_iff hK).2 hV)) h
  · have hV' : r' ∉ T.Vv 0 := fun hV' => hV ((T.chartMap_mem_U_iff hK).1 (h ▸ (T.chartMap_mem_U_iff hK').2 hV'))
    have e := key r hr hV
    have e' := key r' hr' hV'
    have m := T.rfold_mem hK
    have m' := T.rfold_mem hK'
    have hp := congrArg pt h
    rw [SideTriangle.chartMap, SideTriangle.chartMap, pt_mkD (T.nrm_rfold_mem hK), pt_mkD (T.nrm_rfold_mem hK'), e, e'] at hp
    rw [e] at m; rw [e'] at m'
    exact T.eq_of_nrm_eq m m' hp

theorem devRay_past {y : Dbl} (h : Causal.Flat.minkQ (T.foldV y) ≤ 0) : IsFutureCausal (-(T.devRay 0 y : 𝕄)) ∧ (Causal.Flat.minkQ (T.foldV y) = 0 → Causal.Flat.minkQ (T.devRay 0 y : 𝕄) = 0) := by
  have h1 : IsFutureCausal (-T.foldV y) := ⟨by rw [Prod.fst_neg]; linarith [T.foldV_past h], by rw [Causal.Flat.minkQ_neg]; exact h⟩
  have h2 : IsFutureCausal (-T.devV 0 y) := by
    unfold SideTriangle.devV
    split_ifs
    · exact h1
    · rw [← map_neg]; exact isFutureCausal_minkRefl (T.unit 0) h1
  have h3 : Causal.Flat.minkQ (T.devV 0 y) = Causal.Flat.minkQ (T.foldV y) := by
    unfold SideTriangle.devV
    split_ifs
    · rfl
    · exact T.minkQ_σ 0 _
  have hc : 0 < ‖T.devV 0 y‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (T.devV_ne_zero 0 y))
  rw [T.coe_devRay, ← smul_neg]
  exact ⟨⟨by rw [Prod.smul_fst, smul_eq_mul]; exact mul_nonneg hc.le h2.1, by rw [Causal.Flat.minkQ_smul]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h2.2⟩,
    fun h0 => by rw [Causal.Flat.minkQ_smul, h3, h0, mul_zero]⟩

theorem range_circ : range T.circ = T.photons := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨c, -, e⟩ := T.minkQ_chartMap (T.bd_mem_Kv s)
    show Causal.Flat.minkQ (T.foldV (T.chartMap 0 _)) = 0
    rw [e, (HS.minkQ_eq_zero_iff_mem_bd _).2 (Or.inr (bdPt_mem false s)), mul_zero]
  · intro hy
    have hy' : Causal.Flat.minkQ (T.foldV y) = 0 := hy
    obtain ⟨h1, h2⟩ := T.devRay_past hy'.le
    have h3 : T.devRay 0 y ∈ HS.piece 2 (bdPiece false) := by
      rcases (HS.minkQ_eq_zero_iff_mem_bd _).1 (h2 hy') with h | h
      · have b := h1.1
        rw [Prod.fst_neg] at b
        exact absurd h.2 (by linarith)
      · exact h
    obtain ⟨s, hs⟩ := exists_bdPt h3
    exact ⟨s, by rw [circ, hs, T.chartMap_devRay]⟩

theorem isPreconnected_photons : IsPreconnected T.photons := T.range_circ ▸ isPreconnected_range T.continuous_circ

/-- The inverse of the side chart `0` is an HS-map on `ℍ²₋`. -/
theorem isHSMap_chartMap : IsHSMap T.double (HS.piece 2 .hypMinus) (T.chartMap 0) := by
  refine ⟨(T.continuousOn_chartMap 0).mono (T.hyp_subset_Vv.trans (T.Vv_subset_Kv 0)), fun r hr => ?_⟩
  have hU : T.chartMap 0 r ∈ U 0 := T.H_subset_U (T.chartMap_mem_H hr)
  refine ⟨(exists_mem_U_iff _).1 ⟨0, hU⟩, fun e he hre => ?_⟩
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (T.double.compatible (T.devK 0) ⟨0, rfl⟩ e he) (by rw [T.devK_source]; exact hU) hre
  have hc : ContinuousAt (T.chartMap 0) r := ((T.continuousOn_chartMap 0).mono (T.hyp_subset_Vv.trans (T.Vv_subset_Kv 0))).continuousAt (HS.isOpen_hypMinus.mem_nhds hr)
  refine ⟨g, nhdsWithin_le_nhds ?_⟩
  filter_upwards [hc.eventually hg, HS.isOpen_hypMinus.mem_nhds hr] with r' h1 h2
  rw [h1, T.devK_chartMap (T.hyp_subset_Vv h2)]

/-- **The circle of photons develops onto `ℝP̃¹` from the side of `ℍ²₋(Σ)`**: `(circ, id)` is a hyperbolic-side pair. Its lifted holonomy is `s ↦ s + 1`, central in `G̃`, without fixed point. -/
theorem circ_pair : IsHypSidePair T.double T.photons T.H false T.circ id := by
  refine ⟨T.continuous_circ, T.range_circ, fun s t => ?_, continuous_id, fun a => ⟨univ, T.chartMap 0, isOpen_univ, mem_univ _, ?_, ?_, ?_, ?_, Eventually.of_forall fun _ => rfl⟩⟩
  · rw [← bdPt_eq_iff (b := false)]
    exact ⟨fun h => T.injOn_closure (bdPt_mem_closure false s) (bdPt_mem_closure false t) h, fun h => by rw [circ, h, circ]⟩
  · exact (T.continuousOn_chartMap 0).mono (inter_subset_right.trans T.closure_subset_Kv)
  · exact T.injOn_closure.mono inter_subset_right
  · exact T.isHSMap_chartMap.mono inter_subset_right
  · exact fun r hr => T.chartMap_mem_H hr.2

/-! ## 4. The hole -/

open GX.LeafExtended (sTwo)
open GX.HyphypNonPositive (HyphypConcl)
open GX.CycleReturn (HasHolonomyAt)
open GX.PosposBothAssembly (IsAdjacentAlong)
open GX.ExtLeafProduct (IsBTZOfSign isBTZLikeAt_iff)
open GX.Thierry (HolePicture)

/-- No point of a de Sitter link has degree `2`: there is no tachyon. -/
theorem sTwo_eq : sTwo T.double = ∅ := Thierry.sTwo_eq_empty fun x hx hd => by
  obtain ⟨i, rfl⟩ := hx
  by_cases hi : i = 0
  · subst hi; exact isBTZLikeAt_iff.2 ⟨true, T.btzFuture⟩
  · exact absurd (Or.inr hd) (T.vertex_mem_photon hi)

theorem holonomy : ∀ x ∈ sTwo T.double, HasHolonomyAt T.double x := fun x hx => by
  rw [T.sTwo_eq] at hx; exact absurd hx (notMem_empty x)

theorem photonPart_eq : T.double.photonPart = T.photons := by
  have hH : T.double.hypPart false = T.H := T.hypPart_false
  ext y
  have h0 : y ∈ T.double.photonPart ↔ y ∉ T.H ∧ y ∉ T.double.dsPart := by
    rw [SingularHSStructure.photonPart, T.hypPart_true, hH, empty_union, mem_compl_iff, mem_union, not_or]
  by_cases hs : y ∈ range vertex
  · obtain ⟨i, rfl⟩ := hs
    by_cases hi : i = 0
    · subst hi
      refine iff_of_false (fun h => h (Or.inr (Or.inr T.vertex_zero_mem))) fun h => ?_
      have h' : Causal.Flat.minkQ (T.foldV (vertex 0)) = 0 := h
      rw [T.foldV_vertex, T.v₀_unit] at h'; norm_num at h'
    · exact iff_of_true (T.vertex_mem_photon hi) (show Causal.Flat.minkQ (T.foldV (vertex i)) = 0 by rw [T.foldV_vertex, T.null hi])
  · rw [h0]
    obtain ⟨k, hk⟩ := (exists_mem_U_iff y).2 hs
    obtain ⟨c, hc, e⟩ := T.minkQ_devK hk
    have h1 : y ∈ T.double.dsPart ↔ 0 < Causal.Flat.minkQ (T.foldV y) := by
      have : y ∈ T.double.dsPart ↔ y ∈ T.double.regPiece .deSitter := or_iff_left fun h => hs (T.double.singPiece_subset_sing _ h)
      rw [this, T.mem_regPiece hk]
      show 0 < Causal.Flat.minkQ (T.devK k y : 𝕄) ↔ _
      rw [e, mul_pos_iff_of_pos_left hc]
    rw [h1]
    show ¬ (Causal.Flat.minkQ (T.foldV y) < 0) ∧ _ ↔ Causal.Flat.minkQ (T.foldV y) = 0
    rw [not_lt, not_lt]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- **The circle of photons goes through the two light-like particles**, and not through `v₀`. -/
theorem vertex_mem_photons_iff (i : Fin 3) : vertex i ∈ T.photons ↔ i ≠ 0 := by
  constructor
  · rintro h rfl
    have h' : Causal.Flat.minkQ (T.foldV (vertex 0)) = 0 := h
    rw [T.foldV_vertex, T.v₀_unit] at h'; norm_num at h'
  · exact fun hi => T.photonPart_eq ▸ T.vertex_mem_photon hi

/-- **The de Sitter region** of the double. -/
def D : Set Dbl := connectedComponentIn T.double.dsPart (vertex 0)

theorem mem_dsRegions : T.D ∈ T.double.dsRegions := ⟨_, Or.inr T.vertex_zero_mem, rfl⟩

/-- **The double is in the situation (2) of `bbsthm:thierry`**, black holes. -/
theorem thierryHoles : T.double.ThierryHoles := by
  obtain ⟨-, i, hi, -⟩ := Thierry.thierry T.surface T.isPositiveGlue T.holonomy
  obtain ⟨h1, h2⟩ := T.hypRegions_eq
  fin_cases i
  · obtain ⟨_, _, Vp, -, -, h, -⟩ := (show T.double.ThierryRegular from hi)
    rw [h2] at h; exact absurd (mem_singleton Vp) (h ▸ notMem_empty _)
  · exact hi
  · obtain ⟨_, h, -⟩ := (show T.double.ThierryBigBang from hi)
    have := T.mem_dsRegions; rw [h] at this; exact absurd this (notMem_empty _)
  · obtain ⟨-, h, -⟩ := (show ThierryAssembly.ThierryWhiteBlackOne T.double from hi)
    rw [h1] at h; exact absurd (mem_singleton T.H) (h ▸ notMem_empty _)

/-- **`v₀` is the only BTZ-like point.** -/
theorem isBTZLikeAt_iff_eq (x : Dbl) : T.double.IsBTZLikeAt x ↔ x = vertex 0 := by
  constructor
  · rintro ⟨L, _, K, hK, ht⟩
    obtain ⟨i, rfl⟩ := hK.mem_sing
    by_cases hi : i = 0
    · rw [hi]
    · obtain ⟨L', _, C, hC, -, hC', -⟩ := T.isApexLink hi
      rw [GammaLinkCircle.hasType_iff, GammaLinkCircle.hasType_iff, hC.linkType_eq hK, GammaLinkCircle.hasType_iff.1 hC'] at ht
      rcases ht with ht | ht <;> exact absurd ht (by simp)
  · rintro rfl; exact isBTZLikeAt_iff.2 ⟨true, T.btzFuture⟩

/-- There is no extreme BTZ-like point. -/
theorem neg_extreme {x : Dbl} {L : Type} [TopologicalSpace L] {K : GammaLinkCircle L} (hK : T.double.IsApexLink x K) (b : Bool) : ¬ K.HasType (.extremeBTZ b) := by
  intro ht
  rw [GammaLinkCircle.hasType_iff] at ht
  obtain ⟨i, rfl⟩ := hK.mem_sing
  by_cases hi : i = 0
  · subst hi
    obtain ⟨L', _, C, hC, hC'⟩ := T.btzFuture
    rw [hC.linkType_eq hK, GammaLinkCircle.hasType_iff.1 hC'] at ht
    exact absurd ht (by simp)
  · obtain ⟨L', _, C, hC, -, hC', -⟩ := T.isApexLink hi
    rw [hC.linkType_eq hK, GammaLinkCircle.hasType_iff.1 hC'] at ht
    exact absurd ht (by simp)

/-- **The parts of the double**: `D` the only de Sitter region, an open disc; the photons a circle, the common boundary of `D` and `H`; `v₀` the only BTZ-like point of `D`, future. -/
theorem picture : T.double.dsRegions = {T.D} ∧ HolePicture T.double false T.D T.H T.photons ∧ IsOpenDisk T.D ∧ frontier T.D = T.photons := by
  obtain ⟨-, d2, -, -⟩ := Thierry.situations_described T.surface T.isPositiveGlue T.holonomy
  obtain ⟨b, K, h1, h2, -, h4⟩ := d2 T.thierryHoles
  obtain ⟨e1, e2⟩ := T.hypRegions_eq
  obtain rfl : b = false := by
    cases b
    · rfl
    · rw [e2] at h1; exact absurd (mem_singleton K) (h1 ▸ notMem_empty _)
  obtain rfl : T.H = K := by rw [e1] at h1; exact singleton_injective h1
  have key : ∀ V ∈ T.double.dsRegions, ∀ C, HolePicture T.double false V T.H C → IsOpenDisk V ∧ frontier V = C ∧ V = T.D ∧ C = T.photons := by
    intro V hV C hC
    have hCe : C = T.photons := by
      obtain ⟨x, hx, hC⟩ := hC.adj.component
      rw [T.photonPart_eq] at hx hC
      rw [hC]; exact T.isPreconnected_photons.connectedComponentIn hx
    rcases hC.hole with ⟨a1, a2, ⟨x, ⟨hx, hb⟩, -⟩, -⟩ | ⟨-, -, x, -, -, -, -, L, _, K, hK, ht⟩
    · refine ⟨a1, a2, ?_, hCe⟩
      obtain rfl := (T.isBTZLikeAt_iff_eq x).1 hb
      obtain ⟨z, hz, rfl⟩ := hV
      exact connectedComponentIn_eq hx
    · exact absurd ht (T.neg_extreme hK _)
  obtain ⟨C, hC⟩ := h4 _ T.mem_dsRegions
  obtain ⟨a1, a2, -, rfl⟩ := key _ T.mem_dsRegions C hC
  refine ⟨?_, hC, a1, a2⟩
  ext V
  constructor
  · intro hV
    obtain ⟨C', hC'⟩ := h4 V hV
    exact (key V hV C' hC').2.2.1
  · rintro rfl; exact T.mem_dsRegions

theorem eq_photons_of_component {C : Set Dbl} (h : ∃ x ∈ T.double.photonPart, C = connectedComponentIn T.double.photonPart x) : C = T.photons := by
  obtain ⟨x, hx, hC⟩ := h
  rw [T.photonPart_eq] at hx hC
  rw [hC]; exact T.isPreconnected_photons.connectedComponentIn hx

theorem eq_of_mem_hypRegions {b : Bool} {V : Set Dbl} (h : V ∈ T.double.hypRegions b) : b = false ∧ V = T.H := by
  cases b
  · rw [T.hypRegions_eq.1] at h; exact ⟨rfl, h⟩
  · rw [T.hypRegions_eq.2] at h; exact absurd h (notMem_empty _)

/-- **Every hyperbolic-side pair of the circle of photons is onto**: `circ_pair` is one, and « onto » does not depend on the pair. -/
theorem surjective_of_pair {E : ℝ → Dbl} {δ : ℝ → ℝ} (h : IsHypSidePair T.double T.photons T.H false E δ) : Function.Surjective δ :=
  (BlackHole.surjective_iff_of_pairs T.isSingularHSSurface T.circ_pair h).1 Function.surjective_id

/-- **The double is not an instance of `GX.BlackHole.whole_surface`**, for any choice of the regions, of the circle and of the holonomy: the hypothesis « `D` is not onto `ℝP̃¹` » fails. -/
theorem neg_example (b : Bool) (V K C : Set Dbl) (f : GTilde) : ¬ BlackHole.Example T.double b V K C f := fun h => by
  obtain ⟨rfl, rfl⟩ := T.eq_of_mem_hypRegions h.mem_hyp
  obtain rfl := T.eq_photons_of_component h.adjacent.component
  obtain ⟨E, δ, hP, -, hn⟩ := h.pair
  exact hn (T.surjective_of_pair hP)

/-! ## 5. The momenta -/

/-- **Parabolic**, for an element `g` of `SO₀(1,2)`: `g ≠ 1` is unipotent, `(g − 1)³ = 0`. -/
def IsParabolicLin (g : Causal.Flat.lorentz 2) : Prop :=
  g ≠ 1 ∧ ∀ x : 𝕄, (fun y => (g : 𝕄 ≃ₗ[ℝ] 𝕄) y - y)^[3] x = 0

/-- The product of the reflections in two planes whose unit normals have product `1` is unipotent and not the identity. -/
theorem parabolic_of_gram (t : SideTriangle) {k l : Fin 3} (hkl : k ≠ l) (h : minkB (t.n l) (t.n k) = 1) : IsParabolicLin (t.chg k l) := by
  set N : 𝕄 → 𝕄 := fun x => (t.chg k l : 𝕄 ≃ₗ[ℝ] 𝕄) x - x with hN
  have h' : minkB (t.n k) (t.n l) = 1 := by rw [minkB_comm]; exact h
  have uk : minkB (t.n k) (t.n k) = 1 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact t.unit k
  have ul : minkB (t.n l) (t.n l) = 1 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact t.unit l
  have key : ∀ x, N x = (-2 * minkB (t.n k) x) • t.n k + (4 * minkB (t.n k) x - 2 * minkB (t.n l) x) • t.n l := fun x => by
    have e : N x = t.σ l (t.σ k x) - x := rfl
    rw [e, t.σ_apply l, t.σ_apply k, minkB_sub_right, minkB_smul_right, h]
    module
  have bk : ∀ a b : ℝ, minkB (t.n k) (a • t.n k + b • t.n l) = a + b := fun a b => by rw [minkB_add_right, minkB_smul_right, minkB_smul_right, uk, h']; ring
  have bl : ∀ a b : ℝ, minkB (t.n l) (a • t.n k + b • t.n l) = a + b := fun a b => by rw [minkB_add_right, minkB_smul_right, minkB_smul_right, ul, h]; ring
  constructor
  · intro h1
    have h2 : N (t.v k) = 0 := by
      show (t.chg k l : 𝕄 ≃ₗ[ℝ] 𝕄) (t.v k) - t.v k = 0
      rw [h1]; show (t.v k : 𝕄) - t.v k = 0; exact sub_self _
    have h3 := congrArg (minkB (t.n k)) h2
    rw [key, bk, minkB_zero_right, t.orth k l hkl.symm] at h3
    have := t.inside k
    linarith
  · intro x
    show N (N (N x)) = 0
    rw [key (N (N x)), key (N x), bk, bl, key x, bk, bl]
    have : ∀ a b : ℝ, a = 0 → b = 0 → a • t.n k + b • t.n l = 0 := fun a b ha hb => by rw [ha, hb, zero_smul, zero_smul, add_zero]
    exact this _ _ (by ring) (by ring)

/-- **The product of the two reflections in the sides through `v₀`**, in normal position, is a boost of rapidity `2ℓ`. -/
theorem normal_σ_σ {t : SideTriangle} {j j' : Fin 3} {ℓ : ℝ} (h : GottHole.IsNormal t j j' ℓ) : (t.chg j' j : 𝕄 ≃ₗ[ℝ] 𝕄) = (HS.boost (d := 2) 1 (-(2 * ℓ)) : 𝕄 ≃ₗ[ℝ] 𝕄) := by
  have hcs := cosh_sq_sub_sinh_sq ℓ
  refine LinearEquiv.ext fun v => ?_
  show t.σ j (t.σ j' v) = _
  rw [t.σ_apply j', t.σ_apply j, h.nj, h.nj', HS.boost_apply, cosh_neg, sinh_neg, cosh_two_mul, sinh_two_mul]
  simp only [minkB_coords]
  apply mink3_ext
  · simp; linear_combination -(v.1) * hcs
  · simp
  · simp; linear_combination (v.2 1) * hcs

theorem chg_map (g : Causal.Flat.lorentz 2) (k l : Fin 3) : (T.toSideTriangle.map g).chg k l = g * T.chg k l * g⁻¹ := by
  have key : ∀ (k : Fin 3) (x : 𝕄), (T.toSideTriangle.map g).σ k ((g : 𝕄 ≃ₗ[ℝ] 𝕄) x) = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.σ k x) := fun k x =>
    minkRefl_map _ (fun x y => minkB_map g.2.1 x y) (T.unit k) _ _
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := (g : 𝕄 ≃ₗ[ℝ] 𝕄).surjective x
  show (T.toSideTriangle.map g).σ l ((T.toSideTriangle.map g).σ k ((g : 𝕄 ≃ₗ[ℝ] 𝕄) x)) = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.σ l (T.σ k ((g : 𝕄 ≃ₗ[ℝ] 𝕄).symm ((g : 𝕄 ≃ₗ[ℝ] 𝕄) x))))
  rw [key, key, LinearEquiv.symm_apply_apply]

theorem chg_inv (k l : Fin 3) : (T.chg k l)⁻¹ = T.chg l k := by
  rw [inv_eq_iff_mul_eq_one]
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  show T.σ l (T.σ k (T.σ k (T.σ l x))) = x
  rw [T.σ_σ, T.σ_σ]

theorem boost_inv (ζ : ℝ) : (HS.boost (d := 2) 1 (-ζ))⁻¹ = HS.boost (d := 2) 1 ζ := by
  rw [inv_eq_iff_mul_eq_one]
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  show (HS.boost (d := 2) 1 (-ζ) : 𝕄 ≃ₗ[ℝ] 𝕄) ((HS.boost (d := 2) 1 ζ : 𝕄 ≃ₗ[ℝ] 𝕄) x) = x
  have hcs := cosh_sq_sub_sinh_sq ζ
  rw [HS.boost_apply, HS.boost_apply, cosh_neg, sinh_neg]
  apply mink3_ext
  · simp; linear_combination x.1 * hcs
  · simp
  · simp; linear_combination x.2 1 * hcs

/-- **The total momentum is a boost of rapidity `2ℓ`**, `ℓ = T.rap > 0`, the holonomy around `v₀`. -/
theorem momentum_boost : ∃ g : Causal.Flat.lorentz 2, T.chg 2 1 = g * HS.boost (d := 2) 1 (2 * T.rap) * g⁻¹ := by
  obtain ⟨g, j, j', h⟩ := T.exists_isNormal
  have e : g * T.chg j' j * g⁻¹ = HS.boost (d := 2) 1 (-(2 * T.rap)) := by rw [← T.chg_map]; exact Subtype.ext (normal_σ_σ h)
  have e1 : T.chg j' j = g⁻¹ * HS.boost (d := 2) 1 (-(2 * T.rap)) * g := by rw [← e]; group
  have hcase : (j' = 2 ∧ j = 1) ∨ (j' = 1 ∧ j = 2) := by
    have a := h.hj; have b := h.hj'; have c := h.hjj'
    clear * - a b c
    revert a b c; revert j j'; decide
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨g⁻¹ * FlatHalfCone.halfRot, ?_⟩
    rw [e1, ← GottHole.HoleTriangle.halfRot_boost]; group
  · refine ⟨g⁻¹, ?_⟩
    rw [← T.chg_inv, e1, ← boost_inv (2 * T.rap)]; group

/-- **Two parabolic momenta, a hyperbolic total momentum**: `σ₁σ₂ = (σ₁σ₀)(σ₀σ₂)`; `σ₀σ₂` fixes `v₁` and `σ₁σ₀` fixes `v₂`, both unipotent and `≠ 1`; the product is a boost of rapidity `2ℓ > 0`. -/
theorem momentum : T.chg 2 1 = T.chg 0 1 * T.chg 2 0 ∧
    ((T.chg 2 0 : 𝕄 ≃ₗ[ℝ] 𝕄) (T.v 1) = T.v 1 ∧ IsParabolicLin (T.chg 2 0)) ∧
    ((T.chg 0 1 : 𝕄 ≃ₗ[ℝ] 𝕄) (T.v 2) = T.v 2 ∧ IsParabolicLin (T.chg 0 1)) ∧
    0 < T.rap ∧ ∃ g : Causal.Flat.lorentz 2, T.chg 2 1 = g * HS.boost (d := 2) 1 (2 * T.rap) * g⁻¹ := by
  have f : ∀ k i, k ≠ i → T.σ k (T.v i) = T.v i := fun k i h => T.σ_of_minkB_eq_zero (T.orth i k h)
  refine ⟨Subtype.ext (LinearEquiv.ext fun x => ?_), ⟨?_, parabolic_of_gram _ (by decide) T.gram.1⟩,
    ⟨?_, parabolic_of_gram _ (by decide) (by rw [minkB_comm]; exact T.gram.2)⟩, T.rap_pos, T.momentum_boost⟩
  · show T.σ 1 (T.σ 2 x) = T.σ 1 (T.σ 0 (T.σ 0 (T.σ 2 x)))
    rw [T.σ_σ]
  · show T.σ 0 (T.σ 2 (T.v 1)) = _
    rw [f 2 1 (by decide), f 0 1 (by decide)]
  · show T.σ 1 (T.σ 0 (T.v 2)) = _
    rw [f 0 2 (by decide), f 1 2 (by decide)]

/-! ## 6. The chronological past of the interaction is a chart into the model `X_κ` -/

open GX.HyphypNonPositive
open GX.SurgeryExample (isInteraction_vertex_of_three)
open GX.SurgeryCorollary (ownLt)
open scoped NNReal

variable {B : LiftedSingularHSStructure Dbl}

/-- On `ℍ²₋(Σ)` the lifts of `B` are positive multiples of an element of `SO₀(1,2)` applied to the chart, near every point. -/
theorem lift_near (hB : B.toSingular = T.double) {y : Dbl} (hy : y ∈ T.H) {a : LiftedChart Dbl} (ha : a ∈ B.atlas) (hya : y ∈ a.chart.source) :
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ z in 𝓝 y, z ∈ T.H ∧ z ∈ a.chart.source ∧ (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift z) =
      (√(-Causal.Flat.minkQ (a.lift z)) / √(-Causal.Flat.minkQ (T.devK 0 z : 𝕄))) • (T.devK 0 z : 𝕄) := by
  have hat : a.chart ∈ T.double.atlas := by rw [← hB]; exact ⟨a, ha, rfl⟩
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (T.double.compatible _ hat (T.devK 0) ⟨0, rfl⟩) hya (by rw [T.devK_source]; exact T.H_subset_U hy)
  refine ⟨g, ?_⟩
  filter_upwards [hg, T.isOpen_H.mem_nhds hy, a.chart.open_source.mem_nhds hya] with z h1 h2 h3
  refine ⟨h2, h3, ?_⟩
  have hl := a.lift_ne z h3
  have hn : 0 < ‖a.lift z‖ := norm_pos_iff.2 hl
  -- the image of the lift is a positive multiple of the chart value
  obtain ⟨c, hc, e⟩ : ∃ c : ℝ, 0 < c ∧ (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift z) = c • (T.devK 0 z : 𝕄) := by
    have hgl : (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift z) ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hl
    refine ⟨‖(g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift z)‖, norm_pos_iff.2 hgl, ?_⟩
    rw [h1, a.chart_eq_rayNormalize h3 (HS.pole 2), lorentz_smul_rayNormalize g hl, coe_rayNormalize _ hgl, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hgl), one_smul]
  have hq := (show IsFutureTimelike (-(T.devK 0 z : 𝕄)) from (T.devK_mem_hyp_iff (T.H_subset_U h2)).2 h2).2
  rw [Causal.Flat.minkQ_neg] at hq
  have hQ : Causal.Flat.minkQ (a.lift z) = c ^ 2 * Causal.Flat.minkQ (T.devK 0 z : 𝕄) := by
    rw [← Causal.Flat.minkQ_smul, ← e, g.2.1]
  rw [e, hQ, ← mul_neg, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_div_assoc, div_self (Real.sqrt_pos.2 (neg_pos.2 hq)).ne', mul_one]

/-- The mass of the lifts of `B`: `−Q(a.lift y)`, for any lifted chart `a` at `y`. -/
theorem exists_mass (B : LiftedSingularHSStructure Dbl) : ∃ m : Dbl → ℝ, ∀ a ∈ B.atlas, ∀ y ∈ a.chart.source, m y = -Causal.Flat.minkQ (a.lift y) := by
  classical
  refine ⟨fun y => if h : ∃ a ∈ B.atlas, y ∈ a.chart.source then -Causal.Flat.minkQ (h.choose.lift y) else 0, fun a ha y hy => ?_⟩
  have h : ∃ a ∈ B.atlas, y ∈ a.chart.source := ⟨a, ha, hy⟩
  show dite _ _ _ = _
  rw [dif_pos h]
  obtain ⟨g, hg⟩ := B.compatible a ha _ h.choose_spec.1 y ⟨hy, h.choose_spec.2⟩
  rw [hg.self_of_nhds, g.2.1]

/-- **`I⁻(x)`, `x` the vertex, is the domain of a chart into the model**: for every `κ` (`κ = −1`: `AdS₃`) there is an open embedding `e` of the cone over `ℍ²₋(Σ)` into `X_κ`, onto `e(ℍ²₋) ∖ {p₀}`, that differs from every chart of `e(Σ)` by an element of `G_κ` near every common point. -/
theorem exists_past_chart (hB : B.toSingular = T.double) (κ : ℝ) : ∃ e : OpenPartialHomeomorph (Susp Dbl) (kModel κ 2),
    e.source = suspCone T.H ∧ e.target = {q : kModel κ 2 | (q : KAmb 2) ∈ kSusp κ (HS.piece 2 .hypMinus) \ {kBase 2}} ∧
      ∀ e' ∈ (B.kSuspStructure κ).atlas, ∀ z ∈ e.source ∩ e'.source, ∃ g : kGroup κ 2, ∀ᶠ w in 𝓝 z, e w = g • e' w := by
  obtain ⟨m, hm⟩ := exists_mass B
  let V : Dbl → 𝕄 := fun y => (√(m y) / √(-Causal.Flat.minkQ (T.devK 0 y : 𝕄))) • (T.devK 0 y : 𝕄)
  have hreg : ∀ y ∈ T.H, y ∉ B.sing := fun y hy hs => by
    have hs' : y ∈ T.double.sing := by rw [← hB]; exact hs
    exact (exists_mem_U_iff y).1 ⟨0, T.H_subset_U hy⟩ hs'
  have hch : ∀ y ∈ T.H, ∃ a ∈ B.atlas, y ∈ a.chart.source := fun y hy => by
    obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := mem_support.1 (by rw [B.support_eq]; exact hreg y hy : y ∈ support (LiftedChart.chart '' B.atlas))
    exact ⟨a, ha, h⟩
  have hV : ∀ y ∈ T.H, ∀ a ∈ B.atlas, y ∈ a.chart.source → ∃ g : Causal.Flat.lorentz 2, ∀ᶠ z in 𝓝 y, V z = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift z) := by
    intro y hy a ha hya
    obtain ⟨g, hg⟩ := T.lift_near hB hy ha hya
    refine ⟨g, ?_⟩
    filter_upwards [hg] with z hz
    rw [hz.2.2, ← hm a ha z hz.2.1]
  have hne : ∀ y ∈ T.H, V y ≠ 0 := fun y hy => by
    obtain ⟨a, ha, hya⟩ := hch y hy
    obtain ⟨g, hg⟩ := hV y hy a ha hya
    rw [hg.self_of_nhds]
    exact (LinearEquiv.map_ne_zero_iff _).2 (a.lift_ne y hya)
  let c : LiftedChart Dbl :=
    { chart := T.hypChart
      lift := V
      continuousOn_lift := fun y hy => by
        rw [T.hypChart_source] at hy
        obtain ⟨a, ha, hya⟩ := hch y hy
        obtain ⟨g, hg⟩ := hV y hy a ha hya
        have h1 : ContinuousAt (fun z => (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift z)) y :=
          (LinearMap.continuous_of_finiteDimensional ((g : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)).continuousAt.comp (a.continuousOn_lift.continuousAt (a.chart.open_source.mem_nhds hya))
        exact (h1.congr (hg.mono fun _ h => h.symm)).continuousWithinAt
      lift_ne := fun y hy => hne y (T.hypChart_source ▸ hy)
      lift_eq := fun y hy => by
        have h0 : 0 ≤ √(m y) / √(-Causal.Flat.minkQ (T.devK 0 y : 𝕄)) := by positivity
        show V y = ‖V y‖ • (T.devK 0 y : 𝕄)
        rw [show ‖V y‖ = √(m y) / √(-Causal.Flat.minkQ (T.devK 0 y : 𝕄)) by
          rw [norm_smul, norm_raySphere, mul_one, Real.norm_of_nonneg h0]] }
  have hcs : c.chart.source = T.H := T.hypChart_source
  have hsrc : (c.kConeChart κ).source = suspCone T.H := by rw [LiftedChart.kConeChart_source, hcs]; rfl
  refine ⟨c.kConeChart κ, hsrc, ?_, ?_⟩
  · rw [LiftedChart.kConeChart_target, show c.chart.target = HS.piece 2 .hypMinus from T.hypChart_target]
  · rintro _ ⟨a, ha, rfl⟩ z ⟨hz, hz'⟩
    rw [hsrc] at hz
    obtain ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩ := hz
    rw [LiftedChart.kConeChart_source] at hz'
    obtain ⟨q, hq, he⟩ := hz'
    obtain rfl := Susp.eq_of_mk_eq_of_pos he hq.2
    obtain ⟨g, hg⟩ := hV _ hy a ha hq.1
    exact ⟨kLinGroup κ 2 g, LiftedChart.kConeChart_eventually_eq κ (a := a) (b := c) hg hr⟩

/-! ## 7. The three statements, and the instance -/

/-- **`ℍ²₋(Σ)`**, in one statement: the only hyperbolic region, regular, an open disc, the domain of a chart of the atlas (the side chart `0`, restricted) onto the whole of `ℍ²₋`. -/
structure IsWholePlane : Prop where
  regions : T.double.hypRegions false = {T.H} ∧ T.double.hypRegions true = ∅
  regular : Disjoint T.H T.double.sing
  disk : IsOpenDisk T.H
  chart_mem : T.devK 0 ∈ T.double.atlas ∧ T.H ⊆ (T.devK 0).source ∧ ∀ y, T.hypChart y = T.devK 0 y
  chart : T.hypChart.source = T.H ∧ T.hypChart.target = HS.piece 2 .hypMinus ∧ T.double.IsIso (SingularHSStructure.ofHSSurface (HS 2)) T.hypChart

/-- **The past hyperbolic region is `ℍ²`, the whole of it**, for every triangle. -/
theorem whole_plane : T.IsWholePlane where
  regions := T.hypRegions_eq
  regular := by have := T.disjoint_sing false; rwa [T.hypPart_false] at this
  disk := T.isOpenDisk_H
  chart_mem := ⟨⟨0, rfl⟩, by rw [T.devK_source]; exact T.H_subset_U, fun _ => rfl⟩
  chart := ⟨T.hypChart_source, T.hypChart_target, T.isIso_hypChart⟩

/-- **The hole**, in one statement: what `GX.GottHole.HoleTriangle.black_hole` says of the de Sitter region `D`, the circle of photons and the reach of `D`; and, in place of its hypotheses on the lifted holonomy, that every developing map of the circle of photons from the side of `H` is onto. -/
structure IsHole : Prop where
  situation : T.double.ThierryHoles
  regions : T.double.dsRegions = {T.D}
  disk : IsOpenDisk T.D
  frontier : frontier T.D = T.photons
  btz : IsBTZOfSign T.double true (vertex 0) ∧ vertex 0 ∈ T.D ∧ ∀ x, T.double.IsBTZLikeAt x ↔ x = vertex 0
  picture : HolePicture T.double false T.D T.H T.photons
  concl : HyphypConcl T.double T.D T.photons
  reach : (∀ b', ∀ H' ∈ T.double.hypRegions b', (closure T.D ∩ closure H').Nonempty → b' = false ∧ H' = T.H) ∧
    ∀ H' C', IsAdjacentAlong T.double T.D H' C' → C' = T.photons
  photons : T.double.photonPart = T.photons ∧ Nonempty (T.photons ≃ₜ Circle) ∧ ∀ i, vertex i ∈ T.photons ↔ i ≠ 0
  onto : (∃ E, IsHypSidePair T.double T.photons T.H false E id) ∧ ∀ E δ, IsHypSidePair T.double T.photons T.H false E δ → Function.Surjective δ
  no_example : ∀ b V K C f, ¬ BlackHole.Example T.double b V K C f

/-- **The hole**, for every triangle. -/
theorem hole : T.IsHole where
  situation := T.thierryHoles
  regions := T.picture.1
  disk := T.picture.2.2.1
  frontier := T.picture.2.2.2
  btz := ⟨T.btzFuture, mem_connectedComponentIn (Or.inr T.vertex_zero_mem), T.isBTZLikeAt_iff_eq⟩
  picture := T.picture.2.1
  concl := BlackHole.hyphypConcl_of_holePicture T.picture.2.1
  reach := ⟨fun _ _ h _ => T.eq_of_mem_hypRegions h, fun _ _ h => T.eq_photons_of_component h.component⟩
  photons := ⟨T.photonPart_eq, T.picture.2.1.adj.circle, T.vertex_mem_photons_iff⟩
  onto := ⟨⟨_, T.circ_pair⟩, fun _ _ h => T.surjective_of_pair h⟩
  no_example := T.neg_example

/-- **The interaction `x` of `e(Σ)`**, in one statement, `B` a lifted structure of `Σ`, `x` the vertex. The clauses on `I±`, `J±` are for `κ = −1` and the own curves of `e(Σ)`, those on the singular set, the lines, the regular closed curves and the chart are for every `κ`. -/
structure IsCollision (B : LiftedSingularHSStructure Dbl) (x : Susp Dbl) : Prop where
  /-- nothing else is singular: the vertex and the three half-lines -/
  sing : ∀ κ : ℝ, (B.kSuspStructure κ).sing = insert x (suspCone {vertex 0} ∪ suspCone {vertex 1} ∪ suspCone {vertex 2})
  /-- the half-lines over `v₁`, `v₂` are light-like singular lines, with the two signs -/
  lightlike : ∀ κ : ℝ, ∀ i, i ≠ 0 → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
    C.HasType (.lightlike false false 2) ∧ C.linkType.degree = 2 ∧ ¬ C.IsRegular ∧ C.IsPositiveGlue ∧ ¬ C.IsPositive ∧
      ∀ r : ℝ≥0, 0 < r → (B.kSuspStructure κ).IsSingLinePointVia (Susp.mk (vertex i, r)) Δ
  /-- the half-line over `v₀` is a future BTZ-like line -/
  btz : ∀ κ : ℝ, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType .btzFuture ∧
    ∀ r : ℝ≥0, 0 < r → (B.kSuspStructure κ).IsSingLinePointVia (Susp.mk (vertex 0, r)) Δ
  interaction : ∀ κ : ℝ, (B.kSuspStructure κ).IsInteraction x
  no_ccc : ∀ κ : ℝ, ¬ (B.kSuspStructure κ).HasRegCCC
  /-- the two light-like lines are in the causal past of `x`, not in its chronological past -/
  past_lines : ∀ i, i ≠ 0 → ∀ r : ℝ≥0, 0 < r → Susp.mk (vertex i, r) ∈ B.ownCausalPast (-1) x \ B.ownChronPast (-1) x
  /-- the past: the cone over `ℍ²₋(Σ)`, without singular point; the cone over its union with the circle of photons -/
  past : B.ownChronPast (-1) x = suspCone T.H ∧ Disjoint (suspCone T.H) (B.kSuspStructure (-1)).sing ∧ B.ownCausalPast (-1) x = insert x (suspCone (T.H ∪ T.photons))
  past_chart : ∀ κ : ℝ, ∃ e : OpenPartialHomeomorph (Susp Dbl) (kModel κ 2), e.source = suspCone T.H ∧
    e.target = {q : kModel κ 2 | (q : KAmb 2) ∈ kSusp κ (HS.piece 2 .hypMinus) \ {kBase 2}} ∧
      ∀ e' ∈ (B.kSuspStructure κ).atlas, ∀ z ∈ e.source ∩ e'.source, ∃ g : kGroup κ 2, ∀ᶠ w in 𝓝 z, e w = g • e' w
  /-- nothing leaves `x` -/
  future : B.ownChronFuture (-1) x = ∅ ∧ B.ownCausalFuture (-1) x = {x}
  /-- the BTZ-like line is space-like -/
  btz_spacelike : ∀ r : ℝ≥0, 0 < r → Susp.mk (vertex 0, r) ∉ B.ownCausalFuture (-1) x ∪ B.ownCausalPast (-1) x
  ball : Nonempty (Susp Dbl ≃ₜ EuclideanSpace ℝ (Fin 3))

/-- **`e(Σ)`: two light-like particles collide and form a black hole.** For every triangle, `Σ` its double, there is a lifted structure `B` of `Σ`, and for every one and every vertex `x` of `e(Σ)`, `IsCollision`. -/
theorem collision : (∃ B : LiftedSingularHSStructure Dbl, B.toSingular = T.double ∧ IsLiftedSingularHSSurface Dbl B) ∧
    ∀ B : LiftedSingularHSStructure Dbl, B.toSingular = T.double → IsLiftedSingularHSSurface Dbl B →
      ∀ x ∈ (Susp.O : Set (Susp Dbl)), T.IsCollision B x := by
  refine ⟨T.isSingularHSSurface.exists_lifted, fun B hB hB' x hx => ?_⟩
  have hs : B.sing = range vertex := by
    have : B.toSingular.sing = T.double.sing := by rw [hB]
    exact this
  have hm : ∀ i, vertex i ∈ B.sing := fun i => hs ▸ mem_range_self i
  have hH : T.double.hypPart false = T.H := T.hypPart_false
  have hbd : ∀ b, B.causPart b = T.double.hypPart b ∪ PhotonSides.bdPart T.double b := fun b => by rw [← hB]; rfl
  have hc1 : B.causPart true = ∅ := by
    rw [hbd, T.hypPart_true, empty_union]
    refine eq_empty_of_forall_notMem fun y hy => ?_
    have h1 := SurgerySlice.bdPart_subset_photonPart _ true hy
    rw [T.photonPart_eq] at h1
    have h2 := T.picture.2.1.sign h1
    exact absurd (PhotonSides.bdPart_sign_unique (SurgerySlice.bdPart_subset_photonPart _ true hy) hy h2) (by decide)
  have hc2 : B.causPart false = T.H ∪ T.photons := by
    rw [hbd, hH]
    congr 1
    exact Subset.antisymm (T.photonPart_eq ▸ SurgerySlice.bdPart_subset_photonPart _ false) T.picture.2.1.sign
  have hO : ∀ (i : Fin 3) (r : ℝ≥0), 0 < r → Susp.mk (vertex i, r) ≠ x := fun i r hr h => by
    have h2 : Susp.mk (vertex i, r) ∈ (Susp.O : Set (Susp Dbl)) := h ▸ hx
    exact hr.ne' h2
  have hcone : ∀ (i : Fin 3) (r : ℝ≥0) (S : Set Dbl), 0 < r → (Susp.mk (vertex i, r) ∈ suspCone S ↔ vertex i ∈ S) := fun i r S hr => by
    rw [LiftedSingularHSStructure.mem_suspCone_iff, Susp.dir_mk_of_pos (q := (vertex i, r)) hr]
    exact and_iff_right hr
  have hvH : ∀ i, vertex i ∉ T.H := fun i h => T.vertex_notMem_hypPart i false (hH ▸ h)
  have hpast : B.ownChronPast (-1) x = suspCone T.H := by rw [LiftedSingularHSStructure.ownChronPast_vertex hB' hx, hB, hH]
  have hcpast : B.ownCausalPast (-1) x = insert x (suspCone (T.H ∪ T.photons)) := by rw [LiftedSingularHSStructure.ownCausalPast_vertex hB' hx, hc2]
  have hcfut : B.ownCausalFuture (-1) x = {x} := by
    rw [LiftedSingularHSStructure.ownCausalFuture_vertex hB' hx, hc1]
    ext y
    refine ⟨fun h => h.resolve_right ?_, Or.inl⟩
    rintro ⟨_, ⟨h, -⟩, -⟩; exact h
  have hsing : ∀ κ : ℝ, (B.kSuspStructure κ).sing = insert x (suspCone {vertex 0} ∪ suspCone {vertex 1} ∪ suspCone {vertex 2}) := fun κ => by
    ext z
    rw [LiftedSingularHSStructure.kSuspStructure_sing, hs]
    constructor
    · rintro (h | ⟨⟨_, r⟩, ⟨⟨i, rfl⟩, -⟩, rfl⟩)
      · exact Or.inl (Susp.eq_of_mem_O h hx)
      · rcases eq_zero_or_pos r with h | h
        · subst h; exact Or.inl (Susp.eq_of_mem_O (Susp.mk_mem_O.2 rfl) hx)
        · right
          fin_cases i
          · exact Or.inl (Or.inl ⟨(vertex 0, r), ⟨rfl, h⟩, rfl⟩)
          · exact Or.inl (Or.inr ⟨(vertex 1, r), ⟨rfl, h⟩, rfl⟩)
          · exact Or.inr ⟨(vertex 2, r), ⟨rfl, h⟩, rfl⟩
    · rintro (rfl | ((⟨⟨_, r⟩, ⟨rfl, -⟩, rfl⟩ | ⟨⟨_, r⟩, ⟨rfl, -⟩, rfl⟩) | ⟨⟨_, r⟩, ⟨rfl, -⟩, rfl⟩))
      · exact Or.inl hx
      all_goals exact Or.inr ⟨_, ⟨mem_range_self _, trivial⟩, rfl⟩
  refine
    { sing := hsing
      lightlike := fun κ i hi => ?_
      btz := fun κ => ?_
      interaction := fun κ => isInteraction_vertex_of_three κ (hm 0) (hm 1) (hm 2) (vertex_injective.ne (by decide))
        (vertex_injective.ne (by decide)) (vertex_injective.ne (by decide)) hx
      no_ccc := fun κ => by rw [LiftedSingularHSStructure.bbslem_CTC_iff_reg, hB]; exact GottHole.no_ccc_double T.toSideTriangle
      past_lines := fun i hi r hr => ⟨?_, ?_⟩
      past := ⟨hpast, ?_, hcpast⟩
      past_chart := fun κ => T.exists_past_chart hB κ
      future := ⟨?_, hcfut⟩
      btz_spacelike := fun r hr => ?_
      ball := ⟨suspHomeoR3 homeoSph2⟩ }
  · obtain ⟨L, _, C, Δ, h1, h2⟩ := BigBangFuture.exists_ray_link hB' κ (hm i)
    rw [hB] at h1
    obtain ⟨L', _, C', hC', -, ht, hd, -, ⟨hg, -⟩, hn, -⟩ := T.isApexLink hi
    have e := hC'.linkType_eq h1
    have hty : C.HasType (.lightlike false false 2) := by rw [GammaLinkCircle.hasType_iff, e]; exact GammaLinkCircle.hasType_iff.1 ht
    refine ⟨L, inferInstance, C, Δ, hty, by rw [e]; exact hd, ?_, ?_, fun hP => hn (h1.isPositive hC' hP), fun r hr => h2 _ ⟨(vertex i, r), ⟨rfl, hr⟩, rfl⟩⟩
    · exact fun hR => hn (h1.isPositive hC' hR.isPositive)
    · exact hC'.isPositiveGlue h1 hg
  · obtain ⟨L, _, C, Δ, h1, h2⟩ := BigBangFuture.exists_ray_link hB' κ (hm 0)
    rw [hB] at h1
    obtain ⟨L', _, C', hC', ht⟩ := T.btzFuture
    refine ⟨L, inferInstance, C, Δ, ?_, fun r hr => h2 _ ⟨(vertex 0, r), ⟨rfl, hr⟩, rfl⟩⟩
    rw [GammaLinkCircle.hasType_iff, hC'.linkType_eq h1]; exact GammaLinkCircle.hasType_iff.1 ht
  · rw [hcpast]
    exact Or.inr ((hcone i r _ hr).2 (Or.inr ((T.vertex_mem_photons_iff i).2 hi)))
  · rw [hpast, hcone i r _ hr]; exact hvH i
  · rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨h0, h1⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hz
    rw [LiftedSingularHSStructure.kSuspStructure_sing, hs] at hz'
    rcases hz' with h | ⟨⟨_, r⟩, ⟨⟨i, rfl⟩, -⟩, rfl⟩
    · exact h0.ne' h
    · rcases eq_zero_or_pos r with h | h
      · subst h; exact lt_irrefl _ h0
      · exact hvH i ((hcone i r _ h).1 hz)
  · rw [LiftedSingularHSStructure.ownChronFuture_vertex hB' hx, hB, T.hypPart_true]
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨_, ⟨h, -⟩, -⟩; exact h
  · rw [hcfut, hcpast]
    rintro (h | h | h)
    · exact hO 0 r hr h
    · exact hO 0 r hr h
    · rcases (hcone 0 r _ hr).1 h with h | h
      · exact hvH 0 h
      · exact (T.vertex_mem_photons_iff 0).1 h rfl

end PhotonTriangle

/-- **The instance**: the triangle `pair`, `v₀ = (0, 1, 0)`, `v₁ = (−√2, 1, −1)`, `v₂ = (−√2, 1, 1)`. On this one object: the vertices and the numbers, `cosh ℓ = 3`; `ℍ²₋(Σ)` a whole `ℍ²`; the hole; the two parabolic momenta and their hyperbolic product; and the collision, for every lifted structure, and there is one. The sphere itself is `pair_sphere`. -/
theorem pair_hole : (pair.v 0 = mink3 0 1 0 ∧ pair.v 1 = mink3 (-√2) 1 (-1) ∧ pair.v 2 = mink3 (-√2) 1 1) ∧ cosh pair.rap = 3 ∧
    IsSingularHSSurface Dbl pair.double ∧ (pair.double.IsPositiveGlue ∧ ¬ pair.double.IsPositive) ∧
    pair.IsWholePlane ∧ pair.IsHole ∧
    (pair.chg 2 1 = pair.chg 0 1 * pair.chg 2 0 ∧ PhotonTriangle.IsParabolicLin (pair.chg 2 0) ∧ PhotonTriangle.IsParabolicLin (pair.chg 0 1) ∧
      ∃ g : Causal.Flat.lorentz 2, pair.chg 2 1 = g * HS.boost (d := 2) 1 (2 * pair.rap) * g⁻¹) ∧
    (Susp.O : Set (Susp Dbl)).Nonempty ∧ (∃ B : LiftedSingularHSStructure Dbl, B.toSingular = pair.double ∧ IsLiftedSingularHSSurface Dbl B) ∧
    ∀ B : LiftedSingularHSStructure Dbl, B.toSingular = pair.double → IsLiftedSingularHSSurface Dbl B →
      ∀ x ∈ (Susp.O : Set (Susp Dbl)), pair.IsCollision B x := by
  obtain ⟨a, -, -, -, b, -⟩ := pair_sphere
  obtain ⟨m1, m2, m3, -, m4⟩ := pair.momentum
  exact ⟨a, b.2.2.2, pair.isSingularHSSurface, ⟨pair.isPositiveGlue, pair.neg_isPositive⟩, pair.whole_plane, pair.hole, ⟨m1, m2.2, m3.2, m4⟩,
    ⟨Susp.mk (vertex 0, 0), Susp.mk_mem_O.2 rfl⟩, pair.collision⟩

end GX.PhotonPair
