import GX.BTZ.AbsMaxPrinted
import GX.BTZ.EGeZeroBluntInside
import GX.BTZ.EGeZeroRegComplete

/-!
# btz § 5.4, Step 2 of l.1582, first half: `M₁` is Cauchy-complete, for every `𝔼_{≥0}`-manifold

`papers/btz/legacy/labeled/BTZ_1.tex`. Target `T-btz-cauchy-step2-surface`; the route is that of the audit of `T-btz-cauchy-spear-m0`. 0 `sorry`, standard axioms, no
hypothesis stands for a theorem. No label is claimed here: this is a step of the proof of (i) ⇒ (iii); the theorem is in `EGeZeroConservation.lean`.

> Since every BTZ-line $\Delta$ of $M_1$ admits a spear neighborhood $\S_{\Delta}$, […] Lemmas […] allow to construct a Cauchy-surface $\Sigma_1$ of $M_1$ by replacing
> pieces of a complete Cauchy-surface of $M_0$ inside each spear neighborhood by a compact piece cutting the BTZ line. This operation preserve metric completeness and
> using again Corollary \ref{cor:intersect} we see that $\Sigma_1$ is a Cauchy-surface, $M_1$ is thus Cauchy-complete. (l.1608–1609)

## Main declarations

* `exists_capped`: `Σ₀` a smooth space-like complete Cauchy surface of `M₀ = reg_{>0}(M₁)`, `M₀` Cauchy-maximal, `M₁` a maximal BTZ-extension of `M₀`. There is a smooth
  space-like complete Cauchy surface `Σ₁` of `M₁` that is `Σ₀` off disjoint, locally finite spear neighbourhoods of radii at most `ε`, one around each BTZ line, and near
  each massive point; it cuts each BTZ line once, where it is `τ` = constant in a chart into `𝔼₀`, and is compact in each spear.
* `isSmoothCauchyComplete_of_btz`: so `M₁` is Cauchy-complete in the strong sense of DEC-365.
* `CapSpear`, `CapFamily.cap`: the cap in one spear, and `Σ₁`. `isCauchySurface_cap`, `isSpacelikeSurface_cap`, `isSurface_cap`, `isMetricallyComplete_cap`: the four
  properties, for any such family of spears.
* `exists_width`: a cusp of a complete surface has a part `ρ ≤ r ≤ R` of width at least `1`.
* `isSurfaceAt_map`: « smooth surface » is carried by an open embedding that is a morphism; `edist_le_of_part`; `exists_crossing`.
* `exists_instance`: all the hypotheses at once, with a massive point of any angle `α ≠ 2π` on `Σ₀` and a BTZ line in `M₁`.

## The proof

The spears `𝒮_b` are those of Step 1 (`GX.EGeZeroBluntInside.exists_cuspSpears`): in each, `Σ₀` is a graph `τ`, smooth, space-like, `τ → +∞` at the axis.

1. **Width.** For each `b` there is `ρ < R` such that the circles of radii `R` and `ρ` of `Σ₀` are at distance at least `1`. If not, the distances of the circles of
   radii `R/2^k` have a sum at most `1`, each curve from the first to the `k`-th crossing the others; two points of the circle of radius `r` are at distance at most
   `πr`, whatever `τ` is, since `ds² = |dz|²` where `dr = 0`. So points of these circles make a Cauchy sequence, and it goes up to `+∞` along the axis.
2. **The cap** is `T = φ ∘ τ`, with `φ` the identity below a level `c` that is above `τ` on `ρ ≤ r ≤ R`, constant above `c + 1`, `0 ≤ φ′ ≤ 1` (`GX.BTZCuspCap.capC`):
   smooth at the centre too, space-like, `T ≤ τ`, equal to `τ` for `r ≥ ρ`, above the head; the height above it increases along `≼`.
3. **Cauchy.** Acausal: a causal curve from a point of a cap stays in the tube `r ≤ ρ`, where the height increases, or leaves it by the shaft, on or above `Σ₀`
   (`stay_or_exit`); each point of `Σ₁` that is not BTZ is before a point of `Σ₀`, which is acausal. Met by each inextensible curve: a curve with a point of `M₀` crosses
   `Σ₀`; if it does so in a tube it is above the cap, and its past, in the spear since the head is below the cap, would stay in a compact set if it did not meet it. A curve
   on a BTZ line meets some Cauchy surface of `M₁` on the axis of a spear, and then the cap, in its past or in its future.
4. **Complete.** Let `x_k` be a Cauchy sequence of `Σ₁`, with `d(x_k, x_l) < 1/4` for `k, l ≥ N`. If `x_N` is at distance less than `1/2` of the cap of `𝒮_b`, all
   the `x_k`, `k ≥ N`, are in `𝒮_b`, by 1, and `Σ₁ ∩ 𝒮_b` is compact. If not, the short curves that join them are off the tubes, where `Σ₁` is `Σ₀`: the sequence is
   Cauchy in `Σ₀`.

No path is changed, and no sum over the BTZ lines is made: they can be infinitely many, with any radii.

## Hypothesis checklist

| paper | here |
|---|---|
| `M₀` a globally hyperbolic `𝔼_{>0}`-manifold (l.1595) | ✓ connected or not. ⚠ reading (DEC-358): causal, with compact diamonds, in `IsBTZEmbedding` |
| `M₀` Cauchy-complete (l.227) | ✓ `Σ₀` is smooth at the massive points too, in the hypothesis and for `Σ₁` (DEC-365 (a), (b)) |
| `M₀` Cauchy-maximal (l.233–234) | ✓ `GX.E0Class.IsCauchyMaximal`; it serves for the spears of Step 1 only |
| `M₁` the maximal BTZ-extension of `M₀` | ✓ any BTZ-embedding `ι : M₀ → M₁` with `M₁` BTZ-maximal (DEC-362 (b)) |
| spear neighbourhoods (l.611–620) | ✓ `GX.EGeZeroSpears.IsSpearNbhd` (DEC-361) |

## SCOPE (disclosed)

* That `M₁` is Cauchy-maximal, `M₂ = M₁`, is in `EGeZeroConservation.lean`.
* « Space-like » is asked at the regular points only (DEC-365 (c)). At a massive point `Σ₁` is `Σ₀`; at a BTZ point it is `τ` = constant (last clause of
  `exists_capped`), and that this is space-like for the closed cones of l.568 is by hand.
* The carriers are in `Type`, as in `IsCauchyMaximal`. The instance given is not connected; `GX.EGeZeroConservation.exists_instance_infinite` has infinitely many BTZ lines.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace MeasureTheory
open scoped Real ContDiff ENNReal NNReal

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2
/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

namespace EGeZeroCaps

open EGeZeroBridge IsomFamily SingSubmanifold EGeZeroCausality EGeZeroBluntInside
open EGeZeroSpears (none_ne_twoPi)
open CuspCauchy (IsSpacelikeSurface IsMetricallyComplete Len LipNear dr flatAt IsSmoothCauchySurface)
open Causal.Flat (localDensity localLength LocLipAt)
open BTZCuspCap (capC cutFn cutTop)
open EGeZeroAddParam (IsSurface IsSurfaceAt)

universe u v w

/-! ## 1. The cap in one spear -/

section Cap

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {S : Set M}

/-- **A spear with a cusp of `S`, and where to cut it**: the cusp is kept over `ρ ≤ r ≤ R`, where it is below the level `c`. -/
structure CapSpear (S : Set M) where
  /-- The spear, and the cusp of `S` in it. -/
  Q : CuspSpear S
  /-- The radius of the cap. -/
  ρ : ℝ
  /-- The level of the cap. -/
  c : ℝ
  ρ_pos : 0 < ρ
  ρ_lt : ρ < Q.R
  low : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ Q.R → Q.τ z < c
  high : Q.v + Q.R / 2 < c

namespace CapSpear

variable (D : CapSpear S)

/-- The cap, a function on the disc: `φ ∘ τ`, with `φ` the identity below the level `c`, constant above `c + 1`, and `0 ≤ φ′ ≤ 1`. -/
noncomputable def T : ℂ → ℝ := capC D.c D.Q.τ

theorem T_of_ne {z : ℂ} (h : z ≠ 0) : D.T z = cutFn D.c (D.Q.τ z) := if_neg h

theorem T_zero : D.T 0 = cutTop D.c := if_pos rfl

theorem T_le {z : ℂ} (h : z ≠ 0) : D.T z ≤ D.Q.τ z := by rw [D.T_of_ne h]; exact BTZCuspCap.cutFn_le _ _

theorem T_eq {z : ℂ} (h : D.ρ ≤ ‖z‖) (h' : ‖z‖ ≤ D.Q.R) : D.T z = D.Q.τ z := by
  rw [D.T_of_ne (norm_pos_iff.1 (D.ρ_pos.trans_le h))]; exact BTZCuspCap.cutFn_of_le (D.low z h h').le

/-- The cap is above the rim of the head. -/
theorem above {z : ℂ} (h : ‖z‖ ≤ D.Q.R) : D.Q.v + D.Q.R / 2 < D.T z := by
  by_cases h0 : z = 0
  · rw [h0, D.T_zero]; exact D.high.trans_le (BTZCuspCap.le_cutTop _)
  · rw [D.T_of_ne h0]
    exact (lt_min (D.Q.above z (norm_pos_iff.2 h0) h) D.high).trans_le (BTZCuspCap.min_le_cutFn _ _)

/-- Near the axis the cap is horizontal. -/
theorem eventually_T_eq : ∀ᶠ z in 𝓝 (0 : ℂ), D.T z = cutTop D.c := by
  filter_upwards [eventually_nhdsWithin_iff.1 (D.Q.tendsto.eventually (eventually_ge_atTop (D.c + 1)))] with z hz
  by_cases h0 : z = 0
  · rw [h0, D.T_zero]
  · rw [D.T_of_ne h0]; exact BTZCuspCap.cutFn_of_ge (hz h0)

/-- **The cap is smooth**, at the centre too. -/
theorem contDiffAt_T {z : ℂ} (h : ‖z‖ ≤ D.Q.R) : ContDiffAt ℝ ∞ D.T z := by
  by_cases h0 : z = 0
  · rw [h0]
    exact (contDiffAt_const (c := cutTop D.c)).congr_of_eventuallyEq D.eventually_T_eq
  · refine (((BTZCuspCap.contDiff_cutFn (n := ⊤) D.c).contDiffAt).comp z (D.Q.smooth z (norm_pos_iff.2 h0) h)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds h0] with w hw using D.T_of_ne hw

/-- **The cap is space-like** off the centre: `ds²(d(φ ∘ τ), dz) = φ′ ds²(dτ, dz) + (1 − φ′)|dz|²`. -/
theorem ds2_T {z : ℂ} (h0 : z ≠ 0) (h : ‖z‖ ≤ D.Q.R) (t : ℝ) {b : ℂ} (hb : b ≠ 0) : 0 < ds2 none (t, z) (fderiv ℝ D.T z b, b) := by
  have h1 := (D.Q.smooth z (norm_pos_iff.2 h0) h).differentiableAt (by simp)
  have h2 : HasFDerivAt D.T _ z := ((BTZCuspCap.hasDerivAt_cutFn D.c (D.Q.τ z)).comp_hasFDerivAt z h1.hasFDerivAt).congr_of_eventuallyEq (by
    filter_upwards [isOpen_ne.mem_nhds h0] with w hw using D.T_of_ne hw)
  have h3 := D.Q.spacelike z (norm_pos_iff.2 h0) h b hb
  rw [CuspCauchy.ds2_none h0] at h3 ⊢
  rw [h2.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h3 ⊢
  set a := Real.smoothTransition (D.Q.τ z - D.c)
  have h4 : 0 ≤ a := Real.smoothTransition.nonneg _
  have h5 : a ≤ 1 := Real.smoothTransition.le_one _
  have h6 : 0 < ‖b‖ ^ 2 := by have := norm_pos_iff.2 hb; positivity
  rcases h5.lt_or_eq with h7 | h7
  · nlinarith [mul_pos (sub_pos.2 h7) h3, mul_nonneg h4 h6.le]
  · rw [h7]; simpa using h6

/-- **The height above the cap increases strictly along `≼`**, from the axis too. -/
theorem height_lt {x y : E0} (h : E0.Le x y) (hy : E0.rad y ≤ D.Q.R) (hne : x ≠ y) : x.1 - D.T x.2 < y.1 - D.T y.2 := by
  have h1 : BTZCuspCap.HeightIncr (BTZCuspCap.polarFn D.Q.τ) D.Q.R := CuspCauchy.heightIncr_of_ds2
    (fun z h0 hz => (D.Q.smooth z (norm_pos_iff.2 h0) hz).differentiableAt (by simp)) fun z h0 hz => D.Q.spacelike z (norm_pos_iff.2 h0) hz
  have h2 := BTZCuspCap.height_capOf_lt (BTZCuspCap.isCut_cutFn D.c) h1 h hy hne
  have h3 : E0Surgery.height (BTZCuspCap.polarFn D.T) = E0Surgery.height (BTZCuspCap.capOf (cutFn D.c) (cutTop D.c) (BTZCuspCap.polarFn D.Q.τ)) :=
    BTZCuspCap.height_congr fun p hp => BTZCuspCap.polarFn_capC hp
  rwa [← h3, BTZCuspCap.height_polarFn, BTZCuspCap.height_polarFn] at h2

/-- The closed spear of radius `ρ`. -/
def tube : Set M := D.Q.e.symm '' E0Spear.spear D.Q.v D.ρ

theorem R_pos : 0 < D.Q.R := D.Q.R_pos

theorem tube_sub : E0Spear.spear D.Q.v D.ρ ⊆ E0Spear.spear D.Q.v D.Q.R := CuspCauchy.spear_mono D.ρ_lt.le

theorem tube_subset : D.tube ⊆ D.Q.body := image_mono D.tube_sub

theorem mem_body {y : M} : y ∈ D.Q.body ↔ y ∈ D.Q.e.source ∧ D.Q.e y ∈ E0Spear.spear D.Q.v D.Q.R := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨D.Q.e.map_target (D.Q.subset hx), by rw [D.Q.e.right_inv (D.Q.subset hx)]; exact hx⟩
  · exact fun h => ⟨_, h.2, D.Q.e.left_inv h.1⟩

theorem mem_tube {y : M} : y ∈ D.tube ↔ y ∈ D.Q.e.source ∧ D.Q.e y ∈ E0Spear.spear D.Q.v D.ρ := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have := D.Q.subset (D.tube_sub hx)
    exact ⟨D.Q.e.map_target this, by rw [D.Q.e.right_inv this]; exact hx⟩
  · exact fun h => ⟨_, h.2, D.Q.e.left_inv h.1⟩

theorem mem_tube_of_body {y : M} (h : y ∈ D.Q.body) : y ∈ D.tube ↔ ‖(D.Q.e y).2‖ ≤ D.ρ := by
  rw [D.mem_tube]; exact ⟨fun h' => h'.2.2, fun h' => ⟨(D.mem_body.1 h).1, (D.mem_body.1 h).2.1, h'⟩⟩

theorem graph_mem_spear {z : ℂ} (h : ‖z‖ ≤ D.Q.R) {t : ℝ} (ht : D.T z ≤ t) : ((t, z) : E0) ∈ E0Spear.spear D.Q.v D.Q.R :=
  mem_spear_vert h (by linarith [D.above h])

theorem mem_iff {y : M} (h : y ∈ D.Q.body) : y ∈ S ↔ (D.Q.e y).2 ≠ 0 ∧ (D.Q.e y).1 = D.Q.τ (D.Q.e y).2 := by
  have := D.Q.graph _ (D.mem_body.1 h).2
  rwa [D.Q.e.left_inv (D.mem_body.1 h).1] at this

theorem mem_sing0_iff {y : M} (h : y ∈ D.Q.body) : y ∈ singType M 0 ↔ (D.Q.e y).2 = 0 := by
  have := mem_singType_chart D.Q.isEChart (D.Q.e.map_source (D.mem_body.1 h).1)
  rwa [D.Q.e.left_inv (D.mem_body.1 h).1] at this

/-- The interior of the spear. -/
def inn : Set M := spIn D.Q.e D.Q.v D.Q.R

theorem isOpen_inn : IsOpen D.inn := isOpen_spIn _ _ _

theorem inn_subset : D.inn ⊆ D.Q.body := fun _ h => D.mem_body.2 ⟨h.1, h.2.1.le, h.2.2.le⟩

/-- A point of the spear on or above the cap, not on the shaft, is in the interior. -/
theorem mem_inn {y : M} (h : y ∈ D.Q.body) (h1 : ‖(D.Q.e y).2‖ < D.Q.R) (h2 : D.T (D.Q.e y).2 ≤ (D.Q.e y).1) : y ∈ D.inn := by
  refine ⟨(D.mem_body.1 h).1, ?_, h1⟩
  have := D.above h1.le
  simp only [E0.fcoord, E0.rad]; linarith

theorem continuousOn_T : ContinuousOn D.T (Metric.closedBall 0 D.Q.R) := fun z hz =>
  (D.contDiffAt_T (by simpa using hz)).continuousAt.continuousWithinAt

/-- The part of a spear above the cap, below a level, is compact. -/
theorem isCompact_above {r : ℝ} (hr : r ≤ D.Q.R) (A : ℝ) : IsCompact (D.Q.e.symm '' (E0Spear.spear D.Q.v r ∩ {x | D.T x.2 ≤ x.1} ∩ {x | x.1 ≤ A})) := by
  have h1 : IsClosed (E0Spear.spear D.Q.v r ∩ {x | D.T x.2 ≤ x.1}) := by
    have h2 : ContinuousOn (fun x : E0 => x.1 - D.T x.2) (E0Spear.spear D.Q.v r) :=
      continuous_fst.continuousOn.sub (D.continuousOn_T.comp continuous_snd.continuousOn fun x hx => mem_closedBall_zero_iff.2 (hx.2.trans hr))
    have h3 := h2.preimage_isClosed_of_isClosed (E0Spear.isClosed_spear _ _) (isClosed_Ici (a := (0 : ℝ)))
    convert h3 using 1
    ext x; simp [sub_nonneg]
  have h2 : IsCompact (E0Spear.spear D.Q.v r ∩ {x | D.T x.2 ≤ x.1} ∩ {x | x.1 ≤ A}) := by
    have := (E0Spear.isCompact_spear_inter_le D.Q.v r A).inter_right h1
    convert this using 1
    ext x; simp only [mem_inter_iff, mem_setOf_eq]; tauto
  exact h2.image_of_continuousOn (D.Q.e.continuousOn_symm.mono fun x hx => D.Q.subset (CuspCauchy.spear_mono hr hx.1.1))

end CapSpear

/-- **Any level is good if it is high enough**: the caps exist, with any radius `ρ < R`. -/
theorem exists_capSpear (Q : CuspSpear S) {ρ : ℝ} (h : 0 < ρ) (h' : ρ < Q.R) : ∃ D : CapSpear S, D.Q = Q ∧ D.ρ = ρ := by
  obtain ⟨c₀, hc⟩ := BTZCuspCap.exists_level_disc (T := Q.τ) (ε := ρ) (R := Q.R) fun z hz =>
    (Q.smooth z (h.trans_le hz.1) hz.2).continuousAt.continuousWithinAt
  exact ⟨⟨Q, ρ, max c₀ (Q.v + Q.R / 2 + 1), h, h', hc _ (le_max_left _ _), lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩, rfl, rfl⟩

/-! ## 2. The capped surface -/

/-- Disjoint, locally finite spears with caps. -/
structure CapFamily (S : Set M) where
  /-- The indices. -/
  ι : Type
  /-- The spears. -/
  D : ι → CapSpear S
  disjoint : Pairwise fun i j => Disjoint (D i).Q.body (D j).Q.body
  locallyFinite : LocallyFinite fun i => (D i).Q.body

namespace CapFamily

variable (F : CapFamily S)

/-- **`Σ₁`** (l.1608–1609): `S` off the spears of radii `ρ_i`, the caps in them. -/
def cap : Set M := (S \ ⋃ i, (F.D i).tube) ∪ ⋃ i, {y | y ∈ (F.D i).tube ∧ ((F.D i).Q.e y).1 = (F.D i).T ((F.D i).Q.e y).2}

variable {F}

theorem eq_of_mem {i j : F.ι} {y : M} (h : y ∈ (F.D i).Q.body) (h' : y ∈ (F.D j).Q.body) : i = j := by
  by_contra hne; exact disjoint_left.1 (F.disjoint hne) h h'

theorem mem_cap_of_not_tube {y : M} (h : y ∉ ⋃ i, (F.D i).tube) : y ∈ F.cap ↔ y ∈ S := by
  constructor
  · rintro (h1 | h1)
    · exact h1.1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact absurd (mem_iUnion.2 ⟨i, hi.1⟩) h
  · exact fun h1 => Or.inl ⟨h1, h⟩

theorem mem_cap_of_tube {i : F.ι} {y : M} (h : y ∈ (F.D i).tube) : y ∈ F.cap ↔ ((F.D i).Q.e y).1 = (F.D i).T ((F.D i).Q.e y).2 := by
  constructor
  · rintro (h1 | h1)
    · exact absurd (mem_iUnion.2 ⟨i, h⟩) h1.2
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h1
      obtain rfl := eq_of_mem ((F.D i).tube_subset h) ((F.D j).tube_subset hj.1)
      exact hj.2
  · exact fun h1 => Or.inr (mem_iUnion.2 ⟨i, h, h1⟩)

theorem notMem_tubes {i : F.ι} {y : M} (h : y ∈ (F.D i).Q.body) (h' : (F.D i).ρ < ‖((F.D i).Q.e y).2‖) : y ∉ ⋃ i, (F.D i).tube := fun h1 => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 h1
  obtain rfl := eq_of_mem h ((F.D j).tube_subset hj)
  exact absurd (((F.D i).mem_tube_of_body h).1 hj) (not_le.2 h')

/-- In each spear `Σ₁` is the graph of `φ ∘ τ` over the whole closed disc. -/
theorem mem_cap_of_body {i : F.ι} {y : M} (h : y ∈ (F.D i).Q.body) : y ∈ F.cap ↔ ((F.D i).Q.e y).1 = (F.D i).T ((F.D i).Q.e y).2 := by
  by_cases h1 : y ∈ (F.D i).tube
  · exact mem_cap_of_tube h1
  · have h2 := not_le.1 (mt ((F.D i).mem_tube_of_body h).2 h1)
    rw [mem_cap_of_not_tube (notMem_tubes h h2), (F.D i).mem_iff h, (F.D i).T_eq h2.le ((F.D i).mem_body.1 h).2.2]
    exact and_iff_right (norm_pos_iff.1 ((F.D i).ρ_pos.trans h2))

/-- Over the annulus `ρ ≤ r ≤ R` nothing is changed. -/
theorem mem_cap_iff_of_annulus {i : F.ι} {y : M} (h : y ∈ (F.D i).Q.body) (h' : (F.D i).ρ ≤ ‖((F.D i).Q.e y).2‖) : y ∈ F.cap ↔ y ∈ S := by
  rw [mem_cap_of_body h, (F.D i).mem_iff h, (F.D i).T_eq h' ((F.D i).mem_body.1 h).2.2]
  exact (and_iff_right (norm_pos_iff.1 ((F.D i).ρ_pos.trans_le h'))).symm

variable {C : Causal.Causality M} (hM : IsSpacetime C) (hG : C.GloballyHyperbolic)
include hM

/-- Vertical lines are causal in `M`. -/
theorem le_vertical (i : F.ι) {s t : ℝ} {z : ℂ} (hz : ‖z‖ ≤ (F.D i).Q.R) (hs : (F.D i).T z ≤ s) (hst : s ≤ t) :
    C.le ⊤ ((F.D i).Q.e.symm (s, z)) ((F.D i).Q.e.symm (t, z)) :=
  le_spear hM (F.D i).Q.isEChart (F.D i).Q.subset ((F.D i).graph_mem_spear hz hs) ((F.D i).graph_mem_spear hz (hs.trans hst)) (EGeZeroBluntSpear.le_vert z hst)

/-- **Each point of `Σ₁` that is not on a BTZ line is before a point of `S`.** -/
theorem exists_le_of_mem {y : M} (h : y ∈ F.cap) (h0 : y ∉ singType M 0) : ∃ x ∈ S, C.le ⊤ y x := by
  by_cases h1 : y ∈ ⋃ i, (F.D i).tube
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    have hb := (F.D i).tube_subset hi
    obtain ⟨h2, h3⟩ := (F.D i).mem_body.1 hb
    have h4 := (mem_cap_of_tube hi).1 h
    have h5 : ((F.D i).Q.e y).2 ≠ 0 := fun h' => h0 (((F.D i).mem_sing0_iff hb).2 h')
    have h6 := (F.D i).T_le h5
    refine ⟨(F.D i).Q.e.symm ((F.D i).Q.τ ((F.D i).Q.e y).2, ((F.D i).Q.e y).2), ((F.D i).Q.graph _ ((F.D i).graph_mem_spear h3.2 h6)).2 ⟨h5, rfl⟩, ?_⟩
    have h7 := le_vertical hM i h3.2 (le_refl _) h6
    rwa [← h4, show (((F.D i).Q.e y).1, ((F.D i).Q.e y).2) = (F.D i).Q.e y from rfl, (F.D i).Q.e.left_inv h2] at h7
  · exact ⟨y, (mem_cap_of_not_tube h1).1 h, C.le_refl trivial⟩

include hG

theorem isClosed_tube (i : F.ι) : IsClosed (F.D i).tube :=
  CuspCauchy.isClosed_image_spear hM hG (F.D i).Q.isEChart (F.D i).ρ_pos ((F.D i).tube_sub.trans (F.D i).Q.subset)

theorem isClosed_body (i : F.ι) : IsClosed (F.D i).Q.body :=
  CuspCauchy.isClosed_image_spear hM hG (F.D i).Q.isEChart (F.D i).R_pos (F.D i).Q.subset

theorem isClosed_tubes : IsClosed (⋃ i, (F.D i).tube) :=
  (F.locallyFinite.subset fun i => (F.D i).tube_subset).isClosed_iUnion fun i => isClosed_tube hM hG i

/-- Off the tubes `Σ₁` is `S`, near each point. -/
theorem eventually_cap_iff {x : M} (hx : x ∉ ⋃ i, (F.D i).tube) : ∀ᶠ y in 𝓝 x, y ∈ F.cap ↔ y ∈ S := by
  filter_upwards [(isClosed_tubes hM hG).isOpen_compl.mem_nhds hx] with y hy using mem_cap_of_not_tube hy

/-! ## 3. `Σ₁` is a Cauchy surface -/

/-- **A causal curve that starts in the tube stays in it, or leaves it by the shaft.** -/
theorem stay_or_exit (i : F.ι) {c : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hc : C.CausalCurveOn ⊤ c a b) (ha : c a ∈ (F.D i).tube) :
    ∃ t ∈ Icc a b, (t = b ∨ ‖((F.D i).Q.e (c t)).2‖ = (F.D i).ρ) ∧ c t ∈ (F.D i).tube ∧ E0.Le ((F.D i).Q.e (c a)) ((F.D i).Q.e (c t)) := by
  have hcont : ContinuousOn c (Icc a b) := hc.continuousOn C.isRelFamily_le
  have hle : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, c s ∈ (F.D i).tube) → E0.Le ((F.D i).Q.e (c a)) ((F.D i).Q.e (c t)) := fun t ht h =>
    CuspCauchy.le_of_curve hM (F.D i).Q.isEChart ht.1 (Causal.CurveOn.restrict hc le_rfl ht.2 le_rfl fun _ _ => trivial) fun s hs => ((F.D i).mem_tube.1 (h s hs)).1
  by_cases hex : ∃ t ∈ Icc a b, (∀ s ∈ Icc a t, c s ∈ (F.D i).tube) ∧ ‖((F.D i).Q.e (c t)).2‖ = (F.D i).ρ
  · obtain ⟨t, ht, h1, h2⟩ := hex
    exact ⟨t, ht, Or.inr h2, h1 t (right_mem_Icc.2 ht.1), hle t ht h1⟩
  push Not at hex
  have hall : Icc a b ⊆ {t | c t ∈ (F.D i).tube} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ?_ ha fun t ht h1 => ?_
    · rw [inter_comm]; exact hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_tube hM hG i)
    have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    obtain ⟨h2, h3⟩ := (F.D i).mem_tube.1 (h1 (right_mem_Icc.2 ht.1))
    have h4 : ‖((F.D i).Q.e (c t)).2‖ < (F.D i).ρ := lt_of_le_of_ne h3.2 (hex t ht' h1)
    have h5 : 𝓝[>] t ≤ 𝓝[Icc a b] t :=
      (nhdsWithin_Ioc_eq_nhdsGT ht.2).symm.le.trans (nhdsWithin_mono _ fun s hs' => ⟨ht.1.trans hs'.1.le, hs'.2⟩)
    have h6 : ∀ᶠ s in 𝓝[>] t, c s ∈ (F.D i).Q.e.source ∧ ‖((F.D i).Q.e (c s)).2‖ < (F.D i).ρ := by
      have h7 : ∀ᶠ y in 𝓝 (c t), ‖((F.D i).Q.e y).2‖ < (F.D i).ρ := ((F.D i).Q.e.continuousAt h2).snd.norm.eventually (gt_mem_nhds h4)
      exact h5 ((hcont t ht').eventually (Filter.Eventually.and (p := fun y => y ∈ (F.D i).Q.e.source) ((F.D i).Q.e.open_source.mem_nhds h2) h7))
    obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h6
    filter_upwards [Ioo_mem_nhdsGT (lt_min hu ht.2)] with s hs
    have hs1 : s ∈ Ioo t u := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    refine (F.D i).mem_tube.2 ⟨(hu' hs1).1, ?_, (hu' hs1).2.le⟩
    refine h3.1.trans (E0SpearCurves.fcoord_le_of_le (CuspCauchy.le_of_curve hM (F.D i).Q.isEChart hs.1.le
      (Causal.CurveOn.restrict hc ht.1 (hs.2.le.trans (min_le_right _ _)) le_rfl fun _ _ => trivial) fun r hr => ?_))
    rcases hr.1.eq_or_lt with h7 | h7
    · rw [← h7]; exact h2
    · exact (hu' ⟨h7, hr.2.trans_lt hs1.2⟩).1
  exact ⟨b, right_mem_Icc.2 hab, Or.inl rfl, hall (right_mem_Icc.2 hab), hle b (right_mem_Icc.2 hab) hall⟩

/-- **`Σ₁` is acausal**, if `S` is and has no BTZ point. -/
theorem isAcausal_cap (hac : C.IsAcausal S) (hS0 : Disjoint S (singType M 0)) : C.IsAcausal F.cap := by
  have hA := singularFlatAxioms hM
  have hup : ∀ {x y : M}, C.le ⊤ x y → x ∉ singType M 0 → y ∉ singType M 0 := fun h h1 h2 => h1 (hA.mem_sing_zero_of_le h2 h)
  intro x hx y hy hxy
  by_cases h1 : x ∈ ⋃ i, (F.D i).tube
  swap
  · have hxS := (mem_cap_of_not_tube h1).1 hx
    obtain ⟨y', hy', hyy⟩ := exists_le_of_mem hM hy (hup hxy (disjoint_left.1 hS0 hxS))
    obtain rfl := hac x hxS y' hy' (C.le_trans hxy hyy)
    exact hG.1 hxy hyy
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  obtain ⟨c, hc, rfl, rfl⟩ := (hA.causallyArcConnected ⊤ le_top x y).1.1 hxy
  obtain ⟨t, ht, h2, h3, h4⟩ := stay_or_exit hM hG i zero_le_one hc hi
  have hxe := (mem_cap_of_tube hi).1 hx
  have hts := ((F.D i).mem_tube.1 h3).1
  have htb := (F.D i).tube_subset h3
  have hxs := ((F.D i).mem_tube.1 hi).1
  have htR := ((F.D i).mem_body.1 htb).2.2
  -- two points of the spear on the same side of the cap
  have key : ((F.D i).Q.e (c t)).1 ≤ (F.D i).T ((F.D i).Q.e (c t)).2 → c 0 = c t := fun h5 => by
    by_contra hne
    have := (F.D i).height_lt h4 htR fun h6 => hne (by rw [← (F.D i).Q.e.left_inv hxs, h6, (F.D i).Q.e.left_inv hts])
    linarith
  rcases h2 with rfl | h2
  · exact key ((mem_cap_of_tube h3).1 hy).le
  -- the curve leaves by the shaft, above `S`
  have h5 : ((F.D i).Q.e (c t)).2 ≠ 0 := norm_pos_iff.1 (h2 ▸ (F.D i).ρ_pos)
  have h6 : c t ∉ singType M 0 := fun h => h5 (((F.D i).mem_sing0_iff htb).1 h)
  have hty : C.le ⊤ (c t) (c 1) := hc.le_of_le ht.1 ht.2 le_rfl
  obtain ⟨y', hy', hyy⟩ := exists_le_of_mem hM hy (hup hty h6)
  have h7 : (F.D i).T ((F.D i).Q.e (c t)).2 ≤ ((F.D i).Q.e (c t)).1 := by
    by_contra hlt
    have h8 := key (not_le.1 hlt).le
    rw [h8] at hxe; exact (not_le.1 hlt).ne hxe
  have h8 := le_vertical hM i htR (le_refl _) h7
  rw [show (((F.D i).Q.e (c t)).1, ((F.D i).Q.e (c t)).2) = (F.D i).Q.e (c t) from rfl, (F.D i).Q.e.left_inv hts] at h8
  have h9 : (F.D i).Q.e.symm ((F.D i).T ((F.D i).Q.e (c t)).2, ((F.D i).Q.e (c t)).2) ∈ S :=
    ((F.D i).Q.graph _ ((F.D i).graph_mem_spear htR le_rfl)).2 ⟨h5, (F.D i).T_eq h2.ge htR⟩
  have h10 := hac _ h9 y' hy' (C.le_trans h8 (C.le_trans hty hyy))
  have h11 : c t = c 1 := hG.1 hty (C.le_trans hyy (h10 ▸ h8))
  rw [← h11]
  refine key (le_of_eq ?_)
  have h12 : c t = (F.D i).Q.e.symm ((F.D i).T ((F.D i).Q.e (c t)).2, ((F.D i).Q.e (c t)).2) := hG.1 (C.le_trans hty (h10 ▸ hyy)) h8
  have h13 := congrArg (F.D i).Q.e h12
  rw [(F.D i).Q.e.right_inv ((F.D i).Q.subset ((F.D i).graph_mem_spear htR le_rfl))] at h13
  exact congrArg Prod.fst h13

theorem leaves {I : Set ℝ} {c : ℝ → M} (hc : C.Inextensible ⊤ I c) {K : Set M} (hK : IsCompact K) :
    (∃ t₁ ∈ I, ∀ t ∈ I, t₁ ≤ t → c t ∉ K) ∧ ∃ t₁ ∈ I, ∀ t ∈ I, t ≤ t₁ → c t ∉ K := by
  have hA := singularFlatAxioms hM
  haveI := hM.t2
  exact hc.forall_notMem_of_isCompact hA.causallyArcConnected hG.1 (hG.stronglyCausal hA.tarentin)
    (fun x => hG.isClosed_Jplus_singleton hA.tarentin x) (fun x => hG.isClosed_Jminus_singleton hA.tarentin x) hA.Jminus_ne_singleton hA.Jplus_ne_singleton hK

/-- **A curve that is above a cap meets it in its past**: going down it stays in the spear, whose head is below the cap, in a compact part. -/
theorem meets_of_above (i : F.ι) {I : Set ℝ} {c : ℝ → M} (hc : C.Inextensible ⊤ I c) {s : ℝ} (hs : s ∈ I) (h : c s ∈ (F.D i).tube)
    (h' : (F.D i).T ((F.D i).Q.e (c s)).2 ≤ ((F.D i).Q.e (c s)).1) : ∃ t ∈ I, c t ∈ F.cap := by
  by_contra hno
  push Not at hno
  set A := ((F.D i).Q.e (c s)).1 with hA
  haveI := hM.t2
  set K := (F.D i).Q.e.symm '' (E0Spear.spear (F.D i).Q.v (F.D i).ρ ∩ {x | (F.D i).T x.2 ≤ x.1} ∩ {x | x.1 ≤ A}) with hKdef
  have hK : IsCompact K := (F.D i).isCompact_above (F.D i).ρ_lt.le A
  have hmK : ∀ y, y ∈ K ↔ y ∈ (F.D i).tube ∧ (F.D i).T ((F.D i).Q.e y).2 ≤ ((F.D i).Q.e y).1 ∧ ((F.D i).Q.e y).1 ≤ A := fun y => by
    constructor
    · rintro ⟨x, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      rw [(F.D i).Q.e.right_inv ((F.D i).Q.subset ((F.D i).tube_sub h1))]
      exact ⟨⟨x, h1, rfl⟩, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨h4, h5⟩ := (F.D i).mem_tube.1 h1
      exact ⟨_, ⟨⟨h5, h2⟩, h3⟩, (F.D i).Q.e.left_inv h4⟩
  have hstay : ∀ t ∈ I, t ≤ s → c t ∈ K := fun t ht hts => by
    have hcu := hc.1.curve t ht s hs
    have hcont : ContinuousOn c (Icc t s) := hcu.continuousOn C.isRelFamily_le
    refine (IsClosed.Icc_subset_of_forall_exists_lt (s := {u | c u ∈ K}) ?_ ((hmK _).2 ⟨h, h', le_rfl⟩) fun u hu y hy => ?_) (left_mem_Icc.2 hts)
    · rw [inter_comm]; exact hcont.preimage_isClosed_of_isClosed isClosed_Icc hK.isClosed
    obtain ⟨h1, h2⟩ := hu
    obtain ⟨h3, h4, h5⟩ := (hmK _).1 h1
    have hu' : u ∈ Icc t s := ⟨h2.1.le, h2.2⟩
    have huI : u ∈ I := hc.1.ordConnected.out ht hs hu'
    have h6 : (F.D i).T ((F.D i).Q.e (c u)).2 < ((F.D i).Q.e (c u)).1 := lt_of_le_of_ne h4 fun h7 => hno u huI ((mem_cap_of_tube h3).2 h7.symm)
    have h7 := (F.D i).tube_subset h3
    have hrR := ((F.D i).mem_tube.1 h3).2.2.trans_lt (F.D i).ρ_lt
    have h8 := (F.D i).mem_inn h7 hrR h4
    have h9 : ∀ᶠ r in 𝓝[<] u, c r ∈ (F.D i).inn ∧ (F.D i).T ((F.D i).Q.e (c r)).2 < ((F.D i).Q.e (c r)).1 := by
      have h10 : 𝓝[<] u ≤ 𝓝[Icc t s] u :=
        (nhdsWithin_Ico_eq_nhdsLT h2.1).symm.le.trans (nhdsWithin_mono _ fun r hr => ⟨hr.1, hr.2.le.trans h2.2⟩)
      have h11 := (F.D i).Q.e.continuousAt h8.1
      refine h10 ((hcont u hu').eventually (Filter.Eventually.and (p := fun y => y ∈ (F.D i).inn)
        (q := fun y => (F.D i).T ((F.D i).Q.e y).2 < ((F.D i).Q.e y).1) ((F.D i).isOpen_inn.mem_nhds h8) ?_))
      exact ContinuousAt.eventually_lt (((F.D i).contDiffAt_T hrR.le).continuousAt.comp (f := fun y => ((F.D i).Q.e y).2) h11.snd) h11.fst h6
    obtain ⟨l, hl, hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h9
    have hm : max (max y l) t < u := max_lt (max_lt hy hl) h2.1
    obtain ⟨r, hr1, hr2⟩ := exists_between hm
    have hrl : l < r := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hr1
    have hrt : t < r := (le_max_right _ _).trans_lt hr1
    refine ⟨r, (hmK _).2 ?_, ((le_max_left _ _).trans (le_max_left _ _)).trans hr1.le, hr2⟩
    obtain ⟨h12, h13⟩ := hl' ⟨hrl, hr2⟩
    have h14 := CuspCauchy.le_of_curve hM (F.D i).Q.isEChart hr2.le
      (Causal.CurveOn.restrict hcu hrt.le h2.2 le_rfl fun _ _ => trivial) fun x hx => by
        rcases hx.2.eq_or_lt with h15 | h15
        · rw [h15]; exact h8.1
        · exact (hl' ⟨hrl.trans_le hx.1, h15⟩).1.1
    exact ⟨((F.D i).mem_tube_of_body ((F.D i).inn_subset h12)).2 (h14.closed.2.1.trans ((F.D i).mem_tube.1 h3).2.2), h13.le, h14.closed.1.trans h5⟩
  obtain ⟨-, t₁, ht₁, hl⟩ := leaves hM hG hc hK
  have hm : min t₁ s ∈ I := by rcases min_choice t₁ s with h | h <;> rw [h] <;> assumption
  exact hl _ hm (min_le_left _ _) (hstay _ hm (min_le_right _ _))

/-- **A curve on the axis, below the cap, meets it in its future.** -/
theorem meets_of_axis (i : F.ι) {I : Set ℝ} {c : ℝ → M} (hc : C.Inextensible ⊤ I c) (h0 : ∀ t ∈ I, c t ∈ singType M 0) {s : ℝ} (hs : s ∈ I)
    (h : c s ∈ (F.D i).tube) (h' : ((F.D i).Q.e (c s)).1 ≤ (F.D i).T 0) : ∃ t ∈ I, c t ∈ F.cap := by
  by_contra hno
  push Not at hno
  haveI := hM.t2
  set B := (F.D i).T 0 with hB
  set K := (F.D i).Q.e.symm '' (E0Spear.spear (F.D i).Q.v (F.D i).ρ ∩ {x | x.1 ≤ B}) with hKdef
  have hK : IsCompact K := (E0Spear.isCompact_spear_inter_le _ _ _).image_of_continuousOn
    ((F.D i).Q.e.continuousOn_symm.mono fun x hx => (F.D i).Q.subset ((F.D i).tube_sub hx.1))
  have hmK : ∀ y, y ∈ K ↔ y ∈ (F.D i).tube ∧ ((F.D i).Q.e y).1 ≤ B := fun y => by
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [(F.D i).Q.e.right_inv ((F.D i).Q.subset ((F.D i).tube_sub h1))]
      exact ⟨⟨x, h1, rfl⟩, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨h4, h5⟩ := (F.D i).mem_tube.1 h1
      exact ⟨_, ⟨h5, h2⟩, (F.D i).Q.e.left_inv h4⟩
  have hstay : ∀ t ∈ I, s ≤ t → c t ∈ K := fun t ht hst => by
    have hcu := hc.1.curve s hs t ht
    have hcont : ContinuousOn c (Icc s t) := hcu.continuousOn C.isRelFamily_le
    refine (IsClosed.Icc_subset_of_forall_exists_gt (s := {u | c u ∈ K}) ?_ ((hmK _).2 ⟨h, h'⟩) fun u hu y hy => ?_) (right_mem_Icc.2 hst)
    · rw [inter_comm]; exact hcont.preimage_isClosed_of_isClosed isClosed_Icc hK.isClosed
    obtain ⟨h1, h2⟩ := hu
    obtain ⟨h3, h5⟩ := (hmK _).1 h1
    have hu' : u ∈ Icc s t := ⟨h2.1, h2.2.le⟩
    have huI : u ∈ I := hc.1.ordConnected.out hs ht hu'
    have h30 := ((F.D i).mem_sing0_iff ((F.D i).tube_subset h3)).1 (h0 u huI)
    obtain ⟨h31, h32⟩ := (F.D i).mem_tube.1 h3
    have h6 : ((F.D i).Q.e (c u)).1 < B := lt_of_le_of_ne h5 fun h7 => hno u huI ((mem_cap_of_tube h3).2 (by rw [h7, h30]))
    have h9 : ∀ᶠ r in 𝓝[>] u, c r ∈ (F.D i).Q.e.source ∧ ((F.D i).Q.e (c r)).1 < B ∧ ‖((F.D i).Q.e (c r)).2‖ < (F.D i).ρ := by
      have h10 : 𝓝[>] u ≤ 𝓝[Icc s t] u :=
        (nhdsWithin_Ioc_eq_nhdsGT h2.2).symm.le.trans (nhdsWithin_mono _ fun r hr => ⟨h2.1.trans hr.1.le, hr.2⟩)
      have h11 := (F.D i).Q.e.continuousAt h31
      exact h10 ((hcont u hu').eventually (Filter.Eventually.and (p := fun y => y ∈ (F.D i).Q.e.source) ((F.D i).Q.e.open_source.mem_nhds h31) ((h11.fst.eventually (gt_mem_nhds h6)).and
        (h11.snd.norm.eventually (gt_mem_nhds (by simp only [h30, norm_zero]; exact (F.D i).ρ_pos))))))
    obtain ⟨l, hl, hl'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h9
    obtain ⟨r, hr1, hr2⟩ := exists_between (lt_min (lt_min hy hl) h2.2)
    have hrl : r < l := hr2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    refine ⟨r, (hmK _).2 ?_, hr1, hr2.le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    obtain ⟨h12, h13, h14⟩ := hl' ⟨hr1, hrl⟩
    have h15 := CuspCauchy.le_of_curve hM (F.D i).Q.isEChart hr1.le
      (Causal.CurveOn.restrict hcu h2.1 (hr2.le.trans (min_le_right _ _)) le_rfl fun _ _ => trivial) fun x hx => by
        rcases hx.1.eq_or_lt with h16 | h16
        · rw [← h16]; exact h31
        · exact (hl' ⟨h16, hx.2.trans_lt hrl⟩).1
    exact ⟨(F.D i).mem_tube.2 ⟨h12, h32.1.trans (E0SpearCurves.fcoord_le_of_le h15), h14.le⟩, h13.le⟩
  obtain ⟨⟨t₁, ht₁, hl⟩, -⟩ := leaves hM hG hc hK
  have hm : max t₁ s ∈ I := by rcases max_choice t₁ s with h | h <;> rw [h] <;> assumption
  exact hl _ hm (le_max_left _ _) (hstay _ hm (le_max_right _ _))

end CapFamily

end Cap

section Cauchy

variable {M₀ M : Type} [TopologicalSpace M₀] [SingularGXStructure 𝐆 𝐗 M₀] [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M]
  {C₀ : Causal.Causality M₀} {C : Causal.Causality M} {ι : M₀ → M} {S₀ : Set M₀}

/-- **`Σ₁` is a Cauchy surface of `M₁`** (l.1609), if some Cauchy surface of `M₁` meets the BTZ lines in the spears. An inextensible curve that has a point which is not
BTZ crosses `Σ₀`; if it does so in a tube, it is above the cap there. A curve that has none meets the other surface on the axis of a spear. -/
theorem isCauchySurface_cap (h : IsInner C₀ C ⊤ ι) (hS : C₀.IsCauchySurface S₀) (F : CapFamily (ι '' S₀)) {S₁ : Set M} (hS₁ : C.IsCauchySurface S₁)
    (hcov : S₁ ∩ singType M 0 ⊆ ⋃ i, (F.D i).Q.body) : C.IsCauchySurface F.cap := by
  have hM := h.target
  have hG := h.gh_target
  haveI := hM.t2
  have hac0 := EGeZeroTube.isAcausal h.source h.gh_source hS
  have hac : C.IsAcausal (ι '' S₀) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [hac0 a ha b hb ((h.le_iff a b).1 hab)]
  have hS0 : Disjoint (ι '' S₀) (singType M 0) := disjoint_left.2 (by rintro _ ⟨a, -, rfl⟩ h0; exact ((h.mem_range_iff _).1 ⟨a, rfl⟩).2 h0)
  have hacap := CapFamily.isAcausal_cap (F := F) hM hG hac hS0
  intro I c hc
  suffices hex : ∃ s ∈ I, c s ∈ F.cap by
    obtain ⟨s, hs, h1⟩ := hex
    refine ⟨c s, ⟨⟨s, hs, rfl⟩, h1⟩, ?_⟩
    rintro _ ⟨⟨t, ht, rfl⟩, h2⟩
    rcases le_total s t with h' | h'
    · exact (hacap _ h1 _ h2 (hc.1.le_of_le hs ht h')).symm
    · exact hacap _ h2 _ h1 (hc.1.le_of_le ht hs h')
  let B : Opens M := ⟨range ι, h.emb.isOpen_range⟩
  have hB : C.IsCauchySurfaceOn B (ι '' S₀) :=
    (Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff (EGeZeroAbsMax.isEMorphism h.source hM h.mor h.emb.injective) h.emb.injective.injOn (V := ⊤) le_rfl (U := B)
      (by rw [Opens.coe_top, image_univ]; rfl) (subset_univ S₀)).1 hS
  by_cases hmeet : ∃ t₀ ∈ I, c t₀ ∈ B
  · obtain ⟨t₀, ht₀, hB₀⟩ := hmeet
    obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hB _ c
      (Causal.Causality.inextensible_ordConnectedComponent_of_le (U := ⊤) (fun x y h₁ h₂ => hG.1 h₁ h₂) le_top hc ht₀ hB₀)
    have hsI := (ordConnectedComponent_subset hs).1
    by_cases h1 : c s ∈ ⋃ i, (F.D i).tube
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      obtain ⟨h2, h3⟩ := ((F.D i).mem_iff ((F.D i).tube_subset hi)).1 hsS
      exact CapFamily.meets_of_above hM hG i hc hsI hi (by rw [h3]; exact (F.D i).T_le h2)
    · exact ⟨s, hsI, (CapFamily.mem_cap_of_not_tube h1).2 hsS⟩
  · push Not at hmeet
    have h0 : ∀ t ∈ I, c t ∈ singType M 0 := fun t ht => by_contra fun h1 => hmeet t ht ((h.mem_range_iff _).2 ⟨trivial, h1⟩)
    obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hS₁ I c hc
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ⟨hsS, h0 s hs⟩)
    have h2 := ((F.D i).mem_sing0_iff hi).1 (h0 s hs)
    have h3 : c s ∈ (F.D i).tube := ((F.D i).mem_tube_of_body hi).2 (by rw [h2, norm_zero]; exact (F.D i).ρ_pos.le)
    rcases le_total ((F.D i).Q.e (c s)).1 ((F.D i).T 0) with h4 | h4
    · exact CapFamily.meets_of_axis hM hG i hc h0 hs h3 h4
    · exact CapFamily.meets_of_above hM hG i hc hs h3 (by rw [h2]; exact h4)

end Cauchy

/-! ## 4. `Σ₁` is smooth and space-like -/

section Smooth

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {S : Set M} {F : CapFamily S}

/-- **`Σ₁` is space-like, and smooth, at its regular points.** -/
theorem isSpacelikeSurface_cap (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hs : IsSpacelikeSurface ⊤ S) : IsSpacelikeSurface ⊤ F.cap := by
  intro x hx hr
  by_cases h : x ∈ ⋃ i, (F.D i).tube
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    have hb := (F.D i).tube_subset hi
    have h1 := (CapFamily.mem_cap_of_tube hi).1 hx
    obtain ⟨h2, h3⟩ := (F.D i).mem_body.1 hb
    have h4 : ((F.D i).Q.e x).2 ≠ 0 := fun h4 => (((F.D i).mem_sing0_iff hb).2 h4).1 hr
    have h5 := (F.D i).mem_inn hb (((F.D i).mem_tube.1 hi).2.2.trans_lt (F.D i).ρ_lt) h1.ge
    refine CuspCauchy.isSpacelikeAt_of_graph (n := ⊤) le_top (F.D i).Q.isEChart h2 hr h4 ((F.D i).contDiffAt_T h3.2)
      (fun b hb => (F.D i).ds2_T h4 h3.2 ((F.D i).Q.e x).1 hb) ?_
    filter_upwards [(F.D i).isOpen_inn.mem_nhds h5] with y hy using CapFamily.mem_cap_of_body ((F.D i).inn_subset hy)
  · have h1 := CapFamily.eventually_cap_iff hM hG h
    exact (hs x (h1.self_of_nhds.1 hx) hr).congr h1

/-- **`Σ₁` is smooth at every point**, the BTZ and the massive points included: it is `S` off the tubes, and a smooth graph over the whole disc in them. -/
theorem isSurface_cap (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hs : IsSurface ∞ S) : IsSurface ∞ F.cap := by
  intro x hx
  by_cases h : x ∈ ⋃ i, (F.D i).tube
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    have hb := (F.D i).tube_subset hi
    have h1 := (CapFamily.mem_cap_of_tube hi).1 hx
    obtain ⟨h2, h3⟩ := (F.D i).mem_body.1 hb
    have h5 := (F.D i).mem_inn hb (((F.D i).mem_tube.1 hi).2.2.trans_lt (F.D i).ρ_lt) h1.ge
    have h6 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.1 - (F.D i).T q.2) ((F.D i).Q.e x) :=
      contDiffAt_fst.sub (((F.D i).contDiffAt_T h3.2).comp _ contDiffAt_snd)
    refine ⟨none, (F.D i).Q.e, (F.D i).Q.isEChart, h2, _, h6, fun h7 => ?_, ?_⟩
    · have h8 := ((F.D i).contDiffAt_T h3.2).differentiableAt (by simp)
      have h9 : HasFDerivAt (fun q : ℝ × ℂ => q.1 - (F.D i).T q.2) _ ((F.D i).Q.e x) :=
        hasFDerivAt_fst.sub (h8.hasFDerivAt.comp _ hasFDerivAt_snd)
      rw [h9.fderiv] at h7
      have := congrArg (fun L : (ℝ × ℂ) →L[ℝ] ℝ => L (1, 0)) h7
      simp at this
    · filter_upwards [(F.D i).isOpen_inn.mem_nhds h5] with y hy
      rw [CapFamily.mem_cap_of_body ((F.D i).inn_subset hy), sub_eq_zero]
  · have h1 := CapFamily.eventually_cap_iff hM hG h
    exact SmoothCauchy.isSurfaceAt_congr (hs x (h1.self_of_nhds.1 hx)) h1

/-- « Surface of class `C^n` near `y` » is carried by an open embedding that is a morphism. -/
theorem isSurfaceAt_map {X Z : Type} [TopologicalSpace X] [SingularGXStructure 𝐆 𝐗 X] [TopologicalSpace Z] [SingularGXStructure 𝐆 𝐗 Z]
    {n : ℕ∞} (hn : 1 ≤ n) (hZ : IsEGeZeroManifold Z) {f : X → Z} (hf : IsAEMorphism 𝐆 𝐗 f) (ho : IsOpenEmbedding f) {S : Set X} {y : X}
    (h : IsSurfaceAt n S y) : IsSurfaceAt n (f '' S) (f y) := by
  obtain ⟨a, e, he, hx, G, h1, h2, h3⟩ := h
  haveI : Nonempty X := ⟨y⟩
  obtain ⟨e', ⟨b, he'⟩, hy⟩ := IsEGeZeroManifold.exists_chart hZ (f y)
  set κ := ho.toOpenPartialHomeomorph f with hκ
  have hκs : ∀ z, κ.symm (f z) = z := fun z => κ.left_inv (x := z) (by simp [hκ])
  have hD := diffeoAt_charts hf ho.isLocalHomeomorph he he' hx hy
  have hp : (e' ∘ f ∘ e.symm) (e y) = e' (f y) := by simp only [comp_apply]; rw [e.left_inv hx]
  -- the inverse of the change of charts
  let k : ℝ × ℂ → ℝ × ℂ := fun q => e (κ.symm (e'.symm q))
  have hc1 : ContinuousAt (fun q => κ.symm (e'.symm q)) (e' (f y)) := by
    have h4 := e'.continuousAt_symm (e'.map_source hy)
    refine ContinuousAt.comp (g := κ.symm) (f := e'.symm) ?_ h4
    rw [e'.left_inv hy]
    exact κ.continuousAt_symm (by simp [hκ])
  have hv1 : κ.symm (e'.symm (e' (f y))) = y := by rw [e'.left_inv hy, hκs]
  have hkc : ContinuousAt k (e' (f y)) := ContinuousAt.comp (g := e) (f := fun q => κ.symm (e'.symm q)) (by rw [hv1]; exact e.continuousAt hx) hc1
  have hky : k (e' (f y)) = e y := congrArg e hv1
  have hK : DiffeoAt k (e' (f y)) := by
    rw [← hp] at hkc hky ⊢
    refine hD.inverse hkc hky ?_
    rw [hp]
    have h5 : ∀ᶠ q in 𝓝 (e' (f y)), κ.symm (e'.symm q) ∈ e.source := hc1.eventually (by simp only [hv1]; exact e.open_source.mem_nhds hx)
    have h6 : ∀ᶠ q in 𝓝 (e' (f y)), e'.symm q ∈ range f :=
      (e'.continuousAt_symm (e'.map_source hy)).eventually (by rw [e'.left_inv hy]; exact ho.isOpen_range.mem_nhds ⟨y, rfl⟩)
    filter_upwards [h5, h6, e'.open_target.mem_nhds (e'.map_source hy)] with q e1 ⟨z, e2⟩ e3
    simp only [comp_apply, k]
    rw [e.left_inv e1, ← e2, hκs, e2, e'.right_inv e3]
  obtain ⟨h4, L, hL⟩ := hK
  have h1' : ContDiffAt ℝ n G (k (e' (f y))) := by rw [hky]; exact h1
  refine ⟨b, e', he', hy, fun q => G (k q), h1'.comp (e' (f y)) (h4.of_le (by simp)), fun h0 => h2 ?_, ?_⟩
  · have h5 : HasFDerivAt (fun q => G (k q)) _ (e' (f y)) := (h1'.differentiableAt (CuspCauchy.ne_zero_of_one_le hn)).hasFDerivAt.comp (e' (f y)) hL
    rw [h5.fderiv, hky] at h0
    refine ContinuousLinearMap.ext fun w => ?_
    have := congrArg (fun T : (ℝ × ℂ) →L[ℝ] ℝ => T (L.symm w)) h0
    simpa using this
  · rw [← ho.map_nhds_eq, eventually_map]
    filter_upwards [h3, ho.continuous.continuousAt.eventually (e'.open_source.mem_nhds hy)] with z hz hze
    rw [ho.injective.mem_set_image, hz]
    simp only [k]
    rw [e'.left_inv hze, hκs]

end Smooth

/-! ## 5. Lengths -/

section Length

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {S : Set M}

/-- A part of a curve that is in `S` bounds the distance in `S` of its ends. -/
theorem edist_le_of_part {g : ℝ → M} (hg : Continuous g) (hL : ∀ t, LocLipAt flatAt g t) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hS : ∀ t ∈ Icc a b, g t ∈ S) {x y : S} (hx : g a = x) (hy : g b = y) : edist (Len.mk x) (Len.mk y) ≤ localLength flatAt g a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [Subtype.ext (hx.symm.trans hy), edist_self]; exact bot_le
  set h : ℝ → ℝ := fun u => (b - a) * (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) + a with hh
  have h01 : ∀ u, h u ∈ Icc a b := fun u => by
    obtain ⟨h1, h2⟩ := (projIcc (0 : ℝ) 1 zero_le_one u).2
    simp only [hh]; constructor <;> nlinarith
  have hLip : LipschitzWith 1 h := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    simp only [hh]
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos (sub_pos.2 hlt)]
    calc (b - a) * |(projIcc (0 : ℝ) 1 zero_le_one u : ℝ) - projIcc 0 1 zero_le_one v|
        ≤ 1 * |u - v| := mul_le_mul (by linarith) (abs_projIcc_sub_projIcc _) (abs_nonneg _) zero_le_one
      _ = |u - v| := one_mul _
  have key := CuspCauchy.edist_le_of_curve (S := S) (x := x) (y := y) (g := g ∘ h) (hg.comp hLip.continuous) (fun t => hS _ (h01 t))
    (fun t => (hL (h t)).comp_lipschitz hLip) (by simp [hh, projIcc_left, hx]) (by simp [hh, projIcc_right, hy])
  refine key.trans (le_of_eq ?_)
  rw [Causal.Flat.localLength_congr flatAt (c' := fun s => g ((b - a) * s + a)) (fun s hs => by
    simp only [comp_apply, hh, projIcc_of_mem _ ⟨hs.1.le, hs.2.le⟩]), Causal.Flat.localLength_comp_affine flatAt _ (sub_pos.2 hlt)]
  simp

theorem length_split {g : ℝ → M} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    localLength flatAt g a b ≤ localLength flatAt g 0 1 := by
  rw [Causal.Flat.localLength_add flatAt g ha (hab.trans hb), Causal.Flat.localLength_add flatAt g hab hb]
  exact le_add_left le_self_add

variable (Q : CuspSpear S)

theorem mem_body {Q : CuspSpear S} {y : M} : y ∈ Q.body ↔ y ∈ Q.e.source ∧ Q.e y ∈ E0Spear.spear Q.v Q.R := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Q.e.map_target (Q.subset hx), by rw [Q.e.right_inv (Q.subset hx)]; exact hx⟩
  · exact fun h => ⟨_, h.2, Q.e.left_inv h.1⟩

/-- **To enter the spear of radius `r` a curve crosses the circle of radius `r`**, if it stays above the head. -/
theorem exists_crossing {C : Causal.Causality M} (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) {r : ℝ} (hr : 0 < r) (hrR : r ≤ Q.R) {g : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (hv : ∀ t ∈ Icc a b, g t ∈ Q.body → Q.v < E0.fcoord (Q.e (g t)))
    (ha : g a ∈ Q.body → r ≤ ‖(Q.e (g a)).2‖) (hb : g b ∈ Q.body) (hb' : ‖(Q.e (g b)).2‖ ≤ r) : ∃ t ∈ Icc a b, g t ∈ Q.body ∧ ‖(Q.e (g t)).2‖ = r := by
  by_contra hno
  push Not at hno
  have hsub := CuspCauchy.spear_mono (v := Q.v) hrR
  set Z := Q.e.symm '' E0Spear.spear Q.v r with hZ
  have hZm : ∀ y, y ∈ Z ↔ y ∈ Q.body ∧ ‖(Q.e y).2‖ ≤ r := fun y => by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hsub hx, rfl⟩, by rw [Q.e.right_inv (Q.subset (hsub hx))]; exact hx.2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := mem_body.1 h1
      exact ⟨_, ⟨h4.1, h2⟩, Q.e.left_inv h3⟩
  have hZc : IsClosed Z := CuspCauchy.isClosed_image_spear hM hG Q.isEChart hr (hsub.trans Q.subset)
  have h1 : g '' Icc a b ⊆ (spIn Q.e Q.v r)ᶜᶜ := by
    rw [compl_compl]
    refine (isPreconnected_Icc.image g hg).subset_left_of_subset_union (isOpen_spIn _ _ _) hZc.isOpen_compl ?_ ?_ ⟨g b, ⟨b, right_mem_Icc.2 hab, rfl⟩, ?_⟩
    · exact disjoint_left.2 fun y h1 h2 => h2 ((hZm y).2 ⟨mem_body.2 ⟨h1.1, h1.2.1.le, h1.2.2.le.trans hrR⟩, h1.2.2.le⟩)
    · rintro _ ⟨t, ht, rfl⟩
      by_cases h2 : g t ∈ Z
      · obtain ⟨h3, h4⟩ := (hZm _).1 h2
        exact Or.inl ⟨(mem_body.1 h3).1, hv t ht h3, lt_of_le_of_ne h4 (hno t ht h3)⟩
      · exact Or.inr h2
    · exact ⟨(mem_body.1 hb).1, hv b (right_mem_Icc.2 hab) hb, lt_of_le_of_ne hb' (hno b (right_mem_Icc.2 hab) hb)⟩
  rw [compl_compl] at h1
  obtain ⟨h2, h3, h4⟩ := h1 ⟨a, left_mem_Icc.2 hab, rfl⟩
  exact absurd (ha (mem_body.2 ⟨h2, h3.le, h4.le.trans hrR⟩)) (not_le.2 h4)

theorem graph_mem {z : ℂ} (h0 : 0 < ‖z‖) (h1 : ‖z‖ ≤ Q.R) : ((Q.τ z, z) : E0) ∈ E0Spear.spear Q.v Q.R ∧ Q.e.symm (Q.τ z, z) ∈ S := by
  have h2 : ((Q.τ z, z) : E0) ∈ E0Spear.spear Q.v Q.R := mem_spear_vert h1 (by linarith [Q.above z h0 h1])
  exact ⟨h2, (Q.graph _ h2).2 ⟨norm_pos_iff.1 h0, rfl⟩⟩

theorem lt_fcoord {y : M} (hy : y ∈ S) (hb : y ∈ Q.body) : Q.v < E0.fcoord (Q.e y) := by
  obtain ⟨h1, h2⟩ := mem_body.1 hb
  have h3 := Q.graph _ h2
  rw [Q.e.left_inv h1] at h3
  obtain ⟨h4, h5⟩ := h3.1 hy
  have h6 : ‖(Q.e y).2‖ ≤ Q.R := h2.2
  have := Q.above _ (norm_pos_iff.2 h4) h6
  simp only [E0.fcoord, E0.rad]; linarith

end Length

/-! ## 6. The width of a cusp -/

section Width

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {S : Set M} (Q : CuspSpear S)

/-- **Two points of the cusp over the circle of radius `r` are at distance at most `π r`**, however high the cusp is: on a curve of constant `r` the metric is `|dz|²`. -/
theorem edist_circle_le {w w' : ℂ} (h0 : 0 < ‖w‖) (h1 : ‖w'‖ = ‖w‖) (h2 : ‖w‖ ≤ Q.R) {x x' : S} (hx : (x : M) = Q.e.symm (Q.τ w, w))
    (hx' : (x' : M) = Q.e.symm (Q.τ w', w')) : edist (Len.mk x) (Len.mk x') ≤ ENNReal.ofReal (π * ‖w‖) := by
  have hw : w ≠ 0 := norm_pos_iff.1 h0
  set α := Complex.arg (w' / w) with hα
  set sp : ℝ → ℂ := fun s => w * Complex.exp ((α * s : ℝ) * Complex.I) with hsp
  have hnorm : ∀ s, ‖sp s‖ = ‖w‖ := fun s => by simp only [hsp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsp0 : sp 0 = w := by simp [hsp]
  have hsp1 : sp 1 = w' := by
    have h3 := Complex.norm_mul_exp_arg_mul_I (w' / w)
    rw [norm_div, h1, div_self h0.ne', Complex.ofReal_one, one_mul] at h3
    simp only [hsp, mul_one]; rw [h3]; field_simp
  have hd : ∀ s, HasDerivAt sp (sp s * (α * Complex.I)) s := fun s => by
    have h3 : HasDerivAt (fun s : ℝ => ((α * s : ℝ) : ℂ) * Complex.I) ((α : ℂ) * Complex.I) s := by
      have := ((hasDerivAt_id s).const_mul α).ofReal_comp.mul_const Complex.I
      simpa using this
    refine (h3.cexp.const_mul w).congr_deriv ?_
    simp only [hsp]; ring
  have hspc : ContDiff ℝ 1 sp :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (f := fun s : ℝ => α * s) (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp
  have hp : ∀ s, 0 < ‖sp s‖ := fun s => by rw [hnorm]; exact h0
  have hR : ∀ s, ‖sp s‖ ≤ Q.R := fun s => by rw [hnorm]; exact h2
  have hsm := fun s => Q.smooth (sp s) (hp s) (hR s)
  set G : ℝ → ℝ × ℂ := fun t => (Q.τ (sp t), sp t) with hG
  have hGt : ∀ t, G t ∈ Q.e.target := fun t => Q.subset (graph_mem Q (hp t) (hR t)).1
  have hGd : ContDiff ℝ 1 G := contDiff_iff_contDiffAt.2 fun t => (((hsm t).of_le (by exact_mod_cast le_top)).comp t hspc.contDiffAt).prodMk hspc.contDiffAt
  set g : ℝ → M := fun t => Q.e.symm (G t) with hg
  have hgc : Continuous g := Q.e.continuousOn_symm.comp_continuous hGd.continuous hGt
  have heg : ∀ t, Q.e (g t) = G t := fun t => Q.e.right_inv (hGt t)
  have hgs : ∀ t, g t ∈ Q.e.source := fun t => Q.e.map_target (hGt t)
  have hg0 : ∀ t, (Q.e (g t)).2 ≠ 0 := fun t => by rw [heg]; exact norm_pos_iff.1 (hp t)
  have hgr : ∀ t, g t ∈ Reg 𝐆 𝐗 M := fun t => by
    by_contra h; exact hg0 t ((Q.isEChart.mem_sing_iff none_ne_twoPi (hgs t)).1 h)
  have hgL : ∀ t, LocLipAt flatAt g t := fun t => by
    have h3 : LipNear (fun s : ℝ => s) t := ⟨1, one_pos, 1, LipschitzWith.id.lipschitzOnWith⟩
    exact (CuspCauchy.locLipAt_in_chart Q.isEChart hgc.continuousAt (hgs t) (hg0 t) (hgr t)).2
      ((h3.comp_contDiffAt (g := G) hGd.contDiffAt).congr (Eventually.of_forall fun s => (heg s).symm))
  refine (CuspCauchy.edist_le_of_curve (S := S) (x := x) (y := x') hgc (fun t => (graph_mem Q (hp t) (hR t)).2) hgL
    (by simp only [hg, hG]; rw [hsp0, hx]) (by simp only [hg, hG]; rw [hsp1, hx'])).trans ?_
  have hdens : ∀ t, localDensity flatAt g t ≤ ENNReal.ofReal (π * ‖w‖) := fun t => by
    have h3 : HasDerivAt (fun s => Q.e (g s)) (fderiv ℝ Q.τ (sp t) (sp t * (α * Complex.I)), sp t * (α * Complex.I)) t := by
      have h4 := ((hsm t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t)
      exact (h4.prodMk (hd t)).congr_of_eventuallyEq (Eventually.of_forall heg)
    rw [CuspCauchy.localDensity_in_chart Q.isEChart hgc.continuousAt (hgs t) (hg0 t) (hgr t) h3, heg]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    have h5 : sp t ≠ 0 := norm_pos_iff.1 (hp t)
    have h6 : dr (sp t) (sp t * (α * Complex.I)) = 0 := by
      rw [dr, mul_div_cancel_left₀ _ h5]; simp
    simp only [hG]
    rw [CuspCauchy.ds2_none (p := (Q.τ (sp t), sp t)) h5]
    simp only [h6]
    rw [norm_mul, hnorm, norm_mul, Complex.norm_I, Complex.norm_real, mul_one, mul_zero, zero_add, mul_comm π]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (norm_nonneg _)) 2
  calc localLength flatAt g 0 1 ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (π * ‖w‖) := lintegral_mono fun t => hdens t
    _ = ENNReal.ofReal (π * ‖w‖) := by simp

/-- **The width of a cusp of a complete surface is infinite; here, at least `1`**: for some `ρ < R` the circles of radii `R` and `ρ` of the cusp are at distance at
least `1`. If not, the distances of the successive circles of radii `R/2^k` have a finite sum, and with the last lemma points of these circles make a Cauchy
sequence; but it goes up to `+∞` along the axis. -/
theorem exists_width (hM : IsSpacetime C) (hG : C.GloballyHyperbolic)
    (hc : ∀ x : ℕ → S, CauchySeq (fun k => Len.mk (x k)) → ∃ z : M, Tendsto (fun k => (x k : M)) atTop (𝓝 z)) :
    ∃ ρ, 0 < ρ ∧ ρ < Q.R ∧ ∀ x y : S, (x : M) ∈ Q.body → (y : M) ∈ Q.body → ‖(Q.e (x : M)).2‖ = Q.R → ‖(Q.e (y : M)).2‖ = ρ →
      1 ≤ edist (Len.mk x) (Len.mk y) := by
  have hR := Q.R_pos
  set r : ℕ → ℝ := fun k => Q.R * (1 / 2) ^ k with hr
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hrR : ∀ k, r k ≤ Q.R := fun k => mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))
  by_contra hcon
  push Not at hcon
  let K : ℕ → Set S := fun k => {x | (x : M) ∈ Q.body ∧ ‖(Q.e (x : M)).2‖ = r k}
  let d : ℕ → ℝ≥0∞ := fun k => ⨅ p : K k, ⨅ q : K (k + 1), edist (Len.mk (p : S)) (Len.mk (q : S))
  -- the distances of the successive circles add up
  have hsum : ∀ k, ∀ x ∈ K 0, ∀ y ∈ K k, ∑ j ∈ Finset.range k, d j ≤ edist (Len.mk x) (Len.mk y) := fun k => by
    induction k with
    | zero => intro x _ y _; simp
    | succ k ih =>
      intro x hx y hy
      refine le_of_forall_gt fun ε hε => ?_
      obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := CuspCauchy.exists_curve hε
      obtain ⟨t, ht, h7, h8⟩ := exists_crossing Q hM hG (hr0 k) (hrR k) zero_le_one h1.continuousOn (fun t _ h => lt_fcoord Q (h2 t) h)
        (fun _ => by rw [h4, hx.2]; simp only [hr, pow_zero, mul_one]; exact hrR k) (by rw [h5]; exact hy.1)
        (by rw [h5, hy.2]; simp only [hr, pow_succ]; have := hr0 k; simp only [hr] at this; linarith)
      let z : S := ⟨g t, h2 t⟩
      have hz : z ∈ K k := ⟨h7, h8⟩
      rw [Finset.sum_range_succ]
      refine lt_of_le_of_lt (add_le_add (ih x hx z hz) ((iInf_le _ (⟨z, hz⟩ : K k)).trans (iInf_le _ (⟨y, hy⟩ : K (k + 1))))) (lt_of_le_of_lt ?_ h6)
      rw [Causal.Flat.localLength_add flatAt g ht.1 ht.2]
      exact add_le_add (edist_le_of_part h1 h3 le_rfl ht.1 ht.2 (fun s _ => h2 s) h4 rfl) (edist_le_of_part h1 h3 ht.1 ht.2 le_rfl (fun s _ => h2 s) rfl h5)
  have hsum1 : ∀ k, ∑ j ∈ Finset.range k, d j ≤ 1 := fun k => by
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    obtain ⟨x, y, h1, h2, h3, h4, h5⟩ := hcon (r k) (hr0 k) (mul_lt_of_lt_one_right hR (pow_lt_one₀ (by norm_num) (by norm_num) hk.ne'))
    exact (hsum k x ⟨h1, by rw [h3]; simp [hr]⟩ y ⟨h2, h4⟩).trans h5.le
  have htsum : ∑' j, d j ≤ 1 := ENNReal.tsum_le_of_sum_range_le hsum1
  have hd : ∀ j, d j ≠ ⊤ := fun j => ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum j).trans htsum)
  -- points on the circles
  have hpq : ∀ j, ∃ p : K j, ∃ q : K (j + 1), edist (Len.mk (p : S)) (Len.mk (q : S)) < d j + (1 / 2) ^ j := fun j => by
    obtain ⟨p, hp⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right (hd j) (pow_ne_zero j (by simp : (1 / 2 : ℝ≥0∞) ≠ 0)))
    obtain ⟨q, hq⟩ := iInf_lt_iff.1 hp
    exact ⟨p, q, hq⟩
  choose p q hpq using hpq
  have hgr : ∀ k, ∀ x ∈ K k, ((x : S) : M) = Q.e.symm (Q.τ (Q.e (x : M)).2, (Q.e (x : M)).2) := fun k x hx => by
    obtain ⟨h1, h2⟩ := mem_body.1 hx.1
    have h3 := Q.graph _ h2
    rw [Q.e.left_inv h1] at h3
    rw [← (h3.1 x.2).2]; exact (Q.e.left_inv h1).symm
  have hstep : ∀ j, edist (Len.mk (p j : S)) (Len.mk (p (j + 1) : S)) ≤ d j + (1 / 2) ^ j + ENNReal.ofReal (π * r (j + 1)) := fun j => by
    refine (edist_triangle _ (Len.mk (q j : S)) _).trans (add_le_add (hpq j).le ?_)
    have h1 := edist_circle_le Q (x := (q j : S)) (x' := (p (j + 1) : S)) (by rw [(q j).2.2]; exact hr0 _) (by rw [(q j).2.2, (p (j + 1)).2.2])
      (by rw [(q j).2.2]; exact hrR _) (hgr _ _ (q j).2) (hgr _ _ (p (j + 1)).2)
    rwa [(q j).2.2] at h1
  have hcs : CauchySeq fun j => Len.mk (p j : S) := by
    refine cauchySeq_of_edist_le_of_tsum_ne_top _ hstep ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_add]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.one_ne_top htsum, ?_⟩, ?_⟩
    · rw [ENNReal.tsum_geometric]; simp
    · have h1 : Summable fun j => π * r (j + 1) := by
        have h2 : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j := summable_geometric_of_lt_one (by norm_num) (by norm_num)
        exact (((summable_nat_add_iff 1).2 h2).mul_left Q.R).mul_left π
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by have := hr0 (j + 1); positivity) h1]; exact ENNReal.ofReal_ne_top
  obtain ⟨z, hz⟩ := hc _ hcs
  -- the limit is in the spear, at a finite height
  have hzb : z ∈ Q.body := (CuspCauchy.isClosed_image_spear hM hG Q.isEChart hR Q.subset).mem_of_tendsto hz (Eventually.of_forall fun j => (p j).2.1)
  have hez := ((Q.e.continuousAt (mem_body.1 hzb).1).tendsto).comp hz
  have hrl : Tendsto r atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).const_mul Q.R
    rwa [mul_zero] at this
  have h2 : Tendsto (fun j => (Q.e ((p j : S) : M)).2) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_zero_iff_norm_tendsto_zero.2 (hrl.congr fun j => (p j).2.2.symm), Eventually.of_forall fun j => ?_⟩
    exact norm_pos_iff.1 (by rw [(p j).2.2]; exact hr0 j)
  have h3 := Q.tendsto.comp h2
  have h4 : Tendsto (fun j => (Q.e ((p j : S) : M)).1) atTop (𝓝 (Q.e z).1) := (continuous_fst.tendsto _).comp hez
  refine not_tendsto_nhds_of_tendsto_atTop h3 (Q.e z).1 (h4.congr fun j => ?_)
  obtain ⟨h5, h6⟩ := mem_body.1 (p j).2.1
  have h7 := Q.graph _ h6
  rw [Q.e.left_inv h5] at h7
  exact (h7.1 (p j : S).2).2

end Width

/-! ## 7. `Σ₁` is complete -/

section Complete

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {S : Set M} {F : CapFamily S}

/-- The cap over the closed disc of radius `R` is compact. -/
theorem isCompact_cap_inter (i : F.ι) : IsCompact (F.cap ∩ (F.D i).Q.body) := by
  have h1 : IsCompact ((fun z : ℂ => (F.D i).Q.e.symm ((F.D i).T z, z)) '' Metric.closedBall 0 (F.D i).Q.R) := by
    refine (isCompact_closedBall _ _).image_of_continuousOn ((F.D i).Q.e.continuousOn_symm.comp ((F.D i).continuousOn_T.prodMk continuousOn_id) fun z hz => ?_)
    exact (F.D i).Q.subset ((F.D i).graph_mem_spear (mem_closedBall_zero_iff.1 hz) le_rfl)
  convert h1 using 1
  ext y
  constructor
  · rintro ⟨h2, h3⟩
    obtain ⟨h4, h5⟩ := (F.D i).mem_body.1 h3
    refine ⟨((F.D i).Q.e y).2, mem_closedBall_zero_iff.2 h5.2, ?_⟩
    simp only
    rw [← (CapFamily.mem_cap_of_body h3).1 h2]; exact (F.D i).Q.e.left_inv h4
  · rintro ⟨z, hz, rfl⟩
    have h2 := (F.D i).graph_mem_spear (mem_closedBall_zero_iff.1 hz) (le_refl _)
    have h3 : (F.D i).Q.e.symm ((F.D i).T z, z) ∈ (F.D i).Q.body := ⟨_, h2, rfl⟩
    exact ⟨(CapFamily.mem_cap_of_body h3).2 (by rw [(F.D i).Q.e.right_inv ((F.D i).Q.subset h2)]), h3⟩

/-- **To reach a cap from outside its spear costs length `1`**, in `Σ₁` as in `S`: the curve crosses the annulus `ρ ≤ r ≤ R`, where the two are equal. -/
theorem one_le_edist (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (i : F.ι)
    (hw : ∀ x y : S, (x : M) ∈ (F.D i).Q.body → (y : M) ∈ (F.D i).Q.body → ‖((F.D i).Q.e (x : M)).2‖ = (F.D i).Q.R → ‖((F.D i).Q.e (y : M)).2‖ = (F.D i).ρ →
      1 ≤ edist (Len.mk x) (Len.mk y)) {x y : F.cap} (hx : (x : M) ∉ (F.D i).Q.body) (hy : (y : M) ∈ (F.D i).tube) : 1 ≤ edist (Len.mk x) (Len.mk y) := by
  refine le_of_forall_gt fun ε hε => ?_
  obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := CuspCauchy.exists_curve hε
  have hv : ∀ t, g t ∈ (F.D i).Q.body → (F.D i).Q.v < E0.fcoord ((F.D i).Q.e (g t)) := fun t ht => by
    have h7 := (CapFamily.mem_cap_of_body ht).1 (h2 t)
    have h8 := ((F.D i).mem_body.1 ht).2.2
    have := (F.D i).above h8
    simp only [E0.fcoord, E0.rad]; simp only [E0.rad] at h8; linarith
  have hyb := (F.D i).tube_subset hy
  -- the last time on the outer circle
  let A : Set ℝ := Icc 0 1 ∩ {t | g t ∈ (F.D i).Q.body ∧ ‖((F.D i).Q.e (g t)).2‖ = (F.D i).Q.R}
  have hcl : ∀ r : ℝ, IsClosed {y | y ∈ (F.D i).Q.body ∧ ‖((F.D i).Q.e y).2‖ = r} := fun r => by
    have h7 := CuspCauchy.isClosed_image_of_subset hM hG (F.D i).Q.isEChart (F.D i).R_pos (F.D i).Q.subset (A := E0Spear.spear (F.D i).Q.v (F.D i).Q.R ∩ {x | ‖x.2‖ = r})
      ((E0Spear.isClosed_spear _ _).inter (isClosed_eq (by fun_prop) continuous_const)) inter_subset_left
    convert h7 using 1
    ext y
    constructor
    · rintro ⟨h8, h9⟩
      obtain ⟨h10, h11⟩ := (F.D i).mem_body.1 h8
      exact ⟨_, ⟨h11, h9⟩, (F.D i).Q.e.left_inv h10⟩
    · rintro ⟨x, ⟨h8, h9⟩, rfl⟩
      exact ⟨⟨x, h8, rfl⟩, by rw [(F.D i).Q.e.right_inv ((F.D i).Q.subset h8)]; exact h9⟩
  have hAc : IsCompact A := isCompact_Icc.inter_right ((hcl _).preimage h1)
  have hAn : A.Nonempty := by
    obtain ⟨t, ht, h7, h8⟩ := exists_crossing (F.D i).Q hM hG (F.D i).R_pos le_rfl zero_le_one h1.continuousOn (fun t _ => hv t) (fun h => absurd h (by rw [h4]; exact hx))
      (by rw [h5]; exact hyb) (by rw [h5]; exact ((F.D i).mem_body.1 hyb).2.2)
    exact ⟨t, ht, h7, h8⟩
  obtain ⟨a, ⟨ha, ha1, ha2⟩, hmax⟩ := hAc.exists_isGreatest hAn
  -- then the first time on the inner circle
  let B : Set ℝ := Icc a 1 ∩ {t | g t ∈ (F.D i).Q.body ∧ ‖((F.D i).Q.e (g t)).2‖ = (F.D i).ρ}
  have hBc : IsCompact B := isCompact_Icc.inter_right ((hcl _).preimage h1)
  have hy2 := ((F.D i).mem_tube_of_body hyb).1 hy
  have hBn : B.Nonempty := by
    obtain ⟨t, ht, h7, h8⟩ := exists_crossing (F.D i).Q hM hG (F.D i).ρ_pos (F.D i).ρ_lt.le ha.2 h1.continuousOn (fun t _ => hv t)
      (fun _ => by rw [ha2]; exact (F.D i).ρ_lt.le) (by rw [h5]; exact hyb) (by rw [h5]; exact hy2)
    exact ⟨t, ht, h7, h8⟩
  obtain ⟨b, ⟨hb, hb1, hb2⟩, hmin⟩ := hBc.exists_isLeast hBn
  -- between the two the curve is over the annulus
  have hann : ∀ t ∈ Icc a b, g t ∈ (F.D i).Q.body ∧ (F.D i).ρ ≤ ‖((F.D i).Q.e (g t)).2‖ := fun t ht => by
    have h7 : g t ∈ (F.D i).Q.body := by
      by_contra h7
      obtain ⟨s, hs, h8, h9⟩ := exists_crossing (F.D i).Q hM hG (F.D i).R_pos le_rfl ht.2 h1.continuousOn (fun t _ => hv t) (fun h => absurd h h7) hb1
        (by rw [hb2]; exact (F.D i).ρ_lt.le)
      have h10 := hmax ⟨⟨ha.1.trans (ht.1.trans hs.1), hs.2.trans hb.2⟩, h8, h9⟩
      have h11 : s = a := le_antisymm h10 (ht.1.trans hs.1)
      have h12 : t = a := le_antisymm (hs.1.trans h11.le) ht.1
      exact h7 (h12 ▸ ha1)
    refine ⟨h7, ?_⟩
    by_contra h8
    push Not at h8
    obtain ⟨s, hs, h9, h10⟩ := exists_crossing (F.D i).Q hM hG (F.D i).ρ_pos (F.D i).ρ_lt.le ht.1 h1.continuousOn (fun t _ => hv t)
      (fun _ => by rw [ha2]; exact (F.D i).ρ_lt.le) h7 h8.le
    have h11 := hmin ⟨⟨hs.1, hs.2.trans (ht.2.trans hb.2)⟩, h9, h10⟩
    have h12 : s = t := le_antisymm hs.2 (ht.2.trans h11)
    rw [h12] at h10; exact h8.ne h10
  have hS : ∀ t ∈ Icc a b, g t ∈ S := fun t ht => (CapFamily.mem_cap_iff_of_annulus (hann t ht).1 (hann t ht).2).1 (h2 t)
  have h7 := hw ⟨g a, hS a (left_mem_Icc.2 hb.1)⟩ ⟨g b, hS b (right_mem_Icc.2 hb.1)⟩ ha1 hb1 ha2 hb2
  exact lt_of_le_of_lt (h7.trans ((edist_le_of_part h1 h3 ha.1 hb.1 hb.2 hS rfl rfl).trans (length_split ha.1 hb.1 hb.2))) h6

/-- **`Σ₁` is metrically complete** (l.1609, « This operation preserve metric completeness »), if a Cauchy sequence of `S` converges in `M` and if it costs length `1`
to reach each cap from outside its spear. No sum over the spears is needed: a Cauchy sequence ends in one spear, or stays off all the tubes. -/
theorem isMetricallyComplete_cap (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : IsSmoothCauchySurface C F.cap)
    (hc : ∀ x : ℕ → S, CauchySeq (fun k => Len.mk (x k)) → ∃ z : M, Tendsto (fun k => (x k : M)) atTop (𝓝 z))
    (hw : ∀ i, ∀ x y : S, (x : M) ∈ (F.D i).Q.body → (y : M) ∈ (F.D i).Q.body → ‖((F.D i).Q.e (x : M)).2‖ = (F.D i).Q.R → ‖((F.D i).Q.e (y : M)).2‖ = (F.D i).ρ →
      1 ≤ edist (Len.mk x) (Len.mk y)) : IsMetricallyComplete F.cap := by
  haveI := hM.t2; haveI := hM.secondCountable
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
  let x : ℕ → F.cap := fun k => Causal.Flat.LocalLengthSpace.toSpace (u k)
  have hx : CauchySeq fun k => Len.mk (x k) := hu
  suffices h : ∃ z : F.cap, Tendsto (fun k => Len.mk (x k)) atTop (𝓝 (Len.mk z)) from ⟨_, h.choose_spec⟩
  have hsub : ∀ {φ : ℕ → ℕ} {z : F.cap}, StrictMono φ → Tendsto (fun k => x (φ k)) atTop (𝓝 z) → Tendsto (fun k => Len.mk (x k)) atTop (𝓝 (Len.mk z)) := fun hφ h =>
    CuspCauchy.tendsto_len_of_subseq hM hG hS.cauchy (n := ⊤) le_top hS.spacelike hx hφ h
  have hq : (0 : ℝ≥0∞) < 1 / 4 := by simp
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hx (1 / 4) hq
  have e1 : (1 / 4 : ℝ≥0∞) + 1 / 2 ≤ 1 := by
    rw [← ENNReal.toReal_le_toReal (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]; norm_num
  have e2 : (1 / 4 : ℝ≥0∞) + 1 / 4 = 1 / 2 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]; norm_num
  by_cases hnear : ∃ i, ∃ y : F.cap, (y : M) ∈ (F.D i).tube ∧ edist (Len.mk (x N)) (Len.mk y) < 1 / 2
  · -- the sequence ends in one spear, where `Σ₁` is compact
    obtain ⟨i, y, hy, hNy⟩ := hnear
    have hin : ∀ k ≥ N, (x k : M) ∈ F.cap ∩ (F.D i).Q.body := fun k hk => by
      refine ⟨(x k).2, by_contra fun h => ?_⟩
      have h1 := one_le_edist hM hG i (hw i) h hy
      exact absurd (h1.trans (edist_triangle _ (Len.mk (x N)) _)) (not_le.2 ((ENNReal.add_lt_add (hN k hk N le_rfl) hNy).trans_le e1))
    obtain ⟨z, hz, φ, hφ, hl⟩ := (isCompact_cap_inter i).tendsto_subseq (x := fun k => (x (k + N) : M)) fun k => hin _ (Nat.le_add_left _ _)
    exact ⟨⟨z, hz.1⟩, hsub (φ := fun k => φ k + N) (fun a b hab => Nat.add_lt_add_right (hφ hab) N) (tendsto_subtype_rng.2 hl)⟩
  · -- the sequence, and the short curves that join its points, are off the tubes, where `Σ₁` is `S`
    push Not at hnear
    have hoff : ∀ y : F.cap, edist (Len.mk (x N)) (Len.mk y) < 1 / 2 → (y : M) ∉ ⋃ i, (F.D i).tube := fun y hy h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact absurd hy (not_lt.2 (hnear i y hi))
    have hxS : ∀ k, (x (k + N) : M) ∈ S := fun k => (CapFamily.mem_cap_of_not_tube (hoff _ ((hN N le_rfl (k + N) (Nat.le_add_left _ _)).trans_le (by
      rw [← e2]; exact le_self_add)))).1 (x (k + N)).2
    let y : ℕ → S := fun k => ⟨x (k + N), hxS k⟩
    have hyc : CauchySeq fun k => Len.mk (y k) := by
      refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
      obtain ⟨N', hN'⟩ := EMetric.cauchySeq_iff.1 hx (min ε (1 / 4)) (lt_min hε hq)
      refine ⟨N', fun k hk l hl => ?_⟩
      obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := CuspCauchy.exists_curve (hN' (k + N) (le_trans hk (Nat.le_add_right _ _)) (l + N) (le_trans hl (Nat.le_add_right _ _)))
      have hgS : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ S := fun t ht => by
        refine (CapFamily.mem_cap_of_not_tube (hoff ⟨g t, h2 t⟩ ?_)).1 (h2 t)
        have h7 := (edist_le_of_part (S := F.cap) (x := x (k + N)) (y := ⟨g t, h2 t⟩) h1 h3 le_rfl ht.1 ht.2 (fun s _ => h2 s) h4 rfl).trans
          (length_split le_rfl ht.1 ht.2)
        rw [← e2]
        exact (edist_triangle _ (Len.mk (x (k + N))) _).trans_lt (ENNReal.add_lt_add (hN N le_rfl _ (Nat.le_add_left _ _)) (h7.trans_lt (h6.trans_le (min_le_right _ _))))
      exact (edist_le_of_part h1 h3 le_rfl zero_le_one le_rfl hgS h4 h5).trans_lt (h6.trans_le (min_le_left _ _))
    obtain ⟨z, hz⟩ := hc y hyc
    have hzc : z ∈ F.cap := (CuspCauchy.isClosed_of_cauchy hM hG hS.cauchy).mem_of_tendsto hz (Eventually.of_forall fun k => (x (k + N)).2)
    exact ⟨⟨z, hzc⟩, hsub (φ := fun k => k + N) (fun a b hab => Nat.add_lt_add_right hab N) (tendsto_subtype_rng.2 hz)⟩

/-- **A Cauchy sequence of the image of a complete Cauchy surface converges in `M`.** -/
theorem exists_tendsto_image {M₀ : Type} [TopologicalSpace M₀] [SingularGXStructure 𝐆 𝐗 M₀] {C₀ : Causal.Causality M₀} {ι : M₀ → M} {S₀ : Set M₀}
    (h₀ : IsSpacetime C₀) (hG₀ : C₀.GloballyHyperbolic) (hS : IsSmoothCauchySurface C₀ S₀) (hc : IsMetricallyComplete S₀) (hf : IsAEMorphism 𝐆 𝐗 ι)
    (ho : IsOpenEmbedding ι) (x : ℕ → (ι '' S₀ : Set M)) (hx : CauchySeq fun k => Len.mk (x k)) : ∃ z : M, Tendsto (fun k => (x k : M)) atTop (𝓝 z) := by
  choose m hm hmx using fun k => (x k).2
  have hle : ∀ k l, edist (Len.mk (⟨m k, hm k⟩ : S₀)) (Len.mk ⟨m l, hm l⟩) ≤ edist (Len.mk (x k)) (Len.mk (x l)) := fun k l => by
    refine le_of_forall_gt fun ε hε => ?_
    obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := CuspCauchy.exists_curve hε
    choose d hd hdg using h2
    have hd' : (fun t => ι (d t)) = g := funext hdg
    have hdc : Continuous d := ho.isInducing.continuous_iff.2 (by show Continuous (fun t => ι (d t)); rw [hd']; exact h1)
    refine lt_of_le_of_lt (CuspCauchy.edist_le_of_curve hdc hd (fun t => (CuspCauchy.localDensity_comp hf ho hdc t).2.1 (by rw [hd']; exact h3 t))
      (ho.injective ((hdg 0).trans (h4.trans (hmx k).symm))) (ho.injective ((hdg 1).trans (h5.trans (hmx l).symm)))) ?_
    rwa [← show localLength flatAt (fun t => ι (d t)) 0 1 = localLength flatAt d 0 1 from
      lintegral_congr fun t => (CuspCauchy.localDensity_comp hf ho hdc t).1, hd']
  haveI : CompleteSpace (Len S₀) := hc
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (u := fun k => Len.mk (⟨m k, hm k⟩ : S₀)) (EMetric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hx ε hε
    exact ⟨N, fun k hk l hl => (hle k l).trans_lt (hN k hk l hl)⟩)
  have h1 := ((CuspCauchy.continuous_len h₀ hG₀ hS.cauchy (n := ⊤) le_top hS.spacelike).tendsto y).comp hy
  exact ⟨_, ((ho.continuous.tendsto _).comp h1).congr fun k => hmx k⟩

end Complete

/-! ## 8. `M₁` is Cauchy-complete -/

section Main

open EGeZeroSpears (IsSpearNbhd)

variable {M₀ M₁ : Type} [TopologicalSpace M₀] [SingularGXStructure 𝐆 𝐗 M₀] [TopologicalSpace M₁] [SingularGXStructure 𝐆 𝐗 M₁]
  {C₀ : Causal.Causality M₀} {C₁ : Causal.Causality M₁} {ι : M₀ → M₁}

/-- `M₀` is the part of `M₁` that is not on the BTZ lines. -/
theorem isInner_top (h₀ : IsSpacetime C₀) (hE : BTZType.IsEManifold M₀ {β | 0 < β}) (h₁ : IsSpacetime C₁) (hι : EGeZeroBridge.IsBTZEmbedding C₀ C₁ ι) :
    IsInner C₀ C₁ ⊤ ι where
  source := h₀
  target := h₁
  gh_source := hι.globallyHyperbolic_source
  gh_target := hι.globallyHyperbolic_target
  mor := hι.isAEMorphism
  emb := isOpenEmbedding_of_btz h₀ h₁ hι
  conv := ⟨subset_univ _, fun _ _ _ _ _ _ => trivial⟩
  mem_range_iff y := (mem_range_iff_of_btz h₀ hE h₁ hι y).trans (iff_and_self.2 fun _ => trivial)

/-- **Step 2, the surface `Σ₁`** (l.1608–1609), for every `𝔼_{≥0}`-manifold. `M₀` is a globally hyperbolic `𝔼_{>0}`-manifold, Cauchy-maximal, `Σ₀` a smooth
space-like Cauchy surface of `M₀`, smooth at its massive points too, metrically complete; `ι : M₀ → M₁` is a maximal BTZ-extension; `ε > 0`. There is a surface `Σ₁` of
`M₁`, and spear neighbourhoods `U_i` of radii at most `ε`, one around each BTZ line of `M₁`, disjoint and locally finite, such that:
* `Σ₁` is a smooth space-like Cauchy surface of `M₁`, smooth at the BTZ and at the massive points too, and metrically complete;
* it cuts each BTZ line in one point;
* `Σ₁ ∩ U_i` is compact, and `Σ₁` is `Σ₀` off the `U_i`;
* near each massive point `Σ₁` is `Σ₀`;
* near each of its BTZ points `Σ₁` is horizontal: `τ` = constant in a chart into `𝔼₀`. -/
theorem exists_capped (h₀ : IsSpacetime C₀) (hE : BTZType.IsEManifold M₀ {β | 0 < β}) (hmax : E0Class.IsCauchyMaximal C₀ {β | 0 < β}) {S₀ : Set M₀}
    (hS₀ : IsSmoothCauchySurface C₀ S₀) (hS₀' : IsSurface ∞ S₀) (hSc : IsMetricallyComplete S₀) (h₁ : IsSpacetime C₁)
    (hι : EGeZeroBridge.IsBTZEmbedding C₀ C₁ ι) (hmax₁ : IsBTZMaximal.{0, 0} C₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ S₁ : Set M₁, (IsSmoothCauchySurface C₁ S₁ ∧ IsSurface ∞ S₁ ∧ IsMetricallyComplete S₁) ∧
      (∀ p ∈ singType M₁ 0, ∃! b : M₁, b ∈ S₁ ∧ p ∈ connectedComponentIn (Sing 𝐆 𝐗 M₁) b) ∧
      (∃ (J : Type) (U : J → Set M₁), (Pairwise fun i j => Disjoint (U i) (U j)) ∧ LocallyFinite U ∧
        (∀ i, ∃ p ∈ singType M₁ 0, ∃ R ≤ ε, IsSpearNbhd C₁ (connectedComponentIn (Sing 𝐆 𝐗 M₁) p) p R (U i)) ∧
        (∀ q ∈ singType M₁ 0, ∃ i p, ∃ R ≤ ε, IsSpearNbhd C₁ (connectedComponentIn (Sing 𝐆 𝐗 M₁) q) p R (U i)) ∧
        (∀ i, IsCompact (S₁ ∩ U i)) ∧ ∀ y ∉ ⋃ i, U i, y ∈ S₁ ↔ y ∈ ι '' S₀) ∧
      (∀ m ∈ Sing 𝐆 𝐗 M₀, ∀ᶠ z in 𝓝 m, ι z ∈ S₁ ↔ z ∈ S₀) ∧
      ∀ b ∈ S₁, b ∈ singType M₁ 0 → ∃ e : OpenPartialHomeomorph M₁ (ℝ × ℂ), IsEChart none e ∧ b ∈ e.source ∧ ∀ᶠ y in 𝓝 b, y ∈ S₁ ↔ (e y).1 = (e b).1 := by
  have h := isInner_top h₀ hE h₁ hι
  have hG := hι.globallyHyperbolic_target
  have hio := h.emb
  have hc : CuspCauchy.IsCauchyComplete C₀ := ⟨S₀, hS₀, hSc⟩
  obtain ⟨S', hS'⟩ := exists_isCauchySurface h₁ hG
  obtain ⟨hline, Q, hQε, hQs, hQb, hQd, hQl⟩ := exists_cuspSpears h₀ hE hc hmax h₁ hι hmax₁ hS₀ hS' (ε := fun _ => ε) fun _ => hε
  have hcau := exists_tendsto_image h₀ hι.globallyHyperbolic_source hS₀ hSc hι.isAEMorphism hio
  choose ρ hρ hρR hw using fun b => exists_width (Q b) h₁ hG hcau
  choose D hDQ hDρ using fun b => exists_capSpear (Q b) (hρ b) (hρR b)
  let F : CapFamily (ι '' S₀) :=
    { ι := ↥(S' ∩ singType M₁ 0)
      D := D
      disjoint := fun i j hij => by simp only [hDQ]; exact hQd hij
      locallyFinite := by simp only [hDQ]; exact hQl }
  have hFD : ∀ i : F.ι, (F.D i).Q = Q i := hDQ
  have hsp : IsSpacelikeSurface ⊤ (ι '' S₀) := by
    rintro _ ⟨m, hm, rfl⟩ hr
    refine AbsMaxPrinted.isSpacelikeAt_map (n := ⊤) le_top hι.isAEMorphism hio ?_
    rw [preimage_image_eq _ hio.injective]
    exact hS₀.spacelike m hm ((EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding hio hι.isAEMorphism m).1 hr)
  have hsf : IsSurface ∞ (ι '' S₀) := by
    rintro _ ⟨m, hm, rfl⟩
    exact isSurfaceAt_map (n := ⊤) le_top h₁.isEManifold hι.isAEMorphism hio (hS₀' m hm)
  have hC : C₁.IsCauchySurface F.cap := isCauchySurface_cap h hS₀.cauchy F hS' fun b hb =>
    mem_iUnion.2 ⟨⟨b, hb⟩, by rw [hFD]; exact interior_subset (hQb ⟨b, hb⟩)⟩
  have hsm : IsSmoothCauchySurface C₁ F.cap := ⟨hC, isSpacelikeSurface_cap h₁ hG hsp⟩
  refine ⟨F.cap, ⟨hsm, isSurface_cap h₁ hG hsf, ?_⟩, fun p hp => ?_, ⟨F.ι, fun i => (F.D i).Q.body, F.disjoint, F.locallyFinite, fun i => ?_, fun q hq => ?_,
    isCompact_cap_inter, fun y hy => CapFamily.mem_cap_of_not_tube fun h1 => hy ?_⟩, fun m hm => ?_, fun b hbS hb0 => ?_⟩
  · refine isMetricallyComplete_cap h₁ hG hsm hcau fun i => ?_
    rw [show (F.D i).ρ = ρ i from hDρ i, hFD]; exact hw i
  · obtain ⟨b, hb, huniq⟩ := (exists_cuspSpears h₀ hE hc hmax h₁ hι hmax₁ hS₀ hC (ε := fun _ => ε) fun _ => hε).1 p hp
    refine ⟨b, ⟨b.2.1, hb⟩, fun c ⟨hcS, hcp⟩ => ?_⟩
    have hc0 : c ∈ Sing 𝐆 𝐗 M₁ := by
      by_contra h1
      rw [connectedComponentIn_eq_empty h1] at hcp; exact hcp
    have h2 : c ∈ connectedComponentIn (Sing 𝐆 𝐗 M₁) p := by
      rw [← connectedComponentIn_eq hcp]; exact mem_connectedComponentIn hc0
    exact congrArg Subtype.val (huniq ⟨c, hcS, connectedComponentIn_subset _ _ (by rwa [connectedComponentIn_sing h₁.isEManifold hp] at h2)⟩ hcp)
  · simp only [hFD]
    have h1 := (Q i).isSpearNbhd h₁ hG
    exact ⟨(Q i).vertex, (mem_singType_chart (Q i).isEChart ((Q i).subset (E0Spear.vertex_mem_spear (Q i).R_pos.le))).2 rfl, (Q i).R, hQε i, h1⟩
  · obtain ⟨i, hi, -⟩ := hline q hq
    refine ⟨i, (Q i).vertex, (Q i).R, hQε i, ?_⟩
    simp only [hFD]
    rw [← connectedComponentIn_eq hi]; exact hQs i
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    exact mem_iUnion.2 ⟨i, (F.D i).tube_subset hi⟩
  · have h1 : ι m ∉ ⋃ i, (F.D i).tube := fun h2 => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h2
      have hb := (F.D i).tube_subset hi
      have h3 : ι m ∈ Sing 𝐆 𝐗 M₁ := fun h4 => hm ((EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding hio hι.isAEMorphism m).1 h4)
      exact ((h.mem_range_iff _).1 ⟨m, rfl⟩).2 (((F.D i).mem_sing0_iff hb).2 (((F.D i).Q.isEChart.mem_sing_iff none_ne_twoPi ((F.D i).mem_body.1 hb).1).1 h3))
    filter_upwards [hio.continuous.continuousAt.eventually (CapFamily.eventually_cap_iff h₁ hG h1)] with z hz
    rw [hz, hio.injective.mem_set_image]
  · have h1 : b ∈ ⋃ i, (F.D i).tube := by
      by_contra h2
      obtain ⟨m, -, rfl⟩ := (CapFamily.mem_cap_of_not_tube h2).1 hbS
      exact ((h.mem_range_iff _).1 ⟨m, rfl⟩).2 hb0
    obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    have hb := (F.D i).tube_subset hi
    have h2 := (CapFamily.mem_cap_of_tube hi).1 hbS
    have h3 := ((F.D i).mem_sing0_iff hb).1 hb0
    have hs := ((F.D i).mem_body.1 hb).1
    refine ⟨(F.D i).Q.e, (F.D i).Q.isEChart, hs, ?_⟩
    have h4 := (F.D i).mem_inn hb (((F.D i).mem_tube.1 hi).2.2.trans_lt (F.D i).ρ_lt) h2.ge
    have h5 : ∀ᶠ y in 𝓝 b, (F.D i).T ((F.D i).Q.e y).2 = cutTop (F.D i).c := by
      have h6 := ((F.D i).Q.e.continuousAt hs).snd
      rw [ContinuousAt, h3] at h6
      exact h6.eventually (F.D i).eventually_T_eq
    filter_upwards [(F.D i).isOpen_inn.mem_nhds h4, h5] with y hy hy'
    rw [CapFamily.mem_cap_of_body ((F.D i).inn_subset hy), hy', h2, h5.self_of_nhds]

/-- **`M₁` is Cauchy-complete** (l.1609), in the sense of l.227 with « smooth » at the singular points too. -/
theorem isSmoothCauchyComplete_of_btz (h₀ : IsSpacetime C₀) (hE : BTZType.IsEManifold M₀ {β | 0 < β}) (hc : SmoothCauchy.IsSmoothCauchyComplete C₀)
    (hmax : E0Class.IsCauchyMaximal C₀ {β | 0 < β}) (h₁ : IsSpacetime C₁) (hι : EGeZeroBridge.IsBTZEmbedding C₀ C₁ ι) (hmax₁ : IsBTZMaximal.{0, 0} C₁) :
    SmoothCauchy.IsSmoothCauchyComplete C₁ := by
  obtain ⟨S₀, h1, h2, h3⟩ := hc
  obtain ⟨S₁, h4, -⟩ := exists_capped h₀ hE hmax h1 h2 h3 h₁ hι hmax₁ one_pos
  exact ⟨S₁, h4⟩

end Main

/-! ## 9. An instance -/

/-- **All the hypotheses of `exists_capped` at once**, with a massive point of any angle `α ≠ 2π` on `Σ₀` and a BTZ line in `M₁`. -/
theorem exists_instance {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) : ∃ (M₀ M₁ : Type) (_ : TopologicalSpace M₀) (_ : TopologicalSpace M₁)
    (_ : SingularGXStructure 𝐆 𝐗 M₀) (_ : SingularGXStructure 𝐆 𝐗 M₁) (C₀ : Causal.Causality M₀) (C₁ : Causal.Causality M₁) (ι : M₀ → M₁) (S₀ : Set M₀),
      IsSpacetime C₀ ∧ BTZType.IsEManifold M₀ {β | 0 < β} ∧ E0Class.IsCauchyMaximal C₀ {β | 0 < β} ∧
      (IsSmoothCauchySurface C₀ S₀ ∧ IsSurface ∞ S₀ ∧ IsMetricallyComplete S₀) ∧ IsSpacetime C₁ ∧ EGeZeroBridge.IsBTZEmbedding C₀ C₁ ι ∧
      IsBTZMaximal.{0, 0} C₁ ∧ (singType M₁ 0).Nonempty ∧ (S₀ ∩ singType M₀ α).Nonempty := by
  obtain ⟨M, _, _, C, O, S, hC, hG, hc, hmax, hO, ⟨h3, h4, h5⟩, ⟨y, hyS, hy⟩, x, ⟨-, hx⟩, -⟩ := EGeZeroRegComplete.exists_instance h0 h2
  obtain ⟨⟨r1, r2⟩, r3, r4, r5, r6⟩ := EGeZeroRegComplete.btzprop_reg_complete hC hG hc hmax hO
  obtain ⟨S₀, s1, s2, s3, s4⟩ := r6 S h3 h4 h5
  obtain ⟨M₁, _, _, C₁, ι, h1, h6, h7, h8, -⟩ := exists_hypotheses hC hG hO ⟨x, hx⟩
  haveI := hC.isEManifold.locallyConnectedSpace
  refine ⟨O, M₁, _, _, _, _, _, C₁, ι, S₀, r1, r2, (E0Class.isCauchyMaximal_iff_of_subset (B := {α | 0 ≤ α}) r2 fun β (h : 0 < β) => h.le).1 r4, ⟨s1, s2, s3⟩, h1, h6, h7, h8,
    y, (s4 y hy.1).1.2 hyS, ?_⟩
  exact (EGeZeroExtensions.mem_singType_iff_of_isOpenEmbedding (isAEMorphism_opensSingular_val O) O.isOpen.isOpenEmbedding_subtypeVal).1 hy

end EGeZeroCaps

end GX
