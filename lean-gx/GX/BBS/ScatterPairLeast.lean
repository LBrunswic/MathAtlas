import GX.BBS.ScatterPairCut
import GX.BBS.ScatterSubmersion

/-!
# A particle is seen from the photon behind it

Second of three files for the target `T-gx-scatter-pair-double` (`roadmap/roadmap.toml`); the theorems and the scope are in `GX.BBS.ScatterPairDouble`. Source:
`lectures/particles/audit/dossier-5-scattering.md`, § 4.1 and § 10, F7. No ledger label is claimed. 0 `sorry`.

## Main declarations (namespace `GX.ScatterPair`)

The circle is elliptic, and the development is such that the holonomy is the rotation `R̃(Θ)`, of centre the centre of the disc.

* `gg b D v X`, the gauge of `X` at the photon `v`: the horodisc of this photon on the boundary of which is `X`. `eventually_first`: from two close photons, the first particle seen from one is not inside the free horodisc of the
  other. `gauge_add_one`: the least gauge is periodic.
* `IsOutward b y X`: `X` is on the ray from the centre to the photon over `y`. `exists_outward`: **at the photon whose free horodisc is the smallest, the first particle is outward**. `isOutward_of_isLocalMin`: the reason, the
  gauge of a fixed `X` is least at the photon behind it.
* `IsRay.pair`: if the first of two particles is seen along a ray, at `X`, the second one has after the cut a position `Y ≠ X`, and the holonomy is `δ⁻¹ P̃_X P̃_Y`. `fst_of_pair`: so the distance of `X` to the centre is given by
  the three angles. `angles_of_pair`: `β + β' > π + Θ/2`, and `cos (Θ/2) = Δ` for the distance of `X` and `Y`.
* `exists_seenOutward`: one of the two particles is seen outward. `same_of_seenOutward`: two discs of two particles with the same three angles, where the same particle is seen outward, are the same after a turn.

## The proof

The minimum exists since the circle is compact and the positions are at one of two distances from the centre. At the minimum, when the photon moves, the gauge of the same particle does not decrease; it is
`(1 − ρ cos ζ)²/(1 − ρ²)`, with `ρ` the radius in the disc of Klein and `ζ` the angle between the photon and the particle, so `ζ = 0`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on `GX.BBS.ScatterPairCut`, `GX.BBS.ScatterPairAngle`, `GX.BBS.ScatterSubmersion`.
-/

noncomputable section

open Set Filter Topology

namespace GX.ScatterPair

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt lorentz_eq_of_arc)
open GX.HypComplete (gaugeSq horoball)
open GX.ConeRecut (IsConeRecut pol sector)
open GX.ConeRecutCircle
open GX.ScatterGlue (HasParticle)
open GX.Scatter (IsTurnLift base total)

local notation "𝕄" => Causal.Minkowski 2

/-! ## 9. The photon which sees a particle first, and at the least gauge -/

section Coord

variable {b : Bool}

/-- The sign of the time in `ℍ²_b`. -/
def sgn (b : Bool) : ℝ := cond b 1 (-1)

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

theorem coe_bdPt (b : Bool) (y : ℝ) : (bdPt b y : 𝕄) = mink3 (sgn b) (sgn b * Real.cos (2 * Real.pi * y)) (sgn b * Real.sin (2 * Real.pi * y)) := by
  cases b
  · have h : bdPt false y = -(bdAngle y : HS 2) := rfl
    rw [h, coe_neg_sphere, coe_bdAngle]
    apply mink3_ext <;> simp [sgn]
  · have h : bdPt true y = (bdAngle y : HS 2) := rfl
    rw [h, coe_bdAngle]
    apply mink3_ext <;> simp [sgn]

/-- The component of a point of the disc in the direction of the photon over `y`. -/
def comp (b : Bool) (y : ℝ) (σ : HS 2) : ℝ := sgn b * (Real.cos (2 * Real.pi * y) * (σ : 𝕄).2 0 + Real.sin (2 * Real.pi * y) * (σ : 𝕄).2 1)

/-- The square of the distance to the centre, in the disc of Klein. -/
def rad (σ : HS 2) : ℝ := (σ : 𝕄).2 0 ^ 2 + (σ : 𝕄).2 1 ^ 2

theorem rad_nonneg (σ : HS 2) : 0 ≤ rad σ := by unfold rad; positivity

theorem fst_of_hyp {σ : HS 2} (hσ : σ ∈ HS.piece 2 (hypPiece b)) : (σ : 𝕄).1 = sgn b ∧ rad σ < 1 := by
  have hQ := minkQ_lt_zero_of_mem_hypPiece hσ
  rw [minkQ_coords] at hQ
  have h1 := HS.max_abs_fst_norm_snd σ
  have h2 : ‖(σ : 𝕄).2‖ ^ 2 = (σ : 𝕄).2 0 ^ 2 + (σ : 𝕄).2 1 ^ 2 := norm_sq_snd_two _
  have h3 : ‖(σ : 𝕄).2‖ < |(σ : 𝕄).1| := by
    refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
    rw [h2, sq_abs]; linarith
  rw [max_eq_left h3.le] at h1
  have h4 : (σ : 𝕄).1 = sgn b := by
    cases b
    · have h5 : Causal.Flat.IsFutureTimelike (-(σ : 𝕄)) := hσ
      have h6 : 0 < -(σ : 𝕄).1 := h5.1
      rw [abs_of_neg (by linarith)] at h1
      show _ = (-1 : ℝ); linarith
    · have h5 : Causal.Flat.IsFutureTimelike (σ : 𝕄) := hσ
      have h6 : 0 < (σ : 𝕄).1 := h5.1
      rw [abs_of_pos h6] at h1; exact h1
  refine ⟨h4, ?_⟩
  have h5 : (σ : 𝕄).1 ^ 2 = 1 := by rw [h4, sq, sgn_mul_self]
  unfold rad; linarith

theorem gaugeSq_eq {σ : HS 2} (hσ : σ ∈ HS.piece 2 (hypPiece b)) (y : ℝ) : gaugeSq (bdPt b y) (σ : 𝕄) = (1 - comp b y σ) ^ 2 / (1 - rad σ) := by
  obtain ⟨h1, -⟩ := fst_of_hyp hσ
  have h2 : (σ : 𝕄).1 ^ 2 = 1 := by rw [h1, sq, sgn_mul_self]
  rw [gaugeSq, minkB_coords, minkQ_coords, coe_bdPt]
  simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
  congr 1
  · rw [h1, sgn_mul_self]; unfold comp; ring
  · unfold rad; linarith

theorem comp_le {σ : HS 2} (hσ : σ ∈ HS.piece 2 (hypPiece b)) (y : ℝ) : comp b y σ < 1 := by
  obtain ⟨-, h1⟩ := fst_of_hyp hσ
  have h2 := Real.cos_sq_add_sin_sq (2 * Real.pi * y)
  have h3 : comp b y σ ^ 2 ≤ rad σ := by
    have h4 : comp b y σ ^ 2 = (Real.cos (2 * Real.pi * y) * (σ : 𝕄).2 0 + Real.sin (2 * Real.pi * y) * (σ : 𝕄).2 1) ^ 2 := by
      unfold comp; rw [mul_pow, sq (sgn b), sgn_mul_self, one_mul]
    rw [h4]; unfold rad
    nlinarith [sq_nonneg (Real.cos (2 * Real.pi * y) * (σ : 𝕄).2 1 - Real.sin (2 * Real.pi * y) * (σ : 𝕄).2 0)]
  nlinarith

theorem continuous_gauge (σ : HS 2) : Continuous fun y : ℝ => gaugeSq (bdPt b y) (σ : 𝕄) := by
  have h1 : Continuous fun y : ℝ => Causal.Flat.minkB (bdPt b y : 𝕄) (σ : 𝕄) := by
    simp only [minkB_coords, coe_bdPt, mink3_fst, mink3_snd_zero, mink3_snd_one]; fun_prop
  exact (h1.pow 2).div_const _

/-- Small horodiscs are small, at all the photons at once. -/
theorem horoball_subset_ball {δ : ℝ} (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℝ, horoball b (bdPt b y) ε ⊆ Metric.ball (bdPt b y) δ := by
  refine ⟨(δ ^ 2 / 2) ^ 2, by positivity, fun y σ hσ => ?_⟩
  obtain ⟨h1, h2⟩ := hσ
  obtain ⟨h3, h4⟩ := fst_of_hyp h1
  have h5 := comp_le h1 y
  rw [gaugeSq_eq h1, div_lt_iff₀ (by linarith)] at h2
  have h6 : 1 - comp b y σ < δ ^ 2 / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (h2.trans_le ?_)
    have := rad_nonneg σ
    nlinarith [sq_nonneg (δ ^ 2 / 2)]
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, Prod.norm_def, max_lt_iff]
  have h7 := Real.cos_sq_add_sin_sq (2 * Real.pi * y)
  constructor
  · rw [Prod.fst_sub, h3, coe_bdPt, mink3_fst, sub_self, norm_zero]; exact hδ
  · refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
    rw [norm_sq_snd_two]
    have e0 : ((σ : 𝕄) - (bdPt b y : 𝕄)).2 0 = (σ : 𝕄).2 0 - sgn b * Real.cos (2 * Real.pi * y) := by rw [coe_bdPt]; simp
    have e1 : ((σ : 𝕄) - (bdPt b y : 𝕄)).2 1 = (σ : 𝕄).2 1 - sgn b * Real.sin (2 * Real.pi * y) := by rw [coe_bdPt]; simp
    rw [e0, e1]
    have h8 := sgn_mul_self b
    unfold comp at h6
    unfold rad at h4
    have h9 : ((σ : 𝕄).2 0 - sgn b * Real.cos (2 * Real.pi * y)) ^ 2 + ((σ : 𝕄).2 1 - sgn b * Real.sin (2 * Real.pi * y)) ^ 2 =
        ((σ : 𝕄).2 0 ^ 2 + (σ : 𝕄).2 1 ^ 2) + 1 - 2 * (sgn b * (Real.cos (2 * Real.pi * y) * (σ : 𝕄).2 0 + Real.sin (2 * Real.pi * y) * (σ : 𝕄).2 1)) := by
      have : sgn b ^ 2 * (Real.cos (2 * Real.pi * y) ^ 2 + Real.sin (2 * Real.pi * y) ^ 2) = 1 := by rw [h7, sq, h8, mul_one]
      linear_combination this
    rw [h9]; linarith

/-- There is a point of small gauge at the photon over `y`. -/
theorem exists_mem_horoball (b : Bool) (y : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ τ : HS 2, τ ∈ HS.piece 2 (hypPiece b) ∧ gaugeSq (bdPt b y) (τ : 𝕄) < ε := by
  set δ := min (1 / 2) ε with hδ
  have h0 : 0 < δ := lt_min (by norm_num) hε
  have h1 : δ ≤ 1 / 2 := min_le_left _ _
  have h2 : δ ≤ ε := min_le_right _ _
  have h3 := Real.cos_sq_add_sin_sq (2 * Real.pi * y)
  have h4 : sgn b ^ 2 = 1 := by rw [sq, sgn_mul_self]
  set v : 𝕄 := mink3 (sgn b) (sgn b * ((1 - δ) * Real.cos (2 * Real.pi * y))) (sgn b * ((1 - δ) * Real.sin (2 * Real.pi * y))) with hv
  have h5 : ‖v.2‖ ^ 2 = (1 - δ) ^ 2 := by
    rw [norm_sq_snd_two, hv, mink3_snd_zero, mink3_snd_one]
    linear_combination (1 - δ) ^ 2 * (Real.cos (2 * Real.pi * y) ^ 2 + Real.sin (2 * Real.pi * y) ^ 2) * h4 + (1 - δ) ^ 2 * h3
  have h6 : ‖v.2‖ = 1 - δ := by
    have := congrArg Real.sqrt h5
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by linarith)] at this
  have h7 : ‖v‖ = 1 := by
    rw [Prod.norm_def, h6, hv, mink3_fst]
    have : ‖sgn b‖ = 1 := by cases b <;> simp [sgn]
    rw [this]; exact max_eq_left (by linarith)
  have hQ : Causal.Flat.minkQ v < 0 := by
    rw [Causal.Flat.minkQ, h5]
    have : v.1 ^ 2 = 1 := by rw [hv, mink3_fst, h4]
    rw [this]; nlinarith
  have hmem : (⟨v, mem_sphere_zero_iff_norm.2 h7⟩ : HS 2) ∈ HS.piece 2 (hypPiece b) := by
    cases b
    · show Causal.Flat.IsFutureTimelike (-v)
      exact ⟨by rw [Prod.fst_neg, hv, mink3_fst]; norm_num [sgn], by rw [Causal.Flat.minkQ_neg]; exact hQ⟩
    · show Causal.Flat.IsFutureTimelike v
      exact ⟨by rw [hv, mink3_fst]; norm_num [sgn], hQ⟩
  refine ⟨⟨v, mem_sphere_zero_iff_norm.2 h7⟩, hmem, ?_⟩
  rw [gaugeSq_eq hmem]
  have e1 : comp b y (⟨v, mem_sphere_zero_iff_norm.2 h7⟩ : HS 2) = 1 - δ := by
    show sgn b * (Real.cos (2 * Real.pi * y) * v.2 0 + Real.sin (2 * Real.pi * y) * v.2 1) = _
    rw [hv, mink3_snd_zero, mink3_snd_one]
    linear_combination (1 - δ) * (Real.cos (2 * Real.pi * y) ^ 2 + Real.sin (2 * Real.pi * y) ^ 2) * h4 + (1 - δ) * h3
  have e2 : rad (⟨v, mem_sphere_zero_iff_norm.2 h7⟩ : HS 2) = (1 - δ) ^ 2 := by
    rw [← h5, norm_sq_snd_two]; rfl
  rw [e1, e2, div_lt_iff₀ (by nlinarith)]
  have e3 : δ < ε * (2 - δ) := by nlinarith
  have e4 := mul_lt_mul_of_pos_left e3 h0
  nlinarith

/-- Two horodiscs meet in a connected set. -/
theorem isPreconnected_inter (b : Bool) (p p' : HS 2) {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') : IsPreconnected (horoball b p C ∩ horoball b p' C') := by
  obtain ⟨K, h1, h2, h3⟩ := HypComplete.convex_cone_horoball b p hC
  obtain ⟨K', k1, k2, k3⟩ := HypComplete.convex_cone_horoball b p' hC'
  set S : Set 𝕄 := {v | v.1 = sgn b}
  have hS : Convex ℝ S := by
    intro v hv w hw α β _ _ hαβ
    show (α • v + β • w).1 = sgn b
    have e1 : v.1 = sgn b := hv
    have e2 : w.1 = sgn b := hw
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, e1, e2, ← add_smul, hαβ, one_smul]
  have hne : ∀ v ∈ S, v ≠ 0 := fun v hv h0 => by
    have e1 : v.1 = sgn b := hv
    rw [h0] at e1
    have := sgn_mul_self b
    rw [← e1] at this; simp at this
  have h4 : IsPreconnected (rayNormalize (HS.pole 2) '' (K ∩ K' ∩ S)) :=
    ((h1.inter k1).inter hS).isPreconnected.image _ fun v hv => (continuousAt_rayNormalize _ (hne v hv.2)).continuousWithinAt
  convert h4 using 1
  ext σ
  constructor
  · rintro ⟨m1, m2⟩
    exact ⟨(σ : 𝕄), ⟨⟨(h3 σ).1 m1, (k3 σ).1 m2⟩, (fst_of_hyp m1.1).1⟩, rayNormalize_raySphere _ σ⟩
  · rintro ⟨v, ⟨⟨m1, m2⟩, m3⟩, rfl⟩
    have hv0 := hne v m3
    have hn := inv_pos.2 (norm_pos_iff.2 hv0)
    exact ⟨(h3 _).2 (by rw [coe_rayNormalize _ hv0]; exact h2 v m1 _ hn), (k3 _).2 (by rw [coe_rayNormalize _ hv0]; exact k2 v m2 _ hn)⟩

end Coord

end

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt lorentz_eq_of_arc bdPt_mem)
open GX.HypComplete (gaugeSq horoball mem_closure_horoball)
open GX.ConeRecut (IsConeRecut pol sector)
open GX.ConeRecutCircle
open GX.ScatterGlue (HasParticle)
open GX.Scatter (IsTurnLift base total)

local notation "𝕄" => Causal.Minkowski 2

section Least

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde} {X X' : HS 2} {j j' : HS 2 → M} {x x' : M} {v₀ v₁ θ : ℝ}

/-- The gauge of `X` at the photon developed at `D v`. -/
abbrev gg (b : Bool) (D : ℝ → ℝ) (v : ℝ) (X : HS 2) : ℝ := gaugeSq (bdPt b (D v)) (X : 𝕄)

theorem gaugeSq_nonneg' (hX : X ∈ HS.piece 2 (hypPiece b)) (y : ℝ) : 0 ≤ gaugeSq (bdPt b y) (X : 𝕄) := by
  rw [gaugeSq_eq hX]
  have := (fst_of_hyp hX).2
  exact div_nonneg (sq_nonneg _) (by linarith)

/-- An HS-map regular at the limit point of another, equal on a connected common part, excludes the singular limit. -/
theorem false_of_regular [T2Space M] {S S' : Set (HS 2)} (hS : IsOpen S) (hS' : IsOpen S') (hj : IsHSMap A S j) (hj' : IsHSMap A S' j') (hc : IsPreconnected (S ∩ S')) {τ : HS 2} (hτ : τ ∈ S ∩ S')
    (heq : j =ᶠ[𝓝 τ] j') (hXS : X ∈ closure S) (hXS' : X ∈ S') (hlim : Tendsto j (𝓝[S] X) (𝓝 x)) (hx : x ∈ A.sing) : False := by
  have h1 : EqOn j j' (S ∩ S') := (hj.mono inter_subset_left).eqOn (hj'.mono inter_subset_right) (hS.inter hS') hc hτ heq
  haveI : (𝓝[S] X).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hXS
  have h2 : Tendsto j' (𝓝[S] X) (𝓝 (j' X)) := (hj'.continuousAt hS' hXS').tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto j (𝓝[S] X) (𝓝 (j' X)) := h2.congr' (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hS'.mem_nhds hXS')] with σ k1 k2 using (h1 ⟨k1, k2⟩).symm)
  have h4 : x = j' X := tendsto_nhds_unique hlim h3
  exact (hj'.2 X hXS').1 (h4 ▸ hx)

/-- **Seen from two photons near `v₀`, the first particles exclude each other**: the first particle seen from `v` is not in the horodisc free of particles at `v'`. -/
theorem eventually_first (h : IsDevDisc A H Z b E D f) (v₀ : ℝ) : ∃ O : Set ℝ, IsOpen O ∧ v₀ ∈ O ∧ ∀ v ∈ O, ∀ v' ∈ O, ∀ {X X' : HS 2} {x x' : M} {j j' : HS 2 → M},
    IsFirst A H Z b E D v X x j → IsFirst A H Z b E D v' X' x' j' → gg b D v' X' ≤ gg b D v' X := by
  haveI := h.surface.1.t2Space
  obtain ⟨N, k, hk⟩ := h.pair.side v₀
  obtain ⟨δ, hδ, hδN⟩ := Metric.isOpen_iff.1 hk.isOpen _ hk.mem
  obtain ⟨ε, hε, hball⟩ := horoball_subset_ball (b := b) (half_pos hδ)
  obtain ⟨τ, hτ, hτε⟩ := exists_mem_horoball b (D v₀) hε
  have hcb : Continuous fun v => bdPt b (D v) := (continuous_bdPt b).comp h.pair.contD
  have hev : ∀ᶠ v in 𝓝 v₀, IsSideMap A H b E D v N k ∧ bdPt b (D v) ∈ Metric.ball (bdPt b (D v₀)) (δ / 2) ∧ gg b D v τ < ε :=
    (hk.eventually h.pair.contD).and ((show ∀ᶠ v in 𝓝 v₀, bdPt b (D v) ∈ Metric.ball (bdPt b (D v₀)) (δ / 2) from hcb.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hδ))).and
      (((continuous_gauge (b := b) τ).comp h.pair.contD).continuousAt.eventually (gt_mem_nhds hτε)))
  obtain ⟨O, hO, hOo, hvO⟩ := eventually_nhds_iff.1 hev
  have hsub : ∀ v ∈ O, horoball b (bdPt b (D v)) ε ⊆ N := fun v hv σ hσ => hδN (by
    have h1 := hball (D v) hσ
    have h2 := (hO v hv).2.1
    rw [Metric.mem_ball] at h1 h2 ⊢
    have h3 : bdPt b (D v₀) = rp1ToBd b (RP1.proj (D v₀)) := rfl
    rw [h3] at h2
    linarith [dist_triangle σ (bdPt b (D v)) (rp1ToBd b (RP1.proj (D v₀)) : HS 2)])
  -- on a small horodisc `j` is `k`
  have hbo : ∀ p C, IsOpen (horoball b p C) := HypComplete.isOpen_horoball b
  have hk' : ∀ v ∈ O, ∀ {X : HS 2} {x : M} {j : HS 2 → M}, IsFirst A H Z b E D v X x j → ∀ C, 0 < C → C ≤ ε → C ≤ gg b D v X → ∀ σ ∈ horoball b (bdPt b (D v)) C, j =ᶠ[𝓝 σ] k := by
    intro v hv X x j r C hC0 hC1 hC2 σ hσ
    have hs1 : horoball b (bdPt b (D v)) C ⊆ horoball b (bdPt b (D v)) (gg b D v X) := fun σ hσ => ⟨hσ.1, hσ.2.trans_le hC2⟩
    have hs2 : horoball b (bdPt b (D v)) C ⊆ N ∩ HS.piece 2 (hypPiece b) := fun σ hσ => ⟨hsub v hv ⟨hσ.1, hσ.2.trans_le hC1⟩, hσ.1⟩
    have hcon : IsPreconnected (horoball b (bdPt b (D v)) C) := by have := isPreconnected_inter b (bdPt b (D v)) (bdPt b (D v)) hC0.le hC0.le; rwa [inter_self] at this
    obtain ⟨V, hV, hVV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (r.germ N k (hO v hv).1)
    obtain ⟨V', hV'V, hV'o, hV'm⟩ := mem_nhds_iff.1 hV
    -- a common point
    obtain ⟨s, hs, hsV⟩ := HypFirstCone.exists_ray_mem (bdPt_mem b (D v)) hσ.1 (hV'o.mem_nhds hV'm)
    have h3 := HypFirstCone.ray_mem_horoball (bdPt_mem b (D v)) hσ hs
    have h4 := (r.hs.mono hs1).eqOn (hk.hs.mono hs2) (hbo _ _) hcon h3 (by
      filter_upwards [hV'o.mem_nhds hsV, (isOpen_hyp b).mem_nhds h3.1] with ρ m1 m2 using hVV ⟨hV'V m1, m2⟩)
    exact h4.eventuallyEq_of_mem ((hbo _ _).mem_nhds hσ)
  -- the gauge is at least `ε`
  have hge : ∀ v ∈ O, ∀ {X : HS 2} {x : M} {j : HS 2 → M}, IsFirst A H Z b E D v X x j → ε ≤ gg b D v X := by
    intro v hv X x j r
    by_contra hlt
    push Not at hlt
    have hC0 : 0 < gg b D v X := by
      rw [gg, gaugeSq_eq r.mem_hyp]
      have h1 := (fst_of_hyp r.mem_hyp).2
      have h2 := comp_le r.mem_hyp (D v)
      exact div_pos (by nlinarith) (by linarith)
    obtain ⟨τ', h1, h2⟩ := exists_mem_horoball b (D v) hC0
    have h3 := hk' v hv r _ hC0 hlt.le le_rfl τ' ⟨h1, h2⟩
    have hXN : X ∈ N ∩ HS.piece 2 (hypPiece b) := ⟨hsub v hv ⟨r.mem_hyp, hlt⟩, r.mem_hyp⟩
    have hs2 : horoball b (bdPt b (D v)) (gg b D v X) ⊆ N ∩ HS.piece 2 (hypPiece b) := fun σ hσ => ⟨hsub v hv ⟨hσ.1, hσ.2.trans hlt⟩, hσ.1⟩
    refine false_of_regular (hbo _ _) (hk.isOpen.inter (isOpen_hyp b)) r.hs hk.hs ?_ ⟨⟨h1, h2⟩, hs2 ⟨h1, h2⟩⟩ h3
      (mem_closure_horoball (HypFirstCone.minkQ_bd (bdPt_mem b _)) r.mem_hyp rfl) hXN r.lim r.mem_sing.2
    rw [inter_eq_left.2 hs2]
    have := isPreconnected_inter b (bdPt b (D v)) (bdPt b (D v)) hC0.le hC0.le; rwa [inter_self] at this
  refine ⟨O, hOo, hvO, fun v hv v' hv' {X X' x x' j j'} r r' => ?_⟩
  by_contra hlt
  push Not at hlt
  have g1 := hge v hv r
  have g2 := hge v' hv' r'
  have t1 : τ ∈ horoball b (bdPt b (D v)) ε := ⟨hτ, (hO v hv).2.2⟩
  have t2 : τ ∈ horoball b (bdPt b (D v')) ε := ⟨hτ, (hO v' hv').2.2⟩
  have e1 := hk' v hv r ε hε le_rfl g1 τ t1
  have e2 := hk' v' hv' r' ε hε le_rfl g2 τ t2
  exact false_of_regular (hbo _ _) (hbo _ _) r.hs r'.hs (isPreconnected_inter b _ _ (hε.le.trans g1) (hε.le.trans g2)) ⟨⟨hτ, t1.2.trans_le g1⟩, ⟨hτ, t2.2.trans_le g2⟩⟩ (e1.trans e2.symm)
    (mem_closure_horoball (HypFirstCone.minkQ_bd (bdPt_mem b _)) r.mem_hyp rfl) ⟨r.mem_hyp, hlt⟩ r.lim r.mem_sing.2

end Least

end

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt lorentz_eq_of_arc bdPt_mem)
open GX.HypComplete (gaugeSq horoball mem_closure_horoball)
open GX.ConeRecut (IsConeRecut pol sector)
open GX.ConeRecutCircle
open GX.ScatterGlue (HasParticle)
open GX.Scatter (IsTurnLift base total)

local notation "𝕄" => Causal.Minkowski 2

section Shift

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde} {X X' : HS 2} {j j' : HS 2 → M} {x x' : M} {v₀ v v' θ θ' : ℝ}

theorem gauge_le_of_move (h : IsDevDisc A H Z b E D f) {g : Causal.Flat.lorentz 2} (hg : g • bdPt b (D v) = bdPt b (D v')) (hgg : ∀ σ : HS 2, gaugeSq (bdPt b (D v')) ((g • σ : HS 2) : 𝕄) = gaugeSq (bdPt b (D v)) (σ : 𝕄))
    (hs : ∃ N k N' k', IsSideMap A H b E D v N k ∧ IsSideMap A H b E D v' N' k' ∧ ∀ σ, k' (g • σ) = k σ) (r : IsFirst A H Z b E D v X x j) (r' : IsFirst A H Z b E D v' X' x' j') :
    gg b D v' X' ≤ gg b D v X := by
  haveI := h.surface.1.t2Space
  obtain ⟨N, k, N', k', h1, h2, h3⟩ := hs
  by_contra hlt
  push Not at hlt
  have hc : Continuous fun σ : HS 2 => g • σ := continuous_const_smul g
  have hbo : ∀ p C, IsOpen (horoball b p C) := HypComplete.isOpen_horoball b
  have hpre : (fun σ : HS 2 => g • σ) ⁻¹' horoball b (bdPt b (D v')) (gg b D v' X') = horoball b (bdPt b (D v)) (gg b D v' X') := by
    ext σ
    show (g • σ ∈ HS.piece 2 (hypPiece b) ∧ gaugeSq (bdPt b (D v')) ((g • σ : HS 2) : 𝕄) < _) ↔ _
    rw [HS.smul_mem_piece_iff, hgg]; rfl
  have hC0 : 0 ≤ gg b D v X := gaugeSq_nonneg' r.mem_hyp _
  have hC0' : 0 ≤ gg b D v' X' := gaugeSq_nonneg' r'.mem_hyp _
  have hCp : 0 < gg b D v X := by
    rw [gg, gaugeSq_eq r.mem_hyp]
    have k1 := (fst_of_hyp r.mem_hyp).2
    have k2 := comp_le r.mem_hyp (D v)
    exact div_pos (by nlinarith) (by linarith)
  have hj' : IsHSMap A (horoball b (bdPt b (D v)) (gg b D v' X')) fun σ => j' (g • σ) := by rw [← hpre]; exact r'.hs.comp_smul_preimage (hbo _ _) g
  -- near the photon
  have g1 := r.germ N k h1
  have g2 : (fun σ => j' (g • σ)) =ᶠ[𝓝[HS.piece 2 (hypPiece b)] bdPt b (D v)] k := by
    have e1 : Tendsto (fun σ : HS 2 => g • σ) (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D v)) (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D v')) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun σ hσ => (HS.smul_mem_piece_iff g).2 hσ⟩
      rw [← hg]; exact (hc.tendsto _).mono_left nhdsWithin_le_nhds
    filter_upwards [e1.eventually (r'.germ N' k' h2)] with σ hσ
    rw [hσ, h3]
  obtain ⟨V, hV, hVV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (g1.trans g2.symm)
  obtain ⟨V', hV'V, hV'o, hV'm⟩ := mem_nhds_iff.1 hV
  obtain ⟨τ, t1, t2⟩ := exists_mem_horoball b (D v) hCp
  obtain ⟨s, hs, hsV⟩ := HypFirstCone.exists_ray_mem (bdPt_mem b (D v)) t1 (hV'o.mem_nhds hV'm)
  have t3 : HypFirstCone.ray (bdPt b (D v)) τ s ∈ horoball b (bdPt b (D v)) (gg b D v X) := HypFirstCone.ray_mem_horoball (bdPt_mem b (D v)) ⟨t1, t2⟩ hs
  refine false_of_regular (hbo _ _) (hbo _ _) r.hs hj' (isPreconnected_inter b _ _ hC0 hC0') ⟨t3, ⟨t3.1, t3.2.trans hlt⟩⟩ ?_
    (mem_closure_horoball (HypFirstCone.minkQ_bd (bdPt_mem b _)) r.mem_hyp rfl) ⟨r.mem_hyp, hlt⟩ r.lim r.mem_sing.2
  filter_upwards [hV'o.mem_nhds hsV, (isOpen_hyp b).mem_nhds t3.1] with ρ m1 m2 using hVV ⟨hV'V m1, m2⟩

/-- The centre of the disc. -/
def ctrPt (b : Bool) : HS 2 := cond b (HS.pole 2) (-HS.pole 2)

theorem coe_ctrPt (b : Bool) : (ctrPt b : 𝕄) = sgn b • base := by
  have h : (HS.pole 2 : 𝕄) = base := rfl
  cases b
  · show ((-HS.pole 2 : HS 2) : 𝕄) = _
    rw [coe_neg_sphere, h]; simp [sgn]
  · show ((HS.pole 2 : HS 2) : 𝕄) = _
    rw [h]; simp [sgn]

theorem ctrPt_mem (b : Bool) : ctrPt b ∈ HS.piece 2 (hypPiece b) := by
  have h := Scatter.base_mem
  have h1 : Causal.Flat.IsFutureTimelike base := ⟨h.2, by rw [h.1]; norm_num⟩
  cases b
  · show Causal.Flat.IsFutureTimelike (-(ctrPt false : 𝕄))
    rw [coe_ctrPt]; simpa [sgn] using h1
  · show Causal.Flat.IsFutureTimelike (ctrPt true : 𝕄)
    rw [coe_ctrPt]; simpa [sgn] using h1

theorem gauge_ctrPt (b : Bool) (y : ℝ) : gaugeSq (bdPt b y) (ctrPt b : 𝕄) = 1 := by
  rw [gaugeSq_eq (ctrPt_mem b), comp, rad, coe_ctrPt]
  simp [Causal.Flat.timeUnit]

theorem rot_ctrPt (b : Bool) (Θ : ℝ) : lor (GTilde.rot Θ) • ctrPt b = ctrPt b := by
  obtain ⟨c, hc, h⟩ := HS.exists_coe_smul (lor (GTilde.rot Θ)) (ctrPt b)
  have h1 : (lor (GTilde.rot Θ) : 𝕄 ≃ₗ[ℝ] 𝕄) (ctrPt b : 𝕄) = (ctrPt b : 𝕄) := by
    rw [coe_ctrPt, map_smul, Scatter.lor_rot, Scatter.turn_self]
  rw [h1] at h
  have h2 := congrArg norm h
  rw [norm_smul, norm_raySphere, norm_raySphere, mul_one, Real.norm_of_nonneg hc.le] at h2
  rw [← h2, one_smul] at h
  exact Subtype.ext h

/-- The rotations of the circle keep the gauge. -/
theorem gauge_rot (b : Bool) (Θ y : ℝ) (σ : HS 2) : gaugeSq (bdPt b (GTilde.rot Θ y)) ((lor (GTilde.rot Θ) • σ : HS 2) : 𝕄) = gaugeSq (bdPt b y) (σ : 𝕄) := by
  obtain ⟨κ, -, h⟩ := gaugeSq_smul_smul (lor (GTilde.rot Θ)) (bdPt b y)
  have h1 := h (ctrPt b)
  rw [rot_ctrPt, ← bdPt_apply, gauge_ctrPt, gauge_ctrPt, mul_one] at h1
  have := h σ
  rw [← bdPt_apply, ← h1, one_mul] at this
  exact this

/-- **The least gauge is periodic.** -/
theorem gauge_add_one {Θ : ℝ} (h : IsDevDisc A H Z b E D (GTilde.rot Θ)) (r : IsFirst A H Z b E D v X x j) (r' : IsFirst A H Z b E D (v + 1) X' x' j') : gg b D (v + 1) X' = gg b D v X := by
  obtain ⟨N, k, hk⟩ := h.pair.side v
  have hk2 : IsSideMap A H b E D (v + 1) _ _ := isSideMap_reparam (φ := fun u : ℝ => u - 1) (c := v + 1) (by fun_prop)
    (by rw [add_sub_cancel_right]; exact isSideMap_smul (D₂ := fun u => GTilde.rot Θ (D u)) hk (GTilde.rot Θ) (Eventually.of_forall fun _ => rfl))
    (Eventually.of_forall fun u => by have := apply_add_int h.pair u (-1); push_cast at this; exact this.symm)
    (Eventually.of_forall fun u => by show D u = GTilde.rot Θ (D (u - 1)); rw [← h.hol, sub_add_cancel])
  have hg : lor (GTilde.rot Θ) • bdPt b (D v) = bdPt b (D (v + 1)) := by rw [← bdPt_apply, h.hol]
  have hgg : ∀ σ : HS 2, gaugeSq (bdPt b (D (v + 1))) ((lor (GTilde.rot Θ) • σ : HS 2) : 𝕄) = gaugeSq (bdPt b (D v)) (σ : 𝕄) := fun σ => by rw [h.hol, gauge_rot]
  refine le_antisymm (gauge_le_of_move h hg hgg ⟨N, k, _, _, hk, hk2, fun σ => by rw [inv_smul_smul]⟩ r r') ?_
  refine gauge_le_of_move h (g := (lor (GTilde.rot Θ))⁻¹) (by rw [← hg, inv_smul_smul]) (fun σ => ?_) ⟨_, _, N, k, hk2, hk, fun σ => rfl⟩ r' r
  have := hgg ((lor (GTilde.rot Θ))⁻¹ • σ)
  rw [smul_inv_smul] at this; exact this.symm

end Shift

section Pair

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde} {X : HS 2} {j : HS 2 → M} {x x' : M} {v₀ θ θ' : ℝ}

/-- **The momentum of two particles, with their positions.** If the first particle is seen along a ray, at `X`, the second one has a position `Y ≠ X` after the cut and the holonomy is `δ⁻¹ P̃_X P̃_Y`. -/
theorem IsRay.pair (h : IsDevDisc A H Z b E D f) (hM : Massive A H) (r : IsRay A H Z b E D v₀ X x j) (hx : HasParticle A x θ) (hθ : θ ≤ 2 * Real.pi) (hx' : HasParticle A x' θ') (hθ' : θ' ≤ 2 * Real.pi)
    (hne : x ≠ x') (h1 : H ∩ A.sing = {x, x'}) :
    ∃ (Y : HS 2) (P P' : GTilde), Y ∈ HS.piece 2 (hypPiece b) ∧ X ≠ Y ∧ IsTurnLift (ctr b X) θ P ∧ IsTurnLift (ctr b Y) θ' P' ∧ f = total [P, P'] := by
  haveI := h.surface.1.t2Space
  have hπ := Real.pi_pos
  obtain ⟨F⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece r.mem_hyp)
  obtain ⟨q, hq⟩ := exists_angle F r.mem_hyp
  have hq : IsPolar b F q := hq
  set φ₀ := q⁻¹ (D v₀) * (2 * Real.pi) with hφ₀
  have hφ₁ : D v₀ = q (φ₀ / (2 * Real.pi)) := by rw [hφ₀, mul_div_cancel_right₀ _ (by positivity), GTilde.apply_inv_apply]
  obtain ⟨hθ0, u, T₁, k1, k2, k3, k4⟩ := r.exists_cut h.surface h.region h.pair h.mono h.hol hx hθ F hq hφ₁
  obtain ⟨η, e1, e2, e3, e4⟩ := ConeRecut.exists_widen hθ0 hθ (a := φ₀ - 2 * u) (b := φ₀ + 2 * u) (by linarith) (by linarith)
  obtain ⟨U, A', E', D', S, m1, m2, m3, m4, m5, m6⟩ := k4 u ⟨k1, le_rfl⟩ T₁ ⟨k3, le_rfl⟩ η ⟨e1, e2, e3, e4⟩
  obtain ⟨c1, c2, c3, c4⟩ := h.cut hM S m1 m2 m3 m4
  have f1 : x' ∈ (H ∩ A.sing) \ {x} := by rw [h1]; exact ⟨Or.inr rfl, hne.symm⟩
  set xU : U := ⟨x', S.closure_subset (subset_closure f1.1.1)⟩
  have h1' : (Subtype.val ⁻¹' H : Set U) ∩ A'.sing = {xU} := by
    ext z; rw [c3, h1]; constructor
    · rintro ⟨hz | hz, hz'⟩
      · exact absurd hz hz'
      · exact Subtype.ext hz
    · rintro rfl; rw [← h1]; exact f1
  obtain ⟨Y, x₂, j', r'⟩ := exists_first c1.surface c1.region c1.compact c1.pair c1.onto (by rw [h1']; exact ⟨_, rfl⟩) (c1.reg v₀)
  obtain rfl : x₂ = xU := by have := r'.mem_sing; rw [h1'] at this; exact this
  have t := r'.toIsRay.holonomy_of_one c1 c2 (c4 xU f1 θ' hx') hθ' h1'
  refine ⟨Y, _, _, r'.mem_hyp, ?_, hq.isTurnLift r.mem_hyp θ, t, ?_⟩
  swap
  · refine (ScatterProduct.eq_of_recut (f := f) (q := q) (θ := θ) rfl).trans ?_
    rw [ScatterProduct.total_cons, Scatter.total_singleton]
  -- if the two positions are equal, the two limits along the ray are equal
  rintro rfl
  have hang := eventually_ang hq h.pair k1 hφ₁ r.near m6
  obtain ⟨K, d1, d2, d3⟩ := isSideMap_widened S h.pair hq m1 hang
  have hav : q⁻¹ (D v₀) * (2 * Real.pi) = φ₀ := rfl
  have hD' : D' v₀ = q (η φ₀ / (2 * Real.pi)) := hang.self_of_nhds.2.2
  have hφI : φ₀ ∈ Ioo (φ₀ - 4 * u) (φ₀ + 4 * u) := ⟨by linarith, by linarith⟩
  have hηI : η φ₀ ∈ Ioo (φ₀ - 4 * u) (φ₀ + 4 * u + (2 * Real.pi - θ)) := by rw [← S.recut.h_image]; exact mem_image_of_mem _ hφI
  obtain ⟨hl', w, T, w1, w2, w3, w4, w5, -⟩ := r'.toIsRay.sector_at F (φ₀ := η φ₀) (by rw [hD', hq])
  set ω := min w (min (η φ₀ - (φ₀ - 4 * u)) (φ₀ + 4 * u + (2 * Real.pi - θ) - η φ₀))
  have hω : 0 < ω := lt_min w1 (lt_min (by linarith [hηI.1]) (by linarith [hηI.2]))
  have ω1 : ω ≤ w := min_le_left _ _
  have ω2 : ω ≤ η φ₀ - (φ₀ - 4 * u) := (min_le_right _ _).trans (min_le_left _ _)
  have ω3 : ω ≤ φ₀ + 4 * u + (2 * Real.pi - θ) - η φ₀ := (min_le_right _ _).trans (min_le_right _ _)
  set S₀ := sector F (Ioo (η φ₀ - ω) (η φ₀ + ω)) (Real.pi / 4)
  have hS₀o : IsOpen S₀ := ConeRecut.isOpen_sector F isOpen_Ioo (by linarith)
  have hS₀c : IsPreconnected S₀ := (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (ConeRecut.continuous_pol F).continuousOn
  have s1 : IsHSMap A' S₀ j' := w4.mono (image_mono (Set.prod_mono (Ioo_subset_Ioo_right w2.le) (Ioo_subset_Ioo (by linarith) (by linarith))))
  have s2 : IsHSMap A' S₀ K := d2.mono (image_mono (Set.prod_mono (Ioo_subset_Ioo_right S.lt_t₁.le) (Ioo_subset_Ioo (by linarith) (by linarith))))
  have g1 := r'.germ _ K d1
  have hmem : ∀ t ∈ Ioo 0 (Real.pi / 4), pol F (t, η φ₀) ∈ S₀ := fun t ht => ⟨(t, η φ₀), ⟨ht, by constructor <;> linarith⟩, rfl⟩
  have e5 : Tendsto (fun t : ℝ => pol F (t, η φ₀)) (𝓝[<] (Real.pi / 4)) (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D' v₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [hD', hq]
      exact (((ConeRecut.continuous_pol F).comp (continuous_id.prodMk continuous_const)).tendsto (Real.pi / 4)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 4 by positivity)] with t ht
      exact (ConeRecut.pol_mem_hypPiece_iff F r.mem_hyp ht.1.le (by linarith [ht.2]) _).2 ht.2
  obtain ⟨O, hO, hOO⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 g1
  obtain ⟨O', hO'O, hO'o, hO'm⟩ := mem_nhds_iff.1 hO
  obtain ⟨t', ⟨o1, o2⟩, o3⟩ := ((e5.eventually (inter_mem (mem_nhdsWithin_of_mem_nhds (hO'o.mem_nhds hO'm)) self_mem_nhdsWithin)).and (Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 4 by positivity))).exists
  have hEq := s1.eqOn s2 hS₀o hS₀c (hmem t' o3) (by
    filter_upwards [hO'o.mem_nhds o1, (isOpen_hyp b).mem_nhds o2] with σ h5 h6
    exact hOO ⟨hO'O h5, h6⟩)
  have l1 : Tendsto (fun t => (j' (pol F (t, η φ₀)) : M)) (𝓝[>] 0) (𝓝 x') := (continuous_subtype_val.tendsto xU).comp hl'
  have l2 := (r.sector_at F (φ₀ := φ₀) (by rw [← hq, ← hφ₁])).1
  refine hne (tendsto_nhds_unique l2 (l1.congr' ?_))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 4 by positivity)] with t ht
  rw [hEq (hmem t ht)]
  exact d3 t ⟨ht.1, ht.2.trans S.lt_t₁⟩ φ₀ hφI

end Pair

end

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt lorentz_eq_of_arc bdPt_mem)
open GX.HypComplete (gaugeSq horoball mem_closure_horoball)
open GX.ConeRecut (IsConeRecut pol sector)
open GX.ConeRecutCircle
open GX.ScatterGlue (HasParticle)
open GX.Scatter (IsTurnLift base total Dl IsMat Hyp)
open Causal.Flat (minkB minkQ)
open scoped MatrixGroups

local notation "𝕄" => Causal.Minkowski 2

section Algebra

variable {p p' : 𝕄} {P P' : GTilde} {β β' Θ : ℝ}

theorem one_le_fst (hp : p ∈ Hyp) : 1 ≤ p.1 := by
  have h1 := hp.1
  rw [minkQ_coords] at h1
  nlinarith [hp.2, sq_nonneg (p.2 0), sq_nonneg (p.2 1)]

/-- **The distance of the first particle to the centre** is given by the three angles. -/
theorem fst_of_pair (hP : IsTurnLift p (2 * β) P) (hP' : IsTurnLift p' (2 * β') P') (h : GTilde.rot Θ = total [P, P']) :
    p.1 * (Real.sin β * Real.sin (Θ / 2)) = -Real.cos β' - Real.cos β * Real.cos (Θ / 2) := by
  have h1 := one_le_fst hP.mem_hyp
  set η := Real.arcosh p.1
  have hη : Real.cosh η = -minkB p base := by
    rw [Real.cosh_arcosh h1, minkB_coords]; simp [Causal.Flat.timeUnit]
  have hPi : IsTurnLift p (2 * (-β)) P⁻¹ := by
    obtain ⟨g, h2, rfl⟩ := hP
    refine ⟨g, h2, ?_⟩
    rw [mul_inv_rev, mul_inv_rev, inv_inv, rot_inv, mul_assoc, show 2 * -β = -(2 * β) by ring]
  have hR : IsTurnLift base (2 * (Θ / 2)) (GTilde.rot Θ) := ⟨1, by
    have : lor (1 : GTilde) = 1 := by rw [lor, map_one, map_one]
    rw [this]; rfl, by rw [one_mul, inv_one, mul_one]; congr 1; ring⟩
  obtain ⟨A, hA, htA⟩ := Scatter.pair_trace hη hPi hR
  -- the matrix of `P'`
  obtain ⟨g, -, hg⟩ := hP'
  obtain ⟨G, hG⟩ := Scatter.exists_isMat g
  have hB : IsMat (G * slRot β' * G⁻¹) P' := by
    have := (hG.mul (Scatter.isMat_rot (2 * β'))).mul hG.inv
    rwa [← hg, show 2 * β' / 2 = β' by ring] at this
  have e1 : total [P⁻¹, GTilde.rot Θ] = GTilde.delta⁻¹ * GTilde.delta⁻¹ * P' := by
    rw [h, ScatterProduct.total_cons, Scatter.total_singleton, ScatterProduct.total_cons, Scatter.total_singleton]
    have hc : ∀ g, GTilde.delta⁻¹ * g = g * GTilde.delta⁻¹ := fun g => (Subgroup.mem_center_iff.1 (Subgroup.inv_mem _ GTilde.delta_mem_center) g).symm
    rw [hc P, mul_assoc, mul_assoc P]
    rw [hc (P⁻¹ * (P * (GTilde.delta⁻¹ * P')))]
    rw [inv_mul_cancel_left, mul_assoc, mul_assoc, hc P']
  have hC : IsMat ((-1) * (-1) * (G * slRot β' * G⁻¹)) (total [P⁻¹, GTilde.rot Θ]) := by
    rw [e1]; exact (Scatter.isMat_delta_inv.mul Scatter.isMat_delta_inv).mul hB
  rw [hA.unique hC] at htA
  have e2 : ((-1 : SL(2, ℝ)) * (-1) * (G * slRot β' * G⁻¹)) = G * slRot β' * G⁻¹ := by rw [neg_mul_neg, one_mul, one_mul]
  rw [e2, sl_trace_conj] at htA
  have e3 : Matrix.trace ((slRot β' : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 2 * Real.cos β' := by
    simp [slRot, Matrix.trace_fin_two_of]; ring
  rw [e3, Dl, Real.sin_neg, Real.cos_neg, Real.cosh_arcosh h1] at htA
  linarith

/-- **The angles of an elliptic disc of two particles**: `β + β' > π + Θ/2`, and the rapidity. -/
theorem angles_of_pair (hβ : β ∈ Ioo 0 Real.pi) (hβ' : β' ∈ Ioo 0 Real.pi) (hP : IsTurnLift p (2 * β) P) (hP' : IsTurnLift p' (2 * β') P') (hne : p ≠ p') (hΘ : 0 < Θ)
    (he : GTilde.IsElliptic (GTilde.rot Θ)) (h : GTilde.rot Θ = total [P, P']) :
    Θ / 2 + Real.pi < β + β' ∧ Θ < 2 * Real.pi ∧ ∀ η, Real.cosh η = -minkB p p' → Real.cos (Θ / 2) = Dl η β β' := by
  have h1 := ScatterGlue.one_le_minkB hP.mem_hyp hP'.mem_hyp
  have key : ∀ η, Real.cosh η = -minkB p p' → η ≠ 0 ∧ Dl η β β' < 1 := fun η hη => by
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [h0, Real.cosh_zero] at hη
      exact hne (Scatter.eq_of_cosh_eq_one hP.mem_hyp hP'.mem_hyp hη.symm)
    · have h2 := Scatter.pair_trSq hη hP hP'
      rw [← h] at h2
      have h3 : PSL2.trSq (GTilde.toPSL (GTilde.rot Θ)) < 4 := he
      rw [h2] at h3
      nlinarith
  have hη : Real.cosh (Real.arcosh (-minkB p p')) = -minkB p p' := Real.cosh_arcosh h1
  obtain ⟨k1, k2⟩ := key _ hη
  have hs : Real.pi < β + β' := by
    rcases lt_trichotomy (β + β') Real.pi with h3 | h3 | h3
    · have := (Scatter.pair_negative hη hP hP' hβ hβ' h3 k2).2.2.2
      rw [← h, GTilde.angle_rot] at this
      linarith
    · exact absurd (Scatter.one_le_Dl hβ h3) (not_le.2 k2)
    · exact h3
  have h4 := Scatter.pair_angle_lt hη k1 hP hP' hβ hβ' hs k2
  rw [← h, GTilde.angle_rot] at h4
  refine ⟨by linarith, by linarith [hβ.2, hβ'.2], fun η' hη' => ?_⟩
  have h5 := (Scatter.pair_elliptic hη' hP hP' hβ hβ' hs (key η' hη').2).2.1
  rwa [← h, GTilde.angle_rot] at h5

end Algebra

end

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt bdPt_mem)
open GX.HypComplete (gaugeSq horoball)
open GX.ScatterGlue (HasParticle)
open GX.Scatter (IsTurnLift base total Dl Hyp)

local notation "𝕄" => Causal.Minkowski 2

section Outward

variable {b : Bool} {X X' : HS 2} {y : ℝ}

/-- `X` is on the ray from the centre to the photon over `y`. -/
def IsOutward (b : Bool) (y : ℝ) (X : HS 2) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ (X : 𝕄) = mink3 (sgn b) (sgn b * (K * Real.cos (2 * Real.pi * y))) (sgn b * (K * Real.sin (2 * Real.pi * y)))

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by rw [sq, sgn_mul_self]

theorem ctr_fst (hX : X ∈ HS.piece 2 (hypPiece b)) : (ctr b X).1 = 1 / √(1 - rad X) := by
  have h1 := (fst_of_hyp hX).1
  have h2 : -Causal.Flat.minkQ (X : 𝕄) = 1 - rad X := by
    rw [minkQ_coords, h1, rad, sgn_sq]; ring
  rw [ctr, Prod.smul_fst, smul_eq_mul, h2, h1, div_mul_eq_mul_div]
  congr 1; exact sgn_mul_self b

theorem rad_of_outward {K : ℝ} (h : (X : 𝕄) = mink3 (sgn b) (sgn b * (K * Real.cos (2 * Real.pi * y))) (sgn b * (K * Real.sin (2 * Real.pi * y)))) : rad X = K ^ 2 := by
  rw [rad, h, mink3_snd_zero, mink3_snd_one]
  have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * y)
  have h2 := sgn_sq b
  linear_combination K ^ 2 * (Real.cos (2 * Real.pi * y) ^ 2 + Real.sin (2 * Real.pi * y) ^ 2) * h2 + K ^ 2 * h1

/-- The position is determined by the direction and the distance to the centre. -/
theorem IsOutward.unique (hX : X ∈ HS.piece 2 (hypPiece b)) (hX' : X' ∈ HS.piece 2 (hypPiece b)) (h : IsOutward b y X) (h' : IsOutward b y X') (hc : (ctr b X).1 = (ctr b X').1) : X = X' := by
  obtain ⟨K, hK, e⟩ := h
  obtain ⟨K', hK', e'⟩ := h'
  have r1 := rad_of_outward e
  have r2 := rad_of_outward e'
  have s1 := (fst_of_hyp hX).2
  have s2 := (fst_of_hyp hX').2
  rw [ctr_fst hX, ctr_fst hX'] at hc
  have h1 : √(1 - rad X) = √(1 - rad X') := by
    have := congrArg (fun t => t⁻¹) hc
    simpa using this
  have h2 : 1 - rad X = 1 - rad X' := by
    have := congrArg (fun t => t ^ 2) h1
    simpa only [Real.sq_sqrt (show 0 ≤ 1 - rad X by linarith), Real.sq_sqrt (show 0 ≤ 1 - rad X' by linarith)] using this
  have h3 : K = K' := by
    have : K ^ 2 = K' ^ 2 := by rw [← r1, ← r2]; linarith
    exact (pow_left_inj₀ hK hK' two_ne_zero).1 this
  exact Subtype.ext (by rw [e, e', h3])

/-- **A photon at which the gauge of `X` is the least is in the direction of `X`.** -/
theorem isOutward_of_isLocalMin (hX : X ∈ HS.piece 2 (hypPiece b)) (h : IsLocalMin (fun y => gaugeSq (bdPt b y) (X : 𝕄)) y) : IsOutward b y X := by
  obtain ⟨h1, h2⟩ := fst_of_hyp hX
  have h3 : IsLocalMax (fun y => comp b y X) y := by
    filter_upwards [h] with z hz
    rw [gaugeSq_eq hX, gaugeSq_eq hX, div_le_div_iff_of_pos_right (by linarith)] at hz
    have k1 := comp_le hX y
    have k2 := comp_le hX z
    nlinarith
  set c := Real.cos (2 * Real.pi * y)
  set s := Real.sin (2 * Real.pi * y)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  set a₀ := (X : 𝕄).2 0
  set a₁ := (X : 𝕄).2 1
  have hπ := Real.pi_pos
  have hd : HasDerivAt (fun y => comp b y X) (sgn b * (-(s * (2 * Real.pi)) * a₀ + c * (2 * Real.pi) * a₁)) y := by
    have e1 : HasDerivAt (fun y : ℝ => 2 * Real.pi * y) (2 * Real.pi) y := by simpa using (hasDerivAt_id y).const_mul (2 * Real.pi)
    have e2 := (e1.cos.mul_const a₀).add (e1.sin.mul_const a₁)
    have e3 := e2.const_mul (sgn b)
    refine e3.congr_deriv ?_
    show sgn b * (-s * (2 * Real.pi) * a₀ + c * (2 * Real.pi) * a₁) = _
    ring
  have h4 := h3.hasDerivAt_eq_zero hd
  have hs0 : sgn b ≠ 0 := fun h0 => by have := sgn_mul_self b; rw [h0] at this; simp at this
  have h5 : s * a₀ = c * a₁ := by
    have := (mul_eq_zero.1 h4).resolve_left hs0
    have h6 : 2 * Real.pi * (c * a₁ - s * a₀) = 0 := by linarith
    have := (mul_eq_zero.1 h6).resolve_left (by positivity)
    linarith
  set K := sgn b * (c * a₀ + s * a₁) with hK
  have hss := sgn_sq b
  have e0 : a₀ = sgn b * (K * c) := by rw [hK]; linear_combination (-(c ^ 2 * a₀ + c * s * a₁)) * hss + (-a₀) * hcs + s * h5
  have e1 : a₁ = sgn b * (K * s) := by rw [hK]; linear_combination (-(c * s * a₀ + s ^ 2 * a₁)) * hss + (-a₁) * hcs - c * h5
  have hcomp : ∀ z, comp b z X = K * Real.cos (2 * Real.pi * (z - y)) := fun z => by
    show sgn b * (Real.cos (2 * Real.pi * z) * a₀ + Real.sin (2 * Real.pi * z) * a₁) = _
    rw [show 2 * Real.pi * (z - y) = 2 * Real.pi * z - 2 * Real.pi * y by ring, Real.cos_sub]
    show _ = K * (Real.cos (2 * Real.pi * z) * c + Real.sin (2 * Real.pi * z) * s)
    rw [e0, e1]
    linear_combination (K * (Real.cos (2 * Real.pi * z) * c + Real.sin (2 * Real.pi * z) * s)) * hss
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push Not at hneg
    have hc : Tendsto (fun t : ℝ => y + t) (𝓝[>] 0) (𝓝 y) := by
      have : Tendsto (fun t : ℝ => y + t) (𝓝 0) (𝓝 (y + 0)) := (by fun_prop : Continuous fun t : ℝ => y + t).tendsto 0
      rw [add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, h6, h7⟩ := ((hc.eventually h3).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
    simp only [hcomp] at h6
    rw [show y + t - y = t by ring, sub_self, mul_zero, Real.cos_zero, mul_one] at h6
    have h8 : Real.cos (2 * Real.pi * t) < Real.cos 0 := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by nlinarith [h7.2]) (by have := h7.1; positivity)
    rw [Real.cos_zero] at h8
    nlinarith
  exact ⟨K, hK0, mink3_ext (by rw [mink3_fst]; exact h1) (by rw [mink3_snd_zero]; exact e0) (by rw [mink3_snd_one]; exact e1)⟩

end Outward

section Least

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} {Θ : ℝ}

theorem tendsto_gauge {D : ℝ → ℝ} (hD : Continuous D) {v : ℕ → ℝ} {X : ℕ → HS 2} {v' : ℝ} {X' : HS 2} (hX' : X' ∈ HS.piece 2 (hypPiece b)) (hv : Tendsto v atTop (𝓝 v'))
    (hX : Tendsto X atTop (𝓝 X')) : Tendsto (fun n => gg b D (v n) (X n)) atTop (𝓝 (gg b D v' X')) := by
  have h1 : Tendsto (fun n => (bdPt b (D (v n)) : 𝕄)) atTop (𝓝 (bdPt b (D v') : 𝕄)) := ((continuous_subtype_val.comp ((continuous_bdPt b).comp hD)).tendsto v').comp hv
  have h2 : Tendsto (fun n => (X n : 𝕄)) atTop (𝓝 (X' : 𝕄)) := (continuous_subtype_val.tendsto X').comp hX
  have h3 : Continuous fun p : 𝕄 × 𝕄 => Causal.Flat.minkB p.1 p.2 := by unfold Causal.Flat.minkB; fun_prop
  have h4 : Continuous fun p : 𝕄 => -Causal.Flat.minkQ p := by unfold Causal.Flat.minkQ; fun_prop
  have h5 : Tendsto (fun n => Causal.Flat.minkB (bdPt b (D (v n)) : 𝕄) (X n : 𝕄)) atTop (𝓝 (Causal.Flat.minkB (bdPt b (D v') : 𝕄) (X' : 𝕄))) := (h3.tendsto (_, _)).comp (h1.prodMk_nhds h2)
  have h6 : Tendsto (fun n => -Causal.Flat.minkQ (X n : 𝕄)) atTop (𝓝 (-Causal.Flat.minkQ (X' : 𝕄))) := (h4.tendsto _).comp h2
  exact (h5.pow 2).div h6 (neg_pos.2 (minkQ_lt_zero_of_mem_hypPiece hX')).ne'

/-- **There is a photon whose first particle is on the ray from the centre to it.** -/
theorem exists_outward (h : IsDevDisc A H Z b E D (GTilde.rot Θ)) (hne : (H ∩ A.sing).Nonempty) {R : ℝ} (hR1 : R < 1)
    (hR : ∀ {v X x j}, IsFirst A H Z b E D v X x j → rad X ≤ R) : ∃ v X x j, IsFirst A H Z b E D v X x j ∧ IsOutward b (D v) X := by
  choose X x j r using fun v => exists_first (v₀ := v) h.surface h.region h.compact h.pair h.onto hne (h.reg v)
  set C : ℝ → ℝ := fun v => gg b D v (X v) with hC
  have hCp : ∀ v, C (v + 1) = C v := fun v => gauge_add_one h (r v) (r (v + 1))
  have hCn : ∀ v (n : ℤ), C (v + n) = C v := fun v n => by
    have hp : ∀ v (n : ℕ), C (v + n) = C v := fun v n => by
      induction n with
      | zero => simp
      | succ n ih => push_cast; rw [← add_assoc, hCp, ih]
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact_mod_cast hp v n
    · have := hp (v + ((-(n : ℤ) : ℤ) : ℝ)) n
      push_cast at this ⊢
      rw [show v + -(n : ℝ) + n = v by ring] at this
      exact this.symm
  -- the infimum on a period
  have hC0 : ∀ v, 0 ≤ C v := fun v => gaugeSq_nonneg' (r v).mem_hyp _
  have hbd : BddBelow (C '' Icc 0 1) := ⟨0, by rintro _ ⟨v, -, rfl⟩; exact hC0 v⟩
  have hneI : (C '' Icc (0 : ℝ) 1).Nonempty := ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨w, -, hw, hwm⟩ := exists_seq_tendsto_sInf hneI hbd
  choose v hv hvw using hwm
  set m := sInf (C '' Icc 0 1)
  have hCm : ∀ t, m ≤ C t := fun t => by
    have h1 : C t = C (Int.fract t) := by rw [← hCn (Int.fract t) ⌊t⌋, Int.fract_add_floor]
    rw [h1]
    exact csInf_le hbd ⟨_, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩
  -- a compact set of positions
  have hclosed : IsClosed {σ : HS 2 | (σ : 𝕄).1 = sgn b ∧ rad σ ≤ R} := by
    have c1 : Continuous fun σ : HS 2 => (σ : 𝕄).1 := continuous_fst.comp continuous_subtype_val
    have c2 : Continuous fun σ : HS 2 => (σ : 𝕄).2 := continuous_snd.comp continuous_subtype_val
    have c3 : Continuous fun σ : HS 2 => rad σ := by
      unfold rad; exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp c2).pow 2).add (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp c2).pow 2)
    exact (isClosed_eq c1 continuous_const).inter (isClosed_le c3 continuous_const)
  have hQ : IsCompact (Icc (0 : ℝ) 1 ×ˢ {σ : HS 2 | (σ : 𝕄).1 = sgn b ∧ rad σ ≤ R}) := isCompact_Icc.prod hclosed.isCompact
  obtain ⟨⟨v', X'⟩, ⟨hv', hX'1, hX'2⟩, φ, hφ, hlim⟩ := hQ.tendsto_subseq (x := fun n => (v n, X (v n))) fun n => ⟨hv n, (fst_of_hyp (r (v n)).mem_hyp).1, hR (r (v n))⟩
  have hlim1 : Tendsto (fun n => v (φ n)) atTop (𝓝 v') := (continuous_fst.tendsto _).comp hlim
  have hlim2 : Tendsto (fun n => X (v (φ n))) atTop (𝓝 X') := (continuous_snd.tendsto _).comp hlim
  have hX'h : X' ∈ HS.piece 2 (hypPiece b) := by
    have hQ' : Causal.Flat.minkQ (X' : 𝕄) < 0 := by
      rw [minkQ_coords, hX'1, sgn_sq]; unfold rad at hX'2; linarith
    cases b
    · show Causal.Flat.IsFutureTimelike (-(X' : 𝕄))
      exact ⟨by rw [Prod.fst_neg, hX'1]; norm_num [sgn], by rw [Causal.Flat.minkQ_neg]; exact hQ'⟩
    · show Causal.Flat.IsFutureTimelike (X' : 𝕄)
      exact ⟨by rw [hX'1]; norm_num [sgn], hQ'⟩
  have hlimg : Tendsto (fun n => C (v (φ n))) atTop (𝓝 (gg b D v' X')) := tendsto_gauge h.pair.contD hX'h hlim1 hlim2
  have hm : gg b D v' X' = m := tendsto_nhds_unique hlimg (by
    have h1 := hw.comp hφ.tendsto_atTop
    refine h1.congr fun n => ?_
    exact (hvw (φ n)).symm)
  obtain ⟨O, hO, hv'O, hOO⟩ := eventually_first h v'
  have hCv' : C v' = m := by
    refine le_antisymm ?_ (hCm v')
    have h1 : Tendsto (fun n => gg b D v' (X (v (φ n)))) atTop (𝓝 (gg b D v' X')) := tendsto_gauge (v := fun _ => v') h.pair.contD hX'h tendsto_const_nhds hlim2
    rw [← hm]
    refine ge_of_tendsto h1 ?_
    filter_upwards [hlim1.eventually (hO.mem_nhds hv'O)] with n hn
    exact hOO _ hn _ hv'O (r (v (φ n))) (r v')
  refine ⟨v', X v', x v', j v', r v', isOutward_of_isLocalMin (r v').mem_hyp ?_⟩
  have h1 := h.pair.isOpenMap.image_mem_nhds (hO.mem_nhds hv'O)
  filter_upwards [h1] with y hy
  obtain ⟨t, ht, rfl⟩ := hy
  calc gaugeSq (bdPt b (D v')) (X v' : 𝕄) = m := hCv'
    _ ≤ C t := hCm t
    _ ≤ _ := hOO _ hv'O _ ht (r v') (r t)

end Least

end

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt bdPt_mem)
open GX.ConeRecut (pol sector)
open GX.ConeRecutCircle
open GX.ScatterGlue (HasParticle)
open GX.Scatter (IsTurnLift base total Dl Hyp)

local notation "𝕄" => Causal.Minkowski 2

section Rotate

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde} {X : HS 2} {j : HS 2 → M} {x : M} {v Θ : ℝ}

/-- A ray, when the development is moved by an element of `G̃`. -/
theorem IsRay.move (h : IsHypSidePair A Z H b E D) (hA : IsSingularHSSurface M A) (r : IsRay A H Z b E D v X x j) (γ : GTilde) :
    IsRay A H Z b E (fun s => γ (D s)) v (lor γ • X) x fun σ => j ((lor γ)⁻¹ • σ) := by
  have hπ := Real.pi_pos
  set G := lor γ
  have hb : ∀ s, G⁻¹ • bdPt b (γ (D s)) = bdPt b (D s) := fun s => by rw [bdPt_apply, inv_smul_smul]
  have hc : Continuous fun σ : HS 2 => G⁻¹ • σ := continuous_const_smul _
  refine ⟨(HS.smul_mem_piece_iff G).2 r.mem_hyp, r.mem_sing, ?_, fun N k hk => ?_, fun F => ?_⟩
  · filter_upwards [r.near] with s hs
    show j (G⁻¹ • bdPt b (γ (D s))) = _
    rw [hb]; exact hs
  · obtain ⟨N', k', hk'⟩ := h.side v
    have g1 := r.germ N' k' hk'
    have g2 := (isHypSidePair_smul h γ).germ_eq hA (isSideMap_smul (D₂ := fun s => γ (D s)) hk' γ (Eventually.of_forall fun _ => rfl)) hk
    refine EventuallyEq.trans ?_ g2
    have e1 : Tendsto (fun σ : HS 2 => G⁻¹ • σ) (𝓝[HS.piece 2 (hypPiece b)] bdPt b (γ (D v))) (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D v)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun σ hσ => (HS.smul_mem_piece_iff _).2 hσ⟩
      have := hc.tendsto (bdPt b (γ (D v)))
      rw [hb] at this; exact this.mono_left nhdsWithin_le_nhds
    exact e1.eventually g1
  · obtain ⟨F'⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece r.mem_hyp)
    obtain ⟨c, hc'⟩ := smul_pol_eq (rfl : G • X = G • X) r.mem_hyp F' F
    have hpol : ∀ t φ, G⁻¹ • pol F (t, φ) = pol F' (t, φ - c) := fun t φ => by
      rw [inv_smul_eq_iff, hc', sub_add_cancel]
    obtain ⟨φ₀, h1, h2, h3⟩ := r.sec F'
    have hφ : pol F (Real.pi / 4, φ₀ + c) = bdPt b (γ (D v)) := by
      rw [← hc', h1, bdPt_apply]
    refine ⟨φ₀ + c, hφ, ?_, fun ε hε => ?_⟩
    · simpa only [hpol, add_sub_cancel_right] using h2
    · obtain ⟨a', b', t₂, k1, k2, k3, k4, k5, k6, k7⟩ := h3 ε hε
      have hpres : ∀ σ ∈ sector F (Ioo (a' + c) (b' + c)) t₂, G⁻¹ • σ ∈ sector F' (Ioo a' b') t₂ := by
        rintro _ ⟨⟨t, φ⟩, ⟨m1, m2⟩, rfl⟩
        exact ⟨(t, φ - c), ⟨m1, by constructor <;> linarith [m2.1, m2.2]⟩, (hpol t φ).symm⟩
      refine ⟨a' + c, b' + c, t₂, ⟨by linarith [k1.1], by linarith [k1.2]⟩, by linarith, k3, k4, ?_, ?_, fun φ hφ' => ?_⟩
      · exact (k5.comp_smul_preimage (ConeRecut.isOpen_sector F' isOpen_Ioo (by linarith)) G⁻¹).mono hpres
      · exact fun σ hσ τ hτ hst => MulAction.injective G⁻¹ (k6 (hpres σ hσ) (hpres τ hτ) hst)
      · show j (G⁻¹ • pol F (Real.pi / 4, φ)) ∈ Z
        rw [hpol]; exact k7 _ ⟨by linarith [hφ'.1], by linarith [hφ'.2]⟩

/-- A disc when the development is turned. -/
theorem IsDevDisc.rotate (h : IsDevDisc A H Z b E D (GTilde.rot Θ)) (c : ℝ) : IsDevDisc A H Z b E (fun s => GTilde.rot c (D s)) (GTilde.rot Θ) := by
  refine ⟨h.surface, h.region, h.compact, isHypSidePair_smul h.pair _, (GTilde.strictMono _).comp h.mono, fun y => ?_, fun s => ?_, h.reg⟩
  · obtain ⟨s, hs⟩ := h.onto ((GTilde.rot c)⁻¹ y)
    exact ⟨s, by rw [hs, GTilde.apply_inv_apply]⟩
  · rw [h.hol, GTilde.rot_apply, GTilde.rot_apply, GTilde.rot_apply, GTilde.rot_apply]; ring

/-- An outward position turns with the photon. -/
theorem IsOutward.rotate {y : ℝ} (hX : X ∈ HS.piece 2 (hypPiece b)) (h : IsOutward b y X) (c : ℝ) :
    IsOutward b (GTilde.rot c y) (lor (GTilde.rot c) • X) ∧ (ctr b (lor (GTilde.rot c) • X)).1 = (ctr b X).1 := by
  obtain ⟨K, hK, e⟩ := h
  have hX' : lor (GTilde.rot c) • X ∈ HS.piece 2 (hypPiece b) := (HS.smul_mem_piece_iff _).2 hX
  obtain ⟨κ, hκ, hk⟩ := HS.exists_coe_smul (lor (GTilde.rot c)) X
  have h1 := (fst_of_hyp hX').1
  have hπ := Real.pi_pos
  have h2 : (lor (GTilde.rot c) : 𝕄 ≃ₗ[ℝ] 𝕄) (X : 𝕄) = mink3 (sgn b) (sgn b * (K * Real.cos (2 * Real.pi * GTilde.rot c y))) (sgn b * (K * Real.sin (2 * Real.pi * GTilde.rot c y))) := by
    rw [Scatter.lor_rot, Scatter.turn_base, GTilde.rot_apply, show 2 * Real.pi * (y + c / (2 * Real.pi)) = 2 * Real.pi * y + c by field_simp, Real.cos_add, Real.sin_add, e]
    apply mink3_ext
    · simp
    · simp; ring
    · simp; ring
  rw [h2] at hk
  have h3 : κ = 1 := by
    have h4 := congrArg Prod.fst hk
    rw [Prod.smul_fst, mink3_fst, smul_eq_mul, h1] at h4
    have hs0 : sgn b ≠ 0 := fun h0 => by have := sgn_mul_self b; rw [h0] at this; simp at this
    exact (mul_right_cancel₀ hs0 (by linarith : κ * sgn b = 1 * sgn b))
  rw [h3, one_smul] at hk
  refine ⟨⟨K, hK, hk⟩, ?_⟩
  rw [ctr_fst hX, ctr_fst hX', rad_of_outward e, rad_of_outward hk]

end Rotate

section Two

universe u w

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} {x x' : M} {β β' Θ : ℝ}
  {N : Type w} [TopologicalSpace N] {B : SingularHSStructure N} {K W : Set N} {E₂ : ℝ → N} {D₂ : ℝ → ℝ} {y y' : N}

/-- The particle `x` is seen from the photon which is behind it from the centre. -/
def SeenOutward (A : SingularHSStructure M) (H Z : Set M) (b : Bool) (E : ℝ → M) (D : ℝ → ℝ) (x : M) : Prop :=
  ∃ (v : ℝ) (X : HS 2) (j : HS 2 → M), IsRay A H Z b E D v X x j ∧ IsOutward b (D v) X

/-- The distance to the centre of a particle seen along a ray. -/
theorem IsRay.fst_eq {v : ℝ} {X : HS 2} {j : HS 2 → M} (h : IsDevDisc A H Z b E D (GTilde.rot Θ)) (hM : Massive A H) (r : IsRay A H Z b E D v X x j) (hx : HasParticle A x (2 * β))
    (hx' : HasParticle A x' (2 * β')) (hβ : β ∈ Ioo 0 Real.pi) (hβ' : β' ∈ Ioo 0 Real.pi) (hne : x ≠ x') (h1 : H ∩ A.sing = {x, x'}) (hs : Real.sin (Θ / 2) ≠ 0) :
    (ctr b X).1 = (-Real.cos β' - Real.cos β * Real.cos (Θ / 2)) / (Real.sin β * Real.sin (Θ / 2)) := by
  obtain ⟨Y, P, P', -, -, k1, k2, k3⟩ := r.pair h hM hx (by linarith [hβ.2]) hx' (by linarith [hβ'.2]) hne h1
  have h2 := fst_of_pair k1 k2 k3
  have h3 := (Real.sin_pos_of_mem_Ioo hβ).ne'
  rw [eq_div_iff (mul_ne_zero h3 hs)]; exact h2

/-- **One of the two particles is seen outward.** -/
theorem exists_seenOutward (h : IsDevDisc A H Z b E D (GTilde.rot Θ)) (hM : Massive A H) (hx : HasParticle A x (2 * β)) (hx' : HasParticle A x' (2 * β')) (hβ : β ∈ Ioo 0 Real.pi)
    (hβ' : β' ∈ Ioo 0 Real.pi) (hne : x ≠ x') (h1 : H ∩ A.sing = {x, x'}) (hs : Real.sin (Θ / 2) ≠ 0) : SeenOutward A H Z b E D x ∨ SeenOutward A H Z b E D x' := by
  set K₁ := (-Real.cos β' - Real.cos β * Real.cos (Θ / 2)) / (Real.sin β * Real.sin (Θ / 2))
  set K₂ := (-Real.cos β - Real.cos β' * Real.cos (Θ / 2)) / (Real.sin β' * Real.sin (Θ / 2))
  have h1' : H ∩ A.sing = {x', x} := by rw [h1, pair_comm]
  have hR : ∀ {v X y j}, IsFirst A H Z b E D v X y j → rad X ≤ 1 - 1 / (1 + K₁ ^ 2 + K₂ ^ 2) := fun {v X y j} r => by
    have hy : y = x ∨ y = x' := by have := r.mem_sing; rw [h1] at this; exact this
    have h2 : (ctr b X).1 ^ 2 ≤ 1 + K₁ ^ 2 + K₂ ^ 2 := by
      rcases hy with rfl | rfl
      · rw [r.toIsRay.fst_eq h hM hx hx' hβ hβ' hne h1 hs]; nlinarith [sq_nonneg K₂]
      · rw [r.toIsRay.fst_eq h hM hx' hx hβ' hβ hne.symm h1' hs]; nlinarith [sq_nonneg K₁]
    have h3 := (fst_of_hyp r.mem_hyp).2
    rw [ctr_fst r.mem_hyp, div_pow, one_pow, Real.sq_sqrt (by linarith)] at h2
    have h4 : 0 < 1 - rad X := by linarith
    have h5 : 1 / (1 + K₁ ^ 2 + K₂ ^ 2) ≤ 1 - rad X := by
      rw [div_le_iff₀ h4] at h2
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hR1 : 1 - 1 / (1 + K₁ ^ 2 + K₂ ^ 2) < 1 := by
    have : 0 < 1 / (1 + K₁ ^ 2 + K₂ ^ 2) := by positivity
    linarith
  obtain ⟨v, X, y, j, r, ho⟩ := exists_outward h (by rw [h1]; exact ⟨x, Or.inl rfl⟩) (R := 1 - 1 / (1 + K₁ ^ 2 + K₂ ^ 2)) hR1 hR
  have hy : y = x ∨ y = x' := by have := r.mem_sing; rw [h1] at this; exact this
  rcases hy with rfl | rfl
  · exact Or.inl ⟨v, X, j, r.toIsRay, ho⟩
  · exact Or.inr ⟨v, X, j, r.toIsRay, ho⟩

/-- **Two discs of two particles with the same three angles, where the same particle is seen outward, are the same**, after a turn. -/
theorem same_of_seenOutward (h : IsDevDisc A H Z b E D (GTilde.rot Θ)) (hM : Massive A H) (h₂ : IsDevDisc B K W b E₂ D₂ (GTilde.rot Θ)) (hM₂ : Massive B K)
    (hx : HasParticle A x (2 * β)) (hx' : HasParticle A x' (2 * β')) (hy : HasParticle B y (2 * β)) (hy' : HasParticle B y' (2 * β')) (hβ : β ∈ Ioo 0 Real.pi) (hβ' : β' ∈ Ioo 0 Real.pi)
    (hne : x ≠ x') (hne₂ : y ≠ y') (h1 : H ∩ A.sing = {x, x'}) (h1₂ : K ∩ B.sing = {y, y'}) (hs : Real.sin (Θ / 2) ≠ 0) (o : SeenOutward A H Z b E D x) (o₂ : SeenOutward B K W b E₂ D₂ y) :
    ∃ (c : ℝ) (Φ : M → N), IsSame A H E D B K E₂ (fun s => GTilde.rot c (D₂ s)) Φ ∧ Φ x = y ∧ Φ x' = y' := by
  obtain ⟨v, X, j, r, ho⟩ := o
  obtain ⟨v₂, X₂, j₂, r₂, ho₂⟩ := o₂
  have hπ := Real.pi_pos
  set c := (D v - D₂ v₂) * (2 * Real.pi)
  have hc : GTilde.rot c (D₂ v₂) = D v := by rw [GTilde.rot_apply]; simp only [c]; field_simp; ring
  have r₂' := r₂.move h₂.pair h₂.surface (GTilde.rot c)
  obtain ⟨ho₂', hfst⟩ := ho₂.rotate r₂.mem_hyp c
  rw [hc] at ho₂'
  have hX : X = lor (GTilde.rot c) • X₂ := IsOutward.unique r.mem_hyp r₂'.mem_hyp ho ho₂' (by
    rw [hfst, r.fst_eq h hM hx hx' hβ hβ' hne h1 hs, r₂.fst_eq h₂ hM₂ hy hy' hβ hβ' hne₂ h1₂ hs])
  subst hX
  obtain ⟨Φ, k1, k2, k3⟩ := same_of_two h hM (h₂.rotate c) hM₂ r r₂' hc.symm hx hy (by linarith [hβ.2]) hx' hy' (by linarith [hβ'.1]) (by linarith [hβ'.2]) hne hne₂ h1 h1₂
  exact ⟨c, Φ, k1, k2, k3⟩

end Two

end

end GX.ScatterPair
