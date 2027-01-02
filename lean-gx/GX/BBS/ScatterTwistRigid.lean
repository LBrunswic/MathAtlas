import GX.BBS.ScatterTwist

/-!
# The disc of two particles is rigid

Research target `T-gx-scatter-twist` (`roadmap/roadmap.toml`), the last part; the theorem on the twist is in `ScatterTwist.lean`. Source:
`lectures/particles/audit/dossier-5-scattering.md`, S5, point (4). No ledger label is claimed. 0 `sorry`.

> An isometry of a disc which preserves the orientation is a conformal automorphism of `𝔻`; if it fixes two cone points, it is the identity. (dossier 5, S5)

## Main declarations (namespace `GX.ScatterGlue`)

* `isRigid_triangle`, **the theorem**: in the sphere of a triangle of `GX.HSTri.HSTriangle` (two past particles, one future one) the past disc is rigid: an isometry which
  fixes the two particles is the identity.
* `exists_pair_disc`, **the instance for the twist**: for `γ > 0`, `β_i < π`, `β₁ + β₂ > π + γ`, a rigid past disc with exactly two particles, of angles `2β₁`, `2β₂`, and an elliptic
  circle of real angle `2γ`. `IsRigid.neg`: its mirror image is a rigid future disc.
* `eq_id_of_germ`: an isometry of a light disc with countably many particles, which fixes them and is the identity near one regular point, is the identity.
* `path_eq_seg`: a path of `ℍ²` from `p` to `q`, locally not faster than the segment `[p, q]` and of the same duration, is the segment. `triangle_cosh`: the triangle inequality
  with hyperbolic cosines.

## The proof

It is not the one of the dossier, which uses conformal maps. Let `u` fix the two particles, and let `c` be the edge of the triangle between them, run at unit speed during the time `d`, its length.
The image `u ∘ c` is a path of the double between the same points. Folded on the triangle it is a path of `ℍ²` from one vertex to the other, which is not
faster than `c`, since folding along a side does not increase the distance (`minkB_rfold_le`). So it is the segment, and `u` fixes the edge. An element of `SO₀(1,2)` which
fixes two points of `ℍ²` is `1`; so `u` is the identity near the middle of the edge, and everywhere, since the disc less two points is connected.

## Hypothesis checklist

| dossier | here |
|---|---|
| a disc with `a ≥ 2` cone points | ⚠ strengthened: the past disc of a triangle, so two particles, with `β₁ + β₂ > π + γ`. By hand every disc with two particles and an elliptic circle is one of these |
| « preserves the orientation » | ✓ built in: the charts change by `SO₀(1,2)` |
| « fixes two cone points » | ✓ |

## SCOPE (disclosed)

* **(a)** Discs with three particles or more are not treated. The argument works if there is a shortest geodesic between two particles which is the only one.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on `GX.BBS.ScatterTwist` and the strict `GX.Lorentz.HSTriangle`.
-/

noncomputable section

open Set Filter Topology

namespace GX.ScatterGlue

open GX.Scatter (Hyp lorentz_mem_hyp exists_lor_base minkB_lorentz cross minkB_cross eq_of_minkB cross_eq_zero_iff lorentz_cross base base_mem)
open GX.ConeRecutCircle (lor)
open GX.EndsProjective (HasHolonomy)

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

open Causal.Flat (minkB)

/-! ## 1. Paths of `ℍ²` which are not longer than the segment -/

section Segment

theorem minkB_add_right' (x y z : 𝕄) (a b : ℝ) : minkB x (a • y + b • z) = a * minkB x y + b * minkB x z := by
  simp only [minkB_coords, Prod.fst_add, Prod.snd_add, PiLp.add_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]; ring

theorem minkB_add_left' (x y z : 𝕄) (a b : ℝ) : minkB (a • y + b • z) x = a * minkB y x + b * minkB z x := by
  rw [Causal.Flat.minkB_comm, minkB_add_right', Causal.Flat.minkB_comm x y, Causal.Flat.minkB_comm x z]

theorem minkB_self {p : 𝕄} (hp : p ∈ Hyp) : minkB p p = -1 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact hp.1

/-- **The triangle inequality** of `ℍ²`, with hyperbolic cosines. -/
theorem triangle_cosh {x y z : 𝕄} (hx : x ∈ Hyp) (hy : y ∈ Hyp) (hz : z ∈ Hyp) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : -minkB x y ≤ Real.cosh a)
    (h2 : -minkB y z ≤ Real.cosh b) : -minkB x z ≤ Real.cosh (a + b) := by
  obtain ⟨h, rfl⟩ := exists_lor_base hy
  obtain ⟨x, rfl⟩ := (lor h : 𝕄 ≃ₗ[ℝ] 𝕄).surjective x
  obtain ⟨z, rfl⟩ := (lor h : 𝕄 ≃ₗ[ℝ] 𝕄).surjective z
  have hx' := lorentz_mem_hyp (lor h)⁻¹ hx
  have hz' := lorentz_mem_hyp (lor h)⁻¹ hz
  rw [show (((lor h)⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((lor h : 𝕄 ≃ₗ[ℝ] 𝕄) x) = x from LinearEquiv.symm_apply_apply _ _] at hx'
  rw [show (((lor h)⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((lor h : 𝕄 ≃ₗ[ℝ] 𝕄) z) = z from LinearEquiv.symm_apply_apply _ _] at hz'
  rw [minkB_lorentz] at h1 h2 ⊢
  obtain ⟨hx1, hx0⟩ := hx'
  obtain ⟨hz1, hz0⟩ := hz'
  rw [minkQ_coords] at hx1 hz1
  rw [base, timeUnit_eq, minkB_coords] at h1 h2
  simp at h1 h2
  rw [minkB_coords, Real.cosh_add]
  have hsa := Real.sinh_nonneg_iff.2 ha
  have hsb := Real.sinh_nonneg_iff.2 hb
  have ea := Real.cosh_sq a
  have eb := Real.cosh_sq b
  have ca := Real.cosh_pos a
  have cb := Real.cosh_pos b
  -- Cauchy–Schwarz in the space part
  have h3 : |x.2 0 * z.2 0 + x.2 1 * z.2 1| ≤ Real.sinh a * Real.sinh b := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hsa hsb)
    have l1 : x.2 0 ^ 2 + x.2 1 ^ 2 ≤ Real.sinh a ^ 2 := by nlinarith
    have l2 : z.2 0 ^ 2 + z.2 1 ^ 2 ≤ Real.sinh b ^ 2 := by nlinarith
    calc (x.2 0 * z.2 0 + x.2 1 * z.2 1) ^ 2 ≤ (x.2 0 ^ 2 + x.2 1 ^ 2) * (z.2 0 ^ 2 + z.2 1 ^ 2) := by
          nlinarith [sq_nonneg (x.2 0 * z.2 1 - x.2 1 * z.2 0)]
      _ ≤ Real.sinh a ^ 2 * Real.sinh b ^ 2 := by gcongr
      _ = _ := by ring
  have h4 : x.1 * z.1 ≤ Real.cosh a * Real.cosh b := by gcongr
  linarith [neg_abs_le (x.2 0 * z.2 0 + x.2 1 * z.2 1)]

/-- The point of the segment `[p, q]` of length `d`, at the distance `τ` of `p`. -/
def seg (p q : 𝕄) (d τ : ℝ) : 𝕄 := (Real.sinh (d - τ) / Real.sinh d) • p + (Real.sinh τ / Real.sinh d) • q

variable {p q : 𝕄} {d : ℝ}

theorem seg_zero (hd : 0 < d) : seg p q d 0 = p := by
  have := (Real.sinh_pos_iff.2 hd).ne'
  simp [seg, div_self this]

theorem seg_self (hd : 0 < d) : seg p q d d = q := by
  have := (Real.sinh_pos_iff.2 hd).ne'
  simp [seg, div_self this]

theorem continuous_seg : Continuous (seg p q d) := by unfold seg; fun_prop

/-- The segment has unit speed. -/
theorem minkB_seg (hp : p ∈ Hyp) (hq : q ∈ Hyp) (hd : 0 < d) (hpq : -minkB p q = Real.cosh d) (τ τ' : ℝ) :
    -minkB (seg p q d τ) (seg p q d τ') = Real.cosh (τ - τ') := by
  have hs := (Real.sinh_pos_iff.2 hd).ne'
  have h1 : minkB p q = -Real.cosh d := by linarith
  rw [seg, seg, minkB_add_right', minkB_add_left', minkB_add_left', minkB_self hp, minkB_self hq, h1, Causal.Flat.minkB_comm q p, h1]
  field_simp
  simp only [Real.sinh_sub, Real.cosh_sub]
  have := Real.cosh_sq d
  linear_combination (-(Real.sinh τ * Real.sinh τ')) * this

theorem seg_mem (hp : p ∈ Hyp) (hq : q ∈ Hyp) (hd : 0 < d) (hpq : -minkB p q = Real.cosh d) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ d) : seg p q d τ ∈ Hyp := by
  have hs := Real.sinh_pos_iff.2 hd
  constructor
  · have := minkB_seg hp hq hd hpq τ τ
    rw [sub_self, Real.cosh_zero, ← Causal.Flat.minkQ_eq_minkB] at this
    linarith
  · have a1 : 0 ≤ Real.sinh (d - τ) / Real.sinh d := div_nonneg (Real.sinh_nonneg_iff.2 (by linarith)) hs.le
    have a2 : 0 ≤ Real.sinh τ / Real.sinh d := div_nonneg (Real.sinh_nonneg_iff.2 h0) hs.le
    show 0 < (Real.sinh (d - τ) / Real.sinh d) * p.1 + (Real.sinh τ / Real.sinh d) * q.1
    rcases h0.eq_or_lt with rfl | h0
    · rw [sub_zero, div_self hs.ne']; simp; exact hp.2
    · have a3 : 0 < Real.sinh τ / Real.sinh d := div_pos (Real.sinh_pos_iff.2 h0) hs
      have := mul_pos a3 hq.2
      have := mul_nonneg a1 hp.2.le
      linarith

/-- A point as near to the ends as a point of the segment is this point. -/
theorem eq_seg (hp : p ∈ Hyp) (hq : q ∈ Hyp) (hd : 0 < d) (hpq : -minkB p q = Real.cosh d) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ d) {y : 𝕄} (hy : y ∈ Hyp)
    (k1 : -minkB p y ≤ Real.cosh τ) (k2 : -minkB y q ≤ Real.cosh (d - τ)) : y = seg p q d τ := by
  have hs := Real.sinh_pos_iff.2 hd
  have hm := seg_mem hp hq hd hpq h0 h1
  refine GX.Scatter.eq_of_cosh_eq_one hy hm (le_antisymm ?_ ?_)
  · have a1 : 0 ≤ Real.sinh (d - τ) := Real.sinh_nonneg_iff.2 (by linarith)
    have a2 : 0 ≤ Real.sinh τ := Real.sinh_nonneg_iff.2 h0
    have e : Real.sinh (d - τ) * Real.cosh τ + Real.sinh τ * Real.cosh (d - τ) = Real.sinh d := by
      have := Real.sinh_add (d - τ) τ
      rw [sub_add_cancel] at this
      linarith
    rw [seg, minkB_add_right', Causal.Flat.minkB_comm y p]
    have l1 := mul_le_mul_of_nonneg_left k1 a1
    have l2 := mul_le_mul_of_nonneg_left k2 a2
    rw [← mul_le_mul_iff_of_pos_right hs]
    field_simp
    linarith
  · obtain ⟨h, rfl⟩ := exists_lor_base hy
    obtain ⟨z, hz⟩ := (lor h : 𝕄 ≃ₗ[ℝ] 𝕄).surjective (seg p q d τ)
    have hz' := lorentz_mem_hyp (lor h)⁻¹ hm
    rw [← hz] at hz'
    rw [show (((lor h)⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((lor h : 𝕄 ≃ₗ[ℝ] 𝕄) z) = z from LinearEquiv.symm_apply_apply _ _] at hz'
    rw [← hz, minkB_lorentz, base, timeUnit_eq, minkB_coords]
    have h3 := hz'.1
    rw [minkQ_coords] at h3
    have h4 := hz'.2
    simp
    nlinarith [sq_nonneg (z.2 0), sq_nonneg (z.2 1)]

/-- **A path from `p` to `q`, locally not faster than the segment, and of the same duration, is the segment.** -/
theorem path_eq_seg (hp : p ∈ Hyp) (hq : q ∈ Hyp) (hd : 0 < d) (hpq : -minkB p q = Real.cosh d) {y : ℝ → 𝕄} (hy : ContinuousOn y (Icc 0 d))
    (hH : ∀ τ ∈ Icc 0 d, y τ ∈ Hyp) (h0 : y 0 = p) (h1 : y d = q)
    (hl : ∀ τ ∈ Ioo 0 d, ∃ δ > 0, ∀ s ∈ Ioo (τ - δ) (τ + δ), ∀ s' ∈ Ioo (τ - δ) (τ + δ), -minkB (y s) (y s') ≤ Real.cosh (s - s')) :
    ∀ τ ∈ Ioo 0 d, y τ = seg p q d τ := by
  have hB : Continuous fun z : 𝕄 × 𝕄 => -minkB z.1 z.2 := by
    simp only [minkB_coords]; fun_prop
  -- between two inner points
  have key : ∀ a c, 0 < a → a ≤ c → c < d → -minkB (y a) (y c) ≤ Real.cosh (c - a) := by
    intro a c ha hac hcd
    have hsub : Icc a c ⊆ Icc 0 d := Icc_subset_Icc ha.le hcd.le
    have hS := IsClosed.Icc_subset_of_forall_exists_gt (a := a) (b := c) (s := {t | -minkB (y a) (y t) ≤ Real.cosh (t - a)}) ?_ ?_ ?_
    · exact hS ⟨hac, le_rfl⟩
    · have hc1 : ContinuousOn (fun t => -minkB (y a) (y t) - Real.cosh (t - a)) (Icc a c) :=
        (hB.comp_continuousOn (continuousOn_const.prodMk (hy.mono hsub))).sub (by fun_prop)
      have := hc1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
      convert this using 1
      ext t
      simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Iic, sub_nonpos]
      exact and_comm
    · show -minkB (y a) (y a) ≤ Real.cosh (a - a)
      rw [minkB_self (hH a (hsub ⟨le_rfl, hac⟩))]; simp
    · rintro t ⟨ht, hta, htc⟩ s hs
      obtain ⟨δ, hδ, hδ'⟩ := hl t ⟨by linarith, by linarith⟩
      have ht' : t ∈ Icc 0 d := hsub ⟨hta, htc.le⟩
      set r := min (min s c) (t + δ / 2) with hr
      have r1 : t < r := lt_min (lt_min hs htc) (by linarith)
      have r2 : r ≤ t + δ / 2 := min_le_right _ _
      have r3 : r ≤ s := (min_le_left _ _).trans (min_le_left _ _)
      have r4 : r ≤ c := (min_le_left _ _).trans (min_le_right _ _)
      refine ⟨r, ?_, r1, r3⟩
      show -minkB (y a) (y r) ≤ _
      have l1 := hδ' t ⟨by linarith, by linarith⟩ r ⟨by linarith, by linarith⟩
      rw [← Real.cosh_neg, neg_sub] at l1
      have l2 := triangle_cosh (hH a (hsub ⟨le_rfl, hac⟩)) (hH t ht') (hH r (hsub ⟨by linarith, r4⟩)) (by linarith) (by linarith) ht l1
      rwa [show t - a + (r - t) = r - a by ring] at l2
  intro τ hτ
  have hτ' : τ ∈ Icc 0 d := ⟨hτ.1.le, hτ.2.le⟩
  refine eq_seg hp hq hd hpq hτ.1.le hτ.2.le (hH τ hτ') ?_ ?_
  · -- `a → 0`
    have hl1 : Tendsto (fun a => (y a, y τ)) (𝓝[>] 0) (𝓝 (p, y τ)) := by
      have := (hy 0 ⟨le_rfl, hd.le⟩)
      rw [ContinuousWithinAt, h0] at this
      refine (this.mono_left ?_).prodMk_nhds tendsto_const_nhds
      rw [← nhdsWithin_Ioo_eq_nhdsGT hd]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    have hl2 : Tendsto (fun a => Real.cosh (τ - a)) (𝓝[>] 0) (𝓝 (Real.cosh τ)) := by
      have : Continuous fun a => Real.cosh (τ - a) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto ((hB.tendsto _).comp hl1) hl2 ?_
    filter_upwards [Ioo_mem_nhdsGT hτ.1] with a ha
    exact key a τ ha.1 ha.2.le hτ.2
  · have hl1 : Tendsto (fun c => (y τ, y c)) (𝓝[<] d) (𝓝 (y τ, q)) := by
      have := (hy d ⟨hd.le, le_rfl⟩)
      rw [ContinuousWithinAt, h1] at this
      refine tendsto_const_nhds.prodMk_nhds (this.mono_left ?_)
      rw [← nhdsWithin_Ioo_eq_nhdsLT hd]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    have hl2 : Tendsto (fun c => Real.cosh (c - τ)) (𝓝[<] d) (𝓝 (Real.cosh (d - τ))) := by
      have : Continuous fun c => Real.cosh (c - τ) := by fun_prop
      exact (this.tendsto d).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto ((hB.tendsto _).comp hl1) hl2 ?_
    filter_upwards [Ioo_mem_nhdsLT hτ.2] with c hc
    exact key τ c hτ.1 hc.1.le hc.2

end Segment

/-! ## 2. Isometries of a disc which are the identity near a point -/

section Continuation

variable {X : Type*} [TopologicalSpace X] {A : SingularHSStructure X} {H Z : Set X} {b : Bool}

/-- **Analytic continuation.** An isometry of a light disc with countably many particles, which is the identity near one regular point and fixes the
particles, is the identity of the closed disc. -/
theorem eq_id_of_germ (h : IsLightDisc A H Z b) (hcount : (A.sing ∩ H).Countable) {u : OpenPartialHomeomorph X X} (hu : IsDiscMap A A H H u)
    (hfix : ∀ x ∈ H, x ∈ A.sing → u x = x) {x₀ : X} (hx₀ : x₀ ∈ H) (hx₀s : x₀ ∉ A.sing) (hg : ∀ᶠ y in 𝓝 x₀, u y = y) : ∀ x ∈ closure H, u x = x := by
  haveI := h.surface.1.t2Space
  have hHo : IsOpen H := h.disc.1
  -- the regular part of the disc is connected
  have hcon : IsPreconnected (H \ A.sing) := by
    obtain ⟨φ⟩ := h.disc.2
    have hc : (φ '' (Subtype.val ⁻¹' A.sing : Set H)).Countable := by
      refine (Set.Countable.image ?_ _)
      refine Set.Countable.preimage_of_injOn (s := A.sing ∩ H) ?_ Subtype.val_injective.injOn |>.mono ?_
      · exact hcount
      · intro y hy; exact ⟨hy, y.2⟩
    have h1 := (hc.isConnected_compl_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank]; simp)).isPreconnected
    have h2 := h1.image (fun y => (φ.symm y : X)) (continuous_subtype_val.comp φ.symm.continuous).continuousOn
    convert h2 using 1
    ext y
    constructor
    · rintro ⟨hy, hys⟩
      refine ⟨φ ⟨y, hy⟩, ?_, by simp⟩
      rintro ⟨w, hw, hwy⟩
      rw [φ.injective hwy] at hw; exact hys hw
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(φ.symm w).2, fun hs => hw ⟨φ.symm w, hs, φ.apply_symm_apply w⟩⟩
  set O : Set X := {x | ∀ᶠ y in 𝓝 x, u y = y} with hO
  have hOo : IsOpen O := isOpen_setOf_eventually_nhds
  have hsub : H \ A.sing ⊆ O := by
    refine hcon.subset_of_closure_inter_subset hOo ⟨x₀, ⟨hx₀, hx₀s⟩, hg⟩ ?_
    rintro x ⟨hxO, hxH, hxs⟩
    have hxsrc := hu.source (subset_closure hxH)
    have hux : u x = x := by
      have h3 : Tendsto u (𝓝[O] x) (𝓝 (u x)) := (u.continuousAt hxsrc).tendsto.mono_left nhdsWithin_le_nhds
      haveI := mem_closure_iff_nhdsWithin_neBot.1 hxO
      refine tendsto_nhds_unique h3 ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hy.self_of_nhds).symm
    exact AnnulusCollar.eventuallyEq_of_isIso (A := A.toChart) (A' := A.toChart) (ψ := u) (ψ' := OpenPartialHomeomorph.refl X) hu.iso A.isIso_refl hxsrc (mem_univ _) hxs hux hOo hxO
      (Eventually.of_forall fun y hy => hy.self_of_nhds)
  have hH : ∀ x ∈ H, u x = x := fun x hx => by
    by_cases hs : x ∈ A.sing
    · exact hfix x hx hs
    · exact (hsub ⟨hx, hs⟩).self_of_nhds
  intro x hx
  haveI := mem_closure_iff_nhdsWithin_neBot.1 hx
  have h3 : Tendsto u (𝓝[H] x) (𝓝 (u x)) := (u.continuousAt (hu.source hx)).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h3 ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hH y hy).symm

/-- The mirror image of a rigid disc is rigid. -/
theorem IsRigid.neg (h : IsRigid A H) : IsRigid A.neg H := fun u hu hfix => by
  refine h u ⟨?_, hu.source, hu.image⟩ fun x hx hxs => hfix x hx hxs
  have h1 : A.neg.neg.IsIso A.neg.neg u := hu.iso.neg
  have h2 : A.IsIso A.neg.neg (OpenPartialHomeomorph.refl X) := A.isIso_neg_neg
  have h3 : A.neg.neg.IsIso A (OpenPartialHomeomorph.refl X) := A.isIso_neg_neg'
  have h4 := h2.trans (h1.trans h3)
  rwa [OpenPartialHomeomorph.trans_refl, OpenPartialHomeomorph.refl_trans] at h4

end Continuation

/-! ## 3. The disc of two particles of `GX.HSTri.HSTriangle` -/

section Algebra

theorem one_le_minkB {x y : 𝕄} (hx : x ∈ Hyp) (hy : y ∈ Hyp) : 1 ≤ -minkB x y := by
  obtain ⟨h, rfl⟩ := exists_lor_base hx
  obtain ⟨z, rfl⟩ := (lor h : 𝕄 ≃ₗ[ℝ] 𝕄).surjective y
  have hz' := lorentz_mem_hyp (lor h)⁻¹ hy
  rw [show (((lor h)⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((lor h : 𝕄 ≃ₗ[ℝ] 𝕄) z) = z from LinearEquiv.symm_apply_apply _ _] at hz'
  rw [minkB_lorentz, base, timeUnit_eq, minkB_coords]
  have h3 := hz'.1
  rw [minkQ_coords] at h3
  have h4 := hz'.2
  simp
  nlinarith [sq_nonneg (z.2 0), sq_nonneg (z.2 1)]

/-- A unit vector on the same side of the light cone as a point of `ℍ²` is in `ℍ²`. -/
theorem mem_hyp_of {x y : 𝕄} (hx : x ∈ Hyp) (hq : Causal.Flat.minkQ y = -1) (hB : minkB x y < 0) : y ∈ Hyp := by
  refine ⟨hq, ?_⟩
  by_contra hn
  push Not at hn
  have h1 := hx.1
  rw [minkQ_coords] at h1 hq
  rw [minkB_coords] at hB
  have hy : y.1 < 0 := lt_of_le_of_ne hn fun h => by rw [h] at hq; nlinarith [sq_nonneg (y.2 0), sq_nonneg (y.2 1)]
  have hx0 := hx.2
  have h3 : |x.2 0 * y.2 0 + x.2 1 * y.2 1| ≤ x.1 * -y.1 := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hx0.le (by linarith))
    calc (x.2 0 * y.2 0 + x.2 1 * y.2 1) ^ 2 ≤ (x.2 0 ^ 2 + x.2 1 ^ 2) * (y.2 0 ^ 2 + y.2 1 ^ 2) := by
          nlinarith [sq_nonneg (x.2 0 * y.2 1 - x.2 1 * y.2 0)]
      _ ≤ x.1 ^ 2 * y.1 ^ 2 := by
          have a1 : x.2 0 ^ 2 + x.2 1 ^ 2 ≤ x.1 ^ 2 := by linarith
          have a2 : y.2 0 ^ 2 + y.2 1 ^ 2 ≤ y.1 ^ 2 := by linarith
          gcongr
      _ = _ := by ring
  linarith [neg_abs_le (x.2 0 * y.2 0 + x.2 1 * y.2 1)]

/-- An element of `SO₀(1,2)` which fixes two points of `ℍ²` is the identity. -/
theorem eq_one_of_two {g : Causal.Flat.lorentz 2} {x y : 𝕄} (hx : x ∈ Hyp) (hy : y ∈ Hyp) (hne : x ≠ y) (h1 : (g : 𝕄 ≃ₗ[ℝ] 𝕄) x = x)
    (h2 : (g : 𝕄 ≃ₗ[ℝ] 𝕄) y = y) : g = 1 := by
  have hw : 0 < Causal.Flat.minkQ (cross x y) := by
    have e : Causal.Flat.minkQ (cross x y) = minkB x y ^ 2 - Causal.Flat.minkQ x * Causal.Flat.minkQ y := by
      rw [GX.Scatter.cross_apply]; simp only [minkQ_coords, minkB_coords, mink3_fst, mink3_snd_zero, mink3_snd_one]; ring
    have l1 := one_le_minkB hx hy
    have l2 : -minkB x y ≠ 1 := fun h => hne (GX.Scatter.eq_of_cosh_eq_one hx hy h)
    have l3 : 1 < -minkB x y := lt_of_le_of_ne l1 l2.symm
    rw [e, hx.1, hy.1]; nlinarith
  have hw0 : cross x y ≠ 0 := fun h => by rw [h, Causal.Flat.minkQ_zero] at hw; exact lt_irrefl _ hw
  refine Subtype.ext (LinearEquiv.ext fun z => ?_)
  show (g : 𝕄 ≃ₗ[ℝ] 𝕄) z = z
  set d := (g : 𝕄 ≃ₗ[ℝ] 𝕄) z - z with hd
  have hB : ∀ v, (g : 𝕄 ≃ₗ[ℝ] 𝕄) v = v → minkB d v = 0 := fun v hv => by
    have := minkB_lorentz g z v
    rw [hv] at this
    have e : minkB d v = minkB ((g : 𝕄 ≃ₗ[ℝ] 𝕄) z) v - minkB z v := by
      rw [hd]; simp only [minkB_coords, Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply]; ring
    rw [e, this, sub_self]
  have h3 : cross (cross x y) d = 0 := by
    have e : cross (cross x y) d = minkB d y • x - minkB d x • y := by
      simp only [GX.Scatter.cross_apply, minkB_coords]; apply mink3_ext <;> simp <;> ring
    rw [e, hB x h1, hB y h2]; simp
  obtain ⟨c, hc⟩ := (cross_eq_zero_iff hw0).1 h3
  have h4 := hB (cross x y) (by rw [lorentz_cross, h1, h2])
  rw [hc] at h4
  have h5 : c * Causal.Flat.minkQ (cross x y) = 0 := by
    rw [← h4, Causal.Flat.minkQ_eq_minkB]; simp only [minkB_coords, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]; ring
  rw [(mul_eq_zero.1 h5).resolve_right hw.ne', zero_smul, hd, sub_eq_zero] at hc
  exact hc

/-- The unit vector of a time-like direction. -/
def unitV (z : 𝕄) : 𝕄 := (√(-Causal.Flat.minkQ z))⁻¹ • z

theorem unitV_of_unit {z : 𝕄} (h : Causal.Flat.minkQ z = -1) : unitV z = z := by simp [unitV, h]

theorem unitV_smul {z : 𝕄} {c : ℝ} (hc : 0 < c) : unitV (c • z) = unitV z := by
  rw [unitV, unitV, Causal.Flat.minkQ_smul, show -(c ^ 2 * Causal.Flat.minkQ z) = c ^ 2 * -Causal.Flat.minkQ z by ring, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc.le, smul_smul]
  congr 1
  rw [mul_inv]; field_simp

theorem exists_smul_unitV {z : 𝕄} (h : Causal.Flat.minkQ z < 0) : ∃ c : ℝ, 0 < c ∧ z = c • unitV z := by
  have h1 : 0 < √(-Causal.Flat.minkQ z) := Real.sqrt_pos.2 (by linarith)
  exact ⟨√(-Causal.Flat.minkQ z), h1, by rw [unitV, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]⟩

end Algebra

section Triangle

open GX.HSTri

/-- **Unfolding does not shorten**: folding along a side does not increase the distance. -/
theorem minkB_rfold_le (t : SideTriangle) (k : Fin 3) (x y : 𝕄) : -minkB (t.rfold k x) (t.rfold k y) ≤ -minkB x y := by
  have e1 : ∀ x y, minkB (t.σ k x) y = minkB x y - 2 * minkB (t.n k) x * minkB (t.n k) y := fun x y => by
    rw [SideTriangle.σ_apply]; simp only [minkB_coords, Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]; ring
  have e2 : ∀ x y, minkB x (t.σ k y) = minkB x y - 2 * minkB (t.n k) x * minkB (t.n k) y := fun x y => by
    rw [Causal.Flat.minkB_comm, e1, Causal.Flat.minkB_comm y x]; ring
  unfold SideTriangle.rfold
  split_ifs with h1 h2 h2
  · exact le_rfl
  · rw [e2]; push Not at h2; nlinarith
  · rw [e1]; push Not at h1; nlinarith
  · rw [e1, e2, t.minkB_n_σ]; linarith

theorem minkQ_rfold (t : SideTriangle) (k : Fin 3) (x : 𝕄) : Causal.Flat.minkQ (t.rfold k x) = Causal.Flat.minkQ x := by
  unfold SideTriangle.rfold
  split_ifs
  · rfl
  · exact minkQ_minkRefl _ _

theorem rfold_smul (t : SideTriangle) (k : Fin 3) {c : ℝ} (hc : 0 < c) (x : 𝕄) : t.rfold k (c • x) = c • t.rfold k x := by
  unfold SideTriangle.rfold
  have : 0 ≤ minkB (t.n k) (c • x) ↔ 0 ≤ minkB (t.n k) x := by
    rw [Causal.Flat.minkB_smul_right]; exact mul_nonneg_iff_of_pos_left hc
  simp only [this]
  split_ifs
  · rfl
  · rw [map_smul]

/-- The opposite of the fold of the opposite of a point of `ℍ²` is a point of `ℍ²`. -/
theorem neg_rfold_neg_mem (t : SideTriangle) (k : Fin 3) {x : 𝕄} (hx : x ∈ Hyp) : -t.rfold k (-x) ∈ Hyp := by
  have hq : Causal.Flat.minkQ (-t.rfold k (-x)) = -1 := by rw [Causal.Flat.minkQ_neg, minkQ_rfold, Causal.Flat.minkQ_neg, hx.1]
  refine mem_hyp_of hx hq ?_
  have h1 : minkB x (-t.rfold k (-x)) = minkB (-x) (t.rfold k (-x)) := by
    simp only [minkB_coords, Prod.fst_neg, Prod.snd_neg, PiLp.neg_apply]; ring
  rw [h1]
  have h0 : minkB (-x) (-x) = -1 := by
    rw [← minkB_self hx]; simp only [minkB_coords, Prod.fst_neg, Prod.snd_neg, PiLp.neg_apply]; ring
  unfold SideTriangle.rfold
  split_ifs
  · rw [h0]; norm_num
  · have e : minkB (-x) (t.σ k (-x)) = minkB (-x) (-x) - 2 * minkB (t.n k) (-x) ^ 2 := by
      rw [SideTriangle.σ_apply]; simp only [minkB_coords, Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e, h0]; nlinarith [sq_nonneg (minkB (t.n k) (-x))]

/-- **The edge between the two past vertices.** The point of the double over the vector `−seg (−v₁) (−v₂)`. -/
def edge (T : HSTriangle) (d τ : ℝ) : Dbl := T.chartMap 0 (rayNormalize (HS.pole 2) (-seg (-T.v 1) (-T.v 2) d τ))

/-- The half distance data of the two past vertices. -/
theorem past_mem (T : HSTriangle) : -T.v 1 ∈ Hyp ∧ -T.v 2 ∈ Hyp ∧ -T.v 1 ≠ -T.v 2 := by
  refine ⟨⟨by rw [Causal.Flat.minkQ_neg, T.v_unit], ?_⟩, ⟨by rw [Causal.Flat.minkQ_neg, T.v_unit], ?_⟩, fun h => ?_⟩
  · have := T.past₁; rw [Prod.fst_neg]; linarith
  · have := T.past₂; rw [Prod.fst_neg]; linarith
  · have h1 := neg_injective h
    have h2 := T.inside 1
    rw [h1, T.orth 2 1 (by decide)] at h2
    exact lt_irrefl _ h2

theorem exists_dist (T : HSTriangle) : ∃ d, 0 < d ∧ -minkB (-T.v 1) (-T.v 2) = Real.cosh d := by
  obtain ⟨h1, h2, h3⟩ := past_mem T
  have l : 1 < -minkB (-T.v 1) (-T.v 2) := lt_of_le_of_ne (one_le_minkB h1 h2) fun h => h3 (GX.Scatter.eq_of_cosh_eq_one h1 h2 h.symm)
  exact ⟨_, Real.arcosh_pos l, (Real.cosh_arcosh l.le).symm⟩

section Edge

variable (T : HSTriangle) {d τ : ℝ}

theorem μ_edge (i : Fin 3) : T.μ i (-seg (-T.v 1) (-T.v 2) d τ) = ![0, Real.sinh (d - τ) / Real.sinh d, Real.sinh τ / Real.sinh d] i := by
  have e : -seg (-T.v 1) (-T.v 2) d τ = ∑ j, ![0, Real.sinh (d - τ) / Real.sinh d, Real.sinh τ / Real.sinh d] j • T.v j := by
    rw [Fin.sum_univ_three, seg]; simp; abel
  rw [e, T.μ_sum]

/-- The unit vector, its ray, and its place in the triangle. -/
theorem edge_facts (hd : 0 < d) (h0 : 0 ≤ τ) (h1 : τ ≤ d) : -seg (-T.v 1) (-T.v 2) d τ ∈ T.T ∧ -seg (-T.v 1) (-T.v 2) d τ ≠ 0 ∧
    (rayNormalize (HS.pole 2) (-seg (-T.v 1) (-T.v 2) d τ) : HS 2) ∈ T.Kv 0 ∧
    T.rfold 0 (rayNormalize (HS.pole 2) (-seg (-T.v 1) (-T.v 2) d τ) : HS 2) = (rayNormalize (HS.pole 2) (-seg (-T.v 1) (-T.v 2) d τ) : HS 2) := by
  have hs := Real.sinh_pos_iff.2 hd
  set z := -seg (-T.v 1) (-T.v 2) d τ with hz
  have hm : ∀ i, 0 ≤ T.μ i z := fun i => by
    rw [hz, μ_edge]
    fin_cases i
    · simp
    · simpa using div_nonneg (Real.sinh_nonneg_iff.2 (by linarith : 0 ≤ d - τ)) hs.le
    · simpa using div_nonneg (Real.sinh_nonneg_iff.2 h0) hs.le
  have hz0 : z ≠ 0 := fun h => by
    have l1 := μ_edge T (d := d) (τ := τ) 1
    have l2 := μ_edge T (d := d) (τ := τ) 2
    have e0 : ∀ i, T.μ i (0 : 𝕄) = 0 := fun i => by rw [T.μ_eq_zero_iff, minkB_coords]; simp
    rw [← hz, h, e0] at l1 l2
    have l1 : 0 = Real.sinh (d - τ) / Real.sinh d := l1
    have l2 : 0 = Real.sinh τ / Real.sinh d := l2
    have k1 := Real.sinh_eq_zero.1 ((div_eq_zero_iff.1 l1.symm).resolve_right hs.ne')
    have k2 := Real.sinh_eq_zero.1 ((div_eq_zero_iff.1 l2.symm).resolve_right hs.ne')
    linarith
  have hc : ((rayNormalize (HS.pole 2) z : HS 2) : 𝕄) = ‖z‖⁻¹ • z := coe_rayNormalize _ hz0
  have hn : 0 < ‖z‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hz0)
  have hr : T.rfold 0 (rayNormalize (HS.pole 2) z : HS 2) = (rayNormalize (HS.pole 2) z : HS 2) := by
    unfold SideTriangle.rfold
    rw [if_pos]
    rw [hc, Causal.Flat.minkB_smul_right]
    exact mul_nonneg hn.le (T.μ_nonneg_iff.1 (hm 0))
  refine ⟨hm, hz0, fun j _ => ?_, hr⟩
  rw [hr, hc, T.μ_smul]; exact mul_nonneg hn.le (hm j)

theorem bary_edge (hd : 0 < d) (h0 : 0 ≤ τ) (h1 : τ ≤ d) (i : Fin 3) :
    bary (edge T d τ) i = T.μ i (-seg (-T.v 1) (-T.v 2) d τ) / T.tot (-seg (-T.v 1) (-T.v 2) d τ) := by
  obtain ⟨f1, f2, f3, f4⟩ := edge_facts T hd h0 h1
  rw [edge, SideTriangle.chartMap, bary_mkD (T.nrm_rfold_mem f3), f4, coe_rayNormalize _ f2, T.nrm_smul (inv_pos.2 (norm_pos_iff.2 f2)).ne', T.bc_nrm f1 f2]

theorem bary_edge_zero (hd : 0 < d) (h0 : 0 ≤ τ) (h1 : τ ≤ d) : bary (edge T d τ) 0 = 0 := by
  rw [bary_edge T hd h0 h1, μ_edge]; simp

theorem edge_mem_U (hd : 0 < d) (h0 : 0 < τ) (h1 : τ < d) : edge T d τ ∈ U 0 := by
  have hs := Real.sinh_pos_iff.2 hd
  obtain ⟨f1, f2, -, -⟩ := edge_facts T hd h0.le h1.le
  intro j hj
  rw [bary_edge T hd h0.le h1.le]
  refine div_pos ?_ (T.tot_pos f1 f2)
  rw [μ_edge]
  fin_cases j
  · exact absurd rfl hj
  · simpa using div_pos (Real.sinh_pos_iff.2 (by linarith : 0 < d - τ)) hs
  · simpa using div_pos (Real.sinh_pos_iff.2 h0) hs

theorem edge_ends (hd : 0 < d) : edge T d 0 = vertex 1 ∧ edge T d d = vertex 2 := by
  constructor
  · refine (eq_vertex_iff _ 1).2 fun j hj => ?_
    rw [bary_edge T hd le_rfl hd.le, μ_edge]
    fin_cases j
    · simp
    · exact absurd rfl hj
    · simp
  · refine (eq_vertex_iff _ 2).2 fun j hj => ?_
    rw [bary_edge T hd hd.le le_rfl, μ_edge]
    fin_cases j
    · simp
    · simp
    · exact absurd rfl hj

theorem continuousOn_edge (hd : 0 < d) : ContinuousOn (edge T d) (Icc 0 d) := by
  refine (T.continuousOn_chartMap 0).comp (fun τ hτ => ?_) fun τ hτ => (edge_facts T hd hτ.1 hτ.2).2.2.1
  exact (ContinuousAt.comp (g := rayNormalize (HS.pole 2)) (f := fun τ => -seg (-T.v 1) (-T.v 2) d τ) (x := τ)
    (continuousAt_rayNormalize _ (edge_facts T hd hτ.1 hτ.2).2.1) continuous_seg.neg.continuousAt).continuousWithinAt

theorem devK_edge (hd : 0 < d) (h0 : 0 < τ) (h1 : τ < d) : T.devK 0 (edge T d τ) = rayNormalize (HS.pole 2) (-seg (-T.v 1) (-T.v 2) d τ) := by
  obtain ⟨-, -, f3, -⟩ := edge_facts T hd h0.le h1.le
  have hU := edge_mem_U T hd h0 h1
  rw [T.devK_apply hU]
  exact T.devRay_chartMap ((T.chartMap_mem_U_iff f3).1 hU)

/-- The vector over a point of the edge. -/
theorem foldV_edge (hd : 0 < d) (h0 : 0 ≤ τ) (h1 : τ ≤ d) : ∃ c : ℝ, 0 < c ∧ T.foldV (edge T d τ) = c • -seg (-T.v 1) (-T.v 2) d τ := by
  obtain ⟨f1, f2, -, -⟩ := edge_facts T hd h0 h1
  refine ⟨_, inv_pos.2 (T.tot_pos f1 f2), T.ext_μ fun j => ?_⟩
  rw [T.μ_foldV, bary_edge T hd h0 h1, T.μ_smul, div_eq_inv_mul]

/-- A point of the double whose vector is over the edge is the point of the edge. -/
theorem eq_edge (hd : 0 < d) (h0 : 0 ≤ τ) (h1 : τ ≤ d) {y : Dbl} {c : ℝ} (hy : T.foldV y = c • -seg (-T.v 1) (-T.v 2) d τ) : y = edge T d τ := by
  obtain ⟨c', hc', he⟩ := foldV_edge T hd h0 h1
  have h2 : T.foldV y = (c / c') • T.foldV (edge T d τ) := by rw [hy, he, smul_smul, div_mul_cancel₀ _ hc'.ne']
  have h3 : c / c' = 1 := by
    have l1 := T.tot_foldV y
    have l2 := T.tot_foldV (edge T d τ)
    have l3 : T.tot ((c / c') • T.foldV (edge T d τ)) = (c / c') * T.tot (T.foldV (edge T d τ)) := by
      unfold SideTriangle.tot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => T.μ_smul i _ _
    rw [h2, l3, l2, mul_one] at l1; exact l1
  rw [h3, one_smul] at h2
  have h4 : ∀ i, bary y i = bary (edge T d τ) i := fun i => by rw [← T.μ_foldV, ← T.μ_foldV, h2]
  have h5 := bary_edge_zero T hd h0 h1
  exact ext_bary (((height_eq_zero_iff y).2 ⟨0, by rw [h4, h5]⟩).trans ((height_eq_zero_iff _).2 ⟨0, h5⟩).symm) h4

/-- The edge is in the past part. -/
theorem edge_mem_hyp (hd : 0 < d) (h0 : 0 ≤ τ) (h1 : τ ≤ d) : edge T d τ ∈ T.double.hypPart false :=
  T.side_subset_hypPart fun h => lt_irrefl _ ((bary_edge_zero T hd h0 h1) ▸ h : (0 : ℝ) < 0)

/-- **An isometry of the past disc which fixes the two vertices fixes the edge.** -/
theorem fix_edge {u : OpenPartialHomeomorph Dbl Dbl} (hu : T.double.IsIso T.double u) (hsrc : T.double.hypPart false ⊆ u.source) (hv₁ : u (vertex 1) = vertex 1)
    (hv₂ : u (vertex 2) = vertex 2) (hd : 0 < d) (hpq : -minkB (-T.v 1) (-T.v 2) = Real.cosh d) : ∀ τ ∈ Ioo 0 d, u (edge T d τ) = edge T d τ := by
  obtain ⟨p1, p2, -⟩ := past_mem T
  have hin : ∀ τ ∈ Icc 0 d, edge T d τ ∈ u.source := fun τ hτ => hsrc (edge_mem_hyp T hd hτ.1 hτ.2)
  set s := fun τ => seg (-T.v 1) (-T.v 2) d τ with hs
  have hsH : ∀ τ ∈ Icc 0 d, s τ ∈ Hyp := fun τ hτ => seg_mem p1 p2 hd hpq hτ.1 hτ.2
  -- the fold of the image, near an inner point: one element, then the unfolding of a side
  have hloc : ∀ τ₀ ∈ Ioo 0 d, ∃ (k : Fin 3) (g : Causal.Flat.lorentz 2), ∀ᶠ τ in 𝓝 τ₀, ∃ c : ℝ, 0 < c ∧
      T.foldV (u (edge T d τ)) = c • T.rfold k (-(g : 𝕄 ≃ₗ[ℝ] 𝕄) (s τ)) := by
    intro τ₀ hτ₀
    have hx := hin τ₀ ⟨hτ₀.1.le, hτ₀.2.le⟩
    have hU := edge_mem_U T hd hτ₀.1 hτ₀.2
    have hns : edge T d τ₀ ∉ T.double.sing := fun h => (exists_mem_U_iff _).1 ⟨0, hU⟩ h
    have hns' : u (edge T d τ₀) ∉ T.double.sing := fun h => hns ((hu.1 _ hx).1 h)
    obtain ⟨k, hk⟩ := (exists_mem_U_iff _).2 hns'
    obtain ⟨g, hg⟩ := hu.2 _ hx hns (T.devK 0) ⟨0, rfl⟩ (by rw [T.devK_source]; exact hU) (T.devK k) ⟨k, rfl⟩ (by rw [T.devK_source]; exact hk)
    refine ⟨k, g, ?_⟩
    have hec : ContinuousAt (edge T d) τ₀ := (continuousOn_edge T hd).continuousAt (Icc_mem_nhds hτ₀.1 hτ₀.2)
    filter_upwards [hec.eventually hg, (ContinuousAt.comp (f := edge T d) (g := u) (u.continuousAt hx) hec).preimage_mem_nhds ((isOpen_U k).mem_nhds hk), Ioo_mem_nhds hτ₀.1 hτ₀.2] with τ l1 l2 l3
    have l2 : u (edge T d τ) ∈ U k := l2
    rw [T.devK_apply l2, devK_edge T hd l3.1 l3.2] at l1
    obtain ⟨a, ha, l4, -⟩ := T.devRay_key k (u (edge T d τ))
    have hz0 := (edge_facts T hd l3.1.le l3.2.le).2.1
    have l5 : ((T.devRay k (u (edge T d τ)) : HS 2) : 𝕄) = (‖(g : 𝕄 ≃ₗ[ℝ] 𝕄) (rayNormalize (HS.pole 2) (-s τ) : HS 2)‖⁻¹ * ‖-s τ‖⁻¹) • -(g : 𝕄 ≃ₗ[ℝ] 𝕄) (s τ) := by
      rw [l1, coe_hs_smul, coe_rayNormalize _ hz0, map_smul, smul_smul, map_neg]
    have hn : 0 < ‖(g : 𝕄 ≃ₗ[ℝ] 𝕄) (rayNormalize (HS.pole 2) (-s τ) : HS 2)‖⁻¹ * ‖-s τ‖⁻¹ :=
      mul_pos (inv_pos.2 (norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero _)))) (inv_pos.2 (norm_pos_iff.2 hz0))
    rw [l5, rfold_smul T.toSideTriangle k hn] at l4
    refine ⟨a⁻¹ * (‖(g : 𝕄 ≃ₗ[ℝ] 𝕄) (rayNormalize (HS.pole 2) (-s τ) : HS 2)‖⁻¹ * ‖-s τ‖⁻¹), mul_pos (inv_pos.2 ha) hn, ?_⟩
    rw [mul_smul, l4, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  -- the unit vector of the fold, changed of sign, is a path of `ℍ²`
  let y : ℝ → 𝕄 := fun τ => -unitV (T.foldV (u (edge T d τ)))
  have hy : ∀ {τ : ℝ} {c : ℝ} {k : Fin 3} {g : Causal.Flat.lorentz 2}, τ ∈ Icc 0 d → 0 < c → T.foldV (u (edge T d τ)) = c • T.rfold k (-(g : 𝕄 ≃ₗ[ℝ] 𝕄) (s τ)) →
      y τ = -T.rfold k (-(g : 𝕄 ≃ₗ[ℝ] 𝕄) (s τ)) := fun {τ c k g} hτ hc h => by
    show -unitV _ = _
    rw [h, unitV_smul hc, unitV_of_unit]
    rw [minkQ_rfold, Causal.Flat.minkQ_neg, Causal.Flat.lorentz.minkQ_apply g.2, (hsH τ hτ).1]
  have hends : y 0 = -T.v 1 ∧ y d = -T.v 2 := by
    obtain ⟨e1, e2⟩ := edge_ends T hd
    constructor
    · show -unitV _ = _
      rw [e1, hv₁, T.foldV_vertex, unitV_of_unit (T.v_unit 1)]
    · show -unitV _ = _
      rw [e2, hv₂, T.foldV_vertex, unitV_of_unit (T.v_unit 2)]
  have hQ : ∀ τ ∈ Icc 0 d, Causal.Flat.minkQ (T.foldV (u (edge T d τ))) < 0 := fun τ hτ => by
    obtain ⟨e1, e2⟩ := edge_ends T hd
    rcases hτ.1.eq_or_lt with rfl | h0
    · rw [e1, hv₁, T.foldV_vertex, T.v_unit]; norm_num
    rcases hτ.2.eq_or_lt with rfl | h1
    · rw [e2, hv₂, T.foldV_vertex, T.v_unit]; norm_num
    · obtain ⟨k, g, hg⟩ := hloc τ ⟨h0, h1⟩
      obtain ⟨c, hc, he⟩ := hg.self_of_nhds
      rw [he, Causal.Flat.minkQ_smul, minkQ_rfold, Causal.Flat.minkQ_neg, Causal.Flat.lorentz.minkQ_apply g.2, (hsH τ hτ).1]
      nlinarith [sq_pos_of_pos hc]
  have hyH : ∀ τ ∈ Icc 0 d, y τ ∈ Hyp := fun τ hτ => by
    rcases hτ.1.eq_or_lt with rfl | h0
    · rw [hends.1]; exact p1
    rcases hτ.2.eq_or_lt with rfl | h1
    · rw [hends.2]; exact p2
    · obtain ⟨k, g, hg⟩ := hloc τ ⟨h0, h1⟩
      obtain ⟨c, hc, he⟩ := hg.self_of_nhds
      rw [hy hτ hc he]
      exact neg_rfold_neg_mem _ _ (lorentz_mem_hyp g (hsH τ hτ))
  have hyc : ContinuousOn y (Icc 0 d) := by
    have h1 : ContinuousOn (fun τ => T.foldV (u (edge T d τ))) (Icc 0 d) :=
      T.continuous_foldV.comp_continuousOn (u.continuousOn.comp (continuousOn_edge T hd) hin)
    refine ContinuousOn.neg (ContinuousOn.smul (ContinuousOn.inv₀ ?_ fun τ hτ => (Real.sqrt_pos.2 (by linarith [hQ τ hτ])).ne') h1)
    exact Real.continuous_sqrt.comp_continuousOn (Causal.Flat.continuous_minkQ.comp_continuousOn h1).neg
  have hB2 : ∀ a b : 𝕄, minkB (-a) (-b) = minkB a b := fun a b => by
    simp only [minkB_coords, Prod.fst_neg, Prod.snd_neg, PiLp.neg_apply]; ring
  have hseg := path_eq_seg p1 p2 hd hpq hyc hyH hends.1 hends.2 fun τ₀ hτ₀ => by
    obtain ⟨k, g, hg⟩ := hloc τ₀ hτ₀
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (hg.and (Ioo_mem_nhds hτ₀.1 hτ₀.2))
    have hb' : ∀ t ∈ Ioo (τ₀ - δ) (τ₀ + δ), y t = -T.rfold k (-(g : 𝕄 ≃ₗ[ℝ] 𝕄) (s t)) := fun t ht => by
      obtain ⟨⟨c, hc, he⟩, h5⟩ := hb (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
      exact hy ⟨h5.1.le, h5.2.le⟩ hc he
    refine ⟨δ, hδ, fun t ht t' ht' => ?_⟩
    rw [hb' t ht, hb' t' ht', hB2]
    refine (minkB_rfold_le _ _ _ _).trans ?_
    rw [hB2, minkB_lorentz]
    exact (minkB_seg p1 p2 hd hpq t t').le
  intro τ hτ
  have hτ' : τ ∈ Icc 0 d := ⟨hτ.1.le, hτ.2.le⟩
  obtain ⟨c, hc, he⟩ := exists_smul_unitV (hQ τ hτ')
  refine eq_edge T hd hτ.1.le hτ.2.le (c := c) ?_
  rw [he]
  congr 1
  rw [← hseg τ hτ]
  show _ = - -_
  rw [neg_neg]

end Edge

/-- **The disc of two particles is rigid.** In the sphere of a triangle `v₀, v₁, v₂` of `GX.HSTri.HSTriangle`, with two past vertices, an isometry of the past disc which
fixes the two particles is the identity. -/
theorem isRigid_triangle (T : HSTriangle) {U Hm Hp Cm Cp : Set Dbl} (hP : Thierry.RegularPicture T.double U Hm Hp Cm Cp) : IsRigid T.double Hm := by
  intro u hu hfix
  obtain ⟨d₁, -⟩ := lightDiscs T.isRegularSphere hP
  obtain ⟨o1, o2, -, -⟩ := IsReplaced.parts_old hP
  have hv : ∀ i : Fin 2, vertex i.succ ∈ Hm := fun i => o1 ▸ Or.inr (by
    have := T.vertex_mem_singPiece i.succ
    rwa [sgV, decide_eq_false (Fin.succ_ne_zero i)] at this)
  have hsrc : T.double.hypPart false ⊆ u.source := by rw [o1]; exact subset_closure.trans hu.source
  obtain ⟨d, hd, hpq⟩ := exists_dist T
  have hedge := fix_edge T hu.iso hsrc (hfix _ (hv 0) ⟨_, rfl⟩) (hfix _ (hv 1) ⟨_, rfl⟩) hd hpq
  -- at the middle of the edge the element is the identity
  have hτ₀ : d / 2 ∈ Ioo 0 d := ⟨by linarith, by linarith⟩
  have hU := edge_mem_U T hd hτ₀.1 hτ₀.2
  have hx := hsrc (edge_mem_hyp T hd hτ₀.1.le hτ₀.2.le)
  have hns : edge T d (d / 2) ∉ T.double.sing := fun h => (exists_mem_U_iff _).1 ⟨0, hU⟩ h
  have hue := hedge _ hτ₀
  obtain ⟨g, hg⟩ := hu.iso.2 _ hx hns (T.devK 0) ⟨0, rfl⟩ (by rw [T.devK_source]; exact hU) (T.devK 0) ⟨0, rfl⟩ (by rw [hue, T.devK_source]; exact hU)
  have hec : ContinuousAt (edge T d) (d / 2) := (continuousOn_edge T hd).continuousAt (Icc_mem_nhds hτ₀.1 hτ₀.2)
  obtain ⟨p1, p2, -⟩ := past_mem T
  have hev : ∀ᶠ τ in 𝓝 (d / 2), τ ∈ Ioo 0 d ∧ (g : 𝕄 ≃ₗ[ℝ] 𝕄) (seg (-T.v 1) (-T.v 2) d τ) = seg (-T.v 1) (-T.v 2) d τ := by
    filter_upwards [hec.eventually hg, Ioo_mem_nhds hτ₀.1 hτ₀.2] with τ l1 l2
    refine ⟨l2, ?_⟩
    rw [hedge τ l2, devK_edge T hd l2.1 l2.2] at l1
    have hz0 := (edge_facts T hd l2.1.le l2.2.le).2.1
    have l3 := congrArg (fun r : HS 2 => (r : 𝕄)) l1
    simp only [coe_hs_smul, coe_rayNormalize _ hz0, map_smul, map_neg, smul_neg, neg_inj, smul_smul] at l3
    set w := seg (-T.v 1) (-T.v 2) d τ
    have hw : w ∈ Hyp := seg_mem p1 p2 hd hpq l2.1.le l2.2.le
    have hgw := lorentz_mem_hyp g hw
    have hn : 0 < ‖-w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hz0)
    -- two points of `ℍ²` on one line
    refine (GX.Scatter.eq_of_cross_eq_zero hgw hw ?_).symm
    have l4 := congrArg (fun v : 𝕄 => ‖-w‖ • v) l3
    simp only [smul_smul, mul_inv_cancel₀ (inv_pos.1 hn).ne', one_smul] at l4
    obtain ⟨c, hc⟩ : ∃ c : ℝ, w = c • (g : 𝕄 ≃ₗ[ℝ] 𝕄) w := ⟨_, l4⟩
    have l5 := GX.Scatter.cross_smul_self ((g : 𝕄 ≃ₗ[ℝ] 𝕄) w) c
    rwa [← hc] at l5
  -- two different points are fixed
  have hg1 : g = 1 := by
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hev
    have h1 := hb (y := d / 2) (by simpa using hδ)
    have h2 := hb (y := d / 2 + δ / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    refine eq_one_of_two (seg_mem p1 p2 hd hpq h1.1.1.le h1.1.2.le) (seg_mem p1 p2 hd hpq h2.1.1.le h2.1.2.le) (fun he => ?_) h1.2 h2.2
    have h3 := minkB_seg p1 p2 hd hpq (d / 2) (d / 2 + δ / 2)
    rw [← he, minkB_self (seg_mem p1 p2 hd hpq h1.1.1.le h1.1.2.le), neg_neg] at h3
    have h4 : (1 : ℝ) < Real.cosh (d / 2 - (d / 2 + δ / 2)) := Real.one_lt_cosh.2 (by linarith)
    linarith
  refine eq_id_of_germ d₁ ((finite_range vertex).countable.mono inter_subset_left) hu hfix (o1 ▸ edge_mem_hyp T hd hτ₀.1.le hτ₀.2.le) hns ?_
  filter_upwards [hg, (T.devK 0).open_source.mem_nhds (by rw [T.devK_source]; exact hU : edge T d (d / 2) ∈ (T.devK 0).source),
    (u.continuousAt hx).preimage_mem_nhds ((T.devK 0).open_source.mem_nhds (by rw [hue, T.devK_source]; exact hU))] with y l1 l2 l3
  rw [hg1, one_smul] at l1
  exact (T.devK 0).injOn l3 l2 l1

/-- **A rigid disc with two given particles and a given total angle.** `γ > 0`, `β_i < π`, `β₁ + β₂ > π + γ`. There is a past light disc with exactly two singular points, particles of
angles `2β₁`, `2β₂`, whose circle has an elliptic lifted holonomy of real angle `2γ ∈ ]0, 2π[`, and which is rigid. -/
theorem exists_pair_disc {γ : ℝ} (hγ : 0 < γ) {β : Fin 2 → ℝ} (hβ : ∀ i, β i < Real.pi) (h1 : γ + Real.pi < β 0 + β 1) :
    ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M) (H Z : Set M) (v : Fin 2 → M) (f : GTilde), IsLightDisc A H Z false ∧ HasHolonomy A Z f ∧
      GTilde.IsElliptic f ∧ GTilde.angle f = 2 * γ ∧ Function.Injective v ∧ A.sing ∩ H = range v ∧ (∀ i, HasParticle A (v i) (2 * β i)) ∧ IsRigid A H := by
  obtain ⟨T, t0, t1, t2⟩ := (HSTriangle.exists_angles_iff γ (β 0) (β 1)).2 ⟨hγ, hβ 0, hβ 1, h1⟩
  have hS := T.isRegularSphere
  obtain ⟨U, Hm, Hp, Cm, Cp, hP⟩ := hS.exists_picture
  obtain ⟨d₁, d₂⟩ := lightDiscs hS hP
  obtain ⟨y1, y2, -, -⟩ := hS.annulus hP
  obtain ⟨h₀, hh₀, -⟩ := EndsProjective.existsUnique_projectiveEnds y1 y2 (one_pow 2)
  have hf := ((hh₀.isProjIso y1 y2 d₁.regular d₂.regular).invariants.1 _).2 (T.hasHolonomy hP)
  obtain ⟨o1, o2, -, -⟩ := IsReplaced.parts_old hP
  have hv : ∀ i : Fin 2, vertex i.succ ∈ T.double.hypPart false := fun i => Or.inr (by
    have := T.vertex_mem_singPiece i.succ
    rwa [sgV, decide_eq_false (Fin.succ_ne_zero i)] at this)
  refine ⟨Dbl, inferInstance, T.double, Hm, Cm, fun i => vertex i.succ, _, d₁, hf, ?_, by rw [GTilde.angle_rot, t0],
    fun i j hij => Fin.succ_injective _ (vertex_injective hij), subset_antisymm ?_ ?_, fun i => ?_, isRigid_triangle T hP⟩
  · show PSL2.IsElliptic _
    rw [GTilde.toPSL_rot, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), t0]
    exact PSL2.isElliptic_slRot hγ (by linarith [hβ 0, hβ 1])
  · rintro _ ⟨⟨i, rfl⟩, hi⟩
    refine Fin.cases (fun hi => ?_) (fun j _ => ⟨j, rfl⟩) i hi
    have h0 : vertex 0 ∈ T.double.hypPart true := Or.inr (by have := T.vertex_mem_singPiece 0; rwa [sgV, decide_eq_true rfl] at this)
    rw [← o1] at hi
    exact absurd hi (Set.disjoint_left.1 T.double.disjoint_hypPart h0)
  · rintro _ ⟨i, rfl⟩
    exact ⟨⟨_, rfl⟩, o1 ▸ hv i⟩
  · refine ⟨_, inferInstance, _, T.isApexLink i.succ, minkQ_ellLink _ _, ?_⟩
    rw [coneAngle_ellLink]
    fin_cases i
    · show 2 * T.angle 1 = 2 * β 0; rw [t1]
    · show 2 * T.angle 2 = 2 * β 1; rw [t2]

end Triangle

end GX.ScatterGlue
