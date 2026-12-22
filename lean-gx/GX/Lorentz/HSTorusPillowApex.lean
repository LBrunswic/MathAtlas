import GX.Lorentz.HSTorusPillow
import GX.Lorentz.ThierryCrunch
import GX.Spherical.TroyanovTriangle

/-!
# BBS `bbsdef:Hcausal`, the « in other words » is false for closed surfaces: the quotient of the regular HS-torus by its involution is a compact connected positive singular HS-surface with four cone points of angle `π`, no singularity of an excluded type, and a closed causal curve

Research target `T-bbs-hcausal-pillow` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N61 § 6);
DEC-231 (« the version for closed HS-surfaces and HS-spheres is a distinct statement »). It concerns
the sentence after `` `bbsdef:Hcausal` `` (`colI_v1.tex` l.1120–1125). **No label is marked**: the
definition (l.1114–1118) and the statement of record, the singular-line form
(`GX.GammaLinkCircle.isCausalLine_iff`), are not touched. 0 `sorry`, standard axioms only.

> In other words, a singular HS-surface is causal if the following singularity types are excluded:
> - space-like or light-like singularities of degree $\geq 4$,
> - Misner singularities. (l.1120–1125)

## Main declarations (namespace `GX.TorusPillow`)

* **The folding lemma** `…isApexLink_of_fold`: a map `Φ : HS² → M` which, near the pole, is
  continuous, open, two-to-one modulo `R_π`, singular over the pole only, and reads elsewhere as an
  element of `SO₀(1,2)`, makes the elliptic circle `ℝ/πℤ` of cone angle `π`
  (`GX.coneApexCircle π`) a link of `Φ(pole)` at `p̄`. The inverse chart is
  `[φ, t] ↦ Φ([cos t p + sin t (0, cos φ, sin φ)])`, injective on a closed tube about the apex of
  `𝔢(ℝ/πℤ)`, an open partial homeomorphism by compactness.
* **(3) The four cone points.** The folding map at `[B_{kζ/2} (±pole)]` (`…foldMap`,
  `…foldMap_eq_iff` on `{|F| < ζ} ⊂ ℍ²₊`) gives **`…isApexLink_conePt`**: the link
  `…coneLink b` (`coneApexCircle π` over `ℍ²₊`, its `GX.GammaLinkCircle.neg` over `ℍ²₋`), of cone
  angle `π`, not regular, positive in both conventions. **`…isSingularHSSurface_pillow`**,
  `…isPositive_pillow`, `…isPositiveGlue_pillow`.
* **The excluded types** `…IsExcluded` (l.1123–1124 word for word: `.spacelike _ k` and
  `.lightlike _ _ k` with `k ≥ 4`, `.misner`). Every link at `p̄` of a singular point of `S` has type
  `.timelike b π` (`…linkType_of_isApexLink`); in any local model `𝔢(L)`, at either apex, `L` is not
  excluded, nor of a trivial holonomy `δᵏ`, `k ≥ 4` (**`…not_isExcluded_of_isIso`**).
* **Assembly** **`…pillow_spec`** (every `ζ > 0`); **the refutation**
  **`…not_forall_isCausal_of_not_isExcluded`**: « compact, connected, singular HS-surface, positive,
  all its singular points genuine and none of an excluded type » does not imply
  `GX.SingularHSStructure.IsCausal`. Instance **`…pillow_one_instance`** (`ζ = 1`): the points
  `±(1, 0, 0)`, `±(1, 0, tanh ½)`, the loop `r ↦ [(eʳ, 1, eʳ)]`.

## Hypothesis checklist

| BBS / N61 § 6 | here |
|---|---|
| « a singular HS-surface » (l.1120) | ✓ `GX.IsSingularHSSurface`; also compact and connected. The printed « oriented » (l.949) is not a field of it and is not stated: SCOPE (d) |
| « the following singularity types are excluded » (l.1121–1124) | ✓ `IsExcluded`, for every local model at every singular point, at either apex |
| « is causal » (l.1116) | ✓ `GX.SingularHSStructure.IsCausal`; it fails by its second clause, « no CCC » |
| « four cone points of angle `π` » | ✓ `isApexLink_conePt`, `coneAngle_coneLink` |
| « positive, since `π < 2π` » | ✓ `IsPositive` and `IsPositiveGlue` |
| the points of `𝒮` are singular (DEC-226 (a)) | ✓ `not_isRegular_coneLink`: genuine singularities |

## SCOPE (disclosed)

* **(a) What is refuted.** The sentence of l.1120–1125 read for closed (compact) singular
  HS-surfaces, the case HSCausal SCOPE (e) left open. The regular HS-torus (`𝒮 = ∅`,
  `…isSingularHSSurface_hsTorusQuotient` and `GX.hsTorusQuotient_spec`) already refutes it; here `𝒮`
  is not empty and every point of it is a genuine positive singularity. The reading for singular lines, the one of record (DEC-231 (e)),
  is true and proved.
* **(b) HS-spheres.** That `S ≃ₜ 𝕊²` is T-bbs-hcausal-pillow-sphere; until then nothing is claimed
  about HS-spheres, the links of points of a singular AdS manifold (l.963–964, l.1109–1112).
* **(c)** A closed causal curve is HSCausal's (HSCausal SCOPE (a), (b)); that the loop is
  light-like is not used.
* **(d) Orientation** (« oriented surface », l.949) is argued, not formalized: every chart change of
  `S` is in `SO₀(1,2)`, which preserves the orientation of `HS²` (l.621–623), since `τ` is induced by
  `R_π ∈ SO₀(1,2)`; and the orientation extends over the four points.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on
`GX.Lorentz.HSTorusPillow` and the strict `GX.Lorentz.ThierryCrunch` (and through it
`GX.Lorentz.HypConeHSApex`), `GX.Spherical.TroyanovTriangle` (`isOpenMap_restrict_of_isCompact`);
lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX.TorusPillow

open GX.TorusSwap

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

local instance factPi : Fact ((0 : ℝ) < Real.pi) := ⟨Real.pi_pos⟩

local instance factTwoPi : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨by positivity⟩

/-! ## 1. Folding a neighbourhood of the pole by `R_π`: an apex of cone angle `π` -/

section Fold

/-- The point at angle `t` from the pole on the segment of direction `a`. -/
def polarPt (a t : ℝ) : HS 2 := arcPt (HS.pole 2) (coneApexDir a) t

theorem polarPt_zero (a : ℝ) : polarPt a 0 = HS.pole 2 := arcPt_zero _ _

theorem continuous_polarPt : Continuous fun q : ℝ × ℝ => polarPt q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  exact (continuousAt_arcPt (HS.pole 2) (tpMk_coneApexDir_ne q.1) q.2).comp
    (f := fun q : ℝ × ℝ => (coneApexDir q.1, q.2))
    ((continuous_coneApexDir.comp continuous_fst).prodMk continuous_snd).continuousAt

/-- `polarPt a t = c (cos t, sin t e_a)`, `c > 0`. -/
theorem coe_polarPt (a t : ℝ) : ∃ c : ℝ, 0 < c ∧
    ((polarPt a t : HS 2) : 𝕄).1 = c * Real.cos t ∧
      ((polarPt a t : HS 2) : 𝕄).2 =
        (c * Real.sin t) • Complex.orthonormalBasisOneI.repr (Circle.exp a : ℂ) := by
  have hv := arcVec_ne_zero (HS.pole 2) (tpMk_coneApexDir_ne a) t
  refine ⟨‖arcVec (HS.pole 2) (coneApexDir a) t‖⁻¹, inv_pos.2 (norm_pos_iff.2 hv), ?_, ?_⟩ <;>
    rw [polarPt, arcPt, coe_rayNormalize _ hv]
  · simp [arcVec, HS.pole, coneApexDir]
  · simp [arcVec, HS.pole, coneApexDir, smul_smul]

theorem norm_dirE (a : ℝ) : ‖Complex.orthonormalBasisOneI.repr (Circle.exp a : ℂ)‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map, Circle.norm_coe]

theorem rotPi_smul_polarPt (a t : ℝ) : rotPi • polarPt a t = polarPt (a + Real.pi) t := by
  have h : rotPi = ((coneApexRot Real.pi : GammaP (HS.pole 2)) : Causal.Flat.lorentz 2) := by
    apply Subtype.ext
    apply LinearEquiv.ext fun w => ?_
    show (rotPi : 𝕄 ≃ₗ[ℝ] 𝕄) w = minkSpaceRot (Circle.exp Real.pi) w
    rw [rotPi_apply, minkSpaceRot_apply]
    refine Prod.ext rfl ?_
    show -w.2 = spaceRot (Circle.exp Real.pi) w.2
    apply Complex.orthonormalBasisOneI.repr.symm.injective
    simp [spaceRot, rotation_apply]
  rw [h, polarPt, smul_arcPt _ _ (tpMk_coneApexDir_ne a), coneApexRot_apply, polarPt]

theorem coneApexDir_periodic {a b : ℝ} (h : (a : AddCircle (2 * Real.pi)) = b) :
    coneApexDir a = coneApexDir b := by
  have : (Circle.exp a : Circle) = Circle.exp b := by
    have := congrArg AddCircle.homeomorphCircle' h
    rwa [AddCircle.homeomorphCircle'_apply_mk, AddCircle.homeomorphCircle'_apply_mk] at this
  rw [coneApexDir, coneApexDir, this]

theorem polarPt_periodic {a b : ℝ} (h : (a : AddCircle (2 * Real.pi)) = b) (t : ℝ) :
    polarPt a t = polarPt b t := by
  rw [polarPt, polarPt, coneApexDir_periodic h]

/-- Two real angles equal mod `π` are equal mod `2π` or differ by `π` mod `2π`. -/
theorem angle_mod_pi_iff {a b : ℝ} : (a : AddCircle Real.pi) = b ↔
    (a : AddCircle (2 * Real.pi)) = b ∨ ((a + Real.pi : ℝ) : AddCircle (2 * Real.pi)) = b := by
  have key : ∀ (p x y : ℝ), (x : AddCircle p) = y ↔ ∃ n : ℤ, n * p = y - x := fun p x y => by
    rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul]
  rw [key, key, key]
  constructor
  · rintro ⟨n, hn⟩
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact Or.inl ⟨k, by push_cast at hn; linarith⟩
    · exact Or.inr ⟨k, by push_cast at hn; linarith⟩
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact ⟨2 * n, by push_cast; linarith⟩
    · exact ⟨2 * n + 1, by push_cast; linarith⟩

/-- Every point of `HS²` is a `polarPt`. -/
theorem exists_polarPt (y : HS 2) : ∃ a, ∃ t ∈ Icc (0 : ℝ) Real.pi, y = polarPt a t := by
  by_cases h1 : y = HS.pole 2
  · exact ⟨0, 0, ⟨le_rfl, Real.pi_pos.le⟩, by rw [polarPt_zero, h1]⟩
  by_cases h2 : y = -HS.pole 2
  · exact ⟨0, Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, by rw [polarPt, arcPt_pi, h2]⟩
  obtain ⟨σ, hσ⟩ := coneApexLinkHomeo.surjective (dirOf (HS.pole 2) (y : 𝕄))
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective σ
  have hd : dirOf (HS.pole 2) (y : 𝕄) = dirOf (HS.pole 2) (coneApexDir a) := by
    rw [← hσ]; exact coneApexLinkHomeo_coe a
  obtain ⟨t, ht, hty⟩ := (mem_image_arcPt_iff (HS.pole 2) (tpMk_coneApexDir_ne a)).2
    (Or.inr (Or.inr ⟨(tpMk_ne_zero_iff _).2 ⟨h1, h2⟩, hd⟩))
  exact ⟨a, t, ht, hty.symm⟩

/-- **Polar coordinates are injective** off the pole. -/
theorem polarPt_inj {a b s t : ℝ} (hs : s ∈ Ico (0 : ℝ) Real.pi) (ht : t ∈ Ico (0 : ℝ) Real.pi)
    (h : polarPt a s = polarPt b t) :
    s = t ∧ (0 < s → (a : AddCircle (2 * Real.pi)) = b) := by
  have h0 : ∀ {a t : ℝ}, 0 < t → t < Real.pi → polarPt a t ≠ HS.pole 2 := fun {a t} h1 h2 =>
    ((tpMk_ne_zero_iff _).1 (tpMk_arcPt_ne_zero (HS.pole 2) (tpMk_coneApexDir_ne a) h1 h2)).1
  rcases hs.1.eq_or_lt with rfl | hs0
  · rcases ht.1.eq_or_lt with rfl | ht0
    · exact ⟨rfl, fun h => absurd h (lt_irrefl _)⟩
    · rw [polarPt_zero] at h
      exact absurd h.symm (h0 ht0 ht.2)
  · rcases ht.1.eq_or_lt with rfl | ht0
    · rw [polarPt_zero] at h
      exact absurd h (h0 hs0 hs.2)
    · have hd : dirOf (HS.pole 2) (coneApexDir a) = dirOf (HS.pole 2) (coneApexDir b) := by
        rw [← dirOf_arcPt (HS.pole 2) (tpMk_coneApexDir_ne a) hs0 hs.2,
          ← dirOf_arcPt (HS.pole 2) (tpMk_coneApexDir_ne b) ht0 ht.2]
        exact congrArg (fun y : HS 2 => dirOf (HS.pole 2) (y : 𝕄)) h
      have hab : (a : AddCircle (2 * Real.pi)) = b := by
        apply coneApexLinkHomeo.injective
        rw [coneApexLinkHomeo_coe, coneApexLinkHomeo_coe]
        exact hd
      refine ⟨?_, fun _ => hab⟩
      rw [← arcAngle_arcPt (HS.pole 2) (tpMk_coneApexDir_ne a) hs0 hs.2,
        ← arcAngle_arcPt (HS.pole 2) (tpMk_coneApexDir_ne b) ht0 ht.2, coneApexDir_periodic hab]
      rw [polarPt, polarPt, coneApexDir_periodic hab] at h
      rw [h]

/-- The open cap `{t < ε}` about the pole. -/
def cap (ε : ℝ) : Set (HS 2) :=
  {y | ‖(y : 𝕄).2‖ * Real.cos ε < Real.sin ε * (y : 𝕄).1}

theorem isOpen_cap (ε : ℝ) : IsOpen (cap ε) :=
  isOpen_lt ((continuous_snd.comp continuous_subtype_val).norm.mul continuous_const)
    (continuous_const.mul (continuous_fst.comp continuous_subtype_val))

theorem polarPt_mem_cap_iff {ε a t : ℝ} (hε : ε ∈ Ioo (0 : ℝ) Real.pi)
    (ht : t ∈ Icc (0 : ℝ) Real.pi) : polarPt a t ∈ cap ε ↔ t < ε := by
  obtain ⟨c, hc, h1, h2⟩ := coe_polarPt a t
  show ‖((polarPt a t : HS 2) : 𝕄).2‖ * _ < _ * ((polarPt a t : HS 2) : 𝕄).1 ↔ _
  rw [h1, h2, norm_smul, norm_dirE, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hc.le (Real.sin_nonneg_of_mem_Icc ht))]
  have e : Real.sin ε * (c * Real.cos t) - c * Real.sin t * Real.cos ε =
      c * Real.sin (ε - t) := by rw [Real.sin_sub]; ring
  rw [← sub_pos, e, mul_pos_iff_of_pos_left hc]
  constructor
  · intro h
    by_contra hle
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := ε - t) (by linarith)
      (by linarith [ht.2, hε.1])
    linarith
  · intro h
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.1, hε.2])

/-- The caps are a basis at the pole. -/
theorem exists_cap_subset {U : Set (HS 2)} (hU : U ∈ 𝓝 (HS.pole 2)) :
    ∃ ε ∈ Ioo (0 : ℝ) (Real.pi / 2), cap ε ⊆ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  set d := min δ (1 / 2) with hd
  have hd0 : 0 < d := lt_min hδ (by norm_num)
  refine ⟨Real.arctan d, ⟨Real.arctan_pos.2 hd0, Real.arctan_lt_pi_div_two d⟩, fun y hy => ?_⟩
  apply hball
  have hcos : 0 < Real.cos (Real.arctan d) := Real.cos_arctan_pos d
  have hy' : ‖(y : 𝕄).2‖ * Real.cos (Real.arctan d) <
      Real.sin (Real.arctan d) * (y : 𝕄).1 := hy
  have hs : Real.sin (Real.arctan d) = d * Real.cos (Real.arctan d) := by
    rw [← Real.tan_mul_cos hcos.ne', Real.tan_arctan]
  rw [hs] at hy'
  have h1 : ‖(y : 𝕄).2‖ < d * (y : 𝕄).1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hy0 : 0 < (y : 𝕄).1 := by
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg (y : 𝕄).2]
  have hm := HS.max_abs_fst_norm_snd y
  have hle : |(y : 𝕄).1| ≤ 1 := (le_max_left _ _).trans hm.le
  rw [abs_of_pos hy0] at hle hm
  have h2 : ‖(y : 𝕄).2‖ < d := by nlinarith
  have hd2 : d ≤ 1 / 2 := min_le_right _ _
  have hy1 : (y : 𝕄).1 = 1 := by
    rcases max_choice (y : 𝕄).1 ‖(y : 𝕄).2‖ with h | h
    · rw [← h]; exact hm
    · rw [h] at hm; linarith
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, Prod.norm_def]
  have e1 : ((y : 𝕄) - ((HS.pole 2 : HS 2) : 𝕄)).1 = 0 := by
    show (y : 𝕄).1 - 1 = 0
    rw [hy1, sub_self]
  have e2 : ((y : 𝕄) - ((HS.pole 2 : HS 2) : 𝕄)).2 = (y : 𝕄).2 := sub_zero _
  rw [e1, e2, norm_zero, max_eq_right (norm_nonneg _)]
  exact h2.trans_le (min_le_left _ _)

/-- The profile `t ↦ max 0 (min t (2ε − t))`: the identity on `[0, ε]`, `0` at `π`. -/
def prof (ε t : ℝ) : ℝ := max 0 (min t (2 * ε - t))

theorem prof_of_mem {ε t : ℝ} (h0 : 0 ≤ t) (h : t ≤ ε) : prof ε t = t := by
  rw [prof, min_eq_left (by linarith), max_eq_right h0]

theorem prof_mem {ε : ℝ} (hε : 0 < ε) (t : ℝ) : prof ε t ∈ Icc (0 : ℝ) ε :=
  ⟨le_max_left _ _, max_le hε.le (by
    rcases le_total t ε with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith))⟩

theorem prof_pi {ε : ℝ} (hε : ε ≤ Real.pi / 2) : prof ε Real.pi = 0 := by
  rw [prof, max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

theorem continuous_prof (ε : ℝ) : Continuous (prof ε) := by
  unfold prof; fun_prop

theorem continuous_polarPt_prof (ε : ℝ) :
    Continuous fun q : ℝ × Icc (0 : ℝ) Real.pi => polarPt q.1 (prof ε q.2) := by
  have h : Continuous fun q : ℝ × Icc (0 : ℝ) Real.pi => (q.1, prof ε (q.2 : ℝ)) :=
    continuous_fst.prodMk ((continuous_prof ε).comp (continuous_subtype_val.comp continuous_snd))
  have h2 := Continuous.comp continuous_polarPt h
  exact h2

variable {M : Type*} [TopologicalSpace M]

/-- **The folding lemma.** Let `Φ : HS² → M` be, on a neighbourhood `U` of the pole, continuous,
open, and two-to-one modulo `R_π`, let the pole be the only point of `U` over the singular set of
`A`, and let `Φ` read, near every other point of `U`, as an element of `SO₀(1,2)` in some chart
of `A`. Then the elliptic circle `ℝ/πℤ` of cone angle `π` is a link of `Φ(pole)` at `p̄`. -/
theorem isApexLink_of_fold [T2Space M] {A : SingularHSStructure M} (Φ : HS 2 → M)
    {U : Set (HS 2)} (hU : U ∈ 𝓝 (HS.pole 2)) (hc : ContinuousOn Φ U)
    (ho : ∀ V ⊆ U, IsOpen V → IsOpen (Φ '' V))
    (hinj : ∀ y ∈ U, ∀ y' ∈ U, Φ y = Φ y' ↔ y' = y ∨ y' = rotPi • y)
    (hsing : ∀ y ∈ U, Φ y ∈ A.sing ↔ y = HS.pole 2)
    (hread : ∀ y ∈ U, y ≠ HS.pole 2 → ∃ e ∈ A.atlas, Φ y ∈ e.source ∧
      ∃ g : Causal.Flat.lorentz 2, ∀ᶠ z in 𝓝 y, e (Φ z) = g • z) :
    A.IsApexLink (Φ (HS.pole 2)) (coneApexCircle Real.pi) := by
  obtain ⟨ε', hε', hcapU⟩ := exists_cap_subset hU
  set ε := ε' / 2 with hεdef
  have hε0 : 0 < ε := by linarith [hε'.1]
  have hεπ : ε < Real.pi / 2 := by linarith [hε'.1, hε'.2]
  have hε'π : ε' ∈ Ioo (0 : ℝ) Real.pi := ⟨hε'.1, by linarith [hε'.2, Real.pi_pos]⟩
  have hπ := Real.pi_pos
  have hmemU : ∀ a t, t ∈ Icc (0 : ℝ) ε → polarPt a t ∈ U := fun a t ht =>
    hcapU ((polarPt_mem_cap_iff hε'π ⟨ht.1, by linarith [ht.2]⟩).2 (by linarith [ht.2, hε'.1]))
  -- the value depends on the angle mod `π` only
  have hper : ∀ {a b : ℝ}, (a : AddCircle Real.pi) = b → ∀ t ∈ Icc (0 : ℝ) ε,
      Φ (polarPt a t) = Φ (polarPt b t) := fun {a b} hab t ht => by
    refine (hinj _ (hmemU a t ht) _ (hmemU b t ht)).2 ?_
    rcases angle_mod_pi_iff.1 hab with h | h
    · exact Or.inl (polarPt_periodic h t).symm
    · exact Or.inr (by rw [rotPi_smul_polarPt]; exact (polarPt_periodic h t).symm)
  set F : BiSusp (AddCircle Real.pi) → M :=
    BiSusp.lift (fun σ t => Φ (polarPt (angRep Real.pi σ) (prof ε t)))
      (fun σ σ' => by simp only [prof_of_mem le_rfl hε0.le, polarPt_zero])
      (fun σ σ' => by simp only [prof_pi hεπ.le, polarPt_zero]) with hF
  have hFa : ∀ (a : ℝ) (t : Icc (0 : ℝ) Real.pi),
      F (BiSusp.mk (a : AddCircle Real.pi) t) = Φ (polarPt a (prof ε t)) := fun a t =>
    hper (coe_angRep _) _ (prof_mem hε0 _)
  have hFm : ∀ (a : ℝ) (t : Icc (0 : ℝ) Real.pi), (t : ℝ) ≤ ε →
      F (BiSusp.mk (a : AddCircle Real.pi) t) = Φ (polarPt a t) := fun a t ht => by
    rw [hFa, prof_of_mem t.2.1 ht]
  have hFc : Continuous F := by
    refine BiSusp.continuous_lift _ _ ?_
    have hq : IsOpenQuotientMap (Prod.map ((↑) : ℝ → AddCircle Real.pi)
        (id : Icc (0 : ℝ) Real.pi → Icc (0 : ℝ) Real.pi)) :=
      IsOpenQuotientMap.prodMap (QuotientAddGroup.isOpenQuotientMap_mk) IsOpenQuotientMap.id
    refine hq.continuous_comp_iff.1 ?_
    have e : ((fun q : AddCircle Real.pi × Icc (0 : ℝ) Real.pi =>
        Φ (polarPt (angRep Real.pi q.1) (prof ε q.2))) ∘ Prod.map ((↑) : ℝ → AddCircle Real.pi) id) =
        fun q : ℝ × Icc (0 : ℝ) Real.pi => Φ (polarPt q.1 (prof ε q.2)) :=
      funext fun q => hFa q.1 q.2
    rw [e]
    exact hc.comp_continuous (continuous_polarPt_prof ε) fun q => hmemU _ _ (prof_mem hε0 _)
  -- injectivity on the closed tube
  have hinjK : InjOn F {x | BiSusp.ht x ≤ ε} := by
    intro x hx x' hx' hxx'
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
    obtain ⟨σ', t', rfl⟩ := BiSusp.mk_surjective x'
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective σ
    obtain ⟨a', rfl⟩ := QuotientAddGroup.mk_surjective σ'
    have ht : (t : ℝ) ≤ ε := hx
    have ht' : (t' : ℝ) ≤ ε := hx'
    have h := (hFm a t ht).symm.trans (hxx'.trans (hFm a' t' ht'))
    have hb : ∀ b : ℝ, polarPt a' t' = polarPt b t → (a : AddCircle Real.pi) = b →
        BiSusp.mk (a : AddCircle Real.pi) t = BiSusp.mk (a' : AddCircle Real.pi) t' := by
      intro b hb hab
      obtain ⟨h1, h2⟩ := polarPt_inj ⟨t'.2.1, by linarith⟩ ⟨t.2.1, by linarith⟩ hb
      rw [BiSusp.mk_eq_mk]
      rcases t'.2.1.eq_or_lt with h0 | h0
      · exact Or.inr (Or.inl ⟨by rw [← h1, ← h0], h0.symm⟩)
      · exact Or.inl ⟨hab.trans (angle_mod_pi_iff.2 (Or.inl (h2 h0))).symm, Subtype.ext h1.symm⟩
    rcases (hinj _ (hmemU a t ⟨t.2.1, ht⟩) _ (hmemU a' t' ⟨t'.2.1, ht'⟩)).1 h with h | h
    · exact hb a h rfl
    · rw [rotPi_smul_polarPt] at h
      exact hb _ h (angle_mod_pi_iff.2 (Or.inr rfl))
  -- the image of the open tube is the image of the cap
  have himg : F '' {x | BiSusp.ht x < ε} = Φ '' cap ε := by
    have hεI : ε ∈ Ioo (0 : ℝ) Real.pi := ⟨hε0, by linarith⟩
    ext m
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective σ
      have ht : (t : ℝ) < ε := hx
      exact ⟨polarPt a t, (polarPt_mem_cap_iff hεI t.2).2 ht, (hFm a t ht.le).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, t, ht, rfl⟩ := exists_polarPt y
      have ht' := (polarPt_mem_cap_iff hεI ht).1 hy
      exact ⟨BiSusp.mk (a : AddCircle Real.pi) ⟨t, ht⟩, ht', hFm a ⟨t, ht⟩ ht'.le⟩
  have hcapε : cap ε ⊆ U := by
    intro y hy
    obtain ⟨a, t, ht, rfl⟩ := exists_polarPt y
    exact hmemU a t ⟨ht.1, ((polarPt_mem_cap_iff ⟨hε0, by linarith⟩ ht).1 hy).le⟩
  haveI : Nonempty (BiSusp (AddCircle Real.pi)) := ⟨BiSusp.north _⟩
  haveI : CompactSpace (AddCircle Real.pi) := inferInstance
  haveI : CompactSpace (BiSusp (AddCircle Real.pi)) := Quotient.compactSpace
  have hVo : IsOpen {x : BiSusp (AddCircle Real.pi) | BiSusp.ht x < ε} :=
    isOpen_lt BiSusp.continuous_ht continuous_const
  have hKc : IsCompact {x : BiSusp (AddCircle Real.pi) | BiSusp.ht x ≤ ε} :=
    (isClosed_le BiSusp.continuous_ht continuous_const).isCompact
  have hVK : {x : BiSusp (AddCircle Real.pi) | BiSusp.ht x < ε} ⊆ {x | BiSusp.ht x ≤ ε} :=
    fun x hx => le_of_lt (show BiSusp.ht x < ε from hx)
  have hopen := isOpenMap_restrict_of_isCompact hKc hVo hVK hFc.continuousOn (hinjK.mono hVK)
    (by rw [himg]; exact ho _ hcapε (isOpen_cap ε))
    (fun x hx hxV ⟨x', hx', he⟩ => hxV (hinjK (hVK hx') hx he ▸ hx'))
  set χ : OpenPartialHomeomorph (BiSusp (AddCircle Real.pi)) M :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict ((hinjK.mono hVK).toPartialEquiv _ _)
      hFc.continuousOn hopen hVo with hχ
  have hχF : ∀ x, χ x = F x := fun x => rfl
  have hχs : χ.source = {x | BiSusp.ht x < ε} := rfl
  have hN : BiSusp.north (AddCircle Real.pi) ∈ χ.source := by
    rw [hχs]; exact hε0
  have hFN : F (BiSusp.north (AddCircle Real.pi)) = Φ (HS.pole 2) := by
    show Φ (polarPt _ (prof ε 0)) = _
    rw [prof_of_mem le_rfl hε0.le, polarPt_zero]
  -- `χ` is an HS-isomorphism
  have hiso : (coneApexDevData Real.pi).suspStructure.IsIso A χ := by
    refine SingularHSStructure.isIso_of_exists_chart (fun x hx => ?_) (fun x hx hxs => ?_)
    · obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective σ
      have ht : (t : ℝ) < ε := hx
      show F (BiSusp.mk (a : AddCircle Real.pi) t) ∈ A.sing ↔
        (t : ℝ) = 0 ∨ (t : ℝ) = Real.pi
      rw [hFm a t ht.le, hsing _ (hmemU a t ⟨t.2.1, ht.le⟩)]
      constructor
      · intro h
        rw [← polarPt_zero a] at h
        exact Or.inl (polarPt_inj ⟨t.2.1, by linarith⟩ ⟨le_rfl, hπ⟩ h).1
      · rintro (h | h)
        · rw [h, polarPt_zero]
        · linarith
    · obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
      have ht : (t : ℝ) < ε := hx
      have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => hxs (Or.inl h.symm)
      set φ₀ := angRep Real.pi σ
      set e := suspChart (coneApexChart Real.pi φ₀) (coneApexW Real.pi φ₀)
        (isConeLift_coneApexW φ₀) with he
      have heA : e ∈ (coneApexDevData Real.pi).suspStructure.atlas :=
        ⟨coneApexChart Real.pi φ₀, coneApexW Real.pi φ₀, isConeLift_coneApexW φ₀,
          isLiftOf_coneApexW φ₀, rfl⟩
      have hxe : BiSusp.mk σ t ∈ e.source := by
        rw [he, suspChart_source]
        exact ⟨(σ, t), ⟨mem_coneApexChart_source_self σ, ht0, by linarith⟩, rfl⟩
      -- `F = Φ ∘ e` on the tube
      have hFe : ∀ x ∈ {x : BiSusp (AddCircle Real.pi) | BiSusp.ht x < ε}, F x = Φ (e x) := by
        intro x hx
        obtain ⟨σ', t', rfl⟩ := BiSusp.mk_surjective x
        have hang : ((φ₀ + angRep Real.pi (σ' - φ₀) : ℝ) : AddCircle Real.pi) = σ' :=
          coe_chartAngle φ₀ σ'
        have := hFm (φ₀ + angRep Real.pi (σ' - φ₀)) t' (le_of_lt hx)
        rw [hang] at this
        exact this
      have heU : e (BiSusp.mk σ t) ∈ U := hmemU _ _ ⟨t.2.1, ht.le⟩
      have hene : e (BiSusp.mk σ t) ≠ HS.pole 2 := by
        intro h
        rw [← polarPt_zero 0] at h
        exact ht0.ne' (polarPt_inj (a := φ₀ + angRep Real.pi (σ - φ₀)) (b := 0)
          ⟨t.2.1, by linarith⟩ ⟨le_rfl, hπ⟩ h).1
      obtain ⟨e', he', hs', g, hg⟩ := hread _ heU hene
      refine ⟨e, heA, hxe, e', he', ?_, g, ?_⟩
      · rw [hχF, hFe _ hx]; exact hs'
      · filter_upwards [(e.continuousAt hxe).eventually hg, hVo.mem_nhds hx] with y hy hyV
        rw [hχF, hFe _ hyV, hy]
  refine ⟨coneApexDevData Real.pi, χ.symm, ?_, hiso.symm, ?_⟩
  · rw [← hFN, ← hχF]; exact χ.map_source hN
  · rw [← hFN, ← hχF, χ.left_inv hN]
    rfl

end Fold

/-! ## 2. The four cone points of angle `π` -/

section ConePoints

variable {ζ : ℝ}

/-- `y` or `−y`. -/
def sgn (b : Bool) (y : HS 2) : HS 2 := bif b then y else -y

theorem sgn_pole (b : Bool) : sgn b (HS.pole 2) = polePt b := rfl

theorem continuous_sgn (b : Bool) : Continuous (sgn b) := by
  cases b
  · exact (HS.negHomeomorph : HS 2 ≃ₜ HS 2).continuous
  · exact continuous_id

theorem smul_sgn (A : Causal.Flat.lorentz 2) (b : Bool) (y : HS 2) :
    A • sgn b y = sgn b (A • y) := by
  cases b
  · exact hs_smul_neg A y
  · rfl

theorem sgn_sgn (b : Bool) (y : HS 2) : sgn b (sgn b y) = y := by
  cases b
  · exact neg_neg y
  · rfl

theorem sgn_inj {b : Bool} {y y' : HS 2} : sgn b y = sgn b y' ↔ y = y' :=
  ⟨fun h => by rw [← sgn_sgn b y, h, sgn_sgn], fun h => by rw [h]⟩

theorem minkQ_sgn (b : Bool) (y : HS 2) :
    Causal.Flat.minkQ ((sgn b y : HS 2) : 𝕄) = Causal.Flat.minkQ (y : 𝕄) := by
  cases b
  · show Causal.Flat.minkQ ((-y : HS 2) : 𝕄) = _
    rw [coe_neg_hs, Causal.Flat.minkQ_neg]
  · rfl

theorem hsTorusF_sgn (b : Bool) {y : HS 2} (h : Causal.Flat.minkQ (y : 𝕄) < 0) :
    hsTorusF (sgn b y) = hsTorusF y := by
  cases b
  · show hsTorusF (-y) = _
    have h' : Causal.Flat.minkQ ((-y : HS 2) : 𝕄) < 0 := by
      rwa [coe_neg_hs, Causal.Flat.minkQ_neg]
    rw [hsTorusF_of_minkQ_neg h', hsTorusF_of_minkQ_neg h, coe_neg_hs]
    have e1 : dsMisnerV (-(y : 𝕄)) = -dsMisnerV (y : 𝕄) := by simp [dsMisnerV]; ring
    have e2 : hsTorusW (-(y : 𝕄)) = -hsTorusW (y : 𝕄) := by simp [hsTorusW]; ring
    rw [e1, e2, neg_div_neg_eq]
  · rfl

/-- The displaced point `B_{kζ/2} (±y)`. -/
def move (ζ : ℝ) (b : Bool) (k : ℤ) (y : HS 2) : HS 2 :=
  HS.boost (1 : Fin 2) (k * (ζ / 2)) • sgn b y

theorem continuous_move (b : Bool) (k : ℤ) : Continuous (move ζ b k) :=
  (continuous_const_smul _).comp (continuous_sgn b)

theorem move_mem_omega {b : Bool} {k : ℤ} {y : HS 2} (h : Causal.Flat.minkQ (y : 𝕄) < 0) :
    move ζ b k y ∈ hsTorusOmega :=
  boost_one_smul_mem_hsTorusOmega _ (mem_hsTorusOmega_of_minkQ_neg (by rwa [minkQ_sgn]))

/-- The neighbourhood `{|F| < ζ}` of the pole in `ℍ²₊`. -/
def nbhd (ζ : ℝ) : Set (HS 2) := {y | y ∈ HS.piece 2 .hypPlus ∧ |hsTorusF y| < ζ}

theorem minkQ_nbhd {y : HS 2} (h : y ∈ nbhd ζ) : Causal.Flat.minkQ (y : 𝕄) < 0 := h.1.2

theorem isOpen_nbhd (ζ : ℝ) : IsOpen (nbhd ζ) :=
  ContinuousOn.isOpen_inter_preimage (f := fun y => |hsTorusF y|) (t := Iio ζ)
    ((continuousOn_hsTorusF.mono fun _ h => mem_hsTorusOmega_of_minkQ_neg h.2).abs)
    HS.isOpen_hypPlus isOpen_Iio

theorem pole_mem_nbhd (hζ : 0 < ζ) : HS.pole 2 ∈ nbhd ζ :=
  ⟨HS.pole_mem_hypPlus, by rw [hsTorusF_pole, abs_zero]; exact hζ⟩

open Classical in
/-- **The folding map at `[B_{kζ/2} (±pole)]`**: `y ↦ [B_{kζ/2} (±y)]` (a constant off the domain,
which is never read). -/
def foldMap (ζ : ℝ) (b : Bool) (k : ℤ) (y : HS 2) : Pillow ζ :=
  if h : move ζ b k y ∈ hsTorusOmega then cls (HSTorus.mk ζ (move ζ b k y) h)
  else conePt ζ b k

theorem foldMap_of_mem {b : Bool} {k : ℤ} {y : HS 2} (h : move ζ b k y ∈ hsTorusOmega) :
    foldMap ζ b k y = cls (HSTorus.mk ζ (move ζ b k y) h) := dif_pos h

theorem foldMap_pole (b : Bool) (k : ℤ) : foldMap ζ b k (HS.pole 2) = conePt ζ b k :=
  foldMap_of_mem (move_mem_omega HS.pole_mem_hypPlus.2)

/-- Around `y` in the domain, `foldMap` is `cls` of the displaced point. -/
theorem eventually_foldMap {b : Bool} {k : ℤ} {y : HS 2} (h : move ζ b k y ∈ hsTorusOmega)
    {P : HSTorus ζ → Pillow ζ → Prop}
    (hP : ∀ᶠ τ in 𝓝 (HSTorus.mk ζ (move ζ b k y) h), P τ (cls τ)) :
    ∀ᶠ z in 𝓝 y, ∃ h' : move ζ b k z ∈ hsTorusOmega,
      P (HSTorus.mk ζ (move ζ b k z) h') (foldMap ζ b k z) := by
  obtain ⟨V, hV, hVP⟩ := (mem_nhds_induced HSTorus.val _ _).1
    (by rw [← HSTorus.isEmbedding_val.eq_induced]; exact hP)
  have hc := (continuous_move (ζ := ζ) b k).continuousAt (x := y)
  filter_upwards [hc.preimage_mem_nhds hV,
    hc.preimage_mem_nhds (hsTorusOmega.isOpen.mem_nhds h)] with z hz hz'
  refine ⟨hz', ?_⟩
  rw [foldMap_of_mem hz']
  exact hVP (show HSTorus.val (HSTorus.mk ζ (move ζ b k z) hz') ∈ V from hz)

theorem continuousOn_foldMap (b : Bool) (k : ℤ) : ContinuousOn (foldMap ζ b k) (nbhd ζ) := by
  intro y hy
  have h := move_mem_omega (ζ := ζ) (b := b) (k := k) (minkQ_nbhd hy)
  refine ContinuousAt.continuousWithinAt fun N hN => ?_
  rw [foldMap_of_mem h] at hN
  exact (eventually_foldMap h (P := fun _ m => m ∈ N)
    (continuous_cls.continuousAt.preimage_mem_nhds hN)).mono fun z hz => hz.2

theorem isOpen_foldMap_image (b : Bool) (k : ℤ) {V : Set (HS 2)} (hV : V ⊆ nbhd ζ)
    (hVo : IsOpen V) : IsOpen (foldMap ζ b k '' V) := by
  have hset : foldMap ζ b k '' V = cls '' (HSTorus.val ⁻¹'
      ((fun z => sgn b (HS.boost (1 : Fin 2) (-(k * (ζ / 2))) • z)) ⁻¹' V) : Set (HSTorus ζ)) := by
    have hinv : ∀ y, sgn b (HS.boost (1 : Fin 2) (-(k * (ζ / 2))) • move ζ b k y) = y := fun y => by
      rw [move, boost_smul_boost_smul, neg_add_cancel, boost_one_zero, one_smul, sgn_sgn]
    ext m
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h := move_mem_omega (ζ := ζ) (b := b) (k := k) (minkQ_nbhd (hV hy))
      refine ⟨HSTorus.mk ζ _ h, ?_, (foldMap_of_mem h).symm⟩
      show sgn b (_ • move ζ b k y) ∈ V
      rwa [hinv]
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨_, hσ, ?_⟩
      have e : move ζ b k (sgn b (HS.boost (1 : Fin 2) (-(k * (ζ / 2))) • σ.val)) = σ.val := by
        rw [move, sgn_sgn, boost_smul_boost_smul, add_neg_cancel, boost_one_zero, one_smul]
      rw [foldMap_of_mem (by rw [e]; exact σ.val_mem)]
      exact congrArg cls (HSTorus.ext e)
  rw [hset]
  exact isOpenMap_cls _ ((hVo.preimage ((continuous_sgn b).comp (continuous_const_smul _))).preimage
    HSTorus.continuous_val)

/-- An integer translate of `F` by `2nζ` staying in `]−ζ, ζ[` is trivial. -/
theorem int_eq_zero_of_abs (hζ : 0 < ζ) {n : ℤ} (h : |(n : ℝ) * (2 * ζ)| < 2 * ζ) : n = 0 := by
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * ζ)] at h
  have h1 : |(n : ℝ)| < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have h2 : |n| < 1 := by exact_mod_cast h1
  exact Int.abs_lt_one_iff.1 h2

/-- **The folding map is two-to-one modulo `R_π`** on `{|F| < ζ}`. -/
theorem foldMap_eq_iff (hζ : 0 < ζ) (b : Bool) (k : ℤ) {y y' : HS 2} (hy : y ∈ nbhd ζ)
    (hy' : y' ∈ nbhd ζ) : foldMap ζ b k y = foldMap ζ b k y' ↔ y' = y ∨ y' = rotPi • y := by
  have hq := minkQ_nbhd hy
  have hq' := minkQ_nbhd hy'
  rw [foldMap_of_mem (move_mem_omega hq), foldMap_of_mem (move_mem_omega hq'), cls_eq_iff]
  have hF := abs_lt.1 hy.2
  have hF' := abs_lt.1 hy'.2
  have hΩ := mem_hsTorusOmega_of_minkQ_neg hq
  have cancel : ∀ (c : ℝ) (z : HS 2), move ζ b k y' = HS.boost (1 : Fin 2) c • sgn b z →
      y' = HS.boost (1 : Fin 2) (c - k * (ζ / 2)) • z := fun c z h => by
    have := congrArg (fun w => HS.boost (1 : Fin 2) (-(k * (ζ / 2))) • w) h
    simp only [move, boost_smul_boost_smul, neg_add_cancel, boost_one_zero, one_smul] at this
    rw [smul_sgn, sgn_inj] at this
    rw [this]
    congr 2; ring
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · left
      change move ζ b k y' = _ • HS.boost (1 : Fin 2) (k * (ζ / 2)) • sgn b y at hn
      rw [boost_smul_boost_smul] at hn
      have h1 := cancel _ _ hn
      rw [show n * ζ + k * (ζ / 2) - k * (ζ / 2) = n * ζ by ring] at h1
      have h2 := congrArg hsTorusF h1
      rw [hsTorusF_boost _ hΩ] at h2
      have h3 : n = 0 := int_eq_zero_of_abs hζ (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [h1, h3, Int.cast_zero, zero_mul, boost_one_zero, one_smul]
    · right
      change move ζ b k y' = _ • rotPi • HS.boost (1 : Fin 2) (k * (ζ / 2)) • sgn b y at hn
      rw [rotPi_smul_boost_smul, boost_smul_boost_smul, smul_sgn rotPi] at hn
      have h1 := cancel _ _ hn
      rw [show n * ζ + -(k * (ζ / 2)) - k * (ζ / 2) = ((n - k : ℤ) : ℝ) * ζ by push_cast; ring] at h1
      have h2 := congrArg hsTorusF h1
      rw [hsTorusF_boost _ (rotPi_smul_mem_hsTorusOmega_iff.2 hΩ), hsTorusF_rotPi_smul] at h2
      have h3 : n - k = 0 := int_eq_zero_of_abs hζ (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [h1, h3, Int.cast_zero, zero_mul, boost_one_zero, one_smul]
  · rintro (rfl | rfl)
    · exact Or.inl ⟨0, by rw [Int.cast_zero, zero_mul, boost_one_zero, one_smul]⟩
    · refine Or.inr ⟨k, ?_⟩
      show move ζ b k (rotPi • y) = _ • rotPi • move ζ b k y
      rw [move, move, rotPi_smul_boost_smul, boost_smul_boost_smul, smul_sgn rotPi]
      congr 2; ring

/-- **The pole is the only point of the neighbourhood over the singular set.** -/
theorem foldMap_mem_sing_iff (hζ : 0 < ζ) (b : Bool) (k : ℤ) {y : HS 2} (hy : y ∈ nbhd ζ) :
    foldMap ζ b k y ∈ (pillow hζ).sing ↔ y = HS.pole 2 := by
  have hq := minkQ_nbhd hy
  constructor
  · intro h
    have hΩ := move_mem_omega (ζ := ζ) (b := b) (k := k) hq
    rw [foldMap_of_mem hΩ, cls_mem_sing_iff, mem_fixedSet_iff] at h
    obtain ⟨n, hn⟩ := h
    have hy2 : rotPi • y ∈ nbhd ζ := by
      refine ⟨rotPi_smul_mem_piece_iff.2 hy.1, ?_⟩
      rw [hsTorusF_rotPi_smul, abs_neg]; exact hy.2
    have h1 : foldMap ζ b k y = foldMap ζ b k (rotPi • y) :=
      (foldMap_eq_iff hζ b k hy hy2).2 (Or.inr rfl)
    -- `R_π y = B_{(n+k)ζ} y`, and `F` pins `n + k = 0`
    have h2 : rotPi • y = HS.boost (1 : Fin 2) (((n + k : ℤ) : ℝ) * ζ) • y := by
      change rotPi • move ζ b k y = _ • move ζ b k y at hn
      rw [move, rotPi_smul_boost_smul, boost_smul_boost_smul, smul_sgn rotPi] at hn
      have := congrArg (fun w => HS.boost (1 : Fin 2) (k * (ζ / 2)) • w) hn
      simp only [boost_smul_boost_smul, add_neg_cancel, boost_one_zero, one_smul] at this
      rw [smul_sgn, sgn_inj] at this
      rw [this]
      congr 2; push_cast; ring
    have h3 := congrArg hsTorusF h2
    rw [hsTorusF_boost _ (mem_hsTorusOmega_of_minkQ_neg hq), hsTorusF_rotPi_smul] at h3
    have hF := abs_lt.1 hy.2
    have h4 : n + k = 0 := int_eq_zero_of_abs hζ (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [h4, Int.cast_zero, zero_mul, boost_one_zero, one_smul] at h2
    obtain ⟨b', hb'⟩ := eq_polePt_of_rotPi h2
    cases b'
    · have := polePt_mem false
      rw [← hb'] at this
      exact absurd hy.1 (Set.disjoint_right.1 (HS.pairwise_disjoint_piece (by decide)) this)
    · exact hb'
  · rintro rfl
    rw [foldMap_pole]
    exact (cls_mem_sing_iff hζ _).2 (conePtTor_mem b k)

/-- **(3) At each of the four points, the elliptic circle of cone angle `π`**, negated over
`ℍ²₋`, is a link at `p̄`. -/
def coneLink (b : Bool) : GammaLinkCircle (AddCircle Real.pi) :=
  bif b then coneApexCircle Real.pi else (coneApexCircle Real.pi).neg

theorem isApexLink_conePt (hζ : 0 < ζ) (b : Bool) (k : ℤ) :
    (pillow hζ).IsApexLink (conePt ζ b k) (coneLink b) := by
  haveI := t2Space_pillow hζ
  have hread : ∀ y ∈ nbhd ζ, y ≠ HS.pole 2 → ∃ e ∈ (pillow hζ).atlas,
      foldMap ζ b k y ∈ e.source ∧
        ∃ g : Causal.Flat.lorentz 2, ∀ᶠ z in 𝓝 y, e (foldMap ζ b k z) = g • sgn b z := by
    intro y hy hne
    have hΩ := move_mem_omega (ζ := ζ) (b := b) (k := k) (minkQ_nbhd hy)
    have hs := mt (foldMap_mem_sing_iff hζ b k hy).1 hne
    rw [foldMap_of_mem hΩ, cls_mem_sing_iff] at hs
    obtain ⟨e, he, hse, g, hg⟩ := exists_chart_cls hζ hs
    refine ⟨e, he, by rw [foldMap_of_mem hΩ]; exact hse, g * HS.boost (1 : Fin 2) (k * (ζ / 2)), ?_⟩
    filter_upwards [eventually_foldMap hΩ (P := fun τ m => e m = g • τ.val) hg] with z hz
    obtain ⟨_, hz⟩ := hz
    rw [hz, mul_smul]; rfl
  cases b
  · refine SingularHSStructure.IsApexLink.of_neg ?_
    rw [← foldMap_pole]
    refine isApexLink_of_fold (A := (pillow hζ).neg) (foldMap ζ false k)
      ((isOpen_nbhd ζ).mem_nhds (pole_mem_nbhd hζ)) (continuousOn_foldMap false k)
      (fun V hV hVo => isOpen_foldMap_image false k hV hVo)
      (fun y hy y' hy' => foldMap_eq_iff hζ false k hy hy')
      (fun y hy => foldMap_mem_sing_iff hζ false k hy) fun y hy hne => ?_
    obtain ⟨e, he, hse, g, hg⟩ := hread y hy hne
    refine ⟨_, SingularHSStructure.negChart_mem_neg he,
      by rw [SingularHSStructure.negChart_source]; exact hse, g, ?_⟩
    filter_upwards [hg] with z hz
    rw [SingularHSStructure.negChart_apply, hz]
    show -(g • (-z)) = g • z
    rw [hs_smul_neg, neg_neg]
  · rw [← foldMap_pole]
    exact isApexLink_of_fold (foldMap ζ true k)
      ((isOpen_nbhd ζ).mem_nhds (pole_mem_nbhd hζ)) (continuousOn_foldMap true k)
      (fun V hV hVo => isOpen_foldMap_image true k hV hVo)
      (fun y hy y' hy' => foldMap_eq_iff hζ true k hy hy')
      (fun y hy => foldMap_mem_sing_iff hζ true k hy) hread

theorem coneAngle_coneLink (b : Bool) : (coneLink b).coneAngle = Real.pi := by
  cases b
  · exact (GammaLinkCircle.coneAngle_neg _).trans coneAngle_coneApexCircle
  · exact coneAngle_coneApexCircle

theorem coneLink_pt (b : Bool) : (coneLink b).pt = polePt b := by cases b <;> rfl

theorem minkQ_coneLink (b : Bool) : Causal.Flat.minkQ ((coneLink b).pt : 𝕄) < 0 := by
  rw [coneLink_pt]; exact minkQ_lt_zero_of_mem_hypPiece (polePt_mem b)

theorem not_isRegular_coneLink (b : Bool) : ¬ (coneLink b).IsRegular := by
  rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike (minkQ_coneLink b), coneAngle_coneLink]
  linarith [Real.pi_pos]

theorem isPositive_coneLink (b : Bool) : (coneLink b).IsPositive := by
  have h : (coneApexCircle Real.pi).IsPositive :=
    isPositive_coneApexCircle (by linarith [Real.pi_pos])
  cases b
  · exact (GammaLinkCircle.isPositive_neg_iff_of_timelike (minkQ_coneLink true)).2 h
  · exact h

theorem isPositiveGlue_coneLink (b : Bool) : (coneLink b).IsPositiveGlue :=
  (GammaLinkCircle.isPositiveGlue_iff_isPositive_of_timelike (minkQ_coneLink b)).2
    (isPositive_coneLink b)

/-- Every singular point of `S` is one of the four. -/
theorem exists_conePt_of_mem_sing (hζ : 0 < ζ) {x : Pillow ζ} (hx : x ∈ (pillow hζ).sing) :
    ∃ b k, x = conePt ζ b k := by
  rw [pillow_sing_eq] at hx
  rcases hx with h | h | h | h
  · exact ⟨true, 0, h⟩
  · exact ⟨true, 1, h⟩
  · exact ⟨false, 0, h⟩
  · exact ⟨false, 1, h⟩

/-- The regular HS-torus is a singular HS-surface, with `𝒮 = ∅`. -/
theorem isSingularHSSurface_hsTorusQuotient (hζ : 0 < ζ) :
    IsSingularHSSurface (Orbits (Multiplicative ℤ) (HSTorus ζ)) (hsTorusQuotient hζ) := by
  have h0 := hsTorusQuotient_sing hζ
  haveI := t2Space_hsTorusOrbits hζ
  refine ⟨isTopologicalSurface_of_forall_chart fun x => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨e, -, hx⟩ := (hsTorusQuotient hζ).exists_chart (x := x)
      (by rw [h0]; exact notMem_empty x)
    exact ⟨HS 2, inferInstance, e, isTopologicalSurface_hs2, hx⟩
  · rw [h0]; infer_instance
  · rw [h0] at hx; exact absurd hx (notMem_empty x)

/-- **`S` is a singular HS-surface** (`bbsdef:singular_hs_surface_oriented_surface`, as the strict
`GX.IsSingularHSSurface`). -/
theorem isSingularHSSurface_pillow (hζ : 0 < ζ) : IsSingularHSSurface (Pillow ζ) (pillow hζ) := by
  haveI := t2Space_pillow hζ
  have hlink : ∀ x ∈ (pillow hζ).sing, ∃ (C : GammaLinkCircle (AddCircle Real.pi)) (Δ : C.DevData)
      (φ : OpenPartialHomeomorph (Pillow ζ) (BiSusp (AddCircle Real.pi))), x ∈ φ.source ∧
        (pillow hζ).IsIso Δ.suspStructure φ := fun x hx => by
    obtain ⟨b, k, rfl⟩ := exists_conePt_of_mem_sing hζ hx
    obtain ⟨Δ, φ, h1, h2, -⟩ := isApexLink_conePt hζ b k
    exact ⟨_, Δ, φ, h1, h2⟩
  refine ⟨isTopologicalSurface_of_forall_chart fun x => ?_, ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ (pillow hζ).sing
    · obtain ⟨C, Δ, φ, h, -⟩ := hlink x hx
      exact ⟨_, inferInstance, φ, C.isTopologicalSurface_susp, h⟩
    · obtain ⟨e, -, h⟩ := (pillow hζ).exists_chart hx
      exact ⟨HS 2, inferInstance, e, isTopologicalSurface_hs2, h⟩
  · have hfin : (pillow hζ).sing.Finite := by rw [pillow_sing_eq]; exact Set.toFinite _
    haveI := hfin.to_subtype
    infer_instance
  · obtain ⟨C, Δ, φ, h⟩ := hlink x hx
    exact ⟨_, inferInstance, C, Δ, φ, h⟩

theorem isPositive_pillow (hζ : 0 < ζ) : (pillow hζ).IsPositive := fun x hx => by
  obtain ⟨b, k, rfl⟩ := exists_conePt_of_mem_sing hζ hx
  exact ⟨_, inferInstance, _, isApexLink_conePt hζ b k, isPositive_coneLink b⟩

theorem isPositiveGlue_pillow (hζ : 0 < ζ) : (pillow hζ).IsPositiveGlue := fun x hx => by
  obtain ⟨b, k, rfl⟩ := exists_conePt_of_mem_sing hζ hx
  exact ⟨_, inferInstance, _, isApexLink_conePt hζ b k, isPositiveGlue_coneLink b⟩

/-- **The singularity types excluded at l.1123–1124**: space-like or light-like of degree `≥ 4`,
and Misner. -/
def IsExcluded : LinkType → Prop
  | .spacelike _ k => 4 ≤ k
  | .lightlike _ _ k => 4 ≤ k
  | .misner => True
  | _ => False

/-- **Every link at `p̄` of every singular point of `S`** is time-like, of cone angle `π`, and
not regular: its type is `.timelike b π`. -/
theorem linkType_of_isApexLink (hζ : 0 < ζ) {b : Bool} {k : ℤ} {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (hC : (pillow hζ).IsApexLink (conePt ζ b k) C) :
    C.linkType = .timelike b Real.pi ∧ C.coneAngle = Real.pi ∧ ¬ C.IsRegular := by
  have h0 := isApexLink_conePt hζ b k
  have hreg := h0.region_eq hC (minkQ_coneLink b)
  rw [coneLink_pt, HS.region_eq_of_mem (polePt_mem b)] at hreg
  have hq : Causal.Flat.minkQ (C.pt : 𝕄) < 0 :=
    minkQ_lt_zero_of_mem_hypPiece (HS.mem_piece_iff_region.2 hreg)
  have hang : C.coneAngle = Real.pi := (hC.coneAngle_eq h0 (minkQ_coneLink b)).trans
    (coneAngle_coneLink b)
  refine ⟨?_, hang, ?_⟩
  · refine GammaLinkCircle.hasType_iff.1 ?_
    obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
    obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
    refine ⟨θ, hθ, E, D, f, h, hreg, ?_⟩
    rw [← GammaLinkCircle.coneAngle_eq hθ h, hang]
  · rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hq, hang]
    linarith [Real.pi_pos]

/-- **No singular point of `S` has a link of an excluded type**, through any link at `p̄`. -/
theorem not_isExcluded_pillow (hζ : 0 < ζ) {x : Pillow ζ} (hx : x ∈ (pillow hζ).sing) {L : Type}
    [TopologicalSpace L] {C : GammaLinkCircle L} (hC : (pillow hζ).IsApexLink x C) :
    ¬ IsExcluded C.linkType ∧ ¬ C.linkType.IsHighDegree := by
  obtain ⟨b, k, rfl⟩ := exists_conePt_of_mem_sing hζ hx
  rw [(linkType_of_isApexLink hζ hC).1]
  exact ⟨id, id⟩

/-- **Either apex** (l.951–952, DEC-226 (b)): whatever the local model `𝔢(L)` of `S` at a singular
point, and whichever apex the point goes to, `L` is not of an excluded type. -/
theorem not_isExcluded_of_isIso (hζ : 0 < ζ) {x : Pillow ζ} (hx : x ∈ (pillow hζ).sing) {L : Type}
    [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)
    {φ : OpenPartialHomeomorph (Pillow ζ) (BiSusp L)} (hxφ : x ∈ φ.source)
    (hφ : (pillow hζ).IsIso Δ.suspStructure φ) :
    ¬ IsExcluded C.linkType ∧ ¬ C.linkType.IsHighDegree := by
  haveI := C.nonempty
  rcases (hφ.1 x hxφ).2 hx with h | h
  · exact not_isExcluded_pillow hζ hx ⟨Δ, φ, hxφ, hφ, h⟩
  · have hC := SingularHSStructure.isApexLink_antipode_of_south Δ hxφ hφ (BiSusp.eq_south_of_ht h)
    have h2 := not_isExcluded_pillow hζ hx hC
    rw [GammaLinkCircle.linkType_antipode] at h2
    revert h2
    generalize C.linkType = t
    rcases t with ⟨_ | _, a⟩ | _ | _ | _ | (_ | _) | (_ | _) | ⟨_ | _, k⟩ | ⟨_ | _, _ | _, k⟩ | k <;>
      exact id

end ConePoints

/-! ## 3. Assembly, the refutation, and the instance `ζ = 1` -/

section Assembly

variable {ζ : ℝ}

/-- **The quotient `S` of the regular HS-torus by its involution** (N61 § 6), for every `ζ > 0`:
a compact, connected, Hausdorff singular HS-surface, singular at exactly the four classes
`[±pole]`, `[±B_{ζ/2} pole]`, each a genuine (non-regular) singularity with the elliptic circle of
cone angle `π` as a link at `p̄`; positive in both conventions; no singular point is of a type
excluded at l.1123–1124, in any local model and at either apex; and yet `S` has a closed causal
curve, so it is not causal. -/
theorem pillow_spec (hζ : 0 < ζ) :
    CompactSpace (Pillow ζ) ∧ ConnectedSpace (Pillow ζ) ∧ T2Space (Pillow ζ) ∧
      IsSingularHSSurface (Pillow ζ) (pillow hζ) ∧
      ((pillow hζ).sing =
          {conePt ζ true 0, conePt ζ true 1, conePt ζ false 0, conePt ζ false 1} ∧
        (pillow hζ).sing.ncard = 4) ∧
      (∀ b k, (pillow hζ).IsApexLink (conePt ζ b k) (coneLink b) ∧
        (coneLink b).coneAngle = Real.pi ∧ (coneLink b).pt ∈ HS.piece 2 (hypPiece b) ∧
        ¬ (coneLink b).IsRegular) ∧
      (∀ (b : Bool) (k : ℤ) (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
        (pillow hζ).IsApexLink (conePt ζ b k) C → C.linkType = .timelike b Real.pi) ∧
      (pillow hζ).IsPositive ∧ (pillow hζ).IsPositiveGlue ∧
      (∀ x ∈ (pillow hζ).sing, ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L)
        (Δ : C.DevData) (φ : OpenPartialHomeomorph (Pillow ζ) (BiSusp L)), x ∈ φ.source →
        (pillow hζ).IsIso Δ.suspStructure φ →
          ¬ IsExcluded C.linkType ∧ ¬ C.linkType.IsHighDegree) ∧
      (∀ x ∈ (pillow hζ).sing, ¬ (pillow hζ).HasHighDegreeAt x) ∧
      (pillow hζ).IsClosedCausalCurve (loop ζ) ∧ (pillow hζ).HasCCC ∧ ¬ (pillow hζ).IsCausal :=
  ⟨compactSpace_pillow hζ, connectedSpace_pillow ζ, t2Space_pillow hζ,
    isSingularHSSurface_pillow hζ, ⟨pillow_sing_eq hζ, ncard_pillow_sing hζ⟩,
    fun b k => ⟨isApexLink_conePt hζ b k, coneAngle_coneLink b,
      by rw [coneLink_pt]; exact polePt_mem b, not_isRegular_coneLink b⟩,
    fun _ _ _ _ _ hC => (linkType_of_isApexLink hζ hC).1, isPositive_pillow hζ,
    isPositiveGlue_pillow hζ,
    fun _ hx _ _ _ Δ _ hxφ hφ => not_isExcluded_of_isIso hζ hx Δ hxφ hφ,
    fun _ hx ⟨_, _, _, hC, hd⟩ => (not_isExcluded_pillow hζ hx hC).2 hd,
    isClosedCausalCurve_loop hζ, hasCCC_pillow hζ, not_isCausal_pillow hζ⟩

/-- **The « in other words » of l.1120–1125 is false for closed singular HS-surfaces**, positive
and connected ones included, all of whose points of `𝒮` are genuine singularities: excluding
space-like and light-like singularities of degree `≥ 4` (trivial holonomies `δᵏ`, `k ≥ 4`, too) and
Misner singularities does not make a singular HS-surface causal. -/
theorem not_forall_isCausal_of_not_isExcluded :
    ¬ ∀ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M),
      CompactSpace M → ConnectedSpace M → IsSingularHSSurface M A →
      A.sing.Nonempty → A.IsPositive → A.IsPositiveGlue →
      (∀ x ∈ A.sing, ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L)
        (Δ : C.DevData) (φ : OpenPartialHomeomorph M (BiSusp L)), x ∈ φ.source →
        A.IsIso Δ.suspStructure φ → ¬ IsExcluded C.linkType ∧ ¬ C.linkType.IsHighDegree ∧
          ¬ C.IsRegular) → A.IsCausal := by
  intro h
  refine not_isCausal_pillow one_pos (h (Pillow 1) inferInstance (pillow one_pos)
    (compactSpace_pillow one_pos) (connectedSpace_pillow 1) (isSingularHSSurface_pillow one_pos)
    ?_ (isPositive_pillow one_pos) (isPositiveGlue_pillow one_pos)
    fun x hx L _ C Δ φ hxφ hφ => ?_)
  · rw [pillow_sing_eq]; exact ⟨_, Or.inl rfl⟩
  · obtain ⟨h1, h2⟩ := not_isExcluded_of_isIso one_pos hx Δ hxφ hφ
    refine ⟨h1, h2, ?_⟩
    haveI := C.nonempty
    obtain ⟨b, k, rfl⟩ := exists_conePt_of_mem_sing one_pos hx
    rcases (hφ.1 _ hxφ).2 hx with h0 | h0
    · exact (linkType_of_isApexLink one_pos ⟨Δ, φ, hxφ, hφ, h0⟩).2.2
    · have hC := SingularHSStructure.isApexLink_antipode_of_south Δ hxφ hφ
        (BiSusp.eq_south_of_ht h0)
      obtain ⟨-, h3, -⟩ := linkType_of_isApexLink one_pos hC
      intro hreg
      have h4 := hreg.coneAngle_eq
      rw [GammaLinkCircle.coneAngle_antipode, h4] at h3
      linarith [Real.pi_pos]

/-- **The coordinates of the four points**: `±(1, 0, tanh (kζ/2))`. -/
theorem coe_conePtUp (b : Bool) (k : ℤ) : ((conePtUp ζ b k).val : 𝕄) =
    (bif b then (1 : ℝ) else -1) • mink3 1 0 (Real.tanh (k * (ζ / 2))) := by
  set a : ℝ := k * (ζ / 2) with ha
  have hch := Real.cosh_pos a
  have hB : (HS.boost (1 : Fin 2) a : 𝕄 ≃ₗ[ℝ] 𝕄) ((HS.pole 2 : HS 2) : 𝕄) =
      mink3 (Real.cosh a) 0 (Real.sinh a) := by
    have hp : ((HS.pole 2 : HS 2) : 𝕄) = mink3 1 0 0 :=
      mink3_ext rfl (by simp [HS.pole]) (by simp [HS.pole])
    rw [hp, boost_one_mink3]
    exact mink3_ext (by simp) (by simp) (by simp)
  have hn : ‖mink3 (Real.cosh a) 0 (Real.sinh a)‖ = Real.cosh a := by
    have h2 := norm_sq_snd_two (mink3 (Real.cosh a) 0 (Real.sinh a))
    simp only [mink3_snd_zero, mink3_snd_one] at h2
    rw [Prod.norm_def, mink3_fst, Real.norm_eq_abs, abs_of_pos hch]
    refine max_eq_left ?_
    refine abs_le_of_sq_le_sq' ?_ hch.le |>.2
    rw [h2]; nlinarith [Real.cosh_sq a]
  have hpt : ((HS.boost (1 : Fin 2) a • HS.pole 2 : HS 2) : 𝕄) = mink3 1 0 (Real.tanh a) := by
    rw [coe_hs_smul, hB, hn]
    refine mink3_ext ?_ ?_ ?_
    · simp [hch.ne']
    · simp
    · simp [Real.tanh_eq_sinh_div_cosh, div_eq_inv_mul]
  rw [conePtUp_val, ← ha]
  cases b
  · show ((HS.boost (1 : Fin 2) a • (-HS.pole 2) : HS 2) : 𝕄) = (-1 : ℝ) • _
    rw [hs_smul_neg, coe_neg_hs, hpt, neg_one_smul]
  · show ((HS.boost (1 : Fin 2) a • HS.pole 2 : HS 2) : 𝕄) = (1 : ℝ) • _
    rw [hpt, one_smul]

/-- **The instance `ζ = 1`**: the four singular points are the classes of `(1, 0, 0)`,
`(1, 0, tanh ½)`, `(−1, 0, 0)`, `(−1, 0, −tanh ½)`, pairwise distinct; the loop is
`r ↦ [(eʳ, 1, eʳ)]`, a closed causal curve with `loop 0 ≠ loop ½`; and `S` is a compact connected
positive singular HS-surface which is not causal. -/
theorem pillow_one_instance :
    ((conePtUp 1 true 0).val : 𝕄) = mink3 1 0 0 ∧
      ((conePtUp 1 true 1).val : 𝕄) = mink3 1 0 (Real.tanh (1 / 2)) ∧
      ((conePtUp 1 false 0).val : 𝕄) = mink3 (-1) 0 0 ∧
      ((conePtUp 1 false 1).val : 𝕄) = mink3 (-1) 0 (-Real.tanh (1 / 2)) ∧
      (pillow one_pos).sing =
        {conePt 1 true 0, conePt 1 true 1, conePt 1 false 0, conePt 1 false 1} ∧
      (pillow one_pos).sing.ncard = 4 ∧
      (∀ r, loop 1 r = cls (hsTorusLeafPt 1 (hsTorus_exp_ne_zero 1 r)) ∧
        ((hsTorusLeafPt 1 (hsTorus_exp_ne_zero 1 r)).val : 𝕄) =
          ‖mink3 (Real.exp (1 * r)) 1 (Real.exp (1 * r))‖⁻¹ •
            mink3 (Real.exp (1 * r)) 1 (Real.exp (1 * r))) ∧
      (pillow one_pos).IsClosedCausalCurve (loop 1) ∧ loop 1 0 ≠ loop 1 (1 / 2) ∧
      CompactSpace (Pillow 1) ∧ ConnectedSpace (Pillow 1) ∧
      IsSingularHSSurface (Pillow 1) (pillow one_pos) ∧ (pillow one_pos).IsPositiveGlue ∧
      ¬ (pillow one_pos).IsCausal := by
  refine ⟨?_, ?_, ?_, ?_, pillow_sing_eq _, ncard_pillow_sing _,
    fun r => ⟨rfl, coe_dsMisnerLeaf _⟩, isClosedCausalCurve_loop _, fun h => ?_,
    compactSpace_pillow one_pos, connectedSpace_pillow 1, isSingularHSSurface_pillow _,
    isPositiveGlue_pillow _, not_isCausal_pillow _⟩
  · rw [coe_conePtUp]; simp
  · rw [coe_conePtUp]; simp
  · rw [coe_conePtUp]; exact mink3_ext (by simp) (by simp) (by simp)
  · rw [coe_conePtUp]; exact mink3_ext (by simp) (by simp) (by simp)
  · have h1 := injOn_DI (hsTorusLoopI_mem 0) (hsTorusLoopI_mem (1 / 2)) h
    obtain ⟨n, hn⟩ := (orbitMk_hsTorusLeafPt_eq_iff _ _).1 h1
    rw [← Real.exp_add, Real.exp_eq_exp] at hn
    have h4 : 2 * n = 1 := by
      have : 2 * (n : ℝ) = 1 := by linarith
      exact_mod_cast this
    omega

end Assembly

end GX.TorusPillow
