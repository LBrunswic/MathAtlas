import GX.Lorentz.HypTriangleDouble
import GX.Lorentz.FuchsianCausality
import GX.BBS.HSIsotropic

/-!
# BBS § 7.1, a hyperbolic cone structure as a singular HS-structure: the swap `τ` identifies `G_n` with `SO₀(1,2)`, carries `S_n` onto `ℍ²₊ ∪ ℍ²₋ ⊂ HS²`, and a cone structure of record onto a singular HS-structure with no de Sitter point, every regular point future time-like

Target `T-bbs-hyp-cone-hs` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N50 § 2, N49 § 1; DEC-213, DEC-214, DEC-290). **No label is marked
here.** This is the regular half of T-bbs-big-bang-sphere, toward
`bbsrem:easy_construct_singular_hyperbolic` (`colI_v1.tex` l.2231–2233) and the reading of case (3)
of `bbsthm:thierry` (l.2187–2189); the cone points as apices of an elliptic suspension `𝔢(L)` are
T-bbs-hyp-cone-hs-apex. **0 `sorry`**, standard axioms only.

> There is no de Sitter region, and only one hyperbolic region, which is a singular hyperbolic
> sphere - if the time-like region is a future one, the singularity is called a Big Bang; if the
> time-like region is a past one, the singularity is a Big Crunch. (`colI_v1.tex` l.2187–2189)
>
> It is easy to construct singular hyperbolic spheres, \textit{i.e.} Big Bang or Big Crunch: take
> for example the double of a hyperbolic triangle. (`colI_v1.tex` l.2232–2233)

## Main declarations

* **(1) `G_n ≃* SO₀(1,2)`.** An element `g` of `G_n` keeps `t = ⟨·, n⟩`
  (`GX.hypGn_apply_snd_fst`); its restriction to `n^⊥` read through `snEmb` is the linear
  automorphism `GX.hypGnLin g` of `ℝ^{1,2}` (`GX.hypGnRestr`, injective), with
  `τ (hypGnLin g) τ = g` (`GX.kSwapConj_hypGnLin`); it lies in `SO₀(1,2)`
  (`GX.hypGnLin_mem_lorentz`: `minkQ` from `F₋₁`, `det = det g = 1`, orthochronous by `kGroup`'s
  time clause at `(1, 0, 0)` with `v = n`). Hence **`GX.hypGnOfLorentz_surjective`** and
  **`GX.lorentzOfHypGn : hypGn ≃* Causal.Flat.lorentz 2`**, the inverse of `hypGnOfLorentz`
  (`GX.coe_lorentzOfHypGn`: it is the restriction).
* **(2) The bridge** `GX.snToHS : HypSn → HS 2`, `(x₀, 0, y) ↦ [x₀, y]` (`GX.hypSnVec`,
  `rayNormalize`): continuous, injective, **an open embedding** (`GX.isOpenEmbedding_snToHS`,
  through the open partial homeomorphism `GX.snToHSOPH` with inverse `GX.hsToSn`,
  `σ ↦ snEmb (σ / √(−minkQ σ))`) **onto `ℍ²₊ ∪ ℍ²₋`** (`GX.range_snToHS`); `hypUpper` onto `ℍ²₊`
  (`GX.snToHS_image_hypUpper`), `hypLower` onto `ℍ²₋` (`GX.snToHS_image_hypLower`); **equivariant**,
  `snToHS (g • x) = lorentzOfHypGn g • snToHS x` (`GX.snToHS_smul`, `GX.snToHS_hypGnOfLorentz_smul`).
* **(3) The transport.** `GX.SingularChartStructure.toHS` (any singular `(G_n, S_n)`-structure:
  same singular set, charts followed by `snToHSOPH`), and `GX.UnorientedHypConeStructure.toHS`;
  **isomorphisms transfer both ways** (`GX.SingularChartStructure.isIso_toHS_iff`), so a cone chart
  is an HS-isomorphism onto the HS-structure of the model cone
  (`GX.UnorientedHypConeStructure.exists_isIso_toHS_cone`); every chart value is time-like
  (`GX.SingularChartStructure.toHS_apply_mem`), **no de Sitter region**
  (`GX.UnorientedHypConeStructure.regDeSitter_toHS`); **upper iff every chart value is in `ℍ²₊`**
  (`GX.UnorientedHypConeStructure.isUpper_iff_toHS`); for a structure of record every regular point
  is future time-like in every chart (`GX.HypConeStructure.toHS_apply_mem_hypPlus`,
  `GX.HypConeStructure.toHS_bigBang`).
* **(4) The double** `GX.HypTriangle.coneStructure_toHS`: on `t.HypDouble ≃ₜ 𝕊²`, singular set the
  three vertices, each an HS-cone point of angle `2α_i`, no de Sitter point, every chart value in
  `ℍ²₊`, the regular part an HS-surface. Instances: `GX.exists_bigBang_double_pi_div_four`
  (`α = (π/4, π/4, π/4)`), `GX.selfConeStructure_pi_toHS` (the model cone of angle `π`),
  `GX.hypPlaneLowerStructure_toHS` (charted on the lower sheet: every chart value in `ℍ²₋`, the Big
  Crunch side).

## Hypothesis checklist

| the paper / the target (N50 § 2) | here |
|---|---|
| « no de Sitter region » (l.2187) | ✓ `regDeSitter_toHS`, for every hyperbolic cone structure (unoriented included) |
| « only one hyperbolic region » (l.2188) | ⚠ in the reading « every regular point is in one hyperbolic piece, `ℍ²₊` for a structure of record, in every chart »; that the regular part is connected is not proved here (SCOPE (b)) |
| « singular hyperbolic sphere » (l.2188) | ✓ the double: `t.HypDouble ≃ₜ 𝕊²`, cone structure of record, three cone points (T-bbs-hyp-triangle-double) |
| « future one … Big Bang; past one … Big Crunch » (l.2188–2189) | ✓ upper (DEC-290) ↔ `ℍ²₊` (`isUpper_iff_toHS`); the lower plane lands in `ℍ²₋` |
| the bridge `S_n → HS²` (N50 § 2) | ✓ an equivariant open embedding onto `ℍ²₊ ∪ ℍ²₋` |
| `G_n ≅ SO₀(1,2)` (N50 § 2) | ✓ `lorentzOfHypGn`, a group isomorphism |

## SCOPE (disclosed)

* **(a) The cone points are not apices here.** `GX.IsSingularHSSurface` asks every singular point
  to be an apex of an elliptic suspension `𝔢(L)`; here a cone point is an HS-cone point of the model
  cone `(hypConeStructure α).toHS`, not yet identified with an `𝔢(L)` (T-bbs-hyp-cone-hs-apex).
  So the double is not shown to be an `IsSingularHSSurface`, and no row is marked.
* **(b) One region.** « Only one hyperbolic region » is read pointwise (every chart value in
  `ℍ²₊`); the connectedness of the regular part of the double (`𝕊²` minus three points) is not
  proved here.
* **(c) Definitional choice (DEC-213).** The HS-structure of a cone structure is defined as its
  charts followed by the bridge; the relation to the printed « singular hyperbolic sphere » is the
  isomorphism transfer `isIso_toHS_iff` and the equality of singular sets.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's
pin, through the strict imports `GX.Lorentz.HypTriangleDouble`, `GX.Lorentz.FuchsianCausality`,
`GX.BBS.HSIsotropic` (DEC-33).
-/

noncomputable section

open Set Filter Topology Real

namespace GX

/-! ## 1. `G_n ≃* SO₀(1,2)` -/

section Onto

/-- An element of `G_n` keeps the coordinate `t = ⟨·, n⟩` (it keeps `kPolar (−1)` and fixes `n`). -/
theorem hypGn_apply_snd_fst (g : hypGn) (p : KAmb 2) :
    ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) p).2.1 = p.2.1 := by
  have h := kPolar_map (g := ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2)) g.2.1.1 p
    adsNormalVec
  simp only [LinearEquiv.coe_coe] at h
  rw [show (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsNormalVec = adsNormalVec from g.2.2,
    kPolar_adsNormalVec, kPolar_adsNormalVec] at h
  exact h

/-- Every vector of `ℝ × ℝ^{1,2}` splits as `snEmb (x₀, y) + t n`. -/
theorem eq_snEmb_add_smul (p : KAmb 2) : p = snEmb (p.1, p.2.2) + p.2.1 • adsNormalVec := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [snEmb, adsNormalVec]

theorem snEmb_add (z w : Causal.Minkowski 2) : snEmb (z + w) = snEmb z + snEmb w := by
  refine Prod.ext rfl (Prod.ext ?_ rfl); simp [snEmb]

theorem snEmb_smul (c : ℝ) (z : Causal.Minkowski 2) : snEmb (c • z) = c • snEmb z := by
  refine Prod.ext rfl (Prod.ext ?_ rfl); simp [snEmb]

/-- **The restriction of `g ∈ G_n` to `n^⊥ = {t = 0}`**, read through `snEmb`:
`z ↦ (x₀, y)` of `g (snEmb z)`. -/
def hypGnRestr (g : hypGn) : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2 where
  toFun z := (((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (snEmb z)).1,
    ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (snEmb z)).2.2)
  map_add' z w := by
    rw [snEmb_add, map_add]; rfl
  map_smul' c z := by
    rw [snEmb_smul, map_smul]; rfl

theorem snEmb_hypGnRestr (g : hypGn) (z : Causal.Minkowski 2) :
    snEmb (hypGnRestr g z) = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (snEmb z) := by
  have h := hypGn_apply_snd_fst g (snEmb z)
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  rw [h]; rfl

theorem hypGnRestr_injective (g : hypGn) : Function.Injective (hypGnRestr g) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have h := snEmb_hypGnRestr g z
  rw [hz] at h
  have h0 : snEmb 0 = 0 := by rw [← zero_smul ℝ (0 : Causal.Minkowski 2), snEmb_smul, zero_smul]
  rw [h0, eq_comm, LinearEquiv.map_eq_zero_iff] at h
  exact Prod.ext (by simpa [snEmb] using congrArg Prod.fst h)
    (by simpa [snEmb] using congrArg (fun q : KAmb 2 => q.2.2) h)

/-- The restriction as a linear automorphism of `ℝ^{1,2}` (injective, finite dimension). -/
def hypGnLin (g : hypGn) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2 :=
  LinearEquiv.ofInjectiveEndo (hypGnRestr g) (hypGnRestr_injective g)

theorem hypGnLin_apply (g : hypGn) (z : Causal.Minkowski 2) : hypGnLin g z = hypGnRestr g z := rfl

theorem kForm_snEmb (z : Causal.Minkowski 2) : kForm (-1) (snEmb z) = -Causal.Flat.minkQ z := by
  simp only [kForm, snEmb, Causal.Flat.minkQ]; simp; ring

/-- `τ (restriction of g) τ = g`. -/
theorem kSwapConj_hypGnLin (g : hypGn) :
    kSwapConj (hypGnLin g) = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) := by
  refine LinearEquiv.ext fun p => ?_
  have hs := snEmb_hypGnRestr g (p.1, p.2.2)
  conv_rhs => rw [eq_snEmb_add_smul p, map_add, map_smul,
    show (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsNormalVec = adsNormalVec from g.2.2, ← hs]
  rw [kSwapConj_apply, hypGnLin_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [snEmb, adsNormalVec]

/-- **The restriction lies in `SO₀(1,2)`**: it keeps `minkQ` (`F₋₁ = −minkQ` on `n^⊥`), has
determinant `det g = 1`, and is orthochronous: by `kGroup`'s time clause at `p = (1, 0, 0)` with
`v = n` (`kTime p n = x₀`), the image of `e_t` is future, hence so is the image of every future
causal vector. -/
theorem hypGnLin_mem_lorentz (g : hypGn) : hypGnLin g ∈ Causal.Flat.lorentz 2 := by
  have hg := g.2.1
  have hQ : ∀ z, Causal.Flat.minkQ (hypGnLin g z) = Causal.Flat.minkQ z := fun z => by
    have h1 := hg.1 (snEmb z)
    rw [← snEmb_hypGnRestr, kForm_snEmb, kForm_snEmb] at h1
    rw [hypGnLin_apply]; linarith
  refine ⟨hQ, fun v hv => ?_, ?_⟩
  · -- the image of `e_t` is future time-like
    set et : Causal.Minkowski 2 := (1, 0)
    have hp : snEmb et ∈ kModel (-1) 2 := by
      show kForm (-1) (snEmb et) = 1
      rw [kForm_snEmb]; simp [et, Causal.Flat.minkQ]
    have hv0 : kPolar (-1) (snEmb et) adsNormalVec = 0 := by
      rw [kPolar_adsNormalVec]; rfl
    have hf : IsKFuture (-1) (snEmb et) adsNormalVec := by
      refine ⟨?_, ?_⟩
      · simp [kMetric, adsNormalVec, Causal.Flat.minkQ]
      · simp [kTime, snEmb, adsNormalVec, et]
    have h := (hg.2.2.2 _ hp _ hv0 hf).2
    rw [show (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsNormalVec = adsNormalVec from g.2.2] at h
    have ht : 0 ≤ (hypGnLin g et).1 := by
      simp only [kTime, if_pos (show (-1 : ℝ) ≤ 0 by norm_num), adsNormalVec] at h
      rw [hypGnLin_apply]
      show 0 ≤ ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (snEmb et)).1
      simpa using h
    have hQe : Causal.Flat.minkQ (hypGnLin g et) = -1 := by
      rw [hQ]; simp [et, Causal.Flat.minkQ]
    have hft : Causal.Flat.IsFutureTimelike (hypGnLin g et) := by
      refine ⟨lt_of_le_of_ne ht fun h0 => ?_, by rw [hQe]; norm_num⟩
      have := Causal.Flat.minkQ_nonneg_of_fst_eq_zero h0.symm
      rw [hQe] at this; norm_num at this
    by_cases hv0' : v = 0
    · rw [hv0', map_zero]; exact ⟨le_rfl, by simp [Causal.Flat.minkQ]⟩
    refine ⟨?_, by rw [hQ]; exact hv.2⟩
    by_contra hneg
    rw [not_le] at hneg
    have hB := Causal.Flat.minkB_map_of_minkQ
      (A := ((hypGnLin g : Causal.Minkowski 2 ≃ₗ[ℝ] _) : Causal.Minkowski 2 →ₗ[ℝ] _)) hQ et v
    simp only [LinearEquiv.coe_coe] at hB
    have hw : Causal.Flat.IsFutureCausal (-(hypGnLin g v)) :=
      ⟨by simp; linarith, by rw [Causal.Flat.minkQ_neg, hQ]; exact hv.2⟩
    have hw0 : -(hypGnLin g v) ≠ 0 := by
      rw [neg_ne_zero, ne_eq, LinearEquiv.map_eq_zero_iff]; exact hv0'
    have h2 := Causal.Flat.minkB_neg_of_isFutureTimelike hft hw hw0
    rw [Causal.Flat.minkB_neg_right, hB] at h2
    have h3 : Causal.Flat.minkB et v = -v.1 := by simp [Causal.Flat.minkB, et]
    rw [h3] at h2
    linarith [hv.1]
  · have e : ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2) =
        ((kSwap 2 : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2) ∘ₗ
          (kLin (hypGnLin g) : KAmb 2 →ₗ[ℝ] KAmb 2) ∘ₗ
            ((kSwap 2).symm : KAmb 2 →ₗ[ℝ] KAmb 2) := by
      rw [← kSwapConj_hypGnLin g]; exact LinearMap.ext fun _ => rfl
    have hd := hg.2.2.1
    rw [e, LinearMap.det_conj, det_kLin] at hd
    exact hd

/-- **`hypGnOfLorentz` is onto**: every element of `G_n` is `τ A τ` for `A ∈ SO₀(1,2)`. -/
theorem hypGnOfLorentz_surjective : Function.Surjective hypGnOfLorentz := fun g =>
  ⟨⟨hypGnLin g, hypGnLin_mem_lorentz g⟩, Subtype.ext (kSwapConj_hypGnLin g)⟩

theorem hypGnOfLorentz_bijective : Function.Bijective hypGnOfLorentz :=
  ⟨hypGnOfLorentz_injective, hypGnOfLorentz_surjective⟩

/-- **`G_n ≃* SO₀(1,2)`**, the inverse of `hypGnOfLorentz`. -/
def lorentzOfHypGn : hypGn ≃* Causal.Flat.lorentz 2 :=
  (MulEquiv.ofBijective hypGnOfLorentz hypGnOfLorentz_bijective).symm

theorem hypGnOfLorentz_lorentzOfHypGn (g : hypGn) : hypGnOfLorentz (lorentzOfHypGn g) = g :=
  (MulEquiv.ofBijective hypGnOfLorentz hypGnOfLorentz_bijective).apply_symm_apply g

theorem lorentzOfHypGn_hypGnOfLorentz (A : Causal.Flat.lorentz 2) :
    lorentzOfHypGn (hypGnOfLorentz A) = A :=
  (MulEquiv.ofBijective hypGnOfLorentz hypGnOfLorentz_bijective).symm_apply_apply A

/-- `lorentzOfHypGn g` is the restriction of `g` to `n^⊥`. -/
theorem coe_lorentzOfHypGn (g : hypGn) :
    ((lorentzOfHypGn g : Causal.Flat.lorentz 2) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) =
      hypGnLin g := by
  have h : hypGnOfLorentz ⟨hypGnLin g, hypGnLin_mem_lorentz g⟩ = g :=
    Subtype.ext (kSwapConj_hypGnLin g)
  have h2 := congrArg
    (fun A : Causal.Flat.lorentz 2 => (A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2))
    (lorentzOfHypGn_hypGnOfLorentz ⟨hypGnLin g, hypGnLin_mem_lorentz g⟩)
  rw [h] at h2
  exact h2

end Onto

/-! ## 2. `S_n → HS²`, an equivariant open embedding onto `ℍ²₊ ∪ ℍ²₋` -/

section Bridge

/-- The vector `(x₀, y)` of `ℝ^{1,2}` of a point `(x₀, 0, y)` of `S_n` (`τ` then forgetting `t`). -/
def hypSnVec (x : HypSn) : Causal.Minkowski 2 := ((x : KAmb 2).1, (x : KAmb 2).2.2)

theorem snEmb_hypSnVec (x : HypSn) : snEmb (hypSnVec x) = (x : KAmb 2) := by
  have h := (mem_hypSnSet_iff.1 x.2).1
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact h.symm

theorem minkQ_hypSnVec (x : HypSn) : Causal.Flat.minkQ (hypSnVec x) = -1 := by
  have h := (mem_hypSnSet_iff.1 x.2).2
  simp only [hypSnVec, Causal.Flat.minkQ]; linarith

theorem hypSnVec_ne_zero (x : HypSn) : hypSnVec x ≠ 0 := fun h => by
  have := minkQ_hypSnVec x
  rw [h] at this; simp [Causal.Flat.minkQ] at this

theorem hypSnVec_injective : Function.Injective hypSnVec := fun x y h => by
  apply Subtype.ext
  rw [← snEmb_hypSnVec x, ← snEmb_hypSnVec y, h]

theorem continuous_hypSnVec : Continuous hypSnVec :=
  ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_snd).comp continuous_subtype_val))

/-- `G_n` acts on `hypSnVec` through `lorentzOfHypGn`. -/
theorem hypSnVec_smul (g : hypGn) (x : HypSn) :
    hypSnVec (g • x) =
      ((lorentzOfHypGn g : Causal.Flat.lorentz 2) : Causal.Minkowski 2 ≃ₗ[ℝ] _) (hypSnVec x) := by
  rw [coe_lorentzOfHypGn, hypGnLin_apply]
  show _ = (((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (snEmb (hypSnVec x))).1,
    ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (snEmb (hypSnVec x))).2.2)
  rw [snEmb_hypSnVec]; rfl

/-- **The bridge** `S_n → HS²`, `x = (x₀, 0, y) ↦ [x₀, y]`. -/
def snToHS (x : HypSn) : HS 2 := rayNormalize (HS.pole 2) (hypSnVec x)

theorem coe_snToHS (x : HypSn) :
    ((snToHS x : HS 2) : Causal.Minkowski 2) = ‖hypSnVec x‖⁻¹ • hypSnVec x :=
  coe_rayNormalize _ (hypSnVec_ne_zero x)

theorem continuous_snToHS : Continuous snToHS :=
  continuous_iff_continuousAt.2 fun x =>
    (continuousAt_rayNormalize _ (hypSnVec_ne_zero x)).comp continuous_hypSnVec.continuousAt

theorem minkQ_snToHS_neg (x : HypSn) : Causal.Flat.minkQ ((snToHS x : HS 2) : Causal.Minkowski 2) < 0 := by
  have h := pow_pos (inv_pos.2 (norm_pos_iff.2 (hypSnVec_ne_zero x))) 2
  rw [coe_snToHS, Causal.Flat.minkQ_smul, minkQ_hypSnVec]
  linarith

/-- The normalisation `v ↦ v / √(−minkQ v)` of a time-like vector onto the hyperboloid. -/
def hypNormVec (v : Causal.Minkowski 2) : Causal.Minkowski 2 :=
  (√(-Causal.Flat.minkQ v))⁻¹ • v

theorem minkQ_hypNormVec {v : Causal.Minkowski 2} (hv : Causal.Flat.minkQ v < 0) :
    Causal.Flat.minkQ (hypNormVec v) = -1 := by
  have hp : 0 < -Causal.Flat.minkQ v := by linarith
  rw [hypNormVec, Causal.Flat.minkQ_smul, inv_pow, Real.sq_sqrt hp.le]
  field_simp
  rw [div_self hv.ne]

theorem hypNormVec_smul {v : Causal.Minkowski 2} {c : ℝ} (hc : 0 < c) :
    hypNormVec (c • v) = hypNormVec v := by
  rw [hypNormVec, hypNormVec, Causal.Flat.minkQ_smul, smul_smul, show -(c ^ 2 * Causal.Flat.minkQ v)
    = c ^ 2 * -Causal.Flat.minkQ v by ring, Real.sqrt_mul (pow_pos hc 2).le, Real.sqrt_sq hc.le]
  by_cases hs : √(-Causal.Flat.minkQ v) = 0
  · simp [hs]
  · congr 1; field_simp

theorem hypNormVec_of_minkQ {v : Causal.Minkowski 2} (hv : Causal.Flat.minkQ v = -1) :
    hypNormVec v = v := by
  simp [hypNormVec, hv]

/-- The time-like rays of `HS²`: `minkQ < 0`, i.e. `ℍ²₊ ∪ ℍ²₋`. -/
def hsTimelike : Set (HS 2) := {σ | Causal.Flat.minkQ ((σ : HS 2) : Causal.Minkowski 2) < 0}

theorem isOpen_hsTimelike : IsOpen hsTimelike :=
  isOpen_lt (Causal.Flat.continuous_minkQ.comp continuous_subtype_val) continuous_const

theorem hsTimelike_eq : hsTimelike = HS.piece 2 .hypPlus ∪ HS.piece 2 .hypMinus := by
  ext σ
  simp only [hsTimelike, mem_setOf_eq, mem_union]
  constructor
  · intro h
    rcases Causal.Flat.isFutureTimelike_or_neg h with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
  · rintro (h | h)
    · exact h.2
    · have := h.2; rwa [Causal.Flat.minkQ_neg] at this

theorem minkQ_et : Causal.Flat.minkQ ((1, 0) : Causal.Minkowski 2) = -1 := by
  simp [Causal.Flat.minkQ]

open Classical in
/-- The inverse of the bridge on the time-like rays: `σ ↦ snEmb (σ / √(−minkQ σ))` (the point
`(1, 0, 0)` off them). -/
def hsToSn (σ : HS 2) : HypSn :=
  if h : Causal.Flat.minkQ ((σ : HS 2) : Causal.Minkowski 2) < 0 then
    hypSnPt (hypNormVec σ) (minkQ_hypNormVec h)
  else hypSnPt (1, 0) minkQ_et

theorem coe_hsToSn {σ : HS 2} (h : σ ∈ hsTimelike) :
    ((hsToSn σ : HypSn) : KAmb 2) = snEmb (hypNormVec σ) := by
  rw [hsToSn, dif_pos (show Causal.Flat.minkQ ((σ : HS 2) : Causal.Minkowski 2) < 0 from h)]; rfl

theorem continuousOn_hsToSn : ContinuousOn hsToSn hsTimelike := by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  have hc : ContinuousOn (fun σ : HS 2 => snEmb (hypNormVec σ)) hsTimelike := by
    have hsnEmb : Continuous snEmb :=
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    refine hsnEmb.comp_continuousOn ?_
    refine ContinuousOn.smul ?_ continuous_subtype_val.continuousOn
    refine ContinuousOn.inv₀ ?_ fun σ hσ => ?_
    · exact (Causal.Flat.continuous_minkQ.comp continuous_subtype_val).neg.sqrt.continuousOn
    · have : (0 : ℝ) < -Causal.Flat.minkQ ((σ : HS 2) : Causal.Minkowski 2) := by
        have := (hσ : σ ∈ hsTimelike); simp only [hsTimelike, mem_setOf_eq] at this; linarith
      exact (Real.sqrt_pos.2 this).ne'
  exact hc.congr fun σ hσ => coe_hsToSn hσ

theorem snToHS_mem_hsTimelike (x : HypSn) : snToHS x ∈ hsTimelike := minkQ_snToHS_neg x

theorem hsToSn_snToHS (x : HypSn) : hsToSn (snToHS x) = x := by
  apply Subtype.ext
  rw [coe_hsToSn (snToHS_mem_hsTimelike x), coe_snToHS,
    hypNormVec_smul (inv_pos.2 (norm_pos_iff.2 (hypSnVec_ne_zero x))),
    hypNormVec_of_minkQ (minkQ_hypSnVec x), snEmb_hypSnVec]

theorem snToHS_hsToSn {σ : HS 2} (h : σ ∈ hsTimelike) : snToHS (hsToSn σ) = σ := by
  have hv : hypSnVec (hsToSn σ) = hypNormVec σ := by
    rw [hypSnVec, coe_hsToSn h]; rfl
  have hσ0 : (0 : ℝ) < -Causal.Flat.minkQ ((σ : HS 2) : Causal.Minkowski 2) := by
    have := (h : σ ∈ hsTimelike); simp only [hsTimelike, mem_setOf_eq] at this; linarith
  rw [snToHS, hv, hypNormVec, rayNormalize_smul_of_pos _ (raySphere_ne_zero σ)
    (inv_pos.2 (Real.sqrt_pos.2 hσ0)), rayNormalize_raySphere]

/-- **The bridge as an open partial homeomorphism** `S_n ⇀ HS²`: source all of `S_n`, target the
time-like rays `ℍ²₊ ∪ ℍ²₋`. -/
def snToHSOPH : OpenPartialHomeomorph HypSn (HS 2) where
  toFun := snToHS
  invFun := hsToSn
  source := univ
  target := hsTimelike
  map_source' x _ := snToHS_mem_hsTimelike x
  map_target' _ _ := mem_univ _
  left_inv' x _ := hsToSn_snToHS x
  right_inv' _ h := snToHS_hsToSn h
  open_source := isOpen_univ
  open_target := isOpen_hsTimelike
  continuousOn_toFun := continuous_snToHS.continuousOn
  continuousOn_invFun := continuousOn_hsToSn

theorem snToHSOPH_apply (x : HypSn) : snToHSOPH x = snToHS x := rfl

theorem snToHSOPH_source : snToHSOPH.source = univ := rfl

theorem snToHSOPH_target : snToHSOPH.target = HS.piece 2 .hypPlus ∪ HS.piece 2 .hypMinus :=
  hsTimelike_eq

/-- **`S_n → HS²` is an open embedding.** -/
theorem isOpenEmbedding_snToHS : IsOpenEmbedding snToHS :=
  snToHSOPH.to_isOpenEmbedding rfl

theorem snToHS_injective : Function.Injective snToHS := isOpenEmbedding_snToHS.injective

/-- **Its range is `ℍ²₊ ∪ ℍ²₋`.** -/
theorem range_snToHS : range snToHS = HS.piece 2 .hypPlus ∪ HS.piece 2 .hypMinus := by
  rw [← snToHSOPH_target, ← snToHSOPH.image_source_eq_target, snToHSOPH_source, image_univ]; rfl

/-- The upper sheet goes to `ℍ²₊` and only it. -/
theorem snToHS_mem_hypPlus_iff (x : HypSn) : snToHS x ∈ HS.piece 2 .hypPlus ↔ x ∈ hypUpper := by
  rw [snToHS, rayNormalize_mem_hypPlus_iff _ (hypSnVec_ne_zero x)]
  constructor
  · intro h; exact h.1
  · intro h; exact ⟨h, by rw [minkQ_hypSnVec]; norm_num⟩

/-- The lower sheet goes to `ℍ²₋` and only it. -/
theorem snToHS_mem_hypMinus_iff (x : HypSn) : snToHS x ∈ HS.piece 2 .hypMinus ↔ x ∈ hypLower := by
  rw [snToHS, rayNormalize_mem_hypMinus_iff _ (hypSnVec_ne_zero x)]
  constructor
  · intro h; have := h.1; simp only [Prod.fst_neg, Left.neg_pos_iff] at this; exact this
  · intro h
    exact ⟨by simp only [Prod.fst_neg, Left.neg_pos_iff]; exact h,
      by rw [Causal.Flat.minkQ_neg, minkQ_hypSnVec]; norm_num⟩

/-- **`hypUpper` onto `ℍ²₊`.** -/
theorem snToHS_image_hypUpper : snToHS '' hypUpper = HS.piece 2 .hypPlus := by
  ext σ
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (snToHS_mem_hypPlus_iff x).2 hx
  · intro h
    have h' : σ ∈ range snToHS := by rw [range_snToHS]; exact Or.inl h
    obtain ⟨x, rfl⟩ := h'
    exact ⟨x, (snToHS_mem_hypPlus_iff x).1 h, rfl⟩

/-- **`hypLower` onto `ℍ²₋`.** -/
theorem snToHS_image_hypLower : snToHS '' hypLower = HS.piece 2 .hypMinus := by
  ext σ
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (snToHS_mem_hypMinus_iff x).2 hx
  · intro h
    have h' : σ ∈ range snToHS := by rw [range_snToHS]; exact Or.inr h
    obtain ⟨x, rfl⟩ := h'
    exact ⟨x, (snToHS_mem_hypMinus_iff x).1 h, rfl⟩

/-- A ray of `HS²` through `A v` is `A` applied to the ray through `v`. -/
theorem rayNormalize_lorentz_smul (B : Causal.Flat.lorentz 2) {v : Causal.Minkowski 2} (hv : v ≠ 0)
    (σ₀ : HS 2) :
    rayNormalize σ₀ ((B : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) v) =
      B • rayNormalize σ₀ v := by
  have hBv : (B : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) v ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff _).2 hv
  symm
  rw [hs_smul_def, linRaySmul_eq_iff]
  refine ⟨‖v‖⁻¹ * ‖(B : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) v‖,
    mul_pos (inv_pos.2 (norm_pos_iff.2 hv)) (norm_pos_iff.2 hBv), ?_⟩
  rw [coe_rayNormalize _ hv, coe_rayNormalize _ hBv, map_smul, smul_smul, mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hBv), mul_one]

/-- **Equivariance**: `snToHS (g • x) = lorentzOfHypGn g • snToHS x`. -/
theorem snToHS_smul (g : hypGn) (x : HypSn) :
    snToHS (g • x) = lorentzOfHypGn g • snToHS x := by
  rw [snToHS, hypSnVec_smul, rayNormalize_lorentz_smul _ (hypSnVec_ne_zero x)]; rfl

/-- The same, read from `SO₀(1,2)`: `snToHS (τ A τ • x) = A • snToHS x`. -/
theorem snToHS_hypGnOfLorentz_smul (A : Causal.Flat.lorentz 2) (x : HypSn) :
    snToHS (hypGnOfLorentz A • x) = A • snToHS x := by
  rw [snToHS_smul, lorentzOfHypGn_hypGnOfLorentz]

end Bridge

/-! ## 3. A singular `(G_n, S_n)`-structure as a singular HS-structure -/

section ToHS

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

theorem trans_snToHSOPH_source (e : OpenPartialHomeomorph S HypSn) :
    (e.trans snToHSOPH).source = e.source := by
  rw [OpenPartialHomeomorph.trans_source, snToHSOPH_source, preimage_univ, inter_univ]

theorem trans_snToHSOPH_apply (e : OpenPartialHomeomorph S HypSn) (x : S) :
    (e.trans snToHSOPH) x = snToHS (e x) := rfl

/-- The chart change of two charts read through the bridge: `e' = g • e` near `x` gives
`F ∘ e' = lorentzOfHypGn g • F ∘ e`. -/
theorem eventually_snToHS_smul {e e' : OpenPartialHomeomorph S HypSn} {g : hypGn} {x : S}
    (h : ∀ᶠ z in 𝓝 x, e' z = g • e z) :
    ∀ᶠ z in 𝓝 x, (e'.trans snToHSOPH) z = lorentzOfHypGn g • (e.trans snToHSOPH) z := by
  filter_upwards [h] with z hz
  rw [trans_snToHSOPH_apply, trans_snToHSOPH_apply, hz, snToHS_smul]

/-- Conversely, `F ∘ e' = A • F ∘ e` near `x` gives `e' = τ A τ • e` (`F` is injective). -/
theorem eventually_smul_of_snToHS {e e' : OpenPartialHomeomorph S HypSn}
    {A : Causal.Flat.lorentz 2} {x : S}
    (h : ∀ᶠ z in 𝓝 x, (e'.trans snToHSOPH) z = A • (e.trans snToHSOPH) z) :
    ∀ᶠ z in 𝓝 x, e' z = hypGnOfLorentz A • e z := by
  filter_upwards [h] with z hz
  apply snToHS_injective
  rw [snToHS_hypGnOfLorentz_smul]
  exact hz

namespace SingularChartStructure

/-- **The singular HS-structure of a singular `(G_n, S_n)`-structure**: the same singular set, the
charts followed by the bridge `snToHS : S_n → HS²`; its chart changes are those of `A` carried by
`lorentzOfHypGn`. -/
def toHS (A : SingularChartStructure hypGn HypSn S) : SingularHSStructure S where
  sing := A.sing
  atlas := (fun e => e.trans snToHSOPH) '' A.atlas
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    refine symm_trans_mem_gxGroupoid fun x hx => ?_
    rw [trans_snToHSOPH_source, trans_snToHSOPH_source] at hx
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hx.1 hx.2
    exact ⟨lorentzOfHypGn g, eventually_snToHS_smul hg⟩
  support_eq := by
    rw [← A.support_eq]
    ext x
    simp only [mem_support, mem_image, exists_exists_and_eq_and, trans_snToHSOPH_source]

variable (A : SingularChartStructure hypGn HypSn S) (B : SingularChartStructure hypGn HypSn T)

theorem toHS_sing : A.toHS.sing = A.sing := rfl

theorem mem_toHS_atlas {e : OpenPartialHomeomorph S (HS 2)} :
    e ∈ A.toHS.atlas ↔ ∃ e₀ ∈ A.atlas, e = e₀.trans snToHSOPH := by
  simp only [toHS, mem_image, eq_comm]

/-- Every chart value of `A.toHS` is a time-like ray: `A.toHS` has no de Sitter point and no
light-like point. -/
theorem toHS_apply_mem {e : OpenPartialHomeomorph S (HS 2)} (he : e ∈ A.toHS.atlas) {x : S}
    (hx : x ∈ e.source) : e x ∈ HS.piece 2 .hypPlus ∪ HS.piece 2 .hypMinus := by
  obtain ⟨e₀, -, rfl⟩ := (A.mem_toHS_atlas).1 he
  rw [← range_snToHS]
  exact mem_range_self _

/-- **No de Sitter region.** -/
theorem regDeSitter_toHS : A.toHS.regDeSitter = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨e, he, hx, hd⟩ => ?_
  rcases A.toHS_apply_mem he hx with h | h
  · exact Set.disjoint_left.1 (HS.pairwise_disjoint_piece (by decide)) h hd
  · exact Set.disjoint_left.1 (HS.pairwise_disjoint_piece (by decide)) h hd

/-- **Isomorphisms transfer, both ways**: `φ` is an isomorphism of singular `(G_n, S_n)`-structures
iff it is an HS-isomorphism of their HS-structures. -/
theorem isIso_toHS_iff (φ : OpenPartialHomeomorph S T) : A.toHS.IsIso B.toHS φ ↔ A.IsIso B φ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx hxs e he hxe e' he' hxe' => ?_⟩
    obtain ⟨A', hA'⟩ := h2 x hx hxs _ ⟨e, he, rfl⟩ (by rwa [trans_snToHSOPH_source]) _
      ⟨e', he', rfl⟩ (by rwa [trans_snToHSOPH_source])
    refine ⟨hypGnOfLorentz A', ?_⟩
    filter_upwards [hA'] with z hz
    apply snToHS_injective
    rw [snToHS_hypGnOfLorentz_smul]
    exact hz
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx hxs e he hxe e' he' hxe' => ?_⟩
    obtain ⟨e₀, he₀, rfl⟩ := (A.mem_toHS_atlas).1 he
    obtain ⟨e₀', he₀', rfl⟩ := (B.mem_toHS_atlas).1 he'
    rw [trans_snToHSOPH_source] at hxe hxe'
    obtain ⟨g, hg⟩ := h2 x hx hxs e₀ he₀ hxe e₀' he₀' hxe'
    refine ⟨lorentzOfHypGn g, ?_⟩
    filter_upwards [hg] with z hz
    rw [trans_snToHSOPH_apply, trans_snToHSOPH_apply, hz, snToHS_smul]

end SingularChartStructure

namespace UnorientedHypConeStructure

variable (A : UnorientedHypConeStructure S)

/-- **A hyperbolic cone structure as a singular HS-structure** (`bbsthm:thierry` (3) read through
the bridge): same singular set, charts followed by `snToHS`. -/
def toHS : SingularHSStructure S := A.toSingularChartStructure.toHS

theorem toHS_sing : A.toHS.sing = A.sing := rfl

/-- **No de Sitter region**, already on the unoriented layer. -/
theorem regDeSitter_toHS : A.toHS.regDeSitter = ∅ := A.toSingularChartStructure.regDeSitter_toHS

/-- **The cone points are HS-cone points**: a cone chart `φ` of a cone point (an isomorphism onto
the model cone `HypPlaneCone α`) is an HS-isomorphism onto the HS-structure of the model cone,
apex to apex. -/
theorem exists_isIso_toHS_cone {p : S} (hp : p ∈ A.sing) :
    ∃ (α : ℝ) (_ : Fact (0 < α)) (φ : OpenPartialHomeomorph S (HypPlaneCone α)),
      p ∈ φ.source ∧ φ p = HypPlaneCone.apex ∧ A.toHS.IsIso (hypConeStructure α).toHS φ := by
  obtain ⟨α, hα, φ, h1, h2, h3⟩ := A.cone p hp
  exact ⟨α, hα, φ, h1, h2, (SingularChartStructure.isIso_toHS_iff _ _ φ).2 h3⟩

/-- **Upper iff every chart value is a future time-like ray** (`ℍ²₊`). -/
theorem isUpper_iff_toHS :
    A.IsUpper ↔ ∀ e ∈ A.toHS.atlas, ∀ x ∈ e.source, e x ∈ HS.piece 2 .hypPlus := by
  constructor
  · intro h e he x hx
    obtain ⟨e₀, he₀, rfl⟩ := (A.toSingularChartStructure.mem_toHS_atlas).1 he
    rw [trans_snToHSOPH_source] at hx
    rw [trans_snToHSOPH_apply, snToHS_mem_hypPlus_iff]
    exact h e₀ he₀ x hx
  · intro h e he x hx
    have := h _ ⟨e, he, rfl⟩ x (by rwa [trans_snToHSOPH_source])
    rwa [trans_snToHSOPH_apply, snToHS_mem_hypPlus_iff] at this

end UnorientedHypConeStructure

namespace HypConeStructure

variable (A : HypConeStructure S)

/-- **Every regular point is future time-like in every chart** (a structure of record, DEC-290):
the one hyperbolic region of `A.toHS` is the future one, `ℍ²₊` (the Big Bang reading). -/
theorem toHS_apply_mem_hypPlus {e : OpenPartialHomeomorph S (HS 2)}
    (he : e ∈ A.toHS.atlas) {x : S} (hx : x ∈ e.source) : e x ∈ HS.piece 2 .hypPlus :=
  (A.toUnorientedHypConeStructure.isUpper_iff_toHS).1 A.upper e he x hx

/-- **A structure of record has no de Sitter point, no past time-like point and no light-like
point**: in every chart of `A.toHS`, every regular point is in `ℍ²₊`. -/
theorem toHS_bigBang :
    A.toHS.regDeSitter = ∅ ∧
      ∀ e ∈ A.toHS.atlas, ∀ x ∈ e.source, e x ∈ HS.piece 2 .hypPlus ∧
        e x ∉ HS.piece 2 .hypMinus ∧ e x ∉ HS.piece 2 .deSitter ∧
          e x ∉ HS.piece 2 .bdPlus ∧ e x ∉ HS.piece 2 .bdMinus := by
  refine ⟨A.toUnorientedHypConeStructure.regDeSitter_toHS, fun e he x hx => ?_⟩
  have h := A.toHS_apply_mem_hypPlus he hx
  refine ⟨h, ?_, ?_, ?_, ?_⟩ <;> intro h' <;>
    exact Set.disjoint_left.1 (HS.pairwise_disjoint_piece (by decide)) h h'

end HypConeStructure

end ToHS

/-! ## 4. The double of a hyperbolic triangle: a Big Bang sphere; the instances -/

section Instances

namespace HypTriangle

variable (t : HypTriangle)

/-- **The double of a hyperbolic triangle as a singular HS-structure** (`colI_v1.tex`
l.2187–2189 and l.2232, the regular half): on `t.HypDouble ≃ₜ 𝕊²`, the singular set is the three
vertices, each vertex `v_i` is an HS-cone point of the model cone of angle `2α_i`, there is no de
Sitter point, every regular point is a future time-like ray in every chart, and the regular part
is an HS-surface. -/
theorem coneStructure_toHS :
    Nonempty (t.HypDouble ≃ₜ Sph2) ∧ t.coneStructure.toHS.sing = range t.vertex ∧
      (∀ i, t.vertex i ∈ (t.Φ i).symm.source ∧ (t.Φ i).symm (t.vertex i) = HypPlaneCone.apex ∧
        t.coneStructure.toHS.IsIso (hypConeStructure (2 * t.α i)).toHS (t.Φ i).symm) ∧
      t.coneStructure.toHS.regDeSitter = ∅ ∧
      (∀ e ∈ t.coneStructure.toHS.atlas, ∀ x ∈ e.source, e x ∈ HS.piece 2 .hypPlus) ∧
      (letI := t.coneStructure.toHS.regChartedSpace
       IsHSSurface t.coneStructure.toHS.regOpens) :=
  ⟨⟨t.homeoSph2⟩, t.coneStructure_sing, fun i => ⟨(t.isConePoint_vertex i).1,
    (t.isConePoint_vertex i).2.1,
    (SingularChartStructure.isIso_toHS_iff _ _ _).2 (t.isConePoint_vertex i).2.2⟩,
    t.coneStructure.toUnorientedHypConeStructure.regDeSitter_toHS,
    fun _ he _ hx => t.coneStructure.toHS_apply_mem_hypPlus he hx,
    t.coneStructure.toHS.isHSSurface_reg⟩

end HypTriangle

/-- **The instance `α = (π/4, π/4, π/4)`**: a singular HS-structure on a space homeomorphic to
`𝕊²`, singular at three distinct points, each an HS-cone point of angle `π/2`, with no de Sitter
point, every regular point future time-like, the regular part an HS-surface: a Big Bang sphere
(regular half; the cone points as apices of `𝔢(L)` are T-bbs-hyp-cone-hs-apex). -/
theorem exists_bigBang_double_pi_div_four :
    ∃ t : HypTriangle, t.α = (fun _ => π / 4) ∧
      Nonempty (t.HypDouble ≃ₜ Sph2) ∧ Function.Injective t.vertex ∧
      t.coneStructure.toHS.sing = range t.vertex ∧
      (∀ i, t.vertex i ∈ (t.Φ i).symm.source ∧ (t.Φ i).symm (t.vertex i) = HypPlaneCone.apex ∧
        t.coneStructure.toHS.IsIso (hypConeStructure (2 * t.α i)).toHS (t.Φ i).symm) ∧
      t.coneStructure.toHS.regDeSitter = ∅ ∧
      (∀ e ∈ t.coneStructure.toHS.atlas, ∀ x ∈ e.source, e x ∈ HS.piece 2 .hypPlus) ∧
      (letI := t.coneStructure.toHS.regChartedSpace
       IsHSSurface t.coneStructure.toHS.regOpens) := by
  obtain ⟨t, ht⟩ := exists_hypTriangle_pi_div_four
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := t.coneStructure_toHS
  exact ⟨t, ht, h1, t.vertex_injective, h2, h3, h4, h5, h6⟩

/-- **The model cone of angle `π`**: its HS-structure is singular at the apex only, the apex an
HS-cone point (the identity chart), with no de Sitter point and every regular point future
time-like. -/
theorem selfConeStructure_pi_toHS :
    haveI : Fact (0 < π) := ⟨pi_pos⟩
    (HypPlaneCone.selfConeStructure π).toHS.sing = {HypPlaneCone.apex} ∧
      (HypPlaneCone.selfConeStructure π).toHS.IsIso (hypConeStructure π).toHS
        (OpenPartialHomeomorph.refl _) ∧
      (HypPlaneCone.selfConeStructure π).toHS.regDeSitter = ∅ ∧
      ∀ e ∈ (HypPlaneCone.selfConeStructure π).toHS.atlas, ∀ x ∈ e.source,
        e x ∈ HS.piece 2 .hypPlus := by
  haveI : Fact (0 < π) := ⟨pi_pos⟩
  exact ⟨rfl, (SingularChartStructure.isIso_toHS_iff _ _ _).2 (hypConeStructure π).isIso_refl,
    (HypPlaneCone.selfConeStructure π).toUnorientedHypConeStructure.regDeSitter_toHS,
    fun _ he _ hx => (HypPlaneCone.selfConeStructure π).toHS_apply_mem_hypPlus he hx⟩

/-- **The lower plane is a Big Crunch**: the unoriented structure `hypPlaneLowerStructure` (charted
onto the lower sheet) has, through the bridge, every chart value in `ℍ²₋`, past time-like; it has
no de Sitter point either. -/
theorem hypPlaneLowerStructure_toHS :
    hypPlaneLowerStructure.toHS.regDeSitter = ∅ ∧
      ∀ e ∈ hypPlaneLowerStructure.toHS.atlas, ∀ x ∈ e.source, e x ∈ HS.piece 2 .hypMinus := by
  refine ⟨hypPlaneLowerStructure.regDeSitter_toHS, fun e he x hx => ?_⟩
  obtain ⟨e₀, he₀, rfl⟩ :=
    (hypPlaneLowerStructure.toSingularChartStructure.mem_toHS_atlas).1 he
  have he₀' : e₀ = hypPlaneOPH.trans hypSnNeg.toOpenPartialHomeomorph := he₀
  subst he₀'
  rw [trans_snToHSOPH_apply, snToHS_mem_hypMinus_iff]
  show ((hypSnNeg (hypPlaneEmb x) : HypSn) : KAmb 2).1 < 0
  have := hypPlaneEmb_fst_pos x
  show -(hypPlaneEmb x : KAmb 2).1 < 0
  linarith

end Instances

end GX
