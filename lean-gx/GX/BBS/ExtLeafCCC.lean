import GX.BBS.HSThierryFull
import GX.BBS.VertexOwnFutures
import GX.BBS.CauchyPrinted
import GX.BBS.ConeValue
import GX.BBS.HSBTZSpiral

/-!
# A closed leaf continued through tachyons is a closed causal curve in the sense of `bbslem:CTC`; the two corollaries of BBS § 5.2 without sign

Research target `T-bbs-ext-leaf-ccc` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N73 § 2.3), towards
`bbscor:de_sitter_region_homeomorphic` and `bbscor:Lclosed`, `papers/bbs/legacy/labeled/colI_v1.tex` l.2035–2039,
l.2046–2053. **No label is marked**: SCOPE (a). 0 `sorry`, standard axioms only.

> the singular AdS-manifold $e(\Sigma)$ contains closed causal curves (CCC in short) if and only if the de Sitter region of
> $\Sigma$ contains CCC. (l.1068–1069)
>
> A singular HS-surface is causal if it admits no singularity of degree $\geq 4$ and no CCC. (l.1116)
>
> these foliations extend continuously on sigularities (but not differentially) as regular oriented foliations. (l.2028)
>
> By assumption, $T$ contains no CCC. Hence, according to Poincar\'e-Bendixson Theorem: (l.2044)

## The two notions of closed causal curve

* **(N)**, `A.HasCCC` (DEC-231 (a)), the notion of record for `bbsdef:Hcausal`: a curve of the regular part.
* **(E)**, `B.HasExtCCC κ` (DEC-272 (c), DEC-275 (a), DEC-331 (d)), the one of record for `bbslem:CTC` (DEC-333 (c), `κ = −1`): `σ` closed, not
  constant, through `𝒮` or not, with a closed continuous radius `r > 0` such that `[σ, r]` is a causal curve of `e(Σ)`. `B` is a lifted structure
  over `Σ`. (N) implies (E). `HasExtCCCIn B κ T`: one contained in `T`; by `hasExtCCC_iff_region` there is one in `Σ` iff there is one in some
  de Sitter region.

## Main declarations

* **The theorem** `hasExtCCC_of_hasClosedExtLeafIn`: `B` a lifted singular HS-surface, `ε = ±1`, any `K`, `κ ≤ 0`:
  `HasClosedExtLeafIn B.toSingular ε K` implies `B.HasExtCCC κ`. `exists_extCCC_through`: the curve starts at the given regular point `y` and passes
  through the given `x ∈ S₂`. `hasExtCCCIn_of_hasClosedExtLeafIn`: if `K = T` is a de Sitter region, the curve is in `T`. No sign, no
  condition on the holonomies.
* `exists_section`: a section of `e(Σ) → Σ` over the regular de Sitter points and `S₂` that carries `y ⇝ y′` to « joined by a causal curve ».
* **The corollaries** `dsRegions_shapes`, `leaves_limitSets`: `Σ` closed, connected, causal of record, no de Sitter region of which contains a curve (E).
  The conclusions are those of `GX.Thierry.dsRegions_shapes_of_noClosedExtLeaf` and `leaves_limitSets_of_noClosedExtLeaf`, that is, the printed ones.
  `corollaries`: both, with « causal » (l.1116) read with (E), for a singular HS-structure `A` and some `B` over it.
* **How far (N) and (E) differ** (`κ ≤ 0`). `ne_of_isBTZLikeAt`: a curve (E) passes through no BTZ-like point. `mem_sTwo_of_ext`: on a causal `Σ` it
  meets `𝒮` in `S₂` only. `no_extCCC_of_sTwo_eq_empty`: on a causal `Σ` with `S₂ = ∅` there is none. `susp_hasExtCCC_iff`: in `𝔢(L)`, (N) and (E)
  agree, for every `L` and every `κ`; so « a singular line is causal » (l.1117) does not depend on the choice.
* **Instances.** `corollaries_instance_tachyons`: `𝔢(L)`, `L` space-like of degree `2`, of both signs; `S₂` is the two apices, of non-trivial holonomy; it is
  closed, connected, causal, a sphere, without curve (E), and not positive of record for one of the signs. `corollaries_instance`: a closed causal
  surface not positive of record, `S₂ = ∅`. `parabolic_instance`: the hypotheses of the theorem; there (E) holds and (N) fails.

## Proof

Give `σ` the radius that puts `[σ, r]` over the hyperboloid `{Q = 1}` (`fEps` with `ε = 1`). A chord of an isotropic leaf is null, so its two ends are
`KLe κ`-related after straightening, whatever its length (`kle_of_null`). Near `x ∈ S₂`, in a lifted model `𝔢(L)` with `x` at `p̄`, the half-leaf that ends at `x`
is the radial segment over a past isotropic point of `L` (`Radial`); there the lift is `(p + s n)/√Q(p)`, `s → 0`, so the clause at the ray holds
(`Radial.isCurve`). A given half-leaf that ends at `x` runs into this one by the flow box (`Radial.box`, `GX.ApexFlowBox.IsFlowBox`). The pieces are joined
by `GX.CauchyPrinted.isCurve_concat`, which needs `κ ≤ 0`.

## Hypothesis checklist

| roadmap (T-bbs-ext-leaf-ccc) / BBS | here |
|---|---|
| lifted singular HS-surface `B`, `ε² = 1`, any `K` | ✓ |
| « for `κ = −1` at least » | ✓ every `κ ≤ 0`; `κ > 0` not treated |
| « closed », « connected » (l.1862), « singular HS-surface » | ✓ carried by the corollaries |
| « positive » (l.1862, l.2022–2023) | ⚠ weakened: not used |
| non-trivial holonomy (DEC-323) | ⚠ weakened: not used |
| « causal » (l.1116), « By assumption, `T` contains no CCC » (l.2044) | ⚠ **a reading**: (E) (OQ-193 open) |
| « homeomorphic to the annulus, the disk or the sphere […] » (l.2036–2038) | ✓ `DSShapesPrinted`, and `DSShapes` |
| « For every leaf `L` […] » (l.2047–2052) | ✓ `LimitPrinted` (DEC-323 (c), DEC-325), for every point not BTZ-like of `T` |

## SCOPE (disclosed)

* **(a) Which notion l.2044 means is not decided here** (OQ-193). With (N) the corollaries without sign are not proved. Nothing compiled says whether a closed causal `Σ`
  in the sense (N) can have a curve (E); by the results above it would have a point in `S₂` and not be an `𝔢(L)`. By hand, not compiled, there is a sphere of this kind,
  with one tachyon that is not positive in the convention of record, and `bbscor:Lclosed` fails on it (`lean-gx/campaign/T-bbs-ext-leaf-ccc/AUDIT-2.json`).
* **(b) `B`.** (E) is defined for a lifted structure. `corollaries` asks for one `B` without curve (E); that (E) does not depend on `B`, nor on `κ`, is not proved.
* **(c) `S₂`** contains the points of type `.trivialHolonomy 2`, regular points declared singular; the theorem covers them. In `parabolic_instance` the point of `S₂` is
  one, and the surface is neither compact nor causal in the sense of the paper. No closed continued leaf through a point of non-trivial holonomy is exhibited.
* **(d) The converse** of the theorem is not claimed: a curve (E) need not be a leaf.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal only through the imports (DEC-33).
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

namespace ExtLeafCCC

open GX.SingularHSStructure GX.LeafExtended GX.LeafEndsRegular GX.ApexFlowBox
open GX.SingularChartStructure GX.GammaLinkCircle GX.GammaLinkCircle.DevData

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- `τ² = 1` means `τ = ±1`. -/
theorem eq_or_eq_neg_of_sq {τ : ℝ} (h : τ ^ 2 = 1) : τ = 1 ∨ τ = -1 := by
  have : (τ - 1) * (τ + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-! ## 1. A future null chord of the hyperboloid `{Q = 1}`, straightened -/

/-- **A future null chord of `{Q = 1}` is `KLe κ` after straightening**, `κ ≤ 0`, whatever its length. -/
theorem kle_of_null {κ : ℝ} (hκ : κ ≤ 0) {u u' n : 𝕄} (hu : Causal.Flat.minkQ u = 1)
    (hu' : Causal.Flat.minkQ u' = 1) (hn : Causal.Flat.IsFutureCausal n) (hn0 : Causal.Flat.minkQ n = 0)
    {c : ℝ} (hc : 0 ≤ c) (h : u' - u = c • n) : KLe κ (kStraight κ u) (kStraight κ u') := by
  have hB : Causal.Flat.minkB u u' = 1 := by
    have h1 : Causal.Flat.minkQ (u' - u) = 0 := by rw [h, Causal.Flat.minkQ_smul, hn0, mul_zero]
    simp only [Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_sub_left, Causal.Flat.minkB_sub_right] at h1 hu hu'
    rw [hu, hu', Causal.Flat.minkB_comm u' u] at h1
    linarith
  have h1 : (u' - u).1 = c * n.1 := by rw [h]; rfl
  refine kle_kStraight_of_minkQ_eq zero_le_one hu hu' ⟨?_, ?_⟩ ?_ ?_
  · rw [h1]; exact mul_nonneg hc hn.1
  · rw [h, Causal.Flat.minkQ_smul, hn0, mul_zero]
  · rw [hB, sub_self, mul_zero]; norm_num
  · have h2 : 0 ≤ kStrM (κ * 1) ^ 2 * |u.1| * (u' - u).1 := by
      rw [h1]; exact mul_nonneg (by positivity) (mul_nonneg hc hn.1)
    nlinarith [mul_nonneg (neg_nonneg.2 hκ) h2]

/-- Two points of an `ε`-leaf of `dS²`, in the order `DSLe`, on `{Q = 1}` and straightened. -/
theorem kle_dsHat {κ ε : ℝ} (hκ : κ ≤ 0) (hε : ε ^ 2 = 1) {p τ τ' : HS 2} (hp : p ∈ HS.piece 2 .deSitter)
    (hτ : τ ∈ isoLeaf ε p) (hτ' : τ' ∈ isoLeaf ε p) (h : DSLe τ τ') :
    KLe κ (kStraight κ (dsHat τ)) (kStraight κ (dsHat τ')) := by
  obtain ⟨s, rfl⟩ := hτ
  obtain ⟨s', rfl⟩ := hτ'
  have hs : s ≤ s' := (dsLe_isoCurve_iff hε hp).1 h
  have hq := minkQ_pos_of_mem_deSitter hp
  have hn := isIsoNull_isoDir hε hq
  refine kle_of_null hκ (minkQ_dsHat h.1) (minkQ_dsHat h.2.1) hn.1 hn.2.1
    (c := (Real.sqrt (Causal.Flat.minkQ (p : 𝕄)))⁻¹ * (s' - s)) (mul_nonneg (by positivity) (by linarith)) ?_
  have e1 := dsHat_isoCurve hε hp s
  have e2 := dsHat_isoCurve hε hp s'
  unfold isoCurve at e1 e2
  rw [e1, e2, ← smul_sub, mul_smul, sub_smul]
  congr 1
  abel

/-! ## 2. The lift of a future arc of a leaf -/

section Leaf

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ε κ : ℝ} {x y z : S}

/-- **Joined by a causal curve of record off the vertex** of `e(Σ)`. -/
abbrev Joined (B : LiftedSingularHSStructure S) (κ : ℝ) (a b : Susp S) : Prop :=
  CurveJoin ((B.kSuspStructure κ).IsCurve (KLe κ)) (Susp.O : Set (Susp S))ᶜ a b

theorem Joined.trans (hκ : κ ≤ 0) {a b c : Susp S} (h₁ : Joined B κ a b) (h₂ : Joined B κ b c) : Joined B κ a c :=
  (CauchyPrinted.transGen_curveJoin_iff_all (isKInvariant_kle κ) (isLocTrans_kle_of_nonpos hκ)).1
    (.tail (.single h₁) h₂)

theorem joined_of_arc (hκ : κ ≤ 0) (hε : ε ^ 2 = 1) (h : B.toSingular.IsoFutArc ε y z) :
    Joined B κ (B.fEps 1 y) (B.fEps 1 z) := by
  obtain ⟨_, ⟨a, ha, rfl⟩, hd, c, t₀, t₁, ht, hc, rfl, rfl, hl, hle⟩ := h
  set v : ℝ → ℝ := fun s => t₀ + s * (t₁ - t₀) with hv
  have hvI : ∀ s ∈ Icc (0 : ℝ) 1, v s ∈ Icc t₀ t₁ := fun s hs =>
    ⟨by simp only [v]; nlinarith [hs.1], by simp only [v]; nlinarith [hs.2]⟩
  have hvc : Continuous v := by fun_prop
  have hdS : ∀ t ∈ Icc t₀ t₁, a.chart (c t) ∈ HS.piece 2 .deSitter := fun t h =>
    isoLeaf_subset_deSitter hε hd (hl t h).2
  have hq : ∀ t ∈ Icc t₀ t₁, 0 < B.liftQ (c t) := fun t h => B.liftQ_pos ha (hl t h).1 (hdS t h)
  have hσ : ContinuousOn (fun s => c (v s)) (Icc 0 1) := hc.comp hvc.continuousOn hvI
  have hO : ∀ s ∈ Icc (0 : ℝ) 1, B.fEps 1 (c (v s)) ∉ (Susp.O : Set (Susp S)) := fun s hs =>
    Susp.notMem_O_iff.2 (Real.toNNReal_pos.2 (div_pos one_pos (Real.sqrt_pos.2 (hq _ (hvI s hs)))))
  have hreg : ∀ s ∈ Icc (0 : ℝ) 1, B.fEps 1 (c (v s)) ∉ (B.kSuspStructure κ).sing := fun s hs =>
    B.mk_notMem_kSuspSing κ (Real.toNNReal_pos.2 (div_pos one_pos (Real.sqrt_pos.2 (hq _ (hvI s hs)))))
      (LiftedSingularHSStructure.notMem_sing_of_mem_chart ha (hl _ (hvI s hs)).1)
  refine ⟨fun s => B.fEps 1 (c (v s)), ⟨?_, fun s hs _ => ?_, fun s hs h => absurd h.1 (hreg s hs)⟩, hO,
    by simp [v], by simp [v]⟩
  · refine Susp.continuous_mk.comp_continuousOn (hσ.prodMk (continuous_real_toNNReal.comp_continuousOn
      (continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn fun s hs => ?_) fun s hs =>
        (Real.sqrt_pos.2 (hq _ (hvI s hs))).ne')))
    exact ContinuousAt.comp_continuousWithinAt (g := B.liftQ) (f := fun s => c (v s))
      (B.continuousAt_liftQ ha (hl _ (hvI s hs)).1) (hσ s hs)
  · refine ⟨a.kConeChart κ, mem_image_of_mem _ ha, 1, one_pos, fun s₁ h₁ =>
      ⟨B.fEps_mem_source (hl _ (hvI _ h₁.2)).1 κ one_pos (hq _ (hvI _ h₁.2)), fun s₂ h₂ h12 => ?_⟩⟩
    rw [B.kConeChart_fEps κ ha (hl _ (hvI _ h₁.2)).1 zero_le_one, B.kConeChart_fEps κ ha (hl _ (hvI _ h₂.2)).1
      zero_le_one, one_smul, one_smul]
    exact kle_dsHat hκ hε hd (hl _ (hvI _ h₁.2)).2 (hl _ (hvI _ h₂.2)).2
      (hle _ (hvI _ h₁.2) _ (hvI _ h₂.2) (by simp only [v]; nlinarith))

theorem joined_of_leaf (hκ : κ ≤ 0) (hε : ε ^ 2 = 1) (h : B.toSingular.IsoFutLeafRel ε y z) :
    Joined B κ (B.fEps 1 y) (B.fEps 1 z) := by
  induction h with
  | single h => exact joined_of_arc hκ hε h
  | tail _ h ih => exact ih.trans hκ (joined_of_arc hκ hε h)

end Leaf

/-! ## 3. The radial leaf at the apex of `𝔢(L)`, and its lift -/

section Model

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) {ε κ τ a T : ℝ} {σ : L}

/-- The point `[σ, t]` of `𝔢(L)`, `t` cut to `[0, π]`. -/
def pt (σ : L) (t : ℝ) : BiSusp L := BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le t)

theorem continuous_pt (σ : L) : Continuous (pt σ) :=
  BiSusp.continuous_mk'.comp (continuous_const.prodMk continuous_projIcc)

theorem pt_zero (C : GammaLinkCircle L) (σ : L) : pt σ 0 = C.apexNorth := by
  rw [← mk_zero_eq_apexNorth C σ, pt]
  congr 1
  exact Subtype.ext (coe_projIcc_of_mem ⟨le_rfl, Real.pi_pos.le⟩)

theorem coe_proj {t : ℝ} (h0 : 0 ≤ t) (hπ : t ≤ Real.pi) : (projIcc 0 Real.pi Real.pi_pos.le t : ℝ) = t :=
  coe_projIcc_of_mem ⟨h0, hπ⟩

/-- **The data of the radial leaf over `σ`** (`τ = 1`: the future one, that starts at `p̄`; `τ = −1`: the past
one, that ends there), up to the height `T`: in every chart the lift over `σ` is `b n + a p`, `τ b > 0`, with
one `a`, and `cos t + a sin t > 0` on `[0, T]`. -/
structure Radial (ε τ : ℝ) (σ : L) (a T : ℝ) : Prop where
  pos : 0 < T
  lt_pi : T < Real.pi
  sq : τ ^ 2 = 1
  lift : ∀ (c : OpenPartialHomeomorph L (Link C.pt)) (W : L → 𝕄) (_ : IsConeLift c W), Δ.IsLiftOf c W → σ ∈ c.source →
    ∃ b : ℝ, 0 < τ * b ∧ W σ = b • isoDir ε (C.pt : 𝕄) + a • (C.pt : 𝕄)
  K_pos : ∀ t ∈ Icc 0 T, 0 < Real.cos t + a * Real.sin t

/-- In degree `2` there is a radial leaf of each kind. -/
theorem exists_radial (hε : ε ^ 2 = 1) (hp : C.pt ∈ HS.piece 2 .deSitter) (hdeg : C.linkType.degree = 2)
    (hτ : τ = 1 ∨ τ = -1) : ∃ (σ : L) (a T : ℝ), Radial Δ ε τ σ a T := by
  obtain ⟨d, hd, hdl⟩ : ∃ d : Link C.pt, (d = dirOf C.pt (isoDir ε (C.pt : 𝕄)) ∨ d = dirOf C.pt (-isoDir ε (C.pt : 𝕄))) ∧
      ∀ w : 𝕄, tpMk C.pt w ≠ 0 → dirOf C.pt w = d → ∃ b a : ℝ, 0 < τ * b ∧ w = b • isoDir ε (C.pt : 𝕄) + a • (C.pt : 𝕄) := by
    rcases hτ with rfl | rfl
    · refine ⟨_, Or.inl rfl, fun w hw h => ?_⟩
      obtain ⟨b, a, hb, h'⟩ := exists_eq_isoDir_add_of_dirOf_eq hε hp hw h
      exact ⟨b, a, by linarith, h'⟩
    · refine ⟨_, Or.inr rfl, fun w hw h => ?_⟩
      obtain ⟨b, a, hb, h'⟩ := exists_eq_isoDir_add_of_dirOf_eq_neg hε hp hw h
      exact ⟨b, a, by linarith, h'⟩
  have hfix : ∀ A : GammaP C.pt, A • d = d := by
    rcases hd with rfl | rfl
    · exact smul_eq_of_mem_isoLinkDirs hε hp (Or.inl rfl)
    · exact smul_eq_of_mem_isoLinkDirs hε hp (Or.inr rfl)
  obtain ⟨σ, hσ⟩ : (C.chartFiber d).Nonempty := by
    refine nonempty_of_ncard_ne_zero (s := C.chartFiber d) ?_
    rw [RegionAnnulus.ncard_chartFiber_of_degree (k := 1) le_rfl (by rw [hdeg]; norm_num) hfix]
    exact one_ne_zero
  have hl : ∀ (c : OpenPartialHomeomorph L (Link C.pt)) (W : L → 𝕄) (_ : IsConeLift c W), Δ.IsLiftOf c W → σ ∈ c.source →
      ∃ b a : ℝ, 0 < τ * b ∧ W σ = b • isoDir ε (C.pt : 𝕄) + a • (C.pt : 𝕄) := fun c W hW hl hσc =>
    hdl _ (hW.tpMk_ne σ hσc) (by
      rw [hW.dirOf_eq σ hσc]
      exact (C.mem_chartFiber_iff_of_mem_maximalAtlas hfix (Δ.mem_maximalAtlas_of_mem_suspAtlas hW hl) hσc).1 hσ)
  obtain ⟨c, W, hW, hlW, hσc⟩ := Δ.exists_chart_mem σ
  obtain ⟨b, a, hb, hWσ⟩ := hl c W hW hlW hσc
  have hev : ∀ᶠ t : ℝ in 𝓝 0, 0 < Real.cos t + a * Real.sin t :=
    (show Continuous fun t : ℝ => Real.cos t + a * Real.sin t by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have ne : ∀ {b : ℝ}, 0 < τ * b → b ≠ 0 := fun h h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h
  refine ⟨σ, a, min (δ / 2) 1, lt_min (by linarith) one_pos, (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]),
    by rcases hτ with rfl | rfl <;> norm_num, fun c' W' hW' hl' hσ' => ?_, fun t ht => hball ?_⟩
  · obtain ⟨b', a', hb', h'⟩ := hl c' W' hW' hl' hσ'
    exact ⟨b', hb', by rw [h', Δ.lift_coeff_eq hp hε hW hW' hlW hl' hσc hσ' (ne hb) (ne hb') hWσ h']⟩
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2, min_le_left (δ / 2) (1 : ℝ)]

variable {Δ}

/-- The leaf parameter `b sin t / (cos t + a sin t)` of `[σ, t]` on the leaf of `p`. -/
def par (b a t : ℝ) : ℝ := b * Real.sin t / (Real.cos t + a * Real.sin t)

theorem Radial.par_mono (h : Radial Δ ε τ σ a T) {b : ℝ} (hb : 0 < τ * b) {t t' : ℝ} (ht : t ∈ Icc 0 T)
    (ht' : t' ∈ Icc 0 T) (htt : τ * t ≤ τ * t') : par b a t ≤ par b a t' := by
  have h1 := h.K_pos t ht
  have h2 := h.K_pos t' ht'
  rw [par, par, div_le_div_iff₀ h1 h2]
  have hT := h.lt_pi
  rcases eq_or_eq_neg_of_sq h.sq with rfl | rfl
  · have := sin_mul_cos_le_of_le (u := t) (u' := t') (by linarith) (by linarith [ht.1, ht'.2])
    nlinarith
  · have := sin_mul_cos_le_of_le (u := t') (u' := t) (by linarith) (by linarith [ht'.1, ht.2])
    nlinarith

theorem Radial.arcVec_eq (h : Radial Δ ε τ σ a T) {b : ℝ} {w : 𝕄} (hw : w = b • isoDir ε (C.pt : 𝕄) + a • (C.pt : 𝕄))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    arcVec C.pt w t = (Real.cos t + a * Real.sin t) • ((C.pt : 𝕄) + par b a t • isoDir ε (C.pt : 𝕄)) := by
  have hK := (h.K_pos t ht).ne'
  have h1 : (Real.cos t + a * Real.sin t) * par b a t = b * Real.sin t := by rw [par]; exact mul_div_cancel₀ _ hK
  rw [arcVec, hw, smul_add _ (C.pt : 𝕄), smul_smul, h1]
  module

/-- **The radius** that puts `[[σ, t], r]` over `{Q = 1}`. -/
def rad (C : GammaLinkCircle L) (a t : ℝ) : ℝ :=
  1 / (Real.sqrt (Causal.Flat.minkQ (C.pt : 𝕄)) * (Real.cos t + a * Real.sin t))

theorem Radial.rad_pos (h : Radial Δ ε τ σ a T) (hp : C.pt ∈ HS.piece 2 .deSitter) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < rad C a t :=
  div_pos one_pos (mul_pos (Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter hp)) (h.K_pos t ht))

/-- The vector on `{Q = 1}`. -/
def unitVec (C : GammaLinkCircle L) (ε s : ℝ) : 𝕄 :=
  (Real.sqrt (Causal.Flat.minkQ (C.pt : 𝕄)))⁻¹ • ((C.pt : 𝕄) + s • isoDir ε (C.pt : 𝕄))

theorem kle_unitVec (hκ : κ ≤ 0) (hε : ε ^ 2 = 1) (hp : C.pt ∈ HS.piece 2 .deSitter) {s s' : ℝ} (h : s ≤ s') :
    KLe κ (kStraight κ (unitVec C ε s)) (kStraight κ (unitVec C ε s')) := by
  have hk := kle_dsHat hκ hε hp (isoCurve_mem_isoLeaf ε C.pt s) (isoCurve_mem_isoLeaf ε C.pt s')
    ((dsLe_isoCurve_iff hε hp).2 h)
  rwa [dsHat_isoCurve hε hp, dsHat_isoCurve hε hp] at hk

theorem Radial.smul_arcVec (h : Radial Δ ε τ σ a T) (hp : C.pt ∈ HS.piece 2 .deSitter) {b : ℝ} {w : 𝕄}
    (hw : w = b • isoDir ε (C.pt : 𝕄) + a • (C.pt : 𝕄)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    rad C a t • arcVec C.pt w t = unitVec C ε (par b a t) := by
  have hK := (h.K_pos t ht).ne'
  have hq := (Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter hp)).ne'
  rw [h.arcVec_eq hw ht, smul_smul, unitVec, rad]
  congr 1
  field_simp

/-- The lifted radial leaf. -/
def liftPt (C : GammaLinkCircle L) (σ : L) (a t : ℝ) : Susp (BiSusp L) := Susp.mk (pt σ t, (rad C a t).toNNReal)

theorem Radial.pt_mem_poles_iff (h : Radial Δ ε τ σ a T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    pt σ t ∈ BiSusp.poles L ↔ t = 0 := by
  have hπ := h.lt_pi
  show BiSusp.ht (pt σ t) = 0 ∨ BiSusp.ht (pt σ t) = Real.pi ↔ _
  rw [pt, BiSusp.ht_mk, coe_proj ht.1 (by linarith [ht.2])]
  exact or_iff_left (by intro h'; linarith [ht.2])

theorem Radial.liftPt_mem_sing_iff (h : Radial Δ ε τ σ a T) (hp : C.pt ∈ HS.piece 2 .deSitter) {t : ℝ}
    (ht : t ∈ Icc 0 T) : liftPt C σ a t ∈ (Δ.liftedSusp.kSuspStructure κ).sing ↔ t = 0 :=
  (Δ.liftedSusp.mk_mem_kSuspSing_iff (q := (pt σ t, (rad C a t).toNNReal)) (Real.toNNReal_pos.2 (h.rad_pos hp ht))).trans
    (h.pt_mem_poles_iff ht)

/-- **The developed values of the lifted radial leaf**: `Ξ_κ((p + s n)/√Q(p))`, `s` the leaf parameter. -/
theorem Radial.devVal (h : Radial Δ ε τ σ a T) (hp : C.pt ∈ HS.piece 2 .deSitter) {t : ℝ} (ht : t ∈ Icc 0 T)
    {q : KAmb 2} (hq : Δ.IsDevVal κ (liftPt C σ a t) q) :
    ∃ b : ℝ, 0 < τ * b ∧ q = kStraight κ (unitVec C ε (par b a t)) := by
  have hr := h.rad_pos hp ht
  have hπ := h.lt_pi
  rcases hq with ⟨-, e, he, hye, rfl⟩ | ⟨hs, rfl⟩
  · obtain ⟨c, W, hW, hl, rfl, σ', t', r', hσ', h0, h0π, hr', he'⟩ := Δ.exists_of_mem_atlas he hye
    have e1 := Susp.eq_of_mk_eq_of_pos he' (Real.toNNReal_pos.2 hr)
    have e2 : pt σ t = BiSusp.mk σ' t' := congrArg Prod.fst e1
    have hσσ : σ = σ' := (BiSusp.eq_of_mk_eq_mk_of_pos h0 h0π e2.symm).1.symm
    obtain ⟨b, hb, hWσ⟩ := h.lift c W hW hl (hσσ ▸ hσ')
    refine ⟨b, hb, ?_⟩
    rw [liftPt, LiftedChart.kConeChart_mk]
    show kStraight κ (((rad C a t).toNNReal : ℝ) • arcVec C.pt (W σ) (projIcc 0 Real.pi Real.pi_pos.le t : ℝ)) = _
    rw [Real.coe_toNNReal _ hr.le, coe_proj ht.1 (by linarith [ht.2]), h.smul_arcVec hp hWσ ht]
  · obtain rfl := (h.liftPt_mem_sing_iff hp ht).1 hs
    refine ⟨τ, by have := h.sq; nlinarith, ?_⟩
    rw [GammaLinkCircle.lineVal, liftPt, pt, pageA_mk, Real.coe_toNNReal _ hr.le, coe_proj ht.1 (by linarith [ht.2])]
    simp [rad, unitVec, par]

/-- **The lifted radial leaf is a causal curve of record of `e(𝔢(L))`**, its end on the ray over `p̄` included. -/
theorem Radial.isCurve (hκ : κ ≤ 0) (hε : ε ^ 2 = 1) (hp : C.pt ∈ HS.piece 2 .deSitter) (h : Radial Δ ε τ σ a T)
    {v : ℝ → ℝ} (hv : Continuous v) (hvT : ∀ s ∈ Icc (0 : ℝ) 1, v s ∈ Icc 0 T)
    (hvm : ∀ s s', s ≤ s' → τ * v s ≤ τ * v s') : Δ.IsCurve κ (KLe κ) fun s => liftPt C σ a (v s) := by
  have hπ := h.lt_pi
  have hq := Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter hp)
  refine ⟨?_, fun s hs hsr => ?_, fun s hs hss => ⟨1, one_pos, fun s₁ h₁ s₂ h₂ h12 hor q₁ q₂ hq₁ hq₂ => ?_⟩⟩
  · refine Susp.continuous_mk.comp_continuousOn (((continuous_pt σ).comp hv).continuousOn.prodMk
      (continuous_real_toNNReal.comp_continuousOn (continuousOn_const.div (by fun_prop) fun s hs => ?_)))
    exact (mul_pos hq (h.K_pos _ (hvT s hs))).ne'
  · have hs0 : v s ≠ 0 := fun h0 => hsr ((h.liftPt_mem_sing_iff hp (hvT s hs)).2 h0)
    obtain ⟨c, W, hW, hl, hσc⟩ := Δ.exists_chart_mem σ
    obtain ⟨b, hb, hWσ⟩ := h.lift c W hW hl hσc
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hv.continuousAt.eventually_ne hs0)
    have key : ∀ u ∈ parWin s δ, liftPt C σ a (v u) ∈ ((liftedConeChart c W hW).kConeChart κ).source ∧
        ((liftedConeChart c W hW).kConeChart κ (liftPt C σ a (v u)) : KAmb 2) = kStraight κ (unitVec C ε (par b a (v u))) := by
      intro u hu
      have hvu := hvT u hu.2
      have hu0 : v u ≠ 0 := hball (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩)
      have hr := h.rad_pos hp hvu
      refine ⟨?_, ?_⟩
      · rw [LiftedChart.kConeChart_source]
        refine ⟨(pt σ (v u), (rad C a (v u)).toNNReal), ⟨⟨(σ, projIcc 0 Real.pi Real.pi_pos.le (v u)), ⟨hσc, ?_, ?_⟩, rfl⟩,
          Real.toNNReal_pos.2 hr⟩, rfl⟩
        · show 0 < (projIcc 0 Real.pi Real.pi_pos.le (v u) : ℝ)
          rw [coe_proj hvu.1 (by linarith [hvu.2])]; exact lt_of_le_of_ne hvu.1 hu0.symm
        · show (projIcc 0 Real.pi Real.pi_pos.le (v u) : ℝ) < Real.pi
          rw [coe_proj hvu.1 (by linarith [hvu.2])]; linarith [hvu.2]
      · rw [liftPt, LiftedChart.kConeChart_mk]
        show kStraight κ (((rad C a (v u)).toNNReal : ℝ) • arcVec C.pt (W σ) (projIcc 0 Real.pi Real.pi_pos.le (v u) : ℝ)) = _
        rw [Real.coe_toNNReal _ hr.le, coe_proj hvu.1 (by linarith [hvu.2]), h.smul_arcVec hp hWσ hvu]
    refine ⟨_, mem_image_of_mem _ ⟨c, W, hW, hl, rfl⟩, δ, hδ, fun s₁ h₁ => ⟨(key s₁ h₁).1, fun s₂ h₂ h12 => ?_⟩⟩
    rw [(key s₁ h₁).2, (key s₂ h₂).2]
    exact kle_unitVec hκ hε hp (h.par_mono hb (hvT _ h₁.2) (hvT _ h₂.2) (hvm _ _ h12.le))
  · obtain ⟨b₁, hb₁, rfl⟩ := h.devVal hp (hvT _ h₁.2) hq₁
    obtain ⟨b₂, hb₂, rfl⟩ := h.devVal hp (hvT _ h₂.2) hq₂
    have hm := hvm _ _ h12.le
    have zero : ∀ {b b' : ℝ}, par b a 0 = par b' a 0 := by intro b b'; simp [par]
    rcases hor with h0 | h0
    · have h0 := (h.liftPt_mem_sing_iff hp (hvT _ h₁.2)).1 h0
      refine kle_unitVec hκ hε hp ?_
      rw [h0, zero (b' := b₂), ← h0]
      exact h.par_mono hb₂ (hvT _ h₁.2) (hvT _ h₂.2) hm
    · have h0 := (h.liftPt_mem_sing_iff hp (hvT _ h₂.2)).1 h0
      refine kle_unitVec hκ hε hp ?_
      rw [h0, zero (b' := b₁), ← h0]
      exact h.par_mono hb₁ (hvT _ h₁.2) (hvT _ h₂.2) hm

/-- The radius is the one of `f₁` off the apex. -/
theorem Radial.fEps_eq (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) (h : Radial Δ ε τ σ a T) {t : ℝ}
    (ht : t ∈ Icc 0 T) (ht0 : t ≠ 0) : Δ.liftedSusp.fEps 1 (pt σ t) = liftPt C σ a t := by
  have hπ := h.lt_pi
  obtain ⟨c, W, hW, hl, hσc⟩ := Δ.exists_chart_mem σ
  obtain ⟨b, hb, hWσ⟩ := h.lift c W hW hl hσc
  have hmem : pt σ t ∈ (liftedConeChart c W hW).chart.source := by
    refine ⟨(σ, projIcc 0 Real.pi Real.pi_pos.le t), ⟨hσc, ?_, ?_⟩, rfl⟩
    · show 0 < (projIcc 0 Real.pi Real.pi_pos.le t : ℝ)
      rw [coe_proj ht.1 (by linarith [ht.2])]; exact lt_of_le_of_ne ht.1 ht0.symm
    · show (projIcc 0 Real.pi Real.pi_pos.le t : ℝ) < Real.pi
      rw [coe_proj ht.1 (by linarith [ht.2])]; linarith [ht.2]
  have hQ : Δ.liftedSusp.liftQ (pt σ t) = (Real.cos t + a * Real.sin t) ^ 2 * Causal.Flat.minkQ (C.pt : 𝕄) := by
    rw [Δ.liftedSusp.liftQ_eq ⟨c, W, hW, hl, rfl⟩ hmem]
    show Causal.Flat.minkQ (arcVec C.pt (W σ) (projIcc 0 Real.pi Real.pi_pos.le t : ℝ)) = _
    rw [coe_proj ht.1 (by linarith [ht.2]), h.arcVec_eq hWσ ht, Causal.Flat.minkQ_smul,
      minkQ_add_smul_of_isIsoNull (isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hp))]
  rw [LiftedSingularHSStructure.fEps, hQ, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (h.K_pos t ht).le, liftPt, rad, mul_comm]

/-- **The radial leaf in a flow box of `p̄`**: if `[σ, t]`, `0 ≤ t ≤ T`, is in the box, the second coordinate is `0` on it
and the first has the sign of `τ`. -/
theorem Radial.box (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) (h : Radial Δ ε τ σ a T)
    {H : OpenPartialHomeomorph (BiSusp L) (ℝ × ℝ)} (hH : IsFlowBox Δ.suspStructure ε C.apexNorth H)
    (hsub : ∀ t ∈ Icc 0 T, pt σ t ∈ H.source) {t : ℝ} (ht : t ∈ Icc 0 T) (ht0 : t ≠ 0) :
    (H (pt σ t)).2 = 0 ∧ 0 < τ * (H (pt σ t)).1 := by
  have hπ := h.lt_pi
  obtain ⟨c, W, hW, hl, hσc⟩ := Δ.exists_chart_mem σ
  obtain ⟨b, hb, hWσ⟩ := h.lift c W hW hl hσc
  have he : suspChart c W hW ∈ Δ.suspStructure.atlas := ⟨c, W, hW, hl, rfl⟩
  have hval : ∀ u ∈ Icc 0 T, u ≠ 0 → pt σ u ∈ (suspChart c W hW).source ∧
      suspChart c W hW (pt σ u) = isoCurve ε C.pt (par b a u) := by
    intro u hu hu0
    have e := coe_proj hu.1 (show u ≤ Real.pi by linarith [hu.2])
    refine ⟨⟨(σ, projIcc 0 Real.pi Real.pi_pos.le u), ⟨hσc, ?_, ?_⟩, rfl⟩, ?_⟩
    · show 0 < (projIcc 0 Real.pi Real.pi_pos.le u : ℝ)
      rw [e]; exact lt_of_le_of_ne hu.1 hu0.symm
    · show (projIcc 0 Real.pi Real.pi_pos.le u : ℝ) < Real.pi
      rw [e]; linarith [hu.2]
    · show arcPt C.pt (W σ) (projIcc 0 Real.pi Real.pi_pos.le u : ℝ) = _
      rw [e]; exact arcPt_eq_isoCurve hε hp hWσ (h.K_pos u hu)
  have arc : ∀ t₁ ∈ Ioc 0 T, ∀ t₂ ∈ Ioc 0 T, τ * t₁ ≤ τ * t₂ →
      Δ.suspStructure.IsoFutArcIn ε H.source (pt σ t₁) (pt σ t₂) := by
    intro t₁ h₁ t₂ h₂ h12
    set v : ℝ → ℝ := fun s => (1 - s) * t₁ + s * t₂ with hv
    have hvI : ∀ s ∈ Icc (0 : ℝ) 1, v s ∈ Icc 0 T ∧ v s ≠ 0 := fun s hs => by
      have : v s ∈ Ioc 0 T := (convex_Ioc 0 T) h₁ h₂ (by linarith [hs.2]) hs.1 (by ring)
      exact ⟨⟨this.1.le, this.2⟩, this.1.ne'⟩
    have hvm : ∀ s s', s ≤ s' → τ * v s ≤ τ * v s' := fun s s' hs => by
      simp only [v]; nlinarith
    have v0 : v 0 = t₁ := by simp [v]
    have v1 : v 1 = t₂ := by simp [v]
    have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hx := (hval _ (hvI 0 hI0).1 (hvI 0 hI0).2).2
    rw [v0] at hx
    refine ⟨_, he, by rw [hx]; exact isoCurve_mem_deSitter hε hp _, fun s => pt σ (v s), 0, 1, zero_le_one,
      ((continuous_pt σ).comp (by fun_prop)).continuousOn, by simp only [v0], by simp only [v1], fun s hs => ⟨(hval _ (hvI s hs).1 (hvI s hs).2).1, ?_⟩,
      fun s hs s' hs' hss => ?_, fun s hs => hsub _ (hvI s hs).1⟩
    · rw [hx, isoLeaf_eq_of_mem hε hp (isoCurve_mem_isoLeaf ε C.pt _), (hval _ (hvI s hs).1 (hvI s hs).2).2]
      exact isoCurve_mem_isoLeaf ε C.pt _
    · rw [(hval _ (hvI s hs).1 (hvI s hs).2).2, (hval _ (hvI s' hs').1 (hvI s' hs').2).2]
      exact (dsLe_isoCurve_iff hε hp).2 (h.par_mono hb (hvI s hs).1 (hvI s' hs').1 (hvm _ _ hss))
  have hlim : Tendsto (fun u => H (pt σ u)) (𝓝[>] 0) (𝓝 (0, 0)) := by
    rw [← hH.center, ← pt_zero C σ]
    exact ((H.continuousAt (by rw [pt_zero C σ]; exact hH.mem)).comp (continuous_pt σ).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have l1 := (continuous_fst.tendsto _).comp hlim
  have l2 := (continuous_snd.tendsto _).comp hlim
  have ht' : t ∈ Ioc 0 T := ⟨lt_of_le_of_ne ht.1 ht0.symm, ht.2⟩
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioc 0 t := Ioc_mem_nhdsGT ht'.1
  have key : ∀ u ∈ Ioc 0 t, (H (pt σ u)).2 = (H (pt σ t)).2 ∧ τ * (H (pt σ u)).1 ≤ τ * (H (pt σ t)).1 := by
    intro u hu
    have hu' : u ∈ Ioc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
    rcases eq_or_eq_neg_of_sq h.sq with rfl | rfl
    · have := hH.arc _ _ (arc u hu' t ht' (by linarith [hu.2]))
      exact ⟨this.1.symm, by linarith [this.2]⟩
    · have := hH.arc _ _ (arc t ht' u hu' (by linarith [hu.2]))
      exact ⟨this.1, by linarith [this.2]⟩
  have e2 : (H (pt σ t)).2 = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun u hu => (key u hu).1.symm)) l2
  have e1 : τ * 0 ≤ τ * (H (pt σ t)).1 := le_of_tendsto (l1.const_mul τ) (hev.mono fun u hu => (key u hu).2)
  refine ⟨e2, lt_of_le_of_ne (by simpa using e1) fun h0 => ht0 ?_⟩
  have hτ0 : τ ≠ 0 := fun h' => by have := h.sq; rw [h'] at this; norm_num at this
  have := hH.eq_center (hsub t ht) ((mul_eq_zero.1 h0.symm).resolve_left hτ0) e2
  exact (h.pt_mem_poles_iff ht).1 (this ▸ apexNorth_mem_poles C)

end Model

/-! ## 4. At a point of `S₂` -/

section Main

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ε κ : ℝ} {x y : S}

/-- **A lifted local model with `x` at `p̄`**, at every singular point `x`. -/
theorem exists_model_north (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ B.sing) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (φ : OpenPartialHomeomorph S (BiSusp L)),
      x ∈ φ.source ∧ B.IsLiftedIso Δ.liftedSusp φ ∧ φ x = C.apexNorth ∧ B.toSingular.IsApexLink x C := by
  have key : ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (φ : OpenPartialHomeomorph S (BiSusp L)),
      x ∈ φ.source → B.IsLiftedIso Δ.liftedSusp φ → BiSusp.ht (φ x) = 0 → φ x = C.apexNorth ∧ B.toSingular.IsApexLink x C := by
    intro L _ C Δ φ hxφ hφ h0
    haveI := C.nonempty
    refine ⟨?_, Δ, φ, hxφ, by rw [← Δ.toSingular_liftedSusp]; exact hφ.isIso, h0⟩
    rw [BiSusp.eq_north_of_ht h0]
    exact (BiSusp.eq_north_of_ht (x := C.apexNorth) rfl).symm
  obtain ⟨L, _, C, Δ, φ, hxφ, hφ⟩ := hB.2.2 x hx
  rcases (hφ.1 x hxφ).2 hx with h0 | hπ
  · exact ⟨L, _, C, Δ, φ, hxφ, hφ, key L _ C Δ φ hxφ hφ h0⟩
  · have hφ' := ConeValue.isLiftedIso_trans hφ Δ.isLiftedIso_flip
    have hx' : x ∈ (φ.trans (BiSusp.flip (S := L)).toOpenPartialHomeomorph).source := by
      rw [OpenPartialHomeomorph.trans_source]; exact ⟨hxφ, trivial⟩
    refine ⟨L, _, C.antipode, Δ.antipode, _, hx', hφ', key L _ C.antipode Δ.antipode _ hx' hφ' ?_⟩
    show BiSusp.ht (BiSusp.flip (φ x)) = 0
    rw [BiSusp.ht_flip, hπ, sub_self]

/-- The same at a point `x` of `S₂`: then `p ∈ dS²` and the degree is `2`. -/
theorem exists_model (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ sTwo B.toSingular) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (φ : OpenPartialHomeomorph S (BiSusp L)),
      x ∈ φ.source ∧ B.IsLiftedIso Δ.liftedSusp φ ∧ φ x = C.apexNorth ∧ C.pt ∈ HS.piece 2 .deSitter ∧ C.linkType.degree = 2 := by
  obtain ⟨L, _, C, Δ, φ, h1, h2, h3, hl⟩ := exists_model_north hB (sTwo_subset_sing hx)
  obtain ⟨L₀, _, C₀, hC₀, hp₀, hd₀⟩ := hx
  exact ⟨L, _, C, Δ, φ, h1, h2, h3, (hC₀.mem_deSitter_iff hl).1 hp₀, (hl.degree_eq hC₀ (by rw [hd₀]; norm_num)).trans hd₀⟩

/-- Lifted isomorphisms keep `f₁`. -/
theorem fEps_symm {S' : Type*} [TopologicalSpace S'] {B' : LiftedSingularHSStructure S'} {φ : OpenPartialHomeomorph S S'}
    (hφ : B.IsLiftedIso B' φ) {z : S'} (hz : z ∈ φ.target) (hzs : z ∉ B'.sing) {r : ℝ≥0} (h : B'.fEps 1 z = Susp.mk (z, r)) (hr : 0 < r) :
    B.fEps 1 (φ.symm z) = Susp.mk (φ.symm z, r) := by
  have hy := φ.map_target hz
  have hys : φ.symm z ∉ B.sing := fun h => hzs (by have := (hφ.1 _ hy).2 h; rwa [φ.right_inv hz] at this)
  obtain ⟨a, ha, hya⟩ := LiftedSingularHSStructure.exists_atlas_of_notMem_sing hys
  obtain ⟨b, hb, hzb⟩ := LiftedSingularHSStructure.exists_atlas_of_notMem_sing hzs
  obtain ⟨g, hg⟩ := hφ.2 _ hy hys a ha hya b hb (by rwa [φ.right_inv hz])
  have h1 := hg.self_of_nhds
  rw [φ.right_inv hz] at h1
  have h2 : B.liftQ (φ.symm z) = B'.liftQ z := by
    rw [B.liftQ_eq ha hya, B'.liftQ_eq hb hzb, h1, Causal.Flat.lorentz.minkQ_apply g.2]
  have h3 := congrArg Prod.snd (Susp.eq_of_mk_eq_of_pos h.symm hr)
  rw [LiftedSingularHSStructure.fEps, h2]
  simp only at h3
  rw [h3]

/-- **At a point `x` of `S₂`**: one point `[x, r₀]` of the ray over `x` such that the lift of every future `ε`-half-leaf that
ends at `x` goes to it, and the lift of every past one comes from it, `ε = ±1`. -/
theorem exists_apex_joined [T2Space S] (hB : IsLiftedSingularHSSurface S B) (hκ : κ ≤ 0) (hε : ε ^ 2 = 1) (hx : x ∈ sTwo B.toSingular) :
    ∃ r₀ : ℝ≥0, 0 < r₀ ∧ (∀ y, FutureEnd B.toSingular ε y x → Joined B κ (B.fEps 1 y) (Susp.mk (x, r₀))) ∧
      ∀ y, PastEnd B.toSingular ε y x → Joined B κ (Susp.mk (x, r₀)) (B.fEps 1 y) := by
  have hxd : x ∉ B.toSingular.regDeSitter := by
    obtain ⟨L, _, C, hC, -⟩ := hx; exact LeafSink.notMem_regDeSitter_of_isApexLink hC
  obtain ⟨L, _, C, Δ, φ, hxφ, hφ, hN, hp, hdeg⟩ := exists_model hB hx
  have hφi : B.toSingular.IsIso Δ.suspStructure φ := by rw [← Δ.toSingular_liftedSusp]; exact hφ.isIso
  obtain ⟨H, hH, hHV⟩ := exists_isFlowBox_susp (Δ := Δ) hε hp hdeg
    (show φ.target ∈ 𝓝 C.apexNorth from hN ▸ φ.open_target.mem_nhds (φ.map_source hxφ))
  have hbox : IsFlowBox B.toSingular ε x (φ.trans H) := IsFlowBox.of_isIso hφi hε hxφ hxd (hN.symm ▸ hH) hHV
  have hwN : φ.symm C.apexNorth = x := by rw [← hN]; exact φ.left_inv hxφ
  have hrad0 : ∀ a : ℝ, rad C a 0 = 1 / Real.sqrt (Causal.Flat.minkQ (C.pt : 𝕄)) := fun a => by simp [rad]
  -- what the radial leaf of sign `τ` gives
  have main : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ∀ η > 0, ∃ w ∈ (φ.trans H).source, ((φ.trans H) w).2 = 0 ∧
      0 < τ * ((φ.trans H) w).1 ∧ τ * ((φ.trans H) w).1 < η ∧
      (τ = 1 → Joined B κ (Susp.mk (x, (1 / Real.sqrt (Causal.Flat.minkQ (C.pt : 𝕄))).toNNReal)) (B.fEps 1 w)) ∧
      (τ = -1 → Joined B κ (B.fEps 1 w) (Susp.mk (x, (1 / Real.sqrt (Causal.Flat.minkQ (C.pt : 𝕄))).toNNReal))) := by
    intro τ hτ η hη
    obtain ⟨σ, a, T, h⟩ := exists_radial Δ hε hp hdeg hτ
    have hτ' : |τ| = 1 := by rcases hτ with rfl | rfl <;> simp
    have hev : ∀ᶠ t : ℝ in 𝓝 0, pt σ t ∈ H.source ∧ |(H (pt σ t)).1| < η := by
      have h1 : pt σ 0 ∈ H.source := by rw [pt_zero C σ]; exact hH.mem
      refine ((continuous_pt σ).continuousAt.eventually (H.open_source.mem_nhds h1)).and ?_
      have h2 : ContinuousAt (fun t => |(H (pt σ t)).1|) 0 :=
        (continuous_fst.continuousAt.comp ((H.continuousAt h1).comp (continuous_pt σ).continuousAt)).abs
      refine h2.eventually (gt_mem_nhds ?_)
      simp only [pt_zero C σ, hH.center, abs_zero]; exact hη
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set T' := min T (δ / 2) with hT'
    have hT'0 : 0 < T' := lt_min h.pos (by linarith)
    have hsub : ∀ t ∈ Icc 0 T', pt σ t ∈ H.source ∧ |(H (pt σ t)).1| < η := fun t ht => hball (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2, min_le_right T (δ / 2)])
    have h' : Radial Δ ε τ σ a T' := ⟨hT'0, (min_le_left _ _).trans_lt h.lt_pi, h.sq, h.lift,
      fun t ht => h.K_pos t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩
    have hTI : T' ∈ Icc 0 T' := ⟨hT'0.le, le_rfl⟩
    have h0I : (0 : ℝ) ∈ Icc 0 T' := ⟨le_rfl, hT'0.le⟩
    obtain ⟨b1, b2⟩ := h'.box hp hε hH (fun t ht => (hsub t ht).1) hTI hT'0.ne'
    have ht := hHV (hsub T' hTI).1
    have hw : φ (φ.symm (pt σ T')) = pt σ T' := φ.right_inv ht
    have hwH : (φ.trans H) (φ.symm (pt σ T')) = H (pt σ T') := by
      show H (φ (φ.symm (pt σ T'))) = _
      rw [hw]
    -- the curve
    have hcurve : ∀ v : ℝ → ℝ, Continuous v → (∀ s ∈ Icc (0 : ℝ) 1, v s ∈ Icc 0 T') → (∀ s s', s ≤ s' → τ * v s ≤ τ * v s') →
        Joined B κ (Susp.mk (φ.symm (pt σ (v 0)), (rad C a (v 0)).toNNReal)) (Susp.mk (φ.symm (pt σ (v 1)), (rad C a (v 1)).toNNReal)) := by
      intro v hv hvT hvm
      have hc := h'.isCurve hκ hε hp hv hvT hvm
      have htg : ∀ s ∈ Icc (0 : ℝ) 1, liftPt C σ a (v s) ∈ (Susp.posChart φ).target := fun s hs =>
        ⟨(pt σ (v s), (rad C a (v s)).toNNReal), ⟨hHV (hsub _ (hvT s hs)).1, Real.toNNReal_pos.2 (h'.rad_pos hp (hvT s hs))⟩, rfl⟩
      refine ⟨_, (B.kSuspStructure κ).isCurve_of_model (hφ.kSusp_isIso κ) (isKInvariant_kle κ) hc htg, fun s hs => ?_, rfl, rfl⟩
      exact Susp.notMem_O_iff.2 (Real.toNNReal_pos.2 (h'.rad_pos hp (hvT s hs)))
    have hend : B.fEps 1 (φ.symm (pt σ T')) = Susp.mk (φ.symm (pt σ T'), (rad C a T').toNNReal) :=
      fEps_symm hφ ht (fun hs => hT'0.ne' ((h'.pt_mem_poles_iff hTI).1 hs)) (h'.fEps_eq hp hε hTI hT'0.ne')
        (Real.toNNReal_pos.2 (h'.rad_pos hp hTI))
    refine ⟨φ.symm (pt σ T'), ⟨φ.map_target ht, by show φ _ ∈ H.source; rw [hw]; exact (hsub T' hTI).1⟩, by rw [hwH]; exact b1,
      by rw [hwH]; exact b2, ?_, ?_, ?_⟩
    · rw [hwH]
      calc τ * (H (pt σ T')).1 ≤ |τ * (H (pt σ T')).1| := le_abs_self _
        _ < η := by rw [abs_mul, hτ', one_mul]; exact (hsub T' hTI).2
    · rintro rfl
      have := hcurve (fun s => s * T') (by fun_prop) (fun s hs => ⟨mul_nonneg hs.1 hT'0.le, mul_le_of_le_one_left hT'0.le hs.2⟩)
        fun s s' hs => by nlinarith
      simp only [zero_mul, one_mul, pt_zero C σ, hwN, hrad0] at this
      rwa [hend]
    · rintro rfl
      have := hcurve (fun s => (1 - s) * T') (by fun_prop) (fun s hs => ⟨mul_nonneg (by linarith [hs.2]) hT'0.le,
        mul_le_of_le_one_left hT'0.le (by linarith [hs.1])⟩) fun s s' hs => by nlinarith
      simp only [sub_zero, sub_self, zero_mul, one_mul, pt_zero C σ, hwN, hrad0] at this
      rwa [hend]
  refine ⟨_, Real.toNNReal_pos.2 (div_pos one_pos (Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter hp))), fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨y₁, hy₁, a1, b1, r₁⟩ := hbox.exists_of_futureEnd hε hy
    obtain ⟨w, hw, c1, c2, c3, -, hj⟩ := main (-1) (Or.inr rfl) (-((φ.trans H) y₁).1) (neg_pos.2 a1)
    exact (joined_of_leaf hκ hε (isoFutLeafRel_trans r₁ (isoFutLeafRel_of_chain (hbox.chain hε hy₁ hw (c1.trans b1.symm)
      (by linarith) (Or.inr (mul_pos_of_neg_of_neg a1 (by linarith))))))).trans hκ (hj rfl)
  · obtain ⟨y₂, hy₂, a2, b2, r₂⟩ := hbox.exists_of_pastEnd hε hy
    obtain ⟨w, hw, c1, c2, c3, hj, -⟩ := main 1 (Or.inl rfl) ((φ.trans H) y₂).1 a2
    exact (hj rfl).trans hκ (joined_of_leaf hκ hε (isoFutLeafRel_trans (isoFutLeafRel_of_chain (hbox.chain hε hw hy₂ (b2.trans c1.symm)
      (by linarith) (Or.inr (mul_pos (by linarith) a2)))) r₂))

/-! ## 5. The theorem -/

/-- **The lift of a continued leaf**: a section of `e(Σ) → Σ` over the regular points and `S₂`, positive radius, along which the
relation `y ⇝ y′` becomes « joined by a causal curve of record off the vertex ». -/
theorem exists_section [T2Space S] (hB : IsLiftedSingularHSSurface S B) (hκ : κ ≤ 0) (hε : ε ^ 2 = 1) :
    ∃ F : S → Susp S, (∀ y ∈ B.toSingular.regDeSitter ∪ sTwo B.toSingular, (F y).dir = y) ∧
      ∀ y z, ExtRel B.toSingular ε y z → Joined B κ (F y) (F z) := by
  classical
  have hdis : ∀ x ∈ sTwo B.toSingular, x ∉ B.toSingular.regDeSitter := fun x hx => by
    obtain ⟨L, _, C, hC, -⟩ := hx; exact LeafSink.notMem_regDeSitter_of_isApexLink hC
  choose! r hr0 hr1 hr2 using fun x (hx : x ∈ sTwo B.toSingular) => exists_apex_joined hB hκ hε hx
  set F : S → Susp S := fun y => if y ∈ sTwo B.toSingular then Susp.mk (y, r y) else B.fEps 1 y with hF
  have F1 : ∀ {y}, y ∈ sTwo B.toSingular → F y = Susp.mk (y, r y) := fun h => if_pos h
  have F2 : ∀ {y}, y ∈ B.toSingular.regDeSitter → F y = B.fEps 1 y := fun h => if_neg fun h' => hdis _ h' h
  refine ⟨F, ?_, fun y z h => ?_⟩
  · rintro y (hy | hy)
    · rw [F2 hy]
      obtain ⟨_, ⟨a, ha, rfl⟩, hya, hyd⟩ := hy
      exact Susp.dir_mk_of_pos (q := (y, _)) (Real.toNNReal_pos.2 (div_pos one_pos (Real.sqrt_pos.2 (B.liftQ_pos ha hya hyd))))
    · rw [F1 hy]; exact Susp.dir_mk_of_pos (q := (y, _)) (hr0 y hy)
  · have step : ∀ {y z}, ExtStep B.toSingular (sTwo B.toSingular) ε y z → Joined B κ (F y) (F z) := by
      intro y z h
      cases h with
      | leaf h =>
        have := isoLeafRel_regDeSitter hε h.isoLeafRel
        rw [F2 this.1, F2 this.2]; exact joined_of_leaf hκ hε h
      | enter hx h => rw [F2 (mem_reg_of_futureEnd hε h), F1 hx]; exact hr1 _ hx _ h
      | leave hx h => rw [F2 (mem_reg_of_pastEnd hε h), F1 hx]; exact hr2 _ hx _ h
    induction h with
    | single h => exact step h
    | tail _ h ih => exact ih.trans hκ (step h)

/-- A closed continued leaf is a closed causal curve in the sense of `bbslem:CTC`, `κ ≤ 0`, with its two points: `y` regular and
`x ∈ S₂` with `y ⇝ x ⇝ y` are on one extended closed causal curve of `Σ`, which starts at `y`. -/
theorem exists_extCCC_through [T2Space S] (hB : IsLiftedSingularHSSurface S B) (hκ : κ ≤ 0) (hε : ε ^ 2 = 1)
    (hy : y ∈ B.toSingular.regDeSitter) (hx : x ∈ sTwo B.toSingular) (h₁ : ExtRel B.toSingular ε y x) (h₂ : ExtRel B.toSingular ε x y) :
    ∃ σ : ℝ → S, B.IsExtClosedCausalCurve κ σ ∧ σ 0 = y ∧ ∃ s ∈ Icc (0 : ℝ) 1, σ s = x := by
  obtain ⟨F, hF, hJ⟩ := exists_section (κ := κ) hB hκ hε
  obtain ⟨Γ₁, hΓ₁, hO₁, h10, h11⟩ := hJ _ _ h₁
  obtain ⟨Γ₂, hΓ₂, hO₂, h20, h21⟩ := hJ _ _ h₂
  have hΓ := CauchyPrinted.isCurve_concat (isKInvariant_kle κ) (isLocTrans_kle_of_nonpos hκ) hΓ₁ hΓ₂ (h11.trans h20.symm)
  set Γ := concatPath Γ₁ Γ₂ with hdef
  have hO : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∉ (Susp.O : Set (Susp S)) := fun s hs => by
    by_cases h : s ≤ 1 / 2
    · rw [hdef, concatPath_of_le h]; exact hO₁ _ ⟨by linarith [hs.1], by linarith⟩
    · rw [hdef, concatPath_of_lt (not_le.1 h)]; exact hO₂ _ ⟨by linarith, by linarith [hs.2]⟩
  have e0 : Γ 0 = F y := by rw [hdef, concatPath_zero, h10]
  have e1 : Γ 1 = F y := by rw [hdef, concatPath_one, h21]
  have eh : Γ (1 / 2) = F x := by rw [hdef, concatPath_half, h11]
  have hyx : y ≠ x := by
    rintro rfl
    obtain ⟨L, _, C, hC, -⟩ := hx; exact LeafSink.notMem_regDeSitter_of_isApexLink hC hy
  have hdx : (F x).dir = x := hF x (Or.inr hx)
  have hdy : (F y).dir = y := hF y (Or.inl hy)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have mh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcl : (B.kSuspStructure κ).IsClosedCurve (KLe κ) Γ := ⟨hΓ, e0.trans e1.symm, 0, m0, 1 / 2, mh, fun h => hyx (by
    have := congrArg Susp.dir h; rwa [e0, eh, hdx, hdy] at this)⟩
  refine ⟨fun s => (Γ s).dir, B.isExtClosedCausalCurve_dir_of_meets_ray hB κ hcl hO ⟨1 / 2, mh, ?_⟩, by simp only [e0, hdy],
    1 / 2, mh, by simp only [eh, hdx]⟩
  rw [eh, hdx]; exact sTwo_subset_sing hx

/-- **The theorem: a closed continued leaf is a closed causal curve** in the sense of `bbslem:CTC` (l.1066–1071; DEC-331 (d), DEC-333 (c)):
`Σ` a lifted singular HS-surface, `ε = ±1`, any `K`, every `κ ≤ 0`. -/
theorem hasExtCCC_of_hasClosedExtLeafIn (hB : IsLiftedSingularHSSurface S B) (hκ : κ ≤ 0) (hε : ε ^ 2 = 1) {K : Set S}
    (h : HasClosedExtLeafIn B.toSingular ε K) : B.HasExtCCC κ := by
  haveI := hB.1.t2Space
  obtain ⟨y, -, hy, x, hx, h₁, h₂⟩ := h
  obtain ⟨σ, hσ, -⟩ := exists_extCCC_through (κ := κ) hB hκ hε hy hx h₁ h₂
  exact ⟨σ, hσ⟩

/-- `T` contains an extended closed causal curve. -/
def HasExtCCCIn (B : LiftedSingularHSStructure S) (κ : ℝ) (T : Set S) : Prop :=
  ∃ σ : ℝ → S, B.IsExtClosedCausalCurve κ σ ∧ ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ T

theorem continuousOn_of_ext {σ : ℝ → S} (h : B.IsExtClosedCausalCurve κ σ) : ContinuousOn σ (Icc 0 1) := by
  obtain ⟨Γ, hΓ, hO, hd⟩ := B.isClosedCurve_of_isExtClosedCausalCurve κ h
  exact (LiftedSingularHSStructure.continuousOn_dir_comp hΓ.1.1 hO).congr fun s hs => (hd s hs).symm

/-- An extended closed causal curve that meets a de Sitter region stays in it. -/
theorem mem_region_of_ext (hB : IsLiftedSingularHSSurface S B) {σ : ℝ → S} (h : B.IsExtClosedCausalCurve κ σ) {T : Set S}
    (hT : T ∈ B.toSingular.dsRegions) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (h0 : σ s₀ ∈ T) : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ T := by
  obtain ⟨t, -, rfl⟩ := hT
  rw [connectedComponentIn_eq h0]
  exact fun s hs => (isPreconnected_Icc.image σ (continuousOn_of_ext h)).subset_connectedComponentIn (mem_image_of_mem σ hs₀)
    (image_subset_iff.2 (h.mem_dsPart hB)) (mem_image_of_mem σ hs)

/-- **`Σ` has an extended closed causal curve iff some de Sitter region contains one.** -/
theorem hasExtCCC_iff_region (hB : IsLiftedSingularHSSurface S B) :
    B.HasExtCCC κ ↔ ∃ T ∈ B.toSingular.dsRegions, HasExtCCCIn B κ T := by
  constructor
  · rintro ⟨σ, hσ⟩
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h0 := hσ.mem_dsPart hB 0 m0
    have hT : connectedComponentIn B.toSingular.dsPart (σ 0) ∈ B.toSingular.dsRegions := ⟨_, h0, rfl⟩
    exact ⟨_, hT, σ, hσ, mem_region_of_ext hB hσ hT m0 (mem_connectedComponentIn h0)⟩
  · rintro ⟨T, -, σ, hσ, -⟩; exact ⟨σ, hσ⟩

/-- **The theorem on one de Sitter region**: if `T` contains a closed continued leaf, `T` contains an extended closed causal curve. -/
theorem hasExtCCCIn_of_hasClosedExtLeafIn (hB : IsLiftedSingularHSSurface S B) (hκ : κ ≤ 0) (hε : ε ^ 2 = 1) {T : Set S}
    (hT : T ∈ B.toSingular.dsRegions) (h : HasClosedExtLeafIn B.toSingular ε T) : HasExtCCCIn B κ T := by
  haveI := hB.1.t2Space
  obtain ⟨y, hyT, hy, x, hx, h₁, h₂⟩ := h
  obtain ⟨σ, hσ, h0, -⟩ := exists_extCCC_through (κ := κ) hB hκ hε hy hx h₁ h₂
  exact ⟨σ, hσ, mem_region_of_ext hB hσ hT ⟨le_rfl, zero_le_one⟩ (h0 ▸ hyT)⟩

end Main

/-! ## 6. The BTZ-like points are on no extended closed causal curve -/

section BTZ

/-- The time inequality in `KLe κ`, `κ ≤ 0`. -/
theorem time_of_kle {κ : ℝ} (hκ : κ ≤ 0) {q q' : KAmb 2} (h : KLe κ q q') : 0 ≤ q.1 * q'.2.1 - q'.1 * q.2.1 := by
  have := h.2.2
  rw [kTime, if_pos hκ] at this
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this
  nlinarith

/-- **No step from the ray over `p` to the past of `p`, nor from its future to it**: `p ∈ dS²`, `W` a direction at `p`, future
(`η = 1`) or past (`η = −1`) time-like. -/
theorem kle_ray_false {κ η : ℝ} (hκ : κ ≤ 0) {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) {W : 𝕄}
    (hW : Causal.Flat.IsFutureTimelike (η • perpLin p W)) {r α β : ℝ} (hβ : 0 < β) :
    (η = -1 → ¬ KLe κ (kStraight κ (r • (p : 𝕄))) (kStraight κ (α • (p : 𝕄) + β • W))) ∧
      (η = 1 → ¬ KLe κ (kStraight κ (α • (p : 𝕄) + β • W)) (kStraight κ (r • (p : 𝕄)))) := by
  obtain ⟨A, -, hA⟩ := HS.exists_smul_deSitterBase (d := 2) le_rfl hp
  obtain ⟨c, hc, h1⟩ := HS.exists_coe_smul A⁻¹ p
  rw [show A⁻¹ • p = _ from inv_smul_eq_iff.2 hA.symm] at h1
  set A' : 𝕄 ≃ₗ[ℝ] 𝕄 := ((A⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) with hA'
  have hp0 : (A' (p : 𝕄)).1 = 0 := by
    have h3 := congrArg Prod.fst h1
    rw [show ((HS.base (d := 2) (by omega) .deSitter : HS 2) : 𝕄).1 = 0 from rfl, Prod.smul_fst, smul_eq_mul] at h3
    exact (mul_eq_zero.1 h3.symm).resolve_left hc.ne'
  have hq := minkQ_pos_of_mem_deSitter hp
  have hW1 : 0 < η * (Causal.Flat.minkQ (p : 𝕄) * (A' W).1) := by
    have h2 := ((Causal.Flat.lorentz.isFutureTimelike_apply_iff (A⁻¹).2).2 hW).1
    rw [perpLin_apply] at h2
    change 0 < (A' _).1 at h2
    rw [map_smul, map_sub, map_smul, map_smul] at h2
    simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul, hp0, mul_zero, sub_zero] at h2
    exact h2
  have hk : ∀ u u' : 𝕄, KLe κ (kStraight κ u) (kStraight κ u') → KLe κ (kStraight κ (A' u)) (kStraight κ (A' u')) := by
    intro u u' h
    rw [hA', kStraight_lorentz κ (A⁻¹).2, kStraight_lorentz κ (A⁻¹).2]
    exact (isKInvariant_kle κ (kLinGroup κ 2 A⁻¹) _ _ (kE_subset κ (kStraight_mem_kE κ u))).2 h
  have ht : ∀ v : ℝ, (A' (v • (p : 𝕄))).1 = 0 := fun v => by rw [map_smul, Prod.smul_fst, hp0, smul_zero]
  have hu : (A' (α • (p : 𝕄) + β • W)).1 = β * (A' W).1 := by
    rw [map_add, map_smul, map_smul]; simp [hp0]
  have hX : 0 < kStrX (κ * Causal.Flat.minkQ (A' (r • (p : 𝕄)))) := by
    have h3 : Causal.Flat.minkQ (A' (r • (p : 𝕄))) = r ^ 2 * Causal.Flat.minkQ (p : 𝕄) := by
      rw [hA', Causal.Flat.lorentz.minkQ_apply (A⁻¹).2, Causal.Flat.minkQ_smul]
    have h4 : κ * Causal.Flat.minkQ (A' (r • (p : 𝕄))) ≤ 0 := by
      rw [h3]; exact mul_nonpos_of_nonpos_of_nonneg hκ (by positivity)
    rw [kStrX_of_nonpos h4]; exact Real.sqrt_pos.2 (by linarith)
  have hM := kStrM_pos (κ * Causal.Flat.minkQ (A' (α • (p : 𝕄) + β • W)))
  constructor
  · rintro rfl h
    have := time_of_kle hκ (hk _ _ h)
    simp only [kStraight, Prod.smul_fst, smul_eq_mul, ht, hu, mul_zero, sub_zero] at this
    have h5 : (A' W).1 < 0 := by nlinarith
    nlinarith [mul_pos hX (mul_pos hM hβ)]
  · rintro rfl h
    have := time_of_kle hκ (hk _ _ h)
    simp only [kStraight, Prod.smul_fst, smul_eq_mul, ht, hu, mul_zero, zero_sub] at this
    have h5 : 0 < (A' W).1 := by nlinarith
    nlinarith [mul_pos hX (mul_pos hM hβ)]

/-- The developed directions at a BTZ-like point are time-like, all past (`.btzFuture`) or all future (`.btzPast`). -/
theorem vlift_timelike {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)
    (hC : C.HasType .btzPast ∨ C.HasType .btzFuture) :
    ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ ∀ s, Causal.Flat.IsFutureTimelike (η • perpLin C.pt (Δ.vlift s)) := by
  have key : ∀ (η : ℝ) (s : ℝ), Causal.Flat.IsFutureTimelike (η • dsProj C.pt (Δ.d s)) → Causal.Flat.IsFutureTimelike (η • perpLin C.pt (Δ.vlift s)) := by
    intro η s h
    have hv := Δ.tpMk_vlift_ne s
    rwa [← Δ.dirOf_vlift, dsProj_dirOf C.pt hv, smul_comm, HS.isFutureTimelike_smul_iff (inv_pos.2 (norm_pos_iff.2 hv))] at h
  rcases hC with hC | hC
  · exact ⟨1, Or.inl rfl, fun s => key 1 s ((Δ.dirs_btzPast hC).1 s)⟩
  · exact ⟨-1, Or.inr rfl, fun s => key (-1) s ((Δ.dirs_btzFuture hC).1 s)⟩

/-- A closed curve that stays at `x` for a while after each passage at `x` is constant if it passes there. -/
theorem const_of_right {S : Type*} [TopologicalSpace S] [T1Space S] {f : ℝ → S} {x : S} (hc : ContinuousOn f (Icc 0 1)) (h01 : f 0 = f 1)
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, f s = x → ∃ δ > 0, ∀ u ∈ parWin s δ, s < u → f u = x) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (h0 : f s₀ = x) :
    ∀ s ∈ Icc (0 : ℝ) 1, f s = x := by
  have key : ∀ s₀ ∈ Icc (0 : ℝ) 1, f s₀ = x → ∀ s ∈ Icc (0 : ℝ) 1, s₀ ≤ s → f s = x := by
    intro s₀ hs₀ h0 s hs hss
    have := Icc_subset_of_step {u | u < s₀ ∨ f u = x} ?_ ?_ ?_ hs
    · exact this.resolve_left (not_lt.2 hss)
    · rcases hs₀.1.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr (h ▸ h0)
    · rintro t ht (h | h)
      · exact ⟨s₀ - t, by linarith, fun u _ _ hu => Or.inl (by linarith)⟩
      · obtain ⟨δ, hδ, hw⟩ := hr t ht h
        refine ⟨δ, hδ, fun u hu htu hut => Or.inr ?_⟩
        rcases htu.eq_or_lt with rfl | hlt
        · exact h
        · exact hw u ⟨⟨by linarith, hut⟩, hu⟩ hlt
    · intro t ht hlim
      rcases lt_trichotomy t s₀ with h | rfl | h
      · exact Or.inl h
      · exact Or.inr h0
      · right
        have hcl : t ∈ closure (Ioo s₀ t) := by rw [closure_Ioo h.ne]; exact ⟨h.le, le_rfl⟩
        have hsub : Ioo s₀ t ⊆ Icc 0 1 := fun u hu => ⟨hs₀.1.trans hu.1.le, hu.2.le.trans ht.2⟩
        have h2 := (hc t ⟨ht.1.le, ht.2⟩).mono hsub |>.mem_closure_image hcl
        have h3 : f '' Ioo s₀ t ⊆ {x} := by
          rintro _ ⟨u, hu, rfl⟩
          exact (hlim u ⟨hs₀.1.trans hu.1.le, hu.2⟩).resolve_left (not_lt.2 hu.1.le)
        simpa using closure_mono h3 h2
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact fun s hs => key 0 m0 (h01.trans (key s₀ hs₀ h0 1 m1 hs₀.2)) s hs hs.1

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {κ : ℝ} {x : S}

/-- **An extended closed causal curve does not pass through a BTZ-like point**: near one the causal curves only arrive
(`.btzFuture`) or only leave (`.btzPast`). -/
theorem ne_of_isBTZLikeAt (hB : IsLiftedSingularHSSurface S B) (hκ : κ ≤ 0) {σ : ℝ → S} (h : B.IsExtClosedCausalCurve κ σ)
    (hx : B.toSingular.IsBTZLikeAt x) : ∀ s ∈ Icc (0 : ℝ) 1, σ s ≠ x := by
  haveI := hB.1.t2Space
  obtain ⟨L₀, _, C₀, hC₀, ht⟩ := hx
  have hxs : x ∈ B.sing := hC₀.mem_sing
  obtain ⟨L, _, C, Δ, φ, hxφ, hφ, hN, hl⟩ := exists_model_north hB hxs
  have ht' : C.HasType .btzPast ∨ C.HasType .btzFuture := by
    simp only [GammaLinkCircle.hasType_iff] at ht ⊢
    rwa [hl.linkType_eq hC₀] at ht
  have hp := (GammaLinkCircle.btz_data ht').1
  obtain ⟨η, hη, hW⟩ := vlift_timelike Δ ht'
  have hcσ := continuousOn_of_ext h
  obtain ⟨r, hrc, hr, hr01, hc, hσ01, s₁, hs₁, s₂, hs₂, hne⟩ := h
  have hψ := hφ.kSusp_isIso κ
  -- the clause at a passage at `x`
  have key : ∀ s ∈ Icc (0 : ℝ) 1, σ s = x → ∃ δ > 0, ∀ u ∈ parWin s δ, σ u = x ∨ ((η = -1 → ¬ s < u) ∧ (η = 1 → ¬ u < s)) := by
    intro s hs hsx
    have hrs : (0 : ℝ≥0) < (r s).toNNReal := Real.toNNReal_pos.2 (hr s hs)
    have hsA : Susp.mk (σ s, (r s).toNNReal) ∈ (B.kSuspStructure κ).sing := B.mk_mem_kSuspSing κ (hsx ▸ hxs) _
    obtain ⟨-, -, -, -, -, L', tL', C', Δ', -, -, -, hv⟩ := B.isSingLinePoint_of_notMem_O κ hB hsA (Susp.notMem_O_iff.2 hrs)
    have hcl := hc.2.2 s hs ⟨hsA, L', tL', C', Δ', hv⟩
    obtain ⟨ε, hε, hw⟩ := CauchyPrinted.lineClause_in_model hψ (isKInvariant_kle κ) hs (hc.1 s hs) hsA
      ⟨(σ s, (r s).toNNReal), ⟨hsx ▸ hxφ, hrs⟩, rfl⟩ hcl
    have hev : ∀ᶠ z in 𝓝 (σ s), z ∈ φ.source ∧ BiSusp.ht (φ z) < Real.pi := by
      have hxφ' : σ s ∈ φ.source := hsx ▸ hxφ
      refine (show ∀ᶠ z in 𝓝 (σ s), z ∈ φ.source from φ.open_source.mem_nhds hxφ').and
        ((BiSusp.continuous_ht.continuousAt.comp (φ.continuousAt hxφ')).eventually (gt_mem_nhds ?_))
      show BiSusp.ht (φ (σ s)) < Real.pi
      rw [hsx, hN]; exact Real.pi_pos
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hcσ s hs).preimage_mem_nhdsWithin hev)
    refine ⟨min ε δ, lt_min hε hδ, fun u hu => ?_⟩
    have hue : u ∈ parWin s ε := ⟨⟨by linarith [hu.1.1, min_le_left ε δ], by linarith [hu.1.2, min_le_left ε δ]⟩, hu.2⟩
    obtain ⟨hu1, hu2⟩ := hball (show u ∈ Metric.ball s δ ∩ Icc 0 1 from ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1.1, min_le_right ε δ], by linarith [hu.1.2, min_le_right ε δ]⟩, hu.2⟩)
    by_cases hux : σ u = x
    · exact Or.inl hux
    right
    have hru : (0 : ℝ≥0) < (r u).toNNReal := Real.toNNReal_pos.2 (hr u hu.2)
    have h0 : BiSusp.ht (φ (σ u)) ≠ 0 := fun h0 => hux (φ.injOn hu1 hxφ (by
      haveI := C.nonempty
      rw [hN, BiSusp.eq_north_of_ht h0]; exact (BiSusp.eq_north_of_ht (x := C.apexNorth) rfl).symm))
    obtain ⟨τ, t, hτ⟩ := BiSusp.mk_surjective (φ (σ u))
    rw [← hτ, BiSusp.ht_mk] at h0 hu2
    have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h0)
    set y : Susp (BiSusp L) := Susp.mk (φ (σ u), (r u).toNNReal) with hy
    have hyr : y ∉ (Δ.liftedSusp.kSuspStructure κ).sing := fun hs' => by
      have := (Δ.liftedSusp.mk_mem_kSuspSing_iff (q := (φ (σ u), (r u).toNNReal)) hru).1 hs'
      rcases this with h1 | h1
      · exact h0 (by rw [← hτ] at h1; exact h1)
      · exact hu2.ne (by rw [← hτ] at h1; exact h1)
    obtain ⟨e, he, hye⟩ := (Δ.liftedSusp.kSuspStructure κ).exists_chart hyr
    obtain ⟨g, s', -, hg⟩ := Δ.exists_kLin_chart_eq he hye
    have hβ : 0 < pageB y := by
      rw [hy, ← hτ, pageB_mk]; exact mul_pos (NNReal.coe_pos.2 hru) (Real.sin_pos_of_pos_of_lt_pi ht0 hu2)
    set z : Susp (BiSusp L) := Susp.mk (φ (σ s), (r s).toNNReal) with hz
    have hzs : z ∈ (Δ.liftedSusp.kSuspStructure κ).sing := Δ.liftedSusp.mk_mem_kSuspSing κ
      (by rw [hsx, hN]; exact apexNorth_mem_poles C) _
    have hlz : C.lineVal κ z = kStraight κ (pageA z • (C.pt : 𝕄)) := rfl
    have hs0 : s ∈ parWin s ε := ⟨⟨by linarith, by linarith⟩, hs⟩
    have hn := kle_ray_false (κ := κ) hκ hp (hW s') (r := pageA z) (α := pageA y) hβ
    have hdy : Δ.IsDevVal κ y (e y : KAmb 2) := Or.inl ⟨hyr, e, he, hye, rfl⟩
    have hdz : Δ.IsDevVal κ z (C.lineVal κ z) := Or.inr ⟨hzs, rfl⟩
    have hfix := kLin_lineVal κ g z
    refine ⟨fun h1 hlt => hn.1 h1 ?_, fun h1 hlt => hn.2 h1 ?_⟩
    · have hk := hw s hs0 u hue hlt (Or.inl hsA) _ _ hdz hdy
      have := (isKInvariant_kle κ (kLinGroup κ 2 (g : Causal.Flat.lorentz 2)) _ _ (IsDevVal.mem Δ hdz).1).2 hk
      rw [← hlz, ← hg, ← hfix]; exact this
    · have hk := hw u hue s hs0 hlt (Or.inr hsA) _ _ hdy hdz
      have := (isKInvariant_kle κ (kLinGroup κ 2 (g : Causal.Flat.lorentz 2)) _ _ (IsDevVal.mem Δ hdy).1).2 hk
      rw [← hlz, ← hg, ← hfix]; exact this
  intro s₀ hs₀ h0
  have hall : ∀ s ∈ Icc (0 : ℝ) 1, σ s = x := by
    rcases hη with h1 | h1
    · have hflip : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have := const_of_right (f := fun s => σ (1 - s)) (x := x) (hcσ.comp (by fun_prop) hflip) (by simp [hσ01])
        (fun s hs hsx => by
          obtain ⟨δ, hδ, hw⟩ := key (1 - s) (hflip s hs) hsx
          exact ⟨δ, hδ, fun u hu hlt => (hw (1 - u) ⟨⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩, hflip u hu.2⟩).resolve_right
            fun h' => h'.2 h1 (by linarith)⟩) (hflip s₀ hs₀) (by simp [h0])
      intro s hs
      have := this (1 - s) (hflip s hs)
      simpa using this
    · exact const_of_right hcσ hσ01 (fun s hs hsx => by
        obtain ⟨δ, hδ, hw⟩ := key s hs hsx
        exact ⟨δ, hδ, fun u hu hlt => (hw u hu).resolve_right fun h' => h'.1 h1 hlt⟩) hs₀ h0
  exact hne ((hall s₁ hs₁).trans (hall s₂ hs₂).symm)

/-- **On a causal `Σ` an extended closed causal curve meets `𝒮` in `S₂` only.** -/
theorem mem_sTwo_of_ext (hB : IsLiftedSingularHSSurface S B) (hκ : κ ≤ 0) (hc : B.toSingular.IsCausal) {σ : ℝ → S}
    (h : B.IsExtClosedCausalCurve κ σ) : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ B.sing → σ s ∈ sTwo B.toSingular := fun s hs hσ =>
  (MisnerNear.sing_of_isCausal hc _ hσ (h.mem_dsPart hB s hs)).resolve_left fun hb => ne_of_isBTZLikeAt hB hκ h hb s hs rfl

/-- **Without space-like point of degree `2` the two notions of closed causal curve agree** on a causal `Σ`: there is none of either kind. -/
theorem no_extCCC_of_sTwo_eq_empty (hB : IsLiftedSingularHSSurface S B) (hκ : κ ≤ 0) (hc : B.toSingular.IsCausal)
    (h2 : sTwo B.toSingular = ∅) : ¬ B.HasExtCCC κ := by
  rintro ⟨σ, hσ⟩
  refine hc.2 ((B.hasExtRegCCC_iff_hasCCC κ).1 ⟨σ, hσ, fun s hs h => ?_⟩)
  have := mem_sTwo_of_ext hB hκ hc hσ s hs h
  rw [h2] at this; exact this

end BTZ

/-! ## 7. In `𝔢(L)`, `p ∈ dS²`, no extended closed causal curve passes through `± p̄` -/

section Suspension

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {κ : ℝ}

theorem eq_zero_of_add {x y : 𝕄} (hx : Causal.Flat.IsFutureCausal x) (hy : Causal.Flat.IsFutureCausal y) (h : x + y = 0) : x = 0 := by
  have h1 : x.1 + y.1 = 0 := by have := congrArg Prod.fst h; simpa using this
  have h2 := norm_snd_le_of_isFutureCausal hx
  have h3 : x.1 = 0 := by linarith [hx.1, hy.1]
  exact Prod.ext h3 (norm_le_zero_iff.1 (by rw [← h3]; exact h2))

/-- `z` is in the causal future of `p` or of `−p` in `dS²`. -/
def After (p z : HS 2) : Prop := ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ Causal.Flat.IsFutureCausal (dsHat z - η • dsHat p)

theorem After.step {p z z' : HS 2} (h : After p z) (h' : Causal.Flat.IsFutureCausal (dsHat z' - dsHat z)) : After p z' := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, by simpa using isFutureCausal_add h' h⟩

/-- From the causal future of `± p`, `± p` left out, no future causal chord goes to `± p`. -/
theorem After.no_chord_to {p z : HS 2} (hp : p ∈ HS.piece 2 .deSitter) (h : After p z) (hz : ∀ η : ℝ, dsHat z ≠ η • dsHat p) {η : ℝ}
    (hη : η = 1 ∨ η = -1) : ¬ Causal.Flat.IsFutureCausal (η • dsHat p - dsHat z) := by
  intro h'
  obtain ⟨η', hη', h⟩ := h
  have hs := isFutureCausal_add h h'
  by_cases he : η' = η
  · subst he
    exact hz η' (sub_eq_zero.1 (eq_zero_of_add h h' (by abel)))
  · have h1 : dsHat z - η' • dsHat p + (η • dsHat p - dsHat z) = (η - η') • dsHat p := by module
    rw [h1] at hs
    have h2 := hs.2
    rw [Causal.Flat.minkQ_smul, minkQ_dsHat hp, mul_one] at h2
    exact he (by nlinarith [sq_nonneg (η - η')])

/-- `dsHat` of a chart value, read on a lift. -/
theorem dsHat_chart {S : Type*} [TopologicalSpace S] {a : LiftedChart S} {y : S} (hy : y ∈ a.chart.source) {r : ℝ} (hr : 0 < r) :
    (√(Causal.Flat.minkQ (r • a.lift y)))⁻¹ • (r • a.lift y) = dsHat (a.chart y) := by
  have hn : 0 < ‖a.lift y‖ := norm_pos_iff.2 (a.lift_ne y hy)
  symm
  refine dsHat_of_coe_eq (c := (r * ‖a.lift y‖)⁻¹) (by positivity) ?_
  have h := a.lift_eq y hy
  generalize ‖a.lift y‖ = m at h hn
  rw [h, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (by positivity), one_smul]

theorem dsHat_pole (p : HS 2) {r η : ℝ} (hr : 0 < r) (hη : η = 1 ∨ η = -1) :
    (√(Causal.Flat.minkQ ((r * η) • (p : 𝕄))))⁻¹ • ((r * η) • (p : 𝕄)) = η • dsHat p := by
  have h1 : (r * η) ^ 2 = r ^ 2 := by rcases hη with rfl | rfl <;> ring
  rw [Causal.Flat.minkQ_smul, h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le, dsHat, smul_smul, smul_smul, mul_inv]
  congr 1
  field_simp

/-- A chart value of a regular de Sitter point is not `± p`. -/
theorem dsHat_ne (Δ : C.DevData) {a : LiftedChart (BiSusp L)} (ha : a ∈ Δ.liftedAtlas) {y : BiSusp L}
    (hy : y ∈ a.chart.source) (hd : a.chart y ∈ HS.piece 2 .deSitter) (η : ℝ) : dsHat (a.chart y) ≠ η • dsHat C.pt := by
  intro h
  have hy1 : Susp.mk (y, 1) ∈ (a.kConeChart 0).source := by
    rw [LiftedChart.kConeChart_source]; exact ⟨(y, 1), ⟨hy, show (0 : ℝ≥0) < 1 from one_pos⟩, rfl⟩
  have hq := (Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter hd)).ne'
  refine Δ.notMem_line_of_mem_atlas (κ := 0) ha hy1
    (‖a.lift y‖ * (√(Causal.Flat.minkQ ((a.chart y : HS 2) : 𝕄)) * (η * (√(Causal.Flat.minkQ (C.pt : 𝕄)))⁻¹))) ?_
  have h1 : ((a.chart y : HS 2) : 𝕄) = √(Causal.Flat.minkQ ((a.chart y : HS 2) : 𝕄)) • dsHat (a.chart y) := by
    rw [dsHat, smul_smul, mul_inv_cancel₀ hq, one_smul]
  rw [LiftedChart.radial_mk]
  simp only [NNReal.coe_one, one_smul]
  have h2 := a.lift_eq y hy
  generalize ‖a.lift y‖ = m at h2 ⊢
  rw [h, dsHat] at h1
  rw [h2]
  generalize √(Causal.Flat.minkQ ((a.chart y : HS 2) : 𝕄)) = k at h1 ⊢
  rw [h1, smul_smul, smul_smul, smul_smul, mul_assoc, mul_assoc]

variable (Δ) in
/-- The regular de Sitter points of `𝔢(L)` read in the causal future of `± p`. -/
def FutPole (y : BiSusp L) : Prop :=
  ∃ a ∈ Δ.liftedAtlas, y ∈ a.chart.source ∧ a.chart y ∈ HS.piece 2 .deSitter ∧ After C.pt (a.chart y)

theorem FutPole.chart (hp : C.pt ∈ HS.piece 2 .deSitter) {y : BiSusp L} (h : FutPole Δ y) {a : LiftedChart (BiSusp L)} (ha : a ∈ Δ.liftedAtlas)
    (hy : y ∈ a.chart.source) : a.chart y ∈ HS.piece 2 .deSitter ∧ After C.pt (a.chart y) := by
  obtain ⟨b, hb, hyb, hd, η, hη, h⟩ := h
  have hm : ∀ {c : LiftedChart (BiSusp L)}, c ∈ Δ.liftedAtlas → c.chart ∈ Δ.suspAtlas := fun hc => by
    rw [← Δ.chart_image_liftedAtlas]; exact mem_image_of_mem _ hc
  obtain ⟨g, hg⟩ := Δ.suspAtlas_eventually_eq_smul (hm hb) (hm ha) ⟨hyb, hy⟩
  rw [hg.self_of_nhds]
  refine ⟨(HS.smul_mem_piece_iff _).2 hd, η, hη, ?_⟩
  have h1 : dsHat C.pt = ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (dsHat C.pt) := by
    rw [← dsHat_smul _ hp, gammaP_smul_pt]
  rw [dsHat_smul _ hd, h1, ← map_smul, ← map_sub, Causal.Flat.lorentz.isFutureCausal_apply_iff (g : Causal.Flat.lorentz 2).2]
  exact h

theorem FutPole.notMem_poles {y : BiSusp L} (h : FutPole Δ y) : y ∉ BiSusp.poles L := by
  obtain ⟨a, ha, hy, -⟩ := h
  exact LiftedSingularHSStructure.notMem_sing_of_mem_chart (B := Δ.liftedSusp) ha hy

/-- **In `𝔢(L)`, `p ∈ dS²`, an extended closed causal curve does not pass through `p̄` nor `−p̄`** (every `κ`, every type of link): after such
a passage it is in the causal future of `± p`, which it does not leave, and from which it does not go to `± p̄`. -/
theorem notMem_poles_of_ext (hp : C.pt ∈ HS.piece 2 .deSitter) {σ : ℝ → BiSusp L} (h : Δ.liftedSusp.IsExtClosedCausalCurve κ σ) :
    ∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ BiSusp.poles L := by
  haveI := C.t2Space_susp
  have hB := Δ.isLiftedSingularHSSurface
  have hds := h.mem_dsPart hB
  have hcσ := continuousOn_of_ext h
  obtain ⟨r, hrc, hr, hr01, hc, hσ01, s₁, hs₁, s₂, hs₂, hne⟩ := h
  have hrN : ∀ s ∈ Icc (0 : ℝ) 1, (0 : ℝ≥0) < (r s).toNNReal := fun s hs => Real.toNNReal_pos.2 (hr s hs)
  have hrC : ∀ s ∈ Icc (0 : ℝ) 1, (((r s).toNNReal : ℝ≥0) : ℝ) = r s := fun s hs => Real.coe_toNNReal _ (hr s hs).le
  -- a chart at a regular parameter
  have hch : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ BiSusp.poles L → ∃ a ∈ Δ.liftedAtlas, σ s ∈ a.chart.source := fun s _ hs' =>
    LiftedSingularHSStructure.exists_atlas_of_notMem_sing (B := Δ.liftedSusp) hs'
  have hdS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ Δ.liftedAtlas, σ s ∈ a.chart.source → a.chart (σ s) ∈ HS.piece 2 .deSitter := fun s hs a ha hy => by
    have hns : σ s ∉ Δ.liftedSusp.toSingular.sing := LiftedSingularHSStructure.notMem_sing_of_mem_chart (B := Δ.liftedSusp) ha hy
    rcases hds s hs with h' | ⟨L', _, C', hC', -⟩
    · exact ((Δ.liftedSusp.toSingular.mem_regDeSitter_iff).1 h').2 _ ⟨a, ha, rfl⟩ hy
    · exact absurd hC'.mem_sing hns
  have hposQ : ∀ {a : LiftedChart (BiSusp L)} {y : BiSusp L} {ρ : ℝ}, y ∈ a.chart.source → a.chart y ∈ HS.piece 2 .deSitter → 0 < ρ →
      0 < Causal.Flat.minkQ (ρ • a.lift y) := fun {a y ρ} hy hd hρ => by
    have hn : 0 < ‖a.lift y‖ := norm_pos_iff.2 (a.lift_ne y hy)
    rw [Causal.Flat.minkQ_smul, a.lift_eq y hy, Causal.Flat.minkQ_smul]
    have := minkQ_pos_of_mem_deSitter hd
    positivity
  -- (i) at a pole
  have pole : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ BiSusp.poles L → ∃ δ > 0, ∀ u ∈ parWin s δ, σ u ∉ BiSusp.poles L →
      (s < u → FutPole Δ (σ u)) ∧ (u < s → ¬ FutPole Δ (σ u)) := by
    intro s hs hsp
    have hsA : Susp.mk (σ s, (r s).toNNReal) ∈ (Δ.liftedSusp.kSuspStructure κ).sing := Δ.liftedSusp.mk_mem_kSuspSing κ hsp _
    obtain ⟨-, -, -, -, -, L', tL', C', Δ', -, -, -, hv⟩ := Δ.liftedSusp.isSingLinePoint_of_notMem_O κ hB hsA (Susp.notMem_O_iff.2 (hrN s hs))
    obtain ⟨ε, hε, hw⟩ := CauchyPrinted.lineClause_in_model (Δ.liftedSusp.kSuspStructure κ).isIso_refl (isKInvariant_kle κ) hs (hc.1 s hs) hsA
      trivial (hc.2.2 s hs ⟨hsA, L', tL', C', Δ', hv⟩)
    obtain ⟨η, hη, hpA⟩ : ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ pageA (Susp.mk (σ s, (r s).toNNReal)) = r s * η := by
      rw [pageA_mk_eq, hrC s hs]
      rcases hsp with h0 | h0
      · exact ⟨1, Or.inl rfl, by rw [h0, Real.cos_zero]⟩
      · exact ⟨-1, Or.inr rfl, by rw [h0, Real.cos_pi]⟩
    have hdz : Δ.IsDevVal κ (Susp.mk (σ s, (r s).toNNReal)) (kStraight κ ((r s * η) • (C.pt : 𝕄))) :=
      Or.inr ⟨hsA, by rw [GammaLinkCircle.lineVal, hpA]⟩
    have hQp : 0 < Causal.Flat.minkQ ((r s * η) • (C.pt : 𝕄)) := by
      have h1 : 0 < (r s * η) ^ 2 := by have := hr s hs; rcases hη with rfl | rfl <;> nlinarith
      rw [Causal.Flat.minkQ_smul]; exact mul_pos h1 (minkQ_pos_of_mem_deSitter hp)
    have hs0 : s ∈ parWin s ε := ⟨⟨by linarith, by linarith⟩, hs⟩
    refine ⟨ε, hε, fun u hu hup => ?_⟩
    obtain ⟨a, ha, hya⟩ := hch u hu.2 hup
    have hd := hdS u hu.2 a ha hya
    have hQ := hposQ hya hd (hr u hu.2)
    have hdy : Δ.IsDevVal κ (Susp.mk (σ u, (r u).toNNReal)) (kStraight κ (r u • a.lift (σ u))) := by
      refine Or.inl ⟨Δ.liftedSusp.mk_notMem_kSuspSing κ (hrN u hu.2) hup, a.kConeChart κ, mem_image_of_mem _ ha, ?_, ?_⟩
      · rw [LiftedChart.kConeChart_source]; exact ⟨(σ u, (r u).toNNReal), ⟨hya, hrN u hu.2⟩, rfl⟩
      · rw [LiftedChart.kConeChart_mk, hrC u hu.2]
    refine ⟨fun hlt => ⟨a, ha, hya, hd, η, hη, ?_⟩, fun hlt hF => ?_⟩
    · have := isFutureCausal_dsHat_of_kle hQp hQ (hw s hs0 u hu hlt (Or.inl hsA) _ _ hdz hdy)
      rwa [dsHat_chart hya (hr u hu.2), dsHat_pole C.pt (hr s hs) hη] at this
    · have := isFutureCausal_dsHat_of_kle hQ hQp (hw u hu s hs0 hlt (Or.inr hsA) _ _ hdy hdz)
      rw [dsHat_chart hya (hr u hu.2), dsHat_pole C.pt (hr s hs) hη] at this
      exact (hF.chart hp ha hya).2.no_chord_to hp (dsHat_ne Δ ha hya hd) hη this
  -- (ii) at a regular parameter
  have reg : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ BiSusp.poles L → ∃ δ > 0, ∀ u₁ ∈ parWin s δ, ∀ u₂ ∈ parWin s δ, u₁ < u₂ →
      FutPole Δ (σ u₁) → FutPole Δ (σ u₂) := by
    intro s hs hsp
    obtain ⟨_, ⟨a, ha, rfl⟩, ε, hε, hw⟩ := hc.2.1 s hs (Δ.liftedSusp.mk_notMem_kSuspSing κ (hrN s hs) hsp)
    have hsrc : ∀ u ∈ parWin s ε, σ u ∈ a.chart.source := fun u hu => by
      have h1 := (hw u hu).1
      rw [LiftedChart.kConeChart_source] at h1
      obtain ⟨q, hq, he⟩ := h1
      have := congrArg Prod.fst (Susp.eq_of_mk_eq_of_pos he hq.2)
      simp only at this
      rw [← this]; exact hq.1
    refine ⟨ε, hε, fun u₁ h₁ u₂ h₂ h12 hF => ?_⟩
    have y₁ := hsrc u₁ h₁
    have y₂ := hsrc u₂ h₂
    have d₁ := hdS u₁ h₁.2 a ha y₁
    have d₂ := hdS u₂ h₂.2 a ha y₂
    have hk := (hw u₁ h₁).2 u₂ h₂ h12
    simp only [LiftedChart.kConeChart_mk, hrC u₁ h₁.2, hrC u₂ h₂.2] at hk
    have := isFutureCausal_dsHat_of_kle (hposQ y₁ d₁ (hr u₁ h₁.2)) (hposQ y₂ d₂ (hr u₂ h₂.2)) hk
    rw [dsHat_chart y₁ (hr u₁ h₁.2), dsHat_chart y₂ (hr u₂ h₂.2)] at this
    exact ⟨a, ha, y₂, d₂, (hF.chart hp ha y₁).2.step this⟩
  -- the curve stays in the causal future of `± p`
  have trap : ∀ s₀ ∈ Icc (0 : ℝ) 1, FutPole Δ (σ s₀) → ∀ s ∈ Icc (0 : ℝ) 1, s₀ ≤ s → FutPole Δ (σ s) := by
    intro s₀ hs₀ h0 s hs hss
    have := Icc_subset_of_step {u | u < s₀ ∨ FutPole Δ (σ u)} ?_ ?_ ?_ hs
    · exact this.resolve_left (not_lt.2 hss)
    · rcases hs₀.1.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr (h ▸ h0)
    · rintro t ht (h | h)
      · exact ⟨s₀ - t, by linarith, fun u _ _ hu => Or.inl (by linarith)⟩
      · obtain ⟨δ, hδ, hw⟩ := reg t ht h.notMem_poles
        refine ⟨δ, hδ, fun u hu htu hut => Or.inr ?_⟩
        rcases htu.eq_or_lt with rfl | hlt
        · exact h
        · exact hw t ⟨⟨by linarith, by linarith⟩, ht⟩ u ⟨⟨by linarith, hut⟩, hu⟩ hlt h
    · intro t ht hlim
      rcases lt_trichotomy t s₀ with h | rfl | h
      · exact Or.inl h
      · exact Or.inr h0
      · right
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        have hu : ∀ δ > 0, ∃ u ∈ parWin t δ, u < t ∧ FutPole Δ (σ u) := fun δ hδ => by
          refine ⟨max s₀ (t - δ / 2), ⟨⟨by linarith [le_max_right s₀ (t - δ / 2)], by
            linarith [max_lt h (show t - δ / 2 < t by linarith)]⟩, hs₀.1.trans (le_max_left _ _),
            (max_lt h (show t - δ / 2 < t by linarith)).le.trans ht.2⟩, max_lt h (by linarith), ?_⟩
          exact (hlim _ ⟨hs₀.1.trans (le_max_left _ _), max_lt h (by linarith)⟩).resolve_left (not_lt.2 (le_max_left _ _))
        by_cases htp : σ t ∈ BiSusp.poles L
        · obtain ⟨δ, hδ, hw⟩ := pole t htI htp
          obtain ⟨u, h1, h2, h3⟩ := hu δ hδ
          exact absurd h3 ((hw u h1 h3.notMem_poles).2 h2)
        · obtain ⟨δ, hδ, hw⟩ := reg t htI htp
          obtain ⟨u, h1, h2, h3⟩ := hu δ hδ
          exact hw u h1 t ⟨⟨by linarith, by linarith⟩, htI⟩ h2 h3
  intro s₀ hs₀ h0
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  by_cases hF : ∃ u ∈ Icc (0 : ℝ) 1, FutPole Δ (σ u)
  · obtain ⟨u, hu, hF⟩ := hF
    have h1 := trap u hu hF 1 m1 hu.2
    rw [← hσ01] at h1
    exact (trap 0 m0 h1 s₀ hs₀ hs₀.1).notMem_poles h0
  · push Not at hF
    -- after a passage at a pole the curve stays there
    have hfin : ∀ᶠ z in 𝓝 (σ s₀), z ∈ BiSusp.poles L → z = σ s₀ :=
      haveI := hB.2.1
      LiftedSingularHSStructure.eventually_sing_eq (B := Δ.liftedSusp) h0
    have hall := const_of_right (x := σ s₀) hcσ hσ01 (fun s hs hsx => by
      obtain ⟨δ, hδ, hw⟩ := pole s hs (hsx ▸ h0)
      obtain ⟨δ', hδ', hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hcσ s hs).preimage_mem_nhdsWithin (hsx ▸ hfin))
      refine ⟨min δ δ', lt_min hδ hδ', fun u hu hlt => ?_⟩
      have hup : σ u ∈ BiSusp.poles L := by
        by_contra hup
        exact hF u hu.2 ((hw u ⟨⟨by linarith [hu.1.1, min_le_left δ δ'], by linarith [hu.1.2, min_le_left δ δ']⟩, hu.2⟩ hup).1 hlt)
      have h1 := hball (show u ∈ Metric.ball s δ' ∩ Icc 0 1 from ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hu.1.1, min_le_right δ δ'], by linarith [hu.1.2, min_le_right δ δ']⟩, hu.2⟩)
      exact (h1 hup).trans hsx) hs₀ rfl
    exact hne ((hall s₁ hs₁).trans (hall s₂ hs₂).symm)

/-- **In `𝔢(L)` the two notions of closed causal curve agree**, every `κ`, every link `L`, whatever the piece of `HS²` in which `p` is, the sign, the
degree. So « causal » for a singular line (l.1117) is the same with either. -/
theorem susp_hasExtCCC_iff (Δ : C.DevData) : Δ.liftedSusp.HasExtCCC κ ↔ Δ.suspStructure.HasCCC := by
  haveI := C.nonempty
  rw [← Δ.toSingular_liftedSusp]
  refine ⟨fun ⟨σ, hσ⟩ => (Δ.liftedSusp.hasExtRegCCC_iff_hasCCC κ).1 ⟨σ, hσ, fun s hs h => ?_⟩, Δ.liftedSusp.hasExtCCC_of_hasCCC κ⟩
  have hd := hσ.mem_dsPart Δ.isLiftedSingularHSSurface s hs
  rw [Δ.toSingular_liftedSusp] at hd
  have hp : C.pt ∈ HS.piece 2 .deSitter := by
    have h' : σ s ∈ ({BiSusp.north L, BiSusp.south L} : Set (BiSusp L)) := by rw [← BiSusp.poles_eq]; exact h
    rcases h' with h' | h' <;> rw [h'] at hd
    · exact Δ.isApexLink_north.mem_deSitter_of_mem_dsPart hd
    · exact neg_mem_deSitter_iff'.1 (Δ.isApexLink_south.mem_deSitter_of_mem_dsPart hd)
  exact notMem_poles_of_ext hp hσ s hs h

end Suspension
/-! ## 8. The two corollaries of § 5.2, without sign -/

section Corollaries

open GX.HyphypNonPositive GX.Thierry

variable {M : Type*} [TopologicalSpace M] {B : LiftedSingularHSStructure M} {κ : ℝ}

/-- « Causal » (l.1116) with the closed causal curves of `bbslem:CTC` implies « causal » of record. -/
theorem surface_of_ext [CompactSpace M] [ConnectedSpace M] (hB : IsLiftedSingularHSSurface M B)
    (hd : ∀ x ∈ B.sing, ¬ B.toSingular.HasHighDegreeAt x) (hc : ¬ B.HasExtCCC κ) : IsClosedCausalHSSurface B.toSingular :=
  ⟨hB.isSingularHSSurface, inferInstance, inferInstance, hd, fun h => hc (B.hasExtCCC_of_hasCCC κ h)⟩

/-- The corollary `bbscor:de_sitter_region_homeomorphic` (l.2035–2039), no sign: `Σ` closed, connected and causal, no de Sitter region of which contains
a closed causal curve in the sense of `bbslem:CTC`. The text of l.2036–2038, and the form with the exact number of BTZ-like points. -/
theorem dsRegions_shapes (hB : IsLiftedSingularHSSurface M B) (hκ : κ ≤ 0) (hS : IsClosedCausalHSSurface B.toSingular)
    (hc : ∀ T ∈ B.toSingular.dsRegions, ¬ HasExtCCCIn B κ T) :
    ThierryAssembly.DSShapesPrinted B.toSingular ∧ ThierryAssembly.DSShapes B.toSingular :=
  dsRegions_shapes_of_noClosedExtLeaf hS fun T hT _ hε h => hc T hT (hasExtCCCIn_of_hasClosedExtLeafIn hB hκ hε hT h)

/-- The corollary `bbscor:Lclosed` (l.2046–2053), no sign: under the hypotheses of `dsRegions_shapes`, for `ε = ±1` and every leaf of the extended
foliations, given by a point `p` of it that is not BTZ-like, the printed alternative for its `ω`-limit set and for its `α`-limit set. -/
theorem leaves_limitSets (hB : IsLiftedSingularHSSurface M B) (hκ : κ ≤ 0) (hS : IsClosedCausalHSSurface B.toSingular)
    (hc : ∀ T ∈ B.toSingular.dsRegions, ¬ HasExtCCCIn B κ T) :
    ∀ T ∈ B.toSingular.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, ¬ B.toSingular.IsBTZLikeAt p →
      LimitPrinted B.toSingular T true (LeafEndsRegular.limitSet (ExtRel B.toSingular ε) p) ∧
      LimitPrinted B.toSingular T false (LeafEndsRegular.limitSet (fun x y => ExtRel B.toSingular ε y x) p) :=
  leaves_limitSets_of_noClosedExtLeaf hS fun T hT _ hε h => hc T hT (hasExtCCCIn_of_hasClosedExtLeafIn hB hκ hε hT h)

/-- **The two corollaries on a singular HS-surface `A`**, « causal » (l.1116) being read with the closed causal curves of `bbslem:CTC`, `κ = −1`, for
one lifted structure `B` over `A`: `Σ` closed and connected, no point of `𝒮` of degree `≥ 4`, no extended closed causal curve. -/
theorem corollaries [CompactSpace M] [ConnectedSpace M] {A : SingularHSStructure M} (hd : ∀ x ∈ A.sing, ¬ A.HasHighDegreeAt x)
    (h : ∃ B : LiftedSingularHSStructure M, B.toSingular = A ∧ IsLiftedSingularHSSurface M B ∧ ¬ B.HasExtCCC (-1)) :
    ThierryAssembly.DSShapesPrinted A ∧ ThierryAssembly.DSShapes A ∧
    ∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, ¬ A.IsBTZLikeAt p →
      LimitPrinted A T true (LeafEndsRegular.limitSet (ExtRel A ε) p) ∧
      LimitPrinted A T false (LeafEndsRegular.limitSet (fun x y => ExtRel A ε y x) p) := by
  obtain ⟨B, rfl, hB, hc⟩ := h
  have hS := surface_of_ext hB hd hc
  have hc' : ∀ T ∈ B.toSingular.dsRegions, ¬ HasExtCCCIn B (-1) T := fun T hT h => hc ((hasExtCCC_iff_region hB).2 ⟨T, hT, h⟩)
  have h1 := dsRegions_shapes hB (by norm_num) hS hc'
  exact ⟨h1.1, h1.2, leaves_limitSets hB (by norm_num) hS hc'⟩

end Corollaries

/-! ## 9. Instances -/

section Instances

open GX.HyphypNonPositive GX.Thierry

/-- **The hypotheses of `corollaries` hold together on a surface that is not positive in the convention of record**: the completed double
`S̄₂` of `GX.HyphypNoTachyon.isPositiveGlue_needed`; there no lifted structure has an extended closed causal curve. `S₂ = ∅`. -/
theorem corollaries_instance : ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M), IsClosedCausalHSSurface A ∧
    ¬ A.IsPositiveGlue ∧ A.dsRegions.Nonempty ∧ sTwo A = ∅ ∧
    (∃ B : LiftedSingularHSStructure M, B.toSingular = A ∧ IsLiftedSingularHSSurface M B) ∧
    ∀ B : LiftedSingularHSStructure M, B.toSingular = A → IsLiftedSingularHSSurface M B → ∀ κ ≤ (0 : ℝ), ¬ B.HasExtCCC κ := by
  obtain ⟨M, _, A, hS, -, hng, hs, -, hT, -⟩ := HyphypRegular.regular_needed
  have h2 := sTwo_eq_empty hs
  haveI := hS.compactSpace
  haveI := hS.isSingularHSSurface.1.t2Space
  refine ⟨M, _, A, hS, hng, hT, h2, hS.isSingularHSSurface.exists_lifted, ?_⟩
  rintro B rfl hB κ hκ
  exact no_extCCC_of_sTwo_eq_empty hB hκ hS.isCausal h2

/-- **The hypotheses of `corollaries` hold together on surfaces with two tachyons, of both signs of record**: `𝔢(L)`, `L` space-like of degree `2` at any
`p ∈ dS²`, of type `.spacelike b 2`; it is closed, connected and causal, `S₂ = {p̄, −p̄}`, both of non-trivial holonomy, it is a sphere, and it has no extended
closed causal curve. For `b = true` it is not positive in the convention of record, so `GX.Thierry.dsRegions_shapes` does not apply. -/
theorem corollaries_instance_tachyons (b : Bool) {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.pt = p ∧ C.HasType (.spacelike b 2) ∧
      IsClosedCausalHSSurface Δ.liftedSusp.toSingular ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧
      sTwo Δ.liftedSusp.toSingular = BiSusp.poles L ∧ (sTwo Δ.liftedSusp.toSingular).Nonempty ∧
      (∀ x ∈ sTwo Δ.liftedSusp.toSingular, CycleReturn.HasHolonomyAt Δ.liftedSusp.toSingular x) ∧
      (b = true → ¬ Δ.liftedSusp.toSingular.IsPositiveGlue) ∧
      IsLiftedSingularHSSurface (BiSusp L) Δ.liftedSusp ∧ ∀ κ : ℝ, ¬ Δ.liftedSusp.HasExtCCC κ := by
  obtain ⟨L, _, C, hpt, hC⟩ := (exists_hasType_listed.1 p hp).2 b 1 le_rfl
  rw [Nat.cast_one, mul_one] at hC
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI := C.nonempty
  have hp' : C.pt ∈ HS.piece 2 .deSitter := hpt ▸ hp
  have hty := GammaLinkCircle.hasType_iff.1 hC
  have hhd : ¬ C.linkType.IsHighDegree := by rw [hty]; cases b <;> simp [LinkType.IsHighDegree]
  have hcc := Δ.not_hasCCC (by rw [hty]; simp) hhd
  obtain ⟨h1, h2, h3, h4⟩ := LeafEndsNoTachyon.susp_basic Δ
  have hdeg : C.linkType.degree = 2 := by rw [hty]; cases b <;> rfl
  have hsub : ∀ x ∈ BiSusp.poles L, x ∈ sTwo Δ.suspStructure ∧ CycleReturn.HasHolonomyAt Δ.suspStructure x := by
    intro x hx
    rw [BiSusp.poles_eq] at hx
    rcases hx with rfl | rfl
    · exact ⟨⟨L, _, C, Δ.isApexLink_north, hp', hdeg⟩, L, _, C, Δ.isApexLink_north, by rw [hty]; simp⟩
    · refine ⟨⟨L, _, C.antipode, Δ.isApexLink_south, neg_mem_deSitter_iff'.2 hp',
        by rw [GammaLinkCircle.linkType_antipode, LinkType.degree_antipode, hdeg]⟩, L, _, C.antipode, Δ.isApexLink_south, ?_⟩
      rw [GammaLinkCircle.linkType_antipode, hty]; simp [LinkType.antipode]
  refine ⟨L, inferInstance, C, Δ, hpt, hC, ?_, ⟨C.suspHomeomorph.trans hs2HomeomorphSph2⟩, ?_, ?_, ?_, ?_, Δ.isLiftedSingularHSSurface, fun κ h => hcc ((susp_hasExtCCC_iff Δ).1 h)⟩
  all_goals rw [Δ.toSingular_liftedSusp]
  · exact ⟨h3, h1, h2, Δ.not_hasHighDegreeAt hhd, hcc⟩
  · exact Subset.antisymm sTwo_subset_sing fun x hx => (hsub x hx).1
  · exact ⟨_, (hsub C.apexNorth (apexNorth_mem_poles C)).1⟩
  · exact fun x hx => (hsub x (sTwo_subset_sing hx)).2
  · rintro rfl h
    exact hC.spacelike_true_not_isPositiveGlue (Δ.isPositiveGlue_iff.1 h)

/-- **The theorem on `GX.LeafExtended.Parabolic.surf`**: every hypothesis holds, for every lifted structure over the surface, and there is one. The
surface has an extended closed causal curve and no closed causal curve of its regular part, so on it the two notions differ. Its
point of `S₂` is a regular point declared singular, and it is not compact. -/
theorem parabolic_instance : (∃ B : LiftedSingularHSStructure Parabolic.Ann, B.toSingular = Parabolic.surf ∧ IsLiftedSingularHSSurface Parabolic.Ann B) ∧
    HasClosedExtLeafIn Parabolic.surf 1 Parabolic.closedLeaf ∧ ¬ Parabolic.surf.HasCCC ∧
    ∀ B : LiftedSingularHSStructure Parabolic.Ann, B.toSingular = Parabolic.surf → IsLiftedSingularHSSurface Parabolic.Ann B →
      ∀ κ ≤ (0 : ℝ), B.HasExtCCC κ := by
  obtain ⟨hA, -, h1, h2⟩ := Parabolic.second_alternative
  haveI : SecondCountableTopology Parabolic.Dom := inferInstanceAs (SecondCountableTopology Parabolic.dom)
  haveI : SecondCountableTopology Parabolic.Ann := ContinuousConstSMul.secondCountableTopology
  haveI : WeaklyLocallyCompactSpace Parabolic.Ann := ⟨fun x => by
    obtain ⟨σ, rfl⟩ := Quot.exists_rep x
    obtain ⟨K, hK, hσ⟩ := exists_compact_mem_nhds σ
    exact ⟨Parabolic.proj '' K, hK.image Parabolic.continuous_proj, (isOpenMap_quotient_mk'_mul (T := Parabolic.Dom)
      (Γ := Multiplicative ℤ)).image_mem_nhds hσ⟩⟩
  refine ⟨hA.exists_lifted, h1, h2, ?_⟩
  rintro B hB hl κ hκ
  exact hasExtCCC_of_hasClosedExtLeafIn hl hκ (one_pow 2) (hB ▸ h1)

end Instances

end ExtLeafCCC

end GX
