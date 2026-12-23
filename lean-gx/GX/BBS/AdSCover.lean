import GX.BBS.FutPast
import GX.Structure.Developing

/-!
# `ũAdS`, the universal cover of `X₋₁ = kModel (−1) d`: `ℝ × ℝᵈ` over the quadric, a simply connected `(G₋₁, X₋₁)`-manifold with deck group `ℤ`, the affine charts `𝒜_n` totally ordered in time, the conjugate points `p₀^±`

Target `T-bbs-ads-global` (`roadmap/roadmap.toml`, kind `research`; DEC-213, DEC-214; the
construction is DEC-259 (d), the readings below DEC-262 (delegated)). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.446–470 (background prose, no ledger label). No
label is marked.

> One needs also to consider the universal covering $\uAdS_3$. It is conformally isometric to
> $\D^2 \times \R$ equipped with the metric $ds^2_0 - dt^2$. But it is also advisable to consider
> it as the union of an infinite sequence $({\mathcal A}_n)_{(n \in \Z)}$ of affine charts. This
> sequence is totally ordered, every term lying in the future of the previous one and in the past
> of the next one. (l.446–451)
>
> If we consider $\uAdS_3$ as the union of infinitely many copies ${\mathcal A}_n$ of the affine
> chart ${\mathcal A}(p)$ centered at $p$, with ${\mathcal A}_0 = {\mathcal A}(p)$, then the
> points conjugate to $p$ are precisely the centers of the ${\mathcal A}_n$, all representing the
> same element in the interior of the hyperboloid. (l.457–461)
>
> The center of ${\mathcal A}_1$ is  \textit{the first conjugate point $p^+$ of $p$ in the
> future.} It has the property that any other point in the future of $p$ and conjugate to $p$
> lies in the future of $p^+$. (l.463–465)

0 `sorry`, standard axioms only; imports the strict `GX.BBS.FutPast` (with `GX.BBS.KappaModel`,
`GX.BBS.KappaSuspension`) and `GX.Structure.Developing`.

## Main declarations (every `d`; the paper's `ũAdS₃` is `d = 2`)

* **The space and the covering.** `GX.AdSCover d = ℝ × ℝᵈ` (a type synonym; coordinates
  `GX.AdSCover.angle` `θ` and `GX.AdSCover.space` `y`), **`GX.adsCover : ũAdS → X₋₁`**,
  `π(θ, y) = (√(1 + |y|²) cos θ, √(1 + |y|²) sin θ, y)` (`GX.adsCoverMap`), through
  `GX.kCircleHomeo : 𝕊¹ × ℝᵈ ≃ₜ X₋₁`; **`GX.isCoveringMap_adsCover`** (from the quotient covering
  `ℝ × ℝᵈ → ℝ/2πℤ × ℝᵈ`, `GX.isCoveringMap_exp_prod`), surjective, fibres
  `GX.adsCover_eq_iff`; `ũAdS` is contractible, hence **simply connected** (instance).
* **The structure.** `GX.adsCoverChartedSpace`: the `(G₋₁, X₋₁)`-structure pulled back by `π`
  (`GX.pullbackChartedSpace`), a `HasGroupoid` instance; **`π` is a `(G₋₁, X₋₁)`-morphism**
  (`GX.isGXMorphism_adsCover`: the developing map), and its maximal atlas is the pull-back atlas
  of `π` (`GX.maximalAtlas_adsCover`), hence the unique structure making `π` a morphism
  (`GX.existsUnique_pullback_of_isCoveringMap`). Causal curves read through `π` (`GX.AdSCover.IsCausalCurve`)
  are those read through any chart (`GX.kle_chart_iff`).
* **The deck group `ℤ`.** `GX.adsDeck n : θ ↦ θ + 2πn`; every deck transformation is one, for a
  unique `n` (`GX.existsUnique_adsDeck`), **`GX.adsDeckEquiv : Multiplicative ℤ ≃* Deck π`**;
  each is a `(G, X)`-morphism (`GX.isGXMorphism_adsDeck`). Lifts of elements of `G`:
  `GX.isGXMorphism_of_comp_eq_smul_pullback`; the time rotations lift to `θ ↦ θ + α`
  (`GX.adsRotLift`, `GX.adsCover_adsRotLift`), **`−1` to `(θ, y) ↦ (θ + π, −y)`**
  (`GX.adsNegLift`, `GX.adsCover_adsNegLift`, its square `adsDeck 1`), all `(G, X)`-morphisms.
* **The affine charts.** `GX.adsChart n = 𝒜_n = {(n − ½)π < θ < (n + ½)π}`, open, pairwise
  disjoint (`GX.pairwise_disjoint_adsChart`), their complement the lift of the space-like plane
  `p₀^⊥ = {x₀ = 0}` (`GX.not_mem_iUnion_adsChart_iff`); **`GX.adsChartHomeo : 𝒜_n ≃ₜ {(−1)ⁿ x₀ > 0}`**,
  `π` restricted, the half of `𝒜(p₀) = {⟨p₀, q⟩ ≠ 0}` (`GX.kAffineHalf`) of the sign of `(−1)ⁿ`;
  `adsDeck m` sends `𝒜_n` to `𝒜_{n+2m}` and the lift of `−1` sends it to `𝒜_{n+1}`; the centre
  `GX.adsCentre n = (nπ, 0)` projects to `(−1)ⁿ p₀`.
* **Time order.** **`θ` is non-decreasing along every future causal curve**
  (`GX.monotoneOn_angle_of_isCausalCurve`, from `adsTime (π z) (π w) = r r' sin(θ' − θ)`,
  `GX.adsTime_adsCover`), so a causal curve from `𝒜_n` to `𝒜_m` has `n ≤ m`
  (**`GX.le_of_isCausalCurve_adsChart`**); the time axis is a future time-like curve from the
  centre of `𝒜_n` to that of `𝒜_{n+1}` (`GX.isCausalCurve_adsCentre`, `GX.isCausalCurve_axis`).
* **Conjugate points.** `GX.adsGeodLift σ` lifts the radial time-like geodesic
  `u ↦ exp(uσ) = (cos u, sin u σ)` of `p₀` (`GX.kGeod_eq`, unit future `σ`) through `p̃₀ = (0, 0)`
  (`GX.adsCover_adsGeodLift`), the unique continuous lift (`GX.eq_adsGeodLift`); it passes through
  every centre at `u = nπ` (`GX.adsGeodLift_mul_pi`), and **the points on every such lift are
  exactly the centres** (`GX.forall_mem_range_adsGeodLift_iff`, `d ≥ 1`). `p₀^± = (±π, 0)`
  (`GX.adsConjPlus`, `GX.adsConjMinus`), both over `−p₀` (`GX.adsCover_adsConj`); `p₀⁺` is the
  first in the future (`GX.adsConj_first`) and every later one lies in its chronological future
  (`GX.exists_isCausalCurve_adsConjPlus`).
* **The conformal model** (l.446–447) as a space: `GX.adsConformal : ũAdS ≃ₜ ℝ × 𝔻ᵈ`,
  `(θ, y) ↦ (θ, y/(1 + √(1 + |y|²)))`, keeping `θ`.
* **Instance.** `GX.adsGeodLift_timeUnit`: the radial geodesic `σ = e_t` of `p₀` lifts to the time
  axis `u ↦ (u, 0)`, which meets the centre of every `𝒜_n` (`adsGeodLift_mul_pi`).

## Hypothesis checklist

| BBS | here |
|---|---|
| `ũAdS₃` « the universal covering » (l.446) | ✓ `adsCover`, a covering map with simply connected total space, of the quadric `X₋₁ = kModel (−1) 2` (every `d`) |
| its AdS structure | ⚠ reading (DEC-259 (d), DEC-262): the pull-back of the `(G₋₁, X₋₁)`-structure by `π`; maximal atlas = the pull-back atlas (`maximalAtlas_adsCover`) |
| which AdS is covered (l.383 vs l.394) | ⚠ reading (DEC-262): the quadric `X₋₁`, deck group `ℤ` (SCOPE (a)) |
| « conformally isometric to `𝔻² × ℝ` » (l.447) | ⚠ reading (DEC-262): the homeomorphism `adsConformal` only; no Lorentzian metric is formalized (SCOPE (b)) |
| `𝒜_n` « copies of the affine chart `𝒜(p)` » (l.457–458) | ⚠ reading: `𝒜_n ≃ₜ` the half `{(−1)ⁿ x₀ > 0}` of `𝒜(p₀)` in the quadric, each half a copy of the projective `𝒜(p₀) ⊂ AdS_{3,+}` (SCOPE (a)) |
| « totally ordered, every term in the future of the previous one » (l.450–451) | ✓ `le_of_isCausalCurve_adsChart`, `isCausalCurve_adsCentre` |
| « separated … by a space-like plane » (l.451–452) | ✓ the complement of `⋃ 𝒜_n` is the lift of `{x₀ = 0} = p₀^⊥` (`not_mem_iUnion_adsChart_iff`); its geometry is T-bbs-ads-geodesics |
| space-like and light-like geodesics in one `𝒜_n`, time-like ones meeting every `𝒜_n` (l.452–455) | ✗ not formalized (T-bbs-ads-geodesics; SCOPE (c)); only the radial time-like geodesics of `p̃₀` are lifted, and they meet every centre (`adsGeodLift_mul_pi`) |
| conjugate points « precisely the centers of the `𝒜_n` » (l.459–461) | ⚠ at `p̃₀` only: `forall_mem_range_adsGeodLift_iff` (`d ≥ 1`), conjugacy read as « on every time-like geodesic of `p` » (l.453–455); the transport to an arbitrary `p` by lifted isometries is not proved |
| `p⁺` the centre of `𝒜_1`, first in the future (l.463–465) | ⚠ at `p̃₀` only: `adsConjPlus`, `adsConj_first`, `nonneg_of_isCausalCurve_adsCentre` (a future causal curve from `p̃₀` to the centre of `𝒜_n` has `n ≥ 0`), `exists_isCausalCurve_adsConjPlus` |
| the future of `p` in `𝒜_0` a convex cone, in `ũAdS` the cone and every `𝒜_n`, `n > 0` (l.466–470) | ✗ not formalized (`I^±`, `J^±` of `ũAdS` not built; SCOPE (c)) |
| causal curves of `ũAdS` | ⚠ reading (DEC-262): FutPast's `RegClause` read through `π` (`IsCausalCurve`), chart-independent for `KLe` (`kle_chart_iff`) |

## SCOPE (disclosed)

* **(a) Quadric versus projective model.** The library's `X₋₁` is the quadric; the paper's
  `AdS_{3,+}` (l.394) is its quotient by `±1`, not formalized. `ũAdS` covers both: over the
  quadric with deck group `ℤ = ⟨adsDeck 1⟩`; over `AdS_{3,+}` the deck group would be
  `⟨adsNegLift⟩` (`adsNegLift² = adsDeck 1`), which is not stated as a deck group here.
* **(b) The metric.** The conformal factor of `adsConformal` is not computed (no Lorentzian
  metric on `ũAdS` beyond the `(G, X)`-structure).
* **(c) Causal curves, geodesics, futures.** `IsCausalCurve` is FutPast's `RegClause` read
  through `π` on `[0, 1]`; `I^±`, `J^±` of `ũAdS` are not built here, so l.466–470 (the future
  of `p` in `𝒜_0` and in `ũAdS`) is not formalized. Geodesics, totally geodesic planes and the
  lifts of isometries in general are T-bbs-ads-geodesics, so l.452–455 (which geodesics lie in
  one `𝒜_n`, which meet them all) is not formalized, and the conjugate-point statements are
  proved at `p̃₀` only (the homogeneity of `ũAdS₃` under lifted isometries is `GX.exists_kGroup_kBase` with
  `GX.exists_isAdsLift`, `GX.BBS.AdSGeneralGeodesic`, not used here).
* **(d) κ.** The construction is at `κ = −1` (DEC-214's AdS instance); for `κ < 0` the same map
  with `t` rescaled by `√(−κ)` covers `X_κ`, not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`
(`Causal.Flat.Form`, through `GX.BBS.HSModel`).
-/

noncomputable section

open Set Filter Topology Real

namespace GX

variable {d : ℕ}

/-! ## 1. The space `ũAdS = ℝ × ℝᵈ` and the covering map -/

/-- **The universal cover of AdS**, `ũAdS_{d+1} = ℝ × ℝᵈ`, coordinates `(θ, y)`. A type synonym,
so that its `(G₋₁, X₋₁)`-structure is not an instance on `ℝ × ℝᵈ`. -/
def AdSCover (d : ℕ) : Type := ℝ × EuclideanSpace ℝ (Fin d)

namespace AdSCover

instance : TopologicalSpace (AdSCover d) :=
  inferInstanceAs (TopologicalSpace (ℝ × EuclideanSpace ℝ (Fin d)))

/-- The point of coordinates `(θ, y)`. -/
def mk (θ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : AdSCover d := (θ, y)

/-- The time coordinate `θ`. -/
def angle (z : AdSCover d) : ℝ := Prod.fst (β := EuclideanSpace ℝ (Fin d)) z

/-- The space coordinate `y`. -/
def space (z : AdSCover d) : EuclideanSpace ℝ (Fin d) := Prod.snd (α := ℝ) z

@[simp] theorem angle_mk (θ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : (mk θ y).angle = θ := rfl

@[simp] theorem space_mk (θ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : (mk θ y).space = y := rfl

@[simp] theorem mk_angle_space (z : AdSCover d) : mk z.angle z.space = z := rfl

theorem ext_iff' {z w : AdSCover d} : z = w ↔ z.angle = w.angle ∧ z.space = w.space :=
  Prod.ext_iff (x := (z : ℝ × EuclideanSpace ℝ (Fin d))) (y := w)

/-- `ũAdS ≃ₜ ℝ × ℝᵈ`, the identity. -/
def toProd : AdSCover d ≃ₜ ℝ × EuclideanSpace ℝ (Fin d) := Homeomorph.refl _

@[fun_prop] theorem continuous_angle : Continuous (angle (d := d)) := continuous_fst

@[fun_prop] theorem continuous_space : Continuous (space (d := d)) := continuous_snd

theorem continuous_mk : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => mk p.1 p.2 :=
  continuous_id

instance : ContractibleSpace (AdSCover d) :=
  inferInstanceAs (ContractibleSpace (ℝ × EuclideanSpace ℝ (Fin d)))

/-- **`ũAdS` is simply connected** (contractible). -/
instance : SimplyConnectedSpace (AdSCover d) := inferInstance

instance : T2Space (AdSCover d) := inferInstanceAs (T2Space (ℝ × EuclideanSpace ℝ (Fin d)))

instance : LocPathConnectedSpace (AdSCover d) :=
  inferInstanceAs (LocPathConnectedSpace (ℝ × EuclideanSpace ℝ (Fin d)))

end AdSCover

open AdSCover

/-- The radius `√(1 + |y|²)` of the time-like circle over `y`. -/
def adsRad (y : EuclideanSpace ℝ (Fin d)) : ℝ := √(1 + ‖y‖ ^ 2)

theorem adsRad_pos (y : EuclideanSpace ℝ (Fin d)) : 0 < adsRad y :=
  Real.sqrt_pos.2 (by positivity)

theorem adsRad_sq (y : EuclideanSpace ℝ (Fin d)) : adsRad y ^ 2 = 1 + ‖y‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- **The covering map** read in the ambient space:
`π(θ, y) = (√(1 + |y|²) cos θ, √(1 + |y|²) sin θ, y)`. -/
def adsCoverMap (z : AdSCover d) : KAmb d :=
  (adsRad z.space * Real.cos z.angle, (adsRad z.space * Real.sin z.angle, z.space))

theorem adsCoverMap_mem (z : AdSCover d) : adsCoverMap z ∈ kModel (-1) d := by
  have h1 := adsRad_sq z.space
  have h2 := Real.sin_sq_add_cos_sq z.angle
  simp only [kModel, mem_setOf_eq, kForm, adsCoverMap, Causal.Flat.minkQ]
  linear_combination adsRad z.space ^ 2 * h2 + h1

/-- **The covering map** `π : ũAdS → X₋₁`. -/
def adsCover (z : AdSCover d) : kModel (-1) d := ⟨adsCoverMap z, adsCoverMap_mem z⟩

@[simp] theorem coe_adsCover (z : AdSCover d) : (adsCover z : KAmb d) = adsCoverMap z := rfl

theorem continuous_adsRad : Continuous (adsRad (d := d)) := by
  unfold adsRad; fun_prop

theorem continuous_adsCoverMap : Continuous (adsCoverMap (d := d)) := by
  have := continuous_adsRad (d := d)
  have ha := continuous_angle (d := d)
  have hs := continuous_space (d := d)
  unfold adsCoverMap
  exact ((this.comp hs).mul (Real.continuous_cos.comp ha)).prodMk
    (((this.comp hs).mul (Real.continuous_sin.comp ha)).prodMk hs)

theorem continuous_adsCover : Continuous (adsCover (d := d)) :=
  continuous_adsCoverMap.subtype_mk _

/-- On `X₋₁`, `x₀² + t² = 1 + |y|²`. -/
theorem fst_sq_add_sq_of_mem {q : KAmb d} (hq : q ∈ kModel (-1) d) :
    q.1 ^ 2 + q.2.1 ^ 2 = adsRad q.2.2 ^ 2 := by
  rw [adsRad_sq]
  simp only [kModel, mem_setOf_eq, kForm, Causal.Flat.minkQ] at hq
  linarith

/-- **`X₋₁ ≃ₜ 𝕊¹ × ℝᵈ`**, `(c, y) ↦ (r Re c, r Im c, y)`, `r = √(1 + |y|²)`. -/
def kCircleHomeo : Circle × EuclideanSpace ℝ (Fin d) ≃ₜ kModel (-1) d where
  toFun c := ⟨(adsRad c.2 * (c.1 : ℂ).re, (adsRad c.2 * (c.1 : ℂ).im, c.2)), by
    have h1 := adsRad_sq c.2
    have h2 : (c.1 : ℂ).re ^ 2 + (c.1 : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe c.1
      rw [Complex.normSq_apply] at this; linear_combination this
    simp only [kModel, mem_setOf_eq, kForm, Causal.Flat.minkQ]
    linear_combination adsRad c.2 ^ 2 * h2 + h1⟩
  invFun q := (⟨((q : KAmb d).1 + (q : KAmb d).2.1 * Complex.I) / (adsRad (q : KAmb d).2.2 : ℂ), by
    have h := fst_sq_add_sq_of_mem q.2
    have hr := adsRad_pos (q : KAmb d).2.2
    show _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hr.le, div_eq_one_iff_eq hr.ne', Complex.norm_def,
      Complex.normSq_add_mul_I, h, Real.sqrt_sq hr.le]⟩, (q : KAmb d).2.2)
  left_inv c := by
    have hr := adsRad_pos c.2
    refine Prod.ext (Subtype.ext ?_) rfl
    apply Complex.ext <;> simp [Complex.div_re, Complex.div_im] <;> field_simp
  right_inv q := by
    have hr := adsRad_pos (q : KAmb d).2.2
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
      simp [Complex.div_re, Complex.div_im] <;> field_simp
  continuous_toFun := by
    have := continuous_adsRad (d := d)
    refine Continuous.subtype_mk ?_ _
    exact ((this.comp continuous_snd).mul (Complex.continuous_re.comp
      (continuous_subtype_val.comp continuous_fst))).prodMk
      (((this.comp continuous_snd).mul (Complex.continuous_im.comp
      (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)
  continuous_invFun := by
    have := continuous_adsRad (d := d)
    have hv : Continuous fun q : kModel (-1) d => (q : KAmb d) := continuous_subtype_val
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_snd.comp (continuous_snd.comp hv))
    refine Continuous.div ?_ ?_ fun q => Complex.ofReal_ne_zero.2 (adsRad_pos _).ne'
    · exact (Complex.continuous_ofReal.comp (continuous_fst.comp hv)).add
        ((Complex.continuous_ofReal.comp (continuous_fst.comp (continuous_snd.comp hv))).mul
          continuous_const)
    · exact Complex.continuous_ofReal.comp (this.comp (continuous_snd.comp (continuous_snd.comp hv)))

theorem kCircleHomeo_exp (z : AdSCover d) :
    kCircleHomeo (Circle.exp z.angle, z.space) = adsCover z := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
  · simp [kCircleHomeo, adsCoverMap, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  · simp [kCircleHomeo, adsCoverMap, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem adsCover_eq_comp :
    adsCover (d := d) = kCircleHomeo ∘ Prod.map Circle.exp id ∘ toProd := by
  funext z; exact (kCircleHomeo_exp z).symm

/-- The angle covering `ℝ × ℝᵈ → 𝕊¹ × ℝᵈ`. -/
theorem isCoveringMap_exp_prod :
    IsCoveringMap (Prod.map Circle.exp (id : EuclideanSpace ℝ (Fin d) → _)) := by
  let f₀ : ℝ × EuclideanSpace ℝ (Fin d) →+ AddCircle (2 * π) × EuclideanSpace ℝ (Fin d) :=
    (QuotientAddGroup.mk' _).prodMap (AddMonoidHom.id _)
  have hq : Topology.IsQuotientMap f₀ :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
  have hker : (f₀.ker : Set (ℝ × EuclideanSpace ℝ (Fin d))) =
      (fun a : ℝ => (a, (0 : EuclideanSpace ℝ (Fin d)))) '' (AddSubgroup.zmultiples (2 * π)) := by
    ext ⟨a, y⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, mem_image, Prod.mk.injEq]
    constructor
    · intro h
      have h' := Prod.ext_iff.1 h
      refine ⟨a, ?_, rfl, ?_⟩
      · have := h'.1
        simpa [f₀, QuotientAddGroup.eq_zero_iff] using this
      · simpa [f₀] using h'.2.symm
    · rintro ⟨b, hb, rfl, rfl⟩
      refine Prod.ext ?_ ?_
      · simpa [f₀, QuotientAddGroup.eq_zero_iff] using hb
      · simp [f₀]
  have disc : IsDiscrete (f₀.ker : Set (ℝ × EuclideanSpace ℝ (Fin d))) := by
    rw [hker]
    exact (SetLike.isDiscrete_iff_discreteTopology.2 inferInstance).image (isInducing_prodMkLeft _)
  have hc := (hq.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom (f := f₀) disc).isCoveringMap
  have := hc.homeomorph_comp (Homeomorph.prodCongr AddCircle.homeomorphCircle' (Homeomorph.refl _))
  convert this using 1
  funext z
  rfl

/-- **`π` is a covering map.** -/
theorem isCoveringMap_adsCover : IsCoveringMap (adsCover (d := d)) := by
  rw [adsCover_eq_comp]
  exact (isCoveringMap_exp_prod.comp_homeomorph toProd).homeomorph_comp kCircleHomeo

theorem surjective_adsCover : Function.Surjective (adsCover (d := d)) := by
  rw [adsCover_eq_comp]
  refine kCircleHomeo.surjective.comp (Function.Surjective.comp ?_ toProd.surjective)
  exact Circle.exp_surjective.prodMap Function.surjective_id

/-- The fibres of `π`: `π z = π w` iff `w = (θ + 2πn, y)`. -/
theorem adsCover_eq_iff {z w : AdSCover d} :
    adsCover z = adsCover w ↔ z.space = w.space ∧ ∃ n : ℤ, w.angle = z.angle + 2 * π * n := by
  rw [← kCircleHomeo_exp, ← kCircleHomeo_exp, kCircleHomeo.injective.eq_iff, Prod.mk.injEq,
    Circle.exp_eq_exp, and_comm]
  refine and_congr_right fun _ => ⟨fun ⟨m, hm⟩ => ⟨-m, ?_⟩, fun ⟨m, hm⟩ => ⟨-m, ?_⟩⟩
  · push_cast; linarith
  · push_cast; linarith

/-! ## 2. The pulled-back `(G₋₁, X₋₁)`-structure; `π` is its developing map -/

/-- **The `(G₋₁, X₋₁)`-structure of `ũAdS`**: the pull-back of the model's by `π`. -/
instance adsCoverChartedSpace : ChartedSpace (kModel (-1) d) (AdSCover d) :=
  pullbackChartedSpace (isCoveringMap_adsCover (d := d)).isLocalHomeomorph

instance : HasGroupoid (AdSCover d) (gxGroupoid (kGroup (-1) d) (kModel (-1) d)) :=
  hasGroupoid_pullback _

/-- **`π` is a `(G₋₁, X₋₁)`-morphism**, hence the developing map of `ũAdS`. -/
theorem isGXMorphism_adsCover :
    IsGXMorphism (kGroup (-1) d) (kModel (-1) d) (adsCover (d := d)) :=
  isGXMorphism_pullback _

/-- **The structure is the unique one making `π` a morphism**: its maximal atlas consists of the
charts which are, near every point, `π` followed by an element of `G₋₁`. -/
theorem maximalAtlas_adsCover :
    (gxGroupoid (kGroup (-1) d) (kModel (-1) d)).maximalAtlas (AdSCover d) =
      gxPullbackAtlas (kGroup (-1) d) (kModel (-1) d) (adsCover (d := d)) :=
  maximalAtlas_pullback _

/-- **Lifts of elements of `G` are `(G, X)`-morphisms**: for a structure pulled back by `p`, a
continuous `φ` with `p ∘ φ = g • p` is a `(G, X)`-morphism (deck transformations: `g = 1`). -/
theorem isGXMorphism_of_comp_eq_smul_pullback {G : Type*} {X : Type*} [TopologicalSpace X]
    [Group G] [MulAction G X] {E : Type*} [TopologicalSpace E] {p : E → X}
    (hp : IsLocalHomeomorph p) {φ : E → E} (hφ : Continuous φ) (g : G)
    (h : ∀ z, p (φ z) = g • p z) :
    letI := pullbackChartedSpace (X := X) hp
    IsGXMorphism G X φ := by
  letI := pullbackChartedSpace (X := X) hp
  refine ⟨hφ, fun x => ⟨g, Eventually.of_forall fun y => ?_⟩⟩
  rw [pullback_chartAt_apply hp, pullback_chartAt_apply hp]
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq]
  exact h y

/-- The integer-valued continuous functions on a preconnected space are constant. -/
theorem eq_of_continuous_of_forall_eq_intCast {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {f : Y → ℝ} (hf : Continuous f) (hi : ∀ y, ∃ n : ℤ, f y = n) (x y : Y) : f x = f y := by
  have key : ∀ a b : Y, ¬ f a < f b := by
    intro a b hab
    obtain ⟨m, hm⟩ := hi a
    obtain ⟨n, hn⟩ := hi b
    have hmn : m < n := by rw [hm, hn] at hab; exact_mod_cast hab
    have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    have hsub := (isPreconnected_range hf).Icc_subset (mem_range_self a) (mem_range_self b)
    obtain ⟨u, hu⟩ := hsub (show (m : ℝ) + 1 / 2 ∈ Icc (f a) (f b) from
      ⟨by rw [hm]; linarith, by rw [hn]; linarith⟩)
    obtain ⟨k, hk⟩ := hi u
    have h2 : ((2 * (k - m) : ℤ) : ℝ) = 1 := by push_cast; linarith
    have h3 : 2 * (k - m) = 1 := by exact_mod_cast h2
    omega
  rcases lt_trichotomy (f x) (f y) with h | h | h
  · exact absurd h (key x y)
  · exact h
  · exact absurd h (key y x)

/-! ## 3. The deck group `ℤ` and the lifts of the time rotations and of `−1` -/

@[fun_prop] theorem AdSCover.continuous_mk' {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    {g : α → EuclideanSpace ℝ (Fin d)} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => mk (f a) (g a) :=
  hf.prodMk hg

/-- **The deck transformation** `θ ↦ θ + 2πn`. -/
def adsDeck (n : ℤ) : AdSCover d ≃ₜ AdSCover d where
  toFun z := mk (z.angle + 2 * π * n) z.space
  invFun z := mk (z.angle - 2 * π * n) z.space
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem angle_adsDeck (n : ℤ) (z : AdSCover d) :
    (adsDeck n z).angle = z.angle + 2 * π * n := rfl

@[simp] theorem space_adsDeck (n : ℤ) (z : AdSCover d) : (adsDeck n z).space = z.space := rfl

theorem adsCover_adsDeck (n : ℤ) (z : AdSCover d) : adsCover (adsDeck n z) = adsCover z :=
  adsCover_eq_iff.2 ⟨rfl, -n, by simp⟩

theorem adsDeck_mem_deckGroup (n : ℤ) : adsDeck (d := d) n ∈ deckGroup (adsCover (d := d)) :=
  funext (adsCover_adsDeck n)

/-- **Every deck transformation is `adsDeck n` for a unique `n`.** -/
theorem existsUnique_adsDeck {φ : AdSCover d → AdSCover d} (hφ : Continuous φ)
    (h : ∀ z, adsCover (φ z) = adsCover z) : ∃! n : ℤ, ∀ z, φ z = adsDeck n z := by
  have hz : ∀ z, (φ z).space = z.space ∧ ∃ n : ℤ, (φ z).angle = z.angle + 2 * π * n := fun z => by
    obtain ⟨h1, h2⟩ := adsCover_eq_iff.1 (h z).symm
    exact ⟨h1.symm, h2⟩
  set f : AdSCover d → ℝ := fun z => ((φ z).angle - z.angle) / (2 * π)
  have hf : Continuous f := by fun_prop
  have hi : ∀ z, ∃ n : ℤ, f z = n := fun z => by
    obtain ⟨n, hn⟩ := (hz z).2
    exact ⟨n, by simp only [f, hn]; field_simp; ring⟩
  obtain ⟨n, hn⟩ := hi (mk 0 0)
  have hall : ∀ z, φ z = adsDeck n z := fun z => by
    have hfz := eq_of_continuous_of_forall_eq_intCast hf hi z (mk 0 0)
    rw [hn] at hfz
    refine ext_iff'.2 ⟨?_, (hz z).1⟩
    simp only [f] at hfz
    rw [angle_adsDeck]
    field_simp at hfz
    linarith
  refine ⟨n, hall, fun m hm => ?_⟩
  have := (hm (mk 0 0)).symm.trans (hall (mk 0 0))
  have h2 := congrArg AdSCover.angle this
  simp only [angle_adsDeck, angle_mk, zero_add] at h2
  have : (m : ℝ) = n := by
    have hπ : (2 * π) ≠ 0 := by positivity
    have := mul_left_cancel₀ hπ h2
    exact this
  exact_mod_cast this

/-- `n ↦ adsDeck n`, as a homomorphism. -/
def adsDeckHom : Multiplicative ℤ →* Deck (adsCover (d := d)) where
  toFun n := ⟨adsDeck n.toAdd, adsDeck_mem_deckGroup _⟩
  map_one' := Subtype.ext (Homeomorph.ext fun z => ext_iff'.2 ⟨by simp, rfl⟩)
  map_mul' a b := Subtype.ext (Homeomorph.ext fun z => ext_iff'.2 ⟨by
    show z.angle + 2 * π * ((Multiplicative.toAdd (a * b) : ℤ) : ℝ) =
      z.angle + 2 * π * (b.toAdd : ℝ) + 2 * π * (a.toAdd : ℝ)
    rw [toAdd_mul]; push_cast; ring, rfl⟩)

theorem bijective_adsDeckHom : Function.Bijective (adsDeckHom (d := d)) := by
  refine ⟨fun a b hab => ?_, fun γ => ?_⟩
  · have h := congrArg (fun γ : Deck (adsCover (d := d)) => ((γ : AdSCover d ≃ₜ AdSCover d)
      (mk 0 0)).angle) hab
    simp only [adsDeckHom, MonoidHom.coe_mk, OneHom.coe_mk, angle_adsDeck, angle_mk,
      zero_add] at h
    have hπ : (2 * π) ≠ 0 := by positivity
    have := mul_left_cancel₀ hπ h
    have : a.toAdd = b.toAdd := by exact_mod_cast this
    exact this
  · obtain ⟨n, hn, -⟩ := existsUnique_adsDeck (γ : AdSCover d ≃ₜ AdSCover d).continuous
      (fun z => congrFun γ.2 z)
    exact ⟨Multiplicative.ofAdd n, Subtype.ext (Homeomorph.ext fun z => (hn z).symm)⟩

/-- **The deck group of `π` is `ℤ`.** -/
def adsDeckEquiv : Multiplicative ℤ ≃* Deck (adsCover (d := d)) :=
  MulEquiv.ofBijective adsDeckHom bijective_adsDeckHom

theorem adsDeckEquiv_apply (n : ℤ) (z : AdSCover d) :
    ((adsDeckEquiv (Multiplicative.ofAdd n) : Deck (adsCover (d := d))) : AdSCover d ≃ₜ AdSCover d) z
      = adsDeck n z := rfl

/-- Every deck transformation is a `(G₋₁, X₋₁)`-morphism. -/
theorem isGXMorphism_adsDeck (n : ℤ) :
    IsGXMorphism (kGroup (-1) d) (kModel (-1) d) (adsDeck (d := d) n) :=
  isGXMorphism_of_comp_eq_pullback _ (adsDeck n).continuous (funext (adsCover_adsDeck n))

/-- **The lift of the time rotation** `kRot (exp iα)`: `θ ↦ θ + α`. -/
def adsRotLift (α : ℝ) (z : AdSCover d) : AdSCover d := mk (z.angle + α) z.space

theorem adsCover_adsRotLift (α : ℝ) (z : AdSCover d) :
    (adsCover (adsRotLift α z) : KAmb d) = kRot (Circle.exp α) (adsCover z : KAmb d) := by
  simp only [coe_adsCover, adsCoverMap, adsRotLift, angle_mk, space_mk, kRot_apply,
    Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_add,
    Real.sin_add]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> ring

/-- The time rotation `kRot (exp iα)` as an element of `G₋₁`. -/
def kRotElt (α : ℝ) : kGroup (-1) d := ⟨kRot (Circle.exp α), kRot_mem_kGroup _⟩

theorem isGXMorphism_adsRotLift (α : ℝ) :
    IsGXMorphism (kGroup (-1) d) (kModel (-1) d) (adsRotLift (d := d) α) :=
  isGXMorphism_of_comp_eq_smul_pullback _ (by unfold adsRotLift; fun_prop) (kRotElt α)
    fun z => Subtype.ext (adsCover_adsRotLift α z)

/-- `−1 ∈ G₋₁` (`d` even). -/
def kNegOne (hd : Even d) : kGroup (-1) d := ⟨LinearEquiv.neg ℝ, neg_mem_kGroup (by norm_num) hd⟩

/-- **The lift of `−1`**: `(θ, y) ↦ (θ + π, −y)`. -/
def adsNegLift (z : AdSCover d) : AdSCover d := mk (z.angle + π) (-z.space)

theorem adsRad_neg (y : EuclideanSpace ℝ (Fin d)) : adsRad (-y) = adsRad y := by
  simp [adsRad]

theorem adsCover_adsNegLift (z : AdSCover d) :
    (adsCover (adsNegLift z) : KAmb d) = -(adsCover z : KAmb d) := by
  simp only [coe_adsCover, adsCoverMap, adsNegLift, angle_mk, space_mk, adsRad_neg,
    Real.cos_add_pi, Real.sin_add_pi]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp

theorem adsNegLift_adsNegLift (z : AdSCover d) : adsNegLift (adsNegLift z) = adsDeck 1 z := by
  refine ext_iff'.2 ⟨?_, ?_⟩
  · simp [adsNegLift]; ring
  · simp [adsNegLift]

theorem isGXMorphism_adsNegLift (hd : Even d) :
    IsGXMorphism (kGroup (-1) d) (kModel (-1) d) (adsNegLift (d := d)) :=
  isGXMorphism_of_comp_eq_smul_pullback _ (by unfold adsNegLift; fun_prop) (kNegOne hd)
    fun z => Subtype.ext (adsCover_adsNegLift z)

/-! ## 4. The affine charts `𝒜_n` -/

/-- **The affine chart** `𝒜_n = {(n − ½)π < θ < (n + ½)π}`. -/
def adsChart (n : ℤ) : Set (AdSCover d) :=
  {z | (n - 1 / 2) * π < z.angle ∧ z.angle < (n + 1 / 2) * π}

/-- **Its centre** `(nπ, 0)`. -/
def adsCentre (n : ℤ) : AdSCover d := mk (n * π) 0

/-- **The affine chart of `X₋₁` centred at `p₀`**, lifted to the quadric: the half
`{(−1)ⁿ x₀ > 0}` of the complement of `p₀^⊥ = {⟨p₀, q⟩ = x₀ = 0}`. -/
def kAffineHalf (n : ℤ) : Set (kModel (-1) d) := {q | 0 < (-1 : ℝ) ^ n * (q : KAmb d).1}

theorem isOpen_adsChart (n : ℤ) : IsOpen (adsChart (d := d) n) :=
  (isOpen_lt continuous_const continuous_angle).inter (isOpen_lt continuous_angle continuous_const)

theorem adsCentre_mem (n : ℤ) : adsCentre (d := d) n ∈ adsChart n := by
  have := pi_pos
  simp only [adsChart, adsCentre, mem_setOf_eq, angle_mk]
  constructor <;> nlinarith

/-- `(m − ½)π < (n + ½)π` forces `m ≤ n`. -/
theorem le_of_lt_half_pi {m n : ℤ} (h : (m - 1 / 2) * π < (n + 1 / 2) * π) : m ≤ n := by
  have h' : (m : ℝ) - 1 / 2 < n + 1 / 2 := lt_of_mul_lt_mul_right h pi_pos.le
  have : (m : ℝ) < n + 1 := by linarith
  have : m < n + 1 := by exact_mod_cast this
  omega

theorem pairwise_disjoint_adsChart :
    Pairwise fun m n : ℤ => Disjoint (adsChart (d := d) m) (adsChart n) := by
  intro m n hmn
  refine Set.disjoint_left.2 fun z hm hn => hmn ?_
  exact le_antisymm (le_of_lt_half_pi (hm.1.trans hn.2)) (le_of_lt_half_pi (hn.1.trans hm.2))

/-- The complement of the charts is the lift of the space-like plane `p₀^⊥ = {x₀ = 0}`. -/
theorem not_mem_iUnion_adsChart_iff (z : AdSCover d) :
    z ∉ ⋃ n, adsChart n ↔ (adsCover z : KAmb d).1 = 0 := by
  have hr := adsRad_pos z.space
  simp only [coe_adsCover, adsCoverMap, mul_eq_zero, hr.ne', false_or, Real.cos_eq_zero_iff,
    mem_iUnion, not_exists]
  constructor
  · intro h
    set n : ℤ := ⌊z.angle / π + 1 / 2⌋
    have h1 := Int.floor_le (z.angle / π + 1 / 2)
    have h2 := Int.lt_floor_add_one (z.angle / π + 1 / 2)
    have hpi := pi_pos
    have e1 : (n - 1 / 2) * π ≤ z.angle := by
      have := mul_le_mul_of_nonneg_right h1 hpi.le
      rw [add_mul, div_mul_cancel₀ _ hpi.ne'] at this
      linarith
    have e2 : z.angle < (n + 1 / 2) * π := by
      have := mul_lt_mul_of_pos_right h2 hpi
      rw [add_mul, add_mul, div_mul_cancel₀ _ hpi.ne'] at this
      linarith
    have : z.angle = (n - 1 / 2) * π := by
      by_contra hne
      exact h n ⟨lt_of_le_of_ne e1 (Ne.symm hne), e2⟩
    exact ⟨n - 1, by rw [this]; push_cast; ring⟩
  · rintro ⟨k, hk⟩ n hn
    have h1 := hn.1
    have h2 := hn.2
    rw [hk] at h1 h2
    have := le_of_lt_half_pi (m := n) (n := k) (by nlinarith [pi_pos])
    have := le_of_lt_half_pi (m := k + 1) (n := n) (by push_cast; nlinarith [pi_pos])
    omega

/-- The deck transformation `adsDeck m` moves `𝒜_n` to `𝒜_{n+2m}`. -/
theorem adsDeck_mem_adsChart_iff (n m : ℤ) (z : AdSCover d) :
    adsDeck m z ∈ adsChart (n + 2 * m) ↔ z ∈ adsChart n := by
  simp only [adsChart, mem_setOf_eq, angle_adsDeck]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The lift of `−1` moves `𝒜_n` to `𝒜_{n+1}`. -/
theorem adsNegLift_mem_adsChart_iff (n : ℤ) (z : AdSCover d) :
    adsNegLift z ∈ adsChart (n + 1) ↔ z ∈ adsChart n := by
  simp only [adsChart, mem_setOf_eq, adsNegLift, angle_mk]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem cos_pos_of_mem_adsChart {n : ℤ} {z : AdSCover d} (hz : z ∈ adsChart n) :
    0 < (-1 : ℝ) ^ n * Real.cos z.angle := by
  rw [← Real.cos_sub_int_mul_pi]
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [hz.1, hz.2]

theorem mem_kAffineHalf_adsCover {n : ℤ} {z : AdSCover d} (hz : z ∈ adsChart n) :
    adsCover z ∈ kAffineHalf (d := d) n := by
  have := cos_pos_of_mem_adsChart hz
  have hr := adsRad_pos z.space
  show 0 < (-1 : ℝ) ^ n * (adsRad z.space * Real.cos z.angle)
  nlinarith

theorem fst_ne_zero_of_mem_kAffineHalf {n : ℤ} {q : kModel (-1) d} (hq : q ∈ kAffineHalf n) :
    (q : KAmb d).1 ≠ 0 := by
  intro h
  have : (0 : ℝ) < (-1) ^ n * (q : KAmb d).1 := hq
  rw [h, mul_zero] at this
  exact lt_irrefl _ this

/-- The inverse branch on `𝒜_n`: `θ = nπ + arctan(t/x₀)`. -/
def adsChartInv (n : ℤ) (q : kModel (-1) d) : AdSCover d :=
  mk (n * π + Real.arctan ((q : KAmb d).2.1 / (q : KAmb d).1)) (q : KAmb d).2.2

theorem adsChartInv_mem (n : ℤ) (q : kModel (-1) d) : adsChartInv n q ∈ adsChart n := by
  have h1 := Real.neg_pi_div_two_lt_arctan ((q : KAmb d).2.1 / (q : KAmb d).1)
  have h2 := Real.arctan_lt_pi_div_two ((q : KAmb d).2.1 / (q : KAmb d).1)
  simp only [adsChart, adsChartInv, mem_setOf_eq, angle_mk]
  constructor <;> linarith

theorem adsCover_adsChartInv {n : ℤ} {q : kModel (-1) d} (hq : q ∈ kAffineHalf n) :
    adsCover (adsChartInv n q) = q := by
  have hx := fst_ne_zero_of_mem_kAffineHalf hq
  have hpos : (0 : ℝ) < (-1) ^ n * (q : KAmb d).1 := hq
  have hsq := fst_sq_add_sq_of_mem q.2
  have hr := adsRad_pos (q : KAmb d).2.2
  set x := (q : KAmb d).1
  set t := (q : KAmb d).2.1
  set r := adsRad (q : KAmb d).2.2
  have habs : |x| = (-1) ^ n * x := by
    rcases Int.even_or_odd n with he | ho
    · rw [he.neg_one_zpow, one_mul] at hpos ⊢; exact abs_of_pos hpos
    · rw [ho.neg_one_zpow, neg_one_mul] at hpos ⊢; exact abs_of_neg (by linarith)
  have hs : √(1 + (t / x) ^ 2) = r / |x| := by
    rw [show 1 + (t / x) ^ 2 = (r / |x|) ^ 2 by
      rw [div_pow, div_pow, sq_abs, ← hsq]; field_simp]
    exact Real.sqrt_sq (div_nonneg hr.le (abs_nonneg _))
  have hpow : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rcases Int.even_or_odd n with he | ho
    · rw [he.neg_one_zpow]; norm_num
    · rw [ho.neg_one_zpow]; norm_num
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
  · show r * Real.cos (n * π + Real.arctan (t / x)) = x
    rw [add_comm, Real.cos_add_int_mul_pi, Real.cos_arctan, hs, habs]
    field_simp
    exact hpow
  · show r * Real.sin (n * π + Real.arctan (t / x)) = t
    rw [add_comm, Real.sin_add_int_mul_pi, Real.sin_arctan, hs, habs]
    field_simp
    rw [hpow, one_mul]

theorem adsChartInv_adsCover {n : ℤ} {z : AdSCover d} (hz : z ∈ adsChart n) :
    adsChartInv n (adsCover z) = z := by
  have hr := adsRad_pos z.space
  have hc := cos_pos_of_mem_adsChart hz
  have hc0 : Real.cos z.angle ≠ 0 := by
    intro h; rw [h, mul_zero] at hc; exact lt_irrefl _ hc
  refine ext_iff'.2 ⟨?_, rfl⟩
  show n * π + Real.arctan ((adsRad z.space * Real.sin z.angle) /
    (adsRad z.space * Real.cos z.angle)) = z.angle
  have h1 : (n - 1 / 2) * π < z.angle := hz.1
  have h2 : z.angle < (n + 1 / 2) * π := hz.2
  rw [mul_div_mul_left _ _ hr.ne', ← Real.tan_eq_sin_div_cos, ← Real.tan_sub_int_mul_pi _ n,
    Real.arctan_tan (by linarith) (by linarith)]
  ring

theorem continuousOn_adsChartInv (n : ℤ) :
    ContinuousOn (adsChartInv (d := d) n) (kAffineHalf n) := by
  have hv : Continuous fun q : kModel (-1) d => (q : KAmb d) := continuous_subtype_val
  refine ContinuousOn.prodMk (continuousOn_const.add (Real.continuous_arctan.comp_continuousOn
    (ContinuousOn.div (continuous_fst.comp (continuous_snd.comp hv)).continuousOn
      (continuous_fst.comp hv).continuousOn fun q hq => fst_ne_zero_of_mem_kAffineHalf hq)))
    (continuous_snd.comp (continuous_snd.comp hv)).continuousOn

/-- **`π` maps `𝒜_n` homeomorphically onto the half `{(−1)ⁿ x₀ > 0}` of the affine chart
`𝒜(p₀)`.** -/
def adsChartHomeo (n : ℤ) : adsChart (d := d) n ≃ₜ kAffineHalf (d := d) n where
  toFun z := ⟨adsCover (z : AdSCover d), mem_kAffineHalf_adsCover (n := n) z.2⟩
  invFun q := ⟨adsChartInv n (q : kModel (-1) d), adsChartInv_mem (d := d) n (q : kModel (-1) d)⟩
  left_inv z := by
    apply Subtype.ext
    exact adsChartInv_adsCover (n := n) (z := (z : AdSCover d)) z.2
  right_inv q := by
    apply Subtype.ext
    exact adsCover_adsChartInv (n := n) (q := (q : kModel (-1) d)) q.2
  continuous_toFun := (continuous_adsCover.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuousOn_adsChartInv n).comp_continuous continuous_subtype_val
    fun q => q.2).subtype_mk _

theorem adsChartHomeo_apply (n : ℤ) (z : adsChart (d := d) n) :
    ((adsChartHomeo n z : kAffineHalf (d := d) n) : kModel (-1) d) = adsCover z := rfl

/-- `π` maps the centre of `𝒜_n` to `(−1)ⁿ p₀`. -/
theorem adsCover_adsCentre (n : ℤ) :
    (adsCover (adsCentre (d := d) n) : KAmb d) = (-1 : ℝ) ^ n • kBase d := by
  simp [adsCentre, adsCoverMap, adsRad, kBase, Real.cos_int_mul_pi, Real.sin_int_mul_pi]

/-! ## 5. Time order: `θ` is non-decreasing along causal curves -/

/-- **A future causal curve of `ũAdS`** on `[0, 1]`: continuous, and near every parameter its
development `π ∘ γ` is monotone for the local causal relation `KLe (−1)` of `X₋₁` (FutPast's
`RegClause` read through the developing map `π`; `KLe` is `G₋₁`-invariant, `kle_smul_iff`). -/
def AdSCover.IsCausalCurve (R : KAmb d → KAmb d → Prop) (γ : ℝ → AdSCover d) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε,
    s₁ < s₂ → R (adsCover (γ s₁) : KAmb d) (adsCover (γ s₂) : KAmb d)

/-- `adsTime (π z) (π w) = r r' sin(θ' − θ)`. -/
theorem adsTime_adsCover (z w : AdSCover d) :
    adsTime (adsCover z : KAmb d) (adsCover w : KAmb d) =
      adsRad z.space * adsRad w.space * Real.sin (w.angle - z.angle) := by
  simp only [adsTime, coe_adsCover, adsCoverMap, Real.sin_sub]
  ring

/-- **`θ` is non-decreasing along every future causal curve of `ũAdS`.** -/
theorem monotoneOn_angle_of_isCausalCurve {γ : ℝ → AdSCover d} (hγ : IsCausalCurve (KLe (-1)) γ) :
    MonotoneOn (fun s => (γ s).angle) (Icc 0 1) := by
  obtain ⟨hc, hloc⟩ := hγ
  set f : ℝ → ℝ := fun s => (γ s).angle
  have hfc : ContinuousOn f (Icc 0 1) := continuous_angle.comp_continuousOn hc
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ s' ∈ Icc (0 : ℝ) 1, s < s' → s' < s + δ →
      f s ≤ f s' := by
    intro s hs
    obtain ⟨ε, hε, hR⟩ := hloc s hs
    obtain ⟨η, hη, hcont⟩ := Metric.continuousOn_iff.1 hfc s hs π pi_pos
    refine ⟨min ε η, lt_min hε hη, fun s' hs' h1 h2 => ?_⟩
    have hm1 := min_le_left ε η
    have hm2 := min_le_right ε η
    have hsw : s ∈ parWin s ε := ⟨⟨by linarith, by linarith⟩, hs⟩
    have hs'w : s' ∈ parWin s ε := ⟨⟨by linarith, by linarith⟩, hs'⟩
    have hK := hR s hsw s' hs'w h1
    rw [kle_neg_one_iff (adsCover _).2 (adsCover _).2, adsTime_adsCover] at hK
    have hpos := mul_pos (adsRad_pos (γ s).space) (adsRad_pos (γ s').space)
    have hsin : 0 ≤ Real.sin (f s' - f s) := (mul_nonneg_iff_of_pos_left hpos).1 hK.2.2
    have hd : dist (f s') (f s) < π := hcont s' hs' (by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    rw [Real.dist_eq] at hd
    by_contra hneg
    rw [not_le] at hneg
    have := Real.sin_neg_of_neg_of_neg_pi_lt (x := f s' - f s) (by linarith)
      (by linarith [(abs_lt.1 hd).1])
    linarith
  intro a ha b hb hab
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha.1 hb.2
  have hcl : IsClosed ({x | f a ≤ f x} ∩ Icc a b) := by
    rw [inter_comm]
    exact (hfc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have := hcl.Icc_subset_of_forall_mem_nhdsWithin (show a ∈ {x | f a ≤ f x} from le_refl (f a))
    (fun x hx => by
      obtain ⟨δ, hδ, hδ'⟩ := key x (hsub ⟨hx.2.1, hx.2.2.le⟩)
      have hlt : x < min (x + δ) b := lt_min (by linarith) hx.2.2
      refine mem_of_superset (Ioo_mem_nhdsGT hlt) fun s' hs' => ?_
      have hs'b : s' < b := lt_of_lt_of_le hs'.2 (min_le_right _ _)
      have hs'δ : s' < x + δ := lt_of_lt_of_le hs'.2 (min_le_left _ _)
      exact le_trans hx.1 (hδ' s' (hsub ⟨by linarith [hx.2.1, hs'.1], hs'b.le⟩) hs'.1 hs'δ))
  exact this ⟨hab, le_rfl⟩

/-- **The affine charts are totally ordered in time**: a future causal curve from `𝒜_n` to
`𝒜_m` has `n ≤ m`. -/
theorem le_of_isCausalCurve_adsChart {γ : ℝ → AdSCover d} (hγ : IsCausalCurve (KLe (-1)) γ)
    {n m : ℤ} (h0 : γ 0 ∈ adsChart n) (h1 : γ 1 ∈ adsChart m) : n ≤ m := by
  have hmono := monotoneOn_angle_of_isCausalCurve hγ ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ zero_le_one
  exact le_of_lt_half_pi (h0.1.trans (hmono.trans_lt h1.2))

/-- `KLt` between two points of the time axis `y = 0`: for `0 < θ' − θ < π`. -/
theorem klt_adsCover_axis {θ θ' : ℝ} (h : 0 < θ' - θ) (h' : θ' - θ < π) :
    KLt (-1) (adsCover (mk (d := d) θ 0) : KAmb d) (adsCover (mk (d := d) θ' 0) : KAmb d) := by
  rw [klt_neg_one_iff (adsCover _).2 (adsCover _).2, adsTime_adsCover]
  have hP : kPolar (-1) (adsCover (mk (d := d) θ 0) : KAmb d) (adsCover (mk (d := d) θ' 0)) =
      Real.cos (θ' - θ) := by
    simp [kPolar, adsCoverMap, adsRad, Causal.Flat.minkB, Real.cos_sub]
    ring
  rw [hP]
  simp only [space_mk, angle_mk, adsRad, norm_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi h.le le_rfl h'
  · rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h'.le h
  · simpa using Real.sin_pos_of_pos_of_lt_pi h h'

/-- **Every chart lies in the future of the previous one**: the time axis
`s ↦ ((n + s) π, 0)` is a future time-like curve from the centre of `𝒜_n` to that of
`𝒜_{n+1}`. -/
theorem isCausalCurve_adsCentre (n : ℤ) :
    IsCausalCurve (KLt (-1)) (fun s => mk (d := d) ((n + s) * π) 0) ∧
      mk (d := d) ((n + 0) * π) 0 = adsCentre n ∧ mk (d := d) ((n + 1) * π) 0 = adsCentre (n + 1) := by
  refine ⟨⟨Continuous.continuousOn (by fun_prop), fun s _ => ⟨1 / 2, by norm_num,
    fun s₁ hs₁ s₂ hs₂ h12 => ?_⟩⟩, by simp [adsCentre], by simp [adsCentre]⟩
  have hpi := pi_pos
  have h1 : s₂ - s₁ < 1 := by linarith [hs₁.1.1, hs₂.1.2]
  apply klt_adsCover_axis
  · nlinarith
  · nlinarith

/-! ## 6. Conjugate points: the lifted time-like geodesics of `p̃₀` meet at the centres -/

/-- The radial geodesic `s ↦ exp(sσ)` of `X₋₁` from `p₀`. -/
def kGeod (σ : Causal.Minkowski d) (s : ℝ) : KAmb d := kExp (-1) (s • σ)

/-- **The lift through `p̃₀ = (0, 0)` of the radial time-like geodesic** with unit future
initial vector `σ = (t, x)` (`−t² + |x|² = −1`, `t > 0`):
`u ↦ (u + arctan((t − 1) sin u cos u / (cos² u + t sin² u)), sin u · x)`. -/
def adsGeodLift (σ : Causal.Minkowski d) (u : ℝ) : AdSCover d :=
  mk (u + Real.arctan ((σ.1 - 1) * Real.sin u * Real.cos u /
    (Real.cos u ^ 2 + σ.1 * Real.sin u ^ 2))) (Real.sin u • σ.2)

/-- Unit future time-like vectors. -/
def IsUnitFutureTimelike (σ : Causal.Minkowski d) : Prop :=
  Causal.Flat.minkQ σ = -1 ∧ 0 < σ.1

theorem kC_sq (u : ℝ) : kC (u ^ 2) = Real.cos u := by
  rcases le_or_gt 0 u with hu | hu
  · exact kC_sq_of_nonneg hu
  · rw [show u ^ 2 = (-u) ^ 2 by ring, kC_sq_of_nonneg (by linarith), Real.cos_neg]

theorem kS_sq_mul (u : ℝ) : kS (u ^ 2) * u = Real.sin u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hu0 : u ≠ 0 := hu.ne
    rw [show u ^ 2 = (-u) ^ 2 by ring, kS_sq_of_pos (by linarith), Real.sin_neg]
    field_simp
  · simp
  · rw [kS_sq_of_pos hu]
    field_simp

/-- The radial geodesic of a unit time-like `σ`: `exp(uσ) = (cos u, sin u σ)`. -/
theorem kGeod_eq {σ : Causal.Minkowski d} (hσ : Causal.Flat.minkQ σ = -1) (u : ℝ) :
    kGeod σ u = (Real.cos u, Real.sin u • σ) := by
  have hQ : (-1) * Causal.Flat.minkQ (u • σ) = u ^ 2 := by
    rw [Causal.Flat.minkQ_smul, hσ]; ring
  simp only [kGeod, kExp, hQ, kC_sq, smul_smul, kS_sq_mul]

theorem one_le_of_isUnitFutureTimelike {σ : Causal.Minkowski d} (hσ : IsUnitFutureTimelike σ) :
    1 ≤ σ.1 := by
  obtain ⟨h1, h2⟩ := hσ
  simp only [Causal.Flat.minkQ] at h1
  nlinarith [sq_nonneg ‖σ.2‖]

/-- The denominator `cos² u + t sin² u ≥ 1`. -/
theorem one_le_geodDen {σ : Causal.Minkowski d} (hσ : IsUnitFutureTimelike σ) (u : ℝ) :
    1 ≤ Real.cos u ^ 2 + σ.1 * Real.sin u ^ 2 := by
  have := one_le_of_isUnitFutureTimelike hσ
  have h := Real.sin_sq_add_cos_sq u
  nlinarith [mul_nonneg (sub_nonneg.2 this) (sq_nonneg (Real.sin u))]

theorem continuous_adsGeodLift {σ : Causal.Minkowski d} (hσ : IsUnitFutureTimelike σ) :
    Continuous (adsGeodLift σ) := by
  unfold adsGeodLift
  refine AdSCover.continuous_mk' (continuous_id.add (Real.continuous_arctan.comp ?_)) (by fun_prop)
  exact Continuous.div (by fun_prop) (by fun_prop)
    fun u => (lt_of_lt_of_le one_pos (one_le_geodDen hσ u)).ne'

/-- **It is a lift**: `π ∘ lift = exp(· σ)`. -/
theorem adsCover_adsGeodLift {σ : Causal.Minkowski d} (hσ : IsUnitFutureTimelike σ) (u : ℝ) :
    (adsCover (adsGeodLift σ u) : KAmb d) = kGeod σ u := by
  rw [kGeod_eq hσ.1]
  have ht1 := one_le_of_isUnitFutureTimelike hσ
  have hD := one_le_geodDen hσ u
  have hx : ‖σ.2‖ ^ 2 = σ.1 ^ 2 - 1 := by
    have := hσ.1; simp only [Causal.Flat.minkQ] at this; linarith
  have hsc := Real.sin_sq_add_cos_sq u
  set D := Real.cos u ^ 2 + σ.1 * Real.sin u ^ 2 with hDdef
  set N := (σ.1 - 1) * Real.sin u * Real.cos u with hNdef
  set r := adsRad (Real.sin u • σ.2) with hrdef
  have hr : 0 < r := adsRad_pos _
  have hr2 : r ^ 2 = D ^ 2 + N ^ 2 := by
    rw [hrdef, adsRad_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hx, hDdef, hNdef]
    linear_combination (-(Real.cos u ^ 2 + σ.1 ^ 2 * Real.sin u ^ 2 + 1)) * hsc
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD
  have hs : √(1 + (N / D) ^ 2) = r / D := by
    rw [show 1 + (N / D) ^ 2 = (r / D) ^ 2 by rw [div_pow, div_pow, hr2]; field_simp]
    exact Real.sqrt_sq (div_nonneg hr.le hD0.le)
  have hcos : Real.cos (Real.arctan (N / D)) = D / r := by
    rw [Real.cos_arctan, hs]; field_simp
  have hsin : Real.sin (Real.arctan (N / D)) = N / r := by
    rw [Real.sin_arctan, hs]; field_simp
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show r * Real.cos (u + Real.arctan (N / D)) = Real.cos u
    rw [Real.cos_add, hcos, hsin]
    field_simp
    rw [hDdef, hNdef]
    linear_combination (Real.cos u) * hsc
  · show r * Real.sin (u + Real.arctan (N / D)) = Real.sin u * σ.1
    rw [Real.sin_add, hcos, hsin]
    field_simp
    rw [hDdef, hNdef]
    linear_combination (σ.1 * Real.sin u) * hsc

theorem adsGeodLift_zero (σ : Causal.Minkowski d) : adsGeodLift σ 0 = adsCentre 0 := by
  simp [adsGeodLift, adsCentre]

/-- **The** lift: any continuous lift through `p̃₀` is it. -/
theorem eq_adsGeodLift {σ : Causal.Minkowski d} (hσ : IsUnitFutureTimelike σ) {c : ℝ → AdSCover d}
    (hc : Continuous c) (hπ : ∀ u, (adsCover (c u) : KAmb d) = kGeod σ u)
    (h0 : c 0 = adsCentre 0) : c = adsGeodLift σ :=
  isCoveringMap_adsCover.eq_of_comp_eq hc (continuous_adsGeodLift hσ)
    (funext fun u => Subtype.ext ((hπ u).trans (adsCover_adsGeodLift hσ u).symm)) 0
    (h0.trans (adsGeodLift_zero σ).symm)

/-- **Every lifted time-like geodesic of `p̃₀` passes through every centre** `(nπ, 0)`, at
`u = nπ`. -/
theorem adsGeodLift_mul_pi {σ : Causal.Minkowski d} (n : ℤ) :
    adsGeodLift σ (n * π) = adsCentre n := by
  simp [adsGeodLift, adsCentre, Real.sin_int_mul_pi]

/-- **The instance**: the radial time-like geodesic `σ = e_t` of `p₀` lifts to the time axis
`u ↦ (u, 0)`, which meets the centre of every `𝒜_n`. -/
theorem adsGeodLift_timeUnit (u : ℝ) :
    adsGeodLift ((1, 0) : Causal.Minkowski d) u = mk u 0 ∧
      IsUnitFutureTimelike ((1, 0) : Causal.Minkowski d) := by
  refine ⟨by simp [adsGeodLift], ?_, one_pos⟩
  simp [Causal.Flat.minkQ]

/-- **The points conjugate to `p̃₀` are precisely the centres of the `𝒜_n`** (`d ≥ 1`): a point
lies on every lifted time-like geodesic of `p̃₀` iff it is some `(nπ, 0)`. -/
theorem forall_mem_range_adsGeodLift_iff (hd : 0 < d) (q : AdSCover d) :
    (∀ σ : Causal.Minkowski d, IsUnitFutureTimelike σ → q ∈ range (adsGeodLift σ)) ↔
      ∃ n : ℤ, q = adsCentre n := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h _ (adsGeodLift_timeUnit 0).2
    rw [(adsGeodLift_timeUnit u).1] at hu
    let x : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have hx : ‖x‖ = 1 := by simp [x]
    have hσ : IsUnitFutureTimelike ((√2, x) : Causal.Minkowski d) := by
      refine ⟨?_, by positivity⟩
      simp only [Causal.Flat.minkQ, hx]
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    obtain ⟨v, hv⟩ := h _ hσ
    have h2 := congrArg AdSCover.space (hv.trans hu.symm)
    simp only [adsGeodLift, space_mk] at h2
    have hsin : Real.sin v = 0 := by
      rcases smul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd (by rw [h, norm_zero] : ‖x‖ = 0) (by rw [hx]; norm_num)
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hsin
    refine ⟨n, ?_⟩
    rw [← hv, ← hn, adsGeodLift_mul_pi]
  · rintro ⟨n, rfl⟩ σ _
    exact ⟨n * π, adsGeodLift_mul_pi n⟩

/-- **The first conjugate point in the future**, `p₀⁺ = (π, 0)`, centre of `𝒜_1`; and
`p₀⁻ = (−π, 0)`, centre of `𝒜_{−1}`. -/
def adsConjPlus : AdSCover d := adsCentre 1

/-- The first conjugate point in the past, `p₀⁻ = (−π, 0)`. -/
def adsConjMinus : AdSCover d := adsCentre (-1)

/-- **`p₀⁺` is the first one in the future**: a conjugate point with `θ > 0` has `θ ≥ π`. -/
theorem adsConj_first {n : ℤ} (h : 0 < (adsCentre (d := d) n).angle) :
    (adsConjPlus (d := d)).angle ≤ (adsCentre (d := d) n).angle := by
  simp only [adsConjPlus, adsCentre, angle_mk] at h ⊢
  have hn : (0 : ℝ) < n := pos_of_mul_pos_left h pi_pos.le
  have : (1 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast hn)
  push_cast
  nlinarith [pi_pos]

/-- `p₀^±` both project to `−p₀`. -/
theorem adsCover_adsConj :
    (adsCover (adsConjPlus (d := d)) : KAmb d) = -kBase d ∧
      (adsCover (adsConjMinus (d := d)) : KAmb d) = -kBase d := by
  simp only [adsConjPlus, adsConjMinus, adsCover_adsCentre]
  norm_num

/-- **The conjugate point `p₀⁺` is reached from `p̃₀` by a future time-like curve**, and every
later conjugate point `(nπ, 0)`, `n ≥ 1`, from `p₀⁺` (the time axis, `isCausalCurve_adsCentre`). -/
theorem isCausalCurve_adsConjPlus :
    IsCausalCurve (KLt (-1)) (fun s => mk (d := d) ((0 + s) * π) 0) ∧
      mk (d := d) ((0 + 0) * π) 0 = adsCentre 0 ∧ mk (d := d) ((0 + 1) * π) 0 = adsConjPlus := by
  have := isCausalCurve_adsCentre (d := d) 0
  simp only [Int.cast_zero, zero_add] at this ⊢
  exact ⟨this.1, this.2.1, this.2.2⟩

/-- **Conjugate points in the future of `p̃₀` are centres with `n ≥ 0`**: a future causal curve
from `p̃₀ = adsCentre 0` to `adsCentre n` forces `0 ≤ n`. -/
theorem nonneg_of_isCausalCurve_adsCentre {γ : ℝ → AdSCover d} (hγ : IsCausalCurve (KLe (-1)) γ)
    {n : ℤ} (h0 : γ 0 = adsCentre 0) (h1 : γ 1 = adsCentre n) : 0 ≤ n :=
  le_of_isCausalCurve_adsChart hγ (h0 ▸ adsCentre_mem 0) (h1 ▸ adsCentre_mem n)

/-- **The time axis is time-like**: for `θ < θ'`, `s ↦ (θ + s(θ' − θ), 0)` is a future
time-like curve from `(θ, 0)` to `(θ', 0)`. -/
theorem isCausalCurve_axis {θ θ' : ℝ} (h : θ < θ') :
    IsCausalCurve (KLt (-1)) (fun s => mk (d := d) (θ + s * (θ' - θ)) 0) := by
  have hΔ : 0 < θ' - θ := sub_pos.2 h
  refine ⟨Continuous.continuousOn (by fun_prop), fun s _ => ⟨π / (2 * (θ' - θ)), by positivity,
    fun s₁ hs₁ s₂ hs₂ h12 => ?_⟩⟩
  have hw : s₂ - s₁ < π / (θ' - θ) := by
    have := hs₁.1.1; have := hs₂.1.2
    have e : π / (θ' - θ) = 2 * (π / (2 * (θ' - θ))) := by field_simp
    linarith
  have hw' : (s₂ - s₁) * (θ' - θ) < π := by
    rwa [lt_div_iff₀ hΔ] at hw
  apply klt_adsCover_axis
  · nlinarith
  · nlinarith

/-- **`p₀⁺` is the first conjugate point in the future** (l.463–464): every conjugate point
`(nπ, 0)` with `n ≥ 2` lies in the chronological future of `p₀⁺`, by a future time-like curve. -/
theorem exists_isCausalCurve_adsConjPlus {n : ℤ} (hn : 2 ≤ n) :
    ∃ γ : ℝ → AdSCover d, IsCausalCurve (KLt (-1)) γ ∧ γ 0 = adsConjPlus ∧ γ 1 = adsCentre n := by
  have h : (1 : ℝ) * π < n * π := by
    have : (1 : ℝ) < n := by exact_mod_cast (show (1 : ℤ) < n by omega)
    nlinarith [pi_pos]
  refine ⟨_, isCausalCurve_axis h, ?_, ?_⟩
  · simp [adsConjPlus, adsCentre]
  · simp [adsCentre]

/-- **The definition of causal curves is chart-independent**: near every point of the source of
a chart `e` of the maximal atlas, `KLe (−1)` read through `e` is `KLe (−1)` read through `π`
(`e = g⁻¹ • π` locally and `KLe` is `G₋₁`-invariant). -/
theorem kle_chart_iff {e : OpenPartialHomeomorph (AdSCover d) (kModel (-1) d)}
    (he : e ∈ (gxGroupoid (kGroup (-1) d) (kModel (-1) d)).maximalAtlas (AdSCover d))
    {x : AdSCover d} (hx : x ∈ e.source) :
    ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, (KLe (-1) (e a : KAmb d) (e b : KAmb d) ↔
      KLe (-1) (adsCover a : KAmb d) (adsCover b : KAmb d)) := by
  rw [maximalAtlas_adsCover] at he
  obtain ⟨g, hg⟩ := he x hx
  refine ⟨_, hg, fun a ha b hb => ?_⟩
  have ha' : adsCover a = g • e a := by simpa [chartAt_self_eq] using ha
  have hb' : adsCover b = g • e b := by simpa [chartAt_self_eq] using hb
  rw [ha', hb']
  exact (kle_smul_iff g (e a).2 (e b : KAmb d)).symm

/-! ## 7. The conformal model `𝔻ᵈ × ℝ` (l.446–447) -/

theorem norm_lt_adsRad (y : EuclideanSpace ℝ (Fin d)) : ‖y‖ < adsRad y := by
  rw [adsRad]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- **The conformal model**: `ũAdS ≃ₜ ℝ × 𝔻ᵈ`, `(θ, y) ↦ (θ, y / (1 + √(1 + |y|²)))`, inverse
`(θ, u) ↦ (θ, 2u / (1 − |u|²))`. -/
def adsConformal : AdSCover d ≃ₜ ℝ × Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 where
  toFun z := (z.angle, ⟨(1 + adsRad z.space)⁻¹ • z.space, by
    have h1 := norm_lt_adsRad z.space
    have h2 := adsRad_pos z.space
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (by linarith : 0 < 1 + adsRad z.space), inv_mul_lt_iff₀ (by linarith)]
    linarith⟩)
  invFun p := mk p.1 ((2 / (1 - ‖(p.2 : EuclideanSpace ℝ (Fin d))‖ ^ 2)) • (p.2 : _))
  left_inv z := by
    have h1 := norm_lt_adsRad z.space
    have h2 := adsRad_pos z.space
    have h3 := adsRad_sq z.space
    have hpos : 0 < 1 + adsRad z.space := by linarith
    refine ext_iff'.2 ⟨rfl, ?_⟩
    simp only [space_mk, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, smul_smul]
    have : 2 / (1 - ((1 + adsRad z.space)⁻¹ * ‖z.space‖) ^ 2) * (1 + adsRad z.space)⁻¹ = 1 := by
      have hne : (1 + adsRad z.space) ^ 2 - ‖z.space‖ ^ 2 ≠ 0 := by nlinarith
      field_simp
      nlinarith
    rw [this, one_smul]
  right_inv p := by
    obtain ⟨θ, u, hu⟩ := p
    have hu' : ‖u‖ < 1 := mem_ball_zero_iff.1 hu
    have hs : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
    have hden : 0 < 1 - ‖u‖ ^ 2 := by linarith
    have hr : adsRad ((2 / (1 - ‖u‖ ^ 2)) • u) = (1 + ‖u‖ ^ 2) / (1 - ‖u‖ ^ 2) := by
      rw [adsRad, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [show 1 + (2 / (1 - ‖u‖ ^ 2) * ‖u‖) ^ 2 = ((1 + ‖u‖ ^ 2) / (1 - ‖u‖ ^ 2)) ^ 2 by
        field_simp; ring]
      exact Real.sqrt_sq (by positivity)
    refine Prod.ext rfl (Subtype.ext ?_)
    show (1 + adsRad ((2 / (1 - ‖u‖ ^ 2)) • u))⁻¹ • ((2 / (1 - ‖u‖ ^ 2)) • u) = u
    rw [hr, smul_smul]
    have : (1 + (1 + ‖u‖ ^ 2) / (1 - ‖u‖ ^ 2))⁻¹ * (2 / (1 - ‖u‖ ^ 2)) = 1 := by
      field_simp; ring
    rw [this, one_smul]
  continuous_toFun := by
    refine continuous_angle.prodMk (Continuous.subtype_mk ?_ _)
    refine Continuous.smul (Continuous.inv₀ (continuous_const.add
      (continuous_adsRad.comp continuous_space)) fun z => ?_) continuous_space
    have := adsRad_pos z.space
    exact (by linarith : (0 : ℝ) < 1 + adsRad z.space).ne'
  continuous_invFun := by
    refine AdSCover.continuous_mk' continuous_fst (Continuous.smul ?_ (continuous_subtype_val.comp
      continuous_snd))
    refine Continuous.div continuous_const (by fun_prop) fun p => ?_
    have hu' : ‖(p.2 : EuclideanSpace ℝ (Fin d))‖ < 1 := mem_ball_zero_iff.1 p.2.2
    nlinarith [norm_nonneg (p.2 : EuclideanSpace ℝ (Fin d))]

/-- The conformal model keeps the time coordinate `θ`. -/
theorem adsConformal_fst (z : AdSCover d) : (adsConformal z).1 = z.angle := rfl

end GX
