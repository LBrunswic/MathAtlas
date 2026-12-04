import GX.BBS.AdSCoverFutures
import GX.BBS.FlatSheet

/-!
# `ũAdS₃` is a static spacetime: `adsCoverCausality` is lean-causal's `staticCausality` over the gnomonic hemisphere, hence push-up in every open set

Target `T-bbs-ads-cover-static` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N20 § 2), the regular half of `T-bbs-s6-pushup`. Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.446–448 (background prose, no ledger label; nothing is
marked). 0 `sorry`, standard axioms only; imports the strict `GX.BBS.AdSCoverFutures` and
`GX.BBS.FlatSheet` (lean-causal only through them, DEC-33).

> One needs also to consider the universal covering $\uAdS_3$. It is conformally isometric to
> $\D^2 \times \R$ equipped with the metric $ds^2_0 - dt^2$. (l.446–448)

## Main declarations

* **The hemisphere** (every `d`). `GX.AdSHemi d`: `ℝᵈ` (the gnomonic coordinate `y`, a one-field
  structure) with the round distance `d(p, q) = ∠(Y_p, Y_q)` of `GX.adsSphDist`
  (`GX.AdSHemi.instMetricSpace`). Its topology is the Euclidean one (`GX.AdSHemi.continuous_of`,
  `GX.AdSHemi.continuous_coord`, through the chord bound
  `GX.AdSHemi.norm_sub_le_angle_of_norm_eq_one`). **It is a geodesic space**
  (`GX.AdSHemi.instGeodesicSpace`): `GX.AdSHemi.exists_geodesic_segment` gives a constant-speed
  geodesic whose coordinate stays on the Euclidean segment (the arc-length reparametrisation of
  the gnomonic segment, by the additivity `GX.adsSphDist_adsFutCurve_add` and the intermediate
  value theorem).
* **The homeomorphism** `GX.adsStaticHomeo : AdSCover d ≃ₜ ℝ × AdSHemi d`, `(θ, y) ↦ (θ, y)`.
* **The basis** of boxes `(a, b) × K`, `K` Euclidean-convex (`GX.IsAdSBox`, `GX.exists_isAdSBox`).
  The curve of record `adsFutCurve z w` stays in every box containing `z, w`
  (`GX.adsFutCurve_mem_of_isAdSBox`); the slab hypothesis of `adsCoverCausality_le_iff_adsSphDist`
  is relaxed to « `U` contains `adsFutCurve z w` »
  (`GX.adsCoverCausality_le_iff_adsSphDist_of_adsFutCurve_mem`, `_lt_`). On a box both sides read
  `d ≤ Δθ`, `d < Δθ` (`GX.adsCoverCausality_le_iff_of_isAdSBox`, `_lt_`; `GX.staticLe_of_isAdSBox`,
  `GX.staticLt_of_isAdSBox`).
* **The identification**, **`GX.adsCoverCausality_iff_static`**: for every open `U` and all `x, y`,
  `x ≤_U y ↔ e x ≤_{e(U)} e y` and `x ≪_U y ↔ e x ≪_{e(U)} e y` in
  `Causal.staticCausality (AdSHemi 2)`, `e = adsStaticHomeo`: the relational form of
  `Causal.IsCausalIso` (`Causal.isCausalIso_iff`, a name not reachable from `GX`). Proof: both
  causalities are absolutely minimal on every open set
  (`GX.SingularChartStructure.precausality_absolutelyMinimalOn`,
  `Causal.Causality.CausallyArcConnectedOn.absolutelyMinimalOn` of
  `Causal.staticCausality.causallyArcConnected`), and they agree on the boxes; the argument of
  `Causal.Causality.eq_of_agree_on_basis`, run across `e`.
* **Push-up**: **`GX.adsCoverCausality_pushUp`** (`adsCoverCausality.PushUp`) and
  `GX.adsCoverCausality_pushUpOn` (every open subset), from
  `Causal.staticLt_of_staticLt_of_staticLe` and `Causal.staticLt_of_staticLe_of_staticLt`.
* **Instance** (`GX.adsCoverStatic_instance`): `p̃₀ ≪ (1, 0) ≤ (2, 0)`, and push-up gives
  `p̃₀ ≪ (2, 0)`.

## Hypothesis checklist

| BBS l.446–448 / N20 § 2 | here |
|---|---|
| « conformally isometric to `𝔻² × ℝ`, metric `ds₀² − dt²`, `(𝔻², ds₀²)` a hemisphere » | ⚠ read causally: the Causality of `ũAdS₃` is the static one over the round hemisphere (`adsCoverCausality_iff_static`); no Lorentzian metric or conformal factor is formalized |
| `𝔻²` | ✓ the open hemisphere in the gnomonic chart, `AdSHemi 2` (round metric, Euclidean topology) |
| static spacetime over a geodesic space | ✓ `Causal.GeodesicSpace (AdSHemi d)`, proved, every `d` |
| the identification by agreement on a basis (N20 § 2) | ✓ on the boxes `(a, b) × K`, `K` Euclidean-convex (no convexity of geodesic balls is needed: Euclidean balls are convex and the geodesic of `H` is the Euclidean segment) |
| push-up | ✓ in every open set, and in every open subset seen as a spacetime |

## SCOPE (disclosed)

* **(a) Relational form.** The identification is stated as the pair of iff's of
  `Causal.isCausalIso_iff`, not as `Causal.IsCausalIso` or an equality with
  `Causal.Causality.transport`, which live in `Causal.CausalIsoInvariance` and are not imported by
  any strict `GX` module (DEC-33). The content is the same.
* **(b) `d`.** The hemisphere, its geodesics and the homeomorphism are at every `d`; the
  Causality statements at `d = 2` (`adsCoverCausality`).
* **(c) Not here.** Push-up at the regular points of a singular AdS structure (charts lifted to
  `ũAdS₃`, `T-bbs-s6-pushup-regular`) and at line points (`T-bbs-s6-pushup`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.FlatSheet` and `GX.BBS.AdSCoverFutures`.
-/

noncomputable section

open Set Filter Topology Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace GX

open AdSCover

variable {d : ℕ}

/-! ## 1. The gnomonic hemisphere as a metric space -/

/-- **The open hemisphere in the gnomonic coordinate**: `ℝᵈ` (a one-field structure) carrying the
spherical distance `d(Y_y, Y_{y'})` of `GX.adsSphDist` instead of the Euclidean one. -/
@[ext] structure AdSHemi (d : ℕ) : Type where
  /-- The point of the hemisphere of gnomonic coordinate `y`. -/
  of ::
  /-- The gnomonic coordinate of a point of the hemisphere. -/
  coord : EuclideanSpace ℝ (Fin d)

namespace AdSHemi

theorem adsSphDist_eq_zero_iff (y y' : EuclideanSpace ℝ (Fin d)) :
    adsSphDist (mk 0 y : AdSCover d) (mk 0 y') = 0 ↔ y = y' := by
  constructor
  · intro h
    rw [adsSphDist_eq_angle, angle_eq_zero_iff] at h
    obtain ⟨-, r, -, hr⟩ := h
    have h1 := congrArg (fun v => (WithLp.ofLp v).1) hr
    have h2 := congrArg (fun v => (WithLp.ofLp v).2) hr
    simp only [adsConfVec, space_mk, WithLp.ofLp_smul, WithLp.ofLp_toLp, Prod.smul_mk,
      smul_eq_mul, mul_one] at h1 h2
    rw [h2, ← h1, one_smul]
  · rintro rfl; exact adsSphDist_self _

/-- **The round metric of the hemisphere**: `d(p, q) = ∠(Y_p, Y_q)` (`GX.adsSphDist`). -/
instance instMetricSpace : MetricSpace (AdSHemi d) where
  dist p q := adsSphDist (mk 0 (coord p) : AdSCover d) (mk 0 (coord q))
  dist_self p := adsSphDist_self _
  dist_comm p q := adsSphDist_comm _ _
  dist_triangle p q r := adsSphDist_triangle _ _ _
  eq_of_dist_eq_zero h := AdSHemi.ext ((adsSphDist_eq_zero_iff _ _).1 h)

theorem dist_eq (p q : AdSHemi d) :
    dist p q = adsSphDist (mk 0 (coord p) : AdSCover d) (mk 0 (coord q)) := rfl

/-- The distance from `Y_y` along the gnomonic segment `y + u (y' − y)`. -/
theorem adsSphDist_seg_add (y y' : EuclideanSpace ℝ (Fin d)) {u₁ u₂ : ℝ} (h0 : 0 ≤ u₁)
    (h12 : u₁ ≤ u₂) :
    adsSphDist (mk 0 y : AdSCover d) (mk 0 (y + u₂ • (y' - y))) =
      adsSphDist (mk 0 y : AdSCover d) (mk 0 (y + u₁ • (y' - y))) +
        adsSphDist (mk 0 (y + u₁ • (y' - y)) : AdSCover d) (mk 0 (y + u₂ • (y' - y))) :=
  adsSphDist_adsFutCurve_add (mk 0 y) (mk 0 y') h0 h12

/-- **The hemisphere is a geodesic space**, along the gnomonic segment: a constant-speed geodesic
whose gnomonic coordinate stays on the Euclidean segment. -/
theorem exists_geodesic_segment (p q : AdSHemi d) :
    ∃ g : ℝ → AdSHemi d, g 0 = p ∧ g 1 = q ∧
      (∀ s ∈ Icc (0 : ℝ) 1, coord (g s) ∈ segment ℝ (coord p) (coord q)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, dist (g s) (g s') = |s - s'| * dist p q := by
  set y := coord p
  set y' := coord q
  set seg : ℝ → EuclideanSpace ℝ (Fin d) := fun u => y + u • (y' - y) with hseg
  set φ : ℝ → ℝ := fun u => adsSphDist (mk 0 y : AdSCover d) (mk 0 (seg u)) with hφ
  set D := dist p q
  have hD : D = adsSphDist (mk 0 y : AdSCover d) (mk 0 y') := rfl
  have hφ0 : φ 0 = 0 := by simp [hφ, hseg, adsSphDist_self]
  have hφ1 : φ 1 = D := by simp [hφ, hseg, hD]
  have hφc : Continuous φ := by
    have : Continuous seg := by rw [hseg]; fun_prop
    exact (continuous_adsSphDist_right _).comp (continuous_mk.comp (continuous_const.prodMk this))
  have hadd : ∀ u₁ u₂, 0 ≤ u₁ → u₁ ≤ u₂ →
      adsSphDist (mk 0 (seg u₁) : AdSCover d) (mk 0 (seg u₂)) = φ u₂ - φ u₁ := by
    intro u₁ u₂ h0 h12
    have := adsSphDist_seg_add y y' h0 h12
    simp only [hφ, hseg]
    linarith
  have hex : ∀ s : ℝ, ∃ u ∈ Icc (0 : ℝ) 1, s ∈ Icc (0 : ℝ) 1 → φ u = s * D := by
    intro s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · have hmem : s * D ∈ Icc (φ 0) (φ 1) := by
        rw [hφ0, hφ1]
        have hD0 : 0 ≤ D := dist_nonneg
        exact ⟨mul_nonneg hs.1 hD0, by nlinarith [hs.2]⟩
      obtain ⟨u, hu, hφu⟩ := intermediate_value_Icc zero_le_one hφc.continuousOn hmem
      exact ⟨u, hu, fun _ => hφu⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun h => absurd h hs⟩
  choose U hU hUφ using hex
  have hdist : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      adsSphDist (mk 0 (seg (U s)) : AdSCover d) (mk 0 (seg (U s'))) = |s - s'| * D := by
    have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, U s ≤ U s' →
        adsSphDist (mk 0 (seg (U s)) : AdSCover d) (mk 0 (seg (U s'))) = |s - s'| * D := by
      intro s hs s' hs' hle
      rw [hadd _ _ (hU s).1 hle, hUφ s' hs', hUφ s hs]
      have hD0 : 0 ≤ D := dist_nonneg
      have hnn : 0 ≤ s' * D - s * D := by
        rw [← hUφ s' hs', ← hUφ s hs, ← hadd _ _ (hU s).1 hle]; exact adsSphDist_nonneg _ _
      rcases le_total s s' with h | h
      · rw [abs_of_nonpos (by linarith)]; ring
      · rcases hD0.eq_or_lt with h0 | h0
        · rw [← h0]; ring
        · have : s' * D - s * D = (s' - s) * D := by ring
          rw [this] at hnn
          have : s' - s ≥ 0 := by
            by_contra hc; have hc' := not_le.1 hc; nlinarith
          rw [show s = s' by linarith]; simp
    intro s hs s' hs'
    rcases le_total (U s) (U s') with h | h
    · exact key s hs s' hs' h
    · rw [adsSphDist_comm, key s' hs' s hs h, abs_sub_comm]
  have hS0 : seg (U 0) = y := by
    have h := hUφ 0 ⟨le_rfl, zero_le_one⟩
    rw [zero_mul] at h
    exact ((adsSphDist_eq_zero_iff _ _).1 h).symm
  have hS1 : seg (U 1) = y' := by
    have h1 := hUφ 1 ⟨zero_le_one, le_rfl⟩
    have h := hadd (U 1) 1 (hU 1).1 (hU 1).2
    have hs1 : seg 1 = y' := by simp [hseg]
    rw [hs1, h1, hφ1, one_mul, sub_self] at h
    exact (adsSphDist_eq_zero_iff _ _).1 h
  refine ⟨fun s => of (seg (U s)), ?_, ?_, fun s _ => ?_, fun s hs s' hs' => hdist s hs s' hs'⟩
  · show of (seg (U 0)) = p
    rw [hS0]
  · show of (seg (U 1)) = q
    rw [hS1]
  · show seg (U s) ∈ segment ℝ y y'
    rw [segment_eq_image']
    exact ⟨U s, hU s, rfl⟩

/-- **The hemisphere is a `Causal.GeodesicSpace`.** -/
instance instGeodesicSpace : Causal.GeodesicSpace (AdSHemi d) where
  exists_geodesic p q := by
    obtain ⟨g, h0, h1, -, h⟩ := exists_geodesic_segment p q
    exact ⟨g, h0, h1, h⟩

/-- **The chord is at most the arc**: `‖u − v‖ ≤ ∠(u, v)` for unit vectors. -/
theorem norm_sub_le_angle_of_norm_eq_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖u - v‖ ≤ angle u v := by
  have h := norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle u v
  rw [hu, hv] at h
  have hc := Real.one_sub_sq_div_two_le_cos (x := angle u v)
  have h0 := angle_nonneg u v
  have hn := norm_nonneg (u - v)
  nlinarith

/-- The point `Y_y` of the round hemisphere, as a function on `AdSHemi d`; it is 1-Lipschitz. -/
theorem lipschitzWith_adsHemi :
    LipschitzWith 1 fun p : AdSHemi d => adsHemi (mk 0 (coord p) : AdSCover d) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm]
  exact norm_sub_le_angle_of_norm_eq_one (norm_adsHemi _) (norm_adsHemi _)

/-- **The topology of the round metric is the Euclidean one** (one half): `coord` is continuous. -/
theorem continuous_coord : Continuous (coord (d := d)) := by
  set Ψ := fun p : AdSHemi d => WithLp.ofLp (adsHemi (mk 0 (coord p) : AdSCover d))
  have hΨ : Continuous Ψ := (WithLp.prod_continuous_ofLp 2 _ _).comp lipschitzWith_adsHemi.continuous
  have h1 : Continuous fun p => (Ψ p).1 := continuous_fst.comp hΨ
  have h2 : Continuous fun p => (Ψ p).2 := continuous_snd.comp hΨ
  have hne : ∀ p, (Ψ p).1 ≠ 0 := fun p => (adsHemi_fst_pos _).ne'
  have e : (coord (d := d)) = fun p => ((Ψ p).1)⁻¹ • (Ψ p).2 := by
    funext p
    have hr := (adsRad_pos (coord p)).ne'
    simp only [Ψ, adsHemi, adsConfVec, space_mk, WithLp.ofLp_smul,
      Prod.smul_mk, smul_eq_mul, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hr, one_smul]
  rw [e]
  exact (h1.inv₀ hne).smul h2

/-- **The topology of the round metric is the Euclidean one** (other half): `of` is continuous. -/
theorem continuous_of : Continuous (of (d := d)) := by
  rw [continuous_iff_continuous_dist]
  have e : (fun x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      dist (of x.1) (of x.2)) =
      fun x => adsSphDist (mk 0 x.1 : AdSCover d) (mk 0 x.2) := rfl
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (mk 0 x.1 : AdSCover d) := continuous_mk.comp (continuous_const.prodMk continuous_fst)
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (mk 0 x.2 : AdSCover d) := continuous_mk.comp (continuous_const.prodMk continuous_snd)
  have h3 := Continuous.comp (g := fun p : AdSCover d × AdSCover d => adsSphDist p.1 p.2)
    continuous_adsSphDist (h1.prodMk h2)
  rw [e]
  exact h3

end AdSHemi

open AdSHemi

/-- **`ũAdS ≃ₜ ℝ × H`**, `(θ, y) ↦ (θ, y)`, `H` the gnomonic hemisphere with its round metric. -/
def adsStaticHomeo : AdSCover d ≃ₜ ℝ × AdSHemi d where
  toFun z := (z.angle, of z.space)
  invFun p := mk p.1 (coord p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_angle.prodMk (continuous_of.comp continuous_space)
  continuous_invFun := continuous_mk.comp (continuous_fst.prodMk (continuous_coord.comp continuous_snd))

@[simp] theorem adsStaticHomeo_apply (z : AdSCover d) :
    adsStaticHomeo z = (z.angle, of z.space) := rfl

@[simp] theorem adsStaticHomeo_symm_apply (p : ℝ × AdSHemi d) :
    adsStaticHomeo.symm p = mk p.1 (coord p.2) := rfl

/-- The hemisphere distance of the images is `d(Y_z, Y_w)`. -/
theorem dist_adsStaticHomeo (z w : AdSCover d) :
    dist (adsStaticHomeo z).2 (adsStaticHomeo w).2 = adsSphDist z w := rfl

/-! ## 2. The basis of boxes `(a, b) × K`, `K` convex -/

/-- `O` is a **box** `(a, b) × K` of `ũAdS`, `K` Euclidean-convex in the gnomonic coordinate. -/
def IsAdSBox (O : Set (AdSCover d)) : Prop :=
  ∃ a b : ℝ, ∃ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K ∧
    O = {z | z.angle ∈ Ioo a b ∧ z.space ∈ K}

/-- **The open boxes form a basis** of the topology of `ũAdS`. -/
theorem exists_isAdSBox (U : TopologicalSpace.Opens (AdSCover d)) {x : AdSCover d} (hx : x ∈ U) :
    ∃ O : TopologicalSpace.Opens (AdSCover d), IsAdSBox (O : Set (AdSCover d)) ∧ O ≤ U ∧ x ∈ O := by
  have hU : IsOpen ((U : Set (AdSCover d)) : Set (ℝ × EuclideanSpace ℝ (Fin d))) := U.isOpen
  obtain ⟨u, v, hu, hv, hxu, hxv, huv⟩ := isOpen_prod_iff.1 hU x.angle x.space hx
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu _ hxu
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv _ hxv
  refine ⟨⟨{z | z.angle ∈ Ioo (x.angle - ε) (x.angle + ε) ∧ z.space ∈ Metric.ball x.space δ},
    (isOpen_Ioo.preimage continuous_angle).inter
      ((Metric.isOpen_ball (x := x.space) (ε := δ)).preimage continuous_space)⟩,
    ⟨_, _, _, convex_ball _ _, rfl⟩, fun z hz => ?_,
    ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self hδ⟩⟩
  have h1 : z.angle ∈ Metric.ball x.angle ε := by rw [Real.ball_eq_Ioo]; exact hz.1
  exact huv (show (z.angle, z.space) ∈ u ×ˢ v from ⟨hεu h1, hδv hz.2⟩)

/-- The curve of record `adsFutCurve z w` stays in every box containing `z` and `w`. -/
theorem adsFutCurve_mem_of_isAdSBox {O : Set (AdSCover d)} (hO : IsAdSBox O) {z w : AdSCover d}
    (hz : z ∈ O) (hw : w ∈ O) (h : adsSphDist z w ≤ w.angle - z.angle) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : adsFutCurve z w u ∈ O := by
  obtain ⟨a, b, K, hK, rfl⟩ := hO
  obtain ⟨h1, h2⟩ := angle_adsFutCurve_mem h hu
  exact ⟨⟨hz.1.1.trans_le h1, h2.trans_lt hw.1.2⟩, hK.add_smul_sub_mem hz.2 hw.2 hu⟩

/-! ## 3. The relations on a box, on both sides -/

open Relation in
/-- **`d(Y_z, Y_w) ≤ θ_w − θ_z` gives `z ≤_U w` for every open `U` containing the curve
`adsFutCurve z w`** (the slab hypothesis of `adsCoverCausality_le_of_adsSphDist_le` relaxed). -/
theorem adsCoverCausality_le_of_adsFutCurve_mem {U : TopologicalSpace.Opens (AdSCover 2)}
    {z w : AdSCover 2} (hU : ∀ u ∈ Icc (0 : ℝ) 1, adsFutCurve z w u ∈ U)
    (h : adsSphDist z w ≤ w.angle - z.angle) : adsCoverCausality.le U z w := by
  rw [adsCoverCausality_le_iff]
  exact TransGen.single ⟨_, isCausalCurve_adsFutCurve h, hU, adsFutCurve_zero z w,
    adsFutCurve_one z w⟩

open Relation in
/-- **`d(Y_z, Y_w) < θ_w − θ_z` gives `z ≪_U w` for every open `U` containing `adsFutCurve z w`.** -/
theorem adsCoverCausality_lt_of_adsFutCurve_mem {U : TopologicalSpace.Opens (AdSCover 2)}
    {z w : AdSCover 2} (hU : ∀ u ∈ Icc (0 : ℝ) 1, adsFutCurve z w u ∈ U)
    (h : adsSphDist z w < w.angle - z.angle) : adsCoverCausality.lt U z w := by
  rw [adsCoverCausality_lt_iff]
  exact TransGen.single ⟨_, isCausalCurve_adsFutCurve_klt h, hU, adsFutCurve_zero z w,
    adsFutCurve_one z w⟩

/-- The graph over `[θ_z, θ_w]` of the geodesic of `H` from `y_z` to `y_w` (the gnomonic segment) at
constant speed `d(Y_z, Y_w)/(θ_w − θ_z)` lies in the image of every box containing `z` and `w`. -/
theorem exists_staticCurve_of_isAdSBox {O : TopologicalSpace.Opens (AdSCover d)}
    (hO : IsAdSBox (O : Set (AdSCover d))) {z w : AdSCover d} (hz : z ∈ O) (hw : w ∈ O)
    (hlt : z.angle < w.angle) :
    ∃ γ : ℝ → AdSHemi d, γ z.angle = of z.space ∧ γ w.angle = of w.space ∧
      Causal.StaticCurve (adsSphDist z w / (w.angle - z.angle))
        ((adsStaticHomeo.opensCongr O : TopologicalSpace.Opens (ℝ × AdSHemi d)) :
          Set (ℝ × AdSHemi d)) γ z.angle w.angle := by
  obtain ⟨g, g0, g1, gseg, gd⟩ := exists_geodesic_segment (of z.space) (of w.space)
  have hΔ : 0 < w.angle - z.angle := sub_pos.2 hlt
  have hmem : ∀ τ ∈ Icc z.angle w.angle,
      (τ - z.angle) / (w.angle - z.angle) ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨div_nonneg (by linarith [hτ.1]) hΔ.le, (div_le_one hΔ).2 (by linarith [hτ.2])⟩
  refine ⟨fun τ => g ((τ - z.angle) / (w.angle - z.angle)), by simpa using g0, ?_,
    ⟨fun τ hτ τ' hτ' => ?_, fun τ hτ => ?_⟩⟩
  · show g ((w.angle - z.angle) / (w.angle - z.angle)) = of w.space
    rw [div_self hΔ.ne']
    exact g1
  · show dist (g _) (g _) ≤ _
    rw [gd _ (hmem τ hτ) _ (hmem τ' hτ'), ← sub_div,
      show τ - z.angle - (τ' - z.angle) = τ - τ' by ring, abs_div, abs_of_pos hΔ]
    have e : dist (of z.space) (of w.space) = adsSphDist z w := rfl
    rw [e]
    exact le_of_eq (by ring)
  · obtain ⟨a, b, K, hK, hOeq⟩ := hO
    have hz' : z ∈ (O : Set (AdSCover d)) := hz
    have hw' : w ∈ (O : Set (AdSCover d)) := hw
    show adsStaticHomeo.symm (τ, g ((τ - z.angle) / (w.angle - z.angle))) ∈ (O : Set (AdSCover d))
    rw [hOeq] at hz' hw' ⊢
    refine ⟨⟨?_, ?_⟩, hK.segment_subset hz'.2 hw'.2 (gseg _ (hmem τ hτ))⟩
    · show a < τ
      linarith [hz'.1.1, hτ.1]
    · show τ < b
      linarith [hw'.1.2, hτ.2]

/-- **The relaxed iff**: `z ≤_U w ↔ d(Y_z, Y_w) ≤ θ_w − θ_z` for every open `U` containing the
curve `adsFutCurve z w` (the slab of `adsCoverCausality_le_iff_adsSphDist` is one such `U`). -/
theorem adsCoverCausality_le_iff_adsSphDist_of_adsFutCurve_mem
    {U : TopologicalSpace.Opens (AdSCover 2)} {z w : AdSCover 2}
    (hU : ∀ u ∈ Icc (0 : ℝ) 1, adsFutCurve z w u ∈ U) :
    adsCoverCausality.le U z w ↔ adsSphDist z w ≤ w.angle - z.angle :=
  ⟨adsSphDist_le_of_adsCoverCausality_le, adsCoverCausality_le_of_adsFutCurve_mem hU⟩

/-- **The relaxed iff** for `≪`. -/
theorem adsCoverCausality_lt_iff_adsSphDist_of_adsFutCurve_mem
    {U : TopologicalSpace.Opens (AdSCover 2)} {z w : AdSCover 2}
    (hU : ∀ u ∈ Icc (0 : ℝ) 1, adsFutCurve z w u ∈ U) :
    adsCoverCausality.lt U z w ↔ adsSphDist z w < w.angle - z.angle :=
  ⟨adsSphDist_lt_of_adsCoverCausality_lt, adsCoverCausality_lt_of_adsFutCurve_mem hU⟩

/-- **The relations of `ũAdS₃` on a box** `O = (a, b) × K`: `z ≤_O w` iff `z, w ∈ O` and
`d(Y_z, Y_w) ≤ θ_w − θ_z`. -/
theorem adsCoverCausality_le_iff_of_isAdSBox {O : TopologicalSpace.Opens (AdSCover 2)}
    (hO : IsAdSBox (O : Set (AdSCover 2))) {z w : AdSCover 2} :
    adsCoverCausality.le O z w ↔ z ∈ O ∧ w ∈ O ∧ adsSphDist z w ≤ w.angle - z.angle :=
  ⟨fun h => ⟨adsCoverCausality.le_mem_left h, adsCoverCausality.le_mem_right h,
    adsSphDist_le_of_adsCoverCausality_le h⟩, fun ⟨hz, hw, h⟩ =>
    adsCoverCausality_le_of_adsFutCurve_mem (fun _ hu => adsFutCurve_mem_of_isAdSBox hO hz hw h hu) h⟩

/-- **The relations of `ũAdS₃` on a box**, for `≪`. -/
theorem adsCoverCausality_lt_iff_of_isAdSBox {O : TopologicalSpace.Opens (AdSCover 2)}
    (hO : IsAdSBox (O : Set (AdSCover 2))) {z w : AdSCover 2} :
    adsCoverCausality.lt O z w ↔ z ∈ O ∧ w ∈ O ∧ adsSphDist z w < w.angle - z.angle :=
  ⟨fun h => ⟨adsCoverCausality.lt_mem_left h, adsCoverCausality.lt_mem_right h,
    adsSphDist_lt_of_adsCoverCausality_lt h⟩, fun ⟨hz, hw, h⟩ =>
    adsCoverCausality_lt_of_adsFutCurve_mem
      (fun _ hu => adsFutCurve_mem_of_isAdSBox hO hz hw h.le hu) h⟩

/-- **On the static side, in a box**: `d ≤ Δθ` gives `≤` of `staticCausality H` in the image box. -/
theorem staticLe_of_isAdSBox {O : TopologicalSpace.Opens (AdSCover d)}
    (hO : IsAdSBox (O : Set (AdSCover d))) {z w : AdSCover d} (hz : z ∈ O) (hw : w ∈ O)
    (h : adsSphDist z w ≤ w.angle - z.angle) :
    (Causal.staticCausality (AdSHemi d)).le (adsStaticHomeo.opensCongr O)
      (adsStaticHomeo z) (adsStaticHomeo w) := by
  rcases (sub_nonneg.1 ((adsSphDist_nonneg z w).trans h)).eq_or_lt with he | hlt
  · have hD : adsSphDist z w = 0 :=
      le_antisymm (by rw [he, sub_self] at h; exact h) (adsSphDist_nonneg _ _)
    have hzw : z = w := ext_iff'.2 ⟨he, (adsSphDist_eq_zero_iff z.space w.space).1 hD⟩
    subst hzw
    exact Causal.staticLe_refl (show adsStaticHomeo z ∈ adsStaticHomeo.opensCongr O from hz)
  · obtain ⟨γ, h0, h1, hγ⟩ := exists_staticCurve_of_isAdSBox hO hz hw hlt
    exact ⟨hlt.le, γ, h0, h1, hγ.mono ((div_le_one (sub_pos.2 hlt)).2 h)⟩

/-- **On the static side, in a box**: `d < Δθ` gives `≪` of `staticCausality H` in the image box. -/
theorem staticLt_of_isAdSBox {O : TopologicalSpace.Opens (AdSCover d)}
    (hO : IsAdSBox (O : Set (AdSCover d))) {z w : AdSCover d} (hz : z ∈ O) (hw : w ∈ O)
    (h : adsSphDist z w < w.angle - z.angle) :
    (Causal.staticCausality (AdSHemi d)).lt (adsStaticHomeo.opensCongr O)
      (adsStaticHomeo z) (adsStaticHomeo w) := by
  have hlt : z.angle < w.angle := by linarith [adsSphDist_nonneg z w]
  obtain ⟨γ, h0, h1, hγ⟩ := exists_staticCurve_of_isAdSBox hO hz hw hlt
  exact ⟨hlt, _, (div_lt_one (sub_pos.2 hlt)).2 h, γ, h0, h1, hγ⟩

/-! ## 4. The identification and push-up -/

/-- **`ũAdS₃` is the static spacetime over the gnomonic hemisphere**: for every open `U` of `ũAdS₃`,
`z ≤_U w` iff `e z ≤_{e(U)} e w` in `Causal.staticCausality (AdSHemi 2)`, and likewise for `≪`,
`e = adsStaticHomeo`. This is the relational form of `Causal.IsCausalIso adsCoverCausality
(Causal.staticCausality (AdSHemi 2)) adsStaticHomeo` (`Causal.isCausalIso_iff`, not reachable from
`GX`). -/
theorem adsCoverCausality_iff_static (U : TopologicalSpace.Opens (AdSCover 2)) (x y : AdSCover 2) :
    (adsCoverCausality.le U x y ↔ (Causal.staticCausality (AdSHemi 2)).le
        (adsStaticHomeo.opensCongr U) (adsStaticHomeo x) (adsStaticHomeo y)) ∧
      (adsCoverCausality.lt U x y ↔ (Causal.staticCausality (AdSHemi 2)).lt
        (adsStaticHomeo.opensCongr U) (adsStaticHomeo x) (adsStaticHomeo y)) := by
  set e : AdSCover 2 ≃ₜ ℝ × AdSHemi 2 := adsStaticHomeo with he
  let S : Set (TopologicalSpace.Opens (AdSCover 2)) := {O | O ≤ U ∧ IsAdSBox (O : Set (AdSCover 2))}
  have hS : ∀ z ∈ U, ∃ O ∈ S, z ∈ O := fun z hz => by
    obtain ⟨O, hO, hOU, hzO⟩ := exists_isAdSBox U hz
    exact ⟨O, ⟨hOU, hO⟩, hzO⟩
  have hminA := adsCoverStructure.precausality_absolutelyMinimalOn U S hS U le_rfl x y
  let S' : Set (TopologicalSpace.Opens (ℝ × AdSHemi 2)) := e.opensCongr '' S
  have hS' : ∀ p ∈ e.opensCongr U, ∃ P ∈ S', p ∈ P := fun p hp => by
    obtain ⟨O, hO, hpO⟩ := hS (e.symm p) hp
    exact ⟨e.opensCongr O, ⟨O, hO, rfl⟩, hpO⟩
  have hminB := ((Causal.staticCausality.causallyArcConnected (X := AdSHemi 2)).mono
    (le_top (a := e.opensCongr U))).absolutelyMinimalOn S' hS' (e.opensCongr U) le_rfl (e x) (e y)
  have hsub : ∀ O ∈ S, ((e.opensCongr O : TopologicalSpace.Opens (ℝ × AdSHemi 2)) :
      Set (ℝ × AdSHemi 2)) ⊆ (e.opensCongr U : Set (ℝ × AdSHemi 2)) := fun O hO =>
    SetLike.coe_subset_coe.2 (e.opensCongr.monotone hO.1)
  have hinfA : ∀ O ∈ S, U ⊓ O = O := fun O hO => inf_eq_right.2 hO.1
  have hinfB : ∀ O ∈ S, e.opensCongr U ⊓ e.opensCongr O = e.opensCongr O := fun O hO =>
    inf_eq_right.2 (e.opensCongr.monotone hO.1)
  have keyLeA : ∀ a b : AdSCover 2,
      (∃ O ∈ S, adsCoverStructure.precausality.le (U ⊓ O) a b) →
        (Causal.staticCausality (AdSHemi 2)).le (e.opensCongr U) (e a) (e b) := by
    rintro a b ⟨O, hO, hl⟩
    rw [hinfA O hO] at hl
    have hl' : adsCoverCausality.le O a b := hl
    exact (staticLe_of_isAdSBox hO.2 (adsCoverCausality.le_mem_left hl')
      (adsCoverCausality.le_mem_right hl') (adsSphDist_le_of_adsCoverCausality_le hl')).mono
      (hsub O hO)
  have keyLtA : ∀ a b : AdSCover 2,
      (∃ O ∈ S, adsCoverStructure.precausality.lt (U ⊓ O) a b) →
        (Causal.staticCausality (AdSHemi 2)).lt (e.opensCongr U) (e a) (e b) := by
    rintro a b ⟨O, hO, hl⟩
    rw [hinfA O hO] at hl
    have hl' : adsCoverCausality.lt O a b := hl
    exact (staticLt_of_isAdSBox hO.2 (adsCoverCausality.lt_mem_left hl')
      (adsCoverCausality.lt_mem_right hl') (adsSphDist_lt_of_adsCoverCausality_lt hl')).mono
      (hsub O hO)
  have keyLeB : ∀ a b : ℝ × AdSHemi 2,
      (∃ P ∈ S', (Causal.staticCausality (AdSHemi 2)).le (e.opensCongr U ⊓ P) a b) →
        adsCoverCausality.le U (e.symm a) (e.symm b) := by
    rintro a b ⟨_, ⟨O, hO, rfl⟩, hl⟩
    rw [hinfB O hO] at hl
    have hd : adsSphDist (e.symm a) (e.symm b) ≤ (e.symm b).angle - (e.symm a).angle :=
      Causal.staticLe.dist_le hl
    have ha : e.symm a ∈ O :=
      (Causal.staticLe.mem_left hl : a ∈ (e.opensCongr O : Set (ℝ × AdSHemi 2)))
    have hb : e.symm b ∈ O :=
      (Causal.staticLe.mem_right hl : b ∈ (e.opensCongr O : Set (ℝ × AdSHemi 2)))
    exact adsCoverCausality.le_mono hO.1 (adsCoverCausality_le_of_adsFutCurve_mem
      (fun u hu => adsFutCurve_mem_of_isAdSBox hO.2 ha hb hd hu) hd)
  have keyLtB : ∀ a b : ℝ × AdSHemi 2,
      (∃ P ∈ S', (Causal.staticCausality (AdSHemi 2)).lt (e.opensCongr U ⊓ P) a b) →
        adsCoverCausality.lt U (e.symm a) (e.symm b) := by
    rintro a b ⟨_, ⟨O, hO, rfl⟩, hl⟩
    rw [hinfB O hO] at hl
    have hd : adsSphDist (e.symm a) (e.symm b) < (e.symm b).angle - (e.symm a).angle :=
      Causal.staticLt.dist_lt hl
    have hl2 := Causal.staticLt.staticLe hl
    have ha : e.symm a ∈ O :=
      (Causal.staticLe.mem_left hl2 : a ∈ (e.opensCongr O : Set (ℝ × AdSHemi 2)))
    have hb : e.symm b ∈ O :=
      (Causal.staticLe.mem_right hl2 : b ∈ (e.opensCongr O : Set (ℝ × AdSHemi 2)))
    exact adsCoverCausality.lt_mono hO.1 (adsCoverCausality_lt_of_adsFutCurve_mem
      (fun u hu => adsFutCurve_mem_of_isAdSBox hO.2 ha hb hd.le hu) hd)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hc := hminA.1 h
    clear hminA hminB h
    induction hc with
    | single hab => exact keyLeA _ _ hab
    | tail _ hbc ih => exact Causal.staticLe.trans ih (keyLeA _ _ hbc)
  · have H : ∀ p q, Relation.TransGen (fun a b => ∃ P ∈ S',
        (Causal.staticCausality (AdSHemi 2)).le (e.opensCongr U ⊓ P) a b) p q →
        adsCoverCausality.le U (e.symm p) (e.symm q) := by
      intro p q hc
      induction hc with
      | single hab => exact keyLeB _ _ hab
      | tail _ hbc ih => exact adsCoverCausality.le_trans ih (keyLeB _ _ hbc)
    simpa using H _ _ (hminB.1 h)
  · have hc := hminA.2 h
    clear hminA hminB h
    induction hc with
    | single hab => exact keyLtA _ _ hab
    | tail _ hbc ih => exact Causal.staticLt.trans ih (keyLtA _ _ hbc)
  · have H : ∀ p q, Relation.TransGen (fun a b => ∃ P ∈ S',
        (Causal.staticCausality (AdSHemi 2)).lt (e.opensCongr U ⊓ P) a b) p q →
        adsCoverCausality.lt U (e.symm p) (e.symm q) := by
      intro p q hc
      induction hc with
      | single hab => exact keyLtB _ _ hab
      | tail _ hbc ih => exact adsCoverCausality.lt_trans ih (keyLtB _ _ hbc)
    simpa using H _ _ (hminB.2 h)

/-- **Push-up in every open subset of `ũAdS₃`, seen as a spacetime.** -/
theorem adsCoverCausality_pushUpOn (W : TopologicalSpace.Opens (AdSCover 2)) :
    adsCoverCausality.PushUpOn W := by
  intro U _ x y z
  have hU := (adsStaticHomeo.opensCongr U).isOpen
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  · exact (adsCoverCausality_iff_static U x z).2.2 (Causal.staticLt_of_staticLt_of_staticLe hU
      ((adsCoverCausality_iff_static U x y).2.1 h₁) ((adsCoverCausality_iff_static U y z).1.1 h₂))
  · exact (adsCoverCausality_iff_static U x z).2.2 (Causal.staticLt_of_staticLe_of_staticLt hU
      ((adsCoverCausality_iff_static U x y).1.1 h₁) ((adsCoverCausality_iff_static U y z).2.1 h₂))

/-- **Push-up in every open set of `ũAdS₃`.** -/
theorem adsCoverCausality_pushUp : adsCoverCausality.PushUp := by
  rw [Causal.Causality.pushUp_iff]
  exact fun U => adsCoverCausality_pushUpOn ⊤ U le_top

/-- **The instance**: `p̃₀ ≪ (1, 0) ≤ (2, 0)`, and push-up gives `p̃₀ ≪ (2, 0)`. -/
theorem adsCoverStatic_instance :
    adsCoverCausality.lt ⊤ (adsCentre 0) (mk 1 0) ∧ adsCoverCausality.le ⊤ (mk 1 0) (mk 2 0) ∧
      adsCoverCausality.lt ⊤ (adsCentre 0) (mk 2 0) := by
  have htop : ∀ (z w x : AdSCover 2), z.angle ≤ x.angle → x.angle ≤ w.angle →
      x ∈ (⊤ : TopologicalSpace.Opens (AdSCover 2)) := fun _ _ _ _ _ => trivial
  have h1 : adsCoverCausality.lt ⊤ (adsCentre 0) (mk 1 0) := by
    rw [adsCoverCausality_lt_iff_adsSphDist (htop _ _)]
    have : adsSphDist (adsCentre 0 : AdSCover 2) (mk 1 0) = 0 := adsSphDist_self (adsCentre 0)
    rw [this]
    simp [adsCentre]
  have h2 : adsCoverCausality.le ⊤ (mk 1 0 : AdSCover 2) (mk 2 0) := by
    rw [adsCoverCausality_le_iff_adsSphDist (htop _ _)]
    have : adsSphDist (mk 1 0 : AdSCover 2) (mk 2 0) = 0 := adsSphDist_self (mk 1 0)
    rw [this]
    norm_num
  exact ⟨h1, h2, ((Causal.Causality.pushUp_iff.1 adsCoverCausality_pushUp) ⊤).1 h1 h2⟩

end GX
