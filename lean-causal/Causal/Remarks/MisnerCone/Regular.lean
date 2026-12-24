import Causal.Remarks.MisnerCone.Causality
import Causal.GXSingularDEC25
import Causal.MaximalAEAtlasIso
import Causal.Flat.Classification
import Causal.Flat.SecondCountable

/-!
# The Misner cone as a singular flat manifold

**No label is certified here**; assembled and scoped in
`Causal.Remarks.MisnerCone`.
Cited, unmarked: `cexemple:misner_tarentin` — `ETT.tex:1368`.

* `sectorChart β y`: the development on the slit sector of `y`, an isomorphism of topological
  spacetimes onto an open set of Minkowski space (`chartIso_sectorChart`).
* `boost s`: the boost of rapidity `s`, in `Isom(𝔼) = SO₀(1,2) ⋉ ℝ³`, hyperbolic for `s ≠ 0`
  (`isLoxodromic_boost`). Two sector charts differ by powers of `boost β`
  (`sectorChart_eventually_eq_zpow_smul`): the holonomy around the line.
* `singularGX β`: the singular `(Isom(𝔼), 𝔼)`-structure (DEC-25) of the sector atlas. Its regular
  part is `{T > 0}` and its singular locus the line (`reg_eq`, `sing_eq`): no flat chart reaches
  the line.
* `chartIso_of_mem_aeAtlas`: every chart of the maximal a.e. atlas is an isomorphism, so
  `causality β` extends the natural causality of the flat regular part.

The proofs follow `Causal.Port.E0Strong` and `Causal.Port.E0GXStructure`.

Target `T-loc-misner-cone`. Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via
`lakefile.toml`.
-/

namespace Causal

open Set Filter Topology TopologicalSpace Function Complex
open scoped Real

namespace Misner

open E0 (rad rad_nonneg rad_eq_zero rad_pos continuous_rad axis Polar polar_arg NullCone NullConeLt
  polar_add_arg_div nullToMink nullToMinkHomeomorph sector isOpen_sector mem_sector_self
  ne_zero_of_mem_sector not_mem_axis_of_mem_sector angle polar_angle continuousOn_angle
  abs_arg_lt_pi_of_mem_slitPlane minkowski_le_nullToMink minkowski_lt_nullToMink curveOn_of_local
  relOn isRelFamily_relOn)

variable {β : ℝ} [Fact (0 < β)] {x y z w p : ℝ × ℂ}

/-! ### The sector charts -/

variable (β) in
/-- **The sector chart** at `y`: the development with the branch of the angle continuing `arg z_y`,
in Minkowski space. -/
noncomputable def chartMap (y w : ℝ × ℂ) : Minkowski 2 := nullToMink (locLift β y w)

omit [Fact (0 < β)] in
theorem continuousOn_locLift (y : ℝ × ℂ) : ContinuousOn (locLift β y) (sector y) :=
  (continuous_lift_uncurry β).comp_continuousOn (continuousOn_id.prodMk (continuousOn_angle y))

variable (β) in
/-- The image of the sector in null coordinates. -/
def Img (y : ℝ × ℂ) : Set (ℝ × ℝ × ℝ) :=
  {R | (0 < R.1 ∧ 0 < R.2.1) ∧ |Real.log (R.1 / R.2.1) / (2 * rate β) - arg y.2| < π}

theorem locLift_mem_Img (hw : w ∈ sector y) : locLift β y w ∈ Img β y := by
  have hr : 0 < rad w := norm_pos_iff.2 (ne_zero_of_mem_sector hw)
  have hk := rate_ne_zero β
  refine ⟨⟨mul_pos hr (Real.exp_pos _), mul_pos hr (Real.exp_pos _)⟩, ?_⟩
  have : Real.log ((locLift β y w).1 / (locLift β y w).2.1) / (2 * rate β) = angle y w := by
    show Real.log (rad w * Real.exp (rate β * angle y w) /
      (rad w * Real.exp (-(rate β * angle y w)))) / (2 * rate β) = angle y w
    rw [mul_div_mul_left _ _ hr.ne', ← Real.exp_sub, Real.log_exp]
    field_simp; ring
  rw [this, angle, add_sub_cancel_left]
  exact abs_arg_lt_pi_of_mem_slitPlane hw

theorem locLift_unlift (hy : y.2 ≠ 0) {R : ℝ × ℝ × ℝ} (hR : R ∈ Img β y) :
    locLift β y (unlift β R) = R := by
  obtain ⟨hB, hθ⟩ := hR
  set θ := Real.log (R.1 / R.2.1) / (2 * rate β) with hθdef
  have hry : 0 < rad y := norm_pos_iff.2 hy
  have hs : 0 < Real.sqrt (R.1 * R.2.1) := Real.sqrt_pos.2 (mul_pos hB.1 hB.2)
  have hratio : (unlift β R).2 / y.2 =
      ((Real.sqrt (R.1 * R.2.1) / rad y : ℝ) : ℂ) * cexp (↑(θ - arg y.2) * I) := by
    have h1 : (unlift β R).2 = (Real.sqrt (R.1 * R.2.1) : ℂ) * cexp (↑θ * I) := rfl
    have h2 : y.2 = (rad y : ℂ) * cexp (↑(arg y.2) * I) := polar_arg y
    rw [h1]
    conv_lhs => rw [h2]
    have hne : (rad y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hry.ne'
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div]
    have hne' := Complex.exp_ne_zero (↑(arg y.2) * I)
    field_simp
    push_cast
    field_simp
  have key : ∀ φ : ℝ, φ ∈ Ioc (-π) π → arg (cexp (↑φ * I)) = φ := fun φ hφ => by
    rw [Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I hφ
  have harg : arg ((unlift β R).2 / y.2) = θ - arg y.2 := by
    rw [hratio, Complex.arg_real_mul _ (div_pos hs hry)]
    rw [abs_lt] at hθ
    exact key _ ⟨hθ.1, hθ.2.le⟩
  show lift β (unlift β R) (arg y.2 + arg ((unlift β R).2 / y.2)) = R
  rw [harg, add_sub_cancel]
  exact lift_unlift (Or.inl hB)

omit [Fact (0 < β)] in
theorem isOpen_image_aux (y : ℝ × ℂ) {V : Set (ℝ × ℂ)} (hVo : IsOpen V) :
    IsOpen (Img β y ∩ unlift β ⁻¹' V) := by
  have hpos : IsOpen {R : ℝ × ℝ × ℝ | 0 < R.1 ∧ 0 < R.2.1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd.fst)
  have hf : ContinuousOn (fun R : ℝ × ℝ × ℝ => (Real.log (R.1 / R.2.1) / (2 * rate β), unlift β R))
      {R : ℝ × ℝ × ℝ | 0 < R.1 ∧ 0 < R.2.1} := fun R hR =>
    ((((continuousAt_fst.div continuousAt_snd.fst hR.2.ne').log
      (div_ne_zero hR.1.ne' hR.2.ne')).div_const _).prodMk
      (continuousAt_unlift hR.1.ne' hR.2.ne')).continuousWithinAt
  have ht : IsOpen ({θ : ℝ | |θ - arg y.2| < π} ×ˢ V) :=
    (isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const).prod hVo
  have := hf.isOpen_inter_preimage hpos ht
  convert this using 1
  ext R
  simp only [Img, mem_inter_iff, mem_setOf_eq, mem_preimage, mem_prod]
  tauto

omit [Fact (0 < β)] in
theorem continuousOn_chartMap (y : ℝ × ℂ) : ContinuousOn (chartMap β y) (sector y) :=
  nullToMinkHomeomorph.continuous.comp_continuousOn (continuousOn_locLift y)

theorem unlift_symm_chartMap (hy : y.2 ≠ 0) (w : ℝ × ℂ) :
    unlift β (nullToMink.symm (chartMap β y w)) = w := by
  rw [chartMap, LinearEquiv.symm_apply_apply]; exact unlift_lift (polar_angle hy w)

theorem injOn_chartMap (hy : y.2 ≠ 0) : InjOn (chartMap β y) (sector y) := fun w _ w' _ h => by
  rw [← unlift_symm_chartMap (β := β) hy w, ← unlift_symm_chartMap (β := β) hy w', h]

theorem image_chartMap (hy : y.2 ≠ 0) {V : Set (ℝ × ℂ)} (hV : V ⊆ sector y) :
    chartMap β y '' V = nullToMink.symm ⁻¹' (Img β y ∩ unlift β ⁻¹' V) := by
  ext m
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [chartMap, LinearEquiv.symm_apply_apply]; exact locLift_mem_Img (hV hw)
    · show unlift β (nullToMink.symm (chartMap β y w)) ∈ V
      rw [unlift_symm_chartMap hy]; exact hw
  · rintro ⟨h1, h2⟩
    refine ⟨_, h2, ?_⟩
    rw [chartMap, locLift_unlift hy h1, LinearEquiv.apply_symm_apply]

theorem isOpen_image_chartMap (hy : y.2 ≠ 0) {V : Set (ℝ × ℂ)} (hV : V ⊆ sector y)
    (hVo : IsOpen V) : IsOpen (chartMap β y '' V) := by
  rw [image_chartMap hy hV]
  exact (isOpen_image_aux (β := β) y hVo).preimage nullToMinkHomeomorph.symm.continuous

omit [Fact (0 < β)] in
/-- A curve of the Misner cone in the sector develops to a causal curve of Minkowski space
(`Causal.Curves`). -/
theorem curveOn_chartMap {W : Opens (ℝ × ℂ)} (hW : (W : Set (ℝ × ℂ)) ⊆ sector y)
    {c : ℝ → ℝ × ℂ} {a b : ℝ} {U : Opens (Causal.Minkowski 2)}
    (hU : ∀ t ∈ Icc a b, chartMap β y (c t) ∈ U) {Rel : ℝ × ℂ → ℝ × ℂ → Prop}
    {RelM : Opens (Causal.Minkowski 2) → Causal.Minkowski 2 → Causal.Minkowski 2 → Prop}
    (hRelTrans : ∀ {x y z}, Rel x y → Rel y z → Rel x z)
    (hstep : ∀ s s' : ℝ × ℂ, Rel s s' → |angle y s' - angle y s| ≤ π →
      ∀ (B : Opens (Causal.Minkowski 2)), Convex ℝ (B : Set (Causal.Minkowski 2)) →
        chartMap β y s ∈ B → chartMap β y s' ∈ B → RelM B (chartMap β y s) (chartMap β y s'))
    (hmono : ∀ {B N : Opens (Causal.Minkowski 2)}, B ≤ N → ∀ {p q}, RelM B p q → RelM N p q)
    (hc : CurveOn (relOn Rel) W c a b) :
    CurveOn RelM U (fun t => chartMap β y (c t)) a b where
  mem := hU
  rel t ht N hN htN := by
    have hcont := hc.continuousOn (isRelFamily_relOn (R := Rel) (fun h₁ h₂ => hRelTrans h₁ h₂))
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 N.isOpen _ htN
    have hct : c t ∈ sector y := hW (hc.mem t ht)
    have hsec : sector y ∈ 𝓝 (c t) := (isOpen_sector y).mem_nhds hct
    have h1 : (fun s => chartMap β y (c s)) ⁻¹' Metric.ball (chartMap β y (c t)) ρ ∈ 𝓝[Icc a b] t
        :=
      (((continuousOn_chartMap y).continuousAt hsec).comp_continuousWithinAt (hcont t ht))
        (Metric.ball_mem_nhds _ hρ)
    have h2 : (fun s => angle y (c s)) ⁻¹' Metric.ball (angle y (c t)) (π / 2) ∈ 𝓝[Icc a b] t :=
      (((continuousOn_angle y).continuousAt hsec).comp_continuousWithinAt (hcont t ht))
        (Metric.ball_mem_nhds _ (by positivity))
    obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.inter_mem h1 h2)
    obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht W le_rfl (hc.mem t ht)
    refine ⟨max l (t - ε), min u (t + ε), max_lt hl (by linarith), lt_min hu (by linarith),
      fun s hs s' hs' h1' h2' h3' => ?_⟩
    have hl' : l < s := (le_max_left _ _).trans_lt h1'
    have hu' : s' < u := h3'.trans_le (min_le_left _ _)
    have hsε : s ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right l (t - ε), min_le_right u (t + ε)]
    have hs'ε : s' ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right l (t - ε), min_le_right u (t + ε)]
    obtain ⟨hsB, hsA⟩ := hεb ⟨hsε, hs⟩
    obtain ⟨hs'B, hs'A⟩ := hεb ⟨hs'ε, hs'⟩
    have hR : Rel (c s) (c s') := (hrel s hs s' hs' hl' h2' hu').2.2
    have hang : |angle y (c s') - angle y (c s)| ≤ π := by
      simp only [mem_preimage, Metric.mem_ball, Real.dist_eq] at hsA hs'A
      have := abs_sub_le (angle y (c s')) (angle y (c t)) (angle y (c s))
      rw [abs_sub_comm (angle y (c t))] at this
      linarith
    let B : Opens (Causal.Minkowski 2) := ⟨Metric.ball (chartMap β y (c t)) ρ, Metric.isOpen_ball⟩
    exact hmono (fun z hz => hball hz : B ≤ N) (hstep _ _ hR hang B (convex_ball _ _) hsB hs'B)

omit [Fact (0 < β)] in
theorem curveOn_chartMap_le (hy : y.2 ≠ 0) {W : Opens (ℝ × ℂ)} (hW : (W : Set (ℝ × ℂ)) ⊆ sector y)
    {c : ℝ → ℝ × ℂ} {a b : ℝ} {U : Opens (Causal.Minkowski 2)}
    (hU : ∀ t ∈ Icc a b, chartMap β y (c t) ∈ U) (hc : CurveOn (relOn (Le β)) W c a b) :
    CurveOn (Causal.minkowski 2).le U (fun t => chartMap β y (c t)) a b :=
  curveOn_chartMap (Rel := Le β) hW hU Le.trans (fun s s' h hang _ hB hs hs' =>
    (Causal.Flat.le_iff_of_convex hB).2 ⟨hs, hs', (minkowski_le_nullToMink _ _).2
      (h.of_polar (polar_angle hy s) (polar_angle hy s') hang)⟩)
    (fun hBN _ _ h => (Causal.minkowski 2).le_mono hBN h) hc

omit [Fact (0 < β)] in
theorem curveOn_chartMap_lt (hy : y.2 ≠ 0) {W : Opens (ℝ × ℂ)} (hW : (W : Set (ℝ × ℂ)) ⊆ sector y)
    {c : ℝ → ℝ × ℂ} {a b : ℝ} {U : Opens (Causal.Minkowski 2)}
    (hU : ∀ t ∈ Icc a b, chartMap β y (c t) ∈ U) (hc : CurveOn (relOn (Lt β)) W c a b) :
    CurveOn (Causal.minkowski 2).lt U (fun t => chartMap β y (c t)) a b :=
  curveOn_chartMap (Rel := Lt β) hW hU Lt.trans (fun s s' h hang _ hB hs hs' =>
    (Causal.Flat.lt_iff_of_convex hB).2 ⟨hs, hs', (minkowski_lt_nullToMink _ _).2
      (h.of_polar (polar_angle hy s) (polar_angle hy s') hang)⟩)
    (fun hBN _ _ h => (Causal.minkowski 2).lt_mono hBN h) hc

/-- A causal (chronological) curve of Minkowski space in the image of the sector pulls back to the
Misner cone. -/
theorem curveOn_pullback (hy : y.2 ≠ 0) {V : Opens (ℝ × ℂ)} (hV : (V : Set (ℝ × ℂ)) ⊆ sector y)
    {U : Opens (Causal.Minkowski 2)} (hU : (U : Set (Causal.Minkowski 2)) = chartMap β y '' V)
    {d : ℝ → Causal.Minkowski 2} {a b : ℝ} {RelM : Opens (Causal.Minkowski 2) →
      Causal.Minkowski 2 → Causal.Minkowski 2 → Prop} (hRelM : Causal.IsRelFamily RelM)
    {Rel : ℝ × ℂ → ℝ × ℂ → Prop} (hdRel : ∀ p q : ℝ × ℂ, RelM U (chartMap β y p) (chartMap β y q)
        → Rel p q)
    (hd : CurveOn RelM U d a b) :
    CurveOn (relOn Rel) V (fun t => unlift β (nullToMink.symm (d t))) a b := by
  have hpt : ∀ t ∈ Icc a b, ∃ w ∈ V, chartMap β y w = d t := fun t ht => by
    have := hd.mem t ht; rw [← SetLike.mem_coe, hU] at this; exact this
  have heq : ∀ t ∈ Icc a b, chartMap β y (unlift β (nullToMink.symm (d t))) = d t := fun t ht => by
    obtain ⟨w, -, hw⟩ := hpt t ht; rw [← hw, unlift_symm_chartMap hy]
  have hdc := hd.continuousOn hRelM
  refine curveOn_of_local ?_ (fun t ht => ?_) (fun t ht => ?_)
  · intro t ht
    obtain ⟨w, hwV, hw⟩ := hpt t ht
    have hw0 := norm_pos_iff.2 (ne_zero_of_mem_sector (hV hwV))
    have hB : (nullToMink.symm (d t)).1 ≠ 0 ∧ (nullToMink.symm (d t)).2.1 ≠ 0 := by
      rw [← hw, chartMap, LinearEquiv.symm_apply_apply]
      exact ⟨(mul_pos hw0 (Real.exp_pos _)).ne', (mul_pos hw0 (Real.exp_pos _)).ne'⟩
    exact ((continuousAt_unlift hB.1 hB.2).comp nullToMinkHomeomorph.symm.continuous.continuousAt
      |>.comp_continuousWithinAt (hdc t ht))
  · obtain ⟨w, hwV, hw⟩ := hpt t ht; rw [← hw, unlift_symm_chartMap hy]; exact hwV
  · obtain ⟨l, u, hl, hu, hrel⟩ := hd.rel t ht U le_rfl (hd.mem t ht)
    refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => hdRel _ _ ?_⟩
    rw [heq s hs, heq s' hs']
    exact hrel s hs s' hs' h1 h2 h3

/-- **Off the axis the causality of the Misner cone is Minkowski's through the sector chart**: for
every open `V` in the sector, `≤_V` and `≪_V` are carried to `≤_{D(V)}` and `≪_{D(V)}`. -/
theorem chartIso_sector (hy : y.2 ≠ 0) {V : Opens (ℝ × ℂ)} (hV : (V : Set (ℝ × ℂ)) ⊆ sector y)
    {U : Opens (Causal.Minkowski 2)} (hU : (U : Set (Causal.Minkowski 2)) = chartMap β y '' V)
    {p q : ℝ × ℂ} (hp : p ∈ V) (hq : q ∈ V) :
    ((causality β).le V p q ↔ (Causal.minkowski 2).le U (chartMap β y p) (chartMap β y q)) ∧
      ((causality β).lt V p q ↔ (Causal.minkowski 2).lt U (chartMap β y p) (chartMap β y q)) := by
  have hmapsU : ∀ w ∈ V, chartMap β y w ∈ U := fun w hw => by
    rw [← SetLike.mem_coe, hU]; exact mem_image_of_mem _ hw
  have hdLe : ∀ p q : ℝ × ℂ, (Causal.minkowski 2).le U (chartMap β y p) (chartMap β y q) → Le β p
      q :=
    fun p q h => by
      have := (minkowski_le_nullToMink _ _).1 ((Causal.minkowski 2).le_mono le_top h)
      exact ⟨_, _, polar_angle hy p, polar_angle hy q, this⟩
  have hdLt : ∀ p q : ℝ × ℂ, (Causal.minkowski 2).lt U (chartMap β y p) (chartMap β y q) → Lt β p
      q :=
    fun p q h => by
      have := (minkowski_lt_nullToMink _ _).1 ((Causal.minkowski 2).lt_mono le_top h)
      exact ⟨_, _, polar_angle hy p, polar_angle hy q, this⟩
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨a, b, hab, c, hc, rfl, rfl⟩ := h
    have hcM := curveOn_chartMap_le hy hV (fun t ht => hmapsU _ (hc.mem t ht)) hc
    rcases hab.lt_or_eq with hab | hab
    · exact hcM.rel_of_lt (Causal.Precausality.isRelFamily_le _) le_rfl hab le_rfl
    · rw [hab]; exact (Causal.minkowski 2).le_refl (hmapsU _ (hc.mem b ⟨hab.le, le_rfl⟩))
  · obtain ⟨d, hd, hd0, hd1⟩ := ((Causal.minkowski_causallyArcConnected U le_top _ _).1).1 h
    refine ⟨0, 1, zero_le_one, _, curveOn_pullback hy hV hU
      (Causal.Precausality.isRelFamily_le _) hdLe hd, ?_, ?_⟩
    · simp only [hd0, unlift_symm_chartMap hy]
    · simp only [hd1, unlift_symm_chartMap hy]
  · obtain ⟨a, b, hab, c, hc, rfl, rfl⟩ := h
    exact (curveOn_chartMap_lt hy hV (fun t ht => hmapsU _ (hc.mem t ht)) hc).rel_of_lt
      (Causal.Precausality.isRelFamily_lt _) le_rfl hab le_rfl
  · obtain ⟨d, hd, hd0, hd1⟩ := ((Causal.minkowski_causallyArcConnected U le_top _ _).2).1 h
    refine ⟨0, 1, zero_lt_one, _, curveOn_pullback hy hV hU
      (Causal.Precausality.isRelFamily_lt _) hdLt hd, ?_, ?_⟩
    · simp only [hd0, unlift_symm_chartMap hy]
    · simp only [hd1, unlift_symm_chartMap hy]

variable (β) in
/-- **The sector chart** as an open partial homeomorphism `sector y → Minkowski space`. -/
noncomputable def sectorChart (y : ℝ × ℂ) (hy : y.2 ≠ 0) :
    OpenPartialHomeomorph (ℝ × ℂ) (Causal.Minkowski 2) where
  toFun := chartMap β y
  invFun m := unlift β (nullToMink.symm m)
  source := sector y
  target := chartMap β y '' sector y
  map_source' _ hw := mem_image_of_mem _ hw
  map_target' := by
    rintro _ ⟨w, hw, rfl⟩
    rw [unlift_symm_chartMap hy]; exact hw
  left_inv' w _ := unlift_symm_chartMap hy w
  right_inv' := by
    rintro _ ⟨w, hw, rfl⟩
    rw [unlift_symm_chartMap hy]
  open_source := isOpen_sector y
  open_target := isOpen_image_chartMap hy subset_rfl (isOpen_sector y)
  continuousOn_toFun := continuousOn_chartMap y
  continuousOn_invFun := by
    rintro _ ⟨w, hw, rfl⟩
    have hw0 := norm_pos_iff.2 (ne_zero_of_mem_sector hw)
    have hB : (nullToMink.symm (chartMap β y w)).1 ≠ 0 ∧
        (nullToMink.symm (chartMap β y w)).2.1 ≠ 0 := by
      rw [chartMap, LinearEquiv.symm_apply_apply]
      exact ⟨(mul_pos hw0 (Real.exp_pos _)).ne', (mul_pos hw0 (Real.exp_pos _)).ne'⟩
    exact ((continuousAt_unlift hB.1 hB.2).comp
      nullToMinkHomeomorph.symm.continuous.continuousAt).continuousWithinAt

/-- **Off the axis the sector chart is a chart isomorphism** (`Causal.ChartIso`): for every open
`U` of its source, `≤_U` and `≪_U` are Minkowski's `≤` and `≪` on the image. -/
theorem chartIso_sectorChart (hy : y.2 ≠ 0) :
    Causal.ChartIso (causality β) (Causal.minkowski 2) (sectorChart β y hy) := by
  intro U hU p hp q hq
  have hsub : (U : Set (ℝ × ℂ)) ⊆ sector y := hU
  have himg : ((Causal.chartImage (sectorChart β y hy) U : Opens _) : Set (Causal.Minkowski 2)) =
      chartMap β y '' U := by
    rw [Causal.coe_chartImage]
    congr 1
    exact inter_eq_right.2 hsub
  exact chartIso_sector hy hsub himg hp hq

/-! ### The gluing isometry -/

/-- **The boost of rapidity `s`** in the plane `(t, x₁)`, an isometry of Minkowski space fixing the
line `Δ = {t = x₁ = 0}` pointwise. -/
noncomputable def boost (s : ℝ) : Flat.isom 2 :=
  ⟨(Flat.axisBoost (d := 1) s).toAffineEquiv, Flat.axisBoost_mem_lorentz s⟩

theorem boost_smul_nullToMink (s : ℝ) (R : ℝ × ℝ × ℝ) :
    boost s • nullToMink R = nullToMink (Real.exp s * R.1, Real.exp (-s) * R.2.1, R.2.2) := by
  show Flat.axisBoostL (d := 1) s (nullToMink R) = _
  refine Flat.axisBoostL_ext ?_ ?_ fun i => ?_
  · rw [Flat.axisBoostL_fst, E0.nullToMink_apply, E0.nullToMink_apply, Real.cosh_eq, Real.sinh_eq]
    simp; ring
  · rw [Flat.axisBoostL_snd_zero, E0.nullToMink_apply, E0.nullToMink_apply, Real.cosh_eq,
      Real.sinh_eq]
    simp; ring
  · rw [Flat.axisBoostL_snd_succ, E0.nullToMink_apply, E0.nullToMink_apply]
    fin_cases i; simp

theorem nullToMink_surj (v : Minkowski 2) : ∃ R, nullToMink R = v :=
  nullToMink.surjective v

theorem boost_add (s t : ℝ) : boost (s + t) = boost s * boost t := by
  refine Subtype.ext (AffineEquiv.ext fun v => ?_)
  show boost (s + t) • v = (boost s * boost t) • v
  obtain ⟨R, rfl⟩ := nullToMink_surj v
  rw [mul_smul, boost_smul_nullToMink, boost_smul_nullToMink, boost_smul_nullToMink]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only; rw [Real.exp_add]; ring
  · simp only; rw [neg_add, Real.exp_add]; ring

theorem boost_zero : boost 0 = 1 := by
  refine Subtype.ext (AffineEquiv.ext fun v => ?_)
  show boost 0 • v = (1 : Flat.isom 2) • v
  obtain ⟨R, rfl⟩ := nullToMink_surj v
  rw [one_smul, boost_smul_nullToMink]
  simp

theorem boost_mul_int (s : ℝ) (k : ℤ) : boost (s * k) = boost s ^ k := by
  induction k using Int.induction_on with
  | zero => simp [boost_zero]
  | succ n ih =>
    rw [zpow_add_one, ← ih, ← boost_add]
    congr 1
    push_cast; ring
  | pred n ih =>
    rw [zpow_sub_one, ← ih, eq_mul_inv_iff_mul_eq, ← boost_add]
    congr 1
    push_cast; ring

/-- The boost of rapidity `s ≠ 0` moves a point of Minkowski space. -/
theorem boost_smul_ne {s : ℝ} (hs : s ≠ 0) : boost s • nullToMink (0, 1, 0) ≠ nullToMink (0, 1, 0)
    := by
  rw [boost_smul_nullToMink]
  intro h
  have h1 := congrArg (fun R => R.2.1) (nullToMink.injective h)
  simp only [mul_one, Real.exp_eq_one_iff] at h1
  exact hs (neg_eq_zero.1 h1)

/-- **The holonomy of the Misner cone is hyperbolic** (these.tex:4576): the boost of rapidity
`s ≠ 0` is loxodromic. -/
theorem isLoxodromic_boost {s : ℝ} (hs : s ≠ 0) :
    Flat.IsLoxodromic (boost s : Minkowski 2 ≃ᵃ[ℝ] Minkowski 2).linear :=
  Flat.isLoxodromic_axisBoost hs

omit [Fact (0 < β)] in
/-- The development with angle `θ + s` is a boost of the development with angle `θ`. -/
theorem boost_smul_lift (x : ℝ × ℂ) (θ s : ℝ) :
    boost (rate β * s) • nullToMink (lift β x θ) = nullToMink (lift β x (θ + s)) := by
  rw [boost_smul_nullToMink]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [lift]; rw [mul_add, Real.exp_add]; ring
  · simp only [lift]; rw [mul_add, neg_add, Real.exp_add]; ring

omit [Fact (0 < β)] in
/-- Two sector charts differ by a boost where their angles differ by a constant. -/
theorem chartMap_eq_boost_smul {y y' w : ℝ × ℂ} {s : ℝ} (h : angle y' w = angle y w + s) :
    chartMap β y' w = boost (rate β * s) • chartMap β y w := by
  show nullToMink (lift β w (angle y' w)) = boost (rate β * s) • nullToMink (lift β w (angle y w))
  rw [h, boost_smul_lift]

theorem isPortly_compl_axis : IsPortly axisᶜ := by
  have h := Causal.isPortly_ne_zero.image_of_isOpenMap (Homeomorph.prodComm ℂ ℝ).continuous
    (Homeomorph.prodComm ℂ ℝ).isOpenMap (Homeomorph.prodComm ℂ ℝ).surjective
  convert h using 1
  ext x
  constructor
  · intro hx
    exact ⟨(x.2, x.1), hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

/-! #### The sector atlas -/

variable (β) in
/-- **The sector atlas of the Misner cone**: the sector charts of the points off the axis. -/
def sectorAtlas : Set (OpenPartialHomeomorph (ℝ × ℂ) (Minkowski 2)) :=
  {e | ∃ (y : ℝ × ℂ) (hy : y.2 ≠ 0), e = sectorChart β y hy}

theorem sectorChart_mem_sectorAtlas {y : ℝ × ℂ} (hy : y.2 ≠ 0) : sectorChart β y hy ∈ sectorAtlas
    β :=
  ⟨y, hy, rfl⟩

/-- The support of the sector atlas is `{T > 0}`. -/
theorem support_sectorAtlas : support (sectorAtlas β) = axisᶜ := by
  ext x
  rw [mem_support, mem_compl_iff]
  constructor
  · rintro ⟨e, ⟨y, hy, rfl⟩, hx⟩
    exact not_mem_axis_of_mem_sector hx
  · intro hx
    exact ⟨sectorChart β x hx, sectorChart_mem_sectorAtlas hx, mem_sector_self hx⟩

/-- **Near every point of their overlap, two sector charts differ by a power of the holonomy.** -/
theorem sectorChart_eventually_eq_zpow_smul {y y' : ℝ × ℂ} (hy : y.2 ≠ 0) (hy' : y'.2 ≠ 0) {x : ℝ
    × ℂ}
    (hx : x ∈ sector y) (hx' : x ∈ sector y') :
    ∃ k : ℤ, ∀ᶠ w in 𝓝 x, sectorChart β y' hy' w = boost β ^ k • sectorChart β y hy w := by
  have hx0 : x.2 ≠ 0 := ne_zero_of_mem_sector hx
  obtain ⟨k₀, hk₀⟩ := (polar_angle hy x).eq_add_int (polar_angle hy' x) (rad_pos.2 hx0)
  have hc : ContinuousAt (fun w => angle y' w - angle y w) x :=
    ((continuousOn_angle y').continuousAt ((isOpen_sector y').mem_nhds hx')).sub
      ((continuousOn_angle y).continuousAt ((isOpen_sector y).mem_nhds hx))
  have hev : ∀ᶠ w in 𝓝 x,
      |(angle y' w - angle y w) - (angle y' x - angle y x)| < 2 * π := by
    have := hc.eventually (Metric.ball_mem_nhds (angle y' x - angle y x)
      (by positivity : (0 : ℝ) < 2 * π))
    filter_upwards [this] with w hw
    rw [Real.dist_eq] at hw
    exact hw
  refine ⟨k₀, ?_⟩
  filter_upwards [hev, (isOpen_sector y).mem_nhds hx] with w hw hws
  have hw0 : w.2 ≠ 0 := ne_zero_of_mem_sector hws
  obtain ⟨k, hk⟩ := (polar_angle hy w).eq_add_int (polar_angle hy' w) (rad_pos.2 hw0)
  have hkk : k = k₀ := by
    rw [hk, hk₀] at hw
    have h1 : |2 * π * ((k : ℝ) - k₀)| < 2 * π := by
      have e : angle y w + 2 * π * k - angle y w - (angle y x + 2 * π * k₀ - angle y x) =
          2 * π * ((k : ℝ) - k₀) := by ring
      rwa [e] at hw
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h1
    have h2 : |((k : ℝ) - k₀)| < 1 := by
      have := Real.pi_pos
      by_contra hc'
      push Not at hc'
      nlinarith
    have h3 : |((k - k₀ : ℤ) : ℝ)| < 1 := by push_cast; exact h2
    have h4 : |(k - k₀ : ℤ)| < 1 := by exact_mod_cast h3
    rw [abs_lt] at h4
    omega
  show chartMap β y' w = boost β ^ k₀ • chartMap β y w
  rw [← boost_mul_int, chartMap_eq_boost_smul (hkk ▸ hk)]
  congr 2
  rw [← mul_assoc, rate_mul_two_pi]

theorem isGXAtlas_sectorAtlas : IsGXAtlas (Flat.isom 2) (sectorAtlas β) := by
  refine isGXAtlas_of_eventually fun e he e' he' x hx => ?_
  obtain ⟨y, hy, rfl⟩ := he
  obtain ⟨y', hy', rfl⟩ := he'
  obtain ⟨k, hk⟩ := sectorChart_eventually_eq_zpow_smul (β := β) hy hy' hx.1 hx.2
  exact ⟨_, hk⟩

/-- **On each connected component of an overlap, two sector charts differ by one power of the
holonomy** `boost β`. -/
theorem sectorChart_eq_zpow_smul_on_component {y y' : ℝ × ℂ} (hy : y.2 ≠ 0) (hy' : y'.2 ≠ 0)
    {x : ℝ × ℂ} (hx : x ∈ sector y) (hx' : x ∈ sector y') :
    ∃ k : ℤ, ∀ w ∈ connectedComponentIn (sector y ∩ sector y') x,
      sectorChart β y' hy' w = boost β ^ k • sectorChart β y hy w := by
  obtain ⟨g, hg⟩ := isGXAtlas_sectorAtlas (β := β) _ (sectorChart_mem_sectorAtlas hy) _
    (sectorChart_mem_sectorAtlas hy') x ⟨hx, hx'⟩
  obtain ⟨k, hk⟩ := sectorChart_eventually_eq_zpow_smul (β := β) hy hy' hx hx'
  have hC : IsOpen (connectedComponentIn (sector y ∩ sector y') x) :=
    ((isOpen_sector y).inter (isOpen_sector y')).connectedComponentIn
  obtain ⟨t, ht, hto, hxt⟩ :=
    mem_nhds_iff.1 (hk.and (hC.mem_nhds (mem_connectedComponentIn ⟨hx, hx'⟩)))
  have hts : t ⊆ (sectorChart β y hy).source := fun w hw =>
    (connectedComponentIn_subset _ _ (ht hw).2).1
  have hr : ∀ m : Minkowski 2, g • m = boost β ^ k • m := by
    refine IsRigidAction.smul_eq_of_eqOn
      ((sectorChart β y hy).isOpen_image_of_subset_source hto hts) ⟨_, x, hxt, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    show g • sectorChart β y hy w = boost β ^ k • sectorChart β y hy w
    rw [← hg w (ht hw).2, (ht hw).1]
  exact ⟨k, fun w hw => by rw [hg w hw, hr]⟩

/-- **The sector charts form an a.e. `(Isom(𝔼), 𝔼)`-atlas of the Misner cone.** -/
theorem isAEAtlas_sectorAtlas : IsAEAtlas (Flat.isom 2) (sectorAtlas β) :=
  ⟨isGXAtlas_sectorAtlas, by rw [support_sectorAtlas]; exact isPortly_compl_axis⟩

/-! #### The singular structure -/

/-- **The Misner cone as a singular `(Isom(𝔼), 𝔼)`-manifold** (DEC-25): the maximal a.e. atlas of
its sector atlas. -/
noncomputable abbrev singularGX (β : ℝ) [Fact (0 < β)] : SingularGXStructure (Flat.isom 2)
    (Minkowski 2) (MisnerCone β) :=
  ⟨maximalAEAtlas (Flat.isom 2) (sectorAtlas β),
      isAEAtlas_sectorAtlas.isMaximalAEAtlas_maximalAEAtlas⟩

attribute [local instance] singularGX

theorem aeAtlas_eq :
    aeAtlas (Flat.isom 2) (Minkowski 2) (MisnerCone β) = maximalAEAtlas (Flat.isom 2) (sectorAtlas
        β) := rfl

theorem sectorAtlas_subset_aeAtlas : sectorAtlas β ⊆ aeAtlas (Flat.isom 2) (Minkowski 2)
    (MisnerCone β) :=
  isAEAtlas_sectorAtlas.subset_maximalAEAtlas

/-- **No chart of the maximal a.e. atlas reaches the axis**: on a punctured neighbourhood of an
axis point such a chart would be one translate of each of two sector charts, which differ by the
holonomy `boost β` on one half of it and agree on the other. -/
theorem source_inter_axis_eq_empty {e : OpenPartialHomeomorph (ℝ × ℂ) (Minkowski 2)}
    (he : e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (MisnerCone β)) : e.source ∩ axis = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨hpe, hpa⟩ := hp
  have hp0 : p.2 = 0 := hpa
  have hM : IsGXAtlas (Flat.isom 2) (aeAtlas (Flat.isom 2) (Minkowski 2) (MisnerCone β)) :=
    (isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2) (MisnerCone β)).1.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_source p hpe
  have hy₁ : ((0 : ℝ), (1 : ℂ)).2 ≠ 0 := one_ne_zero
  have hy₂ : ((0 : ℝ), (-1 : ℂ)).2 ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hc₁ := sectorAtlas_subset_aeAtlas (β := β) (sectorChart_mem_sectorAtlas hy₁)
  have hc₂ := sectorAtlas_subset_aeAtlas (β := β) (sectorChart_mem_sectorAtlas hy₂)
  -- the box `ball p.1 ε × ball 0 ε` lies in the source of `e`
  have hbox : ∀ w : ℝ × ℂ, w.1 ∈ Metric.ball p.1 ε → w.2 ∈ Metric.ball (0 : ℂ) ε →
      w ∈ e.source := by
    intro w h1 h2
    have : w ∈ Metric.ball (p.1, p.2) ε := by
      rw [← ball_prod_same]; exact ⟨h1, by rw [hp0]; exact h2⟩
    exact hball this
  -- the two slit discs, preconnected
  set D₁ : Set ℂ := Metric.ball (0 : ℂ) ε ∩ Complex.slitPlane with hD₁def
  set D₂ : Set ℂ := Metric.ball (0 : ℂ) ε ∩ {z | -z ∈ Complex.slitPlane} with hD₂def
  have hmid : ((ε / 2 : ℝ) : ℂ) ∈ D₁ := by
    refine ⟨?_, Complex.ofReal_mem_slitPlane.2 (by positivity)⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hD₁ : IsPreconnected D₁ :=
    ((((convex_ball (0 : ℂ) ε).starConvex hmid.1).inter
      (Complex.starConvex_ofReal_slitPlane (by positivity))).isPathConnected
      hmid).isConnected.isPreconnected
  have hD₂ : IsPreconnected D₂ := by
    have h : D₂ = (Homeomorph.neg ℂ) ⁻¹' D₁ := by
      ext z
      simp only [hD₁def, hD₂def, mem_inter_iff, mem_setOf_eq, mem_preimage, mem_ball_zero_iff]
      show ‖z‖ < ε ∧ -z ∈ Complex.slitPlane ↔ ‖-z‖ < ε ∧ -z ∈ Complex.slitPlane
      rw [norm_neg]
    rw [h, (Homeomorph.neg ℂ).isPreconnected_preimage]
    exact hD₁
  set T₁ : Set (ℝ × ℂ) := Metric.ball p.1 ε ×ˢ D₁ with hT₁def
  set T₂ : Set (ℝ × ℂ) := Metric.ball p.1 ε ×ˢ D₂ with hT₂def
  have hT₁ : IsPreconnected T₁ := (convex_ball p.1 ε).isPreconnected.prod hD₁
  have hT₂ : IsPreconnected T₂ := (convex_ball p.1 ε).isPreconnected.prod hD₂
  have hT₁s : T₁ ⊆ e.source ∩ (sectorChart β _ hy₁).source := fun w hw =>
    ⟨hbox w hw.1 hw.2.1, by
      show w.2 / 1 ∈ Complex.slitPlane
      rw [div_one]; exact hw.2.2⟩
  have hT₂s : T₂ ⊆ e.source ∩ (sectorChart β _ hy₂).source := fun w hw =>
    ⟨hbox w hw.1 hw.2.1, by
      show w.2 / -1 ∈ Complex.slitPlane
      rw [div_neg, div_one]; exact hw.2.2⟩
  -- the two open half-boxes
  set U₁ : Set (ℝ × ℂ) := Metric.ball p.1 ε ×ˢ (Metric.ball (0 : ℂ) ε ∩ {z | 0 < z.im}) with hU₁def
  set U₂ : Set (ℝ × ℂ) := Metric.ball p.1 ε ×ˢ (Metric.ball (0 : ℂ) ε ∩ {z | z.im < 0}) with hU₂def
  have hU₁T : U₁ ⊆ T₁ ∩ T₂ := fun w hw =>
    ⟨⟨hw.1, hw.2.1, Complex.mem_slitPlane_iff.2 (Or.inr hw.2.2.ne')⟩,
      ⟨hw.1, hw.2.1, Complex.mem_slitPlane_iff.2 (Or.inr (by
        rw [Complex.neg_im]; exact neg_ne_zero.2 hw.2.2.ne'))⟩⟩
  have hU₂T : U₂ ⊆ T₁ ∩ T₂ := fun w hw =>
    ⟨⟨hw.1, hw.2.1, Complex.mem_slitPlane_iff.2 (Or.inr hw.2.2.ne)⟩,
      ⟨hw.1, hw.2.1, Complex.mem_slitPlane_iff.2 (Or.inr (by
        rw [Complex.neg_im]; exact neg_ne_zero.2 hw.2.2.ne))⟩⟩
  have hU₁o : IsOpen U₁ :=
    Metric.isOpen_ball.prod (Metric.isOpen_ball.inter (isOpen_lt continuous_const
      Complex.continuous_im))
  have hU₂o : IsOpen U₂ :=
    Metric.isOpen_ball.prod (Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_im
      continuous_const))
  have hnorm : ‖((ε / 2 : ℝ) : ℂ) * Complex.I‖ < ε := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hnorm' : ‖-(((ε / 2 : ℝ) : ℂ) * Complex.I)‖ < ε := by rw [norm_neg]; exact hnorm
  have hq₁ : ((p.1, ((ε / 2 : ℝ) : ℂ) * Complex.I) : ℝ × ℂ) ∈ U₁ :=
    ⟨Metric.mem_ball_self hε, mem_ball_zero_iff.2 hnorm, by
      show 0 < (((ε / 2 : ℝ) : ℂ) * Complex.I).im
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero, mul_one]
      positivity⟩
  have hq₂ : ((p.1, -(((ε / 2 : ℝ) : ℂ) * Complex.I)) : ℝ × ℂ) ∈ U₂ :=
    ⟨Metric.mem_ball_self hε, mem_ball_zero_iff.2 hnorm', by
      show (-(((ε / 2 : ℝ) : ℂ) * Complex.I)).im < 0
      simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, mul_one, neg_lt_zero]
      positivity⟩
  -- `e` is one translate of each sector chart on the corresponding slit box
  obtain ⟨g₁, hg₁⟩ := hM e he _ hc₁ _ (hT₁s (hU₁T hq₁).1)
  obtain ⟨g₂, hg₂⟩ := hM e he _ hc₂ _ (hT₂s (hU₁T hq₁).2)
  have hg₁' : ∀ w ∈ T₁, sectorChart β _ hy₁ w = g₁ • e w := fun w hw =>
    hg₁ w (hT₁.subset_connectedComponentIn (hU₁T hq₁).1 hT₁s hw)
  have hg₂' : ∀ w ∈ T₂, sectorChart β _ hy₂ w = g₂ • e w := fun w hw =>
    hg₂ w (hT₂.subset_connectedComponentIn (hU₁T hq₁).2 hT₂s hw)
  -- the two sector charts agree on the upper half and differ by `boost β` on the lower one
  have hang₁ : ∀ w : ℝ × ℂ, angle ((0 : ℝ), (1 : ℂ)) w = Complex.arg w.2 := fun w => by
    show Complex.arg (1 : ℂ) + Complex.arg (w.2 / 1) = Complex.arg w.2
    rw [Complex.arg_one, div_one, zero_add]
  have hang₂ : ∀ w : ℝ × ℂ, angle ((0 : ℝ), (-1 : ℂ)) w = π + Complex.arg (-w.2) := fun w => by
    show Complex.arg (-1 : ℂ) + Complex.arg (w.2 / -1) = π + Complex.arg (-w.2)
    rw [Complex.arg_neg_one, div_neg, div_one]
  have hU₁ : ∀ w ∈ U₁, sectorChart β _ hy₂ w = sectorChart β _ hy₁ w := fun w hw => by
    have h : angle ((0 : ℝ), (-1 : ℂ)) w = angle ((0 : ℝ), (1 : ℂ)) w + 0 := by
      rw [hang₁, hang₂, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw.2.2]; ring
    show chartMap β _ w = chartMap β _ w
    rw [chartMap_eq_boost_smul h, mul_zero, boost_zero, one_smul]
  have hU₂ : ∀ w ∈ U₂, sectorChart β _ hy₂ w = boost β • sectorChart β _ hy₁ w := fun w hw => by
    have h : angle ((0 : ℝ), (-1 : ℂ)) w = angle ((0 : ℝ), (1 : ℂ)) w + 2 * π := by
      rw [hang₁, hang₂, Complex.arg_neg_eq_arg_add_pi_of_im_neg hw.2.2]; ring
    show chartMap β _ w = boost β • chartMap β _ w
    rw [chartMap_eq_boost_smul h, rate_mul_two_pi]
  -- rigidity on the images of the half-boxes
  have hU₁e : U₁ ⊆ e.source := fun w hw => (hT₁s (hU₁T hw).1).1
  have hU₂e : U₂ ⊆ e.source := fun w hw => (hT₁s (hU₂T hw).1).1
  have hr₁ : ∀ m : Minkowski 2, g₂ • m = g₁ • m := by
    refine IsRigidAction.smul_eq_of_eqOn (e.isOpen_image_of_subset_source hU₁o hU₁e)
      ⟨_, _, hq₁, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    show g₂ • e w = g₁ • e w
    rw [← hg₂' w (hU₁T hw).2, ← hg₁' w (hU₁T hw).1, hU₁ w hw]
  have hr₂ : ∀ m : Minkowski 2, g₂ • m = (boost β * g₁) • m := by
    refine IsRigidAction.smul_eq_of_eqOn (e.isOpen_image_of_subset_source hU₂o hU₂e)
      ⟨_, _, hq₂, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    show g₂ • e w = (boost β * g₁) • e w
    rw [mul_smul, ← hg₂' w (hU₂T hw).2, ← hg₁' w (hU₂T hw).1, hU₂ w hw]
  apply boost_smul_ne (Fact.out : 0 < β).ne'
  have h := (hr₂ (g₁⁻¹ • nullToMink (0, 1, 0))).symm.trans (hr₁ (g₁⁻¹ • nullToMink (0, 1, 0)))
  rwa [mul_smul, smul_inv_smul] at h

/-- **`Reg = {T > 0}`**, the complement of the line. -/
theorem reg_eq : Reg (Flat.isom 2) (Minkowski 2) (MisnerCone β) = axisᶜ := by
  refine Subset.antisymm (fun x hx hxa => ?_) ?_
  · obtain ⟨e, he, hxe⟩ := mem_support.1 hx
    exact eq_empty_iff_forall_notMem.1 (source_inter_axis_eq_empty he) x ⟨hxe, hxa⟩
  · rw [← support_sectorAtlas (β := β)]
    exact support_mono sectorAtlas_subset_aeAtlas

/-- **`Sing = Δ`**, the line `{T = 0}`. -/
theorem sing_eq : Sing (Flat.isom 2) (Minkowski 2) (MisnerCone β) = axis := by
  rw [Sing, reg_eq, compl_compl]

theorem sing_nonempty : (Sing (Flat.isom 2) (Minkowski 2) (MisnerCone β)).Nonempty := by
  rw [sing_eq]
  exact ⟨(0, 0), rfl⟩

/-- **The causality of the cone extends the natural causality of its regular part**: every chart of
the maximal a.e. atlas is an isomorphism of topological spacetimes onto an open set of Minkowski
space. -/
theorem chartIso_of_mem_aeAtlas :
    ∀ r ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (MisnerCone β), ChartIso (causality β) (minkowski 2)
        r :=
  forall_chartIso_aeAtlas_of_reg_subset minkowski_causallyArcConnected.absolutelyMinimalOn_all
    Flat.isom_strongMorphism isAEAtlas_sectorAtlas
    (by rintro a ⟨y, hy, rfl⟩; exact chartIso_sectorChart hy) (causality β).absolutelyMinimalOn
        aeAtlas_eq
    (by rw [reg_eq, support_sectorAtlas])


end Misner

end Causal
