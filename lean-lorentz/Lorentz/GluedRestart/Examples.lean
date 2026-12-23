import Lorentz.GluedRestart

/-!
# Instances of ERS, Theorem 4.82

Programme target T-loc-quasilinear-glued-restart (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:1100`, `:1143`.

The equation is `g^{μν}(u) ∂_μ ∂_ν u = 0` with `g(u) = -(1 + u²) dt² + |dx|²`; the data are zero, on the open unit ball `S` of `{t = 0}`; `ℝ × X`, `X ≠ 0`.

* `wideData_isGHD`: `u = 0` is a GHD on every open `O`, causally convex for Minkowski, with `S ⊆ O ⊆ {|x| + |t| < 1}`.
* `wideData_le_cone`: **every** GHD of these data is on a subset of the double cone `{|x| + |t| < 1}`: the cones of `g(u)` contain Minkowski's for every `u`, and the lines of
  slope `< 1` through a point of the domain meet `S`. So `u = 0` on the double cone is a MGHD, `wideData_isMaximalGHD`.
* `instance_ers_theorem_4_82_printed`: **all hypotheses of Theorem 4.82 hold together**, in `ℝ^{d+1}`, `d ≥ 1`, with `∂U₁ ∖ ∂S` not empty; (4.83) is proved by Lemma 4.86.
* `instance_exists_extension`: the extension of the proof, at a GHD that is not maximal, `{|x| + |t| < 1, t < 1/2}`.

## Hypothesis checklist

| theorem | here |
|---|---|
| all hypotheses of `ers_theorem_4_82_printed`, of `ers_theorem_4_82_of_propertyTimelike` and of `exists_extension` | ✓ proved, none assumed |

## SCOPE (disclosed)

* The solution is `u = 0`, for which `g(u)` is Minkowski's metric, and by uniqueness every GHD of these data is `0`. `g` is not constant: `wideG_ne`.
* In the instance the conclusion of 4.82 also follows from `wideData_le_cone`, for `U ⊆ U₁`, and Theorem 4.64 or Corollary 4.71 (`∂₀` is timelike for every `g(u)`), for the agreement. It shows that the hypotheses hold together, not that the theorem is needed there.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u

variable (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-! ### The equation -/

/-- `g(u) = -(1 + u²) dt² + |dx|²`. -/
def wideG (a : ℝ) (_ : (ℝ × X) →L[ℝ] ℝ) : (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ :=
  minkowskiForm X - a ^ 2 • (fst ℝ ℝ X).smulRight (fst ℝ ℝ X)

@[simp] theorem wideG_apply (a : ℝ) (p : (ℝ × X) →L[ℝ] ℝ) (v w : ℝ × X) :
    wideG X a p v w = -(1 + a ^ 2) * (v.1 * w.1) + inner ℝ v.2 w.2 := by
  simp [wideG]; ring

theorem wideG_isLorentzForm (a : ℝ) (p : (ℝ × X) →L[ℝ] ℝ) : IsLorentzForm (wideG X a p) := by
  have ha : 0 < 1 + a ^ 2 := by positivity
  refine ⟨fun v w ↦ by simp [mul_comm, real_inner_comm], (1, 0), by rw [wideG_apply]; simp only [mul_one, inner_zero_left, add_zero]; linarith, ?_⟩
  rintro ⟨t, x⟩ h h0
  have ht : t = 0 := by
    rw [wideG_apply] at h
    simp only [one_mul, inner_zero_left, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (by linarith)
  subst ht
  have hx : x ≠ 0 := fun h ↦ h0 (by rw [h]; rfl)
  simpa using pow_pos (norm_pos_iff.2 hx) 2

theorem contDiff_wideG (n : ℕ∞ω) : ContDiff ℝ n (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ wideG X p.1 p.2) :=
  contDiff_const.sub ((contDiff_fst.pow 2).smul contDiff_const)

theorem wideG_zero (p : (ℝ × X) →L[ℝ] ℝ) : wideG X 0 p = minkowskiForm X := by simp [wideG]

/-- `g` is not constant. -/
theorem wideG_ne (p : (ℝ × X) →L[ℝ] ℝ) : wideG X 1 p ≠ wideG X 0 p := fun h ↦ by
  have := congrArg (fun L ↦ L ((1, 0) : ℝ × X) (1, 0)) h
  norm_num at this

theorem wideG_isSolution_zero (U : Opens (ℝ × X)) : IsSolution (wideG X) (fun _ _ ↦ 0) U (fun _ ↦ 0) :=
  ⟨contDiffOn_const, fun _ _ ↦ wideG_isLorentzForm X _ _, fun x _ ↦ by simp [formTrace_zero]⟩

/-- `∂₀ + v` is timelike for `g(u)`, for every `u` and every `|v| < 1`. -/
theorem wideG_slopeTimelike {u : ℝ × X → ℝ} {U : Opens (ℝ × X)} (h : IsHyperbolicOn (wideG X) u U) : SlopeTimelike (metric h) 1 := by
  intro x v hv
  change wideG X (u x) (fderiv ℝ u x) (1, v) (1, v) < 0
  rw [wideG_apply, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg v, sq_nonneg (u x)]

/-! ### The data -/

/-- The open unit ball of `X`. -/
def unitBall : Opens X := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

instance : PreconnectedSpace (unitBall X) := Subtype.preconnectedSpace (convex_ball (0 : X) 1).isPreconnected

variable [FiniteDimensional ℝ X]

/-- **Zero data on the open unit ball `S` of `{t = 0}`.** -/
def wideData : WaveData (wideG X) X (unitBall X) :=
  WaveData.ofSolution (wideG_isSolution_zero X ⊤) (ι := fun p ↦ graphMap (0 : X) p)
    ((IsEmbedding.of_leftInverse (f := Prod.snd) (fun _ ↦ rfl) continuous_snd (graphMap (0 : X)).continuous).comp IsEmbedding.subtypeVal)
    ((graphMap (0 : X)).contDiff.contMDiff.comp contMDiff_subtype_val) (by simp [finrank_prod, add_comm]) (fun _ ↦ trivial) fun p v hv ↦ by
      have e : (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, ℝ × X) (fun y : unitBall X ↦ graphMap (0 : X) y) p v : ℝ × X) = graphMap (0 : X) (v : X) := by
        refine (mfderiv_comp_opens_val (E := X) (E' := ℝ × X) (W := unitBall X) (f := graphMap (0 : X)) (x := p)
          (graphMap (0 : X)).differentiableAt.mdifferentiableAt v).trans ?_
        rw [mfderiv_eq_fderiv, (graphMap (0 : X)).fderiv]
        rfl
      have key : ∀ z : ℝ × X, z = graphMap (0 : X) (show X from v) → 0 < field (wideG X) (fun _ ↦ 0) (graphMap (0 : X) p) z z := by
        rintro _ rfl
        have h0 : (show X from v) ≠ 0 := hv
        have h1 := pow_pos (norm_pos_iff.2 h0) 2
        change 0 < wideG X 0 (fderiv ℝ (fun _ : ℝ × X ↦ (0 : ℝ)) (graphMap (0 : X) p)) _ _
        rw [wideG_apply, real_inner_self_eq_norm_sq]
        simp only [graphMap_apply, inner_zero_left, mul_zero, zero_add]
        exact h1
      exact key _ e

theorem wideData_surface : (wideData X).surface = {z : ℝ × X | z.1 = 0 ∧ ‖z.2‖ < 1} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨inner_zero_left _, mem_ball_zero_iff.1 p.2⟩
  · rintro ⟨h0, h1⟩
    exact ⟨⟨z.2, mem_ball_zero_iff.2 h1⟩, Prod.ext ((inner_zero_left _).trans h0.symm) rfl⟩

/-! ### The developments -/

/-- The double cone `{|x| + |t| < 1}`. -/
def unitCone : Opens (ℝ × X) := ⟨{z | ‖z.2‖ + |z.1| < 1}, isOpen_lt (by fun_prop) continuous_const⟩

/-- The double cone cut at `t = 1/2`. -/
def cutCone : Opens (ℝ × X) := unitCone X ⊓ ⟨{z | z.1 < 1 / 2}, isOpen_lt continuous_fst continuous_const⟩

omit [FiniteDimensional ℝ X] in
theorem unitCone_causallyConvexIn : (minkowskiTime X).causality.CausallyConvexIn (unitCone X : Set (ℝ × X)) ⊤ := by
  refine ⟨subset_univ _, fun x hx y hy z hz ↦ ?_⟩
  obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
  have h1 := minkowskiTime_le_iff.1 h1
  have h2 := minkowskiTime_le_iff.1 h2
  have hx : ‖x.2‖ + |x.1| < 1 := hx
  have hy : ‖y.2‖ + |y.1| < 1 := hy
  change ‖z.2‖ + |z.1| < 1
  rcases abs_cases z.1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · have := norm_sub_norm_le z.2 y.2
    rw [norm_sub_rev] at this
    linarith [le_abs_self y.1]
  · have := norm_sub_norm_le z.2 x.2
    linarith [neg_abs_le x.1]

omit [FiniteDimensional ℝ X] in
theorem cutCone_causallyConvexIn : (minkowskiTime X).causality.CausallyConvexIn (cutCone X : Set (ℝ × X)) ⊤ := by
  refine ⟨subset_univ _, fun x hx y hy z hz ↦ ⟨(unitCone_causallyConvexIn X).2 x hx.1 y hy.1 hz, ?_⟩⟩
  have h2 := minkowskiTime_le_iff.1 (Causal.Causality.mem_diamond.1 hz).2
  have h3 : y.1 < 1 / 2 := hy.2
  change z.1 < 1 / 2
  linarith [norm_nonneg (y.2 - z.2)]

/-- **`u = 0` is a GHD of the zero data on every open `O`, causally convex for Minkowski, with `S ⊆ O ⊆ {|x| + |t| < 1}`.** -/
theorem wideData_isGHD {O : Opens (ℝ × X)} (hO : O ≤ unitCone X) (hS : (wideData X).surface ⊆ O)
    (hc : (minkowskiTime X).causality.CausallyConvexIn (O : Set (ℝ × X)) ⊤) : (wideData X).IsGHD (fun _ _ ↦ 0) O fun _ ↦ 0 := by
  haveI := FiniteDimensional.proper ℝ X
  have k : IsHyperbolicOn (wideG X) (fun _ ↦ 0) ⊤ := (wideG_isSolution_zero X ⊤).isHyperbolicOn (contDiff_wideG X 0).continuous
  have hform : ∀ z, (metric k).form z = minkowskiForm X := fun z ↦ wideG_zero X (fderiv ℝ (fun _ : ℝ × X ↦ (0 : ℝ)) z)
  let σ : TimeOrientation (metric k) := (wideG_slopeTimelike X k).orientation one_pos
  have hle : ∀ N : Opens (ℝ × X), ∀ x y, (minkowskiTime X).causality.le N x y ↔ σ.ambientCausality.le N x y := fun N x y ↦ by
    refine Iff.trans ((minkowskiTime X).restrict_ambientCausality_iff (W := ⊤) le_top ⟨x, trivial⟩ ⟨y, trivial⟩).1.symm ⟨?_, ?_⟩
    · refine TimeOrientation.ambientCausality_le_of_cones le_top le_top fun z _ hz' _ v h ↦ ?_
      have h1 : minkowskiForm X v v ≤ 0 := h.1.2
      have h2 : minkowskiForm X (1, 0) v < 0 := h.2
      rw [← hform ⟨z, hz'⟩] at h1 h2
      exact ⟨⟨h.1.1, h1⟩, h2⟩
    · refine TimeOrientation.ambientCausality_le_of_cones le_top le_top fun z hz _ _ v h ↦ ?_
      have h1 : (metric k).form ⟨z, hz⟩ v v ≤ 0 := h.1.2
      have h2 : (metric k).form ⟨z, hz⟩ (1, 0) v < 0 := h.2
      rw [hform] at h1 h2
      exact ⟨⟨h.1.1, h1⟩, h2⟩
  have hC := (minkowskiTime X).causality_causallyArcConnected
  have h1 : (minkowskiTime X).causality.IsCauchySurfaceOn O {z : ℝ × X | z.1 = 0} := by
    refine .of_causallyConvexIn_of_related (B := ⊤) minkowskiTime_isCauchySurface hc fun s hs x hx h ↦ hS ?_
    have hs : s.1 = 0 := hs
    have hx : ‖x.2‖ + |x.1| < 1 := hO hx
    rw [wideData_surface]
    refine ⟨hs, ?_⟩
    rcases h with h | h
    · have h1 := minkowskiTime_le_iff.1 h
      have := norm_sub_norm_le s.2 x.2
      rw [norm_sub_rev] at this
      linarith [le_abs_self x.1]
    · have h1 := minkowskiTime_le_iff.1 h
      have := norm_sub_norm_le s.2 x.2
      linarith [neg_abs_le x.1]
  have h2 : (minkowskiTime X).causality.IsCauchySurfaceOn O (wideData X).surface := h1.of_inter_eq (by
    rw [wideData_surface]
    ext z
    refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
    have : ‖z.2‖ + |z.1| < 1 := hO h.2
    linarith [abs_nonneg z.1])
  exact WaveData.isGHD_of_isCauchySurfaceOn (contDiff_wideG X ∞) σ ⟨wideG_isSolution_zero X ⊤, fun _ _ ↦ ⟨rfl, rfl⟩⟩ le_top hS
    (Causal.Causality.globallyHyperbolicOn_of_agree (hle O) (.of_causallyConvexIn hC minkowskiTime_globallyHyperbolic hc))
    (Causal.Causality.isCauchySurfaceOn_of_agree (fun N _ ↦ hle N) h2)

theorem wideData_surface_subset_cutCone : (wideData X).surface ⊆ cutCone X := by
  rw [wideData_surface]
  rintro z ⟨h0, h1⟩
  refine ⟨?_, ?_⟩
  · change ‖z.2‖ + |z.1| < 1
    rw [h0]; simpa using h1
  · change z.1 < 1 / 2
    rw [h0]; norm_num

/-- **Every GHD of the zero data is on a subset of the double cone.** -/
theorem wideData_le_cone [Nontrivial X] {U : Opens (ℝ × X)} {u : ℝ × X → ℝ} (h : (wideData X).IsGHD (fun _ _ ↦ 0) U u) : U ≤ unitCone X := by
  obtain ⟨-, -, k, σ, -, hC⟩ := h
  -- a line of slope `< 1` through a point of `U` meets `S`
  have hl : ∀ z ∈ U, ∀ v : X, ‖v‖ < 1 → ‖z.2 + (0 - z.1) • v‖ < 1 := fun z hz v hv ↦ by
    have := ((wideG_slopeTimelike X k).line_mem hC.meetsTimelikeCurves (fun q hq ↦ by
      rw [wideData_surface] at hq; exact hq.1) hz hv).2
    rw [wideData_surface] at this
    exact this.2
  -- so `|x| + |t| ≤ 1` on `U`
  have hle : ∀ z ∈ U, ‖z.2‖ + |z.1| ≤ 1 := fun z hz ↦ by
    obtain ⟨e, he, hze⟩ : ∃ e : X, ‖e‖ = 1 ∧ z.2 = ‖z.2‖ • e := by
      by_cases h0 : z.2 = 0
      · obtain ⟨e, he⟩ := exists_norm_eq X zero_le_one
        exact ⟨e, he, by simp [h0]⟩
      · have : ‖z.2‖ ≠ 0 := norm_ne_zero_iff.2 h0
        exact ⟨‖z.2‖⁻¹ • z.2, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this], by rw [smul_smul, mul_inv_cancel₀ this, one_smul]⟩
    have key : ∀ s ∈ Ico (0 : ℝ) 1, ‖z.2‖ + s * |z.1| ≤ 1 := fun s hs ↦ by
      have hsg : z.1 * SignType.sign z.1 = |z.1| := by rw [self_mul_sign]
      have hsn : |((SignType.sign z.1 : SignType) : ℝ)| ≤ 1 := by
        rcases lt_trichotomy z.1 0 with h | h | h <;> simp [h]
      have h1 := hl z hz ((-(s * SignType.sign z.1) : ℝ) • e) (by
        rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hs.1]
        nlinarith [hs.1, hs.2, abs_nonneg ((SignType.sign z.1 : SignType) : ℝ)])
      have h2 : z.2 + (0 - z.1) • ((-(s * SignType.sign z.1) : ℝ) • e) = (‖z.2‖ + s * |z.1|) • e := by
        conv_lhs => rw [hze]
        rw [smul_smul, ← add_smul, ← hsg]
        congr 1; ring
      rw [h2, norm_smul, he, mul_one, Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans h1.le
    refine le_of_tendsto (f := fun s : ℝ ↦ ‖z.2‖ + s * |z.1|) (x := 𝓝[<] 1) ?_ ?_
    · have : Tendsto (fun s : ℝ ↦ ‖z.2‖ + s * |z.1|) (𝓝 1) (𝓝 (‖z.2‖ + 1 * |z.1|)) := by
        apply Continuous.tendsto; fun_prop
      rw [one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ico_mem_nhdsLT (zero_lt_one (α := ℝ))] with s hs using key s hs
  -- `U` is open: move `z` away from `{t = 0}`
  intro z hz
  have hc : Continuous fun s : ℝ ↦ ((z.1 + s, z.2) : ℝ × X) := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds (x := 0) (U.isOpen.mem_nhds (by simpa using hz)))
  have hmem : ∀ s : ℝ, |s| < ε → ((z.1 + s, z.2) : ℝ × X) ∈ U := fun s hs ↦ hball (by simpa [Real.dist_eq] using hs)
  change ‖z.2‖ + |z.1| < 1
  rcases abs_cases z.1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
  · have h1 := hle _ (hmem (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith))
    have := le_abs_self (z.1 + ε / 2)
    simp only at h1; linarith
  · have h1 := hle _ (hmem (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith))
    have := neg_abs_le (z.1 + -(ε / 2))
    simp only at h1; linarith

theorem unitCone_isGHD : (wideData X).IsGHD (fun _ _ ↦ 0) (unitCone X) fun _ ↦ 0 :=
  wideData_isGHD X le_rfl ((wideData_surface_subset_cutCone X).trans inter_subset_left) (unitCone_causallyConvexIn X)

theorem cutCone_isGHD : (wideData X).IsGHD (fun _ _ ↦ 0) (cutCone X) fun _ ↦ 0 :=
  wideData_isGHD X inf_le_left (wideData_surface_subset_cutCone X) (cutCone_causallyConvexIn X)

/-- **`u = 0` on the double cone is a MGHD of the zero data.** -/
theorem wideData_isMaximalGHD [Nontrivial X] : (wideData X).IsMaximalGHD (fun _ _ ↦ 0) (unitCone X) fun _ ↦ 0 :=
  ⟨unitCone_isGHD X, fun _ _ h hlt ↦ hlt.not_ge (wideData_le_cone X h)⟩

/-! ### The instances -/

omit [FiniteDimensional ℝ X] in
/-- (4.87) with `δ = 1`, for `u = 0` on any open set of `ℝ^{d+1}`. -/
theorem wideG_propertyTimelike (d : ℕ) (U : Opens (ℝ × EuclideanSpace ℝ (Fin d))) :
    PropertyTimelike (wideG (EuclideanSpace ℝ (Fin d))) (fun _ ↦ 0) U := by
  refine ⟨1, one_pos, fun x _ δ' hd ↦ ?_⟩
  have h : ‖(WithLp.toLp 2 δ' : EuclideanSpace ℝ (Fin d))‖ < 1 := by
    refine lt_of_le_of_lt ?_ hd
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
    simpa using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i ↦ |δ' i|) fun _ _ ↦ abs_nonneg _
  rw [wideG_apply, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (WithLp.toLp 2 δ' : EuclideanSpace ℝ (Fin d))]

/-- **All hypotheses of `ers_theorem_4_82_printed` hold together**, in `ℝ^{d+1}`, `d ≥ 1`: `g(u) = -(1 + u²) dt² + |dx|²`, `F = 0`, zero data on the open unit ball `S` of
`{t = 0}`, `u₁ = 0` on the double cone. It is a MGHD; (4.83) holds on `∂U₁ ∖ ∂S`, by Lemma 4.86, and this set contains `(1, 0)`. Last, the conclusion. -/
theorem instance_ers_theorem_4_82_printed (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d + 1))
    (wideData E).IsMaximalGHD (fun _ _ ↦ 0) (unitCone E) (fun _ ↦ 0) ∧
    (∀ p ∈ frontier (unitCone E : Set (ℝ × E)) \ (closure (wideData E).surface \ (wideData E).surface),
      PrintedBoundaryAt (unitCone E : Set (ℝ × E)) p) ∧
    ((1, 0) : ℝ × E) ∈ frontier (unitCone E : Set (ℝ × E)) \ (closure (wideData E).surface \ (wideData E).surface) ∧
    ∀ (U : Opens (ℝ × E)) (u : ℝ × E → ℝ), (wideData E).IsGHD (fun _ _ ↦ 0) U u → U ≤ unitCone E ∧ ∀ x ∈ U, u x = 0 := by
  intro E
  have h₁ := wideData_isMaximalGHD E
  obtain ⟨-, hS, k, σ, -, hC⟩ := id h₁.1
  have hb := ers_lemma_4_86_printed (wideG_propertyTimelike (d + 1) (unitCone E)) σ hS (fun q hq ↦ by
    rw [wideData_surface] at hq; exact hq.1) hC
  refine ⟨h₁, hb, ⟨?_, fun h ↦ ?_⟩, fun U u h ↦ ?_⟩
  · rw [(unitCone E).isOpen.frontier_eq]
    refine ⟨mem_closure_of_tendsto (f := fun s : ℝ ↦ ((s, 0) : ℝ × E)) (b := 𝓝[<] 1) ?_ ?_, ?_⟩
    · exact ((by fun_prop : Continuous fun s : ℝ ↦ ((s, 0) : ℝ × E)).tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with s hs
      change ‖(0 : E)‖ + |s| < 1
      rw [norm_zero, zero_add, abs_of_pos hs.1]; exact hs.2
    · change ¬ ‖(0 : E)‖ + |(1 : ℝ)| < 1
      simp
  · have h2 : closure (wideData E).surface ⊆ {z : ℝ × E | z.1 = 0} := closure_minimal
      (fun z hz ↦ by rw [wideData_surface] at hz; exact hz.1) (isClosed_eq continuous_fst continuous_const)
    exact one_ne_zero (h2 h.1 : (1 : ℝ) = 0)
  · have key := (WaveData.ers_theorem_4_82_printed (contDiff_wideG E ∞) contDiff_const h₁ hb).1 U u h
    exact ⟨key.1, fun x hx ↦ (key.2 hx).symm⟩

/-- **The extension of the proof of Theorem 4.82 at a GHD that is not maximal**: `u₁ = 0` on the cut double cone, `u₂ = 0` on the double cone, which is not contained in the first. Every
hypothesis of `WaveData.exists_extension` is proved. -/
theorem instance_exists_extension (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d + 1))
    ∃ (O : Opens (ℝ × E)) (u₃ : ℝ × E → ℝ), O ≤ unitCone E ∧ cutCone E < cutCone E ⊔ O ∧
      (wideData E).IsGHD (fun _ _ ↦ 0) (cutCone E ⊔ O) u₃ := by
  intro E
  have h₁ := cutCone_isGHD E
  obtain ⟨-, hS, k, σ, -, hC⟩ := id h₁
  have hone := (ers_lemma_4_86_timelike (wideG_propertyTimelike (d + 1) (cutCone E)) σ (fun q hq ↦ by
    rw [wideData_surface] at hq; exact hq.1) hC.meetsTimelikeCurves).2
  obtain ⟨O, u₃, h1, h2, h3, -, -⟩ := WaveData.exists_extension (contDiff_wideG E ∞) contDiff_const h₁ (unitCone_isGHD E) hone fun h ↦ by
    have h4 : ((3 / 4, 0) : ℝ × E) ∈ unitCone E := by
      change ‖(0 : E)‖ + |(3 / 4 : ℝ)| < 1
      rw [norm_zero, abs_of_pos] <;> norm_num
    have h5 : (3 / 4 : ℝ) < 1 / 2 := (h h4).2
    norm_num at h5
  exact ⟨O, u₃, h1, h2, h3⟩

end Quasilinear

end Lorentz
