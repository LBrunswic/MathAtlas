import GX.Lorentz.HypConeHSApex
import GX.BBS.FlatSheet
import GX.BBS.GerochRegular
import GX.BBS.CTCMisnerLine
import GX.BBS.RestrictOpen

/-!
# The flat particle of cone angle `π` as `ℝ^{1,2}` modulo a half-turn, its half-space chart, the cut particle `U_c`, and the time-like curves that go around the line

Target `T-bbs-flat-half-cone` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; `papers/bbs/NOTES-3+1.md`
N73 § 2.2), towards Gott's example, `papers/bbs/legacy/labeled/colI_v1.tex` l.1166–1174 (`GX.BBS.GottPair`).
No label is marked. 0 `sorry`, standard axioms only.

> Glue $P_1$ to $P_2$ by the elliptic isometry […] fixing $c$ pointwise. […] $c$ corresponds to a cone
> singularity with some cone angle $\theta$. (l.1149–1155)
>
> a massive particle in motion, with mass $m := 1 - \theta/2\pi$ (l.1169–1170)

Coordinates `(t, x, y)` on `ℝ^{1,2}` (`mvec`), metric `−dt² + dx² + dy²`; the axis is `{x = y = 0}`.

## Main declarations

* **`particle`**: `e(𝔢(L))` at `κ = 0` for `L = ℝ/πℤ` (`GX.coneApexCircle π`, cone angle `π`, mass `1/2`).
* **The folding map** `fold : ℝ^{1,2} → e(𝔢(L))`, `(t, w) ↦` the point `(t, |w|)` of the page of angle `arg w mod π`: continuous,
  open, onto (`continuous_fold`, `isOpenMap_fold`, `fold_surjective`); its fibres are the orbits of the half-turn
  `(t, w) ↦ (t, −w)` (`fold_eq_fold_iff`); it sends the axis onto the singular line (`fold_mem_sing_iff`) and is a local
  isometry off the axis (`exists_fold_smul_eq`, `isIso_of_eqOn_fold`). So the particle is the quotient of `ℝ^{1,2}` by
  the half-turn. Tool: the homeomorphism `invHomeo : e(𝔢(L)) ≃ₜ ℝ × ℂ`, `(t, w) ↦ (t, w²)`.
* **`flat_half_cone`, the statement**: (1) `halfChart`, the folding map on `{y > 0}`, is an isometric chart of
  this half-space, and misses exactly the image of `{y = 0}`; (2) for `c > 0` the image of `{y ≥ c}` is closed, its complement
  `U_c` (`cutOpens c`) contains the line and is a massive particle structure, every singular point having the link `𝔢(L)`;
  (3) for `X ≠ 0`, `0 < d < c`, `τ > 2d`, a future time-like curve of record of `U_c`, without singular point, goes from
  `(0, X, d)` to `(τ, −X, d)` through the edge of the chart.
* **The curves**: `isCurve_comp_of_reads`, a map from `ℝ^{1,2}` that reads in `G₀` near a curve carries it to a curve of
  record; `isCurve_fold`.

**The curve.** `(τ, −X, d)` and `(τ, X, −d)` are the same point of the particle. The curve is the image of the segment from
`(0, X, d)` to `(τ, X, −d)`, of square `−τ² + 4d²`.

## Hypothesis checklist

| target | here |
|---|---|
| « the circle `L` of cone angle `π` » | ✓ the explicit `ℝ/πℤ` at the pole, with its explicit developing data |
| « an isometric chart of the half-space `{y > 0}`, seen from the line » | ✓ `isIso_halfChart`; `fold` extends it continuously to the closed half-space, the axis going to the line |
| « `U_c`, the complement of `{y ≥ c}` of this chart », open | ✓ `isClosed_farSet`: closed in the whole space, the line included |
| « a massive particle structure » | ✓ with the cone angle of each point |
| « for `X > 0`, `0 < d < c`, `τ > 2d` » | ✓ weaker: `X ≠ 0` |
| « a future time-like curve of record » | ✓ `IsCurve (KLt 0)` |
| « that goes around the line » | ⚠ reading: at `s = 1/2` it is at `(τ/2, X, 0) = (τ/2, −X, 0)`, not in the chart |

## SCOPE (disclosed)

* **(a)** Cone angle `π` and `κ = 0` only. For a cone angle `2π/n` the same map with `w^n` would do [r].
* **(b)** The circle is explicit. That every circle of cone angle `π` over a time-like point is isomorphic to it is not
  proved here (`GX.BBS.EllipticAngle`, SCOPE (b)).
* **(c)** The bound `τ > 2d` is what the segment needs; that it is necessary for every curve is not claimed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through `GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology Real

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

namespace FlatHalfCone

/-! ## 1. The space `e(𝔢(L))`, `L = ℝ/πℤ`, as `ℝ × ℂ` -/

instance factPiPos : Fact (0 < π) := ⟨pi_pos⟩

/-- The space of `e(𝔢(L))` for `L = ℝ/πℤ`. -/
abbrev Particle : Type := Susp (BiSusp (AddCircle π))

/-- **The flat particle of cone angle `π`**: `e(𝔢(L))` at `κ = 0`, `L = ℝ/πℤ`. -/
def particle : SingularKStructure 0 Particle := (coneApexDevData π).liftedSusp.kSuspStructure 0

/-- The space part of a vector, as a complex number. -/
def cz (u : 𝕄) : ℂ := Complex.orthonormalBasisOneI.repr.symm u.2

theorem continuous_cz : Continuous cz :=
  Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_snd

theorem repr_cz (u : 𝕄) : Complex.orthonormalBasisOneI.repr (cz u) = u.2 :=
  LinearIsometryEquiv.apply_symm_apply _ _

theorem cz_eq_zero_iff {u : 𝕄} : cz u = 0 ↔ u.2 = 0 :=
  LinearIsometryEquiv.map_eq_zero_iff _

theorem ext_cz {u v : 𝕄} (h1 : u.1 = v.1) (h2 : cz u = cz v) : u = v :=
  Prod.ext h1 (by rw [← repr_cz u, h2, repr_cz])

/-- `e^{2iσ}` on `ℝ/πℤ`. -/
def ee (σ : AddCircle π) : ℂ := (AddCircle.toCircle σ : ℂ)

theorem ee_coe (a : ℝ) : ee (a : AddCircle π) = Complex.exp ((2 * a : ℝ) * Complex.I) := by
  rw [ee, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 3
  field_simp

theorem norm_ee (σ : AddCircle π) : ‖ee σ‖ = 1 := Circle.norm_coe _

theorem continuous_ee : Continuous ee := continuous_subtype_val.comp AddCircle.continuous_toCircle

theorem ee_injective : Function.Injective ee := fun _ _ h =>
  AddCircle.injective_toCircle pi_ne_zero (Circle.ext h)

/-- **The invariant** `(t, z²)` of `e(𝔢(L))`. -/
def inv : Particle → ℝ × ℂ :=
  pageLift (fun σ a b => (a, (b : ℂ) ^ 2 * ee σ)) fun σ σ' a => by simp

theorem inv_pagePt (σ : AddCircle π) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    inv (pagePt σ a b) = (a, (b : ℂ) ^ 2 * ee σ) := pageLift_pagePt _ _ σ hb

theorem continuous_inv : Continuous inv := by
  haveI : CompactSpace (AddCircle π) := inferInstance
  refine continuous_pageLift ?_
  have := continuous_ee
  fun_prop

theorem inv_injective : Function.Injective inv := by
  intro z z' h
  obtain ⟨σ, a, b, hb, rfl⟩ := exists_eq_pagePt z
  obtain ⟨σ', a', b', hb', rfl⟩ := exists_eq_pagePt z'
  rw [inv_pagePt σ a hb, inv_pagePt σ' a' hb', Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hn := congrArg norm h
  simp only [norm_mul, norm_pow, Complex.norm_real, norm_ee, mul_one, Real.norm_eq_abs,
    sq_abs] at hn
  have hbb : b = b' := by nlinarith [sq_nonneg (b - b'), sq_nonneg (b + b')]
  subst hbb
  rcases hb.eq_or_lt with rfl | hb0
  · exact pagePt_zero_right _ _ _
  · have : ((b : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hb0.ne')
    rw [ee_injective (mul_left_cancel₀ this h)]

theorem isClosedMap_inv : IsClosedMap inv := by
  intro K hK
  -- the closed graph over the compact circle
  let f : AddCircle π × (ℝ × ℝ) → AddCircle π × (ℝ × ℂ) := fun q =>
    (q.1, (q.2.1, (max q.2.2 0 : ℝ) ^ 2 * ee q.1))
  let K' : Set (AddCircle π × (ℝ × ℂ)) :=
    {q | pagePt q.1 q.2.1 √‖q.2.2‖ ∈ K ∧ q.2.2 = (‖q.2.2‖ : ℂ) * ee q.1}
  have hK' : IsClosed K' := by
    have h1 : Continuous fun q : AddCircle π × (ℝ × ℂ) => pagePt q.1 q.2.1 √‖q.2.2‖ :=
      continuous_pagePt.comp (by fun_prop :
        Continuous fun q : AddCircle π × (ℝ × ℂ) => (q.1, q.2.1, √‖q.2.2‖))
    have := continuous_ee
    exact (hK.preimage h1).inter (isClosed_eq (by fun_prop) (by fun_prop))
  have e : inv '' K = Prod.snd '' K' := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨σ, a, b, hb, rfl⟩ := exists_eq_pagePt z
      rw [inv_pagePt σ a hb]
      have hn : ‖(b : ℂ) ^ 2 * ee σ‖ = b ^ 2 := by
        rw [norm_mul, norm_ee, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine ⟨(σ, (a, (b : ℂ) ^ 2 * ee σ)), ⟨?_, ?_⟩, rfl⟩
      · show pagePt σ a √‖(b : ℂ) ^ 2 * ee σ‖ ∈ K
        rwa [hn, Real.sqrt_sq hb]
      · show (b : ℂ) ^ 2 * ee σ = (‖(b : ℂ) ^ 2 * ee σ‖ : ℂ) * ee σ
        rw [hn]; push_cast; rfl
    · rintro ⟨⟨σ, a, w⟩, ⟨h1, h2⟩, rfl⟩
      refine ⟨_, h1, ?_⟩
      show inv (pagePt σ a √‖w‖) = (a, w)
      rw [inv_pagePt σ a (Real.sqrt_nonneg _), ← Complex.ofReal_pow,
        Real.sq_sqrt (norm_nonneg _), ← h2]
  rw [e]
  exact isClosedMap_snd_of_compactSpace _ hK'

/-! ## 2. The folding map `F : ℝ^{1,2} → e(𝔢(L))`, two to one modulo the half-turn -/

/-- **The folding map**: `(t, w) ↦` the point of the page of angle `arg w mod π` at `(t, |w|)`. -/
def fold (u : 𝕄) : Particle := pagePt ((Complex.arg (cz u) : ℝ) : AddCircle π) u.1 ‖cz u‖

theorem inv_fold (u : 𝕄) : inv (fold u) = (u.1, cz u ^ 2) := by
  rw [fold, inv_pagePt _ _ (norm_nonneg _), ee_coe]
  congr 1
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (cz u)]
  rw [mul_pow, ← Complex.exp_nat_mul]
  congr 2
  push_cast; ring

theorem inv_surjective : Function.Surjective inv := by
  rintro ⟨a, w⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) two_pos
  exact ⟨fold (a, Complex.orthonormalBasisOneI.repr z), by rw [inv_fold]; simp [cz, hz]⟩

/-- **`e(𝔢(L)) ≃ₜ ℝ × ℂ`** by `(t, z²)`, for the cone angle `π`. -/
def invHomeo : Particle ≃ₜ ℝ × ℂ :=
  (Equiv.ofBijective inv ⟨inv_injective, inv_surjective⟩).toHomeomorphOfContinuousClosed
    continuous_inv isClosedMap_inv

theorem invHomeo_fold (u : 𝕄) : invHomeo (fold u) = (u.1, cz u ^ 2) := inv_fold u

theorem fold_eq (u : 𝕄) : fold u = invHomeo.symm (u.1, cz u ^ 2) := by
  rw [← invHomeo_fold, Homeomorph.symm_apply_apply]

theorem continuous_fold : Continuous fold := by
  have h : fold = fun u => invHomeo.symm (u.1, cz u ^ 2) := funext fold_eq
  rw [h]
  exact invHomeo.symm.continuous.comp (continuous_fst.prodMk (continuous_cz.pow 2))

theorem fold_surjective : Function.Surjective fold := by
  intro z
  obtain ⟨⟨a, w⟩, rfl⟩ := invHomeo.symm.surjective z
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) two_pos
  exact ⟨(a, Complex.orthonormalBasisOneI.repr c), by rw [fold_eq]; simp [cz, hc]⟩

/-- `ℝ^{1,2} ≃ₜ ℝ × ℂ`. -/
def czHomeo : 𝕄 ≃ₜ ℝ × ℂ :=
  (Homeomorph.refl ℝ).prodCongr Complex.orthonormalBasisOneI.repr.symm.toHomeomorph

theorem isOpenMap_sq : IsOpenMap fun z : ℂ => z ^ 2 := by
  have h : AnalyticOnNhd ℂ (fun z : ℂ => z ^ 2) univ := fun z _ => by fun_prop
  rcases h.is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | h
  · have h0 : (0 : ℂ) ^ 2 = w := hw 0 (mem_univ _)
    have h1 : (1 : ℂ) ^ 2 = w := hw 1 (mem_univ _)
    rw [← h0] at h1
    norm_num at h1
  · exact fun s hs => h s (subset_univ _) hs

/-- **The folding map is open.** -/
theorem isOpenMap_fold : IsOpenMap fold := by
  have h : fold = invHomeo.symm ∘ Prod.map id (fun z : ℂ => z ^ 2) ∘ czHomeo := funext fold_eq
  rw [h]
  exact invHomeo.symm.isOpenMap.comp ((IsOpenMap.id.prodMap isOpenMap_sq).comp czHomeo.isOpenMap)

/-- **The half-turn** `(t, w) ↦ (t, −w)` about the time axis, in `SO₀(1,2)`. -/
def halfRot : Causal.Flat.lorentz 2 := (coneApexRot π : GammaP (HS.pole 2))

theorem halfRot_apply (u : 𝕄) : (halfRot : 𝕄 ≃ₗ[ℝ] 𝕄) u = (u.1, -u.2) := by
  show minkSpaceRot (Circle.exp π) u = _
  rw [minkSpaceRot_apply]
  congr 1
  show Complex.orthonormalBasisOneI.repr ((Circle.exp π : ℂ) *
    Complex.orthonormalBasisOneI.repr.symm u.2) = -u.2
  rw [Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul, map_neg,
    LinearIsometryEquiv.apply_symm_apply]

theorem cz_neg (u : 𝕄) : cz (u.1, -u.2) = -cz u := map_neg _ _

/-- **The fibres of the folding map** are the orbits of the half-turn. -/
theorem fold_eq_fold_iff {u v : 𝕄} : fold u = fold v ↔ v = u ∨ v = (u.1, -u.2) := by
  rw [← invHomeo.injective.eq_iff, invHomeo_fold, invHomeo_fold, Prod.mk.injEq, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact Or.inl (ext_cz h1.symm h2.symm)
    · refine Or.inr (ext_cz h1.symm ?_)
      rw [cz_neg, h2, neg_neg]
  · rintro (rfl | rfl)
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr (by rw [cz_neg, neg_neg])⟩

/-- **The singular line is the image of the time axis.** -/
theorem fold_mem_sing_iff {u : 𝕄} : fold u ∈ particle.sing ↔ u.2 = 0 := by
  rw [← cz_eq_zero_iff, ← norm_eq_zero]
  exact pagePt_mem_sing_iff _ _ (norm_nonneg _)

/-! ## 3. The folding map is a local isometry off the axis -/

/-- A point off the line, of a page over the source of `c`, is in the cone chart over `c`. -/
theorem pagePt_mem_kConeChart_source {L : Type} [TopologicalSpace L] {p : HS 2}
    {c : OpenPartialHomeomorph L (Link p)} {W : L → 𝕄} (hW : IsConeLift c W) {σ : L}
    (hσ : σ ∈ c.source) {α β : ℝ} (hβ : 0 < β) :
    pagePt σ α β ∈ ((liftedConeChart c W hW).kConeChart 0).source := by
  rw [LiftedChart.kConeChart_source]
  obtain ⟨h1, h2, h3⟩ := pagePt_eq_mk_reg σ (α := α) hβ
  have h4 : (σ, (⟨upAngle α β, upAngle_mem α β⟩ : Icc (0 : ℝ) π)) ∈ BiSusp.regSet c.source :=
    ⟨hσ, h2.2⟩
  have h5 : BiSusp.mk' (σ, (⟨upAngle α β, upAngle_mem α β⟩ : Icc (0 : ℝ) π)) ∈
      (liftedConeChart c W hW).chart.source := mem_image_of_mem _ h4
  rw [h1]
  exact mem_image_of_mem _ (mk_mem_prod h5 h3)

/-- The value of a cone chart of the particle at `fold y`. -/
theorem kConeChart_fold (φ₀ : ℝ) (y : 𝕄) :
    ((liftedConeChart (coneApexChart π φ₀) (coneApexW π φ₀)
      (isConeLift_coneApexW φ₀)).kConeChart 0 (fold y) : KAmb 2) =
      kStraight 0 (y.1 • ((HS.pole 2 : HS 2) : 𝕄) +
        ‖cz y‖ • coneApexW π φ₀ ((Complex.arg (cz y) : ℝ) : AddCircle π)) :=
  kConeChart_pagePt (C := coneApexCircle π) 0 (isConeLift_coneApexW φ₀) _ (norm_nonneg _)

theorem eventually_ne_of {f g : 𝕄 → kModel 0 2} {x : 𝕄} (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) (h : f x ≠ g x) : ∀ᶠ y in 𝓝 x, f y ≠ g y :=
  (hf.prodMk hg).eventually (isClosed_diagonal.isOpen_compl.mem_nhds h)

/-- **The folding map reads as an element of `G₀`** in every chart of the particle, near every point
off the time axis. -/
theorem exists_fold_smul_eq {x : 𝕄} (hx : x.2 ≠ 0) {e' : OpenPartialHomeomorph Particle (kModel 0 2)}
    (he' : e' ∈ particle.atlas) (hxe' : fold x ∈ e'.source) :
    ∃ g : kGroup 0 2, ∀ᶠ y in 𝓝 x, e' (fold y) = g • flatPt y := by
  have hzx : 0 < ‖cz x‖ := norm_pos_iff.2 fun h => hx (cz_eq_zero_iff.1 h)
  -- one cone chart at `fold x`
  set σ : AddCircle π := ((Complex.arg (cz x) : ℝ) : AddCircle π)
  set φ₀ := angRep π σ
  set a := liftedConeChart (coneApexChart π φ₀) (coneApexW π φ₀) (isConeLift_coneApexW φ₀)
  set e := a.kConeChart 0
  have he : e ∈ particle.atlas := ⟨a, ⟨_, _, _, isLiftOf_coneApexW φ₀, rfl⟩, rfl⟩
  have hxe : fold x ∈ e.source := by
    exact pagePt_mem_kConeChart_source (isConeLift_coneApexW φ₀)
      (mem_coneApexChart_source_self σ) hzx
  -- its two possible values
  have hval : ∀ y : 𝕄, e (fold y) = flatPt y ∨ e (fold y) = flatPt (y.1, -y.2) := by
    intro y
    have h1 : (e (fold y) : KAmb 2) = kStraight 0 (y.1 • ((HS.pole 2 : HS 2) : 𝕄) +
        ‖cz y‖ • coneApexW π φ₀ ((Complex.arg (cz y) : ℝ) : AddCircle π)) :=
      kConeChart_fold φ₀ y
    have hk : ∀ u : 𝕄, kStraight 0 u = (1, u) := fun u => by
      simp [kStraight, kStrX, kStrM]
    set b := φ₀ + angRep π (((Complex.arg (cz y) : ℝ) : AddCircle π) - (φ₀ : AddCircle π)) with hb
    have hcoe : ((b : ℝ) : AddCircle π) = ((Complex.arg (cz y) : ℝ) : AddCircle π) :=
      coe_chartAngle _ _
    have hsq : (Circle.exp b : ℂ) ^ 2 = Complex.exp (Complex.arg (cz y) * Complex.I) ^ 2 := by
      have h := congrArg ee hcoe
      rw [ee_coe, ee_coe] at h
      rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      convert h using 2 <;> push_cast <;> ring
    have hW : y.1 • ((HS.pole 2 : HS 2) : 𝕄) + ‖cz y‖ • coneApexDir b =
        (y.1, Complex.orthonormalBasisOneI.repr ((‖cz y‖ : ℂ) * Circle.exp b)) := by
      refine Prod.ext ?_ ?_
      · show y.1 * 1 + ‖cz y‖ * 0 = y.1
        ring
      · show y.1 • (0 : EuclideanSpace ℝ (Fin 2)) +
          ‖cz y‖ • Complex.orthonormalBasisOneI.repr (Circle.exp b : ℂ) = _
        rw [smul_zero, zero_add, ← map_smul, Complex.real_smul]
    have h2 : (e (fold y) : KAmb 2) =
        (1, (y.1, Complex.orthonormalBasisOneI.repr ((‖cz y‖ : ℂ) * Circle.exp b))) := by
      rw [h1, ← hW, hk]; rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · refine Or.inl (Subtype.ext (h2.trans ?_))
      rw [h, Complex.norm_mul_exp_arg_mul_I, repr_cz]; rfl
    · refine Or.inr (Subtype.ext (h2.trans ?_))
      rw [h, mul_neg, Complex.norm_mul_exp_arg_mul_I, map_neg, repr_cz]; rfl
  have hc : ContinuousAt (fun y => e (fold y)) x :=
    (e.continuousAt hxe).comp continuous_fold.continuousAt
  have hc1 : Continuous fun y : 𝕄 => flatPt (y.1, -y.2) :=
    continuous_flatPt.comp (continuous_fst.prodMk continuous_snd.neg)
  have hne : flatPt x ≠ flatPt (x.1, -x.2) := fun h => by
    have h' := congrArg Prod.snd (flatPt_injective h)
    have h2 : (2 : ℝ) • x.2 = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h'
    exact hx ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  have hg : ∃ g : kGroup 0 2, ∀ᶠ y in 𝓝 x, e (fold y) = g • flatPt y := by
    rcases hval x with h | h
    · refine ⟨1, ?_⟩
      have h3 : ∀ᶠ y in 𝓝 x, e (fold y) ≠ flatPt (y.1, -y.2) :=
        eventually_ne_of hc hc1.continuousAt (by rw [h]; exact hne)
      filter_upwards [h3] with y hy
      rw [one_smul]
      exact (hval y).resolve_right hy
    · refine ⟨kLinGroup 0 2 halfRot, ?_⟩
      have h3 : ∀ᶠ y in 𝓝 x, e (fold y) ≠ flatPt y :=
        eventually_ne_of hc continuous_flatPt.continuousAt (by rw [h]; exact hne.symm)
      filter_upwards [h3] with y hy
      rw [(hval y).resolve_left hy]
      apply Subtype.ext
      show ((1 : ℝ), ((y.1, -y.2) : 𝕄)) = kLin (halfRot : 𝕄 ≃ₗ[ℝ] 𝕄) ((1 : ℝ), y)
      rw [← halfRot_apply]; rfl
  obtain ⟨g, hg⟩ := hg
  obtain ⟨g', hg'⟩ := eventually_smul_eq_of_mem_gxGroupoid (particle.compatible e he e' he') hxe hxe'
  refine ⟨g' * g, ?_⟩
  filter_upwards [hg, continuous_fold.continuousAt.eventually hg'] with y h1 h2
  rw [h2, h1, mul_smul]

/-- **The folding map is a local isometry**: an open partial homeomorphism which is the folding map
on its source, a set off the time axis, is an isomorphism of the flat structure with the particle. -/
theorem isIso_of_eqOn_fold {ψ : OpenPartialHomeomorph 𝕄 Particle} (hψ : ∀ x ∈ ψ.source, ψ x = fold x)
    (h0 : ∀ x ∈ ψ.source, x.2 ≠ 0) : sheetStructure.IsIso particle ψ := by
  refine ⟨fun x hx => ?_, fun x hx _ e he hxe e' he' hxe' => ?_⟩
  · rw [hψ x hx, fold_mem_sing_iff]
    exact iff_of_false (h0 x hx) (notMem_empty _)
  · rw [hψ x hx] at hxe'
    obtain ⟨g, hg⟩ := exists_fold_smul_eq (h0 x hx) he' hxe'
    refine ⟨g, ?_⟩
    change e ∈ ({sheetChart} : Set _) at he
    rw [mem_singleton_iff.1 he]
    filter_upwards [hg, ψ.open_source.mem_nhds hx] with y hy hys
    rw [hψ y hys, hy]; rfl

/-- **A map `F : ℝ^{1,2} → M` that reads as an element of `G₀` near the points of a curve carries it to a
curve of `M`**, for every invariant `R` (`KLt 0`: time-like; `KLe 0`: causal). -/
theorem isCurve_comp_of_reads {M : Type*} [TopologicalSpace M] {A : SingularKStructure 0 M}
    {F : 𝕄 → M} (hF : Continuous F) {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant 0 R)
    {γ : ℝ → 𝕄} (hγ : sheetStructure.IsCurve R γ) (hsing : ∀ s ∈ Icc (0 : ℝ) 1, F (γ s) ∉ A.sing)
    (hread : ∀ s ∈ Icc (0 : ℝ) 1, ∀ e ∈ A.atlas, F (γ s) ∈ e.source →
      ∃ g : kGroup 0 2, ∀ᶠ y in 𝓝 (γ s), e (F y) = g • flatPt y) :
    A.IsCurve R (F ∘ γ) := by
  have hc : ContinuousOn (F ∘ γ) (Icc 0 1) := hF.comp_continuousOn hγ.1
  refine ⟨hc, fun s hs hreg => ?_, fun s hs hl => absurd hl.1 (hsing s hs)⟩
  obtain ⟨e, he, hxe⟩ := A.exists_chart hreg
  obtain ⟨g, hg⟩ := hread s hs e he hxe
  obtain ⟨ε, hε, hw⟩ := sheet_window hγ hs
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hγ.1 s hs).preimage_mem_nhdsWithin (inter_mem hg
      ((e.open_source.preimage hF).mem_nhds hxe)))
  have hW : ∀ u ∈ parWin s (min ε ε₂), u ∈ parWin s ε ∧ (e (F (γ u)) = g • flatPt (γ u) ∧
      F (γ u) ∈ e.source) := fun u hu => by
    refine ⟨⟨⟨by linarith [hu.1.1, min_le_left ε ε₂], by linarith [hu.1.2, min_le_left ε ε₂]⟩,
      hu.2⟩, hball ⟨?_, hu.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1.1, min_le_right ε ε₂], by linarith [hu.1.2, min_le_right ε ε₂]⟩
  refine ⟨e, he, min ε ε₂, lt_min hε hε₂, fun s₁ h₁ => ⟨(hW s₁ h₁).2.2, fun s₂ h₂ h12 => ?_⟩⟩
  have h := hw s₁ (hW s₁ h₁).1 s₂ (hW s₂ h₂).1 h12
  simp only [Function.comp_apply]
  rw [(hW s₁ h₁).2.1, (hW s₂ h₂).2.1]
  exact (hR g _ _ (flatPt (γ s₁)).2).2 h

/-- The folding map carries a time-like (`R = KLt 0`) or causal (`R = KLe 0`) curve of `ℝ^{1,2}` off the
time axis to one of the particle. -/
theorem isCurve_fold {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant 0 R) {γ : ℝ → 𝕄}
    (hγ : sheetStructure.IsCurve R γ) (h0 : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).2 ≠ 0) :
    particle.IsCurve R (fold ∘ γ) :=
  isCurve_comp_of_reads continuous_fold hR hγ (fun s hs h => h0 s hs (fold_mem_sing_iff.1 h))
    fun s hs _ he hxe => exists_fold_smul_eq (h0 s hs) he hxe

/-! ## 4. The half-space, the cut, and the curve that goes around the line -/

/-- The vector `(t, x, y)`. -/
def mvec (t x y : ℝ) : 𝕄 := (t, !₂[x, y])

theorem mvec_eta (u : 𝕄) : mvec u.1 (u.2 0) (u.2 1) = u :=
  Prod.ext rfl (by ext i; fin_cases i <;> rfl)

theorem mvec_neg (t x y : ℝ) : ((mvec t x y).1, -(mvec t x y).2) = mvec t (-x) (-y) :=
  Prod.ext rfl (by ext i; fin_cases i <;> rfl)

theorem minkQ_mvec (t x y : ℝ) : Causal.Flat.minkQ (mvec t x y) = -t ^ 2 + (x ^ 2 + y ^ 2) := by
  simp [Causal.Flat.minkQ, mvec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

theorem continuous_snd_apply (i : Fin 2) : Continuous fun u : 𝕄 => u.2 i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd

/-- **The open half-space** `{y > 0}` of `ℝ^{1,2}`; its edge `{y = 0}` contains the time axis. -/
def halfSpace : TopologicalSpace.Opens 𝕄 :=
  ⟨{u | 0 < u.2 1}, isOpen_lt continuous_const (continuous_snd_apply 1)⟩

theorem injOn_fold : InjOn fold (halfSpace : Set 𝕄) := by
  intro u hu v hv h
  rcases fold_eq_fold_iff.1 h with h | h
  · exact h.symm
  · have h1 : v.2 1 = -u.2 1 := by rw [h]; rfl
    have hu' : 0 < u.2 1 := hu
    have hv' : 0 < v.2 1 := hv
    linarith

/-- **The chart of the half-space**: the folding map on `{y > 0}`. -/
def halfChart : OpenPartialHomeomorph 𝕄 Particle :=
  OpenPartialHomeomorph.ofContinuousOpen (injOn_fold.toPartialEquiv fold _)
    continuous_fold.continuousOn isOpenMap_fold halfSpace.isOpen

theorem halfChart_apply (u : 𝕄) : halfChart u = fold u := rfl

theorem halfChart_source : halfChart.source = halfSpace := rfl

theorem isIso_halfChart : sheetStructure.IsIso particle halfChart :=
  isIso_of_eqOn_fold (fun _ _ => rfl) fun u hu h => by
    have hu' : 0 < u.2 1 := hu
    rw [h] at hu'
    exact lt_irrefl _ hu'

/-- `fold u` is in the half-space chart iff `u` is off the plane `{y = 0}`. -/
theorem fold_mem_halfChart_target_iff {u : 𝕄} : fold u ∈ halfChart.target ↔ u.2 1 ≠ 0 := by
  have e : halfChart.target = fold '' (halfSpace : Set 𝕄) := rfl
  rw [e]
  constructor
  · rintro ⟨v, hv, hvu⟩ h
    have hv' : 0 < v.2 1 := hv
    rcases fold_eq_fold_iff.1 hvu with rfl | rfl
    · exact hv'.ne' h
    · exact hv'.ne' (neg_eq_zero.1 h)
  · intro h
    rcases lt_or_gt_of_ne h with h | h
    · refine ⟨(u.1, -u.2), ?_, (fold_eq_fold_iff.2 (Or.inr rfl)).symm⟩
      show 0 < -u.2 1
      linarith
    · exact ⟨u, h, rfl⟩

/-- **What is cut off**: the image of `{y ≥ c}`. -/
def farSet (c : ℝ) : Set Particle := fold '' {u | c ≤ u.2 1}

theorem fold_mem_farSet_iff {c : ℝ} {u : 𝕄} : fold u ∈ farSet c ↔ c ≤ |u.2 1| := by
  constructor
  · rintro ⟨v, hv, hvu⟩
    have hv' : c ≤ v.2 1 := hv
    rcases fold_eq_fold_iff.1 hvu with rfl | rfl
    · exact hv'.trans (le_abs_self _)
    · show c ≤ |-v.2 1|
      rw [abs_neg]; exact hv'.trans (le_abs_self _)
  · intro h
    rcases le_total 0 (u.2 1) with h0 | h0
    · exact ⟨u, by rwa [abs_of_nonneg h0] at h, rfl⟩
    · exact ⟨(u.1, -u.2), by rwa [abs_of_nonpos h0] at h, (fold_eq_fold_iff.2 (Or.inr rfl)).symm⟩

/-- **The image of `{y ≥ c}` is closed** in the whole of the particle, the line included. -/
theorem isClosed_farSet (c : ℝ) : IsClosed (farSet c) := by
  have hq : IsQuotientMap fold := isOpenMap_fold.isQuotientMap continuous_fold fold_surjective
  rw [← hq.isClosed_preimage]
  have e : fold ⁻¹' farSet c = {u | c ≤ |u.2 1|} := ext fun _ => fold_mem_farSet_iff
  rw [e]
  exact isClosed_le continuous_const (continuous_snd_apply 1).abs

/-- **The cut particle** `U_c`: the particle less the image of `{y ≥ c}`. -/
def cutOpens (c : ℝ) : TopologicalSpace.Opens Particle := ⟨(farSet c)ᶜ, (isClosed_farSet c).isOpen_compl⟩

theorem fold_mem_cutOpens_iff {c : ℝ} {u : 𝕄} : fold u ∈ cutOpens c ↔ |u.2 1| < c :=
  (not_congr fold_mem_farSet_iff).trans not_le

/-- The line is in `U_c`. -/
theorem sing_subset_cutOpens {c : ℝ} (hc : 0 < c) : particle.sing ⊆ cutOpens c := by
  intro z hz
  obtain ⟨u, rfl⟩ := fold_surjective z
  refine fold_mem_cutOpens_iff.2 ?_
  rw [fold_mem_sing_iff.1 hz]
  simpa using hc

theorem minkQ_coneApexCircle_pt :
    Causal.Flat.minkQ (((coneApexCircle π).pt : HS 2) : 𝕄) < 0 := by
  show Causal.Flat.minkQ ((HS.pole 2 : HS 2) : 𝕄) < 0
  rw [minkQ_pole]; norm_num

/-- **The particle is massive**, of mass `1/2`. -/
theorem isMassiveParticleStructure_particle : particle.IsMassiveParticleStructure :=
  (coneApexDevData π).isMassiveParticleStructure 0 minkQ_coneApexCircle_pt
    (by rw [coneAngle_coneApexCircle]; linarith [pi_pos])

/-- Being a curve depends on the values on `[0, 1]` only. -/
theorem isCurve_congr {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}
    {R : KAmb 2 → KAmb 2 → Prop} {γ γ' : ℝ → M} (hγ : A.IsCurve R γ)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, γ' s = γ s) : A.IsCurve R γ' := by
  refine ⟨hγ.1.congr h, fun s hs hreg => ?_, fun s hs hl => ?_⟩
  · rw [h s hs] at hreg
    obtain ⟨e, he, ε, hε, hw⟩ := hγ.2.1 s hs hreg
    refine ⟨e, he, ε, hε, fun s₁ h₁ => ?_⟩
    rw [h s₁ h₁.2]
    refine ⟨(hw s₁ h₁).1, fun s₂ h₂ h12 => ?_⟩
    rw [h s₂ h₂.2]
    exact (hw s₁ h₁).2 s₂ h₂ h12
  · rw [h s hs] at hl
    obtain ⟨L, i, C, Δ, φ, hφ, ε, hε, h1, h2⟩ := hγ.2.2 s hs hl
    refine ⟨L, i, C, Δ, φ, hφ, ε, hε, fun s₁ h₁ => by rw [h s₁ h₁.2]; exact h1 s₁ h₁,
      fun s₁ h₁ s₂ h₂ h12 => ?_⟩
    rw [h s₁ h₁.2, h s₂ h₂.2]
    exact h2 s₁ h₁ s₂ h₂ h12

/-- **The segment from `(0, X, d)` to `(τ, X, −d)`**, `(τ, X, −d)` being `(τ, −X, d)` in the particle. -/
def seg (τ X d s : ℝ) : 𝕄 := mvec (s * τ) X ((1 - 2 * s) * d)

theorem continuous_seg (τ X d : ℝ) : Continuous (seg τ X d) := by
  have h : Continuous fun s : ℝ => (![X, (1 - 2 * s) * d] : Fin 2 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact (by fun_prop : Continuous fun s : ℝ => (1 - 2 * s) * d)
  exact (by fun_prop : Continuous fun s : ℝ => s * τ).prodMk
    ((PiLp.continuous_toLp 2 _).comp h)

theorem isCurve_seg {τ X d : ℝ} (hd : 0 < d) (hτ : 2 * d < τ) :
    sheetStructure.IsCurve (KLt 0) (seg τ X d) := by
  refine sheet_isCurve_of (continuous_seg τ X d).continuousOn fun s₁ _ s₂ _ h12 => ?_
  rw [klt_zero_one_iff]
  have e : seg τ X d s₂ - seg τ X d s₁ = mvec ((s₂ - s₁) * τ) 0 (-(2 * (s₂ - s₁) * d)) := by
    refine Prod.ext ?_ ?_
    · show s₂ * τ - s₁ * τ = (s₂ - s₁) * τ
      ring
    · ext i
      fin_cases i
      · show X - X = 0
        ring
      · show (1 - 2 * s₂) * d - (1 - 2 * s₁) * d = -(2 * (s₂ - s₁) * d)
        ring
  have hs : 0 < s₂ - s₁ := sub_pos.2 h12
  rw [e]
  refine ⟨mul_pos hs (by linarith), ?_⟩
  rw [minkQ_mvec]
  have h1 : 2 * (s₂ - s₁) * d < (s₂ - s₁) * τ := by nlinarith
  have h2 : 0 < 2 * (s₂ - s₁) * d := by positivity
  nlinarith

/-- **The cut flat particle.** `particle` is `e(𝔢(L))` at `κ = 0` for the circle `L = ℝ/πℤ` of cone angle `π`.
(1) `halfChart` is an isometric chart of the half-space `{y > 0}` of `ℝ^{1,2}`, and `fold` extends it
continuously to all of `ℝ^{1,2}`, the time axis `{x = y = 0}` going onto the singular line; what the chart
misses is the image of the plane `{y = 0}`.
(2) For `c > 0` the image of `{y ≥ c}` is closed, and what is left, `U_c = cutOpens c`, contains the whole
line and is a massive particle structure, of cone angle `π` at every singular point.
(3) For `X ≠ 0`, `0 < d < c`, `τ > 2d` there is a future time-like curve of record of `U_c`, without
singular point, from the point `(0, X, d)` of the chart to `(τ, −X, d)`; it leaves the chart, through the point `(τ/2, X, 0)` of
the edge, which is `(τ/2, −X, 0)`. -/
theorem flat_half_cone :
    (coneApexCircle π).coneAngle = π ∧
    (halfChart.source = {u : 𝕄 | 0 < u.2 1} ∧ (∀ u, halfChart u = fold u) ∧
      sheetStructure.IsIso particle halfChart ∧ Continuous fold ∧
      particle.sing = fold '' {u | u.2 = 0} ∧
      halfChart.target = (fold '' {u | u.2 1 = 0})ᶜ) ∧
    ∀ c : ℝ, 0 < c → IsClosed (halfChart '' {u | c ≤ u.2 1}) ∧
      (cutOpens c : Set Particle) = (halfChart '' {u | c ≤ u.2 1})ᶜ ∧ particle.sing ⊆ cutOpens c ∧
      (particle.restrictOpens (cutOpens c)).IsMassiveParticleStructure ∧
      (∀ z ∈ (particle.restrictOpens (cutOpens c)).sing,
        (particle.restrictOpens (cutOpens c)).IsSingLinePointVia z (coneApexDevData π)) ∧
      ∀ X d τ : ℝ, X ≠ 0 → 0 < d → d < c → 2 * d < τ →
        ∃ γ : ℝ → cutOpens c, (particle.restrictOpens (cutOpens c)).IsCurve (KLt 0) γ ∧
          (γ 0 : Particle) = halfChart (mvec 0 X d) ∧ (γ 1 : Particle) = halfChart (mvec τ (-X) d) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, (γ s : Particle) ∉ particle.sing) ∧
          (γ (1 / 2) : Particle) = fold (mvec (τ / 2) X 0) ∧
          (γ (1 / 2) : Particle) = fold (mvec (τ / 2) (-X) 0) ∧
          (γ (1 / 2) : Particle) ∉ halfChart.target := by
  refine ⟨coneAngle_coneApexCircle, ⟨rfl, fun _ => rfl, isIso_halfChart, continuous_fold, ?_, ?_⟩,
    fun c hc => ⟨isClosed_farSet c, rfl, sing_subset_cutOpens hc,
      isMassiveParticleStructure_particle.restrictOpens, fun z hz => ?_, ?_⟩⟩
  · ext z
    obtain ⟨u, rfl⟩ := fold_surjective z
    rw [fold_mem_sing_iff]
    refine ⟨fun h => ⟨u, h, rfl⟩, ?_⟩
    rintro ⟨v, hv, hvu⟩
    exact fold_mem_sing_iff.1 (hvu ▸ fold_mem_sing_iff.2 hv)
  · ext z
    obtain ⟨u, rfl⟩ := fold_surjective z
    rw [fold_mem_halfChart_target_iff, mem_compl_iff, not_iff_not]
    refine ⟨fun h => ⟨u, h, rfl⟩, ?_⟩
    rintro ⟨v, hv, hvu⟩
    have hv' : v.2 1 = 0 := hv
    rcases fold_eq_fold_iff.1 hvu with rfl | rfl
    · exact hv'
    · show -v.2 1 = 0
      rw [hv', neg_zero]
  · have hz' : (z : Particle) ∈ particle.sing := hz
    refine SingularChartStructure.IsSingLinePointVia.restrictOpens ?_
    exact (particle.isIso_refl).isSingLinePointVia (x := (z : Particle)) (mem_univ _) hz'
  intro X d τ hX hd hdc hτ
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, fold (seg τ X d s) ∈ cutOpens c := fun s hs => by
    rw [fold_mem_cutOpens_iff]
    show |(1 - 2 * s) * d| < c
    rw [abs_lt]
    constructor <;> nlinarith [hs.1, hs.2]
  have hreg : ∀ s, (seg τ X d s).2 ≠ 0 := fun s h => hX (congrArg (fun w => w 0) h)
  let γ : ℝ → cutOpens c := fun s => ⟨fold (seg τ X d (projIcc 0 1 zero_le_one s)),
    hmem _ (projIcc 0 1 zero_le_one s).2⟩
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1, (γ s : Particle) = fold (seg τ X d s) := fun s hs => by
    show fold (seg τ X d (projIcc 0 1 zero_le_one s)) = _
    rw [projIcc_of_mem zero_le_one hs]
  have hcurve : particle.IsCurve (KLt 0) (fold ∘ seg τ X d) :=
    isCurve_fold (isKInvariant_klt 0) (isCurve_seg hd hτ) fun s _ => hreg s
  have hhalf : seg τ X d (1 / 2) = mvec (τ / 2) X 0 := by
    unfold seg; congr 1 <;> ring
  have h1 : (γ (1 / 2) : Particle) = fold (mvec (τ / 2) X 0) := by
    rw [hγ _ ⟨by norm_num, by norm_num⟩, hhalf]
  refine ⟨γ, ?_, ?_, ?_, fun s hs => ?_, h1, ?_, ?_⟩
  · rw [SingularChartStructure.isCurve_restrictOpens_iff (isKInvariant_klt 0)]
    exact isCurve_congr hcurve hγ
  · rw [hγ 0 ⟨le_rfl, zero_le_one⟩, halfChart_apply]
    congr 1; unfold seg; congr 1 <;> ring
  · rw [hγ 1 ⟨zero_le_one, le_rfl⟩, halfChart_apply, fold_eq_fold_iff]
    refine Or.inr ?_
    unfold seg
    rw [mvec_neg]; congr 1 <;> ring
  · rw [hγ s hs, fold_mem_sing_iff]; exact hreg s
  · rw [h1, fold_eq_fold_iff, mvec_neg, neg_zero]; exact Or.inr rfl
  · rw [h1, fold_mem_halfChart_target_iff]
    exact fun h => h rfl

end FlatHalfCone

end GX
