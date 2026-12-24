import Lorentz.FlrwLineExtendible.Model

/-!
# The fibres of dimension one: the line, `ℍ¹` and the circle

Programme target T-loc-flrw-line-extendible (`programme/roadmap.toml`; layer 3, model `flrw`), part 2. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the lines of
`references/sbierski/text/sbierski2023c.txt`, a text extraction.

* `isNullModel_line`: a fibre isometric to `ℝ` by a smooth bijection. `isNullModel_flat`: `ℝ¹`. `isNullModel_hyp`: `ℍ¹`, `dx²/(1 + x²)`, by `arsinh x`.
* **`isNullModel_circle`**: the unit circle: `(T, σ, q) ↦ e^T R_σ q` on the punctured plane, `T = log |X|`, and `v` is the angle; `dRadius`, `dAngle` are `dT` and `dv`.

## Hypothesis checklist

| paper | here |
|---|---|
| `M_K = ℝ` for `K = 0, -1` (`:84`) | ✓ `EuclideanSpace ℝ (Fin 1)`, with the flat metric and with `hypMetric` |
| « replace the second factor by S¹ » (`:200–202`) | ✓ the unit circle, `roundMetric` |

## SCOPE (disclosed)

* Circles of other lengths are not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function Filter MeasureTheory
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v

namespace WarpedProduct

/-! ### Fibres isometric to the line -/

section Line

variable {E₁ : Type u'} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {F : Type v} [TopologicalSpace F] [ChartedSpace E₁ F] [IsManifold 𝓘(ℝ, E₁) 1 F]
  {n : ℕ∞ω} {h : ContMDiffRiemannianMetric 𝓘(ℝ, E₁) n E₁ (fun x : F ↦ TangentSpace 𝓘(ℝ, E₁) x)}

/-- **A fibre isometric to `ℝ`**, by a smooth bijection `j` with `h(b, b') = dj(b) dj(b')`: the coordinates `(T, j + σ)` on the plane. -/
theorem isNullModel_line {j : F → ℝ} (hj : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, ℝ) ∞ j) (hbij : Bijective j) (hjh : ∀ (q : F) (b b' : E₁), formAt h.inner q b b' = diffAt ℝ E₁ j q b * diffAt ℝ E₁ j q b') :
    IsNullModel h (E := ℝ × ℝ) ⊤ Prod.fst (fun _ ↦ ContinuousLinearMap.fst ℝ ℝ ℝ) (fun _ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ) (fun T σ q ↦ (T, σ + j q)) (fun q ↦ diffAt ℝ E₁ j q) where
  continuousOn_P := continuous_fst.continuousOn
  continuousOn_μ := continuousOn_const
  continuousOn_ν := continuousOn_const
  inj _ _ _ h1 h2 := Prod.ext h1 h2
  surj _ _ x y := ⟨(x, y), rfl, rfl⟩
  mem _ _ _ := trivial
  P_Ψ _ _ _ := rfl
  injective T σ q q' he := hbij.1 (add_left_cancel (congrArg Prod.snd he))
  metric := hjh
  contMDiff T σ hT hσ := by
    have k : ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f posLine → ContMDiff 𝓘(ℝ, ℝ × E₁) 𝓘(ℝ, ℝ) ∞ fun z : posLine × F ↦ f z.1 := fun f hf z ↦
      ((contMDiffAt_subtype_iff (U := posLine)).2 ((hf.contDiffAt (posLine.isOpen.mem_nhds z.1.2)).contMDiffAt)).comp z (contMDiff_fst (E := ℝ) (E' := E₁) z)
    exact (k T hT).prodMk_space ((k σ hσ).add (hj.comp (contMDiff_snd (E := ℝ) (E' := E₁))))
  deriv T σ T' σ' z v hT hσ := by
    have h0 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : posLine → ℝ) z.1 _ := ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := 1) (U := posLine)).mdifferentiable one_ne_zero z.1).hasMFDerivAt
    have hj' : HasMFDerivAt 𝓘(ℝ, E₁) 𝓘(ℝ, ℝ) j z.2 (diffAt ℝ E₁ j z.2) := (hj.mdifferentiable (by simp) z.2).hasMFDerivAt
    have h1 := hasMFDerivAt_prodMk_space (h0.comp z (hasMFDerivAt_fst (E := ℝ) (E' := E₁) z)) (hj'.comp z (hasMFDerivAt_snd (E := ℝ) (E' := E₁) z))
    have h2 : HasFDerivAt (fun y : ℝ × ℝ ↦ (T y.1, σ y.1 + y.2)) _ (z.1.1, j z.2) :=
      (HasFDerivAt.comp (g := T) (f := (Prod.fst : ℝ × ℝ → ℝ)) (z.1.1, j z.2) hT.hasFDerivAt hasFDerivAt_fst).prodMk
        ((HasFDerivAt.comp (g := σ) (f := (Prod.fst : ℝ × ℝ → ℝ)) (z.1.1, j z.2) hσ.hasFDerivAt hasFDerivAt_fst).add hasFDerivAt_snd)
    have h3 := (HasMFDerivAt.comp z h2.hasMFDerivAt h1).mfderiv
    have h4 : (mfderiv 𝓘(ℝ, ℝ × E₁) 𝓘(ℝ, ℝ × ℝ) (fun z : posLine × F ↦ ((T z.1, σ z.1 + j z.2) : ℝ × ℝ)) z v : ℝ × ℝ) = (v.1 * T', v.1 * σ' + diffAt ℝ E₁ j z.2 v.2) := by
      refine (congrArg (fun L : ℝ × E₁ →L[ℝ] ℝ × ℝ ↦ L v) h3).trans ?_
      have key : ∀ s : ℝ, s = v.1 → ((s * T', s * σ' + diffAt ℝ E₁ j z.2 v.2) : ℝ × ℝ) = (v.1 * T', v.1 * σ' + diffAt ℝ E₁ j z.2 v.2) := by rintro _ rfl; rfl
      exact key _ (mfderiv_opens_val posLine z.1 v.1)
    exact ⟨(congrArg Prod.fst h4).trans (mul_comm _ _), (congrArg Prod.snd h4).trans (congrArg (· + diffAt ℝ E₁ j z.2 v.2) (mul_comm _ _))⟩
  curve r := by
    have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ ↦ -r * u) (-r) u := fun u ↦ by simpa using (hasDerivAt_id u).const_mul (-r)
    refine ⟨fun u ↦ (-r * u, -r * u), fun _ ↦ (-r, -r), by fun_prop, fun u ↦ (hd u).prodMk (hd u), fun _ ↦ trivial, fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩, fun u σ ↦ ?_⟩
    obtain ⟨q, hq⟩ := hbij.2 (-r * u - σ)
    exact ⟨q, Prod.ext rfl (by change σ + j q = -r * u; rw [hq]; ring)⟩

end Line

/-- The coordinate of `ℝ¹`. -/
def coord₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0

theorem coord₁_bijective : Bijective coord₁ := by
  refine ⟨fun x y h ↦ ?_, fun r ↦ ⟨EuclideanSpace.single 0 r, by simp [coord₁]⟩⟩
  ext i; rw [Subsingleton.elim i 0]; exact h

theorem inner_eq_coord₁ (x y : EuclideanSpace ℝ (Fin 1)) : inner ℝ x y = coord₁ x * coord₁ y := by
  simp [coord₁, PiLp.inner_apply, mul_comm]

/-- `ℝ¹` with its flat metric. -/
theorem isNullModel_flat : IsNullModel (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 1))) (E := ℝ × ℝ) ⊤ Prod.fst (fun _ ↦ ContinuousLinearMap.fst ℝ ℝ ℝ) (fun _ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ)
    (fun T σ q ↦ (T, σ + coord₁ q)) (fun q ↦ diffAt ℝ (EuclideanSpace ℝ (Fin 1)) coord₁ q) := by
  refine isNullModel_line coord₁.contDiff.contMDiff coord₁_bijective fun q b b' ↦ ?_
  have h1 : diffAt ℝ (EuclideanSpace ℝ (Fin 1)) coord₁ q = coord₁ := mfderiv_eq_fderiv.trans coord₁.fderiv
  rw [h1]; exact inner_eq_coord₁ b b'

/-- `ℍ¹`: the coordinate is `arsinh x`. -/
theorem isNullModel_hyp : IsNullModel (hypMetric (EuclideanSpace ℝ (Fin 1))) (E := ℝ × ℝ) ⊤ Prod.fst (fun _ ↦ ContinuousLinearMap.fst ℝ ℝ ℝ) (fun _ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ)
    (fun T σ q ↦ (T, σ + Real.arsinh (coord₁ q))) (fun q ↦ diffAt ℝ (EuclideanSpace ℝ (Fin 1)) (fun q ↦ Real.arsinh (coord₁ q)) q) := by
  refine isNullModel_line (Real.contDiff_arsinh.comp coord₁.contDiff).contMDiff ⟨Real.arsinh_injective.comp coord₁_bijective.1, Real.arsinh_surjective.comp coord₁_bijective.2⟩ fun q b b' ↦ ?_
  have h1 : diffAt ℝ (EuclideanSpace ℝ (Fin 1)) (fun q ↦ Real.arsinh (coord₁ q)) q = (√(1 + coord₁ q ^ 2))⁻¹ • coord₁ :=
    mfderiv_eq_fderiv.trans ((Real.hasDerivAt_arsinh (coord₁ q)).comp_hasFDerivAt q coord₁.hasFDerivAt).fderiv
  have h2 : ‖q‖ ^ 2 = coord₁ q ^ 2 := by rw [← real_inner_self_eq_norm_sq, inner_eq_coord₁, sq]
  have h3 : 0 < 1 + coord₁ q ^ 2 := by positivity
  have h4 := Real.sq_sqrt h3.le
  have h5 := (Real.sqrt_pos.2 h3).ne'
  rw [h1, hypMetric_formAt, hypForm_apply, inner_eq_coord₁, inner_eq_coord₁, inner_eq_coord₁, h2]
  simp only [smul_apply, smul_eq_mul]
  rw [show (√(1 + coord₁ q ^ 2))⁻¹ * coord₁ b * ((√(1 + coord₁ q ^ 2))⁻¹ * coord₁ b') = coord₁ b * coord₁ b' / √(1 + coord₁ q ^ 2) ^ 2 by field_simp, h4]
  field_simp
  ring

/-! ### The circle -/

section Circle

/-- The plane of the unit circle. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin (1 + 1))

/-- The rotation by a quarter turn. -/
def quarter : Plane →L[ℝ] Plane := LinearMap.toContinuousLinearMap
  { toFun := fun x ↦ !₂[-x 1, x 0]
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
    map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }

theorem quarter_apply (x : Plane) : quarter x = !₂[-x 1, x 0] := rfl

theorem inner_plane (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem inner_quarter (x y : Plane) : inner ℝ (quarter x) y = x 0 * y 1 - x 1 * y 0 := by
  rw [inner_plane, quarter_apply]; simp; ring

/-- `⟨x, x⟩ ⟨v, w⟩ = ⟨x, v⟩ ⟨x, w⟩ + ⟨Jx, v⟩ ⟨Jx, w⟩`. -/
theorem inner_mul_inner_plane (x v w : Plane) : inner ℝ x x * inner ℝ v w = inner ℝ x v * inner ℝ x w + inner ℝ (quarter x) v * inner ℝ (quarter x) w := by
  rw [inner_quarter, inner_quarter]; simp only [inner_plane]; ring

/-- The rotation by the angle `σ`. -/
def rot (σ : ℝ) (x : Plane) : Plane := Real.cos σ • x + Real.sin σ • quarter x

theorem inner_rot (σ : ℝ) (x y : Plane) : inner ℝ (rot σ x) (rot σ y) = inner ℝ x y := by
  simp only [rot, inner_plane, quarter_apply]
  simp
  linear_combination (x 0 * y 0 + x 1 * y 1) * Real.sin_sq_add_cos_sq σ

theorem inner_quarter_rot (σ : ℝ) (x y : Plane) : inner ℝ (quarter (rot σ x)) (rot σ y) = inner ℝ (quarter x) y := by
  rw [inner_quarter, inner_quarter]
  simp only [rot, quarter_apply]
  simp
  linear_combination (x 0 * y 1 - x 1 * y 0) * Real.sin_sq_add_cos_sq σ

theorem rot_add (σ σ' : ℝ) (x : Plane) : rot σ (rot σ' x) = rot (σ + σ') x := by
  simp only [rot, quarter_apply, Real.cos_add, Real.sin_add]
  ext i; fin_cases i <;> simp <;> ring

theorem norm_rot (σ : ℝ) (x : Plane) : ‖rot σ x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_rot, real_inner_self_eq_norm_sq]

theorem rot_zero (x : Plane) : rot 0 x = x := by simp [rot]

/-- `d log |X|`. -/
def dRadius (X : Plane) : Plane →L[ℝ] ℝ := (‖X‖ ^ 2)⁻¹ • innerSL ℝ X

/-- `d` of the angle of `X`. -/
def dAngle (X : Plane) : Plane →L[ℝ] ℝ := (‖X‖ ^ 2)⁻¹ • innerSL ℝ (quarter X)

/-- The map `(T, σ, x) ↦ e^T R_σ x`. -/
def spiral (p : ℝ × ℝ × Plane) : Plane := Real.exp p.1 • rot p.2.1 p.2.2

theorem contDiff_spiral {n : ℕ∞ω} : ContDiff ℝ n spiral := by
  have h1 : ContDiff ℝ n fun p : ℝ × ℝ × Plane ↦ p.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ n fun p : ℝ × ℝ × Plane ↦ p.2.2 := contDiff_snd.comp contDiff_snd
  exact (Real.contDiff_exp.comp contDiff_fst).smul (((Real.contDiff_cos.comp h1).smul h2).add ((Real.contDiff_sin.comp h1).smul (quarter.contDiff.comp h2)))

theorem norm_spiral {T σ : ℝ} {x : Plane} (hx : ‖x‖ = 1) : ‖spiral (T, σ, x)‖ = Real.exp T := by
  rw [spiral, norm_smul, norm_rot, hx, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Its derivative, read by `d log |X|` and by `d` of the angle, at a point with `|x| = 1`, in a direction tangent to the circle. -/
theorem spiral_deriv {T σ T' σ' : ℝ} {x x' : Plane} (hx : ‖x‖ = 1) (hx' : inner ℝ x x' = 0) : dRadius (spiral (T, σ, x)) (fderiv ℝ spiral (T, σ, x) (T', σ', x')) = T' ∧
    dAngle (spiral (T, σ, x)) (fderiv ℝ spiral (T, σ, x) (T', σ', x')) = σ' + inner ℝ (quarter x) x' := by
  have hc : HasDerivAt (fun s : ℝ ↦ spiral (T + s * T', σ + s * σ', x + s • x')) (Real.exp T • (T' • rot σ x + σ' • quarter (rot σ x) + rot σ x')) 0 := by
    have e1 : HasDerivAt (fun s : ℝ ↦ T + s * T') T' 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const T').const_add T
    have e2 : HasDerivAt (fun s : ℝ ↦ σ + s * σ') σ' 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const σ').const_add σ
    have e3 : HasDerivAt (fun s : ℝ ↦ x + s • x') x' 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x').const_add x
    have e4 := (quarter.hasFDerivAt (x := x + (0 : ℝ) • x')).comp_hasDerivAt (0 : ℝ) e3
    have h1 := e1.exp.fun_smul ((e2.cos.fun_smul e3).add (e2.sin.fun_smul e4))
    refine h1.congr_deriv ?_
    simp only [zero_mul, zero_smul, add_zero, rot, comp_apply]
    ext i; fin_cases i <;> simp [quarter_apply] <;> ring
  have hd : fderiv ℝ spiral (T, σ, x) (T', σ', x') = Real.exp T • (T' • rot σ x + σ' • quarter (rot σ x) + rot σ x') := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (T + s * T', σ + s * σ', x + s • x')) (T', σ', x') 0 := by
      refine HasDerivAt.prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const T').const_add T) (HasDerivAt.prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const σ').const_add σ)
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x').const_add x))
    have h2 : HasFDerivAt spiral (fderiv ℝ spiral (T, σ, x)) (T + 0 * T', σ + 0 * σ', x + (0 : ℝ) • x') := by
      simp only [zero_mul, zero_smul, add_zero]; exact ((contDiff_spiral (n := 1)).differentiable one_ne_zero _).hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt (l := spiral) (f := fun s : ℝ ↦ (T + s * T', σ + s * σ', x + s • x')) (0 : ℝ) h2 h1).unique hc
  have hx2 : inner ℝ (rot σ x) (rot σ x) = (1 : ℝ) := by rw [inner_rot, real_inner_self_eq_norm_sq, hx, one_pow]
  have hq0 : ∀ y : Plane, inner ℝ (quarter y) y = (0 : ℝ) := fun y ↦ by rw [inner_quarter]; ring
  have hq1 : ∀ y : Plane, inner ℝ y (quarter y) = (0 : ℝ) := fun y ↦ by rw [real_inner_comm, hq0]
  have hqq : ∀ y : Plane, inner ℝ (quarter y) (quarter y) = inner ℝ y y := fun y ↦ by rw [inner_quarter, inner_plane, quarter_apply]; simp
  have he := (Real.exp_pos T).ne'
  rw [hd, dRadius, dAngle, norm_spiral hx]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, spiral, map_smul, inner_smul_right, inner_add_right, hx2, hq0, hq1, hqq, inner_rot, hx', inner_quarter_rot]
  constructor <;> field_simp <;> ring

attribute [local instance] fact_finrank_succ

/-- **The circle**: the coordinates are `T = log |X|` and the angle, on the punctured plane. -/
theorem isNullModel_circle : IsNullModel (roundMetric Plane 1) (E := Plane) ⟨{0}ᶜ, isOpen_compl_singleton⟩ (fun X ↦ Real.log ‖X‖) dRadius dAngle (fun T σ (q : Metric.sphere (0 : Plane) 1) ↦ spiral (T, σ, q))
    (fun q ↦ (innerSL ℝ (quarter (q : Plane))).comp (diffAt Plane (EuclideanSpace ℝ (Fin 1)) (Subtype.val : Metric.sphere (0 : Plane) 1 → Plane) q)) where
  continuousOn_P := continuous_norm.continuousOn.log fun X hX ↦ norm_ne_zero_iff.2 hX
  continuousOn_μ := ((continuous_norm.pow 2).continuousOn.inv₀ fun X hX ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 hX)).smul (innerSL ℝ).continuous.continuousOn
  continuousOn_ν := ((continuous_norm.pow 2).continuousOn.inv₀ fun X hX ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 hX)).smul ((innerSL ℝ).continuous.comp quarter.continuous).continuousOn
  inj X hX v h1 h2 := by
    have h3 : (‖X‖ ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hX))
    have h4 := (mul_eq_zero.1 h1).resolve_left h3
    have h5 := (mul_eq_zero.1 h2).resolve_left h3
    have h6 := inner_mul_inner_plane X v v
    rw [show inner ℝ X v = (0 : ℝ) from h4, show inner ℝ (quarter X) v = (0 : ℝ) from h5, zero_mul, add_zero] at h6
    exact inner_self_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left (inner_self_ne_zero.2 hX))
  surj X hX x y := by
    have h3 : ‖X‖ ≠ 0 := norm_ne_zero_iff.2 hX
    have hq0 : inner ℝ (quarter X) X = (0 : ℝ) := by rw [inner_quarter]; ring
    have hqq : inner ℝ (quarter X) (quarter X) = (inner ℝ X X : ℝ) := by rw [inner_quarter, inner_plane, quarter_apply]; simp
    refine ⟨x • X + y • quarter X, ?_, ?_⟩
    · simp only [dRadius, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_add_right, inner_smul_right, real_inner_comm (quarter X) X, hq0, real_inner_self_eq_norm_sq]
      field_simp; ring
    · simp only [dAngle, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_add_right, inner_smul_right, hq0, hqq, real_inner_self_eq_norm_sq]
      field_simp; ring
  mem T σ q := norm_ne_zero_iff.1 (by rw [norm_spiral (norm_eq_of_mem_sphere q)]; exact (Real.exp_pos T).ne')
  P_Ψ T σ q := by rw [norm_spiral (norm_eq_of_mem_sphere q), Real.log_exp]
  injective T σ q q' he := by
    have h1 := congrArg (rot (-σ)) (smul_right_injective Plane (Real.exp_pos T).ne' he)
    simp only [rot_add, neg_add_cancel, rot_zero] at h1
    exact Subtype.ext h1
  metric q b b' := by
    have h1 := inner_mul_inner_plane (q : Plane) (diffAt Plane (EuclideanSpace ℝ (Fin 1)) (Subtype.val : Metric.sphere (0 : Plane) 1 → Plane) q b) (diffAt Plane (EuclideanSpace ℝ (Fin 1)) (Subtype.val : Metric.sphere (0 : Plane) 1 → Plane) q b')
    rw [inner_diffAt_sphere (n := 1), zero_mul, zero_add, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, one_mul] at h1
    rw [roundMetric_inner, h1]; rfl
  contMDiff T σ hT hσ := by
    have k : ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f posLine → ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) ∞ fun z : posLine × Metric.sphere (0 : Plane) 1 ↦ f z.1 := fun f hf z ↦
      ((contMDiffAt_subtype_iff (U := posLine)).2 ((hf.contDiffAt (posLine.isOpen.mem_nhds z.1.2)).contMDiffAt)).comp z (contMDiff_fst (E := ℝ) (E' := EuclideanSpace ℝ (Fin 1)) z)
    have h2 : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, Plane) ∞ fun z : posLine × Metric.sphere (0 : Plane) 1 ↦ (z.2 : Plane) := contMDiff_coe_sphere.comp contMDiff_snd
    exact contDiff_spiral.contMDiff.comp ((k T hT).prodMk_space ((k σ hσ).prodMk_space h2))
  deriv T σ T' σ' z v hT hσ := by
    have h0 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : posLine → ℝ) z.1 _ := ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := 1) (U := posLine)).mdifferentiable one_ne_zero z.1).hasMFDerivAt
    have hs : HasMFDerivAt (𝓡 1) 𝓘(ℝ, Plane) (Subtype.val : Metric.sphere (0 : Plane) 1 → Plane) z.2 (diffAt Plane (EuclideanSpace ℝ (Fin 1)) (Subtype.val : Metric.sphere (0 : Plane) 1 → Plane) z.2) :=
      ((contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero z.2).hasMFDerivAt
    have k1 := h0.comp z (hasMFDerivAt_fst (E := ℝ) (E' := EuclideanSpace ℝ (Fin 1)) z)
    have h1 := hasMFDerivAt_prodMk_space (hT.hasFDerivAt.hasMFDerivAt.comp z k1) (hasMFDerivAt_prodMk_space (hσ.hasFDerivAt.hasMFDerivAt.comp z k1) (hs.comp z (hasMFDerivAt_snd (E := ℝ) (E' := EuclideanSpace ℝ (Fin 1)) z)))
    have h2 : HasFDerivAt spiral (fderiv ℝ spiral (T z.1, σ z.1, (z.2 : Plane))) (T z.1, σ z.1, (z.2 : Plane)) := ((contDiff_spiral (n := 1)).differentiable one_ne_zero _).hasFDerivAt
    have h3 := (HasMFDerivAt.comp z h2.hasMFDerivAt h1).mfderiv
    have h4 : (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, Plane) (fun z : posLine × Metric.sphere (0 : Plane) 1 ↦ spiral (T z.1, σ z.1, (z.2 : Plane))) z v : Plane) =
        fderiv ℝ spiral (T z.1, σ z.1, (z.2 : Plane)) (v.1 * T', v.1 * σ', diffAt Plane (EuclideanSpace ℝ (Fin 1)) (Subtype.val : Metric.sphere (0 : Plane) 1 → Plane) z.2 v.2) := by
      refine (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] Plane ↦ L v) h3).trans ?_
      have key : ∀ s : ℝ, s = v.1 → ∀ y : Plane, fderiv ℝ spiral (T z.1, σ z.1, (z.2 : Plane)) (s * T', s * σ', y) = fderiv ℝ spiral (T z.1, σ z.1, (z.2 : Plane)) (v.1 * T', v.1 * σ', y) := by rintro _ rfl _; rfl
      exact key _ (mfderiv_opens_val posLine z.1 v.1) _
    obtain ⟨h5, h6⟩ := spiral_deriv (T := T z.1) (σ := σ z.1) (T' := v.1 * T') (σ' := v.1 * σ') (norm_eq_of_mem_sphere z.2) (inner_diffAt_sphere (n := 1) z.2 v.2)
    exact ⟨((congrArg (dRadius _) h4).trans h5).trans (mul_comm _ _), ((congrArg (dAngle _) h4).trans h6).trans (by rw [mul_comm]; rfl)⟩
  curve r := by
    have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ ↦ -r * u) (-r) u := fun u ↦ by simpa using (hasDerivAt_id u).const_mul (-r)
    obtain ⟨q₀⟩ : Nonempty (Metric.sphere (0 : Plane) 1) := (NormedSpace.sphere_nonempty (E := Plane) (x := 0) (r := 1)).2 zero_le_one |>.to_subtype
    have hq := norm_eq_of_mem_sphere q₀
    have hdiff := fun p ↦ ((contDiff_spiral (n := 1)).differentiable one_ne_zero p).hasFDerivAt
    refine ⟨fun u ↦ spiral (-r * u, -r * u, q₀), fun u ↦ fderiv ℝ spiral (-r * u, -r * u, (q₀ : Plane)) (-r, -r, 0), contDiff_spiral.comp (by fun_prop), fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u σ ↦ ?_⟩
    · exact (hdiff _).comp_hasDerivAt u ((hd u).prodMk ((hd u).prodMk (hasDerivAt_const u (q₀ : Plane))))
    · exact norm_ne_zero_iff.1 (by rw [norm_spiral hq]; exact (Real.exp_pos _).ne')
    · change Real.log ‖spiral _‖ = _
      rw [norm_spiral hq, Real.log_exp]
    · have := spiral_deriv (T := -r * u) (σ := -r * u) (T' := -r) (σ' := -r) hq (inner_zero_right (q₀ : Plane))
      rwa [inner_zero_right, add_zero] at this
    · refine ⟨⟨rot (-r * u - σ) q₀, by rw [mem_sphere_zero_iff_norm, norm_rot, hq]⟩, ?_⟩
      change Real.exp _ • rot σ (rot (-r * u - σ) q₀) = Real.exp _ • rot (-r * u) q₀
      rw [rot_add, add_sub_cancel]

end Circle

end WarpedProduct

end Lorentz
