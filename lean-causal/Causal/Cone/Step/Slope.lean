import Causal.Cone.Timelike
import Causal.Cone.Enlarge.Local
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Functions that do not decrease along a cone field

Target `T-cone-step-function`, the calculus. No label of ETT is certified. Source of the notion: Bernard–Suhr,
arXiv 1512.08410, § 1, Definition 1.4, « Lyapounov functions »: `df ≥ 0` on `C`, and `df > 0` on `C(x)` at each `x` where `df ≠ 0`. The second half
is not in `NondecAt`.

`f : M → ℝ` on a `C¹` manifold, `C` a closed cone field.

* `dAt f p`: the derivative of `f` on the tangent vector `p`, a real number; its calculus: `dAt_congr`, `dAt_add`,
  `dAt_mul_left`, `dAt_comp`, `dAt_neg`, and `dAt_chartVec`, its reading in a chart.
* `NondecAt C f x`: `df(v) ≥ 0` for `v ∈ C(x)`; `IncAt C f x`: `df(v) > 0` for `v ∈ C(x)`.
* **`isOpen_setOf_incAt`**: `f` is `C¹`, `E` of finite dimension; the points where `df > 0` on the cone are an open set.
* **`exists_mul_of_incAt_compact`**: `df > 0` on the cones over a compact `L`; for `a` large `a df(v) ≥ |dρ(v)|` for `v ∈ C` over `L`,
  `ρ` any `C¹` function.
* **`le_of_coneLe`**: `f` is `C¹` with `df ≥ 0` on `C` at the points of `U`; then `x ≤_U y` gives `f x ≤ f y`.
* `nondecAt_reverse_iff`, `incAt_reverse_iff`: time reversal.

## SCOPE (disclosed)

* `IncAt C f x` is void when `C(x)` is empty, and impossible when `C(x)` is the full cone (`0 ∈ C(x)`).
* No Lorentzian metric.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-! ### The derivative on a tangent vector -/

/-- The derivative of `f` on the tangent vector `p`. -/
def dAt (f : M → ℝ) (p : TangentBundle 𝓘(ℝ, E) M) : ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p.1 p.2

section Calculus

variable {f g : M → ℝ} {x : M} {v : TangentSpace 𝓘(ℝ, E) x}

theorem dAt_congr (h : f =ᶠ[𝓝 x] g) : dAt (E := E) f ⟨x, v⟩ = dAt g ⟨x, v⟩ :=
  congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h.mfderiv_eq

theorem dAt_const (c : ℝ) : dAt (E := E) (fun _ : M ↦ c) ⟨x, v⟩ = 0 := by
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun _ : M ↦ c) x : E →L[ℝ] ℝ) v = 0
  rw [mfderiv_const]; rfl

/-- The chain rule. -/
theorem dAt_comp {φ : ℝ → ℝ} (hφ : DifferentiableAt ℝ φ (f x)) (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) :
    dAt (E := E) (fun z ↦ φ (f z)) ⟨x, v⟩ = deriv φ (f x) * dAt f ⟨x, v⟩ := by
  have h := mfderiv_comp x hφ.mdifferentiableAt hf
  rw [mfderiv_eq_fderiv] at h
  have h1 : dAt (E := E) (fun z ↦ φ (f z)) ⟨x, v⟩ = fderiv ℝ φ (f x) (dAt f ⟨x, v⟩) :=
    congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h
  rw [h1, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

theorem dAt_add (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x) :
    dAt (E := E) (fun z ↦ f z + g z) ⟨x, v⟩ = dAt f ⟨x, v⟩ + dAt g ⟨x, v⟩ :=
  congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (mfderiv_add hf hg)

theorem dAt_mul_left (c : ℝ) (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) :
    dAt (E := E) (fun z ↦ c * f z) ⟨x, v⟩ = c * dAt f ⟨x, v⟩ := by
  rw [dAt_comp (φ := fun t ↦ c * t) (by fun_prop) hf]
  congr 1
  simp

theorem dAt_neg (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) :
    dAt (E := E) (fun z ↦ -f z) ⟨x, v⟩ = -dAt f ⟨x, v⟩ := by
  have := dAt_mul_left (v := v) (-1) hf
  simpa using this

theorem dAt_neg_vec : dAt f ⟨x, -v⟩ = -dAt f ⟨x, v⟩ :=
  map_neg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x : E →L[ℝ] ℝ) v

theorem dAt_sum {ι : Type*} (s : Finset ι) {F : ι → M → ℝ}
    (hF : ∀ i ∈ s, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (F i) x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z ↦ ∑ i ∈ s, F i z) x ∧
      dAt (E := E) (fun z ↦ ∑ i ∈ s, F i z) ⟨x, v⟩ = ∑ i ∈ s, dAt (F i) ⟨x, v⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨mdifferentiableAt_const, dAt_const (E := E) (x := x) (v := v) 0⟩
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    have h3 := hF i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert hi]
    exact ⟨h3.add h1, by rw [dAt_add h3 h1, h2]⟩

end Calculus

/-! ### In a chart -/

section Chart

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- Every tangent vector at a point of the source is read in the chart at `y`. -/
theorem exists_chartVec_eq_of_mem {y z : M} (hz : z ∈ (chartAt E y).source) (v : TangentSpace 𝓘(ℝ, E) z) :
    ∃ w : E, chartVec y (chartAt E y z, w) = (⟨z, v⟩ : TangentBundle 𝓘(ℝ, E) M) :=
  ⟨_, chartVec_chartCoord (p := ⟨z, v⟩) hz⟩

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem chartVec_zero (y : M) (q : E) : (chartVec y (q, (0 : E)) : TangentBundle 𝓘(ℝ, E) M) =
    ⟨(chartAt E y).symm q, 0⟩ :=
  TotalSpace.ext rfl (heq_of_eq (map_zero (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y).symm q : E →L[ℝ] E)))

/-- **The derivative is read in a chart.** -/
theorem dAt_chartVec {f : M → ℝ} {y : M} {q w : E} (hq : q ∈ (chartAt E y).target)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f ((chartAt E y).symm q)) :
    dAt f (chartVec y (q, w)) = fderiv ℝ (f ∘ (chartAt E y).symm) q w := by
  have h := mfderiv_comp q hf ((contMDiffAt_chart_symm (M := M) hq).mdifferentiableAt one_ne_zero)
  rw [mfderiv_eq_fderiv] at h
  exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L w) h).symm

end Chart

/-! ### Functions and cones -/

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- `df(v) ≥ 0` for every `v` of the cone at `x`. -/
def NondecAt (C : ClosedConeField E M) (f : M → ℝ) (x : M) : Prop := ∀ v ∈ coneAt C.carrier x, 0 ≤ dAt f ⟨x, v⟩

/-- `df(v) > 0` for every `v` of the cone at `x`. -/
def IncAt (C : ClosedConeField E M) (f : M → ℝ) (x : M) : Prop := ∀ v ∈ coneAt C.carrier x, 0 < dAt f ⟨x, v⟩

section Lemmas

variable {C : ClosedConeField E M} {f g : M → ℝ} {x : M}

theorem IncAt.nondecAt (h : IncAt C f x) : NondecAt C f x := fun v hv ↦ (h v hv).le

theorem nondecAt_const (c : ℝ) : NondecAt C (fun _ ↦ c) x := fun _ _ ↦ (dAt_const (E := E) c).ge

theorem NondecAt.congr (h : NondecAt C f x) (he : g =ᶠ[𝓝 x] f) : NondecAt C g x := fun v hv ↦ by
  rw [dAt_congr he]; exact h v hv

theorem IncAt.congr (h : IncAt C f x) (he : g =ᶠ[𝓝 x] f) : IncAt C g x := fun v hv ↦ by
  rw [dAt_congr he]; exact h v hv

theorem NondecAt.add (h : NondecAt C f x) (h' : NondecAt C g x) (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x) : NondecAt C (fun z ↦ f z + g z) x := fun v hv ↦ by
  rw [dAt_add hf hg]; exact add_nonneg (h v hv) (h' v hv)

theorem IncAt.add_nondecAt (h : IncAt C f x) (h' : NondecAt C g x) (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x) : IncAt C (fun z ↦ f z + g z) x := fun v hv ↦ by
  rw [dAt_add hf hg]; exact add_pos_of_pos_of_nonneg (h v hv) (h' v hv)

theorem NondecAt.add_incAt (h : NondecAt C f x) (h' : IncAt C g x) (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x) : IncAt C (fun z ↦ f z + g z) x := fun v hv ↦ by
  rw [dAt_add hf hg]; exact add_pos_of_nonneg_of_pos (h v hv) (h' v hv)

theorem NondecAt.const_mul (h : NondecAt C f x) {c : ℝ} (hc : 0 ≤ c)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) : NondecAt C (fun z ↦ c * f z) x := fun v hv ↦ by
  rw [dAt_mul_left c hf]; exact mul_nonneg hc (h v hv)

theorem IncAt.const_mul (h : IncAt C f x) {c : ℝ} (hc : 0 < c)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) : IncAt C (fun z ↦ c * f z) x := fun v hv ↦ by
  rw [dAt_mul_left c hf]; exact mul_pos hc (h v hv)

theorem NondecAt.comp (h : NondecAt C f x) {φ : ℝ → ℝ} (hφ : DifferentiableAt ℝ φ (f x)) (h0 : 0 ≤ deriv φ (f x))
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) : NondecAt C (fun z ↦ φ (f z)) x := fun v hv ↦ by
  rw [dAt_comp hφ hf]; exact mul_nonneg h0 (h v hv)

theorem IncAt.comp (h : IncAt C f x) {φ : ℝ → ℝ} (hφ : DifferentiableAt ℝ φ (f x)) (h0 : 0 < deriv φ (f x))
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) : IncAt C (fun z ↦ φ (f z)) x := fun v hv ↦ by
  rw [dAt_comp hφ hf]; exact mul_pos h0 (h v hv)

theorem mem_reverse_iff {v : TangentSpace 𝓘(ℝ, E) x} :
    v ∈ coneAt C.reverse.carrier x ↔ -v ∈ coneAt C.carrier x := Iff.rfl

/-- Time reversal: `-f` does not decrease along `C` when `f` does not along the reversed cones. -/
theorem nondecAt_reverse_iff (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) :
    NondecAt C.reverse f x ↔ NondecAt C (fun z ↦ -f z) x := by
  constructor
  · intro h v hv
    have h1 := h (-v) (by rw [mem_reverse_iff, neg_neg]; exact hv)
    rw [dAt_neg hf]
    rwa [dAt_neg_vec] at h1
  · intro h v hv
    have h1 := h (-v) hv
    rwa [dAt_neg hf, dAt_neg_vec, neg_neg] at h1

theorem incAt_reverse_iff (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) :
    IncAt C.reverse f x ↔ IncAt C (fun z ↦ -f z) x := by
  constructor
  · intro h v hv
    have h1 := h (-v) (by rw [mem_reverse_iff, neg_neg]; exact hv)
    rw [dAt_neg hf]
    rwa [dAt_neg_vec] at h1
  · intro h v hv
    have h1 := h (-v) hv
    rwa [dAt_neg hf, dAt_neg_vec, neg_neg] at h1

end Lemmas

/-! ### Positivity is an open condition -/

/-- **Positivity on the cones persists.** `G q` is a linear form, continuous in `q` at `q₀`, positive on the cone of
`C` at `q₀` read in the chart at `y`; it is positive on the cones at the near points. -/
theorem ClosedConeField.eventually_pos [FiniteDimensional ℝ E] (C : ClosedConeField E M) {y : M} {q₀ : E}
    (hq₀ : q₀ ∈ (chartAt E y).target) {G : E → E →L[ℝ] ℝ} (hG : ContinuousAt G q₀)
    (hpos : ∀ w ∈ C.inChart y q₀, 0 < G q₀ w) :
    ∀ᶠ q in 𝓝 q₀, ∀ w ∈ C.inChart y q, 0 < G q w := by
  set e := chartAt E y with he
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Eventually.of_forall fun q ↦ by rw [Subsingleton.elim q q₀]; exact hpos
  have key : ∀ᶠ q in 𝓝 q₀, ∀ w ∈ Metric.sphere (0 : E) 1, chartVec y (q, w) ∈ C.withZero → 0 < G q w := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun w₀ hw₀ ↦ ?_
    have hw0 : w₀ ≠ 0 := fun h ↦ by simp [h] at hw₀
    by_cases h : 0 < G q₀ w₀
    · have hc : ContinuousAt (fun z : E × E ↦ G z.1 z.2) (q₀, w₀) :=
        (hG.comp (f := Prod.fst) (x := (q₀, w₀)) continuousAt_fst).clm_apply continuousAt_snd
      exact (hc.eventually (lt_mem_nhds h)).mono fun z hz _ ↦ hz
    · have hC : chartVec y (q₀, w₀) ∉ C.withZero := by
        rw [C.mem_withZero_iff_inChart hq₀]
        rintro (h' | h')
        exacts [h (hpos _ h'), hw0 h']
      have ht : e.target ×ˢ (univ : Set E) ∈ 𝓝 (q₀, w₀) := (e.open_target.prod isOpen_univ).mem_nhds ⟨hq₀, trivial⟩
      have := ((continuousOn_chartVec y).continuousAt ht).preimage_mem_nhds (C.isClosed.isOpen_compl.mem_nhds hC)
      filter_upwards [this] with z hz hz'
      exact absurd hz' hz
  filter_upwards [key, e.open_target.mem_nhds hq₀] with q h hq w hw
  have hne : ∀ w ∈ C.inChart y q, w ≠ 0 → 0 < G q w := fun w hw hw0 ↦ by
    have hnorm : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have h1 := h (‖w‖⁻¹ • w) (by simp [norm_smul, hnorm.ne']) ((C.mem_withZero_iff_inChart hq).2
      (Or.inl ((C.inChart_isCone y q).smul (inv_pos.2 hnorm) hw)))
    rw [map_smul, smul_eq_mul] at h1
    exact pos_of_mul_pos_right h1 (inv_pos.2 hnorm).le
  refine hne w hw fun hw0 ↦ ?_
  subst hw0
  rcases C.inChart_full_or_regular y q with hf | hr
  · obtain ⟨u, hu⟩ := exists_ne (0 : E)
    have h1 := hne u (hf ▸ trivial) hu
    have h2 := hne (-u) (hf ▸ trivial) (neg_ne_zero.2 hu)
    rw [map_neg] at h2
    linarith
  · exact hr.zero_notMem hw

/-- **The points where a `C¹` function increases along the cones are an open set**, in finite dimension. -/
theorem isOpen_setOf_incAt [FiniteDimensional ℝ E] (C : ClosedConeField E M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f) : IsOpen {x | IncAt C f x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  set e := chartAt E x with he
  have hxs : x ∈ e.source := mem_chart_source E x
  have hq : e x ∈ e.target := e.map_source hxs
  have hd : ∀ q, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (e.symm q) := fun q ↦ (hf _).mdifferentiableAt one_ne_zero
  have hG : ContinuousAt (fun q ↦ fderiv ℝ (f ∘ e.symm) q) (e x) := by
    have h1 : ContDiffAt ℝ 1 (f ∘ e.symm) (e x) :=
      contMDiffAt_iff_contDiffAt.1 ((hf _).comp _ (contMDiffAt_chart_symm (M := M) hq))
    exact h1.continuousAt_fderiv one_ne_zero
  have hpos : ∀ w ∈ C.inChart x (e x), 0 < fderiv ℝ (f ∘ e.symm) (e x) w := fun w hw ↦ by
    rw [← dAt_chartVec hq (hd _)]
    have : IncAt C f (e.symm (e x)) := by rw [e.left_inv hxs]; exact hx
    exact this _ hw
  have h := (e.continuousAt hxs).eventually (C.eventually_pos hq hG hpos)
  filter_upwards [h, e.open_source.mem_nhds hxs] with z hz hzs v hv
  obtain ⟨w, hw⟩ := exists_chartVec_eq_of_mem hzs v
  rw [← hw, dAt_chartVec (e.map_source hzs) (hd _)]
  exact hz w (show chartVec x (e z, w) ∈ C.carrier from hw ▸ hv)

/-- At one point: `df > 0` on `C(x)` gives `a df > |dρ|` on `C(x)` for `a` large. -/
theorem IncAt.exists_mul [FiniteDimensional ℝ E] {C : ClosedConeField E M} {f ρ : M → ℝ} {x : M} (h : IncAt C f x)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) (hρ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x) :
    ∃ a₀ > 0, ∀ v ∈ coneAt C.carrier x, |dAt ρ ⟨x, v⟩| < a₀ * dAt f ⟨x, v⟩ := by
  set e := chartAt E x with he
  have hxs : x ∈ e.source := mem_chart_source E x
  have hq : e x ∈ e.target := e.map_source hxs
  have hxx : e.symm (e x) = x := e.left_inv hxs
  obtain ⟨δ, hδ, hev⟩ := C.exists_norm_le_form (p := fderiv ℝ (f ∘ e.symm) (e x)) hq fun w hw ↦ by
    rw [← dAt_chartVec hq (by rwa [← he, hxx])]
    have h1 : IncAt C f (e.symm (e x)) := by rwa [hxx]
    exact h1 _ hw
  set G := fderiv ℝ (ρ ∘ e.symm) (e x) with hG
  refine ⟨(‖G‖ + 1) / δ, by positivity, fun v hv ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_chartVec_eq_of_mem hxs v
  have h2 := hev.self_of_nhds w (Or.inl (hw ▸ hv))
  have h3 := h v hv
  rw [← hw, dAt_chartVec hq (by rwa [← he, hxx])] at h3 ⊢
  rw [dAt_chartVec hq (by rwa [← he, hxx])]
  have h4 := G.le_opNorm w
  rw [Real.norm_eq_abs] at h4
  have h5 : ‖G‖ * ‖w‖ ≤ ‖G‖ * (fderiv ℝ (f ∘ e.symm) (e x) w / δ) :=
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hδ).2 (by linarith)) (norm_nonneg _)
  have h6 : 0 < fderiv ℝ (f ∘ e.symm) (e x) w / δ := div_pos h3 hδ
  calc _ ≤ ‖G‖ * (fderiv ℝ (f ∘ e.symm) (e x) w / δ) := h4.trans h5
    _ < (‖G‖ + 1) * (fderiv ℝ (f ∘ e.symm) (e x) w / δ) := by linarith
    _ = _ := by ring

/-- **On a compact set, a large multiple of a function that increases along the cones is steep for any `C¹` function `ρ`**:
`|dρ(v)| ≤ a df(v)` for `v ∈ C`, for every `a ≥ a₀`. -/
theorem exists_mul_of_incAt_compact [FiniteDimensional ℝ E] (C : ClosedConeField E M) {f ρ : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f) (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ) {L : Set M} (hL : IsCompact L)
    (h : ∀ x ∈ L, IncAt C f x) :
    ∃ a₀ > 0, ∀ a ≥ a₀, ∀ x ∈ L, ∀ v ∈ coneAt C.carrier x, |dAt ρ ⟨x, v⟩| ≤ a * dAt f ⟨x, v⟩ := by
  have hdf : ∀ z, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f z := fun z ↦ (hf z).mdifferentiableAt one_ne_zero
  have hdρ : ∀ z, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ z := fun z ↦ (hρ z).mdifferentiableAt one_ne_zero
  have key : ∃ a₀ > 0, ∀ a ≥ a₀, ∀ x ∈ L, x ∈ L → ∀ v ∈ coneAt C.carrier x, |dAt ρ ⟨x, v⟩| ≤ a * dAt f ⟨x, v⟩ := by
    refine hL.induction_on (p := fun s ↦ ∃ a₀ > 0, ∀ a ≥ a₀, ∀ x ∈ s, x ∈ L → ∀ v ∈ coneAt C.carrier x,
      |dAt ρ ⟨x, v⟩| ≤ a * dAt f ⟨x, v⟩) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨a₀, h0, h1⟩
      exact ⟨a₀, h0, fun a ha x hx ↦ h1 a ha x (hst hx)⟩
    · rintro s t ⟨a₀, h0, h1⟩ ⟨a₁, -, h1'⟩
      refine ⟨max a₀ a₁, lt_max_of_lt_left h0, fun a ha x hx ↦ ?_⟩
      rcases hx with hx | hx
      exacts [h1 a ((le_max_left _ _).trans ha) x hx, h1' a ((le_max_right _ _).trans ha) x hx]
    · intro x hx
      obtain ⟨a₀, h0, h1⟩ := (h x hx).exists_mul (hdf x) (hdρ x)
      have hca : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 fun z ↦ a₀ * f z := contMDiff_const.mul hf
      have hcn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 fun z ↦ (-1) * ρ z := contMDiff_const.mul hρ
      have e1 : ∀ z (v : TangentSpace 𝓘(ℝ, E) z), dAt (fun z ↦ a₀ * f z + ρ z) ⟨z, v⟩ =
          a₀ * dAt f ⟨z, v⟩ + dAt ρ ⟨z, v⟩ := fun z v ↦ by
        rw [dAt_add ((hca z).mdifferentiableAt one_ne_zero) (hdρ z), dAt_mul_left a₀ (hdf z)]
      have e2 : ∀ z (v : TangentSpace 𝓘(ℝ, E) z), dAt (fun z ↦ a₀ * f z + (-1) * ρ z) ⟨z, v⟩ =
          a₀ * dAt f ⟨z, v⟩ - dAt ρ ⟨z, v⟩ := fun z v ↦ by
        rw [dAt_add ((hca z).mdifferentiableAt one_ne_zero) ((hcn z).mdifferentiableAt one_ne_zero),
          dAt_mul_left a₀ (hdf z), dAt_mul_left (-1) (hdρ z)]
        ring
      have s1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 fun z ↦ a₀ * f z + ρ z := hca.add hρ
      have s2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 fun z ↦ a₀ * f z + (-1) * ρ z := hca.add hcn
      have o1 := (isOpen_setOf_incAt C s1).mem_nhds (show x ∈ _ from fun v hv ↦ by
        rw [e1]; linarith [neg_abs_le (dAt ρ ⟨x, v⟩), h1 v hv])
      have o2 := (isOpen_setOf_incAt C s2).mem_nhds (show x ∈ _ from fun v hv ↦ by
        rw [e2]; linarith [le_abs_self (dAt ρ ⟨x, v⟩), h1 v hv])
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem o1 o2), a₀, h0, fun a ha z hz hzL v hv ↦ ?_⟩
      have k1 := hz.1 v hv
      have k2 := hz.2 v hv
      rw [e1] at k1
      rw [e2] at k2
      have k3 : a₀ * dAt f ⟨z, v⟩ ≤ a * dAt f ⟨z, v⟩ := mul_le_mul_of_nonneg_right ha (h z hzL v hv).le
      exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨a₀, h0, h1⟩ := key
  exact ⟨a₀, h0, fun a ha x hx ↦ h1 a ha x hx hx⟩

/-! ### Along the curves -/

/-- **A `C¹` function with `df ≥ 0` on the cones over `U` does not decrease along `≤_U`.** -/
theorem le_of_coneLe {C : ClosedConeField E M} {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f) {U : Set M}
    (h : ∀ x ∈ U, NondecAt C f x) {x y : M} (hxy : ConeLe C.withZero U x y) : f x ≤ f y := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := hxy
  have : MonotoneOn (fun t ↦ f (γ t)) (Icc a b) := by
    refine monotoneOn_of_ae_deriv_nonneg (fun t ht ↦ (hγ.lip t ht).comp_vec (hf _)) (hγ.vel_mem.mono fun t h' ht ↦ ?_)
    obtain ⟨h1, h2⟩ := h' ht
    have h3 := vel_comp ((hf (γ t)).mdifferentiableAt one_ne_zero) h1
    have h4 : HasDerivAt (fun t ↦ f (γ t)) (deriv (fun t ↦ f (γ t)) t) t :=
      (mdifferentiableAt_iff_differentiableAt.1
        (((hf (γ t)).mdifferentiableAt one_ne_zero).comp t h1)).hasDerivAt
    have h5 : deriv (fun t ↦ f (γ t)) t = dAt f (vel E γ t) := by
      have h6 := (vel_eq_of_hasDerivAt h4).symm.trans h3
      exact eq_of_heq (TotalSpace.ext_iff.1 h6).2
    rw [h5]
    rcases h2 with h2 | h2
    · exact h _ (hγ.mem t (Ioo_subset_Icc_self ht)) _ h2
    · have h7 : dAt f (vel E γ t) = 0 := by
        change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ t) : E →L[ℝ] ℝ) (vel E γ t).2 = 0
        rw [show (vel E γ t).2 = 0 from h2]
        exact map_zero (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ t) : E →L[ℝ] ℝ)
      exact h7.ge
  exact this ⟨le_rfl, hγ.le⟩ ⟨hγ.le, le_rfl⟩ hγ.le

end Causal
