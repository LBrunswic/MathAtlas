import Lorentz.NoUGHD.Coil
import Lorentz.NoUGHDLine

/-!
# The equation of the straight line in every dimension, and its solutions

Programme target T-loc-quasilinear-no-ughd-flat (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.** A tool for
`Lorentz.NoUGHDFlat`; no statement of a paper.

`V ≃ ℂ × X` by `L`, `X` a real inner product space; `P : V → ℂ` and `Y : V → X` are the two components (`coilP`, `coilY` of `Lorentz.NoUGHD.Coil`). The equation is
`g^{μν}(u) ∂_μ ∂_ν u = F(u, du)`, with

* `flatLineG`: `g(u) = lineG(u) + |dy|²`, the product of the metric `Re (e^{-2iu} v w)` of the plane (`Lorentz.NoUGHDLine.Equation`) with the Euclidean metric of `X`; it does not depend on `du`;
* `flatLineF`: `F(u, du) = -8 du(e^{iu}, 0) du(i e^{iu}, 0)`, that is `lineF` of the restriction of `du` to the plane.

`formTrace_prod`: the trace of a form that has components in the plane only, for a product metric, is the trace in the plane. So `flatLineU δ = lineU δ ∘ P` is a solution
(`flatLineU_isSolution`). `flatLineG_not_subluminal`, `flatLineG_not_superluminal`: for any flat Lorentzian metric of `V`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u v

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type v} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  (L : V ≃L[ℝ] ℂ × X)

@[simp] theorem coilP_symm (c : ℂ) (y : X) : coilP L (L.symm (c, y)) = c := by rw [coilP_apply, L.apply_symm_apply]

@[simp] theorem coilY_symm (c : ℂ) (y : X) : coilY L (L.symm (c, y)) = y := by rw [coilY_apply, L.apply_symm_apply]

theorem coil_ext {v w : V} (h1 : coilP L v = coilP L w) (h2 : coilY L v = coilY L w) : v = w := L.injective (Prod.ext h1 h2)

/-! ### The equation -/

/-- **The metric**: `g(a) = Re (e^{-2ia} dz²) + |dy|²` on `V = ℂ × X`. It does not depend on `p`. -/
def flatLineG (a : ℝ) (_ : V →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ := pullForm (coilP L) (lineG a 0) + pullForm (coilY L) (innerForm X)

theorem flatLineG_apply (a : ℝ) (p : V →L[ℝ] ℝ) (v w : V) :
    flatLineG L a p v w = lineG a 0 (coilP L v) (coilP L w) + inner ℝ (coilY L v) (coilY L w) := rfl

theorem contDiff_flatLineG : ContDiff ℝ ∞ (fun q : ℝ × (V →L[ℝ] ℝ) ↦ flatLineG L q.1 q.2) := by
  have h1 : ContDiff ℝ ∞ fun a : ℝ ↦ lineG a 0 :=
    contDiff_spiralG_zero.comp (contDiff_id.add (contDiff_const (c := Real.pi / 2)))
  have h2 : ContDiff ℝ ∞ fun a : ℝ ↦ pullForm (coilP L) (lineG a 0) := (contDiff_pullForm (coilP L)).comp h1
  have h3 : ContDiff ℝ ∞ fun a : ℝ ↦ pullForm (coilP L) (lineG a 0) + pullForm (coilY L) (innerForm X) := h2.add contDiff_const
  exact h3.comp contDiff_fst

/-- `g` is Lorentz metric valued. -/
theorem flatLineG_isLorentzForm (a : ℝ) (p : V →L[ℝ] ℝ) : IsLorentzForm (flatLineG L a p) := by
  have hs := lineG_isLorentzForm a 0
  obtain ⟨t, h1, h2⟩ := hs.signature
  refine ⟨fun v w ↦ by rw [flatLineG_apply, flatLineG_apply, hs.symm, real_inner_comm], L.symm (t, 0), ?_, fun v hv hv0 ↦ ?_⟩
  · rw [flatLineG_apply, coilP_symm, coilY_symm, inner_zero_left, add_zero]; exact h1
  · rw [flatLineG_apply, coilP_symm, coilY_symm, inner_zero_left, add_zero] at hv
    rw [flatLineG_apply]
    by_cases h0 : coilP L v = 0
    · have h4 : coilY L v ≠ 0 := fun h ↦ hv0 (coil_ext L (by rw [h0, map_zero]) (by rw [h, map_zero]))
      rw [h0, map_zero, zero_add]
      exact real_inner_self_pos.2 h4
    · exact add_pos_of_pos_of_nonneg (h2 _ hv h0) real_inner_self_nonneg

/-- The restriction of `p` to the plane. -/
def planePart (p : V →L[ℝ] ℝ) : ℂ →L[ℝ] ℝ := p ∘L (L.symm : ℂ × X →L[ℝ] V) ∘L ContinuousLinearMap.inl ℝ ℂ X

@[simp] theorem planePart_apply (p : V →L[ℝ] ℝ) (z : ℂ) : planePart L p z = p (L.symm (z, 0)) := rfl

/-- The right side: `F(a, p) = -8 p(e, 0) p(ie, 0)`, `e = e^{ia}`. -/
def flatLineF (a : ℝ) (p : V →L[ℝ] ℝ) : ℝ := lineF a (planePart L p)

theorem flatLineF_apply (a : ℝ) (p : V →L[ℝ] ℝ) :
    flatLineF L a p = -8 * (p (L.symm (Complex.exp (a * Complex.I), 0)) * p (L.symm (Complex.exp (a * Complex.I) * Complex.I, 0))) := rfl

theorem contDiff_flatLineF : ContDiff ℝ ∞ (fun q : ℝ × (V →L[ℝ] ℝ) ↦ flatLineF L q.1 q.2) :=
  contDiff_lineF.comp (contDiff_fst.prodMk (contDiff_snd.clm_comp contDiff_const))

theorem flatLineF_zero (a : ℝ) : flatLineF L a 0 = 0 := by
  rw [flatLineF, show planePart L (0 : V →L[ℝ] ℝ) = 0 from rfl, lineF_zero]

/-- **The equation is subluminal for no flat Lorentzian metric `m`** (`ghd_02_19.tex:102`). -/
theorem flatLineG_not_subluminal {m : V →L[ℝ] V →L[ℝ] ℝ} (hm : IsLorentzForm m) :
    ∃ (a : ℝ) (p : V →L[ℝ] ℝ) (v : V), v ≠ 0 ∧ flatLineG L a p v v ≤ 0 ∧ 0 < m v v := by
  obtain ⟨t, -, hpos⟩ := hm.signature
  obtain ⟨z, hz0, hz⟩ := exists_ne_zero_apply_eq_zero (planePart L (m t))
  have hv0 : L.symm (z, 0) ≠ 0 := fun h ↦ hz0 (by have := congrArg (coilP L) h; rwa [coilP_symm, map_zero] at this)
  refine ⟨z.arg - Real.pi / 2, 0, L.symm (z, 0), hv0, ?_, hpos _ hz hv0⟩
  rw [flatLineG_apply, coilP_symm, coilY_symm, inner_zero_left, add_zero, lineG, sub_add_cancel, spiralG_arg]
  exact neg_nonpos.2 (sq_nonneg _)

/-- **The equation is superluminal for no flat Lorentzian metric `m`** (`:102`). -/
theorem flatLineG_not_superluminal {m : V →L[ℝ] V →L[ℝ] ℝ} (hm : IsLorentzForm m) :
    ∃ (a : ℝ) (p : V →L[ℝ] ℝ) (v : V), v ≠ 0 ∧ m v v ≤ 0 ∧ 0 < flatLineG L a p v v := by
  obtain ⟨t, ht, -⟩ := hm.signature
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht
  refine ⟨(coilP L t).arg - Real.pi / 2 - Real.pi / 2, 0, t, ht0, ht.le, ?_⟩
  rw [flatLineG_apply, lineG, sub_add_cancel, spiralG_arg_sub]
  by_cases h0 : coilP L t = 0
  · have h4 : coilY L t ≠ 0 := fun h ↦ ht0 (coil_ext L (by rw [h0, map_zero]) (by rw [h, map_zero]))
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (real_inner_self_pos.2 h4)
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 h0) 2) real_inner_self_nonneg

/-! ### The trace -/

/-- **The trace for `b + |dy|²` of a form with components in the plane only** is its trace for `b`. -/
theorem formTrace_prod [FiniteDimensional ℝ V] {b T : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hb : b.IsInvertible)
    (hB : (pullForm (coilP L) b + pullForm (coilY L) (innerForm X)).IsInvertible) :
    formTrace (pullForm (coilP L) b + pullForm (coilY L) (innerForm X)) (pullForm (coilP L) T) = formTrace b T := by
  set R := raise b T with hR
  have hr : ∀ v, raise (pullForm (coilP L) b + pullForm (coilY L) (innerForm X)) (pullForm (coilP L) T) v = L.symm (R (coilP L v), 0) := fun v ↦ by
    refine (eq_raise hB fun w ↦ ?_).symm
    change b (coilP L (L.symm (R (coilP L v), 0))) (coilP L w) + inner ℝ (coilY L (L.symm (R (coilP L v), 0))) (coilY L w) = T (coilP L v) (coilP L w)
    rw [coilP_symm, coilY_symm, inner_zero_left, add_zero, hR, raise_spec hb]
  have e1 : (raise (pullForm (coilP L) b + pullForm (coilY L) (innerForm X)) (pullForm (coilP L) T) : V →ₗ[ℝ] V) =
      ((L.symm : ℂ × X →ₗ[ℝ] V) ∘ₗ LinearMap.inl ℝ ℂ X) ∘ₗ ((R : ℂ →ₗ[ℝ] ℂ) ∘ₗ (coilP L : V →ₗ[ℝ] ℂ)) := by
    ext v; exact hr v
  haveI : FiniteDimensional ℝ (ℂ × X) := L.toLinearEquiv.finiteDimensional
  rw [formTrace, e1, LinearMap.trace_comp_comm', formTrace]
  congr 1
  refine LinearMap.ext fun x ↦ ?_
  change R (coilP L (L.symm (x, 0))) = R x
  rw [coilP_symm]

/-! ### The solution -/

/-- The region `lineBand δ` of the plane `(θ, s)` is connected. -/
theorem lineBand_isConnected {δ : ℝ} (h0 : 0 < δ) : IsConnected (lineBand δ : Set (ℝ × ℝ)) := by
  refine ⟨⟨(0, 0), zero_mem_lineBand h0 0⟩, isPreconnected_of_forall ((0, 0) : ℝ × ℝ) fun p hp ↦ ?_⟩
  refine ⟨(fun s : ℝ ↦ ((0, s) : ℝ × ℝ)) '' univ ∪ (fun t : ℝ ↦ ((t, p.2) : ℝ × ℝ)) '' uIcc 0 p.1, ?_, .inl ⟨0, trivial, rfl⟩,
    .inr ⟨p.1, right_mem_uIcc, rfl⟩, ?_⟩
  · rintro _ (⟨s, -, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact zero_mem_lineBand h0 s
    · have h := zero_mem_lineBand h0 p.2
      exact ⟨(lt_min h.1 hp.1).trans_le ht.1, ht.2.trans_lt (max_lt h.2 hp.2)⟩
  · exact IsPreconnected.union (0, p.2) ⟨p.2, trivial, rfl⟩ ⟨0, left_mem_uIcc, rfl⟩
      (isPreconnected_univ.image _ (by fun_prop)) (isPreconnected_uIcc.image _ (by fun_prop))

/-- **The function `u`**, `lineU` of the component in the plane. -/
def flatLineU (δ : ℝ) (v : V) : ℝ := lineU δ (coilP L v)

section Solution

variable {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi / 2)

/-- The domain: `lineDom × X`. -/
def flatLineDom : Opens V := ⟨coilP L ⁻¹' lineDom h0 h1, (lineDom h0 h1).isOpen.preimage (coilP L).continuous⟩

theorem mem_flatLineDom {v : V} : v ∈ flatLineDom L h0 h1 ↔ coilP L v ∈ lineDom h0 h1 := Iff.rfl

/-- **The domains are connected**, as the paper asks of a hyperbolic solution (`ghd_02_19.tex:100`). -/
theorem flatLineDom_isConnected : IsConnected (flatLineDom L h0 h1 : Set V) := by
  have h : IsConnected ((lineMap '' (lineBand δ : Set (ℝ × ℝ))) ×ˢ (univ : Set X)) :=
    ((lineBand_isConnected h0).image _ contDiff_lineMap.continuous.continuousOn).prod isConnected_univ
  have e : (flatLineDom L h0 h1 : Set V) = L.symm '' ((lineMap '' (lineBand δ : Set (ℝ × ℝ))) ×ˢ (univ : Set X)) := by
    ext v
    exact ⟨fun hv ↦ ⟨L v, ⟨hv, trivial⟩, L.symm_apply_apply v⟩, by rintro ⟨q, hq, rfl⟩; rw [SetLike.mem_coe, mem_flatLineDom, coilP_symm]; exact hq.1⟩
  rw [e]
  exact h.image _ L.symm.continuous.continuousOn

theorem flatLineU_contDiffOn : ContDiffOn ℝ ∞ (flatLineU L δ) (flatLineDom L h0 h1) :=
  (lineU_contDiffOn h0 h1).comp (coilP L).contDiff.contDiffOn fun _ hv ↦ hv

theorem hasFDerivAt_flatLineU {v : V} (hv : v ∈ flatLineDom L h0 h1) :
    HasFDerivAt (flatLineU L δ) (fderiv ℝ (lineU δ) (coilP L v) ∘L coilP L) v :=
  (hasFDerivAt_lineU h0 h1 hv).differentiableAt.hasFDerivAt.comp v (coilP L).hasFDerivAt

theorem fderiv_fderiv_flatLineU {v : V} (hv : v ∈ flatLineDom L h0 h1) :
    fderiv ℝ (fderiv ℝ (flatLineU L δ)) v = pullForm (coilP L) (fderiv ℝ (fderiv ℝ (lineU δ)) (coilP L v)) := by
  have e : fderiv ℝ (flatLineU L δ) =ᶠ[𝓝 v] fun v ↦ fderiv ℝ (lineU δ) (coilP L v) ∘L coilP L := by
    filter_upwards [(flatLineDom L h0 h1).isOpen.mem_nhds hv] with w hw using (hasFDerivAt_flatLineU L h0 h1 hw).fderiv
  have h2 : HasFDerivAt (fderiv ℝ (lineU δ)) (fderiv ℝ (fderiv ℝ (lineU δ)) (coilP L v)) (coilP L v) :=
    ((((lineU_contDiffOn h0 h1).contDiffAt ((lineDom h0 h1).isOpen.mem_nhds hv)).fderiv_right (m := 1) (by norm_cast)).differentiableAt
      one_ne_zero).hasFDerivAt
  have h3 := ((ContinuousLinearMap.compL ℝ V ℂ ℝ).flip (coilP L)).hasFDerivAt.comp v (h2.comp v (coilP L).hasFDerivAt)
  rw [e.fderiv_eq]
  exact h3.fderiv

variable [FiniteDimensional ℝ V]

/-- **`u` solves `g^{μν}(u) ∂_μ ∂_ν u = F(u, du)` on `lineDom × X`.** -/
theorem flatLineU_isSolution : IsSolution (flatLineG L) (flatLineF L) (flatLineDom L h0 h1) (flatLineU L δ) := by
  refine ⟨flatLineU_contDiffOn L h0 h1, fun _ _ ↦ flatLineG_isLorentzForm L _ _, fun v hv ↦ ?_⟩
  rw [fderiv_fderiv_flatLineU L h0 h1 hv]
  refine (formTrace_prod L (lineG_isLorentzForm _ _).isInvertible (flatLineG_isLorentzForm L (flatLineU L δ v) 0).isInvertible).trans ?_
  have h2 := lineU_equation h0 h1 hv
  have e : planePart L (fderiv ℝ (flatLineU L δ) v) = fderiv ℝ (lineU δ) (coilP L v) := by
    rw [(hasFDerivAt_flatLineU L h0 h1 hv).fderiv]
    refine ContinuousLinearMap.ext fun z ↦ ?_
    change fderiv ℝ (lineU δ) (coilP L v) (coilP L (L.symm (z, 0))) = _
    rw [coilP_symm]
  change _ = lineF (lineU δ (coilP L v)) (planePart L (fderiv ℝ (flatLineU L δ) v))
  rw [e]
  exact h2

/-- `g(u)` on the domain. -/
theorem flatLine_isHyperbolicOn : IsHyperbolicOn (flatLineG L) (flatLineU L δ) (flatLineDom L h0 h1) :=
  (flatLineU_isSolution L h0 h1).isHyperbolicOn (contDiff_flatLineG L).continuous

end Solution

end Quasilinear

end Lorentz
