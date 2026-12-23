import Lorentz.OpenFields
import Lorentz.Geodesic.Spray
import Causal.PlainnessModels.LipschitzModel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Near a point, a locally Lipschitz metric is one on the whole of `ℝ^{1+n}`

Programme target `T-loc-lipschitz-plain`, step 1. No label is marked.

lean-causal proves push-up for `Causal.LipschitzMetric n`, a locally Lipschitz field of Lorentzian
forms on the whole of `ℝ^{1+n}` with a continuous timelike field. That a chart of a Lipschitz
Lorentzian manifold gives such a metric is argued, not formalised, in the SCOPE of
`Causal.PlainnessModels.LipschitzModel`. It is proved here.

* `TimeOrientation.IsLipschitzModel τ e A L U`: on `U`, in the chart `e` followed by linear coordinates
  `A`, the form of `L` is `g`, and its future timelike vectors and its nonzero future causal vectors
  are those of `τ` (zero is future causal for `L`, not for `τ`).
* `TimeOrientation.exists_isLipschitzModel`: one exists near every point, for `g` locally Lipschitz on
  a C² manifold of finite dimension.
* `IsLorentzForm.isLorentzian`: the signature of this package, a form positive on the orthogonal of a
  timelike vector, is lean-causal's, a form congruent to Minkowski's (Sylvester in index one).

## Hypothesis checklist

No paper statement is formalised here; the table is that of `exists_isLipschitzModel`.

| hypothesis of the setting | here |
|---|---|
| `g` is C^{0,1} | ✓ carried: `g.IsLocallyLipschitz`; gives the Lipschitz field of the model |
| `M` smooth | ⚠ weakened: C², which `IsLocallyLipschitz` needs |
| finite dimension | ✓ carried: coordinates `E ≃ ℝ^{1+n}`, and the smooth bump |
| time-oriented | ✓ carried: a continuous timelike field, used at the centre of the chart and near it |
| Hausdorff, second countable, connected | ⚠ weakened: not used |

## SCOPE (disclosed)

* The map into the ball is `x ↦ p + φ(x) (x - p)` with `φ` a smooth bump, not the nearest-point
  retraction. Both keep the signature, since the extended form takes only values that the
  coefficients take in the ball; the bump avoids the choice of a Euclidean norm.
* The time orientation of the model is a constant vector, timelike in the cone of `τ` near the point,
  not an extension of the field of `τ`. The cones on `U` are the same, and only they enter `≤` and `≪`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

/-! ## Linear algebra: the two definitions of the signature agree -/

section LinearAlgebra

/-- A positive definite symmetric form on a space of dimension `n` is the Euclidean one in some
linear coordinates. -/
theorem exists_linearEquiv_euclidean {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ v w, B v w = B w v)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) {n : ℕ} (hn : finrank ℝ V = n) :
    ∃ L : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n), ∀ u v, inner ℝ (L u) (L v) = B u v := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun u v ↦ B u v
      conj_inner_symm := fun u v ↦ by simpa using hs v u
      re_inner_nonneg := fun u ↦ by
        rcases eq_or_ne u 0 with rfl | h
        · simp
        · simpa using (hp u h).le
      add_left := fun u v w ↦ by simp
      smul_left := fun u v r ↦ by simp
      definite := fun u h ↦ by
        by_contra h0
        exact (hp u h0).ne' h }
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hn)
  exact ⟨b.repr.toLinearEquiv, fun u v ↦ b.repr.inner_map_map u v⟩

/-- **Sylvester's law in index one**: a Lorentzian form in the sense of this package
(`Lorentz.IsLorentzForm`: positive on the orthogonal of one timelike vector) is one in the sense of
lean-causal (`Causal.Lorentz.IsLorentzian`: congruent to the Minkowski form). -/
theorem IsLorentzForm.isLorentzian {n : ℕ}
    {b : Causal.Minkowski n →L[ℝ] Causal.Minkowski n →L[ℝ] ℝ} (h : IsLorentzForm b) :
    Causal.Lorentz.IsLorentzian b := by
  obtain ⟨t, ht, hpos⟩ := h.signature
  have hs := h.symm
  set W : Submodule ℝ (Causal.Minkowski n) := LinearMap.ker (b t).toLinearMap with hW
  have hne : (b t).toLinearMap ≠ 0 := fun h0 ↦ by
    have : b t t = 0 := congrArg (fun L : Causal.Minkowski n →ₗ[ℝ] ℝ ↦ L t) h0
    exact ht.ne this
  have hfin : finrank ℝ W = n := by
    have h1 : finrank ℝ W + 1 = finrank ℝ (Causal.Minkowski n) :=
      Module.Dual.finrank_ker_add_one_of_ne_zero hne
    have h2 : finrank ℝ (Causal.Minkowski n) = 1 + n := by simp [Module.finrank_prod]
    omega
  let B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v ↦ b (u : Causal.Minkowski n) v)
    (by simp) (by simp) (by simp) (by simp)
  obtain ⟨L, hL⟩ := exists_linearEquiv_euclidean B (fun u v ↦ hs _ _)
    (fun v hv ↦ hpos v (LinearMap.mem_ker.1 v.2) (by simpa using hv)) hfin
  set c : ℝ := (√(-b t t))⁻¹ with hc
  have hc2 : c * c * b t t = -1 := by
    have h1 : √(-b t t) * √(-b t t) = -b t t := Real.mul_self_sqrt (by linarith)
    have h2 : √(-b t t) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    rw [hc]
    field_simp
    nlinarith
  let A : Causal.Minkowski n →ₗ[ℝ] Causal.Minkowski n :=
    (LinearMap.toSpanSingleton ℝ (Causal.Minkowski n) (c • t)).coprod
      (W.subtype ∘ₗ L.symm.toLinearMap)
  have hA : ∀ u, A u = u.1 • c • t + (L.symm u.2 : Causal.Minkowski n) := fun u ↦ by
    simp [A, LinearMap.coprod_apply]
  have hAA : ∀ u v, b (A u) (A v) = Causal.Flat.minkB u v := by
    intro u v
    have h1 : ∀ w : W, b t w = 0 := fun w ↦ LinearMap.mem_ker.1 w.2
    have h2 : ∀ w : W, b w t = 0 := fun w ↦ (hs _ _).trans (h1 w)
    have h3 : b (L.symm u.2 : Causal.Minkowski n) (L.symm v.2 : Causal.Minkowski n) =
        inner ℝ u.2 v.2 := by
      have := hL (L.symm u.2) (L.symm v.2)
      simpa [B] using this.symm
    rw [hA, hA, Causal.Flat.minkB]
    simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, h1, h2, h3]
    linear_combination u.1 * v.1 * hc2
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h1 : ∀ v, Causal.Flat.minkB u v = 0 := fun v ↦ by rw [← hAA, hu]; simp
    have h2 := h1 (-u.1, u.2)
    simp only [Causal.Flat.minkB, real_inner_self_eq_norm_sq] at h2
    have h3 : u.1 = 0 := by nlinarith [sq_nonneg ‖u.2‖, sq_nonneg u.1]
    have h4 : ‖u.2‖ = 0 := by
      rw [h3] at h2; simpa using h2
    exact Prod.ext h3 (norm_eq_zero.1 h4)
  exact ⟨LinearEquiv.ofInjectiveEndo A hinj, fun u v ↦ hAA u v⟩

/-- The signature passes to the pull-back by a bijective linear map. -/
theorem IsLorentzForm.bilinearComp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : E →L[ℝ] E →L[ℝ] ℝ} (h : IsLorentzForm B)
    {P : F →L[ℝ] E} {Q : E → F} (hPQ : ∀ v, P (Q v) = v) (hinj : ∀ v, P v = 0 → v = 0) :
    IsLorentzForm (B.bilinearComp P P) := by
  obtain ⟨t, ht, hpos⟩ := h.signature
  refine ⟨fun v w ↦ h.symm _ _, Q t, ?_, fun v hv h0 ↦ ?_⟩
  · simpa [hPQ] using ht
  · exact hpos (P v) (by simpa [hPQ] using hv) fun h1 ↦ h0 (hinj v h1)

/-- The pull-back `B ↦ B(S ·, S ·)` is locally Lipschitz. -/
theorem locallyLipschitz_bilinearComp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : F →L[ℝ] E) :
    LocallyLipschitz fun B : E →L[ℝ] E →L[ℝ] ℝ ↦ B.bilinearComp S S := by
  have h1 : ContDiff ℝ 1 fun B : E →L[ℝ] E →L[ℝ] ℝ ↦
      ((ContinuousLinearMap.compL ℝ F E ℝ).flip S).comp (B.comp S) := by fun_prop
  exact h1.locallyLipschitz

/-- Two timelike vectors `F`, `T` of one cone define the same nonzero future causal vectors and the
same future timelike vectors. (Zero is future causal for both in lean-causal's `FC`.) -/
theorem fc_ft_congr {n : ℕ} {b : Causal.Minkowski n →L[ℝ] Causal.Minkowski n →L[ℝ] ℝ}
    (hb : Causal.Lorentz.IsLorentzian b) {F T v : Causal.Minkowski n} (hF : b F F < 0)
    (hT : b T T < 0) (hFT : b F T < 0) :
    (Causal.Lorentz.FC b F v ↔ Causal.Lorentz.FC b T v) ∧
      (Causal.Lorentz.FT b F v ↔ Causal.Lorentz.FT b T v) := by
  have key : ∀ {F T v : Causal.Minkowski n}, b F F < 0 → b T T < 0 → b F T < 0 → v ≠ 0 →
      Causal.Lorentz.FC b F v → b v T < 0 := fun {F T v} hF hT hFT h0 h ↦
    h.pairing_neg hb hF h0 ⟨hT, by rwa [hb.symm]⟩
  have hTF : b T F < 0 := by rwa [hb.symm]
  have ne : ∀ {v}, b v v < 0 → v ≠ 0 := by rintro v hv rfl; simp at hv
  refine ⟨?_, fun h ↦ ⟨h.1, key hF hT hFT (ne h.1) h.fc⟩,
    fun h ↦ ⟨h.1, key hT hF hTF (ne h.1) h.fc⟩⟩
  rcases eq_or_ne v 0 with rfl | h0
  · simp [Causal.Lorentz.FC]
  · exact ⟨fun h ↦ ⟨h.1, (key hF hT hFT h0 h).le⟩, fun h ↦ ⟨h.1, (key hT hF hTF h0 h).le⟩⟩

end LinearAlgebra

/-! ## A smooth map of the space into a ball, the identity on a smaller one -/

/-- A smooth, so locally Lipschitz, map of a finite-dimensional space into the ball of radius `r`,
equal to the identity on the ball of radius `r / 2`. It replaces the nearest-point retraction. -/
theorem exists_map_into_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (p : F) {r : ℝ} (hr : 0 < r) :
    ∃ ρ : F → F, LocallyLipschitz ρ ∧ (∀ x, ρ x ∈ _root_.Metric.ball p r) ∧
      ∀ x ∈ _root_.Metric.ball p (r / 2), ρ x = x := by
  let φ : ContDiffBump p := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun x ↦ p + φ x • (x - p), ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have h : ContDiff ℝ 1 fun x ↦ p + φ x • (x - p) :=
      contDiff_const.add (φ.contDiff.smul (contDiff_id.sub contDiff_const))
    exact h.locallyLipschitz
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg φ.nonneg]
    rcases lt_or_ge (dist x p) r with h | h
    · rw [dist_eq_norm] at h
      exact (mul_le_of_le_one_left (norm_nonneg _) φ.le_one).trans_lt h
    · rw [φ.zero_of_le_dist h]; simpa using hr
  · change p + φ x • (x - p) = x
    rw [φ.one_of_mem_closedBall (_root_.Metric.ball_subset_closedBall hx)]
    simp

/-! ## The model near a point -/

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- The derivative at `x` of the chart `e` followed by the linear coordinates `A`. -/
def chartD {n : ℕ} (A : E ≃L[ℝ] Causal.Minkowski n) (e : OpenPartialHomeomorph M E) (x : M) :
    E →L[ℝ] Causal.Minkowski n :=
  (A : E →L[ℝ] Causal.Minkowski n).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x)

namespace TimeOrientation

variable {g : Metric E M} (τ : TimeOrientation g)

/-- **A Lipschitz model of `(g, τ)` on `U`**: a chart `e` whose source contains `U`, linear
coordinates `A : E ≃ ℝ^{1+n}`, and a `Causal.LipschitzMetric` `L` on the whole of `ℝ^{1+n}`. At the
points of `A (e U)`, through the derivative of `A ∘ e`, the form of `L` is `g`, and the nonzero future
causal vectors and the future timelike vectors of `L` are those of `τ`. -/
structure IsLipschitzModel {n : ℕ} (e : OpenPartialHomeomorph M E) (A : E ≃L[ℝ] Causal.Minkowski n)
    (L : Causal.LipschitzMetric n) (U : Opens M) : Prop where
  mem_maximalAtlas : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M
  subset : ∀ x ∈ U, x ∈ e.source
  form_eq : ∀ x ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
    L.g (A (e x)) (chartD A e x v) (chartD A e x w) = g.val x v w
  causal : ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) x, τ.IsFutureCausal v ↔
    v ≠ 0 ∧ L.FC (A (e x)) (chartD A e x v)
  timelike : ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) x, τ.IsFutureTimelike v ↔
    L.FT (A (e x)) (chartD A e x v)

/-- **A locally Lipschitz metric has a Lipschitz model near every point.** The coefficients in the
chart at `x₀`, composed with a smooth map into a small ball which is the identity on the ball half
as large, are a `Causal.LipschitzMetric` on the whole space: every value is a value of the
coefficients in the ball, so the signature is kept. The orienting field is replaced by the constant
`T = A (e_* τ(x₀))`, which on a small ball is timelike and in the cone of `τ`. -/
theorem exists_isLipschitzModel [IsManifold 𝓘(ℝ, E) 2 M] [FiniteDimensional ℝ E]
    (hg : g.IsLocallyLipschitz) (x₀ : M) :
    ∃ (n : ℕ) (e : OpenPartialHomeomorph M E) (A : E ≃L[ℝ] Causal.Minkowski n)
      (L : Causal.LipschitzMetric n) (U : Opens M), x₀ ∈ U ∧ τ.IsLipschitzModel e A L U := by
  set e := chartAt E x₀ with he
  have hea : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas x₀
  have hea2 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M := IsManifold.chart_mem_maximalAtlas x₀
  have hs : x₀ ∈ e.source := mem_chart_source E x₀
  have hl : e.symm (e x₀) = x₀ := e.left_inv hs
  have hy₀ : e x₀ ∈ e.target := mem_chart_target E x₀
  set w := τ.fieldIn x₀ x₀ with hw
  have hcs : ContinuousAt e.symm (e x₀) := e.symm.continuousAt hy₀
  have hB := g.continuousAt_coordIn_chartAt x₀
  have hF : ContinuousAt (fun y ↦ τ.fieldIn x₀ (e.symm y)) (e x₀) :=
    ContinuousAt.comp_of_eq (τ.continuousAt_fieldIn x₀) hcs hl
  have hneg : g.coordIn e (e x₀) w w < 0 := by
    have := τ.timelike x₀
    rwa [Metric.IsTimelike, g.val_eq_coordIn hea hs] at this
  have h1 : ∀ᶠ y in 𝓝 (e x₀), g.coordIn e y w w < 0 :=
    ((hB.clm_apply continuousAt_const).clm_apply continuousAt_const).eventually_lt
      continuousAt_const hneg
  have h2 : ∀ᶠ y in 𝓝 (e x₀), g.coordIn e y (τ.fieldIn x₀ (e.symm y)) w < 0 := by
    refine ((hB.clm_apply hF).clm_apply continuousAt_const).eventually_lt continuousAt_const ?_
    change g.coordIn e (e x₀) (τ.fieldIn x₀ (e.symm (e x₀))) w < 0
    rw [hl]
    exact hneg
  have h3 : ∀ᶠ y in 𝓝 (e x₀), y ∈ e.target := e.open_target.mem_nhds hy₀
  obtain ⟨K, s, hs', hK⟩ := g.isLocallyLipschitz_iff_forall_chart.1 hg e hea2 (e x₀) hy₀
  -- the linear coordinates
  have hw0 : w ≠ 0 := by rintro h0; rw [h0] at hneg; simp at hneg
  haveI : Nontrivial E := ⟨w, 0, hw0⟩
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ E = 1 + n :=
    ⟨finrank ℝ E - 1, by have := finrank_pos (R := ℝ) (M := E); omega⟩
  let A : E ≃L[ℝ] Causal.Minkowski n :=
    ContinuousLinearEquiv.ofFinrankEq (hn.trans (by simp [Module.finrank_prod]))
  set p := A (e x₀) with hp
  have hAp : A.symm p = e x₀ := A.symm_apply_apply _
  have h5 : ∀ᶠ z in 𝓝 p, ((g.coordIn e (A.symm z) w w < 0 ∧
      g.coordIn e (A.symm z) (τ.fieldIn x₀ (e.symm (A.symm z))) w < 0) ∧ A.symm z ∈ e.target) ∧
      A.symm z ∈ s := by
    have : Filter.Tendsto A.symm (𝓝 p) (𝓝 (e x₀)) := by
      rw [← hAp]; exact A.symm.continuous.continuousAt
    exact this.eventually (((h1.and h2).and h3).and hs')
  obtain ⟨r, hr, hball⟩ := _root_.Metric.eventually_nhds_iff_ball.1 h5
  obtain ⟨ρ, hρL, hρ, hρid⟩ := exists_map_into_ball p hr
  let S : Causal.Minkowski n →L[ℝ] E := (A.symm : Causal.Minkowski n →L[ℝ] E)
  let b : Causal.Minkowski n → (Causal.Minkowski n →L[ℝ] Causal.Minkowski n →L[ℝ] ℝ) :=
    fun z ↦ (g.coordIn e (A.symm (ρ z))).bilinearComp S S
  have hb : ∀ z u v, b z u v = g.coordIn e (A.symm (ρ z)) (A.symm u) (A.symm v) :=
    fun _ _ _ ↦ rfl
  have hbL : ∀ z, Causal.Lorentz.IsLorentzian (b z) := by
    intro z
    have hz := (hball _ (hρ z)).1.2
    have h6 := Metric.dsymm_comp_dchart hea (e.map_target hz)
    rw [e.right_inv hz] at h6
    have h7 : IsLorentzForm (g.coordIn e (A.symm (ρ z))) :=
      (g.isLorentzForm_form (e.symm (A.symm (ρ z)))).bilinearComp
        (Q := Metric.dchart e (e.symm (A.symm (ρ z)))) (fun v ↦ congrArg (fun L ↦ L v) h6)
        fun v hv ↦ ((congrArg (fun L ↦ L v) (Metric.dchart_comp_dsymm hea hz)).symm.trans
          (congrArg (Metric.dchart e _) hv)).trans (map_zero (Metric.dchart e _))
    exact (h7.bilinearComp (P := S) (Q := A) (fun v ↦ A.symm_apply_apply v)
      fun v hv ↦ A.symm.map_eq_zero_iff.1 hv).isLorentzian
  have hbl : LocallyLipschitz b := by
    refine (locallyLipschitz_bilinearComp S).comp
      (g := fun z ↦ g.coordIn e (A.symm (ρ z))) fun z ↦ ?_
    obtain ⟨K₁, t, ht, hK₁⟩ := hρL z
    exact ⟨_, t, ht, (hK.comp ((A.symm.lipschitz.lipschitzOnWith (s := univ)).comp hK₁
      (mapsTo_univ _ _))) fun a _ ↦ (hball _ (hρ a)).2⟩
  let L : Causal.LipschitzMetric n :=
    { g := b
      T := fun _ ↦ A w
      lorentzian := hbL
      locallyLipschitz := hbl
      continuous_T := continuous_const
      timelike := fun z ↦ by
        rw [hb, A.symm_apply_apply]; exact (hball _ (hρ z)).1.1.1 }
  have hUo : IsOpen (e.source ∩ (fun x ↦ A (e x)) ⁻¹' _root_.Metric.ball p (r / 2)) :=
    (A.continuous.comp_continuousOn e.continuousOn).isOpen_inter_preimage e.open_source
      _root_.Metric.isOpen_ball
  have hform : ∀ x ∈ e.source, A (e x) ∈ _root_.Metric.ball p (r / 2) →
      ∀ v w : TangentSpace 𝓘(ℝ, E) x,
      L.g (A (e x)) (chartD A e x v) (chartD A e x w) = g.val x v w := by
    intro x hx hxb v w
    rw [g.val_eq_coordIn hea hx]
    change g.coordIn e (A.symm (ρ (A (e x)))) (A.symm (A _)) (A.symm (A _)) = _
    rw [hρid _ hxb, A.symm_apply_apply, A.symm_apply_apply, A.symm_apply_apply]
    rfl
  have hcone : ∀ x ∈ e.source, A (e x) ∈ _root_.Metric.ball p (r / 2) →
      ∀ v : TangentSpace 𝓘(ℝ, E) x,
      (Causal.Lorentz.FC (L.g (A (e x))) (chartD A e x (τ.field x)) (chartD A e x v) ↔
        L.FC (A (e x)) (chartD A e x v)) ∧
      (Causal.Lorentz.FT (L.g (A (e x))) (chartD A e x (τ.field x)) (chartD A e x v) ↔
        L.FT (A (e x)) (chartD A e x v)) := by
    intro x hx hxb v
    refine fc_ft_congr (hbL _) ?_ (L.timelike _) ?_
    · rw [hform x hx hxb]; exact τ.timelike x
    · change g.coordIn e (A.symm (ρ (A (e x)))) (A.symm (A _)) (A.symm (A _)) < 0
      rw [hρid _ hxb, A.symm_apply_apply, A.symm_apply_apply, A.symm_apply_apply]
      have := (hball _ (_root_.Metric.ball_subset_ball (by linarith) hxb)).1.1.2
      rw [A.symm_apply_apply, e.left_inv hx] at this
      exact this
  refine ⟨n, e, A, L, ⟨_, hUo⟩, ⟨hs, _root_.Metric.mem_ball_self (half_pos hr)⟩, hea,
    fun x hx ↦ hx.1, fun x hx ↦ hform x hx.1 hx.2, fun x hx v ↦ ?_, fun x hx v ↦ ?_⟩
  · rw [← (hcone x hx.1 hx.2 v).1, Causal.Lorentz.FC, hform x hx.1 hx.2, hform x hx.1 hx.2,
      g.symm x v (τ.field x)]
    exact ⟨fun hv ↦ ⟨hv.1.1, hv.1.2, hv.2.le⟩, fun hv ↦ ⟨⟨hv.1, hv.2.1⟩,
      lt_of_le_of_ne hv.2.2 (τ.val_field_ne_zero ⟨hv.1, hv.2.1⟩)⟩⟩
  · rw [← (hcone x hx.1 hx.2 v).2, Causal.Lorentz.FT, hform x hx.1 hx.2, hform x hx.1 hx.2,
      g.symm x v (τ.field x)]
    rfl

end TimeOrientation

end Lorentz
