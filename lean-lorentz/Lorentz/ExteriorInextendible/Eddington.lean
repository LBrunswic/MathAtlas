import Lorentz.Schwarzschild
import Lorentz.C0Extension.Extension

/-!
# A smooth extension of the Schwarzschild exterior through the future horizon

Programme target T-loc-schw-exterior-inextendible (`programme/roadmap.toml`; layer 3, model `schwarzschild`). No label is marked. Source: the coordinates `(v^*, r)` and (MetricEd) of Sbierski,
arXiv 1507.00601, § 4.1 (`InexSchwarzschild2.tex:754–769`). It is used in `Examples`: Theorem 4.10 (`schwthm:Exterior`) is about extensions of `M_ext`, and this is one.

* **`Eddington d`**: `(ℝ × ]0, ∞[) × S^{d-1}`, points `((v, r), θ)`, with the metric `eddMetric = -D(r) dv² + dv ⊗ dr + dr ⊗ dv + r² γ̊` (`eddMetric_form`), regular at `r = r₊`.
* **`eddMap c`**: `(t, r, θ) ↦ (v^*, r, θ)`; **`eddMap_isCkExtension`**: it is a C^k-extension of `M_ext`, `k = 0, 1, …, ∞`, in the sense of Definition 2.15.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried |

## SCOPE (disclosed)

* No time orientation of the extension is given, and its interior part `r < r₊` is not identified with `M_int`.
* It is not the maximal analytic extension.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct Lorentz.Schwarzschild

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable (d : ℕ) (m : ℝ)

/-- The form `-a dv² + dv ⊗ dr + dr ⊗ dv` on `ℝ × ℝ`. -/
def eddForm (a : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (-a) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) +
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ))

theorem eddForm_apply (a : ℝ) (v w : ℝ × ℝ) : eddForm a v w = -(a * (v.1 * w.1)) + (v.1 * w.2 + v.2 * w.1) := by simp [eddForm]

/-- It is Lorentzian for every `a`, positive or not. -/
theorem isLorentzForm_eddForm (a : ℝ) : IsLorentzForm (eddForm a) := by
  refine ⟨fun v w ↦ by simp only [eddForm_apply]; ring, (1, (a - 1) / 2), by simp only [eddForm_apply]; linarith, ?_⟩
  rintro ⟨x, y⟩ h h0
  simp only [eddForm_apply] at h ⊢
  have hy : y = (a + 1) / 2 * x := by linarith
  subst hy
  have hx : x ≠ 0 := by rintro rfl; exact h0 (by simp)
  have := mul_self_pos.2 hx
  nlinarith

/-- `ℝ × ]0, ∞[`. -/
def eddPlane : Opens (ℝ × ℝ) := ⟨{p | 0 < p.2}, isOpen_lt continuous_const continuous_snd⟩

/-- The manifold `(ℝ × ]0, ∞[) × S^{d-1}`, points `((v, r), θ)`. -/
abbrev Eddington : Type := eddPlane × Sph d

scoped instance connectedSpace_eddPlane : ConnectedSpace eddPlane :=
  isConnected_iff_connectedSpace.1 ⟨⟨(0, 1), show (0 : ℝ) < 1 from one_pos⟩, (convex_halfSpace_gt (LinearMap.isLinear (LinearMap.snd ℝ ℝ ℝ)) 0).isPreconnected⟩

theorem contDiffOn_eddForm (n : ℕ∞ω) : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ eddForm (D d m p.2)) eddPlane := by
  have h1 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ D d m p.2) eddPlane := (contDiffOn_D n).comp contDiffOn_snd fun p hp ↦ ne_of_gt hp
  exact (h1.neg.smul contDiffOn_const).add contDiffOn_const

/-- The metric `-D(r) dv² + dv ⊗ dr + dr ⊗ dv` on `ℝ × ]0, ∞[`. -/
def eddPlaneMetric : Metric (ℝ × ℝ) eddPlane :=
  Metric.ofFormOn eddPlane (fun p ↦ eddForm (D d m p.2)) (fun _ _ ↦ isLorentzForm_eddForm _) (contDiffOn_eddForm d m 0).continuousOn

variable [hd : Fact (3 ≤ d)]

/-- **The metric (MetricEd)**, `-D(r) dv² + dv ⊗ dr + dr ⊗ dv + r² γ̊`, on `r > 0`. -/
def eddMetric : Metric (Model d) (Eddington d) :=
  WarpedProduct.warpedMetric (eddPlaneMetric d m) (WarpedProduct.roundMetric (EuclideanSpace ℝ (Fin d)) (d - 1)) (fun p ↦ p.1.2)
    (continuous_snd.comp continuous_subtype_val) fun p ↦ p.2

variable {d m}

theorem eddMetric_form (x : Eddington d) (v w : Model d) : (eddMetric d m).form x v w =
    -(D d m x.1.1.2 * (v.1.1 * w.1.1)) + (v.1.1 * w.1.2 + v.1.2 * w.1.1) + x.1.1.2 ^ 2 * sphForm d x.2 v.2 w.2 :=
  congrArg (· + x.1.1.2 ^ 2 * sphForm d x.2 v.2 w.2) (eddForm_apply (D d m x.1.1.2) v.1 w.1)

theorem eddMetric_isCkMetric (n : ℕ∞ω) : (eddMetric d m).IsCkMetric n :=
  WarpedProduct.warpedMetric_isCkMetric _ _ ((Metric.ofFormOn_isCkMetric_iff _ _ _ n).2 (contDiffOn_eddForm d m n)) (WarpedProduct.isCkForm_roundMetric n)
    fun p ↦ contMDiffAt_subtype_iff.2 (contDiff_snd.contMDiff.contMDiffAt (x := p.1))

variable [hm : Fact (0 < m)] {c : ℝ}

variable (d m c) in
/-- The map `(t, r) ↦ (v^*, r)`. -/
def eddPlaneMap (p : extPlane d m) : eddPlane := ⟨(vStar d m c p.1, p.1.2), ext_radius_pos p⟩

variable (d m c) in
/-- **The map `(t, r, θ) ↦ (v^*, r, θ)`**, from `M_ext`. -/
def eddMap (x : Exterior d m) : Eddington d := (eddPlaneMap d m c x.1, x.2)

theorem contMDiff_eddPlaneMap (hc : 0 ≤ c) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (eddPlaneMap d m c) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (vStar d m c p, p.2)) (extPlane d m) :=
    (contDiffOn_vStar_uStar hc fun _ hp ↦ ⟨rPlus_pos.trans hp, ne_of_gt hp⟩).1.prodMk contDiffOn_snd
  exact fun p ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).1
    ((contMDiffAt_iff_contDiffAt.2 (h1.contDiffAt ((extPlane d m).isOpen.mem_nhds p.2))).comp p (contMDiff_subtype_val p))

theorem mfderiv_eddPlaneMap (hc : 0 ≤ c) (p : extPlane d m) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (eddPlaneMap d m c) p v : ℝ × ℝ) = (dVStar d m p.1.2 v, v.2) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ (vStar d m c p, p.2)) ((dVStar d m p.1.2).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p.1 :=
    (hasFDerivAt_vStar hc (ext_radius_pos p) (ne_of_gt p.2)).prodMk hasFDerivAt_snd
  have h2 : ∀ W : Opens (ℝ × ℝ), MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : W → ℝ × ℝ) := fun W ↦ (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero
  have h3 := (h2 _ (eddPlaneMap d m c p)).hasMFDerivAt.comp p ((contMDiff_eddPlaneMap hc).mdifferentiable (by simp) p).hasMFDerivAt
  have h4 := h1.hasMFDerivAt.comp p (h2 _ p).hasMFDerivAt
  have h5 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L v) (hasMFDerivAt_unique h3 h4)
  have h6 := mfderiv_opens_val (E' := ℝ × ℝ) eddPlane (eddPlaneMap d m c p) (show ℝ × ℝ from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (eddPlaneMap d m c) p v)
  have h7 := mfderiv_opens_val (extPlane d m) p v
  refine h6.symm.trans (h5.trans ?_)
  change (dVStar d m p.1.2 (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : extPlane d m → ℝ × ℝ) p v : ℝ × ℝ),
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : extPlane d m → ℝ × ℝ) p v : ℝ × ℝ).2) = _
  rw [h7]

theorem contMDiff_eddMap (hc : 0 ≤ c) : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) ∞ (eddMap d m c) :=
  WarpedProduct.contMDiff_prodMk ((contMDiff_eddPlaneMap hc).comp WarpedProduct.contMDiff_fst) WarpedProduct.contMDiff_snd

theorem mfderiv_eddMap (hc : 0 ≤ c) (x : Exterior d m) (v : Model d) :
    (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) (eddMap d m c) x v : Model d) = ((dVStar d m x.1.1.2 v.1, v.1.2), v.2) := by
  have a1 := (((contMDiff_eddPlaneMap (d := d) (m := m) hc).mdifferentiable (by simp) x.1).hasMFDerivAt).comp x
    (WarpedProduct.hasMFDerivAt_fst (E := ℝ × ℝ) (E' := EuclideanSpace ℝ (Fin (d - 1))) x)
  have a2 := WarpedProduct.hasMFDerivAt_snd (E := ℝ × ℝ) (E' := EuclideanSpace ℝ (Fin (d - 1))) x
  have a3 := congrArg (fun L : Model d →L[ℝ] Model d ↦ L v) (WarpedProduct.hasMFDerivAt_prodMk a1 a2).mfderiv
  exact a3.trans (Prod.ext (mfderiv_eddPlaneMap hc x.1 v.1) rfl)

/-- `(t, r, θ) ↦ (v^*, r, θ)` is isometric: (MetricEd), `:765–769`. -/
theorem eddMap_isIsometricMap (hc : 0 ≤ c) : (extMetric d m).IsIsometricMap (eddMetric d m) (eddMap d m c) := by
  refine ⟨(contMDiff_eddMap hc).of_le (by simp), fun x v w ↦ ?_⟩
  change (eddMetric d m).form (eddMap d m c x) (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) (eddMap d m c) x v : Model d)
    (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) (eddMap d m c) x w : Model d) = (extMetric d m).form x v w
  rw [mfderiv_eddMap hc, mfderiv_eddMap hc, eddMetric_form, extMetric_eddington]
  rfl

omit hd in
theorem eddMap_injective : Function.Injective (eddMap d m c) := by
  rintro ⟨⟨⟨t, r⟩, hr⟩, θ⟩ ⟨⟨⟨t', r'⟩, hr'⟩, θ'⟩ h
  have h1 : (t + rStar d m c r, r) = (t' + rStar d m c r', r') := congrArg (fun x : Eddington d ↦ x.1.1) h
  have h2 : θ = θ' := congrArg Prod.snd h
  obtain ⟨h3, rfl⟩ := Prod.ext_iff.1 h1
  obtain rfl : t = t' := add_right_cancel h3
  rw [h2]

/-- **`M_ext` has a smooth extension**: `(t, r, θ) ↦ (v^*, r, θ)` is a C^k-extension of `(M_ext, g_ext)`, `k = 0, 1, …, ∞`, in the sense of Definition 2.15. -/
theorem eddMap_isCkExtension (hc : 0 ≤ c) (k : ℕ∞) : (extTime d m).IsCkExtension (eddMetric d m) k (eddMap d m c) where
  setting_source := ⟨inferInstance, inferInstance, inferInstance, by rw [finrank_model]; have := hd.out; omega⟩
  connected_source := inferInstance
  isCkMetric_source := extMetric_isCkMetric _
  setting := ⟨inferInstance, inferInstance, inferInstance, by rw [finrank_model]; have := hd.out; omega⟩
  connected := inferInstance
  contMDiff := contMDiff_eddMap hc
  isEmbedding := ((eddMap_isIsometricMap hc).isOpenEmbedding rfl eddMap_injective).isEmbedding
  val_mfderiv := (eddMap_isIsometricMap hc).val_mfderiv
  range_ne_univ h := by
    obtain ⟨θ⟩ : Nonempty (Sph d) := inferInstance
    obtain ⟨x, hx⟩ := h.ge (mem_univ ((⟨(0, rPlus d m), rPlus_pos⟩, θ) : Eddington d))
    have h1 : x.1.1.2 = rPlus d m := congrArg (fun x : Eddington d ↦ x.1.1.2) hx
    exact absurd x.1.2 (by change ¬ rPlus d m < _; rw [h1]; exact lt_irrefl _)
  finrank_eq := rfl
  isCkMetric := eddMetric_isCkMetric _

end Schwarzschild

end Lorentz
