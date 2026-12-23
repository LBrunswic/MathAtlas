import Lorentz.WarpedProduct.Metric
import Lorentz.WarpedProduct.Projection
import Lorentz.BornInfeldCausal.Conformal

/-!
# The warped product `(B × F, g_B + r² h)`

Programme target T-lor-warped-product (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). **No label is marked.**

`warpedTime_isWarpedProductWith`: `B × F` is a warped product by its two projections, so the facts of `Lorentz.WarpedProduct.Projection` hold. They are restated here on `B × F`:

* **`isFutureCausal_iff`, `isFutureTimelike_iff`** for a vector `(a, b)`;
* **`le_fst`, `lt_fst`**: `x ≤_U y`, `x ≪_U y` project to the open set `fstOpens U = π(U)`; `isPiecewiseTimelike_fst`, `isFutureDirectedCurve_fst` for the curves;
* **slices `B × {q}`**: `isIsometricMap_slice`, `isArc_causal_slice_iff`, `isArc_timelike_slice_iff`, `isPiecewiseTimelike_slice_iff`,
  `isFutureDirectedCurve_slice_iff`; `le_slice`, `lt_slice` (the relations of `B` lift, in
  any open set that contains the slice of `V`), `le_slice_iff`, `lt_slice_iff` in `cylOpens V = V × F`;
* `isCausal`, `eq_of_le_of_fst_eq`;
* `isIsometricMap_prodMap`: `ψ × φ` is isometric when `ψ` is and keeps `r`, and `φ` is isometric for `h`;
* `isConformalTo_warpedMetric`: `ρ² g_B + (ρ r)² h` is conformal to `g_B + r² h`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Relation
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

namespace WarpedProduct

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Type v} [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) 1 B]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : Type v'} [TopologicalSpace F] [ChartedSpace E' F] [IsManifold 𝓘(ℝ, E') 1 F]
  {n : ℕ∞ω} {g : Metric E B} {h : ContMDiffRiemannianMetric 𝓘(ℝ, E') n E' (fun x : F ↦ TangentSpace 𝓘(ℝ, E') x)} {r : B → ℝ}
  {hr : Continuous r} {hr0 : ∀ b, 0 < r b} (τ : TimeOrientation g)

omit [IsManifold 𝓘(ℝ, E) 1 B] [IsManifold 𝓘(ℝ, E') 1 F] in
theorem mfderiv_fst (x : B × F) (v : E × E') : (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E) (Prod.fst : B × F → B) x v : E) = v.1 :=
  congrArg (fun L : (E × E') →L[ℝ] E ↦ L v) (hasMFDerivAt_fst x).mfderiv

omit [IsManifold 𝓘(ℝ, E) 1 B] [IsManifold 𝓘(ℝ, E') 1 F] in
theorem mfderiv_snd (x : B × F) (v : E × E') : (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E') (Prod.snd : B × F → F) x v : E') = v.2 :=
  congrArg (fun L : (E × E') →L[ℝ] E' ↦ L v) (hasMFDerivAt_snd x).mfderiv

/-- **`(B × F, g_B + r² h)` is a warped product** in the sense of the two projections. -/
theorem warpedTime_isWarpedProductWith : (warpedTime h hr hr0 τ).IsWarpedProductWith τ (Prod.fst : B × F → B) (Prod.snd : B × F → F) r h.inner where
  isHomeomorph := (Homeomorph.refl (B × F)).isHomeomorph
  contMDiff_fst := contMDiff_fst
  contMDiff_snd := contMDiff_snd
  radius_pos := hr0
  pos := h.pos
  val_eq x v w := by
    have e1 := mfderiv_fst (E := E) (E' := E') x
    have e2 := mfderiv_snd (E := E) (E' := E') x
    change g.val x.1 (v : E × E').1 (w : E × E').1 + r x.1 ^ 2 * formAt h.inner x.2 (v : E × E').2 (w : E × E').2 =
      g.form x.1 (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E) (Prod.fst : B × F → B) x v : E) (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E) (Prod.fst : B × F → B) x w : E) +
        r x.1 ^ 2 * formAt h.inner x.2 (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E') (Prod.snd : B × F → F) x v : E')
          (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E') (Prod.snd : B × F → F) x w : E')
    rw [e1, e1, e2, e2]
    rfl
  field_snd x := mfderiv_snd (E := E) (E' := E') x _
  field_fst x := by
    change g.form x.1 (τ.field x.1) (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E) (Prod.fst : B × F → B) x ((τ.field x.1, 0) : E × E') : E) < 0
    rw [mfderiv_fst]
    exact τ.timelike x.1

variable {τ}

/-- **The future causal vectors `(a, b)` of `g_B + r² h`**: `a` is future causal for `g_B` and `r² h(b, b) ≤ -g_B(a, a)`. -/
theorem isFutureCausal_iff {x : B × F} {v : E × E'} : (warpedTime h hr hr0 τ).IsFutureCausal (x := x) v ↔
    τ.IsFutureCausal (x := x.1) v.1 ∧ r x.1 ^ 2 * formAt h.inner x.2 v.2 v.2 ≤ -g.form x.1 v.1 v.1 := by
  have h1 := (warpedTime_isWarpedProductWith (h := h) (hr := hr) (hr0 := hr0) τ).isFutureCausal_iff (x := x) (v := v)
  refine h1.trans (iff_of_eq ?_)
  exact congrArg₂ (fun (a : E) (b : E') ↦ τ.IsFutureCausal (x := x.1) a ∧ r x.1 ^ 2 * formAt h.inner x.2 b b ≤ -g.form x.1 a a)
    (mfderiv_fst (E := E) (E' := E') x v) (mfderiv_snd (E := E) (E' := E') x v)

/-- **The future timelike vectors `(a, b)` of `g_B + r² h`**: `r² h(b, b) < -g_B(a, a)`. -/
theorem isFutureTimelike_iff {x : B × F} {v : E × E'} : (warpedTime h hr hr0 τ).IsFutureTimelike (x := x) v ↔
    τ.IsFutureTimelike (x := x.1) v.1 ∧ r x.1 ^ 2 * formAt h.inner x.2 v.2 v.2 < -g.form x.1 v.1 v.1 := by
  have h1 := (warpedTime_isWarpedProductWith (h := h) (hr := hr) (hr0 := hr0) τ).isFutureTimelike_iff (x := x) (v := v)
  refine h1.trans (iff_of_eq ?_)
  exact congrArg₂ (fun (a : E) (b : E') ↦ τ.IsFutureTimelike (x := x.1) a ∧ r x.1 ^ 2 * formAt h.inner x.2 b b < -g.form x.1 a a)
    (mfderiv_fst (E := E) (E' := E') x v) (mfderiv_snd (E := E) (E' := E') x v)

/-- The projection of an open set of `B × F`. -/
def fstOpens (U : Opens (B × F)) : Opens B := ⟨Prod.fst '' (U : Set (B × F)), isOpenMap_fst _ U.isOpen⟩

/-- `V × F`. -/
def cylOpens (V : Opens B) : Opens (B × F) := ⟨Prod.fst ⁻¹' (V : Set B), V.isOpen.preimage continuous_fst⟩

/-- **`x ≤_U y` in `B × F` gives `π x ≤ π y` in the projection of `U`.** -/
theorem le_fst {U : Opens (B × F)} {x y : B × F} (hxy : (warpedTime h hr hr0 τ).causality.le U x y) : τ.causality.le (fstOpens U) x.1 y.1 :=
  (warpedTime_isWarpedProductWith τ).le_fst (V := fstOpens U) (fun z hz ↦ ⟨z, hz, rfl⟩) hxy

/-- **`x ≪_U y` in `B × F` gives `π x ≪ π y` in the projection of `U`.** -/
theorem lt_fst {U : Opens (B × F)} {x y : B × F} (hxy : (warpedTime h hr hr0 τ).causality.lt U x y) : τ.causality.lt (fstOpens U) x.1 y.1 :=
  (warpedTime_isWarpedProductWith τ).lt_fst (V := fstOpens U) (fun z hz ↦ ⟨z, hz, rfl⟩) hxy

/-- `x ≤ y` in `B × F` gives `π x ≤ π y` in `B`. -/
theorem le_fst_top {U : Opens (B × F)} {x y : B × F} (hxy : (warpedTime h hr hr0 τ).causality.le U x y) : τ.causality.le ⊤ x.1 y.1 :=
  (warpedTime_isWarpedProductWith τ).le_fst (V := ⊤) (fun _ _ ↦ trivial) hxy

/-- `x ≪ y` in `B × F` gives `π x ≪ π y` in `B`. -/
theorem lt_fst_top {U : Opens (B × F)} {x y : B × F} (hxy : (warpedTime h hr hr0 τ).causality.lt U x y) : τ.causality.lt ⊤ x.1 y.1 :=
  (warpedTime_isWarpedProductWith τ).lt_fst (V := ⊤) (fun _ _ ↦ trivial) hxy

/-- The projection to `B` of a future-directed piecewise C^m timelike curve of `B × F` is one of `B`. -/
theorem isPiecewiseTimelike_fst {m : ℕ∞ω} (hm : m ≠ 0) {I : Set ℝ} {c : ℝ → B × F} (hc : (warpedTime h hr hr0 τ).IsPiecewiseTimelike m I c) :
    τ.IsPiecewiseTimelike m I (fun t ↦ (c t).1) :=
  (warpedTime_isWarpedProductWith τ).isPiecewiseTimelike_fst hm contMDiff_fst hc

/-- The same for the curves of Sbierski's Definition 2.2. -/
theorem isFutureDirectedCurve_fst {m : ℕ∞ω} (hm : m ≠ 0) {I : Set ℝ} {c : ℝ → B × F} (hc : (warpedTime h hr hr0 τ).IsFutureDirectedCurve m I c) :
    τ.IsFutureDirectedCurve m I (fun t ↦ (c t).1) :=
  (warpedTime_isWarpedProductWith τ).isFutureDirectedCurve_fst hm contMDiff_fst hc

omit [IsManifold 𝓘(ℝ, E) 1 B] [IsManifold 𝓘(ℝ, E') 1 F] in
/-- The velocity of a curve `(α, σ)` of `B × F`. -/
theorem velocity_prodMk {α : ℝ → B} {σ : ℝ → F} (hα : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 α (Icc 0 1)) (hσ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E') 1 σ (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (velocity (E := E × E') (fun s ↦ (α s, σ s)) t : E × E') = ((velocity (E := E) α t : E), (velocity (E := E') σ t : E')) := by
  have h0 := contMDiffOn_prodMk hα hσ t ht
  have a1 := velocity_comp (E := E × E') (E' := E) (ι := (Prod.fst : B × F → B)) (γ := fun s ↦ (α s, σ s)) ht (hasMFDerivAt_fst _).mdifferentiableAt
    (h0.mdifferentiableWithinAt one_ne_zero)
  have a2 := velocity_comp (E := E × E') (E' := E') (ι := (Prod.snd : B × F → F)) (γ := fun s ↦ (α s, σ s)) ht (hasMFDerivAt_snd _).mdifferentiableAt
    (h0.mdifferentiableWithinAt one_ne_zero)
  exact Prod.ext (a1.trans (mfderiv_fst _ _)).symm (a2.trans (mfderiv_snd _ _)).symm

/-! ### The slices `B × {q}` -/

omit [IsManifold 𝓘(ℝ, E) 1 B] [IsManifold 𝓘(ℝ, E') 1 F] in
theorem contMDiff_slice {m : ℕ∞ω} (q : F) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E × E') m (fun b : B ↦ (b, q)) :=
  contMDiff_prodMk contMDiff_id contMDiff_const

omit [IsManifold 𝓘(ℝ, E) 1 B] [IsManifold 𝓘(ℝ, E') 1 F] in
theorem mfderiv_slice (q : F) (b : B) (v : E) : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × E') (fun b : B ↦ (b, q)) b v : E × E') = (v, 0) :=
  congrArg (fun L : E →L[ℝ] (E × E') ↦ L v) (hasMFDerivAt_prodMk (hasMFDerivAt_id b) (hasMFDerivAt_const q b)).mfderiv

/-- **The slice `B × {q}` has the metric of `B`.** -/
theorem isIsometricMap_slice (q : F) : g.IsIsometricMap (warpedMetric g h r hr hr0) (fun b : B ↦ (b, q)) :=
  ⟨contMDiff_slice q, fun b v w ↦ by
    change sumForm (g.form b) (r b ^ 2 • formAt h.inner q) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × E') (fun b : B ↦ (b, q)) b v : E × E')
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × E') (fun b : B ↦ (b, q)) b w : E × E') = _
    rw [mfderiv_slice, mfderiv_slice, sumForm_apply, map_zero, add_zero]
    rfl⟩

/-- **The future causal arcs of a slice are those of `B`.** -/
theorem isArc_causal_slice_iff (q : F) {V : Opens B} {γ : ℝ → B} {a b : B} :
    TimeOrientation.IsArc (fun v ↦ (warpedTime h hr hr0 τ).IsFutureCausal v) (cylOpens V) (fun t ↦ (γ t, q)) (a, q) (b, q) ↔
      TimeOrientation.IsArc (fun v ↦ τ.IsFutureCausal v) V γ a b :=
  (warpedTime_isWarpedProductWith (h := h) (hr := hr) (hr0 := hr0) τ).isArc_causal_slice_iff (U := cylOpens V) (V := V) (contMDiff_slice q)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ hz ↦ hz) (fun _ hz ↦ hz)

/-- **The future timelike arcs of a slice are those of `B`.** -/
theorem isArc_timelike_slice_iff (q : F) {V : Opens B} {γ : ℝ → B} {a b : B} :
    TimeOrientation.IsArc (fun v ↦ (warpedTime h hr hr0 τ).IsFutureTimelike v) (cylOpens V) (fun t ↦ (γ t, q)) (a, q) (b, q) ↔
      TimeOrientation.IsArc (fun v ↦ τ.IsFutureTimelike v) V γ a b :=
  (warpedTime_isWarpedProductWith (h := h) (hr := hr) (hr0 := hr0) τ).isArc_timelike_slice_iff (U := cylOpens V) (V := V) (contMDiff_slice q)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ hz ↦ hz) (fun _ hz ↦ hz)

/-- **The piecewise C^m timelike curves of a slice are those of `B`.** -/
theorem isPiecewiseTimelike_slice_iff (q : F) {m : ℕ∞ω} (hm : m ≠ 0) {I : Set ℝ} {γ : ℝ → B} :
    (warpedTime h hr hr0 τ).IsPiecewiseTimelike m I (fun t ↦ (γ t, q)) ↔ τ.IsPiecewiseTimelike m I γ :=
  (warpedTime_isWarpedProductWith (h := h) (hr := hr) (hr0 := hr0) τ).isPiecewiseTimelike_slice_iff (s := fun b : B ↦ (b, q))
    (fun _ ↦ rfl) (fun _ ↦ rfl) hm (contMDiff_slice q) contMDiff_fst

/-- **The same for the future-directed timelike curves of Sbierski's Definitions 2.1 and 2.2.** -/
theorem isFutureDirectedCurve_slice_iff (q : F) {m : ℕ∞ω} (hm : m ≠ 0) {I : Set ℝ} {γ : ℝ → B} :
    (warpedTime h hr hr0 τ).IsFutureDirectedCurve m I (fun t ↦ (γ t, q)) ↔ τ.IsFutureDirectedCurve m I γ := by
  rw [TimeOrientation.isFutureDirectedCurve_iff hm, TimeOrientation.isFutureDirectedCurve_iff hm, isPiecewiseTimelike_slice_iff q hm]

/-- The relation `≤_V` of `B` lifts to the slice `B × {q}`, in any open set that contains `V × {q}`. -/
theorem le_slice (q : F) {V : Opens B} {U : Opens (B × F)} (hVU : ∀ b ∈ V, (b, q) ∈ U) {a b : B} (hab : τ.causality.le V a b) :
    (warpedTime h hr hr0 τ).causality.le U (a, q) (b, q) :=
  (warpedTime_isWarpedProductWith τ).le_slice (contMDiff_slice q) (fun _ ↦ rfl) (fun _ ↦ rfl) hVU hab

/-- The relation `≪_V` of `B` lifts to the slice `B × {q}`, in any open set that contains `V × {q}`. -/
theorem lt_slice (q : F) {V : Opens B} {U : Opens (B × F)} (hVU : ∀ b ∈ V, (b, q) ∈ U) {a b : B} (hab : τ.causality.lt V a b) :
    (warpedTime h hr hr0 τ).causality.lt U (a, q) (b, q) :=
  (warpedTime_isWarpedProductWith τ).lt_slice (contMDiff_slice q) (fun _ ↦ rfl) (fun _ ↦ rfl) hVU hab

/-- **Between two points of one slice, `≤` in `V × F` is `≤_V` of `B`.** -/
theorem le_slice_iff (q : F) {V : Opens B} {a b : B} :
    (warpedTime h hr hr0 τ).causality.le (cylOpens V) (a, q) (b, q) ↔ τ.causality.le V a b :=
  ⟨(warpedTime_isWarpedProductWith (h := h) (hr := hr) (hr0 := hr0) τ).le_fst (fun _ hz ↦ hz), le_slice q fun _ hz ↦ hz⟩

/-- **Between two points of one slice, `≪` in `V × F` is `≪_V` of `B`.** -/
theorem lt_slice_iff (q : F) {V : Opens B} {a b : B} :
    (warpedTime h hr hr0 τ).causality.lt (cylOpens V) (a, q) (b, q) ↔ τ.causality.lt V a b :=
  ⟨(warpedTime_isWarpedProductWith (h := h) (hr := hr) (hr0 := hr0) τ).lt_fst (fun _ hz ↦ hz), lt_slice q fun _ hz ↦ hz⟩

/-- Over a causal base, two causally related points of one fibre `{b} × F` are equal. -/
theorem eq_of_le_of_fst_eq (hc : τ.causality.IsCausal) {U : Opens (B × F)} {x y : B × F} (hxy : (warpedTime h hr hr0 τ).causality.le U x y)
    (hb : x.1 = y.1) : x = y :=
  (warpedTime_isWarpedProductWith τ).eq_of_le_of_fst_eq hc hxy hb

/-- **A warped product over a causal base is causal**: `x ≤ y ≤ x` gives `x = y`. -/
theorem isCausal (hc : τ.causality.IsCausal) : (warpedTime h hr hr0 τ).causality.IsCausal :=
  (warpedTime_isWarpedProductWith τ).isCausal hc

/-! ### Isometries -/

/-- **`ψ × φ` is isometric for `g_B + r² h`** when `ψ` is isometric for `g_B` and keeps `r`, and `φ` is isometric for `h`. -/
theorem isIsometricMap_prodMap {ψ : B → B} (hψ : g.IsIsometricMap g ψ) (hrψ : ∀ b, r (ψ b) = r b) {φ : F → F} (hφ : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E') 1 φ)
    (hhφ : ∀ (q : F) (v w : TangentSpace 𝓘(ℝ, E') q), h.inner (φ q) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') φ q v) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') φ q w) = h.inner q v w) :
    (warpedMetric g h r hr hr0).IsIsometricMap (warpedMetric g h r hr hr0) (Prod.map ψ φ) := by
  have hc : ContMDiff 𝓘(ℝ, E × E') 𝓘(ℝ, E × E') 1 (Prod.map ψ φ) := contMDiff_prodMk (hψ.contMDiff.comp contMDiff_fst) (hφ.comp contMDiff_snd)
  refine ⟨hc, fun x v w ↦ ?_⟩
  have hd : ∀ v : E × E', (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E × E') (Prod.map ψ φ) x v : E × E') =
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x.1 v.1 : E), (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') φ x.2 v.2 : E')) := fun v ↦ by
    have a1 := (MDifferentiableAt.hasMFDerivAt (hψ.contMDiff.mdifferentiable one_ne_zero x.1)).comp x (hasMFDerivAt_fst (E := E) (E' := E') x)
    have a2 := (MDifferentiableAt.hasMFDerivAt (hφ.mdifferentiable one_ne_zero x.2)).comp x (hasMFDerivAt_snd (E := E) (E' := E') x)
    exact congrArg (fun L : (E × E') →L[ℝ] (E × E') ↦ L v) (hasMFDerivAt_prodMk a1 a2).mfderiv
  change sumForm (g.form (ψ x.1)) (r (ψ x.1) ^ 2 • formAt h.inner (φ x.2)) (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E × E') (Prod.map ψ φ) x v : E × E')
    (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E × E') (Prod.map ψ φ) x w : E × E') = _
  rw [hd, hd, hrψ]
  exact congrArg₂ (fun a b ↦ a + r x.1 ^ 2 * b) (hψ.val_mfderiv x.1 _ _) (hhφ x.2 _ _)

/-- **`g_B + r² h` and `ρ² g_B + (ρ r)² h` are conformal**, `ρ > 0` a function on `B`. Conformal metrics have the same causality
(`Metric.IsConformalTo.causality_eq`). -/
theorem isConformalTo_warpedMetric {ρ : B → ℝ} (hρ : ∀ b, 0 < ρ b) {g' : Metric E B} (hg' : ∀ (b : B) (v w : TangentSpace 𝓘(ℝ, E) b), g'.val b v w = ρ b ^ 2 * g.val b v w)
    {r' : B → ℝ} (hr' : Continuous r') (hr0' : ∀ b, 0 < r' b) (hrr' : ∀ b, r' b = ρ b * r b) :
    (warpedMetric g h r hr hr0).IsConformalTo (warpedMetric g' h r' hr' hr0') := fun x ↦ by
  refine ⟨ρ x.1 ^ 2, pow_pos (hρ x.1) 2, fun v w ↦ ?_⟩
  have h1 := hg' x.1 (v : E × E').1 (w : E × E').1
  change g'.val x.1 (v : E × E').1 (w : E × E').1 + r' x.1 ^ 2 * formAt h.inner x.2 (v : E × E').2 (w : E × E').2 =
    ρ x.1 ^ 2 * (g.val x.1 (v : E × E').1 (w : E × E').1 + r x.1 ^ 2 * formAt h.inner x.2 (v : E × E').2 (w : E × E').2)
  rw [h1, hrr']
  ring

end WarpedProduct
end Lorentz
