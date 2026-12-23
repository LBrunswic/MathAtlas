import Lorentz.ConvexNbhd.Chart
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Convex neighbourhoods on the manifold (Whitehead)

`Metric.IsConvexNormal g m V w`: the open set `V` of `M` is **convex** for the geodesics of `g`. Two points
`x, y` of `V` are joined by exactly one geodesic over `[0, 1]` that stays in `V`; `w x y ∈ T_x M` is its
initial velocity, of class C^m in `(x, y)`; and for `x ∈ V`, `exp_x` is a C^m diffeomorphism of a
neighbourhood of `0`, star-shaped, onto an open set that contains `V`.

* `Metric.IsConvexNormal.existsUnique`: « exactly one geodesic inside », in terms of curves;
  `Metric.IsConvexNormal.eq_exp`: this geodesic is `t ↦ exp (t w x y)`.
* `Metric.IsConvexNormal.self`: `w x x = 0`. `Metric.IsConvexNormal.smul`:
  `w x (exp (t w x y)) = t w x y`.
* `Metric.IsConvexNormal.velocityOn_one`: the geodesic from `x` to `y` ends with the velocity `-w y x`.
* `Metric.IsConvexNormal.unique`: `w` is unique on `V × V`. `Metric.IsConvexNormal.eventually_mem`: it is
  small near the diagonal. `Metric.IsConvexNormal.isOpen_image`, `Metric.IsConvexNormal.starConvex_image`:
  `w x '' V` is open and star-shaped, so `V` itself is normal at `x`.
* `Metric.IsConvexNormal.contMDiffOn_right`, `Metric.IsConvexNormal.contDiffOn_comp`: `w x` as a map to `E`.
* `Metric.IsConvexNormal.mono`, `Metric.IsConvexNormal.inter`: smaller convex sets, with the same `w`.
* `Metric.chartBall L e p r`: the points of the chart `e` whose coordinates are in the Hilbert ball
  `B(p, r)`; `Metric.isConnected_chartBall`.
* `Metric.exists_isConvexNormal_chartBall`: **Whitehead's theorem**. Every point has a convex chart ball in
  any given neighbourhood, and every chart ball contained in it, of any centre, is convex with the same
  `w`. `Metric.exists_isConvexNormal_chartBall_small`: moreover the `w x y` are in a given neighbourhood of
  the zero vector. `Metric.exists_isConvexNormal`: in finite dimension, without a chart in the statement.
* `Metric.exists_chartBall_existsUnique_geodesic`: the existence and uniqueness alone, `M` not being assumed
  Hausdorff.

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| `E` finite-dimensional | ⚠ weakened to `g.IsStrong` and `L : E ≃L[ℝ] H`, `H` an inner product space; ✓ carried by `exists_isConvexNormal`, where `L = toEuclidean` |
| `g` of class C^n on a C^{n+1} manifold, `m + 1 ≤ n`, `m ≠ 0` | ✓ carried |
| `M` Hausdorff | ✓ carried where `exp` appears, its value being the end point of *every* geodesic then |

## SCOPE (disclosed)

* « Exactly one » is among the geodesics that stay in `V`. Others may leave `V` and come back.
* `w x y` is without meaning for `x` or `y` outside `V`.
* `V` is a neighbourhood of one point; no uniformity over a compact set is stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace Metric

/-! ### Definition -/

/-- The open set `V` is **convex for the geodesics** of `g` (a convex normal neighbourhood of each of its
points), `w x y` being the initial velocity of the geodesic from `x` to `y` in `V`. Then `V` itself is normal
at each `x ∈ V`: it is the image by `exp_x` of `w x '' V`, which is open (`IsConvexNormal.isOpen_image`) and
star-shaped (`IsConvexNormal.starConvex_image`). -/
structure IsConvexNormal (g : Metric E M) (m : ℕ∞ω) (V : Set M)
    (w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x) : Prop where
  isOpen : IsOpen V
  /-- `exp (w x y) = y`. -/
  exp_eq : ∀ x ∈ V, ∀ y ∈ V, (⟨x, w x y⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain ∧
    g.exp ⟨x, w x y⟩ = y
  /-- The geodesic of initial velocity `w x y` stays in `V`. -/
  exp_smul_mem : ∀ x ∈ V, ∀ y ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, g.exp ⟨x, t • w x y⟩ ∈ V
  /-- A geodesic that stays in `V` has the initial velocity `w x y`, `x` and `y` being its ends. -/
  velocity_eq : ∀ γ : ℝ → M, g.IsGeodesicOn γ (Icc 0 1) → MapsTo γ (Icc 0 1) V →
    velocityOn γ (Icc 0 1) 0 = w (γ 0) (γ 1)
  /-- `w` is C^m, as a map from `V × V` to the tangent bundle. -/
  contMDiffOn : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent m
    (fun p : M × M ↦ (⟨p.1, w p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M)) (V ×ˢ V)
  /-- `V` is contained in a normal neighbourhood of each of its points `x`, where `w x` is the inverse of
  `exp_x`. -/
  exists_normal : ∀ x ∈ V, ∃ Φ : OpenPartialHomeomorph E M, 0 ∈ Φ.source ∧
    StarConvex ℝ 0 Φ.source ∧ EqOn (g.expAt x) Φ Φ.source ∧
    (∀ v ∈ Φ.source, (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain) ∧
    V ⊆ Φ.target ∧ (∀ y ∈ V, Φ.symm y = w x y) ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) m Φ Φ.source ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) m Φ.symm Φ.target

variable {g : Metric E M} {m : ℕ∞ω} {V V' : Set M} {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x}

/-! ### Consequences -/

namespace IsConvexNormal

/-- An open subset that is convex for the same `w`. -/
theorem mono (h : g.IsConvexNormal m V w) (hV' : IsOpen V') (hs : V' ⊆ V)
    (hc : ∀ x ∈ V', ∀ y ∈ V', ∀ t ∈ Icc (0 : ℝ) 1, g.exp ⟨x, t • w x y⟩ ∈ V') :
    g.IsConvexNormal m V' w where
  isOpen := hV'
  exp_eq x hx y hy := h.exp_eq x (hs hx) y (hs hy)
  exp_smul_mem := hc
  velocity_eq γ hγ hγV := h.velocity_eq γ hγ (hγV.mono_right hs)
  contMDiffOn := h.contMDiffOn.mono (prod_mono hs hs)
  exists_normal x hx := by
    obtain ⟨Φ, h1, h2, h3, h4, h5, h6, h7⟩ := h.exists_normal x (hs hx)
    exact ⟨Φ, h1, h2, h3, h4, hs.trans h5, fun y hy ↦ h6 y (hs hy), h7⟩

/-- The intersection of two sets that are convex for the same `w`. -/
theorem inter (h : g.IsConvexNormal m V w) (h' : g.IsConvexNormal m V' w) :
    g.IsConvexNormal m (V ∩ V') w :=
  h.mono (h.isOpen.inter h'.isOpen) inter_subset_left fun x hx y hy t ht ↦
    ⟨h.exp_smul_mem x hx.1 y hy.1 t ht, h'.exp_smul_mem x hx.2 y hy.2 t ht⟩

/-- A lower class of regularity. -/
theorem of_le {m' : ℕ∞ω} (h : g.IsConvexNormal m V w) (hm : m' ≤ m) :
    g.IsConvexNormal m' V w where
  isOpen := h.isOpen
  exp_eq := h.exp_eq
  exp_smul_mem := h.exp_smul_mem
  velocity_eq := h.velocity_eq
  contMDiffOn := h.contMDiffOn.of_le hm
  exists_normal x hx := by
    obtain ⟨Φ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.exists_normal x hx
    exact ⟨Φ, h1, h2, h3, h4, h5, h6, h7.of_le hm, h8.of_le hm⟩

/-- `w x` is C^m on `V`, as a map to the model space `E = T_x M`. -/
theorem contMDiffOn_right (h : g.IsConvexNormal m V w) {x : M} (hx : x ∈ V) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) m (M' := E) (w x) V := by
  obtain ⟨Φ, -, -, -, -, h5, h6, -, h8⟩ := h.exists_normal x hx
  exact (h8.mono h5).congr fun y hy ↦ (h6 y hy).symm

/-- `t ↦ w x (γ t)` is C¹ along a C¹ arc `γ` of `V`. -/
theorem contDiffOn_comp (h : g.IsConvexNormal m V w) (hm : 1 ≤ m) {x : M} (hx : x ∈ V) {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1)) (hV : MapsTo γ (Icc 0 1) V) :
    ContDiffOn ℝ 1 (F := E) (fun t ↦ w x (γ t)) (Icc 0 1) :=
  (((h.contMDiffOn_right hx).of_le hm).comp hγ hV).contDiffOn

/-- The set `w x '' V` of the initial velocities, whose image by `exp_x` is `V`, is open. -/
theorem isOpen_image (h : g.IsConvexNormal m V w) {x : M} (hx : x ∈ V) :
    IsOpen ((fun y ↦ (w x y : E)) '' V) := by
  obtain ⟨Φ, -, -, -, -, h5, h6, -, -⟩ := h.exists_normal x hx
  have := Φ.symm.isOpen_image_of_subset_source h.isOpen h5
  rwa [image_congr fun y hy ↦ h6 y hy] at this

variable [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M] [T2Space M]

/-- `t ↦ exp (t w x y)` is a geodesic from `x` to `y`, of initial velocity `w x y`. -/
theorem isGeodesicOn (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) {x y : M} (hx : x ∈ V)
    (hy : y ∈ V) : g.IsGeodesicOn (fun t : ℝ ↦ g.exp ⟨x, t • w x y⟩) (Icc 0 1) ∧
      g.exp ⟨x, (0 : ℝ) • w x y⟩ = x ∧ g.exp ⟨x, (1 : ℝ) • w x y⟩ = y := by
  obtain ⟨h1, h2⟩ := h.exp_eq x hx y hy
  exact ⟨(isGeodesicOn_exp_smul hg h1).2.1, by rw [zero_smul]; exact (exp_zero hg x).2,
    by rwa [one_smul]⟩

/-- **A geodesic that stays in `V` is `t ↦ exp (t w x y)`**, `x` and `y` being its ends. -/
theorem eq_exp (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) {γ : ℝ → M}
    (hγ : g.IsGeodesicOn γ (Icc 0 1)) (hγV : MapsTo γ (Icc 0 1) V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t = g.exp ⟨γ 0, t • w (γ 0) (γ 1)⟩ := by
  rw [← h.velocity_eq γ hγ hγV]
  exact (hγ.exp_smul hg ordConnected_Icc uniqueDiffOn_Icc_zero_one (by simp) ht).2.symm

/-- **Exactly one geodesic over `[0, 1]` from `x` to `y` stays in `V`.** -/
theorem existsUnique (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) {x y : M} (hx : x ∈ V)
    (hy : y ∈ V) : ∃ γ : ℝ → M, (g.IsGeodesicOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) V ∧ γ 0 = x ∧
      γ 1 = y) ∧ ∀ γ' : ℝ → M, g.IsGeodesicOn γ' (Icc 0 1) → MapsTo γ' (Icc 0 1) V → γ' 0 = x →
        γ' 1 = y → EqOn γ' γ (Icc 0 1) := by
  obtain ⟨h1, h2, h3⟩ := h.isGeodesicOn hg hx hy
  refine ⟨_, ⟨h1, fun t ht ↦ h.exp_smul_mem x hx y hy t ht, h2, h3⟩, ?_⟩
  rintro γ' h4 h5 rfl rfl t ht
  exact h.eq_exp hg h4 h5 ht

omit [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M] [T2Space M] in
/-- `w x x = 0`. -/
theorem self (h : g.IsConvexNormal m V w) {x : M} (hx : x ∈ V) : w x x = 0 := by
  rw [← h.velocity_eq (fun _ ↦ x) (isGeodesicOn_const x _) fun _ _ ↦ hx, velocityOn_const]

omit [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M] [T2Space M] in
/-- **`w` is small near the diagonal**: `w x' y'` is in any given neighbourhood of the zero vector at `x`, for
`x'` and `y'` near `x`. -/
theorem eventually_mem (h : g.IsConvexNormal m V w) {x : M} (hx : x ∈ V)
    {Ω : Set (TangentBundle 𝓘(ℝ, E) M)} (hΩ : Ω ∈ 𝓝 (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) M)) :
    ∀ᶠ p : M × M in 𝓝 (x, x), (⟨p.1, w p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ Ω := by
  have h1 := (h.contMDiffOn.continuousOn).continuousAt
    ((h.isOpen.prod h.isOpen).mem_nhds (⟨hx, hx⟩ : (x, x) ∈ V ×ˢ V))
  refine h1.eventually_mem ?_
  change Ω ∈ 𝓝 (⟨x, w x x⟩ : TangentBundle 𝓘(ℝ, E) M)
  rwa [h.self hx]

/-- **`w` is unique** on `V × V`. -/
theorem unique {w' : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x} (h : g.IsConvexNormal m V w)
    (h' : g.IsConvexNormal m V w') (hg : g.IsCkMetric 2) {x y : M} (hx : x ∈ V) (hy : y ∈ V) :
    w x y = w' x y := by
  obtain ⟨h1, h2, h3⟩ := h.isGeodesicOn hg hx hy
  have h5 := h'.velocity_eq _ h1 (h.exp_smul_mem x hx y hy)
  have h6 := (isGeodesicOn_exp_smul hg (h.exp_eq x hx y hy).1).2.2
  rw [h5] at h6
  have h7 : ∀ r s : M, r = x → s = y → (⟨r, w' r s⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨x, w' x y⟩ := by
    rintro r s rfl rfl; rfl
  rw [h7 _ _ h2 h3] at h6
  exact (eq_of_heq (TotalSpace.mk.inj h6).2).symm

/-- `w x (exp (t w x y)) = t w x y`: the initial velocity towards a point of the geodesic. -/
theorem smul (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) {x y : M} (hx : x ∈ V)
    (hy : y ∈ V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    w x (g.exp ⟨x, t • w x y⟩) = t • w x y := by
  have h1 : (⟨x, t • w x y⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain :=
    smul_mem_expDomain hg (h.exp_eq x hx y hy).1 ht
  obtain ⟨-, h2, h3⟩ := isGeodesicOn_exp_smul hg h1
  have h4 := h.velocity_eq _ h2 fun s hs ↦ by
    rw [smul_smul]
    exact h.exp_smul_mem x hx y hy _ ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩
  rw [h4] at h3
  simp only [one_smul] at h3
  have h5 : ∀ r : M, r = x → (⟨r, w r (g.exp ⟨x, t • w x y⟩)⟩ : TangentBundle 𝓘(ℝ, E) M) =
      ⟨x, w x (g.exp ⟨x, t • w x y⟩)⟩ := by rintro r rfl; rfl
  rw [h5 _ (by rw [zero_smul]; exact (exp_zero hg x).2)] at h3
  exact eq_of_heq (TotalSpace.mk.inj h3).2

/-- The set `w x '' V` of the initial velocities is star-shaped about `0`. -/
theorem starConvex_image (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) {x : M} (hx : x ∈ V) :
    StarConvex ℝ 0 ((fun y ↦ (w x y : E)) '' V) := by
  rw [starConvex_zero_iff]
  rintro _ ⟨y, hy, rfl⟩ t h0 h1
  exact ⟨_, h.exp_smul_mem x hx y hy t ⟨h0, h1⟩, h.smul hg hx hy ⟨h0, h1⟩⟩

omit [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M] [T2Space M] in
/-- The initial velocity determines the end point. -/
theorem injOn (h : g.IsConvexNormal m V w) {x : M} (hx : x ∈ V) : InjOn (w x) V :=
  fun y hy z hz hyz ↦ by
  rw [← (h.exp_eq x hx y hy).2, hyz, (h.exp_eq x hx z hz).2]

omit [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M] [T2Space M] in
/-- The velocity at the end: the geodesic from `x` to `y` in `V` reaches `y` with the velocity `-w y x`. -/
theorem velocityOn_one (h : g.IsConvexNormal m V w) {γ : ℝ → M}
    (hγ : g.IsGeodesicOn γ (Icc 0 1)) (hγV : MapsTo γ (Icc 0 1) V) :
    velocityOn γ (Icc 0 1) 1 = -w (γ 1) (γ 0) := by
  have hJ : (fun s : ℝ ↦ -1 * s + 1) ⁻¹' Icc 0 1 = Icc 0 1 := by
    ext s
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h1 := hγ.comp_affine (-1) 1
  have h2 := velocityOn_comp_affine hγ uniqueDiffOn_Icc_zero_one (-1) 1 (s := 0) (by simp)
    (by rw [hJ]; exact uniqueDiffOn_Icc_zero_one 0 (by simp))
  rw [hJ] at h1 h2
  have h3 := h.velocity_eq _ h1 fun s hs ↦ hγV (by rw [← hJ] at hs; exact hs)
  rw [h3] at h2
  have h4 : ∀ r s : ℝ, r = 1 → s = 0 → (w (γ r) (γ s) : E) = (-1 : ℝ) • (velocityOn γ (Icc 0 1) r : E) →
      (velocityOn γ (Icc 0 1) 1 : E) = -(w (γ 1) (γ 0) : E) := by
    rintro r s rfl rfl h5
    rw [h5, neg_one_smul, neg_neg]
  exact h4 _ _ (by simp) (by simp) h2

/-- A geodesic of `V` with its ends in a smaller convex set `V'` stays in `V'`. -/
theorem mapsTo (h : g.IsConvexNormal m V w) (h' : g.IsConvexNormal m V' w) (hg : g.IsCkMetric 2)
    {γ : ℝ → M} (hγ : g.IsGeodesicOn γ (Icc 0 1)) (hγV : MapsTo γ (Icc 0 1) V) (h0 : γ 0 ∈ V')
    (h1 : γ 1 ∈ V') : MapsTo γ (Icc 0 1) V' := fun t ht ↦ by
  rw [h.eq_exp hg hγ hγV ht]
  exact h'.exp_smul_mem _ h0 _ h1 t ht

end IsConvexNormal

/-! ### Chart balls -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : E ≃L[ℝ] H)
  {e : OpenPartialHomeomorph M E}

omit [IsManifold 𝓘(ℝ, E) 1 M] [ChartedSpace E M] in
/-- The points of the chart `e` whose coordinates are in the ball `B(p, r)` of the Hilbert norm
`y ↦ ‖L y‖`. -/
def chartBall (e : OpenPartialHomeomorph M E) (p : E) (r : ℝ) : Set M :=
  e.source ∩ e ⁻¹' (L ⁻¹' _root_.Metric.ball (L p) r)

omit [IsManifold 𝓘(ℝ, E) 1 M] [ChartedSpace E M] in
theorem isOpen_chartBall (e : OpenPartialHomeomorph M E) (p : E) (r : ℝ) :
    IsOpen (chartBall L e p r) := e.isOpen_inter_preimage (isOpen_hilbertBall L p r)

omit [IsManifold 𝓘(ℝ, E) 1 M] [ChartedSpace E M] in
/-- A chart ball is the image of a convex set of the target of the chart. -/
theorem chartBall_eq_image {p : E} {r : ℝ} (h : L ⁻¹' _root_.Metric.ball (L p) r ⊆ e.target) :
    chartBall L e p r = e.symm '' (L ⁻¹' _root_.Metric.ball (L p) r) :=
  (e.symm_image_eq_source_inter_preimage h).symm

omit [IsManifold 𝓘(ℝ, E) 1 M] [ChartedSpace E M] in
/-- A chart ball is connected. -/
theorem isConnected_chartBall {p : E} {r : ℝ} (hr : 0 < r)
    (h : L ⁻¹' _root_.Metric.ball (L p) r ⊆ e.target) : IsConnected (chartBall L e p r) := by
  rw [chartBall_eq_image L h]
  exact ((convex_hilbertBall L p r).isConnected ⟨p, _root_.Metric.mem_ball_self hr⟩).image _
    (e.continuousOn_symm.mono h)

/-! ### Whitehead's theorem -/

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem coordVec_dsymm (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M} (hx : x ∈ e.source)
    (v : E) : coordVec e (⟨x, dsymm e (e x) v⟩ : TangentBundle 𝓘(ℝ, E) M) = (e x, v) := by
  have h := dchart_comp_dsymm he (e.map_source hx)
  rw [e.left_inv hx] at h
  exact Prod.ext rfl (congrArg (fun A : E →L[ℝ] E ↦ A v) h)

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- A map into the tangent bundle, given by its coordinates in a chart, is C^m. -/
theorem contMDiffOn_tangentBundle_of_chart {k : ℕ∞ω} (hmk : m + 1 ≤ k) [IsManifold 𝓘(ℝ, E) k M]
    [IsManifold 𝓘(ℝ, E) 1 M] (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M) {S : Set (M × M)}
    (hS : ∀ p ∈ S, p.1 ∈ e.source ∧ p.2 ∈ e.source) {f : E × E → E} {T : Set (E × E)}
    (hf : ContDiffOn ℝ m f T) (hST : ∀ p ∈ S, (e p.1, e p.2) ∈ T) :
    ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent m
      (fun p : M × M ↦ (⟨p.1, dsymm e (e p.1) (f (e p.1, e p.2))⟩ : TangentBundle 𝓘(ℝ, E) M)) S := by
  have hm : m ≤ k := le_self_add.trans hmk
  have h1 := (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffOn_tangentMapWithin hmk
    e.open_target.uniqueMDiffOn
  have he1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) m e e.source :=
    (contMDiffOn_of_mem_maximalAtlas he).of_le hm
  have h2 : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) m (fun p : M × M ↦ e p.1) S :=
    he1.comp contMDiffOn_fst fun p hp ↦ (hS p hp).1
  have h3 : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) m (fun p : M × M ↦ e p.2) S :=
    he1.comp contMDiffOn_snd fun p hp ↦ (hS p hp).2
  have h4 : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) m (fun p : M × M ↦ f (e p.1, e p.2)) S :=
    hf.contMDiffOn.comp (h2.prodMk_space h3) hST
  have h4' := h2.prodMk h4
  rw [chartedSpaceSelf_prod] at h4'
  have h5 := (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, E)) (n := m)).comp_contMDiffOn
    h4'
  refine (h1.comp h5 fun p hp ↦ e.map_source (hS p hp).1).congr fun p hp ↦ ?_
  have h6 : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm e.target (e p.1) = dsymm e (e p.1) :=
    mfderivWithin_of_isOpen e.open_target (e.map_source (hS p hp).1)
  have h7 : ∀ r : M, r = p.1 → (⟨p.1, dsymm e (e p.1) (f (e p.1, e p.2))⟩ : TangentBundle 𝓘(ℝ, E) M) =
      ⟨r, dsymm e (e p.1) (f (e p.1, e p.2))⟩ := by rintro r rfl; rfl
  rw [h7 _ (e.left_inv (hS p hp).1), ← h6]
  rfl

/-- A geodesic over `[0, 1]` that stays in the chart `e` is given by `expIn e`. -/
theorem IsGeodesicOn.eq_expIn [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M] (hg : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {γ : ℝ → M} (h : g.IsGeodesicOn γ (Icc 0 1))
    (hs : MapsTo γ (Icc 0 1) e.source) :
    (e (γ 0), velocityIn e γ (Icc 0 1) 0) ∈ g.expDomainIn e ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      g.expIn e (e (γ 0), t • velocityIn e γ (Icc 0 1) 0) = e (γ t) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have he2 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) he
  have h1 := (isGeodesicOn_iff_isGeodesicIn (hg.of_le (by norm_num)) he2 uniqueDiffOn_Icc_zero_one
    hs).1 h
  have h2 := fun t ht ↦ h1.eq_geodesicFlowIn hg he ordConnected_Icc uniqueDiffOn_Icc_zero_one
    (left_mem_Icc.2 zero_le_one) (t := t) ht
  refine ⟨(h2 1 (right_mem_Icc.2 zero_le_one)).1, fun t ht ↦ ?_⟩
  rw [expIn_smul hg he (h2 t ht).1, (h2 t ht).2]

section Whitehead

variable [g.IsStrong] {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k M] (h : g.IsCkMetric n)
include hm hmn hk h

/-- **Whitehead's theorem.** Let `x₀` be in the source of a chart `e` and let `U` be a neighbourhood of
`x₀`. There are a chart ball `V = B(x₀, R)` in `U` and `w`, such that every chart ball contained in `V`, of
any centre, and `V` itself, is convex for the geodesics, with `w`. -/
theorem exists_isConvexNormal_chartBall [T2Space M] (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M)
    {x₀ : M} (hx₀ : x₀ ∈ e.source) {U : Set M} (hU : U ∈ 𝓝 x₀) :
    ∃ R > 0, ∃ w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x,
      L ⁻¹' _root_.Metric.ball (L (e x₀)) R ⊆ e.target ∧ x₀ ∈ chartBall L e (e x₀) R ∧
      chartBall L e (e x₀) R ⊆ U ∧ g.IsConvexNormal m (chartBall L e (e x₀) R) w ∧
      ∀ p r, L ⁻¹' _root_.Metric.ball (L p) r ⊆ L ⁻¹' _root_.Metric.ball (L (e x₀)) R →
        g.IsConvexNormal m (chartBall L e p r) w := by
  obtain ⟨h2, h3⟩ := two_le_three_le hm hmn hk
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le h3
  have he3 := IsManifold.maximalAtlas_subset_of_le h3 he
  have he1 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (1 : ℕ∞ω) ≤ 3) he3
  have hg2 := h.of_le h2
  have hmk : (m : ℕ∞ω) + 1 ≤ k := hmn.trans (le_self_add.trans hk)
  have hmk' : (m : ℕ∞ω) ≤ k := le_self_add.trans hmk
  obtain ⟨R, hR, ρ, hρ, w₀, B, hBdef, hB, h4, h5, h6, h7, h8⟩ := exists_uniform_convex_ball L hm hmn hk h
    he (e.map_source hx₀) ((e.symm.continuousAt (e.map_source hx₀)).preimage_mem_nhds
      (by rwa [e.left_inv hx₀] : U ∈ 𝓝 (e.symm (e x₀))))
  set w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x := fun x y ↦ dsymm e (e x) (w₀ (e x, e y)) with hw
  have hVB : ∀ x ∈ chartBall L e (e x₀) R, x ∈ e.source ∧ e x ∈ B := fun x hx ↦ ⟨hx.1, hBdef ▸ hx.2⟩
  have hBV : ∀ x ∈ e.source, e x ∈ B → x ∈ chartBall L e (e x₀) R := fun x hx hx' ↦
    ⟨hx, by rw [hBdef] at hx'; exact hx'⟩
  -- the exponential map on `V` is the one of the chart
  have hexp : ∀ x ∈ chartBall L e (e x₀) R, ∀ v ∈ _root_.Metric.ball (0 : E) ρ,
      (⟨x, dsymm e (e x) v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain ∧
        g.exp ⟨x, dsymm e (e x) v⟩ = e.symm (g.expIn e (e x, v)) := fun x hx v hv ↦ by
    have h9 := coordVec_dsymm he1 hx.1 v
    have h10 := exp_eq_expIn hg2 he3 (p := ⟨x, dsymm e (e x) v⟩) hx.1
      (by rw [h9]; exact (h4 _ (hVB x hx).2).1 v hv)
    rwa [h9] at h10
  have hsmul : ∀ v ∈ _root_.Metric.ball (0 : E) ρ, ∀ t ∈ Icc (0 : ℝ) 1,
      t • v ∈ _root_.Metric.ball (0 : E) ρ := fun v hv t ht ↦ by
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
  -- convexity, for every ball in `B`
  have hconv : ∀ p r, L ⁻¹' _root_.Metric.ball (L p) r ⊆ B → ∀ x ∈ chartBall L e p r,
      ∀ y ∈ chartBall L e p r, ∀ t ∈ Icc (0 : ℝ) 1,
        g.exp ⟨x, t • w x y⟩ ∈ chartBall L e p r := fun p r hpr x hx y hy t ht ↦ by
    have h9 := hexp x (hBV x hx.1 (hpr hx.2)) _
      (hsmul _ (h5 (e x) (hpr hx.2) (e y) (hpr hy.2)).1 t ht)
    have h10 := h7 p r hpr (e x) hx.2 (e y) hy.2 t ht
    have h11 : (t • w x y : E) = dsymm e (e x) (t • w₀ (e x, e y)) :=
      ((dsymm e (e x)).map_smul t _).symm
    rw [h11, h9.2]
    refine ⟨e.map_target (hB (hpr h10)).2, ?_⟩
    change e (e.symm (g.expIn e (e x, t • w₀ (e x, e y)))) ∈ L ⁻¹' _root_.Metric.ball (L p) r
    rwa [e.right_inv (hB (hpr h10)).2]
  have hV : g.IsConvexNormal m (chartBall L e (e x₀) R) w := by
    refine ⟨isOpen_chartBall L e _ _, fun x hx y hy ↦ ?_, hconv _ _ hBdef.ge, fun γ hγ hγV ↦ ?_,
      contMDiffOn_tangentBundle_of_chart hmk he (fun p hp ↦ ⟨hp.1.1, hp.2.1⟩) h8
        fun p hp ↦ ⟨(hVB _ hp.1).2, (hVB _ hp.2).2⟩, fun x hx ↦ ?_⟩
    · obtain ⟨h9, h10⟩ := h5 (e x) (hVB x hx).2 (e y) (hVB y hy).2
      obtain ⟨h11, h12⟩ := hexp x hx _ h9
      exact ⟨h11, by rw [h12, h10, e.left_inv hy.1]⟩
    · obtain ⟨h9, h10⟩ := hγ.eq_expIn hg2 he3 fun t ht ↦ (hγV ht).1
      have h11 := h6 _ _ h9 fun t ht ↦ by rw [h10 t ht]; exact (hVB _ (hγV ht)).2
      have h12 := h10 1 (by simp)
      rw [one_smul] at h12
      rw [h12] at h11
      have h13 := dsymm_velocityIn he1 (J := Icc 0 1) (hγV (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1)).1
      rw [h11] at h13
      exact h13.symm
    · obtain ⟨-, Φ, h9, h10, h11, h12, h13, h14⟩ := h4 (e x) (hVB x hx).2
      obtain ⟨A, hA⟩ := isInvertible_dchart he1 hx.1
      have hAs : ∀ v, dsymm e (e x) (A v) = v := fun v ↦ by
        have := congrArg (fun T : E →L[ℝ] E ↦ T v) (dsymm_comp_dchart he1 hx.1)
        rw [← hA] at this
        exact this
      have hAs' : ∀ v, A.symm v = dsymm e (e x) v := fun v ↦ by
        rw [← hAs (A.symm v), A.apply_symm_apply]
      have hΦt : ∀ v ∈ Φ.source, Φ v ∈ e.target := fun v hv ↦ by
        rw [h9]
        exact expIn_mem_target hg2 he3 ((h4 _ (hVB x hx).2).1 v (h10 ▸ hv))
      set Θ := (A.toHomeomorph.toOpenPartialHomeomorph.trans Φ).trans e.symm with hΘ
      have hsrc : ∀ v, v ∈ Θ.source ↔ A v ∈ Φ.source := fun v ↦ by
        have : v ∈ Θ.source ↔ (v ∈ (univ : Set E) ∧ A v ∈ Φ.source) ∧ Φ (A v) ∈ e.target := Iff.rfl
        rw [this]
        exact ⟨fun hv ↦ hv.1.2, fun hv ↦ ⟨⟨mem_univ _, hv⟩, hΦt _ hv⟩⟩
      have htgt : ∀ y, y ∈ Θ.target ↔ y ∈ e.source ∧ e y ∈ Φ.target := fun y ↦ by
        have : y ∈ Θ.target ↔ y ∈ e.source ∧ (e y ∈ Φ.target ∧ Φ.symm (e y) ∈ (univ : Set E)) :=
          Iff.rfl
        rw [this]
        exact ⟨fun hy ↦ ⟨hy.1, hy.2.1⟩, fun hy ↦ ⟨hy.1, hy.2, mem_univ _⟩⟩
      have hΘa : ∀ v, Θ v = e.symm (Φ (A v)) := fun _ ↦ rfl
      have hΘs : ∀ y, Θ.symm y = A.symm (Φ.symm (e y)) := fun _ ↦ rfl
      have hE : ∀ v ∈ Θ.source, (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain ∧
          g.exp ⟨x, v⟩ = Θ v := fun v hv ↦ by
        have h15 := hexp x hx (A v) (h10 ▸ (hsrc v).1 hv)
        rw [hAs] at h15
        rw [hΘa, h9]
        exact h15
      refine ⟨Θ, ?_, ?_, fun v hv ↦ (hE v hv).2, fun v hv ↦ (hE v hv).1, fun y hy ↦ ?_,
        fun y hy ↦ ?_, ?_, ?_⟩
      · rw [hsrc, map_zero, h10]
        exact _root_.Metric.mem_ball_self hρ
      · rw [starConvex_zero_iff]
        intro v hv t ht0 ht1
        rw [hsrc, h10] at hv ⊢
        rw [map_smul]
        exact hsmul _ hv t ⟨ht0, ht1⟩
      · exact (htgt y).2 ⟨hy.1, h11 (hVB y hy).2⟩
      · rw [hΘs, h12, hAs']
      · have h15 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) m (fun v ↦ Φ (A v)) Θ.source :=
          (h13.comp A.contDiff.contDiffOn fun v hv ↦ (hsrc v).1 hv).contMDiffOn
        exact ((contMDiffOn_symm_of_mem_maximalAtlas he).of_le hmk').comp h15
          fun v hv ↦ hΦt _ ((hsrc v).1 hv)
      · have h15 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) m (fun y ↦ A.symm (Φ.symm y)) Φ.target :=
          (A.symm.contDiff.comp_contDiffOn h14).contMDiffOn
        exact h15.comp (((contMDiffOn_of_mem_maximalAtlas he).of_le hmk').mono
          fun y hy ↦ ((htgt y).1 hy).1) fun y hy ↦ ((htgt y).1 hy).2
  refine ⟨R, hR, w, fun y hy ↦ (hB (hBdef ▸ hy)).2, ⟨hx₀, _root_.Metric.mem_ball_self hR⟩,
    fun y hy ↦ ?_, hV, fun p r hpr ↦ hV.mono (isOpen_chartBall L e p r)
      (fun y hy ↦ ⟨hy.1, hpr hy.2⟩) (hconv p r (hBdef ▸ hpr))⟩
  have h9 := (hB (hVB y hy).2).1
  rwa [mem_preimage, e.left_inv hy.1] at h9

/-- **Whitehead's theorem, with small initial velocities**: given also a neighbourhood `Ω` in `TM` of the zero
vector at `x₀`, the initial velocities `w x y`, for `x, y ∈ V`, are in `Ω`. -/
theorem exists_isConvexNormal_chartBall_small [T2Space M]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M) {x₀ : M} (hx₀ : x₀ ∈ e.source) {U : Set M}
    (hU : U ∈ 𝓝 x₀) {Ω : Set (TangentBundle 𝓘(ℝ, E) M)}
    (hΩ : Ω ∈ 𝓝 (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, E) M)) :
    ∃ R > 0, ∃ w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x,
      L ⁻¹' _root_.Metric.ball (L (e x₀)) R ⊆ e.target ∧ x₀ ∈ chartBall L e (e x₀) R ∧
      chartBall L e (e x₀) R ⊆ U ∧
      (∀ x ∈ chartBall L e (e x₀) R, ∀ y ∈ chartBall L e (e x₀) R,
        (⟨x, w x y⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ Ω) ∧
      ∀ p r, L ⁻¹' _root_.Metric.ball (L p) r ⊆ L ⁻¹' _root_.Metric.ball (L (e x₀)) R →
        g.IsConvexNormal m (chartBall L e p r) w := by
  obtain ⟨R, hR, w, h1, h2, h3, h4, h5⟩ :=
    exists_isConvexNormal_chartBall L hm hmn hk h he hx₀ hU
  have h6 := h4.eventually_mem h2 hΩ
  rw [nhds_prod_eq] at h6
  obtain ⟨N, hN, h7⟩ := mem_prod_self_iff.1 h6
  obtain ⟨r, hr, h8⟩ := exists_hilbertBall_subset L
    ((e.symm.continuousAt (e.map_source hx₀)).preimage_mem_nhds
      (by rwa [e.left_inv hx₀] : N ∈ 𝓝 (e.symm (e x₀))))
  have h9 : L ⁻¹' _root_.Metric.ball (L (e x₀)) (min R r) ⊆ L ⁻¹' _root_.Metric.ball (L (e x₀)) R :=
    preimage_mono (_root_.Metric.ball_subset_ball (min_le_left _ _))
  have h10 : ∀ x ∈ chartBall L e (e x₀) (min R r), x ∈ N := fun x hx ↦ by
    have h11 := h8 (_root_.Metric.ball_subset_ball (min_le_right _ _) hx.2)
    rwa [mem_preimage, e.left_inv hx.1] at h11
  have h0 : 0 < min R r := lt_min hR hr
  exact ⟨min R r, h0, w, h9.trans h1, ⟨hx₀, _root_.Metric.mem_ball_self h0⟩,
    fun x hx ↦ h3 ⟨hx.1, h9 hx.2⟩, fun x hx y hy ↦ h7 (mk_mem_prod (h10 x hx) (h10 y hy)),
    fun p s hp ↦ h5 p s (hp.trans h9)⟩

omit [g.IsStrong] in
/-- **Whitehead's theorem in finite dimension**, for any norm of `E` and without a chart: every point has
arbitrarily small connected open neighbourhoods that are convex for the geodesics. -/
theorem exists_isConvexNormal [FiniteDimensional ℝ E] [T2Space M] {x₀ : M} {U : Set M}
    (hU : U ∈ 𝓝 x₀) : ∃ V ⊆ U, x₀ ∈ V ∧ IsConnected V ∧ ∃ w, g.IsConvexNormal m V w := by
  obtain ⟨R, hR, w, h1, h2, h3, h4, -⟩ := exists_isConvexNormal_chartBall toEuclidean hm hmn hk h
    (IsManifold.chart_mem_maximalAtlas x₀) (mem_chart_source E x₀) hU
  exact ⟨_, h3, h2, isConnected_chartBall _ hR h1, w, h4⟩


end Whitehead

/-- **Exactly one geodesic inside, on a manifold that need not be Hausdorff**: there is a chart ball
`V = B(x₀, R)` in `U` such that, for every chart ball `V' ⊆ V`, of any centre, two points of `V'` are joined by
a geodesic over `[0, 1]` that stays in `V'`, and it is the only one that stays in `V`. A chart ball is open
(`isOpen_chartBall`), and connected if it has a positive radius (`isConnected_chartBall`). -/
theorem exists_chartBall_existsUnique_geodesic [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M]
    (hg : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {x₀ : M}
    (hx₀ : x₀ ∈ e.source) {U : Set M} (hU : U ∈ 𝓝 x₀) :
    ∃ R > 0, L ⁻¹' _root_.Metric.ball (L (e x₀)) R ⊆ e.target ∧ chartBall L e (e x₀) R ⊆ U ∧
      ∀ p r, L ⁻¹' _root_.Metric.ball (L p) r ⊆ L ⁻¹' _root_.Metric.ball (L (e x₀)) R →
        ∀ x ∈ chartBall L e p r, ∀ y ∈ chartBall L e p r,
          ∃ γ : ℝ → M, (g.IsGeodesicOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) (chartBall L e p r) ∧
            γ 0 = x ∧ γ 1 = y) ∧
            ∀ γ' : ℝ → M, g.IsGeodesicOn γ' (Icc 0 1) →
              MapsTo γ' (Icc 0 1) (chartBall L e (e x₀) R) → γ' 0 = x → γ' 1 = y →
                EqOn γ' γ (Icc 0 1) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have he2 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) he
  obtain ⟨R, hR, ρ, hρ, w, B, rfl, hB, h4, h5, h6, h7, -⟩ := exists_uniform_convex_ball L (m := 1)
    one_ne_zero (n := 2) (k := 3) (by norm_num) (by norm_num) hg
    he (e.map_source hx₀) ((e.symm.continuousAt (e.map_source hx₀)).preimage_mem_nhds
      (by rwa [e.left_inv hx₀] : U ∈ 𝓝 (e.symm (e x₀))))
  refine ⟨R, hR, fun y hy ↦ (hB hy).2, fun y hy ↦ ?_, fun p r hpr x hx y hy ↦ ?_⟩
  · have h9 := (hB hy.2).1
    rwa [mem_preimage, e.left_inv hy.1] at h9
  · obtain ⟨h9, h10⟩ := h5 (e x) (hpr hx.2) (e y) (hpr hy.2)
    have hD := (h4 (e x) (hpr hx.2)).1 _ h9
    have h11 := h7 p r hpr (e x) hx.2 (e y) hy.2
    refine ⟨fun t ↦ e.symm (g.expIn e (e x, t • w (e x, e y))),
      ⟨((isGeodesicIn_expIn hg he _ _).mono fun s hs ↦ smul_mem_expDomainIn hg he hs hD).isGeodesicOn
        (hg.of_le (by norm_num)) he2, fun t ht ↦ ⟨e.map_target (hB (hpr (h11 t ht))).2, ?_⟩, ?_, ?_⟩, ?_⟩
    · change e (e.symm (g.expIn e (e x, t • w (e x, e y)))) ∈ L ⁻¹' _root_.Metric.ball (L p) r
      rw [e.right_inv (hB (hpr (h11 t ht))).2]
      exact h11 t ht
    · change e.symm (g.expIn e (e x, (0 : ℝ) • _)) = x
      rw [zero_smul, expIn_zero hg he (e.map_source hx.1), e.left_inv hx.1]
    · change e.symm (g.expIn e (e x, (1 : ℝ) • _)) = y
      rw [one_smul, h10, e.left_inv hy.1]
    · rintro γ' h12 h13 rfl rfl t ht
      obtain ⟨h14, h15⟩ := h12.eq_expIn hg he fun t ht ↦ (h13 ht).1
      have h16 := h6 _ _ h14 fun t ht ↦ by rw [h15 t ht]; exact (h13 ht).2
      have h17 := h15 1 (by simp)
      rw [one_smul] at h17
      rw [h17] at h16
      change γ' t = e.symm (g.expIn e (e (γ' 0), t • w (e (γ' 0), e (γ' 1))))
      rw [← h16, h15 t ht, e.left_inv (h13 ht).1]

end Metric

/-! ### Vector spaces -/

/-- The identity is a chart of a vector space, of any class. -/
theorem refl_mem_maximalAtlas {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ∞ω) :
    OpenPartialHomeomorph.refl E ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n E :=
  chartAt_self_eq (H := E) (x := 0) ▸ IsManifold.chart_mem_maximalAtlas (0 : E)

/-- A C^m field of vectors along `V × V` in a vector space, as a map to the tangent bundle. -/
theorem contMDiffOn_tangent_of_contDiffOn {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} {f : E × E → E} {S : Set (E × E)} (hf : ContDiffOn ℝ m f S) :
    ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent m
      (fun p : E × E ↦ (⟨p.1, f p⟩ : TangentBundle 𝓘(ℝ, E) E)) S := by
  have h := Metric.contMDiffOn_tangentBundle_of_chart (m := m) (k := m + 1) le_rfl
    (refl_mem_maximalAtlas (E := E) (m + 1)) (S := S) (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩) hf
    fun _ hp ↦ hp
  refine h.congr fun p _ ↦ ?_
  have h1 : Metric.dsymm (OpenPartialHomeomorph.refl E) p.1 = .id ℝ E := mfderiv_id
  change _ = (⟨p.1, Metric.dsymm (OpenPartialHomeomorph.refl E) p.1 (f p)⟩ : TangentBundle 𝓘(ℝ, E) E)
  rw [h1]
  rfl

end Lorentz
