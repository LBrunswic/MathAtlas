import GX.Lorentz.GraphReplace
import GX.Lorentz.RadialGraph
import GX.Lorentz.ParticleChart
import GX.Lorentz.CylindricalBasis

/-!
# BBS § 7.2, research: a slice made flat near a point of a particle, and its cylindrical tubes in the chart into `𝒫_θ`

Target `T-bbs-s7-slice-flat` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N69 § 3, « In `M` »). No ledger label is marked: this is a step towards
`bbscor:hs_sphere_lemma_surgery_key_spacetime` (`colI_v1.tex` l.3042–3050). **0 `sorry`**, standard axioms only.

> `C = {|t| < δ, σ < r}` in a chart `M → 𝒫_θ` which is an isometry of record at `p`, which asks for
> `S± = {t = ±δ}` there. […] so first `S₀` is made flat near `p`: a surface `S₀′`, equal to `S₀` off a small
> ball, equal to `{t = 0}` near `p`. (N69 § 3)

`σ` (`GX.SphHemiCone.rad`) is the distance to the apex of `SphHemiCone θ`, `𝒫_θ = ℝ × SphHemiCone θ`.

## Main declarations

* **`GX.SliceFlat.exists_slice_flat`**, the target. `exists_slice_flat_of_isSided`: the same for a surface given
  with two sides, `A` any singular structure at κ = −1; also `h p = p`, `h` is vertical, `h(P)`, `h(F)` are the
  sides of `h(S)`.
* **`GX.SliceFlat.exists_flat_cylinders`**: `M` σ-compact, `S₀` space-like of record, acausal and achronal, `g` an
  isometry of record into `𝒫_θ`, `g p = (t₀, apex)`: a flat slice `S₀′`, and for all `0 < δ < r ≤ r₀` slices `S±`, equal to `{t = t₀ ± δ}` in `g` near `p`, with
  `GX.SliceFlat.IsFlatCylinder`: the tube `C = particleTube g t₀ δ r = g⁻¹{|t − t₀| < δ, σ < r}` is cylindrical at `p`
  with these `S±`, `g(C)` is the whole of `{|t − t₀| < δ, σ < r}`, and `C ∩ I^±(p) = C ∩ {±(t − t₀) > σ}`, `I^±(p)`
  in all of `M`. `exists_flat_cylinders_of_isCauchySurfaceFor`: `S₀` a Cauchy surface of record with countably many components.
* `isFlatCylinder_of_isSlicePair`: the tube for a flat slice and `S±` given.
* `mem_Iplus_iff_of_mem_chartTube`, `mem_Iminus_iff_of_mem_chartTube`: the future and the past of `p` in all of `M`,
  on the tube about any strict graph, in any static chart, between two sided surfaces.
* The bijection off the cones: `IsFlatCylinder.exists_homeo`, from an embedding of record onto
  `{|t − t₀| < δ, σ < r, |t − t₀| ≤ σ}`; by `isEmbeddingOn_inverse` and `exists_homeo_of_embedding_of_isIso`.
* `flatFun`: the function; `exists_params`, `flatFun_strict`, `flatFun_of_le`, `flatFun_eq_self`.
* **Instances**: `exists_slice_flat_instance` (the surface `{t = σ/2}` of `𝒫_θ`, which is flat on no ball; the
  hypotheses of `exists_slice_flat` and of `exists_flat_cylinders`), `exists_flat_cylinders_instance` (a Cauchy
  surface, not compact, of `ℝ × HypPlaneCone θ`).

## The proof

One replacement (`GX.GraphReplace.exists_graph_replace`) instead of the two of N69 § 3. Let `S = {t = f}`,
`f(apex) = b`. On the annulus `R/2 ≤ σ ≤ R`, compact, `σ − |f − b| ≥ μ > 0`. The new function is
`m_τ(M_τ(f, L), U)`, `M_τ`, `m_τ` the `C¹` maximum and minimum, `U = b + k·softPos τ (σ − 2τ)`,
`L = b + 2τ − k·softPos τ (σ − 2τ)`. For `σ ≤ τ`, `f ≤ b + τ`, `L = b + 2τ`, `U = b`, and the value is exactly `b`; on the
annulus, `k` close to `1` and `τ` small, `L ≤ f − τ` and `U ≥ f + τ`, and the value is exactly `f`. The slope is
`< 1` at the regular points (`HasSlopeLT.cmax`, `HasSlopeLT.cmin`); on the line only strictness is asked.

## Hypothesis checklist

| the target | here |
|---|---|
| `A` a Hausdorff particle structure at κ = −1 | ✓; ⚠ weakened in `exists_slice_flat_of_isSided`: `T2Space M` only |
| `C` its Causality of record | ✓ any `C` with `C.toPrecausality = A.precausality` |
| `S` a space-like surface of record, acausal and achronal | ✓; no compactness, not Cauchy |
| `p ∈ S` singular | ✓ |
| `e` a static chart about the line of `p` over `SphHemiCone α`, `S` a strict graph at `p` | ✓ `IsStaticChart`, `IsGraphAt`; for a chart into `𝒫_θ` both are theorems (`GX.ParticleChart`) |
| `h` a homeomorphism, the identity off a compact subset of `O`, keeping the singular set | ✓ |
| `S′ = h(S)` space-like of record, acausal, achronal, `p ∈ S′` | ✓ |
| `S′ = {t = t(p)}` over the ball of radius `ρ` | ✓ on the ball of radius `ρ` of `ℝ × SphHemiCone α` about `e p`; see (a) |
| (cylinders) `S₀` | ✓ space-like of record, acausal, achronal, `M` σ-compact; or Cauchy with countably many components, as for `GX.SlicePushOffSeq` |
| (cylinders) `δ < r`, both small | ✓ all `0 < δ < r ≤ r₀`, one `r₀` |

## SCOPE (disclosed)

* **(a) « Over the ball »** is for the points of the chart with `|t − t(p)| < ρ`, `σ < ρ`. Outside that ball `S′` may have
  other points over the same base points only where the vertical segment down or up to `{t = t(p)}` leaves the target:
  otherwise the two points are chronologically related, and `S′` is achronal (argued here, not stated).
* **(b) Not claimed**: that `S₀′`, `S₋`, `S₊` are Cauchy surfaces, when `S₀` is one; `IsCylindrical` does not ask it.
* **(c) `I^±(p) ∩ C`** needs `S₋` and `S₊`: in `M` alone `I⁺(p)` may meet the source outside `{t − t₀ > σ}`.
* **(d) `p` is on a particle.** At a regular point nothing is stated.
* **(e) Not here**: the cylinder about the vertex of `e(Σ)`, and the corollary.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin,
through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric
open GX.SingularChartStructure GX.SlicePush GX.SlicePushOff GX.RadialGraph GX.GraphReplace

namespace GX.SliceFlat

/-! ## 1. The function, flat near the centre -/

section Fun

variable {X : Type} [MetricSpace X]

/-- The upper barrier `b + k · softPos τ (s − 2τ)`: `b` for `s ≤ τ`, of slope `k` for `s ≥ 3τ`. -/
def lid (τ k b s : ℝ) : ℝ := b + k * softPos τ (s - 2 * τ)

/-- **The flattened function**: `m_τ (M_τ (f, 2b + 2τ − lid), lid)`, `lid` a function of the distance to
`a`; the lower barrier is `b + 2τ` for `d(y, a) ≤ τ`. -/
def flatFun (τ k b : ℝ) (f : X → ℝ) (a y : X) : ℝ :=
  cmin τ (cmax τ (f y) (lid τ (-k) (b + 2 * τ) (dist y a))) (lid τ k b (dist y a))

variable {τ k b : ℝ}

theorem contDiff_lid (hτ : 0 < τ) (k b : ℝ) : ContDiff ℝ 1 (lid τ k b) :=
  contDiff_const.add (contDiff_const.mul ((contDiff_softPos hτ).comp (contDiff_id.sub contDiff_const)))

theorem abs_deriv_lid_lt (hτ : 0 < τ) (hk : |k| < 1) (b s : ℝ) : |deriv (lid τ k b) s| < 1 := by
  have h : HasDerivAt (lid τ k b) (k * (softWeight τ (s - 2 * τ) * 1)) s := by
    have h1 := (hasDerivAt_softPos hτ (s - 2 * τ)).comp s ((hasDerivAt_id s).sub_const (2 * τ))
    exact (h1.const_mul k).const_add b
  rw [h.deriv, mul_one, abs_mul]
  obtain ⟨h0, h1⟩ := softWeight_mem hτ (s - 2 * τ)
  rw [abs_of_nonneg h0]
  nlinarith [abs_nonneg k]

theorem lid_of_le (hτ : 0 < τ) (k b : ℝ) {s : ℝ} (h : s ≤ τ) : lid τ k b s = b := by
  rw [lid, softPos_of_le hτ (by linarith), mul_zero, add_zero]

theorem lid_strict (hτ : 0 < τ) (hk : |k| < 1) (b : ℝ) {a y y' : X} (h : y ≠ y') :
    |lid τ k b (dist y a) - lid τ k b (dist y' a)| < dist y y' :=
  abs_comp_dist_sub_lt (R := max (dist y a) (dist y' a) + 1)
    (contDiff_lid hτ k b).continuous.continuousOn
    (fun s _ => ⟨(contDiff_lid hτ k b).differentiable one_ne_zero s, abs_deriv_lid_lt hτ hk b s⟩)
    (by rw [mem_ball]; linarith [le_max_left (dist y a) (dist y' a)])
    (by rw [mem_ball]; linarith [le_max_right (dist y a) (dist y' a)]) h

/-- **The flattened function is strict where `f` is.** -/
theorem flatFun_strict (hτ : 0 < τ) (hk : |k| < 1) (b : ℝ) {f : X → ℝ} {a y y' : X}
    (h : |f y - f y'| < dist y y') (hne : y ≠ y') :
    |flatFun τ k b f a y - flatFun τ k b f a y'| < dist y y' :=
  abs_cmin_sub_lt hτ (f := fun y => cmax τ (f y) (lid τ (-k) (b + 2 * τ) (dist y a)))
    (g := fun y => lid τ k b (dist y a))
    (abs_cmax_sub_lt hτ (g := fun y => lid τ (-k) (b + 2 * τ) (dist y a)) h
      (lid_strict hτ (by rwa [abs_neg]) _ hne)) (lid_strict hτ hk _ hne)

/-- **It is flat on the ball of radius `τ`.** -/
theorem flatFun_of_le (hτ : 0 < τ) {f : X → ℝ} {a y : X} (h : dist y a ≤ τ) (hf : f y ≤ b + τ) :
    flatFun τ k b f a y = b := by
  have h1 : cmax τ (f y) (b + 2 * τ) = b + 2 * τ := by
    rw [cmax_eq_max hτ (by rw [abs_sub_comm]; exact (by linarith : τ ≤ _).trans (le_abs_self _)),
      max_eq_right (by linarith)]
  rw [flatFun, lid_of_le hτ _ _ h, lid_of_le hτ _ _ h, h1,
    cmin_eq_min hτ (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith),
    min_eq_right (by linarith)]

/-- **It is `f` where the two barriers are at distance `τ` from `f`.** -/
theorem flatFun_eq_self (hτ : 0 < τ) {f : X → ℝ} {a y : X}
    (h1 : lid τ (-k) (b + 2 * τ) (dist y a) + τ ≤ f y) (h2 : f y + τ ≤ lid τ k b (dist y a)) :
    flatFun τ k b f a y = f y := by
  rw [flatFun, cmax_eq_max hτ ((by linarith : τ ≤ _).trans (le_abs_self _)),
    max_eq_left (by linarith),
    cmin_eq_min hτ (by rw [abs_sub_comm]; exact (by linarith : τ ≤ _).trans (le_abs_self _)),
    min_eq_left (by linarith)]

/-- **The choice of `τ` and `k`**: `f` strict on a ball of centre `a` that contains the compact
`closedBall a R`. On the annulus `R/2 ≤ d(y, a) ≤ R` the difference `d(y, a) − |f y − f a|` is at least some
`μ > 0`; `τ ≤ μ/10` and `(1 − k) R ≤ μ/2` put both barriers off `f` there. -/
theorem exists_params {f : X → ℝ} {a : X} {ρ R : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    (hK : IsCompact (closedBall a R))
    (hf : ∀ y ∈ ball a ρ, ∀ y' ∈ ball a ρ, y ≠ y' → |f y - f y'| < dist y y') :
    ∃ τ k : ℝ, 0 < τ ∧ τ < R / 2 ∧ |k| < 1 ∧
      ∀ y, R / 2 ≤ dist y a → dist y a ≤ R → flatFun τ k (f a) f a y = f y := by
  have hsub : closedBall a R ⊆ ball a ρ := closedBall_subset_ball hRρ
  have hfc : ContinuousOn f (ball a ρ) := lipschitz_of_strict hf
  obtain ⟨μ, hμ, hμR, hann⟩ : ∃ μ > 0, μ ≤ R ∧ ∀ y, R / 2 ≤ dist y a → dist y a ≤ R →
      |f y - f a| ≤ dist y a - μ := by
    set N : Set X := closedBall a R ∩ {y | R / 2 ≤ dist y a} with hN
    have hNc : IsCompact N := hK.inter_right (isClosed_le continuous_const (by fun_prop))
    have hc : ContinuousOn (fun y => dist y a - |f y - f a|) N :=
      (by fun_prop : Continuous fun y : X => dist y a).continuousOn.sub
        ((hfc.mono (inter_subset_left.trans hsub)).sub continuousOn_const).abs
    rcases N.eq_empty_or_nonempty with he | hne
    · exact ⟨R, hR, le_rfl, fun y h1 h2 => by
        have h3 : y ∈ N := ⟨h2, h1⟩
        rw [he] at h3
        exact absurd h3 (notMem_empty y)⟩
    · obtain ⟨y₀, ⟨h1, h2⟩, hmin⟩ := hNc.exists_isMinOn hne hc
      have hy₀ : y₀ ≠ a := fun h => by
        rw [h, mem_setOf_eq, dist_self] at h2; linarith
      have hpos := hf y₀ (hsub h1) a (hsub (mem_closedBall_self hR.le)) hy₀
      refine ⟨min R (dist y₀ a - |f y₀ - f a|), lt_min hR (by linarith), min_le_left _ _,
        fun y h3 h4 => ?_⟩
      have := hmin (⟨h4, h3⟩ : y ∈ N)
      simp only [mem_setOf_eq] at this
      linarith [min_le_right R (dist y₀ a - |f y₀ - f a|)]
  have hq : μ / (2 * R) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hq0 : 0 < μ / (2 * R) := by positivity
  refine ⟨μ / 10, 1 - μ / (2 * R), by positivity, by linarith, by rw [abs_lt]; constructor <;> linarith,
    fun y h1 h2 => ?_⟩
  have h3 := abs_le.1 (hann y h1 h2)
  have hs := (softPos_mem (by positivity : 0 < μ / 10) (dist y a - 2 * (μ / 10))).1
  have hs' := (le_max_left _ _).trans hs
  have hkR : μ / (2 * R) * dist y a ≤ μ / 2 := by
    calc μ / (2 * R) * dist y a ≤ μ / (2 * R) * R := by gcongr
      _ = μ / 2 := by field_simp
  have hm : (1 - μ / (2 * R)) * (dist y a - 2 * (μ / 10)) ≤
      (1 - μ / (2 * R)) * softPos (μ / 10) (dist y a - 2 * (μ / 10)) :=
    mul_le_mul_of_nonneg_left hs' (by linarith)
  have hm' : dist y a - μ / 2 - 2 * (μ / 10) ≤ (1 - μ / (2 * R)) * (dist y a - 2 * (μ / 10)) := by
    nlinarith
  exact flatFun_eq_self (by positivity) (by rw [lid]; linarith [h3.1]) (by rw [lid]; linarith [h3.2])

end Fun

/-! ## 2. The slice made flat at a point of a particle -/

section Flat

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {α : ℝ} [Fact (0 < α)] {e : OpenPartialHomeomorph M (ℝ × SphHemiCone α)} {S P F O : Set M} {p : M}
  {f : SphHemiCone α → ℝ} {ρ₀ : ℝ}

/-- **A sided surface made flat near a point `p` of a particle.** `M` Hausdorff, `C` a Causality of record of
`A`, any singular structure at κ = −1; `e` a static chart about the line of `p`, over `SphHemiCone α`; `S` a
space-like surface of record with sides `P`, `F`, near `p ∈ S` a strict graph in `e`; `O` a neighbourhood of `p`.
There are a homeomorphism `h` of `M`, the identity off a compact `K` in `O` and in the source, keeping the
singular set, vertical in `e`, `h p = p`, and `ρ > 0`, such that `h(S)` is a space-like surface of record with
the sides `h(P)`, `h(F)`, the union `P ∪ S ∪ F` being unchanged, and is `{t = t(p)}` on the ball of radius `ρ` about
`e p` (`IsGraphAt` with a constant function). -/
theorem exists_slice_flat_of_isSided [T2Space M] (hC : C.toPrecausality = A.precausality)
    (hchart : IsStaticChart A e SphHemiCone.apex (fun y => Real.tan (SphHemiCone.rad y)) 0)
    (hs : IsSided C S P F) (hSs : A.IsSpacelikeSurface S) (hpe : p ∈ e.source) (hpS : p ∈ S)
    (hps : p ∈ A.sing) (hg : IsGraphAt e S p f ρ₀) (hO : O ∈ 𝓝 p) :
    ∃ (h : M ≃ₜ M) (K : Set M) (ρ : ℝ), IsCompact K ∧ K ⊆ O ∧ K ⊆ e.source ∧ (∀ z ∉ K, h z = z) ∧
      (∀ z, h z ∈ A.sing ↔ z ∈ A.sing) ∧
      (∀ z ∈ e.source, h z ∈ e.source ∧ (e (h z)).2 = (e z).2) ∧ h p = p ∧
      A.IsSpacelikeSurface (h '' S) ∧ IsSided C (h '' S) (h '' P) (h '' F) ∧
      h '' P ∪ h '' S ∪ h '' F = P ∪ S ∪ F ∧ p ∈ h '' S ∧
      IsGraphAt e (h '' S) p (fun _ => (e p).1) ρ := by
  have ha : (e p).2 = SphHemiCone.apex := hchart.snd_eq p hpe hps
  have hfa : f (e p).2 = (e p).1 := (CylindricalCaps.fst_eq hg hpe hpS).symm
  obtain ⟨hρ₀, htar, hgr, hstr⟩ := hg
  have h1 : e.symm ⁻¹' O ∈ 𝓝 (e p) := by
    have hc := e.continuousAt_symm (e.map_source hpe)
    rw [ContinuousAt, e.left_inv hpe] at hc
    exact hc hO
  obtain ⟨σ, hσ, hσO⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨R, hR, hRρ, hRσ, hRπ⟩ : ∃ R > 0, R < ρ₀ ∧ R < σ ∧ R < Real.pi / 2 :=
    ⟨min (min ρ₀ σ) (Real.pi / 2) / 2, by have := Real.pi_pos; positivity, by
      have := min_le_left (min ρ₀ σ) (Real.pi / 2); have := min_le_left ρ₀ σ
      have : 0 < min (min ρ₀ σ) (Real.pi / 2) := by have := Real.pi_pos; positivity
      linarith, by
      have := min_le_left (min ρ₀ σ) (Real.pi / 2); have := min_le_right ρ₀ σ
      have : 0 < min (min ρ₀ σ) (Real.pi / 2) := by have := Real.pi_pos; positivity
      linarith, by
      have := min_le_right (min ρ₀ σ) (Real.pi / 2)
      have : 0 < min (min ρ₀ σ) (Real.pi / 2) := by have := Real.pi_pos; positivity
      linarith⟩
  have hK : IsCompact (closedBall (e p).2 R) := by
    rw [ha]; exact SphHemiCone.isCompact_closedBall_apex hRπ
  obtain ⟨τ, k, hτ, hτR, hk, hoff⟩ := exists_params hR hRρ hK hstr
  rw [hfa] at hoff
  set g : SphHemiCone α → ℝ := flatFun τ k (e p).1 f (e p).2 with hgdef
  have hsub : ball (e p).2 R ⊆ ball (e p).2 ρ₀ := ball_subset_ball hRρ.le
  have hsub' : ball (e p) R ⊆ ball (e p) ρ₀ := ball_subset_ball hRρ.le
  have hstr' : ∀ y ∈ ball (e p).2 R, ∀ y' ∈ ball (e p).2 R, y ≠ y' → |f y - f y'| < dist y y' :=
    fun y hy y' hy' => hstr y (hsub hy) y' (hsub hy')
  have hgstr : ∀ y ∈ ball (e p).2 R, ∀ y' ∈ ball (e p).2 R, y ≠ y' → |g y - g y'| < dist y y' :=
    fun y hy y' hy' hne => flatFun_strict hτ hk _ (hstr' y hy y' hy' hne) hne
  have hflat : ∀ y, dist y (e p).2 < τ → g y = (e p).1 := fun y hy => by
    refine flatFun_of_le hτ hy.le ?_
    by_cases hya : y = (e p).2
    · rw [hya, hfa]; linarith
    · have := hstr' y (by rw [mem_ball]; linarith) _ (mem_ball_self hR) hya
      rw [hfa] at this
      linarith [(abs_lt.1 this).2]
  have hval : ∀ u : SphHemiCone α → ℝ, u (e p).2 = (e p).1 →
      (∀ y ∈ ball (e p).2 R, ∀ y' ∈ ball (e p).2 R, y ≠ y' → |u y - u y'| < dist y y') →
      ∀ y ∈ closedBall (e p).2 (R / 2), (u y, y) ∈ ball (e p) R := fun u hu hus y hy => by
    have hyR : y ∈ ball (e p).2 R := closedBall_subset_ball (by linarith) hy
    refine mem_ball_iff.2 ⟨?_, hyR⟩
    rw [mem_ball, Real.dist_eq]
    by_cases hya : y = (e p).2
    · rw [hya, hu, sub_self, abs_zero]; exact hR
    · rw [← hu]; exact (hus y hyR _ (mem_ball_self hR) hya).trans hyR
  have hga : g (e p).2 = (e p).1 := hflat _ (by rw [dist_self]; exact hτ)
  have hfN := hval f hfa hstr'
  have hgN := hval g hga hgstr
  obtain ⟨h, K, hKc, hKs, -, hKid, hvert, -, hsing, hgraph, hsided, hunion, hspace⟩ :=
    exists_graph_replace (N := closedBall (e p).2 (R / 2)) hC hchart hs (hsub'.trans htar)
      (fun q hq => hgr q (hsub' hq)) hstr' hgstr
      (hK.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (by linarith)))
      (closedBall_subset_ball (by linarith))
      (fun y hy hyN => hoff y (not_le.1 hyN).le (le_of_lt hy)) hfN hgN
  -- the clauses of record over the ball
  have hcl : ∀ y ∈ closedBall (e p).2 (R / 2), ClausesAt A (h '' S) (e.symm (g y, y)) := fun y hy => by
    have hyR : y ∈ ball (e p).2 R := closedBall_subset_ball (by linarith) hy
    have hyt := hsub'.trans htar (hgN y hy)
    by_cases hya : y = (e p).2
    · refine clausesAt_of_strict hchart hC (hsub'.trans htar) hgstr hgraph (hgN y hy) fun hreg => ?_
      refine absurd (hchart.mem_sing p hpe _ (e.map_target hyt) ?_ hps) hreg
      rw [e.right_inv hyt, hya]
    · have hreg : ∀ t, (t, y) ∈ e.target → e.symm (t, y) ∉ A.sing := fun t ht hsg => hya (by
        have := hchart.snd_eq _ (e.map_target ht) hsg
        rw [e.right_inv ht] at this
        rw [ha]; exact this)
      have hft := hsub'.trans htar (hfN y hy)
      have hzS : e.symm (f y, y) ∈ S := (hgr _ (hsub' (hfN y hy))).2 rfl
      have hf1 := hasSlopeLT_of_graph hchart (e.map_target hft) (hreg _ hft) hzS
        ((SlicePushOffSeq.clausesAt_of_isSpacelikeSurface hSs hzS).2 (hreg _ hft))
        (W := ball (e p) R) (by rw [e.right_inv hft]; exact isOpen_ball.mem_nhds (hfN y hy))
        fun q hq => hgr q (hsub' hq)
      have hrad : ∀ k' b', |k'| < 1 → HasSlopeLT A e (fun y => Real.tan (SphHemiCone.rad y)) 0
          (fun x => lid τ k' b' (dist x (e p).2)) (e (e.symm (f y, y))).2 := fun k' b' hk' => by
        rw [ha]
        exact hasSlopeLT_radial_singular hchart (e.map_target hft)
          (by rw [e.right_inv hft, ← ha]; exact hya) (contDiff_lid hτ k' b').contDiffAt
          (abs_deriv_lid_lt hτ hk' _ _)
      have hall := HasSlopeLT.cmin hτ (e.map_target hft) (HasSlopeLT.cmax hτ (e.map_target hft) hf1
        (hrad (-k) ((e p).1 + 2 * τ) (by rwa [abs_neg]))) (hrad k (e p).1 hk)
      rw [e.right_inv hft] at hall
      exact clausesAt_of_hasSlopeLT hchart hC isOpen_ball (hsub'.trans htar) hgraph (hgN y hy) hall
  have hps' : h p = p := by
    obtain ⟨v1, v2, v3⟩ := hvert p hpe
    rw [hga, hfa, sub_self, abs_zero] at v3
    exact e.injOn v1 hpe (Prod.ext (by linarith [abs_nonpos_iff.1 v3]) v2)
  refine ⟨h, K, τ, hKc, fun z hz => ?_, fun z hz => (hKs hz).1, hKid, hsing,
    fun z hz => ⟨(hvert z hz).1, (hvert z hz).2.1⟩, hps', hspace hSs fun y hy => hcl y ?_, hsided, hunion,
    ⟨p, hpS, hps'⟩, hτ, (ball_subset_ball (by linarith)).trans (hsub'.trans htar), fun q hq => ?_,
    fun y _ y' _ hne => by simpa using dist_pos.2 hne⟩
  · have := hσO (ball_subset_ball hRσ.le (hKs hz).2)
    rwa [mem_preimage, e.left_inv (hKs hz).1] at this
  · refine closure_minimal ?_ isClosed_closedBall hy
    rintro y ⟨hy1, hy2⟩
    by_contra hyN
    exact hy2 (hoff y (not_le.1 hyN).le (le_of_lt hy1))
  · rw [hgraph q (ball_subset_ball (by linarith) hq), hflat q.2 (mem_ball_iff.1 hq).2]

/-- **A slice made flat near a point of a particle** (T-bbs-s7-slice-flat). `M` Hausdorff, `A` a particle
structure at κ = −1, `C` its Causality of record, `S` a space-like surface of record, acausal and achronal,
`p ∈ S` singular, `e` a static chart about the line of `p` over `SphHemiCone α` in which `S` is a strict graph at
`p`, `O` a neighbourhood of `p`. There are a homeomorphism `h` of `M`, the identity off a compact subset of `O`,
keeping the singular set, and `ρ > 0`, such that `h(S)` is a space-like surface of record, acausal and
achronal, `p ∈ h(S)`, and `h(S) = {t = t(p)}` in the chart, on the ball of radius `ρ` about `e p`. -/
theorem exists_slice_flat [T2Space M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality)
    (hchart : IsStaticChart A e SphHemiCone.apex (fun y => Real.tan (SphHemiCone.rad y)) 0)
    (hSs : A.IsSpacelikeSurface S) (hac : C.IsAcausal S) (hach : C.IsAchronal S)
    (hpe : p ∈ e.source) (hpS : p ∈ S) (hps : p ∈ A.sing) (hg : IsGraphAt e S p f ρ₀)
    (hO : O ∈ 𝓝 p) :
    ∃ (h : M ≃ₜ M) (K : Set M) (ρ : ℝ), IsCompact K ∧ K ⊆ O ∧ (∀ z ∉ K, h z = z) ∧
      (∀ z, h z ∈ A.sing ↔ z ∈ A.sing) ∧ h p = p ∧ 0 < ρ ∧
      A.IsSpacelikeSurface (h '' S) ∧ C.IsAcausal (h '' S) ∧ C.IsAchronal (h '' S) ∧ p ∈ h '' S ∧
      ball (e p) ρ ⊆ e.target ∧ ∀ q ∈ ball (e p) ρ, e.symm q ∈ h '' S ↔ q.1 = (e p).1 := by
  obtain ⟨h, K, ρ, h1, h2, -, h3, h4, -, h5, h6, h7, -, h8, h9⟩ := exists_slice_flat_of_isSided hC hchart
    (isSided_of_isAcausal hA hC hSs hac hach) hSs hpe hpS hps hg hO
  exact ⟨h, K, ρ, h1, h2, h3, h4, h5, h9.1, h6, h7.isAcausal, h7.isAchronal, h8, h9.2.1, h9.2.2.1⟩

end Flat

/-! ## 3. The future and the past of `p` in all of `M`, on a tube -/

section Future

open GX.CylindricalCaps

/-- The future of `p` in all of `M`, in the tube under `S₊`: that of the chart. -/
theorem mem_Iplus_iff_of_mem_chartTube {M : Type*} [TopologicalSpace M] [T2Space M]
    {C : Causal.Causality M} {X : Type} [MetricSpace X] [Causal.GeodesicSpace X]
    {e : OpenPartialHomeomorph M (ℝ × X)} {p : M} {f : X → ℝ} {ρ r ε : ℝ} {S P F Sp Pp Fp : Set M}
    (hC : C.CausallyArcConnected)
    (hiso : Causal.ChartIso C (Causal.staticCausality X) e) (hpe : p ∈ e.source)
    (hpS : p ∈ S) (hg : IsGraphAt e S p f ρ) (hs : IsSided C S P F) (hs' : IsSided C Sp Pp Fp)
    (hgp : ∀ q ∈ ball (e p) ρ, e.symm q ∈ Sp ↔ q.1 = f q.2 + ε)
    (hsz : IsTubeSize f (e p).2 ρ r ε) {z : M} (hz : z ∈ chartTube e f (e p).2 r ε) :
    z ∈ C.Iplus ⊤ {p} ↔ dist (e z).2 (e p).2 < (e z).1 - (e p).1 := by
  have hmc := mem_chart_of_le (z := z) hC hiso hpe hpS hg hs hs' hgp hsz
  obtain ⟨hr, hε, hroom, -, -⟩ := hsz
  have hsub := closedTube_subset_ball' hg hpe hpS hr hε.le (by linarith : r + ε < ρ)
  have hb := hsub (tube_subset_closedTube hz.2)
  rw [Causal.Precausality.mem_Iplus_singleton]
  constructor
  · intro h
    have hlt : (e z).1 < f (e z).2 + ε := by linarith [(abs_lt.1 hz.2.2).2]
    have m1 : (f (e z).2 + ε, (e z).2) ∈ ball (e p) ρ :=
      hsub ⟨hz.2.1.le, by simp only [add_sub_cancel_left, abs_of_pos hε]; exact le_rfl⟩
    have hv := lt_vertical hiso (e z).2 hlt fun τ hτ => hg.2.1 (mem_ball_of_between hb m1 hτ)
    rw [show ((e z).1, (e z).2) = e z from rfl, e.left_inv hz.1] at hv
    obtain ⟨h1, -, -, -, h5⟩ := hmc (C.le_of_lt h) (Or.inr (hs'.mem_past_of_lt hv (Or.inl ((hgp _ m1).2 rfl))))
    have := Causal.staticLt.dist_lt ((hiso _ le_rfl _ hpe _ h1).2.1 (h5 h))
    rwa [dist_comm] at this
  · intro h
    refine C.lt_mono le_top ((hiso _ le_rfl _ hpe _ hz.1).2.2 ?_)
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hb
    refine (staticCausality_lt_iff_of_ball_subset (ρ := ρ) (fun q hq => ?_)
      ((le_abs_self _).trans_lt hb.1)).2 ?_
    · have := hg.2.1 hq
      exact ⟨e.symm q, ⟨e.map_target this, e.map_target this⟩, e.right_inv this⟩
    · rwa [dist_comm]


/-- **The past of `p` in all of `M`, in the tube above `S₋`**: that of the chart; the dual statement. -/
theorem mem_Iminus_iff_of_mem_chartTube {M : Type*} [TopologicalSpace M] [T2Space M]
    {C : Causal.Causality M} {X : Type} [MetricSpace X] [Causal.GeodesicSpace X]
    {e : OpenPartialHomeomorph M (ℝ × X)} {p : M} {f : X → ℝ} {ρ r ε : ℝ} {S P F Sm Pm Fm : Set M}
    (hC : C.CausallyArcConnected)
    (hiso : Causal.ChartIso C (Causal.staticCausality X) e) (hpe : p ∈ e.source)
    (hpS : p ∈ S) (hg : IsGraphAt e S p f ρ) (hs : IsSided C S P F) (hs' : IsSided C Sm Pm Fm)
    (hgm : ∀ q ∈ ball (e p) ρ, e.symm q ∈ Sm ↔ q.1 = f q.2 - ε)
    (hsz : IsTubeSize f (e p).2 ρ r ε) {z : M} (hz : z ∈ chartTube e f (e p).2 r ε) :
    z ∈ C.Iminus ⊤ {p} ↔ dist (e z).2 (e p).2 < (e p).1 - (e z).1 := by
  have h := mem_Iplus_iff_of_mem_chartTube (C := C.dual) (e := flipChart e) (f := fun y => -f y)
    (z := z) (Causal.Causality.dual_causallyArcConnectedOn.2 hC) (chartIso_flipChart hiso)
    (by rwa [flipChart_source]) hpS (isGraphAt_flip hg) hs.dual hs'.dual
    (fun q hq => by
      rw [flipChart_symm_apply, hgm _ (mem_ball_flip.1 hq)]
      constructor <;> intro h <;> linarith) hsz.neg (by rw [← chartTube_flip] at hz; exact hz)
  refine h.trans ?_
  rw [flipChart_apply, flipChart_apply]
  constructor <;> intro h <;> simp only at h ⊢ <;> linarith

end Future

/-! ## 4. The tube in the chart into `𝒫_θ` -/

section Particle

open GX.CylindricalCaps GX.SurgeryKey GX.ParticleChart GX.SphHemiCone

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {T : Type*} [TopologicalSpace T] {θ : ℝ} [Fact (0 < θ)]
  {g : OpenPartialHomeomorph M (ParticleSpace θ)} {p : M} {t₀ ρ δ r : ℝ} {S P F Sm Sp O N : Set M}

/-- **The tube** `C = g⁻¹{|t − t₀| < δ, σ < r}`. -/
def particleTube (g : OpenPartialHomeomorph M (ParticleSpace θ)) (t₀ δ r : ℝ) : Set M :=
  {z | z ∈ g.source ∧ |(g z).1 - t₀| < δ ∧ rad (g z).2 < r}

omit [Fact (0 < θ)] in
/-- `σ` is the distance to the apex. -/
theorem dist_apex (y : SphHemiCone θ) : dist y apex = rad y := dist_comm _ _

omit [Fact (0 < θ)] in
theorem particleTube_eq (g : OpenPartialHomeomorph M (ParticleSpace θ)) (t₀ δ r : ℝ) :
    chartTube g (fun _ => t₀) apex r δ = particleTube g t₀ δ r := by
  ext z
  simp only [chartTube, tube, particleTube, mem_inter_iff, mem_preimage, mem_setOf_eq, dist_apex]
  tauto

/-- `(r, δ)` is a size for the constant function as soon as `δ < r`. -/
theorem isTubeSize_flat (hδ : 0 < δ) (hδr : δ < r) (hroom : r + 2 * δ < ρ) (hr : r < Real.pi / 2) :
    IsTubeSize (fun _ => t₀) (apex : SphHemiCone θ) ρ r δ := by
  refine ⟨hδ.trans hδr, hδ, hroom, ⟨(r + Real.pi / 2) / 2, by linarith,
    isCompact_closedBall_apex (by linarith)⟩, fun y hy => ?_⟩
  rw [hy, sub_self, abs_zero, sub_zero]; exact hδr

/-- **The cylindrical tube of a slice `S'` flat near `p`, with its slices `S₋`, `S₊`**, in the chart `g`
into `𝒫_θ`, `g p = (t₀, apex)`: `C = particleTube g t₀ δ r`.
* `slices`: `S₋`, `S₊` are disjoint space-like surfaces of record homeomorphic to `T`, each with two sides,
  `S₋ ⊆ I⁻(S₊)`, equal in `g` to `{t = t₀ − δ}`, `{t = t₀ + δ}` on the ball of radius `ρ` about `g p`;
  `below`, `above`: `S₋ ⊆ I⁻(S')`, `S' ⊆ I⁻(S₊)`;
* `room`: that ball contains the closed tube, and the tube of double height; `image`: `g(C)` is all of
  `{|t − t₀| < δ, σ < r}`;
* `isCylindrical`: `C` is cylindrical at `p`; the clauses of the definition of record on `S₋`, `S₊` hold with
  these: `slices`, `frontier_future`, `frontier_past`; the caps are `{t = t₀ ± δ, σ < δ}`;
* `future_iff`, `past_iff`: `C ∩ I^±(p) = C ∩ {±(t − t₀) > σ}`, `I^±(p)` being taken in all of `M`;
  `image_diff`: `g(C ∖ (I⁺(p) ∪ I⁻(p))) = {|t − t₀| < δ, σ < r, |t − t₀| ≤ σ}`. -/
structure IsFlatCylinder (A : SingularKStructure (-1) M) (C : Causal.Causality M) (T : Type*)
    [TopologicalSpace T] (g : OpenPartialHomeomorph M (ParticleSpace θ)) (p : M) (t₀ ρ δ r : ℝ)
    (S' Sm Sp : Set M) : Prop where
  slices : IsSlicePair A C T g p (fun _ => t₀) ρ δ Sm Sp
  below : Sm ⊆ C.Iminus ⊤ S'
  above : S' ⊆ C.Iminus ⊤ Sp
  room : r + 2 * δ < ρ
  isCylindrical : A.IsCylindrical C T p (particleTube g t₀ δ r)
  future_cap : C.Iplus ⊤ {p} ∩ Sp = {z | z ∈ g.source ∧ (g z).1 = t₀ + δ ∧ rad (g z).2 < δ}
  frontier_future : C.Iplus ⊤ {p} ∩ Sp = frontier (particleTube g t₀ δ r) ∩ C.Iplus ⊤ {p}
  past_cap : C.Iminus ⊤ {p} ∩ Sm = {z | z ∈ g.source ∧ (g z).1 = t₀ - δ ∧ rad (g z).2 < δ}
  frontier_past : C.Iminus ⊤ {p} ∩ Sm = frontier (particleTube g t₀ δ r) ∩ C.Iminus ⊤ {p}
  image : g '' particleTube g t₀ δ r = {w | |w.1 - t₀| < δ ∧ rad w.2 < r}
  future_iff : ∀ z ∈ particleTube g t₀ δ r, z ∈ C.Iplus ⊤ {p} ↔ rad (g z).2 < (g z).1 - t₀
  past_iff : ∀ z ∈ particleTube g t₀ δ r, z ∈ C.Iminus ⊤ {p} ↔ rad (g z).2 < t₀ - (g z).1
  image_diff : g '' (particleTube g t₀ δ r \ (C.Iplus ⊤ {p} ∪ C.Iminus ⊤ {p})) =
    {w | |w.1 - t₀| < δ ∧ rad w.2 < r ∧ |w.1 - t₀| ≤ rad w.2}

/-- **The tube about a slice flat near `p`, for given slices `S±`.** `A` any singular structure at κ = −1,
`g` an isometry of record into `𝒫_θ` with `g p = (t₀, apex)`; `S ∋ p` with two sides, equal to `{t = t₀}` in `g`
near `p`; `S₋`, `S₊` equal to `{t = t₀ ∓ δ}` there. For `0 < δ < r < π/2`, `r + 2δ < ρ`. -/
theorem isFlatCylinder_of_isSlicePair [T2Space M] (hC : C.toPrecausality = A.precausality)
    (hg : A.IsIso (particleStructure θ) g) (hpg : p ∈ g.source) (h0 : g p = (t₀, apex)) (hpS : p ∈ S)
    (hs : IsSided C S P F) (hG : IsGraphAt g S p (fun _ => t₀) ρ)
    (h : IsSlicePair A C T g p (fun _ => t₀) ρ δ Sm Sp) (hδ : 0 < δ) (hδr : δ < r)
    (hroom : r + 2 * δ < ρ) (hr : r < Real.pi / 2) (hb : Sm ⊆ C.Iminus ⊤ S) (ha : S ⊆ C.Iminus ⊤ Sp) :
    IsFlatCylinder A C T g p t₀ ρ δ r S Sm Sp := by
  have hsz : IsTubeSize (fun _ => t₀) (g p).2 ρ r δ := by
    rw [h0]; exact isTubeSize_flat hδ hδr hroom hr
  have hca := causallyArcConnected hC
  have hiso := (isStaticChart_of_isIso hg).iso C hC
  have hpol : IsPolarAt (g p).2 := by rw [h0]; exact isPolarAt_apex
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := isCylindrical_chartTube hca hiso hpg hpol hpS hs hG h hsz
  obtain ⟨Pp, Fp, hsp⟩ := h.sided_future
  obtain ⟨Pm, Fm, hsm⟩ := h.sided_past
  have ea : (g p).2 = apex := by rw [h0]
  have hsub := closedTube_subset_ball' hG hpg hpS (hδ.trans hδr) hδ.le (by linarith : r + δ < ρ)
  have hfut : ∀ z ∈ particleTube g t₀ δ r, (z ∈ C.Iplus ⊤ {p} ↔ rad (g z).2 < (g z).1 - t₀) ∧
      (z ∈ C.Iminus ⊤ {p} ↔ rad (g z).2 < t₀ - (g z).1) := fun z hz => by
    rw [← particleTube_eq, ← ea] at hz
    have a1 := mem_Iplus_iff_of_mem_chartTube hca hiso hpg hpS hG hs hsp h.graph_future hsz hz
    have a2 := mem_Iminus_iff_of_mem_chartTube hca hiso hpg hpS hG hs hsm h.graph_past hsz hz
    rw [ea, dist_apex, h0] at a1 a2
    exact ⟨a1, a2⟩
  have himg : g '' particleTube g t₀ δ r = {w | |w.1 - t₀| < δ ∧ rad w.2 < r} := by
    ext w
    constructor
    · rintro ⟨z, ⟨-, hz⟩, rfl⟩; exact hz
    · rintro ⟨w1, w2⟩
      have hw : w ∈ g.target := hG.2.1 (hsub ⟨by rw [ea, dist_apex]; exact w2.le, w1.le⟩)
      exact ⟨g.symm w, ⟨g.map_target hw, by rw [g.right_inv hw]; exact ⟨w1, w2⟩⟩, g.right_inv hw⟩
  have hcap : chartCap g (fun _ => t₀) (g p).2 r δ =
      {z | z ∈ g.source ∧ (g z).1 = t₀ + δ ∧ rad (g z).2 < δ} := by
    ext z
    simp only [chartCap, mem_inter_iff, mem_preimage, mem_setOf_eq, ea, dist_apex]
    constructor
    · rintro ⟨a1, -, a3, a4⟩; exact ⟨a1, a3, by linarith⟩
    · rintro ⟨a1, a2, a3⟩; exact ⟨a1, by linarith, a2, by linarith⟩
  have hcap' : chartCapPast g (fun _ => t₀) (g p).2 r δ =
      {z | z ∈ g.source ∧ (g z).1 = t₀ - δ ∧ rad (g z).2 < δ} := by
    ext z
    simp only [chartCapPast, mem_inter_iff, mem_preimage, mem_setOf_eq, ea, dist_apex]
    constructor
    · rintro ⟨a1, -, a3, a4⟩; exact ⟨a1, a3, by linarith⟩
    · rintro ⟨a1, a2, a3⟩; exact ⟨a1, by linarith, a2, by linarith⟩
  have ht : chartTube g (fun _ => t₀) (g p).2 r δ = particleTube g t₀ δ r := by
    rw [ea, particleTube_eq]
  rw [ht] at h1 h3 h5
  refine ⟨h, hb, ha, hroom, h1, h2.trans hcap, h2.trans h3.symm, h4.trans hcap', h4.trans h5.symm, himg,
    fun z hz => (hfut z hz).1, fun z hz => (hfut z hz).2, ?_⟩
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hzn⟩, rfl⟩
    simp only [mem_union, not_or, (hfut z hz).1, (hfut z hz).2, not_lt] at hzn
    exact ⟨hz.2.1, hz.2.2, abs_le.2 ⟨by linarith [hzn.2], hzn.1⟩⟩
  · rintro ⟨w1, w2, w3⟩
    obtain ⟨z, hz, rfl⟩ := himg.symm.subset (⟨w1, w2⟩ : w ∈ {w | |w.1 - t₀| < δ ∧ rad w.2 < r})
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    simp only [mem_union, not_or, (hfut z hz).1, (hfut z hz).2, not_lt]
    exact ⟨(abs_le.1 w3).2, by linarith [(abs_le.1 w3).1]⟩

omit [Fact (0 < θ)] in
/-- Small tubes are in a given neighbourhood of `p`. -/
theorem exists_particleTube_subset (hpg : p ∈ g.source) (h0 : g p = (t₀, apex)) (hN : N ∈ 𝓝 p) :
    ∃ r₀ > 0, ∀ δ r, δ < r → r ≤ r₀ → particleTube g t₀ δ r ⊆ N := by
  have h1 : g.symm ⁻¹' N ∈ 𝓝 (g p) := by
    have hc := g.continuousAt_symm (g.map_source hpg)
    rw [ContinuousAt, g.left_inv hpg] at hc
    exact hc hN
  obtain ⟨σ, hσ, hσN⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨σ, hσ, fun δ r hδr hr z ⟨hz, hz1, hz2⟩ => ?_⟩
  have : g z ∈ ball (g p) σ := by
    rw [h0, mem_ball_iff, mem_ball, mem_ball, Real.dist_eq, dist_apex]
    exact ⟨by linarith, by linarith⟩
  have := hσN this
  rwa [mem_preimage, g.left_inv hz] at this

/-- **A flat slice and its cylindrical tubes** (what T-bbs-s7-surgery-cor needs in `M`). `M` Hausdorff and
σ-compact, `A` a particle structure at κ = −1, `C` its Causality of record, `g` an isometry of record of an open
part of `M` into `𝒫_θ` with `g p = (t₀, apex)`; `S₀ ∋ p` a space-like surface of record, acausal and achronal,
homeomorphic to `T`; `O` open, `S₀ ⊆ O`, `N` a neighbourhood of `p`. There are `h`, the identity off a compact
subset of `O ∩ N`, with `S₀′ = h(S₀) ⊆ O` a space-like surface of record through `p`, sided by its past and its
future, equal to `{t = t₀}` in `g` on the ball of radius `ρ`; and `r₀ > 0` such that for all `0 < δ < r ≤ r₀` the
tube `C = g⁻¹{|t − t₀| < δ, σ < r}` is in `N` and there are `S₋, S₊ ⊆ O`, equal to `{t = t₀ ∓ δ}` in `g` on the same
ball, for which it is cylindrical at `p`, with `C ∩ I^±(p) = C ∩ {±(t − t₀) > σ}`, `I^±(p)` taken in all of `M`:
`IsFlatCylinder`. `ρ` and `r₀` do not depend on `δ`, `r`; `S±` do. -/
theorem exists_flat_cylinders [T2Space M] [SigmaCompactSpace M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hg : A.IsIso (particleStructure θ) g) {S₀ : Set M}
    (hSs : A.IsSpacelikeSurface S₀) (hac : C.IsAcausal S₀) (hach : C.IsAchronal S₀)
    (hT : Nonempty (S₀ ≃ₜ T)) (hpS : p ∈ S₀) (hpg : p ∈ g.source) (h0 : g p = (t₀, apex))
    (hO : IsOpen O) (hSO : S₀ ⊆ O) (hN : N ∈ 𝓝 p) :
    ∃ (h : M ≃ₜ M) (K : Set M) (ρ r₀ : ℝ), IsCompact K ∧ K ⊆ O ∩ N ∧ (∀ z ∉ K, h z = z) ∧
      (∀ z, h z ∈ A.sing ↔ z ∈ A.sing) ∧ h p = p ∧ p ∈ h '' S₀ ∧ h '' S₀ ⊆ O ∧
      A.IsSpacelikeSurface (h '' S₀) ∧
      IsSided C (h '' S₀) (C.Iminus ⊤ (h '' S₀)) (C.Iplus ⊤ (h '' S₀)) ∧
      IsGraphAt g (h '' S₀) p (fun _ => t₀) ρ ∧ 0 < r₀ ∧ r₀ < Real.pi / 2 ∧
      ∀ δ r, 0 < δ → δ < r → r ≤ r₀ → particleTube g t₀ δ r ⊆ N ∧
        ∃ Sm Sp : Set M, Sm ⊆ O ∧ Sp ⊆ O ∧ IsFlatCylinder A C T g p t₀ ρ δ r (h '' S₀) Sm Sp := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  have hps : p ∈ A.sing := (mem_sing_iff_of_isIso hg hpg).1 (by rw [h0])
  obtain ⟨f₀, ρ₀, hg₀⟩ := exists_isGraphAt_of_isIso hg hSs hpS hpg
  obtain ⟨h, K, ρ₁, h1, h2, -, h3, h4, -, h5, h6, h7, -, h8, h9⟩ :=
    exists_slice_flat_of_isSided hC (isStaticChart_of_isIso hg) (isSided_of_isAcausal hA hC hSs hac hach)
      hSs hpg hpS hps hg₀ (inter_mem (hO.mem_nhds (hSO hpS)) hN)
  have hac' := h7.isAcausal
  have hach' := h7.isAchronal
  have hs' := isSided_of_isAcausal hA hC h6 hac' hach'
  have hS'O : h '' S₀ ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzK : h z ∈ K
    · exact (h2 hzK).1
    · have : h z = z := h.injective (h3 _ hzK)
      rw [this]; exact hSO hz
  set O' : Set M := O ∩ (C.Iminus ⊤ (h '' S₀) ∪ h '' S₀ ∪ C.Iplus ⊤ (h '' S₀)) with hO'
  have hO'o : IsOpen O' := hO.inter hs'.isOpen_union
  have hSO' : h '' S₀ ⊆ O' := fun z hz => ⟨hS'O hz, Or.inl (Or.inr hz)⟩
  obtain ⟨-, β, K', G, V, δ₀, h', H, hpV, hSK⟩ :=
    exists_isPushBox_of_isIso hA hg h6 (hO'o.mem_nhds (hSO' h8)) hpg hps h8
  let b₀ : PushBox A O' := ⟨SphHemiCone θ, g, _, _, _, β, K', G, V, δ₀, h', H⟩
  obtain ⟨b, φ, f, ρ₂, ε₀, -, -, hε₀, hε₀ρ, hgf, hall⟩ := SlicePushOffSeq.exists_isPushOffSeq hA hC h6
    hac' hach' hO'o hSO' inter_subset_right b₀ h8 hpV hSK
  -- the function of the push box is the constant `t₀` near the apex
  change IsGraphAt g (h '' S₀) p f ρ₂ at hgf
  rw [h0] at h9
  have hρ : 0 < min ρ₁ ρ₂ := lt_min h9.1 hgf.1
  have hft : ∀ y ∈ ball (g p).2 (min ρ₁ ρ₂), f y = t₀ := fun y hy => by
    have hy1 := ball_subset_ball (min_le_left _ _) hy
    have hy2 := ball_subset_ball (min_le_right _ _) hy
    have hq : (t₀, y) ∈ ball (g p) (min ρ₁ ρ₂) :=
      mem_ball_iff.2 ⟨by rw [h0]; exact mem_ball_self hρ, hy⟩
    exact ((hgf.2.2.1 _ (ball_subset_ball (min_le_right _ _) hq)).1
      ((h9.2.2.1 _ (ball_subset_ball (min_le_left _ _) hq)).2 rfl)).symm
  obtain ⟨r₁, hr₁, hsubN⟩ := exists_particleTube_subset hpg h0 hN
  have hπ := Real.pi_pos
  have hr₀ : 0 < min (min (min ρ₁ ρ₂ / 4) ε₀) (min r₁ (Real.pi / 4)) := by positivity
  have hG : IsGraphAt g (h '' S₀) p (fun _ => t₀) (min ρ₁ ρ₂) :=
    ⟨hρ, (ball_subset_ball (min_le_left _ _)).trans h9.2.1,
      fun q hq => h9.2.2.1 q (ball_subset_ball (min_le_left _ _) hq),
      fun y _ y' _ hne => by simpa using dist_pos.2 hne⟩
  refine ⟨h, K, min ρ₁ ρ₂, min (min (min ρ₁ ρ₂ / 4) ε₀) (min r₁ (Real.pi / 4)), h1, h2, h3, h4, h5, h8,
    hS'O, h6, hs', hG, hr₀, ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith),
    fun δ r hδ hδr hr => ?_⟩
  have e1 := hr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 := hr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 := hr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 := hr.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨s, s', J, J', -, -, -, hP, hgr⟩ := hall δ hδ (hδr.le.trans e2) (fun _ => 1) fun _ => one_pos
  obtain ⟨t⟩ := hT
  have hroom : r + 2 * δ < min ρ₁ ρ₂ := by linarith
  have hSS : IsSlicePair A C T g p (fun _ => t₀) (min ρ₁ ρ₂) δ (J' '' (h '' S₀)) (J '' (h '' S₀)) :=
    CylindricalBasis.isSlicePair_of_isPushOffSeq hA hC ⟨(h.image S₀).symm.trans t⟩ hP fun q hq => by
      have := hgr q (ball_subset_ball (min_le_right _ _) hq)
      rwa [hft q.2 (mem_ball_iff.1 hq).2] at this
  exact ⟨hsubN δ r hδr e3, J' '' (h '' S₀), J '' (h '' S₀),
    (hP.bot_subset hSO').trans inter_subset_left, (hP.top_subset hSO').trans inter_subset_left,
    isFlatCylinder_of_isSlicePair hC hg hpg h0 h8 hs' hG hSS hδ hδr hroom (by linarith)
      hP.bot_subset_Iminus hP.subset_Iminus_top⟩

/-- **The side of `M` of `bbscor:hs_sphere_lemma_surgery_key_spacetime`**: `exists_flat_cylinders` for `S₀` a
Cauchy surface of record with countably many components, compact or not. -/
theorem exists_flat_cylinders_of_isCauchySurfaceFor [T2Space M] (hA : A.IsParticleStructure)
    {S₀ : Set M} (hS : A.IsCauchySurfaceFor C S₀) [Countable (ConnectedComponents S₀)]
    (hg : A.IsIso (particleStructure θ) g) (hT : Nonempty (S₀ ≃ₜ T)) (hpS : p ∈ S₀)
    (hpg : p ∈ g.source) (h0 : g p = (t₀, apex)) (hO : IsOpen O) (hSO : S₀ ⊆ O) (hN : N ∈ 𝓝 p) :
    ∃ (h : M ≃ₜ M) (K : Set M) (ρ r₀ : ℝ), IsCompact K ∧ K ⊆ O ∩ N ∧ (∀ z ∉ K, h z = z) ∧
      (∀ z, h z ∈ A.sing ↔ z ∈ A.sing) ∧ h p = p ∧ p ∈ h '' S₀ ∧ h '' S₀ ⊆ O ∧
      A.IsSpacelikeSurface (h '' S₀) ∧
      IsSided C (h '' S₀) (C.Iminus ⊤ (h '' S₀)) (C.Iplus ⊤ (h '' S₀)) ∧
      IsGraphAt g (h '' S₀) p (fun _ => t₀) ρ ∧ 0 < r₀ ∧ r₀ < Real.pi / 2 ∧
      ∀ δ r, 0 < δ → δ < r → r ≤ r₀ → particleTube g t₀ δ r ⊆ N ∧
        ∃ Sm Sp : Set M, Sm ⊆ O ∧ Sp ⊆ O ∧ IsFlatCylinder A C T g p t₀ ρ δ r (h '' S₀) Sm Sp := by
  haveI := SlicePushOffSeq.secondCountableTopology_of_isCauchySurfaceFor hA hS
  haveI := locallyCompactSpace_of_isParticleStructure hA
  obtain ⟨hC, hSs, -, hac, hach, -⟩ := hS
  exact exists_flat_cylinders hA hC hg hSs hac hach hT hpS hpg h0 hO hSO hN

end Particle

/-! ## 5. The bijection off the cones -/

section Embedding

open GX.SurgeryKey GX.ParticleChart GX.SphHemiCone Topology

/-- The inverse of an embedding of record of a subset, on any part of its image. -/
theorem isEmbeddingOn_inverse {κ : ℝ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {A : SingularKStructure κ M} {B : SingularKStructure κ N} {K : Set M} {Φ : K → N}
    (h : IsEmbeddingOn A K B Φ) {K' : Set N} {Ψ : K' → K} (hΨ : ∀ w, Φ (Ψ w) = w) :
    IsEmbeddingOn B K' A fun w => (Ψ w : M) := by
  have h0 : Φ ∘ Ψ = Subtype.val := funext hΨ
  have hc : Continuous Ψ := h.embedding.continuous_iff.2 (h0 ▸ continuous_subtype_val)
  have he : IsEmbedding Ψ :=
    IsEmbedding.of_comp hc h.embedding.continuous (h0 ▸ IsEmbedding.subtypeVal)
  refine ⟨IsEmbedding.subtypeVal.comp he, fun w => ?_, fun w e' he' hw e he hz => ?_⟩
  · rw [← h.sing, hΨ]
  · obtain ⟨g, hg⟩ := h.reads (Ψ w) e he hz e' he' (by rw [hΨ]; exact hw)
    refine ⟨g⁻¹, ?_⟩
    filter_upwards [hc.continuousAt.eventually hg] with y hy
    rw [← hΨ y, hy, inv_smul_smul]

/-- The bijection of the corollary: `g.symm ∘ Ψ`, an embedding of record both ways. -/
theorem exists_homeo_of_embedding_of_isIso {κ : ℝ} {M N P : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace P] {A₀ : SingularKStructure κ N}
    {A : SingularKStructure κ M} {B : SingularKStructure κ P} {K₀ : Set N} {Ψ : K₀ → P}
    (hΨ : IsEmbeddingOn A₀ K₀ B Ψ) {g : OpenPartialHomeomorph M P} (hg : A.IsIso B g) {K : Set M}
    (hK : K ⊆ g.source) (himg : g '' K = range Ψ) :
    ∃ Θ : K₀ ≃ₜ K, (∀ z, g (Θ z) = Ψ z) ∧ IsEmbeddingOn A₀ K₀ A (fun z => (Θ z : M)) ∧
      IsEmbeddingOn A K A₀ (fun w => (Θ.symm w : N)) := by
  have h1 : ∀ z, ∃ y ∈ K, g y = Ψ z := fun z => (Set.ext_iff.1 himg (Ψ z)).2 (mem_range_self z)
  have ht : ∀ z, Ψ z ∈ g.target := fun z => by
    obtain ⟨y, hy, h⟩ := h1 z; exact h ▸ g.map_source (hK hy)
  have hm : ∀ z, g.symm (Ψ z) ∈ K := fun z => by
    obtain ⟨y, hy, h⟩ := h1 z; rw [← h, g.left_inv (hK hy)]; exact hy
  have h2 : ∀ y : K, ∃ z, Ψ z = g y := fun y => (himg ▸ mem_image_of_mem g y.2 : g y ∈ range Ψ)
  choose s hs using h2
  have hE : IsEmbeddingOn A₀ K₀ A fun z => g.symm (Ψ z) := isEmbeddingOn_comp_isIso hΨ hg.symm ht
  have hsv : ∀ w : K, g.symm (Ψ (s w)) = w := fun w => by rw [hs, g.left_inv (hK w.2)]
  have hI := isEmbeddingOn_inverse hE hsv
  refine ⟨⟨⟨fun z => ⟨_, hm z⟩, s, fun z => ?_, fun w => Subtype.ext (hsv w)⟩,
    hE.embedding.continuous.subtype_mk _, ?_⟩, fun z => g.right_inv (ht z), hE, hI⟩
  · exact hΨ.embedding.injective ((hs _).trans (g.right_inv (ht z)))
  · exact IsEmbedding.subtypeVal.continuous_iff.2 hI.embedding.continuous

/-- **The chart itself is such an embedding** of `C ∖ (I⁺(p) ∪ I⁻(p))`: the hypotheses of
`IsFlatCylinder.exists_homeo` are met by `A₀ = A`, `Ψ = g`. -/
theorem IsFlatCylinder.isEmbeddingOn_chart {M : Type*} [TopologicalSpace M]
    {A : SingularKStructure (-1) M} {C : Causal.Causality M} {T : Type*} [TopologicalSpace T] {θ : ℝ}
    [Fact (0 < θ)] {g : OpenPartialHomeomorph M (ParticleSpace θ)} {p : M} {t₀ ρ δ r : ℝ}
    {S' Sm Sp : Set M} (H : IsFlatCylinder A C T g p t₀ ρ δ r S' Sm Sp)
    (hg : A.IsIso (particleStructure θ) g) :
    IsEmbeddingOn A (particleTube g t₀ δ r \ (C.Iplus ⊤ {p} ∪ C.Iminus ⊤ {p})) (particleStructure θ)
        (fun z => g z) ∧
      range (fun z : (particleTube g t₀ δ r \ (C.Iplus ⊤ {p} ∪ C.Iminus ⊤ {p}) : Set M) => g z) =
        {w | |w.1 - t₀| < δ ∧ rad w.2 < r ∧ |w.1 - t₀| ≤ rad w.2} :=
  ⟨isEmbeddingOn_of_isIso hg fun _ hz => hz.1.1, by rw [← H.image_diff, image_eq_range]⟩

/-- **The bijection of the corollary, on the side of `M`.** `C` the tube of an `IsFlatCylinder`; `K₀` a subset
of any `N₀`, and `Ψ : K₀ → 𝒫_θ` an embedding of record onto `{|t − t₀| < δ, σ < r, |t − t₀| ≤ σ}`. There is a
homeomorphism `Θ` of `K₀` on `C ∖ (I⁺(p) ∪ I⁻(p))` with `g ∘ Θ = Ψ`, an embedding of record both ways. -/
theorem IsFlatCylinder.exists_homeo {M N₀ : Type*} [TopologicalSpace M] [TopologicalSpace N₀]
    {A : SingularKStructure (-1) M} {C : Causal.Causality M} {T : Type*} [TopologicalSpace T] {θ : ℝ}
    [Fact (0 < θ)] {g : OpenPartialHomeomorph M (ParticleSpace θ)} {p : M} {t₀ ρ δ r : ℝ}
    {S' Sm Sp : Set M} (H : IsFlatCylinder A C T g p t₀ ρ δ r S' Sm Sp)
    (hg : A.IsIso (particleStructure θ) g) {A₀ : SingularKStructure (-1) N₀} {K₀ : Set N₀}
    {Ψ : K₀ → ParticleSpace θ} (hΨ : IsEmbeddingOn A₀ K₀ (particleStructure θ) Ψ)
    (hr : range Ψ = {w | |w.1 - t₀| < δ ∧ rad w.2 < r ∧ |w.1 - t₀| ≤ rad w.2}) :
    ∃ Θ : K₀ ≃ₜ (particleTube g t₀ δ r \ (C.Iplus ⊤ {p} ∪ C.Iminus ⊤ {p}) : Set M),
      (∀ z, g (Θ z) = Ψ z) ∧ IsEmbeddingOn A₀ K₀ A (fun z => (Θ z : M)) ∧
      IsEmbeddingOn A _ A₀ (fun w => (Θ.symm w : N₀)) :=
  exists_homeo_of_embedding_of_isIso hΨ hg (fun _ hz => hz.1.1) (H.image_diff.trans hr.symm)

end Embedding

/-! ## 6. Instances -/

section Instances

open GX.SurgeryKey GX.ParticleChart GX.SphHemiCone GX.CylindricalCaps

variable {θ : ℝ} [Fact (0 < θ)]

/-- The conical surface `{t = σ/2}` of `𝒫_θ`: a strict graph through `(0, apex)`, flat on no ball. -/
def coneGraph (θ : ℝ) : Set (ParticleSpace θ) := {w | w.1 = 1 / 2 * dist w.2 apex}

omit [Fact (0 < θ)] in
theorem coneGraph_strict (y y' : SphHemiCone θ) (h : y ≠ y') :
    |1 / 2 * dist y apex - 1 / 2 * dist y' apex| < dist y y' := by
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [abs_dist_sub_le y y' (apex : SphHemiCone θ), dist_pos.2 h]

/-- **`{t = σ/2}` is a space-like surface of record of `𝒫_θ`, acausal and achronal**, and near `(0, apex)`
it is not `{t = 0}`: it meets the complement in every ball. -/
theorem coneGraph_spec : (particleStructure θ).IsSpacelikeSurface (coneGraph θ) ∧
    (Causal.staticCausality (SphHemiCone θ)).IsAcausal (coneGraph θ) ∧
    (Causal.staticCausality (SphHemiCone θ)).IsAchronal (coneGraph θ) ∧
    ∀ ρ > 0, ∃ q ∈ ball ((0, apex) : ParticleSpace θ) ρ, q ∈ coneGraph θ ∧ q.1 ≠ 0 := by
  have hC := eq_staticCausality_iff.2 (rfl : Causal.staticCausality (SphHemiCone θ) = _)
  have hch := isStaticChart_particle (θ := θ)
  have hgr : ∀ q ∈ (univ : Set (ParticleSpace θ)),
      (OpenPartialHomeomorph.refl (ParticleSpace θ)).symm q ∈ coneGraph θ ↔
        q.1 = 1 / 2 * dist q.2 apex := fun _ _ => Iff.rfl
  refine ⟨isSpacelikeSurface_of_clausesAt (isClosed_eq (by fun_prop) (by fun_prop)) fun z hz => ?_, ?_,
    ?_, fun ρ hρ => ?_⟩
  · obtain ⟨t, y⟩ := z
    obtain rfl : t = 1 / 2 * dist y apex := hz
    by_cases hy : y = apex
    · subst hy
      refine clausesAt_of_strict hch hC (c := (0, apex)) (R := 1) (g := fun y => 1 / 2 * dist y apex)
        (fun _ _ => trivial) (fun y _ y' _ => coneGraph_strict y y') (fun q _ => hgr q trivial)
        (by simp) fun h => absurd ?_ h
      exact mem_particle_sing_iff.2 (rad_eq_zero.2 rfl)
    · refine clausesAt_of_hasSlopeLT (g := fun y => 1 / 2 * dist y apex) hch hC isOpen_univ (fun _ _ => trivial) hgr trivial ?_
      have hd : HasDerivAt (fun s : ℝ => 1 / 2 * s) (1 / 2) (dist y apex) := by
        simpa only [mul_one, id] using
          (hasDerivAt_id (dist y (apex : SphHemiCone θ))).const_mul (1 / 2 : ℝ)
      exact hasSlopeLT_radial_singular hch (z := ((0 : ℝ), y)) trivial hy
        (G := fun s => 1 / 2 * s) (by fun_prop)
        (by erw [hd.deriv]; norm_num [abs_lt])
  · intro x hx y hy hxy
    have h1 : dist x.2 y.2 ≤ y.1 - x.1 := Causal.staticCausality.mem_Jplus_top.1 ⟨x, rfl, hxy⟩
    have h2 : x.2 = y.2 := by
      by_contra hne
      have := coneGraph_strict x.2 y.2 hne
      rw [← hx, ← hy, abs_sub_comm] at this
      linarith [le_abs_self (y.1 - x.1)]
    exact Prod.ext (by rw [hx, hy, h2]) h2
  · intro x hx y hy hxy
    have h1 : dist x.2 y.2 < y.1 - x.1 := Causal.staticCausality.mem_Iplus_top.1 ⟨x, rfl, hxy⟩
    by_cases hne : x.2 = y.2
    · rw [hx, hy, hne, dist_self, sub_self] at h1; exact lt_irrefl _ h1
    · have := coneGraph_strict x.2 y.2 hne
      rw [← hx, ← hy, abs_sub_comm] at this
      linarith [le_abs_self (y.1 - x.1)]
  · have hm : 0 < min (ρ / 2) 1 := lt_min (by linarith) one_pos
    let q : SphHemiConePoint θ := ⟨min (ρ / 2) 1, 0, hm.le,
      (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])⟩
    have hr : dist (SphHemiCone.mk q) apex = min (ρ / 2) 1 := (dist_comm _ _).trans (rad_mk q)
    have hlt : min (ρ / 2) 1 < ρ := (min_le_left _ _).trans_lt (by linarith)
    refine ⟨(1 / 2 * dist (SphHemiCone.mk q) apex, SphHemiCone.mk q), mem_ball_iff.2 ⟨?_, ?_⟩, rfl, ?_⟩
    · rw [mem_ball, Real.dist_eq, sub_zero, hr, abs_of_pos (by positivity)]; linarith
    · rw [mem_ball, hr]; exact hlt
    · rw [hr]; positivity

/-- **Instance, a slice that is not flat**: `𝒫_θ`, every `θ > 0`, its identity chart, the surface
`{t = σ/2}` through the point `(0, apex)` of the particle: all the hypotheses of `exists_slice_flat` and
those of `exists_flat_cylinders` at once, and that the surface is `{t = 0}` in no ball. -/
theorem exists_slice_flat_instance :
    let A := particleStructure θ
    let C := Causal.staticCausality (SphHemiCone θ)
    let g := OpenPartialHomeomorph.refl (ParticleSpace θ)
    let p : ParticleSpace θ := (0, apex)
    T2Space (ParticleSpace θ) ∧ SigmaCompactSpace (ParticleSpace θ) ∧ A.IsParticleStructure ∧
      C.toPrecausality = A.precausality ∧ A.IsIso (particleStructure θ) g ∧
      IsStaticChart A g apex (fun y => Real.tan (rad y)) 0 ∧ A.IsSpacelikeSurface (coneGraph θ) ∧
      C.IsAcausal (coneGraph θ) ∧ C.IsAchronal (coneGraph θ) ∧ p ∈ g.source ∧ p ∈ coneGraph θ ∧
      p ∈ A.sing ∧ g p = (0, apex) ∧ IsGraphAt g (coneGraph θ) p (fun y => 1 / 2 * dist y apex) 1 ∧
      ∀ ρ > 0, ¬ ∀ q ∈ ball (g p) ρ, g.symm q ∈ coneGraph θ ↔ q.1 = 0 := by
  intro A C g p
  obtain ⟨h1, h2, h3, h4⟩ := coneGraph_spec (θ := θ)
  refine ⟨inferInstance, inferInstance, isParticleStructure_particle, eq_staticCausality_iff.2 rfl,
    isIso_refl _, isStaticChart_particle, h1, h2, h3, trivial, ?_, mem_particle_sing_iff.2 (rad_eq_zero.2 rfl),
    rfl, ⟨one_pos, fun _ _ => trivial, fun _ _ => Iff.rfl, fun y _ y' _ => coneGraph_strict y y'⟩,
    fun ρ hρ h => ?_⟩
  · change (0 : ℝ) = 1 / 2 * dist (apex : SphHemiCone θ) apex
    rw [dist_self, mul_zero]
  · obtain ⟨q, hq, hqS, hq0⟩ := h4 ρ hρ
    exact hq0 ((h q hq).1 hqS)

/-- **Instance for a Cauchy surface**, not compact: `ℝ × HypPlaneCone θ`, its level `{t = 0}`, the point
`p = (0, apex)` of the particle: a chart `g` into some `𝒫_{θ'}` with `g p = (t₀, apex)`, any `t₀`, with which
all the hypotheses of `exists_flat_cylinders_of_isCauchySurfaceFor` hold. -/
theorem exists_flat_cylinders_instance (t₀ : ℝ) :
    let A := (HypPlaneCone.selfConeStructure θ).fuchsK
    let S₀ : Set (ℝ × HypPlaneCone θ) := {x | x.1 = 0}
    let p : ℝ × HypPlaneCone θ := (0, HypPlaneCone.apex)
    T2Space (ℝ × HypPlaneCone θ) ∧ A.IsParticleStructure ∧
      A.IsCauchySurfaceFor (Causal.staticCausality (HypPlaneCone θ)) S₀ ∧
      Countable (ConnectedComponents S₀) ∧ ¬ IsCompact S₀ ∧ p ∈ S₀ ∧
      ∃ (θ' : ℝ) (_ : Fact (0 < θ')) (g : OpenPartialHomeomorph (ℝ × HypPlaneCone θ) (ParticleSpace θ')),
        A.IsIso (particleStructure θ') g ∧ p ∈ g.source ∧ g p = (t₀, apex) := by
  intro A S₀ p
  obtain ⟨h1, h2, h3, -, h4, h5, h6, h7⟩ :=
    SlicePushOffSeq.exists_slicePushOff_of_countable_components_instance θ
  obtain ⟨θ', hθ', g, -, g1, -, g2, g3, -⟩ := exists_particleChart h2 h7 univ_mem t₀
  exact ⟨h1, h2, h3, h4, h5, h6, θ', hθ', g, g3, g1, g2⟩

end Instances

end GX.SliceFlat
