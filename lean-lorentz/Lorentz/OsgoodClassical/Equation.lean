import Lorentz.OsgoodClassical.Energy
import Lorentz.QuasilinearCones.Equation
import Lorentz.Osgood.PushUp

/-!
# The light cones of a metric of Osgood modulus dominate its wave equation, among the solutions of class `C²`

Programme target `T-lor-osgood-classical` (`programme/roadmap.toml`). **No label is marked**: there is no paper and no ledger. Every dimension.

The equations are those of `Lorentz.WaveSystem` (`QuasilinearCones.Equation`): `∑ G^{αβ}(x, u, du) ∂_α ∂_β u = F(x, u, du)` on an open set `O` of a real normed space `V` of finite dimension,
for the maps `u` of class `C^k`, `k ≥ 2`, with values in a space `Z` of finite dimension. There the metric `G(x, u, du)⁻¹` of the solution was of class `C¹`. Here it has near each point a modulus
of continuity `C ω` with `∫₀ ds/ω = ∞`.

* `uniqueAcross`, **`dominates`**: the solution `u` is unique across the hypersurfaces of the closed light cones of `g = G(x, u, du)⁻¹`, and the causality of these cones dominates the equation at
  `u`: `u` is determined by the past and by the future.
* `dominates_of_coefficients`: the hypothesis on `G` itself: a modulus in `x`, and Lipschitz in `(u, du)`. Then the coefficients along `u` have the modulus `C (ω(r) + r)`, because `u` is of class `C²`.
* `metricWaveEquation g F k O`: `∑ g^{αβ}(x) ∂_α ∂_β u = F(x, u, du)`. **`metricWave_dominates`**: for `g` with `Metric.LocallyOsgood`, the closed light cones of `g` dominate it at each solution.
  `metricWave_dominates_of_isLocallyLipschitz`, `metricWave_dominates_of_logLipschitz`.
* **`linear_dominatesEquation`**: `∑ g^{αβ} ∂_α ∂_β u + b(du) + c u = h`, with `b` and `c` locally bounded, and nothing else, and `h` arbitrary.
* `eventuallyEq_of_mem_domain`: two solutions equal near a closed `S` are equal near `D⁺(S) ∪ D⁻(S)`.

## Comparison

* `Lorentz.WaveSystem.dominates` is the case `g` of class `C¹`: `osgoodAt_of_contDiffAt`.
* `Lorentz.RoughWaves`, in dimension `1 + 1` only: the equation is there in divergence form, `d * du = 0`, in the weak sense, and its solutions are rough. Its counterexample below Osgood's condition,
  `Lorentz.RoughWaves.exists_wave_not_dominated`, is a solution in `W^{1,1}` which is not Lipschitz, and the cones of the same metric do dominate among the solutions of class `C¹`. **So it is not a
  counterexample for the solutions of class `C²`**, and nothing here says that Osgood's condition is necessary in this class.

## Hypothesis checklist (`metricWave_dominates`)

| the target | here |
|---|---|
| `g` continuous, of local modulus `C ω` with `∫₀ ds/ω = ∞` | ✓ `Metric.LocallyOsgood`; `ω` and `C` may depend on the point |
| `F` locally Lipschitz in `(u, du)` | ✓ `LipschitzNear`, at the jets of the solution, locally uniformly in `x`; nothing is asked of its dependence on `x` |
| the solutions of class `C²` | ✓ `C^k`, `k ≥ 2` |
| `UniqueAcross`, and the bridge | ✓ `uniqueAcross`, `Causal.UniqueAcross.dominates` |
| a time orientation | carried, as the datum `τ` |

## SCOPE (disclosed)

* `O` is an open set of a vector space. The operator `□_g` has first order terms with `∂g`; for `g` locally Lipschitz they are bounded and `linear_dominatesEquation` applies to it where they are
  defined everywhere; for `g` of Osgood modulus only, they are not functions, and the equation is `∑ g^{αβ} ∂_α ∂_β u = F`.
* Not in divergence form.
* The proofs of `eventuallyEq_of_lt` and `uniqueAcross` are those of `Lorentz.WaveSystem`, with the new energy lemma.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module WaveUniqueness
open scoped Manifold ContDiff
open Causal (Equation localEquation zeroExt zeroExt_of_mem zeroExt_restrict_eventuallyEq UniqueAcross IncAt dAt)
open Lorentz.WaveSystem (contract jet jet_congr LipschitzNear lipschitzNear_of_contDiffAt SolvesAt eventually_opens_iff equation isSolution_iff isSolution_restrict_iff isLorentzTensor_inverse
  exists_norm_contract_le contract_sub_left contract_sub_right)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.OsgoodClassical

universe u v

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Z : Type v} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {G : V → Z × (V →L[ℝ] Z) → (V →L[ℝ] ℝ) →L[ℝ] V} {F : V → Z × (V →L[ℝ] Z) → Z} {k : ℕ∞ω}

/-! ### The local step -/

/-- **The local step**, for two solutions `u`, `v` near `p`: the coefficients `G(x, u, du)` of `u` have near `p` a modulus of continuity which satisfies Osgood's condition, they are symmetric, of
Lorentzian signature at `p`, and `dψ` is timelike at `p`. If `v = u` at the points near `p` where `ψ < ψ(p)`, then `v = u` near `p`. -/
theorem eventuallyEq_of_lt {u v : V → Z} {ψ : V → ℝ} {p : V} (hk : 2 ≤ k) (hu : ∀ᶠ x in 𝓝 p, SolvesAt G F k u x) (hv : ∀ᶠ x in 𝓝 p, SolvesAt G F k v x)
    (hG : LipschitzNear G p (jet u p)) (hF : LipschitzNear F p (jet u p)) (hGu : OsgoodAt (fun x ↦ G x (jet u x)) p)
    (hsymm : ∀ᶠ x in 𝓝 p, ∀ q q' : V →L[ℝ] ℝ, q (G x (jet u x) q') = q' (G x (jet u x) q)) (hψ : ContDiffAt ℝ 1 ψ p)
    (htime : fderiv ℝ ψ p (G p (jet u p) (fderiv ℝ ψ p)) < 0)
    (hL : ∀ q : V →L[ℝ] ℝ, q (G p (jet u p) (fderiv ℝ ψ p)) = 0 → q ≠ 0 → 0 < q (G p (jet u p) q)) (h : ∀ᶠ x in 𝓝 p, ψ x < ψ p → v x = u x) :
    v =ᶠ[𝓝 p] u := by
  have cu := hu.self_of_nhds.1.of_le hk
  have cv := hv.self_of_nhds.1.of_le hk
  have hd : fderiv ℝ ψ p ≠ 0 := fun h0 ↦ by rw [h0] at htime; simp at htime
  have hjet : ∀ {f : V → Z}, ContDiffAt ℝ 2 f p → ContinuousAt (jet f) p := fun hf ↦
    hf.continuousAt.prodMk (hf.fderiv_right (m := 0) (by norm_num)).continuousAt
  -- the two jets are equal at `p`
  have hj : jet v p = jet u p := by
    by_contra hne
    have h1 : ∀ᶠ x in 𝓝 p, ψ x < ψ p → jet v x = jet u x := by
      filter_upwards [h.eventually_nhds, hψ.eventually (by simp)] with x h1 h2 hx
      refine jet_congr ?_
      filter_upwards [h1, h2.continuousAt.eventually_lt_const hx] with y h4 h5 using h4 h5
    have h2 : ∀ᶠ x in 𝓝 p, jet v x - jet u x ≠ 0 := ((hjet cv).sub (hjet cu)).eventually_ne (sub_ne_zero.2 hne)
    obtain ⟨x, h3, h4, h5⟩ := ((SymmetricHyperbolic.eventually_frequently_lt hψ hd).self_of_nhds.and_eventually (h1.and h2)).exists
    exact h5 (sub_eq_zero.2 (h4 h3))
  obtain ⟨K₁, N₁, hN₁, h₁⟩ := hG
  obtain ⟨K₂, N₂, hN₂, h₂⟩ := hF
  have mu := (hjet cu).eventually (inter_mem hN₁ hN₂)
  have mv : ∀ᶠ x in 𝓝 p, jet v x ∈ N₁ ∩ N₂ := (hjet cv).eventually (by rw [hj]; exact inter_mem hN₁ hN₂)
  have hD : ContinuousAt (fderiv ℝ (fderiv ℝ v)) p :=
    ((cv.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  set A := ‖fderiv ℝ (fderiv ℝ v) p‖ + 1
  obtain ⟨K, hK0, hK⟩ := exists_norm_contract_le V Z
  have key : (fun x ↦ v x - u x) =ᶠ[𝓝 p] 0 := by
    refine eventuallyEq_zero_of_norm_contract_le (B := K₂ + K * (K₁ * A)) hGu hsymm (cv.sub cu) hψ htime hL ?_ (h.mono fun x hx hlt ↦ sub_eq_zero.2 (hx hlt))
    filter_upwards [hu, hv, mu, mv, h₁, h₂, hD.norm.eventually_lt_const (lt_add_one _), (cu.eventually (by simp)).eventually_nhds,
      (cv.eventually (by simp)).eventually_nhds] with x su sv xu xv l₁ l₂ hA du dv
    have d1 : fderiv ℝ (fun x ↦ v x - u x) =ᶠ[𝓝 x] fun x ↦ fderiv ℝ v x - fderiv ℝ u x := by
      filter_upwards [du, dv] with y y1 y2
      exact fderiv_fun_sub (y2.differentiableAt two_ne_zero) (y1.differentiableAt two_ne_zero)
    have d2 : fderiv ℝ (fderiv ℝ fun x ↦ v x - u x) x = fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ u) x := by
      rw [d1.fderiv_eq]
      exact fderiv_fun_sub ((dv.self_of_nhds.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        ((du.self_of_nhds.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have e1 : contract (G x (jet u x)) (fderiv ℝ (fderiv ℝ fun x ↦ v x - u x) x) =
        (F x (jet v x) - F x (jet u x)) - contract (G x (jet v x) - G x (jet u x)) (fderiv ℝ (fderiv ℝ v) x) := by
      rw [d2, contract_sub_right, contract_sub_left, su.2, sv.2]; abel
    rw [e1, d1.self_of_nhds]
    set z := ‖fderiv ℝ v x - fderiv ℝ u x‖ + ‖v x - u x‖
    have hz : dist (jet v x) (jet u x) ≤ z := by
      rw [dist_eq_norm, jet, jet, Prod.mk_sub_mk, Prod.norm_mk]
      exact max_le (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
    have b1 : ‖F x (jet v x) - F x (jet u x)‖ ≤ K₂ * z := by
      rw [← dist_eq_norm]; exact (l₂.dist_le_mul _ xv.2 _ xu.2).trans (by gcongr)
    have b2 : ‖G x (jet v x) - G x (jet u x)‖ ≤ K₁ * z := by
      rw [← dist_eq_norm]; exact (l₁.dist_le_mul _ xv.1 _ xu.1).trans (by gcongr)
    have b3 : ‖contract (G x (jet v x) - G x (jet u x)) (fderiv ℝ (fderiv ℝ v) x)‖ ≤ K * (K₁ * z * A) :=
      (hK _ _).trans (by gcongr)
    exact ((norm_sub_le _ _).trans (add_le_add b1 b3)).trans_eq (by ring)
  exact key.mono fun x hx ↦ sub_eq_zero.1 hx

/-! ### The theorem -/

variable {O : Opens V} {g : Metric V O} {u : O → Z}

/-- **The solution `u` is unique across the hypersurfaces of the closed light cones of `g`**, `g` being the metric with inverse `G(x, u, du)`, of Osgood modulus. -/
theorem uniqueAcross (hk : 2 ≤ k) (τ : TimeOrientation g) (hgG : ∀ x : O, G x (jet (zeroExt O u) x) = (g.form x).inverse)
    (hGu : ∀ x : O, OsgoodAt (fun y ↦ G y (jet (zeroExt O u) y)) (x : V))
    (hG : ∀ x : O, LipschitzNear G x (jet (zeroExt O u) x)) (hF : ∀ x : O, LipschitzNear F x (jet (zeroExt O u) x)) (hu : (equation G F k O).IsSolution u) :
    UniqueAcross τ.conePair.causal (equation G F k O) u := by
  have hu' := isSolution_iff.1 hu
  have hsymm : ∀ p : O, ∀ᶠ x in 𝓝 (p : V), ∀ q q' : V →L[ℝ] ℝ, q (G x (jet (zeroExt O u) x) q') = q' (G x (jet (zeroExt O u) x) q) := fun p ↦
    eventually_opens_iff.2 (Eventually.of_forall fun x ↦ by rw [hgG]; exact (isLorentzTensor_inverse (g.isLorentzForm_form x)).symm)
  -- the local step on `O`
  have step : ∀ {p : O} {f : O → Z} {ψ : V → ℝ} {n : V}, (∀ᶠ x : O in 𝓝 p, SolvesAt G F k (zeroExt O f) x) → ContDiffAt ℝ 1 ψ p →
      g.form p n = fderiv ℝ ψ p → g.form p n n < 0 → (∀ᶠ x : O in 𝓝 p, ψ x < ψ p → f x = u x) → f =ᶠ[𝓝 p] u := fun {p f ψ n} hf hψ hn hnt h ↦ by
    have hB := g.isLorentzForm_form p
    have hGn : (g.form p).inverse (fderiv ℝ ψ p) = n := by rw [← hn]; exact hB.isInvertible.inverse_apply_self n
    have h1 := eventuallyEq_of_lt (G := G) (F := F) (u := zeroExt O u) (v := zeroExt O f) (ψ := ψ) hk
      (eventually_opens_iff.2 (Eventually.of_forall hu')) (eventually_opens_iff.2 hf) (hG p) (hF p) (hGu p) (hsymm p) hψ
      (by rw [hgG, hGn, ← hn]; exact hnt) (fun q hq hq0 ↦ by
        rw [hgG] at hq ⊢
        rw [hGn] at hq
        have e1 : g.form p ((g.form p).inverse q) = q := hB.isInvertible.self_apply_inverse q
        have h1 : g.form p n ((g.form p).inverse q) = 0 := by rw [hB.symm, e1, hq]
        have h2 := hB.pos_of_orthogonal hnt h1 fun h ↦ hq0 (by rw [← e1, h, map_zero])
        rwa [e1] at h2)
      (eventually_opens_iff.2 (h.mono fun x hx hlt ↦ by rw [zeroExt_of_mem x.2, zeroExt_of_mem x.2]; exact hx hlt))
    exact (eventually_opens_iff.1 h1).mono fun x hx ↦ by rwa [zeroExt_of_mem x.2, zeroExt_of_mem x.2] at hx
  have hsol : ∀ {U : Opens O} {v : U → Z} {p : O}, v ∈ (equation G F k O).Sol U → p ∈ U → ∀ᶠ x : O in 𝓝 p, SolvesAt G F k (zeroExt O (zeroExt U v)) x :=
    fun {U v p} hv hp ↦ by filter_upwards [U.isOpen.mem_nhds hp] with x hx using hv x hx
  -- the function `φ` read on `V`, and its gradient
  have hφ : ∀ {U : Opens O} {φ : O → ℝ} {p : O}, p ∈ U → ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ φ U → IncAt τ.conePair.causal φ p →
      ContDiffAt ℝ 1 (zeroExt O φ) p ∧ ∃ n : V, g.form p n = fderiv ℝ (zeroExt O φ) p ∧ g.form p n n < 0 := fun {U φ p} hp hφ hinc ↦ by
    have e : (fun x : O ↦ zeroExt O φ x) = φ := funext fun x ↦ zeroExt_of_mem x.2
    have h1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) 1 φ p := (hφ.contMDiffAt (U.isOpen.mem_nhds hp)).of_le (by norm_cast)
    have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) 1 (zeroExt O φ) (p : V) := contMDiffAt_subtype_iff.1 (by rw [e]; exact h1)
    refine ⟨contMDiffAt_iff_contDiffAt.1 h2, ?_⟩
    obtain ⟨n, hn1, hn2⟩ := τ.exists_past_gradient (l := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) φ p) fun z hz ↦ hinc z hz
    have hnt : g.val p n n < 0 := by simpa [Metric.IsTimelike] using hn1.1
    refine ⟨n, ContinuousLinearMap.ext fun z ↦ ?_, hnt⟩
    refine (hn2 z).trans ?_
    have h3 := mfderiv_comp_opens_val (f := zeroExt O φ) (h2.mdifferentiableAt one_ne_zero) z
    rw [e, mfderiv_eq_fderiv] at h3
    exact h3
  constructor
  · intro U p hp v hv φ hφ1 hinc hvu
    obtain ⟨h1, n, h2, h3⟩ := hφ hp hφ1 hinc
    have h4 := step (hsol hv hp) h1 h2 h3 (by
      filter_upwards [U.isOpen.mem_nhds hp] with x hx hlt
      rw [zeroExt_of_mem x.2, zeroExt_of_mem p.2] at hlt
      rw [zeroExt_of_mem hx]
      exact hvu ⟨x, hx⟩ hlt)
    filter_upwards [h4] with x hx hxU
    rw [← hx, zeroExt_of_mem hxU]
  · intro U p hp v hv φ hφ1 hinc hvu
    obtain ⟨h1, n, h2, h3⟩ := hφ hp hφ1 hinc
    have h4 := step (ψ := fun x ↦ -zeroExt O φ x) (n := -n) (hsol hv hp) h1.neg (by rw [map_neg, h2, fderiv_fun_neg]) (by simpa using h3) (by
      filter_upwards [U.isOpen.mem_nhds hp] with x hx hlt
      rw [neg_lt_neg_iff, zeroExt_of_mem x.2, zeroExt_of_mem p.2] at hlt
      rw [zeroExt_of_mem hx]
      exact hvu ⟨x, hx⟩ hlt)
    filter_upwards [h4] with x hx hxU
    rw [← hx, zeroExt_of_mem hxU]

/-- **The closed light cones of a metric of Osgood modulus are those of its equation.** `u` is a solution on `O` of `∑ G^{αβ}(x, u, du) ∂_α ∂_β u = F(x, u, du)`, of class `C^k`, `k ≥ 2`, and
`G(x, u, du)` is the inverse of a Lorentzian metric `g` with a time orientation. Near each point the coefficients `G(x, u, du)` have a modulus `C ω` with `∫₀ ds/ω = ∞`. `G` and `F` are Lipschitz in
`(u, du)` near the jets of `u`, locally uniformly in `x`. Then the causality of the closed light cones of `g` dominates the equation at `u`. -/
theorem dominates (hk : 2 ≤ k) (τ : TimeOrientation g) (hgG : ∀ x : O, G x (jet (zeroExt O u) x) = (g.form x).inverse)
    (hGu : ∀ x : O, OsgoodAt (fun y ↦ G y (jet (zeroExt O u) y)) (x : V)) (hG : ∀ x : O, LipschitzNear G x (jet (zeroExt O u) x))
    (hF : ∀ x : O, LipschitzNear F x (jet (zeroExt O u) x)) (hu : (equation G F k O).IsSolution u) : τ.coneCausality.Dominates (equation G F k O) u := by
  haveI : ProperSpace V := FiniteDimensional.proper_real V
  haveI : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  exact (uniqueAcross hk τ hgG hGu hG hF hu).dominates τ.conePair_isRegularCone

/-- **Two solutions equal near a closed `S`** are equal near each point of `D⁺(S)` and of `D⁻(S)`, for the closed light cones of one of them. -/
theorem eventuallyEq_of_mem_domain (hk : 2 ≤ k) (τ : TimeOrientation g) (hgG : ∀ x : O, G x (jet (zeroExt O u) x) = (g.form x).inverse)
    (hGu : ∀ x : O, OsgoodAt (fun y ↦ G y (jet (zeroExt O u) y)) (x : V)) (hG : ∀ x : O, LipschitzNear G x (jet (zeroExt O u) x))
    (hF : ∀ x : O, LipschitzNear F x (jet (zeroExt O u) x)) (hu : (equation G F k O).IsSolution u) {v : O → Z} (hv : (equation G F k O).IsSolution v) {S : Set O}
    (hS : IsClosed S) (huv : ∀ x ∈ S, v =ᶠ[𝓝 x] u) {p : O} (hp : p ∈ τ.coneCausality.futureDomain ⊤ S ∪ τ.coneCausality.pastDomain ⊤ S) : v =ᶠ[𝓝 p] u :=
  (dominates hk τ hgG hGu hG hF hu).eventuallyEq_of_mem_union τ.conePair.causality_causallyArcConnected hS hv huv hp

/-- **With the hypothesis on `G`**: near the jet of `u` at each point, `G(x, j)` has in `x` a modulus `C ϖ` with `∫₀ ds/ϖ = ∞`, uniformly in `j`, and it is Lipschitz in `j`, uniformly in `x`. -/
theorem dominates_of_coefficients (hk : 2 ≤ k) (τ : TimeOrientation g) (hgG : ∀ x : O, G x (jet (zeroExt O u) x) = (g.form x).inverse)
    (hGx : ∀ x : O, ∃ ϖ, IsModulus ϖ ∧ Osgood ϖ ∧ ∃ C : ℝ, ∃ s ∈ 𝓝 (x : V), ∃ N ∈ 𝓝 (jet (zeroExt O u) x), ∀ y ∈ s, ∀ z ∈ s, ∀ j ∈ N, ‖G y j - G z j‖ ≤ C * ϖ ‖y - z‖)
    (hG : ∀ x : O, LipschitzNear G x (jet (zeroExt O u) x)) (hF : ∀ x : O, LipschitzNear F x (jet (zeroExt O u) x)) (hu : (equation G F k O).IsSolution u) :
    τ.coneCausality.Dominates (equation G F k O) u := by
  refine dominates hk τ hgG (fun x ↦ ?_) hG hF hu
  obtain ⟨ϖ, h1, h2, h3⟩ := hGx x
  have h4 := (isSolution_iff.1 hu x).1.of_le hk
  exact osgoodAt_comp_of_lipschitz h1 h2 h3 (hG x) ((h4.of_le (by norm_num)).prodMk (h4.fderiv_right (m := 1) (by norm_num))).exists_lipschitzOnWith

/-! ### The coefficients do not depend on the unknown -/

omit [FiniteDimensional ℝ V] in
theorem osgoodAt_form (hg : g.LocallyOsgood) (p : O) : OsgoodAt (zeroExt O g.form) (p : V) := by
  refine OsgoodAt.congr (f := g.coord p) (hg p) ?_
  filter_upwards [O.isOpen.mem_nhds p.2] with y hy
  rw [zeroExt_of_mem hy, g.coord_opens_model p hy]

/-- The inverse of a metric of Osgood modulus is of Osgood modulus. -/
theorem osgoodAt_inverse_form (hg : g.LocallyOsgood) (p : O) : OsgoodAt (fun x ↦ (zeroExt O g.form x).inverse) (p : V) := by
  have h1 : (zeroExt O g.form p).IsInvertible := by rw [zeroExt_of_mem p.2]; exact (g.isLorentzForm_form p).isInvertible
  exact (osgoodAt_form hg p).comp_lipschitz (H := ContinuousLinearMap.inverse) (h1.contDiffAt_map_inverse (n := 1)).exists_lipschitzOnWith

/-- **The equation** `∑ g^{αβ}(x) ∂_α ∂_β u = F(x, u, du)` on `O`, for the maps of class `C^k` with values in `Z`. -/
def metricWaveEquation (g : Metric V O) (F : V → Z × (V →L[ℝ] Z) → Z) (k : ℕ∞ω) : Equation O Z :=
  equation (fun x _ ↦ (zeroExt O g.form x).inverse) F k O

omit [FiniteDimensional ℝ Z] in
theorem metricWaveEquation_isSolution_iff {f : V → Z} : (metricWaveEquation g F k).IsSolution (fun x : O ↦ f x) ↔
    ∀ x : O, ContDiffAt ℝ k f x ∧ contract (g.form x).inverse (fderiv ℝ (fderiv ℝ f) x) = F x (jet f x) := by
  refine isSolution_restrict_iff.trans ⟨fun h x ↦ ?_, fun h x hx ↦ ?_⟩
  · have := h x x.2
    rwa [SolvesAt, zeroExt_of_mem x.2] at this
  · rw [SolvesAt, zeroExt_of_mem hx]
    exact h ⟨x, hx⟩

/-- **The closed light cones of `g` dominate `∑ g^{αβ} ∂_α ∂_β u = F(x, u, du)`**, in every dimension, among the solutions of class `C^k`, `k ≥ 2`: near each point `g` has a modulus of continuity
which satisfies Osgood's condition, and `F` is Lipschitz in `(u, du)` near the jets of `u`, locally uniformly in `x`. -/
theorem metricWave_dominates (hk : 2 ≤ k) (hg : g.LocallyOsgood) (τ : TimeOrientation g) (hF : ∀ x : O, LipschitzNear F x (jet (zeroExt O u) x))
    (hu : (metricWaveEquation g F k).IsSolution u) : τ.coneCausality.Dominates (metricWaveEquation g F k) u :=
  dominates hk τ (fun x ↦ by rw [zeroExt_of_mem x.2]) (osgoodAt_inverse_form hg) (fun _ ↦ ⟨0, univ, univ_mem, Eventually.of_forall fun _ ↦ LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp⟩)
    hF hu

/-- For a locally Lipschitz metric. -/
theorem metricWave_dominates_of_isLocallyLipschitz (hk : 2 ≤ k) (hg : g.IsLocallyLipschitz) (τ : TimeOrientation g) (hF : ∀ x : O, LipschitzNear F x (jet (zeroExt O u) x))
    (hu : (metricWaveEquation g F k).IsSolution u) : τ.coneCausality.Dominates (metricWaveEquation g F k) u :=
  metricWave_dominates hk (fun x ↦ osgoodAt_of_lipschitz (hg x)) τ hF hu

/-- For a log-Lipschitz metric. -/
theorem metricWave_dominates_of_logLipschitz (hk : 2 ≤ k) (hg : g.HasLocalModulus logModulus) (τ : TimeOrientation g) (hF : ∀ x : O, LipschitzNear F x (jet (zeroExt O u) x))
    (hu : (metricWaveEquation g F k).IsSolution u) : τ.coneCausality.Dominates (metricWaveEquation g F k) u :=
  metricWave_dominates hk (fun x ↦ ⟨logModulus, isConcaveModulus_logModulus.isModulus, osgood_logModulus, hg x⟩) τ hF hu

/-- **The linear equation** `∑ g^{αβ} ∂_α ∂_β u + b(du) + c u = h`, **with lower order terms which are only bounded**: `b` and `c` are locally bounded, `h` is any function. The closed light cones of
a metric `g` of Osgood modulus dominate it, at each solution. -/
theorem linear_dominatesEquation (hk : 2 ≤ k) (hg : g.LocallyOsgood) (τ : TimeOrientation g) {b : V → (V →L[ℝ] Z) →L[ℝ] Z} {c : V → Z →L[ℝ] Z} {h : V → Z}
    (hb : ∀ x : O, ∃ C, ∀ᶠ y in 𝓝 (x : V), ‖b y‖ ≤ C) (hc : ∀ x : O, ∃ C, ∀ᶠ y in 𝓝 (x : V), ‖c y‖ ≤ C) :
    τ.coneCausality.DominatesEquation (metricWaveEquation g (fun x j ↦ h x - b x j.2 - c x j.1) k) := fun _ hu ↦ by
  refine metricWave_dominates hk hg τ (fun x ↦ ?_) hu
  obtain ⟨C, hC⟩ := hb x
  obtain ⟨D, hD⟩ := hc x
  refine ⟨(C + D).toNNReal, univ, univ_mem, ?_⟩
  filter_upwards [hC, hD] with y h1 h2
  refine LipschitzOnWith.of_dist_le_mul fun i _ j _ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have e : h y - b y i.2 - c y i.1 - (h y - b y j.2 - c y j.1) = -(b y (i - j).2 + c y (i - j).1) := by rw [Prod.snd_sub, Prod.fst_sub, map_sub, map_sub]; abel
  rw [e, norm_neg]
  have h3 : ‖b y (i - j).2‖ ≤ C * ‖i - j‖ := ((b y).le_opNorm _).trans (mul_le_mul h1 (norm_snd_le _) (norm_nonneg _) ((norm_nonneg _).trans h1))
  have h4 : ‖c y (i - j).1‖ ≤ D * ‖i - j‖ := ((c y).le_opNorm _).trans (mul_le_mul h2 (norm_fst_le _) (norm_nonneg _) ((norm_nonneg _).trans h2))
  refine (norm_add_le _ _).trans ((add_le_add h3 h4).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)

end Lorentz.OsgoodClassical
