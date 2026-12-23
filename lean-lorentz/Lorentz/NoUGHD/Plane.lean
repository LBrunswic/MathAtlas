import Lorentz.QuasilinearUniqueness.Examples

/-!
# ERS, Conjecture 4.81 in the plane: the data of the logarithmic spiral have no UGHD

Programme target T-loc-quasilinear-no-ughd (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:1053`, `:1077–1082`.

> We call a GHD $u_1 : U_1 \to \R$ a *unique globally hyperbolic development* (UGHD) iff for all other GHDs $u_2 : U_2 \to \R$ we have
> $u_1 = u_2$ on $U_1 \cap U_2$. (`:1053`)

The equation and the data are those of `Lorentz.QuasilinearUniqueness.Examples`: `g^{μν}(u) ∂_μ ∂_ν u = 0`, `g(u)(v, w) = -Re (e^{-2iu} v w)`; `S` is the
spiral `exp ((π/6) (1 + 2i) x)`, connected and embedded but **not closed in the plane**, a reading of « hypersurface » (`Lorentz.NoUGHD`); the angle on the image `spiralDom a b` of a band `{a < t < b}`, `a < 0 < b ≤ a + 4`, is a GHD.

* `WaveData.IsUniqueGHD`: a UGHD, for any equation. On `ℝ × X` it is `WaveData.IsUGHD` (`isUniqueGHD_iff_isUGHD`).
* **`spiralData_exists_ne`: every GHD `u : U → ℝ` of the data differs from another one at points of `U` arbitrarily near every point of `S`.**
  `spiralData_not_isUniqueGHD`: no GHD is a UGHD. `spiralData_not_uniquely_defined_near`: near no point of `S` is the solution uniquely defined.
* What the example is: `spiralG_not_subluminal`, `spiralG_not_superluminal`, for every flat Lorentzian metric; `spiralG_uniform`: in the frame turned by the
  angle `u` the metric is `diag(-1, 1)`; `spiralData_surface_not_isClosed`: the spiral accumulates at the origin.

The argument. `spiralMap (-η, x) = spiralMap (4 - η, x - 8)`: a point just before `S` in time is also reached from `S` after the time `4 - η`, one turn further
in. The band `]-δ, 4 - δ[`, `0 < δ < η`, contains `4 - η` and not `-η`; its solution has there an angle smaller by `2π` than the value that the continuity
of `u` asks.

## Hypothesis checklist

| paper | here |
|---|---|
| UGHD (`:1053`) | ✓ `IsUniqueGHD`. The paper gives the definition while it considers subluminal equations and an m-acausal `S`; the conjecture is about general equations, so neither is asked |
| « all other GHDs » | ✓ all GHDs, the given one included, for which the clause is empty |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u v w

namespace WaveData

section Def

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] (D : WaveData g K Sig) (F : ℝ → (V →L[ℝ] ℝ) → ℝ)

/-- **A unique globally hyperbolic development (UGHD)** (`ghd_02_19.tex:1053`), for any equation: a GHD `u : U → ℝ` such that every GHD
`u' : U' → ℝ` of the same data is equal to `u` on `U ∩ U'`. -/
def IsUniqueGHD (U : Opens V) (u : V → ℝ) : Prop :=
  D.IsGHD F U u ∧ ∀ (U' : Opens V) (u' : V → ℝ), D.IsGHD F U' u' → EqOn u u' (U ⊓ U' : Opens V)

end Def

/-- On `ℝ × X` it is `WaveData.IsUGHD`. -/
theorem isUniqueGHD_iff_isUGHD {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {g : ℝ → ((ℝ × X) →L[ℝ] ℝ) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ} {F : ℝ → ((ℝ × X) →L[ℝ] ℝ) → ℝ}
    {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
    [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] (D : WaveData g K Sig) {U : Opens (ℝ × X)} {u : ℝ × X → ℝ} :
    D.IsUniqueGHD F U u ↔ D.IsUGHD F U u := Iff.rfl

end WaveData

/-! ### Two parameters of one point -/

/-- One turn further in, after the time 4. -/
theorem spiralMap_turn (t x : ℝ) : spiralMap (t + 4, x - 8) = spiralMap (t, x) := by
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, ?_⟩
  apply Complex.ext
  · simp [spiralLog]; ring
  · simp [spiralLog]; ring

theorem spiralLog_turn_im (t x : ℝ) : (spiralLog (t + 4, x - 8)).im = (spiralLog (t, x)).im - 2 * Real.pi := by
  simp only [spiralLog]; ring

/-- The data at the point of parameter `x`. -/
theorem spiralData_val (x : ℝ) : spiralData.val x = (spiralLog (0, x)).im :=
  spiralU_map (a := -1) (b := 3) (by norm_num) (p := (0, x)) (by constructor <;> norm_num)

/-! ### No UGHD -/

/-- **Every GHD of the spiral data differs from another one, at points of its domain arbitrarily near every point of `S`.** The other one is the angle on
the image of a band `]-δ, 4 - δ[`. -/
theorem spiralData_exists_ne {U : Opens ℂ} {u : ℂ → ℝ} (hu : spiralData.IsGHD (fun _ _ ↦ 0) U u) (x : ℝ) {N : Set ℂ} (hN : N ∈ 𝓝 (spiralData.emb x)) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, spiralData.IsGHD (fun _ _ ↦ 0) (spiralDom (-δ) (4 - δ)) (spiralU (-δ) (4 - δ)) ∧
      ∃ z ∈ N, z ∈ U ⊓ spiralDom (-δ) (4 - δ) ∧ u z ≠ spiralU (-δ) (4 - δ) z := by
  have hxU : spiralMap (0, x) ∈ U := hu.2.1 ⟨x, rfl⟩
  have h0 : u (spiralMap (0, x)) = (spiralLog (0, x)).im := (hu.1.2 x hxU).1.trans (spiralData_val x)
  have hc : ContinuousAt u (spiralMap (0, x)) := hu.1.1.contDiffOn.continuousOn.continuousAt (U.isOpen.mem_nhds hxU)
  have h1 : ∀ᶠ z in 𝓝 (spiralMap (0, x)), z ∈ N ∧ z ∈ U ∧ (spiralLog (0, x)).im - 1 < u z :=
    (show ∀ᶠ z in 𝓝 (spiralMap (0, x)), z ∈ N from hN).and ((show ∀ᶠ z in 𝓝 (spiralMap (0, x)), z ∈ U from U.isOpen.mem_nhds hxU).and (hc.eventually (lt_mem_nhds (by rw [h0]; linarith))))
  have hm : Tendsto (fun η : ℝ ↦ spiralMap (-η, x)) (𝓝[>] 0) (𝓝 (spiralMap (0, x))) := by
    have : Continuous fun η : ℝ ↦ spiralMap (-η, x) := contDiff_spiralMap.continuous.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨η, ⟨hzN, hzU, hz⟩, hη⟩ := ((hm.eventually h1).and (Ioo_mem_nhdsGT one_pos)).exists
  have e : spiralMap (4 - η, x - 8) = spiralMap (-η, x) := by rw [← spiralMap_turn (-η)]; congr 2; ring
  have hb : ((4 - η, x - 8) : ℝ × ℝ) ∈ band ℝ (-(η / 2)) (4 - η / 2) := ⟨by change -(η / 2) < 4 - η; linarith [hη.1, hη.2], by
    change 4 - η < 4 - η / 2; linarith [hη.1]⟩
  refine ⟨η / 2, ⟨by linarith [hη.1], by linarith [hη.2]⟩, spiralData_isGHD (by linarith) (by linarith [hη.1]) (by linarith [hη.2]),
    spiralMap (-η, x), hzN, ⟨hzU, _, hb, e⟩, fun H ↦ ?_⟩
  rw [← e, spiralU_map (by linarith) hb, e, show ((4 - η, x - 8) : ℝ × ℝ) = (-η + 4, x - 8) by congr 1; ring, spiralLog_turn_im] at H
  have := Real.two_le_pi
  simp only [spiralLog] at H hz
  nlinarith [hη.1]

/-- **The printed sentence of Conjecture 4.81 for the spiral**, an `S` that is not closed: no globally hyperbolic development of these data is a UGHD. There is a GHD: `spiralData_isGHD`. -/
theorem spiralData_not_isUniqueGHD (U : Opens ℂ) (u : ℂ → ℝ) : ¬ spiralData.IsUniqueGHD (fun _ _ ↦ 0) U u := fun h ↦ by
  obtain ⟨δ, -, h', z, -, hz, hne⟩ := spiralData_exists_ne h.1 0 univ_mem
  exact hne (h.2 _ _ h' hz)

/-- **« There is no neighbourhood of `S` on which the solution is uniquely defined »** (`ghd_02_19.tex:1082`), and more: near no point of `S`. In every
neighbourhood `N` of a point of `S` two GHDs have different values at one point. -/
theorem spiralData_not_uniquely_defined_near (x : ℝ) {N : Set ℂ} (hN : N ∈ 𝓝 (spiralData.emb x)) :
    ∃ (U₁ U₂ : Opens ℂ) (u₁ u₂ : ℂ → ℝ), spiralData.IsGHD (fun _ _ ↦ 0) U₁ u₁ ∧ spiralData.IsGHD (fun _ _ ↦ 0) U₂ u₂ ∧
      ∃ z ∈ N, z ∈ U₁ ⊓ U₂ ∧ u₁ z ≠ u₂ z := by
  have h := spiralData_isGHD (a := -1) (b := 3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨δ, -, h', z, hz⟩ := spiralData_exists_ne h x hN
  exact ⟨_, _, _, _, h, h', z, hz⟩

/-! ### What the example is -/

theorem exists_ne_zero_apply_eq_zero (f : ℂ →L[ℝ] ℝ) : ∃ z : ℂ, z ≠ 0 ∧ f z = 0 := by
  by_cases h1 : f 1 = 0
  · exact ⟨1, one_ne_zero, h1⟩
  · refine ⟨(f Complex.I) • (1 : ℂ) - (f 1) • Complex.I, fun h ↦ h1 ?_, by simp only [map_sub, map_smul, smul_eq_mul]; ring⟩
    simpa using congrArg Complex.im h

/-- `z` is timelike for `g(arg z)`. -/
theorem spiralG_arg (z : ℂ) (p : ℂ →L[ℝ] ℝ) : spiralG z.arg p z z = -‖z‖ ^ 2 := by
  have e : z = ‖z‖ * Complex.exp (z.arg * Complex.I) := (Complex.norm_mul_exp_arg_mul_I z).symm
  have e2 : Complex.exp (-(2 * z.arg * Complex.I)) * z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    nth_rewrite 2 3 [e]
    rw [show Complex.exp (-(2 * z.arg * Complex.I)) * (‖z‖ * Complex.exp (z.arg * Complex.I)) * (‖z‖ * Complex.exp (z.arg * Complex.I)) =
      ‖z‖ ^ 2 * (Complex.exp (-(2 * z.arg * Complex.I)) * Complex.exp (z.arg * Complex.I) * Complex.exp (z.arg * Complex.I)) by ring,
      ← Complex.exp_add, ← Complex.exp_add]
    ring_nf; simp
  rw [spiralG_apply, e2, Complex.ofReal_re]

/-- `z` is spacelike for `g(arg z - π/2)`. -/
theorem spiralG_arg_sub (z : ℂ) (p : ℂ →L[ℝ] ℝ) : spiralG (z.arg - Real.pi / 2) p z z = ‖z‖ ^ 2 := by
  have e : Complex.exp (-(2 * ((z.arg - Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -Complex.exp (-(2 * z.arg * Complex.I)) := by
    rw [show -(2 * ((z.arg - Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -(2 * z.arg * Complex.I) + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have h := spiralG_arg z p
  rw [spiralG_apply] at h ⊢
  rw [e, neg_mul, neg_mul, Complex.neg_re, h, neg_neg]

/-- **The equation is subluminal for no flat Lorentzian metric `m`** (`:102`): some vector is causal for some `g(u)` and not for `m`. -/
theorem spiralG_not_subluminal {m : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hm : IsLorentzForm m) :
    ∃ (a : ℝ) (p : ℂ →L[ℝ] ℝ) (v : ℂ), v ≠ 0 ∧ spiralG a p v v ≤ 0 ∧ 0 < m v v := by
  obtain ⟨t, -, hpos⟩ := hm.signature
  obtain ⟨v, hv0, hv⟩ := exists_ne_zero_apply_eq_zero (m t)
  exact ⟨v.arg, 0, v, hv0, by rw [spiralG_arg]; exact neg_nonpos.2 (sq_nonneg _), hpos v hv hv0⟩

/-- **The equation is superluminal for no flat Lorentzian metric `m`** (`:102`): some vector is causal for `m` and not for some `g(u)`. -/
theorem spiralG_not_superluminal {m : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hm : IsLorentzForm m) :
    ∃ (a : ℝ) (p : ℂ →L[ℝ] ℝ) (v : ℂ), v ≠ 0 ∧ m v v ≤ 0 ∧ 0 < spiralG a p v v := by
  obtain ⟨t, ht, -⟩ := hm.signature
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht
  exact ⟨t.arg - Real.pi / 2, 0, t, ht0, ht.le, by rw [spiralG_arg_sub]; exact pow_pos (norm_pos_iff.2 ht0) 2⟩

/-- **The metric is uniformly Lorentzian**: in the frame `e^{ia}, i e^{ia}`, orthonormal for the Euclidean metric, `g(a, p)` is `diag(-1, 1)`. -/
theorem spiralG_uniform (a : ℝ) (p : ℂ →L[ℝ] ℝ) (v w : ℂ) :
    spiralG a p (Complex.exp (a * Complex.I) * v) (Complex.exp (a * Complex.I) * w) = -(v.re * w.re) + v.im * w.im := by
  rw [spiralG_apply, show Complex.exp (-(2 * a * Complex.I)) * (Complex.exp (a * Complex.I) * v) * (Complex.exp (a * Complex.I) * w) =
    (Complex.exp (-(2 * a * Complex.I)) * Complex.exp (a * Complex.I) * Complex.exp (a * Complex.I)) * (v * w) by ring,
    ← Complex.exp_add, ← Complex.exp_add]
  ring_nf
  simp
  ring

/-- **The spiral is not closed**: it accumulates at the origin. -/
theorem spiralData_surface_not_isClosed : ¬ IsClosed spiralData.surface := fun h ↦ by
  have h1 : Tendsto (fun x : ℝ ↦ spiralMap (0, x)) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [spiralMap, Complex.norm_exp, spiralLog]
    refine Real.tendsto_exp_atBot.comp ?_
    simpa using tendsto_id.const_mul_atBot (show (0 : ℝ) < Real.pi / 6 by positivity)
  obtain ⟨x, hx⟩ := h.mem_of_tendsto h1 (Eventually.of_forall fun x ↦ ⟨x, rfl⟩)
  exact Complex.exp_ne_zero _ hx

end Quasilinear

end Lorentz
