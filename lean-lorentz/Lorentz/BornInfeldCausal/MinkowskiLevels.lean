import Lorentz.BornInfeldCausal.Conformal

/-!
# Level sets of a function that are Cauchy surfaces of Minkowski space

Programme target T-loc-born-infeld-causal (`programme/roadmap.toml`; layer 3). **No label is marked.** A tool for the Cauchy surfaces of the proof of
Eperon–Reall–Sbierski 1802.03020, Lemma 3.39 (`ghd_02_19.tex:430`).

The level sets of a global time function are not Cauchy surfaces in general (the function can be bounded). They are when it follows the time `t` of
Minkowski space up to a constant on each `J⁺(y₀)` and `J⁻(y₀)`: `minkowskiTime_isCauchySurface_level`. The slices `t = s`: `minkowskiTime_isCauchySurface_slice`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- The translation by `-s` in time. -/
def timeTranslation (s : ℝ) : (ℝ × F) ≃ₘ^∞⟮𝓘(ℝ, ℝ × F), 𝓘(ℝ, ℝ × F)⟯ (ℝ × F) where
  toEquiv := Equiv.subRight ((s, 0) : ℝ × F)
  contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

omit [FiniteDimensional ℝ F] in
theorem timeTranslation_isConformalMap (s : ℝ) : (minkowski F).IsConformalMap (minkowski F) (timeTranslation (F := F) s) := by
  refine ⟨(timeTranslation (F := F) s).contMDiff.of_le (by simp), fun x ↦ ⟨1, one_pos, fun v w ↦ ?_⟩⟩
  have h : ∀ v, (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (timeTranslation (F := F) s) x v : ℝ × F) = v := fun v ↦ by
    have h1 : HasFDerivAt (timeTranslation (F := F) s) (ContinuousLinearMap.id ℝ (ℝ × F)) x := (hasFDerivAt_id x).sub_const _
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun A : (ℝ × F) →L[ℝ] ℝ × F ↦ A v) h1.fderiv
  change minkowskiForm F (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (timeTranslation (F := F) s) x v : ℝ × F)
    (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (timeTranslation (F := F) s) x w : ℝ × F) = 1 * minkowskiForm F v w
  rw [h, h, one_mul]

/-- **The slices `t = s` are Cauchy surfaces of Minkowski space.** -/
theorem minkowskiTime_isCauchySurface_slice (s : ℝ) : (minkowskiTime F).causality.IsCauchySurface {z : ℝ × F | z.1 = s} := by
  have h := ((timeTranslation_isConformalMap (F := F) s).isCauchySurface_iff_of_diffeomorph (minkowskiTime F)
    (minkowskiTime F) (by simp)).1 minkowskiTime_isCauchySurface
  convert h using 1
  ext z
  change z.1 = s ↔ z.1 - s = 0
  rw [sub_eq_zero]

/-- **Level sets that are Cauchy surfaces**: `f` is continuous, strictly increasing along `≤`, at least `t - C` on `J⁺(y₀)` and at most `t + C` on
`J⁻(y₀)`, with `C` depending on `y₀`. -/
theorem minkowskiTime_isCauchySurface_level {f : ℝ × F → ℝ} (hf : Continuous f)
    (hmono : ∀ x y, (minkowskiTime F).causality.le ⊤ x y → x ≠ y → f x < f y)
    (hup : ∀ y₀, ∃ C, ∀ y, (minkowskiTime F).causality.le ⊤ y₀ y → y.1 - C ≤ f y)
    (hdown : ∀ y₀, ∃ C, ∀ y, (minkowskiTime F).causality.le ⊤ y y₀ → f y ≤ y.1 + C) (s : ℝ) :
    (minkowskiTime F).causality.IsCauchySurface {z : ℝ × F | f z = s} := by
  intro I c hc
  have hle : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → (minkowskiTime F).causality.le ⊤ (c a) (c b) := fun a ha b hb h ↦ hc.1.le_of_le ha hb h
  obtain ⟨i₀, hi₀⟩ := hc.1.nonempty
  have hreach : ∀ r : ℝ, ∃ t ∈ I, (c t).1 = r := fun r ↦ by
    obtain ⟨_, ⟨⟨t, ht, rfl⟩, h⟩, -⟩ := minkowskiTime_isCauchySurface_slice (F := F) r I c hc
    exact ⟨t, ht, h⟩
  have hafter : ∀ {a b : ℝ}, a ∈ I → b ∈ I → (c a).1 < (c b).1 → (minkowskiTime F).causality.le ⊤ (c a) (c b) := by
    intro a b ha hb hab
    rcases le_total a b with h | h
    · exact hle a ha b hb h
    · rcases minkowskiTime_eq_or_fst_lt (hle b hb a ha h) with h' | h'
      · rw [h'] at hab; exact absurd hab (lt_irrefl _)
      · exact absurd hab h'.not_gt
  obtain ⟨C, hC⟩ := hup (c i₀)
  obtain ⟨D, hD⟩ := hdown (c i₀)
  obtain ⟨i₁, hi₁, h1⟩ := hreach (max ((c i₀).1 + 1) (s + C))
  obtain ⟨i₂, hi₂, h2⟩ := hreach (min ((c i₀).1 - 1) (s - D))
  have h3 : s ≤ f (c i₁) := by
    have := hC _ (hafter hi₀ hi₁ (by rw [h1]; exact (lt_add_one _).trans_le (le_max_left _ _)))
    rw [h1] at this
    linarith [le_max_right ((c i₀).1 + 1) (s + C)]
  have h4 : f (c i₂) ≤ s := by
    have := hD _ (hafter hi₂ hi₀ (by rw [h2]; exact (min_le_left _ _).trans_lt (sub_one_lt _)))
    rw [h2] at this
    linarith [min_le_right ((c i₀).1 - 1) (s - D)]
  obtain ⟨t, ht, hts⟩ := hc.1.ordConnected.isPreconnected.intermediate_value hi₂ hi₁ (hf.comp_continuousOn hc.1.continuousOn) ⟨h4, h3⟩
  refine ⟨c t, ⟨mem_image_of_mem c ht, hts⟩, ?_⟩
  rintro _ ⟨⟨r, hr, rfl⟩, hrs⟩
  have hrs : f (c r) = s := hrs
  have hts : f (c t) = s := hts
  by_contra hne
  rcases le_total r t with h | h
  · have := hmono _ _ (hle r hr t ht h) hne
    linarith
  · have := hmono _ _ (hle t ht r hr h) (Ne.symm hne)
    linarith

end Lorentz
