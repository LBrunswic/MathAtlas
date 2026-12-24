import Causal.Remarks.SingularSmooth
import Causal.Splitting

/-!
# A future causal vector field, parallel to the singular lines

Programme target T-loc-singular-vecteur (layer 3, the singular flat models).
**`lem:vecteur`** — `ETT.tex:1751`.

> Let $M$ be a singular flat spacetime. There exists a vector field $X$ on $M$ such that: $X$ is
> $\CC^1$ and non-singular; $X$ is future causal; for $p\in \sing(M)$, $X_p$ is parallel to the
> direction of the singular line through $p$. (`ETT.tex:1751–1759`)

The smooth structure is `smoothStructure hcov AxisChange.refl` (`Causal.Remarks.SingularSmooth`), that of
the cylindrical coordinates of the models. The proofs use the model coordinates only through their
translations in `t`, so they are written for every `AxisChange`.

**« Future causal »** (`IsFutureParallel`). At a regular point: the derivative of every flat chart
sends the vector to a non-zero future causal vector of `E^{1,2}` (`Flat.IsFutureCausal`). At a singular
point there is no flat chart, and the vector is asked to be `(c, 0)`, `c > 0`, in the coordinates
`(t, z)` of every chart into a model: tangent to the singular line `{z = 0}`, in the direction in which
`t` (`τ` on `E₀`) increases. One chart is enough:
two differ by a screw motion, which keeps `(1, 0)`. That such a field has causal orbits is
`Causal.Remarks.SingularFlow`.

## The argument (the paper's)

* The vertical field of a chart of `smoothAtlas` is `(1, 0)` in its coordinates. A flat chart reads a
  vertical line as a straight line, of direction `(1, 0)` on `E_κ` and `(1, (1, 0))`, null, on `E₀`
  (`exists_flat_vertical`), up to an isometry (`exists_flat_velocity`). At a singular point two model
  charts differ by a screw motion, which keeps `(1, 0)` (`modelChart_velocity`).
* A chart of `smoothAtlas` which contains a singular point is a model chart, so at a singular point only
  fields parallel to the line are added; no care is needed in choosing the cover.
* These vectors form a convex set (`convex_isFutureParallel`) which misses `0`, and a smooth partition
  of unity glues the vertical fields.

## What is proved (no `sorry` in this file)

* **`exists_vecteur`**: the field, `C^∞`, non-zero, `IsFutureParallel` at every point, on every
  Hausdorff, second countable `E_{≥0}`-manifold.
* `e0_vertical_null`: `∂_τ` is null at every point of `E₀` off the axis.
* Instances with a singular point: `vecteur_nonvacuous_e0`, `vecteur_nonvacuous_epi`.

## Hypothesis checklist

| paper | here |
|---|---|
| a singular flat spacetime | ✓ as ruled (DEC-25, DEC-150, DEC-151, DEC-152): `[SingularGXStructure (Flat.isom 2) (Minkowski 2) M]`, `SFALocal.MassACovered M`; ⚠ weakened: connected not used, and no causality condition |
| Hausdorff, second countable (part of « manifold ») | ✓ carried: `[T2Space M] [SecondCountableTopology M]` |
| `C¹`, non-singular | ✓ `C^∞`, `X x ≠ 0`, in the smooth structure of `prop:GX_sing_dec` (`Causal.Remarks.SingularSmooth`) |
| future causal | ✓ at a regular point: a non-zero future causal vector in every flat chart; ⚠ read at a singular point, where the flat metric is not defined: along the line, towards the future |
| parallel to the singular line | ✓ `(c, 0)`, `c > 0`, in every model chart |

## SCOPE (disclosed)

* The field may be null; nothing timelike or chronal is claimed, at a regular or at a singular point.
* No completeness and no flow here (`Causal.Remarks.SingularFlow`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Complex Manifold Bundle
open scoped ContDiff

universe u

namespace SingularSmooth

open MassAModelsInstance

/-- A shortcut: with the instances of `Causal.Splitting` in scope the search exceeds its budget. -/
noncomputable local instance instSMulIsom : SMul (Flat.isom 2) (Minkowski 2) :=
  (inferInstance : MulAction (Flat.isom 2) (Minkowski 2)).toSMul

/-! ### Future causal vectors of `E^{1,2}` -/

/-- The non-zero future causal vectors: `‖w₂‖ ≤ w₁`, `0 < w₁`. -/
theorem futureCausal_ne_zero_iff {w : Minkowski 2} :
    (Flat.IsFutureCausal w ∧ w ≠ 0) ↔ ‖w.2‖ ≤ w.1 ∧ 0 < w.1 := by
  rw [Flat.isFutureCausal_iff_norm_le]
  refine and_congr_right fun h => ⟨fun h0 => ?_, fun h0 h1 => by rw [h1] at h0; exact lt_irrefl _ h0⟩
  refine ((norm_nonneg _).trans h).lt_of_ne fun h1 => h0 ?_
  have h2 : w.2 = 0 := norm_eq_zero.1 (le_antisymm (h1 ▸ h) (norm_nonneg _))
  exact Prod.ext h1.symm h2

theorem smul_futureCausal {w : Minkowski 2} (hw : Flat.IsFutureCausal w ∧ w ≠ 0) {c : ℝ}
    (hc : 0 < c) : Flat.IsFutureCausal (c • w) ∧ c • w ≠ 0 := by
  rw [futureCausal_ne_zero_iff] at hw ⊢
  refine ⟨?_, mul_pos hc hw.2⟩
  rw [Prod.smul_snd, Prod.smul_fst, norm_smul, Real.norm_of_nonneg hc.le]
  exact mul_le_mul_of_nonneg_left hw.1 hc.le

theorem add_futureCausal {w w' : Minkowski 2} (hw : Flat.IsFutureCausal w ∧ w ≠ 0)
    (hw' : Flat.IsFutureCausal w' ∧ w' ≠ 0) : Flat.IsFutureCausal (w + w') ∧ w + w' ≠ 0 := by
  rw [futureCausal_ne_zero_iff] at hw hw' ⊢
  exact ⟨(norm_add_le _ _).trans (add_le_add hw.1 hw'.1), add_pos hw.2 hw'.2⟩

theorem isom_smul_add_vec (g : Flat.isom 2) (v w : Minkowski 2) :
    (g • (v + w) : Minkowski 2) =
      (g • v : Minkowski 2) + (g : Minkowski 2 ≃ᵃ[ℝ] Minkowski 2).linear w := by
  have := (g : Minkowski 2 ≃ᵃ[ℝ] Minkowski 2).map_vadd v w
  simp only [vadd_eq_add] at this
  rw [Flat.isom_smul_def, Flat.isom_smul_def, add_comm v w]
  exact this.trans (add_comm _ _)

theorem linear_futureCausal (g : Flat.isom 2) {w : Minkowski 2}
    (hw : Flat.IsFutureCausal w ∧ w ≠ 0) :
    Flat.IsFutureCausal ((g : Minkowski 2 ≃ᵃ[ℝ] Minkowski 2).linear w) ∧
      (g : Minkowski 2 ≃ᵃ[ℝ] Minkowski 2).linear w ≠ 0 :=
  ⟨Flat.lorentz.isFutureCausal_apply g.2 hw.1, fun h => hw.2 (by simpa using h)⟩

/-! ### The vertical field in the models -/

/-- The point of the model `o` at time `s` after `x`, on the same vertical line. -/
noncomputable def shiftPt {o : Option {κ : ℝ // 0 < κ}} (x : MassAModel o) (s : ℝ) : MassAModel o :=
  (modelCoord o).symm ((modelCoord o x).1 + s, (modelCoord o x).2)

theorem modelCoord_shiftPt {o : Option {κ : ℝ // 0 < κ}} (x : MassAModel o) (s : ℝ) :
    modelCoord o (shiftPt x s) = ((modelCoord o x).1 + s, (modelCoord o x).2) :=
  (modelCoord o).apply_symm_apply _

/-- **The vertical field is future causal in a flat chart**: off the axis, some chart of the maximal
a.e. atlas reads the vertical line as a straight line of future causal direction: `(1, 0)` on `E_κ`,
the null vector `(1, (1, 0))` on `E₀`. -/
theorem exists_flat_vertical : ∀ (o : Option {κ : ℝ // 0 < κ}) (x : MassAModel o),
    (modelCoord o x).2 ≠ 0 → ∃ c ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (MassAModel o),
      x ∈ c.source ∧ ∃ w : Minkowski 2, (Flat.IsFutureCausal w ∧ w ≠ 0) ∧
        ∀ᶠ s in 𝓝 (0 : ℝ), c (shiftPt x s) = c x + s • w
  | none, x, hx => by
    have hx' : (x : E0).2 ≠ 0 := hx
    have hsh : ∀ s, shiftPt (o := none) x s = (((x : E0).1 + s, (x : E0).2) : E0) := fun s => rfl
    refine ⟨E0.sectorChart x hx',
      E0GX.sectorAtlas_subset_aeAtlas (E0GX.sectorChart_mem_sectorAtlas hx'), E0.mem_sector_self hx',
      E0.nullToMink (2, 0, 0), ?_, Eventually.of_forall fun s => ?_⟩
    · rw [futureCausal_ne_zero_iff]
      have h1 : (E0.nullToMink (2, 0, 0)).1 = 1 := by simp [E0.nullToMink]
      have h2 : ‖(E0.nullToMink (2, 0, 0)).2‖ = 1 := by
        simp [E0.nullToMink, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      rw [h1, h2]; exact ⟨le_rfl, one_pos⟩
    · rw [hsh]
      show E0.nullToMink _ = E0.nullToMink _ + s • E0.nullToMink (2, 0, 0)
      rw [← map_smul, ← map_add]
      congr 1
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show 2 * ((x : E0).1 + s) + E0.rad x * E0.angle x x ^ 2 - E0.rad x =
          2 * (x : E0).1 + E0.rad x * E0.angle x x ^ 2 - E0.rad x + s * 2
        ring
      · show E0.rad _ = E0.rad _ + s * 0
        rw [mul_zero, add_zero]; rfl
      · show -(E0.rad _ * E0.angle _ _) = -(E0.rad _ * E0.angle _ _) + s * 0
        rw [mul_zero, add_zero]; rfl
  | some κ, x, hx => by
    haveI : Fact (0 < κ.1) := ⟨κ.2⟩
    have hx' : x ∈ regPart κ.1 := fun h => hx (massiveCoord_snd_eq_zero.2 h)
    obtain ⟨k, hk⟩ := EAlphaSector.exists_mem_chart_source hx'
    have hsh : ∀ s, shiftPt (o := some κ) x s = ((x.1 + s, x.2) : Massive κ.1) := fun s => by
      apply (massiveCoord κ.1).injective
      exact (massiveCoord κ.1).apply_symm_apply _
    refine ⟨EAlphaSector.chart k,
      EAlphaGX.sectorAtlas_subset_aeAtlas (EAlphaGX.chart_mem_sectorAtlas k), hk, (1, 0), ?_,
      Eventually.of_forall fun s => ?_⟩
    · rw [futureCausal_ne_zero_iff]; simp
    · rw [hsh]
      show EAlphaSector.chart k ((x.1 + s, x.2) : Massive κ.1) = _
      rw [EAlphaSector.chart_apply, EAlphaSector.chart_apply]
      refine Prod.ext ?_ ?_ <;> simp

/-! ### The charts along the vertical lines of a model chart -/

section Manifold

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {h : AxisChange}

omit [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] in
/-- Moving along `(1, 0)` in a model chart is moving vertically in the model: the change `h` of
coordinates commutes with the translations in `t`. -/
theorem modelChart_symm_vertical {o : Option {κ : ℝ // 0 < κ}}
    {f : OpenPartialHomeomorph M (MassAModel o)} (x : M) (s : ℝ) :
    (modelChart h f).symm (modelChart h f x + s • ((1, 0) : ℝ × ℂ)) = f.symm (shiftPt (f x) s) := by
  show f.symm ((modelCoord o).symm (h.toHomeo.symm (_ + _))) = _
  congr 1
  unfold shiftPt
  congr 1
  rw [Homeomorph.symm_apply_eq]
  have h1 := h.map_screw s 1 norm_one (modelCoord o (f x))
  rw [one_mul, one_mul] at h1
  rw [h1, modelChart_apply]
  refine Prod.ext ?_ ?_ <;> simp

/-- **At a regular point**, a flat chart `e` reads the vertical line of any chart `a` of
`smoothAtlas M h` as a straight line of future causal direction. -/
theorem exists_flat_velocity {a : OpenPartialHomeomorph M (ℝ × ℂ)} (ha : a ∈ smoothAtlas M h)
    {e : OpenPartialHomeomorph M (Minkowski 2)} (he : e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M)
    {x : M} (hxa : x ∈ a.source) (hxe : x ∈ e.source) :
    ∃ w : Minkowski 2, (Flat.IsFutureCausal w ∧ w ≠ 0) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), e (a.symm (a x + s • ((1, 0) : ℝ × ℂ))) = e x + s • w := by
  have hxr : x ∈ Reg (Flat.isom 2) (Minkowski 2) M := mem_support.2 ⟨e, he, hxe⟩
  -- the vertical line tends to `x`
  have hline : Tendsto (fun s : ℝ => a.symm (a x + s • ((1, 0) : ℝ × ℂ))) (𝓝 0) (𝓝 x) := by
    have h1 : Tendsto (fun s : ℝ => a x + s • ((1, 0) : ℝ × ℂ)) (𝓝 0) (𝓝 (a x)) := by
      have : Continuous fun s : ℝ => a x + s • ((1, 0) : ℝ × ℂ) := by fun_prop
      simpa using this.tendsto 0
    have h2 := (a.continuousAt_symm (a.map_source hxa)).tendsto.comp h1
    rwa [a.left_inv hxa] at h2
  -- from a line in some other flat chart `e'`, up to an isometry
  have key : ∀ (E : M → Minkowski 2) (g : Flat.isom 2) (w : Minkowski 2),
      (Flat.IsFutureCausal w ∧ w ≠ 0) → (∀ᶠ y in 𝓝 x, e y = g • E y) →
      (∀ᶠ s in 𝓝 (0 : ℝ), E (a.symm (a x + s • ((1, 0) : ℝ × ℂ))) = E x + s • w) →
      ∃ w : Minkowski 2, (Flat.IsFutureCausal w ∧ w ≠ 0) ∧
        ∀ᶠ s in 𝓝 (0 : ℝ), e (a.symm (a x + s • ((1, 0) : ℝ × ℂ))) = e x + s • w := by
    intro E g w hw hg hE
    refine ⟨_, linear_futureCausal g hw, ?_⟩
    filter_upwards [hline.eventually hg, hE] with s h1 h2
    rw [h1, h2, hg.self_of_nhds, isom_smul_add_vec, map_smul]
  rcases ha with ⟨e', he', rfl⟩ | ⟨o, f, ho, hf, rfl⟩
  · rw [flatChart_source] at hxa
    obtain ⟨g, hg⟩ := (isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2)
      M).1.1.eventually_smul_eq he' he hxa hxe
    refine key e' g (1, 0) (by rw [futureCausal_ne_zero_iff]; simp) hg ?_
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), e' x + s • ((1, 0) : Minkowski 2) ∈ e'.target := by
      have : Continuous fun s : ℝ => e' x + s • ((1, 0) : Minkowski 2) := by fun_prop
      refine this.continuousAt.eventually_mem (e'.open_target.mem_nhds ?_)
      simpa using e'.map_source hxa
    filter_upwards [hmem] with s hs
    show e' (e'.symm (planeCoord.symm (planeCoord (e' x) + s • ((1, 0) : ℝ × ℂ)))) = _
    have h1 : planeCoord.symm (planeCoord (e' x) + s • ((1, 0) : ℝ × ℂ)) =
        e' x + s • ((1, 0) : Minkowski 2) := by
      rw [map_add, planeCoord.symm_apply_apply, map_smul]
      congr 2
      rw [ContinuousLinearEquiv.symm_apply_eq, planeCoord_apply]
      simp
    rw [h1, e'.right_inv hs]
  · rw [modelChart_source] at hxa
    have hfr : f x ∈ Reg (Flat.isom 2) (Minkowski 2) (MassAModel o) := (hf.mem_reg_iff hxa).1 hxr
    have h0 : (modelCoord o (f x)).2 ≠ 0 := fun h0 => (mem_sing_model_iff o (f x)).2 ⟨ho, h0⟩ hfr
    obtain ⟨c, hc, hfc, w, hw, hcw⟩ := exists_flat_vertical o (f x) h0
    obtain ⟨g, hg⟩ := hf.regularOn.exists_smul_eq x ⟨hxa, hxr⟩ e he c hc hxe hfc
    refine key (c ∘ f) g⁻¹ w hw (hg.mono fun y hy => ?_) ?_
    · show e y = g⁻¹ • c (f y)
      rw [hy, inv_smul_smul]
    · have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), shiftPt (f x) s ∈ f.target := by
        have hcont : Continuous fun s : ℝ => shiftPt (f x) s :=
          (modelCoord o).symm.continuous.comp (by fun_prop)
        refine hcont.continuousAt.eventually_mem (f.open_target.mem_nhds ?_)
        have : shiftPt (f x) 0 = f x := by
          unfold shiftPt; rw [add_zero]; exact (modelCoord o).symm_apply_apply _
        rw [this]; exact f.map_source hxa
      filter_upwards [hmem, hcw] with s h1 h2
      show c (f _) = c (f x) + s • w
      rw [modelChart_symm_vertical, f.right_inv h1, h2]

/-- **At a singular point**, two model charts differ by a screw motion. -/
theorem exists_screw_modelChart {o o' : Option {κ : ℝ // 0 < κ}}
    {f : OpenPartialHomeomorph M (MassAModel o)} {f' : OpenPartialHomeomorph M (MassAModel o')}
    (hf : IsAEChart (Flat.isom 2) (Minkowski 2) f) (hf' : IsAEChart (Flat.isom 2) (Minkowski 2) f')
    {x : M} (hx : x ∈ f.source) (hx' : x ∈ f'.source)
    (hxs : x ∈ Sing (Flat.isom 2) (Minkowski 2) M) :
    ∃ (s : ℝ) (ζ : ℂ), ‖ζ‖ = 1 ∧ ∀ᶠ y in 𝓝 x,
      modelChart h f' y = ((modelChart h f y).1 + s, ζ * (modelChart h f y).2) := by
  obtain rfl : o = o' := SFALocal.eq_of_mem_singAt (SFALocal.mem_singAt_of_mem_source hf hx hxs)
    (SFALocal.mem_singAt_of_mem_source hf' hx' hxs)
  have hmem : f x ∈ (f.symm.trans f').source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨f.map_source hx, ?_⟩
    show f.symm (f x) ∈ f'.source
    rwa [f.left_inv hx]
  obtain ⟨s, ζ, hζ, hev⟩ := exists_screw o (hf.symm.trans hf') hmem
    fun h => hxs ((hf.mem_reg_iff hx).2 h)
  refine ⟨s, ζ, hζ, ?_⟩
  filter_upwards [(f.continuousAt hx).eventually hev, f.open_source.mem_nhds hx] with y hy hys
  have hy' : modelCoord o (f' y) = ((modelCoord o (f y)).1 + s, ζ * (modelCoord o (f y)).2) := by
    rw [← hy]
    show _ = modelCoord o (f' (f.symm (f y)))
    rw [f.left_inv hys]
  rw [modelChart_apply, modelChart_apply, hy', h.map_screw s ζ hζ]

/-- **At a singular point** a model chart reads the vertical line of any chart of `smoothAtlas M h` as
a vertical line. -/
theorem modelChart_velocity {a : OpenPartialHomeomorph M (ℝ × ℂ)} (ha : a ∈ smoothAtlas M h)
    {o : Option {κ : ℝ // 0 < κ}} {f : OpenPartialHomeomorph M (MassAModel o)}
    (hf : IsAEChart (Flat.isom 2) (Minkowski 2) f) {x : M} (hxa : x ∈ a.source)
    (hxf : x ∈ f.source) (hxs : x ∈ Sing (Flat.isom 2) (Minkowski 2) M) :
    ∀ᶠ s in 𝓝 (0 : ℝ), modelChart h f (a.symm (a x + s • ((1, 0) : ℝ × ℂ))) =
      modelChart h f x + s • ((1, 0) : ℝ × ℂ) := by
  rcases ha with ⟨e', he', rfl⟩ | ⟨o', f', ho', hf', rfl⟩
  · rw [flatChart_source] at hxa
    exact absurd (mem_support.2 ⟨e', he', hxa⟩) hxs
  · set a := modelChart h f' with ha
    have hxf' : x ∈ f'.source := by rwa [ha, modelChart_source] at hxa
    obtain ⟨t, ζ, -, hev⟩ := exists_screw_modelChart (h := h) hf' hf hxf' hxf hxs
    have hcont : Tendsto (fun s : ℝ => a x + s • ((1, 0) : ℝ × ℂ)) (𝓝 0) (𝓝 (a x)) := by
      have : Continuous fun s : ℝ => a x + s • ((1, 0) : ℝ × ℂ) := by fun_prop
      simpa using this.tendsto 0
    have hline := (a.continuousAt_symm (a.map_source hxa)).tendsto.comp hcont
    rw [a.left_inv hxa] at hline
    filter_upwards [hline.eventually hev,
      hcont.eventually (a.open_target.mem_nhds (a.map_source hxa))] with s h1 h2
    have h1' : modelChart h f (a.symm (a x + s • ((1, 0) : ℝ × ℂ))) =
        ((a (a.symm (a x + s • ((1, 0) : ℝ × ℂ)))).1 + t,
          ζ * (a (a.symm (a x + s • ((1, 0) : ℝ × ℂ)))).2) := h1
    rw [h1', hev.self_of_nhds, ← ha, a.right_inv h2]
    refine Prod.ext ?_ ?_
    · simp; ring
    · simp

end Manifold

/-! ### Tangent vectors: future causal, parallel to the singular line -/

section Field

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (ℝ × ℂ) M]

/-- The derivative of a coordinate map which is an analytic function of a chart of the atlas. -/
theorem hasMFDerivAt_of_compatAt [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a : OpenPartialHomeomorph M (ℝ × ℂ)} (ha : a ∈ atlas (ℝ × ℂ) M) {b : M → F}
    {x : M} (hx : x ∈ a.source) (h : CompatAt a b x) :
    ∃ L : (ℝ × ℂ) →L[ℝ] F, HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, F) b x
        (L.comp (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) a x)) ∧
      ∀ (u : ℝ × ℂ) (w : F), (∀ᶠ s in 𝓝 (0 : ℝ), b (a.symm (a x + s • u)) = b x + s • w) →
        L u = w := by
  haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  obtain ⟨⟨Φ, hΦ, hΦe⟩, -⟩ := h
  have hd : HasFDerivAt Φ (fderiv ℝ Φ (a x)) (a x) := (hΦ.differentiableAt (by simp)).hasFDerivAt
  have hamd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) a x :=
    mdifferentiableAt_atlas (I := 𝓘(ℝ, ℝ × ℂ)) ha hx
  refine ⟨fderiv ℝ Φ (a x), ?_, fun u w hw => ?_⟩
  · exact (HasMFDerivAt.comp x hd.hasMFDerivAt hamd.hasMFDerivAt).congr_of_eventuallyEq hΦe
  · have hcont : Tendsto (fun s : ℝ => a x + s • u) (𝓝 0) (𝓝 (a x)) := by
      have : Continuous fun s : ℝ => a x + s • u := by fun_prop
      simpa using this.tendsto 0
    have hline := (a.continuousAt_symm (a.map_source hx)).tendsto.comp hcont
    rw [a.left_inv hx] at hline
    have h1 : HasDerivAt (fun s : ℝ => a x + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (a x)
    have h2 : HasDerivAt (fun s : ℝ => Φ (a x + s • u)) (fderiv ℝ Φ (a x) u) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ h1
      simpa using hd
    have h3 : HasDerivAt (fun s : ℝ => b x + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (b x)
    refine h2.unique (h3.congr_of_eventuallyEq ?_)
    filter_upwards [hline.eventually hΦe, hw,
      hcont.eventually (a.open_target.mem_nhds (a.map_source hx))] with s e1 e2 e3
    have e1' : b (a.symm (a x + s • u)) = Φ (a (a.symm (a x + s • u))) := e1
    rw [← e2, e1', a.right_inv e3]

variable [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]

/-- **`v ∈ T_x M` is future causal, non-zero, and parallel to the singular line** if `x` is singular:
every flat chart at `x` (there is one iff `x` is regular) sends `v` to a non-zero future causal vector
of `E^{1,2}`; and if `x` is singular every chart into a model, in the model coordinates `(t, z)`, sends
it to some `(c, 0)`, `c > 0`: tangent to the line `{z = 0}`, towards increasing `t`. -/
def IsFutureParallel (h : AxisChange) (x : M) (v : TangentSpace 𝓘(ℝ, ℝ × ℂ) x) : Prop :=
  (∀ e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M, x ∈ e.source →
    Flat.IsFutureCausal (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, Minkowski 2) e x v : Minkowski 2) ∧
      (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, Minkowski 2) e x v : Minkowski 2) ≠ 0) ∧
  (x ∈ Sing (Flat.isom 2) (Minkowski 2) M → ∀ (o : Option {κ : ℝ // 0 < κ})
    (f : OpenPartialHomeomorph M (MassAModel o)), IsAEChart (Flat.isom 2) (Minkowski 2) f →
      x ∈ f.source →
        0 < (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (modelChart h f) x v : ℝ × ℂ).1 ∧
          (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (modelChart h f) x v : ℝ × ℂ).2 = 0)

variable {h : AxisChange}

theorem IsFutureParallel.smul {x : M} {v : TangentSpace 𝓘(ℝ, ℝ × ℂ) x} (hv : IsFutureParallel h x v)
    {c : ℝ} (hc : 0 < c) : IsFutureParallel h x (c • v) := by
  refine ⟨fun e he hx => ?_, fun hx o f hf hxf => ?_⟩
  · rw [ContinuousLinearMap.map_smul]
    exact smul_futureCausal (hv.1 e he hx) hc
  · have h1 := hv.2 hx o f hf hxf
    rw [ContinuousLinearMap.map_smul]
    exact ⟨mul_pos hc h1.1, (congrArg (c • ·) h1.2).trans (smul_zero c)⟩

theorem IsFutureParallel.add {x : M} {v v' : TangentSpace 𝓘(ℝ, ℝ × ℂ) x}
    (hv : IsFutureParallel h x v) (hv' : IsFutureParallel h x v') : IsFutureParallel h x (v + v') := by
  refine ⟨fun e he hx => ?_, fun hx o f hf hxf => ?_⟩
  · rw [ContinuousLinearMap.map_add]
    exact add_futureCausal (hv.1 e he hx) (hv'.1 e he hx)
  · have h1 := hv.2 hx o f hf hxf
    have h2 := hv'.2 hx o f hf hxf
    rw [ContinuousLinearMap.map_add]
    exact ⟨add_pos h1.1 h2.1, (congrArg₂ (· + ·) h1.2 h2.2).trans (add_zero 0)⟩

/-- These vectors form a convex set of `T_x M`. -/
theorem convex_isFutureParallel (h : AxisChange) (x : M) :
    Convex ℝ {v : TangentSpace 𝓘(ℝ, ℝ × ℂ) x | IsFutureParallel h x v} := by
  intro v hv w hw a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    rw [hab, zero_smul, one_smul, zero_add]; exact hw
  rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero] at hab
    rw [hab, zero_smul, one_smul, add_zero]; exact hv
  exact (IsFutureParallel.smul hv ha).add (IsFutureParallel.smul hw hb)

/-- **The vertical vector of any chart of the atlas is future causal and parallel to the line**: at a
regular point through `exists_flat_velocity`, at a singular one through `modelChart_velocity`. -/
theorem isFutureParallel_of_mfderiv [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M]
    (hat : atlas (ℝ × ℂ) M = smoothAtlas M h) {a : OpenPartialHomeomorph M (ℝ × ℂ)}
    (ha : a ∈ atlas (ℝ × ℂ) M) {x : M} (hx : x ∈ a.source) {v : TangentSpace 𝓘(ℝ, ℝ × ℂ) x}
    (hv : (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) a x v : ℝ × ℂ) = (1, 0)) : IsFutureParallel h x v := by
  have ha' : a ∈ smoothAtlas M h := hat ▸ ha
  refine ⟨fun e he hxe => ?_, fun hxs o f hf hxf => ?_⟩
  · have hc : CompatAt a e x := by
      have h1 := compatAt_smoothAtlas ha' (Or.inl ⟨e, he, rfl⟩ : flatChart e ∈ smoothAtlas M h) hx
        (by rwa [flatChart_source])
      exact h1.trans (compatAt_planeCoord e x).symm
    obtain ⟨L, hL, hLw⟩ := hasMFDerivAt_of_compatAt ha hx hc
    obtain ⟨w, hw, hev⟩ := exists_flat_velocity ha' he hx hxe
    have h2 : (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, Minkowski 2) e x v : Minkowski 2) = w := by
      rw [hL.mfderiv]
      show L (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) a x v) = w
      rw [hv]
      exact hLw _ _ hev
    rw [h2]; exact hw
  · have ho : o ≠ some twoPi :=
      ((mem_sing_model_iff o (f x)).1 fun h => hxs ((hf.mem_reg_iff hxf).2 h)).1
    have hc : CompatAt a (modelChart h f) x := compatAt_smoothAtlas ha' (Or.inr ⟨o, f, ho, hf, rfl⟩)
      hx (by rwa [modelChart_source])
    obtain ⟨L, hL, hLw⟩ := hasMFDerivAt_of_compatAt ha hx hc
    have h2 : (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (modelChart h f) x v : ℝ × ℂ) = (1, 0) := by
      rw [hL.mfderiv]
      show L (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) a x v) = _
      rw [hv]
      exact hLw _ _ (modelChart_velocity ha' hf hx hxf hxs)
    rw [h2]; exact ⟨one_pos, rfl⟩

omit [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] in
/-- The vertical field of a chart of the atlas. -/
theorem exists_vertical_section [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] (x₀ : M) :
    haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    ∃ V : (x : M) → TangentSpace 𝓘(ℝ, ℝ × ℂ) x,
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) M)) (chartAt (ℝ × ℂ) x₀).source ∧
      ∀ y ∈ (chartAt (ℝ × ℂ) x₀).source,
        (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (chartAt (ℝ × ℂ) x₀) y (V y) : ℝ × ℂ) = (1, 0) := by
  haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  refine ⟨fun y => tangentCoordChange 𝓘(ℝ, ℝ × ℂ) x₀ y y ((1, 0) : ℝ × ℂ), ?_, ?_⟩
  · intro y₀ hy₀
    rw [(trivializationAt (ℝ × ℂ) (TangentSpace 𝓘(ℝ, ℝ × ℂ)) x₀).contMDiffWithinAt_section
      _ (by simpa using hy₀)]
    have key : ∀ y ∈ (chartAt (ℝ × ℂ) x₀).source,
        (trivializationAt (ℝ × ℂ) (TangentSpace 𝓘(ℝ, ℝ × ℂ)) x₀
          ⟨y, tangentCoordChange 𝓘(ℝ, ℝ × ℂ) x₀ y y ((1, 0) : ℝ × ℂ)⟩).2 = ((1, 0) : ℝ × ℂ) := by
      intro y hy
      rw [TangentBundle.trivializationAt_apply]
      show tangentCoordChange 𝓘(ℝ, ℝ × ℂ) y x₀ y
        (tangentCoordChange 𝓘(ℝ, ℝ × ℂ) x₀ y y ((1, 0) : ℝ × ℂ)) = _
      have hy' : y ∈ (extChartAt 𝓘(ℝ, ℝ × ℂ) x₀).source := by rwa [extChartAt_source]
      have hyy : y ∈ (extChartAt 𝓘(ℝ, ℝ × ℂ) y).source := mem_extChartAt_source y
      rw [tangentCoordChange_comp ⟨⟨hy', hyy⟩, hy'⟩, tangentCoordChange_self hy']
    exact (contMDiffWithinAt_const (c := ((1, 0) : ℝ × ℂ))).congr key (key y₀ hy₀)
  · intro y hy
    rw [mfderiv_chartAt_eq_tangentCoordChange hy]
    have hy' : y ∈ (extChartAt 𝓘(ℝ, ℝ × ℂ) x₀).source := by rwa [extChartAt_source]
    have hyy : y ∈ (extChartAt 𝓘(ℝ, ℝ × ℂ) y).source := mem_extChartAt_source y
    exact (tangentCoordChange_comp ⟨⟨hy', hyy⟩, hy'⟩).trans (tangentCoordChange_self hy')

/-- **The gluing**: a smooth field of future causal vectors, parallel to the singular lines. -/
theorem exists_section_isFutureParallel [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (hat : atlas (ℝ × ℂ) M = smoothAtlas M h) :
    ∃ X : Cₛ^∞⟮𝓘(ℝ, ℝ × ℂ); ℝ × ℂ, (TangentSpace 𝓘(ℝ, ℝ × ℂ) : M → Type _)⟯,
      ∀ x : M, IsFutureParallel h x (X x) := by
  haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  refine exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, ℝ × ℂ) (n := ⊤)
    (F_fiber := ℝ × ℂ) (TangentSpace 𝓘(ℝ, ℝ × ℂ) : M → Type _)
    (fun x => {v | IsFutureParallel h x v}) (convex_isFutureParallel h) fun x₀ => ?_
  obtain ⟨V, hV, hV1⟩ := exists_vertical_section x₀
  exact ⟨(chartAt (ℝ × ℂ) x₀).source, (chartAt (ℝ × ℂ) x₀).open_source.mem_nhds
    (mem_chart_source _ x₀), V, hV, fun y hy =>
      isFutureParallel_of_mfderiv hat (chart_mem_atlas _ x₀) hy (hV1 y hy)⟩

/-- Such a vector is not zero. -/
theorem IsFutureParallel.ne_zero {x : M} {v : TangentSpace 𝓘(ℝ, ℝ × ℂ) x}
    (hcov : SFALocal.MassACovered M) (hv : IsFutureParallel h x v) : v ≠ 0 := by
  rintro rfl
  by_cases hx : x ∈ Reg (Flat.isom 2) (Minkowski 2) M
  · obtain ⟨e, he, hxe⟩ := mem_support.1 hx
    exact (hv.1 e he hxe).2 (ContinuousLinearMap.map_zero _)
  · obtain ⟨o, f, -, hf, hxf⟩ := exists_modelChart_of_mem_sing hcov hx
    have h1 := (hv.2 hx o f hf hxf).1
    rw [ContinuousLinearMap.map_zero] at h1
    exact lt_irrefl _ h1

end Field

/-! ### `lem:vecteur` -/

section Vecteur

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]

theorem isManifold_infty (hcov : SFALocal.MassACovered M) (h : AxisChange) :
    @IsManifold ℝ _ (ℝ × ℂ) _ _ (ℝ × ℂ) _ (modelWithCornersSelf ℝ (ℝ × ℂ)) ∞ M _
      (smoothStructure hcov h) := by
  letI := smoothStructure hcov h
  haveI := isManifold_smoothStructure hcov h
  exact IsManifold.of_le (n := ω) le_top

/-- `lem:vecteur` (`ETT.tex:1751`): on a Hausdorff, second countable `E_{≥0}`-manifold `M` with its
smooth structure there is a `C^∞` vector field `X` which at every point is non-zero, future causal in
every flat chart, and at every singular point tangent to the singular line, towards the future
(`IsFutureParallel`). The structure of the paper is `h = AxisChange.refl`; the proof is the same for
every `h`. The field may be null; nothing chronal is claimed. -/
theorem exists_vecteur [T2Space M] [SecondCountableTopology M] (hcov : SFALocal.MassACovered M)
    (h : AxisChange) :
    letI := smoothStructure hcov h
    haveI := isManifold_infty hcov h
    haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    ∃ X : Cₛ^∞⟮𝓘(ℝ, ℝ × ℂ); ℝ × ℂ, (TangentSpace 𝓘(ℝ, ℝ × ℂ) : M → Type _)⟯,
      ∀ x : M, X x ≠ 0 ∧ IsFutureParallel h x (X x) := by
  letI := smoothStructure hcov h
  haveI := isManifold_infty hcov h
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ℝ × ℂ) M
  obtain ⟨X, hX⟩ := exists_section_isFutureParallel (M := M) (h := h) rfl
  exact ⟨X, fun x => ⟨(hX x).ne_zero hcov, hX x⟩⟩

end Vecteur

/-! ### Instances: a BTZ line, a massive line; the vertical field of `E₀` is null -/

section WitnessE0

attribute [local instance] E0GX.singularGX

/-- `E₀` satisfies the hypotheses of `exists_vecteur`, with a non-empty BTZ line. -/
theorem vecteur_nonvacuous_e0 : T2Space E0 ∧ SecondCountableTopology E0 ∧
    SFALocal.MassACovered E0 ∧ (SFALocal.sing E0 0).Nonempty :=
  ⟨inferInstance, inferInstance, nonvacuous_e0.1, nonvacuous_e0.2.2⟩

/-- **The vertical field `∂_τ` of `E₀` is null off the axis**: a flat chart reads the vertical line
through `x` as a line of direction `w ≠ 0` with `Q(w) = 0`. So the field of the paper's proof is
causal and not timelike when a BTZ chart is used. -/
theorem e0_vertical_null {x : E0} (hx : x ∉ E0.axis) :
    ∃ c ∈ aeAtlas (Flat.isom 2) (Minkowski 2) E0, x ∈ c.source ∧ ∃ w : Minkowski 2, w ≠ 0 ∧
      Flat.minkQ w = 0 ∧ ∀ s : ℝ, c (x.1 + s, x.2) = c x + s • w := by
  have hx' : x.2 ≠ 0 := hx
  refine ⟨E0.sectorChart x hx',
    E0GX.sectorAtlas_subset_aeAtlas (E0GX.sectorChart_mem_sectorAtlas hx'), E0.mem_sector_self hx',
    E0.nullToMink (2, 0, 0), ?_, ?_, fun s => ?_⟩
  · intro h0
    have := E0.nullToMink.map_eq_zero_iff.1 h0
    simpa using congrArg Prod.fst this
  · rw [E0.minkQ_nullToMink]; simp
  · show E0.nullToMink _ = E0.nullToMink _ + s • E0.nullToMink (2, 0, 0)
    rw [← map_smul, ← map_add]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show 2 * (x.1 + s) + E0.rad x * E0.angle x x ^ 2 - E0.rad x =
        2 * x.1 + E0.rad x * E0.angle x x ^ 2 - E0.rad x + s * 2
      ring
    · show E0.rad x = E0.rad x + s * 0
      ring
    · show -(E0.rad x * E0.angle x x) = -(E0.rad x * E0.angle x x) + s * 0
      ring

end WitnessE0

section WitnessEPi

attribute [local instance] EAlphaGX.singularGX EAlphaGX.fact_pi_pos

/-- `E_π` satisfies the hypotheses of `exists_vecteur`, with a non-empty massive line. -/
theorem vecteur_nonvacuous_epi : T2Space (Massive Real.pi) ∧
    SecondCountableTopology (Massive Real.pi) ∧ SFALocal.MassACovered (Massive Real.pi) ∧
      (SFALocal.sing (Massive Real.pi) Real.pi).Nonempty :=
  ⟨inferInstance, (massiveCoord Real.pi).isEmbedding.secondCountableTopology, nonvacuous_epi.1,
    nonvacuous_epi.2.2⟩

end WitnessEPi

end SingularSmooth

end Causal
