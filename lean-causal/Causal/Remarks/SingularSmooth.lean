import Causal.Remarks.SingularSmooth.Coordinates
import Causal.Remarks.SingularLocallyClosed

/-!
# The smooth structure of an `E_{≥0}`-manifold

Programme target T-loc-singular-smooth-structure (layer 3, the singular flat models).
**`prop:GX_sing_dec`** — `ETT.tex:1435`. **`rem:singular_flat_spacetime_therefore`** —
`ETT.tex:1508`, for `M` strongly causal as ruled by DEC-18; without it the remark fails (by hand, DEC-18).

> A $\mass{\geq 0}$-manifold $M$ is a smooth $3$-manifold and its singular locus is a closed
> $1$-submanifold. Furthermore, for every $\alpha\in \RR_+$, $\sing_\alpha(M)$ is a closed
> $1$-submanifold. (`ETT.tex:1436–1438`; Cor. 1.7 of `brunswic2021cauchy`)

> A singular flat spacetime is therefore a differential manifold and satisfies all the
> hypotheses of Geroch's Theorem \ref{theo:geroch}. (`ETT.tex:1509–1510`)

**Which structure.** The one of the source of the statement. `brunswic2021cauchy` defines the models by
a metric « on `ℝ³` where `(t, r, θ)` », resp. `(τ, r, θ)`, « are cylindrical coordinates of `ℝ³` »
(`papers/btz`, `BTZ_1.tex:267–268`; the angle there makes a full turn), so a model has the smooth
structure of `ℝ³`, and Cor. 1.7 gives `M` the one its charts carry. In that structure the following
are charts into `ℝ × ℂ`: the flat charts of `Reg M` (the maximal a.e. atlas), and the charts into the
models, read in `(t, r e^{2πiθ/κ})` on `E_κ`, `κ > 0` (`θ ∈ ℝ/κℤ` as in `ETT.tex:1327–1329`), and in
`(τ, r e^{iθ})` on `E₀`.

## The argument

* *Off the singular lines* a flat chart of a model develops the angle: `(t, r e^{iθ})` on a sector of
  `E_κ`, `(τ, r, θ) ↦ (2τ + rθ² − r, r, −rθ)` (null coordinates) on `E₀`. With `r > 0` and a branch of
  `θ` these and the model coordinates are analytic functions of each other
  (`Causal.Remarks.SingularSmooth.Coordinates`). The flat transitions are affine.
* *On a singular line* two charts of `M` are into the same model and differ by a screw motion
  `(t, z) ↦ (t + s, ζz)`, `|ζ| = 1` (`BPrimeEAlpha.exists_eqOn_rotShift`,
  `BPrimeE0.exists_eqOn_rotE0_tauShift`): affine.
* *At `κ = 2π`* the line is regular and `(t, r e^{iθ})` is a flat chart.

Nothing on the line but its screw motions was used, so any change `h` of the model coordinates which
commutes with them and is analytic off the axis (`AxisChange`) gives a structure too, for the shear
`(t + |z|, z)` a different one.

## What is proved (no `sorry` in this file)

* `smoothStructure hcov h` (a definition, not an instance), analytic: `isManifold_smoothStructure`.
* **`exists_smooth_structure`** (`h` the identity): analytic, smooth, with the charts above; **the
  only** structure with these charts; `sing(M)` and every `sing_α(M)`, `α ≥ 0`, closed 1-submanifolds
  (`IsClosedLineSubmanifold`: closed, with slice charts). The dimension is `finrank_model`.
* **`trans_mem_maxAtlas`**: an a.e. isomorphism chart between two `E_{≥0}`-manifolds pulls charts back
  to charts (Cor. 1.6 of `brunswic2021cauchy`, for open partial homeomorphisms).
* **`exists_two_smooth_structures`**: the flat structure of `Reg M` does not determine the structure.
  If `M` has a singular point, `(t, z)` and `(t + |z|, z)` give two analytic structures, both with the
  flat charts and with `sing(M)`, `sing_α(M)` closed 1-submanifolds, different as `C^n` structures for
  every `n ≠ 0`. `trans_mem_maxAtlas` holds for both, so naturality does not choose either. The choice
  is in the definition of the models, above: the second is not the structure of the source.
* `singular_flat_spacetime_therefore`: the remark, under DEC-18: the structure, every hypothesis which
  `theo:geroch` prints (`ETT.tex:1257–1261`), and the one DEC-148 adds, local causal closedness.
* Instances with a singular point: `nonvacuous_e0`, `nonvacuous_epi`.

## Hypothesis checklist

| paper | here |
|---|---|
| an `E_{≥0}`-manifold | ⚠ read (DEC-25): `[SingularGXStructure (Flat.isom 2) (Minkowski 2) M]`, `SFALocal.MassACovered M` |
| Hausdorff, second countable (part of « manifold ») | ⚠ weakened: not used for the structure; carried by the remark |
| « smooth 3-manifold » | ✓ analytic, over `ℝ × ℂ`, in the structure above, that of `brunswic2021cauchy` |
| « closed 1-submanifold » | ⚠ read: closed, with slice charts; the empty set is one |
| `sing_α(M)` | ⚠ read: `SFALocal.sing M α` (empty at `α = 2π`, DEC-74) |
| the remark: strong causality | ⚠ strengthened, as ruled (DEC-18) |
| the remark: « locally causally convex » (`theo:geroch`, l.1258) | ✓ `StronglyCausal`: a basis of causally convex neighbourhoods (l.662–666, DEC-7; l.1216) |
| the remark: « all the hypotheses of Geroch's Theorem » | ✓ those printed and DEC-148's; `theo:geroch` needs no other (`Causal.GerochClosedOnly`) |

## SCOPE (disclosed)

* The two structures of `exists_two_smooth_structures` are compared on the same `M`: the identity is
  not a diffeomorphism. Whether they are diffeomorphic by another map is not stated.
* No statement about the flat metric at the singular lines, and none about curves or time functions.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Complex
open scoped ContDiff

universe u v

namespace SingularSmooth

open MassAModelsInstance

/-! ### Changes of the model coordinates -/

/-- **A change of the coordinates `(t, z)` of the models**: a homeomorphism of `ℝ × ℂ` commuting with
the translations in `t` and the rotations in `z`, preserving the axis `{z = 0}`, and analytic with
analytic inverse off the axis. Nothing is asked at the axis. -/
structure AxisChange where
  /-- The homeomorphism. -/
  toHomeo : ℝ × ℂ ≃ₜ ℝ × ℂ
  map_screw : ∀ (s : ℝ) (ζ : ℂ), ‖ζ‖ = 1 → ∀ p : ℝ × ℂ,
    toHomeo (p.1 + s, ζ * p.2) = ((toHomeo p).1 + s, ζ * (toHomeo p).2)
  snd_eq_zero : ∀ p, (toHomeo p).2 = 0 ↔ p.2 = 0
  contDiffAt : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ContDiffAt ℝ ω toHomeo p
  contDiffAt_symm : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ContDiffAt ℝ ω toHomeo.symm p

/-- No change. -/
noncomputable def AxisChange.refl : AxisChange where
  toHomeo := Homeomorph.refl _
  map_screw _ _ _ _ := rfl
  snd_eq_zero _ := Iff.rfl
  contDiffAt _ _ := contDiffAt_id
  contDiffAt_symm _ _ := contDiffAt_id

/-- **The shear `(t, z) ↦ (t + |z|, z)`.** -/
noncomputable def AxisChange.shear : AxisChange where
  toHomeo :=
    { toFun := fun p => (p.1 + ‖p.2‖, p.2)
      invFun := fun p => (p.1 - ‖p.2‖, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  map_screw s ζ hζ p := by
    refine Prod.ext ?_ rfl
    show p.1 + s + ‖ζ * p.2‖ = p.1 + ‖p.2‖ + s
    rw [norm_mul, hζ, one_mul]; ring
  snd_eq_zero _ := Iff.rfl
  contDiffAt p hp :=
    (contDiffAt_fst.add ((contDiffAt_norm ℝ hp).comp p contDiffAt_snd)).prodMk contDiffAt_snd
  contDiffAt_symm p hp :=
    (contDiffAt_fst.sub ((contDiffAt_norm ℝ hp).comp p contDiffAt_snd)).prodMk contDiffAt_snd

theorem AxisChange.shear_apply (p : ℝ × ℂ) : AxisChange.shear.toHomeo p = (p.1 + ‖p.2‖, p.2) := rfl

/-! ### The models of the family -/

section Models

/-- **The coordinates of the models of `E_{≥0}`**: `(τ, r e^{iθ})` on `E₀`, `(t, r e^{2πiθ/κ})` on
`E_κ`. -/
noncomputable def modelCoord : ∀ o : Option {κ : ℝ // 0 < κ}, MassAModel o ≃ₜ ℝ × ℂ
  | none => Homeomorph.refl E0
  | some κ => haveI : Fact (0 < κ.1) := ⟨κ.2⟩; massiveCoord κ.1

/-- The singular locus of a model is `{z = 0}`, but for `E_{2π}`, where it is empty. -/
theorem mem_sing_model_iff : ∀ (o : Option {κ : ℝ // 0 < κ}) (y : MassAModel o),
    y ∈ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o) ↔
      o ≠ some twoPi ∧ (modelCoord o y).2 = 0
  | none, y => by
    exact (SFALocal.mem_sing_e0_iff y).trans ⟨fun h => ⟨fun h' => Option.some_ne_none _ h'.symm, h⟩,
      fun h => h.2⟩
  | some κ, y => by
    haveI : Fact (0 < κ.1) := ⟨κ.2⟩
    have h0 : (modelCoord (some κ) y).2 = 0 ↔ y ∈ singLine κ.1 := massiveCoord_snd_eq_zero
    rw [h0]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := SFALocal.massive_mem_sing (κ := κ.1) h
      exact ⟨fun h3 => h1 (congrArg Subtype.val (Option.some.inj h3)), h2⟩
    · rintro ⟨h1, h2⟩
      have h3 : κ.1 ≠ 2 * Real.pi := fun h => h1 (congrArg some (Subtype.ext h))
      have := EAlphaGX.sing_eq (α := κ.1) h3
      exact this.ge h2

/-- At a regular point, every chart of the maximal a.e. atlas of a model and its coordinates
determine each other analytically. -/
theorem compatAt_model : ∀ (o : Option {κ : ℝ // 0 < κ})
    {c : OpenPartialHomeomorph (MassAModel o) (Minkowski 2)},
    c ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (MassAModel o) → ∀ {y : MassAModel o}, y ∈ c.source →
      CompatAt c (modelCoord o) y
  | none, _, hc, _, hy => compatAt_aeAtlas_e0 hc hy
  | some κ, _, hc, _, hy => haveI : Fact (0 < κ.1) := ⟨κ.2⟩; compatAt_aeAtlas_massiveCoord hc hy

/-- **Near a singular point, an a.e. isomorphism chart of a model into itself is a screw motion in
the model coordinates**: `(t, z) ↦ (t + s, ζz)`, `|ζ| = 1`. -/
theorem exists_screw : ∀ (o : Option {κ : ℝ // 0 < κ})
    {ψ : OpenPartialHomeomorph (MassAModel o) (MassAModel o)},
    IsAEChart (Flat.isom 2) (Minkowski 2) ψ → ∀ {p : MassAModel o}, p ∈ ψ.source →
      p ∈ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o) →
      ∃ (s : ℝ) (ζ : ℂ), ‖ζ‖ = 1 ∧ ∀ᶠ x in 𝓝 p,
        modelCoord o (ψ x) = ((modelCoord o x).1 + s, ζ * (modelCoord o x).2)
  | none, ψ, hψ, p, hp, hps => by
    obtain ⟨φ, t, O, hpO, -, heq⟩ := BPrimeE0.exists_eqOn_rotE0_tauShift (ψ := ψ) hψ hp
      ((SFALocal.mem_sing_e0_iff p).1 hps)
    refine ⟨t, cexp (φ * I), norm_exp_ofReal_mul_I φ, ?_⟩
    filter_upwards [O.isOpen.mem_nhds hpO] with x hx
    exact heq x hx
  | some κ, ψ, hψ, p, hp, hps => by
    haveI : Fact (0 < κ.1) := ⟨κ.2⟩
    obtain ⟨h1, h2⟩ := SFALocal.massive_mem_sing (κ := κ.1) hps
    obtain ⟨s, c, O, hpO, -, heq⟩ := BPrimeEAlpha.exists_eqOn_rotShift (α := κ.1) h1 (ψ := ψ) hψ hp h2
    refine ⟨s, (AddCircle.toCircle c : ℂ), Circle.norm_coe _, ?_⟩
    filter_upwards [O.isOpen.mem_nhds hpO] with x hx
    show massiveCoord κ.1 (ψ x) = _
    rw [heq x hx]
    exact Prod.ext rfl (coneCoord_rot c x.2)

end Models

/-! ### The smooth charts of an `E_{≥0}`-manifold -/

section Manifold

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]

/-- A chart of the maximal a.e. atlas (a flat chart of `Reg M`), read in `ℝ × ℂ`. -/
noncomputable def flatChart (e : OpenPartialHomeomorph M (Minkowski 2)) :
    OpenPartialHomeomorph M (ℝ × ℂ) :=
  e.trans planeCoord.toHomeomorph.toOpenPartialHomeomorph

/-- A chart into a model, followed by the model coordinates changed by `h`. -/
noncomputable def modelChart (h : AxisChange) {o : Option {κ : ℝ // 0 < κ}}
    (f : OpenPartialHomeomorph M (MassAModel o)) : OpenPartialHomeomorph M (ℝ × ℂ) :=
  f.trans ((modelCoord o).trans h.toHomeo).toOpenPartialHomeomorph

omit [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] in
theorem flatChart_source (e : OpenPartialHomeomorph M (Minkowski 2)) :
    (flatChart e).source = e.source := by simp [flatChart]

omit [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] in
theorem modelChart_source (h : AxisChange) {o : Option {κ : ℝ // 0 < κ}}
    (f : OpenPartialHomeomorph M (MassAModel o)) : (modelChart h f).source = f.source := by
  simp [modelChart]

omit [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] in
theorem modelChart_apply (h : AxisChange) {o : Option {κ : ℝ // 0 < κ}}
    (f : OpenPartialHomeomorph M (MassAModel o)) (x : M) :
    modelChart h f x = h.toHomeo (modelCoord o (f x)) := rfl

/-- Two flat charts. -/
theorem compatAt_flat_flat {e e' : OpenPartialHomeomorph M (Minkowski 2)}
    (he : e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M)
    (he' : e' ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M) {x : M} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) : CompatAt (flatChart e) (flatChart e') x := by
  obtain ⟨g, hg⟩ :=
    (isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2) M).1.1.eventually_smul_eq he he' hx hx'
  exact ((compatAt_planeCoord e x).symm.trans (compatAt_smul hg)).trans (compatAt_planeCoord e' x)

/-- A flat chart and a model chart; the model `E_{2π}` is allowed with its own coordinates only,
since there the change `h` need not be smooth on the line, which is regular. -/
theorem compatAt_flat_model {h : AxisChange} {e : OpenPartialHomeomorph M (Minkowski 2)}
    (he : e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M) {o : Option {κ : ℝ // 0 < κ}}
    {f : OpenPartialHomeomorph M (MassAModel o)} (hf : IsAEChart (Flat.isom 2) (Minkowski 2) f)
    (ho : o ≠ some twoPi ∨ h = AxisChange.refl) {x : M} (hx : x ∈ e.source) (hx' : x ∈ f.source) :
    CompatAt (flatChart e) (modelChart h f) x := by
  have hxr : x ∈ Reg (Flat.isom 2) (Minkowski 2) M := mem_support.2 ⟨e, he, hx⟩
  have hfr : f x ∈ Reg (Flat.isom 2) (Minkowski 2) (MassAModel o) := (hf.mem_reg_iff hx').1 hxr
  obtain ⟨c, hc, hfc⟩ := mem_support.1 hfr
  obtain ⟨g, hg⟩ := hf.regularOn.exists_smul_eq x ⟨hx', hxr⟩ e he c hc hx hfc
  have h1 : CompatAt e (c ∘ f) x := compatAt_smul hg
  have h2 : CompatAt (c ∘ f) (modelCoord o ∘ f) x :=
    (compatAt_model o hc hfc).comp (f.continuousAt hx')
  refine ((compatAt_planeCoord e x).symm.trans (h1.trans h2)).trans ?_
  rcases ho with ho | rfl
  · have h0 : (modelCoord o (f x)).2 ≠ 0 := fun h0 => ((mem_sing_model_iff o (f x)).2 ⟨ho, h0⟩) hfr
    refine compatAt_of_leftInverse (Φ := h.toHomeo) (Ψ := h.toHomeo.symm)
      (Eventually.of_forall fun _ => rfl) (h.contDiffAt _ h0) (h.contDiffAt_symm _ ?_)
      h.toHomeo.symm_apply_apply
    exact fun h3 => h0 ((h.snd_eq_zero _).1 h3)
  · exact compatAt_of_leftInverse (Φ := id) (Ψ := id) (Eventually.of_forall fun _ => rfl)
      contDiffAt_id contDiffAt_id fun _ => rfl

/-- Two model charts. -/
theorem compatAt_model_model {h : AxisChange} {o o' : Option {κ : ℝ // 0 < κ}}
    {f : OpenPartialHomeomorph M (MassAModel o)} {f' : OpenPartialHomeomorph M (MassAModel o')}
    (hf : IsAEChart (Flat.isom 2) (Minkowski 2) f) (hf' : IsAEChart (Flat.isom 2) (Minkowski 2) f')
    (ho : o ≠ some twoPi ∨ h = AxisChange.refl) (ho' : o' ≠ some twoPi ∨ h = AxisChange.refl)
    {x : M} (hx : x ∈ f.source) (hx' : x ∈ f'.source) :
    CompatAt (modelChart h f) (modelChart h f') x := by
  by_cases hxr : x ∈ Reg (Flat.isom 2) (Minkowski 2) M
  · obtain ⟨e, he, hxe⟩ := mem_support.1 hxr
    exact (compatAt_flat_model he hf ho hxe hx).symm.trans (compatAt_flat_model he hf' ho' hxe hx')
  · obtain rfl : o = o' := SFALocal.eq_of_mem_singAt (SFALocal.mem_singAt_of_mem_source hf hx hxr)
      (SFALocal.mem_singAt_of_mem_source hf' hx' hxr)
    have hψ := hf.symm.trans hf'
    have hmem : f x ∈ (f.symm.trans f').source := by
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨f.map_source hx, ?_⟩
      show f.symm (f x) ∈ f'.source
      rwa [f.left_inv hx]
    have hfs : f x ∈ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o) :=
      fun h => hxr ((hf.mem_reg_iff hx).2 h)
    obtain ⟨s, ζ, hζ, hev⟩ := exists_screw o hψ hmem hfs
    have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hζ; exact zero_ne_one hζ
    refine compatAt_of_leftInverse (Φ := fun p : ℝ × ℂ => (p.1 + s, ζ * p.2))
      (Ψ := fun p : ℝ × ℂ => (p.1 - s, ζ⁻¹ * p.2)) ?_ ?_ ?_ ?_
    · filter_upwards [(f.continuousAt hx).eventually hev, f.open_source.mem_nhds hx] with y hy hys
      have hy' : modelCoord o (f' y) = ((modelCoord o (f y)).1 + s, ζ * (modelCoord o (f y)).2) := by
        rw [← hy]
        show _ = modelCoord o (f' (f.symm (f y)))
        rw [f.left_inv hys]
      rw [modelChart_apply, modelChart_apply, hy', h.map_screw s ζ hζ]
    · exact ((contDiff_fst.add contDiff_const).prodMk (contDiff_const.mul contDiff_snd)).contDiffAt
    · exact ((contDiff_fst.sub contDiff_const).prodMk (contDiff_const.mul contDiff_snd)).contDiffAt
    · intro p
      refine Prod.ext (by simp) ?_
      show ζ⁻¹ * (ζ * p.2) = p.2
      rw [inv_mul_cancel_left₀ hζ0]

variable (M) in
/-- **The charts**: the flat charts of `Reg M`, and the `X_A`-charts into the models `E₀` and `E_κ`,
`κ ≠ 2π`, read in the model coordinates changed by `h`. -/
def smoothAtlas (h : AxisChange) : Set (OpenPartialHomeomorph M (ℝ × ℂ)) :=
  {a | (∃ e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M, a = flatChart e) ∨
    ∃ (o : Option {κ : ℝ // 0 < κ}) (f : OpenPartialHomeomorph M (MassAModel o)), o ≠ some twoPi ∧
      IsAEChart (Flat.isom 2) (Minkowski 2) f ∧ a = modelChart h f}

theorem exists_mem_smoothAtlas (hcov : SFALocal.MassACovered M) (h : AxisChange) (x : M) :
    ∃ a ∈ smoothAtlas M h, x ∈ a.source := by
  by_cases hx : x ∈ Reg (Flat.isom 2) (Minkowski 2) M
  · obtain ⟨e, he, hxe⟩ := mem_support.1 hx
    exact ⟨_, Or.inl ⟨e, he, rfl⟩, by rwa [flatChart_source]⟩
  · obtain ⟨o, f, hf, hxf⟩ := hcov x hx
    refine ⟨_, Or.inr ⟨o, f, ?_, hf, rfl⟩, by rwa [modelChart_source]⟩
    exact ((mem_sing_model_iff o (f x)).1 fun h => hx ((hf.mem_reg_iff hxf).2 h)).1

theorem compatAt_smoothAtlas {h : AxisChange} {a b : OpenPartialHomeomorph M (ℝ × ℂ)}
    (ha : a ∈ smoothAtlas M h) (hb : b ∈ smoothAtlas M h) {x : M} (hxa : x ∈ a.source)
    (hxb : x ∈ b.source) : CompatAt a b x := by
  rcases ha with ⟨e, he, rfl⟩ | ⟨o, f, ho, hf, rfl⟩ <;>
    rcases hb with ⟨e', he', rfl⟩ | ⟨o', f', ho', hf', rfl⟩ <;>
    simp only [flatChart_source, modelChart_source] at hxa hxb
  · exact compatAt_flat_flat he he' hxa hxb
  · exact compatAt_flat_model he hf' (Or.inl ho') hxa hxb
  · exact (compatAt_flat_model he' hf (Or.inl ho) hxb hxa).symm
  · exact compatAt_model_model hf hf' (Or.inl ho) (Or.inl ho') hxa hxb

/-- **The charted space `M` over `ℝ × ℂ`** with the atlas `smoothAtlas M h`. A definition, not an
instance. -/
@[reducible] noncomputable def smoothStructure (hcov : SFALocal.MassACovered M) (h : AxisChange) :
    ChartedSpace (ℝ × ℂ) M where
  atlas := smoothAtlas M h
  chartAt x := (exists_mem_smoothAtlas hcov h x).choose
  mem_chart_source x := (exists_mem_smoothAtlas hcov h x).choose_spec.2
  chart_mem_atlas x := (exists_mem_smoothAtlas hcov h x).choose_spec.1

/-- **It is a real-analytic manifold** of dimension 3. -/
theorem isManifold_smoothStructure (hcov : SFALocal.MassACovered M) (h : AxisChange) :
    @IsManifold ℝ _ (ℝ × ℂ) _ _ (ℝ × ℂ) _ (modelWithCornersSelf ℝ (ℝ × ℂ)) ω M _
      (smoothStructure hcov h) := by
  letI := smoothStructure hcov h
  haveI : HasGroupoid M (contDiffGroupoid ω (modelWithCornersSelf ℝ (ℝ × ℂ))) :=
    ⟨fun ha hb => symm_trans_mem_contDiffGroupoid fun _ hx hx' => compatAt_smoothAtlas ha hb hx hx'⟩
  exact IsManifold.mk' _ _ _

/-! ### The maximal atlas: what determines the structure, and naturality -/

/-- The maximal `C^n` atlas of a charted space over `ℝ × ℂ`. -/
abbrev maxAtlas {N : Type*} [TopologicalSpace N] (cs : ChartedSpace (ℝ × ℂ) N) (n : ℕ∞ω) :
    Set (OpenPartialHomeomorph N (ℝ × ℂ)) :=
  @StructureGroupoid.maximalAtlas (ℝ × ℂ) N _ _ cs
    (contDiffGroupoid n (modelWithCornersSelf ℝ (ℝ × ℂ)))

theorem smoothAtlas_subset_maxAtlas (hcov : SFALocal.MassACovered M) (h : AxisChange) (n : ℕ∞ω) :
    smoothAtlas M h ⊆ maxAtlas (smoothStructure hcov h) n := fun _ ha _ hb =>
  ⟨contDiffGroupoid_le le_top (symm_trans_mem_contDiffGroupoid fun _ hx hx' =>
      compatAt_smoothAtlas ha hb hx hx'),
    contDiffGroupoid_le le_top (symm_trans_mem_contDiffGroupoid fun _ hx hx' =>
      compatAt_smoothAtlas hb ha hx hx')⟩

/-- **Every `X_A`-chart, `E_{2π}` included, read in the coordinates of its model** (`h = refl`), is a
chart of the maximal analytic atlas. -/
theorem modelChart_refl_mem_maxAtlas (hcov : SFALocal.MassACovered M)
    {o : Option {κ : ℝ // 0 < κ}} {f : OpenPartialHomeomorph M (MassAModel o)}
    (hf : IsAEChart (Flat.isom 2) (Minkowski 2) f) :
    modelChart AxisChange.refl f ∈ maxAtlas (smoothStructure hcov AxisChange.refl) ω := by
  have key : ∀ b ∈ smoothAtlas M AxisChange.refl, ∀ x ∈ f.source, x ∈ b.source →
      CompatAt (modelChart AxisChange.refl f) b x := by
    rintro b (⟨e, he, rfl⟩ | ⟨o', f', ho', hf', rfl⟩) x hx hxb
    · rw [flatChart_source] at hxb
      exact (compatAt_flat_model he hf (Or.inr rfl) hxb hx).symm
    · rw [modelChart_source] at hxb
      exact compatAt_model_model hf hf' (Or.inr rfl) (Or.inr rfl) hx hxb
  intro b hb
  refine ⟨symm_trans_mem_contDiffGroupoid fun x hx hx' => key b hb x ?_ hx',
    symm_trans_mem_contDiffGroupoid fun x hx hx' => (key b hb x ?_ hx).symm⟩
  · rwa [modelChart_source] at hx
  · rwa [modelChart_source] at hx'

omit [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] in
/-- **A `C^n` structure is determined by any one atlas in it**: if the atlas of `cs` lies in the
maximal `C^n` atlas of `cs'`, the maximal `C^n` atlases are equal. -/
theorem maxAtlas_eq_of_atlas_subset {n : ℕ∞ω} (cs cs' : ChartedSpace (ℝ × ℂ) M)
    (hsub : cs.atlas ⊆ maxAtlas cs' n) :
    maxAtlas cs n = maxAtlas cs' n := by
  have h1 : cs'.atlas ⊆ maxAtlas cs n := fun c hc a ha =>
    ⟨(hsub ha c hc).2, (hsub ha c hc).1⟩
  apply Subset.antisymm
  · intro e he c hc
    exact ⟨@StructureGroupoid.compatible_of_mem_maximalAtlas _ _ _ _ cs _ _ _ he (h1 hc),
      @StructureGroupoid.compatible_of_mem_maximalAtlas _ _ _ _ cs _ _ _ (h1 hc) he⟩
  · intro e he a ha
    exact ⟨@StructureGroupoid.compatible_of_mem_maximalAtlas _ _ _ _ cs' _ _ _ he (hsub ha),
      @StructureGroupoid.compatible_of_mem_maximalAtlas _ _ _ _ cs' _ _ _ (hsub ha) he⟩

/-- **The structure is the only one with these charts**: a charted space structure on `M` whose maximal
`C^n` atlas contains `smoothAtlas M h` has the same maximal `C^n` atlas as `smoothStructure hcov h`. -/
theorem maxAtlas_eq_of_smoothAtlas_subset (hcov : SFALocal.MassACovered M) (h : AxisChange)
    {n : ℕ∞ω} (cs : ChartedSpace (ℝ × ℂ) M)
    (hsub : smoothAtlas M h ⊆ maxAtlas cs n) :
    maxAtlas (smoothStructure hcov h) n = maxAtlas cs n :=
  maxAtlas_eq_of_atlas_subset (smoothStructure hcov h) cs hsub

/-- **Naturality**: an a.e. isomorphism chart `ψ : M ⇀ N` between `E_{≥0}`-manifolds pulls the charts
of `N` back to charts of the maximal analytic atlas of `M`; so with `ψ⁻¹` it is a diffeomorphism of
its source onto its target. It holds for every `h`. -/
theorem trans_mem_maxAtlas {N : Type v} [TopologicalSpace N]
    [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] (hcov : SFALocal.MassACovered M)
    (h : AxisChange) {ψ : OpenPartialHomeomorph M N} (hψ : IsAEChart (Flat.isom 2) (Minkowski 2) ψ)
    {a : OpenPartialHomeomorph N (ℝ × ℂ)} (ha : a ∈ smoothAtlas N h) :
    ψ.trans a ∈ maxAtlas (smoothStructure hcov h) ω := by
  rcases ha with ⟨e, he, rfl⟩ | ⟨o, f, ho, hf, rfl⟩
  · have hsrc : ∀ {x}, x ∈ (ψ.trans (flatChart e)).source → x ∈ ψ.source ∧ ψ x ∈ e.source := by
      intro x hx
      rw [OpenPartialHomeomorph.trans_source, flatChart_source] at hx
      exact hx
    have key : ∀ b ∈ smoothAtlas M h, ∀ x ∈ (ψ.trans (flatChart e)).source, x ∈ b.source →
        CompatAt (ψ.trans (flatChart e)) b x := by
      intro b hb x hx hxb
      obtain ⟨hx1, hx2⟩ := hsrc hx
      have hxr : x ∈ Reg (Flat.isom 2) (Minkowski 2) M :=
        (hψ.mem_reg_iff hx1).2 (mem_support.2 ⟨e, he, hx2⟩)
      obtain ⟨e₁, he₁, hxe₁⟩ := mem_support.1 hxr
      obtain ⟨g, hg⟩ := hψ.regularOn.exists_smul_eq x ⟨hx1, hxr⟩ e₁ he₁ e he hxe₁ hx2
      have h1 : CompatAt e₁ (e ∘ ψ) x := compatAt_smul hg
      have h2 : CompatAt (ψ.trans (flatChart e)) (flatChart e₁) x :=
        (compatAt_planeCoord (e ∘ ψ) x).symm.trans (h1.symm.trans (compatAt_planeCoord e₁ x))
      exact h2.trans (compatAt_smoothAtlas (Or.inl ⟨e₁, he₁, rfl⟩) hb
        (by rwa [flatChart_source]) hxb)
    intro b hb
    exact ⟨symm_trans_mem_contDiffGroupoid fun x hx hx' => key b hb x hx hx',
      symm_trans_mem_contDiffGroupoid fun x hx hx' => (key b hb x hx' hx).symm⟩
  · refine smoothAtlas_subset_maxAtlas hcov h ω (Or.inr ⟨o, ψ.trans f, ho, hψ.trans hf, ?_⟩)
    exact (OpenPartialHomeomorph.trans_assoc _ _ _).symm

/-! ### The singular loci are closed 1-submanifolds -/

/-- **`S` is a closed 1-submanifold** of the 3-manifold `M` for the analytic structure `cs`: `S` is
closed and at each of its points some chart of the maximal analytic atlas sends `S` to the line
`{z = 0}` of `ℝ × ℂ` (a slice chart). The empty set is one. -/
def IsClosedLineSubmanifold {N : Type*} [TopologicalSpace N] (cs : ChartedSpace (ℝ × ℂ) N)
    (S : Set N) : Prop :=
  IsClosed S ∧ ∀ x ∈ S, ∃ a ∈ maxAtlas cs ω, x ∈ a.source ∧ ∀ y ∈ a.source, y ∈ S ↔ (a y).2 = 0

theorem mem_sing_iff_modelChart (h : AxisChange) {o : Option {κ : ℝ // 0 < κ}}
    (ho : o ≠ some twoPi) {f : OpenPartialHomeomorph M (MassAModel o)}
    (hf : IsAEChart (Flat.isom 2) (Minkowski 2) f) {y : M} (hy : y ∈ f.source) :
    y ∈ Sing (Flat.isom 2) (Minkowski 2) M ↔ (modelChart h f y).2 = 0 := by
  rw [modelChart_apply, h.snd_eq_zero]
  have h1 := (hf.mem_reg_iff hy).not
  exact h1.trans ((mem_sing_model_iff o (f y)).trans ⟨fun h => h.2, fun h => ⟨ho, h⟩⟩)

theorem exists_modelChart_of_mem_sing (hcov : SFALocal.MassACovered M) {x : M}
    (hx : x ∈ Sing (Flat.isom 2) (Minkowski 2) M) : ∃ (o : Option {κ : ℝ // 0 < κ})
      (f : OpenPartialHomeomorph M (MassAModel o)), o ≠ some twoPi ∧
        IsAEChart (Flat.isom 2) (Minkowski 2) f ∧ x ∈ f.source := by
  obtain ⟨o, f, hf, hxf⟩ := hcov x hx
  exact ⟨o, f, ((mem_sing_model_iff o (f x)).1 fun h => hx ((hf.mem_reg_iff hxf).2 h)).1, hf, hxf⟩

/-- **`sing(M)` is a closed 1-submanifold.** -/
theorem isClosedLineSubmanifold_sing (hcov : SFALocal.MassACovered M) (h : AxisChange) :
    IsClosedLineSubmanifold (smoothStructure hcov h) (Sing (Flat.isom 2) (Minkowski 2) M) := by
  refine ⟨(isOpen_reg (Flat.isom 2) (Minkowski 2) M).isClosed_compl, fun x hx => ?_⟩
  obtain ⟨o, f, ho, hf, hxf⟩ := exists_modelChart_of_mem_sing hcov hx
  refine ⟨modelChart h f, smoothAtlas_subset_maxAtlas hcov h ω (Or.inr ⟨o, f, ho, hf, rfl⟩), ?_⟩
  rw [modelChart_source]
  exact ⟨hxf, fun y hy => mem_sing_iff_modelChart h ho hf hy⟩

/-- **`sing_α(M)` is a closed 1-submanifold**, for every `α ≥ 0` (empty when no point of `M` is of
angle `α`; always at `α = 2π`). -/
theorem isClosedLineSubmanifold_sing_angle (hcov : SFALocal.MassACovered M) (h : AxisChange) {α : ℝ}
    (hα : 0 ≤ α) : IsClosedLineSubmanifold (smoothStructure hcov h) (SFALocal.sing M α) := by
  refine ⟨SFALocal.isClosed_sing hcov α hα, fun x hx => ?_⟩
  have hxS := SFALocal.sing_subset α hx
  obtain ⟨o, f, ho, hf, hxf⟩ := exists_modelChart_of_mem_sing hcov hxS
  have hoα := (SFALocal.mem_sing_iff_of_mem_source hf hxf hxS α).1 hx
  refine ⟨modelChart h f, smoothAtlas_subset_maxAtlas hcov h ω (Or.inr ⟨o, f, ho, hf, rfl⟩), ?_⟩
  rw [modelChart_source]
  refine ⟨hxf, fun y hy => ?_⟩
  rw [← mem_sing_iff_modelChart h ho hf hy]
  exact ⟨fun hyα => SFALocal.sing_subset α hyα,
    fun hyS => (SFALocal.mem_sing_iff_of_mem_source hf hy hyS α).2 hoα⟩

/-! ### `prop:GX_sing_dec`, assembled -/

/-- `ℝ × ℂ` has dimension 3. -/
theorem finrank_model : Module.finrank ℝ (ℝ × ℂ) = 3 := by
  rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]

/-- **`prop:GX_sing_dec`** (`ETT.tex:1435`): an `E_{≥0}`-manifold `M` carries a structure `cs` of
real-analytic, in particular smooth, 3-manifold such that the flat charts of its regular part, and
all its charts into the models `E_κ`, `κ ≥ 0`, read in the coordinates `(t, r e^{2πiθ/κ})`
(`(τ, r e^{iθ})` on `E₀`), are charts; `cs` is the only structure with these charts; and `sing(M)` and
every `sing_α(M)`, `α ≥ 0`, are closed 1-submanifolds. -/
theorem exists_smooth_structure (hcov : SFALocal.MassACovered M) :
    ∃ cs : ChartedSpace (ℝ × ℂ) M,
      @IsManifold ℝ _ (ℝ × ℂ) _ _ (ℝ × ℂ) _ (modelWithCornersSelf ℝ (ℝ × ℂ)) ω M _ cs ∧
      @IsManifold ℝ _ (ℝ × ℂ) _ _ (ℝ × ℂ) _ (modelWithCornersSelf ℝ (ℝ × ℂ)) ∞ M _ cs ∧
      (∀ e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M, flatChart e ∈ maxAtlas cs ω) ∧
      (∀ (o : Option {κ : ℝ // 0 < κ}) (f : OpenPartialHomeomorph M (MassAModel o)),
        IsAEChart (Flat.isom 2) (Minkowski 2) f → modelChart AxisChange.refl f ∈ maxAtlas cs ω) ∧
      (∀ cs' : ChartedSpace (ℝ × ℂ) M,
        (∀ e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M, flatChart e ∈ maxAtlas cs' ω) →
        (∀ (o : Option {κ : ℝ // 0 < κ}) (f : OpenPartialHomeomorph M (MassAModel o)),
          IsAEChart (Flat.isom 2) (Minkowski 2) f →
            modelChart AxisChange.refl f ∈ maxAtlas cs' ω) → maxAtlas cs' ω = maxAtlas cs ω) ∧
      IsClosedLineSubmanifold cs (Sing (Flat.isom 2) (Minkowski 2) M) ∧
      ∀ α : ℝ, 0 ≤ α → IsClosedLineSubmanifold cs (SFALocal.sing M α) := by
  have hω := isManifold_smoothStructure hcov AxisChange.refl
  refine ⟨smoothStructure hcov AxisChange.refl, hω, ?_, fun e he =>
    smoothAtlas_subset_maxAtlas hcov _ ω (Or.inl ⟨e, he, rfl⟩),
    fun o f hf => modelChart_refl_mem_maxAtlas hcov hf, fun cs' h2 h3 => ?_,
    isClosedLineSubmanifold_sing hcov _, fun α hα => isClosedLineSubmanifold_sing_angle hcov _ hα⟩
  · letI := smoothStructure hcov AxisChange.refl
    haveI := hω
    exact IsManifold.of_le (n := ω) le_top
  · refine (maxAtlas_eq_of_smoothAtlas_subset hcov _ cs' ?_).symm
    rintro a (⟨e, he, rfl⟩ | ⟨o, f, -, hf, rfl⟩)
    · exact h2 e he
    · exact h3 o f hf

/-! ### The flat structure of `Reg M` does not determine the smooth structure -/

theorem not_contDiffAt_shear {n : ℕ∞ω} (hn : n ≠ 0) (t : ℝ) :
    ¬ ContDiffAt ℝ n AxisChange.shear.toHomeo (t, (0 : ℂ)) := by
  intro h
  have h1 : DifferentiableAt ℝ AxisChange.shear.toHomeo (t, ((0 : ℝ) : ℂ)) := by
    rw [ofReal_zero]; exact h.differentiableAt hn
  have h2 : DifferentiableAt ℝ (fun s : ℝ => ((t, (s : ℂ)) : ℝ × ℂ)) 0 :=
    (differentiableAt_const t).prodMk ofRealCLM.differentiableAt
  have h3 : DifferentiableAt ℝ (fun s : ℝ => (AxisChange.shear.toHomeo (t, (s : ℂ))).1 - t) 0 :=
    ((DifferentiableAt.comp (f := fun s : ℝ => ((t, (s : ℂ)) : ℝ × ℂ)) (0 : ℝ) h1 h2).fst).sub_const t
  refine not_differentiableAt_abs_zero (h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  simp only [AxisChange.shear_apply, norm_real, Real.norm_eq_abs]
  ring

/-- **The flat structure of `Reg M` does not determine a smooth structure on `M`.** On every
`E_{≥0}`-manifold with a singular point, the structures for the model coordinates `(t, z)` and for
`(t + |z|, z)` are both real-analytic, contain the flat charts of `Reg M`, make `sing(M)` and the
`sing_α(M)` closed 1-submanifolds, and are different as `C^n` structures for every `n ≠ 0`. -/
theorem exists_two_smooth_structures (hcov : SFALocal.MassACovered M)
    (hne : (Sing (Flat.isom 2) (Minkowski 2) M).Nonempty) :
    ∃ cs cs' : ChartedSpace (ℝ × ℂ) M, (∀ c ∈ ({cs, cs'} : Set (ChartedSpace (ℝ × ℂ) M)),
      @IsManifold ℝ _ (ℝ × ℂ) _ _ (ℝ × ℂ) _ (modelWithCornersSelf ℝ (ℝ × ℂ)) ω M _ c ∧
      (∀ e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M, flatChart e ∈ maxAtlas c ω) ∧
      IsClosedLineSubmanifold c (Sing (Flat.isom 2) (Minkowski 2) M) ∧
      ∀ α : ℝ, 0 ≤ α → IsClosedLineSubmanifold c (SFALocal.sing M α)) ∧
      ∀ n : ℕ∞ω, n ≠ 0 → maxAtlas cs n ≠ maxAtlas cs' n := by
  have hall : ∀ h : AxisChange,
      @IsManifold ℝ _ (ℝ × ℂ) _ _ (ℝ × ℂ) _ (modelWithCornersSelf ℝ (ℝ × ℂ)) ω M _
        (smoothStructure hcov h) ∧
      (∀ e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M,
        flatChart e ∈ maxAtlas (smoothStructure hcov h) ω) ∧
      IsClosedLineSubmanifold (smoothStructure hcov h) (Sing (Flat.isom 2) (Minkowski 2) M) ∧
      ∀ α : ℝ, 0 ≤ α → IsClosedLineSubmanifold (smoothStructure hcov h) (SFALocal.sing M α) :=
    fun h => ⟨isManifold_smoothStructure hcov h,
      fun e he => smoothAtlas_subset_maxAtlas hcov h ω (Or.inl ⟨e, he, rfl⟩),
      isClosedLineSubmanifold_sing hcov h, fun α hα => isClosedLineSubmanifold_sing_angle hcov h hα⟩
  refine ⟨smoothStructure hcov AxisChange.refl, smoothStructure hcov AxisChange.shear, ?_, ?_⟩
  · rintro c (rfl | rfl)
    · exact hall _
    · exact hall _
  · intro n hn heq
    obtain ⟨x, hx⟩ := hne
    obtain ⟨o, f, ho, hf, hxf⟩ := exists_modelChart_of_mem_sing hcov hx
    set a := modelChart AxisChange.refl f with ha
    set b := modelChart AxisChange.shear f with hb
    have hxa : x ∈ a.source := by rwa [ha, modelChart_source]
    have hxb : x ∈ b.source := by rwa [hb, modelChart_source]
    have ha' : a ∈ maxAtlas (smoothStructure hcov AxisChange.shear) n := by
      rw [← heq]
      exact smoothAtlas_subset_maxAtlas hcov _ n (Or.inr ⟨o, f, ho, hf, rfl⟩)
    have hb' : b ∈ maxAtlas (smoothStructure hcov AxisChange.shear) n :=
      smoothAtlas_subset_maxAtlas hcov _ n (Or.inr ⟨o, f, ho, hf, rfl⟩)
    have hcd := contDiffAt_of_mem_contDiffGroupoid
      (@StructureGroupoid.compatible_of_mem_maximalAtlas _ _ _ _
        (smoothStructure hcov AxisChange.shear) _ _ _ ha' hb') hxa hxb
    have hz : (a x).2 = 0 := (mem_sing_iff_modelChart AxisChange.refl ho hf hxf).1 hx
    have hax : a x = ((a x).1, (0 : ℂ)) := Prod.ext rfl hz
    refine not_contDiffAt_shear hn (a x).1 ?_
    rw [← hax]
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [a.open_target.mem_nhds (a.map_source hxa)] with p hp
    show AxisChange.shear.toHomeo p = AxisChange.shear.toHomeo (modelCoord o (f (a.symm p)))
    exact congrArg _ (a.right_inv hp).symm

/-! ### `rem:singular_flat_spacetime_therefore` -/

open MeasureTheory in
/-- **`rem:singular_flat_spacetime_therefore`** (`ETT.tex:1508`), with DEC-18's strong causality: a
strongly causal, Hausdorff, second countable `E_{≥0}`-manifold is a real-analytic 3-manifold
(`exists_smooth_structure`) and satisfies the hypotheses of `theo:geroch`, with the local causal
closedness of DEC-148. -/
theorem singular_flat_spacetime_therefore [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] {C : Causality M} (hmin : C.AbsolutelyMinimal)
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hSC : C.StronglyCausal) :
    (∃ cs : ChartedSpace (ℝ × ℂ) M,
      @IsManifold ℝ _ (ℝ × ℂ) _ _ (ℝ × ℂ) _ (modelWithCornersSelf ℝ (ℝ × ℂ)) ω M _ cs ∧
      (∀ e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M, flatChart e ∈ maxAtlas cs ω) ∧
      ∀ (o : Option {κ : ℝ // 0 < κ}) (f : OpenPartialHomeomorph M (MassAModel o)),
        IsAEChart (Flat.isom 2) (Minkowski 2) f → modelChart AxisChange.refl f ∈ maxAtlas cs ω) ∧
    (∀ p : M, ∃ U : Opens M, p ∈ U ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
        {z : M × M | C.le U z.1 z.2}) ∧
    MetrizableSpace M ∧ LocallyCompactSpace M ∧ C.Tarentin ∧ C.CausallyArcConnected ∧
      C.StronglyCausal ∧ (∀ p : M, C.Jminus ⊤ {p} ≠ {p}) ∧ (∀ p : M, C.Jplus ⊤ {p} ≠ {p}) ∧
      ∃ μp μm : Measure M, C.AdmissibleFuture μp ∧ C.AdmissiblePast μm := by
  obtain ⟨cs, h1, -, h2, h3, -⟩ := exists_smooth_structure (SFALocal.massACovered_of_isoChartsCover hC)
  refine ⟨⟨cs, h1, h2, h3⟩, fun p => ?_, SFAManifolds.geroch_hypotheses hmin hC hSC⟩
  obtain ⟨U, hp, -, hU⟩ := SingularLocallyClosed.exists_opens_closure_le hC p univ_mem
  exact ⟨U, hp, hU⟩

end Manifold

/-! ### Instances: a BTZ line, a massive line -/

section WitnessE0

attribute [local instance] E0GX.singularGX

/-- **`E₀`**: an `E_{≥0}`-manifold with a non-empty BTZ line, so both `exists_smooth_structure` and
`exists_two_smooth_structures` apply. -/
theorem nonvacuous_e0 : SFALocal.MassACovered E0 ∧
    (Sing (Flat.isom 2) (Minkowski 2) E0).Nonempty ∧ (SFALocal.sing E0 0).Nonempty :=
  ⟨SFAManifolds.nonvacuous_e0_natural.1, E0GX.sing_nonempty, SFALocal.nonvacuous_e0.2.2.2⟩

end WitnessE0

section WitnessEPi

attribute [local instance] EAlphaGX.singularGX EAlphaGX.fact_pi_pos

/-- **`E_π`**: an `E_{≥0}`-manifold with a non-empty massive line. -/
theorem nonvacuous_epi : SFALocal.MassACovered (Massive Real.pi) ∧
    (Sing (Flat.isom 2) (Minkowski 2) (Massive Real.pi)).Nonempty ∧
      (SFALocal.sing (Massive Real.pi) Real.pi).Nonempty :=
  ⟨SFAManifolds.nonvacuous_epi_massive.1,
    EAlphaGX.sing_nonempty (by linarith [Real.pi_pos]), SFALocal.nonvacuous_epi.2.2.2.1⟩

end WitnessEPi

end SingularSmooth

end Causal
