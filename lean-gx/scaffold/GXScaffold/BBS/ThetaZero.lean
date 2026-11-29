import GXScaffold.Interaction.TheoremMTheta
import GX.BBS.HSSingularities

/-!
# BBS's remark after Lemma `surgery-key` for every regular de Sitter annulus, `Θ = 0` included

Target `T-3p1-theorem-m-theta-zero` (`roadmap/roadmap.toml`; DEC-220 (a), (c)), on
`T-3p1-theorem-m-theta` (`GXScaffold.Interaction.TheoremMTheta`, imported, not edited).
`papers/bbs/legacy/labeled/colI_v1.tex` (`l.` below) l.2958–3016, and `papers/bbs/NOTES-3+1.md`
N4 (M3), `N4 l.344–349`. Label below **not marked** (a research target, and the bridge from
« a causally regular HS-sphere » to N4's annulus is not formalized: SCOPE (a)). 0 `sorry`;
standard axioms only.

* `bbsrem:causally_regular_hs_sphere_containing` — `colI_v1.tex:3013` — in DEC-220's ruled
  form (the remark for `Θ = 0` **without** the hypothesis `ι'_L`; the content is the invariant
  one, equal angles and equal degrees), proved for **every** regular de Sitter annulus
  (`GX.DSAnnulus`) of every HS-surface, **every** `Θ`, and **no named hypothesis**:
  `GX.DSAnnulus.remark_projIso_of_regular` (a projective isomorphism `ῑ : C₋ ≃ₜ C₊`, its inverse
  projective too), `GX.DSAnnulus.hasRealAngle_iff_of_regular` (equal angles),
  `GX.DSAnnulus.hasDegree_iff_of_regular` (equal degrees), and more,
  `GX.DSAnnulus.hasLiftedHolonomy_iff_of_regular` (the same lifted holonomies in `G̃`, for the
  canonical orientation). The case of DEC-220 (a): `GX.DSAnnulus.remark_theta_zero` (`Θ₋ = 0`:
  `C₋ ≅ C₊`, `Θ₊ = 0`, and every lifted holonomy of `C₊` has a fixed point and is parabolic or
  hyperbolic: degree `0`). Through the developing map alone:
  `GX.DSAnnulus.IsDevelopment.exists_projIso`. That `ῑ` is *induced by* `ι'_L` is not claimed
  (`ι'_L` is not constructed, SCOPE (c)).
* **The mechanism** (OQ-119 (a)'s sketch, now proved): the holonomy `h ∈ G̃` of the annulus acts
  on `R₋` and `R₊` (`GX.exists_gTilde_of_holonomy`); the developed image of `C̃±` is the
  component of `ℝ ∖ Fix h` through any of its points (`GX.GTilde.mem_range_iff_of_equivariant`);
  two such components are matched by `g ∈ G̃` with `g h g⁻¹ = h^{±1}`
  (`GX.GTilde.exists_conj_uIcc`): `g = 1` if `h` has no fixed point, a power of `δ` if `h` is
  parabolic (fixed points `x₀ + ℤ`), and `κ δʲ R̃(π)^ε κ⁻¹` if `h` is hyperbolic: `h = κ f₀ κ⁻¹`
  with `f₀` the lift of `diag(λ, λ⁻¹)` fixing `0`, whose fixed points are `½ℤ`
  (`GX.GTilde.fixed_iff_of_slDiag`), and `R̃(π)` the lift of the quarter turn, which conjugates
  `f₀` to `f₀⁻¹` (`GX.GTilde.rot_pi_conj_slDiag`). The case `h^{-1}` is the case where the
  orientations of `C̃±` differ. In general: **two `ℝP¹`-circles whose lifted developing maps are
  equivariant for one `h ∈ G̃` are projectively isomorphic** (`GX.exists_projIso_of_equivariant`,
  through `GX.exists_projIso_of_conj`); so are two `ℝP¹`-circles with a common lifted holonomy,
  or with lifted holonomies `f` and `f⁻¹` (`GX.exists_projIso_of_hasLiftedHolonomy`,
  `GX.exists_projIso_of_hasLiftedHolonomy_inv`).
* Instances: `GX.modelAnnulus` satisfies every hypothesis of the annulus statements
  (`GX.modelAnnulus_remark_projIso`, `Θ = 2π`); at `Θ = 0`, on `ℝP¹`-circles rather than on an
  annulus (SCOPE (b)), `GX.exists_projIso_parabolic_instance` (two parabolic circles of
  degree `0` with disjoint developed images `]0, 1[` and `]1, 2[`, matched by `δ`) and
  `GX.exists_projIso_hyperbolic_instance` (hyperbolic circles of degree `0` with lifted
  holonomies `f` and `f⁻¹`, orientations opposite, matched through the quarter turn).

> If $\Sigma$ is a causally regular HS-sphere containing only elliptic singularities,
> the map $\iota'_L:\tilde C_-\rightarrow\tilde C_+$ induces a projective
> isomorphism $\bar\iota:C_-\rightarrow C_+$. (l.3013–3016)
>
> **(M3) Conservation.** Θ₋ = Θ₊, **as real numbers**, and hol(C₋) = hol(C₊). [...] There, the
> left isotropic foliation of A induces a projective isomorphism ῑ : C₋ → C₊, so the two
> ℝP¹-circles, degree included, are isomorphic. (N4 l.344–349)
>
> (a) yes: the remark for Θ = 0 WITHOUT the hypothesis ι'_L becomes a target (removing a
> hypothesis); [...] (c) the intended content is the invariant one, equal angles and equal
> degrees; equal lifted holonomies are parametrisation-dependent and not claimed (DEC-220)

## Hypothesis checklist

| BBS / N4 / DEC-220 | here |
|---|---|
| `Σ` a causally regular HS-sphere (l.3014) | ⚠ weakened: any HS-surface `M` carrying N4's annulus `GX.DSAnnulus` (SCOPE (a)) |
| only elliptic singularities (l.3014) | ⚠ weakened: not used; every `Θ ≥ 0`, `Θ = 0` included (DEC-220 (a)) |
| `A` regular, de Sitter, from `C₋` to `C₊` | ✓ carried: `hreg` (the points of `Ā` are de Sitter points or photons), as in `GX.DSAnnulus.theta_eq_of_regular` |
| the map `ι'_L` and the diagram (l.2991–3004) | ⚠ weakened: not assumed (DEC-220 (a)); `GX.DSAnnulus.IsIotaPrime` does not enter |
| « induces » (l.3015) | ⚠ not claimed: the existence of `ῑ` only (SCOPE (c)) |
| « projective isomorphism » (l.3015–3016) | ✓ a homeomorphism which is a `(PSL(2,ℝ), ℝP¹)`-morphism, and its inverse too |
| equal angles and equal degrees (DEC-220 (c)) | ✓ `hasRealAngle_iff_of_regular`, `hasDegree_iff_of_regular`; equal lifted holonomies also hold (a finding) |
| « left » foliation | ⚠ weakened: not used |

## SCOPE (disclosed)

* **(a) The setting.** As in `GXScaffold.Interaction.TheoremMTheta` (its SCOPE (a)–(b)): N4's
  data is `GX.DSAnnulus`; that the de Sitter part of a causally regular HS-sphere carries one is
  not formalized.
* **(b) The instance at `Θ = 0`.** No `GX.DSAnnulus` with `Θ = 0` is constructed: it needs an
  HS-surface which is not an open subset of `HS²` (in `HS²` the photon circles are `∂ℍ²±`, of angle
  `2π`), e.g. the quotient of a neighbourhood of the strip over a component of `∂ℍ²₊ ∖ Fix γ` by a
  parabolic or hyperbolic `γ ∈ SO₀(1,2)`, and no such quotient is built in the library. The
  `Θ = 0` branches of the proof are exercised on the circles instead (the two instances above),
  through `GX.exists_projIso_of_hasLiftedHolonomy(_inv)`, which is the step the annulus
  theorem applies to `C±`.
* **(c) Not formalized**: the construction of `ι'_L` and that `ῑ` is induced by it; Lemma
  `surgery-key` itself.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Builds on
`GXScaffold.Interaction.TheoremMTheta`, `GX.BBS.HSSingularities`, `GX.BBS.PSL2NormalForms`,
`GX.BBS.QuotientCircle`, `GX.BBS.RP1Circles`; no `Causal.*` import beyond theirs.
-/

noncomputable section

open Set Filter Topology Real
open scoped MatrixGroups

namespace GX

/-- Two points off the lattice `a + cℤ` are brought into one cell of it by a translation by
`c k`: the segment from `x + c k` to `y` meets no point of `a + cℤ`. -/
theorem exists_int_uIcc_avoid {a c : ℝ} (hc : 0 < c) {x y : ℝ}
    (hx : ∀ n : ℤ, x ≠ a + c * n) (hy : ∀ n : ℤ, y ≠ a + c * n) :
    ∃ k : ℤ, ∀ z ∈ uIcc (x + c * k) y, ∀ n : ℤ, z ≠ a + c * n := by
  have key : ∀ u : ℝ, (∀ n : ℤ, u ≠ a + c * n) →
      a + c * ⌊(u - a) / c⌋ < u ∧ u < a + c * (⌊(u - a) / c⌋ + 1) := by
    intro u hu
    have h1 := Int.floor_le ((u - a) / c)
    have h2 := Int.lt_floor_add_one ((u - a) / c)
    have e1 : a + c * ⌊(u - a) / c⌋ ≤ u := by
      have := mul_le_mul_of_nonneg_left h1 hc.le
      rw [mul_div_cancel₀ _ hc.ne'] at this
      linarith
    have e2 : u < a + c * (⌊(u - a) / c⌋ + 1) := by
      have := mul_lt_mul_of_pos_left h2 hc
      rw [mul_div_cancel₀ _ hc.ne'] at this
      linarith
    exact ⟨lt_of_le_of_ne e1 (fun h => hu _ h.symm), e2⟩
  set m := ⌊(y - a) / c⌋ with hm
  set k : ℤ := m - ⌊(x - a) / c⌋ with hk
  refine ⟨k, fun z hz n hzn => ?_⟩
  have hx' : ∀ n : ℤ, x + c * k ≠ a + c * n := by
    intro n hn
    apply hx (n - k)
    push_cast
    linarith
  have hfl : ⌊(x + c * k - a) / c⌋ = m := by
    rw [show (x + c * k - a) / c = (x - a) / c + (k : ℝ) by field_simp; ring,
      Int.floor_add_intCast, hk]
    ring
  obtain ⟨hx1, hx2⟩ := key _ hx'
  rw [hfl] at hx1 hx2
  obtain ⟨hy1, hy2⟩ := key y hy
  rw [← hm] at hy1 hy2
  rcases mem_uIcc.1 hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
  · have h1 : (m : ℝ) < n := by
      by_contra hh
      have := mul_le_mul_of_nonneg_left (not_lt.1 hh) hc.le
      linarith
    have h2 : (n : ℝ) < m + 1 := by
      by_contra hh
      have := mul_le_mul_of_nonneg_left (not_lt.1 hh) hc.le
      linarith
    have h1' : m < n := by exact_mod_cast h1
    have h2' : n < m + 1 := by exact_mod_cast h2
    omega
  · have h1 : (m : ℝ) < n := by
      by_contra hh
      have := mul_le_mul_of_nonneg_left (not_lt.1 hh) hc.le
      linarith
    have h2 : (n : ℝ) < m + 1 := by
      by_contra hh
      have := mul_le_mul_of_nonneg_left (not_lt.1 hh) hc.le
      linarith
    have h1' : m < n := by exact_mod_cast h1
    have h2' : n < m + 1 := by exact_mod_cast h2
    omega

namespace GTilde

/-- The developed image of an `h`-equivariant map is `h`-invariant. -/
theorem image_range_of_equivariant {D : ℝ → ℝ} {h : GTilde} (hDh : ∀ s, D (s + 1) = h (D s)) :
    h '' range D = range D := by
  ext z
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨s + 1, hDh s⟩
  · rintro ⟨s, rfl⟩
    exact ⟨D (s - 1), ⟨s - 1, rfl⟩, by rw [← hDh, sub_add_cancel]⟩

/-- **The developed image is a component of `ℝ ∖ Fix h`**: for a continuous open
`D : ℝ → ℝ` with `D (s + 1) = h (D s)`, `y` lies in `range D` iff the segment from `D 0` to `y`
contains no fixed point of `h`. (An endpoint of the `h`-invariant interval `range D` is a fixed
point, `Monotone.map_csSup_of_continuousAt`.) -/
theorem mem_range_iff_of_equivariant {D : ℝ → ℝ} (hDc : Continuous D) (hDo : IsOpenMap D)
    {h : GTilde} (hDh : ∀ s, D (s + 1) = h (D s)) (y : ℝ) :
    y ∈ range D ↔ ∀ z ∈ uIcc (D 0) y, h z ≠ z := by
  have hinj := injective_of_isOpenMap_real hDc hDo
  have hS : (range D).OrdConnected := (isPreconnected_range hDc).ordConnected
  have hne : ∀ z ∈ range D, h z ≠ z := by
    rintro _ ⟨s, rfl⟩ hz
    have := hinj ((hDh s).trans hz)
    linarith
  have h0 : D 0 ∈ range D := ⟨0, rfl⟩
  constructor
  · intro hy z hz
    exact hne z (hS.uIcc_subset h0 hy hz)
  · intro hfree
    by_contra hy
    have himg := image_range_of_equivariant hDh
    have hmono := (GTilde.strictMono h).monotone
    rcases le_total (D 0) y with hle | hle
    · have hub : ∀ z ∈ range D, z < y := by
        intro z hz
        by_contra hzy
        exact hy (hS.out h0 hz ⟨hle, not_lt.1 hzy⟩)
      have hbdd : BddAbove (range D) := ⟨y, fun z hz => (hub z hz).le⟩
      have hb := hmono.map_csSup_of_continuousAt (GTilde.continuous h).continuousAt ⟨_, h0⟩ hbdd
      rw [himg] at hb
      exact hfree _ (mem_uIcc.2 (Or.inl ⟨le_csSup hbdd h0,
        csSup_le ⟨_, h0⟩ fun z hz => (hub z hz).le⟩)) hb
    · have hlb : ∀ z ∈ range D, y < z := by
        intro z hz
        by_contra hzy
        exact hy (hS.out hz h0 ⟨not_lt.1 hzy, hle⟩)
      have hbdd : BddBelow (range D) := ⟨y, fun z hz => (hlb z hz).le⟩
      have hb := hmono.map_csInf_of_continuousAt (GTilde.continuous h).continuousAt ⟨_, h0⟩ hbdd
      rw [himg] at hb
      exact hfree _ (mem_uIcc.2 (Or.inr ⟨le_csInf ⟨_, h0⟩ fun z hz => (hlb z hz).le,
        csInf_le hbdd h0⟩)) hb

/-- Two elements of `G̃` with a fixed point over the same element of `PSL(2,ℝ)` are equal. -/
theorem eq_of_toPSL_eq {f f' : GTilde} (hf : ∃ x, f x = x) (hf' : ∃ x, f' x = x)
    (h : toPSL f = toPSL f') : f = f' := by
  have hk : f' * f⁻¹ ∈ toPSL.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  rw [ker_toPSL, Subgroup.mem_zpowers_iff] at hk
  obtain ⟨n, hn⟩ := hk
  have he : f' = delta ^ n * f := by rw [hn, inv_mul_cancel_right]
  have := delta_zpow_mul_unique (k := 0) (k' := n) hf' hf (by rw [zpow_zero, one_mul, ← he])
  rw [he, ← this, zpow_zero, one_mul]

/-- An element of `SL(2,ℝ)` fixing the line `ℝ · 1` has a lift to `G̃` fixing `0`. -/
theorem exists_lift_fixing_zero (A : SL(2, ℝ)) (hA : A • RP1.mk 1 = RP1.mk 1) :
    ∃ f₀ : GTilde, toPSL f₀ = pslMk A ∧ f₀ 0 = 0 := by
  obtain ⟨f, hf⟩ := toPSL_surjective (pslMk A)
  have hfix : pslMk A • RP1.proj 0 = RP1.proj 0 := by
    rw [pslMk_smul, RP1.proj_eq_mk, mul_zero, Circle.exp_zero, Circle.coe_one, hA]
  have h1 : RP1.proj (f 0) = RP1.proj 0 := by rw [proj_apply, hf, hfix]
  obtain ⟨n, hn⟩ := RP1.proj_eq_proj_iff.1 h1
  refine ⟨delta ^ (-n) * f, by rw [map_mul, map_zpow, toPSL_delta, one_zpow, one_mul, hf], ?_⟩
  rw [coe_mul_apply, delta_zpow_apply, hn]
  push_cast
  ring

/-- The lift of `diag(λ, λ⁻¹)` fixing `0`. -/
theorem exists_lift_slDiag (l : ℝˣ) : ∃ f₀ : GTilde, toPSL f₀ = pslMk (slDiag l) ∧ f₀ 0 = 0 := by
  refine exists_lift_fixing_zero _ ?_
  rw [RP1.sl_smul_mk _ one_ne_zero]
  have : slLin (slDiag l) 1 = ((l : ℝ) : ℂ) * 1 := by
    rw [slLin_apply]; apply Complex.ext <;> simp [slDiag]
  rw [this, RP1.mk_ofReal_mul (Units.ne_zero l)]

/-- The lift of `[[1, s], [0, 1]]` fixing `0`. -/
theorem exists_lift_slUpper (s : ℝ) : ∃ f₀ : GTilde, toPSL f₀ = pslMk (slUpper s) ∧ f₀ 0 = 0 := by
  refine exists_lift_fixing_zero _ ?_
  rw [RP1.sl_smul_mk _ one_ne_zero]
  have : slLin (slUpper s) 1 = 1 := by
    rw [slLin_apply]; apply Complex.ext <;> simp [slUpper]
  rw [this]

/-- The fixed points of a lift of `diag(λ, λ⁻¹)`, `λ > 1`, lie in `½ℤ` (the eigenlines are the
axes). -/
theorem eq_half_int_of_slDiag {l : ℝˣ} (hl : 1 < (l : ℝ)) {f₀ : GTilde}
    (hf : toPSL f₀ = pslMk (slDiag l)) {z : ℝ} (hz : f₀ z = z) : ∃ n : ℤ, z = 0 + 1 / 2 * n := by
  have h1 : pslMk (slDiag l) • RP1.proj z = RP1.proj z := by rw [← hf, ← proj_apply, hz]
  set w : ℂ := (Circle.exp (π * z) : ℂ) with hw
  have hw0 : w ≠ 0 := Circle.coe_ne_zero _
  rw [pslMk_smul, RP1.proj_eq_mk, ← hw, RP1.sl_smul_mk _ hw0,
    RP1.mk_eq_mk_iff (slLin_ne_zero _ hw0) hw0] at h1
  obtain ⟨c, hc⟩ := h1
  have hre := congrArg Complex.re hc
  have him := congrArg Complex.im hc
  rw [slLin_apply] at hre him
  simp only [slDiag, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add] at hre him
  have hwre : w.re = Real.cos (π * z) := by rw [hw, Circle.coe_exp]; exact Complex.exp_ofReal_mul_I_re _
  have hwim : w.im = Real.sin (π * z) := by rw [hw, Circle.coe_exp]; exact Complex.exp_ofReal_mul_I_im _
  have hl0 : (l : ℝ) ≠ 0 := Units.ne_zero l
  have hli : ((l⁻¹ : ℝˣ) : ℝ) = (l : ℝ)⁻¹ := Units.val_inv_eq_inv_val l
  have hprod : Real.cos (π * z) * Real.sin (π * z) = 0 := by
    rw [← hwre, ← hwim]
    by_contra hne
    have hre0 : w.re ≠ 0 := left_ne_zero_of_mul hne
    have him0 : w.im ≠ 0 := right_ne_zero_of_mul hne
    have e1 : c * l = 1 := by
      have : (c * l - 1) * w.re = 0 := by linear_combination -hre
      have := (mul_eq_zero.1 this).resolve_right hre0
      linarith
    have e2 : c * (l : ℝ)⁻¹ = 1 := by
      rw [hli] at him
      have : (c * (l : ℝ)⁻¹ - 1) * w.im = 0 := by linear_combination -him
      have := (mul_eq_zero.1 this).resolve_right him0
      linarith
    have e3 : c = l := by
      field_simp at e2
      linarith
    have : (l : ℝ) * l = 1 := by rw [← e3]; nth_rewrite 2 [e3]; exact e1
    nlinarith
  have hsin : Real.sin (2 * (π * z)) = 0 := by rw [Real.sin_two_mul]; linear_combination 2 * hprod
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hsin
  refine ⟨n, ?_⟩
  have := Real.pi_pos
  field_simp
  nlinarith

/-- The quarter turn conjugates `diag(λ, λ⁻¹)` to its inverse. -/
theorem slRot_conj_slDiag (l : ℝˣ) :
    slRot (π / 2) * slDiag l * (slRot (π / 2))⁻¹ = (slDiag l)⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slRot, slDiag, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

/-- **The lift `R̃(π)` of the quarter turn conjugates `f₀` to `f₀⁻¹`**, for `f₀` the lift of
`diag(λ, λ⁻¹)` fixing `0`. -/
theorem rot_pi_conj_slDiag (l : ℝˣ) {f₀ : GTilde} (hf : toPSL f₀ = pslMk (slDiag l))
    (h0 : f₀ 0 = 0) : rot π * f₀ * (rot π)⁻¹ = f₀⁻¹ := by
  refine eq_of_toPSL_eq ⟨rot π 0, ?_⟩ ⟨0, ?_⟩ ?_
  · rw [coe_mul_apply, coe_mul_apply, inv_apply_apply, h0]
  · have := inv_apply_apply f₀ 0
    rwa [h0] at this
  · rw [map_mul, map_mul, map_inv, map_inv, toPSL_rot, hf, ← pslMk_conj,
      slRot_conj_slDiag]
    rfl

/-- **The fixed points of the lift of `diag(λ, λ⁻¹)` fixing `0` are exactly `½ℤ`.** -/
theorem fixed_iff_of_slDiag {l : ℝˣ} (hl : 1 < (l : ℝ)) {f₀ : GTilde}
    (hf : toPSL f₀ = pslMk (slDiag l)) (h0 : f₀ 0 = 0) (z : ℝ) :
    f₀ z = z ↔ ∃ n : ℤ, z = 0 + 1 / 2 * n := by
  refine ⟨eq_half_int_of_slDiag hl hf, ?_⟩
  rintro ⟨n, rfl⟩
  have hρ := rot_pi_conj_slDiag l hf h0
  have h12 : f₀ (rot π 0) = rot π 0 := by
    have h1 : f₀⁻¹ (rot π 0) = rot π 0 := by
      rw [← hρ, coe_mul_apply, coe_mul_apply, inv_apply_apply, h0]
    calc f₀ (rot π 0) = f₀ (f₀⁻¹ (rot π 0)) := by rw [h1]
      _ = rot π 0 := apply_inv_apply _ _
  rw [rot_apply, zero_add, show π / (2 * π) = 1 / 2 by field_simp] at h12
  rcases Int.even_or_odd' n with ⟨j, rfl | rfl⟩
  · have := map_add_int f₀ 0 j
    rw [h0, zero_add] at this
    push_cast
    rw [show (0 : ℝ) + 1 / 2 * (2 * j) = j by ring, this]
  · have := map_add_int f₀ (1 / 2) j
    rw [h12] at this
    push_cast
    rw [show (0 : ℝ) + 1 / 2 * (2 * j + 1) = 1 / 2 + j by ring, this]

/-- A central element conjugates trivially. -/
theorem conj_eq_of_mem_center {g : GTilde} (hg : g ∈ Subgroup.center GTilde) (f : GTilde) :
    g * f * g⁻¹ = f := by
  rw [← Subgroup.mem_center_iff.1 hg f, mul_inv_cancel_right]

/-- **Matching two components of `ℝ ∖ Fix h`** (OQ-119 (a)'s sketch): for points `x`, `y` not
fixed by `h ∈ G̃` there is `g ∈ G̃` with `g h g⁻¹ = h` or `g h g⁻¹ = h⁻¹` such that the segment
from `g x` to `y` contains no fixed point of `h`: `g = 1` without fixed point, a power of `δ`
for `h` parabolic, a conjugate of `δʲ` or `δʲ R̃(π)` for `h` hyperbolic. -/
theorem exists_conj_uIcc (h : GTilde) {x y : ℝ} (hx : h x ≠ x) (hy : h y ≠ y) :
    ∃ g : GTilde, (g * h * g⁻¹ = h ∨ g * h * g⁻¹ = h⁻¹) ∧ ∀ z ∈ uIcc (g x) y, h z ≠ z := by
  by_cases hfix : ∃ x₀, h x₀ = x₀
  swap
  · push Not at hfix
    exact ⟨1, Or.inl (by group), fun z _ => hfix z⟩
  obtain ⟨x₀, hx₀⟩ := hfix
  have hcen : ∀ j : ℤ, delta ^ j ∈ Subgroup.center GTilde := fun j =>
    Subgroup.zpow_mem _ delta_mem_center j
  rcases PSL2.trichotomy (toPSL h) with h1 | he | hp | hh
  · exfalso
    have hk : h ∈ toPSL.ker := h1
    rw [ker_toPSL, Subgroup.mem_zpowers_iff] at hk
    obtain ⟨n, rfl⟩ := hk
    rw [delta_zpow_apply] at hx₀ hx
    apply hx
    have : (n : ℝ) = 0 := by linarith
    rw [this, add_zero]
  · exact absurd hx₀ (IsElliptic.apply_ne he x₀)
  · -- parabolic: the fixed points are `x₀ + ℤ`
    have hS : ∀ z, h z = z ↔ ∃ n : ℤ, z = x₀ + 1 * n := by
      intro z
      constructor
      · intro hz
        obtain ⟨n, hn⟩ := IsParabolic.eq_add_int_of_fixed hp hx₀ hz
        exact ⟨n, by rw [one_mul]; exact hn⟩
      · rintro ⟨n, rfl⟩
        rw [one_mul, map_add_int, hx₀]
    obtain ⟨k, hk⟩ := exists_int_uIcc_avoid one_pos (fun n hn => hx ((hS x).2 ⟨n, hn⟩))
      (fun n hn => hy ((hS y).2 ⟨n, hn⟩))
    refine ⟨delta ^ k, Or.inl (conj_eq_of_mem_center (hcen k) h), fun z hz hzz => ?_⟩
    obtain ⟨n, hn⟩ := (hS z).1 hzz
    rw [delta_zpow_apply, ← one_mul (k : ℝ)] at hz
    exact hk z hz n hn
  · -- hyperbolic: conjugate to the lift `f₀` of `diag(λ, λ⁻¹)` fixing `0`
    obtain ⟨l, hl, -, c, hc⟩ := PSL2.IsHyperbolic.exists_conj_slDiag hh
    obtain ⟨f₀, hf₀, hf₀0⟩ := exists_lift_slDiag l
    obtain ⟨κ, -, hκ⟩ := exists_conj_of_toPSL_conj (f := f₀) (f' := h) ⟨0, hf₀0⟩ ⟨x₀, hx₀⟩
      (by rw [hc, hf₀])
    have hρ := rot_pi_conj_slDiag l hf₀ hf₀0
    have hS := fixed_iff_of_slDiag hl hf₀ hf₀0
    have hT : ∀ z, h z = z ↔ f₀ (κ⁻¹ z) = κ⁻¹ z := by
      intro z
      rw [hκ, coe_mul_apply, coe_mul_apply]
      constructor
      · intro hz
        have := congrArg (⇑κ⁻¹) hz
        rwa [inv_apply_apply] at this
      · intro hz
        rw [hz, apply_inv_apply]
    obtain ⟨k, hk⟩ := exists_int_uIcc_avoid (a := 0) (c := 1 / 2) (by norm_num)
      (x := κ⁻¹ x) (y := κ⁻¹ y) (fun n hn => hx ((hT x).2 ((hS _).2 ⟨n, hn⟩)))
      (fun n hn => hy ((hT y).2 ((hS _).2 ⟨n, hn⟩)))
    obtain ⟨g₀, hg₀, hg₀x⟩ : ∃ g₀ : GTilde,
        (g₀ * f₀ * g₀⁻¹ = f₀ ∨ g₀ * f₀ * g₀⁻¹ = f₀⁻¹) ∧ ∀ t, g₀ t = t + 1 / 2 * k := by
      rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
      · refine ⟨delta ^ j, Or.inl (conj_eq_of_mem_center (hcen j) f₀), fun t => ?_⟩
        rw [delta_zpow_apply]
        push_cast
        ring
      · refine ⟨delta ^ j * rot π, Or.inr ?_, fun t => ?_⟩
        · calc delta ^ j * rot π * f₀ * (delta ^ j * rot π)⁻¹
              = delta ^ j * (rot π * f₀ * (rot π)⁻¹) * (delta ^ j)⁻¹ := by group
            _ = f₀⁻¹ := by rw [hρ, conj_eq_of_mem_center (hcen j)]
        · rw [coe_mul_apply, delta_zpow_apply, rot_apply, show π / (2 * π) = 1 / 2 by field_simp]
          push_cast
          ring
    refine ⟨κ * g₀ * κ⁻¹, ?_, fun z hz hzz => ?_⟩
    · rcases hg₀ with hg₀ | hg₀
      · left
        calc κ * g₀ * κ⁻¹ * h * (κ * g₀ * κ⁻¹)⁻¹ = κ * (g₀ * f₀ * g₀⁻¹) * κ⁻¹ := by
              rw [hκ]; group
          _ = h := by rw [hg₀, hκ]
      · right
        calc κ * g₀ * κ⁻¹ * h * (κ * g₀ * κ⁻¹)⁻¹ = κ * (g₀ * f₀ * g₀⁻¹) * κ⁻¹ := by
              rw [hκ]; group
          _ = h⁻¹ := by rw [hg₀, hκ]; group
    · have hmono := (GTilde.strictMono κ⁻¹).monotone
      have hz' : κ⁻¹ z ∈ uIcc (κ⁻¹ x + 1 / 2 * k) (κ⁻¹ y) := by
        rw [← hg₀x]
        have e : (κ * g₀ * κ⁻¹) x = κ (g₀ (κ⁻¹ x)) := rfl
        rw [e] at hz
        rcases mem_uIcc.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := hmono h1
          have := hmono h2
          rw [inv_apply_apply] at *
          exact mem_uIcc.2 (Or.inl ⟨by assumption, by assumption⟩)
        · have := hmono h1
          have := hmono h2
          rw [inv_apply_apply] at *
          exact mem_uIcc.2 (Or.inr ⟨by assumption, by assumption⟩)
      obtain ⟨n, hn⟩ := (hS _).1 ((hT z).1 hzz)
      exact hk _ hz' n hn

end GTilde

section Circles

/-- A `PSL(2,ℝ)`-translate of a developing map along `E` is one. -/
theorem IsDevAlong.smul {L : Type*} [TopologicalSpace L] [ChartedSpace RP1 L] {E : ℝ → L}
    {D : ℝ → RP1} (hD : IsDevAlong E D) (k : PSL(2, ℝ)) : IsDevAlong E fun s => k • D s := by
  intro s
  obtain ⟨g, hg⟩ := hD s
  exact ⟨k * g, by filter_upwards [hg] with s' hs'; rw [hs', mul_smul]⟩

/-- Reversing the parameter of a periodic covering. -/
theorem IsPeriodicCover.comp_neg {L : Type*} [TopologicalSpace L] {E : ℝ → L}
    (hE : IsPeriodicCover E) : IsPeriodicCover (E ∘ Neg.neg) := by
  refine ⟨hE.isCoveringMap.comp_homeomorph (Homeomorph.neg ℝ),
    hE.surjective.comp neg_surjective, fun s => ?_, fun s t hst => ?_⟩
  · simp only [Function.comp_apply]
    rw [← hE.add_one (-(s + 1)), show -(s + 1) + 1 = -s by ring]
  · obtain ⟨m, hm⟩ := hE.fiber _ _ hst
    exact ⟨-m, by push_cast; linarith⟩

variable {L₁ L₂ : Type*} [TopologicalSpace L₁] [TopologicalSpace L₂] [ChartedSpace RP1 L₁]
  [ChartedSpace RP1 L₂] [HasGroupoid L₁ (gxGroupoid PSL(2, ℝ) RP1)]
  [HasGroupoid L₂ (gxGroupoid PSL(2, ℝ) RP1)]

/-- **A matching of the developed images descends to a projective isomorphism**: if
`D₁ ∘ (· + 1) = h ∘ D₁`, `D₂ ∘ (· + 1) = h' ∘ D₂`, `g h g⁻¹ = h'` and `g` maps the image of `D₁`
into that of `D₂`, then `φ = D₂⁻¹ ∘ g ∘ D₁` commutes with `s ↦ s + 1` and induces a
projective isomorphism `L₁ ≃ₜ L₂` (`GX.exists_projIso_of_lift`). -/
theorem exists_projIso_of_conj (hL₁ : IsCircle L₁) (hL₂ : IsCircle L₂) {E₁ : ℝ → L₁}
    {E₂ : ℝ → L₂} (hE₁ : IsPeriodicCover E₁) (hE₂ : IsPeriodicCover E₂) {D₁ D₂ : ℝ → ℝ}
    (hD₁c : Continuous D₁) (hD₂c : Continuous D₂) (hD₁ : IsDevAlong E₁ (RP1.proj ∘ D₁))
    (hD₂ : IsDevAlong E₂ (RP1.proj ∘ D₂)) {h h' g : GTilde}
    (hD₁h : ∀ s, D₁ (s + 1) = h (D₁ s)) (hD₂h : ∀ s, D₂ (s + 1) = h' (D₂ s))
    (hg : g * h * g⁻¹ = h') (hrange : ∀ s, g (D₁ s) ∈ range D₂) :
    ∃ ι : L₁ ≃ₜ L₂, IsGXMorphism PSL(2, ℝ) RP1 ι ∧ IsGXMorphism PSL(2, ℝ) RP1 ι.symm := by
  have hD₂l := hD₂.isLocalHomeomorph_lift hE₂.isCoveringMap.isLocalHomeomorph hD₂c
  have hD₂i := injective_of_isOpenMap_real hD₂c hD₂l.isOpenMap
  have hemb : IsOpenEmbedding D₂ :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hD₂c hD₂i hD₂l.isOpenMap
  choose φ hφ using hrange
  have hφc : Continuous φ := by
    rw [hemb.isInducing.continuous_iff]
    have : D₂ ∘ φ = fun s => g (D₁ s) := funext hφ
    rw [this]
    exact (GTilde.continuous g).comp hD₁c
  have hφ1 : ∀ s, φ (s + 1) = φ s + 1 := by
    intro s
    apply hD₂i
    rw [hφ, hD₂h, hφ, hD₁h, ← hg]
    simp only [GTilde.coe_mul_apply, GTilde.inv_apply_apply]
  have hD₁' : IsDevAlong E₁ (RP1.proj ∘ fun s => g (D₁ s)) := by
    have : (RP1.proj ∘ fun s => g (D₁ s)) = fun s => GTilde.toPSL g • (RP1.proj ∘ D₁) s :=
      funext fun s => GTilde.proj_apply g (D₁ s)
    rw [this]
    exact hD₁.smul _
  obtain ⟨ι, -, hι, hι'⟩ := exists_projIso_of_lift hL₁ hL₂ hE₁ hE₂
    ((GTilde.continuous g).comp hD₁c) hD₁' hD₂ hφc hφ1 hφ
  exact ⟨ι, hι, hι'⟩

/-- **Two `ℝP¹`-circles whose lifted developing maps are equivariant for one `h ∈ G̃` are
projectively isomorphic**, for every `h`: elliptic, parabolic or hyperbolic, of any degree. -/
theorem exists_projIso_of_equivariant (hL₁ : IsCircle L₁) (hL₂ : IsCircle L₂) {E₁ : ℝ → L₁}
    {E₂ : ℝ → L₂} (hE₁ : IsPeriodicCover E₁) (hE₂ : IsPeriodicCover E₂) {D₁ D₂ : ℝ → ℝ}
    (hD₁c : Continuous D₁) (hD₂c : Continuous D₂) (hD₁ : IsDevAlong E₁ (RP1.proj ∘ D₁))
    (hD₂ : IsDevAlong E₂ (RP1.proj ∘ D₂)) {h : GTilde}
    (hD₁h : ∀ s, D₁ (s + 1) = h (D₁ s)) (hD₂h : ∀ s, D₂ (s + 1) = h (D₂ s)) :
    ∃ ι : L₁ ≃ₜ L₂, IsGXMorphism PSL(2, ℝ) RP1 ι ∧ IsGXMorphism PSL(2, ℝ) RP1 ι.symm := by
  have hD₁l := hD₁.isLocalHomeomorph_lift hE₁.isCoveringMap.isLocalHomeomorph hD₁c
  have hD₂l := hD₂.isLocalHomeomorph_lift hE₂.isCoveringMap.isLocalHomeomorph hD₂c
  have hD₁i := injective_of_isOpenMap_real hD₁c hD₁l.isOpenMap
  have hD₂i := injective_of_isOpenMap_real hD₂c hD₂l.isOpenMap
  have hx : h (D₁ 0) ≠ D₁ 0 := fun e => by
    have := hD₁i ((hD₁h 0).trans e)
    norm_num at this
  have hy : h (D₂ 0) ≠ D₂ 0 := fun e => by
    have := hD₂i ((hD₂h 0).trans e)
    norm_num at this
  obtain ⟨g, hg, hfree⟩ := GTilde.exists_conj_uIcc h hx hy
  -- `g` maps the fixed points of `h` to fixed points of `h`, backwards
  have hgfix : ∀ w, h (g w) = g w → h w = w := by
    intro w hw
    have e : (g * h * g⁻¹) (g w) = g w := by
      rcases hg with hg | hg
      · rw [hg]; exact hw
      · rw [hg]
        calc h⁻¹ (g w) = h⁻¹ (h (g w)) := by rw [hw]
          _ = g w := GTilde.inv_apply_apply _ _
    simp only [GTilde.coe_mul_apply, GTilde.inv_apply_apply] at e
    exact (GTilde.strictMono g).injective e
  -- `g` maps the developed image of `C̃₁` into that of `C̃₂`
  have hrange : ∀ s, g (D₁ s) ∈ range D₂ := by
    intro s
    rw [GTilde.mem_range_iff_of_equivariant hD₂c hD₂l.isOpenMap hD₂h]
    intro z hz hzz
    rcases uIcc_subset_uIcc_union_uIcc (b := g (D₁ 0)) hz with hz1 | hz2
    · rw [uIcc_comm] at hz1
      exact hfree z hz1 hzz
    · have hmono := (GTilde.strictMono g⁻¹).monotone
      have hw : g⁻¹ z ∈ uIcc (D₁ 0) (D₁ s) := by
        rcases mem_uIcc.1 hz2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := hmono h1
          have := hmono h2
          rw [GTilde.inv_apply_apply] at *
          exact mem_uIcc.2 (Or.inl ⟨by assumption, by assumption⟩)
        · have := hmono h1
          have := hmono h2
          rw [GTilde.inv_apply_apply] at *
          exact mem_uIcc.2 (Or.inr ⟨by assumption, by assumption⟩)
      have hfree₁ := (GTilde.mem_range_iff_of_equivariant hD₁c hD₁l.isOpenMap hD₁h (D₁ s)).1
        ⟨s, rfl⟩
      exact hfree₁ _ hw (hgfix _ (by rw [GTilde.apply_inv_apply]; exact hzz))
  rcases hg with hg | hg
  · exact exists_projIso_of_conj hL₁ hL₂ hE₁ hE₂ hD₁c hD₂c hD₁ hD₂ hD₁h hD₂h hg hrange
  · refine exists_projIso_of_conj hL₁ hL₂ hE₁ hE₂.comp_neg hD₁c (hD₂c.comp continuous_neg) hD₁
      (hD₂.comp_continuous continuous_neg) hD₁h (h' := h⁻¹) (fun s => ?_) hg (fun s => ?_)
    · show D₂ (-(s + 1)) = h⁻¹ (D₂ (-s))
      rw [show -s = -(s + 1) + 1 by ring, hD₂h, GTilde.inv_apply_apply]
    · obtain ⟨t, ht⟩ := hrange s
      exact ⟨-t, by simp only [Function.comp_apply, neg_neg]; exact ht⟩

/-- **`ℝP¹`-circles with a common lifted holonomy are projectively isomorphic** (the converse of
`GX.hasLiftedHolonomy_iff_of_isGXMorphism`). -/
theorem exists_projIso_of_hasLiftedHolonomy (hL₁ : IsCircle L₁) (hL₂ : IsCircle L₂) {f : GTilde}
    (h₁ : HasLiftedHolonomy L₁ f) (h₂ : HasLiftedHolonomy L₂ f) :
    ∃ ι : L₁ ≃ₜ L₂, IsGXMorphism PSL(2, ℝ) RP1 ι ∧ IsGXMorphism PSL(2, ℝ) RP1 ι.symm := by
  obtain ⟨E₁, D₁, hE₁, hD₁c, -, hD₁, hf₁⟩ := h₁
  obtain ⟨E₂, D₂, hE₂, hD₂c, -, hD₂, hf₂⟩ := h₂
  exact exists_projIso_of_equivariant hL₁ hL₂ hE₁ hE₂ hD₁c hD₂c hD₁ hD₂ hf₁ hf₂

/-- `ℝP¹`-circles with lifted holonomies `f` and `f⁻¹` are projectively isomorphic. -/
theorem exists_projIso_of_hasLiftedHolonomy_inv (hL₁ : IsCircle L₁) (hL₂ : IsCircle L₂)
    {f : GTilde} (h₁ : HasLiftedHolonomy L₁ f) (h₂ : HasLiftedHolonomy L₂ f⁻¹) :
    ∃ ι : L₁ ≃ₜ L₂, IsGXMorphism PSL(2, ℝ) RP1 ι ∧ IsGXMorphism PSL(2, ℝ) RP1 ι.symm := by
  obtain ⟨E₁, D₁, hE₁, hD₁c, -, hD₁, hf₁⟩ := h₁
  obtain ⟨E₂, D₂, hE₂, hD₂c, -, hD₂, hf₂⟩ := h₂
  refine exists_projIso_of_equivariant hL₁ hL₂ hE₁ hE₂.comp_neg hD₁c (hD₂c.comp continuous_neg)
    hD₁ (hD₂.comp_continuous continuous_neg) hf₁ (fun s => ?_)
  show D₂ (-(s + 1)) = f (D₂ (-s))
  rw [show -s = -(s + 1) + 1 by ring, hf₂, GTilde.apply_inv_apply]

end Circles

namespace DSAnnulus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (HS 2) M]
  [HasGroupoid M (gxGroupoid (Causal.Flat.lorentz 2) (HS 2))] {A : DSAnnulus M}
  {ε : ℝ} {hε : ε ^ 2 = 1}

/-- **BBS l.3013–3016 from the developing map alone, every `Θ`** (no `ι'_L`): the developing
map of the annulus, with its holonomy, gives a projective isomorphism `C₋ ≃ₜ C₊`. -/
theorem IsDevelopment.exists_projIso {dev : DSTilde → DSTilde} (h : A.IsDevelopment hε dev)
    (hhol : IsEquivariant hε dev) :
    letI := A.isPhotonCircle_minus.rp1ChartedSpace
    letI := A.isPhotonCircle_plus.rp1ChartedSpace
    ∃ ι : A.cMinus ≃ₜ A.cPlus, IsGXMorphism PSL(2, ℝ) RP1 ι ∧
      IsGXMorphism PSL(2, ℝ) RP1 ι.symm := by
  letI := A.isPhotonCircle_minus.rp1ChartedSpace
  letI := A.isPhotonCircle_plus.rp1ChartedSpace
  haveI := A.isPhotonCircle_minus.rp1_hasGroupoid
  haveI := A.isPhotonCircle_plus.rp1_hasGroupoid
  obtain ⟨B, hB⟩ := hhol
  obtain ⟨g, hg⟩ := exists_gTilde_of_holonomy hε h.continuous hB
  exact exists_projIso_of_equivariant A.isPhotonCircle_minus.isCircle
    A.isPhotonCircle_plus.isCircle A.isPeriodicCover_minus A.isPeriodicCover_plus
    (continuous_fst.comp (h.continuous.comp continuous_rMinus))
    (continuous_fst.comp (h.continuous.comp continuous_rPlus)) h.isDevAlong_minus
    h.isDevAlong_plus (fun s => hg (rMinus s)) (fun s => hg (rPlus s))

variable (A)

/-- **BBS l.3013–3016 (`bbsrem:causally_regular_hs_sphere_containing`) in DEC-220's form, for
every regular de Sitter annulus and every `Θ`, with no hypothesis beyond N4's data**: `C₋` and
`C₊` are projectively isomorphic. -/
theorem remark_projIso_of_regular
    (hreg : ∀ z, hsRegion (A.cover z) = .deSitter ∨ hsRegion (A.cover z) = .bdPlus ∨
      hsRegion (A.cover z) = .bdMinus) :
    letI := A.isPhotonCircle_minus.rp1ChartedSpace
    letI := A.isPhotonCircle_plus.rp1ChartedSpace
    ∃ ι : A.cMinus ≃ₜ A.cPlus, IsGXMorphism PSL(2, ℝ) RP1 ι ∧
      IsGXMorphism PSL(2, ℝ) RP1 ι.symm := by
  haveI := ChartedSpace.locPathConnectedSpace (HS 2) M
  obtain ⟨dev, hdev, hhol⟩ := A.exists_isDevelopment (ε := 1) (hε := one_pow 2)
    (semilocallySimplyConnected_of_chartedSpace_hs2 M) hreg
  exact hdev.exists_projIso hhol

/-- **`C₋` and `C₊` have the same lifted holonomies** (for the canonical orientation; a
`G̃`-conjugacy class), every `Θ`. -/
theorem hasLiftedHolonomy_iff_of_regular
    (hreg : ∀ z, hsRegion (A.cover z) = .deSitter ∨ hsRegion (A.cover z) = .bdPlus ∨
      hsRegion (A.cover z) = .bdMinus) (f : GTilde) :
    @HasLiftedHolonomy A.cMinus _ A.isPhotonCircle_minus.rp1ChartedSpace f ↔
      @HasLiftedHolonomy A.cPlus _ A.isPhotonCircle_plus.rp1ChartedSpace f := by
  letI := A.isPhotonCircle_minus.rp1ChartedSpace
  letI := A.isPhotonCircle_plus.rp1ChartedSpace
  obtain ⟨ι, hι, -⟩ := A.remark_projIso_of_regular hreg
  exact hasLiftedHolonomy_iff_of_isGXMorphism hι f

/-- **Equal angles** (DEC-220 (c)), every `Θ`. -/
theorem hasRealAngle_iff_of_regular
    (hreg : ∀ z, hsRegion (A.cover z) = .deSitter ∨ hsRegion (A.cover z) = .bdPlus ∨
      hsRegion (A.cover z) = .bdMinus) (θ : ℝ) :
    @HasRealAngle A.cMinus _ A.isPhotonCircle_minus.rp1ChartedSpace θ ↔
      @HasRealAngle A.cPlus _ A.isPhotonCircle_plus.rp1ChartedSpace θ := by
  letI := A.isPhotonCircle_minus.rp1ChartedSpace
  letI := A.isPhotonCircle_plus.rp1ChartedSpace
  obtain ⟨ι, hι, -⟩ := A.remark_projIso_of_regular hreg
  exact hasRealAngle_iff_of_isGXMorphism hι θ

/-- **Equal degrees** (DEC-220 (c), l.696–698: `f = δᵏ f₀`, `f₀` with a fixed point). -/
theorem hasDegree_iff_of_regular
    (hreg : ∀ z, hsRegion (A.cover z) = .deSitter ∨ hsRegion (A.cover z) = .bdPlus ∨
      hsRegion (A.cover z) = .bdMinus) (k : ℤ) :
    (∃ f f₀ : GTilde, @HasLiftedHolonomy A.cMinus _ A.isPhotonCircle_minus.rp1ChartedSpace f ∧
        (∃ x, f₀ x = x) ∧ f = GTilde.delta ^ k * f₀) ↔
      ∃ f f₀ : GTilde, @HasLiftedHolonomy A.cPlus _ A.isPhotonCircle_plus.rp1ChartedSpace f ∧
        (∃ x, f₀ x = x) ∧ f = GTilde.delta ^ k * f₀ := by
  constructor
  · rintro ⟨f, f₀, hf, h₀, rfl⟩
    exact ⟨_, f₀, (A.hasLiftedHolonomy_iff_of_regular hreg _).1 hf, h₀, rfl⟩
  · rintro ⟨f, f₀, hf, h₀, rfl⟩
    exact ⟨_, f₀, (A.hasLiftedHolonomy_iff_of_regular hreg _).2 hf, h₀, rfl⟩

/-- **DEC-220 (a): the remark at `Θ = 0` without `ι'_L`**: if `Θ₋ = 0`, then `C₋ ≅ C₊`
projectively, `Θ₊ = 0`, and every lifted holonomy of `C₊` (hence of `C₋`) has a fixed point and
is parabolic or hyperbolic: `C±` are parabolic or hyperbolic of degree `0`. -/
theorem remark_theta_zero
    (hreg : ∀ z, hsRegion (A.cover z) = .deSitter ∨ hsRegion (A.cover z) = .bdPlus ∨
      hsRegion (A.cover z) = .bdMinus)
    (hθ : @HasRealAngle A.cMinus _ A.isPhotonCircle_minus.rp1ChartedSpace 0) :
    letI := A.isPhotonCircle_minus.rp1ChartedSpace
    letI := A.isPhotonCircle_plus.rp1ChartedSpace
    (∃ ι : A.cMinus ≃ₜ A.cPlus, IsGXMorphism PSL(2, ℝ) RP1 ι ∧
        IsGXMorphism PSL(2, ℝ) RP1 ι.symm) ∧ HasRealAngle A.cPlus 0 ∧
      ∀ f : GTilde, HasLiftedHolonomy A.cPlus f →
        (∃ x, f x = x) ∧ (GTilde.IsParabolic f ∨ GTilde.IsHyperbolic f) := by
  letI := A.isPhotonCircle_minus.rp1ChartedSpace
  letI := A.isPhotonCircle_plus.rp1ChartedSpace
  haveI := A.isPhotonCircle_plus.rp1_hasGroupoid
  have hθp := (A.hasRealAngle_iff_of_regular hreg 0).1 hθ
  refine ⟨A.remark_projIso_of_regular hreg, hθp, fun f hf => ?_⟩
  have ha : 0 = GTilde.angle f := hθp.unique ⟨f, hf, rfl⟩
  have hτ : CircleDeg1Lift.translationNumber ((f : CircleDeg1Liftˣ) : CircleDeg1Lift) = 0 := by
    rw [GTilde.angle] at ha
    have := Real.pi_pos
    nlinarith
  obtain ⟨x, hx⟩ := CircleDeg1Lift.exists_eq_add_translationNumber
    (f := ((f : CircleDeg1Liftˣ) : CircleDeg1Lift)) (GTilde.continuous f)
  rw [hτ, add_zero] at hx
  refine ⟨⟨x, hx⟩, ?_⟩
  rcases PSL2.trichotomy (GTilde.toPSL f) with h1 | he | hp | hh
  · exfalso
    have hk : f ∈ GTilde.toPSL.ker := h1
    rw [GTilde.ker_toPSL, Subgroup.mem_zpowers_iff] at hk
    obtain ⟨n, rfl⟩ := hk
    have hx' : ((GTilde.delta ^ n : GTilde) : ℝ → ℝ) x = x := hx
    rw [GTilde.delta_zpow_apply] at hx'
    obtain ⟨y, hy⟩ := hf.lt_apply
    rw [GTilde.delta_zpow_apply] at hy
    linarith
  · exact absurd hx (GTilde.IsElliptic.apply_ne he x)
  · exact Or.inl hp
  · exact Or.inr hh

end DSAnnulus

/-! ### Instances -/

/-- **Instance of the annulus statements**: the model annulus `dS² ∪ ∂ℍ²±` of `HS²` (`Θ = 2π`). -/
theorem modelAnnulus_remark_projIso {ε : ℝ} (hε : ε ^ 2 = 1) :
    letI := (modelAnnulus hε).isPhotonCircle_minus.rp1ChartedSpace
    letI := (modelAnnulus hε).isPhotonCircle_plus.rp1ChartedSpace
    ∃ ι : (modelAnnulus hε).cMinus ≃ₜ (modelAnnulus hε).cPlus, IsGXMorphism PSL(2, ℝ) RP1 ι ∧
      IsGXMorphism PSL(2, ℝ) RP1 ι.symm :=
  (modelAnnulus hε).remark_projIso_of_regular (modelAnnulus_region hε)

/-- **Instance, hyperbolic of degree `0`, orientations opposite**: for `f` the lift of
`diag(2, ½)` fixing `0`, an `ℝP¹`-circle of lifted holonomy `f` and one of lifted holonomy `f⁻¹`
(developed on components of `ℝ ∖ Fix f` moved in opposite directions) are projectively
isomorphic: the quarter-turn branch of `GX.GTilde.exists_conj_uIcc`. -/
theorem exists_projIso_hyperbolic_instance :
    ∃ f : GTilde, GTilde.IsHyperbolic f ∧ (∃ x, f x = x) ∧
      ∃ (L₁ L₂ : Type) (_ : TopologicalSpace L₁) (_ : TopologicalSpace L₂)
        (_ : ChartedSpace RP1 L₁) (_ : ChartedSpace RP1 L₂),
        HasLiftedHolonomy L₁ f ∧ HasLiftedHolonomy L₂ f⁻¹ ∧
          ∃ ι : L₁ ≃ₜ L₂, IsGXMorphism PSL(2, ℝ) RP1 ι ∧ IsGXMorphism PSL(2, ℝ) RP1 ι.symm := by
  set l : ℝˣ := Units.mk0 2 two_ne_zero
  obtain ⟨f, hf, hf0⟩ := GTilde.exists_lift_slDiag l
  have hh : GTilde.IsHyperbolic f := by
    show PSL2.IsHyperbolic (GTilde.toPSL f)
    rw [hf]
    exact PSL2.isHyperbolic_slDiag (by norm_num [l])
  have hfix : ∃ x, f x = x := ⟨0, hf0⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x, x < f x := by
    by_contra hcon
    push Not at hcon
    exact GTilde.IsHyperbolic.not_forall_ge hh hfix hcon
  obtain ⟨x₁, hx₁⟩ : ∃ x, f x < x := by
    by_contra hcon
    push Not at hcon
    exact GTilde.IsHyperbolic.not_forall_le hh hfix hcon
  have hx₁' : x₁ < f⁻¹ x₁ := by
    have := GTilde.strictMono f⁻¹ hx₁
    rwa [GTilde.inv_apply_apply] at this
  obtain ⟨L₁, _, cs₁, hcs₁, hL₁, E₁, D₁, hE₁, hD₁c, hD₁m, hD₁, hD₁f, -⟩ :=
    exists_hasLiftedHolonomy_of_lt_apply hx₀
  obtain ⟨L₂, _, cs₂, hcs₂, hL₂, E₂, D₂, hE₂, hD₂c, hD₂m, hD₂, hD₂f, -⟩ :=
    exists_hasLiftedHolonomy_of_lt_apply hx₁'
  have h₁ : HasLiftedHolonomy L₁ f := ⟨E₁, D₁, hE₁, hD₁c, hD₁m, hD₁, hD₁f⟩
  have h₂ : HasLiftedHolonomy L₂ f⁻¹ := ⟨E₂, D₂, hE₂, hD₂c, hD₂m, hD₂, hD₂f⟩
  exact ⟨f, hh, hfix, L₁, L₂, inferInstance, inferInstance, cs₁, cs₂, h₁, h₂,
    exists_projIso_of_hasLiftedHolonomy_inv hL₁ hL₂ h₁ h₂⟩

/-- The component of `{x | x < F x}` through `x₀ ∈ ]a, b[` lies in `]a, b[` when `a`, `b` are
fixed. -/
theorem GTilde.connectedComponentIn_subset_Ioo {F : GTilde} {a b x₀ : ℝ} (ha : F a = a)
    (hb : F b = b) (hx : x₀ ∈ Ioo a b) (h : x₀ < F x₀) :
    connectedComponentIn {x | x < F x} x₀ ⊆ Ioo a b := by
  set S := {x : ℝ | x < F x}
  have hC : (connectedComponentIn S x₀).OrdConnected :=
    isPreconnected_connectedComponentIn.ordConnected
  have hx₀ : x₀ ∈ connectedComponentIn S x₀ := mem_connectedComponentIn (show x₀ ∈ S from h)
  have hsub := connectedComponentIn_subset S x₀
  intro z hz
  refine ⟨lt_of_not_ge fun hza => ?_, lt_of_not_ge fun hzb => ?_⟩
  · have : a ∈ S := hsub (hC.out hz hx₀ ⟨hza, hx.1.le⟩)
    simp [S, ha] at this
  · have : b ∈ S := hsub (hC.out hx₀ hz ⟨hx.2.le, hzb⟩)
    simp [S, hb] at this

/-- **Instance, parabolic of degree `0`**: two `ℝP¹`-circles of the same parabolic lifted
holonomy `f` (fixing `ℤ`), developed on the disjoint components `]0, 1[` and `]1, 2[`, are
projectively isomorphic: the `δ`-branch of `GX.GTilde.exists_conj_uIcc`. -/
theorem exists_projIso_parabolic_instance :
    ∃ f : GTilde, GTilde.IsParabolic f ∧ f 0 = 0 ∧ f 1 = 1 ∧ 1 / 2 < f (1 / 2) ∧
      ∃ (L₁ L₂ : Type) (_ : TopologicalSpace L₁) (_ : TopologicalSpace L₂)
        (_ : ChartedSpace RP1 L₁) (_ : ChartedSpace RP1 L₂) (E₁ : ℝ → L₁) (E₂ : ℝ → L₂)
        (D₁ D₂ : ℝ → ℝ), IsPeriodicCover E₁ ∧ IsPeriodicCover E₂ ∧ StrictMono D₁ ∧
          StrictMono D₂ ∧ IsDevAlong E₁ (RP1.proj ∘ D₁) ∧ IsDevAlong E₂ (RP1.proj ∘ D₂) ∧
          (∀ s, D₁ (s + 1) = f (D₁ s)) ∧ (∀ s, D₂ (s + 1) = f (D₂ s)) ∧
          range D₁ ⊆ Ioo 0 1 ∧ range D₂ ⊆ Ioo 1 2 ∧
          ∃ ι : L₁ ≃ₜ L₂, IsGXMorphism PSL(2, ℝ) RP1 ι ∧ IsGXMorphism PSL(2, ℝ) RP1 ι.symm := by
  obtain ⟨f₁, hf₁, hf₁0⟩ := GTilde.exists_lift_slUpper 1
  have hp₁ : GTilde.IsParabolic f₁ := by
    show PSL2.IsParabolic (GTilde.toPSL f₁)
    rw [hf₁]
    exact PSL2.isParabolic_slUpper one_ne_zero
  have h12 : f₁ (1 / 2) ≠ 1 / 2 := by
    intro h
    obtain ⟨n, hn⟩ := GTilde.IsParabolic.eq_add_int_of_fixed hp₁ hf₁0 h
    have h1 : (0 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 1 := by linarith
    have h1' : 0 < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    omega
  obtain ⟨F, hp, hF0, hF12⟩ : ∃ F : GTilde, GTilde.IsParabolic F ∧ F 0 = 0 ∧ 1 / 2 < F (1 / 2) := by
    rcases lt_or_gt_of_ne h12 with h | h
    · refine ⟨f₁⁻¹, ?_, ?_, ?_⟩
      · show PSL2.IsParabolic (GTilde.toPSL f₁⁻¹)
        rw [map_inv, hf₁, ← QuotientGroup.mk_inv, slUpper_inv]
        exact PSL2.isParabolic_slUpper (by norm_num)
      · have := GTilde.inv_apply_apply f₁ 0
        rwa [hf₁0] at this
      · have := GTilde.strictMono f₁⁻¹ h
        rwa [GTilde.inv_apply_apply] at this
    · exact ⟨f₁, hp₁, hf₁0, h⟩
  have hF1 : F 1 = 1 := by
    have := GTilde.map_add_int F 0 1
    rw [hF0] at this
    simpa using this
  have hF2 : F 2 = 2 := by
    have := GTilde.map_add_int F 0 2
    rw [hF0] at this
    simpa using this
  have hF32 : 3 / 2 < F (3 / 2) := by
    have := GTilde.map_add_int F (1 / 2) 1
    rw [show (1 / 2 : ℝ) + ((1 : ℤ) : ℝ) = 3 / 2 by norm_num] at this
    rw [this]
    push_cast
    linarith
  obtain ⟨L₁, _, cs₁, hcs₁, hL₁, E₁, D₁, hE₁, hD₁c, hD₁m, hD₁, hD₁f, hr₁⟩ :=
    exists_hasLiftedHolonomy_of_lt_apply hF12
  obtain ⟨L₂, _, cs₂, hcs₂, hL₂, E₂, D₂, hE₂, hD₂c, hD₂m, hD₂, hD₂f, hr₂⟩ :=
    exists_hasLiftedHolonomy_of_lt_apply hF32
  have h₁ : HasLiftedHolonomy L₁ F := ⟨E₁, D₁, hE₁, hD₁c, hD₁m, hD₁, hD₁f⟩
  have h₂ : HasLiftedHolonomy L₂ F := ⟨E₂, D₂, hE₂, hD₂c, hD₂m, hD₂, hD₂f⟩
  refine ⟨F, hp, hF0, hF1, hF12, L₁, L₂, inferInstance, inferInstance, cs₁, cs₂, E₁, E₂, D₁, D₂,
    hE₁, hE₂, hD₁m, hD₂m, hD₁, hD₂, hD₁f, hD₂f, ?_, ?_,
    exists_projIso_of_hasLiftedHolonomy hL₁ hL₂ h₁ h₂⟩
  · rw [hr₁]
    exact GTilde.connectedComponentIn_subset_Ioo hF0 hF1 ⟨by norm_num, by norm_num⟩ hF12
  · rw [hr₂]
    exact GTilde.connectedComponentIn_subset_Ioo hF1 hF2 ⟨by norm_num, by norm_num⟩ hF32

end GX
