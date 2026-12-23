import GX.BBS.HSTorusModel

/-!
# The four regions of the regular HS-torus are annuli

Research target `T-bbs-pospos-torus-annuli` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`
N55 § 2), the word « annular » of the first sentence of `bbsrem:pospos`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2162–2164), on the surface `GX.hsTorusQuotient` of
`GX.BBS.HSTorusModel`, whose checklist left « annular » ⚠. No label is marked: `bbsrem:pospos`
claims the surgery that follows (T-bbs-pospos-surgery), not this surface. « Annulus » is DEC-293's
reading: an open region homeomorphic to `Circle × ℝ`. 0 `sorry`, standard axioms only.

> consider a regular HS-surface made of one annular past hyperbolic region connected to one
> annular future hyperbolic region by two de Sitter regions isometric to the region
> $T' = W/\langle\gamma_{0}\rangle$ appearing in the proof of Proposition~\ref{pro.hyphyp}.
> (l.2162–2164)

## Main declarations

* **(1) Generic.** `ℤ` acting on `X` by homeomorphisms, `S ⊆ X` open and invariant,
  `Ψ : S ≃ₜ ℝ × ℝ` with `Ψ (n • x) = Ψ x + (n c, 0)`: `[S] = orbitMk '' S ≃ₜ ℝ/cℤ × ℝ`
  (`GX.orbitAnnulusHomeo`, `[x] ↦ (Ψ₁ x mod c, Ψ₂ x)`, `GX.orbitAnnulusHomeo_mk`) and, for
  `c ≠ 0`, `≃ₜ Circle × ℝ` (`GX.orbitCircleHomeo`, `GX.orbitCircleHomeo_mk`). The subspace
  topology of `[S]` is the quotient one: `S → [S]` is open, continuous, onto
  (`GX.isQuotientMap_orbitImageMk`, from `isOpenMap_quotient_mk'_mul`).
* **The transverse coordinate** `τ(σ) = x₁/√|Q(σ)|` (`GX.hsTorusTau`), `= (dsHat σ).2 0` on `dS²`
  (`GX.hsTorusTau_eq_dsHat`), invariant under every `HS.boost 1 a` (`GX.hsTorusTau_boost`), so
  `(F, τ)` is translated by `(2nζ, 0)` by `n` (`GX.hsTorusFTau_smul`).
* **(2) Hyperbolic.** `ℍ²± ∩ Ω ≃ₜ ℝ²` by `(F, τ)` (`GX.hsTorusHypHomeo`); the inverse
  `GX.hsHypPt` is, in Klein coordinates, `(±1, r/(√(1 + r²) cosh (f/2)), ± tanh (f/2))`, the
  normalisation of `x₀ ± x₂ = ±√(1 + r²) e^{±f/2}`, `x₁ = r`.
* **(3) De Sitter.** `W_I`, `W_J` `≃ₜ ℝ²` by `(F, τ)` (`GX.hsTorusDSHomeo`, `b = true` for `W_I`,
  `GX.hsTorusDS_true`, `GX.hsTorusDS_false`); the inverse `GX.hsDSPt` is the point at height
  `t = w/√(1 + w²)`, `w = ±cosh (f/2) (r + tanh (f/2))`, of the `1`-leaf ending at
  `(1, ±1/cosh (f/2), tanh (f/2))`. In the leaf parametrisation `GX.hsTorusPhi`:
  `F = log ((1 + sin θ)/(1 − sin θ))` (`GX.hsTorusF_hsTorusPhi`) and
  `τ = cos θ · t/√(1 − t²) − sin θ` (`GX.hsTorusTau_hsTorusPhi`), strictly increasing in `t` on
  `W_I` and decreasing on `W_J` (`GX.strictMonoOn_hsTorusTau_hsTorusPhi`,
  `GX.strictAntiOn_hsTorusTau_hsTorusPhi`): the roadmap's refutation clause does not occur.
* **(4) Assembly**, every `ζ > 0`: `GX.hsTorusHypAnnulus` (`ℍ²±(T) ≃ₜ Circle × ℝ`),
  `GX.hsTorusDIAnnulus`, `GX.hsTorusDJAnnulus`, each `[σ] ↦ (e^{2πi F(σ)/(2ζ)}, τ(σ))`
  (`…_mk`); `GX.hsTorusQuotient_regions_annuli`: every hyperbolic region of each sign and every
  de Sitter region of `GX.hsTorusQuotient` is homeomorphic to `Circle × ℝ`. The instance `ζ = 1`
  (`GX.hsTorusAnnuli_one_instance`): at the four points of `GX.hsTorusQuotient_one_instance`, the
  values `(1, 0)`, `(1, 0)`, `(1, 1)`, `(1, 1)`.

## Hypothesis checklist

| l.2162–2164 / N55 § 2 | here |
|---|---|
| « one annular past (future) hyperbolic region » | ✓ the unique hyperbolic region of each sign (`GX.hsTorusQuotient_hypRegions`) is `≃ₜ Circle × ℝ` (DEC-293) |
| « two de Sitter regions » (annular, N55 § 2) | ✓ both `D_I`, `D_J` `≃ₜ Circle × ℝ` |
| `ζ` | ✓ every `ζ > 0`; the instance at `ζ = 1` |

## SCOPE (disclosed)

* **(a) Reading.** « annular » is DEC-293's « homeomorphic to `Circle × ℝ` ».
* **(b) Not here** (the roadmap's « not asked »): that the quotient is homeomorphic to the torus. The
  isometry of `D_I` and `D_J` with `T′ = W/⟨B_ζ⟩` is in `GX.BBS.HSTorusAdjacent`.
* **(c) Nothing printed is asserted or refuted.**

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSTorusModel` (and through it `HSCausal`, `PhotonCircles`, `Singular/Quotient`);
lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The generic quotient: a strip `S ≃ₜ ℝ²` on which `ℤ` acts by a translation -/

section OrbitAnnulus

variable {X : Type*} [TopologicalSpace X] [MulAction (Multiplicative ℤ) X]
  {S : Set X} (hS : ∀ (n : Multiplicative ℤ) (x : X), x ∈ S → n • x ∈ S)
  {c : ℝ} (Ψ : S ≃ₜ ℝ × ℝ)

/-- The projection `S → [S]`, `x ↦ [x]`, onto the image of `S` in the orbit space. -/
def orbitImageMk (S : Set X) (x : S) : orbitMk (Multiplicative ℤ) '' S :=
  ⟨orbitMk (Multiplicative ℤ) (x : X), x, x.2, rfl⟩

theorem continuous_orbitImageMk (S : Set X) : Continuous (orbitImageMk S) :=
  (continuous_quot_mk.comp continuous_subtype_val).subtype_mk _

omit [TopologicalSpace X] in
theorem surjective_orbitImageMk (S : Set X) : Function.Surjective (orbitImageMk S) := by
  rintro ⟨y, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem isOpenMap_orbitImageMk [ContinuousConstSMul (Multiplicative ℤ) X] {S : Set X} (hSo : IsOpen S) : IsOpenMap (orbitImageMk S) := by
  intro U hU
  have hU' : IsOpen ((↑) '' U : Set X) := hSo.isOpenMap_subtype_val U hU
  have hπ : IsOpen (orbitMk (Multiplicative ℤ) '' ((↑) '' U : Set X)) :=
    isOpenMap_quotient_mk'_mul _ hU'
  refine isOpen_induced_iff.2 ⟨_, hπ, ?_⟩
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨_, ⟨x, hxU, rfl⟩, he⟩
    refine ⟨x, hxU, Subtype.ext ?_⟩
    exact he
  · rintro ⟨x, hxU, he⟩
    exact ⟨x, ⟨x, hxU, rfl⟩, congrArg Subtype.val he⟩

theorem isQuotientMap_orbitImageMk [ContinuousConstSMul (Multiplicative ℤ) X] {S : Set X} (hSo : IsOpen S) :
    Topology.IsQuotientMap (orbitImageMk S) :=
  (isOpenMap_orbitImageMk hSo).isQuotientMap (continuous_orbitImageMk S)
    (surjective_orbitImageMk S)

/-- `S → ℝ/cℤ × ℝ`, `x ↦ (Ψ₁ x mod c, Ψ₂ x)`. -/
def orbitAnnulusAux (c : ℝ) (Ψ : S ≃ₜ ℝ × ℝ) (x : S) : AddCircle c × ℝ :=
  (((Ψ x).1 : ℝ) , (Ψ x).2)

variable {hS} in
theorem orbitAnnulusAux_eq_of_orbitMk_eq
    (hΨ : ∀ (n : Multiplicative ℤ) (x : S),
      Ψ ⟨n • (x : X), hS n x x.2⟩ = ((Ψ x).1 + n.toAdd * c, (Ψ x).2))
    {x x' : S} (h : orbitMk (Multiplicative ℤ) (x : X) = orbitMk _ (x' : X)) :
    orbitAnnulusAux c Ψ x = orbitAnnulusAux c Ψ x' := by
  obtain ⟨γ, hγ⟩ := exists_smul_eq_of_orbitMk_eq h
  have hx' : x' = ⟨γ • (x : X), hS γ x x.2⟩ := Subtype.ext hγ.symm
  rw [hx', orbitAnnulusAux, orbitAnnulusAux, hΨ]
  refine Prod.ext (QuotientAddGroup.eq_iff_sub_mem.2
    (AddSubgroup.mem_zmultiples_iff.2 ⟨-γ.toAdd, ?_⟩)) rfl
  simp [zsmul_eq_mul]

/-- **The map `[S] → ℝ/cℤ × ℝ`**, read on any representative. -/
def orbitAnnulusFun (c : ℝ) (Ψ : S ≃ₜ ℝ × ℝ) (y : orbitMk (Multiplicative ℤ) '' S) :
    AddCircle c × ℝ :=
  orbitAnnulusAux c Ψ ⟨y.2.choose, y.2.choose_spec.1⟩

variable {hS} in
theorem orbitAnnulusFun_mk
    (hΨ : ∀ (n : Multiplicative ℤ) (x : S),
      Ψ ⟨n • (x : X), hS n x x.2⟩ = ((Ψ x).1 + n.toAdd * c, (Ψ x).2)) (x : S) :
    orbitAnnulusFun c Ψ (orbitImageMk S x) = orbitAnnulusAux c Ψ x := by
  have h := (orbitImageMk S x).2.choose_spec.2
  exact orbitAnnulusAux_eq_of_orbitMk_eq Ψ hΨ h

variable {hS} in
theorem injective_orbitAnnulusFun
    (hΨ : ∀ (n : Multiplicative ℤ) (x : S),
      Ψ ⟨n • (x : X), hS n x x.2⟩ = ((Ψ x).1 + n.toAdd * c, (Ψ x).2)) :
    Function.Injective (orbitAnnulusFun c Ψ) := by
  intro y y' h
  obtain ⟨x, rfl⟩ := surjective_orbitImageMk S y
  obtain ⟨x', rfl⟩ := surjective_orbitImageMk S y'
  rw [orbitAnnulusFun_mk Ψ hΨ, orbitAnnulusFun_mk Ψ hΨ] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 h1)
  have he : x' = ⟨Multiplicative.ofAdd (-k) • (x : X), hS _ x x.2⟩ := by
    refine Ψ.injective ?_
    rw [hΨ]
    refine Prod.ext ?_ h2.symm
    simp only [toAdd_ofAdd, Int.cast_neg]
    rw [zsmul_eq_mul] at hk
    linarith
  refine Subtype.ext ?_
  change orbitMk (Multiplicative ℤ) (x : X) = orbitMk _ (x' : X)
  rw [he]
  exact (orbitMk_smul _ _).symm

theorem surjective_orbitAnnulusFun
    (hΨ : ∀ (n : Multiplicative ℤ) (x : S),
      Ψ ⟨n • (x : X), hS n x x.2⟩ = ((Ψ x).1 + n.toAdd * c, (Ψ x).2)) :
    Function.Surjective (orbitAnnulusFun c Ψ) := by
  rintro ⟨θ, r⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨orbitImageMk S (Ψ.symm (a, r)), ?_⟩
  rw [orbitAnnulusFun_mk Ψ hΨ, orbitAnnulusAux, Homeomorph.apply_symm_apply]

variable {hS} in
theorem continuous_orbitAnnulusFun [ContinuousConstSMul (Multiplicative ℤ) X] (hSo : IsOpen S)
    (hΨ : ∀ (n : Multiplicative ℤ) (x : S),
      Ψ ⟨n • (x : X), hS n x x.2⟩ = ((Ψ x).1 + n.toAdd * c, (Ψ x).2)) :
    Continuous (orbitAnnulusFun c Ψ) := by
  refine (isQuotientMap_orbitImageMk hSo).continuous_iff.2 ?_
  have h : orbitAnnulusFun c Ψ ∘ orbitImageMk S = orbitAnnulusAux c Ψ :=
    funext (orbitAnnulusFun_mk Ψ hΨ)
  rw [h]
  exact (continuous_quot_mk.comp Ψ.continuous.fst).prodMk Ψ.continuous.snd

variable {hS} in
theorem isOpenMap_orbitAnnulusFun
    (hΨ : ∀ (n : Multiplicative ℤ) (x : S),
      Ψ ⟨n • (x : X), hS n x x.2⟩ = ((Ψ x).1 + n.toAdd * c, (Ψ x).2)) :
    IsOpenMap (orbitAnnulusFun c Ψ) := by
  intro U hU
  have h : orbitAnnulusFun c Ψ '' U = Prod.map ((↑) : ℝ → AddCircle c) id ''
      (Ψ '' (orbitImageMk S ⁻¹' U)) := by
    rw [image_image]
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := surjective_orbitImageMk S y
      exact ⟨x, hy, (orbitAnnulusFun_mk Ψ hΨ x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, orbitAnnulusFun_mk Ψ hΨ x⟩
  rw [h]
  exact (QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id) _
    (Ψ.isOpenMap _ (hU.preimage (continuous_orbitImageMk S)))

/-- **(1) `[S] ≃ₜ ℝ/cℤ × ℝ`**: if `ℤ` acts on `X` by homeomorphisms, `S ⊆ X` is open and
invariant, and `Ψ : S ≃ₜ ℝ²` carries `n •` to the translation by `(n c, 0)`, the image of `S` in
the orbit space is the annulus `ℝ/cℤ × ℝ`, by `[x] ↦ (Ψ₁ x mod c, Ψ₂ x)`
(`GX.orbitAnnulusHomeo_mk`). -/
def orbitAnnulusHomeo [ContinuousConstSMul (Multiplicative ℤ) X] (hSo : IsOpen S)
    (hΨ : ∀ (n : Multiplicative ℤ) (x : S),
      Ψ ⟨n • (x : X), hS n x x.2⟩ = ((Ψ x).1 + n.toAdd * c, (Ψ x).2)) :
    orbitMk (Multiplicative ℤ) '' S ≃ₜ AddCircle c × ℝ :=
  (Equiv.ofBijective _ ⟨injective_orbitAnnulusFun Ψ hΨ, surjective_orbitAnnulusFun hS Ψ hΨ⟩
    ).toHomeomorphOfContinuousOpen (continuous_orbitAnnulusFun Ψ hSo hΨ)
    (isOpenMap_orbitAnnulusFun Ψ hΨ)

theorem orbitAnnulusHomeo_mk [ContinuousConstSMul (Multiplicative ℤ) X] (hSo : IsOpen S)
    (hΨ : ∀ (n : Multiplicative ℤ) (x : S),
      Ψ ⟨n • (x : X), hS n x x.2⟩ = ((Ψ x).1 + n.toAdd * c, (Ψ x).2)) (x : S) :
    orbitAnnulusHomeo hS Ψ hSo hΨ (orbitImageMk S x) = (((Ψ x).1 : AddCircle c), (Ψ x).2) :=
  orbitAnnulusFun_mk Ψ hΨ x

/-- **`[S] ≃ₜ Circle × ℝ`** (`c ≠ 0`), through `AddCircle.homeomorphCircle`. -/
def orbitCircleHomeo [ContinuousConstSMul (Multiplicative ℤ) X] (hSo : IsOpen S)
    (hΨ : ∀ (n : Multiplicative ℤ) (x : S),
      Ψ ⟨n • (x : X), hS n x x.2⟩ = ((Ψ x).1 + n.toAdd * c, (Ψ x).2)) (hc : c ≠ 0) :
    orbitMk (Multiplicative ℤ) '' S ≃ₜ Circle × ℝ :=
  (orbitAnnulusHomeo hS Ψ hSo hΨ).trans
    ((AddCircle.homeomorphCircle hc).prodCongr (Homeomorph.refl ℝ))

theorem orbitCircleHomeo_mk [ContinuousConstSMul (Multiplicative ℤ) X] (hSo : IsOpen S)
    (hΨ : ∀ (n : Multiplicative ℤ) (x : S),
      Ψ ⟨n • (x : X), hS n x x.2⟩ = ((Ψ x).1 + n.toAdd * c, (Ψ x).2)) (hc : c ≠ 0) (x : S) :
    orbitCircleHomeo hS Ψ hSo hΨ hc (orbitImageMk S x) =
      (Circle.exp (2 * Real.pi / c * (Ψ x).1), (Ψ x).2) := by
  rw [orbitCircleHomeo, Homeomorph.trans_apply, orbitAnnulusHomeo_mk]
  refine Prod.ext ?_ rfl
  change AddCircle.homeomorphCircle hc ((Ψ x).1 : AddCircle c) = _
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]

end OrbitAnnulus

/-! ## 2. Real-variable identities -/

section RealIds

/-- `(1 + tanh h)/(1 − tanh h) = e^{2h}`. -/
theorem hsTorus_tanh_ratio (h : ℝ) :
    (1 + Real.tanh h) / (1 - Real.tanh h) = Real.exp (2 * h) := by
  have hk := Real.cosh_pos h
  have h1 : 1 + Real.tanh h = Real.exp h / Real.cosh h := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh]; field_simp
  have h2 : 1 - Real.tanh h = Real.exp (-h) / Real.cosh h := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh]; field_simp
  rw [h1, h2, div_div_div_cancel_right₀ hk.ne', ← Real.exp_sub]
  ring_nf

/-- `cosh² h (1 − tanh² h) = 1`. -/
theorem hsTorus_cosh_sq_mul (h : ℝ) : Real.cosh h ^ 2 * (1 - Real.tanh h ^ 2) = 1 := by
  have hk := Real.cosh_pos h
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, mul_sub, mul_div_cancel₀ _ (pow_pos hk 2).ne',
    Real.cosh_sq]
  ring

/-- `tanh (log ((1 + u)/(1 − u)) / 2) = u` for `|u| < 1`. -/
theorem hsTorus_tanh_log {u : ℝ} (hu : |u| < 1) :
    Real.tanh (Real.log ((1 + u) / (1 - u)) / 2) = u := by
  obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
  have hq : 0 < (1 + u) / (1 - u) := div_pos (by linarith) (by linarith)
  have h := hsTorus_tanh_ratio (Real.log ((1 + u) / (1 - u)) / 2)
  rw [show 2 * (Real.log ((1 + u) / (1 - u)) / 2) = Real.log ((1 + u) / (1 - u)) by ring,
    Real.exp_log hq] at h
  set T := Real.tanh (Real.log ((1 + u) / (1 - u)) / 2)
  have hT := Real.tanh_lt_one (Real.log ((1 + u) / (1 - u)) / 2)
  have h1 : (1 - T) ≠ 0 := by linarith
  have h2 : (1 - u) ≠ 0 := by linarith
  rw [div_eq_div_iff h1 h2] at h
  linarith

/-- `t = w/√(1 + w²)` has `√(1 − t²) = 1/√(1 + w²)`. -/
theorem hsTorus_sqrt_one_sub (w : ℝ) :
    √(1 - (w / √(1 + w ^ 2)) ^ 2) = (√(1 + w ^ 2))⁻¹ := by
  have hp : 0 < 1 + w ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 hp
  have hsq := Real.sq_sqrt hp.le
  rw [div_pow, hsq, show 1 - w ^ 2 / (1 + w ^ 2) = ((√(1 + w ^ 2))⁻¹) ^ 2 by
    rw [inv_pow, hsq]; field_simp; ring]
  exact Real.sqrt_sq (inv_nonneg.2 hs.le)

theorem hsTorus_sq_lt_one (w : ℝ) : (w / √(1 + w ^ 2)) ^ 2 < 1 := by
  have hp : 0 < 1 + w ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt hp.le, div_lt_one hp]
  linarith

/-- `t/√(1 − t²) = w` at `t = w/√(1 + w²)`. -/
theorem hsTorus_div_sqrt_one_sub (w : ℝ) :
    w / √(1 + w ^ 2) / √(1 - (w / √(1 + w ^ 2)) ^ 2) = w := by
  have hs := Real.sqrt_pos.2 (show 0 < 1 + w ^ 2 by positivity)
  rw [hsTorus_sqrt_one_sub, div_inv_eq_mul, div_mul_cancel₀ _ hs.ne']

/-- `w/√(1 + w²) = t` at `w = t/√(1 − t²)`, `t² < 1`. -/
theorem hsTorus_div_sqrt_one_add {t : ℝ} (ht : t ^ 2 < 1) :
    t / √(1 - t ^ 2) / √(1 + (t / √(1 - t ^ 2)) ^ 2) = t := by
  have hp : 0 < 1 - t ^ 2 := by linarith
  have hs := Real.sqrt_pos.2 hp
  have hsq := Real.sq_sqrt hp.le
  have h1 : 1 + (t / √(1 - t ^ 2)) ^ 2 = ((√(1 - t ^ 2))⁻¹) ^ 2 := by
    rw [div_pow, hsq, inv_pow, hsq]; field_simp; ring
  rw [h1, Real.sqrt_sq (inv_nonneg.2 hs.le), div_inv_eq_mul, div_mul_cancel₀ _ hs.ne']

end RealIds

/-! ## 3. The transverse coordinate `τ = x₁/√|Q|` -/

section Tau

/-- **The transverse coordinate** `τ(σ) = x₁/√|Q(σ)|`, `x₁` the first spatial coordinate: on
`dS²` it is `(dsHat σ).2 0` (`GX.hsTorusTau_eq_dsHat`); it is invariant under every boost
`HS.boost 1 a` (`GX.hsTorusTau_boost`), which fixes `e₁` and `Q`. -/
def hsTorusTau (σ : HS 2) : ℝ := (σ : 𝕄).2 0 / √|Causal.Flat.minkQ (σ : 𝕄)|

theorem hsTorusTau_eq_dsHat {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) :
    hsTorusTau σ = (dsHat σ).2 0 := by
  have hQ : 0 < Causal.Flat.minkQ (σ : 𝕄) := hσ
  rw [hsTorusTau, dsHat, abs_of_pos hQ, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
    div_eq_inv_mul]

/-- **`τ` is boost-invariant.** -/
theorem hsTorusTau_boost (a : ℝ) (σ : HS 2) :
    hsTorusTau (HS.boost (1 : Fin 2) a • σ) = hsTorusTau σ := by
  obtain ⟨c, hc, hcB⟩ := HS.exists_coe_smul (HS.boost (1 : Fin 2) a) σ
  rw [hsTorusTau, hsTorusTau, hcB, Causal.Flat.minkQ_smul,
    Causal.Flat.lorentz.minkQ_apply (HS.boost (1 : Fin 2) a).2, Prod.smul_snd, PiLp.smul_apply,
    boost_one_snd_zero, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg c), Real.sqrt_mul
      (sq_nonneg c), Real.sqrt_sq hc.le, mul_div_mul_left _ _ hc.ne']

theorem continuousOn_hsTorusTau :
    ContinuousOn hsTorusTau {σ : HS 2 | Causal.Flat.minkQ (σ : 𝕄) ≠ 0} := by
  have hq : Continuous fun σ : HS 2 => Causal.Flat.minkQ (σ : 𝕄) :=
    Causal.Flat.continuous_minkQ.comp continuous_subtype_val
  have hx : Continuous fun σ : HS 2 => (σ : 𝕄).2 0 :=
    (PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp continuous_subtype_val)
  exact hx.continuousOn.div (Real.continuous_sqrt.comp hq.abs).continuousOn fun σ hσ =>
    (Real.sqrt_pos.2 (abs_pos.2 hσ)).ne'

/-- **The pair `(F, τ)` on `Ω`**, translated by `(2nζ, 0)` by `n`. -/
theorem hsTorusFTau_smul {ζ : ℝ} (n : Multiplicative ℤ) (σ : HSTorus ζ) :
    (HSTorus.logF (n • σ), hsTorusTau (n • σ).val) =
      (HSTorus.logF σ + n.toAdd * (2 * ζ), hsTorusTau σ.val) := by
  rw [HSTorus.logF_smul, HSTorus.val_smul, hsTorusTau_boost]

end Tau

/-! ## 4. The hyperbolic regions: `Ψ = (F, τ)` on `ℍ²±` -/

section Hyp

/-- The time coordinate `±1` of the sheet `ℍ²±` (`b = true`: `ℍ²₊`). -/
def hsTorusSgn (b : Bool) : ℝ := if b then 1 else -1

theorem hsTorusSgn_sq (b : Bool) : hsTorusSgn b ^ 2 = 1 := by
  cases b <;> norm_num [hsTorusSgn]

theorem abs_hsTorusSgn (b : Bool) : |hsTorusSgn b| = 1 := by
  cases b <;> norm_num [hsTorusSgn]

/-- **Klein coordinates of `ℍ²±`**: `x₀ = ±1`, `x₁² + x₂² < 1`. -/
theorem coords_of_mem_hypPiece {b : Bool} {σ : HS 2} (h : σ ∈ HS.piece 2 (hypPiece b)) :
    (σ : 𝕄).1 = hsTorusSgn b ∧ (σ : 𝕄).2 0 ^ 2 + (σ : 𝕄).2 1 ^ 2 < 1 := by
  have key : ∀ v : 𝕄, ‖v.2‖ < 1 → v.2 0 ^ 2 + v.2 1 ^ 2 < 1 := fun v hv => by
    rw [← norm_sq_snd_two]
    nlinarith [norm_nonneg v.2]
  cases b
  · obtain ⟨h1, h2⟩ := HS.mem_hypMinus_iff.1 h
    exact ⟨h1, key _ h2⟩
  · obtain ⟨h1, h2⟩ := HS.mem_hypPlus_iff.1 h
    exact ⟨h1, key _ h2⟩

theorem mem_hypPiece_of_coords {b : Bool} {σ : HS 2} (h1 : (σ : 𝕄).1 = hsTorusSgn b)
    (h2 : (σ : 𝕄).2 0 ^ 2 + (σ : 𝕄).2 1 ^ 2 < 1) : σ ∈ HS.piece 2 (hypPiece b) := by
  have hn : ‖(σ : 𝕄).2‖ < 1 := by
    have := norm_sq_snd_two (σ : 𝕄)
    nlinarith [norm_nonneg (σ : 𝕄).2]
  cases b
  · exact HS.mem_hypMinus_iff.2 ⟨h1, hn⟩
  · exact HS.mem_hypPlus_iff.2 ⟨h1, hn⟩

/-- The `x₁`-coordinate of the inverse: `r/(√(1 + r²) cosh (f/2))`. -/
def hsHypA (p : ℝ × ℝ) : ℝ := p.2 / (√(1 + p.2 ^ 2) * Real.cosh (p.1 / 2))

theorem hsHyp_sqrt_pos (r : ℝ) : 0 < √(1 + r ^ 2) := Real.sqrt_pos.2 (by positivity)

theorem hsHypA_sq_add (p : ℝ × ℝ) :
    hsHypA p ^ 2 + Real.tanh (p.1 / 2) ^ 2 =
      1 - ((1 + p.2 ^ 2) * Real.cosh (p.1 / 2) ^ 2)⁻¹ := by
  have hk := Real.cosh_pos (p.1 / 2)
  have hc := hsTorus_cosh_sq_mul (p.1 / 2)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + p.2 ^ 2 by positivity)
  have hy : Real.tanh (p.1 / 2) ^ 2 = 1 - (Real.cosh (p.1 / 2) ^ 2)⁻¹ := by
    field_simp; linarith
  rw [hsHypA, div_pow, mul_pow, hsq, hy]
  field_simp
  ring

/-- **The inverse of `Ψ` on `ℍ²±`**, in Klein coordinates:
`(±1, r/(√(1 + r²) cosh (f/2)), ± tanh (f/2))`, the normalisation of
`(±√(1 + r²) cosh (f/2), r, ±√(1 + r²) sinh (f/2))` (`x₀ ± x₂ = √(1 + r²) e^{±f/2}`, `x₁ = r`). -/
def hsHypVec (b : Bool) (p : ℝ × ℝ) : 𝕄 :=
  mink3 (hsTorusSgn b) (hsHypA p) (hsTorusSgn b * Real.tanh (p.1 / 2))

theorem hsHypVec_sq (b : Bool) (p : ℝ × ℝ) :
    (hsHypVec b p).2 0 ^ 2 + (hsHypVec b p).2 1 ^ 2 =
      1 - ((1 + p.2 ^ 2) * Real.cosh (p.1 / 2) ^ 2)⁻¹ := by
  rw [hsHypVec, mink3_snd_zero, mink3_snd_one, mul_pow, hsTorusSgn_sq, one_mul, hsHypA_sq_add]

theorem hsHypVec_sq_lt (b : Bool) (p : ℝ × ℝ) :
    (hsHypVec b p).2 0 ^ 2 + (hsHypVec b p).2 1 ^ 2 < 1 := by
  rw [hsHypVec_sq]
  have hk := Real.cosh_pos (p.1 / 2)
  have : 0 < ((1 + p.2 ^ 2) * Real.cosh (p.1 / 2) ^ 2)⁻¹ := by positivity
  linarith

theorem norm_hsHypVec (b : Bool) (p : ℝ × ℝ) : ‖hsHypVec b p‖ = 1 := by
  have h2 : ‖(hsHypVec b p).2‖ < 1 := by
    have := norm_sq_snd_two (hsHypVec b p)
    have := hsHypVec_sq_lt b p
    nlinarith [norm_nonneg (hsHypVec b p).2]
  rw [Prod.norm_def, Real.norm_eq_abs, hsHypVec, mink3_fst, abs_hsTorusSgn]
  exact max_eq_left (by rw [← hsHypVec]; exact h2.le)

/-- The point of `ℍ²±` of coordinates `(f, r)`. -/
def hsHypPt (b : Bool) (p : ℝ × ℝ) : HS 2 :=
  ⟨hsHypVec b p, mem_sphere_zero_iff_norm.2 (norm_hsHypVec b p)⟩

@[simp] theorem coe_hsHypPt (b : Bool) (p : ℝ × ℝ) : ((hsHypPt b p : HS 2) : 𝕄) = hsHypVec b p :=
  rfl

theorem hsHypPt_mem (b : Bool) (p : ℝ × ℝ) : hsHypPt b p ∈ HS.piece 2 (hypPiece b) :=
  mem_hypPiece_of_coords (by simp [hsHypVec]) (hsHypVec_sq_lt b p)

theorem continuous_hsHypPt (b : Bool) : Continuous (hsHypPt b) := by
  refine Continuous.subtype_mk ?_ _
  have hA : Continuous hsHypA := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun p =>
      (mul_pos (hsHyp_sqrt_pos p.2) (Real.cosh_pos _)).ne'
  have hT : Continuous fun p : ℝ × ℝ => Real.tanh (p.1 / 2) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact Continuous.div (by fun_prop) (by fun_prop) fun p => (Real.cosh_pos _).ne'
  exact continuous_mink3 continuous_const hA (continuous_const.mul hT)

/-- `(ε + x₂)/(ε − x₂) = (1 + ε x₂)/(1 − ε x₂)`, `ε² = 1`. -/
theorem hsTorus_sgn_ratio (b : Bool) (x : ℝ) :
    (hsTorusSgn b + x) / (hsTorusSgn b - x) = (1 + hsTorusSgn b * x) / (1 - hsTorusSgn b * x) := by
  cases b
  · change (-1 + x) / (-1 - x) = (1 + -1 * x) / (1 - -1 * x)
    rw [show (-1 + x) = -(1 + -1 * x) by ring, show (-1 - x) = -(1 - -1 * x) by ring,
      neg_div_neg_eq]
  · change (1 + x) / (1 - x) = (1 + 1 * x) / (1 - 1 * x)
    rw [one_mul]

/-- **`F` on `ℍ²±` in Klein coordinates**: `F = log ((1 + ε x₂)/(1 − ε x₂))`. -/
theorem hsTorusF_of_mem_hypPiece {b : Bool} {σ : HS 2} (h : σ ∈ HS.piece 2 (hypPiece b)) :
    hsTorusF σ = Real.log ((1 + hsTorusSgn b * (σ : 𝕄).2 1) / (1 - hsTorusSgn b * (σ : 𝕄).2 1)) := by
  rw [hsTorusF_of_minkQ_neg (minkQ_lt_zero_of_mem_hypPiece h), dsMisnerV, hsTorusW,
    (coords_of_mem_hypPiece h).1, hsTorus_sgn_ratio]

/-- **`τ` on `ℍ²±` in Klein coordinates**: `τ = x₁/√(1 − x₁² − x₂²)`. -/
theorem hsTorusTau_of_mem_hypPiece {b : Bool} {σ : HS 2} (h : σ ∈ HS.piece 2 (hypPiece b)) :
    hsTorusTau σ = (σ : 𝕄).2 0 / √(1 - (σ : 𝕄).2 0 ^ 2 - (σ : 𝕄).2 1 ^ 2) := by
  obtain ⟨h1, h2⟩ := coords_of_mem_hypPiece h
  rw [hsTorusTau, minkQ_coords, h1, hsTorusSgn_sq, abs_of_neg (by linarith)]
  congr 2
  ring

theorem hsTorusF_hsHypPt (b : Bool) (p : ℝ × ℝ) : hsTorusF (hsHypPt b p) = p.1 := by
  rw [hsTorusF_of_mem_hypPiece (hsHypPt_mem b p), coe_hsHypPt, hsHypVec, mink3_snd_one,
    ← mul_assoc, ← sq, hsTorusSgn_sq, one_mul, hsTorus_tanh_ratio,
    show 2 * (p.1 / 2) = p.1 by ring, Real.log_exp]

theorem hsTorusTau_hsHypPt (b : Bool) (p : ℝ × ℝ) : hsTorusTau (hsHypPt b p) = p.2 := by
  have hk := Real.cosh_pos (p.1 / 2)
  have hs := hsHyp_sqrt_pos p.2
  have hsq := hsHypVec_sq b p
  rw [hsTorusTau_of_mem_hypPiece (hsHypPt_mem b p), coe_hsHypPt,
    show 1 - (hsHypVec b p).2 0 ^ 2 - (hsHypVec b p).2 1 ^ 2 =
      (√(1 + p.2 ^ 2) * Real.cosh (p.1 / 2))⁻¹ ^ 2 by
      rw [inv_pow, mul_pow, Real.sq_sqrt (by positivity)]; linarith,
    Real.sqrt_sq (by positivity), hsHypVec, mink3_snd_zero, hsHypA, div_inv_eq_mul,
    div_mul_cancel₀ _ (mul_pos hs hk).ne']

theorem hsHypPt_hsTorusF {b : Bool} {σ : HS 2} (h : σ ∈ HS.piece 2 (hypPiece b)) :
    hsHypPt b (hsTorusF σ, hsTorusTau σ) = σ := by
  obtain ⟨h1, h2⟩ := coords_of_mem_hypPiece h
  set x₁ := (σ : 𝕄).2 0
  set x₂ := (σ : 𝕄).2 1
  set ε := hsTorusSgn b
  have hε := hsTorusSgn_sq b
  have hu : |ε * x₂| < 1 := by
    rw [abs_mul, abs_hsTorusSgn, one_mul, ← sq_lt_one_iff_abs_lt_one]; nlinarith [sq_nonneg x₁]
  have hD : 0 < 1 - x₁ ^ 2 - x₂ ^ 2 := by linarith
  have hsD := Real.sqrt_pos.2 hD
  have hT : Real.tanh (hsTorusF σ / 2) = ε * x₂ := by
    rw [hsTorusF_of_mem_hypPiece h]; exact hsTorus_tanh_log hu
  have hk := Real.cosh_pos (hsTorusF σ / 2)
  have hc := hsTorus_cosh_sq_mul (hsTorusF σ / 2)
  rw [hT, mul_pow, hε, one_mul] at hc
  have hP : √(1 + hsTorusTau σ ^ 2) * Real.cosh (hsTorusF σ / 2) = (√(1 - x₁ ^ 2 - x₂ ^ 2))⁻¹ := by
    rw [show √(1 + hsTorusTau σ ^ 2) * Real.cosh (hsTorusF σ / 2) =
        √((1 + hsTorusTau σ ^ 2) * Real.cosh (hsTorusF σ / 2) ^ 2) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hk.le], ← Real.sqrt_inv]
    congr 1
    rw [hsTorusTau_of_mem_hypPiece h, div_pow, Real.sq_sqrt hD.le]
    have hx2 : 1 - x₂ ^ 2 ≠ 0 := by nlinarith [sq_nonneg x₁]
    have hk2 : Real.cosh (hsTorusF σ / 2) ^ 2 = (1 - x₂ ^ 2)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left hc
    rw [hk2]
    field_simp
    ring
  refine Subtype.ext (mink3_ext ?_ ?_ ?_)
  · rw [coe_hsHypPt, hsHypVec, mink3_fst, h1]
  · rw [coe_hsHypPt, hsHypVec, mink3_snd_zero, hsHypA, hP, hsTorusTau_of_mem_hypPiece h,
      div_inv_eq_mul, div_mul_cancel₀ _ hsD.ne']
  · rw [coe_hsHypPt, hsHypVec, mink3_snd_one, hT, ← mul_assoc, ← sq, hε, one_mul]

variable (ζ : ℝ)

/-- **The hyperbolic part `ℍ²± ∩ Ω` of `Ω`** (all of `ℍ²±`). -/
def hsTorusHyp (b : Bool) : Set (HSTorus ζ) := {σ | σ.val ∈ HS.piece 2 (hypPiece b)}

theorem isOpen_hsTorusHyp (b : Bool) : IsOpen (hsTorusHyp ζ b) := by
  refine HSTorus.continuous_val.isOpen_preimage _ ?_
  cases b
  · exact HS.isOpen_hypMinus
  · exact HS.isOpen_hypPlus

theorem smul_mem_hsTorusHyp {b : Bool} (n : Multiplicative ℤ) (σ : HSTorus ζ)
    (h : σ ∈ hsTorusHyp ζ b) : n • σ ∈ hsTorusHyp ζ b := by
  change (n • σ).val ∈ HS.piece 2 (hypPiece b)
  rw [HSTorus.val_smul]
  exact (HS.smul_mem_piece_iff _).2 h

/-- **(2) `ℍ²± ∩ Ω ≃ₜ ℝ²`** by `Ψ = (F, τ)`, with inverse `GX.hsHypPt`. -/
def hsTorusHypHomeo (b : Bool) : hsTorusHyp ζ b ≃ₜ ℝ × ℝ where
  toFun x := (HSTorus.logF (x : HSTorus ζ), hsTorusTau (x : HSTorus ζ).val)
  invFun p := ⟨HSTorus.mk ζ (hsHypPt b p)
    (mem_hsTorusOmega_of_minkQ_neg (minkQ_lt_zero_of_mem_hypPiece (hsHypPt_mem b p))),
    hsHypPt_mem b p⟩
  left_inv x := Subtype.ext (HSTorus.ext (hsHypPt_hsTorusF x.2))
  right_inv p := Prod.ext (hsTorusF_hsHypPt b p) (hsTorusTau_hsHypPt b p)
  continuous_toFun := by
    refine (HSTorus.continuous_logF.comp continuous_subtype_val).prodMk ?_
    exact continuousOn_hsTorusTau.comp_continuous
      (HSTorus.continuous_val.comp continuous_subtype_val)
      fun x => (minkQ_lt_zero_of_mem_hypPiece x.2).ne
  continuous_invFun := by
    exact (((continuous_hsHypPt b).subtype_mk _).subtype_mk _)

end Hyp

/-! ## 5. The de Sitter regions: `Ψ = (F, τ)` on `W_I`, `W_J` -/

section DS

/-- The leaf coordinate `w = ε cosh (f/2) (r + tanh (f/2))`, `w = t/√(1 − t²)` along the leaf. -/
def hsDSW (b : Bool) (p : ℝ × ℝ) : ℝ :=
  hsTorusSgn b * Real.cosh (p.1 / 2) * (p.2 + Real.tanh (p.1 / 2))

/-- The height `t = w/√(1 + w²) ∈ (−1, 1)`. -/
def hsDST (b : Bool) (p : ℝ × ℝ) : ℝ := hsDSW b p / √(1 + hsDSW b p ^ 2)

/-- The end `u = (1, ε/cosh (f/2), tanh (f/2)) ∈ ∂ℍ²₊` of the `1`-leaf. -/
def hsDSU (b : Bool) (p : ℝ × ℝ) : 𝕄 :=
  mink3 1 (hsTorusSgn b / Real.cosh (p.1 / 2)) (Real.tanh (p.1 / 2))

theorem hsDSU_sq (b : Bool) (p : ℝ × ℝ) : (hsDSU b p).2 0 ^ 2 + (hsDSU b p).2 1 ^ 2 = 1 := by
  have hk := Real.cosh_pos (p.1 / 2)
  have hc := hsTorus_cosh_sq_mul (p.1 / 2)
  rw [hsDSU, mink3_snd_zero, mink3_snd_one, div_pow, hsTorusSgn_sq]
  field_simp
  linarith

theorem hsDST_sq_lt (b : Bool) (p : ℝ × ℝ) : hsDST b p ^ 2 < 1 := hsTorus_sq_lt_one _

theorem hsDST_mem (b : Bool) (p : ℝ × ℝ) : hsDST b p ∈ Icc (-1 : ℝ) 1 := by
  have := hsDST_sq_lt b p
  exact ⟨by nlinarith, by nlinarith⟩

/-- **The inverse of `Ψ` on `W_I` (`b = true`), `W_J` (`b = false`)**: the point at height
`t = w/√(1 + w²)` of the `1`-leaf ending at `(1, ε/cosh (f/2), tanh (f/2))`. -/
def hsDSPt (b : Bool) (p : ℝ × ℝ) : HS 2 :=
  ⟨leafPt 1 (hsDSU b p) (hsDST b p),
    mem_sphere_zero_iff_norm.2 (norm_leafPt (one_pow 2) (hsDSU_sq b p) (hsDST_mem b p))⟩

@[simp] theorem coe_hsDSPt (b : Bool) (p : ℝ × ℝ) :
    ((hsDSPt b p : HS 2) : 𝕄) = leafPt 1 (hsDSU b p) (hsDST b p) := rfl

theorem minkQ_hsDSPt (b : Bool) (p : ℝ × ℝ) :
    Causal.Flat.minkQ ((hsDSPt b p : HS 2) : 𝕄) = 1 - hsDST b p ^ 2 :=
  minkQ_leafPt (one_pow 2) (hsDSU_sq b p) (hsDST_sq_lt b p).le

theorem hsDSPt_mem_deSitter (b : Bool) (p : ℝ × ℝ) : hsDSPt b p ∈ HS.piece 2 .deSitter := by
  show 0 < Causal.Flat.minkQ ((hsDSPt b p : HS 2) : 𝕄)
  rw [minkQ_hsDSPt]
  linarith [hsDST_sq_lt b p]

theorem nullDir_hsDSPt (b : Bool) (p : ℝ × ℝ) :
    nullDir 1 ((hsDSPt b p : HS 2) : 𝕄) = hsDSU b p := by
  rw [coe_hsDSPt, nullDir_leafPt (one_pow 2) _ (hsDST_sq_lt b p).le]
  exact (eq_mink3 (hsDSU b p)).symm

theorem hsTorusX_hsDSPt (b : Bool) (p : ℝ × ℝ) :
    hsTorusX (hsDSPt b p) = hsTorusSgn b / Real.cosh (p.1 / 2) := by
  rw [hsTorusX, nullDir_hsDSPt, hsDSU, mink3_snd_zero]

theorem hsTorusY_hsDSPt (b : Bool) (p : ℝ × ℝ) :
    hsTorusY (hsDSPt b p) = Real.tanh (p.1 / 2) := by
  rw [hsTorusY, nullDir_hsDSPt, hsDSU, mink3_snd_one]

theorem sgn_mul_hsTorusX_hsDSPt (b : Bool) (p : ℝ × ℝ) :
    0 < hsTorusSgn b * hsTorusX (hsDSPt b p) := by
  rw [hsTorusX_hsDSPt, ← mul_div_assoc, ← sq, hsTorusSgn_sq]
  exact one_div_pos.2 (Real.cosh_pos _)

theorem hsDSPt_mem_omega (b : Bool) (p : ℝ × ℝ) : hsDSPt b p ∈ hsTorusOmega :=
  mem_hsTorusOmega_of_mem_deSitter (hsDSPt_mem_deSitter b p)
    (fun h => by have := sgn_mul_hsTorusX_hsDSPt b p; rw [h, mul_zero] at this; exact this.false)

theorem continuous_hsDSPt (b : Bool) : Continuous (hsDSPt b) := by
  have hT : Continuous fun p : ℝ × ℝ => Real.tanh (p.1 / 2) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact Continuous.div (by fun_prop) (by fun_prop) fun p => (Real.cosh_pos _).ne'
  have hU : Continuous (hsDSU b) := continuous_mink3 continuous_const
    (Continuous.div continuous_const (by fun_prop) fun p => (Real.cosh_pos _).ne') hT
  have hW : Continuous (hsDSW b) := by
    unfold hsDSW
    exact (continuous_const.mul (by fun_prop)).mul (continuous_snd.add hT)
  have hS : Continuous (hsDST b) := by
    unfold hsDST
    exact hW.div (by fun_prop) fun p => (hsHyp_sqrt_pos _).ne'
  exact ((continuous_leafPt 1).comp (hU.prodMk hS)).subtype_mk _

theorem hsTorusF_hsDSPt (b : Bool) (p : ℝ × ℝ) : hsTorusF (hsDSPt b p) = p.1 := by
  rw [hsTorusF_of_mem_closedDS (mem_closedDS_of_mem_deSitter (hsDSPt_mem_deSitter b p))
    (hsDSPt_mem_omega b p), hsTorusY_hsDSPt, hsTorus_tanh_ratio,
    show 2 * (p.1 / 2) = p.1 by ring, Real.log_exp]

theorem hsTorusTau_hsDSPt (b : Bool) (p : ℝ × ℝ) : hsTorusTau (hsDSPt b p) = p.2 := by
  have hk := Real.cosh_pos (p.1 / 2)
  have hε := hsTorusSgn_sq b
  have hs : 0 < √(1 - hsDST b p ^ 2) := Real.sqrt_pos.2 (by linarith [hsDST_sq_lt b p])
  have hw : hsDST b p / √(1 - hsDST b p ^ 2) = hsDSW b p := hsTorus_div_sqrt_one_sub _
  rw [hsTorusTau, minkQ_hsDSPt, abs_of_pos (by linarith [hsDST_sq_lt b p]), coe_hsDSPt, leafPt,
    mink3_snd_zero, hsDSU, mink3_snd_zero, mink3_snd_one, one_mul,
    show (hsDST b p * (hsTorusSgn b / Real.cosh (p.1 / 2)) -
        √(1 - hsDST b p ^ 2) * Real.tanh (p.1 / 2)) / √(1 - hsDST b p ^ 2) =
      hsTorusSgn b / Real.cosh (p.1 / 2) * (hsDST b p / √(1 - hsDST b p ^ 2)) -
        Real.tanh (p.1 / 2) by field_simp, hw, hsDSW,
    show hsTorusSgn b / Real.cosh (p.1 / 2) *
        (hsTorusSgn b * Real.cosh (p.1 / 2) * (p.2 + Real.tanh (p.1 / 2))) =
      hsTorusSgn b ^ 2 * (p.2 + Real.tanh (p.1 / 2)) by field_simp, hε]
  ring

theorem hsDSPt_hsTorusF {b : Bool} {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter)
    (hX : 0 < hsTorusSgn b * hsTorusX σ) : hsDSPt b (hsTorusF σ, hsTorusTau σ) = σ := by
  have hε := hsTorusSgn_sq b
  have hcl := mem_closedDS_of_mem_deSitter hσ
  have hXY := hsTorusX_sq_add_Y_sq hcl
  have hX0 : hsTorusX σ ≠ 0 := fun h => by rw [h, mul_zero] at hX; exact hX.false
  have hΩ : σ ∈ hsTorusOmega := mem_hsTorusOmega_of_mem_deSitter hσ hX0
  have hY : |hsTorusY σ| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    have : 0 < hsTorusX σ ^ 2 := by positivity
    linarith
  have hT : Real.tanh (hsTorusF σ / 2) = hsTorusY σ := by
    rw [hsTorusF_of_mem_closedDS hcl hΩ]; exact hsTorus_tanh_log hY
  have hk := Real.cosh_pos (hsTorusF σ / 2)
  have hc := hsTorus_cosh_sq_mul (hsTorusF σ / 2)
  rw [hT, show 1 - hsTorusY σ ^ 2 = hsTorusX σ ^ 2 by linarith] at hc
  -- `ε cosh (F/2) X = 1`
  have hkX : hsTorusSgn b * Real.cosh (hsTorusF σ / 2) * hsTorusX σ = 1 := by
    have h1 : (hsTorusSgn b * Real.cosh (hsTorusF σ / 2) * hsTorusX σ) ^ 2 = 1 := by
      rw [mul_pow, mul_pow, hε, one_mul, hc]
    have h2 : 0 < hsTorusSgn b * Real.cosh (hsTorusF σ / 2) * hsTorusX σ := by
      rw [mul_comm (hsTorusSgn b), mul_assoc]; exact mul_pos hk hX
    nlinarith
  have hUX : hsTorusSgn b / Real.cosh (hsTorusF σ / 2) = hsTorusX σ := by
    field_simp
    nlinarith [hkX]
  -- the leaf through `σ`
  set t₀ := (σ : 𝕄).1
  have ht₀ : t₀ ^ 2 < 1 := by
    have := (HS.mem_deSitter_iff.1 hσ).1
    nlinarith [abs_lt.1 this]
  have hs₀ : 0 < √(1 - t₀ ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hN : nullDir 1 (σ : 𝕄) = mink3 1 (hsTorusX σ) (hsTorusY σ) := by
    rw [eq_mink3 (nullDir 1 (σ : 𝕄)), nullDir_fst]; rfl
  have hL : (σ : 𝕄) = leafPt 1 (mink3 1 (hsTorusX σ) (hsTorusY σ)) t₀ := by
    rw [← hN]; exact (leafPt_nullDir (one_pow 2) ht₀.le).symm
  have hQ : Causal.Flat.minkQ (σ : 𝕄) = 1 - t₀ ^ 2 := by
    rw [hL]
    exact minkQ_leafPt (one_pow 2) (by simp only [mink3_snd_zero, mink3_snd_one]; exact hXY)
      ht₀.le
  have hτ : hsTorusTau σ = t₀ / √(1 - t₀ ^ 2) * hsTorusX σ - hsTorusY σ := by
    rw [hsTorusTau, hQ, abs_of_pos (by linarith)]
    conv_lhs => rw [hL]
    rw [leafPt, mink3_snd_zero, mink3_snd_zero, mink3_snd_one]
    field_simp
  have hW : hsDSW b (hsTorusF σ, hsTorusTau σ) = t₀ / √(1 - t₀ ^ 2) := by
    rw [hsDSW, hT, hτ]
    simp only
    linear_combination (t₀ / √(1 - t₀ ^ 2)) * hkX
  have hTt : hsDST b (hsTorusF σ, hsTorusTau σ) = t₀ := by
    rw [hsDST, hW]; exact hsTorus_div_sqrt_one_add ht₀
  refine Subtype.ext ?_
  rw [coe_hsDSPt, hTt, hsDSU, hL]
  simp only
  rw [hUX, hT]

variable (ζ : ℝ)

/-- **`W_I` (`b = true`) and `W_J` (`b = false`)**: `{σ ∈ dS² ∩ Ω : ε X(σ) > 0}`. -/
def hsTorusDS (b : Bool) : Set (HSTorus ζ) :=
  {σ | σ.val ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusSgn b * hsTorusX σ.val}

theorem hsTorusDS_true : hsTorusDS ζ true = hsTorusWI ζ := by
  ext σ
  simp only [hsTorusDS, hsTorusWI, mem_setOf_eq, hsTorusSgn, if_true, one_mul]

theorem hsTorusDS_false : hsTorusDS ζ false = hsTorusWJ ζ := by
  ext σ
  simp only [hsTorusDS, hsTorusWJ, mem_setOf_eq, hsTorusSgn]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa using h2⟩

theorem isOpen_hsTorusDS (b : Bool) : IsOpen (hsTorusDS ζ b) :=
  HSTorus.continuous_val.isOpen_preimage _
    (HS.isOpen_deSitter.inter (isOpen_lt continuous_const
      (continuous_const.mul continuous_hsTorusX)))

theorem smul_mem_hsTorusDS {b : Bool} (n : Multiplicative ℤ) (σ : HSTorus ζ)
    (h : σ ∈ hsTorusDS ζ b) : n • σ ∈ hsTorusDS ζ b := by
  obtain ⟨c, hc, hX⟩ := hsTorusX_boost (n.toAdd * ζ) (mem_closedDS_of_mem_deSitter h.1)
  refine ⟨(HS.smul_mem_piece_iff _).2 h.1, ?_⟩
  rw [HSTorus.val_smul, hX, mul_left_comm]
  exact mul_pos hc h.2

/-- **(3) `W_I`, `W_J` `≃ₜ ℝ²`** by `Ψ = (F, τ)`, with inverse `GX.hsDSPt`. -/
def hsTorusDSHomeo (b : Bool) : hsTorusDS ζ b ≃ₜ ℝ × ℝ where
  toFun x := (HSTorus.logF (x : HSTorus ζ), hsTorusTau (x : HSTorus ζ).val)
  invFun p := ⟨HSTorus.mk ζ (hsDSPt b p) (hsDSPt_mem_omega b p),
    hsDSPt_mem_deSitter b p, sgn_mul_hsTorusX_hsDSPt b p⟩
  left_inv x := Subtype.ext (HSTorus.ext (hsDSPt_hsTorusF x.2.1 x.2.2))
  right_inv p := Prod.ext (hsTorusF_hsDSPt b p) (hsTorusTau_hsDSPt b p)
  continuous_toFun := by
    refine (HSTorus.continuous_logF.comp continuous_subtype_val).prodMk ?_
    exact continuousOn_hsTorusTau.comp_continuous
      (HSTorus.continuous_val.comp continuous_subtype_val)
      fun x => (show (0 : ℝ) < Causal.Flat.minkQ (((x : HSTorus ζ).val : HS 2) : 𝕄) from x.2.1).ne'
  continuous_invFun :=
    (((continuous_hsDSPt b).subtype_mk _).subtype_mk _)

end DS

/-! ## 6. The four regions of the torus are annuli -/

section Assembly

variable {ζ : ℝ}

theorem hsTorusHypHomeo_smul (b : Bool) (n : Multiplicative ℤ) (x : hsTorusHyp ζ b) :
    hsTorusHypHomeo ζ b ⟨n • (x : HSTorus ζ), smul_mem_hsTorusHyp ζ n x x.2⟩ =
      ((hsTorusHypHomeo ζ b x).1 + n.toAdd * (2 * ζ), (hsTorusHypHomeo ζ b x).2) :=
  hsTorusFTau_smul n (x : HSTorus ζ)

theorem hsTorusDSHomeo_smul (b : Bool) (n : Multiplicative ℤ) (x : hsTorusDS ζ b) :
    hsTorusDSHomeo ζ b ⟨n • (x : HSTorus ζ), smul_mem_hsTorusDS ζ n x x.2⟩ =
      ((hsTorusDSHomeo ζ b x).1 + n.toAdd * (2 * ζ), (hsTorusDSHomeo ζ b x).2) :=
  hsTorusFTau_smul n (x : HSTorus ζ)

theorem two_mul_ne_zero_of_pos (hζ : 0 < ζ) : 2 * ζ ≠ 0 := by positivity

/-- **The hyperbolic region `ℍ²±(T) ≃ₜ Circle × ℝ`**, `[σ] ↦ (e^{2πi F(σ)/(2ζ)}, τ(σ))`. -/
def hsTorusHypAnnulus (hζ : 0 < ζ) (b : Bool) :
    (hsTorusQuotient hζ).hypPart b ≃ₜ Circle × ℝ :=
  (Homeomorph.setCongr (hsTorusQuotient_hypPart hζ b)).trans
    (orbitCircleHomeo (smul_mem_hsTorusHyp ζ) (hsTorusHypHomeo ζ b) (isOpen_hsTorusHyp ζ b)
      (hsTorusHypHomeo_smul b) (two_mul_ne_zero_of_pos hζ))

/-- **The de Sitter region `W/ℤ ≃ₜ Circle × ℝ`** (`b = true`: `D_I`; `b = false`: `D_J`),
`[σ] ↦ (e^{2πi F(σ)/(2ζ)}, τ(σ))`. -/
def hsTorusDSAnnulus (hζ : 0 < ζ) (b : Bool) :
    orbitMk (Multiplicative ℤ) '' hsTorusDS ζ b ≃ₜ Circle × ℝ :=
  orbitCircleHomeo (smul_mem_hsTorusDS ζ) (hsTorusDSHomeo ζ b) (isOpen_hsTorusDS ζ b)
    (hsTorusDSHomeo_smul b) (two_mul_ne_zero_of_pos hζ)

/-- **`D_I ≃ₜ Circle × ℝ`.** -/
def hsTorusDIAnnulus (hζ : 0 < ζ) :
    orbitMk (Multiplicative ℤ) '' hsTorusWI ζ ≃ₜ Circle × ℝ :=
  (Homeomorph.setCongr (congrArg (orbitMk (Multiplicative ℤ) '' ·) (hsTorusDS_true ζ))).symm.trans
    (hsTorusDSAnnulus hζ true)

/-- **`D_J ≃ₜ Circle × ℝ`.** -/
def hsTorusDJAnnulus (hζ : 0 < ζ) :
    orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ ≃ₜ Circle × ℝ :=
  (Homeomorph.setCongr (congrArg (orbitMk (Multiplicative ℤ) '' ·) (hsTorusDS_false ζ))).symm.trans
    (hsTorusDSAnnulus hζ false)

theorem hsTorusHypAnnulus_mk (hζ : 0 < ζ) (b : Bool) (σ : HSTorus ζ) (hσ : σ ∈ hsTorusHyp ζ b)
    (h : orbitMk (Multiplicative ℤ) σ ∈ (hsTorusQuotient hζ).hypPart b) :
    hsTorusHypAnnulus hζ b ⟨orbitMk (Multiplicative ℤ) σ, h⟩ =
      (Circle.exp (2 * Real.pi / (2 * ζ) * hsTorusF σ.val), hsTorusTau σ.val) :=
  orbitCircleHomeo_mk (smul_mem_hsTorusHyp ζ) (hsTorusHypHomeo ζ b) (isOpen_hsTorusHyp ζ b)
    (hsTorusHypHomeo_smul b) (two_mul_ne_zero_of_pos hζ) ⟨σ, hσ⟩

theorem hsTorusDIAnnulus_mk (hζ : 0 < ζ) (σ : HSTorus ζ) (hσ : σ ∈ hsTorusWI ζ) :
    hsTorusDIAnnulus hζ ⟨orbitMk (Multiplicative ℤ) σ, σ, hσ, rfl⟩ =
      (Circle.exp (2 * Real.pi / (2 * ζ) * hsTorusF σ.val), hsTorusTau σ.val) :=
  orbitCircleHomeo_mk (smul_mem_hsTorusDS ζ) (hsTorusDSHomeo ζ true) (isOpen_hsTorusDS ζ true)
    (hsTorusDSHomeo_smul true) (two_mul_ne_zero_of_pos hζ)
    ⟨σ, by rw [hsTorusDS_true]; exact hσ⟩

theorem hsTorusDJAnnulus_mk (hζ : 0 < ζ) (σ : HSTorus ζ) (hσ : σ ∈ hsTorusWJ ζ) :
    hsTorusDJAnnulus hζ ⟨orbitMk (Multiplicative ℤ) σ, σ, hσ, rfl⟩ =
      (Circle.exp (2 * Real.pi / (2 * ζ) * hsTorusF σ.val), hsTorusTau σ.val) :=
  orbitCircleHomeo_mk (smul_mem_hsTorusDS ζ) (hsTorusDSHomeo ζ false) (isOpen_hsTorusDS ζ false)
    (hsTorusDSHomeo_smul false) (two_mul_ne_zero_of_pos hζ)
    ⟨σ, by rw [hsTorusDS_false]; exact hσ⟩

/-- **(4) The four regions of the regular HS-torus are annuli** (DEC-293: homeomorphic to
`Circle × ℝ`), at every `ζ > 0`: the hyperbolic region of each sign, and each of the two de Sitter
regions. -/
theorem hsTorusQuotient_regions_annuli (hζ : 0 < ζ) :
    (∀ (b : Bool), ∀ U ∈ (hsTorusQuotient hζ).hypRegions b, Nonempty (U ≃ₜ Circle × ℝ)) ∧
      ∀ U ∈ (hsTorusQuotient hζ).dsRegions, Nonempty (U ≃ₜ Circle × ℝ) := by
  refine ⟨fun b U hU => ?_, fun U hU => ?_⟩
  · rw [(hsTorusQuotient_hypRegions hζ b).1, mem_singleton_iff] at hU
    subst hU
    exact ⟨hsTorusHypAnnulus hζ b⟩
  · rw [(hsTorusQuotient_dsRegions hζ).1, mem_insert_iff, mem_singleton_iff] at hU
    rcases hU with rfl | rfl
    · exact ⟨hsTorusDIAnnulus hζ⟩
    · exact ⟨hsTorusDJAnnulus hζ⟩

end Assembly

/-! ## 7. `Ψ` in the leaf parametrisation `hsTorusPhi`; `τ` along a `1`-leaf -/

section Phi

theorem hsTorusPhi_coe {θ t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ((hsTorusPhi (θ, t) : HS 2) : 𝕄) = leafPt 1 (mink3 1 (Real.cos θ) (Real.sin θ)) t := by
  show leafPt 1 _ (projIcc (-1) 1 _ t : ℝ) = _
  rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]

/-- **`F` along the leaf parametrisation**: `F (hsTorusPhi (θ, t)) = log ((1 + sin θ)/(1 − sin θ))`
(`cos θ ≠ 0`, i.e. off the two removed leaves). -/
theorem hsTorusF_hsTorusPhi {θ t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (hc : Real.cos θ ≠ 0) :
    hsTorusF (hsTorusPhi (θ, t)) = Real.log ((1 + Real.sin θ) / (1 - Real.sin θ)) := by
  obtain ⟨hm, hX⟩ := hsTorusPhi_mem (θ := θ) ht
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hY : hsTorusY (hsTorusPhi (θ, t)) = Real.sin θ := by
    rw [hsTorusY, hsTorusPhi_coe ht, nullDir_leafPt (one_pow 2) _ ht2]
    simp
  rw [hsTorusF_of_mem_closedDS (mem_closedDS_of_mem_deSitter hm)
    (mem_hsTorusOmega_of_mem_deSitter hm (by rw [hX]; exact hc)), hY]

/-- **`τ` along the leaf parametrisation**: `τ (hsTorusPhi (θ, t)) = cos θ · t/√(1 − t²) − sin θ`
(N55 § 2: `X t/√(1 − t²) − Y` along the `1`-leaf over `(1, X, Y)`). -/
theorem hsTorusTau_hsTorusPhi {θ t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    hsTorusTau (hsTorusPhi (θ, t)) = Real.cos θ * (t / √(1 - t ^ 2)) - Real.sin θ := by
  have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have hs : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hu : (mink3 1 (Real.cos θ) (Real.sin θ)).2 0 ^ 2 +
      (mink3 1 (Real.cos θ) (Real.sin θ)).2 1 ^ 2 = 1 := by
    simp only [mink3_snd_zero, mink3_snd_one]; exact Real.cos_sq_add_sin_sq θ
  rw [hsTorusTau, hsTorusPhi_coe ht, minkQ_leafPt (one_pow 2) hu ht2.le,
    abs_of_pos (by linarith), leafPt, mink3_snd_zero, mink3_snd_zero, mink3_snd_one]
  field_simp

/-- `t ↦ t/√(1 − t²)` is strictly increasing on `(−1, 1)`. -/
theorem strictMonoOn_div_sqrt_one_sub :
    StrictMonoOn (fun t : ℝ => t / √(1 - t ^ 2)) (Ioo (-1 : ℝ) 1) := by
  intro t₁ h₁ t₂ h₂ h12
  have hq₁ : 0 < 1 - t₁ ^ 2 := by nlinarith [h₁.1, h₁.2]
  have hq₂ : 0 < 1 - t₂ ^ 2 := by nlinarith [h₂.1, h₂.2]
  have hs₁ := Real.sqrt_pos.2 hq₁
  have hs₂ := Real.sqrt_pos.2 hq₂
  simp only
  rw [div_lt_div_iff₀ hs₁ hs₂]
  rcases le_or_gt 0 t₁ with ht₁ | ht₁
  · have hle : √(1 - t₂ ^ 2) ≤ √(1 - t₁ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left hle ht₁]
  · rcases le_or_gt t₂ 0 with ht₂ | ht₂
    · have hle : √(1 - t₁ ^ 2) ≤ √(1 - t₂ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      nlinarith [mul_le_mul_of_nonpos_left hle ht₂]
    · nlinarith [mul_pos ht₂ hs₁, mul_neg_of_neg_of_pos ht₁ hs₂]

/-- **N55 § 2's monotonicity**: along every `1`-leaf of `W_I ∪ W_J` (`cos θ ≠ 0`), `τ` is strictly
monotone in the height `t ∈ (−1, 1)`: increasing on `W_I` (`cos θ > 0`) ... -/
theorem strictMonoOn_hsTorusTau_hsTorusPhi {θ : ℝ} (hc : 0 < Real.cos θ) :
    StrictMonoOn (fun t => hsTorusTau (hsTorusPhi (θ, t))) (Ioo (-1 : ℝ) 1) := by
  intro t₁ h₁ t₂ h₂ h12
  simp only [hsTorusTau_hsTorusPhi h₁, hsTorusTau_hsTorusPhi h₂]
  have := strictMonoOn_div_sqrt_one_sub h₁ h₂ h12
  simp only at this
  nlinarith

/-- ... and decreasing on `W_J` (`cos θ < 0`). -/
theorem strictAntiOn_hsTorusTau_hsTorusPhi {θ : ℝ} (hc : Real.cos θ < 0) :
    StrictAntiOn (fun t => hsTorusTau (hsTorusPhi (θ, t))) (Ioo (-1 : ℝ) 1) := by
  intro t₁ h₁ t₂ h₂ h12
  simp only [hsTorusTau_hsTorusPhi h₁, hsTorusTau_hsTorusPhi h₂]
  have := strictMonoOn_div_sqrt_one_sub h₁ h₂ h12
  simp only at this
  nlinarith

end Phi

/-! ## 8. The instance `ζ = 1` -/

section Instance

theorem hsTorusF_pole : hsTorusF (HS.pole 2) = 0 := by
  rw [hsTorusF_of_mem_hypPiece (b := true) HS.pole_mem_hypPlus]
  simp [HS.pole]

theorem hsTorusTau_pole : hsTorusTau (HS.pole 2) = 0 := by
  rw [hsTorusTau_of_mem_hypPiece (b := true) HS.pole_mem_hypPlus]
  simp [HS.pole]

theorem hsTorusF_neg_pole : hsTorusF (-HS.pole 2) = 0 := by
  rw [hsTorusF_of_mem_hypPiece (b := false) (HS.neg_mem_hypMinus_iff.2 HS.pole_mem_hypPlus),
    coe_neg_sphere]
  simp [HS.pole]

theorem hsTorusTau_neg_pole : hsTorusTau (-HS.pole 2) = 0 := by
  rw [hsTorusTau_of_mem_hypPiece (b := false) (HS.neg_mem_hypMinus_iff.2 HS.pole_mem_hypPlus),
    coe_neg_sphere]
  simp [HS.pole]

theorem hsTorusTau_dsMisnerLeaf (s : ℝ) : hsTorusTau (dsMisnerLeaf s) = 1 := by
  rw [hsTorusTau_eq_dsHat (dsMisnerLeaf_mem_deSitter s), dsHat_dsMisnerLeaf, mink3_snd_zero]

theorem hsTorusY_dsMisnerLeaf {s : ℝ} (hs : s ^ 2 = 1) : hsTorusY (dsMisnerLeaf s) = 0 := by
  set σ := dsMisnerLeaf s
  have hQ : 0 < Causal.Flat.minkQ (σ : 𝕄) := dsMisnerLeaf_mem_deSitter s
  set c := √(Causal.Flat.minkQ (σ : 𝕄))
  have hc : 0 < c := Real.sqrt_pos.2 hQ
  have hd := dsHat_dsMisnerLeaf s
  rw [dsHat] at hd
  have hσ : (σ : 𝕄) = c • mink3 s 1 s := by rw [← hd, smul_inv_smul₀ hc.ne']
  have hxy := (HS.closedDS_coord (mem_closedDS_of_mem_deSitter (dsMisnerLeaf_mem_deSitter s))).1
  rw [hσ] at hxy
  simp only [Prod.smul_snd, PiLp.smul_apply, mink3_snd_zero, mink3_snd_one, smul_eq_mul] at hxy
  have hc2 : c ^ 2 = 1 / 2 := by nlinarith
  have hsq : √(1 - (c * s) ^ 2) = c := by
    rw [mul_pow, hs, mul_one, show 1 - c ^ 2 = c ^ 2 by linarith, Real.sqrt_sq hc.le]
  simp only [hsTorusY, nullDir, hσ, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, mink3_fst,
    mink3_snd_zero, mink3_snd_one, smul_eq_mul, hsq, mink3_snd_one]
  linear_combination c ^ 2 * hs - hc2 + hc2

theorem hsTorusF_dsMisnerLeaf {s : ℝ} (hs : s ^ 2 = 1) : hsTorusF (dsMisnerLeaf s) = 0 := by
  rw [hsTorusF_of_mem_closedDS (mem_closedDS_of_mem_deSitter (dsMisnerLeaf_mem_deSitter s))
    (dsMisnerLeaf_mem_hsTorusOmega (s := s) (by rintro rfl; norm_num at hs)),
    hsTorusY_dsMisnerLeaf hs]
  simp

/-- **The instance `ζ = 1`**: the four homeomorphisms, each evaluated at the point of its region
given by `GX.hsTorusQuotient_one_instance` — the pole `[(1, 0, 0)]` and its antipode go to
`(1, 0) ∈ Circle × ℝ`, `[(1, 1, 1)] ∈ D_I` and `[(−1, 1, −1)] ∈ D_J` to `(1, 1)`. -/
theorem hsTorusAnnuli_one_instance :
    hsTorusHypAnnulus one_pos true
        ⟨orbitMk (Multiplicative ℤ) (HSTorus.mk 1 (HS.pole 2) pole_mem_hsTorusOmega),
          hsTorusQuotient_one_instance.1⟩ = (1, 0) ∧
      hsTorusHypAnnulus one_pos false
        ⟨orbitMk (Multiplicative ℤ) (HSTorus.mk 1 (-HS.pole 2) neg_pole_mem_hsTorusOmega),
          hsTorusQuotient_one_instance.2.1⟩ = (1, 0) ∧
      hsTorusDIAnnulus one_pos
        ⟨orbitMk (Multiplicative ℤ) (hsTorusLeafPt 1 one_ne_zero),
          hsTorusQuotient_one_instance.2.2.1⟩ = (1, 1) ∧
      hsTorusDJAnnulus one_pos
        ⟨orbitMk (Multiplicative ℤ) (hsTorusLeafPt 1 (neg_ne_zero.2 one_ne_zero)),
          hsTorusQuotient_one_instance.2.2.2.1⟩ = (1, 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsTorusHypAnnulus_mk one_pos true _ HS.pole_mem_hypPlus]
    simp only [HSTorus.val_mk, hsTorusF_pole, hsTorusTau_pole, mul_zero, Circle.exp_zero]
  · rw [hsTorusHypAnnulus_mk one_pos false _ (HS.neg_mem_hypMinus_iff.2 HS.pole_mem_hypPlus)]
    simp only [HSTorus.val_mk, hsTorusF_neg_pole, hsTorusTau_neg_pole, mul_zero, Circle.exp_zero]
  · rw [hsTorusDIAnnulus_mk one_pos _ (hsTorusLeafPt_mem_WI one_pos)]
    simp only [hsTorusLeafPt_val, hsTorusF_dsMisnerLeaf (one_pow 2), hsTorusTau_dsMisnerLeaf,
      mul_zero, Circle.exp_zero]
  · rw [hsTorusDJAnnulus_mk one_pos _ (hsTorusLeafPt_mem_WJ (neg_lt_zero.2 one_pos))]
    simp only [hsTorusLeafPt_val, hsTorusF_dsMisnerLeaf (by norm_num : (-1 : ℝ) ^ 2 = 1),
      hsTorusTau_dsMisnerLeaf, mul_zero, Circle.exp_zero]

end Instance

end GX
