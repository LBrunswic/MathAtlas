import GX.BBS.HSApexDegree

/-!
# BBS § 3.3: the suspension `𝔢(L)` of a `(Γ_p, ℓ(p))`-circle does not depend on the developing data, up to an HS-isomorphism fixing the two apices

Target `T-bbs-susp-independence` (`roadmap/roadmap.toml`; DEC-225 (c), OQ-126 (c)).
`papers/bbs/legacy/labeled/colI_v1.tex`. Imports only the strict `GX.BBS.HSApexDegree`.

* `bbsdef:singular_hs_surface_oriented_surface` — `colI_v1.tex:948` — supporting, unmarked (the
  row is `GX.BBS.HSSuspension`'s; its mark also waits on DEC-225 (d), that `GX.BiSusp` is the
  paper's quotient): this module closes the reading OQ-126 (c), HSSuspension SCOPE (b)/(h).
  `GX.GammaLinkCircle.DevData.exists_isIso`: for any two developing data `Δ, Δ'` of one circle
  `L`, a homeomorphism `F : 𝔢(L) ≃ₜ 𝔢(L)` which maps every segment `𝔢(v)` onto itself, fixes the
  apices `p̄`, `−p̄`, and is an HS-isomorphism `Δ.suspStructure → Δ'.suspStructure`. Hence the
  existential over `Δ` in `GX.IsSingularHSSurface` and in `GX.SingularHSStructure.IsApexLink` is
  a universal one (`GX.isSingularHSSurface_iff_forall_devData`,
  `GX.SingularHSStructure.isApexLink_iff_forall_devData`), and so is everything read off `𝔢(L)`
  through an HS-isomorphism.

> Given a $(\Gamma_p, \ell(p))$-circle $L$, we construct a singular HS-surface $\mathfrak{e}(L)$:
> for every element $v$ in the link of $p$, define $\mathfrak{e}(v)$ as the closed segment
> $[-p, p]$ contained in the projective ray defined by $v$, where $-p$ is the antipodal point of
> $p$ in $\HS^2$, and then operate as we did for defining the AdS space $e(\Sigma)$ associated to
> a HS-surface. (l.775–779)
>
> every $p$ in $\mathcal{S}$ admits a neighborhood HS-isomorphic to an open subset of the
> suspension $\mathfrak{e}(L)$ of a $(\Gamma_p, \ell(p))$-circle $L$. (l.951–952)

## Main declarations (all proved, 0 `sorry`)

* **The angle reparametrisation.** `GX.upAngle X Y = arccos (X / √(X² + Y²))`, the angle in
  `[0, π]` of `(X, Y)`, `Y ≥ 0`; `GX.suspAngle a b t = upAngle (cos t + b sin t) (a sin t)`, the
  angle of `M (cos t, sin t)` for `M = [[1, b], [0, a]]`, `a > 0`: it fixes `0` and `π`
  (`GX.suspAngle_zero`, `GX.suspAngle_pi`), and its inverse is `suspAngle a⁻¹ (−b/a)`
  (`GX.suspAngle_inv`). The key identity `GX.arcPt_eq_arcPt_suspAngle`: if `u = α w + β p`,
  `α > 0`, then `[cos t p + sin t w] = [cos t′ p + sin t′ u]` with `t′ = suspAngle α⁻¹ (−β/α) t`.
* **Fibrewise reparametrisation of the suspension.** `GX.BiSusp.reparamHomeo a b`,
  `[σ, t] ↦ [σ, suspAngle (a σ) (b σ) t]`, a homeomorphism of `BiSusp S` for continuous `a > 0`
  and `b` (inverse `reparamHomeo a⁻¹ (−b/a)`).
* **Developing data.** `GX.GammaLinkCircle.DevData.d_add_int`; `GX.GammaLinkCircle.IsDevAlong.smul`;
  `GX.GammaLinkCircle.DevData.smul` (`Δ` moved by `g ∈ Γ_p`, holonomy `g ρ g⁻¹`);
  `GX.GammaLinkCircle.DevData.exists_sameCover` (any `Δ'` has the atlas of developing data with
  the covering, developing map and holonomy of `Δ`: uniqueness of the developing map,
  `IsDevAlong.existsUnique_eq_smul`, after `IsPeriodicCover.exists_rel`);
  `GX.IsPeriodicCover.exists_descend` (a continuous `1`-periodic function descends to `L`).
* **Independence.** `GX.GammaLinkCircle.DevData.exists_isIso` (the theorem),
  `…exists_isIso_apices` (`F p̄ = p̄`, `F(−p̄) = −p̄`), `…exists_isIso_trans` (every HS-isomorphism
  into `𝔢(L)` for `Δ` gives one for `Δ'`, same source, same apex values),
  `GX.isSingularHSSurface_iff_forall_devData`, `GX.SingularHSStructure.isApexLink_iff_forall_devData`.
* **Instance** (`GX.exists_regular_devData_ne`): for the regular link `ℓ(p₀)` of a time-like
  `p₀`, developing data `Δ` and `Δ.smul g` with `g ≠ 1` (the half-turn), distinct developing
  maps, an HS-isomorphism of their suspensions fixing the apices, and both suspensions `HS²`
  (`regular_susp`).

## Hypothesis checklist

| BBS | here |
|---|---|
| « the suspension `𝔢(L)` » (l.775–781) of a `(Γ_p, ℓ(p))`-circle, a single object | ✓ for any two `Δ, Δ' : C.DevData`, an HS-isomorphism `Δ.suspStructure → Δ'.suspStructure` (`SingularHSStructure.IsIso`, OQ-126 (b)) defined on all of `𝔢(L)` |
| (DEC-225 (c)) « up to HS-isomorphism » | ✓ and more: `F` fixes both apices and maps each segment `𝔢(v)` onto itself |

## SCOPE (disclosed)

* **(a)** The isomorphism is the identity on `L` and reparametrises each segment: two
  equivariant lifts of one developing map differ by `u = α w + β p`, `α > 0`, `α, β` periodic
  (`DevData.vlift`), and `F[σ, t] = [σ, suspAngle α⁻¹ (−β/α) t]`. The proof reads it in the
  charts as an element of `Γ_p` (`A′ ρⁿ A⁻¹`); the statement records `SO₀(1,2)`, as `IsIso` does.
* **(b)** Readings carried from HSSuspension: `𝔢(L)` is `GX.BiSusp L` with the atlas of
  `suspAtlas` (that it is the paper's quotient, DEC-225 (d), is not formalized here); HS-isomorphism
  is `SingularHSStructure.IsIso` (OQ-126 (b)).
* **(c)** « The types read off `𝔢(L)` »: the link type is read off the circle `C`, which does not
  involve `Δ`; what is read off `𝔢(L)` through an HS-isomorphism is transported by
  `exists_isIso_trans`. The singular set and the regular part are `BiSusp.poles L` and its
  complement for every `Δ` (`suspStructure_sing_eq`, `suspStructure_regOpens_eq`, by definition).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `ca2ad78`
through `GX.BBS.IPm`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The angle of a vector of the closed upper half-plane -/

/-- **The angle in `[0, π]` of `(X, Y)`** (for `Y ≥ 0`): `arccos (X / √(X² + Y²))`. -/
def upAngle (X Y : ℝ) : ℝ := Real.arccos (X / √(X ^ 2 + Y ^ 2))

theorem upAngle_mem (X Y : ℝ) : upAngle X Y ∈ Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem cos_upAngle {X Y : ℝ} (h : 0 < X ^ 2 + Y ^ 2) :
    Real.cos (upAngle X Y) = X / √(X ^ 2 + Y ^ 2) := by
  have hr : 0 < √(X ^ 2 + Y ^ 2) := Real.sqrt_pos.2 h
  have habs : |X| ≤ √(X ^ 2 + Y ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg Y])
  have h1 : |X / √(X ^ 2 + Y ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact habs
  rw [upAngle, Real.cos_arccos (neg_le_of_abs_le h1) (le_of_abs_le h1)]

theorem sin_upAngle {X Y : ℝ} (h : 0 < X ^ 2 + Y ^ 2) (hY : 0 ≤ Y) :
    Real.sin (upAngle X Y) = Y / √(X ^ 2 + Y ^ 2) := by
  have hr : 0 < √(X ^ 2 + Y ^ 2) := Real.sqrt_pos.2 h
  have hsq : √(X ^ 2 + Y ^ 2) ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt h.le
  rw [upAngle, Real.sin_arccos]
  have e : 1 - (X / √(X ^ 2 + Y ^ 2)) ^ 2 = (Y / √(X ^ 2 + Y ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, hsq]
    field_simp
    ring
  rw [e, Real.sqrt_sq (div_nonneg hY hr.le)]

/-- `upAngle (k cos t) (k sin t) = t` for `k > 0`, `t ∈ [0, π]`. -/
theorem upAngle_smul_cos_sin {k t : ℝ} (hk : 0 < k) (ht : t ∈ Icc 0 Real.pi) :
    upAngle (k * Real.cos t) (k * Real.sin t) = t := by
  have h1 : (k * Real.cos t) ^ 2 + (k * Real.sin t) ^ 2 = k ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  rw [upAngle, h1, Real.sqrt_sq hk.le, mul_div_cancel_left₀ _ hk.ne', Real.arccos_cos ht.1 ht.2]

/-! ## 2. The reparametrisation of a segment -/

/-- **The reparametrised angle** `suspAngle a b t`: the angle of `(cos t + b sin t, a sin t)`. -/
def suspAngle (a b t : ℝ) : ℝ := upAngle (Real.cos t + b * Real.sin t) (a * Real.sin t)

theorem suspAngle_mem (a b t : ℝ) : suspAngle a b t ∈ Icc 0 Real.pi := upAngle_mem _ _

theorem suspAngle_sq_pos {a : ℝ} (ha : a ≠ 0) (b t : ℝ) :
    0 < (Real.cos t + b * Real.sin t) ^ 2 + (a * Real.sin t) ^ 2 := by
  by_cases hs : Real.sin t = 0
  · have hc : Real.cos t ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
    rw [hs, mul_zero, add_zero, mul_zero, hc]
    norm_num
  · have h2 : 0 < (a * Real.sin t) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (mul_ne_zero ha hs)))
    nlinarith [sq_nonneg (Real.cos t + b * Real.sin t)]

theorem suspAngle_zero (a b : ℝ) : suspAngle a b 0 = 0 := by
  simp [suspAngle, upAngle]

theorem suspAngle_pi (a b : ℝ) : suspAngle a b Real.pi = Real.pi := by
  simp [suspAngle, upAngle]

/-- **The inverse reparametrisation** is `suspAngle a⁻¹ (−b/a)`. -/
theorem suspAngle_inv {a : ℝ} (ha : 0 < a) (b : ℝ) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    suspAngle a⁻¹ (-b / a) (suspAngle a b t) = t := by
  have hpos := suspAngle_sq_pos ha.ne' b t
  have hr : 0 < √((Real.cos t + b * Real.sin t) ^ 2 + (a * Real.sin t) ^ 2) := Real.sqrt_pos.2 hpos
  have hY : 0 ≤ a * Real.sin t :=
    mul_nonneg ha.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
  have hc := cos_upAngle hpos
  have hs := sin_upAngle hpos hY
  show upAngle (Real.cos (suspAngle a b t) + -b / a * Real.sin (suspAngle a b t))
    (a⁻¹ * Real.sin (suspAngle a b t)) = t
  rw [suspAngle, hc, hs]
  set r := √((Real.cos t + b * Real.sin t) ^ 2 + (a * Real.sin t) ^ 2)
  have e1 : (Real.cos t + b * Real.sin t) / r + -b / a * (a * Real.sin t / r) =
      r⁻¹ * Real.cos t := by
    field_simp
    ring
  have e2 : a⁻¹ * (a * Real.sin t / r) = r⁻¹ * Real.sin t := by
    field_simp
  rw [e1, e2, upAngle_smul_cos_sin (inv_pos.2 hr) ht]

theorem suspAngle_eq_zero_iff {a : ℝ} (ha : 0 < a) (b : ℝ) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    suspAngle a b t = 0 ↔ t = 0 := by
  constructor
  · intro h
    rw [← suspAngle_inv ha b ht, h, suspAngle_zero]
  · rintro rfl
    exact suspAngle_zero a b

theorem suspAngle_eq_pi_iff {a : ℝ} (ha : 0 < a) (b : ℝ) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    suspAngle a b t = Real.pi ↔ t = Real.pi := by
  constructor
  · intro h
    rw [← suspAngle_inv ha b ht, h, suspAngle_pi]
  · rintro rfl
    exact suspAngle_pi a b

theorem Continuous.suspAngle {X : Type*} [TopologicalSpace X] {a b t : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (ht : Continuous t) (ha0 : ∀ x, a x ≠ 0) :
    Continuous fun x => GX.suspAngle (a x) (b x) (t x) := by
  have hX : Continuous fun x => Real.cos (t x) + b x * Real.sin (t x) := by fun_prop
  have hY : Continuous fun x => a x * Real.sin (t x) := by fun_prop
  refine Real.continuous_arccos.comp (hX.div ((hX.pow 2).add (hY.pow 2)).sqrt fun x => ?_)
  exact (Real.sqrt_pos.2 (suspAngle_sq_pos (ha0 x) _ _)).ne'

/-- **The two lifts of one segment.** If `u = α w + β p` with `α > 0`, the point at angle `t` on
the segment through `w` is the point at angle `suspAngle α⁻¹ (−β/α) t` on the segment through
`u`. -/
theorem arcPt_eq_arcPt_suspAngle (p : HS 2) {w u : 𝕄} (hw : tpMk p w ≠ 0) {α β : ℝ}
    (hα : 0 < α) (hu : u = α • w + β • (p : 𝕄)) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    arcPt p w t = arcPt p u (suspAngle α⁻¹ (-β / α) t) := by
  have hpos := suspAngle_sq_pos (inv_ne_zero hα.ne') (-β / α) t
  have hr := Real.sqrt_pos.2 hpos
  have hY : 0 ≤ α⁻¹ * Real.sin t :=
    mul_nonneg (inv_nonneg.2 hα.le) (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
  have hc := cos_upAngle hpos
  have hs := sin_upAngle hpos hY
  have hv : arcVec p u (suspAngle α⁻¹ (-β / α) t) =
      (√((Real.cos t + -β / α * Real.sin t) ^ 2 + (α⁻¹ * Real.sin t) ^ 2))⁻¹ •
        arcVec p w t := by
    rw [arcVec, arcVec, suspAngle, hc, hs, hu]
    set r := √((Real.cos t + -β / α * Real.sin t) ^ 2 + (α⁻¹ * Real.sin t) ^ 2)
    match_scalars
    · field_simp
      ring
    · field_simp
  rw [arcPt, arcPt, hv, rayNormalize_smul_of_pos _ (arcVec_ne_zero p hw t) (inv_pos.2 hr)]

/-! ## 3. The fibrewise reparametrisation of `BiSusp S` -/

namespace BiSusp

variable {S : Type*} [TopologicalSpace S]

/-- `[σ, t] ↦ [σ, suspAngle (a σ) (b σ) t]`. -/
def reparam (a b : S → ℝ) : BiSusp S → BiSusp S :=
  lift (fun σ t => mk σ (projIcc 0 Real.pi Real.pi_pos.le (suspAngle (a σ) (b σ) t)))
    (fun σ σ' => by
      rw [suspAngle_zero, suspAngle_zero]
      exact mk_eq_mk.2 (Or.inr (Or.inl ⟨coe_projIcc_of_mem ⟨le_rfl, Real.pi_pos.le⟩,
        coe_projIcc_of_mem ⟨le_rfl, Real.pi_pos.le⟩⟩)))
    (fun σ σ' => by
      rw [suspAngle_pi, suspAngle_pi]
      exact mk_eq_mk.2 (Or.inr (Or.inr ⟨coe_projIcc_of_mem ⟨Real.pi_pos.le, le_rfl⟩,
        coe_projIcc_of_mem ⟨Real.pi_pos.le, le_rfl⟩⟩)))

theorem reparam_mk (a b : S → ℝ) (σ : S) (t : Icc (0 : ℝ) Real.pi) :
    reparam a b (mk σ t) = mk σ ⟨suspAngle (a σ) (b σ) t, suspAngle_mem _ _ _⟩ := by
  show mk σ (projIcc 0 Real.pi Real.pi_pos.le (suspAngle (a σ) (b σ) t)) = _
  rw [projIcc_of_mem _ (suspAngle_mem _ _ _)]

theorem continuous_reparam {a b : S → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ σ, 0 < a σ) : Continuous (reparam a b) := by
  refine continuous_lift _ _ (continuous_mk'.comp (continuous_fst.prodMk
    (continuous_projIcc.comp ?_)))
  exact Continuous.suspAngle (ha.comp continuous_fst) (hb.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd) fun q => (ha0 q.1).ne'

theorem reparam_inv_reparam {a b : S → ℝ} (ha0 : ∀ σ, 0 < a σ) (x : BiSusp S) :
    reparam (fun σ => (a σ)⁻¹) (fun σ => -b σ / a σ) (reparam a b x) = x := by
  obtain ⟨σ, t, rfl⟩ := mk_surjective x
  rw [reparam_mk, reparam_mk]
  congr 1
  exact Subtype.ext (suspAngle_inv (ha0 σ) (b σ) t.2)

/-- **The fibrewise reparametrisation is a homeomorphism.** -/
def reparamHomeo {a b : S → ℝ} (ha : Continuous a) (hb : Continuous b) (ha0 : ∀ σ, 0 < a σ) :
    BiSusp S ≃ₜ BiSusp S where
  toFun := reparam a b
  invFun := reparam (fun σ => (a σ)⁻¹) (fun σ => -b σ / a σ)
  left_inv := reparam_inv_reparam ha0
  right_inv x := by
    have h := reparam_inv_reparam (a := fun σ => (a σ)⁻¹) (b := fun σ => -b σ / a σ)
      (fun σ => inv_pos.2 (ha0 σ)) x
    have e1 : (fun σ => ((fun σ => (a σ)⁻¹) σ)⁻¹) = a := funext fun σ => inv_inv _
    have e2 : (fun σ => -(fun σ => -b σ / a σ) σ / (fun σ => (a σ)⁻¹) σ) = b :=
      funext fun σ => by
        have := (ha0 σ).ne'
        field_simp
    rw [e1, e2] at h
    exact h
  continuous_toFun := continuous_reparam ha hb ha0
  continuous_invFun := by
    exact continuous_reparam (ha.inv₀ fun σ => (ha0 σ).ne') (hb.neg.div ha fun σ => (ha0 σ).ne')
      fun σ => inv_pos.2 (ha0 σ)

theorem reparamHomeo_apply {a b : S → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ σ, 0 < a σ) (x : BiSusp S) : reparamHomeo ha hb ha0 x = reparam a b x := rfl

end BiSusp

/-! ## 4. Periodic functions, developing maps and their lifts -/

section Dev

variable {L : Type*} [TopologicalSpace L]

/-- **A continuous `1`-periodic function descends** along a periodic covering. -/
theorem IsPeriodicCover.exists_descend {E : ℝ → L} (hE : IsPeriodicCover E) {X : Type*}
    [TopologicalSpace X] {f : ℝ → X} (hf : Continuous f) (hper : ∀ s, f (s + 1) = f s) :
    ∃ g : L → X, Continuous g ∧ ∀ s, g (E s) = f s := by
  let g : L → X := fun x => f (Classical.choose (hE.surjective x))
  have hg : ∀ s, g (E s) = f s := fun s => by
    have hs := Classical.choose_spec (hE.surjective (E s))
    show f (Classical.choose (hE.surjective (E s))) = f s
    generalize Classical.choose (hE.surjective (E s)) = s₀ at hs ⊢
    obtain ⟨m, hm⟩ := hE.fiber _ s hs
    have h := (show Function.Periodic f 1 from hper).int_mul m s₀
    rw [mul_one] at h
    rw [hm, h]
  have hqE := hE.isCoveringMap.isQuotientMap hE.surjective
  refine ⟨g, hqE.continuous_iff.2 ?_, hg⟩
  have : g ∘ E = f := funext hg
  rw [this]
  exact hf

/-- A `Γ_p`-translate of a developing map is a developing map. -/
theorem GammaLinkCircle.IsDevAlong.smul {C : GammaLinkCircle L} {M : Type*} [TopologicalSpace M]
    {E : M → L} {d : M → Link C.pt} (hd : C.IsDevAlong E d) (g : GammaP C.pt) :
    C.IsDevAlong E fun s => g • d s := by
  intro s
  obtain ⟨A, hA⟩ := hd s
  exact ⟨g * A, by filter_upwards [hA] with s' hs' using by rw [hs', mul_smul]⟩

/-- The two coefficients of `a w + b p` are unique (`[w] ≠ 0`). -/
theorem coeff_unique (p : HS 2) {w : 𝕄} (hw : tpMk p w ≠ 0) {a b a' b' : ℝ}
    (h : a • w + b • (p : 𝕄) = a' • w + b' • (p : 𝕄)) : a = a' ∧ b = b' := by
  have h0 : (Submodule.Quotient.mk (p : 𝕄) : TpHS p) = 0 := tpMk_self p
  have h1 : a • tpMk p w = a' • tpMk p w := by
    have := congrArg (tpMk p) h
    simpa only [tpMk, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, h0, smul_zero,
      add_zero] using this
  have ha : a = a' := smul_left_injective ℝ hw h1
  subst ha
  refine ⟨rfl, ?_⟩
  exact smul_left_injective ℝ (raySphere_ne_zero p) (add_left_cancel h)

/-- **Two lifts of one direction**: `v = r w + c p` with `r = arcRatio p v w > 0`,
`c = hsDual p (v − r w)`. -/
theorem eq_arcRatio_smul_add (p : HS 2) {v w : 𝕄} (hv : tpMk p v ≠ 0) (hw : tpMk p w ≠ 0)
    (hd : dirOf p v = dirOf p w) :
    v = arcRatio p v w • w + hsDual p (v - arcRatio p v w • w) • (p : 𝕄) := by
  have h1 : ‖tpMk p v‖⁻¹ • tpMk p v = ‖tpMk p w‖⁻¹ • tpMk p w := by
    have := congrArg (fun σ : Link p => (σ : TpHS p)) hd
    simpa only [coe_dirOf p hv, coe_dirOf p hw] using this
  have h2 : tpMk p v = arcRatio p v w • tpMk p w := by
    have := congrArg (‖tpMk p v‖ • ·) h1
    simp only [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul] at this
    rw [this, arcRatio, div_eq_mul_inv]
  obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p).1 (show tpMk p (v - arcRatio p v w • w) = 0 by
    show Submodule.Quotient.mk _ = _
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
    change tpMk p v - arcRatio p v w • tpMk p w = 0
    rw [h2, sub_self])
  have hcd : hsDual p (v - arcRatio p v w • w) = c := by
    rw [hc, map_smul, hsDual_self, smul_eq_mul, mul_one]
  rw [hcd, ← hc]
  abel

/-- `Γ_p` fixes the vector `p`. -/
theorem gammaP_coe_apply_pt {p : HS 2} (A : GammaP p) :
    ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (p : 𝕄) = p :=
  A.2

theorem arcRatio_pos (p : HS 2) {v w : 𝕄} (hv : tpMk p v ≠ 0) (hw : tpMk p w ≠ 0) :
    0 < arcRatio p v w :=
  div_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 hw)

namespace GammaLinkCircle.DevData

variable {C : GammaLinkCircle L}

/-- The developing map along the deck translations: `d(s + n) = ρⁿ d(s)`. -/
theorem d_add_int (Δ : C.DevData) (n : ℤ) (s : ℝ) : Δ.d (s + n) = Δ.hol ^ n • Δ.d s := by
  have h := congrArg (dirOf C.pt) (Δ.vlift_add_int n s)
  rw [Δ.dirOf_vlift, dirOf_gammaP _ _ (Δ.tpMk_vlift_ne s), Δ.dirOf_vlift] at h
  exact h

/-- **Developing data moved by `g ∈ Γ_p`**: developing map `g d`, lift `g w`, holonomy
`g ρ g⁻¹`. -/
def smul (Δ : C.DevData) (g : GammaP C.pt) : C.DevData where
  E := Δ.E
  periodic := Δ.periodic
  d s := g • Δ.d s
  dev := Δ.dev.smul g
  hol := g * Δ.hol * g⁻¹
  d_add_one s := by
    show g • Δ.d (s + 1) = (g * Δ.hol * g⁻¹) • g • Δ.d s
    rw [Δ.d_add_one, mul_smul, inv_smul_smul, mul_smul]
  vlift s := ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift s)
  continuous_vlift := by
    exact (LinearMap.continuous_of_finiteDimensional
      (((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)).comp Δ.continuous_vlift
  tpMk_vlift_ne s := tpMk_gammaP_ne_zero _ (Δ.tpMk_vlift_ne s)
  dirOf_vlift s := by
    show dirOf C.pt (((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift s)) = g • Δ.d s
    rw [dirOf_gammaP _ _ (Δ.tpMk_vlift_ne s), Δ.dirOf_vlift]
  vlift_add_one s := by
    show ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift (s + 1)) =
      (((g * Δ.hol * g⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        (((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift s))
    rw [Δ.vlift_add_one, gammaP_coe_mul_apply, gammaP_coe_inv_apply, gammaP_coe_mul_apply]

/-- **Change of covering.** Any developing data `Δ'` has the atlas of developing data with the
covering, the holonomy and the directions of `Δ`. -/
theorem exists_sameCover (Δ Δ' : C.DevData) :
    ∃ Δ'' : C.DevData, Δ''.E = Δ.E ∧ Δ''.hol = Δ.hol ∧
      (∀ s, dirOf C.pt (Δ''.vlift s) = dirOf C.pt (Δ.vlift s)) ∧ Δ''.suspAtlas = Δ'.suspAtlas := by
  obtain ⟨ψ, ε, -, hψ1, hψE⟩ := Δ'.periodic.exists_rel Δ.periodic
  have hEl := Δ.periodic.isCoveringMap.isLocalHomeomorph
  have hcomp : Δ'.E ∘ ψ = Δ.E := funext fun s => (hψE s).symm
  have hdev : C.IsDevAlong Δ.E (Δ'.d ∘ ψ) := hcomp ▸ Δ'.dev.comp_reparam ψ.continuous
  obtain ⟨A, hA, -⟩ := Δ.dev.existsUnique_eq_smul hEl hdev
  have hA' : ∀ s, Δ'.d (ψ s) = A • Δ.d s := hA
  -- the holonomies: `ρ'^ε A = A ρ`
  have hrel : Δ'.hol ^ ε * A = A * Δ.hol := by
    obtain ⟨B, -, hB⟩ := Δ.dev.existsUnique_eq_smul hEl (Δ.dev.smul (A * Δ.hol))
    have e1 : ∀ s, (A * Δ.hol) • Δ.d s = (Δ'.hol ^ ε * A) • Δ.d s := fun s => by
      rw [mul_smul, ← Δ.d_add_one, ← hA', hψ1, Δ'.d_add_int, hA', mul_smul]
    exact (hB _ e1).trans (hB _ fun s => rfl).symm
  have hrel' : A⁻¹ * Δ'.hol ^ ε = Δ.hol * A⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, hrel, inv_mul_cancel_left]
  -- the new lift `u = A⁻¹ w' ∘ ψ`
  let u : ℝ → 𝕄 := fun s =>
    (((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ'.vlift (ψ s))
  have hu1 : ∀ s, u (s + 1) = ((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (u s) := fun s => by
    show (((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ'.vlift (ψ (s + 1))) =
      ((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        ((((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ'.vlift (ψ s)))
    rw [hψ1, Δ'.vlift_add_int, ← gammaP_coe_mul_apply, ← gammaP_coe_mul_apply, hrel']
  let Δ'' : C.DevData :=
    { Δ with
      vlift := u
      continuous_vlift := (LinearMap.continuous_of_finiteDimensional
        ((((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)).comp
          (Δ'.continuous_vlift.comp ψ.continuous)
      tpMk_vlift_ne := fun s => tpMk_gammaP_ne_zero _ (Δ'.tpMk_vlift_ne _)
      dirOf_vlift := fun s => by
        show dirOf C.pt ((((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          (Δ'.vlift (ψ s))) = Δ.d s
        rw [dirOf_gammaP _ _ (Δ'.tpMk_vlift_ne _), Δ'.dirOf_vlift, hA', inv_smul_smul]
      vlift_add_one := hu1 }
  have hl : ∀ c W, Δ''.IsLiftOf c W ↔ Δ'.IsLiftOf c W := by
    intro c W
    constructor
    · intro h σ hσ
      obtain ⟨s, hs, B, hB⟩ := h σ hσ
      refine ⟨ψ s, (hψE s).symm.trans hs, B * A⁻¹, ?_⟩
      have ht : Tendsto ψ.symm (𝓝 (ψ s)) (𝓝 s) := by
        have := ψ.symm.continuous.tendsto (ψ s)
        rwa [ψ.symm_apply_apply] at this
      filter_upwards [ht.eventually hB] with r hr
      have hr' : W (Δ.E (ψ.symm r)) = ((B : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          ((((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
            (Δ'.vlift (ψ (ψ.symm r)))) := hr
      rw [hψE, ψ.apply_symm_apply] at hr'
      rw [hr', gammaP_coe_mul_apply]
    · intro h σ hσ
      obtain ⟨s', hs', B, hB⟩ := h σ hσ
      refine ⟨ψ.symm s', ?_, B * A, ?_⟩
      · show Δ.E (ψ.symm s') = σ
        rw [hψE, ψ.apply_symm_apply, hs']
      have ht : Tendsto ψ (𝓝 (ψ.symm s')) (𝓝 s') := by
        have := ψ.continuous.tendsto (ψ.symm s')
        rwa [ψ.apply_symm_apply] at this
      filter_upwards [ht.eventually hB] with r hr
      show W (Δ.E r) = (((B * A : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        ((((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ'.vlift (ψ r)))
      rw [hψE, hr, gammaP_coe_mul_apply, gammaP_coe_apply_inv]
  refine ⟨Δ'', rfl, rfl, fun s => (Δ''.dirOf_vlift s).trans (Δ.dirOf_vlift s).symm, ?_⟩
  ext χ
  simp only [suspAtlas, mem_setOf_eq, hl]

end GammaLinkCircle.DevData

end Dev

/-! ## 5. The independence of `𝔢(L)` from the developing data -/

section Independence

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace SingularHSStructure

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

theorem IsIso.congr_right {A : SingularHSStructure M} {B B' : SingularHSStructure N}
    {φ : OpenPartialHomeomorph M N} (h : A.IsIso B φ) (hs : B.sing = B'.sing)
    (ha : B.atlas = B'.atlas) : A.IsIso B' φ := by
  unfold IsIso at h ⊢
  rw [← hs, ← ha]
  exact h

end SingularHSStructure

namespace GammaLinkCircle.DevData

/-- The independence for developing data with one covering, one holonomy and one developing map:
the fibrewise reparametrisation. -/
theorem exists_isIso_of_same (Δ₁ Δ₂ : C.DevData) (hE : Δ₂.E = Δ₁.E) (hhol : Δ₂.hol = Δ₁.hol)
    (hd : ∀ s, dirOf C.pt (Δ₂.vlift s) = dirOf C.pt (Δ₁.vlift s)) :
    ∃ F : BiSusp L ≃ₜ BiSusp L,
      (∀ σ t, ∃ t', F (BiSusp.mk σ t) = BiSusp.mk σ t' ∧ ((t : ℝ) = 0 ↔ (t' : ℝ) = 0) ∧
        ((t : ℝ) = Real.pi ↔ (t' : ℝ) = Real.pi)) ∧
      Δ₁.suspStructure.IsIso Δ₂.suspStructure F.toOpenPartialHomeomorph := by
  -- 1. the coefficients `v₂ = α v₁ + β p`
  let α : ℝ → ℝ := fun s => arcRatio C.pt (Δ₂.vlift s) (Δ₁.vlift s)
  let β : ℝ → ℝ := fun s => hsDual C.pt (Δ₂.vlift s - α s • Δ₁.vlift s)
  have hdec : ∀ s, Δ₂.vlift s = α s • Δ₁.vlift s + β s • (C.pt : 𝕄) := fun s =>
    eq_arcRatio_smul_add C.pt (Δ₂.tpMk_vlift_ne s) (Δ₁.tpMk_vlift_ne s) (hd s)
  have hαpos : ∀ s, 0 < α s := fun s =>
    arcRatio_pos _ (Δ₂.tpMk_vlift_ne s) (Δ₁.tpMk_vlift_ne s)
  have hαc : Continuous α :=
    ((continuous_tpMk C.pt).comp Δ₂.continuous_vlift).norm.div
      ((continuous_tpMk C.pt).comp Δ₁.continuous_vlift).norm
      fun s => norm_ne_zero_iff.2 (Δ₁.tpMk_vlift_ne s)
  have hβc : Continuous β :=
    (hsDual C.pt).continuous.comp (Δ₂.continuous_vlift.sub (hαc.smul Δ₁.continuous_vlift))
  have hper : ∀ s, α (s + 1) = α s ∧ β (s + 1) = β s := fun s => by
    have h1 := hdec (s + 1)
    rw [Δ₂.vlift_add_one, hhol, hdec s, map_add, map_smul, map_smul, gammaP_coe_apply_pt,
      ← Δ₁.vlift_add_one] at h1
    have h2 := coeff_unique C.pt (Δ₁.tpMk_vlift_ne (s + 1)) h1
    exact ⟨h2.1.symm, h2.2.symm⟩
  -- 2. they descend to `L`
  obtain ⟨aL, haLc, haL⟩ := Δ₁.periodic.exists_descend hαc fun s => (hper s).1
  obtain ⟨bL, hbLc, hbL⟩ := Δ₁.periodic.exists_descend hβc fun s => (hper s).2
  have haLpos : ∀ σ, 0 < aL σ := fun σ => by
    obtain ⟨s, rfl⟩ := Δ₁.periodic.surjective σ
    rw [haL]
    exact hαpos s
  let a : L → ℝ := fun σ => (aL σ)⁻¹
  let b : L → ℝ := fun σ => -bL σ / aL σ
  have hac : Continuous a := haLc.inv₀ fun σ => (haLpos σ).ne'
  have hbc : Continuous b := hbLc.neg.div haLc fun σ => (haLpos σ).ne'
  have hapos : ∀ σ, 0 < a σ := fun σ => inv_pos.2 (haLpos σ)
  -- 3. the fibrewise reparametrisation
  refine ⟨BiSusp.reparamHomeo hac hbc hapos, fun σ t =>
    ⟨⟨suspAngle (a σ) (b σ) t, suspAngle_mem _ _ _⟩, BiSusp.reparam_mk a b σ t,
      (suspAngle_eq_zero_iff (hapos σ) _ t.2).symm, (suspAngle_eq_pi_iff (hapos σ) _ t.2).symm⟩,
    fun x _ => ?_, fun x _ hx e he hxe e' he' hxe' => ?_⟩
  · obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
    show BiSusp.reparam a b (BiSusp.mk σ t) ∈ BiSusp.poles L ↔ BiSusp.mk σ t ∈ BiSusp.poles L
    rw [BiSusp.reparam_mk]
    simp only [BiSusp.poles, mem_setOf_eq, BiSusp.ht_mk]
    rw [suspAngle_eq_zero_iff (hapos σ) _ t.2, suspAngle_eq_pi_iff (hapos σ) _ t.2]
  · obtain ⟨c, W, hW, hl, rfl⟩ := he
    obtain ⟨c', W', hW', hl', rfl⟩ := he'
    obtain ⟨q, hq, rfl⟩ := hxe
    set t' : Icc (0 : ℝ) Real.pi := ⟨suspAngle (a q.1) (b q.1) q.2, suspAngle_mem _ _ _⟩
    have hFq : BiSusp.reparam a b (BiSusp.mk' q) = BiSusp.mk' (q.1, t') :=
      BiSusp.reparam_mk a b q.1 q.2
    have hreg : (q.1, t') ∈ BiSusp.regSet (univ : Set L) := by
      refine ⟨trivial, lt_of_le_of_ne t'.2.1 fun h => ?_, lt_of_le_of_ne t'.2.2 fun h => ?_⟩
      · exact hq.2.1.ne' ((suspAngle_eq_zero_iff (hapos _) _ q.2.2).1 h.symm)
      · exact hq.2.2.ne ((suspAngle_eq_pi_iff (hapos _) _ q.2.2).1 h)
    obtain ⟨q', hq', hqq'⟩ := hxe'
    have hq'e : q' = (q.1, t') :=
      BiSusp.mk'_injOn_regSet ⟨trivial, hq'.2⟩ hreg (hqq'.trans hFq)
    have hσ' : q.1 ∈ c'.source := by
      have := hq'.1
      rwa [hq'e] at this
    obtain ⟨s, hs, A, hA⟩ := hl q.1 hq.1
    obtain ⟨s', hs', A', hA'⟩ := hl' q.1 hσ'
    have hs'' : Δ₁.E s' = q.1 := by rw [← hE]; exact hs'
    obtain ⟨n, hn⟩ := Δ₁.periodic.fiber s s' (hs.trans hs''.symm)
    -- near `σ`, `W' = α (g W) + β p` with `g = A' ρⁿ A⁻¹`
    have hev : ∀ᶠ s'' in 𝓝 s, W' (Δ₁.E s'') = aL (Δ₁.E s'') •
        (((A' * Δ₁.hol ^ n * A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          (W (Δ₁.E s'')) + bL (Δ₁.E s'') • (C.pt : 𝕄) := by
      have ht : Tendsto (fun s'' => s'' + (n : ℝ)) (𝓝 s) (𝓝 s') := by
        rw [hn]
        exact (continuous_add_const _).tendsto s
      filter_upwards [hA, ht.eventually hA'] with s'' h1 h2
      have e1 : W' (Δ₁.E s'') = W' (Δ₂.E (s'' + n)) := by rw [hE, Δ₁.periodic.add_int]
      rw [e1, h2, Δ₂.vlift_add_int, hdec s'', h1, haL, hbL, hhol]
      simp only [map_add, map_smul, gammaP_coe_mul_apply, gammaP_coe_inv_apply,
        gammaP_coe_apply_pt]
    have hevσ : ∀ᶠ σ'' in 𝓝 q.1, W' σ'' = aL σ'' •
        (((A' * Δ₁.hol ^ n * A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          (W σ'') + bL σ'' • (C.pt : 𝕄) := by
      rw [← hs]
      exact Δ₁.eventually_of_eventually_E hev
    refine ⟨((A' * Δ₁.hol ^ n * A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2), ?_⟩
    rw [BiSusp.nhds_mk ⟨trivial, hq.2⟩, eventually_map]
    have hqc : ∀ᶠ q'' in 𝓝 q, q''.1 ∈ c.source :=
      continuous_fst.continuousAt.eventually (c.open_source.mem_nhds hq.1)
    filter_upwards [hqc, continuous_fst.continuousAt.eventually hevσ] with q'' h1 h2
    show suspMap C.pt W' (BiSusp.reparam a b (BiSusp.mk q''.1 q''.2)) =
      ((A' * Δ₁.hol ^ n * A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) •
        arcPt C.pt (W q''.1) q''.2
    rw [BiSusp.reparam_mk, suspMap_mk, smul_arcPt _ _ (hW.tpMk_ne _ h1)]
    exact (arcPt_eq_arcPt_suspAngle C.pt (tpMk_gammaP_ne_zero _ (hW.tpMk_ne _ h1))
      (haLpos _) h2 q''.2.2).symm

/-- **`𝔢(L)` does not depend on the developing data** (DEC-225 (c)): for any two developing data
`Δ, Δ'` of `L`, a homeomorphism of `𝔢(L)` mapping each segment `𝔢(v)` onto itself, fixing the
two ends of every segment, which is an HS-isomorphism `Δ.suspStructure → Δ'.suspStructure`. -/
theorem exists_isIso (Δ Δ' : C.DevData) :
    ∃ F : BiSusp L ≃ₜ BiSusp L,
      (∀ σ t, ∃ t', F (BiSusp.mk σ t) = BiSusp.mk σ t' ∧ ((t : ℝ) = 0 ↔ (t' : ℝ) = 0) ∧
        ((t : ℝ) = Real.pi ↔ (t' : ℝ) = Real.pi)) ∧
      Δ.suspStructure.IsIso Δ'.suspStructure F.toOpenPartialHomeomorph := by
  obtain ⟨Δ'', hE, hhol, hd, hat⟩ := Δ.exists_sameCover Δ'
  obtain ⟨F, hF, hiso⟩ := exists_isIso_of_same Δ Δ'' hE hhol hd
  exact ⟨F, hF, hiso.congr_right rfl hat⟩

/-- **The isomorphism fixes the two apices** `p̄` and `−p̄`. -/
theorem exists_isIso_apices (Δ Δ' : C.DevData) :
    haveI : Nonempty L := C.nonempty
    ∃ F : BiSusp L ≃ₜ BiSusp L, F (BiSusp.north L) = BiSusp.north L ∧
      F (BiSusp.south L) = BiSusp.south L ∧
      Δ.suspStructure.IsIso Δ'.suspStructure F.toOpenPartialHomeomorph := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨F, hF, hiso⟩ := Δ.exists_isIso Δ'
  refine ⟨F, ?_, ?_, hiso⟩
  · obtain ⟨t', h1, h2, -⟩ := hF (Classical.arbitrary L) ⟨0, le_rfl, Real.pi_pos.le⟩
    rw [BiSusp.north, h1]
    exact BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨(h2.1 rfl), rfl⟩))
  · obtain ⟨t', h1, -, h3⟩ := hF (Classical.arbitrary L) ⟨Real.pi, Real.pi_pos.le, le_rfl⟩
    rw [BiSusp.south, h1]
    exact BiSusp.mk_eq_mk.2 (Or.inr (Or.inr ⟨(h3.1 rfl), rfl⟩))

/-- **Transport of an HS-isomorphism into `𝔢(L)`** from `Δ` to `Δ'`: same source, and the
image of a point is an apex `p̄` (height `0`), resp. `−p̄` (height `π`), for both or neither. -/
theorem exists_isIso_trans {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}
    (Δ Δ' : C.DevData) {φ : OpenPartialHomeomorph M (BiSusp L)}
    (hφ : A.IsIso Δ.suspStructure φ) :
    ∃ φ' : OpenPartialHomeomorph M (BiSusp L), φ'.source = φ.source ∧
      (∀ x ∈ φ.source, BiSusp.ht (φ' x) = 0 ↔ BiSusp.ht (φ x) = 0) ∧
      (∀ x ∈ φ.source, BiSusp.ht (φ' x) = Real.pi ↔ BiSusp.ht (φ x) = Real.pi) ∧
      A.IsIso Δ'.suspStructure φ' := by
  obtain ⟨F, hF, hiso⟩ := Δ.exists_isIso Δ'
  refine ⟨φ.trans F.toOpenPartialHomeomorph, ?_, fun x _ => ?_, fun x _ => ?_, hφ.trans hiso⟩
  · rw [OpenPartialHomeomorph.trans_source]
    simp
  · show BiSusp.ht (F (φ x)) = 0 ↔ _
    obtain ⟨σ, t, ht⟩ := BiSusp.mk_surjective (φ x)
    obtain ⟨t', h1, h2, -⟩ := hF σ t
    rw [← ht, h1, BiSusp.ht_mk, BiSusp.ht_mk]
    exact h2.symm
  · show BiSusp.ht (F (φ x)) = Real.pi ↔ _
    obtain ⟨σ, t, ht⟩ := BiSusp.mk_surjective (φ x)
    obtain ⟨t', h1, -, h3⟩ := hF σ t
    rw [← ht, h1, BiSusp.ht_mk, BiSusp.ht_mk]
    exact h3.symm

/-- The singular set of `𝔢(L)`, the two apices, does not depend on the developing data. -/
theorem suspStructure_sing_eq (Δ Δ' : C.DevData) :
    Δ.suspStructure.sing = Δ'.suspStructure.sing := rfl

/-- The regular part of `𝔢(L)` does not depend on the developing data (as an open set; its
HS-structure does up to the HS-isomorphism of `exists_isIso`). -/
theorem suspStructure_regOpens_eq (Δ Δ' : C.DevData) :
    Δ.suspStructure.regOpens = Δ'.suspStructure.regOpens := rfl

end GammaLinkCircle.DevData

/-- **`bbsdef:singular_hs_surface_oriented_surface` with « some developing data » replaced by
« every developing data »**: the two readings agree. -/
theorem isSingularHSSurface_iff_forall_devData (M : Type*) [TopologicalSpace M]
    (A : SingularHSStructure M) :
    IsSingularHSSurface M A ↔ IsTopologicalSurface M ∧ DiscreteTopology A.sing ∧
      ∀ x ∈ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
        ∀ Δ : C.DevData, ∃ φ : OpenPartialHomeomorph M (BiSusp L), x ∈ φ.source ∧
          A.IsIso Δ.suspStructure φ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    obtain ⟨L, _, C, Δ, φ, hxφ, hφ⟩ := h3 x hx
    refine ⟨L, inferInstance, C, fun Δ' => ?_⟩
    obtain ⟨φ', hs, -, -, hφ'⟩ := Δ.exists_isIso_trans Δ' hφ
    exact ⟨φ', hs ▸ hxφ, hφ'⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    obtain ⟨L, _, C, h⟩ := h3 x hx
    obtain ⟨Δ⟩ := C.nonempty_devData
    obtain ⟨φ, hxφ, hφ⟩ := h Δ
    exact ⟨L, inferInstance, C, Δ, φ, hxφ, hφ⟩

/-- **A link at `p̄` is a link for every developing data.** -/
theorem SingularHSStructure.isApexLink_iff_forall_devData {M : Type*} [TopologicalSpace M]
    (A : SingularHSStructure M) (x : M) {L : Type} [TopologicalSpace L] (C : GammaLinkCircle L) :
    A.IsApexLink x C ↔ ∀ Δ : C.DevData, ∃ φ : OpenPartialHomeomorph M (BiSusp L),
      x ∈ φ.source ∧ A.IsIso Δ.suspStructure φ ∧ BiSusp.ht (φ x) = 0 := by
  constructor
  · rintro ⟨Δ, φ, hxφ, hφ, h0⟩ Δ'
    obtain ⟨φ', hs, h0', -, hφ'⟩ := Δ.exists_isIso_trans Δ' hφ
    exact ⟨φ', hs ▸ hxφ, hφ', (h0' x hxφ).2 h0⟩
  · intro h
    obtain ⟨Δ⟩ := C.nonempty_devData
    obtain ⟨φ, hxφ, hφ, h0⟩ := h Δ
    exact ⟨Δ, φ, hxφ, hφ, h0⟩

end Independence

/-! ## 6. The instance: the regular link, moved by a half-turn -/

/-- A time-like point of `HS²`: the ray of `e_t`. -/
def hsTimeUnit : HS 2 := rayNormalize (Classical.arbitrary _) (Causal.Flat.timeUnit 2)

theorem minkQ_hsTimeUnit : Causal.Flat.minkQ (hsTimeUnit : 𝕄) < 0 := by
  have h := isFutureTimelike_timeUnit
  have hne : Causal.Flat.timeUnit 2 ≠ 0 := fun h0 => by
    rw [h0] at h
    exact lt_irrefl _ h.1
  rw [hsTimeUnit, coe_rayNormalize _ hne, Causal.Flat.minkQ_smul]
  exact mul_neg_of_pos_of_neg (by positivity) h.2

/-- **Instance.** For the regular link `ℓ(p₀)` of the time-like `p₀ = [e_t]`: developing data `Δ`
and `Δ' = Δ.smul g`, `g` the half-turn (`g ≠ 1`), with different developing maps; an
HS-isomorphism of their suspensions fixing the two apices; and both suspensions are `HS²`
(`regular_susp`). -/
theorem exists_regular_devData_ne :
    ∃ (Δ Δ' : (GammaLinkCircle.regular hsTimeUnit).DevData) (g : GammaP hsTimeUnit),
      g ≠ 1 ∧ Δ' = Δ.smul g ∧ Δ'.d ≠ Δ.d ∧
      (∃ F : BiSusp (Link hsTimeUnit) ≃ₜ BiSusp (Link hsTimeUnit),
        F (BiSusp.north _) = BiSusp.north _ ∧ F (BiSusp.south _) = BiSusp.south _ ∧
        Δ.suspStructure.IsIso Δ'.suspStructure F.toOpenPartialHomeomorph) ∧
      (∃ F : BiSusp (Link hsTimeUnit) ≃ₜ HS 2, F (BiSusp.north _) = hsTimeUnit ∧
        F (BiSusp.south _) = -hsTimeUnit ∧ ∀ χ ∈ Δ.suspAtlas, ∀ x ∈ χ.source,
          ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 x, F y = g • χ y) ∧
      (∃ F : BiSusp (Link hsTimeUnit) ≃ₜ HS 2, F (BiSusp.north _) = hsTimeUnit ∧
        F (BiSusp.south _) = -hsTimeUnit ∧ ∀ χ ∈ Δ'.suspAtlas, ∀ x ∈ χ.source,
          ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 x, F y = g • χ y) := by
  obtain ⟨Δ⟩ := (GammaLinkCircle.regular hsTimeUnit).nonempty_devData
  refine ⟨Δ, Δ.smul (gammaHalfTurn minkQ_hsTimeUnit), gammaHalfTurn minkQ_hsTimeUnit,
    GammaP.gammaHalfTurn_ne_one _, rfl, fun h => ?_, Δ.exists_isIso_apices _, Δ.regular_susp,
    (Δ.smul _).regular_susp⟩
  have hEl := Δ.periodic.isCoveringMap.isLocalHomeomorph
  obtain ⟨B, -, hB⟩ := Δ.dev.existsUnique_eq_smul hEl Δ.dev
  have h1 : gammaHalfTurn minkQ_hsTimeUnit = B := hB _ fun s => (congrFun h s).symm
  have h2 : (1 : GammaP hsTimeUnit) = B := hB 1 fun s => (one_smul _ _).symm
  exact GammaP.gammaHalfTurn_ne_one _ (h1.trans h2.symm)

end GX
