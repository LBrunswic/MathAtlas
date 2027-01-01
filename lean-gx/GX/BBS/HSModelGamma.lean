import GX.BBS.HSPosposLeafClosure

/-!
# `W/⟨γ₀⟩` for every hyperbolic `γ₀`, and the surgery of `bbsrem:pospos` at every photon of either de Sitter component, for every parabolic and either side of the cut

Research targets `T-bbs-pospos-gamma-general` (namespace `ModelGamma`), `T-bbs-pospos-general` and
`T-bbs-pospos-other-component` (namespace `PosposRule`) (`roadmap/roadmap.toml`;
`papers/bbs/NOTES-3+1.md` N64 § 5, N71 § 3), for `` `bbsrem:pospos` `` and the proof of
`` `bbsprop:hyphyp` `` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2099–2128, l.2160–2172).
0 `sorry`, standard axioms only.

* **`bbsrem:pospos`** — `colI_v1.tex:2160` — `GX.PosposRule.surgery_every_photon`, with
  `GX.TorusAdjacent.regularTorus` and `GX.ModelGamma.model_gamma` for the surface of l.2162–2166, and
  `GX.HyphypNonPositive.hyphyp_statement_of_record` for the first sentence; readings of DEC-388 (h), DEC-296,
  DEC-297, DEC-316.

> it is the quotient of an interval $I$ of $\R\PP^1$ by a hyperbolic element $\gamma_{0}$, with no fixed
> point inside $I$. (l.2099–2100) […] Hence $T'$ is isometric to the quotient of $W$ by $\gamma_{0}$
> (l.2112) […] Hence the foliation $\cF'_{2}$ admits two compact leaves. These leaves are CCC
> (l.2127–2128)
>
> Pick up a photon $x$ in the past boundary of one of these de Sitter components $T$, […] Cut along $L$,
> and glue back by a parabolic isometry fixing $x$ and $y$. (l.2165–2167)

## Main declarations

`B_a = HS.boost 1 a`; `D_I`, `D_J` the de Sitter regions of the regular HS-torus at `ζ`, over `X > 0` and
`X < 0`; `R_π` the half-turn, `τ` the involution of the torus it induces (`GX.TorusSwap.swap`).

**`ModelGamma`.**
* `IsInterval γ I`: `I ⊆ ∂ℍ²₊ ≅ ℝP¹` nonempty, connected, `γ`-invariant, without fixed point of `γ`.
  `isInterval_iff`: for `γ` hyperbolic, these are the components of the complement of the fixed points;
  `exists_two_intervals`: there are exactly two.
* `conj_Bo_iff`: `γ` is conjugate to `B_ζ`, `ζ > 0`, iff it is hyperbolic and
  `ζ = zeta γ = 2 arcosh (|tr γ| / 2)`. `existsUnique_param`: for `(γ, I)` there is exactly one real `a`
  such that some `A` has `A γ A⁻¹ = B_a` and `A I = arcI` (`GX.TorusAdjacent.arcI`); `|a| = zeta γ`.
* **The sign of `a` cannot be chosen.** `literal_fails`: for `B_{−1}` and `I = arcI` no `ζ > 0` and `A`
  have `A B_{−1} A⁻¹ = B_ζ` and `A arcI = arcI`. `existsUnique_literal`: this form with `ζ > 0` exists for
  exactly one of the two intervals of `γ`. The quotient only sees `⟨γ₀⟩`, so it is not concerned.
* `Datum`: a pair `(γ₀, I)`; `Datum.W`; `tStr D`: `W/⟨γ₀⟩`, the quotient of record (DEC-281) by
  `Subgroup.zpowers γ₀`. `Datum.W_eq_component`: `W` lies between two `γ₀`-invariant isotropic geodesics.
* **`model_gamma`**: `W/⟨γ₀⟩` is HS-isomorphic to `D_I`, by `[σ] ↦ [A σ]`, and to `D_J`, by
  `[σ] ↦ τ [A σ]`, at `ζ = zeta γ₀`. `compactLeaves_tStr`: it has exactly two compact `1`-leaves, each a
  closed causal curve. `model_gamma_instances`: `(B_{−1}, arcI)`; a conjugate of `B_1` by a null rotation.

**`PosposRule`.** `u` a photon of `∂ℍ²₊`, `X(u) ≠ 0`, `x = [−u]`, `y = [u]`; `P u = u`.
* `IsSurgery hζ u s P B i₁ i₂`: the surface `B` is the torus cut along the closed leaf over `u` and glued
  back by `P` applied on the side `F > F(u)` (`s = true`) or `F < F(u)` (`s = false`), off `x`, `y`.
  `IsSurgery.exists_iso`: `(u, s, P)` determines it. `exists_isSurgery`: it exists.
  `isSurgery_surgered`: DEC-296's surface is the case `X(u) > 0`, `s = true`.
* `IsSurgery.other_side`: `P` on one side is `P⁻¹` on the other. `IsSurgery.swap`: `τ` exchanges the two
  components and the two sides. `IsSurgery.iso_of_record`: for `X(u) < 0`, `v = R_π u`,
  `Q = R_π P R_π⁻¹`, the surface is the one of record at `(v, Q)` for `s = false`, at `(v, Q⁻¹)` for
  `s = true`; `lam_inv`: `lam v Q⁻¹ = −lam v Q`.
* `lamAt u s P`: the number `λ` in the four cases. **`IsSurgery.conclusion`** (`Conclusion`, `Completed`),
  for `P` parabolic, on the surgered region `R = cutRegion u i₁ i₂`: a closed causal curve meets `R` iff
  `λ ≥ −tanh(ζ/4)`; `R` is causal for `λ < −tanh(ζ/4)`; and one completed surface, connected and compact, with
  two singular points `x̄`, `ȳ`, the regions, their adjacency along the four circles of photons,
  the two positivities, the count `2`, `1`, `0` of the compact leaves of `𝓕₂` in `R`, and the closure of
  every leaf of `R`, a closed arc from the past circle of `R` to its future circle.
  `surgered_completed`: the same on DEC-296's surface at `(u, P)`, `R = dsBand`, `λ = lam u P`.
* **`surgery_every_photon`**: all this for every photon `x` of the past circle of `D_I` or of `D_J`.
  `photonCircle_inter_K`: the cut removes `y` and `x` from the circles.
* Instances `ζ = 1`: `instance_DI`; `instance_DJ`, one `P` in `D_J` with `λ = −1` on one side, `1` on the other.

## Hypothesis checklist

| paper / roadmap | here |
|---|---|
| « a hyperbolic element `γ₀` » | ✓ every one (`IsHyp`, `tr² > 4`) |
| « an interval `I` […] with no fixed point inside `I` » | ✓ `IsInterval`: `γ₀` acts on `I`, as `I/⟨γ₀⟩` supposes |
| « exactly one `ζ > 0`, by an element that sends `I` to `arcI` » (roadmap) | ⚠ corrected: `A γ₀ A⁻¹ = B_ζ` or `B_ζ⁻¹` |
| « isometric » | ✓ HS-isomorphic, as in `GX.TorusAdjacent` |
| « a photon `x` in the past boundary of one of these de Sitter components » | ✓ every one, both components |
| « a parabolic isometry fixing `x` and `y` » | ✓ every `P` with `P u = u` and `PSL2.IsParabolic` |
| the rule of the glueing | ✓ both, `s` |

## SCOPE (disclosed)

* **(a) Positivity.** The author means `IsPositiveGlue` (OQ-179, DEC-388): `isPositiveGlue_iff`, iff `0 < λ`. So
  the printed « positive way » (l.2168) is `λ > 0`, the « negative way » (l.2169) `λ < 0`, and « sufficiently
  big » is `λ < −tanh(ζ/4)`. `isPositive_iff` is the other convention, iff `λ < 0`.
* **(b) Readings**, those of the strict files: `𝓕₂` is the `1`-isotropic foliation; « closed leaf » is
  « compact leaf »; adjacency is DEC-314 (a); « joins the two boundary components » is DEC-316's.
* **(c) The completed surface** is the one built at `baseU` and `P_λ`, read through an HS-isomorphism; no
  cut chart at `u` is built, and the holonomy of the link is not compared with `P`.
* **(d) Not here**: that `R` is an annulus; surgeries in both components at once (`GX.PosposBoth`). With one
  surgery the other component keeps closed causal curves (`GX.PosposSurvival.hasCCC_otherComponent`, at
  `baseU`): `Conclusion.causal` is about `R`, not about the whole surface.
* **(d′) « Consider a regular HS-surface made of […] »** (l.2162) is read as the choice of one, the torus of
  record at `ζ = zeta γ₀`. By hand, there are others: with a boost `B_t`, `t ∉ ζℤ`, put into one of the gluings
  along the four circles of photons, the holonomy group is `⟨B_ζ, B_t⟩`, which is not conjugate to `⟨B_ζ⟩`.
* **(e) Nothing printed is refuted.**

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSPosposLeafClosure`, `HSPosposSingleAssembly`, `HSPosposNormalisation`, `HSTorusAdjacent`,
`HSTorusSwap`, `PSL2NormalForms`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped MatrixGroups

namespace GX.ModelGamma

open GX.PosposGlue GX.PosposLeaf GX.TorusSwap GX.TorusAdjacent
open GX.PosposNormalisation (Bo Bo_smul_smul Bo_smul_smul' Bo_inv eq_of_F_eq F_Bo_baseU mem_omega)

/-! ## 1. Hyperbolic elements and their intervals on `∂ℍ²₊ ≅ ℝP¹` -/

/-- **`γ ∈ SO₀(1,2)` is hyperbolic**, read in `PSL(2,ℝ)` (`GX.pslEquivLorentz`). -/
def IsHyp (γ : Causal.Flat.lorentz 2) : Prop := PSL2.IsHyperbolic (pslEquivLorentz.symm γ)

/-- **« an interval `I` of `ℝP¹` […] with no fixed point inside `I` »**, on which `γ` acts
(l.2099–2100), read on `∂ℍ²₊ ≅ ℝP¹`. -/
structure IsInterval (γ : Causal.Flat.lorentz 2) (I : Set (HS.piece 2 .bdPlus)) : Prop where
  nonempty : I.Nonempty
  preconnected : IsPreconnected I
  noFix : ∀ u ∈ I, γ • u ≠ u
  invariant : ∀ u, γ • u ∈ I ↔ u ∈ I

variable {γ A : Causal.Flat.lorentz 2} {I : Set (HS.piece 2 .bdPlus)} {a : ℝ}

theorem continuous_smul_bd (A : Causal.Flat.lorentz 2) :
    Continuous fun v : HS.piece 2 .bdPlus => A • v :=
  ((continuous_const_smul A).comp continuous_subtype_val).subtype_mk _

theorem mem_smul_image {u : HS.piece 2 .bdPlus} :
    u ∈ (fun v => A • v) '' I ↔ A⁻¹ • u ∈ I :=
  ⟨by rintro ⟨v, hv, rfl⟩; rwa [inv_smul_smul], fun h => ⟨_, h, smul_inv_smul A u⟩⟩

theorem IsInterval.conj (h : IsInterval γ I) (A : Causal.Flat.lorentz 2) :
    IsInterval (A * γ * A⁻¹) ((fun v => A • v) '' I) where
  nonempty := h.nonempty.image _
  preconnected := h.preconnected.image _ (continuous_smul_bd A).continuousOn
  noFix := by
    rintro _ ⟨u, hu, rfl⟩ he
    simp only [mul_smul, inv_smul_smul] at he
    exact h.noFix u hu (smul_left_cancel A he)
  invariant := fun u => by
    rw [mem_smul_image, mem_smul_image, ← h.invariant (A⁻¹ • u)]
    simp only [mul_smul, inv_smul_smul]

/-- The other arc of `∂ℍ²₊` between `n₊` and `n₋`: the image of `arcI` by `R_π`. -/
theorem mem_rotPi_arcI {u : HS.piece 2 .bdPlus} :
    u ∈ (fun v => rotPi • v) '' arcI ↔ hsTorusX (u : HS 2) < 0 := by
  rw [mem_smul_image, rotPi_inv, mem_arcI, hsTorusX_rotPi_smul_piece, neg_pos]

/-- An interval of `B_a` inside `X > 0` is `arcI`. -/
theorem eq_arcI_of_subset (ha : a ≠ 0) (h : IsInterval (Bo a) I) (hs : I ⊆ arcI) : I = arcI := by
  refine subset_antisymm hs fun v hv => ?_
  obtain ⟨u, hu⟩ := h.nonempty
  have hz : ∀ (n : ℕ) (w : HS.piece 2 .bdPlus), w ∈ I → Bo (n * a) • w ∈ I ∧ Bo (-(n * a)) • w ∈ I := by
    intro n
    induction n with
    | zero => intro w hw; simpa [Bo, boost_one_zero] using hw
    | succ n ih =>
      intro w hw
      constructor
      · have := (h.invariant _).2 (ih w hw).1
        rw [Bo_smul_smul'] at this
        convert this using 3; push_cast; ring
      · refine (h.invariant _).1 ?_
        rw [Bo_smul_smul']
        convert (ih w hw).2 using 3; push_cast; ring
  have hX : ∀ w ∈ I, 0 < hsTorusX (w : HS 2) := fun w hw => mem_arcI.1 (hs hw)
  have hF : ∀ (b : ℝ), hsTorusF ((Bo b • u : HS.piece 2 .bdPlus) : HS 2) =
      hsTorusF (u : HS 2) + 2 * b := fun b => by
    rw [coe_smul_piece]; exact hsTorusF_boost b (mem_omega (hX u hu))
  have hc : ContinuousOn (fun w : HS.piece 2 .bdPlus => hsTorusF (w : HS 2)) I := fun w hw =>
    ((continuousOn_hsTorusF.continuousAt (hsTorusOmega.isOpen.mem_nhds (mem_omega (hX w hw)))).comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  have hoc := (h.preconnected.image _ hc).ordConnected
  obtain ⟨n, hn⟩ := exists_nat_gt (|hsTorusF (v : HS 2) - hsTorusF (u : HS 2)| / |a|)
  rw [div_lt_iff₀ (abs_pos.2 ha)] at hn
  have h1 := hoc.uIcc_subset ⟨_, (hz n u hu).1, rfl⟩ ⟨_, (hz n u hu).2, rfl⟩
  have h2 : hsTorusF (v : HS 2) ∈ uIcc (hsTorusF ((Bo (n * a) • u : HS.piece 2 .bdPlus) : HS 2))
      (hsTorusF ((Bo (-(n * a)) • u : HS.piece 2 .bdPlus) : HS 2)) := by
    rw [hF, hF, mem_uIcc]
    have h3 := abs_lt.1 hn
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    rcases abs_cases a with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4] at h3
    · right; constructor <;> nlinarith
    · left; constructor <;> nlinarith
  obtain ⟨w, hw, he⟩ := h1 h2
  rwa [← eq_of_F_eq (hX w hw) (mem_arcI.1 hv) he]

theorem X_ne_zero_of_not_fixed (ha : a ≠ 0) {u : HS.piece 2 .bdPlus} :
    Bo a • u ≠ u ↔ hsTorusX (u : HS 2) ≠ 0 := by
  rw [ne_eq, boost_fixed_iff ha, ← hsTorusX_eq_zero_iff]

/-- **The intervals of `B_a`, `a ≠ 0`**, are the two arcs between its fixed points. -/
theorem isInterval_Bo_iff (ha : a ≠ 0) :
    IsInterval (Bo a) I ↔ I = arcI ∨ I = (fun v => rotPi • v) '' arcI := by
  have hI : ∀ b : ℝ, b ≠ 0 → IsInterval (Bo b) arcI := fun b hb => by
    refine ⟨⟨baseU, mem_arcI.2 hsTorusX_baseU⟩, isPreconnected_connectedComponentIn,
      fun u hu => (X_ne_zero_of_not_fixed hb).2 (mem_arcI.1 hu).ne', fun u => ?_⟩
    rw [mem_arcI, mem_arcI, coe_smul_piece]
    exact PosposNormalisation.X_Bo_pos_iff b (bdPlus_mem_closedDS u)
  have hR : ∀ b : ℝ, rotPi * Bo b * rotPi⁻¹ = Bo (-b) := fun b => by
    rw [rotPi_conj_boost]; exact (boost_one_neg b).symm
  constructor
  · intro h
    have hX : Continuous fun u : HS.piece 2 .bdPlus => hsTorusX (u : HS 2) :=
      continuous_hsTorusX.comp continuous_subtype_val
    have hsub : I ⊆ {u | 0 < hsTorusX (u : HS 2)} ∪ {u | hsTorusX (u : HS 2) < 0} := fun u hu =>
      (lt_or_gt_of_ne ((X_ne_zero_of_not_fixed ha).1 (h.noFix u hu))).symm
    rcases h.preconnected.subset_or_subset (isOpen_lt continuous_const hX)
      (isOpen_lt hX continuous_const) (Set.disjoint_left.2 fun v h h' =>
        lt_asymm (show 0 < hsTorusX (v : HS 2) from h) h')
      hsub with hs | hs
    · exact Or.inl (eq_arcI_of_subset ha h fun u hu => mem_arcI.2 (hs hu))
    · right
      have h' := h.conj rotPi
      rw [hR] at h'
      have := eq_arcI_of_subset (neg_ne_zero.2 ha) h' (by
        rintro _ ⟨u, hu, rfl⟩
        rw [mem_arcI, hsTorusX_rotPi_smul_piece]
        exact neg_pos.2 (hs hu))
      rw [← this, image_image]
      simp only [← mul_smul, rotPi_mul_self, one_smul, image_id']
  · rintro (rfl | rfl)
    · exact hI a ha
    · have := (hI (-a) (neg_ne_zero.2 ha)).conj rotPi
      rwa [hR, neg_neg] at this

/-! ## 2. The normal form -/

theorem symm_Bo (a : ℝ) : pslEquivLorentz.symm (Bo a) = pslMk (boostSL1 a) := by
  rw [MulEquiv.symm_apply_eq, pslEquivLorentz_mk, spinLorentz_boostSL1]

theorem trSq_Bo (a : ℝ) : PSL2.trSq (pslEquivLorentz.symm (Bo a)) = 4 * Real.cosh (a / 2) ^ 2 := by
  rw [symm_Bo, PSL2.trSq_mk]
  simp [boostSL1, Matrix.trace_fin_two_of]
  ring

theorem isHyp_Bo_iff : IsHyp (Bo a) ↔ a ≠ 0 := by
  rw [IsHyp, PSL2.IsHyperbolic, trSq_Bo]
  have h1 := Real.one_le_cosh (a / 2)
  constructor
  · rintro h rfl; simp at h
  · intro h
    have := Real.one_lt_cosh.2 (div_ne_zero h two_ne_zero)
    nlinarith

theorem trSq_conj' (A γ : Causal.Flat.lorentz 2) :
    PSL2.trSq (pslEquivLorentz.symm (A * γ * A⁻¹)) = PSL2.trSq (pslEquivLorentz.symm γ) := by
  rw [map_mul, map_mul, map_inv, PSL2.trSq_conj]

theorem isHyp_conj_iff (A γ : Causal.Flat.lorentz 2) : IsHyp (A * γ * A⁻¹) ↔ IsHyp γ := by
  rw [IsHyp, IsHyp, PSL2.IsHyperbolic, PSL2.IsHyperbolic, trSq_conj']

/-- Two boosts `B_a`, `B_b` with the same `tr²` have `|a| = |b|`. -/
theorem abs_eq_of_conj {b : ℝ} (h : A * Bo a * A⁻¹ = Bo b) : |a| = |b| := by
  have h1 := trSq_conj' A (Bo a)
  rw [h, trSq_Bo, trSq_Bo] at h1
  have h2 : Real.cosh (b / 2) = Real.cosh (a / 2) := by
    have := Real.cosh_pos (b / 2); have := Real.cosh_pos (a / 2)
    nlinarith
  have h3 := (Real.cosh_abs (b / 2)).trans (h2.trans (Real.cosh_abs (a / 2)).symm)
  have h4 := Real.cosh_strictMonoOn.injOn (abs_nonneg (b / 2)) (abs_nonneg (a / 2)) h3
  rw [abs_div, abs_div] at h4
  have : |(2 : ℝ)| = 2 := abs_two
  rw [this] at h4
  linarith

/-- **Every hyperbolic `γ` is conjugate to `B_ζ` for some `ζ > 0`.** -/
theorem exists_conj_Bo (h : IsHyp γ) : ∃ ζ > 0, ∃ A, A * γ * A⁻¹ = Bo ζ := by
  have h4 : 4 < PSL2.trSq (pslEquivLorentz.symm γ) := h
  set t := PSL2.trSq (pslEquivLorentz.symm γ) with ht
  have hs : 1 < √t / 2 := by
    have : (2 : ℝ) < √t := Real.lt_sqrt_of_sq_lt (by linarith)
    linarith
  set ζ := 2 * Real.arcosh (√t / 2) with hζ
  have hζ0 : 0 < ζ := mul_pos two_pos (Real.arcosh_pos hs)
  have htr : PSL2.trSq (pslEquivLorentz.symm (Bo ζ)) = t := by
    rw [trSq_Bo, hζ, mul_div_cancel_left₀ _ two_ne_zero, Real.cosh_arcosh hs.le, div_pow,
      Real.sq_sqrt (by linarith)]
    ring
  obtain ⟨c, hc⟩ := PSL2.IsHyperbolic.exists_conj_of_trSq_eq h
    ((isHyp_Bo_iff (a := ζ)).2 hζ0.ne') (ht.symm.trans htr.symm)
  refine ⟨ζ, hζ0, pslEquivLorentz c, pslEquivLorentz.symm.injective ?_⟩
  rw [hc, map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply]

/-- **An element that conjugates `B_a` to `B_a⁻¹`, `a ≠ 0`, exchanges the two arcs.** -/
theorem X_neg_of_conj_inv (ha : a ≠ 0) (h : A * Bo a * A⁻¹ = Bo (-a)) :
    hsTorusX ((A • baseU : HS.piece 2 .bdPlus) : HS 2) < 0 := by
  obtain ⟨c, hc⟩ := pslMk_surjective (pslEquivLorentz.symm A)
  have hA : A = spinLorentz c := by rw [← pslEquivLorentz_mk, hc, MulEquiv.apply_symm_apply]
  have h0 : A * Bo a = Bo (-a) * A := by rw [← h]; group
  have h1 : pslMk (c * boostSL1 a) = pslMk (boostSL1 (-a) * c) := by
    apply pslEquivLorentz.injective
    rw [pslEquivLorentz_mk, pslEquivLorentz_mk, map_mul, map_mul, spinLorentz_boostSL1,
      spinLorentz_boostSL1, ← hA]
    exact h0
  have hdet := c.2
  rw [Matrix.det_fin_two] at hdet
  set p := (c : Matrix (Fin 2) (Fin 2) ℝ) 0 0 with hp
  set q := (c : Matrix (Fin 2) (Fin 2) ℝ) 0 1 with hq
  set r := (c : Matrix (Fin 2) (Fin 2) ℝ) 1 0 with hr
  set s := (c : Matrix (Fin 2) (Fin 2) ℝ) 1 1 with hs
  have hS : Real.sinh (a / 2) ≠ 0 := by
    rw [ne_eq, Real.sinh_eq_zero]; exact div_ne_zero ha two_ne_zero
  have hC := Real.cosh_pos (a / 2)
  have hCS := Real.cosh_sq_sub_sinh_sq (a / 2)
  set S := Real.sinh (a / 2) with hSd
  set C := Real.cosh (a / 2) with hCd
  obtain ⟨ρ, hρ, hc'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (pslMk_eq_pslMk_iff.1 h1)
  have h2 : (boostSL1 (-a) * c : SL(2, ℝ)) =
      (c * boostSL1 a) * ((c * boostSL1 a)⁻¹ * (boostSL1 (-a) * c)) := by group
  have h3 := congrArg (fun g : SL(2, ℝ) => (g : Matrix (Fin 2) (Fin 2) ℝ)) h2
  simp only [Matrix.SpecialLinearGroup.coe_mul _ ((c * boostSL1 a)⁻¹ * (boostSL1 (-a) * c)),
    ← hc'] at h3
  have hn : (-a) / 2 = -(a / 2) := by ring
  have e00 := congrFun (congrFun h3 0) 0
  have e01 := congrFun (congrFun h3 0) 1
  have e10 := congrFun (congrFun h3 1) 0
  have e11 := congrFun (congrFun h3 1) 1
  simp [boostSL1, Matrix.mul_apply, Fin.sum_univ_two, hn, ← hp, ← hq, ← hr, ← hs, ← hSd, ← hCd]
    at e00 e01 e10 e11
  have key : r = -q ∧ s = -p := by
    have hρ' : (ρ - 1) * (ρ + 1) = 0 := by
      have : ρ ^ 2 = 1 := by simpa using hρ
      linear_combination this
    rcases mul_eq_zero.1 hρ' with h | h
    · obtain rfl : ρ = 1 := by linarith
      exact ⟨mul_left_cancel₀ hS (by linarith), mul_left_cancel₀ hS (by linarith)⟩
    · obtain rfl : ρ = -1 := by linarith
      exfalso
      have k1 : s = -p := mul_left_cancel₀ hC.ne' (by linarith)
      have k2 : r = -q := mul_left_cancel₀ hC.ne' (by linarith)
      rw [k2] at e00
      rw [k1] at e01
      have k3 : C * p = -(S * q) := by linarith
      have k4 : C * q = -(S * p) := by linarith
      have hp0 : p = 0 := by linear_combination C * k3 - S * k4 - p * hCS
      have hq0 : q = 0 := by linear_combination C * k4 - S * k3 - q * hCS
      rw [hp0, hq0] at hdet
      norm_num at hdet
  obtain ⟨k1, k2⟩ := key
  have hre : (A • baseU : HS.piece 2 .bdPlus) = rp1ToBdPlus (c • (1 : RP1)) := by
    apply Subtype.ext
    rw [coe_smul_piece, hA]
    exact spinLorentz_smul_rp1ToBdPlus c 1
  have h1' : (1 : RP1) = RP1.mk 1 := by
    apply Circle.ext; rw [RP1.coe_mk one_ne_zero]; simp
  have hz : slLin c 1 ≠ 0 := slLin_ne_zero c one_ne_zero
  rw [hre, hsTorusX_rp1ToBdPlus, h1', RP1.sl_smul_mk _ one_ne_zero, RP1.coe_mk hz]
  have hz' : 0 < Complex.normSq (slLin c 1) := Complex.normSq_pos.2 hz
  rw [Complex.div_re, Complex.normSq_conj, Complex.conj_re, Complex.conj_im, ← add_div]
  refine div_neg_of_neg_of_pos ?_ hz'
  rw [slLin_apply]
  simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero, ← hp, ← hr]
  rw [k1, k2] at hdet
  rw [k1]
  nlinarith

/-- **The normal form of `(γ, I)`.** For `γ` hyperbolic and `I` an interval of `γ`, there is exactly
one real `a` such that some `A ∈ SO₀(1,2)` conjugates `γ` to `B_a` and carries `I` onto `arcI`; it is
not `0`. -/
theorem existsUnique_param (hγ : IsHyp γ) (hI : IsInterval γ I) :
    ∃! a : ℝ, ∃ A : Causal.Flat.lorentz 2, A * γ * A⁻¹ = Bo a ∧ (fun v => A • v) '' I = arcI := by
  obtain ⟨ζ, hζ, A, hA⟩ := exists_conj_Bo hγ
  have hex : ∃ a : ℝ, ∃ A : Causal.Flat.lorentz 2, A * γ * A⁻¹ = Bo a ∧
      (fun v => A • v) '' I = arcI := by
    have h := hI.conj A
    rw [hA] at h
    rcases (isInterval_Bo_iff hζ.ne').1 h with h | h
    · exact ⟨ζ, A, hA, h⟩
    · refine ⟨-ζ, rotPi * A, ?_, ?_⟩
      · calc rotPi * A * γ * (rotPi * A)⁻¹ = rotPi * (A * γ * A⁻¹) * rotPi⁻¹ := by group
          _ = _ := by rw [hA, rotPi_conj_boost]; exact (boost_one_neg ζ).symm
      · have : (fun v : HS.piece 2 .bdPlus => (rotPi * A) • v) '' I =
            (fun v => rotPi • v) '' ((fun v => A • v) '' I) := by
          rw [image_image]; simp only [mul_smul]
        rw [this, h, image_image]
        simp only [← mul_smul, rotPi_mul_self, one_smul, image_id']
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ha, ?_⟩
  rintro b ⟨B, hB, hBI⟩
  obtain ⟨A, hA, hAI⟩ := ha
  have ha0 : a ≠ 0 := isHyp_Bo_iff.1 (by rw [← hA]; exact (isHyp_conj_iff A γ).2 hγ)
  have hC : (B * A⁻¹) * Bo a * (B * A⁻¹)⁻¹ = Bo b := by rw [← hA, ← hB]; group
  rcases abs_eq_abs.1 (abs_eq_of_conj hC) with h | h
  · exact h.symm
  · exfalso
    have h1 := X_neg_of_conj_inv ha0 (by rw [hC, h, neg_neg])
    have h2 : (B * A⁻¹) • baseU ∈ arcI := by
      have h3 : baseU ∈ (fun v => A • v) '' I := hAI ▸ mem_arcI.2 hsTorusX_baseU
      rw [← hBI, mul_smul]
      exact ⟨_, mem_smul_image.1 h3, rfl⟩
    exact lt_asymm h1 (mem_arcI.1 h2)

/-! ## 3. The model `T′ = W/⟨γ₀⟩` of l.2099–2112, for every hyperbolic `γ₀` and every `I` -/

/-- **`(γ₀, I)`** (l.2099–2100): `γ₀ ∈ SO₀(1,2)` hyperbolic, `I ⊆ ∂ℍ²₊ ≅ ℝP¹` an interval on which
`γ₀` acts without fixed point. -/
structure Datum where
  /-- the hyperbolic element `γ₀` -/
  γ : Causal.Flat.lorentz 2
  /-- the interval `I` -/
  I : Set (HS.piece 2 .bdPlus)
  hyp : IsHyp γ
  int : IsInterval γ I

/-- The points of `dS² ≅ ℝP¹ × ℝP¹ ∖ 𝔇` (`GX.dsLabelHomeo`) with first component in `I`. -/
def domSet (I : Set (HS.piece 2 .bdPlus)) : Set (HS 2) :=
  {σ | ∃ h : σ ∈ HS.piece 2 .deSitter, (dsLabelHomeo ⟨σ, h⟩).1.1 ∈ I}

theorem domSet_arcI : domSet arcI = domW := rfl

theorem label_smul (A : Causal.Flat.lorentz 2) {σ : HS 2} (h : σ ∈ HS.piece 2 .deSitter)
    (h' : A • σ ∈ HS.piece 2 .deSitter) :
    (dsLabelHomeo ⟨A • σ, h'⟩).1.1 = A • (dsLabelHomeo ⟨σ, h⟩).1.1 :=
  congrArg Prod.fst (dsLabelHomeo_smul A ⟨σ, h⟩)

/-- **`A W(I) = W(A I)`.** -/
theorem smul_mem_domSet_iff (A : Causal.Flat.lorentz 2) {σ : HS 2} :
    A • σ ∈ domSet ((fun v => A • v) '' I) ↔ σ ∈ domSet I := by
  constructor
  · rintro ⟨h, hl⟩
    have h' := (HS.smul_mem_piece_iff A).1 h
    rw [label_smul A h' h, mem_smul_image, inv_smul_smul] at hl
    exact ⟨h', hl⟩
  · rintro ⟨h, hl⟩
    have h' := (HS.smul_mem_piece_iff A).2 h
    exact ⟨h', by rw [label_smul A h h', mem_smul_image, inv_smul_smul]; exact hl⟩

/-- **`(a, A)` is a normal form of `(γ₀, I)`**: `A γ₀ A⁻¹ = B_a` and `A I = arcI`. -/
structure IsNormal (D : Datum) (a : ℝ) (A : Causal.Flat.lorentz 2) : Prop where
  conj : A * D.γ * A⁻¹ = Bo a
  image : (fun v => A • v) '' D.I = arcI

theorem exists_isNormal (D : Datum) : ∃ a A, IsNormal D a A := by
  obtain ⟨a, ⟨A, h1, h2⟩, -⟩ := existsUnique_param D.hyp D.int
  exact ⟨a, A, h1, h2⟩

variable {D : Datum}

theorem IsNormal.ne_zero (N : IsNormal D a A) : a ≠ 0 :=
  isHyp_Bo_iff.1 (by rw [← N.conj]; exact (isHyp_conj_iff A D.γ).2 D.hyp)

theorem IsNormal.abs_pos (N : IsNormal D a A) : 0 < |a| := _root_.abs_pos.2 N.ne_zero

/-- `A W(I) = W(arcI)`. -/
theorem IsNormal.smul_mem_domW_iff (N : IsNormal D a A) {σ : HS 2} :
    A • σ ∈ domW ↔ σ ∈ domSet D.I := by
  show A • σ ∈ domSet arcI ↔ _
  rw [← N.image, smul_mem_domSet_iff]

theorem isOpen_domSet (D : Datum) : IsOpen (domSet D.I) := by
  obtain ⟨a, A, N⟩ := exists_isNormal D
  have : domSet D.I = (fun σ => A • σ) ⁻¹' domW := Set.ext fun σ => N.smul_mem_domW_iff.symm
  rw [this]
  exact domW.isOpen.preimage (continuous_const_smul A)

/-- **The domain `W`** (l.2110–2112) of `(γ₀, I)`: the points of `dS² ≅ ℝP¹ × ℝP¹ ∖ 𝔇` « with first
component in the interval `I` ». -/
def Datum.W (D : Datum) : Opens (HS 2) := ⟨domSet D.I, isOpen_domSet D⟩

theorem Bo_zpow (a : ℝ) (n : ℤ) : Bo a ^ n = Bo (n * a) := by
  have hn : ∀ n : ℕ, Bo a ^ n = Bo (n * a) := fun n => by
    induction n with
    | zero => simp [Bo, boost_one_zero]
    | succ n ih => rw [pow_succ, ih, ← boost_one_add]; congr 1; push_cast; ring
  cases n with
  | ofNat n => simpa using hn n
  | negSucc n =>
    rw [zpow_negSucc, hn, Bo_inv]; congr 1; push_cast; ring

/-- **`A ⟨γ₀⟩ A⁻¹ = ⟨B_{|a|}⟩`.** -/
theorem IsNormal.zpowers (N : IsNormal D a A) :
    (∀ g ∈ Subgroup.zpowers D.γ, ∃ m : ℤ, A * g * A⁻¹ = Bo (m * |a|)) ∧
      ∀ m : ℤ, ∃ g ∈ Subgroup.zpowers D.γ, A * g * A⁻¹ = Bo (m * |a|) := by
  have h : ∀ n : ℤ, A * D.γ ^ n * A⁻¹ = Bo (n * a) := fun n => by
    rw [← conj_zpow, N.conj, Bo_zpow]
  rcases abs_choice a with ha | ha
  · refine ⟨fun g ⟨n, hn⟩ => ⟨n, ?_⟩, fun m => ⟨_, ⟨m, rfl⟩, ?_⟩⟩
    · rw [ha, ← h, ← hn]
    · rw [ha]; exact h m
  · refine ⟨fun g ⟨n, hn⟩ => ⟨-n, ?_⟩, fun m => ⟨_, ⟨-m, rfl⟩, ?_⟩⟩
    · rw [ha, show ((-n : ℤ) : ℝ) * -a = n * a by push_cast; ring, ← h, ← hn]
    · rw [ha, show (m : ℝ) * -a = ((-m : ℤ) : ℝ) * a by push_cast; ring]; exact h (-m)

/-- `W` is invariant under `⟨γ₀⟩`. -/
theorem Datum.zpow_smul_mem (D : Datum) (g : Subgroup.zpowers D.γ) {σ : HS 2} (h : σ ∈ D.W) :
    (g : Causal.Flat.lorentz 2) • σ ∈ D.W := by
  obtain ⟨a, A, N⟩ := exists_isNormal D
  obtain ⟨m, hm⟩ := N.zpowers.1 g g.2
  refine N.smul_mem_domW_iff.1 ?_
  have h1 := smul_mem_domW (m * |a|) (N.smul_mem_domW_iff.2 h)
  rw [show HS.boost (1 : Fin 2) (m * |a|) = A * g * A⁻¹ from hm.symm, mul_smul, mul_smul,
    inv_smul_smul] at h1
  exact h1

/-- `W` as a space on which `⟨γ₀⟩` acts. -/
def WS (D : Datum) : Type := D.W

namespace WS

instance : TopologicalSpace (WS D) := inferInstanceAs (TopologicalSpace D.W)

/-- The point of `HS²` under a point of `W`. -/
def val (w : WS D) : HS 2 := Subtype.val (p := (· ∈ D.W)) w

theorem val_mem (w : WS D) : w.val ∈ D.W := Subtype.prop w

theorem ext {v w : WS D} (h : v.val = w.val) : v = w := Subtype.ext h

theorem continuous_val : Continuous (val : WS D → HS 2) := continuous_subtype_val

/-- **The group `⟨γ₀⟩ ⊆ SO₀(1,2)` acting on `W`.** -/
instance mulAction : MulAction (Subgroup.zpowers D.γ) (WS D) where
  smul g w := (⟨(g : Causal.Flat.lorentz 2) • w.val, D.zpow_smul_mem g w.val_mem⟩ : D.W)
  one_smul w := ext (one_smul (Causal.Flat.lorentz 2) w.val)
  mul_smul g h w := ext (mul_smul (g : Causal.Flat.lorentz 2) h w.val)

theorem val_smul (g : Subgroup.zpowers D.γ) (w : WS D) :
    (g • w).val = (g : Causal.Flat.lorentz 2) • w.val := rfl

instance : ContinuousConstSMul (Subgroup.zpowers D.γ) (WS D) :=
  ⟨fun _ => Continuous.subtype_mk ((continuous_const_smul _).comp continuous_subtype_val) _⟩

end WS

/-- The HS-structure of `HS²` restricted to `W`. -/
def wStr (D : Datum) : SingularHSStructure (WS D) :=
  (SingularHSStructure.ofHSSurface (HS 2)).restrictTo D.W

theorem wStr_apply {e : OpenPartialHomeomorph (WS D) (HS 2)} (he : e ∈ (wStr D).atlas) (w : WS D) :
    e w = w.val := by
  obtain ⟨e₀, he₀, h, rfl⟩ := he
  rw [SingularHSStructure.mem_atlas_ofHSSurface_hs2.1 he₀]
  rfl

/-- **`σ ↦ A σ`, `W ≃ₜ W(arcI)`.** -/
def IsNormal.wHomeo (N : IsNormal D a A) : WS D ≃ₜ WSpace |a| where
  toFun w := (⟨A • w.val, N.smul_mem_domW_iff.2 w.val_mem⟩ : domW)
  invFun w := (⟨A⁻¹ • w.val, N.smul_mem_domW_iff.1 (by rw [smul_inv_smul]; exact w.val_mem)⟩ : D.W)
  left_inv w := WS.ext (inv_smul_smul A w.val)
  right_inv w := WSpace.ext (smul_inv_smul A w.val)
  continuous_toFun := ((continuous_const_smul A).comp WS.continuous_val).subtype_mk _
  continuous_invFun := ((continuous_const_smul A⁻¹).comp WSpace.continuous_val).subtype_mk _

theorem IsNormal.wHomeo_val (N : IsNormal D a A) (w : WS D) : (N.wHomeo w).val = A • w.val := rfl

/-- The two actions correspond under `σ ↦ A σ`. -/
theorem IsNormal.equivariant (N : IsNormal D a A) :
    (∀ g : Subgroup.zpowers D.γ, ∃ n : Multiplicative ℤ, ∀ w, N.wHomeo (g • w) = n • N.wHomeo w) ∧
      ∀ n : Multiplicative ℤ, ∃ g : Subgroup.zpowers D.γ, ∀ w, N.wHomeo (g • w) = n • N.wHomeo w := by
  have key : ∀ (g : Subgroup.zpowers D.γ) (m : ℤ), A * g * A⁻¹ = Bo (m * |a|) →
      ∀ w, N.wHomeo (g • w) = Multiplicative.ofAdd m • N.wHomeo w := fun g m h w => by
    refine WSpace.ext ?_
    rw [N.wHomeo_val, WS.val_smul, WSpace.val_smul, N.wHomeo_val, toAdd_ofAdd]
    show _ = Bo (m * |a|) • _
    rw [← h, mul_smul, mul_smul, inv_smul_smul]
  refine ⟨fun g => ?_, fun n => ?_⟩
  · obtain ⟨m, hm⟩ := N.zpowers.1 g g.2
    exact ⟨_, key g m hm⟩
  · obtain ⟨g, hg, h⟩ := N.zpowers.2 n.toAdd
    exact ⟨⟨g, hg⟩, key ⟨g, hg⟩ _ h⟩

theorem WS.smul_free (g : Subgroup.zpowers D.γ) (w : WS D) (h : g • w = w) : g = 1 := by
  obtain ⟨a, A, N⟩ := exists_isNormal D
  obtain ⟨m, hm⟩ := N.zpowers.1 g g.2
  have h1 : Multiplicative.ofAdd m • N.wHomeo w = N.wHomeo w := by
    refine WSpace.ext ?_
    rw [WSpace.val_smul, N.wHomeo_val, toAdd_ofAdd]
    show Bo (m * |a|) • _ = _
    rw [← hm, mul_smul, mul_smul, inv_smul_smul, ← WS.val_smul, h]
  have h2 := congrArg Multiplicative.toAdd (WSpace.smul_free N.abs_pos _ _ h1)
  have h3 : m = 0 := h2
  rw [h3, Int.cast_zero, zero_mul, Bo, boost_one_zero] at hm
  exact Subtype.ext (conj_eq_one_iff.1 hm)

theorem isQuotientAction_wStr (D : Datum) :
    (wStr D).IsQuotientAction (Subgroup.zpowers D.γ) := by
  refine ⟨fun g => ⟨fun x _ => Iff.rfl, fun x _ _ e he _ e' he' _ =>
    ⟨(g : Causal.Flat.lorentz 2), Eventually.of_forall fun y => ?_⟩⟩, fun w => ?_,
    fun x _ g hg => WS.smul_free g x hg⟩
  · change e' (g • y) = _ • e y
    rw [wStr_apply he', wStr_apply he, WS.val_smul]
  · obtain ⟨a, A, N⟩ := exists_isNormal D
    obtain ⟨U, hU, h⟩ := WSpace.smul_disc N.abs_pos (N.wHomeo w)
    refine ⟨N.wHomeo ⁻¹' U, N.wHomeo.continuous.continuousAt hU, fun g hg => ?_⟩
    obtain ⟨n, hn⟩ := N.equivariant.1 g
    obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hg
    refine N.wHomeo.injective ?_
    rw [hn]
    refine h n ⟨_, ⟨_, hz, rfl⟩, ?_⟩
    show n • N.wHomeo z ∈ U
    rw [← hn]
    exact hz'

/-- The space `W/⟨γ₀⟩`. -/
abbrev TSpace (D : Datum) : Type := Orbits (Subgroup.zpowers D.γ) (WS D)

/-- **The surface `T′ = W/⟨γ₀⟩`** (l.2112), for every `(γ₀, I)`: the quotient of record (DEC-281). -/
def tStr (D : Datum) : SingularHSStructure (TSpace D) :=
  (wStr D).quotient (Subgroup.zpowers D.γ) (isQuotientAction_wStr D)

@[simp] theorem tStr_sing (D : Datum) : (tStr D).sing = ∅ := by
  have h : (wStr D).sing = ∅ := rfl
  rw [tStr, SingularHSStructure.quotient_sing, h, image_empty]

/-- **An HS-isomorphism that matches the orbits descends to an HS-isomorphism of the quotients.** -/
theorem isIso_descend {M M' Γ Γ' : Type*} [TopologicalSpace M] [TopologicalSpace M'] [Group Γ]
    [Group Γ'] [MulAction Γ M] [MulAction Γ' M'] [ContinuousConstSMul Γ M]
    [ContinuousConstSMul Γ' M'] {B : SingularHSStructure M} {B' : SingularHSStructure M'}
    (h : B.IsQuotientAction Γ) (h' : B'.IsQuotientAction Γ')
    (hf : ∀ (g : Γ) (x : M), g • x = x → g = 1) (hf' : ∀ (g : Γ') (x : M'), g • x = x → g = 1)
    {φ : M ≃ₜ M'} (hφ : B.IsIso B' φ.toOpenPartialHomeomorph) {F : Orbits Γ M ≃ₜ Orbits Γ' M'}
    (hF : ∀ x, F (orbitMk Γ x) = orbitMk Γ' (φ x)) :
    (B.quotient Γ h).IsIso (B'.quotient Γ' h') F.toOpenPartialHomeomorph := by
  refine PosposIso.isIso_of_eventuallyEq fun p _ => ?_
  induction p using Quotient.inductionOn with | _ x =>
  obtain ⟨ψ, hx, hψ, hI⟩ := SingularHSStructure.exists_isIso_quotient_of_free h hf x
  obtain ⟨ψ', hx', hψ', hI'⟩ := SingularHSStructure.exists_isIso_quotient_of_free h' hf' (φ x)
  have hs : ψ.symm (orbitMk Γ x) = x := by
    have := ψ.left_inv hx
    rwa [hψ] at this
  have hp : orbitMk Γ x ∈ ψ.target := by
    have := ψ.map_source hx
    rwa [hψ] at this
  refine ⟨ψ.symm.trans (φ.toOpenPartialHomeomorph.trans ψ'), hI.symm.trans (hφ.trans hI'), ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨hp, ?_⟩
    rw [mem_preimage, OpenPartialHomeomorph.trans_source]
    refine ⟨trivial, ?_⟩
    show φ (ψ.symm (orbitMk Γ x)) ∈ ψ'.source
    rw [hs]
    exact hx'
  · filter_upwards [ψ.open_target.mem_nhds hp] with q hq
    show F q = ψ' (φ (ψ.symm q))
    rw [hψ', ← hF, ← hψ, ψ.right_inv hq]

/-- `W/⟨γ₀⟩ ≃ₜ W(arcI)/⟨B_{|a|}⟩`, `[σ] ↦ [A σ]`. -/
def IsNormal.tHomeo (N : IsNormal D a A) : TSpace D ≃ₜ TPrime |a| where
  toFun := Quotient.lift (fun w => orbitMk (Multiplicative ℤ) (N.wHomeo w)) (by
    rintro v w h
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h
    obtain ⟨n, hn⟩ := N.equivariant.1 g
    have hg' : g • w = v := hg
    show orbitMk (Multiplicative ℤ) (N.wHomeo v) = orbitMk _ (N.wHomeo w)
    rw [← hg', hn, orbitMk_smul])
  invFun := Quotient.lift (fun w => orbitMk (Subgroup.zpowers D.γ) (N.wHomeo.symm w)) (by
    rintro v w h
    obtain ⟨n, hn⟩ := MulAction.orbitRel_apply.1 h
    obtain ⟨g, hg⟩ := N.equivariant.2 n
    have hn' : n • w = v := hn
    show orbitMk (Subgroup.zpowers D.γ) (N.wHomeo.symm v) = orbitMk _ (N.wHomeo.symm w)
    have h2 : N.wHomeo.symm v = g • N.wHomeo.symm w := N.wHomeo.injective (by
      rw [hg, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, hn'])
    rw [h2, orbitMk_smul])
  left_inv p := by
    induction p using Quotient.inductionOn with | _ w =>
    exact congrArg (orbitMk _) (N.wHomeo.symm_apply_apply w)
  right_inv p := by
    induction p using Quotient.inductionOn with | _ w =>
    exact congrArg (orbitMk _) (N.wHomeo.apply_symm_apply w)
  continuous_toFun := (continuous_quot_mk.comp N.wHomeo.continuous).quotient_lift _
  continuous_invFun := (continuous_quot_mk.comp N.wHomeo.symm.continuous).quotient_lift _

theorem IsNormal.tHomeo_mk (N : IsNormal D a A) (w : WS D) :
    N.tHomeo (orbitMk (Subgroup.zpowers D.γ) w) = orbitMk (Multiplicative ℤ) (N.wHomeo w) := rfl

theorem IsNormal.isIso_tHomeo (N : IsNormal D a A) :
    (tStr D).IsIso (tPrime N.abs_pos) N.tHomeo.toOpenPartialHomeomorph := by
  refine isIso_descend (isQuotientAction_wStr D) (isQuotientAction_w N.abs_pos) WS.smul_free
    (WSpace.smul_free N.abs_pos) (φ := N.wHomeo) ⟨fun x _ => Iff.rfl, fun x _ _ e he _ e' he' _ =>
      ⟨A, Eventually.of_forall fun y => ?_⟩⟩ N.tHomeo_mk
  change e' (N.wHomeo y) = A • e y
  rw [wStructure_atlas_apply he', wStr_apply he, N.wHomeo_val]

/-- **`W/⟨γ₀⟩ ≃ₜ D_I`**, `[σ] ↦ [A σ]`, `ζ = |a|`. -/
def IsNormal.homeoI (N : IsNormal D a A) : TSpace D ≃ₜ regionI |a| := N.tHomeo.trans (tPrimeHomeo |a|)

/-- **`W/⟨γ₀⟩ ≃ₜ D_J`**, `[σ] ↦ τ [A σ]`, `ζ = |a|`. -/
def IsNormal.homeoJ (N : IsNormal D a A) : TSpace D ≃ₜ regionJ |a| := N.tHomeo.trans (tPrimeHomeoJ |a|)

theorem toOPH_trans {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X ≃ₜ Y) (g : Y ≃ₜ Z) : (f.trans g).toOpenPartialHomeomorph =
      f.toOpenPartialHomeomorph.trans g.toOpenPartialHomeomorph := by
  ext x <;> simp

theorem IsNormal.isIso_homeoI (N : IsNormal D a A) :
    (tStr D).IsIso ((hsTorusQuotient N.abs_pos).restrictTo (regionI |a|))
      N.homeoI.toOpenPartialHomeomorph := by
  rw [homeoI, toOPH_trans]
  exact N.isIso_tHomeo.trans (isIso_tPrimeHomeo N.abs_pos)

theorem IsNormal.isIso_homeoJ (N : IsNormal D a A) :
    (tStr D).IsIso ((hsTorusQuotient N.abs_pos).restrictTo (regionJ |a|))
      N.homeoJ.toOpenPartialHomeomorph := by
  rw [homeoJ, toOPH_trans]
  exact N.isIso_tHomeo.trans (isIso_tPrimeHomeoJ N.abs_pos)

/-! ## 4. The two intervals, and `W` between two invariant geodesics -/

/-- **A hyperbolic `γ` has exactly two intervals**, open, disjoint, whose union is the complement of
the fixed points of `γ`. -/
theorem exists_two_intervals (hγ : IsHyp γ) : ∃ I₁ I₂ : Set (HS.piece 2 .bdPlus),
    IsOpen I₁ ∧ IsOpen I₂ ∧ Disjoint I₁ I₂ ∧ I₁ ∪ I₂ = {u | γ • u ≠ u} ∧
      ∀ I, IsInterval γ I ↔ I = I₁ ∨ I = I₂ := by
  obtain ⟨ζ, hζ, A, hA⟩ := exists_conj_Bo hγ
  have hX : Continuous fun u : HS.piece 2 .bdPlus => hsTorusX (u : HS 2) :=
    continuous_hsTorusX.comp continuous_subtype_val
  have hγ' : γ = A⁻¹ * Bo ζ * A⁻¹⁻¹ := by rw [← hA]; group
  have h1 : ∀ S : Set (HS.piece 2 .bdPlus),
      (fun v => A • v) ⁻¹' S = (fun v => A⁻¹ • v) '' S := fun S => Set.ext fun u => by
    rw [mem_smul_image, inv_inv, mem_preimage]
  refine ⟨(fun v => A • v) ⁻¹' {u | 0 < hsTorusX (u : HS 2)},
    (fun v => A • v) ⁻¹' {u | hsTorusX (u : HS 2) < 0},
    (isOpen_lt continuous_const hX).preimage (continuous_smul_bd A),
    (isOpen_lt hX continuous_const).preimage (continuous_smul_bd A),
    (Set.disjoint_left.2 fun v h h' =>
      lt_asymm (show 0 < hsTorusX (v : HS 2) from h) h').preimage _, ?_, fun I => ?_⟩
  · ext u
    have h2 : γ • u = u ↔ Bo ζ • A • u = A • u := by
      rw [← hA, mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff]
    rw [← preimage_union, mem_preimage, mem_setOf_eq, ne_eq, h2, ← ne_eq,
      X_ne_zero_of_not_fixed hζ.ne']
    exact ⟨fun h => h.elim (fun h : 0 < hsTorusX _ => h.ne') fun h : hsTorusX _ < 0 => h.ne,
      fun h => (lt_or_gt_of_ne h).symm⟩
  · have e1 : {u : HS.piece 2 .bdPlus | 0 < hsTorusX (u : HS 2)} = arcI :=
      Set.ext fun u => mem_arcI.symm
    have e2 : {u : HS.piece 2 .bdPlus | hsTorusX (u : HS 2) < 0} = (fun v => rotPi • v) '' arcI :=
      Set.ext fun u => mem_rotPi_arcI.symm
    have e3 : ∀ S : Set (HS.piece 2 .bdPlus), (fun v => A • v) '' I = S ↔
        I = (fun v => A • v) ⁻¹' S := fun S => by
      constructor
      · rintro rfl; exact ((MulAction.injective A).preimage_image I).symm
      · rintro rfl; exact (MulAction.surjective A).image_preimage S
    rw [e1, e2, ← e3, ← e3, ← isInterval_Bo_iff hζ.ne']
    refine ⟨fun h => hA ▸ h.conj A, fun h => ?_⟩
    have h2 := h.conj A⁻¹
    rwa [← hγ', ← h1, (MulAction.injective A).preimage_image] at h2

/-- **The intervals of a hyperbolic `γ` are the arcs between its two fixed points**: the components
of the complement of the fixed points. -/
theorem isInterval_iff (hγ : IsHyp γ) : IsInterval γ I ↔
    ∃ u, γ • u ≠ u ∧ I = connectedComponentIn {v | γ • v ≠ v} u := by
  obtain ⟨I₁, I₂, ho₁, ho₂, hd, hU, h⟩ := exists_two_intervals hγ
  have key : ∀ {J J' : Set (HS.piece 2 .bdPlus)}, IsOpen J → IsOpen J' → Disjoint J J' →
      J ∪ J' = {v | γ • v ≠ v} → IsInterval γ J → ∀ u ∈ J,
        J = connectedComponentIn {v | γ • v ≠ v} u := fun hJ hJ' hd hU h u hu => by
    rw [← hU, connectedComponentIn_union_open_left hJ hJ' hd hu,
      h.preconnected.connectedComponentIn hu]
  have k₁ := key ho₁ ho₂ hd hU ((h I₁).2 (Or.inl rfl))
  have k₂ := key ho₂ ho₁ hd.symm (by rw [union_comm]; exact hU) ((h I₂).2 (Or.inr rfl))
  constructor
  · intro hI
    obtain ⟨u, hu⟩ := hI.nonempty
    refine ⟨u, hI.noFix u hu, ?_⟩
    rcases (h I).1 hI with rfl | rfl
    · exact k₁ u hu
    · exact k₂ u hu
  · rintro ⟨u, hu, rfl⟩
    rw [h]
    rcases (hU ▸ hu : u ∈ I₁ ∪ I₂) with h' | h'
    · exact Or.inl (k₁ u h').symm
    · exact Or.inr (k₂ u h').symm

theorem smul_mem_leafOver_iff (A : Causal.Flat.lorentz 2) (u : HS.piece 2 .bdPlus) {σ : HS 2} :
    A • σ ∈ leafOver 1 (one_pow 2) (A • u) ↔ σ ∈ leafOver 1 (one_pow 2) u := by
  have hl : ∀ (n : HS.piece 2 .bdPlus) (σ : HS 2), σ ∈ leafOver 1 (one_pow 2) n ↔
      σ ∈ HS.piece 2 .deSitter ∧ σ ∈ closure (leafOver 1 (one_pow 2) n) := by
    intro n σ
    rw [mem_closure_leafOver_iff]
    exact ⟨fun ⟨h, hd, hι⟩ => ⟨hd, h, hι⟩, fun ⟨hd, h, hι⟩ => ⟨h, hd, hι⟩⟩
  rw [hl, hl, HS.smul_mem_piece_iff, smul_mem_closure_leafOver_iff]

/-- **`W` is « the region in `dS²` bounded by two `γ₀`-invariant isotropic geodesics »**
(l.2111–2112): `γ₀` has exactly two fixed points `n₁`, `n₂` on `∂ℍ²₊`; the leaves over them are
`γ₀`-invariant; `W` is the component of each of its points in `dS²` minus these two leaves. -/
theorem Datum.W_eq_component (D : Datum) : ∃ n₁ n₂ : HS.piece 2 .bdPlus, n₁ ≠ n₂ ∧
    (∀ u, D.γ • u = u ↔ u = n₁ ∨ u = n₂) ∧
    (∀ n ∈ ({n₁, n₂} : Set (HS.piece 2 .bdPlus)), ∀ σ : HS 2,
      D.γ • σ ∈ leafOver 1 (one_pow 2) n ↔ σ ∈ leafOver 1 (one_pow 2) n) ∧
    (D.W : Set (HS 2)).Nonempty ∧ ∀ σ ∈ D.W, (D.W : Set (HS 2)) =
      connectedComponentIn (HS.piece 2 .deSitter \ (leafOver 1 (one_pow 2) n₁ ∪
        leafOver 1 (one_pow 2) n₂)) σ := by
  obtain ⟨a, A, N⟩ := exists_isNormal D
  obtain ⟨-, ⟨τ, hτ⟩, hc⟩ := domW_eq_component a
  have hfix : ∀ u, D.γ • u = u ↔ u = A⁻¹ • hsTorusNPlus ∨ u = A⁻¹ • hsTorusNMinus := fun u => by
    rw [eq_inv_smul_iff, eq_inv_smul_iff, ← boost_fixed_iff N.ne_zero]
    show _ ↔ Bo a • A • u = A • u
    rw [← N.conj, mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff]
  have hW : (D.W : Set (HS 2)) = (Homeomorph.smul A) ⁻¹' domW :=
    Set.ext fun σ => N.smul_mem_domW_iff.symm
  refine ⟨A⁻¹ • hsTorusNPlus, A⁻¹ • hsTorusNMinus, fun h => ?_, hfix, fun n hn σ => ?_,
    ⟨A⁻¹ • τ, N.smul_mem_domW_iff.1 (by rw [smul_inv_smul]; exact hτ)⟩, fun σ hσ => ?_⟩
  · have := congrArg (fun u : HS.piece 2 .bdPlus => (((u : HS 2) : Causal.Minkowski 2)).2 1)
      (smul_left_cancel A⁻¹ h)
    simp at this
    norm_num at this
  · have h := smul_mem_leafOver_iff D.γ n (σ := σ)
    rwa [(hfix n).2 hn] at h
  · have h1 := hc (A • σ) (N.smul_mem_domW_iff.2 hσ)
    have h2 := (Homeomorph.smul A : HS 2 ≃ₜ HS 2).symm.image_connectedComponentIn
      (s := HS.piece 2 .deSitter \ (leafOver 1 (one_pow 2) hsTorusNPlus ∪
        leafOver 1 (one_pow 2) hsTorusNMinus)) (x := A • σ)
      (connectedComponentIn_nonempty_iff.1 (h1 ▸ ⟨τ, hτ⟩))
    rw [← h1] at h2
    have h3 : ∀ S : Set (HS 2), (Homeomorph.smul A : HS 2 ≃ₜ HS 2).symm '' S =
        (Homeomorph.smul A) ⁻¹' S := fun S => (Homeomorph.smul A : HS 2 ≃ₜ HS 2).symm.image_eq_preimage_symm S
    rw [h3, h3, ← hW] at h2
    rw [h2]
    congr 1
    · ext ρ
      have h4 : ∀ n : HS.piece 2 .bdPlus, A • ρ ∈ leafOver 1 (one_pow 2) n ↔
          ρ ∈ leafOver 1 (one_pow 2) (A⁻¹ • n) := fun n => by
        have := smul_mem_leafOver_iff A (A⁻¹ • n) (σ := ρ)
        rwa [smul_inv_smul] at this
      show (A • ρ ∈ HS.piece 2 .deSitter ∧ ¬ (A • ρ ∈ _ ∨ A • ρ ∈ _)) ↔ (_ ∧ ¬ (_ ∨ _))
      rw [h4, h4, HS.smul_mem_piece_iff]
    · exact inv_smul_smul A σ

/-! ## 5. The two compact leaves of `𝓕₂` in `T′` (l.2127–2128) -/

/-- **Leaves under an HS-isomorphism onto a piece `U` that the arcs cannot leave**: the de Sitter
points of the target surface are in `U ⊔ U'`, two disjoint open sets. -/
theorem image_isoFolLeaf_of_piece {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {B : SingularHSStructure M} {B' : SingularHSStructure N} {Φ : OpenPartialHomeomorph M N}
    {ε : ℝ} (hΦ : B.IsIso B' Φ) (hε : ε ^ 2 = 1) (hsrc : Φ.source = univ) {U' : Set N}
    (hU' : IsOpen U') (hd : Disjoint Φ.target U') (hcov : B'.regDeSitter ⊆ Φ.target ∪ U') (x : M) :
    Φ '' B.isoFolLeaf ε x = B'.isoFolLeaf ε (Φ x) := by
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact hΦ.isoLeafRel_map hε hsrc hy
  · have hinv : ∀ y, Φ.symm (Φ y) = y := fun y => Φ.left_inv (hsrc ▸ mem_univ y)
    have step : ∀ p q, B'.IsoArc ε p q → p ∈ Φ.target →
        q ∈ Φ.target ∧ B.IsoLeafRel ε (Φ.symm p) (Φ.symm q) := by
      rintro p q ⟨e, he, hdS, c, a, b, hc, rfl, rfl, hl⟩ hp
      have hsub : c '' uIcc a b ⊆ Φ.target := by
        refine (isPreconnected_uIcc.image c hc).subset_left_of_subset_union Φ.open_target hU' hd
          ?_ ⟨_, ⟨a, left_mem_uIcc, rfl⟩, hp⟩
        rintro _ ⟨t, ht, rfl⟩
        exact hcov ⟨e, he, (hl t ht).1, isoLeaf_subset_deSitter hε hdS (hl t ht).2⟩
      have ht : ∀ t ∈ uIcc a b, c t ∈ Φ.target := fun t ht => hsub ⟨t, ht, rfl⟩
      exact ⟨ht b right_mem_uIcc, hΦ.symm.isoLeafRel_of_arc hε he hc hdS fun t h =>
        ⟨by rw [OpenPartialHomeomorph.symm_source]; exact ht t h, hl t h⟩⟩
    intro w hw
    have hx : Φ x ∈ Φ.target := Φ.map_source (hsrc ▸ mem_univ x)
    have key : w ∈ Φ.target ∧ B.IsoLeafRel ε (Φ.symm (Φ x)) (Φ.symm w) := by
      induction hw with
      | single h => exact step _ _ h hx
      | tail _ h ih =>
        obtain ⟨h1, h2⟩ := step _ _ h ih.1
        exact ⟨h1, SingularHSStructure.isoLeafRel_trans ih.2 h2⟩
    rw [hinv] at key
    exact ⟨_, key.2, Φ.right_inv key.1⟩

/-- `W/⟨γ₀⟩ → D_I ⊆ torus` as an open partial homeomorphism. -/
def IsNormal.inTorus (N : IsNormal D a A) : OpenPartialHomeomorph (TSpace D) (Tor |a|) :=
  haveI : Nonempty (regionI |a|) := ⟨⟨_, _, hsTorusLeafPt_mem_WI N.abs_pos, rfl⟩⟩
  N.homeoI.toOpenPartialHomeomorph.trans ((regionI |a|).openPartialHomeomorphSubtypeCoe inferInstance)

theorem IsNormal.inTorus_apply (N : IsNormal D a A) (p : TSpace D) :
    N.inTorus p = (N.homeoI p : Tor |a|) := rfl

theorem IsNormal.inTorus_spec (N : IsNormal D a A) :
    N.inTorus.source = univ ∧ N.inTorus.target = dsReg |a| true ∧
      (tStr D).IsIso (hsTorusQuotient N.abs_pos) N.inTorus := by
  haveI : Nonempty (regionI |a|) := ⟨⟨_, _, hsTorusLeafPt_mem_WI N.abs_pos, rfl⟩⟩
  refine ⟨?_, ?_, N.isIso_homeoI.trans (SingularHSStructure.isIso_restrictTo _ _ _)⟩
  · simp [inTorus]
  · rw [dsReg_true]; simp [inTorus]; rfl

/-- **« Hence the foliation `𝓕'₂` admits two compact leaves. These leaves are CCC »** (l.2127–2128),
for every `(γ₀, I)`: `T′ = W/⟨γ₀⟩` has exactly two compact `1`-leaves, each the range of a closed
causal curve. -/
theorem compactLeaves_tStr (D : Datum) :
    {L | ∃ p, (tStr D).isoFolLeaf 1 p = L ∧ IsCompact L}.encard = 2 ∧
      ∀ L ∈ {L | ∃ p, (tStr D).isoFolLeaf 1 p = L ∧ IsCompact L},
        ∃ c, (tStr D).IsClosedCausalCurve c ∧ range c = L := by
  obtain ⟨a, A, N⟩ := exists_isNormal D
  obtain ⟨hs, ht, hI⟩ := N.inTorus_spec
  set Φ := N.inTorus
  have hinj : Function.Injective Φ := fun x y h =>
    Φ.injOn (by rw [hs]; trivial) (by rw [hs]; trivial) h
  have hc : Continuous Φ := by rw [← continuousOn_univ, ← hs]; exact Φ.continuousOn
  have hcov : (hsTorusQuotient N.abs_pos).regDeSitter ⊆ Φ.target ∪ dsReg |a| false := by
    rw [ht, show dsReg |a| false = dsReg |a| (!true) from rfl, ← dsPart_eq_union N.abs_pos]
    rw [← SingularHSStructure.regPiece_deSitter]
    exact subset_union_left
  have hleaf := image_isoFolLeaf_of_piece hI (one_pow 2) hs (isOpen_dsReg false)
    (by rw [ht]; exact disjoint_dsReg true) hcov
  have hE : IsEmbedding Φ := (Φ.to_isOpenEmbedding hs).isEmbedding
  have hset : image Φ '' {L | ∃ p, (tStr D).isoFolLeaf 1 p = L ∧ IsCompact L} =
      {L | ∃ p ∈ dsReg |a| true, (hsTorusQuotient N.abs_pos).isoFolLeaf 1 p = L ∧ IsCompact L} := by
    ext L
    constructor
    · rintro ⟨_, ⟨p, rfl, hK⟩, rfl⟩
      exact ⟨Φ p, ht ▸ Φ.map_source (by rw [hs]; trivial), (hleaf p).symm, hK.image hc⟩
    · rintro ⟨q, hq, rfl, hK⟩
      rw [← ht] at hq
      have h := hleaf (Φ.symm q)
      rw [Φ.right_inv hq] at h
      rw [← h] at hK ⊢
      exact ⟨_, ⟨_, rfl, hE.isCompact_iff.2 hK⟩, rfl⟩
  constructor
  · rw [← hinj.image_injective.encard_image, hset]
    exact encard_compactLeaves_torus N.abs_pos true
  · intro L hL
    have h1 : Φ '' L ∈ image Φ '' {L | ∃ p, (tStr D).isoFolLeaf 1 p = L ∧ IsCompact L} :=
      ⟨L, hL, rfl⟩
    rw [hset, (compactLeaves_torus N.abs_pos true).1] at h1
    obtain ⟨c, hc, hr⟩ : ∃ c, (hsTorusQuotient N.abs_pos).IsClosedCausalCurve c ∧
        range c = Φ '' L := by
      rcases h1 with h | h
      · exact ⟨_, (isClosedCausalCurve_loops N.abs_pos true).1, h.symm⟩
      · exact ⟨_, (isClosedCausalCurve_loops N.abs_pos true).2, h.symm⟩
    have hin : ∀ s, c s ∈ Φ.target := fun s => by
      obtain ⟨p, -, h⟩ := hr ▸ mem_range_self s
      rw [← h]; exact Φ.map_source (by rw [hs]; trivial)
    refine ⟨Φ.symm ∘ c, PosposCausal.isClosedCausalCurve_symm_comp hI hs hc hin, ?_⟩
    rw [range_comp, hr, image_image]
    simp only [Φ.left_inv (hs ▸ mem_univ _), image_id']

/-! ## 6. `ζ`, the assembly for every `(γ₀, I)`, and the literal normal form -/

/-- **`ζ(γ) = 2 arcosh (|tr γ| / 2)`**, `tr` the trace in `SL(2,ℝ)`. -/
def zeta (γ : Causal.Flat.lorentz 2) : ℝ :=
  2 * Real.arcosh (√(PSL2.trSq (pslEquivLorentz.symm γ)) / 2)

theorem zeta_eq_abs (h : A * γ * A⁻¹ = Bo a) : zeta γ = |a| := by
  have h1 := trSq_conj' A γ
  rw [h, trSq_Bo] at h1
  rw [zeta, ← h1, show 4 * Real.cosh (a / 2) ^ 2 = (2 * Real.cosh (a / 2)) ^ 2 by ring,
    Real.sqrt_sq (by have := Real.cosh_pos (a / 2); positivity),
    mul_div_cancel_left₀ _ two_ne_zero, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _), abs_div,
    abs_two]
  ring

/-- **`γ₀` is conjugate to `B_ζ` for exactly one `ζ > 0`**, `ζ = 2 arcosh (|tr γ₀| / 2)`; and only
hyperbolic elements are. -/
theorem conj_Bo_iff {ζ : ℝ} (hζ : 0 < ζ) :
    (∃ A, A * γ * A⁻¹ = Bo ζ) ↔ IsHyp γ ∧ ζ = zeta γ := by
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨(isHyp_conj_iff A γ).1 (hA ▸ isHyp_Bo_iff.2 hζ.ne'),
      by rw [zeta_eq_abs hA, abs_of_pos hζ]⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨ζ', h', A, hA⟩ := exists_conj_Bo h
    exact ⟨A, by rw [zeta_eq_abs hA, abs_of_pos h']; exact hA⟩

/-- **The model `T′ = W/⟨γ₀⟩` for every hyperbolic `γ₀` and either interval `I`** (l.2099–2112,
l.2162–2164), with `ζ = 2 arcosh (|tr γ₀| / 2) > 0`: there is `A ∈ SO₀(1,2)` with `A I = arcI` and
`A γ₀ A⁻¹ = B_ζ` or `B_ζ⁻¹`, so `A ⟨γ₀⟩ A⁻¹ = ⟨B_ζ⟩`; `[σ] ↦ [A σ]` is an HS-isomorphism of
`W/⟨γ₀⟩` onto the region `D_I` of the regular HS-torus at `ζ`, and `[σ] ↦ τ [A σ]` one onto `D_J`. -/
theorem model_gamma (D : Datum) : ∃ (ζ : ℝ) (hζ : 0 < ζ) (A : Causal.Flat.lorentz 2)
    (Ψ₁ : TSpace D ≃ₜ regionI ζ) (Ψ₂ : TSpace D ≃ₜ regionJ ζ),
    ζ = zeta D.γ ∧ (A * D.γ * A⁻¹ = Bo ζ ∨ A * D.γ * A⁻¹ = (Bo ζ)⁻¹) ∧
    (fun v => A • v) '' D.I = arcI ∧
    (tStr D).IsIso ((hsTorusQuotient hζ).restrictTo (regionI ζ)) Ψ₁.toOpenPartialHomeomorph ∧
    (tStr D).IsIso ((hsTorusQuotient hζ).restrictTo (regionJ ζ)) Ψ₂.toOpenPartialHomeomorph ∧
    ∀ w : WS D, ∃ h : A • w.val ∈ hsTorusOmega,
      (Ψ₁ (orbitMk (Subgroup.zpowers D.γ) w) : Tor ζ) =
        orbitMk (Multiplicative ℤ) (HSTorus.mk ζ (A • w.val) h) ∧
      (Ψ₂ (orbitMk (Subgroup.zpowers D.γ) w) : Tor ζ) =
        swap (orbitMk (Multiplicative ℤ) (HSTorus.mk ζ (A • w.val) h)) := by
  obtain ⟨a, A, N⟩ := exists_isNormal D
  refine ⟨|a|, N.abs_pos, A, N.homeoI, N.homeoJ, (zeta_eq_abs N.conj).symm, ?_, N.image,
    N.isIso_homeoI, N.isIso_homeoJ, fun w => ⟨(N.wHomeo w).incl.val_mem, rfl, rfl⟩⟩
  rw [N.conj, Bo_inv]
  rcases abs_choice a with h | h
  · left; rw [h]
  · right; rw [h, neg_neg]

/-- **« Conjugate to `B_ζ` with `ζ > 0` by an element that sends `I` to `arcI` » holds for exactly one
of the two intervals of `γ₀`.** For the other one, `A γ₀ A⁻¹ = B_ζ⁻¹`. -/
theorem existsUnique_literal (hγ : IsHyp γ) : ∃! I, IsInterval γ I ∧
    ∃ ζ > 0, ∃ A, A * γ * A⁻¹ = Bo ζ ∧ (fun v => A • v) '' I = arcI := by
  obtain ⟨ζ, hζ, A, hA⟩ := exists_conj_Bo hγ
  have hγ' : γ = A⁻¹ * Bo ζ * A⁻¹⁻¹ := by rw [← hA]; group
  have hback : ∀ (B : Causal.Flat.lorentz 2) (S : Set (HS.piece 2 .bdPlus)),
      (fun v => B • v) '' ((fun v => B⁻¹ • v) '' S) = S := fun B S => by
    rw [image_image]; simp only [smul_inv_smul, image_id']
  refine ⟨(fun v => A⁻¹ • v) '' arcI, ⟨?_, ζ, hζ, A, hA, hback A _⟩, ?_⟩
  · have := ((isInterval_Bo_iff hζ.ne').2 (Or.inl rfl)).conj A⁻¹
    rwa [← hγ'] at this
  · rintro I ⟨hI, ζ', hζ', B, hB, hBI⟩
    have hz : ζ' = ζ := by
      rw [← abs_of_pos hζ, ← abs_of_pos hζ', ← zeta_eq_abs hA, ← zeta_eq_abs hB]
    rw [hz] at hB
    have h1 := hI.conj A
    rw [hA] at h1
    have e : ∀ S, (fun v => A • v) '' I = S → I = (fun v => A⁻¹ • v) '' S := by
      rintro _ rfl
      rw [image_image]; simp only [inv_smul_smul, image_id']
    rcases (isInterval_Bo_iff hζ.ne').1 h1 with h | h
    · exact e _ h
    · exfalso
      have hC : (rotPi * (A * B⁻¹)) * Bo ζ * (rotPi * (A * B⁻¹))⁻¹ = Bo (-ζ) := by
        have h2 : B⁻¹ * Bo ζ * B = γ := by rw [← hB]; group
        calc _ = rotPi * (A * (B⁻¹ * Bo ζ * B) * A⁻¹) * rotPi⁻¹ := by group
          _ = _ := by rw [h2, hA, rotPi_conj_boost]; exact (boost_one_neg ζ).symm
      have h2 := X_neg_of_conj_inv hζ.ne' hC
      have h3 : (A * B⁻¹) • baseU ∈ (fun v => rotPi • v) '' arcI := by
        have h4 : baseU ∈ (fun v => B • v) '' I := hBI ▸ mem_arcI.2 hsTorusX_baseU
        rw [← h, mul_smul]
        exact ⟨_, mem_smul_image.1 h4, rfl⟩
      rw [mem_rotPi_arcI] at h3
      rw [mul_smul, hsTorusX_rotPi_smul_piece] at h2
      linarith

/-! ## 7. Instances -/

/-- `(B_a, arcI)`, `a ≠ 0`. -/
def boDatum (a : ℝ) (ha : a ≠ 0) : Datum :=
  ⟨Bo a, arcI, isHyp_Bo_iff.2 ha, (isInterval_Bo_iff ha).2 (Or.inl rfl)⟩

/-- **`B_{−1}` with `I = arcI` has no literal normal form**: no `ζ > 0` and `A` with
`A B_{−1} A⁻¹ = B_ζ` and `A arcI = arcI`. -/
theorem literal_fails : IsHyp (Bo (-1)) ∧ IsInterval (Bo (-1)) arcI ∧
    ∀ ζ > 0, ∀ A : Causal.Flat.lorentz 2,
      ¬ (A * Bo (-1) * A⁻¹ = Bo ζ ∧ (fun v => A • v) '' arcI = arcI) := by
  have h1 : (-1 : ℝ) ≠ 0 := by norm_num
  have hD := boDatum (-1) h1
  refine ⟨isHyp_Bo_iff.2 h1, (isInterval_Bo_iff h1).2 (Or.inl rfl), fun ζ hζ A h => ?_⟩
  have := (existsUnique_param (isHyp_Bo_iff.2 h1) ((isInterval_Bo_iff h1).2 (Or.inl rfl))).unique
    ⟨A, h⟩ (y₂ := -1) ⟨1, by group, by simp⟩
  linarith

/-- **The conjugate `P B_1 P⁻¹` of `B_1` by the null rotation `P = parab 1`**, with `I = P arcI`. -/
def nullDatum : Datum :=
  ⟨PosposGlue.parab 1 * Bo 1 * (PosposGlue.parab 1)⁻¹, (fun v => PosposGlue.parab 1 • v) '' arcI,
    (isHyp_conj_iff _ _).2 (isHyp_Bo_iff.2 one_ne_zero),
    ((isInterval_Bo_iff one_ne_zero).2 (Or.inl rfl)).conj _⟩

/-- It is no boost `B_b`. -/
theorem nullDatum_ne (b : ℝ) : nullDatum.γ ≠ Bo b := by
  intro h
  have h' : PosposGlue.parab 1 * Bo 1 * (PosposGlue.parab 1)⁻¹ = Bo b := h
  have hfix : PosposGlue.parab 1 • baseU = baseU := Subtype.ext (parab_smul_baseU 1)
  rcases abs_eq_abs.1 (abs_eq_of_conj h') with hb | hb
  · have hpar := (PosposNormalisation.isParabolic_parabAt_iff baseU 1).2 one_ne_zero
    have hP : PosposNormalisation.parabAt baseU 1 = PosposGlue.parab 1 := by
      rw [PosposNormalisation.parabAt, hsTorusF_baseU, zero_div, Bo, boost_one_zero]; group
    rw [hP] at hpar
    have h1 : PosposGlue.parab 1 • Bo 1 • baseU = Bo 1 • baseU := by
      conv_rhs => rw [hb, ← h', mul_smul, mul_smul, inv_smul_eq_iff.2 hfix.symm]
    have h2 := PosposNormalisation.eq_of_parabolic_fixes hsTorusX_baseU (parab_smul_baseU 1) hpar
      (congrArg Subtype.val h1)
    have h3 := (F_Bo_baseU 1).2
    rw [h2, hsTorusF_baseU] at h3
    norm_num at h3
  · have := X_neg_of_conj_inv one_ne_zero (h'.trans (by rw [hb, neg_neg]))
    rw [hfix] at this
    exact lt_asymm this hsTorusX_baseU

/-- **The two instances.** `(B_{−1}, arcI)` and `(P B_1 P⁻¹, P arcI)`: both have `ζ = 1`, and
`W/⟨γ₀⟩` is HS-isomorphic to the region `D_I` of the torus at `ζ = 1`. -/
theorem model_gamma_instances :
    (zeta (Bo (-1)) = 1 ∧ ∃ Ψ : TSpace (boDatum (-1) (by norm_num)) ≃ₜ regionI 1,
      (tStr _).IsIso ((hsTorusQuotient one_pos).restrictTo (regionI 1))
        Ψ.toOpenPartialHomeomorph) ∧
    (zeta nullDatum.γ = 1 ∧ (∀ b, nullDatum.γ ≠ Bo b) ∧ ∃ Ψ : TSpace nullDatum ≃ₜ regionI 1,
      (tStr _).IsIso ((hsTorusQuotient one_pos).restrictTo (regionI 1))
        Ψ.toOpenPartialHomeomorph) := by
  have key : ∀ D : Datum, zeta D.γ = 1 → ∃ Ψ : TSpace D ≃ₜ regionI 1,
      (tStr D).IsIso ((hsTorusQuotient one_pos).restrictTo (regionI 1))
        Ψ.toOpenPartialHomeomorph := fun D hD => by
    obtain ⟨ζ, hζ, A, Ψ, -, h, -, -, hI, -⟩ := model_gamma D
    rw [hD] at h
    subst h
    exact ⟨Ψ, hI⟩
  have h1 : zeta (Bo (-1)) = 1 := by
    rw [zeta_eq_abs (A := 1) (a := -1) (by group)]; norm_num
  have h2 : zeta nullDatum.γ = 1 := by
    rw [zeta_eq_abs (A := (PosposGlue.parab 1)⁻¹) (a := 1) (by show _ * (_ * _ * _) * _ = _; group)]
    norm_num
  exact ⟨⟨h1, key _ h1⟩, h2, nullDatum_ne, key _ h2⟩

end GX.ModelGamma

namespace GX.PosposRule

open GX.PosposGlue GX.PosposLeaf GX.PosposCausal GX.TorusSwap GX.TorusAdjacent
open GX.PosposNormalisation (Bo Bo_smul_smul Bo_smul_smul' Bo_inv eq_Bo_baseU lam lam_spec parabAt
  mem_omega boTor boTorHomeo boT isIso_boTor X_neg)

variable {ζ : ℝ} {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
  {B : SingularHSStructure Y} {B' : SingularHSStructure Y'}

/-! ## 8. Cutting the torus along a closed leaf of `𝓕₁` and glueing back by a parabolic -/

/-- The class in the torus of a point of `Ω`. -/
def cl (ζ : ℝ) {σ : HS 2} (h : σ ∈ hsTorusOmega) : Tor ζ :=
  orbitMk (Multiplicative ℤ) (HSTorus.mk ζ σ h)

theorem cl_congr {σ τ : HS 2} (h : σ = τ) (h₁ : σ ∈ hsTorusOmega) (h₂ : τ ∈ hsTorusOmega) :
    cl ζ h₁ = cl ζ h₂ := by subst h; rfl

/-- **« Cut along `L`, and glue back by a parabolic isometry fixing `x` and `y` »** (l.2167), off `x`
and `y`, as a property of a surface `Y`: `u` is a photon of `∂ℍ²₊` with `X(u) ≠ 0`, `x = [−u]`,
`y = [u]`, `L` the leaf of `𝓕₁` over `u`, `K ζ u = L ∪ {x, y}`; `P ∈ SO₀(1,2)`; `s` says on which side
of `L` the element `P` is applied: `F > F(u)` for `s = true`, `F < F(u)` for `s = false`.
`i₁` embeds the torus minus `K ζ u`; `i₂` embeds an open neighbourhood of the leaf in `dS²`; `Y` is the
disjoint union of the torus minus `K ζ u` and of the leaf; a point `σ` near the leaf is glued to `[σ]`
on one side and to `[P σ]` on the other. -/
structure IsSurgery (hζ : 0 < ζ) (u : HS.piece 2 .bdPlus) (s : Bool) (P : Causal.Flat.lorentz 2)
    (B : SingularHSStructure Y) (i₁ : OpenPartialHomeomorph (Tor ζ) Y)
    (i₂ : OpenPartialHomeomorph (HS 2) Y) : Prop where
  source₁ : i₁.source = (K ζ u)ᶜ
  isIso₁ : (hsTorusQuotient hζ).IsIso B i₁
  leaf_subset : leaf u ⊆ i₂.source
  source₂ : ∀ σ ∈ i₂.source, σ ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX (u : HS 2) * hsTorusX σ
  isIso₂ : (SingularHSStructure.ofHSSurface (HS 2)).IsIso B i₂
  cover : i₁.target ∪ i₂ '' leaf u = univ
  disjoint : Disjoint i₁.target (i₂ '' leaf u)
  glue_id : ∀ σ ∈ i₂.source, hsTorusSgn s * (hsTorusF σ - hsTorusF (u : HS 2)) < 0 →
    ∃ h : σ ∈ hsTorusOmega, cl ζ h ∈ i₁.source ∧ i₂ σ = i₁ (cl ζ h)
  glue_P : ∀ σ ∈ i₂.source, 0 < hsTorusSgn s * (hsTorusF σ - hsTorusF (u : HS 2)) →
    ∃ h : P • σ ∈ hsTorusOmega, cl ζ h ∈ i₁.source ∧ i₂ σ = i₁ (cl ζ h)

theorem sgn_cases (s : Bool) : hsTorusSgn s = 1 ∨ hsTorusSgn s = -1 := by
  cases s <;> simp [hsTorusSgn]

theorem sgn_mul_ne (s : Bool) {t : ℝ} (h : t ≠ 0) :
    hsTorusSgn s * t < 0 ∨ 0 < hsTorusSgn s * t :=
  lt_or_gt_of_ne (mul_ne_zero (by rcases sgn_cases s with h | h <;> rw [h] <;> norm_num) h)

theorem ds_mem_omega {σ : HS 2} (h : σ ∈ HS.piece 2 .deSitter) (hX : hsTorusX σ ≠ 0) :
    σ ∈ hsTorusOmega := (mem_hsTorusOmega_iff_of_mem_closedDS (mem_closedDS_of_mem_deSitter h)).2 hX

theorem bd_mem_omega {u : HS.piece 2 .bdPlus} (hX : hsTorusX (u : HS 2) ≠ 0) :
    (u : HS 2) ∈ hsTorusOmega := (mem_hsTorusOmega_iff_of_mem_closedDS (bdPlus_mem_closedDS u)).2 hX

theorem smul_mem_leaf_iff (A : Causal.Flat.lorentz 2) (u : HS.piece 2 .bdPlus) {σ : HS 2} :
    A • σ ∈ leaf (A • u) ↔ σ ∈ leaf u :=
  ModelGamma.smul_mem_leafOver_iff A u

/-- `GX.PosposGlue.mem_leaf_iff` for both signs of `X(u)`. -/
theorem mem_leaf_iff' {u : HS.piece 2 .bdPlus} (hu : hsTorusX (u : HS 2) ≠ 0) {σ : HS 2} :
    σ ∈ leaf u ↔ σ ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX (u : HS 2) * hsTorusX σ ∧
      hsTorusF σ = hsTorusF (u : HS 2) := by
  rcases lt_or_gt_of_ne hu with h | h
  · have h' : 0 < hsTorusX ((rotPi • u : HS.piece 2 .bdPlus) : HS 2) := by
      rw [hsTorusX_rotPi_smul_piece]; linarith
    rw [← smul_mem_leaf_iff rotPi, PosposGlue.mem_leaf_iff h', HS.smul_mem_piece_iff,
      hsTorusX_rotPi_smul, hsTorusF_rotPi_smul, coe_smul_piece, hsTorusF_rotPi_smul, neg_inj]
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    constructor <;> intro h1 <;> nlinarith
  · rw [PosposGlue.mem_leaf_iff h]
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    exact (mul_pos_iff_of_pos_left h).symm

section Unique

variable {hζ : 0 < ζ} {u : HS.piece 2 .bdPlus} {s : Bool} {P : Causal.Flat.lorentz 2}
  {i₁ : OpenPartialHomeomorph (Tor ζ) Y} {i₂ : OpenPartialHomeomorph (HS 2) Y}
  {i₁' : OpenPartialHomeomorph (Tor ζ) Y'} {i₂' : OpenPartialHomeomorph (HS 2) Y'}

open Classical in
/-- The comparison map of two surgeries. -/
def cmp (i₁ : OpenPartialHomeomorph (Tor ζ) Y) (i₂ : OpenPartialHomeomorph (HS 2) Y)
    (i₁' : OpenPartialHomeomorph (Tor ζ) Y') (i₂' : OpenPartialHomeomorph (HS 2) Y') (y : Y) : Y' :=
  if y ∈ i₁.target then i₁' (i₁.symm y) else i₂' (i₂.symm y)

theorem cmp_i₁ {x : Tor ζ} (hx : x ∈ i₁.source) : cmp i₁ i₂ i₁' i₂' (i₁ x) = i₁' x := by
  rw [cmp, if_pos (i₁.map_source hx), i₁.left_inv hx]

theorem IsSurgery.cmp_leaf (S : IsSurgery hζ u s P B i₁ i₂) {σ : HS 2} (h : σ ∈ leaf u) :
    cmp i₁ i₂ i₁' i₂' (i₂ σ) = i₂' σ := by
  rw [cmp, if_neg fun h' => Set.disjoint_left.1 S.disjoint h' ⟨σ, h, rfl⟩,
    i₂.left_inv (S.leaf_subset h)]

theorem IsSurgery.cases (S : IsSurgery hζ u s P B i₁ i₂) (y : Y) :
    (∃ x ∈ i₁.source, i₁ x = y) ∨ ∃ σ ∈ leaf u, i₂ σ = y := by
  rcases (S.cover ▸ mem_univ y : y ∈ i₁.target ∪ i₂ '' leaf u) with h | h
  · exact Or.inl ⟨_, i₁.map_target h, i₁.right_inv h⟩
  · exact Or.inr h

theorem IsSurgery.cmp_cmp (S : IsSurgery hζ u s P B i₁ i₂) (S' : IsSurgery hζ u s P B' i₁' i₂')
    (y : Y) : cmp i₁' i₂' i₁ i₂ (cmp i₁ i₂ i₁' i₂' y) = y := by
  rcases S.cases y with ⟨x, hx, rfl⟩ | ⟨σ, hσ, rfl⟩
  · rw [cmp_i₁ hx, cmp_i₁ (by rw [S'.source₁, ← S.source₁]; exact hx)]
  · rw [S.cmp_leaf hσ, S'.cmp_leaf hσ]

theorem IsSurgery.cmp_i₂ (hu : hsTorusX (u : HS 2) ≠ 0) (S : IsSurgery hζ u s P B i₁ i₂)
    (S' : IsSurgery hζ u s P B' i₁' i₂') {σ : HS 2} (h : σ ∈ i₂.source) (h' : σ ∈ i₂'.source) :
    cmp i₁ i₂ i₁' i₂' (i₂ σ) = i₂' σ := by
  by_cases hl : σ ∈ leaf u
  · exact S.cmp_leaf hl
  · obtain ⟨hd, hX⟩ := S.source₂ σ h
    have hF : hsTorusF σ - hsTorusF (u : HS 2) ≠ 0 := fun hF =>
      hl ((mem_leaf_iff' hu).2 ⟨hd, hX, sub_eq_zero.1 hF⟩)
    rcases sgn_mul_ne s hF with h1 | h1
    · obtain ⟨_, k1, k2⟩ := S.glue_id σ h h1
      obtain ⟨_, -, k3⟩ := S'.glue_id σ h' h1
      rw [k2, k3, cmp_i₁ k1]
    · obtain ⟨_, k1, k2⟩ := S.glue_P σ h h1
      obtain ⟨_, -, k3⟩ := S'.glue_P σ h' h1
      rw [k2, k3, cmp_i₁ k1]

/-- Near every point, the comparison map is an HS-isomorphism. -/
theorem IsSurgery.cmp_local (hu : hsTorusX (u : HS 2) ≠ 0) (S : IsSurgery hζ u s P B i₁ i₂)
    (S' : IsSurgery hζ u s P B' i₁' i₂') (y : Y) : ∃ φ : OpenPartialHomeomorph Y Y',
      B.IsIso B' φ ∧ y ∈ φ.source ∧ cmp i₁ i₂ i₁' i₂' =ᶠ[𝓝 y] φ := by
  rcases S.cases y with ⟨x, hx, rfl⟩ | ⟨σ, hσ, rfl⟩
  · refine ⟨i₁.symm.trans i₁', S.isIso₁.symm.trans S'.isIso₁, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      refine ⟨i₁.map_source hx, ?_⟩
      rw [mem_preimage, i₁.left_inv hx, S'.source₁, ← S.source₁]
      exact hx
    · filter_upwards [i₁.open_target.mem_nhds (i₁.map_source hx)] with z hz
      rw [cmp, if_pos hz]
      rfl
  · have h1 := S.leaf_subset hσ
    refine ⟨i₂.symm.trans i₂', S.isIso₂.symm.trans S'.isIso₂, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      refine ⟨i₂.map_source h1, ?_⟩
      rw [mem_preimage, i₂.left_inv h1]
      exact S'.leaf_subset hσ
    · have hO : i₂.target ∩ i₂.symm ⁻¹' i₂'.source ∈ 𝓝 (i₂ σ) :=
        (i₂.isOpen_inter_preimage_symm i₂'.open_source).mem_nhds ⟨i₂.map_source h1, by
          rw [mem_preimage, i₂.left_inv h1]; exact S'.leaf_subset hσ⟩
      filter_upwards [hO] with z hz
      have := S.cmp_i₂ hu S' (i₂.map_target hz.1) hz.2
      rw [i₂.right_inv hz.1] at this
      exact this

/-- **The surgered surface is determined by `(u, s, P)`**: two surfaces obtained by cutting along the
closed leaf over `u` and glueing back by `P` on the side `s` are HS-isomorphic, by the identity on the
torus off the cut and on the cut leaf. -/
theorem IsSurgery.exists_iso (hu : hsTorusX (u : HS 2) ≠ 0) (S : IsSurgery hζ u s P B i₁ i₂)
    (S' : IsSurgery hζ u s P B' i₁' i₂') : ∃ Ξ : Y ≃ₜ Y', B.IsIso B' Ξ.toOpenPartialHomeomorph ∧
      (∀ x ∉ K ζ u, Ξ (i₁ x) = i₁' x) ∧ ∀ σ ∈ leaf u, Ξ (i₂ σ) = i₂' σ := by
  let e : Y ≃ Y' := ⟨cmp i₁ i₂ i₁' i₂', cmp i₁' i₂' i₁ i₂, S.cmp_cmp S', S'.cmp_cmp S⟩
  have hc : Continuous e := continuous_iff_continuousAt.2 fun y => by
    obtain ⟨φ, -, hy, h⟩ := S.cmp_local hu S' y
    exact (φ.continuousAt hy).congr h.symm
  have hc' : Continuous e.symm := continuous_iff_continuousAt.2 fun y => by
    obtain ⟨φ, -, hy, h⟩ := S'.cmp_local hu S y
    exact (φ.continuousAt hy).congr h.symm
  refine ⟨⟨e, hc, hc'⟩, PosposIso.isIso_of_eventuallyEq fun y _ => S.cmp_local hu S' y,
    fun x hx => cmp_i₁ (by rw [S.source₁]; exact hx), fun σ hσ => S.cmp_leaf hσ⟩

end Unique

/-! ### The surgery of record -/

section Std

variable (hζ : 0 < ζ) {u : HS.piece 2 .bdPlus} (hu : 0 < hsTorusX (u : HS 2))
  {P : Causal.Flat.lorentz 2} (hP : P • (u : HS 2) = u)

theorem nonempty_M₁ : Nonempty (M₁ (ζ := ζ) hζ hu) :=
  ⟨j₁ hζ hu (P := 1) (Classical.choice (nonempty_W hζ hu 1))⟩

/-- `ι₁` on the torus. -/
def J₁ : OpenPartialHomeomorph (Tor ζ) (Space hζ hu hP) :=
  haveI := nonempty_M₁ hζ hu
  ((M₁ hζ hu).openPartialHomeomorphSubtypeCoe inferInstance).symm.trans (ι₁Hom hζ hu hP)

/-- `ι₂` on `HS²`. -/
def J₂ : OpenPartialHomeomorph (HS 2) (Space hζ hu hP) :=
  haveI := nonempty_V hζ hu hP
  ((V hζ hu hP).openPartialHomeomorphSubtypeCoe inferInstance).symm.trans (ι₂Hom hζ hu hP)

theorem J₁_apply (m : M₁ (ζ := ζ) hζ hu) :
    J₁ hζ hu hP (m : Tor ζ) = Causal.Gluing.ι₁ (j₁ hζ hu) (j₂ hζ hu hP) m := by
  haveI := nonempty_M₁ hζ hu
  have h : ((M₁ hζ hu).openPartialHomeomorphSubtypeCoe inferInstance).symm (m : Tor ζ) = m :=
    ((M₁ hζ hu).openPartialHomeomorphSubtypeCoe inferInstance).left_inv (x := m) (mem_univ _)
  show (ι₁Hom hζ hu hP) (((M₁ hζ hu).openPartialHomeomorphSubtypeCoe _).symm (m : Tor ζ)) = _
  rw [h]
  rfl

theorem J₂_apply (v : V hζ hu hP) :
    J₂ hζ hu hP (v : HS 2) = Causal.Gluing.ι₂ (j₁ hζ hu) (j₂ hζ hu hP) v := by
  haveI := nonempty_V hζ hu hP
  have h : ((V hζ hu hP).openPartialHomeomorphSubtypeCoe inferInstance).symm (v : HS 2) = v :=
    ((V hζ hu hP).openPartialHomeomorphSubtypeCoe inferInstance).left_inv (x := v) (mem_univ _)
  show (ι₂Hom hζ hu hP) (((V hζ hu hP).openPartialHomeomorphSubtypeCoe _).symm (v : HS 2)) = _
  rw [h]
  rfl

theorem J₁_source : (J₁ hζ hu hP).source = (K ζ u)ᶜ := by
  simp [J₁]; rfl

theorem J₂_source : (J₂ hζ hu hP).source = V hζ hu hP := by
  simp [J₂]

theorem J₁_target : (J₁ hζ hu hP).target = range (Causal.Gluing.ι₁ (j₁ hζ hu) (j₂ hζ hu hP)) := by
  rw [← (J₁ hζ hu hP).image_source_eq_target, J₁_source]
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, (J₁_apply hζ hu hP ⟨x, hx⟩).symm⟩
  · rintro ⟨m, rfl⟩; exact ⟨m, m.2, J₁_apply hζ hu hP m⟩

/-- **The surgery of record (DEC-296) is the one with `P` on the side `F > F(u)`**, `X(u) > 0`. -/
theorem isSurgery_surgered :
    IsSurgery hζ u true P (surgered hζ hu hP) (J₁ hζ hu hP) (J₂ hζ hu hP) := by
  haveI := nonempty_V hζ hu hP
  haveI := nonempty_M₁ hζ hu
  have hinj₁ := (isOpenEmbedding_j₁ hζ hu (P := P)).injective
  have hinj₂ := (isOpenEmbedding_opensIncl (W_le_V hζ hu hP)).injective
  have hpt : ∀ w : W ζ u P, J₂ hζ hu hP (w : HS 2) = J₁ hζ hu hP (piQ ζ u P w) := fun w => by
    have h1 := J₂_apply hζ hu hP (j₂ hζ hu hP w)
    have h2 := J₁_apply hζ hu hP (j₁ hζ hu w)
    rw [coe_j₁] at h2
    rw [h2]
    refine Eq.trans ?_ (Causal.Gluing.ι₁_j₁ w).symm
    exact h1
  refine ⟨J₁_source hζ hu hP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (SingularHSStructure.isIso_restrictTo _ _ _).symm.trans (isIso_ι₁Hom hζ hu hP)
  · rw [J₂_source]; exact fun σ h => Or.inl (Or.inr h)
  · rw [J₂_source]
    rintro σ ((h | h) | h)
    · exact ⟨h.1, mul_pos hu h.2.1⟩
    · obtain ⟨h1, h2, -⟩ := (PosposGlue.mem_leaf_iff hu).1 h
      exact ⟨h1, mul_pos hu h2⟩
    · exact ⟨h.1.1, mul_pos hu h.1.2.1⟩
  · exact (SingularHSStructure.isIso_restrictTo _ _ _).symm.trans (isIso_ι₂Hom hζ hu hP)
  · rw [J₁_target]
    refine eq_univ_of_forall fun p => ?_
    rcases Causal.Gluing.exists_ι p with ⟨m, rfl⟩ | ⟨v, rfl⟩
    · exact Or.inl ⟨m, rfl⟩
    · by_cases hv : (v : HS 2) ∈ W ζ u P
      · exact Or.inl ⟨j₁ hζ hu ⟨v, hv⟩, Causal.Gluing.ι₁_j₁ (⟨v, hv⟩ : W ζ u P)⟩
      · exact Or.inr ⟨v, mem_leaf_of_mem_V_notMem_W v.2 hv, J₂_apply hζ hu hP v⟩
  · rw [J₁_target]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨m, rfl⟩ ⟨σ, hσ, h⟩
    have hV : σ ∈ V hζ hu hP := Or.inl (Or.inr hσ)
    rw [show σ = ((⟨σ, hV⟩ : V hζ hu hP) : HS 2) from rfl, J₂_apply] at h
    obtain ⟨w, -, hw⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff hinj₁ hinj₂).1 h.symm
    have : (w : HS 2) = σ := congrArg Subtype.val hw
    exact Set.disjoint_left.1 (leaf_disjoint_W hu ζ P) hσ (this ▸ w.2)
  · intro σ hσ h
    rw [J₂_source] at hσ
    simp only [hsTorusSgn, if_true, one_mul, sub_neg] at h
    have hW : σ ∈ W ζ u P := by
      rcases hσ with (h' | h') | h'
      · exact Or.inl h'
      · exact absurd ((PosposGlue.mem_leaf_iff hu).1 h').2.2 h.ne
      · exact Or.inr h'
    have hq : q ζ u P σ = σ := q_of_notMem_VPlus fun h' => lt_asymm h h'.1.2.2.1
    have hω := (q_spec ⟨σ, hW⟩).1
    rw [hq] at hω
    have he : cl ζ hω = piQ ζ u P ⟨σ, hW⟩ := cl_congr hq.symm hω (q_spec ⟨σ, hW⟩).1
    exact ⟨hω, by rw [J₁_source, he]; exact piQ_notMem_K hζ _, by rw [he]; exact hpt ⟨σ, hW⟩⟩
  · intro σ hσ h
    rw [J₂_source] at hσ
    simp only [hsTorusSgn, if_true, one_mul, sub_pos] at h
    have hW : σ ∈ VPlus ζ u P := by
      rcases hσ with (h' | h') | h'
      · exact absurd h'.2.2.2 (lt_asymm h)
      · exact absurd ((PosposGlue.mem_leaf_iff hu).1 h').2.2 h.ne'
      · exact h'
    have hq : q ζ u P σ = P • σ := q_of_mem_VPlus hW
    have hω := (q_spec (⟨σ, Or.inr hW⟩ : W ζ u P)).1
    rw [hq] at hω
    have he : cl ζ hω = piQ ζ u P ⟨σ, Or.inr hW⟩ :=
      cl_congr hq.symm hω (q_spec (⟨σ, Or.inr hW⟩ : W ζ u P)).1
    exact ⟨hω, by rw [J₁_source, he]; exact piQ_notMem_K hζ _,
      by rw [he]; exact hpt ⟨σ, Or.inr hW⟩⟩

end Std

/-! ### Transport by an automorphism of the torus, and the change of side -/

section Transport

variable {hζ : 0 < ζ} {u : HS.piece 2 .bdPlus} {s : Bool} {P : Causal.Flat.lorentz 2}
  {i₁ : OpenPartialHomeomorph (Tor ζ) Y} {i₂ : OpenPartialHomeomorph (HS 2) Y}

theorem isIso_smul (R : Causal.Flat.lorentz 2) :
    (SingularHSStructure.ofHSSurface (HS 2)).IsIso (SingularHSStructure.ofHSSurface (HS 2))
      (Homeomorph.smul R : HS 2 ≃ₜ HS 2).toOpenPartialHomeomorph := by
  refine ⟨fun x _ => Iff.rfl, fun x _ _ e he _ e' he' _ => ⟨R, Eventually.of_forall fun y => ?_⟩⟩
  rw [SingularHSStructure.mem_atlas_ofHSSurface_hs2] at he he'
  subst he he'
  rfl

/-- **Transport**: a surgery at `(R u, s', R P R⁻¹)` is one at `(u, s, P)`, read through the
automorphism `ρ` of the torus induced by `R`. -/
theorem IsSurgery.pull {R P' : Causal.Flat.lorentz 2} {s' : Bool}
    (S : IsSurgery hζ (R • u) s' P' B i₁ i₂) (hP : ∀ σ : HS 2, P' • R • σ = R • P • σ)
    (ρ : Tor ζ ≃ₜ Tor ζ) (hρ : (hsTorusQuotient hζ).IsIso (hsTorusQuotient hζ)
      ρ.toOpenPartialHomeomorph)
    (hK : ∀ x, ρ x ∈ K ζ (R • u) ↔ x ∈ K ζ u) (hΩ : ∀ {σ : HS 2}, R • σ ∈ hsTorusOmega ↔ σ ∈ hsTorusOmega)
    (hcl : ∀ {σ : HS 2} (h : σ ∈ hsTorusOmega), ρ (cl ζ h) = cl ζ (hΩ.2 h))
    (hX : ∀ {σ : HS 2}, σ ∈ HS.piece 2 .deSitter →
      (0 < hsTorusX ((R • u : HS.piece 2 .bdPlus) : HS 2) * hsTorusX (R • σ) ↔
        0 < hsTorusX (u : HS 2) * hsTorusX σ))
    (hF : ∀ {σ : HS 2}, σ ∈ hsTorusOmega →
      hsTorusSgn s' * (hsTorusF (R • σ) - hsTorusF ((R • u : HS.piece 2 .bdPlus) : HS 2)) =
        hsTorusSgn s * (hsTorusF σ - hsTorusF (u : HS 2))) :
    IsSurgery hζ u s P B (ρ.toOpenPartialHomeomorph.trans i₁)
      ((Homeomorph.smul R : HS 2 ≃ₜ HS 2).toOpenPartialHomeomorph.trans i₂) := by
  have hs₁ : ∀ x, x ∈ (ρ.toOpenPartialHomeomorph.trans i₁).source ↔ ρ x ∈ i₁.source := fun x => by
    simp
  have hs₂ : ∀ σ, σ ∈ ((Homeomorph.smul R : HS 2 ≃ₜ HS 2).toOpenPartialHomeomorph.trans i₂).source ↔
      R • σ ∈ i₂.source := fun σ => by simp
  have himg : ((Homeomorph.smul R : HS 2 ≃ₜ HS 2).toOpenPartialHomeomorph.trans i₂) '' leaf u =
      i₂ '' leaf (R • u) := by
    ext y
    constructor
    · rintro ⟨σ, hσ, rfl⟩; exact ⟨R • σ, (smul_mem_leaf_iff R u).2 hσ, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨R⁻¹ • σ, (smul_mem_leaf_iff R u).1 (by rwa [smul_inv_smul]), ?_⟩
      show i₂ (R • R⁻¹ • σ) = _
      rw [smul_inv_smul]
  have ht : (ρ.toOpenPartialHomeomorph.trans i₁).target = i₁.target := by
    rw [OpenPartialHomeomorph.trans_target]
    exact inter_eq_left.2 fun _ _ => trivial
  have hd : ∀ {σ : HS 2}, R • σ ∈ i₂.source → σ ∈ HS.piece 2 .deSitter ∧
      0 < hsTorusX (u : HS 2) * hsTorusX σ ∧ σ ∈ hsTorusOmega := fun h => by
    obtain ⟨h1, h2⟩ := S.source₂ _ h
    have h1' := (HS.smul_mem_piece_iff R).1 h1
    have h2' := (hX h1').1 h2
    exact ⟨h1', h2', ds_mem_omega h1' (right_ne_zero_of_mul h2'.ne')⟩
  refine ⟨?_, hρ.trans S.isIso₁, fun σ hσ => (hs₂ σ).2 (S.leaf_subset ((smul_mem_leaf_iff R u).2 hσ)),
    fun σ hσ => ⟨(hd ((hs₂ σ).1 hσ)).1, (hd ((hs₂ σ).1 hσ)).2.1⟩, (isIso_smul R).trans S.isIso₂,
    by rw [himg, ht]; exact S.cover, by rw [himg, ht]; exact S.disjoint, fun σ hσ h => ?_,
    fun σ hσ h => ?_⟩
  · ext x
    rw [hs₁, S.source₁, mem_compl_iff, mem_compl_iff, hK]
  · have hσ' := (hs₂ σ).1 hσ
    have hω := (hd hσ').2.2
    obtain ⟨h1, h2, h3⟩ := S.glue_id _ hσ' (by rw [hF hω]; exact h)
    refine ⟨hω, (hs₁ _).2 (by rw [hcl]; exact h2), ?_⟩
    show i₂ (R • σ) = i₁ (ρ (cl ζ hω))
    rw [hcl]; exact h3
  · have hσ' := (hs₂ σ).1 hσ
    have hω := (hd hσ').2.2
    obtain ⟨h1, h2, h3⟩ := S.glue_P _ hσ' (by rw [hF hω]; exact h)
    have h1' : R • P • σ ∈ hsTorusOmega := by rw [← hP]; exact h1
    have hPω : P • σ ∈ hsTorusOmega := hΩ.1 h1'
    have he : cl ζ h1 = ρ (cl ζ hPω) := by
      rw [hcl]; exact cl_congr (hP σ) _ _
    rw [he] at h2 h3
    exact ⟨hPω, (hs₁ _).2 h2, h3⟩

theorem swap_mem_K_iff (u : HS.piece 2 .bdPlus) (x : Tor ζ) :
    swap x ∈ K ζ (rotPi • u) ↔ x ∈ K ζ u := by
  rw [← swap_image_K]
  exact ⟨fun ⟨y, hy, h⟩ => by rwa [← swap_swap x, ← h, swap_swap], fun h => ⟨x, h, rfl⟩⟩

/-- **The involution `τ` of the torus**: a surgery at `(R_π u, s, R_π P R_π⁻¹)` is one at
`(u, !s, P)`, as `F ∘ R_π = −F`. -/
theorem IsSurgery.swap
    (S : IsSurgery hζ (rotPi • u) s (rotPi * P * rotPi⁻¹) B i₁ i₂) :
    IsSurgery hζ u (!s) P B ((swapHomeo ζ).toOpenPartialHomeomorph.trans i₁)
      ((Homeomorph.smul rotPi : HS 2 ≃ₜ HS 2).toOpenPartialHomeomorph.trans i₂) := by
  refine S.pull (fun σ => by rw [mul_smul, mul_smul, inv_smul_smul]) (swapHomeo ζ)
    (isIso_swapIso hζ) (swap_mem_K_iff u) rotPi_smul_mem_hsTorusOmega_iff (fun h => rfl)
    (fun {σ} h => ?_) fun {σ} h => ?_
  · rw [hsTorusX_rotPi_smul_piece, hsTorusX_rotPi_smul, neg_mul_neg]
  · rw [coe_smul_piece, hsTorusF_rotPi_smul, hsTorusF_rotPi_smul, hsTorusSgn_not]; ring

theorem boost_mem_omega_iff (a : ℝ) {σ : HS 2} : Bo a • σ ∈ hsTorusOmega ↔ σ ∈ hsTorusOmega := by
  refine ⟨fun h => ?_, boost_one_smul_mem_hsTorusOmega a⟩
  have := boost_one_smul_mem_hsTorusOmega (-a) h
  rwa [Bo_smul_smul, neg_add_cancel, PosposNormalisation.Bo_zero_smul] at this

/-- **The boosts**: a surgery at `(B_a u, s, B_a P B_a⁻¹)` is one at `(u, s, P)`. -/
theorem IsSurgery.boost {P' : Causal.Flat.lorentz 2} (a : ℝ) (hu : 0 < hsTorusX (u : HS 2))
    (hP : P' = Bo a * P * (Bo a)⁻¹)
    (S : IsSurgery hζ (Bo a • u) s P' B i₁ i₂) :
    IsSurgery hζ u s P B ((boTorHomeo ζ a).toOpenPartialHomeomorph.trans i₁)
      ((Homeomorph.smul (Bo a) : HS 2 ≃ₜ HS 2).toOpenPartialHomeomorph.trans i₂) := by
  have C : PosposNormalisation.IsConj a u P (Bo a • u) (Bo a * P * (Bo a)⁻¹) := ⟨rfl, rfl⟩
  refine S.pull (fun σ => by rw [hP, mul_smul, mul_smul, inv_smul_smul]) (boTorHomeo ζ a)
    (isIso_boTor hζ a) (fun x => C.boTor_mem_K_iff) (boost_mem_omega_iff a) (fun h => rfl)
    (fun {σ} h => ?_) fun {σ} h => ?_
  · have h1 : 0 < hsTorusX ((Bo a • u : HS.piece 2 .bdPlus) : HS 2) := by
      rw [coe_smul_piece]
      exact (PosposNormalisation.X_Bo_pos_iff a (bdPlus_mem_closedDS u)).2 hu
    rw [mul_pos_iff_of_pos_left h1, mul_pos_iff_of_pos_left hu]
    exact PosposNormalisation.X_Bo_pos_iff a (mem_closedDS_of_mem_deSitter h)
  · rw [coe_smul_piece, hsTorusF_boost a h, hsTorusF_boost a (mem_omega hu)]; ring

/-- Near the leaf over `u`, an element `Q` fixing `u` keeps the side of the leaf. -/
theorem exists_side_nhds (hζ : 0 < ζ) (hu : 0 < hsTorusX (u : HS 2)) {Q : Causal.Flat.lorentz 2}
    (hQ : Q • (u : HS 2) = u) : ∃ O : Set (HS 2), IsOpen O ∧ leaf u ⊆ O ∧ ∀ σ ∈ O,
      σ ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX σ ∧
      (hsTorusF (u : HS 2) < hsTorusF (Q • σ) ↔ hsTorusF (u : HS 2) < hsTorusF σ) ∧
      (hsTorusF (Q • σ) < hsTorusF (u : HS 2) ↔ hsTorusF σ < hsTorusF (u : HS 2)) := by
  have hQ' : Q⁻¹ • (u : HS 2) = u := by rw [inv_smul_eq_iff, hQ]
  have hQu : Q • u = u := Subtype.ext hQ
  obtain ⟨δ₁, h1, k1⟩ := side hζ hu hQ
  obtain ⟨δ₂, h2, k2⟩ := side hζ hu hQ'
  set F₀ := hsTorusF (u : HS 2) with hF₀
  refine ⟨strip (F₀ - 1) (F₀ + δ₁) ∩ (fun σ => Q • σ) ⁻¹' strip (F₀ - 1) (F₀ + δ₂),
    (isOpen_strip _ _).inter ((isOpen_strip _ _).preimage (continuous_const_smul Q)), ?_, ?_⟩
  · intro σ hσ
    have h3 : Q • σ ∈ leaf u := by
      have := (smul_mem_leaf_iff Q u).2 hσ
      rwa [hQu] at this
    obtain ⟨a1, a2, a3⟩ := (PosposGlue.mem_leaf_iff hu).1 hσ
    obtain ⟨b1, b2, b3⟩ := (PosposGlue.mem_leaf_iff hu).1 h3
    exact ⟨⟨a1, a2, by linarith, by linarith⟩, b1, b2, by linarith, by linarith⟩
  · rintro σ ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩
    have r1 : F₀ < hsTorusF σ → F₀ < hsTorusF (Q • σ) := fun h => (k1 σ a1 a2 h a4).2.1
    have r2 : F₀ < hsTorusF (Q • σ) → F₀ < hsTorusF σ := fun h => by
      have := (k2 (Q • σ) b1 b2 h b4).2.1
      rwa [inv_smul_smul] at this
    have r3 : hsTorusF (Q • σ) = F₀ ↔ hsTorusF σ = F₀ := by
      have h3 : Q • σ ∈ leaf u ↔ σ ∈ leaf u := by
        have := smul_mem_leaf_iff Q u (σ := σ)
        rwa [hQu] at this
      rw [PosposGlue.mem_leaf_iff hu, PosposGlue.mem_leaf_iff hu] at h3
      exact ⟨fun h => (h3.1 ⟨b1, b2, h⟩).2.2, fun h => (h3.2 ⟨a1, a2, h⟩).2.2⟩
    refine ⟨a1, a2, ⟨r2, r1⟩, fun h => ?_, fun h => ?_⟩
    · exact lt_of_le_of_ne (not_lt.1 fun h' => lt_asymm h (r1 h')) fun h' => h.ne (r3.2 h')
    · exact lt_of_le_of_ne (not_lt.1 fun h' => lt_asymm h (r2 h')) fun h' => h.ne (r3.1 h')

/-- **`P` on one side of `L` is `P⁻¹` on the other**: a surgery at `(u, s, P)`, `X(u) > 0`, is one at
`(u, !s, P⁻¹)`, with the same embedding of the torus off the cut. -/
theorem IsSurgery.other_side (hu : 0 < hsTorusX (u : HS 2)) (hP : P • (u : HS 2) = u)
    (S : IsSurgery hζ u s P B i₁ i₂) :
    ∃ i₂' : OpenPartialHomeomorph (HS 2) Y, IsSurgery hζ u (!s) P⁻¹ B i₁ i₂' ∧
      i₂' '' leaf u = i₂ '' leaf u := by
  have hP' : P⁻¹ • (u : HS 2) = u := by rw [inv_smul_eq_iff, hP]
  have hPu : P⁻¹ • u = u := Subtype.ext hP'
  obtain ⟨O, hO, hlO, hside⟩ := exists_side_nhds hζ hu hP'
  have hl : ∀ {σ : HS 2}, P⁻¹ • σ ∈ leaf u ↔ σ ∈ leaf u := fun {σ} => by
    have := smul_mem_leaf_iff P⁻¹ u (σ := σ)
    rwa [hPu] at this
  set j := ((Homeomorph.smul P⁻¹ : HS 2 ≃ₜ HS 2).toOpenPartialHomeomorph.trans i₂) with hj
  have hjs : ∀ σ, σ ∈ (j.restrOpen O hO).source ↔ P⁻¹ • σ ∈ i₂.source ∧ σ ∈ O := fun σ => by
    simp [hj]
  have himg : (j.restrOpen O hO) '' leaf u = i₂ '' leaf u := by
    ext y
    constructor
    · rintro ⟨σ, hσ, rfl⟩; exact ⟨P⁻¹ • σ, hl.2 hσ, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨P • σ, hl.1 (by rwa [inv_smul_smul]), ?_⟩
      show i₂ (P⁻¹ • P • σ) = _
      rw [inv_smul_smul]
  refine ⟨j.restrOpen O hO, ⟨S.source₁, S.isIso₁, fun σ hσ =>
    (hjs σ).2 ⟨S.leaf_subset (hl.2 hσ), hlO hσ⟩, fun σ hσ => ?_, ?_, by rw [himg]; exact S.cover,
    by rw [himg]; exact S.disjoint, fun σ hσ h => ?_, fun σ hσ h => ?_⟩, himg⟩
  · obtain ⟨h1, h2, -⟩ := hside σ ((hjs σ).1 hσ).2
    exact ⟨h1, mul_pos hu h2⟩
  · refine PosposIso.isIso_of_eventuallyEq fun σ hσ => ⟨j, (isIso_smul P⁻¹).trans S.isIso₂, ?_, ?_⟩
    · simp only [hj, OpenPartialHomeomorph.trans_source, mem_inter_iff]
      exact ⟨trivial, ((hjs σ).1 hσ).1⟩
    · exact Eventually.of_forall fun _ => rfl
  · obtain ⟨h1, h2⟩ := (hjs σ).1 hσ
    obtain ⟨d, x, r, l⟩ := hside σ h2
    have hs : 0 < hsTorusSgn s * (hsTorusF (P⁻¹ • σ) - hsTorusF (u : HS 2)) := by
      rw [hsTorusSgn_not] at h
      rcases sgn_cases s with e | e <;> rw [e] at h ⊢
      · have := r.2 (by linarith); linarith
      · have := l.2 (by linarith); linarith
    obtain ⟨k1, k2, k3⟩ := S.glue_P _ h1 hs
    have hω : σ ∈ hsTorusOmega := by rwa [smul_inv_smul] at k1
    have he : cl ζ k1 = cl ζ hω := cl_congr (smul_inv_smul P σ) _ _
    rw [he] at k2 k3
    exact ⟨hω, k2, k3⟩
  · obtain ⟨h1, h2⟩ := (hjs σ).1 hσ
    obtain ⟨d, x, r, l⟩ := hside σ h2
    have hs : hsTorusSgn s * (hsTorusF (P⁻¹ • σ) - hsTorusF (u : HS 2)) < 0 := by
      rw [hsTorusSgn_not] at h
      rcases sgn_cases s with e | e <;> rw [e] at h ⊢
      · have := l.2 (by linarith); linarith
      · have := r.2 (by linarith); linarith
    exact S.glue_id _ h1 hs

end Transport

/-! ## 9. Every surgery is the one of record at `baseU`, for one `λ` -/

/-- The sign of `X(u)`: `true` for `D_I`, `false` for `D_J`. -/
def sideOf (u : HS.piece 2 .bdPlus) : Bool := decide (0 < hsTorusX (u : HS 2))

/-- **The number `λ` of `(u, s, P)`** (`GX.PosposNormalisation.lam` for `X(u) > 0`): with
`Q = R_π P R_π⁻¹`, it is `lam u P` or `−lam u P` for `X(u) > 0`, as `s` is `true` or `false`; and
`lam (R_π u) Q` or `−lam (R_π u) Q` for `X(u) < 0`, as `s` is `false` or `true`. -/
def lamAt (u : HS.piece 2 .bdPlus) (s : Bool) (P : Causal.Flat.lorentz 2) : ℝ :=
  if 0 < hsTorusX (u : HS 2) then hsTorusSgn s * lam u P
  else -hsTorusSgn s * lam (rotPi • u) (rotPi * P * rotPi⁻¹)

theorem parab_neg (l : ℝ) : PosposGlue.parab (-l) = (PosposGlue.parab l)⁻¹ := by
  apply pslEquivLorentz.symm.injective
  rw [map_inv, pslEquivLorentz_symm_parab, pslEquivLorentz_symm_parab]
  show _ = pslMk (slUpper (-(2 * l)))⁻¹
  rw [GX.slUpper_inv]
  congr 2; ring

theorem isParabolic_inv_iff {P : Causal.Flat.lorentz 2} :
    PSL2.IsParabolic (pslEquivLorentz.symm P⁻¹) ↔ PSL2.IsParabolic (pslEquivLorentz.symm P) := by
  unfold PSL2.IsParabolic
  rw [map_inv, GTilde.trSq_inv, ne_eq, ne_eq, inv_eq_one]

/-- **`lam u P⁻¹ = −lam u P`**: `P_λ⁻¹ = P_{−λ}`. -/
theorem lam_inv {u : HS.piece 2 .bdPlus} {P : Causal.Flat.lorentz 2} (hu : 0 < hsTorusX (u : HS 2))
    (hP : P • (u : HS 2) = u) (hpar : PSL2.IsParabolic (pslEquivLorentz.symm P)) :
    lam u P⁻¹ = -lam u P := by
  have h : P⁻¹ = parabAt u (-lam u P) := by
    conv_lhs => rw [(lam_spec hu hP hpar).1]
    rw [parabAt, parab_neg]; group
  rw [h, PosposNormalisation.lam_parabAt]

theorem boTor_image {S : Set (HSTorus ζ)} (a : ℝ) (h : ∀ σ, boT a σ ∈ S ↔ σ ∈ S) :
    boTor a '' (orbitMk (Multiplicative ℤ) '' S) = orbitMk (Multiplicative ℤ) '' S := by
  rw [image_image]
  ext x
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨boT a σ, (h σ).2 hσ, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    have e : boT a (boT (-a) σ) = σ := by
      rw [PosposNormalisation.boT_boT, add_neg_cancel, PosposNormalisation.boT_zero]
    exact ⟨boT (-a) σ, (h _).1 (by rw [e]; exact hσ), congrArg _ e⟩

theorem sgn_X_boost (i : Bool) (a : ℝ) {σ : HS 2} (h : σ ∈ HS.closedDS) :
    0 < hsTorusSgn i * hsTorusX (Bo a • σ) ↔ 0 < hsTorusSgn i * hsTorusX σ := by
  obtain ⟨c, hc, he⟩ := hsTorusX_boost a h
  rw [show hsTorusX (Bo a • σ) = c * hsTorusX σ from he,
    show hsTorusSgn i * (c * hsTorusX σ) = c * (hsTorusSgn i * hsTorusX σ) by ring]
  exact mul_pos_iff_of_pos_left hc

theorem boTor_image_photonCircle (a : ℝ) (i b : Bool) :
    boTor a '' photonCircle ζ i b = photonCircle ζ i b :=
  boTor_image a fun σ => by
    show (Bo a • σ.val ∈ _ ∧ _) ↔ (σ.val ∈ _ ∧ _)
    rw [HS.smul_mem_piece_iff]
    exact and_congr_right fun h => sgn_X_boost i a (mem_closedDS_of_bdPiece h)

theorem boTor_image_dsReg (a : ℝ) (i : Bool) : boTor a '' dsReg ζ i = dsReg ζ i :=
  boTor_image a fun σ => by
    show (Bo a • σ.val ∈ _ ∧ _) ↔ (σ.val ∈ _ ∧ _)
    rw [HS.smul_mem_piece_iff]
    exact and_congr_right fun h => sgn_X_boost i a (mem_closedDS_of_mem_deSitter h)

theorem swap_image_dsReg (i : Bool) : TorusSwap.swap '' dsReg ζ i = dsReg ζ (!i) := by
  cases i
  · rw [dsReg_false, swap_image_DJ, ← dsReg_true]; rfl
  · rw [dsReg_true, swap_image_DI, ← dsReg_false]; rfl

/-- **`Y` read on the surgery of record**: `Ξ` is an HS-isomorphism of the surgered surface at
`(baseU, P_l)` onto `Y`, `ρ` the homeomorphism of the torus under it; `ρ` carries the regions and the
circles of `D_I` to those of the component of sign `i`, and those of `D_J` to those of the other. -/
structure IsReading (hζ : 0 < ζ) (l : ℝ) (i : Bool) (u : HS.piece 2 .bdPlus)
    (B : SingularHSStructure Y) (i₁ : OpenPartialHomeomorph (Tor ζ) Y) (Ξ : Sp hζ l ≃ₜ Y)
    (ρ : Tor ζ ≃ₜ Tor ζ) : Prop where
  isIso : (Surf hζ l).IsIso B Ξ.toOpenPartialHomeomorph
  mem_K_iff : ∀ x, ρ x ∈ K ζ u ↔ x ∈ K ζ baseU
  map_i₁ : ∀ m : M₁ (ζ := ζ) hζ hsTorusX_baseU, Ξ (PosposCausal.i₁ hζ l m) = i₁ (ρ m)
  circle : ∀ j b, ρ '' photonCircle ζ j b = photonCircle ζ (cond i j (!j)) b
  region : ∀ j, ρ '' dsReg ζ j = dsReg ζ (cond i j (!j))

section Normal

variable {hζ : 0 < ζ} {u : HS.piece 2 .bdPlus} {s : Bool} {P : Causal.Flat.lorentz 2}
  {i₁ : OpenPartialHomeomorph (Tor ζ) Y} {i₂ : OpenPartialHomeomorph (HS 2) Y}

theorem IsSurgery.reading_aux {a l : ℝ} (S : IsSurgery hζ u true P B i₁ i₂) (hu : u = Bo a • baseU)
    (hP : P = Bo a * PosposGlue.parab l * (Bo a)⁻¹) :
    ∃ Ξ ρ, IsReading hζ l true u B i₁ Ξ ρ := by
  subst hu
  have S' := S.boost a hsTorusX_baseU hP
  obtain ⟨Ξ, h1, h2, -⟩ := (isSurgery_surgered hζ hsTorusX_baseU (parab_smul_baseU l)).exists_iso
    hsTorusX_baseU.ne' S'
  have C : PosposNormalisation.IsConj a baseU P (Bo a • baseU) (Bo a * P * (Bo a)⁻¹) := ⟨rfl, rfl⟩
  refine ⟨Ξ, boTorHomeo ζ a, h1, fun x => C.boTor_mem_K_iff, fun m => ?_,
    fun j b => boTor_image_photonCircle a j b, fun j => boTor_image_dsReg a j⟩
  have := h2 (m : Tor ζ) m.2
  rwa [J₁_apply] at this

theorem IsSurgery.reading_pos (S : IsSurgery hζ u s P B i₁ i₂) (hu : 0 < hsTorusX (u : HS 2))
    (hP : P • (u : HS 2) = u) (hpar : PSL2.IsParabolic (pslEquivLorentz.symm P)) :
    ∃ Ξ ρ, IsReading hζ (hsTorusSgn s * lam u P) true u B i₁ Ξ ρ := by
  cases s
  · obtain ⟨i₂', S', -⟩ := S.other_side hu hP
    have h := S'.reading_aux (l := lam u P⁻¹) (eq_Bo_baseU hu)
      (lam_spec hu (by rw [inv_smul_eq_iff, hP]) (isParabolic_inv_iff.2 hpar)).1
    rw [lam_inv hu hP hpar] at h
    have e : hsTorusSgn false * lam u P = -lam u P := by simp [hsTorusSgn]
    rw [e]; exact h
  · have e : hsTorusSgn true * lam u P = lam u P := by simp [hsTorusSgn]
    rw [e]
    exact S.reading_aux (eq_Bo_baseU hu) (lam_spec hu hP hpar).1

theorem rotPi_conj_fixes (hP : P • (u : HS 2) = u) :
    (rotPi * P * rotPi⁻¹) • ((rotPi • u : HS.piece 2 .bdPlus) : HS 2) =
      ((rotPi • u : HS.piece 2 .bdPlus) : HS 2) := by
  rw [coe_smul_piece, mul_smul, mul_smul, inv_smul_smul, hP]

theorem rotPi_conj_isParabolic_iff :
    PSL2.IsParabolic (pslEquivLorentz.symm (rotPi * P * rotPi⁻¹)) ↔
      PSL2.IsParabolic (pslEquivLorentz.symm P) := by
  rw [map_mul, map_mul, map_inv, PosposNormalisation.isParabolic_conj_iff]

/-- **Every surgery, in either component and on either side, is the surgery of record at
`(baseU, P_λ)` with `λ = lamAt u s P`.** -/
theorem IsSurgery.exists_reading (S : IsSurgery hζ u s P B i₁ i₂) (hu : hsTorusX (u : HS 2) ≠ 0)
    (hP : P • (u : HS 2) = u) (hpar : PSL2.IsParabolic (pslEquivLorentz.symm P)) :
    ∃ Ξ ρ, IsReading hζ (lamAt u s P) (sideOf u) u B i₁ Ξ ρ := by
  rcases lt_or_gt_of_ne hu with h | h
  · have hv : 0 < hsTorusX ((rotPi • u : HS.piece 2 .bdPlus) : HS 2) := by
      rw [hsTorusX_rotPi_smul_piece]; exact neg_pos.2 h
    have e1 : rotPi • rotPi • u = u := by rw [← mul_smul, rotPi_mul_self, one_smul]
    have e2 : rotPi * (rotPi * P * rotPi⁻¹) * rotPi⁻¹ = P := by
      rw [rotPi_inv]
      calc _ = (rotPi * rotPi) * P * (rotPi * rotPi) := by group
        _ = P := by rw [rotPi_mul_self, one_mul, mul_one]
    have S₀ : IsSurgery hζ (rotPi • rotPi • u) s (rotPi * (rotPi * P * rotPi⁻¹) * rotPi⁻¹) B i₁ i₂ := by
      rw [e1, e2]; exact S
    obtain ⟨Ξ, ρ, H⟩ := S₀.swap.reading_pos hv (rotPi_conj_fixes hP)
      (rotPi_conj_isParabolic_iff.2 hpar)
    have hl : lamAt u s P = hsTorusSgn (!s) * lam (rotPi • u) (rotPi * P * rotPi⁻¹) := by
      rw [lamAt, if_neg (not_lt.2 h.le), hsTorusSgn_not]
    have hi : sideOf u = false := decide_eq_false (not_lt.2 h.le)
    rw [hl, hi]
    refine ⟨Ξ, ρ.trans (swapHomeo ζ), H.isIso, fun x => ?_, H.map_i₁, fun j b => ?_, fun j => ?_⟩
    · rw [← H.mem_K_iff]
      have := swap_mem_K_iff (rotPi • u) (ρ x)
      rwa [e1] at this
    · show (fun x => TorusSwap.swap (ρ x)) '' _ = _
      rw [← image_image TorusSwap.swap ρ, H.circle]
      exact swap_image_photonCircle j b
    · show (fun x => TorusSwap.swap (ρ x)) '' _ = _
      rw [← image_image TorusSwap.swap ρ, H.region]
      exact swap_image_dsReg j
  · have hl : lamAt u s P = hsTorusSgn s * lam u P := by rw [lamAt, if_pos h]
    have hi : sideOf u = true := decide_eq_true h
    rw [hl, hi]
    exact S.reading_pos h hP hpar

/-- **`λ ≠ 0`.** -/
theorem lamAt_ne_zero (hu : hsTorusX (u : HS 2) ≠ 0) (hP : P • (u : HS 2) = u)
    (hpar : PSL2.IsParabolic (pslEquivLorentz.symm P)) : lamAt u s P ≠ 0 := by
  have hs : hsTorusSgn s ≠ 0 := by rcases sgn_cases s with h | h <;> rw [h] <;> norm_num
  rcases lt_or_gt_of_ne hu with h | h
  · rw [lamAt, if_neg (not_lt.2 h.le)]
    refine mul_ne_zero (neg_ne_zero.2 hs) (lam_spec ?_ (rotPi_conj_fixes hP)
      (rotPi_conj_isParabolic_iff.2 hpar)).2.1
    rw [hsTorusX_rotPi_smul_piece]; exact neg_pos.2 h
  · rw [lamAt, if_pos h]
    exact mul_ne_zero hs (lam_spec h hP hpar).2.1

/-- **The surgery exists**, in either component and on either side. -/
theorem exists_isSurgery (hζ : 0 < ζ) (u : HS.piece 2 .bdPlus) (s : Bool) (P : Causal.Flat.lorentz 2)
    (hu : hsTorusX (u : HS 2) ≠ 0) (hP : P • (u : HS 2) = u) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (B : SingularHSStructure Y)
      (i₁ : OpenPartialHomeomorph (Tor ζ) Y) (i₂ : OpenPartialHomeomorph (HS 2) Y),
      IsSurgery hζ u s P B i₁ i₂ ∧ T2Space Y ∧ B.sing = ∅ := by
  have pos : ∀ (u : HS.piece 2 .bdPlus) (s : Bool) (P : Causal.Flat.lorentz 2),
      0 < hsTorusX (u : HS 2) → P • (u : HS 2) = u →
      ∃ (Y : Type) (_ : TopologicalSpace Y) (B : SingularHSStructure Y)
        (i₁ : OpenPartialHomeomorph (Tor ζ) Y) (i₂ : OpenPartialHomeomorph (HS 2) Y),
        IsSurgery hζ u s P B i₁ i₂ ∧ T2Space Y ∧ B.sing = ∅ := by
    intro u s P hu hP
    cases s
    · have hP' : P⁻¹ • (u : HS 2) = u := by rw [inv_smul_eq_iff, hP]
      obtain ⟨i₂', S', -⟩ := (isSurgery_surgered hζ hu hP').other_side hu hP'
      rw [inv_inv] at S'
      exact ⟨_, _, _, _, _, S', PosposGlue.t2Space hζ hu hP', surgered_sing hζ hu hP'⟩
    · exact ⟨_, _, _, _, _, isSurgery_surgered hζ hu hP, PosposGlue.t2Space hζ hu hP,
        surgered_sing hζ hu hP⟩
  rcases lt_or_gt_of_ne hu with h | h
  · obtain ⟨Y, _, B, i₁, i₂, S, h2, h3⟩ := pos (rotPi • u) (!s) (rotPi * P * rotPi⁻¹)
      (by rw [hsTorusX_rotPi_smul_piece]; exact neg_pos.2 h) (rotPi_conj_fixes hP)
    have S' := S.swap
    rw [Bool.not_not] at S'
    exact ⟨Y, inferInstance, B, _, _, S', h2, h3⟩
  · exact pos u s P h hP

/-! ### The surgered region -/

/-- **The surgered region of `Y`**: the leaf and the rest of the component of `u`. -/
def cutRegion (u : HS.piece 2 .bdPlus) (i₁ : OpenPartialHomeomorph (Tor ζ) Y)
    (i₂ : OpenPartialHomeomorph (HS 2) Y) : Set Y :=
  i₂ '' leaf u ∪ i₁ '' (dsReg ζ (sideOf u) \ K ζ u)

/-- **The other de Sitter region of `Y`**, untouched. -/
def otherRegion (u : HS.piece 2 .bdPlus) (i₁ : OpenPartialHomeomorph (Tor ζ) Y) : Set Y :=
  i₁ '' dsReg ζ (!sideOf u)

theorem i₁_mem_region_iff (l : ℝ) (m : M₁ (ζ := ζ) hζ hsTorusX_baseU) :
    PosposCausal.i₁ hζ l m ∈ PosposCausal.region hζ l ↔ (m : Tor ζ) ∈ dsReg ζ true := by
  rw [PosposLeafCover.region_eq_dsBand, dsReg_true]
  exact PosposNormalisation.ι₁_mem_dsBand_iff hζ hsTorusX_baseU (parab_smul_baseU l) m

/-- For the surgery of record the surgered region is `GX.PosposLeafCover.dsBand`. -/
theorem cutRegion_surgered (hu : 0 < hsTorusX (u : HS 2)) (hP : P • (u : HS 2) = u) :
    cutRegion u (J₁ hζ hu hP) (J₂ hζ hu hP) = PosposLeafCover.dsBand hζ hu hP := by
  have hi : sideOf u = true := decide_eq_true hu
  have S := isSurgery_surgered hζ hu hP
  have key : ∀ m : M₁ (ζ := ζ) hζ hu, J₁ hζ hu hP (m : Tor ζ) ∈ PosposLeafCover.dsBand hζ hu hP ↔
      (m : Tor ζ) ∈ dsReg ζ true := fun m => by
    rw [J₁_apply, dsReg_true]; exact PosposNormalisation.ι₁_mem_dsBand_iff hζ hu hP m
  have hleaf : ∀ σ ∈ leaf u, J₂ hζ hu hP σ ∈ PosposLeafCover.dsBand hζ hu hP := fun σ hσ => by
    have hV : σ ∈ V hζ hu hP := Or.inl (Or.inr hσ)
    rw [show σ = ((⟨σ, hV⟩ : V hζ hu hP) : HS 2) from rfl, J₂_apply]
    exact Or.inl ⟨_, rfl⟩
  rw [cutRegion, hi]
  ext y
  constructor
  · rintro (⟨σ, hσ, rfl⟩ | ⟨x, ⟨hx, hK⟩, rfl⟩)
    · exact hleaf σ hσ
    · exact (key ⟨x, hK⟩).2 hx
  · intro hy
    rcases S.cases y with ⟨x, hx, rfl⟩ | ⟨σ, hσ, rfl⟩
    · rw [S.source₁] at hx
      exact Or.inr ⟨x, ⟨(key ⟨x, hx⟩).1 hy, hx⟩, rfl⟩
    · exact Or.inl ⟨σ, hσ, rfl⟩

variable {l : ℝ} {Ξ : Sp hζ l ≃ₜ Y} {ρ : Tor ζ ≃ₜ Tor ζ}

/-- Off the cut, `Ξ` and `ρ` match the sets of the torus. -/
theorem IsReading.image_set (H : IsReading hζ l (sideOf u) u B i₁ Ξ ρ) (T : Set (Tor ζ)) :
    Ξ '' (PosposCausal.i₁ hζ l '' (Subtype.val ⁻¹' T)) = i₁ '' (ρ '' T \ K ζ u) := by
  ext y
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨ρ m, ⟨⟨_, hm, rfl⟩, fun h => m.2 ((H.mem_K_iff _).1 h)⟩, (H.map_i₁ m).symm⟩
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hK⟩, rfl⟩
    exact ⟨_, ⟨⟨x, fun h => hK ((H.mem_K_iff _).2 h)⟩, hx, rfl⟩, H.map_i₁ _⟩

theorem disjoint_K (hu : hsTorusX (u : HS 2) ≠ 0) :
    Disjoint (sideX ζ (!sideOf u)) (K ζ u) := by
  refine Set.disjoint_left.2 ?_
  rintro _ hx ⟨y, hy, rfl⟩
  obtain ⟨h, hι⟩ := (mem_closure_leafOver_iff u).1 hy
  have hX : hsTorusX y.val = hsTorusX (u : HS 2) := by rw [← hsTorusX_iota h, hι]
  refine notMem_sideX (i := sideOf u) h ?_ hx
  rw [hX, sideOf]
  rcases lt_or_gt_of_ne hu with h | h
  · rw [decide_eq_false (not_lt.2 h.le)]; simpa [hsTorusSgn] using h
  · rw [decide_eq_true h]; simpa [hsTorusSgn] using h

/-- **`Ξ` carries the untouched region onto the untouched region.** -/
theorem IsReading.image_regionMinus (hu : hsTorusX (u : HS 2) ≠ 0)
    (H : IsReading hζ l (sideOf u) u B i₁ Ξ ρ) :
    Ξ '' PosposCausal.regionMinus hζ l = otherRegion u i₁ := by
  rw [PosposRegions.regionMinus_eq, ← dsReg_false, H.image_set, H.region, otherRegion]
  have e : cond (sideOf u) false (!false) = !sideOf u := by cases sideOf u <;> rfl
  rw [e, sdiff_eq_left.2 ((disjoint_K hu).mono_left (dsReg_subset_sideX _))]

/-- **`Ξ` carries the surgered region onto the surgered region.** -/
theorem IsReading.image_region (S : IsSurgery hζ u s P B i₁ i₂)
    (H : IsReading hζ l (sideOf u) u B i₁ Ξ ρ) :
    Ξ '' PosposCausal.region hζ l = cutRegion u i₁ i₂ := by
  have S₀ := isSurgery_surgered hζ hsTorusX_baseU (parab_smul_baseU l)
  have hi : sideOf baseU = true := decide_eq_true hsTorusX_baseU
  have e0 : cond (sideOf u) true (!true) = sideOf u := by cases sideOf u <;> rfl
  have h1 : PosposCausal.region hζ l = (PosposCausal.i₁ hζ l '' (Subtype.val ⁻¹' dsReg ζ true)) ∪
      (range (PosposCausal.i₁ hζ l))ᶜ := by
    ext p
    by_cases hp : p ∈ range (PosposCausal.i₁ hζ l)
    · obtain ⟨m, rfl⟩ := hp
      rw [i₁_mem_region_iff]
      constructor
      · exact fun h => Or.inl ⟨m, h, rfl⟩
      · rintro (⟨m', h, he⟩ | h)
        · rwa [← (isOpenEmbedding_i₁ hζ l).injective he]
        · exact absurd ⟨m, rfl⟩ h
    · refine ⟨fun _ => Or.inr hp, fun _ => ?_⟩
      rw [PosposLeafCover.region_eq_dsBand, ← cutRegion_surgered]
      rcases S₀.cases p with ⟨x, hx, rfl⟩ | ⟨σ, hσ, rfl⟩
      · rw [S₀.source₁] at hx
        exact absurd ⟨⟨x, hx⟩, (J₁_apply _ _ _ ⟨x, hx⟩).symm⟩ hp
      · exact Or.inl ⟨σ, hσ, rfl⟩
  have h2 : Ξ '' (range (PosposCausal.i₁ hζ l))ᶜ = i₂ '' leaf u := by
    rw [image_compl_eq Ξ.bijective, ← image_univ, ← preimage_univ (f := Subtype.val),
      H.image_set, image_univ, ρ.surjective.range_eq, ← compl_eq_univ_sdiff, ← S.source₁,
      i₁.image_source_eq_target]
    exact (IsCompl.of_eq S.disjoint.inter_eq S.cover).compl_eq
  rw [h1, image_union, h2, H.image_set, H.region, e0, union_comm, cutRegion]

/-! ### The completed surface -/

/-- **The four circles of photons** on the completed surface: `true` those of the surgered region, the
photons of the circle of sign `b` of the component of `u` off `[u]`, `[−u]`, and the apex `ȳ`, `x̄` in
their place; `false` those of the other region. -/
def circOf {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (D : PosposComplete.CutChart C baseU)
    (hζ : 0 < ζ) (Ψ : OpenPartialHomeomorph Y (PosposBothComplete.CSpace D hζ))
    (u : HS.piece 2 .bdPlus) (i₁ : OpenPartialHomeomorph (Tor ζ) Y) (j b : Bool) :
    Set (PosposBothComplete.CSpace D hζ) :=
  cond j (insert (PosposSingleAssembly.apex D hζ b)
    (Ψ '' (i₁ '' (photonCircle ζ (sideOf u) b \ K ζ u))))
    (Ψ '' (i₁ '' photonCircle ζ (!sideOf u) b))

open GX.PosposBothComplete (CSpace CSurf)
open GX.PosposComplete (CutChart)
open GX.PosposBothAssembly (IsAdjacentAlong)
open GX.PosposSingleAssembly (Single)

/-- **What is proved of one completed surface**, for a surgered surface `(Y, B)` with surgered region
`R` and untouched region `R'`: `Ψ` maps `Y` onto the complement of the two singular points `x̄`, `ȳ`; `Z
true b`, `Z false b` are the circles of photons of sign `b` (`true` future, `false` past) of `R`, `R'`.
Every clause is about the same `D` and the same `Ψ`. -/
structure Completed {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (D : CutChart C baseU)
    (hζ : 0 < ζ) (l : ℝ) (B : SingularHSStructure Y) (Ψ : OpenPartialHomeomorph Y (CSpace D hζ))
    (R R' : Set Y) (Z : Bool → Bool → Set (CSpace D hζ)) : Prop where
  source_eq : Ψ.source = univ
  target_eq : Ψ.target = {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU}ᶜ
  isIso : B.IsIso (CSurf D hζ) Ψ
  /-- the link of `x̄` is based at `−baseU` … -/
  pt_eq : C.pt = PosposLink.xPt
  /-- … and light-like of degree `2`; the second flag is `true` iff `λ < 0` -/
  hasType : C.HasType (.lightlike false (decide (l < 0)) 2)
  isApexLink : (CSurf D hζ).IsApexLink (D.xBar hζ hsTorusX_baseU) C ∧
    (CSurf D hζ).IsApexLink (D.yBar hζ hsTorusX_baseU) C.antipode
  compactSpace : CompactSpace (CSpace D hζ)
  t2Space : T2Space (CSpace D hζ)
  connectedSpace : ConnectedSpace (CSpace D hζ)
  isSingularHSSurface : IsSingularHSSurface (CSpace D hζ) (CSurf D hζ)
  sing_eq : (CSurf D hζ).sing = {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU}
  xBar_ne_yBar : D.xBar hζ hsTorusX_baseU ≠ D.yBar hζ hsTorusX_baseU
  /-- positive in the convention of record (DEC-250 (b)) iff `0 < λ` … -/
  isPositiveGlue_iff : (CSurf D hζ).IsPositiveGlue ↔ 0 < l
  /-- … and in the literal one, the library's `IsPositive`, iff `λ < 0` -/
  isPositive_iff : (CSurf D hζ).IsPositive ↔ l < 0
  /-- two de Sitter regions, the surgered one and the untouched one, an annulus -/
  dsRegions_eq : (CSurf D hζ).dsRegions = {Ψ '' R, Ψ '' R'}
  ds_ne : Ψ '' R ≠ Ψ '' R'
  other_annulus : Nonempty (↥(Ψ '' R') ≃ₜ Circle × ℝ)
  /-- one hyperbolic region of each sign, an annulus -/
  hypRegions_eq : ∀ b, (CSurf D hζ).hypRegions b = {(CSurf D hζ).hypPart b} ∧
    ((CSurf D hζ).hypPart b).Nonempty ∧ Nonempty ((CSurf D hζ).hypPart b ≃ₜ Circle × ℝ)
  /-- the photons are those of the four circles, pairwise disjoint -/
  mem_photonPart : ∀ z, z ∈ (CSurf D hζ).photonPart ↔ ∃ b, z ∈ Z true b ∨ z ∈ Z false b
  disjoint : Disjoint (Z true false) (Z true true) ∧ Disjoint (Z false false) (Z false true) ∧
    ∀ b b', Disjoint (Z true b) (Z false b')
  /-- each de Sitter region is adjacent to the hyperbolic region of each sign along its circle -/
  adjacent : ∀ b, IsAdjacentAlong (CSurf D hζ) (Ψ '' R) ((CSurf D hζ).hypPart b) (Z true b) ∧
    IsAdjacentAlong (CSurf D hζ) (Ψ '' R') ((CSurf D hζ).hypPart b) (Z false b)
  /-- `x̄` is the one singular point of the past circle of `R`, `ȳ` the one of its future circle; the
  circles of `R'` have none -/
  circle_inter_sing : Z true false ∩ (CSurf D hζ).sing = {D.xBar hζ hsTorusX_baseU} ∧
    Z true true ∩ (CSurf D hζ).sing = {D.yBar hζ hsTorusX_baseU} ∧
    ∀ b, Z false b ∩ (CSurf D hζ).sing = ∅
  frontier_eq : frontier (Ψ '' R) = Z true false ∪ Z true true ∧
    frontier (Ψ '' R') = Z false false ∪ Z false true
  /-- the compact leaves of `𝓕₂` in the surgered region: two, one, none, as `λ` is `>`, `=`, `<`
  `−tanh(ζ/4)`; each is a closed causal curve in the region -/
  encard_compactLeaves :
    (-Real.tanh (ζ / 4) < l →
      {L' | ∃ p ∈ Ψ '' R, (CSurf D hζ).isoFolLeaf 1 p = L' ∧ IsCompact L'}.encard = 2) ∧
    (l = -Real.tanh (ζ / 4) →
      {L' | ∃ p ∈ Ψ '' R, (CSurf D hζ).isoFolLeaf 1 p = L' ∧ IsCompact L'}.encard = 1) ∧
    (l < -Real.tanh (ζ / 4) →
      {L' | ∃ p ∈ Ψ '' R, (CSurf D hζ).isoFolLeaf 1 p = L' ∧ IsCompact L'} = ∅)
  isCCCLeaf : ∀ L' ∈ {L' | ∃ p ∈ Ψ '' R, (CSurf D hζ).isoFolLeaf 1 p = L' ∧ IsCompact L'},
    PosposClosedLeaves.IsCCCLeaf (CSurf D hζ) L' ∧ L' ⊆ Ψ '' R
  /-- for `λ < −tanh(ζ/4)` no closed causal curve meets the surgered region … -/
  ccc_avoids : l < -Real.tanh (ζ / 4) → ∀ γ : ℝ → CSpace D hζ,
    (CSurf D hζ).IsClosedCausalCurve γ → ∀ s, γ s ∉ Ψ '' R
  /-- … and every leaf of `𝓕₂` in it, with its two ends, is a closed arc from its past circle to its
  future circle -/
  leafClosure : l < -Real.tanh (ζ / 4) → ∀ p ∈ R, ∃ q₀ q₁,
    PosposLeafClosure.LeafClosure B (CSurf D hζ) Ψ (Z true) p q₀ q₁

/-- `GX.PosposSingleAssembly.Single` and `GX.PosposLeafClosure.leaf_closure`, read through `Ξ`. -/
theorem completed_of_single {L : Type} [TopologicalSpace L] {cs : ChartedSpace (Link PosposLink.xPt) L}
    {hcs : HasGroupoid L (gxGroupoid (GammaP PosposLink.xPt) (Link PosposLink.xPt))} {hL : IsCircle L}
    {D : CutChart (GammaLinkCircle.mk PosposLink.xPt cs hcs hL) baseU}
    {Φ : OpenPartialHomeomorph (Sp hζ l) (CSpace D hζ)} (T : Single D hζ l Φ)
    (hu : hsTorusX (u : HS 2) ≠ 0) (S : IsSurgery hζ u s P B i₁ i₂)
    (H : IsReading hζ l (sideOf u) u B i₁ Ξ ρ) :
    Completed D hζ l B (Ξ.symm.toOpenPartialHomeomorph.trans Φ) (cutRegion u i₁ i₂)
      (otherRegion u i₁) (circOf D hζ (Ξ.symm.toOpenPartialHomeomorph.trans Φ) u i₁) := by
  set Ψ := Ξ.symm.toOpenPartialHomeomorph.trans Φ with hΨ
  have hcoe : (Ψ : Y → CSpace D hζ) = Φ ∘ Ξ.symm := rfl
  have hΨi : ∀ T : Set (Sp hζ l), Ψ '' (Ξ '' T) = Φ '' T := fun T => by
    rw [hcoe, image_image]
    exact image_congr fun x _ => congrArg Φ (Ξ.symm_apply_apply x)
  have hR : Ψ '' cutRegion u i₁ i₂ = Φ '' PosposCausal.region hζ l := by
    rw [← H.image_region S, hΨi]
  have hR' : Ψ '' otherRegion u i₁ = Φ '' PosposCausal.regionMinus hζ l := by
    rw [← H.image_regionMinus hu, hΨi]
  have e0 : ∀ j, cond (sideOf u) j (!j) = cond j (sideOf u) (!sideOf u) := by
    intro j; cases j <;> cases sideOf u <;> rfl
  have htor : ∀ j b, Ψ '' (i₁ '' (photonCircle ζ (cond j (sideOf u) (!sideOf u)) b \ K ζ u)) =
      PosposSingleAssembly.tor D hζ (photonCircle ζ j b) := fun j b => by
    rw [← e0, ← H.circle, ← H.image_set, hΨi]
    exact PosposSingleAssembly.image_i₁ T.isCopyIso _
  have hZ : circOf D hζ Ψ u i₁ true = PosposSingleAssembly.circS D hζ := funext fun b => by
    show insert _ _ = insert _ _
    rw [← htor true b]; rfl
  have hZ' : circOf D hζ Ψ u i₁ false = PosposSingleAssembly.circJ D hζ := funext fun b => by
    show Ψ '' (i₁ '' photonCircle ζ (!sideOf u) b) = PosposSingleAssembly.tor D hζ _
    rw [← htor false b]
    show _ = Ψ '' (i₁ '' (photonCircle ζ (!sideOf u) b \ K ζ u))
    rw [sdiff_eq_left.2 ((disjoint_K hu).mono_left (photonCircle_subset_sideX _ _))]
  have hreg := PosposSingleAssembly.isRegIso T.isCopyIso
  exact
    { source_eq := by
        rw [hΨ, OpenPartialHomeomorph.trans_source, hreg.source_eq, preimage_univ, inter_univ]; rfl
      target_eq := by
        rw [hΨ, OpenPartialHomeomorph.trans_target, ← T.isCopyIso.target_eq]
        exact inter_eq_left.2 fun _ _ => trivial
      isIso := H.isIso.symm.trans hreg.isIso
      pt_eq := rfl
      hasType := T.hasType
      isApexLink := T.isApexLink
      compactSpace := T.compactSpace
      t2Space := T.t2Space
      connectedSpace := T.connectedSpace
      isSingularHSSurface := T.isSingularHSSurface
      sing_eq := T.sing_eq
      xBar_ne_yBar := T.xBar_ne_yBar
      isPositiveGlue_iff := T.isPositiveGlue_iff
      isPositive_iff := T.isPositive_iff
      dsRegions_eq := by rw [hR, hR']; exact T.dsRegions_eq
      ds_ne := by rw [hR, hR']; exact T.ds_ne
      other_annulus := by rw [hR']; exact T.regionMinus_annulus
      hypRegions_eq := T.hypRegions_eq
      mem_photonPart := by rw [hZ, hZ']; exact T.mem_photonPart
      disjoint := by rw [hZ, hZ']; exact T.disjoint
      adjacent := fun b => by
        rw [hZ, hZ', hR, hR']; exact ⟨T.adjacent_region b, T.adjacent_regionMinus b⟩
      circle_inter_sing := by
        rw [hZ, hZ']; exact ⟨T.circS_inter_sing.1, T.circS_inter_sing.2, T.circJ_inter_sing⟩
      frontier_eq := by
        rw [hZ, hZ', hR, hR']; exact ⟨T.frontier_region, T.frontier_regionMinus⟩
      encard_compactLeaves := by
        rw [hR]
        refine ⟨T.encard_compactLeaves.1, T.encard_compactLeaves.2, fun hl => ?_⟩
        refine eq_empty_of_forall_notMem ?_
        rintro _ ⟨p, hp, rfl, hK⟩
        exact T.not_isCompact_leaf hl p hp hK
      isCCCLeaf := by rw [hR]; exact T.isCCCLeaf
      ccc_avoids := by rw [hR]; exact T.ccc_avoids
      leafClosure := fun hl p hp => by
        rw [← H.image_region S] at hp
        obtain ⟨p, hp, rfl⟩ := hp
        obtain ⟨q₀, q₁, h, -⟩ := PosposLeafClosure.leaf_closure T hl hp
        rw [hZ]
        exact ⟨q₀, q₁, h.transport Ξ (H.isIso.image_isoFolLeaf (one_pow 2) rfl rfl)⟩ }

/-! ### The conclusions, for every photon, every parabolic and either side -/

/-- **The conclusions of the surgery `(u, s, P)`**, `λ = lamAt u s P`, `R = cutRegion u i₁ i₂` the
surgered region. -/
structure Conclusion (hζ : 0 < ζ) (u : HS.piece 2 .bdPlus) (s : Bool) (P : Causal.Flat.lorentz 2)
    (B : SingularHSStructure Y) (i₁ : OpenPartialHomeomorph (Tor ζ) Y)
    (i₂ : OpenPartialHomeomorph (HS 2) Y) : Prop where
  lam_ne_zero : lamAt u s P ≠ 0
  /-- the surgered region is open and connected -/
  isOpen : IsOpen (cutRegion u i₁ i₂)
  isConnected : IsConnected (cutRegion u i₁ i₂)
  /-- **the threshold**: a closed causal curve meets `R` iff `λ ≥ −tanh(ζ/4)` … -/
  ccc_iff : (∃ γ : ℝ → Y, B.IsClosedCausalCurve γ ∧ ∃ t, γ t ∈ cutRegion u i₁ i₂) ↔
    -Real.tanh (ζ / 4) ≤ lamAt u s P
  /-- … and `R` is causal for `λ < −tanh(ζ/4)` -/
  causal : lamAt u s P < -Real.tanh (ζ / 4) → ∀ hR : IsOpen (cutRegion u i₁ i₂),
    (B.restrictTo ⟨cutRegion u i₁ i₂, hR⟩).IsCausal
  /-- **a completed surface with every clause of `Completed`** -/
  completed : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU)
    (Ψ : OpenPartialHomeomorph Y (CSpace D hζ)), Completed D hζ (lamAt u s P) B Ψ
      (cutRegion u i₁ i₂) (otherRegion u i₁) (circOf D hζ Ψ u i₁)

theorem IsReading.conclusions (hu : hsTorusX (u : HS 2) ≠ 0) (hl0 : l ≠ 0)
    (S : IsSurgery hζ u s P B i₁ i₂) (H : IsReading hζ l (sideOf u) u B i₁ Ξ ρ) :
    IsOpen (cutRegion u i₁ i₂) ∧ IsConnected (cutRegion u i₁ i₂) ∧
    ((∃ γ : ℝ → Y, B.IsClosedCausalCurve γ ∧ ∃ t, γ t ∈ cutRegion u i₁ i₂) ↔
      -Real.tanh (ζ / 4) ≤ l) ∧
    (l < -Real.tanh (ζ / 4) → ∀ hR : IsOpen (cutRegion u i₁ i₂),
      (B.restrictTo ⟨cutRegion u i₁ i₂, hR⟩).IsCausal) ∧
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU)
      (Ψ : OpenPartialHomeomorph Y (CSpace D hζ)), Completed D hζ l B Ψ
        (cutRegion u i₁ i₂) (otherRegion u i₁) (circOf D hζ Ψ u i₁) := by
  have hreg := H.image_region S
  have hccc : (∃ γ : ℝ → Y, B.IsClosedCausalCurve γ ∧ ∃ t, γ t ∈ cutRegion u i₁ i₂) ↔
      -Real.tanh (ζ / 4) ≤ l := by
    rw [← PosposSurvival.ccc_meets_region_iff hζ l, ← hreg]
    constructor
    · rintro ⟨γ, hγ, t, p, hp, he⟩
      refine ⟨_, PosposSurvival.isClosedCausalCurve_comp_of_isIso H.isIso.symm rfl hγ, t, ?_⟩
      show Ξ.symm (γ t) ∈ PosposCausal.region hζ l
      rw [← he, Ξ.symm_apply_apply]; exact hp
    · rintro ⟨γ, hγ, t, ht⟩
      exact ⟨_, PosposSurvival.isClosedCausalCurve_comp_of_isIso H.isIso rfl hγ, t, _, ht, rfl⟩
  have hsing : B.sing = ∅ := eq_empty_of_forall_notMem fun y hy => by
    have h := (H.isIso.symm.1 y (mem_univ y)).2 hy
    rw [surgered_sing] at h
    exact h
  refine ⟨?_, ?_, hccc, fun hlt hR => ⟨fun x hx => absurd hx ?_, fun ⟨γ, hγ⟩ => ?_⟩, ?_⟩
  · rw [← hreg]; exact Ξ.isOpenMap _ (PosposCausal.isOpen_region hζ l)
  · rw [← hreg]
    exact (PosposRegions.isConnected_region hζ l).image _ Ξ.continuous.continuousOn
  · show (x : Y) ∉ B.sing
    rw [hsing]; exact notMem_empty _
  · exact absurd (hccc.1 ⟨_, isClosedCausalCurve_val hγ, 0, (γ 0).2⟩) (not_le.2 hlt)
  · obtain ⟨L, _, cs, hcs, hL, -, -, -, -, -, -, -, -, D, Φ, T, -⟩ :=
      PosposSingleAssembly.pospos_single_assembly hζ hl0
    exact ⟨L, inferInstance, _, D, _, completed_of_single T hu S H⟩

/-- **Every surgery has the conclusions**: `u` a photon of `∂ℍ²₊` over either component, `P` a parabolic
fixing it, applied on either side of the cut. -/
theorem IsSurgery.conclusion (S : IsSurgery hζ u s P B i₁ i₂) (hu : hsTorusX (u : HS 2) ≠ 0)
    (hP : P • (u : HS 2) = u) (hpar : PSL2.IsParabolic (pslEquivLorentz.symm P)) :
    Conclusion hζ u s P B i₁ i₂ := by
  have hl0 := lamAt_ne_zero (s := s) hu hP hpar
  obtain ⟨Ξ, ρ, H⟩ := S.exists_reading hu hP hpar
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.conclusions hu hl0 S
  exact ⟨hl0, h1, h2, h3, h4, h5⟩

/-- **On DEC-296's surgered surface at `(u, P)`** itself, `X(u) > 0`, `P` a parabolic fixing `u`: a
completed surface with every clause of `Completed`, for `λ = lam u P` and the surgered region
`GX.PosposLeafCover.dsBand hζ hu hP`. -/
theorem surgered_completed (hζ : 0 < ζ) (hu : 0 < hsTorusX (u : HS 2)) (hP : P • (u : HS 2) = u)
    (hpar : PSL2.IsParabolic (pslEquivLorentz.symm P)) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU)
      (Ψ : OpenPartialHomeomorph (Space hζ hu hP) (CSpace D hζ)),
      Completed D hζ (lam u P) (surgered hζ hu hP) Ψ (PosposLeafCover.dsBand hζ hu hP)
        (otherRegion u (J₁ hζ hu hP)) (circOf D hζ Ψ u (J₁ hζ hu hP)) := by
  have h := ((isSurgery_surgered hζ hu hP).conclusion hu.ne' hP hpar).completed
  have e : lamAt u true P = lam u P := by rw [lamAt, if_pos hu]; simp [hsTorusSgn]
  rwa [e, cutRegion_surgered] at h

/-- **The surgery in the other component, on each side, and the surgery of record** (l.2165, « one of
these de Sitter components »): `X(u) < 0`, `P u = u`, `v = R_π u`, `Q = R_π P R_π⁻¹`. If `P` is applied
on the side `F < F(u)`, `Y` is isomorphic to the surgered surface of record at `(v, Q)`; if on the side
`F > F(u)`, to the one at `(v, Q⁻¹)`; each time by the involution `τ` on the torus off the cut. If `P` is
parabolic, `λ` is `lam v Q` in the first case and `lam v Q⁻¹ = −lam v Q` in the second. -/
theorem IsSurgery.iso_of_record (S : IsSurgery hζ u s P B i₁ i₂) (hu : hsTorusX (u : HS 2) < 0)
    (hP : P • (u : HS 2) = u) (hv : 0 < hsTorusX ((rotPi • u : HS.piece 2 .bdPlus) : HS 2))
    (hQ : (rotPi * P * rotPi⁻¹) • ((rotPi • u : HS.piece 2 .bdPlus) : HS 2) =
      ((rotPi • u : HS.piece 2 .bdPlus) : HS 2))
    (hQ' : (rotPi * P * rotPi⁻¹)⁻¹ • ((rotPi • u : HS.piece 2 .bdPlus) : HS 2) =
      ((rotPi • u : HS.piece 2 .bdPlus) : HS 2)) :
    (s = false → ∃ Ξ : Y ≃ₜ Space hζ hv hQ, B.IsIso (surgered hζ hv hQ) Ξ.toOpenPartialHomeomorph ∧
      ∀ x ∉ K ζ u, ∃ h : TorusSwap.swap x ∉ K ζ (rotPi • u),
        Ξ (i₁ x) = Causal.Gluing.ι₁ (j₁ hζ hv) (j₂ hζ hv hQ) ⟨TorusSwap.swap x, h⟩) ∧
    (s = true → ∃ Ξ : Y ≃ₜ Space hζ hv hQ', B.IsIso (surgered hζ hv hQ') Ξ.toOpenPartialHomeomorph ∧
      ∀ x ∉ K ζ u, ∃ h : TorusSwap.swap x ∉ K ζ (rotPi • u),
        Ξ (i₁ x) = Causal.Gluing.ι₁ (j₁ hζ hv) (j₂ hζ hv hQ') ⟨TorusSwap.swap x, h⟩) ∧
    (PSL2.IsParabolic (pslEquivLorentz.symm P) →
      lam (rotPi • u) (rotPi * P * rotPi⁻¹)⁻¹ = -lam (rotPi • u) (rotPi * P * rotPi⁻¹) ∧
      lamAt u false P = lam (rotPi • u) (rotPi * P * rotPi⁻¹) ∧
      lamAt u true P = lam (rotPi • u) (rotPi * P * rotPi⁻¹)⁻¹) := by
  have e1 : rotPi • rotPi • u = u := by rw [← mul_smul, rotPi_mul_self, one_smul]
  have e2 : rotPi * (rotPi * P * rotPi⁻¹) * rotPi⁻¹ = P := by
    rw [rotPi_inv]
    calc _ = (rotPi * rotPi) * P * (rotPi * rotPi) := by group
      _ = P := by rw [rotPi_mul_self, one_mul, mul_one]
  have S₀ : IsSurgery hζ (rotPi • rotPi • u) s (rotPi * (rotPi * P * rotPi⁻¹) * rotPi⁻¹) B i₁ i₂ := by
    rw [e1, e2]; exact S
  have S₁ := S₀.swap
  have key : ∀ (Q : Causal.Flat.lorentz 2) (hQ : Q • ((rotPi • u : HS.piece 2 .bdPlus) : HS 2) =
      ((rotPi • u : HS.piece 2 .bdPlus) : HS 2)) (i₂' : OpenPartialHomeomorph (HS 2) Y),
      IsSurgery hζ (rotPi • u) true Q B ((swapHomeo ζ).toOpenPartialHomeomorph.trans i₁) i₂' →
      ∃ Ξ : Y ≃ₜ Space hζ hv hQ, B.IsIso (surgered hζ hv hQ) Ξ.toOpenPartialHomeomorph ∧
        ∀ x ∉ K ζ u, ∃ h : TorusSwap.swap x ∉ K ζ (rotPi • u),
          Ξ (i₁ x) = Causal.Gluing.ι₁ (j₁ hζ hv) (j₂ hζ hv hQ) ⟨TorusSwap.swap x, h⟩ := by
    intro Q hQ i₂' S'
    obtain ⟨Ξ, h1, h2, -⟩ := S'.exists_iso hv.ne' (isSurgery_surgered hζ hv hQ)
    refine ⟨Ξ, h1, fun x hx => ?_⟩
    have h : TorusSwap.swap x ∉ K ζ (rotPi • u) := fun h => hx ((swap_mem_K_iff u x).1 h)
    refine ⟨h, ?_⟩
    have h3 := h2 _ h
    rw [show TorusSwap.swap x = ((⟨TorusSwap.swap x, h⟩ : M₁ (ζ := ζ) hζ hv) : Tor ζ) from rfl,
      J₁_apply] at h3
    rw [← h3]
    show Ξ (i₁ x) = Ξ (i₁ (TorusSwap.swap (TorusSwap.swap x)))
    rw [swap_swap]
  refine ⟨?_, ?_, fun hpar => ?_⟩
  · rintro rfl
    exact key _ hQ _ S₁
  · rintro rfl
    obtain ⟨i₂', S', -⟩ := S₁.other_side hv (rotPi_conj_fixes hP)
    exact key _ hQ' _ S'
  · have h1 := lam_inv hv hQ (rotPi_conj_isParabolic_iff.2 hpar)
    have hn : ¬ 0 < hsTorusX (u : HS 2) := not_lt.2 hu.le
    refine ⟨h1, ?_, ?_⟩
    · rw [lamAt, if_neg hn]; simp [hsTorusSgn]
    · rw [lamAt, if_neg hn, h1]; simp [hsTorusSgn]

/-- **The photons removed from the circles**: the closed leaf over `u` meets the circle of sign `b` of
the component of `u` in the class of `u` (`b = true`) or of `−u` (`b = false`): `y` and `x`. -/
theorem photonCircle_inter_K (ζ : ℝ) (hu : hsTorusX (u : HS 2) ≠ 0) :
    photonCircle ζ (sideOf u) true ∩ K ζ u = {cl ζ (u₀_mem_omega hu)} ∧
      photonCircle ζ (sideOf u) false ∩ K ζ u = {cl ζ (neg_u₀_mem_omega hu)} := by
  have hs : 0 < hsTorusSgn (sideOf u) * hsTorusX (u : HS 2) := by
    rw [sideOf]
    rcases lt_or_gt_of_ne hu with h | h
    · rw [decide_eq_false (not_lt.2 h.le)]; simpa [hsTorusSgn] using h
    · rw [decide_eq_true h]; simpa [hsTorusSgn] using h
  have hcl : closure (leaf u) = leaf u ∪ {(u : HS 2), -(u : HS 2)} := closure_leafOver _ u
  have hneg : -(u : HS 2) ∈ HS.piece 2 .bdMinus := HS.neg_mem_bdMinus_iff.2 u.2
  have hd : ∀ {k k' : HSPiece} {σ : HS 2}, k ≠ k' → σ ∈ HS.piece 2 k → σ ∉ HS.piece 2 k' :=
    fun hne h h' => Set.disjoint_left.1 (HS.pairwise_disjoint_piece hne) h h'
  have key : ∀ (b : Bool) (w : HS 2) (hw : w ∈ hsTorusOmega), w ∈ HS.piece 2 (bdPiece b) →
      0 < hsTorusSgn (sideOf u) * hsTorusX w → w ∈ closure (leaf u) →
      (∀ σ ∈ closure (leaf u), σ ∈ HS.piece 2 (bdPiece b) → σ = w) →
      photonCircle ζ (sideOf u) b ∩ K ζ u = {cl ζ hw} := by
    intro b w hw h1 h2 h3 h4
    ext p
    constructor
    · rintro ⟨⟨x, ⟨hx, hX⟩, rfl⟩, y, hy, hyx⟩
      obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq hyx.symm
      have hyb : y.val ∈ HS.piece 2 (bdPiece b) := by
        rw [← hn, HSTorus.val_smul]; exact (HS.smul_mem_piece_iff _).2 hx
      have := cl_congr (ζ := ζ) (h4 _ hy hyb) y.val_mem hw
      rw [mem_singleton_iff, ← this, ← hyx]
      rfl
    · rintro rfl
      exact ⟨⟨HSTorus.mk ζ w hw, ⟨h1, h2⟩, rfl⟩, _, h3, rfl⟩
  constructor
  · refine key true _ _ u.2 hs (hcl ▸ Or.inr (Or.inl rfl)) fun σ hσ hb => ?_
    rw [hcl] at hσ
    rcases hσ with ⟨-, h, -⟩ | rfl | rfl
    · exact absurd hb (hd (by decide) h)
    · rfl
    · exact absurd hb (hd (by decide) hneg)
  · refine key false _ _ hneg (by rw [X_neg]; exact hs) (hcl ▸ Or.inr (Or.inr rfl)) fun σ hσ hb => ?_
    rw [hcl] at hσ
    rcases hσ with ⟨-, h, -⟩ | rfl | rfl
    · exact absurd hb (hd (by decide) h)
    · exact absurd hb (hd (by decide) u.2)
    · rfl

end Normal

/-- **« Pick up a photon `x` in the past boundary of one of these de Sitter components »** (l.2165), any
of the two components (`i = true` for `D_I`, `false` for `D_J`), any `x` of its past circle. There is a
photon `u` of `∂ℍ²₊` over the component, with `x = [−u]` and `y = [u]` on the future circle of the same
component; for every parabolic `P` fixing `u` (« a parabolic isometry fixing `x` and `y` ») and every
side `s`: the surgery exists, two of them are isomorphic by the identity of the torus off the cut, and
all have the conclusions with `λ = lamAt u s P ≠ 0`. -/
theorem surgery_every_photon (hζ : 0 < ζ) (i : Bool) {x : Tor ζ} (hx : x ∈ photonCircle ζ i false) :
    ∃ (u : HS.piece 2 .bdPlus) (hu : hsTorusX (u : HS 2) ≠ 0), sideOf u = i ∧
      x = cl ζ (neg_u₀_mem_omega hu) ∧ cl ζ (u₀_mem_omega hu) ∈ photonCircle ζ i true ∧
      ∀ (s : Bool) (P : Causal.Flat.lorentz 2), P • (u : HS 2) = u →
        PSL2.IsParabolic (pslEquivLorentz.symm P) →
        (∃ (Y : Type) (_ : TopologicalSpace Y) (B : SingularHSStructure Y)
          (i₁ : OpenPartialHomeomorph (Tor ζ) Y) (i₂ : OpenPartialHomeomorph (HS 2) Y),
          IsSurgery hζ u s P B i₁ i₂ ∧ T2Space Y ∧ B.sing = ∅) ∧
        ∀ (Y : Type) [TopologicalSpace Y] (B : SingularHSStructure Y)
          (i₁ : OpenPartialHomeomorph (Tor ζ) Y) (i₂ : OpenPartialHomeomorph (HS 2) Y),
          IsSurgery hζ u s P B i₁ i₂ → Conclusion hζ u s P B i₁ i₂ ∧
            ∀ (Y' : Type) [TopologicalSpace Y'] (B' : SingularHSStructure Y')
              (i₁' : OpenPartialHomeomorph (Tor ζ) Y') (i₂' : OpenPartialHomeomorph (HS 2) Y'),
              IsSurgery hζ u s P B' i₁' i₂' → ∃ Ξ : Y ≃ₜ Y', B.IsIso B' Ξ.toOpenPartialHomeomorph ∧
                ∀ x ∉ K ζ u, Ξ (i₁ x) = i₁' x := by
  obtain ⟨u, hu, hs, h1, h2⟩ := exists_u₀_of_past_photon hx
  refine ⟨u, hu, ?_, h1, h2, fun s P hP hpar => ⟨exists_isSurgery hζ u s P hu hP,
    fun Y _ B i₁ i₂ S => ⟨S.conclusion hu hP hpar, fun Y' _ B' i₁' i₂' S' => ?_⟩⟩⟩
  · cases i
    · exact decide_eq_false (by simp [hsTorusSgn] at hs; exact not_lt.2 hs.le)
    · exact decide_eq_true (by simpa [hsTorusSgn] using hs)
  · obtain ⟨Ξ, k1, k2, -⟩ := S.exists_iso hu S'
    exact ⟨Ξ, k1, k2⟩

/-! ## 10. Instances -/

open GX.PosposNormalisation (uHalf PHalf X_uHalf PHalf_smul isParabolic_PHalf lam_PHalf uHalf_ne)

/-- **Instance in `D_I`**: `ζ = 1`, `u = B_{1/2} baseU ≠ baseU`, `P = B_{1/2} P_{−1} B_{1/2}⁻¹`, on the
side of record: `λ = −1 < −tanh(1/4)`, and the surgery of record has the conclusions. -/
theorem instance_DI : uHalf ≠ baseU ∧ sideOf uHalf = true ∧ lamAt uHalf true (PHalf (-1)) = -1 ∧
    (-1 : ℝ) < -Real.tanh (1 / 4) ∧
    Conclusion one_pos uHalf true (PHalf (-1)) (surgered one_pos X_uHalf (PHalf_smul (-1)))
      (J₁ one_pos X_uHalf (PHalf_smul (-1))) (J₂ one_pos X_uHalf (PHalf_smul (-1))) := by
  refine ⟨uHalf_ne, decide_eq_true X_uHalf, ?_, ?_,
    (isSurgery_surgered one_pos X_uHalf (PHalf_smul (-1))).conclusion X_uHalf.ne' (PHalf_smul (-1))
      (isParabolic_PHalf (by norm_num))⟩
  · rw [lamAt, if_pos X_uHalf, lam_PHalf]; simp [hsTorusSgn]
  · have := Pospos.tanh_quarter_one_lt_one
    linarith

/-- **Instance in `D_J`**: `ζ = 1`, `u = R_π B_{1/2} baseU`, `P = R_π (B_{1/2} P_{−1} B_{1/2}⁻¹) R_π⁻¹`.
The same `P` gives `λ = −1 < −tanh(1/4)` when it is applied on the side `F < F(u)`, and `λ = 1` on the
side `F > F(u)`. Both surgeries exist and have the conclusions; by `Completed.encard_compactLeaves` the
surgered region has no compact leaf of `𝓕₂` in the first case and two in the second. -/
theorem instance_DJ : ∃ (u : HS.piece 2 .bdPlus) (P : Causal.Flat.lorentz 2),
    u = rotPi • uHalf ∧ P = rotPi * PHalf (-1) * rotPi⁻¹ ∧ sideOf u = false ∧ P • (u : HS 2) = u ∧
    PSL2.IsParabolic (pslEquivLorentz.symm P) ∧
    lamAt u false P = -1 ∧ lamAt u true P = 1 ∧ (-1 : ℝ) < -Real.tanh (1 / 4) ∧
    ∀ s : Bool, ∃ (Y : Type) (_ : TopologicalSpace Y) (B : SingularHSStructure Y)
      (i₁ : OpenPartialHomeomorph (Tor 1) Y) (i₂ : OpenPartialHomeomorph (HS 2) Y),
      IsSurgery one_pos u s P B i₁ i₂ ∧ Conclusion one_pos u s P B i₁ i₂ := by
  have hX : hsTorusX ((rotPi • uHalf : HS.piece 2 .bdPlus) : HS 2) < 0 := by
    rw [hsTorusX_rotPi_smul_piece]; exact neg_lt_zero.2 X_uHalf
  have hP := rotPi_conj_fixes (PHalf_smul (-1))
  have hpar := rotPi_conj_isParabolic_iff.2 (isParabolic_PHalf (l := -1) (by norm_num))
  have e1 : rotPi • rotPi • uHalf = uHalf := by rw [← mul_smul, rotPi_mul_self, one_smul]
  have e2 : rotPi * (rotPi * PHalf (-1) * rotPi⁻¹) * rotPi⁻¹ = PHalf (-1) := by
    rw [rotPi_inv]
    calc _ = (rotPi * rotPi) * PHalf (-1) * (rotPi * rotPi) := by group
      _ = PHalf (-1) := by rw [rotPi_mul_self, one_mul, mul_one]
  refine ⟨_, _, rfl, rfl, decide_eq_false (not_lt.2 hX.le), hP, hpar, ?_, ?_, instance_DI.2.2.2.1,
    fun s => ?_⟩
  · rw [lamAt, if_neg (not_lt.2 hX.le), e1, e2, lam_PHalf]; simp [hsTorusSgn]
  · rw [lamAt, if_neg (not_lt.2 hX.le), e1, e2, lam_PHalf]; simp [hsTorusSgn]
  · obtain ⟨Y, _, B, i₁, i₂, S, -⟩ := exists_isSurgery one_pos _ s _ hX.ne hP
    exact ⟨Y, inferInstance, B, i₁, i₂, S, S.conclusion hX.ne hP hpar⟩

end GX.PosposRule
